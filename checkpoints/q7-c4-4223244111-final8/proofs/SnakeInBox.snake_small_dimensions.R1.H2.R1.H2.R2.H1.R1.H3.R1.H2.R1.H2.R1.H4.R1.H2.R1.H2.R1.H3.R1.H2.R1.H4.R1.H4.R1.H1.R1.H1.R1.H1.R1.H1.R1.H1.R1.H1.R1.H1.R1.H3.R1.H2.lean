import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2268668 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 126458065109076) (lf 286739) (lf 286739)) (lf 11879702697) (lf 6376005711) (lf 208915598639164)) (node (lf 10256632915856673923090) (lf 136901614297257) (lf 136903762026649) (lf 3178789)) (node (lf 6375858207) (lf 106115691405487) (lf 1843297) (lf 3359067)) (node (lf 127005875314855) (lf 1630279) (lf 15772442795) (lf 105563317338136))) (node (node (node (lf 1679517) (lf 1917034) (lf 1679517) (lf 1679517)) (lf 12282388643) (lf 1513254010252525640) (lf 3195139)) (node (lf 101715094446217) (lf 105015911276699) (lf 122060489244874) (lf 3424565)) (node (lf 53330676293657) (lf 9371810785588751548590) (lf 7181492323) (lf 3359079)) (node (lf 8560118009301034123400) (lf 40136939708425) (lf 2089195) (lf 1376296))) (node (node (lf 5570224147) (lf 11437260579666835947558) (lf 679955) (lf 3195149)) (node (lf 120407194820755) (lf 4362575917) (lf 68725987057693) (lf 3350935)) (node (lf 6644080675) (lf 869299194305118368) (lf 1612345848116068390) (lf 3391859)) (node (lf 7315234859) (lf 58829979623499) (lf 1941737) (lf 139650191573046))) (node (node (lf 46731190542357) (lf 66524816023607) (lf 972894631594852500) (lf 3277077)) (node (lf 10537361557) (lf 1135012671898615964) (lf 6376087583) (lf 3195211)) (node (lf 11275640994) (lf 15235326147) (lf 136904835915945) (lf 3391869)) (node (lf 3154468903) (lf 5436448837) (lf 25233924200) (lf 126456722931776)))) (node (node (node (node (lf 1597587) (lf 123159932829786) (lf 1597587) (lf 1597587)) (lf 12953460909) (lf 14027448523) (lf 16980476092)) (node (lf 86871620378770) (lf 136902151184537) (lf 136903761928345) (lf 3424553)) (node (lf 14966595743) (lf 106115691372703) (lf 1585320401457250336) (lf 3178845)) (node (lf 819750800968704162) (lf 56630151028807) (lf 1941613) (lf 123155503644696))) (node (node (node (lf 647199) (lf 128658296356966) (lf 647199) (lf 647199)) (lf 837769598262853778) (lf 15101206735) (lf 3293443)) (node (lf 7969822190145161560200) (lf 855787295844221082) (lf 999919527894007962) (lf 3359031)) (node (lf 123705863954589) (lf 9371806279240076607646) (lf 7181459491) (lf 3506535)) (node (lf 58827026554915) (lf 12101532530700077006856) (lf 1892559) (lf 139649252048936))) (node (node (lf 10403094675) (lf 855785096552530086) (lf 14295916739) (lf 3326221)) (node (lf 981871590655615122) (lf 68723839311901) (lf 1826911) (lf 3522881)) (node (lf 87650737709102135901454371) (lf 1597507) (lf 15503777959) (lf 3539315)) (node (lf 7315234853) (lf 12175328513094859710530) (lf 1712305) (lf 119859250413626))) (node (node (lf 117108257235091) (lf 4362543145) (lf 5570617367) (lf 3326231)) (node (lf 12684861589) (lf 69823350956091) (lf 8523603999) (lf 3342673)) (node (lf 30239321546787) (lf 1613893) (lf 15638012073) (lf 3506557)) (node (lf 12819243183) (lf 7315497029) (lf 206716307046456) (lf 139650862661696)))) (node (node (node (node (lf 145140366901257) (lf 139652607492186) (lf 145140366901257) (lf 145140366901257)) (lf 450611) (lf 14966972619) (lf 210015244501054)) (node (lf 1253401) (lf 33539064487963) (lf 51133398278219) (lf 3195179)) (node (lf 12819095703) (lf 105015911309487) (lf 123709622460577) (lf 3318163)) (node (lf 26940786663461) (lf 12027736546106405347394) (lf 16980484331) (lf 138548666662936))) (node (node (node (lf 1695919) (lf 138555109113976) (lf 1695919) (lf 1695919)) (lf 1387141674337452068) (lf 1008921229322191048) (lf 3449251)) (node (lf 50031738707987) (lf 1548349) (lf 53332555816989) (lf 3506487)) (node (lf 106113677893785) (lf 11806208975238779568160) (lf 15504007331) (lf 3441003)) (node (lf 129204227498147) (lf 119310502109321) (lf 17114685671) (lf 116560447045686))) (node (node (lf 12013756563) (lf 855784546461073558) (lf 1744981) (lf 3260687)) (node (lf 6241361947) (lf 106115557187741) (lf 53332690034719) (lf 3342661)) (node (lf 12013854883) (lf 6644342851) (lf 66527500754985) (lf 3424633)) (node (lf 11879686309) (lf 129207314800843) (lf 811059) (lf 128655343566906))) (node (node (lf 116558702747794) (lf 8120639529) (lf 188022797254678) (lf 3162395)) (node (lf 2214846487) (lf 69823350956063) (lf 140202833862863) (lf 3490133)) (node (lf 56628540153895) (lf 1459212463857246274) (lf 59930565173291) (lf 3408255)) (node (lf 1433767) (lf 15906480331) (lf 16711876792) (lf 1638472)))) (node (node (node (node (lf 13423149193) (lf 136354475212896) (lf 13423149193) (lf 13423149193)) (lf 3959873587) (lf 1827023) (lf 17114587327)) (node (lf 10330428896601853558792) (lf 103916399648939) (lf 12765561280206010400794) (lf 3178801)) (node (lf 1318945) (lf 140200551866527) (lf 123709957996704) (lf 3490145)) (node (lf 89464347826477860678565896) (lf 126457663258823) (lf 139104127639725) (lf 109962437656616))) (node (node (lf 3422724115) (lf 1387141674337337364) (lf 5704933443) (lf 3383707)) (node (lf 102815008792731) (lf 4094124061) (lf 68725718605853) (lf 3440955)) (node (lf 1008911880453079196) (lf 106115557171361) (lf 1892455) (lf 3342701)) (node (lf 129205167055019) (lf 8560262142083443769480) (lf 17114685615) (lf 126456051843126))) (node (node (lf 1677893651) (lf 3825655833) (lf 1531270608053633044) (lf 3522835)) (node (lf 4093878293) (lf 139101174472877) (lf 69825498701903) (lf 3408201)) (node (lf 1351717) (lf 6644392003) (lf 16712016103) (lf 3539321)) (node (lf 8707709976289488486564) (lf 5436448843) (lf 1859763) (lf 116561118134336))) (node (node (lf 2080579607) (lf 106115288719529) (lf 136904298930389) (lf 3178785)) (node (lf 4228112411) (lf 69823216672815) (lf 1144037465621479630) (lf 3424599)) (node (lf 10847144912193109418018) (lf 112163609419970) (lf 1630361895557480490) (lf 3539327)) (node (lf 35737416605737) (lf 1062963875027697860) (lf 2072701) (lf 139651399532616))))) (node (node (node (node (node (lf 548883) (lf 128657088397396) (lf 548883) (lf 548883)) (lf 12953460911) (lf 5302214727) (lf 1711436585126035516)) (node (lf 100615582834835) (lf 136901614297241) (lf 136904298930377) (lf 3227941)) (node (lf 10805829787) (lf 106115691405471) (lf 53332690051105) (lf 3391835)) (node (lf 100617059360931) (lf 4899528771) (lf 15772246187) (lf 109961363914776))) (node (node (node (lf 1679533) (lf 2031736) (lf 1679533) (lf 1679533)) (lf 12282388627) (lf 1513262256791076940) (lf 3219847)) (node (lf 119309428007061) (lf 105015911211163) (lf 122060489244826) (lf 3473717)) (node (lf 10625612834976808796184) (lf 9371810785588751548574) (lf 6913024067) (lf 3408231)) (node (lf 8560118009301034107016) (lf 12101424440460528091144) (lf 1925327) (lf 126455112319016))) (node (node (lf 5570256915) (lf 11437260579666835947542) (lf 6107586627) (lf 3244301)) (node (lf 120409073901723) (lf 4362575901) (lf 68725718556749) (lf 3375425)) (node (lf 2886000675) (lf 869299194305052832) (lf 1612345298024710182) (lf 3424627)) (node (lf 3288703013) (lf 58829979639883) (lf 1941713) (lf 105565599039546))) (node (node (lf 5704458261) (lf 31339772715033) (lf 117112082825364) (lf 3162391)) (node (lf 12684861595) (lf 1564735) (lf 69825364451407) (lf 3244363)) (node (lf 11544076450) (lf 13624729795) (lf 128108608430249) (lf 3416479)) (node (lf 4228243499) (lf 6241787981) (lf 206716307046456) (lf 128655746220096)))) (node (node (node (node (lf 1597603) (lf 1785946) (lf 1597603) (lf 1597603)) (lf 12953460905) (lf 14027448519) (lf 2089087)) (node (lf 100065759912082) (lf 136901614182553) (lf 1008925627771322520) (lf 3457321)) (node (lf 10671579287) (lf 140200686117047) (lf 1585320401323032608) (lf 3195229)) (node (lf 1035923583082487970) (lf 6912811079) (lf 68726792478797) (lf 1245208))) (node (node (node (lf 148439304618014) (lf 138553901154406) (lf 148439304618014) (lf 148439304618014)) (lf 4094107699) (lf 14027432137) (lf 3326211)) (node (lf 1269787) (lf 855787295844155546) (lf 53332555817045) (lf 3408183)) (node (lf 106113677910169) (lf 1581121) (lf 13060772241828601151522) (lf 3539303)) (node (lf 58827831861283) (lf 119310502125705) (lf 1892527) (lf 102266795671606))) (node (node (lf 10403111059) (lf 855785096552530070) (lf 14295916691) (lf 3162383)) (node (lf 2214830107) (lf 8389107757) (lf 6510338139) (lf 3547567)) (node (lf 11208532131) (lf 4765294659) (lf 1044962122311188646) (lf 3252619)) (node (lf 7315365933) (lf 120410282221763) (lf 15906709713) (lf 123157785346106))) (node (node (lf 117108525670547) (lf 4362543129) (lf 6375923735) (lf 3424537)) (node (lf 846764701413228692) (lf 35738356211743) (lf 123710025195727) (lf 3375445)) (node (lf 56627600613411) (lf 46734143692867) (lf 136904835670185) (lf 3539325)) (node (lf 1450159) (lf 7315628109) (lf 136904835801273) (lf 116561655005256)))) (node (node (node (node (lf 110512261243017) (lf 1835104) (lf 110512261243017) (lf 110512261243017)) (lf 483379) (lf 1695947) (lf 210015244501054)) (node (lf 18143619768341) (lf 11584834534455804051498) (lf 51133398278171) (lf 3244331)) (node (lf 14966579351) (lf 105015911309471) (lf 123709958062288) (lf 3375457)) (node (lf 57727649128485) (lf 127007083520195) (lf 15906726093) (lf 139648178307096))) (node (node (node (lf 13825851550) (lf 139654889193596) (lf 13825851550) (lf 13825851550)) (lf 1387141674337452052) (lf 1728595) (lf 3482023)) (node (lf 10404224882845128286226) (lf 4362575931) (lf 51133398294605) (lf 3522871)) (node (lf 123708011454617) (lf 11806208974138999439392) (lf 15772442819) (lf 3457387)) (node (lf 129205167038635) (lf 8560262142083443769540) (lf 15772475599) (lf 119858981978166))) (node (node (lf 14161240211) (lf 1515577) (lf 51132995624981) (lf 3293455)) (node (lf 2214830101) (lf 139101174472891) (lf 6510338127) (lf 3162439)) (node (lf 15235080355) (lf 5033746499) (lf 57731273269289) (lf 3449251)) (node (lf 12684992677) (lf 129207314768067) (lf 679987) (lf 138550948364346))) (node (node (lf 1237015) (lf 8120639513) (lf 188021991850006) (lf 3195163)) (node (lf 4228128799) (lf 69823216705591) (lf 140202833862815) (lf 3539285)) (node (lf 56628540137507) (lf 117111478853827) (lf 1630362445917470794) (lf 3441023)) (node (lf 1564847) (lf 14027432133) (lf 136904768684216) (lf 126457259802696)))) (node (node (node (node (lf 368669) (lf 138553498501216) (lf 368669) (lf 368669)) (lf 3691405347) (lf 1712209) (lf 17114579134)) (node (lf 10330428900450345598984) (lf 103916399648923) (lf 12765570287405265141786) (lf 3309873)) (node (lf 53330676293663) (lf 140200551833775) (lf 1013431976446263456) (lf 3514795)) (node (lf 101716705222821) (lf 126457663250626) (lf 16980484301) (lf 116559507521576))) (node (node (lf 5570207763) (lf 1499191) (lf 5704933395) (lf 3178761)) (node (lf 120407194837147) (lf 8389107771) (lf 53332555767885) (lf 3522875)) (node (lf 1008911880453079192) (lf 106115288670369) (lf 1612345848116297798) (lf 3285391)) (node (lf 129205167022243) (lf 8560262142083443753096) (lf 17114652879) (lf 128655075131446))) (node (node (lf 46730922074131) (lf 8120639543) (lf 119311307415701) (lf 3178773)) (node (lf 6241361941) (lf 139101174472861) (lf 69825498701855) (lf 3457353)) (node (lf 2751766563) (lf 13356277955) (lf 15638257865) (lf 3187075)) (node (lf 1433647) (lf 5167996997) (lf 1728691) (lf 119859653066816))) (node (node (lf 3691192343) (lf 106115288719513) (lf 123709622493337) (lf 3211553)) (node (lf 6375596059) (lf 69823216672799) (lf 1008928926708908190) (lf 3473751)) (node (lf 100616656707747) (lf 116561655931074) (lf 15906726091) (lf 92369177608216)) (node (lf 1369121227842879528) (lf 1695823) (lf 68726792364093) (lf 119860995244116))))) (node (node (node (node (node (lf 141841429446674) (lf 138552693194836) (lf 141841429446674) (lf 141841429446674)) (lf 106114751766697) (lf 6375989323) (lf 2072812)) (node (lf 100615985504407) (lf 106115288604825) (lf 123709622395033) (lf 3309863)) (node (lf 10805829783) (lf 140200686117051) (lf 1585320401457348688) (lf 3440987)) (node (lf 127005875298467) (lf 56629748359235) (lf 129207851638955) (lf 116558433779736))) (node (node (node (lf 13691617436) (lf 2064508) (lf 13691617436) (lf 13691617436)) (lf 12550824099) (lf 114912858317001) (lf 3227907)) (node (lf 7969822186296669536392) (lf 102816351084699) (lf 122060489179290) (lf 3506485)) (node (lf 10625756950164884652056) (lf 9371810785588751483038) (lf 6913024035) (lf 3424615)) (node (lf 1400875) (lf 12101532526851584983048) (lf 1925295) (lf 128654135607336))) (node (node (lf 82814444134824463330082835) (lf 11437233557518980268054) (lf 6107586579) (lf 3260685)) (node (lf 120409073868947) (lf 8389140541) (lf 68725718556701) (lf 3408193)) (node (lf 3422871587) (lf 869299194036617376) (lf 15638257891) (lf 3473779)) (node (lf 7315267629) (lf 58829979607107) (lf 1941681) (lf 109963645616186))) (node (node (lf 5704491029) (lf 66524279136297) (lf 118761551593620) (lf 3211543)) (node (lf 10805813397) (lf 35738356244535) (lf 69825364451359) (lf 3178833)) (node (lf 11544101029) (lf 14161633475) (lf 16712016073) (lf 3441021)) (node (lf 4228243495) (lf 7315529805) (lf 25233924152) (lf 136352327729216)))) (node (node (node (node (lf 13020446866) (lf 126458467762266) (lf 13020446866) (lf 13020446866)) (lf 864788446912544936) (lf 14966989007) (lf 25636626526)) (node (lf 100066162573463) (lf 864792845495894168) (lf 1117012018828214424) (lf 3522857)) (node (lf 12819095707) (lf 140200686117039) (lf 123710025179345) (lf 3277149)) (node (lf 1035927981531652258) (lf 6912794691) (lf 68726792478765) (lf 126454038577176))) (node (node (node (lf 1433759) (lf 139653412798566) (lf 1433759) (lf 1433759)) (lf 3825623061) (lf 15101206733) (lf 3350935)) (node (lf 50031738724379) (lf 846779546229620890) (lf 53332555817037) (lf 3424567)) (node (lf 123705863954585) (lf 96716463925156082222497824) (lf 15772475619) (lf 3309929)) (node (lf 10994520702001000833058) (lf 128107132035269) (lf 2089167) (lf 105565330604086))) (node (node (lf 12013723795) (lf 828762948696850582) (lf 14698569923) (lf 3211535)) (node (lf 1946378261) (lf 8389107741) (lf 53332690034767) (lf 3178821)) (node (lf 11476967587) (lf 5033730115) (lf 1908841) (lf 3375481)) (node (lf 11879686315) (lf 129207314784459) (lf 129757943038128) (lf 1523770))) (node (node (lf 117108525703317) (lf 8120705081) (lf 188022797254726) (lf 3490073)) (node (lf 1302559) (lf 69823350956087) (lf 140202833862875) (lf 3391829)) (node (lf 30239724216359) (lf 46734412161093) (lf 1117020816129196200) (lf 3359103)) (node (lf 1433771) (lf 14027432139) (lf 16712007896) (lf 119860189937736)))) (node (node (node (node (lf 11275534473) (lf 126458870415456) (lf 11275534473) (lf 11275534473)) (lf 417827) (lf 14966972615) (lf 210015244501054)) (node (lf 18143619768329) (lf 11584834534455804051482) (lf 12765570287955625001034) (lf 3260715)) (node (lf 14966841503) (lf 140200551866551) (lf 1013431976446263456) (lf 3408225)) (node (lf 89464347826477860678582308) (lf 127007486189767) (lf 15906726061) (lf 100066832859176))) (node (node (lf 1543675923) (lf 1387139474911428628) (lf 696403) (lf 3514795)) (node (lf 10404368998033204142098) (lf 68723839311931) (lf 68725718605909) (lf 3359035)) (node (lf 864779649745649816) (lf 106115691421881) (lf 15772442787) (lf 3195245)) (node (lf 102816082649251) (lf 8560226109437932765320) (lf 15772475567) (lf 123157516910646))) (node (node (lf 7748434236364146507923) (lf 4362543159) (lf 1531274456545771588) (lf 3326223)) (node (lf 4093911069) (lf 139100906021037) (lf 8523620447) (lf 3342663)) (node (lf 15235113123) (lf 5570617411) (lf 66527500509225) (lf 3473785)) (node (lf 15906218149) (lf 981897982156300482) (lf 203416228479026) (lf 139650460008506))) (node (node (lf 1677910035) (lf 66524816023577) (lf 188022797156374) (lf 3244315)) (node (lf 6375612447) (lf 69823216705583) (lf 140202699612367) (lf 3359063)) (node (lf 56628540203047) (lf 117111747289283) (lf 1630362445917470762) (lf 3473791)) (node (lf 1450033) (lf 15906513101) (lf 136904768684216) (lf 128656283091016)))) (node (node (node (node (lf 147339658756124) (lf 139653010145376) (lf 147339658756124) (lf 147339658756124)) (lf 3691405331) (lf 53331750412361) (lf 3162371)) (node (lf 10330428900450345582600) (lf 103916399583387) (lf 122610245001371) (lf 3375413)) (node (lf 35736342732825) (lf 140200551833759) (lf 123709555343520) (lf 3260771)) (node (lf 8560081976655523119240) (lf 1646665) (lf 16980484269) (lf 119858042454056))) (node (node (lf 1812127763) (lf 30239992635415) (lf 745555) (lf 3227913)) (node (lf 120409073885339) (lf 68723570860077) (lf 68725987057749) (lf 3277119)) (node (lf 2617548835) (lf 7121298999747529801888) (lf 1612345848116297766) (lf 3482023)) (node (lf 1053937981860438178) (lf 1663051) (lf 17114652847) (lf 136351656640566))) (node (node (lf 5704425491) (lf 35737953558569) (lf 118761551708356) (lf 3195157)) (node (lf 6241624093) (lf 864795044787617948) (lf 6376087631) (lf 3490121)) (node (lf 3020234789) (lf 13624713411) (lf 15638257833) (lf 3219847)) (node (lf 3288719403) (lf 6241755211) (lf 15168323762) (lf 123158187999296))) (node (node (lf 3691175955) (lf 136902151184567) (lf 136903762026697) (lf 3277089)) (node (lf 4228112407) (lf 96111964126363120197550110) (lf 1144037465621479582) (lf 3490135)) (node (lf 127004935774371) (lf 116561924366530) (lf 15906726059) (lf 100065759117336)) (node (lf 1369129474381430828) (lf 5436465227) (lf 208915598770268) (lf 123159530176596))))) (node (node (node (node (node (lf 1335443) (lf 139652204838996) (lf 1335443) (lf 1335443)) (lf 11879686313) (lf 6375989319) (lf 2072764)) (node (lf 100615985488019) (lf 136902151184553) (lf 136904298930329) (lf 3408169)) (node (lf 12819112095) (lf 106115691372719) (lf 1585320401457348640) (lf 3490139)) (node (lf 127005875364007) (lf 5302198343) (lf 1062978719843958954) (lf 119856968712216))) (node (node (node (lf 385055) (lf 2080894) (lf 385055) (lf 385055)) (lf 12550824083) (lf 14027448521) (lf 3260675)) (node (lf 7969822190145161576584) (lf 855787295844221098) (lf 120410617757850) (lf 3522869)) (node (lf 106113677910173) (lf 9371810785588483047582) (lf 7181459523) (lf 3457383)) (node (lf 58827831877675) (lf 12101532530700077023240) (lf 2089191) (lf 136350717116456))) (node (node (lf 10134659219) (lf 101717107859607) (lf 14698586323) (lf 3293453)) (node (lf 837756402579759250) (lf 68723839311917) (lf 105180088500219139439820828) (lf 3440961)) (node (lf 6644129827) (lf 869298094524989600) (lf 15504007335) (lf 3506547)) (node (lf 4094009381) (lf 12175256455500821782594) (lf 1908945) (lf 116560715481146))) (node (node (lf 10182981046451145187346) (lf 66524279136281) (lf 6376022087) (lf 3277079)) (node (lf 12684894365) (lf 35738356244511) (lf 8523604047) (lf 3211601)) (node (lf 1368103) (lf 8338874188302428700867) (lf 16712016041) (lf 3473789)) (node (lf 11879702695) (lf 6241755205) (lf 206716307046456) (lf 138551351017536)))) (node (node (node (node (lf 40134926082057) (lf 136354072559706) (lf 40134926082057) (lf 40134926082057)) (lf 1466419) (lf 1712335) (lf 25636626494)) (node (lf 100066162565266) (lf 1531963) (lf 1794139) (lf 3162411)) (node (lf 14966579355) (lf 140200686117023) (lf 123710025179297) (lf 3342685)) (node (lf 1384489) (lf 6912860231) (lf 1639370194860736556) (lf 128653061865496))) (node (node (node (lf 1695903) (lf 139653681234026) (lf 1695903) (lf 1695903)) (lf 4094058517) (lf 15101206729) (lf 3416479)) (node (lf 50031738740763) (lf 855786745484361882) (lf 68725987057755) (lf 3473719)) (node (lf 123708011454623) (lf 11806208975238779568176) (lf 15504007363) (lf 3391851)) (node (lf 10994736874783114616866) (lf 128107668906181) (lf 2089135) (lf 109963377180726))) (node (node (lf 14161207443) (lf 855785096552431766) (lf 14698569875) (lf 3244303)) (node (lf 4093878299) (lf 106115557187757) (lf 69825498701915) (lf 3227973)) (node (lf 11476983971) (lf 5570601027) (lf 66527500755017) (lf 3408249)) (node (lf 12684992683) (lf 129206509461699) (lf 811091) (lf 126456320278586))) (node (node (lf 85772108734610) (lf 3825541145) (lf 1540282755110715414) (lf 3522841)) (node (lf 2214846491) (lf 69823350956079) (lf 123710025195679) (lf 3424597)) (node (lf 56628003282983) (lf 1459208065542299714) (lf 1925227) (lf 3383707)) (node (lf 12819226791) (lf 13758980293) (lf 16712007864) (lf 123158724870216)))) (node (node (node (node (lf 13423018121) (lf 128657893703776) (lf 13423018121) (lf 13423018121)) (lf 417811) (lf 1695943) (lf 210015244501054)) (node (lf 10330428900450345598996) (lf 11584825526706189451290) (lf 12765570287955625000986) (lf 3309867)) (node (lf 8191210140627843104918) (lf 140200551866543) (lf 123709958062240) (lf 3440993)) (node (lf 89464347826477860678582280) (lf 113263121064130) (lf 139104127639757) (lf 105564391079976))) (node (node (lf 1812111379) (lf 1387141673934684180) (lf 6107603027) (lf 3547567)) (node (lf 10404369013426501156891) (lf 4094124077) (lf 68725718605901) (lf 3391803)) (node (lf 1008894837821505688) (lf 106115691389089) (lf 1053968771877191842) (lf 3309933)) (node (lf 129204361715875) (lf 8560262138234951729288) (lf 17114685647) (lf 1490998))) (node (node (lf 1220629) (lf 3825655849) (lf 1531274456545771540) (lf 3490067)) (node (lf 6241394717) (lf 139100906021021) (lf 6510338079) (lf 3375433)) (node (lf 8338730055520019054755) (lf 6644359235) (lf 1621361843598311496) (lf 3506553)) (node (lf 15906349229) (lf 1053955576194228418) (lf 1859795) (lf 109964048269376))) (node (node (lf 30238650343447) (lf 66524279021593) (lf 123709622493385) (lf 3277083)) (node (lf 2080595991) (lf 69823216705567) (lf 140202699612319) (lf 3408215)) (node (lf 10846928735012546469922) (lf 117111747322053) (lf 1630362445917274154) (lf 3506559)) (node (lf 35737416622121) (lf 15906480325) (lf 136904768684216) (lf 138551887888456)))) (node (node (node (node (lf 1417373) (lf 1884262) (lf 1417373) (lf 1417373)) (lf 12550856883) (lf 53331750395977) (lf 3187075)) (node (lf 101715094462613) (lf 105015911276715) (lf 120410684874907) (lf 3391797)) (node (lf 53330676293661) (lf 7084410014100092207262) (lf 1859683) (lf 3342691)) (node (lf 8560118005452542083208) (lf 44535120453701) (lf 1925351) (lf 123156577386536))) (node (node (lf 3422740499) (lf 34638307581975) (lf 680003) (lf 3178765)) (node (lf 102815008776339) (lf 68723570860061) (lf 68725987057741) (lf 3309887)) (node (lf 2885984291) (lf 869299194305118384) (lf 13208337187768711561254) (lf 3359091)) (node (lf 3020251173) (lf 58829040083011) (lf 1144042963649282222) (lf 138550679928886))) (node (node (lf 1946361877) (lf 35737953558553) (lf 118761551708308) (lf 3227925)) (node (lf 10805813403) (lf 1135011022429847708) (lf 8523604059) (lf 3162443)) (node (lf 1315075283132653602) (lf 14161584323) (lf 136904835915977) (lf 3375485)) (node (lf 4228259887) (lf 7315497035) (lf 2039929) (lf 1572928))) (node (node (lf 3691241495) (lf 101717107875993) (lf 119311307448473) (lf 3457315)) (node (lf 6375596055) (lf 106115691405495) (lf 1144037465621381278) (lf 3539287)) (node (lf 100617059377319) (lf 116561924391109) (lf 130307900137643) (lf 102264782405656)) (node (lf 106114751783081) (lf 5436465223) (lf 208915598770236) (lf 1736788))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eb241ac0e10049 0x152a41bc25b04da 0x9fc05348398302 0x1cfc3b7874c9077) (w 0x20fe3188764907b 0x193401548418bfa 0x18843ae864c9087 0x5d4422c0050056)) (q (w 0xb142ff484782e6 0x212e179860e9093 0x9241cc5d91071 0x1aa22cbc5990b2e) (w 0x1d6c31f45998ede 0x1aa6002801d0c3a 0x14d4006484d80ca 0x214630e8004909f))) (q (q (w 0x188e00e86230c81 0x16dc01946418c9a 0x92326c5b90b6f 0x89c0064853879a) (w 0x9242bc22510ab 0x165a42cc2d705aa 0x1134006485b85ae 0x217e253885d889e)) (q (w 0x8ca430c6390dd5 0xca431c62f0d3e 0x1bd2432c4f709ea 0x1ec121486790c2) (w 0x21ae06284a290d3 0x1abc393c73d0e4d 0x1fc03e88468d5f 0xc6418b8032908f)))) (q (q (q (w 0x176c14d84a290db 0xfc61f886048537 0xf4c437c1bb0019 0x21ce0f9803290e3) (w 0x152a43ac5a90065 0x21ca43bc17d0ac2 0x24c1214879882e 0x1b0c35682330662)) (q (w 0x1dcc31c86310d3a 0x17c2361c2110eda 0x1dbc390487b890e 0x84c15d823090fb) (w 0x1a5639d869490ff 0x10f426e838f08d9 0x22063a9877289bb 0x18d436e48838df2))) (q (q (w 0x221613e85f08dbb 0xa4c35ac6390d69 0x222613e85ee910f 0x222e36d873d0ea9) (w 0x18021c4c3890a75 0x1dbc3b6488d895e 0x183c448c74d111f 0x22563b186ec9127)) (q (w 0x1c6c35248978db2 0x1bc244dc6f11133 0x22442f2489d8c6a 0xb6616c8024913f) (w 0x1792450c5af0065 0x229631788a38e9e 0x82c0d048a78dda 0x18dc35348a9850e))))) (q (q (q (q (w 0x2296452869e8d4f 0xd1a455c4470945 0x1d8430048ad8416 0x1d8c3b0462f8c5e) (w 0x1832458c74f115f 0x17ba459c6390eda 0x22de2b088b5850e 0x1802319c6330d15)) (q (w 0x10d422c468b856a 0x22ee10f824a9173 0x19ca45ec20b0689 0x1d4c36346738eba) (w 0x1d6c33848bf8ea2 0x1d42460c6990ce3 0x15942f648c38c62 0x2206440860e918b))) (q (q (w 0x92336c71b0cd9 0x1d8c34f48c78b3a 0x232e26c860c9193 0x17b2362c8c90d89) (w 0x12bc28348cd8ab2 0x1db6430876c919f 0x1bc430086350ed1 0x18c631887168c6b)) (q (w 0x18420f7c1ef0065 0xbfc45d486189aa 0x234641f86ee9177 0x231a41fc83f0d41) (w 0x1d4c34448c78b36 0x1a3631b868c8d13 0x1bb637687630e29 0x1b5e390876f0dad)))) (q (q (q (w 0x1952390c2bb0529 0x1832316c02b0c5a 0xe2c29d46558802 0x194439d86bc91a7) (w 0x1bd235ec02b05fa 0x219c23648d58ede 0x1be63a986f891af 0x1842441c88308d9)) (q (w 0x236e26a88d985da 0x1d7a46ec7630d0d 0x1bd423648df911e 0x59c12648e18c72) (w 0x239644a874e91c7 0x141a473c2f310c1 0x1cf436d48e98996 0x1dcc46185e08db7))) (q (q (w 0x23b613085e491d7 0x1792477c1eb0b99 0x16ac43a48f184da 0x1a7e46e869e90eb) (w 0x146a46ec5bb0065 0xc2c30d48f3890a 0x9bc007809c91eb 0x23de16d8606813b)) (q (w 0x18142ce859b004a 0xb6616d82d891f3 0x9e447dc1810341 0xd741f7837c91fb) (w 0x1b7e3ad86de91ff 0x1aa2309c2e90c25 0x2b405883c50782 0x6ac24b84950783)))))) (q (q (q (q (q (w 0x18c1194901834e 0x241616286009207 0x2142483c38b08d9 0x18c22b461f8c3e) (w 0x1d42484c43510a3 0x9cc2f248419082 0x243631f801c9217 0x9b410982b30461)) (q (w 0x22e603188b8921f 0xf1a488c05f0465 0x244e2bc857507be 0x91248ac2110485) (w 0x70c199491780f6 0x1ec23941c7838e 0x1906320802a9233 0x25a310c75d0c41))) (q (q (w 0x26204bc11d00be 0x1ab208ec4730742 0xbb412083a19102 0x246e10c85d49103) (w 0x90a48ec5590bdd 0x187a48fc07b05ca 0x9dc2f44921887e 0x248e1c5853e84ef)) (q (w 0x1832492c2190485 0xf5c253492789aa 0x18de31b86c89253 0x24ae3bc86c98662) (w 0x179a496c1850a95 0x18fa41ec5d5107a 0xf1e00e83c70dbe 0x31a31fc43508ad)))) (q (q (q (w 0x235434e492f889e 0x24ce26585049263 0x8ca49ac43508a9 0x1bd423849319262) (w 0x24de375807b0c72 0x179a49cc07b08e1 0x23543a6493b8aaa 0x18e43898506927b)) (q (w 0x235c31f46398dea 0x141c31887508deb 0x18c613a81210bca 0x1d4637b87630e81) (w 0x14de00380090a6d 0x235e37e871b0d61 0x115a49fc2750bc9 0x1d4c39248a7914e))) (q (q (w 0x1ab24a0c7730e4b 0x250e3b986ad8ea6 0x8d24a2c1710a79 0x1604157494780c6) (w 0x14de29b85dc8b03 0x14ea4a4c2110461 0x22bc38a494b8a42 0x178a4a6c5070c02)) (q (w 0x237c30648419082 0x18024a8c5fd129f 0xaec300495391be 0x255e21e893892ab) (w 0x11ca38cc71b0e31 0x193c01549598716 0x90c42382408c9f 0x8fe11f8540908f))))) (q (q (q (q (w 0xe2c4adc8830c19 0x257e3a785e692bb 0x8ca4b0c2e90c1d 0x1152378c6f11132) (w 0x258e2f0889991ca 0x17724b2c43d120d 0x224430642298452 0x1bea4b4c5e112cf)) (q (w 0x11b429d896b8e4e 0x17724b7c38b12db 0x144063497190ae 0x16162c282ae92e7) (w 0x1aca4bac7270a75 0x1ab412146b38d96 0x241412a89778eca 0x25d43ba49798422))) (q (q (w 0x19ae3a9866a92eb 0x1bf438d87770c19 0x25f610f85dc92f7 0x23a377c7530ddd) (w 0x11e05380a9008e 0x199a047c2130461 0xac04086510e76 0x17543a8846c8ccf)) (q (w 0x260607488c692ff 0x260e407847d0fd9 0x192a4c2c35d07ad 0x1d4449c464b8eb6) (w 0x38c25347519236 0x12941b283d69237 0x2c11443658946 0xc3401949878012)))) (q (q (q (w 0x84c10887aa9313 0x263618d80329317 0xca4c7c31d0c35 0x14124c8c61b061e) (w 0x1d042ea4993873e 0x86417282408e83 0x8c16e425d84ba 0x25d430749958042)) (q (w 0x14c449649758ba2 0x180406a8506925b 0x265e3b287170982 0x26662f2893d08e9) (w 0xc86191802d0641 0xc8e07183f10049 0x22ac4cdc4a103ae 0x9424cec4470c0e))) (q (q (w 0xba43d6499f830a 0x268e425860f1343 0x269610c82f30529 0x1b4a4d3c1810491) (w 0x14c29b46d38eb6 0x14de2e7847280a7 0xca4d4c43d0ff5 0x39c09b49ab8226)) (q (w 0x14ea09bc345067e 0x52c0b145378a6e 0x26be20c8032935b 0x25a24d8c1bb054d) (w 0x1d842ff49b3899e 0x12bc2fe47618ec6 0x4c24480a6936b 0x5440a782a6936f))))))) (q (q (q (q (q (q (w 0x26e624485f682a3 0x1b3a4ddc5d31271 0x188400246cf8e96 0xb4e16986068c43) (w 0x18044dec8af0ded 0x91446b8474937f 0x2706108807b04b2 0x17324e1c1090689)) (q (w 0x12bc3fd45118a22 0x2fe05f800c8ff7 0x191a4e2c5db0551 0x8ca323c01d0e22) (w 0xb3411949c781b6 0x136c308405f80be 0x272e16686009393 0xe2c4a549cd8982))) (q (q (w 0x14de1c58536939f 0x92325c64b0055 0xca4e8c5930b2a 0x14624e9c5a50b46) (w 0x43c15449d5885a 0x1d863b0874e93af 0x1cba4ecc0df0681 0x4bc019472f8ec6)) (q (w 0x1a863a986a093b7 0xd024eec89f124d 0x4c054434193b6 0x277e46185e493b7) (w 0x1d842f249e18eca 0x1cce39e87328ec3 0xee24f1c25910d1 0x103c2e649e58026)))) (q (q (q (w 0x6840ea89ac93cf 0x8c17049ad8346 0x484135833093d3 0x18743ad868093d7) (w 0x261230ec00502be 0x14c443b468187de 0x261614589b690ef 0x150a4cfc221133d)) (q (w 0x9ac04b49b78a42 0x1460288052812f 0x12029c2590d85 0x189c00246258c4a) (w 0x18a631480048c4f 0x72002c62b0009 0x190c00e462b8c8a 0x76324801c8c87))) (q (q (w 0xaa322c6510055 0x195c022402b8ca6 0x11632c80448c93 0x14aa0a4c67f0291) (w 0x1c7c29546518e3a 0x194e3a285d48a57 0x175232bc73f0ba9 0x1d1c2ea46598e86)) (q (w 0x17563a485d48cff 0x1bf20a4c73d0291 0x1c6c38346c38e36 0x192638d86488dfb) (w 0x1aea337c6cb0cdd 0x1b2c02246bb8d96 0x1b2e3b78700808b 0x1ada32bc76f0cad))))) (q (q (q (q (w 0x1d8c38146b78ec6 0x1c0e3b187408e03 0x198a32cc7530cb1 0x1d6c34746638eb6) (w 0x19763ae865c8d1f 0x1b82348c75d0d21 0x1d7438546e18eba 0x1c2e3ae87348e0f)) (q (w 0x197a31ec74b0c79 0x1d2c341465f8e96 0x18963a586248d07 0x18aa313c73b0c4d) (w 0x1cec322462b8e76 0x194639d86508c8b 0xaa314c7110c51 0x1b04334402b8e22))) (q (q (w 0x1636080048cd3 0x1f2200ec6c10039 0x32360c7cb095e 0x157c2f942238446) (w 0x1b0636085fc8e23 0x1c6e3db82830f15 0x31a234c4690489 0xaec2ff471d8042)) (q (w 0x1eca360c6c10e3f 0x202a39ac78700f6 0x177239dc813095e 0x13e239ec4490a66) (w 0x184227cc4fd005e 0x23643d544fd85e6 0x14bc006473f8f86 0x43c06347418a62)))) (q (q (q (w 0x184427e89a08e87 0xba417987ac8e8b 0x1cfe3a2873e8e8f 0x55a3a4c5210a79) (w 0x11d23a5c1ed03e2 0x10541dc475380f6 0x12bc407440d881a 0x864120475b9032)) (q (w 0x207426588108ebb 0x135426f88088ec7 0x96c3ca47638ec6 0xba43ef476f84e2) (w 0x9b413887968f93 0x206621e8470901f 0x1e8240ec9670bc9 0x27b640e89a184e2))) (q (q (w 0x1c124f7c6731085 0x34c24b84570dde 0x191433e81230196 0x12ac28285070caa) (w 0x19e409149f1886e 0x1d8c4f6882293e7 0x132c40949f5904e 0x189437149f79016)) (q (w 0x186c4fa46e38792 0x48c315867c93eb 0x27ee2c4860493f3 0x62a4fec7030ee1) (w 0x59c0cb49ff8442 0x17bc12781f50a9a 0x9f41a2826f012a 0xba43db87df13e2)))))) (q (q (q (q (q (w 0x1cc08c80f105ea 0x11c4283861109fa 0x1a1c37b87150ee2 0x199a04ac43d0956) (w 0x223c30884fd05ea 0x100c1cf85050e26 0x27c2343c46d08e2 0x1c4c30882f505d2)) (q (w 0x27c636188d50eee 0x1b4c30f85250721 0x100c369c36f0d9a 0x27c423686871403) (w 0x18c02e80af07b6 0x18fc24b849506a2 0x2254380870308aa 0x202c255843d012a))) (q (q (w 0x1d8c3d08813104e 0xb6c2cb40958426 0x1ffa1a8c6050c0e 0x32c0594095812a) (w 0x2ca2cbc0f1007a 0x2543e6468793de 0x280204ac9f50c36 0x14141ed839f00ba)) (q (w 0x18fc2368357092a 0x1964380871908aa 0x1dc43bb86ef0df2 0x12ac10986110ee6) (w 0x202c21a8813104e 0x27c614485f08c7f 0x18fe3ff87630c7d 0x1f324fac2130e05)))) (q (q (q (w 0xf84369463f8c7e 0x115c22a805d073e 0x207a369c35707fe 0x14843714a018b4e) (w 0xf64371ca010a4a 0x1b2c24b84950162 0xffc1ab86d30dd6 0x5221abc4ab0a0a)) (q (w 0xf240b6815b0352 0x1b7c325861f0102 0xf841b786cd0cc6 0x18c02e834b073e) (w 0x1bf422b8455092a 0x195c33f86530dd6 0x141c1ff80f106ae 0x1c5423684710a0a))) (q (q (w 0x10d410984ab0dee 0xd6420186e28293 0x11541ed845700ba 0x14368416d8956) (w 0xff437141a986de 0x11b446a87130a0a 0xd6402e83db02da 0x1c0c22b8455092a)) (q (w 0x10d40a488950e02 0x204c40584ab0426 0x14120a4c7ff0f42 0x5b638c846d0da6) (w 0x5221abc4cb1015 0xb8c31f87cd13ee 0x157c2f64095812a 0xd6624089f08293))))) (q (q (q (q (w 0x92a1edc0b10d51 0x17c21fec20f00e6 0x198e240863f8506 0x17c413e82830f01) (w 0x1b7e13885e48d9b 0x1b8e17b82f50c81 0x24e43db827d1239 0x148440f83590f16)) (q (w 0x17c24f8c3511042 0x64424082410e36 0x27ac047832f0f16 0x1f7c17482690566) (w 0x1be432c863713e2 0x1dcc3bc86a10d5a 0x10f44f688230c1a 0x204c413880b0426))) (q (q (w 0xa3c04a88250f42 0x6ba04ac76309f2 0x27b6347861f0a4e 0x18324f8c417072d) (w 0xa242fb4a018ee2 0x280e31b87788bef 0x1d32502c43512b9 0x5b432c48e191c2)) (q (w 0x1dcc3bb86ef0df2 0x5c43a4416d886a 0x28260ae8230940f 0x107c28242b7856e) (w 0x259c2f144ad895a 0x5bc0b588449417 0x283e2218702941b 0x1fc2508c8f90fbd)))) (q (q (q (w 0x11143124a138aaa 0x10e421d861e888b 0xade10982b6942b 0xd7448d4a1784e2) (w 0x11f41fb8379004a 0x75c223845f08c6 0x286602487429237 0x3a401283f1094e)) (q (w 0x75c223899d1236 0x1a0248dc6070c0a 0xa3c48d4a1b8822 0x18144cd84a29237) (w 0x246c3ff499b8c0e 0x183248dc095104a 0x111c4cd8a1d8992 0x129c50c8462943f))) (q (q (w 0xb6c16c83f107ee 0x287c3b989df101e 0x111c14787a71336 0x208a4cdc6070c0a) (w 0x287e3b98a1993be 0x287c30684c91339 0x9c4411499d8c0a 0x1ffc4cd899d143f)) (q (w 0x3c1d4499b904e 0xa5c01b80b48753 0x19ce3398691035e 0x267611980cd0529) (w 0x25448d899b1049 0x266e341815e9237 0x84c15c80650465 0x288e21a86589443)))))))) (q (q (q (q (q (q (q (w 0x8ca512c43508e1 0x1b1603189eb0d8a 0x189421c85270cb1 0x19d433b8695035e) (w 0x7e40ad805d016a 0x8cc14a829303ee 0xba4159832f011e 0x7e63508a210426)) (q (w 0x1f7a34ac9f90a0d 0x1adc3bc863703f2 0x123c30687730ee2 0x19620fcc7a111f2) (w 0x12ec229890d13da 0xa4c02e80ef0a0e 0x181c1588233052a 0x1c643b886b702b6))) (q (q (w 0xadc51082130eee 0x183401387730d42 0xac4303402785ee 0x1a840fc8027011e) (w 0x13543d0860d0ee6 0x9c1348a10804f 0x195428240278f42 0x1d642f2882283f3)) (q (w 0x223c30744bb8d4e 0x289e44985e493db 0x1f02111c2210445 0x1b12514c7e905ca) (w 0x9c41346c58566 0xca013c91b012a 0x10ec3104095860e 0x9c41244398872)))) (q (q (q (w 0x135451240279026 0x7e626c81f89237 0x149c05a81af052d 0x189432b86710d1e) (w 0x174229890d0c86 0x288411983eb02b6 0x25542ff8a17011e 0x1d3445788c90d6e)) (q (w 0x9c410982bb0e9e 0x11b436986569457 0x84c26a84350a0a 0x1c643b286f90dde) (w 0x12f44aa875f0ed2 0x256e273895a945b 0x194a517c4e70c19 0x28b44094a318e4e))) (q (q (w 0x17422b4a2d804e 0x4fc0af4a338876 0x704443869c946b 0x19c44864887856e) (w 0x28b65168826946f 0x2d2452c8a5142d 0x8cc31580370cee 0x11c251cc213056e)) (q (w 0x1aa251dc441007a 0x23c15b8a3d82b6 0x188c4658842947f 0x273417a82f7056e) (w 0x29063b98955097e 0x65a25dca190976 0x1d920bcc55702f2 0x12ee25d85579432))))) (q (q (q (q (w 0x249a50cc7651481 0x1cdc2c74a418ee6 0x15c40d74a438c8e 0x1aec3bc860c948b) (w 0x136452286bb852e 0x19c01d864b0cb2 0x2434315868f0cc2 0x27342ff84bf1472)) (q (w 0xadc17a82f712aa 0x23c0ad82130466 0x5e2523c2bb0d42 0x107c29081fd0022) (w 0x12fc01d850b0cb2 0x188c33980670246 0x1a1434d872d0c7a 0x193c42186610cfa))) (q (q (w 0xadc34486450056 0x23c0ad82130466 0x1422091c2bb0d42 0x7e432a84bf13f2) (w 0xbcc17b812309b2 0x1a8415b82e905ea 0x1c643af888f0d6a 0x141a091ca470ed2)) (q (w 0x48c26080d309aa 0x123c52387690e32 0xaec10982330bbe 0x10fc32c41238d42) (w 0x2434347815b148a 0x1aec350805f097e 0x243451f864b09b2 0x25542ff84bf1472)))) (q (q (q (w 0xadc04782f505ee 0x1a84119805900be 0x15ca0bcc2bb0426 0x19cc1df858b0a4e) (w 0x193c42186250c46 0xbdc10982bb09b2 0x1ad4447860d05ea 0x5e43b3875f0e66)) (q (w 0x17c047815b056e 0x84c350823300b2 0x290409181798576 0x287c091c4bb091e) (w 0x11c20fec027145a 0x1e2a1dfc0350882 0x107e17486cd0902 0x107c3a383590ef9))) (q (q (w 0x7f43ff82f304de 0x48e51680270246 0x141a0fec5590f45 0x1e8220fc7690e32) (w 0x84c44341238246 0x1adc51c82948977 0x183c3b987710d42 0x84c15d8955097e)) (q (w 0x27b43af463d89b6 0x17a339c63d0c8b 0x267233ec9cd107e 0x1d943af86a10d6a) (w 0xd543124689939a 0x3dc0ad847508e2 0x28ec03380b5046e 0x26c007842086ab)))))) (q (q (q (q (q (w 0x3dc07780670a12 0x28e437386610052 0xa54311862b006e 0x1a8435b87190466) (w 0x1dcc3b887770cd6 0x12fc25d863d0c22 0x84c15d89550bfe 0x223c33986108977)) (q (w 0xaec344463d8ebe 0x18f425d86738426 0xd5225dc48f0ce6 0x190c315865f0cee) (w 0x27342ff84bf0382 0x123c10982bb12aa 0x1adc14a8293115e 0x1dcc3b886a10df2))) (q (q (w 0x12ec13784d50c22 0x190a1aac2130576 0x4fc25f84bb9336 0x23c4aa8293037e) (w 0x1dc435088af0d6e 0x19cc26a86110ee6 0x8da31ec2130576 0x19ce000803702be)) (q (w 0x19cc0338a35046d 0x17c2339c2730382 0xe2c0fe46898902 0x28ec05a80f708ea) (w 0x22242f8847d0f32 0x9ac12c87970f2a 0x19cc3d386890ef6 0x18ac32f86830cee)))) (q (q (q (w 0xa4c25f81c10c86 0x25544e685ff052a 0x1a8437c88af0d6e 0x135430887730ee2) (w 0xd543cd863d04a6 0x84c01382bb0246 0x195a091ca2d091e 0xc02185510ca2)) (q (w 0x1d6405a85e30002 0x163434e86a7052e 0x19c400e82b70382 0x131c384870f0e1a) (w 0x10e1f582130576 0xadc0e2869f0331 0x18ac386419982ba 0x48c40941fd898e))) (q (q (w 0x40426988428247 0x10741c383a286ab 0x11b41a783708747 0xd5442183870746) (w 0x48e0918826869f 0xf607b803d0169 0x202c07bc4cf0c19 0x25543af888f06ab)) (q (w 0x18421b8c7ff097a 0x12bc267895511be 0xf6422184948747 0x141442186230c42) (w 0x255220ec4cf03f2 0x134e40584af0aae 0x286433181790f0d 0x27ca0bcc2f30f66))))) (q (q (q (q (w 0x7e4283864b01a6 0x1da438c875f111e 0x16420e455792aa 0x223c38c85570cfa) (w 0x25543af87690d96 0x56c0bc84af099e 0xaec04782b70466 0xba417a82f70426)) (q (w 0xd3a0bcc37109a6 0x66431186430d9e 0x17c42a68983001e 0x198c13e88890f0e) (w 0xfac25787b30fb6 0x1dac3608955139a 0x1a7435386db11aa 0x134c2ef81790d46))) (q (q (w 0xbdc17982f505d2 0x5e61b88451051e 0x9c0bc83a31015 0x20620bcc8130246) (w 0x2552049c5070126 0x12bc2678199929e 0x5e415bc79f0f3a 0x1fea0bcc123004e)) (q (w 0x1d8c306434f897a 0xd3c4aa875f111e 0x13543ad819886e3 0x5e413880270246) (w 0x1ecc33187868747 0x10742578198883b 0x9c1b884d50746 0x5e413782570246)))) (q (q (q (w 0x48c01382b71026 0xf943204027904e 0x17f428281f9057a 0x184417a82f70c02) (w 0x306060800c8247 0x5e617b82f51085 0xaf42ff81c10525 0xade13888a483f3)) (q (w 0x1b1215ec3630019 0xae448843718426 0x56c11a43a38426 0x84c15c89c6883b) (w 0x134e07084628573 0x155e070804900dd 0x18f628483e30a0d 0xca328c10f094d))) (q (q (w 0x177232fc5b30b6a 0x19f611086738a6a 0x1a6e17482b313d5 0x32328c6510941) (w 0x1a6c3ef469f8896 0x1b0624487108d77 0xdc2362c43508d9 0x12bc4aa437184d6)) (q (w 0x1b3e21f846c8d9b 0x240a384c83f0465 0x1a84119470f84de 0x1cb60a38a448e23) (w 0x65a3adc44708bd 0xe0c367476b83be 0x1e9e2ab84628707 0x1fee1ae83ef06f1))))))) (q (q (q (q (q (q (w 0x2066292816b0a79 0x17fa04ac3090129 0xafc300483f8392 0x173c23642bf8982) (w 0x7437448878a76 0x24462908702914b 0x19224c1c63b0021 0x10dc109805d0162)) (q (w 0x267623c85f09337 0x145a481c26b1205 0x227433f49c78266 0x138c515804293d7) (w 0x1adc17b82f50dc6 0xfac46482710572 0x22bc4aa82bb0bfe 0x1dcc30640438e9e))) (q (q (w 0x1b8e33786fe89c7 0x28fa4f6c7730c1d 0x3440fe49f380ba 0x287e0a0815e9433) (w 0x28ae09f81bf035d 0x28461748a111049 0x202a516c437092d 0x28e63068a3589be)) (q (w 0x22ca51fc4791109 0x1b7c15b874d0086 0x284401388230a02 0x16410b82328087) (w 0x604140819e856f 0x90c0f282448dbf 0x101c08088429423 0x8cc44d8456948b)))) (q (q (q (w 0x291244dc2bb096a 0x42409a4a478c46 0x292e2e882309493 0xbb410889771091) (w 0x7840a181ac92ef 0xaa40e782ae835b 0x218e43186aa949b 0xe6a527c42f0a39)) (q (w 0x10bc1dc435b86b6 0x18c37884588737 0x12ac4284a51886a 0xfdc0124a53886e) (w 0xb5630282d505ae 0x211252ac6b30ba9 0xeea52bc38d071e 0x1b5c1d34a598aca))) (q (q (w 0xe2c2a9800f0a7e 0x25ae4b5853e8daf 0x1f43124a5b88e6 0x29760b88523048a) (w 0x214252fc411094d 0x219e21a893910ce 0x17ca530c6570ebd 0xc1430d4a638ad6)) (q (w 0x1bb6376850694cb 0x2a405281050271 0x18c49889388273 0x1b0c48c4931886a) (w 0x132408c851894cf 0xe9c483809d0836 0x1a9436d88d50cda 0x18c21a86a30d3a))))) (q (q (q (q (w 0x2761c5800f0a9a 0xaaa351c6e30131 0x241236dc115021e 0x8ca371c5e51162) (w 0x93a534c2c500ba 0x1d82535c17f060e 0x195c3a64a6d8576 0x29c6031889a94df)) (q (w 0x11c2539c4f30c35 0xa2443d407f80fe 0x29c621b8a7090f7 0x912533ca670d61) (w 0x111c2314a758d66 0x24f649e847294ef 0x1dc1214a798bca 0xdc059407785f6))) (q (q (w 0x29ee2b285f485f7 0x10dc48484df126d 0x18c3788908926f 0x29f62b3828c8de3) (w 0x1a9446a866d0239 0x18c52882330d3a 0x15842f9411d886a 0x179445f833094ff)) (q (w 0x28f60ae8a3c917f 0x9040c882c5065d 0x1a8435686370462 0x84412a87730ef2) (w 0xc9a0c8c2c505da 0x22bc4824a8183e6 0x2a16203853a9507 0x2552543c1b9055d)))) (q (q (q (w 0x47c45f4a89897a 0x17402248bf8586 0x8c40e1832e808b 0xb0450441c38582) (w 0x10dc25a84568583 0x2a2e25a86009413 0x1aa2546c36b0d51 0x10ec3814035806a)) (q (w 0x4f4118421d843a 0x85c381413d828a 0x3cc07a86108877 0x2a3e20c84a081e7) (w 0x24d236fc5610dbd 0x132c2384935897a 0x137c3084a91887a 0x2a5617886409527))) (q (q (w 0x238a54bc4df08e1 0x10f454b48e380e6 0x2a660f8818a952f 0x2a6e16484b90c01) (w 0x2a7621e84cb08d9 0x170c28c4a9f8716 0x2a8626f860c8b87 0x17d2551c10b0111)) (q (w 0x120c53d4aa58ace 0x23964728458954f 0x17b20a4c4830291 0x11c2554c5650906) (w 0xed2555c473080e 0x14121dac42f0ab6 0xbc430a4aad89aa 0xd0a557c4e90c2b)))))) (q (q (q (q (q (w 0x29bc2f04ab181ca 0xfde1fb83789567 0x902367c34b0d9d 0x22aa55ac21104aa) (w 0x189252fc44714be 0x173210dc21d0436 0x11dc289421d8416 0xb5c4634ab7885e)) (q (w 0x1a1a16bc6070c0a 0x126c24a80f901a2 0x110e22184448d0f 0x111643e88d5110d) (w 0xcba43ec1bb0b0d 0x11a2443c7790c6e 0xa042f744698ba6 0xad43d54ab98ace))) (q (q (w 0xac34281769577 0xee41ad83ba82ef 0x107610a841c86b7 0x136027804d0bb9) (w 0x13e21e89fd1525 0x1a1638186ab10d1 0xfda4fec2191461 0xd841bc4abd86c2)) (q (w 0x2b064a0860e957f 0x25ba561c0c5094d 0x1dd44934ac5886a 0x22942104ac78e4e) (w 0x2b2606282ac914b 0x21a2565c3d30941 0xad42ff4acd85da 0x21ae227886a959f)))) (q (q (q (w 0x269a568c88f145d 0x18c11c4ad384f2 0x8444318acc8473 0x2b5612f8063058a) (w 0x93a56bc44d0bb9 0x11524ffc24b13fe 0x18021b6c4c306da 0x2b6e1648ad9898a)) (q (w 0x11c256ec43512c5 0x241a56fc61101fa 0xcc2570c43d09be 0x16443024ae381ae) (w 0x7140e5833295cb 0xcce4a9860e838b 0x278a573c00900dd 0x84412249e38422))) (q (q (w 0x2496172892495d3 0x24e2575ca750e55 0xbb455a446988d2 0x18c12c823295db) (w 0x2bc64f085fc95df 0x922037c00700dd 0x2522579c21f062a 0x2a8a4a4c2c504aa)) (q (w 0x102c1dd4aa38096 0x70439643b7876e 0x1cb613c8a6a8817 0xb0243ec53510f9) (w 0x96449842c184d2 0x25de12a89769263 0x9a535c21314e1 0x84c44d4a718c16))))) (q (q (q (q (w 0x10e0c780429137 0x24c210dc5d10435 0x97c56649318422 0x226e21b889a959b) (w 0xca369c5cf0da5 0x4c0d04af583e2 0x263618e898c95ef 0x21a257cc11110f1)) (q (w 0x53c0c5486390c6 0x2bf61408afb855e 0x92257fc0e905c1 0x1bb44284b0182fe) (w 0x28c44a546ed8242 0x1ff425a88089607 0x16e4019434f869e 0x2c1e53085fc960b))) (q (q (w 0x2c2621784830a25 0x2b3c585c8df0c25 0x2c362758032959f 0x26220f7c41503dd) (w 0x15a42e64989861e 0x125407d82fa961f 0x4cc28d40fb8932 0x12662b48af685f7)) (q (w 0x2bde0f981150065 0x32588c4b50bf9 0xa1c5524b13844a 0x5c42a9853e954b) (w 0x2c5e0458116962b 0x2c662a581f10311 0x152a4ebc11513ad 0x249a57cc24d15f2)))) (q (q (q (w 0x2c6e2f0874d111e 0xca58ecaf504a1 0x74c0b14b1f89ee 0x10d453785e49643) (w 0x1e842a8881e94df 0x2c962d280329647 0xb3e16882cf0049 0x29ca0dbc1b70065)) (q (w 0x29ce01982d1861e 0xca593c5af0b5a 0x27c42a54b298b5a 0x36c1f5803493e3) (w 0x21240e18233027a 0x18dc1208243120a 0x1de435086ad115e 0x84430787730ee2))) (q (q (w 0x231201ac2c504aa 0x2924289413d88fa 0x99c3d648c58a3a 0x9843be4a4984ea) (w 0x17ca524ca490f02 0x2cae2b5847d0502 0xd2596c44f0019 0x214a01ac2ed0a46)) (q (w 0x22ac429c4a1017a 0x214c2514b2f888e 0x9360c0824c90a7 0x1782598c5af1651) (w 0xca49ec435127a 0x26d2599c5bb0b7a 0x12bc4a64b35915e 0x2ce63418642966f))))))))) (q (q (q (q (q (q (q (q (w 0x2b4a57bc41915ed 0xbfc1544ad395f2 0xc4418980329677 0x1f0c44d87e6967b) (w 0x2141274b3f80c6 0x158c1c988389683 0x2d0e18e80329073 0x2ca5a2cb230bd1)) (q (w 0x263430d4b478ce2 0x2d2e25a89049693 0x6f2509ca130f41 0x87c15789d7039e) (w 0x2b41ed41cf821e 0x23ce21788f287b7 0x111c52f8681094d 0x1bdc3558468969b))) (q (q (w 0x82c2ae81a088d3 0x2c0e2908b02969f 0x14f25a8c3f30a39 0x11345654b5382de) (w 0x8401182de9597 0x44408582ae85bf 0xf8e1f181fc96ab 0x204a5abc4130941)) (q (w 0x13544094b59897a 0x17725aec82716b7 0x23ac3084b5f8a62 0x1534475c8271046) (w 0x2084290881e96c3 0x20cc26a881a96c7 0x230c2f0882296cb 0x2d9e413860f0ee6)))) (q (q (q (w 0x16b45b4c54d05c6 0x2db640785e896d7 0x2dac5b7c56506f5 0x1dbc2f14b718016) (w 0x2dce26488ea8edf 0x208440f89cf0fe1 0x1dcc5bbc72516eb 0x15344138b798c22)) (q (w 0x21f42ac856505c6 0x16b422384a10992 0x2dac2b2837907de 0x12925b5cb710016) (w 0x10642524b7189ea 0x2c1be8021018e 0x2dac01788ff000e 0x2d665ac87fe96f7))) (q (q (w 0x20025bec4350f8d 0x17825bfc8030a42 0x84c39048e591ca 0x117a5c0c7cd0e43) (w 0x2de43ea4b83875e 0x248c3fc4b79804e 0x31c52f4923905a 0x2c00383790042)) (q (w 0x2e160178b6b16f6 0x1f32070c0e1018d 0x38422f4b87804e 0xbc223800714be) (w 0x2dac5bd8b85075e 0x45408684a496d7 0x2dac47f887316f7 0x183c4a08a06970b))))) (q (q (q (q (w 0x1e8440f88210f6e 0x2e2618c80329283 0xde20dac1b502ad 0xaec3e64b8b9706) (w 0x45408688aa971b 0x2dac5c28873171f 0x2dae1128b5e90e7 0x1f7a5c2c2c50ec1)) (q (w 0x22bc2ff8b91858a 0xfcc1bf4b938ee2 0x2438e4b95875a 0x17721bfc37b06fe) (w 0x38238ec00d06c2 0x217425040e18092 0x2e5e47f803309ea 0x2e1a42fc8ff10bd))) (q (q (w 0x12842758b730ad6 0x217c1bf803310ba 0x2dec171854d172e 0xdfe43981f311fe) (w 0x20dc3de82550fc9 0x314150871c90bf 0x23fc439885d094e 0x314006437f86fe)) (q (w 0x2e5e42e84a716e7 0x12841f7835d1715 0x2e2e08680e1088e 0x18645ccc37f169a) (w 0x1d543938b749737 0x1a042504b9d8bc2 0x2e7e1bf84470062 0x2e3c5cd81f30649)))) (q (q (q (w 0x1fec250432586fe 0x111c5b485651743 0x13244428b6096d3 0x159c2ac8b7896c3) (w 0x13245b083af11d6 0xdfc171854d16d2 0x1eda475c3251736 0x13fc5cf4b6184b6)) (q (w 0x2e3c47583290062 0x2e62475cb9b06fe 0xdfc5c78307161a 0xca2192c8eb064a) (w 0xdfc5c7832503e6 0xd7400643259736 0xa84223871c91d7 0xc944398b4d018a))) (q (q (w 0xacc14a40c586fe 0x24e43bf43258426 0x113c561437f96fa 0x2b0e01984110e3b) (w 0x23ae43588eb0941 0x7cc019885d151d 0x1e2a5b4c8ff16f6 0x2e0a133c7b704ce)) (q (w 0x128425187fb01c2 0x2da45c789af088e 0x128a5b4c1f310e6 0x2de6086800d089e) (w 0x2b2c5c1c86b0019 0x2da406288731597 0xcdc2f840c595ee 0xc419443378a36)))))) (q (q (q (q (q (w 0x21ce02a800c8653 0x2da63e6868b0fbd 0x16de187830d0b6d 0x1dfa5c7c1570019) (w 0xbc1944b9980f6 0xc5c18c8b288653 0x2e6e0d98586862f 0xde25cfc9050fbd)) (q (w 0xb943ef4ba38aca 0x2e9e3e687b7174b 0x208c3ff8b5915b9 0x16bc4324add904a) (w 0x2ea627a88a090cb 0x3145d5c8650c35 0x1f263e487cc975b 0x2e1c1d783ad0a25))) (q (q (w 0xeb65d68ba10ad2 0x2ebe3db82f30f99 0x153441389691045 0x2ece5d68bb18992) (w 0x43c07043ad875a 0x2ede17987b0976b 0x31c0818515170d 0x60c01940c7894a)) (q (w 0x282a0c1c249001a 0x13ac0c1882304a6 0x13244138b8709de 0x209c5d78b668307) (w 0x15a401080c70306 0xdec5ca88ff075e 0x176c223844f06fa 0x3142a68bad075a)))) (q (q (q (w 0x12845da84a6818f 0xeb64078a0a8307 0x293a227c2bb052d 0xbb43d54b67825e) (w 0x13bc5864bad8f86 0x2ed62098680961b 0x18344134bb98942 0x1d345dec88f1777)) (q (w 0x2f0642587b6977f 0x17825e1c1ed0b0d 0xb943ec4bbf977e 0xdfe1bf87aa978b) (w 0x1ec25e3c4351271 0x18c4724bc5978a 0x2ac60748ab091cb 0x2f263d789070f71))) (q (q (w 0x27625e5c38b1629 0x2ec01249d981c6 0x6c62c181b1094a 0x1e325e6c9390f1d) (w 0x13d43404bcf9272 0x2e3a5e8c4a3094e 0x13ac2504b8f95ea 0x13543e54bd387a2)) (q (w 0x6de0db8b8e97ab 0x1462547c3d1151d 0x2f5e27784a50206 0x12925ecc435100d) (w 0x1f825edc1130216 0x248a5eec7cf05d2 0x28a43ea49238e4e 0x12e025800c9453))))) (q (q (q (q (w 0x942445c88b0751 0x144a04fc249013e 0x248c3294bdf89d6 0x2f6410c81710a42) (w 0x20bc41687a90f82 0x5c412e47a98faa 0x20be585868a84bb 0x176c253865112e5)) (q (w 0x25ce5b780c69247 0x117c0c18b051769 0x16e40284b05888e 0x13dc27a87430066) (w 0xde45d08021094e 0x2c12585c4470ff6 0xebc30d84f509ee 0x2c1606289731616))) (q (q (w 0x111c49185450bb9 0x1fec1bc837b0042 0x15160638b050abe 0x15942afc7fb0305) (w 0x25cc23c875b088e 0x61c1244923818e 0x111c0c1845e960b 0x13fc2d180508307)) (q (w 0x128425386510e86 0x15945d187fb0042 0x31c4b984470a8a 0x2f6c04440519246) (w 0x1442b08b868e87 0x1462a280c71246 0xca063c1b50065 0x13bc25241b59786)))) (q (q (q (w 0x1d2c01945458186 0x1edc17687de8e97 0x1f7c17689409247 0x6ec15749418f6e) (w 0x2c2e10887b692e7 0x2f7c3a54bc38e06 0x2b742a285db0bae 0x2e541b4854d165a)) (q (w 0x15a40b283af11fe 0x111c1be802306f6 0x2dba0b2c60500a2 0x17720b2c165088e) (w 0x2ee21d7c00d044e 0x30c5d4874b82ca 0x2b76028816517a2 0x1d2e56e8bb10e95))) (q (q (w 0xa6c0e9884f171d 0x213e0d980c310d6 0x6cc4278857054d 0x1284251885307a2) (w 0x1d2c0b28051018a 0x2b760898054909f 0x161a4b9c22512e5 0x2b0a14ec4a7053a)) (q (w 0x94074800d15ba 0x215415781b30372 0x2b0e14e849d12e6 0x215624e88550551) (w 0x16124d8c2251361 0x2e5c2c2c5d9093a 0x21f424e897295bb 0x1444278855093b))))))) (q (q (q (q (q (q (w 0x12745cb874b018a 0x314028874b109e 0xa741f78ac2965b 0x213c24e8b2d15ba) (w 0x1d2c0b28051018a 0x26c442a8b96853b 0x26c45c180c500a2 0xeba3a5c051018a)) (q (w 0x14424e81650b0a 0x14424e8b97018a 0x14d40db40c5818a 0x30c0e983d1001a) (w 0x128425188530536 0x1443a580c510d6 0x2ddc271405182ca 0x15942ac8827018b))) (q (q (w 0x14414e84c90a9a 0x1edc4a287a0836f 0x19445d481b68537 0x1460b280511436) (w 0x209c5ba8ac71025 0x12841f78ba2836f 0x14614e816500a2 0x11343288a8f0369)) (q (w 0x6d65ac860082cb 0x241a14ec5ab135d 0x2f1c3c043af886a 0x12762d5803287df) (w 0x1e12271cba50f99 0x12823a5c7b1122e 0x1441ae844d1766 0x209c26480c4909f)))) (q (q (q (w 0x1dc445781b4818b 0x153406248558c1a 0x59422686511752 0x1594028835d06c2) (w 0xd0a062c84f0ab2 0x12f43d8484f8406 0xe2c3f849178f6a 0x2a3e2778032935f)) (q (w 0x1282561c4790a2d 0x144226835d018a 0x1ebc12e87d680a3 0x3163e287990fe6) (w 0x76256ec2cf0555 0x26c40b08209059e 0x2da20b0c2cf0366 0x28a20ecc771115e))) (q (q (w 0x30c25442098e8e 0xb823a3c44d0066 0x224c5b641d383a6 0x2dbe1658600965b) (w 0x224a427c301109d 0x10d44ac4b7785c6 0x2b261138ac892b3 0x2cea4dec9bd1209)) (q (w 0x15fc1564b3b843e 0x214e42984a50bb6 0x176c226886f0559 0x2c4a38ec71d094e) (w 0x15fc1e982ad1592 0x2cea2bfc2cf0e3a 0xf84211471d859e 0x26a1d2c3a5074e))))) (q (q (q (q (w 0x5bc3b5409b81ea 0xaec109829281eb 0xbdc2928176874f 0x224c469854105ea) (w 0x5de1c587550e4e 0xe9204dc0ff0135 0x22aa07fc62d0dd2 0x8fc29b43a58f4e)) (q (w 0x148c29d423f8716 0x14de041800c8847 0x18b601784ef06c9 0x1c0c0a2821714ad) (w 0xeb40f2810108ce 0x1c9c3a787491296 0x2d8c40f8b6d0eaa 0xeb62a68821165a))) (q (q (w 0x1d543938b630535 0x1af2233c81f0ede 0x183c20381010086 0x1c9c447894b16a6) (w 0x178c50587550e9a 0x8ec5b187a104e2 0x1534410881f08ce 0x15e21d6c3ad0656)) (q (w 0x8443814467835a 0x1dae06f81348af3 0x10e421d476f8206 0x101c0808a45141a) (w 0x223c3a78a0b0c1e 0x206429d853d0e9a 0x9c42f187550e4e 0x10e609988f2880f)))) (q (q (q (w 0x117221dcadb1529 0x101a3d3c44708ee 0x14f429d816f071a 0x1ffc2f087550e4e) (w 0x189453482fc880f 0xac32786bf14ba 0x148c2e880430202 0xb3456c402b8a4a)) (q (w 0x187c05b804485fb 0x130c48440458ce2 0x11431d890d0022 0x15040ca815d08d6) (w 0xac0b781df01ea 0x183c0218101145e 0x1d64138839d091e 0x1c9c31988c9112a))) (q (q (w 0x173c3a685990eaa 0xbf429285230ba2 0x15342f0874f115e 0x20943ff854d080e) (w 0xae1f485fc8023 0x42022c3cd07f1 0x15342f0874d111e 0x2de08680328023)) (q (w 0x207c3d08ae50021 0x1802008c3ad0ada 0x1d3c45782c915c6 0x1120cac7590c6e) (w 0xb2430040458b26 0x210c31181df8982 0x25a2203c4d909b6 0x4600884db8a9a)))))) (q (q (q (q (q (w 0xfe2034c0690019 0x164c1e6842b06ee 0x1443d3856c8857 0x15fe05e857e8b27) (w 0x140c25f81c5080d 0x183c424890505de 0x164c40988250fbe 0x223c3a788af0022)) (q (w 0x178c3ac86370e9a 0x140e2a687a104e2 0x183c1718161165d 0x15b421584c90a06) (w 0x442c980270f9a 0x178c3a6888f075a 0x282c2a687a104e2 0x2b943d0854d04e2))) (q (q (w 0x15fc3e64161875a 0x22bc424871f0fbe 0x209413885e30e9e 0x5842c4859113a2) (w 0xeb4008842b0f42 0xca008c56d0a9a 0x10ea0b0c3010606 0xeb63b289ed05de)) (q (w 0x208a215c1b90065 0x10b402240118022 0x10ee5bb8972808b 0xf4c2d185a50e8d) (w 0x183c17182ae8a07 0x176c2eb8587093e 0x2f4c0618b24893f 0x127e0d9849f0946)))) (q (q (q (w 0x21ac05e843b0019 0x140c022849f004a 0x17845ad874d111e 0x10ee26480510a9a) (w 0x16242ff82b110a5 0x17843a788af104a 0x10ec2ca89d1017a 0xd1a21dc4c90a9a)) (q (w 0x5da24fc2850266 0x1784273889305e6 0x1fc440f818f0a9a 0x10ec3e680110ad2) (w 0x442b4854d173a 0x11143a641779046 0x207c1c5843b8bc2 0x5dc26d44458fe2))) (q (q (w 0x84c3e541779046 0xacc136832e89b7 0x5de57281768a07 0x1a4437081ad1225) (w 0x15a42a68b9c835b 0x4641181770022 0x38c0bbcb4d14ed 0x2b9430288c71302)) (q (w 0x24bc252456d8c0e 0x2754167457f8942 0x165610986568b27 0x2d231dc2250559) (w 0xb9e149829705ce 0x93e13c82ff049d 0x209a327c9810c09 0x14d40ab40118022))))) (q (q (q (q (w 0x1a464fa8a0082af 0x211a35fc5571699 0x181a175c26105d6 0x24ac30747a790b6) (w 0x214e58f861a908f 0x59242dcb5916d1 0x7ea0b2c53307a6 0xd12437c0b51182)) (q (w 0x16840084893850a 0x186c1718b809183 0x186a489c8ab0156 0x1f9c3e9832505c6) (w 0x1f4e45580ab1226 0x1eda489c85b1049 0x24ae3d087df04ba 0x244e3a788af1225))) (q (q (w 0x243438183bf1241 0x12fc109823302b6 0x285c159890f139a 0x1e843ef87cd1026) (w 0x1d3c3a688c911aa 0x11142b48b6d101e 0x11165b48b630a9a 0x1f4a25fc9130bc1)) (q (w 0x15342f0874f0d6e 0x22bc22247d38022 0x23042a685e10e9e 0x12fc41287d30992) (w 0x16bc05b44458a9a 0x262a05bc5ad0c36 0x195c2d6861b131a 0x1d3405b84a30866)))) (q (q (q (w 0x178427688c116c6 0x2de2a68011088a 0x1812222c5ad1691 0x2de05b84bf8b82) (w 0x1f4e40f83af0ffd 0xc5c30d49138fe2 0x219400880b7125f 0x230441040b78022)) (q (w 0x1c9c47a829a92d3 0x1fc42b488650eaa 0x17843aa8727139e 0xc3c59849cf8a9a) (w 0x25a44e7881e93ab 0x4405b88c116c6 0x43407040119046 0x38205bc8ab14ee))) (q (q (w 0x1abc58a40e18206 0x23061c586af84ba 0x1f7a06fc0df0afd 0x21443be496984da) (w 0x28dc01e49cf8f62 0x280621a87fe807b 0x28363f182610f75 0x1e0250bc8690f1d)) (q (w 0x2c5252ec7d9128e 0x23043cd4a699462 0x23063ec87eb0f62 0x1c9c35988d30189) (w 0x2df2062c6530baa 0x262c06284351182 0x2624222881f16c6 0x16b42b385650a9a)))))))) (q (q (q (q (q (q (q (w 0x14405b80110c36 0x1c8a062c61b0b82 0x1f345ba843513ea 0x15942a68b630ffe) (w 0x3140088329147e 0x230656088d28653 0x1ebc21a89fd140d 0x1e643fa87eb0f8a)) (q (w 0x23065b187a91182 0x2de4558b8b016d 0xb8c04a88c1103d 0x159c06280b70652) (w 0x2de2a680110aca 0x1ea2194cbb70f8d 0x11ca3d4c8c1175e 0x1ffc21a870307fa))) (q (q (w 0x234c39187290d86 0x1fc413e8b630716 0x38422f43fd8f52 0x111c45584791586) (w 0x3841fe881e81c3 0x159c2b2854d016e 0x1c0a05bc0c50022 0x10d41c5872312ea)) (q (w 0x2d8c4138b750f92 0x15942a687f10ffe 0x207c00880b7018a 0x11742e58050816f) (w 0x2dc22384790a26 0x15340db40b78022 0x2dc06280110aca 0x1dcc4cb8122816f)))) (q (q (q (w 0x1bdc37c88af0e2e 0x204c5ac8b5b0fa6 0x442b287f10f9a 0x1f7c5ad882e818b) (w 0x4cc24385168247 0x145e361867e87fb 0x1c3a2e5c4870c7d 0x148c4f9409d813a)) (q (w 0x19641b682331442 0x9a44f686ef0d42 0x1e2c1fe87df0f92 0x10d410982bb013a) (w 0x1fc43ff87cd0f42 0x442b280c50ace 0x16842b38b86813b 0x4405b809d01c2))) (q (q (w 0x2dc2d08827104a 0x16dc30d409d903e 0x111c23c845c816f 0x38623e85f0818b) (w 0x1df21feca3111a5 0x11522dbc25704de 0x280c34d471793d6 0x1e2c17483708d37)) (q (w 0x1f3441387ff1026 0x2f5c2bf43718fbe 0x23dc16c83f107ea 0x102428c457f8c0e) (w 0x38c0738365094a 0x27625f809c8813 0x17ba25fc5530f41 0xa1c5c3409d813a))))) (q (q (q (q (w 0x209409188268f53 0xa2c2f941238f9a 0x48c3d4809c8fa7 0x27b2091c82516b2) (w 0x9ac03187a98e22 0x23de32c89ec9183 0x262c3b28a010cb1 0x16845b1885b131a)) (q (w 0x2094091861b0b5a 0x48c30d85ad1312 0x7e450c82948247 0x95412c878092eb) (w 0xd1c0ea851093d7 0x68c0a58b2102c6 0x144a0a5c20b0342 0x299c43441a3885e))) (q (q (w 0x121c3f8878b0716 0x68c3f843478906 0x1ac436184730716 0xd1c3c5807b10d2) (w 0x209a288c253086a 0x1abc4f68b630b42 0x1fc412e838b0d5a 0x144414581a30f42)) (q (w 0xb9410c8435068e 0x1ffc12987df0f6e 0x1f3440f8123013a 0x209c3e488c08347) (w 0x1a7432b8b630b42 0x1e8421a82130e1e 0x8ec3ff87df0e36 0x2740d182bb0502)))) (q (q (q (w 0xaec08e41a38f9a 0x1edc3c587f100f6 0x2c24144898b0f9a 0x94c3ff81a304fa) (w 0xeca04ec123013a 0x247a08ec3810836 0x17da091c21904be 0x27441241a3890e)) (q (w 0x1e04172877c813b 0x144614585ee84bf 0x1dae28c876b0949 0x278a48fc4870fa5) (w 0xca43c288e71286 0xca640387fd0f62 0x218e031825910c5 0x239e4aa88d11211))) (q (q (w 0x278a490c4411241 0x288c3b949f394aa 0x1294209836493eb 0x181c463859b01c6) (w 0x10c2252c09d0c0a 0x1292218c5cd13ce 0xb7204ec09d15ca 0x75c2bf89950812)) (q (w 0x48a204c6070c0a 0x2f643e0821914aa 0x12963ea87930fd2 0x1f643c281230f61) (w 0x1f565e787b88aff 0x1fc24cacb630e05 0x27f63ff8b5b140a 0x141a500ca6116d1)))))) (q (q (q (q (q (w 0x29844aa4a038236 0x27aa502c213097a 0xa3c1044a078656 0x1076138841c8413) (w 0x22fa227c213089d 0x12ac49948bf84da 0x28662908b529267 0x2de2063c225018d)) (q (w 0xb40e74a21822a 0xe3e1c7895a839f 0x73a021c60b0085 0x140453841cf822a) (w 0x218e108886292b7 0x2e1a11fc54f047d 0xb144604a238c16 0x28c609583449183))) (q (q (w 0x8cc11b826902bd 0x190c30f868300ba 0x10bc4f2415f921a 0x2744114683890a) (w 0x14462b3851093cb 0x1cfa533c86513c9 0x9c55c84a513ea 0x299c01385110426)) (q (w 0x1f344f287ff0992 0x44c0848984894b 0x4c2b5840d09fe 0x1a44413440d8912) (w 0x2ae40134691886a 0x2812194c329130b 0x204c41289f5886a 0xca647c88650652)))) (q (q (q (w 0x106427f81151461 0xa2443280270416 0x299e2448a7a9463 0x28c41944a7b8512) (w 0xca64f284a50f9a 0x2d8a252c7710c25 0x13dc27a80330b72 0x2a561a88b629463)) (q (w 0xdc420689fd104d 0x27f63e68a31004e 0x20945ac88e70f15 0x13fc08a89c291cf) (w 0x270e143820b0832 0x2d6448982bb137d 0x1324473840d104a 0x1f3451880270ffe))) (q (q (w 0xca440f89fd152a 0x1adc4ba432993ca 0x184c1f58771115e 0xacc41782e9159e) (w 0x84c3ec8807100a 0x1f7c481878a881b 0x1f5c30987f891cf 0x159421788ee8ff3)) (q (w 0x123c348840c91df 0x52c55246918a02 0xc1c558414b850e 0x20c01980710406) (w 0x6402380a9014e 0xa242438a7b0ace 0xd6a023c1a30266 0x10bc5528071802a))))) (q (q (q (q (w 0x1b0c48940838906 0x2a604184350cfe 0x2a44bac5650fe1 0x10d433f86c3075e) (w 0x1a443ff8213008e 0x13bc27584ed0992 0x11c2b280828153 0x279405483288107)) (q (w 0x1a462418a4e8153 0x1b0c3b883af0ff1 0x1a4421a867f0e06 0xb7407382130ffe) (w 0x1a46303860503ae 0x17c23fcc21311cd 0x27f6241851d0672 0x19fc36183af0fe1))) (q (q (w 0xfd43ff89fd086a 0x1814303869105b2 0x13b426482130152 0x2a63e689e50652) (w 0x207a16cc5670fa5 0x130c0af40a98152 0x255415d82fd03f2 0x174441287c90fbe)) (q (w 0x22bc35b85250a46 0x18343b987710d42 0x1404276840d104e 0x102a0afc48f0992) (w 0x7e41d386470d2e 0x13143b888af0d6e 0x20bc56786110986 0x1f8441581db17ba)))) (q (q (q (w 0x10340af8033105a 0x13bc28084c9091e 0x57e2e884ed09d6 0x1fc21facae516c5) (w 0x57a206c5cf12ba 0xa1c531415f87ea 0x209c041840c8d23 0x13bc264815f103e)) (q (w 0x2a43e684ed09d6 0x208c041c9e50652 0x57e090841e8153 0x1edc49c88d70245) (w 0x1c8c58a43298f16 0x21944ea861a881b 0x16bc5c4861a883f 0x16bc2d6882d963e))) (q (q (w 0x24e62ef80a9105f 0x2b5a4aec0c30945 0xbb447b49d58a66 0x122408e48f78422) (w 0x11b428283690aca 0x1be438c89351226 0x1e2c3b287690dde 0x2d6c5ac86ed120a)) (q (w 0x209c21a87df1026 0x47641287ff1272 0x87c1258afd04a1 0x293457f80549273) (w 0x47202ac22713ae 0x4762ef80a905ae 0x1d1a113c94f1209 0xc6430d474787a6))))))) (q (q (q (q (q (q (w 0x23da4f2c4f70633 0xe342114035806a 0x27f610f82488847 0x1bd2518ca4d0379) (w 0xa2424546f5886a 0x2a5637c8a4094c7 0x246e03988271236 0x12f4493821102d9)) (q (w 0x2ac641387b709aa 0x22d2564c927104d 0x5b449348b58ace 0x2ac6558882482db) (w 0xbfc13e891b0495 0x177c054821f023a 0x204a48dc7ff1026 0x23e448d87ff1562))) (q (q (w 0x177c054882f023a 0x47638486008153 0x17b2384c7a70c09 0x95448a456b8ad6) (w 0x2456560894a8f4f 0x246e10f83111601 0x1f743c482b31205 0x1f323e5c7cb0ffa)) (q (w 0x24143df4ab19256 0x74368836e9583 0x19ce1128672959f 0x7ae2e681eb0419) (w 0x2e7a106c2b10c5d 0x5fc0d0462f897a 0x9644a34ad78402 0x8443df8791128f)))) (q (q (q (w 0xc1c09b4ad98f7e 0x18c11b41378406 0x18b401082e08407 0xaa4042874310e2) (w 0x24e41578a4d10d6 0x30c016821f0626 0xb40178746860f 0x21ac4b9800c8e87)) (q (w 0x4723a3c7430186 0x183a08ec21104aa 0x84457748719726 0x2bbe55184a295c7) (w 0xca57ec8630f25 0x143c1a289fd03ce 0x79e44282ff04fa 0x4d425180e71389))) (q (q (w 0x1e4a09ac5190ede 0x143e40387c11262 0x1d1e01787470b7d 0x218e40288630f21) (w 0xd1c3f088c10f19 0x218c3ff8211068f 0x2bf43e048638f6e 0xab41588863100e)) (q (w 0x28840d884330bb6 0x11417180c30946 0x94c054874306f6 0x2ae416b85ed0bde) (w 0x1d1c0548567123e 0x4d2022c02f0b7e 0x11419380330852 0x2a42b3891f1572))))) (q (q (q (q (w 0x67405e81d2808b 0x7b457a82af054e 0xd1a0d8c02d0062 0x1a7456c8a5d05da) (w 0x1ffc3db84350cae 0x83c0ac882716c6 0x169457a81b1033a 0x2a42b3891f002e)) (q (w 0x94c100802d0062 0x2ae416b85ed0bde 0x2ae454080450ace 0x58a022c045005a) (w 0x67411281d383aa 0x14342e68af50362 0x13ac2b382d70bda 0x5c540820109de))) (q (q (w 0x11427584ef0066 0x2a455c8567123e 0x2a424385ec808b 0x756209876a8363) (w 0x6c418380330852 0x17ba107c0a905ae 0x1140d8820f051a 0x4d42438512808b)) (q (w 0x2c3402285c70e8e 0x10d447b41358152 0x75401941b18fbe 0x1142e385cb060e) (w 0x75605482d7161a 0x75419381070a31 0x2c3402281350b8e 0x2a8c15740458152)))) (q (q (q (w 0x4d610f85cb04a2 0x209c3ff81b10f6d 0x7cc0f88b63026a 0x11405485a503da) (w 0x4d625f881e808b 0x159c0a5891f002d 0x9245518afa8297 0x87c13e85cb1176)) (q (w 0x146419d85ee8363 0x164c19c85ee83ab 0x1edc5e587a083e3 0x1c94107c7f1103e) (w 0x176c250430796c6 0x1cc42ba81a5054e 0x16240f88821060e 0x104c21481d513ce))) (q (q (w 0x1d1c01985a316c6 0x1140a581b1161a 0x8441fe41a58152 0x2d8c3db881f086a) (w 0x15343ff81d58fe2 0x1d1c01985a3034a 0x1140a581b1161a 0x21ac04441a58152)) (q (w 0x22613e81e71176 0x75409ac1350fe1 0x2243ff85a50363 0xc401680470296) (w 0x11e0548045034a 0xcc3ff85a30361 0xc0c17f83010296 0x20c02280a9008e)))))) (q (q (q (q (q (w 0xfbc3d640458bbe 0x20e1e583f8808f 0x1160548aa90089 0x120c34881a300e1) (w 0x226140891a80e3 0xca0d2c567123d 0x18c3c540898112 0x2720eac4570363)) (q (w 0x2a402284ed105e 0x27620b854a808b 0x79e1cb88770019 0x236a0f8caf50a95) (w 0x21ac3a043019106 0x1ec426a8300860f 0x220219dc7fd100e 0x24c43c84347940e))) (q (q (w 0x7c21bdcb650f7e 0x128425180c3057a 0x1142ac800d089a 0x841b242bd90d6) (w 0x30c52682a905c2 0x8942d580330b3e 0xfbe16b8045057a 0x17bc1448339162d)) (q (w 0xcc06182a91112 0xfbc15e82250b56 0xce643580450ab2 0x206c3f383010f7d) (w 0x16a419c430196ca 0xce643580450e82 0x2b021f7c87903e1 0xfe63d687bf122e)))) (q (q (q (w 0x1142ac895d07dd 0x11442e85a90672 0x12fe2cf804487fb 0xd94286c02113d1) (w 0x18bc19d87d88b27 0x1dc445788270602 0xe0441388130c1e 0x164c156814f0a96)) (q (w 0x10cc06184bf05c6 0x15641f7830312ba 0x2cf416b8225008a 0x1142d483fd0672) (w 0x8c219cc045060e 0xcee30087650d42 0xab415783350519 0xe5c2a5892d029e))) (q (q (w 0x17b4241848703ce 0x16ac01980c30bde 0xaf4003800b044a 0x79e19c80450ab2) (w 0xaf63ff8b0b11cd 0xcd63e089e30f25 0xce63db89e30f15 0xc1c02285a903cd)) (q (w 0xd8c32841e7808a 0xd8e51882ae860f 0x45402a43ef90ae 0xf4c32840558226) (w 0x12fe57687e687fb 0xfe425f8b910369 0x1dcc3b886ad115e 0x152c0b388270c1a))))) (q (q (q (q (w 0xb5c2ac84ef0992 0x1140f3829d039e 0x30c02a800d060e 0x217416b81e7053a) (w 0xbb43df4055808a 0x167c02a429d8fce 0x14344944055808a 0x22bc0da830087f3)) (q (w 0x10cc413860d0ee2 0x53c2a5838107f2 0xabc4b9899f0562 0x30c08a811313ae) (w 0x8942d5803309de 0xb5c20c80550016 0x79c26480450ab2 0xc064a9860c80ab))) (q (q (w 0x13fc20c85ab151d 0xfe602281e70832 0xe4c4668a630bdd 0x156400581890a96) (w 0xfbe01683ee8313 0x143c42a837b1009 0x152c1cb8a7b06f7 0x275c15782b1029e)) (q (w 0xb5c26483ef044a 0x270c4be81890832 0x13bc06181150ab2 0x1541fc802d03ce) (w 0x626022859f008a 0x275c14482b106f5 0x6242ed88890bde 0x156416b83f909de)))) (q (q (q (w 0x79c264804500aa 0x30c08a83ee80ab 0x14bc298852d07f2 0x15602281e700aa) (w 0x1544f280451666 0x11e02387d88313 0x6041408af9134d 0xdee1cb81f083cf)) (q (w 0x98c03d8aeb1629 0x27fa1cbc38b02e2 0x24621fcc30b04fa 0x12fe1cb838b0b9e) (w 0x15aa27ac4f516ad 0x2af4028450f88fa 0x186408684a28ad7 0x107c2238853063e))) (q (q (w 0xc7e2d7882d0b5e 0xc7c20fcb431755 0xc7e22384f50b5e 0x60a27ac4810519) (w 0x4720c1c45d0ff6 0x111c1d2411d858a 0x164e134877a874b 0x17ba110c22116bd)) (q (w 0x15842f646918ac2 0x2c29782288e87 0x2d842f242298012 0x17923b5c8c30e8f) (w 0x153c21d47939492 0x153c3f8443b8716 0x83e393820e9037 0x2642416c47b138d)))))))))) (q (q (q (q (q (w 0x138c19c48538b5a 0x21562cc84e38f6e 0x14123c9c7930e9a 0x17721f0c3e707c2) (w 0x4c56b486382aa 0x242c3c5486b84fe 0x1ae035846290ef 0x1b8a43cc81b103d)) (q (w 0x84c4ca46e384da 0xb9a440c74f0f9e 0x174c22089210356 0x8644ca41ab8ce2) (w 0x1fe26b807e85cf 0x163414a803d0485 0x1d8435b85990b16 0x9843a7874d032a))) (q (q (w 0x1ec415a88ed0432 0x20143e388030fb2 0x14c40be809c807b 0x187c03e8aaa813b) (w 0x844537417d8c96 0x7ec0d58698856b 0x22fc0e1850302ea 0x1d7412e85950566)) (q (w 0x18dc49787c705ca 0x1d6446486b70b32 0x1794108874f0e9a 0x2dfc3ec87b104c2) (w 0xc7c24787fd1002 0xe3410d417590ca 0x17920d5c5430482 0x10d43f082611102)))) (q (q (q (w 0x14844c58a6e83f7 0x5d40fd825d906e 0x7ec12e87b883f7 0x20842d38175105e) (w 0x219422241759046 0x16bc432885302ea 0x1f1c5e2803c82eb 0x7ee18a861a807b)) (q (w 0x284212ec0b5052d 0x2434312817d00fa 0x96c15a417d8c86 0x5d62d08174856b) (w 0x11226bc6c308e5 0xc7c0ba85038b4e 0x13de27b898e82eb 0xbaa34cc12b1125))) (q (q (w 0x148c292817d0052 0x18b2014c43514de 0x186c0868b7b07e2 0x2094598817509da) (w 0xe3411e8a7882fb 0x6ae21a821b0356 0x86e2c5858d0c85 0x17f416384c30c85)) (q (w 0x86e56d821b0ec2 0x244211ec2e70f9d 0x86c11e85210356 0x1d3445787270b32) (w 0x984476874f0eaa 0xf417187b7086a 0xc7c2fc832b091e 0x107c0ba84ed0c36))))) (w 0x5f441785af0b4e 0x7b 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(8,136355080093915),(14,224855228514332),(19,139653010489403),(20,3813849399190381255806109776276119652198088732),(21,1711436584052170821),(26,4686036001305999712311),(30,77077655063060682170523713),(33,1116962530804588585),(34,136904634491092),(35,103370979861329241501843520),(37,106663500800151),(38,15167840403),(39,572011034853228594),(40,129758010237125),(41,14130498728526183063577),(42,1144051209248342203),(47,11363757330148186365977),(52,959373384130699413),(53,959382182505455763),(55,89620667891861),(56,616564265748172723577484288193),(59,93696436745360302324047897),(63,1540284404378034207),(65,8707849605472270713027),(68,9187406393047214530718),(71,1387141674538827812),(73,871613154393576503571688661013),(74,113262651236535),(75,1261043631738003478),(77,10330604554030355259400),(78,1044962121035882659),(79,7010587004609114611861),(84,1121522766086627540),(91,140203504943297),(95,873801142920011931),(96,986394981894971547),(98,1121520016971964612),(99,68311909709049317496742046),(111,67103463572345594095845531),(112,136903493492920),(121,210015244001311),(122,732891939128568139848995905544),(123,210015244525659),(125,7018411948854286449054533474811925),(127,6652887870543016949779735114924040),(142,563000535318716436),(145,1396151622572630041),(154,126457260343401),(155,67706967170394634165928088),(156,554662426678488025538321612936),(158,16711852233),(164,136904701649097),(165,1121520015696732329),(168,855787295844130979),(171,8670771448846790983843),(175,14056855885013754322969),(176,113262651236539),(178,129758144454851),(182,4685909895569302265906),(186,17114595547),(187,1053962723623387284),(188,1765480878152605755),(190,140203437809788),(193,8080646798916378493114),(196,136903896236219),(200,14130777986338031853609),(202,13909408017268712341533),(204,572025878461775931),(209,1121523865665151129),(210,136904298537113),(212,2804229396314603143186),(214,65305667790159304571510178310860931111),(216,10201243669),(218,1711491017931202620),(219,9371999958216128135272),(225,96725429056287803458338861),(226,11806407135271382786080),(227,11806208971939237896224),(231,8634080632029593223327),(233,15906152610),(234,1531307442364391506),(236,1724984222882439260),(239,1711436584387616797),(243,75264192600716638376313001),(245,8707908152266553917608),(247,1004412131129745566),(248,8560329705973794521246),(252,114859537981652103437107245),(253,140202632241335),(254,29017651170518961221894172),(257,11363577188362114859033),(260,1144019870682701883),(262,229260858990684),(263,15680768400530792054882),(270,1062977069368484009),(272,127007687368867),(273,13020618931),(275,572025878461775937),(276,1040446975731253430),(284,11363577188362517512217),(287,108211478973447913129631799),(294,8523224525002509721750),(295,7121285486198861906070),(302,52177918696913520918137652931182428178),(303,7084369463003761303576),(307,100065759666233),(315,1693419987324444697),(333,13208688504274177286242),(334,9298023804342151118911),(346,66527030845495),(347,1387141674337247251),(348,1387159816480686109),(350,11364149218091417665596),(351,1711436584387567645),(352,1387144422713827369),(359,112163139592379),(360,140202833617055),(361,16980123835),(362,139101442908347),(363,2072763),(364,136903694557337),(367,138552223965370),(381,8302034751047790502041),(382,208915598581789),(384,572025878461775932),(387,986403780471316639),(395,17114325179),(396,140202632241311),(399,17114554581),(400,1144019871287689398),(401,1139522318839939227),(402,1414166021283471386),(404,6715299441656187068475),(409,572025878327312444),(410,11438125340071033815102),(411,75263934305761713915961535),(412,170436517363774),(413,4612100382582213328932),(416,68009678281180453717606574),(419,5608382191298199044134),(423,1008926177526521949),(424,16980467905),(426,210021351678049),(427,14630527071),(428,136903493427353),(429,70126184012814281074090120),(433,70729171052474814881349786),(434,8634076146023695745178),(438,12544348966810664149065),(440,9371954912322102182040),(445,70126220951337324852560030),(447,103370979834307643737620538),(449,188022797180995),(452,13208337187768711635017),(455,69825901248591),(459,31133455745708161044389913),(461,8560302678878136615048),(464,20871897150),(465,1387141124581466137),(466,999919528095285400),(467,1414199006632304682),(468,99135754491495030840434713),(470,1039908021006561062673329954860),(471,1540287703718469705),(474,8523409182484178960520),(475,8560262141533687939208),(479,188022796754963),(480,32342123319915156160659483),(483,27203708975719462916685852),(493,27505866598602031528951835),(496,1585320401457225797),(497,29017651170518961557438492),(503,70729318639943150436868250),(506,16980426851),(507,130305551278274),(508,631424684154186520116147323030),(510,1058466323049767071),(515,7707630123940124206880991633326124),(516,9335106467319795900602),(517,1342132618984276011),(518,125732085710593518691868713),(526,1387175208435343380),(527,1148538315328643246),(529,196819561537603),(533,1058459174680486046),(536,8707908161063452475568),(540,1013431975439507609),(541,66527366463561),(545,218259165700130),(546,17114579127),(551,1414199006430838810),(563,896358657364221234123630805031),(564,125731753547593655125327897),(588,7416419876731041923225),(590,15503835294),(591,8301904131263286288537),(594,1873567270283255867),(598,12986944728738533318729),(605,2804103279580172009500),(607,103366957935122991328600089),(617,959382182505455771),(619,235850747658262),(621,123157785346099),(622,188023401308239),(625,1396221450084860056),(634,75263639117310942233673896),(635,140202430881951),(636,139653010940122),(638,1720444882952609847),(641,140204444442836),(646,138552223989949),(647,136903493492905),(648,16711491737),(651,188572821504050),(661,15053020601789232726050),(667,873798943896707223),(674,1013430326239125663),(683,10403119253),(687,8080619770170916159637),(693,1049463522445557957),(694,16980336853),(700,229254751731767),(703,93699573304412208104112187),(704,8670992136225057816730),(706,71032767728592055201939643),(713,756688304644497432),(714,227055728476219),(715,1270046982970499095),(716,3383607),(731,100065759141929),(737,130307229204640),(741,136904298651801),(746,237501088940082),(763,1121523865061171353),(777,1720444882952659003),(778,1720444882952658975),(782,2435168398105980977170),(783,213859441066002),(784,216058464321554),(785,216059135492124),(786,218257487577106),(787,220456510832658),(788,222655534088210),(789,220457182003228),(791,1711473419906457685),(792,4464548966684787482649),(793,3481897),(794,187475121897532),(795,3547457),(796,1544788004811014176),(797,846779545692692634),(798,1585320401457225760),(799,136903694672025),(800,2878034374362090684444),(801,217708402933788),(802,25569517630),(803,222656205258780),(804,129660319644891343849947155),(805,213860246470686),(806,17114685598),(807,16980091029),(808,120410617757855),(809,233103042428978),(810,210015244394575),(811,227055728476210),(812,231453774987314),(814,3219733),(815,15772475550),(817,136903493345433),(819,23576045938027306682605586),(820,3350807),(821,3449113),(822,3514649),(823,3547417),(824,3186971),(825,129206710657187),(830,129206710624419),(831,235302065684530),(832,128656686538949),(833,8560302670631597842585),(834,29621708125840470060711961),(835,57491017589530227767376192838092308498),(836,136903493353625),(837,1711436584052072507),(838,3547433),(839,3186987),(840,136904701313193),(842,58487999441028388103494615459036364824),(844,7121298993149453263001),(845,14130777970944869097497),(847,117112149917858),(848,3449141),(849,12654718649889257062408),(851,3547445),(852,2804202360970796040210),(854,3449143),(855,255045269468908817517598138409),(857,3547447),(858,3383611),(859,3416379),(861,11806780968128066576409),(862,23576414949485369715179550),(863,8634062631925674344597),(864,1121523314298650777),(865,3514711),(866,188022797279302),(868,15975173135897138233376),(869,3383643),(870,1711436584387829819),(871,188022797148227),(873,12544231877068844572743),(875,31133455777243253436629017),(877,1004406083547381919),(878,3514697),(879,9187518980837935972488),(880,3219787),(881,68727597662273),(886,29319919527918515348054041),(887,3449173),(888,3394583748519991328793),(890,423388948212531220),(892,3449175),(894,3514715),(896,3416411),(897,229254751731762),(899,3219805),(900,16980467899),(901,3219821),(903,11363577188362114899993),(904,1896048432230318100),(907,3615976216347537866802),(908,3514721),(909,136901613240344),(910,918840439406518426),(911,208915598770235),(912,1414199006632304666),(914,3449191),(915,3481959),(918,869295345141883030),(919,3416427),(921,3481963),(922,981884784526180375),(925,123159933067357),(926,129206912049330),(927,14094177265709348806750),(928,15504007314),(929,136904701575337),(930,14094177263506634293307),(931,25234423929),(932,1612347497450889254),(933,767586904140674781940600422438),(936,3615985221895981555737),(937,1540282754305286169),(941,120411020501140),(942,11437260581316170539046),(944,563016481123041336),(945,139653010899039),(949,28254322809),(950,3137877),(951,105563922063512),(969,864793395251576953),(979,1396151622773956630),(980,4685752250888230420500),(996,105565599555647),(997,762638771867976949217731805234),(1001,1121523865060974745),(1002,103371643899063402742136914),(1020,11364059124102127386683),(1021,13624737989),(1031,105564391546937),(1036,1612345848115830819),(1037,109959283810407),(1038,69827109306424),(1046,1013431976244813977),(1047,17114554555),(1050,112161730027669),(1052,8523301092793580413097),(1053,65288746528717261354745992),(1054,4464580494080531169330),(1055,1711436581904424997),(1056,4612231013362907709496),(1057,215509513912350),(1058,2877989338365145890834),(1059,4685765762786892644384),(1060,208915598770241),(1061,210015244214327),(1062,25692477869171840758489106),(1063,869298094726308000),(1064,1531274456545771545),(1066,1860092211704021144),(1067,13020651699),(1068,139101912670395),(1069,14020534418896909189245),(1070,14698569890),(1071,136352328237113),(1072,210015244525630),(1073,115460667695267),(1075,423388948212408345),(1076,11437260579666835947545),(1077,8560194574343392796825),(1078,140201558532283),(1079,1825538196356770724629394328084498),(1080,864760955832991806),(1081,63475763668198435427893396),(1082,1892510),(1083,25234178169),(1084,126457259958377),(1085,136904298733721),(1086,1062978718233223331),(1087,1387177408666730532),(1090,136903694753975),(1091,14130498728526183071792),(1092,136904768495799),(1093,113945095781774238230585369),(1094,1711436584387829820),(1095,3383679),(1096,3137913),(1098,3416405),(1099,2793801),(1100,1697907642758479940),(1101,4612095892726682681364),(1102,3514709),(1103,25703686200),(1104,17114448030),(1105,27918278712),(1106,2988723862498156314652),(1107,4464526443738177142804),(1108,9187523489935121498248),(1109,122060489269402),(1110,869298094524932256),(1111,3416445),(1112,3121529),(1113,27717001310),(1114,16711688361),(1115,136904701386921),(1116,186922681532441),(1117,869297544769233046),(1118,869299194036560032),(1121,3449209),(1122,8302007725050905723032),(1123,16980484252),(1124,3416373),(1125,210015244525647),(1126,16711999704),(1127,12987070831177568575520),(1128,3121493),(1129,1612345848116297801),(1130,3383639),(1131,2810167),(1132,1720444882952658999),(1133,1720444883153985591),(1134,140203236114590),(1135,3137917),(1136,207264250740806),(1137,828762948695810071),(1138,4464580486933705687065),(1139,11364059124102127386674),(1140,1585320401323122720),(1141,8191340772507377950882),(1142,206716306726967),(1143,1121526064688472239),(1144,25233924161),(1145,1013431975439237273),(1146,140202632290487),(1147,572011034249273399),(1148,2072769),(1149,70126220762173494508462216),(1150,70126220802705891154796680),(1151,14228742341),(1152,856686849419560108617013616683),(1153,11363577191111565131801),(1154,208915598639169),(1155,1540287703718445129),(1156,186923151433753),(1158,213310356422684),(1159,1387175210046152740),(1160,1878059875398467634),(1161,1540357530626621534),(1162,4685954937063872184382),(1164,1540276157235519513),(1166,16711999672),(1169,105565331120191),(1170,11437274092115052650518),(1171,25636626529),(1173,11437846116895210397755),(1174,1044962120432017571),(1177,1585320401255964752),(1178,1531292599292960836),(1179,4685887375921427963929),(1180,616563659809352239834249511062),(1181,1693419985244192809),(1182,544992735221301270),(1183,206716306726937),(1184,70730646814520908402647144),(1185,3137847),(1186,13208337187768711438377),(1187,11363577185613335789593),(1188,1387177409069375524),(1189,1612347497450889286),(1190,4612122919274463854624),(1191,25569517662),(1192,572025879401316444),(1194,208915598639163),(1195,1540282755714572313),(1196,1540287703114391574),(1197,92367500353595),(1198,999919527893885087),(1199,228706539601976),(1200,210015244263483),(1201,4464580490782197825604),(1202,1540287703718518857),(1203,25301082206),(1204,12885893177),(1205,12654934865557425012774),(1206,3837386691975584563270),(1207,3837386691975584563273),(1208,124258908389563),(1209,1058450378587398298),(1210,16712015944),(1211,4686036004053637849110),(1212,4612100385331395092502),(1213,23019380830),(1214,124258908332215),(1215,441404446032314418),(1216,139104127262869),(1217,213310087823369),(1218,1144051209583648827),(1219,1017928977594400950),(1220,140201558548671),(1221,12483739699),(1222,140201558532279),(1225,106389051217826614434390085),(1226,1878129702909657138),(1227,1891580569482674205),(1228,544987236656414742),(1229,15827716289542089785363),(1230,136904298897592),(1231,1040435979809480854),(1232,11275280441),(1233,1720480622986649659),(1234,11585127268431583174682),(1235,8523251547150365376681),(1236,119860995194963),(1237,122609372348567),(1238,8744801627218759721096),(1239,13422616647),(1240,1058450378654703779),(1241,572023680109650011),(1242,1711436585126076507),(1243,1612347497383510054),(1244,1121523864054464665),(1245,1540282753298620441),(1246,188574633525313),(1247,188574633525308),(1248,423376851571097625),(1252,1720444883153960991),(1253,208915598639133),(1254,208915598680093),(1255,102766516906469433939738678),(1256,15906726044),(1257,1925278),(1258,129207314702514),(1260,869299194036461723),(1261,65289410679062857581273236),(1262,69827109331000),(1263,28253823032),(1264,25569468472),(1265,170428463505433),(1267,129757943029936),(1269,105563317280823),(1270,28186763326),(1271,155586130198558),(1272,8560329705973391835302),(1273,3615931167705068355609),(1274,563003836001329211),(1275,15034171487),(1276,22971951954095916701679640),(1277,2072685),(1278,855786745887121574),(1279,69520245219352135603650710),(1280,58035302093301456004857906),(1281,12986944728738600329247),(1282,4612127424522889084987),(1284,1531292598890307604),(1285,572023680109625400),(1286,8633941017688204460089),(1287,1878054926790713394),(1288,11437233557518980341782),(1289,109962438058089),(1290,213860716535842),(1291,767593552125670840301001302066),(1292,13208350699117684842537),(1293,128657827389637),(1294,25637412991),(1295,1315105519970877477),(1296,986394983841153183),(1297,123157785935999),(1298,188022797279254),(1299,69827109044280),(1300,9371810782839703584831),(1301,1342130966160039973),(1302,12765570287955625025562),(1303,25636626511),(1305,186923151433747),(1306,14630772831),(1307,155585995964444),(1308,25637372031),(1309,188022796804115),(1310,2804202359321729925138),(1311,1121520016569147575),(1312,28186763361),(1313,490950638600290332),(1314,1765463285496799278),(1315,28714792440736857998065692),(1316,864791194214801465),(1317,1387163115082678308),(1318,855786745484386458),(1319,123709555286176),(1320,3136252770294392307737),(1321,1531277205727518745),(1322,170980635459634),(1323,3800349060048760324114),(1324,9187451440589568508040),(1325,31435871780657390866972694),(1327,120410819125402),(1328,209463542431794),(1330,140202632290491),(1331,136902688047257),(1332,255045269800963724391762772009),(1333,4612095892726682681369),(1334,563016481123033144),(1335,544989436686303282),(1336,123156577640507),(1337,1148541613863608494),(1338,15975132599651529965590),(1339,120410819035284),(1340,544980639586648086),(1341,136902688120985),(1342,9187527992986066927768),(1343,1121523315305283753),(1344,1144019871287656606),(1345,229256563753025),(1346,13208337187768711766095),(1347,8670825501388973662362),(1348,1711436584387780667),(1349,1711436583985127484),(1350,210472778962622732014591377426),(1352,188022998654998),(1353,210015244476478),(1354,23019380833),(1355,188025011920918),(1356,126455112851618),(1357,1711436583984963613),(1358,188022998655046),(1359,1540287703919845449),(1360,25636626523),(1361,10403119255),(1362,136903694753961),(1363,136904298799288),(1364,16711950537),(1366,1585336894333091920),(1367,210015244263455),(1368,11437846119095173709927),(1369,544992736093814834),(1370,1396151622773956646),(1371,123709958037705),(1372,16711606441),(1373,6863008519275973943350),(1374,130307363242181),(1375,124808261599429),(1377,1121520017173291168),(1378,3837386691975584587849),(1379,24093122657),(1380,25637666913),(1381,1058467972921122978),(1382,11437553318590417354777),(1383,2804229396314603225116),(1384,27717001295),(1385,4706091024656767464244714648445094),(1386,4686035991409254129689),(1389,1711436583582310429),(1390,7527140881267734954138),(1391,14094852773211955413023),(1392,1540300898462031945),(1393,1387155418501275673),(1394,2072811),(1395,107212853936277),(1396,1396146674501730326),(1397,13245014476742516326422),(1399,999919527893598359),(1400,563016481123303480),(1401,1148520721666203814),(1403,1827007),(1407,1135012671898615957),(1409,3948071662765442908210),(1410,8523251547150365376687),(1411,4612172461069388365874),(1412,136904298971337),(1413,1490995),(1415,1062963874759049385),(1416,1711436585126027349),(1418,108202661326181395658629161),(1420,70126220951332925597876386),(1421,69827109388385),(1422,7600914342914796273814),(1425,126455112474729),(1427,17114603713),(1428,17114185886),(1429,1121513418693992617),(1431,8670969634171584471212),(1432,2089118),(1434,1878069771338784859),(1435,4612122919274396745760),(1436,161083554103324),(1437,869298094726373530),(1438,113262516986039),(1439,623979815101771830469128028185),(1440,7010591510957521100953),(1442,1693479915003781176),(1443,14351828114618972332050),(1445,1711436583985127489),(1446,1053962723623739546),(1447,8523265057948307865736),(1448,1013428677173092512),(1450,842270998262964375),(1451,122060489244879),(1452,123159530414173),(1453,15033426015),(1454,17047486559),(1456,12214804537),(1457,15705358435),(1458,1144052858850607199),(1459,1013428676904624287),(1460,1711473424000327772),(1461,127007687401635),(1463,208915598639149),(1464,1148538315395907738),(1465,986394983572717723),(1466,1612417324895764584),(1471,1053968770869780564),(1474,563016481123082296),(1475,139653010636968),(1478,12483272765),(1480,12885925949),(1483,986399382089195682),(1484,837753097467387927),(1485,8707921672961711890605),(1486,1053968770064654440),(1487,208920095203420),(1488,999919527893991621),(1491,105565600006207),(1494,7084387493899240202298),(1498,15705137349),(1501,25637666910),(1502,27718041694),(1503,139646097752158),(1504,210018935758907),(1505,229260389007442),(1508,103371643980144688172253238),(1510,103371791337882714293026871),(1514,1008908579635978298),(1516,139652204838995),(1517,120410080534679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2268668,get4 s2268668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2268668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ae01982d10fb1 0x23cc2f0854f0fad 0x29bc4888a490e9e 0x1eb408382190a42) (w 0x10d401987c30fc2 0x107c0d5861b14e6 0x41e18f817509da 0x41a0d5cae30efd)) (q (w 0x20bc2d385af007a 0xa42d38828807b 0x235434581f90986 0x1d3445786b70b32) (w 0xb9447681950e9e 0xc7c40187e3141a 0x13dc16887bb0432 0x5d401e80330fa2))) (q (q (w 0xa60be882f0b5e 0x13b45b880df0a31 0x103c209802f02ea 0x1684411882f0052) (w 0xf60c487cc8053 0xa6014831f0a05 0x37e3b9826113bd 0x1dca083c029104d)) (q (w 0xa4413860d0ed6 0x2b320bac8230992 0x1cfa0bec2ed0742 0x112434f41d983b2) (w 0x103c20c851a8437 0x190c22181fc847b 0x85c02c823484c3 0xd3c412423584e6)))) (q (q (q (w 0x4c609889da858f 0xb9627d802909fd 0xb9e2ec85db06cd 0x6840cf820502c5) (w 0xbae08982e4840b 0x1ea20f3c56103cd 0x14a4381431f858a 0x163a1b3c2150b1e)) (q (w 0x1ec548438d8a4e 0x1ed417687a687e3 0x2eb4307441f8fba 0x2bfc15444ed9346) (w 0x10d44d444f7949a 0x1ecc17687da89f7 0x13fe307860d09be 0x2eb2281ca091049))) (q (q (w 0xa9c104ca290412 0x2aec3df454f85c6 0x16242ff462d8f5a 0x1dae01484fa8d3f) (w 0x137c362477f97b2 0x1be44dd8acc8f53 0x236c3ddc7730d5a 0x1eec46c47d189aa)) (q (w 0x27c23ddc83316ca 0x175c226885d030a 0x1f9c3dd87be889b 0x57c5b447918f22) (w 0x1e2a0afc7df0f16 0xac418047bb87e2 0x1f86014880a8f7f 0x11e43ad47e3904e))))) (q (q (q (q (w 0x20be56388d2900b 0x132c3e080290f65 0xd9c30f483789aa 0x225422a83e91466) (w 0xd9c1c6870286cf 0x243400e8739045e 0x11540e580d907d2 0x225421b8a8b0bfa)) (q (w 0x149c38140d9915e 0x75c3024367887e 0x15941cd438d8c0e 0x954108831e8e73) (w 0x120c39c431f85da 0x12fc46b8ae88e73 0x5c412b821100f6 0x214e2b388a8897f))) (q (q (w 0x25ea28bc2110a2d 0x1a92432ca9709be 0x1d402c82b70c92 0xade109843d0162) (w 0x192621785690771 0x1a1c23683530791 0x3d21a9c43d09be 0x1f452b861f1306)) (q (w 0x2354319823f00f6 0x3f429185411032 0x14f42e882450482 0x9943aa87270aa2) (w 0x1f63a6859902e2 0x3fa07ac4770735 0xb2c2ff423f801e 0xca43e642658b1a)))) (q (q (q (w 0x1ab455843298fbe 0xacc47387fe8737 0x195c34e87df0793 0x2b8c3d645418efe) (w 0x221c27645519206 0x1f043d6862d0412 0x10dc26f896e8c5b 0x1a1e168864c8c67)) (q (w 0x2372352c2851179 0x2c1a3e0c31b063a 0x4c3244819886e 0x27dc0af4649890a) (w 0xca20afc813104a 0x69c29543298ec6 0x1431289070c86 0xa4c06881470352))) (q (q (w 0xd0a002c3e7052a 0x129a0a3c2cf0606 0x12d440540bb8176 0xe4c1b983b28687) (w 0x22062918a0e8a57 0x2a3231dc1bb0c75 0x11541b6806100b6 0x282202dc4371412)) (q (w 0x1a8c512488391a2 0x221e10889468d47 0x672449c4cf12a1 0x219c3c548a98b8a) (w 0xa9c0868326917b 0x1b422f42ad855a 0x22fe1888a86864f 0x1cd2460c2791175)))))) (q (q (q (q (q (w 0x234623684730996 0x161a11cc2c50471 0x1c7a46bc5d70826 0x212246cc60f11be) (w 0x1d7246ec771115e 0x1c7a3aec21914aa 0xc0c3e686450b12 0xec4173464585c6)) (q (w 0xa2c0ce80170756 0xb8c32288708757 0x16942d180330b12 0x164441285a1104e) (w 0x147408485128763 0x14c44f845a38b8e 0x9fc5a045c78016 0x93408888748c8b))) (q (q (w 0x135c33f4111934e 0x105620a89aa89af 0xb92279c4f30065 0x13c427942e58832) (w 0x13c6278803289e7 0x149438181450a7d 0x23d416884f090e3 0xb409b42d18b5e)) (q (w 0xe6e1cd881e826f 0x32278c31310e9 0x84c2a04087810e 0x240439a45418f9a) (w 0xdfc5e689250aea 0x13ec1944047808e 0x90c23580468653 0x1cc438289cf11a2)))) (q (q (q (w 0x1b0c44e86b30cb2 0x175435387cb0cfe 0x6ac3e340479316 0x1cd43d341ab8f56) (w 0x11c3ef84ab0f66 0x175435387cb0d66 0x154412f40479316 0x1acc0d5857f008e)) (q (w 0x169c5b185d50d4e 0x182c3bf80291316 0x6ae279861a808f 0x16bc27942438b5e) (w 0xf02235c5c306ff 0x1cd40a18573034e 0x249414a8293142e 0x1d7435c87310d66))) (q (q (w 0x262c32c85d50fbe 0xfdc55f89868287 0x20dc4bf41a788c6 0x1ee43da87af0716) (w 0x186c26487508783 0x1f340a182e304be 0x2d8c0d384330782 0x11ac023813d0b4e)) (q (w 0x166c2c885890052 0x39c4c082db0562 0x262c30288c70c0e 0x94c28882d71572) (w 0x13f419a40478bde 0x19642ea87730d66 0x27604e837a8287 0x2d8c1e081430f99))))) (q (q (q (q (w 0x340458117013a 0x13e42eb84490896 0x166c2b681a70ec6 0x262c07380e31302) (w 0x82419085910a22 0xb6c16b8ab9008e 0x122c30288c70c0e 0xaf204ec5ed0a22)) (q (w 0x11f40a1c8550d3a 0x14442f682b1013a 0x181c16d82d71572 0x50a04ec605118e) (w 0x1444158809d08f2 0xb6c16b8ab90bda 0x27630288c70c0e 0x102427788750089))) (q (q (w 0x164423c84fb0287 0x2742f682d70c0a 0x104411483d68413 0xca405484a70946) (w 0x16442cd80e30866 0x14440238209013a 0x231c30382db1572 0x69a023c2d70c0a)) (q (w 0x27421980470a1e 0x181c4c082d70b36 0x1c6a023cab90c0a 0x18dc40987cd0d76) (w 0x1844146823b0ef2 0x207a04ec60b0ec6 0x169c5b1813512de 0x27dc41387f1087a)))) (q (q (q (w 0x11f42b685911016 0x11c30285ed08f2 0x2a43e4809c8153 0xb5c2b684790902) (w 0x1814463860705b6 0x2762f685ef008e 0x181416b85910285 0xb5c3e440a9813a)) (q (w 0x1814463860705b6 0x17b4054848a8287 0x142ca40a9813a 0x1a741b586b511aa) (w 0xadc1e48a510de2 0x1c6c3f887df0426 0x202c3ff87cd146a 0xa3411d80a909f6))) (q (q (w 0x27446382db05ae 0x181c15880470c0a 0x160a185ef04a6 0xb5c0028487170d) (w 0x16023860b0bda 0x2a62d6898d0485 0x50e146848b104e 0x169c5b1820f0ca5)) (q (w 0xa0c3bf88271316 0xb5c2c880050286 0x1814463860705b6 0x2742f685ef008e) (w 0x169c5b18540800b 0x27416b8591104e 0xb6c2f680050912 0x27630288c70c0e))))))) (q (q (q (q (q (q (w 0x50e017802d0b7d 0x145548a230139 0x202a002c2d7008e 0x193c22f4047887a) (w 0x15b4022409d8c0e 0x1aba0d3c0050ab2 0x1f7c40f838b07ea 0x159c3d087cd0f6e)) (q (w 0x1fc416b80050ab2 0x82647c80050aca 0x1e1c3d983971019 0x173c21e87ed0f3a) (w 0x69c023420f8ba6 0x97e4ba80048453 0xa361c5896b120d 0x137c5728b6312dd))) (q (q (w 0x8a412f854d104e 0x25b215bc0050ab2 0x168430d8b630992 0xadc598838b063a) (w 0x8a412f82090a9a 0x156440f80050ab2 0x160d3880b000a 0x1f643c08b3f0fb5)) (q (w 0x1f644288780834f 0x17b453e85f08413 0x9bc13587968453 0x97c2c9878084bf) (w 0x176c2eb81e684bf 0xade441890483cf 0x5241b842db869e 0xc86022802900aa)))) (q (q (q (w 0x1f7c3c58ad50f6d 0x1e140be87b08653 0x262c41283290fb2 0x7440b1417d904e) (w 0x1b7c47d85c70653 0x5c0be82810302 0xa402a80050642 0x23ea02ac0450ac2)) (q (w 0x1520bec6df0652 0x1a440224055916a 0x29fa02ac0550516 0x312190c4810516) (w 0xd3e40283298d7e 0x249c1b8c94315d1 0x1e043ee807b06f7 0x11e44138211068e))) (q (q (w 0x1eb21a3c7b70052 0xf064f5877d04d6 0xc840b38181068e 0x5f21a3c74300aa) (w 0x10c20bec5610502 0x66c0e981630046 0x17241ba80828337 0x25dc3e1408393e2)) (q (w 0xf0431688d91732 0x20c2ec82ad0a9e 0x22a428681f50052 0x74e00b819d0402) (w 0x1ae3a08abf00d5 0x27c42a5830710e9 0x74c035c02500d6 0x5c0ce8207088e))))) (q (q (q (q (w 0x1ae223806a83a7 0x1c420fac65110e9 0x1cfc0ec87730bf6 0xe9423184c900ae) (w 0xab44c581f50ff6 0x1ac28680830bb2 0xf0422381d30b12 0x81c0de80290f22)) (q (w 0x5c0ce82010b8e 0x5f4348819b104e 0x1401483470b8e 0x11f400b84790ac2) (w 0x1ae02a83210e86 0xdc2041c5c70409 0x1edc12c860d00f6 0x209c23c878b16b6))) (q (q (w 0xa1c04181670052 0x11f4190801700d6 0x6042b080550e86 0x158403582870106) (w 0xc843a1847d002e 0xa2c1a7406b80aa 0x15423c85f500aa 0xddc41a40838ace)) (q (w 0x111c22e845f169a 0x3341a686a88337 0x2ad20cec497092a 0x12bc44941d38742) (w 0x1484488840c83b3 0x141a0fac38b087a 0x116206ac0d501ba 0x174c22b420186de)))) (q (q (q (w 0x10d444c85e4840b 0x10d447085e4855b 0xd1e25e8850860f 0xd3e30d85b909e5) (w 0x11c4483807b0f05 0x22a1b8c7d51792 0xa74419404d809a 0xa76009883a8117)) (q (w 0x3221d0c4ab1405 0x240644007800e 0x36024800c8013 0x22fa024c8390445) (w 0x217447540c9843e 0xf0605f83ee874b 0x10a11cc26b0471 0x86c2ee426b8bbe))) (q (q (w 0xe7e1cf84548793 0x36644a80d91411 0xab21ebc2ef0c1d 0x1d3c45784c30056) (w 0x614043402b8bca 0x131403088a6830b 0x604024825080c3 0xfd62dd8a7287df)) (q (w 0x1026099827b0689 0x3fa206c4810be5 0x1bdc23984dd00f2 0x3fe1c5843d0db2) (w 0x12bc2658639153d 0x11d447189b68863 0x18343b986f90e4a 0x116624085f68897)))))) (q (q (q (q (q (w 0x17b2235c48115cd 0x11e446644c388f2 0x144614186c08a1f 0x1a921fac5bd07e9) (w 0x139430a45418266 0x178445882fc89cb 0x1546542860c8a9f 0xbea2b0c207161d)) (q (w 0x42c00442fb86fe 0x42c00340098096 0x9bc3d040098012 0x9a43ef456d8f16) (w 0x5ac14642698f42 0x190c3128529103e 0xdac41089f70b1a 0x1154519836d00ca))) (q (q (w 0x27dc48940659412 0x19437588d502d7 0x202c27d84b510f6 0x29ec3f88135008a) (w 0x208c12986890ffe 0x15b413487a104e2 0x9c4411891d104a 0x5aa032c7a104a6)) (q (w 0x9a627d867f0d86 0x1902274c4e915bd 0x15b641085298b1a 0x27b22bfcb5b1039) (w 0x209c3118ad102f2 0xa434e86a1098a 0x84c405870f0de2 0x162c2c68a6b0576)))) (q (q (q (w 0x1e842fc80651042 0x131613e88ba82f3 0x1a8c49b80730f6e 0x209c4058a35096a) (w 0x5e43e685a70312 0x52c03287a1001e 0x1ffc03185f9073a 0x16440a487f08b23)) (q (w 0x5260d184c30f16 0x2b222c8c1790f99 0x12bc40585938052 0x2a743f1459b8a0a) (w 0x166c21083ff0caa 0x16344cb801d0dd2 0x27da2cdc8210b16 0x209a2dcc4d5020e))) (q (q (w 0x173e2bf85c38b4e 0x1f7c18f871b0be5 0x117c028805708b2 0x2d64223848108ba) (w 0xa4413878b0b12 0x62402a8b8688b3 0x1c8c14d40558052 0x17d4585854d1222)) (q (w 0x1fc409a828c8bab 0x1754243848913ee 0x1e8441087b702e2 0x11427d881f16c6) (w 0x1fc22eac8230d12 0x121c24489f7158a 0x11440f8b630be2 0x4d22fbc6890ffe))))) (q (q (q (q (w 0x17de2fb854d1372 0x24d40ce81450a85 0xe444a87010e4e 0x9a437a86f70df6) (w 0x10d41c5880b02d6 0x1ffc02287f10b72 0x1204244881316b2 0x20842c5858d090e)) (q (w 0x36201cc81f16c6 0x1144058145896a 0xa0c5e1416b88a2 0x2d8c0b587ff0d12) (w 0x15343e9813482d7 0xe2c0b587230a7e 0x1fc401c881f16c6 0xa0c09a829a82d7))) (q (q (w 0x1c8c40f8b630516 0xb642fb882284d3 0x208c13488230072 0x11427d816a84d3) (w 0x11a0b5c8230d12 0x244441380478052 0xa0c09a8b0b1282 0x9a40b582890516)) (q (w 0x5ae411881f1042 0x1f7c3db892303a5 0x195c3af8b4a83a7 0x4f440587ff09f6) (w 0x2c2c0e988270052 0x5c4144816b0fbe 0x207c5b187b70baa 0x17da0b5c7a11046)))) (q (q (q (w 0x9a6141803905b2 0xe413482d902d5 0x5ae48e80398bbe 0x8762a6821d1645) (w 0x1fc41688633104d 0x207c5b1827d154e 0x9a63ff80451016 0x10bc39c841700e1)) (q (w 0x207c25f87f10aca 0x1e8451f87b70f16 0xe423c8aa5002a 0x2a9c0a5813480e3) (w 0x9a6038827d04d2 0x2c2c32b86eb1411 0x202c27d806304d2 0x1e2c03887ff008a))) (q (q (w 0x522038cb630072 0x1c603881498ab2 0x209a134c05509f5 0x1f342d3818906aa) (w 0x223c35382330576 0x96442886eb0de6 0x2c2c1348b5900c6 0x1c440987ff0f6e)) (q (w 0x1e2c144816a84d3 0x1564444816b84d2 0xe0454a875284d3 0x15641e0852f1632) (w 0x59c1bd428b8f6e 0x1564181828b0b8e 0x209c3db807b00ca 0x2802145c5f90b4e)))))))) (q (q (q (q (q (q (q (w 0x244437b429b96c6 0x10f4410881f153e 0x1bc43ff42d18426 0x1fc453d813d0f16) (w 0xa3c21e829b05a2 0x204c25782bb0426 0x1f7c34d860c8537 0xa0420688b50f16)) (q (w 0x66425e87ff0ace 0x1ab44f1845885a3 0x1edc17984fd0ee6 0x664257880b05a2) (w 0x2d8a0ccc50116b6 0x1d9421e86590b4e 0x84c014880b111a 0x66441342d18576))) (q (q (w 0x1404013419985a2 0xa401342d18332 0xd560cc850105b3 0xa6e2fc80650535) (w 0x202c14d85a705a1 0x666280819906aa 0x1e2a14dc4810bd9 0xb6440542d18072)) (q (w 0xd565b189f485b3 0xdee2ef80430f99 0x4141f6848d0a29 0x267c2a28365010a) (w 0x87c06183631156 0x60400b8b4e86cb 0x4bc3d086a504f2 0x2d6c1b287c906f6)))) (q (q (q (w 0x183417184c9146a 0x177c3a6888f0c1e 0x9d45a787de86cb 0x194129878b002e) (w 0xc244b4437b8bf2 0x1940c0837b0c8a 0x17e41ce83650bca 0xdee024811086cb)) (q (w 0xfbc2b68073012d 0x183417182ef09ce 0xfac447866d0c1e 0x1794371874d0eae) (w 0x208c13f878b04a6 0xdec13c87df0502 0x169c413887501da 0x208c0708054812f))) (q (q (w 0x259c43285e51016 0x202a177c82716b6 0xed447f886517b6 0x1cc2ad82ef01ea) (w 0x152c2d38247104e 0x21404380150a5e 0x1942ad892d10ea 0x922043c5f9012e)) (q (w 0x88c13e8875030a 0x2d6c4cc4185812a 0x91e03985a7104e 0x10bc09781130a31) (w 0x614411824710ea 0xe042fc809700ca 0x6160438393072a 0x11dc28a81050939))))) (q (q (q (q (w 0x41621784350ffe 0x2d6a123c0850939 0xa42648827020a 0x10f446a880b08ea) (w 0x1cc2f28a790e9a 0x9264558188820b 0x10f425789bd08dd 0x1f34124880b0996)) (q (w 0x1cc40982eb0332 0x10bc20a85128493 0x208c12488ef0906 0x1f7c1238aa3020a) (w 0x21c1c08395030a 0x17e404b80650b12 0x9441718a26810f 0x1942d38549104e))) (q (q (w 0x41604385f9012e 0x6161118b091046 0x29640848b5106f9 0x23bc241850f0066) (w 0x10bc0c281051046 0x25c00a82230b12 0x23543d485c2820b 0x10d41a3880b0dd6)) (q (w 0x6643e687ff0312 0x12bc4de846c830b 0x4f40c24247887a 0x2d6c2cd41859026) (w 0x2a744058029104e 0x230c44788d50e32 0x208c2f2874d0eae 0x1e2c0828813030a)))) (q (q (q (w 0x1fc42fc809700ca 0x19c20e41058702 0x10fc332865d0c42 0x11b402080fd0102) (w 0x2184183899708ea 0x202c014882716b6 0x232444788d5153a 0x17943a7874d1186)) (q (w 0x204c048823b1046 0x25c03287a10a22 0x45428a40418bf2 0x12142178875025a) (w 0x3f42a4825081fb 0x21c1c081050082 0xca020c2230fe2 0x13c412881870782))) (q (q (w 0x4162ad892d0446 0x3f443a831d170d 0x30443940fd812e 0x216c40580690436) (w 0x1d3c37188af095e 0x3063ef881311e2 0x21cc545821b0ffd 0x1454277810f1016)) (q (w 0x2844518b8d115e 0x10bc242812d0772 0x61c41180330182 0x92c128827b0506) (w 0x17e404b806501fa 0x4142ad892d0446 0x7dc2b640a1810e 0xba42738195065e)))))) (q (q (q (q (q (w 0x223c3ef87cd0c26 0x17ec3ac86370e9a 0x1d3c4578b6907d6 0x25c03287a10b86) (w 0x2a82060c0ed0bf2 0x4162f280fd9122 0x156c49683130781 0x1f340cc8812830b)) (q (w 0x1942e741878e72 0x1ffa0cac5f9012e 0x208c0ca80f50b22 0x1e2c2ad8185030e) (w 0x21d404b80a1002a 0x1ffa020c7f10082 0xed407a83691172 0x225444789271026))) (q (q (w 0x179400a874f0e9a 0x208c04b80650122 0xe4c2ad85a7104e 0x2d9c06040a18bf2) (w 0x25c03284850bca 0x151440540c18bf2 0x1a043ff82ad096a 0x3041d9852b06d2)) (q (w 0x2774409842f090a 0x19441180a10f16 0x209c29781f1012e 0x17e41c9855b0b4e) (w 0x1ce428880148143 0x11f420d852a802b 0x18bc09087ff0a12 0xa0c13e878b0fbe)))) (q (q (q (w 0xc4c45787190496 0x1f343b88777043e 0x204c5ad8027124e 0x169c41380a1002a) (w 0x104297839303e2 0x1fc404380970ab6 0x12d418040158b52 0x1f340c4880b146a)) (q (w 0x1063ff878b02f2 0x16a400a83651045 0x169c41388750b56 0xa0c09680a6810f) (w 0x640208085090e 0xa043484019873a 0x1f7c16280190083 0x21d400a850f0292))) (q (q (w 0x6604385a7104e 0x11340618b6b06c5 0x22245cf84af1016 0x1dc410f8313115e) (w 0x204c0cc89270f9a 0x16ac43a8015073a 0x21c2ac85a7104e 0x162c41040158032)) (q (w 0x21e0328a0a8033 0x51a04bc25b0bc9 0x146409785c9085a 0x212c30687cd0992) (w 0x25c097874d111e 0x209c43a80150f6e 0x543a340978b4e 0xbe44e6856c8143))))) (q (q (q (q (w 0x223c306860f09b2 0x643a7874d115e 0x543db80a101da 0x204c2d3882710ea) (w 0x248c3074097812e 0x1edc06f8097002a 0x25e04b87df002a 0xccc3bc80d70d91)) (q (w 0x170a050c2c90c1e 0x12044664097812e 0x1ffc190878a814f 0x64454580530f42) (w 0x183c3b888af058a 0x209c04b882305da 0x14e00a87b70b4e 0x14c3ef80a702d5))) (q (q (w 0x5404b88231016 0x25c13488228183 0x143c1f8881281af 0x543db86f901ae) (w 0x2a8206bc0971046 0x3043c580d70ee6 0x209c40580530fbe 0x143c5ad40538b4e)) (q (w 0x212c30687cd0312 0x169c41380971046 0x30602980150f6e 0x9c3e68b5b0515) (w 0x169c4138875027a 0x208c2878813002a 0x6443db40d7812e 0x1e842d38827002a)))) (q (q (q (w 0x25c411805300d6 0x35c0b540c18182 0x3043ef805300d6 0x5600a80971046) (w 0x1e2c0d180a700a9 0x14c06087df002a 0x5604b88230ab2 0x2aca029c43d1079)) (q (w 0x2a2c21b8a09045e 0x22bc44a8b631016 0x5443c85e10e9e 0x5443c8b9c80ab) (w 0xa45df406b8872 0x22b403240978992 0x2a2c2f182b104a6 0x209c459875f0e9a))) (q (q (w 0x154217848505f6 0x4cc2fc80971016 0x16fa02ac06b0992 0x1a9420781f30c32) (w 0x15404bcb23043a 0x4cc00a858900d6 0x230c12d85e280ab 0x25430887b70ee6)) (q (w 0x1324352841905c6 0x162400a8133012e 0x17e44138087104e 0x5409980970992) (w 0x1ffc416837f0b12 0x414405405580aa 0x542c485cd0022 0x1ae10588270bbe))))))) (q (q (q (q (q (q (w 0x272a043c015103d 0x1c9c46940978972 0x21e42f480c18eaa 0x2d8c035842f0fe2) (w 0x1e2c1398087002a 0x10bc587406b80aa 0x2d8c469808681af 0x1942f187550e4e)) (q (w 0x37e00a8b230bf2 0x2adc3ff843500c1 0x15b450c882081db 0x183a07ac0870032) (w 0x3b407a8a0b0202 0x15443d080550f16 0x209c043874d111e 0x178c3aa872716c6))) (q (q (w 0x5459185f900ca 0x15603580df0fe2 0x1462035c20b01ad 0x35e2d68033025e) (w 0x15602a842f0b5e 0x206c060c0c10bc1 0x545b180550fe2 0x25944054055810e)) (q (w 0x2ef426480870052 0x206c2f0874d11aa 0x15426487f1010e 0x1542648bba81bf) (w 0x1942f1874d111e 0x10bc10e85f900d6 0xdfc2c4801501be 0xa445a3405580aa)))) (q (q (q (w 0x125c078803f121a 0x11c406a85070e06 0x18040e58701087a 0x1d5c45788d50e32) (w 0x132c257874f0e9a 0x1c54106833e807f 0x106c21385051312 0x2c8c10e82530416)) (q (w 0x132c01f85e10bca 0x1624014880b095e 0x204c00a8b630032 0x2bbc396406b80aa) (w 0x2d5c2df40df90d6 0x111c0a182e501be 0x18040da84af1016 0x2d843b888af0a9a))) (q (q (w 0x204c4ee8b5b0c1a 0x154591806b104e 0xfec04a40df802a 0x464373833d0842) (w 0x35455685070c46 0x2d8406f82b10bf6 0x27743bb82530e32 0x82c410858d0c1a)) (q (w 0xe7400a80191646 0x1ac4138b5b1026 0x1544098b1b00aa 0x292035c06b104e) (w 0xafc0d640a580d2 0x7941c28a47148a 0x252c306860f1366 0x2d8c00c83890e92))))) (q (q (q (q (w 0x1cbc4578087002a 0x223c3aa87270e9e 0x20842c685e10e9a 0x15440987f1104e) (w 0x356043806b1036 0x354014803f1015 0x178400a8b630032 0x1ac40d80551026)) (q (w 0x5401c403f810e 0x1ae014835680ab 0x1ac038c0711025 0x209a035c03f1046) (w 0x208c038806b09aa 0x1db40ea406b807e 0x12d403580390c1a 0x54022880b086e))) (q (q (w 0xe63ff803f1046 0x1e2c4bf8a7b135d 0x24e43db88670422 0x16b445082eb021e) (w 0x1f342d7830514ca 0x21c5b1850106aa 0x202c21b84b500d6 0x209c3ff8015008a)) (q (w 0x1c601f88230072 0x3562d784f314c9 0x1f344aa821314c1 0x209c038881301aa) (w 0x10dc25a8b630072 0x208c00a80451016 0x4f401cc7ff007e 0xb42038c03f1046)))) (q (q (q (w 0x1fc40438015097e 0x1edc55287a100e2 0x35601f8823110a 0x27043d0816710a5) (w 0x5c3c5806b097e 0xe406a838b0902 0x1c43f8803f1046 0x25ac23a40df810e)) (q (w 0x4d44fe807302ce 0x2ae417f813713fe 0x1f3406f87b704fa 0x1204409838b0332) (w 0x1c43f880d508f2 0xfc411806b0072 0xe6043801516c6 0x8cc51e80db1209))) (q (q (w 0xe0c2e984410462 0x1f7c1628019051a 0x1c8c46488af0072 0x2d8c29f87290d86) (w 0x1943d080870716 0x541ce81350bf2 0x14a40ef823e807f 0x65c200882103ee)) (q (w 0x6400786d70136 0x1c8c45780390fbe 0x1a3439486dd0cda 0xe2c5b1853f0e56) (w 0x17e403287a1010e 0xb4400a839d026a 0x209a01fc015007e 0x202c035c029105e)))))) (q (q (q (q (q (w 0x545b181210862 0x1c601c87df010e 0x1b743ba8a2f047d 0x2454394872705e2) (w 0x7ea04dc38b1296 0x84c3e685af09e6 0x202c21e80ff0e06 0x204c04d88270052)) (q (w 0x1e2c007882100e2 0x4d401f816f00aa 0x1f7c00a8b630f42 0x2ae4043839d0072) (w 0x135426587e2807f 0xe2c01c87df048e 0x145c48c4071810e 0x545b181a50f16))) (q (q (w 0xfc3db80870716 0x1c60388813087a 0x1e8458a85790e45 0x545b1843d00e2) (w 0xfc3db80870716 0x13245d080c480e3 0x111c46d86111026 0xa44138015008a)) (q (w 0xb4204dc0390fbe 0x1e8404188130fa2 0x26c3b98725162a 0x202c01488271246) (w 0xe2c01f87b700e2 0x1f7c043801516c6 0x231201fc39d0072 0x302038c021085a)))) (q (q (q (w 0x208c43c808716c6 0xfe1ce8015007e 0x248c43584170b7d 0x544ed8119108e) (w 0x1a0c30580390fbe 0x98204dc03f0fe2 0x23dc19980a102e6 0x643db892303a6)) (q (w 0x543ef808716c6 0xe45c888210b1a 0x5ec10384988143 0x26c0368069004a) (w 0xddc5c880a104fe 0xe400983bb06e6 0x1fc4217850108a2 0x23c43ef409b807e))) (q (q (w 0xe44b440a18072 0x3560328b448183 0x202c455809b0edd 0x1ffc25c84770a2a) (w 0x13241648adb0c02 0x18342038813085e 0x223c1eb874f115e 0x20842c680a10e9a)) (q (w 0x1fc401c87df0032 0x119c4db409b807e 0x15b4523868f080a 0x2584178809b121a) (w 0x20842c6860f0c1a 0x1cbc00a8b630032 0xf5c3aa87270e9e 0x1f7c050874d111e))))) (q (q (q (q (w 0x272204dc0870072 0x77c2b640df85e2 0x22bc00c88cb01be 0x1d3444783d70e9e) (w 0x37e01c87df0142 0xeca04dc0c10135 0x13241c084a1176a 0x202c2238a0b0a76)) (q (w 0x18043ff84b908ee 0x21c5b182c915b6 0x1d3c45780390fbe 0x10bc05087550e4e) (w 0xfc3f880df1026 0x26c59185f900ca 0x2abc07a40c1802a 0x1e8459180c10aa2))) (q (q (w 0x21c00a8b630136 0x1d5439380390fbe 0x26e050874d111e 0x1e842728a9b01e9) (w 0x442b485511016 0x1c9c447809b0a9a 0x1d3c3aa874d115e 0x21c00a8b630142)) (q (w 0x1f7c2ef803f0fe2 0x230c05040118072 0xb2425c86010eca 0xa440580390fbe) (w 0x9204dc011104e 0x146c094812d00e2 0x16b401985610072 0x10bc2d784f30b12)))) (q (q (q (w 0x44413803f0fe2 0x22bc18c8b688143 0x12143c5893f0e9e 0xcc3ff84b50142) (w 0x16bc27985ad156e 0xa440580390fbe 0xfc3f88011104e 0x142c0e288a48143)) (q (w 0x1d5c3ac87190c6e 0x48431885e5099a 0x1f7c01f801904ea 0x202c257809b0072) (w 0x30600888270052 0x202c06fc4af0dc5 0x1f7c00888270052 0x37c40940ed8072))) (q (q (w 0x209c014880b0142 0x28601c87df0022 0x204c217837f0a25 0x209c01f87f101da) (w 0x5143ff847f0022 0x202c01f87f10f16 0x1d3c00888270052 0x5405085f901aa)) (q (w 0x138403c847081bf 0x76c26e856d087a 0x10bc23b851309e6 0x21c00c80c11026) (w 0xa4405803f0fe2 0x235404d8011104e 0x5405080d50e9a 0xdba03cc0df0bf2))))))))) (q (q (q (q (q (q (q (q (w 0x19c436880fb069a 0x229c0e5890d003a 0x10dc545868b12c6 0x1c0403c87ff096a) (w 0x2c8c06a874f115e 0x202c04d80a100ca 0x17e400888270052 0xe43ef80150032)) (q (w 0x18c15b4011807e 0x202c25a80390fbe 0x208c00a8451008a 0x4f43f840198022) (w 0x44411803f0073 0x1e2a00cc0190ffe 0x44411801900aa 0x23d420c82ea8033))) (q (q (w 0x156413e813707f2 0xcc5aa899e807f 0x21f40dd8413167a 0x87c4be85b50436) (w 0x16f40d540558a5a 0x16e25a805a80cb 0x1f7a03cc3170485 0x265435981230d0e)) (q (w 0x86448c86f70dfe 0x207c3db878b0716 0x1dfc24184870fe2 0x1e43e6860b08f2) (w 0xc6c18e8b28810f 0xaf2043c243010e 0x7c418787df0566 0x1b0c23983810b76)))) (q (q (q (w 0x21a435586b11192 0xb8c305877f00f6 0x1e2a04dc7b71316 0x26c3e640a1890e) (w 0x121c05082530bd6 0x1e4043824308f2 0x266c2598a3c8137 0x1e8448483a3110e)) (q (w 0x149c44a88c90ffe 0x21a434286ab0d62 0x30612c807b1042 0x1a4440580a10f6e) (w 0x11e43bf80290136 0x1f3412182e30c16 0x1e44c580870b62 0x306060880a8137))) (q (q (w 0x30445b89eb0d09 0x2843db898b0f9a 0x121c014809b0a3e 0xb8c30584790efe) (w 0x1e404385b10486 0x21e04382430f82 0x26e3b2843d0cb1 0x4940d781f70659)) (q (w 0x180c33d86930b16 0x2c425b86210c4a 0x4fc1ed80ad015e 0x252416083a7064a) (w 0x232435b88810d8e 0x24ac35586ad115e 0x159c048881f0f42 0x14042f68229119a))))) (q (q (q (q (w 0x2c2c014880b010e 0x2e443ef87b704aa 0x2e9c3e68005104a 0x103c289409180f2) (w 0xc7401984f3010e 0x24604882430636 0x4cc5b189f30f15 0x2dc11e85bb008e)) (q (w 0x262c27987b70066 0xc14186830b061e 0x11e048808705c6 0x1ec0b88aeb1289) (w 0x1e84032881f16c6 0xa1c3c58b0b0f6e 0x21ec442854d04a6 0x24404385ed0be2))) (q (q (w 0x190a023c047069e 0x12bc5b740878972 0x24e26580928123 0x13da050c38b0ea5) (w 0x155413b40ad8aae 0x2c62ed845c815f 0x2de165883f1495 0x1612060c2bb15c5)) (q (w 0x129c52f80331442 0x19f45658b730192 0x87c4ea844712fa 0x96410886848193) (w 0xa0c20640d5887a 0x202406a878881bf 0x2cf415340ed8f6a 0xf5207ac50d01e3)))) (q (q (q (w 0x1a07dc5870826 0x235c07a40ff821a 0x1cf410d81bb01f6 0x117a07ac97d043e) (w 0x225c1d4410180d2 0x2c29a80fa820b 0x2ec1e988728247 0xe8205dc85d01d2)) (q (w 0x22bc17e412989a2 0xe9450d84a6825b 0x2b9c230413790ba 0x124c263414386e6) (w 0x84c53887030a02 0x1c84068884907d6 0x22bc48286b705d2 0x163c2b78018828f))) (q (q (w 0x84c0fc86470e6e 0x1c84068884907d6 0x22bc48286b705d2 0x22bc15d8a8a8293) (w 0xb1c4aa416b8ffe 0x5ae0b5880a82df 0x8ca0b9c1490fbd 0x84c12982890362)) (q (w 0x1b7c3d041798576 0x1c3c00b87b702b2 0x1e2c24180c10406 0xaec10981a30bea) (w 0x11446481790ab2 0x3063ff817302d6 0x3043ff8a891025 0x14444440c1915e)))))) (q (q (q (q (q (w 0xbcc02b87b714ee 0x290c0e481f9046e 0x642b787df1016 0x52435b88c90426) (w 0x16244e6888d0182 0xaec300871f07d6 0xe2c2254051915e 0x146028881282d7)) (q (w 0x16dc3ca82590ef5 0x6fc09f861c82e7 0xbcc02c8881074e 0x1e543bd87a30f3a) (w 0x5cc119887f0d6e 0x5e646482bb0426 0x185c23c875b1469 0x78412086ad0ee6))) (q (q (w 0x1a4c301858b1456 0x22bc51e8625096e 0xdc066815b00ae 0x2a941ac81730466) (w 0x6164648a3f08f2 0xe9a0c3c881103d 0x1edc4d282f3030a 0x1d6c0bc880b030e)) (q (w 0x5cc43f823300ae 0x84c51f8aa506b2 0x11e435b88c90576 0x1f7c02880c10a1e) (w 0x30641380518292 0x5ba083c051020d 0x41c45785f9008e 0x204454588068293)))) (q (q (q (w 0x14445782bb0292 0x2ce450f4051820e 0x1b3440541498392 0x22bc08380471026) (w 0x4fc22740c18182 0x1ffa083c4930886 0x168400c416f8686 0x208a0b9c8af0e3e)) (q (w 0x52438141798182 0xfac35b8213020e 0xaec30084b90e3e 0x102c12e4107915e) (w 0x208a0c2c2f505ee 0x2a2c033418784e6 0x19dc3308697030a 0x149429186270c52))) (q (q (w 0x167c14b881f006e 0x209c52181c103f2 0x36c1f581730d6e 0x232415d82370c02) (w 0x22bc38f80190ade 0x3040c382130e06 0x61646482bb011e 0xa5c17b84930169)) (q (w 0x18ac0e081f9104e 0x84c32d86610ce2 0x1c7c1f581730d6e 0x64645782bb0c02) (w 0xec0c8818700cd 0x23c060818508a6 0x8dc457860101b6 0xee46482130576))))) (q (q (q (q (w 0x1ed43d6854104cd 0x23e13887a104b6 0x1c0c0218571074d 0x1c7c06086b70426) (w 0x124c0fe4043915e 0xfac0838086830b 0x1c7c0e482bb0c02 0x612043c03b115e)) (q (w 0xae4521804308a6 0x9ac13887210466 0xfac35b88c90426 0x1c7c0e482bb0c02) (w 0x7f2021c03b115e 0x23241198453010e 0x52438181c90a02 0xaec300871f07d6))) (q (q (w 0xae4109803b115e 0x9cc02f8a42820f 0xec0e488c90426 0x1c7c15d860107d6) (w 0x15bc0bc878b115e 0x17e457871f0032 0x4fc2498a1503f9 0x1a9417183a70e42)) (q (w 0x10c0a487030f42 0x1adc10985010266 0xfac0e4890d00be 0x22bc38f82bb0c02) (w 0xfac25d41498076 0x1c7c0e482bb0c02 0x2d20c2c03b115e 0x4fc149829705ee)))) (q (q (q (w 0x604381850002 0x19dc0a48a71031e 0x72435b82130c56 0xaec30083eb0076) (w 0x204a043c8af0e3e 0xb8c105808f0812 0xae402182950f42 0x180404384c101a2)) (q (w 0x232445782bb0426 0x5e402f832b0d6e 0x7242b8858e80bf 0x6140c78146810f) (w 0x1c340438703142a 0x191c315890d0e6e 0xe9c390813f01a2 0x1adc10987e505d2))) (q (q (w 0x18041f5803b0392 0x30402f871f0576 0x19dc0004087915e 0x72435b82130c56) (w 0xaec30083eb0076 0xa52000c8af0e3e 0x63c00080d10f92 0x180435b8213051e)) (q (w 0x645782bb00be 0x203c5388043020d 0x17c30088c912b6 0x404388af0576) (w 0xee23b8a4e8003 0x60b98001104d 0x257a021c88b015d 0x2202fc00104e2))))))) (q (q (q (q (q (q (w 0xdcc058408793b2 0xa1424c408f8446 0x13cc06b40af8416 0x1f7205ac42f0b5e) (w 0x62427640d1916a 0x5bc5cf40d789fe 0x1dc445780c1007a 0xb5416e403d81ae)) (q (w 0xe34303845d064e 0x444da40d788f6 0x117403883788023 0x5600a8af080e3) (w 0x1dcc37c80a10f15 0x1e3403d8864820f 0x174453a413f901a 0x98c48c8a5b0dfe))) (q (q (w 0x51e1c5817100f6 0x1e9403d852109ad 0x1e3a0a4c38b0ef6 0x52425f8a690a42) (w 0x20920a4c20f0716 0x154c0a3416f800a 0x51e3cd87850fd6 0x273404884ad0d29)) (q (w 0x1dc43bb88af0e32 0x12bc21e807f0c1a 0x1be43b980f680ff 0x12043c1878900fe) (w 0x6ec0ab407f88fa 0x3a416782e082af 0x118c36d83cb10b2 0xb422381bd0ca2)))) (q (q (q (w 0x2ec01241738016 0xaa452683cd12e6 0x218c1e040bb8186 0x257408a80c3055e) (w 0x19420bcc44710ae 0x111c08a81130176 0x30c455817910ae 0x5e600c85fc8177)) (q (w 0x61605d844707f9 0x73457380a30679 0x5cc1678add003e 0x4dc1e5846308ba) (w 0x30c22381090ca2 0x61418180bb0016 0x1fa2051c0c31156 0x217c44f860d170a))) (q (q (w 0x224447841879046 0x22c3f388330c22 0x22c00c81868117 0x27840bc408b9046) (w 0x22c26488aa830f 0x22e01480a30186 0x22c10f831306c5 0x2ec00580c3005a)) (q (w 0x30c455408b830a 0x5cc00f8ae68147 0xbc223868108c6 0x5e2017c1850176) (w 0xbc3284173929e 0x28c04584470902 0xbc09b845c805f 0x2ec00580c3088e))))) (q (q (q (q (w 0x73c0ba402f830a 0x30c01780051156 0xbe0c280bb0016 0x2052045c0dd03f9) (w 0x27da051c7ef0aa6 0x1ec20f40bb8052 0x1eda06ec7890f6a 0x5a09bc80b0f76)) (q (w 0x7ba0bac17d1656 0xb9c42b4115822a 0x44c087893882fb 0x44e18a85af1662) (w 0x5d60f3822102e9 0x22ec17f80871675 0x10941dd408784fa 0x7440d0418586ee))) (q (q (w 0x14dc052418f833e 0xedc1b9818f02f6 0x4c13f8185004a 0x216042829c814b) (w 0x7a409c808f013d 0xcc0bf81a103fe 0x23e009827f014a 0x117a04fc2850261)) (q (w 0x60456940a58bae 0x27a024c2790092 0xc3c34c409f80da 0x2ee05d8b5c8263) (w 0x2209cc05d1099 0x104022417f81c6 0x55e0bd81568083 0x61622882db1015)))) (q (q (q (w 0x13f20c7c59f0031 0x11440c487cd0176 0x1dc20c8c8270f6e 0x6243e6819100a2) (w 0x3dc413405188a2 0x72c52140f79026 0x125c1ef856f019e 0x17f40bc8601092a)) (q (w 0x3dc3b888af0e02 0x209c2678437097a 0x146028880b1026 0x2ce01b80cd0165) (w 0x1f340c487bf010d 0x12f4113408788a2 0x3cc4fc40cd899e 0xdb406c85070ee2))) (q (q (w 0x27341418a670fae 0x10dc0288a530412 0x72c38986eb099e 0x1d7c2fe84510c02) (w 0x22cc40984bd104e 0x33e4098827099e 0x6243e68041004d 0x1144067880b0083)) (q (w 0x114402040cf80a2 0x334405404180a2 0x204c41380cf0082 0x133c01380868083) (w 0x22d42ac80451016 0x114425e80411112 0x1060288813104e 0x56c1b6819d08a9)))))) (q (q (q (q (q (w 0x17437786cb02ba 0x1d7c19d877b0f06 0xb1437682db0eca 0x10dc25e84511696) (w 0x17608981fa80a3 0x15940d3821300a1 0x2ae42f6863f04be 0x202c40984510bf2)) (q (w 0x1043e680bb0052 0x146442804100ba 0x21e36286d31265 0x33613e85650bdd) (w 0x33e020805d1719 0x114406789bf1225 0x122405d8813097a 0x1740af40cf80a2))) (q (q (w 0xa440984bd0bf2 0x33c228848b019a 0x102028c0510082 0x14602880cd8b4e) (w 0x204c25e88bd0f6d 0x2ca067c0bb00a2 0x108450286e50ce2 0x264c1f08403010e)) (q (w 0x24d424a84971266 0x1be436587190236 0x1d7c3b4894d0dde 0xb140c282470eca) (w 0x202c21b84bd120a 0x204c05d80410052 0x1fc453d87de81b3 0x24442d0882081e7)))) (q (q (q (w 0x207c54f86f71616 0x202c21b881301e6 0x14406680410052 0x21f2020c0d9019e) (w 0x223c5504051877a 0x33e5548040819b 0x104023803d104d 0x223c5e0403d88a2)) (q (w 0x6438f40d98ebe 0x6243e6859f01b2 0x1040238827008a 0xf9408240d988a2) (w 0x1e84521805b07d2 0xbf429287f10f16 0x52c2cf8135103e 0x5e42b7803d019e))) (q (q (w 0x2c4454581cb096a 0x16e02080d91016 0x2c2c52183e90e2d 0x16c0bc856f05fa) (w 0x10dc5888a8b0396 0x16e06c880b096a 0x16c3b286ef03a9 0x36440584b5086e)) (q (w 0xf6020803d10f6 0x10601e85cb0081 0x1c7c3b286a10ff1 0x22242cf8b8d0032) (w 0x1140c485590f9a 0x16e01e804108a2 0x241403984c50fbd 0x1bbc33787650132))))) (q (q (q (q (w 0x226c28187cd0de6 0x1e84007806304de 0x202c25a87f10f16 0xf40208ab900b6) (w 0x1ffc01ec0cf0bf2 0x15c219845e8083 0x2dd201ac31f006a 0x1d943928aa9026a)) (q (w 0x209a02dc0191092 0x16c04180471472 0x64424875f111e 0x209c23c803480b7) (w 0x3242af4035808e 0x20e0628805088e 0xd602080350f6d 0x3043b88a350c25))) (q (q (w 0x172c23c80708183 0x3d2038c21f0e7a 0x1f3403885d70b82 0x17b401a80830182) (w 0x11c41385f91552 0x207c02d804108f2 0x82c24f40358fbe 0x1c61088a1080b7)) (q (w 0x10aa001c003159d 0x215c5b982af14be 0xcd2041c02f02ca 0x1d7c356888f0c22) (w 0xac32040c18eca 0x33e2f2874d15a2 0x21ba06cc0191091 0x34c0ee80ef006e)))) (q (q (q (w 0xcc40e1832f0326 0x8cc2f18293064a 0x230c35b8637121e 0x1dcc3b887790d42) (w 0xde159821304da 0x212069c17f054d 0x11fc04f808f0256 0xf7420283c6810b)) (q (w 0x78c2ba85770a4e 0x13a4421860d0c1e 0x27e2208702811f 0x3c4077c17f055d) (w 0x38c00340f1843e 0x26c44b9810f01e7 0x3de0f286bc81eb 0x27a082c2170c49))) (q (q (w 0x8ca04fca57042e 0x141c48680db0586 0x84402740db8c7a 0x2a84413404f904e) (w 0x11742358462821f 0x11241e483610227 0x104412400b8016 0x17208dc0050083)) (q (w 0x2374550405d8b4e 0x15400c412b9016 0xd202ac11b0b12 0x4aa0a5c11b147e) (w 0x28fc0a587df00aa 0x1f7202ac8270236 0x4ae4da85ff058a 0x4842838a830e29)))))))) (q (q (q (q (q (w 0x204c25786630f16 0x202c08d87630fbe 0x12c59d414b80aa 0x1d7c30082b11362) (w 0x87c0b9873d1166 0x22ec17f88270236 0x1d8c40984af04fa 0x5bc0a580551016)) (q (w 0x165c1ec8a368097 0x219428385050196 0x1bf424a84970e32 0x133c21e8aa10eee) (w 0x32e190817480ab 0x40610d84810201 0x3be0a780ef02a1 0x297a025c05d0095))) (q (q (w 0x5ac410405d9546 0x93405d87f1103e 0xbc04480df00ba 0x11e40148827043e) (w 0xa0402585670be6 0x6da02ec11b1656 0x12c014805d026a 0x87c58283628113)) (q (w 0xc4452f803281bf 0x14bc5b980df026b 0x177401780890a62 0x12c10f811b088e) (w 0x3142b585f28113 0x111c2ee808908f2 0x38408d804b043e 0x4d452640898236)))) (q (q (q (w 0x50c10f802f16e6 0x12c223819b003e 0x224141811b08fa 0x111c05285dc818b) (w 0x7c062806f043e 0x46c141847d0336 0x7aa037c04b0112 0xde455e802307e6)) (q (w 0x117c0058a770bd6 0xcc52f80bd0aae 0x111c2ee802f0622 0x9f402e821f0236) (w 0x224025806f0506 0x2dcc2978a988017 0x174551825102a6 0x177404482830016))) (q (q (w 0x12c10f811b088e 0xa0c00580ad02ee 0x87c002808904fa 0x12c064804b0236) (w 0xa4540800b8236 0x2bdc2544023805e 0x8c223816107a2 0x12e3268a808047)) (q (w 0x1e2a02ec69f1049 0x202c171806901aa 0x21cc1ac808c80d3 0x215c4b8851f00d2) (w 0x1edc01183030436 0x11e419b40698016 0x103c2c481d91026 0xf3c14f858715ee))))) (q (q (q (q (w 0x8c405873d0a66 0x209c1a8882502c2 0x2092034c069060a 0x12bc5cf406f806a) (w 0x202c05d80ed0182 0xb8c412806f0202 0x25c4296851f0046 0x1be034800b0436)) (q (w 0x1f7a044c11d0fbd 0x1edc439807312f2 0x222046c8250436 0x20943db808d00ae) (w 0x12bc08080ec80af 0x2094037804700ae 0x215c4b8851f0e12 0x8c40582e30016))) (q (q (w 0x15202bc0690436 0x1ab406e84af0122 0x2ec30880c10ee6 0x209414784790902) (w 0x21b4058800b104e 0x202c171835d079e 0x15c39e80690046 0x1541d8858680ab)) (q (w 0x15c39e829f0a66 0x1428640558e12 0xec409188d702c2 0x15433981bb0c76) (w 0xec407d40238046 0x14d422380ff0042 0xa8439e82a30ce6 0xc1402740218046)))) (q (q (q (w 0x202c171800b0f6e 0xf2428f873d16e6 0x12c01182a10042 0x86011800b021a) (w 0x297c5cb82a513a9 0xbc59780330822 0x1fa011c1b90366 0x372025c47900f6)) (q (w 0x1563568719119e 0x2e6a02bc4f9022d 0x1a62ec885706ba 0x1be42b858112e1) (w 0xcac025c04b10c9 0x209c24084790276 0x1543bb407f904a 0x1fc093860d0ee6))) (q (q (w 0x182407588250232 0xa643db88270ec6 0x161c011880b0e7a 0x117c24084790ce6) (w 0x2c010806f0a66 0x3ac084861a8047 0x161c14c80230c9a 0x84037873d0a66)) (w 0x8c1ae84628047 0x11c02100de 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,27985420347),(1,2804229396313126699027),(2,2072825),(3,981874339568910491),(4,119857237680279),(5,16711639223),(6,106663500800149),(8,14020579407059661627483),(10,8634116626737590403128),(12,15704498285),(14,224855228514332),(16,1121525514127270075),(17,5050904370040059796246218862182548),(19,139653010489403),(20,2089179),(21,563016479579676728),(23,120410818961567),(26,1121522766153515133),(27,14130750945498814201915),(28,16711852104),(29,123709353959584),(30,16711131221),(31,631424684265006601645015236760),(32,16913473748),(33,36573843326437971049390105),(34,136904634491092),(35,17114800353),(36,70126220951334575603638441),(37,5050857321666301721077534144593975),(38,124257028997271),(39,1143968187529281591),(40,1062978717226393675),(41,4464580494081135149106),(43,628941247846507786920705343638),(45,1013416031648293017),(46,208924122652732),(47,563016480854597673),(48,37783396357874051482624025),(50,140203236532414),(52,8707921657017786589357),(53,8080142335277456433225),(55,8670915577230617174170),(56,1396146674501804054),(59,93696436745360302324047897),(60,17114603707),(62,1697923586884821033),(65,71335294313383193931636898),(66,574471885933533171827502031001),(67,7140255034234606748808384871096405),(69,29017651170518961222033452),(71,35811050049725735219482459026717039570416543563804),(73,106398090135933532204376085),(74,113262651236535),(75,208915598630941),(77,209463542505522),(78,139102718173394),(79,126034317165496074863132702),(80,12618036868860898369561),(81,8486511190181134729257),(82,124809067012244),(83,136904701550745),(84,17114603703),(87,905329639316308121),(89,1270046982769172501),(90,140202833682625),(91,14020912673430610313261),(93,1835103),(95,873801142920011931),(99,68311909709049317496742046),(101,1121523315103948969),(102,27717001307),(103,2576175541246725730971959706239004),(104,1121519463859748928),(105,65893467774016297914032279),(107,9335065928325274271897),(108,208922913775681),(109,64474697966349289343024426574252703776),(119,65893467774016297712771223),(120,65894058083342404176658583),(121,981888633555632283),(122,8670974137219912523939),(123,23576414949485369715122206),(126,25301082203),(130,218257487716386),(131,14130890564236034514999),(135,25637666907),(136,1040432681274720425),(137,9187437930889862471836),(138,122608902725799),(141,2040020),(148,12986944727088863125535),(149,14020534407897295978587),(150,229256563695645),(152,9408708769088319774873),(155,1540350931543195745),(156,3136288802389140717589),(158,16711852233),(159,8486484142196567883831),(162,229256563744853),(163,524947029146772580556220284983),(164,318542515164937742757166504617745502887986),(171,71031291808899631072706723),(176,113262651236539),(182,4685909895569302265906),(183,2039932),(188,208922913775708),(190,909835989534859443),(193,8080646798916378493114),(195,1053911040402358328),(196,136903896236219),(199,15503171693),(212,2804229396314603143186),(226,11806407135271382786080),(227,11806208971939237896224),(250,32342566113838216547549225),(256,841897152841763201380898062356),(258,1531274456545517588),(263,69521278309077307217870931),(269,14295916706),(273,13020618931),(282,1387175208099717139),(284,11363757346092111659033),(286,123709555335328),(291,4612122919274396827713),(295,7121285486198861906070),(306,208915598762029),(333,136904768659609),(346,66527030845495),(355,1135030266031145053),(359,112163139592379),(361,16980123835),(363,2072763),(364,123156577337403),(367,138552223965370),(370,15034212510),(401,1139522318839939227),(404,75264266360667489172652181),(412,170436517363774),(416,68009678281180453717606574),(424,16980467905),(425,3858494480456976601921934945988250538143498258),(428,136903493427353),(429,70126184012814281074090120),(433,70729171052474814881349786),(435,229255355588658),(438,12544348966810664149065),(440,103371643980144692064665682),(449,188022797180995),(455,69825901248591),(459,31133455745708161044389913),(461,15533194443543337681064),(463,102762089251004096147169351),(469,338959789466915542880078902795948510199972),(470,1039908021006561062673329954860),(471,1540287703718469705),(479,188022796754963),(491,210015244263471),(497,29017651170518961557438492),(504,1540284404982013977),(506,140203236532417),(507,130305551278274),(529,196819561537603),(540,1013431975439507609),(541,66527366463561),(546,17114579127),(564,125731753547593655125327897),(565,9187455946937571967125),(591,8301904131263286288537),(594,1873567270283255867),(607,463910897484898329),(609,136904768757973),(617,959382182505455771),(621,123157785346099),(625,1396221450084860056),(628,1720563082667376671),(634,75263639117310942233673896),(636,139653010940122),(637,14631469139),(647,136904701649109),(672,1013416031782510745),(679,563016480854810653),(703,123153826127928),(713,25637380193),(714,227055728476219),(716,3383607),(721,128108205899935),(783,213859441066002),(785,216059135492124),(794,187475121897532),(795,3547457),(801,217708402933788),(802,7010586999661312336025),(804,1013420430365892761),(805,213860246470686),(806,17114685598),(807,16980091029),(812,231453774987314),(815,15772475550),(817,136903493345433),(819,23576045938027306682605586),(820,3350807),(821,3449113),(823,3547417),(825,129206710657187),(854,3449143),(857,3547447),(871,188022797148227),(880,3219787),(881,68727597662273),(892,3449175),(896,3416411),(897,229254751731762),(899,3219805),(900,16980467899),(901,3219821),(908,3514721),(910,918840439406518426),(915,3481959),(919,3416427),(921,3481963),(925,123159933067357),(926,129206912049330),(930,14094177263506634293307),(933,767586904140674781940600422438),(937,1540282754305286169),(941,120411020501140),(944,563016481123041336),(945,139653010899039),(949,17114497107),(959,14228111443),(969,864793395251576953),(996,105565599555647),(1008,2089050),(1009,1032282),(1021,13624737989),(1036,37782916801080430097506354),(1037,109959283810407),(1038,69827109306424),(1046,1013431976244813977),(1056,4612231013362907709496),(1057,215509513912350),(1058,2877989338365145890834),(1060,208915598770241),(1063,869298094726308000),(1067,13020651699),(1070,14698569890),(1072,210015244525630),(1080,126043725032012859100938275),(1082,1892510),(1083,25234178169),(1084,126457259958377),(1092,136904768495799),(1095,3383679),(1098,3416405),(1103,25703686200),(1104,17114448030),(1105,27918278712),(1107,4464526443738177142804),(1111,3416445),(1114,16711688361),(1115,136904701386921),(1116,186922681532441),(1120,869297544702009494),(1121,3449209),(1122,8302007725050905723032),(1123,16980484252),(1124,3416373),(1130,3383639),(1134,210564866211905),(1138,4464580486933705687065),(1140,1585320401323122720),(1146,140202632290487),(1148,2072769),(1150,70126220802705891154796680),(1154,208915598639169),(1155,1540287703718445129),(1158,213310356422684),(1159,1387175210046152740),(1160,1878059875398467634),(1177,1585320401255964752),(1181,1693419985244192809),(1182,544992735221301270),(1195,1540282755714572313),(1196,1540287703114391574),(1200,210015244263483),(1203,25301082206),(1204,12885893177),(1208,124258908389563),(1209,1058450378587398298),(1216,139104127262869),(1218,1144051209583648827),(1221,12483739699),(1230,136904298897592),(1231,1040435979809480854),(1232,11275280441),(1238,8744801627218759721096),(1240,1058450378654703779),(1242,1711436585126076507),(1248,423376851571097625),(1256,15906726044),(1257,1925278),(1262,69827109331000),(1265,170428463505433),(1267,129757943029936),(1270,28186763326),(1271,155586130198558),(1277,2072685),(1285,572023680109625400),(1289,109962438058089),(1294,25637412991),(1302,12765570287955625025562),(1303,25636626511),(1306,14630772831),(1308,25637372031),(1309,188022796804115),(1311,1121520016569147575),(1312,28186763361),(1313,490950638600290332),(1334,563016481123033144),(1341,136902688120985),(1352,188022998654998),(1353,210015244476478),(1354,23019380833),(1358,188022998655046),(1359,1540287703919845449),(1360,25636626523),(1364,16711950537),(1367,210015244263455),(1369,544992736093814834),(1371,123709958037705),(1372,16711606441),(1377,1121520017173291168),(1384,27717001295),(1390,7527140881267734954138),(1392,1540300898462031945),(1395,107212853936277),(1396,1396146674501730326),(1401,1148520721666203814),(1409,3948071662765442908210),(1413,1490995),(1422,7600914342914796273814),(1425,126455112474729),(1427,17114603713),(1434,1878069771338784859),(1435,4612122919274396745760),(1442,1693479915003781176),(1450,842270998262964375),(1452,123159530414173),(1453,15033426015),(1456,12214804537),(1457,15705358435),(1458,1144052858850607199),(1459,1013428676904624287),(1465,986394983572717723),(1466,1612417324895764584),(1471,1053968770869780564),(1478,12483272765),(1480,12885925949),(1514,1008908579635978298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2268668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xe6401985b100ad 0x117420b847908fa 0x84037873d02fa 0x4fc08387f080ab) (w 0x45c01985b30c1a 0x2ec3db882709f2 0x168c26140578b42 0x116c02b823d0066)) (q (w 0x6e42c1805506e6 0x3941558083009a 0x2c01180e900da 0x8403785330ce6) (w 0x161c1ae845c8047 0xdd422e404d8a66 0x120402681b3004a 0x84037802315ce))) (q (q (w 0xdd40348024809b 0x1cf4011804d08c6 0x11aa011c02100de 0x136231845d01d2) (w 0x6342f783ab09e9 0x16942e285c108be 0x2b740b180e90b3e 0x75c0268375004a)) (q (w 0x8c2be857b0556 0x84005806f0e7a 0x2e44e940238ce6 0x44a012c9d10046) (w 0x14cc012858706ba 0x134c011873d054a 0xa94012858706ba 0x96011873d0a66)))) (q (q (q (w 0x209402782ed0095 0x147c3db8709104e 0x11e43b1880b0016 0x2945b980bf0c9a) (w 0x94011800d12e2 0x3d4561400d8ce6 0x26c407180070206 0x3410d8973088e)) (q (w 0x4dc40940078042 0x174028849a8047 0x18343b888af0e02 0x3d4219861b104e) (w 0x25cc4d880ab0562 0x111c40580210436 0x1c2400380bb001a 0x5ba003c7090082))) (q (q (w 0x143c08d400d807a 0x28d44ab878a8043 0x963b986f91016 0x1441280210e75) (w 0xa6c08d4041891e 0x2c09b404b8ab2 0x17f43b286f9091e 0x12c00288250082)) (q (w 0x21d2010c0211026 0x84405811b005e 0x644fd88248043 0x183a010c0070042) (w 0x2c3db82ed11ba 0xbc0038018805f 0x1bdc54f402f82de 0x6440987f1166a))))) (q (q (q (q (w 0x1c002813d104a 0x209c02380291016 0x8440f811b005e 0x1ffa020c7df005f) (w 0xf4010803506b2 0x2aa40a3404b82de 0x1edc0c484fb1002 0x5bc01e80210016)) (q (w 0x1dcc51c404d8096 0x8440038b630cb2 0x11c413800b0f6e 0x13e405843d0042) (w 0x11e402783290eb5 0x12e0258007009a 0x12c3ff82871339 0x840b78035007a))) (q (q (w 0xbc45a87de8097 0x1361698040805f 0xd643f783970f11 0x1ff43cf8521027a) (w 0x840038815102e 0x12c00587b70422 0x134412803d005e 0x164c107404f8082)) (q (w 0x1fd435689110ee6 0x270425f824508d2 0x844010800700f6 0x13c02580bb005e) (w 0x2c3db817104ae 0x1460208359027a 0x14842a9806b0291 0xd64028878f0f06)))) (q (q (q (w 0x8440108007027a 0x104017800b0f6e 0x29ec3a54051809e 0x1c0c0fa86ab0fd6) (w 0x13ec405880316fe 0x1c0b880510312 0xf402082110042 0x1edc12b804d104a)) (q (w 0xf0c4f740518016 0x278c03880f90166 0x1acc24b84950132 0x1bdc37f87010cde) (w 0x202c10784af07e2 0x5a4422405580f6 0x844574807700e2 0x1641c386ad04ae))) (q (q (w 0x1be404c87530706 0xa44138a410cd6 0x1e34007807b00aa 0x200409e83590fe6) (w 0xa3c12b80511052 0x8400580070f6e 0x209405d803d005e 0x13c020804b009a)) (q (w 0xa454a8826801f 0x1e643bd81490142 0x1e8c3cd813d06b2 0x8440108007001e) (w 0xf4017800b0f6e 0x12c02688250176 0xd2003c04f0082 0x2e08d816f0a1e)))))) (q (q (q (q (q (w 0xacc0908b371049 0x1c3e68783000a 0x91c412400f8996 0x132c007838b000a) (w 0x3e40f80291016 0x1dc2010c00b1025 0x198c007402f8002 0x1d9201ac0210fbe)) (q (w 0x168400c86030736 0x2e342f68567006a 0x12bc08d813d000e 0x209401080291016) (w 0x3c3ef4035800a 0x4f401a84810042 0x4252400f8236 0x2ec00387cd0fbe))) (q (q (w 0xd60058827104a 0x1f3405d802f0e89 0xd2017c00b000e 0x2092007c005001e) (w 0x32c4138005005e 0x1dc4430402f801e 0xbc3ec800105d2 0xf400387cd0042)) (q (w 0x9c4138005104a 0x169c00387cd0016 0x437b400b801e 0x8601c811a801f) (w 0x2ec00086f7120d 0x20541a8843d104a 0x8400580070f9a 0x2b84405402f9016)))) (q (q (q (w 0x1f340b780010dee 0x840238827000e 0xd6451f8370806b 0x10f426f80351002) (w 0x1c3e680010dee 0x202c010839d0016 0x11c413816f001a 0x1e7a017c02f006b)) (q (w 0x2c19580a301a2 0xe2c5818021073a 0x205426d8817087a 0x202c0178021000e) (w 0x26143e6402f806a 0x182c0178501000e 0xd64012860c806b 0x202c01784cf0016))) (q (q (w 0xdc2012c0350f6e 0x1c3e6843d001e 0x2c1ac8021073a 0xbc41285010176) (w 0x2ae401f400f9016 0xd64007800b1112 0x14040058025104e 0x343ff8005005e)) (q (w 0xe740038182801b 0x3402284470042 0x1f3423c8026801f 0x11445a8029000e) (w 0x36007800b001a 0x1f3400086f70045 0x2224053850f000e 0x2094006800b0ab2))))) (q (q (q (q (w 0x143c16c848f000a 0x22dc00680070f9a 0x1608d800d0016 0x2d5415380f3055d) (w 0x6f400f8008800f 0x54412400986c6 0xa403282c71046 0xc5410f824b04a6)) (q (w 0x14411400b800a 0x267c10d800a801b 0x4440a400b862a 0x22bc393853d1056) (w 0x2d14591874f0eaa 0x2c03c882316c6 0x9440b380291016 0x87c18a824b04a6))) (q (q (w 0x151c0c5400b800a 0x94400585dd02a6 0x32005c21f062a 0x4ac3b288c30bca) (w 0xa440588250032 0x87c18a824b04a6 0x2e00588c100f2 0x261b1800901a5)) (q (w 0x3e41280190ec1 0x53408585ad018d 0x24077800702aa 0x87c01483150016) (w 0xac4129800e800f 0x3bc57980070552 0xa418a800b0012 0x1e0028823043e)))) (q (q (q (w 0xa458e81ed01e1 0xb40188315043e 0x26d44124007800e 0x6409540099026) (w 0x3e00288308017 0x1f9a002c0050f79 0x32007c00f04da 0x158c024401196c2)) (q (w 0x7e1128156802b 0x442010c5550085 0x12ac04340238446 0x9e223880a804b) (w 0x202a014c85d1015 0xf4c405402d879a 0xc61e8880a805f 0x202a01ac4eb1015))) (q (q (w 0x30c405403989de 0xfe5b9880a807b 0x202a020c4a31015 0x129c40540438942) (w 0x962658024808b 0x11e23d80270139 0x19a40408a3b092d 0xffc21e83910daa)) (q (w 0x1f3400380048093 0x176c02040058422 0x12e01e80390552 0xd621480350a31) (w 0x1361dc841706b5 0x102027c4df075d 0x279c450403f807e 0x15a44d640518416))))))) (q (q (q (q (q (q (w 0x12d401a40558026 0x166264804280af 0x58202ec03102c1 0x2062032c2df006a) (w 0xc40214069896a 0x10c19180408063 0x10e302860703ae 0x1ae232835f07ed)) (q (w 0x1b63a6888f021d 0x227c037c7c91525 0x10e013804280e3 0x231428e80e70c0d) (w 0xb5c3c94077885e 0x11ec03580d680f7 0x1ec006406b8c0a 0x1814303898100d6))) (q (q (w 0x181446380e70076 0x1b42f2403b8c0e 0x1b64b4807080d7 0x1c6231864f0c0d) (w 0x1814071859d05b9 0x1ee16b80450c0e 0x1d3444782d700dd 0x1fe413806f8bca)) (q (w 0x25a403887fb00f6 0x25a403f4071801a 0x1c60068071004e 0x1c6038847700ed) (w 0x25a4038806f008d 0xec054800d104e 0x209c50e80428077 0x25a42f2874d111e)))) (q (q (q (w 0x17943a6888f1542 0x10e006882712d2 0x114023c03d13a5 0x12c4474402d805a) (w 0x2c2c488406f823e 0x36a038c81f1042 0x196c0338121038e 0x8cc0a083bf0c3e)) (q (w 0x243c159859506ce 0x132c037843d0426 0x1f7c40987cd1042 0x1d5c38c874d11aa) (w 0x1d3c46487590c6e 0x10c3f084510bca 0x168416b803b12d2 0x41201dc00d0086))) (q (q (w 0x1aac2714043842a 0xa6014803e80cf 0xca01fc03b0ffd 0xad407b406f8072) (w 0x1de21a860f09d2 0xba43e6803712c1 0xde3ef82d70f9a 0x209c01b82d700d9)) (q (w 0x2cc5164037801a 0x10dc44a870108ae 0xf14021867480db 0x1c0421b849500da) (w 0x1ee267896680db 0x24c367839f0091 0x132c54e8a911266 0x4a4255845508ae))))) (q (q (q (q (w 0x1fe2d380368093 0x4c242842f0099 0x179c2a68b2310f2 0x262c381874f00ce) (w 0x182c01d877f00f2 0x1fc5b1803712d2 0xdc05480370b42 0x1243da4067801a)) (q (w 0x235438c82110f5a 0x1d5c44a87010e06 0x1e62f2874f0e9a 0x235438c80251025) (w 0x1d3c3a68757112a 0x1ffc03c89690bca 0x1f84305803b0efe 0x14e40338969006e))) (q (q (w 0x1794038874e804b 0x182c012877f12d2 0xdc2d080370076 0x235438c8048804b) (w 0x1d343ab88950e02 0x1f7c40985e50e9e 0xec29c876b007e 0x19c4b480370fc2)) (q (w 0x244201dc0250476 0x2d8c264859500da 0x4a42d084451042 0x94409881f0956) (w 0x10dc3ab87190e9a 0xec2f2874f007e 0xdc3f0806712d2 0xca012c00d0fbe)))) (q (q (q (w 0xc60188041007a 0x1f82001c0030351 0xc241a2403380a6 0x23e40124037825e) (w 0xee0b08340804b 0x82c13c803710e9 0x82c2ae88fc806f 0xfe0128824807b)) (q (w 0x943ef80d91049 0x17943a788af0083 0xdc4d0404992d2 0x23c0bc40378022) (w 0x223c46a8ad10c46 0xb34457872f028a 0x1d843a7874d0596 0x209c21a802b0bca))) (q (q (w 0x14e01f80191042 0x1d3a01bc03712d1 0xdc0294067828a 0x13a406740378b3e) (w 0x17943a688d5111e 0xde01b87fe80a7 0x12d437183f50fbd 0x1ffc01b803f0fc2)) (q (w 0x19c2f04037801a 0x2bc08a8540807f 0x25a44d084390c92 0xac21181a880cf) (w 0x1c9c40f827311ca 0x85c10a85e10eaa 0x9421a88251566 0x27c333893c80db)))))) (q (q (q (q (q (w 0x85415a85e10e9e 0x1c621a8ab3042e 0x1c41eb80770a79 0x440f838f00da) (w 0x13a43aa87270e9e 0x17843a688d5111e 0x1b60128435104a 0xac001c0b70005)) (q (w 0x153c21a827311ca 0x17843a788c9115e 0x4e4368820080e3 0x19c01580b7003a) (w 0x148c29280710f16 0x225445788c900da 0x10d42f0854f0e9e 0x941ce8825103e))) (q (q (w 0x7c0ac8238803b 0x5ec12780490fbe 0x11cc26480730052 0x6a41a4834b0d9e) (w 0x1c0c3db8215042e 0x12d4464802b056a 0x9cc21a8063114e 0x1f343c588951172)) (q (w 0x7e01288250002 0x7c29185250005 0x22bc46488d51172 0x1d3c3a6802b112a) (w 0x1e2c43b827300c2 0xe0128435104a 0xc24280130099 0x1534217839d103e)))) (q (q (q (w 0xdc413801d1646 0x243405b853a8007 0x239403a836b0c3e 0x2324457854f04e6) (w 0x25641c587550e4e 0x10d41b6874d11aa 0x4e2f0874f112a 0x9ec02b82b10075)) (q (w 0x1edc420876103b6 0x2dc03e8a4300a6 0x22bc2a789a10f42 0xdb400087cd1192) (w 0x1e2c099853b112a 0x1c9c1c588710026 0x10d42f0874f0eaa 0xb3a00ec025104a))) (q (q (w 0x742a0805b00ca 0x13c00087cd0266 0x4c3c5874d11aa 0x1d54393838b10e2) (w 0x209421a85e10e9e 0x2dc1d64013804a 0x14ec00987df12d2 0xe2c1c7856f06da)) (q (w 0x230c40f8b75086a 0x1d3c46488af112a 0x1fc42f087550e4e 0xc0128879104a) (w 0x1f32001c037104e 0x945858213000e 0x209400c8069000f 0xc3f085a116c6))))) (q (q (q (q (w 0xe3ff8025006e 0x4e105828500a9 0x1601282130009 0x290a001c0030019) (w 0x17f4165856f0056 0x22bc096860102f2 0x20945ac85e50e9e 0x1ffc00ec0250006)) (q (w 0x542978022803f 0x8ac31a8204802b 0x5b2011c4bd045a 0x142014c81316b6) (w 0x4c01488270262 0x9cc2b4820b0f16 0x2d6440980231342 0x7c0018969104a))) (q (q (w 0x1912009c7ff004a 0x5c0c088750612 0xa43f14017807a 0x268400b8879007e) (w 0x20945ac88130046 0x4c00e89690022 0xe3ff80250006 0x32009c2790029)) (q (w 0x2d9c43a40038006 0x4c00b401588ee 0x5e0c788248027 0xc200ec0fd0bc5) (w 0x642da865f0072 0xd4427806e803f 0x843c58133105a 0xb3404583e307ce)))) (q (q (q (w 0x21042ff82b10596 0x1d3c3e688af003e 0x1fc4509893b00be 0x9c2288501002a) (w 0x15fc01287a1104a 0x21d200ac00300d6 0x127c19c82e30096 0x1d3415887cd0b32)) (q (w 0x82c2f2876114da 0x94412818f0026 0x5603580150afe 0x2e443b08025002d) (w 0x209c0128015104a 0x22bc1fa8040802b 0x542d880151146 0x204c2578186802f))) (q (q (w 0x543f08825002e 0x5600a85b1004a 0x274a00bc4c9156d 0x1c7200fc47716ce) (w 0x112010c02d008e 0xb3c1548857005e 0x209a011c02d008e 0x112014c81313ba)) (q (w 0x9c023802300ba 0x2dd400b8a0a8047 0x439387cd0046 0x209c2f1874f0eaa) (w 0x207200bc025104a 0x5c40d8ab70992 0x209c00a881f0006 0x10c38140178052)))))))) (q (q (q (q (q (w 0x12dc32183c50922 0x25c0bc82650ae6 0x8e00c88af0e5e 0x7600b801d104d) (w 0xc00e801f1035 0x760148015103e 0x208455080230ee1 0x5400b801d16c6)) (q (w 0x5e0128825104e 0x131c092823506a5 0x163c00d81c50392 0x1b84383870b0cf2) (w 0x2abc1eb88430c96 0x235431b89ed145e 0x1d343ac88c3111e 0xfac00087011192))) (q (q (w 0x179445789051092 0x2094413800308a2 0x5c3ef80290a02 0x6e45180250ade) (w 0x18341de802700b1 0x1ccc44785731542 0x6402087670ebe 0x5c00d8b631042)) (q (w 0x544128003104e 0x940044017804a 0xcc05a881a8013 0x10f432c87650012) (w 0x2d8c00387e1103e 0x5c2d08019002a 0x2122004c025104a 0x6400487df0136)))) (q (q (q (w 0x1f842d0800716c6 0x9400a8825002e 0x2601287f6800f 0x2d9200ac0251055) (w 0x940074017804a 0x660138020801f 0x212003c0070019 0x10ec3e2401b8ad2)) (q (w 0x2b843f7401d97aa 0x235400e801900f6 0x6200ec5e10e9a 0x400e87cf019a) (w 0x62f0874d0e9e 0x5c00a843b0011 0x240008b748013 0x21e42f087550e4e))) (q (q (w 0x6c3c54001904e 0x25a400880030002 0x3400389a104e6 0xc23d823c8003) (w 0x442a08133012a 0x26844b4878b000e 0x34000800704e6 0x23d409882e48003)) (q (w 0x9cc4d0878b0416 0x3400080070022 0x2c002809a8007 0x2d8c0018969001e) (w 0x42d087e1000e 0xc59380008007 0xe4b4800c8003 0x2682000c0070002))))) (q (w 0x1c00080110026 0x38003001a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h58 h59 h61 h64 h90 h107 h110 h114 h119 h120 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u55 := (R u119 Z2806 119)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u26 := (R (R (R Z4056 u50 50) u90 90) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have good : Claims4 f s2268668 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4117,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u120 Z1196 120),(R u7 Z1967 7),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z495 u3 3),Z1410,Z2265,Z3488⟩,⟨(R u7 Z706 7),Z1562,Z2435,Z3733⟩,⟨Z933,Z1746,(R u119 Z2739 119),Z4019⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4148 u50 50) u114 114),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1257 121),(R (R Z2034 u8 8) u56 56),Z3319⟩,⟨Z567,Z1466,(R (R Z2323 u110 110) u125 125),Z3566⟩,⟨Z758,Z1582,(R u57 Z2499 57),Z3784⟩,⟨Z1002,Z1803,(R u120 (R u119 Z2834 119) 120),(R (R Z4041 u50 50) u114 114)⟩⟩,⟨⟨(R u1 Z383 1),(R Z1344 u59 59),(R u57 (R u43 Z2080 43) 57),Z3373⟩,⟨Z619,(R u26 Z1492 26),Z2345,Z3613⟩,⟨(R u1 Z802 1),(R Z1636 u128 128),(R (R Z2619 u55 55) u59 59),Z3835⟩,⟨(R u6 Z1067 6),Z1860,(R u120 (R u119 Z2886 119) 120),Z4076⟩⟩,⟨⟨Z434,Z1382,(R Z2167 u122 122),Z3417⟩,⟨(R u70 Z664 70),(R Z1533 u90 90),(R u43 Z2395 43),Z3663⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u65 Z1676 65),Z2682,Z3874⟩,⟨(R u7 Z1122 7),(R u6 Z1918 6),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4132,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1204 120),(R u71 Z1988 71),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R (R Z522 u67 67) u107 107),Z1420,Z2269,Z3510⟩,⟨(R u71 Z721 71),Z1566,(R (R Z2460 u44 44) u64 64),Z3742⟩,⟨(R Z945 u67 67),Z1752,Z2753,Z4024⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4153,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1263 u90 90),(R u120 Z2045 120),Z3325⟩,⟨Z579,(R Z1477 u125 125),(R Z2328 u125 125),Z3572⟩,⟨Z769,Z1586,(R u57 Z2506 57),Z3791⟩,⟨Z1017,(R Z1825 u44 44),(R u120 (R u119 Z2838 119) 120),Z4047⟩⟩,⟨⟨(R u65 Z399 65),(R Z1370 u123 123),(R u121 Z2098 121),Z3380⟩,⟨(R Z628 u69 69),Z1497,Z2382,Z3619⟩,⟨Z814,Z1640,(R u119 Z2639 119),Z3841⟩,⟨(R u6 Z1076 6),(R Z1875 u5 5),(R u120 (R u119 Z2895 119) 120),Z4081⟩⟩,⟨⟨Z451,(R u26 Z1386 26),(R u43 Z2185 43),Z3430⟩,⟨(R u70 Z676 70),Z1538,(R u43 Z2401 43),Z3696⟩,⟨Z900,Z1693,(R u120 Z2692 120),Z3878⟩,⟨(R u71 Z1144 71),(R u6 Z1924 6),(R (R (R Z3078 u44 44) u58 58) u64 64),Z4101⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4139,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u57 (R u26 Z1220 26) 57),(R u71 Z1999 71),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z527,Z1434,Z2281,Z3519⟩,⟨(R u71 Z729 71),Z1571,Z2479,Z3756⟩,⟨Z952,(R Z1769 u3 3),(R u120 Z2781 120),Z4030⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4165,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R u26 Z1291 26) u58 58),(R Z2059 u72 72),Z3333⟩,⟨Z599,Z1481,Z2333,Z3578⟩,⟨Z777,(R Z1610 u64 64),(R u121 Z2529 121),Z3805⟩,⟨Z1037,Z1840,(R u119 Z2843 119),Z4066⟩⟩,⟨⟨(R u65 Z411 65),(R Z1374 u123 123),Z2117,Z3386⟩,⟨(R u6 Z642 6),Z1510,Z2386,Z3641⟩,⟨(R u65 Z832 65),(R u1 Z1650 1),Z2656,Z3860⟩,⟨(R u70 Z1095 70),Z1892,(R u57 Z2927 57),Z4085⟩⟩,⟨⟨(R (R Z472 u66 66) u90 90),(R u26 Z1390 26),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3441⟩,⟨(R u7 Z691 7),Z1544,Z2416,Z3713⟩,⟨Z907,(R (R Z1718 u2 2) u50 50),Z2707,Z3882⟩,⟨(R u119 (R u71 Z1155 71) 119),(R u70 Z1941 70),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R Z4106 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4144,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u57 Z1229 57),(R u119 (R u71 Z2004 71) 119),(R u119 Z3257 119)⟩,⟨(R Z551 u44 44),Z1459,(R Z2301 u61 61),Z3545⟩,⟨Z739,Z1576,(R (R Z2485 u110 110) u128 128),Z3762⟩,⟨Z977,(R (R Z1797 u67 67) u107 107),Z2788,Z4036⟩⟩,⟨⟨(R u1 Z376 1),(R (R u26 Z1295 26) u58 58),(R u57 Z2072 57),Z3341⟩,⟨Z609,(R u26 Z1487 26),Z2339,Z3593⟩,⟨(R Z789 u72 72),Z1625,Z2594,Z3817⟩,⟨Z1045,Z1850,(R u119 Z2847 119),Z4071⟩⟩,⟨⟨(R u26 Z424 26),(R u26 Z1378 26),(R (R Z2141 u44 44) u58 58),Z3410⟩,⟨(R u6 Z650 6),Z1522,Z2390,Z3653⟩,⟨Z845,(R u1 Z1659 1),(R u120 Z2678 120),Z3864⟩,⟨Z1105,(R u6 Z1909 6),(R u121 Z2943 121),Z4091⟩⟩,⟨⟨(R u43 Z481 43),Z1406,Z2261,Z3469⟩,⟨(R u7 Z700 7),Z1552,(R Z2429 u107 107),Z3719⟩,⟨(R Z924 u3 3),(R (R Z1742 u66 66) u114 114),(R (R Z2726 u55 55) u61 61),Z3886⟩,⟨Z1174,(R Z1952 u110 110),Z3158,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4118,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u120 Z1198 120),(R u7 Z1971 7),(R (R Z3183 u58 58) u61 61)⟩,⟨Z503,Z1411,Z2266,Z3491⟩,⟨(R u71 Z714 71),Z1563,Z2439,Z3735⟩,⟨Z935,(R u43 Z1748 43),(R u119 Z2742 119),Z4020⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4150 u50 50) u114 114),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1258 121),(R (R Z2035 u8 8) u56 56),Z3320⟩,⟨Z569,Z1468,(R (R Z2325 u110 110) u125 125),Z3568⟩,⟨(R Z760 u8 8),Z1583,(R u57 Z2502 57),Z3786⟩,⟨Z1003,(R Z1821 u44 44),(R u120 (R u119 Z2835 119) 120),Z4042⟩⟩,⟨⟨(R u1 Z386 1),(R Z1345 u59 59),(R u57 Z2081 57),Z3375⟩,⟨Z622,(R u26 Z1493 26),Z2346,Z3614⟩,⟨(R u1 Z804 1),(R Z1637 u128 128),(R (R Z2620 u55 55) u59 59),Z3837⟩,⟨(R u6 Z1069 6),Z1866,(R u120 (R u119 Z2888 119) 120),Z4077⟩⟩,⟨⟨(R u26 Z437 26),Z1383,(R (R Z2168 u110 110) u122 122),Z3422⟩,⟨(R u70 Z667 70),Z1534,Z2396,Z3665⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u65 Z1679 65),Z2683,Z3875⟩,⟨(R u7 Z1124 7),(R u6 Z1920 6),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4133 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u120 Z1207 120),(R u71 Z1991 71),Z3211⟩,⟨(R (R Z524 u67 67) u107 107),Z1421,(R Z2271 u107 107),Z3512⟩,⟨(R u71 Z723 71),Z1567,(R (R Z2461 u44 44) u64 64),Z3743⟩,⟨(R Z947 u67 67),(R u43 Z1754 43),Z2761,(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4156,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u26 Z1270 26),(R u120 Z2049 120),Z3327⟩,⟨Z580,(R Z1478 u125 125),Z2330,Z3574⟩,⟨Z771,Z1587,(R Z2511 u50 50),Z3792⟩,⟨Z1022,Z1834,(R u120 (R u119 Z2839 119) 120),Z4063⟩⟩,⟨⟨(R u65 Z405 65),(R Z1371 u123 123),(R u121 Z2100 121),Z3382⟩,⟨(R u6 Z635 6),(R u26 Z1499 26),(R u43 Z2383 43),Z3620⟩,⟨(R u65 Z821 65),(R u1 Z1644 1),(R Z2644 u123 123),Z3854⟩,⟨(R u6 Z1077 6),Z1883,(R u120 Z2897 120),Z4082⟩⟩,⟨⟨Z454,(R u26 Z1387 26),(R u43 Z2188 43),Z3434⟩,⟨(R Z682 u110 110),Z1540,Z2410,Z3707⟩,⟨Z902,Z1695,Z2693,Z3879⟩,⟨(R u119 (R u71 Z1146 71) 119),(R u6 Z1925 6),Z3098,Z4102⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R Z4140 u50 50) u114 114),Z187,Z187⟩,(R u57 (R u26 Z1223 26) 57),(R u119 (R u71 Z2000 71) 119),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,⟨Z528,(R Z1450 u61 61),Z2283,Z3521⟩,⟨(R u71 Z730 71),Z1572,(R (R Z2482 u110 110) u128 128),Z3758⟩,⟨Z964,Z1775,(R u120 Z2782 120),Z4031⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4167,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R u26 Z1292 26) u58 58),Z2064,Z3335⟩,⟨(R Z601 u5 5),(R u26 Z1482 26),Z2334,Z3579⟩,⟨Z784,(R Z1613 u64 64),(R u121 Z2531 121),Z3806⟩,⟨Z1039,Z1846,(R u119 Z2844 119),Z4068⟩⟩,⟨⟨(R u65 Z412 65),Z1375,Z2124,Z3388⟩,⟨(R u6 Z644 6),Z1511,(R u43 Z2387 43),Z3642⟩,⟨(R u65 Z834 65),(R u1 Z1653 1),Z2657,Z3861⟩,⟨(R u70 Z1100 70),Z1895,(R u57 Z2928 57),Z4088⟩⟩,⟨⟨Z474,(R u26 Z1391 26),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3443⟩,⟨(R u7 Z694 7),Z1547,Z2418,Z3715⟩,⟨Z913,Z1721,(R (R Z2721 u55 55) u61 61),Z3883⟩,⟨(R u119 (R u71 Z1156 71) 119),(R u70 Z1944 70),(R (R Z3102 u122 122) u123 123),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4145,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1231 57),Z2011,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R Z552 u44 44),Z1460,(R Z2302 u61 61),Z3550⟩,⟨Z749,Z1578,(R Z2486 u128 128),Z3763⟩,⟨Z988,(R (R Z1798 u67 67) u107 107),(R u120 Z2793 120),Z4037⟩⟩,⟨⟨(R u1 Z377 1),Z1322,(R u57 Z2074 57),Z3351⟩,⟨Z610,(R u26 Z1488 26),Z2340,Z3596⟩,⟨(R Z790 u72 72),Z1630,(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨Z1048,Z1851,(R u119 Z2849 119),Z4072⟩⟩,⟨⟨Z425,(R u26 Z1379 26),Z2158,Z3412⟩,⟨(R u6 Z651 6),Z1523,Z2392,Z3656⟩,⟨(R u26 Z847 26),(R u65 Z1670 65),(R u120 Z2679 120),Z3866⟩,⟨Z1110,(R u6 Z1912 6),(R u121 Z2944 121),Z4093⟩⟩,⟨⟨(R u43 Z484 43),Z1407,Z2262,Z3470⟩,⟨(R u7 Z701 7),Z1553,(R Z2430 u107 107),Z3721⟩,⟨Z926,(R (R Z1743 u66 66) u114 114),(R u119 Z2729 119),Z4015⟩,⟨(R (R Z1186 u8 8) u56 56),Z1958,Z3178,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4121,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1200,(R u7 Z1973 7),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨Z506,Z1418,Z2267,Z3505⟩,⟨(R u71 Z717 71),Z1564,(R (R Z2456 u44 44) u64 64),Z3737⟩,⟨Z939,Z1749,Z2745,Z4021⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4151 u50 50) u114 114),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 Z1260 121),Z2038,Z3321⟩,⟨Z577,Z1471,(R (R Z2326 u110 110) u125 125),Z3569⟩,⟨(R Z761 u8 8),Z1584,(R u57 Z2503 57),Z3787⟩,⟨Z1004,(R Z1823 u44 44),(R u120 (R u119 Z2836 119) 120),Z4043⟩⟩,⟨⟨Z391,(R Z1346 u59 59),(R u57 Z2083 57),Z3376⟩,⟨Z625,(R u26 Z1494 26),Z2348,Z3615⟩,⟨(R u1 Z806 1),(R Z1638 u128 128),(R u119 Z2621 119),Z3839⟩,⟨(R u6 Z1073 6),Z1869,(R u120 (R u119 Z2889 119) 120),Z4078⟩⟩,⟨⟨(R u26 Z440 26),Z1384,(R (R Z2169 u110 110) u122 122),Z3424⟩,⟨(R u70 Z670 70),Z1535,Z2398,Z3689⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u65 Z1684 65),(R u120 Z2690 120),Z3876⟩,⟨(R u7 Z1127 7),(R u6 Z1921 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4134,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1210 u72 72),(R u71 Z1993 71),(R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64)⟩,⟨(R (R Z525 u67 67) u107 107),(R Z1422 u90 90),(R Z2273 u107 107),Z3515⟩,⟨(R u71 Z726 71),Z1569,Z2466,Z3746⟩,⟨(R Z950 u67 67),(R u43 Z1760 43),Z2762,Z4026⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4157,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u26 Z1272 26),(R u120 Z2051 120),Z3328⟩,⟨Z590,(R Z1479 u125 125),Z2331,Z3575⟩,⟨Z772,Z1608,(R u121 Z2525 121),Z3799⟩,⟨(R Z1025 u5 5),Z1837,(R u120 (R u119 Z2840 119) 120),Z4064⟩⟩,⟨⟨(R u65 Z408 65),(R Z1372 u123 123),(R u121 Z2107 121),Z3384⟩,⟨(R u6 Z638 6),(R u26 Z1500 26),Z2384,Z3632⟩,⟨(R u65 Z824 65),(R u1 Z1647 1),Z2647,Z3858⟩,⟨(R u70 Z1086 70),Z1886,(R (R u120 Z2911 120) u128 128),(R (R Z4083 u50 50) u114 114)⟩⟩,⟨⟨Z460,(R u26 Z1388 26),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3437⟩,⟨Z686,Z1541,Z2411,Z3708⟩,⟨Z903,Z1704,(R Z2697 u114 114),Z3880⟩,⟨(R u119 (R u71 Z1152 71) 119),(R u70 Z1935 70),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4141,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u57 (R u26 Z1225 26) 57),(R u71 Z2002 71),(R (R (R Z3236 u55 55) u59 59) u64 64)⟩,⟨Z532,(R Z1451 u61 61),(R Z2297 u61 61),Z3522⟩,⟨(R u71 Z732 71),Z1573,(R Z2483 u110 110),Z3759⟩,⟨Z973,Z1778,(R u120 Z2783 120),Z4033⟩⟩,⟨⟨(R u1 Z370 1),(R (R u26 Z1293 26) u58 58),(R u57 (R u43 Z2067 43) 57),Z3337⟩,⟨(R Z602 u5 5),Z1485,Z2335,Z3589⟩,⟨(R Z786 u72 72),Z1614,(R u121 Z2532 121),Z3811⟩,⟨Z1041,Z1848,(R u119 Z2845 119),Z4069⟩⟩,⟨⟨Z417,(R u26 Z1376 26),(R (R Z2138 u44 44) u58 58),Z3390⟩,⟨(R u6 Z647 6),Z1516,(R u43 Z2388 43),Z3651⟩,⟨(R u65 Z837 65),(R u1 Z1655 1),Z2667,Z3862⟩,⟨(R u70 Z1102 70),(R Z1900 u69 69),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4089⟩⟩,⟨⟨(R u43 Z478 43),Z1394,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3445⟩,⟨(R u7 Z695 7),Z1549,Z2422,Z3716⟩,⟨Z916,Z1724,(R (R Z2722 u55 55) u61 61),Z3884⟩,⟨Z1163,(R u70 Z1947 70),(R (R Z3103 u123 123) u128 128),Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4146,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1232 57),Z2016,Z3317⟩,⟨(R Z553 u44 44),Z1462,Z2317,Z3563⟩,⟨Z751,Z1579,(R (R Z2487 u110 110) u128 128),Z3771⟩,⟨Z1000,Z1799,(R u120 Z2794 120),Z4039⟩⟩,⟨⟨(R u1 Z379 1),Z1336,(R u57 (R u43 Z2076 43) 57),Z3353⟩,⟨Z616,Z1490,Z2341,Z3610⟩,⟨(R u1 Z795 1),Z1634,(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨(R Z1053 u69 69),Z1852,(R u119 Z2850 119),Z4074⟩⟩,⟨⟨(R u26 Z431 26),Z1380,(R (R Z2164 u110 110) u122 122),Z3413⟩,⟨(R u6 Z653 6),(R Z1528 u90 90),(R u43 Z2393 43),Z3658⟩,⟨(R u26 Z856 26),(R u65 Z1673 65),(R u120 Z2680 120),Z3868⟩,⟨(R u7 Z1113 7),(R u6 Z1914 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4094⟩⟩,⟨⟨(R u43 Z490 43),Z1408,Z2263,Z3472⟩,⟨(R u7 Z703 7),Z1555,(R Z2431 u107 107),Z3722⟩,⟨Z928,(R (R Z1744 u66 66) u114 114),(R u119 Z2730 119),Z4017⟩,⟨(R (R Z1187 u8 8) u56 56),(R u7 Z1962 7),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u120 Z1202 120),(R u7 Z1976 7),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨Z512,Z1419,Z2268,Z3509⟩,⟨(R u71 Z720 71),Z1565,(R (R Z2458 u44 44) u64 64),Z3739⟩,⟨Z942,(R u43 Z1751 43),(R Z2751 u125 125),Z4023⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4152 u50 50) u114 114),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 Z1261 121),(R u120 Z2043 120),Z3323⟩,⟨Z578,(R Z1476 u125 125),(R (R Z2327 u110 110) u125 125),Z3570⟩,⟨Z768,Z1585,(R u57 Z2505 57),Z3789⟩,⟨Z1013,(R Z1824 u44 44),(R u120 (R u119 Z2837 119) 120),Z4045⟩⟩,⟨⟨(R u65 Z396 65),Z1356,(R u121 Z2096 121),Z3378⟩,⟨(R Z627 u69 69),Z1496,Z2351,Z3616⟩,⟨(R u1 Z811 1),(R Z1639 u128 128),(R u119 Z2633 119),Z3840⟩,⟨(R u6 Z1074 6),(R Z1874 u5 5),(R u120 (R u119 Z2891 119) 120),Z4079⟩⟩,⟨⟨(R Z443 u2 2),Z1385,(R u43 Z2181 43),Z3427⟩,⟨(R u70 Z673 70),Z1537,(R u43 Z2399 43),Z3690⟩,⟨Z898,Z1687,(R u120 Z2691 120),Z3877⟩,⟨(R u71 Z1142 71),(R u6 Z1923 6),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4100⟩⟩⟩,⟨⟨⟨⟨Z161,Z4137,Z161,Z161⟩,Z1216,(R u119 (R u71 Z1994 71) 119),(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64)⟩,⟨(R (R Z526 u67 67) u107 107),Z1428,Z2276,Z3517⟩,⟨(R u71 Z727 71),Z1570,Z2468,Z3749⟩,⟨Z951,(R u43 Z1763 43),(R (R Z2776 u50 50) u56 56),Z4027⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4161,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u26 Z1275 26),(R u120 Z2054 120),Z3331⟩,⟨Z596,(R Z1480 u125 125),Z2332,Z3577⟩,⟨Z775,(R Z1609 u64 64),(R u121 Z2528 121),Z3803⟩,⟨(R Z1027 u5 5),Z1839,(R u120 (R u119 Z2841 119) 120),Z4065⟩⟩,⟨⟨(R u65 Z409 65),(R Z1373 u123 123),(R u121 Z2109 121),Z3385⟩,⟨(R u6 Z641 6),Z1509,Z2385,Z3635⟩,⟨(R u65 Z830 65),(R u1 Z1649 1),Z2655,Z3859⟩,⟨(R u70 Z1091 70),Z1890,(R u57 Z2926 57),Z4084⟩⟩,⟨⟨(R (R Z468 u66 66) u90 90),(R u26 Z1389 26),(R (R u43 Z2192 43) u44 44),Z3439⟩,⟨(R u7 Z688 7),Z1543,Z2412,Z3710⟩,⟨Z905,(R (R Z1716 u2 2) u50 50),Z2700,Z3881⟩,⟨(R u71 Z1153 71),(R u70 Z1938 70),(R (R (R Z3100 u122 122) u123 123) u128 128),Z4105⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4142,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u57 (R u26 Z1226 26) 57),(R u119 (R u71 Z2003 71) 119),(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨(R Z550 u44 44),(R Z1453 u61 61),(R Z2299 u61 61),Z3524⟩,⟨Z735,Z1575,(R (R Z2484 u110 110) u128 128),Z3760⟩,⟨Z976,(R (R Z1794 u67 67) u107 107),Z2787,Z4035⟩⟩,⟨⟨(R u1 Z373 1),(R (R u26 Z1294 26) u58 58),(R u57 Z2070 57),Z3339⟩,⟨(R Z604 u5 5),(R u26 Z1486 26),Z2337,Z3591⟩,⟨(R Z787 u72 72),Z1619,(R Z2537 u114 114),Z3816⟩,⟨Z1043,Z1849,(R u119 Z2846 119),(R (R Z4070 u50 50) u114 114)⟩⟩,⟨⟨Z421,(R u26 Z1377 26),(R (R Z2140 u44 44) u58 58),Z3408⟩,⟨(R u6 Z648 6),Z1517,(R u43 Z2389 43),Z3652⟩,⟨Z840,(R u1 Z1656 1),(R (R Z2668 u50 50) u56 56),Z3863⟩,⟨(R u70 Z1103 70),(R Z1901 u69 69),(R u121 Z2942 121),Z4090⟩⟩,⟨⟨Z480,Z1395,Z2260,Z3446⟩,⟨(R u7 Z697 7),Z1550,Z2424,Z3718⟩,⟨(R Z919 u3 3),Z1730,(R (R Z2724 u55 55) u61 61),Z3885⟩,⟨Z1168,(R u70 Z1950 70),(R (R Z3104 u122 122) u128 128),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4147 u50 50) u114 114),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1255 121),Z2022,Z3318⟩,⟨Z556,Z1465,Z2320,Z3564⟩,⟨Z755,Z1581,Z2488,Z3774⟩,⟨Z1001,Z1800,(R u120 (R u119 Z2833 119) 120),Z4040⟩⟩,⟨⟨(R u1 Z382 1),Z1339,(R u57 (R u43 Z2078 43) 57),Z3372⟩,⟨Z618,Z1491,Z2343,Z3611⟩,⟨(R u1 Z798 1),(R Z1635 u128 128),(R Z2618 u59 59),Z3833⟩,⟨(R u6 Z1063 6),Z1858,(R u119 Z2858 119),Z4075⟩⟩,⟨⟨(R u26 Z433 26),Z1381,(R (R Z2166 u110 110) u122 122),Z3415⟩,⟨(R u70 Z661 70),(R Z1532 u90 90),(R u43 Z2394 43),Z3661⟩,⟨(R (R Z868 u2 2) u50 50),(R u65 Z1675 65),Z2681,Z3873⟩,⟨(R u7 Z1118 7),(R u6 Z1915 6),Z3052,(R (R Z4095 u50 50) u114 114)⟩⟩,⟨⟨(R u43 Z493 43),Z1409,Z2264,Z3483⟩,⟨(R u7 Z704 7),Z1561,(R Z2433 u107 107),Z3724⟩,⟨Z929,(R (R Z1745 u66 66) u114 114),Z2736,Z4018⟩,⟨Z1194,(R u7 Z1965 7),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z4116 u50 50) u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
