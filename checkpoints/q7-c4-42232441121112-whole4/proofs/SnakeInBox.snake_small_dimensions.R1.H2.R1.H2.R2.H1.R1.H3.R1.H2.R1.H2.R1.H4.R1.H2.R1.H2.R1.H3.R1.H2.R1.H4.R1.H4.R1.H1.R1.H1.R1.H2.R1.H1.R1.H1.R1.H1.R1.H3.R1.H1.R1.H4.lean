import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2438119 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (lf 7315234859) (lf 129207314768067) (lf 8389533805)) (node (node (lf 810733705035423890) (lf 1490998) (lf 810733705035423890) (lf 810733705035423890)) (lf 1387141674337476644) (lf 1008921229322191048) (lf 16175145137)) (node (node (lf 10805813397) (lf 139653681234026) (lf 10805813397) (lf 10805813397)) (lf 68723570860077) (lf 51133398294557) (lf 3195149)) (node (lf 1368103) (lf 5704818755) (lf 7181459523) (lf 3342661))) (node (node (node (lf 368669) (lf 3441023) (lf 368669) (lf 368669)) (lf 15906349229) (lf 14832738507) (lf 1135039063399170220)) (node (node (lf 10330428900450345582600) (lf 136351925076026) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 855785096552431766) (lf 1531270608053633044) (lf 208915598770268)) (node (lf 10805829787) (lf 16980091037) (lf 139103053766869) (lf 3424537)) (node (lf 127005875314855) (lf 56630151028807) (lf 128108608413863) (lf 3391829))) (node (node (node (lf 1812111379) (lf 138548666662936) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 7449731147) (lf 132507192090855)) (node (node (lf 7969822190145161560200) (lf 126458065109076) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107875993) (lf 136903762026697) (lf 140203706269886)) (node (lf 10805829785) (lf 12819292319) (lf 69825498701903) (lf 3522857)) (node (lf 92919941079177) (lf 1477224663142137864) (lf 136904835670185) (lf 3391845))) (node (node (node (lf 46732801122323) (lf 100067638165556) (lf 46732801122323) (lf 46732801122323)) (lf 132503030833321) (lf 53331750412361) (lf 9372026984762365821102)) (node (node (lf 981886983952621714) (lf 136354072559706) (lf 981886983952621714) (lf 981886983952621714)) (lf 1414164371881811994) (lf 12765570287405265141786) (lf 3187075)) (node (lf 1351717) (lf 1450145) (lf 53332690051105) (lf 3473719)) (node (lf 58827831877675) (lf 8560226109437932765320) (lf 130307900137643) (lf 3309933)))) (node (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 1679437) (lf 68727060930605)) (node (node (lf 1252017190694215698) (lf 131953610063926) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11363464596172608667668) (lf 6107603027) (lf 2039929)) (node (node (lf 14832607389) (lf 138555109113976) (lf 14832607389) (lf 14832607389)) (lf 11658617006051033448476) (lf 68725987057749) (lf 3326221)) (node (lf 56628540153895) (lf 5704884293) (lf 7315431461) (lf 3342663))) (node (node (node (lf 1417373) (lf 92369177608216) (lf 1417373) (lf 1417373)) (lf 4228259887) (lf 15906513101) (lf 69826572574823)) (node (node (lf 119307817394327) (lf 1638472) (lf 119307817394327) (lf 119307817394327)) (lf 66524279136309) (lf 121510599237781) (lf 16980484317)) (node (lf 10671579287) (lf 69823216705591) (lf 123709890928845) (lf 3178785)) (node (lf 1035927981531652258) (lf 127007486189767) (lf 127558852591782) (lf 3359067))) (node (node (node (lf 5570256915) (lf 102265856147496) (lf 5570256915) (lf 5570256915)) (lf 16040452263) (lf 14027448523) (lf 132507192058031)) (node (node (lf 10404224882845128286226) (lf 138552693194836) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711622837) (lf 123709622395033) (lf 2089209)) (node (lf 1008894837821505688) (lf 140200551866551) (lf 12913153249393756454942) (lf 3178801)) (node (lf 128104447402121) (lf 119311039013063) (lf 1117020816129196200) (lf 3539301))) (node (node (node (lf 46732801187861) (lf 1474612) (lf 46732801187861) (lf 46732801187861)) (lf 1532085) (lf 62128917192781) (lf 62129856946257)) (node (node (lf 4093878299) (lf 131956428636256) (lf 4093878299) (lf 4093878299)) (lf 105016045559963) (lf 122610245001371) (lf 3326211)) (node (lf 29140078370853) (lf 5033730115) (lf 1585320401457250336) (lf 3391803)) (node (lf 129204361732267) (lf 1663051) (lf 1071986469458493610) (lf 3309935)))) (node (node (node (node (lf 40134926082057) (lf 3391869) (lf 40134926082057) (lf 40134926082057)) (lf 11611234469) (lf 5436448837) (lf 132507057873101)) (node (node (lf 100615985504407) (lf 109963645616186) (lf 100615985504407) (lf 100615985504407)) (lf 103915996881045) (lf 6107586579) (lf 25233924152)) (node (lf 4228128799) (lf 12685107357) (lf 68725718556749) (lf 3260687)) (node (lf 10846928735012546469922) (lf 117111747289283) (lf 195720318058532) (lf 3162443))) (node (node (node (lf 385055) (lf 109961363914776) (lf 385055) (lf 385055)) (lf 7449468971) (lf 8707854109071898132676) (lf 69826572574767)) (node (node (lf 119307817394325) (lf 128656283091016) (lf 119307817394325) (lf 119307817394325)) (lf 31339638497305) (lf 990910679573102740) (lf 69826438225983)) (node (lf 14966579351) (lf 69823216672799) (lf 139103053717709) (lf 3195173)) (node (lf 26940786647049) (lf 126457663258823) (lf 132506789404873) (lf 3277149))) (node (node (node (lf 10403111059) (lf 119858042454056) (lf 10403111059) (lf 10403111059)) (lf 62125695672361) (lf 13893198023) (lf 131407411994799)) (node (node (lf 120407060603027) (lf 1884262) (lf 120407060603027) (lf 120407060603027)) (lf 12416524441) (lf 1117015867454554264) (lf 2072825)) (node (lf 2886000675) (lf 1564861) (lf 140202699612367) (lf 3375413)) (node (lf 6789194545579406164104) (lf 128107132035269) (lf 61030076801067) (lf 3457383))) (node (node (node (lf 117108257235091) (lf 128654940913716) (lf 117108257235091) (lf 117108257235091)) (lf 1499299) (lf 12396716473473078771788) (lf 1657386792661942320)) (node (node (lf 6241394717) (lf 128658296356966) (lf 6241394717) (lf 6241394717)) (lf 12819325083) (lf 120960977551514) (lf 3482023)) (node (lf 10773132750418941878306) (lf 13356277955) (lf 15101305049) (lf 3277117)) (node (lf 129205167055019) (lf 113813212455107) (lf 7584194667) (lf 3457393)))) (node (node (node (node (lf 110512261243017) (lf 3506557) (lf 110512261243017) (lf 110512261243017)) (lf 12685025453) (lf 7315497029) (lf 1135039063399416012)) (node (node (lf 1253401) (lf 123157785346106) (lf 1253401) (lf 1253401)) (lf 1396149973103861782) (lf 46734814781461) (lf 16711884985)) (node (lf 6375596059) (lf 12685058221) (lf 123709890977997) (lf 3227925)) (node (lf 100616656707747) (lf 116561924366530) (lf 1612345298024710182) (lf 3178833))) (node (node (node (lf 1695903) (lf 126454038577176) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 6376005711) (lf 69826438291535)) (node (node (lf 7969714099905612644488) (lf 139651399532616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11511025036863824265240) (lf 990910679573102740) (lf 1720444884026638398)) (node (lf 53328528793625) (lf 12819325103) (lf 9298167940976811278492) (lf 3309863)) (node (lf 10920688686960707141640) (lf 44535120437257) (lf 128108608430249) (lf 3440993))) (node (node (node (lf 29138736029715) (lf 131952670539816) (lf 29138736029715) (lf 29138736029715)) (lf 97318524526761) (lf 16040714439) (lf 140203773452463)) (node (node (lf 120409073868947) (lf 2064508) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 51133398278171) (lf 2040033)) (node (lf 1351843) (lf 12685025441) (lf 1144037465621479582) (lf 3506485)) (node (lf 8560118009301034123400) (lf 128107668971721) (lf 13355929156955920744490) (lf 3457387))) (node (node (node (lf 99516339658901) (lf 139650057355316) (lf 99516339658901) (lf 99516339658901)) (lf 837769598329962642) (lf 132505178595529) (lf 132507192074417)) (node (node (lf 10805813403) (lf 139653412798566) (lf 10805813403) (lf 10805813403)) (lf 1548349) (lf 53332555817037) (lf 3178761)) (node (lf 99517413531813) (lf 1613893) (lf 811075) (lf 3547567)) (node (lf 1053944579064422562) (lf 129207314784459) (lf 7315742797) (lf 3424627))))) (node (node (node (node (node (lf 548899) (lf 3424633) (lf 548899) (lf 548899)) (lf 3288703013) (lf 981897982156300482) (lf 7584194637)) (node (node (lf 954848893111279762) (lf 123157516910646) (lf 954848893111279762) (lf 954848893111279762)) (lf 1387141674337476628) (lf 1080987069898670284) (lf 8892402629997261095088)) (node (node (lf 14832378013) (lf 136355548954736) (lf 14832378013) (lf 14832378013)) (lf 68723570860061) (lf 68725718605901) (lf 3244301)) (node (lf 30239321546787) (lf 46734412161093) (lf 7315677253) (lf 3162439))) (node (node (node (lf 630813) (lf 3473791) (lf 630813) (lf 630813)) (lf 8707709976289488486564) (lf 15906480331) (lf 1957999)) (node (node (lf 88520954929301) (lf 138550948364346) (lf 88520954929301) (lf 88520954929301)) (lf 1515577) (lf 12544200348022960848916) (lf 208915598770236)) (node (lf 10805829783) (lf 139100905971885) (lf 121510733455517) (lf 3490073)) (node (lf 127005338427555) (lf 1468216364308684866) (lf 131407143297191) (lf 3424597))) (node (node (node (lf 5570207763) (lf 139648178307096) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 6375989319) (lf 132507192090831)) (node (node (lf 1269787) (lf 128657088397396) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 119311307448473) (lf 17114833145)) (node (lf 15100813471) (lf 17114325175) (lf 69825498701855) (lf 3162411)) (node (lf 128104447402149) (lf 119310502125765) (lf 1117024664621465800) (lf 3424613))) (node (node (node (lf 29139004497941) (lf 102266661453876) (lf 29139004497941) (lf 29139004497941)) (lf 16174686381) (lf 62128917192783) (lf 9372026984762097385646)) (node (node (lf 1286173) (lf 138553095848026) (lf 1286173) (lf 1286173)) (lf 1414163272302936090) (lf 122610379350219) (lf 3195139)) (node (lf 29139809902627) (lf 855787295642878112) (lf 1585320401457348688) (lf 3178809)) (node (lf 10994520702001000833058) (lf 8560262138234951729288) (lf 131407411765419) (lf 3342701)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 7315234853) (lf 5436448843) (lf 8389501005)) (node (node (lf 1252030385236402194) (lf 136351656640566) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 12416622741) (lf 5704933443) (lf 3080313)) (node (node (lf 8117414157133615939732) (lf 139654620758136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11658900734477227884572) (lf 53332555767837) (lf 3162383)) (node (lf 56628003266595) (lf 11953868503918762827842) (lf 195720318304324) (lf 3408201))) (node (node (node (lf 1679517) (lf 98966247473176) (lf 1679517) (lf 1679517)) (lf 7449485359) (lf 14832738501) (lf 62129856897103)) (node (node (lf 119307280507017) (lf 119860189937736) (lf 119307280507017) (lf 119307280507017)) (lf 31339772715033) (lf 119311307415701) (lf 16980353213)) (node (lf 12819095707) (lf 69823216705583) (lf 123709890928797) (lf 3211553)) (node (lf 1384489) (lf 127007486173379) (lf 1071984270166769830) (lf 3391835))) (node (node (node (lf 10134659219) (lf 109962437656616) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 14027448519) (lf 140203907735759)) (node (node (lf 10404368998033204142098) (lf 139652204838996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973658265) (lf 136903761928345) (lf 2089201)) (node (lf 1335331) (lf 140200551866543) (lf 123710025195727) (lf 3211569)) (node (lf 97318121808009) (lf 128107132035271) (lf 1117024664621220008) (lf 3359079))) (node (node (node (lf 10182981046451145187346) (lf 119858847760436) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1482915) (lf 62128917192777) (lf 1657386792662171728)) (node (node (lf 6241361947) (lf 136354475212896) (lf 6241361947) (lf 6241361947)) (lf 12685107371) (lf 122060556427466) (lf 3350935)) (node (lf 3020234789) (lf 5570601027) (lf 1585320401323032608) (lf 3440955)) (node (lf 129204227498147) (lf 58829040083011) (lf 129758144315562) (lf 3375473)))) (node (node (node (node (lf 145138219417609) (lf 3416479) (lf 145138219417609) (lf 145138219417609)) (lf 12684992683) (lf 6241787981) (lf 132507057873069)) (node (node (lf 86871620378770) (lf 116560715481146) (lf 86871620378770) (lf 86871620378770)) (lf 846777897163456660) (lf 1744981) (lf 25233924152)) (node (lf 6375612447) (lf 16980091067) (lf 68725718556701) (lf 3293455)) (node (lf 10847144907794660253730) (lf 117111747322053) (lf 1892455) (lf 3195211))) (node (node (node (lf 647199) (lf 116558433779736) (lf 647199) (lf 647199)) (lf 4228243495) (lf 1695823) (lf 69826438324327)) (node (node (lf 101715094446217) (lf 131954818023496) (lf 101715094446217) (lf 101715094446217)) (lf 66524279119913) (lf 120960776315028) (lf 210015244632158)) (node (lf 14966841503) (lf 11732412989545260630046) (lf 139103053717661) (lf 3227941)) (node (lf 31338833158153) (lf 126457663250626) (lf 132506789404841) (lf 3277151))) (node (node (node (lf 1237139) (lf 123156577386536) (lf 1237139) (lf 1237139)) (lf 1369121227842879528) (lf 14966972619) (lf 140203773485263)) (node (node (lf 120409073885339) (lf 1917034) (lf 120409073885339) (lf 120409073885339)) (lf 16711622825) (lf 1117015867454455960) (lf 2072817)) (node (lf 6644129827) (lf 1564857) (lf 140202699612319) (lf 3391797)) (node (lf 8560118009301034123428) (lf 128107668906181) (lf 13355938164705535475786) (lf 3359083))) (node (node (node (lf 99516339626131) (lf 131953475846196) (lf 99516339626131) (lf 99516339626131)) (lf 1499283) (lf 114912858317001) (lf 1657386792527724592)) (node (node (lf 4093878293) (lf 131956831289446) (lf 4093878293) (lf 4093878293)) (lf 105015911211163) (lf 122060489179290) (lf 3514795)) (node (lf 95119098552483) (lf 13624713411) (lf 8302034753247350751392) (lf 3277119)) (node (lf 837765199746654370) (lf 120410416455883) (lf 68727060930667) (lf 3482023)))) (node (node (node (node (lf 11275534473) (lf 3359103) (lf 11275534473) (lf 11275534473)) (lf 15906250925) (lf 7315628109) (lf 1135039063399415980)) (node (node (lf 18143619751945) (lf 126456320278586) (lf 18143619751945) (lf 18143619751945)) (lf 1396146674501730326) (lf 51132995510293) (lf 136904768684216)) (node (lf 4228112407) (lf 12685058205) (lf 139103322218715) (lf 3277077)) (node (lf 127004935774371) (lf 116561924391109) (lf 1612349146650951718) (lf 3211601))) (node (node (node (lf 1695919) (lf 128653061865496) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 7449747535) (lf 69826438291503)) (node (node (lf 7969822190145161576596) (lf 1736788) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416639157) (lf 123709622493385) (lf 17114718431)) (node (lf 53328528777241) (lf 12819325087) (lf 9298167940976408625308) (lf 3408169)) (node (lf 10920724715757726105608) (lf 1477224663142154308) (lf 136905372803273) (lf 3490145))) (node (node (node (lf 46730922074131) (lf 136350717116456) (lf 46730922074131) (lf 46730922074131)) (lf 11879702701) (lf 16040845519) (lf 9372026984762366017742)) (node (node (lf 837756402579759250) (lf 2080894) (lf 837756402579759250) (lf 837756402579759250)) (lf 34638710399019) (lf 12765570287955625001034) (lf 1974497)) (node (lf 11476983971) (lf 1548465) (lf 1144037465621381278) (lf 3522869)) (node (lf 8560118009301034107016) (lf 128107668906121) (lf 13355938164155175485482) (lf 3178861))) (node (node (node (lf 117108525703317) (lf 102266795671606) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 123709085556937) (lf 16175177961)) (node (node (lf 10537361557) (lf 131957099724906) (lf 10537361557) (lf 10537361557)) (lf 33539064504365) (lf 68725987057755) (lf 3211529)) (node (lf 94569275629730) (lf 42336097181763) (lf 811043) (lf 3178821)) (node (lf 1417261) (lf 120410416439491) (lf 7315742765) (lf 3473779))))) (node (node (node (node (node (lf 141841429446674) (lf 3449251) (lf 141841429446674) (lf 141841429446674)) (lf 4094042157) (lf 1053955576194228418) (lf 7584194605)) (node (node (lf 30238247673875) (lf 126456051843126) (lf 30238247673875) (lf 30238247673875)) (lf 1387139475112755220) (lf 1080987069898670280) (lf 811091)) (node (node (lf 12684861589) (lf 138554572243056) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 68725718605853) (lf 3260685)) (node (lf 56627600613411) (lf 5167980613) (lf 7315677221) (lf 3211591))) (node (node (node (lf 630829) (lf 3506559) (lf 630829) (lf 630829)) (lf 1433647) (lf 14027432133) (lf 62129856929895)) (node (node (lf 101715094462613) (lf 139650460008506) (lf 101715094462613) (lf 101715094462613)) (lf 31339772813353) (lf 1531274456545656852) (lf 208915598639164)) (node (lf 12819112095) (lf 139100905971869) (lf 139103053766861) (lf 3195163)) (node (lf 127005875364007) (lf 113812943986883) (lf 130857454854342) (lf 3490133))) (node (node (node (lf 1812127763) (lf 98967321215016) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 7449731143) (lf 132507192090799)) (node (node (lf 50031738724379) (lf 131955623329876) (lf 50031738724379) (lf 50031738724379)) (lf 12416622761) (lf 136903762026649) (lf 2089213)) (node (lf 10805813401) (lf 17114325167) (lf 69825364451407) (lf 3195179)) (node (lf 128104984289447) (lf 128106595147973) (lf 1117024664621465768) (lf 3457381))) (node (node (node (lf 46731190542357) (lf 109963242962996) (lf 46731190542357) (lf 46731190542357)) (lf 16174686377) (lf 53331750395977) (lf 9372022478413690945710)) (node (node (lf 2214830107) (lf 126458870415456) (lf 2214830107) (lf 2214830107)) (lf 1414164371814563866) (lf 122610379350171) (lf 3219847)) (node (lf 2751766563) (lf 1597507) (lf 1585320401457348640) (lf 3309881)) (node (lf 10994736874783114616866) (lf 8560262142083443769480) (lf 130857723322570) (lf 3162479)))) (node (node (node (node (lf 13020446866) (lf 3219847) (lf 13020446866) (lf 13020446866)) (lf 7315365933) (lf 5167996997) (lf 8389500973)) (node (node (lf 87421443301523) (lf 138550679928886) (lf 87421443301523) (lf 87421443301523)) (lf 12685058197) (lf 5704933395) (lf 25233924152)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (lf 12685107381) (lf 68725987057741) (lf 3211535)) (node (lf 56628540137507) (lf 112713432342723) (lf 195720318304292) (lf 3424585))) (node (node (node (lf 1679533) (lf 100065759117336) (lf 1679533) (lf 1679533)) (lf 3154468903) (lf 15906480325) (lf 62129856897071)) (node (node (lf 119309428007063) (lf 123158724870216) (lf 119309428007063) (lf 119309428007063)) (lf 66524279136297) (lf 121510330671253) (lf 139104060407996)) (node (lf 14966579355) (lf 69823216705567) (lf 139103322218701) (lf 3277089)) (node (lf 26940786663461) (lf 113263121064130) (lf 130857387475110) (lf 3440987))) (node (node (node (lf 10403094675) (lf 116559507521576) (lf 10403094675) (lf 10403094675)) (lf 8781505959783715651750) (lf 14966989007) (lf 140203773485287)) (node (node (lf 102815008792731) (lf 1785946) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280873) (lf 1117015867454554312) (lf 2089185)) (node (lf 2617548835) (lf 140200551866527) (lf 140202833862875) (lf 3309873)) (node (lf 128104984289445) (lf 128107668906183) (lf 1925227) (lf 3408231))) (node (node (node (lf 86321931657363) (lf 123157382692916) (lf 86321931657363) (lf 86321931657363)) (lf 1482899) (lf 12396644407632502292552) (lf 1657386792662171696)) (node (node (lf 2214830101) (lf 138553498501216) (lf 2214830101) (lf 2214830101)) (lf 12685107355) (lf 122060556427418) (lf 3416479)) (node (lf 3557105701) (lf 6644342851) (lf 15101321437) (lf 3522875)) (node (lf 129205167038635) (lf 12175256455500821782594) (lf 130857655943338) (lf 3408241)))) (node (node (node (node (lf 145140366901257) (lf 3441021) (lf 145140366901257) (lf 145140366901257)) (lf 15906218155) (lf 7315529805) (lf 139104127639757)) (node (node (lf 100065759912082) (lf 1523770) (lf 100065759912082) (lf 100065759912082)) (lf 1499191) (lf 51132995625029) (lf 16712016089)) (node (lf 2080595991) (lf 139100906021037) (lf 105180088500219139439820828) (lf 3326223)) (node (lf 10847144912193109418018) (lf 112163609419970) (lf 1612349146651181126) (lf 3293515))) (node (node (node (lf 148439304618014) (lf 1245208) (lf 148439304618014) (lf 148439304618014)) (lf 7449468967) (lf 5436465227) (lf 69826438324303)) (node (node (lf 119309428007061) (lf 136352864600136) (lf 119309428007061) (lf 119309428007061)) (lf 66524279119897) (lf 118761551593620) (lf 210015244632126)) (node (lf 8191210140627843104918) (lf 11732696719070832476190) (lf 9298167940976811344076) (lf 3309861)) (node (lf 89462576903014139050622984) (lf 1646665) (lf 136904835915977) (lf 3318163))) (node (node (node (lf 1269907) (lf 126455112319016) (lf 1269907) (lf 1269907)) (lf 1369155862660497452) (lf 16040714443) (lf 140203773485231)) (node (node (lf 120407194820755) (lf 1966192) (lf 120407194820755) (lf 120407194820755)) (lf 16711622809) (lf 1794139) (lf 2072801)) (node (lf 11208532131) (lf 1564849) (lf 1144037465621479630) (lf 3424565)) (node (lf 8560081976655523119240) (lf 119310502109321) (lf 13355938164705535475754) (lf 3391851))) (node (node (node (lf 117108525670547) (lf 136351522422836) (lf 117108525670547) (lf 117108525670547)) (lf 1532067) (lf 132505178595533) (lf 16175194349)) (node (node (lf 6241361941) (lf 136354877866086) (lf 6241361941) (lf 6241361941)) (lf 12550758555) (lf 1810525) (lf 3547567)) (node (lf 99517145063587) (lf 13624729795) (lf 843875) (lf 3309887)) (node (lf 1053937981860438178) (lf 120410282221763) (lf 62129722712141) (lf 3359091)))) (node (node (node (node (lf 13423018121) (lf 3383707) (lf 13423018121) (lf 13423018121)) (lf 12684992677) (lf 14027432139) (lf 1080994218401956012)) (node (node (lf 10330428900450345598996) (lf 128655343566906) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12819292327) (lf 1531274456545771588) (lf 2072701)) (node (lf 6375596055) (lf 16980091061) (lf 123709890977949) (lf 3227927)) (node (lf 100617059377319) (lf 1630279) (lf 131407277777095) (lf 3342673))) (node (node (node (lf 13825851550) (lf 131951596797976) (lf 13825851550) (lf 13825851550)) (lf 12819243183) (lf 5302214727) (lf 110620845065368920025317422)) (node (node (lf 7969822186296669536392) (lf 119860995244116) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416639145) (lf 136904298930389) (lf 17114718399)) (node (lf 1297054836638056472) (lf 17114325179) (lf 1826911) (lf 3424553)) (node (lf 10920724719606218129416) (lf 1477220814650114056) (lf 136905372803241) (lf 3514795))) (node (node (node (lf 29139004465171) (lf 138549740404776) (lf 29139004465171) (lf 29139004465171)) (lf 11879702697) (lf 8781650092566125297862) (lf 9372026984762366017710)) (node (node (lf 981871590655615122) (lf 123159932829786) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638710399003) (lf 12765570287955625000986) (lf 1144052860462170336)) (node (lf 1368227) (lf 1548449) (lf 1843297) (lf 3359031)) (node (lf 1400875) (lf 8560262142083443769540) (lf 131407546245323) (lf 3195245))) (node (node (node (lf 117110136316053) (lf 109963377180726) (lf 117110136316053) (lf 117110136316053)) (lf 33538930286629) (lf 132505178579145) (lf 16175177905)) (node (node (lf 12684861595) (lf 136355146301546) (lf 12684861595) (lf 12684861595)) (lf 33539064504349) (lf 53332555816989) (lf 3326217)) (node (lf 98967322140834) (lf 4899512387) (lf 7181492323) (lf 3195205)) (node (lf 3020251173) (lf 129206509461699) (lf 68726792478797) (lf 3252619))))) (node (node (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 1053962173398221003) (lf 68727060930637)) (node (node (lf 30238650343447) (lf 128655075131446) (lf 30238650343447) (lf 30238650343447)) (lf 1387141674136010772) (lf 1080987069898653896) (lf 24831082578)) (node (node (lf 14832345237) (lf 139654083887216) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 53332555767885) (lf 3293453)) (node (lf 56628003282983) (lf 5704851525) (lf 6644342821) (lf 3227975))) (node (node (node (lf 147339658756124) (lf 3539327) (lf 147339658756124) (lf 147339658756124)) (lf 3288719399) (lf 14832771277) (lf 69826572574827)) (node (node (lf 119307280507029) (lf 116561655005256) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813337) (lf 121510599237829) (lf 1711436585126035516)) (node (lf 14966595743) (lf 1564735) (lf 139103053766813) (lf 3277083)) (node (lf 819750800968704162) (lf 127007083520195) (lf 130857454854310) (lf 3539285))) (node (node (node (lf 5570224147) (lf 100066832859176) (lf 5570224147) (lf 5570224147)) (lf 12819226791) (lf 7449862223) (lf 132507192058063)) (node (node (lf 50031738707987) (lf 136353669906516) (lf 50031738707987) (lf 50031738707987)) (lf 12416622745) (lf 136904298930377) (lf 17114800353)) (node (lf 15100813465) (lf 17114325151) (lf 69825364451359) (lf 3309867)) (node (lf 128105521160359) (lf 110514274869385) (lf 1080992019110232232) (lf 3506533))) (node (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (lf 1499317) (lf 62127843418185) (lf 1974385)) (node (node (lf 1946378261) (lf 128657893703776) (lf 1946378261) (lf 1946378261)) (lf 12819341499) (lf 121510733373595) (lf 3227907)) (node (lf 3557072931) (lf 4765294659) (lf 12986944728738600452128) (lf 3359035)) (node (lf 102816082665643) (lf 8560262142083443753096) (lf 130857723322538) (lf 3285391)))) (node (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (lf 11879686315) (lf 7315497035) (lf 110016824881924623630434348)) (node (node (lf 100615582834835) (lf 139650191573046) (lf 100615582834835) (lf 100615582834835)) (lf 12148056213) (lf 6107586627) (lf 25233924152)) (node (lf 2214846491) (lf 12685107373) (lf 68725987057693) (lf 3244303)) (node (lf 56628540203047) (lf 117111478853827) (lf 195719646969892) (lf 3457353))) (node (node (node (lf 13691617436) (lf 102264782405656) (lf 13691617436) (lf 13691617436)) (lf 4228243499) (lf 15906611405) (lf 69826572574799)) (node (node (lf 88520954912905) (lf 126457259802696) (lf 88520954912905) (lf 88520954912905)) (lf 66524279136281) (lf 120960776315076) (lf 2089087)) (node (lf 12819095703) (lf 69823216672815) (lf 139103322218653) (lf 3178789)) (node (lf 31339370061861) (lf 126457260597442) (lf 136905372803303) (lf 3490139))) (node (node (node (lf 1220755) (lf 1376296) (lf 1220755) (lf 1220755)) (lf 1450033) (lf 16040730831) (lf 131407411994831)) (node (node (lf 120407194837147) (lf 1835104) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280857) (lf 1008925627771322520) (lf 16980582625)) (node (lf 2885984291) (lf 9371806279240076607646) (lf 123710025195679) (lf 3326257)) (node (lf 128104447385737) (lf 119310502125705) (lf 59930565173291) (lf 3424615))) (node (node (node (lf 99516071190675) (lf 126455917625396) (lf 99516071190675) (lf 99516071190675)) (lf 1532087) (lf 12396716465226540220488) (lf 13577312605488510795824)) (node (node (lf 4093911069) (lf 139653010145376) (lf 4093911069) (lf 4093911069)) (lf 12819325099) (lf 999920078253801626) (lf 3449251)) (node (lf 3557138469) (lf 5570617411) (lf 15101321433) (lf 3178813)) (node (lf 129204361715875) (lf 12175328513094859710530) (lf 1941613) (lf 3441009)))) (node (node (node (node (lf 145140367032329) (lf 3473789) (lf 145140367032329) (lf 145140367032329)) (lf 11879686309) (lf 6241755205) (lf 139104127639725)) (node (node (lf 100066162565266) (lf 119859250413626) (lf 100066162565266) (lf 100066162565266)) (lf 1396149973103861798) (lf 51132995624981) (lf 16712016057)) (node (lf 4228112411) (lf 139100906021021) (lf 123709890978005) (lf 3195157)) (node (lf 96218610196643) (lf 116561655931074) (lf 1612349146651181094) (lf 3342667))) (node (node (node (lf 1433759) (lf 123155503644696) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 5436465223) (lf 69826438324271)) (node (node (lf 6789122479188201341064) (lf 138551887888456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279021593) (lf 120960574849172) (lf 210015244501054)) (node (lf 1318945) (lf 12819325111) (lf 9298167940976811344028) (lf 3227943)) (node (lf 10920724719606218145828) (lf 44535120453701) (lf 136904835915945) (lf 3408225))) (node (node (node (lf 1220629) (lf 128654135607336) (lf 1220629) (lf 1220629)) (lf 1369155862660481064) (lf 14966972615) (lf 140203773452495)) (node (node (lf 120409073901723) (lf 2031736) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 52233044189211) (lf 2040049)) (node (lf 11476967587) (lf 1548473) (lf 1008928926708908190) (lf 3473717)) (node (lf 8560118005452542083208) (lf 128106595131529) (lf 13355938164705535279146) (lf 3441003))) (node (node (node (lf 117110136283283) (lf 138550545711156) (lf 117110136283283) (lf 117110136283283)) (lf 1532051) (lf 123709085573321) (lf 16175194345)) (node (node (lf 6241624093) (lf 138553901154406) (lf 6241624093) (lf 6241624093)) (lf 855787295844155546) (lf 53332555817045) (lf 3383707)) (node (lf 99517413499043) (lf 111063963566275) (lf 876643) (lf 3350935)) (node (lf 1053944578930204834) (lf 129206375243971) (lf 8389501035) (lf 3391859)))) (node (node (node (node (lf 13423149193) (lf 3408255) (lf 13423149193) (lf 13423149193)) (lf 15906218149) (lf 13758980293) (lf 1135037413930401964)) (node (node (lf 10330428900450345598984) (lf 131953878499386) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 105015642742935) (lf 1531274456545771540) (lf 68726792364093)) (node (lf 6375858207) (lf 16980091053) (lf 121510733455565) (lf 3277079)) (node (lf 127005338443943) (lf 56629748359235) (lf 131407277777063) (lf 3375445))) (node (node (node (lf 1204243) (lf 136349643374616) (lf 1204243) (lf 1204243)) (lf 16040468655) (lf 6375989323) (lf 110621361574202983892762670)) (node (node (lf 7969822190145161576584) (lf 123159530176596) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16711622839) (lf 123709622493337) (lf 17114587327)) (node (lf 10805829789) (lf 12819292335) (lf 69825498701915) (lf 3457321)) (node (lf 97318121824421) (lf 1477224663142154248) (lf 132506789159081) (lf 3375461))) (node (node (node (lf 46731190509587) (lf 139649252048936) (lf 46731190509587) (lf 46731190509587)) (lf 11879686313) (lf 1712209) (lf 8855513644349823500462)) (node (node (lf 981886983818403986) (lf 131956025983066) (lf 981886983818403986) (lf 981886983818403986)) (lf 1414164371881812010) (lf 12765570287955624935450) (lf 3162371)) (node (lf 1400995) (lf 1515681) (lf 53332690051153) (lf 3408183)) (node (lf 32438613270563) (lf 7969930299079227113608) (lf 131407546245291) (lf 3244397))) (node (node (node (lf 117110136348821) (lf 116560447045686) (lf 117110136348821) (lf 117110136348821)) (lf 33538661720085) (lf 132506252353741) (lf 16175145169)) (node (node (lf 14832345243) (lf 138554169589866) (lf 14832345243) (lf 14832345243)) (lf 68723570860085) (lf 68725718605909) (lf 3178765)) (node (lf 98967590576290) (lf 46734412128323) (lf 6913024035) (lf 3227973)) (node (lf 4094009387) (lf 129207314800843) (lf 68726792478765) (lf 3375481))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a2487c07d0969 0xdcc2f249118342 0x1fd440e87fe9227 0x205248ac6870d1a) (w 0x246635089178dde 0x1c3248dc70d0069 0x1401a86e3101a 0x6360c6818f123b)) (q (w 0x22b20c7c3fb06ed 0xca435a491f870e 0x248e2a884ea9243 0x1854017492587fe) (w 0x1ffc34549278c2e 0x20743ae49298dee 0x1b7c40586fe8ebb 0x24b6002892b804e))) (q (q (w 0x17aa497c06100d2 0x1b7c00249318802 0x24ce31285968dbf 0x9c49ac6e50e01) (w 0x3249cc70d126f 0x24f613a893b84ee 0x24aa49fc525005d 0x22fa495c00502de)) (q (w 0x1bc43e2491f923e 0x250606c84ec8f8b 0x1f424a1c0570509 0x19c43649458fe6) (w 0x204c4004947906e 0x13c24a5c7c11293 0x854017494d8846 0x92c01e494f8846)))) (q (q (q (w 0x1f4e40e87d292a3 0x17dc2e94953901e 0x191c01e49558aee 0x66c2db85a892af) (w 0x15dc2f885d492b3 0x257622c803c92b7 0x11644a8495f8cb2 0x1e44405877a92c3)) (q (w 0x1b8c2bc800492c7 0xc6401746e58dca 0x259e03b84b292cb 0x163a4b4c5750b19) (w 0x20743e5496b870e 0x25be17f828092db 0x1a444a4c9490ea5 0x1e1e3fe878692e3))) (q (q (w 0x1a4a4b9c8070d25 0x1d9a4bac6f70ffe 0x25de16f87678dee 0x163a39bc7fd0e6d) (w 0x200437687c10aea 0x13ec35249798d22 0x200c40287ee92f7 0x25fe4a5869092fb)) (q (w 0x16544c0c96d0ffd 0x261640e881a9307 0x1a4c35a89878ffe 0x1f143ab49898c52) (w 0x2636166869a9317 0x1d624c7c8130f41 0x1d6614287a50f7a 0x1a3a379c6f30f49))))) (q (q (q (q (w 0xc7c01747a5930e 0x1d6e37a875a863f 0xa024c8c51709d9 0x14fc35b499392e2) (w 0x265e4098810932b 0x1a4c35289999002 0x26761c884ae9337 0x1cfa4cfc3ff09e5)) (q (w 0x1fac33646f18de2 0x1ada39fc81b0dee 0x25a24d0c6f71036 0x203439249a38c02) (w 0xd4065870d0e4b 0x1adc22386b4934b 0x26a63778802934f 0x1f02391c7bd0e45))) (q (q (w 0x1e2e3c589ab9026 0x1d4a4d6c7a50d65 0x1dbc18547539026 0x26c621d86b2935f) (w 0x16524d9c5410ad2 0x1bbc3dc49b5873a 0x26e6123803c936f 0x1ad4494c9291035)) (q (w 0x26f60d085a69377 0x26fe2ba86290b2d 0x16524e0c5750b31 0x271631489c38aea) (w 0x163a4e3c9170ea9 0x272640d86f70f7e 0x1cf24e5c9850f7d 0x18e4359473d900a)))) (q (q (q (w 0x1bd637a8740939b 0x1a823a0c46b0781 0x1e2c1e049cf8c02 0x274606c84f28f17) (w 0xb824e9c46b0ad1 0x1bac38a49d585fe 0x9941b146eb806a 0x10e44d84715858a)) (q (w 0x275e30086a29363 0x1dce38887e70ee5 0x1a824ecc96d0f7d 0x261440749db902a) (w 0x20024efc6a113bb 0x6042d649e1931e 0x27960a380be93c7 0x1a2a3c7c7f30f1d))) (q (q (w 0x24a435b49e79352 0x27ae400868a93d3 0x12843d089ed8dda 0x27c612f81da93df) (w 0x255a4f9c94b0d15 0x1a144b546498c92 0x27d61d485a492af 0x24fa4f2c2d113c9)) (q (w 0x10ac1cc493f8a4e 0x27e60d185a693ef 0x76218fc321063d 0x27f615e89fb8342) (w 0x203c37b881b1241 0x107c1cc49ff8d4a 0x202c3c84a0186e6 0x1c4c3da87e88f23)))))) (q (q (q (q (q (w 0x2042501c0350c7a 0x281635089ed93da 0x281e2c589190f85 0x1bcc24f4a09870e) (w 0x17dc35046f39012 0x1b7e37086de9417 0x162a370c9f30b15 0x19c24f4a0d870e)) (q (w 0x284648c8802941f 0x9a509c2b50d1d 0x16e42d246ff8dfe 0x285e0318282942b) (w 0x176c2ea840f07d9 0x176e49c8034881f 0x162a371c80d0dc5 0x28662bb89398be2))) (q (q (w 0x162a50dc5f70d45 0x28762bb85f90712 0x24b6245848d1259 0x1a8250fc5ef0d59) (w 0x14f42754a218a12 0x28961c2858a9447 0x19ca513c6330b2d 0x11ac3354a2988d6)) (q (w 0x245e48b87c29457 0x1d020d6c1ad0cd9 0x245c50d4741870e 0x28be3198594945b) (w 0x206c37b87bf0b19 0x28ce20284f29463 0x163251ac5770b19 0x1a3c40086ed0f82)))) (q (q (q (w 0x189c51886b28f83 0x28de4f9858c9463 0x25aa51cc1390ad1 0x14842754a3b93e6) (w 0x28fe31386b2947b 0x1272520c6230d05 0x5b41424a43870e 0x291e1ce83de948b)) (q (w 0x200a524c2f90d49 0x1fd43434803936e 0x1bcc34847f58dee 0x1f3a379c0670d23) (w 0x292e41089b7900a 0x165a526c46b0ac5 0x19c1424a4f8312 0x2934401868a94a3))) (q (q (w 0x29562f7858a94a7 0x1e8637687a11485 0x1f3c37788210d65 0x1f3e49486b28ddf) (w 0x25a252bc37907bd 0xde425a4a5982da 0x15f42ca4a5b80ae 0x265c3db4a5d8c4a)) (q (w 0x298631487ce94bf 0x1a324cdc2ff1335 0x27743594a639422 0x1792533c6a114cb) (w 0x20743f54a698cc6 0x206e335881b14d7 0x1a34508c6011421 0x1bb440886a094db))))) (q (q (q (q (w 0x1bdc40786a08ddb 0xbfc35246f78f96 0x29c6300858a94df 0x100449882f509e5) (w 0x29d61bc858a94e7 0x28ce00480d91465 0x163a53bc5f30d41 0x1ef43dd4a7982c2)) (q (w 0x29ee31987ce8f77 0x1c443f3872d0279 0x1f442ca4a7d806a 0x260c3454a7f8fe6) (w 0x2846508868a9307 0x2002387c70f0069 0x28d23d0c68b0f42 0x278424e4a818be2))) (q (q (w 0x1fcc3f849e18d16 0x2a0e27a8a108fe3 0xeea4bac9750f95 0xb441b14a85870e) (w 0x2a2631185e6950f 0x19aa545c05501b5 0x3bc2b24a8d8c02 0x1e36402878c951f)) (q (w 0x1bde30086f71389 0x1c8253fca7f1045 0x20143e14721900a 0x19ac37687ec8f87) (w 0x246648c87a29523 0x1a823d1c8050f45 0x18142c64a938bde 0x2a5e0b08968952b)))) (q (q (q (w 0x1b023f2c80b0fc9 0x27642c54a99867a 0xdcc20249d98b2a 0x2a764c582809537) (w 0x23c2385c80b0e15 0x296254fc5750aee 0x290a54ec16d153a 0x1fdc3434a438912)) (q (w 0x18942f9866a8fef 0x14bc0174aa188d6 0x14c4017452d8a5a 0x206c490452f8a66) (w 0x143c54786a49037 0x1872547c8150f72 0xb82551c02b0052 0x15e41c54aa58652))) (q (q (w 0x1e0a553c58d0b22 0x1c2c3a447839016 0xb430d4aa9806a 0x265c3f646198c32) (w 0x19b4555c6a30c37 0x2abe2ba8596955b 0x1a2c40387f30fa2 0x180446247d18302)) (q (w 0x1f2e53587ca9563 0x19b40b0824f03a1 0x2ace0ee895a94d7 0x2ad609080f90291) (w 0xbda55bc53f0f9d 0x18cc3594ab983da 0xd43b983349577 0x1b0219ac62b0c5a))))))) (q (q (q (q (q (q (w 0x13ec35047738c9a 0x2afe21d8672957b 0x5fa560c019016d 0x17c44614ac382ae) (w 0x1df6406877c958b 0x94c1148227052d 0x9c380880d0e96 0x1dfe3fe877e958f)) (q (w 0x2b26013838b0e06 0x94c01389350e95 0x1b8e3718004926b 0x19aa565c50d0d41) (w 0x13ec45e4aab9556 0x2b3e2f986a2959b 0x2046409881113ad 0x1c1a568c6850b15))) (q (q (w 0xa0a383c0270f6a 0xc1c1414ad381ea 0x150c35b4ad580c6 0xa5a56cc33115af) (w 0x9a56dc237046a 0x1a8418383050a1a 0xc1c3524add8d46 0x9a570c50f15bf)) (q (w 0x2034380860b0c1a 0x1c2e385803495c7 0x2b963088613005d 0x1914573c6430079) (w 0x27602c809c95d3 0x2b742ff85fd004d 0xd4386880d0e02 0x1f522ffcae10c6a)))) (q (q (q (w 0x1c3640087019026 0xfb23aac8050ea9 0x261451f47d58f22 0x2bae00c80c095bb) (w 0x11723ecc7f30fb1 0x193c2f247f387fe 0xedc3354aed87fe 0x2bc61ff85ea95df)) (q (w 0x2a6a579c019017d 0x8445614a9b883e 0x1bce15a86f29587 0xcd24ecc57513b1) (w 0x1b9c00243358c52 0x1637480048dcf 0x9a374c705004d 0x1c2401347038e06))) (q (q (w 0x1c163888034804f 0x1a1a01ac7130069 0x1fe434347098ff6 0x1c463de87ae8d0f) (w 0x1ea2389c7790ed9 0x204c3b4476d903a 0x1de640987aa8ed3 0x1a1a3d4c8130fed)) (q (w 0x202c3a14687900a 0x1c5e40687168e87 0x1d12398c80d0e61 0x20343c94745901a) (w 0x1eae40687dc8f27 0x1c7238cc7fd0e31 0x1ff4399471d8ffa 0x1b9e3fe86e68e67))))) (q (q (q (q (w 0x1c12374c7e70dd1 0x1ed43ca47058fce 0xd63da80348f2b 0x1d3a37ec7770df9) (w 0x1ddc002474f8eee 0x9e3bb8026800b 0x225a3bbc16b12d1 0x17b23d7c89909f6)) (q (w 0xdda3dac5e5042a 0x16d434d47bd8802 0x1a823f3c4c10fbb 0x1ed401747af8f5e) (w 0x25ba3fbc4e30a46 0x1ed431047f982da 0xac06d47fb8bca 0x1fe44e386a28ffb))) (q (q (w 0x172a402c2ff0c02 0x202e2d385ad079a 0x20361b983910ff5 0xbfc43684fb10d5) (w 0x20764e788138d46 0x12ba3fbc51f0fed 0x12ba435c4b5020e 0x1a8244bc86b0a72)) (q (w 0x21823d7c7af1026 0x90401e48138ff2 0x2076300881c95eb 0x2bde149826b02f5) (w 0xf7a57cc131012d 0x4c40494afb871e 0x19dc33d85e495fb 0x156401c855495ff)))) (q (q (q (w 0x156601b855a8aab 0x1ada580c45b0cc6 0x17dc47d4b038652 0x15dc2c54b058c02) (w 0x2c262fb858a960f 0x2c1c4804b0b953e 0x2c3e09680da961b 0x2c0c4448a3f110d)) (q (w 0x2c4e2fb89009623 0x15f45134b0d961a 0x2c5622b83b2944f 0x7ca58bc44d0909) (w 0x114c58cc5ed0f6a 0x68c2d64b1b8076 0x2c7e0938148963b 0x2c8615b80110379))) (q (q (w 0x20a2591c5f7110d 0x20b2414c2af055a 0x20a64148847056e 0x2c9623484630bb5) (w 0x158c09d8b278272 0x23ac481883f0aca 0x113422b83e49653 0x2cb60f485e89657)) (q (w 0x236c467853f1199 0x2cc65818880965f 0x2cce42282a9108d 0x2ccc15682b310c1) (w 0x176a59ac68d1667 0x26ce2b289b30a0e 0x1eb259bc57b1239 0x3b426e849f0f46)))))) (q (q (q (q (q (w 0x1c14396813d01ca 0x13dc2b185651362 0x1ca409e4b398912 0x2cde2bc8b369677) (w 0x230259ec57511a1 0xe2424e4b3f8aea 0x1cb25a1c5071683 0x1c3a5a2c13d0dd2)) (q (w 0xc844934b478e3a 0x2d2638c87028643 0x176a5a5c2b30d19 0x12025a6c32d0656) (w 0x11641d64b4f8896 0x2d4e194829896a3 0x2d564618a3f1189 0x22c25abc7910dfd))) (q (q (w 0x289a5acc8fb08d6 0x5a41404b5b8312 0x11942b14b5d85f6 0x15aa5b0c4f916bf) (w 0x123c3d44b63827a 0x296c1424b658b02 0x5b44d587530b1e 0x11ac313866a94b7)) (q (w 0x1a344c38b0296cf 0x183c01387e296d3 0x246c20c89368fc7 0x12443734b6b8b1e) (w 0x2dbe2838b5e96db 0x2dc6245848d0dbd 0xac40338759141d 0x137416e82828eb3)))) (q (q (q (w 0x1e7c3d3876d0eb6 0x12241588067141e 0x18a449042dd89ee 0x2dce27c89368f4f) (w 0xa1434284990b1d 0x2dd61598b5c8933 0x2dde2858507126d 0x2de6472862911d1)) (q (w 0x2a6a5bdc6271241 0x8c44d24b7d88a6 0x2dfe0b68590934b 0x159a5c0c16d1325) (w 0x18ec5b54b83827a 0x2dae0b6857514b2 0x2e1630184690cd5 0x79417180410195))) (q (q (w 0xb825c3c7250e8a 0xa0a5c4c28301ce 0x179a5c5c2fd00d2 0xafc4164b8d83d6) (w 0x15dc4694b8f85aa 0x2e4e1c385909723 0x2ddc5cac9b10ac5 0x2e5e394872b0e16)) (q (w 0x269617089a505bd 0xa6456d8b470111 0x122c1bf849c968f 0x1234030869086ff) (w 0x2ddc1bf86e71733 0x1c2c387891b0dfe 0x2ddc1c484a49737 0x2e76385891b0dfe))))) (q (q (q (q (w 0x12945b883890dfd 0x1a3c400898f0d22 0x2e7c13f89a4973f 0x1d4c5c587691732) (w 0x26960b3868f1002 0x2e6a5ccc36d0f51 0x2e6e3478801131e 0x6da5cfc2310bb5)) (q (w 0x1272115c22b046a 0x13b211ac38712ae 0x6540db49578186 0x18f412881b69743) (w 0x15dc2bd8575032a 0x9540da4ba38fea 0x11942348151002a 0x4f4065856b05ca))) (q (q (w 0x1d2437f872516ee 0x1c2c48d86f90e52 0x150c2a0822b1736 0x1bc43b486b50d6e) (w 0x1eec3ff8985100e 0x1845ae8b8b1012 0x20043a9828500ce 0x4f44d941b58d1e)) (q (w 0x9cc00649b3972e 0x7ca5d2c271172f 0x114045415b82b6 0x122c24686e28117) (w 0x2ea65bb8a0f174f 0x2eae474862711cd 0x246a372c57b0dc9 0xdfc3714bad8f26)))) (q (q (q (w 0x16e032805b0dfe 0x2ddc02d8ba70d21 0x1b8a02dc70b1236 0xe241c086ff00be) (w 0x2ddc5d38691093a 0x21ca02fc70b1236 0x21ba032c8710c4e 0x21c21bfc8730c52)) (q (w 0x2c942b146918aee 0x2e562a08b94975f 0x20545d8c7550ff1 0x2ed64a287089767) (w 0x2ede2468061093d 0x5b45dcc069050d 0x2ef62e881e49777 0x1d425dfc2b31701))) (q (q (w 0x25de5ae820112ee 0x32c5e0c061050d 0x17440f2802102d2 0x1d9c17082df02a6) (w 0x205440787550d0e 0x2f1630686fe9787 0x8c416f8bb10ed5 0x4f42b44bb185fe)) (q (w 0x25c45ba4bc79362 0x1cac5e3891a9793 0x24da395c8210f72 0x1c9c0654bc78c1a) (w 0xa0c37480411797 0x15043954bcd96ba 0x1d4c5ae89371236 0xcac196868f1002)))))))) (q (q (q (q (q (q (q (w 0x7942ff86b28e57 0xb8c48d87470a82 0x2f340b189370e0e 0xcb417f828116ba) (w 0x29bc2868ae10656 0xb8a5e7c8210ed6 0x10c02086870ba2 0x246c38d8b8700d6)) (q (w 0x2b845e345d18e0a 0x29bc28682ff0d46 0x32c045809c978f 0x1c7c49b820105c6) (w 0x1584382891b0e4e 0xcac194832d0a82 0xcb45e3891a8117 0x173c0f2409d8656))) (q (q (w 0x173e5a285688ac3 0x15045ca89b10a1a 0x2d1626288348e3f 0xfac2fe85810ba5) (w 0x246c3738937170e 0xbfc2a086b10e1e 0xa1a1f5c32b065a 0x403545fd82d2)) (q (w 0x174638285d10e36 0x246a5e3c16d050d 0x82c5e8c9370e3e 0x2b8435182810a1a) (w 0x1d4c4c287bb14de 0x20043ff8809132e 0x7925e9c2ff0d1e 0x17fc06582e302ce)))) (q (q (q (w 0x1bfc35987270e86 0x82c02c808b0dd2 0x1a8c14082830a1a 0x26143918a6f15c2) (w 0x20244cb87530ed2 0x2f4c34788010ffe 0x22e195832d05fe 0x1aa5afc50d16bd)) (q (w 0x2f341704b499692 0x208440f87550ed2 0x24dc48d8bb10d6a 0x29bc351850d12ee) (w 0x2ec62a0854305fe 0x271e57089c715a9 0x203c3aa87671711 0x11ba56acae1102a))) (q (q (w 0x17cc2b4809f0022 0x454087806b03ca 0x1c643a380310066 0x58c0208bcd0f36) (w 0xb7c49b87030e0e 0x1eec140828305c2 0x209439087550ed2 0x2ec435b8821103e)) (q (w 0x29bc351850d12ee 0xbfc56a409f85fe 0x2e7a04fc09f0e33 0xa0416f86b50416) (w 0x1ffc3a98769130a 0xbfc5c047219002 0x145437487b092ef 0x2e0608b8bcc95ab))))) (q (q (q (q (w 0x45608a80450195 0x2e2646086291189 0x14fc53789dd0d6d 0x123c26d4b9f89f6) (w 0x246c49b86e30816 0x102e29f8b950ac6 0x159438580ed1675 0x13ec4664b3b972a)) (q (w 0x2b362848acc9763 0x1a1a5e9c41d0901 0x136c0638441166e 0x2054407876d09ba) (w 0x2f5630686a2966f 0x10542ed4bd78602 0x1a842b18b950602 0x1adc195832d0d4a))) (q (q (w 0x1dde306877697b3 0x2f6e4d88445077d 0x2f76196832b1235 0xc04351820105bd) (w 0x2c943948b6297bf 0x2d8e5928b6297c3 0x1b4c3858be111a9 0x15042a188d917c3)) (q (w 0xacc5e44be38656 0x235c159872a9793 0x2f8e3dc8be3004a 0xacc34789491715) (w 0x235a5f3c8d717cb 0x2f8a5f4c9a91696 0x6d25f1cbe917ce 0x235c0dac2b302da)))) (q (q (q (w 0x2f8e45d8be309aa 0x2d2c40487bb1365 0xcb45e48be51367 0x179a5f3c6b70656) (w 0x39449382e303ba 0x159409e80e305fa 0x235a5f4c76b0f72 0x1ca45f44beb97ce)) (q (w 0x18bc346870b1352 0xacc36988c516aa 0x188c5f588c9118e 0x1adc359832d0656) (w 0x16a394c84f17c6 0x263c3a9828502c6 0xac45098bc91002 0x1d4c5224b5580ce))) (q (q (w 0xac45098be39002 0x2fae46b8be980ce 0x285a5f6cb850dfd 0x1c2c5f64a1785fa) (w 0x15042a1832b0d62 0x7940a881ba97db 0x32c17082e504fe 0x291415880590136)) (q (w 0x2c9439287450ad6 0x1ad431386311236 0x1b4c4628a1717da 0x1da43f886f10f76) (w 0x200440388090ea6 0x23244638a131792 0x150c26a82b117d6 0x94c337409b8a82)))))) (q (q (q (q (q (w 0x2c9449b87490832 0xcac3588bdd0e16 0x1ad213fc5410a86 0x1b4c42c827f134a) (w 0x2e2c141828505f6 0x263c3a987f1094a 0x284c0338801100e 0x217442d884d056a)) (q (w 0x13542a185410136 0x20243dd8b948137 0xa1213fca1316aa 0x1e8c3aa8ba902c6) (w 0x19c04c8b290f72 0x8406549a58562 0x2e9c3b381df05c6 0x2d743ac8751091a))) (q (q (w 0x1c944d282fb02d2 0x1b4c481862f17ba 0xcb4359827f1212 0x9fe15886b70656) (w 0x1d4c3dd8a17175d 0x1b4c4008809118a 0x23244638a131792 0xcac19682b104fe)) (q (w 0xbec592427f8d6e 0x1eec5c582830ac6 0x200440488590ea6 0xad450980670da6) (w 0x9fc42e885b109a 0x26c35b832d0656 0x6d204dc4d50e52 0x13545e48b7717ba)))) (q (q (q (w 0x9fe45d88d70a82 0x2f74335841b126d 0x9fc42747298d62 0xcb45e489b284ff) (w 0x142c46b86b70656 0x4f459285688eb3 0x26ce17e8ad2934b 0x1d4c3dd8b75134a)) (q (w 0x1c1440088090e5a 0x1b4c462862f0d1a 0x1d6446488c70566 0x1adc195832d0d66) (w 0x77c5d38ba28eb3 0x32c0008ba0948b 0x1bc43b38a4505c6 0x9445ae87570ea2))) (q (q (w 0x1cdc3f482fb02d2 0x1c3c01a872516ee 0x240c31786291236 0x142c5f489090da6) (w 0xcb43598b0309aa 0x1d4615886b70656 0x24dc20d841716fd 0x18bc50b891b148b)) (q (w 0x200446289ab0ea6 0x231c5098bc90da6 0x1d6415887511192 0x1adc195832d0d66) (w 0x26e04d827f109e 0x4f446f8b250ad5 0x1c145bb872d0da6 0x20241958bdd0f76))))) (q (q (q (q (w 0x2f245a58be5036a 0x238c45e88e117d2 0x14fc2a1854110a2 0xdb420683ee836b) (w 0x1a1c3bc849d09b6 0x2ce43dc87b70f46 0x2f743c9827f8912 0x1b4c4818a3f0c5e)) (q (w 0x1acc5f3890911c2 0x1d4635b832b065a 0xacc5a589a90e55 0x13dc285850711c2) (w 0xa0a395c6b70ea2 0x1cb44d28b3b05fa 0xcb4359862f0e0a 0x2dca3a8c6b70656))) (q (q (w 0x1eec5ba875109fa 0x2f7440088090ea6 0x1b4c462862f0d1a 0x232446388bd0566) (w 0x1cae35b86b30e56 0x1adc16e8be911c1 0x2c9427c856285bb 0x18bc50b8bdd126e)) (q (w 0x202446287530f76 0x284c3698bc91002 0xb7446488c7117a 0xcb4359872b0562) (w 0x9fa16ec6b70656 0x18bc5ee87930de6 0x13dc3698859147e 0x214442d884d0912)))) (q (q (q (w 0xcb419582dd10ba 0x26c0da86b70d66 0x1c143d985488137 0x9fe5f18b4a836b) (w 0x287a04dc09b119d 0x107c2c085d3063e 0x1740f284b70dc6 0xa0c171816300ae)) (q (w 0x23545b182fd0502 0x1cb43a283e90da6 0xcac3588bdd0e0a 0x235216ec5410a86) (w 0x8c45f044f98da6 0x1ad417082e505fa 0x2f242a0854305ba 0x20243dd87010ed2))) (q (q (w 0xacc5a588010ea6 0x13b427580c3109e 0x2cbc46c853d0a42 0x152639484f885bb) (w 0x40b1806b0509 0x1b4c46a862703ca 0x8c448d87170e8a 0x124c2a486b505ca)) (q (w 0x30c2af85410a86 0x2f2429e84f509da 0x26cc40387f10ed2 0xacc5a588010ea6) (w 0x236416e8b2f109e 0x287c33542dd8136 0x23542048469063e 0x15045ee86d3126e))))))) (q (q (q (q (q (q (w 0xad450b85210d62 0x24dc5c288de8a93 0x1ac42a48bdd0da6 0x201c3f885410a7e) (w 0x1a3c4008753142e 0x322a4cbc9056a 0x249c0a5858181a2 0x189c46981e50802)) (q (w 0x246c369874511aa 0x13ac27685410a86 0x1ab4118853d0a42 0x30c17282e105f2) (w 0x1da429e852109da 0x2f242a486b5165e 0xad434788010136 0x81c129409b85ba))) (q (q (w 0xb76235866b0ce2 0x2daa04dc09b109d 0x23622a4c5410a86 0xc7c356409b8136) (w 0x1cae07d84b68e53 0x269204dc09b11ad 0x1d4438289b30e5a 0x18bc35b832b065a)) (q (w 0x13404047518d66 0x29142b1475981f6 0xcac1968b2517ba 0x1eec5ba87508f67) (w 0x1a3440088090ea6 0x18bc3d947518566 0x26ac5e486b30d6e 0x1d4c50b88090f76)))) (q (q (q (w 0x1ece1598a131002 0x13e20d2c1a50b59 0x104c2b247b38f66 0x2c945c149a58ad2) (w 0x1ecc3a884f8943f 0x4b4278409b8136 0x236404d884e89f3 0x1d46200800c8137)) (q (w 0x235a3d9c3ef09c1 0x17d4335409b8136 0x26c46745f588ce 0x291649488d68137) (w 0x3c42b4409b8136 0x26a569c46b149a 0x14244cd497792ee 0x1a8c28687209653))) (q (q (w 0xbfc400899714de 0x269c2a1868d0e32 0x22e26a808b0d6e 0x22c42884fb1335) (w 0x22e3d2809b12ee 0x22c38cc2b3109d 0x22c5df88528117 0x22e46b809b05fe)) (q (w 0xe5204dc4f909d5 0x236227cc371078a 0x214604587218da2 0x13c22fec2fb0bf9) (w 0x1e0c1d14977961e 0x266e22584828f07 0x24da09cc1390bb5 0x2ce61588a1716ba))))) (q (q (q (q (w 0x11ac2b48ad30279 0x1f7626587dc827b 0x273454e8ae317b9 0x1f9c40282ff11e6) (w 0x1e3c5ed809c953b 0x27640a8bcf0eae 0x2ce41bd84650781 0x58c02c8bdd0dc6)) (q (w 0x1e344b7828317b6 0x22cc008809d0eaa 0xbfc44482bf153a 0x2c0c35b82b1138e) (w 0x135415888050d66 0x27604588510dae 0x1d0c0f285f311a9 0xcac5e686ff05c6))) (q (q (w 0x1a8c0b1850d065a 0x25bc5ae8a6f013e 0x207c3aa89970ed2 0xac44e3809d1042) (w 0x1b5c249885105fe 0x2f1204ec4d50116 0x29bc57086a30a1a 0x15ec5c3409f85fe)) (q (w 0x163414380250046 0x1f0c3aa8767154e 0x180404f8815101e 0x2f74385877d02da) (w 0xcb424982ff076a 0xbfc4eb409f8656 0x15c2fe8936857f 0xdee27a850d0966)))) (q (q (q (w 0x792232ca7d0aca 0xa1c3c6c2e302c6 0x39601080ed01ca 0x1d14232850f0aca) (w 0xcac19682ff17ba 0x20643aa87670f76 0x2d1415f8815101e 0x1b5c46a8a3f0c5e)) (q (w 0x2f1a232c6b70d66 0x20f426284b300ae 0x29bc35184f50c02 0x208440f8755132e) (w 0x214417f809d08ca 0x102a04ec08b0dae 0x25bc5ae805902c6 0x1db44c287bb0506))) (q (q (w 0x205440788190eaa 0x2e7c537832d0656 0x271c17f88df09f6 0x265c40e440b8562) (w 0x297c2b14465903e 0x2014205481d94de 0x2352205c6d70562 0x2a7604589d78dae)) (q (w 0x1ebc28686091699 0x1ebe16c8a6f15c2 0x1c14455872d0279 0xcac19684fb013e) (w 0x27e3d788190f76 0x1d142b280e514f9 0x1d9c3dd809f17ba 0x205440788190eaa)))))) (q (q (q (q (q (w 0x27420582ff0f5e 0xcb451f808b10a2 0x1acc31786b70656 0x27454e8465153a) (w 0x58c1f5409d90a2 0x1fc4337409f80b2 0x4f612886090eae 0xfae5ee8b4d1672)) (q (w 0x1b5c46a82b11009 0x2d3409e837a8817 0x1434358854117ba 0x234209ec55f0a1e) (w 0x11ac45487e714b2 0x1f0c3f886010cd6 0x4f45378815102e 0xca43588b8f11aa))) (q (q (w 0x17f45e8413d968a 0x20643aa89850f76 0x18043518815101e 0x19c21bdc2ff0c62) (w 0x1fc41418287035e 0x1ad441088230eaa 0x157c259805706f6 0xbfc27a850d0a1e)) (q (w 0x7920d7cb450a86 0xdee00080410bfa 0x39c0f28163050d 0x1c9c1bd80cb0042) (w 0x189c01a87050e8e 0xb8416f86b50c62 0x203c3aa8767130a 0xbfc0d78a6f102a)))) (q (q (q (w 0x23542a085430a7e 0x27436b840b027a 0x273204ec08b10a2 0x4f631c83a114fe) (w 0x1da44b78b810f19 0x1acc410881f0eaa 0x2d34383862f0e8e 0x13ec46285f30c12)) (q (w 0x29bc351850d0a12 0xac44e3832b05fe 0x2ac20d7c2b11766 0xdee53786a30a12) (w 0x18bc462440b85fe 0x143c2868509169a 0x19a40b68aa688cb 0x293401180e50ace))) (q (q (w 0x1d143be872d143e 0x28fc3178bdd0e0a 0x1acc195832d118a 0x1c7c53e856481cb) (w 0x3945dd832b065a 0x1d543b387c308ca 0x261435982ff102a 0x102c40c87bb101e)) (q (w 0x119628488ba81cb 0xcb407285fd1676 0x261440a87550656 0x102c40c87bb101e) (w 0xfac46240e5835e 0x150428685090abe 0x6be15889c70d62 0x25bc1418b5d013d))))) (q (q (q (q (w 0x203c3aa87d90ece 0x6bc5378815102e 0xac44e3853f05fe 0x20643dd8b62813f) (w 0x150419587050e5a 0x6be537832d00d2 0x1b9c343836d0939 0xb8c0d781df174e)) (q (w 0x2f1c03080690196 0xcb45ee870f0e4a 0x1d9c3d185410656 0x29bc40a8755101e) (w 0x22ec29f88d505fe 0x1b5c072809f08ca 0x207c4cb837a813f 0x2ee2072c2ff0d6e))) (q (q (w 0x12345d380cb02c6 0x246c3a387271786 0x20543aa80350e0a 0x1d9c16f823105c2) (w 0x203c4c286b5101e 0x150445d850914de 0x2e7c17f80e50a86 0x22c04e809f0dae)) (q (w 0x204440f408b90a2 0x22e045884e813b 0x27e0b68bc10dc9 0x1ada045c08b119d) (w 0x54c2b0409d813a 0x58e2ba88f881cb 0x19aa045c08b11b5 0x21a20d7c4690832)))) (q (q (q (w 0x1d6425b408b8116 0x107c1ca41df89da 0xa5a1b6c3730463 0x297c350437b8312) (w 0x18040d6896887d7 0x182435141ad937e 0x1bfa20cc3010817 0x15863dc8a8f16be)) (q (w 0x4e22b3c77f0e05 0x29345af85690a1e 0xc0c352413988d6 0x1a82304c50f0bfb) (w 0x182437f850d0c0e 0x16437246698832 0x22c36a88d88cdf 0x11b4013879c8e3f))) (q (q (w 0x6ec11382548e5b 0x189c35a41bb837a 0x1e3651f88d28eaf 0x1ad23d7c3871431) (w 0x206619588118c62 0x28fa384c7c50e11 0x22ae50c88519396 0x1acc51f862911e1)) (q (w 0x271e0b68a8092df 0x287e1ba84510759 0x31606380c500d5 0x31e407876d09b5) (w 0x297e28185051699 0x29fe4d4868d11ad 0x1c4c48d88271031 0x140c28282e1126e))))))))) (q (q (q (q (q (q (q (q (w 0xbfc537841909ae 0x6e226bc5470a8a 0x9441c586730772 0x1740ca85d1004a) (w 0x1c3c3be86e50e6e 0x1d54143873d1236 0x16342bc857b16fe 0x1eca0dcc7c302da)) (q (w 0x1e4c59b80c5082e 0x1fc448d81b90e2e 0x203c3b68767102e 0x1a145bf8755050e) (w 0x1f0c0b6858d0af2 0xcb417f8601102a 0x2014158832b0652 0x1acc3178629147e))) (q (q (w 0x1632062c80f130a 0x246c0b68601013e 0x1d543e1832b065a 0x1acc31782ff102a) (w 0xafc062880f130a 0xbfc46a809d11aa 0x24dc02e86e4813b 0x19ac4d8841117ba)) (q (w 0x26142c68b7f050e 0x9443e187550fe2 0x2ab440a8817101e 0xbfc0b686010d46) (w 0x17646a809d0d62 0xb8430380eb15a9 0x29bc351841909ae 0x31617f89970ed2)))) (q (q (q (w 0x15e408c80411239 0xa1c16f82e102a6 0x1f0c3aa87670b1a 0x18043518815101e) (w 0x207c40c89a702da 0x31617f855d018a 0x269c08c809f1235 0x26142c682e11032)) (q (w 0x203c3e187550ece 0x5b430086a3102a 0x235402e80c505fe 0x17638f808b013a) (w 0x79204ec60110b1 0xa0a04fc14f03fa 0x3160338a131292 0x13720a9c05d109d))) (q (q (w 0x151435941b98912 0xac62a289cc84a3 0xa0a26bc57d1265 0xb0c0eb45d180b2) (w 0x47c48d47138342 0x1f2c33647178886 0x18041198229137e 0x81449b471f8c52)) (q (w 0x1a8c38f871701ee 0x261440b86b50d42 0xedc2c587bf0f8a 0x1804335866d08ce) (w 0x1c5a1dbc6290aea 0x3dc38f8467926e 0x1a8c35a8209070a 0x26144b4858b0d42))))) (q (q (q (q (w 0x1fb43f587c3132e 0x18a42ba86010fde 0x2bbc2c543b7876e 0x208441187c30fe2) (w 0x15d430083b70d66 0x3dc49a43b78c52 0x82420b82270e7b 0x6b435086a30cda)) (q (w 0x1fc44b4858b137e 0x208c3e189b7132e 0x15d43008821103e 0xd9c1d141ad8c52) (w 0x157c23647558886 0x1f1440b86a10826 0x1e643c487550b16 0x1804335870b0dd6))) (q (q (w 0x1ad438f811f0aea 0x6b43598443076e 0x82423343b78c52 0x1a8c3aac41701ee) (w 0x265c4b4858b0d42 0xedc3f787ed0f86 0x1c7c35985750c02 0xede31481ad0d6a)) (q (w 0x82437f89b10e15 0x25a4351866b01ee 0x105c4d589970fde 0x276437b87cd136e) (w 0x47c38f83b70b2a 0x18a40d686b50d66 0x1ea20d6c6010aea 0xc145ea43b78af6)))) (q (q (q (w 0x1c7e0b3892a8def 0xe2a384c7090b15 0x26ac3f647b3881a 0x8b40a881e28f97) (w 0x1fbe09085728fd7 0x209e335897d0d19 0xa6c14b811b0669 0x1efc4b6875d0b2e)) (q (w 0xcd62ba8a590312 0x247640a87c30b15 0x13c2495c3710765 0xc94017493381a6) (w 0xa430f43238646 0x5bc51a43258056 0x276622984f09293 0x159252cc64f1631))) (q (q (w 0x1fd44074a81826e 0x2ab628486a4953b 0x2932558c5c10d35 0x266c1f343eb87d6) (w 0x1a14250499b87c6 0x15e42bd86de95a7 0x2dc439781708dbf 0x4cc09682f68e5f)) (q (w 0x2bbe0b687c095c7 0x5b459bc5770f81 0x4ec2b54b398566 0x160c24e4b3b88de) (w 0xa122c1c98f0f52 0x12543d4449b8936 0x265c2c186a0892b 0x2d2e0f885e68b07)))))) (q (q (q (q (q (w 0x2d561978adb0d69 0xa825aec9ed0d45 0x9325b1c19d067e 0x1aca5b5c19f04ba) (w 0x3125b9c62f0a82 0xcb456b40c5856a 0x2dd63fa87fe95af 0xc225c0c55309d5)) (q (w 0x2842184c6e90ee2 0xda41f64b838a12 0x2ca61548b2887db 0x25a5c3c5110d41) (w 0x1dc25c7c0bd0282 0xa623b8c30b0dd2 0x102a043c331010e 0x105c3504305860a))) (q (q (w 0x2e7e3058b7f0817 0xcc414c811d0d6d 0xa6622084e0823b 0x16b25d0c6350e15) (w 0x189c4ad4ba3834e 0x2ebe5d3891a9753 0x6d25d9c6e30e2d 0x1a6a5dcc6b7134e)) (q (w 0x48c04b4bbb8b6e 0x110c2ca41238182 0x122427f849e977f 0xe1c5698a0c9783) (w 0x11c621b847095a7 0x1ada5e1c6770d81 0x1792089c1110226 0x2f1e2758bc588b6)))) (q (q (q (w 0x1792389c5b70e25 0x163a5e4c3ff0c86 0x1ad21bec37d0af2 0x1a0436e4bcd8c66) (w 0x16cc4de4bcf86c6 0x2f6e3288b4a97ab 0xa125f0c2bd0541 0x8ac2cb4be382ce)) (q (w 0xe0438f4be5830e 0x5440c9471f8712 0x2fae32685ac97cf 0x7ca4c9c2a91325) (w 0x3f406d4bed8422 0x2dd65ba868a97df 0x2dd25f8c4c30101 0x10b41ca4bf38aee))) (q (q (w 0x14342848ac897eb 0x1ea43508ae106d6 0xa9419a4ac9932e 0x42407f82f6866b) (w 0x2fe605a836297ef 0x21c21bdc37b11a1 0x27642764bfb8c4a 0xa5c31189e293b3)) (q (w 0x28624f1c3291242 0x18825fec68d1296 0x16b40d38bff8b66 0x2c6421183750b4a) (w 0x9ac006826704d2 0x3bc2ed4c0184da 0x2d7c2b1856508c2 0x28963058a2488c3))))) (q (q (q (q (w 0x2db2601c19f0b4d 0x424017448f891e 0xe43304109885e 0x20925b6c24b069e) (w 0x6c1f047118e22 0x301e2c287a8980b 0x1a9430383030dfd 0x16dc4c64c098d42)) (q (w 0x20461148810931b 0x21ec4528b5b1139 0x8c648982309817 0x642606c5f10ba5) (w 0xf9a607c0350e72 0x12ca608c3e51256 0xb4405f4c1380fa 0xcbc31886b8982b))) (q (q (w 0x28262848a08982f 0xe1c33587cb0b15 0x3642784c1988d6 0x26de4db85949837) (w 0x281a60ec4ff0d41 0x1c42694c1f8c02 0x308e30586a09843 0x163a612c5f70b19)) (q (w 0x1ab2613c68b1296 0xd5c0e84c2986a2 0x30b62f88a369857 0x19aa617c40109d5) (w 0x307221cc439088e 0xcbc35a4c1d8c02 0xe0c24e4c318c62 0x144c35243838a22)))) (q (q (q (w 0x141428189369867 0x30de30286fe986b 0x30e620d84150ad5 0x202568cad10939) (w 0x26ac2c54c3b8012 0x28da61ec8010aea 0x18bc4134c3f82c2 0x8cc5574c4188c6)) (q (w 0x30b2621c63b0d6a 0x5342c64c2d8aee 0xdd41d64c458af6 0x31262848c1e988f) (w 0x1d3c1294c4b870e 0xcd630083348e9f 0x2baa626c7530501 0x313e16584c300fa))) (q (q (w 0x2b464c789ab15a1 0x58425280570525 0x314e26184b298a3 0x5ea4dac9b507bd) (w 0xdd458c4c5582ae 0x28262ba8a0898af 0x1a8a62cc15d034d 0x15044e64c5b85fe)) (q (w 0x317e00480da98bb 0x318629f84fb0ac5 0xf2631c329052d 0x55c5f649f593ea) (w 0x56e120815a82af 0x1eca072c20101c9 0xaf45b1420186d2 0x28be2be8a2e8f67))))))) (q (q (q (q (q (q (w 0x303258dc45b1635 0xacc5774b638aee 0x54e13d815295df 0x14da02ec6af00b9) (w 0x197229ac5350056 0xba29bc65b0076 0x17ec4a4465b81f6 0x25262e68b0a8cbb)) (q (w 0x1720a9c6af02a5 0x2b34350405d8356 0x2fb6124803c9617 0x76a606c01903b1) (w 0x10941cc4c658032 0x319e1d983e307ca 0x2972634c3470079 0x10ac29d4bb5976a))) (q (q (w 0x280427984eb01fe 0x112420e848298d7 0x31be213853a98db 0x2b3445f84ff11b9) (w 0x21cc5fd886e91bb 0x2fee2ba8c1e959b 0x36a638c5750b15 0x180444f4c7380a2)) (q (w 0x31de014853a98eb 0x13cc27580ff01b5 0x204e409884698f3 0x21ea63dc16d1091) (w 0x227c424889b066a 0x2a7654e86a0866b 0x2c2263ec4210809 0x11045014b098aee)))) (q (q (q (w 0x1adc35984db046e 0xf2220c9850eda 0xfa44aa4c7f868a 0x29965328a0a9903) (w 0x32641c19b03ad 0x11245e94c85811a 0x2f4e16b8aea8893 0x88a643c34718fd)) (q (w 0xabc4304c8983ba 0x30362df8c0c9917 0x1452646c8ab10e1 0x1ec448d85430a8e) (w 0x3dc10486e9126e 0x282c31b858d144a 0x14562bb8a1b0bee 0x31ca3d8c5751419))) (q (q (w 0x19643604c738252 0x24e0048092991f 0x7ca648c2750019 0x9140f94c938486) (w 0x13c264ac5eb0bca 0x14ac0174c978a3e 0x12ec1ca45298a52 0x69a295c4b3096e)) (q (w 0x32662d485a50492 0x814079870b135d 0xa0414284450236 0xa5c14d8be5036e) (w 0x1bd43ad8aaf0b32 0x1efc3e4896d0eba 0x6242ba816d0b1e 0x3fc639411b854a))))) (q (q (q (q (w 0x24fc1fa84ea8deb 0x249c2f3475b805e 0x26be2848a0a8f93 0x2bde03c82c715ed) (w 0x2f96110821f0525 0x326e216842f096d 0x32762a885530079 0x309264fc21d02fd)) (q (w 0x147c0174c258aee 0x8341404ca18a46 0x632651c16f12d2 0xc220c6c48b091a) (w 0x13dc4704ca5841a 0x1c462948e191d6 0x324e1798c92994f 0x280e35a89a71405))) (q (q (w 0xba654c12d0079 0xc5e18b8cab862a 0xc46188830f005d 0xf2656c57d1229) (w 0x1b2c46a41ef83de 0x32c60d688d0995f 0x1c2c48d8c351811 0x106435b89a70a8e)) (q (w 0x261440c8801132e 0x1c2c6044c358ffe 0x297e196841914be 0x30d452f862f04a1) (w 0x1ffc4cb89851032 0x1b6c46742519002 0x169c5a885a894bf 0x30262f888d296a3)))) (q (q (q (w 0x1bbe31986ef144d 0x271c3fcc98b0ff1 0x1304161869a9317 0xfe40174c358b82) (w 0x13b427580d31967 0x259618d8964996b 0x1a06340867b0445 0x325d0c6371741)) (q (w 0x32e61368cb784d6 0x12fe25f85290965 0xf02225c44b0759 0x32521dec3bd08e2) (w 0x1ccc38144718802 0x1944327803c8e67 0xd0419f803c9977 0x32fe22783de997b))) (q (q (w 0x254622d813312a1 0x742660c0910541 0xe9c4884cc384ba 0x29c25749118b72) (w 0x21ac0404cc5896e 0xbfc5674cc7896a 0x332650083e0959f 0xa4a665c6fb0025)) (q (w 0x5d46414ccd82f2 0xf8420e83769907 0x12244664ccf871a 0x25c64b8828299a3) (w 0x13c2669c4b700ae 0x76266ac9d91536 0x28da66bc2650b66 0x15f45da4cd98c02)))))) (q (q (q (q (q (w 0x336e4ba8aae976b 0x1c262f885770e11 0x1460948051012d 0x1d6266ec41315a9) (w 0x1a2c46b4cdf84d2 0x234a671c80119c3 0x26ac672c8d51432 0x23fa674cce319cf)) (q (w 0x22ae482890d1156 0x3382675c577184d 0x162c670c7c5100e 0x33be582859099db) (w 0x242a678c3130d59 0x201c34588fd0eae 0x33ce3df87c5130a 0x1adc67ac9cb0b15))) (q (q (w 0x33de48388fb0aee 0x21644818b3910e5 0x33cc6724cf991f6 0x23fc37788f699f7) (w 0x1bbc47d4cfd921a 0x21da67fc90711e6 0x23dc42e888d0236 0x2c343e58aa08237)) (q (w 0x23bc45c890111f2 0x1f2c67a896e8f97 0x236454f8b0511aa 0x340634588f499eb) (w 0x2434345894b1619 0x272c4a4494b9216 0x23f447a8909179a 0x23f458489089a07)))) (q (q (q (w 0x340a683c68b1a0b 0x5b442b4d0993d2 0x2a7c2c7894910e2 0x1ada686c7c31a17) (w 0x46c46d8d0d1042 0x252a686c33704d2 0x28042784d099a12 0x344606d84f09a1f)) (q (w 0x1c00583990056 0x344e13a80391402 0x235c4408b2910d1 0x5742d64b29919e) (w 0x345e50c88fe9a2b 0x162a685c9ab1a15 0x345c4824d19960a 0x26ac68ccd191a2f))) (q (q (w 0x12ca671cce31a37 0x5846134d1d87a6 0xac06d89d89a3f 0x9d40058007072a) (w 0x22c4514d218072 0x349607d80da9a47 0x229444d81ad113d 0x34a66918d278116)) (q (w 0x1c4ec8d250965 0x344c69083d30072 0x1c6884d1384ea 0x4cc09584ee9a23) (w 0x242a688cd111a43 0x261440386b70d1a 0x242a695c7bf0f8a 0x5846138d039a06))))) (q (q (q (q (w 0x272435b4d2d953e 0x28040158d109393 0x21d2688c00b0732 0x90c2f34d2f80ba) (w 0x18a44684d318496 0x34d635a88d51a67 0x34de0458b351141 0x6243df896d09ad)) (q (w 0x2404483888f161a 0x135e42f890d11f2 0x35c69cc3390079 0x33ac4854d3b89de) (w 0x17c44824d3d9202 0x346269fcb0511fe 0x346635b88210f86 0x34e26a0ca9f09ae))) (q (q (w 0x344c5008d3b0266 0xd3401e4d119a22 0x350e68e83949a77 0x335406d8d250056) (w 0xdc688800b000e 0x443c54d119a62 0x272469e478b88d6 0x34f61548bfc9393)) (q (w 0x35164808907111e 0x351e099812b09d9 0x344c6a38d110079 0x35260bb82229a23) (w 0x34446898d471a71 0xf141b883969a23 0xf44212839a9a27 0xe6c00487fc9a73)))) (q (q (q (w 0x2c3448647fd872e 0x352e69681d0961b 0x23ba6a6c1ad1205 0x243447c8b131412) (w 0x1a8a504c8cb1172 0x24e44824b05960a 0x32c446a4b1391fe 0x34645044cb191b2)) (q (w 0x1b6c2ad4a09953e 0xdc01d86bf1a33 0x1a2c68d88009a9f 0x35460268d249a37) (w 0x35164858d4510f1 0x91c1258d130b59 0x354c6a585c49aa7 0x91c193837906a6))) (q (q (w 0xdc3fe83d7047a 0x35062e08d4086a7 0xd1419f83530b6a 0x14f419383791a9e) (w 0x280427887fd09d6 0x28644834353806e 0x242c4f98d4b9202 0x23f449c89029a9f)) (q (w 0x20843e189a90d16 0x2a7c49ccd4f0d6e 0xd1436a855a9a9f 0xec01b84eb06a6) (w 0x26bc47543539402 0x1a2c46388fd1212 0x208440f89a9132e 0x14f42a5894b0d6e)))))))) (q (q (q (q (q (q (q (w 0x23bc2bb8c4a935f 0x240445c890d120e 0x248c01e4c4b9196 0x349a6a9ca011247) (w 0x16d42e088d904ce 0x13ac2a589af0b76 0xd3c68787fd007a 0x348419383791aa6)) (q (w 0x34844914d279402 0x1c2444f49239402 0x24e40458685113a 0x16e46a74939864e) (w 0x1b4449cc3271272 0x13ac29e86d304ce 0xd3c68787fd0daa 0xde41a98d271246))) (q (q (w 0x34121a9ca011a42 0x1adc41089a90d1a 0xd4a3fecd2b161a 0x28042754d058672) (w 0x13ac4d7803c9a1f 0x2804690832706f2 0x14f46864d279246 0xde42de85af09d6)) (q (w 0x248c16c8a01064e 0x34361a98d051a4e 0x13c4695c0d90019 0x354e2db8ba29a9f) (w 0x116c6a98d411411 0x14f419b803d0a96 0x248c6938d0d1a1e 0x344c688832706f2)))) (q (q (q (w 0x34141a98a011a42 0x34160be82229247 0x248c35682e909e1 0x350a1a9ca0106a6) (w 0x3544275841f06e6 0xd4c491ccd50256 0x31fe2a88c7e9a1b 0x343666a812b1a1a)) (q (w 0x343e47f863311ed 0x212443185f71671 0x22c44e88a31142 0x35061b883ac9a4f) (w 0x350e01d8a9b09d5 0x35562598d5119a9 0x35026abc2a30ff9 0x12f46aa4d59878a))) (q (q (w 0x1f0c4d48d069ab7 0x341e4a586b71042 0x34226aec53d0b5e 0x248c29e8d5d0dae) (w 0x34341a9832706f2 0x27260b089c89247 0x21d2684c54b0079 0x23f44848903159e)) (q (w 0xdcc5cb4acf9142 0x1e2c5864b9789d6 0x22e4421890710be 0x31ec431478b91de) (w 0x35526afc08b1abb 0x99c6af4d559a8e 0x1adc41087c30b22 0x33d23c5cd3f0f16))))) (q (q (q (q (w 0x341c262878b0b6e 0xc9c1bc8d5507a6 0x2e5c6848b970a7a 0x241a3c5cd47067e) (w 0x156a3e5c90d0f96 0x1e2c1a78b978076 0x33cc6a54d099a8e 0x5e41c8802e99e7)) (q (w 0x1dc03f81d1001a 0x355660984b3003a 0x33bc582827d1919 0x265c41087c30ffa) (w 0x323645586b7103e 0x33cc646856f1aa9 0x34fc67b85cb1aae 0x3512677c3790a7a))) (q (q (w 0xe3c0068967191a 0xde467b8cef07a6 0x34246ad853d1a7e 0xd3c123823d1a86) (w 0xc9c68689230f16 0x30a41a98d471a22 0x1e2e1b9800c86a7 0xc9c491c3791a0d)) (q (w 0x248e29e892292cf 0xd4e1a982f119a9 0x30a644e85f3113d 0x21a2525ca4b145d) (w 0x213a646c89502a6 0x21da1bdc88106f6 0x228c486885d00ba 0x196032887880bb)))) (q (q (q (w 0x22844858d2f10b5 0x226c605884899df 0x23dc5ad885c9817 0x306a5adc8ff111a) (w 0x13aa229c03d08a6 0x1792679c9410f16 0x2c6c2754cf78496 0x28046908cf7007a)) (q (w 0x24246a688f49a0f 0x34c41a94d099216 0xdb46a88d1c9a1b 0x1792697c4eb09da) (w 0xe3c00642318462 0x354468e82309a87 0x34bc01e89d908b6 0x34441a98d071a8e))) (q (q (w 0xffc01e42319a1a 0x244c0064d0789d6 0x16d43314d458496 0x116c01e4d4d8b76) (w 0x13ac6a285e51aab 0x34445008d211836 0x32690c23106a6 0x34446a2cc2f1282)) (q (w 0x17926abc23106a6 0x34446a1836d12a2 0x355c686845306a6 0x8c66908d470462) (w 0xd4e07f812b01b5 0x26ac4cb86a11625 0x31fe0998c7e88a7 0x3436004835309e6)))))) (q (q (q (q (q (w 0x34fc503ca9f140d 0x34861a984f29a23 0x28044fb8d438012 0x156a6adc2311aaf) (w 0x15b601d81330ada 0x16d4688cd1111b1 0x15b401e89af0b76 0xde46868d5b0266)) (q (w 0x27dc50084f5064e 0x3436118842b0736 0xc9c18f89c90445 0x16b454f823d0486) (w 0x24fc29e824b048e 0x1b4c13389389393 0x14f428d89c9069e 0x13cc36886bf0266))) (q (q (w 0xe6c00483531a1a 0xde45008d1313ee 0x240a1a9c2310856 0x13ca35fc909183e) (w 0x24e601c812b1536 0x34545d149c9807a 0x114e69f84529a1b 0x3432689c6bf13d6)) (q (w 0x344c54f86570b72 0x1b2427a83430d96 0xe541e283451392 0x8c4290842b06f2) (w 0xdcc69049c986a6 0x272611889c90012 0x2c1a686c5ad153d 0x31fc4e44d2193e6)))) (q (q (q (w 0x31fe01d834e9393 0x340c1a88d1f0d01 0x34341938d130b62 0x343612182470496) (w 0x5dc68fc26d0019 0x90c1a882231a52 0x16ec2e085b5047a 0x13d41bc83951a1a)) (q (w 0x13e44e48ca10a42 0x8c41a985170856 0x356e50388d89a1b 0xec54d8d431a19) (w 0x6842d64d0d8462 0xdb46a183949abf 0x35861188d438856 0x34345d28939069d))) (q (q (w 0xd4c6b0838f1392 0xa4c0bb800c9a1b 0xd4c290896682ef 0x343429e89c90462) (w 0xa742d68cf492cf 0xe3c5d2429d86f2 0x116c1a786d7053a 0x4cc4b3855b0076)) (q (w 0x14844e48d0d0a7a 0x10ac27c83530a2e 0x1fcc01e429d8462 0xd4c329803c86a7) (w 0x10ac27c8347068a 0x8c414e8d4307a2 0x259e698834e86a7 0x32e44e4c08b1129))))) (q (q (q (q (w 0xf267ac5170b7e 0x2722578c1eb15e2 0x2e3433185b904d6 0x34d44e789069a1b) (w 0x1ffc4c28801132e 0x15d435f4d6191b2 0x35843458d6391ea 0x35842dc89c89ac3)) (q (w 0xdc686800d04da 0x13d419389670072 0x343628b85211942 0x2e34006826d1a51) (w 0x259c01c80371a9a 0x2e9468685c10b6a 0x32841c7835319ea 0x350c6ab85170a42))) (q (q (w 0xd4e14e823106f2 0x4cc4b3c5510079 0x33d45d2834e99eb 0xd4c2718cf70266) (w 0x244a67ac29d0462 0x138c67b8cf51aaa 0x8c414e83530266 0x2b3c30d8aa0853b)) (q (w 0x23ac45a88f51206 0x31fa1a9c8fd1212 0x1ad4485461b8072 0x203c4d489850d16) (w 0x29dc4384c7f902a 0x219a67aca6f10e6 0x33de44988cb02a6 0x30a667a8c290d41)))) (q (q (q (w 0x229267ac51d005d 0x267c01e4d0d8116 0x9b4041499f9516 0x99c4e44d438526) (w 0x179422d86629a9b 0x323446d4d5789c6 0xbbc17382229ac3 0x17ac1ff866285cf)) (q (w 0x359669881ed0bce 0x20026b3c9f70461 0x194c3f94d0b9a16 0xcf414e47f38aa2) (w 0x35ae13a817c9ad3 0x342e6818d0b1669 0x342c0f68af11a09 0x98c13482d90236))) (q (q (w 0xce419d8337061e 0xc9c1bc83950b62 0x35a4650829d0856 0xcde1188d670a42) (w 0x235249cc1331271 0x2bb401e4cfb99f6 0xc9c1bc85c519f6 0xa7419d8339066e)) (q (w 0x16fc1ca43379ad2 0x241c538890c99f7 0xcdc67d86dc94e3 0x145c6b485210856) (w 0x117219bc2311ace 0xd3401e85510c96 0x15b401e464b8696 0x15b60998327135e))))))) (q (q (q (q (q (q (w 0x15b46988ae71225 0x192c11883790266 0xcdc1b983711a72 0x117401e456d853a) (w 0x24c46968680935f 0x147417982e9005e 0xde42b68c6b09e6 0xdc469c864b064e)) (q (w 0x16c414e833706e6 0x1b4c118842b0736 0x15b60f685ea85d3 0x248c325c2f109e5) (w 0xdcc14e8327067a 0xcdc17482310a42 0x8c41748ca10ada 0xba619b8373053a))) (q (q (w 0x23ea4b3c34b12cd 0x1fb433689051416 0x162c3e289ab102e 0x23f42bb86be95cf) (w 0x34161bc8ce88d7f 0x4cc6aa42e985d2 0x34c448982f309e6 0xba4179c3730bd6)) (q (w 0x88a174c29d066e 0xe5211ec243047a 0x9a46b543378b76 0x46e503811a9a17) (w 0x207c69a8a071219 0x2a7c69f832708a6 0x34b41a4811a9a5b 0x17042da8d3f04d2)))) (q (q (q (w 0xde41cc83950a42 0xcdc14e82d909ea 0x46e118842b05d2 0x35921a4c9d10019) (w 0xe5465085b5067a 0xba419b829d0732 0x46e08d82310856 0x281c22987cd16b5)) (q (w 0x1b4426b8d3f153e 0x16d419e84f504de 0xde41cd85bb0b82 0xbcc17482310856) (w 0xb9a4e8c29d0236 0x2744650829d04c6 0xba42de8d0b0462 0x116c32542e7853a))) (q (q (w 0xf46ad826f1aa6 0x14841738d3f0672 0x8c427a837913a2 0xdc41b9800b05d2) (w 0xa7408d82f31272 0x23cc31988fa8237 0x18a431388f08463 0x1a2c47e42318462)) (q (w 0xb9e01c8a9a853b 0x27da174c4eb1a5e 0x14844fb42f38a2e 0x192e0b688768b7b) (w 0x228444583291a05 0x274621584ea9273 0x2c1a503c36d072a 0x2272591c8871646))))) (q (q (q (q (w 0x2b6c2ed4d039612 0x4745ef89a70606 0x34b61948aa51242 0x2482698cb231a06) (w 0x23dc47f888d0c66 0xca41bd4d559146 0x1d746058b5b1646 0x201c3ff89ab128a)) (q (w 0x2d6e414868b1002 0x210c3e282af12e5 0x25ce485888f161a 0x1da44c2875d1a61) (w 0x20a440087ff132e 0x2c2447e4c0b8d16 0xaac6964c0b9816 0x228442d888b107e))) (q (q (w 0x1d9c40388170d16 0x1efc3e289850eba 0xaae4b988d91816 0x243458689171415) (w 0x2d6c49c483f9202 0x3041368b8e9273 0x349c49c82c712e7 0xba427a84ad107e)) (q (w 0xf4c1bc8c6b174a 0x16fc36d8a0707ae 0x24e63658a070b62 0x2c3659183291a05) (w 0x2c8e45183291119 0x343c5adc94911a5 0x1ffc4d589850d66 0x2e3e46b868b1002)))) (q (q (q (w 0x26146aa8b0d0d6d 0x302e40087ff1356 0x325c681c055161d 0xdb41ca83970056) (w 0x355615d8d269a63 0x252c6058cb91a6d 0x34c42d885bf174a 0x24e429e86cb06f2)) (q (w 0x20044d58b0c9273 0x1ff63fe868d1646 0x17dc58189cb160d 0x228447e89091116) (w 0x1b4c36d89389397 0x2c360968d509273 0x32605c32910fd 0x196c0268d31971a))) (q (q (w 0x19042f24d3789da 0x13c26adc36d0b92 0x326b2c4eb161a 0xba6b3c02f00ea) (w 0x33c06a8d319a62 0x35ae50085e49ad3 0x34626b6c1ef0bcd 0x34bc2598d6507fe)) (q (w 0x356c1e986cb1ad6 0x346649c8ae91272 0x7ca6b5c2ff05c5 0x15bc6b7c5e9172e) (w 0x2c3c259800715d2 0xe5c50384f11aca 0x16fc015802d083e 0x1b2c49c8d1919f6)))))) (q (q (q (q (q (w 0x226c1598978883f 0x22844248d5d10c6 0x1dc69849798116 0x12cc2a7897900fe) (w 0x1b2c1bc8d6909da 0xf4c1fc8cfb1402 0x107c04d836d0b62 0x35240064d199272)) (q (w 0x1fc03b8965005e 0x178c36d89790966 0xf4c2d88d190cf2 0xfe4500836d19f6) (w 0x24e41bc841f0136 0x2e3468f441f8d96 0x33ec2d8867712f2 0x27dc65082f3072a))) (q (q (w 0xde4365841f0856 0x115454d441f9272 0x335458684b28cf3 0x2a7c67642e985d2) (w 0x25e662d886c9273 0x16b2676c41f1a09 0x316a67dc659033e 0x2a7c6714d19922e)) (q (w 0x26c0f78c949a63 0xe64500802d0bd6 0x25fa6a4caed13ee 0x218c63a85910566) (w 0x22c67788491aba 0x2bd42f3405d80ba 0x2bb42a986bb17d6 0x17665c805c92ff)))) (q (q (q (w 0x1744bfc97f0ee5 0xde42e585c5078a 0x176676841f0236 0x179464b86511951) (w 0x35241b68395140e 0x1d6257ac5b915da 0x4a40908cb9182a 0x305630088f297d7)) (q (w 0xf5c2598beb1a5d 0x107c2e183d318d6 0x33b4276805d15ea 0x23cc15f886e97d7) (w 0x30ac1114ca99136 0x97c0af817302ba 0x16442ba8c1482bb 0x15d447b415f984e))) (q (q (w 0x20044d5815f184e 0xd7c0e881610d16 0x14c02a81a9026a 0x5744cf800d174a) (w 0x97c36086551ac6 0x19540f485e682bf 0x227c537887286bf 0x20044cb8a11182b)) (q (w 0x57c6504c2b8d16 0xde45f584f50a46 0x170c63583d70236 0x107c676805d15ea) (w 0x34dc01b866282bf 0x13ac1ff84b31a5e 0x30ae61588d897d7 0x2fac27a8cb91a12))))) (q (q (q (q (w 0x170c635839307a6 0x33b402e8af502be 0x2a2c278415f883e 0x27dc1cc8a010056) (w 0x35b40064cef8aa6 0x1d603a803d0caa 0xbc1afc35f0079 0x1954596407580ea)) (q (w 0x154c03a84b2965b 0xf443f98cef0726 0x170c1e9815f078a 0x107c676805d15ea) (w 0x1d41af8ca080eb 0x154c1e887f319de 0x107c2e183c502be 0x176676805d15ea))) (q (q (w 0x35ba03ac6550079 0x26c58780071602 0x2804015802d09e2 0x29c20afc9f70732) (w 0x2614359816382c6 0xd7e40087ff1356 0x22124fbc14515d5 0x227a538c89b1606)) (q (w 0x29c431488891606 0x107c02e86dc99df 0x15cc0908d2e80bb 0x13b41e983d11402) (w 0xbcc2a68a0709d6 0xaa415a882c9a6f 0x13ac6978a009ac7 0x16b26b7c05d05e6)))) (q (q (w 0xf432885e70482 0x1746b7854b1ab2 0x9142f54d7199da 0x7a46b34d738bca) (w 0x35cc1fc8d6d0bce 0x40408283629aeb 0x5cc027800c9aef 0xa8c0e88d77005e)) (q (w 0x92411f835f0d1a 0x34242598d750c46 0x280401e8d7307f2 0xf417983791ae6) (w 0x170c2e283d307ae 0x35bc29e854b1ae2 0x33b402e8d370236 0x35f883e)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(19,224855228514332),(26,222656339492894),(40,12215083159),(45,462804125553516762099777406969906507005977),(46,5111781309714927044379253524676794),(47,56494644232607026623507984249256165406),(50,9372026982009962094644),(58,1148549312391266462),(67,11437553313642614874137),(69,1144037462735388731),(73,107212988154007),(77,120960977551519),(78,1080956277935153192),(79,1342130966160039973),(98,544982288182976537),(99,14056842373115293614154),(114,1342132618984276011),(132,130306960498860),(137,210015244001311),(138,1270064574820999191),(141,1062977619862528191),(142,14094708658021329199135),(145,534845714274290528294783828104),(156,58488567395540523664531307707026997273),(158,4685936919366223913033),(169,1080956278068961333),(171,102266259726501),(173,102266125508775),(174,1062944631157973128),(175,2832521350502626051331963598869019732754317498),(177,107603770026730503929839684),(187,58639839055843078614188178),(198,31132976175410885589000222),(199,986402131136774339),(210,1071983718196240559),(214,69827377897575),(215,13577312605487772573765),(218,3542202753600092225566),(220,12765570287955625025562),(221,752757008528485587979675664392),(239,67103500542409780936212632),(247,1058459173606678686),(256,1459212463790161989),(277,10920972421984172711972),(280,1080992568865448047),(282,13135613054937746448420),(286,8707723493685574607012),(296,13909417057456738754619),(319,544966344794513428),(332,104576178997238185388007450),(334,206724830937194),(341,345768760504157697594550877792038726172698),(344,1720444883556851791),(351,1711436585461309493),(366,911215751445790204091615789096),(371,128656485163167),(372,579426366432104320314365223098),(377,1013431426891686082),(386,1711436585461260333),(388,2804179850670448672796),(392,13691756731),(395,139101912670395),(399,16980213949),(400,139104127639741),(401,139101912670389),(402,138554371817629),(410,594280738954618916048625680437),(411,9187564044324349452482),(420,8191340768109130113186),(425,41875712499088505114676239262020960376),(431,5111781309714927021849160558526622),(438,13624737989),(445,11438017253681050140728),(446,195717969240100),(447,8855473082259450224692),(449,12544348966810664149065),(475,27985068067),(478,831994842449487004186045874184),(501,37783101313559912447180873),(502,12175256455500821782597),(517,1711436585125912645),(519,7343049350197241128486661276581930),(524,1711436585461309485),(527,614091105974093059671572627642),(540,1657386792527847503),(544,68623971425746554798507030023783464990),(548,123159329726664),(549,114912388505794),(553,126039814934830801083924548),(560,58488567355925535639224927048329166878),(562,116556621946973),(563,28714792440736857998065692),(568,71335294313373298058428578),(583,218259165700130),(586,1878054926925078597),(588,107605761522903003450220580),(589,93090719587568061665157156),(607,1013427025690697876),(619,5152356033651507408373378666446916),(636,128106796474565),(650,63145550652076956963610429326950514761),(660,123709890928812),(661,8302025742198999892116),(662,139103322218668),(663,139103053717676),(666,1135030266232520916),(667,1144046262788374758),(676,59153221953302242246668974616507392028),(682,139653010940122),(684,1144037465621381295),(688,126951526295940548000292908),(691,178675740147740),(694,1062978718233223341),(704,986394981894955163),(705,1878069770264944722),(734,1139532216458059970),(743,7139648369265717935296104966094872),(744,11363464596172608577555),(749,2878034374362090684444),(762,13577312605488443662409),(766,1711436584052023325),(767,7707630123940640769769795096002590),(772,1711436584387567645),(780,138554573168874),(781,1144028117624897718),(804,132507192058014),(805,1135006070465699877),(813,112161730027669),(814,195720250826797),(820,14316384837784073674811),(823,1769969082939154453),(828,131407344656581),(832,8892380085606885441700),(835,28253634642),(840,128654940856372),(863,76171477301774759427276868),(879,26106159122),(880,66527702040644),(881,216058464321554),(882,26374594578),(883,218257487577106),(884,220457182003228),(885,224855362748446),(886,229256563884124),(887,572015983461122086),(888,3481897),(889,4464526443738177118233),(890,121508518387863),(891,208915598319661),(894,3350793),(895,213310356422684),(896,3416427),(897,217708402933788),(898,220457316237342),(899,222656205258780),(900,62129588289604),(901,213860246470686),(902,3088747),(903,217708537167902),(904,3137883),(905,9187518980837935972488),(906,8892186430823445373088),(907,1765463285496799278),(908,92367097372725),(910,3252503),(911,3136257270044453732370),(912,2039932),(913,3514649),(914,3219739),(916,139104060408012),(917,990909029164490907),(918,29017208394613598349262876),(919,25692736060538478311809058),(920,3219749),(921,161083554103324),(923,3252519),(926,28110329485885850555613224),(927,1724940787072729136),(928,12101573072443377524744),(929,3186987),(930,3219755),(935,1841999188716781608),(936,1058466322579734674),(937,3416373),(938,235236717609276733838900707365),(939,1720444884228071486),(940,98966449619093),(941,9335052420823920246940),(942,3383607),(947,3383611),(948,3416379),(950,3383643),(952,4575134837390646280220),(953,1148547113099706558),(955,1603350193733214249),(956,3416411),(958,3219781),(959,3252549),(961,1751943140833026114),(963,3252551),(965,111613651992722),(966,1720503709039730782),(967,3481929),(968,3187019),(969,3219787),(970,3318091),(976,544986138151632969),(977,3449173),(978,25703686200),(979,14093884491596093153335),(980,27985199186),(981,3219821),(983,1603343596932210761),(984,1603340847884705865),(985,100617059377302),(986,130857655943341),(989,3514721),(990,1058466322244468931),(992,544994935116857380),(993,3449189),(994,3481957),(996,1139541563380416668),(997,5152356033651507408396470558113860),(999,69827109437534),(1000,91817341993063),(1001,3383659),(1002,14351972256198548873282),(1004,3481963),(1006,1121523314298650777),(1009,37480832969676653955743772),(1010,3187055),(1011,1121523315104096440),(1013,1342104577746755623),(1015,68010268698602297355395227),(1016,3481969),(1017,9408897943914786971846),(1018,27716763730),(1019,8781708647608557986005),(1020,13171538251021392715817),(1021,9298240007917838893258),(1022,345768760504157697594550693127412781711416),(1025,3088737),(1026,4612194957624632320041),(1029,74962256325246108887744678),(1030,76171182144862936817508547),(1032,1720444884227596335),(1033,762626076966171254961583095862),(1036,1720444884227678255),(1037,38387564232380472663433271),(1038,37782510954696409239478325),(1043,4464621033075992297528),(1044,819747501359702073),(1055,9372081025201866506308),(1064,1607854893543809118),(1077,118761551593629),(1099,76170591758970140204040388),(1109,76776087785534663959494724),(1134,1008926177526521949),(1136,9150593986731289845845),(1159,972894630655205529),(1160,1040442027928903849),(1161,1071986469458452675),(1162,66527030820920),(1163,3121509),(1164,187475122028636),(1165,215509513912350),(1166,209464213651524),(1167,1008922878186094661),(1168,1720444884026351671),(1169,76776087821563467623079998),(1170,1148547112361484495),(1171,139104127639708),(1172,3137657),(1173,126457663250629),(1174,3136320333084090449948),(1175,25692477869176789232009237),(1176,1062978719374139562),(1177,990912328102273181),(1178,2804125800877313556508),(1179,216059135492124),(1180,1117021365884256324),(1181,13020651682),(1182,1589435),(1183,139103053766828),(1184,999920078253678739),(1185,1387190602604912676),(1186,3481959),(1187,8264952076524132671509),(1188,1603407919570575428),(1189,9372081032905695936580),(1190,1067474072664383642),(1191,130305752391836),(1192,16040845503),(1193,3121515),(1194,1630371791967707210),(1195,122060556427291),(1196,1121523314097201315),(1197,1630365194897940522),(1198,131404995608734),(1199,1148549312122773662),(1200,131404995747998),(1201,2711877),(1202,13691756725),(1203,9408843900718117511326),(1204,195720318345252),(1205,1603335349118509092),(1206,3383655),(1207,14094366441079263076446),(1208,544968544019193876),(1209,65288783480763748801740936),(1210,24093073464),(1211,67405731997307390244651154),(1212,114856217815451453128179771),(1213,1711436584387829820),(1214,3088753),(1215,77077728922108321519419582),(1216,3088743),(1217,544996034964373574),(1218,3383679),(1219,3137913),(1220,4686017992406457630776),(1221,37783101309035419548426281),(1222,1121523315305259177),(1223,3416405),(1224,1013431976647631002),(1225,544968543952085028),(1226,1720444883154198590),(1227,3416445),(1228,3121529),(1229,594281344819634415148780257416),(1230,990910679573176515),(1231,71032583243118775708663964),(1232,227057674731582),(1233,1603350194404778020),(1234,1585320401457225760),(1235,210015244378174),(1236,3449209),(1237,3416421),(1238,572023680512278584),(1239,71939277558298949392384158),(1240,210015244394575),(1241,11363613216609780801565),(1242,7261637491075828389910521844654178),(1243,1896075923175522374),(1244,113262516822174),(1245,69827109437502),(1246,1071984270166646953),(1247,1612358493171146790),(1248,196819494158374),(1249,196819964190790),(1250,1612358493171146822),(1251,1603343596931948585),(1252,1144037463138140328),(1253,5111781309108729951427243186831428),(1254,1720444883556876367),(1255,208915598811228),(1256,999919527558463685),(1257,12987016787982039982112),(1258,11585118262331840045082),(1259,2039920),(1260,120960977592474),(1261,230905831325788),(1262,3137917),(1263,210564866211932),(1264,544986138151632964),(1265,945879890288338208386951086135),(1266,8302007703607811686536),(1267,3448953),(1268,69827109306430),(1269,3407993),(1270,3121273),(1271,544982289659494420),(1272,8560118007651766665352),(1273,2924665),(1274,8781695141206379839646),(1275,65289410679062857379946644),(1276,1071984270166581411),(1277,70126220762173494508462216),(1278,8560329682332281020552),(1279,38388006954229444257472567),(1280,14228742341),(1281,945824577541351404649922805790),(1282,68727597793372),(1283,999919527222878402),(1284,345768760341898434065071254848346331316286),(1285,208915598762076),(1286,1603340847549161545),(1287,12544200348022960726041),(1288,68727597834332),(1289,206716306628633),(1290,1071983718397690025),(1291,11363460092572981239833),(1292,195720653922372),(1293,208915598762044),(1294,195720251088973),(1295,13624737991),(1296,1711436585126076501),(1297,120960977551455),(1298,1603350193397932105),(1299,1612358492768493606),(1300,13577312604388260913200),(1301,13577312605488510935113),(1302,196271215042620),(1303,1612358492768493638),(1304,38387564223372724861124644),(1305,70730351788226115544768659),(1306,195720318378020),(1307,66527702040612),(1308,12986944728737794744345),(1309,544989436686442532),(1310,1139532766214004938),(1311,1720444884228071518),(1312,8892393620597372223599),(1313,1531274456948449353),(1314,3137784),(1315,7969930299079092404295),(1316,208919893876828),(1317,1724948483452756038),(1318,12987016787982040137801),(1319,13208364209366475661353),(1320,11363577186163292930073),(1321,4464621025928227291209),(1322,195728975347780),(1323,7969930299079226622021),(1324,71032915230477703850606754),(1325,126038486647585534447624233),(1326,1612350796187099206),(1327,1974368),(1328,572023680713678942),(1329,563016481123303480),(1330,4686036005155968368732),(1331,4686036005156035477596),(1332,628946084214071732560241180846),(1333,7464382347161512546255984665657381),(1334,563016481458847800),(1335,1711436584052023349),(1336,115460902113240587350884446),(1337,8707921670763829551291),(1338,195726291075170),(1339,1711436585461702748),(1340,195724143509572),(1341,572023680311025758),(1342,2877899259225504448536),(1343,28254863416),(1344,1585355586030780508),(1345,121504424468593),(1346,1477227412391010374),(1347,7010609521507941220505),(1348,129758144053359),(1349,102265185861787),(1350,1657393389933281360),(1351,1891580569482674205),(1352,4612194985665668808784),(1353,208923115102300),(1354,1603343596327903268),(1355,195724143591527),(1356,140203706269883),(1357,128656686538949),(1358,563009333626634322),(1359,15705358435),(1360,111225787599529900138831945),(1361,131957302050973),(1362,11585127268431583174682),(1363,107606351922296704683540516),(1364,167680758104094),(1365,4612194985665668710460),(1366,1711436584387780668),(1367,196819964190758),(1368,1121515067961442473),(1369,1630397080936497259),(1370,123156108107928),(1371,572023680512303195),(1372,8670825501939333439642),(1373,1720444883825385566),(1374,1711436585126076507),(1375,13577312606038266601520),(1376,60755311598650549368701076),(1377,12080996517),(1378,1053958868621434964),(1379,767545796013791509567739592732),(1380,8458074322377181040176914260992044),(1381,1711436585126076493),(1382,8855491124149307170868),(1383,940910601334190783687191593080),(1384,1878060424416108612),(1385,13135613063733839470612),(1386,29017651170518961221894172),(1387,1720444883153936415),(1388,1720444883153903647),(1389,1396176911138742319),(1390,1860056472676556894),(1391,1711436584051974173),(1392,1711436584387518493),(1393,1004406083547381919),(1394,132507057873052),(1395,5111761502065297146961323725717552),(1396,132507192090782),(1397,65289410679062857581273236),(1398,1062978720179642575),(1399,544994935116832809),(1400,71335294313361752313847966),(1401,65289410679062857581273238),(1402,4787230568708710723491590441484457),(1403,6936791017816621031577),(1404,122607761547410),(1405,65289853509024612403929224),(1406,122605748281490),(1407,132506923638986),(1408,9372026984762097533151),(1409,1720444882952609847),(1410,1711499815500619836),(1411,195720318378052),(1412,195721459228740),(1413,14020507397294648033377),(1414,122608030015637),(1415,1004404981955256466),(1416,115461271264294843655635003),(1417,107603696185707707914534980),(1418,126458804101314),(1419,1080987070838218952),(1420,8781708636061336715426),(1421,1058468521871622306),(1422,1071983718196175011),(1423,1008928922883293336),(1424,89464975092337560468619289),(1425,9297996782744386895935),(1426,34155733437280435375947804),(1427,279803768318201326599965736985),(1428,74961665777206127328141371),(1429,8560293671679284551816),(1430,9408902456310104449197),(1431,139653010899039),(1432,1720475121737252923),(1433,819754099503210553),(1434,1693453527530406009),(1435,544994935720837156),(1436,544994935720812585),(1437,58492846981491014014633025383424040985),(1438,1884259),(1439,126458065084500),(1440,1531274456545771597),(1441,1531277205324841037),(1442,136903762026520),(1443,6287821823397080316826902111387666),(1444,25390246315180194898550802),(1445,1071986469458370735),(1446,38386272807148185243189276),(1447,1008921229187940551),(1448,1044962120566325414),(1449,11437553315291949621270),(1450,14094708658021329199151),(1451,181974275031068),(1452,8855491107651666583633),(1453,1603410125640409156),(1454,68727597793340),(1455,12987070831177568460873),(1456,12986944728738533318729),(1457,1630365194897940554),(1458,229255355785283),(1459,111225861386506745001287753),(1460,4686017981958144327735),(1461,8781690615065019236521),(1462,76775645059173299799933110),(1463,12986944728738130665545),(1464,213860716535842),(1465,1720444884227989583),(1466,8120975442),(1467,1769967986112372780),(1468,8855473106448706035808),(1469,14093884491596361588791),(1470,128657827389637),(1471,1603340845535633449),(1472,1148538865957027999),(1473,563016481458888789),(1474,1657386792662081613),(1475,1711436585125978189),(1476,8855473099851636269140),(1477,11363577187812761837597),(1478,1071986469458256035),(1479,76171477274750963109576772),(1480,1917027),(1481,1603340846676647972),(1482,14094897809208430526543),(1483,1144037465621127326),(1484,229253677883459),(1485,164712784203381060304669810682378391371804),(1486,6896259451301740873991538648252436),(1487,14021128846211247677481),(1488,1751970081485447198),(1489,71939609554645283163668642),(1490,1589431),(1491,216059739791394),(1492,1630372891680661546),(1493,8855491120847215517792),(1494,181974409265182),(1495,3136320334183736295454),(1496,119855156830301),(1497,28714607950778122765615122),(1498,508965588677836870),(1499,1531274456545533971),(1500,115457101678586854822494238),(1501,1121523315305283753),(1502,90069069184355891866329122),(1503,13208364209366475989071),(1504,1531292598890307604),(1505,1148550411768807614),(1506,1062978719642673354),(1507,8707921669664318021834),(1508,1085497268340744399),(1509,14757800599428658323474),(1510,1720444883825385534),(1511,5152356036069322127097291221696672),(1512,520009945263184042463282894520155323465752),(1513,75263602169766953224446100),(1514,1085498367583641769),(1515,208915598368813),(1516,63478344985927296229721284363619360796),(1517,1062978720179380399),(1518,1765480878152605755),(1519,14020939695025891532845),(1520,855784545857093782),(1521,1387139475112747028),(1522,1067454278904684692),(1523,10847144907794861588519),(1524,544982287713116185),(1525,1557195080400708106815700618533596140702401727841690992826),(1526,131405465313438),(1527,851282594758877330),(1528,65592084932391524614971538),(1529,8121049170),(1530,130305551278274),(1531,995399983804268701),(1532,65591236323615140064993429),(1533,563012082741248068),(1534,544997684500004920),(1535,76171071441878296795906217),(1536,623993719630913892841554297004),(1537,1071984270166581417),(1538,70125372288515545213763736),(1539,229255489929253),(1540,15704399981),(1541,7822239212209657339963),(1542,72845197051658138817970329),(1543,23576045938032805247467550),(1544,70126184012814281074090120),(1545,990910679572979865),(1546,114856808138313647308800092),(1547,14093884491595489140783),(1548,34156213174252132622835785),(1549,990912328102273171),(1550,1711436585461571669),(1551,563012082405703748),(1552,74961665934850261261656211),(1553,208915598639181),(1554,195721459228708),(1555,66527030706212),(1556,114856808354489731648561244),(1557,9298239979326844903516),(1558,66528037658660),(1559,1058467972988494019),(1560,1720444884227645487),(1561,1711436583582269469),(1562,1121513418693992617),(1563,1747458785142210588),(1564,1585326998728319008),(1565,878300893853974677),(1566,207265190436932),(1567,90717830348898),(1568,38387859393796452039385144),(1569,1720571878760570927),(1570,195720317820963),(1571,113263322398919),(1572,4612194979067860787268),(1573,628949711139100022139682095230),(1574,1878034033720860708),(1575,7859218298442515480729),(1576,841856053016797495743524405285),(1577,990909029500002452),(1578,94569476980901),(1579,71939757133108620098388130),(1580,100067236446375),(1581,1711436585125765173),(1582,1720444883556900943),(1583,878304192523108507),(1584,12987079853770187432016),(1585,11437553315291949621286),(1586,70125113957525223174865049),(1587,574473699432992604957456220296),(1588,140201558532270),(1589,9298167941526634266821),(1590,131956429430987),(1591,9298167940976408666268),(1592,195720318345284),(1593,102265051635863),(1594,1080966173539803194),(1595,9298167940976408625325),(1596,8191340768108593004690),(1597,837761893560393765),(1598,1053963822665654466),(1599,1716011112648785982),(1600,1630414673927848043),(1601,70126220762172394527023240),(1602,873787398823288983),(1603,17114448063),(1604,8707709976289488437291),(1605,6715425557287482589209),(1606,1080966177231274111),(1607,1148544913472209071),(1608,13020651666),(1609,860282098304696475),(1610,8707921659766498492578),(1611,986405430141468826),(1612,8560329690579020873890),(1613,130306423758996),(1614,140202699612334),(1615,103915929772194),(1616,121510733455532),(1617,13135468945795038224429),(1618,4021732515179359797276),(1619,990909029500002451),(1620,114856808336475333139079270),(1621,1139522868595875996),(1622,544994385696800824),(1623,2089072),(1624,138554573111423),(1625,1058466322579816604),(1626,8670969634721742938284),(1627,13020602514),(1628,1589429),(1629,131407411994782),(1630,13825990839),(1631,72241287647769572788437128),(1632,7010591510957521100953),(1633,6789190041979778793608),(1634,990909029164458135),(1635,7969952814327376576658),(1636,70125519893996081396629640),(1637,215506963595273),(1638,6936804533563641110676),(1639,8560212598639050645640),(1640,14630428755),(1641,66498779274552056322916405),(1642,1053963273782206618),(1643,8892371076208338976904),(1644,563016481458896932),(1645,544996034964029478),(1646,29017651170518961557438492),(1647,102814740316309),(1648,2924792),(1649,9298276037814301507652),(1650,195729177788484),(1651,229264282435652),(1652,136355549888580),(1653,66527634685988),(1654,614089594743031565090266038458),(1655,945858734049547451274579796062),(1656,139104060407995),(1657,8191345281054807646370),(1658,1013431426891743404),(1659,76775644937549720843518036),(1660,74962256307203669542961260),(1661,1148544911861473449),(1662,76776087758510867172016166),(1663,76775645036653097337471014),(1664,206724830904422),(1665,122608030023835),(1666,136355549888709),(1667,8670969634721742831774),(1668,9372081032906099441784),(1669,12550733989),(1670,9371954898027645567102),(1671,9298212981914779746415),(1672,9298240005718479175748),(1673,76171477301774757950881860),(1674,130857387475107),(1675,13135216819544397938756),(1676,1607853793696243765),(1677,9298240005711164358724),(1678,8597173647378151415956),(1679,13020602530),(1680,66527702114372),(1681,76776087713450685401202812),(1682,837756402512601234),(1683,628949711434247927317289926824),(1684,628949711139082007739427618984),(1685,986394983572717723),(1686,520014601354437932434987580969894220849178),(1687,576947161807529617883995259038),(1688,9298276037814302588996),(1689,126452360945775),(1690,1720507014486941758),(1692,128107333427397),(1693,1148531167496462510),(1694,4464621031424040296501),(1695,138554573144173),(1696,113263121064133),(1697,64080005244108909296451736),(1698,8670969634721742938274),(1699,120960977461407),(1700,584378731457984016150062186682),(1701,13135225826743652696132),(1702,1144037463138164904),(1703,8117553791814291906722),(1704,102265185853589),(1705,616566079247609626062098907298),(1706,5152356036069359020583239416209576),(1707,5152326321881675633142842877763758),(1708,128106930692293),(1709,614091105974102074567610114216),(1710,837768498012176421),(1711,1071983718196240553),(1712,1144046259231162536),(1713,819738703185780789),(1714,990912328102264981),(1715,7859231816388424515733),(1716,589330793994154389098380648603),(1717,11585118260682169860122),(1718,8781713157804248031390),(1721,129758144315567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438119,get4 s2438119 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438119 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13b41e983d10fdd 0xbcc1af854f140e 0x1424472405d80ba 0xf144bf855a85e7) (w 0x352457a85cb1a5e 0x16f420f811b15da 0x57a1afcced00ba 0x16f450084eb0d8a)) (q (w 0x12e025800c82bf 0x170c0af83930e51 0x1742de841f06be 0x1b5402e415f99da) (w 0xfe4394415f82be 0x57c01c809b1536 0x3202ec05d0b7a 0x27820afc03d163a))) (q (q (w 0x5c21afc9ef01ea 0x119446743d18e66 0x107e067802e87af 0xb8c170822f03c9) (w 0x19c4103866a88cb 0x13c42a88a9a840f 0x3f454545bd89da 0x1cce1ff8bc481fb)) (q (w 0x7a412dc25b0445 0x25fe1ff8bc68fdf 0x13b4576c6771ad1 0x28fc44f4af58a9e) (w 0x2f1e67786b2978b 0x33b6098812909dd 0x228c44c85091125 0x22740a9887099df)))) (q (q (q (w 0x227c0a988729a6f 0x2c445e2889c9a93 0x17ce2f9866c9623 0x1acc469863311a1) (w 0x2a2a5e2c7ff130a 0x23da6b7c4f10136 0x142447442f385e6 0xf5c46c4d71920a)) (q (w 0x35de17988c09aeb 0x1726bcc7ed0cd9 0x1a542594d7b8d92 0xdb41ca842b1aca) (w 0xcd619a88629afb 0x29a66b9897f14d1 0x2a6c6bfc0391aa1 0x21826c0cd6519aa))) (q (q (w 0x1726c1c845149e 0x15d46244d858db2 0x23e448388cb11de 0x36141bc8cb1121a) (w 0xe5c2da85bb1af6 0x1f0c583439780ba 0x345808b8c9893 0x1dc6c28d7b17d6)) (q (w 0xf4c259807f005e 0x12cc6c083970726 0x32825f5c3d3072e 0x9b45f584ad02ee) (w 0xe4c02e82c912ca 0x1742e08d29072e 0x1f2a0bbcd851af6 0x10ac6b74beb9962))))) (q (q (q (q (w 0xdb41ca8d298056 0xec2ac417782ee 0xcdc1b68d288ab3 0x5de02e81770b76) (w 0xe5c0bb85b51af9 0x17602e86d100ba 0x5de2f28d730cc5 0x252219bcc430bb5)) (q (w 0x2f6c01e4397945a 0x176e28488c28b77 0x26ac46c8b0911a5 0x28b646b868b1002) (w 0x23fa584cd711189 0x2ce642e88771672 0x932325c64b10b9 0x271c4234d298386))) (q (q (w 0x115c22d85ac9ae3 0x28fc313873e9af7 0x35f606c8c908e7f 0x33ac58385f70c95) (w 0x361649d805c99d7 0x356e2d885b31ab5 0x361602e82751b09 0x353e6798b7d1a9d)) (q (w 0x24326c3c2310d65 0x1f3a1cbc901072e 0x17dc4694d898c46 0x20044d58b5a9b17) (w 0x2d6e46c88d70d16 0xbd42f54d8d86f2 0x265c5828b129b1f 0x1acc410881f0f86)))) (q (q (q (w 0xe5e54f83970462 0x26c4bf8d730079 0x2c4e188822292ff 0x88a6c8c23b0b59) (w 0x1582694c1e71a52 0x22c4473863d0fca 0x1acc11b8ceb11fe 0x1ffc4d489ab130a)) (q (w 0x1f52675c68b1002 0x1eec2b085d916be 0x1efc3e387c30fa6 0x23ac2fb857716fe) (w 0x242447e88b510b6 0x248c4a58ceb10ea 0x79c01e84330a96 0xbc0fd822303ba))) (q (q (w 0x14f41b2837909aa 0x28b2219c00b02fa 0x36141b9897f06f2 0x96e0f3825a8ac3) (w 0x214458347c7861e 0x1a023eac8fd1206 0x33ec2e548519a16 0x158636985609247)) (q (w 0x28b635683911955 0x23f448185f10fa9 0xde42b08ce88fab 0x15866c2837312fe) (w 0x32ae433816d1099 0x91612082450b59 0x30662bb86271831 0x71c1264ceb8be2)))))) (q (q (q (q (q (w 0x272a6c9c25d06c6 0xa8c15e894b0ffa 0x36562e4826506c6 0x252c1518d550ff9) (w 0x2c1c3fc88748ffb 0x216c4e585f70576 0x1ff4450890911fa 0xa8c6ca85b31296)) (q (w 0x14f45c747f9979e 0x23fa3fec3791296 0x1b5c2b049cb8aee 0x25de0158976971f) (w 0x3556188825b005d 0x2c1c3df8add11a9 0x34fc29e837911a6 0x2c1c5bf885695bb))) (q (q (w 0x2b7656e88da9b2b 0x342c111823f1b21 0x36460f385c705da 0x36566ca8b0710e1) (w 0x2e3c56e4d978f86 0xdcc4bf85610d8e 0x354c5f546c79b0a 0x34fc54f858a95bb)) (q (w 0xde46c388210f86 0x2c1bc8d5309ae 0x365c40a44d786e2 0x366613784d69b2f) (w 0x36642e085b717d5 0x14f41bc803d08b6 0x176e2ed88e69b33 0x22dc4648c1911d9)))) (q (q (q (w 0x142443f4c1991fe 0x2e5c6cc4d9b9106 0x26c5c7897f0ac2 0x1b243638d8506e6) (w 0x9bc56e46c78ac2 0xdc40058379071e 0x152c2a7803c95bb 0xba634a82e8972f)) (q (w 0x34326ccc45b0cc1 0x34361338c8d991a 0x1c044ad44d789ae 0x234c504881f05b6) (w 0x361c46a8397112a 0x17042db8c4b0462 0x2e5c6cc82e909ae 0x2412174c53d06f2))) (q (q (w 0x156a1cbcd3f1832 0xec01b8a098db2 0xdcc4bf856105d2 0x1b243638b8f1b0a) (w 0xbb45f742e98ac2 0x158635684f10136 0x171c64682671aa5 0x158417484ea8b8f)) (q (w 0xba66c2800906e6 0x24322b0c6b31215 0x1aca363c909135a 0x154c29e88db148a) (w 0x1ccc6b98623007a 0x361417484e31226 0x164c2d98432948b 0x10ac17b820f1b1a))))) (q (q (q (q (w 0x148c6c2838f148a 0x46c2728ca104d2 0xc4417485210cce 0x16b2219c2e90856) (w 0x16cc2e481a70cee 0xde4219803716b6 0xe3c52283710016 0x3614174826f0a42)) (q (w 0xc4417b44338d96 0x1f525c7c1e716b7 0x34fc4a588ab140a 0x22ae67d8c9c8fab) (w 0x170c2e5853d0faa 0x13d41bc84330fab 0x36141c78a4506e2 0x2e8a219c2e90a42))) (q (q (w 0x156c01d845b04ce 0x349c4b287f9024e 0x14f41bc87fd0b66 0x1b2c1c783710016) (w 0x361428b842b0236 0x291417485210866 0xde41c785210faa 0x36141b882e909ea)) (q (w 0x2f1414e4433948a 0xe6c67085b11292 0x1b2c1bc88db11b2 0x10ac2198a450a7a) (w 0x444230429d85d2 0x265c53b88d28867 0x236446a868b1002 0xa743fcc8d70fab)))) (q (q (q (w 0x1b4c52282e909ea 0xa745228d04853b 0x207a3fec6d7053b 0x20fc54f8d8708a6) (w 0x2e5c1cd8d730b6a 0x10ac27a83790a2e 0xa7417484e30a7a 0x7b402e44538ffa)) (q (w 0xba427189130bd2 0x234c1188a64907f 0x2c0441f88d90f96 0x1ff429e84f506f2) (w 0xba46508d85071e 0x1a5c1b147cb88a6 0x83c2ad81270d2f 0x46c49887330426))) (q (q (w 0xba46508d85053a 0x2b74686473388a6 0x16dc3998d991aa6 0xa746c2800b0f96) (w 0xba421584f90ffa 0x135a399c4530ab2 0x2c046ab81f517ee 0x2c2e085b50052)) (q (w 0x1ccc1cc839b0a76 0x10ac08d84530ab2 0x1ff414e82e90a7a 0xa72229c29d0da2) (w 0xe6a229c4530d92 0x98c58944d78b6a 0x98e0f6827502fa 0x265c399cd8b0d41))))))) (q (q (q (q (q (q (w 0x236446b868b1002 0x13d46c2837315fe 0x1e2a3e5c2e90a42 0x1ff6279827504ee) (w 0x361241fc1e7135d 0x1f2e3e585c3071e 0x7b4498494b8dae 0x35f2522cca1127a)) (q (w 0x29145f587fd071e 0x145c4a5852106f2 0x3442522c45305d2 0x13cc06d803902ee) (w 0x291402e800906e6 0x148429184f506f2 0x1b2422982e91296 0x11ac45347cb8f96))) (q (q (w 0x1b6c635494b917e 0x15b468887cb08a6 0xbc50084f506f2 0x1f2c2298c6b0a3a) (w 0x338a522c2e90856 0x5da56eca9f0db6 0x36c01c8add15fe 0x13cc0048379148a)) (q (w 0x114c635851d1402 0xba421587cb0732 0x1f2c2298c6b0d9a 0x114c36c8c6a948b) (w 0x2142522c7cb148a 0x13e42df8677107e 0x24fc18a839b1a72 0x114c52284f301ae)))) (q (q (q (w 0x1f2c50082e90856 0xf412c8d28907f 0x20fc2e2853708ba 0x46c18a856d01ae) (w 0x13cc49f8d3909f2 0xba42158453148a 0x1a0218ac7cb1402 0x33844e4832314f2)) (q (w 0x2c1bc8a9f03f2 0x2bfc1cd85bf0732 0x36c01b851b127e 0x13cc0048527062a) (w 0x10ac1cc8453148a 0x14de3e58a0105d2 0xe429b817719d1 0x241bc831501b6))) (q (q (w 0x114c52284f30a4e 0x2804174842b0732 0x1b4452286c50f96 0x278c4404315948a) (w 0x1a343ff89850eba 0x312440a4537912a 0x15b44698d3f0d42 0x31ac46c851d005e)) (q (w 0xde4500839b0b62 0x10ac18a845309ea 0x19fc22e451d85d2 0xc4412d803d0c8e) (w 0x16cc503800b02fa 0x13e465082690b62 0x35c18a82e90856 0x5f628e845309e6))))) (q (q (q (q (w 0x23543848a1111fd 0x96e68986850d7e 0x13d41bc817d0ada 0x5f628e82e91942) (w 0x114c0be84e70ff9 0x16c4674417d85d2 0x14761bc839b08bb 0x2364400860b0dd9)) (q (w 0xaec46b868d0556 0x2e44b28bcf0546 0x96c2d9801f1a4e 0x129c2568517071e) (w 0x30c27a83790a3a 0x31cc00480db0242 0x10ac1b984f301fe 0x1a841948c7e8173))) (q (q (w 0x14dc300888b1142 0xd8c15188db11aa 0x23642dc8d6104ce 0x1b7212dc4f90736) (w 0x84c107825b0a2e 0x244c4988d5b0c46 0x36c01781210172 0x241b984f301fe)) (q (w 0x13d408d817d00ba 0xc5422982e90856 0xe6c2b6845c8173 0xc5421583791402) (w 0xba405c8521127e 0x236c29b88d682fb 0x83c6a683630546 0x33a44e489310646)))) (q (q (q (w 0x48449f811b06f2 0xdcc279800901b6 0x1741b8852708a6 0x16e42d8851b02fa) (w 0x2e4290842b0736 0x13ca02ec31505d2 0xf205cc03d01ae 0x2594111417d81ae)) (q (w 0xaae27a87f884b7 0x1743b98bc319d1 0xc54229811b06f2 0x23fc2bb8ae680bb) (w 0x188c1278d970d42 0xbd469f8d530446 0x36441348d0b05da 0x13d41bc8d8f04de))) (q (q (w 0x328427c85b70b5e 0x13cc1ca800b0a42 0x135c2da836d08a6 0xc5402e82e90856) (w 0x16d433085c68577 0x1a5a22ec5af0b6e 0x11744988213041e 0x13e428b8ca10236)) (q (w 0x48401b80390016 0xaec1ca800901b6 0x148c1b6845309e6 0x16d4174842b09ae) (w 0x174364831500ba 0x46e0168c7680bb 0x952109c3fb0079 0x134a15dc70b0e92)))))) (q (q (q (q (q (w 0xba625784b700fa 0x10ca229c517095d 0x3284352856503f6 0x146467a443389ea) (w 0x135e3228b4a88bb 0x147625b8bf1095d 0xfa427545379942 0x24122e3c4f50b63)) (q (w 0xba340c8ff14ba 0x13b427580d307ea 0x1bb665084b68d7f 0x13ca384c9df0d69) (w 0x22b23e5c2f107f6 0x323fcc8a70a12 0x1fe445b47fd86ee 0x20fe65084ec8ff3))) (q (q (w 0x20aa428c2310d69 0xb7a489c2b3056e 0x77454449df85fe 0x1dac41082df0d6a) (w 0x278e06884ec8ed7 0x21fa376c07f0dd9 0x1daa522c8670552 0x26a417f8c5b0bde)) (q (w 0x323b5c801132e 0x130c4874a5d811e 0x208e3ec8822921f 0x220253cc3e90ba5) (w 0x2d643354a899242 0x239256ec8fb11ce 0x15f445788f31456 0x1c043f88add0ba6)))) (q (q (q (w 0x12da2bec801100e 0x316c4344ae780ee 0x13d464084ea9603 0x2c4e38089971416) (w 0xe2a5a5c16d1849 0x2e9c3d44b978efa 0x246c0348be31747 0x2f3408f823308ce)) (q (w 0x1d4c4c2865d143a 0x1a3440087ff1356 0x2f0e5178443144e 0xdbe221836f0745) (w 0x1c3c3c38bc58f52 0x47c2218187179f 0x26145138a2f179a 0x1a2c40387ff128a))) (q (q (w 0x29ec4f58a9f076a 0x310c3aa8bcc94f7 0x25245058a1b145e 0x265c4a28985184a) (w 0x200440387ff1356 0x1b4c42e868b0eab 0x10f45ab83ec97d7 0x255420b820901ee)) (q (w 0x299461289491436 0x1c044cb88210f86 0x1f3a21ec6b3103e 0x17243198a7b17d6) (w 0x2d5e21f83ec94f7 0x162a53dca7b11a1 0x16625f5c3890c16 0x61600181850746))))) (q (q (q (q (w 0x234a02fc54300bd 0x32943524a7b94f6 0x28842848a8f17b2 0x8461088c5497e3) (w 0x29561bc8a550629 0x15a2229c4bb08a5 0x1e7448d846f0226 0x308a60cc027126e)) (q (w 0x1e1c0c24c238a1a 0x30ce1838c329893 0x6d262ac3f90861 0x1ac408f85950886) (w 0x261440389451886 0x1ea263bc5750ffe 0x1e140c28c7f96e2 0x265c61989370dfe))) (q (q (w 0x2fac3bb8807128a 0x6162ba88011356 0x26ac305840b18e1 0x1464218440b932e) (w 0x162a28cc61107f2 0x18ec5574c818836 0x31243874187830e 0x263c2a0854300be)) (q (w 0x25140c385751002 0x1ddc1da88cf100e 0x15aa02fc8011356 0x143c23786a501de) (w 0x246c38589370f32 0x17c45f85410a86 0x20243dd8997076a 0x102c4038945030e)))) (q (q (q (w 0x236440089ab0eee 0x11bc2b5405f8cce 0x1a94077c79901de 0x150c284870b17a2) (w 0xed44678c498a82 0x1eec3ff8985132e 0x1ddc400840b1012 0x25140c388011356)) (q (w 0xadc45d88d9100e 0x1b6c2e4866700be 0x1e6459d405f8d16 0x246c3858c49126e) (w 0x1eec5108c430c1a 0x265c2058945130a 0x200440387ff1012 0x15042a1868b0a12))) (q (q (w 0x213442e86db10a6 0x17241da866700be 0x8a411981b680bf 0x2342114c22b0d6a) (w 0x17f202fc6d300be 0x22645a6822b8a26 0x2fc443682690bfb 0x26a42058777030a)) (q (w 0x26ac40487bb132e 0x1ffc4c286b71002 0x22641818b4c830b 0x27341da81849677) (w 0x172446c87ff130a 0x616345805f0db6 0x3062624c6091699 0x2a3c3bb8187139a)))))))) (q (q (q (q (q (q (q (w 0x102c4a289850f76 0x1ffc40489a91356 0x1a2c646c801100e 0x199c0c288c9117e) (w 0x1b6c02f85c9076a 0xc8c3564185909e 0xe2420a858a8647 0x44c385879908de)) (q (w 0x6123ccc5650ac6 0x8dc60c41858da6 0x1adc5ca860b0c1a 0x1eec5478a210d66) (w 0x20244d48997130a 0x239417988010ffe 0xed433386db0d16 0x61436988f71182))) (q (q (w 0x349202fc5c900be 0x30bc57384b71ad2 0x98c650418589da 0x14f4539893c84c7) (w 0x1c2c077893694e7 0x1a9446785431236 0x269c4cb83b50816 0x13d465081fb11b2)) (q (w 0x20243dd853d030a 0x201c4a281871002 0x1522077c6b50c46 0x218c44c877715c2) (w 0x1ad4077808b1a46 0x3be40089ab132e 0x1dd41998c490369 0x102c221811f006a)))) (q (q (q (w 0x165452788d90eee 0x61c53980ef0d62 0x201c4d58997128a 0x1b6c33384d51002) (w 0x15d42e48a7b00be 0x213c494868b00ba 0x15d452a84b681df 0x328441f865b13e6)) (q (w 0x17c29e80ef0c26 0x147c21840ef94f6 0x18441fc847d0726 0x61407788d0830b) (w 0x3be2e48a7b00be 0xcce02e84530b91 0x114e65081ed0bcd 0x226458182671105))) (q (q (w 0x2a3c60c454984d2 0x273440487bb1352 0x1ddc20587ff130a 0x26142a488011356) (w 0x99c59145498ffe 0x61c35b82690a92 0x201c3ff8945130a 0x12da2a4c3b50d16)) (q (w 0x5b415982631286 0x1792131c86d1132 0x165613a82770ea2 0x98c2ca8c8d1a45) (w 0x1d4c4c286b30c46 0x6141da88010ffe 0x1524345808b0cce 0x17c077805d0666))))) (q (q (q (q (w 0x98e33385c914f6 0x30640fd86ed005d 0x26143dd8c43139a 0x26a4547840b128a) (w 0x200440387ff1012 0x16522a4c3b50d16 0x2cd22cac6b30c46 0x165441089a904de)) (q (w 0x214c2a4808b1092 0x174199826310ba 0x29ec02f818501de 0x29c20c2c6670b92) (w 0x1ffc4c2826904ce 0x243c41c82b70d1a 0x26142ca426380ba 0x226c159868d0ffe))) (q (q (w 0x2154131808b10de 0x29ec02f8333030a 0x347202fc0ef0b92 0x3be65086ed00fe) (w 0x17e369867b00bd 0x28820c2cca11969 0x98e3058beb122e 0xcce19c833b0079)) (q (w 0x28e202fc05f11ad 0x24dc3ce891b08de 0x5e4111446f804e 0x11fe23f85188a93) (w 0x146600984150781 0x10045e484d70171 0xcda26bc53d127a 0x1ec4464459595c2)))) (q (q (q (w 0x32d22e4c8f7116e 0x17242f786a109ea 0x1a2c40089ab132e 0x135c2f78613030a) (w 0x135e29e805f0b7e 0x18ec17281190369 0x53c55786b1088e 0x1da44a2872f029a)) (q (w 0x1a2c4f08801100e 0x228c2ba83871476 0x1dd647b88b71192 0x14623bbc4010f69) (w 0x1be4252860f00ce 0x263c568878f0fbe 0x123424586e716e2 0x27840b38801100e))) (q (q (w 0x15d41c38a3b0d16 0x23dc45b88c910ee 0x5cc0f582228a33 0x29243d8c00d03d7) (w 0x3418c81ea8fbf 0x341c0f4825a90ab 0x5e442a84ed01aa 0x30bc02f8261005a)) (q (w 0x2e946cd425b8236 0xbe43528cef1242 0x9845c681eb0c46 0x21fc2058d2c90ab) (w 0x225459488d1148a 0x31cc06a8d070f66 0x215400684ed0186 0x46c617802904b6)))))) (q (q (q (q (q (w 0x26144008769132e 0x17c34587ff0eba 0x135c29e86db11b2 0x2bd46a8852a84b7) (w 0xb428b8991185e 0x1f7c2008afe8a57 0x265c13684f504c2 0x226a3efc68b1002)) (q (w 0x21b22cac8630b2a 0x21ba42ac89914de 0x16545378303066e 0x182c42a85410a86) (w 0x26142cac6a50d42 0x201c3ff8997128a 0x13d43ef868b1002 0x96c29581fb00be))) (q (q (w 0x36a295c53d09ae 0x30bc014802d15da 0x13425b47df89da 0x17429584ed0fbe) (w 0x236429e84d704b6 0x14ae3228d6c84b7 0x14f422e8c2f196d 0x11fc22e802f13c6)) (q (w 0x3292322c05d0a7a 0x224c1c384a501e6 0x182c400898f1122 0x11c600584708fbf) (w 0xe1c1628c5112d5 0x239445688bf0aea 0x234242ac98f1356 0x21542a08543066e)))) (q (q (q (w 0x83430587df0606 0x13d435286a105f2 0x201c4a28801132e 0x191413d87ff130a) (w 0x17c2df84d704b6 0x1f7e1af87068c8b 0x18340b8872f0e6a 0xe1c0a58a0d12d6)) (q (w 0x22fc00685750816 0x1cd64d588e5115a 0x14ae5e4852b0079 0x32ca42ac471196d) (w 0x245e27684eb01a2 0x135c29e864510aa 0x33c276464584b6 0x278c29e800d0a56))) (q (q (w 0x14f423f845d005e 0x165242ac47100ba 0x165635286a1041a 0x239439a8c770ed5) (w 0x1bfa39ac80109aa 0x310c385876b8dee 0x142428688c110ce 0x43439a85410c12)) (q (w 0x20044cb800d0a56 0x1ffc4c28807128a 0x165427a8cef122e 0x25144c2864510aa) (w 0x200440387ff132e 0x14f402f85bf0356 0x1a2c26b825b08e2 0x344295800c8b2b))))) (q (q (q (q (w 0x13ac1fc802f019e 0x3462388ca1107e 0xbc20d80e30fc5 0x13542ae847f0eea) (w 0x28ec10585cd0cce 0x232445b88f70aea 0x1c140748bca88ff 0x1ac431d82e505be)) (q (w 0x1cbc0a6814f155e 0xd7c3f1452b891a 0x15042a1852b1686 0x199c26a847f11da) (w 0x263c1c388a30b9a 0x82c40389450ed2 0x1a2c40089ab0b92 0x22dc47b85751476))) (q (q (w 0x1f6c307447f9192 0x14643fa8b710836 0x82c23f827b02ce 0x20043ff89ab0b92) (w 0x23242ba8a3b0d16 0x3442ca88f7116e 0x17c2df81ab0cce 0x17426b85cd0a7a)) (q (w 0xef2068c67b04b6 0x24dc37d879b0026 0x1c5c5d3835e84b7 0x536119814d08ce) (w 0xd7e46087551185 0x17dc5068755115d 0xd7c40089ab11a6 0x28742fd814c86bf)))) (q (q (q (w 0x28bc5e68a3b070e 0x22dc46485c9144e 0x25144c288f711fe 0x201c3ff835f1356) (w 0x17c2df868b1002 0x17220a6c0d1153e 0x1454457435f93e6 0x14f458986330c6a)) (q (w 0x234c4cb89ab0926 0x17c34585bf1002 0x16320a6c14d01a2 0xca43f585fb03fa) (w 0x1cdc20781510322 0x47c38787450f26 0x8cc2218717073e 0x26145138a2f179a))) (q (q (w 0x1ffc4d58701128a 0x343c3458801100e 0x53447b88ff116e 0x17c2df81ab09aa) (w 0x1ec2068c0d1153e 0x34446b414d84ee 0x1274034892c81a3 0x1e6445641fd894a)) (q (w 0x1eec5f8439f8ff2 0x26a41318997130a 0x22b440087ff1012 0x16fc36d88a70d16) (w 0x15d413d80d100be 0x18345f885fc84c7 0x265c4d58575141a 0x31221dec6b70816))))))) (q (q (q (q (q (q (w 0x22fc449846797ae 0x26143dd86b7077a 0x20244d489970816 0x1b6c34588010ffe) (w 0x3442ba8263027a 0x1a92131c26904f6 0x1b6c17988e508c2 0x1acc35b8237065a)) (q (w 0x265c4c287bb17ae 0x1a2c40087ff1012 0x98c45788c11136 0x9a4068805f0b7e) (w 0x23b45b7860e84c7 0x1adc5ee86db0f56 0x1ffc40489850f76 0x4f451d868b0416))) (q (q (w 0x23241af88a30aea 0x9a413188f7116e 0x34402f85bf0cce 0x2dc43fa413d8b9a) (w 0x98e61981670dfe 0x21b2179c39f114d 0x2834105826317e2 0x265c4d585751476)) (q (w 0xbcc45d89850816 0x26143dd8c43139a 0x20244d489ab128a 0x1a2c40088070ffe) (w 0x15d42df86670db6 0x1f845b887de84c7 0x146420d860f0fb6 0xe1c51d816f02ce)))) (q (q (q (w 0x22dc464835f10ee 0x6ac333857504c6 0xe0a131c5cd0b7e 0x2a12179ca250d0a) (w 0x1f9431e84450876 0x1adc11b82f30dfe 0x261437b8c330d66 0x26ac4c789970f1e)) (q (w 0x1a2c40088070ffe 0x22bc46088f710de 0xa1c0b3846486bf 0x2d343a280f501d6) (w 0x29bc5eb86b717ba 0x1d4c3b4840b130a 0xbfc40087ff132e 0x4f4131835e81d7))) (q (q (w 0x34402f85bf0cce 0x306209ec8d70b9a 0x1acc31d868b1006 0x1bdc57088ad139a) (w 0x1ffc4cb840b130a 0x1b6c456868b1002 0x344333826910ca 0x17c2df88b7115e)) (q (w 0x31242868bd884c7 0x1adc36d88ad0c12 0x20544108bd7139a 0x224445789e70f72) (w 0x16fc45b82630b7e 0x2b92131c0d100be 0xc5618a836d1266 0xd7e650861308a5))))) (q (q (q (q (w 0x18441fc867f0861 0xd8c05884b68707 0x12bc26982d10622 0xc542df82650706) (w 0x1adc311832706be 0x34402f85bf0d66 0xc5649486db027a 0x102c2198b3b0d49)) (q (w 0x32840fd84f5132e 0x23dc21988e486bf 0x2264075886c8707 0x27341af88d881d7) (w 0xe0c35986b7046e 0x265c35986b7046e 0x3ac233889486bf 0x20044cb86b70816))) (q (q (w 0x295417488d9139a 0x234440089ab0aea 0x200440487bb06be 0x17c2df86db0d16) (w 0x98c09e85cd01a2 0x17e46b8929062a 0x18cc359843d1495 0x17c46c88d111a6)) (q (w 0x17e36984d501a2 0x346162817903a1 0x26ac3a984990f51 0x4f63e98a7881d7) (w 0x304a02fc05f11b5 0x6b446c42638986 0x6b4464431591aa 0x17c18a435f918a)))) (q (q (q (w 0x65e0cb8cc28707 0x23a21c1c38311a1 0x1254350439f835a 0x3dc20b8ad5132e) (w 0x265c35186a10412 0x18042ba84d5077b 0x26ac4d181630aba 0x23e402f89071002)) (q (w 0x34243458383121a 0xd941c5443380be 0x1434381877f1972 0x229430484191422) (w 0x26ac4cb826902c6 0xed45c1868b1002 0x23bc483890d1a12 0x10ee3da818486cb))) (q (q (w 0x58c4d1816f1591 0x18041da88011356 0x23bc2e1836510f2 0x243447c85750866) (w 0x1a2c1c1805f120e 0x2d8a0b1c05f1a12 0x7ac0d443658b62 0x97c06887ef04ce)) (q (w 0xc7449f86a902f2 0x42c0288ac08707 0x249c1338079028a 0xc7400c83830d5a) (w 0x5e46a14383858a 0xc74290893f0a4e 0x1d446b24433858a 0x1ab4493826900e6)))))) (q (q (q (q (q (w 0x17bc61f443d863a 0xa4c135843c88a7 0x25a4468443d863a 0x118634588011356) (w 0x17bc23081610879 0x170c1c184330d5a 0xc7402f85c5058a 0x1aa4111438382c6)) (q (w 0x99c13581a90482 0x24fc0bc825f01a2 0x91c1b14461863a 0x97c06880b10352) (w 0x108c1ba861d07be 0x1f40068c6d1402 0xa4c1368d6f04d6 0x2a8c229826904ce))) (q (q (w 0xb1400c84610d5a 0x114e54f831d0daa 0x1c041f485d311a5 0x1a2c13488011ade) (w 0x10cc35685ef1546 0xe0c54f823108a6 0x17c2e185c5063a 0x26d21c1c8d702c6)) (q (w 0x114e2ba862914aa 0x1fc44a2866b08be 0x18a440088071356 0x15d451b44618d16) (w 0x87410c81d088cf 0x87626184ae8433 0x17a223fc05f11a9 0x120c0e8844f1586)))) (q (q (q (w 0x26fc229818118da 0x200440389ab128a 0x24fc30b825f0d16 0xb4400c83830a4a) (w 0x17142e181630daa 0x58a229c47f00be 0x1182229c4530d5a 0x170c00c84530bde)) (q (w 0x114e23f805f0b8a 0x10c4230c47302ed 0xc8429283f900ba 0x170c0b18453063e) (w 0x23c150445380be 0x248469a8881064e 0x24c40068277112a 0x97c0f581d11586))) (q (q (w 0x1256168893f0c2e 0x119e3148a6b08cd 0x26fc0c084950d59 0x1ffc4c28807128a) (w 0x315224ac6290d16 0x17bc24a831f0a4a 0x25144df818108ce 0xf4c34588070fe2)) (q (w 0x641c1845307b2 0x17142e1816305a2 0x119a1ecc47f00be 0x25144df81811812) (w 0x6434588070fe2 0x17c2e285c305a2 0x88a1ecc3d908fe 0x20040b087011566))))) (q (q (q (q (w 0x114e12f868b185a 0x2d8c51f83e91445 0x20043ff8701130a 0x235c1ec88d088cf) (w 0x1f0c54b81d087b3 0x1cfc4108181049e 0x12562f88d870dde 0x88c50b81ed113d)) (q (w 0x3ac25281610e3e 0x19c400898f0ea6 0x20f446282b51426 0x21cc4628bb710e6) (w 0x12663458801131e 0x2f3a0a6c25f0299 0x21b443185431032 0x24c40a644d78886))) (q (q (w 0x2e2c5ce414d83da 0x150c03382b51032 0x135c4678835112a 0x1acc3a9898f0886) (w 0x18a44e288bb029a 0x261418f825f0932 0x200440387ff128a 0x24fc28d81fb0d16)) (q (w 0x171427a85210a4a 0x58c02f85c3076a 0x5362ba83d90706 0x1c7c38185070949) (w 0x59c0b782fd0dce 0x25c44c7848b091a 0x19c400891501d6 0x231444f8a13056a)))) (q (q (q (w 0x1266439883d11d2 0x1ca226bc4d70f9d 0x315228ac163029a 0x53428a83f908c2) (w 0x53602e805f0b86 0x1bfc00b813b0141 0x2e9c5b883890df6 0x19c3798be3094a)) (q (w 0x146c46081fb11ca 0xad427a8521127e 0x53446843899072 0x21cc2298870829b) (w 0x25bc3c2836e88a7 0x19c3798be3174e 0x25145e1436f856a 0xad45098807135a))) (q (q (w 0x2eca230c83d11f6 0x2edc6228381045a 0x28644ad8abb179a 0x26fc1b7883b0be2) (w 0x1c044a28985138a 0x1ffc4d5898f0ea6 0x8b63458801100e 0x114c1b7c8bb08c2)) (q (w 0x271218bc231062e 0x1ffc4a2898509ae 0x114e3458801100e 0xdac5ee8411172d) (w 0x32b44c488271882 0x224c15a85f117fa 0x8b445f88331186 0x8c418b849908a6))))))))) (q (q (q (q (q (q (q (q (w 0x149449f851b11a2 0xed42e284f50a42 0xf641c181630b86 0xc5e02f814d153e) (w 0x21cc43884670d15 0x8cc103805a88a7 0x21445b9855f0a86 0x19c5f1823112de)) (q (w 0x239c46182b5045a 0x26143a9898f1076 0x8c43f888010ffe 0x16e4038945137e) (w 0xfa422f84310e51 0x16c2f88b630cd6 0x200440387010fe2 0x25ba02dc68b0462))) (q (q (w 0x1a2c29e87ff130a 0x16c25b875909da 0xed436a845311aa 0x119c346405b8462) (w 0x21bc41c88f1056a 0x8c418b805b11e6 0x17c2e1805d029a 0x16e1ec838302c6)) (q (w 0xfb440887930e2d 0x27146c38bcd16e6 0x261450e8b630cda 0x1c0456887f1128a) (w 0x200440387ff1356 0x21b443888670d16 0x8c41b7823110e6 0x1d4c3918388829b)))) (q (q (q (w 0x284c4008809131e 0x2a7c0a6886f1072 0x148449f851b0c2e 0x17bc0d584d509ea) (w 0xc5e21b872c845b 0x26fc1018c4507a1 0x1fc44a2866d170a 0x28dc40088071356)) (q (w 0xdfc36a886d0d16 0xc5a101c57510e6 0x19ac4e2816f0822 0x1fc44a2896918e2) (w 0x18a440088071356 0xd9c3c483a2862f 0x27140b78463004e 0x25a4638866b035e))) (q (q (w 0xc5c4d587f1128a 0x9e3148801100e 0x38c101847f0d16 0x16c2f781ab124e) (w 0x170c1da81630706 0x1e720d7c05f0b8a 0x89c21b846d0e9e 0x19b433589c5137e)) (q (w 0x1fc44a280210046 0x58a010c807062e 0x2aec46142038daa 0x19ac0a6850b0abe) (w 0x9c01087f1130a 0x15d40d588070ffe 0x1e020a6c68b0462 0x2841c580170dfa))))) (q (q (q (q (w 0xad409d806306ce 0x8c41d8c71138a 0x119c4d589450e46 0x201c40480270042) (w 0x534249868b1002 0x8c4229820311aa 0x17bc0d584d5035e 0xe0c1ec805b045a)) (q (w 0x17142e183b502c6 0x5e46b88d100be 0x15d44b4871f0b15 0x8e3ca874c8043) (w 0xfa45b189e70fad 0x5e00b88da804f 0x128202dc60303f9 0x2f8c1428b710b12))) (q (q (w 0x19b202fc6030dfe 0x1fc43168aaf044e 0x1ec6294063928a 0x536037800c8143) (w 0xb2c05e81cf0525 0x3be077802e82c7 0x25fa0d7c0290dd9 0x176c47f41fd8802)) (q (w 0x89e36580168407 0x2052116c3ff0875 0x354425b4317936e 0x4ac6a8436f89da) (w 0x22021c1c4ed096e 0xf664278389855a 0x1084279437b86f6 0x12dc03d84d2886f)))) (q (q (q (w 0x148c545443b90d6 0x273c60a445389e6 0x5c32985e488c3 0x10bc275446787fe) (w 0x194c1ff84670ff6 0x12c2233c227002e 0x145c4c884bb1aa2 0x58464485d488ff)) (q (w 0x241447f8c2d0c4a 0x186427a8ca10d42 0x1c044cb83831a7e 0xe0a24cc68b1002) (w 0x23cc47b8a1109ea 0x2a7c1aa83510932 0x115422984ea86a3 0xe400b83510d82))) (q (q (w 0x89c233861900ba 0x23646ba86a086a3 0x1a2c40089971a7e 0xd461a8822708ce) (w 0xd42229c019148d 0xdba1a8c0170d9a 0x31d435044679a5e 0xd8c16284608933)) (q (w 0x1a9417c84f30242 0x3052258c801132e 0x88c13681611346 0x12c420085e3001a) (w 0x26ac650825f03d6 0x20044cb86a505f2 0x20044cb8a9309ea 0x195401e84f50d16)))))) (q (q (q (q (q (w 0xf6c25741eb8d82 0x88c1ab87d10432 0xbc02e817304be 0xfe42ee85e3001a) (w 0x13b45c080d5019e 0x195401e81eb185e 0xd8a0f5c6c10c46 0x3bc55a821984be)) (q (w 0x21bc1fc82c504c6 0x316c27684eb05f2 0x28444cb84f50d46 0x226c300868b1002) (w 0xd4464381eb11e6 0x5c11385c50b86 0xd5e64386c083d7 0x1b020f5c1eb11b1))) (q (q (w 0x1b340f543db8256 0x13d450241eb802e 0xd5e1ab80168963 0xd1c36044d786a2) (w 0x12c669f84b08a2b 0x135c32f803708ce 0x119e11381eb06a2 0x10d4100896307d9)) (q (w 0x1fc42e9866b170a 0x1a2c40088070e02 0xed426a84f51a26 0x23fc4828d3f0926) (w 0x9c275451991da 0x23dc47f86250a32 0x2a7c2e18467120a 0x1b02013c22703d6)))) (q (q (q (w 0x11fc01b812b0cbe 0x186402e80271322 0x89c2e1801703d6 0x35dc4e7402786a2) (w 0x5d414941eb91e6 0x180446a4467858a 0x126223fc9970d42 0x3dc592449999de)) (q (w 0x31c4031866b077a 0x15d430089a30d46 0x126423f8b090832 0x13540f5803d021a) (w 0x20044cb89ab0c46 0x195434588070fe2 0xd44013801709ae 0x80a0f5c8d9044e))) (q (q (w 0x1a8427a8b0906ca 0x34fc4f387d7102a 0x9c1a883570c46 0x94a1a8c22703d6) (w 0x10d41f681e10046 0x174c2ea866b0cda 0x1fc40318d17143a 0x200440389ab0e02)) (q (w 0x23fc464868b0c4a 0xd4448288f71146 0x13540f58a9f1a7e 0x9c11385c50356) (w 0x49409780be8047 0x5c3668022804f 0x2fe1ff87fa8047 0x1ed2092c3430d81))))) (q (q (q (q (w 0xdc32f41e187fe 0x11543fe41eb8072 0x15d4437422788b2 0xd4620b8c808687) (w 0x8e01186c5002d 0x241fd80db09e5 0x2a8c35643578072 0x234431288d486cb)) (q (w 0x10d6616889e877b 0x101223fcc2d11a9 0x8c46b449988aa 0x13ac37a84f28047) (w 0x22c431988b889af 0x146e60588928a33 0x8a295c1550019 0x13144b945898dae))) (q (q (w 0xc522cac07d059e 0x1b2446d45898b12 0x162601185890b63 0x170e46583871171) (w 0x322e4c9dd1441 0xc5446d45db80ee 0x17f62178620862b 0x241a307c2470351)) (q (w 0xa9440246139a92 0x191602e84ae8c67 0x20a2c4c58911a1 0x162233dcbe5009e) (w 0x13ca011c0230da2 0x1542c4c0090932 0x1bb62f888708cff 0x13602680fb0105)))) (q (q (q (w 0x20e46886d70629 0x23b4472839f11dd 0x1bbe3648082873f 0x4d21afc35f1195) (w 0x55c2f546f38206 0x132c5e946f59ae6 0x1c5e1c388908dfb 0x1bba38fc4230c39)) (q (w 0x10423246ef8da2 0x18b40c585968e47 0x18b61688c648317 0x3f2084c2210211) (w 0x10341f640fd85da 0xfb622b83ac8443 0x259a396c40d16ad 0x97c068472f8266))) (q (q (w 0x28629180a081a3 0x360239ac00b1931 0x15fc0c544ad895a 0x15fe0148af68317) (w 0x15fa02fc60500bd 0x18dc2ff457f8636 0x18140b789688bff 0x1d3e034849e8c6f)) (q (w 0x1a6034850b093d 0x823a8c4290905 0x1b4418a4021976e 0x75c11d81a8862b) (w 0xc54468475583b6 0x1dd608d85fc862b 0x7c464884010bd9 0x100405c47998caa))))))) (q (q (q (q (q (q (w 0xdc2a9893b0f3b 0x1e623d8c2750f57 0x1ec401e479984ee 0x4ee09d85648f6b) (w 0x5a40de47cf8a16 0x5637c86ff002a 0x5a631085fd1299 0x13c21afc35f1181)) (q (w 0x2f8c5d347d187fe 0x10b41cd47db9236 0x1bb637688728737 0x1f7e2798c7d09d9) (w 0x120a3f0c2c31561 0x1f8e1f283e3084a 0x1a9435185f70405 0x1fae0ce81d88407))) (q (q (w 0x2e40fa842116b5 0x1fbe01c803701ae 0x29423fac1a903b1 0x62467e47f9854e) (w 0x201647b885d111a 0x214601580290c41 0x24f401b80390f39 0x215665888da8f3b)) (q (w 0x76a452c70911b5 0x188c38448b9803a 0x245e1fa84308e13 0x16a228cc519115d) (w 0x1692496c5a708b2 0x1692499c45508a2 0x76249fc5a917da 0x23ba4a1c69b079e)))) (q (q (q (w 0x189c461494d9756 0x25a61d3873492cf 0x25ae2db819f0b51 0x16a42d282490cc1) (w 0x16ee3ce85ba92df 0x1e764a08c2f1921 0xec01c821309d5 0x342c30c87c692e7)) (q (w 0x1b4435f837512d6 0x35c3ce803d127a 0x1e7637784eb09da 0x22ea3e3c2d303b1) (w 0x25ae6cb88a9070e 0x34fc17c830d0406 0x25cc49e430d872e 0x1dd42dd479d8f3a))) (q (q (w 0x16ee3ce86ef0da2 0xb4c0cf825d03a5 0x30941c38caa92e7 0x1f0c0bf89731b2e) (w 0xe5c50588a9102a 0x25bc1d38c4b11a6 0x25ac35049739a7e 0x16dc2da8c4b072e)) (q (w 0x1fbc01e826912e6 0x46c69f84f5001a 0x1bbc36882770f3a 0x63a2ddc2750b76) (w 0x34635818f8756 0xc34625479d8dde 0x16ec13a879c861b 0x16ee36b86d104ee))))) (q (q (q (q (w 0x15dc2e988230d69 0x169a3cec6270be2 0x1fbe49f89b912c2 0x28ca411c3330b75) (w 0x1f2c0064437886e 0xeac1bb47cb84ee 0x16ec3e5882292c3 0x1f2e16a87dc8b77)) (q (w 0x25022ddc2750b75 0x1fea21bc0d9086e 0x16ea411c00d0802 0x5b442545bb8db2) (w 0x259e4b388c49097 0x25ae11f823b0b4d 0x25ce2f684011279 0x25fe22b845b0b49))) (q (q (w 0x26d637785bb1412 0x26de27483f516b5 0x15646bd826f034d 0x16dc2dd86d90ab6) (w 0x26d613a86ef136a 0x29944f0c62711a9 0x236c1cb89e791a6 0xe9c1ba809b09ea)) (q (w 0xe42a7853d12de 0x26d4377893d0da2 0x83c0fa49f38b76 0x16d41868ae30d2e) (w 0x153c01b89f30b6e 0x26d409986d1024e 0xc3613a86ef0b76 0x207c4cb89cf11b1)))) (q (q (q (w 0x14f446a88db0d66 0x17f42f2862309ea 0x153c368809b0236 0xc3420085bb136a) (w 0xc3636b82751276 0xeae32b83ab0b49 0x16922ddc34b191d 0x24ee32c800d074e)) (q (w 0x2c72167c2cf0fb9 0x2c01e83ad0cb2 0x26d6364830c8fbb 0x13cc27580ff06ad) (w 0x27ce32885ec81ff 0x28064998375127d 0x300a504c3ad127d 0x16f425b4a218ca2))) (q (q (w 0x288e1b685ec8b7b 0x289e0f482590499 0x8b23d5c0390f55 0xf4517c5510ca6) (w 0x2a823d5c7ab0f32 0x31c2519cb130fda 0x24ac3f14a378bde 0x28e61ba85a49257)) (q (w 0x1b0409587df09e6 0xeae1d580b8948b 0x28262a885531411 0x163459a816d10e9) (w 0x12da523c7c31352 0x79c64e4a498a42 0x328428f84e516b6 0x3f41b14a4b867a)))))) (q (q (q (q (q (w 0x34500896b09e2 0x2d40588071193a 0x154c25b84af09a6 0xcf413a86c90a9a) (w 0x192c14240719496 0x17dc48440b590ee 0x50454340fd91fa 0x292c2698cc69497)) (q (w 0x83c1ba8735149f 0x35c5ad87df09e6 0x328428f830f007a 0x2a6432b84370b76) (w 0x10de19e80710d92 0x16ec21b817d09d9 0x9a40388a990cae 0x35c499803c886f))) (q (q (w 0x16ec28b899109d6 0x1c6038826f086e 0x15dc5058a471029 0x23f4484885b01fa) (w 0x154c6a0893e81fb 0xeaa21bc0710aa2 0x10dc2dd8a0706da 0x13945c7407180e2)) (q (w 0xba1d5cca10a3e 0x10c4188825d1a52 0x13c406986c50c32 0x196458b8cfb06ea) (w 0xd2c1d580710b96 0x12ba21bc6c90a9a 0x3406c85bd1842 0x15341a583ab086e)))) (q (q (q (w 0x1b242a985510fba 0x356445540d9993a 0x1c436485cb01b2 0x97c52740d98aa2) (w 0x35c41f82690622 0x2e401e83f5069a 0x16ec3648009031e 0x5f43ef43ab81b2)) (q (w 0x16ec1d58a990cae 0x1c436485cb01b2 0x28f430c417d8d9a 0x1c40be805d06da) (w 0xf2038c6cb01b2 0x34ec3b940d9831e 0x19343cc8c9d045a 0x3594524407180e2))) (q (q (w 0x5f61f6837106ea 0x3e40fb83451b25 0x13c406d8bef0052 0x33ec1d683750012) (w 0x15442a987dd0b96 0x8b603886c90cb2 0xf21d5c4230d59 0x8b62a88553045a)) (q (w 0x24144768a53116d 0x1a2c40089970d42 0x240c1f5890887db 0x34fc1f688b511d6) (w 0x8b41f5c4f50a42 0x8b6364854d0a7a 0x23fc42e89c710ed 0x10de4bc889887db))))) (q (q (q (q (w 0x316c44e8c7b0869 0x30b40d883be886b 0x21c44228a2908d6 0xfb421b843510ca) (w 0x26ac4cb87f10f1e 0x34fc3458801100e 0x22844c588748363 0x6c447e890910b6)) (q (w 0x3e467c83630546 0x36c5f7819f1a7e 0x13c417485a71492 0xdc44af896b1aca) (w 0x2464e8a01073a 0x1c4504893f0fde 0x1b242a685530aa2 0x18cc43a40db845a))) (q (q (w 0x242442d88a11116 0x14f41f580da81f3 0x36e36586c90a9a 0xf20d8c345191d) (w 0x15dc2e9422d8256 0x201c38087f115ba 0xbfc55543bf9002 0x2424450887508d6)) (q (w 0x1a2c45a88eb1206 0x1b021dfcd3f077e 0x1b141df86230706 0xfa4364807105d2) (w 0x36e06d84eb06da 0xfb64828b6311fd 0xaaa06dc6cd01b5 0x1b2c36480db0a42)))) (q (q (q (w 0xaae01c8a4481b7 0x208a21ac923127d 0x5f4004840112ee 0x1c43648435075a) (w 0x36c32687f7193a 0x1b2c2a885530fba 0x13b40d8822c80e3 0x31a20bec773124a)) (q (w 0x1dcc65081e10362 0x1c40be822d8c9a 0x3543ef407181b6 0x21dc577885c81b7) (w 0x79c21d802e82fb 0xddc27483f516b6 0x1c42a883b1127a 0x79e64e86c90a9a))) (q (q (w 0x24e21d6ca9f0dc1 0x1c46488a2d0bde 0x2df460d83790d92 0x338c0f38cd501a6) (w 0x1c454f81e706f2 0x14f41f5872f0d92 0x23620f3c6c90a9a 0x225440089971602)) (q (w 0x1b1469f83530d16 0x1b24038854d05d2 0xd94587435383ce 0x3354698805517de) (w 0x1c4364835306f2 0x1b241f581e70aa6 0x79e365854d0a7a 0xa4a1a9cc3d0d15)))))))) (q (q (q (q (q (q (w 0x188c2be436580fa 0x1c469f868b1532 0x1b1436584eb07d2 0x188c1df43eb83ce) (w 0x1b2417483eb0d82 0x13ac01d8a9b07d2 0x79c36283450d96 0x35c1098c9087d7)) (q (w 0x316c46c42139282 0xefc4008acd132e 0xba444a8d3f0d16 0x1b1410983e90d92) (w 0x79c27584ed07d6 0x79c275836d00e2 0x13d43ea42138d96 0x84c36583bf8a42))) (q (q (w 0xfae22f8a408427 0x986130817903b5 0x1b2c48186251465 0x23ac47a86c51212) (w 0x1b2410988b511fa 0xf6a0f3c1e700e2 0x1b340f3421383d6 0xf6e03888d083cf)) (q (w 0x154421ac7990079 0xafc434443b8aa6 0x2254400899711aa 0x10ec34586c511b2) (w 0xafc44844e583ce 0x2972274c8b310ca 0x79405b837b0296 0xb9403e82c70356)))) (q (q (q (w 0x44408788350026 0x3c37d891b0272 0x24dc3a181370742 0x19a42b483bb0782) (w 0x2d7c304846b0832 0xde440688cf11aa 0x20043b489970b9a 0x20243dd87ff0eba)) (q (w 0x236434588070f1e 0x7a42f785e8801f 0x13d465084e30d42 0x1c444a800f05d2) (w 0x13943458801132e 0x1e6436288d90caa 0x1b241ed822503ce 0xf4454853d0a9a))) (q (q (w 0x235c36585530aa2 0xd14360400f8d92 0x3c0f3810f8caa 0x52e35088f68273) (w 0x79c0f2c2750f55 0xebc24387f283d3 0x24941ff80ff0a3e 0x3fe00781e700e2)) (q (w 0x3c09c85150079 0x2a321bdc1e901fe 0x1a2c40387f108d6 0x13a431188cf11aa) (w 0x1a2c400899711b2 0x7a60f486c506f6 0x281c174437b84d2 0x236429083a1985e))))) (q (q (q (q (w 0x1b240f3800f03d2 0x284427a83a0875f 0x3c0f483af11e6 0x3e364807103ce) (w 0x1c61bc8a8305d1 0x19ac031862b0e15 0x233c23586690c02 0x1fc44008997112a)) (q (w 0x18e46a868b100e 0x22cc300807118e1 0x20044d5800f00c6 0xebc01e810d0d16) (w 0x1b241bd813901fe 0x3e36686cb03d2 0x235a031c10f0079 0x26da007c6c9001e))) (q (q (w 0xe9c2d683770482 0xd2c007893d071e 0x3fe53a851c80e3 0xb401582770a6d) (w 0x2b2209cc00f0726 0x1d4c66982850412 0x239c47f8c7110e2 0xd8c15185d911e2)) (q (w 0x77411c89ab0e02 0x13c45ad880107d2 0x15c08080d30d16 0xd2c1da84b70a3a) (w 0xe3c54f86c51a7e 0x3c1888275001a 0x9a4038813904ee 0x1c62a98551007a)))) (q (q (q (w 0x4e601583930a39 0x30120d2c1a504f1 0x1ecc13c41e78b8a 0xdd400581a503ce) (w 0x130c6b28afd080a 0x1c436484af096e 0x154400781390906 0x69654f8d1a8273)) (q (w 0xf0c5518d150d5a 0x342598b0f17de 0xde41c784ad19aa 0x1c42a9800f0272) (w 0x7a602784b68273 0x4e40f4805519a9 0x4e61d3837680ab 0x300a0f4cca911ed))) (q (q (w 0x10442b142398b72 0xdd458a4279882e 0x88c1fa80ee8697 0x8ec120800d1276) (w 0x202c135828d051e 0x3be00786c90472 0xa2c12c823d06c5 0xfd4017828d051e)) (q (w 0x3bc1a581e7196e 0x6bc6b2814918da 0x1c42a984af096e 0x1b24007805504c6) (w 0x32da038c6c50c32 0x3c02a8071071e 0x154401e805504da 0x29b459c40558aa6)))))) (q (q (q (w 0x1c669f8b3319f2 0x32da02ac3bf00a9 0x1aec02a40ef8272 0x8044b1822080ab) (w 0x1b2402a88d683cf 0xc8c5518a8a80ab 0x8e612785f28403 0x114468a86c50349)) (q (w 0xde46798a9b0cf2 0x13ac4a0800f0a3a 0x8ee02a84ed01a6 0xd8a11ec5bb0079) (w 0xc440a080b3041e 0x1f7c1ba8afb16b6 0x8f41a680d709e6 0x328454c86570906))) (q (q (w 0x2ce00784c30a3e 0x5f447b84530d01 0x355211eca9f1a7e 0xaa44ba425982c2) (w 0x8f643b888d047a 0x276c3e182590b19 0x2a7c69f8619047a 0x1484261803b0906)) (q (w 0x8ec27a85230a3e 0x8ec059826f001e 0xaa4413425980aa 0x34fc11e888d08be) (w 0x23dc47f862510ee 0x116465f423d920a 0x6411e81250cbe 0x8f654f8d3f02fa)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224854557343762),(7,140202431127752),(10,64473561576999749432685049346540142616),(11,1144050660432199899),(16,881516070650818640474148347932),(17,1049465171914481850),(19,7969853728537095381128),(26,222656339492894),(37,106663500767381),(38,116558635663509),(40,12215083159),(42,77077876491553463546372309),(45,6896299072637069608335755486527522),(46,129758010237125),(47,6896781870461943915549504374538260),(49,1148547112495595678),(50,9372026982009962094644),(52,12544222866021097578525),(56,5111781310923889568309403345428572),(58,1148549312391266462),(65,139654890201318),(67,11437553313642614874137),(69,1144037462735388731),(73,107212988154007),(77,120960977551519),(78,1080956277935153192),(79,1342130966160039973),(80,986405429872664729),(89,2843671722769503219462202874976350000301416597),(90,93096586080079896291770388),(92,8191340770308690239662),(95,76171182144862937220243660),(98,544982288182976537),(99,14056842373115293614154),(104,815246651652620424),(108,8523382158137434161310),(109,70730351788226114873450643),(114,1342132618984276011),(117,15385025956970251067428),(119,8523305599692615098514),(124,623996740063656315077446795377),(126,623996741834543746153563750492),(127,7221082576899996534576516497768546),(132,15906611389),(135,140203504943279),(137,210015244001311),(138,1270064574820999191),(141,1135030266232471725),(142,14094708658021329199135),(145,534845714274290528294783828104),(146,140203706269879),(156,1040442578087477443),(157,12986944728738600034329),(158,15237924896088834007138),(165,14020660529576442380380),(166,873797844385079445),(169,1080956278068961333),(171,102266259726501),(173,102266125508775),(174,1062944631157973128),(175,71939609590682877617750162),(177,576945347238037414244772921492),(180,9298240007367009075354),(187,76775645045663053291045066),(190,76168968220261088685293666),(194,8670969634171584471212),(195,1612358492499599401),(197,1612350795918204963),(198,31132976175410885589000222),(199,1040451924338966723),(203,6789190041979644567688),(210,9298240005718479413316),(214,69827377897575),(215,986405429537317021),(216,140203236507823),(218,3542202753600092225566),(220,12765570287955625025562),(221,752757008528485587979675664392),(239,67103500542409780936212632),(240,1071985918628978861),(242,1148547112294326459),(243,3320792278522405650501),(244,114857251103393288100937830),(245,1080995317913796767),(247,1058459173606678686),(254,1062978719441445059),(256,5132043911673007533475435790975131),(257,114857251076368393546211388),(259,1657386792661942317),(264,11476992165),(265,77077876491556762013655195),(268,7010609525906256240800),(270,990909029500354713),(272,1486237360290619461),(275,1076474123549687954),(276,115463336817676664395079716),(277,1711436583582261277),(278,77077692010600827922899157),(280,1080992568865448047),(282,13135613054937746448420),(284,13577600844111335506027),(285,42374010723372716198720783134454349945),(286,190836675097118613060555683780835846327101289659334777),(290,127006881996971),(296,13909417057456738754619),(300,23295358752926607197903715654484866569072492585081),(301,54500619694764619603040166026785554456),(304,72846340749793457857699976),(316,1585320401457225797),(319,544966344794513428),(332,104576178997238185388007450),(334,9150648038180068745413),(341,631421359755932199252561453215),(344,1720444883556851791),(349,4132421980222996709406),(351,1711436585461309493),(359,1121523314298626201),(366,911215751445790204091615789096),(371,128656485163167),(372,74961665948361060144152757),(377,13135613073079688339529),(386,1711436585461260333),(388,2804179850670448672796),(390,1144051209248342203),(392,13691756731),(394,139654688800998),(395,1715931938080702534),(399,16980213949),(400,139104127639741),(402,138554371817629),(409,13825990843),(410,594280738954618922648581677114),(411,7748766872050261587590893558546460),(417,126455917600820),(420,8191340768109130113186),(424,195719647174733),(425,66527702081604),(427,8191340770857976283292),(431,9372081028507381694548),(434,7859159753297432445081),(438,13624737989),(439,67103500542409780936261790),(446,195717969240100),(447,8855473082259450224692),(449,67103500542409780936302778),(452,100063678767145),(459,623994323983093685673897484412),(461,130306356609221),(463,9372081028507381792864),(469,1139531665762771132),(470,1053968764762947652),(475,27985068067),(478,131956831281259),(479,8855491119204122927225),(488,22971509232241996432949276),(491,123159530414173),(492,100066833408057),(501,8892393620595224207441),(502,109417084915129651676692554),(517,229256563843149),(519,7343049350197241128486661276581930),(524,1711436585461309485),(527,986400480124199067),(537,9335047917223353327768),(538,9408897943914652590238),(539,114856217842503288603115616),(540,1657386792527847503),(541,1148547112562811067),(542,76473229051252265683689636),(544,68623971425746554798507030023783464990),(548,123159329726664),(549,114912388505794),(558,123709890977964),(560,14020606462196490149980),(562,777516413555760094552778883098),(563,846776247090700436),(567,479136183784248833237107495046275626401817),(568,8707921669112951423148),(575,131949516382244),(583,218259165700130),(586,326709956828387455570597242065455250464862),(588,1076488967493869762),(589,93090719587568061665157156),(598,8634062631925674623125),(600,9298240005717875466361),(607,1013427025690697876),(619,999919527357005975),(636,128106796474565),(652,9371999958214516793416),(653,7822257256847622438975),(654,66498779297111294199693458),(660,123709890928812),(661,106663836426386),(662,139103322218668),(663,139103053717676),(666,1135030266232520916),(676,71333560148283137287602345),(682,139653010940122),(684,139653010940079),(688,14094456522966945349726),(691,178675740147740),(694,1062978718233223341),(703,99517077889177),(704,986394981894955163),(705,1878069770264944722),(708,72241951798120116749811859),(714,9187437915495692705928),(728,2039934),(733,1148544913472184495),(737,1144030867007455301),(739,122060488286283),(740,1724947384008187989),(743,7139648369265717935296104966094872),(744,11363464596172608577555),(749,959373385405841557),(761,13577366650333441122352),(762,13577312605488443662409),(766,1135039063399309484),(767,940872817863847750216039440414),(772,1711436584387567645),(775,1035932929870848162),(777,9372026955621683495024),(780,138554573168874),(781,1144028117624897718),(790,8560194570494699405465),(795,1603343596663513133),(802,8707912662465063354581),(804,132507192058014),(805,1135006073419169829),(813,112161730027669),(814,195720250826797),(823,1769969082939154453),(828,131407344656581),(829,71636677060415880300822680),(831,8818597631606459564179),(832,108208159095515022501929030),(835,28253634642),(840,128654940856372),(843,9187527991886756577440),(863,8191345281054673428652),(867,76776087821502986899406904),(879,26106159122),(881,216058464321554),(882,26374594578),(883,218257487577106),(884,220457182003228),(885,224855362748446),(886,1080992565509857332),(887,2040038),(888,3481897),(889,67103537305263849730162838),(890,1062978718233215141),(891,208915598319661),(894,9187383865151929393300),(895,213310356422684),(896,3416427),(897,217708402933788),(898,220457316237342),(899,222656205258780),(900,8818115693112566972478),(901,213860246470686),(902,3088747),(903,217708537167902),(904,3137883),(905,9187518980837935972488),(906,8892186430823445373088),(907,900822185760301114),(908,92367097372725),(910,3252503),(911,1080994218401947820),(912,2039932),(913,6369414459848786694576364610297875),(914,3219739),(916,139104060408012),(917,990909029164490907),(918,1486240109874995269),(920,3219749),(921,208922913775708),(923,3252519),(926,28110329485885850555613224),(927,4685981960860928294960),(928,12101573072443377524744),(930,3219755),(935,12544200348022960726045),(936,1080994217730908366),(937,3416373),(938,574473698252265855907775398024),(939,1720444884228071486),(940,98966449619093),(941,9335052420823920246940),(942,3383607),(947,3383611),(948,3416379),(949,14316384837781590286364),(950,3383643),(952,4575134837390646280220),(953,1148547113099706558),(954,9298240007367345021140),(955,1071985918628880557),(956,3416411),(958,3219781),(959,3252549),(961,1751943140833026114),(963,3252551),(965,111613651992722),(966,1720503709039730782),(967,3481929),(968,3187019),(969,3219787),(970,3318091),(972,1148547112294113455),(974,572019282264277054),(976,544986138151632969),(977,3449173),(978,25703686200),(979,14093884491596093153335),(980,27985199186),(983,1603343596932210761),(984,9408897943914652590239),(985,100617059377302),(986,9408897943914652590254),(989,3514721),(990,1058466322244468931),(992,544994935116857380),(993,3449189),(994,3481957),(995,9187523480589272662152),(996,1139541563380416668),(997,136904701452441),(999,12986944728738130272281),(1000,1058466873409659034),(1001,3383659),(1004,3481963),(1005,6247192632819481706532259590553620),(1007,8634076146023695663258),(1008,1121515067961434281),(1009,594281344819634416248291901576),(1010,3187055),(1011,1121523315104096440),(1013,70124486763723117825433736),(1015,1044962120968954014),(1016,3481969),(1018,4706088536082561923127191480320136),(1019,8781708647608557986005),(1020,11363577185613537116185),(1021,9298240007917838893258),(1022,909835989534654610),(1025,3088737),(1026,628949710917721055763960397918),(1030,76171182144862936817508547),(1032,1720444884227596335),(1033,762626076966171254961583095862),(1036,1720444884227678255),(1037,38387564232380472663433271),(1038,37782510954696409239478325),(1043,4464621033075992297528),(1044,819747501359702073),(1055,999919528095088794),(1061,900812289283104805),(1064,138554573168797),(1066,139654890127590),(1077,118761551593629),(1099,76170591758970140204040388),(1106,9371508999878261571646),(1116,70125077064037075755761816),(1134,1008926177526521949),(1136,9150593986731289845845),(1159,959377234703327385),(1160,1040442027928903849),(1161,810731503931039785),(1162,66527030820920),(1163,71334740911058234872725699),(1164,187475122028636),(1165,215509513912350),(1166,209464213651524),(1167,1008922878186094661),(1168,1720444884026351671),(1170,1148547112361484495),(1171,139104127639708),(1172,3137657),(1173,4868352778576129060271875627196552),(1174,127558852665510),(1175,25692477869176789232009237),(1176,1062978719374139562),(1177,127558852665547),(1178,2804125800877313556508),(1179,216059135492124),(1182,1589435),(1184,999920078253678739),(1185,616564264678144460515865600166),(1186,3481959),(1187,8264952076524132671509),(1188,1603407919570575428),(1189,8265096218101628436561),(1190,9372026982012914884704),(1191,130305752391836),(1192,16040845503),(1193,3121515),(1194,1630371791967707210),(1195,122060556427291),(1196,1121523314097201315),(1197,1630365194897940522),(1198,131404995608734),(1200,1040445326933655747),(1202,13691756725),(1203,8855491114250145751124),(1204,8560329692229160845480),(1206,3383655),(1207,76775645036654204835971270),(1208,544968544019193876),(1209,1071985918628815018),(1213,1711436584387829820),(1214,3088753),(1215,127558852796623),(1216,3088743),(1217,544996034964373574),(1218,3383679),(1219,3137913),(1220,4686017992406457630776),(1222,1121523315305259177),(1223,3416405),(1225,544968543952085028),(1226,1720444883154198590),(1227,3416445),(1228,3121529),(1229,594281344819634415148780257416),(1230,990910679573176515),(1231,71032583243118775708663964),(1232,227057674731582),(1233,1603350194404778020),(1234,1585320401457225760),(1235,210015244378174),(1236,3449209),(1237,3416421),(1238,572023680512278584),(1239,71939277558298949392384158),(1240,210015244394575),(1241,11363613216609780801565),(1242,136903896236219),(1244,113262516822174),(1245,69827109437502),(1246,1071984270166646953),(1247,1612358493171146790),(1248,196819494158374),(1249,196819964190790),(1250,1612358493171146822),(1251,1603343596931948585),(1252,1144037463138140328),(1253,138554169589859),(1254,1720444883556876367),(1255,208915598811228),(1256,999919527558463685),(1257,12987016787982039982112),(1258,11585118262331840045082),(1259,2039920),(1260,120960977592474),(1262,3137917),(1263,11585118262331840045098),(1264,131949919068267),(1265,999920078253432979),(1266,8302007703607811686536),(1267,8855491067520767213660),(1268,69827109306430),(1269,3407993),(1270,3121273),(1271,544982289659494420),(1272,8560118007651766665352),(1273,1058472919582498986),(1274,8781695141206379839646),(1275,65289410679062857379946644),(1276,1071984270166581411),(1277,70126220762173494508462216),(1278,8560329682332281020552),(1279,38388006954229444257472567),(1280,1044962120767660190),(1281,945824577541351404649922805790),(1282,68727597793372),(1285,208915598762076),(1286,1603340847549161545),(1287,12544200348022960726041),(1288,68727597834332),(1289,206716306628633),(1290,1071983718397690025),(1291,11363460092572981239833),(1292,195720653922372),(1293,208915598762044),(1294,195720251088973),(1295,13624737991),(1296,1058473471284469929),(1297,1071985917353828522),(1298,1603350193397932105),(1299,71939757092565227463319718),(1300,13577312604388260913200),(1301,13577312605488510935113),(1302,626468994619286449688080244892),(1303,9408897943915122516155),(1304,38387564223372724861124644),(1306,195720318378020),(1307,195728975388740),(1308,1071984270166810819),(1309,544989436686442532),(1311,1720444884228071518),(1313,1531274456948449353),(1317,7010609521507941212313),(1318,12987016787982040137801),(1320,11363577186163292930073),(1321,4464621025928227291209),(1322,13135131245652913725538),(1323,7969930299079226622021),(1324,71032915230477703850606754),(1325,126038486647585534447624233),(1327,1974368),(1328,572023680713678942),(1329,563016481123303480),(1330,4686036005155968368732),(1331,4686036005156035477596),(1332,628946084214071732561180844234),(1334,563016481458847800),(1335,1711436584052023349),(1339,1711436585461702748),(1342,2877899259225504448536),(1343,28254863416),(1344,1585355586030780508),(1348,1720475121737383995),(1349,102265185861787),(1350,1657393389933281360),(1351,1891580569482674205),(1352,4612194985665668808784),(1354,1603343596327903268),(1356,140203706269883),(1357,128656686538949),(1358,563009333626634322),(1359,15705358435),(1361,131957302050973),(1362,11585127268431583174682),(1363,107606351922296704683540516),(1364,167680758104094),(1366,1711436584387780668),(1367,196819964190758),(1370,123156108107928),(1371,572023680512303195),(1372,8670825501939333439642),(1374,1711436585126076507),(1375,13577312606038266601520),(1376,60755311598650549368701076),(1378,1053958868621434964),(1379,767545796013791509567739592732),(1381,1711436585126076493),(1383,940910601334190783687191593080),(1384,1878060424416108612),(1385,13135613063733839470612),(1386,29017651170518961221894172),(1387,1720444883153936415),(1388,1720444883153903647),(1389,1396176911138742319),(1391,1711436584051974173),(1392,1711436584387518493),(1393,1004406083547381919),(1394,132507057873052),(1395,990909029164687507),(1396,132507192090782),(1397,65289410679062857581273236),(1399,544994935116832809),(1400,71335294313361752313847966),(1401,65289410679062857581273238),(1404,122607761547410),(1409,1720444882952609847),(1410,1711499815500619836),(1411,195720318378052),(1412,9298240000219713241181),(1413,14020507397294648033377),(1414,122608030015637),(1416,115461271264297046370148446),(1417,15385584476995955048555),(1420,8781708636061336715426),(1421,1058468521871622306),(1423,1008928922883293336),(1424,89464975092337560468619289),(1426,34155733437280435375947804),(1427,279803768318201326599965736985),(1429,8560293671679284551816),(1430,9408902456310104449197),(1431,139653010899039),(1432,1720475121737252923),(1433,819754099503210553),(1434,1693453527530406009),(1435,544994935720837156),(1438,1884259),(1439,126458065084500),(1440,1531274456545771597),(1441,1531277205324841037),(1442,136903762026520),(1443,6287821823397080316826902111387666),(1444,25390246315180194898550802),(1445,1603350194001715241),(1446,38386272807148185243189276),(1447,1008921229187940551),(1448,1044962120566325414),(1449,11437553315291949621270),(1450,14094708658021329199151),(1452,8855491107651666583633),(1453,918838790138970266),(1454,68727597793340),(1456,12986944728738533318729),(1457,1630365194897940554),(1458,229255355785283),(1459,111225861386506745001287753),(1460,4686017981958144327735),(1461,8781690615065019236521),(1462,76775645059173299799933110),(1464,213860716535842),(1465,1720444884227989583),(1466,8120975442),(1467,1769967986112372780),(1468,8855473106448706035808),(1469,14093884491596361588791),(1470,128657827389637),(1471,1603340845535633449),(1473,563016481458888789),(1475,1711436585125978189),(1476,8855473099851636269140),(1477,11363577187812761837597),(1478,1071986469458256035),(1480,1917027),(1481,1603340846676647972),(1482,14094897809208430526543),(1484,229253677883459),(1485,164712784203381060304669810682378391371804),(1486,6896259451301740873991538648252436),(1487,14021128846211247677481),(1488,1751970081485447198),(1489,1878217105225719842),(1490,1589431),(1491,216059739791394),(1492,1630372891680661546),(1494,181974409265182),(1495,3136320334183736295454),(1496,119855156830301),(1498,508965588677836870),(1500,115457101678586854822494238),(1501,1121523315305283753),(1502,90069069184355891866329122),(1503,13208364209366475989071),(1504,1531292598890307604),(1506,15386052784834734522439),(1507,115461271246282647860666462),(1512,520009945263184042463282894520155323465752),(1514,1085498367583641769),(1515,208915598368813),(1516,63478344985927296229721284363619360796),(1517,1062978720179380399),(1518,1765480878152605755),(1519,14020939695025891532845),(1520,855784545857093782),(1521,1387139475112747028),(1522,1067454278904684692),(1523,10847144907794861588519),(1524,544982287713116185),(1525,1603350193397997645),(1526,131405465313438),(1529,8121049170),(1530,130305551278274),(1531,995399983804268701),(1532,65591236323615140064993429),(1533,563012082741248068),(1534,544997684500004920),(1535,76171071441878296795906217),(1536,623993719630913892841554297004),(1539,229255489929253),(1542,72845197051658138817970329),(1543,23576045938032805247467550),(1544,70126184012814281074090120),(1547,14093884491595489140783),(1550,1711436585461571669),(1551,563012082405703748),(1553,208915598680141),(1554,195721459228708),(1555,66527030706212),(1556,114856808354489731648561244),(1557,9298239979326844903516),(1558,66528037658660),(1559,1058467972988494019),(1560,1720444884227645487),(1561,1711436583582212125),(1562,1121513418693992617),(1563,1747458785142210588),(1564,1585326998728319008),(1565,878300893853974677),(1569,1720571878760570927),(1570,195720317820963),(1571,113263322398919),(1573,628949711139100022139682095230),(1574,1878034033720860708),(1575,7859218298442515480729),(1577,990909029500002452),(1579,71939757133108620098388130),(1580,100067236446375),(1581,1711436585125765173),(1582,1720444883556900943),(1583,878304192523108507),(1584,12987079853770187432016),(1585,11437553315291949621286),(1587,574473699432992604957456220296),(1589,9298167941526634266821),(1590,131956429430987),(1591,9298167940976408666268),(1592,195720318345284),(1594,1080966173539803194),(1596,8191340768108593004690),(1599,1878214906202464290),(1601,70126220762172394527023240),(1602,873787398823288983),(1605,6715425557287482589209),(1609,860282098304696475),(1610,8707921659766498492578),(1611,986405430141468826),(1612,8560329690579020873890),(1613,130306423758996),(1614,140202699612334),(1615,103915929772194),(1616,121510733455532),(1617,13135468945795038224429),(1618,4021732515179359797276),(1619,990909029500002451),(1621,954862088324022309),(1623,2089072),(1627,13020602514),(1628,1589429),(1629,131407411994782),(1630,13825990839),(1632,7010591510957521100953),(1634,990909029164458135),(1635,7969952814327376576658),(1636,70125519893996081396629640),(1637,215506963595273),(1638,6936804533563641110676),(1639,8560212598639050645640),(1640,14630428755),(1642,1053963273782206618),(1643,8892371076208338976904),(1644,563016481458896932),(1645,544996034964029478),(1646,29017651170518961557438492),(1647,102814740316309),(1650,195729177788484),(1651,229264282435652),(1652,136355549888580),(1653,4685981960310501318729),(1654,990912328102043799),(1656,139104060407995),(1657,8191345281054807646370),(1659,76775644937549720843518036),(1663,76775645036653097337471014),(1664,206724830904422),(1665,122608030023835),(1667,8670969634721742831774),(1668,9372081032906099441784),(1674,130857387475107),(1676,1607853793696243765),(1679,13020602530),(1680,66527702114372),(1685,986394983572717723),(1689,126452360945775),(1690,1720507014486941758),(1691,72544183090872744565268586),(1694,4464621031424040296501),(1695,138554573144173),(1698,8670969634721742938274),(1699,120960977461407),(1701,13135225826743652696132),(1703,70730278001244872233148578),(1710,837768498012176421),(1711,1071983718196240553),(1713,819738703185780789),(1714,990912328102264981),(1715,7859231816388424515733),(1717,11585118260682169860122),(1718,8781713157804248031390),(1719,990912328102264988),(1720,107601113317211693811941429),(1721,129758144315567),(1722,138553499222109),(1724,1873559574775955504),(1725,127008559980710),(1727,113811936993429),(1729,886420080894709274208111444020),(1731,14094393464882962882654),(1732,131400163336286),(1733,15704498285),(1738,13135135721761327120452),(1740,9372026984762365960366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438119 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f411d85210961 0x15411d85210986 0x12d40598259001e 0x8ec02a800f0986) (w 0xfa40ee85d68167 0x2004279870116b6 0xf4345834d01ae 0x16ec69f851f11fe)) (q (w 0x148454c86570c46 0x13d450280550476 0x8f611d85211a7e 0xd9c1c587830ef5) (w 0x118c23489450d02 0x284c4138bfd100e 0x210447b86251ac6 0x23fc48288ed10ee))) (q (q (w 0xed42498a051a7e 0x148469f84f5001e 0x9bc059823d0476 0x19e432b80b88167) (w 0x223211ec5bb1532 0x23fc48288771a7a 0xde411e83ac84b3 0x148469f80550166)) (q (w 0x254c4aa40b38476 0x13cc27a83e914ee 0x195c01e80d709da 0x240c2dd8a990c46) (w 0x255211dc6c91212 0x307c40b87d903ce 0x3fa11ec57714ee 0x34c4aa87d70f86)))) (q (q (q (w 0x13ac276894107d2 0x19ac231823d09ea 0x23d43128b130fda 0x17c436289090476) (w 0x23f448188eb0aee 0x1b2424984d50166 0x9a402a800f076a 0x3fe10e81de8167)) (q (w 0x3fa10ec2d115e5 0xfb211dc00f00aa 0x34fc4cb87010d42 0x3452191c9eb04c7) (w 0x2c202849908a2 0x8ee1df823a8697 0xd3622883750fbd 0x8ee364823b11ad))) (q (q (w 0x19e430c805d0b49 0x8ec54d84510d8a 0xde40d2805509d6 0x27d21b3c6c50476) (w 0x6c430c805d0556 0x3c11d86c500aa 0x5741e385a88557 0x1f7c06a800d0336)) (q (w 0x1c41558657007a 0x13d430c805d071e 0x6c411d83671942 0x3c02a86c90d8a) (w 0x354138800c80e3 0x49432b803d0fbe 0xe3c02a81b100e2 0x30a2038c00f0476))))) (q (q (q (q (w 0x57669f8259123a 0x9cc0f5867918f1 0x1c454f815d024a 0x154362836709ea) (w 0x1c611d83790166 0x17c4362891d159d 0x1c447e89030aee 0x2cc364823b06f2)) (q (w 0x19b458988fa80e3 0x201c38087f107da 0xd8c127868b1002 0x1b04311828b051a) (w 0xe0c25b83e9156a 0x243c02a84eb09da 0x34fc0598071001e 0x36465c41258d8a))) (q (q (w 0x5760d886c1068e 0x3be27980d501dd 0x4d441483610a91 0x7e440080950d1e) (w 0x139c1a582630b12 0xc641a380ef07d2 0x5743118657007a 0x49427a8ca10a3e)) (q (w 0x3c48780550362 0x1b1430c80b300e2 0x13b4109836e824b 0x8ee05980550427) (w 0x9ac01e83571a3d 0x9663608345068e 0x19fc63c83e90645 0x15412c862303d6)))) (q (q (q (w 0x1b140598071035e 0x49411d851f09ea 0x802092c07104ce 0x148427684eb05ce) (w 0x13ac4998a9a835f 0x80654584f283d7 0x13cc10080d5196d 0xd2c136878a8403)) (q (w 0xe3c0f585230402 0xe4c0d7861900ba 0xde40d241eb801e 0x1c40f58393035e) (w 0x3c09280550166 0xd8c3f68238824b 0x188c146828b1626 0xe0c25b8ab50d82))) (q (q (w 0x1b14484890309da 0x696364800f121e 0xf42e983e901dd 0x205c31186570fb2) (w 0x69427a8a7702ba 0x242469f81b10aee 0x2cc47e89030d8a 0x1b240078055024a)) (q (w 0x118c54840ef80e2 0x14842f88909047a 0x23d4312821309ea 0xed424984d501de) (w 0x23ac4818055001e 0x1b24059812511fa 0x1efc09e84ea81df 0x189460f894909ea)))))) (q (q (q (q (q (w 0x6bc47a85f11212 0xde41c981eb153e 0x49447e890301de 0x1b2402a80b300e2) (w 0x10d402ac6cd001e 0x35b2038c5530aa2 0x2ce006802902d2 0x1472077cae7196d)) (q (w 0x130c25b87590166 0x322c41540b3895e 0x13c05941259ac6 0x3c36285530aa2) (w 0x1c425b8d650802 0x2ce64e80550caa 0x12dc6b28401196d 0x1c402a80b315ce))) (q (q (w 0x327432a87f680e3 0x3fc038c07100aa 0x15461780ef001e 0x43c02a40b380e2) (w 0x3fe51787b481df 0x31e207cc0f91205 0x2362087c03907fe 0x3fc4cf413d88c2)) (q (w 0x30ac46b415d80aa 0x148407780ff09ea 0x1b2402a80710166 0x32843bb8cb681ff) (w 0x6964e188f682d3 0x270c47986010295 0x1ef465b414b834a 0x265c4a2814a835f)))) (q (q (q (w 0x52e3458801100e 0x18042ba83170d41 0x52c481890911ea 0x5a431181af073a) (w 0x8b429084f50d92 0x3fc02a80710166 0x27e2038c0ff04da 0x57c64e800d078a)) (q (w 0x2ce2a985510c9a 0x7a207fc60106a5 0x1a2c400899706a6 0x23d468c8c708297) (w 0x5a643a88a11212 0x346b685ef0296 0x154c2a88c9d0caa 0xe3c05986c50876))) (q (q (w 0x1540388379001e 0x13e40af40b38d92 0x19344928d470fde 0xe3c02a822d0ee6) (w 0x1520a5c00f0726 0x2e32031c0b300c6 0xbfc325415f946e 0x360c2c789711aba)) (q (w 0x20044d58b330aea 0x6be59a8807128a 0x5b432589cf10b1 0x13d42ba8d830b1e) (w 0x188c0d7805718a6 0x265c4a281e902be 0x2cd440088071356 0x24ac017801901f2))))) (q (q (q (q (w 0xe4c1bc84c30142 0x107c41f40a18046 0x5cc12f81d481f3 0x204c0c4884e82e7) (w 0x12ca0d7c829066a 0x13d40b981b187aa 0x60446c813d035e 0x7a40af8623155e)) (q (w 0x26ac4cb8753128a 0xde43458801100e 0x4f61c980f90046 0x240c484860102d1) (w 0x52c36480a082bf 0x9c436287b10166 0x1c41c78063001a 0x4f2050c055001e))) (q (q (w 0xa40af80a10102 0x1ec4006827101f2 0xde402a86c500c6 0x2cc0a58393071e) (w 0x18e364800f00e2 0x2cc0318a2f021d 0xf4c2d2406380aa 0x1fdc65340818786)) (q (w 0x18c2a9803d0caa 0x28600780550aa2 0x1fdc02780810965 0x154c01e8655001e) (w 0x3fc451404f8aa2 0x27442e4081913e 0x7546b381b0813b 0x2ce1c9838f144e)))) (q (q (q (w 0x1804222846f1079 0x166420d89b315aa 0x60461588d90b2e 0x5b404e825d0166) (w 0x8941da849310d2 0x20440487bb0ea6 0x1a2c40389451002 0x15d4613820b02c2)) (q (w 0x21da040c37906a6 0x2046b188730c02 0x13541a9857514aa 0x20044cb81e91356) (w 0x2cb2040c3790d16 0x2042f78ca109c6 0x1954003834506a6 0x20044cb81e90a7a))) (q (q (w 0x284027815f0d16 0xf43cc86c50d92 0x1542a880630aa6 0x9cc0388379001e) (w 0x13e42d6404f80c6 0x24946a389b90fde 0x15411687730c9a 0x3ba040c00f0726)) (q (w 0x13d4615409d809e 0x7940af80d509da 0x13c040805500c6 0x18e364807106f2) (w 0x18c683852302b9 0x274362804f00aa 0x1c41c78cb7009f 0x1b34027826d001e))))))) (q (q (q (q (q (q (w 0xd34279400f8d96 0x1563d788a8809f 0x214a031c94b1189 0x1c6473886d138e) (w 0x23546ba8a1111b1 0x235c365800f0d8a 0xdd463c400f8d92 0x1f2435489e28103)) (q (w 0x31b4664409d8bce 0x2ce39881708143 0x24b206ac38713dd 0xaa443440ef8336) (w 0x5540d440f99102 0x284446a40ff8c5a 0x46c2fe8470821f 0x232450888c4827b))) (q (q (w 0x5762bb8a9c8297 0x2e1a007c6cd001d 0x28c4485415f8c0e 0x2c420b4cc2d0aee) (w 0x240447e868b130e 0x26143c688da82e3 0x3c29e868b0ffe 0x2d8a0b9c8d711aa)) (q (w 0x1af409a41af8c4e 0x316c43041b18d76 0x123c56a41e590f6 0xd4418387a90e06) (w 0x265c2bb8a0b1436 0x26ac61281670cba 0xad402c828483d3 0x806097834e83d7)))) (q (q (q (w 0xecc109c009012d 0x5d40cc81d6845b 0x8e60068199812e 0x2c640b8847f11ad) (w 0xe9426b8663165e 0x9a457c800d06ea 0x584264826d04ce 0xa4c23386fd15d6)) (q (w 0x99412e835b06c2 0xdc04b423b85a2 0x8f613682670352 0x6a401d80370459) (w 0x18b40aa823c845b 0xb4400c823b03b2 0x2594666802e8477 0xf8c0a28425047b))) (q (q (w 0xb4400c8aeb07ca 0x7644dc836284b3 0x98e01d803704ba 0x7641b1829f0351) (w 0x9b404b428b84c6 0x120c01c8267051b 0x1aa42f2429f8992 0xe433186dd19d2)) (q (w 0xde41cc8009012e 0x994050829f07c2 0xbc131828b0216 0x1324168801912ca) (w 0x132c05380a90986 0xa7e028817502f2 0xaae46e84f711c5 0x16fc23e823b07c1))))) (q (q (q (q (w 0x8ec66742e78032 0x25c0978a4b039a 0x29c00c831d04ce 0xc5e0ba826d001a) (w 0xc5c1c682e710a9 0x5d4053826d001a 0x554145896505cf 0x9942df8c0d0c5a)) (q (w 0xc5e05482d10032 0x292c0e6823b053d 0x99c1368097025e 0x8ee05382e712ca) (w 0x20044cb8aad11b1 0xd7c1cf8d090d16 0x8ec14982f9063a 0x130c26484cb062e))) (q (q (w 0x235a11dc2d1014e 0x43e46c88dd021e 0x130c36286cb001e 0x8ee11d84cb0992) (w 0x64641838d1a3d 0xa7e11d85b905a2 0xea4173c47307c1 0xc8e0df85a8862f)) (q (w 0x4bc0068363074e 0xa4c131803d011a 0xb4400c8c830152 0x2a6053823b0b72) (w 0x23400683a7199d 0x67c12e81d8866b 0x6414f83168697 0xa3214fc23b0b72)))) (q (q (q (w 0xa4a1a6c5b913fa 0xa7c4b2834d0646 0xd2c053803d0752 0x64168823b0b72) (w 0x2a419a8964814f 0x16e464180a70072 0x29e16880190476 0x2a64b28219005d)) (q (w 0x1e41f283e3084a 0x5040068aeb074e 0x320c053808d025e 0x2362dc82d10032) (w 0x1bc22789bd012d 0xf41d4825907ca 0x642dc834b011a 0xa2a046c0a705a2))) (q (q (w 0xe344b2802f04be 0x9743f5423b8096 0xf8c1d2803d012e 0x28c0cc804b0476) (w 0xb4400c806f00f2 0x8b204bc08d014e 0x18b40ec8175033a 0x234168801904ba)) (q (w 0x762051c0a704b2 0x1c04781a906c2 0x28c01e83a50472 0x6404b8aeb04b2) (w 0x1e04680a705a2 0x1d52047c6c910a9 0x24400c8097851e 0x1c0a08aeb011a)))))) (q (q (q (q (q (w 0x319a051c0a705a2 0x50462780a30016 0x29c00c80070072 0x23745084007811a) (w 0x28e47588e911da 0x66666882ab093d 0x20044c7819d9176 0x8b605188d70d16)) (q (w 0x33b4116831d0d59 0x11ec2138429083a 0x9ac025838d07be 0x2a402b85c10b7e) (w 0xef4336404b825e 0x33443d487ed11aa 0x2a7c12781711176 0x9a44938363165e))) (q (q (w 0x8e62f7831d0d8a 0x25b440a8b0b0349 0x188c0ce879f0f46 0x186413481f30bda) (w 0x10c42f782390146 0x4c401b857319da 0x67609780a9005a 0x696588868b1215)) (q (w 0x26144008b2f192a 0x127c3cf898f0d8a 0x13d4011853519a2 0x8e00588bb04d2) (w 0x8c29686cd10a9 0xdd4005819d085e 0xe741e283cb0766 0x1e4054802d0096)))) (q (q (q (w 0x5040988aeb00ae 0xb4400c8039025e 0x17042df808d014e 0x3c00b4007800e) (w 0x1e003828c8047 0x1c62781410519 0x12e2df822c800f 0x99c003408d8046)) (q (w 0xb4403c89f6800f 0x3441c6802e814f 0xec22681a907be 0x1d4421386ac825f) (w 0xf8c1ef85bf08e6 0x1704674419d871a 0x1f243a88a570c5a 0x6a412482410076))) (q (q (w 0x9042df82230032 0x99c31685b90352 0xbc0bc80d104be 0x3418e89e5033a) (w 0x2f403780a704d6 0x7ce00c82d1000e 0x33445f98bb511e9 0x17b40b88cff1176)) (q (w 0x7440c082490482 0xe9c3d98375073a 0x1b443628b2f04d2 0x5041d2803d04ba) (w 0x9ac00689e5043a 0x1c05e806f00fa 0x2f4147801905a2 0x88e003801905a2))))) (q (q (q (q (w 0x1d6c00b81790ea9 0x88a00bc00f0dde 0xf43d980170da6 0x5040f983a7074a) (w 0x29c135800d043a 0xb4400380bd00de 0x3c2ad41f38032 0x8e61d282238aae)) (q (w 0x99c2dc812f0445 0xbc0bc825f0c5a 0x340f98239033a 0x29c4f2831d04d6) (w 0x6416880bd00de 0x4be003821d0282 0x65e0ba81970079 0x50400c89e50445))) (q (q (w 0x23220cec007043a 0x1eec0cc856511ba 0x6664008809131e 0x231c48488e117f5) (w 0x6643458d011206 0x8c1ef83790146 0x11342df85b90b82 0x14f40ce8b2b08ae)) (q (w 0x2f403e805713ca 0x87409b801905a2 0x43a051c12f000e 0xe9400641998b7e) (w 0x76431683e502aa 0xb4400c826508f2 0x1f44f28199021e 0x6416880bd00de)))) (q (q (q (w 0x1fd20cec12f000e 0x17043f0836104d6 0x8741688019033a 0x18b20cec03b000e) (w 0xbc0f9c17904be 0x16e41d483e508e6 0xba11cc0a70032 0x340bc83a5199e)) (q (w 0x29c0ec862d02aa 0x2f4377802300de 0x8e4003801905a2 0xfcc4e883e682ab) (w 0x55412f802f08e6 0x29c0ce86ef0046 0x55611c80a30032 0x8c2758c6f1821))) (q (q (w 0x23c087419d8dde 0x1d540bc802f08fa 0x67401e87b31822 0x65c00683a706ea) (w 0x4bc05181550282 0x1bc4f280a700fa 0x87400c82d1017a 0x17040cc408f800e)) (q (w 0xdd40ce808f0333 0x29c4f2800d074e 0x5540cb812f00fa 0x1bc051821d0282) (w 0x1c00c82d1017a 0x1094130802e811f 0x28e60883e30fc6 0xd2c01e41998332)))))))) (q (q (q (q (q (q (q (w 0x6416885b9033b 0x554003821d0282 0x1bbc01180a28473 0x55404782390332) (w 0x2794053807d025e 0x1c1688019017a 0x28e1c6800c811f 0x29e00c847d07c2)) (q (w 0xe34275842707c1 0x8c05380a1001a 0x88c26184cb0032 0x16fc053412f8992) (w 0x2c411e812f045a 0x23c26184c90996 0x4be00c82d1032e 0x6413080a7005d))) (q (q (w 0x132c11680a785a2 0x65c04784c30992 0x132c025801905a2 0x12e04784c30992) (w 0x97413182910c59 0x1c00c82d1016e 0x4bc0258023007a 0x2152025c08f0996)) (q (w 0x556116812f801e 0x11f4341842d07c1 0x2340ec8bed02aa 0x1bc01e823d04ba) (w 0x132c16880190096 0x12e04784c30992 0xb4400c80ff03b1 0x65e132815481ff)))) (q (q (q (w 0xa440ccc3411495 0x2340cb862d01fe 0x23c26184c90996 0xb440a080b7006e) (w 0x2b02116c0070032 0x1c1688079028a 0x65c13380fe8473 0x130c26484cb011a)) (q (w 0x8b4025803b011e 0x6640d4404b8472 0x26044e0408d837e 0x60446b88d10d16) (w 0xe740aa8265181a 0x132426582d10096 0x18b2025c08f0986 0xb44560829306b2))) (q (q (w 0x88c3604155800e 0x3fc01d8249048e 0x65e04784c904ce 0x235c46c88dd1409) (w 0xdd42f7842f09d6 0x1564053847d0d06 0x99c07f86dd0492 0x65c11c823d0986)) (q (w 0x2b040a08155037e 0x1c168804b00ae 0x3404784cb0992 0xf41d282e68333) (w 0x8ee006822d871a 0x5d40cc81d904ba 0x8e411e801902aa 0x12c02b8ac10282))))) (q (q (q (q (w 0x43a025c00705a2 0x132402585bf0046 0x9b404784c30996 0x98c046822c8097) (w 0x23c03780b10a56 0x640ec804b063a 0x5e4017817505a2 0x5a2046c2390c5a)) (q (w 0x17b467f81710be2 0x43e59786ad0842 0x17bc67f816902e1 0x1f2400b8b2f021e) (w 0x3412482410ab2 0x9b41348141032e 0x2341338ac101fe 0x5840bc8175005e))) (q (q (w 0x640ec862d0302 0x1324265800705a2 0x1b4c18e8239011e 0x50411d40178096) (w 0x64560846704da 0x23618e800705a2 0x2341358267012d 0x5c12f825d005e)) (q (w 0x12c11c82d10032 0xf41f88376802f 0x236037826b001a 0x240c47a84951215) (w 0x179204bc17108fe 0xcec04b892707ee 0x198c0b081cd06c6 0x8c3628b2f0072)))) (q (q (q (w 0x37c1aa813481ff 0x155407f826903a2 0x99c0d4808d0d8a 0x2c4011831d05a2) (w 0x236037826b001a 0x2cbc0b087c9012d 0x90c19c834503a2 0x1ecc1b182470496)) (q (w 0xb44058808d04ba 0xeaa046c023063a 0x9b400683770842 0x23618e808d08ce) (w 0x9ac05482670c1d 0x8f401780b101a2 0x5c1e983cd011a 0xb4400c804b0da6))) (q (q (w 0x23c26484cb000e 0x16e40f940178472 0x28409c404b802e 0x5c2dc84c30992) (w 0x320c006808f0032 0x5c16880190b72 0x2341d3800c811b 0x642dc8c830146)) (q (w 0x12c017801705a2 0x1a0a046c26d0472 0x11f418b8647085a 0x29c1d3852a811f) (w 0xf40a080b700de 0x99466b862d011e 0x320c025802f011a 0x8e400b85b90696)))))) (q (q (q (q (q (w 0x1e1688019000e 0x5e400881f0349 0x7640eb825f02fd 0x12e4f488da8033) (w 0x1012046c1310445 0x13dc464408f9266 0x25e46e88e311da 0x30da050c4fd0275)) (q (w 0xe1c45b40a38c06 0x22ea053cbc10942 0x236c00780a999a2 0x233c5d888d88163) (w 0x43e244858281ff 0x4ee46585091219 0x55601481ed0f91 0x166a0b4c9270d59))) (q (q (w 0x65e4e686390886 0x666156818918c5 0x1dc20d2c2790939 0xa1414080f3041a) (w 0x7663008abc8353 0x12bc259842d0cb5 0x83603f892683e7 0x12ba116c3871061)) (q (w 0x13ec5484239885a 0x16dc0a9423b88d6 0x8dc35b42418b5e 0x3cc5a442438d66) (w 0x59c0008be30502 0x359466f84f0848f 0x92e00788cc8493 0x12e202fc0f700bd)))) (q (q (q (w 0x17f4216825989a6 0x4fc0a08927047a 0x50e1628be50286 0x98e1628be51801) (w 0x9b400683fd1631 0x98c190846704d2 0x16dc0a1803d0c9e 0x12da0a1c5b30b72)) (q (w 0x185429785ad09f2 0x10b425b426397ca 0x98c145c5fd0c42 0xb145f28651033e) (w 0x2f9414542638b66 0xd3a145c5b3058a 0x9a40e683630256 0x14bc13382930216))) (q (q (w 0xa2c36289270642 0xb145f282630286 0x42c09583628287 0x193c0df8bed027e) (w 0xe3c1b88a230b52 0x9b40068157096e 0x14bc149846704d2 0xb145f289270642)) (q (w 0x190460041578286 0x326c1628be50c42 0x50e0a18a2102ae 0x4e42d1801d03ad) (w 0xb42118c0106ee 0x744f841579442 0x75e216838f005e 0xe9c09c85dd0b49))))) (q (q (q (q (w 0xbc12f81db003a 0xb1400681d702ae 0x1fc493807d00ee 0x1de0a1828f04d6) (w 0x225446a82511199 0x235c34588d911b6 0x2c7c1b1415784d2 0x55c1a387730d9a)) (q (w 0x1ef41bb83fd007a 0x3440cf85a1001a 0x249c017801d04be 0xb140a1807f00fa) (w 0x16e42d9826d04d6 0x5220abc9650b6e 0xe430d83630daa 0x1b5421982e88293))) (q (q (w 0xddc3628149080e 0x1f400e80d10b42 0x1874006823d04be 0x25940ab86191546) (w 0x99c134826b058a 0x16dc2dc85b304da 0x55e36a82e88293 0x16740e8825d1801)) (q (w 0x16cc30c82c50b42 0xa3c00e81570ffa 0x108c21784b700fa 0x9b41358149005a) (w 0x3420a4c5b70b72 0x50c2cf807d003a 0x16cc30c8bff101a 0x3462dc842d072a)))) (q (q (q (w 0x352a0a1c20d0285 0x1ffc4d589851622 0x235c345820d9002 0x12b436286d5165e) (w 0x3440a18aa3047a 0x16dc0a48379085a 0x99c13482c50b66 0x87c03e81d681a3)) (q (w 0x10b4551861d047a 0x3c2034143858a 0x4e42d289330cc2 0x74c00e819f074e) (w 0x52630e825f03b6 0x108c217813902ad 0x87c03e814882af 0x2a8c0ab861d047a))) (q (q (w 0xb1436986d10286 0x1dc136826b001a 0x19d42d2414381a2 0x1f4130801d074e) (w 0x34162823d005e 0x1864192826d04d6 0x5260a180d100ee 0x12dc03e828f1171)) (q (w 0x524211842f0272 0x34162861904ca 0x34403b826d04d6 0xa3c0eb41498286) (w 0x10b4192823d00fa 0x3403b81430292 0xb14135826d01a2 0x16cc13281d280ef))))))) (q (q (q (q (q (q (w 0x50e313890281a3 0x5c3d4857702e1 0x9a404d8b2f0152 0xb1400e834b007a) (w 0x32e200bc2670da2 0x1b4c00b83dd074e 0x1b5426886c50d52 0x18542148423085a)) (q (w 0x32e200bc0770da2 0x10b4211801712c2 0x2a8c33d861c802f 0x5c3698077058a) (w 0xf45008a58802f 0x4d419389e88293 0x2cbc46b88db0292 0x3404a843d0aaa))) (q (q (w 0x9ac1348267051e 0xb1407d80730202 0x249c36286a90daa 0x1ce36880171442) (w 0x6fc46d8d890b4d 0x33c1b18b2f11ae 0x52409f810b0256 0x119c134826d001a)) (q (w 0x249c51080730526 0x1b4418e82c5002e 0x5e35486d50d8a 0x1ce44482af1079) (w 0xf400684010135 0x15640b98d7b04da 0x177404e800c82af 0x13ac38f84010bc2)))) (q (q (q (w 0x70c04ec6a902ae 0x5ca0abc21f02ea 0xa4c02684ed087a 0xc7403b82c502ae) (w 0x1b5436986c50da2 0x220200bc0170d52 0x13635b88950652 0x55e34587ff130a)) (q (w 0x2cbc13488d711b6 0x1b1436886d5002e 0x2c442e1401784ce 0x5c63ff820d130a) (w 0x5ce42182af111d 0x74e2d3892d0cc1 0x12a0ebc1710d15 0xdd446b8d6f165e))) (q (q (w 0x72401389b88097 0x186c266804b0b5a 0xb14193826916da 0x341338079000e) (w 0x292c01e402780de 0x235a025c19f038a 0x2740e2cb2f03ae 0x1c13381410432)) (q (w 0x9ac013804b04d2 0xb1436286d50d52 0xc7400b80770da2 0xd8c05781d0813b) (w 0x12c04e803d04ba 0x1b54354826b004e 0x1b4400b82c50d8a 0x9e1478077063a))))) (q (q (q (q (w 0xe401d80d90389 0x341338269004e 0x1b14368806f04d6 0x1c36a80770736) (w 0x89c4b74027802e 0x2cbc0b8404b8b4a 0xdd446b8d6f0d16 0x12e00682690096)) (q (w 0x9ac13380270736 0x1b4403b807900de 0x1b543628017000e 0x48c0b140278d52) (w 0x9b402581cf099a 0x119c1338aa30736 0x1b5435480270526 0x1b4418e80770d8a))) (q (q (w 0x9e1628017000e 0x72c0a48129016d 0x27ca025c25d039a 0x4ac1a780e10802) (w 0x42c02583631926 0x9b400686c50d52 0xa4c233826704d2 0x249c30b814500f2)) (q (w 0xc7400b86d3004e 0x70c2d64017858a 0x4e426740278b4a 0x1be10f817a8097) (w 0x20ea04ec5f1104d 0x93205bc8430c4e 0xf40d181ef0ca2 0xe9c1c783dc81b3)))) (q (q (q (w 0x220c581889881c3 0x18ec19586b48247 0x22f40318c608253 0x299a0a4c8cb117e) (w 0x263c01041638a7e 0x290c45940219356 0x17b4211840282e3 0x11542f5417b8bce)) (q (w 0x31c35041c38bce 0xad402f80c4818f 0x20043a9898f00ce 0x2c5a8405f9426) (w 0x7464f8a4a838b 0xaf400c834101a2 0x7260d085b304ca 0x7220e5c2c11981))) (q (q (w 0xe9c2d386490016 0x99c2d981a10b52 0x116c11141c9974a 0x73e29f8a3e839b) (w 0x7462b28b270ac5 0x20ca0ebc6271035 0x13ec508420d845a 0x1a2c40189d2843f)) (q (w 0xd42a3872c844f 0x10fc0f187470f2a 0xe401b8664845b 0x9762478702849b) (w 0x23a2131c51b1195 0x1d2145c8e70be2 0xdc50040758ca6 0xa3622a86610932)))))) (q (q (q (q (q (w 0x23e1468a39011d 0x18c43f89671035 0x2b14146c8c51196 0x2b1414688928523) (w 0x234c67588d4851b 0x27fa14fc8a9119e 0x234c44a8d750c4e 0xaae46a88d91102)) (q (w 0x2c4486813b02b9 0x34fc155890111de 0x5763ab88d28277 0x23e00783f5011d) (w 0x74641800d09d6 0x1b5c2b784c70ae2 0xb34377898d0b6e 0x1b44635804a8557))) (q (q (w 0x9b465c82ab131a 0x16dc65c808f0dde 0x32025c6ef0dae 0x133c1e783a71906) (w 0xaac025897f12de 0x1b5c4c682cd04da 0x12e37785b7001e 0x198411f801d0f8d)) (q (w 0x16dc077819b0b4e 0x250a155c00f0dde 0x198411f82ab05a6 0x3bc0cd89590b4e) (w 0x1bbc2db800f001a 0x225417f886881df 0xaae09d88d9047f 0x4ea15ec5a90342)))) (q (q (q (w 0xb0c5dd413b847e 0x133c1cb813b047f 0xc3415e83a71896 0x3bc377804b0b6e) (w 0x3be36c86d1001e 0x36e004803901b5 0xc3436882730555 0x1b64077804b001e)) (q (w 0x27ec10b817e8097 0x1b5c02540ef8e26 0x1f0c02a82908097 0x1a8440a88d5112a) (w 0x34fc4de88d31aea 0xe43308c4b072e 0xa344624055806e 0x2045a8413b853e))) (q (q (w 0x16dc0d082730b52 0x4ee09d8c4a8103 0x154496855b0101 0x1b44186813b0342) (w 0x1b6437785b7001e 0x1bbc02587cb0dae 0x131416b8bba8097 0x13cc3c58cc680ab)) (q (w 0xb4c5dd408181b6 0x16dc16180ee81b7 0x4ee32485aa81df 0x1aca00cc1c50031) (w 0x28a446a41c58bfe 0x85e3b087f11152 0x1cfc006853d0d7d 0x225446988d504ee))))) (q (q (q (q (w 0x220410b82970652 0x32843688d3f0982 0x239c0f48d78842f 0x124c10b894d11d2) (w 0x3c3688d3f097a 0x22041538b44842f 0x3c46d8869042e 0x1b5c127825f11b2)) (q (w 0x640cd81810da2 0x130402a801d05a6 0x60602580db0b6e 0x17cc2fa822f0e79) (w 0x1ad45d48b050d42 0x26143e988170fda 0x30943df87c51356 0x22a446a88d30c4e))) (q (q (w 0x1b4469f88d90982 0x5840bf81fb11b6 0x6ac007818103b6 0xb4c00c819b0dae) (w 0x36c2608055003a 0x640d085b70096 0x130400e85b705a6 0x66025805501b6)) (q (w 0xa4c65c808f0491 0xd6c65081d3037e 0x245a0b0c00f04be 0x12ac017818f090a) (w 0x9a0bfcca100fe 0x12dc1b884eb1b32 0x3c006808f02fe 0x76c13681791942)))) (q (q (q (w 0x320c30c834b02c2 0x7400c86d7059a 0x15406d84c1097a 0x6602586d10b6e) (w 0x196a013c6d1025e 0x12bc2598cd50726 0xc6c1b1404b9942 0xc4019863c811f)) (q (w 0x61c0cb82ba8067 0x1f3440f81b7023a 0x36e0c4873b0ebe 0x4be2ba82a514b5) (w 0x1a6a0b0c4fb02c5 0x16520b1c2d5098a 0x2b6c35c417f803e 0x9144f94181865e))) (q (q (w 0x14e0298094830f 0x252047c2c5011d 0x2406e40958012 0x2600480de81bb) (w 0x3201fc03f0019 0x24445d2400d80da 0x37e32685e480db 0x3aa0c4c00f14d1)) (q (w 0x18414240eb8d0a 0x150c0898564831f 0x6fe0ec889e832f 0x2cda10bc40b066d) (w 0x5ac5c942458be2 0x1484394425f8c0a 0x59c07583b684db 0x25fc04d822284e7))))))))) (q (q (q (q (q (q (q (q (w 0x9de5d28c2f0802 0x126a146c4c51875 0x15d43d442918b0e 0x1a0c36d8448854b) (w 0x472153c5b304ca 0x266461942ab8552 0x19c00942bb8d16 0x106c20a84a50782)) (q (w 0x59c5b886f90dfe 0x309c506816d02de 0x2efa15ec3870d0a 0xe52160c9cd0c72) (w 0x5bc2c842cd8856 0x34216bc6ff0146 0x13fc087417582ea 0xb9e0b68228821f))) (q (q (w 0x2b7a186cbad07dd 0x4bc06d43178a0a 0x1abc04540db82da 0xc8608282f6825f) (w 0xc8e31785451359 0xcae03580010e45 0x248219ac46b18c1 0xcde44188ef129a)) (q (w 0x234c36489e111b5 0x5c627b81708673 0x16ea166c2cd0969 0xd1601d80370446) (w 0x28b20bfc2cf02fd 0x12cc257807b124e 0x99c4b48cb8859f 0xc521a3c6d110aa)))) (q (q (q (w 0x1b9218ac3470b6a 0xd1e60f84a30082 0xd1c206838107dd 0x18bc08b891b0f26) (w 0x1e8c35986b70486 0x1a844078985102a 0x234a1a3c4dd0c02 0x153c276434b94ca)) (q (w 0x521a6c51701ae 0x1dc454a82050dbe 0x2b421aac16d0566 0x19ca02dc98f00b6) (w 0x13aa1abc68b12fa 0xa6a1acc09b0446 0x16cc011429b8306 0x33cc5be84f086b7))) (q (q (w 0x223c156885e86bf 0xe3c61d84b486c3 0xdae1b58b9886cf 0x29ba1b7c2bf11a9) (w 0xafc36b869d1612 0x32a1bac6d9132e 0x265c1b7437b8062 0x237a1c0c6d706df)) (q (w 0x316c30088e912f6 0x3c365899705fe 0x123c0a78d6a8707 0x1b341c1438d89b2) (w 0x27e04f89de8707 0x316c3b4838d180d 0xe364cb82ff0d4a 0x277c4ea837b01c9))))) (q (q (q (q (w 0x1843d480cb022e 0x1a9462d8769092e 0x13fc4cb8c3305fe 0x1c6c3a3832b08ca) (w 0xedc37487070e4e 0x316c20d87690dee 0x265c17f86a501ea 0x17343a982ff050e)) (q (w 0x3964cb8c5b1b16 0x39402c86df0ed5 0x3d462d841b0f52 0xbfc14389970d4a) (w 0x1bdc37440598ea6 0x1a9462d841b0e36 0x88a072c99705fe 0xad446b432b93b2))) (q (q (w 0x125c02180e500d6 0x3d4140838100b2 0xbfc14389970d4a 0xe3438140438ea6) (w 0xbfc352841b0a0a 0x10c4cb8c5b0416 0xc408b809e80b3 0x286c23280490196)) (q (w 0x1d1c37487270ed2 0xbfc352841b0e0e 0x10c4cb8c5b0416 0xb8c19680ca8063) (w 0xc4000814f05be 0x1c9c2c287a900b2 0x10c10587690dd2 0x316c17f86a50836)))) (q (q (q (w 0x143c52f4031932e 0xbfc352836f0062 0xe0c46d8031932e 0x7f42b6845c8087) (w 0x10c4f540498802 0x1ae09f810a80b3 0x12d204fc81104a5 0xe3c25740cb871e)) (q (w 0x45e29f8d8681cb 0x2d02105cc571749 0x160c46c42878a22 0x25e45d80a9012e) (w 0x169405f8c470ff5 0x2fe003884e8153 0x32a087c10f13d5 0x2fa065ccb900fa))) (q (q (w 0x28fc1a340bf8712 0x1a8440789850eda 0x13fc2448601018e 0xb8e1348894818f) (w 0x1a343ff89851606 0x14f444080bf11b6 0xb940748114868f 0x4745dc40e985be)) (q (w 0x135444a81158652 0x1a343ff875d130a 0x157446d8269044a 0x2ee2112c881017e) (w 0x135446d8b550652 0x1ffc44a875d130a 0x43413482df8d1a 0x2bc4024834886df)))))) (q (q (q (q (q (w 0x1a842f78d8b07fe 0x236422e84f5007a 0x15cc3468801132e 0x1b541b7803d08ee) (w 0x89405f88810aba 0x1260a383470992 0x12416f811d11b5 0x1a343ff89850eba)) (q (w 0x1262ae8881017e 0x233446a8c1d11b1 0x1a3440089971176 0x32c02480bf0db6) (w 0x2252024c6d50992 0x2cbc46d814796d2 0x130c065422584d2 0x220405f82248197))) (q (q (w 0x2dec17142258092 0x261444088db11aa 0x2fc369868d0ffe 0x15fc0b442df91a6) (w 0x77407442e3863a 0x188c38285e70e4e 0xca44908b53134e 0x135408e8b55112a)) (q (w 0x1aa4134875d130a 0x1ffc3b482df05c6 0x236c003868d1002 0x77605f8881044a) (w 0x12345d380890535 0x1c7442788d90b06 0x20045ca870f1236 0x2d5408e88090f76)))) (q (q (q (w 0x1a3c3ff89850eba 0x77445d8d75119e 0x2fc003809911b6 0x12606580491102) (w 0x1a3c00780971001 0x2fc02480cb0d9a 0x2ef2024c0490d8a 0x1ea455282e503fe)) (q (w 0xd402380450e8e 0x2d5408e8447168e 0x2484581832916a6 0xfd418840358ed2) (w 0x32840fa809b15c6 0x23f2022c00b006e 0x2d2c48640478286 0x1acc480887910be))) (q (q (w 0x20043ff89ab130a 0x7b45ad40898d1e 0x100404d8c971942 0x25e19d893d01ae) (w 0x23d443a80db10b5 0x362c531890b1116 0x12041b3821d100a 0x1b7401186670d06)) (q (w 0x3c1268083001e 0x74a011c2a30072 0x3f2041c6970dae 0x12d461d82d10112) (w 0x16a42d383710c46 0x1ccc05a40898546 0x1a3c40089970ea6 0xd6c25a80fd00ae))))) (q (q (q (q (w 0x20c36e8089053a 0x4c429e80370046 0x49c1b182a3001e 0x192c2fc81a88047) (w 0x23fc43b89cb02fa 0x20044cb87530e66 0x134c16880fd0d1e 0x93434140838546)) (q (w 0x20c09c83cd0792 0x129c34c83770dba 0x1a3c2b0408389ea 0x205440789a9130a) (w 0x1a0c31186c70e66 0x292c36e83670902 0x8c62c81c705a6 0x83c1b182a30106))) (q (q (w 0x7ec1878b5b042a 0x3284291851f09c6 0xe416c84f50a42 0x35c01b8269069a) (w 0x9bc093853d0676 0x8e007893d012e 0xa41078bf91875 0x12bc022831116b6)) (q (w 0x26c1af83f5096e 0x2c06b81270046 0x25c19d8269127a 0x2b405284b48047) (w 0x9bc09a836300a6 0xe42798a9b061e 0x2d6c41f820f012e 0x35c01184ed0a3e)))) (q (q (q (w 0x29fc40a40458676 0x2152041c8d90e66 0x1b5c34a80271932 0x49446b4027801e) (w 0x50404080270106 0x13c27a8521008a 0x25c011826f09da 0x24f400580d704d2)) (q (w 0x9e07b8ad48047 0x188c2f38339008d 0x3bc61a801c808b 0xec62c892c808f) (w 0x20632785ec809f 0x3332041c5db0965 0x14bc35580898596 0x13bc597409780fa))) (q (q (w 0xddc49e40a58a7a 0x11e1388046815b 0x1e0205ac62f1235 0x7641254005800a) (w 0x2fe46c88d510aa 0x23a2065c2d113ed 0xacc13f40db97fa 0xc7400b86ac81df)) (q (w 0x32e03d80ca81fb 0x17bc13683f90311 0x23343f885211456 0x235c3458ab7100e) (w 0x233c31486d10da6 0x236c46888a90daa 0x49636286d311aa 0x20943dd8565119d))))))) (q (q (q (q (q (q (w 0x4e61638364824f 0x1dd408d815b0089 0x14f44ab82e0808b 0x246a08dc6af165e) (w 0x4f461741438e8a 0x1b5c4da8cb9027b 0x1fb45b388ce82b7 0xce418a88a91626)) (q (w 0x234429e88d30032 0x3c46d88d5035a 0x56e34e853d02b6 0x2c4c40f82671511) (w 0x234c19c853d0116 0x23443578b2f0032 0x1a820bec8d5035a 0x1f4c40b81af0b8e))) (q (q (w 0x21a44e387bf0f8a 0x213c0be889504d2 0x2cbc29e88d30032 0x6b446886010d5e) (w 0x27cc05c417d91aa 0x2e649e84010102 0x62646881ad13ad 0x26d40c281ed0172)) (q (w 0x2e63578b2f0a7a 0x2a2097c12f1129 0x248408d86230a3e 0x1f9c02388810652) (w 0x4bc16980550b6e 0x316c40f880f0ece 0x1a74434803105fe 0x1b5c46a8601112a)))) (q (q (q (w 0x1abc59780b90312 0xca438487fa8153 0x30bc44084f50a3e 0x2a465c82670802) (w 0x14f436b88d50c02 0x22543578b2f0d3a 0x18040ad40a98172 0x2e646a86c9165e)) (q (w 0x225417f83290235 0x1b2459788db136a 0x188c02285a68237 0x2e9444089210236) (w 0xafc2db880f0ece 0x1a2434e813d025e 0xc440f88d50dde 0x26d444a80b910d2))) (q (q (w 0x14f436488db165e 0x1b2446d80a90dae 0xc436b817c8063 0x2cba022c00f11b6) (w 0x163a022c0450d92 0x1b3c46c40a98716 0x46e61d8bf48173 0x235209ec4cf047d)) (q (w 0x207c0adc99703b2 0x236c29f804c82fb 0x1341348868809b 0x233c46686d702fa) (w 0x2c0c30085c8809b 0x11436b88d51102 0x233c02689b5112a 0x2cc2026c49311b6))))) (q (q (q (q (w 0x124c1ba881f008a 0x13644a804d11b6 0x279a0c2c18911b5 0x24f20c4c8cf0a12) (w 0x1acc31185a5074e 0x14fc2e086d702fa 0x124c02689b5119a 0x6160c288cf11b6)) (q (w 0x23320d6c2751931 0xc5409789b502fa 0x233c46d81850dae 0x7c40d3417d8926) (w 0x9d431185a702f6 0xea41d3817d0d66 0xc5409789b5035a 0x124c02286d70312))) (q (q (w 0x1bbc2da818511b6 0x124c4da804c82f7 0x5f619c834a809b 0x1e8c4cb81d902e1) (w 0x5c20c2c821103e 0x14fc40a87a3018e 0x2b6422040c791b6 0x7640b888890f3e)) (q (w 0x6140be85cd018e 0x236c29f84890a12 0x23340bd86d70b26 0x1462063c8cf009a) (w 0x15d434341719486 0x12240c2ca43115e 0x17920c4c8cf0a12 0x1a840d6c3e90bde)))) (q (q (q (w 0x6243d6881509b6 0x188c244850902e2 0x236c467853f0d66 0x1a840d6873282e3) (w 0x1e8c3b6881509b6 0x1acc31181710f3e 0x236c29f84890a12 0x1e8c0c24171919e)) (q (w 0x122428481711042 0x13446680c7119e 0x39c064404d82f6 0x1a7442a40c78082) (w 0x39e133804c8193 0x16dc0d0892d1979 0x244055819c82e3 0xa84036892d027a))) (q (q (w 0x2eec0d085b702e2 0x9bc09740918586 0x9bc44a40ab91b6 0x39c04880aa827b) (w 0x1b5c064804d0926 0x5b43fc404d8d92 0x13636c804c8123 0x20d2055c11d0369)) (q (w 0x311a064c16d0ff2 0x19f41b140e79266 0x1ffc4c2819682e3 0xf20bdc8090f76) (w 0x12dc58d8371030e 0x32920c2c401185e 0x1a843528bd9082a 0x20544108a8f0ac6)))))) (q (q (q (q (q (w 0x9240c241878f72 0x6260fe893c830b 0x12bc25983931acd 0x67613e86a2832f) (w 0x6b62ba82c1042d 0x2220dac99d0105 0x22603e84bf0632 0x65a0e3c0e50105)) (q (w 0x1b7c66c40e581ca 0x1bdc0b686ff03d6 0x1a3c4008753132e 0x74e5eb8216832f) (w 0x332a072c4c301c9 0x16c1e0805f16ee 0x5b40b781670f1e 0x28ec1a98801100e))) (q (q (w 0xe1c2ba868b08d6 0x3a65f380e880b7 0x7120eecb250b9d 0x20043ff8997130a) (w 0x150c01986b2838b 0x7142a0891a8067 0x1c0c0b386e6838b 0x179c0f6852e83eb)) (q (w 0x7ea0fec6ad03f7 0x9e41c541fb8d52 0x1a142c389ee83ff 0xd40008b46841f) (w 0x30e45654001934e 0x544001840e806b 0x3cc05141518322 0x5b457780ef0502)))) (q (q (q (w 0x12bc14684b68323 0x89602688ba843b 0x5f211fc6d111b2 0x92646d84fb0a7e) (w 0x782023c055008d 0xffc65084f312a2 0xe7a0f0c3330fa2 0x190c2f781610db2)) (q (w 0x17b42f580810c46 0x78446683fd05de 0x236c36888d90666 0x206178893d067a) (w 0x12cc25b84c11445 0x2b9440684b483c3 0x14e42f384bd127a 0x2040f08bf70da2))) (q (q (w 0x10bc21085e8849b 0x7860f0824d04db 0x179c49386d90a71 0x9360408bf704da) (w 0x131461d87590641 0x24f42f68373095e 0x9340f0808104d2 0xbd44ec41e192e6)) (q (w 0x7b40118ca1007a 0x1b5c406424d83e2 0x179213ec6d104db 0x12bc44b842f0842) (w 0x24f2136c6d104da 0x1b5c2fe427d84fa 0x12dc0f081ed0da2 0x1bcc01e427f84fa))))) (q (q (q (q (w 0x17941fb83fd005e 0x7c413e84b704fe 0x14c364855505ea 0x24f436c826d098a) (w 0x2040f081ed049a 0x1b5c3fd427d84de 0x40409a803d07fa 0x14c13e8c3b0056)) (q (w 0x1b642aa826d098a 0x7c413786d10d92 0x24f41348081049a 0x8e20f0c1e105ea) (w 0xdcc2b64239885e 0x16dc0bb426d927a 0x1a6c0608677003e 0x25401c86c905aa))) (q (q (w 0x7e0f0826f0426 0x215201cc1b100e9 0x306574803d0c9e 0xe40bbc555026a) (w 0x14a4081801f0073 0x21ac259838f0a5e 0x17ac1268d730052 0x7e04081e1127a)) (q (w 0x40c056813512b9 0x4fc0604103894e 0x155408186ad0216 0x17ac12682eb1ae6) (w 0x7c2628053097a 0x306137808103c2 0xec41bb84a700d5 0x30406f80750ca6)))) (q (q (q (w 0x17ac175801f0982 0x12da00fc1e1127a 0x7c1b985e317ee 0x7e04081e1127a) (w 0x14c0f886d90071 0x40417b81890d5a 0x7c082810700f6 0x7e04081e104de)) (q (w 0x58c40f867702b5 0x78431188d90d66 0x233446d8b2f119e 0x1aac55c852e8073) (w 0xe203ac2cf00d7 0x20426280750d92 0x1d612689308073 0x9a461d86d90071))) (q (q (w 0xe649e8075003e 0x5dc09b81270d65 0x11641d8864d11b6 0x14e41fb8d73015a) (w 0x188c04084f5094e 0xc4137805303c2 0x14e260807511b2 0x1ee1c8826d005d)) (q (w 0x1ac25e84c500a5 0xe403d84b5096e 0x7e040893d003e 0x12dc25781050519) (w 0xe41c88b5a8073 0x7c2ef82f70212 0x784040893d04d2 0x2ba43688620803f)))))))) (q (q (q (q (q (q (w 0x78400f8029019a 0x14e34c83628073 0x14a035c1cd1a89 0x20425e84c5156a) (w 0x372029c01f05da 0x1b6434b812100d6 0x14c2598c3b02c6 0xe4401c802f0436)) (q (w 0x9a413a81e10102 0xa3201cc01f05da 0xe425b84af01f6 0x299a01cc269003e) (w 0x1b2436c88db0062 0x13d42f781e10c46 0xe45fb892711b2 0xc6040801f05ea))) (q (q (w 0x2cbc26f87110d65 0x13d429c86c311b6 0x87446681e10c46 0x1d413480c30db2) (w 0x17ac1b983f707d2 0xe600f82f50062 0xdcc01c8bf70e55 0x20417a80310bd6)) (q (w 0x13445d893d003e 0x1cca00fc6d111b2 0x207c4cb801901fe 0x11436b83390d66) (w 0x7c36888d90db2 0x29da00cc6c911b6 0x265c46988d501fe 0xc619c86b3103e)))) (q (q (q (w 0xe646a823b119d 0x14e262864502c5 0xdb402e804f06b1 0x77c3ac832a809f) (w 0x8c029804f096e 0x9a400c823f04de 0x233412488ce8047 0x236c0be84f50046)) (q (w 0x2364022801f0c32 0xe445440238db2 0x1b64011800f119a 0x8e46c801f0672) (w 0x7c364803111b5 0xc636c88d9008a 0x266c1b384f51a9d 0xb4014817d0036))) (q (q (w 0x12c46d87cb04ea 0x13042da8031001e 0x7c46c80450046 0x1b641348019047e) (w 0x1c8200cc6d70da2 0x6600f80191b16 0x215200dc14303c5 0x1b5c36886c90032)) (q (w 0x7e4cb80be8033 0x5fa011c0191391 0x612014c26700aa 0x2c92018c4010136) (w 0xb2409740398c6e 0x1bbc36c87e705a6 0x22a436488db0032 0x12e36888d9044a))))) (q (q (q (q (w 0x19742e88a1703e9 0x13e4d58753189a 0x2c0c40f804310d1 0x14e0228019112a) (w 0x8e36c86c90045 0x236c440805311b1 0x1b2402386d10db2 0x9da011c6ef0046)) (q (w 0x2074461888109ea 0x5241208a3f1606 0x10c3db881f008a 0x219c4628063117e) (w 0x6444a88d9009a 0x8c377804b076a 0x1b4436488db0dae 0x2e40118224808f))) (q (q (w 0x11446c4023808e 0x2202022c6d10db2 0x6444a81d704ce 0x11ac011800f11b6) (w 0x1b4446c86010096 0x1361338022808f 0x1fea023c04711a5 0xc420086230a3e)) (q (w 0x9ac4408cb91036 0x22543008047009a 0x236c00c86ef0052 0x1b5c011823f001e) (w 0x12c23586d111b2 0x1b6446786d711aa 0x233c19a88d4801f 0x236400788cd0096)))) (q (q (q (w 0xca435b88250f76 0x1b640228019112a 0x13444086d70da2 0x6646b800f8b62) (w 0x20a011c0e70b49 0x72014c5db059a 0x172a018c1d505a2 0x3c4634045801e)) (q (w 0x12e00784d2808f 0xba2026c00f0999 0x3c12c4053801e 0x15627788cc801f) (w 0x2f4202ec4eb1199 0x1eec18282430226 0x143c2868997130a 0x89c40087ff1012))) (q (q (w 0x2f52031c68b14a6 0x3e400c406b8c92 0x1ee36588da80eb 0x32a040c2c50479) (w 0x52c02340838986 0x26e34e8202808f 0x2332056c2a916a9 0x100446640b987f2)) (q (w 0x30e1ff88cc8183 0x2332065c5171199 0x153c46640cd8a96 0x39e29288cc81bb) (w 0x233207cc5211199 0x34c46640d781ae 0x33e06788cc81a7 0x233207fc4e71199)))))) (q (w 0x148c46641038a4e 0x41e28f88cc820b 0x2332084c3fb1199 0x34ac46641218b02) (w 0x4be27688cc824f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,567654464948785534241815476311057653547032),(2,178675068977170),(3,110513066680473),(4,981891933634003099),(6,873787398689071253),(7,67707963425188350933532820),(10,64473561576999749432685049346540142616),(11,1139541013356257449),(12,120),(13,23576193511987594215571486),(15,1878139599186608225),(16,126034501655466357584994332),(17,1071984270166810824),(19,29017651170518961222033452),(20,7969952816527339593890),(24,70125077068540675383148708),(25,945896811412502724753870299167),(26,14021110831814080569376),(28,7220817624482292055115059523993628),(31,13020446739),(33,229256563482677),(34,131957033337000),(35,1135039061720531028),(36,905323592807555193),(37,123159866572952),(38,123159866671304),(39,8458029746863179451308933172863001),(40,12215083159),(41,8265132254051312369845),(42,999920077112557658),(44,68727597391925),(45,36574175471427284531486773),(46,122060556288090),(47,36574175498446683272290329),(49,2576175541247758933314062388731928),(50,9372026982009962094644),(52,12544222866021097578525),(53,1085494516071604382),(54,127007083389097),(55,130303403532450),(56,107603032030833776471711840),(57,8855256894083771007033),(58,12215287865),(59,1067480119575486633),(61,1974398),(64,918833841128571028),(65,959377232891191449),(67,11437553313642614874137),(68,1013427026294808729),(69,1144037462735388731),(70,123160269275287),(71,7010577996310549627037),(72,11363577185613537157145),(73,107212988154007),(74,107214598766743),(75,9335047913924818444441),(77,14020579461491594338364),(78,4464621033075925188664),(79,115463631965613179963539496),(80,12986944728738532925465),(81,213312839983132),(82,9371954916720819519583),(83,102767992727026588422127636),(84,881511234578519723293373120548),(85,63476924660172652652432292556845801518),(86,115463853326546462927396911),(88,14228111443),(89,14499375053308271304738),(90,14462819373070820950046),(91,9371999915327724838936),(92,129206375243866),(95,1711506412973899873),(96,129206240960602),(97,129206509461594),(98,544982288182976537),(99,1270046982769172501),(100,11363878943281379713065),(101,123709890928730),(102,123710025097306),(103,87421711769690),(104,8892371076208338976932),(105,102814874558554),(106,544982289659535380),(107,102815008776282),(108,71032915225967506482290846),(109,72543813863217157588418616),(110,123710024704090),(111,1148547663124029642),(112,70126220906305177406480579),(114,8117526769665295270041),(115,139103053652058),(116,427443507701435880969231602304936342511639),(117,15384967409075583623204),(119,66524010586132),(124,139103053717594),(126,1139537714083176617),(127,121509659238490),(129,139103053258842),(130,121510330343514),(131,121510330736730),(132,113813078171738),(135,68727597654101),(137,210015244001311),(138,7748648029806231990701321794019374),(139,115461271264321231934726235),(141,71636234397104355530702997),(142,14094708658021329199135),(144,873787398689087578),(145,115460680752311702836215902),(146,1139539913777782984),(147,873801142919979098),(148,1720444883556589615),(151,122060555894874),(156,959370086870974617),(157,8892375605648435757214),(158,1499194),(163,6862760819099391426615),(166,873797844385079445),(168,4036884102509738602490587085209888001314062375),(169,1080956278068961333),(170,1139541563380555949),(171,837769594772856926),(173,1878132994398232667),(174,1720503709039730750),(175,1711436585461522509),(176,4686036005156035502171),(180,1139539913106489500),(184,8892398101105913299104),(185,9371765728147974070329),(186,72846303856305310170136739),(189,1697926885017354271),(192,115463853326531619587547183),(195,126941897095534071614505012),(197,1612350795918204963),(198,31132976175410885589000222),(199,11363577186163292930067),(200,960734562238186446243605422121),(203,2535600816100924426463128978685977),(204,93696437038120666986373161),(206,14020088505350134079525),(210,871612549930666696256699121741),(212,762608544921934816372234559524),(214,8458710699116307488826641302667292),(215,1630372891680661578),(218,8117540287063461896354),(220,12765570287955625025562),(221,752757008528485587979675664392),(223,114856808138283408859815994),(225,129758144356522),(226,7951638009809082923635990128345118),(227,8117540287063193460898),(228,132506654793897),(229,7010586999661312336025),(231,14093884491596361900123),(232,7139687984254186013068631975624729),(233,567654466369126139633610018056651241930780),(236,1711436585461620827),(238,58488323967010291228762422785746370584),(242,114854815871939288167710774),(243,3320792278522405650501),(244,15385147566257502584885),(245,11363739314099469885459),(247,1058459173606678686),(249,8744747601617900372123),(253,9335124487215796363451),(254,76473339803783100018163899),(255,871607714227388233341081264194),(256,9371806279240076607639),(259,1657386792661942317),(261,71939757133103672094736546),(262,954873082366435352),(263,544989986441961492),(264,11476992165),(265,107214598815895),(267,69293758047160790948467864244087668764),(268,7010609525906256240800),(271,563016481458888795),(272,1486237360290619461),(273,123160269275294),(275,4464621025928227135520),(276,115463336817676664395079716),(277,1711436583582261277),(278,2576101250941131395784070798860322),(280,1080992568865448047),(282,13135613054937746448420),(284,130306625151181),(289,210015244501039),(290,544997684499906596),(291,762596454446163486473525157912),(293,2089050),(296,13909417057456738754619),(301,54500619694764619603040166026785554456),(302,3357681261968605069340),(303,13134590733973237112873),(304,72846340749793457857699976),(305,9371900854832250650687),(313,1878047777616207907),(316,1585320401457225797),(323,1531292598487629901),(325,1080992568462647392),(328,93090940984534540164202549),(332,104576178997238185388007450),(335,8855491120852114595925),(338,27985240146),(339,72846562344937012799799465),(341,115463853326546462927396895),(344,1720444883556851791),(349,563016479579480093),(350,7221379717263090432829185858117660),(352,14094924830806597451855),(363,117278939093348055045808156),(366,911215751445790204091615789096),(369,9335110968167892320409),(371,115463336817676664797782057),(377,13135613073079688339529),(386,1711436585461260333),(388,2804179850670448672796),(390,32039412254177979615526942),(395,1711436583984865309),(399,16980213949),(401,4686017992405652463672),(402,138554371817629),(409,13825990843),(411,945862965659067179826431131707),(417,126455917600820),(418,1148544913606402223),(424,195719647174733),(426,266417865602679876162184260863416543632188430782496786),(427,544997684567212080),(432,9371765736944067092537),(437,27984961603),(438,13624737989),(446,195717969240100),(447,8855473082259450224692),(475,27985068067),(488,22971509232241996432949276),(491,123159530414173),(492,100066833408057),(501,8892393620595224207441),(524,1711436585461309485),(539,114856217842503288603115616),(540,1657386792527847503),(544,68623971425746554798507030023783464990),(549,114912388505794),(567,479136183784248833237107495046275626401817),(583,218259165700130),(663,139103053717676),(676,71333560148283137287602345),(682,139653010940122),(691,178675740147740),(694,1062978718233223341),(737,1144030867007455301),(772,1711436584387567645),(777,9372026955621683495024),(781,1144028117624897718),(795,1603343596663513133),(804,132507192058014),(814,195720250826797),(823,1769969082939154453),(840,128654940856372),(879,26106159122),(881,216058464321554),(882,26374594578),(885,224855362748446),(886,1080992565509857332),(888,3481897),(890,1062978718233215141),(891,208915598319661),(895,213310356422684),(896,3416427),(897,217708402933788),(899,222656205258780),(901,213860246470686),(902,3088747),(903,217708537167902),(906,8892186430823445373088),(907,900822185760301114),(908,92367097372725),(914,3219739),(921,208922913775708),(923,3252519),(928,12101573072443377524744),(935,12544200348022960726045),(937,3416373),(939,1720444884228071486),(942,3383607),(948,3416379),(952,4575134837390646280220),(956,3416411),(958,3219781),(959,3252549),(963,3252551),(966,1720503709039730782),(967,3481929),(968,3187019),(974,572019282264277054),(976,544986138151632969),(978,25703686200),(979,14093884491596093153335),(980,27985199186),(989,3514721),(992,544994935116857380),(999,12986944728738130272281),(1005,6247192632819481706532259590553620),(1010,3187055),(1016,3481969),(1021,9298240007917838893258),(1032,1720444884227596335),(1036,1720444884227678255),(1043,4464621033075992297528),(1044,819747501359702073),(1061,900812289283104805),(1064,138554573168797),(1066,139654890127590),(1106,9371508999878261571646),(1161,810731503931039785),(1162,66527030820920),(1164,187475122028636),(1165,215509513912350),(1167,1008922878186094661),(1168,1720444884026351671),(1171,139104127639708),(1172,3137657),(1175,25692477869176789232009237),(1178,2804125800877313556508),(1179,216059135492124),(1182,1589435),(1186,3481959),(1187,8264952076524132671509),(1190,9372026982012914884704),(1191,130305752391836),(1197,1630365194897940522),(1202,13691756725),(1208,544968544019193876),(1214,3088753),(1217,544996034964373574),(1218,3383679),(1220,4686017992406457630776),(1223,3416405),(1225,544968543952085028),(1226,1720444883154198590),(1227,3416445),(1232,227057674731582),(1233,1603350194404778020),(1234,1585320401457225760),(1235,210015244378174),(1236,3449209),(1237,3416421),(1238,572023680512278584),(1239,71939277558298949392384158),(1240,210015244394575),(1245,69827109437502),(1246,1071984270166646953),(1247,1612358493171146790),(1250,1612358493171146822),(1251,1603343596931948585),(1252,1144037463138140328),(1257,12987016787982039982112),(1262,3137917),(1270,3121273),(1271,544982289659494420),(1273,1058472919582498986),(1278,8560329682332281020552),(1281,945824577541351404649922805790),(1287,12544200348022960726041),(1288,68727597834332),(1290,1071983718397690025),(1291,11363460092572981239833),(1292,195720653922372),(1294,195720251088973),(1295,13624737991),(1296,1058473471284469929),(1298,1603350193397932105),(1299,71939757092565227463319718),(1301,13577312605488510935113),(1306,195720318378020),(1311,1720444884228071518),(1317,7010609521507941212313),(1318,12987016787982040137801),(1320,11363577186163292930073),(1321,4464621025928227291209),(1328,572023680713678942),(1329,563016481123303480),(1334,563016481458847800),(1342,2877899259225504448536),(1344,1585355586030780508),(1348,1720475121737383995),(1350,1657393389933281360),(1357,128656686538949),(1359,15705358435),(1361,131957302050973),(1362,11585127268431583174682),(1363,107606351922296704683540516),(1364,167680758104094),(1371,572023680512303195),(1374,1711436585126076507),(1375,13577312606038266601520),(1379,767545796013791509567739592732),(1384,1878060424416108612),(1385,13135613063733839470612),(1386,29017651170518961221894172),(1387,1720444883153936415),(1388,1720444883153903647),(1389,1396176911138742319),(1392,1711436584387518493),(1394,132507057873052),(1399,544994935116832809),(1409,1720444882952609847),(1410,1711499815500619836),(1411,195720318378052),(1414,122608030015637),(1416,115461271264297046370148446),(1424,89464975092337560468619289),(1434,1693453527530406009),(1438,1884259),(1439,126458065084500),(1441,1531277205324841037),(1445,1603350194001715241),(1446,38386272807148185243189276),(1447,1008921229187940551),(1449,11437553315291949621270),(1450,14094708658021329199151),(1452,8855491107651666583633),(1453,918838790138970266),(1454,68727597793340),(1456,12986944728738533318729),(1458,229255355785283),(1461,8781690615065019236521),(1464,213860716535842),(1465,1720444884227989583),(1466,8120975442),(1467,1769967986112372780),(1468,8855473106448706035808),(1469,14093884491596361588791),(1470,128657827389637),(1471,1603340845535633449),(1473,563016481458888789),(1476,8855473099851636269140),(1477,11363577187812761837597),(1480,1917027),(1482,14094897809208430526543),(1485,164712784203381060304669810682378391371804),(1486,6896259451301740873991538648252436),(1487,14021128846211247677481),(1488,1751970081485447198),(1489,1878217105225719842),(1490,1589431),(1491,216059739791394),(1495,3136320334183736295454),(1500,115457101678586854822494238),(1506,15386052784834734522439),(1507,115461271246282647860666462),(1512,520009945263184042463282894520155323465752),(1515,208915598368813),(1517,1062978720179380399),(1518,1765480878152605755),(1519,14020939695025891532845),(1520,855784545857093782),(1524,544982287713116185),(1525,1603350193397997645),(1530,130305551278274),(1534,544997684500004920),(1543,23576045938032805247467550),(1547,14093884491595489140783),(1553,208915598680141),(1558,66528037658660),(1560,1720444884227645487),(1565,878300893853974677),(1569,1720571878760570927),(1570,195720317820963),(1582,1720444883556900943),(1583,878304192523108507),(1585,11437553315291949621286),(1590,131956429430987),(1592,195720318345284),(1594,1080966173539803194),(1599,1878214906202464290),(1602,873787398823288983),(1610,8707921659766498492578),(1612,8560329690579020873890),(1617,13135468945795038224429),(1621,954862088324022309),(1623,2089072),(1628,1589429),(1629,131407411994782),(1634,990909029164458135),(1645,544996034964029478),(1646,29017651170518961557438492),(1650,195729177788484),(1651,229264282435652),(1656,139104060407995),(1659,76775644937549720843518036),(1665,122608030023835),(1680,66527702114372),(1689,126452360945775),(1690,1720507014486941758),(1691,72544183090872744565268586),(1695,138554573144173),(1710,837768498012176421),(1711,1071983718196240553),(1720,107601113317211693811941429),(1722,138553499222109),(1727,113811936993429),(1733,15704498285),(1738,13135135721761327120452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438119 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155209fc4f11199 0x1354004414389aa 0x29e24480a68013 0x1baa04fc09f04ad) (w 0x1e143c486e30316 0x35fc09741498746 0x4fa0a5cb7d1536 0x1ad20b1c05d161a)) (q (w 0x269c48d41779742 0x5fe1f4805c82fb 0x6a0c2c53f030d 0xc4068401b845e) (w 0x374097403184ca 0x6845f040d181ae 0x6415a8834830f 0x62e069813e8313))) (q (q (w 0x110c2a189450291 0x2984403848b091a 0x18a4345898316ea 0x2b5c40c8a7c8293) (w 0x2aa404f41b196e6 0x1ac433882071022 0x7720e6c5430a82 0x19c430286030c62)) (q (w 0x4441b1824f06ae 0x294c4e9813701e2 0x201c3f8846b039a 0x20243dd87ff130a) (w 0x172088c3270d16 0x30c2f240cd819a 0x1a2c4be8a2a826f 0x24d410286a283ab)))) (q (q (q (w 0x2004287850d132e 0x1a2c1ab86311422 0x16420ebc46b03aa 0xe143a5857b0166) (w 0x81449a809f144a 0x34060813e8167 0x40c06982750216 0x18c4129400d828a)) (q (w 0xf40f789f283bb 0x265c0ce859083bf 0x8241e8419d9356 0x7862c585910af6) (w 0x78e35983eb0ac5 0x1aca09bc64f026d 0x7be6188ad9016a 0x24f205ac6310169))) (q (q (w 0x80e2f281f58182 0x81e28585070ee1 0x15b419980ff16b5 0x4b40ef40ff83da) (w 0x2e464a813f00ba 0x70c07f412d826e 0x77e06085e48387 0x14a10dc2a70bc9)) (q (w 0x1b6c341847d084e 0x8761c882650b66 0x89609f8d0300b9 0x8be37a81630525) (w 0x29e27f8919014d 0x12da11dc0c300b9 0x1e74469423d86da 0x16aa11fc3e911aa))))) (q (q (q (q (w 0xf0c1e98d350346 0x4840f9803d096e 0x3042ee80cf01f6 0x8fc0b486170186) (w 0x3e4356812f00ba 0x5a407d823c819f 0x57446a40fb81f2 0x4bc06780fb0243)) (q (w 0x265407c853d00ba 0x5a40fa818a819f 0xbda0aec0f901f7 0x1ada0d1c13f129e) (w 0x2e409040cf819e 0xc7c35b853d00ba 0x33e4ca80f9019e 0x1c2a06dc0db11cd))) (q (q (w 0x28c56b881916e6 0x25c43ff82fd130a 0x14fc4d641f58d1a 0x37c3268022847b) (w 0x2e605c816281bf 0x33211fc995119d 0x52c25740cd8212 0x14fc467410982c6)) (q (w 0x1e94120c6b30297 0x42608484b28493 0x14c408480b90965 0x6e00d895a8173) (w 0x26ba084caa30235 0x2c1a08dc5df03e2 0x58a126c8710dda 0x9c4105425386da)))) (q (q (q (w 0x1acc31181fc8417 0x12440b3800484af 0x1ea46168b6503fe 0x26ac5c888d319ca) (w 0x82c6af400591aa 0x10e408f801a83ff 0x6e51f87570c4e 0x6a105c70d0d19)) (q (w 0x14043a7425984e6 0x197437f426b8912 0x1c0412c88e684db 0x261440387f11002) (w 0x1c0412c42718ffe 0x261440387f11002 0x73c43642598ffe 0x8840d741cf90e2))) (q (q (w 0x88638089ab1432 0x16c13bc5750291 0x9b650e826c84fb 0x16320c6c18d0f51) (w 0x31c0dc416b82d6 0x5aa063c779093e 0x31fa0b5c5770bf6 0x26ac136857704e6)) (q (w 0x12244c780c68373 0x69628381a4818f 0x31741398baf16e9 0x1a3c3ff89851002) (w 0xda4186426d8aea 0x127426d82430562 0x261422087bb034a 0x20240bd898f0ef2)))))) (q (q (q (q (q (w 0x14fc24488010ffe 0x24bc1078284834b 0x263c13581b884ff 0x234c5bd88808373) (w 0x1a2c3ff898504d7 0xa6e46a828d912a 0x261440c875d0229 0x5fa08ac68f0ffe)) (q (w 0x5fe51f81af0a7a 0x98c3ab429d91a6 0x82418542a19186 0x1a74030818f0506) (w 0xb5c03086de8507 0x632030c38701aa 0x165c4c48a61023e 0x21bc430834306fe))) (q (q (w 0x1e9415040d580ea 0xa86489884e831b 0x33c1948269113d 0x23a434587ff130a) (w 0x2262154c6d51112 0x3e40bf42b1866e 0x33c29f81cd16b2 0x26141348b110562)) (q (w 0x201c3ff87010fe2 0x1a2c0d586d51002 0x30ec49e42a98552 0x2a8c5838379001e) (w 0x24da007ccf10bde 0x14fc48d80a116c2 0x3c27a80f9172a 0x2b40678329113e)))) (q (q (q (w 0x22cc47482ab0cba 0x222447d8873107a 0x1d744c288011356 0x1a3c40487bb0ffe) (w 0x12ca007c6d500ea 0x28667884af0212 0x8fc4a686b11499 0x1b5427a80f90492)) (q (w 0x12c050829a8213 0x20243dd88a90212 0x1b5434787ff130a 0x3e1548075001e) (w 0x1ac410c8a810245 0x1eec120823f064e 0x1a2c3ff8809130a 0x3f427a80f90a5e))) (q (q (w 0x1b5418e82c504d2 0x572050c00f024a 0x4d408d41238626 0x4042438371012a) (w 0x8e45fa82f706da 0x7cc25784b302d2 0xc9c0aa81fb03fa 0x90411f81430c46)) (q (w 0x1b5402583130246 0x12bc12984b2812b 0x46e0a388808203 0x4d6120823f0d62) (w 0x3e4080414380ea 0x12c04a81430203 0x1d434787ff130a 0xca406741438daa))))) (q (q (q (q (w 0x2224474889f028f 0x3c050814282ab 0x24f41d38a14801f 0x20f413c846e8143) (w 0x15d463882c11946 0x21a44688b790c52 0x5a42f780e30142 0x8dc35881fb03fa)) (q (w 0xed4120823f0c46 0x1d4c4d58313001e 0x261440389451002 0x1a3c40487bb0ffe) (w 0xc4c0ae86d500ea 0x253435880048143 0x124c120823f10d2 0x1ffc4c28801076a))) (q (q (w 0x1d434788090f76 0x30ec25b40058daa 0x33c4551893d071e 0x3c050800501f2) (w 0x261409a400584d2 0x28603a868f0ffe 0x38209ac0050daa 0x31b40408cb90952)) (q (w 0x3f42f285330a62 0x1ac45e385b9002e 0x1b54120823f0c46 0x32e41c784b681c3) (w 0x1fe18e816900fe 0x4d414d892901c1 0x452070c005001e 0x5544408895028e)))) (q (q (q (w 0x1d434787ff130a 0x1400786d500fe 0x2252007c0e101f2 0x386440807f828e) (w 0x4d649486d50562 0x2b4a002c005001e 0x21b44a384a500be 0x23a441b88ad123e)) (q (w 0x1a2c400898f1356 0x17e18980fa801f 0x249c01781ed0385 0x17e02f810301ce) (w 0x23a444181151131 0x5c0ef8cb881f7 0x188c31488d1002f 0x22ea081c8951512))) (q (q (w 0x83c48a4115853e 0x20dc436894714a2 0x1c9405a414380ea 0x5ec0d280c70d66) (w 0x12240a184f70a7e 0x1ffc4c288010ea6 0xf20a1c0750d1e 0x35e11d812f01ae)) (q (w 0xb6445d814300bd 0x4be2e680050daa 0x227c431827d1135 0x46e03a811a8287) (w 0x22ec14b82730325 0x46c43488810d62 0x2dcc314870f0e6e 0x225440c8a8915ae))))))) (q (q (q (q (q (q (w 0x4bc05080fb11aa 0x1d744c288010356 0x1b5403a868f0ffe 0x197413840a1800a) (w 0x23a4473828b10da 0x74207dc8011356 0x29443e78209040e 0x20ec4388181018a)) (q (w 0x1d434e8a3f110e 0x82431a8b9c8237 0x21c52887cf0d66 0x20f40c08067018a) (w 0x46c44488fb10e6 0x197412c408780ea 0x4be40089ab0be2 0x19c3d480ad0fb5))) (q (q (w 0x23ec439883d0aee 0x51e3a980751112 0x51c434812f11a5 0x3ec04385430a82) (w 0x1d4c4c782d91176 0x1ffc3ae89851002 0x1d434788090f76 0x21e05080050daa)) (q (w 0x225207dc18d1189 0x150407d814704d6 0x21c58882b10a86 0x1ffc4c2875d0142) (w 0x1403a868f1002 0x21e13480058daa 0xca407440a182ae 0x3a63d38c6316a6)))) (q (q (q (w 0x21fc44987a71181 0x26140a5810281f7 0x1436a868b0ffe 0x1646a80a1010e) (w 0x235400280870519 0x2dfc13c8aa6800b 0x213c3be886902da 0xed4467888103de)) (q (w 0xc4c12b85ef012a 0x261440089ab0926 0x2cd440487bb0ffe 0x235436a8269000a) (w 0x1c2c3728190810f 0x21b40488852812b 0x28644188bf106e 0x4745b9809503dd))) (q (q (w 0x21344198cab03d6 0x1d74400875310ce 0x1a2c3ff8985182e 0x20b45f48846812b) (w 0x21a2081c87f10c2 0x25441a884f0122 0x20043a980a10206 0x21c00288290d16)) (q (w 0x24441e40958daa 0x222442c88c510e6 0x20043a98269012a 0x21e00280870d16) (w 0x21c36a814b0245 0x22ec064884e810f 0x1a2c400875310d2 0x21c0818005010e))))) (q (q (q (q (w 0x642043c269000a 0x2dc42b80ef0cde 0x8f451f81ef0e16 0xcbc29f81cf0646) (w 0x3e414e40958662 0x20a406780950143 0x1ffc4c287010ea6 0x20044d5808700e2)) (q (w 0x25600286d5166a 0x4bc42b80911075 0x8b2048c8010ea6 0x1f042ea816b02ca) (w 0x21143488c310ba6 0x1943768871049a 0x200438089ab0122 0x22ec08d87ff130a))) (q (q (w 0x1d4c16c8829012a 0x1eec3ff875d130a 0x26ac04380711012 0x1436a8b351002) (w 0x221c6b8886080cb 0x26ac04380650123 0x23540028b351002 0x14fc0ea81e680cb)) (q (w 0x6bc5fe85f116e6 0x214c42b8a3f0c4e 0x1ffc4c288010e02 0x9a403240878d1a) (w 0x19403f88ce80cb 0x1b5434687ff130a 0x31a03fc0051052 0x13dc56c81ef0e4a)))) (q (q (q (w 0x1b940c18ba2812b 0x2d445d8085109e 0x2d4c1948ad70002 0x233c44a8a8918c6) (w 0x2614400806500fe 0x1b5434687ff0eba 0x235444080051052 0x19636a88ce800b)) (q (w 0x95c49380831151 0x48c067853f0222 0xb440d583130132 0x14fc04a407f930a) (w 0x2163ff89851002 0x194042807f1175 0x1ffc02f82d9000a 0x1d202fc8810d1a))) (q (q (w 0x17e02f807f84d2 0x19cc5bf83b90029 0x8140518025037a 0x264c079876f0616) (w 0xaac0b680ef0e16 0x1fc440089ab0d3a 0x30c43ae88070de2 0x5634687ff130a)) (q (w 0x26c441386030351 0x21b40b680150c5e 0x1a74441885304d2 0x20043a982d90132) (w 0x9634687ff130a 0x39453e89d31151 0x7ec493861701c6 0x9d4189809904ae)))))) (q (q (q (q (q (w 0x5443340958a7e 0x188c04a80b7909a 0x8f40428c3115b2 0x261416c80990646) (w 0x1a3440487bb0ffe 0x2dd414186e4812b 0x263c1398ba700d2 0xc4c00640c78ea6)) (q (w 0x39c07f802e801b 0x3264938cf1026e 0x246c06a876f018d 0x30c456c80b70e16) (w 0x2614403894516e6 0x32434688010ffe 0x26404a8123001a 0x1402f802505b2))) (q (q (w 0x1fc13488810daa 0x28d40a7801a801b 0xa2c436865d12b6 0x1e3200dc8e7129a) (w 0x1ffc4c2801b0a7e 0x26ac38088070fe2 0x24f2012c68d1002 0x22c426184af071e)) (q (w 0x3e4067817f0222 0xb440d583130132 0x31c110887080bf 0x1bac48d876f0f2e) (w 0x2dcc6188ad90e16 0x1a3440087ff130a 0x9402f88bb00ff 0x1fc43ff89850036)))) (q (q (q (w 0x20044d58701100e 0x25636a82d90d1a 0x254443812f10c1 0x6c012805f1176) (w 0x26ac38087f1130a 0x1a3440088070ffe 0xb6400286d500ea 0x221a00dc269001a)) (q (w 0x73c19189c7002a 0x2dcc00a402580ea 0x3e40bf888710e2 0xb642498087004a) (w 0x26ac3ff89850e02 0x5603a8b351002 0x73c04281b9110d 0x1ffc4c2880100ea))) (q (q (w 0x9403f8090804b 0x26ac03880151176 0xb6403a8b351002 0x26436a801b04d2) (w 0x3646a800d000a 0x1a343ff898501c1 0x1b5400688cf00ea 0x2c0c0428262802b)) (q (w 0x1ffc4c2853f132a 0x218c06388928037 0x1dbc392873701d2 0x474385891b0e1e) (w 0x26143b48b731862 0x1a3440087ff0eba 0x233c00a801b0356 0x1b5400680750d1a))))) (q (q (q (q (w 0x2dd40308354804b 0x3ac0c78b4300d2 0x33dc42488631326 0x1a74012808b1aba) (w 0x233c40386f1131e 0x1a3440089ab0ea6 0x1404c800d00ea 0xa02012c0150daa)) (q (w 0x9cc5cd82fb02de 0x2e2c40c8ad716e6 0x9443d886110fe 0x26143a988cf002a) (w 0x1d434688010ffe 0x3f200ac6d5001a 0x17aa012c125012e 0x8440378c99143e))) (q (q (w 0x4940128159008a 0x2242012c31d0272 0x4c02fc8930e82 0x1c9437c873701d2) (w 0x30c448d870b0e1e 0x20043b48b7315b2 0x1d744c288070f1e 0x2e9a030c68d0ffe)) (q (w 0x224411a87a102ca 0x449040699126 0xb8c27a80690652 0x30c4030891b0356) (w 0x26ac04c801b15b2 0x2dcc3ae8801131e 0x1a343ff89850092 0x15ac07680a28003)))) (q (q (q (w 0x97c5bb8ad1094a 0x1c2c1e086f90026 0x2b5c1c3846b1236 0x21ec43f887d1032) (w 0x1eec0128b730002 0x26ac4c7878f130a 0x200440387ff1012 0x12400680990d1a)) (q (w 0x60328005002a 0x18607d8741115d 0x188c0308017109d 0x4c02f87a71242) (w 0x2b64618870b0df2 0x404c801b055a 0x26145b988070f1e 0x124012868b0ffe))) (q (q (w 0x1940068015000a 0x6cc5bb8234802f 0xf0437c801304be 0xe1c235891b0e16) (w 0x21fc43e881915ae 0x26145b9801710f6 0x1ffc4d5898f0f1e 0x943458801100e)) (q (w 0x3404c80650002 0x600280150092 0x454000800d0269 0x1b5400a80490002) (w 0x82a000c8d5000a 0x2534436895b056a 0x2002c8e7106e 0x180c622400d84de)))))))) (q (q (q (q (q (q (q (w 0xb045a6832d181e 0x18dc2ba8989137e 0x201c4a288011356 0x1a343ff89851032) (w 0x188c11e8100802b 0x2e94049803703fe 0x5e03681870096 0xe200dcd33156d)) (q (w 0x21a40e688d1142e 0x201c3f88d33135a 0x2b5c40089ab0ea6 0x1a343ff89851032) (w 0x5c0d58895106a 0x33c193800d0002 0x1b5434687ff130a 0x3436a89c900ca))) (q (q (w 0x960c48868802f 0xb6c3ab4017802e 0xdac2088985009e 0x36c04e88010ffe) (w 0x21b400282b50d1a 0x239c41b894d1132 0x12bc1bc8ce6800b 0x1b4454804b0212)) (q (w 0x20243dd88010002 0x5c34687ff130a 0x45c05040378daa 0x1ffc3808985006e) (w 0x5c002868d1002 0x1601286d5001a 0x34dc0458d5d0489 0x3400b80050542)))) (q (q (q (w 0x47c60740058daa 0x336c53082c10466 0x23945bc85751312 0xad4139800f00da) (w 0xa5441b886d117e 0x261440389451002 0x360d5868b0ffe 0x19c56982b503e9)) (q (w 0x225445488bb106a 0x3e036826f10d2 0x22bc03381f515a5 0xdfc5c488951072) (w 0x261400786b314c2 0x20044d5898f0ffe 0xad441c40178d16 0x1acc530801706fe))) (q (q (w 0x263c3ff8985001e 0x5e34588011356 0x20d440c82b504d9 0x225443488d11176) (w 0x261400780170a86 0x20044d5898f0ffe 0x2dd200bc00d0d16 0x2e9c50789ef0522)) (q (w 0x2f7441c806704e6 0x29841bf8b89112a 0x3c3a986b30d6e 0x2dcc40089ab131e) (w 0x9634587ff130a 0x5201bc1431125 0x20cc43388c1142e 0x31417d8b9c802b))))) (q (q (q (q (w 0x52201ccb8b00ce 0x20e2027c86f0686 0x54027826d0072 0x942a180371032) (w 0x3c0d58753052a 0xed440089ab131e 0x26145b9826f002e 0x14006868b0ffe)) (q (w 0x219a00ac6d50002 0x20e2012c833056a 0x9402782b504ee 0x26ac4c7800f002a) (w 0x9bc00b83b51002 0x4002868b001a 0x2944431400d8daa 0xa846ae8cf7105e))) (q (q (w 0x4006808b04de 0x1434588010ea6 0x4f400040058daa 0xdc42978cc4801b) (w 0x32ec0ff8d5f144e 0x6840c38ba50396 0x2e418f8168801f 0x130c041801b01f2)) (q (w 0x34045800f024a 0x1ffc4c280cf064e 0x14032826f0d16 0x22a2007c6d50002) (w 0x1be400988bb0e82 0x206456b8b730e16 0x201c3ff878f130a 0x6ac04c806d0d16)))) (q (q (q (w 0x271416e8bc48027 0x2e244608b3f0d66 0x201c4a287f11002 0x1c3c3c3870b0e92) (w 0x26145b9881915ae 0x16c0a440158ffe 0x544688b3d10d2 0x22c00981ab0d16)) (q (w 0x1b54032800f001a 0x6c2007c0050002 0x7341138a5301e2 0x6ac03688a908d6) (w 0x1ffc4c288070fe2 0x1ffc4c281210d16 0x26fa009c0990d16 0x1cdc3cb88d302a2))) (q (q (w 0x2dcc38786eb11a2 0x25144c2881915ae 0x200440387ff0e02 0x8c454f868b156e) (w 0x3404581ab0026 0x1400082950daa 0x41338065001e 0x6436288db11aa)) (q (w 0x16cc4fe40018da6 0x446c400584ca 0x2b41738846801b 0x1bfc5b88b74801f) (w 0x1bdc4d582bb17d6 0x4e3458801132e 0x56349880104e6 0x4c1db82bd1151)))))) (q (q (q (q (q (w 0x201c4d5898f0f1e 0x15d434582bb1002 0x9fa009c00d11a2 0x80a00bc579050e) (w 0x1ccc2f7801b8c82 0x35d444a84890d42 0x9600089970f52 0x5e342857b002d)) (q (w 0x3402186f7004a 0x20044c789970ea6 0x9636d88690d1e 0x2dc44d2850b0dfd) (w 0x328c2a1811302f6 0x9cc621826d0f52 0x243447b88ed0aea 0x251440087531356))) (q (q (w 0x1eec3ff8985100e 0xde000868f1012 0x5637b80170029 0x263c4cb8753006e) (w 0x94365868f1002 0x5e45d86db10d2 0x26143068c5d042d 0x1ffc0bd8021128a)) (q (w 0x1a2c15d8801100e 0x1b4467850911a2 0x1b6c43480750e32 0x2c45ba4021802e) (w 0x3401088f90aea 0x1d4434871900da 0x5e45d86cb002e 0x263c3a989970029)))) (q (q (q (w 0x56006868f1002 0xd040e5402190d2 0x1400e81a100d6 0x5c43487190026) (w 0x6445d802100ea 0x1d40368718800b 0x672009c8690042 0x340218c750e2e)) (q (w 0x1d4137868b1002 0x4c43480050042 0x1b34000800510aa 0x1042a384e08027) (w 0x22ea00bc0ef07de 0x2e0c43940138026 0x86000887710da 0x560028013002a))) (q (q (w 0x9613780591129 0x84006801500ea 0x1645d80050026 0x2152009c01f1001) (w 0x26c454640158002 0x474618891b016a 0x160028018803f 0x16341a8820915a9)) (q (w 0x17845ad402181ee 0x3d407b8288806f 0x15ec59080a88073 0x6dc0ca8003048e) (w 0xe0b6822904aa 0x1ce43a6877f109e 0x183430587070e06 0x1bc44c2800d062e))))) (q (q (q (q (w 0x1ffc4d589970ea6 0x124c3468801100e 0xa544348593000a 0x123c2a28440809f) (w 0xaac0c1869f1236 0x5b400181b71326 0x201c37887531356 0x17dc3ff875d130a)) (q (w 0x1c0c3bf8739126e 0x182c383874d04aa 0x1a344008997062e 0x34007884f0c1a) (w 0x1ffc37889850eba 0x124c346804f100e 0x3e4348593000a 0x1042a282991359))) (q (q (w 0x1b7c15582851236 0x2bbc00182290d0a 0x1bc43bc875302da 0x1ffc3ae8985100e) (w 0x1d3439c86ff126e 0x1bdc381877f0e0e 0x20044d58503132e 0x213c53185050d1a)) (q (w 0x3c00685930926 0xe46d8869000a 0x78a007c6db11a9 0x265c55e84fb0bde) (w 0x1eec3ff89851002 0x8fc35888cf1012 0x3c3ff89850482 0x246a020c2650b66)))) (q (q (q (w 0x90c49b82ab172a 0x13ec29f8c231112 0x10444f88e904de 0x26140218003001e) (w 0x20243dd87ff0eba 0x20044cb86f7062e 0xe346800d10d2 0xe001807b120d)) (q (w 0x362c32082031129 0x37406b400f8bde 0x1061018bdb1976 0x17bc350803915a9) (w 0x1bdc5cf88fb0082 0x26ac4cb875303d2 0x2164346816d1002 0x21a424989050c26))) (q (q (w 0x1400180cb0aba 0x2a9a01cc6db0002 0x213c0b68b9f0ace 0x1a8407b86f71356) (w 0x1a3c40089970d46 0x308c5cf8852809f 0x460088bd080b3 0x2d2c0dd82290066)) (q (w 0x1f943a6884f02da 0x16401386ff0e0e 0x1a8435180f7009e 0x1eec00686f7001e) (w 0x26ac4cb86f1130a 0x200440387ff1012 0x164c00284930d1e 0xe4045800310d2))))))) (q (q (q (q (q (q (w 0x17e4258aa680b7 0x80c2f78011154d 0x1c2c2a086b30c46 0x1d343bf80330376) (w 0x1bfc38387030fca 0x164570822911f6 0x26143dd8b4b0dee 0x20244d589970de2)) (q (w 0x5b440088070ffe 0x184c42c88e90d1a 0x124c01c805b120a 0xc4348593000a) (w 0x1046c540118002 0x3042f640338bde 0x68c10a8cbb024e 0x214431080d104ea))) (q (q (w 0x23ec5018041064e 0x102417c859303d2 0xcc35086a3004e 0x1bdc2ae8043113e) (w 0x2d541558001132e 0x1d7444f826f1112 0x20043ff8043130a 0x1406584930d1a)) (q (w 0xce46786db001a 0x2b940c580d3006d 0x2254469801b0c22 0x1c2c0e289a7064e) (w 0x24dc4408ad9015a 0xc1c0198c230dfe 0x3c35086a309ea 0x10c4c2875d0dee)))) (q (q (q (w 0x1a3c40087ff132e 0x21a400688d50392 0xe46d80110006 0x2a34339816d03b9) (w 0x1e6c3bf846d154e 0x1c1c49b87030e9a 0xc8c3008a6d0a06 0xc5c40387f11356)) (q (w 0x1a344008997060a 0x1b7c00b870a801f 0x2bbc114837d0d0a 0x201c378877902da) (w 0x20044d587ff130a 0x1bfc42787910d1a 0x29b4007850303d2 0xc8c2ae84930c02))) (q (q (w 0x20044cb8305062e 0x140c531400f8d1a 0x3c00240118c0e 0x3e006800310d2) (w 0x5e44e826f110d 0x6e44a826f1101 0x27c33680b50556 0x1fc430089370e96)) (q (w 0x1ffc3ae8985100e 0x265c18283170086 0x44434868d1002 0x3c0d58003001a) (w 0x9bc00f8882801f 0x1d741828437126e 0x1ffc4cb87f1130a 0x13ec2828801100e))))) (q (q (q (q (w 0x1804536868d0022 0xc434800f001a 0x9c20b8d94801f 0x124c69f8b050e66) (w 0xc144d58667000a 0x43468801132e 0x2e7c49e8848803f 0x180453686a3004e)) (q (w 0xc144d5866702a6 0x15743468801132e 0x21440f88c5e8067 0x32ec01e85e50bda) (w 0x33402e813f01ba 0x32c00f80330182 0x199c43484930aba 0x34002800f0006))) (q (q (w 0xed4027401f8002 0x18a019c0050926 0x7540cb80b50a86 0x1dfc019805f03ae) (w 0x9c1838703126e 0x180453680590d46 0x26ac00780050926 0x1a344008997060a)) (q (w 0x7c4348003001a 0x27c08e8aa8803f 0x19cc00b86310c5e 0x9c0f48413151a) (w 0x26143ae8305160a 0x1ffc4cb80430fe2 0x29b43468801100e 0x43338d3f0356)))) (q (q (q (w 0xc43480050926 0x157400f800d001e 0x36419f81e4802f 0xaac01f803d04ea) (w 0x30c38586df021a 0x27c3fd87490182 0x188c318862f049e 0x33742048a8d0ce6)) (q (w 0x1a8c0108307004e 0x1fc44c2875d060a 0x201c3ff89ab132e 0x1804536868d1002) (w 0x199c43480050926 0x7c0d5800d0006 0x400780170aba 0x7bc4de8880802f))) (q (q (w 0x19cc336855f0c46 0x1c1c49b874d013e 0x6ac2dc88cf1846 0x18043518307060a) (w 0x27c1558aa88067 0x19cc44186310c5e 0x10dc66e826f151a 0xde18286010356)) (q (w 0x21f4339855f03dd 0x22443a6826f013e 0x308c0eb8707126e 0x1a8c1838033006e) (w 0x1fc44c2875d060a 0x201c3ff89970086 0x1804536868d1002 0x7c00b81ab0926)))))) (q (q (q (q (q (w 0x21a4001800f001a 0x2afc31f4003800a 0x1c1c3f48adb126a 0x3c563866c801f) (w 0xe00188da801f 0xd140d34017995e 0xed402285a704de 0x7e429816d154e)) (q (w 0x6ac137800f1105 0x239c3268275003e 0x1c0c3bf86cd086e 0xc140ec831703d2) (w 0x1d7400686010022 0x1ffc4d589970fe2 0x199c3468801100e 0x164c0028493002e))) (q (q (w 0xc434824b0d5e 0xc36d88548007 0xc468400f8002 0x1a8c104858c8023) (w 0x97401340178c1a 0x1a8c1a8816701ee 0x180453682a51346 0x20044cb86f71356)) (q (w 0x3a00fc5750d1a 0x2b6400d400f8d9a 0x3c4678ae1035a 0x1ffc4c28807128a) (w 0x15d44d58997002e 0x236c34688010086 0x46006801110d2 0x42009c0130d19)))) (q (q (q (w 0x56c400401b8d96 0x23a2013c24b0d1a 0x142498027003e 0x3c00d801110d2) (w 0x23b40018012800b 0x400d8005001e 0x29b436588f2800b 0x1447b88e509f6)) (q (w 0xc00780110496 0x442e40038002 0x3e000861e800b 0x2102008c0010a75) (w 0x444640138002 0x7e00083248037 0x2fa013c001008d 0x405340338002))) (q (q (w 0xe00180188003 0xde44089211129 0x6b201cc4fb117d 0xfe4cb860915ae) (w 0xc03a80250019 0x2262001c01910d2 0x13fc45f4025837e 0xa020cabd0d42)) (q (w 0x99c001404384f6 0x13e27d8184808f 0xfc42981991105 0x2aa01fc99717ae) (w 0x1d745818b55134e 0x71a02cc329130a 0x220202dc0030976 0x10c027405980b2))))) (q (q (q (q (w 0xc060822e809f 0x10c00b830880bb 0x17e18186a6802f 0x233c40089970065) (w 0x18608780268067 0xca45aa893702f9 0x2f5c56b8c230c12 0x265c46d88cf1102)) (q (w 0x1ffc3ae89851002 0x11c031c8950d1e 0x19e55e88ce80cb 0x19636d86cb00c9) (w 0x1a601681070259 0x157444a805911b5 0x1a3c3ff804700c6 0x2354128889480b3))) (q (q (w 0x164032868d11b6 0x226412888e880b3 0x13e4d488db009e 0x265c46a860100cd) (w 0x92c366868d1002 0x86a02cc06500b2 0x18e001864100ee 0x892032c6410435)) (q (w 0x32e4060805d0636 0xe1c0f0405d8006 0x227c448889302be 0x10c35086a301ee) (w 0x13fc01c406798ea 0x15dc1a880168073 0x1ccc35180f7113a 0x157402940179b16)))) (q (q (q (w 0x15dc583802106f2 0x8600184f50926 0x23ec45881d711cd 0x141402f406b9b16) (w 0x16602c800c80bf 0x1b637f8b4d02ed 0x1be42982b7106d 0x20e4038cc5d03a5)) (q (w 0x1d656b89970c12 0x1d415780711109 0x1c64cb860915ae 0x1d644182af106d) (w 0x1ffc4a2898500e2 0x1a2c0b98801100e 0x214c156888280e3 0x2f441948bde80f7))) (q (q (w 0x29f43b180350572 0x18240948ad70e16 0x265c02c8099112a 0x20243dd88010ed2) (w 0x1ffc4c288d118ba 0xabc43d40358086 0x164038807f905e 0x1a2c01a88ce80e3)) (q (w 0x11c0d5807111b6 0x200401f8894806b 0x23443ae8807128a 0xd8434587ff130a) (w 0xd6023803500b2 0xfe43f82af1065 0x22ea01ac6db0069 0xd40064071821e))))))))) (q (q (q (q (q (q (w 0x1415b8012806b 0xc0cd8174800b 0x24042e18d208107 0x6c1578012810b) (w 0x191c23a86828027 0x20d415788808037 0x12402c8047010f 0x14a045c003008e)) (q (w 0x2460018427084a 0x12040a2861b011d 0xc03e80910102 0x42c27a88a48123) (w 0x20452583270256 0x362c0a0807d12ca 0x277401b40938006 0x25665c8002806f))) (q (q (w 0x14c27a80370e65 0x236c00180950722 0x1a0c31186490126 0x16cc03b80630122) (w 0xd4045800d04ca 0x80201bc003008e 0x51404780bb1442 0x16cc0328ae500f2)) (q (w 0xba03cc00304ca 0x7e438a81450a92 0x1a0c240803b0c36 0xee001896504ca) (w 0x4ac02a80011175 0x5c41a780230266 0x15c01880af033e 0x204008817904c2)))) (q (q (q (w 0x259401d801f001e 0x1e46c580830b66 0x1641518037009a 0xd4023808b001a) (w 0x2774020400f8006 0x317c05280550d6e 0x2dac09d83270896 0x16cc01e8223033e)) (q (w 0x53464280ba8023 0x98c4d0401f8006 0x24000880f014a 0x362c02b81630082) (w 0x1c402a4001801a 0x2ec028808d0013 0x440a0801f0002 0x7dc015800d1b16))) (q (q (w 0xdc0268079005a 0x1641518083008e 0x109c00d808b054e 0x99401a85b30d06) (w 0x7042d34011801e 0x2ec05e835d0526 0xac04a82130002 0x4421784230b66)) (q (w 0x1e40068d8b010a 0x1641518047009a 0x3c01a808b006e 0x4c4004401b8006) (w 0x7c00080bb00a2 0x108c217801b0282 0x20c007802b0022 0x1e40068d8b010a))))) (q (q (q (q (w 0x1641518047009a 0x601a808b006e 0x292c17c89ed0135 0x188c32489bb064e) (w 0x1e46c580850002 0x1641518037009a 0xd4045800d04ca 0x2d3c2d24001808e)) (q (w 0x1dc1328683043a 0x12ca004c0030b66 0xc017828f020a 0x3c08381b4801f) (w 0x362c004862302c2 0x2600180630052 0x192007c2af10f9 0x27b439986a10bde))) (q (q (w 0x76c004803f0a12 0x1d400e804b04c2 0x22c006800102e6 0x20c13285b3008e) (w 0xc01a80590546 0xf6402c40018db6 0x54000c001008e 0x1504036806a8013)) (q (w 0x2c443048bd715ae 0x446d8c23002e 0x5604380588023 0x1a4040810500b9) (w 0xac200bc00300ee 0x5a008c0010022 0x284200bc00300fa 0x400688d507ae)))) (q (q (q (w 0xa8c02780168037 0x2614008800900b2 0x20044d589970ffe 0x6c00680010d16) (w 0x540d580470116 0x2240014011808e 0x5e03f8058802b 0x13d402d800b1971)) (q (w 0x18044f680030d42 0x54009800100e6 0x2e02c80470022 0x19cc059805d1161) (w 0x2064128802119ba 0x261427a83030602 0x28445ae89ab0fe2 0x1a2c40088070ffe))) (q (q (w 0x5c03986010016 0x1dc00a81730026 0x402c82a30926 0x24008855d0356) (w 0x260018043008e 0xbcc5eb822b04b5 0x2e45988c5070e 0xc0c0598cdd06ad)) (q (w 0x9c453860116ba 0x20044cb84191356 0x9443ff89851032 0x2a9200dc0430d16) (w 0x4641c3860103c2 0xca45818bb91152 0x8ac38387650572 0x2064128801b02be)))))) (q (q (q (q (w 0x265c4d5800b0832 0x2614403878f0ed2 0x1a2c400898f0ffe 0x265c03388db0086) (w 0x16434588011356 0x264003800d0002 0x24008855d0356 0x3c106400b8006)) (q (w 0x14444d581e1070e 0x28444008b5d0a26 0xfc009868b0c02 0x11b2007c04300e6) (w 0x19b41ab879b0c5e 0xc0440c8935126e 0x144c28887f1130a 0x201c3ff83b516ba))) (q (q (w 0x1a2c00786011422 0x4c01f801700e6 0x11c004800b02e6 0x1640d580110aba) (w 0x99c1ec40018002 0x600180590002 0x2641e82b710b1 0x1a2a005c6cb0001)) (q (w 0x87c03a400f8066 0x16400980010496 0x14c1bc81e08023 0x2d7402f84f50a06) (w 0xc02186011422 0x4125802511aa 0x1a2c40089971356 0x6ac0038015001a)))) (q (q (w 0x1e00180010d96 0x1c03986cd0021 0x11c00080590d96 0x92c01c8060800f) (w 0x1c00086cd0002 0x3a003c00d0016 0x17bc365804501be 0x20044cb8abd0e66)) (q (w 0x92c03d84fb0d16 0x4023804900b2 0x43668003000e 0x2844004400b801a) (w 0x92c03784fb0d96 0x1c0058001000a 0x9a400086cd00b2 0x190006))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h43 h44 h50 h52 h58 h59 h61 h64 h89 h96 h107 h114 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1067 6),Z1895,(R u50 Z2764 50)⟩,⟨⟨(R Z468 u66 66),(R (R Z4067 u43 43) u107 107),(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1291 u25 25) u58 58),(R Z2059 u72 72),(R u128 Z2903 128)⟩,⟨⟨(R u70 Z670 70),Z4161,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1490,Z2336,Z3373⟩,⟨Z898,(R u50 Z1701 50),(R u57 Z2505 57),Z3641⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3883,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1103 70),(R u70 Z1940 70),(R Z2805 u114 114)⟩,⟨⟨(R Z553 u44 44),Z4087,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1373 u123 123),(R (R Z2141 u44 44) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z714 71),(R u96 Z1523 96),Z2361,Z3434⟩,⟨Z933,Z1752,Z2630,Z3708⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4030,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1148 71),(R u7 Z1974 7),Z2833⟩,⟨⟨Z579,Z4117,Z579,Z579⟩,Z1409,Z2263,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u96 Z771 96),(R u96 Z1566 96),Z2390,Z3515⟩,⟨Z980,(R (R Z1825 u44 44) u52 52),Z2693,Z3776⟩⟩,⟨⟨⟨Z431,Z4048,Z431,Z431⟩,Z1202,Z2016,Z2856⟩,⟨⟨(R Z632 u69 69),Z4137,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1451 u25 25) u61 61),(R Z2302 u61 61),Z3318⟩,⟨Z845,(R u128 (R u96 Z1633 96) 128),Z2439,Z3577⟩,⟨Z1013,Z1848,Z2736,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1074 6),Z1905,Z2768⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4073,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R Z1295 u58 58),(R u57 Z2070 57),Z3052⟩,⟨⟨(R u70 Z679 70),Z4165,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1502 u32 32),Z2341,Z3380⟩,⟨Z907,(R u50 Z1710 50),(R u50 Z2560 50),Z3651⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4015,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1118 7),(R u70 Z1947 70),Z2811⟩,⟨⟨Z560,(R (R Z4103 u43 43) u107 107),Z560,Z560⟩,Z1379,Z2156,(R u128 Z3198 128)⟩,⟨(R u71 Z723 71),Z1547,Z2366,Z3469⟩,⟨(R Z950 u67 67),Z1778,(R (R Z2644 u113 113) u123 123),Z3733⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4034,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1155 71),(R u71 Z1988 71),Z2839⟩,⟨⟨(R Z601 u5 5),Z4121,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1414 96),Z2267,(R u128 (R u96 Z3297 96) 128)⟩,⟨(R Z787 u72 72),Z1573,(R Z2404 u43 43),Z3545⟩,⟨Z987,Z1830,(R Z2697 u114 114),Z3783⟩⟩,⟨⟨⟨Z440,(R (R Z4053 u43 43) u107 107),Z440,Z440⟩,(R u121 (R u89 Z1249 89) 121),Z2025,Z2862⟩,⟨⟨(R u6 Z641 6),Z4143,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1457,Z2317,Z3327⟩,⟨Z856,(R u1 Z1647 1),(R (R Z2460 u44 44) u64 64),Z3591⟩,⟨Z1034,Z1852,(R Z2750 u125 125),Z3824⟩⟩⟩,⟨⟨⟨⟨Z161,Z3874,Z161,Z161⟩,(R u70 Z1089 70),(R u6 Z1918 6),Z2782⟩,⟨⟨Z506,Z4078,Z506,Z506⟩,Z1312,(R u57 Z2083 57),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u7 Z694 7),(R u96 Z1510 96),Z2346,Z3386⟩,⟨(R Z919 u3 3),Z1724,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3661⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4020,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1126 7),Z1952,Z2815⟩,⟨⟨Z566,Z4108,Z566,Z566⟩,Z1389,(R Z2165 u105 105),Z3231⟩,⟨(R u71 Z730 71),Z1553,Z2372,Z3489⟩,⟨Z963,(R (R Z1797 u67 67) u107 107),Z2679,Z3746⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4039,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1176,(R u71 Z1997 71),Z2845⟩,⟨⟨Z613,(R (R Z4126 u43 43) u107 107),Z613,Z613⟩,(R u96 Z1418 96),(R Z2272 u107 107),(R u128 (R u96 Z3303 96) 128)⟩,⟨(R u1 Z804 1),(R u128 (R u96 Z1617 96) 128),Z2422,Z3563⟩,⟨Z998,Z1837,Z2713,Z3789⟩⟩,⟨⟨⟨Z451,Z4058,Z451,Z451⟩,(R u121 (R u89 Z1257 89) 121),(R Z2035 u8 8),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u6 Z648 6),Z4153,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u89 Z1466 89),(R (R Z2327 u105 105) u125 125),Z3335⟩,⟨(R Z866 u2 2),(R u65 Z1670 65),(R u128 Z2473 128),Z3602⟩,⟨Z1045,Z1879,(R u50 Z2754 50),Z3829⟩⟩⟩,⟨⟨⟨⟨Z187,Z3878,Z187,Z187⟩,(R u70 Z1097 70),(R u6 Z1924 6),(R Z2800 u114 114)⟩,⟨⟨Z527,Z4082,Z527,Z527⟩,(R (R Z1345 u25 25) u59 59),Z2126,(R u128 Z3097 128)⟩,⟨(R u7 Z701 7),(R u96 Z1518 96),Z2357,Z3415⟩,⟨Z926,(R (R Z1744 u66 66) u114 114),(R (R Z2618 u52 52) u59 59),Z3689⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4026,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1139 71),(R u7 Z1967 7),Z2823⟩,⟨⟨Z575,Z4112,Z575,Z575⟩,(R Z1396 u32 32),(R Z2169 u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨Z746,(R u96 Z1562 96),Z2379,Z3505⟩,⟨(R Z974 u52 52),Z1812,Z2683,Z3760⟩⟩,⟨⟨⟨Z424,Z4044,Z424,Z424⟩,Z1190,(R u71 Z2003 71),Z2850⟩,⟨⟨Z625,(R (R Z4130 u43 43) u107 107),Z625,Z625⟩,Z1428,Z2283,(R u128 (R u96 Z3309 96) 128)⟩,⟨(R u89 (R u65 Z826 65) 89),(R u96 Z1627 96),(R Z2431 u107 107),Z3569⟩,⟨Z1002,Z1842,(R Z2725 u61 61),Z3806⟩⟩,⟨⟨⟨Z459,Z4062,Z459,Z459⟩,(R u89 Z1263 89),Z2043,Z2892⟩,⟨⟨(R u70 Z661 70),Z4157,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1481,Z2331,Z3351⟩,⟨Z882,Z1693,(R u57 (R u50 Z2496 50) 57),Z3620⟩,⟨(R Z1056 u69 69),Z1886,(R u50 Z2759 50),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1069 6),(R Z1900 u69 69),(R u50 Z2765 50)⟩,⟨⟨(R Z469 u66 66),Z4069,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1292 u25 25) u58 58),(R Z2061 u72 72),Z2908⟩,⟨⟨(R u70 Z674 70),Z4162,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1491,Z2337,Z3375⟩,⟨Z900,Z1704,(R u50 Z2547 50),Z3642⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3884,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1105,(R u70 Z1941 70),Z2806⟩,⟨⟨Z554,Z4088,Z554,Z554⟩,Z1375,(R Z2142 u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z717 71),Z1525,Z2362,Z3437⟩,⟨Z937,(R (R Z1768 u3 3) u43 43),Z2639,Z3710⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4031,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1150 71),(R u7 Z1976 7),Z2835⟩,⟨⟨Z580,Z4118,Z580,Z580⟩,Z1410,Z2264,(R u128 Z3291 128)⟩,⟨(R u96 Z775 96),(R u96 Z1567 96),Z2392,Z3517⟩,⟨Z981,Z1827,(R Z2694 u114 114),Z3778⟩⟩,⟨⟨⟨Z433,Z4049,Z433,Z433⟩,(R u96 Z1204 96),Z2019,Z2857⟩,⟨⟨Z633,Z4138,Z633,Z633⟩,(R (R Z1453 u25 25) u61 61),Z2304,Z3319⟩,⟨Z847,(R u96 Z1634 96),(R (R Z2456 u44 44) u64 64),Z3581⟩,⟨(R Z1025 u5 5),Z1849,Z2742,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1076 6),(R u6 Z1909 6),(R u50 Z2770 50)⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z4074,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R u89 Z1298 89),(R u57 Z2072 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z682,Z4166,Z682,Z682⟩,(R Z1505 u32 32),Z2342,Z3382⟩,⟨Z911,(R Z1715 u2 2),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3653⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4016,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1120 7),(R u70 Z1949 70),Z2812⟩,⟨⟨Z562,Z4104,Z562,Z562⟩,Z1383,Z2158,(R u128 Z3200 128)⟩,⟨(R u71 Z726 71),Z1549,Z2368,Z3470⟩,⟨Z951,Z1784,(R Z2645 u123 123),Z3735⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4036,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1156 71),(R u71 Z1991 71),Z2840⟩,⟨⟨(R Z602 u5 5),Z4122,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1415,Z2269,(R u128 (R u96 Z3299 96) 128)⟩,⟨Z792,Z1575,Z2410,Z3546⟩,⟨Z989,Z1831,(R Z2699 u114 114),Z3784⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4054,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u121 (R u89 Z1251 89) 121),Z2028,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z642 6),Z4144,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u89 Z1459 89),(R (R Z2323 u105 105) u125 125),Z3328⟩,⟨(R u50 Z858 50),(R u1 Z1649 1),(R (R Z2461 u44 44) u64 64),Z3593⟩,⟨Z1037,Z1858,(R (R Z2751 u113 113) u125 125),Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3875,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1091 70),(R u6 Z1920 6),Z2783⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4079,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R Z1321 u122 122),Z2117,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u7 Z695 7),(R u96 Z1511 96),Z2348,Z3388⟩,⟨(R Z921 u3 3),Z1730,Z2594,Z3663⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4021,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1127 7),Z1958,Z2817⟩,⟨⟨Z567,Z4109,Z567,Z567⟩,Z1390,(R (R Z2166 u105 105) u122 122),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z732 71),(R Z1555 u32 32),Z2374,Z3491⟩,⟨Z965,(R (R Z1798 u67 67) u107 107),Z2680,Z3754⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z4040,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R (R Z1184 u8 8) u32 32),(R u71 Z1999 71),Z2846⟩,⟨⟨Z616,(R (R Z4127 u43 43) u107 107),Z616,Z616⟩,(R u96 Z1419 96),(R Z2274 u107 107),(R u128 (R u96 Z3305 96) 128)⟩,⟨(R u1 Z811 1),(R u128 (R u96 Z1620 96) 128),Z2424,Z3564⟩,⟨Z999,Z1839,(R Z2721 u61 61),Z3801⟩⟩,⟨⟨⟨Z453,Z4059,Z453,Z453⟩,(R u121 (R u89 Z1258 89) 121),Z2038,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z650 6),Z4154,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1468,(R (R Z2328 u105 105) u125 125),Z3337⟩,⟨Z872,(R u65 Z1673 65),Z2483,Z3610⟩,⟨(R Z1051 u69 69),Z1880,Z2755,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3880,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1099 70),(R u6 Z1925 6),(R Z2801 u114 114)⟩,⟨⟨Z538,Z4084,Z538,Z538⟩,(R (R Z1346 u25 25) u59 59),Z2135,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u7 Z703 7),(R u96 Z1519 96),Z2358,Z3417⟩,⟨Z928,(R (R Z1745 u66 66) u114 114),(R (R Z2619 u52 52) u59 59),Z3690⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4027,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1142 71),(R u7 Z1968 7),Z2824⟩,⟨⟨Z576,(R (R Z4113 u43 43) u107 107),Z576,Z576⟩,(R u96 Z1402 96),Z2260,(R u128 Z3245 128)⟩,⟨Z752,(R u96 Z1563 96),Z2381,Z3509⟩,⟨(R Z975 u52 52),(R (R Z1820 u44 44) u52 52),Z2690,Z3762⟩⟩,⟨⟨⟨Z425,Z4045,Z425,Z425⟩,(R u96 Z1191 96),(R u71 Z2004 71),Z2853⟩,⟨⟨(R Z627 u69 69),(R (R Z4131 u43 43) u107 107),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1430,(R Z2297 u61 61),(R u128 (R u96 Z3310 96) 128)⟩,⟨(R u65 Z830 65),(R u128 (R u96 Z1628 96) 128),(R Z2433 u107 107),Z3570⟩,⟨Z1003,Z1845,(R Z2726 u61 61),Z3810⟩⟩,⟨⟨⟨Z460,Z4063,Z460,Z460⟩,Z1269,Z2048,(R u128 Z2896 128)⟩,⟨⟨(R u70 Z664 70),Z4158,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1486,Z2332,Z3352⟩,⟨(R (R Z894 u66 66) u114 114),Z1694,(R u57 (R u50 Z2497 50) 57),Z3632⟩,⟨Z1057,Z1889,(R u50 Z2760 50),Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3861,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1071 6),(R Z1901 u69 69),(R u50 Z2766 50)⟩,⟨⟨Z477,Z4071,Z477,Z477⟩,(R (R Z1293 u25 25) u58 58),(R Z2062 u72 72),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z676 70),Z4163,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,Z2339,Z3376⟩,⟨Z902,(R u50 Z1705 50),(R u50 Z2548 50),Z3644⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3885,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1110,(R u70 Z1944 70),Z2807⟩,⟨⟨Z556,Z4089,Z556,Z556⟩,Z1377,(R (R Z2143 u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z720 71),Z1526,Z2363,Z3443⟩,⟨Z942,Z1773,(R (R Z2641 u113 113) u123 123),Z3713⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4032,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1152 71),(R u7 Z1977 7),Z2836⟩,⟨⟨Z590,Z4119,Z590,Z590⟩,(R u96 Z1412 96),Z2265,(R u128 (R u96 Z3294 96) 128)⟩,⟨(R u96 Z777 96),(R u96 Z1569 96),Z2396,Z3519⟩,⟨Z984,Z1828,(R Z2695 u114 114),Z3780⟩⟩,⟨⟨⟨Z434,Z4051,Z434,Z434⟩,(R u96 Z1207 96),Z2022,Z2858⟩,⟨⟨(R u6 Z635 6),Z4141,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1454 u25 25) u61 61),Z2306,Z3320⟩,⟨(R u50 Z849 50),Z1640,(R (R Z2458 u44 44) u64 64),Z3586⟩,⟨(R Z1027 u5 5),Z1850,(R (R Z2747 u113 113) u125 125),Z3818⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3868,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1077 6),(R u6 Z1912 6),(R u50 Z2771 50)⟩,⟨⟨Z501,Z4075,Z501,Z501⟩,(R u89 Z1301 89),(R u57 Z2074 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z686,Z4167,Z686,Z686⟩,(R u96 Z1508 96),Z2343,Z3384⟩,⟨Z913,Z1720,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3654⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4017,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1122 7),(R u70 Z1950 70),Z2813⟩,⟨⟨Z563,Z4105,Z563,Z563⟩,Z1384,Z2161,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z727 71),Z1550,Z2369,Z3472⟩,⟨Z952,(R (R Z1794 u67 67) u107 107),(R (R Z2646 u113 113) u123 123),Z3737⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4037,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1158,(R u71 Z1993 71),Z2843⟩,⟨⟨Z609,(R (R Z4123 u43 43) u107 107),Z609,Z609⟩,Z1416,(R Z2270 u107 107),(R u128 (R u96 Z3300 96) 128)⟩,⟨(R u1 Z795 1),Z1576,Z2411,Z3550⟩,⟨Z990,Z1833,Z2700,Z3786⟩⟩,⟨⟨⟨Z448,Z4055,Z448,Z448⟩,(R u121 (R u89 Z1252 89) 121),(R Z2033 u8 8),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4145,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u89 Z1460 89),(R (R Z2325 u105 105) u125 125),Z3331⟩,⟨(R u50 Z860 50),(R u1 Z1650 1),(R u128 Z2464 128),Z3596⟩,⟨Z1039,(R Z1874 u5 5),(R (R Z2752 u113 113) u125 125),Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3876,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1093 70),(R u6 Z1921 6),Z2787⟩,⟨⟨(R (R Z524 u67 67) u107 107),(R (R Z4080 u43 43) u107 107),(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1322,Z2122,(R u128 Z3095 128)⟩,⟨(R u7 Z697 7),Z1516,Z2351,Z3390⟩,⟨(R Z924 u3 3),(R (R Z1742 u66 66) u114 114),(R (R Z2615 u52 52) u59 59),Z3668⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4022 u43 43) u107 107),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1129 7),(R u7 Z1962 7),Z2820⟩,⟨⟨Z569,Z4110,Z569,Z569⟩,Z1391,(R (R Z2167 u105 105) u122 122),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z735,(R Z1558 u32 32),Z2376,Z3495⟩,⟨Z972,Z1799,Z2681,Z3756⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z4042,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R (R Z1187 u8 8) u32 32),(R u71 Z2000 71),Z2847⟩,⟨⟨Z619,(R (R Z4128 u43 43) u107 107),Z619,Z619⟩,(R u96 Z1420 96),Z2276,(R u128 (R u96 Z3306 96) 128)⟩,⟨(R u65 Z821 65),(R u128 (R u96 Z1622 96) 128),(R Z2429 u107 107),Z3566⟩,⟨Z1000,Z1840,(R Z2722 u61 61),Z3803⟩⟩,⟨⟨⟨Z454,Z4060,Z454,Z454⟩,(R u121 (R u89 Z1260 89) 121),Z2040,(R u128 Z2887 128)⟩,⟨⟨(R u6 Z651 6),Z4155,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u89 Z1471 89),Z2329,Z3339⟩,⟨Z873,(R u65 Z1679 65),(R u57 (R u50 Z2490 50) 57),Z3611⟩,⟨(R Z1053 u69 69),Z1883,Z2756,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3881,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1100 70),(R u70 Z1935 70),(R Z2802 u114 114)⟩,⟨⟨(R Z550 u44 44),Z4085,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u89 Z1359 89),(R (R Z2138 u44 44) u58 58),Z3158⟩,⟨(R u7 Z704 7),(R u96 Z1520 96),Z2359,Z3425⟩,⟨Z929,Z1746,Z2626,Z3696⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4028,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1144 71),(R u7 Z1971 7),Z2829⟩,⟨⟨Z577,Z4114,Z577,Z577⟩,(R u96 Z1406 96),Z2261,(R u128 Z3246 128)⟩,⟨(R (R Z760 u8 8) u32 32),(R u96 Z1564 96),Z2382,Z3510⟩,⟨(R Z977 u52 52),(R (R Z1823 u44 44) u52 52),Z2691,Z3763⟩⟩,⟨⟨⟨Z427,Z4046,Z427,Z427⟩,(R u96 Z1194 96),Z2005,Z2854⟩,⟨⟨(R Z628 u69 69),Z4132,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1431,(R Z2299 u61 61),(R u128 Z3311 128)⟩,⟨(R u89 (R u65 Z832 65) 89),(R u128 (R u96 Z1629 96) 128),Z2435,Z3572⟩,⟨Z1004,Z1846,Z2729,Z3811⟩⟩,⟨⟨⟨Z463,Z4065,Z463,Z463⟩,Z1280,Z2049,(R u128 Z2900 128)⟩,⟨⟨(R u70 Z667 70),Z4159,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1487,Z2333,Z3359⟩,⟨(R (R Z895 u66 66) u114 114),(R u50 Z1696 50),(R u57 Z2499 57),Z3633⟩,⟨(R u6 Z1063 6),Z1890,Z2761,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1073 6),(R Z1902 u69 69),Z2767⟩,⟨⟨Z480,Z4072,Z480,Z480⟩,(R (R Z1294 u25 25) u58 58),(R Z2063 u72 72),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z677 70),Z4164,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,Z2340,Z3378⟩,⟨Z905,(R u50 Z1707 50),(R u50 Z2551 50),Z3645⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3886,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1116 7),(R u70 Z1946 70),Z2808⟩,⟨⟨Z557,Z4102,Z557,Z557⟩,Z1378,Z2154,(R (R Z3183 u58 58) u61 61)⟩,⟨(R u71 Z721 71),Z1534,Z2365,Z3446⟩,⟨(R Z945 u67 67),Z1775,(R (R Z2642 u113 113) u123 123),Z3715⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4033,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1153 71),(R u7 Z1978 7),Z2838⟩,⟨⟨Z599,Z4120,Z599,Z599⟩,(R u96 Z1413 96),Z2266,(R u128 Z3296 128)⟩,⟨(R u96 Z784 96),(R u96 Z1570 96),Z2398,Z3524⟩,⟨Z986,Z1829,(R Z2696 u114 114),Z3782⟩⟩,⟨⟨⟨Z437,Z4052,Z437,Z437⟩,(R u121 (R u89 Z1246 89) 121),Z2023,Z2859⟩,⟨⟨(R u6 Z638 6),Z4142,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u89 Z1455 89),Z2311,Z3321⟩,⟨(R u50 Z854 50),(R u1 Z1644 1),(R Z2459 u64 64),Z3589⟩,⟨Z1032,Z1851,(R (R Z2748 u113 113) u125 125),Z3823⟩⟩⟩,⟨⟨⟨⟨Z141,Z3873,Z141,Z141⟩,(R u70 Z1086 70),(R u6 Z1915 6),Z2777⟩,⟨⟨Z503,Z4076,Z503,Z503⟩,(R u89 Z1303 89),(R u57 Z2081 57),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u7 Z688 7),(R u96 Z1509 96),Z2345,Z3385⟩,⟨Z916,Z1721,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3656⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4018,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1124 7),(R u70 Z1951 70),Z2814⟩,⟨⟨Z564,Z4107,Z564,Z564⟩,Z1385,(R (R Z2164 u105 105) u122 122),Z3211⟩,⟨(R u71 Z729 71),Z1552,Z2371,Z3488⟩,⟨Z962,(R (R Z1796 u67 67) u107 107),Z2678,Z3739⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),(R (R Z4038 u43 43) u107 107),(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,Z1163,(R u71 Z1994 71),Z2844⟩,⟨⟨Z610,(R (R Z4124 u43 43) u107 107),Z610,Z610⟩,Z1417,(R Z2271 u107 107),(R u128 Z3302 128)⟩,⟨(R u1 Z798 1),Z1586,Z2412,Z3551⟩,⟨Z993,Z1834,Z2707,Z3787⟩⟩,⟨⟨⟨Z450,Z4057,Z450,Z450⟩,(R u121 (R u89 Z1255 89) 121),(R Z2034 u8 8),(R Z2883 u64 64)⟩,⟨⟨(R u6 Z647 6),Z4146,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u89 Z1465 89),(R Z2326 u125 125),Z3333⟩,⟨(R u50 Z863 50),(R u1 Z1655 1),(R u128 Z2467 128),Z3598⟩,⟨Z1043,(R Z1875 u5 5),Z2753,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3877,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1095 70),(R u6 Z1923 6),Z2788⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4081,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R (R Z1344 u25 25) u59 59),Z2124,(R u128 Z3096 128)⟩,⟨(R u7 Z700 7),Z1517,Z2356,Z3413⟩,⟨Z925,(R (R Z1743 u66 66) u114 114),(R (R Z2616 u52 52) u59 59),Z3670⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4024,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1130 7),(R u7 Z1965 7),Z2821⟩,⟨⟨Z574,Z4111,Z574,Z574⟩,Z1395,(R (R Z2168 u105 105) u122 122),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z739,(R u96 Z1561 96),Z2378,Z3501⟩,⟨(R Z973 u52 52),Z1800,Z2682,Z3759⟩⟩,⟨⟨⟨Z421,Z4043,Z421,Z421⟩,(R (R Z1189 u8 8) u32 32),(R u71 Z2002 71),Z2849⟩,⟨⟨Z622,(R (R Z4129 u43 43) u107 107),Z622,Z622⟩,Z1421,Z2280,(R u128 (R u96 Z3308 96) 128)⟩,⟨(R u65 Z824 65),(R u128 (R u96 Z1626 96) 128),(R Z2430 u107 107),Z3568⟩,⟨Z1001,Z1841,(R Z2724 u61 61),Z3805⟩⟩,⟨⟨⟨Z457,Z4061,Z457,Z457⟩,(R u121 (R u89 Z1261 89) 121),Z2042,(R u128 Z2890 128)⟩,⟨⟨(R u6 Z653 6),Z4156,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1478 u125 125),Z2330,Z3341⟩,⟨Z876,(R (R Z1687 u105 105) u113 113),(R u57 (R u50 Z2493 50) 57),Z3613⟩,⟨(R Z1055 u69 69),Z1884,(R u50 Z2758 50),Z3835⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3882,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1102 70),(R u70 Z1938 70),(R Z2804 u114 114)⟩,⟨⟨(R Z552 u44 44),Z4086,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1365,(R (R Z2140 u44 44) u58 58),Z3178⟩,⟨(R u7 Z706 7),(R u96 Z1522 96),Z2360,Z3427⟩,⟨Z931,Z1749,Z2627,Z3707⟩⟩,⟨⟨⟨Z368,Z4029,Z368,Z368⟩,(R u71 Z1146 71),(R u7 Z1973 7),Z2832⟩,⟨⟨Z578,Z4115,Z578,Z578⟩,(R u96 Z1408 96),Z2262,(R u128 Z3247 128)⟩,⟨(R u96 Z768 96),(R u96 Z1565 96),Z2385,Z3512⟩,⟨Z978,(R (R Z1824 u44 44) u52 52),Z2692,Z3775⟩⟩,⟨⟨⟨Z428,Z4047,Z428,Z428⟩,(R u96 Z1200 96),Z2011,Z2855⟩,⟨⟨(R Z631 u69 69),Z4136,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1450 u25 25) u61 61),(R Z2300 u61 61),Z3317⟩,⟨(R u89 (R u65 Z835 65) 89),(R u128 (R u96 Z1632 96) 128),Z2437,Z3574⟩,⟨Z1009,Z1847,Z2730,Z3813⟩⟩,⟨⟨⟨Z466,Z4066,Z466,Z466⟩,Z1286,Z2051,(R u128 Z2902 128)⟩,⟨⟨(R u70 Z668 70),Z4160,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1488,Z2335,Z3372⟩,⟨(R (R Z896 u66 66) u114 114),Z1698,(R u57 Z2503 57),Z3635⟩,⟨(R u6 Z1065 6),Z1892,Z2762,Z3858⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
