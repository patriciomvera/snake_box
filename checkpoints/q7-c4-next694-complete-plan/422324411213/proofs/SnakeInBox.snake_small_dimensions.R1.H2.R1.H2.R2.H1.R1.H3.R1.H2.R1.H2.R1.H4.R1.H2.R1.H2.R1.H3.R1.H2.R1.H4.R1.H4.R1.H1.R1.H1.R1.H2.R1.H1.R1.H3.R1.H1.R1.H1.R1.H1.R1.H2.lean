import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 136351925076026) (lf 548883) (lf 548883)) (lf 35737416605737) (lf 120410416439491) (lf 140203773452463)) (node (lf 101715631349909) (lf 136902151184567) (lf 14765695172) (lf 1153061708313116862)) (node (lf 106113677893785) (lf 35738356211759) (lf 52232909938767) (lf 3522875)) (node (lf 128105521160329) (lf 1613893) (lf 130307900137643) (lf 3219847))) (node (node (node (lf 1679533) (lf 1638472) (lf 1679533) (lf 1679533)) (lf 1080961229026328744) (lf 15906480331) (lf 141303419347177)) (node (lf 102815008776339) (lf 34638710399027) (lf 5839167561) (lf 1157563659344281792)) (node (lf 1351717) (lf 106115691372703) (lf 1144036915261587614) (lf 3293515)) (node (lf 129205167022243) (lf 1630279) (lf 7584194637) (lf 100065759117336))) (node (node (node (lf 10537312403) (lf 1753174) (lf 10537312403) (lf 10537312403)) (lf 103366442385556) (lf 14027448523) (lf 140754200363192)) (node (lf 12684861595) (lf 855787295844155546) (lf 12765561280206010400794) (lf 3260685)) (node (lf 56628540203047) (lf 9371806279240076607646) (lf 15638257863) (lf 3514795)) (node (lf 15906218155) (lf 1035941177416278210) (lf 9298240007368015970476) (lf 105564391079976))) (node (node (node (lf 118208171548823) (lf 131956831289446) (lf 118208171548823) (lf 118208171548823)) (lf 35737953558569) (lf 132505178579145) (lf 140754468700348)) (node (lf 86441664369572614550798358) (lf 12685107373) (lf 68725718556749) (lf 3375401)) (node (lf 31338833174565) (lf 9445602264933595545776) (lf 132506789159081) (lf 3408241)) (node (lf 7449600047) (lf 1044949476249747652) (lf 69826438324303) (lf 117659958689846)))) (node (node (node (node (lf 1597603) (lf 116561118134336) (lf 1597603) (lf 1597603)) (lf 11216124826914795126824) (lf 1053955576194228418) (lf 9372026984762365821102)) (node (lf 828746454143238280) (lf 12953526441) (lf 120960574849172) (lf 141304359002305)) (node (lf 1335331) (lf 69823350956063) (lf 69825364451359) (lf 3375425)) (node (lf 8560118009301034107016) (lf 5167980613) (lf 1071986469458493610) (lf 3441021))) (node (node (node (lf 1695903) (lf 136352864600136) (lf 1695903) (lf 1695903)) (lf 3959873587) (lf 14832738501) (lf 141303419314385)) (node (lf 837756402579759250) (lf 94902964506261946789871642) (lf 5839069209) (lf 3219847)) (node (lf 95119098552483) (lf 105015911309487) (lf 1925315) (lf 3244369)) (node (lf 1417261) (lf 56630687948871) (lf 8389501005) (lf 116558433779736))) (node (node (node (lf 117108525703317) (lf 136353804124246) (lf 117108525703317) (lf 117108525703317)) (lf 11437233557518980268054) (lf 13893198023) (lf 2072701)) (node (lf 14832378013) (lf 35738222026797) (lf 121510733373595) (lf 3211535)) (node (lf 100617059377319) (lf 11806208975238779502624) (lf 16040911015) (lf 3457381)) (node (lf 12684992677) (lf 4899528773) (lf 62129856929895) (lf 119858042454056))) (node (node (node (lf 118209782210711) (lf 131957099724906) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136297) (lf 5839167571) (lf 69826438225983)) (node (lf 14966595743) (lf 139100906021021) (lf 139103053766869) (lf 3260715)) (node (lf 10920724719606218129416) (lf 9445602263833815416992) (lf 1080992019110232232) (lf 3359091)) (node (lf 16040468655) (lf 1044949476249747592) (lf 140203907735787) (lf 131953610063926)))) (node (node (node (node (lf 11275534473) (lf 128655746220096) (lf 11275534473) (lf 11275534473)) (lf 106114751783081) (lf 5436448837) (lf 1657386792662171696)) (node (lf 50031738724379) (lf 16711622825) (lf 52232641372183) (lf 141304224751857)) (node (lf 2886000675) (lf 69823216672815) (lf 140202699612375) (lf 3522881)) (node (lf 10994736874783114616866) (lf 112713432342723) (lf 62129722712141) (lf 3359103))) (node (node (node (lf 10134659219) (lf 119860995244116) (lf 10134659219) (lf 10134659219)) (lf 11289668611578869858322) (lf 5436465227) (lf 8892402629997261095088)) (node (lf 1286173) (lf 11584834533905444192282) (lf 8120868889) (lf 3416479)) (node (lf 94569275629730) (lf 140200551866527) (lf 23891640356) (lf 3359067)) (node (lf 4094042157) (lf 127007083520195) (lf 132507057873069) (lf 126454038577176))) (node (node (node (lf 1237015) (lf 139652607492186) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 16040714439) (lf 1711436585126035516)) (node (lf 8117414157133615939732) (lf 68723570860061) (lf 999920078253801626) (lf 3326223)) (node (lf 127005875298467) (lf 141300197744829) (lf 136905372803303) (lf 3457383)) (node (lf 3288719403) (lf 128106595147973) (lf 69826572574823) (lf 131952670539816))) (node (node (node (lf 963870386419851410) (lf 136355548954736) (lf 963870386419851410) (lf 963870386419851410)) (lf 66524816023577) (lf 6107619411) (lf 1720444884026638398)) (node (lf 12819095703) (lf 139101174472877) (lf 139103053717709) (lf 3195187)) (node (lf 101716705222823) (lf 5033746499) (lf 61030211084331) (lf 3252619)) (node (lf 12819226791) (lf 58829979639883) (lf 132507192058063) (lf 105565599039546)))) (node (node (node (node (lf 630829) (lf 139650862661696) (lf 630829) (lf 630829)) (lf 132503030833321) (lf 7315628109) (lf 132507192107241)) (node (lf 120407194837147) (lf 136902151184537) (lf 14899929238) (lf 1157564759124410608)) (node (lf 1351843) (lf 106115691405487) (lf 140202699579599) (lf 3211591)) (node (lf 102815948431523) (lf 112163609419970) (lf 7315742765) (lf 3473791))) (node (node (node (lf 1220629) (lf 131955623329876) (lf 1220629) (lf 1220629)) (lf 12617973924) (lf 5302214727) (lf 2039929)) (node (lf 6241394717) (lf 105015911211163) (lf 51133398278219) (lf 3383707)) (node (lf 30239724216359) (lf 9371810785588751548590) (lf 1892455) (lf 3277149)) (node (lf 90673421238059478307651620) (lf 118211393151171) (lf 139104396091565) (lf 138548666662936))) (node (node (node (lf 87421443301523) (lf 2031736) (lf 87421443301523) (lf 87421443301523)) (lf 101167352037526) (lf 62127843418185) (lf 141304224522429)) (node (lf 6375612447) (lf 12953559227) (lf 51133398294605) (lf 3178789)) (node (lf 1035927981128999074) (lf 141300197728441) (lf 136904835915945) (lf 3441003)) (node (lf 4228243499) (lf 128106595147913) (lf 69826572574767) (lf 102266795671606))) (node (node (node (lf 84122774184073) (lf 139654620758136) (lf 84122774184073) (lf 84122774184073)) (lf 12416639129) (lf 5704933445) (lf 140203773386943)) (node (lf 35736342749213) (lf 9298023808194401632412) (lf 1135028616763703452) (lf 3473719)) (node (lf 128104984289445) (lf 1614019) (lf 1630363545428901930) (lf 3449251)) (node (lf 1450033) (lf 120410416455883) (lf 140203773485287) (lf 1523770))))) (node (node (node (node (node (lf 141841429446674) (lf 138550948364346) (lf 141841429446674) (lf 141841429446674)) (lf 62126769446957) (lf 129207314800843) (lf 9372026984762366017742)) (node (lf 101715094446217) (lf 101717107875993) (lf 14765695124) (lf 140203706269886)) (node (lf 88521290514584) (lf 35738356211743) (lf 69825364451415) (lf 3277117)) (node (lf 6789194545579406164104) (lf 4899512387) (lf 16040943819) (lf 3375485))) (node (node (node (lf 13691617436) (lf 126457259802696) (lf 13691617436) (lf 13691617436)) (lf 1080969475564880044) (lf 14027432133) (lf 132507057856721)) (node (lf 120407194820755) (lf 34638710399019) (lf 8120885333) (lf 3162371)) (node (lf 2751766563) (lf 140200686117047) (lf 1925351) (lf 3342667)) (node (lf 837765199746654370) (lf 56629748359235) (lf 7584194605) (lf 102264782405656))) (node (node (node (lf 117108525670547) (lf 126458199326806) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 14027448519) (lf 17181909176)) (node (lf 14832345243) (lf 103366643761306) (lf 12765570287405265141786) (lf 3293453)) (node (lf 96218610196643) (lf 1581121) (lf 15638257831) (lf 3375461)) (node (lf 11879686309) (lf 1035945575865442498) (lf 1135037413930401964) (lf 109962437656616))) (node (node (node (lf 118209782161559) (lf 136354877866086) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558553) (lf 114912791199944) (lf 1153060608667254972)) (node (lf 10805829787) (lf 12685107357) (lf 68725718556701) (lf 3424553)) (node (lf 31339370061861) (lf 9445602264933595545760) (lf 136904835670185) (lf 3441009)) (node (lf 11879702699) (lf 936859236700815496) (lf 69826438324271) (lf 1490998)))) (node (node (node (node (lf 13020446866) (lf 117660629778496) (lf 13020446866) (lf 13020446866)) (lf 97318524526761) (lf 1679437) (lf 9372026984762097385646)) (node (lf 828750302635278472) (lf 12953526425) (lf 1761367) (lf 141304358969585)) (node (lf 2617548835) (lf 69823216705591) (lf 69825364418591) (lf 3408193)) (node (lf 1400875) (lf 5704851525) (lf 1941613) (lf 3473789))) (node (node (node (lf 1695919) (lf 138551887888456) (lf 1695919) (lf 1695919)) (lf 3691405347) (lf 15906480325) (lf 141303419314353)) (node (lf 981871590655615122) (lf 11584834534455804051498) (lf 8120885273) (lf 3227907)) (node (lf 11342749859) (lf 105015911309471) (lf 1925283) (lf 3342673)) (node (lf 3288703019) (lf 12027664488512367419458) (lf 8389500973) (lf 117657945423896))) (node (node (node (lf 14295441557) (lf 138552827412566) (lf 14295441557) (lf 14295441557)) (lf 11437260579666835849238) (lf 14966972619) (lf 208915598770268)) (node (lf 12684861589) (lf 35738222026781) (lf 122610245001371) (lf 3244303)) (node (lf 127005338443943) (lf 11806208975238511067168) (lf 15503777959) (lf 3359079)) (node (lf 15906218149) (lf 5436416071) (lf 69826572574827) (lf 1376296))) (node (node (node (lf 819742003801809042) (lf 136355146301546) (lf 819742003801809042) (lf 819742003801809042)) (lf 66524279136281) (lf 6107603027) (lf 210015244632158)) (node (lf 10671579287) (lf 12953559213) (lf 121510733455517) (lf 3457325)) (node (lf 97318121824421) (lf 1597507) (lf 1117020816129196200) (lf 3391859)) (node (lf 11745452199) (lf 1044949476249731208) (lf 132507192090831) (lf 136351656640566)))) (node (node (node (node (lf 13423018121) (lf 131954281152576) (lf 13423018121) (lf 13423018121)) (lf 132503030849705) (lf 6241787981) (lf 13577312605488510795824)) (node (lf 50031738707987) (lf 16711622809) (lf 12617996332616565440534) (lf 141304224751809)) (node (lf 3422904355) (lf 69823216672799) (lf 122610245099679) (lf 3547567)) (node (lf 96218878664867) (lf 117111478853827) (lf 62129722712109) (lf 3383707))) (node (node (node (lf 10403094675) (lf 1736788) (lf 10403094675) (lf 10403094675)) (lf 12685090965) (lf 5436465223) (lf 9445818464107209818288)) (node (lf 2214830107) (lf 105016045559979) (lf 8120770585) (lf 3449251)) (node (lf 1368103) (lf 140200551833775) (lf 23891312676) (lf 3391835)) (node (lf 7315267629) (lf 118211393167559) (lf 139104127639757) (lf 128653061865496))) (node (node (node (lf 30238650343447) (lf 1884262) (lf 30238650343447) (lf 30238650343447)) (lf 105015642742935) (lf 16040845519) (lf 1711436585126035516)) (node (lf 1302559) (lf 68723839311917) (lf 120960977551514) (lf 3227927)) (node (lf 127005875364007) (lf 106115691389105) (lf 132506789404873) (lf 3539303)) (node (lf 4228259887) (lf 110514274869385) (lf 62129856897103) (lf 136350717116456))) (node (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 6107586627) (lf 141304358887647)) (node (lf 14966579351) (lf 139101174472861) (lf 139103053717661) (lf 3359031)) (node (lf 101716168335497) (lf 5570617411) (lf 1630363545496281162) (lf 3375481)) (node (lf 16040452263) (lf 58829979607107) (lf 132507192058031) (lf 109963645616186)))) (node (node (node (node (lf 147339658756124) (lf 116561655005256) (lf 147339658756124) (lf 147339658756124)) (lf 132504104607917) (lf 14027432139) (lf 141303419363565)) (node (lf 102814874558611) (lf 136901614182553) (lf 14430027926) (lf 1157564759124410560)) (node (lf 11476983971) (lf 106115691405471) (lf 140202699579551) (lf 3227975)) (node (lf 129205167038635) (lf 116561655931074) (lf 68726792478797) (lf 3506559))) (node (node (node (lf 86321931657363) (lf 136353669906516) (lf 86321931657363) (lf 86321931657363)) (lf 12617973908) (lf 7449731147) (lf 25233924152)) (node (lf 6241624093) (lf 855787295844155546) (lf 12765570287955625001034) (lf 3178765)) (node (lf 56628003282983) (lf 9371810785588751548574) (lf 196819964190790) (lf 3277151)) (node (lf 11879686315) (lf 127008023044291) (lf 1135039063399416012) (lf 139648178307096))) (node (node (node (lf 100615582834835) (lf 2064508) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552431766) (lf 1513254010252525640) (lf 139104127525053)) (node (lf 6375596059) (lf 106115557187757) (lf 68725718605909) (lf 3195173)) (node (lf 1035927981531652258) (lf 141300197728417) (lf 128108608430249) (lf 3457387)) (node (lf 7449468971) (lf 128107132035269) (lf 69826438324327) (lf 105565330604086))) (node (node (node (lf 88520954929289) (lf 139654889193596) (lf 88520954929289) (lf 88520954929289)) (lf 16711622839) (lf 6241820741) (lf 140754603065566)) (node (lf 35736342749209) (lf 1564735) (lf 1135028616763637916) (lf 3522871)) (node (lf 128105521160357) (lf 13624729795) (lf 131407546245323) (lf 3473785)) (node (lf 35737416622121) (lf 129206509478091) (lf 140203773485263) (lf 126456320278586))))) (node (node (node (node (node (lf 1335443) (lf 139650460008506) (lf 1335443) (lf 1335443)) (lf 62126769446953) (lf 129207314768067) (lf 9372026984762366017710)) (node (lf 720660063086346376) (lf 136901614297257) (lf 14295793812) (lf 141304359002361)) (node (lf 105563922088092) (lf 69823350956087) (lf 52232909938719) (lf 3309887)) (node (lf 8560118005452542083208) (lf 5167947843) (lf 16040943787) (lf 3391869))) (node (node (node (lf 148439304618014) (lf 128656283091016) (lf 148439304618014) (lf 148439304618014)) (lf 1080969475564880040) (lf 14832771277) (lf 141303419347153)) (node (lf 120409073901723) (lf 33539064487979) (lf 5839167513) (lf 3187075)) (node (lf 3020234789) (lf 140200686117039) (lf 1892547) (lf 3178833)) (node (lf 1053937981860438178) (lf 56630687899719) (lf 68727060930637) (lf 105563317338136))) (node (node (node (lf 14295408787) (lf 128657222615126) (lf 14295408787) (lf 14295408787)) (lf 11437260579666835947558) (lf 14966989007) (lf 16712007864)) (node (lf 10805813397) (lf 104466155389082) (lf 122610379350219) (lf 3326221)) (node (lf 100616656707747) (lf 11806208975238779568176) (lf 131407277777095) (lf 3391845)) (node (lf 12685025453) (lf 1646665) (lf 1135039063399170220) (lf 116559507521576))) (node (node (node (lf 118208171532435) (lf 138553901154406) (lf 118208171532435) (lf 118208171532435)) (lf 66524816023607) (lf 131955422773452) (lf 139104060407996)) (node (lf 10805829783) (lf 16980091067) (lf 12839352759550854397980) (lf 3457321)) (node (lf 10920724719606218145828) (lf 9445602264933595480224) (lf 1117024664621465800) (lf 3457393)) (node (lf 11879702695) (lf 8560226109437932765320) (lf 69826438291535) (lf 126456051843126)))) (node (node (node (node (lf 40134926082057) (lf 1572928) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783085) (lf 5167996997) (lf 1974385)) (node (lf 828750302635262088) (lf 16711688377) (lf 6376054855) (lf 141304358969537)) (node (lf 2885984291) (lf 69823216705583) (lf 12913148743045081579550) (lf 3440961)) (node (lf 58827831861283) (lf 5704884293) (lf 7584194667) (lf 3506557))) (node (node (node (lf 13825851550) (lf 139651399532616) (lf 13825851550) (lf 13825851550)) (lf 3691405331) (lf 15906611405) (lf 9445818464107210014928)) (node (lf 981886983952629915) (lf 11584834534455804051482) (lf 8120868937) (lf 3293443)) (node (lf 11611185315) (lf 140200551866551) (lf 128658297077922) (lf 3424597)) (node (lf 7315234859) (lf 113812943986883) (lf 139104396091627) (lf 119856968712216))) (node (node (node (lf 14295474325) (lf 139652339056726) (lf 14295474325) (lf 14295474325)) (lf 105015777091751) (lf 16040714443) (lf 208915598770236)) (node (lf 14832345237) (lf 68723839311931) (lf 122060556427466) (lf 3260687)) (node (lf 127005875314855) (lf 11806208974138999439392) (lf 131407143297191) (lf 3408231)) (node (lf 15906349229) (lf 5436416069) (lf 62129856929871) (lf 126455112319016))) (node (node (node (lf 963857191877664914) (lf 138554169589866) (lf 963857191877664914) (lf 963857191877664914)) (lf 35737953443865) (lf 5704933443) (lf 210015244632126)) (node (lf 12819095707) (lf 12953559197) (lf 139103053766861) (lf 3211569)) (node (lf 92919941079177) (lf 4765294659) (lf 1117024664621220008) (lf 3424627)) (node (lf 12819226795) (lf 1663051) (lf 132507192090799) (lf 138550679928886)))) (node (node (node (node (lf 13423149193) (lf 136352327729216) (lf 13423149193) (lf 13423149193)) (lf 132504104607919) (lf 7315529805) (lf 1657386792661942320)) (node (lf 10404224882845128286226) (lf 106115288604825) (lf 122609976533143) (lf 141304224686273)) (node (lf 11208532131) (lf 96111964126363120197550110) (lf 140202699612367) (lf 3195205)) (node (lf 102816082665643) (lf 117111747289283) (lf 8389501035) (lf 3408255))) (node (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (lf 12416491669) (lf 6376005711) (lf 9445818464106941382832)) (node (lf 6241361947) (lf 105016045559963) (lf 1794139) (lf 3482023)) (node (lf 30239321546787) (lf 140200551833759) (lf 195720318058532) (lf 3440987)) (node (lf 4094009381) (lf 127007486189767) (lf 139104127639725) (lf 131951596797976))) (node (node (node (lf 47832447000599) (lf 1917034) (lf 47832447000599) (lf 47832447000599)) (lf 104465954168998) (lf 8781650092566125297862) (lf 141304224653533)) (node (lf 2214846491) (lf 68723839311901) (lf 122060489179290) (lf 3277083)) (node (lf 819750800968704162) (lf 141300197744825) (lf 132506789404841) (lf 3359083)) (node (lf 7449485359) (lf 128107132035271) (lf 62129856897071) (lf 138549740404776))) (node (node (node (lf 2214797321) (lf 139654083887216) (lf 2214797321) (lf 2214797321)) (lf 12953526455) (lf 6107586579) (lf 141304358887615)) (node (lf 14966841503) (lf 16980091053) (lf 1135028616763703500) (lf 3408183)) (node (lf 128104447402121) (lf 13356277955) (lf 1630363545496281130) (lf 3408249)) (node (lf 16040583343) (lf 12175256455500821782594) (lf 140203907735759) (lf 116560715481146)))) (node (node (node (node (lf 1417373) (lf 117661166649416) (lf 1417373) (lf 1417373)) (lf 132504104607913) (lf 13758980293) (lf 141303419363561)) (node (lf 120407060603027) (lf 9150449853405433495704) (lf 122060220711062) (lf 1157564759124345024)) (node (lf 1368227) (lf 140200686117051) (lf 1004422578034032798) (lf 3162443)) (node (lf 102816082649251) (lf 116561924366530) (lf 68726792478765) (lf 3539327))) (node (node (node (lf 10268876947) (lf 138552693194836) (lf 10268876947) (lf 10268876947)) (lf 12349374612) (lf 6375989319) (lf 141303956185273)) (node (lf 10805813403) (lf 104466222637226) (lf 12765570287955625000986) (lf 3195149)) (node (lf 56628540153895) (lf 9371810785588751483038) (lf 196819964190758) (lf 3318163)) (node (lf 11611234469) (lf 127008023109831) (lf 1135039063399415980) (lf 100066832859176))) (node (node (node (lf 118207768879251) (lf 2080894) (lf 118207768879251) (lf 118207768879251)) (lf 104465886920854) (lf 114912858317001) (lf 140754468831452)) (node (lf 6375596055) (lf 106115557187741) (lf 68725718605901) (lf 3227941)) (node (lf 1384489) (lf 141300197630113) (lf 136905372803273) (lf 3285391)) (node (lf 4228243495) (lf 114912455598217) (lf 61030076833871) (lf 109963377180726))) (node (node (lf 101715094462601) (lf 106115288719529) (lf 12544200348022960848916) (lf 140754603065534)) (node (lf 35736342732825) (lf 35738356244535) (lf 1135028616360984732) (lf 3359035)) (node (lf 128104447385737) (lf 1630403) (lf 15906726091) (lf 3539321)) (node (lf 62125695688745) (lf 120410282221763) (lf 140203773485231) (lf 128655343566906))))) (node (node (node (node (node (lf 1597587) (lf 109964048269376) (lf 1597587) (lf 1597587)) (lf 11215908654132681343016) (lf 981897982156300482) (lf 8855513644349823500462)) (node (lf 828750302635278484) (lf 136901614297241) (lf 120960574849172) (lf 141304359002353)) (node (lf 105563922088088) (lf 69823350956079) (lf 69825364451407) (lf 3350935)) (node (lf 8560118009301034123400) (lf 5704818755) (lf 15772246187) (lf 3416479))) (node (node (node (lf 1433759) (lf 131954818023496) (lf 1433759) (lf 1433759)) (lf 1080969475564863656) (lf 15906513101) (lf 141303419347121)) (node (lf 120409073868947) (lf 34638576115755) (lf 8120885321) (lf 3195139)) (node (lf 1315075283132653602) (lf 140200686117023) (lf 1892515) (lf 3211601)) (node (lf 1053944578930204834) (lf 56630687883331) (lf 68727060930605) (lf 109961363914776))) (node (node (node (lf 10537345173) (lf 131955757547606) (lf 10537345173) (lf 10537345173)) (lf 11437260579666835947542) (lf 16040730831) (lf 140754200363192)) (node (lf 12684894365) (lf 1548349) (lf 122610379350171) (lf 3162383)) (node (lf 127004935774371) (lf 11806208975238779568160) (lf 16040911047) (lf 3424613)) (node (lf 15906250925) (lf 44535120453701) (lf 1957999) (lf 117659019165736))) (node (node (node (lf 118209782145171) (lf 139653412798566) (lf 118209782145171) (lf 118209782145171)) (lf 31339772715033) (lf 131955422773448) (lf 2089087)) (node (lf 12819112095) (lf 139100906021037) (lf 121510733455565) (lf 3195179)) (node (lf 10920724719606218145800) (lf 9445602264933327044768) (lf 1117024664621465768) (lf 3482023)) (node (lf 12819243183) (lf 1044945627757707400) (lf 69826438291503) (lf 128655075131446)))) (node (node (node (node (lf 110512261243017) (lf 126456722931776) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849709) (lf 6241755211) (lf 1657386792662171728)) (node (lf 1269787) (lf 12416524441) (lf 52232641470535) (lf 141304358904001)) (node (lf 3422855203) (lf 69823216705567) (lf 122610245099727) (lf 3473729)) (node (lf 10994520702001000833058) (lf 11953868503918762827842) (lf 68727060930667) (lf 3539325))) (node (node (node (lf 5570224147) (lf 117661971955796) (lf 5570224147) (lf 5570224147)) (lf 3959840787) (lf 8707854109071898132676) (lf 9445818464107210014896)) (node (lf 981886983818403986) (lf 11584834534455803985946) (lf 5704851481) (lf 3350935)) (node (lf 11611218085) (lf 140200551866543) (lf 23891640388) (lf 3424599)) (node (lf 3288703013) (lf 118210990497987) (lf 132507057873101) (lf 1245208))) (node (node (node (lf 954848893111279762) (lf 1785946) (lf 954848893111279762) (lf 954848893111279762)) (lf 105015777091735) (lf 14966972615) (lf 208915598639164)) (node (lf 14832607389) (lf 68723570860077) (lf 122060556427418) (lf 3293455)) (node (lf 100617059360931) (lf 106115691421881) (lf 1071984270166769830) (lf 3424615)) (node (lf 8707709976289488486564) (lf 114912455614661) (lf 62129856929839) (lf 128654135607336))) (node (node (node (lf 963870386419859607) (lf 139653681234026) (lf 963870386419859607) (lf 963870386419859607)) (lf 66524816023593) (lf 5704933395) (lf 210015244501054)) (node (lf 14966579355) (lf 16980123837) (lf 139103053766813) (lf 3309873)) (node (lf 128104447402149) (lf 5033730115) (lf 1925227) (lf 3473779)) (node (lf 16040452267) (lf 58829979623499) (lf 140203907735783) (lf 139650191573046)))) (node (node (node (node (lf 368669) (lf 138551351017536) (lf 368669) (lf 368669)) (lf 106114751766697) (lf 6241755205) (lf 1657386792527724592)) (node (lf 10404368998033204142098) (lf 136902151184553) (lf 14899929286) (lf 141303956250817)) (node (lf 11476967587) (lf 106115691405495) (lf 140202699612319) (lf 3293509)) (node (lf 129204361732267) (lf 117111747322053) (lf 7315742797) (lf 3441023))) (node (node (node (lf 84672462880915) (lf 128657088397396) (lf 84672462880915) (lf 84672462880915)) (lf 12684927125) (lf 7449747535) (lf 24830951474)) (node (lf 4093911069) (lf 103916399583387) (lf 52233044189259) (lf 3547567)) (node (lf 56627600613411) (lf 7084410014100092207262) (lf 195720318058532) (lf 3490139)) (node (lf 7315365933) (lf 127008023060679) (lf 139104396091597) (lf 136349643374616))) (node (node (node (lf 10256777031044749778962) (lf 1966192) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 104465954168982) (lf 1712209) (lf 141304224653501)) (node (lf 4228128799) (lf 11658630518499585654812) (lf 1810525) (lf 3490079)) (node (lf 1035923583082487970) (lf 141300197744801) (lf 136904835915977) (lf 3391851)) (node (lf 3154468903) (lf 114912455614601) (lf 69826572574799) (lf 139649252048936))) (node (node (node (lf 88520954929301) (lf 138555109113976) (lf 88520954929301) (lf 88520954929301)) (lf 12416639145) (lf 1744981) (lf 141304358756543)) (node (lf 1318945) (lf 16980091037) (lf 995415378645057692) (lf 3424567)) (node (lf 101716705222821) (lf 13624713411) (lf 1630362445917274154) (lf 3424633)) (node (lf 8781505959783715651750) (lf 12175328513094859710530) (lf 140203907735727) (lf 117660227125306)))) (node (node (node (node (lf 1679517) (lf 119860189937736) (lf 1679517) (lf 1679517)) (lf 864788446912544936) (lf 14832738507) (lf 141303419363537)) (node (lf 120409073885339) (lf 1531963) (lf 122060220711062) (lf 1157564758855909568)) (node (lf 1400995) (lf 106115691372719) (lf 1144036915530023070) (lf 3195211)) (node (lf 129205167055019) (lf 116561924391109) (lf 8389533805) (lf 92369177608216))) (node (node (node (lf 117108257235091) (lf 139652204838996) (lf 117108257235091) (lf 117108257235091)) (lf 12617810068) (lf 7449862223) (lf 17181909224)) (node (lf 10537361557) (lf 104466222637210) (lf 12765570287955624935450) (lf 3244301)) (node (lf 56628540137507) (lf 9371810785588483047582) (lf 196819494158374) (lf 3342687)) (node (lf 12684992683) (lf 963883583378350274) (lf 1080994218401956012) (lf 102265856147496))) (node (node (node (lf 100615985504407) (lf 128658296356966) (lf 100615985504407) (lf 100615985504407)) (lf 1515577) (lf 132505178595529) (lf 140754468831420)) (node (lf 6375858207) (lf 139101174472891) (lf 68725718605853) (lf 3309861)) (node (lf 26940786663461) (lf 7121298999747529801888) (lf 136905372803241) (lf 3375473)) (node (lf 7449468967) (lf 128106595131529) (lf 61030076833839) (lf 116560447045686))) (node (node (lf 88520954912905) (lf 106115288719513) (lf 121510330671253) (lf 140754602934462)) (node (lf 106113677910169) (lf 69823350956091) (lf 1826911) (lf 3391803)) (node (lf 128105521225897) (lf 1663171) (lf 15906726059) (lf 3187075)) (node (lf 62126769446959) (lf 129207314784459) (lf 140203773452495) (lf 131953878499386))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20cc43ec4a31081 0x2082440c85910ff 0x1ef2441c841094e 0x221e3ed888584de) (w 0x1212444c04b0909 0x18c24d488b808a 0x1da43c98772911b 0x1e22447c6370c76)) (q (w 0x224e32588918d66 0x1b2244ac6c90049 0xc01286a70f02 0x22661c58820912f) (w 0x19b244dc3b7092d 0xb6415f489d8616 0x228628a84cc913f 0x16cc01148a38806))) (q (q (w 0x48429848a58b6a 0x22a63c986f2914f 0x1dfc35d48ab8ee6 0x22b6001801b0d46) (w 0x14a4457c52b0015 0x1a8e35180029163 0x1af2459c5c90a79 0x1af600d86a98d52)) (q (w 0xba445246c98d92 0x22de2768022916b 0x20ca45cc4971101 0x15412348999132) (w 0x1d2635a87489177 0x22fe3bd88bd8a5e 0x133a460c31b057d 0x3d426748c3814e)))) (q (q (q (w 0x146c34148c5857e 0x1d9c3a848c78662 0x1dd2465c6f91193 0x19ea466c7450f0e) (w 0xb2467c5f50d0e 0x1972468c331065e 0x172442948d38842 0x235e345867a91ab)) (q (w 0x1d5246cc1f50059 0x236e3c187558f26 0xb246ec5950ae5 0x16342ba48df8be2) (w 0x238e22888d891c3 0x18da469c41f11a5 0xbac01148e588d6 0x239e1c5853285d7))) (q (q (w 0x1ba2474c7930e95 0x126a374c6d50eba 0xbbc32f48eb876e 0x962477c68911db) (w 0x1dc438d48f184f6 0xa3434b86408e37 0x23d63bc879691e7 0x1bf247bc2810c85)) (q (w 0xa0432046fd8d72 0x1ac43a2853291f3 0x144424f48fb8eea 0x23fe3c9879091fb) (w 0xa4432249018ee6 0x241634986429207 0xb2483c2f10045 0x242e28d89098bee))))) (q (q (q (q (w 0x95a486c513093d 0x1ac43a6490f84ea 0x244e18e889e9223 0x197248ac7870f09) (w 0xeec24f491789e2 0x246e2f7867c9233 0x135248ec3950901 0x1b9248fc50f0806)) (q (w 0xb3432746b58d6a 0x248613d82568dcb 0x248e3bd88c90a79 0x1e4435c875f0c21) (w 0x249e17282be924b 0x24a635c87910cdd 0x14c2480c9010cdd 0x10fc336492b8b3e))) (q (q (w 0x158c481492d8cde 0x1acc3bb863a925f 0x24ce3b9863a9263 0x19b449ac7910d72) (w 0x24e649a866e926f 0x1c2249dc6b30eed 0x120249ec6f30f26 0x157431f493f872e)) (q (w 0x23d647a866c9283 0x8a370c8a90dc1 0x1e1c3a249438b72 0x251e49a866a928b) (w 0x19aa4a4c28d0c85 0x9ec3214437886e 0x25362a8863e9297 0x19fa4a7c1f10059)))) (q (q (q (w 0x19ea485c67d1216 0x254e28c89518bfe 0x95a4aac32d057d 0x174429e4957862e) (w 0x256e2e8853a92b3 0x250a487c323121d 0x7c419e49438b6e 0x1d0a4afc0f512bb)) (q (w 0x1de4371496191fe 0x258e2f2866a8dc7 0x14fa4b2c2ef0cc1 0x24ce49986b90e96) (w 0x192a4b3c0a70589 0xdd41e049698b3e 0x9435786d092d7 0x8e2368c73f0d5f))) (q (q (w 0x16dc011473f85b2 0x25be23f823e92db 0x193221bc435086d 0x14ea4b8c2cd0b3e) (w 0xbd44b64973874a 0x157c34e496d85ee 0x25de474874292eb 0x190a4bcc2930c89)) (q (w 0x1de4397497b8526 0x25f6182866e8e5f 0x1e0a4bfc5e911ad 0x260e325898191fe) (w 0x18ea4c2c25f0c85 0xc1433649878eea 0x262e1d9849c9313 0x21a4c6c1430309)))))) (q (q (q (q (q (w 0x17cc46f498f8096 0x2646177823a91bf 0x18d24c9c3230cfd 0x22da4cac5f508be) (w 0x197c17888b789de 0xbcc33042f18cba 0x16e42db88b70046 0x10a41ce499785e2)) (q (w 0x266e034802c9333 0x241a4cec27d04a9 0x1e4444e490785e6 0x267e32787830d72) (w 0x198432f84f31285 0x241c2db89169343 0x8f248bc6951342 0xe724d1c11504a2))) (q (q (w 0x1c724d2c377083a 0xfbc456471d8efe 0x224c3a343f387e6 0x192a4d4c52f134f) (w 0x1a9435149ab8b2a 0x1a9644987768d47 0x262235dc6bb0035 0x1b2401247778bb6)) (q (w 0x1a9e3c086a68d93 0x1bda449c58d0a5d 0xc144c4c24511ea 0x26be2ca864c935b) (w 0x91a4d8c13d0a7d 0x14ba4d9c05505fa 0x176c29e49b58712 0x26e613d8238936f)))) (q (q (q (w 0x1842448c8910e8d 0x8a412349bb82be 0x26fe44889ae937b 0x270635987470a61) (w 0x176c29d49c38f12 0x1ade35b8710938b 0x197a388c6870cb9 0x102426a49c78d0e)) (q (w 0x1ac43a285309393 0x272e14886408e8b 0x19ea4e6c28504b1 0x172c33549cf8b8e) (w 0x274e102861093a3 0x59a4eac3a107c5 0xb1c32749d7840a 0xdf41bc83e493b3))) (q (q (w 0x14003852c87cb 0x1ae43b4863693b7 0x277609f853c8ed3 0x22a4efc0630115) (w 0x1d3a4f0c06304fe 0x27963cb89e38ef2 0x1e5c37bc7790ded 0xc144be824513cf)) (q (w 0x2446488876a93d3 0x27ae09e86370a7a 0x14ba4f6c13d0a79 0x1e5c33549ef8b16) (w 0xb12359c74f0d66 0x12c14e45858b0a 0x27ce022823e93e3 0x14f417d85c70cf9))))) (q (q (q (q (w 0x1bce379874b048a 0x159a4fac5c90a75 0xa1c04549f7876e 0x24c43c449f980c6) (w 0x18ea4fdc64f1263 0x260433549fd8d4a 0x2806025808c93ff 0x1e44501c7930ebd)) (q (w 0x281647487828f23 0x1a9631d859f0d49 0x1ac635887850c95 0x1d2c35c87830c95) (w 0x281e2af863e8d73 0x91a504c59f0a5d 0x13a44404a0b80a2 0x1c05389c8941b))) (q (q (w 0x28462c7864a941f 0x91a509c1210a65 0xc2c114866f13ce 0x1b2e365802493cf) (w 0x1d9250ac2ff0cd9 0xbec12a47658ece 0x256c4f2866e942f 0x282e50584989433)) (q (w 0x19ea50dc2e5066d 0x125a50ec6870bde 0xbec3364a1f8742 0x288e2c382c49443) (w 0x8ea37dc7130df5 0x1bdc1234a25808a 0x1ae44ad4a278f12 0x161c26a46b98b3e)))) (q (q (q (w 0x28ae34b89489453 0x1d1a516c68d0c85 0x270c32547478ef2 0x183c35887609387) (w 0x1cb63bc872c8d63 0x19ea517c2050c2d 0x122c4404a318d0a 0x28d618e86a09467)) (q (w 0x120a51bc6830cf6 0x25b43304a398196 0x32c4a147118e22 0x14ec4bb852e9477) (w 0x28f61bb840892ef 0x1b1a45ec8bd0edd 0x244429d46c78efe 0x19fa3bfc3a50c6e))) (q (q (w 0xb419a89118a36 0xb44688910947f 0x118c212865c9483 0x22f447246238c46) (w 0x1f0c3e487c50716 0x22f6199802c8f93 0x18bc31a85b708c5 0x29163458a069487)) (q (w 0x1262523c51b0059 0xdec2044a4981e2 0x293628c88ce9497 0x293e2fb832f0cf9) (w 0x1a2c4a64a519482 0x127c2768a4a94a7 0x3b407884cf09aa 0x19ec4bf85f7005a))))))) (q (q (q (q (q (q (w 0x293434585110cfe 0xb428d8a489497 0xe2c40f4a55949a 0x8fa472c8e50a5e) (w 0x206c1e485370242 0x250433089a1019a 0x1c442c58943019e 0x1dac3a8853f11ca)) (q (w 0x1e4c3c387670e86 0x91437986f50df2 0x18cc2c582fb1496 0x29344a08a430c46) (w 0x29540f385f70d16 0x1bce3458985027a 0x250c4d080cf1471 0x18da388c58b0f92))) (q (q (w 0x1bcc38847518ed6 0x290c31186330452 0x292c52a85f703ce 0x1fe43458941149a) (w 0xccc3f18a4d11a2 0x157c529885314aa 0x29542fb81e71486 0x242c526868b1282)) (q (w 0x18fa311ca4d0d16 0xbf412246f38d16 0x1dae13087118452 0x118a3e4c2ef1435) (w 0xb3440848e5884e 0x32c027490b8ffa 0x286e11e8239130b 0x8a51cc0f50679)))) (q (q (q (w 0x692521c4f309e2 0x23d43a74a4b83de 0xcec01383388e9f 0x3c407a84988673) (w 0x30446980228677 0x23d626784cd039a 0x16fa526c4e90cc2 0x97252ac01f003a)) (q (w 0xbfc3ed4a5782a2 0x296e44e866d14b3 0x2976114830b0559 0x16f252fc14d04a9) (w 0x1d822ddc5bb0042 0x16f6308864d122a 0x2c28c83b9092d 0x29860348067005a))) (q (q (w 0x1d2a531c5630c8d 0x167c2de474b9406 0x38c05e81029407 0x299e2b1864494cb) (w 0x125a534c5110d05 0x13fc24b4a6b875e 0x29be0d082bc94db 0xaf2538c5db0cd5)) (q (w 0x1e143264a73837a 0x3c1f547858f0e 0x29de007808a94eb 0x220253cc11b0579) (w 0xb7c32f4a7b8ac6 0x1c563c0871494fb 0x1bb253fc19f0579 0x1c5a354c01b0d52))))) (q (q (q (q (w 0x1a9c00146ed8e7a 0x18bc21386348d4f 0x2a062c7864c8e2f 0x1b0e00d873d0d85) (w 0x7860f081df0489 0x92541c1c10349 0x66c15e46c78d8e 0x16bc2d88022950b)) (q (w 0x2a2607782be950f 0x134a3abc7870ead 0x3c0464a8b8b02 0x1d6e3b3875a951b) (w 0x1912547c40308a9 0xf1c3074a918ab2 0x2a563c8866c9527 0x14c254bc4030999))) (q (q (w 0x28f254cc22b024e 0xa3439f4a3d883a 0x29f63498a7c9537 0x298a54ec29b14ed) (w 0x17244b94a9f8536 0x265e34a89969543 0xa4e1c59f1385 0x1ab400146ab8d56)) (q (w 0x1ab6360801a8007 0x6a35fc6bf0035 0x1b34012401b8d8a 0x9636780248d83) (w 0x6e2070c6d701c1 0x1bc411841b98dd6 0x1b163b786368463 0x6e231bc76d0c6d)))) (q (q (q (w 0x1d0439b41b98ece 0x3863a080e08d9b 0x1cc2367c7130e01 0x1e1c37f46d78f26) (w 0x1bc63c387328dd7 0x18da37fc7870ea1 0x1e0436d46378ef2 0x1b9e3c086e68db7)) (q (w 0x8c2380c7810e3d 0x1dc436942318f02 0x1b763b886dc8da7 0x1ab2355c7710d55) (w 0x1d7436046ad8eba 0x1c4e39e87208d83 0x92001c73d0005 0x1c1c00d40258e7a))) (q (q (w 0x1c1e09285308037 0x4f4122893d0689 0x1c7e11482fd04c2 0x1c8617e82610689) (w 0x4c2398c5570c89 0x1cce11e823b0392 0x7c0544737808a 0x1cde00287368e7b)) (q (w 0x12023a0c06704ad 0x12023a8c485019a 0x1eba3aec75109f6 0x1e823b3c8410956) (w 0x1e7a3b6c26d04c2 0x1db63b687bd04c6 0x21523b7c1190471 0x3cc038477191aa)))))) (q (q (q (q (q (w 0x1e063b388588ef3 0x1eba3c3c39307c5 0x1e4e42c88210966 0x148246ac0f300d9) (w 0x114c305893d804e 0x219c4d887ee9547 0xc2c3374aa58fae 0x167c2ca8868954f)) (q (w 0x1fc44be87d89553 0x2ab62ca852e9557 0x1f9a557c0ef0151 0x2ac655387e913a2) (w 0x2ace297859510dd 0x29663378aa714b1 0x2ad617f830b0fb5 0x1ba555ca591555))) (q (q (w 0x3a40814ab781e6 0x2aee2ca87e69573 0x1e7a55ec37709a5 0x1e8255fc26b04d2) (w 0x2afe55f87bd04e6 0x2b0602682ed0475 0x2b0e17e82cd0689 0x2b16005837d0935)) (q (w 0x2b1e222844f07d1 0x126a564c519148d 0x1622565c48506ea 0x8a41224197832e) (w 0x213c2818840959b 0x1bfc3ca4acf90ba 0xa643214ad1954e 0x2b5636986ca95a7)))) (q (q (q (w 0x197433082f31149 0x2b5e102871e85e7 0x2b6645289070cbd 0x2b6e17984f309e2) (w 0x18fa56ec55110a5 0x24c4564adf8aae 0x2b8e143864295c3 0x1b22572c5510c81)) (q (w 0x91a573c30f061a 0x12844104ae98616 0x1c7435d4aeb9066 0x2bbe09e89b695db) (w 0x9fc578c06304ad 0x4ec09b889695e7 0x2bde23986fe95eb 0x24e257cc0630931))) (q (q (w 0x1aaa49cc2ff04de 0x14424c4afb88ea 0x11bc3514afd89fe 0x174444e446d88da) (w 0x214c2e8885695ff 0x2c0e27484829603 0x234c2698033155d 0x293458180cb0046)) (q (w 0x13a4330865d039a 0x2c162258a3c949b 0x2b62583c8a50cbd 0x2b6617984ed09de) (w 0x23d633088f50cb9 0x59a2cbc5970ae9 0x1ba40c84167801a 0x2b5402b4097812e))))) (q (q (q (q (w 0x133a374c24703c2 0xef40164ad5811e 0x2c2e287802c9613 0x1fba586c06311d5) (w 0x19ba587c81905fa 0x1bd43ca824715fa 0x2c4e08d81a29623 0x2c5642b85cb10a9)) (q (w 0x215a58bc5db10a9 0x23243624b198ee2 0x14c4448864c9637 0x1ab439c4b1d8b3e) (w 0x2bb41fb44e589ca 0x1ce64c0866e87ef 0x2c4258fc0c90119 0x106c2314b218452))) (q (q (w 0xb3c2d5864c9647 0x2ba61148ae8964b 0x2252593c5ab0e0d 0xaaa187c30f061a) (w 0x6b6167864d035a 0x2b32594c8a50cc9 0x2cae09e863b1156 0x134a596c14f04a9)) (q (w 0x10140054b2f81de 0x2cce29188529663 0xebc59ac067115d 0x183a59bc4970932) (w 0x215a2c8c4590b22 0x2cbc2664b398b96 0xdd41e88398965f 0x2cf622184649677)))) (q (q (q (w 0x1cc259fc2ff0cdd 0x3140824b418532 0x19125a1c0890116 0x245437a4b458aba) (w 0x2d2638386bc968f 0x2d2e1bb841d0731 0x4dc29e4b4d8902 0x2d4609e8acc969f)) (q (w 0x25642cf89bb0a61 0x2d4e168864e9377 0x20225aac5510c89 0x13644564b57895a) (w 0x130c25d80930122 0x116c00d872a8127 0x13662e5866c8987 0x19b25acc38b1125))) (q (q (w 0x183a186c30d0bb2 0x25844e84b5b8eca 0x174442f4b5d9126 0x14325afc66b13a2) (w 0x1b3c3c746d18da2 0x2d6e5ad878a8d9f 0x12f25b0c21b0c65 0x141c33544bd88d6)) (q (w 0x2d961c0848096c7 0x12ce25984a91091 0x2d9e24d844f12d5 0xbaa5b4c50712c5) (w 0x37c44a4b6b9582 0x149c0054b6d887a 0x1aa5b8c52516df 0x17fc3414b7381d6)))))))) (q (q (q (q (q (q (q (w 0x1d2c3084b758a32 0x7740e9895916ef 0x12025bcc5d10b3e 0x1af45b64b7b89ae) (w 0x6d41c480bb16f2 0x14bc325864d0cda 0x1d1c48a88ff0a62 0x167c3b187610ebe)) (q (w 0xf2c30743898ba2 0xe262e8859f0712 0x1d1c3b28a930a5d 0xe2433587970f32) (w 0x49a1c4c5d10b3e 0x2ec1e5c6c30dbe 0x19340da810b082e 0x14bc4ac89bb0c96))) (q (q (w 0x278c48a87650a62 0x1e5c3ca87990e8e 0x116a3afc5d10b3e 0x116a4ddc43d0822) (w 0x1d243c5864b0826 0x1b1c39289bb0a5e 0x2de406f859f0c1e 0x19ac21e83890cda)) (q (w 0x9524ddc5d10ebe 0x11ec1c74a9384f6 0xeaa38ac4170e2a 0xdb438a8719091a) (w 0x1d1c48a852f0c96 0x10f44dd87630ec2 0x1d7c335859f0712 0xf3422d436d8ba2)))) (q (q (q (w 0x6d400d84370e56 0x14c4326860f0176 0x105c4a289150ec6 0x25dc35c874d13c6) (w 0x17443af836d0a76 0x4cc50b401b8b3e 0xe2619a806c86db 0xaf21c7c40d071d)) (q (w 0x9e43c04437865a 0x104c26146b984f6 0x193432582d505a6 0xb5407e834c8827) (w 0x116c5a487268987 0x1cae4a287608e2b 0x172c297875f93a6 0x285e5b2852e9377))) (q (q (w 0xafc16181ed1505 0x75c088818e9693 0x2de61668ad683af 0x2df615f81bf0589) (w 0xb0a5bfc1c10585 0x1bfc37a4b818186 0x2e161ba83c29707 0x290c011842b0cb9)) (q (w 0xbf45c18246970f 0xb9c1748b869713 0xbd417b8022970f 0xe9c1d488969717) (w 0x7c00e85c2912f 0x2e3e025823a971b 0x3a40824b918526 0x2e5622584d29727))))) (q (q (q (q (w 0x22b25cbc7690f05 0x19fa5ccc38d070e 0xfaa5cdc31d0d1a 0x41259ec3e7167a) (w 0x2e76046808901ca 0x1bac267808f14b9 0x1c861028720973f 0x14ea5d0c29b0c85)) (q (w 0x18408243c7878e 0x11b436c81269747 0x1cec251850c88db 0xc14122450d8d82) (w 0xc440f0866c8e77 0x52418f825a974b 0x2ea647f897c974f 0x2de1a580b70689))) (q (q (w 0x27aa5d5c1e90441 0x248c31d49eb8b92 0x2eb609e82691247 0xb5a5d7c5170999) (w 0x92216bc6ad0e06 0xdbc1fa46ad8df6 0x8fa21dc43b0e07 0x91a1a7c23d069e)) (q (w 0x192a029c31300a6 0x3743374bb1882e 0xc4e18982471767 0x191a5dac5e10d8d) (w 0x1b425dbc6970aba 0x1c25dcc66f125a 0x6941614bbb81ca 0x67c19782c4977b)))) (q (q (q (w 0x2f060fa833e977f 0xb125e1c43d0a75 0x17a43504bc5833e 0x2f260d78344978f) (w 0x25325e5c32f0579 0x136c327494d8d22 0x2f3e172823e979b 0x2f46116846f0dfd)) (q (w 0x1c2a5e9c4d70c95 0xd143268bd5922a 0x2f660f8815697af 0x2f6e13f806312ad) (w 0x2f76341861d0cfd 0x35e06b80d90cdd 0x2f7e2fd85150d05 0x19fa320c6930c81))) (q (q (w 0xc243644be18d0e 0x2f962ed866c97c7 0x19ba5f3c06904b9 0x3ac0364be98a12) (w 0x16ac169864c97d7 0x2fbe343867c97db 0x14c438381231159 0x8fc1488130915b)) (q (w 0x30c0554bf18476 0x2fd6064810297e7 0x2a25fbc1bd0345 0x10742034bf98182) (w 0x2ff6281866a97f7 0xb025ffc42b0731 0x1fda600c0cf0186 0x972601c84316a2)))))) (q (q (q (q (q (w 0x133a602c67f11aa 0x23344494b95972a 0x75444a4c078c76 0x3026336892d01ae) (w 0x19fa605c3250cf9 0x16a44da4c0d864e 0x229417b8660936b 0x19741748942981f)) (q (w 0x11cc57d4c118cc2 0x10b4067802295f7 0xa4414980109827 0x305e2ac8902982b) (w 0x8a60cc1cd0045 0x8e460dc2e105c6 0x8e40658c18983b 0x1c0274c19847a))) (q (q (w 0x9645ec8256983f 0x201457787fc9843 0x16342b94c238fb2 0x309e17282bc984b) (w 0x2f4098816b06bd 0x95415e82bf0236 0x7418b82750482 0x5ac05f889e82d7)) (q (w 0xdf41e1416b862e 0xfa45c283ea9853 0x30b602584829857 0x234045803100e1) (w 0x1bfc37a88ba985f 0x2ffe1bc8bfe9863 0x134a619c3790731 0xde41ce4c35814e)))) (q (q (q (w 0x30e628f8498986f 0x192a61dcbd5068d 0x167c4d44c3d89b6 0x31064668a16987f) (w 0x14c2621c4dd0c95 0x29c1614c458b2a 0x6ce0d98344988f 0xf02624c69512c9)) (q (w 0xc450d4c4b86fa 0x10142664c4d847a 0x10d421f860e989f 0x314e169834498a3) (w 0x30f262ac2cd0c99 0x116c30b4c3d8b3e 0x169c101861098af 0x3166132824a8b4f))) (q (q (w 0x193a62dc2870c89 0x15ca62ec2d509c6 0x2e41a34c5f896e 0xc14132893698c3) (w 0x318e2af8902926f 0xf02632c5ad0cb9 0x2a544e94c6786f6 0x14f2634c5cb152b)) (q (w 0xc1409e8c6b8e9e 0x31be2d186ba98db 0x4c2638c26f0c75 0x48411c4c73822a) (w 0x26bc29882c718eb 0x9ec5aa4c778b2a 0x31ee184866e98f3 0x25020d8c1b10411))))) (q (q (q (q (w 0x27943384c7d8d2e 0x19b40ee853c98ff 0xc8c4ce41dd8bce 0x42e08585309903) (w 0x320e3c486f70491 0xfaa642c3930901 0x241ce4c87873a 0x322e08a8a1a9913)) (q (w 0x322a646c68912c9 0xa443214c8b800a 0x324618e867c991f 0xd1c1a681d30411) (w 0xa3c0258a8c83a7 0x26f617e89bc869b 0x8fa649c14504a9 0xb943324c958096))) (q (q (w 0x326608b8130992f 0xb3462a8bd50e41 0x2f56346863e8e43 0x8f2356c6ad0ea5) (w 0x308264dc04b051e 0x313650d8c4d000a 0x3276031827904b1 0x2b3264fc32d04a9)) (q (w 0x8a437f4ca18616 0x288651082549947 0x329613a832304a9 0xda653c2df0cc1) (w 0xd45f54ca9807e 0xf9c22183ea97d7 0x2dce01a8b729957 0x319a5fbc11717ed)))) (q (q (q (w 0x7ac5894c678892 0xe3e1b7838e9627 0x24a5d3c27d174d 0x7c27c409388d6) (w 0xac30244f589ea 0x2fc01144f98c06 0x18162c689ba8c07 0xb24ddc0690931)) (q (w 0x3c0c34cad83e6 0x32c60078188995f 0xe72659c0f111c5 0x32d61f383e90846) (w 0x19f265bc1f50c0d 0x17ec33d4cb98bfa 0xccc65c4cbb8a32 0xb1408d8156997b))) (q (q (w 0x3c0444cbf850a 0x33060828107018a 0x1262661c14904a9 0x10a427e4cc580c2) (w 0x269426a84cd0186 0x110420d8464998f 0x30c21284fc9993 0x332e66484d5099a)) (q (w 0x333641984db109d 0x32ce33f8cb30cf5 0x1ffa667c0350151 0x7427e4cd18b3e) (w 0x133406180a899a7 0x3c419b4cd589aa 0x33665cb864a99af 0x25da66dc41f0811))))))) (q (q (q (q (q (q (w 0x337e1c58cdd874a 0x2cfa670c5db18d9 0x176c4bb4ce39302 0x44e089819099cb) (w 0x26aa0c8c3ed11b9 0xe2c4bb49ff93fe 0x51e0a3818499cf 0x33a650a898118a9)) (q (w 0x2672675c18b0ae9 0x295c005499d8292 0x11045914ced8146 0x33c6032800a99df) (w 0xd12679c5f50cf5 0x49a67ac2d30406 0x22f267bc13d027e 0x3c6174cf9866a))) (q (q (w 0x33f61d9849699f7 0x333a67fc09f0585 0x18043414ccf81d6 0x340e003806c9a03) (w 0x2b62682c06704b9 0x303c32e4ad98d26 0x341e5c58b06981f 0x68a684c4ed09de)) (q (w 0x342e2c4852b03da 0x2562686c4e709a5 0x14f24acc5d118fe 0x1cca63fc67113ca) (w 0x14478827b0062 0x2a2607a8a889a1f 0xcbc15e81ef0d05 0x344e018806a9a23)))) (q (q (q (w 0x30c6674d158932 0x135447e84cd1a2f 0x133268dc44d1a33 0x347601188b707fa) (w 0x8ea68fc55707c1 0x902690c0470516 0xbe2691c1cd0396 0x2dac692c1c9019e)) (q (w 0x214a693cb8f047a 0x26c2694c7e3027a 0x125455b4d2b91d2 0x21d418288129a5b) (w 0x10ac21684869a5f 0x170652185c09a63 0x34ce33e8cad04b9 0x145469ac5170059))) (q (q (w 0x34e60e5823e9a6f 0x349a69dcb8b0cbe 0x34fe13c8d3d8096 0x350602580c90905) (w 0x350e11e812b0015 0x351627584e70045 0x277a6a3c5ad0b11 0xed42a749df8506)) (q (w 0x352e2a985f11a93 0xb0c15e80ed17e5 0x35360db82d697e7 0xb26a7c03f0905) (w 0x8f26a8c5eb0bda 0x66415e4d5384be 0x2ac01180ed05ce 0x8ac09a873a9aab))))) (q (q (q (q (w 0x6d45e4413584c2 0x6ce0db81b28e77 0x2f263e3826f1015 0x8fa6abc31704a9) (w 0x1e026acc23913e2 0xfbc3644d5b851e 0xba4173802287df 0xb7416d80229abb)) (q (w 0xb0c07680aa85bb 0x358602587809abf 0x1d5c31b82a50ae9 0x1972152c7970f2a) (w 0x8e26b1c66112da 0x359e1638d658256 0x26da6b4c69315b5 0x2e2a359c5db0d66))) (q (q (w 0x35ae32f865d09e2 0x35aa6b6c55d0de5 0x20424b6c9a112da 0x1f6a6b7c7b304e2) (w 0x1e826b8c27104d6 0x35c66b887a504ca 0x35ce2b182850c89 0x426bac2e71509)) (q (w 0x8a6bbc287050a 0x133c266809f07fe 0xbae17682ea9af3 0x35ee3158621039d) (w 0x35ec11285bb039d 0xa401180ab0806 0x53412c4d7d8056 0x8ec02389429aff)))) (q (q (q (w 0x17d40164d818cb6 0x255a6c1ca4f0cfa 0x178c5da4d8584fe 0x8c06182be976b) (w 0xb026c3c42d038e 0xa6401181c114ca 0x361c1b283610192 0x1a0a6c3c42d0d26)) (q (w 0x4c41204d89865a 0x3636350867a9b17 0x363e2ff86010059 0x4c26c8c1c30441) (w 0x286c6c9c04f003a 0x3656292800a9437 0x88a6cbc2771985 0x88e0c381850386))) (q (q (w 0xb41998cad0d05 0xab426b8ad49b33 0x9dc6bf4ad58dca 0x367610285bc9b37) (w 0x127a675cceb0579 0x367e28d80690a9a 0x18d431681c7043d 0x368e18f802c9b43)) (q (w 0x19c24f4da58642 0x1cec10081689b4f 0x114c07a88d882d3 0x23660f386328e77) (w 0x23ac6d4c06716e1 0xca4195802c9b57 0x2f9e19a8be69b5b 0x363a6d7cd0516e1)))))) (q (q (q (q (q (w 0xeec0054d8f80d2 0x35262ff8d489b63 0x60a6d9c11f1505 0xcd40164db58422) (w 0x36e61bc84809b6f 0x3412367c6cf0559 0x15366d386830a9a 0x153419983351611)) (q (w 0x291a2a6cb711b4e 0x2c262a685190c02 0x146c58488bd0cf9 0x341245ec54d0a32) (w 0x36ba584c02d02a6 0x22f433b8a4702a6 0x15362a688bd8a32 0xb1454481bf0349))) (q (q (w 0x16343af4a4781de 0x36be343896c8ebf 0x2b26ddcac91135 0x2445704dbd8182) (w 0x2b86030802c8123 0x2e2c6dfc12f0481 0x12c24184291486 0xe045bd4dc19112)) (q (w 0x370e2fc868296f7 0x51a6e2c42905d5 0x28f426941478256 0x16e432f4dc7972a) (w 0x177c29e45b985ea 0x1d5c3a645df8276 0x3c407582c49b93 0x33fe60d8cfe9b97)))) (q (q (q (w 0x1454266844d0cf5 0xad43324a35946a 0x35743324dcd89a2 0x1eba6e6cdcd07f2) (w 0x210441984a5894a 0x19ec2b18d7c9b9f 0xfe422681191866 0xae415a809f099a)) (q (w 0x28d418e8005172a 0x21b251ac5151b9a 0x35f6439887b16ba 0x8e411f828f009d) (w 0x374628788809b9b 0x214a6e9c9a5099a 0xb7c34f4dd58036 0x15926ebc6650cba))) (q (q (w 0x25842974dd98a4e 0x30726eec66f1bb7 0x159c09481cf02fe 0x37641cb80230a4e) (w 0x2e5415a809f0572 0x13e422a417f9ba6 0x377442e44558a56 0xc5c34e8ae29bb3)) (q (w 0x377454d833e9bbb 0x19946e7802b0052 0x143c26982b50232 0x108c1e8855708aa) (w 0x241ce89a50736 0x209a22ac17f146a 0x8926eec861074a 0x46401581cf1536))))) (q (q (q (q (w 0xe6401185631bbf 0xae400484cd07f2 0x5fc5ca82b5013e 0x211c6ee8ce49bc3) (w 0x2aa443a886110d2 0x3776148823899cb 0x339442e8ddb16bd 0xa446b24b5f9552)) (q (w 0x2d7e5af885a99cb 0x8a6f1c13d0d65 0x2d7c2b183971bbe 0x378427f850f0a56) (w 0x27c15c8a350702 0x149c5ca82b50cca 0x18ca0bfc17f08aa 0xe6a22ac21f0d36))) (q (q (w 0x5fc0048dd30aba 0x2d7e0428780946b 0x2aca47dc8fb0c75 0x258455648cd919a) (w 0x21ac431887717ca 0x374e08c81ce92c3 0x33f46b0cd610905 0x13341fc80090732)) (q (w 0xa2c5c74ddf946a 0xd541a986329bc3 0x21ac556887686a7 0x379e04487809bcb) (w 0x28d46ef850f1ac1 0x18cc31e8238946b 0x2a6c2af802b043e 0x13342298b95056a)))) (q (q (q (w 0x2ab469587429bbf 0x213443387ef074a 0x20b43eb886f10f6 0x108c08c8dde9a57) (w 0x15741cc8021083a 0x5fe0bf8009146a 0x134251acdd109a1 0x2a451a4ddf8a2a)) (q (w 0x14004839d003e 0x28d60bf8029134a 0x376642d8aa91bb1 0x114c68588f70d26) (w 0x28d42ae84d109fe 0x2a46ef8341067a 0x26941cd801f0042 0x1417d8381073a))) (q (q (w 0x5fc01580290012 0x377e1e88496946b 0xbac6f4c2750471 0x37b648386649bd7) (w 0x1f2a6c6c3231b19 0x11a44234def9a52 0x224c4364df19072 0x37ce554852e9127)) (q (w 0x37cc449c89310e5 0x2a405f84829be7 0xa40028b951beb 0x21620bfca3502fe) (w 0x2fc0544a359106 0x13409680229bef 0x6c3ff4deb9bd6 0x1405484d29bf3))))))))) (q (q (q (q (q (q (q (q (w 0x3d407684d09bf7 0x21e26fdcdfb1bfb 0x23fc3bd866f0c76 0x21e26ffc7430e92) (w 0x19bc3eb881918e2 0x1d0c3a488ff0ef6 0x21e2700c4ff0a66 0x19bc42e496192c2)) (q (w 0x1d0c702c8ff1c07 0x280a703c4ff0a66 0x21d410285c9059a 0x219c402886f1032) (w 0x37ea704c7d710f6 0x241ce89a5003e 0x382e580866c9bf7 0x38363eb8c711031))) (q (q (w 0x4f43a188e91165 0x21bc43a87ef1566 0x383e3eb887b10ce 0x3832708c9e515dd) (w 0x8e2466c87b119a 0x1e5c49d863b04be 0x134c15a88cd0cde 0x258427f8e010242)) (q (w 0x301a700c2fb0a56 0x206443a87ef04ca 0x4847034e0d90de 0x24ec31d825f0306) (w 0x1584706866f0f2e 0x13fc17d89611c02 0xad42694e018a56 0x35c431d4e078cca)))) (q (q (q (w 0x253c7038e009c1b 0xca40f3832f0632 0x21ca700c0f5005a 0x384e554886d0b1a) (w 0x19bc3cb87471be5 0x157470384ff1c1e 0xca42938e010ac6 0x133407a802d065e)) (q (w 0x26941cd852b07be 0x5fc00482fb0702 0xcc40164df39bf6 0x146fa8dc69bf7) (w 0x37d629580271be6 0x190a700cde10f25 0xc7c1278e078d3a 0x3d407684ce9c1f))) (q (q (w 0x212425487b69c2b 0x12a43dc48299052 0xb270bc82b1096 0x37d60bf8e151bea) (w 0x212a480c9011c19 0x2aca70cc82b094e 0x38346ff87731252 0x240443d49299ae2)) (q (w 0x99449a49019252 0x258461689009253 0xc6417d83810a4e 0x38540168329065e) (w 0x5fc51e84cd09fe 0x37cc6e382b50cca 0x18f43b749019bea 0x18cc21183989c37))))) (q (q (q (q (w 0x374c0114e1d8aba 0x38746728569072e 0x240429380091c36 0x27c0f381ed03ea) (w 0x38540168dc7056a 0x14ac6fa817f1be6 0xf441ba839a82ff 0x7c01082f89203)) (q (w 0xf6c211839e9ba7 0xe7c003873c9be7 0x2acc43d439f8736 0x2ace00d88708e7b) (w 0x215a554caa90c99 0x37d642d8dd59baa 0x1a6a70ecdf70119 0x38745b94e1f8cee))) (q (q (w 0xd5c290849b006a 0x157470f831f06a6 0x37cc48086330cee 0xf7c0f381f50056) (w 0x2a6f9c027073e 0x387e4ed8e1d86f2 0x387a4f5c46913d5 0xe7c28888810aae)) (q (w 0xd45b84e1f804e 0x13fc6ec4e218936 0x388e0198df69bb3 0x387c17d83811bb1) (w 0x5fc26984cd1be6 0x19dc32e4df3934a 0x333c06086649c3f 0xac48085210936)))) (q (q (q (w 0x134c6f984cd1c3e 0x1cca6f9c027134a 0x22840164e1f84ea 0x26942694e25934a) (w 0xa042b187329c4f 0x388c01684cd1ba2 0xd0419e8e27073e 0x37cc4d28dfd1c4a)) (q (w 0x18ec6f2439f82fe 0x1cf433787971276 0x29c70e4dd19bfe 0x26940bf84d31bcb) (w 0x22ca1cfc39f1be7 0x29c0054dff827a 0x1e02713c4d31c4b 0x120a714c357011a))) (q (q (w 0x371c0768e2b9c46 0x108c231439f873e 0xa3c11d446387b6 0x21b42ed88649c5b) (w 0x38c6033800a9c5f 0x38ce1e883930936 0x2a71ac2850c85 0xee40054e37808a)) (q (w 0x125c0168e3980ce 0x1a5c47b4e3b8932 0x38fe1bb800a9c7b 0xe7c0bf8de51b8d) (w 0x37960158336873f 0x3906042824f0119 0x8fa721c9e51389 0x37fc3e54e4585d6)))))) (q (q (q (q (q (w 0x215c42988550fc6 0x1f8460187c69bff 0x391e66784d09807 0x38e624c8e39092d) (w 0x308e3fd8c230f7d 0x1fb44328aef0fa9 0x2dac11c4e4990da 0xbac4f94b6b84ea)) (q (w 0xb42258c349c97 0x393e4f28be49c9b 0x39460fa81971a15 0x114c61b80211a15) (w 0x37f4728802d099a 0x2acc4314dfd934a 0x120a559c87910ee 0xde4729c00b008a))) (q (q (w 0x5fc1cf8dfd1cab 0x395e71584ce9bfb 0xb272cc3930015 0x14444404a97952e) (w 0x162415c84d29cb7 0x15742ab860a9cbb 0x37ce6f98dfc9cbf 0x2a730c2650c75)) (q (w 0x37f4731c8c3189e 0x2a732c17f073e 0x126c2904e679186 0xf446a784831a26) (w 0xca470e8e5d1696 0x5fc01581f5065e 0x37cc70a8dfd073e 0x14540164e1d9cca)))) (q (q (q (w 0x2d2c39d8e5c9cd3 0xe4c726800a8e77 0x38741cf817f0e76 0x37cc70a8dfd1cca) (w 0xe7e60d823e82ff 0x1cee06180ed0151 0x251448a864b1125 0x37ce39d84d49127)) (q (w 0x38764cc8dfd800e 0x26a642d8e131351 0x30da72ec69315a5 0x39ae0bf8e658852) (w 0x276c2ab85530d41 0x28f426a80a90cf6 0xac01381f5064a 0x5fc73584e909d6))) (q (q (w 0x41472087809cdb 0x39c619a83231cdf 0xa40768a3d09a9 0xcda73ac02d1ce7) (w 0x17d45b04e719ce2 0x384c4494e778d1e 0x1e2c325885a9cf3 0x39dc4d44e7b8e92)) (q (w 0x39c624b84d71ce2 0x276c08e806d11e1 0xcdc0828e410a5a 0x13544ed80a89cef) (w 0x39dc346867b089a 0x39b473a8e710aae 0xf7c1e883db092e 0x13ac21483810732))))) (q (q (q (q (w 0x5fc6a284e908fe 0x37ca736ce6b1ce6 0x5fc736800706ee 0x39c631989a89cdb) (w 0x19e433b8d3703ce 0x21cc56b87d49ceb 0x200c3f6881710ca 0x14542318e749cef)) (q (w 0x13a426b83811cda 0xd02736c17f1cd6 0x1a6c7384e758056 0x39c60f381f5063e) (w 0xd4c1ab8c2f0f01 0x1e0273ec9a916c2 0x39f419c4e7f9bc2 0x39c60fa80271ce2))) (q (q (w 0x39f618f869d1295 0x4b4740c7370015 0x7b41a88355039e 0xce44a4833903ce) (w 0x39c42ae85631cfa 0x135c1c0839907be 0x39b424b8d4509d2 0xac23184291676)) (q (w 0x28f46fe817f1cd6 0x2d7a738c17f0056 0x3a0e0788e7d81ce 0xd02742c2750475) (w 0x39cc19e4e879ce6 0xbac7428e869d13 0x39ac736847f1d12 0x39c6738817f0852)))) (q (q (q (w 0x10a45a58dfd0731 0x904096800a9bfb 0x2362742c2eb0e6e 0xcf434d88d983ea) (w 0x3a262a98c329d0f 0x2d841a8812f1af5 0x15ac01681f503da 0x3a242318e871a8a)) (q (w 0x39c421480f50a1e 0x39b40bf8e6b09d2 0xe4c2b08e849d13 0x3a1c6e8825f1d12) (w 0x11fc21482fb0702 0x13a473684ff1a8a 0x143c0bf8e6b08c6 0x1cf2231ce7101ea))) (q (q (w 0x1e0c3a388ff0cde 0x384c6be864b0f12 0x2d841ab8e408e7b 0x28d419e834107be) (w 0xac22284530f02 0xe0439e84630a42 0x351423f84d705f6 0x39b40bf8e6b09d2)) (q (w 0x118e73880f509fe 0x10a4231855d1865 0xbac11d473d82fe 0x383c19c828d1c83) (w 0x143c24d802d0e7a 0x13a423f84291676 0x3d40bf8e6d1cd6 0x8ea39ec4631ce2))))))) (q (q (q (q (q (q (w 0xd0414088f706a2 0x1cf4290802b067a 0x39b473880f508c6 0x118e0bf8e6b08fe) (w 0x5fc2148b3b092d 0x143c728802c8e7b 0x5fc39e80f5098a 0x2d443f5473d88c6)) (q (w 0x18ec40087d310c6 0x205247bc6f71276 0x1dec31d88010dca 0x8fc09085330e92) (w 0x1f525a8c64f058e 0x1fb443288771656 0x1e245a88b2b9006 0x2c39b825f11ee))) (q (q (w 0x15842a982fb0a56 0xcdc66b8e7c91ef 0x235c67c88f696a3 0x1a3c5b048f78bd2) (w 0x13a46a28a8f11ee 0x17a41bc839d08fe 0x10a459d84d70702 0x5fc2318dfd07b6)) (q (w 0x38764d28e1c91ef 0xb2735ca8f0059 0x39c67358e6d8bf6 0x2a73ec3350666) (w 0x7d45a84e85806e 0x2d4627486a10cf6 0x1bc744c4c9006d 0x234745ce510016)))) (q (q (q (w 0x3a12746c105066e 0x3a34747c0f101da 0x13ac295867b0c7a 0x3b42c184d49d1b) (w 0x3a340fa83371d23 0x39c25a8ce7d16a2 0x23dc5a88327064a 0xf7c39e84291676)) (q (w 0x38741c9847f07b6 0x23de0bf84631bfa 0x14ac7478da31d0d 0x14ac7474b51951e) (w 0xb2738ce871b47 0x17b42f58e710642 0x3a2c1a045eb96a2 0x2d841a98e2896a3))) (q (q (w 0xd021a9c3391a8a 0x17ac1a985ed1d22 0x39ba1a0c4e90aba 0x379a1a9ce6b063e) (w 0x159c26a827d199e 0xcf401685230806 0x3a221a9c35303ea 0xb4728800b1c1e)) (q (w 0x9622f5ca8f0a56 0xa045ec84d5199e 0x397c19e852b0806 0x158c2ab85eb03ea) (w 0x349a140cda306a6 0x148c5a88567052a 0x3a0c19c84e90a56 0x2b4c1ab8c2e86a7))))) (q (q (q (q (w 0xce42958b510532 0xd0414083531b46 0x11fc274839311ee 0xf7c1ed8e1d09d6) (w 0x5fc2148b3b1bfa 0x39a2140c73d08c6 0x2fdc725434181ea 0xcf400584530b12)) (q (w 0x1cf421483410a42 0x394407a8e650a56 0x118c0bf8281098a 0x9e411e428186f2) (w 0xd4e0fa867a8683 0x39d2231c2770479 0x33c11f45eb8052 0x9e4027473d819a))) (q (q (w 0x37ca47bc23f0472 0x25225a8c007080a 0x26640bf4b618d1a 0x379e28884969b47) (w 0x22c26f9c8bf0c75 0x17ec5474dfd814e 0x238c33d4a8f8a2a 0x125a707c5111bce)) (q (w 0x38941614b0b9616 0xe7c0de812d1c3b 0x3d47394e299836 0x397e2b083989c97) (w 0x282643a8a0910f5 0x11fc1408e291a89 0x5fe0bf8da30852 0x2202140c32f1cd1)))) (q (q (q (w 0xde40bf4da39bce 0x2ef61948bbc82ff 0x39960f681e7039d 0xb2735c55d0731) (w 0xa3411d4e6f8652 0x21842ed88689ce3 0x17442e5885e9ce7 0x26ac4854e739ce6)) (q (w 0x29a451a4e758c9e 0x28d273ec5530bde 0x10a42668e838a22 0x7da743cb4b0732) (w 0x4742fb867d0c56 0x3a26296811f005a 0x39f45ee85170a2a 0xa451e4e7d82fe))) (q (q (w 0x18ea745c4cd1cae 0x14cc43581211aa6 0x1e243a3893b155a 0xbf45954e8d9cea) (w 0x1f543f6881704d2 0x2662595c80310ee 0xc2c4b04e9189d2 0x2042749c8010fd6)) (q (w 0x258274ac7fd05fe 0x2586400881505fe 0x205a74bc5db1429 0x1e0274cc80305fe) (w 0x2f9442a4e9b9a7e 0x308c55a8e9d90a6 0x1dec3b988c911fe 0x10a42664e9f9c1a)))))) (q (q (q (q (q (w 0x3a2a750cb4b0732 0xe5c1e884971d36 0x3a3274dcea1198e 0x3a7c616804b09ae) (w 0x3a6c595885d12c2 0x331c75085530ac2 0x14ba746ce7d0702 0x2ab43fe4abb9576)) (q (w 0xb440f086c89d37 0x227418981ad125a 0x6b6114830b14ba 0x21b43f685db1139) (w 0x8ea74fc80310ca 0xbac13a8e8b08fe 0x3a8e7508cc7072e 0x23439b8bbb0111))) (q (q (w 0x377c3c0828b1777 0x331c7518e8b08fe 0x3a842b08ea107be 0xc2c74d4e8d9d1a) (w 0xc2c3f64e9b9576 0x3a6c3374ea39006 0x1dcc4a288ff1d3e 0x2ab44324ea58eea)) (q (w 0x18ea753ce950bb6 0x21747498ea5157e 0x8fc1458dd29d53 0x8409887930e6e) (w 0xf0424d4eab800a 0x3aac2aa8a350a1e 0x34345578ccf0066 0x2d2c1cc839b003e)))) (q (q (q (w 0x115413a825a9d57 0x1484015845302ae 0x333c07780050936 0x134c00f8021155e) (w 0x3ab64cc839d134a 0x23fc33582751d4d 0x18ec3ba8773128a 0x2a753c25f1ba2)) (q (w 0x1d04596c02d165a 0x3ac628785131d5f 0x11fc0268aaf1b8d 0x235412d8115047a) (w 0x96e75887370016 0x2586753827512c1 0x258412d8d3f1859 0xe04756839710ba))) (q (q (w 0x97c044425b89fe 0x2abc667863b0066 0x7c2698e931d4a 0x26641ce89a510ba) (w 0x25861c084ff1d52 0x30b4025825f1a4d 0x21747498ea50c76 0x96c7548961072e)) (q (w 0xf441ed85530ac2 0x5fc1c08eab07be 0x96e74684ff1cfa 0x3a8c3ba89451d35) (w 0x2a9a4b0cdd10c76 0x21dc3f585951bb6 0x1e9a693c80110d6 0x2692253c7ab094e))))) (q (q (q (q (w 0x9723d3c4cd1d16 0xcc58147ab8a86 0xe6c269801f155e 0x3a443d38b4b0732) (w 0x126c4404d3f84b6 0x3bc7114dd1999e 0x39f66e38b031bb7 0x134c00f83d11ba1)) (q (w 0x34fc73e839d134a 0x96e12d8e910f4e 0x120a69fc30b0fbd 0x10c0054dd1809a) (w 0x7c1ce84830087 0x3a4e711823e9d1b 0x846e984d30262 0x358474dc39d134a))) (q (q (w 0x15841e88de70a56 0x96c5ee85171d0e 0xcc4574e8782fe 0x1a3c33e4ea5899e) (w 0x96c2f4817f1d0e 0x13140cb802c9d0f 0x17a45ee8ea78a2e 0x3a9c0bf8bdc9d53)) (q (w 0x2a3c2f489991a8a 0x10a459d839907b6 0x972743c25b1d0e 0x333c6a885891626) (w 0x8426684d301de 0x2c4e1ce89a5003e 0x134a753c5230ad5 0x126a755c4cd1bb6)))) (q (q (q (w 0x1144574ead966a 0x2c4c7568d609d63 0x96c75383d102fe 0x35862958e9a9627) (w 0x564011820f03ed 0x14ac2c38e8d005a 0xe5c2418eab0806 0x154c589817f1ac2)) (q (w 0x96c6a8825b1d4e 0xe7401084549627 0x3ac42414d61804e 0xf6c7438d611d1b) (w 0x3586589825b1d4e 0x2c4c6b08583165d 0x28c4574b1384b6 0x3a6e75584829ac3))) (q (q (w 0x397c2b0841d0736 0xb2589cb131d67 0x83c2c48eb58806 0x1a6c6a886330376) (w 0x70c0e2823e9d6f 0x3aee34d86331d73 0x28c26a80f3006d 0x3aec2c1852b0016)) (q (w 0x35141cc83db1d6e 0x2c4c214899908fe 0x1482589ce8704b6 0x14ac0d1849b0056) (w 0x3ade2c48aaf006a 0x7c01084cd09a6 0x2a75dc39d134a 0x3afe24d8ebd8062)))))))) (q (q (q (q (q (q (q (w 0x3aac201852b0a42 0x3a1c75d8e570906 0x354412d8ea707a2 0x2692743ceb304b6) (w 0x96c7438b2f1d1a 0x16245fb8e449d0f 0x377c73f4eb3832e 0x351423f8eb3098a)) (q (w 0x10a417583991332 0xd841458bf49bbf 0x377c30e8e7f86ca 0x351410d825b02fe) (w 0x377e21482eb1332 0x3784759c0650f01 0x3584295800b006e 0x266423f8ddf05d6))) (q (q (w 0x96c5898e870852 0x2fbe2f48bee9627 0x13342698b2f1d6d 0xe744d2801f0042) (w 0xc143ec4ddf9d22 0xfc3c04e878fe2 0x2c0c2958ebf0016 0x2fbc632861d1bbe)) (q (w 0xf440bf8b131d22 0x2c0a12dc25b1d4e 0x10741cd8bef9d56 0x3a4412d8e5f0ac2) (w 0xf446d1425b9626 0x145c711456d8ada 0x2c4e7458dc70906 0x2c4c4d4c4d71351)))) (q (q (q (w 0x15b612d83810ada 0x21746938d5312c1 0x333c00287ab0262 0x134c75584ff155e) (w 0x269400f8021099a 0x159c1c08999073a 0x25860df823e8f57 0x120a589c44d1479)) (q (w 0x3a2c693cdc71bb6 0x1eac6efc9a91aa7 0x96c0bf83810ada 0x1eae4808da28adb) (w 0x35f46eacdd510b9 0x134c4ed8aae9cbf 0x7c2ad84cd1d17 0x3a9e1ce839b134a))) (q (q (w 0x5ee11d817b047d 0x2ae46b8821106cd 0x6c409436784be 0x8e275bc80f102e) (w 0x354c7534ebb825e 0x96c1c0856d1352 0x1a0c58984cc8adb 0x96c29185669353)) (q (w 0x3a942414ea78ada 0x3b0e051800a9d83 0x356e0978d5b0479 0x356a305c0270c15) (w 0x3b0423f8d45092e 0x148c2b28cc707a2 0x356e12d856d1d4e 0x3b063c08d4f115d))))) (q (q (q (q (w 0x15941e88de71102 0x3b1612d856d0a46 0xb4763c5fd032d 0x3b146a28ec9898a) (w 0x2a3c6f388810a2e 0x15946ad83d107b6 0xf6e12d856d0a46 0x14842c4802b0345)) (q (w 0x2abc002849b1546 0x842698b2f199e 0x26641ce89a5003e 0x2abe2958ebe951f) (w 0x251c3ba89451411 0xdc02e83670c76 0x65c0058e330b8e 0x351426284c70a56))) (q (q (w 0xe04557848309d6 0xf4454784ff02fe 0xd9e291850f005a 0x28263fd8aa70fc9) (w 0x17443f48aa70ffd 0x1a641b34a099412 0x15946ad83db1566 0x96c2b68ea70a46)) (q (w 0x8fc23f8eaa86cf 0x14ac5fb81a3037e 0x148401584030b12 0xf6c54783671546) (w 0x148c2b283d11ab6 0x1e020dfc25b0ada 0x3bc295800b1952 0x2a3c0df851301e6)))) (q (q (q (w 0x15941e88d5b07b6 0x6fe2b6825b0a46 0x28f47558b031101 0x3a443d385150a22) (w 0xbbc34f4367837e 0x3a4412d865d0cca 0x1fa21b3c367037e 0x1cca1edc7e716ba)) (q (w 0x148c1b3456d853a 0x133472d8a8e9547 0x3b02547ce91134a 0x395c6f6869f0a22) (w 0xf4454783970cba 0x3a4412d8aa30aca 0x3af21b3c367037e 0x145c75243d18a56))) (q (q (w 0x26945818029147a 0x6fc7488367165e 0x1994483865d0d3e 0xa45978a3d07fe) (w 0x6fc748825b06ce 0x96e13b8b2c837f 0xd9e42a88b310a5 0x1f8440582fd1805)) (q (w 0x12a43da48b38fee 0x214c4b98820951f 0x1fe40d687e29547 0x2abe13b8238835b) (w 0x2ace4068a150ff1 0x19aa601c9d10ffd 0x3ac2684a099412 0x32a618287f089a3)))))) (q (q (q (q (q (w 0x203a268c0f309a1 0x20126adc7fb05fe 0xd40054b0f961e 0x2ac460187fc9bdb) (w 0x3a542ed8d5a9563 0xbfc4034c038cde 0x12ac40e4d5b8fe6 0x2032253c4a70966)) (q (w 0x3a7a259c7f91d2e 0x204a40ece4913ca 0x242c2c787ff0dca 0xf02485c64f0c96) (w 0x27966f38a6908a2 0x28523b5c13d0ed5 0x1b92719c6e51302 0xa4c0274ce399c6))) (q (q (w 0x2102724c23f0472 0x4645f84aeb95d6 0x374c0108eab047e 0x26641ce89a516c2) (w 0x12a43d14e95837e 0x17f40164e978fee 0x3a5e74b87f29d3f 0x2104752c4a90f5d)) (q (w 0x3a367468d529d4f 0x1ff431e852b1d01 0x274c2e385c90cfa 0x1fc429789450ec2) (w 0x1efc3fd87ff19a2 0x8f408c87329d03 0x1b92765c27b1d8b 0x1fa43b58b47968e)))) (q (q (q (w 0x3b3661f87d11026 0x203c3f2859f0e41 0x3b2c76688610f9a 0x3a0474684d708fe) (w 0x1c8642d85630702 0x374c1488eab0475 0x2d2c1cc85690852 0x145448447218e42)) (q (w 0x1a2c5ee867d0a2e 0x5fc0df8e950e42 0x24262148e9a8e43 0x1c82740cb4b0732) (w 0x1972390c1bf16c2 0x6fc3428a4d1332 0xe64484839a9d1b 0x3a3439085571696))) (q (q (w 0x391c24c4721837e 0x28f40148e229213 0x211a723ceab1b8e 0x4c2547c827151e) (w 0x37d442e4e8d8232 0x1574390c7211d2b 0x3b360df839b0aae 0x31b2767c15304a9)) (q (w 0x205c3f68ed18ba2 0x3b4e43288730faa 0x215476ac5db10a5 0x2d2c74d4ab39566) (w 0x39ae2ae8e6b0852 0x1c8249ec02b1279 0x1c860df8ecd1cd6 0x3a02735c4d100d9))))) (q (q (q (q (w 0x6fc76687210aae 0x158c7558ec48e43 0x107432e863d0736 0x3a440df86651716) (w 0x2e2c20e8bef0e42 0x6fe3908e910cca 0x2cb2390c26f128d 0x1346490827b09a2)) (q (w 0x21e2596c5bd1a5d 0x77436448cd919a 0xf6c5968dd897df 0x217412d82c71ce6) (w 0x7dc15e81f90422 0x35f4016819d0286 0x133459784ff0a1e 0x384c6d184f91102))) (q (q (w 0xe042b3800b0a56 0x24040bf89a5186a 0x1c8212dc1bf192e 0x1f5443288170bb6) (w 0x26fc55643db90ee 0x233442a83db0e43 0x67415e82c705b2 0x2cbc27f850f005a)) (q (w 0x14ac3d58881099a 0xe0412d85610016 0xe6c0bf89a5186a 0x30d45b781bf192e) (w 0x2aa212dc1bf134a 0x45c72443db922a 0x17244e947ab857a 0x2194439886d102e)))) (q (q (q (w 0x1e2c3b08aa90faa 0x384c2978749128a 0x1eac16382d9119b 0x158c2ab800b0a56) (w 0xe6c00f825b0aba 0x30d464b8381073a 0x26640df817f134a 0xaf40cc800a84b7)) (q (w 0x1e4a3d5cc1b0046 0x13402287ab072e 0x96c0bf8c2d0906 0xb646f047ab837e) (w 0x6640cd852c9333 0xe5c60d8023057a 0x1e2c55449bf809a 0x384c1638a170e92))) (q (q (w 0x47c74482bd1c2e 0x14540058c970a56 0x120c0228c2d13ca 0x378c3f64b2d965e) (w 0x215439087d510ca 0x34ac08f82bd058e 0x157c0228e6b1242 0x2d2c596852b1cbe)) (q (w 0x120c4df8ea109fe 0x96c64b8c2d02fe 0x2cb63d58381037e 0xf042688b730935) (w 0x2cb400543c18a1e 0xe647508d0d0782 0x1eac0bf89bf1696 0x120c0228c2d037e))))))) (q (q (q (q (q (q (w 0x120c0228b6f04b6 0x29cc1cf43c184b6 0x11fc6a284d19836 0x5fc12d83c10852) (w 0x684162417f837e 0x203c18287e4837f 0xf0669787e884b7 0x1eae4e885cb1249)) (q (w 0x20423f2c2e70cc9 0x8a4dfc7e7060a 0x1334267841d013e 0x8c1cb888094e7) (w 0x3436739866a965b 0x34ae3e685db0f9d 0x288a697c14303ed 0x1a2c5274a238996))) (q (q (w 0x20444be87e69afb 0x111422986329b47 0x99413487c09bb3 0x2082443c8871bc7) (w 0x7da72fc833095a 0x27441e04e6b8292 0x19aa740c66f1b46 0x2fe47494c039806)) (q (w 0x19ac2ed8da29d13 0xaf40f183609d23 0x3b1616c828d1d27 0x1822766c56315d5) (w 0x144c0164ed788a6 0x745f84ed98a1e 0x3b6e0548e2317f2 0x35120bfc37902fd)))) (q (q (q (w 0x216a76ec4c716fa 0x1f8a76fc9151cea 0x3b8e3e58ee184d2 0x216c3fc8ce31019) (w 0x1f743b588069dcb 0x3b9e3f987c31046 0x3ba61b2863d06bd 0xb02178c69305e1)) (q (w 0x10a46194eeb85ba 0x3bbe4d588549ddb 0x1f7a778c12f0479 0x3922779c7c5027a) (w 0x27ac3f14ef59836 0x27ae41987cb10aa 0x1f1c42189ed0fc1 0x1fc43bb87d89def))) (q (q (w 0x1dde3fe88050ff6 0x23da55acab5161d 0x29426a48f79716 0x2940164ef9805a) (w 0x3bf614687329df7 0xafc16181ed0349 0x334e0108cd29dff 0x2a780c4010059)) (q (w 0x139c1cf4f038802 0x3c1e48a8a809e0b 0x13f2784cd450901 0x13546a280cf083e) (w 0x29c4618b7d057e 0x3c361f684cc9e17 0x133404f83fd0045 0x3af42424f0f899e))))) (q (q (q (q (w 0x3c4e6a284869e23 0x3bea4c1c9830cd9 0x3a7278ac2c503ee 0xb9c45b4e9d91fe) (w 0x3c6628a8cf29e2f 0x230a781cf031141 0x35142674e4d9c9a 0x3c76739866c9e37)) (q (w 0x19ac1e085d104b5 0x160416143c18cde 0x3f4364458189a6 0x3c4e0268f1281fb) (w 0x3c7e44088890f01 0x3672790c05b0015 0x1d6c3cc4d9d859a 0x1dde52d87768eb7))) (q (q (w 0x296e3ff889d0fd1 0x121a791c89d0fc5 0x9c43cf4f25808a 0x369412b479f84de) (w 0x3ca61d7800a9e4f 0xa963ca82a51e0d 0x26ac26b81910999 0x29b20c8c757122a)) (q (w 0x1e544e2866b0742 0x2ec2724a6d8e9a 0x29b62ed8a6c9e0f 0x15cc2bc859903ad) (w 0x6118800107ea 0x18840ebc17f0901 0x1c0437380008463 0x2bd41b885788003)))) (q (q (q (w 0xeaa57ac22f054e 0xdce21e848f06e6 0x400c818f0b2d 0xdcc57a86fe8003) (w 0x1b2c382871b062a 0x1d5c09e813b004a 0x1bfa00cc0df087a 0x1c6c50a83730002)) (q (w 0x2db436580190dce 0x4dc09e813b0bb6 0x2f9406f843d0eae 0x1dcc46488ff138a) (w 0x248c4a387750ef6 0x62ed84b50c76 0x664a2891518ed 0x58409bcc4510b5))) (q (q (w 0xa9c2bc448f936e 0xdcc1d586c506e2 0x1b2c382871b062a 0xa9e21e80df004a) (w 0xeac1fa87010e31 0x7642bc859706e2 0xa9e21e848d054e 0x26bc20b847b1e0d)) (q (w 0x216c5568b271356 0xdc625a8945122a 0x1d0c3a48755054d 0x1e544e28be5091e) (w 0xf1425a83710e9a 0xa9e134826f0bb6 0x1e5c0b08747026d 0xa9c2ed866b0d66)))))) (q (q (q (q (q (w 0x5864cb880c826f 0xf14000826f026e 0x10e457687028003 0x237420b81b50176) (w 0x27fc6228aad135e 0x1d5c48a87970e8e 0x1f2a09bc66b0f2a 0x6429856b0002)) (q (w 0x92c24880dd0da1 0x14ba153c13d0a7e 0xa9a1b8c38d0b52 0x31745f143ab84de) (w 0x12360de8c988873 0x123e1c089ef02fd 0x314a000c00110a9 0x10f428644918402))) (q (q (w 0x77433480df0a76 0x1dcc47f877b1192 0x16a45d8852e8af3 0x193a2cbc915128a) (w 0x1dd448a82d518c2 0x2a38cc77d0d6e 0x66c01147558a52 0x4c4301823e9247)) (q (w 0xaf453782bf0336 0x27be17d8e991836 0x4ee09d85e70a79 0x16c432584d71af1) (w 0xb3431987f90b16 0x3641a5834703f2 0x19b449685c7112a 0x12d462e86bd0af2)))) (q (q (q (w 0x1dcc47f891509fe 0x232409d877d0d6e 0x251459385970ef6 0x125c42040d98eea) (w 0x20cc06c83d50946 0xd0c34d885b09fe 0xebc6d28eae81b3 0x125c1eac2750766)) (q (w 0x1f8c42080d313ff 0x24b415384a30a1a 0x13fc25a880d0af2 0x4ec3b988a911fe) (w 0x364419877b1192 0x1f8c57c87ae81a7 0x20cc27f887d01b3 0x15ac069826904e6))) (q (q (w 0x9cc06c40d38002 0x34c31d888104d2 0x34e42987cb09fe 0x1f8c44084ff166d) (w 0x1dcc45484b50756 0xa9e3bd88c90276 0x1fe464b8d75116d 0xa9a1d5c2fb05fe)) (q (w 0xeac3b988ff125a 0x582153c5ad02c2 0xa9c31d450d84de 0x34c42987cb0a1a) (w 0x10e2069c0010ad6 0x19bc4f789150b2e 0x1dd43b988ff12c6 0xd0c3bd88c90276))))) (q (q (q (q (w 0xaf404f8922854f 0x306c286c2bf0873 0xa9c59389ee8af3 0x25143b988ff0cde) (w 0x227a153c3430eea 0x162221cc2eb0872 0x118422a863303c6 0x171c01085af07fe)) (q (w 0x31c41378947054e 0x15ac41983430d36 0x2d4a153c0d30002 0x10e43fc8ae709c6) (w 0x251448a8597164e 0x23fc33782fb0eea 0x442d84558ee6 0x203431d89470bca))) (q (q (w 0x8fa43ec0d3054e 0x193c163800b0066 0x248e31d8775122a 0x3c2c0198e1f1d45) (w 0x135409889230016 0x10bc295852909ae 0x842d783ff08c2 0x2514247800110fa)) (q (w 0x23fc33782fb0eea 0xa9c406863b0ee6 0xf8a43ec56b01a6 0x2bc41b080110c52) (w 0x10e4751827507aa 0xb410a82fb05d6 0x115442585130a1e 0x19bc3ba8945091e)))) (q (q (q (w 0x2b9a22ac77311fe 0xb1c15f87f905a2 0x251448a8b270c9e 0x23fc33782fb0eea) (w 0x135c263885b0ee6 0x16bc1ff8461085e 0x203443e84550816 0x17944a2848f0946)) (q (w 0x15ac31d89470eea 0x102e15380d30002 0x364578850f1b49 0x220440687e30f5e) (w 0x102c12f826904e6 0xa9e3e58833054e 0xeaa205cb8b0cc9 0x1dcc47f866f0b5a))) (q (q (w 0xb0a0b0c16118e2 0x10cc29d43ab8992 0xa9c0b087ca88ab 0x34e42980d30002) (w 0x35140cd83ab0b11 0xa9e46188b082c3 0xeae27f8c1b02c2 0x584163864f10b5)) (q (w 0x19b42e382a709ae 0x58600080d309fe 0x40b082fb0af1 0x1fe20b0c775122a) (w 0x216c48a82a78dca 0x35846fb46298eea 0x133c6278f25090e 0x21f426b862890fb)))))))))) (q (q (q (q (q (w 0x4069816109fe 0x14320b0c80d02fe 0xeac2e3866d05f6 0x2cdc0d643ab85ba) (w 0x225428580db1082 0x13fc3fc82d10d7a 0x165c32787af04e6 0x216c49686eb122a)) (q (w 0x21f426b8d450352 0x1dcc45484ff1112 0x1dec464813b0eea 0x1b441178896835b) (w 0x1c6c18a83730ed2 0x37c01286cb0e0a 0x2d3c29d89ed087a 0xd0c1d581ad0cd2))) (q (q (w 0x1dcc464813b02c2 0x34c1e284b50ef6 0x5860bf856b0002 0x2afc6f58f29092d) (w 0x222439b8f1f090a 0x31c431d880d04be 0x34c27f8161035b 0x6b20b0c17f0ad6)) (q (w 0x13fc0b087971276 0x1f2c0bf856b01a6 0x3c6c301848282c3 0x13fc0b085b11a8a) (w 0x10ba0b0c00101a6 0xffc230839709ce 0x58442941ad8b5e 0x15ac00080d3035a)))) (q (q (q (w 0x203449c87f882c3 0x23fc33782fb0af2 0x31c440643158ee6 0x1d5218ac7cb062a) (w 0x2dac0118737025a 0x2b9c3f180b104ea 0xbec21c87f9154e 0x1dd44a28597164e)) (q (w 0x1dcc47f866f12c6 0x37ac3aa437390b6 0x97c55f84850e6e 0xc5444483730c76) (w 0x34c0d6816102fe 0x214c3e5856b0002 0xc566a28dd082c3 0x5841b9c5b1150e))) (q (q (w 0x75a0b0c00101a6 0x34c0b084e90b5a 0x35146bc40018002 0x2c9c4488bec81a7) (w 0xc6418d802c82c3 0x600088588757 0xea62f283a90a75 0x10e6289819f0059)) (q (w 0x26ac1c384e31159 0x24545e88aad06e2 0x1654577874d128a 0x26dc1b68be4887b) (w 0x38721b6c74d0f2a 0x138e0cd852b0a52 0x1602285c4e90901 0x4bc0e7450d9836))))) (q (q (q (w 0x160617082190336 0x397a314ccff0045 0x201a382c0010ac2 0x126238dc7f30dca) (w 0x1e4a3f9c00b00ba 0x22462b0887d9112 0x3aea491cb57100d 0x135c266493985c2)) (q (w 0x162c3a4878b0c96 0x22440bf848f1696 0x1c1427f80010ac2 0x16c42c049ef90b6) (w 0x27be4f788588b03 0x2162576c28f0f6d 0x14340bf47058e0a 0x18a401182b91e26))) (q (q (w 0x75a286cd450af2 0x16046a2850d0b5e 0x28d457887928a1b 0x1d1c247887c8af3) (w 0x1c142868000891f 0x1f8c14a85788a1b 0x1e4c59f8aa7101a 0xbec00085610ff2)) (w 0x143628689ef0cde 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,628948502250169395357303505023),(1,222655534088210),(12,229260523446379),(13,69827377897575),(18,222656339492894),(33,959373384130732181),(41,93696436745360302324047897),(72,27505866598602031528951835),(73,7017946483097062294205434597572642),(75,17614096474918247351157474233877225490),(91,11806208975238511067165),(105,8670969634171584471212),(107,210015244001311),(108,122060219531288),(112,129660762420795607546544150),(126,193141618117375920195154198553),(133,195720317820963),(137,10994736877532027912235),(154,11437553318590417281059),(155,38388006954237692876636231),(157,1612358492499599401),(163,8560329682881567023240),(176,68723839180841),(179,89463204128345290686382105),(180,792371088051650842042852253704),(181,869298094726373533),(189,128105722486932),(191,129758010237125),(200,15385584476995955048555),(203,8781713157803979694253),(214,8892389109851255054537),(216,11216124833512066236456),(217,11806407135271785529389),(220,128452353101016640017219620),(223,1058450378587398298),(233,6491123774564741343056225133461536),(235,1062977619929817301),(238,1720571878760570927),(240,11437481256048577101871),(273,594281343638898662748470952072),(280,9482711949504776200405),(301,8486367065098930667583),(320,9408843900718117511326),(338,948299853193923863732617363515),(339,1711470121371533377),(363,2804193363119000879132),(366,112163139592379),(373,13691789501),(376,1139547610761879745),(377,1153060608600146113),(390,1720444884227678255),(391,1765480878152605755),(393,115463853326510728799469599),(394,120410818838685),(412,1144019871287689398),(413,14429970591),(416,100616321048724),(422,959377232891216025),(423,106115691217044),(425,1153061707239121071),(435,1612417324895051814),(438,15348519832271620759655),(440,195721459048525),(441,1085497818096558293),(452,77076917067184301919101074),(455,1459212463790161989),(463,112162736734356),(468,1612358492499927119),(469,113262651236539),(480,945862965659049147835735859294),(483,13208364209365334958149),(485,2804103279580172009500),(488,129205636620437),(490,7933005284634569138334),(493,1878133001713328188),(498,1044949476249723016),(503,264946674347497482404600463388),(505,32342123319906909152313362),(507,32039412254177979615510556),(517,139104060408012),(521,114852565035841494197010497),(539,1148521271623344298),(540,71032620136622868194091179),(541,12175351037690066329669),(542,38388006940724694367002665),(554,1612349146651041871),(561,100616656683156),(566,3136320315491635994658),(582,11476992165),(583,15533275530878833565896),(584,96718677547956825762406441),(594,10201260117),(595,1117010368755073145),(601,14094177265705657655399),(606,12765570287955625025562),(609,96718677547953526690521113),(616,918838790138994836),(620,1720444884228071486),(625,1058466321573306541),(626,3431499767861028945948),(634,138553297944788),(636,1144046262788374758),(645,139102919499972),(646,63475789154765802548481352837180907647),(678,140203236450487),(694,74960485185578815330648212),(706,1076489516310028442),(712,13577312605488443662409),(715,27985420365),(723,13577366650333440778285),(732,140754468872365),(733,138554573168874),(734,4612194985665668546608),(736,72544293987532511945261228),(751,1612347497383321641),(757,1144028117624897718),(769,112161730027669),(770,4685981960308554997801),(773,9372026984762097385631),(785,1148557009912471767),(788,986400481130938538),(795,28253503538),(800,1139547610493231288),(849,213859441066002),(850,563016481458847800),(851,216058464321554),(852,167680623869980),(853,218257487577106),(854,13245014476742516326422),(855,224855362748446),(856,4612194985665668808784),(857,572015983461122086),(858,3481897),(859,3547457),(860,14362812599),(861,213310356422684),(862,216059135492124),(863,217708402933788),(864,220457316237342),(865,222656205258780),(866,28454830130),(867,213860246470686),(868,2878034374362090684444),(869,217708537167902),(870,3514715),(871,14056698240332883968026),(872,3505286745255513014302),(873,3252503),(875,3383643),(877,3219749),(878,3252517),(880,2548009),(881,3449129),(882,1711436584052072507),(883,3219755),(884,421968579764885573702909716409178833223698),(885,3416379),(886,3318085),(888,3416411),(889,140204444623080),(891,3449143),(893,3547447),(894,3383611),(895,27985068082),(896,3219787),(897,12175256455500821782597),(898,628948502250169395357303865471),(899,195720317870121),(904,11437274092115052650534),(905,3318091),(906,881445951957044213214049804316),(907,9445818464106941358256),(908,13909408017268712341533),(909,114855332425812646843613256),(910,3187019),(911,31132238202054700417024041),(912,68726657941564),(917,3023205),(918,3449173),(919,3449175),(920,136904701452472),(921,101166345371796),(923,117110337765523),(924,209465488687166),(925,995400533492850834),(926,14832402589),(927,106115422945444),(928,968378385838825619),(930,27985281060),(931,3449189),(932,3481957),(933,3023207),(935,197370860912702),(936,14295793821),(938,15771910290),(939,3416427),(941,3137899),(942,1135026967160651972),(943,13171484235866833428521),(946,3481969),(947,14362542201),(948,27716632626),(949,11437445232199628939305),(950,819747501359243321),(951,12617973923),(952,128658296414319),(955,7748509412865541889650607111790702),(956,1004420376862843026),(959,4058747614811979849778),(960,16644751512),(962,229256563884092),(963,7859249834636969795720),(968,3137905),(969,16644636824),(975,756688308402659385),(979,8634076146574323916986),(981,4685981960860928294960),(996,9334912792741924946078),(1010,1139540462862295213),(1017,999917327796682905),(1038,623992510446619157859797033084),(1044,1117010368755073144),(1086,136353737670852),(1087,14363033721),(1088,16644751572),(1089,14362935417),(1090,6715371514092491055158),(1091,864791195288543289),(1092,14295793817),(1093,14295793811),(1094,118210789040281),(1095,66525956866098),(1096,9150670556177534320809),(1097,126039814934830801755013188),(1098,215509513912350),(1099,31133049908326391303356434),(1100,14228717637),(1101,127008492937417),(1102,1720444884026351671),(1103,106115624296602),(1104,1148538865957069002),(1105,1148547112361484495),(1106,139104127639708),(1107,23892107372),(1108,3383607),(1109,3088695),(1110,107598382784731776127565842),(1111,15772172434),(1112,1925266),(1113,6288116494234704843226664334442552),(1114,1139541013624758459),(1115,139103053766828),(1116,136354341748934),(1117,93694961032856553415655449),(1118,1148544913539522743),(1119,25300926532),(1120,869298094726176922),(1121,999920078253678739),(1122,8117553784117240520858),(1123,1148548761293119647),(1124,3481959),(1125,2941239),(1126,623994323983120696274397462588),(1127,1148557009375445199),(1128,140201558532283),(1129,140754468577483),(1130,1004420374849577106),(1131,1148554810352320734),(1132,9445818463005819003055),(1133,3121515),(1134,1630371791967707210),(1135,132507192058014),(1136,1630365194897940522),(1137,131404995747998),(1138,130306155331784),(1139,195718774595620),(1140,3383655),(1141,127008023060630),(1142,140754468831425),(1143,140204713017537),(1144,136901479940246),(1145,136905372795073),(1146,1153060607727730907),(1147,76472380428947488454705298),(1148,1153058409375342775),(1149,66525017341988),(1150,1148538315932745878),(1151,3383679),(1152,128107333345477),(1153,16712007849),(1154,139104932602040),(1155,139101912703165),(1156,67103500542410880850542748),(1157,114856808354493030586097756),(1158,986406529182982294),(1159,140200686051478),(1160,1153061706769350815),(1161,140200686084250),(1162,3416445),(1163,139104395894977),(1164,1040453574143271062),(1165,1153061708514517182),(1166,120960574922947),(1167,1058466323385409690),(1168,136901949841558),(1169,954873085051215936),(1170,1724940787072729136),(1171,139100973129882),(1172,210564597424183),(1173,195721459277860),(1174,210015244378174),(1175,16711753897),(1176,25569468472),(1177,544992184458739750),(1178,25703686200),(1179,572023680512041015),(1180,102816686645417),(1181,3449209),(1182,139652943757487),(1183,120960574922953),(1184,140754200436937),(1185,139104396091548),(1186,3416421),(1187,572023680512278584),(1188,17181909185),(1189,17181909175),(1190,139104932995303),(1191,113262516822174),(1192,1153061707843354831),(1193,1153061707843297487),(1194,1148521271623344282),(1195,869297544769233046),(1196,4685981958111276548134),(1197,1612358493171146822),(1198,9371810785588751425694),(1199,9371950397727291424935),(1200,95119232762004),(1201,1720444883556876367),(1202,140754468700353),(1203,986392784549527699),(1204,208915598811228),(1205,1035941177416278213),(1206,140754468872405),(1207,995412628859224228),(1208,1711436585461358651),(1209,1612349146651091017),(1210,77682855991273379860054185),(1211,495455339551440964),(1212,16712007833),(1213,17181909145),(1214,1720444882952658999),(1215,1148554810352296158),(1216,3137917),(1217,4686036005156035461182),(1218,954867035053138066),(1219,27918278712),(1220,38387453335714659312222246),(1221,999917328669417622),(1222,70124486727690471777525896),(1223,959367886438342806),(1224,139101174431892),(1225,1153061707239137463),(1226,77380661380308926490812592),(1227,139104395944129),(1228,117110941900953),(1229,968387181864665239),(1230,869299193969500329),(1231,38388006954229444257472567),(1232,1153060609002741948),(1233,824250551969702036),(1234,14228742341),(1235,196271215050844),(1236,77077655076579184211435710),(1237,208915598762076),(1238,38387453349225458194333734),(1239,208915598762044),(1240,1612345296145539113),(1241,767549120891854861372280422425),(1242,195721458982985),(1243,1612358492768493606),(1244,136901815623844),(1245,122060220588191),(1246,11437274092115052650518),(1247,8633941017688607113279),(1248,28253716516),(1249,68727060791332),(1250,1612358492768493638),(1251,1148557009375559868),(1252,70730351788226115544826010),(1253,140754200363177),(1254,1121496923871953046),(1255,140754602934383),(1256,1720444884228071518),(1257,13577312605488510672937),(1258,936859236566106183),(1259,89464679908407982143356936),(1260,208919893876828),(1261,15705358483),(1262,1612349146650828835),(1263,7932924203346387214472),(1264,7932969247039242313864),(1265,3449191),(1266,77077507489113045598748862),(1267,4685896365526550503446),(1268,38386863053415099488682022),(1269,579420018169369053696044490802),(1270,1612349146650828841),(1271,5152356036069617315556859533320287),(1272,74961259993875254596665493),(1273,117110606168211),(1274,1612350796187099206),(1275,74962256302719313584382120),(1276,9187446923243293974664),(1277,563016480049299512),(1278,563016481123303480),(1279,8191322753160797675678),(1280,959367886438342792),(1281,563012083210747952),(1282,3121511),(1283,140754200436905),(1284,115461271246282647860666462),(1285,93699942342810496584310834),(1286,1139547059999432918),(1287,70730351788226115544768659),(1288,1711436585461702748),(1289,23892107332),(1290,1720444884026400827),(1291,195727835439212),(1292,4685981958111276613694),(1293,64079857598088279416283282),(1294,1148557009375518942),(1295,14899929159),(1296,14094141235261988659310),(1297,8670974137770540777659),(1298,117110606332051),(1299,14056698238133592277014),(1300,1058467972920991898),(1301,16712081601),(1302,140204444229816),(1303,13577312604387119996969),(1304,1148557009912447198),(1305,16644735063),(1306,16644751560),(1307,77078319276470424458477755),(1308,9371950397727291424942),(1309,1139543212782231701),(1310,128656686538949),(1311,9445881501855595815086),(1312,9445881501855595847854),(1313,139103053717676),(1314,140204444623017),(1315,70730388551099426396192927),(1316,122060220653727),(1317,1076488965346123938),(1318,1153060607526346938),(1319,1153061708514156719),(1320,9445881516149851144379),(1321,140204444623079),(1322,131957302050973),(1323,1040435979809480854),(1324,14094177263506634293307),(1325,115461271048122061541998702),(1326,11585127268431583174682),(1327,1040435979876753577),(1328,9408807852128748191895),(1329,1153058407294894249),(1330,10805797016),(1331,136902688047273),(1332,1148548761561784510),(1333,122060220735683),(1334,1873615651009814631),(1335,1058450378654703779),(1336,1720444883825385566),(1337,8191345281054807646380),(1338,8560226109437798326425),(1339,7416419872882147139734),(1340,855787295844130979),(1341,1049456375150223529),(1342,1139547610761666747),(1343,1058450378654703791),(1344,1711436585461702716),(1345,1067481766225600674),(1346,1058450378654703789),(1347,132507057873052),(1348,122608164495519),(1349,8744815157811736830106),(1350,7416419872882147139732),(1351,1080981571736109168),(1352,136904701313193),(1353,136901949841574),(1354,38387564232380471656824873),(1355,8670969634721742831774),(1356,107605171330660042675683368),(1357,136902151200932),(1358,9187383865151929393302),(1359,1153058407294771353),(1360,13208377722364716834889),(1361,1612415123858505815),(1362,108208232837426736717086790),(1363,1720444882952609847),(1364,1711499815500619836),(1365,14094177265709348806750),(1366,195721459228740),(1367,103366375317668),(1368,115461271264297046370148446),(1369,14094366441083625750655),(1370,9371810782839703068731),(1371,1004420376862851223),(1372,122606352302232),(1373,13135135722857952739382),(1374,990912327766794394),(1375,819747501359702073),(1376,117110941876381),(1377,96718677547955176495046704),(1378,118208372850834),(1379,1044957722989633672),(1380,140202699579566),(1381,968391030960472212),(1382,11437260581316170539046),(1383,139652608213087),(1384,4685896378171135549490),(1385,140754200043673),(1386,63144699026110621330755484294800957490),(1387,34155954726159423440871465),(1388,1139547610694770881),(1389,1153060608600088769),(1390,136905372803174),(1391,140754200355017),(1392,968387181260513431),(1393,140754199961753),(1394,1153058409979633848),(1395,38386272807148185243189276),(1396,11437553315291949621270),(1397,14363033800),(1398,1116994423755833368),(1399,13208440772759499759657),(1400,968378385838825625),(1401,968380035508920473),(1403,229254281846834),(1404,122060220588185),(1405,218259165700130),(1406,14429184023),(1407,14093884491596093153335),(1408,131956831412335),(1409,139102919499924),(1410,128657827389637),(1411,1153060608599883932),(1412,69823399110542519071654035),(1413,986406529183105182),(1414,1040449724912951449),(1415,9371810782839703584831),(1416,125736217911864370571698226),(1417,131407344656581),(1418,131957099847791),(1419,128651384184935),(1420,131957100691567),(1421,24092753970),(1422,68727060529188),(1423,8154289629232989634696),(1424,125736217911864370773033015),(1425,114912791191752),(1426,208915598368813),(1428,1139539913106489500),(1429,623996741687014832859635843196),(1430,9150548941394335334556),(1431,120960977551519),(1432,1058466322579734674),(1433,1925222),(1434,1058464122952671383),(1436,131949919068267),(1437,128106796474565),(1438,8855482102657811251336),(1439,1720444882952659003),(1440,1121523314298724505),(1441,7084378473507591471240),(1442,136905372541112),(1443,1400688209763508283),(1444,8744810636617775857818),(1445,13624737989),(1446,120960574906568),(1447,1612349146650714147),(1448,71032583252144118314819770),(1450,136905372786872),(1452,1603343596932210761),(1453,1715933587817988176),(1454,572019282264440900),(1455,9150548918851192651912),(1456,17114800321),(1457,1720444884026613839),(1458,14765695045),(1459,8486506694834220736662),(1460,1720444883556851791),(1461,959378883769458852),(1463,15503736978),(1464,1892498),(1465,100065961246871),(1466,1148544913002586302),(1467,1616854396015837232),(1468,37783101291024319775170601),(1469,14294949957),(1470,104466155413658),(1471,1067456478330593434),(1472,995398884292640925),(1473,20871528498),(1474,1035945575865442501),(1475,9445872493556225515707),(1476,24785377644572648355020822),(1477,16980213949),(1478,138554371817629),(1479,117110606332057),(1480,136903493386393),(1481,122608432717980),(1482,120960977592474),(1483,25569148978),(1484,3136257265096450080786),(1485,1148554809076883643),(1486,7084378472408079827080),(1487,1032509096264549511758678024247),(1488,140754199847065),(1489,7932964731344718602391),(1490,115463853326510728799469615),(1491,869295345141883030),(1492,1860056471401144375),(1493,1080995314088116392),(1494,544996034964021289),(1495,1148538865957027999),(1497,1720444880804896791),(1498,1751970081485447198),(1499,1121528811856863416),(1500,115457101651563058035015710),(1501,529902718903258803286920298632),(1502,579413671530262612657850040474),(1503,1148547110146531482),(1504,9372022455321329320094),(1505,1612349146651156559),(1506,1058450378587496602),(1507,77682892884760977926348992),(1508,7896071247043240837177),(1509,1148521271623278762),(1510,1711436583985127484),(1511,139100771614868),(1512,229253879095315),(1513,208922041360492),(1514,140204444549313),(1515,37782916652445147639250992),(1516,1035932928931324066),(1517,968380035307593881),(1518,1148550411768807614),(1519,1148547112294277310),(1520,1148557009375445182),(1522,1720444883825385534),(1523,1148536114761744543),(1524,1720444882751307807),(1525,117658147291287),(1526,208915598417965),(1527,7748766872050261587590893558546460),(1528,1121499672852316308),(1529,8154442768665032343698),(1530,121506840690840),(1531,102266259726501),(1532,851282594758877330),(1533,981897982089142466),(1534,1720444884026613847),(1535,15906439365),(1536,995399983804268701),(1537,115461049885357062149365854),(1538,633902377031177381451582865554),(1539,544997684500004920),(1540,14463967798669093511201),(1541,1153061708312879279),(1542,1153061707239137439),(1543,140754468823260),(1544,1153060609002799291),(1545,130306960498860),(1546,16711622793),(1547,16711999657),(1548,130305819607204),(1549,13691756731),(1550,112162736898212),(1551,954870333856481429),(1552,8486331036854419472534),(1553,886441843551989962457528729658),(1554,1630365194897940554),(1555,139100973129898),(1556,126458200178887),(1557,70126184003807081819349128),(1558,14765695129),(1559,64684320570944889677881480),(1560,26297162121900239830269977),(1561,13691846853),(1562,990912328102273171),(1563,14228750533),(1564,9371927892374544695446),(1565,14056711752231344865312),(1566,1711436585461571669),(1567,68727060791364),(1568,207272707530860),(1569,1711436585126027341),(1570,195721459228708),(1571,986391685037899923),(1572,139104395952321),(1573,126457663258823),(1574,69521056876091378421235864),(1575,1058467972988494019),(1576,1657386792527847503),(1578,1711436585125814331),(1579,911225422852338103480599773232),(1580,93696215424967663082061846),(1581,136904768413849),(1582,1711436583582310429),(1583,109411845445267746416468059),(1585,16712081577),(1586,1153060609002922204),(1587,126457461932231),(1588,38387564223372722646269993),(1589,572017632728301606),(1590,4685968447310448222249),(1591,1747458785142210588),(1592,206716306726953),(1593,94569275646117),(1594,12617973797),(1596,136905372786871),(1597,1720444882952658975),(1598,136905372541121),(1599,4685968447312394436646),(1600,1148524020133863590),(1601,14056671215985736597526),(1602,120960574890179),(1603,70125519893996631152410760),(1604,116561924366499),(1605,954864287280816280),(1606,140204712886465),(1607,17181909161),(1608,1153061708312879291),(1609,855785096552456355),(1610,117110606168217),(1611,139104060407995),(1613,117109331099801),(1614,118209782268057),(1615,1148520721666203814),(1616,11437553315291949621286),(1617,229253677801527),(1618,140200686051494),(1619,1153060607593291963),(1620,7084387463658375430199),(1621,1044948926493917320),(1622,131405465313438),(1623,70125113957525223174881433),(1624,70125113957525223174865049),(1625,1153061707239186583),(1626,8560244123836442230920),(1627,8855513644349823500479),(1628,1153061708111528111),(1629,1153061708111732943),(1630,1153061708111470767),(1631,5050889501158213557734320394002586),(1632,60755606814114671471345814),(1633,855785096552505513),(1634,122060220391577),(1635,1135029166586626245),(1636,16107839691),(1637,9298239999120672194769),(1638,119860995530845),(1639,102265051635863),(1640,1080966173539803194),(1641,138553297895597),(1642,8191340768108593004690),(1643,7084410014100092207255),(1644,563009333223899186),(1645,1053963822665654466),(1646,4058770141606545268804),(1647,4058770141606545367113),(1648,4685954936511566110761),(1649,4686035996358868475963),(1650,136901815509155),(1651,4058770141606411051078),(1652,4686036005156035239995),(1653,109414797284651491606233195),(1654,571994493996662073095202496662),(1655,14027415752),(1656,968380583385489559),(1657,1153061708514443471),(1658,96718677764131257546375213),(1659,10773362440047520178213),(1660,140201558532279),(1661,529899092125799959949621837977),(1662,122060220784841),(1664,1148544913472209071),(1665,963877533245440151),(1666,968378385771577491),(1667,1153060608600015004),(1668,1153060608600154331),(1669,71939794188730202729169068),(1670,14094393464882962882654),(1671,1121496923804844179),(1672,1148539963388158127),(1673,819742003801809045),(1674,8191322742713088147605),(1675,121508518387863),(1676,77077212341207866380173498),(1677,631421661544606689548570247354),(1678,9335052420823920246940),(1679,9187518994583979081924),(1680,106115489833113),(1681,130304477339796),(1682,9298154414233064259749),(1683,70730388686225010020884666),(1684,126456051343399),(1685,8634112146777865838632),(1686,1004412130525642903),(1687,71938096822548198619160739),(1688,130306423758996),(1689,77380661222659848177696918),(1690,1148540515224502446),(1691,140202699612334),(1692,130304745775252),(1693,1153060606519386260),(1694,76170481055981100928008345),(1695,7822239212209657339963),(1696,117108794171545),(1697,873799494122242194),(1698,121510733455532),(1699,9335137999664885350570),(1700,9408884439712907468966),(1701,1085494517682479270),(1702,4021732516828828614684),(1703,120960574496915),(1704,132507192090782),(1705,8634067138824910708922),(1706,626463553862685261213461602450),(1707,869297544769233062),(1708,74961259993876903864107172),(1709,7379562422875380580415),(1710,139101912670395),(1711,65893504672012992762839186),(1712,1058466321975730331),(1713,140754468872412),(1714,103366442426531),(1715,101166412488765),(1716,1139547610694721729),(1717,140754468831445),(1718,140204444623049),(1719,8633941001195530043449),(1720,864791194214801465),(1721,136902688039081),(1722,1139539911093215405),(1723,136901614297225),(1725,77682376290325531360313508),(1726,1148554810351902895),(1727,1040432681274646678),(1728,9335137999114189865113),(1729,9445881516148173267102),(1730,869297544701878422),(1731,626472924255425522336682967227),(1732,1148548761762881719),(1733,6936804528615503184020),(1734,631425591512845717163849801911),(1735,9408915964910835785879),(1736,1080961229026295973),(1737,64079267288767121828520082),(1738,15503474834),(1739,104465886994601),(1740,9408839389971127525534),(1741,127005875314838),(1742,37783101322573157069447209),(1743,77077839584549566758051999),(1744,633898146676441610717519790248),(1745,115461049714214774791553118),(1746,113262651236535),(1747,999917328065290387),(1748,127008022913175),(1749,127008023060663),(1750,113262516986039),(1751,140204713058517),(1752,1040449724778561682),(1753,130307832791211),(1754,58337459986447837458366600),(1755,1148531167496429742),(1756,14765695171),(1757,1148544913002537134),(1758,981888635099136155),(1759,846777896626626708),(1760,1139527816062509209),(1761,1148547113099706558),(1762,121509256896701),(1763,1053963273782206618),(1764,2974055),(1765,102815747006615),(1766,7822266256902535217298),(1767,14363033752),(1768,14765695133),(1769,1135019818925662394),(1770,139654084739197),(1771,76776124715054914449670331),(1772,9445818463006825767088),(1773,122608030015637),(1774,136901815509156),(1775,623994323983071168225315602500),(1776,117110941909145),(1777,864783495552507959),(1778,7637816842660053696670),(1779,140202431144134),(1780,106115490046116),(1781,7859231815839406907541),(1782,106663500800151),(1783,126456052383783),(1784,1080981572541087827),(1785,66527701794872),(1786,138554573111423),(1788,8855274894738653503546),(1789,1148531167496462510),(1790,129207314636955),(1791,13208949749344904855720),(1792,1117009818999595196),(1793,210023767326782),(1794,227066197557310),(1795,9372081033455854944440),(1796,5152356033651507408378877432889470),(1797,1720507014486941758),(1798,1693459025222631545),(1799,9445881504055223115934),(1800,14130777976444977340457),(1801,138554573144173),(1802,120960977461407),(1803,1135024767264555132),(1804,1135024767264325753),(1805,1157562009069781155),(1806,8080547705979137245346),(1807,869295344672063636),(1808,127008023036059),(1809,102265185853589),(1810,986394983572717723),(1811,8117553791814291906722),(1812,8080592745273945858196),(1813,990909028493410459),(1814,103365435662484),(1815,9298212981914779746415),(1816,968380584794800279),(1817,4686036005154961498171),(1818,140754199961769),(1819,117111008805013),(1820,999917328669270178),(1821,8191322743263917785246),(1822,136905372475575),(1823,111613651992722),(1824,112163139551380),(1825,1724948483452756038),(1826,112163139387540),(1827,8634067138823836876949),(1828,9187433415193459392658),(1829,1053962722549948575),(1830,8117553783566612283539),(1831,1616862092395864126),(1832,8707921659766834151599),(1833,120960574832802),(1834,120960574857378),(1835,8191345281055881379998),(1836,959377234770280594),(1837,1148554259388391636),(1838,139104932602009),(1839,14228717689),(1840,206716306726967),(1841,8670969634721742938274),(1842,8707723493685574607012),(1843,8191345281054606319778),(1844,1148540515224240286),(1845,71938096854073946102120617),(1846,1148549312391004318),(1847,927846539149631646),(1848,136902151209108),(1849,1080992568865448047),(1850,14020579443897663463516),(1851,5111761500859396944701738441474108),(1852,15385719596536962973764),(1853,196279737876572),(1854,626468390267088644108977742010),(1855,77379406785516041108062366),(1856,945862965659067162234245341278),(1857,1148554259388391624),(1858,873787398487720084),(1859,7084387493899240202298),(1860,837759701248860306),(1861,579425459848424579032898027676),(1862,11544101029),(1863,873803341943267476),(1864,115461049714214774791528542),(1865,77378373754336014912389295),(1866,139654890127590),(1867,963880283903557690),(1868,9298023806541174374463),(1869,990912328840593594),(1870,1860115304400543806),(1871,1148549312391266462),(1872,999919527222878402),(1874,10201260105),(1875,14362542153),(1876,42374031010737405033161024827045691565),(1877,990912328102264981),(1878,1058464123221196983),(1880,129206912041109),(1881,1116980128964075667),(1882,1058466322579832990),(1883,9298240003516906070080),(1884,11879686292),(1885,103366442459305),(1886,106663500767381),(1887,968382784556253333),(1888,9150643527433011765442),(1889,986394981894971547),(1890,9445854468162129977519),(1891,9408902456310104449197),(1892,5172598827662338803228567936540830),(1893,136901479956628),(1894,1121524414682923177),(1895,1040435979876753583),(1896,4685981958109330333737),(1897,623994323835375601401323315324),(1898,126452360929387),(1899,9372026984762365960366),(1900,122610245099694),(1901,9187316307309093937298),(1902,8228243272802927886523),(1903,15385719593235610288220),(1904,100063678767145),(1905,100066833408057),(1906,9298023806541174128732),(1907,767592344971126034494074978376),(1908,75264229323048209081565344),(1909,7527140881267734954138),(1910,14832697541),(1911,208922913775708),(1912,101166680973460),(1913,7822239234750920949799),(1914,75263454609335058303254674),(1915,108207347321653604620550230),(1916,8191340770308690239662),(1917,986401580642582683),(1918,1121502421362950292),(1919,8633923006041897058458),(1920,986399931912011934),(1921,9408830389920308936850),(1922,8154447286008555012244),(1924,120410819035308),(1925,9298158932676165722259),(1926,122060556427339),(1927,8191345281054673428652),(1928,959374485789884567),(1929,986405429537243293),(1930,589325654989379256912983703718),(1931,1139532216457994427),(1932,1153061708514418895),(1933,999919528095088794),(1934,14094393464882962882622),(1935,16644751556),(1936,873798943896707223),(1937,1720475121737383995),(1938,120960574849171),(1939,927847638459932822),(1940,968384434159239314)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438909 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e5a2bcc03f1161 0x42b0850d091e 0x2c5c335448f8e0a 0x19ac09b8e428a1b) (w 0x74a09bc8250bb6 0xf244e240b98172 0x1d1c4f18855155a 0x123c09b850d0f2e)) (q (w 0x12d4000856113de 0x397a09bc85b10a6 0x16b40bf85610a16 0x324c3a0800a83a7) (w 0x2247c27d0793 0x74e42c813703a6 0x3042286cb4d0999 0x14322c0c4e90462))) (q (q (w 0x1c1427480010ac2 0x39f42404001826e 0x13a400085810a1b 0x609b81d30e0a) (w 0x4de144812f0305 0x74e54385ed032d 0x28ec0608dc7090d 0x2684632865d1286)) (q (w 0x65415e458189d2 0x1c160bf842e8bdb 0x21724d0c1ed057d 0x4b46bd40018002) (w 0xe8429f49ef8332 0x2bd6691817e9477 0x2c8e3198b230b11 0x1e8c3d286e50f71)))) (q (q (q (w 0x314063823a8dcb 0x31e00d8856818b 0x36d2593c0011be9 0x37146f041438286) (w 0x351259bc889185a 0x2bd46a24b4d9272 0x2bd6616804b1112 0x21725a9cd231a89)) (q (w 0x34246074b27964e 0x143c289894e96af 0x2db657c8c9d15e2 0x13b445b8b8b1d75) (w 0x3aac0464bb1851e 0xb945c5810511a6 0x1974330851314aa 0x3c5d88b5711ea))) (q (q (w 0x1a7c2b28567051e 0x309a5d8cb270002 0x23fc78e877705f6 0x2abc0e08e0d0ee6) (w 0x22dc5c5812f0cbe 0x1dde5ab8e7309da 0xb945c588d31d15 0x23d432e866114aa)) (q (w 0x159c5d88b570eee 0x1dde59380010d3e 0x3c7a469cf0d1849 0x19845c58bb18856) (w 0x1ddc34f8a0d0cba 0x22da3bbcb270002 0x283614482ef1d76 0x18a604f8a8b0c51))))) (q (q (q (q (w 0x18a40208b311d55 0x19942d988a50b6a 0xa24095899105de 0xbbc11c4a8b941a) (w 0x42b382891516 0x2a545cb270eee 0x10ac1f183af13b6 0x4bc0958023084e)) (q (w 0x3c14482391663 0x2ec40114be394aa 0x29545f18239025e 0xbbc1448a0d0cca) (w 0x8e40be8b309763 0x199452a87670512 0xbbc5458bb1141a 0x42b285670eee))) (q (q (w 0x1b7a000c859164e 0x7140c1417d8e26 0x229c0c147778392 0x1e5c09981f90e8e) (w 0x163468686b30f56 0x2a2e0cd8c468d67 0x133c24c803517f1 0x2cc62588832964f)) (q (w 0x2ec641984b10f5d 0x229427788b50cc1 0x1c4e38986ee97c7 0x10ac2108eab090d) (w 0x198432e82e51716 0x442e4c5389d2 0x1fce28887f28003 0x22046f1851101b1)))) (q (q (q (w 0xf400540d98c76 0x3196153880c98c3 0x2a63bccf917b9 0x1c6c4154c9980ba) (w 0x33fe5ef8d348e37 0x2202271cc1b09c5 0x14ac00085290fe6 0x358426747f39762)) (q (w 0x35e6288867a9a13 0x19dc5a8888b0015 0x145c7644b518002 0x2d445ef8ea89af7) (w 0x2d46000852b02fe 0x2d4433d8f191af5 0x6b42f484e30902 0x43f9856b02fe))) (q (q (w 0x2d4418a802296a3 0xc563f9856b035a 0xc525a8c01d1e25 0xdcc3f9817f1122) (w 0x28a462343158fe6 0x239c41e4373814e 0x224671184868fe7 0x31da514c59510a9)) (q (w 0x22246f38d710766 0x5fc31d887d1e3e 0xc4036487d8c42 0x35ee76f877498ef) (w 0x434384d710fa 0x158406c487d862a 0x35ec06cce5f1662 0x434384d710fa)))))) (q (q (q (q (q (w 0x2032118c231062a 0x21542ca887d98aa 0x245442d8d7b8ff2 0x1a1c11880d90eea) (w 0x1d9a06cc3150002 0x18840bf82319112 0x220400080d90a22 0x36600080d90a22)) (q (w 0x383c6dac5111491 0x170a5eec51117ba 0x5fc215804b1a46 0x1d9a6e2c76704be) (w 0x245473a84d7185a 0x3645ee83150eea 0x37141184de38002 0x2f7418a8de30c76))) (q (q (w 0x8c642d800101b2 0x379c2888cb30931 0xccc33e4dc59102 0x41188dc49bc7) (w 0x16046e2423181b2 0x36600080d90462 0x22240978d15073d 0x15ac00088c71b12)) (q (w 0x36451a84e71a8a 0x397c310817f0c3a 0x133463384968463 0x8c42408e5e9beb) (w 0x2342118c62102fe 0x12626fbca6919fa 0x390e6c488c700d6 0x1ccc11e812d1a89)))) (q (q (q (w 0x390c78f4e7d890e 0x5fc444829d0e6e 0x158430e8d890c42 0x390c6fb88809c87) (w 0x430e80d90462 0x5fc76e84808463 0x37de00086770c42 0x1c742ba843b0aed)) (q (w 0x6d415e86bb0316 0x311420b82c70176 0x26ac55689af0b2a 0x14446fb8880882f) (w 0x8c606c80010462 0xe7a21dc5c71b11 0x10ac6a2871d8396 0x3c7c616804b02fe))) (q (q (w 0x8c406c8bdd0ece 0xcb46c140d98002 0x8c406c8dc4988b 0xc5442a40d98002) (w 0xc564e781908463 0x1a3c605c5f71815 0x145428b802d0002 0x3643478231062a)) (q (w 0x1a3c2c0885b0002 0x2bd2118c00101b2 0x1dd431d876704be 0x3643478bdd0462) (w 0x1a3c6e242318002 0x2164118800101b2 0x8c63b587ea81b3 0x220218ac5f70cf9))))) (q (q (q (q (w 0xb844f74af594d2 0x24543ab841693df 0x10ac2404417928a 0x224644884ce9b07) (w 0x133c24380ed1c45 0x37de20f84d49b8b 0x2a721c0e30059 0x26c2745c3311e16)) (q (w 0xe94465c76b1196 0x17dc19286809d47 0x8c611888628d03 0x1212431c17f0909) (w 0x218c0e5818307be 0x1a0c6c6835502b6 0x2a43508005042e 0x13542758d451c46))) (q (q (w 0xa42b285671146 0x100c00085fb0056 0x388e66988a290c7 0xac2c4852b0346) (w 0x218c20180010bf6 0x10b426641a381b2 0x3aa471185c49d53 0x420188630346)) (q (w 0x33ec3b341a381b2 0xd541ab8cfd10c7 0xa435086751b1a 0xf8c007876699f7) (w 0x1a0c22384511c47 0x159c0008cfb19fa 0x68c2dd817f0aca 0x3c4ea41a381b2)))) (q (q (q (w 0xc946da802c93ab 0xb403288ae99f7 0x14a467d8a690bfa 0xd5c4314cfb8932) (w 0xc9c33a8d8d06aa 0x14a41e148638d42 0x3fc046847f07c6 0x11943b38295001e)) (q (w 0x1a0c2fe802d09ce 0x2ebc2bd81d69d53 0x1a0c2fe802d1d52 0x85c1af41d799f6) (w 0x33ec43181d6975f 0x159c2b281a30d42 0xb20ebc00101b2 0x1a0a431c325064e))) (q (q (w 0xc943414cfb81da 0x1a840d18001005a 0xc9c3414ea981b2 0x36435080011d52) (w 0x333c1d789c89d53 0x14ea4e4c4991bce 0x2724429876713aa 0x192c232878913c6)) (q (w 0x384c26b84eb09ce 0x9c44885bb02fe 0x475485c70c0e 0x5fc0d185650ace) (w 0x216c06c81d70b76 0x4431868283af 0x328c3f447678d42 0xa247204df19be2))))))) (q (q (q (q (q (q (w 0x2b8657084989d57 0x3aa42fe8bb11102 0x3aa60d181d70002 0x278c29d89d51761) (w 0x215c469885493ab 0x1d643c4864b09ae 0x171c7098ccb13aa 0x15942b3876710a6)) (q (w 0x16ec0bf81d70346 0x81a0d1c0d91d52 0x68c42d41d78e26 0x167c16688128347) (w 0x81e325864f19a2 0x36d44718d1b0059 0x5fc711471383ea 0x17ec22384510b76))) (q (q (w 0x5fc78f47598e26 0xb407684d50af6 0x7d42b38759196e 0x68c33f867b0e26) (w 0x68e00080d90aca 0x1a0a2bdc7130cfd 0xecc6f347139b1a 0x1d9e2288d1a8eb3)) (q (w 0x234e01480270c0d 0x12624eacdd30811 0x2aba668c529166a 0x22dc32c8d1b825e) (w 0x19640978e649b1b 0x133c26a857d116e 0x14ac66b800b006a 0x2d5c294849914d2)))) (q (q (q (w 0x388e732833699af 0xf8a754c12f0d06 0x119461482390302 0x4bc0bf8ea90052) (w 0x22dc27686550cb2 0x102a754cb570002 0x3aa426683ff0afa 0x228c67c457d99ae)) (q (w 0x15f45ab8d8d0d06 0x40d180d90aca 0x335e344867a8afb 0x15f60d180010afa) (w 0xd1c0e880d5012d 0x1940164097868a 0x2204032c4990eaa 0x17ec0d184e90a56))) (q (q (w 0x356000857d0bfa 0x15f406a85830999 0x135206ac0d90ace 0xa400384010152) (w 0x15f66da8a688803 0x37926c6c3330d05 0x29543324db58052 0x12642be8ccf164e)) (q (w 0x19547114b27899e 0x22dc33d8a690afa 0x2abc27480011102 0x68c45b82f5025e) (w 0x3c7a2bec0d90ace 0x335c2be87a7164e 0x36406a81a30002 0x125c1d784088afb))))) (q (q (q (q (w 0x1e9e24c8ccf003e 0x13bc44087671391 0x68c00084e909da 0x36406a857d0aca) (w 0x1e9c72b88808347 0x68c26784cd089a 0x3542be88d30aca 0x13a444840d581b2)) (q (w 0x1f9c3b587ce8347 0x280a2bec85f1022 0x21620ffc1ff0baa 0xbf436740d581aa) (w 0x1b3e11482cd18aa 0x1d9e6278ec3099d 0x1e9e2668d1709a9 0x27261148b1b1361))) (q (q (w 0x3b9a47ac4e911e9 0x15745754b1b92e6 0x3543458bdd164f 0x1bec46e857c99af) (w 0x15f63a687530eae 0x1f5440b8ea30fd9 0x2c6a3a9c8031056 0x39d258dc6f713c6)) (q (w 0x2c6e3a98b1b0f12 0x165446e88db18a9 0x1fec42f8865101e 0x212c2be8ef69a2f) (w 0xfb468b8b1b0fee 0xcd419380ed09aa 0x335c6e284d7005a 0x171c2fb861902fe)))) (q (q (q (w 0x19fc5ee8f190cf6 0x3542af855d0d16 0x20dc2ed883e8afb 0x125c63387a68c33) (w 0x2f7669f87f49637 0x204266bc00700d5 0x1ff43e787e71196 0x18642ca8ce88ffb)) (q (w 0x20243fa8837107e 0x12844224d17907a 0x176c66e88409a7f 0xe2c42e8d3f0b2a) (w 0x288266ec8331042 0x2bbc4db87df0266 0xa340c8874d0f2a 0x20dc3e2883f0c32))) (q (q (w 0x28862be885c8c33 0x16542ed8a1f19cd 0x18645108ce790aa 0x157c2be855d19ba) (w 0x3542ae882101aa 0x356c5f2461990b6 0x1e0c47f8ce7104a 0x217468b8cdd1af6)) (q (w 0x288606a857d0aba 0x21040908af91899 0x1d1c4f188e712e6 0x20745f2827b0f2e) (w 0x21b44158e991c5e 0x186442e8d171442 0x3542be855f0aba 0x2f4c240461990a6)))))) (q (q (q (q (q (w 0x25dc3a68381122a 0x20762ca85db138a 0x20744a58a2b0ff9 0x2a4a3fec4970742) (w 0x26dc5f2813305f6 0x64440ec74d0f2a 0x25cc77b48e78bb6 0x176c0c888e70e9a)) (q (w 0x3542af86190ffa 0x215406a855d1042 0x1ff60c8874c8c33 0x216c2be861910b9) (w 0x12cc42a461990a6 0x217473a878311fe 0x15f4510848109ae 0x18840bf80d50d2e))) (q (q (w 0x125c42544b38c32 0x278c4e289730742 0x38bc40b8a150f2e 0x200c43d886d1056) (w 0x1a5c2be855d0966 0x12ce42980d50c32 0x3b2c61085291d79 0x12622bec27b0a56)) (q (w 0x3542ae86199636 0xe9423489c89057 0x1f2c42088330fc6 0x15744158aea92ef) (w 0x232c3d0482b81aa 0x2b4c75347a18f4a 0x186441080d50d2e 0x2eea465c0d50aba)))) (q (q (q (w 0x1e824dbc04b0526 0x20843e583a50952 0x542be89b71082 0x232c2af855d0ff2) (w 0x3542ae882b0c32 0x21a2259c8530966 0x31a3d0c01b11ce 0x1a344c9482b8966)) (q (w 0x27262be80d49197 0x1f143ef8b791011 0x1bd43b54a219072 0x1f443f48df11026) (w 0x18dc11487e29637 0x1f8266ec4691777 0x337445987c704c2 0x203462a87890dee))) (q (q (w 0x2d845108b1b0b3e 0x20ac06a885d1392 0x35476687f90966 0x21543fe8dfe9393) (w 0x1a34465867b0b8e 0x20343b88d9c9197 0x384c46588570f96 0x354415885d1392)) (q (w 0x1fe406a8ecd0966 0x19ec2fd88629057 0x216a465c68d0cfe 0x37e4402482b9056) (w 0x274c3a589ec9393 0x7dc75c822693db 0x160c2c38efd0672 0x1e9c03281591d7a))))) (q (q (q (q (w 0xecc24c857d0a56 0x15a406a8497075e 0x1a41ea8e0880cb 0x15a424b84990f42) (w 0xce6259806501aa 0x20e43e8843d0fd1 0x217221ec86910ea 0x19419c843d0036)) (q (w 0x20aa032c4b31056 0x35403285630c32 0x31e063885c80cb 0x1cca19cc5db19d1) (w 0x275470d443d9d7a 0x1a3431e843d0a56 0x1e9c1d983af1966 0x12cc2b48499092e))) (q (q (w 0x158c30c458381aa 0x160e06a85830f43 0x19642d882b00ca 0x1f443f48e1114b5) (w 0x2de4406482b90d2 0x35124eac7cb0fc6 0x288679280451de2 0x14a42b18ea10016)) (q (w 0x296e13d852b0afa 0x351434e812f16d5 0x15a4240894b09ce 0x2c6e52d85bb02fe) (w 0x9c19081571525 0xc844ff806c8643 0x139c34e8deb1842 0x1204242894b0e6e)))) (q (q (q (w 0x5fc58d8d731112 0xc8613d8a5b0b76 0xdfc67c87a71241 0x12c03649ff8802) (w 0x23c4549823d066a 0x27fc296811d0232 0x16ec4ed817f16a2 0x12cc190858314b6)) (q (w 0xc8606a827b00ca 0x121452dc0451161 0x22be4f988ae9637 0xe4c2e281cd0396) (w 0x2dae58d817f072e 0x21ba66ec4b30ad2 0x14ea673ce730b92 0x7e442b8ce716ee))) (q (q (w 0x1354532873b1dd2 0x11941f183a106f6 0xbac3b7800b0802 0x2d4470986430d3a) (w 0x120427388890022 0x16ec0bf8485008a 0x354259856919ba 0x6c4154a6580ca)) (q (w 0x2dde7048e731da6 0x33745bb828d14c9 0x19406a84b30642 0x2dde022875494cb) (w 0x19443c489e31bfd 0xf8a66ece131cee 0x345e20084651852 0x19fc33d8db5196d)))))))) (q (q (q (q (q (q (q (w 0x345c0058e1b1a7f 0x1145b08cdd058e 0x121400884d709ce 0x5fc5a888890902) (w 0x29942c18b6b0b76 0x19406a84b30ad2 0x11fc69145838642 0x5fc26683950b8a)) (q (w 0x1dda532cb4b1d42 0x2a25b5c76f023a 0x1ddc26a815b004e 0x2c5b58ebb06fe) (w 0x3514444801316d6 0xa445328a2116a2 0xc842c180d50ac6 0x299424084b300ca))) (q (q (w 0x12cc2c185630522 0x1712032c06501aa 0xa43054321885a 0x19603288528967) (w 0x1a442dc88b71ac5 0x182e13089e88b07 0x1f2c3f18ed11019 0x215c2be877790ba)) (q (w 0x354032858315b2 0x30640e588b693d3 0x1a4c510c965085a 0x215a532c27b05e2) (w 0x2b6606a80650b06 0x16344e9872b0a61 0x1634634472b90de 0x30662c689d296d7)))) (q (q (q (w 0x1e643b288550f96 0x1fe4406885d142a 0x2b642c18ce714ca 0x29964f480d500ca) (w 0x20ae43a8e731055 0xbc4349828d1441 0x299441587771443 0x354032858313d2)) (q (w 0x2bac3d080d49057 0x1e8606a882b0ac6 0x20ae3498a0d12c9 0x21023d0c7a110a5) (w 0x283641089e98942 0x197a532c0671841 0x13b445b8b8b0396 0x31a613d8c4c95b3))) (q (q (w 0x2b644bd8a211a7e 0x19fc65b844d099a 0x1a142c18b571462 0x337603280d50f42) (w 0x33744158aaf1a7d 0x13342768ad91716 0x160c5ab8cb7089a 0x354342867f1462)) (q (w 0x33e206ac7a100ca 0x229472347a18bf6 0x133c24080bf02fe 0x19406a84e90906) (w 0x1fe44bb882080cb 0x194146864681ab 0x25de032863e9057 0x203442a8ce10fc5))))) (q (q (q (q (w 0x191265bc85d0f96 0xa6c3224cdd80ca 0x36c23486d099c3 0x191268bc2ad0c6e) (w 0x8a43f18d3f84f6 0x1e0c2f386fd1a2e 0xbfc719843f0f12 0x20347728c65059a)) (q (w 0x216c41987f910ba 0x135c03284b510a6 0x13a68bc9770d2e 0x20aa6adc033017e) (w 0x2e7c37a482b8d2e 0xa443f187cb0ed6 0xb3442e880d04f6 0x214c42d87f9101a))) (q (q (w 0x3a5468b882b19ba 0x20ac03286f29057 0x27564ea8856973f 0xa4413d8b9f0ff2) (w 0x2e7e42d885319ba 0x2e7a323c68d0c8d 0x20ae032882b17aa 0x26ce11482631365)) (q (w 0x8ea5cfcdb50d05 0x1a1431f4cdd807a 0x3716348863e9a2f 0x16fa415c82b00ca) (w 0xdfc29644218842 0x1944bc8dce9bcb 0x33244d283ea9be3 0x126432287a7182a)))) (q (q (q (w 0x1944158df10c32 0x51419982229057 0xa5465849a59926 0x304e0e68c129963) (w 0x1c0a1bbc37717f5 0x18e42534703881a 0x2fee13a8990894f 0x2ad2340c68f0d01)) (q (w 0x10b42e04ab5853e 0xa0607a82808b83 0x4da673c53919cd 0x740e94137842e) (w 0x2db613c8b6c83a7 0x391a68cc5111a31 0x842684df188fe 0x37e618c8ec489a3))) (q (q (w 0x361a69dc0211a75 0x9c523465b8cb6 0x361e18c8e92948f 0x3a02057cd55015d) (w 0x18a40114d558cce 0x354e6a984808c53 0x339a0b5c2e302d5 0xa3c6e042e38c1a)) (q (w 0xbb61768d2099cf 0x291a32dc65b14f9 0x13a42864a4781ea 0x29960028a648a1b) (w 0x3662057c005015d 0x163c1524d2180d2 0x10fc21a8612854b 0x20cc2348840886b)))))) (q (q (q (q (q (w 0x203459f885c8c27 0x109e21384649b33 0x20da319c1c50c65 0x3a454e4dc18b92) (w 0x158c563852101e6 0x38265758a9d801e 0x2eda18ac68b0629 0x2ede6e78aeb0532)) (q (w 0x200a65cc3251971 0x239431749c99392 0x2cfc41648e58c6a 0x1bfc3ca84a1100e) (w 0x2740684e1188d2 0x388e59386449c37 0x3523a9c7531095 0xccc18a40d59ada))) (q (q (w 0x35472bc02d1c8f 0x20ac28b8515140e 0x2eec3cb40d58d16 0x2104234885d14b2) (w 0x9ec711446989fe 0x35641580d508d2 0x216c575892f13a9 0x21f62cf887c88d3)) (q (w 0x278c6cb857d06cd 0x2a4c099887d0f12 0x145401688570666 0x354234882b0a2e) (w 0xa44531446990b6 0x12844f5882114c7 0x1f8c42b8b570452 0x1a1471a49eb9082)))) (q (q (q (w 0x19844ed89849777 0x25ec6268ad91d96 0x27ac5dd8b5704f6 0x11a606a84690d0a) (w 0x373c1148a9d1c21 0x20cc23484ff0fc6 0x8a430549859056 0x20343f187cb1bde)) (q (w 0x20ac27f898510ba 0x373a305c83308d2 0x1bdc3b587c71c12 0x202c3f083c10f2e) (w 0x20ac27f860b109a 0xf0641980d508d2 0x217440682ff12b1 0x215c27f8a930266))) (q (q (w 0x11a4415893d1472 0x35641983c101aa 0xf0628a85171cad 0x35642980d50ff1) (w 0x216c5b08bb7018d 0x220406a88531442 0x6140f2815a818f 0x8a456840d58312)) (q (w 0x35f46fd867e83cb 0x6443ca44698d16 0x21364c089ae8c17 0x1a2c78c8d3508d1) (w 0x32fc12e44699afa 0x250c32f498184ae 0x304427684ef1aba 0xae42c449858d22))))) (q (q (q (q (w 0x228426a8cd30642 0x14545ef84030bf6 0x22862028ef88643 0x3a2a4f5c56319c1) (w 0x6fc01385171142 0x29c5df48a1814a 0xcc44504a9d9162 0x197478b865e95a3)) (q (w 0xb428b867e9777 0xe9e1d3853a9823 0xb265fcb7d0349 0x384654e8bdf1142) (w 0x3bfa3a5c74b13a5 0x388e60d8023013e 0x306a71ac5171d15 0x16cc3144e5787fe))) (q (q (w 0x2a314c8b7192e 0x18a617286291516 0x123409881c9188d 0x14ac3148e949517) (w 0x2d5a73bc0c70a52 0x2b440164b578d0a 0x2d5c1908a9d15a3 0xda190c0c71cee)) (q (w 0x373c5abc03d00b2 0x1f5463687ec9cef 0x3a06432881710f6 0xc82745c55f0c89) (w 0x395c26a4e9398c6 0x39da72bc0a706e6 0x2c9c3184e77814e 0xafc2228c13043e)))) (q (q (q (w 0xcfc0168e4d16fa 0x39dc6a88e57014e 0x31c749857d0eaa 0x1d5472b893d0642) (w 0xc842958469018e 0x123477a4321818e 0x3bfc1618021003a 0x19c673986708eab)) (q (w 0x2c9e429877710ad 0x3bfc7878e091ab5 0x377411d812f116e 0x14b406382e50522) (w 0x2dac3e54e098642 0x203473bc85710aa 0x2dac3e24e9390ba 0x202441c883f106e))) (q (q (w 0x309c17d8e929d33 0x27c724848d1d27 0xb944ed8e090eaa 0xb0a3aac321018e) (w 0x1d5474a4e09846e 0x8e408b8e928eab 0xb94672832104f6 0x33945938755018e)) (q (w 0x1d563aa80c705ca 0x3a52749c2e313d9 0x311c72447558eaa 0x295445b8ad90382) (w 0xb94342865f0cc2 0x1aae11686aa9d47 0x337c754c92f1041 0x214c42b88550b92))))))) (q (q (q (q (q (q (w 0xadc6f284d299bf 0x3a8c7098cde856f 0x337e19080c70eaa 0x20ca6f2c32d1925) (w 0x1ac442d4cdf99be 0x233442b847b0ee2 0xb1c60d842f08ae 0x362421b82c5098e)) (q (w 0xdfc1bc81f303d6 0x16ec709843d02ae 0x327c66f83211d46 0x1d54196892104f6) (w 0x9ec64f811d018e 0x1f2a23dc0c70eaa 0x1dc4358c7e313da 0x3a8c7098853101a))) (q (q (w 0x337c19080c70eaa 0x17244f6447b88f6 0x205c43687ed0faa 0x11ee23d8856919b) (w 0x1f7c3b0832d082d 0x1f142e489ed13a6 0x202441c8837107a 0x384c66f847b106a)) (q (w 0x31c25a87551d46 0x11ee63184178642 0x6427f879514e1 0x217442a885b11ce) (w 0x160c190885304f6 0x38bc7404755882e 0x32dc429483790f6 0x11ec190875511cf)))) (q (q (q (w 0xc8620b80c708d2 0x210220bc1210a69 0x196c65343218642 0x196e17d8c7e88f7) (w 0xc843aaca211d29 0xd840bc8d909443 0x1a3418e86471bf2 0x2a6c16c828d1442)) (q (w 0xc82063c321018e 0x126a063c0c7176e 0x2be4031850f1896 0xc864a7825882f3) (w 0x19646ae83ff1869 0x2a6e5f18bba9443 0x247c161843906e5 0x2a6c45880a71442))) (q (q (w 0x2bc42878dac86e7 0x3a5221ccaf9050e 0x13521b9c0c706e6 0x12641bd891f96e6) (w 0x29c44df4a21892e 0x19c6338825b0ce2 0x19645dbc1950585 0x1e5a5f1c8b7098e)) (q (w 0x13fc2c586711382 0x4bc45b8d1d192e 0x377400580470242 0x2174172876f1c5a) (w 0xa6c322856302f2 0x1f3a0bcc373018e 0x1f324e0c85f18da 0x2c9a60cc8611832))))) (q (q (q (q (w 0x5e606381790872 0x214c4e2ce4f1389 0x2c64982fb10aa 0x31fe24b83a106fa) (w 0x2172653c3291985 0xa146538ed918fe 0xaf263fc0c706e6 0x18fc3228659049e)) (q (w 0x337e24c85691bea 0x3c5415e81c5044d 0x47c66f83b31b5a 0x125c1be800b023a) (w 0x162c32b8cea99bf 0x7dc08f82b68caf 0x195c33282e7044e 0x215433587950eae))) (q (q (w 0x191424d8be304a2 0x13fc2b48c4b0c7e 0x31c76c83290a1e 0x7ac61342279ce6) (w 0x32d2128c32904aa 0x97215bc3e706f2 0x2b165628657823a 0x109c1f1842b186d)) (q (w 0x94415b863d1776 0x3b642878011044e 0x4846344227818e 0x21d43eb82e30e56) (w 0x125411388671032 0x337c76c8329158a 0xdcc27c80c718fe 0xa466d422782f2)))) (q (q (q (w 0x2dcc03584d5099e 0x215a128c4991442 0x1e5c4f1885312b6 0x217a171c85d0ce2) (w 0x1d9429d880f1832 0x19c43cb879913c6 0xe8417144f99ce6 0x13fc289806b0936)) (q (w 0x31c0bc822704a2 0x3a541b989db06e6 0x135466d84ce82f3 0x3ab2128cb73044f) (w 0x278c29d83a10a52 0x214c2e8866b0f2e 0x20ac27f885d10ae 0x2152171c0c702f2))) (q (q (w 0x217442988570d66 0xdfc26943738026 0x126c03183728ce3 0x1e5c4f1853b0742) (w 0x217473988531a1a 0xb8c063882b09fe 0xb8e6b9828502f2 0x299476581191b25)) (q (w 0xb8c5b6827b189a 0x168c23642e3818e 0x4fc3a385330a5e 0x25641c5879703ca) (w 0x1f8c4108a5905fe 0x214c419880d10ae 0x4fe0ae885d0ff2 0x215c4108b5910a9)))))) (q (q (q (q (q (w 0x1e5c3a383739066 0xb8c27f813e8717 0x32a209fc1791056 0x4fa0bcc24715d2) (w 0x108c232413f925e 0x2c9a123c3e907ce 0xaf209fc2e3027e 0x247a171c1eb03e2)) (q (w 0x1ace24b849918ce 0x126451083b304a1 0x96c3374251892e 0x329c76c472b9d22) (w 0x2a48fc499050a 0x28a432649599cae 0x1e0c47f872a9443 0x318c09f4a599442))) (q (q (w 0x1ebc257882094cb 0x12346ad8e08958b 0x10e413d8c4d1d96 0x14a463087328873) (w 0x10e414988e70a56 0x20ca593c0c714ca 0x2c9e5938be3958a 0x2c9c09f855d1a7d)) (q (w 0x26864d082c29833 0x34b401680370466 0x2c0538e570a26 0x27c4d04c698a56) (w 0x1c844374c7f9c92 0x11841f5838114b2 0x46463f82c71836 0x14b427f8513005a)))) (q (q (q (w 0x31a412889db106e 0xa4c15b83b3075e 0x26143228c19182a 0x2c9c2ae80c714ca) (w 0x157c6704837827e 0x4fc631857c94b3 0x35ec3f98820964f 0x1e5c3ca8747122a)) (q (w 0x1fcc601885c8fe7 0x313409086450aba 0x9ec6318b2716da 0x31c41b882b09fe) (w 0x1f2a09fc13f0b06 0x1fe440687e30ed6 0x2aac3cb86f70fe7 0x4fc532885d10a6))) (q (q (w 0x4fe41b882b09fe 0x84c41bc149030d 0xa1c1908af094cb 0x1a4c23d432180c6) (w 0x2c9e0ad818688f7 0x4fc5158755027d 0x12641dc8c98827f 0x1d562888de70d66)) (q (w 0x324c65380691c75 0x20ac1968285123e 0x247e063813f0a22 0x10e25b6cc4b1bcd) (w 0x4fc288882b123e 0x22844694439818e 0x228601488c70662 0x247e0638b6d027d))))) (q (q (q (q (w 0x1dbc26a82b513c9 0x1d5463383b90526 0x247c21c8de70d66 0x31c09f85111056) (w 0x1d5618e867e8873 0xfaa48fce0f0cfd 0x35cc64f80110c7a 0x23344394b6d8642)) (q (w 0x300e0c88854919b 0x14ee29d874d119a 0x274c60cc1910ec1 0x21843e6886510be) (w 0x1ac4f5853b101e 0x32b46638e1316da 0x2a745348f0b0b8e 0x332c450802d065e))) (q (q (w 0xecc65986850d16 0x10e46f384990742 0x4fc288882b1736 0x35c1a340c7818e) (w 0x1ec400d87b4827f 0x14ee6e485728873 0x1fea3e6c5690c7d 0x3c3c005482b9392)) (q (w 0x2726461819d032a 0x87c0dd81c50579 0x62e0c581f6838b 0x205c3ea8b6b10d9) (w 0x1ee23eac87b10e6 0x11241f044398872 0x2e6e1428ca696db 0xa6c6574c4d805a)))) (q (q (q (w 0xa1452f4c678ac6 0x2ce659c885c98d3 0x2dc263fcb1510b9 0x1332653c0c71186) (w 0x32a601580291e02 0x18fa657c58d10ad 0x2df445b4cdb8d3a 0x2c0538f0b1186)) (q (w 0x337e06385250a4e 0x2a42675c3bd092d 0x155c5754d0d852e 0x34b65b880c69a3b) (w 0x19b26c8c3b51a3d 0x18223adc5730eb6 0x37dc507460983ea 0x34b465380a7141f))) (q (q (w 0xb0a653c0c70a46 0x31fc3364d938332 0x216c325878311fe 0x19126e4ce1310ba) (w 0x34746fbc54f049a 0x2a0c53e833f1b4e 0xa466f8d5d188e 0x230c20f85230056)) (q (w 0x29c26a8449089a 0x31c29385250016 0x33c6234a7d994e 0x337e66984fd034a) (w 0x230c26a841f14fa 0x149c291800b014e 0x31c653802b0a4a 0x29c50788c294fb))))))))) (q (q (q (q (q (q (q (q (w 0x205c18287d4941f 0x20b23eac87b0fda 0x21d4437882d96b2 0x1d1c47f8d55107e) (w 0xb12437c7890f06 0x21bc3264ca7997e 0x9c65347d58faa 0x32fe4b3800a90df)) (q (w 0x259a6fcced703de 0x153c0058e0983d6 0x153a6fccdf9005a 0x18266fc894f0c12) (w 0x29c6538df7067d 0x182401584530016 0x148c293852514fa 0x8cc3224609818e))) (q (q (w 0x12544d08df7806e 0x2c0168521014e 0x149453e8609089e 0x1f52304c0c70a4e) (w 0xcfc65347d59c26 0x13fc17287d49bf3 0x155c2ac852314fa 0x37e44d082c7018e)) (q (w 0x2dc405385230a4e 0x31a3eac0c70c12 0x3412707c6091a3a 0x1f54707850f1cde) (w 0x29f4304854316e2 0x2a0c6234609818e 0xbec6e482f105be 0x29c7268ca709ae)))) (q (q (q (w 0x149453e893d0016 0x31c30485230a4e 0x23fc63f866a85bf 0x217442d8a210f06) (w 0xc644d0847b058e 0x143c5b880a7005a 0x148c53e84ff05be 0x4216fc609018e)) (q (w 0xadc24d864500fa 0x12546fb407d876e 0x153c4a78e0888f7 0x17cc49e89a108f6) (w 0x2dc40538df90056 0x1544291852714fa 0x154447982df018e 0x18c223dc0c705be))) (q (q (w 0x53410f8bbd1826 0x39342a78ca719a6 0x113c2228453014e 0x17ce290893d0016) (w 0x2dc401683291611 0x149453e85f30a1e 0x31c2a885230a4e 0x17ce23d82df130a)) (q (w 0x11ec2f9869711f1 0xb7e06382df0aa2 0xb7c05280f510dd 0x31c53e85270a46) (w 0x11ee212846485bf 0x337a2f9c32f1a01 0x17fc20183f91462 0x29c461802d09aa))))) (q (q (q (q (w 0x31c16f85f3000a 0x4121fcc0c716e2 0x36540634609818a 0x23e614987308fab) (w 0x153c1df893d9b9e 0x1804197896703d6 0x149c3ea8007005a 0xfe428a8511018e)) (q (w 0xfe42888d1d05be 0x21ba1dfc2df018e 0x149c05283f98662 0xefc28b83311b86) (w 0x10021dfc0c705be 0x1f5626a84cd0186 0x1cca4b3c40519a9 0x145c60649859436))) (q (q (w 0x1ab44d84a1b8d1a 0xe9409e826700aa 0x12142dd817e8d5b 0x385c4ea88529363) (w 0x1c8442a49d59d2e 0x306c265842f0702 0xaf416285bb058e 0x119c4ea8e171dba)) (q (w 0xf8c23d848093ab 0x2754123847b82fe 0x275661480110b76 0x2c76d8d450ce1) (w 0xa440c18119025e 0x306a338c013004e 0xb1426589cb0e0a 0x119c3388edd057a)))) (q (q (q (w 0x19fc2888c0513aa 0x276c62985bb16c2 0x7d465681e903de 0x30144ea8a63004e) (w 0x314c33f851116c2 0x7d465681ef13b6 0x2c0c4d841e9804e 0x11ec2b444678c7e)) (q (w 0x18fc5d08c290b76 0x314c23386430106 0x7d433f851103d2 0x8d47328d448107) (w 0x190c2338d530466 0x19f41978a4d0b76 0x2ffc0bf40838106 0x7d63a9886483d3))) (q (q (w 0x1bdc11ac7f310a5 0x7d426b8e750f12 0x23942af8d530b02 0x17dc6bc831503ce) (w 0x20c6b68a4f1c8e 0x145c19b408396c2 0x89a0fac8d70cfa 0x19e407684d506fe)) (q (w 0x2d840fa8c11066e 0x304218ac4690106 0xc5604183151b6e 0xc543038d350cf5) (w 0x14544bb40838106 0x27b43e143158106 0x2112233c8270fba 0x1d3223dcef70ffa)))))) (q (q (q (q (q (w 0x119e23389731806 0x11ea338c9c310c1 0x384c40688cd08ce 0x119c338886488cf) (w 0x14b44bd80110f0e 0x8940e781210232 0x24e20e7c8f50b76 0xae40e782258522)) (q (w 0x351418a832d056a 0x2c2c26684d509ae 0x238c2e38447089a 0x145478c867f0cf6) (w 0x2d8404180290056 0x73e5ff84808107 0x79c59185b11a8a 0x3c645b081f503da))) (q (q (w 0x20c6b685e90cfa 0x11a4041897f0782 0x2d2c5ff858883eb 0xf060fa87cc862b) (w 0xf8c60981cb12dd 0x131423285891852 0x1202223cd4509ce 0xcdc0f684471caa)) (q (w 0x18fc03285170cf2 0x7d45b08db50782 0x3a7a0fac0830a56 0x19fc33e8bdf0a2e) (w 0x14442bd867a8783 0x7d460a8642888f 0x7d622380830782 0x19ea1e0c5fb11a1)))) (q (q (q (w 0x2a6c70883c10502 0x39a20fac08303ea 0x39b433d4281866a 0xa0665e83350502) (w 0x32f41408cff0cfd 0x20e647808303ea 0x7d616687850de9 0x1f8c3fc87af1366)) (q (w 0x167c42b42819082 0x203442d82810783 0x111e345868516c2 0x1912233c0830a22) (w 0x2d4c149888902fe 0x11a6616804b0526 0x119a01fc03f0909 0x12a4410446788d2))) (q (q (w 0x111e223808288f7 0x8a417e8a27040d 0x126402887e30ff2 0xfaa2bdc64504be) (w 0x30fc1c08671982a 0x3324322857b1026 0x1e9c26784d710b6 0x111c24c861916e6)) (q (w 0x20c345868516c2 0x111e234846700ca 0x1ecc42284a91049 0x119c2e486b088cf) (w 0x208a233ce13151e 0x119c3d888430952 0x119e041868b0d0a 0x38d4016851512b1))))) (q (q (q (q (w 0x15ee54e852b0a52 0x111c041868508ce 0x2a8400c874c88cf 0x2a3c420882110aa) (w 0x20c34584670522 0x7a424046b190a6 0x8941488d450446 0x1ac454e852b02b6)) (q (w 0x1a2c5b0801308ce 0x1352111c4470106 0x119e28a84031bfa 0x88a358ca9d005a) (w 0x88e5b0880d08d2 0x285c382c4d71355 0x225a3a9c945122a 0x14fc11683030456))) (q (q (w 0x1d34124824b0bbe 0x15409e87530dea 0x1fa442388690fa2 0x1db470988610f6a) (w 0x1d4c3b089d28493 0x177e3de87e70b92 0x177c3e5877113d9 0x384c497824910a6)) (q (w 0x1a2c342857b08d2 0x203411184470106 0x11a4359422396c2 0x942124c2230a22) (w 0x2284358824908d2 0x1a2c34282230a22 0x1a1442d84470106 0xe2412a42238106)))) (q (q (q (w 0x1a0a124c27b11e2 0x7cc5ec8c2111aa 0x2d3426641f382ae 0xde45a88d3713fe) (w 0x2c1bf81f30292 0x9ec4ed8249023a 0x330c01641f38446 0x92628a85170cee)) (q (w 0x38420f9c46903e5 0x9240324389865a 0xe2434586450ad2 0x7cc11180830d0a) (w 0x91a041c22304f6 0x15f40f94249970a 0x20e11180831ae6 0x1864196837d13c9))) (q (q (w 0x20c28884970446 0x33e46908a9283e7 0x144424c81f319fa 0x2dba041c2230106) (w 0x389a0f9ccd51e02 0x149c2928c3309ce 0x3a6a111cb4b0106 0x2d2c1118c3309ce)) (q (w 0xe2639b8b708447 0x2b92223c5ef11ad 0x17fc5cf45df8d16 0x3b429282268d63) (w 0x6f416147378d06 0x36523c2c39f05c2 0x20c3d9c527008a 0x52c2a747bd890a))))))) (q (q (q (q (q (q (w 0x88e11187bc8fa3 0x333a3dec5230105 0x1e9c2048227003e 0x1f9e6e384808fbb) (w 0x19dc6ca80a71dba 0x149c11185570c7e 0xf823f4c7bd0106 0x2c23287f38762)) (q (w 0x283c72c848109ce 0xf9c23f80369027 0x27ac0b980a700de 0x14940aa8e670016) (w 0x17fc1da8d491b12 0x1fa42f988130052 0x35b439885270f7a 0x29e11180830aae))) (q (q (w 0x120427384650ce1 0xdc47c8ab682e7 0x37c424184c71a7e 0x2dbc2ab873102e6) (w 0x1cc428a81730726 0x20c2ab8d6d014e 0xe046ef46718446 0x35b4053873102e6)) (q (w 0x20c2ab863f0d0a 0x93434141738446 0x5cc2ff86b11a92 0x1cc42ab8b610ce2) (w 0x148c05380830446 0x144444d40a78106 0x20e0418223014e 0x165443b40a7946a)))) (q (q (q (w 0x149c781417390d6 0x3bac35042239186 0x139c27484c7032a 0xcbc76e46719a8a) (w 0x1fa602287848f7b 0x1a822c0c6870b01 0x3404409c67b064a 0x28f444848238c02)) (q (w 0x209e266802b004e 0xb2422c0290e6d 0x33ac016486181da 0xb4274822290cb) (w 0x17cc04188c7146e 0x283c5b842238a22 0x29c28882230bfe 0x208c27488268447))) (q (q (w 0x14444228083005a 0x88c053851119d6 0xeec3ee849890d3 0x14442ff83bb892e) (w 0x88e11180a710d2 0x2192434c0a3044d 0x17bc28885f3118e 0x7ca432c223014e)) (q (w 0xac1de86b11b4e 0x1a3c1dd81f38a22 0x219411185ef1af2 0x17bc42280a70a22) (w 0x148c05385110446 0xeee524802c8447 0x3a0a422cb870cc1 0x234415e48658106))))) (q (q (q (q (w 0x18c2466c02d033a 0x235610c81890396 0x88c4328df5014d 0x2396347867e91c7) (w 0x2df42fb85f51df5 0xc7447248f59b12 0x256626b8e7491cb 0x62610c812f0311)) (q (w 0x20c35088a1123d 0x23d619688f48433 0x247e42a89311355 0x23d461988890d65) (w 0x351443282230432 0x29c47184e709d2 0x66471c8d148433 0x134415e88a10c0e))) (q (q (w 0xc74472899914d2 0x88c60d8d110432 0x13a42738d4510ca 0x29c30c80a711c6) (w 0x1f4a10cc8650446 0x1fac11889b315da 0x1ace4698cfa8463 0x17242c7853b1541)) (q (w 0x16240dd86308a77 0x238e3448ada9143 0x13a40d18c4f1d41 0x35e453483250d42) (w 0x2a742fe80270106 0x20c51a88650432 0x13a42da87e48347 0x21940698a370fcb)))) (q (q (q (w 0x2b424b7c0830432 0x1f940d1896f0bf6 0x68e10c886501a6 0x29a3f2c9731081) (w 0x219411181a30c32 0x219411186188347 0x119c46886828447 0x86610c88650bd2)) (q (w 0x29a233cc4f1a11 0x29e0d182190446 0x16240228bf712c1 0xac20187d50016) (w 0xe4c28541a38a56 0x88e1cb850a8433 0x186661a88cd0015 0x86411184091aba))) (q (q (w 0x16ec28b8515014e 0x1f561cb8f088433 0x29c3328d5d05ce 0xb7430c42198432) (w 0x1a84292893f0812 0x145405380830cfa 0x186610c832f0a2e 0xcbc432c6a10cf9)) (q (w 0x30ba10cc0830432 0x29a1acc35906b6 0x2a3eac0210faa 0x145c16e88cd190a) (w 0x1f544ed80a70a2a 0x145401682190c32 0x34e210ccd530a2e 0x19f230cc40b1716)))))) (q (q (q (q (q (w 0x19c6041832f0ce2 0x1f5604185111e3d 0x97c31d88930ee9 0x37c4005812d047a) (w 0x29c3ea83810726 0x19c47098d4509ae 0x1a82449c21909d2 0xccc6cb867d1c3e)) (q (w 0x97c73c898692c3 0x2adc4448d3d0702 0x14022803712c2 0x135c28886711126) (w 0x86427484c709ce 0x145c28a802d0106 0x88c0e685be8433 0x88e274865d0cc2))) (q (q (w 0x3a24338cc1b1199 0x224e4ed800b0232 0x18ec12f8d3d0f01 0x135c76e8e790eea) (w 0xe5c582889309a6 0x18043ea83810726 0x19e428b85150a22 0x29c10c86730446)) (q (w 0x145c28a802d0106 0x16fa10cc08310b2 0x19e620582238c32 0x224e2b988db1551) (w 0x2df2466ccfd0f01 0x3c7a46dc331014a 0x27245e5496f9136 0x17b619785ec92e7)))) (q (q (q (w 0x29c0168cfd1e3d 0x17b446d80830432 0x236e2408d4505c2 0x133461688cd0811) (w 0xe4c10c808309d2 0x25de05388db072e 0x1334204844d146d 0x29c1cb83930106)) (q (w 0x351423f8e288813 0xe4c1cb89770812 0x102610c80a711b6 0x29da466c8cd1479) (w 0xdec11348db852a 0x37c4581437b8892 0x261e0518b7092ef 0x276c4698b1319a9))) (q (q (w 0x25ba4e1c7131363 0x25be04180a70432 0x1dbc01684010a59 0xd541a88325064e) (w 0x20c33d86830d42 0xdec24b8f1e86a3 0x234c4ed8cd50152 0x10245a8821906a2)) (q (w 0x2a64b780830a16 0x89c3ee886104b9 0x208c2ff85250a92 0x19e2200c0830e26) (w 0x8ea2ffcdf109d2 0xcdc33d82eb06aa 0x13344d48b131c96 0x352475581548cf3))))) (q (q (q (q (w 0x335401680050d62 0x1c4e26a8987014e 0xfa41a7816d02a9 0xdec34186b11a92) (w 0x13245898a3d0a4e 0x37c433c87131992 0x17fc41185bb02fe 0x100404180a7072e)) (q (w 0x5b605383970bfe 0x38fc5fc83550edd 0x1acc4ed83370cf6 0x133c41389a91626) (w 0x26c41a84337899a 0xe5c2ff833709d6 0x5b44e1816d014e 0x20c05483970bfe))) (q (q (w 0x2a62048219014e 0x17f40b6c8130d05 0xfc3c042198106 0xcde45880a8807f) (w 0xcda1a7cc131a71 0x386c45243519116 0x102c5c58d4f020e 0x41e02284e911c6)) (q (w 0x3514262834f032d 0x7340e589f28803 0x2740118197039b 0x353c55b80370996) (w 0x17f408389610802 0xcdc0028045005a 0x20c28885150a2e 0x29c1a883970152)))) (q (q (q (w 0x13a43b38106813b 0x7342e24107800a 0x2740838218832f 0xd441cb83370152) (w 0x68c6a241cd814e 0x68e0168a970bf6 0x28c5ab8eb3006d 0x15ec0cb81cd0346)) (q (w 0x27419b8045020e 0x29c0418351072e 0x22fc706409d8152 0x2a61098e6a8147) (w 0x41e141800f14c9 0x65e199814f04b9 0x53e199814f03ed 0x153a0d1c1eb0579))) (q (q (w 0x349a0e6c5ef0aa6 0xe5c1c9800b0ce2 0x84e28a8517014e 0x2e4c3bc83dd16bd) (w 0x39140a7817f0c62 0x83c0968193069e 0x37c410984eb1a8a 0x20c2fb800b0ce2)) (q (w 0x145c28a8511013a 0x29c3ea83970726 0x20c01f414f9a6e 0x36201fc14f0a22) (w 0x70431840d98aa6 0x54c2a781f7079e 0x29c2fb833313b6 0x84e04e8d45041e)))))))) (q (q (q (q (q (q (w 0x86642d89311ce9 0x1fac4d582291905 0x864435880110ee 0xf3c4ed81cd0266) (w 0x34f4318805104be 0x84c107834f006e 0x135c6a284c70f7a 0xb42fb80d9185a)) (q (w 0xfc1cb85150a2e 0x20c04e8581014e 0x3a6a0e6c14f008a 0x7343c04213986a) (w 0x18ba0e6c0830a22 0x734107834f0d1e 0x2c1402282131a8a 0x53c01685f7007e))) (q (q (w 0x27406c85150a2e 0x29a01fc083014e 0x2db20a7c78104a2 0x69421b41cd88be) (w 0x86647a814e8427 0x53a128c37b09a9 0x5346a44337807e 0x1006434802c86a3)) (q (w 0x170a204c8e50139 0x117c4ca862d0436 0x102e3478b13147a 0xfc26688cd0901) (w 0x132e04180a7185a 0xfc04182190139 0x86644484cb1a8a 0xcde0418889066d)))) (q (q (q (w 0x39f20e6c1cd19a9 0x1146a48351049a 0xcd401681cd13b6 0x2740538d8d0d06) (w 0xf844dd8c28839b 0xb419a867f0c3e 0x7342f785f70bea 0x20c04e80d9066e)) (q (w 0x73610c80a7007e 0xd3c10783dd0c61 0x13ac082802d010a 0xe4c3ee847f1a8a) (w 0x86472586828433 0x38a4041809d01b2 0x29c0e6839308fe 0xfc2658d4509ce))) (q (q (w 0xe4c23f8e29173e 0x351427380a7039a 0x205210cc03f0996 0x22cc31d88010462) (w 0x25643c486f71276 0x97c1e98b2b1a32 0x390c4c78085069a 0x17dc2fa84d50f4e)) (q (w 0x160410c85ef1626 0x11fc7148083013a 0x139c05381cd0726 0x53c01f84cb1a8a) (w 0xb20a7c03f0106 0x1a0c3188e4b08be 0x86604e80a71b1a 0x14b43d38cf90cad))))) (q (q (q (q (w 0x8642f78b130bea 0x38a40a7834f1d72 0x139c0e6839308fe 0x27406c84cb1a8a) (w 0x53e01f8083014e 0x1004721873b06c9 0x13546a2821b132a 0x1024175840b099a)) (q (w 0x1a3c0e68393072e 0x36401f814f0d02 0x2742c080a70106 0xd940408360807f) (w 0xfc0418ec08103 0x29c3ea83930a22 0x351426281d2829f 0xfc04e8d37029e))) (q (q (w 0x2a740138e2a829f 0x7360a784cf007e 0x125c24c83cf1e21 0x4844ec89f28433) (w 0x1dd44a289150a66 0x2d1c11843378c76 0xcdc4008849102a 0x34f41c08b2b04be)) (q (w 0xdc0378889069a 0x18c40058219008a 0x74c107852b0992 0x351454381050a52) (w 0x148c0e684d709d6 0x9c54e86811b1a 0xfc0d685e90b02 0x20c053809d01b2)))) (q (q (q (w 0x119c016406f829e 0xfc451806f029e 0x117c20188a0835b 0x35142758a87005a) (w 0x36403781ad0bd2 0xfc04180a7013a 0x20e078868280df 0x2c6b08045006e)) (q (w 0x14ac294814f00de 0xde04e803f0bd2 0x62a01fc55b0fa1 0xdc72d406f83f2) (w 0x29e01b8880813b 0x14440a7c93d15d5 0x27601b809d018e 0x1aea0c5c28110b5))) (q (q (w 0x32e20d6c6c705a6 0x148c06341cd8d12 0xd140d582a883a7 0x17b445b41ab8592) (w 0x2212107c2e512e6 0xdc519421984ca 0x2742f988528463 0x83e04e820e8503)) (q (w 0x6443a68a1f13e9 0x215c42a877110b6 0x17cc54e82311082 0x83e140809d041e) (w 0xcbc10785f715e9 0xebc3ee420f806e 0xdc72f8de70932 0x1f8c17e880c8463)))))) (q (q (q (q (q (w 0x8c405342818ff2 0x8c6107802b013a 0xaa601389670015 0x39843b988a91415) (w 0x20243ef822904ca 0x1eba164c0370fea 0xaa4258849900ba 0x29a417d82c90a56)) (q (w 0x7342fe8d8d014e 0x73604e820f0462 0x215440685950d9d 0x2b52154c85b0fc6) (w 0x7340b642c9859a 0x5b604e82310bfa 0x205c11482651415 0xbec3408d8d0fda))) (q (q (w 0x1dcc45485fd14d2 0x203411482c8866f 0x245437583370fc6 0x220453482fb0eea) (w 0x73404e8d8d0d02 0x1fe4118816d0bfa 0x20320e6c037041e 0x734107c7e31cc2)) (q (w 0x17f46c6816d0d02 0x125a0b6c09d0462 0x21620e6c4d506f6 0xaa43fc416d82da) (w 0xaa6113808f0463 0x14945188333064a 0x180404e8d01077e 0xac01b816d018e)))) (q (q (q (w 0xdc0b680c70a46 0xcde0a0853c82db 0xd3e10185930c21 0x1cca1a8c1bd0349) (w 0x175419b43658a4e 0x1a0c5e3867e866f 0x295c6828db086f7 0xf766c78d9f11fa)) (q (w 0x3c4076825111f9 0x100601b8e5e84a3 0xb401b8cc51761 0x102604e816d014e) (w 0x102405387590801 0x10062288496814f 0x89a0f9c02903e5 0x29c42c4409814a))) (q (q (w 0x102e6cf8be6814f 0x31c51885450c7d 0xdc053809d0d0a 0x25440b6802c88a3) (w 0x29c063809d0d0a 0x347c5754467806e 0x287472584d51992 0xdc0638a310bf2)) (q (w 0x19fc23380ed08a2 0x114604e80a70d0a 0x1142258c03715d5 0x19fc2fc846704a2) (w 0x31c04e86851462 0x3642228c037014e 0x12c40168cc71996 0x31c0b6809d0d16))))) (q (q (q (q (w 0x119e22880a7006e 0x5b404e89510059 0x13260538037018e 0x1a3423381f30059) (w 0xefc063816d0992 0x31a0b6c037014e 0x7ce01480370e6e 0x7ca233c73d1c91)) (q (w 0x1326053816d013a 0xaa4265c5570fe5 0x286c01483bf018e 0x332c66384b102da) (w 0x1a2c04e803708a2 0x33b411342a9814e 0xaa401484cb0fba 0x31c04e8cc71996))) (q (q (w 0x1a2c0b68037077e 0x19d42588451014e 0x15644e542a98992 0xaa456f84b08993) (w 0xaa60538037018e 0xefc118808f0399 0x5b415484511436 0xf7401b80a7013a)) (q (w 0x5b4154825103e6 0xdc05380c7013a 0xdc05380c70a46 0x2762fb8de2806f) (w 0x29e31d83db0ee9 0x28ba0b6c6010cf5 0x9cc3d241cd8826 0xcb433f41f38f82)))) (q (q (q (w 0x9462fe8d8c8463 0x142a154c2630f6d 0x1a7c1edc4e9108a 0x24a44e843dd806e) (w 0x21dc43687ed102e 0xdc1ee841390f6 0xf6c43943dd89fe 0xf6e01b869f07ba)) (q (w 0xf6c286841310e5 0x2dfa1edc4ff006e 0xf7626388b71826 0x2eec1ee82e50cc1) (w 0x21721eec0370d3e 0x5f41fa4451806e 0xdbc0c68431024e 0x6bc0b187f9081a))) (q (w 0x14c42b985750c1e 0x251c3a387570eca 0x1eac3cb87950f32 0x114455885cb16ba) (w 0x5f62c684ff096a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144050660432199899),(1,222655534088210),(12,229260523446379),(13,69827377897575),(18,222656339492894),(27,2089179),(31,8781690621113876734121),(33,959373384130732181),(41,93696436745360302324047897),(50,1049465171914481850),(55,8781505959233354866731),(62,75264192600710593008705704),(64,77378373754336014173937813),(65,1148548761762652311),(72,27505866598602031528951835),(73,7017946483097062294205434597572642),(75,29231214808626033813761762493379106538569716686866),(78,1153061708514123951),(81,7084369463007654019140),(83,8855491066420986871864),(84,72846562137745039782396073),(87,9335034398176925941915),(91,11806208975238511067165),(92,53175285961242823747539360430483111965),(98,12349350045),(99,136904634491092),(105,8670969634171584471212),(106,574473698252265855907775398024),(107,210015244001311),(108,1117025214377189577),(112,129660762420795607546544150),(126,193141618117375920195154198553),(131,72846340826355751168843929),(133,195720317820963),(137,10994736877532027912235),(154,11437553318590417281059),(155,869289847181066376),(157,1612358492499599401),(159,945882908765365463143800045599),(161,58337459986447837324140680),(163,8560329682881567023240),(167,136904701558996),(176,68723839180841),(179,89463204128345290686382105),(180,792371088051650842042852253704),(181,106115422937245),(182,1153061707843354799),(185,1135043461243666541),(188,767580859659038056000489144342),(189,128105722486932),(190,4868357728220481414905448742396011),(191,129758010237125),(196,8892375579808234807432),(197,76170222679954782145052737),(200,15385584476995955048555),(203,1148518522038804630),(209,855787295844196519),(213,6491148519160537985221788831162394),(214,309508586679025420711510655004),(216,11216124833512066236456),(217,11806407135271785529389),(220,128452353101016640017219620),(223,1058450378587398298),(226,7084405511049885106344),(230,7708226811039650114531746854215721),(231,130306893586632),(233,136904970035412),(235,12212032834112997130280),(238,1720571878760570927),(240,11437481256048577101871),(242,572008835225968695),(244,128107803115717),(249,7084306412612870471737),(250,1400688210837250107),(255,4612194981814492168239),(259,14020606465495427686492),(263,206721072414841),(265,631420149132809441467375648930),(268,819747499278868537),(273,76473413595262445197820052),(274,136901748433065),(275,8634076146023695663258),(280,1153061707239088311),(282,11438017259179817222312),(291,8855482103757322895496),(292,594281345040986337933551771784),(296,1148547112495407279),(301,8486367065098930667583),(320,105565600006207),(338,115759259423086409079734331),(339,1711470121371533377),(340,9150269673678358126647),(347,1044951675273003144),(356,7708093142835769205414487828946994),(363,2804193363119000879132),(366,112163139592379),(367,1144051209248342203),(369,103366643802279),(373,13691789501),(374,12953297049),(376,1139547610761879745),(377,1153060608600146113),(390,1720444884227678255),(391,1765480878152605755),(393,115463853326510728799469599),(394,1071985917353828522),(400,9187446935889221238937),(411,1612350795918270511),(412,38388006945230494225670203),(413,14429970591),(416,100616321048724),(422,959377232891216025),(423,13577312605488443564077),(424,1053937981793280162),(425,1153061707239121071),(428,636365864845329336806619160712),(434,127005942415508),(435,1612417324895051814),(438,15348519832271620759655),(440,195721459048525),(441,1603413424444440776),(443,119860593516741),(445,77078319276467674605420734),(452,127007888703656),(453,1725010614383444168),(455,1459212463790161989),(463,112162736734356),(467,1612349146651091011),(468,1612358492499927119),(469,113262651236539),(477,999917328602226862),(479,136903896236219),(480,16107151469),(483,13208364209365334958149),(484,7932973754488771240105),(485,2804103279580172009500),(488,129205636620437),(490,7933005284634569138334),(493,5030631863654859929388980347781244),(494,76473708756672376051597499),(498,1044949476249723016),(503,264946674347497482404600463388),(505,32342123319906909152313362),(507,32039412254177979615510556),(508,9408893422719886155930),(512,131406539448527),(516,70730351788226114873680031),(517,9408915964910835785887),(521,5152356036069358876465848222883934),(523,195724143591492),(528,1080994218401947820),(531,131957301846222),(538,13577312604388126744624),(539,1148521271623344298),(540,9298240003514221715480),(541,1148539963321016431),(542,873799494055248023),(547,1148554810352263390),(552,1794174),(554,1612349146651041871),(561,100616656683156),(563,9187473960785855938706),(564,136903896244377),(566,3136320315491635994658),(573,13422485529),(582,11476992165),(583,7932973756138441334953),(584,96718677547956825762406441),(594,10201260117),(595,117661167190137),(601,1144046262788341919),(606,12765570287955625025562),(609,96718677547953526690521113),(612,140754200354985),(616,104466155413652),(620,1720444884228071486),(625,1058466322647048365),(626,3431499767861028945948),(634,138553297944788),(636,4868357730335105457028974793965638),(645,139102919499972),(669,37783101309059610884784201),(678,140203236450487),(694,74960485185578815330648212),(700,129206911705237),(702,1121525515268055208),(705,139104932995291),(706,1076489516310028442),(712,13577312605488443662409),(715,27985420365),(723,13577366650333440778285),(732,140754468872365),(733,138554573168874),(734,4612194985665668546608),(736,8855504637149964837036),(751,1148554810352263352),(757,1144028117624897718),(758,1148521271623278765),(769,112161730027669),(770,4685981960308554997801),(772,105565465616542),(773,14131205879983705538667),(777,14363033683),(780,1139531665695416468),(785,1148557009912471767),(788,9335110967619009077410),(793,77380144857966262831521965),(795,28253503538),(800,1139547610493231288),(803,1148554809747972280),(813,7047228253789777281062),(832,1148550411030372527),(849,213859441066002),(850,563016481458847800),(851,216058464321554),(852,167680623869980),(853,1787965339641208866),(854,31133049917338539434254361),(855,224855362748446),(857,77077876491556762013655195),(858,3481897),(859,3547457),(860,14362812599),(861,213310356422684),(862,216059135492124),(863,217708402933788),(864,220457316237342),(865,222656205258780),(866,28454830130),(867,213860246470686),(868,2878034374362090684444),(869,217708537167902),(870,3514715),(872,3505286745255513014302),(873,3252503),(875,3383643),(877,3219749),(878,3252517),(880,2548009),(881,3449129),(882,114857250887196314448920600),(883,3219755),(884,421968579764885573702909716409178833223698),(885,3416379),(886,3318085),(888,3416411),(889,140204444623080),(891,3449143),(893,3547447),(894,3383611),(895,27985068082),(896,3219787),(897,1486237360290619461),(898,208922041360491),(899,195720317870121),(904,11437274092115052650534),(906,881445951957044213214049804316),(907,9445818464106941358256),(908,13909408017268712341533),(909,114857250923228412284469320),(910,1067465274423615636),(911,31132238202054700417024041),(912,68726657941564),(917,115461049885357061880930398),(918,3449173),(919,3449175),(920,136904701452472),(921,101166345371796),(924,209465488687166),(926,14832402589),(927,106115422945444),(928,968378385838825619),(930,27985281060),(931,3449189),(932,3481957),(933,13245271212161738743849),(935,197370860912702),(936,14295793821),(937,1878118150991347819),(938,1153061707239137467),(939,3416427),(941,4685968450062046019646),(942,1135026967160651972),(943,13171484235866833428521),(946,3481969),(948,27716632626),(949,11437445232199628939305),(950,819747501359243321),(951,12617973923),(952,128658296414319),(955,9371810780639740698727),(959,4058747614811979849778),(960,16644751512),(962,918837139931873428),(963,7859249834636969795720),(968,3137905),(969,16644636824),(975,756688308402659385),(976,1148549312391143607),(981,4685981960860928294960),(985,15503892629),(996,9334912792741924946078),(998,9445854494003337691304),(1010,1612406321725628489),(1011,1053963273782337690),(1012,7859231812540200861843),(1022,13245762164445647061099),(1038,15348812566247399841895),(1044,1117010368755073144),(1045,9372081028507381481530),(1046,107603769792480643291897941),(1051,70124486763723117825433736),(1062,210564866203708),(1073,140201558548671),(1074,77078319276470424458231998),(1079,8633932013240480686234),(1086,1711473419906588731),(1087,14363033721),(1088,16644751572),(1089,14362935417),(1091,864791195288543289),(1092,14295793817),(1094,118210789040281),(1095,66525956866098),(1096,67103500542409780936261790),(1097,594281945629611461525507751996),(1098,215509513912350),(1099,31133049908326391303356434),(1100,14228717637),(1101,127008492937417),(1102,1720444884026351671),(1103,106115624296602),(1106,139104127639708),(1107,23892107372),(1108,3383607),(1109,3088695),(1110,107598382784731776127565842),(1111,1058463023441084580),(1114,1139541013624758459),(1115,139103053766828),(1116,136354341748934),(1117,93694961032856553415655449),(1118,1148544913539522743),(1120,869298094726176922),(1121,999920078253678739),(1122,8117553784117240520858),(1123,1148548761293119647),(1124,3481959),(1125,1148554809949536449),(1127,1148557009375445199),(1128,140201558532283),(1129,1080995317913796767),(1130,596759038582046463027678879880),(1131,1148554810352320734),(1132,9445818463005819003055),(1133,7416460405278793474198),(1134,1630371791967707210),(1135,132507192058014),(1136,1630365194897940522),(1137,1148557008972718273),(1139,9371999958213980504232),(1140,3383655),(1141,127008023060630),(1142,140754468831425),(1143,140204713017537),(1144,136901479940246),(1145,136905372795073),(1147,76472380428947488454705298),(1148,136904701452441),(1149,66525017341988),(1151,3383679),(1152,128107333345477),(1153,16712007849),(1154,139104932602040),(1155,139101912703165),(1156,67103500542410880850542748),(1157,114856808354493030586097756),(1158,986406529182982294),(1159,140200686051478),(1160,1153061706769350815),(1161,140200686084250),(1162,3416445),(1163,139104395894977),(1164,1040453574143271062),(1165,1153061708514517182),(1166,120960574922947),(1167,1053911040402358328),(1168,136901949841558),(1169,954873085051215936),(1170,1724940787072729136),(1171,139100973129882),(1172,210564597424183),(1173,195721459277860),(1174,210015244378174),(1175,16711753897),(1177,544992184458739750),(1178,25703686200),(1179,572023680512041015),(1180,102816686645417),(1181,3449209),(1183,120960574922953),(1184,140754200436937),(1185,139104396091548),(1186,3416421),(1187,572023680512278584),(1188,17181909185),(1189,17181909175),(1190,139104932995303),(1191,113262516822174),(1192,1153061707843354831),(1193,1153061707843297487),(1194,1148521271623344282),(1195,869297544769233046),(1197,1612358493171146822),(1198,9371810785588751425694),(1199,9371950397727291424935),(1201,1720444883556876367),(1202,140754468700353),(1204,208915598811228),(1205,1035941177416278213),(1206,140754468872405),(1208,1711436585461358651),(1210,77682855991273379860054185),(1211,9335106464020656857274),(1212,16712007833),(1213,17181909145),(1214,1720444882952658999),(1215,1148554810352296158),(1216,616563659809352239834249511062),(1217,4686036005156035461182),(1218,7822248241954135670930),(1220,38387453335714659312222246),(1221,999917328669417622),(1222,70124486727690471777525896),(1224,139101174431892),(1225,1153061707239137463),(1227,139104395944129),(1228,117110941900953),(1229,968387181864665239),(1230,869299193969500329),(1231,38388006954229444257472567),(1232,103366643802266),(1233,824250551969702036),(1234,5172608730274814856774245351186568),(1235,196271215050844),(1237,208915598762076),(1238,38387453349225458194333734),(1239,208915598762044),(1241,11437373174605591011353),(1242,195721458982985),(1243,75263528436841001277137032),(1244,136901815623844),(1246,11437274092115052650518),(1247,8633941017688607113279),(1248,579425457818863836229674737719),(1250,572015983460925502),(1251,1148557009375559868),(1254,1121496923871953046),(1255,140754602934383),(1256,1720444884228071518),(1257,13577312605488510672937),(1259,89464679908407982143356936),(1262,1612349146650828835),(1263,7932924203346387214472),(1264,7932969247039242313864),(1265,3449191),(1267,4685896365526550503446),(1268,14361993289),(1269,136902687924377),(1271,9482711949502561231011),(1272,74961259993875254596665493),(1273,117110606168211),(1274,1612350796187099206),(1275,74962256302719313584382120),(1276,9187446923243293974664),(1277,563016480049299512),(1278,563016481123303480),(1280,959367886438342792),(1281,563012083210747952),(1282,3121511),(1283,140754200436905),(1284,115461271246282647860666462),(1286,14362935381),(1288,1711436585461702748),(1289,23892107332),(1290,1720444884026400827),(1291,195727835439212),(1292,4685981958111276613694),(1294,1148557009375518942),(1297,8670974137770540777659),(1298,117110606332051),(1300,15704498285),(1301,16712081601),(1302,140204444229816),(1303,13577312604387119996969),(1304,1148557009912447198),(1306,16644751560),(1308,9371950397727291424942),(1309,196825936879654),(1311,9445881501855595815086),(1312,9445881501855595847854),(1313,139103053717676),(1314,140204444623017),(1315,1053964920901877919),(1317,1076488965346123938),(1319,1153061708514156719),(1320,9445881516149851144379),(1321,140204444623079),(1322,131957302050973),(1323,1040435979809480854),(1324,136905372278937),(1325,15772328085),(1326,11585127268431583174682),(1327,1040435979876753577),(1328,9408807852128748191895),(1329,140754200109225),(1330,72846340749794557503545480),(1331,136902688047273),(1333,122060220735683),(1334,1873615651009814631),(1335,1058450378654703779),(1336,1720444883825385566),(1337,8191345281054807646380),(1338,8560226109437798326425),(1340,855787295844130979),(1341,1049456375150223529),(1343,1058450378654703791),(1344,1711436585461702716),(1346,1058450378654703789),(1347,132507057873052),(1348,122608164495519),(1349,8080516169785152913555),(1350,7416419872882147139732),(1352,136904701313193),(1353,136901949841574),(1354,38387564232380471656824873),(1356,107605171330660042675683368),(1359,1153058407294771353),(1361,1612415123858505815),(1362,108208232837426736717086790),(1363,1720444882952609847),(1365,14094177265709348806750),(1366,195721459228740),(1367,103366375317668),(1369,14094366441083625750655),(1370,1144019870682701883),(1372,122606352302232),(1373,13135135722857952739382),(1374,990912327766794394),(1375,819747501359702073),(1376,117110941876381),(1377,96718677547955176495046704),(1378,13423018069),(1379,1044957722989633672),(1380,140202699579566),(1381,968391030960472212),(1382,11437260581316170539046),(1383,139652608213087),(1385,140754200043673),(1387,34155954726159423440871465),(1388,1153060607660613797),(1389,1153060608600088769),(1390,136905372803174),(1391,140754200355017),(1392,999917328602087577),(1393,140754199961753),(1394,1153058409979633848),(1395,38386272807148185243189276),(1396,11437553315291949621270),(1397,14363033800),(1399,13208440772759499759657),(1400,968378385838825625),(1401,968380035508920473),(1403,229254281846834),(1404,122060220588185),(1405,218259165700130),(1406,14429184023),(1407,14093884491596093153335),(1408,131956831412335),(1410,128657827389637),(1411,1153060608599883932),(1413,986406529183105182),(1414,1040449724912951449),(1415,9371810782839703584831),(1416,125736217911864370571698226),(1418,131957099847791),(1419,128651384184935),(1420,131957100691567),(1421,15772328132),(1422,68727060529188),(1423,8154289629232989634696),(1424,125736217911864370773033015),(1425,5192893617573557370555400063418538),(1426,208915598368813),(1427,4706088536082561923127191480320136),(1428,1139539913106489500),(1429,623996741687014832859635843196),(1430,9150548941394335334556),(1431,120960977551519),(1432,14228070425),(1433,1925222),(1434,1058464122952671383),(1435,14295769241),(1436,139654083764331),(1437,128106796474565),(1438,8855482102657811251336),(1439,1720444882952659003),(1440,1121523314298724505),(1441,7084378473507591471240),(1442,136905372541112),(1444,8744810636617775857818),(1445,13624737989),(1447,1612349146650714147),(1448,120410819035293),(1450,136905372786872),(1452,1603343596932210761),(1453,1715933587817988176),(1454,572019282264440900),(1456,17114800321),(1457,1720444884026613839),(1458,14765695045),(1459,8486506694834220736662),(1460,1720444883556851791),(1461,4685981960308353646633),(1463,15503736978),(1464,1892498),(1465,100065961246871),(1466,1148544913002586302),(1467,129206911778965),(1468,37783101291024319775170601),(1469,14294949957),(1470,104466155413658),(1472,995398884292640925),(1473,20871528498),(1476,24785377644572648355020822),(1477,16980213949),(1478,138554371817629),(1479,117110606332057),(1480,136903493386393),(1482,120960977592474),(1483,25569148978),(1484,3136257265096450080786),(1485,1121499123834806441),(1486,7084378472408079827080),(1488,140754199847065),(1489,7932964731344718602391),(1490,115463853326510728799469615),(1491,869295345141883030),(1492,1860056471401144375),(1493,1080995314088116392),(1494,544996034964021289),(1495,58337681405931763935813792),(1496,14228324473),(1497,1720444880804896791),(1498,1751970081485447198),(1499,846779546028318874),(1500,115457101651563058035015710),(1503,1148547110146531482),(1504,9372022455321329320094),(1505,1612349146651156559),(1506,1058450378587496602),(1508,7896071247043240837177),(1510,1711436583985127484),(1511,139100771614868),(1512,229253879095315),(1513,208922041360492),(1514,140204444549313),(1515,37782916652445147639250992),(1517,968380035307593881),(1518,7822257256847622438975),(1520,1148557009375445182),(1521,14228717720),(1522,1720444883825385534),(1524,1720444882751307807),(1525,117658147291287),(1526,208915598417965),(1527,7748766872050261587590893558546460),(1528,1121499672852316308),(1529,8154442768665032343698),(1530,121506840690840),(1533,139101174423700),(1534,1720444884026613847),(1536,995399983804268701),(1539,544997684500004920),(1540,14463967798669093511201),(1541,1153061708514205871),(1542,1153061707239137439),(1543,140754468823260),(1545,15906611389),(1546,16711622793),(1547,16711999657),(1548,13614697045919838093419),(1549,13691756731),(1550,112162736898212),(1551,954870333856481429),(1552,8486331036854419472534),(1553,886441843551989962457528729658),(1554,1630365194897940554),(1555,139100973129898),(1556,126458200178887),(1557,70126184003807081819349128),(1558,14765695129),(1560,26297162121900239830269977),(1561,13691846853),(1562,990912328102273171),(1563,14228750533),(1564,9371927892374544695446),(1565,14056711752231344865312),(1566,1711436585461571669),(1567,68727060791364),(1568,207272707530860),(1569,1711436585126027341),(1570,9445881516147971907742),(1572,139104395952321),(1573,126457663258823),(1574,9187406393047214530718),(1575,1058467972988494019),(1576,1657386792527847503),(1578,1711436585125814331),(1579,911225422852338103480599773232),(1580,93696215424967663082061846),(1581,136904768413849),(1582,1711436583582310429),(1583,109411845445267746416468059),(1584,106663500783765),(1585,16712081577),(1586,1711473424000327772),(1587,9187383869000824176793),(1588,1121523313560445097),(1589,572017632728301606),(1590,4685968447310448222249),(1591,1747458785142210588),(1592,206716306726953),(1593,94569275646117),(1594,12617973797),(1595,963857191877664917),(1596,136905372786871),(1597,1720444882952658975),(1598,136905372541121),(1599,139654084771951),(1600,1148524020133863590),(1602,120960574890179),(1603,70125519893996631152410760),(1604,116561924366499),(1605,954864287280816280),(1606,140204712886465),(1607,17181909161),(1608,1153061708312879291),(1609,855785096552456355),(1610,117110606168217),(1611,139104060407995),(1612,968380583385440407),(1613,117109331099801),(1614,118209782268057),(1615,1148520721666203814),(1616,11437553315291949621286),(1617,229253677801527),(1618,140200686051494),(1619,8633932013241286017178),(1620,999920078253842627),(1621,1044948926493917320),(1623,16107020395),(1624,70125113998057619821199513),(1625,1153061707239186583),(1626,8560244123836442230920),(1627,9371999937322588373095),(1628,1153061708111552687),(1629,1153061708111732943),(1630,1153061708111470767),(1631,8080547707078648873122),(1632,60755606814114671471345814),(1634,122060220391577),(1636,16107839691),(1638,119860995530845),(1639,102265051635863),(1640,129207516192951),(1643,878301993499820183),(1644,563009333223899186),(1645,9372081033455855272128),(1646,103366442295443),(1648,136904768299161),(1649,4686035996358868475963),(1650,136901815509155),(1651,139102516486297),(1652,4686036005156035239995),(1655,14027415752),(1656,968380583385489559),(1657,1153061708514443471),(1658,96718677764131257546375213),(1659,10773362440047520178213),(1660,140201558532279),(1662,122060220784841),(1664,1148544913472209071),(1665,963877533245440151),(1667,1153060608600015004),(1669,71939794188730202729169068),(1670,136904701386921),(1671,1121496923804844179),(1673,819742003801809045),(1674,8191322742713088147605),(1675,140204713124072),(1677,103366375350441),(1681,130304477339796),(1682,9298154414233064259749),(1684,126456051343399),(1685,8634112146777865838632),(1686,136903896236178),(1687,71938096822548198619160739),(1688,130306423758996),(1689,77380661222659848177696918),(1693,140754468315284),(1695,16712007863),(1696,117108794171545),(1697,873799494122242194),(1698,121510733455532),(1699,9335137999664885350570),(1700,9408884439712907468966),(1701,1085494517682479270),(1702,4021732516828828614684),(1704,132507192090782),(1706,115461271264300344905031774),(1707,869297544769233062),(1708,74961259993876903864107172),(1709,116558635663509),(1710,139101912670395),(1711,65893504672012992762839186),(1713,140754468872412),(1714,103366442426531),(1715,101166412488765),(1716,1139547610694721729),(1717,140754468831445),(1718,140204444623049),(1719,8633941001195530043449),(1720,864791194214801465),(1721,136902688039081),(1722,1139539911093215405),(1723,136901614297225),(1725,1711496514147663997),(1726,1148554810351902895),(1727,1040432681274646678),(1728,9335137999114189865113),(1729,130306893586637),(1730,869297544701878422),(1731,9445602263834016809135),(1732,1148548761762881719),(1733,6936804528615503184020),(1737,846779545894019226),(1739,104465886994601),(1740,1720514708517929019),(1741,127005875314838),(1742,37783101322573157069447209),(1744,633898146676441610717519790248),(1745,115461049714214774791553118),(1746,113262651236535),(1748,127008022913175),(1749,127008023060663),(1750,113262516986039),(1751,140204713058517),(1752,1040449724778561682),(1753,130307832791211),(1754,932350688801276086),(1756,14765695171),(1757,1148544913002537134),(1758,981888635099136155),(1759,846777896626626708),(1760,8634031051746929598548),(1762,139104932995304),(1763,1053963273782206618),(1765,102815747006615),(1766,7822266256902535217298),(1767,14363033752),(1768,14765695133),(1769,1135019818925662394),(1770,139654084739197),(1771,76776124715054914449670331),(1772,9445818463006825767088),(1773,122608030015637),(1774,136901815509156),(1776,117110941909145),(1778,9408681751889541669027),(1780,106115490046116),(1781,7859231815839406907541),(1782,106663500800151),(1783,126456052383783),(1785,66527701794872),(1789,1148531167496462510),(1791,13208949749344904855720),(1792,1117009818999595196),(1793,210023767326782),(1794,227066197557310),(1795,9372081033455854944440),(1797,1720507014486941758),(1798,1693459025222631545),(1801,138554573144173),(1802,120960977461407),(1804,1135024767264325753),(1806,8080547705979137245346),(1807,869295344672063636),(1808,127008023036059),(1809,8634062626977201094818),(1810,986394983572717723),(1814,103365435662484),(1816,968380584794800279),(1817,4686036005154961498171),(1819,117111008805013),(1821,8191322743263917785246),(1822,136905372475575),(1824,112163139551380),(1826,112163139387540),(1827,1148554810351870127),(1828,9187433415193459392658),(1832,8707921659766834151599),(1833,120960574832802),(1838,139104932602009),(1839,14228717689),(1840,206716306726967),(1841,8670969634721742938274),(1842,8707723493685574607012),(1848,136902151209108),(1849,1080992568865448047),(1851,8855491090060889563198),(1853,196279737876572),(1855,77379406785516041108062366),(1858,873787398487720084),(1859,7084387493899240202298),(1861,136905372401833),(1862,11544101029),(1863,873803341943267476),(1865,628944266286871241502801453097),(1866,139654890127590),(1868,628946084140181152580701421630),(1870,1860115304400543806),(1871,1148549312391266462),(1872,999919527222878402),(1874,10201260105),(1875,14362542153),(1876,16711491656),(1877,112163139428500),(1878,1058464123221196983),(1880,129206912041109),(1882,1058466322579832990),(1883,9298240003516906070080),(1884,11879686292),(1885,103366442459305),(1886,106663500767381),(1887,968382784556253333),(1889,986394981894971547),(1891,9408902456310104449197),(1893,136901479956628),(1895,1040435979876753583),(1898,126452360929387),(1900,122610245099694),(1902,8228243272802927886523),(1904,100063678767145),(1905,100066833408057),(1910,14832697541),(1911,208922913775708),(1913,7822239234750920949799),(1919,8633923006041897058458),(1922,8154447286008555012244),(1933,999919528095088794),(1934,14094393464882962882622),(1936,873798943896707223),(1937,1720475121737383995),(1938,120960574849171),(1939,927847638459932822),(1940,968384434159239314)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438909 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20045ae847903c9 0x5f441d88790fd6 0xf7401b84ff10aa 0x13fc01b841307b6) (w 0x7440eb417d90ae 0x58c0d784310e06 0x14c461288e10c1e 0x1eac3a387570eca)) (q (w 0x251c3cb87950f32 0x172c4e88b5d0b1a 0xd0c27f84b510aa 0x21640be885708a2) (w 0x5f6659849682c7 0x307402681cb0045 0x1a4c32f41d18476 0x11ac42841d785de))) (q (q (w 0xa4c6a0808c83cb 0x1c038436f809a 0x5140c243c38786 0x61600580710256) (w 0x56c01580270785 0xbac6df80228787 0xf9c080842307b7 0xa540078a8d07d2)) (q (w 0x61c4a7835e87bb 0x103601580270422 0x61c1af825302b5 0x33343274253881a) (w 0x52c1088186881b 0xbac5d780228827 0xfa41f384230863 0x2c54683b1008e)))) (q (q (q (w 0x51c02c80f101fe 0x1662ad8295001e 0xed41ee804b056d 0x156c2098059005a) (w 0x94a02cc295001e 0xe441758023042e 0xecc65a41479d7a 0x4ac4c6802d030a)) (q (w 0x84441b42538012 0xeb41d7802d00e2 0x94c75e814707ce 0x12c01e804700ee) (w 0x1c602c8295001e 0x5241e1805d1e51 0x84465881870256 0xf7402c8295001e))) (q (q (w 0x3540978b2c828f 0x6141f5800500b6 0xb41d983ad0886 0xf74080892f028e) (w 0xa540078071151a 0x24bc440407180b2 0x1c407f8061069a 0x22043238e9480e3)) (q (w 0x4ac1778dcc828f 0x61e53d8070830b 0x3aaa000c0370001 0x12c2428c2d0852) (w 0x125a0c3c18704a7 0xb474a834d8a32 0x3af409583c38286 0x2a3402384310722))))) (q (q (q (q (w 0x1842b08295001e 0x2cdc038890100b2 0x4dc01143dd830e 0x350c004839102b6) (w 0x4ac0a144798056 0xb41ed83910016 0xf7403b810108f2 0x17402c8295001e)) (q (w 0xf760c3806100c6 0xf8c22e82eb0471 0x4ac0a1802d0766 0x1dc21844798016) (w 0xf6a218c295008e 0xa542188a8d0202 0x1d84307885687b7 0x5bc0fb85c70e8a))) (q (q (w 0x10c603b823d0242 0x1e244f1836710ad 0x60c099885b081a 0x2a341af82c7046e) (w 0x227c70981a70862 0x2ac01682110a52 0xf6c00f802108ba 0x241d783e308ae)) (q (w 0xa5400783dd08f2 0x18402e80010ac2 0x158c02c8187166e 0xc9428f41a780e2) (w 0x29ac1f18445005a 0x158c000800f06f2 0xebc030805900e2 0x40454643db830e)))) (q (q (q (w 0xf0a1eec295008e 0x2c23c812b1202 0x158414a800f07b6 0x61c59b806100ba) (w 0x69e0d3807100b2 0x13da1e1c3b30699 0x103632f83db885a 0x10c61778689191a)) (q (w 0xf8c09b83910045 0x4de015844502b6 0x184031800f0a3e 0x61400583af0862) (w 0x2cdc1ee81a700ba 0x1c42b18001030e 0x2c1d7849700b2 0x1741ee81a7030a))) (q (q (w 0x199202cc187166e 0x158422e8427084a 0x1c61c883e707c6 0x4bc10b8a7b1961) (w 0xbbc24e80710046 0x12c1ee81850016 0xa5402c8089007a 0x1a4c440415b801e)) (q (w 0x8441d782ef0102 0x2c07f83ad005a 0xf402583dd030a 0x236c00782950112) (w 0x319c440408180b2 0x8441d78081129e 0x236c07f83ad005a 0x12c1ee81850016)))))) (q (q (q (q (q (w 0x3c14a8089007a 0x1482040c15b00b2 0xeb40adc51d006e 0x10c428f4187875e) (w 0x156c2b181370002 0x4bc10b8cb111ee 0x2040c380710046 0xf7417781850016)) (q (w 0xa54044803d0096 0x16446d80ff001e 0x20624d815a80e3 0x4de09581430059) (w 0x16446d80ff0101 0xf40ad81371e52 0x3fc00782950112 0x2202040c05911b6))) (q (q (w 0x156c2b18e950a32 0x12c0408ac70ac2 0x16400782950112 0x12c440408180e2) (w 0x16400782950112 0xd746728b268287 0x158c6b98a9f06b2 0x3fc14a800f0286)) (q (w 0x50e015805911b6 0x8c09782171961 0x156c1da83e908ba 0x262c0a183dd001e) (w 0x12720a1c08100b2 0x11840a341859e52 0x30ac06a812f0046 0x2c1d8802d174e)))) (q (q (q (w 0x50c07f8137030a 0xf7402580710102 0x3c14a8089007a 0x12c53d805911b6) (w 0x3fc0a18137030a 0x22401e808111b6 0x1c602c800f052a 0x91c21181890045)) (q (w 0x35653d8c2b07ce 0xa542ad84130059 0x16446d80ff001e 0x61403880d50286) (w 0x3fc0408143026e 0xf7446d804b007a 0x16414a800f0112 0x1c6079815a80b3))) (q (q (w 0xd141a381fb01f9 0x20fc5ee8e988103 0x3f61cb848881ab 0x12c32c81379716) (w 0x304c6b541439722 0x6161ec8014828f 0x31ba0c3cccd10b5 0x1a5c56941a78b42)) (q (w 0x1c278839883f7 0x846689806b0906 0xa4079896b092d 0x126214ac211042f) (w 0x325c19e435996ce 0x13c4215802b1926 0x2cec1ba896b0016 0x324c0158a388723))))) (q (q (q (q (w 0x5fc64b800b0a3e 0x8a1d6c42b072a 0xeb45c583b19d76 0xe4424b8483009a) (w 0x15641ac806700d2 0x1a1434985630c7a 0x196475d4067991e 0xa5403383919486)) (q (w 0x323c31e856306b2 0xe4424040678ab2 0x339c647863d00ce 0x1ffc4ad87fa80cf) (w 0x85e10b8d12852b 0x126c24b80f30421 0x2aac57e81788423 0x1c2447f870d0dee))) (q (q (w 0x19e033890282f3 0xe46406897d0fc5 0x2b2c03580f3092d 0x10a41cc800706ea) (w 0x32021bac483090a 0xa468943ad8292 0xb8a1dac35912d6 0x62c29381551836)) (q (w 0xe5c30f85950a9e 0x32d41f483e710aa 0xe7a0aac85b0a46 0x11475c818b0262) (w 0x215400586310b2a 0x216c29185270a8e 0x11438e818a85c7 0xb8c005858b0b86)))) (q (q (q (w 0xf3c1cb85230a4e 0x1214214839902aa 0x149c00580450906 0x34fc60a82931b9e) (w 0x1914146880d1206 0x556292863f129a 0x2b320c5c2cd0ca1 0x2ad474342e3956a)) (q (w 0x3b45e043cf961e 0x21521eec2c3057a 0x108e4d584138a46 0x15444bc807d17c5) (w 0x14c0f086d0884f 0x38cc3c4843f0dee 0x2034131842319c6 0x53a029c7e30452))) (q (q (w 0x1145b7414f884e 0x53c0f0c5250906 0x2d2c61a442789ae 0x109a218cb711e4a) (w 0x2612213c5511206 0x1fe222bc7330062 0x20343f187af1366 0x11e6254884088bb)) (q (w 0x1e5448a86e50e36 0x199c3248acf1556 0x1f8c48a8b208963 0x109c2588c650ff2) (w 0x23cc1e7829304be 0x199c5aa827b0aa2 0x131e37b845c8963 0x1fe43d7878900a6))))))) (q (q (q (q (q (q (w 0x23cc25884b518ca 0x9ec14984270aa2 0x2a2c782405396aa 0x149c0058431008a) (w 0xb5435e44318a4a 0x4e44da88950102 0x142424c80510496 0x25f449684ff159e)) (q (w 0x1bdc47f86b702d2 0x1e0c3c787470dc6 0xc14211800d0f12 0x1f2c3d78821109e) (w 0x14c218880d0fc6 0x97c213855111e6 0x9ec333814f0526 0x2ea2006cb550522))) (q (q (w 0x108c44d878309fe 0x23cc40687e302aa 0x9ec00684270aa2 0x7427d400d96aa) (w 0x34379885c80a7 0x10a427d400d8aa2 0x11a44448c2d02ab 0xa2449c416986de)) (q (w 0xfc42ee85728847 0x26842bf8db2884f 0x306c1cf86030586 0x2bc407386088863) (w 0x2e8a258c29313f2 0x5a4044808d0d26 0x5a6149836f0096 0x32340eb8a5507b5)))) (q (q (q (w 0x1214214848283af 0x132e4ba864487b7 0x25ea286c29116a9 0x132c321416982d2) (w 0x9a409e8ca08997 0x144617a865e84d3 0x18c0ba81850939 0x5d64bc84b1193a)) (q (w 0x32ec01683271221 0x91a0c2c68d1972 0x155c44d8327958e 0x357c6134515876e) (w 0x1476349880c8a2f 0x309c161832b0155 0x14a40d2432b85ca 0x2c2468b9b0a43))) (q (q (w 0xf419581bd022e 0x11c11c8b8f077e 0xcae17282930476 0x145a29ec68510b9) (w 0xcfc15f451785ca 0x14822a2c0ab1342 0x1a141958545004e 0x45c00581bd0d26)) (q (w 0x2e3c1df80470a2e 0xa4c11d803d0472 0x10b4330432b85ca 0x6f4011832b0cbe) (w 0xefc023803d0a2e 0xa4c5c782390476 0x45c5f8403d85ca 0x290c0118467019a))))) (q (q (q (q (w 0x19842168bf30382 0x2fc2195c2e50cbe 0x34ea290c01d019a 0x2c1c0118b490066) (w 0x198421680050a42 0xb7a2a2c2e50cbe 0xcac01b854789d2 0xcae17286610a8a)) (q (w 0x6f4290804f17e1 0x239a233c467022e 0x8e4005827b0a4a 0x8940cd81bd0332) (w 0x151c5f984671486 0x1a14349803d05ca 0x3a4c43344678656 0x13e43f788750fae))) (q (q (w 0x91c24c83a109fe 0x30cc0158b710492 0x2945b9850b067e 0x1474008827b0c7a) (w 0x74461382c30a2e 0x742da81c1044a 0x1a4c01e82e50042 0x162c19586910d0a)) (q (w 0x22920e8c467192e 0x360c2df42259ba2 0xcac64b8691044a 0x3a320e8c1d108ce) (w 0x7421842258396 0xa441128e49003e 0x7442338c9705ca 0x29542bf82c28863)))) (q (q (q (w 0x10c411d804f1ab6 0xb942338c9703a2 0x13e1958691007a 0xac20385891ced) (w 0x1e141ee80a1067e 0x9ec01081cb037a 0x27cc11d8bf10522 0x373c0038005008a)) (q (w 0xcc2688bf083a3 0x13c00282e5124e 0x3c943148b0487bb 0xb7c2a388c3186a) (w 0x1c002832b0d0a 0x74442e4431809e 0xb9428e83dd05f6 0x13c3488693007a))) (q (q (w 0x74619586850862 0x8ea233ca430905 0xd461c44d184f6 0x123419f82c30056) (w 0x27cc033833b1d96 0x1a1434982e5008a 0xf7402784310656 0x7427b861889f3)) (q (w 0x141728bf10042 0x325a28ec431009e 0x148601081c109ee 0xb0c2908b331dfd) (w 0x13e428e8d5b0082 0x10c4002803d05ca 0x14820e8c1d1009e 0xb941618eff003a)))))) (q (q (q (q (q (w 0x8e40b789028a43 0x14e413d88f10afa 0xc40028d5b0a42 0x13c21881d10a3a) (w 0x12620b7c2e5007a 0x373c0b7833f1512 0x14746ad80311342 0x1a14349803d05ca)) (q (w 0xc61ee832b009e 0x92401ec02b067d 0x12143f483990142 0x9ec60a863d0042) (w 0x11427c823b17e2 0x74429c83dd0062 0x1a440278005000e 0xb9419586930d0a))) (q (q (w 0x13e14689048063 0x36d433e84530cfd 0x7466e0883882df 0x18c4ef80e91981) (w 0x1e0a074c00f15f2 0x290c64b42498dae 0x13ea195c2771272 0xf762428429019e)) (q (w 0xb227cc27915e1 0x146428d83b7007e 0x19146bb8ac68a3b 0x151609e89328a43) (w 0x134a2a3c4ab1095 0x7d417140998132 0xb8e216848083eb 0xa2456082eb0761)))) (q (q (q (w 0xb8e21582e28763 0x156e3dd826b0fdd 0x21622b9c31b0579 0x129c414457b9762) (w 0x66460d82ba894f 0x12ac42341998042 0xe4c1f042bb8f6a 0x6860d082c28957)) (q (w 0x31a062c0c50205 0x2b4c562410389d6 0x164e2fe8ac88b03 0x2a422caca550cbd) (w 0x3b419f45a18536 0xcf219fc2c3057a 0x120a2dac0290056 0x2f12024c049019e))) (q (q (w 0x10a424245c58652 0x17764a08ac48bab 0x19f452780f50059 0x2e0c56645f38cf6) (w 0xe1435e45f98452 0xa401e45ff8d4e 0x174c22a860e807b 0x32744af817488ab)) (q (w 0x1a720bac28715e2 0x174e32286430aba 0x882304c0cd1ce1 0x8861b1836903ce) (w 0x2a30cc45302b5 0x87c31840418082 0x18a619384968c3f 0x28fa317c047163d))))) (q (q (q (q (w 0x2c1a323ccbb197a 0x1a4c17782f30c12 0x165617b859485e7 0x145a206c40d0cc1) (w 0x2f3c1618033017e 0x1a34648460985ca 0x7960f2883e8ca3 0x235a32bc0f50cf9)) (q (w 0x17de016815b0bee 0x196633e80f50cf5 0x207c3d684af1061 0x19c656e8dc4895f) (w 0x121233acbdd107d 0x126c10880f31a26 0x1a444b64211892e 0x1a9e348897a8cf3))) (q (q (w 0x20ca358c6911295 0x19e425746cf8cf2 0x11ac6e2855d0b06 0x12be348897b0d9e) (w 0x160e35386910bb9 0x19d22eec2fd0bf1 0x1ab42fc882f0c46 0x1fd477982670452)) (q (w 0x206c3e287df0f52 0x12bc6e2855d0abe 0x1a444b680310b06 0x12be35886a70ce2) (w 0x298a1f7c3f107dd 0x32bc42a43f18a7a 0x160e2fd8e9e8a7b 0x1eea2fcc51919e5)))) (q (q (q (w 0x17444d644398872 0xba401a80aa8c47 0x34cc0f78437058a 0x19f422988d30c0e) (w 0x37ea01ac32d0462 0x5b633f895102da 0xba6285843112ed 0x1a4c4b244319a5a)) (q (w 0xe2e1c58d548a17 0x24844788e1512b9 0x305c22b4671806e 0xdc16f827b0ce2) (w 0x2dac3e14671800a 0x35233cc807104a 0x1f46e740d5958a 0x12bc06380d50aae))) (q (q (w 0x19c401b82e905be 0xba406384310a16 0x142e26c88548863 0xba40638c170861) (w 0x31c2ab807c8863 0x23e4063407d85d2 0x2d6433c467185d2 0x217233cc3cf105a)) (q (w 0xf3c3a188ff09b2 0x1a4433c88328d23 0x1684338885510ae 0x10c472e84af018e) (w 0x19c601b82e905be 0x150c0f886410679 0x16c12b82591c2a 0xb7c143803716e2)))))))) (q (q (q (q (q (q (q (w 0x10c417480c7006e 0x33745b8405b8ce2 0x22dc17480c705ea 0x2fd2218c29300b6) (w 0x39e1b4836101ce 0x241c320c1c7051a 0x13b445b82f10d26 0x2172178c43100b6)) (q (w 0x149c4c2438b8716 0xe2c13d81531a1e 0x13fc289850f005a 0x10c425780c7006e) (w 0xe2e03e82e905e2 0x356c00385b5044d 0x3b2c29389850e82 0x31c01b82df04f6))) (q (q (w 0xe2c17482f10862 0x10c416f80d48717 0xe2c03e803705e2 0x373a03ec4af05d2) (w 0x1f6174807d0862 0xbd403e812f1bb9 0x31a02dc05b116e 0x143c24b407d982e)) (q (w 0xb7e152889c81ab 0x2dc2174c8df0a9d 0x16c74a42f1944a 0x3b521c5cc17006e) (w 0x2c5c42e4431982e 0x12c5ce467190a6 0x371c1cb86028cf3 0x180e6a284810906)))) (q (q (q (w 0x295a1c5c38b0ad1 0x1a463a08db1092a 0xef434880f50641 0xc861438af9111a) (w 0x23ac02ec05d16e1 0x1a9e17b823a8d23 0x1ab633084f3160d 0xb9c45a8a430cb9)) (q (w 0x4540ac465d8d5a 0x1b3e02583408d63 0x5a600a8169136d 0x12c2372c6850f99) (w 0x348c52144b1802a 0x12c646828b1ad6 0x96408e8c208e07 0x3234216865e8e13))) (q (q (w 0x10b42e084f68e27 0x33456c81cb114a 0x170617789650cbe 0x13a402281bd0a2d) (w 0x2492022c0cd1486 0xd8a0fec30d03fa 0x2de4405430d85f6 0x212c42187f70f8e)) (q (w 0x99c3ed45178fc2 0x1c6e3b687a50f82 0x1c76146868d0441 0x94239bcac9092d) (w 0x946015802702b6 0x1b239dc58f1b39 0x14035406d800a 0x1600280aa80d7))))) (q (q (q (q (w 0x2a003c0070155 0xec00540338066 0x286050800a8077 0x53a005c09b0015) (w 0x284437409b8a1a 0x53e1c580008157 0xd21c5c0ef0d65 0x15bc4494035806e)) (q (w 0x5e612181788a1b 0x19f2040c26d0101 0x149c75e46b38d0a 0xa0c07447418a4a) (w 0x1d16183866c81d3 0x165c5f747598bb2 0x24bc00885148ecf 0x10fc0ea86c68ef3))) (q (q (w 0x1ab40a38c0e83ab 0x1b6078806c828f 0x95447880f11a05 0xd6c08247a584f6) (w 0x2241b78a0100be 0x2b8c0258b91002a 0x17e13d87310b42 0x22618180fb0695)) (q (w 0x1684082c8f902d1 0x18a468680108f4f 0xa1c39847a9876e 0x1eb62848c7a8f57) (w 0x2f0a087c10f024d 0x8fa3dac9630bca 0x3ac00347bd825a 0x3ac00247c79bda)))) (q (q (q (w 0x255c44f80eb8f8e 0x5ae0b58275062e 0x1f1e34785ef1921 0x1f362a9845f0c59) (w 0x2e723e8c21b0045 0x13e21b7c04b06de 0xe5c24247d59b4a 0x17602e849a8faf)) (q (w 0x38c23eec22b0dfd 0xf5c31847e18a4e 0x237c0f38a65007e 0x297c6bf80f1005a) (w 0xfe0a68d4b0aa6 0x1fa62aa814d0a9d 0x1a2c0b684450be5 0x2be4563802c8fe7))) (q (q (w 0x3c08389e101fe 0x35f42fc8a40820f 0x30ec32747f58d16 0x1ffe13c8b8e8fef) (w 0x12aa09fc309027d 0xa3c33c44ab875e 0x2b2467e8ae08cf3 0x157c00a836e9003)) (q (w 0xa1c71e8645168a 0xa1c52c8168850f 0x201c1498b44900f 0x14bc5bd864a900f) (w 0x2072404c945122a 0x38f43f148138032 0x1e463c88bfc9037 0x11c4618481d93a6)))))) (q (q (q (q (q (w 0x208e05f80ea903f 0x2b22412c8090f29 0x209e33d867d065e 0x175e2eb8507128d) (w 0x20a65088a0513e9 0x1eb43638bb516c5 0x20be05288c4905b 0x133c269844b0059)) (q (w 0x2272417c82f1342 0x20c63f1885d18fe 0x288a41bc0630e11 0x134c5ca802d1c2a) (w 0x14ac7318e250b8a 0x2a9444e82949073 0x1dec3b988c911fe 0x20e62948838852b))) (q (q (w 0x3b2a409c27b1025 0x155c3b8483b8f66 0x374c27d484390ae 0x12043a881211372) (w 0xdbe149836e908b 0x1d941e6c3cd145d 0x212e61f89ab0f16 0x1d1c3b283cd0a5d)) (q (w 0x21463c4878b079b 0x1f8c17d85431525 0x1f2c13680890696 0x1c3a430c0fb0ab2) (w 0x2254430870d079a 0x21444d782d30d7a 0x213c42584df09ba 0xf362ac87cb040a)))) (q (q (q (w 0x61c387c899187d 0x20341e687af06de 0x17342e7885b1042 0x384c4218559002a) (w 0xf3642a88571632 0x21541e68b611671 0xf3458a8450879b 0xf34342894a879b)) (q (w 0x71c073445198fe 0x197c320871c9087 0x1f240b78ab90cc2 0xac34280310b2a) (w 0x290c60988428c83 0x5a40eb816e8e3b 0x1a1402d80310c82 0x1a1432c8a3102b6))) (q (q (w 0xf342e38c7f0d66 0x75e2ab855908a2 0x25ec2ab821117c5 0x75c34284510a82) (w 0x75e58c83cd18fe 0x1912108c69d0c7e 0x75c32243cd851a 0x1b5404a84c088a3)) (q (w 0x31fa04ac6c107de 0x13060eb83ef9a2e 0x10a400885150731 0x2b2424184850296) (w 0x149c2a584971d7e 0x120c77684848a2b 0x153c1db8e370c83 0x171c29285270a2a))))) (q (q (q (q (w 0x31fc1498b1903ae 0x2c643bc83728a2b 0x384c73d85150526 0x130401b8515030e) (w 0x8ea228c45118fe 0x114475344c19c6e 0x145641081d718b6 0x5a232ccea51041)) (q (w 0x114432c8aeb0b42 0x11444208b190a2a 0x75c1f7885a8a2b 0x9742a5832687df) (w 0x152c29080708a97 0x1eac00884510d06 0x2c6428a85c703ae 0x3524126873080e3))) (q (q (w 0x1c41998335005a 0x336c28a8b1903ae 0xfbc1a1864903ae 0xd0c324821080e3) (w 0x131c3c4421187de 0x373a126c3431216 0x8b404a433588a2 0x2562388cf51176)) (q (w 0x13fc19383a10925 0x130c04a82fb0d06 0x1cbc36b86b70112 0x1e243c1878f0dee) (w 0x1734508847100aa 0x1f8c42787af0b9e 0xa7c01b85c710aa 0xfbc28a81d7049a)))) (q (q (q (w 0x193204ac857040a 0x1c343c48089035a 0x2243a9870a835b 0x4942ff40898b1e) (w 0x14c4116822b112a 0x1d1c31b80890a5e 0x25426e84df035a 0x1ebc2e785cd08e2)) (q (w 0x81442a87e3109e 0x1c6c108803710ae 0x384c008834300e2 0x23e41f78649066a) (w 0x1c63e585151632 0x31fc406868d15bd 0x1c628a8b1900e2 0x1c6038892f0a29))) (q (q (w 0x2102044c69d15bd 0xaf2038c07108a2 0x1e4430a40959b5a 0x75e6458456835b) (w 0x212108c42507c5 0x1654206424d87a6 0x3a54177869305e6 0xbce1e68557018e)) (q (w 0xcd62d489a706e1 0x4ec2f383070e9d 0x1a7456f8e948277 0x101474242f385e6) (w 0x26606780cb0132 0x38dc01183af0421 0x120424287510022 0xedc00042119112))))))) (q (q (q (q (q (q (w 0x2302183c3e307d6 0xb344fd4371814a 0x4bc5bb823c879b 0x11a4009818887a7) (w 0x135c4fe43ef8abe 0x109626f89fa880b 0x114604d869d0991 0x11a4242804902a9)) (q (w 0xa6c0258b8f185a 0x5561c087208093 0x193409082c71bb9 0xa6e3a187830a62) (w 0x192c16a85a90d85 0x137436144578c9e 0x1cfa22bc45709be 0x1a5c57244938512))) (q (q (w 0x5a4349894a8987 0x37a2263c01506de 0x25419f44c985de 0x28219fc0270052) (w 0xcc415f8a6f0a52 0x1f2c6f789d68a2b 0x8ea290c80d10ae 0x152e13b8d9b0e82)) (q (w 0x2b222cac22b0d55 0x173616c87551b0e 0x264c04ec09d1591 0x155c5a087a88b9f) (w 0x1a4e5868e5e8cb3 0x9f613e8da91afd 0x1aae613848d179d 0x2272360c6810059)))) (q (q (q (w 0x1643e546c38b8e 0xda40e382208dab 0x1b5677086d48daf 0xc6415e81e306bd) (w 0xbbc1768b2883c7 0x1cbe59b887e85db 0xbbc11086d70a21 0x13dc0108e8c8daf)) (q (w 0x19944c88239008e 0x16459b82ef0516 0xbbc11282388e7f 0x89639f80590516) (w 0x7dc31d85c70529 0x834728835e852b 0x22940f188b7098a 0xa2c0b18ed905da))) (q (q (w 0x58e4cb82ef0c92 0x22dc0968a6b18c1 0x1316177828b0472 0xbb426681cb0841) (w 0x58c11c84c50cca 0xbbc1458639008e 0xa2c4c889970e5e 0xebc3b78c6082c7)) (q (w 0xaf414a42ed864e 0x1ac41ab835d091a 0x8e401683a10b82 0x4176898b093a) (w 0x264403f807711d6 0xdc4cb816301fe 0xa2c31c82ef044a 0x1cbc3f186d500b2))))) (q (q (q (q (w 0x58e16c8d868003 0xedc0b189351411 0x217439786d50516 0x89600086390d32) (w 0x126c3fc805113cd 0x8940b1803710ba 0x1a643f186d50516 0x13fc01b80010c72)) (q (w 0x3a520b1c72f1db2 0x1cbc0008037076e 0x8963978163092e 0x268415e819d1c49) (w 0xebc1d9802d0632 0x1fc1f2429585b2 0x388c6c58e2508c2 0xaf40ca819f033a))) (q (q (w 0x16414583191342 0x3b6424b42ed85b2 0xbb607f829505da 0xd7624e80770475) (w 0xf9a210c0770935 0x1ec6678c99157a 0x1084120812d0936 0xa2c17584fd0046)) (q (w 0x126a1f3c101166e 0x11841f484c580f6 0xf9e06c82ed07ce 0x1c5c2e3894710b9) (w 0x13f611d803706b6 0xc1c20e84291211 0x13f427f849900f6 0x40436a828b08c2)))) (q (q (q (w 0x85431c80d905da 0x3fc39783b3005a 0x8e227ec28b1c82 0x17061758023025a) (w 0x14ac31886c31845 0x170423083070856 0x1dcc46488ff154a 0x1fc630863b0ef6)) (q (w 0xecc016821509fa 0xf9c1d083b7075e 0x3fc11280d905da 0x1b5402c828b0202) (w 0x18e401b872f0fc6 0xbc37f42258002 0x2ba4189843f0dd2 0x8a444e8aa70616))) (q (q (w 0x1fec2a287be805f 0x23fc4548aa5005e 0x1dd43bd87731192 0x1e424d42ed8c76) (w 0x1cc17683a107d2 0x18e406c80370916 0x10a4269430788c2 0xf9e00f8ccf083a)) (q (w 0xf84215c3a105d9 0x1cc183808707ce 0x1f8c36a80590516 0x36401b872f0916) (w 0x1cbc34884610c72 0xf842148a72860f 0xdc40f182951db2 0x364230830705b2)))))) (q (q (q (q (q (w 0x84397828b0c72 0x318464c808681b3 0xe841db82ec83c7 0x58c11082d9092e) (w 0x1cc01080d90d32 0x1f8c36a80590516 0x18e401b872f0916 0xa5206cc2250002)) (q (w 0xe841db82ed06e2 0x1f8c36a805900e6 0x88601b872f0916 0x1dca14ac0611219) (w 0xbec01b863b1c0a 0x13fc0b1821506be 0x35401686d5092e 0xbac3978221052a))) (q (q (w 0x356145822501b2 0x217434c830d0cdd 0x18ac1af40d98c72 0xbec701416386c6) (w 0x159a06cc0d902c6 0x8c02380d11c42 0xc941af8163041a 0x18e427f80d91592)) (q (w 0x23fc24b84f50516 0x1b5402c863b0ee6 0x354000872f166e 0xc94310869881a3) (w 0x4b41af83691cca 0x11c0168023041a 0x78c045808d00c2 0x3441d783b307b2)))) (q (q (q (w 0x4397828b0c72 0x6540ac81f681a3 0xecc176802d13de 0x18742a9848b0742) (w 0xb04075849a81b3 0x656210824082c7 0x8a455381e50dfd 0x7940b18c2283cb)) (q (w 0x112c0ca81bd0b12 0x3641ae84ff0a3e 0x1cc31083570c3a 0x4043f180590516) (w 0x23243ba80d501fe 0x18ec3b988ff0ef6 0x154c36a872f166e 0x72c6ec40d98436))) (q (q (w 0x58e1d9835d032a 0xb41ae83190855 0x3641b081630a3e 0xa2c03985530436) (w 0x122c3f186d500b2 0x36607f80d50e5e 0xd820b1c9f706b9 0xecc17d81950386)) (q (w 0x58c27f851f0cde 0x23fc06c885d0d32 0xa2c31c863b0ee6 0x439786d500b2) (w 0xf8a06cc0ff01aa 0x4b403d8c9906f2 0x27dc14581950936 0xc941b0868f08ca))))) (q (q (q (q (w 0x18e428c8ac9041a 0x40401180590516 0x58c1d986c0832b 0x8c06c8195092e) (w 0x18e4068810101fe 0x34639780590516 0xd7c1068bab0d05 0xe7423283eb00f6)) (q (w 0xecc0168681064a 0x125c6628a6b0932 0x36659b80590516 0xf840b1cc890261) (w 0x11c0438241092a 0x1a3c10684650046 0x164145836306be 0x2b241928519166e))) (q (q (w 0x126c03d8326832b 0x9040968e8480f7 0x79403f8c8683cb 0xebc24a85ed015a) (w 0xd84347846500f6 0x6540808023041a 0x1464564851b064a 0x1ee59b828b01b2)) (q (w 0xd7c02387d10d31 0x3fc07a808706c6 0x1fe145851f092a 0xd8c1af82150d31) (w 0x1264030802d0632 0x122c145807305da 0x4b412040878c72 0x8c24c80771932)))) (q (q (q (w 0xecc03f80870202 0x18e41d083b7075e 0x1f8c36a80590516 0x354068807b0002) (w 0x125c39740778e5e 0xb0c2f5407f80ee 0x70c0de80eb06be 0xa2c12080d5003a)) (q (w 0x1e41f0824102c6 0x18428f8ac7088a 0x1ec59b80590516 0x1dc39780d501a2) (w 0x1dc397849b00fe 0x147c2628ac680c3 0x1dc03f806101fe 0x35439780d100f6))) (q (q (w 0x1a3c2fc86c080c3 0x4c4145876e80ef 0x8e4030802100b2 0x27ec42d40618516) (w 0x35403082c7030e 0x659b86d50002 0x186292852719e1 0x1e61728b810819)) (q (w 0x95203dc0ef0c31 0x92a036c25900da 0x1b2202ac05504ce 0x24543cc8c5d0f5a) (w 0x1aea03fc74d1192 0x196a043c59d0b36 0x34612c82570266 0xffc0df80990045))))))))) (q (q (q (q (q (q (q (q (w 0x26605282bf16fa 0x3d476e80a50fcd 0x2cba014c0290812 0x3d40798edd0132) (w 0xb8419f40998052 0x2df418d80290336 0x29404c8f1b006e 0x26648f885a8053)) (q (w 0x135206ac5290051 0x366052802906fe 0x9c06c80f5194d 0x3540148009014a) (w 0x35609584928053 0x120a004c0090261 0x86c07340d989ae 0x39e4a186631486))) (q (q (w 0x56c01683530cfd 0x4061478dbe81ff 0x14a0b1c12b08c5 0x17d430f40538042) (w 0x174440e41958056 0x12ac0c08786837f 0x5f424c41e586fa 0x50e0a1897a82fb)) (q (w 0x3082106c4b30679 0x1e8410642159c62 0x85e10b8358841b 0x1a9a0eac1d50d75) (w 0x9c0ad40cd819a 0x83433f415b8056 0x8c44bf8cbd0cf6 0x3cc0778980841b)))) (q (q (q (w 0x86e1968e47188a 0x85e24082170905 0x120c1ac837907a1 0x1c63042218902) (w 0xcfc6ad80bf000a 0x8ec11c848d0586 0x167c1028bd6817f 0x7f62ec81fc844b)) (q (w 0x1d542e6807b0ca1 0x1ee146868d1226 0x33c09683970045 0x2e3c1a08733090a) (w 0x99e61686b90096 0xa3c14ac62f0cf1 0x284c11f42c1801e 0x27ec3ba82c7128a))) (q (q (w 0x48447d42eb8c76 0xbac42d8b8b047e 0x22040258381072e 0x220c000815d110e) (w 0x121426b86390f02 0x18e43c088810096 0x18e44408781185a 0x1e04441815d04ce)) (q (w 0x30b2133c6391102 0x3c1478059052a 0x220c13387cb052b 0x99e31c87811102) (w 0x21604280bd1d09 0x364a05ecc0710ad 0x290c2748d5d015e 0x27c41740af89e2))))) (q (q (q (q (w 0x1aaa175c4e91652 0x2b0402683b106aa 0xbb656d88a50b66 0x18241aa80451321) (w 0x375c521819b1aea 0x35a448b82eb05da 0xbae17788e315b6 0xbb61778d691c01)) (q (w 0xc1e41087e510a5 0x19fc33d85f510c5 0x12a440387ae861b 0x215441087211132) (w 0x210427f897f0aba 0x24bc5514319859a 0x1e246ce89e30f96 0xb34540858f0b92))) (q (q (w 0x1dfc754431b8a72 0x171c56b82290f96 0x2154106867b0fc6 0x203416684ff0636) (w 0x210401b884f08e2 0x203418c88570a72 0x8144e78a02841b 0x15442ac88570f96)) (q (w 0x834429431989fe 0x20343fc82cd0632 0x9844a587e2841b 0x156442b87cb044a) (w 0x217403282ff0aa2 0x1fe4166820d159e 0x1212106c80d09fe 0x155c1df81e90f66)))) (q (q (q (w 0xc640b68ace8633 0x1d2c6ff416d89fe 0x20a218cc8570f96 0x20841d2853b096e) (w 0x21542c783190ac6 0xcc42e380ff0bf6 0x213c33f867b0462 0x5b442984ff006e)) (q (w 0x5b474a884110ae 0x33bc319416d8c92 0x66c29485891c3a 0x34c2958d510b62) (w 0x204c65b431b8052 0x21741df831b10aa 0xd0642984ff159e 0x19ec19885f501fd))) (q (q (w 0x15742af83410cfe 0x13fc106816d0aa2 0x2d6c0c540ff901a 0x3fe07f863e82db) (w 0x138a106c4d71ddd 0x34e27f80d30042 0x13fc2ed860b17c9 0xefc06988550683)) (q (w 0x217440687e3060a 0x344294353806e 0x192401b869d06a6 0x110446a435381fe) (w 0x1c121aac4d51e36 0x3a7465483578f06 0x95c08e82fb1c4a 0xd545f589cd1afe)))))) (q (q (q (q (q (w 0x33846b98c4d0026 0x217427f855f050a 0xefc42a8029006e 0xd6669f835286ab) (w 0x1214384828718ed 0x18f4310817f0aa2 0x34c014835506b2 0x3fc32480370d3a)) (q (w 0x89a0bfc3bf06a6 0x2fac68184d5089a 0x1c22113c3bf0052 0x89c01488df04f6) (w 0x5fc1a9861d18b6 0xdc34e83bf01a6 0xd5627f80ff0c92 0xbec2668e9d06ad))) (q (q (w 0xa146268257089a 0x237c62d822706aa 0x21541a9817f0c3a 0x13fc1df802901a6) (w 0x217407f86490d3a 0xd0442e40d3806e 0x305c429417f806e 0x2f920bfc85502fe)) (q (w 0x2fc2113c853109a 0x6245a88e3705f2 0x5fc29585291d42 0x13fc6708d730026) (w 0x217406987f905fe 0xdc34e855f101a 0x1f414280ff0c92 0x192463c869c80fb)))) (q (q (q (w 0xb34113803701fe 0x217406987f905fe 0x15f20bfc80d006e 0x1f40bf885518f2) (w 0xdc07f86490d3a 0xbfc27f82c880fb 0x1dac37a89150dd6 0x1a743e5800d10a6)) (q (w 0x203442e80ff0c92 0x1f43f18229006e 0x33a203ec0d30ff2 0x217442a8a290862) (w 0x3b0c448417f806e 0x14ac6278f1b1d42 0x24bc1f78d4502fe 0x1fe440684ff0522))) (q (q (w 0xdc34e80c701a6 0x3403e80ff0c92 0x3fc32480370d3a 0x169c21d82f880fb) (w 0x24ac08786490352 0x1b2c3a387650dba 0x19340ff87890f16 0xa6c16380cb0ed2)) (q (w 0x167c0ae89b908c6 0xe140d78c5681a7 0x14bc4958a990706 0x1d9436e85950e4a) (w 0x1b2c36387470c6e 0x19340ff87890f16 0xb1c11c410f8b3e 0x215c06987e3021e))))) (q (q (q (q (w 0x210423885050a02 0x2b3c345880d09fe 0x57403e884f01fe 0x34e1488c1710a6) (w 0x192c36384dd0d75 0xb54474878b066e 0x43c3a1874905a6 0x140442b859f1256)) (q (w 0x203442084710a0a 0x213c07f8acf0d16 0x305c429815d00fa 0x2482087c0d30242) (w 0x1fe419689551046 0x5fe16382cd09a2 0x1f8c0bf8b1d10ad 0x20340698121021e))) (q (q (w 0x1f407f8acf0d16 0x43e06080ea81a7 0x24543ab8c5f0c95 0x21542c789d30ec2) (w 0x1f2c427880d00e2 0x2b3c345885701a6 0x1eba0c4c0ff00fa 0x4e418081af80aa)) (q (w 0x1aec3f186c71722 0x280c16382d302fe 0x1a2c42b880d040a 0x34c3e580ff159e) (w 0x141426f84dd199a 0x1f442788410a02 0x2e440ef81ae83ff 0x5fc35d87e30d8e)))) (q (q (q (w 0x2b3c40682c705a6 0x140428280d30f96 0x12220d7c07d109e 0xdbc2b481df87be) (w 0x1ebc02f804b0c8a 0x97c130826d0fc6 0x1a0c17d81af044a 0x137426f81ff0b8e)) (q (w 0x13fc26b8ccd1082 0x1a2c42b880d0dee 0x1f442780ff159e 0x1eba0ffc0d30f96) (w 0xf14136801506de 0x1bdc0d78715044a 0x28bc10284350e8e 0x274c2e3868305f6))) (q (q (w 0x7fc325878b0eca 0x1a2c42b859f101a 0x13fc06987cb01fe 0x6e20d7c07d159e) (w 0x1af40ed82d3024a 0x116c39287270d8e 0x274c0d788330942 0x1d945178205086a)) (q (w 0x1f2c0ff864b0f16 0x1a2c42b859f01a6 0x141440680ff159e 0x30fa092c07d109e) (w 0x1e2c3b28a2f0822 0x167c40681ff0c96 0x1f4567868b10ae 0x6be06987cb01fe))))))) (q (q (q (q (q (q (w 0x44c0dcc6e71129 0x1fe415782ad03b6 0x98405987e31b12 0x5c16a80b70692) (w 0x15bc28281af024a 0x1e3c35b87830dfa 0x1a0c17d8205086a 0x1e2c3b289d30b8e)) (q (w 0x203442781ff0c96 0x3fc34588570b3e 0x62427f80d30f96 0x5e420807d159e) (w 0x215a059c1671041 0x3fc567868b12d2 0x44e00b878900fa 0xbec02a86e10165))) (q (q (w 0x1a0c36381390f5e 0x1aec3f181690eda 0x171c1e282d302fe 0x167c4e981cd0c9a) (w 0x137426f85050a02 0x1e240898ccd1082 0x215c10280170ec6 0x213c34580d30f96)) (q (w 0x203407f807d159e 0x3064308401789fe 0x215c27f885500e2 0x215403882de80ab) (w 0xb1c286407d90ae 0x3942c8835f07ea 0x11a43988d031042 0xa343338acf096a)))) (q (q (q (w 0xdac42b8c51002e 0x2cc1798aea8167 0x1abc0a88723087a 0x37c6288a931242) (w 0x13640fc876105f6 0xa3402a81910fc6 0x13fc0fe807d054a 0x1c42cf80170c92)) (q (w 0x2b3c60b87cb10aa 0x215c00d88530cce 0x10f4059861280fb 0x1c04549892102a2) (w 0x3c8c26c830f05f6 0x7e43b0879518a2 0x1f414680550322 0x1c42cf801709fe))) (q (q (w 0x199c5678c1710aa 0x15642b801b10a6 0x1fe41df828d0711 0x2b3c00b8c1700aa) (w 0x215c00d88530cce 0x1a5c63e831a80ab 0x148c429801b10ae 0x2b3c00b84ff077e)) (q (w 0x23cc42b407d8cce 0x13fc42980650036 0x148c3338acf002e 0x13fc465885d00fa) (w 0x2d8400b401b802e 0x217400d805480cb 0x1ff4567405580ca 0x13fc33385db15de))))) (q (q (q (q (w 0x194186885c80cb 0x130c3e588531036 0xa3402a8697140e 0x6c42a801709fe) (w 0x1560ad86828037 0x13ea032c5790c81 0x67c6008589083e 0x1d7203ec037065e)) (q (w 0x10a458d40b39866 0x384c01b82210166 0x18fc14b85688167 0x335c21e40d38c86) (w 0x4540ab406b80d6 0x44e29481e281ff 0x253a092c4070b11 0x3d6227825901ea))) (q (q (w 0x4e608e81a302ad 0x125c24d80f300d5 0x16242e28eb480d7 0x3ce543819b1c4a) (w 0x2220b3cc1f0a59 0xd6c04640898cb2 0x252409080150482 0x11f429b8039182e)) (q (w 0x192474a88990b3e 0x136c235860d08ee 0x1cb43a3828d0cce 0x11dc5f18c3d0f12) (w 0x1a744bd8ac48073 0x1924333860d0072 0x136c23b870e8073 0x1f2c3028412811b)))) (q (q (q (w 0x217404d845110ae 0x11dc44c880d0c92 0x23452988568313 0x6260c48037109e) (w 0x11dc345897b17c5 0x3dc089419190ae 0x2fc163852b0fee 0xc1413085dd0ff2)) (q (w 0x1f2c65b87e31bde 0x2b141498a590962 0x215c4f4819110ba 0x213c666846b011a) (w 0x11dc0c480c710a6 0x1fe2046c80d1042 0xc841df80bf9062 0x199c01c8e95109e))) (q (q (w 0x23fc42b8ac50c92 0x44e23b83730e86 0xa640898a2d10b9 0x2340fd8ac5011a) (w 0x74a089ca0d158a 0x2baa0c4c11308ee 0x213c01c885d030a 0x44c04688570312)) (q (w 0x1a5c2c0403988ee 0x129201cc08d0072 0x236420803911f2 0x17941d0807f0a7d) (w 0x31b40b082b7066a 0x213c66684770276 0x31c42987cb1bde 0x1f8c04d8c150522)))))) (q (q (q (q (q (w 0x217463e880d08ee 0xe42ae86450de6 0x1fe01c855d1a7e 0xdc23b82f30071) (w 0x1f2a04dc07f0c92 0x1e2c3b289d30522 0x1914325880d00e2 0x2b7c044868d0a46)) (q (w 0x215c2cf80390c92 0x26c666808d00fe 0x80c54c408988ee 0x1b6422d8a2f0c2e) (w 0x1d94351872908aa 0x8b42ca874713c6 0x1e2c1c3838d0456 0x192c61f8cd90f12))) (q (q (w 0x167c01c83c5101a 0x2f54046c07f10ae 0x33342358d3f0fc6 0x31c4298e95109e) (w 0x1fc23b86490112 0x3a545b0808c8113 0x214c666807f0c92 0x155c063884f08d6)) (q (w 0x23623b80390112 0x243c6528ae303ad 0x1dc204dc27b0d1a 0x5fc1028a030afa) (w 0x2343f1809b101a 0x155c3e580c71d2a 0x11dc32480890ac6 0xe603f88570072)))) (q (q (q (w 0x2154038858f0631 0x86c118407f90ae 0x36a424f40898d16 0x102c016408d877a) (w 0x44e345891a8137 0x2b7c1db868b0c51 0x195c2fb417f8aae 0xd920b7c68b02de)) (q (w 0x626293852518c2 0x6463d68b690d8d 0x14a408180f31a89 0xa42958d511072) (w 0x23fc017877481e7 0x23b2017c7731152 0x22ac62c41038d2a 0x68e137813d0c76))) (q (q (w 0x6be0a083010489 0x12320e6c79f03e5 0x360403c873d051e 0xdc17289c7081a) (w 0x113c67c40799ac6 0x28742f7891b0fd2 0x75e2fc8a5083a7 0x112c2c482b30cbd)) (q (w 0xb42fa85ad119e 0x233a0edc331065e 0x233c67c41e39bb2 0x43c15e41f397c2) (w 0x42c115824483f3 0x7f6181889483f7 0x1d9a0ffc2c11859 0x327413342038f6a))))) (q (q (q (q (w 0x88611b84828437 0x3c9a113c91d1ca5 0x36941af80c501ca 0x43c16240c584ea) (w 0x1ba04ac09501cb 0x1c4456182ab0266 0x1bac17e8229059a 0x1adc3b988a90eea)) (q (w 0x3214729406f8efa 0x8ae07783f8821f 0x2ba120c0c10009 0x12040c340af89e6) (w 0x303403b424589ae 0x302c56440778d1e 0x4c203bc68f00ee 0xb6411f823b0512))) (q (q (w 0xa6603b8266852f 0x19f2152ca6b1931 0x76e2f4868703b6 0x1e2157c04b1c59) (w 0x14644c540798d0e 0xade27c8cf900c6 0xb063cb89e3060d 0xd625786850069)) (q (w 0xb2642d80391065 0x14a410a42df8062 0xc0e342823085e7 0x22619681130111) (w 0x381a089c80914d9 0x192413d8c7902d6 0xad615a8e8482d7 0xb7c2948eb10c81)))) (q (q (q (w 0xc36324827b0ba6 0x5c42e86710cd5 0xc1c13d85d2802f 0x5c3cb89e30ce2) (w 0x44c42940178c92 0xc3400b8a2910aa 0x5e42e816b05be 0x3752186c5291669)) (q (w 0x5c121881b02d6 0x5ae018885a802f 0x5445494017802e 0x29e2187c017065a) (w 0x2a4c072c11b01ca 0x1218dc017065a 0x29e44c080c10716 0xc3c18d825d032e))) (q (q (w 0x1600b8089065a 0x22600b832d1241 0x2df46538a4b00a9 0x36e46f64055858a) (w 0x36e4718405580aa 0xb7c002808900aa 0x15f2002c017065a 0x1600280558a46)) (q (w 0xcb454980e51241 0x148c0d24089802e 0x3ac12e81eb02ae 0xcb421b89550186) (w 0x55c2918ca681cb 0x248407582c503d6 0x14c07280cf1526 0x2240028017065a)))))))) (q (q (q (q (q (q (w 0xb9c2f6802c80a7 0x290c32e84530456 0x14c34286b30606 0xcb416f80050112) (w 0x197401a4005802e 0x1463482df0d0a 0x120a01ac017065a 0x37b475e895507ba)) (q (w 0x95c16f8de50a52 0x5c1968005050a 0x3041094035806a 0xd465380eb003a) (w 0xa145cd8de504ae 0x1600b832d000a 0x19142af8559029d 0x5e0028d73050a))) (q (q (w 0x1e0c2978b7b1ddd 0xb7c42e8e9d0e86 0x16c42d80371452 0xa1c0a74035800a) (w 0x4742968d0318b6 0x1c2401a82fb04aa 0x5c00282df0052 0x14e7678ca6806b)) (q (w 0x2e5426b87391ddd 0x14c17d8329005a 0xd429385251c4a 0xb7c01b885d0052) (w 0x1402d885b0036 0x125c1948edc806b 0xb7c00280291616 0x8544f7814e8053)))) (q (q (q (w 0x3514014837d0a82 0x191432181e90902 0x5c00282df006a 0x355c16e81388053) (w 0x180c01085d3062e 0xb7c01b80290e62 0x9ec00b800500b6 0x13a40798e94802f)) (q (w 0xdc00b88390a46 0x121a002c2df000a 0xb0c60d841f083a 0x160c5e040178b0e) (w 0x16246988c1a8053 0xacc5f840358586 0x5c01480350336 0x14ac7588e8501e2))) (q (q (w 0x39c200bc529000a 0x14a400b82d91d62 0xd6342865c802f 0x35a424183db09f5) (w 0x14a4712800b0066 0x235a029c0170a56 0x121a02dc03d0896 0x2262038377083e)) (q (w 0x16e543858900b6 0x16c29188d11d29 0xcc00580ed0052 0xae4294852b1c4a) (w 0x16e0298005002e 0x13ec1fd8d310b11 0x120c0058e2500b6 0x1407680530052))))) (q (q (q (q (w 0xae429585290066 0xf4092405b802e 0x16c01a88a509e2 0x2c02980290906) (w 0x14a42958e250066 0x1400b82b901da 0x35d427d8482802f 0x120c60080170046)) (q (w 0x107c2c44029802e 0xa62418029085a 0xd629480330589 0xa600b852b0052) (w 0xa4029c529197d 0x120a014c0170a56 0x175429585290066 0x66c00580330046))) (q (q (w 0x16e014852b0a52 0x8c2948eb107b5 0x66c02d82bf019e 0x14a472980170052) (w 0x14c27d40298a56 0xb9c0cd80210a56 0x120a029c017150a 0x5c0cd8053006a)) (q (w 0x14a401940358a56 0xd401183db0b0a 0xd62958029002e 0xd4294800b0b09) (w 0x5e01480170a56 0xa633685231601 0xb7a01ac5ff1129 0x5c42a74017802e)))) (q (q (q (w 0x36842ef8635089e 0x1a2c6be85f30fe6 0x14e2a885ef088e 0x11e402dc7b306e9) (w 0x33e08287af1042 0x1d5c11683f311b9 0x1d843b286c50fba 0x274c23882d505a6)) (q (w 0x33c3bc88410b7a 0x20343e5858f040a 0x4143f1885510ae 0x216c0028c1705be) (w 0x5c0388037109e 0x2a52029c03100a6 0x20343e5858f060a 0x34038885510ae))) (q (q (w 0x5c3f1805310ba 0xc442d8005182e 0xb6414682f080a7 0x30fa029c2df00a6) (w 0x208430784d7078e 0x1d343b08049042e 0x215c4298809125e 0x19c42d8a29000a)) (q (w 0x318c038805305be 0x1ec74a4049802e 0x203203dc03100a6 0x14c00b800500fe) (w 0x1fe0b5807b0092 0x12bc16440cf9456 0x209433640e580fe 0x143fa885d04b6)))))) (q (q (q (q (w 0x39400b8a2900a6 0x1fc257885b019e 0x2ec08683ca81e7 0x19345f685750a6a) (w 0x1d1c48a87570702 0x1e5c3ca840f0902 0x260c336875b09ae 0x1f8c1828c6d1382)) (q (w 0x143fa885d0092 0x39400b8a2900a6 0x3cc03f84af10b6 0x4140898810820b) (w 0x28a43fa885d01e6 0x5c03f84af10b6 0x368a079c0cf01ca 0x1bd43ca824b15fa))) (q (q (w 0x20444df880904c2 0x143f185db027a 0x394257885b1452 0x14c0798d2b019e) (w 0x5c03f87f510ba 0x35c01a41058092 0x14bc0af834b016e 0x66401140358a62)) (q (w 0x2dcc1cb810f0676 0x30b402683b51a2a 0x192c26b84830902 0x92c01a87490f16) (w 0x13fc24c849700a2 0x4d4248872b045a 0x1bd438587951622 0x216c0728a291012)))) (q (w 0x17842f1825b095e 0x414407826110be 0x34ac00287e3019e 0x1fd442e805301e6) (w 0xd6024801700fe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,905329640188616825),(1,222655534088210),(2,16711639223),(3,981891931754954907),(4,107213927809189),(5,873801142919995547),(6,136905372786813),(11,16712032443),(12,229260523446379),(13,136903559979103),(18,222656339492894),(20,1720507014822486078),(23,113945944359015529247596568),(24,16980582587),(25,106663500800149),(26,16711868603),(27,2089179),(28,16711131221),(29,873787398689071253),(30,1144028117692047542),(31,72846488535426225875116201),(32,106663500816533),(33,959373384130732181),(34,9335047913925221064853),(39,16980582593),(41,16711999675),(42,136904969740456),(44,110513871986841),(45,8523364153085109125272),(46,127008023036057),(47,1121523315103948953),(48,127008022716567),(50,129206912090265),(51,1139547609352544425),(53,7932991765588611498136),(54,7896035226495579611288),(55,7647057737465812945945341368664119),(56,136905305702511),(59,140203907539137),(60,9408979020802975817881),(61,136905305366715),(62,631425591143892819641814704303),(64,53170702047532253050058395115204100121),(65,1148548761762652311),(66,58638879703538661072208008),(67,1747465382212231196),(68,8043739796121316769940),(70,1040453574143369399),(72,27505866598602031528951835),(73,7017946483097062294205434597572642),(74,65894058083342404176658583),(75,29231214808626033813761762493379106538569716686866),(76,1135035757078741048),(77,77077839584549568301686958),(78,9445881516150388089015),(80,873801142920011931),(81,7084369463007654019140),(83,8855491066420986871864),(84,72846562137745039782396073),(85,8633950029289935356063),(87,1139532216055324835),(89,631425591217652763343235645549),(91,11806208975238511067165),(92,53175285961242823747539360430483111965),(94,1080930438203605048),(95,14094456518576549871798),(98,7600927856462793146520),(99,136904634491092),(102,139103053480093),(104,55617339886213690209132638),(105,9445854494003337691329),(106,106115422822563),(107,210015244001311),(108,14295400541),(112,129660762420795607546544150),(115,5192923329040345845004497855938712),(116,7933005280785607237785),(117,119857237680279),(122,8228144178216016732310),(126,990909029768831124),(127,1035923583082487973),(128,846771849044107412),(129,139104396083393),(131,596757224566096222328873885849),(133,195720317820963),(135,120960574890146),(155,9335043410326533415060),(157,572013781887344681),(159,115464222261397151128420383),(161,1139547609218228377),(163,140754468823253),(170,108310284820540),(173,14967029935),(176,68723839180841),(177,100616656674964),(179,70730646904581905028677781),(180,9187437925391364587673),(182,309519166034519317557727993915),(183,5172631015917302363864319898632374),(185,1135043461243666541),(186,76775976992457145435218073),(188,794822492068405886461283852338),(189,128105722486932),(190,140754602934487),(191,9408961000907109638280),(194,1148554809949479105),(195,138553096568925),(196,127005942415513),(197,14020088505352482988091),(200,117582129842008784969932846),(202,5172611207365295094774907828273320),(203,1148518522038804630),(208,1058449279075770522),(209,36573806365389781033361430),(211,213312839983132),(213,6491148519160537985221788831162394),(214,38387564232371127284531248),(215,93695551342177711003418671),(216,11216124833512066236456),(217,11806407135271785529389),(220,164382223220766),(223,314470926117851343815063380009),(226,7084405511049885106344),(230,864783497633407033),(231,130306893586632),(232,8855491114249071943764),(233,77380661434357071432048809),(234,33551196717980477080977436),(235,1153061708514386107),(237,1148557009375551675),(238,1720571878760570927),(239,8597173647378151014537),(240,15503950037),(241,77380661434357071767789744),(242,64987622054120954908844201),(249,1148557009375445175),(250,42206883539462937301948135597532438566),(252,8043636202882311872663),(253,107605835413450544845873187),(254,14462598670297579577390),(255,959377234434793625),(257,8458710699116307488826641302667292),(259,14020606465495427686492),(262,208922914562173),(263,206721072414841),(264,64987622022593007194538146),(266,69521167601592367714730146),(267,69521352163624641044594840),(268,819747499278868537),(269,100616455266425),(272,120960574791845),(273,76473413595262445197820052),(274,37783101119885884734767145),(275,120960574922914),(280,1153061707239088311),(282,11438017259179817222312),(288,981888633555632283),(290,138553096437853),(291,8855482103757322895496),(292,3121499),(294,60755865127073550221623444),(296,1148547111958536367),(297,117110941753497),(307,1753209),(308,93696437038120666986373161),(318,1040449724376080553),(320,105565600006207),(330,117111478624409),(331,869297543963754644),(332,140203907358841),(333,1855619947016724588),(338,8191322753158717055127),(339,1711470121371533377),(340,9150269673678358126647),(343,117110606209177),(346,58639949758828816805052564),(347,1148536115969843353),(349,1080981568514629744),(352,1725005115483029614),(356,16913473748),(363,2804193363119000879132),(369,15906545869),(372,8892375605648435757214),(373,1139539912636768443),(374,1139539912636825793),(376,127007888736440),(377,71032878373008457644441762),(387,1612415124798767214),(390,129207046168727),(393,115463853326510728799469599),(394,1071985917353828522),(396,594281949503752009163234705473),(403,8855482113103171731592),(405,9335115467919631769769),(412,38388006945230494225670203),(415,9371810783939551117471),(422,140202162643142),(423,13577312605488443564077),(424,1053937981793280162),(435,1612417324895051814),(438,15348519832271620759655),(439,1121513418089767048),(441,1603413424444440776),(442,7933059328379114946708),(443,119860593516741),(445,77078319276467674605420734),(452,127007888703656),(453,9408920470160737034395),(455,1459212463790161989),(456,1720480622986649694),(463,112162736734356),(467,1612349146651091011),(468,1612358492499927119),(469,113262651236539),(470,1148524020133912745),(472,117111680147625),(477,999917328602226862),(480,16107151469),(481,140202162643145),(484,7932973754488771240105),(485,2804103279580172009500),(486,4612231004564197171256),(487,1144019870952112191),(489,8670929082530800148642),(490,7933005284634569138334),(498,1044949476249723016),(504,1139547608412659838),(507,32039412254177979615510556),(512,131406539448527),(514,995364245246672952),(521,1892458),(523,195724143591492),(529,106115422855337),(530,4612231004014105788445),(531,13355929156956256428111),(540,9372081028507381202968),(542,873799494055248023),(555,14943574136288721772588),(558,11437846119095173578839),(561,100616656683156),(563,139102516510868),(566,3136320315491635994658),(573,13422485529),(582,11476992165),(583,7932973756138441334953),(584,96718677547956825762406441),(585,106115422822564),(595,136353804779672),(597,8560257641233065255107),(599,16980582641),(606,12765570287955625025562),(608,959373385875783842),(611,9335174014715659878553),(612,139101174423716),(613,9372081033452633653417),(616,136901815623828),(620,1720444884228071486),(626,3431499767861028945948),(634,138553297944788),(636,118210252169369),(645,1720503709039730750),(648,140754468831405),(650,1148547110213738655),(651,5111736737222907958637723760074838),(654,77077802691065819533222057),(656,732933047292489065592445665288),(670,16108044397),(675,1135024762164027417),(677,127006210973865),(678,140203236450487),(685,9371765728147974070329),(694,74960485185578815330648212),(697,869298094726267039),(701,16644735128),(702,1121525515268055208),(705,140203773485214),(713,1148549312391405783),(714,218257487749171),(715,27985420365),(720,136904701190297),(730,1144028117692047546),(732,140754468872365),(733,138554573168874),(743,9445881516149851037879),(745,9372081033453237698744),(747,4686017992405652463672),(785,314470925933212747048526692390),(795,28253503538),(803,1153061708111732919),(824,139653682085999),(826,9371900854832250650687),(840,127008023060633),(841,8523364152534212223097),(850,563016481458847800),(851,139100570230932),(852,167680623869980),(854,1153060608600088764),(858,3481897),(859,3547457),(860,14362812599),(861,213310356422684),(862,216059135492124),(863,217708402933788),(867,213860246470686),(868,2878034374362090684444),(869,217708537167902),(870,3514715),(871,117110270623897),(872,3505286745255513014302),(873,3252503),(875,77380587588807590004719776),(877,3219749),(881,3449129),(882,77078356174462170967900328),(885,3416379),(886,3318085),(888,3416411),(889,140204444623080),(891,3449143),(893,3547447),(894,3383611),(895,27985068082),(897,9445881522746786586777),(899,195720317870121),(900,1035929081647267990),(905,9445881522746249715900),(908,13909408017268712341533),(909,864791195288797241),(910,633901773416957429610569990296),(911,31132238202054700417024041),(920,136904701452472),(921,101166345371796),(923,140202162569390),(925,37783101322572607313633321),(928,15503384725),(930,1720444884026400815),(931,3449189),(932,3481957),(936,14295793821),(939,3416427),(940,1720444884227727407),(942,1135026967160651972),(943,13171484235866833428521),(946,3481969),(947,69293758047160790948467864244087668764),(949,11437445232199628939305),(951,12617973923),(955,9371810780639740698727),(960,16644751512),(962,918837139931873428),(963,7859249834636969795720),(969,16644636824),(978,9187442426242279981208),(979,1121523315103940761),(982,1720444882751332383),(985,15503892629),(986,1720571878760570959),(990,103365704179860),(995,1148550411634352315),(998,77380144857966264375173321),(1002,968387182535827609),(1003,117111747322004),(1008,1040449724443189399),(1023,117110606323865),(1024,1148536115969769625),(1028,229262469603436),(1039,27506272408955606100492313),(1043,1153061708313059515),(1045,9372081028507381481530),(1046,117582129842010983993188398),(1051,8486470648993630453913),(1053,1121523315103948968),(1058,5111783780154101430995389943046181),(1074,77078319276470424458231998),(1086,1711473419906588731),(1088,16644751572),(1091,864791195288543289),(1092,14295793817),(1094,118210789040281),(1095,66525956866098),(1098,215509513912350),(1099,31133049908326391303356434),(1101,127008492937417),(1107,23892107372),(1108,3383607),(1110,107598382784731776127565842),(1111,1058463023441084580),(1116,136354341748934),(1118,1148544913539522743),(1123,1148548761293119647),(1124,3481959),(1128,140201558532283),(1129,1080995317913796767),(1132,9445818463005819003055),(1135,132507192058014),(1136,1630365194897940522),(1140,3383655),(1141,127008023060630),(1143,140204713017537),(1144,136901479940246),(1148,136904701452441),(1151,3383679),(1154,139104932602040),(1159,140200686051478),(1161,140200686084250),(1162,3416445),(1163,139104395894977),(1164,1040453574143271062),(1165,1153061708514517182),(1169,954873085051215936),(1171,139100973129882),(1172,210564597424183),(1173,195721459277860),(1174,210015244378174),(1175,16711753897),(1179,572023680512041015),(1181,3449209),(1183,120960574922953),(1185,139104396091548),(1186,3416421),(1191,113262516822174),(1193,1153061707843297487),(1197,1612358493171146822),(1208,1711436585461358651),(1213,17181909145),(1214,1720444882952658999),(1215,1148554810352296158),(1220,38387453335714659312222246),(1228,117110941900953),(1229,968387181864665239),(1230,869299193969500329),(1231,38388006954229444257472567),(1232,103366643802266),(1233,824250551969702036),(1234,5172608730274814856774245351186568),(1239,208915598762044),(1242,195721458982985),(1244,136901815623844),(1246,11437274092115052650518),(1250,572015983460925502),(1256,1720444884228071518),(1257,13577312605488510672937),(1262,1612349146650828835),(1265,3449191),(1269,136902687924377),(1272,74961259993875254596665493),(1274,1612350796187099206),(1277,563016480049299512),(1278,563016481123303480),(1290,1720444884026400827),(1291,195727835439212),(1292,4685981958111276613694),(1300,15704498285),(1301,16712081601),(1302,140204444229816),(1306,16644751560),(1308,9371950397727291424942),(1309,196825936879654),(1313,139103053717676),(1314,140204444623017),(1315,1053964920901877919),(1321,140204444623079),(1322,131957302050973),(1324,136905372278937),(1325,15772328085),(1326,11585127268431583174682),(1328,9408807852128748191895),(1331,136902688047273),(1334,1873615651009814631),(1335,1058450378654703779),(1336,1720444883825385566),(1338,8560226109437798326425),(1343,1058450378654703791),(1346,1058450378654703789),(1347,132507057873052),(1352,136904701313193),(1363,1720444882952609847),(1365,14094177265709348806750),(1366,195721459228740),(1367,103366375317668),(1369,14094366441083625750655),(1373,13135135722857952739382),(1375,819747501359702073),(1376,117110941876381),(1380,140202699579566),(1382,11437260581316170539046),(1383,139652608213087),(1387,34155954726159423440871465),(1395,38386272807148185243189276),(1396,11437553315291949621270),(1400,968378385838825625),(1401,968380035508920473),(1403,229254281846834),(1404,122060220588185),(1405,218259165700130),(1407,14093884491596093153335),(1408,131956831412335),(1410,128657827389637),(1414,1040449724912951449),(1416,125736217911864370571698226),(1425,5192893617573557370555400063418538),(1426,208915598368813),(1428,1139539913106489500),(1429,623996741687014832859635843196),(1432,14228070425),(1435,14295769241),(1438,8855482102657811251336),(1439,1720444882952659003),(1441,7084378473507591471240),(1444,8744810636617775857818),(1445,13624737989),(1447,1612349146650714147),(1450,136905372786872),(1456,17114800321),(1458,14765695045),(1461,4685981960308353646633),(1465,100065961246871),(1466,1148544913002586302),(1467,129206911778965),(1476,24785377644572648355020822),(1477,16980213949),(1478,138554371817629),(1483,25569148978),(1484,3136257265096450080786),(1486,7084378472408079827080),(1488,140754199847065),(1490,115463853326510728799469615),(1494,544996034964021289),(1497,1720444880804896791),(1498,1751970081485447198),(1499,846779546028318874),(1500,115457101651563058035015710),(1503,1148547110146531482),(1508,7896071247043240837177),(1510,1711436583985127484),(1512,229253879095315),(1513,208922041360492),(1517,968380035307593881),(1521,14228717720),(1522,1720444883825385534),(1524,1720444882751307807),(1533,139101174423700),(1534,1720444884026613847),(1540,14463967798669093511201),(1543,140754468823260),(1547,16711999657),(1549,13691756731),(1551,954870333856481429),(1552,8486331036854419472534),(1555,139100973129898),(1556,126458200178887),(1558,14765695129),(1561,13691846853),(1563,14228750533),(1564,9371927892374544695446),(1568,207272707530860),(1569,1711436585126027341),(1572,139104395952321),(1573,126457663258823),(1576,1657386792527847503),(1578,1711436585125814331),(1580,93696215424967663082061846),(1581,136904768413849),(1584,106663500783765),(1589,572017632728301606),(1592,206716306726953),(1593,94569275646117),(1594,12617973797),(1598,136905372541121),(1606,140204712886465),(1609,855785096552456355),(1610,117110606168217),(1611,139104060407995),(1612,968380583385440407),(1613,117109331099801),(1614,118209782268057),(1615,1148520721666203814),(1617,229253677801527),(1618,140200686051494),(1619,8633932013241286017178),(1621,1044948926493917320),(1627,9371999937322588373095),(1629,1153061708111732943),(1636,16107839691),(1640,129207516192951),(1651,139102516486297),(1656,968380583385489559),(1659,10773362440047520178213),(1660,140201558532279),(1662,122060220784841),(1664,1148544913472209071),(1667,1153060608600015004),(1669,71939794188730202729169068),(1673,819742003801809045),(1674,8191322742713088147605),(1677,103366375350441),(1681,130304477339796),(1682,9298154414233064259749),(1684,126456051343399),(1687,71938096822548198619160739),(1699,9335137999664885350570),(1701,1085494517682479270),(1702,4021732516828828614684),(1704,132507192090782),(1708,74961259993876903864107172),(1709,116558635663509),(1710,139101912670395),(1713,140754468872412),(1714,103366442426531),(1715,101166412488765),(1717,140754468831445),(1718,140204444623049),(1719,8633941001195530043449),(1720,864791194214801465),(1721,136902688039081),(1722,1139539911093215405),(1725,1711496514147663997),(1727,1040432681274646678),(1730,869297544701878422),(1732,1148548761762881719),(1739,104465886994601),(1740,1720514708517929019),(1741,127005875314838),(1746,113262651236535),(1748,127008022913175),(1749,127008023060663),(1750,113262516986039),(1751,140204713058517),(1754,932350688801276086),(1756,14765695171),(1757,1148544913002537134),(1758,981888635099136155),(1765,102815747006615),(1768,14765695133),(1769,1135019818925662394),(1773,122608030015637),(1776,117110941909145),(1780,106115490046116),(1781,7859231815839406907541),(1783,126456052383783),(1785,66527701794872),(1791,13208949749344904855720),(1797,1720507014486941758),(1798,1693459025222631545),(1801,138554573144173),(1804,1135024767264325753),(1807,869295344672063636),(1810,986394983572717723),(1816,968380584794800279),(1819,117111008805013),(1821,8191322743263917785246),(1826,112163139387540),(1832,8707921659766834151599),(1833,120960574832802),(1839,14228717689),(1840,206716306726967),(1849,1080992568865448047),(1855,77379406785516041108062366),(1858,873787398487720084),(1861,136905372401833),(1863,873803341943267476),(1866,139654890127590),(1876,16711491656),(1878,1058464123221196983),(1880,129206912041109),(1883,9298240003516906070080),(1886,106663500767381),(1887,968382784556253333),(1891,9408902456310104449197),(1895,1040435979876753583),(1905,100066833408057),(1910,14832697541),(1911,208922913775708),(1919,8633923006041897058458),(1934,14094393464882962882622),(1936,873798943896707223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438909 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc62024c05310a5 0x14c00b8071000a 0x33e0188e1280ff 0x33a03fc01700fe) (w 0x6e40c740cf802e 0xa6c474830681cb 0xd4018885b125e 0x1fc067807100a6)) (q (w 0x1465b4031802e 0x1fe02480170686 0x8b41c184df1159 0x2ab44da8eef0f96) (w 0x28a44a289150dfe 0x1d346f7853e819f 0x213c2388855019e 0x1f8c1d2807f006e))) (q (q (w 0x5c0248053000a 0x14e01884af10b6 0x14c65b8d6d1041 0x5c0248343000a) (w 0x1fe75480538062 0x217418289c510a9 0x14c03f83a5148a 0xc402480050fc6)) (q (w 0x1601a8841002e 0x203200bc11706a1 0x2032018c00500f6 0x160188a2b000a) (w 0x194a018cb611019 0xb3437a89151452 0x85c26b80310ed6 0x143fc824300e6)))) (q (q (q (w 0xc40b487ae8063 0xc60ae82431082 0x216c0ae84af0dc9 0x61442040318062) (w 0x1d4454340358062 0x7b40f383151646 0x5bc65d867d1592 0x144bf868b0bd2)) (q (w 0x19452d83748093 0xb1c34286ac80a7 0x202c4238ad70a2e 0xc401a804900a6) (w 0x57412180050ff2 0x1bcc2af87ca8063 0xab41d18090806b 0x1bf44ee89f5069e))) (q (q (w 0x1e2c3c189e30eca 0x5b40c584590f12 0x163c16682fd0452 0x135c0aa84808093) (w 0xb3442a88570092 0x143fc885b101a 0xd40388037109e 0x12403386e48093)) (q (w 0x1a340694049806a 0x210441080350092 0x14c42040318062 0xa9a018c2430062) (w 0x2034257885b000a 0x2454121821709ae 0x1fe4114830b1622 0x21741218169000a))))) (q (q (q (q (w 0xd40b4871a806b 0x1f8c01880358486 0x1f8a024c48b04f6 0x124321868b006a) (w 0x15f45148808806b 0x15f442a405390b6 0x217401a805314da 0x12bc02486430d16)) (q (w 0x216c01c883310a6 0x1a144bd4035895e 0x25c442b40498f5e 0xdbc32280150aba) (w 0x143fc89150526 0x1ebc01c8833101a 0x134469281de80a7 0xdbc02586cf002a))) (q (q (w 0x8d4032cc5b000a 0x14e400280530dea 0x1ebc42d80391066 0x14bc1c0888880a7) (w 0x25c42cf87890e8e 0x143fc8a5910ae 0x216c01c8833101a 0x1940b4407b8f5e)) (q (w 0x1ec029885311f2 0x1ebc42d80391066 0x1ebc0a184c680a7 0x3e4070406580a6) (w 0x244049889707ee 0x8bc20a85a300a2 0x3441d38b4f0752 0x1bc40d681bf1432)))) (q (q (q (w 0x210456789e30c6e 0x5d43cb87950f36 0x174450a8b6b0276 0x1a1442e877705fe) (w 0xa4c406820512f6 0x215c3e588530f5e 0x143fc8053095e 0x20cc063884f08d6)) (q (w 0x124029406580ca 0x1fe5b5841280f7 0x19403d885d05fe 0x20343e580050ff2) (w 0x19602984af10ae 0x18dc11481750fc5 0x11ac5808a150f2e 0x20cc342884f10ba))) (q (q (w 0x16840338ba1018e 0x1ebc40680050ff2 0x1ee0328053095e 0xbfc58082c11c15) (w 0x143fc804910ba 0x1944f584af101a 0x168403d80530f5e 0x2102024c7af00ca)) (q (w 0x98c1148281103e 0x213c40680490fc6 0x14e00287f9006e 0x1e5c0298e0b10b9) (w 0x14140845d0dee 0x305c420804900e6 0x12a46b9882080cb 0x3a2c03288410092)))))) (q (q (q (q (q (w 0xfc45f140658522 0x1ee333807300ce 0x14bc49583811089 0x19343f187890e8e) (w 0x214c05988570062 0x19145338a910abe 0x216c01c82cd1066 0x122c40680050ff2)) (q (w 0x1ec01b829100ca 0x132a018c0650092 0x299c5f1403980ce 0x12403982910072) (w 0x1cea018c0650062 0x143fc885500e2 0x154140403990ae 0x216c16682250072))) (q (q (w 0x190c345868510ae 0x1f2c13680050ff2 0xe6024880d0062 0x1f2c5aa807f10ad) (w 0xe442e82ff0062 0x15600287f9101a 0x19625785d30069 0x69c21980fb0d8d)) (q (w 0x274c30a834b016e 0x278c3b286b712b6 0x28543cb87990f3a 0x19442b8b01040a) (w 0x9b402a88530276 0xbfc02480310f96 0x1fe4406803910ba 0x1b475e4055800a)))) (q (q (q (w 0x59409988f10f4a 0xb1c26889b90242 0x1bdc35b845d068a 0x1cc3cb879d0dc6) (w 0x210417f804904da 0xe442e820500aa 0x20343e580050ff2 0x183401440658062)) (q (w 0xc43e58b6b10aa 0x1fe440682ff00ca 0x19601c885d000a 0x215c25785d308f5) (w 0xe402a884100ca 0x9ec22e40398092 0xe402480730dee 0x1fe202ac841000a))) (q (q (w 0x11ea032c0051b32 0x1543cb80651ada 0x216c02488410036 0x294c01a401b895e) (w 0x3442d40359ada 0x1f8424c400d895e 0x16a404040558a4a 0xd1c0fa85e501f6)) (q (w 0x1c7c0bc89890402 0x9ec3f18def0452 0x217417f800d10a6 0x216c166801b006a) (w 0x9b400287f9095e 0x12440680310f96 0x1fc406400d8072 0x3442b80310f96))))) (q (q (q (q (w 0xe413d80050502 0x214c6f786228037 0x215c024826d0036 0xc43e5880d001a) (w 0xe413d87e30452 0xdca00dc0050ff2 0x203429188550ebe 0x5fc00688570f96)) (q (w 0xc4008801b10ba 0x16a01ac04900e6 0x148c038405b84f6 0x5fc02d800d006a) (w 0x12403980310022 0x6e00d885d0072 0x1c3429080750695 0x8d437c86f70d6a))) (q (q (w 0x814024826d0036 0x1f2c406800d10ae 0xe413d82810062 0xa4285401b800a) (w 0x1bdc3cb828110ba 0x1cc00d884108ba 0x3442b80050092 0x14a002c03904f6)) (q (w 0x1401c827b0036 0x3602f87a6800b 0x1a9a00dc54100d5 0xdc4274029808e) (w 0x28b44828e948063 0x1463e828d000a 0xd41468730806b 0x6a01ac821000a)))) (q (q (q (w 0x19142ac800d1076 0x2d84002401b851a 0x1ebc25480348073 0x1402782c8806b) (w 0x1265158004808f 0x3a52027c04f0009 0x14e4024c04f0092 0x13e002828d145a)) (q (w 0x11a01cc0390091 0x13c42980050036 0xe40068034800b 0x1602380051082) (w 0x972006c2291711 0x30e200dc11d1b5a 0x6c7428e250142 0x339c60d8d248037))) (q (q (w 0x222421482af1936 0xe61708bb6806b 0x4bc64c8e310539 0x8ec11f83790232) (w 0x2a2023c005090a 0x1eea024c19f0652 0x14432404f84e2 0xaf412082c480a7)) (q (w 0x20f40c384bc80b7 0x16a02fc037109e 0x7407540659b96 0x2202033cca7034a) (w 0x714318406b800a 0x1442c406d8f8e 0x14c6c2878080e3 0xb4564844500da))))))) (q (q (q (q (q (q (w 0x14942a480ab1b12 0x97408e81570a86 0x1ae2029c005065a 0x55c2f78d891592) (w 0x16ec196825704ba 0x186c118406d80a6 0x16c16280ef1b12 0x14c2dd806d0236)) (q (w 0x14e196825d006e 0x14c196827704ad 0x329c03381f880a7 0x16c08f806480b7) (w 0x14e01b832d00a6 0x2540f7815b1b11 0x14c01b802b065a 0x1c4122809880b7))) (q (q (w 0x97c02d8e3106f2 0x2540f5819d193e 0x14c015832d006e 0x14b4060800680b7) (w 0x7ac0a982bd058a 0x9c02d825d032e 0x14e196803700a6 0x205202dc005094d)) (q (w 0x146b887eb0552 0x19e14c880c80cb 0x342a01ac0351859 0x303c5c5867d083e) (w 0x76c2f485b90cbe 0x2162036c5ad0d0e 0x29fa033c00500ce 0x1c203acac90cee)))) (q (q (q (w 0x14ac64c407b84ce 0x125c24c87930772 0x1fe002851919fa 0x67c294800b0589) (w 0x1fc468802d0a56 0x2a1c2f4807b118e 0x135c03289fc80ff 0x10c74284831932)) (q (w 0x20629585290b16 0x30dc72f8a750af5 0x30c2414091800a 0x56404880430102) (w 0x15fc294852b03ee 0x2463a384168103 0x15ec049c4050905 0x126464c8d1300ca))) (q (q (w 0x14ac2c580810cee 0x206002802d0a52 0x20204acc550ff1 0x20600288590686) (w 0x10411f80c11d09 0x38c405481f718e6 0x17a404080418666 0x16c42d78a8700ce)) (q (w 0x18842bf85290a56 0x20601686250c4e 0xe0441e80430909 0x251437f852f08d6) (w 0x1fb41148e610eea 0x20443b88030082 0x17a401b884f005a 0x2a1c2c5806d00ce))))) (q (q (q (q (w 0x14a4295807f0b62 0x10600286270afe 0x206678851b0931 0x1a0c6da8e310931) (w 0x14a404080410a32 0x19c1a1807f0a56 0xf6431a40418bd2 0x126c0428c4b07ae)) (q (w 0x19ec56481e71976 0x14ac2f480410cfa 0x15ea03fca870a52 0x1fc2418081800a) (w 0x14ac5438e850186 0xe04051407f8a52 0x1c42bd83430eba 0x162c01b807f1932))) (q (q (w 0x19c29585290b5e 0x14020864700da 0x10c01d857a8083 0x2a1c29585290082) (w 0x39843f1403b800a 0x148c01d807a8083 0x18c40dd81948077 0x1124221856b0b12)) (q (w 0x19c1a185e90766 0xeec00285230076 0x17a456486830e6e 0x120464c857a8087) (w 0x106c46c86770932 0x14a41bb8407083e 0x14ac01b832f1ca2 0x14021802b0076)))) (q (q (q (w 0x1fe403787e280ff 0x2cac42c88870c76 0x394a037c0050686 0x135c042c52b0a52) (w 0x2660368037030e 0x216c3fc82710799 0x26427c87af10b2 0x148c033806d00de)) (q (w 0x142f4807f0086 0x18ec327887680df 0x1cd4366893b0f1a 0x8f40c3825f097e) (w 0x23c01981310112 0xfb42038bbf0042 0xaf42c482c70a52 0x1a0c27f806f033e))) (q (q (w 0x10c015852b00fe 0x1b42f48037109e 0x12fa019c0050076 0x23c32783ed0492) (w 0x67c5df82c70b12 0xdc4278ac900ea 0x8ec0768dbc8087 0x38c47588e8504ae)) (q (w 0x14ac01b82770a52 0x36240248ac880df 0x397a024c0330bd2 0x1fe002857b01d2) (w 0x2222037c06f0686 0x30b414a80899dda 0x1b442d40998066 0xd140d782088147)))))) (q (q (q (q (q (w 0xb3411482650dde 0x1fe414087e308ae 0x214c05180950b56 0x1df448a88a90d6e) (w 0x213c02087750ee6 0x1bc0ae8343006e 0x19c291803300e2 0x1f4016406f8c1a)) (q (w 0x231c29583c3021e 0x5ec0bb863080fb 0x10bc60d839f0476 0xecc2248ebd0736) (w 0x1464295834d0932 0xcc01b806d09ea 0xce2f4803b00de 0x14640198443092d))) (q (q (w 0x1cd449d80408067 0x13fc047804300be 0x23440168683177e 0xde01b8187118e) (w 0x1b401b85290065 0x1240eb807100ce 0xce2f4803b00de 0xcc04c807d0f25)) (q (w 0xec03685e900de 0x15aa019c07b000a 0x142b34037800a 0x10600285648077) (w 0x2122021c0050f6d 0x143504049800a 0x19e002869a80bf 0x1faa036c00510e1)))) (q (q (q (w 0x14435406f800a 0x23e002869e80fb 0x1f4a04ac0051029 0x1414e4099800a) (w 0x2a600289f08147 0x1e4a055c0050f01 0x1451a40b3800a 0x31e0028d58816f)) (q (w 0xdea067c00502e5 0x1445c40d1800a 0x16002856c81a7 0x25a070c27504a9) (w 0x135442740978222 0x3ae0318d7e81d3 0x24fa076cd6f00f9 0xa0c07540f389e2))) (q (q (w 0x3e6344870281d7 0x1f3207dc2ef0e25 0x1a3c2e741058be2 0x44618f899c821b) (w 0x41a089c0210f09 0x15cc19f41078ac2 0x1fe03f806a822f 0x78a08dc6550e39)) (q (w 0xffc427411f8d0e 0x4d6287884e824b 0x213a09cc403109d 0x13b4427413d8a26) (w 0x53e1fe884e8287 0x213a0a9c4e9109d 0x27c42740a5814a 0x556277884e813f))))) (q (q (q (q (w 0x213a0acc4eb109d 0x3894427415b89ce 0x596267884e82bf 0x213a0b4c4cd109d) (w 0x12d4056416b89a6 0x5b625a8406815b 0x13da003c4b5000d 0x12d428f416f896a)) (q (w 0x5ce25a84fa82e3 0x74a07dc68901f5 0x9dc1e941758d0e 0x32740f884f882ef) (w 0x52e0a582e882f3 0x8c2e182f70a95 0x9dc291803f1a46 0x5ec2db8dd282f7))) (q (q (w 0x10f411d8329007e 0x3c42928741005a 0x149c12c82551a96 0x1bc1308098807f) (w 0x2e5c5e6406f8432 0x2740f9417b88d6 0x99c067409d8d0e 0x340404d417f8a46)) (q (w 0x26e45e8b750d06 0x35fc0c4417f82fe 0x149c29282791e42 0x1ee42a380ce830b) (w 0x33e40c2808d1452 0x5fe291817f0cee 0x384c51481051c31 0x33e44a9858b019e)))) (q (q (q (w 0x33c48d8e12819f 0x246a067c52302fe 0x26c13341058d0e 0x1f42c6806c8137) (w 0x148c082809b00db 0x144410f407d819e 0x1b40ba8687023e 0x162c1918cf90666)) (q (w 0x33e445e808c80db 0x33c03e806d04ce 0x27442d406d8a46 0x334203ec0331452) (w 0x33f4059408d9592 0x59a04dc68319f2 0x334095812f1486 0x9dc3328aaf0476))) (q (q (w 0x2be4564809a813b 0x1004303409b9592 0x1b4564808d0136 0x9d4179409b80fa) (w 0x384c323852b00be 0x3a12067c3331b2e 0x107c05686650466 0x309c2c4816d003e)) (q (w 0x38c410a825d03d6 0xc42fe852b0a52 0xccc6cb80270056 0x26c067853d003f) (w 0x1b6036807d0b16 0x1f60b48ddb02d5 0xb204dc0ef0159 0x1264067c13d026a)))))))) (q (q (q (q (q (q (q (w 0x57c08980390e82 0x5540a185250046 0x123201ccc970a4e 0x356c11d823f04ee) (w 0x4161728c27124e 0x5e0138017022d 0x8a013caf900d5 0xa9424c411f8286)) (q (w 0x47e0aa811e827b 0x592072c1d901c9 0x266c12b416782be 0x1a4413341759d9e) (w 0x61e092816882ff 0x62e294815f0585 0xc442f3814118d5 0x14a4295815e8283))) (q (q (w 0x14ac29484c0831f 0x65e6b28e36832b 0x19920ccc13902d1 0x8c52184830196) (w 0x34bc28e852c8197 0x67656486770ce6 0x226c6dd86010a39 0x6740c9852c833f)) (q (w 0x19cc564820b0a3a 0x1b41c08df28327 0x44063825f07d6 0x12c5c5812d0ede) (w 0x3cc1e184650d12 0x126424b83af1d7a 0x1c444d86870076 0x3454469808280db)))) (q (q (q (w 0x4a414a8b8b155e 0x125c1d78ebd00da 0x3cc343889b0932 0x1e1c0c0823880db) (w 0x2e2c09784ab075e 0x1dba041c0f30326 0x2a42558e371716 0x119434480830076)) (q (w 0x32a041c3c301e6 0x20c03640a98b7e 0x2e2c097823f0107 0x2152054c0f30152) (w 0xc040fe40bd817a 0x1bc44380948197 0x40617a810080df 0x1be0328ce700dd))) (q (q (w 0x119a094c48b016d 0x97c11e823b0392 0x3c40f3833c8303 0x514078c2590306) (w 0x60e1ca82270792 0x3c60a280f11925 0x2e2c11b81830901 0x10c136809904be)) (q (w 0x25403781810096 0x60e1138022828b 0x51411c8d1b0256 0x9b404c804d04be) (w 0x1bc0c0804b0086 0xbd468d4145812a 0x5e00b80068327 0x8e459481971692))))) (q (q (q (q (w 0x514172832b0ede 0x9b404c81931486 0x13402580430026 0x1bc04a825f0302) (w 0x8ec6dc8196828b 0x53c71b419d84be 0x1f611b807d01e2 0x5a412c8149019d)) (q (w 0x58c5a583951c62 0xb945c5807d090e 0x97c6738013033a 0x10a03ec15300de) (w 0xe24384826d00c6 0x1240a2807d0132 0x254037825f0252 0x12c0148b9c8093))) (q (q (w 0x57413680150086 0x60a00ac09504be 0x604020804d134a 0x97c009805b0a9a) (w 0x2640c98a431b5e 0x339c0378049002a 0x8ea00ac0150132 0x3cc0114029826e)) (q (w 0x64c5218029009a 0xa612f806f002a 0x7245c58a4301f9 0x10c367804b0ffe) (w 0x54014809904da 0x73200ac09500de 0x8e40268023025e 0x97c5c587ff0476)))) (q (q (q (w 0x30b200ac01500de 0x23a014c01509e2 0x35446a340419286 0x12609580f08087) (w 0x5402dc0f30165 0x1ecc02340158052 0x43c29380a88053 0x28c3b740479b5e)) (q (w 0x11e330810f008e 0x22ba014c02911d5 0x7dc564406f8a52 0x71c036811d0ce6) (w 0x33e4241810f0382 0x1b607983c30b7e 0xf9423f87bd0a59 0x1534232803b167a))) (q (q (w 0x1ffc68d80110786 0x26c24c407d8156 0x38c41d9801b1d0a 0x6e2948eb11d5a) (w 0x7c04640958156 0x12c07e401f8a46 0x2660e78664811b 0x12054c1fb15f5)) (q (w 0x1f8a002c23f025e 0x21744068671126e 0x8fc096800481e3 0x93c00382be800b) (w 0xdf424b849b148e 0x2bc0228e370472 0x44a022c4f302a6 0x31c200bc39f002e)))))) (q (q (q (q (q (w 0x1f8c3e587f9005e 0xe6400b885d101a 0x40405b848b1112 0x2cc039804b0ffe) (w 0x290c0a98071002a 0x5e04c84f109e6 0x2cc44483810179 0x1c400a80171b5e)) (q (w 0x1c0b68042802f 0x66c0898117007a 0x14a41cc402f9aea 0x5c27880b31112) (w 0x10433240178132 0x3c201ec04d0cc2 0x2cf2020c0710f66 0x2172021c7b30076))) (q (q (w 0x1dcc47f80451566 0x10401e87b30c76 0xf600a807100f6 0x1060b58b0502c9) (w 0x120a022cbfd1081 0x3bc0b8404d807a 0x126c24c8e850766 0x8fc002812d1c62)) (q (w 0x290c05584850726 0x5c01e804d02a6 0x326447580f0807b 0x4b4242839304ce) (w 0x1ffc64a804d1486 0x5c038803d0096 0x2ac0368046807b 0x36bc00b86610cca)))) (q (q (q (w 0x440214047807a 0xa026cdaf1a36 0xe3c25d847508e6 0x14bc09386df0dda) (w 0x251437881090a62 0x5740f287751c6e 0x72c06382390c76 0x5f46b584ff0b16)) (q (w 0x2ac1e1808308ca 0x11fc0d4804d0f66 0x11c26b8a4309e2 0xf14038801508ee) (w 0xf46d78031002e 0xe5c00285be8007 0x290a00ac665090e 0x36bc00b8015000a))) (q (q (w 0x1f2001c003007a 0xc0238a4309e2 0xe01e8daf002e 0x12c04682230cc9) (w 0x99c014852c802b 0x290c09684850726 0xc0258c95002a 0x5c038803d1b5e)) (q (w 0xc6e88b288007 0x1452d8002802b 0x5a002c0151486 0x14ac2798153012a) (w 0xa600a8003000a 0x332401ec5fb0b11 0x112401e404788ca 0x6f402383e91852))))) (q (q (q (q (w 0x36bc00f803b00de 0x346c29180110052 0x290c2788655000a 0xc0a38017002a) (w 0x1274071824c800b 0x3264742809b015a 0x1214017839304ce 0x13cc278808f025a)) (q (w 0x1c400a81531486 0x12c11f87ff028e 0x7e00280170006 0xf0c400816d1d8d) (w 0x1954242839304ce 0xc400a8a4309e2 0x51c002804b003e 0xe03880170006))) (q (q (w 0x16001805b1715 0x5642e82ff0ff1 0x2e2c2788c2d0009 0x39447040038006) (w 0x5e0208486800b 0x7e2438b4b02d5 0xa6092818f02d5 0x1200ac0151019)) (q (w 0x13642e58c5101be 0x13e4082400593a2 0xd2c0d88346805f 0x1063488e5e807b) (w 0x13600180478102 0x11c133405b84ce 0xd3c085800480db 0x251442a853d06ce)))) (q (q (q (w 0x23243b287750eae 0x1dcc47f8a150ef6 0x217402d88571ce6 0x1fc3e54073901a) (w 0x18ec13780f100f7 0xc039807d901a 0x1ec3f1405b80b6 0x2034039ce6118e2)) (q (w 0x16e02d807080f7 0x50c68340838a46 0x1f8a046cc0f02aa 0x1fe417d8305005e) (w 0x23fc0228a150cda 0xc580807b0ee6 0x16c046808310ba 0x116038880d011e))) (q (q (w 0x47a02dc00300d5 0x2d2203dcd630b72 0xe41728943013e 0x11b429a40398a4e) (w 0xb2c2b8818d1732 0x297415881ab18e2 0x2514375870d0efa 0x11bc37a86f70df6)) (q (w 0x36c06e800d15d2 0x17842f186690da2 0x1f8c49b822904ca 0x13fc01c87f900aa) (w 0x114245883310aa 0x361338003101a 0xe64e283a101a5 0xe417d802f0029))))))) (q (q (q (q (q (q (w 0x99c006885301e2 0x3627f800310aa 0x18c0998a3b093d 0x11c4204015993a) (w 0x11634980808073 0x3400185030071 0x2acc17d802e8073 0x1f43b988ff17ca)) (q (w 0x210401c885301e2 0xc006850310aa 0x1f8c0228266801b 0x1dcc47f897d0006) (w 0x1dcc47f8a7110a6 0x36406800d10aa 0x2034006800300e5 0xbe2cc8706801b))) (q (q (w 0x5401cc179019d 0x1c4006885c802b 0x1161898bb8801b 0x62a023c8ff1152) (w 0x50c0118d5d0336 0x14a4295816702aa 0x20ca02ac66f09fe 0x24a402a40738006)) (q (w 0xc14006885d0fc6 0x1dca02ac7e310ba 0x214c7308141008e 0xc1402a87f90452) (w 0x148c3f1880d04ca 0xc035885d0916 0xe40134047801a 0x11c001808100d6)))) (q (q (q (w 0x33dc62c403980e2 0x14bc29980570366 0x1b4c2ca83871662 0x1bfc45486b70db6) (w 0x2254365894517a2 0x5043ba87730efa 0xc1429188530c76 0x20cc3f1846b04ca)) (q (w 0x141c2818509101a 0x217400680390006 0xe649d820e801b 0x217400683910f2e) (w 0x994406400d80e2 0x2c3438440478fc6 0x1ac03f827900c6 0x3400180811cbe))) (q (q (w 0x328c3fc400d80e2 0xc03c40558fc6 0x11ac4474057801a 0x1f6348808080f3) (w 0x14f4298828f18e9 0x1dec4a288c91bfe 0xb9402b8e610eea 0x1f8c026880d0102)) (q (w 0x1ca026c05b0006 0x1343fc822900f2 0xc440687e304ca 0x7445d6404d801a) (w 0x13202bc8350f8a 0x14ac09e40738a46 0x14542c1882700ea 0x1ac72f808105ca))))) (q (q (q (q (w 0x1360068003009a 0x3dc09e8d67068d 0x3c5a1808b0a36 0x26f40288235051e) (w 0x1adc02687f905fa 0x39843b9877d1152 0x1ac72f808100e6 0x3440687e304ca)) (q (w 0xadc72f400f8006 0xc007805b0102 0x44c77f4003801a 0x1c2006cb731d7a) (w 0x1d0424140038006 0xc14586d6801f 0xc07983b0809b 0x29401640518166))) (q (q (w 0x214a016c19902ca 0x16e3f187f915fe 0xa028c0510101 0x12039c08105d6) (w 0x14f4298802f0246 0x1cc14f87cb10aa 0x1d943ba8757128a 0x18ec3b988ff0ef6)) (q (w 0x1642b8051157e 0x1447f852300b5 0x14455f863b0ee6 0x23fc05f405b90ae) (w 0x14455f863b0ee6 0xb2002c00500b6 0x266472f402d819e 0xc1778de080a3)))) (q (q (q (w 0xc00280011cbe 0x16e5ed8266800b 0x2dda039c0eb04cd 0x2fec17680f31bd6) (w 0x1d600280810006 0x1e60bc80ff1939 0x2fec295852918c1 0x1d603a80050006)) (q (w 0x16fc29682e3183d 0x346c5fd809d14aa 0xc264812b05de 0xc00282ef0a96) (w 0xe4c021408380ea 0xef404080b31d7e 0x4c401081c3018a 0xc2648bfb05de))) (q (q (w 0x46400280830022 0x99c00280030992 0x2cc1938e3a8087 0x1a4062802b0772) (w 0x4c410a8c210386 0xc13a84c905de 0x20c021803b0022 0x32ac059402b800a)) (q (w 0x1e5c3a385330702 0x22e17d8da51e3a 0x22c015811501c1 0x20c00880430076) (w 0x14264812100ea 0x1e2015c2670006 0x397c02c8267161a 0x1401587ff0992)))))) (q (q (q (q (q (w 0x1f7a002c00305de 0x36940ba402b80ae 0x16002885c8087 0x23bc64680f90235) (w 0xa2406640578006 0x5bc0018005191a 0x3234018828900ae 0x15e001800501f6)) (q (w 0x2b2428d83251cfd 0x71c177868902fa 0x144778c8d1486 0x20203ac2670006) (w 0x1d40b780c9009a 0x1a2464680fb0062 0x1602b8003000a 0x3d4579404d80e2))) (q (q (w 0x9c446806304fe 0x2b0407340278102 0xc17786951bc2 0x334216816e80af) (w 0x1a5403d8c490206 0x13413a80570006 0x472f404d8006 0x13403ac08100af)) (q (w 0x12026c0710006 0x1c40268003122e 0x1aa002c85b0007 0x20b2026c081020e) (w 0x1ae3d68bb50e8a 0x362007c00f11d5 0x148c4758eef0e82 0x5cc5c6863080f7)))) (q (q (q (w 0x237c0b8842908be 0x1843a08483090a 0xc291889b11d6 0x1840a580ce8107) (w 0x155444d83b711d6 0x169426e89fc80c3 0x1aec16a84248117 0x18ec3b988ff0322)) (q (w 0x1d9c5738be8811b 0x245459287b50b2e 0x23c1688424811f 0x23fc3bd88c90eea) (w 0x14c204ac63b0ee6 0x2662d5864d036a 0xb5437780b913f5 0x1ed40ee8203004a))) (q (q (w 0x1c64354803c804b 0x1adc01280d70612 0x251448a80990efa 0x23240ee87750b2e) (w 0x18ec3b988ff0ef6 0x33c09c80e8804b 0x63c15f89a10756 0xa60ad8028807b)) (q (w 0x1ee204dc00305f1 0xc02f409d8006 0x27e001881680bf 0x3a52033c00300cd) (w 0xc06840a58006 0x2b60018eb68157 0x3492057c0030871 0xc02940b78006))))) (q (q (q (q (w 0x2e6001882a80a7 0x182001c00302e5 0x164c05540618106 0x20e65d882711a2) (w 0x8a055c3170579 0x8a05ec15902b6 0x310c35d40bf82b2 0x36942474087810e)) (q (w 0x1b22062c3af0766 0x20ca045c5d70116 0x33632580c989b6 0x20a068c2db1509) (w 0x183401240d380be 0x2e605c87fb100a 0x31541c98eb11451 0x135c48a84830902))) (q (q (w 0xb3431d89fb0eea 0x3a14060809a81af 0x3ac40ca8e3102ee 0x26e13b85290a56) (w 0x23fc429808f10b9 0x1dec3b984df1192 0x23e31d89fb0eea 0x61c060c01910a9)) (q (w 0xec4088815b019e 0x2dda067c80d04ee 0x2abc11d80c10256 0x33c3fc808f058e) (w 0x23e31d877504ee 0x2e462a809b1451 0x1dd448a808f0686 0x387a047c15d0c76)))) (q (q (q (w 0x30429585291c6e 0x1e436740cf84ea 0x1dd4067880c80f3 0x2ca067c08f0c76) (w 0x23c03c87f901ae 0x2972047c005019e 0x10643f184e5016a 0x2c9437589fb0c9a)) (q (w 0x2d631d8775122a 0x2d4067c2c70329 0x304144885d08ee 0xa24047863b0eea) (w 0x35e0ad893e816b 0x2d442e809510a5 0x217205ac7f9101a 0x6cc20c86bd1812))) (q (q (w 0x1adc62a8345068e 0x1df438c891511fe 0x18ec1e687750ee6 0xb340478343079e) (w 0x2d60ae80b50172 0x214c3e582690fc5 0x217431d87731152 0x23c00280b50ff2)) (q (w 0x2d626b8a16811f 0x20206cc6a50b3e 0x23243fc8095002a 0x18ec429885d0ef6) (w 0xd1200ac005011e 0x2cfc50a813f03aa 0x245447f86b7164a 0x1dcc3be871909c2))))))))) (q (q (q (q (q (q (q (w 0xb3431d83cd0eea 0x1b4206fc83501b7 0x23c03a40e18626 0x8a402240e3802a) (w 0x382022c7df0cea 0x22a45538ba5125a 0x386185822911fe 0x232447f8bb30405)) (q (w 0x1dd43bd87730e32 0x2e431d81610346 0xf3c3fd87f10fb2 0x38406d87da8173) (w 0x22a40ee8095008a 0x1dec3b988c911fe 0xf3c047848b0c76 0x5400280e30172))) (q (q (w 0x11406f880e808b 0x38c1e7808f0172 0x2b32022c015000a 0x26bc15582ad012e) (w 0x2f4445486b70132 0x1c644a289150dd6 0x18ec3ba87730efa 0x1fbc166822902f6)) (q (w 0x11441f88051032 0x1407183cf011e 0x1dd200ac267002a 0xcc13a863b0182) (w 0x23e04c82d6808b 0x251402a80a90fc5 0x23c16786bf00ab 0x1934163836105f6)))) (q (q (q (w 0x137c4a289151152 0x27f43ba877309ba 0xcc51480310c76 0x54022868f0686) (w 0x1f3a04ac21d0512 0x11d425c8577115a 0xa8415186ff15ee 0x1afc02a8757128a)) (q (w 0x22a4326808f059e 0x137426f8945122a 0x18ec4fe87750ee6 0x28a40188045012a) (w 0x1161a180150066 0x35ea02acb651575 0x11431d8775122a 0x11600280150066))) (q (q (w 0x1dd448a80c9040d 0xc402c82950c76 0x30b204ac045002a 0x25472f80898112) (w 0x1fe443e8856812b 0x12c4d18e1e812f 0x94429581568133 0xadc04c80cd1452)) (q (w 0xc40008ca5121e 0x329404c890e8153 0x25c05480888133 0x25431d8775122a) (w 0x2a472f8015008a 0x18ec3ba8915012e 0x1404a8045002a 0x251406c8856802b))))) (q (q (q (q (w 0x204022863b0eea 0x99a00ac005002a 0x24472240459b56 0x121421487890702) (w 0x1ecc007807b1452 0x5413380898a46 0x1d40c280808123 0x52048c0150122)) (q (w 0x2aac42e4045808a 0x1ec27f878311fe 0x5402280911136 0x174040407b84ce) (w 0x1ec00a83b7002a 0x28c1c4405d84ce 0x541338691033e 0x116048804500ba))) (q (q (w 0x54022807d04cd 0x53413b803e808b 0x1762918014807f 0x24a03dc13515f1) (w 0x148c106407d8f66 0x152c05b82208123 0xaea049c7b308c6 0x318474740958b3e)) (q (w 0x13e464e8151129e 0x135c0f08014812f 0x397c02e8a2913fa 0x1eb40454015808a) (w 0x5600a8004808b 0x149400980491c61 0x4e13b8d9b01d6 0xec4230839707c1)))) (q (q (q (w 0x1262b080c5009a 0x1f5457c844f0935 0x9a026c0b300c6 0x9cc3e5402780f2) (w 0x17401387ae80bb 0x9e0268049002a 0x65c163899f0fc5 0x120424285c709ae)) (q (w 0xe5c17184ab0c62 0x15842ad83b108c2 0x12610e825f0002 0x5402482530165) (w 0x540138ee300ea 0x9cc3d740278ff2 0x9ac3d740498f96 0x9c133405d8fc6))) (q (q (w 0xce43d14027800a 0x3b413887b10f76 0x26c5148035101a 0x1fc0138267002a) (w 0xd404e408b804e 0x22c04f827100fe 0x1f2a045c027002a 0x26e00a880d04de)) (q (w 0x203a045c0270116 0x206204ec7b104e2 0x9bc3e2404f809e 0x2f24251809f901a) (w 0x2de02380148153 0x132013c0270116 0x13613380271b56 0x25a009c03f0025)))))) (q (q (q (q (q (w 0x16d451c80631232 0x4c0e68af102f2 0x134013801504be 0x94c03a401384ce) (w 0x1d2045c013009b 0x9c10e855500c2 0x18604580b30026 0x5412f8189157d)) (q (w 0x99c0098061004e 0x294009c013016e 0x18613e8266804f 0x9a039c073004d) (w 0x1f5c1d8406180c2 0x18401380750f66 0x2cc030804c804f 0x2cdc0244027804e))) (q (q (w 0x2232013c027002a 0x397c00087d50766 0x9c0408267004e 0x9c03980b6804f) (w 0x2b413880ae8093 0x1940098093009e 0x4e00a80270092 0x26c00980490101)) (q (w 0x18c1334013804e 0x243a013c013121e 0xc8c64983ad14c2 0x99c009801504be) (w 0x94c024c01500ba 0x12602480591cbe 0x4c04c8ee30029 0x9c02b404d8092)))) (q (q (q (w 0x4341334027809a 0x10c01d8246809b 0x99c03483d50786 0x243c008825f009a) (w 0x1240138013157e 0x9c0594011802a 0x1fc01a80118022 0x4405b40278022)) (q (w 0x31cc10d4027804e 0x12c3678733025a 0x54008888704be 0x9bc3e1403b804e) (w 0x12b405482b71246 0x9c443803b013e 0x9e0088013002a 0x324c6cb8a6104ad))) (q (q (w 0x4c13383c319f2 0x9c03281cd04be 0x9c05980150022 0x4e16c803c8023) (w 0x6008805b0001 0x600080510021 0x5600081ff00fd 0x11c013c02510a5)) (q (w 0xee306880d00da 0x397c01ec0010069 0x11c34880268087 0x40ae880d04ce) (w 0x10c00a885d0c1a 0x9e0358086802b 0x44a00ac0150009 0x8c1cf812d02be))))) (q (q (q (q (w 0x12140ac815b0726 0x36b2011c04b185a 0x441338af100f6 0x3743b3404384f2) (w 0x1244694885318b2 0x25f438c892d0076 0x232440687e3060a 0x1dcc45488ff0ef6)) (q (w 0x18ec3ba877d0d6e 0x8c021806d110e 0x8e00080150022 0x61413c883704cd) (w 0x30c0d081308077 0x306c001839f003a 0x222426b83971dde 0x1dd448a804b0906))) (q (q (w 0x444380110c76 0xb5410140438076 0xe44284880d10a6 0x1dcc0db88c911fe) (w 0x27f44fd87750ef6 0x32400088870c76 0x8c01d804302fe 0x30ca011c85d002a)) (q (w 0x12c241848502b6 0xee0118e5f0046 0xe7c1cc801d0011 0x120c44484290006) (w 0x54011804b0022 0x260118e5f0076 0x560b0813b0119 0x1e22004c0090009)))) (q (q (q (w 0x7651480cd0072 0xd424188870809 0x74011c04b0002 0x400880530062) (w 0x1400480331452 0x1e41e080228013 0x8e0008009006a 0xd600480310149)) (q (w 0x7201cc0090149 0xd401c808300a6 0x2402f80110046 0x4c2004c2670002) (w 0x1b3c64e80eb02a2 0x243ff82e104ce 0x1a4c133401d8022 0x7a00ec009003a))) (q (q (w 0x120a00fc113017a 0x1dd448a804b0122 0xf444380090c76 0x22000c01d0002) (w 0x613380010082 0x1af41e580cb03f5 0x1dcc47f80448013 0x4002401d8c76)) (q (w 0xb6414481948003 0x3ac415a40238022 0xc34294819504ae 0x217201ac2770a56) (w 0x214c0ae880d004a 0x192012ca290046 0x40088023006a 0x8e514802504ce))))))) (q (q (q (q (q (w 0x34a012c423052d 0x3ac401280398066 0xaec00885290a56 0x28a400080230066) (w 0x1e2c5e940238b3e 0x4842988749044e 0x4406a83b10926 0x2d44fe40258046)) (q (w 0x38340328775128a 0x400880350077 0xf60128023006b 0x27f431d84d71881) (w 0x27400c836c8083 0x4020804f01da 0x9401e803b04ee 0x1a00cc0230002))) (q (q (w 0x244c0ca852d0716 0xa2406a80771582 0x22003c03105b2 0x21541698531084e) (w 0x154326880d10a6 0x251448a87571152 0x1dcc26b84dd09be 0xc470689fd0eea)) (q (w 0x4008805300ca 0x4400c8007006a 0x1e133802302ba 0x1c004c0010101) (w 0x2ac2468de8800f 0x14ac108401985b2 0x2cc00180210852 0x2c46a640038002)))) (q (q (q (w 0x27f44fd80030b52 0xd0c14f808509ae 0x1c0008019157e 0xe13380110026) (w 0xb0c016819b017d 0xa40c78c1b1342 0x126422281708027 0x6c6a880370c5a)) (q (w 0x3a1400580a1150e 0x14ac18685291c6e 0x2e03380110026 0x28c0e680cf13f5) (w 0x217200dc0070002 0x203442987cb002a 0x734005801b09ba 0x4c00180070002))) (q (q (w 0x29400482670022 0x6455f80408007 0xc51480070002 0x734020400b8022) (w 0x28a400380010016 0x23a001c0090006 0x1934008829f0686 0x31a005c0331452)) (q (w 0x137c26e800b114e 0xb1c4a2803113fa 0x18ec3ba89150c9a 0x40088053157e) (w 0xc0198a29000e 0x14c55f89fd0192 0x400880331452 0x2e0018031000e))))) (q (q (q (q (w 0x29bc068813100dd 0x4e00882d9063a 0x4400080390129 0x4c0e680410026) (w 0x1c00580030002 0x10401540098012 0x455f89fd09b6 0x14c00580311452)) (q (w 0x1c00480110006 0x99c04480b28007 0x57c00f40078002 0x263d985270a4a) (w 0xa005c02f05ad 0x40408007800e 0x5629180028027 0x27f426b800f04cd))) (q (q (w 0x2cc000803f00ca 0x28a400980030002 0x57c00b400f802a 0x135c29387b30a4a) (w 0x400781cd13fa 0xc00a8a290026 0xbc01340178022 0x1f2c42a880d10ba)) (q (w 0x2ec4a2877311fe 0x18ec3ba89150c9a 0x3c0e689fd002e 0x5451480130002) (w 0x1f040058810801f 0x400780808017 0x4e3ac801c801f 0x35c2928c1b0019)))) (q (q (q (w 0x242938dab11d6 0xc13380110002 0x36a46cd4009802a 0xa24178400d8006) (w 0x44006803b05b2 0x5451480030002 0x4c42b400d84ce 0x23fc00582d310ba)) (q (w 0x1dcc26f84dd128a 0x18ec4fe80a70eea 0x4008829f039a 0x2400a8a29001e) (w 0x2afc03e4009801a 0x400880090032 0x3400a8a290006 0x1f2004c0010102))) (q (w 0x14c000800700ca 0xc00485231452 0x1400080810022 0xe2) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h89 h90 h105 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1269 90)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4087,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1174,Z1889,Z2850⟩,⟨Z565,Z1408,(R (R (R Z2164 u105 105) u108 108) u122 122),(R Z3262 u123 123)⟩,⟨Z777,Z1539,Z2393,Z3596⟩,⟨Z997,Z1693,Z2736,Z3868⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4105 u48 48) u112 112),(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1212 u72 72),(R u70 Z1941 70),Z2896⟩,⟨Z618,Z1429,(R u44 Z2225 44),(R Z3316 u112 112)⟩,⟨Z845,Z1566,(R Z2433 u112 112),Z3668⟩,⟨Z1048,Z1746,(R u50 Z2765 50),Z4017⟩⟩,⟨⟨⟨(R u90 Z453 90),(R (R Z4124 u48 48) u112 112),(R u90 Z453 90),(R u90 Z453 90)⟩,(R (R u90 Z1321 90) u122 122),(R u71 Z1988 71),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u70 Z667 70),(R Z1478 u125 125),(R Z2301 u61 61),Z3376⟩,⟨Z916,Z1586,(R u113 Z2623 113),Z3763⟩,⟨(R u70 Z1093 70),(R Z1795 u67 67),Z2803,Z4035⟩⟩,⟨⟨⟨Z507,Z4154,Z507,Z507⟩,Z1380,Z2049,(R (R Z3207 u122 122) u125 125)⟩,⟨Z709,(R u90 Z1512 90),Z2346,Z3508⟩,⟨Z953,Z1635,Z2692,Z3827⟩,⟨(R u7 Z1130 7),(R Z1846 u108 108),Z2820,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4091,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1186 u8 8),(R Z1901 u69 69),Z2856⟩,⟨(R Z577 u108 108),(R u90 Z1412 90),(R (R Z2169 u108 108) u122 122),Z3294⟩,⟨Z792,Z1544,Z2398,Z3614⟩,⟨Z1003,(R u50 Z1705 50),(R Z2750 u125 125),Z3876⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4110,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1229 57),(R u70 Z1949 70),Z2902⟩,⟨(R Z627 u69 69),Z1449,(R u44 Z2232 44),Z3320⟩,⟨Z872,Z1571,(R u121 (R u113 Z2531 113) 121),Z3691⟩,⟨Z1057,Z1763,(R u50 Z2770 50),Z4021⟩⟩,⟨⟨⟨Z460,Z4129,Z460,Z460⟩,(R Z1346 u59 59),(R u71 Z1997 71),Z3158⟩,⟨(R u70 Z674 70),Z1483,Z2311,Z3384⟩,⟨Z929,(R Z1611 u64 64),(R u113 Z2633 113),Z3780⟩,⟨(R u70 Z1100 70),(R u44 Z1801 44),Z2807,Z4039⟩⟩,⟨⟨⟨Z519,Z4158,Z519,Z519⟩,Z1384,(R u57 Z2067 57),Z3231⟩,⟨(R u71 Z721 71),Z1517,Z2361,Z3522⟩,⟨(R Z977 u52 52),Z1639,(R Z2696 u114 114),Z3833⟩,⟨(R u71 Z1146 71),(R Z1850 u108 108),Z2834,Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4097,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1194,(R u6 Z1918 6),(R (R Z2881 u52 52) u64 64)⟩,⟨Z590,(R u90 Z1416 90),Z2188,Z3301⟩,⟨(R u1 Z804 1),Z1552,Z2420,Z3619⟩,⟨(R Z1027 u5 5),Z1720,Z2756,Z3880⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4114,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1237 u26 26),(R u7 Z1962 7),Z2908⟩,⟨Z633,(R Z1454 u61 61),(R u44 Z2239 44),Z3331⟩,⟨(R (R Z894 u66 66) u114 114),Z1576,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3733⟩,⟨(R u6 Z1071 6),Z1775,Z2783,Z4026⟩⟩,⟨⟨⟨Z474,Z4139,Z474,Z474⟩,Z1356,(R u71 Z2003 71),(R (R Z3182 u61 61) u64 64)⟩,⟨Z682,Z1491,(R Z2326 u125 125),Z3390⟩,⟨Z939,Z1617,Z2678,Z3789⟩,⟨(R u7 Z1113 7),Z1828,Z2811,Z4044⟩⟩,⟨⟨⟨(R Z526 u67 67),Z4162,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1394,(R u57 Z2076 57),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z729 71),Z1522,Z2372,Z3555⟩,⟨Z982,(R u1 Z1653 1),Z2704,Z3854⟩,⟨(R u71 Z1153 71),Z1866,Z2838,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4101,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1202,(R u6 Z1925 6),Z2886⟩,⟨Z610,Z1420,(R (R (R Z2219 u105 105) u108 108) u123 123),(R Z3311 u112 112)⟩,⟨(R u113 (R u65 Z828 65) 113),Z1562,Z2425,Z3644⟩,⟨Z1035,(R (R Z1742 u66 66) u114 114),(R u50 Z2760 50),Z3884⟩⟩,⟨⟨⟨Z421,Z4119,Z421,Z421⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u7 Z1971 7),Z3052⟩,⟨(R u6 Z648 6),Z1468,Z2281,Z3341⟩,⟨Z903,Z1582,Z2594,Z3746⟩,⟨Z1079,Z1783,Z2794,Z4030⟩⟩,⟨⟨⟨Z501,(R (R Z4144 u48 48) u112 112),Z501,Z501⟩,(R (R Z1372 u89 89) u123 123),Z2023,Z3200⟩,⟨(R u7 Z695 7),(R u90 Z1508 90),Z2334,Z3488⟩,⟨(R Z948 u67 67),Z1626,Z2682,Z3805⟩,⟨(R u7 Z1124 7),Z1835,Z2815,Z4063⟩⟩,⟨⟨⟨Z555,Z4166,Z555,Z555⟩,(R u90 Z1404 90),(R u44 Z2119 44),Z3257⟩,⟨Z742,Z1531,(R Z2378 u112 112),Z3577⟩,⟨Z990,(R u113 (R u65 Z1676 65) 113),(R (R Z2726 u49 49) u61 61),Z3861⟩,⟨Z1163,Z1880,Z2843,(R (R Z4082 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4088,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1178,Z1892,Z2853⟩,⟨Z567,Z1409,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z787 u72 72) u112 112),Z1540,Z2394,Z3602⟩,⟨Z998,(R u50 Z1696 50),(R u113 Z2738 113),Z3873⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4107,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1213 u72 72),(R u70 Z1944 70),Z2897⟩,⟨Z619,Z1430,(R u44 Z2226 44),Z3317⟩,⟨(R u50 Z849 50),Z1567,(R u121 (R u113 Z2525 113) 121),Z3670⟩,⟨(R Z1051 u69 69),Z1749,(R u50 Z2766 50),Z4018⟩⟩,⟨⟨⟨Z454,Z4126,Z454,Z454⟩,Z1322,(R u71 Z1991 71),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z668 70),(R (R Z1479 u89 89) u125 125),(R Z2302 u61 61),Z3378⟩,⟨Z925,Z1587,(R u113 Z2624 113),Z3775⟩,⟨(R u70 Z1095 70),(R Z1798 u67 67),(R Z2804 u114 114),Z4036⟩⟩,⟨⟨⟨Z510,Z4155,Z510,Z510⟩,Z1381,(R (R Z2059 u72 72) u112 112),(R Z3208 u125 125)⟩,⟨(R u71 Z714 71),(R u90 Z1513 90),Z2348,Z3510⟩,⟨Z962,Z1636,Z2693,Z3828⟩,⟨(R u71 Z1139 71),(R Z1847 u108 108),Z2821,(R (R Z4069 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4092,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1190,Z1905,Z2857⟩,⟨(R Z578 u108 108),(R u90 Z1413 90),Z2170,Z3295⟩,⟨(R u1 Z795 1),Z1547,Z2401,Z3615⟩,⟨Z1004,(R u50 Z1707 50),Z2753,Z3877⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4111,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1231 57),(R u70 Z1950 70),Z2903⟩,⟨(R Z628 u69 69),(R Z1450 u61 61),(R u44 Z2233 44),Z3321⟩,⟨(R u90 Z873 90),Z1572,(R u121 (R u113 Z2532 113) 121),Z3696⟩,⟨(R u6 Z1060 6),(R Z1768 u3 3),(R u50 Z2771 50),Z4022⟩⟩,⟨⟨⟨(R u90 Z463 90),Z4130,(R u90 Z463 90),(R u90 Z463 90)⟩,(R Z1347 u59 59),(R u71 Z1999 71),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z676 70),Z1484,Z2317,Z3385⟩,⟨Z931,(R Z1612 u64 64),(R u113 Z2636 113),Z3784⟩,⟨(R u70 Z1102 70),(R u44 Z1804 44),Z2808,(R (R Z4040 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z521 u67 67),Z4159,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1385,(R u57 Z2070 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z723 71),(R u90 Z1518 90),Z2362,Z3531⟩,⟨Z978,Z1640,(R Z2697 u114 114),Z3835⟩,⟨(R u71 Z1148 71),(R Z1851 u108 108),Z2835,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4098,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1196,(R u6 Z1920 6),(R Z2883 u64 64)⟩,⟨Z599,(R u90 Z1417 90),(R Z2196 u59 59),Z3303⟩,⟨(R u1 Z809 1),Z1553,Z2421,Z3620⟩,⟨Z1031,Z1721,Z2757,Z3881⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4115 u48 48) u112 112),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u90 Z1307 90),(R u7 Z1965 7),Z2909⟩,⟨(R u6 Z635 6),Z1456,(R u44 Z2243 44),Z3333⟩,⟨Z898,Z1578,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3735⟩,⟨(R u6 Z1073 6),Z1777,Z2787,Z4027⟩⟩,⟨⟨⟨Z480,(R (R Z4141 u48 48) u112 112),Z480,Z480⟩,Z1365,(R u71 Z2004 71),(R (R Z3183 u58 58) u61 61)⟩,⟨Z686,Z1496,(R (R Z2327 u105 105) u125 125),Z3425⟩,⟨Z942,Z1618,Z2679,Z3792⟩,⟨(R u7 Z1118 7),Z1829,Z2812,Z4045⟩⟩,⟨⟨⟨Z527,Z4163,Z527,Z527⟩,Z1395,(R u57 Z2081 57),Z3245⟩,⟨(R u71 Z730 71),Z1523,Z2374,Z3572⟩,⟨Z985,(R u1 Z1655 1),(R (R Z2721 u49 49) u61 61),Z3858⟩,⟨(R u71 Z1155 71),Z1869,Z2839,Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4102,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1204,(R u70 Z1935 70),Z2887⟩,⟨Z612,Z1421,(R (R (R Z2220 u105 105) u108 108) u123 123),(R Z3313 u112 112)⟩,⟨(R u65 Z830 65),Z1563,Z2427,Z3645⟩,⟨Z1039,(R (R Z1743 u66 66) u114 114),Z2761,Z3885⟩⟩,⟨⟨⟨Z448,Z4120,Z448,Z448⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u7 Z1974 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u6 Z653 6),(R Z1475 u89 89),(R Z2297 u61 61),Z3372⟩,⟨Z905,Z1583,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3754⟩,⟨(R u70 Z1086 70),Z1786,(R Z2800 u114 114),Z4031⟩⟩,⟨⟨⟨Z503,(R (R Z4145 u48 48) u112 112),Z503,Z503⟩,(R Z1373 u123 123),(R (R Z2033 u8 8) u48 48),Z3204⟩,⟨(R u7 Z701 7),Z1509,Z2335,Z3489⟩,⟨(R Z950 u67 67),Z1629,Z2683,Z3806⟩,⟨(R u7 Z1126 7),Z1837,Z2817,Z4064⟩⟩,⟨⟨⟨Z558,Z4167,Z558,Z558⟩,(R u90 Z1405 90),(R u44 Z2128 44),(R (R Z3258 u123 123) u125 125)⟩,⟨Z745,Z1534,(R Z2379 u112 112),Z3579⟩,⟨Z992,(R u65 Z1679 65),Z2729,Z3862⟩,⟨Z1168,Z1881,Z2846,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4089,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1181,Z1895,Z2854⟩,⟨(R Z575 u108 108),Z1410,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3291⟩,⟨(R (R Z789 u72 72) u112 112),Z1541,Z2395,Z3611⟩,⟨Z1001,(R u50 Z1699 50),(R u113 Z2739 113),Z3874⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4108,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1214 u72 72),(R u70 Z1946 70),Z2899⟩,⟨Z622,Z1433,(R u44 Z2227 44),Z3318⟩,⟨(R u50 Z858 50),Z1569,(R u121 (R u113 Z2528 113) 121),Z3689⟩,⟨(R Z1053 u69 69),Z1754,Z2767,Z4019⟩⟩,⟨⟨⟨(R u90 Z457 90),Z4127,(R u90 Z457 90),(R u90 Z457 90)⟩,(R Z1344 u59 59),(R u71 Z1993 71),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z670 70),(R (R Z1480 u89 89) u125 125),Z2304,Z3380⟩,⟨Z926,(R Z1609 u64 64),Z2626,Z3776⟩,⟨(R u70 Z1097 70),Z1799,(R Z2805 u114 114),Z4037⟩⟩,⟨⟨⟨Z513,Z4156,Z513,Z513⟩,Z1382,(R (R Z2061 u72 72) u112 112),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z717 71),(R u90 Z1514 90),(R Z2351 u48 48),Z3512⟩,⟨(R Z973 u52 52),Z1637,(R Z2694 u114 114),Z3829⟩,⟨(R u71 Z1142 71),Z1848,Z2823,Z4071⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z4094 u48 48) u112 112),Z161,Z161⟩,Z1191,(R u6 Z1912 6),Z2859⟩,⟨(R Z579 u108 108),(R u90 Z1414 90),(R u44 Z2175 44),Z3297⟩,⟨(R u1 Z798 1),Z1549,(R Z2404 u48 48),Z3616⟩,⟨Z1022,(R u50 Z1710 50),(R u50 Z2754 50),Z3878⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4112,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1232 57),(R u70 Z1951 70),Z2906⟩,⟨(R Z630 u69 69),(R Z1451 u61 61),(R u44 Z2237 44),Z3325⟩,⟨(R u90 Z876 90),Z1573,(R (R u113 Z2537 113) u114 114),Z3710⟩,⟨(R u6 Z1067 6),Z1773,Z2781,Z4023⟩⟩,⟨⟨⟨(R u90 Z466 90),Z4131,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1353,(R u71 Z2000 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z677 70),Z1485,(R (R Z2323 u105 105) u125 125),Z3386⟩,⟨Z933,(R Z1613 u64 64),Z2639,Z3786⟩,⟨(R u70 Z1103 70),(R u44 Z1810 44),Z2809,Z4042⟩⟩,⟨⟨⟨(R Z522 u67 67),Z4160,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1392,(R u57 Z2072 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z726 71),(R u90 Z1519 90),Z2363,Z3546⟩,⟨Z980,(R u1 Z1644 1),(R Z2699 u114 114),Z3837⟩,⟨(R u71 Z1150 71),Z1852,Z2836,Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4099,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1198,(R u6 Z1921 6),(R (R Z2884 u52 52) u64 64)⟩,⟨(R Z601 u5 5),Z1418,Z2214,Z3305⟩,⟨(R u65 Z821 65),Z1555,Z2422,Z3633⟩,⟨Z1032,Z1724,(R u50 Z2758 50),Z3882⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4117,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u90 Z1309 90),(R u7 Z1967 7),Z2910⟩,⟨(R u6 Z642 6),Z1457,Z2276,Z3335⟩,⟨Z900,Z1579,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3737⟩,⟨(R u6 Z1074 6),Z1778,Z2788,Z4028⟩⟩,⟨⟨⟨Z484,(R (R Z4142 u48 48) u112 112),Z484,Z484⟩,(R (R Z1370 u89 89) u123 123),Z2005,Z3198⟩,⟨(R u7 Z688 7),Z1497,(R (R Z2328 u105 105) u125 125),Z3446⟩,⟨(R Z945 u67 67),Z1620,Z2680,Z3801⟩,⟨(R u7 Z1120 7),Z1831,Z2813,Z4046⟩⟩,⟨⟨⟨(R u44 Z545 44),Z4164,(R u44 Z545 44),(R u44 Z545 44)⟩,(R u90 Z1402 90),(R u57 Z2083 57),Z3246⟩,⟨(R u71 Z732 71),(R u90 Z1525 90),(R Z2376 u112 112),Z3574⟩,⟨Z987,(R u65 Z1670 65),(R (R Z2722 u49 49) u61 61),Z3859⟩,⟨(R u71 Z1156 71),(R Z1874 u5 5),Z2840,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4103,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1207,(R u70 Z1938 70),Z2890⟩,⟨Z613,Z1426,(R (R Z2221 u108 108) u123 123),(R Z3314 u112 112)⟩,⟨(R u113 (R u65 Z834 65) 113),Z1564,(R Z2430 u112 112),Z3661⟩,⟨Z1041,(R (R Z1744 u66 66) u114 114),Z2762,Z3886⟩⟩,⟨⟨⟨(R u90 Z450 90),Z4121,(R u90 Z450 90),(R u90 Z450 90)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u7 Z1976 7),Z3096⟩,⟨(R u70 Z661 70),(R (R Z1476 u89 89) u125 125),(R Z2299 u61 61),Z3373⟩,⟨Z907,Z1584,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3756⟩,⟨(R u70 Z1089 70),Z1789,(R Z2801 u114 114),Z4033⟩⟩,⟨⟨⟨Z504,(R (R Z4146 u48 48) u112 112),Z504,Z504⟩,(R (R Z1374 u89 89) u123 123),Z2038,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u7 Z704 7),Z1510,Z2337,Z3491⟩,⟨Z951,Z1633,Z2690,Z3823⟩,⟨(R u7 Z1127 7),Z1838,Z2818,Z4065⟩⟩,⟨⟨Z561,Z1406,(R Z2142 u58 58),(R (R Z3259 u123 123) u125 125)⟩,⟨Z751,Z1535,(R Z2381 u112 112),Z3589⟩,⟨Z993,(R u113 (R u65 Z1682 65) 113),(R u113 Z2732 113),Z3864⟩,⟨Z1170,Z1883,Z2847,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1184 u8 8),(R Z1900 u69 69),Z2855⟩,⟨(R Z576 u108 108),Z1411,(R (R Z2168 u105 105) u122 122),Z3292⟩,⟨(R (R Z790 u72 72) u112 112),Z1543,Z2396,Z3613⟩,⟨Z1002,(R u50 Z1701 50),(R u113 Z2745 113),Z3875⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4109,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1215 u72 72),(R u70 Z1947 70),Z2900⟩,⟨Z625,Z1439,(R u44 Z2231 44),Z3319⟩,⟨(R (R Z866 u2 2) u26 26),Z1570,(R u121 (R u113 Z2529 113) 121),Z3690⟩,⟨(R Z1055 u69 69),Z1760,Z2768,Z4020⟩⟩,⟨⟨⟨(R u90 Z459 90),Z4128,(R u90 Z459 90),(R u90 Z459 90)⟩,(R Z1345 u59 59),(R u71 Z1994 71),(R (R Z3103 u108 108) u123 123)⟩,⟨(R u70 Z673 70),Z1481,Z2306,Z3382⟩,⟨Z928,(R Z1610 u64 64),(R u113 Z2632 113),Z3778⟩,⟨(R u70 Z1099 70),Z1800,Z2806,Z4038⟩⟩,⟨⟨⟨Z516,Z4157,Z516,Z516⟩,Z1383,(R (R Z2062 u72 72) u112 112),Z3211⟩,⟨(R u71 Z720 71),Z1516,Z2360,Z3519⟩,⟨(R Z976 u52 52),Z1638,(R Z2695 u114 114),Z3830⟩,⟨(R u71 Z1144 71),(R Z1849 u108 108),Z2824,Z4072⟩⟩⟩,⟨⟨⟨⟨Z187,Z4096,Z187,Z187⟩,Z1193,(R u6 Z1914 6),(R (R Z2880 u52 52) u64 64)⟩,⟨Z580,(R u90 Z1415 90),Z2181,Z3299⟩,⟨(R u1 Z800 1),Z1550,Z2419,Z3617⟩,⟨(R Z1025 u5 5),(R Z1715 u2 2),Z2755,Z3879⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4113,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1235 57),Z1952,Z2907⟩,⟨(R Z631 u69 69),(R Z1452 u61 61),(R u44 Z2238 44),Z3328⟩,⟨(R u90 Z882 90),Z1575,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3719⟩,⟨(R u6 Z1069 6),Z1774,Z2782,(R (R Z4024 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4132 u48 48) u112 112),(R Z469 u66 66),(R Z469 u66 66)⟩,Z1354,(R u71 Z2002 71),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z679 70),Z1490,(R (R Z2325 u105 105) u125 125),Z3388⟩,⟨Z935,Z1614,(R Z2645 u123 123),Z3787⟩,⟨Z1105,Z1826,Z2810,Z4043⟩⟩,⟨⟨⟨(R Z525 u67 67),Z4161,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1393,(R u57 Z2074 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z727 71),(R u90 Z1520 90),Z2365,Z3550⟩,⟨Z981,(R u1 Z1647 1),Z2700,Z3839⟩,⟨(R u71 Z1152 71),Z1860,Z2837,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4100,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1200,(R u6 Z1923 6),(R (R Z2885 u52 52) u64 64)⟩,⟨(R Z602 u5 5),Z1419,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3308⟩,⟨(R u65 Z824 65),Z1561,Z2424,Z3639⟩,⟨Z1034,Z1730,(R u50 Z2759 50),Z3883⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4118,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u90 Z1312 90),(R u7 Z1968 7),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨(R u6 Z647 6),Z1462,Z2278,Z3339⟩,⟨Z902,Z1581,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3739⟩,⟨(R u6 Z1077 6),Z1780,Z2793,Z4029⟩⟩,⟨⟨⟨(R Z496 u3 3),(R (R Z4143 u48 48) u112 112),(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1371 u89 89) u123 123),Z2011,Z3199⟩,⟨(R u7 Z694 7),(R Z1502 u26 26),Z2329,Z3465⟩,⟨(R Z947 u67 67),Z1623,Z2681,Z3803⟩,⟨(R u7 Z1122 7),Z1832,Z2814,Z4047⟩⟩,⟨⟨⟨Z554,Z4165,Z554,Z554⟩,(R u90 Z1403 90),Z2117,Z3247⟩,⟨Z739,(R u90 Z1526 90),(R Z2377 u112 112),Z3575⟩,⟨Z988,(R u65 Z1673 65),(R (R Z2725 u49 49) u61 61),Z3860⟩,⟨Z1158,(R Z1875 u5 5),Z2841,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4104,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1210 u72 72),(R u70 Z1940 70),Z2893⟩,⟨Z616,Z1428,(R (R Z2222 u105 105) u123 123),(R Z3315 u112 112)⟩,⟨(R u113 (R u65 Z837 65) 113),Z1565,(R Z2432 u112 112),Z3663⟩,⟨Z1045,(R (R Z1745 u66 66) u114 114),(R u50 Z2764 50),Z4015⟩⟩,⟨⟨⟨Z451,Z4122,Z451,Z451⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u7 Z1978 7),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨(R u70 Z664 70),(R (R Z1477 u89 89) u125 125),(R Z2300 u61 61),Z3375⟩,⟨Z913,Z1585,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3757⟩,⟨(R u70 Z1091 70),(R Z1794 u67 67),(R Z2802 u114 114),Z4034⟩⟩,⟨⟨⟨Z506,Z4153,Z506,Z506⟩,Z1375,Z2043,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u7 Z706 7),Z1511,Z2339,Z3495⟩,⟨Z952,Z1634,Z2691,Z3826⟩,⟨(R u7 Z1129 7),Z1841,Z2819,Z4066⟩⟩,⟨⟨Z564,Z1407,Z2161,(R (R Z3260 u123 123) u125 125)⟩,⟨Z771,Z1538,Z2382,Z3591⟩,⟨Z995,(R u113 (R u65 Z1685 65) 113),(R u113 Z2733 113),Z3866⟩,⟨Z1172,Z1886,Z2849,Z4086⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
