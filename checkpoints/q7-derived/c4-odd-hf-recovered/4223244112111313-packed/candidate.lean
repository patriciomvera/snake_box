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
private def s1835537 : Store4 := (node (node (node (node (node (lf 286739) (lf 127007486173379) (lf 3359103) (lf 286739)) (node (lf 10537361557) (lf 5704933395) (lf 10537361557) (lf 10537361557)) (node (lf 1053937981860438178) (lf 15504007331) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12416524441) (lf 3219847) (lf 12416524441) (lf 12416524441))) (node (node (lf 13691617436) (lf 58829040083011) (lf 1474612) (lf 13691617436)) (node (lf 1297054836638056472) (lf 990909030104334484) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 7449468971) (lf 1071983720075411622) (lf 7449468971) (lf 7449468971)) (node (lf 12685107381) (lf 3277083) (lf 12685107381) (lf 12685107381))) (node (node (lf 46732801122323) (lf 14832738507) (lf 1785946) (lf 46732801122323)) (node (lf 94569275629730) (lf 990912328639266970) (lf 94569275629730) (lf 94569275629730)) (node (lf 3691421747) (lf 1957999) (lf 3691421747) (lf 3691421747)) (node (lf 860289795624386718) (lf 3318163) (lf 860289795624386718) (lf 860289795624386718))) (node (node (lf 7969822190145161576584) (lf 14966972619) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8560118009301034123428) (lf 14967062734) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 101167352037526) (lf 203416228479026) (lf 101167352037526) (lf 101167352037526)) (node (lf 14161633475) (lf 3408241) (lf 14161633475) (lf 14161633475)))) (node (node (node (lf 1597603) (lf 128106595147973) (lf 3473791) (lf 1597603)) (node (lf 14832345237) (lf 14698569923) (lf 14832345237) (lf 14832345237)) (node (lf 11879686315) (lf 23891558468) (lf 11879686315) (lf 11879686315)) (node (lf 105016045559963) (lf 3482023) (lf 105016045559963) (lf 105016045559963))) (node (node (lf 1695919) (lf 120410282221763) (lf 1490998) (lf 1695919)) (node (lf 11476967587) (lf 119311240331416) (lf 11476967587) (lf 11476967587)) (node (lf 16040468655) (lf 61030076801067) (lf 16040468655) (lf 16040468655)) (node (lf 103916399665309) (lf 3309867) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 117110136283283) (lf 15906513101) (lf 117110136283283) (lf 117110136283283)) (node (lf 127004935774371) (lf 761947) (lf 127004935774371) (lf 127004935774371)) (node (lf 11363464596172608782372) (lf 909359) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1564849) (lf 3514795) (lf 1564849) (lf 1564849))) (node (node (lf 120407194837147) (lf 16040845519) (lf 120407194837147) (lf 120407194837147)) (node (lf 32438613270563) (lf 193520355475536) (lf 32438613270563) (lf 32438613270563)) (node (lf 101717107974313) (lf 1908921) (lf 101717107974313) (lf 101717107974313)) (node (lf 5167980613) (lf 3391859) (lf 5167980613) (lf 5167980613)))) (node (node (node (lf 13423149193) (lf 128107132035269) (lf 1245208) (lf 13423149193)) (node (lf 10805829783) (lf 1531274456545771540) (lf 10805829783) (lf 10805829783)) (node (lf 11879686309) (lf 1612349146651181094) (lf 11879686309) (lf 11879686309)) (node (lf 855787295844155546) (lf 3260685) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 10403094675) (lf 129207314800843) (lf 126456320278586) (lf 10403094675)) (node (lf 1017906985415508131) (lf 122610379350171) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 16040452263) (lf 1071986469458690250) (lf 16040452263) (lf 16040452263)) (node (lf 4228341815) (lf 3473719) (lf 4228341815) (lf 4228341815))) (node (node (lf 954848893111279762) (lf 6376005711) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 127005875298467) (lf 761885) (lf 127005875298467) (lf 127005875298467)) (node (lf 103366442524836) (lf 131407344877742) (lf 103366442524836) (lf 103366442524836)) (node (lf 1597507) (lf 3457381) (lf 1597507) (lf 1597507))) (node (node (lf 120409073868947) (lf 5436448841) (lf 120409073868947) (lf 120409073868947)) (node (lf 102815948431523) (lf 193520221159456) (lf 102815948431523) (lf 102815948431523)) (node (lf 1515703) (lf 3113020) (lf 1515703) (lf 1515703)) (node (lf 117111747322053) (lf 3187075) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 147339658756124) (lf 119311039013001) (lf 128654135607336) (lf 147339658756124)) (node (lf 12819095703) (lf 121510330671253) (lf 12819095703) (lf 12819095703)) (node (lf 8707709976289488486564) (lf 131407143297191) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 33539064504365) (lf 3260687) (lf 33539064504365) (lf 33539064504365))) (node (node (lf 14161240211) (lf 5167996997) (lf 119860189937736) (lf 14161240211)) (node (lf 3557105701) (lf 120410684874907) (lf 3557105701) (lf 3557105701)) (node (lf 1369121227842879528) (lf 1071985919098699946) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12819325103) (lf 3195211) (lf 12819325103) (lf 12819325103))) (node (node (lf 86871620378770) (lf 14027448523) (lf 86871620378770) (lf 86871620378770)) (node (lf 26940786663461) (lf 1826911) (lf 26940786663461) (lf 26940786663461)) (node (lf 846777897163456660) (lf 24696963120) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 13624713411) (lf 3359083) (lf 13624713411) (lf 13624713411))) (node (node (lf 1946378261) (lf 14027440328) (lf 1946378261) (lf 1946378261)) (node (lf 129204361715875) (lf 811043) (lf 129204361715875) (lf 129204361715875)) (node (lf 12416622761) (lf 25636487230) (lf 12416622761) (lf 12416622761)) (node (lf 116561924391109) (lf 3416479) (lf 116561924391109) (lf 116561924391109))))) (node (node (node (node (lf 141841429446674) (lf 113263121064130) (lf 3383707) (lf 141841429446674)) (node (lf 12684861595) (lf 14698586323) (lf 12684861595) (lf 12684861595)) (node (lf 1417261) (lf 15772442819) (lf 1417261) (lf 1417261)) (node (lf 11584834534455804051498) (lf 3227907) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 148439304618014) (lf 12175256455500821782594) (lf 119858847760436) (lf 148439304618014)) (node (lf 10805829785) (lf 14564368585) (lf 10805829785) (lf 10805829785)) (node (lf 4228243495) (lf 15638257865) (lf 4228243495) (lf 4228243495)) (node (lf 12685107373) (lf 3178785) (lf 12685107373) (lf 12685107373))) (node (node (lf 29139004497941) (lf 15906480331) (lf 1884262) (lf 29139004497941)) (node (lf 98967590576290) (lf 999919527894007962) (lf 98967590576290) (lf 98967590576290)) (node (lf 3959857203) (lf 909419) (lf 3959857203) (lf 3959857203)) (node (lf 1564861) (lf 3408225) (lf 1564861) (lf 1564861))) (node (node (lf 7969822190145161560200) (lf 16040714443) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8560118005452542083208) (lf 14967062686) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 31339772813337) (lf 1859795) (lf 31339772813337) (lf 31339772813337)) (node (lf 8338874188302428700867) (lf 3441009) (lf 8338874188302428700867) (lf 8338874188302428700867)))) (node (node (node (lf 13020446866) (lf 110514274869385) (lf 3506559) (lf 13020446866)) (node (lf 14832607389) (lf 14698569875) (lf 14832607389) (lf 14832607389)) (node (lf 11611234469) (lf 23891558436) (lf 11611234469) (lf 11611234469)) (node (lf 105015911211163) (lf 3383707) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 13825851550) (lf 129207314784459) (lf 128655075131446) (lf 13825851550)) (node (lf 15235063971) (lf 1794139) (lf 15235063971) (lf 15235063971)) (node (lf 12819226795) (lf 1630363545429098570) (lf 12819226795) (lf 12819226795)) (node (lf 12685058221) (lf 3211569) (lf 12685058221) (lf 12685058221))) (node (node (lf 117110136316053) (lf 14832738501) (lf 117110136316053) (lf 117110136316053)) (node (lf 127005338443943) (lf 6241869909) (lf 127005338443943) (lf 127005338443943)) (node (lf 11363464596172608782356) (lf 131407411994831) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1548465) (lf 3375461) (lf 1548465) (lf 1548465))) (node (node (lf 120409073885339) (lf 8781650092566125297862) (lf 120409073885339) (lf 120409073885339)) (node (lf 10994736874783114616866) (lf 193520355475488) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 12416639157) (lf 15638143161) (lf 12416639157) (lf 12416639157)) (node (lf 5704851525) (lf 3424627) (lf 5704851525) (lf 5704851525)))) (node (node (node (lf 368669) (lf 128107668906181) (lf 119856968712216) (lf 368669)) (node (lf 10671579287) (lf 1531270608053633044) (lf 10671579287) (lf 10671579287)) (node (lf 12684992677) (lf 128108608643239) (lf 12684992677) (lf 12684992677)) (node (lf 103366643761306) (lf 3162383) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 14161191059) (lf 129207314768067) (lf 128655343566906) (lf 14161191059)) (node (lf 1351717) (lf 121510733439131) (lf 1351717) (lf 1351717)) (node (lf 16040583343) (lf 1071986469458690218) (lf 16040583343) (lf 16040583343)) (node (lf 4228341807) (lf 3359035) (lf 4228341807) (lf 4228341807))) (node (node (lf 954862087519248530) (lf 7449747535) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 127005875364007) (lf 121510733455565) (lf 127005875364007) (lf 127005875364007)) (node (lf 103366442524820) (lf 131407344681134) (lf 103366442524820) (lf 103366442524820)) (node (lf 4765294659) (lf 3359079) (lf 4765294659) (lf 4765294659))) (node (node (lf 837756402579759250) (lf 663629) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 129204227498147) (lf 843875) (lf 129204227498147) (lf 129204227498147)) (node (lf 12416639145) (lf 25502122044) (lf 12416639145) (lf 12416639145)) (node (lf 112163609419970) (lf 3219847) (lf 112163609419970) (lf 112163609419970)))) (node (node (node (lf 1417373) (lf 8560262142083443769540) (lf 102266661453876) (lf 1417373)) (node (lf 14966579351) (lf 990910679573217476) (lf 14966579351) (lf 14966579351)) (node (lf 3288719399) (lf 1071984270166999238) (lf 3288719399) (lf 3288719399)) (node (lf 33539064504349) (lf 3293455) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 945840594210685075) (lf 6241755205) (lf 1736788) (lf 945840594210685075)) (node (lf 99517145063587) (lf 999920078253867210) (lf 99517145063587) (lf 99517145063587)) (node (lf 11879702697) (lf 15906717900) (lf 11879702697) (lf 11879702697)) (node (lf 12819325087) (lf 3424597) (lf 12819325087) (lf 12819325087))) (node (node (lf 100066162565266) (lf 14027448519) (lf 100066162565266) (lf 100066162565266)) (node (lf 31339370061861) (lf 778331) (lf 31339370061861) (lf 31339370061861)) (node (lf 11437260579666835947558) (lf 202317522141232) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 15235326147) (lf 3457387) (lf 15235326147) (lf 15235326147))) (node (node (lf 2214830101) (lf 1728595) (lf 2214830101) (lf 2214830101)) (node (lf 129205167055019) (lf 7181459523) (lf 129205167055019) (lf 129205167055019)) (node (lf 12416622745) (lf 25636356158) (lf 12416622745) (lf 12416622745)) (node (lf 1468216364308684866) (lf 3441021) (lf 1468216364308684866) (lf 1468216364308684866))))) (node (node (node (node (lf 1335443) (lf 1646665) (lf 3408255) (lf 1335443)) (node (lf 14832345243) (lf 14295916739) (lf 14832345243) (lf 14832345243)) (node (lf 4094042157) (lf 15772442787) (lf 4094042157) (lf 4094042157)) (node (lf 11584834534455804051482) (lf 3350935) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 1433759) (lf 12175328513094859710530) (lf 128654940913716) (lf 1433759)) (node (lf 6644129827) (lf 14564368537) (lf 6644129827) (lf 6644129827)) (node (lf 7449600047) (lf 15638257833) (lf 7449600047) (lf 7449600047)) (node (lf 12685107357) (lf 3277089) (lf 12685107357) (lf 12685107357))) (node (node (lf 46732801155093) (lf 14027432133) (lf 1917034) (lf 46732801155093)) (node (lf 98967590600869) (lf 1810525) (lf 98967590600869) (lf 98967590600869)) (node (lf 3959873587) (lf 909415) (lf 3959873587) (lf 3959873587)) (node (lf 12819308721) (lf 3440993) (lf 12819308721) (lf 12819308721))) (node (node (lf 1269787) (lf 14966972615) (lf 1269787) (lf 1269787)) (node (lf 8560118009301034123400) (lf 14966964382) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 31339638497305) (lf 1851602) (lf 31339638497305) (lf 31339638497305)) (node (lf 1613893) (lf 3457393) (lf 1613893) (lf 1613893)))) (node (node (node (lf 11275534473) (lf 114912455614601) (lf 100065759117336) (lf 11275534473)) (node (lf 4228112411) (lf 1744981) (lf 4228112411) (lf 4228112411)) (node (lf 12684992683) (lf 23891312676) (lf 12684992683) (lf 12684992683)) (node (lf 104466222637226) (lf 3178765) (lf 104466222637226) (lf 104466222637226))) (node (node (lf 1812111379) (lf 120410416439491) (lf 116560715481146) (lf 1812111379)) (node (lf 11476983971) (lf 12765570287955625001034) (lf 11476983971) (lf 11476983971)) (node (lf 16040452267) (lf 1630363545429098538) (lf 16040452267) (lf 16040452267)) (node (lf 12685058205) (lf 3424565) (lf 12685058205) (lf 12685058205))) (node (node (lf 117110136348821) (lf 15906611405) (lf 117110136348821) (lf 117110136348821)) (node (lf 127005875314855) (lf 761941) (lf 127005875314855) (lf 127005875314855)) (node (lf 11363464594523139899412) (lf 131407411994799) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1548449) (lf 3391845) (lf 1548449) (lf 1548449))) (node (node (lf 102815008776339) (lf 1712209) (lf 102815008776339) (lf 102815008776339)) (node (lf 102816082665643) (lf 1585318752055590944) (lf 102816082665643) (lf 102816082665643)) (node (lf 12416639145) (lf 15571026104) (lf 12416639145) (lf 12416639145)) (node (lf 11953868503918762827842) (lf 3252619) (lf 11953868503918762827842) (lf 11953868503918762827842)))) (node (node (node (lf 630813) (lf 119310502109321) (lf 102265856147496) (lf 630813)) (node (lf 12819095707) (lf 12544200348022960848916) (lf 12819095707) (lf 12819095707)) (node (lf 15906218149) (lf 131407277777063) (lf 15906218149) (lf 15906218149)) (node (lf 104466155389082) (lf 3211535) (lf 104466155389082) (lf 104466155389082))) (node (node (lf 10403111059) (lf 981897982156300482) (lf 116561655005256) (lf 10403111059)) (node (lf 29139809902627) (lf 122610245066907) (lf 29139809902627) (lf 29139809902627)) (node (lf 1450033) (lf 1071986469458493610) (lf 1450033) (lf 1450033)) (node (lf 4228341791) (lf 3195205) (lf 4228341791) (lf 4228341791))) (node (node (lf 100615582834835) (lf 6375989319) (lf 100615582834835) (lf 100615582834835)) (node (lf 819750800968704162) (lf 121510733455517) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 101167217803412) (lf 131407076245678) (lf 101167217803412) (lf 101167217803412)) (node (lf 6644342851) (lf 3408231) (lf 6644342851) (lf 6644342851))) (node (node (lf 981871590655615122) (lf 663625) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 129205167038635) (lf 876643) (lf 129205167038635) (lf 129205167038635)) (node (lf 12416622761) (lf 7449862207) (lf 12416622761) (lf 12416622761)) (node (lf 116561655931074) (lf 3375485) (lf 116561655931074) (lf 116561655931074)))) (node (node (node (lf 1679517) (lf 8560226109437932765320) (lf 109963242962996) (lf 1679517)) (node (lf 14966841503) (lf 990910679573217428) (lf 14966841503) (lf 14966841503)) (node (lf 4228259887) (lf 1071984270166999206) (lf 4228259887) (lf 4228259887)) (node (lf 4094124085) (lf 3326223) (lf 4094124085) (lf 4094124085))) (node (node (lf 1220629) (lf 14027432139) (lf 119860995244116) (lf 1220629)) (node (lf 99517413499043) (lf 999920078253867162) (lf 99517413499043) (lf 99517413499043)) (node (lf 11879686313) (lf 15906717868) (lf 11879686313) (lf 11879686313)) (node (lf 12819292335) (lf 3473749) (lf 12819292335) (lf 12819292335))) (node (node (lf 119307817394327) (lf 16040730831) (lf 119307817394327) (lf 119307817394327)) (node (lf 97318121824421) (lf 778319) (lf 97318121824421) (lf 97318121824421)) (node (lf 104465954168998) (lf 202317522141232) (lf 104465954168998) (lf 104465954168998)) (node (lf 13624729795) (lf 3285391) (lf 13624729795) (lf 13624729795))) (node (node (lf 6241394717) (lf 6107603027) (lf 6241394717) (lf 6241394717)) (node (lf 129205167022243) (lf 15772475619) (lf 129205167022243) (lf 129205167022243)) (node (lf 1515689) (lf 210014103650366) (lf 1515689) (lf 1515689)) (node (lf 127007083520195) (lf 3473789) (lf 127007083520195) (lf 127007083520195))))) (node (node (node (node (lf 1597587) (lf 44535120453701) (lf 3441023) (lf 1597587)) (node (lf 12684861589) (lf 14295916691) (lf 12684861589) (lf 12684861589)) (node (lf 4094009381) (lf 1053968771877191842) (lf 4094009381) (lf 4094009381)) (node (lf 11584825526706189451290) (lf 3449251) (lf 11584825526706189451290) (lf 11584825526706189451290))) (node (node (lf 1695903) (lf 120410416455883) (lf 116560447045686) (lf 1695903)) (node (lf 11208532131) (lf 14564270233) (lf 11208532131) (lf 11208532131)) (node (lf 11879702699) (lf 15638012073) (lf 11879702699) (lf 11879702699)) (node (lf 103916399665325) (lf 3195179) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 46732801187861) (lf 14832771277) (lf 128658296356966) (lf 46732801187861)) (node (lf 1368103) (lf 6241869909) (lf 1368103) (lf 1368103)) (node (lf 1482805) (lf 909391) (lf 1482805) (lf 1482805)) (node (lf 12819243169) (lf 3490145) (lf 12819243169) (lf 12819243169))) (node (node (lf 10404368998033204142098) (lf 16040714439) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8560118009301034107016) (lf 6376104017) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12416639157) (lf 1908953) (lf 12416639157) (lf 12416639157)) (node (lf 5704818755) (lf 3482023) (lf 5704818755) (lf 5704818755)))) (node (node (node (lf 13423018121) (lf 119310502125705) (lf 109961363914776) (lf 13423018121)) (node (lf 6375858207) (lf 1531274456545771588) (lf 6375858207) (lf 6375858207)) (node (lf 15906218155) (lf 1612349146651181126) (lf 15906218155) (lf 15906218155)) (node (lf 104466222637210) (lf 3195149) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 10134659219) (lf 129206509461699) (lf 1523770) (lf 10134659219)) (node (lf 15235113123) (lf 12765570287955625000986) (lf 15235113123) (lf 15235113123)) (node (lf 12819226791) (lf 129207851638955) (lf 12819226791) (lf 12819226791)) (node (lf 1564735) (lf 3473717) (lf 1564735) (lf 1564735))) (node (node (lf 810733705035423890) (lf 8707854109071898132676) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 127005338427555) (lf 761933) (lf 127005338427555) (lf 127005338427555)) (node (lf 103915996881045) (lf 131407344877774) (lf 103915996881045) (lf 103915996881045)) (node (lf 855787295642878112) (lf 3424613) (lf 855787295642878112) (lf 855787295642878112))) (node (node (lf 120409073901723) (lf 663631) (lf 120409073901723) (lf 120409073901723)) (node (lf 129204361732267) (lf 193520355377184) (lf 129204361732267) (lf 129204361732267)) (node (lf 12416639129) (lf 3113052) (lf 12416639129) (lf 12416639129)) (node (lf 117111478853827) (lf 3449251) (lf 117111478853827) (lf 117111478853827)))) (node (node (node (lf 630829) (lf 128106595131529) (lf 1376296) (lf 630829)) (node (lf 14966579355) (lf 119311307415701) (lf 14966579355) (lf 14966579355)) (node (lf 15906349229) (lf 128108608413863) (lf 15906349229) (lf 15906349229)) (node (lf 1548349) (lf 3244303) (lf 1548349) (lf 1548349))) (node (node (lf 14161207443) (lf 1053955576194228418) (lf 1638472) (lf 14161207443)) (node (lf 29140078370853) (lf 122610245001371) (lf 29140078370853) (lf 29140078370853)) (node (lf 3288703017) (lf 1062978719843958954) (lf 3288703017) (lf 3288703017)) (node (lf 12819325111) (lf 3342663) (lf 12819325111) (lf 12819325111))) (node (node (lf 100615985504407) (lf 7449862223) (lf 100615985504407) (lf 100615985504407)) (node (lf 1384489) (lf 121510263619740) (lf 1384489) (lf 1384489)) (node (lf 103366241058964) (lf 24696963152) (lf 103366241058964) (lf 103366241058964)) (node (lf 13356277955) (lf 3424615) (lf 13356277955) (lf 13356277955))) (node (node (lf 2214830107) (lf 14027440332) (lf 2214830107) (lf 2214830107)) (node (lf 102816082649251) (lf 811075) (lf 102816082649251) (lf 102816082649251)) (node (lf 1515701) (lf 25636487262) (lf 1515701) (lf 1515701)) (node (lf 116561924366530) (lf 3391869) (lf 116561924366530) (lf 116561924366530)))) (node (node (node (lf 1679533) (lf 1663051) (lf 116560312827956) (lf 1679533)) (node (lf 8191210140627843104918) (lf 972894631594852500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228243499) (lf 1044962122311188646) (lf 4228243499) (lf 4228243499)) (node (lf 4094074909) (lf 3195163) (lf 4094074909) (lf 4094074909))) (node (node (lf 29138736029715) (lf 13758980293) (lf 128657088397396) (lf 29138736029715)) (node (lf 99517413531813) (lf 999920078253801626) (lf 99517413531813) (lf 99517413531813)) (node (lf 97318457409704) (lf 15906472108) (lf 97318457409704) (lf 97318457409704)) (node (lf 12819292319) (lf 3359067) (lf 12819292319) (lf 12819292319))) (node (node (lf 7969822186296669536392) (lf 13893198023) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 128104447402149) (lf 778271) (lf 128104447402149) (lf 128104447402149)) (node (lf 104465954168982) (lf 24696717360) (lf 104465954168982) (lf 104465954168982)) (node (lf 14161600707) (lf 3375473) (lf 14161600707) (lf 14161600707))) (node (node (lf 6241624093) (lf 5704933443) (lf 6241624093) (lf 6241624093)) (node (lf 837765199746654370) (lf 15504007363) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1515673) (lf 3195139) (lf 1515673) (lf 1515673)) (node (lf 127007486189767) (lf 3506557) (lf 127007486189767) (lf 127007486189767))))))
set_option maxRecDepth 65536 in
private def p1835537 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55214fc04b053d 0x76419844498176 0xe1c1fd444b83b6 0x8a227c36f089b) (w 0x8b40f14451872a 0x11560d8837888a7 0x641c7c381071d 0x821cac39508af)) (q (w 0xccc19c81170486 0x116e144800a88b3 0xbf41b2445d8516 0xe261c483d088bf) (w 0xb02230c0710579 0x4cc01542438486 0xf6620183d888c7 0xc9418f446587ea))) (q (q (w 0xbd419644678192 0x11a607e8338865b 0xa235c26708c5 0xe061c0837f05ee) (w 0xc2a0d5c1ab0041 0x100c1e9446d85e6 0x50c0ce814888df 0x11ce0b5816088e3)) (q (w 0x10021d9c38b0765 0x5e41b644758806 0xf441f383bc88ef 0x5a40b042938526) (w 0xf460b3815e877b 0xd621fbc3f907ed 0x11e6200838b07be 0xf321cfc3f3073d)))) (q (q (q (w 0x94c1bb43cd87f2 0x4be097802a84a7 0x57a1dec0cd0779 0xd14188447b836e) (w 0xbcc187431185e6 0x11341dd447d868a 0x120622683ac88ff 0xe72241c4750795)) (q (w 0x5421c2c023070a 0x944129439d8342 0x11be23783ca84a7 0xdbc242c47507e9) (w 0xe2c200837c890f 0x12260ff831a86fb 0x572245c24b03ed 0x334072448d82da))) (q (q (w 0xe2c2008454891f 0xaf2248c37307ea 0x8fc0fb44938506 0x113c1e7449583b2) (w 0xe3400c44978612 0x1266021814a871b 0xdfa1cac3950045 0xb341b7437f87e6)) (q (w 0xd7e13a835e8937 0xf3a24ec27506ad 0x3641ac444d889a 0xe1c1e7830a81b3) (w 0xc2a24fc3fb070f 0x34419044a185ea 0x129614580728947 0xd92253c34306ed))))) (q (q (q (q (w 0x1c18344a98156 0xfbc1eb4307800a 0x12ae13a82e887af 0xd92256c0b908d9) (w 0xc142344307860e 0x12be1fb83c288d3 0xdbc258c48506ed 0x12d624283728967)) (q (w 0xf7a25bc04b00c5 0xd5c20084b98806 0xe2c1fa836e8803 0x6741b9438b87a6) (w 0xf1e1e483c68977 0xe641ee83a50141 0xe5c01143c98046 0xf961f383e4872f))) (q (q (w 0x65225ec0c90639 0x1240a9432f865e 0xe2e1c5847c897f 0xdba1e7c3ef079d) (w 0x113c1dd447d893e 0xfbc1dd444f851e 0xc3c23783088777 0x127e0ec823688df)) (q (w 0x111a1c9c3f10725 0xd821f8c2f305ea 0x15c0af43e987d2 0x21c02844c1837e) (w 0x1152261c15502a2 0x6c40c244018802 0x3340ae4145828a 0xc3417b81ec898b)))) (q (q (q (w 0xe418341ed8616 0xcec00f833c8073 0x634041845885ef 0xfdc1f04083832a) (w 0x12e41e9430786e2 0xcf607e818c8677 0xdc21e9c10b0319 0xb241b74459890a)) (q (w 0x131e056818c8973 0xeaa1dac3f30769 0x4e609c8019071e 0xd5a1bfc37f0005) (w 0xb2421e4307860e 0x10c0cf814a871f 0xb440cf83728087 0xe4e1c98022833f))) (q (q (w 0xeb21d5c097031d 0xf9c1ed43ad87de 0xbf41a5833087b7 0x81c1ab43e78462) (w 0x127e11f849e8993 0x119a1cec1770739 0x5bc26044678602 0x11be179846e8983)) (q (w 0x62001c3830005 0xe6401140198722 0x8e1cd80228707 0xefa1b0c3eb06c1) (w 0xfe41f443918806 0xd861f783608733 0xee21cdc3f3074d 0xfb400143a787e6)))))) (q (q (q (q (q (w 0x661ee80188007 0x8a1c1c3dd0705 0x43c19c40238782 0xc8c1b6410f8662) (w 0x3021dfc2a30773 0xf060aa81530226 0x2e423843dd8092 0xcc4087833e87d3)) (q (w 0xfb600e807287d7 0x6741f4848106e1 0xf7600283dc87d3 0xdc40ce82c90845) (w 0xbfc18d43ef86de 0xa14181836487e7 0xb8c01382e087f3 0xb8e182836485c3))) (q (q (w 0xd54201c02505c9 0x6c41bd442384d2 0x133617a83088997 0x10aa267c09700e5) (w 0x3fa268c4cb094e 0xa41308339021e 0xce60678320821f 0x134e09681310161)) (q (w 0x9be139826f0729 0xcd2041c0fd0105 0xb6c22040ef81de 0xe8e1d180a084e7) (w 0x6605080190749 0xe521ccc3990809 0x80a1cac1b50366 0xb1c14844d584ce)))) (q (q (q (w 0x522163c0450523 0xbc20a4c199016e 0xd0c1ab42f18142 0x50c0a444d784ea) (w 0x1366130849e8293 0xbb226dc0b90619 0xb403342ed8142 0xe7c1cd80eb030e)) (q (w 0xc14079833289bb 0x5fc0b8840c81e7 0x137e0f5830c881b 0xba2270c3430889) (w 0xa041bf44e384a6 0xbe41c0427f84fe 0xe061a1842486ff 0x532271c2dd09c5))) (q (q (w 0x139e05c84e5808e 0x2dc03380410299 0x29419480eb0026 0xd841d981850306) (w 0x50c1fd83f5075a 0xb3c00c82ee814b 0x6616e84e304a6 0xcaa194c2a50821)) (q (w 0x115c26e822105f6 0xdd41cb84510006 0x6d40a1819d05ba 0x2dc0a642218366) (w 0xbee05c814c816f 0x13a622b801908a1 0x10a226c44d06e1 0xdc2021c19f0902))))) (q (q (q (q (w 0x12141bd419f833a 0x120616482db0976 0xbac1c9807b0745 0xb341c743a389c6) (w 0x6d40d98450871f 0xbc613782f089c7 0x66e0a1819b0931 0x12660408031009d)) (q (w 0xb02137c26f05d9 0x9c41ab42ed812e 0x12ac03e82ee89d7 0xa2c1b2407d84ea) (w 0xbb617682ba89db 0x2de0a18199016d 0x5940cd814908ad 0xbbc03e80a08333))) (q (q (w 0xa9c1dc407d84ea 0x66e0b283e88143 0x1372177c3f7033d 0x53400b801505f2) (w 0xeb41d981ed0616 0x67c1fd83f5079e 0x81427183b50172 0x6d4146819d0286)) (q (w 0x2dc22b40178366 0xb14167829d007a 0xee61e482eb05f3 0x5340c380b501d5) (w 0x4c0a1807b00ee 0xee416882eb00ef 0x6d40ce84e30736 0xeb41d983c70366)))) (q (q (q (w 0x67c1fd83f507fe 0xa0c25383470652 0x66c22c837b06ee 0xfdc1f7407b833a) (w 0x12bc17443b9880a 0xe9403e43e98976 0xb2400b83830872 0xffc1e381b3036a)) (q (w 0x1dc1e4401787de 0x5c271839b05d6 0xffc1d683b3078e 0x6741f783fb07ea) (w 0x6d4253807b0336 0xddc1a3837b0366 0x88200bc07b0772 0xd6a01fc03f016a))) (q (q (w 0x1de09b83af07ca 0x1ee27183950332 0x138c1ca807705f1 0xb44167837505ba) (w 0x12b4221407785ce 0xd5c13a8437077e 0xfec1fe83cf07ca 0xdd420680770976)) (q (w 0x1de19482830362 0x11d41e380b709d1 0xfec1fa83ff075a 0x1f60ce834906e2) (w 0x52c0a680db06b9 0x101c20483ad07ca 0xa7401e807d06f2 0xb1416782d105ce))))))) (q (q (q (q (q (q (w 0xca416f819d0286 0xb405b80ea80fb 0x2d40a640018002 0x19c009807901d6) (w 0xe0c1d483a10002 0xde41a483430046 0xecc23a81850306 0x12ec1fd83f5075a)) (q (w 0xb6c0ce814300fa 0x66c03b82dd05be 0x600b82730506 0xb4416783470729) (w 0x5405c81ec8027 0xed41d2826f0956 0x6d41a384e30706 0xbaa00ac3770366))) (q (q (w 0x6cc0da80190792 0xf3c009801509ce 0x50c0ce83fb075a 0xf1c1fa847506ee) (w 0x10ea009c19f07fe 0x2dc1d18015859a 0xeb40d981b50026 0xf1c1fa847507f6)) (q (w 0x4e0cd819f07fe 0xb7416782e700f5 0x50c0b2804306ea 0x52c0a4803e802f) (w 0xeb41ed83b308e2 0x12ec1fd83fd07ea 0x10c16d819d002e 0xbc200bc14302ca)))) (q (q (q (w 0xe0c1d283ff078e 0x6d402382dd0366 0x75414740198976 0x3a413f800306c2) (w 0x11c03381870032 0xe5c1cf82fb0082 0xb740d981b509c6 0xeb41fa83b30776)) (q (w 0x50c0ce84bb07f6 0x5c00a843b05b6 0x11641bd40038026 0x2d42724013833a) (w 0x294140827f00ce 0xe0c22883a90742 0x6141fd83ad0046 0xfd41d981830242))) (q (q (w 0xfd423a83790286 0xb7421d82cd0976 0x12040ce801305be 0x108420b80010006) (w 0xaf424c82a08003 0x4e11f81f28007 0x364236401783b2 0xd0c1bc40198622)) (q (w 0x129c1a284468047 0x2e4250403f86ee 0xfd41c882ac8083 0x3340b980e28087) (w 0x9540478450808f 0x1de180800a80cf 0xcec1ac407985fe 0xd14091811d0622))))) (q (q (q (q (w 0x1fc082845680f7 0xdbc1b8807b00ce 0xe2423a83fd06f2 0x9c410383090796) (w 0xd14179835706b2 0x19e22b806680fb 0x41c0f4807f00f6 0xc241b7837106f2)) (q (w 0xf3c1fb847508da 0xbcc1f183e107be 0xc2203ec07d068a 0x10241e783e50992) (w 0xbcc03e8377080e 0x1fc09c407d868a 0x41c11d811b014b 0x641b7837106b2))) (q (q (w 0xf9423683090622 0x10241e783d707ee 0xd141798407080a 0x9540e981fa8033) (w 0xff4173836e816b 0xedc05a83090712 0x23c1798357070a 0x95403e837900f6)) (q (w 0x1f61a2801906ee 0x19a05ac16b02b9 0xdc411d807f020e 0xfdc236830906de) (w 0x1f41f183e1079e 0xde403d837705e6 0xe4a033c3450032 0x1fc083838d04a6)))) (q (q (q (w 0xf8c236837106ae 0xf5c11d83cd07ee 0xc3c237838b07aa 0xddc047807b00ce) (w 0xbcc1a2801906f2 0x19e1e683e08033 0x1ee0c7810d0329 0x1f61fd83cf0611)) (q (w 0x54a03fc27d058d 0xb02047c17b0096 0xc8c10140b784c2 0x36e07d833281b3) (w 0x17e02f80a300b5 0xc82051c2830541 0xd0c19640e981aa 0x3ee192836c81d7))) (q (q (w 0xdca082c27d0521 0xc9402341078596 0x4360498058808f 0x36e17e834d01b5) (w 0x54c0ab81790181 0x42e08580fe8237 0x4760aa80330985 0x2de14180b70925)) (q (w 0x82090c32508ed 0xcda091c1a70352 0x1c028413781fa 0x4e22580128273) (w 0x16a0a1c04b0539 0x16e0318061005e 0x7ca030c4c701a9 0x19c184414983b6)))))) (q (q (q (q (q (w 0x19e13a81eb06ae 0x7da0a5c0710581 0xb2c1b7414d83b6 0x60e038819282cb) (w 0x6160aa802f0985 0xd5a0c3c2330575 0x11820ccc25104ae 0x5b4262419b8516)) (q (w 0x69e1448364833f 0x5420d4c0a70181 0xdc418581970166 0x29c26141b385ea) (w 0xb2417441b5800a 0xf40a941d385b6 0xd408641d5832e 0x436244802a806b))) (q (q (w 0x4da085c0a90215 0xc0419c4137860a 0x43e134810e83d3 0x20f6c2f50655) (w 0xa41a84147828e 0x20401041fb869e 0x886098802a840f 0xb5a11dc09908d5)) (q (w 0xb0c15d80850496 0x8f413b4085892a 0x834127423d84b2 0x6c16b420b8416) (w 0x2e605c8414841b 0x38a128c241046d 0x1ac0c942538192 0x95e003805884ab)))) (q (q (q (w 0xcd4182812b01fd 0x4b407f42598662 0xb02137c3370662 0x2741d5427185a6) (w 0xc7c11d831c84ef 0xa9c006423b82c2 0x86e191821d0436 0x45608b811502b1)) (q (w 0x45e16a82d30041 0x3d413fc06b0041 0x632140c18d031e 0x6dc0ae428f81e2) (w 0x6940d180208523 0x3e607c802a834b 0xc7a156c0190885 0xdb2163c31d09aa))) (q (q (w 0xb3e19382a302e6 0x82168c28b0015 0xaf415d806b0456 0x6ae0d681aa85a7) (w 0x11ea0b0c0cd02c1 0x6c060416f82de 0xb5626180510183 0x1312044c08900a1)) (q (w 0x8cc13742dd82d2 0x6fc0de802a85bf 0x9a404e8462837b 0x67e11d819e837f) (w 0x582173c1b7031d 0x125410e416d82da 0x94e05d8252843b 0xa0c05b849f0581))))) (q (q (q (q (w 0x61e144818685d3 0xcc212ac12304a9 0xb3422742eb849a 0x120c18442f18876) (w 0xd9217cc37b05e7 0x7ec13542fb8602 0x6bc17c41fb826e 0xc8c0fd83f105b2)) (q (w 0x7d412281370412 0x240f281f7092a 0xe7402d804e8613 0x4640e281c7036e) (w 0x85c14e84a9004e 0x89c0f980210426 0x62c00480050576 0xa0c05b818900d6))) (q (q (w 0x5e40a8404f8612 0xfc4179803e80b7 0xb641308137007f 0xa0c17d81e5009e) (w 0xfc417c404f8612 0xb6413482590233 0x7c0398323057e 0x7dc24a81f5003a)) (q (w 0x2400281af03ca 0x5420c4c04f004e 0x84c14e41c582ce 0x7403980b6838f) (w 0x624004800503e6 0x1ca17cc027009e 0x6421843098102 0xc2414e430b8002)))) (q (q (q (w 0x9c1418005016e 0x13c0c482f90426 0x27404a82be809f 0x1cc17282be8313) (w 0x12540c4801d000a 0xbe6027800903ee 0x4ae099812b0665 0xc3e1bc83450885)) (q (w 0x1bc188c1b90055 0x274188432d857e 0xbe40278495065a 0xcb607b80b085f3) (w 0xc2400e81c703e5 0x2400282e900e6 0xce601282f90506 0x4ae19c83050255))) (q (q (w 0xce604e80950925 0xbe419c812b0055 0xce4188412b809e 0x13e095804f05f2) (w 0x4ae10481d703e9 0x826108824503f1 0x7d40fc800707d9 0x91601883088423)) (q (w 0x79417cc3230231 0x84415d82d9035e 0x1254027845d0582 0x59c1e04309804a) (w 0x125422e82c082cf 0xc9c1e0830a8623 0x84412281710646 0x12540c481c10622)))))))) (q (q (q (q (q (q (q (w 0x6e4108c04f0612 0x66c22d82ba8613 0x1c40054311892a 0x7d21a4c2c10677) (w 0xbe616c81e505f2 0x9a408c832501d1 0x6dc17c802b03b6 0x6bc0f2831105b2)) (q (w 0x12540c4812b009e 0xd22074c3090422 0x127c15d411985a2 0x84607482830052) (w 0xb4614e824505d1 0xa0c19180170575 0xfc4179830e85f3 0xbce0d781e505f2))) (q (q (w 0x2e600080b90835 0xb4619c828305a1 0xc3405981550171 0x2e61bd8407079e) (w 0x5c405c8325007d 0x6bc0f282d1052e 0xb9201fc2f305b2 0xce401f81c10052)) (q (w 0xce401f81c10422 0x764005403f81d2 0x2c0ed83648173 0xa0c01f82e900e2) (w 0x10ba01fc04f01d2 0xa2c0a540e98002 0x70601582610297 0x2e60cd80b90575)))) (q (q (q (w 0x3be09980ef04b1 0x5340ecc01f04b1 0x117415d810f04d2 0x12540c480ef0056) (w 0x9141728492821f 0x3bc0098213053a 0xce414180290266 0x3be027803f021e)) (q (w 0xaf400b8245038d 0x7ca0a6c2830576 0x9ba009c01303b2 0x1cc00e801b0292) (w 0x2a039c0170582 0xa0c03981d983de 0x13c01f810f0672 0x9140e3801280e7))) (q (q (w 0x1c01580b704d2 0xce4141814d00e6 0x3bc027803f021e 0xd8c0c58336800f) (w 0x2a009c2bb057e 0xb02039c1330896 0xcc419a83630316 0x3bc134802a81df)) (q (w 0x6240a5801300e6 0x1c01f804f092a 0x1ce0cd800a8027 0x1c01f804f030e) (w 0x6260dc8006821f 0x76400b81bf01dd 0x6240e0803f009e 0x4c19c8007021e))))) (q (q (q (q (w 0x4e0918156800f 0xb0a01fc3f706dd 0x2f4005404f8512 0x5241b240ef82b2) (w 0xee01d800a821f 0x2a0a4c2e30015 0x51c20f40b18162 0x76c0d34159885a)) (q (w 0xfc202830e8313 0xfc403e403f835e 0x7cc191803e80fb 0x624003824b058a) (w 0xfe0bb8152800f 0x6fe1a28343088d 0x17a0e3c4cd0855 0x91202fc06307ba))) (q (q (w 0x3cc0054097812e 0x76615e82070062 0x25e15d80970581 0x5340ec802506a9) (w 0x53615d8231053a 0x3fe19a802901fd 0x766198812d066d 0x2a0edc02f0015)) (q (w 0x11720f7c02b03d2 0x884058420789a6 0xafa058c0f90666 0x10b2049c09b0126) (w 0x129c2194211859a 0x15c015425989a2 0x5440bd805080af 0xd9c14e415782ae)))) (q (q (q (w 0x5c0f9824b012e 0x9c122426f8506 0xa0c04b82e9093e 0x91619182ac812f) (w 0x34c0ae42d183ea 0x2c21180f281a7 0x1340108049029a 0x7c41098283053a)) (q (w 0xa0c14e809705a2 0x45a04bc21305a2 0xf7404b829901de 0x7c419381770356) (w 0x25e193830b05a2 0xb9400280ff0071 0xb041768423099e 0x7c12582830576))) (q (q (w 0x25c00b81f3003a 0xa4201403985a2 0xe4191826e812f 0x4dc005403985a2) (w 0x3ce196802a81df 0x10fa06dc0db0055 0x2a40ab40ff859a 0x7400581a1031a)) (q (w 0x1c24a814b03ee 0xe720a6c48b0072 0x53414183650156 0xa74024800b0072) (w 0x2a0abc14d0506 0x5541b2814b0156 0x84c14b836b002e 0x534141803902ae)))))) (q (q (q (q (q (w 0x48c1e98012802f 0x5c1258299022e 0x4e01c8007029a 0x7d200bc0fd0329) (w 0x7ec07940ab8646 0xd8c0c784c7056a 0x71c0a0842081e7 0x1641e7836102be)) (q (w 0x7341b8806307f6 0xa2c13d80f3032e 0x6fc258406387e2 0x65c079c2d906e2) (w 0x18c037818f057e 0x82401c800706d2 0x85c109812b092a 0xc9c062801d00a6))) (q (q (w 0x2c00981f7003e 0xa0c0fa828b0156 0xa2c24a80ef03ca 0xc82009c0390506) (w 0x11e2029c26504d2 0x652031c4a70686 0x48e01580ef80de 0xaec15e823f04fd)) (q (w 0x52e26c81188257 0xcba0a6c2b7031d 0xadc00b4157856e 0x53408c4137826e) (w 0x1cc0038039067a 0x1ce01c8007067a 0xe4009815706c9 0xe409b8119000e)))) (q (q (q (w 0xc140584137800e 0x1bc08982310016 0x66c15d82bd05a6 0x4c01c8073026e) (w 0x2be057836480e7 0x2c626c8119031a 0x2c405c828f0255 0x1cc0098039000e)) (q (w 0x52c17d80f2800f 0x4c0038073032e 0x1f41b840b18072 0x65c05880b905f6) (w 0xe40f28073000e 0xd0c03340078026 0x136c20c401385ea 0x13342124039899a))) (q (q (w 0xe61fd83cf0072 0x1a039c2cd084d 0x9a41a940078312 0xac403d811680fb) (w 0x3ce0d281908163 0x10d208cc32303f1 0x1bc161412b84ea 0x43a09bc2890056)) (q (w 0x92c08c82830646 0x832003c2ad000e 0x8b4015410f803e 0x22c12082d68233) (w 0x1ec0c782c3022e 0xaea0a5c0710336 0x820a6c2c5043e 0xaf415d806b0452))))) (q (q (q (q (w 0x121c1bc41578512 0x6460e0819a8313 0xa7a0dfc1170925 0x15400541c18506) (w 0x7c622a8428838f 0x6ca0f9c1bd02bd 0xa020d9c3cd07ee 0x6ec01541f7834a)) (q (w 0xc1404141b98372 0x7e612a80208107 0x7ee004830305bd 0x82615d84a5057d) (w 0x2a08ac115022d 0xa2c0a5420d8106 0x84e00a836e8297 0x8da10bc22b05d5))) (q (q (w 0x29c005421f84c6 0x5ec152805e845b 0x76c1e0405f8096 0x92e242849a847f) (w 0xcfa024c0490015 0x1c14d424d849a 0xc4040805084ab 0x20608980208063)) (q (w 0x42e0ec810b066d 0x81a089c1cb01cd 0xa0c13841d986c6 0x9be18084a2840f) (w 0xddc0d783410105 0x43c126427186f6 0x4de119813684ff 0x90a140c07b0201)))) (q (q (q (w 0x2a121c33f049a 0x94415e428f82ae 0x6c19f42518586 0x9c09b401b803a) (w 0x5c0054137804a 0x4de09b806f0296 0x66c07b80ed051d 0xe62147c19501db)) (q (w 0x8a412742998282 0x49e093818c8537 0x99e18e8267063d 0xa76131825f0635) (w 0x88618f82210635 0xa7e1b6820f01c9 0xc840f780ad01dd 0x33c056812281df))) (q (q (w 0xd0c21f40cf863a 0xab40cd80788247 0x20c1a6802a83df 0x63412780808107) (w 0x3b40ec806b0572 0xd940778353051e 0x206156800b03ea 0xc7c18d813106a5)) (q (w 0x36e09b80da81db 0x66c1a581870419 0x10741c080668263 0x46415d4067883e) (w 0x46601480270512 0x116a106c27f07cd 0x66c15681370106 0x80c040408386ca))))))) (q (q (q (q (q (q (w 0xd94144819b04f2 0x392040c08305ee 0x82c062813782fa 0xae40d081a50346) (w 0x764096828f031a 0x33c18c83530252 0xbdc040832301da 0xd9414480830016)) (q (w 0xc82040c19b055a 0x9bc19281a500c2 0x98c14e822704be 0x96c18d40618052) (w 0x131c0d2824f04ba 0x7ac21d408384ce 0xdc4062c039086e 0xc820d1c1970342))) (q (q (w 0x766127825d04b6 0x131c0c680f10042 0x7d404183250346 0xe41b840f185ee) (w 0x131c0f2839d032e 0x99c0418467045a 0x1ac078832303fe 0x2c17b8061057e)) (q (w 0x7bc04081310232 0x36a01cc2ad0336 0x18601c82ad04fe 0x5f4065813b01c1) (w 0x206062836e80d7 0x20e0a581a70015 0x4b40ca82b305f5 0x31615680cf06a6)))) (q (q (q (w 0x3bc0c6812d06a5 0xc9419182030346 0x1840418009018a 0x18601c82ad0296) (w 0x114a041c0790559 0x2c04280c58402 0x36e04182ad08ba 0x91c0d181ff0435)) (q (w 0x122c26380c9034a 0xacc1b240f18012 0xc9419181a3031e 0x83406d80f104ce) (w 0x52c041803900c2 0x11ac18e4039855a 0xe2030c221025e 0x11741b240838372))) (q (q (w 0x8c41a5846881b7 0xde414c806681e3 0x3fc03982f50686 0x5fc05040678102) (w 0x86c0f282f080e7 0x19c0ff810d04ba 0x99c06480a7073a 0x3c413d8029004e)) (q (w 0xacc0ec4081855a 0x2a40c981f90572 0x19c1ce80bd014e 0xc8c05582f70346) (w 0x9ec0788081064a 0x36c00481b706ca 0x20c01c81af055a 0x40404581828073))))) (q (q (q (q (w 0xb0c120810f05ae 0xbf400580710336 0xe41b182ff0602 0xa615680830052) (w 0x940dd835301dd 0x60a01cc009000a 0xa040ca40678202 0xc8c10181e88103)) (q (w 0x3dc0ca80610266 0x9a418d40618056 0xa4172808384ca 0x31417240a9855a) (w 0x14c17380d48157 0x1c417280970346 0xc9401480ab0016 0x2a417b80070646))) (q (q (w 0x2ae15682fb055a 0x14c05681a30325 0xa2c15a800b00c2 0xc9419180ab0512) (w 0x14e01482ad0152 0xa2c00580f105c9 0xab402983650512 0xd0c25940538052)) (q (w 0x3640674061888a 0x9c1a980090072 0x941568081004a 0xa4029809d00de) (w 0x2a625a83768073 0xbb419882c50682 0x1ec0cb822b0486 0xe416c827703ee)))) (q (q (q (w 0xa4029809d00de 0x27401c801708ba 0xe6014805300de 0x19a029c0250101) (w 0x64404081c3021e 0xa404b800b00e2 0xe417e830105fe 0x2740294067855a)) (q (w 0xc0417e806700de 0xa615680290072 0xf0201cc17b0141 0x774110406785aa) (w 0x5cc0cf4071853a 0x1c1b64097819a 0x454152817b0382 0xa0c0a1804b02f6))) (q (q (w 0x12ac20e4007854a 0x28617f83648097 0xd92055c1dd07e5 0xa0c00140ad8506) (w 0x2f60fe81e28007 0x33e195846506e1 0x99a06ac23d0439 0x117206cc3010192)) (q (w 0xc041e040ef897a 0x43c12681fa81e3 0x436037825081ef 0x39208ac34303d9) (w 0x30a065c0cb0276 0x38e07280e3027a 0x8da072c09b05c9 0xc9404b4119853a)))))) (q (q (q (q (q (w 0xb1a096c2fd012f 0xa24145800b0192 0x984072412f86c6 0x3960b082bd0582) (w 0x19e1e0802f00cd 0x19a054c1970151 0x5dc05a83d101a2 0xb1c0ef831e8263)) (q (w 0x4ee19281468267 0x4961bb812506f5 0x2a034c0690581 0x44a0a1c287050a) (w 0x10a2089c175064a 0xd4a0a3c42f0362 0xc820a5c31d04ce 0xaa206fc31b01be))) (q (q (w 0x3f40c940bd817a 0x59423f810481fb 0x10f409581d282c3 0x5d616d84b282cb) (w 0xfdc08281d5020d 0x4161e283c30776 0xb1a021c04306dd 0x1002083c0090602)) (q (w 0x49c09f417b8686 0x49c084818c824f 0xe1c1f14109839e 0x4fe1b18096824f) (w 0x87c012807900e1 0x462038c26306a6 0x1c603880ab00ee 0x100203bc1790891)))) (q (q (q (w 0x10b409584270246 0x10dc00984448157 0x2fc0d5805a8027 0x116412c401f803e) (w 0xd040a381888233 0x89c127826b058a 0x46416c809f0056 0x3c1078219042a)) (q (w 0x44c03581c3039a 0xef401880870042 0x16c0c28155032e 0xc9417b81790052) (w 0xae00f82ad0242 0x10bc00a83430921 0xb7400ac429088a 0xab401481970386))) (q (q (w 0x6c4011844480b7 0x10141fb821280d7 0x11f2035c06b013f 0x1ac219821105ea) (w 0xac05980290852 0x16c08d802f077a 0x7e156801f000a 0x2a015c22900e1)) (q (w 0x21405e402f80ee 0xbc14480790242 0xac156801f0062 0xab41928031005e) (w 0x144017405b803e 0xc94038802b003a 0x13c0174051855a 0x14402d82bf0112))))) (q (q (q (q (w 0x94c005402f803e 0x3b4154820f03fa 0x7c03c802f0106 0xab4192812102f2) (w 0x4a40078136803f 0x364064831d06a6 0xa7a017c2ad064a 0xd4c094802f02fa)) (q (w 0x3640648467063a 0xab403c83250016 0x10bc0ce8420805f 0xc7c0668015802a) (w 0x540b980fa809f 0xa402781fd0552 0xab403c801f064a 0x131400a402f805e))) (q (q (w 0x7c15680290392 0x43c072404f82fa 0x5b407080350186 0xc940148015019a) (w 0xa2c002801f055a 0x56027817d005e 0x11c24781110185 0xbe00980aa803f)) (q (w 0xd61568029012e 0xd403c805502d9 0x541568029005e 0x56156801500e6) (w 0xbe152818101f5 0x7a01ac17d01f5 0x38a00fc32502e6 0xd7c21b4047820e)))) (q (q (q (w 0x55a027c3b107ca 0x60c031800b05b2 0x56c0d8842f088a 0xa8c2148141009e) (w 0x58c194404f822e 0x404210804f0852 0x32c09a813d0396 0x5f402380c9018e)) (q (w 0xc94151802f001e 0x292027c015006a 0xdbc1ac84eb023e 0xf841bc80eb06e2) (w 0xf3423a83d907fa 0xd0c25083cb0712 0x40c1518437088a 0x13c07380b30186))) (q (q (w 0x5f402380c901ae 0xd4151802f001e 0x11c0668325002a 0xa8c007832502fa) (w 0x11e00a802f006a 0x542027c4bf00f1 0x72c027814b01ba 0x31413c829a80a3)) (q (w 0xa0c02682970042 0x1f406f404d822e 0x13405181d70576 0x45c141800b0056) (w 0xae25f804f017e 0x28c0f2844d0619 0x45c0158197029e 0x14407380b3017e))))))))) (q (q (q (q (q (q (w 0x5e412982f70196 0xd4151800f008e 0xae00a8325005e 0xdb201ac2c902e9) (w 0x17a023c17f054a 0x13b40a4404d8022 0x12ac16d841280a3 0x1140b04055881e)) (q (w 0x11621084410822 0x1d202cc00500b1 0xdc0054005800a 0xce019800a806f) (w 0x2e2005c06d0015 0x2c029405b88ba 0x14e0a183648017 0x17e17f830103b5))) (q (q (w 0x8cc04182ed05c9 0x162031c051030e 0x3440ae84730132 0x73425b405982d6) (w 0xbc152808f0022 0x142008c16b077e 0x30409c405185fa 0xd941e0811d0066)) (q (w 0x1ae05680288067 0x3c2036c27503a5 0x12618082ff0092 0x8d201cc0390099) (w 0x136199833704c6 0xca002c0950009 0x12ca038c16b00b2 0x1d62708273071e)))) (q (q (q (w 0x5dc1b781b301fd 0xddc202807787ee 0x43c15f407989c2 0x7fc0a881a901aa) (w 0x6f40e1803108e6 0x164098816700ce 0x1dc20284550852 0xa4217807905b2)) (q (w 0xab4039800d00ea 0x7c2006c4e102ee 0x9cc014842f00e2 0xca018c37705fa) (w 0xc41a0831d036a 0xbf40bb836d054e 0x914156800d013e 0xa54016837e801b))) (q (q (w 0x79c112402d892e 0x11441d3802d0472 0xdec0928347011a 0x11d41fd83bb06ee) (w 0xb6157836f07ea 0xc6069805702bd 0x21c03482330075 0xb02019c45d0116)) (q (w 0xee22e805b09b2 0x4ca02bc0b705c9 0x17c0a9405b86c6 0xb740b483bd0476) (w 0x129c016405f819a 0xdbc1fa84750722 0xb6165827d0086 0x82021c3410151))))) (q (q (q (q (w 0x1ec11580170066 0x2a00bc06f031e 0x2740378195015e 0x2e1418027021a) (w 0x26c058801705d9 0x2e0058283013a 0x2c0df81bb00f5 0x3d4079400b80de)) (q (w 0x8cc1768207022e 0x6ec005806f0506 0x1bc01281bb0102 0xea004c00b0012) (w 0xb3c007400b8676 0x3e09f82fb003e 0xf8200bc00d01d1 0x111427083590366))) (q (q (w 0x3dc0c3401f82ee 0x29c006805a8043 0x5441b280db0176 0x96156817705fa) (w 0x10dc0d983e109ad 0x5dc222802b001a 0x137a019c0190886 0x9ec21d81eb0526)) (q (w 0xd9421b803d0166 0x94191803f02a2 0x110c0bb803305fa 0x65c06740258032) (w 0x24427581cf0446 0x1c1df8257086e 0x6640bb82730556 0x4c095400783a2)))) (q (q (q (w 0x34411f8007001a 0x6bc1d380b507a2 0xd5c0f8802309c6 0x4d41f084050332) (w 0x40bb801f0366 0xac22282f509c2 0x1e00c844304e6 0x360bb804906c9)) (q (w 0xff408a814d06dd 0x1041e5838907b2 0xa4141800d0842 0xac20b8007085e) (w 0x110c13982d9088a 0x117c15640078032 0x661398283001b 0x3e424884c10851))) (q (q (w 0x42c19b8341023a 0xb1413f821707ce 0xd940bb8029085e 0x65c15682fd01b6) (w 0x9cc01281ab0456 0x7cc0a28428803f 0xafc013809300ca 0xfd41d9801f0412)) (q (w 0x6b40d583710456 0x10bc0bb8025032e 0x7e16c82730052 0x115422f834101dd) (w 0x10bc177840505fa 0x9cc15683250052 0x9609f80508047 0x3a401280230851)))))) (q (q (q (q (q (w 0x7c21082ad0042 0x6416c82730052 0x52003c0070033 0xa400b82ad025a) (w 0x10a412584ca802b 0xa34014842f000e 0x110416d802c802f 0x1fc0254017802e)) (q (w 0x7e220805505b6 0x1640d7806707a1 0x74a010c16b06f6 0x804135826d020a) (w 0x71c22082e1045e 0xc417e80d101b6 0xd0427083d1016a 0x841bd8377035e))) (q (q (w 0xab400b816b000e 0x861668487051a 0xb7419281c300bd 0x8600b82ad0042) (w 0xbf41fa84e106f9 0x6bc0de826706de 0x3342468325019a 0x424021831a8047)) (q (w 0xc40e3805d0402 0xaa4000842f02de 0x5c40ae80d106da 0x8416680070046) (w 0x112000c017051a 0x840008073002a 0x182000c017051a 0xb34003800105fa)))) (q (q (q (w 0xf1c018801e8003 0xfec1ff826b0776 0xfac19884b90492 0xc8c1b2803703c2) (w 0x11ec01482e10882 0xc5c189831501a2 0x8c07481710522 0xa3416680070042)) (q (w 0xc8c0098001002e 0x6dc07440018002 0x5c00380210046 0x61568001059a) (w 0xb6c03040138876 0xbc00740158592 0x5e0a1800c801f 0x7e00b81c301f9))) (q (q (w 0x1400e801b0099 0x62c17183050506 0x1600b801f07f2 0x65c00c845904e1) (w 0x140068143067a 0x1102002c0010876 0x13c270806b006a 0x4c00281a102ee)) (q (w 0xa9412a8046801b 0x28400540178506 0xc24c80568017 0xbec00b800b0542) (w 0x4c00282830012 0x542204003801a 0xbdc03082c50006 0xe1568007000a))))) (q (q (q (w 0xbc01c400581d2 0x5dc07440098022 0xc15683bf02fa 0x1082005c013086e) (w 0x10bc265840505de 0x1272006c0070006 0x342144011824e 0x161568005001e)) (q (w 0x10fc16282fd00c5 0x4ec25383e9025e 0x1014003816502b2 0x107c09582ef0786) (w 0x814001842f0002 0x600282ad0016 0x10a40cb80b30389 0xbd40bd83070022))) (q (q (w 0x4001842f0686 0x16222800b04ea 0x4c14182ad08be 0x2402c8052801b) (w 0x1415682fd0002 0x1b400540018026 0x102c1e3800d0882 0xc21781b106f6)) (w 0x8429000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1835537 : (runProg 5 (evenMask 217) (s1835537,get4 s1835537 0) p1835537).2 = 0 := by rfl
set_option maxRecDepth 65536 in
private def s2438119 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342701) (lf 286739) (lf 286739)) (lf 129205167055019) (lf 44535120453701) (lf 6644342821)) (node (node (lf 117110136316053) (lf 128655343566906) (lf 117110136316053) (lf 117110136316053)) (lf 3557187603) (lf 5436465223) (lf 7584194637)) (node (lf 10805813403) (lf 12416524441) (lf 121510330671253) (lf 132507192074417)) (node (lf 99517413531813) (lf 105015911309487) (lf 123709890977949) (lf 3162383))) (node (node (node (lf 368669) (lf 128653061865496) (lf 368669) (lf 368669)) (lf 11879686315) (lf 128106595131529) (lf 1071984270166999206)) (node (node (lf 100066162573463) (lf 123159530176596) (lf 100066162573463) (lf 100066162573463)) (lf 270245118056103956) (lf 16040714439) (lf 1135039063399170220)) (node (lf 4228112411) (lf 105015911211163) (lf 1117015867454554312) (lf 136904768684216)) (node (lf 96218610196643) (lf 1548449) (lf 9298167940976811278492) (lf 3293473))) (node (node (node (lf 1812111379) (lf 136350717116456) (lf 1812111379) (lf 1812111379)) (lf 7449468971) (lf 120410282221763) (lf 1925227)) (node (node (lf 7969822190145161576596) (lf 131956025983066) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107859607) (lf 123709085556937) (lf 110620845065368920025317422)) (node (lf 53328528777241) (lf 12685107381) (lf 121510733439179) (lf 17114587327)) (node (lf 26940786647049) (lf 15235375299) (lf 1008928926708908190) (lf 3211577))) (node (node (node (lf 29139004465171) (lf 109963377180726) (lf 29139004465171) (lf 29139004465171)) (lf 62125695672361) (lf 6241755205) (lf 131407411765419)) (node (node (lf 120409073868947) (lf 136355146301546) (lf 120409073868947) (lf 120409073868947)) (lf 11511025036863824265240) (lf 14698569923) (lf 140203773452495)) (node (lf 11476983971) (lf 1564735) (lf 51133398294605) (lf 3187075)) (node (lf 8560118009301034123428) (lf 116561655931074) (lf 1859683) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 1053944578930204834) (lf 43985364631560) (lf 6577225764)) (node (node (lf 954862087519248530) (lf 139650460008506) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959840803) (lf 7449731147) (lf 8389501005)) (node (lf 10805813397) (lf 1531963) (lf 972894631594852500) (lf 16175145169)) (node (lf 98967590600869) (lf 140200551833775) (lf 139103053766861) (lf 3293455))) (node (node (node (lf 1417373) (lf 139648178307096) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 7969930299079227113608) (lf 132506789404873)) (node (node (lf 252219172996694036) (lf 136353669906516) (lf 252219172996694036) (lf 252219172996694036)) (lf 103915996881045) (lf 53331750412361) (lf 62129856929839)) (node (lf 10805829787) (lf 103366643761306) (lf 1117015867454455960) (lf 8389492796)) (node (lf 127005338443943) (lf 5033730115) (lf 69825498701903) (lf 3309861))) (node (node (node (lf 5570224147) (lf 102266661453876) (lf 5570224147) (lf 5570224147)) (lf 11879702699) (lf 129206509461699) (lf 495455339820105802)) (node (node (lf 1269787) (lf 126458870415456) (lf 1269787) (lf 1269787)) (lf 101167352037526) (lf 1080987069898670284) (lf 132507192090831)) (node (lf 10805813401) (lf 103916399665325) (lf 122610245001371) (lf 17114734817)) (node (lf 252224121671548936) (lf 46734412128323) (lf 1843297) (lf 3277117))) (node (node (node (lf 46731190542357) (lf 123157516910646) (lf 46731190542357) (lf 46731190542357)) (lf 97318524526761) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 981886983952621714) (lf 138554572243056) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614297269) (lf 51132995624981) (lf 8855513644349823500462)) (node (lf 1351717) (lf 69823216672815) (lf 68725718605853) (lf 3326211)) (node (lf 8560118009301034107016) (lf 56629748359235) (lf 811043) (lf 3342667)))) (node (node (node (node (lf 40134926082057) (lf 98966247473176) (lf 40134926082057) (lf 40134926082057)) (lf 4094009387) (lf 110514274869385) (lf 60480052543558)) (node (node (lf 1252017190694215698) (lf 123158724870216) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 33538661834789) (lf 14027448523) (lf 132507057873101)) (node (lf 14832345237) (lf 279256166205636650) (lf 136904298930389) (lf 811059)) (node (lf 56628003282983) (lf 1564861) (lf 123709890928797) (lf 3277077))) (node (node (node (lf 385055) (lf 109962437656616) (lf 385055) (lf 385055)) (lf 15906349229) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 119307280507029) (lf 1835104) (lf 119307280507029) (lf 119307280507029)) (lf 103366241058964) (lf 62128917192777) (lf 69826572574799)) (node (lf 12819095707) (lf 33539064504349) (lf 51133398278171) (lf 139104060407996)) (node (lf 127005875298467) (lf 13356277955) (lf 12913153249393756454942) (lf 3162411))) (node (node (node (lf 14161191059) (lf 123157382692916) (lf 14161191059) (lf 14161191059)) (lf 11745452199) (lf 1053955576194228418) (lf 495454789460115498)) (node (node (lf 102815008792731) (lf 138553498501216) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813337) (lf 6107603027) (lf 132507192058031)) (node (lf 2617548835) (lf 139100906021021) (lf 999920078253801626) (lf 16980517089)) (node (lf 92919941079177) (lf 5704851525) (lf 53332622934048) (lf 3178821))) (node (node (node (lf 10182981046451145187346) (lf 136351656640566) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11879686313) (lf 14832771277) (lf 7584194667)) (node (node (lf 4093878299) (lf 139654889193596) (lf 4093878299) (lf 4093878299)) (lf 101717107875993) (lf 46734747664404) (lf 62129856946257)) (node (lf 29140078370853) (lf 12819325103) (lf 68725987057741) (lf 3293449)) (node (lf 10994736874783114616866) (lf 113812943986883) (lf 15772475619) (lf 3195229)))) (node (node (node (node (lf 110512261243017) (lf 116558433779736) (lf 110512261243017) (lf 110512261243017)) (lf 7315267629) (lf 119310502125705) (lf 131407277777063)) (node (node (lf 100615985504407) (lf 138551887888456) (lf 100615985504407) (lf 100615985504407)) (lf 33538661720085) (lf 13893198023) (lf 1135039063399416012)) (node (lf 2214846491) (lf 279255615845777434) (lf 136903762026649) (lf 1851602)) (node (lf 56628540203047) (lf 1564849) (lf 139103053717661) (lf 3277083))) (node (node (node (lf 1695903) (lf 123156577386536) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 12175328513094859710530) (lf 1117024664621465800)) (node (node (lf 119307817394325) (lf 2031736) (lf 119307817394325) (lf 119307817394325)) (lf 279253966913945638) (lf 114912858317001) (lf 69826438324303)) (node (lf 14966841503) (lf 68723570810925) (lf 423388398255423514) (lf 8523726910)) (node (lf 1035927981531660455) (lf 13624729795) (lf 140202833862863) (lf 3211569))) (node (node (node (lf 945840594210685075) (lf 136351522422836) (lf 945840594210685075) (lf 945840594210685075)) (lf 16040452263) (lf 7315497035) (lf 130307900334251)) (node (node (lf 120409073885339) (lf 136354877866086) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 6107586579) (lf 131407411994831)) (node (lf 6644129827) (lf 16980091053) (lf 53332555817045) (lf 2040033)) (node (lf 128105521160359) (lf 117111478853827) (lf 15101321433) (lf 3162439))) (node (node (node (lf 117108525670547) (lf 116560715481146) (lf 117108525670547) (lf 117108525670547)) (lf 1080961229026328744) (lf 15906611405) (lf 7315742765)) (node (lf 6241394717) (lf 16711622837) (lf 121510330785941) (lf 62129789599792)) (node (lf 10773132750418941878306) (lf 12819292319) (lf 105180088500219139439820828) (lf 3244301)) (node (lf 129204227498147) (lf 113263121064130) (lf 15772442787) (lf 3178861))))) (node (node (node (node (node (lf 548899) (lf 3162479) (lf 548899) (lf 548899)) (lf 129205167022243) (lf 44535120437257) (lf 7315431461)) (node (node (lf 117110136348821) (lf 131953878499386) (lf 117110136348821) (lf 117110136348821)) (lf 3959873587) (lf 6376005711) (lf 7584194605)) (node (lf 10537361557) (lf 16711622825) (lf 990910679573217476) (lf 16175177961)) (node (lf 94569275629730) (lf 105015911309471) (lf 121510733455565) (lf 3211535))) (node (node (node (lf 630813) (lf 131951596797976) (lf 630813) (lf 630813)) (lf 11611234469) (lf 128107668971721) (lf 1044962122311188646)) (node (node (lf 100066162565266) (lf 126458065109076) (lf 100066162565266) (lf 100066162565266)) (lf 270246767524872212) (lf 16040845519) (lf 1957999)) (node (lf 6375596059) (lf 104466222637226) (lf 1008925627771322520) (lf 2072701)) (node (lf 100616656707747) (lf 1450145) (lf 9298167940976408625308) (lf 3178789))) (node (node (node (lf 3422724115) (lf 138549740404776) (lf 3422724115) (lf 3422724115)) (lf 4228243495) (lf 129206375243971) (lf 61030211084363)) (node (node (lf 7969822186296669536392) (lf 136354072559706) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642742935) (lf 132505178579145) (lf 110621361574202983892762670)) (node (lf 1297054836638056472) (lf 12685107373) (lf 121510733439131) (lf 140203706269886)) (node (lf 31338833158153) (lf 8338874188302428700867) (lf 1144037465621479582) (lf 3309881))) (node (node (node (lf 46731190509587) (lf 116560447045686) (lf 46731190509587) (lf 46731190509587)) (lf 1369121227842879528) (lf 7315497029) (lf 129207851638955)) (node (node (lf 837756402579759250) (lf 138554169589866) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416639157) (lf 14698569875) (lf 140203773452463)) (node (lf 15235080355) (lf 69823216705591) (lf 68725718605909) (lf 3195139)) (node (lf 8560081976655523119240) (lf 116561924366530) (lf 843875) (lf 3195211)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 1053944579064422562) (lf 43985364615176) (lf 7248314404)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 6375989319) (lf 8389500973)) (node (lf 12684894365) (lf 34638710399019) (lf 990909030104334484) (lf 16175145137)) (node (lf 1368103) (lf 9371806279240076607646) (lf 139103053766813) (lf 3326223))) (node (node (node (lf 1679517) (lf 98967321215016) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 8560226109437932765320) (lf 132506789404841)) (node (node (lf 252215324504653832) (lf 138552693194836) (lf 252215324504653832) (lf 252215324504653832)) (lf 103366442524836) (lf 62128917192783) (lf 69826572574823)) (node (lf 10805829783) (lf 104466155389082) (lf 1794139) (lf 8389361724)) (node (lf 127005875314855) (lf 5570601027) (lf 69825498701855) (lf 3211559))) (node (node (node (lf 5570256915) (lf 109963242962996) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 129207314800843) (lf 495455339820105770)) (node (node (lf 50031738724379) (lf 128657893703776) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552431766) (lf 1080987069898670280) (lf 132507192090799)) (node (lf 15100813465) (lf 103916399665309) (lf 120410684874907) (lf 2089201)) (node (lf 252227970163572744) (lf 5704818755) (lf 53332690051153) (lf 3277119))) (node (node (node (lf 46732801155093) (lf 126456051843126) (lf 46732801155093) (lf 46732801155093)) (lf 11879702701) (lf 14832738507) (lf 1062978719843958954)) (node (node (lf 1286173) (lf 139654083887216) (lf 1286173) (lf 1286173)) (lf 12416639145) (lf 46734814781461) (lf 9372026984762365821102)) (node (lf 29139809902627) (lf 69823216672799) (lf 53332555767885) (lf 3350935)) (node (lf 1400875) (lf 56630151028807) (lf 7181492323) (lf 3178833)))) (node (node (node (node (lf 145138219417609) (lf 100065759117336) (lf 145138219417609) (lf 145138219417609)) (lf 7315234859) (lf 128107132035271) (lf 60480052543526)) (node (node (lf 1252030385236402194) (lf 126457259802696) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 33538661834773) (lf 14027448519) (lf 132507057873069)) (node (lf 14832607389) (lf 279256166205636634) (lf 123709622493337) (lf 679987)) (node (lf 56628540153895) (lf 12819308721) (lf 139103322218701) (lf 3227927))) (node (node (node (lf 647199) (lf 116559507521576) (lf 647199) (lf 647199)) (lf 8707709976289488486564) (lf 1663051) (lf 136905372803273)) (node (node (lf 119307817394327) (lf 1884262) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163456660) (lf 12396644407632502292552) (lf 69826572574767)) (node (lf 14966579355) (lf 68723570860085) (lf 423388948615282762) (lf 2089087)) (node (lf 127005875364007) (lf 13624713411) (lf 123710025195727) (lf 3195179))) (node (node (node (lf 10403111059) (lf 126455917625396) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 1679437) (lf 131407546245323)) (node (node (lf 120407194837147) (lf 139653010145376) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136309) (lf 5704933443) (lf 140203907735759)) (node (lf 2885984291) (lf 12685058221) (lf 990912328639266970) (lf 2072817)) (node (lf 128104447402149) (lf 5704884293) (lf 436900847076114464) (lf 3195205))) (node (node (node (lf 86321931657363) (lf 138550679928886) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833321) (lf 15906513101) (lf 68727060930667)) (node (lf 6241361947) (lf 136901614297257) (lf 414377900465750036) (lf 62129789829200)) (node (lf 3020234789) (lf 12819325087) (lf 68725987057693) (lf 3326217)) (node (lf 102816082665643) (lf 127007083520195) (lf 15504007363) (lf 3277149)))) (node (node (node (node (lf 11275534473) (lf 1245208) (lf 11275534473) (lf 11275534473)) (lf 4094009381) (lf 128107132035269) (lf 131407143526567)) (node (node (lf 100615985488019) (lf 139651399532616) (lf 100615985488019) (lf 100615985488019)) (lf 270246767524986916) (lf 14966972619) (lf 1135039063399415980)) (node (lf 4228128799) (lf 105016045559979) (lf 136904298930377) (lf 2039929)) (node (lf 10846928735012546469922) (lf 1564833) (lf 9298167940976811344076) (lf 3178785))) (node (node (node (lf 1695919) (lf 126455112319016) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 113813212455107) (lf 1117024664621465768)) (node (node (lf 119309428007061) (lf 2064508) (lf 119309428007061) (lf 119309428007061)) (lf 279253966913945622) (lf 132505178595533) (lf 69826438324271)) (node (lf 8191210140627843104918) (lf 68723570810909) (lf 122610379350227) (lf 8523595838)) (node (lf 1035927981531652258) (lf 14161600707) (lf 140202699612367) (lf 3309873))) (node (node (node (lf 1220629) (lf 138550545711156) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 5436448837) (lf 130307900137643)) (node (node (lf 102815008776339) (lf 138553901154406) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 14698586323) (lf 131407411994799)) (node (lf 11208532131) (lf 16980091037) (lf 53332555817037) (lf 1974497)) (node (lf 128104984289445) (lf 117111747289283) (lf 15101305049) (lf 3211591))) (node (node (node (lf 117110136283283) (lf 1523770) (lf 117110136283283) (lf 117110136283283)) (lf 3691421747) (lf 8707854109071898132676) (lf 68726792478797)) (node (lf 4093878293) (lf 101716973658265) (lf 121510599237829) (lf 62129655382064)) (node (lf 95119098552483) (lf 17114325175) (lf 123709890978005) (lf 3260685)) (node (lf 129205167038635) (lf 126457260597442) (lf 1053968771877191842) (lf 3195245))))) (node (node (node (node (node (lf 141841429446674) (lf 3285391) (lf 141841429446674) (lf 141841429446674)) (lf 837765199746654370) (lf 43985364631620) (lf 7248560196)) (node (node (lf 810733705035423890) (lf 136351925076026) (lf 810733705035423890) (lf 810733705035423890)) (lf 3691405347) (lf 7449747535) (lf 68727060930637)) (node (lf 12684861595) (lf 16711622809) (lf 8117540287063797563540) (lf 16175177937)) (node (lf 98967322140834) (lf 140200551866543) (lf 139103053766869) (lf 3244303))) (node (node (node (lf 630829) (lf 136349643374616) (lf 630829) (lf 630829)) (lf 12684992683) (lf 128107668906121) (lf 1071984270166769830)) (node (node (lf 1253401) (lf 128657088397396) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 8781650092566125297862) (lf 62129856929895)) (node (lf 6375596055) (lf 104466222637210) (lf 1117015867454554264) (lf 68726792364093)) (node (lf 127004935774371) (lf 855787295642878112) (lf 1826911) (lf 3195173))) (node (node (node (lf 5570207763) (lf 139649252048936) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 129207314784459) (lf 59930565173291)) (node (node (lf 7969822190145161576584) (lf 138553095848026) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465954168998) (lf 132506252353741) (lf 132507192090855)) (node (lf 123705863954589) (lf 12685107357) (lf 121510733373595) (lf 2089213)) (node (lf 2066251531580122365960) (lf 1613893) (lf 1144037465621381278) (lf 3178813))) (node (node (node (lf 46732801122323) (lf 1490998) (lf 46732801122323) (lf 46732801122323)) (lf 1369155862660497452) (lf 7315628109) (lf 1071986469458690250)) (node (node (lf 981871590655615122) (lf 139653681234026) (lf 981871590655615122) (lf 981871590655615122)) (lf 101717107974313) (lf 1744981) (lf 9372026984762366017742)) (node (lf 15235113123) (lf 69823216705583) (lf 51133398294557) (lf 3219847)) (node (lf 8560118005452542083208) (lf 116561924391109) (lf 876643) (lf 3244363)))) (node (node (node (node (lf 13020446866) (lf 3219847) (lf 13020446866) (lf 13020446866)) (lf 1417261) (lf 119310502125765) (lf 1892455)) (node (node (lf 30238247673875) (lf 1638472) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 7449731143) (lf 110016824881924623630434348)) (node (lf 14832378013) (lf 34638710399003) (lf 990910679573102740) (lf 8892402629997261095088)) (node (lf 30239321546787) (lf 12819341497) (lf 123709890928845) (lf 3195157))) (node (node (node (lf 1679533) (lf 100066832859176) (lf 1679533) (lf 1679533)) (lf 12684992677) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 252219172996677640) (lf 139652204838996) (lf 252219172996677640) (lf 252219172996677640)) (lf 103366442524820) (lf 53331750395977) (lf 62129856897103)) (node (lf 14966595743) (lf 1548349) (lf 52233044189259) (lf 68726725247036)) (node (lf 100617059360931) (lf 5033746499) (lf 69825364451407) (lf 3227943))) (node (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 129207314768067) (lf 495455339819909162)) (node (node (lf 10404224882845128286226) (lf 131956428636256) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465886920854) (lf 1080987069898653896) (lf 140203907735783)) (node (lf 1008894837821505688) (lf 139100906021045) (lf 999920078253867210) (lf 2089185)) (node (lf 97318121824421) (lf 46734412161093) (lf 53332690051105) (lf 3309887))) (node (node (node (lf 46732801187861) (lf 128655075131446) (lf 46732801187861) (lf 46732801187861)) (lf 11879702697) (lf 15906480331) (lf 1071985919098699946)) (node (node (lf 2214830107) (lf 138555109113976) (lf 2214830107) (lf 2214830107)) (lf 12416639129) (lf 50583239802948) (lf 9372026984762097385646)) (node (lf 2751766563) (lf 11732412989545260630046) (lf 68725987057749) (lf 3178761)) (node (lf 58827831877675) (lf 1468216364308684866) (lf 6913024035) (lf 3211601)))) (node (node (node (node (lf 145140366901257) (lf 102264782405656) (lf 145140366901257) (lf 145140366901257)) (lf 3288703013) (lf 114912455614601) (lf 56631426072614)) (node (node (lf 87421443301523) (lf 128656283091016) (lf 87421443301523) (lf 87421443301523)) (lf 29140480991253) (lf 14966989007) (lf 139104127639757)) (node (lf 8117414157133615939732) (lf 279256166205571098) (lf 136903762026697) (lf 6577340466)) (node (lf 56628003266595) (lf 1564857) (lf 139103322218653) (lf 3277079))) (node (node (node (lf 148439304618014) (lf 1376296) (lf 148439304618014) (lf 148439304618014)) (lf 1433647) (lf 58829979639883) (lf 132506789159081)) (node (node (lf 119307280507017) (lf 1917034) (lf 119307280507017) (lf 119307280507017)) (lf 1499191) (lf 12396716465226540220488) (lf 69826438324327)) (node (lf 12819095703) (lf 68723570860077) (lf 423388948615282714) (lf 69826438225983)) (node (lf 819750800968704162) (lf 14161584323) (lf 140202833862875) (lf 3309867))) (node (node (node (lf 14161207443) (lf 128654940913716) (lf 14161207443) (lf 14161207443)) (lf 16040452267) (lf 5167996997) (lf 131407546245291)) (node (node (lf 102814874558611) (lf 128658296356966) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136297) (lf 5704933395) (lf 140203907735727)) (node (lf 2886000675) (lf 12685058205) (lf 999919527894007962) (lf 2072801)) (node (lf 128104984289447) (lf 11953868503918762827842) (lf 53332622835744) (lf 3227973))) (node (node (node (lf 99516071190675) (lf 139650191573046) (lf 99516071190675) (lf 99516071190675)) (lf 16174686381) (lf 14832738501) (lf 8389501035)) (node (lf 2214830101) (lf 12416622761) (lf 50583239688212) (lf 62129789829168)) (node (lf 3557105701) (lf 17114325179) (lf 68725718556749) (lf 3178765)) (node (lf 129204361732267) (lf 127007486189767) (lf 15504007331) (lf 3277151)))) (node (node (node (node (lf 13423018121) (lf 123155503644696) (lf 13423018121) (lf 13423018121)) (lf 7315234853) (lf 128107668906181) (lf 131407143297191)) (node (node (lf 86871620378770) (lf 1736788) (lf 86871620378770) (lf 86871620378770)) (lf 270246767524986900) (lf 16040714443) (lf 1080994218401956012)) (node (lf 6375612447) (lf 105016045559963) (lf 123709622395033) (lf 16712016089)) (node (lf 10847144907794660253730) (lf 1548473) (lf 8265136760400524181660) (lf 3211553))) (node (node (node (lf 13825851550) (lf 128654135607336) (lf 13825851550) (lf 13825851550)) (lf 3154468903) (lf 120410416455883) (lf 1117020816129196200)) (node (node (lf 6789122479188201341064) (lf 2080894) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 252231819058266134) (lf 123709085573321) (lf 69826438291535)) (node (lf 1318945) (lf 11658617006051033448476) (lf 122610379350219) (lf 69826371108926)) (node (lf 1384489) (lf 15235342531) (lf 140202699612319) (lf 3326257))) (node (node (node (lf 29138736029715) (lf 139650057355316) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715651750) (lf 6241787981) (lf 131407411962059)) (node (node (lf 120407194820755) (lf 139653412798566) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 14295916739) (lf 140203773485263)) (node (lf 11476967587) (lf 139100905971885) (lf 68725987057755) (lf 1144052860462170336)) (node (lf 128104447385737) (lf 117111747322053) (lf 15101305041) (lf 3227975))) (node (node (node (lf 99516339658901) (lf 123157785346106) (lf 99516339658901) (lf 99516339658901)) (lf 3959857203) (lf 1695823) (lf 68726792478765)) (node (lf 6241361941) (lf 136901614280873) (lf 121510599237781) (lf 16175194349)) (node (lf 99517145063587) (lf 17114325167) (lf 123709890977997) (lf 3293453)) (node (lf 102816082649251) (lf 126457663250626) (lf 7315677253) (lf 3244397))))) (node (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (lf 1053937981860438178) (lf 40136872591368) (lf 7248560164)) (node (node (lf 954848893111279762) (lf 138550948364346) (lf 954848893111279762) (lf 954848893111279762)) (lf 3691405331) (lf 6375989323) (lf 68727060930605)) (node (lf 14832345243) (lf 136901614182553) (lf 990910679573217428) (lf 16175177905)) (node (lf 98967590576290) (lf 140200551866527) (lf 121510733455517) (lf 3260687))) (node (node (node (lf 147339658756124) (lf 138548666662936) (lf 147339658756124) (lf 147339658756124)) (lf 15906218155) (lf 8560262142083443769540) (lf 1071983720075411622)) (node (node (lf 18143619751945) (lf 131955623329876) (lf 18143619751945) (lf 18143619751945)) (lf 103916265447573) (lf 1712209) (lf 69826572574827)) (node (lf 6375858207) (lf 855787295844155546) (lf 1117012018828214424) (lf 8389492828)) (node (lf 100617059377319) (lf 4765294659) (lf 69825498701915) (lf 3227941))) (node (node (node (lf 1812127763) (lf 100067638165556) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 120410416439491) (lf 61030076801067)) (node (node (lf 7969822190145161560200) (lf 139652607492186) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954168982) (lf 1008921229322191048) (lf 140203907735787)) (node (lf 10805829785) (lf 16980091067) (lf 122610245066907) (lf 2089209)) (node (lf 252227970163589156) (lf 4899512387) (lf 1144036915530023070) (lf 3195197))) (node (node (node (lf 29139004497941) (lf 119858981978166) (lf 29139004497941) (lf 29139004497941)) (lf 1369155862660481064) (lf 14027432139) (lf 1071986469458690218)) (node (node (lf 981886983818403986) (lf 136355548954736) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107974297) (lf 51132995625029) (lf 9372026984762366017710)) (node (lf 1017906985415508131) (lf 69823216705567) (lf 68725718605901) (lf 3227907)) (node (lf 8560118009301034123400) (lf 1630279) (lf 811075) (lf 3293515)))) (node (node (node (node (lf 1122313) (lf 92369177608216) (lf 1122313) (lf 1122313)) (lf 3020251173) (lf 128106595147973) (lf 61029808365607)) (node (node (lf 30238650343447) (lf 119860189937736) (lf 30238650343447) (lf 30238650343447)) (lf 31339638579221) (lf 7449862223) (lf 139104396091627)) (node (lf 12684861589) (lf 34638576115755) (lf 123709622493385) (lf 811091)) (node (lf 56627600613411) (lf 12819341473) (lf 139103322218709) (lf 3227925))) (node (node (node (lf 13691617436) (lf 102265856147496) (lf 13691617436) (lf 13691617436)) (lf 15906218149) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 88520954929301) (lf 1785946) (lf 88520954929301) (lf 88520954929301)) (lf 101167217803412) (lf 62128917192781) (lf 62129856897071)) (node (lf 10671579287) (lf 33539064504365) (lf 52233044189211) (lf 16980484317)) (node (lf 127005338427555) (lf 5570617411) (lf 69825364451359) (lf 3309863))) (node (node (node (lf 10403094675) (lf 1474612) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 981897982156300482) (lf 486447590205374506)) (node (node (lf 10404368998033204142098) (lf 136354475212896) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1515577) (lf 1728595) (lf 132507192058063)) (node (lf 1335331) (lf 139100906021037) (lf 999920078253867162) (lf 2072825)) (node (lf 101716168335525) (lf 5167980613) (lf 53332622934096) (lf 3350935))) (node (node (node (lf 10182836931263069331474) (lf 131953610063926) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 132503030849705) (lf 14027432133) (lf 1941613)) (node (node (lf 1946378261) (lf 139654620758136) (lf 1946378261) (lf 1946378261)) (lf 16711622839) (lf 50583239802900) (lf 1974385)) (node (lf 3557072931) (lf 12819325111) (lf 53332555767837) (lf 3211529)) (node (lf 10994520702001000833058) (lf 1468229558850871362) (lf 7181459523) (lf 3342673)))) (node (node (node (node (lf 145140367032329) (lf 109961363914776) (lf 145140367032329) (lf 145140367032329)) (lf 4094042157) (lf 128107668906183) (lf 128108608643239)) (node (node (lf 100615582834835) (lf 131954818023496) (lf 100615582834835) (lf 100615582834835)) (lf 33538930286629) (lf 16040730831) (lf 139104127639725)) (node (lf 1302559) (lf 270248416591036442) (lf 119311307448473) (lf 1859795)) (node (lf 56628540137507) (lf 12819243169) (lf 139103053717709) (lf 3195163))) (node (node (node (lf 1433759) (lf 119858042454056) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 12175256455500821782594) (lf 136904835670185)) (node (node (lf 88520954912905) (lf 1966192) (lf 88520954912905) (lf 88520954912905)) (lf 34638307680295) (lf 12396716473473078771788) (lf 61030076833839)) (node (lf 14966579351) (lf 68723570860061) (lf 414381199000682522) (lf 8523726942)) (node (lf 1035923583082487970) (lf 15235326147) (lf 123710025195679) (lf 3178801))) (node (node (node (lf 14161240211) (lf 131953475846196) (lf 14161240211) (lf 14161240211)) (lf 12819226791) (lf 6241755211) (lf 130307900334283)) (node (node (lf 120407060603027) (lf 131956831289446) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136281) (lf 6107586627) (lf 140203773485287)) (node (lf 3422871587) (lf 16980091061) (lf 1810525) (lf 2040049)) (node (lf 101716168335497) (lf 112713432342723) (lf 53332488618016) (lf 3342661))) (node (node (node (lf 117108257235091) (lf 109963645616186) (lf 117108257235091) (lf 117108257235091)) (lf 16174686377) (lf 15906480325) (lf 7315742797)) (node (lf 4093911069) (lf 12416622745) (lf 119311307530389) (lf 508967238280806448)) (node (lf 3557138469) (lf 12819292335) (lf 68725718556701) (lf 3195149)) (node (lf 102815948431523) (lf 127007486173379) (lf 15772442819) (lf 3318163)))) (node (node (node (node (lf 13423149193) (lf 126454038577176) (lf 13423149193) (lf 13423149193)) (lf 7315365933) (lf 119310502109321) (lf 1071984270166999238)) (node (node (lf 100065759912082) (lf 119860995244116) (lf 100065759912082) (lf 100065759912082)) (lf 252230719546621972) (lf 14966972615) (lf 1135037413930401964)) (node (lf 2080595991) (lf 103916399583387) (lf 136903761928345) (lf 136904835801273)) (node (lf 10847144912193109418018) (lf 1548465) (lf 9298167940976811344028) (lf 3277089))) (node (node (node (lf 1204243) (lf 131952670539816) (lf 1204243) (lf 1204243)) (lf 4228243499) (lf 129206509478091) (lf 1117024664621220008)) (node (node (lf 7969714099905612644488) (lf 123159932829786) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091735) (lf 132505178595529) (lf 69826438291503)) (node (lf 53328528793625) (lf 11658900734477227884572) (lf 122610379350171) (lf 17114718431)) (node (lf 31339370061861) (lf 14161633475) (lf 1144037465621479630) (lf 3178809))) (node (node (node (lf 46730922074131) (lf 102266795671606) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 7315529805) (lf 131407411962027)) (node (node (lf 120409073901723) (lf 131957099724906) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 14295916691) (lf 140203773485231)) (node (lf 15235063971) (lf 139100905971869) (lf 53332555816989) (lf 3162371)) (node (lf 6789194545579406164104) (lf 112163609419970) (lf 8302034753247350751392) (lf 3342663))) (node (node (node (lf 117108525703317) (lf 126456320278586) (lf 117108525703317) (lf 117108525703317)) (lf 3557187619) (lf 5436465227) (lf 8389533805)) (node (lf 6241624093) (lf 136901614280857) (lf 119311307415701) (lf 16175194345)) (node (lf 99517413499043) (lf 17114325151) (lf 139103322218715) (lf 3326221)) (node (lf 129204361715875) (lf 1646665) (lf 7315677221) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaba479c0810a11 0xecc33248f582fa 0x1e0c01a48f7876e 0x1d8c406878291f3) (w 0x66447dc005006a 0x111c1e14197832e 0x224247ec3f10333 0xd8c39c48ff87a2)) (q (w 0x240e1a083249203 0x241622585bb0a99 0x241e34b8695005d 0x24263c0880b0fd5) (w 0x9c3af880b0ee9 0x1b4486c0051217 0x1134335490f80ca 0x1d7c00249118bee))) (q (q (w 0x244e3b287768ebf 0x245e3c18915804e 0x19b4118846d005d 0x162401749198cce) (w 0x2476270800c9237 0x5dc485491f89c6 0x17c438c490b800a 0x23fe47f88a09243)) (q (w 0x153a491c3730649 0x4e42a7492581c2 0x16c2774927864a 0x207403588509253) (w 0x24b623685529257 0xba497c18b02cd 0x1942498c46d044e 0x80c00649338bca)))) (q (q (q (w 0x24de12d803c926b 0x24e62f286750c91 0xf249dc6c50cd9 0x18bc311493d8d9e) (w 0x19c4325493f834a 0x80c33649418bca 0x1b8c250803c9287 0x251e2508936928b)) (q (w 0x25263f0880b0fa1 0x1d943b185e70009 0x252e1a9802e8ecb 0x168423584790cd5) (w 0x178c30345a18226 0x253e1e88608929b 0x254613e83330535 0x1f724a9c2e90591))) (q (q (w 0x20243d647dd9012 0x25562f186088f5b 0x1ce24abc55d0e55 0xbf439049598d56) (w 0x257617282c892b7 0x153a4afc359005d 0xb1a4b0c4db0af6 0x169c39d496385c6)) (q (w 0x259e1ba890292cb 0x15524b4c3db0a05 0xba4163496b8896 0x25be1a6832492db) (w 0x25324b8c3470649 0x20343cb49738cfe 0xd406787830f2f 0x1cec247873892eb))))) (q (q (q (q (w 0x25e6242873692ef 0x18424bdc5a90baa 0x95c01e497d87ce 0x26060d5895c92ff) (w 0xb1a4c1c1ab0c41 0x1aac309498586de 0x178c30a49878bc6 0x262e2f186109313)) (q (w 0xdec4b1498d8d56 0x264635e8736931f 0x102a4c9c0e10655 0x9ec14f49958962) (w 0x266633f8726932f 0x15524cdc71309e1 0x12c42ea499d81c2 0x26861998312933f))) (q (q (w 0x1dae01a876b0f15 0x1e2e17a82770749 0xe924d1c3410555 0x120c4bc49a584da) (w 0x269e33f872892f3 0x1f2a3e3c80d0f8d 0xd41b68787100a 0x26a60c582c88f97)) (q (w 0x3124d5c18b0c4d 0x133c27849ad8296 0x24f6368893c935f 0x187a4d8c70f129d) (w 0xd5c15649b387ea 0x26b618089ac936b 0xf8a48dc58b1235 0xbac16249b788ea)))) (q (q (q (w 0x1b440d786209373 0x257e1ad895e8da3 0xbac4ddc1ab03cd 0x26fe26d854e937b) (w 0xb060ad82c1055d 0x27061d9846907c5 0x201a3f0c80b0fc1 0xd436087890fee)) (q (w 0x27161e886049387 0x1d7a4e3c6750e4d 0x1ac277475f8ec2 0x27263ba80268ec3) (w 0xa724e5c4fd0561 0x116421b49cd80ce 0xd2328c6510c96 0x20343b14917922e))) (q (q (w 0x273e33886048ec7 0xcb415549d18bca 0x275633a872893a7 0x179433b83d30c09) (w 0x134c26a890c8cef 0x2766337873093af 0x15324edc56d0e4d 0xf3c30249dd8b4a)) (q (w 0x278635a861293bf 0x1bca4f1c4b10df5 0xf444ca49e58962 0x279e35a8610932b) (w 0x181a4f4c5fb0e31 0x6c431349eb8bca 0x10dc3f0877493db 0x4fc2ea4775804e)))))) (q (q (q (q (q (w 0x27c62c2854c93df 0x1cda4f9c4e301c5 0x1a8c30849f58d4e 0x27e60af871893ef) (w 0x13b24fdc6a30e19 0x5d414f49fd87a2 0x28060ba82a293ff 0x10aa501c32d0e55)) (q (w 0x17ea502c3bd076e 0x1992503c0070012 0x12c42e74a098be2 0x28360c986129417) (w 0x1812507c06b053d 0x197c1954a118cde 0x284e0ba894c8cbf 0xac250aca070e31))) (q (q (w 0xf9c4fb4a1780f6 0x250e2fc894293ef 0x286635285eb0c21 0x1caa50dc6ab0e6d) (w 0x2040634a1d8666 0x288633f8604943f 0x1822511c6730e4d 0x1ad439b4a2582d2)) (q (w 0x20143cf8142944f 0xd2514c0350f0e 0x19c44f547858f0a 0x28b62ab89989457) (w 0xe92517c3d10809 0x1a8c3334a318602 0x28d6331832a9467 0xab251bc67f0de5)))) (q (q (q (w 0x3dc2e84a3980f6 0x28f633787269477 0xa6a51fc6830c0d 0x202c4014a4184fa) (w 0x290e1ba87429007 0x1e02522c3b308a1 0x179446a47819016 0x9ec42f4a478bc6)) (q (w 0x13444fe4a4984fa 0x223e1e8888e9497 0x29361bc8099058d 0xabc155810f010d) (w 0xe741c882c4949f 0x164c2ca802e94a3 0x16642cb802e8b27 0x124c250870c8b2b))) (q (q (w 0x28ec395459987f2 0xa434e4a3b8ae6 0xd8c1894a538056 0x6ac1624a558506) (w 0x182c2f383d494af 0x202c3ec4a598c0e 0xd43c087b68fb3 0x15e02b8a1494b7)) (q (w 0x1a6634c802d0d35 0xcac19181051231 0x29762f186128d37 0x19fc4534a5f8316) (w 0x298e196872894c3 0x1bd40b4825f03bd 0x299e0f5894094cb 0x29a609481010299))))) (q (q (q (q (w 0x1cda535c2030645 0x242401a4a6d8b4e 0x1b5c3a14909896a 0x29c6111832294df) (w 0xc8a539c55d0e4d 0x121437d4a7582c2 0x29e600c80bc94ef 0x1f4a53dc15d030d)) (q (w 0xcb419147d3901a 0x8e411b82b894fb 0x1ddc40687b904c6 0x20243ea4a7f804e) (w 0x9c1ea87790fab 0x9c48987b89503 0x1d8c002491384c6 0x2a0e2b887268ec7))) (q (q (w 0x1812542c55d113d 0x1fdc3be4a878e1e 0x3f414e477d804e 0x2a2e2d5873a9513) (w 0x91415c4a8d86d6 0x15c40134a8f848e 0x1ca4393833b0672 0x2a4e19d872a9523)) (q (w 0x89c1034a958ae6 0x2a6621f8664952f 0xc8a3c0c7810069 0x19bc37a4a9b83f6) (w 0x1a44349802e953b 0x1b2c364803c953f 0x2a602e80a89543 0x2a4433e867b004d)))) (q (q (q (w 0xd43c1880d0eee 0x31a33dca950d72 0x112c25247778032 0x17c436c86648f07) (w 0x12e42144a918896 0x2a96225866a9547 0x2912553c0190189 0xbe44d14a4588d2)) (q (w 0x29ee1118a7a9553 0x24ea49fc5f5127d 0x17d4368493b8be2 0x2aae1768a4c8da3) (w 0x123b3c7670009 0x1dec01340058ed2 0x1de63bc80268ed3 0xd2013c77f004d))) (q (q (w 0x1e2401a477b8f0e 0x1dfe40587b0806b 0x1e923c3c80d0f19 0x20343d94789901a) (w 0x1e9640687e28f1b 0x1fea3d8c80d0fe1 0x20243c747b3901a 0x1e4e40487928f1f)) (q (w 0x1d9a3d3c8090f4d 0x20143b447679012 0x1dee402877a8ed3 0x1e823b8c7f70ee1) (w 0x1fdc3f347a18fee 0xd63fb80348fc7 0x1ef23b9c7cf0ee5 0x1f3c00247bd8f9e))))))) (q (q (q (q (q (q (w 0x9e3e78026800b 0x25323e7c36f12e1 0x89c33647e782e6 0x11341e147f18cca) (w 0x1fee31687208fef 0x8b40c148058a2a 0x1ec404c2af055a 0x161c3f8802e9017)) (q (w 0x5d44a8480d8a7a 0x19943f886a092a3 0x189c20b863e92e3 0x1c40544178c42) (w 0xecc1ed89709017 0x2abe04080c0955b 0x1c62406c5831019 0x94401e4ab189be))) (q (q (w 0x45426f80e89567 0xaaa074c07f0a0e 0x187a55ac71902be 0xf642144ab78be6) (w 0x2aee09b809c9573 0x2af626e85f70e31 0x2afe37f87030cc9 0x16fe2e180390b7d)) (q (w 0x17122e1c5f90e31 0x128c3768ac1806e 0x2b161b1873a9587 0x2b1e33f867511bd) (w 0x1812564c5e50c09 0x2b365238acb8cea 0x38a567cac911c9 0x27d44364ad18266)))) (q (q (q (w 0x2392569cac510de 0x2b3e5678ad58cea 0xff24f0c5eb13c1 0x12542654ad7893e) (w 0x2b6e09b80a095b3 0x2b7624f849b0785 0x81256fc6290c3d 0xec24d866d0fe2)) (q (w 0x2b8e54f866495c3 0x2b961018a9f0ccd 0x59a573c1af0c4d 0x532574c25504b2) (w 0x440e5412d825a 0x19d44364aeb85be 0xb5c16a880e95db 0x20b416f8812901f))) (q (q (w 0xd54156480f901e 0x1a943254aef8106 0x2bc645a88b71166 0x2bce25784ab122d) (w 0x173c0a08af5827e 0x233c47388250ba2 0x1a6e101869a919f 0x125624a849f085d)) (q (w 0xae257bc1f50cd1 0x169c4574af98506 0x20b257dc8bd1162 0x211a57ec82b05a6) (w 0x2bf657e82d505b6 0x17444bd856b122d 0x20d416d884e92f7 0x2c063cb88f895ff))))) (q (q (q (q (w 0x1e7c0a180ed0a69 0x173c2e889790ef6 0x50a581c4d10ab2 0x178c4594b058f36) (w 0x1f963b387e4960f 0x13b2584c5e31145 0x2c362b58b0b87a6 0x2c3e0a187690f3d)) (q (w 0x241a588c7930f09 0x2c040664b1386b6 0x2c5613e87149603 0x179445186d71149) (w 0x11c29c4b178bc6 0x1e3e3c787789633 0x2c6e1b38365122d 0xfe258ec6a714d9))) (q (q (w 0xd8c15d4b1f8942 0x22944fa88a69643 0x237c25888949647 0x2c9e0c989e0964b) (w 0x2ca619781710535 0x156c595c4ad0b9d 0x6440c788fa965b 0x2cbe0a185d691f7)) (q (w 0x2cc62f784d70e29 0x200634680271001 0x182447c84631229 0x2cd626c87669667) (w 0x1d7a59bc56b1655 0x240259cc4d309aa 0x156c48a4b3b8d56 0x1c3c2758608967b)))) (q (q (q (w 0x9f459444eb853e 0x245259fc2db1653 0x23325a0c56f0ad6 0x24025a1c8c90d56) (w 0x1b1430f4b458d4e 0x2d262b08b0a968f 0x25d25a5c49b1489 0x5d430549758482)) (q (w 0x2d3e0ba8a40969b 0x178c50986bf1665 0x6bc01e4b3382ea 0x1a0425786f296a3) (w 0xcc4036829c96a7 0x7e43334b5584fa 0x179445a4b578bf2 0x2d6e1e8860a96b3))) (q (q (w 0x2d7645b86a71169 0x2d045afc9790b9d 0x2d863cd879d0f02 0x25d618989750621) (w 0xaec5478b110121 0x134c1e484ec9623 0x135403284ee8793 0x2d041e4876716c7)) (q (w 0x1e043c288f91392 0x2d041e984f496cb 0x2d9e3c088f91392 0x13d459c83d31391) (w 0xa644ba4b6989de 0x2d5413e8b6316d2 0x90448b497582de 0x8ec12281c696d3)))))) (q (q (q (q (q (w 0xf444d884ec8477 0x5413281c4848b 0xc6425684af02aa 0x2d040a180cf0bae) (w 0x1e6c3db89c90f2e 0x2d943c088f90eda 0x1cec2d585a90476 0x1945948b550e72)) (q (w 0x71613e829f00d6 0x12b65b0814312f5 0x24a4bdc1610409 0x13543b14093808e) (w 0x1a9c46549b189a6 0x17a43b24b61919a 0x2dae3d288f88ecb 0x17c4e483c90ec5))) (q (q (w 0x26c4277405f80d2 0x1e0447c8b4100be 0x1a62f1894e80bf 0x1d8a1e4c3d1080d) (w 0xf4c1e589c900c6 0x2d044d884ef09da 0x215a031c78111f2 0x214a5b6c8550d4e)) (q (w 0x21525b7c8570d56 0x2bcc2e74b718bca 0x2d7e2d48b5e96e7 0x2d3a323c64703e1) (w 0x50c2ea4b4f85b6 0x1e763ce88f912f2 0x1e725bac799019d 0x2ca448a88f90b52)))) (q (q (q (w 0x2a23cec36506ce 0x84c18b80cf0126 0x23e43cc8795122a 0x9f42d485cd0ef6) (w 0x24e1b2836306ce 0x1752054c64503e1 0x25e42b885cd961e 0x206a322c5a916be)) (q (w 0x191447c47958a32 0x15c410e8645922a 0x287454a87291482 0x5bc0f84b0f8666) (w 0x1dfc33d80cf062e 0x1da44e487370f32 0x15c410e805d0126 0x2a543948a41053a))) (q (q (w 0x9f41998b0f143a 0x2caa049c36506ce 0x1e3c0384b0f8ae2 0x1ce410e8b688f1f) (w 0x2cae13e8a410622 0x2da62bc87690fe5 0x47e08f8047019d 0x2dde45186ab114d)) (q (w 0x2c125bcc55d1439 0x2d7c2e8878101ea 0xc4c297873a960b 0x2a162b68a848a5f) (w 0x1ca25bdc467098d 0x2dfe19a8b7d8d16 0x117c48b4b81922a 0x1c9c2e78b5f066a))))) (q (q (q (q (w 0x1cec1b283670e56 0x2c861418b209707 0x23e23f3c68b0fcd 0xc425c2c36706ca) (w 0x2e1e19a87290426 0x2e26579879b165d 0x22da597caf3165d 0x2e263a987811712)) (q (w 0xd942d485ab1176 0x22e416d879c9717 0x2d523cecb8b004a 0x1e7445c8b8b85b6) (w 0xb6c0ba81c48f3b 0x1e7429588b9038b 0x2e2c256479d913a 0x1cec1b28367167e))) (q (q (w 0xc5c0f58666971b 0x3ac19880ed120e 0x3b613e85d10286 0x3b25c7cb8d1171) (w 0x1e04451879b0be2 0x229c59186b10d56 0x1a8c5c788ab0ea6 0x1cec39b836706ca)) (q (w 0x17a076c8350f3a 0x9f459f829f02d6 0x27fa3cdc06b05b2 0x1e7603582d904fa) (w 0x2732591cb531391 0x2c8a4e6c27d0662 0x16ac1b287350f02 0x5540e44b238b52)))) (q (q (q (w 0xc4c18c829903e2 0x9f402e80a7019e 0x1e342eb89ff05b2 0x1acc47c8af30f2e) (w 0x273459187390d4e 0x22a459f8753114e 0x9f416c879d1156 0x29e2d485ab0a56)) (q (w 0x1edc23182630ded 0x2e143c08af3122a 0x16a42d583650e6a 0xa644ba87388533) (w 0xa7c1978753107e 0x1ac27a8b55053a 0x210c420883305ba 0x9f42d585a9014e))) (q (q (w 0x2d7c3cd40a78a56 0x2ca405288ce8533 0xd9c14c88ed0ea6 0xa6616c873b06ca) (w 0x1d4c45389cd16e5 0xa6445588a9167e 0x1cec1b2836705b2 0x173c1978af28533)) (q (w 0x1d4c41f8b55053a 0x210441982dd00d6 0xd9c1b282991086 0x9f407680a70e76) (w 0x2d045c281c4814f 0x22e42d4852b167e 0x119448a40ed913a 0xa6639a8b850de6)))))))) (q (q (q (q (q (q (q (w 0x12b2076c0ed1069 0x1cec1b28367167e 0x1752256c56f1172 0x2a223cdc14315e6) (w 0x2cfc3cd88418662 0x229c358877b0f3e 0x22ac45482db0ea6 0xd9c39b827d095a)) (q (w 0x2d32256c73b06ca 0x233e48a846508c2 0x229c35889cd11f2 0x22ac4548b3f0ea6) (w 0x1cdc25682d90f3a 0x20d439d836506ce 0x175a053c0a701da 0x1d4c0a188c115e6))) (q (q (w 0x2e143bd8b410f3e 0x2cfc5c581c506ca 0x231444f88c30f3a 0x169c2d585a9106e) (w 0x2e3458188c281db 0x71639d836506ce 0x1e6c58283310539 0x1ac43bd879f04fa)) (q (w 0x1cec1b283670e6e 0x12b42af8b3c895b 0x229c3588b85167e 0x22a444f82db0ea6) (w 0x1cec39b81c51156 0x2bcc2ad85ce838b 0x1ac44e68b85122a 0x227c3a98b3f114e)))) (q (q (q (w 0xb643ce88ab1152 0xd941b38737038a 0x1d8458141c58e76 0x20dc41984d10ab2) (w 0x1cec1b38365038a 0x16c2053c0a701da 0x22c2076c77b0fea 0x257c4ec40a7814e)) (q (w 0x1d8c23485ef0c92 0x16c03081f10a16 0x290414e831702d6 0x1d4c45b8b2f0662) (w 0x1e7c3c6843304fa 0xd9439a8b850ef6 0x22da030c5a90b56 0x9045c441c58ea6))) (q (q (w 0x1ce418983190662 0x16a42d5827d00c2 0x32441a82db167e 0x16942c289bf0a9a) (w 0x18657d88bb09b6 0x71216cc27d1081 0x1c414f42998532 0x1a9c0f8800102d6)) (q (w 0x1e1c3c68753116e 0x1ce418c824111f2 0x16ac272827d0532 0x26fc06485cb0b52) (w 0xb6459f85a50aae 0x18457d883505b6 0x1bca030c0a71176 0x114c257895f13b2))))) (q (q (q (q (w 0x2e143a98915116e 0x27342c287350b52 0x2d4c460416b85ba 0x5ac5c28753122a) (w 0x27342d485a70e6a 0x320b5cb3f05ba 0x241c0a7829981ae 0x1a9c45a81f1089a)) (q (w 0x23e43a9878d116e 0x15344df85a90b56 0x9042d2858509b6 0xc64189832d0e62) (w 0x9f42c289bf0192 0x5ac39c8afb0b4a 0x18603080a7167e 0x1bcc37c821904c5))) (q (q (w 0x18441a40a78962 0x16a42d58b3280c3 0x18603088ba82d7 0x22e2120c95f0e61) (w 0x1e7c3cd406180c2 0xd9c256877b05b2 0x1cdc358873b06ca 0x40c0278084895b)) (q (w 0x2e1446785ce8ab7 0x16c61b2836715e6 0x12b23c3c1ad0589 0x16c2256c2db167e) (w 0x2cfc39b873b0d62 0x16c60e282db139a 0x1e6e2ea845d0ba1 0x1842d884ad0389)))) (q (q (q (w 0x716099855280c3 0x22e445d80611069 0x14d422b853880c3 0x32e0658534895b) (w 0x32a030c0611161 0x138c38c40cb8abe 0x1e764a880608b63 0x2caa3cfc56d1439)) (q (w 0xccc50e87290ae2 0x1cec4bb85ab152a 0x20da049c52b0126 0x1843ce809316f2) (w 0x1e7616d88348127 0x2d3c41c40938126 0x22e403083330126 0x24e0e2854c80c3))) (q (q (w 0x7161d8840f07bd 0x1fd6030874f1175 0xfb241bcad10aa5 0x4fc48b48418fb2) (w 0x1fee28f87fa827f 0x22dc454c333134d 0x1fd4467c7571187 0x1d5c45b406180c2)) (q (w 0x254626d8afa8feb 0x22724baca290ba1 0x56405449d98ada 0x5662f188dc8153) (w 0x1bca544c0611179 0x2d3a581c4af08c6 0x2a244274b058666 0x153c2ad850a9513)))))) (q (q (q (q (q (w 0x24540b98a589647 0x11a41ef4b298fa6 0x140c597c3b31657 0x2cf60c98af89667) (w 0xcd459fc6870e51 0x2dce3ea8778969f 0x2c3c2ea8573027d 0x1caa09fc4b11416)) (q (w 0x2e262b98b79866e 0x2e2e2b886850e4d 0x2e365a78b891392 0x13c25c7c05d0ec9) (w 0x1d5445d4b9180d6 0x9c3f74b939512 0x1c525cbc4b3172b 0x8dc1324b998bd6))) (q (q (w 0x1ce25cdc1cb0392 0x27d445a4b9d8d4e 0x2e861e889d0973f 0xd945d1c6b30e71) (w 0x27d435588d4974b 0x5d45154ba78e6e 0xee424c83f89753 0x159c2b48b1a9757)) (q (w 0x2c1658288b8975b 0x2e4a5d7c5631139 0x19fc41f4b939186 0x54c10781f09763) (w 0x2ed6035829c9767 0x2a245dbc7511175 0x12b458d4bb99726 0x2eee2688534895b)))) (q (q (q (w 0x140a5dec5ad0e6d 0x1b143104bbf878a 0x2f0e2d689909783 0x252a582cb051771) (w 0xbcc0f24bb995de 0x49c47c4bc58356 0x325e4c48b178f 0x2f362f98bcb8bea)) (q (w 0x268a5e7c6e10e85 0x90c4c34bd185ee 0x1bcc200860497a7 0x100635585e30cfe) (w 0xfb25eac9151791 0x1f7c302848b074e 0x49c2f1867f0ed6 0x122c200873917a6))) (q (q (w 0xb12200c6ab0e6e 0x86c5ea4bd385d2 0x18425ebc46101fe 0x10062f186ab0802) (w 0x2f662f4827f0e29 0x2d1a5bec33916f9 0x5bc4854b478be2 0x2f6e22a83d49217)) (q (w 0x2ca62598b290fd9 0x178438b8bbf0c09 0x8f40aa81ee977f 0x2f7e09485de97bb) (w 0x2f8619282250655 0x154a5f1c3b107f9 0xd7c0174be581b2 0xa434f435d86ba))))) (q (q (q (q (w 0x204156435f8056 0x27aa5f4c2ff17cf 0x126c2a94beb82ee 0xf4c1e5890c97db) (w 0x2fc631683f897df 0x1d7a5f9c70f09e1 0x5e25fac5e70bd2 0x181a3d1cb390f46)) (q (w 0x5d44f54bf782ea 0x12d40a085d697f3 0x1c542fe84ec97f7 0x2ff627387148bfb) (w 0x199a2fec5fd0e4d 0x2a3c39c4bff8402 0xddc1654c0186d2 0x9b412e4c03834e))) (q (q (w 0x1cda603c1a9180b 0x2ed2604c6b10b52 0xd9c5454c0b85ba 0x30361a083229517) (w 0xdd4607c3470645 0x304e2de854c9823 0xcf260ac5e10e31 0x266260bc7690f92)) (q (w 0x179438a4c198ada 0x10de1d484369837 0xe341584c1d8912 0x15d4393438d855e) (w 0x30c0a380a2983f 0xcfc3b487c89843 0xd8406483248f93 0x14d62d3873b0a6a)))) (q (q (q (w 0xaea611c4db0a15 0x2cfa047c36b011e 0x1040664b3f8672 0x309e2308726984b) (w 0x1cea614c689169a 0x4961b582bb024a 0x12ca15dc4890a71 0x1ae43c04c2b92f2)) (q (w 0x30be0da8626985b 0x23e2618c6a71281 0x1d8c5e44c339362 0x1cec4bb80ec986b) (w 0x30e63178720986f 0x30ee10083850655 0x184261ec7ad0339 0x30f43c24c3f8916))) (q (q (w 0x31061c28322987b 0x310e268856309dd 0xac2622c5630e55 0x2fcc4e24c47869a) (w 0x120425b4bf387a2 0xa1c26a8714896f 0x312609387ca850f 0x6da625c2810e29)) (q (w 0x1bfc3a14c4d84ae 0x46c08e873a989f 0x31462518664823b 0x18bc5e24c538a9a) (w 0x112c3648664978b 0x22e04589a898ab 0xf1e1e385e70c11 0x2724d4c6b50e71))))))) (q (q (q (q (q (q (w 0xb141648c5786f2 0xe94385875c98b3 0x31762b184ec98b7 0x1caa62fc5af0e75) (w 0x18ac4c14c618ad2 0x3196097809c98c7 0x319e2f886db17fd 0x31a60b7827f053d)) (q (w 0x31ae175836f14ad 0x31b60b9816d1219 0x242e1e983cb1215 0x60a637c1550339) (w 0x31c615682b105fa 0x31ce2f886d70c4d 0xa6a5e3c483178d 0x39263ac2d304f6))) (q (q (w 0x4340a64c77820e 0x31e61118204821b 0x212082c10501c5 0x11dc1ef4c7b8a2e) (w 0x15c42b68a8098fb 0x1c543938a950756 0x44c08383269503 0xabc0288a4e98ff)) (q (w 0x22cc59e887a9903 0x320e3528854967b 0x26fa642c0551575 0x3925f6c4db17da) (w 0x26aa643c07b0106 0xd8c48082b90d46 0x12a407b89169357 0x12a658785cf0ba2)))) (q (q (q (w 0x18824efc68913bd 0x3cc5804c898352 0x2c0629c85330242 0x2cd2645c10101c9) (w 0x44c01744d789ae 0x6c2154b3588f2 0x323e2ff8714991b 0x1cac34283371391)) (q (w 0x18bc4ad4c918e4e 0x2e8e11c8ba292b7 0xd2e1a4834b005d 0x80c3354c938556) (w 0x325e0048086992b 0x32661648c4d058d 0x217c4448b271101 0x2cae47b8b2a9937))) (q (q (w 0xc8a64ec6710c91 0x1ebc0cd4c9f869a 0x2f8c2184ca1806a 0x1c4414f4ca3885e) (w 0x2042834ca58c12 0x31402680a2994f 0x1acc39e4ca9818e 0x29d40da4cab86d2)) (q (w 0x32be1db8c7c995b 0x154a658c3b707bd 0xedc1f14cb381c2 0x32de2b18726996b) (w 0x1c9a65cc0770a51 0x19d43034cbb8d12 0x32fe0708328997b 0xff2660c3910e61))))) (q (q (q (q (w 0x1ac4cd4cc3877a 0x15324cdc2dd176a 0x123c3794bb5889a 0x19fc65b4cc58906) (w 0x24962718924998f 0x1ce2664c2eb14ad 0x1c62665c6b306d2 0xf342764ccd89c2)) (q (w 0x1caa667c575079b 0x1c0714cd18aee 0x15a42b3891499a7 0x335e07089be99ab) (w 0x272266cc513143d 0x56c0c14cdb8d06 0x337e0b482aa99bb 0x2754670c607065a))) (q (q (w 0x912671c6750bca 0x117c2eb4ce582d2 0x2a1c2764ce788ca 0x33a60048084950f) (w 0x181a675c5e30c09 0x1ac43794ced82d2 0x90c52e4cef8956 0x1e04678c6bf0e72)) (q (w 0x33d61bd89b899e7 0x33de2f481510c0d 0x288267cc3b907f1 0x56c5274cfb87a2) (w 0x1ef41314cfd800e 0x284e33f8a128f7b 0xbec28b80810eed 0x34060d182c499ff)))) (q (q (q (w 0xaca681c2030ccd 0x34160b484f500b6 0x10a2683c5170a0d 0xd34398497d92fa) (w 0x342e0ae81829a13 0x2712686c37b0589 0xbd41554d0f8bc6 0x344e19987289a23)) (q (w 0x20468ac2fb055d 0x34662d489909a2f 0x38a68dc3330539 0x15742e74d1d8012) (w 0xd8c57c4d1f8b4e 0x34361718d0c9a43 0xf2691c05318c9 0x57463c49b39366))) (q (q (w 0x25ee128897a98f3 0x2f6a054c2130151 0xbac60142138752 0x300e2fc8c9497b7) (w 0x279a573c5f515cd 0x128c57049e78bd6 0x32562f28c9c95c3 0x182556c3b71559)) (q (w 0xa345c940618e66 0x2e4e3998b92993b 0x167a582c1bd1609 0x1b9a2cdc59b0056) (w 0xba2cfc6e50076 0x19e45f546e58206 0x2b363208acc8dcf 0x2e4a5f5c7331939)))))) (q (q (q (q (q (w 0xa345824b93837a 0x26ae14189aa960b 0x22da64eca850e4d 0x19d433f88b50d8e) (w 0x349612c803c8d8f 0x7a2693c01903cd 0x4d44a34d298032 0x19bc3328ac69a57)) (q (w 0x10bc23783e29a5b 0x34c61fe8d2f885a 0xf2699c25b0dd1 0x69c1624d3586fe) (w 0x41c23a85a29a6f 0x34e64e085550a9a 0x34ee24884670991 0x11ea69ec4710b45))) (q (q (w 0x22fa208c411082a 0x2a1654288a10ac6 0x320e42b8c8310a5 0x220a69fc05301c5) (w 0x19fc42b4d418cfe 0x351601485a29a87 0x15542a6810701c5 0x35260ba882e9a8f)) (q (w 0x211a6a5c46b08a1 0x2b2a6a6c8490506 0x12244e14acb8bca 0x1cec39b8533048e) (w 0x353e1be803c8913 0x30160ad8c050311 0x79249cc4331271 0x69c4dc4d51834a)))) (q (q (q (w 0x355638789fc9aa7 0x1625bdc49116f5 0xdfc6a74d57826a 0x14cc0918c249ab3) (w 0x1b8401e4c258a6e 0x35761418c1a9ab7 0x349a6afc2d7108d 0x1ad442a4d278c6a)) (q (w 0x358e06c83289ac3 0x23e42d585af0af1 0x86c3b489150fe6 0x1aec30389df01fe) (w 0x17944ea8675138e 0x1c1638285de8fe7 0x1d0a69fc12f1a7d 0x2404e4d658dc6))) (q (q (w 0x2c22482069acf 0x12641dc844e9ad3 0x17e412982049ad7 0x8126b6c6650cd2) (w 0x35be335866504aa 0xba6b8c5830aa5 0xf7a2c8c58d0b22 0x35ce283850b0a1e)) (q (w 0x35d62f181750c11 0x18826bbc1071a7d 0x34ae16486231a56 0x6a6bcc9070ccd) (w 0x18b421584270a3e 0x1f417b82ac9af7 0x2be40928c3c9afb 0x2b1424783630506))))) (q (q (q (q (w 0x30f648086ab174a 0xf26bfcbb917cd 0xac26c0c5bb0b7a 0x8b40c34d83845e) (w 0x32f62f28cbc9b0b 0x326bfc2e71afd 0x137426f82af02fa 0x161c2c1802e9b0f)) (q (w 0x362e1fa86249b13 0xa6a6c6c6290d9e 0x363e0bb894d043e 0x7ec6c8c0d9005d) (w 0x65a6c9c323064a 0x31da0cbc4d309aa 0x31de19483230262 0x341a6cac21f182d))) (q (q (w 0x7dc1914d9780ee 0x1ce44bb89c29b33 0xa44158884e9b37 0x5a438a8729065a) (w 0x19bc34788bb0c0e 0x1a8c3558667116e 0x3194166468f8bc6 0xadc1b088650656)) (q (w 0x1c5452e87390316 0x144c4584c658bc6 0x1c5c3478a6d18ca 0x136c45784f7099e) (w 0x137c26e800d0406 0x1a3e1b782c489ef 0x25422dcc5b9179d 0x1cdc45b8675176e)))) (q (q (q (w 0x17940f589410c96 0x13740068203116a 0xac25dbc73309be 0x213c1b08325190e) (w 0x1fcc0ba832d0e76 0x5742728cbd13aa 0x18ac41a86b909b6 0x18a41fc8039111a)) (q (w 0x189c35388b70c42 0x80c45a86b51166 0x137c26e800d02c2 0x2c025e7c7170d46) (w 0x213c5fb82810c86 0x22c457d8d0912ca 0x22ec2ca87510e06 0x18843158835179e))) (q (q (w 0x1aec35388b3116e 0x2edc35186b90d6a 0x133c38b87330e2a 0x22bc0b081f70612) (w 0x80c45a85e509b6 0x190e26f84dd001a 0x22f23a8c1330079 0x2ede3218b018e8a)) (q (w 0x45c01e83750b71 0x181c10d89c90f02 0x179445b8af10d52 0x10d43a488b50cea) (w 0x193c2b485671162 0x19d44e38a730c96 0x22f45db88bb13aa 0x80c45a85e50c86))))))))) (q (q (q (q (q (q (q (q (w 0x136c45781eb03fa 0x10d626f84dd001a 0x16e653987491161 0x19bc2dc46438cea) (w 0x1c5c32188b50cce 0xe1c53e45b9915e 0x1b54363803d0e52 0xc8a2dcc5b90da6)) (q (w 0x1ca4196864386ea 0x136c2dc88b70cfe 0x304445d45b9886a 0x33ca2dcc4350b72) (w 0x1cdc45981270b5a 0x272435186c50e72 0x1a2c34485690cce 0x1ca439588b50cde))) (q (q (w 0x13dc45946a993aa 0x35ac38287030c3e 0x136c38b89430cce 0x13de26f84dd001a) (w 0x1e0432782111391 0x271c35d85670a5a 0x13dc45a85e50cea 0x1a8c2d289510b5e)) (q (w 0x25dc39d802b01d6 0xd840728c8b0e72 0x31dc19483230262 0x1d4c45d86a9065a) (w 0x22bc21a84df0e2e 0x13de2dc88bd09b6 0x22d433387550d41 0xa435186a712a2)))) (q (q (q (w 0x39439c873b0056 0xca4191813106c2 0x136c45e84df0e2e 0x269c45d452d916e) (w 0x22dc296832d068e 0x10d621a85b909ee 0x13de1a8834f005d 0x14b61a28343005d)) (q (w 0x3922dcc0830561 0x2bba363c3290262 0x2b14483886505c6 0x21ec30385e5116a) (w 0x1cc457d866f086a 0x1d141ab88bd0eaa 0x3426d817f0b2a 0x1b560b484df09ba))) (q (q (w 0x1d54382c9651161 0x26e41bd88bd06c2 0xb6c169883510ca 0x340ad84db115e) (w 0x1b5442784df09ba 0x5a41968a408e93 0xc342564951909e 0x29040658965065e)) (q (w 0x22c457d88bd19de 0x1cc433787550e8a 0x21ec267874912a2 0x22dc26d88af086a) (w 0x1b5442781690ea6 0x5ec3a28a888197 0x3406585950b1e 0x10d443d84df09ba))))) (q (q (q (q (w 0xd844b240cb8daa 0x6943aa89b91162 0x178c61e88b310ca 0x53c5c98beb0e2a) (w 0x2c04427827d116e 0x137c26e800d099e 0x21ec3a984db115e 0x3a4483430d886a)) (q (w 0x16540ef8731016a 0x7e452883990736 0x7ac45e8c31116a 0x26e4164816706f6) (w 0x20d44328aab0346 0xb7416d82d31036 0x1c5c427830d059e 0x10d426f84dd001a))) (q (q (w 0x32c3a988b709b6 0x3a658e88b4816b 0x1d5448388bd1162 0xac427c87310e8a) (w 0x32c05a83570b72 0x136c4578753116e 0x32e0ff803c816b 0x7fe539874d1161)) (q (w 0x22ec26d88af0cfe 0x1d2c45b430d816a 0x20d404088f4895b 0xb5c16a884f1036) (w 0x137c26e800d05a6 0xc3445b44f9859e 0x204160430d8e96 0xb6c16f884f1036)))) (q (q (q (w 0xb1416381a3106a 0x16e620088b28b1f 0x1e0447c8cd51921 0x2d3c39d89770b5e) (w 0x1e0464846d5974a 0x1d261b38b4f175a 0x1d244a8c6b11779 0x22bc36acba50daa)) (q (w 0x10d443d84db0e93 0xc3445e80b51176 0x13742c7800c934f 0x13e443282cf09be) (w 0x20416f881a8b1f 0x56c0d182af106a 0xb3c26f84dd001a 0x213a578c4f910ca))) (q (q (w 0x26e41718835160a 0xd8443289b9858a 0x22f438d87391202 0x9f42978a1c9603) (w 0x1d6c458452f8666 0xd845dbc965175b 0x10d443d871b1372 0xc3445e84db115e)) (q (w 0x366a4dcc9a7116e 0x2a3c38a860f0bca 0xa0c1b181250572 0x133c58089b910ca) (w 0xc3445e843510f6 0x2edc45b460f934e 0x22bc18688bd134e 0xcb43544b0189b6)))))) (q (q (q (q (q (w 0x2c1442782e30556 0xd8c43281a3106a 0x183c0b0815b1602 0x3426d88af0e2e) (w 0x21ec38d84df09ba 0x22f405a88bb086a 0x183e4d388b7061a 0x26e42978af1109d)) (q (w 0x13e42c7886506c2 0x22ec18688bd0c1e 0x22bc21a887b016a 0x2c7c31140b589b6) (w 0x5f4155430d8c42 0x13e633888b4886b 0xa2c19b83351219 0xc5618c83150512))) (q (q (w 0x32297c1ab19e9 0x1c822c7cc590346 0x183e31b851505e6 0x32354c34f1535) (w 0x1fc44bd490d89c6 0xba4d3c7170cda 0x153406c89b9888a 0x2bc626d89bf1537)) (q (w 0x252a54dca9b0a9d 0x1c0c119494b86aa 0x6ac164470b8e16 0x2c1603e82ac9603) (w 0x30b258fc2ed1309 0x5941024bb78d76 0xaca5dec6690cca 0x16442834bcf8306)))) (q (q (q (w 0x124c1fc45138a26 0x30b611482788b23 0x30f631081b31365 0x72616f80110391) (w 0x2ae16f80110155 0x21c62cc0290305 0xb9469b4a4f949e 0x101c25b840a98cb)) (q (w 0x12de0888086880f 0x10ec252846f0785 0x31de1728a568877 0x1de2643c44d1add) (w 0x1b6401e47a78f4e 0xddc01e4c918db6 0x24da679c37919ab 0x332249bc4a30272))) (q (q (w 0xdbc1924d379a56 0x36761758b009ad7 0x362a6cfc0990595 0x9b40ef4d8b8dc2) (w 0x142c05885029b43 0x36960b7875e9b47 0x10aa6d3c1a70599 0x1dbc0094da99382)) (q (w 0x36b60c082b29b57 0x2c126a8c17d1aa1 0xf0a582c02f1296 0x36be1eb842b08ce) (w 0xa726d8c4d1115d 0x154a6d9c50b00b6 0x36d626d8bed148a 0x36de13b862b03cd))))) (q (q (q (q (w 0x184a6dcc67f0c0d 0x2ed235bc1910d6e 0x14c0514bb589c2 0xd2c6b14dbb825e) (w 0xbc2228ae29ac7 0x36fe22e8b689b7b 0xf84237840f0949 0x37062a684db07c6)) (q (w 0x22746e1c56d09d9 0x274445a4dc59162 0x2b3a6e4c8b71b8f 0x27444714dcb8e76) (w 0x17943044dcd91d2 0xac417d80869b9f 0x300c6e44dd18556 0x23a451588e29ba7))) (q (q (w 0xf144e08dd29bab 0x375e1a387309ba7 0x372a6ecc5f50e31 0x15346e685a506c2) (w 0x136c1ba83c51806 0x374c5f6831d0e62 0x377613882329bb7 0x237c41f8bf910ad)) (q (w 0x18ec0bd8ddc9bbf 0x10f406c802f1bb2 0x2fb4190831d1bb6 0x12926e9cdd309b6) (w 0x22ea6edcc030b3e 0xdbc0dc4dc59b8a 0x1cec45e41b982ce 0x37862d283611bbb)))) (q (q (q (w 0x11bc207862d1bb6 0x2c1f189c107c2 0x2126edcdd306ea 0xe5c1b78aa91952) (w 0xe4e01c82330726 0x211446e8a1310b9 0x210c6ba885a872f 0x27e41c94a1391b6)) (q (w 0xbc20e84210a0e 0x1c2a6843d07be 0xc7406c83210016 0x374c6ed84db17da) (w 0x35d617e82aa8727 0x22ec45b8ba7159d 0x169424d8c031ba7 0x1cc41ba83c50726))) (q (q (w 0x136c6ec8bed063a 0x2f4404343939bb6 0x2fdc42e4ddb8562 0x284c39d884515aa) (w 0x27e46ed4ad5948e 0x1c1b0873115aa 0x153418e85a50b76 0x37026f1cc030aa6)) (q (w 0x22ca369c5bb0da6 0x291c0b3818b0c26 0x370419086a3144a 0x1c5c6018a470aa2) (w 0xf8431486351bc6 0x27041e283e30056 0x6e26e0c00b0726 0x376c56a41b98636))))))) (q (q (q (q (q (q (w 0x1c1b081b90e62 0xca20dcc5a50076 0x6e40c4815d0682 0x1c5c3698dc10a8e) (w 0x300c31486351bc6 0x27041f0802b005a 0xe4c00583c507c6 0x22b46e188d28373)) (q (w 0x2b3c478431b91e2 0x23844d488d88da7 0x9d44fc823295ab 0x19d45fb49f9805e) (w 0x153421e89f89b83 0xc7406c832109b6 0xe4e1c981b917da 0x1cea4fcc2f717cd))) (q (q (w 0xdd436985a506c2 0xe4c24d8c03078a 0x6e45f6831d0e62 0x21540ba883c8373) (w 0xc765238609159a 0x37121c9c73b0da5 0x154c2d984cf1982 0xac07183c50aa2)) (q (w 0x2704003800b07c6 0xaaa6e1c1b90072 0x37964a58de385c6 0x1e7e458879f109d) (w 0x18124d0c27d1341 0x141a6f3cdcd158e 0x38c5f64de9883a 0x2c00383df0056)))) (q (q (q (w 0x37ae01c81b91b86 0x38a6f6ca89110d 0x10044414def8206 0x37c6544888910fe) (w 0x37044404df39bda 0x37060308887105e 0x1c5f68def0a0d 0x37ac20e803909b6)) (q (w 0x59a0dcc1b91b86 0x370e01e897f04a6 0x37ae09c81310aa1 0x2c1f04dc39b86) (w 0x23be56a88ee9beb 0x19945738a471449 0x37ac6e1803d04b6 0x37d420783c51382))) (q (q (w 0x94c3334ad58372 0x302c40a4dc384b6 0x22ca6fac88510f2 0x1ce445b8df78d56) (w 0xac41b854c9bf3 0x2b5438b83e31382 0xf256ac00b000e 0x154406f8dfb86e2)) (q (w 0x238c33888e89bfb 0x4e46fd4dff958e 0x2b540dc89c11bfa 0x37f61c3803c95ab) (w 0x7f40b34e01870a 0x38166f483de9c07 0x36d40718def0056 0x2b5426d800b000e))))) (q (q (q (q (w 0x17e46e14e07806e 0x27444754e079c0e 0x4c44df4e0991ca 0x381c01e4e0b8272) (w 0x381e0dc8ad51c16 0x37ea706c17f0465 0x381c0dc8ad51c16 0x103c1d883e08373)) (q (w 0x106c23783e495ab 0x2b1e56387289bf7 0x273e47189cf11d1 0x16e645d85b9116d) (w 0x37ba703c75b0b89 0xdf41c94e0f809e 0x15342d28361078a 0x38464e081b9123e))) (q (q (w 0x1712709c73b1c11 0x1534708837d0eaa 0x6e401d8037123e 0x16941c94e119382) (w 0x23ac2f28cfa9c2b 0x22b4472889b11e2 0x386617188089c2f 0xf42dd891f0a99)) (q (w 0x153270ec9c11c37 0xf1470e891f1c2a 0x38764e08deb06c2 0x386e4e08deb1c35) (w 0x387e44089d11105 0xd847094e219512 0x247c2a685a50ea6 0xf147088e1d1c36)))) (q (q (q (w 0x32708c9c10372 0x38762a98e1b81c2 0x30ba711c3c50725 0x243470e4c2f8c5e) (w 0x38960c282329c3b 0x153423483b31c09 0x36d40988e0f09b6 0xab2713ce111c0b)) (q (w 0x16ec6a74e2985f6 0x38446da81311c4e 0x238c35a88da9a9f 0x2fe633a8bf89c4f) (w 0x2204443882f1092 0x14c04e4e2b9512 0x38be1d883f89c5b 0x38547024e31881e))) (q (q (w 0x353c7088361078a 0x35866b088529a9f 0x1b4a702c2e31c41 0x35244244e159bf2) (w 0x388e1b08e229c43 0x353a719c03b0b89 0xecc0064cc19982 0x38d61db87189a9f)) (q (w 0x33046da80e1001a 0x33060dc8e1109b6 0x384644086731105 0x38de43d8beb109d) (w 0x20d271cc94b0561 0x216a59ec865167a 0x221c47888431726 0x2db65b6885c9727)))))) (q (q (q (q (q (w 0x326e43f8c9b105d 0x21cc46d8b271085 0x2ee41554e3b91c6 0x252c50b4bb985c6) (w 0x32ce2718cb29c7b 0x153271fc03d0936 0x35b26a7c9251a9e 0x35b2720c25b15ee)) (q (w 0x128c65a8d6d805a 0xf448f854d15c2 0x390e4e08deb1c82 0x18ec722ca2503bd) (w 0x93412b875b072a 0x26fc1be85c50eb2 0x107421085071c1e 0x390459585e10be2))) (q (q (w 0xf1401d825b1b86 0x33047218e0b09b6 0x383c6f44e478372 0x136c2a6854f165e) (w 0x2cac6b683de9c93 0xa46588d6e9657 0x2cbc2a980e30056 0x392e1ec800c9adb)) (q (w 0x390c70584db1ada 0x2caa6b6c1b91982 0x2fb42518e0f1bd2 0x39246b68009007a) (w 0x33047218e0b09b6 0xf2595ce470372 0xf25f6c54d0896 0x138c5f64d6d95c2)))) (q (q (q (w 0x1c5c190866a97db 0x32721c54d0aa2 0x154a723c25b11ee 0x199433487170642) (w 0x18cc31686ec9c9b 0x3946251803c9c9f 0x32cc7218e471c9a 0x33040dc89c11bd6)) (q (w 0x24940064deb9656 0x2cac66081b9176a 0xe5e1cb88ea9c87 0x3932723c3711655) (w 0x6e47258b2f126e 0x390c7238e3f1982 0x6e66f58e0b1656 0x38a49bc34b0561))) (q (q (w 0x273a595c1070262 0x291c30249cf8e4e 0x13842aa4cc19bfe 0x26dc0048b2b1bd7) (w 0x32d46664e439382 0x391e0dc8475136e 0x239e4768a2111cd 0xe40988a450aa9)) (q (w 0x393659585549c97 0x30544e7cdff139d 0x16141e285570e96 0x394e72384db0372) (w 0x39562f08627148d 0x1c2a72bc03b0715 0x273c1c8870b944a 0x94c12b825b1caa))))) (q (q (q (q (w 0x36242c28557078a 0x6e47238475038a 0xf7c0048e4c9cab 0x391c726c4db165e) (w 0xab272cc1b908ea 0x11d44a58e5b85c6 0x392e725838a9cbb 0x140431a8e2b1cba)) (q (w 0x136c2c2857b1caa 0x391c72c8e530372 0x392c70282ac9cbb 0x21ec3188a891296) (w 0xf1472c8e5d1c2a 0x1614280857b06c2 0x11d472384db1ca6 0x388a702ce550372))) (q (q (w 0x394c0dc8e470b0a 0xab2702ce050b4a 0x32c438c4e159296 0x11d472683e49c47) (w 0x392e3c1803c9c8f 0x32726c0590019 0x39565588e538b86 0x34050854500b1)) (q (w 0x1b7401e40a19c82 0x7141bf837d1c96 0x3814723841b08ea 0x4c47264e4b8372) (w 0x2d5c66a8e59826a 0x170c72c4e5d8f06 0x1b241bc803c9cb3 0xe2a72ece5d0d96)))) (q (q (q (w 0x2a2443d40a18142 0xe54006880b1cbf 0x39862bd8d8916ae 0x4c42aa865d1ca9) (w 0x397473086cb0716 0x39566c484db0c6a 0x7e401e85f91549 0x33563c18cd4954b)) (q (w 0x31342aa8d3f0591 0x393c552844b05de 0x18dc3168cd504b6 0x3912626ce590eba) (w 0x17c4050863b0602 0x9346e18b570bc2 0x136c1c5825b04ae 0x178c473424d9b12))) (q (q (w 0x396412648d991b2 0xe6c654424d89b6 0x96c5ab80a1060a 0x2866c484db0716) (w 0x4c47278b571c99 0x28401c8037026a 0x392c72a8c4d049a 0x14042c28d8907b2)) (q (w 0x390c26d857b0b0e 0x391c20e84210836 0x6e423a81c5078a 0x2c6b640a19c0a) (w 0x93623a89b7196a 0x38645448e210c11 0x17141c58ae10bc2 0x4e455286350e82)))))))) (q (q (q (q (q (q (q (w 0x239e2dd803c8e83 0x77c6f94ae18272 0x88415f82c31c7a 0x128c334805918f2) (w 0x17141c5800d1522 0xf7c210874115c2 0x14fc29d8475078a 0x2a942c285010af6)) (q (w 0x390409c824d1b12 0x38140dc80a10a7a 0x93472888f6849b 0x28409c853d1c82) (w 0xaba050c1b91c0a 0xb94157424d85ce 0x1d0601c8e56857f 0xac415582e7010d))) (q (q (w 0x215c511885495c3 0x2fac4264c4d943a 0x1c9a66ac879115a 0xba626cc4d1c22) (w 0x2a244444d6d8b02 0x37966f28e5e9be7 0x14f433284a30dd9 0x19ac22586ec9c0b)) (q (w 0x370e6e181fb0cce 0x273a708c9b70371 0x1b743c14e41948e 0xdd405047838b76) (w 0x7ec5528e249c87 0xca2722ca13063a 0x88c0bf8e479c36 0xd0c13a8e45126e)))) (q (q (q (w 0xf7c314837106e6 0x14040508475078a 0x6e470885851b12 0x3724548803c9c8b) (w 0xdc472283c50c76 0xf7a722c0a106e6 0x28844784e4b8c6a 0x392c3ae4e5191d6)) (q (w 0x390c2c284751c8a 0x38460dc8e110af6 0x19aa721c4a50079 0xedc6664e4583f6) (w 0x239a708ce111cab 0xf146e448e7870a 0x396631983de9caf 0xf7c2c2862d1c81))) (q (q (w 0x39642ab83c507c6 0x39760dc84751c22 0x128c4cec99d0019 0x393e334825b1c9e) (w 0xe5e5098df9072d 0xe061c183810079 0x1514194834b072d 0xdd46e185f91c9e)) (q (w 0x362431b862d03f6 0xf8c1ef84db0b0a 0x39640508361078a 0x39740dc84751c22) (w 0xbe415640a19caa 0x235c35a88de8373 0x1aac35388d48707 0xe452243838706))))) (q (q (q (q (w 0x26da1cbc54d1c92 0x16144db4a138af6 0x38460ba885a9b87 0x2214438836311dd) (w 0xf7c23a854c91df 0x2bb45644e4f965e 0x2b2c4404aed90da 0xcdc54789169cbb)) (q (w 0x24040928b8712ee 0x3986141836314aa 0x2402731caed1cba 0x236c47188730d6a) (w 0xd8c59e4e65910e 0x203c64d8e3b15da 0x38ee4078e629937 0x22ec71d8acb11c1))) (q (q (w 0x140415648e18da6 0x38ac4a582e3072e 0x2b2e7278d3907ba 0x3082477cc9b11dd) (w 0xbdc610c0c71016 0x14043698e2b11de 0xf1469c8acb072e 0x1d6c7278421083a)) (q (w 0x1d2c72786290c6a 0x2bb41b18e5c91df 0x221c1b188729597 0xe4e1c98acb1937) (w 0x2b3445a4e3b8da6 0x398e39b8e271cbb 0x2b2e7328acb0e75 0x1b4a72ece5d1175)))) (q (q (q (w 0x185c5584acb9596 0x399671d863d059a 0x34fc732862b1cc5 0x1b4c0158d7115a2) (w 0xf1459783df07c2 0xb8c7154e658b4a 0xec0db82cb1ccf 0x34fc09980070b8a)) (q (w 0x27042a9802b15a2 0x1b4a734c9b707c6 0xb8c6b04e6b878a 0x2b446da4d618e6e) (w 0x56c15785010106 0x202c0068abb0596 0x37046b04abb9c56 0x35fc7154d61948e))) (q (q (w 0xf747358d611576 0x18d456585a51cd2 0x2841e28e650c52 0x23be47785a50e96) (w 0x23ba55dc1b30599 0x383a477c7530eb6 0xd8c4314acb8266 0x340d6803c9ac3)) (q (w 0x2741664d7f858a 0x3401e82ed035a 0xb9c64241ad9afe 0x3972642c2cd058a) (w 0x136c1f086290ea6 0x3532477c3c511de 0x2d5c0064a499492 0x153c372804f1a9b)))))) (q (q (q (q (q (w 0x18f43628a089aff 0x2b2c2a94dc1965e 0x1e40064e658a9a 0x5840064e69805e) (w 0x39ae09780dd059a 0x374736cd4d005d 0xec7034e6f81a6 0x199433485f9040a)) (q (w 0xf8c4e0802d0a9a 0x17e406586669ce3 0x39942258e069ce7 0x1d2c7388e490a0e) (w 0x2a844778dc1083a 0xccc18b4e0791de 0x19a471982049ce3 0x1c55085d91c67))) (q (q (w 0x154c7328ad10a0e 0xb423483e11c9e 0x381c72586350056 0x21fa703c74b11de) (w 0x39d65448e2112aa 0x39d4041807b1cd9 0x39bc4df85070b6e 0x392c4e0874b078a)) (q (w 0x2cbc314841d088a 0x39b64778e070126 0x252c0178e0d0019 0x39d4283808300f6) (w 0x39b438086610eb6 0x2cbc725841d0c52 0x381c04984451382 0x1c063a588ef078a)))) (q (q (q (w 0x88c33385e10c11 0x2d5c0068e3d02d2 0x392c31486ff1cea 0x26dc6c48a1307be) (w 0xf143a5870108ea 0x270455f470191de 0x23bc380871709b6 0x89611282b08e03)) (q (w 0x141a477c49d1489 0xe5e1cb8db51596 0xaaa703cd1310a1 0x23bc2a64e0d8302) (w 0x1c0472b4e3d8e86 0x1b8c0d486269c97 0xb341788e2c9cdb 0xf4716c1a7058a))) (q (q (w 0x177c09480e29ceb 0x32c6b74e778aa2 0x2704016866b0126 0x17c454889b707c6) (w 0x38846a0860a9cf3 0x199a5c9cb931512 0x16f439f8c731566 0x18ea559c5f11522)) (q (w 0x2acc5374c739242 0x392c3808c729567 0x35c436d875098e7 0x2cbc1ef8e4f0cca) (w 0x18c454885f11cf2 0x235c45488528ea3 0x3740064e7b90fe 0x17e432e8555007a))))) (q (q (q (q (w 0x1e0c3a186df0e32 0x1b7c0fa86669cfb 0x220c50e88569cff 0x60471c4e819332) (w 0x103c0508e7c9d07 0x31cc3a886390836 0x1bb273ec7011c96 0x39246bf8e85806e)) (q (w 0x35fe2a6844b0a0e 0x22ea743c17b02cd 0x36247418e899d02 0x10746bf85570a02) (w 0x39f431c8d3907ba 0x1c047258c730ea2 0xbd451282ae9aff 0x35043928316944b))) (q (q (w 0x22ec73ece810c0a 0x7ac73a8a251492 0x1b7c6b786690bc2 0x324568803d000e) (w 0xac01685531cca 0xf144db83e31382 0x1b7c6a64a258b7a 0x1ec041802f007a)) (q (w 0x3a0c6c44d4d8a0e 0x326a6cd4d0a02 0x1e401e86df1ce6 0x3a0e169829c9ceb) (w 0x2efa745c86f10ae 0x3a0c42d4bbf8cfe 0xcb47458bbf10e6 0x74c0d382331492)))) (q (q (q (w 0x9a40fa8e7f04ba 0xbc050803d0dbe 0x3534283805b1cea 0x16f40508a2507ba) (w 0x103c20d87831afe 0x31cc3a88639083a 0x2bda5dfc7011c96 0x14f401e8d4d8dbe)) (q (w 0x28942de8bbf1b12 0x35fc207841b0f06 0x31cc3a886390142 0x2882512c7011c96) (w 0x289446c4a218bc6 0x31cc3a88701078a 0x1b7c01e4a259c96 0x19a401d8204977f))) (q (q (w 0x1c5618e3298e7 0xb42a9809315a2 0x26dc1f189c10056 0x5660ac8e509aff) (w 0x5243bb4e338e6e 0x21fc562886a9ca3 0x21bc56288829ceb 0x38cc0ac8e750d56)) (q (w 0x1c04512875c9c67 0x177c0948e48944b 0x153c20e841b1382 0x284c2da8e4f0a9a) (w 0xb4c16e88129cff 0x153472489c09d07 0x189a745ca251426 0x17c436d866704a2))))))) (q (q (q (q (q (q (w 0x3a2c2d98e31007a 0x19aa746ce4b144a 0x38ca747c66504aa 0xf144e085531c5a) (w 0x69c7194e2d8b4a 0x198c017826904ba 0x141c73280790cba 0x17e40068e2d07ba)) (q (w 0x18ec01e841d0e32 0x16942d98e8d0c72 0x284c05083c51d16 0x1c047258a251cfe) (w 0x107420d8bde8cc7 0x198c2db8e4f0a9e 0x154220dca251426 0x198e07180cb0946))) (q (q (w 0x30ac07f821b1729 0x1bcc30587290b96 0x22dc64d867f1332 0xc6e18d87370e72) (w 0xc6c6428e6b0aa1 0x133c36b86311726 0xc6e35183ff09b6 0x2322512c2f5055d)) (q (w 0x2c5c2f18b938ada 0x209a58bce811cfa 0x2c5c455885b1722 0x2c5e05f8a251492) (w 0x22404382f50189 0x4a40978e6b162e 0x1bb42de85510192 0x136c267831b0c76)))) (q (q (q (w 0xe463c81eb09c6 0x2c5e2db8e768637 0x35bc0b086630636 0x1084332866b1d1e) (w 0xac0168453083a 0xf8c1f08dfb1382 0x1c5c26d84e3136e 0x2841e28e4b0836)) (q (w 0xd5c72f431b8e02 0x2744437441b8e62 0xd8c70f4b9190da 0x2e467048e131722) (w 0x39242078ab30b89 0x2a4473c87510c7e 0xc6c6e187010142 0x1d146bf440f9c96))) (q (q (w 0x1d466e189c10a9a 0x902559c04d0019 0x103c31c875107ba 0x392c18d8dc30e02) (w 0x103c3aa831a881f 0x29142228240881f 0x370c20780390126 0x2b9c006440f8636)) (q (w 0x1d1418d4751807a 0x1ddc2c78b90972b 0xe741d0841b0112 0x1c041e28b9506ae) (w 0x16941f0841d0e62 0xf8c01580e30aa2 0x136c4e08dc309c6 0xc6c3aa831b081e))))) (q (q (q (q (w 0x19ac3318d6e8837 0xc6c6e1841b0cca 0xac4e084e30e2e 0x103c26d83e3005a) (w 0x13c407e84ec8837 0x198e3d381788b1f 0x29245448df51091 0x29443188089018e)) (q (w 0x1bb41ab839d0742 0x19943358161172a 0xdc0068b171c96 0x1074210841b0072) (w 0x37ec4e0832d0056 0x138c39883e307c2 0x370c207871709b6 0x22c2044c7010636))) (q (q (w 0x2ba448f431b93b2 0xc4c11f81f0881f 0x864379441b862e 0x16ec52242198df2) (w 0xaaa380c54f0aa6 0x112c62847a785ca 0x9ae135823293b3 0x39ba574c44b18a5)) (q (w 0x16dc4df8b178dfe 0x2f7e4fa8882972b 0x30ae09b812f0aa1 0x221c43e856d10f1) (w 0x22045f5885498a3 0x220c5f5885698a7 0x2b4c5ef8880990b 0x2f7e4a58d1095a7)))) (q (q (q (w 0x22ca6bfc6730de9 0x370e39b88b50d6a 0x236a6fac0990079 0x15b44664b939726) (w 0xc6c45d4e1391d2 0x38b63a380889c3f 0x11d4732871d0a0d 0xf7e26d8b2f07be)) (q (w 0x291438ec0391c1d 0x38ce26d8e651b6a 0x562725c7590111 0x39ae71683c50b72) (w 0x2241f0862d0c66 0x6ce0d982c49cef 0x15a73cc2050cd1 0x2b442e2800718e6))) (q (q (w 0x15342a980931586 0x39f62dc86d298e7 0x39e2560c03b1581 0x1c02b803b0d92) (w 0x154c0498ad10b8a 0xac01684750a9a 0x39ac3198e59165e 0x22473b84db1c5a)) (q (w 0x18b41ef46339c96 0x1d3c0448e770c66 0x3a3c37640898112 0x300c00643df8cca) (w 0x376e1a08dda8c67 0x245a701ce030079 0x5746064e2d99e2 0x300c6604e4b8306)))))) (q (q (q (q (q (w 0x270465983c5001a 0x376a72cc0891a12 0xf8c016802b1c96 0x270472c86351966) (w 0x376e04483e10142 0x1c62725cc670079 0xf40fe832b0a8e 0x2d646f34e598bea)) (q (w 0x39de0068c031cd7 0x34241e28ddb0c52 0xf8404489c11966 0x376e2b688a49a13) (w 0x39e615880bb0555 0x32684c9b71a11 0xbc1918e7f83ee 0x3a361ee8e8b8696))) (q (q (w 0x1ec0418e918c72 0x1ec0418e8c9d27 0x77a746c4db0a0e 0x6841378323054e) (w 0x340be803d03fa 0x7472780930b66 0x3a4c7468b2f0c7a 0x136c283807b194e)) (q (w 0x5f40d28e02854f 0x24c2d9800d0bea 0x3a34597863f1c9e 0xa9c26d850700f6) (w 0x3a3605080891a12 0x24c00685b31cb1 0x3a343148b2f1c9e 0x1ec04480a1054e)))) (q (q (q (w 0xa9e68484db0a0e 0x18f474883410f15 0x11a46b88a6907ba 0x20c03d82a71d16) (w 0x136c0508ca70a0e 0x32153c0891a12 0xa9c03d8e599bb2 0xa9e68484db0a0e)) (q (w 0x18f4006817d1449 0x3a2e1a089f8944b 0x289400684db1bb1 0x107427f8b2f1966) (w 0xa9e0448d09054e 0x136c38c815f1551 0x3415380891a12 0x342426d850700f6))) (q (q (w 0x32cc0af800c944b 0x1c7c59782af0e32 0xa9c512841d09fe 0xa9e68484db0112) (w 0x1c7e1a58a71126d 0xa9c23a85011b12 0xa9e04480a11a12 0x3662512c2030655)) (q (w 0x34260178a718686 0x39da6ccce13114d 0x27042718089078a 0x136c1f086291c27) (w 0x384a73bc0891bae 0x38444214e1389b6 0x291c304831d1c23 0xa9c1f08635078a))))) (q (q (q (q (w 0x18cc73b8e1309b6 0x136c4e084e30112 0x18ce0e9825c863b 0xc760448dd70639) (w 0x380a709cba91059 0x29d25a8c5f516a2 0x128c7358627068e 0x6240068b510bea)) (q (w 0x18c465980930a9a 0xf844e08ad5005a 0xa9c05083c507c6 0x189a153c31d0112) (w 0x396256ac49f0946 0x2241538db501c2 0x32cc72c42a7863a 0x2241538629165e))) (q (q (w 0xc7438c42a7863a 0x3702153c2a70be2 0xcaa6e0c6290c56 0x396601e8e0381be) (w 0x15342a784691b21 0x353c5a58e1c9b23 0x379a735c089063a 0x3a365238e77878a)) (q (w 0x16ec01e81fd1822 0x39ac15380a11c7a 0x22418e870101be 0x29c46c84c118e96) (w 0x36461c1873694e3 0xf1453885a51c12 0x224735831d0142 0x22d2538c2a71822)))) (q (q (q (w 0x39ae3948c118cea 0xa9e15383c51cb9 0xa9e153875314e1 0xc8a538c1a104b9) (w 0x2a6c72ec1fb0686 0xa9c18e80890142 0x154c18f866a9d23 0x3a4e2a48324863f)) (q (w 0xcac0fd8345005d 0xc7c234831f0a92 0x38742a48a34863f 0x1524512431f863e) (w 0x3a4c74843459806 0xd1470e80a10112 0x28404482a71d22 0x2847488345063e))) (q (q (w 0xa9e153831d0112 0xf218ec1650e31 0x13840498ae91d1e 0xc7e29682328127) (w 0xd160f986330465 0x18fa135c1f304d5 0x5d441944699cda 0x1a9c4f24633909a)) (q (w 0x972574c671146b 0x76613683a503b2 0x9dc1d282eb1c75 0x399c1c94e3b8c7a) (w 0x316c71d862b0da6 0x1b4c2d28e628727 0xb5443146d3878a 0x398e38485de9c77)))))))))) (q (q (q (q (w 0x20da733c5e511c5 0x9ac01748378056 0x2d3441e4e918a5a 0x2b2442a4e939592) (w 0x30bc6e94e939d26 0xedc1d8800b078a 0x376e6ed88ca985f 0x238c44c8a3511a1)) (q (w 0x21a42b68862946b 0xa9e72a82a69d2b 0x39562d985b70079 0x37ca74bc4a30dd5) (w 0x6045ef4df39c6e 0x60c5318ae097bf 0xf946f9802b005a 0x37c26f9c8bb1bfe))) (q (q (w 0x37cc31681b717a6 0x22ec0058009185e 0x37fc51a88e8985f 0x37c63ac85c4946b) (w 0x37ce29f8be11b11 0x284044847507c6 0x1cdc45e4e99854e 0xf42de85a51d37)) (q (w 0x23dc4ec8e8f0d46 0x3a641db82a70a7a 0x2846f982a691ef 0x37ce296832693b3) (w 0x1c9c6e64e9d83e6 0x39b46c04e9f9bfe 0xe4c4fc812c9d43 0x1b4c3158e2b1296)))) (q (w 0x1d2c1ec85a5078a 0x15ec2c384750142 0xa9c2c289d91d32 0xf142c28e9f11ee) (w 0xe4e47b82a70aae 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(19,224855228514332),(26,222656339492894),(43,128658296758419),(47,240186060172929849473479458841),(48,1008898684031033397),(49,29319587423453350765805598),(52,56630553681956),(68,8707912661913830965434),(69,101167350997015),(71,4685725226541284319257),(73,71335294344912241560207555),(80,1062977619862528191),(83,91882531750321765860360232),(84,1342132618984276011),(85,4464440851152175808532),(90,14295916665),(101,1058459173606678686),(116,1053912139377156187),(118,3542202753600092225566),(130,851282594758877330),(134,1008927823371681944),(142,8523096095),(143,1270064574820999191),(146,571987942693027871),(150,1008928922883293336),(159,2535581004225256763797054691835929),(172,9372081028507380990020),(181,2576140873485902449560434032058396),(203,31132976175410885589000222),(204,68312389428000567644946627),(214,7600932361161931997330),(217,1040435979876753583),(220,136901815607444),(226,128106796474565),(228,4464440851153048338457),(236,589329885639443083959662354592),(255,140196122034267),(265,1459212463790161989),(268,62129789599789),(274,815246651786821780),(285,499930348118155300),(288,139104060408012),(290,50583239729188),(294,824258248618221716),(309,8707709982336936681636),(323,53881774465043),(332,986394981894955163),(339,1062977619929817285),(349,4095600572761775923226),(351,824258248953856148),(352,6752323574330410852500),(364,418867204697006109),(390,8560329705973391835302),(394,37781736065328029788094490),(397,123159530414173),(398,14094262435),(399,71334150471115093757477028),(418,39549320100205198233345256197312585897),(421,112162871140533),(430,139101912670389),(431,138554371817629),(448,113262516986039),(449,1080992568865448047),(454,105015508500628),(457,74962108728771123162554565),(459,4746660793811798592015280780124346),(483,4899495972),(484,46734143701000),(486,414377900465823817),(495,628946084214071732561583390922),(512,69827377897575),(515,101553901350688712183808008),(519,8818561601159636050084),(520,71334740848004541286244489),(523,614090803816416128959495078054),(525,737844302162181460226912567322),(538,846777897163497635),(539,12175256455500821782597),(541,589327771199949475862355165379),(564,5172628539734807906794770336891055),(580,2576143350272859847990536810676254),(586,8560293671679284551816),(596,2535541389237231457416395994005534),(598,2089072),(603,995412076083191954),(619,218259165700130),(629,3136320322089578283044),(635,139101912670395),(636,15704399981),(649,8301994215350193037460),(662,13691756731),(663,140203236188329),(666,56826413176181623748255826),(685,98966449619093),(711,46734747664413),(712,114912388505794),(713,139103322218668),(714,139103053717676),(716,72846488539929276753395888),(717,1135030266232520916),(719,1144046262788374758),(720,623992812530671267157087068330),(728,15168397459),(732,138554573111423),(735,139653010940122),(737,15772303523),(742,240188780329946066672513417240),(766,563000536661114930),(775,1121513418693992617),(793,954862088324022309),(801,140200350539946),(802,2576175533992838726853761161199640),(803,90069069184355891866329122),(808,817073675336435017756311044138),(815,8818602137952919707802),(817,22971509232241996432949276),(827,7181344845),(829,314474553006008669839607316510),(839,102816686727334),(844,138554573168874),(845,8781708649255744790691),(852,1139539911093215405),(859,481941791554527273),(867,65893504672012992762839186),(872,1085495069048692899),(874,572025879736836155),(882,112161730027669),(883,7181082669),(896,77077655067571434596901018),(898,123153825882174),(901,72846377661291605537865796),(910,113811936993429),(911,7527127368819182772372),(928,1144028117624897718),(932,981854546144665659),(936,71939609590682877617750162),(943,213859441066002),(944,414377900465627161),(945,216058464321554),(946,26374594578),(947,218257487577106),(948,220457182003228),(949,224855362748446),(952,3318025),(953,3350793),(954,27203708975719462916685852),(955,65289410679062857581273236),(956,217708402933788),(957,220457316237342),(958,222656205258780),(959,3186987),(960,213860246470686),(961,9408897943914786971846),(962,217708537167902),(963,855785096552505507),(964,3219749),(965,8892186430823445373088),(966,3219755),(967,25390246315180194898550802),(969,3252503),(970,136903762026520),(971,3219739),(973,53332622811168),(974,92367097372725),(975,1008905280966795323),(976,3318049),(977,25692736060538478311809058),(978,3219787),(979,846777347407683748),(982,3252519),(984,3219805),(985,3219821),(990,1841999188716781608),(995,3219773),(996,4575134837390646280220),(997,2877975834164675854366),(999,139100771770522),(1001,3219781),(1002,3252549),(1004,3187015),(1006,3252551),(1008,3187019),(1009,3318091),(1010,181973603860498),(1011,68726389317673),(1016,1071985919098699949),(1017,314474553006008668742176325705),(1018,2039920),(1019,71032730817084561135534275),(1021,1121523314298650777),(1024,37480832969676653955743772),(1025,3187055),(1026,1121523315104096440),(1028,828761848514101396),(1029,959367887847751827),(1030,71939757254721205549359317),(1031,819747501359702073),(1051,552187756521978180129649016978),(1056,1751943140833026114),(1095,981894675970039877),(1108,68727060521013),(1121,131949784424501),(1127,136897586749493),(1132,9298276037814033252420),(1136,345768760504157697594550877792038726172698),(1139,9408843900718117511326),(1143,131407344656581),(1145,7969952822025031950489),(1146,828761848581218452),(1147,8707921676811412136133),(1148,215509513912350),(1149,31132717844412317951049746),(1150,68312389428000567846273219),(1151,1008922878186094661),(1152,69826370822199),(1153,104466155479194),(1154,9408897944465281007823),(1155,139104127639708),(1156,33852911673072115048103966),(1157,3136257270044453732370),(1158,120410684801186),(1159,25692477869176789232009237),(1160,1062978719374139562),(1161,2804125800877313556508),(1162,216059135492124),(1163,2878034374362090684444),(1164,8781708649255677542556),(1165,139103053766828),(1166,120410684539026),(1167,14698569890),(1168,15772475602),(1169,103366643671194),(1170,999920078253678739),(1171,66499000698568177783922842),(1172,81919790981202),(1173,8264952076524132671509),(1174,8744747603266966757530),(1175,1017906985281282087),(1176,130305752391836),(1177,60480320782378),(1178,1058452577610719378),(1179,918837140468826260),(1180,111608819728491),(1181,1085496718316355754),(1182,132507192058014),(1183,1121523314097201315),(1184,62129789820970),(1185,1071985917487964323),(1186,1148549312122773662),(1187,131404995747998),(1188,2711877),(1189,13691756725),(1190,7248601124),(1191,53881774612516),(1192,69826572410959),(1193,1121496924677259414),(1194,6912770084),(1195,68725987041340),(1196,69826572509246),(1197,1121523315305259177),(1198,824258248953872534),(1199,16980213949),(1200,1013431976647631002),(1201,104465887043734),(1202,69825498669118),(1203,140200283381914),(1204,8117540287063797637315),(1205,8670969634171383308442),(1206,1121500773102297238),(1207,1139515171880214682),(1208,76171182144862937689981130),(1209,68727060881444),(1210,240188780772676932740309024792),(1211,8523472958),(1212,8523489359),(1213,102266125508775),(1214,534852968530378137405884260450),(1215,113262516822174),(1216,1040432131384615062),(1217,8781695141208057634985),(1218,102816686727318),(1219,69826572509222),(1220,6912786470),(1221,7382818886),(1222,69826572509254),(1223,140200014946454),(1224,69825901346895),(1225,986392784549527699),(1226,508960089911664648),(1227,252231819259576340),(1228,8389533788),(1229,4464494909193460293657),(1230,67103463608383189422661794),(1231,508960090515644448),(1232,562984042241630234),(1233,102816686710948),(1234,7010609525906390458528),(1235,8781708641010212880551),(1236,69826169856062),(1237,69823804902848700724215863),(1238,8302007703607811686536),(1239,116004181540884),(1240,216059739791394),(1241,71939646596776409353797790),(1242,139100570427540),(1243,121510263562434),(1244,1058466322579816604),(1245,70126220762173494508462216),(1246,8560329682332281020552),(1247,999920078253891738),(1248,14228742341),(1249,33854018603831621241389086),(1250,59380205264969),(1251,8389484636),(1252,213310356422684),(1253,8154438278809367519396),(1254,265743167897444377),(1255,9298240005709620805700),(1256,7584178244),(1257,101167217803325),(1258,8389484604),(1259,3136320333084090449948),(1261,68726725288021),(1262,990912328639266911),(1263,68726054035529),(1264,69826169856038),(1265,508966138030923824),(1266,508967238280945737),(1267,69826169856070),(1268,1053968770736341154),(1269,7248633892),(1270,8781690634857772146851),(1271,436900846270406681),(1272,9335052420825128517834),(1273,8080624266071344644251),(1274,69826572542046),(1275,131404995027042),(1276,117110606307481),(1277,8892393620597372223599),(1278,50583239802953),(1279,252230719546662932),(1280,270246767524913172),(1281,12684599388),(1282,8560311681679344820360),(1283,128658297348243),(1284,1071986469458731210),(1285,508960090515800137),(1286,495452590436704297),(1287,3136198723250170396697),(1288,15905603652),(1289,1013431426891686082),(1290,128658297208979),(1291,959370086870974611),(1292,62129588461638),(1293,69826572509278),(1294,68725651234869),(1295,65289853400927223680278664),(1296,68727060881476),(1297,68727060914268),(1298,1058450378587398298),(1299,69826169856094),(1300,2877899259225504448536),(1301,7584178212),(1302,14832083057),(1303,46734613487686),(1304,7010609521507941220505),(1305,1062978719843696751),(1306,76171182126842490121085052),(1307,68727060938832),(1308,959370087072440467),(1309,68725987065885),(1310,15905824860),(1311,62128984006692),(1312,270248416993779748),(1313,140203706269883),(1314,128656686538949),(1315,15705358435),(1316,102266796671027),(1317,50583642480713),(1318,101167351980185),(1319,524942193923181557990164701330),(1320,12685074598),(1321,131957302050973),(1322,571990141984759834),(1323,1040435979876753577),(1324,11953976594708134690852),(1325,167680758104094),(1326,7382818854),(1327,11208081511),(1328,1080980467190964308),(1329,12684599404),(1330,455613017697830243396192403493),(1331,94015828377707),(1332,123156108107928),(1333,1058450378654703779),(1334,69826371133531),(1335,1148547113099706558),(1336,71938096822548198619160739),(1337,68726725288027),(1338,855787295844130979),(1339,508967788036612144),(1340,60755311598650549368701076),(1341,12080996517),(1342,104466155388989),(1343,188183812962219461623519969308),(1344,2535568625127206018338608933912620),(1345,68726725288013),(1346,1008926177526521949),(1347,59379802611780),(1348,1144037462735388731),(1349,69825498406943),(1350,69825498374175),(1351,499930348655099951),(1352,1062978720179642575),(1353,68725651185693),(1354,68725986730013),(1355,1067481766225600674),(1356,8781713157805590569165),(1357,71032583247640519694049452),(1358,130299712094256),(1359,132507057873052),(1360,132507192090782),(1361,65289632134584929007206536),(1362,71335294313361752313847966),(1363,65289410679062857581273238),(1364,136901748498596),(1365,12282224793),(1366,76171182144862936817508547),(1367,65289853400927223680278678),(1368,15168348307),(1369,106663500767381),(1370,945859288190328995),(1371,1071984270166769859),(1372,65289853509024612403929224),(1373,1040435979809579158),(1374,15772328131),(1375,1085496718450770122),(1376,139653010940079),(1377,9372026984762097533151),(1378,69825297080375),(1379,131957099831356),(1380,7248633924),(1381,122608030015637),(1382,126452226678852),(1383,1144042956669296708),(1384,1004404981955256466),(1385,8855491099960185708638),(1386,1040455773703495846),(1387,126458804101314),(1388,1080987070838218952),(1389,122607761555607),(1390,8338932739496235008195),(1391,8892402627248079315142),(1392,64080005239605309669081234),(1393,8892402629447102578844),(1394,72846562340430663319314588),(1395,1071983718196175011),(1396,572019282264465481),(1397,4464440855001540362265),(1398,1053942376751988790),(1399,117110337872029),(1400,71032583247640519895376044),(1401,34155733437280435375947804),(1402,279803768318201326599965736985),(1403,8781713157803979694253),(1404,279255616248537126),(1405,139653010899039),(1406,819754099503210553),(1407,98967321780281),(1408,1040432681274646678),(1409,508967237542584389),(1410,918835491201450137),(1411,1884259),(1412,126458065084500),(1413,50583239802957),(1414,53332018872397),(1415,563003286044123209),(1416,2251540603391880423469506143387666),(1417,139104127639741),(1418,53881573171253),(1419,4888645093211584343159334212198555),(1420,3468397758508429402131),(1421,38386272807148185243189276),(1422,572019282264465499),(1423,102816619372694),(1424,571989592027619350),(1425,549711876443420933127109247128),(1426,8855491107651666583633),(1427,572015983460802601),(1428,2190737947072354134568794595860508),(1429,995400533492850834),(1430,436900847008981065),(1431,13624737989),(1432,58829979541554),(1433,8117540287063797620936),(1434,130306960498860),(1435,436900846606327881),(1436,213860716535842),(1437,572019281995718711),(1438,8486340043503917580344),(1439,68727060471853),(1440,1769967986112372780),(1441,8855473106448706035808),(1442,572019282264154167),(1443,1085496718383702214),(1444,50033483989069),(1445,128657827389637),(1446,59378191736873),(1447,68727060521005),(1448,8523323606392395554974),(1449,62129789739085),(1450,382838407678042141),(1451,1071986469458256035),(1452,1917027),(1453,59379332751396),(1454,131957099847791),(1455,69825498677327),(1456,8855491120847215517792),(1457,50583239565331),(1458,1967604204936899590316472741904412),(1459,240186060172929849473211006996),(1460,29017651170518961221894172),(1461,181974409265182),(1462,9372026982009962094644),(1463,8855473082259450224692),(1464,128654940856372),(1465,178675740147740),(1466,14757800599428658323474),(1467,8855473099851636269140),(1468,68725651234845),(1469,123159329726664),(1470,8389042221),(1471,8389091373),(1472,1769983378134097948),(1473,38388006895683750760767516),(1474,1765480878152605755),(1475,562984042241605677),(1476,68725986779165),(1477,68727060832333),(1478,1747465382480584763),(1479,1769969082939154453),(1480,76775645036628912779280452),(1481,9298194964216057405525),(1482,328071418704603538723588227828963224338591),(1483,29017208394613598349262876),(1484,58830784970802),(1485,91882494613610099357548552),(1486,69826572542014),(1487,128651384201310),(1488,62129588314185),(1489,69826572066863),(1490,69826572148783),(1491,1053968765165641822),(1492,62129588052009),(1493,13624737991),(1494,1974368),(1495,116556621914203),(1496,1080956277935153192),(1497,1342130966160039973),(1498,1058467972988494019),(1499,1751970081485447198),(1500,959378883098353828),(1501,423388948615307290),(1502,71939794188730202393526444),(1503,1148549312391266462),(1504,8892389116999288766630),(1505,69825901322319),(1506,9187518980837935972488),(1507,1765463286167887918),(1508,1765463285496799278),(1509,127008828309650),(1510,15504007314),(1511,56826302738952798155849876),(1512,102816485245081),(1513,1121500773102297254),(1514,28714792440736857998065692),(1515,235236717609276733838900707365),(1516,5503361059),(1517,100617059377302),(1518,1342104577746755623),(1519,112162334154921),(1520,104466155413658),(1521,126457663250629),(1522,8117553796212875288733),(1523,959370087072440473),(1524,1121513417821560985),(1525,1080956278068961333),(1526,71032583247640517277892755),(1527,3136257265096450080786),(1528,9187528014427953094850),(1529,59379332751380),(1530,26106159122),(1531,59380205002793),(1532,68726657818665),(1533,6815166954715606865514731088879641),(1534,441403896477818930),(1535,8781713157805590405295),(1536,571987942693027887),(1537,1062978718233223331),(1538,589316889317888796777419940003),(1539,8781690615065019236521),(1540,69826572460111),(1541,4464494904794943995929),(1542,104466155479210),(1543,139100973129898),(1544,15704498285),(1545,9408830389920510591135),(1546,1720419),(1547,2804179850670448672796),(1548,68727060832341),(1549,7181320242),(1550,12175351037690066329669),(1551,68726725189709),(1552,4381527892462799515929387417632904),(1553,990912328840544404),(1554,698225990808482368784529850389),(1555,68726725124165),(1556,68724644552745),(1557,990912328102043799),(1558,1080961229026295973),(1559,12756615668156774046792885740377087072569722086664401707139166),(1560,69826572541994),(1561,3136320334183736295454),(1562,28714607950778122765615122),(1563,4685905389768638054430),(1564,1121523315305283753),(1565,1148547110146531482),(1566,71939646596776409353871518),(1567,495452590437032015),(1568,1148521271623278762),(1569,68725584338964),(1570,68725584339004),(1571,1139513522209980564),(1572,3505232689414258737198),(1573,53881573122067),(1574,8855491099960051474524),(1575,1148550411768807614),(1576,9298167936026860560442),(1577,72544183090872744565268586),(1578,8892393622247847977167),(1579,860288144343490706),(1580,92370051023005),(1581,5152356036069322127097291221696672),(1582,562999986905301060),(1583,69825095778335),(1584,68725584134173),(1585,8892402627248079167657),(1586,855784546662473897),(1587,1062978720179380399),(1588,30789882634260),(1589,127006143865001),(1590,2804202359321729925138),(1591,10847144907794861588519),(1592,9187325324954648723604),(1593,2832521350502524624427455795658231583914426524),(1594,544968543952085028),(1595,1040435979809628329),(1596,102266259726501),(1597,65592084932391524614971538),(1598,130305551278274),(1599,995399983804268701),(1600,7822369847941442863256),(1601,8855491124149307170868),(1602,8855274923878597517424),(1603,584378731273516566066379456674),(1604,8781695141208057569449),(1605,981873240057274514),(1606,70125372288515545213763736),(1607,59928887050277),(1608,131407411994782),(1609,918837140670292132),(1610,62129789821002),(1611,954870333856481429),(1612,8486331036854419472534),(1613,9297996782744386895935),(1614,981901275388805217),(1615,1139515171880214698),(1616,23576045938032805247467550),(1617,70126184012814281074090120),(1618,306275564543836180),(1619,8117540287063797440665),(1620,65288783480752204265234568),(1621,572019281391706159),(1622,57430913249739798144680103),(1623,130307363242181),(1624,124808261599429),(1625,990912328102273171),(1626,124808798503109),(1627,68726725238869),(1628,74961665934850261261656211),(1629,8389361741),(1630,8389484580),(1631,986391685037899923),(1632,1135039063198056516),(1633,126459072594119),(1634,62129655504975),(1635,68727060783189),(1636,127006345191593),(1637,69826572116015),(1638,15168397507),(1639,562996688169050185),(1640,68725181480989),(1641,837759151493054619),(1642,76775644937549720843518036),(1643,8191345281055881388179),(1644,68009936495060139323367560),(1645,1747458785142210588),(1646,94569275646117),(1647,103366442524709),(1648,828761844487045181),(1649,101167217483883),(1650,90715884003401),(1651,59929893904416),(1652,878300893853974677),(1653,7248601156),(1654,11073847394),(1655,572019282331574351),(1656,8523669551),(1657,13825990839),(1658,140200014848166),(1659,7248076835),(1660,113263322398919),(1661,563012082405646409),(1662,7822248249101296885912),(1663,7859218298442515480729),(1664,855785096552456355),(1665,8781713157805590405283),(1666,56826302738908812119932965),(1667,8117526774615043678356),(1668,918838790138912924),(1669,94569476980901),(1670,140200014946470),(1671,59380540809289),(1672,103366241099940),(1673,68726724976693),(1674,815244452293714068),(1675,959366237774971033),(1676,69825901371471),(1677,4611951761595285520404),(1678,878304192523108507),(1679,572025878663094352),(1680,571989592027619366),(1681,10403119255),(1682,131405465313438),(1683,72845197051658138817970329),(1684,70125113957525223174865049),(1685,70126220951329077441519782),(1686,8855509136350269907053),(1687,70125667485961969869537416),(1688,574473699432992604957456220296),(1689,8855513644349823500479),(1690,140201558532270),(1691,70126220951325229083599014),(1692,76170591776986187913904325),(1693,131956429430987),(1694,9298167940976408666268),(1695,102265051635863),(1696,1080966173539803194),(1697,1080962875004919860),(1698,9298167940976408625325),(1699,67103463608383188885553298),(1700,837761893560393765),(1701,1053963822665654466),(1702,9408902456310104449197),(1703,67103500542408131735937186),(1704,70126220762172394527023240),(1705,104465886994601),(1706,54432000286793),(1707,7748492785908349829267),(1708,17114448063),(1709,1148549312122568862),(1710,58829375496247),(1711,6715425557287482589209),(1712,7822239212209657339963),(1713,8080592741425252483229),(1714,1148544913472209071),(1715,107212988154007),(1716,7637866384454172639403),(1717,103366643867802),(1718,1013431426891743404),(1719,71335294344902343740719266),(1720,8080633286467893411994),(1721,68010194880097506322563220),(1722,1121499673456353444),(1723,121508518387863),(1724,9335124487216131555484),(1725,75264155603631956639121576),(1726,103366241001625),(1727,563012083211132976),(1728,140202699612334),(1729,1067456477927940244),(1730,103915929772194),(1731,7859263336088862007444),(1732,121510733455532),(1733,9408884439712907468966),(1734,1085494517682479270),(1735,463901551501918253),(1736,1080992568865448030),(1737,8670956115124821655739),(1738,4021732515179359797276),(1739,8117526774615043678355),(1740,9298240000219713241181),(1741,38387527320874626991898654),(1742,127005875314838),(1743,7010591510957521100953),(1744,6789190041979778793608),(1745,8117526774614708134039),(1746,1751936542487912466),(1747,855784546259771542),(1748,70125519893996081396629640),(1749,215506963595273),(1750,6936804533563641110676),(1751,574472490285780533497394913416),(1752,14630428755),(1753,544758000333977049433251422258),(1754,8634067138824910708890),(1755,8892371076208338976904),(1756,68727060840484),(1757,12215083159),(1758,72846562340430665466871964),(1759,29017651170518961557438492),(1760,74962293209729257149620421),(1761,128658296528990),(1762,1135030265627426884),(1763,15704399940),(1764,16108044356),(1765,9371999900483042443326),(1766,1135039063197188164),(1767,7181205540),(1768,64080005230591513344573586),(1769,76776087785534671073034308),(1770,1135039063197188132),(1771,139104060407995),(1772,15503868067),(1773,8634085149369223168093),(1774,17046421566),(1775,8855491096660711178348),(1776,17047478463),(1777,103366375415972),(1778,76775054605710565320229028),(1779,1135039063196975172),(1780,70428046519326764470673556),(1781,999919527357079706),(1782,76776087713450685401202812),(1783,837756402512601234),(1784,1144051209516728478),(1785,918838790138970266),(1786,927842140230459543),(1787,126452360945775),(1788,131956831412286),(1789,128107333427397),(1790,1148531167496462510),(1791,138554573144173),(1792,140201558532283),(1793,986392784549527711),(1794,42207857228854686786719680753169031342),(1795,8264952061681531093051),(1796,1144046262451945540),(1797,990912328840503455),(1798,846777897163530409),(1799,102265185853589),(1800,1135006073419169829),(1801,6715371509697263091765),(1802,112162535547028),(1803,76776087785534669865943166),(1804,824258248886730900),(1805,986394983572717723),(1806,8117553791814291906722),(1807,138553499222109),(1808,837768498012176421),(1809,115462412763333),(1810,584364524697841972512619298978),(1811,9298212981914779746415),(1812,846776247090618516),(1813,76776087758507572798587048),(1814,38387195153366215794343964),(1815,113263121064133),(1816,128106930692293),(1817,70730278001253668527489173),(1818,14094475459),(1819,1080966177231274111),(1820,112162334081172),(1821,7822239208911122407465),(1822,631420150387336677060953809086),(1823,67405731997299143102152851),(1824,9298240005718479175748),(1825,71939277558298949392384158),(1826,8707921672961711890605),(1827,8080547705979137245346),(1828,576947161807529617883995259038),(1829,8707921675710759395486),(1830,7748506298356499398804),(1831,8191340772507579359426),(1832,65289410679062857379946644),(1833,129206710714514),(1834,123710025195694),(1835,16108044485),(1836,8080601750274177351850),(1837,103366375415956),(1838,129205368479917),(1839,1144037463138140328),(1840,38388006801088914716549146),(1841,72846377827951733141864608),(1842,8117553796212875280533),(1843,138554169589859),(1844,7859231816388424515733),(1845,15704498236),(1846,9408879933363896836265),(1847,589330793994154389098380648603),(1848,4611951759945816686618),(1849,8781713157804248031390),(1850,8486340043501166444638),(1851,1135039063197786210),(1852,977384485380456601),(1853,8855473085561541992550),(1854,9372081028507650277444),(1855,873801143658307730),(1856,1080966177230921820),(1857,819738703185780789),(1858,9372026984762097385631),(1859,8338707537522083545251),(1860,1135039059976421468),(1861,117110539198617),(1862,1135039063198056645),(1863,1062978719843958959),(1864,8707782039930974535836),(1865,1053941280126369860),(1866,8265096208206829166646),(1867,9372026984762365960366),(1869,17046552670),(1870,7527127368818780119194),(1871,1135039063196926020),(1872,77077544414130789731057833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438119,get4 s2438119 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438119 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f41f286291b85 0xe4c47b85a50e96 0x12a21c9c2a708ea 0x288c45a46d38236) (w 0x395a4ecc8bb116e 0x1d5c1c9c39311ee 0x288e5f0808891ef 0xf94747862d1ba5)) (q (w 0x284c2bd83b71caa 0x14f42d28475078a 0x284e47b8393054e 0xa9c29f80a11445) (w 0xa9c29d8d891c6a 0x81c63f8c2e8a77 0x18b40148ac31c0a 0xf942d1800b0c6e))) (q (q (w 0x2b0429d83e3196a 0x169423a80a11426 0x1d3c47b8393054e 0x1d1c1c9453b8726) (w 0x18b41f243938a76 0xc7e13a831e8a77 0x39fa47bc54517c1 0x14b4192832301c2)) (q (w 0x362423a80a10112 0x30443934a13854e 0x2afc561c8bb1447 0x155c50983b3076e) (w 0x390a509c2a70b0a 0x23dc7224c2f83e6 0x17e470d8be098ff 0x3a1a63fcd8918fe)))) (q (q (q (w 0x31fc7204dd38342 0x284c31c83d90112 0x16142ab80a1078a 0x38163ab8a13854e) (w 0x362463f81fb1221 0x161405083c51cfa 0x330263fc2a71c0a 0x1554071803907be)) (q (w 0x22400483b3076e 0x161c26d83c518fe 0xe4c1538e050b0a 0x38160c082ae98ff) (w 0x284e509874718fd 0x13841c9875b1a71 0xa9c23a8a1307c6 0x32d41e28e451982))) (q (q (w 0x34e42c0802f1382 0x284c1f184e10726 0x379a63fc2a708ea 0xf7a71aca470eb6) (w 0x38c01c8e35157e 0x2465a83c518fe 0x34e42c089c10aaa 0x284c1f184e10726)) (q (w 0x34e43a682a708ea 0x11d41f184e10726 0xc8a63fca13054e 0x71405086ff185e) (w 0x37c48d834f1bf6 0x13841c98c7f0aaa 0x2704153847507c6 0x9a41a24c2f9426))))) (q (q (q (q (w 0x18ec2cf84a5007a 0xd3c72280df185e 0x37ec65a81c50142 0xe4c63f85551236) (w 0xa9c23a83e309c2 0x1c2a2cfca131382 0x291c1058e5f06ba 0x18d41f1800b078a)) (q (w 0x246c65a8abf07ca 0x167c07180370afe 0x31fc2aa80090b16 0x11d41f184e10726) (w 0x1c2e50989c1054e 0xe438583df1b91 0x32d41e2859f01c6 0x31fc2aa858b0012))) (q (q (w 0x11d41f184e10726 0x1d1450989c1054e 0x167e63f874f18fe 0x1c2e43d89ab10c9) (w 0x3914509cdff0e4d 0x34e445d8581005e 0xf941f1862909c2 0xe4c2ab89c1196a)) (q (w 0xf8e15384750b3e 0xf436787090949 0x2c0c2852d04d6 0x1c7c314862b1c9e) (w 0x7140508d890a02 0x37c2cf82a708ea 0xf8c26d83930aaa 0x9ae7228e9e830b)))) (q (q (q (w 0x61413583b71795 0x155c1e2855501c2 0x167c1c982a71b12 0x362447b83e309b6) (w 0x61615380a107c6 0xf94135c6291b91 0x32ec45d43e3878a 0x252c62d82e311c2)) (q (w 0x18ac00f8e2b017e 0x14042bd83d91d3e 0x155c1e283e309f6 0x2407181290192) (w 0xecc2aa81071a7e 0x22da05fc47509c2 0x370445d83e39332 0x2840c28089017e))) (q (q (w 0x167c1c982a70aae 0xf94722826a817f 0x11d41e289c1196a 0x2fc2c2891b0b3e) (w 0x1c2c45e4185854e 0x88c6f283a5059e 0x397c488835d0442 0x246c05083c51b92)) (q (w 0x240718129076e 0x13841c983b30aaa 0x61404483b10b16 0xf9431886290afe) (w 0xa9c05f858508ea 0x37c2aa40898b3e 0xf205fc4e1007a 0x252c119418581be)))))) (q (q (q (q (q (w 0xece2ab89d884d7 0x2245378c4f1b91 0x167c1c980a1078a 0x136c3168e228113) (w 0x22415384750a76 0x94c10340898b3e 0x3512050c3250652 0x111c01e42a7805a)) (q (w 0x142c04085288727 0x15ec281453b8a06 0x174410686d28e17 0x1b4e2ab8d890e56) (w 0x2ffa38fc57d1ad9 0x1a8c39c48e18d96 0xbdc58248f786c2 0x23f647e800c93b3))) (q (q (w 0x36242858c7b0a05 0x11ac2d14b0589b6 0x15546c4871f0226 0x3844928be1064a) (w 0x30be219854c97ff 0x28664718a1911d1 0x153406c8441005d 0x142a627c4e10a9e)) (q (w 0x38fc4924c7f9b12 0x222c2b68890996b 0x26fa6b6c8991a8b 0x89c1914dc19b12) (w 0xe0c39c4de58686 0x154432d83289bf7 0x138449a83289c47 0xca432d8cb30aa6)))) (q (q (q (w 0x38ae2968d6a926b 0x38d616d82df1021 0x38fe199827d0621 0xc4439c81eb1465) (w 0x390606b854e9467 0x31fe26d808318fd 0x395642682d310c5 0xccc689866f1465)) (q (w 0x23ce26d88f29467 0x3273ec07d0565 0x145c4794e7f812e 0x3a66480886491e7) (w 0x237c4658b250de5 0x3a8e03d8c229d3f 0xb1a752c2df1041 0x344c4274ea799e6))) (q (q (w 0x155c49c854c9d53 0x1f4c1ea4939938e 0x26c413d87149d57 0x1b43e68c6906da) (w 0x2f5401a88f916aa 0x19dc4d481270486 0x279c24589e10dce 0x23ec1d689329d5b)) (q (w 0xb12187c28b061e 0xebc1f643ad85c6 0xc3c38a43af8916 0x1f343ee836d075e) (w 0x64c0c880350f0a 0x26a435a81270916 0x291c1ff89e113ce 0x2f5c4d4430f944e))))) (q (q (q (q (w 0x271c4ea89e719e2 0x210c47dccbd159a 0x1ad418787370ea6 0x121c21b430f8c7a) (w 0xc3e18788b29267 0x2f5e1e986890c09 0xc0c783ed0c29 0x18e2d58062831f)) (q (w 0x1caa187c30f1169 0x15b451d8b831b2a 0x88c6854eaf93b6 0xf14508859e9a17) (w 0x136c287870a9d63 0x12d408e85d48e17 0x9c48a87ef11f2 0x32ee2b88cba9d67))) (q (q (w 0x334275ac7dd031d 0x111423d4cd18676 0x184424580ec9d6f 0x178c6788735024e) (w 0x2ce462587669d73 0x1de41e587db031e 0x334430489151392 0x178c5eb87e702ea)) (q (w 0x1a246138cea831f 0x11142be847a984f 0x24440064c4b8d22 0x3af60fd8b571d77) (w 0x297275fc4650c09 0x1e120c8c1910d7e 0x16a42d580631d6a 0x1fda031c1910bc6)))) (q (q (q (w 0x18c45847f78bee 0x175a031c7e707fe 0x15cc25a872b01ee 0x23e43c089150fd6) (w 0x18c45085a90b56 0x1f9c613819107fe 0x175a031c6ef1176 0x3ad63f580f7096a)) (q (w 0x15b43c086450e56 0x18f2760c5a90b56 0x2fea031c75b00c6 0x1e0476089150fd6) (w 0x276c678868b11f2 0x16a42d5856d184e 0x20cc421875b1072 0x18f41ff86ef00c6))) (q (q (w 0x1a440448c4a80c7 0x8e412181c697f7 0x22ca11cc23b0e72 0x834346406380c6) (w 0x18e3a980628477 0x2de2760c34b1b25 0x21f458d8b798aee 0x3abc4288ec11d87)) (q (w 0xd8461387e7031e 0xc3c762c8bb0e76 0x18c3ad87370d7a 0xac2763c63d07fe) (w 0xcb4428800d009e 0x1af40c7872b1d5e 0x386464d4ec98e6e 0x345ff804f1bda))))))) (q (q (q (q (q (q (w 0x155c2aa81831d92 0x11ec38b85f90bee 0x1a4422284c31b7a 0x3b1c015802d08a6) (w 0x3ac439b86a3061e 0x1d6c39d83610bc6 0x36f631e83ff00c6 0x2c6a762c3ff1d89)) (q (w 0x3b2643e8ec7866e 0x1cac757832d064a 0x1cec1b087e7031e 0x173c08e8908831f) (w 0x14fc0c788d10ba2 0x1114261847b0aae 0x36f476284530d22 0x1cdc35e86bf1d62))) (q (q (w 0xc3c31e83ff0dde 0x63e3ad85e300c6 0x2426006809712c5 0x3aca6decb891635) (w 0x28ec3f381911322 0x22ac4508ec5984e 0x18f41ff86ef031e 0x63e41a875b00c6)) (q (w 0x1812765c35d0e61 0x1fac25a83d308be 0x17442e7811d0f02 0x3b362a283288fd7) (w 0x3aca0c7c753031d 0x2d7c344868b048e 0x28ec4ed87370e76 0x1bbc3ad88c91726)))) (q (q (q (w 0x1d4c46d88a307fe 0x18e31e8063031e 0x36240fd8ecd0cd1 0x335c75e8af0831f) (w 0x335e2d2834b031e 0x3a8c6118e6f1bdd 0x63a6f7c9bf176a 0x2d5c712418f8a5a)) (q (w 0x63c578827503f6 0x63e29685a519ae 0x1a8c39c83611b25 0x24520c7c52d031e) (w 0x16ac47c87811d6a 0xffc613872b1162 0x362410688bb12ee 0x6442d28def0aae))) (q (q (w 0x5aa13ac7390d46 0x212443e87e7152a 0x1ce413a8a891bda 0xdb46de80ec82d7) (w 0x122c09380350f9a 0x283445d87e7184e 0x63c0b587350c22 0x1d6c377852b0322)) (q (w 0x178c31e830f00c6 0x308a0b5c8350112 0x370437285e31d62 0x16940b586931b12) (w 0x11ea0b5c30f00c6 0x111426183dd0b06 0x5ac459418f8d22 0x18f41878063031e))))) (q (q (q (q (w 0x224385863c82d7 0x1cac0fd8a7c84eb 0x3aea1b6c5571b12 0xbc405822302fe) (w 0x21a407582e31772 0x3b0443e8ac51636 0x28ec759470b86c2 0x1c2c3f38c271322)) (q (w 0x1cec4c88c270fce 0x25343cd823a8e17 0x2bbc0b4813d005e 0xb8c5dc87b318b6) (w 0x23444438c9b170a 0x1cec1b08ec10e16 0x252c32081911322 0x14b46c9419187fe))) (q (q (w 0x8ea385c87d0477 0x3b146f647cd831e 0x1cec1b0870b0f9a 0x2a24377818f07fe) (w 0x63c0b582750322 0x1bbc31e830f00c6 0x83463f802e8323 0x309c67889911d66)) (q (w 0x1f32385c3ff1476 0x20bc3e6c73b06c2 0x210c41c870b1512 0x5ac04482750322) (w 0x18f41878063031e 0x4b46f741918dde 0x252c2ab8c5b15de 0x21fc73a8b8305c6)))) (q (q (q (w 0x28ec39d83611d82 0x22447987370d46 0x21fa385c8db1192 0x6443858a890f9a) (w 0xc3c031818f04ea 0x37a2031c16b0c7a 0x362426d8c7f0106 0x1d4c381806282d7)) (q (w 0x63e6c48af080c7 0x6461b883730079 0x27ba13ac18b0759 0x24543f788f9096a) (w 0x17e434d430f804e 0x18f61a58934896b 0x7ec34dc1810465 0x312a385c34904e6))) (q (q (w 0x5ec00647cd898a 0x102a3f3c233197e 0x391249ac01308be 0x1f9a2a0c7170a82) (w 0x9cc48887e78a5a 0x199a4f7c7cd03f6 0x341018a2511ee 0x249454d80d90e2e)) (q (w 0x27bc38f802f176a 0x2243e685a500c6 0xc7e0bd831e91ef 0x2ed40fd802d0fcd) (w 0xba3f3c2a704e6 0x238405f49ef9ac6 0x23862fb844d18aa 0x283606c81130651)))))) (q (q (q (q (q (w 0x300c33587171339 0x238450685a3088a 0x355c01e4a0d8b4a 0x112c0068a7d97fe) (w 0x2bc608880d90aaa 0x2bc42d184451339 0x28341018201121a 0xcaa506c5a511c2)) (q (w 0x1a8c2a5873906c2 0x2bc638b86670cd6 0x2a6c57882031219 0x23dc3f388e1141a) (w 0x38b23f3c0630b4a 0xd0c65f48f7952a 0x63c0fd88e1001a 0x7ec016831f0b4a))) (q (q (w 0x18c3f385a5031e 0x226468788aa863f 0xcb471147e791b6 0x19bc39387290aae) (w 0x2a7c0c780d90fce 0x18d418f866f0d26 0x3b218fc5a500c6 0x123c35f83190246)) (q (w 0x5440a98a5d0e6a 0x253c27687130f46 0x22ac44385e307a2 0x1fc2470c8db1132) (w 0x24d2486c5f7089a 0x1db427a868d00d6 0x1d9c59c8a870ffa 0x13b40b784d509a6)))) (q (q (q (w 0x216c2f183d1129e 0x1ff646d88991156 0x24d60bd81f90465 0x2a6e5018a0d801a) (w 0x2bc600683531269 0x3745f681f504d5 0x60457884e30a9e 0x2ed40318273005a)) (q (w 0x68c743426b854e 0x1cac62889011d2a 0x2d5c49a86a3065a 0x2bc613985f903f2) (w 0x39544318c271cc1 0x2f6c43d879f1166 0x32469f80dd17da 0x2bc400684e30a9e))) (q (q (w 0xa9c5da802904d6 0x16943ad88bb00c6 0x383c6b9426b863e 0x15ec4b08bb5172a) (w 0x2afa3cfc4db005a 0x9cc54d85f7089a 0x6045018a170aae 0x23dc43f4a038aae)) (q (w 0x287442848f79092 0x38b44294a9b90fa 0x16ac47b8a1d066e 0x1c9c3448a9b0b52) (w 0x155c50188f78e56 0x9ac3cf820d00c6 0x38a3cfc5a5063e 0x2ed4014802d162e))))) (q (q (q (q (w 0x13c6114a03937e 0x2243cf89bf1406 0x9ae2d2831f04d6 0x11341e189f715c5) (w 0x9ac45d479f8bee 0x1b2e3658e7284d7 0x398c293807d1a29 0x5f431a8e73028a)) (q (w 0x3437f85f918aa 0x2ed404487cd005e 0x390237fc5a50e3e 0xbc37f89f789c6) (w 0x2242d287cd0e3e 0x13d407d8d948dff 0x1a2443b887907a2 0x2c2fb8c869407))) (q (q (w 0xbd4682894e9537 0x224445085e307a2 0x38b44594abf9192 0xcdc55f85a90b56) (w 0xcb410f86891406 0xa342ab872b0e4e 0x18d418f826b0dfe 0x163c3be4a0380c6)) (q (w 0x5e43d187a9157f 0x53c4e2894f0d16 0x342f18c2707a2 0x1ea646488911142) (w 0x17e462a86cb0079 0x340be8d108d97 0x387c54d872b065a 0x153406b89b895e3)))) (q (q (q (w 0x2bc44dcc4e30a9e 0x169403186ff1406 0x1e0237fc26b063e 0x272475c811712ee) (w 0x2df46138cf10d96 0x14ac424887f001a 0xd8c555886a9407 0x9f438a8a330bc6)) (q (w 0x153c2678527109e 0x1b2c0a280d31cc6 0x1694501800d0bf2 0xbc4fb80eb0b92) (w 0x2242d287cd0e3e 0x87c47b41459536 0x28ca293c72b0e4e 0x23243d4827d1d72))) (q (q (w 0x2df44e447a98a56 0x2134678878111ef 0x2e242b685711146 0x1b2c08b87a90b52) (w 0x31444dc800d0bf2 0x1bfc0a285270aae 0x16940318635037a 0x51618f826b1536)) (q (w 0x34c06b86cb0019 0x37042a68445005e 0x149e54d84db1b12 0xbc23280eb1001) (w 0x14ac2e487cd11c2 0x253c10e86410dde 0x22ac44c88db0bc6 0x1dec0788b748d97)))))))) (q (q (q (q (q (q (q (w 0x1cd435f83190622 0x1e8c0a8815314ba 0x200237fc71309aa 0x16ac37f8b0d0b1e) (w 0x14ac36588d10b52 0xf4444386410dde 0x178c4a787e7043a 0x1b2e455889911b6)) (q (w 0x2ce423287f90d19 0x9f40b787fd0e2a 0x1f9c10e86cb051a 0x22ac44385e3129e) (w 0x149c0a288db1132 0x18c31a81bd0dde 0x22418f86410b4a 0x101a0a2c70304d6))) (q (q (w 0x24543b787ed0026 0x2f244d8858e84d7 0x546121815117aa 0xc7e45188fb1149) (w 0x19d44e288fb1125 0x54218fc31f116a 0x253c1e886770cf2 0x1f9c4f089e71352)) (q (w 0x236c47188991156 0x291c0318635063e 0xb45ef4151828a 0x1ae43f98892863f) (w 0x13942d289390d6a 0x18c31a88b509b6 0x181a0a8c151028a 0xd8c5ee8679041e)))) (q (q (q (w 0x1eb432881550336 0x49c3c2878d0f4a 0x90c2458bc907d2 0x389c4f089e71352) (w 0x54446d88e31132 0x18c31a81bd0a56 0x28320a2c145148e 0x1c2a0a8c1fb197e)) (q (w 0x51445c420f8d26 0x13b403689d6828b 0x1fac448440789ea 0x3b043e685279ada) (w 0x33c44c8873b06c2 0x222c2f186ef1d62 0x1ad603181450c6a 0x5a4365c3411a21))) (q (q (w 0x1ad444e85e3129e 0x3aba35ac8b300c6 0x1bfe445889117ae 0x1bfa262c4c517f5) (w 0x51403186350eb6 0x3b0a37fc5e3051a 0x178c4e2868b1d5e 0x36f2381c73b184e)) (q (w 0x228443c870b96fe 0x1d6c613873b0e06 0xa340a286ff1322 0x12a439546ff8d6a) (w 0xd9c3ad8b931192 0x2dfc39b873b048e 0x1bfc44988a310fe 0x1ad40a280630c6a))))) (q (q (q (q (w 0x234459b868c8953 0x1cec5c2875b0f66 0x178c4c8894f043a 0x226445587e7110e) (w 0x1bbc35a84a911b6 0x19040a280630c6a 0x1ad614a84f08953 0x5bc4e48b390e2a)) (q (w 0x149c44546ff99a2 0x1bfc75788508a4f 0xf444a789c5043a 0x149c44e8c270bc6) (w 0x1bbc3ad8cf11322 0x2afa293c5e30c6a 0x1a343fc87ff1672 0x5dc0b787fd08ca))) (q (q (w 0x1f9c42d83d1129e 0x178c29388991156 0x190431a81bd0dde 0x277c3878cce8a4f) (w 0x12342428a2e8d1b 0x1a344e488030d82 0x334439b873b048e 0x228c46d885316fa)) (q (w 0x5bc20d44859126 0x1e3407e80f30542 0x2dfc39d8b851636 0x9f41998c27143a) (w 0x12a4293848481e7 0x51403186350dde 0x18f42cf44858c82 0x27bc017832118fe)))) (q (q (q (w 0x14ea254cd891d82 0x12a434884c50112 0x136c31a820f1b12 0x131626d85028953) (w 0x264439b86bf1d65 0x309c5be8a951122 0x12a4425875b1122 0x224c24281450dde)) (q (w 0x12a603186351132 0x2e246de85711705 0x264439d875b1122 0x18d443b889316fe) (w 0x18c31a88990952 0x2f9454f44a9828a 0x11ea293c59f165e 0x167e34884450e12))) (q (q (w 0x14b41d280b91845 0x167c26285290602 0x149c262c63504ee 0x18d439d836106da) (w 0x121426d814500c6 0x161c2a9436d8eb6 0x136c226879f01b2 0x2f846c484c48a4f)) (q (w 0xd8425a800d01c2 0x149c39b873b0d46 0xdb446d85e31d62 0x1d6c242814500c6) (w 0x1b4c764872a86db 0x36241068557184e 0x236c36988c8898b 0x21f407988508a4f)))))) (q (q (q (q (q (w 0x264426288ba81e7 0x149c39b873b048e 0x131639b873b048e 0x309c079870b10f5) (w 0x14ec45d89910e76 0x22cc26d85e31d62 0x18c31a875b098a 0x12a42428641028a)) (q (w 0x18e0a28dc306da 0x3ce3b587df075d 0x51643d827d109d 0x77a031c75300c5) (w 0x1c521b6c2f50302 0x7cc191448589d6 0x15344f985508953 0x13ae1298324898b))) (q (q (w 0x1d7a293c1910649 0x139c38a828b0512 0x18c45e42898796 0x139e28b8ca680c7) (w 0x167e45b84011175 0x18f645384011155 0x1b4e084810b0559 0x1bfe4518b931331)) (q (w 0x167a381c20302cd 0x55c650470980c6 0x1c2e39c87150486 0x22ca0d0c1a11b41) (w 0x100446647098e12 0x1e7e2e586f28ebf 0x15dc60b82891391 0xa2639487270436)))) (q (q (q (w 0xa442308bfd16d1 0x5dc39487270676 0xa245b447a390ba 0x1c9c10d80ff08c2) (w 0x14ac14682898e52 0x5642e4867f0bc6 0x237403188eb12e6 0x25cc3d1870911e2)) (q (w 0x23742f1852b02b2 0x1c2447588f10cfe 0x1ca23d1c5c900c6 0xbd46dc816913a6) (w 0x23c433f88dd0bc6 0xa4454047a991d6 0x1fc40c747b38e52 0x25cc0bb87b28f9b))) (q (q (w 0x217433f83ff02b2 0x234c31d86390f52 0x23c446e85e30f46 0x566384806311d6) (w 0x241a384c361193d 0x1e8e3988e2900fa 0x32523d4c4c11d6d 0x383448d47b3985e)) (q (w 0x22ca3f3c2f506ae 0x1cc43378cdf129a 0x18c31d82f50fce 0x25f23f3c15906ae) (w 0x1fae2f186ab1d62 0x1fce35586f3094e 0x8ae116822b03bd 0x13ba3fcc4db1a0d))))) (q (q (q (q (w 0x145c28147fd8e26 0x200603188b68fff 0x77c24b8a7b0cd1 0x1fac0c58d3b0992) (w 0x246c34b8271130e 0xc0400c87e70b12 0x18ec31c81590eaa 0x5623f5c80100c6)) (q (w 0x1fca3f5c7eb0e62 0x18e400c87eb0cde 0x1fae40080630c76 0x12e41ef871718e5) (w 0x1624222808908f6 0x257c1ac835b1626 0x5643aa87eb068e 0xb2a1acc0630c72))) (q (q (w 0x37e44328361012e 0x3465f887b1202 0x24d40ef8a7b1222 0xc0448d869704e2) (w 0x1aac532894c8fd7 0x62c3f587308fe7 0x3ada3f5c6ab130e 0x19bc3f5895f0b12)) (q (w 0x10744c3818b0fe6 0x643f383590846 0x18ec31c81590602 0x1fca1acc80100c6) (w 0x644c3818b09f2 0x18c31d86390602 0x8ca1acc3591002 0x9c4515816914ce)))) (q (q (q (w 0x27d421989dc8847 0xd6445947eb992a 0x27340fd888286b3 0x13d40b4890b0466) (w 0x1ac3b08713090a 0x215c41188a705ba 0x1fce42b88a716c6 0x1c2a0a8c27102a1)) (q (w 0x16ac5d2890101e6 0x3ce24588511092 0x5460fd891102a1 0xb745d28b5516cd) (w 0x206c43d85ab00d6 0x1cdc24580f31162 0x261c4c6889d02a2 0x257c13887f30d56))) (q (q (w 0x162448d857f041a 0x18ec0de85570b0a 0x564031863907fe 0x5462f183590fce) (w 0x242c3bc856b09e9 0x5bc0bb83310ece 0x121414e84d309aa 0xb74035827d0e2a)) (q (w 0x208c46688a71106 0x3cc39b470b90ae 0x5640a8824081e7 0x1c5c6eb8c728ecf) (w 0x1ea475b84b907be 0x1d9c015802d088a 0x564031863902a2 0x50405641518112))))))) (q (q (q (q (q (q (w 0xf4c3b789c9002e 0x31a427a89b11672 0x834464806b0ec2 0x161448d857f1146) (w 0xf4e40f82dd0aae 0x21520a8c1511165 0xeba1efc8570846 0x31a44d88ba70fb6)) (q (w 0x108e16e806b0ec2 0x237c16e8ead0e6d 0x8f461a47679046 0x26a45b18cf70796) (w 0x19c44e88941144e 0x26344c384231042 0x108e44e8767047b 0xf7e1c184f707be))) (q (q (w 0x3ce4c680f3130d 0xeac5c2845b1d55 0x2e644ac86f319de 0x21e4338827d13a2) (w 0x3cc11e88a1114a 0xe0c0de83df0e16 0x162448d857f1166 0xffc31d85570b0a)) (q (w 0xd643f381590c72 0x3ce0318151148e 0x261c00681eb125d 0x1c5c27084e31282) (w 0x19c430381690fd6 0x17a1efc85710aa 0x172c2d582430432 0xe0c5d38dfb1812)))) (q (q (q (w 0xb7411e806b18d2 0xe0c41088cb114a 0x11ec120405f930e 0x32543798433094e) (w 0x17e1c1805f0ce2 0x156c4df85a5174d 0xf7c45b805f1846 0x17e1c183ff0eaa)) (q (w 0x10dc1d482810fc9 0x5bc2678c950e2a 0x1cdc3f5845b0906 0x19c44e886f30c0e) (w 0x17c46b885311aa 0x544523838301e6 0x18c31c852b0112 0x17e1ac87e702b2))) (q (q (w 0x10dc5d187a51791 0x26346c889a91812 0x2a1c33b8c950dea 0x215c4288855109a) (w 0x3ce1c184230706 0x291c07983d310a5 0x161448d857f0d2e 0x19bc0de852b0aae)) (q (w 0x8f62408b9682a3 0x261c10a8cf70cc5 0x214430386f516a6 0x178c42b8b6f0eaa) (w 0x5dc22d823c842b 0x253467586f3131a 0x1f7c1f6423d8d56 0x5dc2558027074e))))) (q (q (q (q (w 0x33ac3798b03131a 0xf4e355823d129a 0x241c07582151002 0x1f9c02f866f037a) (w 0x18ec31c83ff02b2 0x178c1ef421580c6 0x12cc3de87ee87bf 0x26344c382370902)) (q (w 0x8401186f50de6 0x1d540ac4021847a 0x172c51388a4847b 0x8437980f30ade) (w 0xe0c2f181bd07a6 0x5c3b987d681e7 0x19c1d380ad07aa 0x33ac4c682dd0282))) (q (q (w 0x843f580231042 0x3cc27284db07a6 0xe0c1ef823d116e 0x19bc0de852b042a) (w 0x1f9c1ac805f02a2 0x18ec31c83ff02b2 0x5e45c88b300c6 0x178c4a6890b0c09)) (q (w 0x17e3f187ba8043 0x101a00bc0171179 0x180c27840638d02 0x2724634829f1672) (w 0x8dc37a40678d02 0x1fe2056c6af14ba 0x1d400640f380fe 0x56627087f682a3)))) (q (q (q (w 0x31fa0b5c16b005d 0x113404942158052 0x12d400640938bee 0x238a11ec385046f) (w 0x307432743599bb6 0x27240f587e10c96 0xcb407f821b0646 0x275433a8cbd08c2)) (q (w 0x11ea1e9c9c7159a 0x1d2c00b43df8a92 0x108e22587cc880f 0x12064df8e0f1845) (w 0x26fc61181311c1d 0x15fe16a88648907 0x1c2e59e864f906a 0x343b3c4e317fd))) (q (q (w 0x10940ef4773870e 0x224334850914f6 0x108428447a989b6 0x1ea411781df084a) (w 0xe541c881bb055a 0x1c138874306f6 0x161c6c48e0f01c6 0x18ec26d89050aaa)) (q (w 0x1b7401d80390c72 0xa9a210c44b002e 0x8143d4c9050e9a 0x199433487170bf2) (w 0x112c00b86dd0076 0x13123dec4070842 0x1ea2262c02b08f2 0x13144b886a10e2e)))))) (q (q (q (q (q (w 0x1b7422584210f7a 0x108601c8407002e 0x25842878e0f0a09 0x8ca262c4db0af6) (w 0xe4c2fd816502be 0x120c5958d890aaa 0x281c26d83990722 0x15542c380e282bf)) (q (w 0x57c3a1849d0a9a 0x136c01d8039140e 0x22400b84db0e32 0x57e20384210d32) (w 0x37fc45d8e1f0e4d 0x1d340af84070842 0x3924240415f802e 0x10866a0872682cb))) (q (q (w 0x4a41d282f51d01 0x1ea6395832d0aaa 0x113432e8ab10019 0x9c426d89350f52) (w 0x155c395832d1b12 0x1b7c01e8557147a 0x1094281465d8e86 0x8cc1ce8a5f0456)) (q (w 0xbc044817b04e2 0x11143298661001a 0x26fc60980dd01a6 0x1b7c01e865d176a) (w 0x5ee26d87430d46 0x29a4115c2710749 0x111417a84e702d6 0x26fc2a6832d10a6)))) (q (q (q (w 0x26642ab87291a26 0x5ec46b887f0cfe 0x18e40af84db1ab2 0x5ae00b84070c76) (w 0x22ea0bdcd590e85 0x4c43a1416b82d6 0x5c3a6816a884b 0x19762ab872682d7)) (q (w 0x57c0bdc17b002d 0x1ea61bf87428cc3 0xdc0b28dff0cb9 0x5ac0af86610dd2) (w 0x252421b4165880e 0x1bcc5a9847f0426 0x14ac2ab89cf0c92 0x23a46ff84e507fe))) (q (q (w 0x1a943d988d111c6 0x59447488db11c6 0x5ac52384db0c72 0x1ba43a14165880e) (w 0x258426280370262 0x5ac34c808902ca 0x57c2038639002e 0x5ae37f88d682cb)) (q (w 0x1082262c2f51c29 0x3fc579442198a2 0x33ac05686f30512 0x19fc4b987291a26) (w 0xf8c6cc8b4f0bc6 0x5ac01e81170842 0x198436f86a30a56 0x101c0af8165002e))))) (q (q (q (q (w 0x1ecc1ac42899176 0x37fc39385571b32 0x5f45248b988843 0x6b448f840f116a) (w 0x1c5c26784e109c6 0x5ac01b86a30842 0x18ec0bd8d330dd2 0x101c144816502be)) (q (w 0x7b402f826282bf 0x1bcc37a847f086e 0x373433b86490c96 0x238c45586a5015a) (w 0x57c47488db110e 0x14ac1448a471bfe 0x594203863b037a 0x1d0a02fc0170e9a))) (q (q (w 0x112c3f8415f86f6 0xe401b86e882cb 0x5ee0c087a682d7 0x3afa0d6c5e310a5) (w 0x1d1400b41ed88c2 0x38c2aa405f80be 0xa2601c8009088e 0x220a1bdca530e61)) (q (w 0x28ac45b44079456 0x11fe01584508843 0x155231cc49d08a1 0x21e232ec54d1aee) (w 0x56c00646619ac2 0x1bfe3ab805e8dd3 0x20417f85191841 0x1bfe37f859e8f67)))) (q (q (q (w 0x1bfc3dec7471179 0xf4444d46ff80be 0x1ec00647cd915a 0x1f9e53483a48fcb) (w 0x3a8c03d8e051b11 0x1fbe2cf88bc8fd7 0x3a123f9c4790d41 0x95c0dd47f78072)) (q (w 0x200664288ea8ff3 0x17c3a786ff1165 0x138c31c855480bf 0x215237fc0570012) (w 0x24a4156485d8ce2 0xc1c39048e18e26 0x13c081808691f7 0x8b6116802e9217))) (q (q (w 0x33ea494c7570fdd 0x24a4459492f9aaa 0x23243af88d29253 0x1d1c494475f91a2) (w 0x18f631e88ac9273 0x25867478c790cd5 0x1a724bec3d110ed 0x1d3c49c49b988da)) (q (w 0x273e020841a937f 0x65635781950c25 0x2cd2357c3011a51 0x4a464549d38462) (w 0x10de22a84368253 0xfe24ebc03b1ad1 0xb8c4da49dd893e 0x103e38b840e93c3))))))))) (q (q (q (q (q (q (q (q (w 0x2b9222ac4551265 0x136c6b849338bf2 0x27b62fa89ec93cf 0x239a4f7c4df1b2d) (w 0x9f473848e78272 0xdb6138836c93e7 0x3ca11ec6df0479 0x9f468d40f38b0e)) (q (w 0x1ade2f586b693ef 0x23f2501c5011c65 0x17b40ca48fd923e 0x17b653d8c04832b) (w 0x140a503c0e114f9 0x1a0c0334397872e 0x28361aa8d7c80cf 0x61a030c5c900c1))) (q (q (w 0x136c1cb45ed8bda 0x19ee35d867a872f 0x1aee34181771299 0x13ba519c06d09dd) (w 0x1322036c06d0ade 0x2d8c0104a3d88e6 0x1fbe3a787ee8043 0x7a40f2824b0375)) (q (w 0x1fbe3f788b28497 0x12d252fc5f71999 0x1cec39b83610d46 0x299e15387f294cb) (w 0x8f42fb844d0cd9 0x2fa11ec6df0402 0x18dc47d4a7b889a 0x29ec3b948fb8a3e)))) (q (q (q (w 0x289453ec0370b7a 0x38461d4a8181be 0xe1c540423d847a 0x5042e84a81807a) (w 0x72a54dc56f0283 0x1db44e4801502e2 0x5c65f08206802b 0x28255fc545064d)) (q (w 0x2b361a5802f01b2 0x24b23b9c5bd0ee5 0x228a496c6a10fe6 0x25402c463d8c7a) (w 0x313c0064ae580ea 0x26c2581c92515e3 0x3912589c8f918d2 0x11dc1f24abf957e))) (q (q (w 0x2cae42e8856962f 0xede21683b71a5d 0x2cd62aa8d4b0a9d 0x10bc216846f0991) (w 0x1ca433a8358966f 0x13ac1944b3d8e56 0x1a603488da89d7 0x9bc5a9c1a703cd)) (q (w 0x2e4e1688a0e96eb 0x2e5601580290d41 0x29ee01b803914f5 0x37c3b38a250019) (w 0x10044114a7b94f6 0x16e445e4b97903e 0x7f40f98af08b73 0x2e661958af1924a))))) (q (q (q (q (w 0x11ea5d3c22f030d 0x9241914bb98882 0x2a8454f86689793 0x1884250862297ab) (w 0x127424c861e8943 0x188c692861e97bb 0x241c0fd8abe97cb 0x162427b891b0b16)) (q (w 0x1d440b08e02957f 0x58472c47518c4e 0x234a5fdc621035e 0x1a9c4524b6196c2) (w 0x26fc4928bcc97fb 0x12d436d803c97ff 0xc8c23d822c9807 0x2bc420780d90a96))) (q (q (w 0x1c643a886eb1732 0x8b64df800d07c2 0x188c30f82590dd5 0x304e53d8e4a980b) (w 0x249436c8bb5046d 0x13841c9854c846f 0x225260ec03b0072 0x2afc5334c2196b6)) (q (w 0x300c48e4a919522 0x1d3c49289bf14f6 0xfe4116491d8e32 0x1c6427089250996) (w 0x8b63a7891d0d32 0x10440c4830303cd 0x152c1a0852d0686 0x103c12a8b990646)))) (q (q (q (w 0x2fec30e86eb049e 0x1a64116862d180a 0x1c64270891d001a 0x6263a78925137e) (w 0x18bc2968cad0c4d 0x2f7421e849913da 0x2cf2116c03b093a 0x189a127ca35065a)) (q (w 0xbc23d84970926 0x93c53a832303ee 0x1d3c34c8e1707c2 0x210c5d4885a87c3) (w 0x22d459e88e9081f 0x1ba453a8aa9065a 0x18b41fa84a1127e 0x8b42a880d907c2))) (q (q (w 0x62411b8c1d001a 0x26fc492874f17fe 0x1d3c5338c128313 0x28d2116c189137e) (w 0x3211bce170e4e 0xf863a78767199a 0x95419585431bb1 0x10464df8bfb0dd6)) (q (w 0x1d4419182550dd5 0x18b470b83f9049e 0x8b41f0800b0822 0x6244df874f0ece) (w 0x9565e689be845b 0x34e40ccc3f70331 0x9544df891f001a 0x10461278e1687c3)))))) (q (q (q (q (q (w 0x11c420883f51af5 0x1d3c53a81a50a5a 0x1c62249c00b136e 0x18b420883250a86) (w 0x2a441f084930942 0x1d9c12a8189045a 0x6263ab89bf0e9e 0x3252116c5e50c91)) (q (w 0x251c31042558d4e 0x6221f0cbe512fe 0x247c38c44938322 0x127424c89ec8a87) (w 0x1d9e36c89428c3b 0x1d9a11bcdff046d 0x2e741ac47678896 0x8de70b82371b32))) (q (q (w 0x3712182c3050ff5 0x26cc24b8d7b078a 0x12840d2823707ea 0x1d9c267803b0072) (w 0x18b411b491d937e 0x1d3c38c8767123a 0x6241b089bf0a86 0x44c65f41898926)) (q (w 0x1d3c15385a3040e 0x384492855508d6 0x17cc2fa85f1001a 0x124c01d81890e2e) (w 0x25c2089c757137e 0x22520c4c00d089a 0x44a11bc8970d4e 0x32f461041138eb2)))) (q (q (q (w 0xdcc37587508927 0x1d460058007006e 0x24760fd86930ccd 0x229a418c1751061) (w 0x81c65f493f97fa 0x5c60b8832a928f 0x96c31683f915cd 0xf40fe832b07c2)) (q (w 0x127c251861e8657 0x26fc0898df113db 0x15242208df2946b 0x29d60cc85c494cf) (w 0x93c56a8d6b0369 0x38470b85c51582 0x44c3ac8a75001a 0x1a64044862d0c5e))) (q (q (w 0x26fc6ec89bf146a 0x5842088328849f 0x341958ad50b66 0x93c27084e30a8e) (w 0x44c4df8a350c5a 0xcac48f424f8e9e 0x151c27089bf0b66 0x343b385c48657)) (q (w 0x1c6427084e30656 0x93e08989bf049e 0x2fea195c6a7116d 0x1bac005875117e2) (w 0x26fc0b880370072 0x93c09c80df006e 0x1a8c74d44118226 0x2f84222892d0cca))))) (q (q (q (q (w 0x10443a785a50476 0x44c127813901be 0x4e42088a25123e 0x8ee089824f01be) (w 0x8ea127c6d10079 0xdc0b8423b8eae 0xe4415389468823 0x38465a81710e9e)) (q (w 0x17cc0898ac1001a 0x26fc11d85f10bea 0x4e420842a78eb2 0x17d42f882a701be) (w 0x44e4df81130476 0x8ee37083f70c3d 0x2fea153c3851ac9 0x17d401e8e010dc6))) (q (q (w 0xbfe17f87fa8823 0xf41fc86e315cd 0x1d1c08945478016 0x153408382888da3) (w 0x1b6c33647518aaa 0x1fee52788088ecf 0x251e5ee83b917c9 0x28960d582f31a6d)) (q (w 0x322251ac3f917c9 0x16ec4b54a4f8db6 0x136c3808c2292d7 0x29d665780888e03) (w 0x399404283c108fd 0x3932042c4db0a16 0x14fc40684fd0bee 0x9a412e447f89b6)))) (q (q (q (w 0x3844b54a7b83ea 0x8f43b9800d007a 0x29f601c8a7c92d7 0x17dc2dd86dd0845) (w 0x8f426d896b007a 0x17dc70d496b94fa 0x1b7422584230aaa 0x3253ec4db0b76)) (q (w 0x142440680770bee 0x2cda548c4db0a06 0x17cc38c4aa997c6 0x2b061dc8ab6957f) (w 0x24dc1a482230651 0x1a640448be495ab 0x2b9e2c185851962 0x8ee2f9823b017d))) (q (q (w 0x28d62dd85bd1469 0x114459a802b1a7d 0x1614285465d8cba 0x7cc6c04b9989b6) (w 0x36242c1853f1be6 0x2afc0064be386ea 0x308c281852900ee 0x1de3a385b509b6)) (q (w 0x2f8c2dd85bd0822 0x28c60a38a3097c7 0xf45f0c0df17c1 0x290c37082a71b12) (w 0x153a5f8c37517c6 0x1b841538bf1030a 0x2f8e5f184db1486 0x2f942f98ae71c39))))))) (q (q (q (q (q (q (w 0x16f45a584111c5e 0x8ea208cbe30b76 0x8ee1538e4f165e 0x32c400680e113cd) (w 0x38bc3668be5156e 0x16ec2de8411049e 0x136c5f18b2f0476 0x160c29f8e9c8477)) (q (w 0xd14017424f9b12 0x1a6423d852d04da 0xee42a980d90e8a 0x1b8c56c85f31cda) (w 0xe14127823b0c7e 0xd163a385b509b6 0x3843808cb90a05 0xe141278345001a))) (q (q (w 0x16ec2a385b509b6 0x93e6c087470b7a 0x93c7188a751d41 0x16ec11d87470c7e) (w 0xe1c06f8170849f 0x2c2f98199007a 0x5c612782a709b6 0x290c37081851669)) (q (w 0x93c15384db02e2 0x2cbc4f8869882e3 0x8ec26d81710112 0xf20b8c74b049e) (w 0x2b520c2c5f30332 0x37f4537423b80f6 0x1b5c11e8d810846 0x2e620b8c1710be2)))) (q (q (q (w 0x27741d883b91cca 0xdf40ec424f89b6 0xa4080820903b3 0x242a980e3020a) (w 0x18fc73683f90772 0x16ec2de854709b6 0x38e0b887470dc6 0xe5c0068cb91845)) (q (w 0x1d1c07185f314ea 0x16f42a385b502e2 0x19c437940e38b76 0x16f4071803c868b) (w 0x282c44c40e38b76 0x37fc39388e911a2 0x38c1cbc5570b0a 0x238a071c5b50b4a))) (q (q (w 0x381c43e440f881e 0x22046a484068823 0x70420444079a26 0x20ac4f184b11456) (w 0x1044203884b10aa 0x37fc6ef8dff081e 0x14ec3108b990352 0xf9c1d889451cca)) (q (w 0x28d45f28d81128e 0x16f42dd817109b6 0x38e07187470b6a 0x17843a28e7700ed) (w 0x16ec2de854701c6 0x1d2c2da85a5072e 0x38e1be8d6480ef 0x3a7a0e0c1310079))))) (q (q (q (q (w 0x1d0a116cdff045a 0x1d1411686a30906 0x1534597843302e2 0x238a03bc4db00ee) (w 0x1da203c8e9192a 0x1c9c45d40778e9a 0xece2c283b28813 0x8ca03bc74b00ee)) (q (w 0x73e13883a5039e 0x622119c46917c9 0x93c004844d106e 0x1d1c26d823307f2) (w 0x1b5c4068d8102e2 0x16f42a380770be2 0x7020b8c74b0b76 0x136c482854f01c6))) (q (q (w 0x38c69a418994de 0x29bc2f88d8902ca 0x5c40c481658dae 0x2fdc421407780ee) (w 0xc920b8c72910b6 0x5a41968e9107be 0x9ec169829f1b66 0x1a6445c8865109e)) (q (w 0x2ec03f82c70e8a 0x140c02d85291b46 0x2b6426d853b1846 0x36043a388e70b6a) (w 0xf143a28de68177 0xe5c03b8a470176 0x22ea05dc5b50b4a 0x1d146ff887b1d52)))) (q (q (q (w 0x1d1c2da84db0a76 0xdec56841898176 0x36d46608057020a 0x16f403b8189078a) (w 0x16d42d283970176 0x7f4700832280af 0x8bc38640bb807a 0x36020c4c27303d2)) (q (w 0x43e06c810f09d6 0x8b202bc74b00ad 0x153421987430d46 0x1d141be874b09b6) (w 0x10f468441fd80ae 0x37c1c9800d007a 0x8ce1ba892501b2 0x8b46418d131175))) (q (q (w 0x1d1c29d887b1bfe 0x7f43a282330866 0x15c26d854d0a9e 0x15c2a68b2f00ee) (w 0xeca02bc74b09b6 0x27ea02bc0570e96 0x6040f441fd894e 0x5ac212422d84e6)) (q (w 0x15e3a680568467 0xf2127c0771165 0x16f42dd8273847a 0x22dc454884e86f7) (w 0xdec3a288bb10f6 0x22a443b437b80ae 0x39fa1cbc8971096 0x7c405e870b029e)))))) (q (q (q (q (q (w 0xc5404082f7037a 0x46c08c881b0026 0x3c3b788f9027e 0x1dfc09e83e907d6) (w 0x1754202840b122a 0x2e242588b4f171a 0x2ab445888b7161e 0x3e45d8641078a)) (q (w 0x1c9c0fa866f0cd1 0x14ec2ab8d890a7a 0x1dc26d887b001e 0x1d1445d86df06f6) (w 0x93c11a8057047a 0x22342d285b50e8e 0x1d2c2de85bb007a 0x1d0a007c7471172))) (q (q (w 0x15c08cc6df06fa 0x1c9c46d413f801e 0x1a5c1a78730829f 0x29ac4b5424f8b0a) (w 0x63c12783750686 0x1e0a127c00f00ae 0x1d442c183fb099a 0x1dc26d89050896)) (q (w 0xf218ac00f00ae 0xc54007813f0f52 0x12c451b4343849e 0xe5c35188b1116e) (w 0x93c3a283431176 0xd0e26d8b22849f 0x1b74225894314f9 0xb41ba8d92869f)))) (q (q (q (w 0x15c007818f0692 0x393c29d418f849e 0x136c2c2837b976a 0x15c007824f1176) (w 0x155c1bd43978e8e 0xe5c46b84db1332 0x1dc02b800f049e 0x28b429d400f8e8e)) (q (w 0x1ab43c04057878a 0x2e3433f86f3015a 0x22dc43d88b10962 0x19fc02b8cea80ef) (w 0x136c0078077112e 0xc541cb803d022e 0x93c3a3818f027e 0x31e4112400f8e96))) (q (q (w 0x1d44006866900f6 0x2d5c26d803b0896 0x3e3a6800e80af 0x1de65980bb0019) (w 0x782056c7450d31 0x944533413f8c62 0xfcc2f986270786 0x5c20c7c4db07b2)) (q (w 0x141402d829d0e22 0x2bf41288dff082e 0x8942f08170844b 0x17940b842259bfe) (w 0x294409f822510aa 0x944124832d073a 0x34070899309d6 0xb41ee85ed16a2))))) (q (q (q (q (w 0x1da0b8cdff09b6 0x63c0b884510a5a 0x16f42dd800f0e8e 0x308a03bc745070a) (w 0x5c626d850318f6 0xac26d8a151609 0x1dc00783dd005a 0x308c0878170831f)) (q (w 0x14b405d800d07b2 0x285400785bb0b7a 0x1de03b84db031e 0xd12087cbcd0e31) (w 0xf4c47488db0d4a 0x152423d84a7116a 0x3a8c0878a471206 0x2b41c2852b07ba))) (q (q (w 0x2b626d800f0e8a 0x2ec19181f31599 0xe1403b80ad0696 0x16ec01e85bd0b76) (w 0x18ec64640778b7a 0x145c0428718815b 0x3c03b84db0a06 0x1cc466040858b76)) (q (w 0x2b440828a531bb2 0xf141ec8db5001a 0x16f400784db010a 0x369442d408580ee) (w 0xce4424418f9baa 0x10442b98779066a 0x1f540c78c4d158e 0x1c541d583d50fa2)))) (q (q (q (w 0x13945248dff1bce 0x1c642f0837d1576 0x114c3a289e907fe 0x308c732804d08a2) (w 0x2400385bb09b6 0x379a0c7c00f007e 0x63c1e28745182a 0x21603b84db010a)) (q (w 0x236a0c7c3f30785 0x116c2e741f39cf6 0xee456b422588c2 0xc5626d810e849f) (w 0xce626d83c10e31 0x9b4006831d14e1 0x2b41be84db0672 0x399469d8315049e))) (q (q (w 0x21427380771846 0xc563a384db001e 0x4141588c1519d9 0x16f418a8a031b6a) (w 0x1d146ff84db010a 0xd746c1407780ee 0xbc6f381059d96 0xf141ee8db501ae)) (q (w 0x1dc751807b182a 0xf400784db010a 0x1de1d985bd0b76 0x2161c48c651c31) (w 0x10da03bc73f00ed 0x22e2109c2131292 0x1a7203bc74700ee 0x3302082cecb020a)))))))) (q (q (q (q (q (q (w 0xf146a78dd90e8a 0x364492800f02e2 0xc5626d80770a9e 0x37cc21981eb0c99) (w 0xf41c380df0aaa 0x37fc2c184db11c6 0x290c37086a3054e 0x1c9c03b83150b0a)) (q (w 0xc542c28dff0aae 0xf5442087d0863b 0x12ac2578a19074e 0x236c35286f313a2) (w 0x37fc47188e911a2 0x3c1ff84e50e4e 0xc542c28dff0aae 0xe1c5f04315863a))) (q (q (w 0x1614751800c863b 0x290c3b98d5a8673 0x1c642fa85f30672 0x2ea19cc4db054e) (w 0x1b9421e8b030682 0x153c06f854d1846 0x2bc462040bb89b6 0xdee31c8a42868b)) (q (w 0xb41a483450726 0x15342a780df0176 0x2ee03b831509b6 0x2b21a2c3850951) (w 0xef4521849717be 0x23cc01e88fd001a 0x1d1c03b8339001e 0xd241a2831d0b06)))) (q (q (q (w 0xc7618a80bb1b12 0x7de1a481f70c85 0x7dc18e80e10475 0xc5405d8d890b06) (w 0x136c1bd854c8177 0x38600783dd07b2 0x3842808ced126d 0x2ec1ee87451bfe)) (q (w 0xc5460a8077001e 0x1ffc1a140bb89b6 0xc0455340e189b6 0x3c03b80e083ef) (w 0x37fc39384068477 0x8ee1d9823a862b 0xc7624c83b91669 0xf1430f85e11bcd))) (q (q (w 0x1d1447786990112 0x153411d8a450932 0xf1466084db00ee 0x43a19cc7450476) (w 0x31346e6434381ba 0x2ec3a283390aae 0x43a11dc23b078a 0x43e11d84db1d46)) (q (w 0x2ad400687eb1015 0xdfc1ca8391030a 0x61607184db0e86 0xc5219cc3430aa9) (w 0xf419c83158866 0x155c0c286a30dc2 0x1dc26d80e3021e 0x1202087c7450476))))) (q (q (q (q (w 0x1dc26d854f0466 0x17ec55841858176 0x2ad401e8289001a 0xe541c8837d06fe) (w 0x351a119c4db0e86 0x1a8c0b586ff062a 0x85403b84db0466 0x155c3a280bb0476)) (q (w 0x43e08781850b06 0x2cd432e81c10599 0x38c37085f30c36 0x4120afc15f09b6) (w 0xab2082ca030b0a 0x5ae71e894b072a 0x1c6c584c50369 0x136c0078d47007a))) (q (q (w 0x61626d85550686 0x10bc1c681d10369 0x376418e87431b16 0x34ec2a288ef148a) (w 0x136c0b584fb030a 0x38c34c80891406 0x22600783dd020a 0x136c044815f0e31)) (q (w 0xf740828e8c8113 0x1dc05d823b0112 0x1de3a6800f021e 0x2262de85bb04e6) (w 0x1dc05dc4db1241 0xa44968e7281c7 0x3a8c7294105801a 0x156c0828170821f)))) (q (q (q (w 0x136c28185171846 0x57e6d9884e820b 0x57c7418d5f1021 0xdf412e81cf065a) (w 0x369a0afc2691492 0xb444fb416b8712 0x22144768871104a 0x195c0b5815f10b2)) (q (w 0x4b4017871903ea 0x2b40828079009a 0x1d1c3a285bd0b76 0x16c00785030a2e) (w 0x93c69d8445089a 0x22426d8c231cca 0x360403b86df01c6 0x4160d38cf480f3))) (q (q (w 0x340fa85f91ba5 0x3c3a380ad007a 0xbc2de85bb00ee 0x11342228d3b049e) (w 0x8547518c231cca 0x136c071807909ce 0x1e60448077001e 0x1b7c40685f91521)) (q (w 0x1dc00785171b02 0x11fc2fc880c8113 0x76421340e38dbe 0x2b40828adb01c6) (w 0x20344e985f11986 0x360436f81f51a9a 0x16f403b800f021a 0x160c264853d1b12)))))) (q (q (q (q (w 0x2243a385bb00f2 0x3c070807980f2 0x1dc26d8bb5021e 0x46403b408980f2) (w 0x38e1a78a8081c3 0x112c6a3410d80ee 0x38c744410f8072 0x155c744412d80ee)) (q (w 0x161407080e302bf 0x5ae03b80790112 0x161403b823d0219 0x109c48c89ca821b) (w 0xff42fc817f03f2 0x36242c3890d001a 0x6164c588da82e3 0x262c46b867f029d))) (q (q (w 0x75c0b3414f830a 0x6042fc81f9055e 0x56421580ad001a 0x53e1f3814e82cf) (w 0x53c21384fd02cd 0x43c26481710d46 0x1d1c26d810d00be 0x16142c18d890aae)) (q (w 0x1dc03c808902ca 0x436007816b11e6 0x136c11e834f140d 0x53e4e98d82821f) (w 0x2b20b3c07b0989 0x15a056c4c907fa 0x53c0b380ad0dba 0x434004807b021e)))) (q (q (q (w 0x16140b2816b11e6 0x1e40448d890b06 0x1e603b800f0e8e 0x394a044c41f0a0d) (w 0x1dc007807907b2 0x178450840ad89b6 0xbc29e880d1a9a 0xf741e280f313de)) (q (w 0x2b42de803d0dbe 0x3c03c80770b76 0x220c510888681e7 0x43e5d88842821b) (w 0x29ec0f18e690111 0x208a044c3dd07b2 0x2da433f848d061e 0x184c30a846505b2))) (q (w 0x2240c58e891176 0x213c0ba810f04da 0x43411a83ff09ca 0x178c304821d02d2) (w 0x216a044c3c519d6 0x22474188570cfe 0x14ac67585e31d62 0x2261e281f309b6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224854557343762),(7,140202431127752),(10,7869763114865550529410070061744152),(11,1144050660432199899),(16,3984960641266121875484),(19,224855228514332),(26,222656339492894),(43,39549320105166630940858937533779058861),(47,1049465171914481850),(48,756674562896650293),(49,279807395501664193690049282082),(51,279807395243279164022383149076),(52,9298194909239335002148),(54,436895898602479645),(59,1148549862080078037),(60,9408920464662441140420),(66,9408663735841227817108),(68,6957769213884226338862901535410196435790942682088374268337957881127051358),(69,101167350997015),(71,4685725226541284319257),(73,1062978719441445059),(80,8633923006041897058458),(83,91882531750321765860360232),(84,1342132618984276011),(85,4464440851152175808532),(86,9408920464662441140370),(90,14295916665),(93,129208120205525),(95,67103463590368790980288686),(101,1058459173606678686),(112,9408920463562929512623),(113,77078319217912082752561326),(116,1053912139377156187),(118,3542202753600092225566),(121,77077876446516917248368793),(130,140200014897321),(135,1135039058767880232),(137,1144051209248342203),(140,140203504943279),(142,8523096095),(143,1270064574820999191),(146,571987942693027871),(148,119857573224594),(150,631425591217603222645608136796),(159,69822882502621565881204900),(160,436900847075696665),(162,12483723315),(167,1067474619869798548),(168,873797844385079445),(172,1058466322244468931),(175,1135039062325280948),(178,77077692010600827922899157),(179,959378882964037779),(189,846777347407716521),(196,596759038582046463027678879880),(199,69823804956933137469309123),(200,13825990843),(202,62129319567395),(203,31132976175410885589000222),(204,69823804997469932564807875),(208,6789190041979644567688),(214,126455917600820),(217,1040435979876753583),(220,136901815607444),(226,128106796474565),(228,4464440851153048338457),(246,6577430605),(249,9298240003516503851110),(251,7969898756287098986646),(254,8892393620595224207441),(255,140196122034267),(263,8892389092256921264297),(265,3320792278522405650501),(268,62129789599789),(274,53332622811205),(277,7010609525906256240800),(278,72846340749793457857699976),(283,8855491107653075984456),(284,571987942156083236),(286,1148547112294113455),(288,139104060408012),(290,50583239729188),(293,574473698252265855907775398024),(294,824258248618221716),(298,69826572542026),(309,2271867583068813984076555291426840),(314,104465887043623),(323,53881774465043),(332,986394981894955163),(339,1148544913472184495),(349,4095600572761775923226),(351,824258248953856148),(352,6752323574330410852500),(383,1121523314298626201),(386,136904701452441),(390,8560329705973391835302),(397,123159530414173),(399,12148121769),(405,131949919068267),(421,112162871140533),(428,9298212978621948969053),(430,139101912670389),(431,138554371817629),(438,815246651652620424),(448,113262516986039),(449,1080992568865448047),(470,104465887043750),(471,1468225710895726663),(475,70126073332352037504467080),(483,4899495972),(484,46734143701000),(486,414377900465823817),(496,8560329705973794463902),(497,16107151452),(512,69827377897575),(516,16912318556),(520,8264979113517006028896),(525,737844302162181460226912567322),(528,16107003940),(538,846777897163497635),(539,1486237360290619461),(541,589327771199949475862355165379),(554,1486240109874995269),(578,3615944675205281366052),(580,2576143350272859847990536810676254),(585,8633977015148269445156),(586,8560293671679284551816),(592,1044962122311262374),(598,2089072),(602,1071985916682657955),(603,995412076083191954),(610,112162334122132),(619,218259165700130),(627,8117526774615043907737),(629,103366643802266),(635,139101912670395),(636,15704399981),(649,8301994215350193037460),(659,113262315659418),(662,13691756731),(663,140203236188329),(666,56826413176181623748255826),(669,614085967448973810198726082741),(672,71335294322393693130547373),(673,15168397474),(685,98966449619093),(703,100063678767145),(711,46734747664413),(712,114912388505794),(713,139103322218668),(714,139103053717676),(716,72846488539929276753395888),(717,1135030266232520916),(719,138554572267623),(720,623992812530671267157087068330),(728,15168397459),(732,139654890127590),(735,139653010940122),(737,15772303523),(742,240188780329946066672513417240),(766,563000536661114930),(775,1121513418693992617),(782,1040445327000658083),(793,954862088324022309),(796,1076488967493869762),(798,9372081028507381694548),(802,2576175533992838726853761161199640),(803,90069069184355891866329122),(807,100066833408057),(808,817073675336435017756311044138),(815,8818602137952919707802),(816,7822257256847622438975),(817,22971509232241996432949276),(827,7181344845),(829,38388006958741292705030174),(838,68725181620297),(839,102816686727334),(844,138554573168874),(845,71333560148283137287602345),(852,1139539911093215405),(855,8560194570494699405465),(858,3136315825087020687397),(859,58830784684073),(861,62129319616557),(867,65893504672012992762839186),(869,102816485286052),(872,136903896236219),(873,101167217778845),(874,572025879736836155),(882,112161730027669),(883,7181082669),(884,106663836426386),(897,8670987630974753603747),(898,123153825882174),(900,1139513522210029631),(910,113811936993429),(911,123709890977964),(928,1144028117624897718),(932,981854546144665659),(943,9372081028507381792864),(944,414377900465627161),(945,216058464321554),(946,26374594578),(947,8671010170415783207082),(948,220457182003228),(949,224855362748446),(952,3318025),(954,27203708975719462916685852),(955,65289410679062857581273236),(956,217708402933788),(957,220457316237342),(958,222656205258780),(960,213860246470686),(962,217708537167902),(963,855785096552505507),(964,3219749),(965,8892186430823445373088),(966,3219755),(967,25390246315180194898550802),(969,3252503),(970,136903762026520),(971,3219739),(973,53332622811168),(974,92367097372725),(975,4169459615997507657821),(976,3318049),(977,76473229051235223052034201),(978,3219787),(979,846777347407683748),(982,3252519),(984,3219805),(985,75263491403740715653734536),(990,2039934),(995,3219773),(996,4575134837390646280220),(997,2877975834164675854366),(998,1144030867007455301),(999,139100771770522),(1001,3219781),(1002,3252549),(1004,3187015),(1006,3252551),(1008,3187019),(1009,3318091),(1010,959373385405841557),(1011,67706856507945140240998552),(1015,139654688800998),(1016,1071985919098699949),(1017,1135039063399309484),(1018,2039920),(1019,1144046262788341919),(1020,1035932929870848162),(1021,64079857656638373778096274),(1022,50583239548948),(1024,9372026955621683495024),(1025,3187055),(1026,1121523315104096440),(1028,828761848514101396),(1031,819747501359702073),(1048,900812289283104805),(1070,1053941276435390516),(1095,981894675970039877),(1108,68727060521013),(1121,131949784424501),(1127,136897586749493),(1132,9298276037814033252420),(1136,6936804533558204604467),(1146,828761848581218452),(1147,1747465379997196316),(1148,215509513912350),(1149,136902687924377),(1151,1008922878186094661),(1152,69826370822199),(1153,104466155479194),(1154,9408897944465281007823),(1155,139104127639708),(1156,7158192485145968394393),(1157,116558635663509),(1159,25692477869176789232009237),(1160,1062978719374139562),(1161,2804125800877313556508),(1162,216059135492124),(1163,2878034374362090684444),(1164,8781708649255677542556),(1165,139103053766828),(1166,8892402629447102455981),(1167,14698569890),(1168,15772475602),(1169,103366643671194),(1171,66499000698568177783922842),(1172,139654890201318),(1173,8264952076524132671509),(1175,563012082002993225),(1176,130305752391836),(1177,8892402629444485013660),(1178,71335294173751263377039523),(1180,16913473766),(1181,1085496718316355754),(1182,132507192058014),(1183,8855491114250145751124),(1184,62129789820970),(1185,1071985917487964323),(1187,8560329705973593170078),(1189,13691756725),(1190,7248601124),(1191,53881774612516),(1192,69826572410959),(1193,1121496924677259414),(1194,6912770084),(1195,68725987041340),(1196,69826572509246),(1197,1121523315305259177),(1198,824258248953872534),(1199,16980213949),(1200,8707921672961711882405),(1201,104465887043734),(1202,69825498669118),(1203,140200283381914),(1204,8117540287063797637315),(1206,1121500773102297238),(1207,1139515171880214682),(1208,76171182144862937689981130),(1209,68727060881444),(1210,240188780772676932740309024792),(1211,8523472958),(1212,8523489359),(1213,102266125508775),(1214,900822185760301114),(1215,113262516822174),(1216,1040432131384615062),(1217,8781695141208057634985),(1218,102816686727318),(1219,69826572509222),(1220,6912786470),(1222,69826572509254),(1223,140200014946454),(1224,69825901346895),(1226,508960089911664648),(1227,252231819259576340),(1228,8389533788),(1229,4464494909193460293657),(1230,67103463608383189422661794),(1231,508960090515644448),(1232,562984042241630234),(1233,102816686710948),(1234,7010609525906390458528),(1235,8781708641010212880551),(1236,69826169856062),(1237,69823804902848700724215863),(1238,8302007703607811686536),(1239,116004181540884),(1240,216059739791394),(1241,71939646596776409353797790),(1242,139100570427540),(1243,121510263562434),(1244,1080994218401947820),(1245,70126220762173494508462216),(1246,8560329682332281020552),(1247,2040038),(1248,14228742341),(1249,33854018603831621241389086),(1250,59380205264969),(1251,8389484636),(1252,213310356422684),(1254,265743167897444377),(1255,6044420523312590522178867751460883),(1256,7584178244),(1257,15906611389),(1258,8389484604),(1259,932356736383549611),(1260,112162334146713),(1261,68726725288021),(1263,68726054035529),(1264,139100503318676),(1266,508967238280945737),(1267,986405430141468826),(1269,7248633892),(1270,1044962122311393487),(1271,990909029500002451),(1273,562982392571445274),(1274,69826572542046),(1276,117110606307481),(1278,50583239802953),(1279,252230719546662932),(1280,270246767524913172),(1282,8560311681679344820360),(1284,1071986469458731210),(1285,508960090515800137),(1286,12147990681),(1287,3136198723250170396697),(1289,1135039063197196380),(1291,959370086870974611),(1293,69826572509278),(1294,68725651234869),(1295,65289853400927223680278664),(1297,15704498268),(1298,9187523510829667770537),(1299,69826169856094),(1300,2877899259225504448536),(1301,7584178212),(1303,46734613487686),(1304,7010609521507941212313),(1305,414377900465627165),(1307,68727060938832),(1308,959370087072440467),(1309,68725987065885),(1310,1080994217730908366),(1311,62128984006692),(1312,270248416993779748),(1314,128656686538949),(1315,15705358435),(1316,102266796671027),(1317,50583642480713),(1318,101167351980185),(1319,8671014676765800259753),(1320,12685074598),(1321,131957302050973),(1322,571990141984759834),(1323,1040435979876753577),(1324,11953976594708134690852),(1325,167680758104094),(1326,7382818854),(1327,15772377283),(1328,1080980467190964308),(1329,12684599404),(1330,1058448727709048926),(1332,123156108107928),(1333,1058450378654703779),(1334,69826371133531),(1335,1148547113099706558),(1337,68726725288027),(1339,508967788036612144),(1340,60755311598650549368701076),(1343,188183812962219461623519969308),(1345,68726725288013),(1346,1008926177526521949),(1347,59379802611780),(1348,1144037462735388731),(1349,69825498406943),(1350,69825498374175),(1351,499930348655099951),(1353,68725651185693),(1354,68725986730013),(1355,1067481766225600674),(1356,8781713157805590569165),(1357,436900846605934617),(1358,130299712094256),(1359,132507057873052),(1360,132507192090782),(1361,65289632134584929007206536),(1362,71335294313361752313847966),(1364,4868352778576129060271875627196552),(1365,12282224793),(1366,76171182144862936817508547),(1367,65289853400927223680278678),(1368,15168348307),(1369,106663500767381),(1371,1071984270166769859),(1372,65289853509024612403929224),(1374,15772328131),(1375,15503868099),(1376,1071984270166810819),(1377,16913350748),(1378,69825297080375),(1379,131957099831356),(1380,7248633924),(1381,122608030015637),(1383,1144042956669296708),(1385,8855491099960185708638),(1389,122607761555607),(1390,8338932739496235008195),(1391,8892402627248079315142),(1392,64080005239605309669081234),(1393,8892402629447102578844),(1394,7748447749912076165267),(1396,572019282264465481),(1397,4464440855001540362265),(1398,1053942376751988790),(1399,117110337872029),(1401,34155733437280435375947804),(1402,279803768318201326599965736985),(1403,8781713157803979694253),(1404,279255616248537126),(1405,139653010899039),(1407,98967321780281),(1408,1040432681274646678),(1411,1884259),(1412,126458065084500),(1413,50583239802957),(1414,53332018872397),(1416,2251540603391880423469506143387666),(1417,210474894767215956506194460692),(1418,53881573171253),(1419,130306356609221),(1420,3468397758508429402131),(1421,38386272807148185243189276),(1422,572019282264465499),(1423,102816619372694),(1424,571989592027619350),(1426,8855491107651666583633),(1427,572015983460802601),(1428,2190737947072354134568794595860508),(1429,1080992565509857332),(1430,436900847008981065),(1431,13624737989),(1432,58829979541554),(1433,8117540287063797620936),(1435,594281344819634416248291901576),(1436,213860716535842),(1437,572019281995718711),(1438,9298212978621949124668),(1439,68727060471853),(1440,1769967986112372780),(1441,8855473106448706035808),(1442,572019282264154167),(1443,1085496718383702214),(1444,50033483989069),(1445,128657827389637),(1446,59378191736873),(1447,68727060521005),(1448,8523323606392395554974),(1449,70124486763723117825433736),(1450,382838407678042141),(1452,1917027),(1453,59379332751396),(1454,131957099847791),(1455,69825498677327),(1456,9372026982012914884704),(1457,50583239565331),(1458,1967604204936899590316472741904412),(1459,240186060172929849473211006996),(1460,29017651170518961221894172),(1461,181974409265182),(1462,9372026982009962094644),(1463,8855473082259450224692),(1464,128654940856372),(1465,178675740147740),(1466,72846340749794557503545480),(1467,8855473099851636269140),(1468,68725181472797),(1469,123159329726664),(1470,8389042221),(1471,8389091373),(1472,1769983378134097948),(1473,38388006895683750760767516),(1474,1765480878152605755),(1475,562984042241605677),(1476,68725986779165),(1477,68727060832333),(1479,1769969082939154453),(1480,76775645036628912779280452),(1481,3136194219650543026201),(1482,138554573168797),(1483,8855473066866287550488),(1485,91882494613610099357548552),(1486,69826572542014),(1487,128651384201310),(1488,62129588314185),(1489,69826572066863),(1490,69826572148783),(1491,130304208838818),(1492,62129588052009),(1493,13624737991),(1494,1974368),(1495,116556621914203),(1497,1342130966160039973),(1499,1751970081485447198),(1500,71334740911058234872725699),(1501,423388948615307290),(1502,71939794188730202393526444),(1503,1148549312391266462),(1504,8892389116999288766630),(1505,69825901322319),(1506,9187518980837935972488),(1507,1765463286167887918),(1508,855787295844212911),(1509,127008828309650),(1510,15504007314),(1511,56826302738952798155849876),(1512,102816485245081),(1513,1121500773102297254),(1514,8892389100502520152220),(1515,68726054101069),(1516,5503361059),(1517,100617059377302),(1518,1044962122311262411),(1523,959370087072440473),(1524,1121513417821560985),(1525,1080956278068961333),(1526,71032583247640517277892755),(1527,3136257265096450080786),(1529,59379332751380),(1530,26106159122),(1531,59380205002793),(1532,68726657818665),(1536,571987942693027887),(1538,628946084140271246017618886854),(1539,8781690615065019236521),(1540,69826572460111),(1541,4464494904794943995929),(1542,104466155479210),(1543,139100973129898),(1544,15704498285),(1547,2804179850670448672796),(1548,68727060832341),(1549,7181320242),(1551,68726725189709),(1553,990912328840544404),(1554,698225990808482368784529850389),(1555,8389451853),(1556,68724644552745),(1557,990912328102043799),(1558,1080961229026295973),(1560,69826572541994),(1561,3136320334183736295454),(1563,4685905389768638054430),(1564,1121523315305283753),(1566,71939646596776409353871518),(1567,495452590437032015),(1569,68725584338964),(1570,68725584339004),(1571,1139513522209980564),(1572,3505232689414258737198),(1575,8191345281054673428652),(1576,9298167936026860560442),(1577,72544183090872744565268586),(1579,860288144343490706),(1580,92370051023005),(1582,562999986905301060),(1583,69825095778335),(1584,68725584134173),(1585,8892402627248079167657),(1587,1062978720179380399),(1588,30789882634260),(1589,127006143865001),(1590,2804202359321729925138),(1591,10847144907794861588519),(1592,9187325324954648723604),(1594,544968543952085028),(1595,1040435979809628329),(1596,102266259726501),(1598,130305551278274),(1600,7822369847941442863256),(1607,59928887050277),(1608,131407411994782),(1609,918837140670292132),(1611,954870333856481429),(1612,8486331036854419472534),(1614,981901275388805217),(1615,1139515171880214698),(1616,23576045938032805247467550),(1617,70126184012814281074090120),(1618,306275564543836180),(1620,65288783480752204265234568),(1621,572019281391706159),(1627,68726725238869),(1629,8389402701),(1630,8389484580),(1631,986391685037899923),(1633,126459072594119),(1634,62129655504975),(1635,68727060783189),(1636,127006345191593),(1637,69826572116015),(1640,68725181423645),(1641,837759151493054619),(1642,76775644937549720843518036),(1644,68009936495060139323367560),(1645,1747458785142210588),(1646,94569275646117),(1648,828761844487045181),(1649,101167217483883),(1650,90715884003401),(1651,59929893904416),(1652,878300893853974677),(1653,7248601156),(1656,8523669551),(1657,13825990839),(1659,7248076835),(1660,113263322398919),(1662,7822248249101296885912),(1663,7859218298442515480729),(1664,855785096552456355),(1665,8781713157805590405283),(1669,11476992165),(1670,140200014946470),(1673,68726724976693),(1675,959366237774971033),(1676,69825901371471),(1678,878304192523108507),(1679,572025878663094352),(1680,571989592027619366),(1681,10403119255),(1682,131405465313438),(1683,72845197051658138817970329),(1685,70126220951329077441519782),(1686,8855509136350269907053),(1688,574473699432992604957456220296),(1691,70126220951325229083599014),(1692,76170591776986187913904325),(1693,131956429430987),(1694,9298167940976408666268),(1695,102265051635863),(1696,1080966173539803194),(1697,1080962875004919860),(1698,8265096218102433816648),(1702,9408902456310104449197),(1704,70126220762172394527023240),(1705,104465886994601),(1710,58829375496247),(1715,107212988154007),(1717,103366643867802),(1719,71335294344902343740719266),(1722,1121499673456353444),(1724,9335124487216131555484),(1727,563012083211132976),(1730,103915929772194),(1731,7859263336088862007444),(1732,121510733455532),(1734,1085494517682479270),(1735,463901551501918253),(1736,1080992568865448030),(1738,4021732515179359797276),(1740,9298240000219713241181),(1741,38387527320874626991898654),(1742,127005875314838),(1743,7010591510957521100953),(1748,70125519893996081396629640),(1749,215506963595273),(1750,6936804533563641110676),(1751,574472490285780533497394913416),(1752,14630428755),(1755,8892371076208338976904),(1756,68727060840484),(1757,12215083159),(1759,29017651170518961557438492),(1763,15704399940),(1764,16108044356),(1765,9371999900483042443326),(1766,1135039063197188164),(1767,7181205540),(1768,64080005230591513344573586),(1770,1135039063197188132),(1771,139104060407995),(1772,15503868067),(1773,8634085149369223168093),(1774,17046421566),(1776,17047478463),(1777,103366375415972),(1778,130304880107693),(1781,999919527357079706),(1785,918838790138970266),(1786,927842140230459543),(1787,126452360945775),(1788,131956831412286),(1789,1080992568865447998),(1791,138554573144173),(1796,1144046262451945540),(1797,990912328840503455),(1798,846777897163530409),(1799,102265185853589),(1800,1135006073419169829),(1801,6715371509697263091765),(1803,76776087785534669865943166),(1804,824258248886730900),(1805,986394983572717723),(1807,138553499222109),(1808,837768498012176421),(1812,846776247090618516),(1813,112162736890010),(1814,38387195153366215794343964),(1818,810731503931039785),(1819,1080966177231274111),(1820,112162334081172),(1821,7822239208911122407465),(1823,562984042241630250),(1824,8191345281055679815827),(1825,71939277558298949392384158),(1826,8707921672961711890605),(1827,8080547705979137245346),(1830,7748506298356499398804),(1832,65289410679062857379946644),(1835,16108044485),(1837,103366375415956),(1838,129205368479917),(1839,1144037463138140328),(1843,138554169589859),(1844,7859231816388424515733),(1845,15704498236),(1852,977384485380456601),(1854,6936804533563037032601),(1855,873798943896707223),(1856,1080966177230921820),(1861,117110539198617),(1863,1062978719843958959),(1865,1053941280126369860),(1867,9372026984762365960366),(1868,100064081854523),(1869,17046552670),(1871,72544183262020521629155434),(1874,8633760840166997958697),(1875,113262047191190),(1891,314474551788383930695167729708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438119 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc6c4853d1a99 0x1c1be8ceb0112 0x23640f985a50dbe 0x1d143a380f30176) (w 0x2b42de803d047a 0xf1400780770b76 0x5d46a1408980f2 0x33ac304810f1c22)) (q (w 0x2242d881050bc2 0xf143a280bb03e6 0x16f401e823d00f2 0x22603b85bb015a) (w 0x25fc1f081c50c4d 0x17c436b89051c16 0x1dc26d816514de 0x38a05dc00f07ba))) (q (q (w 0x22407040e3847a 0x3740af854e81c3 0x1dc05680e309b6 0x155c09640f38112) (w 0x2b403b80f317da 0x22607087450112 0x362429e814f15ed 0x8c41178a1681c3)) (q (w 0x35c0178af701e7 0x27bc56d80590a92 0xf436f808501c2 0x16f4056800700f6) (w 0xf7403b84db0b76 0x166044800f00f2 0x462042c0f30d41 0x362206bc07700b2)))) (q (q (q (w 0xf45f686dd00ae 0x2aa40b3801a80af 0x3742a78ae509f6 0x21406b80570072) (w 0x2b43a280e300be 0xf7404480590176 0x1dc00784db00f2 0x20e2007c74b0e9a)) (q (w 0x15e46588511752 0x1661e58c6d1979 0x22dc70f89991175 0x3e3a5800f0e8a) (w 0x199c6bc872f1c81 0x36a203bc4e30be2 0x1e240bc40799a76 0x2261e884f0810b))) (q (q (w 0x2022056c223040d 0xb4c42740bb8bea 0x56c0dd40d790ca 0x5840da40dd8d5e) (w 0x22ac4cc88a681c3 0x3e3a6800e81c7 0x2b22079c685183d 0x166339867700b2)) (q (w 0x22f2082cad311c9 0x22dc00785a5173e 0x217c6898846821b 0x20c117802e821f) (w 0x2da208cc2ad1926 0xcec38a877909ae 0x271c4ea81ed0522 0x32f40b786e70bca))))) (q (q (q (q (w 0xa0402e829e825b 0x51c53c414f85ba 0x586337860682bf 0x28a0b2c1350715) (w 0x5ae1fe81678012 0x28c0be81a303c9 0x16e20bcc00d02e3 0x9dc1808185936a)) (q (w 0xec01b816a8383 0xfc40bc416b8376 0x2aac04b81a7007a 0x79c357815b02d6) (w 0x70618080190382 0x7164a58dad005d 0x10bc216814908de 0x73e18080190eee))) (q (q (w 0x9b40f3897f0749 0x6ea0ebc03b006e 0x75c0f383a50586 0x2a142ac88c483b3) (w 0x79c12c81ba83e7 0x26d42dc82770e1a 0x7040be842b08ee 0x26d42dc86350986)) (q (w 0x2c41808019012e 0x130c0e0842a83eb 0x26d20e0c0190c6a 0x8c605882158602) (w 0x8c41eb81c10b71 0x5f405881f5001a 0x1abc0ad81d91296 0x6413b86351a4e)))) (q (q (q (w 0x2c40c280b30602 0x2a1439541858602 0x2a1450941c19176 0x2a141f141f59176) (w 0x1d2c00782319176 0x61428e85170e8a 0xcb42a981c0830b 0x14c4da82ad1382)) (q (w 0xf5c23a800d00aa 0x646a885170a3a 0x2c40c286310602 0x8ce25c842a80a7) (w 0x734311423b87ea 0x2f341d283f3047b 0xf404a8135001a 0x354405982b303ae))) (q (q (w 0x61431883010032 0x13840e040b38162 0x345e683f31b5e 0x9b40f341c1812a) (w 0x14c11d424f8352 0x13140c286310032 0x18c412780b1007a 0x14e00c8301030a)) (q (w 0xcb41ab81c11295 0x354402980390166 0x147428b81850c62 0xba029c3010032) (w 0x11bc059c94b0456 0xfcc03e842f085a 0x4d40a3800d0eee 0x646a88053012a)))))) (q (q (q (q (q (w 0x28a0c2c6310602 0x1d424b83b71306 0xfd40e7842f0102 0x18c41278185007a) (w 0x61602983010032 0x252c017827103b1 0x2d4a0e0cab307ae 0xfc401e80a304da)) (q (w 0x5c455981c1085a 0x6403a807d015e 0x5c60c280530602 0x79c0be81a702d5) (w 0xc0400c826d0d5e 0x5ae02981cf030a 0x25c0dd83a303cd 0xf41f88179000e))) (q (q (w 0x5c43bb81cf02d6 0x61402983010032 0x258439881f482d7 0x11c42398c2b064a) (w 0xee4017878b0982 0x10b40c082a91986 0x4d455981c10496 0x6401c8ca3025e)) (q (w 0x1f467f81850132 0xc040b581470eee 0x2c698409980a6 0xe40a38cff0132) (w 0x614029801902d6 0x5f41ab8dd08133 0x10a44db85de825f 0x2a144cc416b8982)))) (q (q (q (w 0x13c20b8c8cd11a2 0x26dc615889d1b62 0x5e600583c51382 0x69e6d881f309dd) (w 0x30ac0e0c171113a 0x5e42148d3b08e2 0x18d4005812f02d6 0x5ae09a80b3026e)) (q (w 0x30ac0e083570e61 0x1304238847308ce 0x5ac55983d70852 0x4d4059805b0c6a) (w 0xe940ed8dd082d7 0x177c61581c106ae 0x13ba0bcc135026e 0x17e2ab805f1b62))) (q (q (w 0x17c05f896f0b35 0x1d342dc405f913a 0x5e402f8593017f 0x5ac20983fd0772) (w 0x16c03e80b3005a 0x4d40a381370eee 0x6401c8037012a 0x18d40c280530602)) (q (w 0x5a02fc0991b76 0x26d41184017801e 0x17c654814b015e 0x18d402983010032) (w 0x61404c8637002e 0x139c23a84c480bf 0x2560408d870a12 0x17e029830100be))))) (q (q (q (q (w 0x25602983010129 0x1ddc4f0814b0461 0x5c31a80530602 0x2540c280990c6e) (w 0x18d40e0416b80be 0x18dc0e7c01702f3 0x16c04a81850132 0xfc455141d982d6)) (q (w 0xbc1d283d719e6 0x2b84559818103b6 0x2fa0f9c357025e 0x7cc0ec8635030a) (w 0x2540b5807d015e 0x14c04c805f012e 0x3942029c0190602 0x1cc202fc30100fa))) (q (q (w 0x18d425c8a3d08e2 0x2561eb842d0852 0x25401781811ba1 0x4bc0068357135a) (w 0x30c03a808100be 0x25600c830100a6 0xef404cc3bb0e31 0x20402f812f001a)) (q (w 0x6418080c300ea 0x171204ac09500a6 0xf2057c5c1001e 0x2ba05fc17d0342) (w 0x7dc0a38019135a 0x2a14455416b80a6 0x5c0b881a70ba2 0x125431a86310c6e)))) (q (q (q (w 0x16c4d685a502d6 0x6418080c30102 0x25402981f7027a 0x5c631a823082d7) (w 0x10bc0ad83f10019 0x9dc25f81e70d5e 0x8c40c2c3010032 0x1d404089ad02e2)) (q (w 0x14c00c83010186 0x9c435741a1812a 0x12e401781d98302 0x6431883f5085e) (w 0x36bc01741f380be 0x60448f83f1076e 0x79c357815b001a 0x26fc00b807500be))) (q (q (w 0x6418080c30102 0x18f20fac1f300a6 0xf1423a854d135e 0xbc25c843d0862) (w 0x5c0c281f504e2 0x17c0d0800f137e 0x30c03a808100b6 0x25400c830100a6)) (q (w 0x328a0c2c1f302d6 0x26fc00b854d1a7a 0xbc26182308343 0x2f6c651824b0302) (w 0xeec1dc81a1007a 0x51c05f800d07e6 0x20404a816b030a 0x30c03a89ad00be))))))) (q (q (q (q (q (q (w 0x14c0fb80190602 0xeec1dc81a102e2 0x17c4d6800d07e6 0x61405f80950102) (w 0x1d40b581f7028e 0x14c00c83010186 0x11bc116802e82d7 0x686651842d166e)) (q (w 0x93c01e417182e2 0x51c00c83010c62 0x7ce0c2805303ee 0x5c44df80170341) (w 0x2540c2816b03e6 0x30c4d6805f0102 0x17e02983010032 0x10ac04ac3d70019))) (q (q (w 0x10aa0b5c0190986 0x247c1eb854d08e2 0x5c0b58079001a 0x2bc28b851f0032) (w 0x18d40b541718a3a 0x2e40e281710382 0x2fc02f85170a3a 0xba0b8c0190602)) (q (w 0xc0400c822d02d6 0x145c28e81c102d7 0x6418080bf00be 0x17c28b851d02f2) (w 0x75c15486ae817f 0x6418080bd04da 0x2fc00b803d00a6 0x2fe02f851f02e2)))) (q (q (q (w 0x5c60e0800f0b71 0x130c38684770855 0x73c0f38d2502e2 0x1d401e81c504da) (w 0x147c1808019017e 0x2fe02f85170a3a 0xc0400c80dd03cd 0x5e613b817081bb)) (q (w 0xaa40c2c3791461 0x73c0bc86af01ba 0x17c28b851d0a3e 0xc040a380bd006e) (w 0x29e20d0c0530032 0x14c180807d0292 0x258c1c782ac8383 0x29e40e7817901ba))) (q (q (w 0x147428f80530602 0x2fc01d805f0a2e 0x1d720f9c1c10342 0x1abc0ad898f02d6) (w 0x73c0bc81e701ba 0x147c02983010032 0x2fc01d85170a3a 0x7cc03a81c10342)) (q (w 0x6140dd40bf80be 0x262445940dd839a 0x5c413b8d270316 0x147418080bf07ce) (w 0x29e205fc05f0a2e 0x16c02983010742 0xfc41194171817e 0xab20bcc3d7007a))))) (q (q (q (q (w 0xc0405f805b02e2 0x11c42398730817f 0x3740bc417186ae 0x1d405c86e903ae) (w 0x79c05f835700be 0xbc0be83010032 0x26d40e086af0302 0x10aa06ec0bf0602)) (q (w 0x5c41eb8a050132 0x85403a812f001a 0x6406e8271005e 0x2fc0e0805f0a2e) (w 0x2b840e9895c8133 0x1e8c2ab84ee81bb 0xe2c44e80a11b62 0xe9402d83570e8a))) (q (q (w 0xc040728e7903b6 0x4bc05c802d06ae 0x108408240a180ea 0x241c2218bbc820b) (w 0x76c1d28373020a 0xe4376802d02d2 0x61600b874515f6 0x77c07383990275)) (q (w 0x1d142df81851346 0xc0406e81bb0142 0x3405c801706ae 0x35e2050c075025e) (w 0x2bec0b481050bee 0x94c1b8837d03be 0x2f6c1d2825704b6 0x4bc00680a104da)))) (q (q (q (w 0xd5c18080750172 0x5e18089b5002e 0x4bc05987a70ff1 0x1d405c818106da) (w 0x26400b81c5005e 0x6405f83570ea6 0x147428f80530602 0x5e0e0805f0a2e)) (q (w 0x26600b863103b1 0x341f983d70855 0x35440b8821500ea 0x5c18080190c62) (w 0x2860e08099005e 0x35bc6ff86f7116d 0x354435789a304be 0x5c18080190c62))) (q (q (w 0x1d72059c0a10132 0xaa40e683a506fe 0x2adc31186a30166 0x93c28f85f302f2) (w 0x147403c80a10602 0x10ac23984a70a2e 0xbc00c80170c62 0x17c05c81c10132)) (q (w 0x14c006817902be 0x643188d51049e 0x26401780170602 0xfcc006405f8382) (w 0x18c46a8809500be 0xbc00b83010032 0xab202fc1c10132 0xe84180805f00ea)))))) (q (q (q (q (q (w 0xc0402f807514f2 0x11dc386405f80a6 0x1e6261823b0d9e 0x1d40b583f30dd1) (w 0x1e401e8147017a 0x17c13b8db70d5e 0x93c6a88099005e 0x14c0e080170c62)) (q (w 0x61a00bc3010032 0x660f381e504e2 0x1142029c137015d 0x18bc512405f97ba) (w 0x22aa04ac5f100f3 0x2a1446288d10ab2 0x2862af81408133 0xba059c68119b5))) (q (q (w 0x13dc19240b99c1a 0x2fe1e88898817b 0x39e62180dd89e2 0x2272082caf910f5) (w 0x22f400781419b62 0x340d2830c82bf 0x5ae38b84e109c6 0x5c6404804d0ff5)) (q (w 0x1c52021c0430bf9 0x10c037829317ea 0x118c4e487690f22 0x1c9c276821f01f6) (w 0x22b2021c4d1188a 0x1be02d808109de 0x5e6456856d11e1 0xa601481fb1af1)))) (q (q (q (w 0x1cc20c2cb5f12e9 0x64c69041a1920e 0x89427641bb85aa 0x3ec10f87c88383) (w 0x305a0e7c29f0536 0x19c444a41d782e6 0x7ce33f8a7283b3 0x7d618683bb0c45)) (q (w 0x7de1a686c7193d 0x140c28384770dc9 0x8c61e88816842b 0x1cea119c4770a05) (w 0x1e3a11dc737048e 0x4634829b01f6 0x3624273424782de 0x94e0ad81b48497))) (q (q (w 0x95e43d828310c9 0x22ba12cc22104f1 0x17c45e0425b801e 0x9b61fa8ade84d3) (w 0x9ce4568563118d 0x9a60d5862b04d1 0x1992033c0ff00cd 0x17c4348870d08ce)) (q (w 0x14a428642898d8a 0x137c26e800c8527 0x22da166c17d0587 0x22ec45e887b0e92) (w 0x2bbc4a580b885b3 0x137455f430f85ea 0xaac03d817d001a 0x22ea18ac2f5055a))))) (q (q (q (q (w 0x33cc63b431d8e52 0x1ec26f850a8673 0x18ac13b81e08687 0xc54196831c868b) (w 0x1d3c29d43158cde 0x17cc26e818f0eaa 0xd5c155817d001a 0x11b423c8343062a)) (q (w 0xc5617a830f08ee 0xc7643782d71045 0x13bc433855910d1 0x25bc43d866106c6) (w 0x2bec45e873b06c2 0x248408643438282 0x194c03b800c8693 0x15344dc844d0cb6))) (q (q (w 0x5f448f872f0692 0xd5c17a82ab045e 0x242c1a140778ea6 0xd8c432434380b6) (w 0xd3e39d834990f6 0xbd403b83430559 0x1d1418a875506ae 0x27840268c5680ef)) (q (w 0x1de03b898118ee 0xd0e5c88ad30f99 0xdb641482d710e9 0x1baa1bdcafb1bb9) (w 0x26d21bec6210942 0xe162f985f502a2 0x1c641b0891f06f5 0x4d4654437b98ee)))) (q (q (q (w 0x312058c2f50162 0xbd40ee80b10a42 0xbd41cd82ab002e 0x28c401e40b186f6) (w 0x1c62062c1a903aa 0x75603b82f5070a 0xe9409483250685 0x13841558afb03b6)) (q (w 0x341bd801703aa 0x1f403a812f0162 0xbd41c287450eaa 0xc541ab874f00ee) (w 0x2a5c0fb83428163 0xeec57d86230352 0xdec058871902d6 0x1f403a812f001a))) (q (q (w 0x1dc1c28017062a 0xab43aa874505ea 0x2762058c2f506ae 0x1d4c05886950d2e) (w 0x1f3462e407780ee 0x1ce4058c8c7115a 0x22645ad88aa8253 0x75617a82ac825f)) (q (w 0x74e30f81d30c4d 0x8f20eec3730645 0x4a409741db83b6 0x133c0ed83a506c2) (w 0x5f4006871914be 0x5c2f882f502d2 0xbd4155814700ea 0x1a8c36b86db007a)))))))) (q (q (q (q (q (q (q (w 0x75418a80770cde 0x37606e88aa8253 0x13c42048563111d 0x21e2097c14101ba) (w 0x229c44f81db8daa 0x50406e80b1025e 0xf40ac837306fe 0x6a40d2800d018a)) (q (w 0x19bc094861f0c4e 0x5c03b8b170be2 0x75403a805b062a 0x1b640e982aa8163) (w 0x2c62f882f50162 0x2c605883bb1241 0x1d405884350019 0x148a03ac2f503aa))) (q (q (w 0x8bc0c140b1831e 0x20a43538820818b 0x32c36d825c81bb 0x1ce2094c03d035e) (w 0xca2097c6bf06ca 0x1b4c0a641598406 0x63e13d8b92829b 0x231a0eaca4b112d)) (q (w 0x11b4227422f8ab2 0x19aa11ec6670cda 0x67212ec667093a 0x2fba1a1c5e30bd2) (w 0x180c0a782a301fe 0xd9603582dd18d2 0x13c44cd871300cd 0x1ac16e868306ca)))) (q (q (q (w 0x2c2fa830c80cf 0x746c28a30861b 0xbac00c8379068a 0xd960d5862b04ee) (w 0xd921bdc2f11b3d 0xfcc310893d0016 0x18ac0d585f30c46 0xb946958c768017)) (q (w 0x6ac31585f30016 0xce41fa801c8017 0x2f3431280971b6e 0x31dc09a8d2b127a) (w 0x6ac31582e51302 0x10545d3870c86cb 0xf41378b75027e 0x6ac31586251b1a))) (q (q (w 0x6240c381e4827f 0x25c09f8591003a 0x24f45e685f50c4a 0x295c58081351a56) (w 0xbac04bc1ab0c56 0xf2005c00b06ca 0xab209fc49f026e 0xb9c15641899216)) (q (w 0x2bd42e741e580fa 0xbec73e426f8ba2 0x8c6118881885f7 0xc8a1b2cbc904f1) (w 0x8861d283650442 0x11521b2c39f0e19 0x1ed43f180350b5e 0x7da1bfc48703de))))) (q (q (q (q (w 0x311c194804f0206 0x26c006404f869a 0xd3626b87788137 0xf21c4c6611159) (w 0x8bc456438d949a 0x232c33888cc845f 0xe4e36e8bbe871f 0x251a03cc71700f1)) (q (w 0x1bac31c8037179a 0x2f2c02f4397893a 0x23d202fc3971582 0x2ba445b439785fa) (w 0xe6644688b1116a 0xb40c0894b1ae9 0xd261a487388737 0xe8e45d8e1f0e55))) (q (q (w 0x234c47881790e4d 0x1d3c19683a2874f 0xece5ce88b48757 0xede3ab88b706c6) (w 0x220c4438c511331 0x44c3a78865076e 0x1344c08757001e 0xe6c00383ab18e2)) (q (w 0x37fc00783a7137e 0x1363ac874f0eae 0xe6e007844100bd 0x5ac6a8800d0a9a) (w 0x176428d85db003a 0x26fc4ad862f0eae 0xe5c006416b85fa 0x1d3c69c80b0872f)))) (q (q (q (w 0x13840b58bcd12b6 0x26fc026890b072e 0x18bc48583970736 0x2c602689bf0eae) (w 0xe6c0158087072d 0x1d5c317800f00be 0x37ac1cb405f937e 0x17c0588551096e)) (q (w 0x3544006405f809a 0x3014291841907e6 0x2f340b5805f13da 0x1d5c4ad82fd009a) (w 0x1364df862f001e 0x22ec43d8333109d 0x134089805f8746 0x1363ac874f001e))) (q (q (w 0x61a02fc75900bd 0x21e5e289bb0452 0x1d6400783991c2d 0x134182874f0eae) (w 0xc1c61c404d937e 0xc0c61c40b18a32 0x18bc17980868227 0x5ae65e88e4810f)) (q (w 0x620c3c93d0c49 0x19ec39b4019861a 0x342d28c4e85e7 0x22d445b8cbf13ea) (w 0x9ec15c836310f6 0x1e52182cd8910ca 0x213c182886505a2 0xe7c103800f117a)))))) (q (q (q (q (q (w 0x62c3ab824f04e2 0x741818019034a 0x44c31785150162 0x32f445a42d1809a) (w 0x7a40b4874f1176 0x2c400e830305a2 0x18bc02681130a2a 0x18bc18180190356)) (q (w 0x2c40898515003a 0x28e45e64019809a 0xdf40e682aa85a3 0x736007839f05a2) (w 0xbc0cc84cb1771 0x362426d808309fe 0x153474b81d28333 0xe6c0cc8c230762))) (q (q (w 0x362426d800f001a 0x66651c82d10302 0xaa461183c50c15 0x5a40c08d890332) (w 0x1a6412781cd03d2 0x1d5c17e8d511bfe 0x1454288801d0032 0x1d3c31780b10226)) (q (w 0xd541d24019809a 0x157402181a68227 0x229c46088e9119a 0xc401986c08333) (w 0x2ab463e86648067 0x20412641a7965e 0x74e00f87b2839b 0x58e16481631931)))) (q (q (q (w 0x9361b48a8f0e79 0x161403d822303ed 0x26ca03dc1110b2a 0x177a088c03d0db2) (w 0x4420fbc14b0a3a 0x5e44694111949e 0x2ac455e800c8447 0x42c0808158849f)) (q (w 0x42e65b88ae8203 0xf32089c2f50225 0x28a17ec4d10ac2 0x1c04e40a3800e) (w 0x1e00380e4813b 0x39204fc009013d 0xfc00640098012 0x15602a800c807f))) (q (q (w 0x32028c0510019 0x36c006407380e6 0x3606a800c81b7 0x92a06ac6d71411) (w 0xb0c38c40e589b6 0x17cc2fa8ab28497 0x1c440338bf6860b 0x1212186c761060f)) (q (w 0xa7a1aac70f0e26 0x310a1bec28100ca 0x3ec27a40438086 0x4742e84397982e) (w 0x7cc441439b8b56 0xe9e6138e2c8747 0xeae341817316b5 0x2f62120c5850481))))) (q (q (q (q (w 0x1f921dbc16f06aa 0x4d404e43b98b86 0x6c41628953013b 0xe8450f413585d2) (w 0x2c428c8be9003e 0x1ca21ddc2e9100a 0x178c38a89730522 0x305c07d8c428523)) (q (w 0x1c343ad8b7a8783 0x4921e5c62b04ee 0x4a1e6c2d304f6 0x117c27a840b00d6) (w 0x2ce43b689c908ca 0x27140ba817702de 0xf4e1e8870f0c12 0x30fa1ebcd2b0589))) (q (q (w 0x182a1efc9910d7a 0xf864e480b302ee 0xd121f1cc111175 0x158c02143eb82fa) (w 0x18ac0d586248087 0xfc42f9859887e3 0xfe63158c6304ee 0x10e21fdc1750471)) (q (w 0x15a454943fd96d6 0x101e15b8714880b 0x2a22204c2e717cd 0x2e84431440f8e66) (w 0x14462c8c968827 0x14638c88091902 0x22e055808b0391 0x2ae0388001139d)))) (q (q (q (w 0x249a0e4c2f7155d 0x126c01e441581be 0x1054275854f0aa6 0x234c5b08900882b) (w 0xcac45e441790d2 0x752195c8b50e8e 0x1f9405d41d58ab2 0xab220fc5f50be6)) (q (w 0x2bc15344218fca 0x74a153c03b006e 0xdc2e341d385fe 0xe0419142ff8076) (w 0x19ac24e844e8703 0x24640ac44238cce 0x1a212c24f0406 0x4d402844278262))) (q (q (w 0x338c1ac442d85d2 0x22ec6ff82f90e4e 0x10b474c44318e9e 0x22f457d86d110f6) (w 0x142216ce9b0be2 0x10b4351862119fa 0x17c417c87210a3e 0x1463a785b90862)) (q (w 0x1d64028862d0fdd 0x6cc6fa82c680a3 0x85c5fa8014885b 0x5d416d87c9147e) (w 0x18e0318a868863 0xaf20e4c5170391 0x6ac69b443d831a 0x248a228c631089f))))))) (q (q (q (q (q (q (w 0xb54422445581be 0x2af43f2445b90ea 0x13b40368bee88cf 0x3094279446996c6) (w 0x116648a845908c6 0x11be456804311e1 0x1d5c3918d991439 0x33a239c7591152)) (q (w 0x255c46044758062 0xccc689867f119a 0x27ca23bc00f0e96 0x11ee29884d702a6) (w 0x38fa23bc74d08ed 0x11ec647447f9766 0xccc3958d1304fa 0x268423a80a888f7))) (q (q (w 0x1c5406781211c7e 0x344c13e84e900ca 0x158c66883330e56 0x1e443da80ab0836) (w 0x2f643b4877d0f32 0x344c232827d16fa 0xa84199872b01fa 0x344c60886410666)) (q (w 0x2fd447b40a984fa 0x119438a80a900ba 0xa8439580fd1a26 0x1da202ec27d0666) (w 0x344c232879116fa 0x22e2054c3330e56 0x114054807105ba 0x2904467805d09d2)))) (q (q (q (w 0xccc150872b01fa 0x26c01e404584fa 0x15a423d877880bb 0x874199872b08ca) (w 0x11fa038c0451a26 0x12c06780310242 0x1e6413e89d50836 0x11943be87b50ed2)) (q (w 0x344c10e83330e56 0xd9c0674031808a 0x40a98311062e 0x17fc38a80710062) (w 0x87413e87690f32 0xccc3958465008a 0x15cc5d640319a26 0xccc39588c30062))) (q (q (w 0x11623b88bd0063 0x11340498e450e3d 0x2e8c131404b8bee 0x17c4648862680e3) (w 0x2a61ec85028127 0x378a055c5a71b21 0x60428940cf86ae 0x345a090c0811a2e)) (q (w 0x1b3c19c421d859a 0x48610e81208543 0x7d2166c00d005d 0x15d458541f58e2e) (w 0x7a40d28d84862f 0x22ea0f3c39f03ce 0x22740a080990bfa 0x22dc33f810a8667))))) (q (q (q (q (w 0x344221802e8217 0x34610181fb01b6 0x260469583050559 0xc160d58c7705ca) (w 0xe7e44e85591161 0x11663cb84d108b1 0x14dc1d489c70871 0x8c07d80f109e6)) (q (w 0x134447c87a508b2 0x32dc622821f0ac6 0x30f2011c5ad0b5e 0x11965558459927a) (w 0x11d664f8d0b188d 0x11de2bf80171069 0x15223dccbd10d9 0x4dc0b385130146))) (q (q (w 0x2044fc81c906a6 0x15f42ef40a38296 0x9241d241c98982 0x21ec23fc3710646) (w 0xd046a087288903 0x22f45628481065a 0x1d6c0a585a510ca 0xbdc2d985b7007a)) (q (w 0xdc410083228903 0x23c456288870682 0x1d6c240810d0eaa 0x16942d985b7007a) (w 0x3c408f410d90ca 0x30da08fc3110632 0xa0c188c363024a 0x11fc11a852b10f6)))) (q (q (q (w 0x172445e82f71296 0x11dc0a5851d0392 0x30da11ac10d10ca 0xa0c45e8c0106c6) (w 0x115423fc87b0a56 0x267222ac94b022e 0x112c552804b0a82 0xf4393866f1822)) (q (w 0x177c45d871f0aae 0x1d5422a803d097a 0x11dc43285c90392 0x52c086851d046a) (w 0x22f412b81248097 0x219423b804b08fe 0x331c45d404b8b92 0x1d6c44e88af116e))) (q (q (w 0x4364a589f90096 0x332c07880231775 0x1cac45788b71b2a 0x22ec011c727113a) (w 0x22f2078c309117a 0x3c416c40238046 0x219414685570b1a 0x1d5408684530096)) (q (w 0x1cec13940f18eb6 0x22ec1d2802306c2 0xa3416c83090682 0xbfc13c80a305ee) (w 0x1d6c07881f70b4a 0x43401684530982 0x5c0a5804b0eaa 0x1684569402390ca)))))) (q (q (q (q (q (w 0xf74284850d0e2e 0x26d44ec8c79117a 0x20474589f9055e 0x1d72025c2f70a2e) (w 0x2b1443d40a38e36 0x43657d88bd01e3 0x1be469822f00dd 0x1bc39d8d0b0e11)) (q (w 0x28c0868bd1136a 0x1be57d82f70282 0x11e42358e8f15a5 0xf74284850d0e2e) (w 0x3a2c02589d9117a 0x5c03785170102 0x12e0118afb10ca 0x12c1a989f900dd))) (q (q (w 0x12e0118865002e 0x1be5628e6b110d 0x2584037872b11e1 0x1c5c2ab847908d6) (w 0x252c1ee85090a1a 0x27e415789b5065a 0xbdc28b80811d16 0x28ec0c2406f90ca)) (q (w 0x10c45f40a38476 0xdac45d80a31142 0x1d4c57d80990e76 0x1d4c23740a3814a) (w 0x12c03780a3118e 0x8c43280a515f6 0x1be277889c8097 0xbdc037805b1369)))) (q (q (q (w 0xc8c0f5865080df 0xd8443d84d30fd2 0x2e745a2889d0ed6 0x4946008c090d4e) (w 0x1c3c38988b1116e 0x1e7c4fa40a38a56 0x19bc45b88b10d4e 0x28c03785570e62)) (q (w 0x8c1ab8865117a 0x22d423b804b0ea6 0xd5c50681a080df 0x5fc4888e468147) (w 0x47a086cbd103f6 0x1dec333879903d6 0x37e44bb86a3070a 0x21ec1b189011642))) (q (q (w 0xbdc47081251802 0x22743a983570a56 0x155c397891b021a 0x22f41ab806f0146) (w 0x1be23b88650096 0x13544d880910879 0x1e4c41a88bb0bfa 0x4945af878511f2)) (q (w 0x2384048c8b11802 0x1542086c89d1c3e 0x2b1418985a50192 0x155c628828306c6) (w 0x2441418886830b 0x11140c2889d0e56 0x434196894b0682 0xd0439588868123))))) (q (q (q (q (w 0x387c561410d865a 0x29445e806f0122 0x219423b801705ee 0x27e2011c04b0046) (w 0x12c01180e506a6 0x1c543958e668047 0x12c141810c8097 0x25842ab84cf065a)) (q (w 0x1c5c1578e8b08d6 0xf74284850d13a6 0x145c4da89f91296 0xcca025c08105ee) (w 0x3cc6ca406f8506 0x13bc6228c9d01f6 0x22ec44e88af1162 0x3c04c8141051a))) (q (q (w 0x26612482588123 0x3c0cc806f0121 0x12c052874d0e96 0x8c3a288650046) (w 0xc6410886468047 0x11c3da871514aa 0x123c58880350092 0xd8c5908c01024a)) (q (w 0xd61418901158a 0x11e31885f10221 0x126336849b0479 0x12e164809d0589) (w 0x1cda037c34103b9 0x100441f40918d46 0x7e4017409d9076 0x43626d841481cb)))) (q (q (q (w 0x13aa088c0ff16d1 0x5f436541418696 0xbac67989a4830b 0x17e433541998076) (w 0x21c307801c8393 0x17c436c866c810f 0x8463f2850683f3 0x2bea117c15b0095)) (q (w 0x2ba11ac5a50aa2 0x21a057c03b006e 0x38da03cc0791bb2 0x1ac447c408780a2) (w 0x1600287d684b3 0x9ce1fa84bf085d 0x22dc2dc81f304b5 0x39fc16442799176))) (q (q (w 0xc0472842d985e2 0xbfe4e888cc85e3 0x113a16dc2db13fd 0x1dc398431385d6) (w 0x1fc178407786ae 0x34fc1638e9880ff 0xe7422289e710f6 0x9046eb835b0722)) (q (w 0x16144f2866f0e62 0x22c43558a6d115e 0x22f4459888d0eaa 0x9063a28753116e) (w 0x16140d080d90219 0xc3c1ca8474821b 0x241c34a8aef0106 0xe5403d89b4858f))))))))) (q (q (q (q (q (q (q (q (w 0x16540fd86a9009e 0xd5c08682c71bae 0x1ee33f88cc809f 0x2aca086c5571445) (w 0x1e3447c42c79ace 0x56c02881f485e3 0xaac38c854302fa 0x3c3ab82f90be2)) (q (w 0x338c45a41f5937e 0x2d6c44e431985f2 0x18b4155888d02d2 0x22cc17c831903ea) (w 0x3c45e88b70802 0x2a2417c8ce283eb 0x1ccc57d8019116a 0xc6645b84011166))) (q (q (w 0xcce17c841f0e31 0x136c1998ba9109d 0x20d418c887b0da2 0x1ccc57d88b50032) (w 0x6645b84011166 0xc6645984010fe9 0x21ea199c4db1242 0xccc57d435b881e)) (q (w 0x298c0fa43338e66 0x22dc3a38afb0cfe 0x1b44018887a83eb 0x213c3a38afb117a) (w 0x22f4199875703ea 0x1d5c00c40318e8e 0x6600788bd0062 0x6600c874715f5)))) (q (q (q (w 0x3820adc15b036d 0xf5430440e184a2 0x26fc04a804c836f 0x25606d8324809b) (w 0x136368804d010d 0x22da043cce918f9 0x242c0dc41f583e6 0xd3a0dcc9030682)) (q (w 0x213a128c8bd0b4e 0x1cec1b082510372 0x22f427288af0b4e 0x21920dcc8fb1162) (w 0x1b4443d8019158a 0x6e627288bd0372 0x21ec0dc84e508e5 0xc6618c88bc84a3))) (q (q (w 0xcce458856d1445 0x106406d81e70649 0x2994351861f07e6 0x11c39083730e6e) (w 0x18dc18183330be2 0x22bc2d381b9051a 0x22f427282510da2 0x187a023c3191162)) (q (w 0x6e62f880918122 0x188411e82010369 0xfcc39b8a650d46 0xd6c36881b907ea) (w 0x1d5c19980510be2 0x11c45e84e50032 0x2b12023c9bf0c5a 0x21ba028c8bd0032))))) (q (q (q (q (w 0x1d5c0288861125e 0x21ec02388b10ada 0x752028c4e50da2 0x22bc023875703e6) (w 0x332023c8b100a2 0x16e2028c04101de 0x5c44b640cd8e46 0xba439d813506c2)) (q (w 0x12942538d1e8373 0x22bc2df844907ee 0x17c40d885431cfe 0x2d744b68bd3085a) (w 0x1cec39b83610d46 0x6445888bd0372 0x13944df804705d2 0x18bc1c883048373))) (q (q (w 0x11c4df81b918ee 0x7566358e808373 0x10b473f83f70121 0x148c544887b163e) (w 0xbbc16281b10e42 0x6e42b6801903aa 0x11c27288b1117a 0x244026810a8123)) (q (w 0x13602384e5117a 0x15b402685f11445 0x34b4539404d9162 0x22bc38c8055077e) (w 0x18640d889850da2 0x38dc177868f0c2e 0x15b445e81b903aa 0x13402384e51162)))) (q (q (q (w 0x7541b78e36809b 0x15b445e80470372 0x1d5c066804d1162 0x283457140478e8e) (w 0x2460ba818e809b 0x3b2023c759008d 0x63c40d40cd824a 0x54405d40ed82ea)) (q (w 0x33e205dc5f50be6 0x1ac410410b97ba 0x1c1c1d2418f90aa 0xdbc3ad82208373) (w 0x7560a582e70682 0x1cac5c1845f1b29 0x79e51d85cf0e4e 0x8f61cd8b5f0f95))) (q (q (w 0x39a2108c2c30421 0xb0c281850707ba 0x1fdc24e8d2484a3 0xae2162c66b0cce) (w 0x1ca2142ccf7050a 0xba63038297852e 0xbbe2f183df074d 0xc6616189690421)) (q (w 0x3a9a117c2af045e 0x33cc1d2814d0256 0x121c3ba412b85c6 0x192c32685ef08ae) (w 0x10fc4eb82cc829b 0x8040fd80d1007a 0x26a46248a2681a3 0x1adc2f583df164e)))))) (q (q (q (q (q (w 0xcce13d8c00859b 0x8421c2c2ed0859 0x942108c2c30152 0x36e2054c2c30152) (w 0x5d44e4814f17ea 0x2dfc1d3425196fa 0x2e24545839d9a32 0x19f419a8728877f)) (q (w 0xab417a81828803 0x2a2207c3410562 0x2d046d540a98a2e 0x5bc031840b00ce) (w 0x253c675817502ee 0x18e1e885e30962 0x173220acc6f023d 0xdd4537441995e6))) (q (q (w 0x16ac0198736883f 0xbcc2d488f88067 0xc8c0fd8594885f 0xf52224c731087b) (w 0x180427843d5844a 0x4588444f8e1e 0x64bb8283006a 0xd61ae81e50171)) (q (w 0x194205ccce71505 0x5560cd81550006 0x2ca1aec5f91a05 0x2fdc16d829b01f6) (w 0x11c44e429b82ea 0x115e3a788bb08ab 0x17dc32c800d0651 0x11be54c802e88bf)))) (q (q (q (w 0x1c0a08cc34b0231 0x2c403c44738bf2 0x11d628885de80f3 0xb0c38c85f11251) (w 0x2e5223bc3750e9e 0xe440ac447f8dfa 0x2bec29c439188ee 0x124219849108ea)) (q (w 0x2af419080c91286 0x40445784cf0bf2 0xe442138191020e 0x11fc2e1837509b6) (w 0x109c01584230e9e 0xc842e185f909b6 0x12623b8391157a 0x12d412585f11271))) (q (q (w 0x8ca064c74f0092 0x197c38c410188f2 0x1fba024c0c90092 0x36c1c985f11542) (w 0x2af402487190192 0x299445e40498b86 0xb0c45d80310e8e 0x22743a787590092)) (q (w 0xc63a788bb008e 0x643ab832b0e6d 0xc43a788bb0eb2 0x7ba018c747117a) (w 0x574056404785e2 0x2b62fb8d6e8093 0x74a064c0311cbd 0x225a058c3bb0162))))) (q (q (q (q (w 0x1aec57940db83b2 0xc0c17c835a82bb 0xc44df8759100a 0x11544468747117a) (w 0x22c20e9c74f1176 0xc407841d98eb2 0x3220f7c01901e3 0x22ea064c7590e8e)) (q (w 0x1d6445e886503de 0x3243a380790e9e 0xc402f4079937e 0x22ea018c74f00f2) (w 0x663a787590032 0x17e19681691bc5 0x3c45e86a70de5 0x22ec33f81d30962))) (q (q (w 0x26fc49088b50e9e 0x1d5c45b845709b6 0x29ca007c7591162 0x22bc3a788bb1bfe) (w 0x3e0ec8757001e 0xc405881350495 0x115c00789bf0be2 0x219400c80f0801f)) (q (w 0x1992007c7bd001e 0x22e200cc66701a2 0x2fdc42a4031801e 0x1e6523864b107a) (w 0x72058c10b0c3d 0x18fa064c1e30602 0x3c29440f1801e 0x4d6007875c8217)))) (q (q (q (w 0x14820e9c00f0a49 0x3c29d41d9801e 0x3e007829283c7 0xfc44c183bd012d) (w 0x155445741ef8c56 0x92e2a888ae8467 0x1912149c54d115d 0x15c459f823b023a)) (q (w 0xbc6505899f0ae6 0xc20f7c93d03dd 0x1d2c45e40d781ae 0x34610180d085f3) (w 0x293a181c5f10ecd 0xbd40e243218be2 0x9b6367826c838b 0xc4a195c2e31d4d))) (q (q (w 0x18a413943138c62 0x1fe28b807e84e7 0xd21adccf30709 0xddc6a9403585ce) (w 0xe36176838c870b 0x3b1a1c8c62908c9 0x1c8c59e4393866a 0x88617682208777)) (q (w 0x3a7a169c2d30665 0x136c45743338dde 0xfc648f88ae877b 0x22ba211c445115d) (w 0x112c4574427889a 0x112e2bd88ae888b 0x22ba226c57d115d 0x16cc45744558b02))))))) (q (q (q (q (q (q (w 0x11962db88ae88af 0x22ba23ac589115d 0x161445744418882 0x11fe2a588ae88ef) (w 0x22ba06fc0df115d 0x34c45740d981b2 0x12062a288ae81a7 0x22ba241c58b115d)) (q (w 0x160c45744858b0e 0x111e22388ae890f 0x22ba14cc299115d 0x153c457448d9c36) (w 0x12462a988ae891f 0x2224ac52b0b7d 0x14ac00340098a56 0x125e295859c800f))) (q (q (w 0x39a00cc35d0031 0xdbc11040e789a2 0x91e13f82468443 0xf5a038c07104cd) (w 0x209a133c5f50362 0x9fe16e887b008a 0x1daa1ebc55913f9 0x1f6c3ef8763032a)) (q (w 0x2c0405d419587da 0x17d42f982e71cfe 0x12c02a82c885cf 0x291438e848e8593) (w 0x2b2c24843ed9696 0x2edc39c44998526 0xdc02481dc893b 0x7764bb88f8806f)))) (q (q (q (w 0x127e19484eb0091 0x1286004800702a1 0x5fc254c475005d 0xa4a255c107000e) (w 0x169c0f344af8866 0x12e6485849e896f 0x11a254c4830951 0x7ac6064047847e)) (q (w 0x9dc0648344847f 0xd1606f83248193 0x13062268455005d 0x131601882dd1035) (w 0x652264c0d90921 0x134c26a848b0b56 0x1aac30887151436 0x122e2118292832b))) (q (q (w 0x8645d18a5b00e1 0x16ac2d487350df2 0x1a0435984188433 0x97c37d86f90d06) (w 0x4f407c811b074a 0x12c410c8a0b133e 0x115c14940f986c2 0x13041f8813d888a)) (q (w 0x132e06c848e8833 0x1ca2267c4450cc9 0x15cc2b88913042e 0x279437d86b31332) (w 0x21430544d38962 0x277c1e787b90bd2 0x21610b891300e2 0xfc403984270921))))) (q (q (q (q (w 0x120c06c8159022a 0x1acc13140738292 0xf40658302822b 0x98e14b860a8197) (w 0x182c2f4821b0cc5 0x7f42e742978c0a 0x108c01741fd8e6e 0x1b6426743038cca)) (q (w 0x96439b43cf8be2 0x962267cccb151a 0x14b404a42598d66 0x109c2118191007a) (w 0x17c41ae8665088a 0x2f1c39c44d598ce 0x1f2226dcccb0e6e 0x37ca26ec56f0ad6))) (q (q (w 0x7ec72281910902 0xa4c09980ca8903 0xf3c2118d6f0922 0x17dc24683288197) (w 0x4cc12e84808267 0x109c2fb866489bf 0x138e1e5866489c3 0x1232273c3cb1411)) (q (w 0x13a606c84e11266 0x319c0c883450079 0x240a275c341079e 0x108c33540198032) (w 0x13de21a82c289e7 0x10862fc85f70841 0x7221ac4350fc9 0x77e0ef81e10c6a)))) (q (q (q (w 0x142a0f0c4450525 0x95445a44fb965e 0x1892219c433116e 0x103420e8df9035e) (w 0xa6410a803d0a16 0x109c32980d30206 0x10cc0d08697088a 0x1cc41de848f0526)) (q (w 0x40c27d40d388ee 0x40e23b83bd0342 0x40c0d7c3b3116d 0x1694149848f01a6) (w 0x34e4b28477077a 0x132424d81910179 0xef40d0869501b2 0xc9a05ec4770e62))) (q (q (w 0x1cea081c4911262 0x108c0d740d381a6 0x257c39d85a50526 0x25941de847701a6) (w 0xa6617f88ca81a7 0x174c07a811b122d 0x1cdc35986f101a6 0x169c46f868112a2)) (q (w 0x265c3e542ff9196 0x174c08d82ff02ea 0x1cdc069823b0de2 0x16544a885a7041a) (w 0x20f46eb855708ee 0xa34337806118a6 0x2452030c8cb11be 0x1bc42e984cf01ee)))))) (q (q (q (q (q (w 0x9ec340829d0e6e 0x165443685a7041a 0x375c635855708ee 0x18446588df0cde) (w 0x2e94604878081ef 0xa7419880b31516 0x3bc20d411b84fa 0x2e140b78b1b0f1a)) (q (w 0x2904604827d0236 0x1cc46eb832d1102 0x34c34086830cde 0x2202077c8cb11be) (w 0x11dc17f80f70236 0x237c34180ef0aae 0x3ba07bc7531196 0x3dc1c18a6d08ee))) (q (q (w 0x3be3aa87531196 0x12a07bc1b10095 0xb0c10e82ff8346 0xece029848e8663) (w 0xac2206c4230921 0x2c220dcabd0772 0x126206ac0d50dae 0xed463e441d8846)) (q (w 0xed6085800f0a0e 0xef424c83ed0a05 0x10ce2d388b087db 0x18740fc449b8e6e) (w 0xef41f6850689f7 0xfb420e850687db 0x232a1f6c597077a 0x107643e88691aba)))) (q (q (q (w 0x21a023c0471281 0x2ccc149408794a6 0x80472144fd877a 0x2cac56445058caa) (w 0x37c550450d90aa 0x108c24884e989d2 0x17dc22186648a23 0x144e59784988887)) (q (w 0x112228ac0d90649 0x1228cc73b06c2 0x2cc41ea84d902de 0x22d46e487151456) (w 0x3822002c8b716b2 0x104c43643d58f9a 0x11a209c86110de 0x2e743538cc5024e))) (q (q (w 0x253c06d404793ea 0x80c04a40db8c0e 0x136606c8158812b 0x2d22181c9070605) (w 0x119401e451b89a2 0x13e627c88b68a3f 0x66a290c3b7008d 0x17c4228415782ae)) (q (w 0x37c232848e8337 0x148e6008d9a88a3 0x149626885651465 0x146c294c6e71391) (w 0x1ad4304451b8a4a 0x232a295c28117de 0x2c74428452d8a42 0x10dc12a453190aa))))) (q (q (q (q (w 0x2ddc536443793a2 0x90c13e87ca8a6f 0x16a439c8195056e 0x18c4c385e30b56) (w 0xc0c1a88514856f 0x11d424543518052 0x145633b85288917 0x1c520cbc197080d)) (q (w 0x5cc30344079362 0x13bc0288bba82e7 0x179433c817280a3 0x13c414a8dce82e7) (w 0x2ce438a828117de 0x145437385e5076e 0xa5625487308503 0x702028c4d100a1))) (q (q (w 0x30cc38a41c18ad6 0x12a62f18d19076e 0x122c2478483005d 0x2f0c1d483fc89df) (w 0x70427685330476 0x169c268839b0912 0x243c227829e8383 0xea62928280853f)) (q (w 0x21ec45a8b4510c9 0x26e2278c8b707fb 0x16941b082931bca 0x22d428ac9f5173a) (w 0x16945d582928a4b 0xc42294cac51356 0x134444e4311974a 0x9542d284ae8a67)))) (q (q (q (w 0x14ee45a84af93ea 0x24c679813f03c1 0x6ac6ce8cc9070a 0x22941c48b9c827f) (w 0xa7410d833e8a7b 0xa76391806506fa 0x2241f0806517e9 0x49c0cb406587a2)) (q (w 0x2dbc30989591436 0x65e4298847035a 0x1f9a1f0ce351069 0x30344b780490492) (w 0xd841b188830d96 0x1d5443788cd01a6 0xcca024c2f506ae 0x2433783830a2a))) (q (q (w 0x1f945778dd700ee 0x165424f8037081e 0xd5c18f86cb030a 0x105c43e403785ea) (w 0x2c9423b84ae8493 0x92406985a70432 0x6f43aa803715a6 0x156c19240378092)) (q (w 0x19bc56483c5001e 0x2452007c3471bae 0x169c47c80a1165a 0x3c2ab847716be) (w 0x34c1b083631106 0x23341e686e705a6 0x237c42b8823112e 0xda007c75510de)))))))) (q (q (q (q (q (q (q (w 0xde1ab82f509ee 0x375c28180870a0d 0x2d8439a8a0a8093 0x155c23b849b0e0a) (w 0x12427840878eaa 0x1d5444680870216 0x3e01b80b5001e 0xd1c23b80bd09f9)) (q (w 0x27c09d8504806f 0x2cbc08484cd0762 0x6840808c7d064e 0xb0c10a85030a0e) (w 0x12d4014843d0892 0x1c1424a86a306c2 0x17c41a380370936 0xa63aa810b0482))) (q (q (w 0xef428185130a0d 0x1c1439a834e806f 0x11dc01b40498936 0x1d5408580290092) (w 0x21e1b180d2806f 0x27e43788cd1106 0x1c62007c037001d 0x112416181a108be)) (q (w 0x1a8c1b084b5087a 0x1d541a3849b0e0a 0x2f426581a0806f 0xd1c01b8477077a) (w 0x1413d8864806f 0x1c144278b610e6a 0x1d541ff84e50936 0x375c29288b6800b)))) (q (q (q (w 0xdc0028477077a 0x291c0b04005801e 0x16540b480771bae 0x14027831f0d96) (w 0x143aa8048800b 0x13dc2e1824e801f 0xde1ab82f50842 0xc42050cadb1c99)) (q (w 0x27c432887b010e 0x1d5401b80d71492 0x21ea007c00f000a 0x21e4328037810e) (w 0x1400787550492 0x13d40338bf2800b 0x224447f88511256 0x303a007c8cd103a))) (q (q (w 0x1324222865b0322 0x19e1a387310342 0x7ec138893509bd 0x120c23a8907005e) (w 0x13641f8409f868e 0x19e1a380670342 0xc4443e409f813e 0xc0a05ec8cd10d2)) (q (w 0x17c403b84831c1a 0x22cc03bc2f506ae 0x21ec74c86a30d56 0x268c25c89b48203) (w 0x113c38a413b86ae 0x24ac13d8161941e 0x35c434881d10a2 0x1cdc3cb825884e3))))) (q (q (q (q (w 0x169c1cd81c100a2 0x70626882710ab2 0x78424780df0079 0x22740e0809e8607) (w 0x190400287550612 0x22842688270864f 0xcce213823284e3 0x212443f86ab056d)) (q (w 0xedc0ce42b79106 0x219439a889d020a 0x1e143d6834f109e 0x3a645458c090d56) (w 0x2f445b887b174a 0x6f41938a490092 0x126002875501ae 0xe3c42886e70a59))) (q (q (w 0x9ba05ec8cd1196 0x283c54d821b09ba 0x215413d824d1816 0x1c8c4fa886d1042) (w 0x1ae45b3410581ae 0x283c54d87370436 0x9340358c0b011e 0x237c42b882304f6)) (q (w 0x23e06b810510de 0x93633886e70a41 0x1ac38a82d31625 0x215c41185e504f6) (w 0x9be06b886f11be 0x9bc427824d1169 0x2f404785ab0b52 0x1d5406b8309113a)))) (q (q (q (w 0x229a047c049000a 0xff413740bd8a7a 0x9242d585a9017a 0x14024808f15a6) (w 0x1c1404f40498eaa 0x26d4485890306c2 0xbd43aa80050276 0x23e1a780058092)) (q (w 0x2c8414183630829 0x65205ecb3b1a42 0x2cec451413b82ae 0x402137c86310f2) (w 0x1402487550866 0xff2024c8b7011e 0x1645b8049000a 0x5d45a6822514b1))) (q (q (w 0x133c41a87d3109e 0xa41ff88b110ca 0x13941a385190cde 0xa63aa804f000a) (w 0x22da024c47700cd 0x1d9414d40298052 0x9ec0a7808f8f02 0x206431984cf06d6)) (q (w 0x9c4431884d1066 0x254411d873b0382 0x242c2074101901e 0x229a112c9030d52) (w 0xd8411281c10202 0x19041848a650e76 0x40600287550052 0x207442880911071)))))) (q (q (q (q (q (w 0x133a0e0c8691142 0x53c0928c09011e 0x20cc40c863304f6 0x2fba047ccab109a) (w 0x53c6528711147e 0x5d454d82db18d2 0x211c409882d00d6 0x213a138c80f10c6)) (q (w 0x23c40d88350122 0x1440781c104e2 0x622047c7550052 0x7ec3548329072a) (w 0x19c2418475005e 0x2444114067868e 0x21bc41f88a710ae 0x404033808f0313))) (q (q (w 0x122014c0050052 0x23e01487550866 0x20d2080c557091d 0x23c427889d01da) (w 0xc1c3fe40ed800a 0x20b403582db0383 0x3b443188471026 0x23c0c48005011e)) (q (w 0x10cc03340ed800a 0x1d54014808f01da 0xb6c5c7829a8053 0x9ec3c080dd107a) (w 0x254453689f5099e 0xdac1b485a70a62 0x11dc1de853a80cf 0x15c40780d300ce)))) (q (q (q (w 0x19e00287550052 0x93441e80911041 0x5cc0b6837e811f 0x332c32486070c96) (w 0x2154286882b16e2 0x4140478b6d1656 0xc244078067113a 0x143aa802900ae)) (q (w 0x21b4709884680cf 0x140148067011f 0x27941094067916e 0x27443388c090b4e) (w 0x20f44fa86a704aa 0x8fc4a040919072 0x3765ce86a706c2 0x3b626885590a69))) (q (q (w 0x19c01480dd1169 0xdc4584029916e 0x14201bc7550052 0x156454684cf0f2e) (w 0x1d940c6840680a3 0x96444e808d106a 0xa0c1b18a8b0002 0x21ec74c8d211642)) (q (w 0x1d5401480371162 0x22dc4328005101e 0xa63aa88b0800b 0x1464483807f1119) (w 0x12406985a701f2 0xc040de8347014a 0x1462d38050806f 0xa402880371139))))) (q (q (q (q (w 0x219404f8309000a 0x2d342018014806f 0x2cc01281cb0df6 0x3ec3e2833f042e) (w 0x5d416d878118ea 0x332c391827b079a 0x155c67288a0802b 0x28c0278bd11122)) (q (w 0x1a040e740678046 0x5435889790de6 0x19c428827b02ea 0x29439188691072) (w 0x267c446408d8612 0x1a5c07580a91452 0x29428c843d120e 0xd842d38a65068e))) (q (q (w 0x5442640a992ca 0x2a3405480eb9066 0x2944a880511996 0xa743b240a98612) (w 0xedc4d8806d0e2a 0xd1c03940fb84f6 0x11d4240802e80e7 0x241c2f88dd7079e)) (q (w 0x65c3e280fa820b 0x2a34075878111f2 0x1cc0828c091996 0xc2405280a90092) (w 0x1d540028037011a 0x2594099825c8093 0xca41b081910956 0x241c6858c0d00de)))) (q (q (q (w 0xd1c50680a317a2 0x1cc024886480e7 0xdc0028755011a 0x35c03980668093) (w 0x143aa80370092 0x27ac0a98046806f 0xe3c42886e71282 0x3a4023c8cb16c2)) (q (w 0x145c6f282148093 0x3e45298103112a 0x34c39884af06c2 0xd1c0528477077a) (w 0x2152033c301037a 0x1f143f480fb086e 0x2a343c0876b11f2 0x2274039cc091996))) (q (q (w 0xc24023804900ce 0x934423408d8eaa 0x19c44e808d10da 0x1d5406b80470092) (w 0x12601b8309000a 0x36c033c70f0111 0x227402d8a2b112a 0x2f4474589b502d2)) (q (w 0x1418080490046 0x544364049806e 0x35c29889511752 0x215460480148113) (w 0x11dc1de84af10da 0xc2427280910112 0xea4436401581ae 0x22606b853100a2))))))) (q (w 0x22740448073011d 0xc2406b8057002a 0x2294033894e802b 0x5a402d8a2b112a) (w 0xbdc5e88e8b136a 0x1d5402480150046 0x22dc01b8005014a 0x2b)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,314470319957642904091991719960),(2,76776124678994225955594361),(3,734173611150237787),(4,878288799226093659),(5,132506654793897),(6,873801142919995547),(7,4868332966094448700046829127729237),(10,76776124678996976747929721),(11,110513066680473),(12,71939794188743396801601717),(16,3984960641266121875484),(17,905323592807555193),(19,224855228514332),(20,2072672),(24,120),(25,110621398472194730939392031),(26,9334971336238478729369),(31,13020446739),(33,68725584338968),(34,8389091381),(35,5152326321276806669733141504852026),(37,828762947891519640),(38,72846562340430664326095001),(39,1139539912636719285),(40,38387564173824331994316855),(41,123160269275287),(42,116011497177239),(44,37783101309049712192749586),(46,7600932357313037353111),(47,100617461145637),(48,344405636910501781274711519004422585122869),(49,36574175471427284531486773),(50,279804372928847233685685444636),(52,9298194909239335002148),(54,436895898602479645),(55,102816485294239),(56,1369164108997689384),(58,594282856382804848253833912473),(59,76473339799277299219898458),(60,70730646760470012400336938),(61,1080987064260730976),(63,959377232891191449),(66,21104030001703109573738027963321221148),(67,76473413487149663311093857),(69,455617247277708161600534552596),(72,70730425345475392570032168),(73,1058472919313989790),(74,71031550094847359164178591),(75,72846303901342956650922153),(76,131953275003048),(77,873798943896756375),(78,8855473075662380572712),(79,1139539910891741274),(80,552184733284965815438946795668),(81,1139539913106432153),(83,91882531750321765860360232),(85,8855491124145750286427),(86,71335294236812104393130146),(87,15034212527),(88,8781695141208057798856),(89,213312839983132),(90,14295916665),(92,68725986926624),(93,8523418180336443785369),(94,48854848799074813553844842124479414312),(95,1135017065582338117),(98,130303403532450),(100,72846340961473085436117156),(101,39216992813908486969379110500464689242),(102,2576103732866613917946353115611182),(103,139100503318692),(104,1058457525413044379),(105,9335133482314114015294),(106,77077728922108872080769224),(107,12215287865),(108,102814874558554),(110,842272644644348011),(111,102815008776282),(112,100067035119783),(113,1135039061720531028),(114,1058458074095050908),(115,1135017063367745556),(118,6936818014670608359509),(119,626468389897734867389119922229),(120,131957033337000),(121,68727060734029),(123,1040432681274597528),(125,7971769428808071978758458877337653),(128,999914576332693594),(129,4807475833158347597092040224227418),(130,9335110974215608827994),(133,123159866572952),(134,15705284733),(135,6863008549516570624054),(136,29017651170518961222033452),(137,7010577996310549627037),(138,91883048272674323580682280),(140,8744716069821694279861),(141,314470926154717792770451742740),(142,8523096095),(143,85232590976020240381853719),(144,1013427026294808729),(146,571987942693027871),(148,71032915225967506482290846),(149,67707446803754949526552728),(150,563008783736537141),(151,69825901060143),(154,139654890127584),(157,3278382426403832209861870094530795804383576103),(158,8670983145520021233754),(159,581901642047724723008034816090),(160,918837140468916378),(162,12483723315),(166,2231332483792440363723157412331548),(167,544964694386090003),(168,873797844385079445),(170,449221575695813872622077860534568731607079),(171,10846928737761728200743),(172,1058449279075770522),(173,1035923583082487973),(174,279805582297384189838066171932),(175,14228111443),(176,25692699185069677875503124),(177,8486524692189158899862),(178,9371806279240076607639),(179,107214598815895),(181,1144042956669296676),(184,64079857656638373778096279),(185,7181017129),(188,9372081013107238641757),(189,846777347407716521),(194,102816485286051),(195,8892375605648435757214),(199,8633886957998994792469),(200,13825990843),(202,314470925933361388378231734322),(204,846777347005030560),(205,8671010156670679965865),(208,1139539913106489500),(211,623994324130717185556929380549),(214,126455917600820),(215,131957099847742),(217,1040435979876753583),(219,97926607328967565196673060),(220,8892398101105913299104),(221,4686017986905946644521),(224,299615644797651351150946099220),(226,918833841128571028),(228,1062978718233084067),(230,959367338091905177),(233,123159866671256),(234,8301877106917078532249),(235,22971841336692315326291996),(236,123159866671304),(237,64079931200396645949464660),(238,1765480877078724638),(239,72844569826326987182211224),(240,8670969634721139122266),(241,67707963425193848760467637),(242,846777347407585433),(243,4686035998008270356532),(246,6577430605),(247,72846303856306410419986590),(249,68727060832347),(250,131949784735835),(251,8302034753246813823129),(252,1058472919918264490),(254,596758434118992509183833391196),(255,140196122034267),(263,8892389092256921264297),(264,8117540287063193460898),(268,38387564173826530682069032),(270,959382731254735001),(272,72542485994923212181602457),(273,9372081019710080008285),(274,626468692092580052561506353304),(277,7010609525906256240800),(278,72846340749793457857699976),(279,4462664967283202665859325071917204),(280,954873082366435352),(281,999914579554418778),(282,9371954916720819519583),(283,8855491107653075984456),(284,571987942156083236),(285,8523595823),(286,38386973855480580177051694),(288,1139539913777782984),(290,50583239729188),(291,25390246369237135664635928),(292,76775645036649803769364576),(293,999920077112557658),(294,38387564218857027921182773),(295,129207784612002),(296,309521583996694874627164569625),(297,819750800968704165),(299,12483739699),(300,1765480880501809182),(301,2089050),(302,1062978719843999914),(305,563009331613081653),(307,1044962119492493475),(308,1085496718316200105),(309,2271867583068813984076555291426840),(310,1085494518957596873),(311,69521056885098025168281684),(313,8892371093803075444872),(314,104465887043623),(316,138554573111393),(319,9297996766251309277237),(320,481931893131354140),(322,486422848375021603),(323,53881774465043),(324,8892389116999288594608),(328,4612194984565821554741),(329,999920077649821786),(330,1139540460714688602),(331,32643801340972504824741916),(332,1080992568462540868),(335,2008169023540219681743914255351842),(336,8892407130844820840617),(339,1148544913606402223),(347,39881505288324417033373823861370036282),(349,4095600572761775923226),(351,824258248953856148),(352,6752323574330410852500),(353,14295916706),(354,628946084214071732561583095975),(355,729670011254399125),(356,7785399798600492695704),(358,572015983460827177),(360,8523418196279832281269),(361,572023676820955183),(364,7158160952250988773529),(365,544964695325745172),(371,1040456320774742169),(372,563009333626347573),(375,4686036001303449288732),(376,314474553079750608490246610968),(377,38388006940721396436082718),(380,1974398),(381,6936791016167085154457),(382,50033483948105),(383,828762948092846232),(385,71032583247635570348114010),(386,8560329685081529950377),(390,299615644797781956640322691097),(391,117111680049321),(392,314470925675070921656611823666),(393,1040455772226904233),(394,1067480119575486633),(395,68725181661261),(396,8117540287063461896354),(397,123159530414173),(398,8855256894083771007033),(399,12148121769),(400,1058473471284469929),(405,113261980065942),(408,7859263336088996323497),(409,8670969629222573916250),(412,1040444775902650537),(417,1324112719359836199),(418,855787295844065370),(420,102266796236910),(421,112162871140533),(422,3357681261968605069340),(424,76473339799274551044956250),(426,382851601817575460),(428,9298212978621948969053),(429,127007418933401),(430,1071986469458370723),(431,138554371817629),(434,8892402629997261095101),(438,9371765728147974070329),(445,7010586999661312336025),(446,382836758209134611),(448,927844889882189994),(449,1080992568865448047),(450,12282355881),(452,9371900854832250650687),(454,113261980008601),(456,8892371099300230783129),(457,38388006810105460289937467),(459,227806659706388158968911790124),(460,1080992568463392895),(461,69825498677279),(462,38388006922706995577602076),(463,123159530152027),(465,8855274893637262729274),(467,38388006922696549210505244),(469,508953492036362281),(470,104465887043750),(471,1468225710895726663),(473,67707963411680847767724122),(474,71637119944420829913350292),(475,46733002711075),(476,8670929096825860694165),(477,1053965472335110204),(478,14295916634),(479,572025879065796667),(480,309512516020030101179806941228),(483,4899495972),(484,46734143701000),(485,72846562344937012799799465),(486,572023676820955167),(487,1062978720179544154),(489,382851602958426140),(490,9372026982012110307454),(491,436899197338927177),(495,69825901379663),(496,810740302104961081),(497,16913350765),(501,72846303856305310170136739),(502,9335025395928292343898),(504,14161297498),(508,72846562344937012598333609),(509,571987942558785577),(512,68726657867821),(514,68725584076829),(516,959370087005331609),(518,8670960622023990263898),(519,842272647664648340),(520,8264979113517006028896),(521,8855491114255045279798),(524,8670983138370645147738),(525,8670929096825458040996),(526,8634085135079397130322),(527,1148547113099706555),(528,8670992148869508694197),(529,129206375243866),(530,71939757254715705709002906),(531,129206240960602),(534,8523323608043005337753),(535,970583378806678856914597953566),(536,1382810917751375450865148953837598659557130258),(538,64382458077957500022628501),(539,12175423107930568474702),(541,589327771199949475862355165379),(544,112713566543962),(545,1071986469458518211),(546,129206509461594),(547,113813078171738),(549,123709890928730),(550,123709890863194),(552,8302025740548591312986),(554,123709890469978),(555,123710025097306),(556,72846340961487381234901150),(557,9371765736944067092537),(562,123710024704090),(563,1058463022568456341),(564,29319845709415371904483362),(567,71939794188743397942329500),(569,1058448727910678691),(570,139103053652058),(571,139103053717594),(573,1053942376751874084),(575,116012101099610),(578,121510330343514),(579,121510330736730),(580,2576143350272859847990536810676254),(581,9335110969269350408282),(582,873801142919979098),(583,999920077649428570),(584,990907380299677786),(585,8633977015148269445156),(586,139653010939995),(587,8265136757101452034139),(588,8117513259417108389978),(589,123153826037851),(590,1751970081216643102),(592,54709723211336026663592027),(596,2576121064631442256555937790017566),(598,2089072),(602,1071985916682657955),(603,4686035998008136130612),(608,123709890592858),(610,10201014325),(612,8117513259417175564378),(615,14462819373069881819191),(617,38388006967749041715748904),(618,8781713157805925949530),(619,218259165700130),(621,14462819373070754127927),(622,37480279495285302752657452),(624,1071986469458436186),(625,596759038729742038649374572713),(627,72846562344939213702103209),(628,8892393622245230207066),(629,8707921675709484277850),(631,76473229060254516330578010),(632,1080992565913108607),(633,8707921672961913077850),(635,7859263338288086687913),(636,16108044397),(637,8671010159969147633827),(638,8191345279406614052954),(648,596758434229871177646676074586),(649,66498668612143802473422938),(653,1747455485399441461),(655,1013432525530710106),(657,2576143350272859703855555109339166),(659,113262315659418),(660,38386042747616964377979966050152153143),(661,242661940399106091659307532316),(663,140203236188329),(664,70730425399518588098535476),(665,14227824723),(667,72544035633984603377328212),(685,98966449619093),(703,100063678767145),(711,46734747664413),(712,114912388505794),(714,139103053717676),(719,138554572267623),(732,139654890127590),(737,15772303523),(782,1040445327000658083),(798,9372081028507381694548),(802,2576175533992838726853761161199640),(807,100066833408057),(838,68725181620297),(839,102816686727334),(844,138554573168874),(845,71333560148283137287602345),(852,1139539911093215405),(861,62129319616557),(874,572025879736836155),(898,123153825882174),(928,1144028117624897718),(943,9372081028507381792864),(946,26374594578),(949,224855362748446),(952,3318025),(956,217708402933788),(958,222656205258780),(960,213860246470686),(962,217708537167902),(963,855785096552505507),(965,8892186430823445373088),(966,3219755),(971,3219739),(973,53332622811168),(974,92367097372725),(976,3318049),(978,3219787),(982,3252519),(984,3219805),(995,3219773),(997,2877975834164675854366),(998,1144030867007455301),(999,139100771770522),(1002,3252549),(1004,3187015),(1006,3252551),(1008,3187019),(1010,959373385405841557),(1016,1071985919098699949),(1017,1135039063399309484),(1022,50583239548948),(1024,9372026955621683495024),(1025,3187055),(1028,828761848514101396),(1031,819747501359702073),(1048,900812289283104805),(1070,1053941276435390516),(1148,215509513912350),(1152,69826370822199),(1153,104466155479194),(1155,139104127639708),(1156,7158192485145968394393),(1157,116558635663509),(1161,2804125800877313556508),(1162,216059135492124),(1166,8892402629447102455981),(1168,15772475602),(1181,1085496718316355754),(1182,132507192058014),(1183,8855491114250145751124),(1184,62129789820970),(1189,13691756725),(1190,7248601124),(1192,69826572410959),(1194,6912770084),(1196,69826572509246),(1199,16980213949),(1201,104465887043734),(1202,69825498669118),(1203,140200283381914),(1208,76171182144862937689981130),(1209,68727060881444),(1211,8523472958),(1212,8523489359),(1213,102266125508775),(1214,900822185760301114),(1216,1040432131384615062),(1217,8781695141208057634985),(1219,69826572509222),(1220,6912786470),(1222,69826572509254),(1223,140200014946454),(1226,508960089911664648),(1227,252231819259576340),(1228,8389533788),(1231,508960090515644448),(1235,8781708641010212880551),(1240,216059739791394),(1246,8560329682332281020552),(1249,33854018603831621241389086),(1250,59380205264969),(1252,213310356422684),(1254,265743167897444377),(1260,112162334146713),(1261,68726725288021),(1263,68726054035529),(1264,139100503318676),(1266,508967238280945737),(1269,7248633892),(1274,69826572542046),(1276,117110606307481),(1278,50583239802953),(1280,270246767524913172),(1286,12147990681),(1287,3136198723250170396697),(1293,69826572509278),(1297,15704498268),(1299,69826169856094),(1300,2877899259225504448536),(1301,7584178212),(1303,46734613487686),(1304,7010609521507941212313),(1307,68727060938832),(1311,62128984006692),(1312,270248416993779748),(1315,15705358435),(1316,102266796671027),(1320,12685074598),(1322,571990141984759834),(1324,11953976594708134690852),(1325,167680758104094),(1326,7382818854),(1328,1080980467190964308),(1329,12684599404),(1332,123156108107928),(1333,1058450378654703779),(1334,69826371133531),(1337,68726725288027),(1339,508967788036612144),(1343,188183812962219461623519969308),(1347,59379802611780),(1348,1144037462735388731),(1349,69825498406943),(1350,69825498374175),(1351,499930348655099951),(1354,68725986730013),(1358,130299712094256),(1359,132507057873052),(1360,132507192090782),(1365,12282224793),(1369,106663500767381),(1372,65289853509024612403929224),(1374,15772328131),(1378,69825297080375),(1379,131957099831356),(1380,7248633924),(1383,1144042956669296708),(1385,8855491099960185708638),(1390,8338932739496235008195),(1393,8892402629447102578844),(1397,4464440855001540362265),(1398,1053942376751988790),(1399,117110337872029),(1407,98967321780281),(1411,1884259),(1412,126458065084500),(1414,53332018872397),(1418,53881573171253),(1419,130306356609221),(1420,3468397758508429402131),(1421,38386272807148185243189276),(1422,572019282264465499),(1423,102816619372694),(1424,571989592027619350),(1428,2190737947072354134568794595860508),(1436,213860716535842),(1437,572019281995718711),(1439,68727060471853),(1440,1769967986112372780),(1441,8855473106448706035808),(1443,1085496718383702214),(1446,59378191736873),(1447,68727060521005),(1448,8523323606392395554974),(1450,382838407678042141),(1452,1917027),(1453,59379332751396),(1455,69825498677327),(1456,9372026982012914884704),(1458,1967604204936899590316472741904412),(1459,240186060172929849473211006996),(1460,29017651170518961221894172),(1462,9372026982009962094644),(1463,8855473082259450224692),(1465,178675740147740),(1467,8855473099851636269140),(1468,68725181472797),(1470,8389042221),(1471,8389091373),(1472,1769983378134097948),(1474,1765480878152605755),(1475,562984042241605677),(1476,68725986779165),(1477,68727060832333),(1482,138554573168797),(1483,8855473066866287550488),(1485,91882494613610099357548552),(1486,69826572542014),(1490,69826572148783),(1493,13624737991),(1494,1974368),(1495,116556621914203),(1499,1751970081485447198),(1502,71939794188730202393526444),(1511,56826302738952798155849876),(1514,8892389100502520152220),(1515,68726054101069),(1516,5503361059),(1525,1080956278068961333),(1529,59379332751380),(1530,26106159122),(1531,59380205002793),(1532,68726657818665),(1536,571987942693027887),(1539,8781690615065019236521),(1540,69826572460111),(1541,4464494904794943995929),(1542,104466155479210),(1543,139100973129898),(1544,15704498285),(1547,2804179850670448672796),(1548,68727060832341),(1549,7181320242),(1555,8389451853),(1556,68724644552745),(1558,1080961229026295973),(1560,69826572541994),(1563,4685905389768638054430),(1570,68725584339004),(1576,9298167936026860560442),(1577,72544183090872744565268586),(1583,69825095778335),(1584,68725584134173),(1587,1062978720179380399),(1589,127006143865001),(1590,2804202359321729925138),(1594,544968543952085028),(1595,1040435979809628329),(1596,102266259726501),(1600,7822369847941442863256),(1608,131407411994782),(1611,954870333856481429),(1616,23576045938032805247467550),(1627,68726725238869),(1629,8389402701),(1630,8389484580),(1635,68727060783189),(1636,127006345191593),(1637,69826572116015),(1640,68725181423645),(1641,837759151493054619),(1642,76775644937549720843518036),(1644,68009936495060139323367560),(1646,94569275646117),(1648,828761844487045181),(1649,101167217483883),(1656,8523669551),(1657,13825990839),(1659,7248076835),(1662,7822248249101296885912),(1664,855785096552456355),(1669,11476992165),(1670,140200014946470),(1676,69825901371471),(1678,878304192523108507),(1680,571989592027619366),(1681,10403119255),(1686,8855509136350269907053),(1695,102265051635863),(1696,1080966173539803194),(1698,8265096218102433816648),(1715,107212988154007),(1717,103366643867802),(1727,563012083211132976),(1734,1085494517682479270),(1735,463901551501918253),(1736,1080992568865448030),(1740,9298240000219713241181),(1741,38387527320874626991898654),(1742,127005875314838),(1755,8892371076208338976904),(1757,12215083159),(1759,29017651170518961557438492),(1763,15704399940),(1765,9371999900483042443326),(1766,1135039063197188164),(1770,1135039063197188132),(1771,139104060407995),(1773,8634085149369223168093),(1776,17047478463),(1777,103366375415972),(1778,130304880107693),(1785,918838790138970266),(1787,126452360945775),(1788,131956831412286),(1789,1080992568865447998),(1791,138554573144173),(1796,1144046262451945540),(1799,102265185853589),(1804,824258248886730900),(1807,138553499222109),(1808,837768498012176421),(1812,846776247090618516),(1813,112162736890010),(1820,112162334081172),(1821,7822239208911122407465),(1835,16108044485),(1837,103366375415956),(1838,129205368479917),(1839,1144037463138140328),(1845,15704498236),(1855,873798943896707223),(1861,117110539198617),(1865,1053941280126369860),(1874,8633760840166997958697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438119 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5400a80871161 0x2b140288388806f 0x21e2024c5a712ca 0x1eb405e884901f6) (w 0x23e43c287c50f2e 0x302466581250f02 0x22c401b8049037a 0x1d5400a80d71492)) (q (w 0x1c54032843080a3 0xd541be8b0d00da 0x3354417884918ea 0x1c8c0288a891c42) (w 0x5406b8a491162 0xdc3aa8005014a 0xcbc0bb8a4080a3 0x2a2c60483b716ca))) (q (q (w 0x211c4318b55174a 0x22c401b805110be 0xde3aa801501ae 0x27e2028cb550501) (w 0x265443b405786ae 0x2f4009806590f2 0x1e143cb876d0f5a 0x2a3466588f90f02)) (q (w 0x5b44d840679812 0x21e443b824513fa 0xd8c000890080db 0x23e4051855700da) (w 0x1245468ccb00ce 0x60118c09014a 0x13d42eb80f50165 0x4c1d58b41150e)))) (q (q (q (w 0x23e43c0840b0eda 0x2e9454583d10962 0x442f886310c2 0x5405280571812) (w 0xa400280370046 0x9bc4ca88928003 0x19c03b883480cf 0x19459d89010d46)) (q (w 0x332c3c0876d0026 0x29402482d5151a 0x8c02b8c090002 0xa400a8037000a) (w 0x70c5a082448093 0x102c3b680130756 0xf4425888f90f02 0x218c4308ba51516))) (q (q (w 0x15c604804910be 0x5405280290002 0xe6400280370046 0x143aa80370046) (w 0xf640064001916e 0x24840d0850b0482 0x29ac35482c30b2a 0x163e7836f068e)) (q (w 0x364658b611281 0x165412f8a9d1bad 0x31ac11583a50706 0x561b7834705d6) (w 0x14c458e806117ed 0x17842fa85f3091a 0x139404887cf0e32 0x3bc42e40378eaa))))) (q (q (q (q (w 0xdc1c180791282 0xdbc60781eb016a 0x3453480150002 0x7ac3e7855b000a) (w 0x1d54000836f181e 0x3400a83e0801b 0x1f3c2ad8a69000a 0x33da002c0010eaa)) (q (w 0x2c6c1b38ca10d02 0x178c4ac898707be 0x29b2006cba50d76 0x126428540159bee) (w 0xef423b83d9084e 0x22cc4e6815c806f 0x37dc39b884f0432 0x21ec40d8ba51516))) (q (q (w 0x140008cc9037a 0x397c01480d306c2 0x213a002c0050eaa 0x2e72002c005098a) (w 0x49c65040498616 0x297450d83df0486 0x23245a185e312b2 0xb741db800f0336)) (q (w 0xad440e88511142 0xb7408d400f837a 0x227440d806b17e6 0x31ac427887b111a) (w 0x227202bc2eb0336 0x1861a3809f01da 0x224c035811b17e5 0x2dbc5bb887b103e)))) (q (q (q (w 0x19602b87371436 0x1945b782dd103d 0x19602b87371436 0x5145d282dd0951) (w 0x213c459889d1036 0x15c03285ab10f6 0x582032c2eb001e 0x9f403583b71362)) (q (w 0x2ddc43d8b85103e 0x1cdc39d8a1b16de 0x21e2033cc0900ae 0x2734006406d856e) (w 0x3640c884d1146 0x1ac605832f16cd 0x2972039c27d16aa 0x2dbc42981ad0276))) (q (q (w 0x12a4039881e80ef 0x1eb4006807704fa 0x16ac0368ba50f0a 0x15c0de82b500ce) (w 0x3024030806507fe 0x400282eb001e 0xb74426400d8eaa 0x55c4c340679032)) (q (w 0x1de42981ad032a 0x9f440f85e30329 0x1eb4033807705ba 0x21ec5d28a8b0f0a) (w 0x6f415a8c09001a 0x18403283ff00ae 0x400282eb001e 0xd54186400d8eaa)))))) (q (q (q (q (q (w 0x20e4035817505b6 0xf8440e88511142 0x8f41cf8350801f 0x1cdc39d823b0d46) (w 0x15e1b785f1056a 0x15a030c0d90209 0x1d543e780610b4e 0x283c03581c080af)) (q (w 0x335441788151092 0x122a030c3e11c42 0xbc2fb86650946 0x12341f8803d120e) (w 0x14da032c0df01b2 0x804068806501da 0x29ac3548c0f00ae 0x1841a3836f0f9e))) (q (q (w 0x40068a89001e 0x142006c755000a 0x2144450804705ba 0x10da007c8cb103a) (w 0x11e452893f14da 0x14642a8531086d 0x2d5403982811041 0x2e9447c87a5008e)) (q (w 0x10da023ca8b1812 0x19c16e88210a36 0x1e043d28051008e 0x21ec5d28a8b11f2) (w 0x81a02bcc6b1812 0x303c0cc822b1a02 0xd1c1b787cf14d2 0x1e94028406785d6)))) (q (q (q (w 0x30240368b85008e 0x15c0338d911bf6 0x140068001001e 0xb7441040478eaa) (w 0x2e143d28051086e 0x30246fd804710f6 0x402b80ab00ce 0x1d54002800d001e)) (q (w 0x1ff451f84dc808f 0xb6c50081750e22 0x1c8c126818f107a 0x250442a405187c2) (w 0x303c0f5805116da 0x2a24030836f113a 0x4006800f008e 0x192002c755000a))) (q (q (w 0x1aa4607820101a2 0xd1c1b787cf14d6 0x22cc1fa84a4801b 0x267c2ea888d094e) (w 0x1f2c08b811d007a 0x1acc35886ab0e76 0x125410080d10d46 0x346078a6d0b4e)) (q (w 0xad4184836f0f9e 0xa4000887b001b 0x257c0d0400f8eaa 0x1fc00a847707da) (w 0x2a2466482410a2e 0x340698361001e 0x1d5400080050052 0x22744ca888c801b))))) (q (q (q (q (w 0x30243c0876d0026 0x2940cd8ba51516 0x2c52023c1bd05da 0x1cdc4c680a7075e) (w 0x1edc5bb88a31612 0x2a2c3c287dd0f02 0x1464268c09174a 0x65202bca1b1165)) (q (w 0x2c1c427827d00c6 0x11c0de80511166 0xa4006800f1512 0x3600280010eaa) (w 0x22d2007cc6b10f5 0x303c023c1eb1282 0x341c1800106de 0x3e000800f10f6))) (q (q (w 0xfc41e183c51b8d 0x17cc00483f7088e 0x2aac0a481b11cfe 0x8841ad8b1f0d1e) (w 0x2617683470f9e 0x1466298e211455 0x246078383008d 0x4007805106de)) (q (w 0x3322002c00d000a 0x261a004c1af06c2 0x1eb43f488b502aa 0x30243c2876b1166) (w 0x291c5368ba51516 0x2a240de80090706 0x415a8755000a 0xb1a002c029001a)))) (q (q (q (w 0x2663b898106f2 0x361b7804f0449 0x29b44a6866f0529 0x3443e887f0d56) (w 0xd5c0bd817d0012 0x36067816913c2 0x342c43d836f181d 0x140678755001a)) (q (w 0xdc21a400d8002 0x15a007c3570482 0x3c48584ef0b4a 0x24014801507e2) (w 0x33c1ab817b02fa 0x400289e105c6 0x312004c00d0612 0x17c4685825d09f6))) (q (q (w 0x4ac0d98c2c801b 0x3e171800d19e6 0x256452e836104e9 0xa63aa88c91686) (w 0xd5c04184770341 0x58c16282ca806f 0x11e68580c502e2 0xdc0238cfd0095)) (q (w 0xa46fc8361002a 0xd5c3aa8009001e 0x1417180cf13c2 0x1a8c24d40098002) (w 0x5f423a81510886 0x33c4f08755006a 0x40f281a1120e 0x33cc216400f86ae))))))) (q (q (q (q (q (q (w 0x109a006c00d002b 0x17dc016866b092e 0xa668581510306 0x5fc0e4846b13b1) (w 0x6840078d0b0052 0x1d540f28409120e 0x406789e106ae 0x22d2004c0050012)) (q (w 0x33c00481691456 0x22f445b8001000a 0x52403e80c68003 0x1d14000400585ee) (w 0x1cda000c7530062 0x26f2004c5a90d72 0x22ea007c2770c56 0xfec41640298002))) (q (q (w 0x14ac38a403585a6 0x33445eb89c91672 0x11e1db803796fa 0xdc5ec83d31119) (w 0xa445985e319a2 0x36454f84e8806f 0x2df4668852a8097 0x22ec027c3b70e2a)) (q (w 0x14600087130e22 0x31ac4394057909e 0xa7a030c001110e 0x1352031c5e7062e) (w 0x288c33780658d8a 0x387c43d84d10e4e 0x18a033c0010e2a 0x19c031c70f0bd2)))) (q (q (q (w 0x15c014804516fa 0x272202bc75b109e 0xe6c59c879b0ade 0x1c546c785ab023a) (w 0xedc67880510952 0x23c446d88d10bc6 0x1c4c02740518002 0x18c023404f8e22)) (q (w 0x144023cb7d009e 0x1d6c42780570e96 0x17cc04b404f913a 0xa3c3fe40518626) (w 0x34641d340578ada 0x33441cd80210d16 0x144458856d1166 0x213c06b879d059e))) (q (q (w 0x1c52010c04f0eb6 0x237402b85e302be 0x144014802111a6 0xb3c06b884f0f3a) (w 0x22743a5875b009e 0x213c02380288043 0x7bc1bc837a808f 0x13e007801d0356)) (q (w 0x84427879d006e 0x227402380d7059e 0xde17580508043 0x13a010c0210061) (w 0xb6413f404f85d6 0xc4c0d585f50be6 0x406b879d18d6 0x98a028c84f008e))))) (q (q (q (q (w 0xa40228d4112fa 0x11c06b879d18d6 0x11e028884f0042 0x1d3400080210b72) (w 0x1042d7853880a3 0x227202bc2db0872 0x306442b405180a2 0x18e000885b10a2)) (q (w 0x1e74635804510f5 0x11c44e406781ae 0x11c13c88d0808f 0x1ae000802100a2) (w 0x1ea036c0010b71 0x2f645be872708d2 0x1b412d84d10ac6 0x11c028806300d6))) (q (q (w 0x157407140638042 0x2284455863d04b6 0x84028804700c6 0x25e451b40218002) (w 0x332c023c8f904b2 0xc2028c27b024a 0x86c5b440218042 0x18e07f860703da)) (q (w 0x2ca201bc037009d 0x182c37d81cb0806 0x159c60b821b04c2 0x3fc4a886d503e6) (w 0x13e4cc867f0e52 0x1ae1b181250a45 0xcf41b1811f1641 0x1ec42bc802503e2)))) (q (q (q (w 0x11c3cb878d0f8e 0x1c442f285e9024a 0x9607f867f00c6 0x348460082850339) (w 0x305c3d5828306c6 0x196c6f94073922a 0xaf439a8b1880ef 0x1eb421c83430572)) (q (w 0x11c3c287a50eca 0x1c3c38885e7024a 0x85c65e86070dea 0x159c665867f0436) (w 0x25442b380731332 0x266433f872901fe 0x3f407f82a2808f 0x259411d823c80e7))) (q (q (w 0x17a457581b680f3 0x71c0cf8003048e 0xe0ba823904ca 0x1ebc3dd87d5106a) (w 0x1a2c344877d0ef2 0x842728029080a 0x1ee15a884f0c1a 0x23e426b85ad0911)) (q (w 0x31d41e6818d0e4a 0x19d40ba8003038e 0x1de43ea87af122a 0x1a243be87bb04ca) (w 0xd441a868b080a 0x84272807b0052 0x1cda01ac84f0c1a 0x23e402085ad0576)))))) (q (q (q (q (q (w 0x1c3c5fa83cd132e 0x5d45fb80030472 0x1eec3d789c9122a 0x2df43bc87d50efa) (w 0x20d439385690ace 0xd4014860d09ca 0xe45e884f0042 0x7f201ac75b116d)) (q (w 0x22c4539855d0cde 0xd424d87050e6a 0x23e2020c2770c56 0x8ec48a83cd16be) (w 0x15742d38cbb10de 0x10444188cd18d6 0x10140228003006a 0xe014884f16fa))) (q (q (w 0xe00182f911d5 0x304436284d510f5 0x119418140358cde 0x10626a8c671922) (w 0x19bc393807316d1 0x2df461488df0082 0x200441f8175025a 0xef442784e511d2)) (q (w 0x84001844b0b92 0x2962039c75b0002 0x20d40ba8c2916e6 0x1ca439380ff16fa) (w 0x32ec614883880f7 0x46008864480ff 0x2fe45cd82390066 0x200c3dd883502ea)))) (q (q (q (w 0x1fc08889c90efa 0x1c9c39480ff00f6 0x13940148b7d006a 0xc427860d0042) (w 0x2962043c0731512 0x4452c40899062 0x1cdc35184d50cde 0xcc5cd87810b52)) (q (w 0x1de440187bb0faa 0x8e446f89c90efa 0x2fe45be807f152a 0x200441f88cd02ea) (w 0x1394039808711d2 0xc427860d0042 0x10460840118002 0x109c33640338cde))) (q (q (w 0x40c1138c91091a 0x2e54350834514d6 0x366c2f0804106c2 0x1834096806311be) (w 0x1ca40888453065a 0x11444180330e4e 0xf340008b7d0b92 0x31ac437827b1802)) (q (w 0xef427280451106 0x1d6c01480210896 0x36403b40339162 0x1943488a9f0992) (w 0x25dc1b0887b116a 0x2a341698781085e 0x32ec4e4891510ca 0x1ca42ab833b0066))))) (q (q (q (q (w 0x1145be80350e4e 0x22dc01b8021077a 0x44001884f0052 0x5d408a4003917a) (w 0x12cc52c8a370df6 0x1de43dd87ed0faa 0x26642b3877d122a 0x2cfc20289510cfe)) (q (w 0x2fd402b87808023 0x8e41e3870f0e22 0xce3f0817517ee 0x159c09689c9106a) (w 0x139433f89990022 0x2cfc20289510b92 0x1a142b38726806b 0x213c01a802080af))) (q (q (w 0x21b201ac0290006 0x2192032c88118d6 0x9641e6887b18d6 0x24543dc80710dea) (w 0x2cfc20280450cfe 0xc0148057109e 0x4201ac035037a 0xcc41c401183e6)) (q (w 0x7cc008812d1392 0x15c2028b3f0cfe 0x144434401192a2 0x2cfc208891518d6) (w 0x266402b855d0ad2 0xd401480110cfe 0xc427802109ca 0x4442308e928023)))) (q (q (q (w 0x13946ff8ac71446 0x459f86ef0042 0x11140c88de48067 0x1a8c02089710d42) (w 0x117461486f3105e 0x2664394811108a6 0x2cfc3778beb0cfe 0xcc00085f10b92)) (q (w 0x213c27285c90896 0x8400883bd0006 0xffc03d40338052 0xbc201ac02109ca) (w 0x279412882590b56 0x1f5401a808909a6 0x44419d8779122a 0x19fc4cc807f0e52))) (q (q (w 0x2cfc008802109ca 0xcc42780030052 0x1c40928a5a8067 0x1bec03286b30d62) (w 0x4b4388845d146e 0x2cfc56380630222 0x37fc0de8999008a 0x139401ac0010dde)) (q (w 0x44001884f0042 0x1062e480330052 0x2d440948377021d 0x45c1e6803f007a) (w 0x109c222878117ea 0x1c40b489710f6e 0x1a8c35986b104be 0x118451b86fb0c16)))))))) (q (q (q (q (q (q (q (w 0xcec0888dbf08a6 0x266459f872900c6 0x213c01084e50cfe 0x6f401480030dde) (w 0x1042f885c90066 0x192020c0010022 0x10dc37d85cb099e 0x24543dd87e900e2)) (q (w 0x2cfc604877d004e 0xd42b88573008a 0x1bbc6ff81bd1332 0x2192013c4e50002) (w 0x172c35184cf1306 0x1eec03886fb0dea 0x22c465d877d122a 0x2cfc2f881bd0c62))) (q (q (w 0xd633f87290676 0x1ac403883cd14b5 0x28dc37d88690d66 0x6f42088dbf18d6) (w 0x133a028cb3f0cfe 0x1c443086fb0b96 0x245443b87bb18d6 0x14465d84d30efa)) (q (w 0x2cfc394833b006a 0x139433f8999008a 0xcc0208027037a 0x213c00180110052) (w 0x29dc36140038042 0x1df44038a8f1226 0x4453f86f48023 0xc45e401184f6)))) (q (q (q (w 0x6d2013c4ad0007 0x2074310835b054e 0x53c01f8add01e2 0x29645fa83c507fe) (w 0x20e40ba8bf7169a 0x31ac00888688067 0x29ac1618033037a 0x107c1ba85f10dae)) (q (w 0x1f543a684111196 0x4b43bc89c9065a 0x2cfc0f984050e52 0x1bbc014867f00ae) (w 0x183401084e5004e 0xc427825b0e66 0xc3ad85b88007 0xc45940118002))) (q (q (w 0xe9c58d8c5e804f 0x2dfc2f183df184e 0x1ca410d86068067 0x42cf40358d16) (w 0x3fc1a68110807f 0x25cc39481ed02de 0x2df433f89990522 0x1d3400840418bc6)) (q (w 0x155c2068e2a8023 0x8ca028c2b5047a 0x12c02840658b4a 0xef445a886510f6) (w 0x289c39d823d0aba 0x121c348851080a3 0x16ac546805080e3 0x33c44588a9505de))))) (q (q (q (q (w 0x178c01a80110042 0x9c42788bd008a 0x9e43af40278052 0x4400180270002) (w 0x96a028c74b004f 0x104466407383ea 0x213c01084e500e6 0x1060088051004e)) (q (w 0x44468800304f1 0x10600080510082 0x15744cc874b11ad 0x96c02088db1192) (w 0x40018011004e 0x1c40258e2a8007 0x9e00088428023 0x1a7a020c0010d31))) (q (q (w 0x42d140518002 0x1ce000889880e3 0x234203bc00111e1 0x446d407b8002) (w 0x21e00088e880ff 0x21ca044c001104d 0x409a408d8002 0x2460008970811f)) (q (w 0x314204bc00106bd 0x470f409f8002 0x29e0008dcc8147 0xd62054c0011b31) (w 0x43f940ab8002 0x1a60008068817b 0x38a063c0011ba9 0x40bc40cf8002)))) (q (q (q (w 0x2fe00080be81a3 0x69a069c00101cd 0x411140d98002 0x38e00083e281b7) (w 0x2e52073c00104f1 0xef400840018002 0x3a600180308023 0x11ba075c36f0645)) (q (w 0x157403c40ed923a 0x111429340798b4e 0x79a077c04b0466 0xe6c5af89c305e6) (w 0x15742d387370476 0x3e62ae88a081eb 0x3ee5c48a8b05dd 0x22c207ec33718c1))) (q (q (w 0xad443d801100f2 0x291c1744011808a 0x22f401480111822 0x213c07480d70042) (w 0x2bfa008c74b0eb6 0x4407480d7006e 0x1e443e40118062 0xde1d1887c8043)) (q (w 0x245448984db0df1 0x4600888b6808b 0x1e6228813d0079 0x442f1867f05d1) (w 0xa4459884f0006 0x23e45c589148023 0x19c00140d79812 0x2282001c84f0022)))))) (q (q (q (q (q (w 0x4653987270ac6 0x2baa001c0030051 0x1a1c13087290436 0x3a61b38c5e80cf) (w 0x115c081c4bd03ed 0xe0018030820b 0xcc469410f851a 0x232c01a80fa8067)) (q (w 0xc67188d511ca 0x844444115948e 0x2af43f28e188043 0xb3444081178b86) (w 0xc43f8889105e 0x45e08b80028237 0x46c00182e3022a 0x46e2ae84b6822b))) (q (q (w 0x3ec41c81bb10d1 0xf04622411d96fe 0x25dc066411f821e 0xd8c1418ac51802) (w 0x1cec2d281e0819b 0x1b2092c36119e6 0xd407d88b10eb6 0x1ca207dc87b0bc6)) (q (w 0x17e33f897300be 0x3ee45980fb1179 0x49e001850f0421 0xa2066c0cd10c9) (w 0x43c08d40fb81f6 0x2c6c200886c8237 0x92a094c7391202 0xe601c845719a6)))) (q (q (q (w 0x43c096c035182d 0x4d63a580fa8267 0x224209dc3370e59 0x22c20a2c89703e6) (w 0x10c067414f81ce 0x4d609a814e82a7 0xc04082c11c31 0x229a0aacd0d131e)) (q (w 0x17c46641578086 0x17e00180e71192 0x39e07d874d0269 0x3ee00182e505fd) (w 0x4d600182e70721 0x9b40c182290255 0x99c18282d11bc6 0xc09a862905c6))) (q (q (w 0x304436283648257 0x252c39484c30cde 0xc314812b065a 0x300448a81dc8257) (w 0x2a2c65d8b8906c6 0x22c4432825716fe 0x4ac0aec87b117a 0x276c40c412b81ce)) (q (w 0x26c1954161903a 0x2d1c136845907e6 0x18a417182670be2 0xc1400141638006) (w 0xcac69183b282df 0xcb40b7801b04e6 0x155c008872907e2 0xb8c1338a231822))))) (q (q (q (q (w 0x58c09a81d30c52 0x4ac0ae81638006 0x29cc458412b81ce 0x1d6c3a5812a82e3) (w 0x5d65db83488257 0xd4c66e8093158d 0x5c4fc81cd065a 0xbdc00a83f51556)) (q (w 0x76c45640938006 0x5de33f87270ac6 0x4ac1e7817982ae 0xc6a0bdc0e7014a) (w 0x30443938557020a 0xbdc00a812b0126 0x416001802301ce 0x21ec45686d5114d))) (q (q (w 0x1c9c0c4c56302ff 0x24c0bd8c11020a 0x39c01182f7002a 0x45a049c0030256) (w 0x46c4664105877a 0x8645e80210daa 0x14041f985dd0851 0x3dc0938e190fca)) (q (w 0x4ac08280210a1e 0xc4c00d82e3056a 0x8600180e70be2 0xfc404d81370665) (w 0x6cc69181b1007a 0xf3c679832b075a 0x22da04dc00305c6 0x26c095811782ee)))) (q (q (q (w 0x8607380930042 0x17c401684870195 0x5f464040cb877a 0x22f20bbc00307e2) (w 0x5742e4887b019a 0x21ea010c02102f7 0x22f445b818d8daa 0x840cac12b031f)) (q (w 0x21f436a88cc8043 0xb420cbc8bd0236 0x3dc161871914c6 0x22f20ccc00305c6) (w 0x39c608819909e2 0x24e01080930256 0x2a46ed80491861 0x1265118ac710f6))) (q (q (w 0x532054c63102dd 0x1a9c4fa8b9d0616 0xcd407f88b5029b 0x1641458c1a82df) (w 0x2114472815f115a 0x2a443d88b702de 0x288c56380ff065a 0x4ac01080931822)) (q (w 0x288a02cc17b01ce 0x24c02c817f0ac6 0x92010c12b0042 0x248402040259996) (w 0x8409580e7077a 0xb8c00682aa80b3 0x1114195400d8006 0xacc64b84991566))))))) (q (q (q (q (q (q (w 0x3407b80c507e2 0x1c9c2ab8729065a 0x16433782e30626 0x8400080e70be2) (w 0x1040bd80030256 0x860ca80210256 0x1d3445b867f02e1 0x4ac010825b0083)) (q (w 0x30443a680108043 0x26c1e7801480b3 0x1aa049c00305c6 0xc54271406b8506) (w 0x26e00186c50be2 0x38e404180e50fc9 0x32c33384e11a16 0xed2072c0030be2))) (q (q (w 0x20c2428a0d0eb6 0x1b1404d80e5153e 0x1b1427340e58006 0x27c1f885288257) (w 0xbec3ad817d10ca 0xc2ab802101ce 0x25ec058893a813f 0x1c9c04f801d1b6e)) (q (w 0x4ac3378a9f0d26 0x9dc17c82891296 0x17c417a82690c56 0x8407380e50d8a) (w 0x384313409f8006 0x199433380931756 0x39c04f86c50be2 0x4240dc415f8042)))) (q (q (q (w 0x3dc1f88bcf024a 0x22f439380050aae 0x96c171875b03b2 0x1a4c54f866f003e) (w 0x42600186911296 0x1834432806b10f5 0x42445e86ef01ce 0x39c072809f02be)) (q (w 0x27e12d86410042 0x21ba072c90b0389 0xa0c188415f80d6 0x39c049817a82e3) (w 0xde409f417f84b6 0xa5a09fc00318ee 0x21e4079819587a2 0x1ca407f888310ee))) (q (q (w 0xa5a0ccc10f0e4e 0x23ac45687cd01e6 0x5742e48199019a 0xc5403a8177027e) (w 0xcb407381bd05ea 0x1c9c2ab872901fe 0x27c010817f0cde 0x336001810f04b6)) (q (w 0xacc24c86530161 0xb8c13383f1018a 0x3c40bd80030be2 0x1c9c1968557019a) (w 0x39c0bf866f0e52 0x27e12d809f0042 0x20a2062cd410331 0x33644d88450116))))) (q (q (q (q (w 0x22f207cc56301f1 0x27c30688b101ea 0x1d6c073874b0dde 0x23ac0af888281eb) (w 0x3ea09fc0e70c1a 0x19a463c8205039a 0xc3c36c802d087e 0xc18a8339070a)) (q (w 0x1834023885e81f7 0x22f436a810f01ce 0x3d404f8641027e 0x10407380fb037a) (w 0x22f2020c0f5013e 0x33a0aec8b70daa 0x1d340a280f913fa 0x10429980c502ba))) (q (q (w 0x8407a809f037a 0x305c36a80cc8083 0xaac0b48183041a 0x1c9c3948569065a) (w 0x20445b80570cfe 0xb8c1338e1900b6 0x10407880e7013e 0xc08780f50042)) (q (w 0x4fc0c688bc80af 0x3d404f864100ae 0x24423c81e280af 0x188405880d9134e) (w 0x15c36b874d01aa 0x10407880e70be2 0x15e00180f50042 0x15c07a8117013d)))) (q (q (q (w 0x35433780108123 0x3c402b80910e9a 0x17c401080f50082 0x2202020c09f01ce) (w 0x348423d4057997a 0x5a40b5804100ae 0x3c6db81e90316 0x39c17a862b04ee)) (q (w 0xc010801d0082 0x17940f68132801f 0x288c39480ff1102 0x22c41e401d9822) (w 0x16c65e88951042 0xb8c6f18e5b02d2 0x1ac43640578006 0x27245db812880d7))) (q (q (w 0x18c0f68a8b0012 0x1ac19a80ff0bca 0x10460880e70c1a 0xcb44fc800e8117) (w 0xc0208c110e52 0xc15083f8801f 0xc20480568123 0x30440458726813f)) (q (w 0xcb404f88bd0082 0x30442728729003a 0x3c045c0210082 0x5d403540cd8dde) (w 0x27c4e488bd01d2 0x74394832d066a 0x183439385690ace 0x1bbc0208c1101ce)))))) (q (q (q (q (q (w 0x3e010800f019a 0x2a2c4e483930939 0x271403181ed0012 0x36c6a280ab0bca) (w 0x30443948335066e 0x1ae3e68ace8013 0x74511875b0011 0x2ebc00780210082)) (q (w 0x2600780411446 0x18c1e285c903c5 0xef427285e51592 0x232a007c0030aae) (w 0x304446f889509a6 0x155c72b81e280c7 0x840208c110e4e 0x2ae00183bd0012))) (q (q (w 0x2bb2066c30f0005 0x33404f808b02e2 0x44422984611c12 0xcb439380ab0b92) (w 0x2b1c00e83351822 0x139400480410042 0x22c004818e8117 0x8dc34681948117)) (q (w 0x2ae0878c11127e 0x1ce4209836118ed 0xc0de80ab1202 0x1c9c0b788b68157) (w 0xf54563801d1822 0x24020808b0042 0x24393808b0312 0x1d2c004c0411822)))) (q (q (q (w 0x3662b4813a8117 0x13dc0f183c50531 0x1c9c19685570aba 0x1d340018c11158e) (w 0x2412d804105ea 0x36e00180210116 0x1de40b684d70839 0x232c04f8b4f13d6)) (q (w 0x159c466887d1072 0x1c9c19680ff0aba 0x96c0208c11158e 0x36c010808b0012) (w 0x162010c0090e9a 0x84004825b0082 0x43c1cb872a8013 0x20bc0338c168043))) (q (q (w 0x532020c10f10ee 0x24014405981fe 0x272458d849c8013 0x22e1de892080cf) (w 0x2fcc0b4805b055d 0xb8c049866f16b6 0x2a2c033409f8006 0x3446ed8571066a)) (q (w 0x30445c48a230e52 0xce01988c881a3 0x36e41c82df1039 0x8cc149810715c5) (w 0x2e241ce881e81cf 0xe7443540e99516 0x2e2454580e905ae 0x21a416b881c81eb))))) (q (q (q (q (w 0x3d61b680f50223 0x4a641c82d510d1 0x30441ed81251211 0x5f4243872903c6) (w 0x10240e6830f065a 0x4ee00180170662 0x2e240a180b91701 0x1f0c3d0887b1516)) (q (w 0x2405282e10f82 0x4fe08781bd056a 0x10d40a1c4410931 0xc3c24383dd0a16) (w 0x1f920a2c0030662 0xaa40ef81a30286 0x9dc1ee850b028a 0xc18784870662))) (q (q (w 0x78c289822e8287 0xc3c24381430216 0x258a0a1c0030662 0xc09284911a46) (w 0x41c03281e6828b 0x196087855700e2 0x34644514107828a 0x51660880d113b6)) (q (w 0xe1417f805d0655 0xbfc056805d8006 0x109c222805c815b 0x2ef202ec177020e) (w 0x108c1c280ad0d92 0x51402e802d0d22 0xb3c09f814310f6 0x17645888bd0012)))) (q (q (q (w 0x56a056c3bd0229 0xa4c15983ad015e 0x252c0328499024a 0x1c5c02640658006) (w 0xc5558aa100ca 0xcac3c38e7e809b 0x1960018cf3071a 0x1360268427088a)) (q (w 0x110c5de803b00c9 0x1a440168aab1542 0x21ec0a2804d0846 0x1740568009059e) (w 0xefc41d404d9162 0x36c43d80e905be 0x22f402e8009009a 0x21f407e8032809b))) (q (q (w 0xcc08d88bc8067 0xd8c5c34033809a 0x2e417086450506 0x2a2c3c08a290f7e) (w 0x29443d8b89025e 0x43c4598d190012 0x205416b885e809b 0x19600480f500bb)) (q (w 0x19445e804d1161 0x21ea026c033037a 0x2422d88b3023a 0x2062019c033009a) (w 0x20a2026c86305ae 0xca032c84505be 0x10c44e40338eb6 0x2be22b851e815b))))))))) (q (q (q (q (q (q (q (q (w 0x242019c0330051 0x20f2048c003062a 0x46c67181051d4a 0x22205cc003059e) (w 0x242074c02705be 0xc0d583391b1a 0x18745ea8e6a8123 0x73470c832d1a16)) (q (w 0x5455580810812 0xc04882cf15de 0x2e605c80da81eb 0x24014809101ea) (w 0xe4c1dd40918066 0xf94049845310f6 0x11f422383c3162e 0x46c45040f587ee))) (q (q (w 0x3d2082c04301fb 0x258c0d88e7f07e2 0x541738361075a 0x3d60018009059e) (w 0x111c21d80710469 0x16940a88e0f07ee 0x111c11941078006 0x41c0618e7f1a7e)) (q (w 0x14555801505ce 0x432083c0030b4a 0x1874669823501ce 0x1b3c55582e7020e) (w 0x7c0ec8005002a 0xc2d2800b026a 0x187457188b481cf 0x1cec07383f119c6)))) (q (q (q (w 0x1b3c002810501ea 0xb9c00a81d9003e 0x2416780a5026a 0xc04880330016) (w 0x348c0298100800b 0x2e144b1847d16be 0x39e00183f106c2 0x25dc06881090125)) (q (w 0x32ec5bf891501ce 0x58c43d811b1712 0xb3c00280f701b6 0x244019800b0012) (w 0x15a002c8bd0052 0x2e07480e314c6 0xfaa002c75b0009 0x2b2202bc003034a))) (q (q (w 0x222048c8e50f9a 0x1c32044c08d05ae 0x232068c6cf0976 0x2192013c02705aa) (w 0x14046c81b05ae 0xc00280230012 0xc53189f881c7 0x38c014809b1822)) (q (w 0xc840b240e78066 0x1f40a481130182 0x9dc315812b153e 0x1a6c01740f58006) (w 0x1d04105878b0292 0x9dc38684c70076 0x2272017c0031296 0x4e4098824b01a6))))) (q (q (q (q (w 0x6a40dc838b0162 0x54406480b70be6 0x1c40c0822d00b6 0xbc04b8051038a) (w 0x3d402b862b1296 0x2416780e703b2 0xc019800501c6 0x347411a873a805f)) (q (w 0x301c0c383610b22 0xf6315803d0352 0x304400883f10931 0x2b412540518052) (w 0x3046dd805300e3 0x29401e814700a2 0xb4104802b0052 0x1407381d901ea))) (q (q (w 0xf2c00482cf00ae 0x1c3423880d101c6 0xbc13b80330c56 0xb60e886208057) (w 0xc06083a11c51 0x1540568490807b 0x15c0a8803d1b76 0xac23c846d014a)) (q (w 0x3d40148c110122 0x24167800503b2 0xbc01980e301ce 0xb4159403d8006) (w 0x14406080c30742 0x15c01e85f302ce 0xac23c846d0c56 0x3d40148c110122)))) (q (q (q (w 0x24167800503b2 0xbc01980e301ce 0x4dc038402d8006 0x51c02880c11b76) (w 0xac2368479005a 0x2440528057005e 0x76407a80291822 0x39c00482cf000a)) (q (w 0xeea015c03301c6 0x1ce41b08a31065a 0x24401586a3127a 0x39c0ec80f51822) (w 0xa413b8009059e 0xae002803301c6 0x29cc06684870631 0xb6001809b1822))) (q (q (w 0x4aa017c2d710c1 0x15b451187270cde 0x444085802d009a 0x1407180290056) (w 0xcc00482cf00ae 0x193c004402b8eb6 0x1b4002c02b000a 0x266409d80a28057)) (q (w 0xb3c01488b7032e 0xb600288bd0012 0x266445a85570249 0x22dc38283f1173a) (w 0xd8401680f70052 0x22f400482cf18ee 0xb6001802b000a 0x2a2c2d4806700c5)))))) (q (q (q (q (q (w 0x745698b8916fe 0x7600288bd1976 0xb4011808d0011 0x32c18740338006) (w 0x92201ec003062a 0x266200ec005003a 0x1401488b70636 0xac0cb803c80a3)) (q (w 0x1440148005003a 0x760de802d0066 0x115422680e50465 0xb6001813d088a) (w 0x22019c1210005 0x1ca4063403d80ba 0xab415f832d02d2 0xbfc6b384f91566))) (q (q (w 0x24167803301f6 0xde46ce801d000a 0x146001802b18ee 0xf9c44683c91139) (w 0x22f439c86a30c4e 0xb843e187710026 0x24052801705ce 0xd840d582b5037a)) (q (w 0x43c028802b18ee 0x294405440138006 0x15dc05540538356 0xb45118ac7127e) (w 0x1ce42d288b70daa 0x3141b083390e76 0x359c0d582c9037a 0x14c63b83791b3a)))) (q (q (q (w 0xac0028051003a 0xc0098009059e 0xc3a009c029117a 0xcd436a8b6908a6) (w 0x19fc4cc8729066e 0xdb4044803d063a 0x1400484e50066 0xc009801d0b92)) (q (w 0x2dfc5bc826a805b 0x225c45383d10d1a 0x2146df86fa80a3 0x222c33f8729066e) (w 0x1b545d28b4f019e 0xa5c52a4053821e 0x223409183d10cfe 0xb841b18ac5186e))) (q (q (w 0x3cc5bc877d0f86 0x2d3c5d286d500a6 0x22f4028c10f00a2 0xa40028009018a) (w 0x17240de80a5002e 0x14e001802d003a 0xa5c1e8802f0461 0x266439485770aea)) (q (w 0xc7402680890cfe 0x1ac4259402f821e 0x245437a86fb0fda 0x15d419a8ba51226) (w 0x26641ff87290aee 0xf418e802f0cfe 0x14c1b68089009a 0x742e48013005a))))) (q (q (q (q (w 0x4e0028009037a 0x252c1ee80b50a11 0xc040851713f2 0xc1338e18803b) (w 0x2e945a780d6805b 0x4a45c48a8b116e 0x204015802d10f6 0xb3c00e88bd01e2)) (q (w 0xc00280130012 0x52c66c402d8052 0x7400f802d0006 0x760098009059e) (w 0x3a45cb82df0139 0x19405c80e8803f 0x177455c402d901e 0xbe287812707e6))) (q (q (w 0x159c36a80411029 0x19fc4cc87290ad2 0xbc005808b116e 0xb407b8e190fca) (w 0x19400282cf003e 0x7440780e90036 0x2e00180130012 0x34b4394832d0019)) (q (w 0x65c02484450db2 0x1b400a80bb117a 0x14009864f059e 0xa400180090016) (w 0x276c16f8832801b 0x124049866f02c2 0x203c06d801f032e 0x2445e800d01d2)))) (q (q (q (w 0x3600280130016 0x288c393866f0125 0x7605785df0aae 0xb636c84450fe1) (w 0x24fc6bf81bf13d5 0xbe419867f114a 0x52c28e84bd0039 0x155c09e401d8076)) (q (w 0xbe45380cf005e 0x22d201ec005116d 0x2c6c5ce888d013e 0x3cc43d8b79169e) (w 0x99c1f8802f007a 0x5423e801d01e2 0x4c0158009059e 0x5e4005800d000a))) (q (q (w 0x7605280050016 0x405e80390831 0xb60498445005a 0x1aa00ec01d0051) (w 0x2bc01685570206 0x23ac33f8cb71332 0xec00e8077115a 0x34002800b002a)) (q (w 0xb3c009802b0176 0x14200ac0030012 0x116c01380230afe 0x24052801510f6) (w 0x172400280130016 0x45a00ac003001a 0xb7c41f401d800a 0x4f445a40279046))))))) (q (q (q (q (q (q (w 0x348c057848e8057 0xac679832b0366 0x2664394855700b2 0x21ec5bf80270cfe) (w 0x7c00e80f707e2 0x5403280e9101e 0x1400482cf001a 0x16001800b0026)) (q (w 0x2062005ce3b1065 0xa2006c83305be 0x1d2c3a6852f00be 0x33843944013800a) (w 0x1d2c00240158006 0x96c0f98110803b 0x7e0048089000a 0x159c0f183c5052d))) (q (q (w 0x266439480d90aae 0x22dc001810f0cfe 0xa4002825b006e 0x6f400b821d0066) (w 0xae00180050e96 0xac18e874d003d 0x4c00280090e96 0x96c07c8152803f)) (q (w 0x143a6802b800a 0xb600e80a5003e 0xbe26883d700f5 0xc72016c02d0051) (w 0x1342b189990e96 0x1412d8089003e 0x4e004802d0026 0x53a00fc1550005)))) (q (q (q (w 0xcb4078842101aa 0x288c395866f0e96 0xb3c094855d14e6 0x7c011800904b6) (w 0x1d340018013000a 0x74015401f800a 0x143a6801f014a 0x2664013401d8052)) (q (w 0x96c06d855d0e96 0x4c00e800501d2 0x16002874d0012 0xfc439d85a501dd) (w 0x240c0ac88bd06c2 0xc00283410096 0x7b407f812c8013 0x30445118a470e52))) (q (q (w 0x43c00283090027 0xd44ef8c16803b 0x351407f8ddb0bca 0x7e0878a230776) (w 0x9e02181051159 0x14184801f0012 0x3a2c00b80a5003f 0xc002875b0e96)) (q (w 0x12c009402b8052 0x4d40ea80271ad6 0xd0405283090046 0x14015874b1d16) (w 0x7a009c003021e 0x3a2c05280130eb6 0xa400180050e96 0x1a241e880208027))))) (q (q (q (q (w 0x1c9c10f80050612 0x1d4275401f8e56 0x1b4010c0030682 0x124a013c013000a) (w 0x15dc2ba8c170436 0x9c6088a23158e 0x14745889d0612 0xc0878013002e)) (q (w 0xae6638156804f 0x3a2c44e80a5004e 0x9e0018013000a 0x294013802b04b5) (w 0x14745889d0026 0xfc03f40278006 0x28ba010c0770042 0x1f6435886f107de))) (q (q (w 0x1a0c0598ccb008a 0x2d6c1e3860d00c2 0x16c159816900d2 0x134417e80d30b1e) (w 0xc2403b80a70042 0x21c0de82f70682 0x9c03980bf0026 0x14745889d002e)) (q (w 0x1d3401740218006 0x9c039802104b6 0x147458017113a 0x4c04740178006) (w 0x1ca408780248043 0x229c43189990cfe 0x31b2012c8ad0016 0x25544c4828707d2)))) (q (q (q (w 0x9e1e881930bc6 0x19bc39481d716b5 0x21bc01388d709d6 0x1a340028309107e) (w 0xa5a013c003021e 0x1ca45ad802b83ae 0x1418480270cfe 0x9e087868d07a2)) (q (w 0x3044563802b0925 0xc2400f8577004e 0x43c34683d1000a 0x3a2c2e48025111a) (w 0x1401081d50046 0x7e0018013002e 0x20cc456800b009d 0x7c0ab8cc7021e))) (q (q (w 0x3a2c052802103aa 0xc0098017000a 0x1f40a384a08017 0x342c04c82b3074a) (w 0x96c4b38375181a 0x7e00182f70682 0x5c00f800b0051 0x13ca005c0050026)) (q (w 0x5642fc834b0d22 0x4e001804b0406 0x124403c84230281 0x7b4096401787e2) (w 0x1c9c07f80050612 0x376c00fc10f0bca 0x4c00b40218e4e 0x5e26080030096)))))) (q (q (q (q (q (w 0xa011c2f50005 0xd040014025854a 0xae1588002804f 0xa016c9030005) (w 0x1e2c001402f8106 0xde40480028067 0xa01cc1e30005 0x43c60b403b841e)) (q (w 0xfe08c8002807b 0xa020c31f0005 0x1f940014043862a 0x1260378002808b) (w 0xa026cde30005 0x6140014051981a 0x156207800280a7 0xa02bc3b90005))) (q (q (w 0x64001405988ce 0x16e20d80028033 0xa02ec4eb0005 0x43c023400381ba) (w 0x13e087804e808f 0x17c436b835d049d 0x186027883280bf 0x152019ca690065)) (q (w 0x1401d805300b2 0x15201dc8b71822 0x19fc01d40418082 0x14c02c80408077) (w 0x291c00a4041800a 0x5602080230076 0x13b410f8463023d 0x158c00283090e56)))) (q (q (q (w 0x804028403b89a2 0x3784016404186e2 0x9c0bb804b01de 0x166002800b0046) (w 0xee2b1803b0e4d 0x227401d805900d9 0x15d40994059802a 0xc243948a230aee)) (q (w 0x1645238c11000a 0x96a02cc015113a 0x16444e80638076 0x342c0264015802a) (w 0x20e2026c02701d6 0x28202cc8450236 0x12c00980ef00ae 0x2af4013800b077a))) (q (q (w 0xdcc04a4013800a 0x2eb2024c0270092 0x1402680130aba 0x1541ca8e5c8027) (w 0x19bc1ae8045006e 0x12455080130e4e 0x4e00a8005157a 0xde01d80fd1159)) (q (w 0x24022c03b1139 0x4e00e806d0026 0x60c02d40498e96 0xdd45358e5d0586) (w 0x540028013004e 0x1d345308010802b 0x54008c25b00c6 0x4e00e80490026))))) (q (q (q (q (w 0x64402a802f01d9 0x5648e801906ba 0xbc02a839514d5 0x543488a9f007e) (w 0x4c2f886c5123a 0xc9200ac005004e 0x3440c8875b0066 0x18ac06682770086)) (q (w 0x6600280270016 0x16446581730079 0x123200eca730ace 0x36340c38b5107e6) (w 0x22d2017c0df0c52 0x342c070802f001e 0x3044394802d00a2 0x4c00c804d1446))) (q (q (w 0x13fc015400f800a 0x12fc1fa82530856 0xae3148d8d04e6 0x13f41e285a51b95) (w 0xdc4015810b0072 0x13400783610322 0x6c0028027077a 0x640058a230aae)) (q (w 0x3fc00e80150026 0x1418487291446 0x4c00a80191822 0xdc004400f8eb6) (w 0x11400b4009801e 0x17c4362891d0012 0x26009800f000a 0x2460880210e51)))) (q (q (q (w 0x4a004c75b001e 0x14c127400f8116 0x5600280130be2 0x203c02780471059) (w 0x4c30688b70016 0x941c040178012 0x6c407b84fb08e6 0x17c4005824f0406)) (q (w 0x5c45e4019800a 0x4c00780150032 0x7c45a400f89ca 0x3c0048ac71822) (w 0x155c03c831a801f 0x10402e866f0e4e 0x2d6401a4015800a 0x3fc00bc575007a))) (q (q (w 0x5dc00a8ac71446 0xc2444e80230076 0x2c009800f000a 0x7e40c840198012) (w 0x80c0ac8a6b08fe 0x3c00a802707e2 0x229a00ac0050026 0xec00688ad00c2)) (q (w 0x24005800f002a 0xc2400b400b8032 0x288c56380ff000a 0x229a006c0090016) (w 0x3445688a50006 0x14005800f0012 0x1a004c74b0007 0x425a8425070e)))))))) (q (w 0x17c402f86d7049e 0x7fc12d400184b6 0x4c00480011822 0xa000c0050006) (w 0xa400480010022 0x62 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
private def packedH1 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,5,6,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 32 → ¬f 43 → ¬f 44 → f 50 → ¬f 52 → ¬f 58 → ¬f 59 → ¬f 61 → ¬f 64 → ¬f 89 → f 96 → ¬f 107 → ¬f 114 → ¬f 122 → ¬f 123 → ¬f 125 → f 128 → ¬f 188 → False)
private def packedH2 : Prop :=
∀ (z : Fin 52 → Bool × Fin 64), Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 ∀ a b c d e : Nat, (len : a+b+c+d+e=47) → 2≤b → 2≤c → 2≤d →
 (∀ i, (z i).1 = if i.val≤a ∨ (a+b+1 < i.val ∧ i.val≤a+b+c+2) ∨ a+b+c+d+3 < i.val then (z 0).1 else !(z 0).1) →
 (∀ w, w ∈ [(z ⟨a,by omega⟩).2.val,(z ⟨a+1+b+1,by omega⟩).2.val,(z ⟨a+1+b+1+c,by omega⟩).2.val,
 (z ⟨a+1+b+1+c+1+d+1,by omega⟩).2.val] ↔ w ∈ ([0,5,6,56] : List Nat)) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
 (¬f 32 → ¬f 43 → ¬f 44 → f 50 → ¬f 52 → ¬f 58 → ¬f 59 → ¬f 61 → ¬f 64 → ¬f 89 → f 96 → ¬f 107 → ¬f 114 → ¬f 122 → ¬f 123 → ¬f 125 → f 128 → f 188 → False)
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
private theorem packedLeaf1 : packedH1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h32 h43 h44 h50 h52 h58 h59 h61 h64 h89 h96 h107 h114 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u48 := (R (R (R Z4124 u43 43) u107 107) u112 112)
  have u56 := (R (R (R Z4128 u43 43) u107 107) u120 120)
  have u62 := (R (R (R Z4130 u43 43) u107 107) u126 126)
  have u63 := (R (R (R Z4131 u43 43) u107 107) u127 127)
  have u54 := (R u62 (R u56 (R u50 Z2764 50) 56) 62)
  have good : Claims4 f s1835537 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1784,Z3880,(R u1 Z15 1)⟩,⟨(R u70 Z664 70),(R u57 Z2074 57),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1053 u69 69),(R u121 Z2529 121),(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u124 Z1421 124),Z3320,(R u124 Z1421 124),(R u124 Z1421 124)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1858,(R (R Z4053 u43 43) u107 107),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R (R Z760 u8 8) u32 32),(R Z2168 u122 122),(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,⟨(R u7 Z1126 7),(R Z2646 u123 123),(R u7 Z1126 7),(R u7 Z1126 7)⟩,⟨(R u96 Z1508 96),Z3446,(R u96 Z1508 96),(R u96 Z1508 96)⟩⟩,⟨⟨Z431,(R u70 Z1940 70),(R (R Z4123 u43 43) u107 107),Z431⟩,⟨(R (R Z894 u66 66) u114 114),(R Z2327 u125 125),(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,⟨(R u57 Z1220 57),Z2806,(R u57 Z1220 57),(R u57 Z1220 57)⟩,⟨(R Z1586 u127 127),Z3756,(R Z1586 u127 127),(R Z1586 u127 127)⟩⟩,⟨⟨Z578,(R u71 Z1999 71),Z578,Z578⟩,⟨Z999,(R (R (R Z2429 u107 107) u112 112) u127 127),Z999,Z999⟩,⟨(R (R Z1372 u89 89) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,⟨(R u65 Z1684 65),Z3827,(R u65 Z1684 65),(R u65 Z1684 65)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1828,Z3884,(R u65 Z33 65)⟩,⟨(R u70 Z677 70),(R u121 Z2107 121),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u70 Z1086 70),(R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58),(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1457,Z3335,Z1457,Z1457⟩⟩,⟨⟨(R u71 Z313 71),Z1883,(R (R Z4067 u43 43) u107 107),(R u71 Z313 71)⟩,⟨(R u65 Z824 65),(R (R Z2271 u107 107) u112 112),(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u71 Z1146 71),Z2713,(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨Z1513,Z3524,Z1513,Z1513⟩⟩,⟨⟨Z457,(R u70 Z1947 70),Z457,Z457⟩,⟨Z928,(R u62 (R u48 Z2332 48) 62),Z928,Z928⟩,⟨(R Z1291 u58 58),(R u63 (R u56 Z2815 56) 63),(R Z1291 u58 58),(R Z1291 u58 58)⟩,⟨(R u128 (R u96 Z1622 96) 128),Z3763,(R u128 (R u96 Z1622 96) 128),(R u128 (R u96 Z1622 96) 128)⟩⟩,⟨⟨Z610,(R u71 Z2004 71),Z610,Z610⟩,⟨Z1009,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z1009,Z1009⟩,⟨Z1403,(R u128 (R u124 Z3096 124) 128),Z1403,Z1403⟩,⟨(R u50 Z1705 50),Z3835,(R u50 Z1705 50),(R u50 Z1705 50)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1837,(R (R Z4022 u43 43) u107 107),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z717 71),(R (R Z2140 u44 44) u58 58),(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u70 Z1095 70),(R (R Z2616 u52 52) u59 59),(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨(R Z1478 u125 125),Z3376,(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨(R u65 Z399 65),Z1892,Z4084,(R u65 Z399 65)⟩,⟨(R Z840 u89 89),Z2306,(R Z840 u89 89),(R Z840 u89 89)⟩,⟨(R u71 Z1155 71),(R Z2747 u125 125),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R u63 Z1547 63),Z3577,(R u63 Z1547 63),(R u63 Z1547 63)⟩⟩,⟨⟨(R Z469 u66 66),(R u7 Z1967 7),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨Z939,(R u62 (R u48 Z2345 48) 62),Z939,Z939⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R Z2854 u120 120) u127 127),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,⟨Z1640,Z3780,Z1640,Z1640⟩⟩,⟨⟨Z625,(R u56 Z2023 56),Z625,Z625⟩,⟨Z1035,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z1035,Z1035⟩,⟨(R u124 (R u96 Z1408 96) 124),(R (R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62) u64 64),(R u124 (R u96 Z1408 96) 124),(R u124 (R u96 Z1408 96) 124)⟩,⟨Z1730,Z3866,Z1730,Z1730⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1843,Z4043,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u71 Z729 71),Z2161,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1105,Z2639,Z1105,Z1105⟩,⟨Z1486,Z3386,Z1486,Z1486⟩⟩,⟨⟨(R u65 Z412 65),(R u6 Z1912 6),Z4104,(R u65 Z412 65)⟩,⟨(R u50 Z860 50),Z2320,(R u50 Z860 50),(R u50 Z860 50)⟩,⟨(R (R Z1184 u8 8) u32 32),(R Z2752 u125 125),(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,⟨(R u96 Z1562 96),Z3663,(R u96 Z1562 96),(R u96 Z1562 96)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R u71 Z1988 71),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨Z952,Z2382,Z952,Z952⟩,⟨(R Z1321 u122 122),(R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64),(R Z1321 u122 122),(R Z1321 u122 122)⟩,⟨(R u65 Z1673 65),Z3801,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩,⟨⟨(R u6 Z638 6),(R (R (R Z2062 u72 72) u112 112) u120 120),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1043,(R u57 (R u50 Z2497 50) 57),Z1043,Z1043⟩,⟨(R u124 Z1416 124),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u124 Z1416 124),(R u124 Z1416 124)⟩,⟨(R (R Z1745 u66 66) u114 114),Z3875,(R (R Z1745 u66 66) u114 114),(R (R Z1745 u66 66) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1794 u67 67) u107 107),Z3881,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u70 Z667 70),(R u121 Z2096 121),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1057,(R u121 Z2531 121),Z1057,Z1057⟩,⟨(R Z1450 u61 61),Z3321,(R Z1450 u61 61),(R Z1450 u61 61)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1874 u5 5),Z4054,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u96 Z771 96),(R u124 Z2263 124),(R u96 Z771 96),(R u96 Z771 96)⟩,⟨(R u7 Z1127 7),(R u124 Z2681 124),(R u7 Z1127 7),(R u7 Z1127 7)⟩,⟨(R u96 Z1509 96),Z3469,(R u96 Z1509 96),(R u96 Z1509 96)⟩⟩,⟨⟨Z433,(R u70 Z1941 70),(R (R Z4126 u43 43) u107 107),Z433⟩,⟨(R (R Z896 u66 66) u114 114),(R Z2328 u125 125),(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,⟨(R u57 Z1223 57),(R u63 (R u56 Z2808 56) 63),(R u57 Z1223 57),(R u57 Z1223 57)⟩,⟨(R u128 (R u96 Z1617 96) 128),Z3759,(R u128 (R u96 Z1617 96) 128),(R u128 (R u96 Z1617 96) 128)⟩⟩,⟨⟨Z579,(R u71 Z2000 71),Z579,Z579⟩,⟨Z1001,(R (R (R Z2431 u107 107) u112 112) u127 127),Z1001,Z1001⟩,⟨Z1378,(R u121 Z2942 121),Z1378,Z1378⟩,⟨Z1687,Z3828,Z1687,Z1687⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1829,Z3885,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z679 70),(R u121 Z2109 121),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u70 Z1089 70),(R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1468,Z3341,Z1468,Z1468⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1886,Z4072,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u65 Z828 65),Z2276,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u71 Z1150 71),(R (R Z2721 u54 54) u61 61),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R u96 Z1518 96),Z3546,(R u96 Z1518 96),(R u96 Z1518 96)⟩⟩,⟨⟨Z463,(R u70 Z1949 70),Z463,Z463⟩,⟨Z931,(R u62 Z2335 62),Z931,Z931⟩,⟨(R Z1292 u58 58),Z2844,(R Z1292 u58 58),(R Z1292 u58 58)⟩,⟨(R u128 (R u96 Z1628 96) 128),Z3775,(R u128 (R u96 Z1628 96) 128),(R u128 (R u96 Z1628 96) 128)⟩⟩,⟨⟨Z616,Z2005,Z616,Z616⟩,⟨(R Z1027 u5 5),(R (R u48 (R Z2458 u44 44) 48) u64 64),(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R u124 Z1405 124),(R u124 Z3098 124),(R u124 Z1405 124),(R u124 Z1405 124)⟩,⟨(R u50 Z1707 50),Z3837,(R u50 Z1707 50),(R u50 Z1707 50)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1839,Z4023,(R u6 Z261 6)⟩,⟨(R u71 Z723 71),(R (R Z2141 u44 44) u58 58),(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u70 Z1100 70),Z2624,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R (R Z1479 u89 89) u125 125),Z3382,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨(R u65 Z403 65),Z1895,Z4085,(R u65 Z403 65)⟩,⟨Z845,Z2309,Z845,Z845⟩,⟨(R u71 Z1156 71),(R Z2748 u125 125),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R u63 Z1549 63),Z3589,(R u63 Z1549 63),(R u63 Z1549 63)⟩⟩,⟨⟨(R Z472 u66 66),(R u7 Z1968 7),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z942,Z2360,Z942,Z942⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z2856 u120 120) u127 127),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,⟨(R u1 Z1644 1),Z3784,(R u1 Z1644 1),(R u1 Z1644 1)⟩⟩,⟨⟨(R Z627 u69 69),(R u56 (R u48 Z2025 48) 56),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1037,(R u57 (R u50 Z2490 50) 57),Z1037,Z1037⟩,⟨(R u124 Z1410 124),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R u124 Z1410 124),(R u124 Z1410 124)⟩,⟨(R (R Z1742 u66 66) u114 114),Z3868,(R (R Z1742 u66 66) u114 114),(R (R Z1742 u66 66) u114 114)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1846,Z4049,(R u70 Z277 70)⟩,⟨(R u71 Z730 71),(R Z2164 u122 122),(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u7 Z1116 7),(R Z2641 u123 123),(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨Z1487,Z3388,Z1487,Z1487⟩⟩,⟨⟨(R Z417 u89 89),(R u6 Z1923 6),(R (R Z4113 u43 43) u107 107),(R Z417 u89 89)⟩,⟨Z873,(R Z2323 u125 125),Z873,Z873⟩,⟨(R u96 Z1194 96),(R (R (R Z2800 u114 114) u120 120) u126 126),(R u96 Z1194 96),(R u96 Z1194 96)⟩,⟨(R u96 Z1563 96),Z3710,(R u96 Z1563 96),(R u96 Z1563 96)⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R u71 Z1991 71),(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,⟨Z962,(R u63 (R u48 Z2385 48) 63),Z962,Z962⟩,⟨(R Z1344 u59 59),(R (R u56 (R Z2883 u54 54) 56) u64 64),(R Z1344 u59 59),(R Z1344 u59 59)⟩,⟨(R u65 Z1676 65),Z3806,(R u65 Z1676 65),(R u65 Z1676 65)⟩⟩,⟨⟨(R u6 Z644 6),Z2064,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1045,(R u57 Z2505 57),Z1045,Z1045⟩,⟨(R u124 Z1417 124),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u124 Z1417 124),(R u124 Z1417 124)⟩,⟨(R (R Z1768 u3 3) u43 43),Z3876,(R (R Z1768 u3 3) u43 43),(R (R Z1768 u3 3) u43 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1799,Z3882,(R u65 Z31 65)⟩,⟨(R u70 Z668 70),(R u121 Z2098 121),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u6 Z1071 6),(R u121 Z2532 121),(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨(R Z1451 u61 61),Z3328,(R Z1451 u61 61),(R Z1451 u61 61)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1875 u5 5),Z4058,(R u71 Z311 71)⟩,⟨(R u1 Z811 1),(R u124 Z2265 124),(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u7 Z1130 7),(R u124 Z2682 124),(R u7 Z1130 7),(R u7 Z1130 7)⟩,⟨(R u96 Z1510 96),Z3472,(R u96 Z1510 96),(R u96 Z1510 96)⟩⟩,⟨⟨Z437,(R u70 Z1944 70),(R (R Z4127 u43 43) u107 107),Z437⟩,⟨(R (R Z897 u66 66) u114 114),Z2329,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,⟨(R u57 Z1229 57),(R u63 (R u56 Z2811 56) 63),(R u57 Z1229 57),(R u57 Z1229 57)⟩,⟨(R u96 Z1618 96),Z3760,(R u96 Z1618 96),(R u96 Z1618 96)⟩⟩,⟨⟨Z580,(R u71 Z2002 71),Z580,Z580⟩,⟨Z1002,(R (R (R Z2433 u107 107) u112 112) u127 127),Z1002,Z1002⟩,⟨Z1389,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z1389,Z1389⟩,⟨Z1693,Z3829,Z1693,Z1693⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1832,Z4017,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u7 Z700 7),Z2117,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u70 Z1091 70),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨(R (R Z1476 u89 89) u125 125),Z3372,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨(R u1 Z373 1),Z1889,Z4079,(R u1 Z373 1)⟩,⟨(R u65 Z830 65),(R Z2297 u61 61),(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u71 Z1152 71),(R (R Z2722 u54 54) u61 61),(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R u96 Z1519 96),Z3566,(R u96 Z1519 96),(R u96 Z1519 96)⟩⟩,⟨⟨Z466,(R u70 Z1951 70),Z466,Z466⟩,⟨Z933,(R u62 (R u48 Z2341 48) 62),Z933,Z933⟩,⟨(R Z1294 u58 58),Z2845,(R Z1294 u58 58),(R Z1294 u58 58)⟩,⟨(R u128 (R u96 Z1629 96) 128),Z3776,(R u128 (R u96 Z1629 96) 128),(R u128 (R u96 Z1629 96) 128)⟩⟩,⟨⟨Z618,Z2011,Z618,Z618⟩,⟨Z1032,(R (R u48 Z2459 48) u64 64),Z1032,Z1032⟩,⟨(R u96 Z1406 96),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u96 Z1406 96),(R u96 Z1406 96)⟩,⟨(R Z1715 u2 2),Z3854,(R Z1715 u2 2),(R Z1715 u2 2)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1840,Z4034,(R u6 Z262 6)⟩,⟨(R u71 Z726 71),(R Z2142 u58 58),(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u70 Z1102 70),Z2627,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R (R Z1480 u89 89) u125 125),Z3384,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨(R u65 Z405 65),(R Z1900 u69 69),Z4102,(R u65 Z405 65)⟩,⟨Z847,Z2315,Z847,Z847⟩,⟨Z1163,(R Z2750 u125 125),Z1163,Z1163⟩,⟨(R u63 Z1550 63),Z3633,(R u63 Z1550 63),(R u63 Z1550 63)⟩⟩,⟨⟨Z503,(R u7 Z1976 7),Z503,Z503⟩,⟨(R Z945 u67 67),Z2362,(R Z945 u67 67),(R Z945 u67 67)⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R Z2857 u120 120) u127 127),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,⟨(R u1 Z1650 1),Z3786,(R u1 Z1650 1),(R u1 Z1650 1)⟩⟩,⟨⟨(R Z628 u69 69),(R u56 (R u48 Z2028 48) 56),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1039,(R u57 (R u50 Z2493 50) 57),Z1039,Z1039⟩,⟨(R u96 Z1412 96),(R u63 Z3231 63),(R u96 Z1412 96),(R u96 Z1412 96)⟩,⟨(R (R Z1743 u66 66) u114 114),Z3873,(R (R Z1743 u66 66) u114 114),(R (R Z1743 u66 66) u114 114)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1848,Z4051,(R u70 Z278 70)⟩,⟨(R u71 Z732 71),(R Z2166 u122 122),(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u7 Z1118 7),(R Z2642 u123 123),(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨(R u62 Z1488 62),Z3390,(R u62 Z1488 62),(R u62 Z1488 62)⟩⟩,⟨⟨Z421,(R u70 Z1935 70),Z4114,Z421⟩,⟨Z876,(R Z2325 u125 125),Z876,Z876⟩,⟨(R u96 Z1200 96),(R (R (R Z2801 u114 114) u120 120) u126 126),(R u96 Z1200 96),(R u96 Z1200 96)⟩,⟨(R u96 Z1565 96),Z3712,(R u96 Z1565 96),(R u96 Z1565 96)⟩⟩,⟨⟨Z560,(R u71 Z1994 71),Z560,Z560⟩,⟨Z978,(R u63 (R u48 Z2390 48) 63),Z978,Z978⟩,⟨(R (R Z1370 u89 89) u123 123),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,⟨(R u65 Z1679 65),Z3823,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩,⟨⟨(R u6 Z648 6),(R u57 Z2070 57),(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1048,(R u121 Z2525 121),Z1048,Z1048⟩,⟨(R u124 (R u96 Z1419 96) 124),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u124 (R u96 Z1419 96) 124),(R u124 (R u96 Z1419 96) 124)⟩,⟨Z1775,Z3877,Z1775,Z1775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1800,Z3883,(R u65 Z32 65)⟩,⟨(R u70 Z676 70),(R u121 Z2100 121),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u6 Z1074 6),(R Z2537 u114 114),(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨(R Z1453 u61 61),Z3333,(R Z1453 u61 61),(R Z1453 u61 61)⟩⟩,⟨⟨(R u71 Z312 71),Z1880,Z4066,(R u71 Z312 71)⟩,⟨(R u65 Z821 65),(R u124 Z2269 124),(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u71 Z1139 71),(R u124 Z2693 124),(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨Z1512,Z3519,Z1512,Z1512⟩⟩,⟨⟨Z440,(R u70 Z1946 70),Z4153,Z440⟩,⟨Z898,(R u48 Z2330 48),Z898,Z898⟩,⟨Z1269,(R u63 (R u56 Z2814 56) 63),Z1269,Z1269⟩,⟨(R u96 Z1621 96),Z3762,(R u96 Z1621 96),(R u96 Z1621 96)⟩⟩,⟨⟨(R Z602 u5 5),(R u71 Z2003 71),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1003,(R u48 Z2437 48),Z1003,Z1003⟩,⟨(R u96 Z1402 96),(R u128 (R u124 Z3095 124) 128),(R u96 Z1402 96),(R u96 Z1402 96)⟩,⟨(R u50 Z1701 50),Z3830,(R u50 Z1701 50),(R u50 Z1701 50)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1834,Z4020,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u7 Z706 7),(R (R Z2138 u44 44) u58 58),(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u70 Z1093 70),(R (R Z2615 u52 52) u59 59),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R (R Z1477 u89 89) u125 125),Z3373,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨(R u65 Z396 65),Z1890,(R (R Z4080 u43 43) u107 107),(R u65 Z396 65)⟩,⟨(R u65 Z837 65),(R Z2299 u61 61),(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R u71 Z1153 71),Z2745,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1534,Z3568,Z1534,Z1534⟩⟩,⟨⟨(R Z468 u66 66),Z1952,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨Z937,(R u62 (R u48 Z2343 48) 62),Z937,Z937⟩,⟨Z1312,(R (R Z2853 u120 120) u127 127),Z1312,Z1312⟩,⟨(R u96 Z1634 96),Z3778,(R u96 Z1634 96),(R u96 Z1634 96)⟩⟩,⟨⟨Z622,(R u56 (R u48 Z2019 48) 56),Z622,Z622⟩,⟨Z1034,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z1034,Z1034⟩,⟨(R u96 Z1407 96),(R (R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62) u64 64),(R u96 Z1407 96),(R u96 Z1407 96)⟩,⟨Z1721,Z3861,Z1721,Z1721⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1841,(R (R Z4038 u43 43) u107 107),(R u6 Z263 6)⟩,⟨(R u71 Z727 71),Z2158,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u70 Z1103 70),Z2630,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1481,Z3385,Z1481,Z1481⟩⟩,⟨⟨(R u65 Z409 65),(R Z1901 u69 69),(R (R Z4103 u43 43) u107 107),(R u65 Z409 65)⟩,⟨Z856,Z2317,Z856,Z856⟩,⟨(R u56 Z1176 56),(R Z2751 u125 125),(R u56 Z1176 56),(R u56 Z1176 56)⟩,⟨(R u96 Z1561 96),Z3651,(R u96 Z1561 96),(R u96 Z1561 96)⟩⟩,⟨⟨Z506,(R u7 Z1978 7),Z506,Z506⟩,⟨Z951,(R (R Z2381 u112 112) u126 126),Z951,Z951⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,⟨(R u65 Z1670 65),Z3787,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩,⟨⟨(R u6 Z635 6),(R (R (R Z2061 u72 72) u112 112) u120 120),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1041,(R u57 (R u50 Z2496 50) 57),Z1041,Z1041⟩,⟨(R u124 (R u96 Z1414 96) 124),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u124 (R u96 Z1414 96) 124),(R u124 (R u96 Z1414 96) 124)⟩,⟨(R (R Z1744 u66 66) u114 114),Z3874,(R (R Z1744 u66 66) u114 114),(R (R Z1744 u66 66) u114 114)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1852,Z4052,(R u70 Z279 70)⟩,⟨Z735,(R Z2167 u122 122),Z735,Z735⟩,⟨(R u7 Z1124 7),(R Z2644 u123 123),(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨(R u62 Z1500 62),Z3443,(R u62 Z1500 62),(R u62 Z1500 62)⟩⟩,⟨⟨Z424,(R u70 Z1938 70),Z4118,Z424⟩,⟨Z882,(R Z2326 u125 125),Z882,Z882⟩,⟨(R (R Z1212 u72 72) u120 120),(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R Z1212 u72 72) u120 120),(R (R Z1212 u72 72) u120 120)⟩,⟨(R u96 Z1566 96),Z3733,(R u96 Z1566 96),(R u96 Z1566 96)⟩⟩,⟨⟨Z577,(R u71 Z1997 71),Z577,Z577⟩,⟨Z981,(R u63 (R u48 Z2392 48) 63),Z981,Z981⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,⟨(R u65 Z1681 65),Z3826,(R u65 Z1681 65),(R u65 Z1681 65)⟩⟩,⟨⟨(R u6 Z653 6),(R u57 Z2072 57),(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1051 u69 69),(R u121 Z2528 121),(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R u124 (R u96 Z1420 96) 124),Z3319,(R u124 (R u96 Z1420 96) 124),(R u124 (R u96 Z1420 96) 124)⟩,⟨Z1778,Z3878,Z1778,Z1778⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1835537 ok1835537)
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
private theorem packedLeaf2 : packedH2 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  intro h32 h43 h44 h50 h52 h58 h59 h61 h64 h89 h96 h107 h114 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3817,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1045,Z1800,(R u50 Z2551 50)⟩,⟨⟨Z463,Z4085,Z463,Z463⟩,(R u57 Z1226 57),(R u7 Z1965 7),(R u50 Z2765 50)⟩,⟨(R u70 Z661 70),(R u96 Z1418 96),Z2161,Z2892⟩,⟨Z882,Z1571,Z2359,Z3382⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4027,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1086 70),Z1841,(R Z2642 u123 123)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4115,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2003 71),(R Z2805 u114 114)⟩,⟨(R u7 Z700 7),Z1468,(R Z2270 u107 107),(R (R Z3102 u122 122) u123 123)⟩,⟨Z925,(R u128 (R u96 Z1629 96) 128),Z2379,Z3473⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4045,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1126 7),Z1883,Z2700⟩,⟨⟨Z576,Z4136,Z576,Z576⟩,Z1356,Z2048,Z2829⟩,⟨Z752,(R u96 Z1508 96),Z2307,(R u128 Z3247 128)⟩,⟨Z963,(R u65 Z1685 65),(R Z2430 u107 107),Z3582⟩⟩,⟨⟨⟨Z427,Z4065,Z427,Z427⟩,Z1176,(R u6 Z1923 6),Z2742⟩,⟨⟨Z625,Z4159,Z625,Z625⟩,(R Z1396 u32 32),(R u121 Z2107 121),Z2849⟩,⟨(R u65 Z830 65),Z1534,Z2334,Z3318⟩,⟨Z999,(R (R Z1743 u66 66) u114 114),Z2488,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1055 u69 69),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R Z472 u66 66),Z4089,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1234 57),(R u7 Z1974 7),(R u50 Z2770 50)⟩,⟨(R u70 Z670 70),Z1428,(R Z2167 u122 122),(R u128 Z2902 128)⟩,⟨(R (R Z897 u66 66) u114 114),Z1578,Z2363,Z3388⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4031,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),Z1847,Z2679⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4120,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1312,Z2016,Z2810⟩,⟨(R u71 Z714 71),(R (R Z1479 u89 89) u125 125),(R Z2274 u107 107),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z931,(R u1 Z1647 1),Z2390,Z3495⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4049,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1139 71),Z1890,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z580,Z4141,Z580,Z580⟩,(R (R Z1372 u89 89) u123 123),(R Z2061 u72 72),Z2835⟩,⟨(R u96 Z777 96),Z1512,Z2317,(R u128 Z3298 128)⟩,⟨(R (R Z975 u52 52) u148 148),Z1698,Z2435,Z3602⟩⟩,⟨⟨⟨Z434,Z4069,Z434,Z434⟩,Z1190,(R u70 Z1938 70),(R Z2750 u125 125)⟩,⟨⟨(R Z632 u69 69),Z4163,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1405,Z2124,Z2855⟩,⟨Z845,Z1552,Z2339,Z3327⟩,⟨Z1003,Z1749,(R u57 (R u50 Z2497 50) 57),Z3670⟩⟩⟩,⟨⟨⟨⟨Z161,Z4016,Z161,Z161⟩,(R u6 Z1065 6),Z1829,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4105,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1274,(R u71 Z1988 71),Z2782⟩,⟨(R u70 Z677 70),(R (R Z1450 u61 61) u157 157),Z2261,(R u57 Z2927 57)⟩,⟨Z905,(R u128 (R u96 Z1617 96) 128),Z2368,Z3417⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4036,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1103 70),Z1851,Z2683⟩,⟨⟨Z557,(R (R Z4124 u43 43) u107 107),Z557,Z557⟩,(R (R Z1320 u89 89) u122 122),Z2028,Z2814⟩,⟨(R u71 Z726 71),Z1487,Z2283,(R (R Z3209 u122 122) u125 125)⟩,⟨Z939,(R u65 Z1670 65),(R Z2404 u43 43),Z3517⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4055,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1148 71),(R Z1901 u69 69),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z609,Z4145,Z609,Z609⟩,Z1378,(R u57 Z2070 57),Z2839⟩,⟨(R u1 Z795 1),Z1517,(R Z2326 u125 125),(R u128 Z3304 128)⟩,⟨Z980,(R u50 Z1707 50),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3632⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4074,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u96 Z1200 96),(R u70 Z1946 70),(R u50 Z2754 50)⟩,⟨⟨(R u6 Z641 6),Z4167,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1409,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2862⟩,⟨Z856,(R u96 Z1562 96),Z2343,Z3357⟩,⟨(R Z1027 u5 5),Z1773,(R u121 Z2525 121),Z3743⟩⟩⟩,⟨⟨⟨⟨Z187,Z4021,Z187,Z187⟩,(R u6 Z1073 6),Z1834,Z2627⟩,⟨⟨Z506,Z4111,Z506,Z506⟩,Z1286,(R u71 Z1997 71),(R Z2800 u114 114)⟩,⟨(R u7 Z688 7),(R (R Z1454 u61 61) u157 157),Z2265,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨Z916,(R u128 (R u96 Z1622 96) 128),Z2374,Z3446⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4040,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1118 7),(R Z1875 u5 5),(R Z2694 u114 114)⟩,⟨⟨Z566,(R (R Z4129 u43 43) u107 107),Z566,Z566⟩,(R (R Z1344 u59 59) u155 155),Z2038,Z2820⟩,⟨(R u71 Z732 71),Z1499,(R (R Z2302 u61 61) u173 173),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z949 u67 67),(R u65 Z1679 65),Z2416,Z3546⟩⟩,⟨⟨⟨(R Z417 u89 89),Z4060,(R Z417 u89 89),(R Z417 u89 89)⟩,(R u71 Z1155 71),(R u6 Z1915 6),Z2733⟩,⟨⟨Z616,Z4155,Z616,Z616⟩,Z1389,(R u57 Z2083 57),Z2844⟩,⟨(R u1 Z811 1),(R u96 Z1522 96),Z2330,(R u128 (R u96 Z3309 96) 128)⟩,⟨Z986,Z1721,(R u128 Z2467 128),Z3642⟩⟩,⟨⟨⟨Z454,Z4079,Z454,Z454⟩,(R Z1212 u72 72),(R u70 Z1951 70),(R u50 Z2760 50)⟩,⟨(R u6 Z648 6),(R u96 Z1414 96),Z2150,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z866 u2 2),(R u96 Z1566 96),Z2351,Z3375⟩,⟨Z1037,(R (R Z1794 u67 67) u107 107),(R u121 Z2532 121),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3818,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1048,Z1812,(R u50 Z2560 50)⟩,⟨⟨Z466,Z4086,Z466,Z466⟩,(R u57 Z1229 57),(R u7 Z1967 7),(R u50 Z2766 50)⟩,⟨(R u70 Z664 70),(R u96 Z1419 96),(R Z2164 u122 122),(R u128 Z2896 128)⟩,⟨(R (R Z894 u66 66) u114 114),Z1572,Z2360,Z3384⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4028,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1089 70),Z1842,(R Z2644 u123 123)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4117,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2004 71),Z2806⟩,⟨(R u7 Z701 7),(R (R Z1476 u89 89) u125 125),(R Z2271 u107 107),Z3158⟩,⟨Z926,(R u128 (R u96 Z1633 96) 128),Z2381,Z3488⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4046,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1127 7),Z1884,Z2703⟩,⟨⟨Z577,Z4137,Z577,Z577⟩,Z1365,Z2049,Z2832⟩,⟨(R (R Z760 u8 8) u32 32),(R u96 Z1509 96),Z2309,(R (R Z3263 u123 123) u125 125)⟩,⟨Z965,Z1687,(R Z2431 u107 107),Z3586⟩⟩,⟨⟨⟨Z428,Z4066,Z428,Z428⟩,(R (R Z1184 u8 8) u32 32),(R u6 Z1924 6),Z2745⟩,⟨⟨(R Z627 u69 69),Z4160,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1402 96),(R u121 Z2109 121),Z2850⟩,⟨(R u65 Z834 65),Z1547,Z2335,Z3319⟩,⟨Z1000,(R (R Z1744 u66 66) u114 114),(R u57 (R u50 Z2490 50) 57),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1056 u69 69),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z474,Z4102,Z474,Z474⟩,(R u57 Z1235 57),(R u7 Z1976 7),(R u50 Z2771 50)⟩,⟨(R u70 Z673 70),Z1430,(R Z2168 u122 122),(R u128 Z2903 128)⟩,⟨Z898,Z1586,Z2365,Z3390⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4032,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),Z1848,Z2680⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4121,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1317 u89 89) u122 122),Z2019,Z2811⟩,⟨(R u71 Z717 71),(R (R Z1480 u89 89) u125 125),Z2276,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z933,(R u1 Z1649 1),Z2392,Z3500⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4051,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1142 71),Z1892,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z590,Z4142,Z590,Z590⟩,(R Z1373 u123 123),(R Z2062 u72 72),Z2836⟩,⟨(R u96 Z784 96),Z1513,Z2320,(R u128 (R u96 Z3299 96) 128)⟩,⟨(R (R Z977 u52 52) u148 148),(R u50 Z1701 50),Z2437,Z3610⟩⟩,⟨⟨⟨Z437,Z4071,Z437,Z437⟩,(R u96 Z1191 96),(R u70 Z1940 70),(R Z2751 u125 125)⟩,⟨⟨Z633,Z4164,Z633,Z633⟩,(R u96 Z1406 96),Z2126,Z2856⟩,⟨Z847,Z1553,Z2340,Z3328⟩,⟨Z1004,Z1752,(R u57 Z2499 57),Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4017,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1067 6),Z1831,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z4107,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,Z1275,(R u71 Z1991 71),Z2783⟩,⟨(R u70 Z679 70),(R (R Z1451 u61 61) u157 157),Z2262,(R u57 Z2928 57)⟩,⟨Z907,(R u96 Z1618 96),Z2369,Z3425⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4037,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1105,Z1852,Z2690⟩,⟨⟨Z560,(R (R Z4126 u43 43) u107 107),Z560,Z560⟩,(R Z1321 u122 122),(R Z2033 u8 8),Z2815⟩,⟨(R u71 Z727 71),Z1488,(R (R Z2297 u61 61) u173 173),Z3211⟩,⟨Z942,(R u65 Z1673 65),Z2410,Z3519⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4057,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),Z1905,Z2729⟩,⟨⟨Z610,Z4146,Z610,Z610⟩,Z1379,(R u57 Z2072 57),Z2840⟩,⟨(R u1 Z798 1),(R u96 Z1518 96),(R Z2327 u125 125),(R u128 (R u96 Z3305 96) 128)⟩,⟨Z981,(R u50 Z1710 50),(R (R Z2459 u64 64) u176 176),Z3633⟩⟩,⟨⟨⟨Z448,Z4075,Z448,Z448⟩,Z1202,(R u70 Z1947 70),Z2755⟩,⟨(R u6 Z642 6),Z1410,(R (R Z2142 u58 58) u170 170),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u50 Z858 50),(R u96 Z1563 96),Z2345,Z3359⟩,⟨Z1032,Z1775,(R u121 Z2528 121),Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z4022 u43 43) u107 107),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),Z1837,Z2633⟩,⟨⟨Z512,Z4112,Z512,Z512⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1999 71),(R Z2801 u114 114)⟩,⟨(R u7 Z694 7),Z1456,Z2266,Z3052⟩,⟨(R Z919 u3 3),(R u128 (R u96 Z1623 96) 128),Z2376,Z3469⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4042,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1120 7),Z1879,(R Z2695 u114 114)⟩,⟨⟨Z569,(R (R Z4130 u43 43) u107 107),Z569,Z569⟩,(R (R Z1345 u59 59) u155 155),Z2040,Z2821⟩,⟨Z735,Z1500,Z2303,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z950 u67 67),(R u65 Z1681 65),Z2422,Z3550⟩⟩,⟨⟨⟨Z421,Z4061,Z421,Z421⟩,(R u71 Z1156 71),(R u6 Z1918 6),Z2736⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,Z1390,(R u121 Z2096 121),Z2845⟩,⟨(R u65 Z821 65),(R u96 Z1523 96),Z2331,(R u128 (R u96 Z3310 96) 128)⟩,⟨Z990,Z1724,(R u128 Z2473 128),Z3644⟩⟩,⟨⟨⟨Z457,(R (R Z4080 u43 43) u107 107),Z457,Z457⟩,(R u57 Z1220 57),Z1952,Z2761⟩,⟨(R u6 Z650 6),Z1415,Z2154,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z872,(R u96 Z1567 96),Z2356,Z3376⟩,⟨Z1039,(R (R Z1796 u67 67) u107 107),(R Z2537 u114 114),Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3823,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1051 u69 69),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R Z468 u66 66),Z4087,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1231 57),(R u7 Z1968 7),Z2767⟩,⟨(R u70 Z667 70),(R u96 Z1420 96),Z2165,(R u128 Z2899 128)⟩,⟨(R (R Z895 u66 66) u114 114),Z1575,Z2361,Z3385⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4029,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1091 70),Z1845,(R Z2645 u123 123)⟩,⟨⟨Z527,Z4118,Z527,Z527⟩,Z1306,Z2005,Z2807⟩,⟨(R u7 Z704 7),(R (R Z1477 u89 89) u125 125),(R Z2272 u107 107),Z3178⟩,⟨Z928,(R u96 Z1634 96),Z2382,Z3489⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4047,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1129 7),Z1886,Z2707⟩,⟨⟨Z578,Z4138,Z578,Z578⟩,(R (R Z1370 u89 89) u123 123),Z2051,Z2833⟩,⟨Z769,(R u96 Z1510 96),Z2311,(R u128 (R u96 Z3294 96) 128)⟩,⟨(R Z972 u148 148),Z1693,(R Z2433 u107 107),Z3598⟩⟩,⟨⟨⟨Z431,(R (R Z4067 u43 43) u107 107),Z431,Z431⟩,(R (R Z1187 u8 8) u32 32),(R u6 Z1925 6),(R Z2747 u125 125)⟩,⟨⟨(R Z628 u69 69),Z4161,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1403,Z2117,Z2853⟩,⟨(R u65 Z837 65),Z1549,Z2336,Z3320⟩,⟨Z1001,(R (R Z1745 u66 66) u114 114),(R u57 (R u50 Z2493 50) 57),Z3665⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3868,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1057,Z1827,Z2594⟩,⟨⟨Z477,(R (R Z4103 u43 43) u107 107),Z477,Z477⟩,Z1269,(R u7 Z1977 7),Z2777⟩,⟨(R u70 Z674 70),Z1431,(R Z2169 u122 122),Z2908⟩,⟨Z900,(R u96 Z1614 96),Z2366,Z3413⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4033,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1100 70),Z1849,Z2681⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4122,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1318 u89 89) u122 122),Z2022,Z2812⟩,⟨(R u71 Z721 71),Z1481,Z2278,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z935,(R u1 Z1653 1),Z2396,Z3501⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4052,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1144 71),Z1895,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R Z601 u5 5),Z4143,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1374 u89 89) u123 123),(R Z2063 u72 72),Z2837⟩,⟨(R Z787 u72 72),Z1514,(R Z2323 u125 125),(R u128 (R u96 Z3300 96) 128)⟩,⟨Z978,Z1704,Z2439,Z3611⟩⟩,⟨⟨⟨Z440,Z4072,Z440,Z440⟩,(R u96 Z1194 96),(R u70 Z1941 70),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z635 6),Z4165,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u96 Z1407 96),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2857⟩,⟨(R u50 Z849 50),(R Z1555 u32 32),Z2341,Z3351⟩,⟨Z1013,(R (R Z1768 u3 3) u43 43),(R u57 Z2503 57),Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4018,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1069 6),Z1832,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z501,Z4108,Z501,Z501⟩,Z1277,(R u71 Z1993 71),Z2787⟩,⟨Z682,(R (R Z1452 u61 61) u157 157),Z2263,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z911,(R u128 (R u96 Z1620 96) 128),Z2371,Z3427⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4038 u43 43) u107 107),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1110,Z1866,Z2692⟩,⟨⟨Z562,(R (R Z4127 u43 43) u107 107),Z562,Z562⟩,Z1322,(R Z2034 u8 8),Z2817⟩,⟨(R u71 Z729 71),Z1490,(R (R Z2299 u61 61) u173 173),Z3231⟩,⟨(R Z945 u67 67),(R u65 Z1675 65),Z2411,Z3524⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4058,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1152 71),(R u6 Z1912 6),Z2730⟩,⟨⟨Z612,Z4153,Z612,Z612⟩,Z1384,(R u57 Z2074 57),Z2841⟩,⟨(R u1 Z804 1),(R u96 Z1519 96),(R Z2328 u125 125),(R u128 (R u96 Z3306 96) 128)⟩,⟨Z984,(R Z1715 u2 2),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3635⟩⟩,⟨⟨⟨Z450,Z4076,Z450,Z450⟩,(R u96 Z1204 96),(R u70 Z1949 70),(R u50 Z2758 50)⟩,⟨(R u6 Z644 6),(R u96 Z1412 96),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u50 Z860 50),(R u96 Z1564 96),Z2346,Z3372⟩,⟨Z1034,Z1778,(R u121 Z2529 121),Z3754⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4024,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1076 6),Z1839,Z2639⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R (R Z4113 u43 43) u107 107),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z2000 71),(R Z2802 u114 114)⟩,⟨(R u7 Z695 7),Z1457,Z2267,(R u128 Z3095 128)⟩,⟨(R Z921 u3 3),(R u128 (R u96 Z1626 96) 128),Z2377,Z3470⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4043,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1122 7),Z1880,(R Z2697 u114 114)⟩,⟨⟨Z574,(R (R Z4131 u43 43) u107 107),Z574,Z574⟩,(R (R Z1346 u59 59) u155 155),Z2042,Z2823⟩,⟨Z739,(R Z1502 u32 32),Z2304,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z951,(R u65 Z1682 65),Z2424,Z3551⟩⟩,⟨⟨⟨Z424,Z4062,Z424,Z424⟩,Z1158,(R u6 Z1920 6),Z2738⟩,⟨⟨Z619,Z4157,Z619,Z619⟩,Z1391,(R u121 Z2098 121),Z2846⟩,⟨(R u65 Z824 65),Z1525,Z2332,(R u128 Z3311 128)⟩,⟨Z993,Z1730,(R u128 Z2475 128),Z3645⟩⟩,⟨⟨⟨Z459,Z4082,Z459,Z459⟩,(R u57 Z1223 57),Z1958,Z2762⟩,⟨(R u6 Z651 6),Z1416,Z2156,(R u128 Z2887 128)⟩,⟨Z873,(R u96 Z1569 96),Z2357,Z3378⟩,⟨Z1041,(R (R Z1798 u67 67) u107 107),(R u50 Z2547 50),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1053 u69 69),(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R Z469 u66 66),Z4088,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1232 57),(R u7 Z1973 7),Z2768⟩,⟨(R u70 Z668 70),Z1421,(R Z2166 u122 122),(R u128 Z2900 128)⟩,⟨(R (R Z896 u66 66) u114 114),Z1576,Z2362,Z3386⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4030,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1093 70),Z1846,(R Z2646 u123 123)⟩,⟨⟨Z538,Z4119,Z538,Z538⟩,Z1307,Z2011,Z2808⟩,⟨(R u7 Z706 7),(R Z1478 u125 125),(R Z2273 u107 107),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z929,(R u1 Z1644 1),Z2385,Z3491⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4048,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1130 7),Z1889,Z2713⟩,⟨⟨Z579,Z4139,Z579,Z579⟩,(R (R Z1371 u89 89) u123 123),(R Z2059 u72 72),Z2834⟩,⟨(R u96 Z771 96),(R u96 Z1511 96),Z2315,(R u128 (R u96 Z3297 96) 128)⟩,⟨(R (R Z973 u52 52) u148 148),(R u50 Z1696 50),(R Z2434 u107 107),Z3599⟩⟩,⟨⟨⟨Z433,Z4068,Z433,Z433⟩,(R (R Z1189 u8 8) u32 32),(R u70 Z1935 70),(R Z2748 u125 125)⟩,⟨⟨(R Z631 u69 69),Z4162,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1404,Z2122,Z2854⟩,⟨(R Z840 u89 89),Z1550,Z2337,Z3321⟩,⟨Z1002,Z1746,(R u57 (R u50 Z2496 50) 57),Z3668⟩⟩⟩,⟨⟨⟨⟨Z141,Z4015,Z141,Z141⟩,(R u6 Z1063 6),Z1828,Z2607⟩,⟨⟨Z480,Z4104,Z480,Z480⟩,Z1272,(R u7 Z1978 7),Z2781⟩,⟨(R u70 Z676 70),Z1439,Z2260,(R u57 Z2926 57)⟩,⟨Z902,(R u96 Z1616 96),Z2367,Z3415⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4034,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1102 70),Z1850,Z2682⟩,⟨⟨Z554,(R (R Z4123 u43 43) u107 107),Z554,Z554⟩,(R (R Z1319 u89 89) u122 122),Z2025,Z2813⟩,⟨(R u71 Z723 71),Z1486,Z2280,(R u128 Z3198 128)⟩,⟨Z937,(R u1 Z1655 1),Z2398,Z3505⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4053 u43 43) u107 107),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1146 71),(R Z1900 u69 69),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z602 u5 5),Z4144,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1375,Z2064,Z2838⟩,⟨Z792,Z1516,(R Z2325 u125 125),(R u128 (R u96 Z3303 96) 128)⟩,⟨Z979,(R u50 Z1705 50),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3613⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4073,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1196,(R u70 Z1944 70),Z2753⟩,⟨⟨(R u6 Z638 6),Z4166,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1408 96),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2859⟩,⟨(R u50 Z854 50),(R u96 Z1561 96),Z2342,Z3352⟩,⟨(R Z1025 u5 5),(R (R Z1772 u3 3) u43 43),(R u57 Z2505 57),Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4020,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1071 6),Z1833,Z2624⟩,⟨⟨Z503,Z4109,Z503,Z503⟩,Z1280,(R u71 Z1994 71),Z2788⟩,⟨Z686,(R (R Z1453 u61 61) u157 157),Z2264,(R u121 Z2942 121)⟩,⟨Z913,(R u96 Z1621 96),Z2372,Z3443⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4039,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1116 7),(R Z1874 u5 5),Z2693⟩,⟨⟨Z564,(R (R Z4128 u43 43) u107 107),Z564,Z564⟩,Z1333,(R Z2035 u8 8),Z2819⟩,⟨(R u71 Z730 71),Z1491,(R (R Z2301 u61 61) u173 173),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z947 u67 67),(R u65 Z1676 65),Z2412,Z3545⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4059,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1153 71),(R u6 Z1914 6),Z2732⟩,⟨⟨Z613,Z4154,Z613,Z613⟩,Z1385,(R u57 Z2081 57),Z2843⟩,⟨(R u1 Z806 1),(R u96 Z1520 96),Z2329,(R u128 (R u96 Z3308 96) 128)⟩,⟨Z985,Z1720,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3641⟩⟩,⟨⟨⟨Z451,Z4078,Z451,Z451⟩,(R u96 Z1207 96),(R u70 Z1950 70),(R u50 Z2759 50)⟩,⟨(R u6 Z647 6),(R u96 Z1413 96),Z2147,(R (R Z2883 u64 64) u184 184)⟩,⟨(R u50 Z863 50),(R u96 Z1565 96),Z2348,Z3373⟩,⟨Z1035,Z1784,(R u121 Z2531 121),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4026,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1077 6),Z1840,(R Z2641 u123 123)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4114,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z2002 71),(R Z2804 u114 114)⟩,⟨(R u7 Z697 7),Z1462,Z2269,Z3098⟩,⟨(R Z924 u3 3),(R u128 (R u96 Z1628 96) 128),Z2378,Z3472⟩⟩,⟨⟨⟨Z368,Z4044,Z368,Z368⟩,(R u7 Z1124 7),Z1881,(R Z2699 u114 114)⟩,⟨⟨Z575,Z4132,Z575,Z575⟩,Z1354,Z2043,Z2824⟩,⟨Z746,(R Z1505 u32 32),Z2306,(R u128 Z3245 128)⟩,⟨Z962,(R u65 Z1684 65),(R Z2429 u107 107),Z3581⟩⟩,⟨⟨⟨Z425,Z4063,Z425,Z425⟩,Z1163,(R u6 Z1921 6),Z2739⟩,⟨⟨Z622,Z4158,Z622,Z622⟩,Z1395,(R u121 Z2100 121),Z2847⟩,⟨(R u65 Z828 65),Z1526,Z2333,Z3317⟩,⟨Z998,(R (R Z1742 u66 66) u114 114),Z2483,Z3651⟩⟩,⟨⟨⟨Z460,Z4084,Z460,Z460⟩,(R u57 Z1225 57),(R u7 Z1962 7),(R u50 Z2764 50)⟩,⟨(R u6 Z653 6),Z1417,Z2158,(R u128 Z2890 128)⟩,⟨Z876,(R u96 Z1570 96),Z2358,Z3380⟩,⟨Z1043,Z1799,(R u50 Z2548 50),Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
set_option maxHeartbeats 8000000 in
private theorem packedJoin : packedH1 → packedH2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro g1 g2 z inj adj a b c d e len hb hc hd sh he
  let f := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  dsimp only
  intro h32 h43 h44 h50 h52 h58 h59 h61 h64 h89 h96 h107 h114 h122 h123 h125 h128
  by_cases h188 : f 188
  · exact g2 z inj adj a b c d e len hb hc hd sh he h32 h43 h44 h50 h52 h58 h59 h61 h64 h89 h96 h107 h114 h122 h123 h125 h128 h188
  · exact g1 z inj adj a b c d e len hb hc hd sh he h32 h43 h44 h50 h52 h58 h59 h61 h64 h89 h96 h107 h114 h122 h123 h125 h128 h188

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := packedJoin packedLeaf1 packedLeaf2
