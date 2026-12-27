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
private def s2304538 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (lf 129205167022243) (lf 46734412128323) (lf 56631493189671)) (node (node (lf 30238247673875) (lf 119856968712216) (lf 30238247673875) (lf 30238247673875)) (lf 3691405347) (lf 129207314800843) (lf 17114685615)) (node (node (lf 10537361557) (lf 123159530176596) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 14295916739) (lf 3416479)) (node (lf 15235080355) (lf 69823216705583) (lf 68725718556749) (lf 3473717))) (node (node (node (lf 368669) (lf 3391851) (lf 368669) (lf 368669)) (lf 12684992683) (lf 56630151028807) (lf 7047274537)) (node (node (lf 18143619768329) (lf 126455112319016) (lf 18143619768329) (lf 18143619768329)) (lf 1499191) (lf 14027432139) (lf 679987)) (node (node (lf 86441664369572614550798358) (lf 136354475212896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911276715) (lf 117112082825364) (lf 3260687)) (node (lf 56628540153895) (lf 105015911309471) (lf 6376087583) (lf 3350935))) (node (node (node (lf 1204243) (lf 3506547) (lf 1204243) (lf 1204243)) (lf 11879702699) (lf 12101424440460528091144) (lf 59930565173323)) (node (node (lf 101715631349897) (lf 139650191573046) (lf 101715631349897) (lf 101715631349897)) (lf 4362543159) (lf 1712335) (lf 136904768684216)) (node (node (lf 53328528777241) (lf 139654620758136) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860077) (lf 123709622395033) (lf 3522841)) (node (lf 127005875364007) (lf 11806208975238511067168) (lf 1144037465621381278) (lf 3408201))) (node (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (lf 4362477613) (lf 8560262138234951729288) (lf 7315742765)) (node (node (lf 102815008776339) (lf 1572928) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023593) (lf 123709085573325) (lf 25636626494)) (node (lf 1008911880453079192) (lf 864795044787617948) (lf 122060489179290) (lf 3227943)) (node (lf 8560118009301034123400) (lf 5033730115) (lf 1013431976446263456) (lf 3490133)))) (node (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (lf 3020251173) (lf 112713432342723) (lf 1612345848116068390)) (node (node (lf 3691175955) (lf 128653061865496) (lf 3691175955) (lf 3691175955)) (lf 12550856883) (lf 1679437) (lf 139653682086062)) (node (node (lf 12684861589) (lf 136353669906516) (lf 12684861589) (lf 12684861589)) (lf 34638576115755) (lf 981901281160872082) (lf 3547567)) (node (lf 2751766563) (lf 96111964126363120197550110) (lf 1826911) (lf 3408183))) (node (node (node (lf 1417373) (lf 3285391) (lf 1417373) (lf 1417373)) (lf 15906250925) (lf 6912860231) (lf 8121032745)) (node (node (lf 10330428900450345598984) (lf 139649252048936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 34638307581975) (lf 15906513101) (lf 1728691)) (node (node (lf 10671579287) (lf 1917034) (lf 10671579287) (lf 10671579287)) (lf 855787295844221098) (lf 188022797254726) (lf 3522835)) (node (lf 56628540203047) (lf 140200551833775) (lf 8523603999) (lf 3506497))) (node (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 110514274869385) (lf 1630362445917274154)) (node (node (lf 7969822190145161560200) (lf 119859250413626) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558569) (lf 14966972615) (lf 208915598770268)) (node (lf 10625756950164884652056) (lf 8389140541) (lf 1117015867454554264) (lf 3277083)) (node (lf 26940786663461) (lf 106115691389105) (lf 53332689952801) (lf 3244363))) (node (node (node (lf 1946361877) (lf 3383707) (lf 1946361877) (lf 1946361877)) (lf 106114751783085) (lf 58829040083011) (lf 8389500973)) (node (node (lf 837756402579759250) (lf 138551351017536) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719513) (lf 123159329751244) (lf 210015244501054)) (node (lf 2885984291) (lf 35738356244535) (lf 53332555817037) (lf 3457321)) (node (lf 58827026554915) (lf 5570617411) (lf 6913024067) (lf 3424599)))) (node (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 112163609419970) (lf 15638257831)) (node (node (lf 100615985504407) (lf 100066832859176) (lf 100615985504407) (lf 100615985504407)) (lf 12550824083) (lf 7315497035) (lf 7315726417)) (node (node (lf 2214846487) (lf 1785946) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 1531274456545771540) (lf 3195149)) (node (lf 11275640994) (lf 106115691405471) (lf 53332690034719) (lf 3522871))) (node (node (node (lf 385055) (lf 3457393) (lf 385055) (lf 385055)) (lf 8707709976289488486564) (lf 113263121064130) (lf 136904835915945)) (node (node (lf 101715094462601) (lf 116560447045686) (lf 101715094462601) (lf 101715094462601)) (lf 11437260579116744491030) (lf 5436465227) (lf 206716307046456)) (node (node (lf 14966579351) (lf 128658296356966) (lf 14966579351) (lf 14966579351)) (lf 855786745484361882) (lf 1540282755110715414) (lf 3162391)) (node (lf 96218610196643) (lf 9371810785588483047582) (lf 123710025195679) (lf 3227973))) (node (node (node (lf 10403094675) (lf 3506553) (lf 10403094675) (lf 10403094675)) (lf 1433767) (lf 128107132035269) (lf 130307900137643)) (node (node (lf 50031738740763) (lf 128655343566906) (lf 50031738740763) (lf 50031738740763)) (lf 66524279136281) (lf 53331750412361) (lf 1711436585126035516)) (node (lf 123705863954585) (lf 8389107741) (lf 12765570287955625001034) (lf 3244321)) (node (lf 89464347826477860678582280) (lf 7121298999747529801888) (lf 1585320401457250336) (lf 3457359))) (node (node (node (lf 117108257235091) (lf 3506559) (lf 117108257235091) (lf 117108257235091)) (lf 105564995961004) (lf 58829979607107) (lf 138554371817676)) (node (node (lf 6241361947) (lf 123158724870216) (lf 6241361947) (lf 6241361947)) (lf 136901614297241) (lf 6107603027) (lf 3187075)) (node (lf 6644097059) (lf 35738356211759) (lf 68725718605909) (lf 3260715)) (node (lf 10994736874783114616866) (lf 13624713411) (lf 13060772241828601151522) (lf 3359067)))) (node (node (node (node (lf 110512261243017) (lf 3424615) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 1630279) (lf 1044962122311188646)) (node (node (lf 100066162565266) (lf 116559507521576) (lf 100066162565266) (lf 100066162565266)) (lf 1387141674337452052) (lf 6241755205) (lf 202317387923504)) (node (node (lf 4228112411) (lf 139652607492186) (lf 4228112411) (lf 4228112411)) (lf 105016045559963) (lf 118761551708356) (lf 3326221)) (node (lf 30239321546787) (lf 140200686117047) (lf 69825498701903) (lf 3522875))) (node (node (node (lf 1433759) (lf 3359091) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 44535120453701) (lf 136355080093864)) (node (node (lf 101715631349909) (lf 126456051843126) (lf 101715631349909) (lf 101715631349909)) (lf 828762948696850582) (lf 6375989319) (lf 136904835801273)) (node (node (lf 35736342749209) (lf 136355146301546) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311931) (lf 136903762026697) (lf 3375385)) (node (lf 127005875314855) (lf 35738356162593) (lf 140202699612319) (lf 3211591))) (node (node (node (lf 14161207443) (lf 3375485) (lf 14161207443) (lf 14161207443)) (lf 3288719401) (lf 128107668971721) (lf 1062978719843958954)) (node (node (lf 10404369013426501156891) (lf 109964048269376) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3825541145) (lf 5436448841) (lf 16980476092)) (node (lf 123708011454617) (lf 139100906021037) (lf 122610245001371) (lf 3195173)) (node (lf 128104984289417) (lf 869299194036617376) (lf 123709958062288) (lf 3342673))) (node (node (node (lf 116558434312338) (lf 102264782405656) (lf 116558434312338) (lf 116558434312338)) (lf 483379) (lf 120410282221763) (lf 17114685671)) (node (node (lf 4093878293) (lf 136352864600136) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 680003) (lf 3260675)) (node (lf 11476967587) (lf 69823350956063) (lf 68725987057749) (lf 3178801)) (node (lf 129205167038635) (lf 14161633475) (lf 15772442819) (lf 3195229))))) (node (node (node (node (node (lf 548883) (lf 3375457) (lf 548883) (lf 548883)) (lf 837765199746654370) (lf 46734412161093) (lf 1612345848116297798)) (node (node (lf 1677910035) (lf 123155503644696) (lf 1677910035) (lf 1677910035)) (lf 3691405331) (lf 129207314768067) (lf 17114652879)) (node (node (lf 12684861595) (lf 1736788) (lf 12684861595) (lf 12684861595)) (lf 34638710399027) (lf 14295916691) (lf 3449251)) (node (lf 15235113123) (lf 69823216705567) (lf 68725718556701) (lf 3506485))) (node (node (node (lf 630813) (lf 3441003) (lf 630813) (lf 630813)) (lf 15906218155) (lf 6912811079) (lf 66527500755017)) (node (node (lf 18143619751945) (lf 128654135607336) (lf 18143619751945) (lf 18143619751945)) (lf 34638441930791) (lf 13758980293) (lf 203416228479026)) (node (node (lf 10805829787) (lf 138553498501216) (lf 10805829787) (lf 10805829787)) (lf 105015911276699) (lf 118761551593620) (lf 3293455)) (node (lf 30239724199971) (lf 140200551866551) (lf 69825364451407) (lf 3375425))) (node (node (node (lf 1543675923) (lf 3539315) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 12101532526851584983048) (lf 59930565173291)) (node (node (lf 6789122479188201341064) (lf 105565599039546) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3825655849) (lf 13893198023) (lf 136904768684216)) (node (node (lf 53330676293661) (lf 139654889193596) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860061) (lf 136904298930329) (lf 3162395)) (node (lf 819750800968704162) (lf 11806208974138999439392) (lf 1144036915530023070) (lf 3424585))) (node (node (node (lf 1677893651) (lf 3506557) (lf 1677893651) (lf 1677893651)) (lf 4362477609) (lf 8560262142083443769480) (lf 68726792478797)) (node (node (lf 120407194820755) (lf 126456722931776) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023577) (lf 123709085573321) (lf 210015244501054)) (node (lf 1008911880453062808) (lf 1135011022429847708) (lf 120410617757850) (lf 3309863)) (node (lf 1400875) (lf 5570601027) (lf 123709555343520) (lf 3539285)))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (lf 4094009387) (lf 117111478853827) (lf 1612345298024710182)) (node (node (lf 3691241495) (lf 136349643374616) (lf 3691241495) (lf 3691241495)) (lf 12282388643) (lf 5436448843) (lf 128658297176238)) (node (node (lf 846764701413228692) (lf 138552693194836) (lf 846764701413228692) (lf 846764701413228692)) (lf 34638576050203) (lf 1744981) (lf 3383707)) (node (lf 3020234789) (lf 96114251527134608856825886) (lf 6510338139) (lf 3424567))) (node (node (node (lf 1679517) (lf 3375473) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 12027736546106405347394) (lf 7047028777)) (node (node (lf 10330428900450345582600) (lf 102266795671606) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11437260579666835947558) (lf 15906480325) (lf 15168323762)) (node (node (lf 12819095707) (lf 2031736) (lf 12819095707) (lf 12819095707)) (lf 855787295844221082) (lf 188022797254678) (lf 3178773)) (node (lf 10846928735012546469922) (lf 140200551833759) (lf 105785658228184424664121374) (lf 3522881))) (node (node (node (lf 5570256915) (lf 3424633) (lf 5570256915) (lf 5570256915)) (lf 12819226795) (lf 119311039013063) (lf 1630361895557480490)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (lf 35737953558553) (lf 1695943) (lf 208915598770236)) (node (lf 10625756967207516225564) (lf 68723839311917) (lf 1794139) (lf 3408159)) (node (lf 31339370061863) (lf 106115691389089) (lf 1585320401457348688) (lf 3342667))) (node (node (node (lf 5704458261) (lf 3408255) (lf 5704458261) (lf 5704458261)) (lf 106114751783081) (lf 58829979623499) (lf 13429788191944845393964)) (node (node (lf 981871590655615122) (lf 139650862661696) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184567) (lf 123159329751240) (lf 17114587327)) (node (lf 6644080675) (lf 35738356244527) (lf 68725987057755) (lf 3162411)) (node (lf 58827831894059) (lf 6644359235) (lf 6913024035) (lf 3473751)))) (node (node (node (node (lf 40134926082057) (lf 3309923) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 116561655931074) (lf 128108608413863)) (node (node (lf 86871620378770) (lf 102265856147496) (lf 86871620378770) (lf 86871620378770)) (lf 3825623061) (lf 5436448837) (lf 7315529777)) (node (node (lf 4228128799) (lf 126458467762266) (lf 4228128799) (lf 4228128799)) (lf 11584825526706189451290) (lf 1531270608053633044) (lf 3244301)) (node (lf 11544076450) (lf 140200686117051) (lf 6510338127) (lf 3359035))) (node (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (lf 1433647) (lf 126457663258823) (lf 128108608430249)) (node (node (lf 119307280507017) (lf 119858981978166) (lf 119307280507017) (lf 119307280507017)) (lf 105015777091751) (lf 5436465223) (lf 25233924152)) (node (node (lf 14966841503) (lf 136354877866086) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 123709622493385) (lf 3211543)) (node (lf 100616656707747) (lf 9371806279240076607646) (lf 140202833862863) (lf 3260741))) (node (node (node (lf 12013707411) (lf 3539321) (lf 12013707411) (lf 12013707411)) (lf 1564847) (lf 128107668906181) (lf 15772442795)) (node (node (lf 50031738707987) (lf 136351925076026) (lf 50031738707987) (lf 50031738707987)) (lf 4362543145) (lf 5436465225) (lf 2072812)) (node (lf 123708011454623) (lf 106115557187757) (lf 12765570287955625000986) (lf 3277089)) (node (lf 89464347826477860678565896) (lf 869299194305118384) (lf 1585320401323032608) (lf 3539279))) (node (node (node (lf 117108525670547) (lf 3539327) (lf 117108525670547) (lf 117108525670547)) (lf 105564995961000) (lf 12175256455500821782594) (lf 138554371817644)) (node (node (lf 2214830101) (lf 1638472) (lf 2214830101) (lf 2214830101)) (lf 106115288604825) (lf 5704933443) (lf 3195139)) (node (lf 6644129827) (lf 35738356211743) (lf 68725718605901) (lf 3309867)) (node (lf 102816082665643) (lf 15235326147) (lf 15772475619) (lf 3391835)))) (node (node (node (node (lf 11275534473) (lf 3457383) (lf 11275534473) (lf 11275534473)) (lf 90673421238059478307651620) (lf 4899528771) (lf 1908841)) (node (node (lf 1253401) (lf 119858042454056) (lf 1253401) (lf 1253401)) (lf 1387139474911428628) (lf 7315497029) (lf 202317119488048)) (node (node (lf 6375596059) (lf 1835104) (lf 6375596059) (lf 6375596059)) (lf 103916399648939) (lf 972894631594852500) (lf 3162383)) (node (lf 56627600613411) (lf 140200686117039) (lf 69825498701855) (lf 3211583))) (node (node (node (lf 1695903) (lf 3391859) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 57729259987013) (lf 128108541313192)) (node (node (lf 101715094446217) (lf 128655075131446) (lf 101715094446217) (lf 101715094446217)) (lf 855785096552431766) (lf 12322848423588720623686) (lf 16712007896)) (node (node (lf 53328528793625) (lf 138554169589866) (lf 53328528793625) (lf 53328528793625)) (lf 4094124077) (lf 119311307448473) (lf 3408153)) (node (lf 100617059360931) (lf 96716463925156082222497824) (lf 1144037465621479630) (lf 3227975))) (node (node (node (lf 12013756563) (lf 3391869) (lf 12013756563) (lf 12013756563)) (lf 4362477615) (lf 8560262142083443769540) (lf 1941613)) (node (node (lf 102815008792731) (lf 116561118134336) (lf 102815008792731) (lf 102815008792731)) (lf 8120639529) (lf 6510223437) (lf 16980476092)) (node (lf 864779649745649816) (lf 139100906021021) (lf 120410684874907) (lf 3227941)) (node (lf 6789194545579406164104) (lf 869298094524989600) (lf 1013431976446263456) (lf 3375445))) (node (node (node (lf 116558702747794) (lf 105563317338136) (lf 116558702747794) (lf 116558702747794)) (lf 417827) (lf 129207314784459) (lf 15772475599)) (node (node (lf 6241361941) (lf 138551887888456) (lf 6241361941) (lf 6241361941)) (lf 864792845495894168) (lf 679955) (lf 3293443)) (node (lf 15235063971) (lf 34638576148527) (lf 53332555767837) (lf 3375413)) (node (lf 102816082649251) (lf 8338874188302428700867) (lf 15772442787) (lf 3277149))))) (node (node (node (node (node (lf 548899) (lf 3408225) (lf 548899) (lf 548899)) (lf 1053937981860438178) (lf 1459208065542299714) (lf 1612345848116297766)) (node (node (lf 2080579607) (lf 1245208) (lf 2080579607) (lf 2080579607)) (lf 3959840803) (lf 981897982156300482) (lf 17114652847)) (node (node (lf 10805813397) (lf 126458065109076) (lf 10805813397) (lf 10805813397)) (lf 34638710399019) (lf 14698569923) (lf 3482023)) (node (lf 8338730055520019054755) (lf 69823216672815) (lf 105180088500219139439820828) (lf 3522869))) (node (node (node (lf 630829) (lf 3457387) (lf 630829) (lf 630829)) (lf 11879686309) (lf 5302181955) (lf 66527500754985)) (node (node (lf 10330428900450345598996) (lf 136350717116456) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339772698647) (lf 15906480331) (lf 1859795)) (node (node (lf 12819112095) (lf 139653010145376) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 6376022087) (lf 3326223)) (node (lf 56628003266595) (lf 140200551866543) (lf 69825364451359) (lf 3408193))) (node (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 12101532530700077023240) (lf 1630362445917470794)) (node (node (lf 7969714099905612644488) (lf 109963645616186) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825655833) (lf 14966972619) (lf 136904768684216)) (node (lf 53330676293657) (lf 4362575917) (lf 136903761928345) (lf 3195163)) (node (lf 1035923583082487970) (lf 106115691421881) (lf 1843297) (lf 3457353))) (node (node (node (lf 46731190509587) (lf 3539325) (lf 46731190509587) (lf 46731190509587)) (lf 11215908654132681343016) (lf 8560262142083443753096) (lf 68726792478765)) (node (node (lf 120409073901723) (lf 128655746220096) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 123709085556937) (lf 210015244501054)) (node (lf 1335331) (lf 1135012671898615964) (lf 999919527894007962) (lf 3408169)) (node (lf 58827831877675) (lf 6644342851) (lf 1859683) (lf 3359063)))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (lf 7315234859) (lf 117111747289283) (lf 15638257891)) (node (node (lf 10256632915856673923090) (lf 138548666662936) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12282388627) (lf 5167996997) (lf 139653681889454)) (node (node (lf 1302559) (lf 139652204838996) (lf 1302559) (lf 1302559)) (lf 94902964506261946789871642) (lf 51132995624981) (lf 3227913)) (node (lf 1315075283132653602) (lf 106115691405495) (lf 53332690034767) (lf 3473719))) (node (node (node (lf 1679533) (lf 3408241) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 127007083520195) (lf 66527500509225)) (node (node (lf 101715094462613) (lf 105565330604086) (lf 101715094462613) (lf 101715094462613)) (lf 11437260579666835947542) (lf 1062963875027697860) (lf 2039929)) (node (node (lf 14966579355) (lf 2064508) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 188021991850006) (lf 3227925)) (node (lf 10847144907794660253730) (lf 7084410014100092207262) (lf 123710025195727) (lf 3547567))) (node (node (node (lf 82814444134824463330082835) (lf 3449251) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1433771) (lf 114912455614601) (lf 15906726091)) (node (node (lf 32437539397651) (lf 1523770) (lf 32437539397651) (lf 32437539397651)) (lf 66524816023607) (lf 1827023) (lf 208915598639164)) (node (lf 106113677910173) (lf 68723839311901) (lf 52233044189211) (lf 3178785)) (node (lf 57728186064937) (lf 106115691323553) (lf 12986944728738600452128) (lf 3375437))) (node (node (node (lf 5704491029) (lf 3441023) (lf 5704491029) (lf 5704491029)) (lf 106114751766697) (lf 50033081278531) (lf 139104127639757)) (node (node (lf 2214830107) (lf 116561655005256) (lf 2214830107) (lf 2214830107)) (lf 101717107875993) (lf 1728595) (lf 17114579134)) (node (lf 2886000675) (lf 35738356244511) (lf 53332555816989) (lf 3195179)) (node (lf 58827831861283) (lf 6644392003) (lf 7181459523) (lf 3490135)))) (node (node (node (node (lf 145138219417609) (lf 3359079) (lf 145138219417609) (lf 145138219417609)) (lf 4094009381) (lf 116561924366530) (lf 15504007367)) (node (node (lf 100065759912082) (lf 105564391079976) (lf 100065759912082) (lf 100065759912082)) (lf 4094058517) (lf 6241787981) (lf 202317388120144)) (node (node (lf 6375612447) (lf 128657491050586) (lf 6375612447) (lf 6375612447)) (lf 11584834533905444192282) (lf 12544200348022960848916) (lf 3260685)) (node (lf 11544101029) (lf 106115691372719) (lf 8523620447) (lf 3391803))) (node (node (node (lf 647215) (lf 3506545) (lf 647215) (lf 647215)) (lf 3288719403) (lf 126457663250626) (lf 136904835670185)) (node (node (lf 119309428007063) (lf 123157516910646) (lf 119309428007063) (lf 119309428007063)) (lf 855785096552530086) (lf 6376005711) (lf 206716307046456)) (node (node (lf 8191210140627843104918) (lf 138553901154406) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4362575931) (lf 136904298930389) (lf 3277079)) (node (lf 127004935774371) (lf 1581121) (lf 140202833862815) (lf 3342661))) (node (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 119310502109321) (lf 15772246187)) (node (node (lf 10404224882845128286226) (lf 138550948364346) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4362543129) (lf 6510223439) (lf 16980476092)) (node (lf 123705863938201) (lf 106115557187741) (lf 12765570287405265141786) (lf 3457315)) (node (lf 101716168319113) (lf 869299194305118368) (lf 123710025179297) (lf 3178833))) (node (node (node (lf 117108525703317) (lf 92369177608216) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 12175328513094859710530) (lf 130307833036972)) (node (node (lf 4093911069) (lf 126457259802696) (lf 4093911069) (lf 4093911069)) (lf 136902151184553) (lf 5704933395) (lf 3219847)) (node (lf 87650737709102135901454371) (lf 69823350956087) (lf 68725718605853) (lf 3440941)) (node (lf 102815948431523) (lf 13624729795) (lf 15504007363) (lf 3440987)))) (node (node (node (node (lf 13423018121) (lf 3539303) (lf 13423018121) (lf 13423018121)) (lf 11879686315) (lf 56629748359235) (lf 8121032807)) (node (node (lf 18143619768341) (lf 123156577386536) (lf 18143619768341) (lf 18143619768341)) (lf 1387141673934684180) (lf 7315628109) (lf 811091)) (node (node (lf 4228112407) (lf 126458870415456) (lf 4228112407) (lf 4228112407)) (lf 103916399648923) (lf 118761551708308) (lf 3211535)) (node (lf 30239724216359) (lf 140200686117023) (lf 6376087631) (lf 3244351))) (node (node (node (lf 1695919) (lf 3424627) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 40136939708425) (lf 136355079848104)) (node (node (lf 119307280490633) (lf 136351656640566) (lf 119307280490633) (lf 119307280490633)) (lf 855784546461073558) (lf 14027448523) (lf 16712007864)) (node (node (lf 53330676293663) (lf 139653681234026) (lf 53330676293663) (lf 53330676293663)) (lf 4094124061) (lf 136903762026649) (lf 3424537)) (node (lf 127005338427555) (lf 11806208975238779568176) (lf 1008928926708908190) (lf 3342663))) (node (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (lf 35737416605737) (lf 7969930299079227113608) (lf 8389501035)) (node (node (lf 120407194837147) (lf 119859653066816) (lf 120407194837147) (lf 120407194837147)) (lf 8120639513) (lf 6510223433) (lf 2089087)) (node (lf 1008894837821505688) (lf 139101174472877) (lf 122060489244874) (lf 3309861)) (node (lf 8560081976655523119240) (lf 1597507) (lf 123709958062240) (lf 3391829))) (node (node (node (lf 116558702772373) (lf 109961363914776) (lf 116558702772373) (lf 116558702772373)) (lf 417811) (lf 120410416439491) (lf 15772475567)) (node (node (lf 6241624093) (lf 139651399532616) (lf 6241624093) (lf 6241624093)) (lf 1116998273120780440) (lf 6107586627) (lf 3326211)) (node (lf 11476983971) (lf 34638576148511) (lf 68725987057741) (lf 3391797)) (node (lf 129204361715875) (lf 1613893) (lf 1053968771877191842) (lf 3342685))))) (node (node (node (node (node (lf 141841429446674) (lf 3440993) (lf 141841429446674) (lf 141841429446674)) (lf 3288703019) (lf 1459212463857246274) (lf 13208337187768711561254)) (node (node (lf 3691192343) (lf 126454038577176) (lf 3691192343) (lf 3691192343)) (lf 3959840787) (lf 1053955576194228418) (lf 139653682086094)) (node (node (lf 12684894365) (lf 128657088397396) (lf 12684894365) (lf 12684894365)) (lf 33539064487979) (lf 14698569875) (lf 3514795)) (node (lf 1351717) (lf 69823216672799) (lf 105181121531399715726917660) (lf 3359031))) (node (node (node (lf 147339658756124) (lf 3309933) (lf 147339658756124) (lf 147339658756124)) (lf 12685025453) (lf 6912794691) (lf 8121032777)) (node (node (lf 10330428896601853558792) (lf 138549740404776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 30239992635415) (lf 14027432133) (lf 1859763)) (node (node (lf 14966595743) (lf 1884262) (lf 14966595743) (lf 14966595743)) (lf 102816351084699) (lf 6375923735) (lf 3490067)) (node (lf 56628540137507) (lf 140200551866527) (lf 8523604047) (lf 3440961))) (node (node (node (lf 5570207763) (lf 3375481) (lf 5570207763) (lf 5570207763)) (lf 1450159) (lf 12101532530700077006856) (lf 1630362445917470762)) (node (node (lf 7969822190145161576584) (lf 116560715481146) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8120639543) (lf 1695947) (lf 2072701)) (node (lf 10625612834976808796184) (lf 4362575901) (lf 1008925627771322520) (lf 3244315)) (node (lf 1384489) (lf 106115691421857) (lf 53332690051153) (lf 3162443))) (node (node (node (lf 5704425491) (lf 3359103) (lf 5704425491) (lf 5704425491)) (lf 97318524526761) (lf 1663051) (lf 8389501005)) (node (node (lf 120409073868947) (lf 136352327729216) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719529) (lf 114912791199944) (lf 210015244501054)) (node (lf 2617548835) (lf 1564735) (lf 53332555817045) (lf 3424553)) (node (lf 32438747488291) (lf 5033746499) (lf 7181492323) (lf 3408215)))) (node (node (node (node (lf 13020446866) (lf 3539297) (lf 13020446866) (lf 13020446866)) (lf 3288703013) (lf 117111747322053) (lf 128108608643239)) (node (node (lf 100615582834835) (lf 139648178307096) (lf 100615582834835) (lf 100615582834835)) (lf 12550824099) (lf 6241755211) (lf 139653413453998)) (node (node (lf 2214846491) (lf 123159932829786) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 1531274456545771588) (lf 3178765)) (node (lf 95119098552483) (lf 106115691405487) (lf 69825498701915) (lf 3506487))) (node (node (node (lf 13691617436) (lf 3441009) (lf 13691617436) (lf 13691617436)) (lf 15906349229) (lf 127007486189767) (lf 136904835915977)) (node (node (lf 119307280507029) (lf 109963377180726) (lf 119307280507029) (lf 119307280507029)) (lf 11437233557518980268054) (lf 1695823) (lf 25233924200)) (node (node (lf 12819095703) (lf 2080894) (lf 12819095703) (lf 12819095703)) (lf 846779546229620890) (lf 188022797156374) (lf 3277077)) (node (lf 10847144912193109418018) (lf 9371810785588751483038) (lf 140202833862875) (lf 3178821))) (node (node (node (lf 10134659219) (lf 3473785) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 119310502125705) (lf 15906726059)) (node (node (lf 50031738724379) (lf 126456320278586) (lf 50031738724379) (lf 50031738724379)) (lf 31339772715033) (lf 1712209) (lf 1711436585126035516)) (node (lf 106113677910169) (lf 8389107757) (lf 51133398278171) (lf 3211553)) (node (lf 89464347826477860678582308) (lf 106115557171361) (lf 1585320401457348640) (lf 3440975))) (node (node (node (lf 10182981046451145187346) (lf 3473791) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 97318457409704) (lf 58829979639883) (lf 139104127639725)) (node (node (lf 1946378261) (lf 119860189937736) (lf 1946378261) (lf 1946378261)) (lf 136901614297257) (lf 696403) (lf 3162371)) (node (lf 3422871587) (lf 69823350956091) (lf 51133398294605) (lf 3244331)) (node (lf 10994520702001000833058) (lf 13356277955) (lf 7181459491) (lf 3539287)))) (node (node (node (node (lf 145140367032329) (lf 3408231) (lf 145140367032329) (lf 145140367032329)) (lf 7315234853) (lf 116561924391109) (lf 15504007335)) (node (node (lf 100066162573463) (lf 109962437656616) (lf 100066162573463) (lf 100066162573463)) (lf 1387141674337452068) (lf 7315529805) (lf 202317388120112)) (node (node (lf 2080595991) (lf 136354072559706) (lf 2080595991) (lf 2080595991)) (lf 105016045559987) (lf 119311307415701) (lf 3293453)) (node (lf 1368103) (lf 106115691372703) (lf 6510338079) (lf 3440955))) (node (node (node (lf 148439304618014) (lf 3539313) (lf 148439304618014) (lf 148439304618014)) (lf 3288719399) (lf 1646665) (lf 136355080093896)) (node (node (lf 88520954912905) (lf 1490998) (lf 88520954912905) (lf 88520954912905)) (lf 855785096552530070) (lf 5302214727) (lf 206716307046456)) (node (node (lf 1318945) (lf 139653412798566) (lf 1318945) (lf 1318945)) (lf 35738222026797) (lf 123709622493337) (lf 3326231)) (node (lf 100617059377319) (lf 35738356260913) (lf 140202699612367) (lf 3162439))) (node (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (lf 35737416622121) (lf 128106595131529) (lf 129207851638955)) (node (node (lf 10404368998033204142098) (lf 139650460008506) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8120705081) (lf 53331750395977) (lf 2072764)) (node (lf 123708011454621) (lf 139101174472891) (lf 122610245066907) (lf 3178789)) (node (lf 128105521160357) (lf 869299194305052832) (lf 123710025113761) (lf 3211601))) (node (node (node (lf 85772108734610) (lf 100065759117336) (lf 85772108734610) (lf 85772108734610)) (lf 450611) (lf 120410416455883) (lf 138554371571884)) (node (node (lf 6241394717) (lf 128656283091016) (lf 6241394717) (lf 6241394717)) (lf 136902151184537) (lf 745555) (lf 3227907)) (node (lf 11208532131) (lf 69823350956079) (lf 53332555767885) (lf 3522861)) (node (lf 129204227498147) (lf 15235342531) (lf 15504007331) (lf 3490139)))) (node (node (node (node (lf 13423149193) (lf 3359083) (lf 13423149193) (lf 13423149193)) (lf 11611234469) (lf 5302198343) (lf 7047274569)) (node (node (lf 13745439023113) (lf 1376296) (lf 13745439023113) (lf 13745439023113)) (lf 1387141674337337364) (lf 100344827939109294114947140) (lf 811059)) (node (node (lf 6375858207) (lf 128657893703776) (lf 6375858207) (lf 6375858207)) (lf 103916399583387) (lf 972894631594852500) (lf 3244303)) (node (lf 56628003282983) (lf 105015911309487) (lf 8523604059) (lf 3309887))) (node (node (node (lf 13825851550) (lf 3473779) (lf 13825851550) (lf 13825851550)) (lf 4228243495) (lf 12101532530700077023300) (lf 1925227)) (node (node (lf 119309428007061) (lf 138550679928886) (lf 119309428007061) (lf 119309428007061)) (lf 1515577) (lf 14966989007) (lf 16711876792)) (node (node (lf 35736342732825) (lf 138555109113976) (lf 35736342732825) (lf 35736342732825)) (lf 8389107771) (lf 136904298930377) (lf 3490073)) (node (lf 127005875298467) (lf 11806208975238779568160) (lf 1144037465621479582) (lf 3375433))) (node (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288703017) (lf 8560226109437932765320) (lf 7315742797)) (node (node (lf 120409073885339) (lf 123158187999296) (lf 120409073885339) (lf 120409073885339)) (lf 35737953443865) (lf 12396644407632502292552) (lf 25636626526)) (node (lf 1008911880453079196) (lf 139101174472861) (lf 122060489244826) (lf 3211559)) (node (lf 8560118005452542083208) (lf 4765294659) (lf 123709957996704) (lf 3424597))) (node (node (node (lf 1237015) (lf 116558433779736) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 129206509461699) (lf 17114685647)) (node (node (lf 10805813403) (lf 119860995244116) (lf 10805813403) (lf 10805813403)) (lf 1116998273120665752) (lf 14698586323) (lf 3350935)) (node (lf 12013854883) (lf 69823216705591) (lf 68725987057693) (lf 3424565)) (node (lf 129205167055019) (lf 46734143692867) (lf 1892455) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x249a4a2c101005d 0x22b24a3c92b0c3a 0x24124a4c2c705ae 0x1874357494b8c3a) (w 0x253e0dc8618929b 0x18624a8c61d0d61 0xbb40634953836a 0x20e4434884692ab)) (q (w 0x2566381885e92af 0x1c7401b495b8d92 0x1bcc42b871c92bb 0x6a44afc007006e) (w 0xd243654961834e 0x25961bf86e092c7 0x15724a7c6a7129d 0xba4b3c4810b6e))) (q (q (w 0x1aba4b4c66f0cda 0x1e1a4b5c70b108e 0x2154377496d90d2 0x1bbc42a870e92df) (w 0x3a4b8c007004e 0x25d62fc89738bf6 0x25de2fc84830cb1 0x1c424bcc6ef000d)) (q (w 0x1c7437ac0270dea 0x1c7633f803e8e23 0x11ec017497b8d02 0x25fe06f896892fb) (w 0xa3c4c0c291001d 0xd6c1ac802e9307 0x261e1ad8968930b 0x141c4c4c505001d)))) (q (q (q (w 0x1f6a4c6c5631317 0x17cc355498f8e16 0x1c043be82989323 0x16e42db803e9327) (w 0x1b5632786d4932b 0x1f924cbc42311e1 0x6841554999931e 0x267604382ac9337)) (q (w 0x4d24cfc0e70abd 0x20cc40d49a182c6 0x25823c6c78d1037 0x21224d1c08b0112) (w 0xe9401f49a590ba 0xc742af49a7874e 0x129436949a98d52 0x26b60fd83309357))) (q (q (w 0x26be2528223005d 0x26c62418201001d 0xfa4d9c477007d 0x21a440f49b584a6) (w 0x18c430c481f90b2 0x132c01f49b7836a 0x132c4da49b98d0a 0x1f1c42a87ae9377)) (q (w 0xf842468473080a 0xefc04e82ac937b 0x1dec3d1878b0532 0x219c436870b0e06) (w 0x150c35f49bf84ee 0x270e43488149383 0x271613c833f052d 0x1d243b8c8290ee1))))) (q (q (q (q (w 0x26964d2877c938f 0x13dc2ce84290a51 0x1eee42287ba9393 0x1fa44e5c84d10d9) (w 0x273e2148602939b 0x1e4a4e8c2eb0d7d 0x274e18787938e16 0x1d824eac2eb0d79)) (q (w 0x15ac3664761908a 0x212c426882e93af 0x180c4e1884693b3 0x2776434886693b7) (w 0x278637089df908e 0x1f724f1c9dd0f7d 0x1f063e089e590ba 0x1f844f3c80d0f05))) (q (q (w 0x1f824f5c29b13d3 0x277c35947078e0e 0x27be1ae802e93db 0x1c044f8c8490d65) (w 0x1e124fac7dd13e7 0x27cc3be47858e12 0x27de27f855e93e7 0x216a380c701102d)) (q (w 0x27ee42489f990ba 0x219c36f49fd8d9a 0x28063bd89ff8e16 0x280e31882f50d79) (w 0x20e2502c4810ac9 0x281e351877b10d2 0x1b32382c7050ed1 0x13bc28947698672)))) (q (q (q (w 0x282e14482b69413 0xcaa506c4830ac5 0x1d12507c28906ae 0x21343d3474590ae) (w 0x21543a14a119096 0x284e381884a8e87 0x28563c388690f45 0x1b8250bc40f0a31)) (q (w 0x27844a849cb9396 0x1cfe406873e9433 0x1b7a50dc85d0ef9 0x286c3d24a1d8b32) (w 0x28862b585ce943f 0x201a4c7c98f10cd 0x93c01f47038e06 0x1cee50d873a9447))) (q (q (w 0x289636f89dd1005 0xcaa513c5950dc5 0x282a514c2890746 0x25643ef4a0b871a) (w 0x25664ac877e9457 0xcc23b3c84d0ecd 0x1a842894a2d81ce 0x1f7442e8804945f)) (q (w 0x13dc2c585528fbb 0x205443487be9463 0x28d626e85d09467 0x1c9251bc33f0621) (w 0xf4237fc0370dfe 0x12d436f472584d6 0x1cc442a874c9473 0x28f621186029477)))))) (q (q (q (q (q (w 0x29062f38a3f8c3a 0x1f92270c4e10959 0x21343f44a4390d2 0x27364e685288fd3) (w 0x29162118595144e 0x1654523c3750dc5 0x292e42e87649493 0xae2526c9dd10b1)) (q (w 0xdd43704a4f832e 0x294e4f2884894a3 0x1ada52ac37f144d 0x162c2e74a5794a6) (w 0x296e4f086ae94b3 0x1aba3e2c8330f89 0x297e4368a5d9426 0x1aca530c8490d5d))) (q (q (w 0xb5c3594a63859a 0x1df6525877c94cb 0x1bb2525c683007d 0x4c0554a678732) (w 0x1b5a535c2d914d3 0x18ac44f4a6d86be 0xe744dd4a6f91e6 0xb9c15a4a718dda)) (q (w 0x27be1af89ee94e7 0x105253ac1b903c1 0x1f1a53bc3f10946 0xdbc37247c790aa) (w 0x11c423589708dcb 0x1ac14c4a7981a6 0x29f61a486cc94f7 0x25e253fc4230a51)))) (q (q (q (w 0x1ac28846f18de2 0x212a540c4ef12f3 0xb74359495b92b6 0x1c3e38780269507) (w 0xb5c13c8335052d 0x2a1e19a83be950b 0x28224b5c96b1029 0x1a414c4a0980d6)) (q (w 0x191c24884729513 0x9dc15644738c96 0x85410783c28923 0x2a2e043852c8c97) (w 0x1bca388c711006d 0x10f405346f390ae 0x272c3c5443d8a5a 0xdd4546c2ab1397))) (q (q (w 0x2a4613f86a2951f 0x1ce63c388690e71 0x21c3c3c3690559 0x2a5626e86949527) (w 0x15e42888a2b0d9d 0x165436f4a9789de 0x1c2638487aa9533 0xa7a3d5c5fd0d55)) (q (w 0x6fc30c4a9b93e6 0x1a8c4ab86b4953b 0x2a7e277851092af 0x117a550c2ef0571) (w 0x141c0744aa38832 0x2a9e521877a954b 0x172a554c17b0d55 0x13bc2874aab8b16))))) (q (q (q (q (w 0x2abe1318696955b 0x14aa553caa70531 0x1f6c043870b0fca 0x2ace043852a9563) (w 0x211a55ac05d01d5 0x200c2e74ab79486 0x51429587e50e16 0x1c0c425470b810e)) (q (w 0x1f9c42e883a8e07 0x2400585fc8fcb 0x1fb4406878e9097 0x2aee17186b29573) (w 0x20624fac9f50a21 0x2af64368819909a 0x21b43c5c84d0f15 0xdd452382ab157f))) (q (q (w 0x1814380883a9583 0x172a380c1a10d46 0x6843024ac389ba 0x2b1e035829a958b) (w 0xcc2564c7030d5d 0x212c35546538ca6 0x2b3606585529597 0x2b263138ac91585)) (q (w 0x2012567c5e70c05 0x173c3668ad193f2 0x256e4ad86b095a7 0x1b2456aca4d0dbd) (w 0x20ae434882a95af 0x2b6634a886790ce 0x1d3256dc9c310b1 0x200a4b7c00712de)))) (q (q (q (w 0xcfc3664add9486 0x2b8617583d895bf 0x1b42571c4f71565 0x207c3234ae593f6) (w 0x2ba632e86c895cf 0x1aba405c80d1015 0x108c29649db93b6 0x1c7e38f803695d7)) (q (w 0x2bb615689a30555 0x1422154c2a90c11 0x1b7a284c009001a 0x2bc62118aef939a) (w 0xa62579c36f0dc1 0x143a3f0c7e113ce 0x2bd635789e794a6 0x2bde21184dd087d))) (q (q (w 0x14a257cc8331061 0x2af436f4afb8832 0x2bfe4ef86de95fb 0x206c3f54b018d5e) (w 0x2c1629486031607 0x260c3554b078846 0xf6e17383da9613 0xcc2585c05b01d1)) (q (w 0x206c30146578cae 0x1e463d68790961b 0x2c3e42f878b0559 0x2c3a3e1c84d0f85) (w 0x2c4613b8a7d0582 0x1cf2586cb0d10dd 0x21c436f473d909a 0x1aaa589c7ed101a))))))) (q (q (q (q (q (q (w 0x21343ef4b158512 0x1b24515850e8fbf 0x2c6614482bc962f 0x26258dc09d153d) (w 0x2c7606380c9009e 0xa5a58fc3a30579 0x20a439a4b2184f2 0x1cd601b808d0e42)) (q (w 0x2c8e35187e50a51 0x2c9648b853911dd 0x1c6a593c3f1090d 0x1f94559471b90aa) (w 0x40c2b147e59522 0x15841fc84869523 0xe6c01f43f98abe 0x9e413b88aa9653))) (q (q (w 0x2cb61d4803e9657 0xfa597c22706c1 0x20ec3514b31873a 0x2cce1b482aa9077) (w 0x239259ac2c904fe 0xada59bc8d10672 0x1a5259cc3970122 0x2cee26e861f0cba)) (q (w 0x2cf6015802d06c1 0x174459fc4b30a51 0x7542324b418b26 0x269414b446583ae) (w 0x2d1612682049687 0xca419783a11569 0x1b8255ac2890d56 0x2a72586c69f161a)))) (q (q (q (w 0x16a43714a9d8bee 0x3d42e74387870e 0x217c403857f0d9a 0x40c4d5802e81eb) (w 0x2d262ae822f168f 0x2d2e27f86d713ee 0x2d3601580290ce9 0x22b25a7c1bf0579)) (q (w 0x25943708b5186de 0x9fc1bf831096a7 0x2d5e0dc82b496ab 0x1de23dbc8550f6d) (w 0x2b2a3bcc0370e36 0xb43394acb80ba 0x1fc15d46718ce2 0x2d664fc882c8ce7))) (q (q (w 0x2d7634b8b5b8d96 0x23fa5afc69d0a59 0x20ac40a4b6189ee 0x2d7c30148158d2a) (w 0x54c07281349057 0x48c07f815c82a7 0x2d8e19983d296bf 0xca25b2c4cd007d)) (q (w 0x17ac3024b678402 0x49c0ae4b69834e 0x217442d86ca96d7 0x2db62b586c890b7) (w 0x2dbe00c8545018d 0xca25b8c8670d2d 0x64a5b9c17f02fa 0x15143624b7582f2))))) (q (q (q (q (w 0x2aca5bcc63516ef 0x21143d84b7b8d42 0x1bce37980068f63 0x1b5a5adcb5b0d29) (w 0x27e43f34b7d86ae 0x20cc4044b7f8d9a 0x2b6454c48319062 0x15ac47f4ad989ba)) (q (w 0x2e0e32e86ca9703 0x14a2070c0e1001d 0x2e1e2cf8b8589ee 0x1c5e01387ff0e2d) (w 0xa625c4c0fb0531 0x1b8a034c06906a2 0xd443664b8b8b36 0x101a5c7c57f171b))) (q (q (w 0x2e46222844707be 0x20aa5c9c423159d 0x1c6c01b482b8846 0x2e560fc83288e37) (w 0x21225cbc12d0655 0x3fc1ea485b90b6 0x208642e88209733 0x2a623bfc84d0efd)) (q (w 0x640644b9b93da 0x2e7e50986b2973b 0x216c3594ba190be 0x209641988249747) (w 0x31a5d2c2c51339 0xb41b24ba78032 0x51416a83be9753 0x2eb61448b569757)))) (q (q (q (w 0x1d5a5d7c21d04e1 0x1c0c686ef10aa 0x2c9a377c5e90bd6 0x87c5ba4b278946) (w 0x26de2fb89b6843f 0x2dba59cc2e91671 0xa2c5a74b6f85f2 0x2dd617c8b78969f)) (q (w 0x2b2a305c5e70c15 0xb144df4acb80b6 0x1bde37b8006937f 0x1a37cc6f9000d) (w 0x1bf400346fb8df6 0x1bf638a8026800f 0x9a389c713004d 0x1c8401b40278e32))) (q (q (w 0xde39180368e2b 0x13238cc7270099 0x1d2c090404d8e52 0x5d63aa81748243) (w 0x86a390c7750435 0x1f3424f421b8eee 0x1c8e3e784ba893f 0x12ea393c7d10975)) (q (w 0x204c2f844bb8fa6 0x17c640885f08e53 0x1a8a3a5c83f0d45 0x20f435147559072) (w 0x1dde42086a28eeb 0x5d2351c8430d45 0x20cc39341759066 0x1f3640687ec8e4f)))))) (q (q (q (q (q (w 0x1c623e7c80d0fed 0x1eb43a04719901a 0x1e663d687988e83 0x86a026c7ad0099) (w 0x21a43f8421b8f5a 0x1d5643487548f5b 0x1fca3cac85d0f29 0x217441d47d190ba)) (q (w 0x1dd642687748fa7 0x1daa398c8550e61 0x21542f8476b90aa 0x1d6642b87588be3) (w 0x1fe23b6c8570ed9 0x211438647ed90ae 0x1cb6422872c8e1b 0x1bda3adc8450eb5))) (q (q (w 0x20a43d946f7908a 0x1be641486f88f67 0x1c5237ec8290df9 0x1ffc37d47159052) (w 0xde3ff80368df7 0x1a39bc7a10e6d 0x1e8401340078f42 0x1e861208bae804f)) (q (w 0x23223f8c38d141d 0xef23f9c8cb0ad6 0x68415587f7942a 0x1fe613f83690592) (w 0xf0a3ffc28d001d 0xfea406c14505be 0xb241de48118906 0x18bc36042c986d2)))) (q (q (q (w 0x1b22414c5391027 0x104428c47f38fe6 0x20ce27f848308f6 0x20e645b82f11109) (w 0x3a241dc6290d61 0xcfc365483d8056 0x24423f9c7f3107f 0x24a2420c91b0ad6)) (q (w 0x18a449548438cba 0x2136207845c908b 0x1aaa42ac1310125 0x16ea42bc5010bf2) (w 0x17022ddc5bf0076 0x133434785bf8072 0x21a61bf86e290bb 0x23264618a471155))) (q (q (w 0x283e2fb85f5001d 0x2d425bcc12d01d1 0x22b25a8c6e310d2 0x23225d7c36f06fe) (w 0x179c30248c996a2 0x2ec6264843496a3 0x6125d9c131012d 0x14ba5dac24d04a2)) (q (w 0x13543884bb7810e 0xce41de4bb989b6 0x13242314bbb86d2 0x15ac48b44c9897e) (w 0x9fc15549179242 0x24942c58918977b 0x16542cf890e977f 0xb1c4484bbf977e))))) (q (q (q (q (w 0xdbc470489185b6 0x22525e1c6e31783 0x1c425e2c2d705b6 0x2f1e2e78a1d0aee) (w 0x1aca5e4c4f70a55 0xb6c44f4bcb95fe 0x1fd25e7cbcb179b 0x3cc2a985110fbe)) (q (w 0x1c543a9814701da 0x159c2e585cf1472 0x1d340a34bd189e2 0x2efc5e7892a97a7) (w 0x162c48d4bd5925e 0x162c47f4bd79222 0x1bdc3e44bd99202 0x1bb45ea4bdb88ea))) (q (q (w 0x10ac00387bc97ab 0x1bf43a94bdd896e 0x2325f0c14717bf 0x33c06981471476) (w 0x196c3694a3b8222 0x2f963e9886a97c7 0xa2c0e24be790d2 0x186c0cb81d097d3)) (q (w 0x28435e82bb04aa 0x2f4417583d905b2 0xe041b788b711c2 0x21a403f81370222) (w 0x21ac29585cf0dc6 0x159c3b287e7100a 0xe0439a40a189ee 0x277437188690ecb)))) (q (q (q (w 0x12dc21c85cb1006 0x2f425f5c5290a56 0x200c371838106de 0x2f463e68a4310e2) (w 0x1edc37885eb0855 0x12dc5f6c4050f5e 0x2f442948beb17df 0x1ac03380d1091a)) (q (w 0x2a7c2a9855107ca 0x27943e887d30a1e 0x24442b384f70142 0x2efc44f891b125e) (w 0xd7c4b440a184f2 0x2fae36986d717a3 0x1af2050c0a11205 0x3b406a4bf185e2))) (q (q (w 0x1d1a5f9c1110092 0x2844664bf58dee 0x2fba050cbd50dda 0x172c246843900ce) (w 0x2a7c29483eb0aa2 0x1dd43e8880b0a1e 0x21ac43887df0fd2 0x159c13c86e310da)) (q (w 0x2444277891b125e 0x2fbe17b86be97ab 0x2f564818bbf17a9 0x23325fbc2790fa5) (w 0x124c5f64bd597aa 0x144428780670872 0x2f725f6c3eb0966 0x19e44948ac30bde)))))))) (q (q (q (q (q (q (q (w 0x2f6a5fcc3eb124e 0x2fe45edc5eb0bce 0x154c2a880d30916 0xfac5f687db0f5a) (w 0x2fe62b385cb0966 0x6740c481e902e9 0x1c6c378808d08ea 0x10143d787310f8e)) (q (w 0x19c1ef84390926 0x1444287855100d6 0x1ddc3a587db0f9e 0x12cc0888bf90eaa) (w 0x14a429585cb0b9e 0x9e42b387e7100a 0x10ec34a417589de 0x24a42f7864117ba))) (q (q (w 0x2f6c1f689270cf2 0x2fb425b880915f2 0x144403383ed17f2 0x7a62b3850f091a) (w 0x10ee20280070f69 0x19e44948ac30bde 0x19045ed89268c83 0x290c40185cb0962)) (q (w 0x19c24681e90a52 0x1444287855107da 0x5d44f287d10fa6 0x24442b3827909de) (w 0x5d6481889f1236 0x172a0f4c2630ff1 0x1236405852917da 0x2f544668bd702e9)))) (q (q (q (w 0x1aea050c0a106ce 0x14f45f741758c5e 0x190606989708963 0x14f4398c2f10d7d) (w 0xbac178887a8ff3 0xe0438848098d7e 0x96434d4bd58706 0x107c38f84dd17b7)) (q (w 0x20a435e88f30c36 0x20c04282eb0dee 0x2acc294852b116e 0x17bc49384b1110a) (w 0x2fac49485e70bda 0xaac41c86be9053 0xef444281c90a7a 0xb4c19a8bab1642))) (q (q (w 0x1c2441488e106de 0x1e2c3f4877515f2 0x21b443788730efe 0x13dc5e7892b0dbe) (w 0x246c497891104f2 0xc04050892d113e 0x7c2050cbbf0b76 0x20a63b586f10bda)) (q (w 0x10c25e7c53b08b5 0x21ac36f4bf98996 0x2ff62f387d317f7 0x1b125ffc37f0559) (w 0xb4c1de46c585ee 0x2afc5de4c0184c6 0x21a41bf82c30342 0x300e384887290d3))))) (q (q (q (q (w 0x2bc2602ca271756 0x2b745614c0789de 0x28965128ac29813 0x1f7c3f4848d0ee9) (w 0x1236277886d10e2 0x2d42605c4dd11ed 0x98c4064c0d8342 0x1ede3db87ae981f)) (q (w 0x74c0e88167035d 0x304e0c582969823 0x98c1de4c158676 0x306660088a4982f) (w 0x135e2b484d70b95 0x257a60dcaff0d61 0x1f4a0cfc19f0336 0x307e2f68c1d89fa))) (q (q (w 0x2212316c62d11e5 0x308635f88e105ee 0x27ae03589eb12f1 0xb6c60ac2791829) (w 0x15ec2bb86f49847 0xbc1f88a90984b 0x148429c84ab0822 0x2a4611784ff0a3a)) (q (w 0x158c613c05116f1 0x2a44084802f1356 0x1b4c11784ff1696 0x13145934a918dae) (w 0x30ae1808a909853 0x1b5c3698b490abd 0x24b461589029693 0x162436f4c2b8142)))) (q (q (q (w 0x30be27f8b49185b 0x12ac2b18c270a41 0xd7e1af89ef1356 0x30bc4368b9f178a) (w 0x13fc18088a51692 0x24aa613c6d70da6 0x30be4368b9f973e 0x30bc36f85891695)) (q (w 0xb6c4954b4b8da6 0x240c6138b4b185f 0x4c2234b4b925e 0xc4c02280d6888f) (w 0x1db63a2876d03e2 0x309e14c80ef0621 0x2846158b4b1259 0x30ae3ad818c9697))) (q (q (w 0xcf4618c06d0531 0x13bc3ba4c3384f2 0xcd409e83be986b 0x30e6277852a986f) (w 0x1ac5d58a1f0531 0x13cc2f68774943f 0x1dc40f886f71877 0x19c06b87470e92)) (q (w 0x95c12e81890ee3 0x2c8414c8311061e 0x9e41b78335077a 0x2ee212ec77f1866) (w 0x196c34b869504b2 0x173a61ec86f15f2 0x15140ba4c3f97c2 0x1bf42bb85ce9883)))))) (q (q (q (q (q (w 0x1d340a388711016 0x1ac06b87490e86 0xccc14c831100ce 0x1dfc61982790dae) (w 0x1e54439870904ba 0x227c36f886d10d6 0x9744704c438a96 0x21ac3ca88730e12)) (q (w 0x9762a586df10da 0x22dc4ea861b1879 0xdfc12e86df0da6 0x21b43bf8c331886) (w 0x1dd212ec89f0dbe 0x15dc286870f1052 0xc3c033810f0b9e 0x1b5c19982990622))) (q (q (w 0x202c43587950312 0x3054619827910e2 0x1b7c018886d0efe 0xccc36b48298706) (w 0x9744148b21187b 0x1b7c436877f182a 0x7c212ec595113e 0x23ca414c0d7138e)) (q (w 0x22142a2869509ba 0x22dc4ea88090c36 0x1b7c4378af90cb6 0xb0c16982d90da6) (w 0x19c28949c78b2a 0x23844e3889e9887 0x97644f825d05a6 0xa6412b81690ee1)))) (q (q (q (w 0xef4188830f1642 0x1e541b78335186e 0x9e4439870910d6 0x21b43bf8c151866) (w 0x95c35988e684af 0x172a12bc86d1426 0x1c6c61287719472 0x2f0a4e3c74d0e9e)) (q (w 0x227c2ca854b04ae 0x1004287425784ba 0x19c4fa440189e6 0x100437b8bc389ea) (w 0x1c7c4ae870f184a 0x166c2cc83810e36 0x27744f286df0dc2 0x212450d8c33108e))) (q (q (w 0x6240c5892b0d66 0x311e4ee86e0988b 0x2f1a624c9e10d65 0xe042ca89c7028e) (w 0xa6c0358c490706 0x27744058c33182a 0x212442388511436 0x227c622892b0d66)) (q (w 0x97413c8257076a 0x95c12e8c2e84af 0xa2c3ff4257913e 0x1ffe3f08a9e84bb) (w 0x271e47583691181 0x24ba50fc335143d 0x25a4369425784ae 0x2d2c12b80a0978f))))) (q (q (q (q (w 0x95e1ca803e8143 0x35a3b2c3830ec9 0x2d2e37b81170e8e 0x13ce27984f50de5) (w 0x144a050c0a11259 0x28448d4c458932 0x31262ca8c388143 0x100638784010de5)) (q (w 0x1b5c27f835f1691 0x10044ae435f8da6 0x16643b844018e36 0x312e0f883128ee3) (w 0x172c2948bed0ea9 0x1f7c13c859509de 0x218c405885f0fd2 0x31362bc8adf10b2))) (q (q (w 0x1d2a627c5a70dbd 0x313448d4c519036 0x19c2884c4d8142 0x6242794c5389ea) (w 0x35a62ac29d0a22 0x9e4619829900ce 0x31660b4818c98af 0x305410689d30ef5)) (q (w 0x316e3a1870e93a7 0x2b7c188858118ae 0x27e43ca8c33182a 0x1b84436886b0efe) (w 0x24ba62bc279067e 0x1d2406b4c4d989a 0x305414c86fd008a 0x1242954c5d84f2)))) (q (q (q (w 0x6244b84c5f89f6 0x318e5908c1518c3 0x305437a8a1d12b9 0x15f45c783810706) (w 0x217a632c86d15be 0x217c6324b9f973e 0x319e4368a9898cb 0x1b7a321c64303e1)) (q (w 0xc4c634c79910e6 0x1dd42cc864318d7 0x1cbc03780470e36 0x317438786fd0ed6) (w 0x2b7c5c786cb0afa 0xa6460a83810706 0x1dfc590818904f2 0x2ee42e94c6d867e))) (q (q (w 0x1d4c37a81470afa 0x1dfc60a871512ba 0x15f45f085d098df 0x31bc2cc87711472) (w 0x30541b783810706 0x202c42c89dd0efe 0x173a637cc6d10c6 0x31bc2bf80f30b2a)) (q (w 0x152c63688631016 0x1dfc19f82790532 0x190c27c877498db 0x15f4387876b0312) (w 0x1664635877f00d2 0x31743878c630e36 0xe0c56f86cb0afa 0x1a460a8b210702))))))) (q (q (q (q (q (q (w 0x9e43bf829900c6 0x17b43224c6b867e 0x1bd43b684690cc6 0x166438f895d0dee) (w 0xe041c18279067e 0x20943c989dd0dbe 0x3054635886110b2 0x18c0348b210312)) (q (w 0xcfc13c877f0532 0x152c6338c6d08d3 0x2846268c2f18d7 0x10c27d852a985f) (w 0x202429e888498db 0x12c443b480986de 0xdfc16c8809175e 0x2846358c2f1206))) (q (q (w 0x274a404c89f189a 0x317418849d384f2 0x21b4435877f0f2a 0xcfc56f857d0dc2) (w 0x2162617c59b04f2 0x31be6178c6b988e 0x31c65c7895900d1 0x21643bf8793184d)) (q (w 0x1bda613cb8f10be 0x624297852b07d2 0x1bc06b829d022e 0x19740f843e998be) (w 0x62462e876b0062 0x2c84188830f0e1e 0x21b4435877f0f2a 0x15f44e98c2f0dc6)))) (q (q (q (w 0x9e419f8adf0d96 0x277463786e2985f 0xcfc6134c6f90b2 0x31bc6178c2784f2) (w 0xfa2617c54b184e 0x1c4c37e872d0e92 0x2e3c365857d041a 0x152c13c833f15be)) (q (w 0x1e54188830f13f2 0x21b4435877f0fd2 0x30bc16c85950dc6 0x1c4a1f4c279067e) (w 0x5a42be8c2f9856 0x2c8456f830f0412 0x21ac3bf89f90f2a 0x309c2ca86e310da))) (q (q (w 0xa72613c279067e 0x31be0008045031a 0x31bc0378c590539 0x1afa62cc2dd041a) (w 0x43c51a4c6f8a7a 0x14e444b8c5f01ae 0x1d2462c88a50d7e 0x1c4c37e872d0eb6)) (q (w 0xc44187857d041a 0x202c56f8b8f0d96 0x1dfc3f489f90f2a 0x1b8c436886b10e2) (w 0x226461382bf0b2a 0x28419f880907d2 0xfa6626854b04f2 0x3054109877d03a5))))) (q (q (q (q (w 0x1bf43fd41d38316 0x1cec05545858b0a 0x161407b80fb00d2 0x2b7c365849d03a6) (w 0x1e5a034c279067e 0x3ec18882990efe 0x12744e9858501e2 0x9e419f8adf0d96)) (q (w 0xfa61f4891a8157 0xc4c3e9823d0c85 0x3172023c045008e 0x164c4ae473b8232) (w 0x107c220477d823e 0xf8c203444189a2 0x257420f84410a52 0xfa449743e38efa))) (q (q (w 0x45c02480d687d3 0x51c38d874c8883 0x274e2c786de9013 0x2b7c42c89dd1222) (w 0x1b8a613c9030af2 0x15ac2c78adf149a 0x122c27e8550989b 0x172c4ae86f50de6)) (q (w 0x2b7a62cc58f0ee2 0x2e7e488856b173e 0x31943fc84691101 0x2f4a234c37f1166) (w 0x1dc42e7871b01e6 0x218c405885913ba 0x18c62c477195be 0x2774405877118e2)))) (q (q (q (w 0x2b7c42c88630f5a 0x624234856b0b1e 0xcfc5908c150532 0xdbc1c0838304f2) (w 0xf8a234cc27173e 0x74c37a87130f62 0x1afc30d8b250026 0x1fe417589d51102)) (q (w 0x12742b588b311ba 0x21943f98adf171e 0x1dec3c287c51486 0x2e7c35684690f02) (w 0xe0c1bf838106de 0x74e613850b0602 0x2840e98c4d1221 0x1e5402341d387d2))) (q (q (w 0xc442a686e2808f 0x2124423879513ba 0x74e0e9891a87c7 0x2762e7809d1791) (w 0x163c234cad515bd 0x1dc644e889b0ad6 0x74e1f480a103a6 0x1b7a3f9c5791701)) (q (w 0x2b7c42c89dd177e 0x245c2344b258fe6 0xb6c05083e90b2a 0x1fe4440491783a6) (w 0x15ac2344b819166 0x2c942ca89171702 0xb6416183e90142 0x2843b8891b03a6)))))) (q (q (q (q (q (w 0xefa050c92f07d2 0x2ffa0e9c339028a 0x107c22243e984fe 0xe044ae446989a2) (w 0x83418744d18706 0x3a3b8c3410d96 0x9e450f491787ea 0x9e419e8a88964b)) (q (w 0x2e060c4829a9513 0x134434a849d0de9 0xcf619e8b88973f 0x143c2f584030855) (w 0x1eec277852d0fa6 0x100438f86f5000a 0xe0c4f284d10eca 0x1bd2002c38106fe))) (q (q (w 0x1d962688b9f092a 0x1b6a19ec2790679 0xccc24387bb92d2 0xfc425182990076) (w 0x184080805101d2 0x146428e89f70aba 0x1e543d24b8989fe 0x2f4e0808520973f)) (q (w 0x2ffe080805100ed 0x29a613c3eb0a51 0x12542e74c4d80fe 0x4b42b14c598ba2) (w 0x31c6096805e98cb 0x154a221c0130885 0x19f401f4c73819e 0x1aaa63bc67b18eb)))) (q (q (q (w 0x31ee1458c798bf6 0x197c34a4c7d801e 0xdfc4ce4c7f89b2 0x320e0388a0e9903) (w 0x137456180f70ba1 0x2eae19a8baa990b 0x1ec45c84c8786de 0x136c5ef4c898e26)) (q (w 0x173c2e58111028e 0x31ce2b68c7297bf 0x1aaa645c76b03e1 0x1812646c507051a) (w 0x27ec56f4c8f8bca 0x1572648c5790d66 0x130c2434c6598ca 0x140e281800e9927))) (q (q (w 0x174426b813b0e21 0x300619a8c008277 0x305437a4c9586de 0x200a64bc2d91512) (w 0xfac2154c998f5a 0x204e2a288129937 0x2c9264ec4ef0a51 0x2b0c4794b2585aa)) (q (w 0xc4c0c481f0993f 0x1efe52187be9943 0x2b7a651c7170ee5 0x2b442e54ca58ad6) (w 0x19a434b4ad195be 0x13e42944ca784be 0x32ae27f8bbe9953 0x1cee4e2873b1941))))) (q (q (q (q (w 0x29ea650c9590531 0x9e439d4cad85b2 0x1cee38b8773067e 0x97c31584df0d31) (w 0x160c5ea8ca70cd2 0xe0438d87d50b02 0x1dfc14c4caf8706 0x190e0b986429963)) (q (w 0x1482659c4ff0a39 0x106c6544cb580c2 0x136c24d8694996f 0x32ee38687129973) (w 0x148220dc41b0a51 0x128c2084cbd97fe 0x66c3024cbf87e2 0xe5c12b419b8bd6))) (q (q (w 0xb7c0a283c084af 0x1f7c58d8c38872f 0x19a43654b1b8fd2 0x1c4a1a0c3411983) (w 0x1b32203c4070f62 0x1b22661c57f0686 0x330c387857d0cce 0x1a742944cc58682)) (q (w 0x33262118cc78c06 0x332e49f82db1075 0x306647383351831 0x30cc3b28c530009) (w 0x169c50d89e504f2 0xccc12a83d0800b 0x14cc5c447658d36 0x333e19a8c16999b)))) (q (q (q (w 0x311c3d14cd191c2 0x239a60ccc19188f 0x332a669c2db05a6 0x126c2234cd595fe) (w 0x111e5ea84d90d2a 0x2a2460a85a70dc2 0x28e425c844499af 0xb6c3148cd699b3)) (q (w 0x133c3b2829899b7 0x14dc06485db00c2 0x1445f890b05d2 0x286c13c836706fe) (w 0x1d9644681590b12 0x1b8266ec47b09cd 0x286c60a86290eca 0x277466a8cdb05b6))) (q (q (w 0x286c57c87c51486 0x23ec424884f108e 0x2bfc41d47659996 0x333c60186e299ab) (w 0x33544734cdb86de 0x111a66fccd319b6 0xdbc46c801319b2 0x335c46c44478c52)) (q (w 0x30545448447199e 0x2be43e289dd0e12 0x213c42388531436 0x111e314883b1092) (w 0x3066473836f1831 0x2e22223ccd3088e 0x1446e88db0a6e 0x286c2c483010b3e))))))))) (q (q (q (q (q (q (q (q (w 0x33441b7887b04f2 0x2be45218709182a 0x213c42388531436 0x3064314883b1092) (w 0x2f52223ccdf088e 0x1ac54084ef188a 0xb6c66a4b899206 0x794330821a9833)) (q (w 0x86e19d818b04be 0x97e26f80270fb1 0x1f4a60ccc191255 0x33344884c458bce) (w 0x286c13c83011206 0x333616d883b1092 0x10142c387b30ff5 0x2a0428983e50932))) (q (q (w 0x1b823d9c4ef00d6 0x213c57c8629000a 0x308c42389dd1486 0xb6c41d88491436) (w 0x30cc2cf89e50f66 0x9e427787d31436 0x333416d883b1092 0x162421b85c50b3e)) (q (w 0x19c06987188f67 0x28238cc4f104f2 0x3064495892d0f66 0xdbc5088cce8f67) (w 0x10fa3fdc8e91996 0x2e240024a118806 0x286c61985a713ca 0x1b84488835f1206)))) (q (q (q (w 0x2be431483010b3e 0x211c4ee8a43109e 0x20ec4248a1b1846 0xe04370400585b6) (w 0xc1618286e09713 0x1660c80051255 0x2840028765127d 0x333a002c7b3003e)) (q (w 0x334c2234765988e 0x1ecc0028cd30ff6 0x1afa002c89f0142 0x21a445b44478a6a) (w 0x14fc0ba89d1124e 0xab40438c208f67 0x9e445b837f0586 0x1bda3fdc9d1076a))) (q (q (w 0x30e43ba80830bde 0x1c4c61d87e909de 0x240c63f82d91512 0x24a410d88f3110a) (w 0x2be43fd85430a6a 0x21bc439877f0f16 0x29bc5f586df10da 0x28449682790f66)) (q (w 0x1fa4664421b800a 0x1fee1698cda8f67 0x20c630486991c2 0x2a2460a840307ca) (w 0x1dd428980a70536 0x9e43ef873d0efe 0x4c277806b05b2 0x86e10d886887cb))))) (q (q (q (q (w 0x1b5c2ec84a913dd 0x2fac494473d8da6 0x1cf62c4873c90d3 0x325c1f2882f18fd) (w 0x221448188f312ba 0xf944794c219712 0x308443688851206 0x29ac07b858687cb)) (q (w 0x1ac5408c7f0fda 0x221448188f312ba 0x2774383873f1712 0x1e043bd878315f2) (w 0x167c2e2886907ca 0x14d42a185a90b4e 0x14fc537873d0a7e 0xd821f2c92d0e7a))) (q (q (w 0x1b5c083873d845e 0x1d923c0c5dd0da6 0x23743b2c36f05a6 0xafc35f47ed8b3e) (w 0x1624180878090d3 0x177c25e84e68f03 0xd8408181070ac2 0x1b4c36b8b3d045e)) (q (w 0xc043c0853f0fda 0x1d9447447818b12 0x28410d83e50f02 0x11442734005800a) (w 0x177425f84a70d76 0x29ea10dc5230bc6 0x5642ee43e585aa 0x16002889e897f)))) (q (q (q (w 0x1d9606980cf00dd 0x15423c0c79910c9 0x16045ea47ed8f5a 0x2b7c1a08a6b8b06) (w 0x27e4294841f1843 0x1b7c436886b0fd2 0x110461c4c4789de 0x1dac2a68c4a992f)) (q (w 0x9e419f870f0e76 0x46c62e4c4b867a 0x624625831107c6 0x2e2419e86670cba) (w 0x2b7c3658341052e 0x27e450d879513ba 0xb6c41d8849108e 0x46e495833f04f2))) (q (q (w 0x73634a81cd0d31 0x1db406b81730625 0x8c249851500ce 0x3152011c74504f2) (w 0x134413c8bd500da 0x25744398b8887c7 0x15d418886f50f32 0x2b7c1a0854d0ae6)) (q (w 0x16942d1833f04f2 0x1db64ac8c208e8b 0x30623ccc06d17a9 0x9ba08dc0050236) (w 0xdc3b9483b844e 0x3066500833c92b3 0xe045008c690e75 0xd0432e8c190cce)))))) (q (q (q (q (q (w 0x280619f8adf0d96 0x1a4c0e8809f0a59 0x17a439381af0d22 0x13f4236877507d6) (w 0x11c2b886f700de 0x271414c873b0312 0x1d9c3bf87e90f2a 0x1b7c436886b10de)) (q (w 0x1c5c39787610ee6 0x30645ea86fd0e26 0xd041bf838104f2 0x1b2c32e866715be) (w 0x11e4348ad5067e 0x1a6c0e8801309bd 0x15c43b286bb0c36 0xd412c823b18ba))) (q (q (w 0x1dcc3eb81f10062 0x1bf438b86f50e5e 0x62407887670b8a 0x9e419f8299138a) (w 0x14343ba409f8efe 0x1dfc0c48173053a 0x1974434809e82e7 0xd0418783110cce)) (q (w 0x1e5457c8adf0d96 0x21b4435886f13f2 0xcfc13c80470dc6 0x27e43686de808f) (w 0x134c36f89e31721 0x2f5431580130f62 0x6be43f88ed0e26 0x28020e8c7410fdd)))) (q (q (q (w 0x30640d78adf0ae2 0x1b2c333834115be 0x21f20d7cad5067e 0x6bc16c887f188e) (w 0x153c20d88ec835f 0xc462e86f70ae2 0xa640c4804503e2 0x1c5c3b98713138a)) (q (w 0x106e13c833f01e2 0xb6443f8571192d 0x3c437e87490836 0xc3c18886670cba) (w 0x1e5456f86cb0682 0x21ac3bf87e913f2 0x14fc0d786e310da 0x9e402385430a6a))) (q (q (w 0x21b43704047867e 0x106e25888e0835f 0xdfc5e089d1116d 0x8e012802288db) (w 0x137c3158ca707c5 0x1c6c3ea833f195e 0x1bda012c3810706 0x145461d85ef00ce)) (q (w 0x1dd401284930046 0x32bc26887df09de 0x1c7c13c833f0efe 0x28e42cf83830702) (w 0x277466b4023839a 0x21643bf87c315f2 0x4c034885f10c2 0x21fc476859f0c56))))) (q (q (q (q (w 0x30845158400804b 0x30540c4806714d6 0x9e461989c50532 0x1db41c08383067e) (w 0x1e62012c0250b4e 0x329c0118c550cce 0x2be43c989dd195e 0x218442c87df0efe)) (q (w 0x3084268862b10be 0xb6443f887d0b4e 0x150c29a853f004a 0xcfc13c85c508da) (w 0x1d140554023808e 0x315a012c5c518d6 0x9456f85710b52 0x3c42c2402598d6))) (q (q (w 0x221420d890280d3 0x182421184de8157 0xc2f886210d36 0xc440b9823b01ae) (w 0x1dd43ca8af9061e 0x21b4435886f1032 0x13bc4ae82591712 0x1d243ec85a90b4e)) (q (w 0x1bf401386f50e1e 0x1d142c085830cba 0x171456f86cb0682 0xb64055833f04f2) (w 0x8c635802505a6 0x14050811b008e 0x160b5818c8007 0x7c2011c41f15dd)))) (q (q (q (w 0xa62012c1690412 0x1ac5418047934a 0x46e001889e8157 0x24420b9c4f10aa5) (w 0x96636f81cd8b3e 0x170a1f1c53513a1 0x1ac4495441b899a 0x13f62d186de88db)) (q (w 0x1456031827d0531 0x168e0dc82ef03bd 0x17c6156823f055d 0x12e4348c11f12b9) (w 0xa644f485108d27 0x1cee13d87d28e4f 0x86a3a2c3a30651 0x56a10dc1070212))) (q (q (w 0x178c1e7876d824e 0x86c01784a90bb2 0x86e36986d7045e 0x32cc5ff88330ac5) (w 0x125412f479989fe 0x1b2c364834d0696 0x17c41b9871a8f63 0x2c3c4b147d9855a)) (q (w 0x1a6a419c37504ee 0x176a434c2630c52 0x276435849a58246 0xce40f449e38d2a) (w 0xcac110833093d3 0x264e4c987889403 0x2eda535c223065d 0xfbc21a4aef8b26))))))) (q (q (q (q (q (q (w 0x1ac3f08512961f 0x37c2b14b9189de 0x13c42b389789833 0xd6c255802e9843) (w 0x1b5c61dc6d306b2 0x1a8a625ca91188f 0x10a44af4c558f22 0x22437b4c57884e)) (q (w 0x31760d085e9055e 0x1bb2634c12702bd 0x58c0ad85d5024a 0x31ae262856282c7) (w 0x13bc559899912f1 0x325e3aa88589333 0x1bb2653c6350d81 0x1f742e74caf8726))) (q (q (w 0x33360a28a811997 0x30262778c0914fd 0x2aca667cbb108b9 0x2a9e277806b154e) (w 0xb22668c7cd1515 0x74405342c984c6 0x73e13181ce99a7 0xcb266ac2f90d7d)) (q (w 0xaaa66bc133025a 0x27ec53e4cd986ea 0xe143704cdb8d66 0x6dc1ca82ba870b) (w 0x338619f8ba299bf 0x1bb2671c58b1585 0x169c0114ce58b5e 0x1a6c1dc85d28047)))) (q (q (q (w 0x2144405884f15f2 0x3f407c8a9e8773 0x3dc0798a9e81f3 0x2ab2673c0f9077e) (w 0x2e2a674c493092a 0xdb461b4b8b8706 0x33ae123826e986f 0xca2380c5e70e01)) (q (w 0x211a676c39306ae 0x16d43764cef8eaa 0x33ce045852a99e3 0x17724e0c2f71381) (w 0x33443c74cf58796 0x33de3c882ae99a3 0x1b2211dc23b0e35 0x13fc2904cf98b02))) (q (q (w 0x2ade55b852c99f7 0xd3c6604cfd8d66 0x28e651c84de9983 0x2ac267fcca10d95) (w 0x34062788a810b3e 0x1f8603587e11501 0x1e0c521873f0879 0x1ac5c882990ef6)) (q (w 0x217c53e443d89de 0x1ac2bc82990efe 0x18c43604b918692 0xb041b48a869a07) (w 0x30c61a38c30950f 0xab2630c18b18c1 0x9dc16083730116 0x341e102832e9a0b))))) (q (q (q (q (w 0xaac0e483490779 0x1dfc3c58709052e 0x9dc160886d10e6 0xec20e4c34906ea) (w 0x27e453e4d0984a6 0x32ee65d80149a17 0x2b7a686c1ff0661 0x19c0264d0f8af2)) (q (w 0x83e10783bc9a23 0x304a689c345052e 0x137434d4c13868a 0x15c42884d1584c6) (w 0x15c43664d1789e2 0x346e02189709a33 0xa0e14184f50fa5 0xa5a68ec2370779))) (q (q (w 0x34720b3c16f02ce 0x5641e84d1d847e 0x27e43d24d1f85d2 0x98c1a48b5c9a43) (w 0x349612781c49a47 0x9c2693cb030a59 0x4543714d29848a 0x13342ae41158226)) (q (w 0x17a42f586f69a57 0x34be27787d29a5b 0x2ab22d1c6310b45 0x162c2954d318af2) (w 0x167c3714d3389ee 0x34de1bc87109a6b 0x15e45c886a112f1 0x34ee2cf852a9a73)))) (q (q (q (w 0x34ea527c07f149d 0x9440e24d3b89ee 0x13dc2c585289a7b 0x35062cf86de9a7f) (w 0x144a6a1c1290125 0x14fc0ba4a5394a6 0x351e04380a49a8b 0xe646a4c2e70575)) (q (w 0xb9c1c68bac9a97 0x14b425c852a9a9b 0x1b461a486d09a9f 0x1b9a6a8c5950b95) (w 0x35562d48d5386f2 0x1ac2348c4b50d21 0x2d0e16382771686 0x3a26abc10507ad))) (q (q (w 0x33bc3574d598206 0x357625584109ab7 0x1c42654c3df1951 0x215415e4d5f84c2) (w 0x42403b4d618dda 0xae409780929ac7 0x173a6b2c6a9056a 0x35426b3c1430af6)) (q (w 0xaaa26dc4db0aee 0x21526a8c2770582 0x1f7454f4d6980b2 0x27da6b3c06d1ace) (w 0x1bda635c4ff18d6 0x22fa141c2830502 0x35ae47488d51666 0x117a6b6c39d0dd9)))))) (q (q (q (q (q (w 0x42a6b7c5470036 0x331a6b8c35501be 0x1c3a4e1c9c31486 0x1b2436686670686) (w 0x8e611c86e08687 0xc3a663c2010cb1 0x349415b4b9f973e 0xbbc35e4d258572)) (q (w 0xdc3b181aa9ae7 0x35de0da81dc9aeb 0x1aaa5c0c27b1701 0x34d202bc05900ae) (w 0x267202cc4f717ca 0x35e63e98be58f12 0x10426aec3f31ab9 0x39c2b14d7b87e6))) (q (q (w 0x35fe2778b069afb 0x360640d886f1531 0xcba58bc65d162d 0x25ac5204d8381ce) (w 0x290610983bc92d7 0x28ba1fbc3f70869 0x2ae16e80ab00d6 0x28be30f85e7160d)) (q (w 0x1572583c6270d5d 0xdd44ce4d858906 0x12d625a86949b0f 0x267a6c4c3390d95) (w 0x2774627499f8a0e 0x36361738b569b17 0x363e04285a90a55 0x36461a586691745)))) (q (q (q (w 0x16ae37f88010b55 0xaea400c5050d55 0x1a5a5f4c2b717d2 0x357a6c9c66904c2) (w 0xbc43604d5f84b6 0x1604201850e9b2b 0x36662c186cc9b2f 0x13bc57a4d9b869a)) (q (w 0x1b8c08e852a9b3b 0x13dc2cf8a7e9b3f 0x368e07b83be9b43 0x61269cc2d51a71) (w 0x8641e14da5832a 0x15e43644da78426 0x36ae00580769b53 0x2e926d6c4b100ed))) (q (q (w 0xe645394ba584ee 0x36c613b82ae9b5f 0x2bbe38d842915dd 0x14726d9c1b30569) (w 0x33dc40e4db58a76 0x5fe0bf81c2903b 0x254a67bc3751aa1 0xb1414c49538862)) (q (w 0xcfc67f4db780d6 0x36ee37a86909b73 0x1b226dec62b1529 0x2403b4ba19742) (w 0xa241d182b49b7f 0x370e11c869a9b83 0x190a6a1c0551a85 0xa243a2420d841a))))) (q (q (q (q (w 0x1d161738cde8c87 0x2e4a663c5fb198d 0xf9c5ee4cdf8c3e 0x304e1698c1297bb) (w 0x2a9a5c8c2d51721 0xb044194aa7858a 0x25ae311896a9067 0xa6e2c6dd0141)) (q (w 0x1a7c14140038dba 0x1a1c01e86888507 0x1a2613b8aa68d0f 0x46a553c2cb1b0d) (w 0x71c001411b8dba 0x1c0631087008007 0x1b225f6c69d17d9 0x94401f4d878fe6))) (q (q (w 0x372600c81e09b8f 0x26ea596c3ab1659 0x129c20a4dcb825e 0x26726e6c46108c6) (w 0x1ce405249939326 0x21c0358145133a 0x1a2a39cc2c104ee 0x4c46e34dcf84a6)) (q (w 0x109c3c88aec9ba3 0x13bc59186a30852 0xcc40be81c49ba7 0x4241b24dd585de) (w 0x37660db82b49baf 0x332e0a28ccb12f1 0x15726edcc51159d 0x12842744ddd94ee)))) (q (q (q (w 0x11342564ddf897a 0x15c448744498892 0xfa226c7f31202 0x15407447f38d02) (w 0x378e64b86c89bc3 0xb043c34de589de 0x37a652686e49bcf 0x16b401f4deb9b12)) (q (w 0x1f4c43586e89bdb 0x2bcc5268d889bdf 0x37ce27385d89be3 0x37d61bf827f0561) (w 0xfa6fbc2f91739 0x27bc36c4df9837a 0x2ca61ce8b289bf7 0x322a2a4c0190a91))) (q (q (w 0x19743878d1d02da 0xc44187849d01e2 0x1da46c48341177a 0x1e544fc833904fe) (w 0x1c24423896d1092 0x9841de4c8b90a6 0x135434a434b8696 0x94c099803e9bfb)) (q (w 0x3806082815a9bff 0x3a6f0c1291bc1 0x3340264e03851e 0x13637a86f300ca) (w 0x11ec01780dd0abd 0x1a940988c7080cb 0x2c0c29740cd8d4e 0x2bb2581c42319be)))))))) (q (q (q (q (q (q (q (w 0x80a638c369059a 0x1042101c659049a 0x381628e85210a66 0x70e30c82510385) (w 0x1a525cbc133172d 0x372c30c4b5996b2 0x11ec2b04dcb8572 0xd6c1ac8319005e)) (q (w 0x298c1b48c8a9c0f 0x116c2a2801a9c13 0x3622705c62f08be 0x27b469a4e0d9a42) (w 0xb3464586b09c1f 0x22d40d0891c9917 0x384e6e382bc9c23 0xfa70ac5890dd9))) (q (q (w 0xb5428a4e178b72 0x386e11581929c33 0xb5c70eccef12a1 0xb5c4a84e1f84f2) (w 0x388e06f802e9c43 0x3896194832b03f2 0x33be2778cef0d65 0x189644f8625124d)) (q (w 0x83a713c1f50651 0x864520420f842a 0x8661c682b4842b 0x29061aa8353005d) (w 0xfa70ec5e71c39 0xda464541fd83fa 0x38a600d845c9917 0xfc678c39d19e1)))) (q (q (q (w 0x2fe65fc86189c57 0x2d421cbc263072d 0x18bc35e4afd95fa 0x2444dc894e9c5b) (w 0x6e41cc8d4b14e6 0x3ec24e8d1a94e7 0x258c689829902ce 0x1c2415582ad14fa)) (q (w 0x21cc3bf878b13f2 0x9dc370886d10d6 0x3a68dc3490582 0x17626a5cd650366) (w 0x23923b6c5e30eda 0x22b26b2c88905c6 0x21da171c2e305a2 0xb8e171887b059a))) (q (q (w 0x18d429c82ef0d81 0x2e561ac8b949c5f 0x1e2c3ba85e915d9 0xefc09b85dc9c63) (w 0x346a719c3490f4e 0x25f268dc3750bd2 0x27dc4bec55d01be 0x25f42af4e3589fe)) (q (w 0x38de0dc82b892fb 0x2ade2778ab70d5d 0x284271cc2e91415 0x13bc5914a1199d2) (w 0x1962d880649c77 0x38f63418685007d 0x9c271fc9f916d9 0x39060f081df044a))))) (q (q (q (q (w 0x1c4a721c26316b9 0x130422e4e458eb6 0x37fe2668dfe9c8f 0x178a724cdcb1b19) (w 0xe341954e4b89ce 0x393e1738e369c9b 0x39461cf83a1007d 0xbb41d580910575)) (q (w 0x18cc216894e9ca7 0x14840578518885b 0x39561d5803e815f 0x1ada72bc01d03b5) (w 0x1e0418846258c4a 0x2cb659686ec9cb3 0x812316c62d113d 0xa241988b970442))) (q (q (w 0x19746914221825a 0x117e53b845e9cb7 0x1902170c2e1182d 0x51465d4641819e) (w 0x27cc14c4c178286 0x158a4f9c52100c2 0x32ee27f8c6b164e 0x3976135839507b1)) (q (w 0x178a6edc5e71bb5 0x208440b4e5f894e 0xdec1be895c9cc3 0xdf62828d8486f7) (w 0xd8e015802d06c5 0x361649a85711225 0x26609480550131 0x398e09781290661)))) (q (q (q (w 0x1762732c4950b09 0xd6c0174e679bfe 0x236c2bc88de9cd3 0x27e4735c9630d92) (w 0x131c2ae4e6d9086 0x22d2738c4ff1cdf 0x22bc45d88b91676 0x158418c86da9ce7)) (q (w 0x39de4c286da9ceb 0x246a73ace7508ee 0x2c5c4944e798af2 0x399c49689031cf2) (w 0x331c2ae845309da 0x105453b8413094e 0x342db8e7507fa 0x24e2733c5b71ce2))) (q (q (w 0x24ba73dcaf5162e 0x39f63ed89dd0dc6 0x39f42778e790a1d 0x39f273fc9031cfb) (w 0x24b42c4890306ce 0x158c2d683190db2 0x165448d4e7d8aba 0x39fc741c92f1d03)) (q (w 0x39d42ec892d06ce 0x104c20a8453094e 0x39d61fe8e67001a 0x240c30d8e791cf5) (w 0x39d42d686d3125a 0x29dc6638e7d09da 0x1aaa73ace6707fa 0x297c3714e7b8bee)))))) (q (q (q (q (q (w 0x186c73ec92f1256 0x399c2ae858906ce 0x39f273fce7509fe 0x399c1b3861b1d06) (w 0x12f420884530bb2 0x31ac73f84770ab2 0x1a1a73ac00d1cea 0x179c4934e7f998e)) (q (w 0x2bf44934e859252 0x3a1e4978afd9252 0x29dc209862f1cfd 0x39fe73a8e67001a) (w 0xf341c68b1d00ed 0xec11882730792 0x16544914273807a 0x2aa413943cd9286))) (q (q (w 0x115c31a851d04e7 0x11dc208802f08a6 0xc9400680090aba 0x13fc635831901be) (w 0x2aa61478e751cfe 0x3a264938cdf11e5 0x21b440c8e8b9252 0xba746c92f0dbe)) (q (w 0x18d4207851d04e6 0x331c746845308ae 0x245548589098a 0xc6406f83251cce) (w 0x39fc27f8e7b18d6 0x24aa139c28f1cea 0x1b844368a130d5e 0x2f1435b4aa9925e)))) (q (q (q (w 0x39d644886b09ccf 0x23ca73fc5891cf9 0x2e4e49489271726 0x3a464368e8f9032) (w 0x1582749c5b70ac1 0xac0748e95899a 0x29dc004800d082a 0x240a74bc2730076)) (q (w 0x3a663648e799cf2 0x1aba708ce111139 0x9e451b4a5394a6 0x3a6e229851c946f) (w 0x104401580e918d5 0x9cc74b800d0012 0x4040744e9d8076 0x3a8605088cc9d3f))) (q (q (w 0x246358e9f0a39 0x3a74229803b09fe 0x1582139c2731d2e 0x2e0a74bc1330256) (w 0x24a449688e10672 0x26d274ec9f9119a 0x3a8e1398a771d2e 0x22dc3708abd1819)) (q (w 0x2af644f89271252 0x93c752c1fb0309 0x3a6c208424f851e 0x1b2c19f88cc9d4f) (w 0x27e449688431d53 0x24b2755c6e310d6 0x98c4704ead9086 0x4cc09589f69d5f))))) (q (q (q (q (w 0x24ec4b589349d63 0x21c5814eb391f6 0x24d444688bf1607 0x26d275ac8fb1276) (w 0x9ce1398ea31d62 0x2e8a4dac28f1cf5 0xd244704ea38692 0x21ac4fc86cb1d6f)) (q (w 0x114425384169d73 0x105c005883c9d77 0x210c365483d8826 0x24b44218e989d7b) (w 0x24bc371886b13f2 0x3c1f986aa9d7f 0x3a7e0288e9e9d83 0x38ea761cd590db5))) (q (q (w 0x262c2ae4ec58846 0x29dc01f8ec78b6e 0x263653b898c9d93 0x16b473f86351d41) (w 0x20f401f898b0aba 0xd9c30d8ec9131a 0x9cc1298a771d2e 0x21b4509846c907b)) (q (w 0x239a236c92f0dc6 0x26364a488bd0582 0x158c07383231d81 0x20f453b82731316) (w 0x39fe073800e907b 0x3a9a764c98b0ac6 0x13fc2ae84a307e2 0x20f465d812b1d3e)))) (q (q (q (w 0x249c58188849d4f 0x3b2e47988b71252 0x1bac7534ecd8a7a 0x3b3e02a80929d4f) (w 0x3a464978e910dc1 0xf4768cb270ab9 0xeba769c83d09fe 0x20f47588ea704a6)) (q (w 0x147474f8cba9dab 0x32fc2ae4ed789fe 0x3b6e16388b69db3 0x3b5a76ec04f001d) (w 0xb1c4604ed79d62 0x3b8627f855c9dbf 0x157465f86330141 0x3492771c4ff119a))) (q (q (w 0x3c31a828d009e 0x3b8428e83f1197e 0x114c748404f89fe 0x3b8c55482eb009e) (w 0x1762027c3670c36 0x2aa67708b27097a 0x13c55484531db1 0x36f448d404f89fe)) (q (w 0x2be4554c8f3113e 0x3ab449786e310de 0x34943188e8c9a4b 0x186c76b84531cfa) (w 0x37b4027858906ce 0x13e7588395009e 0x3b4c2c48eab125d 0x3a9c76a804f0766))))))) (q (q (q (q (q (q (w 0x20f4758827306ce 0xfc4007404f8da6 0xc8c27f8ec09a4b 0x13c1398cbb01ce) (w 0xf41d6404f907a 0x9e419a8310907b 0x236466f88e29b7b 0x2414581887e9cfb)) (q (w 0x3a4648388b111da 0x2c12753c65d1279 0x24dc21184ef0bce 0x2272755c93d11fa) (w 0x247448f88b5181a 0x250400188a49d83 0x3a9c41f48a591a6 0x1b8c753c8d71286))) (q (q (w 0x212442389f913ba 0x35f62838d7c9da7 0x157276ac03f098a 0x34aa692c99f1a4a) (w 0x3a5c129803f1316 0x3a7c74d4ed794ee 0x13fc2ae855f197e 0x3b5c7588b651d37)) (q (w 0x157a758c25304e6 0x3b5e095800f0a0e 0xdf4770c99f001d 0x3ac402782731dc7) (w 0x1b24496404f9bfe 0x1f7c556427393f2 0x17841e586be9d63 0x240c6ce892a9dcb)))) (q (q (q (w 0x9ce75682729dcf 0x229a530c92b14c2 0x22fc474893503d2 0x17c0074ee991aa) (w 0x23343b488e09dd7 0xeac1d4871c9ddb 0x3ba619a8ee89ddf 0x3bc61ce839b0e39)) (q (w 0x2ab2779c6331d41 0x6140074a5794ae 0xf2e1e585e09deb 0x24ec47d8cdf1269) (w 0x231c08d890c9def 0x22a4656888e9df3 0x3bf632e88ba9df7 0x3bfe32c84810d1d))) (q (q (w 0x1962780c28f0321 0x29f44704f0383f2 0xe7c1448d069e0b 0x209432289289a0f) (w 0x1c72783ce8510c2 0x2382784c3a5074e 0x233445b8f0b86d2 0x240c73c8d9c9e1b)) (q (w 0x16bc787c92d1256 0x2c9a788ca770aba 0x3c4e2ae8e9b0076 0x17625e0cbc11199) (w 0x233278ac45308a2 0x22fa78bc8b706fe 0x11b278cc8d506fe 0x2c04495446d9e2e))))) (q (q (q (q (w 0x162430d8f1b925e 0x24ac448846c9e3b 0x1aac30782bc88db 0x3c7e0968e9e9123) (w 0xfa790cb55116d 0x3c8e15a800f0376 0x1bb2039c073001d 0x3c7c2b14f25809e)) (q (w 0x1cc0174f278aba 0x3cae19f83129e53 0x3cb646183751155 0x1574797c6851329) (w 0x3a7a798c63914ee 0x3c4c65d851d0b72 0x18f42298f311e67 0x37b62d88dec9e63))) (q (q (w 0x2c2c448846d125d 0x158c63285891bc2 0x105453b802b0aba 0x2c9a236c6390c36) (w 0x3c7c28e4f35898e 0x11b479bcf131976 0x13c31e84531e62 0x18f673c892c88db)) (q (w 0x29dc2ae85af14c2 0x1a1431b4a618c36 0x3ccc22989951e63 0x2de2530ca611e26) (w 0x18cc2ae85631596 0x10542098a770056 0x3b4e78b8ed29e73 0x1aba79dc26b07a5)))) (q (q (q (w 0x24bc30d892b1da6 0xac6f08b0b1122 0x4b422984110c6e 0x3c4c65d8f370b12) (w 0x13c2368a611e72 0x22461fe8f1088db 0x3b3a530cf350ab9 0x6dc15a82bd05da)) (q (w 0x27e4754892c9d9f 0x3aa675686af1092 0x3c3a769cecf007d 0x158407481230bb6) (w 0x3c3c2d78f1a9e23 0x13fc30d8f110b12 0x48c0744f118a0e 0x3c42789c5610bb6))) (q (q (w 0x3aec53b802b08a6 0x11b427f84150826 0x19e4750446d87fa 0xfa788c46d0c72) (w 0x3b642b1867d025a 0x3c6e319867b197e 0x233445b8c8b11c1 0x3cf601c868e9e73)) (q (w 0x37742ae84811d36 0x11b47888f1b1e4a 0x242c504888c9bbb 0x3cfe2dc87f29e4b) (w 0x3d0645b82c70531 0x11b433f8f3f1bb9 0x3cfe33f8f3e9e87 0x27747a2c6df125d)))))) (q (q (q (q (q (w 0x21727a4c8471e8f 0x3c4478d8ddd1e86 0xec79e4ddd88da 0x176c0918e9a9e23) (w 0x157c229845114ee 0x3c6e2d78ed90aba 0x25964668965116d 0x3d0e4ee8f3d925e)) (q (w 0x3d2e2ae8e9b14ed 0x1aba7a6c24d0cb1 0x3d2c49585891e92 0x3c6e6ee8f1b0c36) (w 0x157c22984511349 0x377478d85b11db2 0x3a474a81fc934b 0x377633c8ef281d3))) (q (q (w 0x1bb274ac5791239 0xec6ee868f0b72 0x37742d88f129bbb 0x19647a6820301d2) (w 0x29dc015802d08a6 0x141c20a84131d76 0x11b44d286a509fe 0x222a074c6d3009e)) (q (w 0x11c35842038d12 0x11b60448c56808f 0x227a4d2c27f0fa5 0x3abe34b8ddd9d5e) (w 0x2bd652980fb15e9 0x262a6abc1091aad 0x220a779c6a9176a 0x6ec15e4f13810e)))) (q (q (q (w 0x29fc45c4f1b8d52 0x19746704f49915e 0x40c5cc4f4b85ae 0x22e44b588ba9733) (w 0xd244614f4f915e 0x34c43e0843e9ea3 0xba3e0c4dd0846 0x8f40f84f5381ba)) (q (w 0x236a7aac3130622 0x3d5e43f8899181e 0x84e34d82130d29 0x3a7accf350ac1) (w 0x221a7adc03f1e36 0x46406b4f5d9566 0x16dc5934f5f861e 0xaea7b0c55f0ac6))) (q (q (w 0x371c77a4f639b8e 0x12042d6855c9deb 0x3d9e0818b0a9ecb 0x232a7b4c33d0b09) (w 0x7f477a4f6b8b2a 0x9a6134823083fb 0x177a695c4811a55 0x3db62d885610246)) (q (w 0x15827b7c4ef1219 0x238a7b8c1310252 0x235a7b9c8cf06de 0x15400749c7938e) (w 0x3dde2838f5a9eeb 0x241a7bcc65d0d2d 0x3dee49d891f1a62 0x23627bec0f70785))))) (q (q (q (q (w 0xaf27bfc8c506de 0x17627c0c2b5015a 0x197459b4f838b5a 0xfa7c2c6cd0d92) (w 0x3e1477b4f878122 0x248c57b88fa9f0b 0x68459a4af7926a 0x3e266ce88da966b)) (q (w 0x29363b48a4d15e5 0x2c2a6f4cde90ed1 0x2c2e354856318ca 0x23a274ace951269) (w 0x1f044634ee99dd2 0x231446a88cb119e 0x3e2e41686968f83 0x217a7c6cce50c79))) (q (q (w 0x240c4968eed1d62 0xbdc0ae4eb19f1a 0x16e467583d307ae 0x18d475886ed06c6) (w 0x1054209802b005a 0x13c0748ce507fa 0x22ac58188d086c7 0x1fcc79a4b0390f2)) (q (w 0x3ac627f851d1e4e 0x2c0e4628b03119d 0x227c47089e9116d 0xfc3408aca93d3) (w 0x158c2dc85b716f2 0x32fc2088ed90056 0x16e47584f8d89fe 0x3e3422986ed0b6e)))) (q (q (q (w 0x1aaa1b1c04f06c6 0xac27f8b0b0c1a 0x18bc65f84110826 0xd8e07486d306c6) (w 0x2ba2306c03b1d3d 0x3aac4864adb95b6 0x3aae08d88cc95d3 0x18d41b18eb1925e)) (q (w 0x3ac27c6c0e90826 0x3e3e1b180e90c6a 0x3e3c793ccbf1e4d 0x3e3429a8cb309fe) (w 0x70415a4f9181d2 0x13fc42e855c9f27 0x24bc7408e8c90bb 0x3e3c65f885c9d1b))) (q (q (w 0x21767c88f8d06c6 0x24a2dfc03d0b7d 0x18c47504f719ee2 0xd8c0748f9110ba) (w 0xd8e7a788bc81d3 0x176242eccc7001d 0x3bcc01f4f4f8b5e 0x3a96752803e9f1b)) (q (w 0x24144988e95162d 0x3d647498e169d2b 0xfa7c7c31f03f6 0x16c42b04f4d9e9a) (w 0x155c1984f9181ca 0x3e5e01c868c9f2b 0x16e47ac4f998076 0x9cc7c54f5981ca)))))))))) (q (q (q (q (q (w 0x227c4708e7904c6 0x2382139cead125a 0x283c5844f8b86ea 0x3e767c588b69f37) (w 0x22dc47083751579 0x3e7e1008330957b 0x3e8601783531c4d 0x191a7d1c3491705)) (q (w 0x18440c24fa59042 0x3e3e35486a51f1e 0x3e3c5b986831d49 0x3c35486a51eb2) (w 0x141c074804f0cf2 0x104c319819514ee 0x3d6627f8415005a 0x186c27f8f831e1d))) (q (q (w 0x21743528f991f1a 0x141c07483fd1eb2 0x6542298a771d76 0x105401684130c66) (w 0x3c3a7acc6d309fe 0x22da787c4ff1e9e 0x3e0e3e98f4f84ee 0x3c3a7c6c6b11092)) (q (w 0x21743434f0f87fa 0x3a430d8f0f1f1f 0x114c53b8ebb0a0e 0x1b4c7ac84ff0826) (w 0x3d6631784129e1f 0x1bb42db8bb50d15 0x2bdc5198ef69f33 0x19745738b829467)))) (q (q (q (w 0x1a947cc800e95cf 0x13c0ca85070d52 0x18d420a802d1eb2 0x2bde78784ff0826) (w 0x29dc2838f8f01d1 0x13fc7878f5915ee 0x13fc2838a7710ba 0x37e47524af781d2)) (q (w 0x13346fcc28f0bee 0x31942ae8195001e 0x29dc01686331afa 0x2bdc07484150826) (w 0x2dc65b886de9e1f 0x3c3c65d80e71f35 0x1aaa787caf701d2 0x3e660078f8f8522))) (q (q (w 0x3c3c07485f315ee 0xfc07283309f37 0x19f47cd828f0402 0x3a40278f0f0cf6) (w 0x157c2518e229e1f 0x30a47644e238aba 0x3a457b8d251f37 0x24b47838ebc9f4f)) (q (w 0xccc783c3591d5a 0x388c23381f50652 0x1ac27d4c28f0aba 0x24ac756892d10b6) (w 0x63c13381db057e 0x37c448840f005e 0x7ec19483330362 0x3947d485b7007e))))) (q (q (q (q (w 0x221242dc28f1ec2 0x21244f289030156 0x80c45e40ab8d62 0x263406280ab1212) (w 0x103c03d8ed30132 0xd64676802f02be 0x7ec194833310b6 0x16242db85af007e)) (q (w 0x18dc22984571f52 0x13c1fe861b0c72 0x3e9c14780091e1e 0x2bdc7b080df01ca) (w 0x2bdc530407b81d2 0x2ae4c68c1a8133 0x2620afcf4710b1 0x3bd203dc07b1e3a))) (q (q (w 0x267c4d4822b12e6 0xca204cc1f901ca 0x12040fc80991306 0x13c2ae855f12fa) (w 0x26603d8af701d2 0x3e7a101c13100bd 0xc7c32c485b851e 0x3b52530c56312e7)) (q (w 0xbc084800f0406 0x260419881f903fe 0x80e530855910b6 0x26062ac89810655) (w 0x195a5b3c28f16cd 0x3b2432bc6a70ab2 0x331c2ac885a99db 0x3a404c89811dab)))) (q (q (w 0x3b54764807b009e 0x13c074807b0132 0x298425182029deb 0x26476a8ef519da) (w 0x1ec57b80e9009e 0x2d9c4c08ec880f7 0x2d9c770804f01d2 0x3e6204cc0e9009e)) (w 0x3a476a8af70cae 0x3a476a8ec9009e 0x203809e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8523309097),(2,1315105519970877477),(3,224854557343762),(17,69824491937865),(18,1342130966160039973),(19,224855228514332),(27,222656339492894),(35,4464580473188065361940),(38,589434359556566214159681816629811368706070),(39,1062977619862528191),(43,15167840403),(44,572011034853228594),(50,71032693923596414051778719),(52,29017651170518961221894171),(57,959373384130732181),(61,9150648038179800129730),(76,71335294376436887719526588),(78,871613154393576503571688661013),(79,28186763358),(80,139653010489403),(85,74960485185556272590422110),(87,959382182505422999),(102,1022439721631121555),(112,873801142920011931),(116,8707912661913830965434),(122,1891580569482674205),(124,186922681475101),(138,210015244001311),(141,11275329595),(144,125731753507048062728749078),(157,479133691420902080673191778141755505082393),(169,557140121141952939102823506070),(175,25570558046),(177,9408816864274932793496),(179,1387141674337361955),(185,12765570287955625025562),(186,136904701575369),(191,819753550150434983),(205,1612345848115830819),(207,31132717844412317951049746),(215,28186763326),(225,70126220951332925597876386),(228,14130777986338031853609),(230,14630772831),(231,89464347867014655371427876),(232,2810137),(233,792319407653467451461401509913),(244,3800322046149255421993),(254,4766925868022737390096764825223314),(257,71335294376439088219201730),(262,1342132618984276011),(263,11806208975238511042597),(265,202317119488045),(266,11806407135271785529389),(268,7121285486749557342374),(269,76473745582602680366735512),(271,1400997),(272,579423343010606505986220114079),(284,210015244132399),(285,1751943138886606878),(295,8338788611661627687075),(299,113262651236535),(300,25637372031),(302,13020618931),(303,29017208394613598349262876),(308,71333744647248522018898084),(313,76170960720871011726458984),(321,15386372533259505950771),(340,108202698242185891477381143),(356,11806208974139200823337),(368,11806461178467314008105),(369,864791194214801465),(386,1720444880738017323),(414,1387159816480686109),(416,208915598368813),(417,14316384837782664077356),(421,11806479192865823457325),(431,1139531116543746234),(433,9150639029330002755638),(445,1765453939111059511),(446,129207516225731),(450,210015244181551),(451,210015244181535),(459,11806353092076256960537),(476,113945095858345878061850687),(485,68010268680583499793031353),(486,1144052858850607199),(493,7121289989798959063200),(497,1121520016569147575),(498,11363577191111565131801),(500,11437553315291949621270),(507,126459072594119),(508,8634076146023695745178),(512,56494056013015842981386567069385064466),(515,3099395315892465532956),(525,139652943790238),(534,8523301092793580413097),(541,2804229396314603143186),(542,25692367161692398880497686),(544,1270064574820999191),(545,99135754459968184181399577),(547,136904298897592),(548,8707786551778684231817),(550,1008926177526521949),(559,70125519893996081396629640),(562,65289669010055928265121957),(564,12101532540046328537096),(566,31132459540458438559776791),(569,896368328770778159954463834154),(582,14130642861308592693298),(584,1396149973103861782),(591,124523344331401877609070660),(600,136903493427353),(602,1657384043480342607),(605,15938410262035792740422),(607,1013431976446140569),(612,8560293671679284551816),(616,1765480878152605755),(619,12986944728738533318729),(621,1585336894333034573),(624,8707876626520279171268),(633,216059739791394),(638,210015244476495),(641,117112149917858),(644,119860996235427),(650,1387141674337247251),(676,74961665934849711573115017),(706,29017651170518961221894172),(721,9187518980837935972488),(725,38084705520614419095470110),(733,139653010940122),(735,139653010940079),(760,11437233557518980341782),(773,1612347497383510054),(774,113811936993429),(786,1693479915003781176),(790,109962438058089),(798,138553499222109),(800,27505866598602031528951835),(801,1148521271623344298),(805,11806208971939237896224),(809,8670992136225057816730),(811,71032767728592055201939643),(824,16913375466),(825,855785096552431639),(835,17047568614),(836,423385098243989529),(840,1765463286167887918),(841,1765463285496799278),(849,237501088940082),(866,1121523865061171353),(872,1711436585126035521),(874,139103993036971),(882,1720444882952659003),(887,3800475159739217780754),(888,213859441066002),(889,216058464321554),(890,216059135492124),(891,218257487577106),(892,220456510832658),(893,222655534088210),(894,220457182003228),(895,224855362748446),(896,3948067147619131342889),(897,3088737),(898,3481897),(899,3514709),(900,3547457),(901,29319919527916864939679769),(902,3252489),(903,213310356422684),(904,2878034374362090684444),(905,217708402933788),(906,220457316237342),(907,222656205258780),(908,15827716289542089785363),(909,213860246470686),(910,140203504550046),(911,217708537167902),(912,126941195826498353548836900),(913,15495688404266763501638),(914,58337681405931764070031520),(915,27808430166957160193736724),(916,14905446649199556313122),(918,3252501),(920,136903694672025),(922,23576045938027306682605586),(923,3350807),(924,3579051192006268608537),(925,229254751731747),(926,1067458677488173212),(927,3514649),(928,3547417),(929,3186971),(930,869295345141883030),(933,233103042428978),(938,227055728476210),(940,3219749),(941,3252517),(944,3252519),(946,83419239239165634297397269),(947,3449129),(948,1711436584052072507),(949,3186987),(950,8302007725050905723032),(952,114859537981652103437107245),(954,231453774987314),(955,235302065684530),(956,167680758104094),(958,1765464386619039790),(959,3449141),(960,3121467),(962,3547445),(963,93694149362606511313272854),(965,3449143),(966,2941239),(968,3547447),(969,3383611),(970,3416379),(972,8670956121723435024536),(976,12886352043),(981,8634112169872106864802),(982,3383643),(984,940872212773681076105990701121),(985,15533770855911558725705),(987,2679109),(989,139103993036956),(991,2810185),(992,5111736740245960440489834590011450),(993,3449161),(994,3481929),(995,3187019),(998,3514711),(999,3514715),(1000,3416411),(1001,229254751731762),(1004,963211045193030827897044484118),(1006,2892117),(1007,3449173),(1008,3394583748519991328793),(1010,3615985221895981555737),(1012,3449175),(1014,15237433993832704917578),(1016,1139516821147672730),(1017,140203504812190),(1019,11474167581912007639088),(1020,136903493345433),(1021,572008834085117993),(1023,3394583748519991328788),(1024,124259512377522),(1028,23576414872910430543773720),(1029,3514721),(1030,96717644530287597978984473),(1032,71032730817084561135534275),(1033,1121523314298650777),(1034,197369585795152),(1036,3449191),(1037,3481959),(1038,13245014476742516326422),(1039,3121515),(1040,3416427),(1042,3481963),(1044,17614096474918247351157474233877225490),(1045,13209409045030117122070),(1048,3023201),(1049,4686036004053637849110),(1052,136901613240344),(1053,103915728519336),(1054,7637816842660053696670),(1055,208915598770235),(1056,123159933067357),(1057,15704498285),(1058,16643858473),(1061,128658297348243),(1062,65289853509026811628535944),(1066,122605748281490),(1067,129206912049330),(1069,1058450378587398298),(1070,8707921659767035486354),(1075,3137905),(1076,1657391188695064617),(1096,631425591512751127277218603112),(1106,1144050657277575288),(1124,14094177265709348806750),(1163,111613786210450),(1186,112161730027669),(1187,16644882537),(1188,105565331071033),(1189,1035944470648791124),(1190,25233924199),(1191,8560329690579088072873),(1192,206716307038264),(1193,574474002033355365192171856035),(1194,65288746528717261354745992),(1195,4464580494080531169330),(1196,164382223220766),(1197,4612231013362907709496),(1198,215509513912350),(1199,2877989338365145890834),(1200,31132717844420014532444178),(1201,208915598770241),(1202,210019204644991),(1203,1148547112294301903),(1204,139104127639708),(1205,66527634972745),(1206,3383607),(1207,158883859677202),(1208,2804202360970796040210),(1209,71335294344902343942168731),(1210,15772442770),(1211,1062978719374139562),(1212,1531274456545771545),(1213,17114685598),(1214,8670969634171383144620),(1215,9335119983616034562203),(1217,13020651699),(1218,139101912670395),(1219,1139541013624758459),(1220,120410684539026),(1221,14698569890),(1222,136352328237113),(1223,3137877),(1224,129208120131762),(1225,18740564065547416412299284),(1226,140202699612334),(1227,1008916274606768199),(1228,423388948212408345),(1229,93695551328666912121307177),(1230,11437260579666835947545),(1231,122060489056403),(1232,4543809454630866704214562509619350),(1233,3800380596242677555223),(1234,1878054926186668087),(1235,140201558532283),(1236,999919526484598963),(1237,16980222155),(1238,7010605019008228155546),(1239,130305752391836),(1240,8670956114574864375954),(1241,986401031960510622),(1242,127007687401635),(1243,1121523314097201315),(1244,140203236319390),(1245,13356228766),(1246,405366852450582597),(1247,14130498728526183063577),(1248,136904298733721),(1249,1860043827621642310),(1250,1387177408666730532),(1251,9371810782839703584831),(1252,188023401308239),(1253,20871897150),(1254,210562785624134),(1255,1612345848116297807),(1256,136903694753975),(1257,210015244525659),(1258,136904768495799),(1259,1711436584387829820),(1260,3088753),(1261,544992736429490246),(1262,3383679),(1263,3137913),(1264,25301082174),(1265,544994935519707192),(1266,3416405),(1267,1697907642758479940),(1268,7084369471804015435835),(1269,27808430166954960767713305),(1270,25703686200),(1271,139101912703165),(1272,27918278712),(1273,64383048409762013009870898),(1274,4464526443738177142804),(1275,122060489269402),(1276,3416445),(1277,3121529),(1278,207266331197500),(1279,27717001310),(1280,855786745484386458),(1281,136904701386921),(1282,8670969634171383308442),(1283,169881123831858),(1284,186922681532441),(1285,869297544769233046),(1286,1058466323049767066),(1287,15504007314),(1288,102770796199776928974577734),(1289,3449209),(1290,2629943),(1291,972894631594926281),(1292,572023680042254392),(1293,3416373),(1294,210015244525647),(1295,240186059693386569398882811929),(1296,12987070831177568575520),(1297,113262516822174),(1298,572010485298987081),(1299,210015244525630),(1300,1148521271623344282),(1301,3121493),(1302,8080529691030267969683),(1303,481941791286378569),(1304,1558298803558899738),(1305,623992510446790304538288783428),(1306,1585320401457192992),(1307,1414199006632304666),(1308,115464812557224553673752648),(1309,225324432140012057319794999319),(1310,1612345848116297801),(1311,1612355193965133897),(1312,112163139592379),(1313,3383639),(1314,4685936918815662743614),(1315,1720444882952658999),(1316,1720444883153985591),(1317,140203236114590),(1318,572025878327337019),(1319,828762948695810071),(1320,210015244263479),(1321,4464580486933705687060),(1322,1720444883153936439),(1323,4464580490782197710904),(1324,1585320401323122720),(1325,69827109388350),(1326,28253823080),(1327,25703686248),(1329,206716306726967),(1330,25233924161),(1331,140202632290487),(1332,84627500849882925092773908),(1333,8744603470484557111450),(1334,16980123805),(1335,13423149161),(1336,140202632339649),(1337,77077581330120440196440217),(1338,70126220762173494508462216),(1339,14228742341),(1340,264946674236744959268122492955),(1341,11363577188362517626905),(1342,208915598639169),(1343,1540287703718445129),(1344,186923151433753),(1345,25233924121),(1346,1387175210046152740),(1347,1441187618846335008),(1348,1387141124581466137),(1349,1540276157235519513),(1350,4685752248689140056102),(1351,4685765759488022167590),(1352,1139547609620979898),(1353,93694149362606511313272857),(1354,1657384043480358985),(1355,4612172460519162609684),(1356,25636626529),(1357,544968544019054612),(1358,1044962120432017571),(1359,186923151433748),(1360,9187302805307043135638),(1361,8560226109437798056007),(1362,8080624266071344644251),(1363,11437553318590417354777),(1364,1657447821597802604),(1365,1585320401323122768),(1366,186923151433796),(1367,1657384043480096809),(1368,1535779155483222041),(1369,1540282755110592537),(1370,68312352435422232300568732),(1371,544992735221301270),(1372,2810167),(1373,206716306726937),(1374,70730646814520908402647144),(1375,3137847),(1376,38386863053415099488682022),(1377,1585320401457348681),(1378,13208337187768711438377),(1379,11363577186163091603481),(1380,544988887534764105),(1381,128658296758419),(1382,12765845008632473411666),(1383,1612347497450889286),(1384,4612122919274464018491),(1385,4612122919274463854624),(1386,25569517662),(1387,572025879401316444),(1388,572016533284069449),(1389,197370726670428),(1390,2892119),(1391,208915598639163),(1392,9187347847901326213280),(1393,1540282755714572313),(1394,1697925786243924028),(1395,563008783870558250),(1396,628944270603877782442491052126),(1397,1540287702913064982),(1398,767553957074780194301421215794),(1399,963220717522069063253635612697),(1400,572013783833788489),(1401,210015244263483),(1402,4464580486933705687069),(1403,8707912661914770514114),(1404,3481969),(1405,188029843783762),(1406,8634112124236333826086),(1407,25301082206),(1408,69827109388382),(1409,579425458999721208910606745658),(1410,3837386691975584563270),(1411,25233924169),(1412,124258908389563),(1413,986399381552259228),(1414,4685941425713019600947),(1415,126457663250629),(1416,4612100385331395092502),(1417,23019380830),(1418,124258908332215),(1419,4612167954170756350020),(1420,855786745819873430),(1421,15532581899011654688793),(1422,65288783480752204265234568),(1423,9408681751339450286230),(1424,1387141674538827812),(1425,441404446032314418),(1426,3579051192006268641305),(1427,128656686538949),(1428,140201558548671),(1429,12483739699),(1430,140202632396983),(1431,864795044787658908),(1432,1148531167630713006),(1433,93694149362606511313272870),(1434,11437445232199628939305),(1435,8633941019887496151101),(1436,869295345343127705),(1437,13577366647034436395081),(1438,112712828297402),(1439,1540282755110805583),(1440,12988048112295902568480),(1441,544992733543456804),(1442,128654404575394),(1443,1139522318839939227),(1444,139103120875730),(1445,27203266064684668397215762),(1446,15906717853),(1447,1040435979809480854),(1448,1612347497450889254),(1449,1720480622986649659),(1450,11585127268431583174682),(1451,8523251547150365376681),(1452,209464213700688),(1453,563009334029189180),(1454,563009334029025328),(1455,123156108107928),(1456,119860995194963),(1457,869299194036617277),(1458,14966702238),(1459,1058450378654703779),(1460,1612345848115945507),(1461,1008928922883293336),(1462,1711436585126076507),(1463,9187383865151929393302),(1464,572016533284044848),(1465,855787295844130979),(1466,136902687924377),(1467,1121523864054464665),(1468,1004404981955256466),(1469,1540282753298620441),(1470,16980123835),(1471,188574633525308),(1472,1387139474307440660),(1473,208915598762044),(1474,188022797328454),(1475,188025011920966),(1476,210015244214319),(1477,1720444883153936415),(1478,208915598639133),(1479,208915598680093),(1480,4612122914324849508377),(1481,1612417324895764584),(1482,9335110951675620638893),(1483,1004406083547447455),(1484,869299194036461723),(1485,69827109331000),(1486,65289410679062857581273236),(1487,11843088951487737774122),(1488,563016481123303480),(1489,563016481123041336),(1490,170428463505433),(1491,65289410679062857581273238),(1492,1135019818925662364),(1493,11806353092076257107993),(1494,8523251548799699968169),(1495,864791192536604731),(1496,126458804101314),(1497,122607761555607),(1498,1017911384065999011),(1499,1540282754305286169),(1500,3579033167161190498332),(1501,96718677547955176495046704),(1502,11437260581316170539046),(1503,139653010899039),(1504,105565599555647),(1505,544986138151419923),(1506,105564391546937),(1507,16980467868),(1508,188022797328406),(1509,69827109306424),(1510,11275280441),(1511,70125556787483129102762137),(1512,1139541013624791229),(1513,959382182505455771),(1514,38386272807148185243189276),(1515,15034171487),(1516,1008926177526276180),(1517,1657381842846081065),(1518,3763473600595984924690),(1519,7139648369266160603110678332637207),(1520,22971951954095916701679640),(1521,2072685),(1522,15347970323293260890137),(1523,38387010757986372278476850),(1524,69520245219352135603650710),(1525,16980467905),(1526,12544231877068844572743),(1527,136903694753945),(1528,136904768413849),(1529,1270046982970499095),(1530,155585324793874),(1531,229254751731771),(1532,8560329705973391835302),(1533,27918327902),(1534,4685954936513512489010),(1535,10403119253),(1536,1441187619047694377),(1537,3137857),(1538,4685909879624370192409),(1539,572013783833813065),(1540,3800466180031243788361),(1541,1053952271081807953),(1542,13208350699117684908073),(1543,11806353092076122742809),(1544,49187399129987718734583328971937882120),(1545,1387144422713827369),(1546,1387141124581597225),(1547,29319255323512129057988617),(1548,986403780672577693),(1549,572023680109625400),(1550,1878054926790713394),(1551,1878059874593038386),(1552,1531277205727518745),(1553,1387175209643384873),(1554,1769967986112372780),(1555,1540285504695189571),(1556,128657827389637),(1557,1787953244006555682),(1558,25637412991),(1559,2804103279580172009500),(1560,11363577191111296696349),(1561,1387155418434175005),(1562,231453775011890),(1563,11806353092076055756831),(1564,188022797279254),(1565,139101442908347),(1566,2072637),(1567,58487999441028388103494615459036364824),(1568,136904701452441),(1569,1531270608053633043),(1570,1878059875398467634),(1571,16980156603),(1572,1540300898059329558),(1573,1139547609620979909),(1574,10330856755609085313032),(1575,25636626511),(1576,197368914526258),(1577,186923151433747),(1578,170980635459634),(1579,3800349060048760324114),(1580,1585320401457225760),(1581,155585995964444),(1582,8052884166607562656712611015761954),(1583,188022796804115),(1584,2804202359321729925138),(1585,6247170344760175767050931683950610),(1586,120410617757855),(1587,28186763361),(1588,1008928924963709084),(1589,120410819125402),(1590,188022796754963),(1591,136903493353625),(1592,6287846589754242737875686919692338),(1593,104575662488404121520398365),(1594,129208120098974),(1595,15772475550),(1596,129206710583459),(1597,129206710624419),(1598,1058461374173601938),(1599,1657383493724381257),(1600,93696436758871651297673241),(1601,1040456322787778709),(1602,1585320401457192989),(1603,11806488217657465593881),(1604,6652887866916313291424590444331016),(1605,4612231011161266937911),(1606,124259512279187),(1607,1612413468148555814),(1608,4612231007314318417976),(1609,1053954476615459010),(1610,1441221704109482025),(1611,209463542431794),(1612,2892123),(1613,12027736557651680100423),(1614,188022797279302),(1615,1585377026507522140),(1616,1715904447135498260),(1617,164382088986652),(1618,1711436584387829819),(1619,1121515067961442473),(1620,188022797148227),(1621,1144037464950333535),(1622,11363577188362114899993),(1623,140202632290491),(1624,1896048432230318100),(1625,120411020501140),(1626,117112082825237),(1627,188022797180995),(1628,1657381843987177541),(1629,1053962723623739546),(1630,959382182505439384),(1631,13624737989),(1632,25502392365),(1633,1711436584387567645),(1634,1747605571018432571),(1635,1062978718233223331),(1636,13209409045030117294153),(1637,29319919527918515348054041),(1638,3579091739247865503769),(1639,569519823655648741109179891848),(1640,1400664568787034137),(1641,12654718649889257062408),(1642,136903694557337),(1643,1004406083547381919),(1644,93696436785893249061896230),(1645,563016480049340472),(1646,8670956117874674589896),(1647,196819762864201),(1648,563016481123033144),(1649,1585320401323122761),(1650,140202833830078),(1651,102770500966292360578662429),(1652,186922681638989),(1653,11879678120),(1655,544989436686303282),(1656,140202833617055),(1657,1540282755110592543),(1658,8302034751046783852729),(1659,1396185707835744294),(1660,1711436585125978189),(1661,120410819035284),(1662,544980639586648086),(1663,4612172440176251256852),(1664,4685887375921427963929),(1665,1121523315305283753),(1666,170428664832031),(1667,579413671530262612657850040474),(1668,1144019871287656606),(1669,229256563753025),(1670,8670825501388973662362),(1671,1711436584387780667),(1672,130869356289098797765804051),(1673,96725429056287803458338861),(1674,13577272065942689947689),(1675,1531292598890307604),(1676,1711436583985127484),(1677,4686036001307140562999),(1678,11806208974138999431207),(1679,68009198652322638539915417),(1680,3121473),(1681,563009334029066281),(1682,8191340772507377950882),(1683,197367840686102),(1684,105565935509676),(1685,129207314825423),(1686,218259971137554),(1687,229254751756338),(1688,1531292599292960836),(1689,188022998654998),(1690,210015244476478),(1691,314460346836166942910618894364),(1692,12544348973407935143961),(1693,188025011920918),(1694,126455112851618),(1695,188022998655046),(1696,25636626523),(1697,10403119255),(1698,136904701649097),(1699,10330428913095199105044),(1700,7121298996997744017558),(1701,63777995150135236364533906),(1702,1040437629345521833),(1703,188021991923734),(1704,1396151622773956646),(1705,1720444882952658975),(1706,210015244263455),(1707,869299193499590805),(1708,851282594758877330),(1709,544992736093814834),(1710,130307363242181),(1711,2878034384807786692636),(1712,77076031587437219002122386),(1713,103914050592914),(1714,8633941001195530043449),(1715,3579091739247865503773),(1716,122609707712663),(1717,6288170956947120013103123057229862),(1718,140202632290463),(1719,4706073690776835459157389982630040),(1720,8080543201827942015124),(1721,136904768413865),(1722,23576045938032805247467550),(1723,70126220726137000102748296),(1724,29621708125840470060711961),(1725,124808261599429),(1726,120410080764051),(1727,3837386691975584587849),(1728,24093122657),(1729,8080520683831013228691),(1730,9298194960917522522197),(1731,14020507397294648033377),(1732,1711436585125814331),(1733,27717001295),(1734,8523265061247782371497),(1735,1540300897052254233),(1736,563016478237327405),(1737,1657393389328932909),(1738,1121523865061089433),(1739,12544348966810664149065),(1740,1711436583582269469),(1741,1711436583582310429),(1742,544992735691186244),(1743,14094852773211955413023),(1744,1540300898462031945),(1745,96717496956336108619628573),(1746,68310876623829394643009699),(1747,11806407135271382786080),(1748,1711436585126076501),(1749,107212853936277),(1750,9187437921541328904338),(1751,9408708772937214533798),(1752,1396146674501730326),(1753,7010591510958326489251),(1754,959382182840967316),(1755,11363577188362450518041),(1756,4612172439626495442964),(1757,28714976930695593230434332),(1758,1414166021283471386),(1759,89620667891861),(1760,1148520721666203814),(1761,14094969866802938118191),(1762,123156577640507),(1763,13825794206),(1764,70125113957525223174881433),(1765,574474002033287802400930152614),(1766,70125667485961969869537416),(1767,128658297176255),(1768,122609372291223),(1769,255045270243739620958341095474),(1770,41376886793488085464959554867162308762),(1771,1135012671898615957),(1772,7010591510958326538409),(1773,3948071662765442908210),(1774,12886278193),(1775,15034097867),(1776,102265051635863),(1777,4612172461069388365874),(1778,4612172461069388390450),(1779,11437274092114985500694),(1780,4686035996358868475963),(1781,4686036004055584088123),(1782,123710025195694),(1783,4685914399168258359346),(1784,572025879401078843),(1785,8302034751047656374472),(1786,11437553315291882373142),(1787,75263602169766953224446100),(1788,8523323606392395554974),(1789,139104060276929),(1790,1657384043480358991),(1791,1827007),(1792,864779649745617045),(1793,106665178718354),(1794,8301994215352340856980),(1795,76473229060259465408258235),(1796,4612230989720387518519),(1797,75264155603631956639121576),(1798,1445724207110955067),(1799,572023679236948024),(1800,8486511180289757937703),(1801,7600914342914796273814),(1802,17114316895),(1803,1148540515224502446),(1804,1387144423384752147),(1805,12684927138),(1806,4464594007628192350258),(1807,4464575990480903872571),(1808,206716307038273),(1809,8191340772507377950892),(1810,71032472495102539003814066),(1811,7010609527555859259555),(1812,65289669010057028514939032),(1813,1148541613863608494),(1814,136904701452472),(1815,1121513418693992617),(1816,1042376645943762611114231652402),(1817,1039937643268399968776733835320),(1818,8670969634171584471212),(1819,8523224525002509721750),(1820,869297544701878422),(1821,441404446233641010),(1822,17114652830),(1823,1878069771338784859),(1824,70124781916130796891324552),(1825,4612172464366111129641),(1826,161083554103324),(1827,7969925795479599743112),(1828,4706091024656767464244714648445094),(1829,8302007723952199762080),(1830,7121289991998452154522),(1831,8523265057399156056214),(1832,113262516986039),(1833,9408663729243554046105),(1834,1148531167496429742),(1835,60453080175277038141472920),(1836,14056698240332883968026),(1837,563008784273252393),(1838,7121271975400382472352),(1839,1013428677173092512),(1840,2974055),(1841,842270998262964375),(1842,29017651170518961557438492),(1843,1693459024282853480),(1844,1139522868595876012),(1845,14020534418896908689516),(1846,15385638522946101706877),(1847,122060489244879),(1848,122060489269455),(1849,911194599560998528318778089526),(1850,1693453526724714600),(1851,139104060276923),(1852,123159530414173),(1853,127007687327907),(1854,13208904694654382727232),(1855,986394983572717723),(1856,15033426015),(1857,17047486559),(1858,15705358435),(1859,9371999958208074203174),(1860,196828018049131),(1861,196828286730440),(1862,1144042963649429704),(1863,1896144101420105832),(1864,579425459442506117074419171412),(1865,1148538315395907738),(1866,5111746645580106228821406863999044),(1867,120410080796831),(1868,1711491017931202668),(1869,70428120333326306072019102),(1870,1878139598783643834),(1871,102265185853589),(1872,139653010636968),(1873,563016481123082296),(1874,559611164336586053228418064542),(1875,14020669548878781431934),(1876,1135035761441054824),(1877,12483625087),(1878,16913350765),(1879,1657430227263783016),(1880,17047175336),(1881,9298212981919678693497),(1882,623992510446682208253506453598),(1883,12885925949),(1884,210569362645100),(1885,128107333427397),(1886,208922913775676),(1887,76776087758507574542712894),(1888,886435798775290912924251258976),(1889,9335115453074278408338),(1890,3800470683630401298482),(1891,1148538315395907746),(1892,986399382089195682),(1893,8634112164373743206494),(1894,616564870211046504843428937822),(1895,57430728741762815776506011),(1896,8634076146023964197061),(1897,62266690297158011813347483),(1899,8191340763710882070687),(1900,999919527893991621),(1901,12214804537),(1902,106663500767381),(1903,1144014369366941753),(1904,999919526820143266),(1905,1058467972921122978),(1906,75263934305761713915961535),(1907,1117009262800502852),(1908,623991300118846993628696379451),(1909,63475763668198435427893396),(1910,1711473424000327772),(1911,140203504689335),(1912,140203504705727),(1913,1017933926470377636),(1915,13209003792540433449084),(1916,1144030866068275284),(1917,762647837188130403475161317426),(1918,1053942376752324662),(1919,628944875251336109587359449258),(1920,102816351060133),(1921,8707921672961711890605),(1922,208920095203420),(1923,70730646801012858634715196),(1924,140203504689339),(1925,105557344608311),(1926,105565600006207),(1928,17047535775),(1929,1008889885857603607),(1930,1049462423135264965),(1931,102266796236863),(1932,9297996782744386895935),(1933,7785381783651690504342),(1934,139654621634783),(1935,122608030015637),(1936,11585375003244795224090),(1937,510089936098419493731738828946),(1938,12544920993787026571332),(1939,8080619770170916159637),(1940,7859231816388424515733),(1941,11585118260681968533530),(1942,7084387493899240202298),(1943,140203236516059),(1944,1148554260059324591),(1945,5172593875297571155426267673174202),(1946,15705137349),(1947,579426366395197319718595240122),(1948,7084387493899106459752),(1949,7121298999747529793705),(1950,210023768080566),(1951,140203504951515),(1952,11364014071061745647636),(1953,227066198311094),(1954,25637666910),(1956,103371643980144688172253238),(1957,563016481055973435),(1958,8707921672961980448926),(1959,1490995),(1960,864793391425626170),(1961,986400480124199067),(1962,6369414459848786694579663816376346),(1963,792345705295389363892958953532),(1964,9187528014428355731650),(1965,522472963416333114554352582802),(1966,103371643763927925593358391),(1967,52177918696913520918137652931048202258),(1968,9408893440315293737114),(1969,7600914343464887632022),(1970,1058469622188753103),(1971,851282596168188059),(1972,6247219870523103381906084160012332),(1973,1008908579635978298),(1974,1013430326641901727),(1975,139652204838995),(1976,986399379270328466),(1977,8486367067297953923135),(1978,106663500800151),(1979,542281515644913593256714158230),(1980,1657393389530578992),(1981,102767992880222101798993988),(1982,96717496956335008839499805),(1983,7379562422875380580415),(1984,7010587004609114611861),(1985,229260389007442),(1986,7708202090626723841262795682693212),(1987,927842140230459543),(1988,64080152534292386418294848),(1989,105561639608375),(1990,6715159835566370603064),(1991,124258908332179),(1992,1013430326239125663),(1993,8523251547150365376687),(1994,67405695067783848804106410),(1995,139653681889439),(1996,1017928977527300258),(1997,70730388681709314490458274),(1998,105565331120191),(2000,61662338099345285281243292),(2001,208915598762049),(2002,1878060425422848042)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2304538,get4 s2304538 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2304538 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x120400785fb03f9 0x25f44d480e50456 0x80c4cf855d0abe 0x26657b80e90132) (w 0x2d9204fce8f013d 0x3e6c147832903f6 0x389a0fecc2918ca 0x7f46928e23051e)) (q (w 0x26457b80e9009e 0x22ec344888883fb 0x27e475e892c8407 0x260649786df10d6) (w 0x7f404c83330b12 0x9ac17a8e5694c3 0x18ec01683650962 0x2b1444f44118822))) (q (q (w 0x20644938ced916e 0x389e4968ebd10be 0x18d428e8d631f02 0xccc30d841108a6) (w 0x274471344119d0a 0xb4229863506ca 0x186c20884150826 0x5ec0c08e850666)) (q (w 0x29842db803f0d56 0x1ec0278f9b1cf6 0xc7406f8c651afa 0x2bdc04c8c290ac6) (w 0x246a03dc0e903fa 0x5ee4978b931b02 0x3c1a03dc6d300f5 0x388c4d484671cf6)))) (q (q (q (w 0xccc03d855d1a4a 0x2bdc074809903fa 0x31946958f4c80f7 0x2ac49540998a0a) (w 0x3a618e86aa8157 0x22da0fec4ef14fd 0x239a208c8e1148e 0x9a220ac8bd06ea)) (q (w 0xd4e1a9826983e6 0x114e1348f010651 0x36c2055cb150155 0x102c7984a61810e) (w 0x3c742db803f1122 0xfc42828c650c36 0xd6436d489180f6 0x162428280aa95ef))) (q (q (w 0x186c36d8357125e 0x2ae03d889107e6 0x18dc2048af7005d 0x2ac2db803f0d0a) (w 0x158c06f889118ca 0x2ae03d83f10a0a 0xf5a57bcf0b1199 0x31947614d2b84d6)) (q (w 0x2c05588910ac6 0x157403d83f10a0a 0x2ae03d83f10a0a 0x23cc4818ec5124d) (w 0x388e6ab8dac9123 0x1472713cb9916f1 0x36b600585351b5a 0x2904134c269005d))))) (q (q (q (q (w 0x102419982689caf 0x2822134c63b1302 0x240c44286df131e 0x105c1fe8e5f02b2) (w 0x1ae42ea83d4931f 0x18bc355831d131e 0x1624006819104d2 0x9a64978dad07e6)) (q (w 0xbd41358b631301 0x8c2134c58904d2 0xc74780898f848e 0x1a1a5b1c1f30d56) (w 0x10340178b630c62 0x3e8c4704dad87e6 0x3a3e4968e5f9252 0x3b564358ec393f2))) (q (q (w 0x3c1e2c48ef59e8a 0x158c06f826919ca 0x26402780ab19ca 0x31942d6803f07e6) (w 0x9a603d850507e2 0x2640558dad16c9 0x158c06f8c6507e6 0x2d9603d83f10a0a)) (q (w 0x2b5a6d6c6311d19 0x15e44584f0b9cf2 0x3c2c4964f0f916a 0x2645b28ead125e) (w 0x1ec1f8858907e6 0x2d7c6954b6584d2 0x1034258863b1482 0x102472b4d2b8816)))) (q (q (q (w 0x102600681910c76 0x3c2e582842311e5 0x240c51984ef1d2a 0x3a1469584090c6a) (w 0x2d942db803f0d0a 0x2ac02783fd0c36 0x31942c483f30132 0xfc4282856301be)) (q (w 0x2392204c26900f6 0x3b3435f4d2b9cfa 0x99c318823103ae 0xbc18e832716c6) (w 0x102c2068b150d56 0x9ca0ebc58907e6 0x3a247bd4b638c36 0x3ab4735885f0fbe))) (q (q (w 0x18c45198e6d102e 0xfc0eb8b630c6a 0x186c2048b650b6e 0xfcc04c80ab07fa) (w 0x14142b180df18ca 0x75e134807b07e2 0x1a32134cdad1d41 0x102c1344409899a)) (q (w 0xc0c4484a339bda 0x3a144c087c11d7e 0x28cc75086350c62 0x16241fe861b1bda) (w 0x141429a8f368607 0x178a134c40b04d2 0x2de471380ff0d72 0x3aec2c485631dea)))))) (q (q (q (q (q (w 0x9a41f885050016 0xc0c01e80390b82 0xfcc04c80ab009e 0x9a60eb807b07e2) (w 0x1a146e382bb1d95 0x3ccc29e86b910aa 0x16e42db8589082e 0xc0e7b08b790056)) (q (w 0x18d41398ceb07ad 0xa407f83030816 0x16e45bc8d59007e 0x9a46728f610b6e) (w 0x2c027861b03ae 0xfcc04c80ab0a0a 0x3562027c07b07e2 0x158c63286ab063a))) (q (q (w 0x14d42ee40ab8db6 0x9a61788f7083af 0xfcc055804f0ab9 0x1ec005850507e2) (w 0x1ee16b8c1a809f 0x271a055ca410659 0x3942b24273975e 0xd92181c505007e)) (q (w 0x11f401f44178456 0x22461a786cc8f83 0x17724c0c6a90661 0xba22cc5df08b2) (w 0x157c2ae80df08f2 0xa446c14a338a0a 0xc8c23e856496c7 0x105620a894096cb)))) (q (q (q (w 0xcba5bcc2891c99 0x25f42b086a90ca2 0xcfc13c830e8ca3 0x33ae0be8d3c975f) (w 0x27da6c1c5eb1ae9 0xaa44154dad997a 0x6ec77f42a98846 0x2b3a675cd3d19d6)) (q (w 0x12d425c882f1032 0x39362f486029c4f 0x390a047c08f001d 0x16043874e6b8672) (w 0x284c4a64e6d8b06 0x16c41fc4e7d90be 0x302c34a4e898076 0x14ec5ff4c0b923e))) (q (q (w 0x13fc5a44e9599f6 0x3afe07f815a9d77 0x3e43664ecd8246 0x16a44ae86f50b06) (w 0x34de6cd8d369deb 0x3bfe27f85330a31 0x34426ccc3511b31 0x3c763a186f101b2)) (q (w 0x3b9c798c49b0d91 0x27944818ef50b02 0x11ec2564ee793f2 0xd346d186cc9deb) (w 0x214c384884913f2 0x25de4bb800e9b47 0x3cce017815708b1 0x39a2408c5f91021))))) (q (q (q (q (w 0x3a5cace25172a 0xa1c62b407180e2 0xe3c1c8803e9cd3 0x34de1bb8d369e6f) (w 0x331c5b3847b1481 0x3d1e0ff803e9e8b 0x38927a6c4ff0a31 0x270c4234f7b9482)) (q (w 0xa2c6d949c38d5e 0x3e6e13c88ca9b67 0x3e7e520838f07ad 0x38a27d3c4ef1161) (w 0x33ea714c5d502b2 0x2a942b04fa99976 0x9e43aa4aa58aba 0x92e125832a9f57))) (q (q (w 0x17627d6c28f065d 0xddc7734faf89ca 0x362c6c986df0dc2 0x213c4238af913ba) (w 0x24b447086af1092 0x3bfa6c9c92b0c36 0x1ec4704f159e2a 0x3c542c4861b00f7)) (q (w 0x364e49586371b26 0x364c78ace811601 0x6126c9c92b0c36 0xb1c2484fb18402) (w 0x3ed62078efe9f67 0x1f4c11f816f1ae9 0x141c6a5416f8dc2 0x1ff42c34d4b8a0a)))) (q (q (q (w 0xe547674587804e 0x8e424a8dba872b 0x1a5c34a86e10422 0x133c34d421181fa) (w 0x162477382390bb6 0x33044278af90b4e 0x3a7a3fec84913f2 0xf442af8a410252)) (q (w 0x3ed403a802f04da 0x31c2c487fd09fe 0x150400c81590192 0x1abc370836705e6) (w 0x24b430d8a5f0c36 0x1bd43eb8a388ffb 0x2a0411c85810d36 0x169c4818ee71b32))) (q (q (w 0x27744278af913ca 0x21244fc8cc1108e 0x1b2a2d3c2dd0d62 0x13c32d86c90422) (w 0x14cc2af8bff0a36 0x2be44ee85a709fe 0x2124427884713f2 0x1ff444282dd0d62)) (q (w 0x171421b861b0b12 0x18dc4958d93125a 0x24ac30d8b010c72 0x24bc495861b1e2a) (w 0x169e2728ef48423 0x38923ebc2d711c5 0x2c7401f8289073e 0x8ac11381da8ffb))))))) (q (q (q (q (q (q (w 0x2c0627f8db49473 0x14626bac1b303b5 0x397401f4d938a76 0x11642d685b1163a) (w 0xbcc00c81590a82 0x2fee5fb8bfa9b6b 0x32ea6ddc27702dd 0xdcc5764e2597fe)) (q (w 0x261c36b4e5d859a 0x13c2d38e769d9f 0x1ff417688b69dcf 0x16242d685b1148e) (w 0x261c06f81550ca2 0x3b9c33689690cde 0x211c4ee8af3119a 0x15046da88e11c42))) (q (q (w 0x19423fec9270032 0x19bc4c380df185a 0x2bcc4668ee712d2 0x13c2d38dfa8ca3) (w 0x259412a83da8b4f 0x3b3c5e8869702ae 0x23842d3865b12d2 0x211c57c89dd0ca2)) (q (w 0x221416e86b1109e 0x5ba1edc61b0ffa 0x294425c811f0a4a 0x27745678b510dc2) (w 0x213c4238c1b1036 0x238471082d71092 0x5be0e3861b1b6a 0x47c2928dbb1c39)))) (q (q (q (w 0x2b3c5a886e10972 0x213c423881b13ba 0xb743588c1b1092 0x3a14494816f110a) (w 0x249c0e3861b07b6 0xf6e74086de82df 0x24ac0b7861b1e29 0x5be31c86370422)) (q (w 0x30e2108c9dd07b5 0x5bc49743db97be 0x19fc70b86ec82df 0x169e73c8eec8973) (w 0x262328c5051021 0x33ea04cc5f90906 0x2cd445b47fd9d3e 0x240a408c89f11c2))) (q (q (w 0x23cc5e8c92703fa 0x1ff63fe89f697bf 0x27dc67d812b1d3d 0x177c091803e9837) (w 0x2a044854db58abe 0x13bc13f87549b77 0x37ee46a890b117e 0x20843658645166d)) (q (w 0x3a6c3fe4b3793f2 0x387613683d09c2f 0x3a62697c27f1a5d 0x3a667568a5d10be) (w 0x3a6e466833911c1 0x3ce2638c27f18e1 0x3b9e01f839d0756 0x1bb4129861b1ce2))))) (q (q (q (q (w 0x186c74c4e7182de 0x3a6433f8ee69d33 0x186c37682531ce2 0x2a92738c92d02de) (w 0x116474980ff81fe 0x1bb274cc03b098e 0x2cb479c8ee79652 0x18dc7388e990c36)) (q (w 0x1912738c92d02de 0x1df42944e998bce 0x17a42f586f318ae 0x196032855c8efb) (w 0x233c462896b11a1 0xec01c868a9deb 0x1dbe615876e9e2b 0x20a2615c2d711c1))) (q (q (w 0xef41df8235021e 0x3a5674a8f4c9053 0x19342b081030dad 0x3ed673886d312d2) (w 0x15847dbc64d0da5 0x3eee2148ace9f73 0x240a41ec03b1079 0x3a144668fab09de)) (q (w 0x1bb27dec6af108e 0x15742638fbf9b9e 0x3f0e26385609f83 0x1b5c3768d591b9e) (w 0x3f0678a8fc10a0e 0x3f027e2c99d1111 0x39c60b78e711f6a 0xce46c483691cb1)))) (q (q (q (w 0x15e46f24e5984fe 0x39c6738892a9bcb 0x35c3348e590119 0x1bcc3a387130e66) (w 0x1b43aa85eb0dee 0x1f7c42c82791502 0x13bc19c86cd10be 0x17a437b4fb58086)) (q (w 0x3f262118dda9f8f 0x3f2e4708e811bd1 0x1cc27e6c7cd0eed 0x3a046044fcf8a86) (w 0x23cc481891b1cf2 0x3bc677886ec9fa3 0x2a925accb590d91 0xac016847b00ca))) (q (q (w 0x182411d830e80cb 0x160c40c87950e1e 0x19a4333886d10d6 0x37c45798a4d161a) (w 0x23344708bc10672 0x14b415286088477 0xa963f488191c62 0x21bc5c183050c8d)) (q (w 0x205c40d89f91042 0x1462182c5e719be 0x1bb2526c4ff0a6a 0x14e435f4af39dde) (w 0x27a64f488cc961b 0x38c6376883d1b9d 0x24ba60dcc1b0dd9 0x1f844474fd38236)))))) (q (q (q (q (q (w 0x3f444974fd5921a 0x36ec4464fd1925a 0x36d401c83949b77 0x1942af8f6509ce) (w 0x1961778fcf1a96 0x2bc401185a90475 0x23cc49784ef0846 0x194496823b9206)) (q (w 0x18d430d825d1fa2 0xa92032c37d1ce2 0x22dc4b2886d0046 0x24bc277837f0846) (w 0x233448188f3116e 0xa96595861b0047 0x24bc494830511e5 0x19475843059d5a))) (q (q (w 0x24b418288cc80cb 0x39c4758863500ca 0x3ac431a82a480cb 0x3ed2032c0651ce2) (w 0x2a7c508852d0bd2 0x1f7c3e187e90eea 0x9e4604885f0b2e 0x238477684ef0846)) (q (w 0x2334479891b1cf2 0x186c49682a59206 0x30dc1b5877c860b 0x1fa438480671802) (w 0x217c43287750ffe 0xcfc13c84ef05a6 0x246c73c88e11dda 0x18d448188cd113e)))) (q (q (q (w 0x24a2182c305125a 0x9e42778ddb0e3a 0x240c46688f30846 0x210a1cac3ab0752) (w 0x227c4708e6b15e6 0x18d4496861b119a 0x299c1828ce5072a 0x194738861b0a96)) (q (w 0x2214043843c860b 0xeb409285dd0a86 0xb041528ce50d02 0x376c4948ef111c2) (w 0x22dc211833f09de 0x152c48188cd11e6 0x2cac0328e710c36 0x27a23bec92d060a))) (q (q (w 0x13bc38089291de2 0x2cac481889f116e 0x1df44968e710c6a 0x2352032c30500ca) (w 0x32fc63243059dd2 0x1df627f8a4d1c2e 0x2a646c087b310d9 0x23cc4978e811236)) (q (w 0x194738861b0efa 0x1ece1be800e8efb 0x196c6dac04f0a31 0x3ba646684ff107e) (w 0x27dc70b812b0dd9 0x385a3bec0650efa 0x11442ef89f70246 0x115c06444519dfe))))) (q (q (q (q (w 0x4dc44288390a3e 0xa641e1880d00c2 0xb4c131877f0e12 0x3ba4470885f10ca) (w 0x14e427f82a114ce 0xcfc13c8635113e 0x13c72340c9919a 0x1bb43388dcf0036)) (q (w 0x27a47788a710962 0x3a8429c891b0192 0x1df431a806508a2 0x28f2032c92d1ce2) (w 0x1fdc6a840c998a2 0xb0c16c887688a3 0x196032892688af 0x291228fce971549))) (q (q (w 0x1514398477d89de 0x13bc5e08a448fef 0x240c0bd891b17d6 0x186c49388f3125e) (w 0x39c4758863500ca 0x29c66018c86948b 0x246c442836f1649 0x2384466892f1206)) (q (w 0x22dc1bf877c98a3 0x23cc49789031236 0x3db4552477d919a 0x29b44f789ab0952) (w 0x11642734d518dae 0x41c2b085df0902 0x2cf41b086750206 0x1b5c369822f1aa2)))) (q (q (q (w 0x3d5a22cc065148a 0x12f42ef4a458e12 0x40c08383f90ac2 0x1b4c5a6851e87f3) (w 0x12f66e784c70dda 0x116403286ed17d6 0x1bb457984bc8a3f 0x3ee225ec45900ca)) (q (w 0x94c70bc3ad0256 0x147c25e8e310dda 0x194548806508b2 0x116635e80659ce2) (w 0x24ba25ec2f51d41 0x147e466892d1f96 0x14a269cca2b1a71 0xbe43604e4798ae))) (q (q (w 0x147c25e84589ce3 0xba25ec92d1cf2 0x32c40d7451f8456 0x3ba616a806b1963) (w 0x217a77fc775035d 0x30d62bc8eed186a 0x30d47b2c2791199 0x187c4794c359206)) (q (w 0x22142a58b77054a 0x30d434f88e11722 0x246c49380651206 0xbe417889e8854b) (w 0xcfc13c87e1110a 0x240c15f8579119a 0xa9615289271236 0x24b25c8c9e9124d)))))))) (q (q (q (q (q (q (q (w 0xcfc53d42a5854a 0x22dc5de81a110ea 0x217c3bf878b124e 0x39e44668b2b15be) (w 0xafc17a82f71206 0x1bb41b38a6708b2 0xa9649684bd054a 0x1a63b880690621)) (q (w 0x116616082c510f5 0x22142118cd11339 0x12f629f854311e6 0x2a4a53dc2ef1d61) (w 0x3ba2549c27f0596 0x339261ac33904f2 0x8ee11d82a5072a 0x22144ce878b1c65))) (q (q (w 0x27a413f8af705f2 0xafc47088cd116e 0xd9c3bf8e32872b 0x227c6728279195a) (w 0xa841778a7b1072 0x19436182bf072a 0x238419c8927054a 0xb2c25e4395919a)) (q (w 0x2384466827f15ee 0x22da25ec543110a 0x23cc30f84bd0476 0x249c27783950a7e) (w 0xfa11dc2a51206 0x35b41cd83cb09c6 0xe5629f86c319ca 0x46a1e5c5430d89)))) (q (q (q (w 0x1b0c49784bd85ea 0x24a21cac53f072a 0x9fc0118ddb1de2 0x240c27788cd116e) (w 0x275447984230c3e 0x8ec49388cd072a 0x8e49682a500ca 0x289a11dca151525)) (q (w 0xdbc152cc871806 0x984612439590fe 0x1e945a083c312ba 0x1e0c50d8a431016) (w 0x1ffc1b6836b0ef6 0x1ac16a8b2507ca 0xcd413c84ef028a 0xff40088aa28fff))) (q (q (w 0x1f3455680a90a5a 0x1e243c789e50e7e 0x51404382cb1526 0xdbc61a401189de) (w 0x177c75f85608153 0x28562a18d9493d3 0x37da53dc5431ce1 0xb144c94aa38a8a)) (q (w 0x365c387499380d6 0x1f9c3f78f1d13ca 0xd3c1a885e90bd6 0x10f406485a91516) (w 0x13bc30f8af10846 0x161a21ec087058a 0x28ac54045878932 0x188444e4a2b95be))))) (q (q (q (q (w 0x187c3108896964b 0x22d450f88769683 0x31545d24a1f9162 0x38c41e286d6986b) (w 0x8c03286bd0dda 0x33445f58e1699a3 0x334601186ed04a6 0x33445798fc10045)) (q (w 0x33462a286ba95e7 0x2cf417b82f51add 0x12a4552803b086a 0x2d3433a89ab0956) (w 0x1b4c36b822f0a0a 0x1945a486bb0d7a 0xfe41b04aa58046 0x1b4c1178d51167a))) (q (q (w 0x8c55283f98dae 0x35be2528674954b 0x236c43f8a931161 0x365e7ae88b89b2b) (w 0x2dda6fbce850fa5 0x2bcc4974b7785f2 0x2a945f58c509c2f 0x3a82718caf30046)) (q (w 0x2bcc0328e3116ee 0x3a0460388f295e7 0x2bcc4938b779206 0x12042734af39c2e) (w 0x1aec2b085df0a7e 0x2cf44b48103020e 0x2bcc5f586d70da6 0x8e0328023154a)))) (q (q (q (w 0x1812552c0451ea9 0x4f42e741a5834a 0x391a603c59715e7 0x2a7a70bc13d0b92) (w 0x1012718c06d0af6 0x325c56f4cb99972 0x1bc264bc2790af2 0x1bd4387895d034a)) (q (w 0x391e18e8f669c67 0x116275fc6a51de5 0xc041394ee9876a 0x2e0616d8b8084e7) (w 0x3442779c2791e55 0x9dc6f344f589ea 0x36e613c8db89a23 0x3a92555c5671555))) (q (q (w 0x14147bb4de7851e 0x3b5e0998ed69d4b 0x359a0d2c5eb0349 0xe41104d678af6) (w 0x38a62eb8e288443 0x382210dc5350435 0xb042284e09859a 0x136279804c88a3)) (q (w 0x303227ac27d09e9 0x4cc1104c0d8c42 0x264e13b89928443 0xd0a154c6230551) (w 0x1b7475043438682 0x31762f58c5c9e3b 0x3cae036857b0a21 0xa6414e82d30319)))))) (q (q (q (q (q (w 0x1c4c378875b00ce 0x3544369475b8e1e 0x3d76011892a9aa3 0x13bc64b89971645) (w 0x18d46b9499784f2 0x3d9c2a386be9ecf 0x1ffc4424f6d85de 0x30f43444f779236)) (q (w 0x3dde7bb88e0987b 0x240a7dacc131771 0x344c60b4f779eee 0x201c22285d10aee) (w 0x302450d87c50e12 0x1fbc3f4842309ba 0x2f7c47987e70fd6 0x9e445b83690582))) (q (q (w 0x2dd435e861b1236 0x227a60bc1c705f2 0x22dc7dcc33503d2 0x1f9c61c4c17982e) (w 0x6dc15d807f0fa6 0x18ec277803f0752 0x305c17887f717e2 0x16e47bb88e104f2)) (q (w 0x3d7448185890b6e 0x4c40938b6e97e3 0x6431a84c90b82 0x2fec4974c178a8a) (w 0x16245f88f7789de 0x2fc64668f5d1206 0x3f2e4478ab31181 0x23ea7e8c4ef192d)))) (q (q (q (w 0x265e13c89971d8a 0x32b445a87451139 0x3f44441803f1566 0x1f9c3c28c3900fe) (w 0x9e419f87d30d46 0xbac3394ec589de 0x1f943f388bf1872 0x2ca44468dc70fa6)) (q (w 0x19ce13c84ef1d8a 0x3afc2b18acb1ab1 0x27bc1ae8195094a 0x91c1ec83d705ea) (w 0xfc3698beb0736 0x16243398a6d16d6 0x3c2a1aec5b90b6e 0x1afc2a286bd0c36))) (q (q (w 0x16241ae84ef05ee 0x2fa21aec8cd1206 0x3f2a339c2eb1eda 0x1f4c3f3867317f6) (w 0x265a339c27909de 0x265e2c480a1182e 0x2c2c60b8b390ef9 0xf641148d6f04de)) (q (w 0x265c5f586d314da 0x4c4093867305ee 0xd742df85890266 0x3db4758426f9206) (w 0x30e403f86730766 0x9e427787d30fce 0x1b7c60b88fc8767 0x1f9c0fe85890142))))) (q (q (q (q (w 0xecc3ba87d310da 0x16fc2c4827904de 0x233448184ef06ba 0x9be4938f5d17e2) (w 0x16dc01f86811d09 0x2fac742435d8b72 0x305c5bb892e8767 0x23341ae80a118a2)) (q (w 0x39e451588848ce7 0xcfc5bf477d925a 0x305c4968e7917be 0x28448185890efa) (w 0x19cc1d988cd06ba 0x9be7ae826f124e 0x21ac4fc879500d1 0xdbc6f586e5093a))) (q (q (w 0x243448583351bd2 0x2212034c27911b6 0x223a1aec8e107ca 0x1a2339c8eb07ca) (w 0x1df62e2854b1eee 0x46c7b78a071df5 0x23f24cbc33f04f2 0x13bc591842317f6)) (q (w 0x288c0f04a0784f2 0x7401f826b07b2 0xbd436185d50a7e 0x281a511c3cb132e) (w 0x3f4a4cbc9970c6a 0x288c4cb8a0716ea 0x16bc2c4877d1206 0x3c624cbc5b10b5a)))) (q (q (q (w 0x23ec29f86e913a2 0x1f4c3e6886b03fa 0x265c4a184ef0eee 0x16bc2c4877d1206) (w 0x1df613c8f5d04de 0x265e5518f671b29 0x265c476861f1479 0x20643848c951132)) (q (w 0x1ba443688730f16 0x265e46d890d06de 0x19cc511c2730dd1 0x28ae13c8aa31ece) (w 0x22a47e78b351181 0x19ce13c88eb0ce6 0x288a536c27906b9 0x28ac3398a6d1f9e))) (q (q (w 0x1f4c3bd879110d6 0x265c13c87550d46 0x265c503899709de 0xccc1b081070212) (w 0x19ce36986d7045e 0x14fc2f183cf0d7d 0x1f340fe88f2879f 0x240c1e784ef0eee)) (q (w 0x1b5c33989ef0952 0x162413c877d0da6 0x23347ae826f0b5e 0x16043ad41fd924e) (w 0x2b7c19f8d990ee2 0x1a7c4968bc111c2 0x27e43ca85eb0bd2 0x1b7c436886b0efe))))))) (q (q (q (q (q (q (w 0x17142d78069125e 0x8321e7c54b0b12 0x1dc45d787170ee6 0x160c43589f90f2a) (w 0x37a46f586e30b02 0x238c49a82331ee6 0x1a41e7803f126e 0x16c42e285890a96)) (q (w 0x1a634f85af0b5a 0x46c3bf8b7506b9 0x24bc47086e510da 0x1a7457888f2879f) (w 0x24bc48183cf0ce7 0x2dd472543cf8d3e 0x1dfc1f288870a86 0x238c36f811b10da))) (q (q (w 0x41c1e78905126e 0xccc1178b3d06c2 0x162403486d70da6 0x1a634f85af0b5a) (w 0x46c1e7c2f5194d 0x249c49786730a7e 0x23342d7858900d2 0x1a67ae826f03fa)) (q (w 0xa3404941fd9256 0x2acc55c8a9284df 0xf964d18b50851b 0xa36442828d116d) (w 0x1a8e45b827f17cd 0x11b23adc5431639 0x3942af446d8116 0x265e2fc88008efb)))) (q (q (q (w 0x281e13b83751dfd 0xa2415b8dd50579 0x28046eb805e9447 0x3a6202fc291172e) (w 0x24a44218b3b137a 0x3a0456a8a7c937b 0x24bc481857911c2 0x31b462b4a2b9236)) (q (w 0x120c1814a6d8a52 0x2a8e31a8e708607 0xe42dc83031dc1 0x164c13d8a6c9597) (w 0x3a144de8775006a 0x2b2a4dec7e9124e 0x1fcc536c0e510b6 0x301c4de4acb934e))) (q (q (w 0x218c57c88251016 0x20964948fa310c2 0x2a5a4dec67f1595 0x1b4458b885f104a) (w 0xd244de88431252 0x238448d8e7909de 0x1ab40fe854b1206 0x20961d38a6c8da3)) (q (w 0x24b2368c6d11259 0x1a5a368c6d11456 0xd9c70a4a2b84b6 0x323239cc739187a) (w 0x1fdc6b08a979096 0x2c5e0cb82890746 0x2dd445b87391109 0x187c40a47399ece))))) (q (q (q (q (w 0x33b240ac4dd19be 0x20bc40c8605162e 0x1ce444f8621155e 0x238448d881511e6) (w 0x3a1449489271206 0x7f4369865b1d9e 0x2bb239cc6d10d5a 0x2c5e13b83750582)) (q (w 0xf020a0c1410b9d 0x21cc2bb8d5f0e12 0xb540a28ccd1b1e 0x15141b388850dce) (w 0xa2417786c1056e 0x10a42138b17116e 0x3124294863500fe 0x249c3c587e917be))) (q (q (w 0x2c5e6338d6709de 0x1bc4335827d17f9 0x2c8e38b870f104e 0x304c1bb827d1c2d) (w 0x136c59182151b4e 0x202c384869b0d2e 0x21bc438887315f2 0x14a40cd84270dbe)) (q (w 0x13bc3bf87e91032 0x98c31082d31ace 0x3a0458b889f18ce 0x24bc49388e11236) (w 0x1b1c35681fd1206 0x1bb20cdc7390da2 0x281a10ac5b9074e 0x65c64746d19a36)))) (q (q (q (w 0x281e2138e4c8e73 0xad258bcd5f0d35 0x137458b4b238512 0xdc412d83c0962f) (w 0x2ca650082048783 0x1a0433f8a6d007d 0x2cd613d843a94db 0x24bc44f86211579)) (q (w 0x36a44964abd924e 0x165436f886b13f2 0x246c481892f1d5a 0x2cf6519800e9677) (w 0x390a5bbc3a31b65 0x238444f892d0c42 0x15e456d4b7f924e 0x227c4968929181a))) (q (q (w 0xfa56dc91b116e 0xbac6e04b97842a 0x1aec17b854697cf 0x31243f48c6697e3) (w 0xbac505807f125e 0x9dc2464bfb9236 0x22dc2ca85791532 0x1ab40fe8bfb125e)) (q (w 0x2fac48d8903125a 0x1ab40fe89bd0336 0x1ab45be81fc97f7 0x2ff65fd8b3b0336) (w 0x22bc603c2771bc9 0x5746bf892d0a8a 0xf4c1ec861b06aa 0xe4c74286bd0d7e)))))) (q (q (q (q (q (w 0xbd456d415d9d5a 0x301c45c415d82ba 0x1624742815d126a 0x246c75683930dda) (w 0x2f9c1238b7d1206 0x3c542db8dc70d16 0x2fec5fe83930dda 0x5760cd86ad03fa)) (q (w 0x27740cdca99125d 0x22be65086cc86ab 0xd9256dcecf0da5 0x18d435d4be7845e) (w 0x2ff6116819497f7 0x2c8c24082530d1d 0x652603cceb198e 0xb042484c178456))) (q (q (w 0x1b6c25689848923 0xa241cf8dd89893 0x1b7c4338d1498a3 0x29bc48d88f3113e) (w 0x228431588f498cf 0xbbc65348f59682 0x118425384e89683 0x29f445f446188c6)) (q (w 0x9c3da8404894f 0x13a669c8a7c804f 0x21da63cc28f18f1 0xcba274c57909d2) (w 0xb14563424b8496 0x323e63c800e958f 0x328601580290ced 0x2dfa666c06b0539)))) (q (q (q (w 0x150c0ad4b7f9d5a 0x26ac2ef85d91f22 0x2df41ad89850952 0xd92675c6d70da6) (w 0x3dc44d88e890056 0x28044cf832b0122 0xa241d08a230662 0xc0a4d8c0e50072)) (q (w 0x3a181c0390076 0x3944cf8ced90b6 0xb044574d1b8606 0x33742ed4d3984ee) (w 0x3376092803b1d2e 0x356643682770ee9 0x350a676ce5119d9 0x1aa47918f5b05e2))) (q (q (w 0x34ac4b18ef69aff 0x21b4435881913f2 0x31e47704d8f8dc2 0x21726cac289132e) (w 0x2d9c06f855b17ce 0x369e283800f10b6 0x24bc6d4ceb90dc1 0x120442e865b1bab)) (q (w 0x141c6d383671ca2 0x33ac49689971b2a 0x1a1e343828902ba 0x1b826d3cc791dc5) (w 0x1b2c42c89dd1f16 0xccc42e865b125e 0x141442d8b670ab6 0x141c0078d090a0e))))) (q (q (q (q (w 0x22dc4968da70a0a 0x24bc7c58d8e9b4f 0x1a1c45b8da71d5a 0x1a1e788815d19d6) (w 0x36da6c7c9631a55 0x39843224da784ee 0x150c66a863a9b6f 0x350c2af4dd98796)) (q (w 0x10f26a5cd4b1416 0x249c44288f304ee 0xbd46a5843d916e 0x240c496892f0602) (w 0x1a1c6ec854b19d6 0x275421e4d4b82ba 0xc046ec8d4b0c76 0x240c496892f0d0e))) (q (q (w 0x10f62a5815d19d6 0x32344cb855719d9 0x10f42d68289162a 0x3944752468782ba) (w 0x27e46c74ced9ad2 0x1b7c436886b1032 0x23f430f8ae89a97 0x17ec7644ae9926e)) (q (w 0x265c72886870cae 0xa240ae843d0b5a 0x65c47a8afc8d0f 0x158c18c82bd1da6) (w 0x5742d885ad19da 0x21542c48ae90512 0x3f3c4c284a51afa 0x10f40ae86d70da6)))) (q (q (q (w 0x352c4964afd8d0e 0x1a1c5748afd1d5a 0x249a343c43d0b12 0x13bc13b87750ce6) (w 0x22dc48186df10da 0x10f42c48687125e 0x335431d86ba8ce7 0x90c01f46878a86)) (q (w 0xbac2ea83d91646 0x1d6a121c9d1071a 0x3cea3adc2f702b2 0x7641ec4ae985ea) (w 0x5642a18b1d0c76 0x3a0ecc3cb05ee 0x7fc3288b6716c6 0x1a241fe83331d96))) (q (q (w 0x2acc3f389e51412 0xe3c27781d9110a 0x162401f8903116e 0x16c433982430866) (w 0x1a40ae843d0b5a 0x7cc59e41d98d5a 0x22320f9c99f03f6 0x105a121c90b1326)) (q (w 0xcc419481dd01be 0xe401e824d1b8e 0x7cc4c0855e882f 0xabc043887a887b) (w 0x150c35d465199b2 0x26066a183308ce7 0x346a516c2911459 0x16c44d84afd8b62))))))))) (q (q (q (q (q (q (q (q (w 0x2c8e27185da9363 0x176a59ecded19d5 0x267c0498a231d9a 0x26c401f85ad09c6) (w 0x26c629f8fcf167a 0x1db25b1c33316fd 0x1b5c1ad898509ca 0x35fc6474cd98a7e)) (q (w 0x7fc4cb833101ce 0x323e01c803d0512 0xaf41248b630651 0x57429f8b410512) (w 0x2a5c0494b63991e 0x3f3c66c8c8f16c6 0x5740ec89b10072 0x2a5e29f8aa29363))) (q (q (w 0x90e47483750485 0x76456d8b751579 0x1b444934abd9362 0x13bc45b892d11c2) (w 0x2af45b1c903125e 0x3e2c4c94abd9362 0x323e45b8903110a 0x26c455e8cd916c5)) (q (w 0x24b24d8c1d902ba 0x262c603865b1baa 0x24b255ecd950d4a 0x572603cead1b52) (w 0x2ff40c24ced9f9e 0x262c159885d0402 0x120455e86a50a0e 0xa241b389971b2a)))) (q (q (q (w 0xace1d0839f007e 0xacc42ecc07125d 0x33b466c803f0b5a 0x14fc1d0839f1682) (w 0x26c41b3815d03b2 0x36ec2c38f248567 0xd1c1a2878913ca 0x22fc4468243174a)) (q (w 0x264a121c94311d2 0x23ac460888f0692 0x6845464345921a 0x323a546c2770b0f) (w 0x336412183451d6e 0x7640ae85c50a96 0x2af615989b106ce 0xace1598adb16c5))) (q (q (w 0x158c352824f1315 0x261418c84a5032a 0x1b5c3698b3d06b2 0x2af454b82b310ba) (w 0x7640ae89b106ce 0x139423c84ac849f 0x21763108aae8567 0x1eca4d8c5e70c8d)) (q (w 0x267c7d78a4116ce 0x5740ec824f0a7e 0x28b47a289768f67 0x13942558cce92ef) (w 0x351a54bcf7b132e 0x1ac277853103a2 0x74645b8885010e 0x22142778ab11411))))) (q (q (q (q (w 0x74420c8e2907fa 0xc7412383d7026e 0xa3c00784830ac6 0xbdc00d8a970d52) (w 0x22dc48186bf057e 0x25dc516858913a2 0x1ecc2d6803f03fe 0x76429f83cf15fa)) (q (w 0x114a0e8c24f02ba 0x1764271803f03e6 0x3ccc17b809502a6 0x19c44e886bb0d7e) (w 0xf3c5be899f03a2 0x76429f8faf1482 0xca20a9c24f02ba 0x13945208f9f0482))) (q (q (w 0x2002120ce2908ba 0x16b41208bb107ee 0x395c0ab8d708483 0x3c0403c800f0566) (w 0x6c120828f0522 0x1aec35f804f05ee 0x16b401f81d10ce2 0x76429f83cf16fa)) (q (w 0x5740a985b1049e 0x16b42718ee480f3 0x1e41c8838f007e 0x57412781d90a7e) (w 0x3142034c6ad00d2 0x27e472f407985de 0x1e401f415390d6 0x18d417c8dc883a3)))) (q (q (q (w 0x906035888483b3 0x13044f4424f8a22 0x16bc1d389a7098e 0x8c6728caf0d0e) (w 0xace0ae80690b5e 0x14fc4d384e30bb1 0x16bc0118ce50566 0x1862011c06902ba)) (q (w 0x26dc00740698996 0x371c30c415d8862 0x114e1fa80e50567 0x574282855d0abe) (w 0x29223d9c631133e 0x1ecc0114801939a 0x25de4cf8a0e8f67 0x2eb23d9c0230f66))) (q (q (w 0x19bc36d49e985de 0x1aac4be89a9152f 0x1b6c4b9856092fb 0x1aa45ca866d08f6) (w 0x114c4c1497392fa 0x114e355855d0abe 0x113e360844f03c1 0x264a400c5951001)) (q (w 0x249445a888306ea 0x243440088b0924b 0x1654344497d9202 0x237c47588ad10f6) (w 0x200445b4ab191b6 0x3f5255ec925125e 0x25f2400c2771002 0x7641998ab1157a)))))) (q (q (q (q (q (w 0x1a340f982470652 0x3c4db81b50832 0x114c27686a90a0a 0x1ecc318899f12e6) (w 0x8c4bb802313d2 0x156c5fe8c4883b3 0x104c346843d1d7e 0x7642758b490a0a)) (q (w 0xd640ca44eb92e6 0x1a340f98ebf0652 0x13ac31784530d52 0x7660ec802312e6) (w 0x764229c9770045 0x13ae68d8c7483b3 0x12b428f47b38046 0x3afc06f855b0652))) (q (q (w 0x1aac346843d03e6 0x1a320f9c9830826 0x2cea128c61904a2 0x319a0ecc1d90f66) (w 0x10f649788e11d02 0x8c4cf800f136e 0xad426382688a3f 0x3692134c1bf169e)) (q (w 0x25ce36b8359063e 0x2af603481b50879 0x2af4318861312e5 0x3c28f84c30ac2) (w 0x8c0ec899f1306 0x14143e0855c8987 0x2cea28fc03d0076 0x8c0ec86138cf6)))) (q (q (q (w 0x130e0ec851f0986 0x238474082c11581 0x1146131845092e7 0x24bc45b827712e5) (w 0x147c4c1800f04d2 0x18bc0348197133e 0x7660ec80230986 0x762261cee9151d)) (q (w 0x22320ecc02312ee 0x147e1e688bf0d12 0x2dcc52084c10959 0x2a64478497380d2) (w 0x7645be8b3a951f 0x7645be86130f66 0x245c15941d98046 0x1ece2ae855f01ca))) (q (q (w 0x3e3a48bc0951341 0x94c34649a18a0e 0x1aac191855e957b 0xcba57ec9a11312) (w 0x381c10086db12fe 0x1144454497f851e 0x2af2228c8eb1182 0x114c0ec8afd12fe)) (q (w 0x26ee4dd82b292ff 0x2bf64bf8ee31675 0x22b445f8f0f094d 0x129c7a782aa894f) (w 0x21b4435878b13f2 0x26dc0cb84510dc2 0x200427444518c32 0x25f428f89250af2))))) (q (q (q (q (w 0x106421885451562 0x1aec276800d08a2 0xccc01186bd057e 0xa3c1b38201065e) (w 0x26ec07283911ca2 0x26ec3be8abd0046 0x76457e897f0046 0x184460b818488a3)) (q (w 0x80463a80e5065e 0x11443188afd051e 0x114c4bf8b3b0046 0x1aac5b2800e88a3) (w 0x764228898b1342 0x129e0fa832e88a7 0x1a4318862f0879 0xf401d83b1037e))) (q (q (w 0x764229802308a2 0x39ec01141d996fa 0x184c011443d851e 0x15920ecc45103b2) (w 0x17d400780e7098e 0x76435280230bee 0x72437040e788a2 0x7660158ba88393)) (q (w 0x8c63a83031f31 0x264c44243039316 0x3372228c903116e 0x11461b384510a86) (w 0x21b43bf8f4f052d 0x90c0c383450dc2 0x90e0da8b6f030a 0x24bc45b81c9113d)))) (q (q (q (w 0xafc121892d11c2 0x152c228853f0d82 0x49409783670b8a 0xcbc19980231376) (w 0x26ec1d0839101ca 0xc0c2758201051e 0x72601180e719d6 0x394197833308a1)) (q (w 0x13ac7288201051e 0x39c18181c90c5e 0x7260118c750046 0x1eca121cddd16b9) (w 0xc0e011898b133e 0x28ca1a2c9a90d55 0x394193803f131e 0x19c41a286ab0abe))) (q (q (w 0x3c18186310322 0x33ac01181c9133e 0x1df401f430381ce 0xc0e4c58302868b) (w 0x2ed455e81d5082d 0x756147868d048e 0x305c228cf971bf1 0x14fc3608ceb03aa)) (q (w 0x340e482510862 0x75601180e70606 0xa3c0bc8abd0651 0x754228c45108a7) (w 0x75618181c90046 0x7cc2678b5b1259 0x19c4756861b157a 0x18bc0738ceb0392))))))) (q (q (q (q (q (q (w 0xc0c006802303aa 0x72401184510666 0x305c22941d58606 0x7545018f971bf2) (w 0x72601181c90606 0x7564818f4f06b9 0x7ce0e4898b1cdd 0x30400d4303887a)) (q (w 0x138c3608dcd0bb6 0x24b2060c53f085e 0x29bc1998ead0486 0xec45b980c10487) (w 0x33ac03481b5037e 0x72433d803d0076 0x7cc006802301ce 0x90e1218b728183))) (q (q (w 0x37c2ad84e1005d 0xa3c194832b03ea 0x61418f8fc2885f 0xec4121842f182e) (w 0x3d643178631051e 0x19ec0608671001a 0xf40f9830319d6 0x8c07381c90076)) (q (w 0xa3c00482688487 0x54e0a986e084d3 0x54c4758d231151 0x9a41b3892d1d5a) (w 0x186c33d8ceb0486 0x7240f980c10c62 0x1382060c02301ce 0x131c4b9415388ee)))) (q (q (q (w 0x37c0a9802e8487 0xf141e48231065e 0x14fc20986710486 0x1af435d817702fa) (w 0xa3c006802300d2 0x54c520842e82ef 0x23045d2888e82a7 0x22dc5d288848463)) (q (w 0x21b4134c78b0487 0xe343ad892f0dc2 0x19c400f815306ce 0x280c0bb862f1eb2) (w 0x7cc00683030182 0x72433d803b19d6 0x8c4bb802301ce 0xcc2073c4cd0183))) (q (q (w 0x5de4c181539652 0x17e098813300bd 0x3c0e4c48318c9 0x30202fc0e500be) (w 0x17c01f41f39e0e 0x39c06081f30cfa 0x17e01189b50046 0x94c19841f39316)) (q (w 0x1a32181c03f03f6 0xc0c01c813310b6 0x1aa42ab81f3078b 0x17e07380c100be) (w 0x261472384790ac5 0x2684355800f0dae 0x3c506868c83e7 0x39c0f9803901ca))))) (q (q (q (q (w 0x26844c4805f1342 0x39ec2ab83c480bf 0x8c073805f051e 0xdd445f405f8182) (w 0x3a42b140e791d2 0xf5c2ea86ba81d3 0x3c2e083f501d2 0x28b412382b300be)) (q (w 0x13344dd803f049a 0x572074c0230182 0x305c17a81e10892 0xca42ac8a410ce2) (w 0xa3c6fc81bd0662 0xacc02f80e9001a 0xfc1268a2d048e 0x8c06084cd1376))) (q (q (w 0x3a43548f9481d3 0x133401f89bb049a 0x2aa074c0c10046 0x9341fd855908f2) (w 0x2dc449741bd871e 0x1aac72383d704aa 0x37c01784ad0bae 0x16240de83f50ac6)) (q (w 0x19c40278ead0c36 0x16b401f838f01d2 0x28b20dec05f0182 0x6f40f9c00f049a) (w 0x16b401f838f06a6 0x644338805f0182 0x2cec01180e90c62 0x2cea074c023136a)))) (q (q (q (w 0x155c00783030b5a 0x3a435485050a0e 0x3a602f8b7d0182 0x30407484cd18e9) (w 0x19ec01f40e98046 0x2df42d88b3a8323 0x6f606080e900be 0x6f42418c6501d1)) (q (w 0x3dec23d8c648607 0x216c181800f0522 0x17c09980e5037a 0x2b0a02fc0c101d2) (w 0x262c02f43038fba 0x39409981bd10b6 0x5da02fc0c101d2 0x1a2444140e98072))) (q (q (w 0x2af40f9840882ef 0x17dc2fa80c1099a 0x17e011805f0be6 0x1242060c9ab1af9) (w 0x1a0c4d341bd8f16 0x8c71e805e83e7 0x23521a9c05f042a 0x230c44988d11cb6)) (q (w 0xbbc6e58b56871f 0x16e46b643c58372 0xe641758be88793 0x102c29c85188813) (w 0x3c37685891d96 0xf24258803f0736 0x41c5b5441389fe 0x2ba413586ed07b2)))))) (q (q (q (q (q (w 0x3d8a135c2f50736 0x299c1cc82eb10aa 0x1fcc209442f8792 0x104e1e484b1085e) (w 0x16dc007847d0ab9 0x2812209c4ff0826 0x10f6340803f0b6e 0x13fc2908671009d)) (q (w 0x1aec29c8eca8893 0x157c2c484518892 0x2a440298c8d0962 0x1aac02d843d0522) (w 0xa4627f83c90826 0x91c2288d5700ed 0x12c41cd86ed0b12 0xa3c548828b0012))) (q (q (w 0xa444bd84ff0d56 0x16dc73742918792 0x13fc148803f0827 0x33d422342918792) (w 0x10f629a85af19ca 0xd7a228c9750521 0x388c224435f96fa 0xfdc765853908c2)) (q (w 0x1bb400d8589048e 0x10bc01f839b04d6 0xd7c21e83c90962 0x13fc20984510522) (w 0xfc340884a84d7 0xa4613582910792 0x2414884c71d8d 0xf2401f426b84d6)))) (q (q (q (w 0x1a0c13582918d0a 0x14e431d426b84d6 0xd7e17d86bf0d7a 0x10be27f8f6119f5) (w 0x10ba21ec53917f5 0x212c355805300b6 0x1624765405389fe 0x312c6b1852080b7)) (q (w 0x1182224c4ff0dae 0x19c402d85391b6a 0x6e1fb84ff0036 0x36e40658061085d) (w 0x34ac73982c11cb2 0x217c430881915f2 0x2c0c75a826b107e 0x33ea1fbcead0b12))) (q (q (w 0x94c20b8d63009e 0x741fb8329048e 0x1bb43538d610036 0x14c224867104d6) (w 0xe41298dc7049a 0x1a9c6b0801b087a 0x371c02984490dda 0xcb200dc03904a6)) (q (w 0x16c37643f79ac6 0x24b419f8b7e80b7 0xaec17788f5071e 0x1bb442a805b0512) (w 0x94c6e380530892 0x6c355826b0072 0x19c46da401b89fe 0x6c29c86bb00b7))))) (q (q (q (q (w 0x6e27f80530892 0x14f435d84ff00b5 0x16e6258f4c80a7 0x6e00d853d00a6) (w 0x1aec35f863505f5 0x29342d78ed080a7 0x3574027438f89fe 0x6e1c7801a882f)) (q (w 0x1bac1c7c12b0abd 0x6c345442f875a 0x114629e8cd48037 0x6e27f84130035) (w 0x9ac5488b910609 0x12e2182c01b137a 0x6c18286811dde 0x104e79f801a860b))) (q (q (w 0x1bb4340838f0759 0x6c13584ff0826 0xe3e56e85d084d7 0x6c5368f090035) (w 0x1af44ca8064875b 0xeb4135868105de 0xfa00dc01b060a 0x3adc5bf426b848e)) (q (w 0xeb61a48d38860b 0x21d2209c4ff1b59 0x350c15e445385a6 0x12e65878460895b) (w 0x3aba270c60f0571 0xa2c73d44e994de 0x147e072891689d7 0x2e5a2abc6310d79)))) (q (q (q (w 0x156e34285598d06 0x3cbc00d45d78036 0xda411d83968c27 0x22fc45388d5111a) (w 0x2abc44f423b9246 0x29bc776886115f2 0x1a260a28884872f 0x306a3adc6310d75)) (q (w 0x1a0c342803f0b72 0x3b622ebc5d70036 0x175e2eb84ff0c26 0x175c29c81750035) (w 0x23cc564891a8037 0x290419445d79256 0x23cc54a891a8c27 0x1f764278af90f67))) (q (q (w 0x234c26e833f16b5 0x1abc47c8921127e 0x23a23eecead0fba 0x13a2400c8a7155e) (w 0x24aa274c84f15f2 0x13a653784e91cce 0x212e5078953001d 0x13fc2ae8cbf1835)) (q (w 0x1aca2adc55b1e5e 0x217c42aca131db6 0x22a631388f29127 0x27ca171c2e30d65) (w 0x34ac13c833505ae 0x1abc77a884f1036 0x35ba469c9471256 0x20fc77b4917845e)))))))) (q (q (q (q (q (q (w 0x212442789f91036 0x1cf65a6873c9243 0x24964718e091269 0x213c4fc881b1f09) (w 0x269c19449539092 0x25ce147803f03f6 0x25d621186231385 0x16242ad892711e6)) (q (w 0x1bb24bbc01b1256 0x156c7df497d874a 0x1b6a4bfc03d12ee 0x261218fc31f135e) (w 0x13a24c4c3291366 0x60405f80bd1c82 0x3d3431b85fd17fe 0x1b6c6ae865b19f6))) (q (q (w 0xc7c4c483190d56 0x37c07287c11c06 0x157c2ae855b133e 0x25dc00d897f09fe) (w 0x2f465f88d2817b 0x13fc4bb855d0ab6 0x131c01f40bd8036 0x25dc2ae855f01ca)) (q (w 0x13a64bf831f89fe 0x2f400d89470fb9 0x3e8205ec55b09d2 0x3c147803f08ee) (w 0x267c06f80e50f82 0x248435740df8726 0x6c77a89471d5a 0x25fc05e8ebb01be)))) (q (q (q (w 0x25dc27f855d0abe 0x7c06140bd8ab6 0x11de44986c881bf 0x2f4274c01b1255) (w 0x25dc75d892c817b 0x238c32e8ea28c6f 0x206c7d18d2a8f83 0x1ac4424884f13f2)) (q (w 0x1f764a487c10c46 0xbfc05685370a35 0x371c15a8ed3057a 0xa241d184c71e6a) (w 0x18dc2ad87dc815b 0x27dc2ae80e5015a 0x13fc00d8977017a 0x224e4fd8fa28fbb))) (q (q (w 0x1f043ee88d91c42 0x2b44a486370ab6 0x2f44fb855d01ca 0x1f7627f801b12ee) (w 0x146e27f8cbf0a35 0x146c29b82a91f89 0x206c4b68a4300c2 0x9dc4278847008e)) (q (w 0x23943118e210692 0xd8c3ee893111ee 0x2b44a486370ab6 0x2f44fb855d01ca) (w 0x2b627f801b12ee 0x20aa154c37312c1 0x3c5474f4363810e 0x15744fb855b0a36))))) (q (q (q (q (w 0x1f021b9c4ff12ee 0xb5c7b4451b8fae 0x206c33186651a56 0x213c4a98a1b166e) (w 0x179c31186af1092 0x146e77a8eb30a36 0x254c3338a1b1ed1 0x38846c88ce11092)) (q (w 0x3acc49888e51aca 0x3d2c46c46239dea 0xdcc29b86230a36 0x142c2a58eb31dea) (w 0x157423385c50ab6 0x2f475d80ad09fe 0x28fc47940ad92ee 0x36dc66f40bd924e))) (q (q (w 0x24cc49f85e70cba 0x6c05688f91272 0x15742338ebb0ab6 0x1ff2056c4ff12ee) (w 0x156c78a8caf1e6a 0x25dc05684ff0aba 0xdce29b84be815b 0x4242b18cbf19f5)) (q (w 0x1b4c36b89690206 0xd2a25fc0ad09fe 0x249a1a5c3411a42 0x1a04056451b8ab6) (w 0x101e1a084068ab7 0x22e218fc55b063d 0x10fa2adc8cf124a 0x199c2118a07080e)))) (q (q (q (w 0x1f1457c84dd0d2a 0x27e4661884f1036 0x187448d86af1092 0x24b4479850b119a) (w 0x101e18f84bf0a36 0x21c16885f115dd 0xc7c76c87fc85a3 0x104a18fc97709fe)) (q (w 0x176c29b843f9db2 0x139c4fb831f0246 0x2b44b3855d08f6 0x13a44bb840709fe) (w 0x129474a8562815b 0x3aa218fc4ff081e 0x2bdc1214407928e 0x13a64b684bf916e))) (q (q (w 0x172a28dc5e50d55 0x1aaa249c4990926 0x8bc33a44998306 0xc7e36986d7063e) (w 0x33ec29d8bff07ed 0x2b437584ff0a32 0xc7c00d8407049a 0x25221fbc685015a)) (q (w 0x21243588e671da6 0xa3c4b98a411d86 0x103c65d800f080e 0x16e42db83f70816) (w 0x251c056831f0dd6 0x101a1fbc01b0d0a 0x1bac00d83f7145a 0x93434280ad063e)))))) (q (q (q (q (q (w 0x24ac2dc85b7007e 0xb2c6a3431f8036 0x207c75e42cb828a 0x39450043f78c8a) (w 0x364c2094407874e 0xbcc5d345b789fe 0x2b418f85b68b73 0x13fc18f855d1e6a)) (q (w 0xc7a311cf3f063f 0x1a0418f46378fe6 0xb461688cc48cc7 0x246c4668885116e) (w 0x188c2db80ac8ccb 0x24b419f8f408b6f 0xb7453046eb919a 0xc7a3e0c88d117e))) (q (q (w 0x188c75d47d78cf2 0x286c59586ea8fbb 0x2c02375ce751092 0x6449586eb00c2) (w 0x1944a3853b0972 0x1bae7a989f68973 0x7740ef826d05f9 0x2cac33287c085fb)) (q (w 0xbf60c782fc8ccb 0x22dc0d082d110e9 0xb465958e11119a 0xb4417e84550a39) (w 0x249c3328197125a 0x211c4fc896d1486 0x251c27f86af1092 0x103c3758065021a)))) (q (q (q (w 0x1f5c00d84b880cb 0x31ec3ee88250c46 0x16dc2058637001e 0xb4627f831f015a) (w 0x24ac168807700c9 0x3c63d86eb0052 0x13fc3ee8637104a 0x1f5c207840b063e)) (q (w 0x6c05685b70c46 0x238200dc31f0cfe 0x221444f8ddd101a 0xb4619980659236) (w 0x19fc01f80e30abd 0x188c18f801b09fe 0x48c2ee401b8cc6 0x16bc056853313ee))) (q (q (w 0x259c340803f0036 0xaf200dc31f09fe 0x2b61d481bb0516 0x190a071c01903b9) (w 0x1cf436941bb840a 0x2c6445b42fd8dae 0x109c03f89a3032e 0x327461c8b510852)) (q (w 0x213c40d8903124e 0x24a435788471486 0x251c7de831f874a 0x1a1400d858908ab) (w 0x315c65c8c428973 0x1f640d38d050f5e 0x109c21484ef0582 0x12e625c892a8b6f))))) (q (q (q (q (w 0xf92311c01b1205 0xf9646788ab139e 0x1a8416682a915d9 0x1a1401142a989f6) (w 0x12e625c801b0c6f 0x336a331cdfb108d 0x109c1f2466585ae 0x12e21f2cfab119e)) (q (w 0x135443444b98d02 0x12e625c89948dd7 0xc320d2c1a50875 0x81e19b83bd040e) (w 0x10a415489a30a55 0x377c22f42a9884e 0x1f4c0f68e68861b 0x2b3c503852508e6))) (q (q (w 0x212442788211036 0x281c63843378d5e 0x213c423881b12da 0x16da22fc2cd0d6e) (w 0x21244f2896d0506 0x149c40d8a07108e 0x22dc357884f15f2 0x273c48d85970e3e)) (q (w 0x249c3028a3d0c06 0x3a14357884f1036 0x18e423080bc8a4b 0x24c76980b50162) (w 0xa246e082bd0662 0x249c30184190a4a 0x371c1268a2d063e 0x3a14357884f1036)))) (q (q (q (w 0x8cc01c803d128e 0xe9434086850036 0x84c61240b18c46 0x1ed465c8d9d0b8e) (w 0x2d62cb86ff12ba 0x2332058c0b11255 0x165c37f87cb066e 0x3a144e7823308aa)) (q (w 0x251c357884f1036 0x7f42a589271236 0x24a400d86850162 0x1bac0d640b18d02) (w 0x17bc379875f12ba 0x1f4c044808b0bda 0xda413f8b33055a 0x213c57c8849059a))) (w 0x18fc84712da 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8523309097),(2,1315105519970877477),(3,224854557343762),(8,38551831116641335500090862312303812633),(13,17114554581),(17,136904634491092),(18,1342130966160039973),(19,2804229396314603225116),(27,222656339492894),(35,4464580473188065361940),(38,71952436469305585431718450693019025430),(39,129758010237125),(41,9187451436740673716376),(43,15167840403),(44,572011034853228594),(45,1139547609621004501),(47,1144051209248342203),(50,11806925119055035826236),(52,1044962122311262374),(56,959373384130699413),(57,959373384130732181),(60,1121499123834806441),(61,864760955564523614),(71,873798943896707223),(76,129758144454851),(78,871613154393576503571688661013),(79,8634112164370051825758),(80,139653010489403),(84,4686035991409254162457),(85,7527140881267734954138),(86,1148518522038804630),(87,959382182505422999),(88,9408956493459459792961),(90,61146942235189020133445397185733083182),(94,1612415123858595938),(96,1139531116006826131),(100,3837386691974779183154),(102,1022439721631121555),(111,60453080139243292447654036),(112,873801142920011931),(113,70125113921492577663877273),(115,9298023804342151118911),(116,70729318639943150436868250),(122,1891580569482674205),(124,186922681475101),(127,67103463572345594095845531),(138,210015244001311),(141,11275329595),(144,125731753507048062728749078),(157,479133691420902080673191778141755505082393),(160,12986944728738600034329),(169,70729171052474814881349786),(174,75264155594624207359910034),(175,25570558046),(177,9408816864274932793496),(179,1387141674337361955),(183,1144050660432199899),(185,12765570287955625025562),(186,136904701575369),(187,67705454141014888466055223),(189,9371999958216128135272),(191,819753550150434983),(200,129208119836830),(205,25637666913),(207,31132717844412317951049746),(210,7261360160768113455343310830166034),(215,28186763326),(221,631420149132809441467375648930),(222,1896051181412081686),(225,70126220951332925597876386),(228,1058466323049767071),(230,14630772831),(231,89464347867014655371427876),(232,9187406393047214530718),(233,792319407653467451461401509913),(234,11364149218091417665596),(235,1121520017173291168),(236,138552223989949),(244,3800322046149255421993),(249,140203236253883),(254,1035948325047058552),(257,70728875746904060782616636),(259,6491148519160537985221788831162394),(262,1342132618984276011),(263,11806208975238511042597),(264,27717795967),(265,202317119488045),(266,140202430914719),(268,7121285486749557342374),(269,9335174021313602199704),(271,1400997),(272,8634080632029593223327),(280,11438125340071033815102),(284,210015244132399),(285,623989486508738620704255082561),(288,10201243669),(289,170436517363774),(293,846779546229661850),(295,1531307442364391506),(296,76775423666717570975252678),(299,113262651236535),(300,25637372031),(302,13020618931),(303,29017208394613598349262876),(308,231459412705342),(309,13825876126),(311,824257148703932567),(313,1144019870682701883),(321,15386372533259505950771),(326,6715299441656187068475),(328,1148544913271013569),(338,4685909879624370184217),(340,6937351643847034716759516097470503),(345,8560329705973794521246),(356,11806208974139200823337),(357,10330613566179022938132),(360,11806925119056445243544),(368,11806461178467314008105),(369,1693459025222631545),(382,139103925960890),(385,1535780805556273225),(386,9298212981919142183037),(390,70125962633868248935350408),(399,62642323737876201957222438412669607982),(414,1387159816480686109),(416,208915598368813),(417,1747605571018391611),(418,8191340772507981930670),(421,4611978786491987329069),(425,136903896236219),(426,27718041697),(430,11364059124102127386674),(431,75264118732656858480574616),(433,108211478896886719464267801),(441,1013431976244813977),(445,1765453939111059511),(446,129207516225731),(450,210015244181551),(451,210015244181535),(455,1544788004810915872),(458,64078676821784238590795835),(459,495234051016439081044112277569),(470,563000535318716436),(473,139103657533539),(476,113945095858345878061850687),(480,11806208971939909066784),(482,75264192600716638376313001),(484,140202430963871),(485,1121523865665151129),(486,1144052858850607199),(487,1121515067961516201),(493,58492968638809528051760968446519771160),(497,1121520016569147575),(498,562205957771616494171378519939003013718039),(500,11437553315291949621270),(507,70726772619921824313589820),(508,9335106467319795900602),(512,56494056013015842981386567069385064466),(515,9408825868726549455007),(516,631424684154186520116147323030),(520,1720480622986649694),(521,999919528095285400),(522,9372062987717371166783),(523,1049463522445557957),(525,139652943790238),(534,8523301092793580413097),(535,631415616472665148248179523758),(541,2804229396314603143186),(542,136903493492905),(543,8191340774157517914264),(544,1270064574820999191),(545,99135754459968184181399577),(547,136904298897592),(548,9335174018015067046034),(550,1008926177526521949),(551,616564264678144460515865600166),(552,136903493230745),(553,756688304644497432),(555,100065759141929),(556,105563317280823),(559,36573843430023511056801847),(562,65289669010055928265121957),(564,12101532540046328537096),(566,3800349064997367988247),(569,896368328770778159954463834154),(571,819723859779223644),(582,14130642861308592693298),(584,1396151622773956630),(585,1585320401457225797),(588,115460667695267),(591,124523344331401877609070660),(595,6936818042713255731354),(598,7010587004609114628248),(600,136903493427353),(602,1657384043480342607),(604,17114587355),(605,15938410262035792740422),(606,1121502422503514171),(607,1396221450084860056),(609,5608382191298199044134),(612,8560293671679284551816),(616,1765480878152605755),(619,12986944728738533318729),(621,1585336894333034573),(624,70428452410732486004719766),(628,1860092211704021144),(629,127007687368867),(633,216059739791394),(634,1950105369640615955),(638,210015244476495),(641,117112149917858),(644,119860996235427),(650,1387141674337247251),(653,14094319715),(655,304929891280367024284334471495803389280402),(676,74961665934849711573115017),(683,136904701313193),(684,1148544913270857902),(685,76170813002788939651555430),(706,29017651170518961221894172),(707,38387195081297627378499625),(721,9187518980837935972488),(723,14020534418896909189245),(725,38084705520614419095470110),(732,65289410719595254227607702),(733,139653010940122),(735,139653010940079),(747,1117015866312736860),(760,11437233557518980341782),(773,1612347497383510054),(774,113811936993429),(777,7527140881267735019690),(785,17114554452),(786,1693479915003781176),(790,109962438058089),(795,1148554808875712687),(798,138553499222109),(800,27505866598602031528951835),(801,1148521271623344298),(805,11806208971939237896224),(808,767580858404659458988239634470),(809,8670992136225057816730),(811,71032767728592055201939643),(817,113950556612557337128829026),(818,68727597662273),(824,16913375466),(825,136904768757913),(835,1121522766153580697),(836,83569393803297),(840,1765463286167887918),(841,1765463285496799278),(849,6715186853865331507259),(866,1121523865061171353),(872,4686036001305999712311),(874,139103993036971),(882,1720444882952659003),(887,3800475159739217780754),(888,213859441066002),(889,216058464321554),(890,216059135492124),(891,218257487577106),(892,220456510832658),(893,222655534088210),(894,220457182003228),(896,3948067147619131342889),(897,3088737),(898,3481897),(899,3514709),(900,3547457),(901,29319919527916864939679769),(902,3252489),(903,213310356422684),(904,2878034374362090684444),(905,217708402933788),(906,220457316237342),(907,222656205258780),(908,15827716289542089785363),(909,213860246470686),(910,140203504550046),(911,217708537167902),(912,126941195826498353548836900),(913,15495688404266763501638),(914,58337681405931764070031520),(915,27808430166957160193736724),(916,14905446649199556313122),(918,3252501),(920,136903694672025),(922,23576045938027306682605586),(923,3350807),(924,1612413472376422503),(925,229254751731747),(927,3514649),(928,3547417),(929,3186971),(930,869295345141883030),(933,233103042428978),(938,227055728476210),(940,3219749),(941,136904701575337),(944,3252519),(946,83419239239165634297397269),(947,3449129),(948,1711436584052072507),(949,3186987),(950,8302007725050905723032),(951,1346600480524247074),(952,114859537981652103437107245),(954,231453774987314),(955,235302065684530),(956,167680758104094),(958,999919527893885087),(959,3449141),(960,3121467),(962,3547445),(963,93694149362606511313272854),(965,3449143),(966,2941239),(968,3547447),(969,3383611),(970,3416379),(972,8670956121723435024536),(976,12886352043),(981,8634112169872106864802),(982,3383643),(984,940872212773681076105990701121),(985,1657447821597311080),(987,2679109),(989,139103993036956),(991,2810185),(993,3449161),(994,3481929),(995,3187019),(998,3514711),(999,3514715),(1000,3416411),(1001,229254751731762),(1007,3449173),(1008,3394583748519991328793),(1010,3615985221895981555737),(1012,3449175),(1014,15237433993832704917578),(1016,1139516821147672730),(1019,136902688039065),(1020,136903493345433),(1021,572008834085117993),(1023,436895897461678105),(1024,111230473428342529441235048),(1028,23576414872910430543773720),(1029,3514721),(1032,11437846116895210397755),(1033,1121523314298650777),(1034,486447590541107273),(1036,3449191),(1037,3481959),(1038,13245014476742516326422),(1040,3416427),(1044,29231214808626033813761762493379106538569716686866),(1048,3023201),(1049,4686036004053637849110),(1052,136901613240344),(1053,103915728519336),(1054,932350688801276086),(1055,208915598770235),(1056,123159933067357),(1057,15704498285),(1058,16643858473),(1061,70126220861262033367408786),(1062,65289853509026811628535944),(1066,28254322809),(1067,129206912049330),(1069,1058450378587398298),(1070,1657384043412987945),(1075,3137905),(1076,1657391188695064617),(1096,208915598639149),(1097,207266331320385),(1106,1144050657277575288),(1108,13422764137),(1111,4612100382582213328916),(1124,14094177265709348806750),(1146,126457260343401),(1163,130307833028797),(1186,112161730027669),(1187,16644882537),(1189,1035944470648791124),(1190,25233924199),(1191,8560329690579088072873),(1192,206716307038264),(1194,65288746528717261354745992),(1195,4464580494080531169330),(1196,164382223220766),(1197,4612231013362907709496),(1198,215509513912350),(1199,2877989338365145890834),(1201,208915598770241),(1202,210019204644991),(1204,139104127639708),(1205,66527634972745),(1206,3383607),(1207,158883859677202),(1208,2804202360970796040210),(1210,66527366463561),(1212,1531274456545771545),(1213,17114685598),(1214,140202632241327),(1216,7010605019007892521111),(1217,13020651699),(1218,139101912670395),(1219,1139541013624758459),(1221,14698569890),(1222,136352328237113),(1224,129208120131762),(1227,129207314702514),(1228,423388948212408345),(1229,93695551328666912121307177),(1230,11437260579666835947545),(1233,3800380596242677555223),(1234,1878054926186668087),(1235,140201558532283),(1237,16980222155),(1238,7010605019008228155546),(1240,1630362445917511722),(1242,127007687401635),(1243,1121523314097201315),(1244,140203236319390),(1245,8560329705973794463902),(1247,14130498728526183063577),(1248,136904298733721),(1250,1387177408666730532),(1251,9371810782839703584831),(1252,188023401308239),(1253,20871897150),(1254,210562785624134),(1255,1612345848116297807),(1256,136903694753975),(1257,210015244525659),(1258,136904768495799),(1259,1711436584387829820),(1260,3088753),(1261,544992736429490246),(1262,3383679),(1263,3137913),(1264,25301082174),(1265,544994935519707192),(1266,3416405),(1267,1697907642758479940),(1268,9187518984687434784937),(1269,27808430166954960767713305),(1270,25703686200),(1271,139101912703165),(1272,27918278712),(1273,64383048409762013009870898),(1274,4464526443738177142804),(1275,122060489269402),(1276,3416445),(1277,3121529),(1278,207266331197500),(1279,27717001310),(1280,855786745484386458),(1281,136904701386921),(1283,196819561537603),(1284,186922681532441),(1285,869297544769233046),(1287,15504007314),(1288,102770796199776928974577734),(1289,3449209),(1290,1121523865665069209),(1291,972894631594926281),(1292,572023680042254392),(1293,3416373),(1294,210015244525647),(1295,37222684203469734474816235675532574770),(1296,12987070831177568575520),(1297,616563659809352239834249511062),(1298,572010485298987081),(1299,210015244525630),(1300,1148521271623344282),(1301,1657384043480096815),(1303,481941791286378569),(1304,1558298803558899738),(1306,1585320401457192992),(1307,1414199006632304666),(1308,6973698017312745242760),(1309,225324432140012057319794999319),(1310,1612345848116297801),(1312,112163139592379),(1313,3383639),(1314,1072120154173885306020161028156),(1315,1720444882952658999),(1316,1720444883153985591),(1317,140203236114590),(1318,1121520016971964612),(1319,828762948695810071),(1320,210015244263479),(1321,4464580486933705687060),(1322,1720444883153936439),(1323,4464580490782197710904),(1324,1585320401323122720),(1325,69827109388350),(1326,28253823080),(1327,25703686248),(1329,206716306726967),(1330,25233924161),(1331,140202632290487),(1332,84627500849882925092773908),(1333,8744603470484557111450),(1334,1148547112294138043),(1335,13423149161),(1336,14130777970944869097497),(1337,77077581330120440196440217),(1338,70126220762173494508462216),(1339,14228742341),(1340,264946674236744959268122492955),(1341,1121523865664954521),(1342,208915598639169),(1343,1540287703718445129),(1344,186923151433753),(1345,25233924121),(1346,1387175210046152740),(1347,1441187618846335008),(1348,1387141124581466137),(1349,1540276157235519513),(1350,4685936899572464279593),(1351,1720498216380653640),(1352,1139547609620979898),(1353,1396151622572630041),(1354,1657384043480358985),(1355,139103993036973),(1356,25636626529),(1357,544968544019054612),(1358,1044962120432017571),(1359,186923151433748),(1360,9187302805307043135638),(1361,1121515067961319577),(1362,52178243255081260601996605983754985491),(1363,11437553318590417354777),(1364,1657447821597802604),(1365,1585320401255964752),(1366,186923151433796),(1367,1657384043480096809),(1369,1540282755110592537),(1370,68312352435422232300568732),(1371,544992735221301270),(1372,2810167),(1373,206716306726937),(1374,139653681889471),(1375,3137847),(1376,38386863053415099488682022),(1377,1585320401457348681),(1378,13208337187768711438377),(1379,11363577185613335789593),(1380,544988887534764105),(1381,1148547112294269115),(1382,12765845008632473411666),(1383,1612347497450889286),(1384,4612122919274464018491),(1385,4612122919274463854624),(1386,25569517662),(1387,572025879401316444),(1388,572016533284069449),(1389,16980467899),(1390,2892119),(1391,208915598639163),(1392,9187347847901326213280),(1393,1540282755714572313),(1394,1697925786243924028),(1395,563008783870558250),(1397,1540287702913064982),(1398,767553957074780194301421215794),(1400,572013783833788489),(1401,12986944728738600329247),(1402,4464580486933705687069),(1403,105565599031351),(1404,3481969),(1405,188029843783762),(1407,25301082206),(1410,3837386691975584563270),(1411,25233924169),(1412,124258908389563),(1413,986399381552259228),(1414,136903493492920),(1416,4612100385331395092502),(1417,23019380830),(1418,124258908332215),(1419,7464184254991315235153731884662812),(1421,15532581899011654688793),(1422,65288783480752204265234568),(1423,9408681751339450286230),(1424,1387141674538827812),(1425,8302034751047723458720),(1426,1008898682554998880),(1427,128656686538949),(1429,12483739699),(1430,140202632396983),(1431,864795044787658908),(1432,1148531167630713006),(1433,93694149362606511313272870),(1434,2804229396314603282450),(1436,869295345343127705),(1439,1540282755110805583),(1440,1121515067961434281),(1441,544992733543456804),(1442,128654404575394),(1443,1139522318839939227),(1445,27203266064684668397215762),(1446,15906717853),(1447,1040435979809480854),(1448,1612347497450889254),(1449,1720480622986649659),(1450,11585127268431583174682),(1451,8523251547150365376681),(1452,563009334029287504),(1455,123156108107928),(1456,119860995194963),(1459,1058450378654703779),(1460,1612345848115945507),(1462,1711436585126076507),(1464,572016533284044848),(1465,855787295844130979),(1466,136902687924377),(1467,9408681751889541669027),(1468,869298094726373530),(1469,1540282753298620441),(1470,16980123835),(1472,1387175208435343380),(1473,208915598762044),(1474,188022797328454),(1475,188025011920966),(1476,210015244214319),(1477,1720444883153936415),(1478,208915598639133),(1479,208915598680093),(1481,1612417324895764584),(1484,869299194036461723),(1485,69827109331000),(1486,65289410679062857581273236),(1487,11843088951487737774122),(1488,563016481123303480),(1489,563016481123041336),(1493,11806353092076257107993),(1495,1414199006632304682),(1496,126458804101314),(1497,122607761555607),(1498,1017911384065999011),(1499,1540282754305286169),(1500,3579033167161190498332),(1501,96718677547955176495046704),(1502,11437260581316170539046),(1503,139653010899039),(1504,105565599555647),(1505,544986138151419923),(1506,105564391546937),(1507,16980467868),(1508,188022797328406),(1509,69827109306424),(1510,11275280441),(1511,70125556787483129102762137),(1512,1540357530625753161),(1513,959382182505455771),(1514,38386272807148185243189276),(1515,15034171487),(1516,1008926177526276180),(1517,1657381842846081065),(1518,3763473600595984924690),(1519,1540357530626621534),(1520,22971951954095916701679640),(1521,2072685),(1522,15347970323293260890137),(1523,1135037411111706780),(1525,16980467905),(1526,12544231877068844572743),(1527,136903694753945),(1528,75264192569183745544298681),(1529,1270046982970499095),(1530,155585324793874),(1531,229254751731771),(1532,8560329705973391835302),(1533,136903694819497),(1535,10403119253),(1536,1441187619047694377),(1537,3137857),(1538,4685909879624370192409),(1540,3800466180031243788361),(1541,111229809489688655085518952),(1542,1612347497383387177),(1543,11806353092076122742809),(1544,49187399129987718734583328971937882120),(1545,1387144422713827369),(1546,1387141124581597225),(1547,12684951717),(1548,986403780672577693),(1550,1878054926790713394),(1551,1878059874593038386),(1552,1531277205727518745),(1553,1387175209643384873),(1555,1540285504695189571),(1556,128657827389637),(1557,12885893177),(1558,25637412991),(1559,2804103279580172009500),(1560,11363577191111296696349),(1561,1387155418434175005),(1562,3615931167705068355609),(1563,11806353092076055756831),(1564,188022797279254),(1565,139101442908347),(1566,1139462388475944985),(1567,58487999441028388103494615459036364824),(1568,136904701452441),(1570,1878059875398467634),(1571,16980156603),(1574,10330856755609085313032),(1575,25636626511),(1576,842274297670394025),(1577,186923151433747),(1578,170980635459634),(1579,3800349060048760324114),(1580,1585320401457225760),(1581,155585995964444),(1582,983018086744087238368238649385),(1583,188022796804115),(1584,2804202359321729925138),(1585,6247170344760175767050931683950610),(1586,120410617757855),(1588,1008928924963709084),(1589,120410819125402),(1590,188022796754963),(1591,136903493353625),(1593,104575662488404121520398365),(1595,15772475550),(1596,129206710657187),(1597,129206710624419),(1598,1058461374173601938),(1599,1657383493724381257),(1600,93696436758871651297673241),(1601,1040456322787778709),(1602,1585320401457192989),(1603,11806488217657465593881),(1604,6652887866916313291424590444331016),(1605,4612231011161266937911),(1606,124259512279187),(1608,4612231007314318417976),(1609,1053954476615459010),(1610,1441221704109482025),(1611,4612127424522889084987),(1612,2892123),(1613,12027736557651680100423),(1614,188022797279302),(1615,1585377026507522140),(1616,16913375389),(1617,164382088986652),(1618,1711436584387829819),(1619,1121515067961442473),(1620,188022797148227),(1621,1144037464950333535),(1622,11363577188362114899993),(1623,140202632290491),(1624,4685752250888230420500),(1625,120411020501140),(1626,117112082825237),(1627,188022797180995),(1628,111233129363133340255297602),(1630,959382182505439384),(1631,13624737989),(1632,25502392365),(1634,1747605571018432571),(1635,1062978718233223331),(1636,13209409045030117294153),(1637,29319919527918515348054041),(1638,11363577188362114859033),(1640,136904768561305),(1641,12654718649889257062408),(1642,136903694557337),(1643,1004406083547381919),(1647,196819762864201),(1649,1585320401323122761),(1650,140202833830078),(1651,102770500966292360578662429),(1652,186922681638989),(1655,544989436686303282),(1656,140202833617055),(1657,1540282755110592543),(1659,1396185707835744294),(1660,1711436585125978189),(1661,120410819035284),(1662,544980639586648086),(1663,4612172440176251256852),(1664,4685887375921427963929),(1665,1121523315305283753),(1666,170428664832031),(1667,579413671530262612657850040474),(1668,1144019871287656606),(1669,229256563753025),(1670,8670825501388973662362),(1671,1711436584387780667),(1672,1396151622572630038),(1673,96725429056287803458338861),(1674,13577272065942689947689),(1675,1531292598890307604),(1676,1711436583985127484),(1678,11806208974138999431207),(1679,68009198652322638539915417),(1681,563009334029066281),(1682,8191340772507377950882),(1683,197367840686102),(1684,105565935509676),(1686,218259971137554),(1687,1878054926387994679),(1688,1531292599292960836),(1689,188022998654998),(1690,210015244476478),(1691,7707630123939681408462028938928172),(1693,188025011920918),(1694,126455112851618),(1695,188022998655046),(1696,25636626523),(1697,10403119255),(1698,136904701649097),(1700,7121298996997744017558),(1702,1040437629345521833),(1703,188021991923734),(1704,9335065933273680584890),(1705,1720444882952658975),(1706,210015244263455),(1708,210563054059575),(1709,544992736093814834),(1711,2878034384807786692636),(1715,436900846606229533),(1717,6288170956947120013103123057229862),(1719,130307833028780),(1721,136904768413865),(1722,55617340003330373889319048),(1723,70126220726137000102748296),(1724,29621708125840470060711961),(1725,124808261599429),(1728,24093122657),(1729,255045571884759093871313739806),(1730,9298194960917522522197),(1731,14020507397294648033377),(1732,1711436585125814331),(1733,27717001295),(1734,8523265061247782371497),(1736,563016478237327405),(1739,103371643899063402742136914),(1740,208915598581789),(1741,1711436583582310429),(1743,14094852773211955413023),(1744,1540300898462031945),(1745,13909408017268712341533),(1746,68310876623829394643009699),(1747,1387155418501275673),(1749,107212853936277),(1751,9408708772937214533798),(1752,1396146674501730326),(1753,855785096552456355),(1754,8707912661915106189522),(1756,563009331009093652),(1758,1414166021283471386),(1759,89620667891861),(1760,1148520721666203814),(1761,14094969866802938118191),(1762,123156577640507),(1763,13825794206),(1765,574474002033287802400930152614),(1767,128658297176255),(1768,122609372291223),(1769,255045270243739620958341095474),(1771,1135012671898615957),(1773,3948071662765442908210),(1774,12886278193),(1775,15034097867),(1776,102265051635863),(1777,4612172461069388365874),(1779,68311909709049317496742046),(1782,123710025195694),(1783,4685914399168258359346),(1784,572025879401078843),(1785,8302034751047656374472),(1786,11437553315291882373142),(1787,1878129702909657138),(1790,1657384043480358991),(1791,1827007),(1792,864779649745617045),(1794,8301994215352340856980),(1796,563016478237351991),(1797,75264155603631956639121576),(1798,1445724207110955067),(1799,572023679236948024),(1801,7600914342914796273814),(1804,1387144423384752147),(1805,12684927138),(1806,58337681405931763935813792),(1807,4464575990480903872571),(1810,8634062631925674344597),(1811,3984978662262909427791),(1813,1148541613863608494),(1814,136904701452472),(1815,1121513418693992617),(1816,186923486978077),(1817,487301631484059932586579860380762268467218),(1818,8670969634171584471212),(1819,8523224525002509721750),(1820,869297544701878422),(1821,441404446233641010),(1822,17114652830),(1823,1878069771338784859),(1826,161083554103324),(1828,4706091024656767464244714648445094),(1829,8302007723952199762080),(1831,8523265057399156056214),(1832,113262516986039),(1833,9408663729243554046105),(1834,1148531167496429742),(1836,4612172442925231693850),(1838,6287846589754242737875686651215903),(1841,842270998262964375),(1842,29017651170518961557438492),(1843,1693459024282853480),(1845,4612172464366111121449),(1846,1747465381138309164),(1851,139104060276923),(1852,123159530414173),(1853,127007687327907),(1854,25569468519),(1855,986394983572717723),(1856,15033426015),(1857,17047486559),(1858,15705358435),(1859,9371999958208074203174),(1860,8634089656822443270298),(1861,196828286730440),(1862,1144042963649429704),(1863,208924122628288),(1864,579425459442506117074419171412),(1865,1148538315395907738),(1867,120410080796831),(1868,1630362445917511754),(1869,105565599539261),(1870,1878139598783643834),(1872,139653010636968),(1873,563016481123082296),(1875,14020669548878781431934),(1877,12483625087),(1878,16913350765),(1879,1657430227263783016),(1880,17047175336),(1883,12885925949),(1886,208922913775676),(1888,886435798775290912924251258976),(1891,1148538315395907746),(1892,986399382089195682),(1898,210573390069952),(1899,986394983841153183),(1901,12214804537),(1902,106663500767381),(1903,1144014369366941753),(1905,1058467972921122978),(1906,75263934305761713915961535),(1907,140202632396993),(1909,63475763668198435427893396),(1911,140203504689335),(1912,140203504943297),(1913,1414199006430838810),(1915,13209003792540433449084),(1916,1144030866068275284),(1918,1053942376752324662),(1921,8707921672961711890605),(1922,208920095203420),(1924,140203504689339),(1926,105565600006207),(1928,17047535775),(1929,1008889885857603607),(1930,15705358495),(1931,102266796236863),(1933,7785381783651690504342),(1934,123157785935999),(1935,122608030015637),(1936,11585375003244795224090),(1939,8080619770170916159637),(1940,7859231816388424515733),(1941,1531277205324840989),(1942,7084387493899240202298),(1944,1711436584052170821),(1947,113262651236539),(1948,7084387493899106459752),(1950,210023768080566),(1953,227066198311094),(1955,1058459174680486046),(1956,103371643980144688172253238),(1959,1490995),(1960,864793391425626170),(1962,6369414459848786694579663816376346),(1963,792345705295389363892958953532),(1967,52177918696913520918137652931048202258),(1970,1523763),(1971,136902688039081),(1973,1008908579635978298),(1975,139652204838995),(1978,106663500800151),(1980,1657393389530578992),(1982,96717496956335008839499805),(1983,7379562422875380580415),(1984,7010587004609114611861),(1985,229260389007442),(1987,927842140230459543),(1988,64080152534292386418294848),(1989,105561639608375),(1990,6715159835566370603064),(1993,8523251547150365376687),(1997,123157785346099),(1998,105565331120191),(2001,208915598762049),(2002,1878060425422848042),(2003,116560447037494),(2004,1053962723623387284),(2005,227055728476219),(2006,846779545692692634),(2008,71032730672951778725888163),(2009,1396182409099534358),(2010,6247222342775482003480179743375388),(2011,16980467915),(2012,756661366609633335),(2013,1612347497450889295),(2016,77078356106902678462488762),(2019,1787985683558973458),(2020,3948071662765442932786),(2022,188572821504050),(2023,136904298651801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2304538 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d219bc4b912f9 0x237c4658a67134a 0x22e413f8df6874b 0x115647188cf14ce) (w 0x23842958a6707c9 0x25ac5678a07016a 0x12e41d28455139e 0x213c40d8af90466)) (q (w 0x1abc4238a431092 0x3a14277801b03fa 0xe961cd86ec8467 0x1a0425c823311ca) (w 0x188c19b89470162 0x165c67940b18d0a 0x33f415386068467 0x24b473c8664854f))) (q (q (w 0x23821f2c01b11c2 0x198c4a64455859a 0x116a230c93b0bce 0x29dc6ef830d0a92) (w 0x6c31b80b0861b 0xf047188bb88163 0x279440587090ba6 0xb1c424885110a6)) (q (w 0x1fc7d943c18d5e 0x4dc2e481350772 0x211c45b896d0782 0x238449586af0bae) (w 0xee648d810d1206 0xee41e0c8a91255 0x12e405883448773 0x107c39143458d06)))) (q (q (q (w 0x23cc26e8b170b26 0x842bd83b888b7 0x284c57c891b08b6 0x238408686af109e) (w 0x186430d892b1206 0x119c243817d0912 0x39407485610662 0x1a9400d80b1007e)) (q (w 0xd1428284310d52 0x2ee21dcc4b90d06 0x227c170886906e2 0x22dc3308f2b11c2) (w 0x2be4384891b0c92 0x213c42989e51042 0x24a449586af1092 0x186c3198903090f))) (q (q (w 0x149e422889e8a4b 0x14940718903090e 0x5f4199835b0a3e 0x9c423381e302f2) (w 0x101c2b083310656 0x292c08680e501d2 0x13b425c801b0162 0xd1428385050d52)) (q (w 0x6d403440e38772 0x2c452543458bee 0x38e07183a70773 0x116a203c14510f9) (w 0x279457c891b1e56 0x1adc424884f1426 0x24ac1e0890311c2 0x106467e892a88b7))))) (q (q (q (q (w 0x119c22d8633061a 0x24427682bf05fe 0x157c2448dc100fe 0x26140be8b4f0ac2) (w 0x394514833102a6 0xa24341803f021a 0x6c05880e30746 0x34bc45a40e38972)) (q (w 0x2d2c18a430d9196 0x2240f581a30bda 0xab4155831f19de 0x3c342778ce704fe) (w 0x1c2446688b71236 0x214c4f2879512da 0x152c3598849108e 0xb3445b41a38bfe))) (q (q (w 0x240c49488e10346 0x32720d1c01b01c6 0x68c49543158b26 0x1bc40448d4e8347) (w 0x2346a7431f8e36 0x1bdc379871f0e66 0xa642f685ef00ce 0x9e419a87ff1f56)) (q (w 0x290c4248a1b09de 0x246c1b586b3108e 0x6e4729445b8542 0x43422d8928890f) (w 0xd74243889e88b7 0x286c13c83351802 0x1acc42987091092 0xfc466890308b6)))) (q (q (q (w 0x68c07180b10d06 0x38e47082d70036 0xdac0f58b9f1801 0x24aa0d1c33504f2) (w 0x1a0c59840e381c6 0x12e4071845b8dda 0x9dc67740e38162 0x1a546748d5e890f)) (q (w 0x2c4345451f8d2e 0x6a405a82a88a4b 0x22dc5a88a07159e 0x2be448d892712d6) (w 0x290c4b6884f1036 0x149425786af108e 0x38c470801b1206 0x1a5a154c0e3128e))) (q (q (w 0xc32130c2610cc2 0x30e2186c91d0bce 0x25ac0d489a3016a 0x206c4e78a0716a2) (w 0x2be42f388471486 0xc5205ac6af109e 0xaa449443158852 0x38c406c84f48553)) (q (w 0xaa6154892a81b3 0xaf41df833316e5 0x30e403f811d1d8e 0xa241d18597027a) (w 0x214c38488471486 0x1d0c06c411d8d66 0x147c32f8e330e1e 0x21244f288531c62)))))) (q (q (q (q (q (w 0x179c57c8261140e 0x18744a6884f1036 0xafc03f8623023a 0x2d440cb8dc1057a) (w 0x131c14483010a96 0x213c40d868b095e 0x246c493861d129a 0x38c15480b10746)) (q (w 0x6aa06cc8e11252 0x7ac183830905c2 0x1c3af87cb08e6 0x2d44503811d8de6) (w 0x206c3848287050a 0x213c42987d31042 0x13bc35785e71092 0x2404465891f11be))) (q (q (w 0xa1408e41eb8c3a 0x281c4668755050e 0x187427785e716a2 0x213c40d8821108e) (w 0x253442488530e12 0x24a42a582a1095e 0x249c058868b0c46 0x47615480e301b2)) (q (w 0x3e2457a85770e1d 0x1ed42398cb903ca 0x1bdc00386f10f92 0x281c3aa8287050a) (w 0x239446185e712d6 0x208457c881b023a 0x2534424884f108e 0x12bc0f5862309de)))) (q (q (q (w 0x152c493861d0d16 0xaa4150801b0162 0x1e49580e301b2 0x22da06cc30d1201) (w 0x212406c8903016a 0x7f449389290d5e 0x1c5338947195e 0x1e00d80e30972)) (q (w 0xf9205ac7b10d29 0xe8c37640d9800e 0x476003892c81c7 0xc4a06cc0d91255) (w 0x2242f841e581ae 0x1c4c38786f7063e 0xa16163848683d7 0x3ab448d857908ed))) (q (q (w 0x1e08e8623000e 0x36400384b914cd 0x36625c86ec800f 0x24aa08ec4611269) (w 0x269c5368007800e 0x81a143c0070cfe 0x1be40f5874901ae 0x81e13f82ad0112)) (q (w 0x211c521831508bd 0x249c48d88cd0d5e 0xa1c31188b711c2 0x3b9c0038679128e) (w 0x395406c42878972 0x19fc14380b101b3 0x39b41a14007800e 0x1c49542878682))))) (q (q (q (q (w 0xaa63ca8dbc800f 0x46442801111c1 0x1b4c36b89171d2d 0x1c1dc802285c3) (w 0x2c421743078036 0xeac1e4801b06a6 0x12e400386ed060e 0x19e417086ec8163)) (q (w 0x6c00380230972 0xe5c40042e1860e 0x23847568e9d105a 0x15e444e430994de) (w 0xc22186c801155e 0x2c4282850702ba 0xc1c1a983c90076 0x6c003802305c2))) (q (q (w 0x20b4537830c8613 0x141c74e890302ba 0xec184855f0a0a 0x8c75688e10256) (w 0xc1c1e484b90dda 0x6c003835305c2 0x23340088a1e82bb 0x5d44db8b2b0896)) (q (w 0xafc4708c411236 0x46481862f0d7a 0x1c2446681d31109 0x4411d85a710ca) (w 0xafc4708c411236 0x262c31e862f0d7a 0xd9c1d5815d0162 0xd4c01184b90dda)))) (q (q (q (w 0xc1c1e482e10036 0x1c0118679000e 0x11545d140078036 0x22dc756892d1d36) (w 0x206c7dd87b08023 0x212442789e313f2 0x197416686b112d6 0x22c448288db1296)) (q (w 0x3972058c90b120e 0x17a42f581eb0066 0x1ec2019c4ef19de 0x18744618695139e) (w 0x311466f827f0cba 0x2be442489f90bce 0x5764a6884f1036 0x5744688e0911c9))) (q (q (w 0x39f46c4415d89de 0x57445688ab1dfa 0x476058811d0ab6 0x231c458894b1915) (w 0x16bc3428fc082bb 0xf459641d3800e 0x24d400d84608477 0xcdc0e9893f0476)) (q (w 0x74e00385af0d0a 0x6c19b83a50239 0x171434281d30d8e 0xcdc0fe80070b5e) (w 0x16bc11d86850036 0x94c376411d800e 0x3a220e9c0070b5e 0x1bb40958e971356))))))) (q (q (q (q (q (q (w 0x292a0fec0070b5e 0x1b5a11dc1fd023a 0x1bb42638e930632 0x47401f80070b5e) (w 0x16bc11d8fc103fa 0x2d20fec92d000e 0x212442789f915f2 0x22e430e896b129a)) (q (w 0x109c15340b58cba 0x1c4c01982830d3e 0xce4fc8d9b09de 0x2d211dc66719f1) (w 0x38c44986b3059a 0x8542ac803f095e 0x2d600385c50b5e 0x253442482771889))) (q (q (w 0x2c447188ad09de 0x6c05a8caf0d8e 0x1c2d780e30b8a 0x2c608e81fd0ab2) (w 0x27e4166823b0065 0x25b4427881b1092 0x187453188471486 0x2c605889288067)) (q (w 0x2c471586c70021 0x364003811d03fa 0x3fc2ef4011823a 0xec00385af1d26) (w 0x2c400884c1098e 0x18041bd82b08023 0x46008892a8163 0xce1668d910065)))) (q (q (q (w 0x81c24d849d14ad 0x32742d584b5140e 0x69c045808918ae 0x339c6b582ad0352) (w 0x206c4b68a430e12 0x214c4f2879515f2 0x9fc424884f108e 0x13bc4a68369059a)) (q (w 0x23a448588d50c3a 0x3ce205ac8bf126a 0x20a207fc8cf0c3a 0xc3c188816d0092) (w 0xd2c59987871b46 0x1e5407f833906d2 0x1c24423896d1092 0x3fe16686b310a6))) (q (q (w 0x3fc13f8033119d 0x353c058403382ba 0x1bc40448ab7009a 0xa1c11d85e90bd6) (w 0x1f4c4b68a430682 0x2124423885313f2 0x13bc13f861d129a 0xcc46188db11c6)) (q (w 0x171436e80b5116e 0x3edc74b40338c7e 0x16bc0e986ed007e 0x1a0406c404d800e) (w 0xcc3408e2a8163 0x19e4565804d0162 0x442a5801b000e 0x8a411783d68067))))) (q (q (q (q (w 0x4433f8032809b 0xfe449640119256 0x6c01183530cf2 0xce00380110b5e) (w 0x6c058c3531199 0x20b475740b58022 0x186c3188ead1d3a 0x19e41a985af07f2)) (q (w 0x6c00380110046 0x3fe735889e81b3 0x8c6728685085d 0x1c00d801106a6) (w 0x29bc07f88e0823b 0x141c35d853f1096 0xfe4756811d0a0a 0xcc05a86830cf2))) (q (q (w 0x6c1a985af0046 0xce06c80070022 0x6c01186830521 0x2cb401940b58022) (w 0x16bc00d80230d06 0x1e05a8011000e 0x21544364011925e 0x1c497801b8dbe)) (q (w 0x2a9a019c92b0b12 0x109429440b59396 0x1bcc01b84f90b26 0x3660d6875f0ec6) (w 0x140a07fc61f06c5 0x13342f0411d8a02 0x12a42f1415d8982 0x113449641d38da6)))) (q (q (q (w 0x240c55b892a83fb 0x5be003816e840f 0x8562de80070b81 0xa0e35386a907f5) (w 0x7840ef826d0325 0xa9e09882148523 0x17cc158c6310789 0xc1e1a48cb085c3)) (q (w 0x246a184c5ef0fa5 0xc3648189110ace 0x257a0a0c56d0281 0x34ca18ac41d0842) (w 0xa3c253431f810e 0x22d41ba8490866f 0x3cb4370433991be 0x6f4436434196a6))) (q (q (w 0xcaa0deca4706ea 0x33fa1a1ca011bae 0x36ba1b1cdb91ea2 0x1084304437b836e) (w 0x15c446d43978342 0x13bc5b043a591d2 0x22cc1ba88dc8773 0xf1637086df0b3e)) (q (w 0x3cb21e4cd171259 0x3422139c9c704e6 0xf9619783290256 0xee21fcc65b0d95) (w 0x10767b783fb800e 0x1e2c3f48b7b154d 0x1654524842190da 0xf342108a46884b)))))) (q (q (q (q (q (w 0x223447488bf1286 0x10be18f88848843 0x24bc225c0071221 0x115629a8cb2889b) (w 0x2bc222fcd811479 0x187c22f85950d3a 0x11864fe86b088bf 0x1aba1e7c53f079d)) (q (w 0x2bfc4a6447395ca 0x121e7068bba88ef 0x126e37b85eb0fa5 0x1f4a253c9a30c11) (w 0x213225cc4f90bda 0x8bc36944f589ca 0x55406245038dae 0x9dc183415580ea))) (q (q (w 0x36c2183c3750582 0xe6415d451f9572 0x13dc2cf8af08a4b 0x34ec2cf8b128a93) (w 0x21415481208ab3 0x34409c836d0b42 0x108c2538aea810b 0x4864e4861d09ee)) (q (w 0xaa62b384f113d5 0x1a7c13e819f0c09 0x156e249850e894f 0x14422bdc58f0dc9) (w 0x12ac4a243038606 0x23f22c9c5190a3a 0x165e49e8937102a 0x169e41e84cd0dd9)))) (q (q (q (w 0xa36470828d1199 0x16ae19a835d1205 0x10743aa877b11c2 0x16de2cf8b048b5f) (w 0x3222deccf112f5 0x15ac5ac40c989ee 0x18c408d45c189ba 0x17261d58a4a8b8f)) (q (w 0xf7c28945d38752 0x23721efc6f309e6 0x34d2279c8eb000e 0x378a289c59f139a) (w 0x14dc28e45d789e2 0x181e55c8d3a8bc3 0xf52311c7e90a51 0x15042dc463793de))) (q (q (w 0x3742b145b982b2 0x18f6255852081bb 0x144e48884f70a25 0x1a32331cf43108d) (w 0xf04357469580d2 0x1bae1c883288d3b 0x1a6237cc5711221 0x156444046ff9062)) (q (w 0x377434d4723911e 0x1cf62f48c1c8e67 0x30e23b1c2011f59 0x9dc563478799a6) (w 0x34045be8d848f63 0x1ed601189051226 0x172a3e0c58f15ad 0x142473d47c99062))))) (q (q (q (q (w 0x1b5466b4509851e 0x1f2e61e88848dab 0x1f5e456899910f5 0xec23ecc9991109) (w 0x1f7619783290256 0x1fce438880b193d 0x349a3fecd070655 0x22dc2118cdf010e)) (q (w 0x23cc49388851252 0x20064a78e368fff 0x203601d803d075d 0x343240ac0750a39) (w 0xb9c505481f873e 0x20a66ac8a46904b 0x20ae35284c70cb1 0x20f643589f912c5))) (q (q (w 0x211613f8c551779 0x1a3654e84cb0d19 0x212e00685f717f1 0x190242ac5b5007d) (w 0x133410a48658cce 0x1bb4449cf151103 0x18ae3158d149153 0x236242ac5b310a9)) (q (w 0x162c6044407880e 0x7b60f686409157 0x522320c5b3007d 0x20c431548b38136) (w 0x15042f1462b99c6 0x16cc13548b982b2 0x1902135ca6719e2 0x28d2320ca6719e2)))) (q (q (q (w 0x37ca381cb070e06 0x37c2a348bf8056 0x1ed63da888681bf 0x16be46682790b5d) (w 0x283a461c8550dd9 0x13c448140cd819a 0x232e27b8910918f 0xda4422428d851a)) (q (w 0x14d410d86be919f 0x1d2e57c874a8437 0x241c48287011161 0x25e443d48b19132) (w 0x300443a48d191b6 0x22fc0ad48d39756 0xb5444a48bf8bba 0x114c43d48f985b2))) (q (q (w 0x1a94158445391f2 0x4942ee42b18d52 0x15407548bf917e 0x934321833106b6) (w 0x133478a868b1c26 0x15614483a301c6 0x2aca345cb750d0d 0x1bb247cc5d115ba)) (q (w 0xbe42ab41f383e6 0x2614060844891fb 0xd4c02d86d70a7a 0x10fe2c4843e8183) (w 0xd82224c0c11521 0x3a8248bc1090456 0x8bc36b492180be 0x249636984a50cea)))))))) (q (q (q (q (q (q (q (w 0x1124003805f05f9 0x35445da8dec9267 0x1aac282800f1d42 0x2d3436b8b0b182e) (w 0x283c49986d31406 0x8c003805f124a 0x1e5c79045058892 0x9a43cb49258eea)) (q (w 0x24947d3837f16aa 0x9a417582b884d3 0x9a2307c5e50c1e 0x9a62f2860f13aa) (w 0x138617584e113a9 0x138459582691199 0x32c6f086ab125e 0x27bc4d585631616))) (q (q (w 0x1b4c5a686d70666 0x1124011800700be 0x9a649985050a0e 0x2482270c2ef1a05) (w 0x8c47e80070892 0xbf2282c44904d2 0x14142a186bf05ee 0x1124003805f04d2)) (q (w 0x1416501802284d3 0x24bc4708df11199 0x1c02f892d0a0f 0x17e28282691d5a) (w 0x168c53a82250325 0x14f417c8d028a0b 0x24867128a4c8c1f 0x2afc6d8492588aa)))) (q (q (q (w 0x237c0438a991267 0x24bc13b84c310f6 0x130e45b80070a6a 0x116443b82d51159) (w 0x65c0dc84c310ef 0x130e3ad805f0c1e 0x141631882ef0a09 0x2cac1b1806119f5)) (q (w 0x1a543538d7b0fba 0x21dc0168267044e 0x1e8475680070842 0x89c1238270844f) (w 0x16fc6bd8412844f 0x1dc67d4267800e 0x2fe430c800b07de 0x99c3ee850680ef))) (q (q (w 0xb401480770d4e 0x77410f8e1b0326 0x212c00e8ead044e 0x212c28280070842) (w 0x14d431882690986 0x183c3ad8539003a 0x212c148407780be 0x1b7c04389328327)) (q (w 0x221474088b7058a 0x65c003892f0a6a 0x7403b82f50326 0x17c3ad85390c1e) (w 0xbd40c981b90c62 0x14e400e863100ee 0x1de02f860f0eb6 0x64e02f85350d81))))) (q (q (q (q (w 0x3a320eec8330021 0x14e4361421f800e 0x17c03b8193043e 0x21c0ee88e08327) (w 0x221417a8ead0842 0x64c17788b705f2 0xbe44928269000e 0x23ca0c9c05f0326)) (q (w 0x246c756859715b2 0x13c0038269149a 0x19c40c9861b0c6a 0x17e03b805f04d2) (w 0x18ea0c9c1430ba1 0x4cc4dd41dd80be 0x16d42d98dc6843f 0x89e6e083a30dda))) (q (q (w 0x139a133c56b0f81 0x9c62ee85e30b66 0x1aca17cc6a10a21 0x31f21b1c4ef13ce) (w 0x1a0442a4421991a 0x3c24283c6ed0987 0x29fc043887c8b2f 0x16fe6cb8f490a56)) (q (w 0x237a02bc0570129 0x236204ac89d1a46 0x250a3adca95155e 0x187c66440e781ce) (w 0x16840458c388f43 0x1f062b785108b43 0x1902419c01912a9 0x159c57948ad8d02)))) (q (q (q (w 0x21d46008878924b 0xe9446e487990f6 0x73e16f81ce874b 0x3aa049c0090125) (w 0x2c07540098012 0x106020800e8017 0x3a028c051001d 0x2fac134400f80ba)) (q (w 0x3ae216825c80bb 0x349216fc289103d 0x384074442d9316 0x207e13f8c8081d3) (w 0x11ca0b7c1dd02dd 0x1ab434e41dd8af2 0xc16363830488e7 0x31722dbc5e70b6d))) (q (q (w 0xed42d5469d8d3e 0x15600380548b57 0x248a1fbc63f07ed 0x47435548dd89ba) (w 0x1f9627b87e49267 0x216428886cf1215 0x10e428746cf8fb6 0x20fc3c08bae8873)) (q (w 0x17d42fb8edc8f03 0x24d677785069217 0x24e62cd81150b9d 0xd8a49ec3770dc1) (w 0x21244fc85811e62 0x3ac15e43638d66 0x1a0c71545818372 0x56417483d8927f)))))) (q (q (q (q (q (w 0x9dc1ba8586928b 0x1804157458785a6 0x14f436049498d3e 0x25362a28bee9297) (w 0x20642978a4f0c15 0x14be36f886d0fd2 0x22aa305c53d0d89 0x3ac17046c58ace)) (q (w 0x5d629c81749157 0x24a4a7c53d1b55 0x14d435d4953825e 0x10862f9842092ab) (w 0x24fa4afc2f11025 0x16946a9493f8d0a 0x1abc4fd8d9892c3 0x45608a814a92cf))) (q (q (w 0x2a4b5cdcb0569 0x224b9cf750252 0x2f7a4b9c9730252 0x1ddc3e6897797ae) (w 0x25e62d48d9e8eef 0x2f2a4bec88114cd 0xa04184497f9d02 0xc2600388ca8503)) (q (w 0x3502465cabf14a9 0x155a4c4c6b313be 0x13dc4ab498f85de 0x26562ba8b8c9327) (w 0x26662ca858b0899 0x23824cfcf9d1a69 0x219c6a049a194ca 0x398c5a74867955e)))) (q (q (q (w 0x8042638e51007e 0x2c5433e811d198e 0x2fea4d1c5f30512 0x1a1442a49a58a7e) (w 0x1a1446149a983e6 0x233e0d088ce9187 0xbf24d7c8c3124d 0x179c10149b395c2)) (q (w 0x3a443f38b2b0fa6 0x1b5c19989b30b7e 0x162442a85d5048e 0x107429f85430dda) (w 0x230c28386dd0a6a 0x9e46224203935e 0x80c77b893b102e 0x107429f88c3135e))) (q (q (w 0x233428386dd0a6a 0x244c7e489148407 0x175630f8926848f 0x91e4778279048e) (w 0x17542118ddb1251 0x1ac3aa86ce8bab 0x21f42f3865d0ae2 0xcfc2ea88f711da)) (q (w 0x249c12386c704f2 0x1c46682031186 0x14d420e853f0a86 0x384a101c5070dba) (w 0x1ffa123c2891302 0x1eaa2eac6dd083a 0x91c2ea400f801e 0x3c5442a85b3049a))))) (q (q (q (q (w 0x141c10189a90dda 0x80e29a853f0a86 0x1b7420e83a30ffd 0x80c2cb85350a86) (w 0x23822eac53f1352 0x37dc3c88a930b7a 0x9fc54587e70fde 0x249c45b88850846)) (q (w 0x107429f854311e6 0x175446686dd0a6a 0x1da62b887688d9f 0x14fc74e88171d15) (w 0x1b3c49a83990baa 0xb543f047ab8406 0x21f446c8279066a 0x24d417e87aa91db))) (q (q (w 0x175410186cf0732 0x238419a81d48d9f 0x106434182b3073a 0x1e3c50d87cd0a5a) (w 0x1074043899d0f12 0x22dc59583670dba 0x1f362a188848f57 0xafc35c87ab1199)) (q (w 0x80c29a85430f9a 0x31823d5c5d50d9e 0x2a243d887190ade 0x286c481889f1502) (w 0x1e243c785ed13ca 0x21c494899d1af2 0x1f3445b8719858a 0x1c3d585571222)))) (q (q (q (w 0xd9c36e8535083a 0x1b3c33c88cd0406 0x24423c4c5d51656 0x11646bc47198e32) (w 0x2cac46687191406 0x1e242f287cd116e 0x14d420e8543000e 0x19e410183670dba)) (q (w 0x80c2e985d50d9e 0x13dc3ba42038d9e 0x165c7428ebd10be 0x1c4888f4f1352) (w 0x11c423581ec88b3 0x3a141fb87811cb2 0xb041a589291086 0x7c43338ca283db))) (q (q (w 0xc3c4b1829901e6 0x1e5c42f877b150e 0x1d540d481a70f4a 0xd2c42287d30eea) (w 0x21944b140f38582 0xfde3cb885f1b7a 0xa5c68880430ddd 0xfdc3bf878b0532)) (q (w 0xc2407985e90bd6 0x249c0f481ed0c7e 0xd2c00389111e9e 0x116446688b70582) (w 0x18c453d84be8087 0x121c42f8ddd0f16 0x10c33c88431d7a 0x3adc22c88cd1e1a))))))) (q (q (q (q (q (q (w 0x10e47088b70582 0xbf2079c21b03a9 0x204449381d58cf2 0x233419a80f319aa) (w 0x10c49688e10406 0x1dd20f4c78b0efe 0x7a44d485971d0a 0x3ca0f4c3091e9e)) (q (w 0x233c3bd889f0d16 0xc241608f4f0eaa 0x238419a8043125a 0xa32079c8b7124e) (w 0x1a2c4d288bf0b12 0x141c2d38203000e 0x22cc1dd41ed8cf2 0x1d3c0f68ddd05f6))) (q (q (w 0x3cc2f485eb0de6 0xb042e28679124e 0x1e9c10186bf116e 0x34c06880cf066a) (w 0x7a43cb8f0d1b7a 0x2334003891111c2 0x10e021892d05fa 0x269444280ff11e5)) (q (w 0x227c3f388170d16 0x249c4948701188a 0x3d3c02189a90b2e 0x74a021c309116e) (w 0x93412340cf8172 0xbc42da88550b66 0x34e1d1822701c6 0xc142d7821b1259)))) (q (q (q (w 0x24d474280d30dba 0x28bc4798b410086 0x1bb44618589124e 0x24d449482030612) (w 0x10c10187310086 0x80c26085d881a7 0xea41d5803f10aa 0x2212021c04301a6)) (q (w 0xc240ac8e85186a 0xfc778815d0d06 0xe745958855116e 0xd9c1c9839b0732) (w 0x2b12069c0430406 0x3a1404381a1103a 0x22dc44f88c3124e 0xafc17a88851e9e))) (q (q (w 0x1afc4e089d10c36 0x141c02182030d76 0x167425d404381a6 0x34e269841f08de) (w 0x266a079c5c71199 0x15ac44840ff8f1a 0x2762c5809c8343 0x2eda0f4c5c90579)) (q (w 0x455241ed8846 0x1654279420380de 0x2ffc1a142278b16 0xc263198a74848f) (w 0xfc70e81b71471 0x1aa428c41b784ae 0xf40d88de68697 0xe6e19f8da68363))))) (q (q (q (q (w 0x31ac01f8ed70cad 0x3b8c73f82df0ac6 0x265c27f8b1518f6 0x321409d439d8512) (w 0x2ae44ce413b8b16 0x9dc6bc43a9863e 0x26121d5c4f7058a 0x1b5c10d8523019e)) (q (w 0x33e29a86bf188e 0x1af210dca710af5 0xbc44a543bb97e2 0x116632e8b6c87ef) (w 0x22d448783ab1105 0xbbc0758b5688df 0x394419444718ba6 0x16e02d8022890f))) (q (q (w 0x121225dc1d9090d 0x22242c659098e 0x20ac25d44d38256 0x215c08e8201090a) (w 0x147225dcb150512 0xcfc45744f380e2 0x2cd42464507919a 0x2ab426d8ca918a6)) (q (w 0x202c43687e90fbe 0x17ec242448d90e2 0x3e1c15b44db801a 0x120c775457b9f26) (w 0x3764c5810901ba 0x15722c8c5911249 0x36622cacc65042a 0x16342e5459793f2)))) (q (q (q (w 0xa5417c44d589aa 0x10b46148562852b 0xbb46a142f99316 0x10143db842a8b1b) (w 0x16be2ba84608b4f 0xcfc28a8a8918c5 0x5a461745b585b2 0xb4e14c829d05a6)) (q (w 0x277406b854d0dc9 0x300401287a30062 0x29f4078836f1f46 0x1f4a2e4c169031a) (w 0x143406b8031041a 0x2c8416a806f0ed2 0x1dcc39687430b92 0x1c5c389870f0eba))) (q (q (w 0x286c19f82d3008a 0x12745d782790ee2 0xdbc51b80f112c6 0xb4e4fc8a7d0f2a) (w 0x240c4fc833f1a31 0x23822eac9110b93 0x90414c465785a6 0xcfc13c82bf05ee)) (q (w 0x61c2d1889e8483 0x3334656801d116e 0x1b0c442853f0736 0x171c19f82790796) (w 0x17540118a1b0482 0x246a120c9030cae 0x27e412089031a1e 0x182c46582428483)))))) (q (q (q (q (q (w 0x108445b837f0b8e 0x244475e84ff0132 0x196c120891b13ae 0xe6e4fc833f107e) (w 0x37d40d381a903e1 0x21b42208baf0f16 0x22dc4b28b5506fe 0x23ca0d3c33f0602)) (q (w 0x1dac0d38e2f08be 0x33046628dc50e86 0x9043ca89271706 0xcfc366857f13ae) (w 0x238448d839b13f2 0xc406b41a785a6 0xb4e211852e83e3 0x90429a84bd0d7d))) (q (q (w 0xa9a0d3c1a70cae 0x87a120c4090cfe 0x69c497421f899a 0x460d380108737) (w 0xf2e10b8e450009 0x102648d8ca51221 0xe6c4fc80110086 0x1c4fc84088737)) (q (w 0x108637c89028813 0xcfc4fc86811d79 0xcfc4fc8ebc8883 0x117c678871c88bf) (w 0x24aa220c4090882 0x309c631445f8736 0x5ac5218f550a9a 0x1acc3e98847000a)))) (q (q (q (w 0x1dcc3ae879509ee 0x9e44e282170e2e 0x1b3419e883f093a 0x110422f8c2b0a2a) (w 0x12f619f8a1b13f2 0xf0c1b580a31821 0x238470482631802 0x1c1437a875f0bd2)) (q (w 0x1acc4298709109e 0x80c3ae80050c52 0x1dcc14c850b1706 0x127437e872f0e2e) (w 0x1b3419e879504f2 0x30ac41f89c5042e 0x286c4fc844108be 0x1f4c00285b5067e))) (q (q (w 0x17142c2875d0a9e 0xa642858b830406 0x1bf439787170ee6 0xcf43ca8279093a) (w 0x271410b833f0d9a 0x286c204845f1856 0x28e4fc8441107e 0xc44779823d0049)) (q (w 0x28c204c33f04f2 0x1c5c3b987951706 0x20fc24e89c5042e 0x286c22f8c2b067a) (w 0x27e419f84410d9a 0xdb40128bae8147 0x12f43b240258062 0x11401280d71a32))))) (q (q (q (q (w 0x28c1d28b830812 0x1c5c3a4872f0ee6 0xa6419e82170dfa 0x127422f8c2b138a) (w 0x1c220883f0d9a 0x27e419f86c704f2 0x832012c7951436 0xc65d78a3703e2)) (q (w 0xe041c1820d03c9 0x2d5c69689368147 0x246476f809904ba 0xc41b380a31d4e) (w 0x80c28680670fa6 0x1c4c3a4872f0ee6 0x3ec44f86fd0e2e 0xa7415f82db05ba))) (q (q (w 0x286c13c83011642 0x196c6608b830f2a 0x1b1c366883f093a 0x7964fc833f004a) (w 0x1f4c06b81190061 0x1e5413c850d00ce 0x366419f86cd107e 0x5a47af403193f2)) (q (w 0xb6c0c6800101af 0x1d7420480310532 0xa1c38b87430ed6 0x1e5450d82791b32) (w 0x1b3424e8cc11706 0x7944fc883f067e 0x102402580d68003 0x1d743b987d3031a)))) (q (q (q (w 0x1bf438b83cb0e92 0x33045c1879504f2 0x20fc19f86cd093a 0x5a43b7404b93f2) (w 0x12c0788ef30812 0x4486800301af 0x2e0c366879503ca 0x27e40128cc1067e)) (q (w 0x28c18840018b92 0x143403380310fa6 0x9e4001804b053a 0x1b3441f87951436) (w 0x36644a085c9067e 0x2424143876b0e86 0x27e41cd8001004a 0x2e0c3ca80d68003))) (q (q (w 0x27e419f86cd1982 0x1612018c45f03ca 0xb6c050833d0b8a 0x286c22f8031038e) (w 0x1b3441f849d1982 0x142c4fc833f004a 0xc49740318002 0x1d7413c87d3000a)) (q (w 0x1c5c3b984090a9e 0x1b3441f849d0aea 0xcfc0128b831982 0xe018879513f2) (w 0x1dcc10182dd1255 0xa7437e87170e5e 0xc42ba80031642 0x330424e80010a16))))))))) (q (q (q (q (q (q (q (q (w 0x9e441f86cd1706 0x1e5450d89f9067e 0x285c01740018736 0x16136802e8007) (w 0x992012c5b10abd 0x2e644b940318472 0x28e20585188097 0xd2a06bc2890431)) (q (w 0x164a078c25d0816 0x163415e41198446 0x4c41b94169856a 0xbcc0ac85b9163a) (w 0xa2417041e58032 0x80e021891a83e3 0x8361e283530681 0xe6c05884211e09))) (q (q (w 0x2c6106886b13f2 0x83645b8d011109 0xe401d84870fb9 0x221454588b68433) (w 0x8c29a805a84cb 0x205461d836080b7 0x14dc28186d70a32 0xa1e3138a9484db)) (q (w 0xa7635685270d69 0xb6e15c89530569 0x221219ec8431741 0x7b643687e903da) (w 0x302c498861f11ed 0x89e11388de867f 0x246a167c2cf113d 0x21c2ac4341884a)))) (q (q (q (w 0x225a1b6c913110e 0xdce44d88a10a92 0x249c4708587113d 0x68426b8c3e8703) (w 0x21c44fc880b171e 0x13dc11986df10d6 0x21b44e943838ad6 0x21f444183830fd2)) (q (w 0x23821c1c5390a7a 0x3e9441643418682 0x4245208364874b 0x148466b8479130a) (w 0xe427f820518ca 0x3740174365801a 0xcac500847b10b6 0x126407440dd81ca))) (q (q (w 0x1df409980e50662 0x3192204c4ff1306 0x13fc099813101ba 0x3944fb84091306) (w 0x102642186c881bb 0x72606e84ff0391 0x8746d580bf07a1 0xd9452080ab0052)) (q (w 0xbe423c85210a32 0x39427f812718ca 0x7241c880dd001a 0x23aa055c0e513ee) (w 0x26344f686df1d46 0x277c53240bf9256 0x39c47489430dc6 0x39c42180be81cf))))) (q (q (q (q (w 0x16244fb40bf9256 0x1c05580e5017e 0x2fe1d081528157 0x39401c80ab0512) (w 0x2ae0e480dd001a 0x36aa073c0e513ed 0x2c9c29083650052 0x72406e803b09fe)) (q (w 0xd9656a8408843b 0x13fc29e821d18c9 0x1462055c0e70156 0x39427f80ab05f2) (w 0x2ae0e480dd001a 0x9a44fb82210065 0x37400680e50156 0x3f42c240338392))) (q (q (w 0xa2405f803e8157 0xb9c12b8724817f 0x39fc17c40dd807a 0x1a5c11b8b5081cf) (w 0x3de20e4caf91036 0x1b8411c823d074a 0x7262f381c910de 0x297a10ec61d14b5)) (q (w 0x123c37a42378c3a 0x1b2c36480fd0416 0x5b40e581aa8417 0x2d4435886970546) (w 0x218440c8a1315f2 0x3a644d8820b10be 0x47c38f876112ba 0x6ae30e81c9043a)))) (q (q (q (w 0x1b7c0d58a5d1045 0x3a620d5c61d046e 0x20644108603096e 0x389c36f886d10d6) (w 0x18740d581c98bce 0x4740da884a8357 0x82e0038bd68397 0xd040a2892f11f2)) (q (w 0x21e210ec91b11c2 0x8de466836f190e 0xce2151c6ff0ba1 0xbe644188b5010e) (w 0xce6488842f116d 0x221419c80870a3d 0x1414717801c874b 0x1aac0bf806887a3))) (q (q (w 0x1f2454a417f807a 0x137410e442189ba 0x12b4514421d9236 0x21542ef44258746) (w 0x117e08e85208883 0xb6a07fc0ff1819 0x108c2db42db8516 0x31cc64c814088f3)) (q (w 0xa0e14189828283 0x22a21c7c38f14fd 0x902247c0430732 0x1e82120c6810086) (w 0xf4224cc8190fd2 0x14121e8c2b109d6 0x8046d2449d89d6 0x268c499866f037e)))))) (q (q (q (q (q (w 0x2de2256c2890be6 0xbac505838d0096 0x12de1768b9c8097 0x31a25ecc6b0429) (w 0x13241538215024e 0x77c11281e0818f 0x246048883283bf 0x23e176808f0571)) (q (w 0x35da0f0c6a50a39 0x26e45d842158032 0x42401780b709ea 0x4746df85d9024e) (w 0x12a425585190a02 0x424117802f03a6 0x3ac0dc8e48844b 0x2a5444b44c985ce))) (q (q (w 0x25b457644eb8eb6 0x143642488470e7a 0x3a0a28ac1f3177d 0x266448f420b8416) (w 0x14be4cc889c8a3f 0x25ca2a7c9991239 0xe9c0a945758206 0x13ac04a457f8072)) (q (w 0xf5204ac001105a 0x90477843d59076 0x14e46534241891e 0xfa646583e88b0f) (w 0x14122c6c98f0045 0x14a145c2e10516 0x3fc45b40538a7e 0x1afc15f89271e9e)))) (q (q (q (w 0x18d444f8d450a7e 0x22ea170c53f0d76 0x24bc17088a3151a 0xafc0298beb124e) (w 0x10c35d86350d7e 0x3c5a170cd450a7e 0x24bc02982e116fa 0x1d2c55740538086)) (q (w 0x1b4c067865b0772 0x18fc742861b00b6 0x3aac29f86bb1a8a 0x274435d863511c2) (w 0xb86021892f0a7e 0x129c30183e70c89 0x20b42d288191042 0x1a5c0e48b71105e))) (q (q (w 0x1b4c32d8ddd124e 0x24bc31f8e8505c2 0x10c6a2805b1222 0x274435d86350c36) (w 0x2b6c75541c98a7e 0x1aec31a8043125e 0x72449442e18a7e 0x227c49682e100a6)) (q (w 0x72629f86bb0c6a 0x26c17b83811071 0x1aec35f86350392 0x10c4978d450a7e) (w 0x196c0e68b708393 0x10c49786d30182 0x24bc3438ddd01e6 0x10c339861b19aa))))) (q (q (q (q (w 0x3ce2a186bf05ee 0x1f6c20f87c117a9 0x9e47d58e3b1bde 0x11ac24f42e18b3e) (w 0xe062b7840309b2 0x14a42f783df09a1 0x3eac38380d30dd2 0x1e0c3c289dd1486)) (q (w 0x1fb41c040d38ef6 0x31842b7865f08d6 0x305461982e10bda 0x1e1c04180d30536) (w 0x280c44f801305b2 0x9e40358479124e 0x23cc0e689291206 0x2fac49780f3110a))) (q (q (w 0x724021805d1222 0xf8c49689d50c36 0x181a069c8cd11c2 0x22dc162881f010e) (w 0x3cc49780d3110a 0x2384021805d1222 0x13dc49681c9119a 0x24b4470805d1222)) (q (w 0xa6e5be88e081a7 0xb8606083570095 0x34e496829b01a5 0xa6e30d8d7314dd) (w 0xbbc2ab8549124d 0xf7c433889e87bf 0x1b4c32d80d3125e 0x30448881c90536)))) (q (q (q (w 0x7244798043125a 0x2041c089708537 0x1f4c2f7888511e6 0x9dc60f84f11862) (w 0x344c4ee886b1206 0x9dc43987090efe 0xdd4436878b0922 0x21dc1ba86e11252)) (q (w 0x196c488829b116e 0x2b6c36980c1019e 0x7240798043125e 0x30606983b5125a) (w 0x9a479e83df1221 0x1534208429b925e 0xe0627883df0e4e 0x244402d828b097d))) (q (q (w 0x325444f829b0702 0x25b43c987a51b7a 0x1ac3bd8a1b13ba 0x23cc481835d05aa) (w 0xed4079801d110a 0x233419a827906de 0x227a00ec043125e 0x73414687fb05de)) (q (w 0x1afc49788cd076a 0x3cc00e84490a6a 0x304021892d0392 0x75431d401d81a6) (w 0x306158849c80b7 0x3742069c6791085 0x38c06b8a0b099a 0x27fc3ed40d785d6))))))) (q (q (q (q (q (q (w 0x7262bc87f281e7 0x352145c84304cd 0x66a077c04501de 0x2b0c246419b8392) (w 0x12320e4c8711016 0x10dc36f892f0af2 0x246c105892f0336 0xa362e088f28337)) (q (w 0x1f8c3848eb700c9 0x13c448d8579049e 0x93e0cd80071222 0x34ca14dc2f105de) (w 0x1fc68c885f0fd2 0x2fb4555435d856e 0xa6c1ae4381993a 0x1d5446682750746))) (q (q (w 0x1fa43ef8381192e 0x2164431880b10be 0x246c2bc89d11a32 0x1c488820b09e2) (w 0x274475b429b8336 0x79c573429b8536 0x1f1c38d80ef08ea 0x101421d87af0e86)) (q (w 0x2b0c02283e1021e 0x15442a984d50926 0x1eb440585110a1e 0x217c42c88630fbe) (w 0x13c42bc8d1915a6 0x43e7b38240808b 0x2b0c40387e917a1 0x82c48d85790a16)))) (q (q (q (w 0x79e14d854511e6 0x151c0878f67049d 0x66c0f3850b0536 0x10642388e0a83cf) (w 0x1fa458d8c9d10fa 0x13c43ef850f07fa 0x79c26e80071222 0x133c2e7819b10be)) (q (w 0x218c405820b0b96 0x151a120c91b0af2 0x93e17589d11c5a 0x1c4888eb71a31) (w 0x79c285824f0482 0x210c14642418336 0x204c2ab8a6f049f 0x1c488891b0cf2))) (q (q (w 0x66c0f3824105e2 0x218457c84ea83cf 0x66c003850b1b0e 0x66c53780d31236) (w 0x93a069c8fd1882 0x34c1dd861b0cf2 0x1c488891b0a16 0x22da069c19b1882)) (q (w 0x79c48d85790fb2 0x34e06981e78416 0x1d3402285eb0de1 0x19c1ed8147069e) (w 0x44464e842700da 0x20142e787e71a66 0x33041ed40458af2 0x14443ef885f01ea))))) (q (q (q (q (w 0x15e43f38805008a 0xf84013404589e2 0x143c660823b0aa2 0x27944fc87d10b2e) (w 0x1b142788579008a 0x9e2bc8a7d124e 0x325c077827b17e9 0x32a41c081110eea)) (q (w 0x314c69985530b9e 0x1eb440585111a62 0x216443187df0fd2 0x13c42bc802710be) (w 0x246c10581e70136 0x34c0cd80071222 0x1161618894804f 0x217c033c7e90671))) (q (q (w 0x3d634488e081a7 0x331a0cdc4d3065d 0x27746a041e788ce 0x15c478288590483) (w 0x24bc28583531222 0x2fba127c0270086 0xa36013824f0a7e 0x24442b8820d125d)) (q (w 0x2742106c0270086 0x93c146820d0a7e 0x93e013850b06a6 0x10c12783cf1d61) (w 0x2a4470428d804e 0x22140138043125e 0xa344668eb11546 0x9c021853f049e)))) (q (q (q (w 0x3ce0798a808153 0x9c02180b1125d 0xd4c10640b18a16 0x10c497811b119a) (w 0x1ed2106c0270a16 0x9dc2b885070a92 0x22dc488806b058a 0x280c011888511e6)) (q (w 0x10c497850b041a 0x270401380b10152 0x9a054c0270162 0x12a058c0a91f9e) (w 0x346446688e10666 0x1f7c42f8adf14fa 0x22142b8806b0792 0x142c363858d1222))) (q (q (w 0x3ca025c0b10152 0x10c4978885039a 0x24442b880b1004e 0x2a41a98eaa8153) (w 0x10c497850b0096 0x9341964027804e 0x9c481404b9376 0x258427e871a8153)) (q (w 0x184276851c8163 0x24ba079c3070da2 0xc1402f804304b2 0x210c4b1885913ba) (w 0x24bc29a80f2841b 0xe74793424f8086 0xa36526845509fe 0x233436f839b10d5)))))) (q (q (q (q (q (w 0x2a8439c84ba8537 0x14c4365807f0cb6 0x21ac3f4881913f2 0x13dc21186c710da) (w 0xa6c6a082891222 0x186c1468911039a 0x93c45b82ef0d82 0x24bc106834911e6)) (q (w 0x93e05485350086 0x22141ba89bf0dc1 0x93c5a08b75116e 0x24bc1a480a90a6a) (w 0x1440f0424f8086 0xd0c1d0841a851b 0x1b1c146851d073a 0xa2442b80430a6a))) (q (q (w 0x2c8a14dcb1518f2 0xd0c1d0803f02b6 0xb7c28e807100e6 0x110a039c2890d8e) (w 0x14641fe8b870f7e 0x108c50a888506e6 0x23d4479863b1222 0x2c54146807313ee)) (q (w 0x834144885718f2 0x24bc127811b119a 0xa6c02180a90a6a 0x24bc127811b119a) (w 0x1ce054820d0086 0x8046508be71569 0x1a9427f811d0976 0x233405486c700e6)))) (q (q (q (w 0x10c497824f0236 0x3cc45b4073841a 0x24bc054853500e6 0x1ce47089270086) (w 0x8045b381d909b5 0x56e123851c81e7 0x202c42389dd1271 0x15bc2a8420d90a2)) (q (w 0x9dc2f8424f88d6 0x5260a483c2851b 0xf0a14dc34d1ef9 0xaaa162c3bd0226) (w 0x3d1a16fc1a906e2 0x260c73f833118d6 0x3ca204cc0330132 0x47428c851d081e))) (q (q (w 0x3c442638dc6860b 0x1b8c11843078cb2 0x217c42c878b13ba 0xd76013892c8463) (w 0x1c42147c28f1f61 0x1acc4238d8b06c6 0x12d459f89e286c7 0x211c521884f15f2)) (q (w 0x24d4461805486e7 0xf262ba83288737 0x1f7c3ba8293153d 0x2460a780908527) (w 0x121e7c4e51171 0x27bc31b83d302ae 0xba4144857a800b 0xf4e27d87d282af))))) (q (q (q (q (w 0x121c1edc5750661 0x2d341b043df8512 0x474051830486c3 0x28f46c186088147) (w 0x213c40d8c4f0846 0x632182c84713ba 0x1bc41e1875704c6 0x294c4fa83ff01ee)) (q (w 0x2a6c350827b04fa 0x841a38c3100da 0x214c38488491436 0x25f2010c2d70d62) (w 0x15fa16bc5250262 0x40c00443c3825a 0x2d9c42d812d07c3 0xd3c33481dc87cf))) (q (q (w 0x32bc36a888083bb 0x1a1422d434f86ae 0x100e13e86f686af 0xf4a202c9490a59) (w 0x37f213ecc5704fa 0xd1c14c43d38c3a 0x173c38780fb068f 0x74186441198b2)) (q (w 0x18ea186c54b0d8e 0x148c35d80bb109a 0x2ee1af8c6f0a7a 0x36fc6d585fd1265) (w 0x148427687fe86bf 0x2ec21e845106be 0xc5c26584ab061a 0x373c2608b4d130a)))) (q (q (q (w 0x38c36b81f30dda 0x2ee5be8adb0da6 0x24bc02cc27700b1 0x24bc7c58e85061b) (w 0x29bc47e8242862f 0xc5c0ba8f8b0f66 0x21b4437878b15f2 0x152c49782a1078a)) (q (w 0xbbc29c8a6e8487 0xc5e30d86bd0d76 0x21bc57c84eb1235 0x106c1e88b928837) (w 0x148a21dc86d1032 0x110e29c817506be 0x1126497843b0dcd 0xbbc1af8db308bd))) (q (q (w 0x106c6a0435f87a2 0x110c224836706be 0x22dc14487f9062e 0x196c5a68bbf0486) (w 0x152c56d86d3188e 0x24bc363801d16fa 0xd7e6a0892e8487 0x21b20f8c1f10959)) (q (w 0x249c224c6df0932 0x152c0f88bbf11e6 0x2ec49786c7003a 0x2d34221843a8177) (w 0xa243698c470cb6 0xb8436f83170ff2 0x7402a8bbf125e 0x148218bc2690d8e)))))))) (q (q (q (q (q (q (w 0xfcc21dc519129e 0x110e00685011266 0x228a0cdc19b0651 0x24c442e833f1c5e) (w 0x66c0f1864711ca 0x1b1c00e86db0cb6 0x7220cdc2690512 0x2efc6a0891b0ace)) (q (w 0xcfe013801d1222 0x15222dc0a91259 0x261c197445f95b6 0xe7c0c844759056) (w 0xd4c28441918742 0xcfe19f892e8743 0xcfc07183c31101 0x741a982890742))) (q (q (w 0x2fa19fcadb0d8e 0x1b7a05fc03b0072 0x1544978bbf0392 0xd4c4888567067e) (w 0x240c56d86c7003a 0x116c363801d1236 0xcfe41e8d408393 0x268c42143c39222)) (q (w 0x1ca23cc1c90cb6 0xf0a246c1c907c6 0xf8c24688e108f2 0xd7a1e1c92f0392) (w 0xa244c8441b8836 0x1b2c1a488de88f3 0xa2c497434996da 0x342c402428b9236)))) (q (q (q (w 0x1fe444281450b9e 0x2efc470891b0ad6 0x12361e189110392 0xccc5b38f7516f1) (w 0x215c4ff88590d9a 0x24bc0e4828906ca 0x15ac1758a0b071a 0xf0c4888bbf1236)) (q (w 0x188444f43c3891a 0x1246743848d924e 0x21bc32d8af91d5d 0x123424886df060e) (w 0x5f40d986ab1956 0xa240cb81bf0302 0xb8400e892f0392 0x66a248c3c3125a))) (q (q (w 0x72417086db169a 0xc5c0e4419b9d0a 0x124e1e1892d062f 0x17ec3b18c17051d) (w 0xaf2249c4910926 0xa241ad831912e6 0x17ec0ca828e8633 0x208436d819b0cde)) (q (w 0x66e4378af910d6 0x124a147c5fb051d 0x24bc36f819b0632 0x66e24883c3125a) (w 0xa3c60b8a970329 0x246c2c7819a832b 0xf0c00e892f1222 0x13b456684748337))))) (q (q (q (q (w 0x2e4c63d82010176 0x21ac30d88190fa2 0x1b7c72883f710da 0x2efc2dd82b505b6) (w 0x24bc0cd8e2f05de 0xf0c496801d1222 0x2ee24881c90512 0xe7c12683df1e35)) (q (w 0x1244317868d00d2 0x2ec4da85f703e2 0x1a60e483c3125a 0x1a45378be30835) (w 0x244405d89b50562 0xf0c49682e1003a 0x24b456d831680d3 0x122c62d40bb8786))) (q (q (w 0x173c2e580ed17e6 0x15442a9880b0ab2 0x13dc6a088710f9e 0x183c1e840ed8b1e) (w 0x47429e84f28337 0x47462385208563 0x7416842b58392 0xac46a088730e12)) (q (w 0x17d4488892f05c2 0x66c03482891266 0xf0c49681c90176 0xcac1118d0685a3) (w 0x2ffc16886db065e 0x7c42fa82b1056a 0x24b403489330176 0x1a60e482890786)))) (q (q (q (w 0x22041538b4f0441 0x38c22f8adb0d06 0x19205dc3a30086 0x210c48d8e3f0f4a) (w 0x370417884250666 0x24b406b8289037e 0x19603480431222 0x7c60be83db16e5)) (q (w 0x37041788f150125 0x1a41d1828903e2 0x40c78a80088127 0xaf40568b731446) (w 0xe8c14480650126 0x2202032c0690176 0x14841f980e301d2 0x10c15b82f1048e))) (q (q (w 0x47405d83a301ae 0x1a40e482891266 0xcc45008b448127 0x350c1f980ae815b) (w 0x24c08e80ad1eea 0x72414480651266 0x1092032c0690746 0x1a046bd81c503b2)) (q (w 0x91c0ad85210a72 0x47449982b11322 0x215c05d83a301ae 0x724034828900ca) (w 0x40c5f380f28127 0x1940498b6710b6 0x1a41d180d70176 0x1944f4845e80cb)))))) (q (q (q (q (q (w 0x2f22049c0690746 0x2104366885f0fd2 0x3dd41058a290666 0x7245bb804310ae) (w 0x19417782b700fe 0x24b403483a30512 0x6ea049c9110126 0x25cc056c0290206)) (q (w 0x2ddc15b809302a6 0xe8c03282ef00f2 0x5ba032c28900d2 0x350c63540698c62) (w 0x249c169892880f3 0x1e471b820b11e6 0xa2401981d107ee 0x1b0429a8007125e))) (q (q (w 0x38bc177806500d2 0x23d40bd40698392 0x1e6032800700d2 0x24e1448f9302a5) (w 0x24c1cf8c6b007d 0x1e42fb85f51cfe 0x72427f86ab0066 0x1b0203cc0650512)) (q (w 0x1e429a8a4d082e 0x19414484ff0d56 0x1e60e48b0d0392 0x1b9a049c6471251) (w 0x2ffc22a820b1daa 0xd9c1cf803f18d6 0x724003892f0066 0x19413482f105d6)))) (q (q (q (w 0x17d469e40af80f2 0x350c15e81811cfe 0x1e417880af00d2 0xa240e484ff0d56) (w 0x2bc1238fa900ca 0x9a403c82eb05e2 0xe7403281c90512 0x3424032c1c900ca)) (q (w 0x1592034c033000e 0x13fc79b84811bfe 0x25ec684406980d2 0x2be1fc892c80f3) (w 0x221205dc5350bb5 0x24441b380710756 0x3bac258809681af 0x260c58485e501ae))) (q (q (w 0x22dc0348391023a 0x14d4772409780ca 0x130432d82671236 0x11fc19086591bfe) (w 0x1a448888570bf2 0x24bc5f5892d1e6e 0x24b204bc0970726 0x15ac78240d780e6)) (q (w 0x2444105846f0462 0xd9c49680d70562 0x2c242f985e500d2 0x35e04b8065023a) (w 0x2382071c3ad11c1 0x22dc775807f1622 0x38a074c92d023a 0x24b445b80e900c2))))) (q (q (q (w 0x15ac158846e81c7 0x24b406b804301c6 0x260c58485e515b6 0x1a4488836700ca) (w 0x3b206bc097023a 0x1e2c17c856b0342 0x82c371823110da 0x24b418085350a7a)) (q (w 0xd2c071c065125e 0xd9c1f8847f134e 0x215c04b80691222 0x2ec1a440e981ae) (w 0x1464205840d09ce 0x38c1e2886b13f2 0x49409983a7125e 0x196403c865b0076))) (q (q (w 0xd9c032892d01d2 0x25c08e80691222 0x35c42b83210bf2 0x32845f3403b95b6) (w 0x25e01d8763130e 0x37fc2ef82671235 0x29041e3892f0952 0x261c49680970726)) (w 0xec3b189110cb6 0x9780d2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,27985420347),(1,7969952822025367421084),(2,76472860044298904206246057),(3,2089179),(4,981874339568910491),(5,981891931754954907),(7,8634112161074939969691),(8,1878137948509020219),(13,100064081944670),(14,16711950460),(16,4464580486933101682717),(17,136904634491092),(18,1013430326775767194),(19,16711131221),(24,115463631965586241928658984),(25,120410818961567),(27,222656339492894),(29,75264303200097046155772058),(32,13020446739),(33,17114800353),(34,864783491727302711),(35,4464580473188065361940),(37,4706091024657247097607228428107930),(38,1067459227310989472),(39,129758010237125),(40,106663500800149),(41,9335174021312796868760),(42,9408979016955893080247),(43,124257028997271),(44,572011034853228599),(45,77078356102382584147165352),(46,139104932815041),(47,136904902926505),(50,16711639223),(51,1896135302105464929),(52,75264303227130738816540826),(56,959373384130699413),(57,1121522766153515133),(59,1121524965579645097),(60,1058451478367617182),(61,864760955564523614),(66,409863304178294809),(71,58639654561374146215035033),(72,65289410719602951413031065),(73,1630431715217129514),(74,554657590975137492382134370363),(75,75264377086164627692675226),(76,71335294313383193931636898),(78,106398090135933532204376085),(79,8634112164370051825758),(80,139653010489403),(81,972894630990676130),(84,16711843965),(85,29017651170518961222033452),(86,631420149095897933972839309467),(87,208924122652732),(88,14353287334228782489646),(90,4685765762786557050905),(93,9187491980683601641632),(94,1612415123858595938),(95,8633918500242575319194),(96,1121523313090568328),(99,574471886302535611694217109640),(100,3837386691975383162930),(102,1040456323458916500),(103,1139547610023633083),(105,1715991317010645089),(108,6936836653535033908841005980041234),(110,7121289989798891954336),(111,4543797081275471995963021739606164),(112,873801142920011931),(115,8634062623129380282530),(117,1040442027123564713),(119,1270046982769172501),(120,972894630990766259),(122,105563317608481),(124,186922681475101),(127,32342565983224481504968745),(135,9408961000356414234807),(138,115463041669793476415594524),(140,8744729585569922113691),(141,11275329595),(142,14295916706),(144,886468435750485314254219526199),(157,7139648368359023579608276332281881),(160,29319919523413264909443097),(164,53174961403066621398457646538876485656),(169,70729171052474814881349786),(170,68010047306115776165101704),(171,69823067010602397412548761),(174,123709555335328),(175,25570558046),(177,9408816864274932793496),(179,1387141674337361955),(180,7010587004609316044955),(183,1053970421346164936),(185,12765570287955625025562),(186,136904701550793),(187,67705454141014888466055223),(191,70126220951339524345479336),(200,1058472918844399799),(201,12986944728737795022877),(202,9335110950025078030499),(205,1121523315103948969),(207,31132717844412317951049746),(209,481920898216353833),(210,7261360160768113455343310830166034),(211,1878137942335004731),(213,4686036011203349536871),(215,28186763326),(216,68311208678732970272776350),(219,4178654278824748253938819565600904),(222,572008834085085206),(225,70126220951332925597876386),(229,8560329698827304501417),(230,14630772831),(231,89464347867006408832876569),(233,1139534415280054432),(234,1148557008704110778),(235,1121520017173291168),(236,138552223989949),(238,4612231011163414634541),(239,8560118007651766681736),(240,124809067012244),(242,557138307531898618720497770649),(243,1062978717226393675),(244,77077544220451263722340502),(245,3813849392709847104247579809864180945163370524),(246,14130890564236034514999),(248,65893467774016297712771223),(249,140203236507835),(254,1135030266031145053),(257,17114800224),(259,1117009262800322582),(261,1835103),(262,1697926885017354271),(263,11806208975238511042597),(264,27717795967),(265,202317119488045),(266,574474001110883036473429614745),(268,76773873942032803291283615),(269,4685909893918222671897),(270,8265006081235210395673),(271,1044962122311393471),(274,5172640918228211180420226925174933),(275,123158187991104),(281,1540284404378034207),(283,792339660444930361864584175681),(284,210015244132399),(285,208915598581837),(288,27717001307),(289,9372085537053670334555),(293,846779546229661850),(295,104576031423285595912945741),(296,76775423666717570975252678),(299,113262651236535),(300,25637372031),(302,13020618931),(303,29017208394613598349262876),(304,1657383493724282925),(306,1540331138320056390),(308,139104932937947),(309,1148541612991111345),(310,9335065928325274271897),(311,824257148703932567),(312,9408852906268977332384),(313,1144019870952112191),(318,126034317165496074863132702),(320,1878059873988960291),(321,909835989534859443),(322,66527030845495),(323,1657391190574374985),(325,1144042963245965403),(326,1396146674501804054),(327,1058448727910678691),(328,70124818809616195329998984),(329,15532599913410164572217),(330,1531274456545599539),(333,96718677674059264596246557),(334,206719461302328),(337,3984933620767533695008),(338,4685909879624370184217),(339,123160269275287),(340,29319808815912930632826905),(344,1121513418224058521),(345,8560329705973794521246),(354,11806208974138999439391),(356,11806208974139200823337),(357,10330613566179022938132),(359,92362802389017),(363,77077286146186463891873958),(365,828762947891519640),(367,93695551342177711003418671),(369,1693459025222631545),(380,93700016026269977133703264),(382,139103925960890),(385,29319919527918515348119572),(386,7646782888782529904469943521706014),(387,76775497467204114939461799),(388,69822882502625414641688712),(390,1143968187529281591),(394,31132533399492327435911186),(399,1540284404982013977),(411,846779545894019226),(412,1540350931543195745),(414,1053911040402358328),(415,572025879401291841),(416,1008911878170533913),(417,76169411041232687958540437),(418,1044962121035882659),(419,11363487114170544136212),(420,14020534407897295978587),(423,9408979017505246290107),(425,136903896236219),(426,27718041697),(427,140203236507841),(430,16913473621),(431,25637666907),(432,8744810638816933527724),(433,2576175541246725730971959706239004),(434,1053912140182437980),(438,8486484142196567883831),(441,113945723097190577291780152),(445,9408708772937214582953),(446,129207516225731),(448,7140255034234606748808384871096405),(449,338958460238946972091117351764690276376600),(450,210015244181551),(451,210015244181535),(455,31133418946810451220570144),(458,64078676821784238590795835),(459,108202698242190839950794793),(461,9408979012005406400695),(464,1121523315036872867),(466,65893172468440593731084326),(468,29319808712330139538964505),(473,139103657533539),(476,14631469139),(477,9187523506980437688513),(480,16644636777),(482,1720494917309350015),(484,65893467774016297914032279),(485,4021836106215918444572),(486,1144052858850607199),(487,1013422629590671513),(489,13577348633185682726991),(490,58337681387913517202735264),(495,65894058083342404176658583),(496,981888633555632283),(497,1121520016569147575),(498,76773873942032803559784618),(499,8670974137219912523939),(500,4685909876325432614934),(507,1121523864859762841),(509,17114497107),(512,56494056013015842981386567069385064466),(513,218257487716386),(514,846844682422695422423053295638),(515,7379562404181669642273),(516,208922913775708),(520,64474697966349289343024426574252703776),(521,999919528095285400),(522,9372062987717371166783),(526,14228111443),(528,3984965147615132614729),(534,999919527021469858),(535,1540314641954725943),(540,102762089251004096147169351),(541,9187437930889862471836),(542,136903493492905),(543,8080633286467557458015),(544,1148541613997670560),(545,1121513418291298460),(547,136904298897592),(548,69825901346889),(549,2089050),(550,1032282),(551,616564264678144460515865600166),(552,136903493230745),(553,105564391800889),(555,100065759141929),(556,1711436585058967643),(557,16913473748),(560,4612231011163078885432),(562,65289669010055928265121957),(564,12101532540046328537096),(566,3800349064997367988247),(568,9408961000906169966761),(569,25234571385),(571,69827109380190),(572,1058472920119468215),(578,71335294344911141041881258),(579,7600905337914900496554),(582,15436415081),(583,9408961002557383647415),(588,231454110629961),(589,126045163873535462872596498),(600,136903493427353),(603,65289410674559257953902740),(604,229255355588658),(606,8265145768149601468570),(609,140203504967903),(612,70126220951334575603638441),(617,981889733067243675),(618,1585320401323122767),(619,12986944728738533318729),(621,8707921668563799457955),(624,1121523315305275561),(628,1860092211704021144),(629,111228554966958862574092385),(634,68010047306142167665787016),(641,2072749),(646,933437922818690540249880649778),(649,119855290826814),(650,8523404690430765785183),(653,14094319715),(655,128657893703775),(659,16644374633),(663,123156577378344),(679,126458870415455),(684,8523571222),(685,871612549930666696256699121741),(704,8523301090044801261718),(706,29017651170518961221894172),(707,1121513418694000809),(712,12986944727088863125535),(713,8744729585569922121883),(714,1008926727148781770),(715,229256563695645),(720,1540281106044477471),(723,30830486434561701509111874),(725,11364149196093332611122),(727,37783396443447392473645085),(732,8301940162808614428822),(733,139653010940122),(734,140203504967873),(735,103371643980144692064665682),(736,4612172464368258867273),(745,140203236253879),(747,37782916801080430097506354),(752,1013427028240834708),(773,1121523864859844761),(774,113811936993429),(775,1121523315103834265),(777,7527140881267735019690),(785,231453506551878),(786,1693479915003781176),(789,3579082731498049642537),(790,109962438058089),(798,1067470223769706644),(800,1148541612991111342),(801,1148521271623344298),(805,11806208971939237896224),(808,767580858404659458988239634470),(809,8670992136225057816730),(817,207274989011126),(818,68727597662273),(824,16913375466),(840,1765463286167887918),(841,1765463285496799278),(842,76775423666717570974990502),(846,119997325042002836714872873),(849,6715186853865331507259),(866,463924094040711241),(885,7121289991998116544671),(887,3800475159739217780754),(888,213859441066002),(889,216058464321554),(890,216059135492124),(891,218257487577106),(893,222655534088210),(894,220457182003228),(896,3948067147619131342889),(897,544988887534608416),(900,3547457),(901,29319919527916864939679769),(902,3252489),(903,213310356422684),(904,2878034374362090684444),(905,217708402933788),(906,220457316237342),(907,222656205258780),(909,213860246470686),(911,217708537167902),(912,126941195826498353548836900),(913,1144034162320277526),(916,14905446649199556313122),(921,1657430227263750224),(922,23576045938027306682605586),(923,3350807),(925,229254751731747),(926,1878057675569782834),(927,3514649),(928,3547417),(930,869295345141883030),(940,3219749),(944,3252519),(945,1058449279075770522),(946,83419239239165634297397269),(947,3449129),(950,8302007725050905723032),(954,231453774987314),(955,569520125960908634903487856690),(956,167680758104094),(959,3449141),(965,3449143),(968,3547447),(970,3416379),(972,8670956121723435024536),(982,3383643),(989,139103993036956),(993,3449161),(994,3481929),(997,1139494274917376055),(1000,3416411),(1001,229254751731762),(1003,58035154640943857244217408),(1006,628931575333132726761755623594),(1008,3394583748519991328793),(1010,3615985226843783880729),(1012,3449175),(1016,1139516821147672730),(1019,136902688039065),(1020,136903493345433),(1022,579412764798986396391261356186),(1024,70126220825224439517225110),(1028,23576414872910430543773720),(1029,3514721),(1030,1144028117692047546),(1036,3449191),(1037,3481959),(1040,3416427),(1042,869297544702009494),(1044,4685914399168258383927),(1045,1062978718837366954),(1048,3023201),(1054,210564866211905),(1056,123159933067357),(1057,15704498285),(1066,140202833862830),(1067,129206912049330),(1069,1058450378587398298),(1076,1657391188695064617),(1083,105565331324985),(1088,15034212510),(1097,128658297323743),(1106,1144050657277575288),(1108,1148546563276800190),(1109,9187537021626872160425),(1110,1148547112696815799),(1111,4612100382582213328916),(1112,579425459442425044579981606962),(1116,1013424278858113177),(1121,140203236532414),(1123,14227824723),(1124,14094177265709348806750),(1128,102766516951505430213443648),(1129,96720264359779574422683707),(1134,1135030259721838665),(1142,60453375215053489803165755),(1150,136904701190297),(1157,127008827957397),(1163,864795044787560597),(1168,75264266360667489172652181),(1177,124259109585058),(1178,140203504967863),(1182,210015244263471),(1183,140203236532417),(1186,8301904132363267735705),(1187,16644882537),(1188,93695551495308344738373654),(1190,136902688120985),(1191,9187455946937571967125),(1192,206716307038264),(1194,136904768757973),(1195,4464580494080531169330),(1196,164382223220766),(1197,4612231013362907709496),(1198,215509513912350),(1199,1121523314298642585),(1201,208915598770241),(1202,210019204644991),(1203,563016480854810653),(1204,139104127639708),(1205,70126220951325229083672742),(1206,3383607),(1207,158883859677202),(1209,119857237680279),(1210,66527366463561),(1211,12618608897491562299592),(1212,1720563082667376671),(1213,17114685598),(1215,123153826127928),(1217,13020651699),(1218,139101912670395),(1219,1139541013624758459),(1220,69827109281848),(1221,14698569890),(1224,129208120131762),(1225,4464580494081135149106),(1226,208915598630941),(1227,129207314702514),(1228,794719),(1231,1720480622986649691),(1232,25234505849),(1235,140201558532283),(1237,16980222155),(1238,7010605019008228155546),(1242,127007687401635),(1243,1121523314097201315),(1252,188023401308239),(1256,136903694753975),(1258,136904768495799),(1260,3088753),(1261,544992736429490246),(1262,3383679),(1264,25301082174),(1265,544994935519707192),(1266,3416405),(1270,25703686200),(1271,139101912703165),(1272,27918278712),(1273,64383048409762013009870898),(1276,3416445),(1281,136904701386921),(1283,196819561537603),(1284,186922681532441),(1288,102770796199776928974577734),(1289,3449209),(1291,972894631594926281),(1292,572023680042254392),(1293,3416373),(1294,210015244525647),(1296,12987070831177568575520),(1298,572010485298987081),(1299,210015244525630),(1300,1148521271623344282),(1301,1657384043480096815),(1303,481941791286378569),(1304,1558298803558899738),(1306,1585320401457192992),(1309,225324432140012057319794999319),(1312,112163139592379),(1313,3383639),(1314,1072120154173885306020161028156),(1315,1720444882952658999),(1318,1121520016971964612),(1320,210015244263479),(1321,4464580486933705687060),(1322,1720444883153936439),(1324,1585320401323122720),(1327,25703686248),(1331,140202632290487),(1332,84627500849882925092773908),(1333,8744603470484557111450),(1335,13423149161),(1337,77077581330120440196440217),(1340,264946674236744959268122492955),(1343,1540287703718445129),(1345,25233924121),(1346,1387175210046152740),(1351,1720498216380653640),(1353,1396151622572630041),(1354,1657384043480358985),(1364,1657447821597802604),(1365,1585320401255964752),(1367,1657384043480096809),(1369,1540282755110592537),(1373,206716306726937),(1374,139653681889471),(1376,38386863053415099488682022),(1380,544988887534764105),(1384,4612122919274464018491),(1389,16980467899),(1391,208915598639163),(1393,1540282755714572313),(1403,105565599031351),(1404,3481969),(1405,188029843783762),(1407,25301082206),(1411,25233924169),(1412,124258908389563),(1418,124258908332215),(1419,7464184254991315235153731884662812),(1423,9408681751339450286230),(1426,1008898682554998880),(1427,128656686538949),(1429,12483739699),(1431,864795044787658908),(1436,869295345343127705),(1441,544992733543456804),(1443,1139522318839939227),(1446,15906717853),(1447,1040435979809480854),(1451,8523251547150365376681),(1455,123156108107928),(1459,1058450378654703779),(1460,1612345848115945507),(1465,855787295844130979),(1466,136902687924377),(1470,16980123835),(1472,1387175208435343380),(1474,188022797328454),(1476,210015244214319),(1477,1720444883153936415),(1479,208915598680093),(1485,69827109331000),(1489,563016481123041336),(1493,11806353092076257107993),(1497,122607761555607),(1498,1017911384065999011),(1500,3579033167161190498332),(1502,11437260581316170539046),(1503,139653010899039),(1504,105565599555647),(1505,544986138151419923),(1506,105564391546937),(1507,16980467868),(1510,11275280441),(1511,70125556787483129102762137),(1513,959382182505455771),(1515,15034171487),(1516,1008926177526276180),(1517,1657381842846081065),(1518,3763473600595984924690),(1520,22971951954095916701679640),(1521,2072685),(1522,15347970323293260890137),(1525,16980467905),(1529,1270046982970499095),(1531,229254751731771),(1535,10403119253),(1536,1441187619047694377),(1537,3137857),(1538,4685909879624370192409),(1543,11806353092076122742809),(1545,1387144422713827369),(1546,1387141124581597225),(1548,986403780672577693),(1551,1878059874593038386),(1552,1531277205727518745),(1553,1387175209643384873),(1556,128657827389637),(1557,12885893177),(1558,25637412991),(1560,11363577191111296696349),(1563,11806353092076055756831),(1565,139101442908347),(1568,136904701452441),(1570,1878059875398467634),(1571,16980156603),(1574,10330856755609085313032),(1575,25636626511),(1576,842274297670394025),(1577,186923151433747),(1579,3800349060048760324114),(1580,1585320401457225760),(1583,188022796804115),(1584,2804202359321729925138),(1588,1008928924963709084),(1589,120410819125402),(1590,188022796754963),(1591,136903493353625),(1595,15772475550),(1596,129206710657187),(1599,1657383493724381257),(1601,1040456322787778709),(1602,1585320401457192989),(1604,6652887866916313291424590444331016),(1608,4612231007314318417976),(1609,1053954476615459010),(1613,12027736557651680100423),(1614,188022797279302),(1615,1585377026507522140),(1616,16913375389),(1620,188022797148227),(1625,120411020501140),(1626,117112082825237),(1627,188022797180995),(1630,959382182505439384),(1631,13624737989),(1632,25502392365),(1635,1062978718233223331),(1637,29319919527918515348054041),(1640,136904768561305),(1642,136903694557337),(1649,1585320401323122761),(1652,186922681638989),(1656,140202833617055),(1659,1396185707835744294),(1666,170428664832031),(1673,96725429056287803458338861),(1678,11806208974138999431207),(1679,68009198652322638539915417),(1684,105565935509676),(1689,188022998654998),(1690,210015244476478),(1691,7707630123939681408462028938928172),(1695,188022998655046),(1696,25636626523),(1698,136904701649097),(1700,7121298996997744017558),(1702,1040437629345521833),(1706,210015244263455),(1709,544992736093814834),(1711,2878034384807786692636),(1715,436900846606229533),(1719,130307833028780),(1722,55617340003330373889319048),(1733,27717001295),(1734,8523265061247782371497),(1740,208915598581789),(1744,1540300898462031945),(1749,107212853936277),(1752,1396146674501730326),(1753,855785096552456355),(1754,8707912661915106189522),(1759,89620667891861),(1760,1148520721666203814),(1761,14094969866802938118191),(1769,255045270243739620958341095474),(1773,3948071662765442908210),(1774,12886278193),(1775,15034097867),(1779,68311909709049317496742046),(1791,1827007),(1792,864779649745617045),(1794,8301994215352340856980),(1799,572023679236948024),(1801,7600914342914796273814),(1804,1387144423384752147),(1807,4464575990480903872571),(1815,1121513418693992617),(1818,8670969634171584471212),(1820,869297544701878422),(1822,17114652830),(1829,8302007723952199762080),(1831,8523265057399156056214),(1833,9408663729243554046105),(1841,842270998262964375),(1842,29017651170518961557438492),(1843,1693459024282853480),(1851,139104060276923),(1852,123159530414173),(1855,986394983572717723),(1856,15033426015),(1858,15705358435),(1863,208924122628288),(1872,139653010636968),(1877,12483625087),(1878,16913350765),(1879,1657430227263783016),(1880,17047175336),(1883,12885925949),(1886,208922913775676),(1888,886435798775290912924251258976),(1892,986399382089195682),(1901,12214804537),(1905,1058467972921122978),(1912,140203504943297),(1916,1144030866068275284),(1921,8707921672961711890605),(1922,208920095203420),(1929,1008889885857603607),(1930,15705358495),(1934,123157785935999),(1935,122608030015637),(1941,1531277205324840989),(1947,113262651236539),(1950,210023768080566),(1959,1490995),(1963,792345705295389363892958953532),(1970,1523763),(1971,136902688039081),(1973,1008908579635978298),(1980,1657393389530578992),(1983,7379562422875380580415),(1984,7010587004609114611861),(1985,229260389007442),(1989,105561639608375),(1990,6715159835566370603064),(1993,8523251547150365376687),(1997,123157785346099),(2005,227055728476219),(2009,1396182409099534358),(2010,6247222342775482003480179743375388),(2012,756661366609633335),(2019,1787985683558973458),(2022,188572821504050)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2304538 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113c147853908c9 0x26dc0da86310862 0x11415540d7801a 0x6540cb827719ee) (w 0x1ba4436878b01ae 0x2ec5df8d290d1e 0x269c09281d9125e 0x12846ff803f1e6e)) (q (w 0x94c415802d0946 0x1d8c04b84db198e 0x1a401d8c790402 0xee1b38065116e) (w 0xec095806500f1 0x1145f58ca0808b 0x13fc269802b090a 0x215c1928c790bf6))) (q (q (w 0xc32022c03b0646 0xd9c03288b70726 0x179442b8e7f1222 0xec19180451266) (w 0xec032812b00f2 0x3b2419389968077 0x38d401f84c518d6 0x1160ff81f90066)) (q (w 0x1a627b8fcd0a55 0x1e629a80870705 0x1e2c4058a2105f1 0x2ee2dd8134812f) (w 0x3c0a06bc0290b25 0x38e353898307e2 0x3a64c186531611 0x202c076cce311e5)))) (q (q (q (w 0xbd448d8f0510c6 0x19e435f86bb0c76 0x1562079c92d1222 0x5841da807980f2) (w 0x24b4497853d0a6a 0x21b404b8870824b 0x4dc092814d0dbe 0x2efc36d810b125a)) (q (w 0x215c18d88b7125e 0x31e432c80451222 0x17e428e853d0a6a 0x116032803b01d2) (w 0x25ec08581270dd9 0x17e432c831b008a 0x11601d80e910ae 0x3a402283f10a41))) (q (q (w 0x19e405d40458076 0x14d429c8433007e 0x215c14185190996 0x23ca04bc03b01d2) (w 0x19ec36f836d03da 0x24bc2dd8135007e 0x3ca05dc20b116e 0x2ee49680bb1082)) (q (w 0x145c05d815d1c95 0x7fc32a80970816 0xcb404c86db00ae 0x1140848075020a) (w 0x17e463c80650056 0x1462015c03b01d2 0x1162fc865907e2 0x7e4017840d0a31))))) (q (q (q (q (w 0xac6d5853d008a 0xba022c03b01d2 0x114290840d01c6 0xec07488570056) (w 0x1464084894e8057 0x103433b40458a42 0xcb41178987008a 0xec074802b0c9e)) (q (w 0x1fa419c82f88057 0x2fac36f886d0f16 0x25ec4978bbf0cee 0x35c06d85350a7a) (w 0xac03280291832 0x1bb40af40458c9a 0x2444005812d0692 0x22047714057925a))) (q (q (w 0x2d7c1eb80570066 0xec29a853d0416 0x215c015831d18f2 0xcc1058056812f) (w 0x19f4273803f0bc6 0x335405c863b0cf6 0xec35f86bb0962 0x8a404b851d1b56)) (q (w 0x102c0228969005e 0x11632d802b081a 0x148428c8101129d 0x10ea022c02b008a) (w 0x17e4022865907e2 0x2f4c0158857064e 0xc9c022865907e2 0x11601588570bf2)))) (q (q (q (w 0x24b4186837500f1 0x179445b8adb125e 0x14d45df891100ca 0x78473f80e112f6) (w 0x11401580511612 0xf9c0eb402b98f2 0x2d9c08180090246 0xac08e885b09fe)) (q (w 0xce448d40458076 0x2bc0f3855480a3 0x1b7c43589f90fa2 0xf9c27686ed125e) (w 0x216c5b380cb0666 0x13fc488803b023a 0x2b6c022820b0056 0x3bc1a380d48057))) (q (q (w 0x45c1f686f70e8e 0x1f442a985510092 0x21b443581710efe 0x291c0de88291582) (w 0x237a01dc2770582 0x116a022c8db0ace 0x246a015cadb0056 0x1264818027003a)) (q (w 0x1242b3858f0075 0xd4c48884f10602 0x240c03288b7125e 0x9c4968b7d11c2) (w 0x18bc06f403b9206 0x2ecc03e86bd0d7e 0xc0a024cc6905f6 0x38f202bc4f10ace)))))) (q (q (q (q (q (w 0x201c076407d8262 0x25e2b38c9d0fd2 0x10640e180cd1101 0x31406186b9012e) (w 0x246c02b806100fa 0x124620801f11e6 0x19436b835b18d2 0xe845be83531222)) (q (w 0x24b40f98589003a 0x7e01d8903004e 0x159c278870b1109 0x22dc2b387d71222) (w 0x5dc1a9891100ca 0x7c47e86d70666 0xec5be81f30b12 0x240c013892d003a))) (q (q (w 0x145200fc065116e 0x90c488403b8b12 0xe2a024c02b04d2 0x1bcc3ce80630596) (w 0x4340d6875f0ec2 0x36c444083dd02e2 0x1e444c182ad051a 0x1a43f7851b0e82)) (q (w 0xc044428087063e 0x244406781c70bfe 0x18c40e5802b04d2 0x19445b82770dba) (w 0x1240f9801f0c1e 0x21dc0ba891b0076 0x7c067860f00ca 0x3c4a024c02b04d2)))) (q (q (q (w 0x1e2c6d8805780ce 0x210c1a4885f10ee 0x19445b892d1222 0x15c29840678056) (w 0x1dd42f286190832 0x82c318827709ee 0x19c0cb885f0fd2 0xac48888430692)) (q (w 0x7c3078049125a 0xac03b8065116e 0x19e015807680af 0x10c03283b10655) (w 0xf402540699306 0x1942025c63100d2 0xe434a819704ee 0xfbc0ae82b280d3))) (q (q (w 0x2ffc0348e010096 0x18c445b851d0a32 0x1e2c29a860f10ee 0x210c365833310da) (w 0x21ac4fc8049125a 0xac00f8067078a 0x19402b8043125e 0x6d40fd86948097)) (q (w 0x12c354811d07ca 0x210c36583330c62 0x21ac4fc8049125a 0xac00f8067078a) (w 0x19402b8043125e 0xd0c1b380588097 0x179435381e117fe 0x12430788b70096))))) (q (q (q (q (w 0x7c03389110a6a 0x19402b8043125e 0x173c26e84068093 0x280c024404b8b96) (w 0x19403c88b68093 0x15e496820b1222 0x17d41f7804f04a1 0x10b407386710b5a)) (q (w 0xac27f8a4d136a 0x16600f80cf0086 0x2212033c33f11c1 0x1fa448881cd15c6) (w 0x1de12c806990da 0x16448884b100cd 0x10c00e801f125e 0x24bc03288b700ee))) (q (q (w 0x246a02cc0590086 0x29bc27540678b82 0x36d430540779236 0x165203cc4ff0a7a) (w 0x32fc02785f502fe 0x2ffc25e404f81ce 0x1e402785210826 0x19427f8033136a)) (q (w 0xce024801f0056 0x1dc019828b1221 0x24bc36f886f15f2 0x24b4105802b0ce2) (w 0x23ca019c04900b2 0xcc003891100ce 0x24b402c804914de 0xef2019c01f02ea)))) (q (q (q (w 0x1c7c0a3825b06e2 0xafc0b286f70ea2 0x110c19c8c6f0562 0xd6c1ac8d6f0506) (w 0x22420c841f0666 0x174436b86d3188e 0x32dc29585290466 0x202c384856d063e)) (q (w 0x20d441b84210fd2 0x2aa427b84dd105e 0xec48d8a6f11e6 0xcc134891102ea) (w 0x7c0158065116e 0x24b200fc0590092 0xac00f884317c6 0xce22c8900803f))) (q (q (w 0x22dc1ba883d0dc1 0xac421403b80ca 0x3114494403b8076 0x1b8443584f704ee) (w 0x24b4134891106ea 0x19445b802b0076 0xec00f89268077 0x3d3c1608dd28077)) (q (w 0x22a41b38e8517ae 0x19445b89271206 0x10c003801f0056 0x2212024c03b125e) (w 0x10f422888f3043a 0x13dc16080ff113e 0x22a41b389291e9e 0x7c0158065116e))))))) (q (q (q (q (q (q (w 0x10c0038911076a 0x249c024803b125e 0x25640f7403b803e 0xac1c988a88093) (w 0xcc47f404f803e 0x9c0158353120e 0x16601d88e08067 0x7c03984b11205)) (q (w 0x22c203bc01d004e 0x9dc01583530772 0x9c00f8065116e 0x21b412c407d803a) (w 0x9dc0158e850eea 0x10c4978065116e 0x25e48884f7003e 0x14d404b89211965))) (q (q (w 0x1de03b802b00fa 0x1dc48182f5088d 0x7c00e8073004e 0x1f617a86be80ef) (w 0x28ba04bc03b11c2 0x239447188d909ee 0x9a44888b7d044e 0x1dc01d801f0056)) (q (w 0x15a04cc0970a72 0x2384027892f00be 0xec01580970132 0x2df41ae405780ee) (w 0xec47080571206 0x15e5be80588077 0x13c497820b06c9 0x15c496802b00b2)))) (q (q (q (w 0x66437b409780ee 0x22140438713055e 0x1e416184fb09f2 0x3a14338889f0eea) (w 0xec03288b704ee 0x3304019886d0f16 0x82c36f886b13f2 0x1dc02c804f125e)) (q (w 0x15c496802b003e 0x25c2be856b1222 0x1b7c43589f9171e 0x164027892f0416) (w 0xce03b8057125a 0xcc48e8b251d81 0x24bc36f886d1032 0x7c032802b009e))) (q (q (w 0x1dc10580590076 0xae039801c803f 0xce021801f1d61 0x244469a81a710d5) (w 0x2ffc0128c768077 0x14d427f8cb300be 0x66c139803b0c1e 0x7400f88cd0056)) (q (w 0x960198043125e 0x9601280a90039 0x7c750402b9236 0x159c315889e8067) (w 0x1cca027c8f30077 0x15e53788f309ba 0x12e02b88310095 0x11444818567193d))))) (q (q (q (q (w 0x82c2b5804a80af 0x24440158025125a 0x7c33c82fd000e 0x3ab404a404b87ee) (w 0x7c4668025125a 0x19e430d801f00b6 0x282025c1750096 0x16600f88cd004a)) (q (w 0x67c0e7404b8096 0x109c295808318c2 0x272469f848d18b2 0x1d9c3f4880b124e) (w 0x2140a087a70f52 0xcd44cc8145181e 0xac27b801f119a 0x12c0038911110a))) (q (q (w 0x1b7c60182368097 0x16e015801f125e 0x266402d804b113d 0x12e3fc88e10056) (w 0x16e025819b124d 0x112443e821b11b1 0x2334497802b0b1e 0x3dfc152405f803e)) (q (w 0x2334015887d11b2 0x10fc2244065803e 0x17c48884ff00ca 0x16c0258e2f125e) (w 0x1c0128bd680bf 0x137407a838e80cb 0x244403288f309ee 0x38bc015805f000e)))) (q (q (q (w 0x12c228805b0096 0x16e1b78c048097 0x17e17786311001 0x19613c877f0b55) (w 0x2224330818b0e41 0xdac18586791772 0x30dc2a98aab125e 0x1fd4403823711a6)) (q (w 0x21d413180650f4e 0x114c19a8ccb1ace 0xac4cc801f119a 0x154453c88e480cb) (w 0x6243d686790aa6 0xaa43ed892f0676 0x234408d81410fc2 0x2664032887b112a))) (q (q (w 0x114c015854b0772 0x3d9c00f88cd04f2 0x2912032c95f0096 0x173c497880f08e2) (w 0x21fc19a814500b6 0x233403288db17b2 0x257c2a5802b003e 0x3ed2032c04b004a)) (q (w 0x1e9c15181a30efe 0x3d5c483865b04c6 0x11c433c86d31132 0x514042805b125e) (w 0x15b45ec887f066a 0x1942b381fd008a 0x12c015802512be 0x152c00f88cd04f2)))))) (q (q (q (q (q (w 0x16e1ca88da808b 0x24b413488ab00b1 0x1c497805b004e 0x23344af80451222) (w 0x116025802b003e 0x159c476803b11c1 0x233402c80071222 0x151c270802b003e)) (q (w 0xee022804b004a 0x244447e804f11c1 0x144a027c02b000e 0xd9c10f8abd06fa) (w 0x106430a84cb0862 0x304059805f0576 0x16431881b909c2 0xec178804f125e))) (q (q (w 0xee0258903008a 0xac2b38ccb1109 0xec01189110772 0xac4cc89030096) (w 0x23ca022c8e10096 0xac02286c50fee 0x12c01d80231222 0x12c481803b124e)) (q (w 0x23347dc89268077 0x238401d88b7003e 0x40ea892c808b 0x11400f88cd0f4a) (w 0x114164889e808b 0x233401d88b7066a 0x11602c88e1003e 0x2dd4479849901b1)))) (q (q (q (w 0x1c241878d1d02da 0x22c04487e90f2a 0x2214436886b10e6 0xd0452a83e91582) (w 0x71c59580251d02 0x233419a8369008a 0x22dc01582c1003e 0x2dd402b40258076)) (q (w 0x24444cc8807008a 0x94497802b000e 0xda43d38bab110a 0xac466803b116e) (w 0x2bec30c404b803e 0x2cac31887750bca 0xac4cc87e9008a 0x24bc003891109ee))) (q (q (w 0x1e2c5de8197004a 0x22dc1b482c10096 0x11600f88cd0076 0x188a027c58711e5) (w 0x249a015c02b1332 0x2cac01587750c02 0x24bc003891109ee 0x12c3c58bbd004a)) (q (w 0xec45b83690582 0x2384022801f119a 0xae00087e6804b 0x13a01dc8a9125d) (w 0xfa2022c02505ea 0x24bc4428087059e 0x2b7a025c01f119a 0x1c488856b01a6))))) (q (q (q (q (w 0x7c466892d0096 0xea4442404b916e 0x22dc00f88cd04fe 0xdfc01d404f9222) (w 0x5d415f804f06ce 0x12c02e8beb0d7e 0x233402288f30a72 0x22dc2e28025003e)) (q (w 0xec25880248077 0x9429c89d08077 0x3ac201dc03b11e6 0x14e435f801f05ea) (w 0x2f92022c203004a 0x2cac1bf82bf0002 0x24bc45b86bf10fa 0x741f184b10a6a))) (q (q (w 0xec02288f10086 0xee012801f119a 0x2332022c01d0141 0xee4497801f0d46) (w 0x14c1d98023177e 0x12e012845b129a 0x23346a28a030141 0xec0258025003e)) (q (w 0x116c36380448097 0x12c7b3801f119a 0xac55940458076 0x2334013820b10fe) (w 0x1c042a7402b803e 0x1624297851f06ae 0x240a025c043004a 0xac496804f8f96)))) (q (q (q (w 0xae02186dd083a 0x1af477882f50095 0x1b7420e802b0b12 0x9400f88cd04fe) (w 0x3bc4025402b99a2 0x233413f80250b12 0x1b7420e804f003e 0x18d4012845b129a)) (q (w 0xae01d80450056 0xbac35e862f021d 0x11401588b7004a 0x163c512802b91e6) (w 0xee4888567125e 0xac21b863b0775 0x94013801d0a16 0x3a145958776808b))) (q (q (w 0x13c421b801f091e 0x94013801d0a16 0x12e01d802b1222 0x142c27884370eed) (w 0xac4888027003a 0x142c21b897680a7 0x15e0158027003a 0x3440a385eb12dd)) (q (w 0x5cc2e683ff124e 0x201c2878c531e56 0x1f9c3f489e50fa2 0x941da801f119a) (w 0x15c015856709e2 0x7c466827900a6 0x10dc2a3809b1222 0x9c03e801d0056)))))))) (q (q (q (q (q (q (q (w 0x3bc42c4850b004a 0xec01280450096 0x7448d802b09ba 0x1f9c53f403b804e) (w 0x13dc496820b0002 0x7c466891d17d6 0x116488802b004a 0x43f38da11221)) (q (w 0x24bc00f88cd003a 0x16fa025c02b0086 0x12c48284b107c6 0x43f384f70b3e) (w 0x10dc012801f119a 0x7401d89110056 0x114025c043125e 0x247430f802a808b))) (q (q (w 0x247c27b84231bb6 0xac00f891d1f36 0x1160258911008a 0x2334000880519c5) (w 0x1142b5802b003e 0x27a025c92d1222 0x1145f589110b1e 0x275430d802b086e)) (q (w 0x1b7a029c0250096 0x163c01284b100d2 0x14c45b8911008a 0x153c3f2888680a7) (w 0x1714488801f119a 0x22dc74280450962 0x940258beb091e 0x322022c053125e)))) (q (q (q (w 0x3a1459580450c3e 0x24bc0258beb091e 0xac012801f00a6 0xee01d89031222) (w 0x4636f801110d5 0x24bc00f88cd1332 0xec02e892d000e 0x5bc4aa4045804a)) (q (w 0x246c011802b086e 0x2332022c03b008a 0x24b4497801f0022 0xec003802500ba) (w 0x14d43cc40118416 0xac21b80250962 0x114008803b0046 0x84c234813a8023))) (q (q (w 0x2be43e28807033a 0x4c3f587e9074a 0x221445b84dd0672 0x12c44e8891b1222) (w 0x94496801d00ba 0x10c03340238056 0x46c32e8eb1089a 0x29bc00f88cd0046)) (q (w 0x142011c02b086e 0x1c02184b113a2 0x24b40008eb10fce 0x2334011892917d6) (w 0x8e44f8025003e 0x50421085691911 0x1f0c26e801f119a 0x2f5c0158a95105e))))) (q (q (q (q (w 0x2a54417877f182a 0x13dc00986d30cb6 0x2444285802b110a 0x7c466802500ba) (w 0xd5c30882d68077 0xec48d404593aa 0x14d4015843714de 0xee011889f0a7a)) (q (w 0x1374025c56b15a1 0x24bc00389111236 0xec4968f1d0416 0x7c46680230a6a) (w 0x12c48840238056 0x3c74105892f000e 0xee00f88cd125a 0x200a022c0450049))) (q (q (w 0xf541ec404b8482 0xc4451d872280a3 0x1b6413c82d90666 0x1e5457c8a950cb6) (w 0x2334373886b10de 0x115c15083b5003e 0x2444497804b0ba2 0x9425884dd00ba)) (q (w 0x9bc15d40538056 0x14401c81c11f26 0x174409b805306ce 0x1144978bbf0096) (w 0x12c4488889f08ae 0x9426e803b00ba 0xac21b8a6f0022 0x220a01dc023057e)))) (q (q (q (w 0xec44e82d90962 0xafc2238023004a 0x440128a030046 0x4417580448047) (w 0x53c440403b804a 0x151c6ff802500a2 0x8c01584370d7e 0x441ab8a030d0a)) (q (w 0xbdc027402b804a 0x8c1ab85890056 0xec45b8011004a 0xca015c02308b6) (w 0x94008802b1406 0x445018ef88057 0x8c0138043004a 0x4600f802b003a))) (q (q (w 0x7619483e10661 0xa44b9401f9cc6 0x24b2011c153040a 0x230c0fe892b067a) (w 0xa2415b82bf000e 0x24aa012c0110746 0x47401240278022 0x72012c3a3169e)) (q (w 0x940e2817d1e2a 0xa241d182bd000e 0x60430b81c4803b 0xe8c15e801d0d56) (w 0x2b4005401d8512 0x6cc0a98f15001e 0x1c15e801d0372 0xf22007c3a30512)))))) (q (q (q (q (q (w 0x5a200ec1530046 0xe8c144800703e2 0x24b44218ba28047 0xafc1998027004b) (w 0x28a2015c3a31b66 0x24a011c02b0046 0x3a1431288491042 0x379c3418ead004e)) (q (w 0x8c0f181790252 0x370415f801f0306 0xe8c007801d03e2 0x9200fc289000e) (w 0x7c1958333057e 0x3c00e81f11b82 0x24ac14480070746 0x9341ef400f8022))) (q (q (w 0xe8c14480071c26 0x1e0078039007a 0x251a007c019018d 0x4431c401d8022) (w 0x8e008888a803f 0x239a012c0111179 0x4417f402b8022 0xee00888a48067)) (q (w 0x149a021c0110829 0x441e040458022 0x4600882068097 0xc240ef8d2916ad) (w 0x2442027c1b901d6 0x2bfc58340518ac2 0x64319804e80a7 0x15e76d8026809f)))) (q (q (q (w 0x13d202cc53702a9 0xe40d8405b8a66 0x17e144848680bb 0x55a032c6330991) (w 0x18841cb406784ae 0x1ce375821880d3 0x29a203bc25d011d 0x13c4127407985ca)) (q (w 0xe299800280fb 0x6da042c0bd004d 0x74008408785ce 0x22e29d81e48023) (w 0xe02047c2250dad 0x19e400340938ace 0x5f412481c50fe2 0x209414482bd0662))) (q (q (w 0x13fc48840958726 0x2664c58910812f 0x244204fc47b1221 0x120448840a98906) (w 0x2be2d68910815b 0x2442059c5b11221 0x11f448840bb81ca 0x30673f8910817b)) (q (w 0x2442061c55f1221 0x158c48840c58aba 0x2e2a5800a818f 0x170a004c54b0011) (w 0xe8c1cd40c98a96 0x33e32e81aa819b 0x1b4a010c6270041 0x162c049408f811e))))) (q (q (q (q (w 0x1a5c24b869a8127 0x17dc0df896a81a3 0x2334000888c81a7 0x107c58b40d785ba) (w 0x290c4278af91a7e 0x64c22584d7108e 0x202c51a813d09ba 0x36631386b710a2)) (q (w 0x1cdc0468c5f0aa5 0x12cc27b842b0f7a 0x36e29d8a16811b 0x30a4593860d0185) (w 0x31478f80c681bf 0x12611e804881c3 0x30a071c0990189 0xfd464940e58b12))) (q (q (w 0x3a60dc8d4881cf 0x2022076c211108d 0x3be50e8b8b1712 0x84c11c87790061) (w 0xc62cd85990d36 0x2b4079c0af0189 0x2c1c4ec828681eb 0x362c1c3895c81ff)) (q (w 0x6a418a410193ba 0x3f1c5b486050c06 0x13944f7410596d2 0x175a085c6d91172) (w 0x2b4062410f8ae2 0x48e65f8520822f 0x8bc0628b470185 0x1b6a092c6d30dae)))) (q (q (q (w 0x19d4017851d0212 0x4c609f8d5e8257 0x76c0978245075d 0x4be0d98db30572) (w 0x3ca099c1b305b5 0x27741af40bd817a 0x2f0469a40f3908e 0x4de07982e2826b)) (q (w 0x25c07080df0a31 0xcdc039800881bf 0x30a4061413b83ea 0x2a4c46b413d818e) (w 0x25c06f851c827f 0x223c09f88c081bf 0x4e4098413f91d6 0x4e669a888e8263))) (q (q (w 0x4c61de8131077d 0x4c60988d3511d5 0x26ac61d8cbd018d 0x48a0a0c097130a) (w 0x162406180c517fe 0x1b5c0a0813f1192 0x211c4b689dd012e 0x24ba091c0570d66)) (q (w 0x211c4ee8123133e 0x48e01380570d66 0x4f2092c0970249 0x25c28c851d17fe) (w 0x48c2998137027b 0x5044c1824a826f 0x51c464813e828f 0x2b42c480b3007e))))))) (q (q (q (q (q (q (w 0x102c5ff80c70186 0x14cc04b85190a3a 0x25b44ee81370246 0x1d8c01480a2815b) (w 0x36fc05140298f76 0x2ffc014810906b2 0x211c12080ac8053 0x1b6a051c92f05c6)) (q (w 0x26144c1812b14d6 0x9dc05a8022815b 0xac0128043125e 0x30b406240258146) (w 0x25c28c8cbf0087 0x24bc01285371a82 0x12c358884713ba 0x10a051c02700ae))) (q (q (w 0x211c01e89dd164e 0x1c435987dd0276 0x102c36d82231306 0x146403a89850256) (w 0x14dc02b85e101b6 0xcc2021c0a3004a 0x2af412680590012 0x3e2c01c82ad00fe)) (q (w 0x6d41a280190d2a 0x22dc00e804504ee 0x1e2c50986b10c36 0x25c08e8d4110da) (w 0x15c02186a50d52 0x37a01cc0a3004a 0x14dc02b80391312 0x8540224039804a)))) (q (q (q (w 0x2cbc023861b003a 0x1eec11580710666 0x18403a802f0816 0x14dc2f080db0a32) (w 0x10c70780968087 0xe456d8b2b04e6 0x24bc051802500ae 0x2ed42204025804e)) (q (w 0x1a94354811d02c6 0x9dc5a189f3030e 0x12ac254876d116e 0x15c0258675169a) (w 0x1b5c19986d30a06 0x269c4d64039804a 0x5442d988550012 0x2d3425481d30bb2))) (q (q (w 0x140c225867505fa 0x47435485370da6 0xe6012803904da 0x9c4423853709d1) (w 0x19b400e81070d62 0xe433c8969130e 0x9436986d700ae 0x130c2ee4039804e)) (q (w 0x103c0178675020e 0xe4299808f0a46 0x9436985030dae 0x381400580bc804b) (w 0xcbc02f807317fe 0x2e144802f0446 0x14845ff8dbf0ff9 0xa24005802d0956))))) (q (q (q (q (w 0x30ac09881388017 0xf4257815306ce 0x2fc70085df0192 0x12a42908bff1b7e) (w 0x5044c28c470912 0x94144800b0666 0xd7c04b400b969a 0x1b6c1af8140805b)) (q (w 0x211c4ee802d0016 0x12c35788530e12 0xe607986ae8017 0x2c17e403d8096) (w 0x31a021cadb0017 0x4240818521197e 0x4d202cc6d7178e 0x12c357884713ba))) (q (q (w 0x24bc021800b00b2 0x1abc42389dd005a 0x46402f400b8096 0x320c58a402d8db6) (w 0x16652f8d408087 0x2c29b8c470a31 0x17c01e80e080bf 0x14dc2f08519197e)) (q (w 0xe404b400b8016 0x2e013804b0016 0x103c0148bff0159 0x7a014c5190816) (w 0x2e405b84631aea 0x2bc06285db01ce 0x4ec116822909c6 0x10c056812b005a)))) (q (q (q (w 0xa456d807500e2 0x147407889850db6 0x14cc28c840b081e 0xb661586b08053) (w 0x162401cc01d00f5 0x2ffc09e80c31322 0x284c4d0403d8a3a 0xf601e8d4110da)) (q (w 0x6fc7c0880d1579 0x10c00e802c8087 0x37c6a0886d1426 0xa4497803d00e2) (w 0x102c28e802501e2 0xb600585330a32 0x7dc48b83070309 0x26443dd89690bf6))) (q (q (w 0x1d40388003005a 0x1474078892f007a 0xa429985190816 0x1b8a016c0250016) (w 0x1dec4ee8d3501ca 0x8c5ff82d50532 0x63c097402380c2 0x1c400c82ed0006)) (q (w 0xcd41b7802300ea 0xec015892f04f2 0x102c014802d119a 0x14cc078851d0a32) (w 0x2f12001c0250016 0x24bc4c482bf0266 0xc08e8097004a 0x11417680d28047)))))) (q (q (q (q (q (w 0xafc02740298c36 0x284c01486b11cce 0xe40788d4110da 0x13a015c59f0a66) (w 0xac012402d85da 0x8c497811d012e 0xe01380030016 0x140c369893506c1)) (q (w 0x9400186d7019a 0x24bc61681248007 0x30ac359884713ba 0x1acc42389dd1a82) (w 0x2e013892f1856 0x112c2c580031235 0x15b452c40238016 0x36447940258286))) (q (q (w 0x30ac00580231236 0xae01388e10006 0x1040658bdd0aa9 0xe8c5a785f502a6) (w 0x17fc2258289162a 0x15543a380d48073 0xa0460f8bdd0dee 0x22dc7a78d050112)) (q (w 0x1cea01dc4f70fa2 0xec14480390a36 0x19e44708929004a 0x10dc18085ff0d0a) (w 0x202c4b688490fa2 0x246c699807f10a2 0x13dc01185290056 0x211c521800b0896)))) (q (q (q (w 0x8e0018c2b0d66 0x9d47a78197163d 0x7474287d30c0a 0x21240118adb124e) (w 0x1fc27b884f1036 0x1acc4238a431a66 0x2c615891b0896 0x7a2011c0270006)) (q (w 0x9401d4039837e 0x1a1401c88e11252 0x212421b83010bfe 0x162c428880b12da) (w 0x112c69f8d3300fe 0x30ac35988471486 0xd6c78a80088073 0xaf40be8b730662))) (q (q (w 0x3112004c44b0746 0x2449389291e9e 0x212401586a90072 0x47448d8d3300fe) (w 0x290c005844b09da 0xc61586b3108e 0x2f3a004c0270046 0x377c0d98033003e)) (q (w 0x103c66382bd056e 0x26144c38129086a 0x190c42d897b0cfe 0x36100800d0746) (w 0x34cc69f82df08d9 0x246c49388b71e9e 0x290c33c800d11c2 0x30ac359884712da))))) (q (q (q (q (w 0x1aa4005844b0006 0xac011811d02ca 0x1042004c0270012 0x1cac03781450c96) (w 0xa640b58c6d0de2 0x2a1419a8fab0972 0x162c01284f704f2 0x238448d88cd1252)) (q (w 0x214440588471486 0x212450d88530e12 0x2c225850b0d66 0x3600480031856) (w 0x31b41f586fb0e51 0x2a1414c816b1a7e 0x211c50d87d31486 0x1acc27b858b1092))) (q (q (w 0x246c4668279066a 0x17fc006863f11c2 0x30ac004800b0896 0x13dc70f400d8006) (w 0x315c1b58c00803f 0x162c69f8c6d0dde 0x2a14225816b1236 0x1c5439787648047)) (q (w 0xdac0a283d30626 0x83c32582170412 0x2a1461b801f0046 0x1e5457c8a430e12) (w 0x213c42388531436 0x7435880471092 0x23344938279066a 0x30ac00688e11236)))) (q (q (q (w 0x2c22580030a16 0x100a001c0270012 0x204052400984f6 0x294445b400b80c6) (w 0x1c42006c8e1125e 0x362c49e802104c2 0x23cc4818c7f1aaa 0x213c57c88e11252)) (q (w 0x1abc497884713ba 0x7e00180270096 0xa0460f8d1303d5 0x212450d82770b42) (w 0x1c244238a4312da 0x240a010c6b310a6 0x193473b40238006 0xfc05d8051013e))) (q (q (w 0x1a6a012c67d0cf6 0x2784583402b84be 0x2cc01f403391e6 0x9633e867b004a) (w 0x2abc5088c130cd5 0x21418284230d3e 0xdc4138025124e 0x18fc3638d8b1a82)) (q (w 0x277440d87c51436 0x21244f2884f15f2 0x8c46688f3108e 0xddc1b7837908e6) (w 0x7c019804b06ea 0x7e013892f11c2 0x96497801d00b1 0x160400b806b1899))))))))) (q (q (q (q (q (q (q (w 0x10dc0e3802d110a 0x5c0228eae802f 0x24f438f83670e1a 0x1cfc6aa800d0dc2) (w 0x214457c89dd1b16 0x30ac359884f108e 0x9c49788e11206 0x9f41db8166801b)) (q (w 0x1b844ed86051856 0x23844938a2b1aaa 0x2be440d89dd0d2e 0x212442788471436) (w 0x24bc00e8e850d5e 0x632006c00d004e 0xa7c13d84df10d2 0x30c403687590faa))) (q (q (w 0x1c444ae871b01f2 0x197c6aa8d8b127a 0x286c4f289290cc2 0x27744278af91092) (w 0x10dc01386b3108e 0x9c615890311c2 0xc2e2801f001a 0xb445b400d925e)) (q (w 0x3200bc2cd110a 0x344015400d95b6 0x7400b80448057 0x284c3578abb0d66) (w 0x23845e086e110da 0x24bc013800d003e 0x100411a8698801b 0x15bc67486490b3a)))) (q (q (q (w 0x22432f846b00fa 0x27947d980211a26 0x213c57c88210fa2 0x1684429870912da) (w 0x30c414088471486 0x1acc4248a1b04ee 0x1bdc0448404802f 0x9dc142873d0bd6)) (q (w 0x86674825e803f 0xb605d80b30185 0x344978c2b12fd 0x15dc2ad400d804e) (w 0xde2e988c28067 0x27465484390119 0x162c69f8d331556 0xe62b3850f0a22))) (q (q (w 0x5c45b403b8b22 0x112c2788c2b1252 0x19e4461836711c2 0x3e3200bc00d0046) (w 0x10747428c2b003a 0x5c00686dd0006 0x1062788f82807b 0x249c57b89c90a19)) (q (w 0x1ad44238a43116e 0x231c3e94043803a 0x2b6c5958042808f 0x34615844b007a) (w 0x11c4244017802e 0xdc742844b0006 0x24d406688cd04f2 0x7435a800d002e))))) (q (q (q (q (w 0x346158017006e 0x24c48d4017804e 0x32a401985a6806f 0x143c2c58d3f19c6) (w 0x290c01ec56709aa 0x17fc428880b108e 0x21244f2844b1236 0x231c61589030d66)) (q (w 0x1cf424d40438896 0xb7c5e1871f008f 0x249c2b3859109aa 0x238448d8f4f116e) (w 0x202c021890309e2 0x2124423885112da 0xc615844b0d66 0xea021c017001a))) (q (q (w 0x27943e88a431016 0x1acc424884710a2 0xfec01188e11236 0x3422580030bfe) (w 0x10c15080171856 0xcc0d287348007 0x162c6998a7f1952 0x159c26a84f10a1e)) (q (w 0x213c40d82a1003a 0x164449388471486 0x159c5e188511016 0x21244f2891b1842) (w 0x8c021844b0d66 0x3400b8c2b0006 0x18f2001c02711c2 0x8bc6b789ef01c2)))) (q (q (q (w 0x2fac04b86d30dae 0x1aca006c00316fa 0xc5be80570cc6 0x1abc079800c802f) (w 0x242c0f040238096 0xce07880651c9e 0x2df401185331d62 0x356a011c0170006)) (q (w 0x8c012403b89ee 0x20c4b7400d801a 0x4c03c80a70296 0x8e5be80028027) (w 0x38a012cbeb0005 0x146d986d3094a 0x16240118eab05ce 0xc37086df06ce))) (q (q (w 0x1acc42389dd000b 0x77c33a4043802e 0x18cc1e780190216 0x221450984730006) (w 0x2f3416e886d0372 0x10c15f8025000a 0x5e4c48005802e 0x1fc50985b908e5)) (q (w 0x35042ac888510da 0x2df40028eab05ba 0x164978003002e 0x13bc5fb80231199) (w 0x1abc4248e851206 0x2fac002801d001a 0x3a0400d40058006 0x2ec01f400d800a)))))) (q (q (q (q (q (w 0x1ada00bc1170186 0x3b4541401b81da 0x11da011c005110a 0x246a021c9271d02) (w 0x3dc077404f800a 0x137401887031592 0xd9c6c680eb151e 0x213c57c81c7076a)) (q (w 0x289c357884713ba 0x26c357884713ba 0x353402286ae8063 0x11dc43689271426) (w 0xa42028ce810dbe 0x12c07580190052 0xba40dc80310c36 0x14446680a10086))) (q (q (w 0x140018023009e 0x112a002c92f001a 0x211c45b8a43085e 0xc49f891b0d66) (w 0x23ca006c057000a 0x8e369865b01fe 0x8c319853b001d 0xd5c48d800d05e6)) (q (w 0x360028003127e 0x7402b89930895 0x3e5be8b2b1d0a 0x140018beb001a) (w 0xa642768cb4801b 0x240a011ca1b0fa6 0x2794521880b007a 0x1acc424884710a2)))) (q (q (q (w 0x17fc49f841d1236 0x14001844b0dba 0x1f4a014c00d00ae 0xd3c5958903006e) (w 0xc22586dd083a 0x104481403193ca 0x202c0188e850896 0x21244238a4310a2)) (q (w 0x1402b801d0d62 0xde2de80028063 0x1ad4424841d1f05 0x3a1400e80570dba) (w 0xa40028031006e 0x6e416b400d801a 0xa600182e714ce 0x299c01480251125))) (q (q (w 0x251413740298006 0x9ac678837b0e8a 0x341cc80290c82 0x326a006c003000a) (w 0x22437987b901fe 0xdcc5c28d330fa6 0x22dc4948c1f0502 0x21244238a43179a)) (q (w 0x11448d84f71e9e 0x19e45f18bcd053a 0x112c2ff83570b12 0xa6002800d0006) (w 0x112c5be8b2b0075 0x1400680450006 0xa601480251d0a 0xa449f8037001d))))) (q (q (q (q (w 0x27ca007c003000a 0x1b5c25583331eca 0x1b4c08e804d0cea 0x4b404a8b4f024e) (w 0x3433c8bcd054e 0x1334342803f127e 0xc0078a670732 0x13dc01c8903000a)) (q (w 0x17fc150844b1236 0x1334342803f021a 0x1f444f2800f14ce 0x202c4238a431092) (w 0xc49f829d10a2 0xa6002800d179a 0x8c018c8490539 0x1b5c19989ef0956))) (q (q (w 0x347428bcd0da6 0x3c02a88cd04f2 0x1401280030052 0x10743e980308007) (w 0x15446682790006 0x3c01480251d0a 0x1436e800d179a 0x164968003804e)) (q (w 0x25e45c083ff0025 0x23cc0358a0909de 0x27944b3889f110a 0x290c4ee88491436) (w 0x1abc428873f108e 0xc5e6892d0c5a 0x3e0018e8e801b 0x290c4ee897906c5)))) (q (q (q (w 0x2332009c6b3108e 0xc7a78279000e 0x160c03688ae8047 0x21ac370402586a2) (w 0x1dc1b3888f01ae 0x6e42fb85f51b1a 0xb746a6806501d6 0xa60018057179a)) (q (w 0x362c0108bdb0025 0x21244f2884709de 0x114359884f15f2 0x33044668d4d113e) (w 0x21244fc80011b32 0x24b421b85c50d66 0x1bd408040218006 0x2774660823b070a))) (q (q (w 0x24b4424884713f2 0x3d3c01286b30006 0x24b44978021116e 0x32010c0030052) (w 0x3534494867b00ce 0xe1411c88b71ef2 0x2be41da84ef0026 0x233442389dd109e)) (q (w 0x21244fc8cc10002 0x12c4798967160e 0x24bc0108003125a 0x35345e6400d8b8a) (w 0x4466800d00ae 0x24b44798b071092 0x372006c0030042 0xfc043802f0212))))))) (q (q (q (q (q (q (w 0xff422e84e309ca 0x13bc0088a530832 0x6425b807f00c2 0x15040ac80910b72) (w 0x15c5e682dd110a 0xaa008c00d003a 0xe22009c0350472 0x47c3cd80130202)) (q (w 0x8ec50c86f50dbe 0x27740008d991982 0x24bc49389f915f2 0x21244278847125a) (w 0x171421b80110d62 0xc006801d076a 0x8fc21186088023 0xb1c00540138dc2))) (q (q (w 0x4142228069002a 0xe2434986910e22 0x1e7c3a981150026 0x1bf437a811f0e1a) (w 0x8ec37087130e2e 0x206c4ee873f1982 0x21444fc80010f8a 0x259c424884f108e)) (q (w 0x24bc4938b0708ee 0x74008892d11e6 0xc1da85c5001a 0x290c00f88b68017) (w 0x211c49a871312da 0x199c33483511092 0x256c23086b11086 0x24b4225857109e2)))) (q (q (q (w 0x3ab4087400d8006 0x15c49a80231d0a 0x24fc00e8927001a 0xc005844b125a) (w 0x2640c88b668017 0x313c69b400d88f2 0x27740d78cc10476 0x21244238a1313f2)) (q (w 0x1acc00188e1125a 0x11342b886648023 0xc470892d0022 0x2e481800b1856) (w 0x32008c5e500c9 0xe1436f88b70b1e 0x277450e820d0e22 0x1b341998409108e))) (q (q (w 0xc496884913f2 0x3433c892e801b 0x165c660823b0812 0x324442488cd13f2) (w 0x24b473c891b0d66 0x44239400d8006 0x212442f84ef0526 0x3534466800115be)) (q (w 0x23840068057179a 0x2c4968e790cca 0x211a006c9030006 0x13c4023401186aa) (w 0x4c22580108027 0x1b3411d82950e26 0x21244f289f918a6 0x249c35781dd12ce))))) (q (q (q (q (w 0x2c4968e791236 0x240c001800d003a 0x363198a728017 0xa7a005c00b004d) (w 0x5a008c0fb01fa 0x4e33e8c770166 0x56333857312b5 0x10241a88e6513c5)) (q (w 0x2c2858ead1d7a 0x1ac442489f91982 0x233200fc003008a 0x7c08d80218026) (w 0x2c4c480970b8a 0x11400d401f800a 0x2ac75e401b803e 0x212424a89f91982))) (q (q (w 0x3ab4358895b13c6 0xcc79e401f8006 0x330402440239782 0x208432286490bde) (w 0x119c359884913f2 0x16a40118301018a 0x1b7c3708c4f0b12 0x14cc4948ead012e)) (q (w 0x6c2e2801f0096 0x2c2858989000a 0x8200fc9ed0006 0x25c35888490002) (w 0x7c0058989000a 0x2f0401989648043 0x14cc04b86e10026 0x25c00940238096)))) (q (q (q (w 0x21ac01140138016 0x8400988cd0002 0x144c4800b003e 0x4e497897f0036) (w 0x27c44fc893f001d 0x3e00986790026 0x3c48d856b0679 0xc009844b125a)) (q (w 0x16ba007c0130cf2 0x2774058870f069a 0x184a009c6b1108e 0x25c062401b9306) (w 0x27c0ff801a803f 0x25c00f80170152 0x212400088cd1a82 0x33c4948a1906ce))) (q (q (w 0x211c4ee86df0b12 0x249c497892d12a2 0x17ec02e401b8006 0x440608ddd030e) (w 0x5c06180a90536 0x4c04b801f0b0a 0x3c1449e89630cce 0x16245cd801b11c2)) (q (w 0x24bc06786df1252 0x286c00e800b0a16 0x214c384884713ba 0x446689f91982) (w 0x3c49389511092 0x28c2008c003125a 0x15ac6998a5917e6 0x211c52187d11236)))))) (q (q (q (q (q (w 0x1d2400088511016 0x27e466089950dfa 0x5449389511092 0x3c00e80110896) (w 0x992009c003125a 0x227c47989490116 0x11c34e81210112 0x22dc7a789570e7a)) (q (w 0x25b4427881b0016 0x265438988471486 0x27e4660801d002a 0x2544424801309ee) (w 0x112c496800f124e 0x1a00bc0030022 0x44668017115a 0x3c49389511092))) (q (q (w 0xc0098011125a 0x98c1628148802f 0xa5c02383cb1c32 0x13dc503800912ae) (w 0x5c4708eb712c6 0x1bf43a980130b8a 0x112c00a89950e26 0x206c3848cc10022)) (q (w 0x213c42989f91436 0x249c00e89511092 0x26001800f125a 0x229a008c00311a9) (w 0xc47d40138006 0x6e0018922802b 0xf3200fc0031119 0xc46e40218006)))) (q (q (q (w 0x1e00180068047 0x3632001c00301ad 0x24013402581d6 0x4e6118012805f) (w 0xbe01782dd1109 0x2332018c043125d 0xce35788490002 0x25ea00ec005003a)) (q (w 0x7400382891672 0x15c004401d8062 0xfa00ec02f003a 0xca016c02d01ea) (w 0x3144016402f8c3a 0x740058929012e 0xbc5e682bf019e 0xb6226800900ae))) (q (q (w 0xac52082551a3d 0x14c420c842900b6 0x64660899500fe 0x1fa44fc8af90b72) (w 0x21b4435886f11e6 0x35042cf84f712ea 0x742e2800b110a 0xb40178057071a)) (q (w 0x18740048bcd05ba 0x24bc45680068017 0x15c00e802f0016 0x1e00289270012) (w 0x47b580531189 0x3534014892f1092 0x1c00b8057179a 0x5c003802908e6))))) (q (q (q (w 0x21f44248b068003 0x3a001c2dd0006 0x394c71e400b80ae 0x400b8bcd0372) (w 0x66003800b000e 0x1c00b80251799 0xa000c0010732 0x40078bcd1a9a)) (q (w 0x1c0058019000e 0xa40068bcc8003 0x2022001c007002e 0x32145138a350226) (w 0x24bc50e8dc30042 0x189c011809b076a 0x211c4ee884f15f2 0x5458388511016))) (q (q (w 0x36000801b0006 0x38e400880e90025 0x321403f811117c2 0x162c6998a3509ae) (w 0x202c006844b0732 0x211c4288a1b1486 0xc00a8b071092 0x400d83b50136)) (q (w 0xb740074003800e 0x40038003003e 0xca000c0070016 0xa45e68d4d0096) (w 0x1400b8057000e 0x9c0038001127e 0x461580088003 0x4e))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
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
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u56 := (R (R (R Z4149 u50 50) u114 114) u120 120)
  have good : Claims4 f s2304538 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1048,Z1698,Z2610⟩,⟨⟨Z477,Z4023,Z477,Z477⟩,(R u57 Z1231 57),Z1892,(R u119 Z2847 119)⟩,⟨⟨(R u70 Z664 70),Z4115,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,(R u121 Z2098 121),Z3331⟩,⟨(R u65 Z834 65),Z1549,Z2346,Z3568⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3803,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1091 70),Z1752,(R u56 Z2654 56)⟩,⟨⟨Z532,Z4042,Z532,Z532⟩,Z1322,(R u70 Z1935 70),(R u57 Z2928 57)⟩,⟨⟨Z709,Z4144,Z709,Z709⟩,Z1465,(R (R Z2168 u110 110) u122 122),Z3386⟩,⟨Z907,Z1572,(R u43 Z2395 43),Z3613⟩⟩,⟨⟨⟨Z368,Z3840,Z368,Z368⟩,(R u71 Z1139 71),(R Z1821 u44 44),Z2706⟩,⟨⟨Z570,Z4076,Z570,Z570⟩,(R u26 Z1376 26),(R u119 (R u71 Z1994 71) 119),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z752,Z4166,Z752,Z752⟩,Z1490,Z2267,Z3439⟩,⟨Z942,(R Z1612 u64 64),(R Z2433 u107 107),Z3653⟩⟩,⟨⟨⟨Z421,Z3877,Z421,Z421⟩,(R u56 Z1178 56),Z1849,(R u56 Z2757 56)⟩,⟨⟨Z618,(R (R Z4095 u50 50) u114 114),Z618,Z618⟩,Z1393,Z2039,(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64)⟩,⟨(R Z790 u72 72),(R Z1528 u90 90),(R (R Z2326 u110 110) u125 125),Z3501⟩,⟨Z1002,(R u1 Z1647 1),(R Z2486 u128 128),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1063 6),Z1720,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R u43 Z490 43),Z4027,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u121 Z1255 121),Z1905,(R (R u119 Z2854 119) u120 120)⟩,⟨⟨(R u70 Z676 70),Z4120,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1439,(R Z2112 u107 107),Z3339⟩,⟨(R u26 Z847 26),Z1555,Z2382,Z3574⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3823,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1099 70),(R u43 Z1763 43),(R u56 Z2665 56)⟩,⟨⟨(R Z552 u44 44),Z4047,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1339,(R u70 Z1947 70),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z723 71),(R (R Z4148 u50 50) u114 114),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1476 u125 125),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3410⟩,⟨Z916,Z1578,(R u43 Z2401 43),Z3618⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3859,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1148 71),Z1829,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z579,Z4081,Z579,Z579⟩,Z1380,(R u71 Z2002 71),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z761 u8 8),(R u26 Z1494 26),(R Z2272 u107 107),Z3446⟩,⟨Z952,Z1618,Z2444,Z3665⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3881,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1191,Z1858,(R u56 Z2768 56)⟩,⟨⟨(R Z627 u69 69),Z4100,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1407,(R (R Z2061 u72 72) u120 120),(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨(R u1 Z798 1),Z1535,Z2331,Z3512⟩,⟨Z1017,(R u1 Z1655 1),(R u57 Z2502 57),Z3719⟩⟩⟩,⟨⟨⟨⟨Z141,Z3765,Z141,Z141⟩,(R u6 Z1071 6),(R (R Z1742 u66 66) u114 114),(R u119 Z2627 119)⟩,⟨⟨Z506,Z4033,Z506,Z506⟩,(R u121 Z1261 121),(R u6 Z1915 6),(R u56 Z2871 56)⟩,⟨⟨(R u7 Z691 7),(R (R Z4133 u50 50) u114 114),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),(R (R Z2140 u44 44) u58 58),Z3373⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z1563,Z2386,Z3579⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3829,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1105,(R (R Z1794 u67 67) u107 107),Z2682⟩,⟨⟨Z561,Z4066,Z561,Z561⟩,(R Z1348 u59 59),(R u7 Z1962 7),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4153,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1480 u125 125),(R (R u43 Z2196 43) u59 59),Z3422⟩,⟨Z925,Z1585,Z2412,Z3635⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3863,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u119 (R u71 Z1155 71) 119),Z1837,Z2736⟩,⟨⟨Z596,Z4085,Z596,Z596⟩,Z1385,Z2016,(R (R Z3184 u58 58) u64 64)⟩,⟨Z772,(R u26 Z1500 26),(R Z2297 u61 61),Z3471⟩,⟨Z976,Z1634,(R (R Z2460 u44 44) u64 64),Z3684⟩⟩,⟨⟨⟨Z451,Z3885,Z451,Z451⟩,(R (R Z1213 u72 72) u120 120),Z1869,(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u6 Z642 6),Z4105,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1411,(R u57 Z2070 57),Z3318⟩,⟨(R u1 Z808 1),Z1539,Z2335,Z3522⟩,⟨(R Z1027 u5 5),(R u65 Z1673 65),(R Z2511 u50 50),Z3733⟩⟩⟩,⟨⟨⟨⟨Z187,Z3787,Z187,Z187⟩,(R u6 Z1077 6),Z1746,(R Z2644 u123 123)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4037,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R (R u26 Z1292 26) u58 58),(R u6 Z1923 6),(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4139,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1457,(R (R Z2164 u110 110) u122 122),Z3380⟩,⟨Z900,Z1567,Z2390,Z3596⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3833,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),Z1800,(R (R Z2695 u114 114) u120 120)⟩,⟨⟨Z565,Z4071,Z565,Z565⟩,(R Z1372 u123 123),(R u7 Z1976 7),Z3098⟩,⟨⟨Z745,Z4159,Z745,Z745⟩,Z1485,Z2263,Z3432⟩,⟨Z933,Z1595,Z2424,Z3644⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3873,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u56 Z1170 56),Z1842,(R Z2751 u125 125)⟩,⟨⟨(R Z604 u5 5),Z4090,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u26 Z1389 26),(R u56 Z2023 56),(R (R (R Z3208 u110 110) u125 125) u128 128)⟩,⟨Z784,Z1516,Z2317,Z3489⟩,⟨Z996,(R Z1638 u128 128),(R (R Z2482 u110 110) u128 128),Z3696⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),Z4018,(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,(R u57 (R u26 Z1223 26) 57),Z1883,(R u119 Z2843 119)⟩,⟨⟨(R u6 Z650 6),Z4110,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,(R u57 (R u43 Z2078 43) 57),Z3323⟩,⟨(R u65 Z824 65),Z1544,Z2341,Z3545⟩,⟨Z1039,(R u65 Z1684 65),(R u121 Z2531 121),Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1051 u69 69),Z1704,(R (R Z2615 u55 55) u59 59)⟩,⟨⟨(R u43 Z478 43),Z4024,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 Z1232 57),Z1895,(R u119 Z2849 119)⟩,⟨⟨(R u70 Z667 70),(R (R Z4116 u50 50) u114 114),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1429,(R u121 Z2100 121),Z3333⟩,⟨(R u65 Z837 65),Z1550,Z2348,Z3569⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3805,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1093 70),(R u43 Z1754 43),Z2655⟩,⟨⟨Z538,Z4043,Z538,Z538⟩,Z1327,(R u70 Z1938 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z714 71),Z4145,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1466,(R (R Z2169 u110 110) u122 122),Z3388⟩,⟨Z909,Z1573,Z2396,Z3614⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3841,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1142 71),(R Z1823 u44 44),Z2707⟩,⟨⟨Z574,Z4077,Z574,Z574⟩,(R u26 Z1377 26),(R u71 Z1997 71),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z755,Z4167,Z755,Z755⟩,Z1491,Z2268,Z3441⟩,⟨(R Z945 u67 67),(R Z1613 u64 64),(R Z2434 u107 107),Z3654⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3878,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u56 Z1181 56),Z1850,Z2761⟩,⟨⟨Z619,Z4096,Z619,Z619⟩,Z1394,Z2042,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R Z791 u72 72),(R Z1532 u90 90),(R (R Z2327 u110 110) u125 125),Z3505⟩,⟨Z1004,(R u1 Z1649 1),(R (R Z2487 u110 110) u128 128),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1065 6),Z1721,(R (R Z2620 u55 55) u59 59)⟩,⟨⟨(R u43 Z493 43),Z4029,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u121 Z1257 121),(R u6 Z1909 6),(R (R u119 Z2855 119) u120 120)⟩,⟨⟨(R Z682 u110 110),Z4121,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1442,Z2117,Z3341⟩,⟨(R u26 Z856 26),Z1558,(R u43 Z2383 43),Z3575⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3826,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),(R Z1769 u3 3),(R u56 Z2666 56)⟩,⟨⟨(R Z553 u44 44),Z4063,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1344 u59 59),(R u70 Z1950 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z726 71),(R (R Z4150 u50 50) u114 114),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1477 u125 125),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3412⟩,⟨(R Z919 u3 3),Z1579,Z2406,Z3619⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3860,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1150 71),Z1830,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z580,Z4082,Z580,Z580⟩,Z1381,(R u119 (R u71 Z2003 71) 119),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z763 u8 8),Z1496,Z2276,Z3462⟩,⟨Z956,Z1619,(R (R Z2456 u44 44) u64 64),Z3670⟩⟩,⟨⟨⟨(R u26 Z437 26),Z3882,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1194,Z1860,(R Z2778 u50 50)⟩,⟨⟨(R Z628 u69 69),Z4101,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1408,(R (R Z2062 u72 72) u120 120),(R u119 Z3257 119)⟩,⟨(R u1 Z802 1),Z1536,Z2332,Z3517⟩,⟨Z1019,(R u1 Z1656 1),(R u57 Z2503 57),Z3721⟩⟩⟩,⟨⟨⟨⟨Z161,Z3773,Z161,Z161⟩,(R u6 Z1073 6),(R (R Z1743 u66 66) u114 114),Z2630⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4034,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u26 Z1272 26),(R u6 Z1918 6),(R u56 Z2875 56)⟩,⟨⟨(R u7 Z694 7),Z4134,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1453 u61 61),(R (R Z2141 u44 44) u58 58),Z3375⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1564,(R u43 Z2387 43),Z3589⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3830,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1110,(R (R Z1797 u67 67) u107 107),Z2683⟩,⟨⟨Z562,Z4068,Z562,Z562⟩,Z1353,(R u7 Z1965 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4155,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,Z2260,Z3424⟩,⟨Z926,Z1586,Z2416,Z3637⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3864,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u119 (R u71 Z1156 71) 119),Z1839,(R u119 Z2739 119)⟩,⟨⟨Z599,Z4087,Z599,Z599⟩,(R u26 Z1386 26),(R u56 Z2017 56),(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨Z775,Z1509,(R Z2299 u61 61),Z3472⟩,⟨Z977,(R Z1635 u128 128),(R (R Z2461 u44 44) u64 64),Z3688⟩⟩,⟨⟨⟨Z454,Z3886,Z454,Z454⟩,(R (R Z1214 u72 72) u120 120),(R Z1874 u5 5),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u6 Z644 6),(R (R Z4106 u50 50) u114 114),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1418,(R u57 Z2072 57),Z3319⟩,⟨(R u1 Z811 1),Z1540,Z2337,Z3524⟩,⟨Z1032,(R u65 Z1676 65),(R u121 Z2525 121),Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3789,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1079,(R u43 Z1748 43),Z2647⟩,⟨⟨Z527,Z4039,Z527,Z527⟩,(R (R u26 Z1293 26) u58 58),(R u6 Z1924 6),(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨(R u7 Z701 7),(R (R Z4140 u50 50) u114 114),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1459,(R Z2165 u110 110),Z3382⟩,⟨Z902,Z1569,Z2392,Z3608⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3835,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),Z1802,(R (R Z2696 u114 114) u120 120)⟩,⟨⟨Z567,Z4072,Z567,Z567⟩,(R Z1373 u123 123),(R Z1979 u55 55),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z746,Z4160,Z746,Z746⟩,(R u26 Z1486 26),Z2264,Z3433⟩,⟨Z935,Z1608,(R Z2429 u107 107),Z3645⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3874,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u56 Z1172 56),Z1846,Z2753⟩,⟨⟨Z609,Z4091,Z609,Z609⟩,(R u26 Z1390 26),(R u56 Z2025 56),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R Z786 u72 72),Z1517,Z2320,Z3491⟩,⟨Z998,(R Z1639 u128 128),(R Z2483 u110 110),Z3707⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z4019,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R u57 (R u26 Z1225 26) 57),Z1886,(R u119 Z2844 119)⟩,⟨⟨(R u6 Z651 6),Z4111,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1422 u90 90),(R u57 (R u43 Z2080 43) 57),Z3325⟩,⟨(R u65 Z828 65),Z1545,Z2342,Z3563⟩,⟨Z1041,Z1687,(R u121 Z2532 121),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1053 u69 69),(R (R Z1716 u2 2) u50 50),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R u43 Z481 43),(R (R Z4025 u50 50) u114 114),(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 Z1234 57),(R Z1900 u69 69),(R u119 Z2850 119)⟩,⟨⟨(R u70 Z670 70),Z4117,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1430,(R u121 Z2107 121),Z3335⟩,⟨Z840,Z1552,Z2351,Z3570⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3806,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1095 70),(R u43 Z1757 43),Z2656⟩,⟨⟨(R Z550 u44 44),Z4045,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1330,(R u70 Z1941 70),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z720 71),Z4146,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,(R u43 Z2181 43),Z3390⟩,⟨Z911,Z1575,Z2398,Z3615⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3854,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1144 71),(R Z1824 u44 44),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z575,Z4078,Z575,Z575⟩,(R u26 Z1378 26),(R u71 Z1999 71),(R (R Z3104 u122 122) u128 128)⟩,⟨Z758,(R u26 Z1492 26),Z2269,Z3443⟩,⟨(R Z947 u67 67),Z1614,Z2435,Z3656⟩⟩,⟨⟨⟨Z428,Z3879,Z428,Z428⟩,(R Z1184 u8 8),Z1851,Z2762⟩,⟨⟨Z622,Z4097,Z622,Z622⟩,Z1395,Z2048,(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,⟨Z792,(R Z1533 u90 90),(R Z2328 u125 125),Z3509⟩,⟨Z1013,(R u1 Z1650 1),Z2488,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1067 6),Z1724,(R u119 Z2621 119)⟩,⟨⟨(R Z495 u3 3),Z4030,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u121 Z1258 121),(R u6 Z1912 6),(R (R u119 Z2856 119) u120 120)⟩,⟨⟨Z686,Z4122,Z686,Z686⟩,Z1449,Z2124,Z3353⟩,⟨(R (R Z868 u2 2) u50 50),Z1561,Z2384,Z3577⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3827,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),Z1775,Z2667⟩,⟨⟨Z556,Z4064,Z556,Z556⟩,(R Z1345 u59 59),(R Z1952 u110 110),Z3052⟩,⟨⟨(R u71 Z727 71),(R (R Z4151 u50 50) u114 114),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3415⟩,⟨(R Z921 u3 3),Z1581,Z2410,Z3620⟩⟩,⟨⟨⟨Z391,Z3861,Z391,Z391⟩,(R u119 (R u71 Z1152 71) 119),Z1832,(R u119 Z2729 119)⟩,⟨⟨Z586,(R (R Z4083 u50 50) u114 114),Z586,Z586⟩,Z1382,(R u119 (R u71 Z2004 71) 119),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z768,Z1497,Z2280,Z3469⟩,⟨Z969,Z1621,(R Z2457 u44 44),Z3671⟩⟩,⟨⟨⟨(R u26 Z440 26),Z3883,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1200,Z1863,Z2787⟩,⟨⟨(R u6 Z635 6),Z4102,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1409,Z2064,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u1 Z804 1),Z1537,Z2333,Z3519⟩,⟨Z1022,(R u1 Z1659 1),(R u57 Z2505 57),Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3784,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1074 6),(R (R Z1744 u66 66) u114 114),(R u119 Z2632 119)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4035,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R u26 Z1275 26),(R u6 Z1920 6),(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4135,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1454 u61 61),(R Z2142 u58 58),Z3376⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z1565,(R u43 Z2388 43),Z3591⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3831,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1113 7),(R (R Z1798 u67 67) u107 107),Z2693⟩,⟨⟨Z563,Z4069,Z563,Z563⟩,(R Z1370 u123 123),(R u7 Z1967 7),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z735,Z4156,Z735,Z735⟩,(R u26 Z1482 26),Z2261,Z3427⟩,⟨Z928,Z1587,Z2418,Z3641⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3866,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1163,Z1840,(R u119 Z2742 119)⟩,⟨⟨(R Z601 u5 5),Z4088,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1387 26),(R u56 Z2019 56),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z778,Z1510,(R Z2302 u61 61),Z3483⟩,⟨Z991,(R Z1636 u128 128),Z2468,Z3689⟩⟩,⟨⟨⟨Z460,Z4015,Z460,Z460⟩,Z1216,(R Z1875 u5 5),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u6 Z647 6),Z4107,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1419,(R u57 Z2074 57),Z3320⟩,⟨Z814,Z1541,Z2339,Z3530⟩,⟨Z1035,(R u65 Z1679 65),(R u121 Z2528 121),Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3792,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1086 70),Z1749,(R u56 Z2652 56)⟩,⟨⟨Z528,Z4040,Z528,Z528⟩,(R (R u26 Z1294 26) u58 58),(R u6 Z1925 6),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z703 7),Z4141,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1460,(R (R Z2166 u110 110) u122 122),Z3384⟩,⟨Z903,Z1570,(R u43 Z2393 43),Z3609⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3837,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),Z1803,(R (R Z2699 u114 114) u120 120)⟩,⟨⟨Z568,Z4074,Z568,Z568⟩,(R Z1374 u123 123),(R u71 Z1988 71),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z749,Z4161,Z749,Z749⟩,(R u26 Z1487 26),Z2265,Z3434⟩,⟨Z937,(R Z1609 u64 64),(R Z2430 u107 107),Z3651⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3875,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1174,Z1847,(R u56 Z2755 56)⟩,⟨⟨Z610,Z4093,Z610,Z610⟩,(R u26 Z1391 26),(R u56 Z2028 56),Z3211⟩,⟨(R Z787 u72 72),Z1522,(R (R Z2323 u110 110) u125 125),Z3495⟩,⟨Z1000,Z1640,(R (R Z2484 u110 110) u128 128),Z3708⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z4020,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R u57 (R u26 Z1226 26) 57),Z1889,(R u119 Z2845 119)⟩,⟨⟨(R u6 Z653 6),Z4112,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1424 u90 90),(R u57 Z2081 57),Z3327⟩,⟨(R u65 Z830 65),Z1546,Z2343,Z3564⟩,⟨Z1043,Z1693,(R Z2537 u114 114),Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3760,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1060 6),(R (R Z1718 u2 2) u50 50),(R Z2618 u59 59)⟩,⟨⟨(R u43 Z484 43),Z4026,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u57 Z1235 57),(R Z1901 u69 69),(R (R u119 Z2853 119) u120 120)⟩,⟨⟨(R u70 Z673 70),Z4118,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1433,(R u121 Z2109 121),Z3337⟩,⟨Z845,Z1553,Z2353,Z3572⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3816,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1097 70),(R u43 Z1760 43),(R u56 Z2664 56)⟩,⟨⟨(R Z551 u44 44),Z4046,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1336,(R u70 Z1944 70),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z721 71),(R (R Z4147 u50 50) u114 114),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1471,(R u43 Z2188 43),Z3408⟩,⟨Z913,Z1576,(R u43 Z2399 43),Z3616⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3858,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u119 (R u71 Z1146 71) 119),(R Z1825 u44 44),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z578,Z4079,Z578,Z578⟩,(R u26 Z1379 26),(R u119 (R u71 Z2000 71) 119),Z3158⟩,⟨(R Z760 u8 8),(R u26 Z1493 26),(R Z2271 u107 107),Z3445⟩,⟨Z951,Z1616,Z2437,Z3661⟩⟩,⟨⟨⟨(R u26 Z431 26),Z3880,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1190,Z1852,(R u56 Z2767 56)⟩,⟨⟨Z625,Z4099,Z625,Z625⟩,Z1406,(R (R Z2060 u72 72) u120 120),(R (R (R Z3236 u55 55) u59 59) u64 64)⟩,⟨(R u1 Z795 1),Z1534,Z2330,Z3510⟩,⟨Z1015,(R u1 Z1653 1),(R u57 Z2499 57),Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3764,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1069 6),Z1730,Z2624⟩,⟨⟨Z503,Z4031,Z503,Z503⟩,(R u121 Z1260 121),(R u6 Z1914 6),(R (R u119 Z2857 119) u120 120)⟩,⟨⟨(R u7 Z688 7),Z4132,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),(R (R Z2138 u44 44) u58 58),Z3372⟩,⟨Z872,Z1562,Z2385,Z3578⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3828,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1103 70),Z1778,Z2681⟩,⟨⟨Z557,Z4065,Z557,Z557⟩,(R Z1346 u59 59),Z1958,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),(R (R Z4152 u50 50) u114 114),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1479 u125 125),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3417⟩,⟨(R Z924 u3 3),Z1584,Z2411,Z3632⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3862,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1153 71),Z1834,(R u119 Z2730 119)⟩,⟨⟨Z590,Z4084,Z590,Z590⟩,Z1383,Z2011,(R (R Z3183 u58 58) u61 61)⟩,⟨Z771,(R u26 Z1499 26),Z2283,Z3470⟩,⟨Z973,Z1625,(R (R Z2458 u44 44) u64 64),Z3683⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3884,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1212 u72 72) u120 120),Z1866,Z2788⟩,⟨⟨(R u6 Z638 6),Z4104,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1410,(R u57 (R u43 Z2067 43) 57),Z3317⟩,⟨(R u1 Z806 1),Z1538,Z2334,Z3521⟩,⟨(R Z1025 u5 5),(R u65 Z1670 65),(R u57 Z2506 57),Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3786,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1076 6),(R (R Z1745 u66 66) u114 114),(R u119 Z2633 119)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4036,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R (R u26 Z1291 26) u58 58),(R u6 Z1921 6),(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4137,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1455,Z2158,Z3378⟩,⟨Z898,Z1566,(R u43 Z2389 43),Z3593⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3832,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1116 7),Z1799,(R (R Z2694 u114 114) u120 120)⟩,⟨⟨Z564,(R (R Z4070 u50 50) u114 114),Z564,Z564⟩,(R Z1371 u123 123),(R u7 Z1971 7),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z739,Z4157,Z739,Z739⟩,Z1483,Z2262,Z3430⟩,⟨Z929,Z1589,Z2422,Z3642⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3868,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1168,Z1841,Z2745⟩,⟨⟨(R Z602 u5 5),Z4089,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1388 26),Z2022,(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨Z781,Z1511,Z2315,Z3488⟩,⟨Z992,(R Z1637 u128 128),Z2470,Z3690⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z4017,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R u57 (R u26 Z1220 26) 57),Z1880,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u6 Z648 6),Z4108,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1420,(R u57 (R u43 Z2076 43) 57),Z3321⟩,⟨(R u65 Z821 65),Z1543,Z2340,Z3534⟩,⟨Z1037,(R u65 Z1682 65),(R u121 Z2529 121),Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3801,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1089 70),(R u43 Z1751 43),(R u56 Z2653 56)⟩,⟨⟨Z529,(R (R Z4041 u50 50) u114 114),Z529,Z529⟩,(R (R u26 Z1295 26) u58 58),Z1926,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z706 7),Z4142,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1462,(R Z2167 u122 122),Z3385⟩,⟨Z905,Z1571,(R u43 Z2394 43),Z3611⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3839,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1127 7),(R Z1820 u44 44),Z2700⟩,⟨⟨Z569,Z4075,Z569,Z569⟩,Z1375,(R u71 Z1993 71),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z751,Z4165,Z751,Z751⟩,(R u26 Z1488 26),Z2266,Z3437⟩,⟨Z939,(R Z1610 u64 64),(R Z2431 u107 107),Z3652⟩⟩,⟨⟨⟨Z417,Z3876,Z417,Z417⟩,(R u56 Z1176 56),Z1848,(R u56 Z2756 56)⟩,⟨⟨Z616,Z4094,Z616,Z616⟩,Z1392,(R Z2033 u8 8),(R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64)⟩,⟨(R Z789 u72 72),Z1523,(R (R Z2325 u110 110) u125 125),Z3500⟩,⟨Z1001,(R u1 Z1644 1),(R (R Z2485 u110 110) u128 128),Z3710⟩⟩,⟨⟨⟨Z474,Z4021,Z474,Z474⟩,(R u57 Z1229 57),Z1890,(R u119 Z2846 119)⟩,⟨⟨(R u70 Z661 70),Z4114,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1427 u90 90),(R u121 Z2096 121),Z3328⟩,⟨(R u65 Z832 65),Z1547,Z2345,Z3566⟩,⟨Z1045,Z1695,Z2594,Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
