import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 129205167038635) (lf 12953559201) (lf 7047028777)) (node (node (lf 2080579607) (lf 128654940913716) (lf 2080579607) (lf 2080579607)) (lf 3959840803) (lf 8560226109437932765320) (lf 7449944145)) (node (node (lf 6241624093) (lf 136355146301546) (lf 6241624093) (lf 6241624093)) (lf 136902151184565) (lf 5436448841) (lf 3244301)) (node (lf 99517145063587) (lf 139101174472885) (lf 6241869853) (lf 3375425))) (node (node (node (lf 147339658756124) (lf 3219847) (lf 147339658756124) (lf 147339658756124)) (lf 11879686315) (lf 46734143692867) (lf 131407546245323)) (node (node (lf 18143619768329) (lf 109963645616186) (lf 18143619768329) (lf 18143619768329)) (lf 30239992635415) (lf 120410416439491) (lf 16711884985)) (node (lf 2080595991) (lf 33539064487963) (lf 51132995624981) (lf 3211543)) (node (lf 10846928735012546469922) (lf 69823350956087) (lf 139103053766813) (lf 3490121))) (node (node (node (lf 1812127763) (lf 98966247473176) (lf 1812127763) (lf 1812127763)) (lf 7449600047) (lf 5302198343) (lf 139104127639757)) (node (node (lf 7969714099905612644488) (lf 138551351017536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813353) (lf 14027432139) (lf 210015244632126)) (node (lf 2214846489) (lf 104466155389082) (lf 22951903302) (lf 3457315)) (node (lf 89464347826477860678582308) (lf 106115691372703) (lf 23623073824) (lf 3539287))) (node (node (node (lf 10182981046451145187346) (lf 109962437656616) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 4362477609) (lf 12101532530700077006856) (lf 69826438324327)) (node (node (lf 120407194820755) (lf 139652204838996) (lf 120407194820755) (lf 120407194820755)) (lf 66524816023593) (lf 7449731147) (lf 3162371)) (node (lf 2886000675) (lf 68723570810925) (lf 1558296054712647706) (lf 3408183)) (node (lf 6789194545579406164104) (lf 9371806279240076607646) (lf 16040927463) (lf 3359079)))) (node (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (lf 837765199746654370) (lf 4765294659) (lf 128108608430249)) (node (node (lf 10256632915856673923090) (lf 102266795671606) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11363464596172608782356) (lf 1663051) (lf 1657385142991847472)) (node (node (lf 14832345243) (lf 139654620758136) (lf 14832345243) (lf 14832345243)) (lf 106115288604825) (lf 14027440332) (lf 3162383)) (node (lf 98967322140834) (lf 139100905971869) (lf 6241820749) (lf 3522881))) (node (node (node (lf 13691617436) (lf 3441021) (lf 13691617436) (lf 13691617436)) (lf 11879686309) (lf 1459212463857246274) (lf 16040943819)) (node (node (lf 10330428900450345582600) (lf 126456320278586) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 11437260579666835849238) (lf 1053955576194228418) (lf 208915598770268)) (node (lf 10805829783) (lf 11584834534455804051498) (lf 1531274456545771540) (lf 3375385)) (node (lf 127004935774371) (lf 34638576148511) (lf 995415378645057692) (lf 3260747))) (node (node (node (lf 82814444134824463330082835) (lf 109961363914776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819243183) (lf 6912860231) (lf 130307833036972)) (node (node (lf 7969822190145161560200) (lf 1638472) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558553) (lf 14027432133) (lf 17114718399)) (node (lf 4362346525) (lf 35738222026781) (lf 22951804950) (lf 3309863)) (node (lf 101716168335525) (lf 105015911309487) (lf 1925351) (lf 3490139))) (node (node (node (lf 99516339626131) (lf 126455112319016) (lf 99516339626131) (lf 99516339626131)) (lf 106114751766697) (lf 128107668906183) (lf 140203773485287)) (node (node (lf 981871590655615122) (lf 136354072559706) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719541) (lf 14966989007) (lf 3227907)) (node (lf 11208532131) (lf 95509714816837451367415836) (lf 122610379350171) (lf 3522871)) (node (lf 8560118009301034107016) (lf 11806208975238779568160) (lf 15503777959) (lf 3506535)))) (node (node (node (node (lf 40134926082057) (lf 3375481) (lf 40134926082057) (lf 40134926082057)) (lf 1417261) (lf 5570617411) (lf 128108541313192)) (node (node (lf 100615985488019) (lf 119858981978166) (lf 100615985488019) (lf 100615985488019)) (lf 103915996881045) (lf 12175256455500821782594) (lf 2039929)) (node (lf 12684861589) (lf 7084382990303170461848) (lf 6107603027) (lf 3293455)) (node (lf 30239321546787) (lf 9298023808194401632412) (lf 8389369885) (lf 3342661))) (node (node (node (lf 1433759) (lf 3359103) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 117111747322053) (lf 1071986469458493610)) (node (node (lf 119307280507029) (lf 139650460008506) (lf 119307280507029) (lf 119307280507029)) (lf 105015642742935) (lf 5167996997) (lf 1711436585126035516)) (node (lf 12819095707) (lf 105016045559963) (lf 119311307415701) (lf 3162395)) (node (lf 100617059360931) (lf 69823216672815) (lf 140202699612367) (lf 3424597))) (node (node (node (lf 84672462880915) (lf 126454038577176) (lf 84672462880915) (lf 84672462880915)) (lf 16040452267) (lf 127007486189767) (lf 8523735147)) (node (node (lf 10404224882845128286226) (lf 138551887888456) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279136281) (lf 15906480325) (lf 17114833089)) (node (lf 106113677893785) (lf 68723570860085) (lf 136903761928345) (lf 3244331)) (node (lf 128105521160359) (lf 140200551866527) (lf 1925283) (lf 3318163))) (node (node (node (lf 117108525703317) (lf 100067638165556) (lf 117108525703317) (lf 117108525703317)) (lf 105564995944616) (lf 119310502109321) (lf 140203773452463)) (node (node (lf 1946378261) (lf 1917034) (lf 1946378261) (lf 1946378261)) (lf 106115288719529) (lf 16040714443) (lf 3449251)) (node (lf 1368227) (lf 139101174472891) (lf 122060556427418) (lf 3391803)) (node (lf 32438747488291) (lf 12953575613) (lf 8121032807) (lf 3457387)))) (node (node (node (node (lf 13423018121) (lf 3473785) (lf 13423018121) (lf 13423018121)) (lf 7315267629) (lf 13624729795) (lf 1630363545496281162)) (node (node (lf 100066162565266) (lf 136351656640566) (lf 100066162565266) (lf 100066162565266)) (lf 103366241058964) (lf 129206509478091) (lf 206716307046456)) (node (lf 1302559) (lf 9150449853405299277976) (lf 680003) (lf 3195157)) (node (lf 56628540153895) (lf 35738356244527) (lf 121510733455565) (lf 3375433))) (node (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 116561924366530) (lf 7315742765)) (node (node (lf 101715094446217) (lf 1572928) (lf 101715094446217) (lf 101715094446217)) (lf 855785096552431766) (lf 7315529805) (lf 16980353213)) (node (lf 14966841503) (lf 104466222637226) (lf 118761551593620) (lf 3178785)) (node (lf 1035923583082487970) (lf 106115691405487) (lf 139652943790238) (lf 3408215))) (node (node (node (lf 29139004497941) (lf 139648178307096) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 1646665) (lf 7449927759)) (node (node (lf 102814874558611) (lf 126458065109076) (lf 102814874558611) (lf 102814874558611)) (lf 31339638497305) (lf 5436465227) (lf 139654890193088)) (node (lf 105563922071704) (lf 35738221977629) (lf 136354006106264) (lf 3391797)) (node (lf 101716705222793) (lf 9371810785588751548590) (lf 1612349146718330950) (lf 3473761))) (node (node (node (lf 954848893111279762) (lf 116560312827956) (lf 954848893111279762) (lf 954848893111279762)) (lf 3557187603) (lf 128107132035209) (lf 1144045712696787118)) (node (node (lf 4093911069) (lf 128658296356966) (lf 4093911069) (lf 4093911069)) (lf 136901614297257) (lf 1712209) (lf 3383707)) (node (lf 29140078370853) (lf 139100906021037) (lf 1810525) (lf 3277117)) (node (lf 102816082665643) (lf 12953575601) (lf 66527500754985) (lf 3375473))))) (node (node (node (node (node (lf 548883) (lf 3506545) (lf 548883) (lf 548883)) (lf 102816082649251) (lf 12953460897) (lf 66527500509225)) (node (node (lf 3691192343) (lf 136351522422836) (lf 3691192343) (lf 3691192343)) (lf 3959840787) (lf 8560262138234951729288) (lf 1657385143260479568)) (node (node (lf 10805813403) (lf 138554169589866) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 663629) (lf 3260685)) (node (lf 99517413499043) (lf 139101174472877) (lf 68725718605909) (lf 3408193))) (node (node (node (lf 1417373) (lf 3375485) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 46734412128323) (lf 15906726091)) (node (node (lf 10330428900450345598996) (lf 116560715481146) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11437260579666835947558) (lf 129207314800843) (lf 136904835801273)) (node (lf 4228112411) (lf 34638576115755) (lf 46734814781461) (lf 3227927)) (node (lf 10847144907794660253730) (lf 69823350956079) (lf 139103053717709) (lf 3162443))) (node (node (node (lf 5570224147) (lf 100065759117336) (lf 5570224147) (lf 5570224147)) (lf 91277957943850287122169894) (lf 6912811079) (lf 139104127639725)) (node (node (lf 7969822190145161576596) (lf 139650862661696) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813337) (lf 13758980293) (lf 25636626494)) (node (lf 4362346527) (lf 1548349) (lf 188021991850006) (lf 3227941)) (node (lf 89464347826474012186542088) (lf 140200686117047) (lf 193520221159456) (lf 3359067))) (node (node (node (lf 10182981059645553156114) (lf 116559507521576) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 97318524526761) (lf 119310502125765) (lf 69826438291535)) (node (node (lf 120409073901723) (lf 1785946) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023577) (lf 7449731143) (lf 3187075)) (node (lf 3422871587) (lf 68723570810909) (lf 12765561280206010400794) (lf 3424567)) (node (lf 8560118009301034123428) (lf 1581121) (lf 15638257831) (lf 3408231)))) (node (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 5033730115) (lf 136904835670185)) (node (node (lf 87421443301523) (lf 105565330604086) (lf 87421443301523) (lf 87421443301523)) (lf 11363446580124630417428) (lf 58829979623499) (lf 1657384043480219696)) (node (node (lf 10805813397) (lf 139654889193596) (lf 10805813397) (lf 10805813397)) (lf 136902151184553) (lf 14027440328) (lf 3211535)) (node (lf 98967590576290) (lf 7084401006900703232156) (lf 8389369941) (lf 3547567))) (node (node (node (lf 647199) (lf 3473789) (lf 647199) (lf 647199)) (lf 12685025453) (lf 112713432342723) (lf 16040943787)) (node (node (lf 88520954929301) (lf 128655343566906) (lf 88520954929301) (lf 88520954929301)) (lf 11437260579116744491030) (lf 1053962173263995074) (lf 208915598770236)) (node (lf 12819112095) (lf 11584834534455804051482) (lf 1531270608053633044) (lf 3424537)) (node (lf 100617059377319) (lf 69823216705591) (lf 1135028616763703452) (lf 3342667))) (node (node (node (lf 10134659219) (lf 116558433779736) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 12027736546106405347394) (lf 138554371571884)) (node (node (lf 1269787) (lf 126457259802696) (lf 1269787) (lf 1269787)) (lf 66524816023607) (lf 14832771277) (lf 17114587327)) (node (lf 4362346521) (lf 68723839311931) (lf 136903762026697) (lf 3457321)) (node (lf 92919941079177) (lf 105015911309471) (lf 1892547) (lf 3178845))) (node (node (node (lf 117108525670547) (lf 128654135607336) (lf 117108525670547) (lf 117108525670547)) (lf 97318457409704) (lf 119310502125705) (lf 140203773485263)) (node (node (lf 981886983818403986) (lf 138553095848026) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107974313) (lf 16040730831) (lf 3326211)) (node (lf 11476967587) (lf 106115557187765) (lf 121510733373595) (lf 3178809)) (node (lf 1400875) (lf 11806208975238511067168) (lf 131407143297191) (lf 3539303)))) (node (node (node (node (lf 145138219417609) (lf 3408249) (lf 145138219417609) (lf 145138219417609)) (lf 3020251173) (lf 13356277955) (lf 136355079848104)) (node (node (lf 86871620378770) (lf 1490998) (lf 86871620378770) (lf 86871620378770)) (lf 103366442524836) (lf 12175328513094859710530) (lf 25233924200)) (node (lf 14832345237) (lf 9150449853405433594024) (lf 5704933443) (lf 3326223)) (node (lf 56627600613411) (lf 9298023808193998979228) (lf 68725718556749) (lf 3162439))) (node (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (lf 15906349229) (lf 954875284611965122) (lf 1941613)) (node (node (lf 119307280507017) (lf 109964048269376) (lf 119307280507017) (lf 119307280507017)) (lf 104465954168998) (lf 7315497035) (lf 1711436585126035516)) (node (lf 14966579355) (lf 103916399583387) (lf 121510330671253) (lf 3195163)) (node (lf 127005875298467) (lf 69823216672799) (lf 140202699612319) (lf 3490133))) (node (node (node (lf 1220629) (lf 128653061865496) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 113263121064130) (lf 7449960527)) (node (node (lf 10404368998033204142098) (lf 139651399532616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953542185) (lf 15906611405) (lf 17114800321)) (node (lf 88521290514584) (lf 68723570860077) (lf 136354006204616) (lf 3309867)) (node (lf 128104984289445) (lf 140200551833775) (lf 128658297077922) (lf 3375457))) (node (node (node (lf 117110136316053) (lf 102266661453876) (lf 117110136316053) (lf 117110136316053)) (lf 3691421747) (lf 128106595131529) (lf 1144045712696983758)) (node (node (lf 4093878299) (lf 2031736) (lf 4093878299) (lf 4093878299)) (lf 106115288719513) (lf 14966972615) (lf 3482023)) (node (lf 1400995) (lf 103916399665325) (lf 999920078253801626) (lf 3440955)) (node (lf 58827831894059) (lf 106115691389105) (lf 7047274569) (lf 3309933)))) (node (node (node (node (lf 13423149193) (lf 3506553) (lf 13423149193) (lf 13423149193)) (lf 4094009381) (lf 1630403) (lf 1630363545496281130)) (node (node (lf 1253401) (lf 138550679928886) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 120410282221763) (lf 206716307046456)) (node (lf 2214846491) (lf 1531963) (lf 679955) (lf 3227925)) (node (lf 56628003266595) (lf 35738356244511) (lf 139103053766869) (lf 3408201))) (node (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (lf 4228243499) (lf 116561924391109) (lf 8389501005)) (node (node (lf 119307280490633) (lf 126456722931776) (lf 119307280490633) (lf 119307280490633)) (lf 104465886920854) (lf 6241755205) (lf 139104060407996)) (node (lf 8191210140627843104918) (lf 104466222637210) (lf 120960574849172) (lf 3211553)) (node (lf 1035927981531652258) (lf 106115691405471) (lf 139652943691934) (lf 3424599))) (node (node (node (lf 46732801155093) (lf 98967321215016) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 44535120453701) (lf 7449927727)) (node (node (lf 120407060603027) (lf 128657088397396) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119913) (lf 5436465223) (lf 17047716032)) (node (lf 1335331) (lf 68723839311925) (lf 1794139) (lf 3424565)) (node (lf 128105521225897) (lf 9371810785588751548574) (lf 1612349146718330918) (lf 3490145))) (node (node (node (lf 954862087519248530) (lf 119858847760436) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959873587) (lf 128107668906121) (lf 1144045712428351662)) (node (node (lf 6241394717) (lf 136354877866086) (lf 6241394717) (lf 6241394717)) (lf 136901614297241) (lf 5436465225) (lf 3227913)) (node (lf 1315075283132653602) (lf 139100906021021) (lf 6241869909) (lf 3162431)) (node (lf 129204361732267) (lf 12953575585) (lf 57731273269289) (lf 3408241))))) (node (node (node (node (node (lf 141841429446674) (lf 3359091) (lf 141841429446674) (lf 141841429446674)) (lf 129205167055019) (lf 7121298999747529801888) (lf 136904835915977)) (node (node (lf 3691175955) (lf 138550545711156) (lf 3691175955) (lf 3691175955)) (lf 1482805) (lf 8560262142083443769480) (lf 1657385143260479536)) (node (node (lf 10537361557) (lf 139653681234026) (lf 10537361557) (lf 10537361557)) (lf 136901614280873) (lf 663625) (lf 3293453)) (node (lf 99517413531813) (lf 139101174472861) (lf 68725718605901) (lf 3440961))) (node (node (node (lf 1679517) (lf 3391869) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 46734412161093) (lf 15906726059)) (node (node (lf 10330428896601853558792) (lf 119859250413626) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11437260579666835947542) (lf 129207314768067) (lf 136904768684216)) (node (lf 4228112407) (lf 32439015923739) (lf 51132995510293) (lf 3277079)) (node (lf 96218610196643) (lf 69823350956063) (lf 139103053717661) (lf 3195211))) (node (node (node (lf 3422773267) (lf 102264782405656) (lf 3422773267) (lf 3422773267)) (lf 11879702699) (lf 5302181955) (lf 138554371817676)) (node (node (lf 7969822186296669536392) (lf 116561655005256) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136309) (lf 14832738507) (lf 210015244632126)) (node (lf 35736342732825) (lf 35738222026805) (lf 22951903254) (lf 3309861)) (node (lf 89464347826477860678582280) (lf 140200686117039) (lf 23622975520) (lf 3391835))) (node (node (node (lf 99516071190675) (lf 119858042454056) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783085) (lf 128106595147973) (lf 69826438291503)) (node (node (lf 120409073868947) (lf 126458467762266) (lf 120409073868947) (lf 120409073868947)) (lf 66524279021593) (lf 14027448523) (lf 3195139)) (node (lf 3422904355) (lf 95507501207548606221221916) (lf 1558295504352788506) (lf 3473719)) (node (lf 8560118005452542083208) (lf 35738356162593) (lf 131407277777063) (lf 3424615)))) (node (node (node (node (lf 13020446866) (lf 3539315) (lf 13020446866) (lf 13020446866)) (lf 1053944578930204834) (lf 5570601027) (lf 136355080093896)) (node (node (lf 100615582834835) (lf 109963377180726) (lf 100615582834835) (lf 100615582834835)) (lf 11363464594523139899412) (lf 58829979639883) (lf 679987)) (node (lf 12684894365) (lf 136902151184537) (lf 14027423944) (lf 3244303)) (node (lf 98967590600869) (lf 9298023808194401697964) (lf 6241820701) (lf 3178821))) (node (node (node (lf 647215) (lf 3506557) (lf 647215) (lf 647215)) (lf 15906250925) (lf 117111478853827) (lf 131407411765419)) (node (node (lf 84122774184073) (lf 136351925076026) (lf 84122774184073) (lf 84122774184073)) (lf 105015777091751) (lf 1679437) (lf 208915598639164)) (node (lf 14966595743) (lf 11584825526706189451290) (lf 121510599237829) (lf 3490073)) (node (lf 127005338443943) (lf 69823216705583) (lf 1135028616763637916) (lf 3375445))) (node (node (node (lf 10403094675) (lf 119856968712216) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 113812943986883) (lf 1957999)) (node (node (lf 50031738724379) (lf 128656283091016) (lf 50031738724379) (lf 50031738724379)) (lf 31339772715033) (lf 15906513101) (lf 140203706269886)) (node (lf 10625612834976808796184) (lf 33539064504365) (lf 119311307448473) (lf 3162411)) (node (lf 128104447402149) (lf 140200551866551) (lf 1892515) (lf 3244381))) (node (node (node (lf 117110136283283) (lf 138549740404776) (lf 117110136283283) (lf 117110136283283)) (lf 105564995961004) (lf 128107132035269) (lf 140203773485231)) (node (node (lf 1286173) (lf 139652607492186) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 13893198023) (lf 3350935)) (node (lf 1351843) (lf 106115557187757) (lf 122610245001371) (lf 3309881)) (node (lf 32438613270563) (lf 11806208974138999439392) (lf 1071984270166769830) (lf 3359083)))) (node (node (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 13624713411) (lf 1925227)) (node (node (lf 100065759912082) (lf 126456051843126) (lf 100065759912082) (lf 100065759912082)) (lf 103366442524820) (lf 113813212455107) (lf 206716307046456)) (node (lf 14832607389) (lf 9150449853405433594008) (lf 5704933395) (lf 3522835)) (node (lf 30239724216359) (lf 1564735) (lf 68725718556701) (lf 3227975))) (node (node (node (lf 1695919) (lf 3408255) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 112163609419970) (lf 8389501035)) (node (node (lf 119309428007063) (lf 116561118134336) (lf 119309428007063) (lf 119309428007063)) (lf 104465954168982) (lf 5436448837) (lf 16980484317)) (node (lf 12819095703) (lf 105015911211163) (lf 120960776315076) (lf 3244315)) (node (lf 127005875364007) (lf 96111964126363120197550110) (lf 139652943790286) (lf 3539285))) (node (node (node (lf 29138736029715) (lf 136349643374616) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 126457260597442) (lf 7449960495)) (node (node (lf 10404369013426501156891) (lf 119860995244116) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737953542169) (lf 8707854109071898132676) (lf 16980582593)) (node (lf 105563922088092) (lf 68723570860061) (lf 119311240331416) (lf 3457327)) (node (lf 128105521160357) (lf 140200551833759) (lf 1892455) (lf 3408225))) (node (node (node (lf 117110136348821) (lf 105565196386356) (lf 117110136348821) (lf 117110136348821)) (lf 3959857203) (lf 128107668971721) (lf 1144045712696983726)) (node (node (lf 6241361947) (lf 2064508) (lf 6241361947) (lf 6241361947)) (lf 136902151184567) (lf 16040845519) (lf 3514795)) (node (lf 1351717) (lf 103916399665309) (lf 120960977551514) (lf 3506491)) (node (lf 58827831861283) (lf 12953575609) (lf 7047274537) (lf 3285391)))) (node (node (node (node (lf 368669) (lf 3539321) (lf 368669) (lf 368669)) (lf 7315234853) (lf 1663171) (lf 1630362445917274154)) (node (node (lf 18143619768341) (lf 139650191573046) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 129206375243971) (lf 16712016089)) (node (lf 2214846487) (lf 34638710399027) (lf 6107586627) (lf 3277077)) (node (lf 56628540137507) (lf 69823350956091) (lf 121510733455517) (lf 3424585))) (node (node (node (lf 1812111379) (lf 3539327) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 1630279) (lf 8389500973)) (node (node (lf 119309428007061) (lf 128655746220096) (lf 119309428007061) (lf 119309428007061)) (lf 1515577) (lf 7315497029) (lf 2089087)) (node (lf 1318945) (lf 855787295844155546) (lf 990910679573102740) (lf 3277089)) (node (lf 1384489) (lf 140200686117051) (lf 6241787937) (lf 3473751))) (node (node (node (lf 46732801187861) (lf 100066832859176) (lf 46732801187861) (lf 46732801187861)) (lf 4362477615) (lf 12101532530700077023300) (lf 8523735119)) (node (node (lf 120409073885339) (lf 136353669906516) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119897) (lf 7449747535) (lf 17047683264)) (node (lf 2617548835) (lf 68723839311917) (lf 51133398278171) (lf 3506485)) (node (lf 128104984289417) (lf 9371810785588751483038) (lf 1612345848116068390) (lf 3514795))) (node (node (node (lf 1237015) (lf 1474612) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 8560262142083443769540) (lf 7449976913)) (node (node (lf 4093878293) (lf 138553901154406) (lf 4093878293) (lf 4093878293)) (lf 106115288703145) (lf 663631) (lf 3178765)) (node (lf 1315079681447600162) (lf 106115557138605) (lf 6241869901) (lf 3277119)) (node (lf 102815948431523) (lf 12953559225) (lf 8121032777) (lf 3441009))))) (node (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 1597507) (lf 136904835915945)) (node (node (lf 3691241495) (lf 139650057355316) (lf 3691241495) (lf 3691241495)) (lf 11363464596172608782372) (lf 8560262142083443753096) (lf 1657385143260282928)) (node (node (lf 12684861595) (lf 138555109113976) (lf 12684861595) (lf 12684861595)) (lf 136901614280857) (lf 114912858317001) (lf 3326221)) (node (lf 94569275629730) (lf 139100905971885) (lf 68725718605853) (lf 3506497))) (node (node (node (lf 1679533) (lf 3416479) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 1459208065542299714) (lf 130307900137643)) (node (node (lf 10330428900450345598984) (lf 1523770) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11437233557518980268054) (lf 981897982156300482) (lf 2072701)) (node (lf 10805829787) (lf 94902964506261946789871642) (lf 1531274456545771588) (lf 3326231)) (node (lf 100616656707747) (lf 34638576148527) (lf 1135028616763703500) (lf 3244363))) (node (node (node (lf 5570256915) (lf 105563317338136) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 6912794691) (lf 138554371817644)) (node (node (lf 7969822190145161576584) (lf 119860189937736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558569) (lf 15906480331) (lf 17114718431)) (node (lf 2214830105) (lf 35738222026797) (lf 188021991850006) (lf 3211559)) (node (lf 97318121824421) (lf 140200686117023) (lf 193520221159456) (lf 3440987))) (node (node (node (lf 117108257235091) (lf 1376296) (lf 117108257235091) (lf 117108257235091)) (lf 106114751783081) (lf 110514274869385) (lf 110621361574202983892762670)) (node (node (lf 837756402579759250) (lf 128657491050586) (lf 837756402579759250) (lf 837756402579759250)) (lf 94298575369917379513745432) (lf 14027448519) (lf 3219847)) (node (lf 10699336765825203077155) (lf 95509714830349899919622172) (lf 122610379350219) (lf 3506487)) (node (lf 8560118009301034123400) (lf 11806208975238779568176) (lf 16040911015) (lf 3457383)))) (node (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 5033746499) (lf 136355080093864)) (node (node (lf 100615985504407) (lf 116560447045686) (lf 100615985504407) (lf 100615985504407)) (lf 103916265447573) (lf 58829979607107) (lf 24830951474)) (node (lf 14832378013) (lf 136901614182553) (lf 696403) (lf 3260687)) (node (lf 1368103) (lf 9298023808194401697948) (lf 8389369933) (lf 3227973))) (node (node (node (lf 148439304618014) (lf 3539325) (lf 148439304618014) (lf 148439304618014)) (lf 12684992677) (lf 117111747289283) (lf 15772246187)) (node (node (lf 101715094462613) (lf 138550948364346) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091735) (lf 5436448843) (lf 1711436585126035516)) (node (lf 10671579287) (lf 105016045559979) (lf 121510599237781) (lf 3522841)) (node (lf 127005875314855) (lf 69823216705567) (lf 1135028616360984732) (lf 3391829))) (node (node (node (lf 10403111059) (lf 1245208) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 127007083520195) (lf 7449960551)) (node (node (lf 50031738707987) (lf 136352864600136) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136297) (lf 14832738501) (lf 17114833145)) (node (lf 106113677910169) (lf 33539064504349) (lf 136903762026649) (lf 3195179)) (node (lf 101716168335497) (lf 140200551866543) (lf 1925315) (lf 3342685))) (node (node (node (lf 99516339658901) (lf 139649252048936) (lf 99516339658901) (lf 99516339658901)) (lf 105564995961000) (lf 128107668906181) (lf 140203773452495)) (node (node (lf 2214830107) (lf 1884262) (lf 2214830107) (lf 2214830107)) (lf 136901614297269) (lf 14966972619) (lf 3416479)) (node (lf 11476983971) (lf 106115557187741) (lf 122060556427466) (lf 3359035)) (node (lf 58827831877675) (lf 106115691421881) (lf 1908841) (lf 3391851)))) (node (node (node (node (lf 11275534473) (lf 3449251) (lf 11275534473) (lf 11275534473)) (lf 4094042157) (lf 1614019) (lf 61030211084363)) (node (node (lf 100066162573463) (lf 128655075131446) (lf 100066162573463) (lf 100066162573463)) (lf 101167217803412) (lf 120410416455883) (lf 25233924152)) (node (lf 8117414157133615939732) (lf 9150449853405433495704) (lf 745555) (lf 3178773)) (node (lf 56628003282983) (lf 35738356244535) (lf 105181121517887267174711324) (lf 3342663))) (node (node (node (lf 13825851550) (lf 3441023) (lf 13825851550) (lf 13825851550)) (lf 1433647) (lf 116561655931074) (lf 7315742797)) (node (node (lf 119307817394325) (lf 119859653066816) (lf 119307817394325) (lf 119307817394325)) (lf 101167352037526) (lf 6241787981) (lf 16980484285)) (node (lf 14966579351) (lf 855787295844155546) (lf 120960776315028) (lf 3277083)) (node (lf 819750800968704162) (lf 106115691405495) (lf 122610177917086) (lf 3359063))) (node (node (node (lf 46732801122323) (lf 138548666662936) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 126457663250626) (lf 8523735143)) (node (node (lf 120407194837147) (lf 1736788) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023605) (lf 1695823) (lf 17047716088)) (node (lf 105563922088088) (lf 35738221977645) (lf 136354006204568) (lf 3375413)) (node (lf 128104447385737) (lf 7084410014100092207262) (lf 61029808136231) (lf 3440993))) (node (node (node (lf 810733705035423890) (lf 109963242962996) (lf 810733705035423890) (lf 810733705035423890)) (lf 3557187619) (lf 119311039013001) (lf 1076488969238724782)) (node (node (lf 2214830101) (lf 2080894) (lf 2214830101) (lf 2214830101)) (lf 101717107875993) (lf 8781650092566125297862) (lf 3547567)) (node (lf 29139809902627) (lf 139100906021045) (lf 122060489179290) (lf 3522875)) (node (lf 10994736874783114616866) (lf 106115691323553) (lf 66527500755017) (lf 3342703)))) (node (node (node (node (lf 630813) (lf 3187075) (lf 630813) (lf 630813)) (lf 7315365933) (lf 1613893) (lf 1630363545428901930)) (node (node (lf 13745439023113) (lf 105565599039546) (lf 13745439023113) (lf 13745439023113)) (lf 31339772796951) (lf 129207314784459) (lf 16712016057)) (node (lf 4228128799) (lf 33539064487979) (lf 1744981) (lf 3326229)) (node (lf 56628540203047) (lf 35738356211743) (lf 139103053766861) (lf 3457353))) (node (node (node (lf 5570207763) (lf 92369177608216) (lf 5570207763) (lf 5570207763)) (lf 7449468967) (lf 4899528771) (lf 13429788191944845393964)) (node (node (lf 6789122479188201341064) (lf 136352327729216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953558581) (lf 7315628109) (lf 25636626542)) (node (lf 35736342749209) (lf 103366643761306) (lf 5570617367) (lf 3293473)) (node (lf 26940786663461) (lf 106115691372719) (lf 23623073872) (lf 3490135))) (node (node (node (lf 10182836931263069331474) (lf 105564391079976) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 4362477613) (lf 12101532530700077023240) (lf 8523735087)) (node (node (lf 102815008776339) (lf 138552693194836) (lf 102815008776339) (lf 102815008776339)) (lf 35737953443865) (lf 5302214727) (lf 16913465536)) (node (lf 2885984291) (lf 68723839311901) (lf 1558296054712647754) (lf 3359031)) (node (lf 128105521160329) (lf 9371810785588483047582) (lf 1612349146650951718) (lf 3539297))) (node (node (node (lf 1677910035) (lf 126455917625396) (lf 1677910035) (lf 1677910035)) (lf 3691405331) (lf 7969930299079227113608) (lf 7449976881)) (node (node (lf 6241361941) (lf 139653412798566) (lf 6241361941) (lf 6241361941)) (lf 106115288703129) (lf 5436448841) (lf 3195149)) (node (lf 95119098552483) (lf 106115557138589) (lf 8389369947) (lf 3350935)) (node (lf 129204227498147) (lf 12953559217) (lf 8121032745) (lf 3457393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23ba486c1050051 0x21d2487c8f30be2 0x21c2488c2c50596 0x244e488888b05ae) (w 0x236248ac2bd0526 0xb5c44549178be2 0x246e2f886929233 0x1a5248ec0730a71)) (q (w 0x1bc4414491f8be2 0xba491c6a91243 0x208438549258e16 0x249e002802f0dca) (w 0x1aaa494c19d033e 0xeac360492b86b6 0x24be1b5833a925b 0x128c498c5b10add))) (q (q (w 0x190c32080289267 0x24de3f085d8926b 0x24e637c88110d25 0x1bf249dc8330ebd) (w 0x1401086e1103e 0x24fe2e8800c927b 0x1b8400249418b9e 0x250e32785da8dc3)) (q (w 0x1b9e01086e70dfd 0x19ac01b46ff8e16 0xa24a2c66d0e17 0xde40144947893e) (w 0xdec49a494986f6 0x25362cf80289297 0xda4a7c6f90f59 0x254e2d989518b62)))) (q (q (q (w 0x1c24371878d084d 0x253c3db4955805e 0x25660cc82a292af 0x15c24adc0830549) (w 0x4e42b8495d81ca 0x45419d495f8676 0x258e0ac813a92c3 0x1f9a4b2c0530a51)) (q (w 0x21449447e79002 0x209c4094967810e 0xf441e7803692d3 0x25b60fc833c92d7) (w 0xa24b7c0e3006d 0xda4b8c4c7044e 0x20cc3f64973892e 0x207c3c647ed9046))) (q (q (w 0x12c424884270f46 0xdf401444b18816 0x25de41987e092eb 0x25e613a8351050d) (w 0x1d624bdc2ef056d 0x11242a0496992d2 0x1e524bfc51712fb 0x26063868795901e)) (q (w 0x1eec4c1c817106d 0x1bcc40c869a930b 0x1e8637a87a0930f 0x1dba4c3c9870e95) (w 0x15fc356476f8df2 0x262e40b87fc9313 0x20cc418498d902a 0x1a924c8c811131f))))) (q (q (q (q (w 0x209c3d74993860a 0x265e3ee875c932b 0x266e14589998f66 0xada37ac6f50f65) (w 0x264434b499d85d6 0xe0e1c18028933f 0x1bbc4d0c8130d2d 0x1d624d1c7af0ddf)) (q (w 0x261c0e146ef8dde 0x261e17482b48387 0x20924d2c3bd125d 0x26a640989a7904e) (w 0x10bc29a49ab8d5a 0x26be2518576935b 0x1ab2379c6f30e95 0xbbc15a474b8696))) (q (q (w 0x26ce287852a9363 0x26d640c87e70bb5 0x1b0a4dbc3770675 0x1afa4dcc6f91062) (w 0x138c35f49bb8cba 0x208439949bd8a82 0x26fe30589928e67 0x270640a88170f09)) (q (w 0x2052398c81f0e61 0x20cc3c049c38de2 0x1b024e3c75f138b 0x1f7439649839306) (w 0x1d624e4c81b0e5b 0x137435f4759904e 0x1e0a4e6c5c51397 0x253c41849cf8eb2)))) (q (q (q (w 0x1bc637887d6929f 0x1f4a4e8c253006d 0x275635f89d3931e 0xad24ebc3cd0675) (w 0x24843d849d9876e 0x2486490875a93b7 0xf724eec3c3130d 0x3941a049df84a6)) (q (w 0x278e17786a493c3 0x1f524f2c68d0a55 0x15da3d7c7af104e 0x145c2b049e781ca) (w 0x1f84419879893d3 0x27b628285c493d7 0x1c4a4f7c3510655 0xa4a376c02f0dda))) (q (q (w 0x394028471386d6 0x27ce22185d893e3 0x1fd43be49f58be2 0x1df601783b50e1e) (w 0x15024fbc8330f6d 0x205c3dd49f992ae 0x27ee4c285408f77 0x1b0a4fec4430d86)) (q (w 0x18cc34349ff8742 0x28064c788228d0f 0x280e37c87b70a81 0x204a502c18f056d) (w 0xeac3614a07932a 0x282e0c782a29413 0x1a4a3cfc8010f3d 0x1a4a506c8371386)))))) (q (q (q (q (q (w 0xb2c34b4a0f9026 0x284e16b86969423 0xa5250ac66f006d 0x16844a64a178702) (w 0x23243008866929b 0x286e26784389433 0xaca219c4cf0865 0xe141c14a1d85e2)) (q (w 0xe160d781e68707 0x208c37c88311259 0x8c1c64a1f8d5a 0x130c21c438d871e) (w 0x207c3d1438f882a 0x123c245893c8f47 0x288e02d82889443 0x14a2512c35b0d59))) (q (q (w 0x1502513c81b0dea 0x1b8c3704a298886 0x1b8e02d85288dc3 0x248c40a4a2b8a1e) (w 0x28b616e86969247 0xa1a517c6fd0041 0x28c616b8275068a 0x1f82519c14b0b89)) (q (w 0x16c4d949399272 0x28d602c82889367 0x28de0a1839f07d5 0x187c30d84b30921) (w 0x28ee13982a49473 0x1fe449bc833126d 0x28f622185050d06 0x151a51fc083054d)))) (q (q (q (w 0x10f42a34a418106 0x1bfe37f802e9487 0x1b92522c14b07d9 0x143a386e59042) (w 0xa8c4c18762948f 0x262e4c5872a9307 0x1ca2524c27b0d1d 0x1aea394c75f1066)) (q (w 0x107c29d475f8c66 0xe5c1524a4b8af2 0x176a527c083149b 0x110c2ee4a518cc2) (w 0x2956282868a94a7 0xa4a52bc5050d05 0x9ec1524a5985de 0x14a44ed86b094b7))) (q (q (w 0x1762358c50f0b16 0x1bdc3c44a5d8cc2 0x1e2625485768def 0x1bf252fc14b13d9) (w 0x124601084910f46 0xada37ec50f0a51 0x10f42404a6185f2 0x299632886be94c7)) (q (w 0x149a533c9f70ead 0x9843424a698a1e 0x299e533828894d7 0x2042536c0830a89) (w 0x52c2e04a6f93ee 0x1be43e985c094e3 0x20c0a585450f6e 0x27e64fc86fc8df3))))) (q (q (q (q (w 0x2052539c3430d59 0x1a5c2e086f18de2 0x120240ac2e30296 0x201a53ac41b082e) (w 0x174a53bc7b9104e 0x14a253cc0070012 0x205c3f249a39346 0x1d8a53ec83714f7)) (q (w 0x29fe41b8763902e 0x2a061d089ff0546 0x176a541c5050b7d 0x16c1454a858332) (w 0x2a263788692950f 0xd024c0c981005d 0x107c23f4a8b8c56 0x2a3e0368298951b))) (q (q (w 0x2a262fe8a891505 0x1f52548c64f0bb1 0x17043568a93934e 0x2a5e4918694952b) (w 0x1aa454cca010d7d 0x2a7650086ac9537 0x1fe254fc0730191 0x20c641887f99066)) (q (w 0x25dc4114aa18d06 0x2a9632b86be9547 0x1ab2553c9f70fa5 0x145c5364aa986a2) (w 0x1fb63f6861a9557 0x1e2600480e50f11 0x1f6a556c6350d51 0x1bc434d47db8fba)))) (q (q (q (w 0x2ac60a585c1155f 0x151a559c9d30b81 0x248c3494ab58886 0x1c36386802e9247) (w 0x2ade15289670545 0x195c22189fb0d7d 0x2ae61ce86c093f7 0x1ece3d989970511)) (q (w 0x1a4c4cbca070a4d 0x110c282845c9577 0x1ffe40087fe957b 0x1afa55fc43d0a81) (w 0x264435f4ac194fa 0x1ef2561c6931323 0x15042ec8ac58fce 0x1012564c443158f))) (q (q (w 0x18bc1a04acb8612 0x1da63c58768959b 0xa92567c06d0529 0x1e72568c8290ec6) (w 0x5b42e9479d902e 0x289415f8ad095a7 0x18bc2bb4ad584e6 0x1cae40b872a95af)) (q (w 0x1efc3ee883b0d7d 0x1ec640b87b095b3 0x2b6e35489db0a4d 0x1bf256ec2610d15) (w 0x12c04c4adf813a 0xaea570c0c70192 0x9d41434ae3879a 0x1c3c3fa872495cb))))))) (q (q (q (q (q (q (w 0x1b7a392c02f0112 0x2ba63668ae7877a 0x2bae3478a770a81 0x1c22576c4150951) (w 0x29dc5364709903e 0xf1401b4a499492 0x9d4139888894ef 0x2bc61e9803695df)) (q (w 0xda579c1070051 0x116c2df4af5878e 0x201e403868e95ef 0x9ec57cc3970545) (w 0x1e257ec2c715f7 0x2bfe14b82930222 0x193c2f986350d05 0x4e41ee4b018a0a))) (q (q (w 0x94013838a9607 0xff41f882b2960b 0x171426d8540960f 0x16942d180289613) (w 0x2c36128820a9617 0x1702587c3b30d85 0x1f5c2c886ad01f2 0x29bc2a44b119052)) (q (w 0x2c4e2fb84430d26 0x29b41f489c50f6d 0xf623dbc2c90296 0x19221ecc3db0062) (w 0xaea1edc0250046 0xe7444549c58366 0x2c5e49686c1162b 0x2c6613d83ab0655)))) (q (q (q (w 0x1f9640b87e50bb5 0x1e4a58dc1af0565 0x9c3234793903e 0x269c3fd46458c8a) (w 0x1a1458ec6ab0c8f 0x2c8628b88d4963f 0x1f82591c137006d 0x1fe634187e18ff2)) (q (w 0x54a592c4f908fd 0x2c92593c1270206 0x5a40c54b25887a 0x2cae10383389653) (w 0x54a596c6610d7d 0x88c19c4b2f825a 0x209c41286aa9663 0x2cce4c28a6c904b))) (q (q (w 0x1aa259ac0831095 0x15440634b378afe 0x20c43424b39802a 0x2cf60b783389677) (w 0x62a59fc015017d 0x1a345364b4182d6 0x1e3e407878e9687 0x2ab2372c6e50009)) (q (w 0x2c743414b459402 0x141455086be963b 0x2d1e2bf88d49543 0x325a4c6350d55) (w 0x145c2a04b4b81be 0x843e88704969b 0x1641b182888e0b 0x90411f82a280b3))))) (q (q (q (q (w 0x2d3e1b186ac847f 0x4f42e34b518b22 0x2d56113820a96a7 0xce2384c709005d) (w 0x4cc19d4b578402 0x2096412881296b3 0x1d6a3f7c8270fdd 0x38c19d475b902e)) (q (w 0x2d76313857496b7 0x1afa5afc98f14c9 0x540644b61933e 0x2d964e1869696c7) (w 0x72c2404b679052 0x2dae412869696d3 0x256a3f8c8010fe1 0x128c27b4b6d8586))) (q (q (w 0x2dc600a80c696df 0x16bc5b9c0270725 0xb541f44b75822a 0x8841364b778296) (w 0x6040c2820a96f3 0x1a3452185ec96f7 0x2df615482a5031e 0x1c4a576c4c315d9)) (q (w 0x88c5a04b7f8602 0x2ce61878b389683 0x125c0c64f13e9 0x1bac00246e98dd2) (w 0x1bae3818020800b 0x82380c7010041 0x1c3c01740218e0e 0xbe388802e8e07)))) (q (q (q (w 0x59a024c7150091 0x1d5412141678e82 0x1c1e402868e8487 0x1a3a387c8090d1d) (w 0x203434747119016 0x59e40081668d1f 0x1efa121c8010485 0x1f743e447158fba)) (q (w 0x1cbe3c5872e8e83 0x1223aac78b0eed 0x20cc3e140498f16 0x1c1e41987068eef) (w 0x1f123b8c8270ee1 0x209c403478b904e 0x1c3e40b870e8f7f 0x1dea3a6c81f0e99))) (q (q (w 0x208438c477b903e 0x1d3e410874e8e33 0x1bea3d2c8210f49 0x203c38d46fb901e) (w 0x1c8e40787228e37 0x1ba23a1c80f0e85 0x1fd43d446e9901e 0x1bae3fa86ea8f53)) (q (w 0x1cfa381c7f50e05 0x1f44017473f8fa2 0x1c7e3bf871e805f 0x12393c77f0e4d) (w 0x1dfc01040058efe 0x1dfe1228b788043 0xf9a3e1c57f1149 0xb1c0cc82a3138e)))))) (q (q (q (q (q (w 0xfb23e2c27b072e 0xf9a3e4c14b05be 0x1a923e8c397058e 0x1fd62a587dd8c0a) (w 0x14d23e1c7c30d51 0x129424f8567086a 0x201608e87089003 0xa5c14a822f030d)) (q (w 0x213a404c06d100f 0x1a52405c89305f6 0x14fc153480d8bfe 0x203e3df85dd0a7f) (w 0x21f240bc02501cd 0x1c404481f9552 0xd442bf887a9013 0x14d2410c81f0d56))) (q (q (w 0x14d2413c5390226 0x1f0a419c8270b5a 0x20c44847c39042 0x15fc4714821909a) (w 0x23c25c1c81f16f3 0xb1c4214b858c6a 0xb2441f4b8785be 0xa4a5c3cb8710ba)) (q (w 0x17fc4794b8982da 0x2e36216847e9717 0x16d25c7c1370125 0x16ea2dac5b90066) (w 0x13d433d85b98062 0x1414008845e9723 0x227c4ff88889727 0x2e5e2e5800c972b)))) (q (q (q (w 0x4cc0734b998b9a 0x2e7632786189737 0x2e7e5048a65112d 0x2c563618a091629) (w 0x2e861ce83ab1115 0x239a58acb151729 0x13cc22b4b958afe 0x2e96274850a9747)) (q (w 0x21225d3c137012d 0x325d4c8511602 0xb3c41f4bab8b9a 0xb944214bad85a2) (w 0x15225d6cbad10ba 0xdfc14a4baf8106 0x13f437f4bb180ea 0x5060a08bb38a06))) (q (q (w 0x2ed627484f30909 0xa8a5dbc1fb0c61 0xb1442e4bb984f6 0xb6c4384bbb90b6) (w 0x22e25ddcbbb059e 0xb6c43a4bbd873a 0xb5c42d4bbf90be 0x15125dfcbbf05c2)) (q (w 0x1ccc4924bc18a2e 0x2f1639c814c9787 0x137c22580050f2d 0x2f26375873c978f) (w 0x1efc41a4bcb829a 0x1c325e7ca09179b 0x3bc06847238e46 0x1cd25e8c11d0082))))) (q (q (q (q (w 0x2f0c0684bd38dd2 0x2f5613a87be9787 0x2f5e21380050f21 0x24f23e2c2610f89) (w 0x1f415a40cf819e 0x2f6e16d869697b3 0x2f761d783ad0dfd 0x1efc5efc8350d7d)) (q (w 0xeac1524be18cc2 0x18438d873497c7 0x3bc01e811b01a6 0xa241958b7707d2) (w 0x98416983e697cb 0x2fa637b883c97cf 0x27ea5f5c6c316ee 0x2a9c5414bed8a1e))) (q (q (w 0x17c38f879097df 0x27545414bf1884e 0x1f6c2df49d58cae 0x280e501881097e7) (w 0x28ba5fac50f1799 0x23325fbc4930f46 0x6645284bf98a0a 0x2ff613087c897f7)) (q (w 0xd345ffc179050d 0x300e13083e69803 0x15f427fc4ff0b7d 0x301e4c88694980b) (w 0x232228ec51d0f7d 0x19443414c098c06 0x266c3714c0b8a0a 0x9d4600499b80b6)))) (q (q (q (w 0x16342c486e69803 0x303e2778aec981b 0x3046030871b0e19 0x9d41ce834517c9) (w 0x20d43b888370eb6 0x170a5f2c83d0dee 0x442304c13829a 0xcb401e80d2982b)) (q (w 0x1d3e399874f03ee 0x1c3a60bc74302f5 0x20c41f4c198a1e 0xd140a183e89837) (w 0x307e2878544983b 0x16c5bb89cf0511 0xc3417a8842939f 0x308e32888f09843))) (q (q (w 0x16fa612c6571175 0x108c29349cb9396 0x15c4d144238a26 0x108c3748c278a2a) (w 0x1c344928a2f181a 0x1a5c40989950e12 0x1ece3d986fc8847 0x30a646183971139)) (q (w 0xda4e7c345139d 0x5bc1044c2b877e 0x144c28a86e4985b 0x30be0a588408a27) (w 0x1502618c65710fd 0x15c2944c3389c6 0x1cc45174c358a2a 0xf439b80d2986f)))))))) (q (q (q (q (q (q (q (w 0x9d460082890dd6 0x146c02085449873 0x30040bb893c9877 0xbd445c493d95ca) (w 0x30fe27d85c4987b 0x15220bcc1790519 0x2c2426d851b0112 0x146c2a24c418b8a)) (q (w 0x1974492403b8076 0x222622c6bf1887 0x311e2a485410086 0x1cec492814d1881) (w 0x163c27f47218e42 0x20b43ed85c089ff 0x2d4449080588e77 0x151420886e880b3))) (q (q (w 0xa3409081770a92 0x1cdc61d806101a6 0x104638086eb0e36 0x34a61cc1231871) (w 0x1ce2020c1210082 0x1b0a090c14d0e12 0x15fc5548c419402 0x312e08780c89893)) (q (w 0x2f1638480f71789 0x2f02626c9cb0b82 0x2d1a627c5c1013a 0x2742e04b478b16) (w 0xd2c0a583e898a3 0xd4c25c86fe98a7 0x1ab435485bf1396 0x315636183ad075e)))) (q (q (q (w 0x314a62bc0e10019 0x9ec5f14c59873a 0xebc1d6892497c7 0x31762e488d898b7) (w 0x28d24e7c275139d 0x1efa1a7c275069e 0x24d435d4a358a1e 0x31861c186ba98bf)) (q (w 0x318e082804d00ed 0x23bc632c5c911e1 0x319e35f8a650cae 0x31a62e284b70b81) (w 0x31ae2e089cb0241 0x15d2609cbb31825 0x124c2b24c6d8266 0x31c6216800c98df))) (q (q (w 0x1a0a639c0cd0ac1 0x2e62280c5010c6e 0x3ec2e24c7580ce 0x2f9263bc5051506) (w 0x270c5ed4be585a6 0x319e4338c67106e 0xe745bbc34516ed 0x5342818bc898f3)) (q (w 0x2f262e085bf023a 0x7da639c58118e5 0x319c4794c7b8e9a 0x31f616d886698cf) (w 0x10d2636cc6d0add 0x22e263fc41308ca 0xd340bc4c818daa 0x2e6c2ba417984ea))))) (q (q (q (q (w 0x2f965f288b8869b 0x1b0a641c4e70a11 0xd145f34c85873a 0xd3c60086e6990f) (w 0x1ad42b7434f85b2 0x171463b814c9913 0x1cf46094c8b8a0a 0x304e4928703181a)) (q (w 0x1e023eec5510fb9 0x9841f387819372 0x22e41ce834505a6 0x24415a4c8d8daa) (w 0x32462878540991f 0x219c6338c8d11e9 0x273e16a89ce991b 0x28ba649c65711dd))) (q (q (w 0x1aac384858f0c7a 0x1641a888291552 0xeb41d7827505b2 0x163c5f98774992b) (w 0x316c5d9834f0e9e 0xa241d683af00b2 0x5dc600835104ea 0x1d6c1a7c2d912f2)) (q (w 0x1afc532865d192a 0x1d3e646855b0d86 0x163c3df85191279 0x269c1448aa900aa) (w 0x1dd641b88350eb6 0x9d416c80590e9e 0x23ba3a7cc8d06a2 0x31943084c978fea)))) (q (q (q (w 0x2322632cc970d4a 0x17244284c999506 0x195c632854f10a6 0x28246108a650d7e) (w 0xcb40bb81f698cb 0xebc37387209937 0x163c5a883ad0756 0xd44355863d1552)) (q (w 0x156c28f84108e43 0x2d4413a87210656 0x1aac31e8aa90b1e 0x269c3b887db06a2) (w 0x20d441d875b0f76 0x32343a78c65106e 0x2e0a208cc6707c6 0x2aa2390c835134e))) (q (q (w 0x2a4c2df474f8afe 0xd3c2bf8b839552 0x32543ad8c011766 0xebc13a82d900b2) (w 0x1afc532865d075a 0xb6402c87750d86 0x21321a7c35104ea 0x308418683ab1892)) (q (w 0x163c31e8bdc8eeb 0xc6c5548b510f86 0x231c39e8c8a8f87 0xebc2bf8c970e06) (w 0x1f0c41687db075a 0x325c54188c68e07 0x1cf63e1882d0fb6 0x1cf4600c5170e1d)))))) (q (q (q (q (q (w 0x9d43e188290e06 0x10441a7877507c6 0x19743618c67191a 0x104439086bf0cae) (w 0x14642a0434f991a 0x31245f286c28823 0x32341a7851f177a 0x25e461c8c9a869f)) (q (w 0x20dc41a875b0ee2 0x1c1432e87530d7e 0x15fc31a863d17ba 0xd4455486ab0b1e) (w 0x9d416c8059075a 0xa2402d88d680b3 0xb6402c88290eb6 0x235a02cc35104ea))) (q (q (w 0x1c8655487038b16 0xeb41d7865d1825 0x1c3a39ec6bf073a 0x197462d47758a26) (w 0x17414681770eea 0x20a43ad88d70e7a 0x263c35f827506a2 0x1c8441687db1046)) (q (w 0x1c6401d806082ef 0x31342c5865d18b6 0xebc0bb801d02f2 0x1eec3ad839d075a) (w 0x208c4c786bf1052 0x164390882d0fb6 0x1664908288803b 0x20d40bbc9a70e41)))) (q (q (q (w 0x32341a7801d0d86 0x269c3b0401d90ce 0xd3e2878abe82f3 0x14da390c4bf0d05) (w 0x7447b473d8b36 0x52407f85c08eeb 0x10fe21f84108f87 0x248628184bd0d05)) (q (w 0x117237dc6fb0e01 0x1f6c2e14abf8886 0x2f7639d8aa88b87 0x21f25f2cc630a75) (w 0x130c21a47758eea 0x64c2ed4c13882a 0x30861e08c2a8327 0x30ae16f814b07d5))) (q (q (w 0x307a61cca930d51 0x1eec3ed86fd18a2 0x312641b883b0f62 0x1eec3d88adf183d) (w 0x313631e86aa95bf 0x1e3c3804c5186a6 0xd5435644298852 0x18ec3544c5b8b22)) (q (w 0x316c5178c658b1e 0xb7c62c4c6798a2 0x9d428787069917 0x325632886c0991b) (w 0xeb464bc65f0d81 0x299432b88f89937 0xb545114c9d8d7e 0x1bd637a87109447))))) (q (q (q (q (w 0x280a3aac755105d 0x1ddc2af4a038a1e 0x1cc40204c9f9046 0x57c10981f69943) (w 0x25a64b482888427 0x1582651c05b145a 0x1a544794ca58a22 0x32a65d88974994f)) (q (w 0x32ae0d782f903c9 0x32b6152823d054d 0x14a2657c2ff0e25 0xd442c182891332) (w 0x32c63f086849333 0x1efa659c2ef0565 0xf540494cb584ee 0x32e61e68338996f))) (q (q (w 0xacc02583cb0125 0x1c2265dc2ef12f6 0x32f61528cad073e 0x5161af814507d9) (w 0xe841398ad11255 0x9842ff868895a3 0x33064c68694997f 0xd02661c34b0f89)) (q (w 0x115a662c33b044a 0x14c29b4cc78826 0x332e2bd86e29993 0x1da43474ccd8a22) (w 0xe1c1c48028999f 0x111c224892699a3 0x29c1f282a899a7 0x1bcc3978769038a)))) (q (q (q (w 0x4452087bd0f82 0x66404184430bf6 0x33560398294838b 0x4b40aa4cd7860e) (w 0x336e277857499b3 0x143c53689570dc5 0x337e383882299bb 0x2a0a670c60b0d49)) (q (w 0x1ebc2e04c399872 0x33960a58a2b19c7 0x320e2418c83090d 0x28a2673c9d31505) (w 0x33ae2878ce997de 0x324062812902a9 0x16c5338a6c99db 0x110c5484a678a1e))) (q (q (w 0x1f4613087d099df 0x1e1a678c2610381 0x8fc3604cf38f42 0xefc15c4cf58762) (w 0xd445b54cf78356 0x33ee133825899f3 0x33f608080fd0df9 0xfa407d80f70df9)) (q (w 0x12dc53440fb99fa 0x3e41f344b7896a 0xb746514cff87d6 0xebe1d786c29a03) (w 0xce260ec39b1839 0xdc419c4d0386d6 0x2032683c3bd1a0b 0x20360cc82cf136a))))))) (q (q (q (q (q (q (w 0x2662684c7071021 0x16cc2b7499980b6 0x1bac3bc83649a17 0x3436043854486cb) (w 0xa9a4ccc5111331 0xfbc14c4d0f8ed2 0x1aa2688c29707df 0x1bac3bc4d138b26)) (q (w 0xe54065833a8ef3 0x313268ac6c30ac2 0x1643554c4d86c2 0x1d6c4148a249a2f) (w 0xd6c02d858b0512 0x346e30386a49a33 0x28a2094c1290131 0x27041f44a6f94de))) (q (q (w 0x21c1524d1d8d2e 0x347e13982bf073e 0xf9a690c20b067d 0xa1c15181bf06b6) (w 0x20f43ad87630dee 0xe8413982bf106e 0xf3c1a041bf86b6 0x95c1ef4d23840a)) (q (w 0x4e37d80129a4b 0xe4a37dc2050681 0x162c5544d278d9e 0xd640a48d1c9a53) (w 0x12602b804886b3 0xd5c143821507cd 0x111452381a2842b 0x34ae1e78338948f)))) (q (q (q (w 0x1a221abc35717fd 0x14a25ffc2610a0a 0x1ab2696c5110b06 0xddc14c4d2f8b06) (w 0x1d8c3dd8b7c9a63 0x8e611c83e696fb 0x5760b1815d050d 0xaea11cc23d0471)) (q (w 0xd6c58f423d831e 0x9540dc4d3384c2 0x34de12981b89a6b 0x34e615d82f30125) (w 0x1b0a69dc24904d9 0x16c43664d3d823e 0x181c6554d3f8cd6 0x35062c58a689957))) (q (q (w 0x1b8a6a1c3a50dfd 0x34662c58d190d1a 0x28126a2c14b0145 0x19843604a0580fa) (w 0x35261e080929a8f 0x24a6a5c4431699 0x281c2954d4d825e 0x28e04180a2940f)) (q (w 0x353e17883b71635 0x1b126a8c35b0d65 0xc140c34d53874a 0x3a26aac2950532) (w 0x43c0a94d578212 0x3566111820882a7 0x34726adc10701cd 0x357e1718d5d8296))))) (q (q (q (q (w 0x129a6b0c22b04d9 0x153403b4d638986 0x359e26884349acb 0x35a608a81090679) (w 0x1bfa208c4090821 0x11bc2194d6b84be 0x21d43e288728867 0x35b642d887f10e2)) (q (w 0xa940cc808310a1 0x193c4404d6f8546 0x35ce08880769ae3 0x17026bac1350125) (w 0x16fa6bbc1490b1a 0xa8a281c5030b12 0x1cda6bcc273057e 0x1bf23d4c4930f52))) (q (q (w 0x1746bb8d7b8f5e 0x336e66d85709afb 0x35fe036807501d1 0x170427d80f90dfd) (w 0x28ba07cc4ff0b7e 0xd441b083b50ef6 0x48c07a8bc2876b 0x3a227dc5650abe)) (q (w 0x454014477b8206 0x5c2404bc389a6 0xc1418380169b03 0x18ec1aa8a2e9b07) (w 0x264a6c2c6a90d5a 0x19b43664d878c0e 0x138c2254d89879e 0x1fda6c5c6bf0a82)))) (q (q (q (w 0x8cc0144d8d8dda 0xdcc1ba80289b1f 0x363a6c9c2931b23 0x363e14b82930222) (w 0x365615b8d370569 0xce229fc68d0a7d 0x106c22b4d9786ee 0x121466384869b33)) (q (w 0x367603985369b37 0x1b0a6cfc98f1375 0x256a6d0c517179a 0x359a6d1c7bf0ec2) (w 0x105c21a4da5882e 0x1fec4d38aac9b4f 0x15d26d4cb010b16 0x105c21c4dab81ca))) (q (q (w 0x36be2c58aac9b5b 0x2b6a559c14b1565 0xd6c1444adb8c6a 0x36ce03385589b63) (w 0xcfa537ca6f0d25 0x24e45c04db581ca 0xaec0e882b49273 0x1aec1a183e69703)) (q (w 0xf9a33fc6330cfe 0x16c4f24db78432 0x2bfa4f2c2dd1946 0x2b22651c2970096) (w 0x9841f64ac98be6 0x36ee2fe86929b73 0x256a6dec4a50add 0xd2c3554dbf8742)))))) (q (q (q (q (q (w 0x27dc4c789bc9b83 0x370e1788b1a937b 0x2daa6e2c0810a89 0x1b026e3c35d0c7a) (w 0x3026e4c65f0762 0x9746b54dcb80fa 0x373617d86a49ad7 0x10962c984250a4d)) (q (w 0xd7c6e7c5950d59 0x374e2878aba9ba3 0x1b0c6eac1250a89 0x376613982889baf) (w 0x376e3dd883713fd 0x79a6eec58b0e95 0x1f92594c1e91652 0x1eec60f4ddf8332))) (q (q (w 0x378e0b481869bc3 0xfb268cc2d51a31 0x1aa26f2c219043e 0x2403b4de78b16) (w 0x2db61398b6c9bd3 0x199a50ec3c31439 0x9cc1534d8d9b1a 0x1c0b48afe9bd7)) (q (w 0x1c242248bae9bdb 0x15340398b629bdf 0xe5c52d4df18606 0x37ce027857094b7) (w 0xa626fac1a70565 0x153429b4df780e6 0xda63bc83689bf3 0x61a6fdc3770d75)))) (q (q (q (w 0x343c3f54dfd82d6 0x14fe29f8a6c8fd7 0x343e10d82170381 0xa5a6ffc3510d55) (w 0x1f42700c0730606 0xd4468b4e038696 0x302e3008c0a9c0b 0xaca5b3cb670d51)) (q (w 0x14c14a4e07879a 0xaca705c3431c13 0x142706c2e90786 0x13c6a64e0f80ce) (w 0x120c27384869a9b 0x35660b58d5889cf 0x33da616c24d1859 0x17cc67742f185e2))) (q (q (w 0x2f1e2078bc699ef 0x2ac21abc2d306ad 0xb0c5334ab185c6 0x2b4615f8ad094cf) (w 0x24e24ccc2751331 0x193c56449398bee 0x384614287749593 0x20320e2c2c70389)) (q (w 0xd8c1da480d8bf2 0x169c01285aa876b 0x19cc01a86748b4f 0x19ce1398a668b57) (w 0x7233ac2c91b7d 0xd6c1da401d850a 0x299e5a386a8876b 0x7a26dfc255006d))))) (q (q (q (q (w 0xf545784e13802a 0x385e6d488f09c2b 0x120c24284c90871 0x19da70dc4571c33) (w 0x5bc0dc4e1d84ae 0xe4a70fc2f90682 0x540624e218222 0x388e0aa81570216)) (q (w 0x351602d82d51a89 0x1b8a712c1ab0565 0x2ce2713c14b19c6 0x133c2d74e29827a) (w 0xe3c2bb856f0212 0x139426085089c57 0x139626585ae8983 0x13042bb856f0212))) (q (q (w 0x35c66b8887e9c5b 0x38be164839718a5 0x21d4438884110e6 0x38ce02780e69c63) (w 0x39a71ac0230b5d 0x38de2bb856f0212 0x21d4439834b1ad9 0x38e666f86a89adb)) (q (w 0xafc5264e3b8a1e 0x38f626284a8949b 0x38fe439827b10e1 0x632720ca011909) (w 0x7920c6c16919f6 0x271400641a98352 0x9ec1554e4381c2 0x20c4204e458756)))) (q (q (q (w 0x7660ec80169c8f 0x29da724c13500a1 0x7ac11a4a77878e 0x393600a85569c97) (w 0x28bc11c816118f5 0xca425f80f50c6a 0x37046288bb90656 0x269c1a5827b0e96)) (q (w 0x204449d88130ee2 0xda63dc81d0dee 0xcfa727c2570272 0x4c42b84e5181ba) (w 0x39562c186a89ca7 0x38ca729c1391ca5 0x19c43664e33825e 0x396600480929caf))) (q (q (w 0x396e2768419094d 0x110c67b8ac50a91 0x6642fd85dc958b 0x1f9c41c8aa48bf7) (w 0x174412782089cbb 0x39861658ab69cbf 0x397c3184e63872e 0x39961d086c49cbf)) (q (w 0x201a733c5990ae9 0x1c4bd82ef0096 0x10e4013818a9cd3 0x2d62735c009000e) (w 0x4247194b598272 0x39be32386829cdb 0x31ea738c90f0d25 0x5a739ca11072e))))))))) (q (q (q (q (q (q (q (q (w 0x1814240847d0aa2 0x1bc17f82949ceb 0x8cc118829a9cef 0x39ee08a83909cf3) (w 0xa5c6548e7d845e 0x31ec34a4ca999aa 0x134c29d4c7b8596 0x8c414c4e7f89a2)) (q (w 0x3a0e117818a9d03 0x247a654c0731951 0x3a1613a82d71a12 0x3352743c2e30d35) (w 0x16640144e89821a 0x11442f64e8b8b3a 0x3a3e06e80289d1b 0x3a4619c833b0402))) (q (q (w 0x3a4e2878d090d2d 0xcfc19c81311aad 0x3a5610f83649aaf 0x23ba74bc57b11d1) (w 0x37e274cc8670bf2 0xa5c5dd4e9b80ce 0x7f419c4e9d857a 0xa409883791d3f)) (q (w 0x1dc458c4ea181d2 0x87c6db4ea3906a 0x21446f888ca9b6f 0x3a9643f88d910d2) (w 0x1bfa753c3b70565 0xdb40144ea98916 0x4c4074436f86de 0xe5c63d4eab867e)))) (q (q (q (w 0x3ab60c0829298f7 0x2622757c2611855 0x2b045284eb1934e 0xf4c72b4a518cc2) (w 0x3ace0d78a1c9583 0x3ad642982e31179 0x3ade17182d11115 0x3adc42382cb1085)) (q (w 0x152c17c86a49d6f 0xde45ab4eb98c16 0xbec17c80169d77 0x15bc06e89469d7b) (w 0xdfc4ba49478ae2 0x9bc322823492eb 0xcc01480e90946 0x6bc15b4ebf806a))) (q (q (w 0x3b0e03782949d83 0x2baa762c2f313b1 0xf343664ec78a1e 0x40e08181549d93) (w 0x270434d4ecb817e 0x6d41e982b29383 0xb9400881c29d9b 0x1a6c4e480a48387)) (q (w 0x2cda052c2e50022 0x8c0c349c9934e 0x389257fcaff00f2 0x8a41364ecf85d6) (w 0x1e0a768c1e703ca 0x3ac61a58c531d62 0x27062ff89c11d5d 0x3b021a4c3491765))))) (q (q (q (q (w 0x98458f4ed385d6 0x3b561758b1a963f 0x393a76bc3431311 0xedc19d4e4f89ea) (w 0xf241e580369db3 0x3b761ad83e89db7 0x3b7e1ea808f0571 0xaea746c66f1d19)) (q (w 0x2d52770c3d50122 0x99c0f04b5582e6 0x3b963048e8c9dc7 0x14d276fc2f71dbd) (w 0xae2773c53b0162 0x209c03b42b98356 0xf5401b4ee98a72 0x3bb60d582ba9dd7))) (q (q (w 0xcaa777ce990d35 0xd446ff87558eaa 0x302660488669de3 0xc625c9cb9310ad) (w 0xe3c2404ef3811a 0x300e1708c029deb 0x17b2066c0cd019d 0x15e433f40cf8c26)) (q (w 0x33066608a549def 0x4e0a4814b0025 0x330277cc1850535 0x33062fe82e104c2) (w 0x6a2334c6690d99 0x25d476141a98302 0x1bbc1444ec38052 0x15d2377c53b00a6)))) (q (q (q (w 0x14fa77dccdb15da 0x249277ec7b90ec2 0x26277fc3a70752 0xd02780c12f009e) (w 0x3942781c135025e 0x12e474a4e519b22 0x3c161bd80288973 0x1a4c44c8b6d10a9)) (q (w 0x18323b0c7611026 0xcc435d4f078b9a 0x252435d4f098ae6 0x3c2678484971e17) (w 0x3afa786c58b15b5 0x125c0b68da70c16 0xcd419880dd0ade 0x2b9c1de800719b6))) (q (q (w 0x23da573c5b11e12 0x1eb44c78ebf8d86 0xa6418180789e13 0xdc436e4f0f8526) (w 0x28343614f118d76 0x23dc78ac8f31e27 0x3c661ca85ef1e2f 0x3c3446e4f1b95ce)) (q (w 0x35044704f0d9202 0x3c7e1db86da9e3b 0x23bc4338bfb1125 0x1b0c41b8a7b11e2) (w 0x3c2478f8f1d17f7 0xcc435d88f5072a 0x23ba784c5d10aea 0x294647b88f114a2)))))) (q (q (q (q (q (w 0x10dc302860b1e11 0x2c20f85ef071e 0x214a784cf1b15ce 0x397467b4ba99752) (w 0x2dfc57080769e3b 0x9bc1f983f7076e 0x5b401a8033046a 0xfde182829287e7)) (q (w 0x23bc5bfccf71191 0x29ec790c8f11e3f 0x3c8e47b8c9d106e 0xa2792c3051d59) (w 0x182c218853707e6 0x1744791846f08e6 0x37419a8ae7000e 0x3c242e68cdb0662))) (q (q (w 0x1a4c47943f39e36 0x20dc784c9c315cf 0x2efc34d4f1b8d82 0x23c433088ee9e4f) (w 0x1b0278dcf1b1e53 0x3c6c47b4f2b9e52 0x3cb617f8cd49e37 0x2972797cbbb0d29)) (q (w 0x23c447788c90886 0x3cc641b8a7b14bb 0x10e401280e70ae9 0xcc1c780070016) (w 0x1c0c3544f3387e6 0x3cde28788a29e6b 0x25d479cc2e90525 0x3cf61e186de9e77)))) (q (q (q (w 0x21da503ca070d25 0x3cfe43f888119ee 0x27ba7a0c7e11601 0x11bc29b49ef84ea) (w 0x23fc52988d29e87 0x940738cda94a7 0xfcc0058007086a 0x397479f4f458066)) (q (w 0x39a7a3c87f110e 0x60c0144f49820a 0x229a7a5cf3b00ea 0x3d2429b4f4d8eea) (w 0x11bc019800719b6 0xfce1f98f331e8a 0x3cce09c81310ae5 0x2d227a2c5ef1e35))) (q (q (w 0x23c447a88b90696 0x15ba7a7c9a7114e 0x10e41c78025069a 0x23da1a6c00b000e) (w 0x3d4e3058f5197f6 0xf3c1e485cd1e8a 0x17bc2b980e3006e 0x1a527a2c5d1072a)) (q (w 0xf3c78c4f559d6e 0x3d4c09c8f57806e 0xdc1e783c90b9a 0x10dc2e88f450272) (w 0x2c1ca85ef071e 0x10d21a6c34d07e6 0x3d240128f459e86 0x2c0038efb01ce))))) (q (q (q (q (w 0xd362e88031069a 0x1aac453835110f9 0x3d6e5c288f49eb3 0x22e27aec3bf0db5) (w 0x20c5624f5f84c2 0x394c1a68036958b 0x270c797434d87e6 0x3d8636188f3106e)) (q (w 0xd341f98e531ead 0x3d8e34f8b889eaf 0x3d9645c835b10f9 0x1b0c41a89a70d56) (w 0x3da65c288f71ecf 0xe547ab8f6311ea 0x3bec19886bb0772 0xfcc7298037079e))) (q (q (w 0xe421a6c5d1069a 0x205a1c8c025004e 0xfce21b843b0012 0x3cd240bcb850d55) (w 0x3cd64d388f5170a 0x13c0498f490191 0x241c2878f0c9eaf 0x3cd44094f0d91ba)) (q (w 0x105c0064f358d26 0x24c0558f569ec7 0xbbc4bd8e69052a 0x23d440b8f690686) (w 0x23dc3618835134e 0xe541ec86d90c16 0xfcc239846f04a6 0x15d42b786cb0062)))) (q (q (q (w 0x3d8447b4f57871e 0x3d841f788069ec3 0x34013804d030e 0xe542f785cb1b5a) (w 0x1347a443ef877e 0xfcc30483ee9e93 0xe542f78f1b0062 0xfbc3028f5287df)) (q (w 0x17bc3658f57077e 0x15d41f9856f072a 0xefe018838f069a 0x15bc1f7c6cb1e31) (w 0x356c35d4f1b871e 0xfcc78d860514f2 0xe3c2ba83bf0062 0x3c6e1748806877f))) (q (q (w 0x3d4e1c78931006d 0x3d327abc38f0ae9 0x3c5c17a860b100e 0xf747ab83f31e92) (w 0xe542f78f5307c2 0xd341df838f1e66 0x20dc4e18ca6877f 0x24621f9c8f70d86)) (q (w 0xafc45f49199222 0x3d8a48cc9191132 0xd342ba8ca781ca 0xefe1df8f53871e) (w 0x327abc1991285 0x3da62ba8f6181ca 0x3d127b5c1890469 0x3d242b784c3082a))))))) (q (q (q (q (q (q (w 0x3d161df8efb0262 0x213a7b6c3030529 0x224c47888ef158a 0x1b2c7a24ac59192) (w 0x3dbe52e88f69e8b 0x114a7b8c04f0125 0x3c2441444138826 0xa541a18f09902e)) (q (w 0x33e443e4f7385fa 0xd42dd4f75970a 0x14dc7a48efa9eef 0x3dee036800c9ef3) (w 0xb144494f7d8a6e 0x12c0064f7f90fa 0x3de67298f789f03 0x23244788c0b10cd))) (q (q (w 0x23dc36188390ffe 0x181c7914c0b9eb6 0x3de42378f171816 0xefc7a283950bde) (w 0x1b2c7bb83dc9817 0x1cf42378c130ade 0x1aec77d8f4907e2 0xefe1df8e531816)) (q (w 0x3bea605c4150019 0xefe1df834d194e 0x322653c03507ad 0xcaa7a2c0c1055e) (w 0x22ea7bbc275068a 0x21127bcc8b319ee 0x24127c1cf3714da 0x193c5634f858c6a)))) (q (q (q (w 0x234c47f84430a1e 0x8d40144ac7920a 0x3e1e036806b071a 0x15ca7c4c9750531) (w 0x195c4544f8b9e92 0x221c7c28dfe9f1b 0x263c36188b11216 0x3e164098811134e)) (q (w 0x236a778c2751de1 0x3e3e356858b1692 0x14da7c8c975151d 0x13bc6d54f9380ce) (w 0x302c2b74f95806e 0x29f46a34f9792ba 0x95c5db8e5e94fb 0x397e0138e5e9a8f))) (q (q (w 0xdc2b784f51b5a 0x3e661c78f331a8e 0x3e6e44982d1109d 0x16ea7cec9c30d2a) (w 0x14dc7a485710d96 0xd46a38c1308de 0x3e7e1df8f991ca6 0x15c46098f491e85)) (q (w 0x397c21a4fa18ade 0x946d34e5f9826 0x31c4609857501ce 0xd341df8f991ca6) (w 0x3d247a18e5e9f47 0x2401b8cdb09ea 0x3e647298fa11f46 0xda72fcf9f077e))))) (q (q (q (q (w 0x15d27a1c56f0946 0x19ea7ccc631066a 0x393c7cc4f9f8c0a 0x3d4e7a98e5e9c9f) (w 0x36f47d1c95d0019 0x397c1df834d1f4b 0x21f40df88669f4f 0x23dc36188931172)) (q (w 0xde436c860b11ea 0x364429b806b0052 0x127c609833f08de 0xf247b18f9901ca) (w 0x95c1dc83cf049e 0x397c1df834d072a 0x304c72741bf9ea6 0x3e541df834d18e2))) (q (q (w 0x394c72f8fa7037e 0x364414c41bf9ea6 0x42409880e6869b 0x1b6635488f4877f) (w 0x397e4098e4f934e 0x15da7a9c7b114d1 0x3d8e00483bf0d96 0x3cae4c78f2b11ed)) (q (w 0x3d6c7ccc6a91046 0x3ea61df85769f4f 0x286c1c78fab8012 0x3e9e7d388f49f5b) (w 0x17bc7b18f170c0a 0x286c1c78579072a 0x10ee0df84cf0876 0x3c5e46b8dd311e5)))) (q (q (q (w 0xd47b1c6d507b9 0x4e436583ef0b76 0x241df843b0aee 0xfbe0df838f1436) (w 0x39c53c86050dbd 0xc41e28aed0aee 0xfbc2cd859d006a 0x2bb42bb443b837e)) (q (w 0x393a7d7c0330262 0x3ec65078e4f9eb6 0x15e42f78fb391e6 0x8d44bd838c9f6b) (w 0x5c40b9816d0126 0x9bc7a285d314f2 0x39a7dbc3d702aa 0x1b4c7db4fb994f2))) (q (q (w 0x10ec7da860b0c0a 0x1674267843508e6 0x3a2c2cd852d0a66 0x10ee1f78faf037e) (w 0x10ec00484151f51 0x1f14436443b837e 0x22bc44d88c111fa 0x10ee365843a8f8b)) (q (w 0xba414a4fa99e32 0x3eee028800c9f6f 0x10d27dec1830019 0x3eae2678c131f56) (w 0x3ef414d4fbf837e 0xc044ba88091f7b 0x10b43058f4d0db6 0x14cc2678fa91f7e)))))) (q (q (q (q (q (w 0x6fc1f78e8b0b36 0x25d414a4fbf8876 0x182c14a8f4c9f83 0xf8417a83f11b4e) (w 0x3ea42dd803507ba 0x14cc21d8fbf0272 0xfbe0df84cf07de 0x10ee453874b1171)) (q (w 0x2dbc01b4fa99052 0xf541e9870b8e16 0xd441a588749f7f 0x357e1ad8d5e9f87) (w 0x1427e2c59b0dbd 0x351c00680970ad6 0x5541eb80c91f8f 0x1f161a287c49f93))) (q (q (w 0x3f2e09a81311f75 0x16742e8869f1f92 0x1c2a7dfcfbf1f8a 0x31fc7df83c7078a) (w 0x11b4239846f099e 0x3eac7d6842d0a66 0x3f2a385c1bf07de 0x3f1c1f04fbf8ba2)) (q (w 0x2dbc7ae80369f8b 0x15dc71982b69ebb 0x174425182f51a6e 0x3d7412b8f9f07ba) (w 0x3efc36b860b0c0a 0x3f1e40f88a69ebb 0x2b827e4c813134e 0x17447e2830d07f6)))) (q (q (q (w 0x17447dd43d987b2 0x3c647df83d89f8b 0x166c216870b1eba 0x11b47d6859d0a66) (w 0x31fc7d5846f08e6 0xf661f781bf099e 0x2542385c4cf1b59 0x7847a64dad8272)) (q (w 0x88415782b11f22 0x13d431880511ab2 0x16ec1f083dd001a 0x133c21a84731b5a) (w 0x3a2c2e885330ad2 0x159c6a381390e16 0x105c1f781bf07b2 0xf661768296855f))) (q (q (w 0x23f21f7c2e31381 0x270648188d119ee 0xa5a6d6caad1155 0x45414c4f1985d6) (w 0xbb403c4f5d8226 0x22027c8c2990526 0x3eb65548fab955a 0x221c4618e2710b1)) (q (w 0x35b44424fbf91c2 0x10ce29684329adb 0x225a699c64f1a65 0x286c0df4fcb8c6a) (w 0x3f3e7b0833e9f9b 0x2dbe2d8866b16dd 0x17bc7d98fd1806e 0x10d423683d1079e))))) (q (q (q (q (w 0x166c267857918fe 0x3f4e0df8fcd055e 0xd3411181831f9d 0x3f5e7458fd59b22) (w 0x17bc30785c91f65 0x6fc7e685790b36 0x3ebe09c8fae9fb3 0x242c4438d5f10b1)) (q (w 0x3d1478a89091186 0xe541e581551fae 0x23d26afc59b0b3a 0xaf41f94f159f32) (w 0x15ac028809716c6 0x95c5db800d02aa 0xe542bc8fa70062 0x4d40718fba9e8b))) (q (q (w 0x3e9c2e88f4507be 0x16742bc83951abe 0x3f3a6afc59b1d16 0xe547d382010ba2) (w 0x3a2c1b6859b0af2 0x10d423986091abe 0x14cc21982af0bde 0x3f347e984cf1fb2)) (q (w 0x1a52219c417037e 0xf3c4a84d5f9efe 0x107c2f78f1692a3 0xf246904f458af2) (w 0x93c12482349a43 0x16c419885769f33 0x174c0fe896b046a 0xf3c1de826f15a6)))) (q (q (q (w 0x3d6c1ca8f1495a7 0x23c45ce88ee9e2b 0x1aa47d3c82b0fe2 0x3c5456988f50912) (w 0x3a2c30586051eb6 0x15e421c84350b36 0x6fc2678433055e 0xf3c1e88fd095a7)) (q (w 0x279e4f3800c9e2b 0x18c412b8f9f09ea 0x3f3654e86c29f3f 0xcfc1a188f511ee) (w 0x3c542e88f9f0ad6 0x166c745846d0402 0xe5463f8439086a 0x133c21982af0af2))) (q (q (w 0x6fe20b8ad3037e 0x22ca157c3010529 0xe5c45c44339506 0x3c56453889315a7) (w 0x3e7e10685e304b1 0x23cc46b87031ba5 0x947dc4fd391ea 0xcc5764fb98aea)) (q (w 0x286a7ebc56f1f42 0xe7445e4fd98b36 0x133c2b74fdb9156 0x3f7e60984351fbb) (w 0xe3a5decbbd114d 0x3127f0c56f1fae 0x4a606488090252 0x224c7f1c3ab114d)))))))) (q (q (q (q (q (q (q (w 0x1b0a1f9c3f31fcb 0x24644384fe79fca 0x6d415d49119222 0x3fae2f182ba9fd3) (w 0x1cf47f6c1331e91 0x6c401b4fef9df6 0x3d427f8c2b3001a 0x38fa7a8c8f7177a)) (q (w 0x38cc15d4aef95de 0xdc3188575049a 0x1ac0064e3f871e 0x15c4026893e9fe7) (w 0x15bc7f685749feb 0x3fe67f980289fef 0xaec1598ef30019 0x3fee070893e9de7))) (q (q (w 0x22227fec3510659 0x3dd27ffc89f0742 0x229c1ff88f50532 0x178c36f8e9d04b2) (w 0x17347f5820d030e 0x2e6c0278f0d0ce2 0x15bc2ba8ff712a6 0x10e41c78025004e)) (q (w 0xffe307841f1436 0x3bec29b85b31e91 0x3dd447a50019fae 0x15e47d94f75914e) (w 0x17bc1ff90012007 0xffe309846f037e 0x23dc4798e9d07e5 0x38cc0038feb030e)))) (q (q (q (w 0x15bc2ba8ff71736 0x10e41c78025004e 0xfce30785ef1436 0x2bb274ec2250531) (w 0x3fb429b500589e2 0x3ed4803cfd71df6 0x184c23783ff07e6 0x1c0c47a43f3837e)) (q (w 0x3ed62f78fb307ff 0x173436f820d19f5 0x183433881ad004e 0x40042378953086a) (w 0x17bc8018fb51fae 0x3f5e53c8b9a99f7 0x94304856f0aea 0x400621c8437071e))) (q (q (w 0xe4414a81d50531 0x229a0eac5ef1ee6 0x3f947c24f739f86 0x3f9648c887c9f0b) (w 0x23cc0ea8f850d25 0xa4a0eac8f50bde 0x75447b4f85830a 0x18340128e331fd6)) (q (w 0x401c2378531086a 0x400c67d90011df6 0x7560df85ef07e6 0x15ba1f9c41f1fa5) (w 0x3dc267dc6cd200a 0x6ac15982bb05ee 0x269c7ac88f49fd7 0x3d667ad86931026))))) (q (q (q (q (w 0x3fac01b500191e6 0x7542e4860ea013 0x224c63d88b8a017 0x3f1c47a4c7b914e) (w 0x1a4c806c813134e 0x15dc62b8036a01f 0x19b4808c5d10c52 0x40565b786cd2027)) (q (w 0x226c42b83971ab9 0x269c35688af1182 0xaf41818f551026 0xa6414b8f890686) (w 0x3f243494d5d830a 0x11940df90149eab 0x7542e4860d08da 0x19ee018867a9f13))) (q (q (w 0x35727e4cff50a6d 0x2b0a6aec1851e32 0x23f448590158cae 0x3a2c6ae88f31eaa) (w 0x17bc7e485790a66 0x1834715843108de 0x402c2e48f8911e6 0x20a43564f8983aa)) (q (w 0xd0c47a8f9d0e06 0x3e7617e8295018a 0x215a7aac7031ea9 0x3d5446f88851366) (w 0x3e7473581e10612 0x23cc3498813132a 0x30b412290090dbe 0x2e6c01b866d0c62)))) (q (q (q (w 0x9c2ba8ff71c66 0x286c21c838f004a 0x24fa616c5b3083e 0x3d5629b8e6b80da) (w 0x15e42998d5d1d15 0x1ac49f4d5d9eaa 0x21f416282889f3b 0x8d457783431126)) (q (w 0x7ec12c81cd0356 0x1d6401b866d04c6 0x3e740148a0f037e 0x10c46ae853700a6) (w 0x16cc0df8473185a 0x11942368b6f1f12 0x402c2e4860d08de 0x2eda507c5ef03aa))) (q (q (w 0x159c01b8d5d8cda 0x30b42d98a0f1d16 0x3e24232846d16de 0x17bc0df846f08e6) (w 0x75480585c90c1a 0xd410441d591e6 0x2e442dd84658c62 0x15d46368b9b000e)) (q (w 0x10e41c78025004e 0x282444a4a0f9436 0x1b5a616c6571152 0x24b444941d583aa) (w 0x23dc7c4c8a7125b 0x210a7e4c98f1f3b 0x21f4805c2c505ba 0x9c42e68f9ea02f)))))) (q (q (q (q (q (w 0x9c30486d10ce2 0x3e7e21c8437006e 0xc0c12c81d3052d 0x6b40138b05041a) (w 0xdc21a86131e0e 0x1b4423785590d8e 0x3fdc7cf86bb0e7a 0x3f840df85b115da)) (q (w 0x3d327cfc1d51fb2 0x182435d86dd0702 0x3e7c0ea8fd9086e 0x229c7518b9ea033) (w 0x184c6e188f71126 0xd0c23780cb0dba 0x406435d90071df6 0x7547ec81bf1f3e))) (q (q (w 0x3e7e33988549d47 0x3fbc21c838f1f71 0x3f84751860d08de 0x201a751c1d51fb2) (w 0x2e7c4534fb9862e 0x40662e48ea2973f 0xcb480dc27b1125 0x407e1cb88b4a03b)) (q (w 0x1dc4449901d1f05 0x1a4c40889f71026 0x143c1cb87b6a03b 0x237444c88bf10aa) (w 0x554060901d115a 0x1aec36881eb0686 0xdc33686311c7e 0x38cc50780cb0b62)))) (q (q (q (w 0x942b785751fee 0x1ede7ec8439071e 0x224c1448e47054d 0x20443ac893b1d6e) (w 0x96434d818f1026 0x250474d80371d6e 0xa243ac87609c7f 0x22fc48c8e9b072e)) (q (w 0x22b44418899001a 0x3e045c08aef1c7e 0x1b1c11582250ba2 0x44436e838b19b6) (w 0x318466880531e92 0x10c439e8fa10686 0x11bc23987b70d76 0x17bc80c860d0c1e))) (q (q (w 0x3a8c0ea8fd9037e 0x1ede7c188888ec3 0x1a5248cc50f14d9 0x16cc7fa496992d2) (w 0x11bc39e803315da 0x1d84636838f1826 0xe0c36e81d51fb2 0x31b4576849f0d76)) (q (w 0x7547ec87610066 0xe0e7af886683ab 0x3fc55d47618d0a 0x407c4474b81940e) (w 0x236451488c498c3 0x391e13d8aea9c7f 0x2252751c1b10575 0x225255fc88d157e))))) (q (q (q (q (w 0x249a7afc88d1452 0xcb41d383a903ea 0x110c2fd43a78656 0x22342828abe9f07) (w 0x225449c8896957f 0x35c0144ff5911a 0xcac11d81f6a033 0x36e4434432d865a)) (q (w 0x2ff445a501d9176 0x1a0a80fc84b10c6 0x214210cc6890432 0xc540f0502194da) (w 0x48c06943158032 0x16c457650238652 0xe9a812c5710aea 0xbac14943a78a32))) (q (q (w 0x9961328234a04f 0x2382616cc2d0d7d 0x4bc2b950298a1e 0xe7445d502b826e) (w 0x162c451502d9152 0x30a4458502f915e 0x40c6027800c9853 0x40ce4ba82fd0525)) (q (w 0x1b0c7ed86612059 0xacc05782ba9fb7 0x321461286bea05b 0x23f455e88d0a06b) (w 0x21cc512889ea06f 0x2bf281cc6ad1f86 0x374c45a4afd8332 0x3906720874a9ba7)))) (q (q (q (w 0xa64149830700f1 0x40f62c588fca077 0x23623e2c7c51181 0x1fec342503fa07a) (w 0x410e2c588f4a083 0x3fdc14c816d1aa9 0x20a2822c391004e 0x235c47a90391ea6)) (q (w 0xe3c36983ff208a 0x75420f8a1b0872 0x11bc7aa900687ff 0x41160b688069ea7) (w 0x41261779047852e 0x219c45c8cc31125 0x2bf40bc874aa097 0x412482588ee82f3))) (q (q (w 0x182c4538f530a66 0x3fdc14a4f5391ea 0x18442678391060a 0x3d4e7a98c13086a) (w 0x17447c0869f1b29 0x14dc45388ef2096 0x4136305846f200e 0x159c36686292009)) (q (w 0x6e434f82b2a09f 0x21f2828cd5d0ba2 0x23c443388b91a66 0x17bc82590511eb6) (w 0x3a2c82788a711de 0x6fc1ff8f53209a 0x34ce47a81d50c16 0x133c7fb869d0a6d))))))) (q (q (q (q (q (q (w 0x413660984351ea7 0xffc82686d31a65 0x1b3c0ea43ff83aa 0x10d47a984369a67) (w 0x34cc1ff86051826 0xcc7a443ff83aa 0x3fdc77d8aed1a67 0x2a8e5518aac9ea7)) (q (w 0x61a563cac711c1 0x327447b504d82da 0x4146411904f931e 0x3f5a829c8f5102e) (w 0xffc2b78575141e 0x10e4012838f1436 0x283e0ea84370c0a 0x3d527ebc1b50565))) (q (q (w 0x14dc7a98a0f08de 0x1b6a7aac46f141e 0x3ef4745505587fe 0x25d44048f550a66) (w 0x10c40ea860b0602 0x182c7a69055141e 0x14da7aac3ff03aa 0x119453c4fbd9fee)) (q (w 0x2e445cd85bb000e 0x133c2b7857518da 0x304c21a8025004e 0x16e2232c3ff1eaa) (w 0x40ac04945b9806a 0x3d562e688069723 0x181c7de85310d46 0x18146098435099e)))) (q (q (q (w 0x283c23286071e9a 0x411a232c3ff03aa 0x1a7c21b860b1fee 0x75435d8cd10986) (w 0x1cf2507c4651fb2 0x33442618a0f1fee 0x11947ec869d0d76 0x182c7a64a0f83aa)) (q (w 0x1b545078b05086a 0xffc2328fd90d76 0x3fd444c41d583aa 0x283e3278b1e88cb) (w 0x26c4177902b1fe1 0x107c2f78fd29fb3 0x205a7f8c1d51bf6 0x393c8205047934e))) (q (q (w 0x23c4381864f04c2 0x23bc47a88671172 0x162c46d50419eb6 0xce40b5903aa0ab) (w 0x415c1b59040a0af 0x182c302800d0ba2 0x10e421b80251fe2 0xe3c6d58dfb0bde)) (q (w 0xa4a7f8c1d5037e 0x3fc282bc299017a 0x7f40064a1b9436 0x10c46c880290672) (w 0x1b403a860d1fe3 0x1b403a8ff0a0b3 0x6fc82c85369fe3 0x22e282cc1d51436))))) (q (q (q (q (w 0x1b45d5505b8742 0x416650d853720b2 0x2eac82c846f0c19 0x11bc0ea8c131b56) (w 0xdac7965059a0b2 0x342e88ac4a0bb 0x1b46ce85b11fb2 0x1c4c36d4ac58a6e)) (q (w 0x3f6630883050302 0x224c45c83a117f5 0x304c5628fd897f7 0x6fc29b8ff11fbe) (w 0x41640ea8a1b1bf6 0x286c29b806d001a 0x286c29b806d1756 0x36ac0b6800c958b))) (q (q (w 0x14c43518c13052e 0x75482c8ac508de 0x2cc41a64ac59436 0x14cc7458b319b22) (w 0x6fc50d8ac5099e 0x81c1a04a1b83aa 0x22f46dc886a958b 0xa41b68e9e9b73)) (q (w 0x3fc61ad8b489fb3 0x416645d83a11129 0x23ba82fc2731125 0x27ac4e050618bb6) (w 0x1fb45a449eba06e 0x27ec46647ed8c6a 0x418e7948a98a06f 0x2cea832cbfb11ed)))) (q (q (q (w 0x2e6259dca650ca2 0x41a677d906781ca 0x3a3a835c5c903aa 0x3a3e2b785710986) (w 0x3e5c836cc0f1ed1 0x205a838c1d520df 0xde47ad88f51f4e 0x7f419c83431f4f)) (q (w 0x41ce2b78e8f0912 0x3d6c47a88250d29 0x78415e88f320eb 0x10c4014817f04c6) (w 0xd0c0d280dd07e6 0x16c401b82030672 0xfce81280e320e6 0x265446b89e5109d))) (q (q (w 0x22624f2c6951026 0x3044f288dd1f3e 0x4024780887d1fca 0xa40aa843100f6) (w 0xd0c1f983791a0e 0x16c401b82030672 0x1834237847320e6 0x6fc20f85ef0c1e)) (q (w 0x41c4003906b1436 0x75481280dd01c6 0x78415e907480f7 0x183423985ef02e2) (w 0x8ac479860f02fe 0x7f419c834306f2 0x10c47e943f39d1e 0xd0c19c81fd0052)))))) (q (q (q (q (q (w 0x107c47a9051102e 0x37430685ef1e22 0x1ec1f98c0f0aea 0x7540df906b20e2) (w 0xfce0d2825880f7 0x7544f2c95d127d 0x348c7ca4d0780f6 0x2b327cfc5b301ca)) (q (w 0x17447b48acd8ada 0x1ec0ea81bf1a0e 0x6fc56681d480f7 0x27940ea85d11ed2) (w 0x5cc19c49e583aa 0x3a7c7474d07a0da 0x7540df8d071f2e 0x17348294d0793ca))) (q (q (w 0x341c4f2834320da 0x1b4c1c94e9f83aa 0x41ae21a9053804e 0x41c64498a8510cd) (w 0x41ce4148a7b11de 0x96447a864d102e 0xa46b9822b205a 0x11bc30584310a6e)) (q (w 0x40b61a185ef20d6 0x5c481690530871 0x173474f85b1006e 0x1ec50d81bf20da) (w 0xccc06e8c6d1b56 0x341c4f28c0f0aea 0x3cc435f4a1b83aa 0x297274fc8f71e52)))) (q (q (q (w 0x3a7a52ec8f71cba 0x182c8324f318862 0xa42f78f31086e 0x17340b882b306f2) (w 0x1b54367869f001a 0x36ac2ba80dd1436 0x1ec0ea81bf181e 0x3e9a03dcd0713ca)) (q (w 0x3e5c74784890b9a 0x341c1a1807b0ade 0x225a03dc1d513ca 0x28a24f2c8bd13fe) (w 0x236c47c8a1b8a1e 0x22e44ff88929a0f 0x1ee20b807a9e63 0x2792132c1f904c9))) (q (q (w 0x7e419c49e594ca 0x40b612382349f4f 0x2332829c3790d75 0x3f6c35f4d079a0e) (w 0x10140e882589fb7 0x2b4c45341d184ce 0xdbc132802895a7 0x41962c5888e84cb)) (q (w 0x22f2835c4431191 0x13d433c4f799ef2 0x41d62a78d9ca0db 0x41de2b48cc51d15) (w 0x6fc0ea84cf0872 0x1f6c541443980f6 0x41ee4d58692a0f3 0x10e24d5c9ab11e9))))) (q (q (q (q (w 0xde44b64439882e 0x40b6126902c92db 0x232c4468afd1165 0x96283ec8a110c2) (w 0x1a7c2024225844a 0x42061b7833ca0ff 0x3a2c2e88f611989 0x10b40ea8fb32107)) (q (w 0x15e40df85ef0c1a 0x10ea7d9c07b0b36 0x173c8415085934e 0x393c41a8c9ca107) (w 0x15e40df908311ee 0x752841c07b0b36 0xa5a0ead083082e 0x36247e85083830a))) (q (q (w 0x41cc3594d8981c6 0xce41a182b511ea 0x3dc47ad85d303fa 0x38c0aa80c91b12) (w 0x11b4216860b198a 0x15e42f78da708e6 0x3a2c299859d0a5a 0x1934369869f0b36)) (q (w 0x31fc0ea81bf0d9a 0x3ecc21c807b099e 0x11b420b83fe88db 0x66444741d583aa) (w 0x364481d43ff90c6 0x1ace28288c488db 0x3e425d0cba11851 0x40b40dc4c7f99a2)))) (q (q (q (w 0x754385807a9b13 0x1b5c2cd8f4483ab 0x38c2bb470b80f6 0x17843664f45806e) (w 0x75421c870b0bc3 0x18146d341bf837e 0x7540df807b099e 0x6fe180880680f7)) (q (w 0xcec19f824f0415 0x10e60138e3483ab 0x32385c4a1006d 0x1cc2ac4e358942) (w 0x1b027b8c5350a76 0x143c55a4fb3931e 0x3b0e17f8ec2956b 0x359629d8d650a69))) (q (q (w 0x13142d7502d9d16 0xcec2bb8e8b022a 0x41ce072895d198a 0x15bc06e849b0051) (w 0x3a2c29d50878ae2 0xd0412c896ea113 0x38d671a8930a117 0x23127cacf9512b9)) (q (w 0x12a46d5508d8b16 0x423684688d0a11f 0x33141b980e51f21 0x3a2c2b850918046) (w 0x1afc32b9058a127 0xdbc76c50598d86 0xb6c1728840a12b 0xd4413a8328a12f)))))))))) (q (q (q (q (q (q (w 0x422603a9088a133 0x426e8498e8b17c9 0x247284ec08d0019 0xd2c58f509f8a9a) (w 0x16542c98a2e963f 0x428e3f88838a143 0x232a852cbf90d05 0x186485250a794ae)) (q (w 0x204c40c87ef0ffe 0x42ae036853aa153 0x42b617082e3107d 0x318a857cdff1e7d) (w 0x1ab2858c53b0a9a 0x350a67ec59519fa 0x88c6fe4d439ba2 0x373e1b18dce9ba3))) (q (q (w 0x13526fec4bd0d51 0x4c401b50b3893e 0x42de2e7800ca16b 0x3c1285cccd10d75) (w 0x32782ce911d76 0xdbc74850bb80ce 0x251e74589469d23 0x42f61dc83bb006d)) (q (w 0x424a6a1c3a31a85 0x42fe01b80e3198a 0xa2860c1850469 0x392401b4e519ca2) (w 0x1d2c4594e49a0e6 0x7fc11a50c39142 0xdcc7c241ff82fe 0x431e2f78692a18b)))) (q (q (q (w 0x1a4c40889f71435 0x432647788c911ae 0x2c4a865c3b71d21 0xb5c1f34125824a) (w 0x80419f50cd868a 0x782868c379219f 0x223a869c2fd030a 0x3bec29d50d58a1e)) (q (w 0x436602986fca1af 0xcea86dc2750e0d 0x15346ce50dd849e 0x211c3a58856a1bf) (w 0x43414a50e1908a 0x405447750e38216 0x6960d28ee2a02b 0x4052771d0c51d15))) (q (q (w 0x3a2a80ac8f30bde 0x405447b50e59cf2 0x439e1ca8d96a02b 0x1aec7b6806f1269) (w 0x3745ae8e50a1d3 0x22ec16b887e96bb 0x43ae24f89489ca3 0x43b6117822b03c1)) (q (w 0x2f7a877c54d0a69 0x5bc0dd4bdf97aa 0x8046da50f1849a 0x318c29b50f3801a) (w 0x43de2878bdea1eb 0x307a87cc67d0b7d 0x1c46fc50fb9792 0x43fe032800ca1fb))))) (q (q (q (q (w 0x10ea880c55708fd 0x423486151038e06 0x8c844508d91a2 0x39456b8db4a113) (w 0x25e64bc8e3095af 0x14ea842d08511e9 0x3f0c35550c39e92 0x441e0a580a2a20b)) (q (w 0x442645e8853112e 0x442e45c8dc1114d 0x44364498ad30655 0x32364628c8d10ed) (w 0x286e4778a1b11ad 0x230444d910710ad 0x224c883884ea21f 0x444e02991119172))) (q (q (w 0x1c1a88ad0551205 0x12a2150c5dd0542 0x24a42ee51178012 0x286e50d88c8a233) (w 0x203a88dc56d09a9 0x204c167819904f6 0x204449d88190fce 0x430e8618570901f)) (q (w 0x15c429d81311e91 0xffc5dc888ea23b 0x13142bb43ff9146 0xf44839800ca23f) (w 0x2d0423d81e0a243 0x448e03d86310a72 0x78423d84730a71 0x6ec14a91230462)))) (q (q (q (w 0x1b3479e83f507e2 0x39c36f800704d2 0x15dc2ce8e8b1e92 0xcc306860f1266) (w 0x128c80a866b006a 0x449621c8932a247 0xd431885d10412 0x448c25190150cd6)) (q (w 0x449e269856e8413 0x82489391250c95 0x82680a84a32246 0x44747ad85790db1) (w 0x1b663498813134e 0x1b3427890030add 0x1ec80a85ef0db2 0x3ed236cc2090c8a))) (q (q (w 0x1b7a104c6d90412 0x3e8486146d994ee 0x101417e8fc694ef 0x1ab41a18577024e) (w 0x9a43148813134e 0x17bc34985791d16 0x3e86366866d006e 0x3ed6876847b0a69)) (q (w 0x3ed40c789b50d25 0x5fc134823507fa 0x18b4006802900f6 0x38406b849f0c42) (w 0x3e846de85711a16 0x1b34326866d006e 0x9a420246218bde 0x1b6431088ee8c5b)))))) (q (q (q (q (q (w 0x183c30682090dbe 0x1b32310c8f5202a 0xf1436649b58262 0x405436c86cc9a17) (w 0xf1c36646d98412 0x17bc2bc89229f43 0x19dc0188a771eb6 0x23d431082090db2)) (q (w 0x235c13d8a348413 0xbf47e046219126 0x109c20485d89247 0x3f4c31d87010f1e) (w 0x1ab41aa83530d52 0x1c0c4d384590bde 0x204c32688ef114e 0x1b6486388190fce))) (q (q (w 0x82647a860d0412 0x1b660958135018d 0x398a3c7caf10d99 0x111c4b34a3584f6) (w 0x398e79e86cc95e3 0x22aa6d6cfad1b59 0x3eb645488a11272 0x3ed601980310ced)) (q (w 0x3fea7e0c2ed0125 0x166c2b88a771b7a 0x3f4e4998e149f8f 0x1ae47fdc185204d) (w 0x305c3a85003929a 0x1b347cc83d68ea3 0x77c8804c17830a 0x3414c829300ca)))) (q (q (q (w 0xcc2848d990b9e 0x61403d85d1182e 0x25342cf86b50d72 0x188c85c41dfa02a) (w 0x77e0ef856f093e 0x5d4194825b1c95 0x9d45188345219a 0x229c60bc8b910fa)) (q (w 0x1d644a686b50d72 0x1b347e983950ee2 0x431c40e86f71026 0x305a725d0150412) (w 0x305e36686b9072a 0x22e2880c94d0c86 0x15c4065887d1eee 0x392c4538f152202))) (q (q (w 0x1bdc40987710eb2 0x405410490c7103a 0x400c7e986cc9c97 0x3f1c3068e4b03be) (w 0x22e20efd0150412 0x77a725c87d05ae 0x77e10490150da2 0x223c43886e31085)) (q (w 0x3f4e56982a49f8f 0x4042863c2bd0525 0x14c4d150118b9e 0x1a3413d8299111e) (w 0x19b43359010a203 0x14d20efd01503be 0x8bc5795011a162 0x77e0ef860e95e7))))) (q (q (w 0x30be8668c2f07d5 0x1d643b886f7182d 0x25343498813103a 0x17bc10488a7202a) (w 0x12840738576982f 0x1b32250c0330012 0x112454850b187aa 0x44961e986cca247)) (q (w 0x46c46c8cd31521 0xcac291803f03ea 0x25a447890db0652 0x1f9c40987711022) (w 0x207437b83e91032 0x3f8d2a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(9,2804197857371571363849),(14,92367500042293),(16,224855228514332),(23,222656339492894),(29,22951403539),(31,175120599615421153544795630044149126985307461708562478),(32,1270064574820999191),(36,1072081766720310875290756890643),(44,14056689230934203318292),(61,129758010237125),(81,10330428913095199105044),(82,36573843294895178585915412),(102,27505866598602031528951835),(103,74962182506727572952645798),(124,871547569983300376564240580638),(125,102770500966292360578662429),(129,105563922088091),(144,23576414872910430543773720),(146,544992184660123679),(148,4381527892462799515929387417632904),(160,2988579729715277037593),(162,96718677547953526690521113),(169,121506840690840),(174,11363464596172608692259),(179,15679957665726782013475),(187,1878117601235132469),(188,37782732306603249683062825),(198,4827691387954879765471482304831651),(201,13208364209916566904867),(210,58337459986447837324140680),(212,70126220762172394527023240),(223,9187347842952517140628),(225,36573843294895179458445337),(226,31132865449903300232421401),(232,4827790424065085954034364730122400),(234,8633923006041897058458),(236,101716705083529),(239,614089292474669664137414918265),(255,71335294173751263377039523),(260,623996741797866453881425707129),(265,1342130966160039973),(266,792374714829109685930913316909),(268,1657385142991847469),(274,71938096881095543866368166),(284,11806208974138999431207),(286,104465886789671),(287,11437481256048577101871),(289,128452426897000134244384806),(306,71334150498142738969821340),(336,1022646675147966299555693518871),(343,1121502422705283220),(348,7010591510958125162646),(376,869295345141883030),(394,41210124826677110246101892497390469272),(406,6369414459848786694579663816376346),(420,24483146198677838979498014),(422,918837140468826260),(423,22952861781),(427,11363487112521276825641),(428,4464404833902109564957),(434,22971952030670855738851356),(436,37479504587904174864564252),(439,112163139592379),(449,12886278193),(450,70126220762173494508462216),(454,1135012671898730676),(455,14228742341),(456,1135019818925662394),(467,52174369257907161528940431837138993170),(471,210015244214303),(474,309507981736482249234144673822),(479,995400533492850834),(492,824258248618221716),(493,15906717853),(503,544971293200818201),(505,71938096822548198619160739),(507,1121499673456353444),(511,6288071919930440816244659912687672),(520,22951796803),(521,113263121064133),(529,20106297634198736015212106583418060828),(530,12544348966810664149065),(532,3099395315892465532956),(537,1585377032882847808),(540,138553297895597),(541,1711473424000327772),(543,22951829571),(562,9150639029330002755638),(566,616558220159672806966648078482),(584,27203708975719462916685852),(592,8191340770857976283292),(600,405366852450582597),(603,186922681638989),(604,32946217245302501107204124),(608,1712331),(626,1135028616361025692),(627,8560262141533687939208),(637,7017939052736485233372188291481618),(639,193522435727433),(640,13577299093040092782665),(641,23623016525),(649,216059739791394),(654,229254281846834),(671,103374594878162857919561753),(723,138553297944788),(725,139654017663206),(730,17047478490),(732,17047478447),(737,235851418828832),(752,1148546013588078782),(765,13208332667674530603049),(784,229262402961467),(790,58337681405931763935813792),(802,16913375466),(803,3121521),(820,1148547113099706558),(825,382838957366747161),(826,11437553318590417354777),(829,1144045712428351647),(831,792358097817801353149326803000),(835,1657454962382864432),(839,28991701042),(856,563009332753956884),(857,116561655005265),(876,7969853728537095381128),(880,213859441066002),(881,12544200348022960726041),(882,216058464321554),(883,216059135492124),(884,218257487577106),(885,220457182003228),(886,224855362748446),(887,544757999817130445397331189810),(888,3088737),(889,3481897),(890,22884794418),(891,3547457),(892,414376250057351193),(893,1058450378587496602),(894,186923151433748),(895,2878034374362090684444),(896,217708402933788),(897,14228103261),(898,222656205258780),(899,27716632626),(900,213860246470686),(901,986399931912011934),(902,217708537167902),(903,28253503538),(904,28723265586),(905,869297544769216676),(906,3514711),(908,3219733),(909,3252501),(911,3350805),(912,13577299091390087168077),(913,153387106943006),(914,23576045938027306682605586),(915,3350807),(916,2547993),(917,3449113),(918,3514649),(919,3547417),(920,3186971),(921,3219739),(925,25569230880),(926,1139531116745236628),(927,3318049),(928,3514715),(929,3252517),(933,1711436584052072507),(934,3186987),(935,1711436583984914485),(936,1346600480524247074),(938,14056698240332883968026),(940,3416373),(941,3449141),(943,139102986403949),(944,13577668421745044717672),(945,3449143),(948,3547447),(951,3383611),(952,3416379),(954,139650057699387),(955,3383643),(956,174277693636636),(957,981873240057274514),(958,23576414949485369715179550),(959,12886352043),(960,21542985790),(964,70730351788226115544768659),(965,3416411),(967,9408911456362802110622),(969,3187015),(970,3252551),(974,3449161),(975,3481929),(976,3514697),(977,3187019),(978,3219787),(980,10441334570166161858626),(983,2892117),(984,3449173),(985,27808430067875769167003668),(987,12618527811805132292154),(989,3449175),(991,27985068082),(993,193518408802325),(994,5111736730573594571806280740462645),(996,11806208974138462511129),(1000,11806208974139200823337),(1005,3514721),(1006,1121523314298650777),(1008,3023207),(1010,1896075923242672166),(1011,3481959),(1013,13245014476742516326422),(1014,563010433741979690),(1015,3416427),(1016,3481963),(1018,1121523315104096440),(1020,1616852746614145104),(1023,3481969),(1024,71032620136623418419798216),(1026,1751943139087884311),(1027,828761848514101396),(1028,959367887847751827),(1029,136901613240344),(1030,544996034964021289),(1031,113945723079175627482783785),(1034,66526628028441),(1035,208922913775676),(1039,1711466822836650043),(1040,981884784526180375),(1042,207266331328572),(1043,118761551593629),(1048,3137905),(1049,9298140916629932441796),(1158,112161730027669),(1159,16644882537),(1160,9150449851756031451193),(1161,864791196093849657),(1162,7084396501100978446393),(1163,1035944470648791124),(1164,188022193053721),(1165,25233924199),(1166,972894630655205529),(1167,206716307038264),(1168,1657385142991822917),(1169,918840439003750548),(1170,215509513912350),(1171,2877989338365145890834),(1172,31132717844420014532444178),(1173,1711436585125814325),(1174,1720475121737383995),(1175,869299194237984922),(1176,1148538865957069002),(1177,1148547112361484495),(1178,139104127639708),(1179,1860047126223708230),(1180,66527634972745),(1181,3383607),(1182,51176819464275359883681238952865660946),(1183,15772172434),(1184,1925266),(1185,1612347497450889254),(1186,140203773485214),(1187,8670969634171584471212),(1188,139101912670395),(1189,1139541013624758459),(1190,139103053766828),(1191,3137877),(1192,9408843900718117511326),(1193,140202699612334),(1194,23576857711881583510011934),(1195,2810197),(1196,93695551328666912121307177),(1197,11437260579666835947545),(1198,999920078253678739),(1199,8117553784117240520858),(1200,995399983804162202),(1201,549703412892529250378221551766),(1202,1531305793096949842),(1203,3800380596242677555223),(1204,36573843236356631646584852),(1205,140201558532283),(1206,9334908288042316177562),(1207,986401580642582683),(1208,130305752391836),(1209,986401031960510622),(1210,112163139592373),(1211,3383655),(1212,435612608831322165102727481892648509702180),(1213,1121496924677259414),(1214,188023401234511),(1215,188023401308239),(1216,179775386009630),(1217,38387453335714659312222246),(1218,3137879),(1219,869299193969549462),(1220,208915598630972),(1221,3023129),(1222,3088753),(1223,3383679),(1224,25301082222),(1225,1121523865061073065),(1226,3416405),(1227,1697907642758479940),(1228,37782289553216984526004249),(1229,227806659927695040259314450457),(1230,824258248953872534),(1231,25703686200),(1232,27918278712),(1233,4464526443738177142804),(1234,1148524020402397338),(1235,3416445),(1236,3121529),(1237,207274854023228),(1238,990910679573176515),(1239,1058467972921286810),(1240,1121500773102297238),(1241,1531270607113986073),(1242,1148548761762652315),(1243,1139515171880214682),(1244,27717001278),(1245,25636626511),(1246,227057674633295),(1247,1121515067961417897),(1248,13209003792540433449084),(1249,3449209),(1250,1040435979809480854),(1251,2629943),(1252,229256563884123),(1253,1720568580225597519),(1254,1720568580225490976),(1255,3136239260595223175193),(1256,113262516822174),(1257,3137889),(1258,69825901330505),(1259,1148521271623344282),(1260,869297544769233046),(1261,3121493),(1262,1148524020133961878),(1263,9371810785588751425694),(1264,986392784549527699),(1265,1121523865061089461),(1266,1720503713402372223),(1267,8191340768109130113186),(1268,190221686366234),(1269,76170960747886007856988228),(1270,23622918176),(1271,11585118262331840045082),(1272,986391132798877843),(1273,1612349146718330953),(1274,1612355194434936905),(1275,3383639),(1276,414377900465766420),(1277,69825901248585),(1278,572013783028408382),(1279,210015244263479),(1280,3137917),(1281,25300738118),(1282,101167350997015),(1283,4464580486933705687060),(1284,210015244214327),(1285,11437733460926311882802),(1286,25703686248),(1287,309517654766546326476800098345),(1288,206716306726967),(1289,206716306726965),(1290,1148549312122568862),(1291,1139516820946329748),(1292,13423149161),(1293,188031925125320),(1294,1148524020133863590),(1295,38388006954229444257472567),(1296,32342123319906909152313362),(1297,93090424349585941761245209),(1298,1711436584052072501),(1299,1697907642758479892),(1300,188023401234505),(1301,1531274456545533977),(1302,206716306628633),(1303,213310356422684),(1304,11363739320698083385380),(1305,193519415730201),(1306,767559398163359709213340688439),(1307,11806208971939909074975),(1308,896368328881499156793367478314),(1309,11437260579666835972118),(1310,495455339618820169),(1311,11437233557518980268057),(1312,1540276157235519513),(1313,188029843685398),(1314,11806208974138999439385),(1315,252563646918799811048087240722),(1316,45083936612377),(1317,117107921231941),(1318,93694149362605961423241238),(1319,93694149362606511313272857),(1320,1144042963648446502),(1321,108208232837436629502984230),(1322,1657384043480162352),(1323,1657385143260479561),(1324,1121499673590669476),(1325,11437274092115052650518),(1326,9371999958214516736103),(1327,193518945968153),(1328,1121496923871953046),(1329,8560226109437798056007),(1330,25636626539),(1331,1711487719396319340),(1332,186923151433796),(1333,13577299093589848498217),(1334,188021991727129),(1335,544992736429359177),(1336,193520221036569),(1337,208919893876828),(1338,1044949476249723016),(1339,70428120337833205308014750),(1340,15705358483),(1341,3449191),(1342,1616862092395864126),(1343,3137847),(1344,4685765759488022167590),(1345,23623073865),(1346,13208364209916567019561),(1347,93090424309049696622772249),(1348,8120926281),(1349,1076489516310028442),(1350,7969930299079226622021),(1351,959370086870974611),(1352,1612347497450889286),(1353,3121505),(1354,68725651243040),(1355,4612231013362907709496),(1356,25569517678),(1357,572025879535648860),(1358,210564866080828),(1359,65289853400927223680278664),(1360,572017633064190025),(1361,197370726670428),(1362,25636626535),(1363,2892119),(1364,1711436584052023349),(1365,188022595706905),(1366,208915598762076),(1367,194071923327032),(1368,544992735691022361),(1369,210562651267097),(1370,1540287703114391574),(1371,767553957074780194301421215794),(1372,1720444884026400827),(1373,4464580490782197825604),(1374,1477237859294978116),(1375,99140403611493486731755574),(1376,1148544913472151727),(1377,69827109437544),(1378,1058450378587398298),(1379,76775423657699924614561896),(1380,58830784970825),(1381,58337681405927365620793497),(1382,8670974137770540777659),(1383,959370087072440467),(1384,38388006945207401260163094),(1385,105565599031351),(1386,37782326356634788598030358),(1387,8670969634169906749587),(1388,23019380846),(1389,4612167954170756350020),(1390,13577290084189959888937),(1391,1896066026362380313),(1392,65288783480752204265234568),(1393,1148520721598955670),(1394,11363464597822077575204),(1395,25234964584),(1396,9408974521053384261819),(1397,5503500338),(1398,128656686538949),(1399,102266796671027),(1400,3800380598991456624663),(1401,112162870960283),(1402,1148531167630713006),(1403,1585317651268821061),(1404,93694149362606511313272870),(1405,11437274092115052650534),(1406,11437445232199628939305),(1407,524942193923181557990164701330),(1408,1657393389530570825),(1409,9371950397727291424942),(1410,923343489412317364),(1411,106115557154982),(1412,1585455090826338336),(1413,139103053717676),(1414,1076488965346123938),(1415,210015244181535),(1416,28186746909),(1417,66527366291478),(1418,1720480623255535743),(1419,14094177263506634424379),(1420,11585127268431583174682),(1421,1040435979876753577),(1422,4612181473767006535740),(1423,37782990633099316534140969),(1424,119860995194963),(1425,122609372348567),(1426,7969898771128894758983),(1427,10805797016),(1428,70124486750212318741995656),(1429,1058450378654703779),(1430,210015244607591),(1431,122606352302232),(1432,7527127368819182772372),(1433,210561980096537),(1434,954846689523851287),(1435,208915598770267),(1436,9187383865151929393302),(1437,572016533485453360),(1438,855787295844130979),(1439,60755311598650549368701076),(1440,12080996517),(1441,188020179755033),(1442,210564866203740),(1443,119860995530845),(1444,208915598762044),(1445,873801142920011931),(1446,22951977030),(1447,1711436584051974173),(1448,208915598319645),(1449,193524851769424),(1450,130307832791211),(1451,1058450378654703789),(1452,122608164495519),(1453,986392784616775839),(1454,4807512974382910690750731004510365),(1455,27717001323),(1456,69827109437496),(1457,65289410679062857581273236),(1458,28253823032),(1459,563016481123303480),(1460,574467049787519346391219757221),(1461,563016481123041336),(1462,1396149973036736537),(1463,9408897943914786971846),(1464,65289410679062857581273238),(1465,9298082356639026282652),(1466,9298154425228381888692),(1467,11806208975238712434713),(1468,14630756445),(1469,8633891473697612832933),(1470,1042417452724886877704731156502),(1471,196826004021351),(1472,4464580486933705687069),(1473,563000536325382197),(1474,15704498285),(1475,819747501359243321),(1476,103366442524835),(1477,16643858473),(1478,65289853509024612403929224),(1479,122605748281490),(1480,8117553791811473039506),(1481,812164833706213883912833777705),(1482,1053962167961600093),(1483,15503474834),(1484,1892498),(1485,1004404981955256466),(1486,1630362445917511754),(1487,1720503712999719039),(1488,9371810782839703068731),(1489,126458804101314),(1490,14966989000),(1491,122607761555607),(1492,111229809516710255802687512),(1493,15503736978),(1494,819747501359702073),(1495,188021186420761),(1496,959372835851509917),(1497,364816861537484828),(1498,8560293671679284551816),(1499,8781713157803979694253),(1500,11437260581316170539046),(1501,819754099503210553),(1502,105565599555647),(1503,864790095776915513),(1504,22951976982),(1505,130306960498860),(1506,23576414872910430543740949),(1507,3763473600595984924690),(1508,106388866615251497218408471),(1509,22971951954095916701679640),(1510,25703366706),(1511,572002236612665394),(1512,1270046982970499095),(1513,155585324793874),(1514,229253677801525),(1515,2804229396314603143186),(1516,104465954168855),(1517,206716306628649),(1518,563000534916046880),(1519,572017631318990901),(1520,572015983461023794),(1521,11437553315291949621270),(1522,8117526766917053014168),(1523,11806208975238779543593),(1524,3137857),(1525,4685765762786892619801),(1526,69825901273161),(1527,23019094089),(1528,1541641414099589639752234892959762),(1529,28790456400),(1530,25703391282),(1531,32039412254177979615510556),(1532,128656283091025),(1533,70730646814520908402647144),(1534,1441187618913329177),(1535,13577299091388744867881),(1536,28253577266),(1537,11806461178467314008105),(1538,193520154026057),(1539,572023680512360504),(1540,109962438058089),(1541,111613651992722),(1542,216060276678700),(1543,128657827389637),(1544,207997502350661949616833077266),(1545,13624737989),(1546,99135754491495030840434713),(1547,2765616392648058249579836897016572694307963001),(1548,28253528114),(1549,756688303973269527),(1550,11806208973589243666463),(1551,22951927830),(1552,113262651236535),(1553,15704514671),(1554,1035933475935215680),(1555,4464526443736432287763),(1556,9371810782839703584831),(1557,11806208975237974138905),(1558,1720501513976463487),(1559,6490816777526322822751895045996592),(1560,1035926878865449012),(1561,188023938105423),(1562,1531274456545533971),(1563,155585995964444),(1564,68726725247049),(1565,22951452691),(1566,136901614297152),(1567,193519348686880),(1568,25569517630),(1569,1765480880367058974),(1570,1765621069173342238),(1571,12618824985600273399832),(1572,210562651430937),(1573,66801121355896757796634760),(1574,208915598319661),(1575,12988048109547727036437),(1576,208915598368813),(1577,96718677547956825963823129),(1578,945901050953973773564379619356),(1579,986394981894971547),(1580,96718751605150747711701017),(1581,208915598368797),(1582,129206844178516),(1583,1139539913106489500),(1584,7822284278442500808763),(1585,98966449619093),(1586,25502392397),(1587,213330758180923),(1588,23622950944),(1589,7748752016769384271591084761776152),(1590,120960977551519),(1591,7018530795329298214214326133735450),(1592,959377234770280594),(1593,1558295504352665629),(1594,127007888449685),(1595,23622918173),(1596,11806488200064876847129),(1597,7084387493899106459752),(1598,92367097372725),(1599,626461740473937834767331590290),(1600,16980582464),(1601,8560262139884420497544),(1602,210015244263483),(1603,11806208975238712434729),(1604,1139541012752589002),(1605,96718751605150747711578137),(1606,15237965477968335142971),(1607,855785096552374419),(1608,22951927878),(1609,15436079215),(1610,210015244607550),(1611,210015244238895),(1612,23623958620),(1613,210015244214319),(1614,210022426263679),(1615,1715922041670615114),(1616,1751949734949642263),(1617,7822248249101095469207),(1618,1558296054712672282),(1619,7637816842660053696670),(1620,623988580810597178802244591769),(1621,9187518980837935972488),(1622,11437233557518980341782),(1623,869297544567750809),(1624,1616852746614145072),(1625,1121500773102297254),(1626,229253677752355),(1627,9408699765736214814866),(1628,1148521271623344298),(1629,75262532177552482250195093),(1630,963211045193030827897044484118),(1631,13577348634283650588713),(1632,544994933439209513),(1633,4612149924927094841385),(1634,104466155413658),(1635,126457663250629),(1636,120960776314901),(1637,12544195844423333355545),(1638,1531273906789720089),(1639,20871528498),(1640,139101912670389),(1641,3800349060048760324114),(1642,959370087072440473),(1643,1121513417821560985),(1644,122608432717980),(1645,120960977592474),(1646,414377898653687833),(1647,25569148978),(1648,1121515067961442473),(1649,22884876320),(1650,414377899324776473),(1651,25703448649),(1652,56631023517769),(1653,56631023542345),(1654,65289078637662383513960584),(1655,1612347497450889289),(1656,89464347867014655371427876),(1657,2695489),(1658,115463853326510728799469615),(1659,196819762864201),(1660,4612231013359887515701),(1661,77077655076579184211435710),(1662,1711554783766814749),(1663,11806208975238511067165),(1664,4464494904794943995929),(1665,869299194237984938),(1666,1139516821349032106),(1667,12618626915188203913322),(1668,25300713522),(1669,1148548761762930863),(1670,188021991727135),(1671,89464347849000257130405926),(1672,869299743591006356),(1673,1711436585125978189),(1674,945890769034245210116815806546),(1675,37782916629923850497703956),(1676,12544348966809523101721),(1677,1121523315305283753),(1678,4464404833902378024992),(1679,1396151622304178207),(1680,579413671530262612657850040474),(1681,1148547110146531482),(1682,9372022455321329320094),(1683,77078208343776361629188252),(1684,1711436583582261301),(1685,1148521271623278762),(1686,1531292598890307604),(1687,1711436583985127484),(1688,1139513522209980564),(1689,113811936993429),(1690,1076486766054400162),(1691,1035932928931324066),(1692,58337681392420414828036242),(1693,105565935509676),(1694,210015244001311),(1695,1148547112294277310),(1696,186925366026308),(1697,7707630123939681408462028938928172),(1698,10330559522983360274454),(1699,8707921659766834151599),(1700,7121303500596230414482),(1701,188023401308233),(1702,10403119255),(1703,1040437629345521833),(1704,14020088505352482988085),(1705,1720444884026400799),(1706,9187325324954648723604),(1707,8154442768665032343698),(1708,102266259726501),(1709,851282594758877330),(1710,9408902456310104449197),(1711,1693453527530020968),(1712,105565801291950),(1713,981897982089142466),(1714,66498779297111294199693458),(1715,130305551278274),(1716,995399983804268701),(1717,2878034384807786692636),(1718,623991300118846993629502046260),(1719,767592343199653063989620260905),(1720,1053968768722395188),(1721,851279295821291666),(1722,105013562237074),(1723,193519751274525),(1724,11437274093764252966950),(1725,194069977014292),(1726,414377899324776477),(1727,8043739782374401204373),(1728,70125372288515545213763736),(1729,136901614280841),(1730,14316384837782664077356),(1731,1121523315305259177),(1732,584377218714082317750443999394),(1733,945889565199456730109268525122),(1734,38085258972482823352860702),(1735,1067465274222354596),(1736,112162871140533),(1737,918837140670292132),(1738,8486331036854419472534),(1739,1139515171880214698),(1740,15436726471),(1741,70126184012814281074090120),(1742,990910679572979865),(1743,27717001295),(1744,69825095778354),(1745,3025545282055280410649),(1746,15906439365),(1747,13691846853),(1748,563008784206307401),(1749,990912328102273171),(1750,14020579440598725927004),(1751,208915598762069),(1752,93091900089109639502118932),(1753,9150562458790488350867),(1754,986391685037899923),(1755,11806407135271785529389),(1756,792352354387397219062169141280),(1757,25233924169),(1758,1058467972988494019),(1759,131405465313438),(1760,1711436585125814331),(1761,1040437629546848425),(1762,188021991530521),(1763,563016478237327405),(1764,210015244181551),(1765,7969714099905478328343),(1766,1121523865061089433),(1767,1711436583582212125),(1768,11476992165),(1769,64080152534292386418294848),(1770,188021991792671),(1771,1720563082667376671),(1772,11363464596172743024660),(1773,188574767521847),(1774,1711436583582310459),(1775,15532653963203970523177),(1776,28253528086),(1777,94569275646117),(1778,11806407135271382786080),(1779,208915598770261),(1780,878300893853974677),(1781,11437233557519181594646),(1782,7822248249101296885912),(1783,117580653994370105849659417),(1784,7859218298442515480729),(1785,999920078253383827),(1786,855785096552456355),(1787,959370086870974617),(1788,990909029500002452),(1789,1139540462862295221),(1790,1711436584052170821),(1791,1711436585125765173),(1792,959366237774971033),(1793,11806479192865622122537),(1794,37782916625420250870333460),(1795,1148520721666203814),(1796,103366442524693),(1797,101167216959509),(1798,1148524020133961894),(1799,959351393294139539),(1800,139649251500085),(1801,70125113957525223174865049),(1802,140201558532279),(1803,1053911039194341449),(1804,70125667485961969869537416),(1805,574473699432992604957456220296),(1806,1076488969238724799),(1807,5050889501158213557734320394002586),(1808,9298023808193998979221),(1809,534850852578098393427893010582),(1810,855785096552505513),(1811,3394583760615223238681),(1812,9187383865151459606561),(1813,1135029166586626245),(1814,1135029166586626257),(1815,11806479192865622122521),(1816,792339660444993427654208102452),(1817,102265051635863),(1818,9408830389920308936850),(1819,8191340768108593004690),(1820,563009333223899186),(1821,563009333223923762),(1822,1053963822665654466),(1823,12618608890893283524690),(1824,572025878327337019),(1825,571994493996662073095202496662),(1826,11437553315291882373142),(1827,45084674842679),(1828,5111716931693953180404876351537299),(1829,105565196853305),(1830,9150562458240799809673),(1831,229265087742044),(1832,8486367063999016386617),(1833,120960977461407),(1834,1711436585126027349),(1835,1148544913472209071),(1836,107212988154007),(1837,119860459299015),(1838,24093122663),(1839,207274854154332),(1840,6287846589754242737875687121018930),(1841,9408974521053384261815),(1842,1720444884026400823),(1843,986405430141468826),(1844,9187302806956243468435),(1845,1058463023441027221),(1846,121508518387863),(1847,1715931938416296016),(1848,206724830904441),(1849,4612230989720387518519),(1850,75264155603631956639121576),(1851,869298094323507353),(1852,1067454278904684692),(1853,9298154414233064259756),(1854,9298154414233064259749),(1855,130306423758996),(1856,1067456477927940244),(1857,103915929772194),(1858,4464575981683669950517),(1859,1693419987324641305),(1860,7859141737248313286809),(1861,121510733455532),(1862,9408884439712907468966),(1863,8191345281054807646380),(1864,8670956115125022998715),(1865,66526158192690),(1866,32946032777861764011687964),(1867,1117012562409136213),(1868,126455112474729),(1869,990909029500002451),(1870,815246651786821780),(1871,1144042963649233000),(1872,626463553862685261213461602450),(1873,855784546259722390),(1874,569500778867573644611941629976),(1875,869297544769233062),(1876,264946674347497482404600463388),(1877,65893504672012992762839186),(1878,846777897163497635),(1879,1441187619047546905),(1880,37782289463146641447387161),(1881,1148544911525994665),(1882,8633941001195530043449),(1883,864791194214801465),(1884,1121513418693992617),(1885,1139539911093215405),(1886,136901614297225),(1887,25637666878),(1888,1040432681274646678),(1889,918840439003775129),(1890,869297544701878422),(1891,5704826930),(1892,1148548761762881719),(1893,475424591503157567860467990664),(1894,1148544910922014895),(1895,855784546662473897),(1896,70124781916130796891324552),(1897,1040432131384615062),(1898,1040435979809628329),(1899,208919893876827),(1900,869298094726373530),(1901,113262516986039),(1902,96718677547956825762471968),(1903,9408663729243554046105),(1904,1148518521434792083),(1905,66801232166982084002750633),(1906,9408879922918737649830),(1907,990909029164458135),(1908,7969952814327376576658),(1909,1148531167496429742),(1910,855784546259771542),(1911,1693479915003781176),(1912,4612172441275964235802),(1913,5030517960476306921193488325591202),(1914,70125519893996081396629640),(1915,792358093796402129085296787512),(1916,6936804533563641110676),(1917,1053963273782206618),(1918,15348010855689907126297),(1919,1765453939111059511),(1920,12215083159),(1921,102815747006615),(1922,9335110967619680190651),(1923,136355079848099),(1924,1117021358837792828),(1925,1139540462862434491),(1926,9298276034514290409540),(1927,64080005230591513344573586),(1928,9372085536505458294971),(1929,69827109388350),(1930,105565600006207),(1931,1117009262800502852),(1932,824258248953856148),(1933,7121267470700773654676),(1934,69826169856073),(1935,196828018049131),(1936,196828286730440),(1937,139653682086088),(1938,1121499673456353443),(1939,13872816333525359730792),(1940,128658296529007),(1941,1860126299786100798),(1942,959372836119945369),(1943,13872771297529086025832),(1944,210019607298175),(1945,990912328102305951),(1946,1135035763185885288),(1947,116560715472954),(1948,869298094457921700),(1949,918840439138066596),(1950,1148556460089139383),(1951,13208922725546104094772),(1952,1616860992884236361),(1953,8670969634721742831774),(1954,8191340770308690239662),(1955,9371999958214517358644),(1956,102265185853589),(1957,64382827035356422594650261),(1958,139650460450984),(1959,1878139598783643834),(1960,628944270603787702757120868456),(1961,8634067138823836876949),(1962,1040432681140420756),(1963,13208350699117684908073),(1964,9298212957729080680552),(1965,16913350765),(1966,121508182917277),(1967,12618608884295005782070),(1968,986394983572717723),(1969,76776124719531572686340254),(1970,105565196886077),(1971,7084360442064772366398),(1972,8117553791814291906722),(1973,584364524697841972512619298978),(1974,846776247090618516),(1975,13209012799739688190056),(1976,9150575969589370847413),(1977,864793395117137981),(1978,9298212957729080680504),(1979,11584848046354197815322),(1980,13208922725546104193088),(1981,959373385405841557),(1982,8117540287062723698850),(1983,100067638714425),(1984,106663500767381),(1985,1612345296346865705),(1986,846777897163530409),(1987,343043842402840009338468825077048245657747),(1988,1720477324451766382),(1989,67103500542403732950990997),(1990,1035930177400332346),(1991,1711496515489341500),(1992,64080005239605309669081234),(1993,990910679572750483),(1994,8117553783566612283539),(1995,8191345281054807646370),(1996,8707723493685574607012),(1997,100065759666233),(1998,1720514708115996782),(1999,77077691974570931257827475),(2000,1148548761762930847),(2001,8191345281054606319778),(2002,8670969634721742938274),(2003,855787295844196525),(2004,1891617409095147612),(2005,14020579437296499785780),(2006,8634112164374011387962),(2007,1053962722549948575),(2008,1135035757078839388),(2009,227057674862654),(2010,131407344877727),(2011,869298094457921684),(2012,614076294640320205283031974036),(2013,873787398487720084),(2014,8117553799512148492474),(2015,628937620109773210803749224530),(2016,6826119565520749650066),(2017,864790092890742843),(2018,1058452575395954836),(2019,841863306497923736609925775414),(2020,1860126296564482158),(2021,1053942376752324662),(2022,572025878327312444),(2023,8080547705979137245346),(2024,77077691956549934269186206),(2025,93698835407558386215436310),(2026,66196215769284165007417492),(2027,1040435979876753583),(2028,7527140881267734896796),(2029,14094366441083625750655),(2030,999919527558463685),(2031,999919527222878402),(2032,70730757630114233625125050),(2033,102263104725047),(2034,1116998272919437369),(2035,210019204644991),(2036,1040435979809579158),(2037,7010587002960048537755),(2038,122608030015637),(2039,5132029053067990172542396003819706),(2040,1711436585058705461),(2041,959373384130732181),(2042,8634112164373742952502),(2043,990912328102264981),(2044,7859231816388424515733),(2045,846777347407716521),(2046,94905288791508336031121434),(2047,7084387493899240202298),(2048,9298276034512546070632),(2049,9335047917223487643817),(2050,131407344656581),(2051,579426366432104320314365223098),(2052,7600914342914192294043),(2053,819738703185780789),(2054,1697995610467500124),(2055,9297996781644472451164),(2056,8117526769666906030235),(2057,77077839602567815974469826),(2058,139654621634790),(2059,819754098429468729),(2060,986400480124199067),(2061,12214296627),(2062,792351145461577602233971179552),(2063,96721887853441084459483196),(2064,12618608857901358006327),(2065,52177918696913520918137652931048202258),(2066,9408893440865653530778),(2067,846777347407683748),(2068,139652204838995),(2069,990912328102043799),(2070,542282119923364961535164383378),(2071,1135023666812919866),(2072,106663500800151),(2073,918840439003750564),(2074,1720501514378666043),(2075,8633977016247647002706),(2076,14020390289414376366172),(2077,75263454537274165730443410),(2078,1135033556780425301),(2079,1135033564162474077),(2080,76170960747892609490681960),(2081,16912195669),(2082,828761848514125972),(2083,229263878889532),(2084,1121496924677275796),(2085,7084369471804015435835),(2086,11544101029),(2087,227066198704358),(2088,209474012659942),(2089,1139540462862295213),(2090,1053958869426716765),(2091,977384485380456601),(2092,1720501514379116671),(2093,105561639608375),(2094,959372836052836505),(2095,12214247475),(2096,1612415117818658854),(2097,209472670449791),(2098,954863184950042678),(2099,127008291381403),(2100,8634116678970970251451),(2101,13422616647),(2102,1144045712696926382),(2103,70730278001244872233148578),(2104,13208688504274579947623),(2105,9298158932676165722259),(2106,1121517267789979801),(2107,8228243272802927886523),(2108,28790456393),(2109,563016480854868028),(2110,767592344971126034494074978376),(2111,75264229323048209081565344),(2112,7527140881267734954138),(2113,828761848849703060),(2114,1878139595965022300),(2115,8191345281054673428652),(2116,986405429537317021),(2117,589325654989379256912983703718),(2118,114857250977276006262849608),(2119,579422437386238531228627591315),(2120,542281817286041157509485797540),(2121,999919528095088794),(2122,918840439406518426),(2123,810731503931039785),(2124,11585118262331840045098),(2125,67103463621890688830242968),(2126,873798943896707223),(2127,959377234703327385),(2128,1747465381138309164),(2129,3137899),(2130,111229809381552786005377128),(2131,111229661807600196328947814),(2132,113949892475685701648449610),(2133,990909029164687507),(2134,756688308402659385),(2135,7708202085186409943925386285776955),(2136,1148548761762848927),(2137,71335294317890093301997764),(2138,113262516879515),(2139,15771910290),(2140,1139540462862434485),(2141,959373384130699413),(2142,113262651236539),(2143,67103463621896187059593390),(2144,71333560148283137287602345),(2145,67103500542409780936261790),(2146,842274297536159913),(2147,103366241058873),(2148,1035944475950522472),(2149,8670956115125022974135),(2150,96718529974004236287385648),(2151,1058449279075852442),(2152,1139539910891774106),(2153,58337349310489194053025928),(2154,116560447037494),(2155,8634067138824910356628),(2156,186926976696405),(2157,227054654545973),(2158,846779546028302490),(2159,990909029500231833),(2160,114857250887196314448920600),(2161,101167217778845),(2162,71637009259452786955165844),(2163,1139513522210029631),(2164,76473229051235223052034201),(2165,9335110967619613073595),(2166,6973698017312745242760),(2167,990909029500354713),(2168,126456052408487),(2169,71032472450065443151257762),(2170,8117540287061783961752),(2171,572017631520317493),(2172,193521496465500),(2173,871613154209068515041629929496),(2174,990909029500035225),(2175,873797844385079445),(2176,35228355431970641390283613527247093811),(2177,1711484419519758461),(2178,14020390286112150356027),(2179,10330469446043144757268),(2180,693317151244629872756876836884),(2181,1711473424000327788),(2182,777484379973568798378479206426),(2183,693322591410818138589370974228),(2184,10331041472471563173908),(2185,10331041472471563935800),(2186,1135035763185762397),(2187,1053955576194228371),(2188,7261360160768187233310756407853074),(2189,584375104274696800442441564315),(2190,67103500542409780936302778),(2191,999920628009640090),(2192,631425590553520425547173478559),(2193,1612347497450889295),(2194,1148548761762848943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x305a0face9310f1 0x305e10490150da2 0xfa653c033194d 0x22e4866825d068a) (w 0x1bdc78b891103ea 0x223a01fc693103a 0x305a893c8d9156e 0x1aea60bc2090d6a)) (q (w 0x356c073912987b6 0xfa895d0b114f2 0x443201fcaef1e2a 0x1a54409877115de) (w 0x22d2886c911114e 0x229c0fa83451d26 0x44ac5778911221a 0x15c436880cb2022))) (q (q (w 0x40542f78c171fc2 0x7d60ef860d0412 0x143c46c9123224d 0x204c78a87bf081a) (w 0x204449d88190fce 0x229c47891010d26 0x305e28788d69223 0x3c5c488d0c71221)) (q (w 0x166c2bc81df0bde 0x25341c38185204e 0x431e0fa860f0412 0x227c44491071089) (w 0x22ec8838ea4a203 0x12243198b9d112a 0x225457d88ba9d4b 0x35840f0818f1286)))) (q (q (q (w 0x3a9435d8291051e 0x14c75b91092202 0x437c018812708f6 0x147c53b85350a76) (w 0xa1422c81bd0bde 0xa3e2b785711fc2 0x229c46b901b1d25 0xa3c31088a688f7)) (q (w 0x1fbc3f3893b0e5a 0x204c40c88111036 0x431c2b8912b0d26 0x40542f781f50da2) (w 0x183c0ef860d0412 0xa3e60b90da83eb 0xd144b4852311ad 0x9d486d88b905ae))) (q (q (w 0x229c43e86931022 0x18861c38ffa8a47 0x166c4a68f170a46 0x183c10485ef0af2) (w 0x38747f586768a47 0x148c2b8856f09e2 0x77c0fa8fb50c1e 0xfe01f88a68a47)) (q (w 0xfc1c381851221 0x15e42cd894d1e2e 0x77c30782090bde 0x40c59f403f8a46) (w 0x29dc23d82bd1d6e 0xfc2b88f491e02 0x3ed4307860d0a46 0x21f201fc1df03ea))))) (q (q (q (q (w 0x1a4c40888a7051e 0x4054368803e8207 0x166c861403f8412 0x7d60a5885283bf) (w 0x12a2104c0250951 0x984617428f89e2 0x37041cb875488f7 0x38ea291c27b0696)) (q (w 0xfc47947558b16 0x36f462b8570807f 0x15bc73685769223 0x236c33088e095f7) (w 0x30be79488f68cc3 0x41246ca85cf1f01 0x22e262bc2ef0ba2 0x3270ec7031c82))) (q (q (w 0x1c543884e3b82d2 0xc1c2a781288e23 0x29b487d412980e6 0x18f41aa87bb0fb6) (w 0x2a6c50f88371076 0x224c32b850f1412 0xf8c62b88d70e06 0x2d1453247159c3a)) (q (w 0x33aa50fc8f10e06 0x2d1646488d70e06 0x182c4538715143d 0x22e270ec03f168a) (w 0x315c44986d31986 0x387401f88f710ce 0x2fc4274cc3914e 0x3c03e809f027a)))) (q (q (q (w 0x117c2a385c700a6 0x1e743dd87db0a52 0x10ec414882d0f62 0x110c28785050da6) (w 0x23dc46488d70e06 0x330c305809f860a 0x330e70e803f0bde 0x193c58f86d31171)) (q (w 0x3d6c2f788f110ce 0xfc70e88f71986 0x232470b88d6963f 0x330c01f8b1f0c16) (w 0x1aa258fc8f5114e 0x3e044034cc39cde 0xe5453e89429c3b 0x29f64bd89b1031e))) (q (q (w 0x3a2a736ca011bcd 0x39be855806d2106 0x173c3058fdf001a 0x3a9617785d118ae) (w 0x297675285ef14b9 0xf047f0c1b91965 0x3d2c6ca80930062 0x14e440485990db6)) (q (w 0x152c75c909f0a6a 0x3a94322807b14ba 0x2bec4d84a5d85de 0x3d2e250841d1c2a) (w 0xa5c1ea80730125 0x5c40b6897b1966 0x1ec8448f4b0ba6 0x2974752864514f2)))))) (q (q (q (q (q (w 0x297601f82ef163e 0x14e4752c06d1281 0x406e01f86110a96 0x8c4841ca8f127d) (w 0x10c4216864b0466 0x406e308901b00f6 0x431e794864f1209 0x96c8638cb10bb1)) (q (w 0x15dc59383bf20fe 0x142423f843d0832 0x25d45c4800d0942 0x42247ad85ef0db6) (w 0x14d42cc909f002e 0x191403d853900da 0xfc308854b2036 0x406c7a88301163e))) (q (q (w 0x2c7c01f8a5d0bde 0x32c682588a6964f 0x1b327a8c6d311ea 0x3d44593501b9f6a) (w 0x39e2593ca5d007e 0x15bc217864b0a66 0x39e66098fdf00f6 0x3d465c4817121d9)) (q (w 0x15dc0dd803101cd 0x3d447c2841d21da 0x247400c8f51001a 0x39bc8448e8b0d3a) (w 0xfc30583051cf2 0x297658f8a5d164e 0x39e452e869d0a69 0xfc593860b060a)))) (q (q (q (w 0x351c15d4a5d963e 0x195c47b4b1f9b12 0x351e5a288f4964f 0x19ea73cc4d30c95) (w 0x195c485467b8066 0x412e12981ba9ea3 0x351a83fca5d1e99 0x351e83f803f0c16)) (q (w 0x10ec287827519bd 0x235c453887d0e06 0x297436988f520ff 0x32c26a3cd47007e) (w 0x1f1445750ed8da6 0x440672e89f28f8b 0x17bc46488f7164e 0x44367298a76a20f))) (q (q (w 0x29dc61f81191249 0x15e4373801304ba 0x117422f86891242 0x1ff421d8b5118a2) (w 0x29ec4d387a10fb6 0x229c2f787e30fd2 0x4e4f988b90a0a 0x2e0a3f4c6d3007d)) (q (w 0x1934366910d0af2 0x1ec29a4a77914e 0x37fc2bc8633187f 0x4a886c8a70876) (w 0x110c28287e914ee 0x29742f788c910fa 0x351c8838611037a 0x11cc064401391ea))))) (q (q (q (q (w 0x4f4427880b0a72 0xa241f687c900a6 0xb4c130875b0dee 0x443445c8829105e) (w 0x219c2a5829d0da6 0x229c1a882750c16 0x351c7a6887d21da 0x297401f80130c16)) (q (w 0x33cc3e4401391ea 0x1fa613088571726 0x202e16082d91085 0x21dc79f8f411101) (w 0x4e00988ee94bb 0x9ec0cc82c71501 0x22e443388f71126 0x315c5c9c8a714ef))) (q (q (w 0x33ce01f80130daa 0x20dc6a3c07d1bc1 0x22d445e8fdb14fa 0x307c46b4a7d9186) (w 0x176c0c7897b00fa 0x2ae441b87bb14f6 0x229c53e88f70bde 0x4c86386d50bde)) (q (w 0x2e4a53eccf3007e 0xfc0098a7d0daa 0x2e4e85990b894fb 0x232447b8bed11ad) (w 0x29f653e88ee99e7 0x29f43058cf311dd 0x27f253ecf4d007e 0x235c36a850f177a)))) (q (q (q (w 0x4c47788c911ee 0x29f601f8a7d0c16 0x235c427839d139d 0x22e4453887d11ee) (w 0x3d0637b901e977b 0x42ce004828f0aed 0x29f2351c6a308fd 0x29f601f80130d9e)) (q (w 0x41403d89351ea5 0x1a7429b85710a6a 0xfc0098a7d0b36 0xc041858f4c8027) (w 0x23fc72088ba807f 0x322a53ec8a911fa 0x212c45a83ff138e 0x237c4708c6110c6))) (q (q (w 0x322e4ed8d1887ff 0x150268cc30f1779 0x259414a4e4199a6 0x1a92863c68d12cb) (w 0x41403c50ed861e 0xe445795107809a 0x2bce8838295052e 0x29f2886cbd51069)) (q (w 0x2bf441f4a7da07e 0x1d8c37b8c591086 0x22e43a58829105e 0x5e44374c598b16) (w 0x162c62c88c3113a 0x31662a886a482f3 0x1afa81fcb450026 0x162c593884f1892))))))) (q (q (q (q (q (q (w 0x23dc46b903f2247 0x43dc485503f91ea 0x40fe81f88eea1ef 0xc14183817907fd) (w 0x3d320bcc2bd05de 0xfc45381791a32 0x40fc01f8a7d11ea 0x5e660b870e807f)) (q (w 0x9ec4458c531085 0x10e473d829487ff 0x2bcc37e857100a6 0x10ec41487b111ae) (w 0x315c6584a7d8e06 0x33dc2f988f1013e 0x29ec53e85511192 0x23bc381843b1052))) (q (q (w 0xfc35e80130d4a 0x1bdc717409fa0fe 0x32c44774a7d905e 0x27c177830515e7) (w 0xfc36988f520fe 0xafc1618846807f 0x10f427c847c813f 0x9ec1648a4e9a33)) (q (w 0x40fe13d870e949f 0x1b3283fc9c7149d 0x1e0463c5127994e 0x31e64258781873a) (w 0xfb4492825f1819 0x27dc3ed87831612 0xe643ab875d0eb2 0x273c51187b30736)))) (q (q (q (w 0x143c0a5805b05aa 0x21023abc34504ea 0x28aa3aec09f0592 0x21823d9caa913b6) (w 0x2db24e7c5f30bea 0xfa5bbcb77138e 0x1b545de512b8d9e 0x20da896d12b007e)) (q (w 0x3ca45778b1702f2 0x1b5489588f7114e 0x2f7c4534179807e 0x23dc79488d70a1e) (w 0xbec35285511e8e 0x5e48958013225a 0x236c5598a6497bf 0x222a559c8b51096))) (q (q (w 0x1704427814b14da 0x1f6c41b87bb0a1e 0x1e27a3cb171076 0x44be177829514f2) (w 0x229c7948f471565 0x15e436a88f7225e 0xfc89586b90b42 0x31646794ab397be)) (q (w 0x143c81f4f47860e 0x20dc46b8f47112a 0x40fe47b8f29162e 0xa540c180b11b29) (w 0x253480186a50526 0x229a897c3070d72 0x2f7c559912f207e 0xfc36a912b0026))))) (q (q (q (q (w 0x2f7e26386489567 0x2f7c35d81070715 0x9ec6678a4ea07f 0x230c814889d199f) (w 0x223a897c8b110b2 0x44c645a884b149e 0x2992899d0211129 0x211444488ab1666)) (q (w 0x293c42751359e6e 0x1d8c45c91379126 0x3ca489a8b17106e 0xfc89586d5225e) (w 0x174c0b68296a25f 0x15c42b79107083a 0x44b4559912f05de 0x5b47a3817882db))) (q (q (w 0x2f320bcc0132256 0x225458b850f04f6 0x3ca40bc88a911b2 0x44ac01f86d511ee) (w 0x234c2f98ac682f3 0x39747bc4ab391fe 0x22ac78e88a0958f 0x143c5bf90369cbb)) (q (w 0x3ca455c883714f6 0x23bc72e88d7158e 0xbec35285511566 0x1b54895801302f2) (w 0x31620b6c16d007e 0x44ac47b4179861e 0x44b40bc8f4c958f 0x44da0bcd12b0026)))) (q (q (q (w 0x24644454b7f8ec6 0x1eec5bf8e5d908e 0x44c432b8b17106e 0x195c58b88370ec6) (w 0x127c6688294962f 0x400c2b8856f220e 0xfc0b682ef18ae 0x143c3dd902082db)) (q (w 0x1b0c46c8895106e 0x39925bfcba1162e 0x211444486571666 0x2dfc4548f37113e) (w 0x2b1c89586d502da 0x316201fc03f02f2 0x4c0bc803f060e 0x235c5f688c8807f))) (q (q (w 0xfe563803f11de 0xcb20b6ccdf2071 0x19943624179807a 0x66c2ed432d8746) (w 0x50c2e0419b8cb6 0x2cce0a18e40958f 0x37d40d383d31da1 0x1742c686fc96ff)) (q (w 0xe6c0a18d1c97db 0x2486490842698b3 0x2aa268ec3091c25 0x337e13a858b19be) (w 0x28bc492819b0dc1 0x8cc5e14e138dce 0x105620a8d629787 0x114a3bdc1270ef5)))))) (q (q (q (q (q (w 0xba450b4d6389e6 0x3c762cd85349c83 0x2e823aec3e30eb9 0x4e44a84ba18636) (w 0x3d1e13a8ffc92a3 0x434a7cfcf9f12b9 0x167487e4ffd84d2 0x12628a8048a043)) (q (w 0x29321acc2d706b1 0x9d4702451584e6 0x38162bd85be949b 0x2cc27a9c5331ea5) (w 0x16346be4b31804e 0x29630180a49afb 0x3faa7f7cfef1e39 0x166c8084feb8062))) (q (q (w 0x6365a0818ca023 0x3aa739c2cb1ce5 0x175452e4ea19d42 0x39260728e4894bb) (w 0x203a5aecb5d0051 0x401c29a45f98bf2 0x11ee84b847a901f 0xe9a765cf491d95)) (q (w 0x9e402443a78d1a 0x3f162e78fc48093 0x39da7abc5f51ead 0x180c0e1437f86fe) (w 0x180e2cd8fee8387 0x3a820c6c18d0315 0x31446c24e77800e 0x14642238aea9b0b)))) (q (q (q (w 0x3fbe2878cde9d43 0x1334284500791ae 0x401e80388a6a06f 0x401c81cc6cf11e9) (w 0x425e8869034a00f 0x16ec09b812d1671 0x154400a860b176a 0x143c84b88f6825b)) (q (w 0x401e45388d7200e 0x1b547f78f5121ed 0x401c45388d70da6 0xd143394fef91de) (w 0x22e4511884e8ce7 0x401e2f989f29447 0x23ca84bc0db022d 0xbdc15c4fef9fde))) (q (q (w 0x2bbc2c5816ca1a7 0x211c4118ddca1ef 0x143c13d8a490e0e 0x43f60a5873a9bbb) (w 0x222c83288430e96 0x43dc4df85511bba 0x4232658ccb10a1e 0x1c1c57588230886)) (q (w 0x4194675888c9bbb 0x32c42878ddd04f6 0x389401b4cb191ea 0x419617c8ddd8d96) (w 0x1f6c2a08ac719a5 0x20b414182810f76 0x8dc356816d1052 0x21d401b8fc30b16))))) (q (q (q (q (w 0x1c5c02f416d8a1e 0x35dc2e086e10296 0x1bf420882830502 0x1eec38787db1a82) (w 0x1d2c414882d0f62 0x431a846c58b0a1e 0x26544d387bf14e6 0x1f42a287b914e7)) (q (w 0x162c01b83d31362 0x16c40b682ef0a1e 0x5b6658803f0b66 0x1f9c4a18c571205) (w 0x1f42fa85450f7a 0x32cc4d8886d031e 0xdc28783d31d9e 0x16c4658816d110a))) (q (q (w 0x224a0b6c03f0b66 0x5b2658c84f199e 0x2c5c47b416d8d9e 0x235c0b68cf3025a) (w 0x29da58bcfef007e 0x2c5c7f788d702da 0x21dc0968bbc94ef 0x221c43a839d13fa)) (q (w 0x35342ba49fd8a1e 0xdc277812d2006 0x294a58bc1370b72 0x242c58b88d30be6) (w 0x20dc81a88c3211a 0x15143de87bb0fce 0x26c40c7807d0a1e 0x16e458189fd1966)))) (q (q (q (w 0x6e24fec16d007e 0x27f43ba8cb302e2 0xfc0b685b91606 0x229c7f788d714ee) (w 0x448c47b416d91de 0x3d6c73649fd91ae 0x27f40968715193a 0x1b5401f88f7168a)) (q (w 0x1b5436988f511ae 0x5b4477887d114e 0x386a01fc8f31fde 0x1ad46ae416d8b9e) (w 0x28a38ac567129a 0x52c1648a4f0e52 0x79412381ba93fb 0x20a4633424783d2))) (q (q (w 0x294e0428c190dc2 0x224c53bc27b179d 0xad470f82ba962f 0x2f3e6f087d6968b) (w 0x2e1458084b11739 0x2a645124b0191e2 0x162c47788b9164e 0x334a679c8f711ae)) (q (w 0x18c26f0c5410076 0x10e473c8e1f866a 0x128c33589310aee 0x3d12736c5b11a7e) (w 0x182c8764e79894a 0x4482876c5511fdf 0x43de01885b31cf2 0x1c3c01682771bc1)))))))) (q (q (q (q (q (q (q (w 0xb63dd88ef1602 0x2c060718ac521ed 0x348e4a080e51a45 0x25ac5808de1806e) (w 0x1f6c563802ca1ef 0x20ac41687ff0fe2 0x43da016c8f11fe2 0xb43584e6d9cda)) (q (w 0x23c46a88adb1052 0x143c1ad8e6d170a 0x156c46b88b90e06 0x2c02016c691007e) (w 0x23d2886c03707a2 0x33cc47a402d805a 0x1a12016c87d005a 0x17cc3fc4cf384ba))) (q (q (w 0x1fe6327850519ee 0x2ada67bc6cf0059 0x448e13983a1057e 0x1a22895c1ab1f29) (w 0x1f5c2e286c507ca 0x17021f2c8370ffa 0x44b62c68147828e 0x16246b586f707d5)) (q (w 0x52c6728dc5107a 0xe5442786c505aa 0xbe435282b50aa2 0x112422391231126) (w 0x307c2a0860b00fa 0x23bc3b187bb1436 0x44aa672cd7d0a1e 0x253424f800d2056)))) (q (q (q (w 0x37d42e782b50566 0xe5417c8ebb1e0a 0x399436288f11126 0x3396672883714ca) (w 0x1b8431f827917c1 0x18fe3828a2f0fe6 0xd5c1d182791665 0x140c31f8db71bca)) (q (w 0x1ffc3ed86f70d0a 0x1afc41c883b107a 0x29ec2a08193088e 0x35f4287875b0f76) (w 0x18fe13085f505a6 0x173c24f85d11ed1 0xe541088f05129a 0xcb436288f11766))) (q (q (w 0x20dc1f28a651aa6 0x339443385f50c7e 0x23bc45c8b271afa 0x1a4401f88d711ee) (w 0x21f467b802d0d4e 0xcb60188e22805b 0x1a222ecc4470bb1 0x82a31fc5051ad6)) (q (w 0x2c0401b47f3998a 0x1aea580cd231a7e 0xfac1a185bd0d0e 0x2f5a2dec57907ce) (w 0x1f84535468784ee 0x7523f0c5f51eae 0x2cce6c8802901ba 0x240a672c7f91165))))) (q (q (q (q (w 0x1f8267bc8d10ff2 0x16cc89047e18c9e 0x36de24f8d909aa7 0x14c358c6b111e9) (w 0x37ec3208b5c9c47 0x2d761bb90f3129a 0x37440c3822f1b69 0x17445ae86da9ccb)) (q (w 0x1a4401f802d0b9e 0x3c143678e6c9e0b 0x142782c691007e 0x27e2815c0650116) (w 0x2444d849f98a1e 0x36dc2bb50f38796 0x11b26dbc0e515ae 0xcfc01380231ba2))) (q (q (w 0x17d45fd446d83aa 0x2fee47788f710ce 0x286e41b87bb1435 0x3ca41ca91238d8a) (w 0x4b45bd8ab31b2e 0x75484391070b72 0xfdc14a8185129a 0xfc0168377060a)) (q (w 0x4b678285d30d22 0x14c37e8f2b0f59 0x8c46fd85792092 0x365c1ca88d7030e) (w 0x11b406e903b1ba2 0xfc0168a7906ee 0x2fec782812d0d22 0x4b636d8f05025a)))) (q (q (q (w 0xfc1bb82ef1711 0x2fec096802d0d22 0xfc01683771e4a 0x4b60968f050d22) (w 0x269c236cde711e9 0x3d6c79486bf106a 0x4b4559c8d711ee 0x385c464412d9e0a)) (q (w 0x43b45bdc8ef11ea 0x26c436783411a9a 0x385e348803f079a 0x385c10582232121) (w 0x1a4401f83cd1d9e 0x154437c884e9c2f 0x23d45bd858b137e 0x2dee28788b91126))) (q (q (w 0x32795c27f0dd1 0x1b3c5bd5091a10e 0x2dee782802d025a 0xb4782812d1c2e) (w 0x44ae1e68df49c2f 0xc1446b8e1716f6 0x4b40168691007e 0x1a942f7904096f7)) (q (w 0x12c01880930162 0x3c1436788070372 0x26c41778e0716f6 0x1a4401f812d079a) (w 0xbbc7038171005a 0x1a4401f802d025a 0x23c42fa8a0e805b 0x23bc45c886711ea)))))) (q (q (q (q (q (w 0x22f40fa8db8941f 0x3d5c2c58aa29b73 0x224c43388f511e2 0x3c1409686cf11de) (w 0xb646b802d16f6 0x1bf2096c4a30ae9 0x9041da494f929e 0x1afc3618e951a7a)) (q (w 0x2c446f386ad0b82 0x1eec4d387d7106e 0x23dc2c58c1f0f72 0x2764748807d095a) (w 0xc6c14e83b705ea 0x9cc5fa43b587c6 0x224c32b86bf10fa 0xfc1da88f711de))) (q (q (w 0x1b5446b88f50d22 0xfc36a8e6d005a 0xb21dac02d0d22 0x1b4c1da8ab30daa) (w 0x1b5447a43b5805a 0x2c9c35f4aa3805a 0x1eb44c78ab391ee 0x14c551858b0dfa)) (q (w 0x1a4401f836b052a 0xb41da88d70602 0xb601686d311de 0x1ab21dac6f50dc5) (w 0x127c6d546f580b2 0x79a551c6b91292 0x274c596424b8496 0xafc51d4b2d8b8a)))) (q (q (q (w 0x1aec26a89489477 0xafc163885a96f7 0x385e1e48e249bcf 0x219c532883117fd) (w 0x22e450c88f11192 0x120c20b8e189c4b 0x52c2828b2c9c33 0x22e4478884f1192)) (q (w 0x7d45fc85c49cdb 0x15dc71e85709d23 0x21a430088ca9c7b 0xbe46704f05939e) (w 0x25ec4e889b0a083 0x44d674888bca25f 0x22d442582c9111d 0x120c2648508a26f))) (q (q (w 0x1e442135139890a 0x3514442513b8042 0x322c5124d4590ae 0x44f60c582469917) (w 0x210a6dbcdb70019 0x322e2c588711916 0x2c5286ed0dd067d 0x6ac0f3513f94fe)) (q (w 0x450e0dd81e6a283 0x1aa2330c66111b1 0x3d6c5075063a0c6 0xc40198e78a28b) (w 0x9cc15f86f49cf3 0x1c3c139887ca28f 0x80c0fc9090a293 0x2804355514b92ba))))) (q (q (q (q (w 0x219a8a6c6c31403 0x232447788931f06 0x2f361398bcca29f 0x29aa8a8c49b09a9) (w 0x441c19f51538bea 0x455e17c8e16a2ab 0x16c4275159806e 0x324446b515b8a52)) (q (w 0x457e17c8b1aa2bb 0x11ae352846b03cd 0x4586478865111ed 0x458e016895d1731) (w 0x459647b8a1f11e9 0x21f2712ce2511ed 0x1c2c2b7505fa0be 0x25328b3c0350066))) (q (q (w 0x394839895d198a 0xb42e585cd001a 0x45ae53288cca2d3 0xb28b6c6d522c9) (w 0x114473a516f9732 0x258e04a8962a2e3 0x186630c90a30d81 0x1e2233cc2570cf1)) (q (w 0x458c0728789a23e 0x428e01685c922de 0x389288fc1fd067d 0x181c3028e25a2c2) (w 0x45ce18687dca2c7 0x14a46118fb30f59 0x23dc46b850f11ae 0x17b4158805100a6)))) (q (q (q (w 0xf7c8b18fb3872a 0xd401991690daa 0x13c44ae85790b92 0x34072857709da) (w 0x428c01685cd0b96 0x82c08a8db4a2c7 0x458c6dac4390b5e 0x3944ae8577098a)) (q (w 0x172c2e685c9001a 0x428e01690a3006a 0x15c25b9c02516e5 0x1e244ae516396ea) (w 0x417c511478981ca 0x2db442c516991ae 0x213a8bac887113a 0x2e628bbc89316da))) (q (q (w 0x1fcc1a051798f12 0x23c28bdc1390fe7 0x2a7435f517d96be 0x45fe01887f2953b) (w 0x9448c0c9e10019 0x9344f0506da0da 0x41b401b85ed001a 0x274433c85eca0db)) (q (w 0x3ecc1ef4679a0da 0x3947ca87f30af2 0x19e401a84f5001a 0x17242e685cb2146) (w 0x13cc2dd4679805a 0x389233cd0a30cf2 0xb430286070b92 0x28ee3b18a3a9c4b))))))) (q (q (q (q (q (q (w 0x45b233cce250cf1 0xb433c8e258b92 0x2dcc5ba908e8cf3 0x3e560da85ec96eb) (w 0x19e4071813922fd 0xb485185cd0b92 0x21b43f488d08cf3 0xf3c72b47e99182)) (q (w 0x125c3678db49f67 0x257401b85770946 0x19e47d9800701ca 0xb45cc8db5805a) (w 0x423e8718154a0db 0x11aa851cb970059 0x44544fc446b860a 0x25c711805093f3))) (q (q (w 0x1f72711cf5b01ca 0x388c46b50e3860e 0x2dd42f6845321c6 0xd0c4f086cf049a) (w 0x437433883cf1a46 0x428c00480e5006e 0x41b42d8802d0b9a 0x45a443e4e238cf2)) (q (w 0x3d945a488290eb6 0x1ac28b4c8f511e2 0xa5c02988d71eb6 0x1b3c34f8b750d63) (w 0x399486e8d230686 0x428c00480e5006e 0x16c471186070b9a 0x388e33c802d20da)))) (q (q (q (w 0x2dd2732c6d30cf1 0x1b3c7668d2305de 0x36d419d85b1006e 0xf348b7800901ca) (w 0x19e40168e651c46 0x38c1e8917e96eb 0x258c18386b09b6b 0x5ac0b783751966)) (q (w 0xcec1a0834322c6 0x19a436790731b6a 0x16cc1e880e30da6 0xdd6016867916ea) (w 0x15dc2b781090941 0x258e72e88b48d63 0x17ea57fcaff100d 0x66416680830fd6))) (q (q (w 0x16c44d745fb8886 0x26be322807a8fd7 0x21fa5bacce51175 0x409429d4a5d94ba) (w 0xa1e1ad828699cb 0x8226dacda500f5 0x14ec7fb8077083a 0x38c46a888b88413)) (q (w 0x229a711c7851052 0x3976427889313fa 0x7162fd868d0389 0x17ee15289c71db9) (w 0x22f24e3ca3d1191 0x3c144e34b7596ea 0x399618290c4938f 0x3b768828d5110e5))))) (q (q (q (q (w 0x18c2812d0ab0019 0x1f12836cc131b4a 0x38c23e2cd6d15e6 0x20bc3ad86f71b62) (w 0x35b676e8aef1052 0x35b444f8a4d10e9 0x226c4fe88569adb 0x36c66b688af1182)) (q (w 0x15a429785cf1f75 0x215c5bb88849dbb 0x2dde45788c11136 0x1d6c37b82871c61) (w 0xa1e5778829105e 0x38ba718caa70b89 0x152c4df50a3a0fe 0x22f431a8b74937f))) (q (q (w 0x213c851889296eb 0x3bf45d750a3914e 0x3bf641489a70f76 0x18c38fc71f0f9d) (w 0x170463487c30b2e 0x1d9c142851b0fb6 0x293c5bb8ccf13fa 0x226c42b83970296)) (q (w 0x147c2ad90a3115e 0x1d9e36786d31172 0x3f2e7e587f9112d 0xc1c48e807b0d49) (w 0x328438b491d8a9e 0x3c43b180610a2a 0xafc68b8829007a 0x247452e8dc10a46)))) (q (q (q (w 0x147c2ad8f5b0c8a 0x145613d834b0136 0x1cc18390e51239 0x228248ec54f1b3a) (w 0x145445488ab0ff2 0x14e228ac8931eb6 0x173c6d3800d00ce 0x148c0658e670ba2)) (q (w 0x3a2c7c94ca19002 0x17445db85cf001a 0x224c6508633006e 0x1454453854f1002) (w 0x14547f78af28a2b 0x98c12c45158a9e 0x304c7de4af383f6 0x14145c185790a6a))) (q (q (w 0x22e2650c89f1166 0x1b1c3b388f50a2a 0x1b3c36985b10b66 0xdc6df824a8a2b) (w 0x13c453c8e368497 0x1b34009824b1a7e 0x1b4c85188b88ecf 0x424c74590f49b83)) (q (w 0x1b3c6e088f49ccf 0x1b3c48e87c49b83 0x153c352830f0da6 0x14566e085150026) (w 0x225c46681c510d5 0x193c4e341c590a6 0x29a0e2cf5b038a 0x440418a551316)))))) (q (q (q (q (q (w 0x232c44a814b04c2 0x3d6c0e2885110d2 0x29e7828b870d9e 0x354c01b85b11b6d) (w 0x29c69185d10b9e 0x283a053c5150d9e 0x1b4c52e8f5b06b6 0x43da053c6cf014e)) (q (w 0x11547e841c58b62 0x174469185cf1aa6 0x7144a380270a1a 0xe542fd41c58d9e) (w 0x14540e280a68f8b 0x7167e5888c814f 0x1fe47488aa7175d 0x3d6c3fc88530886))) (q (q (w 0x262e0e288c90d9e 0x271e28287d50b89 0x14d24c5c98b11dd 0x3a2c768869d1b6a) (w 0x1faa507ce65060a 0x354c006803701ca 0x1f1469f47eb9a46 0x20c87b887d20be)) (q (w 0x224c3ae884f0296 0x348c2e881bb141e 0x1b4c00c80a71316 0x3542053c5150d9e) (w 0x15e4029805980b2 0x1a9403d85350a72 0x3d6c2a79145061e 0xafc139835b0c8a)))) (q (q (q (w 0x23bc48e8a5d038a 0x42c0878536838b 0x173c3f5410f82aa 0x1b4c0e287c58ba2) (w 0x29e3678515014e 0x15dc0e2c5cf1ec1 0x2dd23f5c5b10946 0x1b3c36980a70f8a)) (q (w 0x1f8443340a78a2a 0x26fc477889311e2 0x334c5d747e19eb6 0x15411d839f0f76) (w 0x56c3f685fb1052 0x52c0418b491a2e 0x21f482f800d0c9e 0x224c478884f1eca))) (q (q (w 0x1a9415e88ef1eb6 0x1f84774842d00f6 0x15653c86450a96 0x3fbc0adcf652289) (w 0x1f142a58055123a 0x29c28a86cf0da6 0x451a02ac6d31172 0x3d6c67b40a786b6)) (q (w 0x15447a451591fa 0x32dc15940558d9e 0x1b322fdc2ef12f6 0x95469b8d95171e) (w 0x3b8c2b742558372 0x105c84489531e96 0x3420e82550356 0xbbc53c85fb02e2))))) (q (q (q (q (w 0x16cc6ee425580aa 0x406c07345fb8b62 0x15dc2ce8a79077e 0x7d44e343bf8ade) (w 0x1fc44d38b9d119a 0x1224477892b1056 0xbe42fd8f5b077e 0x2dd412a8a5d02b6)) (q (w 0xefe02a86d30d9e 0x29e47da80930569 0x17ec1df8ec9079a 0x1b3c12a815b05f2) (w 0x429a1dfc6d300aa 0x381c326818f0bb6 0x1ffc2fd80131d92 0x3544414882b14f6))) (q (q (w 0x184403d85350af2 0xbec3528a5d0bde 0x19141df854f123a 0x2dd402a86cf1eb6) (w 0xf3458043bf8da6 0x6ac5798e8a8fc3 0x1b1c40080371f7a 0x4c2d885b30d96)) (q (w 0x153c17d86a50c22 0x262e36780550fc2 0x283e30885fb0025 0x38543b38c8f0019) (w 0x14342e7845516de 0x645bf909b004e 0x1b3c3f0898b141e 0x36f23b3c6d300aa)))) (q (q (q (w 0x42da52ecfdf0a5a 0x29742e887671cde 0x1b3c3f08a0f0d4a 0x18a43c7476780aa) (w 0x346ca8afb0122 0x14342e7845516de 0x1d9c62b909b004e 0x283c35285d114ba)) (q (w 0x1b3c1df87e11316 0x41ac2a4478f80aa 0x1aa441487bb11de 0x15e47458d890c66) (w 0xacc03e804b0a76 0x6242e7800d1b2a 0x35346ca4a5d871a 0x2974609852d0aea))) (q (q (w 0x1e3c36585fb18ae 0x1f843698a0f0d4a 0x262c02a85d10d9e 0xf4c137478f877e) (w 0x188c31786cd046a 0x14e463185770c52 0x1b3c02a87e1071a 0x3f7a507ce670da6)) (q (w 0x1a844c58a0f0b9e 0xbbc2e882f90312 0x29344534a5d80aa 0x2c7c319887d149b) (w 0x14e401b80530096 0x16642e78da7001a 0x16cc4008fbd1d16 0x6241c68a5d0b62))))))))) (q (q (q (q (q (q (q (q (w 0xaf417c86a105de 0x1b3c3f086d30f1e 0xefe02a83bf0ba2 0x221228ac6cf0a2a) (w 0x230462b87e9068a 0x1e3e47e88d10be6 0x1e3c17c85fb0ecd 0x110c02a86d31316)) (q (w 0x1f1445788d111fa 0xefe1df86cf0a2a 0x3b2470381711a69 0x24740ad45158026) (w 0x95477447679d72 0x95653c83bf0a96 0x1ec12a876711e9 0xefc2a586d30d4a))) (q (q (w 0x956367864500aa 0x23d23b3cd4d0575 0x1b4c12a82ef02b6 0x1541df8eb90d9e) (w 0x14e403390b682b7 0x3403380c884ab 0x1e3e12a842d08e6 0x14e4774804b0569)) (q (w 0x213c3e488668fd3 0x354441786f70706 0x22e403d863306b6 0x3ef42bc88f510fa) (w 0x1e3c3f4807b0c46 0x14542d986cb021e 0x1f842a586d30d4a 0x3ae40ad8c570ba2)))) (q (q (q (w 0x14563678055077e 0x283c24180091745 0x17440c4854b1dd2 0xefc75c815b18ae) (w 0x145475e869f05f6 0x331c89c478f80aa 0xfa40a588448fd3 0x20bc3b786f713de)) (q (w 0x22e41ad86ad1046 0x16c42bb80cb10fa 0x128c2bc839511ea 0x1e3c3f489331a7e) (w 0xaf417d869f1d7a 0x56c3f08c570a2a 0x1b4c1df854b1d72 0x178202ac0550d9e))) (q (q (w 0x56e02a83cd20ee 0x29321dfca8310c1 0x2a0c43b42d385a6 0x21d2169c3bf05a6) (w 0x20b43ed82d31942 0x14c0ad88f51b5a 0x1ec29a85390af2 0x1a943678f5b0c8a)) (q (w 0x1b4c2a7891d1a36 0x35343f9415b80aa 0xf342e682b51d9a 0x12c2f182b685a7) (w 0x3ba47a58baa8a2b 0x1a9441385390a2a 0x6bc76845e180aa 0x1d8650c87608f1f))))) (q (q (q (q (w 0x3ba23f0c20f1ed5 0x16c42d98b8f225e 0x1a9429c85e10a2a 0x1f8484d451580aa) (w 0x3d2c00645e1871a 0x9bc2f090891012 0x1a7436786450f1e 0x1542e686d31582)) (q (w 0x1b2c7eb80368bc3 0x14542f085b10b66 0x1540ad82d30032 0x1a9439e89ae8a2b) (w 0x353436582b48bc3 0x17842968efb0ade 0xb4c28a8c131ea6 0x41ca0adc05502b6))) (q (q (w 0x3c7429a8ee920ee 0xbbc17d83cd0d42 0x9bc3228f8685a7 0x1b4c71e8035041e) (w 0xf4c7f445158012 0x16c42d980370bc3 0x1664631804b0a2a 0x3c7429a85391dd2)) (q (w 0x1a8402a85cd0312 0xbbc17c82fb05a6 0x369c2cc8f6885a7 0x15428ac5cd0b96) (w 0x172c7ef498b9826 0x16643508fbc93df 0x304c4c58a0f9b4e 0x1542e4815b05a6)))) (q (q (q (w 0xb4e0878ae082b7 0x1fec4d38d511f55 0x193447a88b90ec2 0x15e416986d90d9a) (w 0x3c7429a8f5b0036 0x1b4c2a7891d1a36 0x162169c15b00aa 0x16643e827306b6)) (q (w 0x23d445c8893170e 0x3c743698f5b02b6 0x14e402985350af2 0x29764048b98949b) (w 0xb4c02a8d1b149a 0x25742978050949b 0x240729121012e 0x6c66c8ae0963f))) (q (q (w 0xb4c68d88270b66 0x56c02a86d30a9e 0x1b3c58f8b9685a7 0x293402a85cd02b6) (w 0x172c6b1482785a6 0x1b1c01b81ad0bda 0x1b2c83b4a4d8c0e 0x2e6402a4b1f8a6a)) (q (w 0x1ac6628d2696ff 0xdc02890dd079e 0x16c43698b7f01ca 0x2dfe0ad8ba70b66) (w 0x17345bf8809172d 0x1542d885b3149a 0x3bf2413c2d3104e 0x211c43a91050586)))))) (q (q (q (q (q (w 0x2dfe44f88c11116 0x29544468e031141 0x1f6c37b83bf04c2 0x20ac416882f0ffe) (w 0x41e445943bf8876 0x23d421d83bf105a 0x323e2e58452877f 0x3aba650c66f224d)) (q (w 0x397445c4cb7a0fe 0x38f2663c53b00a6 0x1b340988cf78b96 0x212471788a09a4f) (w 0x52c4274d35911a 0x34d428285c71a6f 0x20bc3ed86f71172 0x331a69ac43b105a))) (q (q (w 0x1b3c47a8d350af2 0x209c0ad86d305a6 0x14b46d58b9685a7 0x209e02a85cd1826) (w 0x26be35286cf135d 0x229a413c2d3104e 0x201c5bf88930a46 0x3d6c2f688f5031e)) (q (w 0x1734367869d0d8e 0x15bc2d88413149a 0x3bec63680cb104e 0x26bc2a7852d0a62) (w 0x1540ad86d31826 0x88c19f42d385a6 0x2c7a209c34d06e6 0xb4a413c2d30d42)))) (q (q (q (w 0x1b45cc49af8d42 0x224a58fc311149b 0x443a02cc8b900b2 0x215c4428b6d0e52) (w 0x41cc1ca80591136 0x15458f83051dd2 0x3d6c16982bd02b6 0x14c2bc86d31e3a)) (q (w 0x209c4d785350a72 0x1ca60338b9680b3 0x17344d7853900b2 0x28641df405980aa) (w 0x6b42f643bf9eb6 0x2401b8453104f 0x181c1828ee90d8e 0x1b4c2d885b3077e))) (q (q (w 0x164169815b00aa 0x26bc29a85791e3a 0x318c0048e3c877f 0xefc6508a4d1dd2) (w 0x1640ad80550da6 0x14e463a89af0a72 0x262c02cc055135e 0x56c6098a0e82b7)) (q (w 0x15202cc2d300b2 0x16602c815b8b92 0x12a471e80251c65 0x3bec29a42d395f6) (w 0x1b2c5cb80e520ee 0x1542e680590a96 0x113c23e43bf82b6 0x14d42cc800d0a12))))) (q (q (q (q (w 0x1e263c4898b98e2 0x25c241853300a1 0x347f781cf01ca 0x3b242e581b71f46) (w 0xcc33784511d1a 0x56c1df8fb30f12 0x15430287f50b9a 0x36c20adc0590a96)) (q (w 0x121c6c18ebd0172 0x15e42cc80530a12 0xaf42a585350a72 0x224c5778fd2839f) (w 0x23d46d688290ec6 0x14403e8ba721c6 0x14dc2bc87f5057a 0x52c5ee43bf8a96))) (q (q (w 0xfb23c4c83f10b6 0xd2c3c482611a6e 0x36b441786f7114e 0x278c17d88b911ea) (w 0x15e415e83bf1d72 0x73c7a985370ad2 0x152c30287f51eb6 0x16c40e7842d1756)) (q (w 0x3d6c0ad87f50da6 0x16402a86050d9e 0x18142e6898a877f 0x25e444f47898a96) (w 0x20bc3ad82870dee 0x3e646d68e2302ea 0x19147ad838d16ee 0xffc1954287872a)))) (q (q (q (w 0x1dbc37b88a70696 0xffe21d8823105e 0x21b44578cb710ad 0x22e41ff876f9136) (w 0x119c0608287137e 0x395c1ca89d10bda 0xdc08786711582 0x15e4745878901c2)) (q (w 0x38f416985370196 0x1b4c0e7842d1ea6 0x3d6c0ad87f5057a 0x1542a586050d9e) (w 0x1b32060c3bf00b2 0x19bc6508e8d055a 0x181436983bf0182 0x56c02a80590fea))) (q (q (w 0x232202ac0550b92 0x219a02cc8f31512 0x22e447988c91982 0x1734394853a8183) (w 0x1542ac86df0b36 0x56e2cd853a821f 0x3c720e7c0550dbd 0x254a087c1cf021e)) (q (w 0x16642b4908103f2 0x1562143c3bd1d16 0x15429d85350e52 0x43c14385cd077f) (w 0xa1e1ad8968821f 0x33121ffc14f1595 0x3a2c01b872981c6 0x154574866f1f66))))))) (q (q (q (q (q (q (w 0x15c23c4c3bd021e 0x19bc7d9878912de 0x43c02a81cf15d2 0x1e262e68e34839f) (w 0x15c44ae80e3006e 0x43c7d981cf0b36 0xf3433790be821f 0x14520e7cfb31d92)) (q (w 0x43c4f7810f181e 0x14566d98534821f 0x104a4b7c3cf20ed 0x1724087497980da) (w 0x7460e886de821f 0x203c0068db30a75 0x43c02a85cb1b6a 0x2a24468480f8b9a))) (q (q (w 0x1a4c40989a70d52 0x233c61c89069317 0x166c4c5cf5b1316 0x17bc40789af8af2) (w 0x1f44430480f80aa 0x1a2a3e8c8b3111a 0x8740b349ef8706 0x1b84010828103da)) (q (w 0x165c3e587cf13de 0x2a0c282843f18ee 0x1f6c37b87ff0fa2 0x204440d881d13ee) (w 0x229c50c869b1032 0xd0c05f82bd11e6 0x36c25686bb19b2 0x6c78084351ace)))) (q (q (q (w 0x6b40da815b19ca 0x17b401c8067031e 0x156c338800d0da2 0x114c40785cd0a3e) (w 0x156435385b10b96 0x59e02a810f0c06 0x156480082ff1011 0x1b7c1df8f530a6e)) (q (w 0x59c2f681ad1432 0x114c4a98671001a 0x16c42e6810f0b96 0x17b20b3c80f00aa) (w 0x7b633881ad191e 0x166c4c58a1912a6 0x16c440781670af2 0xb3c449416780aa))) (q (q (w 0x1ffc52b88c8877f 0xd4458e46039032 0x241c45688830a0a 0x3d6c3018693119e) (w 0x1f2e88e86cc8c07 0x395c3e8c3c50dbd 0x1aa452b88d0901f 0x204c40c89a70ffe)) (q (w 0x430a4c5c8f30d26 0x15bc01a803115da 0x2304527889a93df 0x20643ff8760941f) (w 0x2b2c79388f29597 0x2efc4b44acb9432 0x9c2e584a8963b 0x1b440ef903f0066))))) (q (q (q (q (w 0x2c7e2b78c130ae2 0x9a420281c90469 0x2dfe0708b988393 0x15c43e5866f006e) (w 0x304c7b88b1f101e 0x43c0b380550ade 0x270c7bf86968f97 0x23d46d68b1f9052)) (q (w 0x1f825eecf8511e6 0x2f745d580071012 0xfc41fa83f90b96 0x191440786df1e7a) (w 0x7b25eec6cd00aa 0x17b2638c3d71942 0xf4c0d7803709da 0x349a638c6cd18e2))) (q (q (w 0x114c2f64c758066 0x1b341eb8ca104a6 0x43c5ee4c8f8b96 0x166c745857902ce) (w 0x17f4464410f8f96 0x3d6c479898b02cf 0x26a46d64bdd80aa 0x43c3268bdc9353)) (q (w 0x43e3e5859b0af2 0x43a3e5ceb70d2d 0x2bd436f410f8b92 0x23d44d4869295eb) (w 0x2f765b588f49353 0x233c48087f911f5 0x20643f38f20996f 0x33067ad8cb70d26)))) (q (q (q (w 0x18cc0b982470181 0xd0c0ba86bb0672 0x3cfc13982890516 0x204c40c87590fce) (w 0x18343498ff51226 0x1b444798f71121e 0x14d42ac8ee7056a 0x99488d833a8183)) (q (w 0x1bbc0ba8b750686 0x9cc162828b050e 0x1d643f389c11e7e 0x119434988131032) (w 0x3047ad8645196e 0x2f403880bb056a 0x14d402985591dce 0x243c5d28f710a76))) (q (q (w 0x43c4a9805512a2 0x1f342cb80588183 0x156404d80610e36 0x14c01d80f70a6e) (w 0x3de413983ed12d2 0x1bdc7f2887d1fea 0x207480487e713ee 0x96c13888191022)) (q (w 0x1b1c479908b0d26 0x156c3538d970da2 0x243c2d985b10a3e 0x369c25680271df6) (w 0x80c19c834302e2 0x254c06084170ba6 0x3de02a810f12a2 0x27aa132d0471025)))))) (q (q (q (q (q (w 0xce41a180f71e12 0x107c20b85d30406 0x254448789530182 0x243c4d78055021e) (w 0x1bba060c055021e 0x3de413a834505ae 0x3eb440c87e71e7e 0x3dc448788f30d26)) (q (w 0x43c02a86d101ef 0x42bc4e042718182 0x204c40c89a70fce 0x3d6c47986931f5a) (w 0x43c4878f7104e2 0x2e6a138c0c100aa 0xa1e53c8d5b2252 0x3bec143890f1981))) (q (q (w 0x16cc087805504e2 0x15448789af0182 0x39cc47e40c1821e 0x25ac19c42719176) (w 0x21aa145c0370406 0x1f3647c88cd1f06 0x35aa4a8c28b0019 0x381c8a749af8286)) (q (w 0x1f9c3668dbf0496 0x183448786931032 0x2ec1e78031006a 0x452c6cb8077017a) (w 0x430c082804d079e 0x43c02a815b1e3a 0x15bc57680310ae2 0x15436f80350182)))) (q (q (q (w 0x2ba432690a88497 0x43c4878f5b0d26 0x92c368856f0912 0x180a4f5c0550182) (w 0x27ac366890f0c9a 0x2bb408780551ee2 0x1b441e2856f006a 0x1aea125c0c10496)) (q (w 0x25224b8c33312e2 0x23ba4b9c33912e6 0x2b2c3e689eb8c9e 0x2ec40c8ed10fce) (w 0x1a4c2328171017a 0x183448785d318c6 0x18cc7b8815b1e3a 0xcc41e686bb1b4a))) (q (q (w 0x38c385897112e6 0x15c42b7810f01ba 0x2ee06080550496 0x43c05d8c1301ed) (w 0x1b7c02a80c10ade 0x125c7ec40bb80aa 0x38c385800d006e 0x2f61de895d01ba)) (q (w 0x269c3f38dff1381 0x180c40988191ae2 0x3eb44878f5b0d26 0x1b4405e80551ee2) (w 0x15bc2b8824b0176 0x15bc609810f0182 0x1aa44e040bb8182 0x204c40c89a70fce))))) (q (q (q (q (w 0x43c4878f5b0d26 0x15405d859b0af2 0x2f658f86a88177 0x56a060c59b11e9) (w 0xf346cb900518c6 0x15c406e89711d92 0x23ca07bc59b0ade 0x2ee05d824b80aa)) (q (w 0x26d2232c39f1251 0x27d446446039f6a 0x1f3640c87e711de 0x3042494cd2312a5) (w 0x27dc22e803b0882 0x206440880ff0f3e 0x8dc5448c5912d2 0x14141a28a1304ea))) (q (q (w 0x22a472880370bfa 0x25c645d88cb10fe 0x10c04384dd2231 0x10fc514845d126e) (w 0x1f9c3cf84431626 0x1a4c40889f71032 0x1e7c55f80438bee 0x13762fb86931032)) (q (w 0x1f44b9c23d0bb9 0x20643f384431626 0x25c426e85f70d26 0x3fdc0ad841f0136) (w 0x24da26ec51f0b36 0x1c5c38486590892 0x1f6c3e1803b00c2 0x206c62c896913ee)))) (q (q (q (w 0xd1413a82371022 0xdc2f8891b05ae 0x137445988771142 0x56c20f809b12e2) (w 0x156428f859b1fee 0x24fa26ec59b1f7a 0x304c0ad897180ce 0x1b2c49484dd094a)) (q (w 0x15408785b10b66 0x156440049b58176 0x43c02a84dd136a 0x24a436585b30b62) (w 0x199c39044dd8176 0x1bb43e787f70b2e 0x31dc2e284410286 0x1ffc3cf87db08ba))) (q (q (w 0x2a2434988191036 0xdc11b85050bfa 0xad2333c8bb1196 0x1f455f872185da) (w 0x20643cf8b130086 0x3ef42ac88c90d26 0x107c4878c130cce 0x1b2c49484dd1ee2)) (q (w 0x185428f86bd0ab6 0x43c2d985b10176 0x1b7c2cd86a700aa 0x25c42ac44dd80aa) (w 0x199e0ad8f1d0b9e 0x52c2ee89670e49 0x19642e2851b023a 0x1f64514843f0a92)))))))) (q (q (q (q (q (q (w 0x1e7c4bb89f7126e 0x14142f984430f32 0x107c33386de8f9f 0x17cc28287cf08ba) (w 0x23ec45f82370886 0x2ec26e88cf12a6 0x14ea26ec055021e 0x23ba28ac00d0a2a)) (q (w 0x2840904667821e 0x117c050c5c5023a 0x2c4c63b85050cb2 0x1e7c46889f30886) (w 0x206c3ed88190fce 0x47470947cf8d26 0x196428d85c5189a 0x28a421f8c770a0a))) (q (q (w 0x13fc2218b13126e 0x1f9c40989a710e6 0x1f6c40889f71032 0x145227fc6931036) (w 0x2ec2e780550ba2 0x1f44b98abe8a2b 0x1f9c2218b130086 0x107c34988190f3e)) (q (w 0x14542bc881e8fef 0x269c1e284ff0fee 0x1f3c08786931026 0x2ec49486d1046e) (w 0x232426e83e30cce 0x17c42d985b1006e 0x277455f44ff8cce 0x1e7c589804300fa)))) (q (q (q (w 0x107c2f886931032 0x7ec31986308087 0x15e474585670d52 0x269c08780431ee2) (w 0x19b427f86931026 0x17c405d86d10f9e 0x13741f18667046e 0x18cc6ae404380aa)) (q (w 0xdc02188c889ff 0x10a2021c5b30b62 0x1964050442998a2 0x1eec49b87db0a92) (w 0x10a44148823105a 0x17cc221845d08be 0x14145c185910b1e 0x1712050c2751d42))) (q (q (w 0x319c2a48659100a 0x269c4fb89370fb2 0x117e3cd87990f3e 0x3a2c2b384ff1871) (w 0x107c4418f710af2 0x147c22f845d0142 0x1374368890707c6 0x348c4568443046e)) (q (w 0x23ec2f980bb12a6 0x10c4678505021e 0x36f47ef404380aa 0x1b7c050c59b03be) (w 0x10c05d8d230062 0x19b4685445f80aa 0x117e22f80430176 0x13762cd864320a5))))) (q (q (q (q (w 0x251c26e805515d1 0x443227fc0bb0086 0x251c26e84ff0cd6 0x137622f80bb0086) (w 0x166c05085d11221 0x2252050c0430176 0x1b7a138c8a904e2 0x13fe02a84dd0142)) (q (w 0x166422a850d16dd 0x43c49984a30d62 0xda05dc0430176 0x13fc021845f1f42) (w 0x1172021c4dd0176 0x18ec22185d90852 0x1e7c3ff85050d06 0x269c62d88190fce))) (q (q (w 0x229c2f886931026 0x23d4464864d0a3e 0x137405080430cce 0x2865f285708087) (w 0x15da05dc5d10fd5 0x32b46f7410f81c2 0x3a72214c08305a2 0x34318806d1ab2)) (q (w 0x174401a84a30d62 0x10e021824a88bb 0x10b4816901112d9 0x40442ba424b8012) (w 0x254222fc431098e 0x12a44a484dd9b56 0x16c4021824b08be 0x444222fc3cf0b66)))) (q (q (q (w 0x1a6c27fc81b0e5a 0x243c333c0530a2b 0x3adc2e58e7f0d63 0x39401482bb001a) (w 0x35340fc8203049a 0x437c3688d97136e 0x15432283db08be 0x78a101c3cf0086)) (q (w 0x13fc3e5445f8c12 0x3e0412682bb1d6e 0x1c74d89e100a6 0x10c4816824b02b6) (w 0x1aec4a4837906f6 0xf3c02186d11bf6 0x3d6c5ee42038406 0xff4583845f1776))) (q (q (w 0x437412682450686 0x173400680e513c2 0x63636f8027031a 0x634254836f09b9) (w 0x10c02a86df0b96 0x80c1e785b30b62 0x15410186de831b 0xff42008ae08497)) (q (w 0x9453c902c87fb 0x6340218431004e 0x1fbc30e88f088bf 0x4204409848903d6) (w 0x359406e86930aea 0x243c1018f5b079e 0xa2c006842d00aa 0x10c2d885b306de)))))) (q (q (q (q (w 0x92c0c6845f14f2 0x1fbc4f5861a831b 0xdac19c81eb11e2 0x243c34988130dbe) (w 0xf3c21890ab1732 0x15402182031eb6 0xce40fc8b328407 0x6341018d910516)) (q (w 0xdc2d985b1079e 0x35920c6c5b30b62 0x36020fcc0250862 0x153410442038c1e) (w 0x16c4021818d0a6a 0x92e4878f588413 0x356c1ed85cd0d76 0x10b477d800d1736))) (q (q (w 0x16cc02180550412 0x2c1435d4209831a 0xd44453445f8da2 0x402c4d089a7102e) (w 0x3fa426ec8f510fa 0x117c2e986df078a 0x3fdc02584a9098e 0x2400385b10a76)) (q (w 0x117e02a80431d36 0x24ec4498ad322ed 0x1f2c27fc87d1022 0xad47f583188f33) (w 0x154368879907a6 0x33e445347999a9a 0x243c7ca84dc8f37 0x11bc23187991eb2)))) (q (q (q (w 0x117c7a98efb0a6e 0x10c02a82091d36 0x12d42df4209831a 0x10645d1445f8976) (w 0x199e75b8666896b 0x2e644874799a1be 0x6c420e800c8f9f 0x14ec7fb87990576)) (q (w 0x437c0c686d1171e 0x10c10487cf0d96 0x173414341b180aa 0x6c42168efb001a) (w 0x6c60c685b30086 0x3adc1388b9d2211 0x340b983f284e3 0x80c1e2841d04ce))) (q (w 0x1fbc3968271096a 0x243c34988131036 0x3fdc24484c11732 0x437c0c6853b00a6) (w 0x3d6c02a80430412 0x2718362 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224854557343762),(9,1049465171914481850),(14,92367500042293),(16,224855228514332),(22,136904634491092),(23,222656339492894),(29,22951403539),(31,1035948325047058552),(32,1270064574820999191),(33,140202431127752),(36,15975263202939601338387),(42,140204444442837),(44,16644636764),(61,129758010237125),(79,864774695164502069),(80,67103500542409780936212632),(81,10330428913095199105044),(82,4464440851152175808532),(83,4612100385330925314068),(93,1148547112294277307),(94,6715425559490801270876),(96,121510733455484),(102,27505866598602031528951835),(103,74962182506727572952645798),(123,5172640917321406148755610729373848),(124,871547569983300376564240580638),(125,102770500966292360578662429),(129,954865387664515176),(135,999919527356784787),(144,23576414872910430543773720),(146,544992184660123679),(148,75263491403740715653734536),(150,1058466873409659034),(160,2988579729715277037593),(162,96718677547953526690521113),(163,193520220741657),(169,121506840690840),(173,1139531116543770772),(174,11363464596172608692259),(179,13422764137),(182,581901944648141545682685730952),(187,1878117601235132469),(188,52178243255081260601996605983754985491),(198,5172603779120264485342411081867385),(201,13208364209916566904867),(205,1612345848115879971),(210,58337459986447837324140680),(212,70126220762172394527023240),(216,347130055922516839710337798660220358115449),(223,9187347842952517140628),(225,4464440851153048338457),(226,1058466321505992859),(228,4787126568747871563520468321624224),(231,77077544396114191795577015),(232,41875712494136441250178145276812140704),(234,8633923006041897058458),(236,101716705083529),(239,76472749431399451878441118),(246,77077581330127588162920617),(250,1053925882802479137),(252,8117526771866264830098),(255,71335294173751263377039523),(257,614087780394927324580592025752),(260,42373970158553206663925031582188298361),(265,1342130966160039973),(266,792374714829109685930913316909),(268,1657385142991847469),(274,71938096881095543866368166),(284,11806208974138999431207),(286,104465886789671),(287,11437481256048577101871),(289,128452426897000134244384806),(291,574473698252265855907775398024),(293,76171477274750967069704313),(298,8670942609274144309401),(306,207273646334012),(312,2843669000510405582773238650716840783053471865),(323,626468390525356572487737131163),(325,9408767322481753350302),(327,1076488967493869762),(336,1022646675147966299555693518871),(343,1121502422705283220),(348,7010591510958125162646),(361,70730351788226114873671831),(376,869295345141883030),(394,41210124826677110246101892497390469272),(406,534850852578098396726964789398),(420,24483146198677838979498014),(422,918837140468826260),(423,22952861781),(427,11363487112521276825641),(428,544971293200916509),(434,22971952030670855738851356),(436,37479504587904174864564252),(439,112163139592379),(442,136903896236219),(447,106115020071065),(449,12886278193),(450,70126220762173494508462216),(454,1135012671898730676),(455,14228742341),(456,1135019818925662394),(467,6368941559803120303825736308047890),(471,210015244214303),(474,3394583760614417907737),(479,100063678767145),(492,824258248618221716),(493,15906717853),(498,15495837039548818915393),(503,544971293200818201),(507,1121499673456353444),(510,65289115553682823056662664),(511,58337681405927365620785305),(520,22951796803),(521,7527113854721228750996),(522,119860593516741),(529,20106297634198736015212106583418060828),(530,12544348966810664149065),(532,7890704180503586591124112047063065),(537,1585377032882847808),(540,138553297895597),(541,1711473424000327772),(543,22951829571),(558,39549320105166630940858937533779058861),(559,23622950981),(562,255039224581533808241873838098),(565,616564264678144458866598158502),(566,208924121595989),(573,792336032412881203949205938217),(584,27203708975719462916685852),(592,8191340770857976283292),(600,405366852450582597),(602,126458804134087),(603,186922681638989),(604,32946217245302501107204124),(608,1712331),(622,76170960549717732406526073),(626,1135028616361025692),(627,8560262141533687939208),(637,7017939052736485233372188291481618),(639,13909709824972253724824),(640,13577299093040092782665),(641,23623016525),(649,216059739791394),(650,58035154640958701456261140),(654,229254281846834),(657,4612172442925231693850),(671,103374594878162857919561753),(723,138553297944788),(725,139654017663206),(730,17047478490),(732,17047478447),(734,7464719092237574152580538948845616),(737,235851418828832),(748,1612349146718330947),(752,1148544910854840470),(764,13909390023760722452521),(765,9408843900717647716521),(769,9408893446363412684955),(780,4685968450062046019646),(784,1139511323186798761),(790,58337681405931763935813792),(799,7464199112387406844042631729889308),(802,16913375466),(803,3121521),(816,9371999958215322099796),(819,7084369463009533173864),(820,1148547113099706558),(825,3136239258945687298073),(826,11437553318590417354777),(828,1144051209248342203),(829,139654017630367),(831,792358097817801353149326803000),(835,22972247214609230224318482),(839,28991701042),(849,616564567167862796102271443080),(856,614087779804545920537044394040),(857,116561655005265),(876,7969853728537095381128),(880,213859441066002),(881,12544200348022960726041),(882,216058464321554),(883,216059135492124),(884,218257487577106),(885,220457182003228),(886,224855362748446),(887,544757999817130445397331189810),(888,3088737),(889,3481897),(890,37782326334113491792052244),(891,3547457),(892,414376250057351193),(893,1058450378587496602),(894,186923151433748),(895,2878034374362090684444),(896,217708402933788),(897,14228103261),(898,222656205258780),(899,27716632626),(900,213860246470686),(901,986399931912011934),(902,217708537167902),(903,28253503538),(904,23019012146),(905,869297544769216676),(906,77078356111402429732053167),(908,3219733),(909,3252501),(911,2859285),(912,855784546662293654),(913,153387106943006),(914,23576045938027306682605586),(915,3350807),(916,986392784549552287),(917,3449113),(918,3514649),(919,3547417),(920,3186971),(921,3219739),(925,25569230880),(926,1139531116745236628),(927,3318049),(928,3514715),(929,3252517),(933,1711436584052072507),(934,3186987),(935,1711436583984914485),(936,1346600480524247074),(938,68726725189682),(939,382841706414252057),(940,3416373),(941,3449141),(942,810731500172943415),(943,139102986403949),(944,13577704463740095545452),(945,3449143),(947,855784545655677080),(948,3547447),(951,623978001565815269944663220286),(952,3416379),(954,139650057699387),(955,3383643),(956,174277693636636),(957,119857573224594),(958,23576414949485369715179550),(959,12886352043),(960,571992890763812889),(964,9408879930066771501202),(965,3416411),(967,574474000778877679640929181832),(969,3187015),(970,3252551),(973,6862751811901076209717),(974,3449161),(975,3481929),(976,3514697),(977,3187019),(978,3219787),(980,10441334570166161858626),(983,2892117),(984,3449173),(985,4612100396326310027289),(987,12618527811805132292154),(989,3449175),(991,27985068082),(993,193518408802325),(994,1148556459216953531),(996,11806208974138462511129),(997,1693459025222631545),(998,1697983516778635374),(1000,1148556460089139375),(1005,3514721),(1006,1121523314298650777),(1008,39216972425023949205077171292744253602),(1010,1896075923242672166),(1011,3481959),(1012,70126184012813181226885256),(1014,563010433741979690),(1015,3416427),(1016,3481963),(1017,8633932013241286017178),(1018,1121523315104096440),(1020,59380809392201),(1023,3481969),(1027,828761848514101396),(1028,959367887847751827),(1029,819738698890780713),(1030,544996034964021289),(1031,9408974521052914499759),(1034,66526628028441),(1035,208922913775676),(1039,1711466822836650043),(1040,981884784526180375),(1042,207266331328572),(1043,8781695141206178521257),(1048,3137905),(1049,9298140916629932441796),(1158,112161730027669),(1159,16644882537),(1160,8670969634721742733471),(1161,864791196093849657),(1162,7084396501100978446393),(1163,1035944470648791124),(1164,188022193053721),(1165,25233924199),(1166,1121516718034165913),(1167,206716307038264),(1168,111233129390158786310217794),(1169,918840439003750548),(1170,215509513912350),(1171,2877989338365145890834),(1172,1148547112562811067),(1173,1711436585125814325),(1174,1720475121737383995),(1175,869299194237984922),(1176,1148538865957069002),(1177,1148547112361484495),(1178,139104127639708),(1179,1860047126223708230),(1180,66527634972745),(1181,3383607),(1182,51176819464275359883681238952865660946),(1183,15772172434),(1184,1925266),(1185,1612347497450889254),(1186,140203773485214),(1187,8670969634171584471212),(1188,139101912670395),(1189,1139541013624758459),(1190,139103053766828),(1191,210562651430932),(1193,140202699612334),(1194,23576857711881583510011934),(1195,2810197),(1196,93695551328666912121307177),(1197,11437260579666835947545),(1198,999920078253678739),(1199,8117553784117240520858),(1200,995399983804162202),(1201,12618527815103667175488),(1202,102765631471777038054629458),(1203,3800380596242677555223),(1204,36573843236356631646584852),(1205,140201558532283),(1206,9334908288042316177562),(1207,77077249243705412815380655),(1210,112163139592373),(1211,3383655),(1212,64382827008333724781854867),(1213,1121496924677259414),(1214,188023401234511),(1215,188023401308239),(1216,179775386009630),(1217,38387453335714659312222246),(1218,3137879),(1219,869299193969549462),(1220,208915598630972),(1221,76171477121562603806326876),(1222,3088753),(1223,3383679),(1224,25301082222),(1225,1121523865061073065),(1226,3416405),(1227,1697907642758479940),(1228,37782289553216984526004249),(1229,227806659927695040259314450457),(1230,824258248953872534),(1231,25703686200),(1232,27918278712),(1233,4464526443738177142804),(1234,1148524020402397338),(1235,3416445),(1236,76170960549716628935082076),(1237,207274854023228),(1238,990910679573176515),(1239,2878034384807786717212),(1240,1121500773102297238),(1241,1531270607113986073),(1243,1139515171880214682),(1244,27717001278),(1245,25636626511),(1246,227057674633295),(1247,1121513418693976233),(1249,3449209),(1250,1040435979809480854),(1251,27917885472),(1252,229256563884123),(1253,1720568580225597519),(1254,1720568580225490976),(1255,109962437927015),(1256,113262516822174),(1257,3137889),(1258,69825901330505),(1259,1148521271623344282),(1260,869297544769233046),(1261,3121493),(1262,1148524020133961878),(1263,9371810785588751425694),(1264,986392784549527699),(1265,1121523865061089461),(1266,1720503713402372223),(1267,8191340768109130113186),(1268,190221686366234),(1269,15435948139),(1270,23622918176),(1271,70730351792736862601691311),(1272,986391132798877843),(1275,3383639),(1276,76170960666769534900289556),(1277,69825901248585),(1278,292766415063293972),(1279,210015244263479),(1280,210564866211900),(1281,25300738118),(1282,101167350997015),(1283,4464580486933705687060),(1284,210015244214327),(1285,11437733460926311882802),(1286,25703686248),(1287,93701049043938102988988441),(1288,206716306726967),(1289,206716306726965),(1290,1148549312122568862),(1291,1139516820946329748),(1292,13423149161),(1293,210571913494728),(1294,1148524020133863590),(1295,128657088569469),(1296,32342123319906909152313362),(1297,93094372344644627551658034),(1298,1711436584052072501),(1299,1697907642758479892),(1300,188023401234505),(1301,1531274456545533977),(1302,206716306628633),(1303,213310356422684),(1304,11363739320698083385380),(1305,193519415730201),(1306,767559398163359709213340688439),(1307,11806208971939909074975),(1308,896368328881499156793367478314),(1309,15532451278127773425686),(1310,495455339618820169),(1311,11437233557518980268057),(1312,1540276157235519513),(1313,188029843685398),(1314,11806208974138999439385),(1315,252563646918799811048087240722),(1316,45083936612377),(1317,117107921231941),(1318,127007888679061),(1319,1396151622572630041),(1320,1144042963648446502),(1321,309510701930247839942344720407),(1322,1657384043480162352),(1323,1657385143260479561),(1324,1121499673590669476),(1325,11437274092115052650518),(1326,1040448624260456616),(1327,193518945968153),(1328,1121496923871953046),(1329,8560226109437798056007),(1330,25636626539),(1331,1711487719396319340),(1332,186923151433796),(1333,13577299093589848498217),(1334,188021991727129),(1335,544992736429359177),(1336,193520221036569),(1337,126037305911864474783621202),(1338,1044949476249723016),(1339,69824491774007),(1340,15705358483),(1341,3449191),(1342,14056981969858187419673),(1343,3137847),(1344,4685765759488022167590),(1345,23623073865),(1346,13208364209916567019561),(1347,93090424309049696622772249),(1348,8120926281),(1349,1076489516310028442),(1350,7969930299079226622021),(1351,959370086870974611),(1352,1612347497450889286),(1353,3121505),(1354,68725651243040),(1355,4612231013362907709496),(1356,25569517678),(1357,572025879535648860),(1358,572025879535517756),(1359,65289853400927223680278664),(1360,572017633064190025),(1361,9335110967618673533075),(1362,25636626535),(1363,2892119),(1364,1711436584052023349),(1365,188022595706905),(1366,208915598762076),(1367,194071923327032),(1368,544992735691022361),(1369,25637666919),(1370,1540287703114391574),(1371,767553957074780194301421215794),(1372,1720444884026400827),(1373,4464580490782197825604),(1374,1477237859294978116),(1376,1148544913472151727),(1377,69827109437544),(1378,1058450378587398298),(1379,193520221036575),(1380,58830784970825),(1382,8670974137770540777659),(1383,959370087072440467),(1384,38388006945207401260163094),(1386,37782326356634788598030358),(1387,8670969634169906749587),(1388,23019380846),(1389,4612167954170756350020),(1390,13577290084189959888937),(1391,1896066026362380313),(1392,65288783480752204265234568),(1393,1148520721598955670),(1394,11363464597822077575204),(1395,25234964584),(1396,9408974521053384261819),(1397,5503500338),(1398,128656686538949),(1399,102266796671027),(1400,3800380598991456624663),(1401,71939757092565227463319718),(1402,9408974521051236524206),(1403,1585317651268821061),(1404,93694149362606511313272870),(1405,999919527357005975),(1406,11437445232199628939305),(1407,64079857656638373778096274),(1408,9408974513905283350715),(1409,9371950397727291424942),(1410,923343489412317364),(1411,106115557154982),(1412,1585455090826338336),(1413,139103053717676),(1414,1076488965346123938),(1415,210015244181535),(1416,28186746909),(1418,1720480623255535743),(1419,100064081625147),(1420,11585127268431583174682),(1421,1040435979876753577),(1422,3894668353094612462584449133330452),(1424,119860995194963),(1425,122609372348567),(1426,7969898771128894758983),(1427,17046560871),(1428,70124486750212318741995656),(1429,1058450378654703779),(1430,572015983461007392),(1431,122606352302232),(1432,855786745685713044),(1434,954846689523851287),(1435,208915598770267),(1436,9187383865151929393302),(1437,572016533485453360),(1438,855787295844130979),(1439,60755311598650549368701076),(1440,12080996517),(1441,188020179755033),(1442,616563659809352239834249511062),(1443,119860995530845),(1444,208915598762044),(1445,873801142920011931),(1446,22951977030),(1447,1711436584051974173),(1448,208915598319645),(1449,193524851769424),(1450,130307832791211),(1451,1058450378654703789),(1452,122608164495519),(1453,986392784616775839),(1454,76473229046734922362298530),(1455,27717001323),(1456,69827109437496),(1457,65289410679062857581273236),(1458,28253823032),(1459,563016481123303480),(1460,574467049787519346391219757221),(1461,563016481123041336),(1462,1396149973036736537),(1464,65289410679062857581273238),(1465,1135019818925662388),(1467,623979815102181710267927199806),(1468,14630756445),(1469,76473265944734366996922555),(1470,1042417452724886877704731156502),(1471,127008291152027),(1472,4464580486933705687069),(1473,563000536325382197),(1474,15704498285),(1475,819747501359243321),(1476,103366442524835),(1477,16643858473),(1478,65289853509024612403929224),(1479,122605748281490),(1480,8117553791811473039506),(1481,626468995172720309192258781365),(1482,1053962167961600093),(1483,15503474834),(1484,1892498),(1486,1630362445917511754),(1487,1720503712999719039),(1488,1144019870682701883),(1490,14966989000),(1491,122607761555607),(1492,111229809516710255802687512),(1493,15503736978),(1494,819747501359702073),(1495,188021186420761),(1496,959372835851509917),(1497,364816861537484828),(1498,8560293671679284551816),(1499,8781713157803979694253),(1500,11437260581316170539046),(1501,819754099503210553),(1502,9371900858131054755992),(1503,864790095776915513),(1504,22951976982),(1505,15906611389),(1506,23576414872910430543740949),(1507,3763473600595984924690),(1508,106388866615251497218408471),(1509,22971951954095916701679640),(1510,210561980096565),(1511,23690125334),(1512,1270046982970499095),(1513,155585324793874),(1514,229253677801525),(1515,2804229396314603143186),(1516,104465954168855),(1517,206716306628649),(1519,130307833028780),(1520,572015983461023794),(1521,11437553315291949621270),(1523,11806208975238779543593),(1524,3137857),(1525,4685765762786892619801),(1526,186922681409565),(1527,23019094089),(1528,1541641414099589639752234892959762),(1529,28790456400),(1530,25703391282),(1531,32039412254177979615510556),(1532,128656283091025),(1533,9371999958213980504232),(1534,1441187618913329177),(1535,13577299091388744867881),(1536,28253577266),(1537,11806461178467314008105),(1538,193520154026057),(1539,572023680512360504),(1540,109962438058089),(1541,111613651992722),(1542,216060276678700),(1543,128657827389637),(1545,13624737989),(1546,99135754491495030840434713),(1547,1736787),(1548,28253528114),(1549,756688303973269527),(1550,11806208973589243666463),(1551,22951927830),(1552,113262651236535),(1553,15704514671),(1554,1035933475935215680),(1555,4464526443736432287763),(1556,9371810782839703584831),(1557,11806208975237974138905),(1558,1720501513976463487),(1559,139653682085999),(1560,1035926878865449012),(1561,188023938105423),(1562,1531274456545533971),(1563,155585995964444),(1565,22951452691),(1566,136901614297152),(1567,8707912662465063354581),(1568,25569517630),(1569,1765480880367058974),(1570,1765621069173342238),(1571,12618824985600273399832),(1572,210562651430937),(1573,66801121355896757796634760),(1574,208915598319661),(1575,12988048109547727036437),(1576,208915598368813),(1577,96718677547956825963823129),(1578,945901050953973773564379619356),(1579,9187537021075908370600),(1580,4464404832802799288351),(1581,208915598368797),(1582,129206844178516),(1583,1139539913106489500),(1584,7822284278442500808763),(1585,98966449619093),(1586,25502392397),(1587,213330758180923),(1588,23622950944),(1589,7748752016769384271591084761776152),(1590,120960977551519),(1591,7018530795329298214214326133735450),(1592,347127563498322857428071639414548957831326),(1593,1558295504352665629),(1594,77077802704581016931754143),(1595,23622918173),(1596,64078676821777090490097717),(1597,7084387493899106459752),(1598,92367097372725),(1599,626461740473937834767331590290),(1600,16980582464),(1601,8560262139884420497544),(1602,210015244263483),(1603,11806208975238712434729),(1604,1139541012752589002),(1605,55012766304948031429550134),(1606,15237965477968335142971),(1607,42373970153603864432124136098389999774),(1608,22951927878),(1609,15436079215),(1610,210015244607550),(1611,210015244238895),(1612,23623958620),(1613,210015244214319),(1614,210022426263679),(1615,1715922041670615114),(1616,77077544396107593316516022),(1617,7822248249101095469207),(1618,1558296054712672282),(1619,932350688801276086),(1620,623988580810597178802244591769),(1621,9187518980837935972488),(1623,869297544567750809),(1624,819738700568600635),(1625,1121500773102297254),(1626,229253677752355),(1628,1148521271623344298),(1629,75262532177552482250195093),(1630,963211045193030827897044484118),(1631,13577348634283650588713),(1633,4612181473767006634064),(1634,104466155413658),(1636,120960776314901),(1637,12544195844423333355545),(1638,1531273906789720089),(1639,369330907532156953),(1640,139101912670389),(1641,3800349060048760324114),(1642,959370087072440473),(1643,1121513417821560985),(1644,122608432717980),(1645,120960977592474),(1646,414377898653687833),(1647,562996688168902709),(1648,1121515067961442473),(1649,22884876320),(1651,25703448649),(1652,56631023517769),(1653,56631023542345),(1654,65289078637662383513960584),(1655,1612347497450889289),(1656,89464347867014655371427876),(1657,13577299093589848498223),(1658,115463853326510728799469615),(1659,8634116680070481952922),(1661,77077655076579184211435710),(1662,1711554783766814749),(1663,11806208975238511067165),(1664,4464494904794943995929),(1665,869299194237984938),(1666,1139516821349032106),(1667,12618626915188203913322),(1668,25300713522),(1670,188021991727135),(1671,89464347849000257130405926),(1672,869299743591006356),(1673,1711436585125978189),(1674,945890769034245210116815806546),(1675,37782916629923850497703956),(1676,8560262138234816569415),(1677,1121523315305283753),(1678,70125113998057619821199513),(1679,1396151622304178207),(1680,579413671530262612657850040474),(1681,1148547112294113455),(1682,9372022455321329320094),(1684,1711436583582261301),(1685,1148521271623278762),(1686,1531292598890307604),(1687,1711436583985127484),(1688,1139513522209980564),(1689,113811936993429),(1691,10201079841),(1692,58337681392420414828036242),(1693,105565935509676),(1694,210015244001311),(1695,1148547112294277310),(1696,186925366026308),(1697,7707630123939681408462028938928172),(1698,693322590967961157435740659734),(1699,28254068821),(1700,7121303500596230414482),(1701,188023401308233),(1702,10403119255),(1703,1040437629345521833),(1705,77078319145840743074250911),(1706,9187325324954648723604),(1707,8154442768665032343698),(1708,102266259726501),(1709,851282594758877330),(1710,9408902456310104449197),(1711,1693453527530020968),(1712,105565801291950),(1714,66498779297111294199693458),(1716,995399983804268701),(1717,2878034384807786692636),(1718,31905244877688841730524509752537841684),(1719,767592343199653063989620260905),(1721,851279295821291666),(1722,105013562237074),(1723,193519751274525),(1724,11437274093764252966950),(1725,194069977014292),(1726,46733606690845),(1727,8043739782374401204373),(1729,136901614280841),(1730,1747605571018391611),(1731,1121523315305259177),(1733,945889565199456730109268525122),(1734,38085258972482823352860702),(1735,1067465274222354596),(1736,112162871140533),(1737,918837140670292132),(1738,8486331036854419472534),(1739,1139515171880214698),(1740,15436726471),(1741,70126184012814281074090120),(1742,990910679572979865),(1743,27717001295),(1744,69825095778354),(1745,3025545282055280410649),(1746,15906439365),(1747,13691846853),(1748,563008784206307401),(1749,990912328102273171),(1750,14020579440598725927004),(1751,208915598762069),(1754,128107803115717),(1756,792352354387397244354023620664),(1757,25233924169),(1758,1058467972988494019),(1759,131405465313438),(1761,1040437629546848425),(1762,188021991530521),(1763,563016478237327405),(1764,210015244181551),(1765,7969714099905478328343),(1766,1121523865061089433),(1767,1711436583582212125),(1768,11476992165),(1769,64080152534292386418294848),(1770,188021991792671),(1771,1720563082667376671),(1772,11363464596172743024660),(1773,188574767521847),(1775,15532653963203970523177),(1776,9408897943914652590238),(1777,94569275646117),(1778,11806407135271382786080),(1779,810740296265965623),(1780,878300893853974677),(1781,11437233557519181594646),(1782,7822248249101296885912),(1784,7859218298442515480729),(1785,999920078253383827),(1786,855785096552456355),(1787,959370086870974617),(1788,990909029500002452),(1789,1139540462862295221),(1790,1711436584052170821),(1791,1711436585125765173),(1792,959366237774971033),(1793,11806479192865622122537),(1794,193520154091600),(1795,1148520721666203814),(1796,103366442524693),(1797,101167216959509),(1798,1148524020133961894),(1799,959351393294139539),(1800,139649251500085),(1801,59485062437012990036642639330333130770),(1802,140201558532279),(1803,842274297670394025),(1804,8560262144282467025032),(1805,574473699432992604957456220296),(1806,7158165462447820128407),(1807,71939794188730202729177243),(1808,9298023808193998979221),(1810,1144051210053648577),(1811,3394583760615223238681),(1812,9187383865151459606561),(1813,1135029166586626245),(1814,1135029166586626257),(1816,23018995744),(1819,8191340768108593004690),(1820,563009333223899186),(1821,106663836426386),(1822,8634076146023695663258),(1823,12618608890893283524690),(1824,1139516820879220884),(1825,571994493996662073095202496662),(1826,11437553315291882373142),(1827,45084674842679),(1828,623988883263422019092392083603),(1829,105565196853305),(1830,9150562458240799809673),(1831,229265087742044),(1832,8486367063999016386617),(1833,120960977461407),(1834,1711436585126027349),(1835,1148544913472209071),(1836,107212988154007),(1837,119860459299015),(1839,207274854154332),(1840,6287846589754242737875687121018930),(1841,9408974521053384261815),(1842,1121499123700572329),(1844,9187302806956243468435),(1845,1058463023441027221),(1846,8633977051984862109799),(1847,66196547819683041766613139),(1848,206724830904441),(1850,75264155603631956639121576),(1851,9335034398176925941915),(1852,8670969634170376511647),(1853,9298154414233064259756),(1854,9298154414233064259749),(1855,130306423758996),(1856,1067456477927940244),(1857,103915929772194),(1858,4464575981683669950517),(1859,1693419987324641305),(1860,7859141737248313286809),(1861,121510733455532),(1862,9408884439712907468966),(1863,8191345281054807646380),(1865,66526158192690),(1866,32946032777861764011687964),(1867,1117012562409136213),(1868,126455112474729),(1869,990909029500002451),(1871,1144042963649233000),(1872,6912761906),(1873,855784546259722390),(1874,129206911934613),(1875,869297544769233062),(1876,264946674347497482404600463388),(1877,65893504672012992762839186),(1878,846777897163497635),(1879,1441187619047546905),(1880,37782289463146641447387161),(1881,1148544911525994665),(1882,8633941001195530043449),(1883,864791194214801465),(1884,1121513418693992617),(1885,1139539911093215405),(1886,136901614297225),(1887,25637666878),(1888,1040432681274646678),(1889,918840439003775129),(1890,869297544701878422),(1891,5704826930),(1892,1148548761762881719),(1893,475425196925311578906547110024),(1894,1148544910922014895),(1895,855784546662473897),(1896,70124781916130796891324552),(1897,1040432131384615062),(1898,1040435979809628329),(1899,208919893876827),(1900,869298094726373530),(1901,113262516986039),(1902,581899224233019532988401336470),(1903,9408663729243554046105),(1904,1148518521434792083),(1906,9408879922918737649830),(1907,990909029164458135),(1909,1148531167496429742),(1910,855784546259771542),(1911,1693479915003781176),(1912,4612172441275964235802),(1913,5030517960476306921193488325591202),(1914,70125519893996081396629640),(1915,792358093796402129085296787512),(1916,6936804533563641110676),(1917,1053963273782206618),(1919,1765453939111059511),(1921,102815747006615),(1922,126457260343401),(1923,136355079848099),(1925,1139540462862434491),(1926,9298276034514290409540),(1927,64080005230591513344573586),(1928,9372085536505458294971),(1929,69827109388350),(1930,105565600006207),(1931,1117009262800502852),(1932,824258248953856148),(1933,7121267470700773654676),(1934,1139531116745236676),(1935,196828018049131),(1937,139653682086088),(1938,1121499673456353443),(1940,128658296529007),(1941,1787965339641208866),(1942,959372836119945369),(1943,13872771297529086025832),(1944,210019607298175),(1945,990912328102305951),(1946,1135035763185885288),(1947,116560715472954),(1948,869298094457921700),(1949,918840439138066596),(1950,1148556460089139383),(1951,13208922725546104094772),(1952,130874042257554358644932668),(1953,8670969634721742831774),(1954,8191340770308690239662),(1955,11585118260682169860122),(1956,102265185853589),(1958,139650460450984),(1959,1878139598783643834),(1960,1144052852139614311),(1961,8634062631925674623125),(1962,1040432681140420756),(1963,1612347497383387177),(1965,16913350765),(1966,121508182917277),(1967,12618608884295005782070),(1968,986394983572717723),(1969,76776124719531572686340254),(1970,105565196886077),(1971,7084360442064772366398),(1972,8117553791814291906722),(1974,846776247090618516),(1975,13209012799739688190056),(1976,9150575969589370847413),(1977,864793395117137981),(1978,9298212957729080680504),(1979,11584848046354197815322),(1980,13208922725546104193088),(1981,959373385405841557),(1982,8117540287062723698850),(1983,100067638714425),(1984,106663500767381),(1986,846777897163530409),(1988,1720477324451766382),(1989,67103500542403732950990997),(1990,1035930177400332346),(1991,1711496515489341500),(1992,64080005239605309669081234),(1995,8191345281054807646370),(1996,8707723493685574607012),(1997,100065759666233),(1998,1720514708115996782),(1999,9408897944465280819347),(2002,8670969634721742938274),(2003,855787295844196525),(2004,1891617409095147612),(2005,14020579437296499785780),(2006,8634112164374011387962),(2007,1053962722549948575),(2008,1135035757078839388),(2009,1148544913472184495),(2010,131407344877727),(2011,869298094457921684),(2012,614076294640320205283031974036),(2013,873787398487720084),(2014,8117553799512148492474),(2015,628937620109773210803749224530),(2016,6826119565520749650066),(2017,864790092890742843),(2018,129202952257684),(2019,841863306497923736609925775414),(2020,1860126296564482158),(2022,572025878327312444),(2023,8080547705979137245346),(2026,66196215769284165007417492),(2027,1040435979876753583),(2029,14094366441083625750655),(2030,999919527558463685),(2032,616563659809334224336228516002),(2033,102263104725047),(2034,1116998272919437369),(2035,210019204644991),(2038,122608030015637),(2039,1121515067961319577),(2040,1711436585058705461),(2041,959373384130732181),(2043,990912328102264981),(2044,7859231816388424515733),(2045,846777347407716521),(2046,7121258459103539544200),(2047,7084387493899240202298),(2049,9335047917223487643817),(2050,131407344656581),(2051,196819964190793),(2052,7600914342914192294043),(2053,819738703185780789),(2054,1697995610467500124),(2055,9297996781644472451164),(2057,77077839602567815974469826),(2058,139654621634790),(2059,819754098429468729),(2060,986400480124199067),(2062,792351145461577602233971179552),(2063,96721887853441084459483196),(2064,986405429872664729),(2065,52177918696913520918137652931048202258),(2066,8117526766917992751266),(2067,846777347407683748),(2068,139652204838995),(2069,815238954064486547),(2071,1135023666812919866),(2072,106663500800151),(2073,918840439003750564),(2074,1720501514378666043),(2075,15906513102),(2076,17114800252),(2077,75263454537274165730443410),(2078,1135033556780425301),(2079,5132029052160668496919233169817755),(2080,1121515067961434281),(2081,16912195669),(2082,828761848514125972),(2084,1121496924677275796),(2085,1035932929870848162),(2086,11544101029),(2087,227066198704358),(2088,209474012659942),(2090,1053958869426716765),(2091,977384485380456601),(2092,1720501514379116671),(2093,105561639608375),(2094,959372836052836505),(2095,12215287859),(2096,1612415117818658854),(2097,8634112124237743226972),(2098,77078208483397296127811742),(2099,127008291381403),(2100,8634116678970970251451),(2102,1071985917353828522),(2103,70730278001244872233148578),(2104,13208688504274579947623),(2105,9298158932676165722259),(2106,1121517267789979801),(2107,8228243272802927886523),(2109,563016480854868028),(2110,767592344971126034494074978376),(2112,7527140881267734954138),(2113,8670929088029365018788),(2114,1878139595965022300),(2115,8191345281054673428652),(2116,986405429537317021),(2118,562996687028052020),(2119,864792295672914078),(2120,67103500542395485674291346),(2121,999919528095088794),(2122,918840439406518426),(2123,66499000599473590805627027),(2124,11585118262331840045098),(2126,873798943896707223),(2127,959377234703327385),(2128,1747465381138309164),(2130,111229809381552786005377128),(2133,990909029164687507),(2134,756688308402659385),(2136,1148548761762848927),(2137,72241951798120116749811859),(2138,113262516879515),(2139,15771910290),(2140,1139540462862434485),(2141,959373384130699413),(2142,113262651236539),(2144,71333560148283137287602345),(2145,67103500542409780936261790),(2146,842274297536159913),(2147,102765631471777038054629427),(2148,1035944475950522472),(2149,8670956115125022974135),(2150,96718529974004236287385648),(2151,1058449279075852442),(2152,1139539910891774106),(2153,7010587002960048496790),(2154,116560447037494),(2155,8634067138824910356628),(2156,186926976696405),(2157,227054654545973),(2158,103366643802266),(2159,990909029500231833),(2160,114857250887196314448920600),(2161,1121523314298626201),(2163,1139513522210029631),(2164,76473229051235223052034201),(2165,9335110967619613073595),(2166,136902687924377),(2167,990909029500354713),(2168,126456052408487),(2169,9187320822455136936083),(2172,193521496465500),(2173,871613154209068515041629929496),(2174,209463139639321),(2175,873797844385079445),(2176,572017632795746377),(2177,1711484419519758461),(2178,14020390286112150356027),(2179,116558635663509),(2181,1711473424000327788),(2182,77078319217912082282799278),(2184,10331041472471563173908),(2185,10331041472471563935800),(2186,1135035763185762397),(2187,1053955576194228371),(2191,846779545894019226),(2193,8486457146987082793022),(2194,1148548761762848943),(2196,1139539363350675613),(2197,9408681751889541669027),(2198,193519750979609),(2199,9187406390848056967318),(2200,93699573304412208104112187),(2201,12618608874397388030034),(2202,12987561780168377958506),(2203,7822284278447064383545),(2204,8560262140983932141704),(2205,2804229396314603225116),(2206,4706088536082561941140490478174344),(2207,1400725049712230527),(2208,70124486763723117825433736),(2209,4706088536082561923127191480320136),(2212,231459277914167),(2213,8191345281054136459435),(2214,572025879401054268),(2215,1612415123859095720),(2216,71334740911058234872725699),(2217,13577299093589781389353),(2218,7822266266798542487701),(2219,1121499123834806441),(2220,9187406393047214530718),(2221,12544470567849095217205),(2222,22952968262),(2223,1121523313560445097),(2224,17047568495),(2226,139654890078420),(2227,999920078253842627),(2228,76170960666816820410744984),(2229,1720503713938792520),(2230,1144051210254975169),(2231,136903896236178),(2232,75264155603635255375331496),(2233,1121523314298724505),(2234,93701122785877303921459262),(2235,1396215950244036661),(2236,8634116680070481952955),(2237,70730388537581479883169946),(2238,27717877887),(2239,8633932013240480686234),(2240,8080547707078648873122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23bc44985f910cd 0x60415e8697114e 0x356c14c82950b9a 0x10b47a98efb001a) (w 0x10c10485b304e2 0x277436f4271831a 0x2e3c0d8827107e7 0x10c10490df00aa)) (q (w 0x42e46688e808363 0x213c13d8a3e84e3 0x229c408893b1126 0x63c0d68bad0d2e) (w 0x193c83847998bda 0x23c463d88ef1246 0x1a4c40c87e711ea 0x9c41f98799121e))) (q (q (w 0x13c231846f0052 0x10c477d853701b6 0x437c0d890ab00da 0x63402180550412) (w 0x6362d985b1006e 0x2eec0d8ce5f0d2d 0xfce72f86928413 0x82400a84870bde)) (q (w 0x243c7d847999eb6 0x402c2a687988f9f 0x1aa441489c30d2e 0x1e667ad88f510fa) (w 0x6d415982bd0361 0x1f3c7ad879907a6 0x21f415e879a8363 0x17b423381e711ea)))) (q (q (q (w 0x3d6c1048263035a 0xacc15e8f7488cf 0x1f3c23383d3036a 0xdc4b781b100f6) (w 0x15e42d9804300aa 0x16c42cc85091d16 0x6c60c6859b0c8a 0x15e45cc890f07e5)) (q (w 0x6342cd80551eb6 0x3b3c78d86de87e7 0x393c4d0446787a6 0x119c5d38ca9057a) (w 0xfcc003806d00a2 0x15a42cc857912de 0x6c402a818d0b36 0x6362d985b1006e))) (q (q (w 0x6320d8c5791f61 0xf4c15d418d8d8e 0x1b1e138864887e7 0x6344794799a172) (w 0x193c2ec418d80aa 0x224c47788b91cc2 0x1f9c49d88f120be 0x1a541ca88191022)) (q (w 0x1b444a489130672 0x135c74781fd03f2 0x2bb42e6890f1d92 0x3746b290051f2e) (w 0x15bc021895d0ae2 0x35948028ae900aa 0x15bc4ae804300aa 0x7e60c6857101ba))))) (q (q (q (q (w 0x10123cdcfb3006d 0xdbc0a780b90442 0x1b7c20c8b8d2102 0xf4407185771c7a) (w 0x2ba433785090f36 0x166c2cc8e8b00aa 0x1f3a05cc0430a9a 0x7e42bc859b00aa)) (q (w 0x10c2a685390172 0x7e205cc1f9031a 0x402c5b340c18182 0x6340e780c110fa) (w 0x7e42cd8f5b0af2 0x7e42cd81b08183 0x15405c80c1121e 0x40143378f448173))) (q (q (w 0x1f3c02a8fb315d2 0x15e40c680550172 0x1ca205cc1f90b36 0x2e447940c187a2) (w 0x166c81240b980aa 0x2ba46a98a148363 0x3ecc2e685cb0362 0x3dc33341b180aa)) (q (w 0x10c84f86d102b6 0x63405c81b1121e 0xdac36f41cf80aa 0x243424b90910516) (w 0x15bc29d90ab00aa 0x34aa0fcc57101c6 0xa3c574428ba296 0xdcc145870b0ccf)))) (q (q (q (w 0x15c407181f9004e 0x1540c680b90ade 0xf3c7d341f9839e 0x409c15e91128517) (w 0x6148629033069a 0x206c275872d0406 0x3420d869315d2 0x243c021909f006e)) (q (w 0x1540e7818d0362 0xdcc14580c10b32 0x6c605c81f91d16 0x76429781db09cd) (w 0x364c1a683bd04de 0x60c01b8339046a 0x7661b9828b03fa 0x7640d880e512f1))) (q (q (w 0x7e474585990182 0x10c84f81cf0c8a 0x173435841b18172 0x8c407b8271122a) (w 0x37ec86f8f971d1e 0x63402a859b0da2 0x10c0d884311b22 0x199c2b740f78172)) (q (w 0x10c218842d00aa 0x3a2c2998fd4839f 0x10b421880f7039e 0x2e40c680430362) (w 0x28205cc05511e6 0xc245b840f7a1de 0x73e80b86968363 0x766021818d01ed)))))) (q (q (q (q (q (w 0x73a0fccf5b0411 0x14e4731854d1cbe 0x38401b804d0cde 0x3d6c2bc80431732) (w 0x7642cd818d101e 0x2da411a41cf80aa 0xfe41f88ee50c12 0x1b3427686df03f2)) (q (w 0x2485984a91cc6 0x15e42e6820f172e 0x2e432285991d16 0x1540ec859b101e) (w 0x73c2bb84c10086 0x243c4d441cf831a 0x166c2bc80b900aa 0x38f20e7c1cf03b2))) (q (q (w 0x23ca0ecc4ed0832 0x216a0e7c055039e 0x1bdc45c8f7708f6 0x229c409881d0ee2) (w 0xe540d78bbf0d2e 0x1b442f68cfb1942 0x118c2b880cb1bf2 0x2e47a9873d08de)) (q (w 0x15bc57690050086 0x29e40e7818d0b36 0x40fc019802301ce 0x15c4368856f15da) (w 0x73c05c818d0b36 0x1e2474d84dc81cf 0x39c8028e630172 0x73c576804300aa)))) (q (q (q (w 0x154125818d0ade 0x1372104c0b901ce 0xf5c1fa83fb16c6 0x14b47a98c750d9a) (w 0x2e40c681f9101e 0x73c104857901ce 0x38f20fcc0550086 0x7e4337803716fe)) (q (w 0x39c40781cf085a 0x7e6021818d00aa 0x38f41698faf1c85 0x7e4731866f006e) (w 0x2e40c68055101e 0x39c02181cf085a 0x393c4098d5e83f3 0x3ed48028e368497))) (q (q (w 0xdce731828b94f2 0x15e40fc890f0496 0x63402a80e70412 0x15447981cf0172) (w 0x73e8558b9881cf 0x15c40ef86030b36 0x39c05c818d0b36 0x73e0e780e683bf)) (q (w 0x2e240068e6f1011 0x1b7c1fa83f10b96 0x204a0fcc0550d9a 0x10c84f87cb1e9e) (w 0x8260ef80b901ce 0x4302125cb7f0aed 0x1a5c09d8bad0806 0x42cc1078813012a))))) (q (q (q (q (w 0x92c2b585cd1c9e 0xdc104837d078e 0x3a2c2cc81f90cde 0x63440781cf0af2) (w 0x2e40738043213e 0x73e02a81df0c8a 0x6342b886032185 0x12842e941f98172)) (q (w 0xf141e38b89006e 0x1b3436f83f507e2 0x77c7d8420980aa 0x7e42bc8055121e) (w 0x42d415d41cf839e 0x172c2f38e3d05a6 0x154731880f0cde 0x38dc20e828e841f))) (q (q (w 0x7e453c8fb50b32 0x77c0e78e63041e 0x73e05c818d00aa 0x77e7a9859b0f31) (w 0xf5c4ba83f50529 0x6da0fcccfb1f5e 0x1c6508e8d1246 0x2dfc0218e37006e)) (q (w 0x72c0db424b8aee 0x328474684851a22 0x2bb42e681d90d9a 0x92c260856b200a) (w 0x1ec7a981f90a5a 0x10c40ef880f0c8a 0x77c10780550086 0x2e220dbc0430862)))) (q (q (q (w 0xf5c6058d5b07ea 0x27bc67d860314f2 0x8220fcc56f0ae2 0x77c0fc859d0516) (w 0xdcc0db80430862 0x73c21881df036e 0x2e40c6804300aa 0x2e602a88f301ce)) (q (w 0x206c39689132221 0x6ac57940e78d26 0x4441c586cb006e 0x1b4431486230d76) (w 0x22644fe8854831b 0x63407388ad117e 0x14c368890f0406 0x42e20c6c4b50982))) (q (q (w 0x17240c69089126a 0x15344948ff7093e 0x1542cd8f1d02b6 0x16cc2d880b90086) (w 0x16c46f080b8831b 0x172405c41b78b66 0x77e855893e839f 0x1bbc420853f10e1)) (q (w 0x7242ee8343202e 0x39c1e28259031e 0x3bb2073c26315de 0x39c47741c987a6) (w 0x20443f3893b13ee 0x72447986931032 0x2cbc01481fb0c46 0x80c49f806b0096))))))) (q (q (q (q (q (q (w 0x14d42a68055121e 0x127c25280530086 0x14ec7fb84b50982 0x2e433681cf036e) (w 0xea4214406b92a6 0x6ac50e86de81cf 0x82649f80b883f3 0x42ac29d8ff7094a)) (q (w 0x1ae0db80b900d6 0x10c2a685d104a9 0x174476e420f8172 0x2ddc7f28d6c8497) (w 0x11f40e88395078a 0x2e9c028824b00a6 0x3664006820303f2 0x2f0c2e485cf0ba2))) (q (q (w 0x19b40fd8d5d0c66 0x2e4021815312a6 0x3a2c2bc81b70b66 0x166428485670ad2) (w 0x1540c685b100d6 0x2a3c1044153841e 0x35745e182310b9e 0xdc05c85671d16)) (q (w 0x16c42d9806b02a6 0x1ac07b804280d7 0x1ac05c8dbd03be 0x54e3e886cc81ef) (w 0x166c0c6c0550cda 0x2ec88641b78172 0x3dc0db859b03a3 0x2b9a0dbc0b900d6)))) (q (q (q (w 0x166c2bc890f201a 0x2e40db80550b92 0xb744ad41b781ee 0x77e42b88851136) (w 0x21cc4228b6d1111 0x269c49d81df103e 0x2bbc34988131022 0x154366839511e6)) (q (w 0x403a0e8c0b903a2 0x250405c41df921e 0x348c05d8e488413 0x83e5e18e808177) (w 0x1ab48708a0f115d 0x204c40889a71276 0x22fc53e86ac8497 0x22b448388551132))) (q (q (w 0x3c641a1824b0d26 0x1b40c28923151e 0x142422b82028497 0x954335845c84ab) (w 0x2ec487820f0496 0x427c104800900da 0x16642cd85c9036e 0x1ac07b85791d16)) (q (w 0x1ae05c804300aa 0x23cc05dc4ff0d25 0x6de80c909281ef 0x22e212ac90f01ed) (w 0x96c1a1884f148a 0x18bc31182590d76 0x17ec0d58575057a 0x1bdc1e986d12012))))) (q (q (q (q (w 0x166c74d8693103a 0xdc33685c9121e 0x2e410485b10b66 0x22e2145c04300aa) (w 0x213c43383830f92 0x1aec1b9c343051f 0xad46a685750c46 0x207437b828b0632)) (q (w 0x166c74d86d10d26 0x2e42e48043121e 0x16cc01b83d300aa 0x15447982090b62) (w 0x1b4474d85c904aa 0x348c02180550b36 0x16c410485b3006e 0xa9c449428b8172))) (q (q (w 0x3dfc34a88111276 0x1b7c1e28259031e 0x23cc03e808d15de 0x17241168e0f121e) (w 0x15a42b381fb1aba 0x10c48108e9b0052 0x16cc01b866d1a46 0xa2c05c85b10412)) (q (w 0x7ee02a804300d6 0x224c8bb80e718cd 0x2bbc43e884f11ea 0x229c40889f71276) (w 0x1a4c40989a711de 0x7ec2e4890f11e6 0xdc691828b00aa 0x39e05c85b10b66)))) (q (q (q (w 0xd4431d8ea11279 0x316c13a82db1bfe 0x7e443e88f510ce 0x1d6447788a701ce) (w 0x23cc3498813134e 0x15414585c9121e 0x16cc01b8d230072 0x39e05c85b10412)) (q (w 0x1724336912504a9 0x24447cf8e9b1e86 0x2e402a859b0da2 0x39c10480070086) (w 0x154073815283f3 0x54e05c866d03f2 0xdc06184a315f5 0x1b7c1e383f507f6))) (q (q (w 0x1542a680670d9a 0x19e05c87c50086 0x3842b8857903bd 0x2e410487c511e6) (w 0x77e02a80e7039e 0x77c7a1857903a1 0x243c10480b900ce 0x7e402a80e7039e)) (q (w 0x15e4807406782a6 0x19ac01b80e10ae2 0x1f14479890f00ce 0x73c0fc80b90412) (w 0x19e0a9805501ce 0x19ac314810f006d 0x1540a980671cc6 0x7e407382090172)))))) (q (q (q (q (q (w 0x55c84b893480cf 0x1b4485c8cd11d36 0x39e03680430b36 0x3a2c2b3820f176d) (w 0x8cc1188a8e821f 0x36c0148bb702a7 0x3a6c5d380510ada 0x19b40738467021e)) (q (w 0x824003806d006e 0x2e402a85b10b66 0x19c021806b0862 0x166c48880e6821f) (w 0x54c32540e7800e 0x43c073818c82a7 0x10c403382090172 0x3a2a0c6c04300d6))) (q (q (w 0xdc7a1866b08ba 0x1fa4125801683a3 0x15c481585790a5a 0x74401980e1036e) (w 0x1f140098153031a 0x73c487820901ce 0x1ac2188067021e 0x10e05c804300aa)) (q (w 0x1560f18b4104b1 0xce2033c3d31d45 0xf44366406b849a 0x3861058cb88173) (w 0x3a32073c1d90aed 0x2e64306410f835e 0x54c072833a82a7 0x25a20a9c3cf0d6e)))) (q (q (q (w 0x63643e889304e6 0x6de30e867d0c3d 0x204c3f785bf17f2 0x73e349881b0fb6) (w 0x3fc030871f0b2d 0x14c028807d183e 0x244c04d81cf031a 0x20444fb8039062a)) (q (w 0x1acc519418d8d26 0x1f460f88b51096 0x63470b82bb05ee 0x204440d89f70fb6) (w 0x33c0c588f30d26 0x231467788d8819f 0xd0c067860c831b 0x7ac3bf824d21ba))) (q (q (w 0x15b4229800d0682 0x12b426a91510912 0x54c03d8f0b004e 0x2e9402185b10ab6) (w 0x3c1c1e786a70bde 0x9342f640cf8dbe 0x2e6400489e108a6 0x33e06783cf0b62)) (q (w 0x23cc0a9c90f2191 0x105c21b41cf8086 0x33e06781ce83a3 0x73e4a6856912d9) (w 0x33e1e786df019e 0x7662f885fd1195 0x23cc48787cd0d25 0x33e067864d0ce2))))) (q (q (q (q (w 0x237444c867310a9 0x2ec44188ad117e 0x76c0ee8ecd15c2 0x2ee30985ef0aa6) (w 0x2ec12c82270419 0x6b433883db19b2 0x98c11240bb8c26 0x12a42ba80db0716)) (q (w 0x2e642e586bb160a 0x10c30980bb035a 0x16cc2e68671019e 0x43489440bb8b62) (w 0x2b8407b41db82aa 0x17b40da831303b6 0x6c2a985cb08a6 0x19c406780431432))) (q (q (w 0x3de2d881ed0b66 0x1b7c07b86cb0175 0x1662bc80588177 0x372c60f40bb8176) (w 0x3a1409e800f10a2 0x149429085c508c2 0x3404544850500a6 0x9d40c68c8d12d2)) (q (w 0x3cfc68382d7068a 0x1f9c4fb87db1ef2 0x2064408881b0f3e 0xfc0ec8fad0d26) (w 0x10c2a980cf0176 0x7ac24481b6801f 0xf3c5cc89e11b56 0x73c2df88f10fde)))) (q (q (q (w 0x1a4c40d87db1026 0x2c7205dc3cf0dbe 0x43741a1887d20be 0x2407285e31de6) (w 0xf3c2928b99000e 0x33e304804311ae 0x1f402989f11731 0x26542878c1f0a56)) (q (w 0x1a4c40889f71026 0x33e02188d7019e 0x2784126834f0bd9 0x19c406785cd172e) (w 0x1a4c40889f7079e 0x209a067c04311ae 0x33c05d40f78c12 0x280c509400f801e))) (q (q (w 0x17b421e88d71172 0x17345cb89e1049a 0x10c00785ef10fa 0x3e47983cf0ce2) (w 0x284c28790db1021 0x21f446b88a71172 0x3e479800f0086 0x259c0c782bb1125)) (q (w 0x250c224844700fa 0x235c4778c91183e 0x20444fb88190fce 0x2ee1e788f10d26) (w 0x10c067c90f0206 0x26da007c8f3001e 0x40e1e786df20ce 0x1c920c6c04311ad)))))))) (q (q (q (q (q (q (q (w 0x52c3df803904f6 0x11042e28b990286 0x3a4a0dbc2370a0a 0x224c17081cf84f6) (w 0x6dc46480f710ce 0x206c3ed8671114e 0x324421e850f1026 0x27dc60f807d0bc2)) (q (w 0x17120dbc6931022 0x14142208a55135e 0x40c0db818c83b7 0x3b520dbc8b9001e) (w 0x2bac13d889307a6 0x219c45380f7087a 0x17f42ff86711192 0x6dc0eec18d0a1e))) (q (q (w 0x3e479800f0206 0x259c0c783f31125 0x23bc4be84471286 0x324428788190fce) (w 0x27dc46b8c1f00fa 0x243c02186931022 0x2ada007c8f1001e 0x146c34682cb08ca)) (q (w 0x25f457889428207 0x112c2088a06836f 0x1c3438c879500be 0x21c5368c91124a) (w 0x20444fb8545010a 0x1bfa0efc50f0d26 0x1624584901d0436 0x52c04082610382)))) (q (q (q (w 0x21444348d77102a 0xbb40c789431176 0xad415d81c9057a 0x1f9c379823707a6) (w 0x1bdc40d87db1032 0x27dc2a2807d103a 0x78e28786931022 0x7b2007c00f11e5)) (q (w 0xbbc76641ed8c0e 0x14143818b8283f3 0x2324453887d11ea 0x2bbc76341fb8d9e) (w 0x19c407b843d20ca 0x1da450585ec81ef 0x379c575868f087a 0x22e4449850f072e))) (q (q (w 0x44146a2420995de 0x1ee43e089a70e5e 0x83e2878542841b 0x1f4107820d1171) (w 0x3d6c76682bb05f6 0xf4c2f686cf087a 0x229c07b8209036a 0x7ee33881fb0c0a)) (q (w 0x29545ff8ef711e9 0x1f5c3fe8e031506 0xe5c13d8c190f0a 0x219c1c18893058e) (w 0x7b445388b91192 0x143c658422583f2 0x438c116c8a71172 0x6340fd81f9044a))))) (q (q (q (q (w 0xb42d885b306ea 0x28620fdc00f0086 0x834107422583da 0x3b3415d82fb00fa) (w 0x17b4367843d1eb6 0x19c410481b507a6 0x229c2f780f71172 0x235a07bc22511ae)) (q (w 0x3dc0fc90e3045a 0x7ec11283750b66 0x16c40078043005a 0x3de4ed8d40801f) (w 0x7e608e809d0241 0x204c4d38f5b08d9 0x7ee0c6800f0da2 0x3b3449780551775))) (q (q (w 0x2784072824d048a 0xaf42f785cd172e 0x19c40fd86970d26 0x826479800f078a) (w 0x219c13381ad00a9 0x7742f7887d17b6 0x7ec34b8693057a 0x8240078671078a)) (q (w 0x10c0a9405591e6 0x1b44007415380aa 0x23f40db889a83bb 0x36bc47e8943047a) (w 0x324403e89a70a1e 0x20443f389f7183e 0x6de34988131032 0xaf409e8b3f10a1)))) (q (q (q (w 0x1704029809d00fa 0x1f6c37e8c1f0d2e 0x20b43d887bb1386 0x40f44348daf1052) (w 0x6dc2f885ff11fa 0x112408e8bc4836f 0x307c64885c1013a 0x26544fb87db0dfa)) (q (w 0x246c40988111036 0xf8c0db88f9222a 0x8dc0a9818d03ba 0x154021800f078a) (w 0x2e7422484b082a7 0x20ac3dd87f11922 0x18d46d78da91052 0x240448388dd1e1a))) (q (q (w 0x1540a988fb0da2 0x1b4c00780430ab6 0x1562e4800f801e 0x21c669827d1d25) (w 0x15042a282cb010a 0x3cdc44f88a91112 0xfc501869282a7 0x6de021800f1a46)) (q (w 0x321c0ae8a470845 0x1c920aec345042a 0x34041448c1d0076 0x2bbc4898871068a) (w 0x28d444941dd983e 0x32fa0fdc449088e 0x1c9443484fd09c6 0x25a4428803b21a6)))))) (q (q (q (q (q (w 0xd1413a8757183a 0x1ffc11b8e5110fe 0xa7440e86f71032 0x20444fb8c1f00fa) (w 0xe485b42098d26 0x35ac1a383ec841b 0x20540a58589181a 0x21f2107c9250e4a)) (q (w 0xa7411b820f183a 0xae45df42259aee 0x11241068225057a 0x307c03e80670412) (w 0x207437b881113ee 0xf4c349881b0fb6 0x21c0ae8af88413 0x57644a887f072e))) (q (q (w 0x11242238a3503b9 0x307c577891302ba 0xd0c0f5832682bb 0x36c49a86bb0c62) (w 0x19402880cb0ada 0x2254899839704f6 0x984874885c83bb 0x2041f583431086)) (q (w 0x83c0a1839b18b2 0x21740328b3e841b 0xaf41708eb7211e 0x111c51a8f5f041a) (w 0x57438a81dd0892 0x143c60f807d1aee 0x54c01c866d0b66 0x8dc0078d23007e)))) (q (q (q (w 0x1dc43ac81b70086 0x207437b893b1026 0x20444fb881b0fb6 0x3c691803f0d26) (w 0x45a0aec8b90086 0x24d435b80db00d2 0x5b45d281d11726 0xbb42ab8157002e)) (q (w 0x72430788a70412 0x16cc60f807d056a 0xf4c38a8c910b62 0x1a4c40889f702ba) (w 0x173c0068d23007e 0x1540c6890f0ba2 0x1b7c45c800f0086 0x9ec2878d0882bb))) (q (q (w 0x23f4457889b1236 0x170426d81f882db 0x1bf46488c1f0b7e 0x26544fb87db1622) (w 0x204c408881b1386 0x72673881b78b16 0x5b61f1823702da 0x15401f815d0da2)) (q (w 0x6340078d230086 0x27745ea888483a3 0x20444fb8c1f00fa 0x23f4457891b1026) (w 0xfc0c681d10a1e 0x57436880551a46 0x8dc0e4800f0086 0x10c02a803f07c6))))) (q (q (q (q (w 0x574007818d1a46 0x10c2e4802c80ab 0x3e4a9800f00aa 0x229a02ac19b17ad) (w 0x57644982cb039e 0x395c1e98fb311e6 0x1b4445c818d001e 0x40c4b385448393)) (q (w 0x3bd2081c4470892 0x176451a41cf8982 0x206440887e71276 0x2ea0e8c2cb0d36) (w 0x348c0e48043121e 0x776280863e8177 0x29ac65f86391765 0x2ee05d88f283f3))) (q (q (w 0xf8c0f181031125 0x250c40889f71276 0x1a4c40c87e71522 0xfc48788ef019e) (w 0x63402181c90176 0xacc7e082ba819f 0x33e06788f083c7 0xf8c2a081fb02a5)) (q (w 0x1a4c40889f71276 0x3c33691250a1e 0x10c0e4818d007e 0x243c06788ef046e) (w 0x1efa01fc1c90176 0x1b4445c40bb84f6 0x3c407403f807e 0x136424840cf807e)))) (q (q (q (w 0x17642c78591042e 0x3e3c5ce86850d06 0x1fbc3ff87e7155a 0x193c4098819134e) (w 0x236448b891b0c6a 0x36bc47a415391b6 0x23c43498813134e 0x36bc47c41c9921e)) (q (w 0x33c0e441fb91fa 0x7260c6803f1a46 0x449447a816d18f5 0xfc4878f350cda) (w 0x33c00781c90086 0xb2c45c403f831a 0x23ca0b6c893019f 0x188c644403f807e))) (q (q (w 0x73c726847c8393 0x14a2104c38f0982 0x201c8b4420d8af2 0x323c00d869f1d96) (w 0xf4c1e285cd03da 0xd43388e570d9e 0x21120f6c0311e92 0x20a487187bb1482)) (q (w 0x222471c910315de 0x83e79b88af205e 0x23d4778852310e1 0x11ac3b74225a1c6) (w 0xaf4403422d96ee 0x21c437b8c5308d6 0x3bc4291882f1086 0x1814112822d2206))))))) (q (q (q (q (q (q (w 0x8b613d8754844b 0x235c11288c11116 0x17b42e6843d041e 0x32c7a481ed0c0a) (w 0xf141ca82d31c7a 0x1b3c7ad824907a6 0x94c01883750b96 0xb4338800f1cae)) (q (w 0x172401a8043007e 0xfe021803f005a 0x45e20b3c16711e5 0x7b600786cd0cde) (w 0x15c2107cb8b10cd 0x166007906700b2 0x11442e6820913cd 0x10c30480370b96))) (q (q (w 0x108a104c03f001e 0x19541ab82a30322 0x21f426b80fb1a3e 0x23c445c886720be) (w 0x265448980371126 0x204449d88130eb2 0x235c349881d0dee 0x83c021803f072a)) (q (w 0x7b41e880590412 0x195467f81de844b 0x22e41c184d70596 0xa1401b889311e2) (w 0x1a4c40e86f7044a 0xe5446b84590baa 0x8241078043007e 0x23cc0f683d100b2)))) (q (q (q (w 0x347c0ca8bb283bf 0x24ec1ab8cbf1af2 0x206440887590ffe 0x21f434983591026) (w 0x224c45c886720be 0x83c0ef839511e6 0x7b41e880590412 0x18dc31c8368832b)) (q (w 0x1bdc07d8a6b1806 0x206440e89950ffe 0x219c34982cb1026 0x23cc44988f11172) (w 0x1a9c1078195050a 0x10c1ca88d70636 0x7b41e880590412 0x52c424405983be))) (q (q (w 0x3044a68570832b 0x3b24337803701c6 0x166007803f00b2 0x22e2060c397114d) (w 0x10c02c88d702ba 0x5240fc415d91e6 0xc7436683ed0c9a 0x9842ff83950732)) (q (w 0x2b46b081e083bf 0x3c6481382eb1946 0x21f2056ced3035e 0x6bc77241eda1b6) (w 0x204428781ec83f3 0x37cc00641ed8d2e 0x400c05691670302 0x1bfa056c0431da6))))) (q (q (q (q (w 0x16242de82098caa 0xbb414a80531346 0xd0c1a3884f0286 0xe0c60183ef07d6) (w 0x265428780fb10ce 0x1bdc40c87ff1026 0x23c407dc697103a 0x229c46b81ed015a)) (q (w 0x135c33786cd072a 0x57402c800f007e 0x77c74942258086 0x1ffc40e86f710ce) (w 0x7b476a86971032 0x7b60d78ede83bf 0xf5408c81df11e1 0x288c0f6886683bf))) (q (q (w 0x8ce13a8345190e 0x3ec43384fd197d 0x1d64119887d1daa 0x1bdc40c87ff1026) (w 0x3ee1ea8697103a 0x23c2119c08f0e41 0x229c46b81df01f6 0xdc1ea86cd0c9a)) (q (w 0x164007803f044a 0x210202cc04302ba 0x20fa07dcbbf03da 0x3ec76a82b5011e) (w 0xaf4366866f006e 0x219c056803681f7 0xb8407d83d510fa 0x3c02c82e305ae)))) (q (q (q (w 0x23cc45c815d007e 0x12dc6b540598da2 0x2a42056c6850d06 0x23bc44989430206) (w 0x27dc49d88190fce 0x16445c86931022 0x1a1207dc059121e 0x307a081c25f0c72)) (q (w 0x25f42ec894312ce 0x143c40889f70fce 0x57634988190c9e 0x23c20efc4491921) (w 0x35402440fb81f6 0x3ec479404997da 0x2b1c2bc893081ab 0x3ee34b881b0fb6))) (q (q (w 0x5bc0f6c2230415 0x37407281e31f22 0x78e1bb8d97136e 0x384c51787310091) (w 0x20745f680ad0c6e 0x40c2ec8813132a 0x246c40c87e70ffe 0x63407d887d0be2)) (q (w 0x381c15d82bd00fa 0xc6c2ad8943031e 0x1f9c33b84d709e2 0x19342f8891b1032) (w 0x3b247da81e311de 0x35401f83cd001e 0x22e4478804300b2 0x2b685880368093)))))) (q (q (q (q (q (w 0x300c0d040fb8cee 0x28e40f9831f0646 0x1b9400287470f56 0x229c38382830502) (w 0x143c32789430bb2 0x1f9c3f788110be2 0x204c40e86f71032 0x156c14e84d71236)) (q (w 0xfc07d818d11e2 0x3c02c804911de 0x1624517410381aa 0x24840f78dd31702) (w 0x1b843d387911472 0xa0c14086e9000a 0x193c49c85d90e0e 0x1f9c08188bd113e))) (q (q (w 0x206440887ef0ffe 0x634287891b1026 0x23bc2f880fb09ae 0x354021803f0ab6) (w 0x23cc02c800f0092 0x12636f80058da2 0x269c6d7815d1135 0x237a02cc6931026)) (q (w 0x2d6c01b40d582a6 0xf4419d40fb92d6 0x31c4498410381c6 0x54e36683d503f2) (w 0x219a0aec00511e9 0x2c1a0d0c8b905c2 0x38c08187f30366 0x162c05e41038786)))) (q (q (q (w 0xdac07d40bd9eb6 0xfc574866f017a 0x6340078049000a 0x8b444940bd82ba) (w 0x57405e88a71eb6 0xda05ec005031a 0x3acc10740fb8206 0x36b441489c30d26)) (q (w 0x83c4c541038b16 0x17942f591391eb6 0x8cc1598557002e 0xf0c02182e91daa) (w 0x40c731866f0c9a 0x5740c6858b006e 0x3c731866f01f6 0x1401f8049017a))) (q (q (w 0x23f42f88058817b 0x36bc47840599206 0x243c3498813134e 0x1405e88d700b2) (w 0x34e470340598086 0x176c0fd40fb8786 0x204c40c89a70fce 0x354081c90f0d26)) (q (w 0x63c32680430ab6 0x3ed4002907301f6 0x2f400783c30d9a 0xaea07dc04900b2) (w 0x3ec081818f15f6 0x193433b84f101aa 0x2f402c83c30d9a 0x1401f800f0ab6))))) (q (q (q (q (w 0x1647980490086 0x24c42bb86b51c3d 0x2e436680370946 0x2b5a024c00f007e) (w 0x38c562800d1546 0x19ac4b580371cf2 0x1401f800f0092 0x12458080048093)) (q (w 0x19ac574405992d6 0x124002800f00b2 0x7442eb8c908093 0x77c49d80c11772) (w 0xb2c349881113ee 0x16648788ef114e 0x16205cc5c90009 0x224c36888b90092))) (q (q (w 0x19a202cc18d0172 0xfc05640bd9dd6 0x173c80940ad801e 0x140078059015a) (w 0x3d246ac829880b3 0x24cc2bb86310d72 0x19ac25180330392 0x1ccc0698326815b)) (q (w 0x15c211892502be 0x433410a896904ba 0x2fb41a28a31183a 0x156c43e82d704ea) (w 0x207437b87710eb2 0x2b43498813132a 0x135c33586cd072a 0x229c45c800f007e)))) (q (q (q (w 0x2e448788d70da2 0x1402480590086 0x3c57a866880af 0x16602b8005007e) (w 0xaaa056c05711e9 0x3bfc0cf85d914a6 0x224c87c819b04f6 0xd4c25e86e7124a)) (q (w 0x1ab462d81190d52 0x2b401b858b1a82 0x26540c681df114e 0x27dc49d88190fce) (w 0x23bc40d87db1022 0x243c3498813134e 0x16602c803f0092 0x2ad2056c0570dbd))) (q (q (w 0x21f4213898700fa 0xd4c25e80210f22 0x316c55486ad0d52 0x229c47a858b1a82) (w 0x20444fb89950bb2 0x20643f388ef11ae 0x243c3498813134e 0x2b41e186cd0c9a)) (q (w 0xfc0078059017a 0x15c02480050086 0x31448508d8480b3 0x2f66538d3e815b) (w 0x162c5548a7310f9 0x269c0c6850f114e 0x23d448786931026 0x2f405c8d3f07ea))))))))) (q (q (q (q (q (q (q (q (w 0x14024805700b2 0x15c02c8d3f1e7a 0x38f2002c8f3000a 0xb0c37a404981c6) (w 0x166367800480af 0xfc0078a150d99 0x2e60028043005a 0x10c01685e9056d)) (q (w 0x1ecc43e40bd800a 0x2f417d884f11ea 0x1c21c8e7b1aaa 0x3d2471b856f15f6) (w 0xf5c22980e709da 0x3c2e580b90da6 0x164453802d007e 0x2f6021800506ea))) (q (q (w 0x54a060c26f0fc1 0x10c1ba802d0c0e 0x41241c680c081a7 0x125c06d802901a6) (w 0x15bc7a48037001a 0x191402183750ae2 0x1e0c7e1828e8183 0x17b4303908511ea)) (q (w 0x355402882b1011a 0x125c2b585af0226 0x39ec01b84f7001a 0x2f42e680c10872) (w 0x1b4c1eb86c9114e 0x172c71683750172 0xb401f8059001e 0x10c46b8043000a)))) (q (q (q (w 0x15e42e680c080a3 0xb400785cb00a2 0x1b4c1eb86c900b2 0x141ba803f0172) (w 0x38b48b840518086 0x181401b810f1c56 0x3c36983d700a2 0x10c1ba802d007e)) (q (w 0xfe05c8059000a 0xcc0168b7f19ed 0x10c0078005007e 0xfe7ae903a801f) (w 0x3a028c41f15b5 0x10c002802d0b92 0x269c7ad86a8800b 0x3e35386971026))) (q (q (w 0x211a021c63b1a25 0x385202cc85f05ca 0x2b7205cced503f2 0x449205ec7ff09f2) (w 0x172447740c18cda 0x356164885481a7 0x299441b82cb16c9 0x23dc47888b91126)) (q (w 0x23da06dc00511e6 0x45f440840e7800a 0x2202081c69501f7 0x2e7c532885320ba) (w 0x40c16882c5141a 0x36e44980db01ce 0xb447bf90df109d 0x20dc4e186971126))))) (q (q (q (q (w 0x59c47b88f114ca 0x36e2cd800501b6 0x307c287829f0e1d 0x270c34b87bb11ae) (w 0x23c44498a65106e 0x23d406d800511ee 0x47415240db91e6 0x11142a04119823e)) (q (w 0x1d24372802f0a32 0x1be2017c1a30e8e 0x54e476811f8afe 0x364c03a82310051) (w 0x3814476415d852a 0x63675c802d11c2 0xc1c2a78e890191 0x2d1c47a41a380ea))) (q (q (w 0x115c00480988393 0x224c7f1914c83a3 0x6040d381e483bf 0x340f7c09903c7) (w 0xd401881d083e7 0x3be401441d18376 0x54426481fb92ea 0x545b184850906)) (q (w 0x274420242158612 0xd4018826703ce 0x101415881ba844b 0x23aa116c22503ce) (w 0x307a119cb470af6 0x23cc349881113ee 0x1534487823791ae 0x1ab211ec07d0aa2)))) (q (q (q (w 0x2f044714249968e 0x23d412488290f76 0xe3c1a1807d0aea 0x340278a17052a) (w 0x6a42a6842b099e 0x8f43048309002a 0x141c240424b8162 0x2e6212cc45104ab)) (q (w 0x99c0f342638116 0x92c12c41ad835a 0x248c11e8609002a 0x18240d680b1006e) (w 0x98c00a8309047a 0x18b401440b1847a 0x120c264823d92ea 0x2d8c227806f090a))) (q (q (w 0x22c09a814f001a 0xc2400a81a90162 0x1cc70c408b8c12 0x22c01b8451042a) (w 0xc2400a8609035a 0x9a4116408b8162 0x3e0421589750052 0x2641339140845b)) (q (w 0x8b4241844d006e 0x1bc05581ef1f02 0x2c4184801500ca 0x6ac0e840998116) (w 0x99c68e81e70302 0x8540458309002a 0x100c0f340ab8162 0x7cc003808d0376)))))) (q (q (q (q (q (w 0x8540558037089a 0xc2400a809916c6 0x120a04cc08b0162 0x54019822d1b32) (w 0x53c5b1806f0116 0x2ae05883090132 0x37c4055800b1c35 0x5404c8033029e)) (q (w 0x3c3a045c08b0162 0x14a204cc1810702 0x2422055c50f0466 0x1480a41d18d26) (w 0x437c267892283df 0x2c605880730a72 0x182c2f7807d046d 0x2d8a045c0b10116))) (q (q (w 0x2c6184806f02a2 0x11fc7fe842b0051 0x7ce01a84e90376 0x141c81b84cb0d75) (w 0x3a5a10ac42b08fe 0x235c78b850f140e 0x34742f7860b045b 0xd481b8a8d00a6)) (q (w 0x4c11a80150376 0x347430481bb049a 0x3ff465782691e76 0xe0410a8029030a) (w 0x1cc0588099001a 0xc2404580c500ca 0x106c0064233802a 0x19403980b10132)))) (q (q (q (w 0x22c00a8309018a 0x142dd42338466 0x92e22682378b6e 0x31fc30481f3046d) (w 0xa40c282691a3a 0x34119824b042a 0x1cc05883810132 0x5418480c500ca)) (q (w 0x7ce04581b1029e 0x6960c081a5006d 0x22c0d8814f046d 0x17045a388de842b) (w 0x206c4ca87db0156 0x107c11642339026 0x182430581ef08fe 0x2ed427984e90bde))) (q (q (w 0x3140398053042a 0x85604580150612 0x237474b8ce30155 0x8b41198692845b) (w 0x8b2119c5ef045b 0x1cc029822d921e 0x4f400a8309018a 0x92e0f9808b0362)) (q (w 0xff42018f252285 0x54125860b2082 0x22c0d8814f0612 0x9a468e424b806a) (w 0x12142838029030a 0x2c400a860908a2 0x342268e1884b3 0x1940f38d1d02d2))))) (q (q (q (q (w 0x314039802d03de 0x96404580150612 0x125c7ee848684c7 0x98c13480290a0e) (w 0x2c4125802d03de 0xc2404580c500e6 0x92e12c8215002a 0x7bc2b784e51b35)) (q (w 0x391c4584259805a 0x143c47789f9165a 0x8b4369889311ae 0xa419b84cd0c62) (w 0xa444e88dbf049a 0x91c0f384f9030a 0x10f409e80531b36 0x1dec01b82f104ce))) (q (q (w 0x34227841904b2 0x854125814f034a 0x194058807303e6 0x6c400a8309018a) (w 0x182c11942638116 0x113c20c825904c6 0x1cc02980b1001a 0x92c0d281f3027a)) (q (w 0x19410a81b1029e 0x22c00a8309018a 0x44e4305822c8163 0x18240d68036834b) (w 0x6c40a780150612 0x44e20d6c24b0116 0x6b40d2802d03de 0x4f40f9824b0162)))) (q (q (q (w 0x3140d8805300e6 0x2c60458309002a 0x2cfa0d2c3c107fd 0x22c184806f02a2) (w 0x71c0d281ba835b 0x26548218528834b 0x23cc28786931026 0x15342a8890f11ae)) (q (w 0x100459f41b18162 0x6c4029808b0612 0xdc2268254838f 0x2acc47741f38856) (w 0x14c0e38294842b 0x1aea0d8c3090362 0x71e1c084cb099a 0x38ec11281a503e5))) (q (q (w 0xe040588065016e 0xc2400a81e70362 0x34740c280290302 0x6c41848a17035a) (w 0x7ce1848a16834b 0x26400681c714e9 0x9a401481f300ca 0x2c42a68015034a)) (q (w 0x26720d2c1b1035a 0x7420e3cf91039a 0x26544c788130d8a 0x43a42bc85290f5a) (w 0x235c0ea864d0a1e 0x1b442da83e109ee 0xdc02985ef0702 0x415c0e98405072a))))))) (q (q (q (q (q (q (w 0xc2401b80e9092a 0x3405b80270702 0x3f220e8c0650132 0x1a4c40888ef164e) (w 0xeec112c8f303e7 0x1b442f781d3080a 0x3ac1fc813a83a7 0x16d40e9871303c2)) (q (w 0x71c0dd81d10da2 0x2dc0f783810612 0x892075c0650132 0xbc420283b9078a) (w 0xc2405b80eb04ce 0xc2450b85ef0702 0x8f4813904a81d7 0x2dc0c28ffd0132))) (q (q (w 0x3ac0fd802900ca 0xe040d2847508d2 0x22c18480150362 0x6b4058854d0aa2) (w 0x6a400685cb0133 0x26418480150c12 0x26403282948133 0x19459f84010612)) (q (w 0x22e04583090132 0x26646e8e970df9 0x79c0f282690315 0x1c94001844a8163) (w 0x1e5c2878c1f0a82 0x4dc11b40b78dda 0x6968b08f9c81d7 0x3b420d4c6d9211d)))) (q (q (q (w 0x6bc76086070166 0x10c429e41ad9a36 0x335c03986b919a2 0x2c1c0d480c88363) (w 0x1a940e681d70566 0x335c039854f1c02 0x15ec47141a985f6 0x16040a341bb91ae)) (q (w 0x71e7c28028828f 0xcea0e8d0dd07bd 0x28ec41b41d39292 0x3a520f7c9ff0742) (w 0x1aa435684b301e6 0x434093815483f7 0x3314710833a821b 0x8962878b20824f))) (q (q (w 0x23d2116c58311ad 0x2e847ff42339a5a 0x4c4692423d9852 0x892125c33f0672) (w 0x9668148255800a 0x19d2131c57b0df1 0x20dc3b187bb1686 0x27fc53f8a4e84cf)) (q (w 0x99e13389fe8513 0x99c485428b909e 0x15d427780ea853f 0x2e3a151cec10ae2) (w 0x26c40d98e1d0012 0xbbc2dc8b031966 0x201c0258afe854b 0x2e4479989b08557))))) (q (q (q (q (w 0x230414f889a8573 0x23b428b8152853f 0xb1669b85c082a7 0x10ea14fc29f10ad) (w 0xb1e45c884f21fa 0x213a0fac1f51179 0x8c2d642d19556 0xb5e00288e285a7)) (q (w 0x133c2d642db91ee 0xbc62f9910085c3 0x2a9444e43138cae 0x2fcc41d4315912a) (w 0x52407983ec8633 0xc7e01e8ca4863b 0x2382191c2fd2189 0xc9e02980730a52))) (q (q (w 0x21644618ccf1161 0x264448d4337913a 0x18945aa434f8cae 0xd34486833f21ba) (w 0x162c48543539b22 0x259c2ee435791c2 0xe36139871086b3 0xe3e0418ddb183d)) (q (w 0x20da1d4cad91781 0x266a1dcc6c11bbe 0x124a1e2c57b0a22 0x145c27d8541081e) (w 0xf3e22f8526878f 0x34521ebc14b0b8d 0x1f543e9878b131e 0xfae5da913887c3)))) (q (q (q (w 0x3a21f9ceab1b2d 0xddc6cb833f0796 0xff62e7820a87f7 0x5ac0068dd122ae) (w 0xdd403283fb0446 0xa54037829319aa 0x23da1fdc377060e 0xddc1f943ff8d9e)) (q (w 0x43741ef833a87e7 0xc41fe440381d2 0x1b5436783fb0806 0xfcc0b5800d0446) (w 0xa4c66a837500de 0xddc183829500ca 0x8c0898d5480cb 0xff62cd867887f7))) (q (q (w 0x88c1fd80791aa9 0x2fea01fc03f02d6 0xa4c00682ef0b96 0x3994100822303fa) (w 0xff46ab803f1616 0x1b3c36a806506ee 0xbbc5cc8bfa807f 0x9c3218e6502ba)) (q (w 0x37ec36786d506ee 0x134448641fd807e 0x1a841fdc5350a6e 0x297c4654403867e) (w 0x108e736841990a2 0x234a214c9b90fa6 0x10ae48288ff0ff2 0x2e2400685cb0852)))))) (q (q (q (q (q (w 0x19042688f1d0a96 0x100c14a815d1afe 0x365c19f83950262 0x1b3c36a806506ee) (w 0x7f401f8dfb0c66 0x9340f344039902 0x5ac6e886410416 0x152c149815d0032)) (q (w 0x1941bb86a10d3a 0x14da214c6d50efe 0x14d221bc93500ea 0x37ec21b864909a2) (w 0xfc6fd84030852 0x8c482641fd83fa 0x23641c788948807 0x9401183528853))) (q (q (w 0xddc18284032076 0x960fe803f1bf6 0xd4e428842911fd 0x1b0a214c38f109d) (w 0x10a4448857b129e 0x10de32b83a88853 0x10a446a888f166a 0x23b413188588853)) (q (w 0x894214889d11c2 0x1f6c702426386a6 0x1b1446b88e31076 0x15ec6bd43538cae) (w 0xd4c47088ed031a 0xf6c312833e831b 0x9414a8079220e 0xddc01f8dfb03fa)))) (q (q (q (w 0x2a0c225402580ca 0x34420787350f2a 0x2b1c2b0855f09b6 0xfe6bb857b1c0a) (w 0x3abc4478ed310c5 0xfc4258b3511b2 0x1bdc2a0854500fa 0x20f43dd878b0fb6)) (q (w 0x1b0c41b88351076 0xa546e8915480f3 0xbbc1588ed30526 0x2354472838f1122) (w 0x89418d8079109a 0xd4e28b86f883fb 0x10a642988e7112e 0x219221cceaf109d))) (q (q (w 0x1e2c37b843913d2 0x10a45328835107a 0xf7c01a84a70c62 0x92c06580df0af2) (w 0x8c411184130a6e 0xc1417786a1004e 0x1b454782951aaa 0x2242125c009000e)) (q (w 0x1e442688d5071e 0x7f465d4079844a 0x92c03c82ef052a 0x355203cc0390636) (w 0xddc4db804d1662 0x303a0fec025000e 0x25746d590ab16ba 0x1c367867907fa))))) (q (q (q (q (w 0x1be2125c0250012 0x1a8444e85370af2 0xff6036829505de 0x1f5c17787b112c9) (w 0x15ec37c85c1113a 0x145c0a583fd11c2 0xe5403c88ed10b2 0x1941bb8c8103fa)) (q (w 0x1b3c12580250daa 0xff6177829480f3 0x9c01185a904e1 0x9400383771aaa) (w 0x16a46fd42718496 0x8c21cc027044e 0x7561bb833f03aa 0x1f9c2ef86810bb9))) (q (q (w 0x10f40c685410f7a 0x7344c984f70aaa 0x315c8978293031e 0x98c17790f312f6) (w 0x18ac2ea85b5044a 0x24d46fd84c50996 0xcfc0ea84390052 0x14c88380690096)) (q (w 0x1b3c032837704e2 0x1e41258025000e 0x1960fe83951902 0x1fa4034c03507bd) (w 0x14e44bc843501be 0x360c34f86a1004e 0x1b414a8d5505de 0x1e42ea81fd00ca)))) (q (q (q (w 0x1b3c01280070012 0x229a012c3770daa 0x330a032c8b91962 0x1b0a03cc5050afe) (w 0xda06fc6bf0482 0x43e1e983d5021e 0x1b9428984090a55 0x73674590de831b)) (q (w 0x1b0c0eac9851781 0x2c3c06f80f883fb 0x98e4cf8a0881f3 0x2b02110c22104d5) (w 0x9ae01a8031046e 0x6bc0fc8ee1006d 0x44e2138c167041e 0xad450c86a11d7a))) (q (q (w 0xf5404881af0bd2 0x2eac13880371dc2 0x102613585ef0b96 0x10e63528ebd1769) (w 0x1fcc222c2c711e9 0x152c15a81c9009e 0x1b4c21c85510d42 0x142f786cd0d9e)) (q (w 0x1b3c0e48444889b 0xf3415687f50fba 0x2864746844d0786 0x9c42e685c9000a) (w 0x9ac2f785cb1756 0x2cc00c44458812 0xbe468d878f056e 0x111436981af03f2)))))))) (q (q (q (q (q (w 0x172c5d582710812 0x21420fcc26b0bde 0x22a445d8895149e 0x35e06b857484d7) (w 0xbf45d88975038d 0x10260c08b9684e3 0x1912222cc211da9 0x1024149444d8b92)) (q (w 0x134c855844d0702 0x102617e827109a2 0x224a226cf9b0d2d 0x20444fb884f14da) (w 0x2aaa227c225089a 0x226404c88e912ae 0x36a04cc44f10aa 0x36e36a86a70b92))) (q (q (w 0x36c14a80530131 0x1b54204838105fa 0x39040258d488133 0x12e04c8ed31daa) (w 0x172c2e690ff142d 0x36e0b386928133 0x12e17e80990095 0x1a2204cc6a91215)) (q (w 0x194442944098706 0x327c59b444f90b2 0x1b0222bc57f08a7 0xcfa1d6c665075a) (w 0x4d47f04207840e 0x11761778d950062 0x118672a89db1a59 0x1ec411280ab1c7d)))) (q (q (q (w 0x1b542d344638f76 0x14141eb446586ea 0x23141128ce887af 0x22dc713884c88cf) (w 0x2fd44ff446990f6 0x1444713446d84e6 0x11be44888711086 0x21d44458cdd108d)) (q (w 0x34426c87a888eb 0x1efa23dcac70b7e 0xdd4112847d84e6 0x27fc54188d288ff) (w 0x1f409e8b390866 0x1f5441a85450b82 0x1b3c112847f0f72 0xdd42bc84650b4e))) (q (q (w 0x157c281847a8867 0x29a461a8411194a 0x1ec43dd878b0fb6 0x35f441b88351076) (w 0x11fc2e4831488ff 0x10cc4458891112e 0x89423285790636 0xc561ba85a70d9e)) (q (w 0x1f7430580152279 0x32c46285d121a2 0x1e2c3ed85611506 0x236c4ff88351076) (w 0x22d446a888f11c2 0x11940128579062a 0xdd411285a70d9e 0x119c62e4315861e))))) (w 0x1e2c68a443391b6 0x23fc541847f0faa 0x120618d88e51196 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2089179),(7,1053911040402358328),(9,1049465171914481850),(14,92367500042293),(16,224855228514332),(18,139104932552885),(22,136904634491092),(23,846781816176880901284088234002),(29,22951403539),(31,58493049780826436098663832031519522834),(32,1270064574820999191),(33,208915598581837),(36,70730351788226114873680031),(37,9335119981415266427049),(40,7268580173825031446610),(42,7261360160768113455343310830166034),(43,309512817329053221160864653332),(44,7084306412612870471737),(50,864793395251576914),(51,1148518522038804630),(52,9371878340133253464222),(53,855787295844196519),(60,4612181473767006625865),(61,129758010237125),(69,905329640121639065),(76,14020669548871533035612),(79,864774695164502069),(80,67103500542409780936212632),(81,10330428913095199105044),(82,4464440851152175808532),(83,4612100385330925314068),(85,12544920997089587666964),(86,1747605571018334267),(88,574462515688425413388788842632),(91,6936836649909437185741271085596696),(92,9408879919618994905257),(93,229253677801527),(94,15680673774355847061545),(96,1148547112495407279),(102,27505866598602031528951835),(103,105561236906039),(105,1925222),(106,9150269673678358126647),(107,990912328102043805),(109,206724830658681),(111,25636626479),(112,631420149132809441467375648930),(115,1794174),(117,14966964375),(123,209465354395716),(124,7748752016770601882815584646127660),(125,25301958783),(129,1053912139914084408),(134,105565801160859),(135,77077581330124838779936937),(140,11437233557518980227103),(143,4612095891077817884697),(144,23576414872910430543773720),(146,544992184660123679),(147,76169411041232688092758165),(148,75263491403740715653734536),(150,1058466873409659034),(160,2988579729715277037593),(162,96718677547953526690521113),(163,193520153632793),(169,76774832893467366846291993),(173,1139531116543770772),(174,71636714043979869497786549),(179,16644636777),(182,105565331071033),(187,1878117601235132469),(188,52178243255081260601996605983754985491),(198,118789505945952442181124114),(201,13208364209916566904867),(202,900803493190180897),(205,1612345848115879971),(208,105564391546937),(209,9187437914944326279304),(210,1720514711337255094),(212,9187437916045448650905),(214,616563962114580608987499405465),(216,76473745542068633647620249),(219,1697925784700190766),(221,14631469149),(223,9187347842952517140628),(225,4464440851153048338457),(226,1058466321505992859),(227,7527118359970660556956),(228,138553096568925),(230,8080633281518480228505),(231,8560244124936155218056),(232,628931575443817697552687677594),(233,1139522868662984858),(234,25703440406),(236,126457259958377),(237,7464798276576306018402145380343836),(238,7464199113295060448452635762343964),(239,6863008520379512487996),(241,70124486763725866201800840),(246,1053937981793280162),(247,571992890495377430),(249,9371981919625543622760),(250,1053947876122378273),(252,1148548762366828649),(253,940872212183290680807919091739),(254,69825095778326),(255,71335294173751263377039523),(257,614087780394927324580592025752),(259,1058449279075770522),(260,33551639448860288771932188),(262,1531345375045763092),(263,16644374633),(265,1342130966160039973),(266,25637667046),(268,1657385142991847469),(272,97318457401512),(274,14631469139),(278,116556621914203),(281,1531362417878671380),(283,14966964382),(284,11806208974138999431207),(286,1144019870952112191),(287,11437481256048577101871),(289,128452426897000134244384806),(291,574473698252265855907775398024),(292,1711487719396319292),(293,1139547609620766901),(298,17114497107),(300,14228111443),(305,572023677089415223),(306,207273646334012),(307,69823350890521),(309,93700237387201062685048934),(312,959378883769442473),(323,626468390525356572487737131163),(324,571992890763829273),(325,83571407069239),(327,1441257445150359612),(335,9372081002115880910972),(336,1022646675147966299555693518871),(337,69823583636526752788193434),(338,42208039758158091079308134061977174168),(341,64079857656638373778096279),(343,1121502422705283220),(348,5050864751122693435648795441561746),(354,193524247789633),(355,864793393238089820),(360,188026689642551),(361,1135028616763637933),(363,2089050),(365,1032282),(368,1135028616763580572),(376,69826371182665),(393,8523669577),(394,5050867224886598415251335797358645),(396,25703448656),(398,11806208971939439157275),(399,12765561280206211293203),(401,869297544567824553),(403,841876000182014603231916425298),(406,534850852578098396726964789398),(411,76773873933022853512282194),(420,24483146198677838979498014),(422,918837140468826260),(423,8523817063),(425,414381197859676185),(427,1144052858045317213),(428,886396504000022855628754444311),(434,22971952030670855738851356),(436,37479504587904174864564252),(439,112163139592379),(441,1441257446559776920),(442,136903896236219),(447,106115020071065),(449,12886278193),(450,70126220762173494508462216),(454,188571747541045),(455,572003886282760217),(456,1135019818925662394),(467,6368941559803120303825736308047890),(468,69826371084310),(470,1720444883556589615),(471,210015244214303),(474,3394583760614417907737),(476,38387453524891682654838825),(479,100063678767145),(482,27506198594956063894962201),(483,471007627008856278586197265574788331847698),(487,12988039102348070109261),(491,1585317651268771865),(492,824258248618221716),(493,15906717853),(496,106694640399005694940635218),(498,15495837039548818915393),(501,8560293671678881874056),(503,544971293200818201),(505,76472601713314080195051666),(507,1121499673456353444),(509,8744747601617900372123),(510,1121499673590669460),(511,16980582526),(513,15906177189),(516,13577668421745044684880),(520,22951796803),(521,7527113854721228750996),(522,119860593516741),(524,12987543765767183712321),(529,871580518303758268730889461825),(530,12544348966810664149065),(532,70730204047610646264250433),(533,9371999958214516916332),(537,8043735289216644120660),(539,69825901322262),(540,75264192564682345410011319),(541,1711473424000327772),(543,22951829571),(546,8523323609692205654185),(550,206720401080441),(551,1144042958414012440),(553,4612172457770786373706),(555,563009333156790346),(558,75264118597542821405933727),(559,23622950981),(560,563009333156814868),(561,127248740709400645543198740),(562,1121517817478783163),(563,8043735289216442794068),(564,539799892209279766318778327122),(565,616564264678144458866598158502),(566,572003886282760245),(567,539796869894730729745505853494),(570,58035154767076532647796800),(573,479135186761795379783466860270300323602450),(574,229253677768757),(575,7768425349295569814399014679298101),(576,23203903375085373316653763465362142237125864071221),(604,32946217245302501107204124),(608,1712331),(637,7017939052736485233372188291481618),(641,23623016525),(650,58035154640958701456261140),(654,229254281846834),(723,138553297944788),(725,139654017663206),(730,17047478490),(732,17047478447),(737,235851418828832),(748,1612349146718330947),(764,13909390023760722452521),(769,9408893446363412684955),(780,4685968450062046019646),(784,1139511323186798761),(799,7464199112387406844042631729889308),(802,16913375466),(803,3121521),(816,9371999958215322099796),(828,1144051209248342203),(829,139654017630367),(831,792358097817801353149326803000),(835,22972247214609230224318482),(849,616564567167862796102271443080),(867,76473302901279506403074196),(880,213859441066002),(881,12544200348022960726041),(883,216059135492124),(884,218257487577106),(885,220457182003228),(886,224855362748446),(888,3088737),(889,3481897),(890,37782326334113491792052244),(891,3547457),(892,414376250057351193),(893,1058450378587496602),(894,186923151433748),(895,2878034374362090684444),(896,217708402933788),(898,222656205258780),(899,27716632626),(900,213860246470686),(902,217708537167902),(903,28253503538),(905,869297544769216676),(909,3252501),(913,153387106943006),(914,23576045938027306682605586),(915,3350807),(917,3449113),(918,3514649),(920,3186971),(921,3219739),(925,25569230880),(926,1139531116745236628),(927,3318049),(928,3514715),(929,3252517),(933,1711436584052072507),(934,3186987),(935,1711436583984914485),(936,1346600480524247074),(938,68726725189682),(940,3416373),(941,3449141),(942,810731500172943415),(943,139102986403949),(944,13577704463740095545452),(945,3449143),(947,855784545655677080),(948,3547447),(952,3416379),(954,139650057699387),(955,3383643),(956,174277693636636),(958,23576414949485369715179550),(960,571992890763812889),(965,3416411),(969,3187015),(970,3252551),(974,3449161),(976,3514697),(977,3187019),(978,3219787),(983,2892117),(984,3449173),(987,12618527811805132292154),(989,3449175),(991,27985068082),(993,193518408802325),(997,1693459025222631545),(1005,3514721),(1006,1121523314298650777),(1010,1896075923242672166),(1011,3481959),(1014,563010433741979690),(1015,3416427),(1017,8633932013241286017178),(1018,1121523315104096440),(1023,3481969),(1027,828761848514101396),(1029,819738698890780713),(1030,544996034964021289),(1035,208922913775676),(1040,981884784526180375),(1042,207266331328572),(1048,3137905),(1049,9298140916629932441796),(1158,112161730027669),(1159,16644882537),(1164,188022193053721),(1166,1121516718034165913),(1167,206716307038264),(1170,215509513912350),(1171,2877989338365145890834),(1173,1711436585125814325),(1174,1720475121737383995),(1175,869299194237984922),(1178,139104127639708),(1179,1860047126223708230),(1181,3383607),(1186,140203773485214),(1187,8670969634171584471212),(1188,139101912670395),(1189,1139541013624758459),(1190,139103053766828),(1194,23576857711881583510011934),(1196,93695551328666912121307177),(1197,11437260579666835947545),(1198,999920078253678739),(1199,8117553784117240520858),(1200,995399983804162202),(1201,12618527815103667175488),(1205,140201558532283),(1210,112163139592373),(1211,3383655),(1213,1121496924677259414),(1215,188023401308239),(1216,179775386009630),(1217,38387453335714659312222246),(1218,3137879),(1219,869299193969549462),(1220,208915598630972),(1222,3088753),(1223,3383679),(1224,25301082222),(1225,1121523865061073065),(1226,3416405),(1227,1697907642758479940),(1228,37782289553216984526004249),(1230,824258248953872534),(1233,4464526443738177142804),(1234,1148524020402397338),(1235,3416445),(1237,207274854023228),(1238,990910679573176515),(1239,2878034384807786717212),(1240,1121500773102297238),(1241,1531270607113986073),(1243,1139515171880214682),(1245,25636626511),(1246,227057674633295),(1247,1121513418693976233),(1249,3449209),(1250,1040435979809480854),(1251,27917885472),(1252,229256563884123),(1253,1720568580225597519),(1254,1720568580225490976),(1255,109962437927015),(1257,3137889),(1258,69825901330505),(1259,1148521271623344282),(1260,869297544769233046),(1262,1148524020133961878),(1263,9371810785588751425694),(1265,1121523865061089461),(1266,1720503713402372223),(1268,190221686366234),(1269,15435948139),(1270,23622918176),(1275,3383639),(1277,69825901248585),(1279,210015244263479),(1280,210564866211900),(1282,101167350997015),(1284,210015244214327),(1286,25703686248),(1288,206716306726967),(1291,1139516820946329748),(1292,13423149161),(1293,210571913494728),(1295,128657088569469),(1296,32342123319906909152313362),(1298,1711436584052072501),(1299,1697907642758479892),(1300,188023401234505),(1301,1531274456545533977),(1302,206716306628633),(1303,213310356422684),(1307,11806208971939909074975),(1310,495455339618820169),(1313,188029843685398),(1316,45083936612377),(1317,117107921231941),(1318,127007888679061),(1320,1144042963648446502),(1322,1657384043480162352),(1323,1657385143260479561),(1324,1121499673590669476),(1325,11437274092115052650518),(1326,1040448624260456616),(1328,1121496923871953046),(1329,8560226109437798056007),(1330,25636626539),(1331,1711487719396319340),(1332,186923151433796),(1333,13577299093589848498217),(1334,188021991727129),(1335,544992736429359177),(1336,193520221036569),(1339,69824491774007),(1341,3449191),(1343,3137847),(1344,4685765759488022167590),(1345,23623073865),(1346,13208364209916567019561),(1347,93090424309049696622772249),(1348,8120926281),(1349,1076489516310028442),(1353,3121505),(1354,68725651243040),(1355,4612231013362907709496),(1356,25569517678),(1357,572025879535648860),(1358,572025879535517756),(1359,65289853400927223680278664),(1360,572017633064190025),(1362,25636626535),(1363,2892119),(1364,1711436584052023349),(1365,188022595706905),(1366,208915598762076),(1367,194071923327032),(1368,544992735691022361),(1372,1720444884026400827),(1373,4464580490782197825604),(1374,1477237859294978116),(1377,69827109437544),(1378,1058450378587398298),(1379,193520221036575),(1380,58830784970825),(1382,8670974137770540777659),(1383,959370087072440467),(1384,38388006945207401260163094),(1386,37782326356634788598030358),(1389,4612167954170756350020),(1390,13577290084189959888937),(1391,1896066026362380313),(1392,65288783480752204265234568),(1393,1148520721598955670),(1394,11363464597822077575204),(1399,102266796671027),(1403,1585317651268821061),(1406,11437445232199628939305),(1410,923343489412317364),(1411,106115557154982),(1412,1585455090826338336),(1413,139103053717676),(1414,1076488965346123938),(1415,210015244181535),(1416,28186746909),(1418,1720480623255535743),(1419,100064081625147),(1420,11585127268431583174682),(1421,1040435979876753577),(1425,122609372348567),(1426,7969898771128894758983),(1427,17046560871),(1428,70124486750212318741995656),(1429,1058450378654703779),(1432,855786745685713044),(1435,208915598770267),(1436,9187383865151929393302),(1437,572016533485453360),(1438,855787295844130979),(1440,12080996517),(1442,616563659809352239834249511062),(1443,119860995530845),(1444,208915598762044),(1445,873801142920011931),(1446,22951977030),(1447,1711436584051974173),(1448,208915598319645),(1449,193524851769424),(1451,1058450378654703789),(1452,122608164495519),(1455,27717001323),(1456,69827109437496),(1461,563016481123041336),(1465,1135019818925662388),(1468,14630756445),(1469,76473265944734366996922555),(1470,1042417452724886877704731156502),(1474,15704498285),(1475,819747501359243321),(1479,122605748281490),(1480,8117553791811473039506),(1482,1053962167961600093),(1484,1892498),(1487,1720503712999719039),(1490,14966989000),(1492,111229809516710255802687512),(1493,15503736978),(1494,819747501359702073),(1495,188021186420761),(1496,959372835851509917),(1497,364816861537484828),(1502,9371900858131054755992),(1504,22951976982),(1507,3763473600595984924690),(1508,106388866615251497218408471),(1509,22971951954095916701679640),(1510,210561980096565),(1511,23690125334),(1512,1270046982970499095),(1513,155585324793874),(1514,229253677801525),(1515,2804229396314603143186),(1516,104465954168855),(1519,130307833028780),(1520,572015983461023794),(1521,11437553315291949621270),(1523,11806208975238779543593),(1524,3137857),(1525,4685765762786892619801),(1527,23019094089),(1528,1541641414099589639752234892959762),(1530,25703391282),(1531,32039412254177979615510556),(1533,9371999958213980504232),(1534,1441187618913329177),(1535,13577299091388744867881),(1536,28253577266),(1538,193520154026057),(1539,572023680512360504),(1540,109962438058089),(1543,128657827389637),(1545,13624737989),(1546,99135754491495030840434713),(1547,1736787),(1549,756688303973269527),(1551,22951927830),(1552,113262651236535),(1553,15704514671),(1554,1035933475935215680),(1555,4464526443736432287763),(1557,11806208975237974138905),(1558,1720501513976463487),(1559,139653682085999),(1560,1035926878865449012),(1561,188023938105423),(1562,1531274456545533971),(1563,155585995964444),(1565,22951452691),(1566,136901614297152),(1567,8707912662465063354581),(1568,25569517630),(1569,1765480880367058974),(1570,1765621069173342238),(1571,12618824985600273399832),(1572,210562651430937),(1573,66801121355896757796634760),(1574,208915598319661),(1575,12988048109547727036437),(1576,208915598368813),(1578,945901050953973773564379619356),(1579,9187537021075908370600),(1581,208915598368797),(1583,1139539913106489500),(1584,7822284278442500808763),(1585,98966449619093),(1586,25502392397),(1587,213330758180923),(1588,23622950944),(1589,7748752016769384271591084761776152),(1590,120960977551519),(1591,7018530795329298214214326133735450),(1593,1558295504352665629),(1595,23622918173),(1596,64078676821777090490097717),(1597,7084387493899106459752),(1598,92367097372725),(1600,16980582464),(1601,8560262139884420497544),(1602,210015244263483),(1605,55012766304948031429550134),(1608,22951927878),(1609,15436079215),(1610,210015244607550),(1611,210015244238895),(1612,23623958620),(1613,210015244214319),(1614,210022426263679),(1617,7822248249101095469207),(1618,1558296054712672282),(1621,9187518980837935972488),(1623,869297544567750809),(1625,1121500773102297254),(1626,229253677752355),(1628,1148521271623344298),(1630,963211045193030827897044484118),(1634,104466155413658),(1636,120960776314901),(1637,12544195844423333355545),(1638,1531273906789720089),(1639,369330907532156953),(1640,139101912670389),(1641,3800349060048760324114),(1642,959370087072440473),(1643,1121513417821560985),(1645,120960977592474),(1646,414377898653687833),(1647,562996688168902709),(1648,1121515067961442473),(1651,25703448649),(1653,56631023542345),(1654,65289078637662383513960584),(1656,89464347867014655371427876),(1657,13577299093589848498223),(1658,115463853326510728799469615),(1662,1711554783766814749),(1664,4464494904794943995929),(1665,869299194237984938),(1666,1139516821349032106),(1670,188021991727135),(1671,89464347849000257130405926),(1675,37782916629923850497703956),(1676,8560262138234816569415),(1677,1121523315305283753),(1679,1396151622304178207),(1680,579413671530262612657850040474),(1682,9372022455321329320094),(1684,1711436583582261301),(1686,1531292598890307604),(1687,1711436583985127484),(1688,1139513522209980564),(1689,113811936993429),(1691,10201079841),(1693,105565935509676),(1694,210015244001311),(1696,186925366026308),(1697,7707630123939681408462028938928172),(1699,28254068821),(1701,188023401308233),(1702,10403119255),(1703,1040437629345521833),(1706,9187325324954648723604),(1712,105565801291950),(1716,995399983804268701),(1717,2878034384807786692636),(1719,767592343199653063989620260905),(1721,851279295821291666),(1722,105013562237074),(1723,193519751274525),(1729,136901614280841),(1731,1121523315305259177),(1733,945889565199456730109268525122),(1734,38085258972482823352860702),(1735,1067465274222354596),(1736,112162871140533),(1738,8486331036854419472534),(1739,1139515171880214698),(1740,15436726471),(1742,990910679572979865),(1743,27717001295),(1744,69825095778354),(1745,3025545282055280410649),(1746,15906439365),(1747,13691846853),(1751,208915598762069),(1754,128107803115717),(1756,792352354387397244354023620664),(1757,25233924169),(1761,1040437629546848425),(1762,188021991530521),(1763,563016478237327405),(1764,210015244181551),(1766,1121523865061089433),(1767,1711436583582212125),(1768,11476992165),(1770,188021991792671),(1771,1720563082667376671),(1772,11363464596172743024660),(1777,94569275646117),(1778,11806407135271382786080),(1780,878300893853974677),(1781,11437233557519181594646),(1782,7822248249101296885912),(1786,855785096552456355),(1787,959370086870974617),(1789,1139540462862295221),(1790,1711436584052170821),(1791,1711436585125765173),(1794,193520154091600),(1795,1148520721666203814),(1796,103366442524693),(1797,101167216959509),(1798,1148524020133961894),(1800,139649251500085),(1801,59485062437012990036642639330333130770),(1802,140201558532279),(1806,7158165462447820128407),(1810,1144051210053648577),(1811,3394583760615223238681),(1812,9187383865151459606561),(1816,23018995744),(1820,563009333223899186),(1824,1139516820879220884),(1826,11437553315291882373142),(1829,105565196853305),(1833,120960977461407),(1836,107212988154007),(1837,119860459299015),(1844,9187302806956243468435),(1845,1058463023441027221),(1850,75264155603631956639121576),(1851,9335034398176925941915),(1854,9298154414233064259749),(1855,130306423758996),(1857,103915929772194),(1859,1693419987324641305),(1861,121510733455532),(1862,9408884439712907468966),(1865,66526158192690),(1866,32946032777861764011687964),(1868,126455112474729),(1871,1144042963649233000),(1874,129206911934613),(1875,869297544769233062),(1876,264946674347497482404600463388),(1878,846777897163497635),(1880,37782289463146641447387161),(1881,1148544911525994665),(1882,8633941001195530043449),(1883,864791194214801465),(1884,1121513418693992617),(1885,1139539911093215405),(1887,25637666878),(1888,1040432681274646678),(1889,918840439003775129),(1890,869297544701878422),(1892,1148548761762881719),(1896,70124781916130796891324552),(1897,1040432131384615062),(1898,1040435979809628329),(1899,208919893876827),(1900,869298094726373530),(1901,113262516986039),(1907,990909029164458135),(1911,1693479915003781176),(1916,6936804533563641110676),(1917,1053963273782206618),(1921,102815747006615),(1922,126457260343401),(1928,9372085536505458294971),(1929,69827109388350),(1930,105565600006207),(1931,1117009262800502852),(1933,7121267470700773654676),(1934,1139531116745236676),(1935,196828018049131),(1937,139653682086088),(1938,1121499673456353443),(1940,128658296529007),(1941,1787965339641208866),(1942,959372836119945369),(1943,13872771297529086025832),(1944,210019607298175),(1948,869298094457921700),(1952,130874042257554358644932668),(1955,11585118260682169860122),(1958,139650460450984),(1959,1878139598783643834),(1960,1144052852139614311),(1961,8634062631925674623125),(1962,1040432681140420756),(1963,1612347497383387177),(1965,16913350765),(1967,12618608884295005782070),(1968,986394983572717723),(1969,76776124719531572686340254),(1970,105565196886077),(1971,7084360442064772366398),(1972,8117553791814291906722),(1974,846776247090618516),(1975,13209012799739688190056),(1976,9150575969589370847413),(1977,864793395117137981),(1980,13208922725546104193088),(1981,959373385405841557),(1982,8117540287062723698850),(1983,100067638714425),(1984,106663500767381),(1988,1720477324451766382),(1989,67103500542403732950990997),(1990,1035930177400332346),(1996,8707723493685574607012),(1997,100065759666233),(2002,8670969634721742938274),(2003,855787295844196525),(2004,1891617409095147612),(2005,14020579437296499785780),(2009,1148544913472184495),(2010,131407344877727),(2011,869298094457921684),(2012,614076294640320205283031974036),(2013,873787398487720084),(2014,8117553799512148492474),(2015,628937620109773210803749224530),(2018,129202952257684),(2019,841863306497923736609925775414),(2022,572025878327312444),(2023,8080547705979137245346),(2027,1040435979876753583),(2029,14094366441083625750655),(2033,102263104725047),(2035,210019204644991),(2038,122608030015637),(2039,1121515067961319577),(2040,1711436585058705461),(2041,959373384130732181),(2043,990912328102264981),(2044,7859231816388424515733),(2045,846777347407716521),(2051,196819964190793),(2063,96721887853441084459483196),(2065,52177918696913520918137652931048202258),(2071,1135023666812919866),(2072,106663500800151),(2074,1720501514378666043),(2076,17114800252),(2080,1121515067961434281),(2082,828761848514125972),(2084,1121496924677275796),(2085,1035932929870848162),(2087,227066198704358),(2088,209474012659942),(2090,1053958869426716765),(2092,1720501514379116671),(2093,105561639608375),(2094,959372836052836505),(2095,12215287859),(2096,1612415117818658854),(2097,8634112124237743226972),(2100,8634116678970970251451),(2102,1071985917353828522),(2103,70730278001244872233148578),(2106,1121517267789979801),(2107,8228243272802927886523),(2109,563016480854868028),(2110,767592344971126034494074978376),(2113,8670929088029365018788),(2115,8191345281054673428652),(2116,986405429537317021),(2118,562996687028052020),(2119,864792295672914078),(2121,999919528095088794),(2122,918840439406518426),(2124,11585118262331840045098),(2126,873798943896707223),(2130,111229809381552786005377128),(2133,990909029164687507),(2134,756688308402659385),(2140,1139540462862434485),(2141,959373384130699413),(2142,113262651236539),(2147,102765631471777038054629427),(2149,8670956115125022974135),(2151,1058449279075852442),(2152,1139539910891774106),(2154,116560447037494),(2155,8634067138824910356628),(2156,186926976696405),(2157,227054654545973),(2158,103366643802266),(2159,990909029500231833),(2161,1121523314298626201),(2163,1139513522210029631),(2165,9335110967619613073595),(2166,136902687924377),(2168,126456052408487),(2173,871613154209068515041629929496),(2174,209463139639321),(2175,873797844385079445),(2177,1711484419519758461),(2179,116558635663509),(2181,1711473424000327788),(2186,1135035763185762397),(2187,1053955576194228371),(2191,846779545894019226),(2193,8486457146987082793022),(2196,1139539363350675613),(2197,9408681751889541669027),(2198,193519750979609),(2200,93699573304412208104112187),(2201,12618608874397388030034),(2202,12987561780168377958506),(2203,7822284278447064383545),(2205,2804229396314603225116),(2207,1400725049712230527),(2212,231459277914167),(2215,1612415123859095720),(2216,71334740911058234872725699),(2217,13577299093589781389353),(2219,1121499123834806441),(2220,9187406393047214530718),(2221,12544470567849095217205),(2222,22952968262),(2223,1121523313560445097),(2224,17047568495),(2226,139654890078420),(2229,1720503713938792520),(2230,1144051210254975169),(2231,136903896236178),(2232,75264155603635255375331496),(2233,1121523314298724505),(2234,93701122785877303921459262),(2237,70730388537581479883169946),(2239,8633932013240480686234),(2240,8080547707078648873122)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33ac469847f1549 0x120c67588c68907 0x6b2240c31b0902 0x33ac45d41ad861e) (w 0x6b424084839166 0xc548ab90ed0866 0x1b3c35c84650af2 0xc561ba82250b4e)) (q (w 0x29a4281841117ad 0x9dc3d887bb0fb6 0x2f8441b883b04f2 0x9e667588d314ca) (w 0x10ce54189d314c9 0x9e613c88cb11fe 0x9e4240c46711b1 0x15e48ab90ed035a))) (q (q (w 0x8942d386cf08ca 0x3b420d6c31506ea 0x63c03e80c7065a 0x7bc30580150aa2) (w 0xafc13984671502 0x22d444788e111b2 0x11b446941ef861e 0x11b447f4279911a)) (q (w 0x120c13c8ceb112a 0x11942bc81ef21da 0x6b41ba85a70d9e 0x263c53288f683df) (w 0x22ca196ca830fa6 0x11942bc832d04f2 0x9e61ba85a70d9e 0x9e447084331189)))) (q (q (q (w 0xc540d681ef0fba 0xdd42d386cf0af2 0x38a443b41ad861e 0x151454185c100fa) (w 0x20dc41d87bb0fb6 0x30c41ca8b1a83df 0x27fc35f86c310e2 0x6b443a888703de)) (q (w 0x11940128579061e 0xdd411285a70d9e 0x52c1f085c0835b 0x210443d887503df) (w 0x195c4284279844a 0x389c23782f91636 0x222c8af8c24862b 0xe8423a4315862a))) (q (q (w 0x1b0c1ca8315053a 0x1a1c5f043158d7e 0x117c01f8af708fe 0x29a42a088470822) (w 0x1e2c3ed8a2b186a 0x20d441d87b10f76 0x11a418d8315106e 0x23540f7884a807f)) (q (w 0x3efc13c803f116a 0x942bc8225035a 0x169c35c86cf08ca 0x1f6c64c403f86ea) (w 0x34ba0f7c83b035b 0x1ec44d382331c16 0x17b2119c7d70faa 0xf7469d825708d6))))) (q (q (q (q (w 0x6bc6518135030a 0x438c3058ed31daa 0x9e65f78d4a84af 0xf7218ac57b11d9) (w 0x14da196c033006a 0x1bea1f0c071022a 0x133c29c44338792 0x119e5e689fe88cb)) (q (w 0x2a0a034c03300d1 0x13cc59144699526 0x2ffc4188ab888d7 0x1f6c0e485c088db) (w 0x407c36d8787000a 0x11be42588b50296 0xa5223fc07d0751 0x22ca243c06f05da))) (q (q (w 0x18042364195832a 0x12560378c4a8923 0x224a18cc3191909 0x16fa1c7c84f071e) (w 0x30aa0a0c5c10282 0x125e1ce8c8517d2 0xe641cd83470691 0x32cc6ba897a868f)) (q (w 0x1efc0b185dc8693 0x36ec37889ec8737 0x13408283f28943 0x12a61bb8d31067e) (w 0x12c64518a49111d 0x2142048c0910019 0x145c47144b39c4e 0x236225bc065096b)))) (q (q (q (w 0x6e2265c8e50a22 0xad41598b8f000e 0x12362468ea889a3 0x21444728ccb10fd) (w 0x1d7404f887489b3 0x15ec3d783d6813f 0x236426588cb09b2 0x132e45d885111ca)) (q (w 0x34ba18ac31511c1 0x197c10c44d99526 0x30c41d083b889bb 0x175443a885b110e) (w 0x17145538a6c8773 0x16ec72987f289c7 0x3944ae8cdb0b72 0x41a429a44e5800a))) (q (q (w 0x182c43344e78b36 0x318c05786a51b6a 0x92c2cd85351df6 0x18cc59d44eb8e7a) (w 0x23bc2fa86a500f6 0x139c05784eb04c2 0x14d477d873d18c6 0x13ae12580e70b36)) (q (w 0x1a9406384731b69 0x29ec78f40c785f6 0x2fec59c8c9d106e 0x55427384eb018e) (w 0x3bec06e80e318c6 0x92c00285350e7a 0x31e073859b0daa 0x327441d87db0845)))))) (q (q (q (q (q (w 0x1b5477d80e51732 0x152c2a780e70b36 0x35cc89440e5818e 0x1c272407780ee) (w 0x3940ad80770b36 0x92c2cd80c70a9e 0x31e36a88b911e2 0x19445383a71125)) (q (w 0x1964f288350ee2 0xb240418b7d0ee5 0xcdc42c889d074e 0x1411e80651162) (w 0x214c144889680cb 0xd0c03289051156 0x2eac15a86bb0072 0x32c64085cb1b4a))) (q (q (w 0x153c6a686a10d3a 0x1419684d71df6 0x31b411b84f50daa 0x1cf42a58c130ade) (w 0xa1c2cd80c71ea6 0x3bec6098c6d0ade 0x3d4c39e854b0b36 0xa441c54065818e)) (q (w 0x445a072c111045e 0x1dc582822f99b6 0x92e2cd8ff718c6 0x17340f2834917f5) (w 0x42e424d800d02e2 0x1adc072824b2156 0x1a8434e86d5000a 0x166c063815b1fee)))) (q (q (q (w 0x3c742a7854b0032 0x1a846c7424b80ca 0x3fdc26386490462 0x166c12586bb02b6) (w 0xa1e0328f1d018e 0xa1c631822f00ed 0x1aec2638f1d0a9e 0x1940ad8ff70496)) (q (w 0xa3a032c59b018e 0x1948b740778dee 0x19433c8bbc818f 0x8be36a815b800a) (w 0x277a125c2f91a35 0x144d8897b1ca6 0xaac02782a2850f 0x1433c82ef050e))) (q (q (w 0x11b4433404f800e 0x232450c88b922c2 0x23da143c8a711ee 0x19446b88b9071e) (w 0x1b54117804f000a 0x13e032802d018e 0x19e487190ed1e99 0x31e032802d000a)) (q (w 0x229c0028b1711ed 0x305c00280650cf2 0x94c7b1422f80ca 0x23415a82b71ca6) (w 0x19e417d80051732 0x13c032802d000a 0x141418c404f845e 0x23dc45c88c9114e))))) (q (q (q (q (w 0x15e403280050cf2 0xa1a046c04f018e 0x1b5404640c7800a 0x56e36a815b011b) (w 0x15542f481cf0aed 0x278c1528e69220e 0x19e45cc822f2092 0x56c36a802d000a)) (q (w 0x236046801700ca 0x19e40468605018d 0x19436a802d000a 0x1940c283f680cb) (w 0x13c4a6815b070e 0x13c0029164809f 0xe14114818a80cb 0xc3c68d408d9956))) (q (q (w 0xc2c36d40c78a9e 0x56e02780051a36 0x222a0c5ca7f1bd5 0x27c421887105aa) (w 0x181c17c808c813f 0x13c00286da811b 0x2c62e680b0845f 0xb0c35f80830315)) (q (w 0x21f442791611126 0x63c00288f7000a 0x64117830b0162 0x1940ad854b018e) (w 0xc2c05881af0c0e 0x152c00c8607045e 0x62e03280c702b6 0x94e1c283f91da9)))) (q (q (q (w 0x23d2143cacf1731 0xd0c1b588f703be 0x3d6c36d8253050e 0x152c00c818b060a) (w 0x1430380c702b6 0x23d20adc065009e 0x4144355418b809e 0x56c0278f5b0316)) (q (w 0x3d9a0efc343000a 0x14c414a4253a0b6 0x421c69985728513 0x126c8a88ba50a16) (w 0x14ec844800d0052 0x61474582892156 0xa2600c8645048e 0xae45d289d91f15))) (q (q (w 0x3424d91511722 0x9c4745853100da 0xa2452c8185052a 0x1b6c4c989bf123a) (w 0x13c032864502b6 0x77e0ef8f25000a 0x23ba144cad101cd 0x1479142918626)) (q (w 0x540bf81e88547 0x134631800d04d2 0x10c477d842d121a 0x1aa20bfc5350a6e) (w 0x1b6c0bf857920a2 0x147ad82a30a96 0x56c02781df0316 0xa2445c406580ca))))))) (q (q (q (q (q (q (w 0xc2c7ad829f0106 0xc1443e830f109e 0x1403282f91126 0x2a844644065809e) (w 0x5fe7ad842b1e52 0x17bc3058005009e 0x1712032c15b00ca 0x1cc676418b8292)) (q (w 0x3bec218890c83bf 0xa2674585350a6e 0x166c39e807118bd 0x2a6a14fc54f009e) (w 0x1cc1ec42a38afe 0x4a600d8128854b 0xae6038859d0a6d 0x20440db898f01bd))) (q (q (w 0xadc0b88d94836f 0x1ce43c9844a85ab 0x16fc208814d09b6 0xc666488a690b82) (w 0x166c036822307e5 0x1a5a036c1131616 0x26f2089c50f132e 0xbc4468432d8a1e)) (q (w 0x45cc36d43378cae 0xe9e13084968693 0x22a443488511176 0x212c75888b487e7) (w 0xfde46f88d51146 0x211c42f82cd1115 0x20c4244423970e 0x44cc7af85451452)))) (q (q (q (w 0x223408f88b28857 0x215a08fc8c71092 0x2952236c8c10296 0x3dc59b44978c8e) (w 0x40d47c640f79182 0x15fc1a9449b8d7e 0x17142bf846c898f 0x302272c5051506)) (q (w 0x30601a8031046e 0x33c2273c57b158d 0x1c04944eb85be 0x1e00380e88127) (w 0x3a204ac0090129 0xe400640098012 0x136026800c8073 0x45fa006c0d90019))) (q (q (w 0x4cc30140d99696 0x4ce133815281d3 0x28f206dc69101b5 0x147c05541538be6) (w 0x95e75c82568157 0x149a19bc3371215 0x17347c0445b88b6 0x34f42e044f18b96)) (q (w 0x197c1d186c089e7 0x164c6fe811289eb 0x44e34b8813134e 0xc7c068802b0925) (w 0xae28885610abe 0xb227fc98f161d 0x546094501923a 0xe2c03d822b03d2))))) (q (q (q (q (w 0x1cf47de893501ca 0x13c14f859b1e3a 0x3962a782b9061e 0x33aa0f4c54f0d49) (w 0x180456e422b8af6 0xae62a78de8853f 0x5521c5c1350125 0x68c54f808f0802)) (q (w 0x1cc66b801b018a 0xbbc3fa80c70a9e 0x3168718128811f 0x1f72285caa71555) (w 0xe94361451385f6 0x30ec0018c6e874b 0x204c3c58517078e 0x221e3c81113ee))) (q (q (w 0x1a291d031025e 0x1efa097c523025e 0x1425a452384fa 0x149653f8a08896b) (w 0x224a298c3a911c5 0x161c5a7453f9422 0x155e1768cd48aa7 0x2d322b3c30303bd)) (q (w 0x145c6e24569887a 0x15fc28b8e388ad7 0x21ac16c89988adb 0x239c46d88531102) (w 0x2104166887085b3 0xee443845739016 0x41409743b990fe 0x1af42fa83b8820b)))) (q (q (q (w 0x138a1dcc87f10b6 0x28140e144e38a0a 0x197460340a5814a 0x18400081788387) (w 0x18663181268003 0xe120bcca1902fd 0x17c453745978c12 0x16a6071895e8b3b)) (q (w 0x15c42ba84ef006d 0xff22d4c5a921ba 0x16c602985af8686 0x336c01b8e531599) (w 0x3e947b084330aea 0x3d4447e45b38ba2 0x16ce2e785b28b6f 0x45822dcca4d2091))) (q (q (w 0x18144f545bb800a 0x193c47845bd91e2 0x68c0ef45d791de 0x2ab20d1c3070a9e) (w 0x23d446481df892e 0x230224bc8b904c2 0x23d22eec8b70afe 0x125e433849716f2)) (q (w 0x15fc2efc4691559 0x23d42de88c911c6 0x14c0df45bd91e2 0x16f62dd85bc837f) (w 0x145c16182731b45 0x458436785bc8bc3 0x178e3ff829e8b7b 0x17965128ff11729)))))) (q (q (q (q (q (w 0x308c2f3c6d311ed 0x17ee18681e88bd7 0x34ea2ffcf7b0529 0xbe41c282b30452) (w 0x7a21c2ccab035e 0x14c525460385f6 0x1f6c0548c1507ae 0x52c282872d0f42)) (q (w 0x4616f80110c02 0x200c14f86cf1eb5 0x2cda008c5050022 0x4443340a98c6a) (w 0x175c3018019070a 0x3d6c24b43d78b7a 0x180445e9161000a 0x1f6224bc5eb10be))) (q (q (w 0x215c27286350bc6 0xf5c429883f109a 0xe140028505092e 0x458436786030032) (w 0xf5e2f585bd0bae 0x5141ae81230919 0x1abc2b0855f1856 0x1f7c4d3878b0dee)) (q (w 0x18d42bf85c10faa 0x52c13082df0a2e 0x218446388d10caa 0xf5c46688b31092) (w 0x180c00c83850d9e 0x142f585d70b7a 0x139c4aa42dfa2c2 0x20b4247848b0fb6)))) (q (q (q (w 0x2b6c31a8daf08a6 0x231c46886550ca6 0x77a1ebc8cd118a 0x185c14f41df8c6a) (w 0x1f643c587ff0abe 0x77c4758a830faa 0x77e28282610c02 0x218c43684691b5d)) (q (w 0xf5c47881c903be 0x2cc53041df8392 0x92c0d783850aaa 0x22cc2ef88c08497) (w 0x77e0e481df117a 0x308c12c9161000a 0x175c2f582df0496 0xb7e8b086cf0b7a))) (q (q (w 0x21ec14f86470bc9 0x1414063812910ca 0x4a64738635118e 0x21ec1a18305050d) (w 0x171214fcff11692 0x219414f882d0fb6 0x4a442680110296 0x231c47588e70a0a)) (q (w 0x308c12c8517116e 0x458416f86cf000a 0x271a094c5eb0bae 0x13944d3884d0296) (w 0xf5e002882d0fb6 0x4fc13f80630145 0x28bc38d8709197a 0x18e04182c90e02))))) (q (q (q (q (w 0xf5c2bf8aad0851 0x1b3c0948005023e 0x28e2f5916105be 0x2134008829f10c9) (w 0x47c1eb80a311ce 0x458416f86cf000a 0x4609485eb0bae 0x226c42b846d09c5)) (q (w 0xc140ef40a391a2 0x7242f286a51f56 0x47c00883d70aaa 0xb7c2de86cf0146) (w 0x4a42f59161000a 0x211c28584e48023 0x47c00888b71116 0xb7c36780050146))) (q (q (w 0x4609485eb22c2 0x5c443e90ff1f75 0x10f406585ed0b96 0x15042f2856100fa) (w 0x1eec4d3878b0a8a 0x15fc54187d70faa 0x22e400888e3000a 0x458400285bd0252)) (q (w 0x4632685d70bd6 0x9f43dd8bc70a81 0x15b422b882904fe 0x231c31a80a3966e) (w 0x175400888cd111a 0x175c8b082df000a 0x458436788f50252 0x23d436791608023)))) (q (q (q (w 0x17a435083ea823f 0xb62094c2bb056a 0x3dcc73a846f00a2 0x175c23587f3114e) (w 0x35341f186a70022 0x308c12c80eb09d2 0x152c01a811f168e 0x13c407590490872)) (q (w 0x5c36685cd0252 0x4432685bd0a26 0x2f427b40518bae 0x440c0e786cb1056) (w 0x7e47ad82ad0fea 0xf5401b84511d1a 0x5c02883cd07a6 0x175c2de864d0a26))) (q (q (w 0x47c1f186a70022 0x308c0738c2311ee 0x210c87e8aac80a3 0x8dc7d940bd912e) (w 0x2132075c0350062 0x10a437c86350146 0x9642ea8129817a 0x175c6118005168e)) (q (w 0x458408f801108b2 0x1cec556413f80a2 0x140a5835311ce 0x9f451b892683bf) (w 0x15b424786f704fe 0x2ab428b8457105e 0x213432a86530c6a 0x2f400281df10a6)))))))) (q (q (q (q (q (q (q (w 0x2ff20fcc261023e 0x1d8c37b806306ba 0x18e414882f0e56 0xe7c51b8b7d0f09) (w 0x1aac1ae8a2f0e12 0x2244426882100c6 0x9842bf85910b1e 0x19345ca86550ca6)) (q (w 0xc441428f5b03f2 0x108c09f851f0fea 0x1a9c00885d70b7a 0x458400283e3023e) (w 0x417c2b6406380a2 0x438c08f88e3027f 0x1403185d70022 0x1a9c7ad805122c2))) (q (q (w 0x9cc2b64051823e 0x146028886680c7 0x1754051c5170145 0x1b4c45b41f988b2) (w 0x1b4c445429f91da 0x1b4c45e42ad913a 0x7e415642c9920a 0x442eb8c23053e)) (q (w 0x7e62dd811f00a2 0x39d2156cc3d0fe9 0x170427c809d1486 0x1f6c20f86fd1c0a) (w 0x211c07b87b10f76 0x144c45a8829105a 0x1b4c14f85dd14ce 0x27612c86a7000a)))) (q (q (q (w 0x10f46108bd90a85 0x16fc27c8e7522e2 0x1eec3ed841f05ea 0x2384414882d15b6) (w 0x27446183570132 0xb2435382ad04b2 0x4408f805103f2 0x47c5c28c230bae)) (q (w 0x266087915e80a3 0x2e1414f80a31115 0x47c22c85d51846 0x14404c86d3000a) (w 0x2762de85d70022 0x2d1c04e90ed0251 0x175461187f504b2 0x264002811f08b2))) (q (q (w 0x16f42eb801100a2 0x210431a8062813b 0x345a07bc853109a 0x21ec1ad82731992) (w 0x2e542bf854b0c6a 0x3dc0ef8579168e 0x28c14f40f7800a 0x175461180f7170a)) (q (w 0xc3c15e800508b2 0x47c028809d060a 0x2f2051c5d70022 0x28c44588910afe) (w 0x1b4c04c809d061e 0x442eb85bd000a 0x1b6a008c051023e 0x47c35380110bd6))))) (q (q (q (q (w 0x20403f89268023 0x20670888a680a3 0x1a04ecedb0671 0x42ec29b40a38262) (w 0x3de0498e1c817b 0x43e0b483f114b1 0x47e18082b71b2a 0xf0408f8e5901ed)) (q (w 0x37b415540f78602 0x30d43438bf4823f 0x1ec453485030822 0x20ec3ed88370f76) (w 0x16fc68c8c908253 0x23d20efca69083e 0x7e67ad81c920c6 0x1ec414fc52911ad))) (q (q (w 0xab60e48225106e 0x265405585d1037d 0x2ae4498a6d0f72 0x3dc659811f1361) (w 0x213c11280ab8156 0x1544712802d11ae 0x1b54180916d0d4a 0x23bc1568aa481ef)) (q (w 0x20d44d38248823f 0xd0c1b58c2d11ea 0x6fe01688f7055e 0x3c6c1fe8169160d) (w 0x47c02981bf07b2 0x181447b802d109e 0x26c055411f81ee 0x23dc46b81f9023e)))) (q (q (q (w 0x181401682250602 0x224a055c6d501ee 0x20dc3dd884f1232 0x47e2e48c2281ef) (w 0x1b6a0dfc55103bd 0x43ac2d440ab8156 0x3eea0fccf610aea 0x45408880d7094a)) (q (w 0x14e42e7843481af 0xab64d38dce8493 0xb260a3807f1c25 0x14e216cc4fd0b7d) (w 0x1efa16fc42d1bd2 0x14843df4311881a 0xd6e0e48aa886af 0x269c1a885c9102d))) (q (q (w 0x6740cf81f6873f 0x10484c87631c8a 0x3e2458c83ab106e 0x1061a8831b1126) (w 0x10475c83131191 0x319c00e87310e9a 0x23bc5938b49189a 0x16444c481770ee2)) (q (w 0x269c1a886bd0d5a 0xb0c41f401d873e 0x106142857310ba 0xd6a00ec01d01cd) (w 0x39e00e89a70d4e 0x740cec74f11c5 0x269c0ce401d934e 0x74479419d800a)))))) (q (q (q (q (q (w 0x3d1c11d821283ef 0x84e1a882750656 0x1c743a983570001 0xb7407f86eb0e0a) (w 0x1d6413a8ae5051a 0x12fc6268b490ee2 0x269c1a886ad1bfe 0x11c0af902281ff)) (q (w 0x1d4c3df817b0426 0x1bac38287370e8a 0x31345a4877104ea 0x37fc1a886ad097e) (w 0x57c3a84047934e 0x11c07a8f470426 0x1ab46268b490ee2 0x7dc07f89a706a2))) (q (q (w 0x11c0de8774808f 0x2f52023c19d050a 0x1c143a982130aba 0x1ab46ff84bf0b0e) (w 0x269c1a88b49189a 0x23ca07ac0470ee2 0x1c743a9800105ba 0x2b9414686eb0e0a)) (q (w 0x147c023858701ea 0x2d2462684bf02ee 0xd4413a8dff0d5a 0x743b88759134e) (w 0x14e41f082e08003 0x1cc66a8d9d123a 0xbf4389401d861e 0x3d62168534808f)))) (q (q (q (w 0x3fe00d86d50345 0x32620afc3811e71 0x5de2a087bb0fae 0x2d2a0bdca9d11e9) (w 0xf4419d8b2b0b9e 0x22bc69788a4833b 0x13c414a41f79146 0x3caa109c2eb1da6)) (q (w 0x3744698423b84fa 0x17f452b428d9b2e 0xefc04588668587 0x14442bd89a285c3) (w 0x2b638480ac861f 0x1cc76184310a71 0x1a4436b432b8a9a 0x140c3d583c686af))) (q (q (w 0xecc32e86510dda 0x1afc06f88a51146 0x20444c782630d86 0xc621adc81b0fb6) (w 0xc666398d0d0bf2 0x23b418a88e11162 0x2654112835b10de 0x20444fb88130f16)) (q (w 0xd6e34b881b0fb6 0x439a18ac315064d 0x285c18a86c31ba2 0x263c1ab835b195e) (w 0x1a5c4098811132a 0xbfc04d83e3044a 0x22c22c832b062b 0xc52193c89305c2))))) (q (q (q (q (w 0x1164193837d1e5a 0xc5644982e10116 0xc9e06f8b1118d5 0x1a5c195cb5f1021) (w 0xd5e47882e111ee 0xd6e1c0837f18bd 0x8040c185cf1f9d 0x431c749437f995e)) (q (w 0xefe1c082ff073f 0xdfc1df8a091145 0xd5c1ad8579129a 0x204c4088995131e) (w 0xc5447b83810d2e 0xc9a1abc2e11126 0xd6e4c788df09fe 0x1a5c4098995073d))) (q (q (w 0x33d4188895486ff 0x263c58788131276 0xc4634b8811065a 0x9f4492818d22b9) (w 0x12ec18880df04fe 0x143c4fb84590a56 0x263c5878813132a 0x382434b8811065a)) (q (w 0x71419d418d86fe 0x1b0c81783950ba2 0xf8c0c6835b1412 0x1f6c408898f1386) (w 0x40ba0c6c6971036 0x9ec45741c584c6 0x7141ad86ad1d26 0xf8c0c6834306d6)))) (q (q (q (w 0x204c4d389c31022 0x63634b881b0fb6 0xd0c1b586ad115d 0xc465c286a8838b) (w 0xce41bfc3950d85 0x71414d88a71ba2 0x1a3413d89a300a6 0x270c1f1835b1d26)) (q (w 0x20444c78813134e 0x71634b881b0fb6 0x6340e28a652229 0xd5c34b8811131e) (w 0x22c17f809b11ee 0x63618a889305c2 0x6340e6837d1e59 0x26ac34b418d862a))) (q (q (w 0x10c429e85790686 0x153450b8f2d12ea 0x1a620e2c07305fe 0x237a0e6c691041e) (w 0x894475886d0632 0x204c3c589950392 0x206c3ed881113ee 0x7240fb86ad062b)) (q (w 0x15120fbc813134e 0xc5462883551792 0x204c4d381c9044a 0x206c3ed881113ee) (w 0x8820fbc31b03ee 0x4f42e04221848a 0xef419c8221080a 0xf8c0fb88a706d6))))))) (q (q (q (q (q (q (w 0x206c3ed80050392 0xbfc04d84590d2e 0x224c0c681c50116 0x6360c686d105c2) (w 0x71615b838b0565 0x429447c85f31199 0x916166886683ef 0x22e2166c2671081)) (q (w 0x1f9441b428b8516 0xea2170c1990d7e 0xc5647288510106 0x15842af8a0903f5) (w 0x7ee3e38829106e 0x6f4782865705c1 0xc6628b887a85c3 0x3cc20784df17ed))) (q (q (w 0x15842af863d0c76 0x72455686a90d5a 0x7ea079c78b134e 0x2aac19341fb8f76) (w 0xecc3dc87d5106a 0x145c6d087bf0e1e 0xc9a1abc27306ab 0x15fc1aa43278fae)) (q (w 0x7ec5e0435584e6 0x4ce28b80830266 0x77a0fdc2671171 0xa842a341df8fb6) (w 0x2b1406b80288543 0x38c19d8cc5093e 0xd040b980d881af 0xcc024813901c6)))) (q (q (q (w 0x41dc06b8c6c8067 0x1260198139026e 0x42ec47b828b1125 0xf2c09a85d11f76) (w 0x33141dd80050066 0xce07180492126 0x14e2024ce99152d 0x1fca057c0b5015e)) (q (w 0x173c01940b58796 0xcc20e857681af 0x38c018917b01c6 0x2e06b80330016) (w 0xda019c181008d 0x17c450640b5816a 0x153429e40d794ca 0x38e5578a8281b3))) (q (q (w 0x2952038c071022d 0x1f5c2fe89ed135e 0x131c44a41398ffa 0x21ea1adc85111ca) (w 0x1be4443857f000a 0xd4c16d426784ce 0x21c216dc8b903f6 0x3e647d342cd859a)) (q (w 0x336066856086a7 0x224a166c2cd10e9 0xe7e471838b85a2 0x2360468eb90031) (w 0xefe1e6876713ad 0xb4a1e3c3031df1 0x66454042d3804e 0x2c2c35c83c687a7))))) (q (q (q (q (w 0x50c0ee43d780e6 0x15ac16441dd8292 0x6c62a581b08593 0x385436486cb09ed) (w 0x3dec22e8e5887c3 0x25dc4fb82a087d7 0x59412142a18d1a 0xc411b416382c6)) (q (w 0x38c45144165806a 0x103653d90068487 0x232214c98f13fd 0x1eec0ef408d8b9a) (w 0x77e414882d0f62 0x355221cc5b10d59 0x37945b5443d8402 0x336c11b445386ba))) (q (q (w 0x79411481e688bb 0xc0c24a856683cb 0x427415b4229802a 0x39dc88f430385ee) (w 0x168c585859b1292 0xe0402586ba88d3 0x11ae1a788ee8097 0x166c62f80dd0b51)) (q (w 0x9c41fa828c88db 0x24d43208bb100ea 0xfd40368a16851b 0x2c2c1008ebb0952) (w 0x1b54236828d1e22 0x3e02036c3810da2 0x4144d8428d9cb2 0xff445383cd13ae)))) (q (q (q (w 0x4ba082c3430696 0x59436643f5820e 0x5a60b481b888db 0x18c2237c5511b99) (w 0x1ac0dc448d894e 0x152c670406b82e2 0x125e2928be2892b 0x2492252c36b050d)) (q (w 0x42254c3a501be 0x42c0ac44bb8b92 0x1c0418f86e88217 0x149c356842101fa) (w 0x26544d3878b084a 0x37c0a0431f8a22 0x322c21488228843 0x23dc2c58475144a))) (q (q (w 0x4cc4454425850a 0x43b42c5838f108e 0xaba099c8f711c6 0xe3e497836b220e) (w 0x21f2214cfe711ed 0x1b0c1ca8429071e 0x23dc28f813301ee 0x261448c40f7a1da)) (q (w 0x229c42788931412 0x23dc87680f706ea 0x6fc7e340f78a3e 0x182c2c58a0921aa) (w 0x20d43ea87b9050a 0x20a43d8851f01ce 0x229c07b88f71a52 0x3dc876842481cf)))))) (q (q (q (q (q (w 0xf8c1ab88928267 0x238c07b858b0266 0x23dc28f80e706ea 0x172428f8a1e81cf) (w 0x1f5421040f791ee 0x265410e8363131e 0xf1423086f50f5a 0x213c020805b0dc6)) (q (w 0x224c13985110b16 0x2f2c5d985c28083 0xd8c41d83b10766 0x1afc4c1863d0c76) (w 0x6641e98a9b153a 0x219c16088ef0cae 0x21f413980410136 0x1a9c2c580ab1126))) (q (q (w 0x23dc28f802d11c6 0x7ba020c0f701ce 0x3cc447b405b8b16 0x229a073c04100b6) (w 0x224c28f83751412 0x162c4648ce711ee 0x2a6418840f78082 0x8cc07c41338022)) (q (w 0x1aa410f88c91126 0x23dc2c586a70d5a 0x22344978fe281f3 0x1f6c2b08a830196) (w 0x3e4411882d0eee 0xc0402d86c3072a 0x3e647b85110b16 0x6b62c581ad1059)))) (q (q (q (w 0x21f45878b510dfd 0x87c32e80431126 0x6b42c586ad0d52 0x23dc02d86bf01be) (w 0x238c073804101f2 0x3c4068404181ee 0x16c10a40e7807a 0x213c624821480b7)) (q (w 0x3c62c5805b21da 0x232c03e8bcf1505 0x1afc1ca86571362 0x269c21c40f78d86) (w 0x162c41b883508c6 0x147c01680410d4e 0x162c07880ab01ee 0x10447b86a70a3e))) (q (q (w 0x23dc08f86be8157 0x43641fe40ab8156 0x1ec44d386ad0686 0x162c0558837106a) (w 0x172409940ab8082 0x21da078c58b11ee 0x20ec3ed8a830252 0x3e6094887c81ef)) (q (w 0x1b0c41d87db1506 0x23dc055858b072a 0x6b62c58128823f 0xcec0dc90ed1a99) (w 0xbd44ec8ea7040a 0x229c61283391656 0x1ab46948a250686 0x2a9405b41bf8b16))))) (q (q (q (q (w 0x1eec4de8ccd1bae 0x6fc41488230f62 0x11640d686bf01be 0x162c43e805b0266) (w 0x89447188f7053a 0x3c408f851f005a 0x1df2020c0410156 0x157c2b0812309c2)) (q (w 0x1ddc36186bf01be 0xf402f405b931e 0x14a42b08a711aee 0x20b43d887770fb6) (w 0x17e28888291046 0xa3a055ca251171 0x456c3da86f71eca 0x1447185110b16))) (q (q (w 0xbec17c887d0082 0x20a43dd8bc0816f 0xad403e8d2f01e3 0x337c45383cd016e) (w 0x238c28886d3050a 0x58a05bc041000a 0x39c24986550732 0x1cc43d187090dc2)) (q (w 0x22e402f8d6b0e2e 0x117c077811b0816 0x2a54294852705b2 0x1f6c41487b11056) (w 0x1584022855f105a 0x162c69788230eee 0x208c38380b70a22 0x238c28886d31a5e)))) (q (q (q (w 0x22e2022c041000a 0x3d9402fc005020a 0x11602280410da6 0x124c32a81f10fd9) (w 0x1cc43d1870901ce 0x46c2138bd70f1a 0x117c541803d0816 0x149c2af856105b2)) (q (w 0x1ec43bb87db0a52 0x2a544148823105a 0xf6288858b1a5e 0x2de2c584d91505) (w 0x4162e08adf109d 0x2f1a08dc6070495 0x1f6c0bb827d1506 0x224c41684570eaa))) (q (q (w 0x172c01c8311170a 0x17242ea85110b16 0x11400288e30b9a 0x77c188411f8082) (w 0x18142a885c90b16 0xb6c427411f823e 0x47c022858b1126 0x21f208fc0410da6)) (q (w 0x162c449884f19ba 0xd8401e4123808a 0x1f543dc805d21f6 0x313487d403d8b16) (w 0x14a43d888291622 0x162c3dc87d5007a 0x102c89d403d8a22 0x149c62680430abe))))))))) (q (q (q (q (q (q (q (q (w 0x26544d3878b055a 0x8ac288858b007a 0xf62c58a2511de 0x337c073827717a5) (w 0x1704208811d0e1e 0x350461a8bc10ac2 0x1eec3bb87db0a52 0x20a4411882d0f62)) (q (w 0x21f4288858b007a 0x1447181230136 0xe7a01ec11f0082 0xc44414805d8f76) (w 0x10400281238b16 0x298c6484163808a 0x22e20bbc5bf09f2 0x364486341ad9a6e))) (q (q (w 0x1224239847909aa 0x38e422b8ae10f62 0x2e14352908f1052 0x154418386450622) (w 0x169c2c58fb502c6 0x1447185110a3e 0x1043698045023e 0x3a520b1c6a7007a)) (q (w 0x34bc0218c3b08f6 0x2c442af856114ce 0x27dc3bb87d51052 0x14a43d689950f62) (w 0x238c288858b0a3e 0x10418d8285000a 0x14c87f8407007a 0x15441838fef100e)))) (q (q (q (w 0x10e01e85d10c2a 0x441c09d80951f01 0x102c23d40958216 0x157c2b087c30076) (w 0x1f6c294852712c6 0x20b43d887bb0eee 0x1ab425688291046 0x14442c583431b22)) (q (w 0x10f2085c51f0636 0x42c5ac8339012a 0x1b4c02288e30086 0x1401e85d10c2a) (w 0x19ac01b83d10a3e 0x25602081630cda 0x143d689f7073d 0x73a0b1c0450082))) (q (q (w 0x18c42608e5b0d46 0x360c01382010462 0x107c14a8d550532 0x58c294852700a6) (w 0x18542e880430216 0x238c288858b0a3e 0x1043698045000a 0x30a021c095007a)) (q (w 0x170403e8053027a 0x15441838bc10a52 0x1ec43dd87db0246 0x162c1888829105a) (w 0x10400288e30a22 0x10e0218045007a 0x162c18282331931 0xf4020800511c6))))) (q (q (q (q (w 0x232204ac0430d4e 0xe6c18f410b8086 0x1f5453d846301e6 0x2dc541835d0fae) (w 0x238c288858b0216 0x147c3538041000a 0x10c08f80951e0a 0xa540298462812b)) (q (w 0x2dc18387d70686 0x254465835b1506 0x14471858b0a3e 0xf4020811f008a) (w 0x162c24180430d4e 0x10c02086d3023e 0x10636980408087 0x229c142908d1171))) (q (q (w 0xf6020803d0086 0x20ba020c0a3067d 0x1ccc068404380ee 0x1ddc4de84a90ac2) (w 0x456c43e4045931e 0x43fc7aa40778f62 0x235a04ac5cd0b96 0x4244b040a3807a)) (q (w 0x14dc29c84cf0b5a 0x263c27940b780c2 0x3ce40d87db1022 0x162085cd4d0679) (w 0x315425c4059a15a 0x2c442df86a90d5a 0x47e3eb8829106e 0x2492091c57f1511)))) (q (q (q (w 0xc9a0b1cc330caa 0x7e20dfc9c301e6 0x1df20e7c59b0b9e 0x206c3ed80f31396) (w 0x14dc2188ff883bf 0x1b0c8ba41ef8a6a 0x20a44118763131e 0x7e601e88f483e3)) (q (w 0x20444de81130dfd 0xfd419c41138d2e 0xd041bd812e843b 0x3f41b242338672) (w 0x92e2fb869281fb 0x8a62a6822921bd 0x326c05642ad8116 0xc7e4d68f7c815b))) (q (q (w 0xd02193c3951929 0x27604e833d87ea 0xd621add1071a61 0x110c49b85490cb2) (w 0x7ba1acc9f7087e 0x41c00340f581ea 0xd862d2846883df 0xa6414a82fd030d)) (q (w 0x3434669436386d6 0x9f413f82a1033e 0x24ec4ad82a90d1a 0x153407a419f93ee) (w 0xce41008b0a84fb 0x1aea150c6bb04ff 0x1a2c2e386330af2 0xfbc5fe8343068e)))))) (q (q (q (q (q (w 0x3db2130c2610296 0x4bc15a42a980e6 0xbb41e6848713ae 0x334424381c6868f) (w 0x2c446348a2e838f 0xadc6f68d94871f 0xe6e32a8cf28733 0x36821d8cb0b01e9)) (q (w 0xece47b887d04e6 0x23ba1e2c40d106d 0x172464988c905e2 0x27a2178c6cf11ee) (w 0xfd647183d38196 0xb7c30185ef0811 0x13e4286854b2082 0xfd486e80b509ee))) (q (q (w 0xd842e9841b083a 0x15e435c85a50b46 0x16d42d58011004a 0x1ffc41a878b0daa) (w 0x1b3c47b8c9d1072 0xae429d40b5809e 0xce215cc4170a6a 0x3ae443540418082)) (q (w 0x22f447c915303ee 0x18cc02081eb0c36 0x106008804f0d76 0xacc17c82fb051d) (w 0x20f437b816f065e 0xae42e980410686 0x20e43ff80b5004a 0x23dc64e88350fde)))) (q (q (q (w 0x3da0f5c6d50d9e 0x9447186bf0af6 0x3de01e88f50022 0x1f6c534841f02ed) (w 0x20dc41d87b10f76 0x5c0bbc57b0d7e 0x11fc76041f78022 0x144c30281f705f2)) (q (w 0x3de00888e301ee 0x4162bd90ed0209 0x20ec3ed8a831192 0x442bd86bf106e) (w 0x7de46b88f711c6 0x23da051c0a311e9 0xe5403e83f583fa 0x457c7608e0707fb))) (q (q (w 0xbe41ba88e3035e 0xe5450d86c28813 0x23ba20ec2f9056a 0x107403e88e3086e) (w 0x1b3c1ba88f72082 0x2ca2210c0a30812 0x3b441588ebb04da 0xbe42aa841d0166)) (q (w 0x23dc36a802522ae 0xdd40fb84210d3a 0x2ce05184090d9e 0x141c24c847116f5) (w 0xde44a48d611652 0x32c08b42b18d76 0x6ec294856100a6 0x1e2c15889351296))))) (q (q (q (q (w 0x55c41b88350f62 0xe541e586c322b2 0x948ab82f9056a 0x235c28888f70daa) (w 0x7dc210869d11c6 0x43b401f86cf06ea 0x412204c0a30166 0x127404841058fb6)) (q (w 0x11dc1588b7b006e 0x2ca44a4894b08e2 0x37d475d833b04da 0xbe447183f5072a) (w 0x1a7436a802522ae 0xdd436781f70842 0x10246a6807d007e 0xfe05180b321da))) (q (q (w 0x2ce1bc8d611651 0x6e20fbc57b11ad 0xdd411982b3040a 0xe540fe4233807e) (w 0x23dc16a823300fa 0x238c2e886cf0d3e 0x8ce2e48375007e 0x1f4c4c784bb0d7d)) (q (w 0xf3489188f684db 0x286c35f42b1872a 0xbec32b84ca85ab 0x81404e82b507eb) (w 0xfc1ba81b9006a 0x10241fa82b28813 0xdd436788f705aa 0x365216ac6d5004a)))) (q (q (q (w 0x23dc0fe807d07ea 0xb541ca83cd0562 0x9401f837511c6 0x195c25942b18daa) (w 0x15ec0bb8c251862 0x1b3c47b801711ae 0x17242e882b108de 0x9401f88e30466)) (q (w 0xfe1ba82250daa 0xdd436780f711ed 0x275407c40f7807e 0x1b3c47b86bf11de) (w 0xdd4471857b01ee 0x235c01f8011004a 0x15fc099403f8146 0x36440ae40f791ee))) (q (q (w 0x57635386da81f3 0xd0c59590311db1 0x173c02d88230d5a 0xa7418d81330a2e) (w 0x27641db83e311ee 0x574471857f05ea 0x23bc2fa886680b7 0x1020bbca5102bb)) (q (w 0xd8436a86bb07b6 0x7ac01f4041807e 0xe545f3887c83d7 0xd0c1bd81eb0682) (w 0x1fbc3ff86f70082 0x327441a8839107a 0x16c47a802511ee 0x174464e41eb8ba2))))))) (q (q (q (q (q (q (w 0xcc409782ba8467 0x174402042b186f6 0x20e43ff88350fde 0xac40f588668083) (w 0x23d447b82330082 0x1b5445c817100b6 0x3dba020c05b11ea 0x20dc2f78a7b05e2)) (q (w 0xbe40e282330c06 0x23d447b80411d72 0x17340b8803f00b6 0x8d41a9826e8083) (w 0x7ae1bc86430402 0x7ac2e980b50571 0x152c0c483b10046 0xfc36a80251d72))) (q (q (w 0x105c05a85348313 0x62417841eb8ba6 0x7ac02d88f50082 0x16c47a803f0082) (w 0xae41bd912883d7 0xfc01285d3016a 0x948ab80b2816b 0x132427b40b38daa)) (q (w 0xdc29d864d0932 0x2447c085310866 0x2cc6ca807d1a9a 0x642da88f71292) (w 0x115434e86a10a9e 0x1040c480b50b9e 0xfc0f5805b11ea 0x3fcc6d2853a8123)))) (q (q (q (w 0x6240488c5f0d76 0x23d402080b50b9e 0x27a2048c03f00b6 0x32c36188350f16) (w 0x80475d833f072a 0x2442bc86b91616 0x238c47b803f016a 0x246020805b11ea)) (q (w 0x3bc5e884af186d 0x1f6c1d485c10b7e 0x20ec3a0855f0ac2 0x238c18d85170d7e) (w 0x2c2c108857911ee 0xfc04885c90022 0x232059c05b11ea 0x153c05e408d818e))) (q (q (w 0x1aec19882b4816b 0x3eec2a58da50d42 0x2f601f85370a76 0x1afc41e86f706e5) (w 0x4447b86d5016a 0x2cc02085cb0b92 0x9401f8091011a 0x3482077c05b11ea)) (q (w 0x1aec19f833b044e 0x1f405e8c6301de 0x4405980b50752 0x10404885c90b96) (w 0x23dc02d88f5004a 0xa3a020c8e3007e 0xd0c5c289c90f06 0x6cc70382fb077e))))) (q (q (q (q (w 0x10447188f50da6 0x5bc19e8b3c80b7 0x3ed409b8ec88123 0x24470382fb0126) (w 0x1a059c041079a 0x2cf45a2810701d2 0x16c05982bb00ce 0x2ce02086cf079a)) (q (w 0xad417d86a1016d 0x1b3c1e686d31362 0x11b205ec041007e 0xd0466287f3161a) (w 0x353420b8ee681df 0x2cc05e80ef2062 0x2ce02083cd007e 0x369c0dc8b73077d))) (q (q (w 0x2dc29d854b0182 0x2d42e48c5700c2 0x173c36783cd0da6 0x174401f80410166) (w 0x2444d840b38166 0x24602083cd1966 0x1a05bc1150725 0x2dc4eb80e90212)) (q (w 0xb4c2e8805b0122 0x104369803f06c2 0x1724105405b8166 0x4bc15d824d0372) (w 0xf3465c89d70212 0x6e42e487f28123 0x26c40978341049a 0x24408a80b71966)))) (q (q (q (w 0x1041e686d305a6 0x104367805b0166 0x246367804080b7 0x2de4059c0f10d59) (w 0x173c81889d70686 0xbe415a807d2256 0x23d402083cd00b6 0x382048c8e30122)) (q (w 0x4bc05ec023020e 0x44ac15a80910fe6 0xf3402d82f922ae 0x16e03280418082) (w 0x1402d8f051d3d 0x3f5c3f940918082 0x15e4620831081c3 0xdc078ccdb01df))) (q (q (w 0x3d8407083950792 0x2c04885cd0b96 0x23d401f800511ee 0x1aa048c041009e) (w 0x1b6c1db8ea706de 0x152c3fa8289004e 0x13c01f80050122 0x23da02dc05b0082)) (q (w 0x13c47a800501e2 0x3bc350853680d7 0xf2401b806b18c6 0x1447b800b072a) (w 0x13c47a82fb007e 0x1ae02d82ef0082 0x3d8420b86a10a71 0x1846a682bb02e2)))))) (q (q (q (q (q (w 0xbd417d82ef00d6 0x104027803f00b6 0x331474590d68123 0xbec03580610122) (w 0x13c02d82ef05ea 0x1b6a02dc041007e 0x16cc2cd85992196 0xfc020800500b6)) (q (w 0x43741a18fcc807f 0x17440e788f50af2 0x8da020c00511ee 0xf7c02085710016) (w 0x141ca803f00d2 0xdbc86740418016 0x42f409685991d16 0x130c29d40418082))) (q (q (w 0x18bc19f8d91098a 0x1864a28d2480b7 0xcfc3188e7f1b21 0x8041978d5480d7) (w 0x4d402d806100d6 0xfc2e88e6b1f76 0x39ac157405b8b9e 0x16e2e7805b06d6)) (q (w 0x42ec43e85e1109d 0x2d2035c8e3072a 0x24604b854f08ca 0x20cc06484730869) (w 0xc342a781e902a2 0x3eec0488029012e 0x16c19f820100d6 0x224c02086d50776)))) (q (q (q (w 0x1ae2e783f1007e 0xfc03083d10cf5 0x742048c5c900d6 0x3eec1698135016e) (w 0x2de01f90bb016a 0x7c42bf80ab0599 0x23d405b88e311ee 0xfc02d8041072a)) (q (w 0x252c31840ab80d6 0x18c205bc24f21ba 0x3fcc49a8c5f065e 0x2dc01b81351f8a) (w 0x1a405590d11616 0x246048806b007e 0x21f2053c0a71171 0x3eec03e88b915aa))) (q (q (w 0x2102055c8f51126 0x29c43a831904ce 0x224c05580532176 0x29e47a857f11ea) (w 0xe5401f80910d9e 0x1ac02d804111c6 0xb343ad8dd88123 0x14ec04f883700a6)) (q (w 0x23dc26180b50d86 0x224c36789490d72 0xcfc0538343007e 0xe5401f80910c5e) (w 0x1ac02d804111c6 0xeca020c5d10b9e 0xfc44983bd055e 0x238c0268331072a))))) (q (q (q (q (w 0x1042e885cf1ec2 0x1054262853a80b7 0xa64129406b894e 0x18cc73f80290462) (w 0x25ac47b806b0c62 0x18447a83311126 0x3d84026800d0262 0x10419a85cf0ba2)) (q (w 0x41b2035c05b007e 0x24629b853b0a96 0x16b424c8e7f0c61 0x2440068f6100d6) (w 0xfc098805b00c2 0xcd42e885cf009a 0x1a4246406b8082 0x1ac36789350b46))) (q (q (w 0x3402d80610122 0x173c2e88f61009a 0xfc02083350262 0x3aec2d680908083) (w 0x2446b480410052 0x1314318405b8082 0x16e048805b09a6 0x16c2e7804d0681)) (q (w 0x460202dc0410ba2 0x1042e8805b0b9e 0x13bc2e78f6880b7 0x2c4a38e8b006e) (w 0x10aa030c2050402 0x1a643e8517071a 0x224c05a85370a96 0xccc6aa806111c6)))) (q (q (q (w 0x173c026805b0402 0x1ae2e885c9007e 0x14e42a5854f00d1 0xa46aa806b099e) (w 0x224c006804d0666 0x173c03088e30402 0x16c01f85d10b92 0x213c139805680d3)) (q (w 0x14c73590bb10fa 0xd0c2e7803f1126 0x23d4034833b0af2 0x1042e882011616) (w 0xd5c43e405780b6 0x10444983e3125e 0x23dc47a803f11c6 0x3eec03e80b280d7))) (q (q (w 0x15e458588f500ae 0x16c03088e30402 0xcec1a185d10b9e 0x7f202bc04100d2) (w 0x23dc01f889320b6 0x1ae2bf806a8123 0x25c09b86cd0122 0x15c05a806900fa)) (q (w 0x184471803f0b9e 0x23d402085d100b6 0x23d403588e28123 0x20c1aa884080d7) (w 0x49c369806a812f 0x1a40488fbb1cd6 0x174402d80610b9e 0x9cc600406b8082)))))))) (q (q (q (q (q (q (w 0x78482c83b9106e 0x35845a088f70d42 0x1ac01286cf0daa 0x814449854b0032) (w 0x1724878806111c6 0x1a419d805b007e 0x17442e78057016a 0x4ec01b406b8082)) (q (w 0x16d40ac803789ee 0x18410286cf0daa 0x369c26480690c5e 0x14dc7c08ff30a6a) (w 0x80403580f508aa 0x15c2e780b500b6 0x24602085d10b92 0x1b4c20085b5006d))) (q (q (w 0x3e0422a809116e6 0x14dc07a8da70992 0x15c0358f7d0a6a 0x172431780690676) (w 0x18410282010b9e 0xde02085d100b6 0x2a2a02bc0970751 0x20da02dc0370082)) (q (w 0x2af4430405d80ba 0x20dc17089cf0f3a 0x1a7435f8315048e 0x19344498e830d42) (w 0x18ac19c803f0b92 0x14ec20f88f70082 0x3d8401b8b4b128a 0x13429b854b0032)))) (q (q (q (w 0x17442e780b500b6 0x1841b1828a80c3 0x14dc2a58435004e 0xfc44980b50a76) (w 0x2d2c4a288f7009a 0xdc2e8805b0b9e 0x1864a485ac809b 0x23dc03085a302f5)) (q (w 0xce402685790686 0x3d845a5862b128a 0x174402d85cf001a 0xde01b864d0082) (w 0x3202020c02510f9 0xfc44988f708ce 0x10401b8375044a 0x15ec45a404d8d9e))) (q (q (w 0x13401b80a280b7 0x1444233887c806f 0x23dc012837511c6 0xf447a803f1126) (w 0x23d436a88b911ae 0x23d436788d7007a 0x1afa026c8d7007a 0xdc008804f00ba)) (q (w 0x31c01f86cf11ee 0x2e14031405d809a 0x17447a803711c6 0x2102030c03f1126) (w 0x20a43dd80611556 0xdc4718b85166e 0xfc449805d11ea 0xdc0ad804d018e))))) (q (q (q (q (w 0x1704282819480bb 0x15c44940618b7e 0x23d400888e3007e 0x129436d4057806e) (w 0x17401283050d7a 0x1f540304063809a 0x1b4c47189c90afe 0x2e140ad806311ee)) (q (w 0x17401289bf11ea 0x1760268037018e 0x211a031caab107d 0x1ee41cf40699556) (w 0x1340628b851392 0x238c47a803f00ba 0x1b6c0128037000a 0xc041434025804a))) (q (q (w 0x96026802506d6 0x23d2035c5cb20dd 0x30fc2fd409181ee 0x318c22e40978a9e) (w 0x25c035853b0142 0x13401b800b0b9a 0x3dc471400b804a 0x20e43ff87610016)) (q (w 0x23dc09986bf0af2 0x23d401b86450022 0x1e4464400b80ba 0x2864005800511c6) (w 0x23d401b801100ba 0x9401f813e8017 0x41ba035c8e311ea 0x5c64182df0af2)))) (q (q (q (w 0x173401380230266 0x1414488f70692 0x2c2a5860500d6 0x174026803711ea) (w 0x145c8a4400b804a 0x20dc47180251126 0x13c00888f70d7e 0x13601f80370016)) (q (w 0x17628b84671171 0x2e00586cf0099 0x238c367805d11ed 0x23d402786d510fa) (w 0xdc01f8893170a 0x242005c00b004a 0x335c1454025806e 0xfc44983e310fa))) (q (q (w 0x269c35583431256 0x8ec380404d906a 0x18642c2848f1b42 0xdd433088d511b6) (w 0x1aac080835d009a 0x1af400580370d52 0xf401f88930742 0x1b02026c835134e)) (q (w 0x1af40058037185e 0xfc44983a1009a 0x13401b8b84809b 0x145c23e8040809b) (w 0x238c1d086c3106a 0xdc02688f5009e 0x40e2020c03f1126 0x17646b804d807a)))))) (q (q (q (w 0x219a035c04111ee 0x213c7ab854b1fde 0x54c16d87e31192 0x23c45c28b791392) (w 0xdc008803f1126 0x238c1f186cf11ea 0x1ac02088f7000a 0x7b2020c00b11de)) (q (w 0x152c0bc406b82d6 0x1b4c005803711ae 0x184203cc8f5007a 0x2c945d740918016) (w 0x213c34188e300f6 0x2445c280250c8a 0x1eec449905d002e 0x20dc03c88390ffe))) (w 0x17bc00888f7193a 0x2c47a80370da6 0x7b807e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229256563482677),(2,2089179),(3,981874339568910491),(4,981891931754954907),(5,16711999675),(6,873801142919995547),(7,1053911040402358328),(8,16712024175),(9,1049465171914481850),(14,76171514087164975011668121),(16,224855228514332),(18,1144052860528844891),(21,3858478138927570456902195939769119543335813141),(22,136904634491092),(23,846781816176880901284088234002),(25,869297544567791779),(27,16712032443),(28,13020446739),(29,22951403539),(30,16711131221),(31,16711639223),(32,16711639105),(33,1715977022419959868),(34,68623971376224419017267878135045783570),(35,869297544567791780),(36,69519433296866425078251576),(37,9335092953770188251305),(38,17114800213),(39,139104932937947),(40,2877989338365145849879),(42,7261360160768113455343310830166034),(43,623997043475725357449214943296),(44,864783497633407033),(45,954868680360681536),(46,17114800340),(47,77078208343773063161028669),(48,1585377032883339356),(49,12618329634723722616872),(50,136904902926505),(51,1148518522038804630),(52,12618437721114779582519),(53,128654538793125),(54,9335110964320407085237),(56,66498779238544706291056793),(59,15532969241565427572818),(60,9298280528766794424488),(61,623997044029244780399987957928),(64,139650460352565),(69,905329640121639065),(70,9187518997331550044329),(71,9187518997331550052505),(73,89620802109591),(74,1040432681140420761),(75,75264340125125785874342041),(76,77078208523943437877567657),(78,65894058083342404176658583),(82,455617247277708161600534552596),(84,208915598762075),(86,945901042652929911204654571550),(87,959374485185831063),(88,574474000815771166138745274504),(92,9408879919618994905257),(93,229253677801527),(94,631420149095897933972839309467),(96,140203504623791),(98,75264155626139508274430105),(99,1121523315103834265),(102,7017941531336794481227091998507042),(103,105561236906039),(105,1925222),(106,9150269673678358126647),(107,69827109412967),(108,8117526769666905809044),(109,25234571385),(111,25636626479),(113,544992735691087928),(114,5132066190059984538305297040875673),(115,1270046982769172501),(116,1148546563276267675),(117,140203236221103),(121,207266465415199),(124,8744716069821694279861),(125,25301958783),(126,22971952030670855738851349),(127,76473745528550686597644441),(129,1053912139914084408),(130,129672827433685861905686613),(133,7010609527555322216599),(134,105565801160859),(135,75262753574511264302162083),(137,21104030033893178147398022843131478044),(140,11437233557518980227103),(141,75264155621645804990029993),(143,15495837047794350686260),(144,23576414872910430543773720),(145,68727597654089),(146,544992184660123679),(148,1724929240522620981),(151,119857237680279),(153,1121524958599553116),(156,1039906206990610815926338592796),(160,12986922184348962881561),(162,96718677547953526690521113),(163,193520153632793),(173,1121524965579645097),(174,15436415081),(175,1139516820879220900),(177,14463787645890925838366),(178,1826991),(179,16644636777),(180,1035923583082487973),(182,105565331071033),(187,1144042963648970790),(191,9372081025208846712936),(197,193519415730205),(198,7416460412427028340857),(201,13208364209916566904867),(205,1612345848115879971),(206,1148547110213738655),(207,1022569908321342620576300343318),(208,105564391546937),(209,9187437920993250844808),(210,1720514711337255094),(212,9187437916045448650905),(214,12886147105),(216,9335174014715727093913),(219,1697926886896345152),(221,14631469149),(223,115466325190254541513687064),(225,572023680109502520),(226,828762947891519640),(227,76472085190970317695426713),(228,138553096568925),(230,206719461302328),(233,1139522868662984858),(234,25703440406),(236,126457259958377),(237,7464798276576306018402145380343836),(238,911157118322150933649003388961),(239,7748813913771348540614177446084654),(241,70124486763725866201800840),(242,8560118007651766681736),(244,1121523864859771033),(247,981888633555632283),(248,14057562998539669405758),(249,9371981919625543622760),(250,1053947876122378273),(251,14227841115),(252,16913473621),(253,105561639542809),(254,69825095778326),(255,71335294173751263377039523),(257,614087780394927324580592025752),(259,1058449279075770522),(260,33551639448860288771932188),(262,1531345375045763092),(263,16644374633),(265,1040434880298000553),(266,25637667046),(268,1657385142991847469),(270,8043636202882311872663),(272,11879669928),(274,14631469139),(276,7859218304490634813593),(277,56630956433481),(278,116556621914203),(279,136904902926528),(281,210022157279359),(284,11806208974138999431207),(286,1144019870952112191),(287,11437481256048577101871),(289,463915846965207072),(290,92362802389017),(292,8670942609274681491604),(293,206716307038281),(298,17114497107),(299,42208039758151441987300254151406428329),(300,14228111443),(304,61151628006644709706878831373133881369),(305,572023677089415223),(306,207273646334012),(309,93700237387201062685048934),(310,194080514302079),(312,959378883769442473),(316,56631023591497),(318,8117526769665295270041),(319,76473229055752567178887355),(323,1040448624528916661),(326,729670011254399125),(327,1441257445150359612),(328,15436079177),(335,1531340427713200148),(336,76473266012291109381177531),(337,572025879535648859),(338,959367338091905177),(340,959370086871015577),(341,64079857656638373778096279),(342,959377233696596121),(353,1657391190708682825),(354,193524247789633),(355,864793393238089820),(356,3992312564936212669138537375832117780481777687),(360,188026689642551),(363,2089050),(364,23623073871),(385,7158160952250988773529),(391,544985588395606036),(392,208922913775708),(393,8523669577),(396,119858847703092),(398,11806208971939439157275),(399,8117540287063461896354),(401,869297544567824553),(403,210019539738731),(405,25301082219),(406,227057674657871),(411,1144052857239994471),(419,77077064627628293817278617),(422,918837140468826260),(423,8523817063),(428,15238622950732205727799),(429,76472380352385195277770904),(433,7121285485099551572116),(434,22971952030670855738851356),(436,37479504587904174864564252),(442,136903896236219),(447,25637150847),(449,12886278193),(450,75264192600697946678567048),(453,188028703408219),(455,15497012612093878566944),(456,1135019818925662394),(460,569516497928940579173858214038),(461,13577290085840837943343),(463,188031119573144),(466,210015244263455),(467,571992890763714585),(468,69826371084310),(470,1720444883556589615),(471,210015244214303),(474,3394583760614417907737),(482,210563859537993),(483,6936791018366443921556),(487,12988039102348070109261),(489,190225914232923),(491,9335047913924818444441),(492,824258248618221716),(496,9408776337378327912631),(498,15495837039548818915393),(501,41376886850432118198625917501690798229),(503,544971293200818201),(505,69520319015327381882658918),(507,5111707026057502199687313281761336),(509,8744747601617900372123),(510,139650795757659),(511,16980582526),(513,15906177189),(518,231454580465737),(520,22951796803),(521,7527113854721228750996),(524,12987543765767183712321),(529,864791195288797241),(541,1711473424000327772),(546,8523323609692205654185),(550,206720401080441),(551,1144042958414012440),(553,96718677800160054162595872),(557,102762089251004096147169351),(565,15436079225),(576,8486484175186815582292),(584,4685968430817773838377),(586,1121513418694000809),(587,571989592027619350),(589,1720501514379149439),(592,8120770592),(596,1765621069173604417),(600,7822257256844736741401),(602,2089043),(603,981890284366774424),(608,1712331),(616,569519822696309952988145057944),(622,13577375652582879780909),(627,1585317102318264351),(629,89464347867006408832876569),(634,210015244263471),(637,7017939052736485233372188291481618),(639,227057674412063),(640,1121522765750771865),(641,23623016525),(649,1121523314298642585),(650,58035154640958701456261140),(654,229254281846834),(657,229253677768739),(671,206720400826433),(681,1711436583984865309),(683,959370087005331609),(692,22952861787),(693,188022595510297),(715,69822882502625414641688712),(718,66527366365257),(727,1121496924677111869),(731,1144052859253260399),(732,9187518997331550052520),(747,15705358447),(748,1612349146718330947),(755,16711688318),(765,1121523864859844761),(767,7859186777094421389474),(784,1139511323186798761),(799,7464199112387406844042631729889308),(802,16913375466),(831,792358097817801353149326803000),(867,76473302901279506403074196),(883,216059135492124),(884,218257487577106),(885,220457182003228),(889,3481897),(891,3547457),(894,186923151433748),(895,2878034374362090684444),(896,217708402933788),(900,213860246470686),(902,217708537167902),(903,28253503538),(905,869297544769216676),(913,153387106943006),(914,23576045938027306682605586),(915,3350807),(921,3219739),(927,3318049),(929,3252517),(933,1711436584052072507),(940,3416373),(943,139102986403949),(945,3449143),(948,3547447),(952,3416379),(954,139650057699387),(956,174277693636636),(958,23576414949485369715179550),(960,571992890763812889),(965,3416411),(970,3252551),(978,3219787),(984,3449173),(987,12618527811805132292154),(989,3449175),(991,27985068082),(997,1693459025222631545),(1005,3514721),(1011,3481959),(1015,3416427),(1017,8633932013241286017178),(1018,1121523315104096440),(1023,3481969),(1027,828761848514101396),(1030,544996034964021289),(1035,208922913775676),(1042,207266331328572),(1159,16644882537),(1164,188022193053721),(1166,1121516718034165913),(1167,206716307038264),(1170,215509513912350),(1174,1720475121737383995),(1175,869299194237984922),(1178,139104127639708),(1179,1860047126223708230),(1181,3383607),(1196,93695551328666912121307177),(1205,140201558532283),(1210,112163139592373),(1213,1121496924677259414),(1215,188023401308239),(1216,179775386009630),(1219,869299193969549462),(1220,208915598630972),(1222,3088753),(1223,3383679),(1224,25301082222),(1226,3416405),(1230,824258248953872534),(1233,4464526443738177142804),(1234,1148524020402397338),(1235,3416445),(1240,1121500773102297238),(1241,1531270607113986073),(1243,1139515171880214682),(1245,25636626511),(1246,227057674633295),(1247,1121513418693976233),(1249,3449209),(1250,1040435979809480854),(1252,229256563884123),(1254,1720568580225490976),(1260,869297544769233046),(1262,1148524020133961878),(1265,1121523865061089461),(1266,1720503713402372223),(1268,190221686366234),(1270,23622918176),(1275,3383639),(1277,69825901248585),(1280,210564866211900),(1284,210015244214327),(1291,1139516820946329748),(1293,210571913494728),(1296,32342123319906909152313362),(1299,1697907642758479892),(1300,188023401234505),(1302,206716306628633),(1318,127007888679061),(1325,11437274092115052650518),(1326,1040448624260456616),(1330,25636626539),(1332,186923151433796),(1333,13577299093589848498217),(1336,193520221036569),(1339,69824491774007),(1341,3449191),(1343,3137847),(1344,4685765759488022167590),(1345,23623073865),(1346,13208364209916567019561),(1347,93090424309049696622772249),(1355,4612231013362907709496),(1362,25636626535),(1365,188022595706905),(1368,544992735691022361),(1373,4464580490782197825604),(1377,69827109437544),(1380,58830784970825),(1393,1148520721598955670),(1399,102266796671027),(1406,11437445232199628939305),(1412,1585455090826338336),(1413,139103053717676),(1415,210015244181535),(1418,1720480623255535743),(1419,100064081625147),(1421,1040435979876753577),(1427,17046560871),(1429,1058450378654703779),(1432,855786745685713044),(1435,208915598770267),(1446,22951977030),(1448,208915598319645),(1449,193524851769424),(1451,1058450378654703789),(1456,69827109437496),(1461,563016481123041336),(1474,15704498285),(1487,1720503712999719039),(1492,111229809516710255802687512),(1494,819747501359702073),(1496,959372835851509917),(1504,22951976982),(1507,3763473600595984924690),(1509,22971951954095916701679640),(1512,1270046982970499095),(1515,2804229396314603143186),(1519,130307833028780),(1520,572015983461023794),(1521,11437553315291949621270),(1525,4685765762786892619801),(1528,1541641414099589639752234892959762),(1530,25703391282),(1538,193520154026057),(1540,109962438058089),(1543,128657827389637),(1545,13624737989),(1549,756688303973269527),(1551,22951927830),(1553,15704514671),(1555,4464526443736432287763),(1558,1720501513976463487),(1560,1035926878865449012),(1561,188023938105423),(1565,22951452691),(1569,1765480880367058974),(1570,1765621069173342238),(1571,12618824985600273399832),(1574,208915598319661),(1575,12988048109547727036437),(1576,208915598368813),(1579,9187537021075908370600),(1581,208915598368797),(1583,1139539913106489500),(1584,7822284278442500808763),(1586,25502392397),(1588,23622950944),(1593,1558295504352665629),(1595,23622918173),(1596,64078676821777090490097717),(1597,7084387493899106459752),(1598,92367097372725),(1601,8560262139884420497544),(1609,15436079215),(1610,210015244607550),(1611,210015244238895),(1612,23623958620),(1613,210015244214319),(1614,210022426263679),(1618,1558296054712672282),(1625,1121500773102297254),(1626,229253677752355),(1628,1148521271623344298),(1638,1531273906789720089),(1639,369330907532156953),(1640,139101912670389),(1642,959370087072440473),(1658,115463853326510728799469615),(1662,1711554783766814749),(1664,4464494904794943995929),(1665,869299194237984938),(1666,1139516821349032106),(1671,89464347849000257130405926),(1679,1396151622304178207),(1686,1531292598890307604),(1687,1711436583985127484),(1688,1139513522209980564),(1693,105565935509676),(1697,7707630123939681408462028938928172),(1699,28254068821),(1701,188023401308233),(1703,1040437629345521833),(1717,2878034384807786692636),(1719,767592343199653063989620260905),(1731,1121523315305259177),(1733,945889565199456730109268525122),(1734,38085258972482823352860702),(1736,112162871140533),(1738,8486331036854419472534),(1739,1139515171880214698),(1740,15436726471),(1743,27717001295),(1746,15906439365),(1747,13691846853),(1756,792352354387397244354023620664),(1757,25233924169),(1761,1040437629546848425),(1763,563016478237327405),(1764,210015244181551),(1768,11476992165),(1770,188021991792671),(1771,1720563082667376671),(1777,94569275646117),(1778,11806407135271382786080),(1782,7822248249101296885912),(1786,855785096552456355),(1787,959370086870974617),(1789,1139540462862295221),(1794,193520154091600),(1798,1148524020133961894),(1802,140201558532279),(1806,7158165462447820128407),(1824,1139516820879220884),(1829,105565196853305),(1836,107212988154007),(1854,9298154414233064259749),(1859,1693419987324641305),(1866,32946032777861764011687964),(1871,1144042963649233000),(1874,129206911934613),(1878,846777897163497635),(1881,1148544911525994665),(1882,8633941001195530043449),(1883,864791194214801465),(1884,1121513418693992617),(1885,1139539911093215405),(1887,25637666878),(1888,1040432681274646678),(1890,869297544701878422),(1892,1148548761762881719),(1897,1040432131384615062),(1898,1040435979809628329),(1899,208919893876827),(1911,1693479915003781176),(1921,102815747006615),(1922,126457260343401),(1929,69827109388350),(1930,105565600006207),(1931,1117009262800502852),(1933,7121267470700773654676),(1940,128658296529007),(1942,959372836119945369),(1943,13872771297529086025832),(1948,869298094457921700),(1952,130874042257554358644932668),(1958,139650460450984),(1959,1878139598783643834),(1965,16913350765),(1968,986394983572717723),(1976,9150575969589370847413),(1980,13208922725546104193088),(1981,959373385405841557),(1983,100067638714425),(1997,100065759666233),(2004,1891617409095147612),(2010,131407344877727),(2011,869298094457921684),(2012,614076294640320205283031974036),(2013,873787398487720084),(2018,129202952257684),(2029,14094366441083625750655),(2038,122608030015637),(2045,846777347407716521),(2063,96721887853441084459483196),(2074,1720501514378666043),(2076,17114800252),(2082,828761848514125972),(2085,1035932929870848162),(2087,227066198704358),(2090,1053958869426716765),(2094,959372836052836505),(2095,12215287859),(2096,1612415117818658854),(2106,1121517267789979801),(2109,563016480854868028),(2110,767592344971126034494074978376),(2113,8670929088029365018788),(2122,918840439406518426),(2126,873798943896707223),(2142,113262651236539),(2154,116560447037494),(2157,227054654545973),(2158,103366643802266),(2159,990909029500231833),(2161,1121523314298626201),(2166,136902687924377),(2175,873797844385079445),(2179,116558635663509),(2181,1711473424000327788),(2198,193519750979609),(2200,93699573304412208104112187),(2201,12618608874397388030034),(2202,12987561780168377958506),(2203,7822284278447064383545),(2207,1400725049712230527),(2215,1612415123859095720),(2217,13577299093589781389353),(2224,17047568495),(2229,1720503713938792520)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdd446d80a911a9 0x1a92048c03d006e 0x244180807900f6 0x23dc64e8835134e) (w 0x23d401b800b0da6 0x9403288e280f3 0x1b4c01b887d00f2 0x9602088b90daa)) (q (w 0x5fa03cc0411171 0x1b4c35284950bde 0xdc35388b90616 0x23da03dc0410016) (w 0x9413986cf17c2 0x22ec45e803f1126 0x10436a85170016 0x27e01b804f11c6))) (q (q (w 0x2b2203dc07b11ea 0x22f445d88b30a2e 0x13c47186d50143 0x152c020800b006e) (w 0x19402b40a380f6 0x28c45c86d311ee 0x10401b807b0a9e 0x7e202bc025050a)) (q (w 0x15c03dc8d70daa 0x23da020c0411172 0xdc03c86d30266 0x1ba202bc09f11ea) (w 0x20c38082a70322 0xb0428d8519109e 0x1914433870f012e 0x10401f889304e6)))) (q (q (q (w 0x313404888370ec6 0x327441a89a7004a 0x2c03c86d311ee 0x238c04f88f5006e) (w 0x15c2bc858f0afe 0x20d44d3802516a2 0xdc00588f7193a 0x27c47a80790da6)) (q (w 0x35bc60d8be28017 0x2c453889304f6 0xde0d880fe804b 0x181c04c80190709) (w 0x201c1f58d94807f 0x108c52d88b88083 0x1da400588a71126 0x16e44718bc10f82))) (q (q (w 0x1b3c05488f480af 0x4489a86bf11ee 0x1f5c41b8057137e 0x2f043dc87bb134e) (w 0x2c25b405791c6 0x1e476985b880f3 0x31202bc05700fa 0x172402b808f018e)) (q (w 0x1e62e4822e80af 0x2464427405780ae 0x2462e4804e811f 0x4ac05f85cb21fd) (w 0x6cc0da83dd0036 0x1f44bd89b11da6 0x1e447180110752 0x23dc87183070016))))) (q (q (q (q (w 0x23dc58b86cf0b92 0x89400588a70d9e 0xa3a04bc05700f2 0x1bf4029839f0b5e) (w 0x1f7c3d887bb0dee 0x235c2bd80610fae 0x1e447185551b0e 0xffa04fc057012e)) (q (w 0x22e44278a7104da 0x1e4471857b012e 0x95c1d388628147 0x224c17786cf11ee) (w 0x28c42588b5199e 0x89400588a7013e 0x25e02b809700f2 0x1b6c80f803f2261))) (q (q (w 0x1bdc54188c521c6 0x20b441787630fb6 0x22d41a5874b1052 0x25c47a81c9007a) (w 0x2c453805700f2 0x229c63083f6807f 0x15e47a803d0016 0x22d4462849110c5)) (q (w 0x1e42bd806080f3 0x229c35f883b0fb6 0x30a03cc8e30016 0x1f4029813d0aa2) (w 0x7f437e85c120fa 0x1f6c46b857b1506 0x20ec47187b10ec6 0xdc361802d106e)))) (q (q (q (w 0x8f401f88f7060e 0xfc62b86db0016 0x2c50d849a806f 0xfc87681a911ee) (w 0x27e1eb9074812f 0x27c46b857b1931 0x2c5441d87db0db6 0x140487688e3012e)) (q (w 0x2c47b803f006e 0x14f202ec05d006f 0x11cc66a82971cfa 0xc1c0f481a30016) (w 0x92204bc0730a9e 0x6c0eb829b0722 0x153c03986cf012e 0xdc02e81a303d2))) (q (q (w 0x18201bc00b060e 0x10ec416805d8fb6 0x238c2bf800b006e 0x92030c8f5000a) (w 0x29fc01240a3a27e 0x8f421180a2804b 0x1b6a051c8f70016 0x15fc13c406180c2)) (q (w 0x195c1e2849a814f 0x2c47b88c90153 0x2ae01f80610d9e 0x1f6c05584191175) (w 0xdc01f849b1076 0x2c03086cf11ee 0x26fc01f8c5680c3 0x2bf442340ab80c2)))))) (q (q (q (q (q (w 0x1eec13580631556 0x224c00588a70ec6 0x14471857f1f52 0x18e00588f50146) (w 0x23dc11e80250d85 0x108c01f800b0d9e 0x18c01b8061137e 0xfc0308037137e)) (q (w 0x29c442540258156 0x22d43a5882d0fb6 0x18601e800b114e 0xa7a031c8f50392) (w 0x4c47e280530376 0x26744d881ab07ba 0x20dc3d881d500fa 0x315c36788f70936))) (q (q (w 0x238c01b8063044a 0x2c01f8025005a 0x15c01e913680c7 0x29dc47b405791ea) (w 0x2c45388930d9e 0xdc03180570a22 0xfc012802d11c6 0x2a12012c02511ae)) (q (w 0x1d943f3801102ba 0x9ec012803f12b2 0x108c00588a71126 0xde433800b1e2a) (w 0x26fc42582250961 0xde2ad800b006e 0x10202bc9bf11ad 0x25ec65981350126)))) (q (q (q (w 0x20dc53d85db031e 0xfc00588f70936 0x18e012801105de 0x15fc02f80430d5d) (w 0x18c36788f51eb6 0x235c2a589e30bde 0xde012803700ae 0x23da021c025045d)) (q (w 0x1c3c41b86cf125a 0x2c453889304f6 0xf447a80110a22 0x9402188e3006e) (w 0x20dc082883a80af 0x2c36788f70936 0xf447a88e3007e 0xaac6f681c480bf))) (q (q (w 0x15c177805f0732 0x10c47180370a3e 0xde01f88ef007e 0xdc367807911ed) (w 0x10e0128011009e 0xdc01f8f0500c5 0x23dc1f986cf0086 0x10e01f800b0d9e)) (q (w 0x1b3c021803f0145 0x9401b8e9e8087 0xfc01b8f05007e 0x15fc00582c6809f) (w 0x23d4027800511c6 0x29c45d440438086 0x3d6c4e487d50ff6 0x28436788f50afe))))) (q (q (q (q (w 0x9401f800511c6 0x352c20c404f806e 0x3de403288e31192 0x20dc53d87bb006e) (w 0x10c7ed883b0fb6 0xfc027800b11ee 0x27c00e4037804a 0xdc0d1854f0036)) (q (w 0x23bc11584808037 0xfc00d802d11c6 0xb447181f71192 0x25ea00dc03f0036) (w 0x32740c788371a8e 0x23dc53b889302ee 0xf428888f50d9e 0x229c01688e311ae))) (q (q (w 0x6c87680250016 0x25a00ec037007e 0xdc00d801d0362 0x2c45387750037) (w 0x9600d887c803b 0x145c01282750e1d 0x2c453874b1052 0x238c36788f50afe)) (q (w 0xde45c801d000a 0x23bc01fc01b0119 0x1e044594043806e 0x229c47b80a91092) (w 0xdc01f8eb90016 0x6b4121404f8086 0x238c46485170a0a 0xdc75c804f000a)))) (q (q (q (w 0x1f5464c404f8086 0x1b3c47a857f0002 0x2c453800511c6 0x232202bc0371d72) (w 0x40d441b87bb1a96 0x23dc36d80e511c6 0x3ae400d804f00ae 0x229c0218037007e)) (q (w 0xe745f5404f8016 0x238c053903880af 0x10341f2405f800a 0x141402f88f71862) (w 0x13c43a88770be6 0xdc75c803f0086 0xed4423403f8036 0x2c453802504ea))) (q (q (w 0x10e01f855b044a 0x10c1ce8bf50d85 0x9413a86cf11ee 0x18447a800b114e) (w 0x3d02021c513007e 0x170447b87df0132 0x212c1a2814b00ae 0x2c4538043116a)) (q (w 0xfc2898605004a 0xd1402b83fe8087 0x15ec0e4805b1096 0x9401f85130086) (w 0x10e2ad800b114e 0x23d2027cc791169 0x23dc027803d0122 0x144c02188e3000a))))))) (q (q (q (q (q (q (w 0x9401f800b114e 0x13408d801c8087 0xfc46b803f0086 0x15ec0949034803b) (w 0x229c01283ff0456 0x7401688e30016 0x23bc01e88f5007e 0x7601f88d7003a)) (q (w 0x232401786570819 0xca411c816121da 0x2143dd87710dee 0x20dc41a883d010e) (w 0x282424b8a81109e 0x6f400d8aef03f6 0x229c1a28397006e 0x224c01282bf0016))) (q (q (w 0x262481c402d803a 0xd1400288e31052 0x23dc0058025114e 0x2bbc3874025805a) (w 0x1447185170036 0x74012802d11ee 0x1254464401b8016 0x6e00d88b8803b)) (q (w 0x7600d830b0039 0x213c0418245092d 0x1b4c00588a711ee 0x7600e801b1126) (w 0x24741a1898911c5 0x2c3058f4d1e5a 0x17ec36a88f50da6 0x20d44d388c90036)))) (q (q (q (w 0x1b4c47b83ab0d86 0x2c4538893003a 0x15fc066401d8036 0x64c00588a70a2e) (w 0x29ec3c588ef0bb2 0x20dc41a863d0c76 0x23d464986bf0546 0x134408781c4804b)) (q (w 0x2474009804102ca 0x1fd436987750d4a 0xbd400588a7092a 0x219a009c01b0a96) (w 0x17bc00988e3004a 0x1b5436986a511ee 0x232424a854b0fea 0x4e00d801d05ea))) (q (q (w 0x4c00ec07b0035 0x96369801a8027 0x21fc00087d51505 0x15fc009800b114e) (w 0x23d4009831311c6 0x6c2f3801b0daa 0x23dc1488012805b 0x202016c02d000a)) (q (w 0x6c005887d0da6 0x56c1a88318805f 0x172440b88350f7e 0x23d41d581f10d86) (w 0x1b5447b889315de 0xbc06386d3011a 0xb400d800b114e 0x29942e488da805f))))) (q (q (q (q (w 0xf443c8001106a 0xb400588a711ea 0x1b5401288f7005e 0x1dc3eb400b8036) (w 0x4a016c57b1506 0x9601288f713f6 0x12d447b83130025 0x1724009c8ef004a)) (q (w 0xc040328a5c804b 0x4c00e801b0016 0xa8c47b400b804a 0x1b5436988f51eb6) (w 0x4400588e30036 0x4636f800b804a 0x3c0c19c81ef0681 0x82c011812e8027))) (q (q (w 0x2c479401b8fe6 0x8e4e48812803b 0x3d6c00e81cd11ea 0xad415e800511c6) (w 0x2f40044025879a 0x69c3f980e90ba6 0x1415d8025035e 0x6c10e4025879a)) (q (w 0x5cc009401b8fe6 0x141e680250036 0x9440b28ec88027 0x1401a83cd013a) (w 0x41c004401b8026 0x6d419c83410ba6 0x6c15d8067049a 0xf3400280130062)))) (q (q (q (w 0x6e59b88f48027 0x3adc44c80d5117d 0x33c00e40258016 0x2c487402f9126) (w 0xde005860e806b 0x156201ec00b0c19 0x2c483403f8016 0x10e00586d68083)) (q (w 0x1b72026c00b1201 0x2c18b404f8016 0x16e0058f1680af 0x83a02fc00b1ee1) (w 0x2c10140618016 0x196005816680c7 0x23f2005c00b1f71 0x2c6a020c041069e))) (q (q (w 0x6bc2cb81e51a76 0x198c332872280cf 0x20444fb8937188e 0x1de2fb824b0886) (w 0x19e00a860900cd 0x72026ceb50099 0xbac0f140799efe 0x20617681c680f7)) (q (w 0x38a013c0270825 0x141a340878bfa 0x23663d801c800b 0xb2048c31b1859) (w 0x160c015402d8a22 0x24e24f88e28057 0x238a04bc4a311c5 0x166c47140998b3e)))))) (q (q (q (q (q (w 0x27e06e88e2813b 0x238a050c5a111c5 0x3d8447140a38b32 0x2a62b888e2814f) (w 0x238a055c56f11c5 0x156c25540b38aea 0x262ad8008816b 0x36e2003c55b000d)) (q (w 0x442b404d809a 0x2fc205bc2dd114e 0x16046b5403b8076 0x30e28b859c817b) (w 0x1a3430e83250ac5 0x19fa062c7ef0f16 0x76c31f8d8d0482 0x1ffc35e8b4d0882))) (q (q (w 0x1bdc40889f71032 0x62c16b8c05103a 0x50c04385790a0a 0x1a6c40d87db13da) (w 0x8240ee40878bfa 0x31e31c86370292 0xb0a05ec57d0179 0x14140c581390ca6)) (q (w 0x22461d85608193 0x145c22587970e4e 0x17247ad408989b6 0x42747608094819b) (w 0x33e2e685cb05da 0x104442381430111 0x2d3454185c11c0a 0x201c1768c4f1782)))) (q (q (q (w 0xa7402d852900a6 0x27dc409878b132a 0x1a4c40d87db1022 0x1b442bd88d700c2) (w 0x235c35e825905ae 0x16e76a85d50b9a 0xa3c2c0826106d1 0x158445c884f10ce)) (q (w 0x18435386390c6e 0x9840a3836881ab 0x214c0268c691bca 0x3540fa886b117a) (w 0x2f0403e8fbb0196 0x1ffc409878b0d4e 0x1f6c40889f71032 0x1a6c40d881d0dee))) (q (q (w 0x293415e851700c2 0xb5c2e580cf14ba 0x172402d86d11daa 0x742e680cd10fa) (w 0x17140a180c6809b 0xfbc067884e80b7 0xf0c1ca88b910ce 0x33643e804d003a)) (q (w 0x1eec3ff87d700b5 0x22e42828bc10f7a 0x3b4c03288c900fa 0x135c16b80cd0172) (w 0x21f402683c31c2a 0x4182026c5c911e2 0x1f415b818f0bae 0x20443f389f71782))))) (q (q (q (q (w 0x1a4c01a82d71032 0x16e00e803505da 0x22e400e8e87109d 0x18dc22482c8819b) (w 0x23bc42785d90c72 0x2f0401a85d711e2 0x1f9c4fb87db169a 0x33440c88111036)) (q (w 0xd47ad86d100b6 0x16e026887d05ae 0xadc05f81cb02d1 0x1514029807d07b2) (w 0x20444ca89f70dfa 0x2ca066c2ed1026 0x3742055c0ab1fda 0x441c14a829905d6))) (q (q (w 0x33e1bb8d97136e 0x35619f90dd00d5 0x1e004800721fd 0x260206ed10701a9) (w 0x37c6eb8d8b1866 0x482070c5170d7e 0x307c08e8bcb09ba 0x20443ff89f71b3e)) (q (w 0x141463b84a11032 0x38e2818dbb0bfa 0x6fa072c09f0165 0x3a6408898f0afe) (w 0xb0a077c09f0151 0x289a078cdbb131a 0x3d628886930af6 0x3de6e48b0f1889)))) (q (q (q (w 0xd9a07fc65f1885 0x4162c685890ef2 0x4262e780a7067d 0x43e2e885cf0bfd) (w 0x2d208acead1ef5 0x42f40e940b5898a 0x190404f80e509de 0x27e04e86bb18be)) (q (w 0xf1a08dc0651e25 0x69c0e24127870e 0xa40c280588253 0x155c14a829300ea) (w 0x7401782bd19a2 0x22e4171884e8257 0x1cc15e9044825b 0x362097c02f054a))) (q (q (w 0x72c18140d98862 0x42747dd810d017e 0x4bc0c0853b085e 0xaf415280730aae) (w 0xbe09585a3005e 0x168c01f8129063d 0x74017812c821b 0x3ed409b86cc805f)) (q (w 0x2ca095c2b51cb2 0x10b401f412f8126 0x60400683fb0a76 0x1d402b8117069a) (w 0x190c32080f902ae 0xddc6fd819d18be 0x3e62e7908280af 0x325208bc07301b1)))))))) (q (q (q (q (q (q (q (w 0x263c4f241318742 0x4ce032869b1022 0x4d635d8da500bd 0x2a099c13311ed) (w 0x4ca005c299030a 0x2a099c01d005e 0x1702005c2990306 0x1a6c40d87db035a)) (q (w 0xbc0998ffb1812 0x4d45858579003a 0x4de1e980268267 0x263c09b823d1d7d) (w 0x1a6c40988110f16 0x1cc2ab81271812 0x15e400e802f0266 0x4ce09a8b0b013a))) (q (q (w 0xbc34d805d1035 0x4d40328579003a 0x2d42b484f680bb 0xf4436486cb0012) (w 0x9e0138b3112d6 0x2bc05ac3d31f75 0x41f2057cda70b96 0x2bc66a41379506)) (q (w 0x9c09b85cd00e6 0x1e2c49d89f70fb6 0x1a6c40988111036 0x2742bc801d005e) (w 0x168c28680650b4a 0x1cc58581270aae 0x9e09a813300ba 0x453a057c00b1615)))) (q (q (q (w 0x1f9c03981270aae 0xbc032869b1032 0x17401385c9003a 0xda013c1351616) (w 0x3fec00b8c83149a 0x2cc60780a880bb 0x14c01a85148153 0x49e00e802f149a)) (q (w 0x106c09584cd07c1 0x188408a864917be 0x4ae35d8a4d05d6 0x219c2eb915311dd) (w 0x1ffc09581339172 0x293401a869b1032 0x18cc00e802f024e 0x49a095c04f0d76))) (q (q (w 0x168c299852f00ba 0x176013812b1616 0x14ec218800b0c91 0x17401380af0d76) (w 0xa6420186ba815f 0x2bc02e829505d6 0x213c55888b8824f 0xbac03081270af2)) (q (w 0x7402e80af052a 0x45c36386ba80bb 0x64451040af80e6 0x27a40e0831d0abe) (w 0x1e2c37986f70a2e 0x23c444988670706 0x204c40c881d1172 0x10b401c80610d36))))) (q (q (q (q (w 0x2c2c10881830a72 0x37dc0ba80af0af2 0x1cc2ab854d055a 0xbc02782d700ba) (w 0x67a02ec027003a 0x3c5447788110106 0x172401a869b109e 0x7401780571126)) (q (w 0x229a02bc04f00ba 0x213c45c886704c2 0x20743ff87db0dee 0x1a6c65c88191036) (w 0xa5417580611ba2 0x1d402780570532 0x17400e802f18be 0x2c752805c80af))) (q (q (w 0x18c2005c0571616 0x142426080758cd6 0x366427680748107 0x18c296848480eb) (w 0x3e4111808300ea 0x172400b804f006e 0x168c35a800b1ff6 0x17401380571616)) (q (w 0x5e01390df0017 0x27dc5e0807d0169 0x1a6c40988110f16 0x14e4216806105ae) (w 0x5c2bc8b0b0306 0x153414c82a9009e 0xbc013800b00e6 0x6b41f4400b803a)))) (q (q (q (w 0x9e034888a802f 0x5e40e86f7002d 0x204400b89f7004d 0xbc78a82d70f96) (w 0x2c1bb8343003a 0xbac0864027809e 0x1a6c40e86f7051e 0xd0c00e802f00ca)) (q (w 0xde005802719a2 0x2c1a1802f002d 0x18405c8034802f 0x170458480bc80af) (w 0xd0c1f685171baa 0x1bdc3ed881113ee 0x1a6c00b881b103a 0xb5c013803700ae))) (q (q (w 0xbc00e800b009e 0x32200bc8b9035a 0x23244788441018e 0xb5c2568b4d0286) (w 0x27dc40c87ff1386 0xfa440d87db1022 0x19434d881d0dee 0x21a013cf15022e)) (q (w 0xde44488a106b2 0x97c37f84411191 0x5240a18b4d04ba 0x20444fb82d7095a) (w 0x207437b83e907ce 0x45c02780650d36 0x7466885a3002e 0x176017800b0686)))))) (q (q (q (q (q (w 0xe5c4468d4b010d 0x1744fb82d7006e 0xddc1a180270c2a 0x1a6c40c87e71022) (w 0x5c08b804f00ca 0xbc0058cd10b46 0x8fc10c4027803a 0x46422081211796)) (q (w 0x141463989ed04f6 0x22cc4458517169a 0x12b41bb8027113e 0x204c3c582d70136) (w 0x27dc49d88190ffe 0x1a6c40d87db1022 0x5c08b804f00ca 0xbc0058cd10b46))) (q (q (w 0x72c05f4027803a 0xadc1ea8de302aa 0x2f0416b4037856a 0x1a6c40889f700bb) (w 0xbb401b807d00ca 0x45c0278027054a 0xe242d1801700e6 0x740058cd1070e)) (q (w 0x2a429d400b805e 0x14ec60980b2802f 0x19a013c111020e 0x103c27d402f85ee) (w 0x32c19f40038006 0x2c2c35c85610402 0xe5415040378af2 0x47406340638d86)))) (q (q (q (w 0x27b4043844103b6 0x1702033c2d7180a 0x19a034c1490b02 0x2d3440c87ff0186) (w 0x1a440889f71782 0xb5c34a881b0fb6 0x392c02780651192 0x19e00e88b90016)) (q (w 0xe40658bc70ac9 0xf344e285cb0fe6 0x34201cc5d505ae 0x2f1c37485650e6a) (w 0x347c04285230a3a 0x145c3c5889320be 0x1d465a803880eb 0x3ac2e488b900d2))) (q (q (w 0x1e2c22c831b0baa 0x206c3ed893b1026 0x21f40338bc100fa 0x13c16b85170a82) (w 0x392c34b881113ee 0x63c57140398016 0x175c3df85db20be 0x1efa03ac8ef006a)) (q (w 0x145c4098083a0be 0x9dc32d8050810b 0x9f43df85db109e 0x174401b8ebb031e) (w 0x1d404283cd0576 0xd4477897f088e 0x1f9c409878b0072 0x1f428b85411032))))) (q (q (q (q (w 0x1a5c40889f71782 0x21f40338e4b05ae 0xde00e800b009e 0x2044453851721b5) (w 0x13c43e82d70d2e 0x7401b800b1c96 0x23dc09888928017 0x20444c788b911e2)) (q (w 0xe600588d6806f 0x14625e84bf14d1 0x3292033ca6511e1 0x26543c5852901ce) (w 0x16241e740758a22 0x36c02b8692810b 0xe6c273870c810f 0x3540658ca48153))) (q (q (w 0x268c02983771a62 0xb5c2bd82cb0a22 0x2bc05d88a6815f 0x14fc28888130f16) (w 0x2c45c88d71126 0x33a057c04f05ae 0x2c1bb83cd000a 0x17f40544005809e)) (q (w 0x122c2478bd70dd2 0xb6414180c50502 0x1f6c29387bf0af6 0x206440d89950ffe) (w 0x15ec28880871026 0x22e446b88f1114e 0x1414282d700b6 0x16027800b015e)))) (q (q (q (w 0x1a420880850075 0xc3c64c84591556 0x144429388b90596 0x26544fb87db0af6) (w 0x14fc40988111036 0x2c45c88d71126 0xee027828505ae 0x1704162813d0199)) (q (w 0x144445c80c10b92 0x206c3ed82d70af6 0x1401d88d7010e 0x222002c00b009e) (w 0x3814627841108b6 0x149c2948b4d1782 0x7201dc4e70af6 0x6041ad4005800a))) (q (q (w 0x20a02dc377040e 0x1a5c40988d70a22 0x13c0058e4b05ae 0x1f6c01d4069800a) (w 0x206c4ca878b13ee 0x22e434b88131022 0x2c2ea82550072 0x14725804f05ae)) (q (w 0x1c92005c069053a 0x28a4208808500aa 0xb6428885271782 0x1f9c14e80350af6) (w 0x23bc40889f71032 0x309c40d87db09ce 0x204c4ca8ccd0af6 0x1a443e82d70d2e))))))) (q (q (q (q (q (q (w 0x14725800b0072 0x1600e88b9009e 0x1134408898f173d 0x3201cc8f70017) (w 0x9fc62f833b0b96 0xee00283710ba2 0xec59385172265 0x263c35f86c3072a)) (q (w 0x1e434b881113ee 0x27c0778c5e8077 0x141b8803b013a 0x15607d86968077) (w 0x2b0a01dc0790076 0x2c2c02580351e52 0x1401d806d0646 0xe0417e810e8077))) (q (q (w 0x17246164069800a 0x1e434b8811131e 0xec005803b00d2 0xee01688768017) (w 0xec666802d1091 0x235c06d8813132a 0x189c85e8d04805b 0x1aec62f80e5012e)) (q (w 0x42201dc00506e2 0xa4100826903fe 0xdc40508099126a 0x1eda034c03b000a) (w 0x20e4fb898f1412 0x204401680691126 0x79a016c00b01b6 0xfe42e4803d2096)))) (q (q (q (w 0x16c50b9107125e 0xb417e800b0032 0x1724048402d800a 0x263c016805b8f6e) (w 0x2c06d881113ee 0x224c48c80e2805b 0x20444fb898f22d6 0x235c06d881b0fb6)) (q (w 0x14005802d07c6 0x1c4c06e8a16805b 0x3fa042c0050702 0x3cc03a86bf0e66) (w 0x20444c788130af6 0x235c03480790d2e 0x362a044c00b0636 0x210c86a89b30822))) (q (q (w 0x2654041888f10e2 0x20444fb898f1026 0x1c343ca80790d2e 0x24b41d789bb0cae) (w 0x116404487b71936 0x20444fb898f005a 0xb600580790d2e 0x44b410d81050281)) (q (w 0x9cc67a8d01150e 0x299444b88531102 0x1e400283e30d4e 0x204c3ac831b11ae) (w 0x1f6c408893b131e 0x2c03c86971036 0x263c01681a5005a 0xb603c86971022))))) (q (q (q (q (w 0xd43d8820d0095 0x143618f13106e 0x24bc1ca80690a22 0x21450b8053220e) (w 0xb417e800b11ae 0x263c02d402d800a 0xb4226881113ee 0xb401c400b8016)) (q (w 0x15ac3be400b8016 0x1b0c06f82d11086 0xc6c5d683e30386 0x3cbc40889f7131e) (w 0x14036800b00c2 0xb404e803a805b 0x224c04788d6805b 0x184349881113ee))) (q (q (w 0x1a6a016c02d0016 0x184081403b8656 0xb6016800b175a 0x2c3c07b873300e9) (w 0x263c504404b8af6 0x224c453869b1022 0xb40058bad00c2 0x263c02588128017)) (q (w 0x27b4070402d9022 0x1c40068121080e 0x9fc49a80ed02a2 0xdc404d83e300c6) (w 0x1b0c1ca85d1000a 0x263c4fb84ff0fb6 0x197c32e88111036 0x365b08697069e)))) (q (q (q (w 0x3446b802d0d2d 0x235a006c0690636 0x63403680db005a 0x224c18d800b000a) (w 0x1e4006402d80d2 0x36449800b005a 0x172447786571019 0x36449800d10ce)) (q (w 0xb6006807900a9 0xe54202857916a5 0x18cc360825b1bf6 0x1ffc4c787db0d12) (w 0x204440d850501e2 0x19406d88c91032 0x4584016818d05fe 0x141b8800b001a))) (q (q (w 0x229c03c8262801b 0x46a016c893001a 0x2c002802d031a 0x224c00688a70756) (w 0x172455288ee8017 0x21f45168811131e 0x20444c78067109e 0x36427887d145a)) (q (w 0x34a016c5cf014d 0xe546e1404b869e 0x1a4c408898f0d86 0x353c030869280ab) (w 0xd3c41b88ef1386 0x54058405b94ca 0x6bc02a85ef00ca 0x229c3ba846b05e6)))))) (q (q (q (q (q (w 0x3402588f100b6 0xa32006c00b000a 0x5676a8ed30782 0x39042e885cf21fd) (w 0x11aa025c00b000a 0x57c7208181002a 0x34025800b000a 0x1a6c32b8990802b)) (q (w 0x219c2e482e511de 0x12c427801500c2 0x84c2354015801a 0x2c002800d0702) (w 0x219c172803a8097 0x12c030884f11e2 0x2643af403b802a 0x19446480f501e2))) (q (q (w 0x3904029808b0102 0x141c0855711ae 0x18419586928097 0xec8b088f10096) (w 0x23dc005800d002a 0x2c36880048017 0x2e47a8005803a 0x27dc4c78dd70225)) (q (w 0x3c4a006c6971022 0x20d43604015824a 0xe5442c80b7089e 0x17342e58dc30606) (w 0xb746a781af0b92 0xee002807918fa 0x12e31d8585152d 0x23dc2e4916116c1)))) (q (q (q (w 0x23d42bf800e80ab 0x1724002805505ae 0x15e4097909480ab 0x263c1f1829d03be) (w 0x1400d405b9022 0x23dc5938b608037 0x19e02a806391de 0x2f042e08bd113d1)) (q (w 0x20444fb878b0afe 0x1cdc000881b0fb6 0x269c62685530dd6 0x21f4477891f1026) (w 0xd403382d70096 0x19e00288f500aa 0x21b2034c005115d 0x14468406d800a))) (q (q (w 0x1d600288fc80e3 0x226a008c0050021 0x140214081800a 0x20e00283908087) (w 0x3d3a042c0051eb5 0x142db4089800a 0x2460028e7c811f 0x4a04bc005066d)) (q (w 0x140204013800a 0x106033801c800b 0x77a04cc3b70671 0x263c2bf86c301be) (w 0x6dc034409d9022 0xb7442740699146 0x5403b40418082 0x16a00ac07500e2))))) (q (q (q (q (w 0x327411980df005a 0x404e88a70d86 0x204c408898f0016 0xa741f180350d26) (w 0xd3c43f402d91ee 0x229a016c8f7005a 0xd434988130002 0x173c84e40018016)) (q (w 0x37d400080131d8a 0xc24016887d0786 0x403c80668003 0x21f463e80668003) (w 0x643e80410002 0x18f434282170d55 0x70c02586fe805b 0x249463286e68083))) (q (q (w 0xec033405b9376 0x15201dc87d0002 0x370c63e405580f2 0xec43e83c300ce) (w 0x600080550002 0x7201dc0ab0a75 0xdb45ab40018002 0x4725806680ab)) (q (w 0x19e1428001803a 0xe3a038c57f023d 0x3f469640778e12 0x2b203cc0671a5e) (w 0x19c038409d875e 0x2e142bf8a9680e3 0x2862bf843a813f 0x2e1406085d10371)))) (q (q (q (w 0xb5c0c68e0d166e 0x1f402e40a98002 0x1efa02ec00113ba 0x262428b89e90642) (w 0xb5c453878b0afe 0x1f634a8813134e 0x18e0058063006a 0x4a2055c2650d29)) (q (w 0x10ea056c00105d6 0x2be40989a7045a 0x6a058c2130001 0x2daa00dc813134e) (w 0x172405540b38686 0x22c79680610686 0x172403140b58002 0x23dc5329054816f))) (q (q (w 0x2a5c408898f0177 0x22c0308b850d2a 0x2dc0008063016a 0xba40598286816b) (w 0x18c5c280390002 0xc4201cc0b7016a 0x269c408898f0176 0x2dc01c86971026)) (q (w 0x27742e58e1c8073 0x2e470681b305d2 0x27dc1c540b38002 0x2e634b80b59022) (w 0xb5a05dc22d0621 0xe4059818d0172 0x23201cc00100c6 0xe4027408d80c2))))))))) (q (q (q (q (q (q (q (w 0x2e64d3910a8167 0xb5a057c0af0d2d 0x2dc0598057013e 0x224409409f8002) (w 0x2dc01c82ad0f96 0xe40468001013e 0x2cc16b80af013e 0x29443540398072)) (q (w 0x213a044c8cd10a6 0x14c4648867014a 0xba479c8fb702ea 0x23600085570002) (w 0x23204fcb850171 0x1b0c5cf83951b86 0x2ac1a1806311ee 0x1a54408898f016e))) (q (q (w 0x2046c03900ca 0xe5476a40a584e2 0x461186c1034a 0x41748094815f) (w 0x261c1938088812b 0xa4c155805302ea 0x25400082e91f6e 0x18c05781a50b9a)) (q (w 0x263c47b80ab0686 0xe403286951022 0x204c04f80b7011a 0x2dc01c80650d2a) (w 0xe601c806500fa 0x102006c50f0019 0xe40054041874a 0xdfc84e89868073)))) (q (q (q (w 0x604051805f085e 0x404582a504e2 0x1c241d688ee80a7 0xebc62d814d139a) (w 0x263c3ed805300d2 0x204c408881b134e 0x1dac3b686930e7e 0x26c04582e703b2)) (q (w 0x6f414e83e30072 0x219a029c00100ce 0xa202fc84f05ca 0x20c0488185004e) (w 0x41148557054a 0xa60968038804f 0x269c0148ed70aad 0xa600086931026))) (q (q (w 0x18e03682cf0101 0x1a4c00a80e900a5 0x76404d88f707c6 0x14e000829d0116) (w 0x14c04581d903e5 0x1c400240538002 0x10c4049803a80d3 0x6dc2bc88d704e2)) (q (w 0x1a464e8005023e 0x1a4c40889c3131e 0x447b83e3006a 0xc7c138403b80ce) (w 0x47c0db857911ae 0x270c4c8803f011e 0xf8c01e869300f6 0xec0ec801911ee))))) (q (q (q (q (w 0x3e6c033800100a6 0x2a00cc03900a6 0x17b432686c11402 0x182422880850686) (w 0x11140d785c90162 0xee0008ed5072a 0x19476a83951e25 0x400c88f70076)) (q (w 0xe40c68f9a8077 0x6201ec0010076 0x20444c781a50b92 0xec01e80650d26) (w 0x269c196809c8033 0x204447b803b931e 0x2c01a86931026 0x2094349403d91ae))) (q (q (w 0xacc1fe80a2807f 0xdf46f180d9056e 0x63479682a512ea 0x3c6a029c00100e6) (w 0x16a034c0010b9a 0x316c1d78c9b18a2 0x204c4d388f7114e 0x30243498811131e)) (q (w 0x6401c82bd00a6 0x25c034807480b7 0x14c039805b00c6 0x400c8039057a) (w 0x14e00c803900be 0x23dc46b81b70009 0x204c01d800a800b 0x18447b86931022)))) (q (q (q (w 0x14c00c88a711ae 0x5401480268033 0x64156806511ee 0x56000829d0136) (w 0x5600a803d114d 0x204c00c85c9013d 0xbc00580650d26 0x640b68019002a)) (q (w 0xe400c812d0072 0x5601c80190342 0x1a4c40889f700b9 0xd0c01f4019806a) (w 0x547598018804f 0xb5c09188c88033 0x8c3494029802a 0x404580288047))) (q (q (w 0xe400c8f9b0016 0x204c4d380a88033 0xa40118087009a 0x5416b801900c2) (w 0xa2017c00100ce 0x2c000802f031a 0x6601c801900be 0x204c4d380a10015)) (q (w 0xb5c02b80298d26 0xbe0008019002a 0x6400a802905ad 0x640b6802f00ca) (w 0x172410a40158072 0x22c06d8811131e 0x308c01640198002 0x205c2ca859306ca)))))) (q (q (q (q (q (w 0x1ffc00c88f70622 0x36c4098819134e 0x417446b83e30636 0x19c0458065002a) (w 0x269c03c40198002 0x18ec31e8029932a 0xc6c06d80231026 0x6416b8065002a)) (q (w 0x417446b808b07c6 0x660058001002a 0x1014037814f000d 0x340c6e882210536) (w 0xdac16b89a5077a 0x64021800105fe 0xbac0004007802a 0xbe17e80008033))) (q (q (w 0x201cc36b0001 0x19c0be403b852a 0x1361748000807b 0x2029c7130001) (w 0x3644000405b9762 0x17e0338e9480bb 0x2031ced50001 0x19c1b240699da6)) (q (w 0x1b6191800080cf 0x2037c2870001 0x269400040719ef6 0x1d679c800080e7) (w 0x2023c0470001 0x293400040799a06 0xce019800080f7 0x203ec3630001)))) (q (q (q (w 0x43c0004081822a 0x21607c80008107 0x422000c0570001 0x1c00840578ba2) (w 0x20444c78040800f 0x1b403e40418d2a 0xe4017808280db 0x35c478407d802a)) (q (w 0x2042041c8ef11ee 0x21e03e8693209e 0x2403c803100d5 0x21c16b8073077a) (w 0x16c036808100fa 0xe40178033008e 0xa2004c011002a 0x2aec409821f097a))) (q (q (w 0x5418d869320f6 0x160c35485110b06 0x463498813134e 0x161f180050d25) (w 0x325c00640298012 0x17c10f89bd1a86 0x1aa483d88f700a2 0x20444c780150636)) (q (w 0x269c4ca8cfd0a1e 0x162c46b86931026 0x24003812d11ae 0x4416b400d8052) (w 0x235a014c8d707c6 0x102c01540318012 0x1bac3d587370abe 0x34b435484bd0042))))) (q (q (q (q (w 0xd744ca89a70f16 0x41ec55d881306be 0x5418d86930022 0xc4008c5110b06) (w 0x8600682d70c2a 0x1a6440989a70175 0x84009802505ae 0x340148007002a)) (q (w 0x374403a40098012 0x235a006c0390132 0x13d403b40118022 0x52c1d28453139a) (w 0x22e4003884f11ee 0x2146e880568043 0x16401040258072 0x1f6c40e86f70043))) (q (q (w 0x5401289c31036 0x1c3498811131e 0x1bdc01080050012 0x20744e1898f0fb6) (w 0x2434988111036 0x27dc5554005800e 0x2eb44498eef1022 0x213c00a8009001a)) (q (w 0x112010c005000e 0x1e94249801f0b0a 0x1fc254800309f6 0x2f045a689bd0746) (w 0x263c00a831b0d86 0x23dc4fb856b0a2e 0x3bbc40988110f16 0x2401080591172)))) (q (q (q (w 0x14003884f0c2a 0x66468740038106 0x19c43388ef1126 0x1242c385850636) (w 0x1aac40c86f305ae 0x2eb47778813134e 0x1c00a80030026 0x212002cb850012)) (q (w 0xef45958055030e 0x2400a80030072 0x1d0c01e84ea803f 0x1bfc380819b032e) (w 0x12c2b5897f028a 0x23bc45c83831b8e 0xc16b884f10ce 0x27dc40c87e70de6))) (q (q (w 0x1a4c40e86f71022 0x24003801f00b2 0xc16b86150022 0x441f180048023) (w 0x3bbc40c87ff0266 0x445c28013175a 0xc0048007002a 0x172c05380168007)) (q (w 0x15e4002c5cd00f6 0xa004c059152e 0x13d402040118b92 0x2eb405a86948027) (w 0x28c02e4017800e 0x1600c800500de 0x7e01c802f00dd 0x7c010c0370f95))))))) (q (q (q (q (w 0x440038015000a 0x3400440058006 0x545c28003000e 0x2eb408188f68013) (w 0x4400380050012 0x1c4013803a800b 0x18c05683cb1cb2 0x1c00a801900d2)) (q (w 0x19c8b0802c8013 0x269c3ff83110b0e 0x1a4c4098819007e 0xc6c1f180a5095a) (w 0x445c28005002a 0xc00380090042 0x42a004c011170a 0x1d41db89d91ba2))) (q (q (w 0x1c00a8039009a 0x4e4c78012801b 0x29ac28b856b02c5 0x4c4378859120a) (w 0x27dc45c835d0dce 0x20442c385850ffe 0x1a5454b80ab1032 0x445c2800700b2)) (q (w 0x5a009c009000a 0x140048013001a 0x23dc6118684800b 0x4042c98067042e) (w 0x17245c288170622 0x5418d83e311ae 0x204c40c87ff134e 0x13c00180050d26)))) (q (q (w 0x445c280228007 0xe005800305ae 0xa002c0070259 0x37401d4009806a) (w 0x5401c800700a6 0x462e48008801b 0x1f2a006c02f0019 0x172400f8b850036)) (q (w 0x2400a82d7000e 0xc03280430002 0x34002800e8003 0x446b85830022) (w 0xa000c04305ae 0x74005800100c2 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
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
  intro h44 h47 h50 h58 h59 h61 h64 h89 h105 h107 h112 h114 h120 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have u48 := (R (R (R Z4140 u50 50) u112 112) u114 114)
  have u56 := (R (R (R Z4149 u50 50) u114 114) u120 120)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1039,(R u128 Z1629 128),(R u56 Z2666 56)⟩,⟨⟨(R u43 Z481 43),Z4058,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 Z1234 57),Z1848,(R u56 Z2865 56)⟩,⟨⟨(R u6 Z653 6),Z4159,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1414,(R u56 Z2023 56),Z3375⟩,⟨Z873,Z1520,(R u48 Z2333 48),Z3614⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3868,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1086 70),Z1695,Z2729⟩,⟨⟨Z532,Z4078,Z532,Z532⟩,Z1336,Z1889,(R u128 Z3097 128)⟩,⟨(R u7 Z697 7),Z1434,Z2124,Z3424⟩,⟨(R Z919 u3 3),Z1541,Z2365,Z3658⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4016,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1130 7),(R u43 Z1751 43),Z2787⟩,⟨⟨Z575,Z4100,Z575,Z575⟩,Z1377,(R u70 Z1935 70),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u48 Z746 48),(R (R Z1480 u89 89) u125 125),(R (R (R (R u43 Z2191 43) u44 44) u47 47) u59 59),Z3483⟩,⟨Z973,Z1566,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3724⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4036,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u56 Z1181 56),(R Z1825 u44 44),Z2817⟩,⟨⟨Z619,Z4122,Z619,Z619⟩,Z1393,(R u7 Z1974 7),Z3317⟩,⟨(R u1 Z804 1),Z1499,(R (R Z2299 u47 47) u61 61),Z3574⟩,⟨Z998,Z1586,(R u113 Z2621 113),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1051 u69 69),(R u1 Z1644 1),Z2683⟩,⟨⟨(R Z495 u3 3),Z4063,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1292 u58 58),Z1852,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4166,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1418,(R (R (R Z2061 u72 72) u112 112) u120 120),Z3382⟩,⟨(R (R Z895 u66 66) u114 114),Z1526,(R u48 Z2340 48),Z3619⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3876,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1095 70),(R (R Z1718 u2 2) u50 50),(R u113 Z2738 113)⟩,⟨⟨(R Z553 u44 44),Z4084,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1347 u59 59),(R Z1901 u69 69),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z717 71),(R Z1450 u61 61),(R (R Z2140 u44 44) u58 58),Z3432⟩,⟨Z928,Z1546,(R Z2377 u112 112),Z3666⟩⟩,⟨⟨⟨Z391,Z4020,Z391,Z391⟩,(R u71 Z1144 71),(R u43 Z1763 43),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨Z579,(R (R Z4106 u50 50) u114 114),Z579,Z579⟩,Z1381,(R u70 Z1944 70),(R u128 Z3246 128)⟩,⟨(R u48 Z755 48),Z1484,(R (R (R (R u43 Z2195 43) u44 44) u47 47) u59 59),Z3505⟩,⟨Z979,Z1571,(R u121 (R u113 Z2525 113) 121),Z3739⟩⟩,⟨⟨⟨Z453,Z4042,Z453,Z453⟩,Z1200,Z1833,Z2843⟩,⟨⟨(R Z628 u69 69),Z4137,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1402,(R u71 Z1993 71),Z3321⟩,⟨(R u65 Z821 65),Z1506,Z2306,Z3579⟩,⟨Z1003,(R Z1610 u64 64),(R u113 Z2636 113),Z3791⟩⟩⟩,⟨⟨⟨⟨Z161,Z3858,Z161,Z161⟩,Z1057,(R u1 Z1655 1),(R (R Z2696 u114 114) u120 120)⟩,⟨⟨Z512,Z4068,Z512,Z512⟩,Z1312,(R Z1874 u5 5),Z3052⟩,⟨(R u70 Z676 70),Z1422,(R u57 Z2070 57),Z3388⟩,⟨Z900,Z1531,(R u48 Z2345 48),Z3641⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3880,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1102 70),Z1730,(R Z2750 u125 125)⟩,⟨⟨Z557,Z4089,Z557,Z557⟩,Z1365,(R u6 Z1912 6),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u71 Z726 71),Z1457,Z2158,Z3441⟩,⟨Z935,Z1552,Z2422,Z3710⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4026,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1152 71),Z1778,(R u56 Z2808 56)⟩,⟨⟨(R Z601 u5 5),Z4111,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1385,(R u70 Z1950 70),(R u128 Z3294 128)⟩,⟨Z777,Z1488,Z2269,Z3521⟩,⟨Z986,Z1576,(R u121 (R u113 Z2532 113) 121),Z3756⟩⟩,⟨⟨⟨Z460,Z4048,Z460,Z460⟩,(R (R Z1215 u72 72) u120 120),Z1840,Z2850⟩,⟨⟨(R u6 Z638 6),(R (R Z4148 u50 50) u114 114),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1406,(R u71 Z2000 71),Z3333⟩,⟨(R u113 (R u65 Z834 65) 113),Z1511,(R (R Z2325 u105 105) u125 125),Z3591⟩,⟨Z1015,(R u128 Z1617 128),(R u56 Z2652 56),Z3806⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3862,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1073 6),(R u65 Z1679 65),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4074,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R (R Z1320 u89 89) u122 122),Z1881,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨Z686,Z1427,(R u57 (R u43 Z2078 43) 57),Z3413⟩,⟨Z907,Z1536,Z2360,Z3652⟩⟩,⟨⟨⟨Z368,Z3884,Z368,Z368⟩,(R u7 Z1116 7),(R (R Z1744 u66 66) u114 114),(R u56 Z2757 56)⟩,⟨⟨Z567,(R (R Z4095 u50 50) u114 114),Z567,Z567⟩,(R Z1373 u123 123),(R u6 Z1921 6),(R u128 Z3200 128)⟩,⟨(R u71 Z732 71),(R (R Z1476 u89 89) u125 125),(R (R Z2167 u105 105) u122 122),Z3469⟩,⟨(R Z947 u67 67),Z1562,(R (R Z2431 u107 107) u112 112),Z3718⟩⟩,⟨⟨⟨Z433,Z4031,Z433,Z433⟩,Z1158,Z1799,(R u56 Z2812 56)⟩,⟨⟨Z612,Z4117,Z612,Z612⟩,Z1389,(R u7 Z1962 7),(R u128 (R Z3312 u120 120) 128)⟩,⟨(R (R Z791 u72 72) u112 112),Z1493,(R (R Z2274 u107 107) u112 112),Z3564⟩,⟨Z994,Z1582,(R (R Z2615 u49 49) u59 59),Z3761⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4052,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1226 57),Z1844,(R Z2856 u120 120)⟩,⟨⟨(R u6 Z647 6),Z4153,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1410,Z2011,Z3341⟩,⟨Z856,Z1516,Z2329,Z3602⟩,⟨Z1032,(R u128 Z1622 128),Z2656,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3831,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1041,(R u128 Z1633 128),Z2667⟩,⟨⟨(R u43 Z484 43),Z4060,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u57 Z1235 57),Z1849,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4160,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,(R u56 (R u48 Z2025 48) 56),Z3376⟩,⟨Z876,Z1522,Z2335,Z3615⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3873,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),Z1698,(R u113 Z2732 113)⟩,⟨⟨(R Z550 u44 44),Z4079,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1344 u59 59),Z1892,Z3098⟩,⟨(R u7 Z700 7),Z1439,Z2126,Z3425⟩,⟨(R Z921 u3 3),Z1543,Z2372,Z3661⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4017,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1132,(R u43 Z1754 43),Z2788⟩,⟨⟨Z576,Z4101,Z576,Z576⟩,Z1378,(R u70 Z1938 70),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R u48 Z749 48),Z1481,(R (R (R u43 Z2192 43) u44 44) u47 47),Z3491⟩,⟨Z975,Z1567,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3733⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4037,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1190,Z1827,Z2823⟩,⟨⟨Z622,(R (R Z4133 u50 50) u114 114),Z622,Z622⟩,Z1394,(R u7 Z1977 7),Z3318⟩,⟨(R u1 Z806 1),Z1500,(R Z2301 u61 61),Z3575⟩,⟨Z999,Z1587,(R u113 Z2624 113),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1053 u69 69),(R u1 Z1647 1),Z2693⟩,⟨⟨Z501,Z4064,Z501,Z501⟩,(R Z1293 u58 58),Z1860,(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4167,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1419,(R (R (R Z2062 u72 72) u112 112) u120 120),Z3384⟩,⟨(R (R Z896 u66 66) u114 114),Z1528,(R u48 Z2341 48),Z3620⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3877,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1097 70),Z1720,(R u113 Z2739 113)⟩,⟨⟨Z554,Z4085,Z554,Z554⟩,(R Z1348 u59 59),(R Z1903 u69 69),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z720 71),(R Z1451 u61 61),(R (R Z2141 u44 44) u58 58),Z3434⟩,⟨Z929,Z1547,(R Z2378 u112 112),Z3670⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4021,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R Z1769 u3 3),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨Z580,Z4107,Z580,Z580⟩,Z1382,(R u70 Z1946 70),(R u128 Z3247 128)⟩,⟨(R u48 Z758 48),Z1485,Z2263,Z3512⟩,⟨Z980,Z1572,(R u121 (R u113 Z2528 113) 121),Z3742⟩⟩,⟨⟨⟨Z454,Z4043,Z454,Z454⟩,(R (R Z1212 u72 72) u120 120),Z1834,Z2846⟩,⟨⟨(R Z631 u69 69),Z4138,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1403,(R u71 Z1994 71),Z3327⟩,⟨(R u65 Z824 65),Z1508,Z2311,Z3581⟩,⟨Z1004,(R Z1612 u64 64),Z2639,Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3859,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1063 6),(R u65 Z1670 65),(R (R Z2699 u114 114) u120 120)⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R (R Z4070 u50 50) u114 114),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R (R Z1317 u89 89) u122 122),(R Z1875 u5 5),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u70 Z677 70),Z1423,(R u57 Z2072 57),Z3390⟩,⟨Z902,Z1533,Z2346,Z3642⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3881,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1103 70),(R Z1741 u66 66),Z2753⟩,⟨⟨Z562,Z4090,Z562,Z562⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1915 6),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u71 Z727 71),Z1462,Z2161,Z3443⟩,⟨Z939,Z1553,Z2424,Z3713⟩⟩,⟨⟨⟨Z421,Z4027,Z421,Z421⟩,(R u71 Z1153 71),(R (R Z1794 u67 67) u107 107),(R u56 Z2809 56)⟩,⟨⟨(R Z602 u5 5),Z4112,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1386,(R u70 Z1951 70),(R u128 Z3297 128)⟩,⟨(R (R Z787 u72 72) u112 112),Z1490,(R (R Z2270 u107 107) u112 112),Z3524⟩,⟨Z990,Z1578,(R (R u113 Z2537 113) u114 114),Z3758⟩⟩,⟨⟨⟨Z463,Z4049,Z463,Z463⟩,(R u57 Z1220 57),Z1841,(R Z2853 u120 120)⟩,⟨⟨(R u6 Z641 6),(R (R Z4150 u50 50) u114 114),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1407,(R u71 Z2002 71),Z3335⟩,⟨(R u113 (R u65 Z837 65) 113),Z1512,(R Z2326 u125 125),Z3593⟩,⟨Z1019,Z1618,(R u56 Z2653 56),Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3863,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),(R u113 (R u65 Z1682 65) 113),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z527,Z4075,Z527,Z527⟩,(R Z1321 u122 122),Z1883,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨(R u7 Z688 7),Z1428,(R u57 (R u43 Z2080 43) 57),Z3415⟩,⟨Z911,Z1537,Z2361,Z3653⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3885,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1124 7),(R (R Z1745 u66 66) u114 114),(R u56 Z2767 56)⟩,⟨⟨Z568,Z4096,Z568,Z568⟩,(R (R Z1374 u89 89) u123 123),(R u6 Z1923 6),(R (R Z3209 u122 122) u125 125)⟩,⟨Z735,(R (R Z1477 u89 89) u125 125),(R (R Z2168 u105 105) u122 122),Z3470⟩,⟨(R Z950 u67 67),Z1563,(R (R Z2433 u107 107) u112 112),Z3719⟩⟩,⟨⟨⟨Z437,Z4032,Z437,Z437⟩,Z1163,Z1800,(R u56 Z2813 56)⟩,⟨⟨Z613,Z4118,Z613,Z613⟩,Z1390,(R u7 Z1965 7),(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨Z792,Z1494,Z2276,Z3566⟩,⟨Z995,Z1583,(R (R Z2616 u49 49) u59 59),Z3762⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4054,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1229 57),Z1845,(R Z2857 u120 120)⟩,⟨⟨(R u6 Z648 6),Z4155,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1411,(R u48 Z2016 48),Z3353⟩,⟨(R (R Z868 u2 2) u50 50),Z1517,(R u48 Z2330 48),Z3606⟩,⟨Z1034,(R u128 Z1623 128),Z2657,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3833,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1045,Z1634,Z2681⟩,⟨⟨(R u43 Z490 43),Z4061,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1269,Z1850,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4161,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1416,(R u56 (R u48 Z2028 48) 56),Z3378⟩,⟨Z882,Z1523,Z2337,Z3616⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3874,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),Z1704,(R u113 Z2733 113)⟩,⟨⟨(R Z551 u44 44),Z4081,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1345 u59 59),Z1895,(R (R Z3102 u122 122) u123 123)⟩,⟨(R u7 Z703 7),Z1445,Z2135,Z3427⟩,⟨Z925,Z1544,Z2374,Z3663⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4018,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1139 71),(R u43 Z1757 43),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z577,Z4102,Z577,Z577⟩,Z1379,(R u70 Z1940 70),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨Z751,Z1482,(R (R (R (R u43 Z2193 43) u44 44) u47 47) u59 59),Z3495⟩,⟨Z976,Z1569,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3735⟩⟩,⟨⟨⟨Z450,Z4039,Z450,Z450⟩,Z1191,Z1828,Z2824⟩,⟨⟨Z625,Z4134,Z625,Z625⟩,Z1395,(R u71 Z1988 71),Z3319⟩,⟨(R u1 Z809 1),Z1502,(R (R Z2302 u47 47) u61 61),Z3577⟩,⟨Z1001,Z1595,Z2627,Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3841,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1055 u69 69),(R u1 Z1649 1),(R (R Z2694 u114 114) u120 120)⟩,⟨⟨Z503,Z4065,Z503,Z503⟩,(R Z1294 u58 58),Z1866,(R u57 Z2928 57)⟩,⟨(R u70 Z673 70),Z1420,(R (R (R Z2063 u72 72) u112 112) u120 120),Z3385⟩,⟨(R (R Z897 u66 66) u114 114),Z1529,(R u48 Z2342 48),Z3632⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3878,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1099 70),Z1721,Z2742⟩,⟨⟨Z555,Z4087,Z555,Z555⟩,Z1353,Z1905,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z721 71),(R Z1453 u61 61),Z2154,Z3437⟩,⟨Z931,Z1549,(R Z2379 u112 112),Z3707⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4023,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),Z1773,Z2806⟩,⟨⟨Z590,Z4108,Z590,Z590⟩,Z1383,(R u70 Z1947 70),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z760 u8 8),Z1486,Z2264,Z3517⟩,⟨Z981,Z1573,(R u121 (R u113 Z2529 113) 121),Z3745⟩⟩,⟨⟨⟨Z457,Z4046,Z457,Z457⟩,(R (R Z1213 u72 72) u120 120),Z1837,Z2847⟩,⟨⟨Z633,Z4139,Z633,Z633⟩,Z1404,(R u71 Z1997 71),Z3328⟩,⟨(R u113 (R u65 Z828 65) 113),Z1509,Z2317,Z3586⟩,⟨Z1009,(R Z1613 u64 64),(R Z2645 u123 123),Z3801⟩⟩⟩,⟨⟨⟨⟨Z187,Z3860,Z187,Z187⟩,(R u6 Z1069 6),(R u65 Z1673 65),Z2700⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4071,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R (R Z1318 u89 89) u122 122),Z1879,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R u70 Z679 70),Z1424,(R u57 Z2074 57),Z3410⟩,⟨Z903,Z1534,Z2348,Z3645⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3882,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1105,(R (R Z1742 u66 66) u114 114),(R u56 Z2755 56)⟩,⟨⟨Z563,Z4091,Z563,Z563⟩,(R (R Z1371 u89 89) u123 123),(R u6 Z1918 6),(R u128 Z3198 128)⟩,⟨(R u71 Z729 71),Z1468,(R (R Z2164 u105 105) u122 122),Z3445⟩,⟨Z942,Z1555,(R (R Z2429 u107 107) u112 112),Z3715⟩⟩,⟨⟨⟨Z424,Z4029,Z424,Z424⟩,(R u71 Z1155 71),(R (R Z1796 u67 67) u107 107),(R u56 Z2810 56)⟩,⟨⟨(R Z604 u5 5),Z4114,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1387,Z1952,(R u128 Z3303 128)⟩,⟨(R (R Z789 u72 72) u112 112),Z1491,(R (R Z2271 u107 107) u112 112),Z3540⟩,⟨Z992,Z1579,Z2594,Z3759⟩⟩,⟨⟨⟨Z466,Z4050,Z466,Z466⟩,(R u57 Z1223 57),Z1842,(R Z2854 u120 120)⟩,⟨⟨(R u6 Z642 6),(R (R Z4151 u50 50) u114 114),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1408,(R u71 Z2004 71),Z3337⟩,⟨Z845,Z1513,(R (R Z2327 u105 105) u125 125),Z3595⟩,⟨Z1022,(R u128 Z1620 128),(R u56 Z2654 56),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3864,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1076 6),(R u113 (R u65 Z1685 65) 113),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z528,Z4076,Z528,Z528⟩,Z1322,Z1884,(R u128 Z3095 128)⟩,⟨(R u7 Z691 7),Z1429,(R u57 Z2081 57),Z3417⟩,⟨Z913,Z1538,Z2362,Z3654⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3886,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1127 7),Z1746,(R u56 Z2768 56)⟩,⟨⟨Z569,Z4097,Z569,Z569⟩,Z1375,(R u6 Z1924 6),Z3211⟩,⟨Z739,(R Z1478 u125 125),(R Z2169 u122 122),Z3472⟩,⟨Z951,Z1564,(R u48 Z2450 48),Z3721⟩⟩,⟨⟨⟨Z440,Z4033,Z440,Z440⟩,(R u56 Z1172 56),(R Z1820 u44 44),(R u56 Z2814 56)⟩,⟨⟨Z616,Z4120,Z616,Z616⟩,Z1391,(R u7 Z1968 7),(R u128 (R (R Z3315 u112 112) u120 120) 128)⟩,⟨(R u1 Z795 1),Z1496,Z2283,Z3569⟩,⟨Z996,Z1584,(R (R Z2618 u49 49) u59 59),Z3763⟩⟩,⟨⟨⟨Z474,(R (R Z4056 u50 50) u114 114),Z474,Z474⟩,(R u57 Z1231 57),Z1846,(R u56 Z2862 56)⟩,⟨⟨(R u6 Z650 6),Z4156,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1412,(R u56 (R u48 Z2019 48) 56),Z3372⟩,⟨(R (R Z870 u2 2) u50 50),Z1518,(R u48 Z2331 48),Z3610⟩,⟨Z1035,(R u128 Z1626 128),(R u56 Z2664 56),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,Z1640,Z2682⟩,⟨⟨(R u43 Z493 43),Z4062,(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1291 u58 58),Z1851,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4165,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1417,Z2038,Z3380⟩,⟨(R (R Z894 u66 66) u114 114),Z1525,Z2339,Z3618⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3875,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),(R (R Z1716 u2 2) u50 50),Z2736⟩,⟨⟨(R Z552 u44 44),(R (R Z4083 u50 50) u114 114),(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1346 u59 59),(R Z1900 u69 69),Z3158⟩,⟨(R u71 Z714 71),Z1449,(R (R Z2138 u44 44) u58 58),Z3430⟩,⟨Z926,Z1545,(R Z2376 u112 112),Z3665⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4019,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1142 71),(R u43 Z1760 43),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨Z578,Z4104,Z578,Z578⟩,Z1380,(R u70 Z1941 70),(R u128 Z3245 128)⟩,⟨(R u48 Z752 48),Z1483,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3500⟩,⟨Z978,Z1570,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3737⟩⟩,⟨⟨⟨Z451,(R (R Z4041 u50 50) u114 114),Z451,Z451⟩,Z1194,Z1829,Z2832⟩,⟨⟨(R Z627 u69 69),Z4135,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1396,(R u71 Z1991 71),Z3320⟩,⟨(R Z814 u49 49),Z1505,Z2304,Z3578⟩,⟨Z1002,(R Z1609 u64 64),(R u113 Z2633 113),Z3789⟩⟩⟩,⟨⟨⟨⟨Z141,Z3854,Z141,Z141⟩,(R Z1056 u69 69),(R u1 Z1653 1),(R (R Z2695 u114 114) u120 120)⟩,⟨⟨Z506,Z4066,Z506,Z506⟩,Z1307,Z1869,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨(R u70 Z674 70),Z1421,(R u57 (R u43 Z2067 43) 57),Z3386⟩,⟨Z898,Z1530,(R u48 Z2343 48),Z3635⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3879,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1100 70),Z1724,(R u113 Z2745 113)⟩,⟨⟨Z556,Z4088,Z556,Z556⟩,Z1354,(R u6 Z1909 6),(R (R Z3182 u61 61) u64 64)⟩,⟨(R u71 Z723 71),Z1456,Z2156,Z3439⟩,⟨Z933,Z1550,(R Z2381 u112 112),Z3708⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4025 u50 50) u114 114),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),Z1775,(R u56 Z2807 56)⟩,⟨⟨Z599,Z4110,Z599,Z599⟩,Z1384,(R u70 Z1949 70),(R u128 Z3291 128)⟩,⟨Z771,Z1487,Z2265,Z3519⟩,⟨Z985,Z1575,(R u121 (R u113 Z2531 113) 121),Z3749⟩⟩,⟨⟨⟨Z459,Z4047,Z459,Z459⟩,(R (R Z1214 u72 72) u120 120),Z1839,Z2849⟩,⟨⟨(R u6 Z635 6),(R (R Z4147 u50 50) u114 114),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1405,(R u71 Z1999 71),Z3331⟩,⟨(R u65 Z830 65),Z1510,(R (R Z2323 u105 105) u125 125),Z3589⟩,⟨Z1013,Z1614,Z2647,Z3803⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3861,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),(R u113 (R u65 Z1676 65) 113),Z2703⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4072,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R (R Z1319 u89 89) u122 122),Z1880,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z682,Z1426,(R u57 (R u43 Z2076 43) 57),Z3412⟩,⟨Z905,Z1535,Z2354,Z3651⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3883,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1110,(R (R Z1743 u66 66) u114 114),(R u56 Z2756 56)⟩,⟨⟨Z566,Z4093,Z566,Z566⟩,(R (R Z1372 u89 89) u123 123),(R u6 Z1920 6),(R u128 Z3199 128)⟩,⟨(R u71 Z730 71),(R Z1475 u89 89),(R (R Z2166 u105 105) u122 122),Z3446⟩,⟨(R Z945 u67 67),Z1561,(R (R Z2430 u107 107) u112 112),Z3716⟩⟩,⟨⟨⟨Z431,Z4030,Z431,Z431⟩,(R u71 Z1156 71),(R (R Z1798 u67 67) u107 107),(R u56 Z2811 56)⟩,⟨⟨Z610,(R (R Z4116 u50 50) u114 114),Z610,Z610⟩,Z1388,Z1958,(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩,⟨(R (R Z790 u72 72) u112 112),Z1492,(R (R Z2272 u107 107) u112 112),Z3563⟩,⟨Z993,Z1581,Z2613,Z3760⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4051,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1225 57),Z1843,(R Z2855 u120 120)⟩,⟨⟨(R u6 Z644 6),(R (R Z4152 u50 50) u114 114),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1409,Z2005,Z3339⟩,⟨Z847,Z1514,(R (R Z2328 u105 105) u125 125),Z3596⟩,⟨(R Z1027 u5 5),Z1621,Z2655,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3866,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),Z1693,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z529,Z4077,Z529,Z529⟩,Z1325,Z1886,(R u128 Z3096 128)⟩,⟨(R u7 Z694 7),Z1433,Z2117,Z3420⟩,⟨Z916,Z1540,Z2363,Z3656⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4015,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1129 7),(R u43 Z1748 43),(R Z2778 u50 50)⟩,⟨⟨Z574,Z4099,Z574,Z574⟩,Z1376,(R u6 Z1925 6),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨Z745,(R (R Z1479 u89 89) u125 125),(R u43 Z2185 43),Z3473⟩,⟨Z952,Z1565,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3722⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4035,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u56 Z1178 56),(R Z1824 u44 44),(R u56 Z2815 56)⟩,⟨⟨Z618,Z4121,Z618,Z618⟩,Z1392,(R u7 Z1971 7),(R u128 (R (R Z3316 u112 112) u120 120) 128)⟩,⟨(R u1 Z798 1),Z1497,(R (R Z2297 u47 47) u61 61),Z3572⟩,⟨Z997,Z1585,(R (R Z2620 u49 49) u59 59),Z3764⟩⟩,⟨⟨⟨(R u43 Z478 43),Z4057,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 Z1232 57),Z1847,(R u56 Z2863 56)⟩,⟨⟨(R u6 Z651 6),Z4157,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1413,(R u48 Z2022 48),Z3373⟩,⟨Z872,Z1519,(R u48 Z2332 48),Z3613⟩,⟨Z1037,(R u128 Z1628 128),(R u56 Z2665 56),Z3829⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
