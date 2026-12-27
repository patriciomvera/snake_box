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
private def s940681 : Store4 := (node (node (node (node (node (lf 548883) (lf 106115288703145) (lf 130307833036972) (lf 548883)) (node (lf 6789122479188201341064) (lf 1581121) (lf 3260687) (lf 6789122479188201341064)) (node (lf 56628003266595) (lf 15772246211) (lf 3359091) (lf 56628003266595)) (node (lf 4362477609) (lf 8389369933) (lf 128655343566906) (lf 4362477609))) (node (node (lf 1679533) (lf 104466222637226) (lf 1657384043480219696) (lf 1679533)) (node (lf 4093911069) (lf 5570601027) (lf 3359031) (lf 4093911069)) (node (lf 101716168335497) (lf 14027448523) (lf 3441021) (lf 101716168335497)) (node (lf 103915996881045) (lf 1925283) (lf 126458065109076) (lf 103915996881045))) (node (node (lf 46732801155093) (lf 95509714816837451367415836) (lf 1711436585126035516) (lf 46732801155093)) (node (lf 12819112095) (lf 1630279) (lf 3227973) (lf 12819112095)) (node (lf 102816082649251) (lf 46734814781461) (lf 98967321215016) (lf 102816082649251)) (node (lf 104465954168982) (lf 7047274537) (lf 104465954168982) (lf 104465954168982))) (node (node (lf 100615985504407) (lf 9298023808194401632412) (lf 3326211) (lf 100615985504407)) (node (lf 11476983971) (lf 128107668906181) (lf 3490145) (lf 11476983971)) (node (lf 12684992677) (lf 119311307448473) (lf 136351522422836) (lf 12684992677)) (node (lf 66524816023605) (lf 131407546245323) (lf 66524816023605) (lf 66524816023605)))) (node (node (node (lf 1597603) (lf 136901614182553) (lf 7449960495) (lf 1597603)) (node (lf 7969822190145161560200) (lf 11806208975238511067168) (lf 3277077) (lf 7969822190145161560200)) (node (lf 100616656707747) (lf 5436448837) (lf 3375481) (lf 100616656707747)) (node (lf 3691421747) (lf 14832803997) (lf 116561118134336) (lf 3691421747))) (node (node (lf 1695903) (lf 104466155389082) (lf 25233924200) (lf 1695903)) (node (lf 6241624093) (lf 13624729795) (lf 3391803) (lf 6241624093)) (node (lf 128105521225897) (lf 16040714443) (lf 3383707) (lf 128105521225897)) (node (lf 103366241058964) (lf 1612349146718330918) (lf 1917034) (lf 103366241058964))) (node (node (lf 117108257235091) (lf 103916399665325) (lf 139104060407996) (lf 117108257235091)) (node (lf 855771900802187414) (lf 127007486189767) (lf 3490121) (lf 855771900802187414)) (node (lf 1053944579064422562) (lf 121510599237829) (lf 1376296) (lf 1053944579064422562)) (node (lf 1515577) (lf 8121032745) (lf 1515577) (lf 1515577))) (node (node (lf 100066162573463) (lf 35738356244527) (lf 3482023) (lf 100066162573463)) (node (lf 29140078370853) (lf 7969930299079227113608) (lf 3424615) (lf 29140078370853)) (node (lf 1433647) (lf 136354006204568) (lf 109963377180726) (lf 1433647)) (node (lf 66524816023593) (lf 15772246187) (lf 66524816023593) (lf 66524816023593)))) (node (node (node (lf 110512261243017) (lf 33539064487979) (lf 16040943791) (lf 110512261243017)) (node (lf 10671595675) (lf 12953575609) (lf 3522841) (lf 10671595675)) (node (lf 127005875298467) (lf 13758980293) (lf 3473785) (lf 127005875298467)) (node (lf 3691405347) (lf 761937) (lf 136352327729216) (lf 3691405347))) (node (node (lf 82814444134824463330082835) (lf 68723839311931) (lf 16712016089) (lf 82814444134824463330082835)) (node (lf 14832345243) (lf 46734412161093) (lf 3350935) (lf 14832345243)) (node (lf 8560118009301034123400) (lf 663625) (lf 102264782405656) (lf 8560118009301034123400)) (node (lf 11437260579666835947542) (lf 131407277777063) (lf 138553901154406) (lf 11437260579666835947542))) (node (node (lf 117110136348821) (lf 139100906021021) (lf 2072769) (lf 117110136348821)) (node (lf 106113677910169) (lf 1646665) (lf 3391829) (lf 106113677910169)) (node (lf 4094042157) (lf 120960776315028) (lf 100067638165556) (lf 4094042157)) (node (lf 35737953558569) (lf 128108608430249) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 10330428900450345598984) (lf 12953575599) (lf 3178765) (lf 10330428900450345598984)) (node (lf 99517413531813) (lf 8560262142083443753096) (lf 3391851) (lf 99517413531813)) (node (lf 12819226795) (lf 1802394) (lf 128655075131446) (lf 12819226795)) (node (lf 101717107974313) (lf 7315742797) (lf 101717107974313) (lf 101717107974313)))) (node (node (node (lf 630829) (lf 11584834534455804051482) (lf 1657385143260479568) (lf 630829)) (node (lf 12550660251) (lf 12953460897) (lf 3211559) (lf 12550660251)) (node (lf 1035927981531652258) (lf 14832771277) (lf 3219847) (lf 1035927981531652258)) (node (lf 1482805) (lf 1925351) (lf 128656283091016) (lf 1482805))) (node (node (lf 84672462880915) (lf 35738221977645) (lf 2072701) (lf 84672462880915)) (node (lf 14832345237) (lf 117111747289283) (lf 3506497) (lf 14832345237)) (node (lf 58827831861283) (lf 5704933443) (lf 126454038577176) (lf 58827831861283)) (node (lf 105015777091751) (lf 1071984270166769830) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 3691192343) (lf 139100905971869) (lf 3187075) (lf 3691192343)) (node (lf 2617548835) (lf 128106595147973) (lf 3473751) (lf 2617548835)) (node (lf 12684992683) (lf 679959) (lf 116560312827956) (lf 12684992683)) (node (lf 66524279136297) (lf 136355079848104) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 119309428007063) (lf 12819325087) (lf 3326221) (lf 119309428007063)) (node (lf 1368103) (lf 13758980291) (lf 3408241) (lf 1368103)) (node (lf 16040583343) (lf 1810525) (lf 109963645616186) (lf 16040583343)) (node (lf 106115288719513) (lf 139104127639757) (lf 106115288719513) (lf 106115288719513))))) (node (node (node (node (lf 141841429446674) (lf 101716973658265) (lf 138554371571884) (lf 141841429446674)) (node (lf 7969714099905612644488) (lf 35738356162593) (lf 3293455) (lf 7969714099905612644488)) (node (lf 56628540137507) (lf 1053955576194228418) (lf 3391859) (lf 56628540137507)) (node (lf 106114751766697) (lf 8389369885) (lf 136351925076026) (lf 106114751766697))) (node (node (lf 13691617436) (lf 104466222637210) (lf 679987) (lf 13691617436)) (node (lf 6241394717) (lf 13356277955) (lf 3424567) (lf 6241394717)) (node (lf 128105521160357) (lf 14027448519) (lf 3473789) (lf 128105521160357)) (node (lf 103366442524836) (lf 128658297077922) (lf 128657088397396) (lf 103366442524836))) (node (node (lf 46732801187861) (lf 106115557187765) (lf 1711436585126035516) (lf 46732801187861)) (node (lf 10671579287) (lf 6912811079) (lf 3342661) (lf 10671579287)) (node (lf 129205167022243) (lf 1531274456545771588) (lf 100066832859176) (lf 129205167022243)) (node (lf 101167352037526) (lf 66527500755017) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 100615985488019) (lf 9298023808193998979228) (lf 3350935) (lf 100615985488019)) (node (lf 1368227) (lf 128106595131529) (lf 3514795) (lf 1368227)) (node (lf 15906218149) (lf 136903762026649) (lf 138550545711156) (lf 15906218149)) (node (lf 66524279119913) (lf 15906726091) (lf 66524279119913) (lf 66524279119913)))) (node (node (node (lf 13020446866) (lf 7084382990303170461848) (lf 7449927727) (lf 13020446866)) (node (lf 1269787) (lf 11806208974138999439392) (lf 3375385) (lf 1269787)) (node (lf 100617059377319) (lf 6241787981) (lf 3408249) (lf 100617059377319)) (node (lf 3959857203) (lf 16980353229) (lf 1572928) (lf 3959857203))) (node (node (lf 1695919) (lf 1548349) (lf 206716307046456) (lf 1695919)) (node (lf 10805813403) (lf 1630403) (lf 3522875) (lf 10805813403)) (node (lf 128105521160329) (lf 1071971074416656582) (lf 92369177608216) (lf 128105521160329)) (node (lf 846777897163456660) (lf 1612345848116068390) (lf 2031736) (lf 846777897163456660))) (node (node (lf 117108525670547) (lf 103916399665309) (lf 1958079) (lf 117108525670547)) (node (lf 1318945) (lf 113263121064130) (lf 3162443) (lf 1318945)) (node (lf 1417261) (lf 121510599237781) (lf 126455112319016) (lf 1417261)) (node (lf 35737953558581) (lf 7047028777) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 100066162565266) (lf 34638576148527) (lf 3514795) (lf 100066162565266)) (node (lf 95119098552483) (lf 8560226109437932765320) (lf 3457383) (lf 95119098552483)) (node (lf 4228243495) (lf 136354006106264) (lf 116560447045686) (lf 4228243495)) (node (lf 66524816023577) (lf 1071986469458493610) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 11275534473) (lf 34638576115755) (lf 16040911055) (lf 11275534473)) (node (lf 10537361555) (lf 12953575601) (lf 3162395) (lf 10537361555)) (node (lf 127005875364007) (lf 14832738507) (lf 3506553) (lf 127005875364007)) (node (lf 3691405331) (lf 663585) (lf 138551351017536) (lf 3691405331))) (node (node (lf 10134659219) (lf 68723570860085) (lf 16712016057) (lf 10134659219)) (node (lf 10805813397) (lf 1459208065542299714) (lf 3375425) (lf 10805813397)) (node (lf 1400875) (lf 14027440332) (lf 105563317338136) (lf 1400875)) (node (lf 11437233557518980268054) (lf 16040911015) (lf 138554169589866) (lf 11437233557518980268054))) (node (node (lf 810733705035423890) (lf 106115557138605) (lf 2040001) (lf 810733705035423890)) (node (lf 105563922088092) (lf 12101532530700077023300) (lf 3424597) (lf 105563922088092)) (node (lf 7315267629) (lf 118761551593620) (lf 102266661453876) (lf 7315267629)) (node (lf 35737953558553) (lf 136904835670185) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 84122774184073) (lf 12953575583) (lf 3195149) (lf 84122774184073)) (node (lf 94569275629730) (lf 1663051) (lf 3457387) (lf 94569275629730)) (node (lf 16040452267) (lf 14765605018) (lf 136351656640566) (lf 16040452267)) (node (lf 101717107974297) (lf 7315742765) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 147339658756124) (lf 105016045559963) (lf 1657385143260479536) (lf 147339658756124)) (node (lf 12550627475) (lf 7121298999747529801888) (lf 3457321) (lf 12550627475)) (node (lf 1384489) (lf 14832738501) (lf 3375485) (lf 1384489)) (node (lf 11363464596172608782372) (lf 1892547) (lf 136352864600136) (lf 11363464596172608782372))) (node (node (lf 1220629) (lf 35738221977629) (lf 208915598770268) (lf 1220629)) (node (lf 14832607389) (lf 117111747322053) (lf 3522881) (lf 14832607389)) (node (lf 102816082665643) (lf 5704933395) (lf 128653061865496) (lf 102816082665643)) (node (lf 105015777091735) (lf 1908841) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 3691175955) (lf 7084401006900703232156) (lf 3195139) (lf 3691175955)) (node (lf 2885984291) (lf 110514274869385) (lf 3539287) (lf 2885984291)) (node (lf 15906218155) (lf 581655) (lf 1474612) (lf 15906218155)) (node (lf 66524279136281) (lf 1630363545496281162) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 101715094446217) (lf 12819292335) (lf 3162383) (lf 101715094446217)) (node (lf 30239321546787) (lf 15772262603) (lf 3441009) (lf 30239321546787)) (node (lf 1450033) (lf 6241820749) (lf 116560715481146) (lf 1450033)) (node (lf 101717107875993) (lf 139104127639725) (lf 101717107875993) (lf 101717107875993))))) (node (node (node (node (lf 1335443) (lf 136901614280873) (lf 1957999) (lf 1335443)) (node (lf 7969822190145161576596) (lf 11806208975238779568176) (lf 3326223) (lf 7969822190145161576596)) (node (lf 56628540203047) (lf 5167996997) (lf 3424627) (lf 56628540203047)) (node (lf 105564995961004) (lf 14832804045) (lf 138550948364346) (lf 105564995961004))) (node (node (lf 2211886) (lf 855787295844155546) (lf 24830951474) (lf 2211886)) (node (lf 4093878293) (lf 13624713411) (lf 3522871) (lf 4093878293)) (node (lf 128104447385737) (lf 16040730831) (lf 3506557) (lf 128104447385737)) (node (lf 103366442524820) (lf 1892455) (lf 138552693194836) (lf 103366442524820))) (node (node (lf 10182836931263069331474) (lf 106115557187757) (lf 16980484317) (lf 10182836931263069331474)) (node (lf 12819095707) (lf 6912794691) (lf 3424585) (lf 12819095707)) (node (lf 837765199746654370) (lf 1531274456545771540) (lf 105564391079976) (lf 837765199746654370)) (node (lf 855785096552431766) (lf 57731273269289) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 86871620378770) (lf 1564735) (lf 3416479) (lf 86871620378770)) (node (lf 1400995) (lf 128107668906121) (lf 3359079) (lf 1400995)) (node (lf 15906349229) (lf 136903761928345) (lf 102266795671606) (lf 15906349229)) (node (lf 66524279119897) (lf 16040943819) (lf 66524279119897) (lf 66524279119897)))) (node (node (node (lf 1122313) (lf 1531963) (lf 16040943847) (lf 1122313)) (node (lf 155033018785810) (lf 106115691421881) (lf 3424537) (lf 155033018785810)) (node (lf 127005338443943) (lf 7315497029) (lf 3424633) (lf 127005338443943)) (node (lf 3557187603) (lf 16980353181) (lf 126456722931776) (lf 3557187603))) (node (node (lf 13825851550) (lf 35738222026805) (lf 25233924152) (lf 13825851550)) (node (lf 10537361557) (lf 1663171) (lf 3277117) (lf 10537361557)) (node (lf 6789194545579406164104) (lf 5436448841) (lf 98966247473176) (lf 6789194545579406164104)) (node (lf 1499191) (lf 16040927463) (lf 2064508) (lf 1499191))) (node (node (lf 117110136283283) (lf 139100906021045) (lf 1949886) (lf 117110136283283)) (node (lf 4362346525) (lf 126457260597442) (lf 3244363) (lf 4362346525)) (node (lf 3288703019) (lf 121510330671253) (lf 128654135607336) (lf 3288703019)) (node (lf 31339772813337) (lf 136904835915977) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 13745439023113) (lf 12953575611) (lf 3547567) (lf 13745439023113)) (node (lf 99517145063587) (lf 8560262138234951729288) (lf 3506535) (lf 99517145063587)) (node (lf 12819243183) (lf 14832722075) (lf 1490998) (lf 12819243183)) (node (lf 66524279021593) (lf 1941613) (lf 66524279021593) (lf 66524279021593)))) (node (node (node (lf 13423018121) (lf 94902964506261946789871642) (lf 16040911023) (lf 13423018121)) (node (lf 12550643867) (lf 12953575585) (lf 3195163) (lf 12550643867)) (node (lf 819750800968704162) (lf 15906480331) (lf 3539321) (lf 819750800968704162)) (node (lf 3959840803) (lf 6241787937) (lf 1638472) (lf 3959840803))) (node (node (lf 10403094675) (lf 68723570860077) (lf 16711884985) (lf 10403094675)) (node (lf 14832378013) (lf 1459212463857246274) (lf 3408193) (lf 14832378013)) (node (lf 58827831877675) (lf 14027423944) (lf 109961363914776) (lf 58827831877675)) (node (lf 11437260579666835849238) (lf 15503777959) (lf 138555109113976) (lf 11437260579666835849238))) (node (node (lf 954848893111279762) (lf 106115557138589) (lf 16913465536) (lf 954848893111279762)) (node (lf 105563922088088) (lf 12101532530700077023240) (lf 3359063) (lf 105563922088088)) (node (lf 11879686315) (lf 120960574849172) (lf 105565196386356) (lf 11879686315)) (node (lf 66524816023607) (lf 136355080093896) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 119307280507029) (lf 12819325111) (lf 3244301) (lf 119307280507029)) (node (lf 98967322140834) (lf 181424519471170) (lf 3285391) (lf 98967322140834)) (node (lf 12819226791) (lf 14765605018) (lf 138550679928886) (lf 12819226791)) (node (lf 136901614297269) (lf 8389501005) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 1417373) (lf 103916399583387) (lf 1657385143260282928) (lf 1417373)) (node (lf 837756402579759250) (lf 4765294659) (lf 3391797) (lf 837756402579759250)) (node (lf 89464347826477860678582280) (lf 15906480325) (lf 3391869) (lf 89464347826477860678582280)) (node (lf 11363464596172608782356) (lf 1892515) (lf 138551887888456) (lf 11363464596172608782356))) (node (node (lf 29138736029715) (lf 68723839311925) (lf 208915598770236) (lf 29138736029715)) (node (lf 8117414157133615939732) (lf 112163609419970) (lf 3547567) (lf 8117414157133615939732)) (node (lf 129204361732267) (lf 680003) (lf 136349643374616) (lf 129204361732267)) (node (lf 105015642742935) (lf 8121032807) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 87421443301523) (lf 9298023808194401697964) (lf 3219847) (lf 87421443301523)) (node (lf 11476967587) (lf 119310502125705) (lf 3318163) (lf 11476967587)) (node (lf 11879686309) (lf 188021991850006) (lf 126455917625396) (lf 11879686309)) (node (lf 35737953542185) (lf 1630363545496281130) (lf 35737953542185) (lf 35737953542185))) (node (node (lf 119307280490633) (lf 12819292319) (lf 3211535) (lf 119307280490633)) (node (lf 30239724216359) (lf 13893198019) (lf 3457393) (lf 30239724216359)) (node (lf 4362477615) (lf 8389369941) (lf 1523770) (lf 4362477615)) (node (lf 136901614297257) (lf 138554371817676) (lf 136901614297257) (lf 136901614297257))))) (node (node (node (node (lf 1597587) (lf 136901614280857) (lf 7449960551) (lf 1597587)) (node (lf 7969822190145161576584) (lf 11806208975238779568160) (lf 3522835) (lf 7969822190145161576584)) (node (lf 10846928735012546469922) (lf 7315497035) (lf 3252619) (lf 10846928735012546469922)) (node (lf 105564995961000) (lf 16980353237) (lf 109964048269376) (lf 105564995961000))) (node (node (lf 1433759) (lf 103366643761306) (lf 2039929) (lf 1433759)) (node (lf 6241361941) (lf 1614019) (lf 3359035) (lf 6241361941)) (node (lf 101716705222793) (lf 13893198023) (lf 3539325) (lf 101716705222793)) (node (lf 101167217803412) (lf 1612349146718330950) (lf 1884262) (lf 101167217803412))) (node (node (lf 99516071190675) (lf 106115557187741) (lf 16980353213) (lf 99516071190675)) (node (lf 12819095703) (lf 127007083520195) (lf 3457353) (lf 12819095703)) (node (lf 1053937981860438178) (lf 1531270608053633044) (lf 109962437656616) (lf 1053937981860438178)) (node (lf 104465886920854) (lf 8121032777) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 100065759912082) (lf 35738356244535) (lf 3449251) (lf 100065759912082)) (node (lf 1351717) (lf 8560262142083443769540) (lf 3408231) (lf 1351717)) (node (lf 8707709976289488486564) (lf 136354006204616) (lf 105565330604086) (lf 8707709976289488486564)) (node (lf 35737953443865) (lf 131407411765419) (lf 35737953443865) (lf 35737953443865)))) (node (node (node (lf 40134926082057) (lf 34638710399027) (lf 16040943823) (lf 40134926082057)) (node (lf 155035032059931) (lf 12953575613) (lf 3490073) (lf 155035032059931)) (node (lf 127005875314855) (lf 14027432139) (lf 3449251) (lf 127005875314855)) (node (lf 3959873587) (lf 1135028616360984732) (lf 128655746220096) (lf 3959873587))) (node (node (lf 5570207763) (lf 35738222026797) (lf 206716307046456) (lf 5570207763)) (node (lf 12684861595) (lf 46734412128323) (lf 3309885) (lf 12684861595)) (node (lf 8560118005452542083208) (lf 663629) (lf 100065759117336) (lf 8560118005452542083208)) (node (lf 11437260579666835947558) (lf 15638257831) (lf 128658296356966) (lf 11437260579666835947558))) (node (node (lf 117110136316053) (lf 139100906021037) (lf 2072825) (lf 117110136316053)) (node (lf 4362346521) (lf 126457663250626) (lf 3342667) (lf 4362346521)) (node (lf 3288703013) (lf 120960776315076) (lf 138549740404776) (lf 3288703013)) (node (lf 66524279136309) (lf 136904835915945) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 10330428900450345598996) (lf 12953575607) (lf 3383707) (lf 10330428900450345598996)) (node (lf 99517413499043) (lf 8560262142083443769480) (lf 3539303) (lf 99517413499043)) (node (lf 16040468655) (lf 1802442) (lf 126456051843126) (lf 16040468655)) (node (lf 106115288719541) (lf 8389501035) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 13423149193) (lf 11584834534455804051498) (lf 1076488969238724782) (lf 13423149193)) (node (lf 10671579283) (lf 12953559225) (lf 3277083) (lf 10671579283)) (node (lf 1035923583082487970) (lf 14027432133) (lf 3187075) (lf 1035923583082487970)) (node (lf 3959840787) (lf 193520221159456) (lf 126457259802696) (lf 3959840787))) (node (node (lf 10403111059) (lf 68723570860061) (lf 136904768684216) (lf 10403111059)) (node (lf 12684861589) (lf 117111478853827) (lf 3440961) (lf 12684861589)) (node (lf 58827831894059) (lf 696403) (lf 1245208) (lf 58827831894059)) (node (lf 11437260579116744491030) (lf 131407143297191) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 1237015) (lf 139100905971885) (lf 3162371) (lf 1237015)) (node (lf 105563922071704) (lf 119310502125765) (lf 3424599) (lf 105563922071704)) (node (lf 11611234469) (lf 680007) (lf 109963242962996) (lf 11611234469)) (node (lf 31339772715033) (lf 136355080093864) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 101715094462601) (lf 12819325103) (lf 3260685) (lf 101715094462601)) (node (lf 98967590576290) (lf 13893214411) (lf 3375473) (lf 98967590576290)) (node (lf 16040452263) (lf 1654938) (lf 105565599039546) (lf 16040452263)) (node (lf 106115288719529) (lf 8389500973) (lf 106115288719529) (lf 106115288719529)))) (node (node (node (lf 1679517) (lf 105015911211163) (lf 1657385142991847472) (lf 1679517)) (node (lf 2214830101) (lf 5033730115) (lf 3424565) (lf 2214830101)) (node (lf 92919941079177) (lf 15906611405) (lf 3416479) (lf 92919941079177)) (node (lf 103916265447573) (lf 1925315) (lf 1736788) (lf 103916265447573))) (node (node (lf 46732801122323) (lf 68723570810909) (lf 208915598639164) (lf 46732801122323)) (node (lf 10805829787) (lf 116561924366530) (lf 3178821) (lf 10805829787)) (node (lf 102815948431523) (lf 1744981) (lf 138548666662936) (lf 102815948431523)) (node (lf 104465954168998) (lf 7047274569) (lf 104465954168998) (lf 104465954168998))) (node (node (lf 100615582834835) (lf 9298023808194401697948) (lf 3227907) (lf 100615582834835)) (node (lf 1351843) (lf 128107132035269) (lf 3408225) (lf 1351843)) (node (lf 12685025453) (lf 136903762026697) (lf 128654940913716) (lf 12685025453)) (node (lf 35737953542169) (lf 1630363545428901930) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 119309428007061) (lf 7084410014100092207262) (lf 3244303) (lf 119309428007061)) (node (lf 56628540153895) (lf 15772278987) (lf 3482023) (lf 56628540153895)) (node (lf 4362477613) (lf 6241820701) (lf 126456320278586) (lf 4362477613)) (node (lf 136901614297241) (lf 138554371817644) (lf 136901614297241) (lf 136901614297241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169a2dbc0ad0045 0x15522dcc5ab077a 0x15422ddc1cf03aa 0x16f62dd856703c2) (w 0x16822dfc1c90346 0x7842b345c1877a 0x17161de84288b87 0x14822e3c04f06a5)) (q (w 0x172e21d85c988ce 0x11f22e6c47d0049 0xc012845b0a32 0x174608181050b9f) (w 0xdba2e9c23d0879 0xfe401145d585fe 0x13941d343f987f6 0x11bc28484288baf))) (q (q (w 0x176e29484a08bb3 0xe7c2eec3a10015 0x115e22b80028bbf 0x11ca2f0c4070751) (w 0x11f422ec01b08ba 0x11f6207802c88e7 0x8a2f1c2fb0045 0x8a128c251049e)) (q (w 0x1640d845e58716 0x17a604d83708bcf 0xd1206bc0d70191 0x13fc27545eb8076) (w 0x17b602d85d089d7 0xb22f7c51f0a15 0x17ce13c85f184ee 0x8a2fac0990059)))) (q (q (q (w 0xb20adc31502b6 0x145c25f45f785ee 0xc1417a82b30996 0x94c011429f853e) (w 0x17e629484e4860b 0x17ee0c582330335 0x12722fec1f50385 0x11ac26445ef8bde)) (q (w 0x11be23784a688d7 0x10da253c50f09f5 0x147c26844c9840a 0x1806285842c8bff) (w 0x1346268846588ca 0x702232c4650939 0x147c28e460383de 0xdda302c50b0a3b))) (q (q (w 0x11a424d460785fe 0x126e118843e88d3 0xea2304c1f50381 0x88a305c51109d6) (w 0x146424a460d849a 0x13261e984c8892b 0x183e286850f096d 0x1432249c5170925)) (q (w 0x14a4259446788ce 0x138c24744b38942 0x127628f849c891f 0x134a308c1750059) (w 0x172424f46138b92 0x185604d82288b93 0x86230bc09b06ed 0x118c24246198466))))) (q (q (q (q (w 0xb0c1d34463804a 0x135230dc3bd090b 0x143c26b44d58a52 0x10761f6841c89af) (w 0x131a30ec5ff0a15 0x142c21444c789fe 0x1886209802c8c3f 0x15221c6c38d0bc9)) (q (w 0xafa2f2c5950796 0x7dc0df46238636 0x97c00e825c83ef 0xa9418882be84bb) (w 0x132e28b84ca84bf 0x10fa312c0410339 0x116422b4627847a 0xcdc020834488af))) (q (q (w 0x11662e5850c8083 0x66a286c4710035 0x172e0f0818b045a 0xbd22ecc5d909c9) (w 0xc1e1ef83dd060e 0x106427b85290bad 0xd721eec2c30662 0x11cc01243df80b2)) (q (w 0x116e28c845a88e7 0x122a246c4a70919 0x6c2245c4a10a52 0x1082250c05904ce) (w 0xcc420c44a78662 0xd1430984408a33 0x12ea220c33706fa 0xc0c1bb446d88da)))) (q (q (q (w 0xbd426584708977 0xcdc1a242f58036 0x132e19b834288e3 0x10fa2ebc1810835) (w 0x1c1d146298456 0x13441a2462b800a 0x13a628784e889a3 0xea2251c50f0945)) (q (w 0x1340d4462d81fe 0x18c620383a68c5f 0x146a27bc52909ed 0x8cc21f45f98bf2) (w 0x1c04d84ba8c67 0x18d61f7843a8977 0xd72270c4e309c1 0x116421444e38586))) (q (q (w 0x11fe23f802488b3 0x17b60d885ed035d 0x18de214861d0685 0x129227ec4ff09f9) (w 0x128c0d844a5897a 0x143c26246398a42 0x18ee06f83a2898b 0x62431381cb0c71)) (q (w 0x18e61f483768c4f 0xd0a269c50f09a5 0x1aa31ec43b0c26 0x18fe04380890066) (w 0x1134320c26d08a9 0x191615283028c87 0xb223dc51708f5 0x6242b2451784e2)))))) (q (q (q (q (q (w 0x9ec01646478316 0x192e05780228c93 0x1092326c2730059 0x99c0d745038a06) (w 0x2dc02a464f831e 0x106205bc1a70346 0xcc420383bf07de 0xa5c14781be8ca3)) (q (w 0x7c00e84008ca7 0x195e08881c68cab 0xffa32cc10f037d 0x13e21fec3fd0042) (w 0x106c1ffc43d0a3a 0x139627b84e48cb7 0xd9404344f78832 0x44040465d8022))) (q (q (w 0x3de06e80f68cbf 0xa260c5070981 0xffc20c445b88b6 0x19861f7843c87ff) (w 0x8fe1c1823f087d 0x13c223dc47b0049 0x143c24f44f18a3e 0x198e04c8222893f)) (q (w 0x10b2332c0110111 0xbaa333c52108ce 0x13fc2794669823e 0x13fe0e685e689e7) (w 0x98a335c2ff0655 0x98e05d838f0042 0x19b606781df050d 0x19be07680f1028d)))) (q (q (q (w 0x3da322c3110c89 0x82432e40f782ae 0x19c6203861a8cbb 0xa22fc45f0005) (w 0x11dc00d400388c2 0x11d623a801a88c3 0x9200dc4790035 0x120c01244778902)) (q (w 0xc62438030804b 0x109223cc5010849 0x12f424844258a0a 0x120e25e84aa8903) (w 0x11e2018c4bd0061 0x147c25444798a52 0x124628f8502890f 0x117a212c50f0849))) (q (q (w 0x13d4230445f8a0e 0x11de27a847688c3 0xa012c4dd0049 0x12c400d40038962) (w 0x6bc25982848037 0x63c13381d101fe 0x33c0f3828a8953 0x12c61e684368957)) (q (w 0x58407944bd86be 0x13426ec1a7034a 0x15b40ff853689eb 0x140e319855a8a03) (w 0xd3a27ac00509e9 0x16a2282c3530172 0x744297450787de 0x74c295450f83ce))))) (q (q (q (q (w 0x68a287c50f0a86 0xf242d5451f81be 0x19ce15b82e88a53 0x19d6198800f05a9) (w 0xe7433bc39b0015 0x19ee20383da8cf3 0x14aa33ec39d0015 0x14ba33fc1db03b2)) (q (w 0x19fe33f854303da 0xfaa340c32f08e5 0x63c0d7413d827a 0x15040e785428d07) (w 0x7640f185508a87 0x78c2aa41d98a86 0x7842a045438a8a 0x12a22a1c54303d2))) (q (q (w 0x77414244a98302 0xcc42cc45458302 0x3a6074819a8d0b 0x1172343c1810509) (w 0x1092344c37f06f6 0xfc1a3468b866e 0xce415783428d1b 0xcec01f84d0855f)) (q (w 0x143434482af08be 0x17fc23d847f0b9a 0x116a19cc42d0a16 0x14b2157c50d055e) (w 0xabc2e64343819e 0x33c14342af88f6 0x25c005468f8462 0x1a4e19b84908d23)))) (q (q (q (w 0x1a56056803500a5 0x106234bc2b70015 0x19e2196c32d07e2 0x8b433646998092) (w 0xa8c16c82bc8cdb 0x151611685448d37 0x12c234ec44506dd 0x18c0e044b186ca)) (q (w 0x1a861be859e8d3f 0xd422e4c5c90339 0xc3420c46a3870e 0x1a541aa432f865e) (w 0xa9418882bc8d4b 0x79c06782888d4f 0x8d41fb843c83cf 0xad4260847487ef))) (q (q (w 0xe0c11b843e856b 0xe041fa843a8d53 0x1aae1fb86a90a1a 0x149a0efc1df0c49) (w 0x17bc0ce44838906 0x6c40b581b28bdf 0x18960fa81be82d7 0x11ea356c27d00c9)) (q (w 0xf2420f416b82d6 0x8c425446af8302 0x88c0ac82288d63 0xa8e15182ce8d67) (w 0x96612b82590045 0x6d22e7c2c50b9d 0x129408e80710506 0x136426d84690902))))))) (q (q (q (q (q (q (w 0xb0c1e2800f07be 0x146a08ec0ff00b2 0xb0c31841b588f2 0x11a623584b88507) (w 0x29605480a508e1 0xa1c051809f08e1 0xc2c265409f814a 0x28414240a38612)) (q (w 0x99422640a18512 0x2a623c8508814b 0x6a2184c4a50365 0x12b2146c1a7051a) (w 0x172421e430b88c2 0x12061e7843688c3 0x334216860f050d 0xfc018423b8476))) (q (q (w 0x66c0a782848063 0x9dc110414f8472 0x3a611c80e8894b 0x124211cc24d0351) (w 0x196a0c9c1930676 0x45a256c181047a 0x5d408b44b982ee 0x71c0fc806489b3)) (q (w 0x136e207844c83f3 0x192265c37d0995 0x18741a346b58186 0x1be02c806e868f) (w 0x3ca30ec23d0885 0x1ade0d281a9040a 0x27235cc1570289 0x57c0c246bb815e)))) (q (q (q (w 0x1afe1b080528d7b 0x11ca18ec31d0579 0x12a42a946c182fe 0x15042ae85510aaa) (w 0x1b16203855e8d87 0x1b1e0c481cb035d 0x6460c9819108bd 0x64e18f80bb0045)) (q (w 0x4a364c01305d5 0x1432365c205040e 0x10ec21f83f5046e 0x9dc208844c8d9b) (w 0x92412580228d9f 0x702369c1a30da3 0x88236ac1c309b2 0xaac16746d7849a))) (q (q (w 0x1b6e02783508db3 0xaf218ec2a70639 0x147431a46dd854e 0x1b7e328837d09f2) (w 0xafa370c09b06e9 0xdf431a46e3854e 0x18f61f7863c8dcb 0x89a373c23d0339)) (q (w 0x176433846e98136 0x69c01980b68bb3 0x19c6180836e816f 0x1b02375c2310879) (w 0xcdc31b46c182fa 0x13fe0c484fe8ddb 0x19920fbc26f03ed 0x1bbe1018361009e))))) (q (q (q (q (w 0x6fa378c03706e1 0xd841a846f38212 0xc2e18582408deb 0x3ca37bc24d0891) (w 0xc2427740f381ba 0x13be119843c8613 0x10ea37cc23308c1 0x9d40df46678cce)) (q (w 0x1ad601b86b48df7 0xc8e176832305e1 0xa0a35cc0dd0d71 0x7740744283877e) (w 0xf0e1e185d881d3 0xb208ec1d10239 0x9f432441d182ee 0x1b7e36f85a88bb3))) (q (q (w 0x6fa37ec179082d 0xc6c1c746ff8216 0x97c1bb836f0162 0xc8418783328e03) (w 0x2c418c838e861f 0xc66187837706de 0x1a3a190c6c50ab9 0x154c362c1d304ce)) (q (w 0x1c0e2aa85510a5a 0xe3a382c0370139 0x2c404e4707803a 0x1b0a384c37706de) (w 0x1b0e2aa85530462 0xcdc385c1b50875 0x1c3e18983028e1b 0x1c462a9818f0aa1)))) (q (q (q (w 0x195e04b86570015 0xe2093c1270025 0x9cc28b4713818e 0x4ce09981668a2f) (w 0xdc2008c01106d1 0x30c3824715818a 0x1c5e20a844c8e0b 0xeae07f83c50755)) (q (w 0xf161d081710289 0x99c38cc1d50bd9 0xf161e283ea8e37 0x4a38ec0b10e09) (w 0xf3417582e706ca 0x5940b181aa8e3f 0x1c8605d82608357 0x8a391c1630351))) (q (q (w 0xee2392c389070a 0x25401147278592 0xcdc054842c8e53 0x1cae02486f48153) (w 0x165a396c13f0441 0x16842a585390dde 0x91401146ef8aba 0x3b40d14247848e)) (q (w 0x79e0c081e68e5f 0x7da398c27b0e2d 0x76c2b341f7821e 0x75429741db83d6) (w 0x10da0edc1db0a66 0x1cce1e9835f03fa 0x1cd60ff81fd0025 0xdc41b780950bc5)))))) (q (q (q (q (q (w 0x95612a83048bc7 0xbfc0c383fd02cd 0x70a182c02b0046 0x9d42264737821e) (w 0x2ae05580d28e73 0x183c217473b8102 0x44c13d81be8c1f 0x1bfe0f886fe8227)) (q (w 0x4c4097815d0309 0xf2430781e6825f 0x6160f8873682bb 0x1962307c1810cb5) (w 0x8f4143465983e2 0x9f403081c48cb7 0x1c9e2098726838b 0x7ec0e2473787a2))) (q (q (w 0xd4c28280528e7b 0x1d0613e802c8e7f 0x13bc241c4830431 0x19d429f47438466) (w 0xbae12f82ea8ceb 0x1132343c1e90d0d 0x11940ce440d881a 0x1732232c3550076)) (q (w 0xdc035426b84d6 0x86c224406b8186 0x94422440c386e6 0xc12061c0c305ee) (w 0xbdc06f86dd07a6 0x87c10d809506de 0x30c320826d06e2 0x6a410180548187)))) (q (q (q (w 0x8140d143058346 0x1906102872e86e7 0x10ba397c4290b55 0x2741ba47458a86) (w 0x1400482bf003e 0xdd6061802904be 0x11523a3c3370af5 0xd1c214474984de)) (q (w 0x157c1418556868f 0x1394328474b8aba 0x18660c586188e9b 0xdc23a7c2e106a1) (w 0x1415e801f013a 0x1d4601480c30012 0xd443a9c0ad0139 0xb84014800506e2))) (q (q (w 0x30e06183750ea2 0x16b42c582310cc1 0xdd628e857d0b52 0xaf23a8c25f06dd) (w 0x1d4c00f874f8e9e 0x240028371013a 0x156a004c0270ea2 0x1d5621e857d0466)) (q (w 0x162a3abc5070b59 0x2401647598302 0x156a004c0c30e2a 0x17c23adc58b047a) (w 0x2600480c30e2a 0x30e00f802104c1 0x2a130c5070879 0xd43a945f1854e))))) (q (q (q (q (w 0x170e2dd85c28ea7 0x170c2b981cb0b21 0x17c604d85f08b87 0x2a3aec0ff0bc1) (w 0x3d40b3475f8136 0xc44152874e8ec3 0xdc4062875306de 0xdc032474f8ea2)) (q (w 0x156c0e7856c806f 0x1d96019800a8ec7 0xdc23b3c2a50015 0x1d3c00485f18be2) (w 0x1d3e015827e8013 0x6ee04181bb0111 0x1da60c5822d0431 0x1dae2c382830b19))) (q (q (w 0x12c12e81670045 0x62c3a1404b809a 0xdf433085a28e87 0x4f41e2476d887e) (w 0x1d4c1b8417982f2 0xdbc35382e106a2 0xdbc17f802c878b 0x1dc62f4800a8edf)) (q (w 0x2723b9c6d10351 0x16b23bac0b1018a 0x1de628e87778876 0x1dd41bb477b8a16) (w 0x97c3bfc0070efb 0x1e0e00487818c46 0x1e162cf86ed0b55 0x27431583cd08a9)))) (q (q (q (w 0x9c138864506ee 0x1e0c1c383890056 0x19141bb47878012 0x1de23c4c029018a) (w 0x187e30f87798eae 0xde41dd878b8b56 0x59c2fe825c8f1b 0x38c07280df00ca)) (q (w 0x61c0dd83a30c56 0xf34229827f01a6 0xb8c3c3878d07a6 0xd341c4831b057a) (w 0x2439283870692 0x1df2072c7830f12 0x240728007054a 0x16c4254854e81cb))) (q (q (w 0x6ee2c285750b26 0xaf2152c0390015 0x12a618d86a70efe 0x162a3bfc2550349) (w 0xb23c1c57d0936 0x11f623e87878cd6 0x15523c6c27d04f6 0x11523c7c2330462)) (q (w 0xdb401c4791870e 0x2240bc800b00d2 0x6ea0bcc0d304fe 0x31415241bb845a) (w 0xe842198179018e 0x5e63c687910712 0x5e4139827108f9 0xb8c170831b0d36)))))))) (q (q (q (q (q (q (q (w 0x1e0415b834d05be 0x39600480e50952 0x1b8a0bcc5030af9 0x7ac0ae42a58636) (w 0x167414185b082bb 0x18d42c044a98b66 0x1e060f881a68dc7 0x6a40d181f300a9)) (q (w 0x1e4631a855e8f1b 0xc043be47938c66 0x1b0c2b1477d800e 0x12b620384ac8d87) (w 0x223cac3ef0ae1 0x1d7c11347978c46 0x19ae207866a8f33 0x9dc1dd847d0f15))) (q (q (w 0x1a6c15e82df04f2 0x3941c3831b06f2 0x1e623cbc0090f2e 0x1b443b9815701de) (w 0x1e5e15387968f33 0x59a3cdc7630855 0xdda3cec17102da 0xe8c09f81670436)) (q (w 0x9dc13681870c76 0x16a433d85a68c77 0x10ec3cfc52309e6 0x1d5c31d85ad05e6) (w 0xe1c39283d3079a 0x3941bc82bf057a 0xafe004831b0f2e 0x18ee13b827908f9)))) (q (q (q (w 0x18ea30bc6170015 0x39434d82bd05be 0xa9c15f80090636 0x396133858a8013) (w 0x1bb215fc57d0ada 0x16b42d5859f0d42 0xf1401486448c77 0xe1c311479786de)) (q (w 0xaf418d836e8f43 0x1e5c12f42bd8d4e 0x170c2a847a386de 0x191c38845bb8b76) (w 0xdc401a85dc8b87 0x1c4604b85dc8c8f 0x1e2a311c6230ea1 0x188c3cb87a586f2))) (q (q (w 0x5640d447a78776 0x1ea6194864482b3 0xeec3c586a10b59 0x1eb607881a28f57) (w 0x1ebe22687a906dd 0x6fc0e381fb006d 0x1d542d6410b8216 0x1d5c214850b0a3a)) (q (w 0x1d56085802c83f7 0x142c28e81790b59 0xb23d9c4290f63 0xe841f283770d22) (w 0x11343dbc4110f6b 0xb7c16c80090cd6 0xb663d3839907aa 0x1e9e1a8804d0bb9))))) (q (q (q (q (w 0x14ba09ec4110279 0x156c0e7c1cf03ca 0x1eee0c7856c8f73 0x1e841e287a10ea1) (w 0x17bc215475185b2 0xa432386448bdf 0x97c35382e10d46 0xb643d0875106de)) (q (w 0x191e3ac854885b3 0x29c31b47518836 0xb0c1d540a7868e 0x15bc1e18570868f) (w 0x24401146378ad2 0x107c0a984188eb3 0x1e860f881a282a7 0x15ee2c2837d0af5))) (q (q (w 0x1ef612a82010345 0x164a3dfc6ed0b11 0x13e420d41bb8376 0xb843d387968f83) (w 0x69c06f84dc8f4f 0x1ac42b647c383ea 0x169c3e2c5490b16 0x15f43d3834d0f86)) (q (w 0x1e9e15e85ad07a6 0xe843b284330da9 0xd442be85a70f8a 0x1e5e1e982e10f2e) (w 0x1f1e22683e50f51 0xe8408b8433037d 0x12b42ad413d827a 0x1d5c2d485490b16)))) (q (q (q (w 0x169c1dd87c5027a 0x1e5c39287c70afa 0xf4c00486230f4e 0xaf422985ad05b2) (w 0x113c16c413d85b2 0x4f41e682bc895b 0x1d4a09ec2d9095a 0xdbc1b886450052)) (q (w 0x12b62fc863485b3 0x183a2fcc6370ae5 0x1de43e04623880e 0x16a435084070302) (w 0x169c2d685490b16 0x50c11446378eae 0x8c122872c8287 0x1e5e11e8660848b))) (q (q (w 0x19e23d3c1890ad9 0xc4439447c18136 0x982188c36f06e2 0x93c3ab85ad0f3e) (w 0x4f42f485dc8e53 0x17c439683108f3f 0x1522396c13d0012 0x13a42d3856d0c5a)) (q (w 0xe74394462d8a42 0xdbc2f8831105e6 0x4f43cf872d0456 0x4ec1104729854e) (w 0x93e12784488e5b 0x163a072c0e50af9 0x91c112476b8ed6 0xe843af86b2844b)))))) (q (q (q (q (q (w 0xadc09e878b0e4a 0xde400483bb07aa 0x1e0a3c5c729070e 0x3c40d3479f8a3a) (w 0x264367847c8f8f 0x16b431684428f93 0x4fc110822b0382 0x1f2401b87570746)) (q (w 0x1acc04c80d30112 0xb8c16f82b707a6 0xd241bc83bb0dba 0xe1c392834d0712) (w 0x113420284530866 0x1ca418d869b0012 0xa9c09e40378f16 0xa943944037806e))) (q (q (w 0x2641bb4037806e 0xeb4226413d805a 0x260048037054b 0x88c1138171028d) (w 0xddc18986d1006f 0xb7e010870682e3 0x2a18dc2fd0059 0x13c1b543ad85fa)) (q (w 0x138a1b5c34f06aa 0x1afc1a744e3866e 0xc4c1c7462d86aa 0x88c1bb87250176) (w 0x1a6e04d85e90d66 0xdbc04a82f90045 0x5c42f442f986e2 0x1c941aa41718136)))) (q (q (q (w 0xeb61d6836e8d7f 0x1acc124809b0f19 0x1c941b84707803a 0x78c0f6852c8e53) (w 0x14602886be83c7 0x7b639487250d49 0x183a35fc3610b8d 0x1a1420c460f8462)) (q (w 0x1e2e28c85968d0b 0x13c427e83db0d09 0xd521edc50b0a22 0xd8434a4685809a) (w 0x55c07947c986aa 0x1f2e062802c81e7 0x11223e6c39f0015 0x65c2e747cf84b2))) (q (q (w 0x178e39285e28fa3 0xb404c86b30e51 0x1f5607881668fa7 0x1c4e34d87130059) (w 0x10a23ebc2490f59 0x78414247d98776 0x62c23c47db845a 0x1f7e1b086da8fbb)) (q (w 0x14fa3f0c2f90ee1 0x126e29885330936 0x1c923f1c7d70e49 0x57c09647e58356) (w 0xd841a7415f82c2 0x1fa634a83508fcf 0xba23f5c40b0b99 0x1a843c142e986d2))))) (q (q (q (q (w 0x14600e80508fdb 0x18e604d86390dd1 0x16b22fdc5fb0e05 0x1d4c1aa479f8f3e) (w 0x10f63c7843c8fdf 0x15c43f8c0cf00dd 0x8623f9c58f0a76 0x14fa3fac56d01ca)) (q (w 0x1fde2c985750fe2 0x162c2b687f10a6d 0xdc23fdc03b0ff3 0x3143a947ef8fde) (w 0xdda3fec37106aa 0x1a6c00543138626 0xb9409647ff84f2 0x241f5835301ee))) (q (q (w 0xb94171835281ef 0x69407b8163025a 0x1d24148828f0232 0x11540028183089a) (w 0xe243928753013a 0xf541eb85d506ee 0xbfc207802b0052 0x200616f85d481ef)) (q (w 0xac1f583a1028a 0x51607b82ff081e 0x100a401c31f06dd 0x3dc0a288031002) (w 0xde43bb40f785fe 0x142c28e87fd0eae 0x1e941b741458852 0xeec0a2844d0652)))) (q (q (q (w 0x51607b83fd0012 0x3de0a280f70f55 0x1fba0a2c51708a9 0x8040bc43c5878a) (w 0x8ac1bb80bf0536 0xf94285851d087e 0x10a41bc87250306 0x1134208802d0776)) (q (w 0x57c172834e82f3 0x3e430584288a2f 0x60c0b382970a2e 0x2c011800901d6) (w 0x24417d83e107ce 0x19c41b8836f012e 0x1014208802d02f2 0x5142d383bb089a))) (q (q (w 0xf5c1ea80f708aa 0x31422640918b5a 0x5e6138844c81d7 0x51607b81450899) (w 0x11620c1c2730899 0xf143ab83bb06f2 0x3dc0a28417004e 0x1a4a048c5ad0122)) (q (w 0x3de2b6859f031e 0xe9a100c2010efd 0x11d426082b3053a 0x8d421d863b07ea) (w 0xb441dd843f046e 0x169c2be86a10a3a 0x1444275850b080a 0xf5404881450fb2))))))) (q (q (q (q (q (q (w 0x31c04340918b5a 0x192422640878182 0x31e0c7871a8183 0x1b8a0a2c7490899) (w 0xf0c2c042378f26 0x105a14bc57f0af2 0x19214ec029004e 0x19c438843e183e6)) (q (w 0xf9e1c38371078a 0x1e8222cc5d50bb1 0xe34223847581e2 0x11343ce827e8983) (w 0x4ac174451781e2 0x2c0d481a3008e 0xa419986d9073e 0x3c400483a10a2e))) (q (q (w 0xe341c58445088e 0xbec1f187ce8257 0x4ca095c12b06de 0x1f6c073821702f6) (w 0x156c0c585cb045a 0x111c2be81338b16 0x121c24e838d088a 0x142c226845904ca)) (q (w 0x2443ec851508da 0x111c132813282f7 0xe341fd8133889a 0x156c3b4858a85d3) (w 0xafc17483710116 0x121c24e817b0afa 0x1f6428a846d0a16 0x1164226417b8122)))) (q (q (q (w 0xf540bd812b0982 0x244228809107ce 0x5ee0e481a28257 0x1342174c39f0f69) (w 0x63c0d4856b0076 0x103c17443e78846 0xd3a095c12b0822 0x58432542e98f92)) (q (w 0x4ae09583d682c3 0xd0e3ed83430511 0x1274243846d0265 0xe34214850b0a2a) (w 0x4ce1dd80910afa 0x1c17e809d06ed 0x9f422642fd8052 0x145e13d844c88b3))) (q (q (w 0x4e42d085cf0c61 0x1f7410b8341005e 0x121c28485ef0b52 0x10ac28884eb0a16) (w 0x85e0548558805f 0x4ce04884510265 0xba2acc0290e9d 0x162c3ed817d045a)) (q (w 0x11b43c285bb042e 0x15aa017c4290a2a 0x4ca2b5c5a10bda 0x1122099c091088a) (w 0x18ac35d809d0caa 0xafc017457f88b2 0x170c3fa402f8b86 0x15f4215850b090e))))) (q (q (q (q (w 0x2a42c445818b76 0x16042be8217045a 0xba42bf85c30b76 0x1e8c1b884510116) (w 0xf5404883bb0266 0xcdc2b541338256 0x142c15f84910542 0xf9c21485090bb6)) (q (w 0x1e140bdc17b0afa 0x1e841c383790776 0x2441c6825701e2 0x14c210bc13307ae) (w 0xa862bb85650fe2 0x15bc2c687f10ddd 0xafe17983ed0cf6 0x17842b7864f0b19))) (q (q (w 0x67c35e812d01f2 0xa8415f84490342 0xb9401d81db0fe6 0xd543ef8027017e) (w 0xeec19f83c5069e 0x1e8c0cc82d10236 0x2a205fc36f06e2 0x46e2be859f0f76)) (q (w 0x123c05f80f70af9 0x144c27884eb0bb6 0x10a428585110a12 0x114410b83710afe) (w 0xf5404883bb0266 0x167a05fc3d70256 0x78411685ef0682 0x14240c587dd0b16)))) (q (q (q (w 0x3de2be855b0852 0x1e1407b825708e9 0xeec1bc8387071a 0x105a07bc3d70122) (w 0xdbc19486fd0216 0xa741eb80f706e2 0x15f207bc12b017e 0x3c40bd402f805e)) (q (w 0xe343c2802f04ae 0x2441dd8379070e 0xbe07b812b07ae 0x7240ed80ab0cbd) (w 0x1d4c03583c50236 0xf5407b802f06e2 0x4ac05f829d07ae 0x1fba017c09108a2))) (q (q (w 0x33c29d4091870e 0x2fe19483028157 0x120a07bc1810685 0x63c11886eb04ce) (w 0x46e1be870c8217 0xdc2017c02f0b55 0xdda095c6710d22 0x1d92099c36f0e3a)) (q (w 0xe843e186d5073e 0x1ac42c5417b83ea 0x15240bd856d08a6 0x14da0cfc57d005e) (w 0x15c03680cb0102 0xd741cb803b001a 0x135c270834505aa 0x148429284d3098a)))))) (q (q (q (q (q (w 0xcdc19884530f06 0x16542cf86a10586 0x67c1e9800d840a 0x162a036c02f0776) (w 0x1524203860f08a6 0x1b43ab83bb0b52 0x1b7c2cf4081805e 0xbc04083d30b2a)) (q (w 0x1b62d6857d00da 0x1a1402687c70e49 0xf4c15e800b0103 0x7d41d0817b073e) (w 0x17640998608833f 0x1920d0c2fd055a 0x18940d3827d009e 0xe8c07180df0bfa))) (q (q (w 0x18ac00480510342 0x7d4036819f07fa 0x1f142be40df805e 0x85e22985ad033f) (w 0xba12bc29d0899 0x6aa10bc0df042e 0xdbc15c8403069a 0x6ae35382bd0012)) (q (w 0xa8628f80e302bd 0xddc08c80270139 0xa843d682ad02be 0x171c00a82a10016) (w 0x20402887250862 0xbc1e982050356 0x37e03680df042e 0x6ac06f8431069d)))) (q (q (q (w 0xbc10b83d3040a 0xc7c201406d80da 0xcdc0c581b481bf 0x15f42ad86a10f06) (w 0x114c2d6815f8b3e 0x67a0d5c02f00da 0x6ec2c241b588a6 0x85e38a83c48377)) (q (w 0x1df419a82cd0f0d 0x9ec13e8217070a 0x1014203844d0b52 0x11740be85cc8543) (w 0xfdc169841f065e 0x147423584fb047e 0xeec27384ed09d2 0x12142c583310afa))) (q (q (w 0xeec22982a1047f 0x165401782c30ab6 0xae6229802e8543 0x189c29083590849) (w 0x113410b83790f06 0x3942be818b080a 0x241a742178b16 0x1e0c277837907da)) (q (w 0x85c11f42bf8afa 0xb0c150856d0572 0x1b41dd85950ab6 0x22210bc5ad0356) (w 0x14dc280835305c6 0xa2c255803b0196 0x60424f846d033a 0x162c290852703ba))))) (q (q (q (q (w 0xd7c0d68453057e 0x8cc0c583d30a92 0x6ac2ad81b50afa 0x1b4017821707a6) (w 0x11a4255406d8b5a 0x2260c0853f0cea 0x155c3a5874d0abd 0x1b603685a68197)) (q (w 0x67600380bf06ed 0xbe017844f00d9 0x1b621185eb0349 0x1520d5c209086d) (w 0x58202ac035015a 0x1540d281a70186 0x159c347852e8187 0x1c840d24161831e))) (q (q (w 0x11c41b8803b05be 0x1484269859f0186 0x67a061c6a10f06 0xefc2d4800d02f6) (w 0x30c1b285950506 0x1a843c1852109d2 0x57c01784370b4e 0x149c23686c4801b)) (q (w 0x67e0cf85a68187 0x57c00681f5040a 0x14ca006c4530b5a 0x12820afc1cb039a) (w 0x12cc0dac18f03a6 0x7762ac844c839b 0x57e0af81d30a59 0x10631986130081)))) (q (q (q (w 0x85e1df83c10a8d 0x8fe33684b309fd 0x1002006c44f0019 0x2bc12d42a1862a) (w 0xea2057c2a10892 0x4ba080c40b0202 0x426379810904f6 0x10e021837f08e1)) (q (w 0x115a12dc32f0565 0x117428685cd0202 0x64e0b281928543 0x57a15cc387069d) (w 0xcec018415f8502 0x8ee0f0823a8063 0xb62140c18b0df1 0xe9406542bf869a))) (q (q (w 0xb4604d87128197 0x1cea07bc1e301ed 0x63401841e38ea6 0x6361e0875c8063) (w 0x16aa16ac3f70d99 0x77c29b400d801a 0x24c05e41df8b16 0x1244314806c817b)) (q (w 0x1ba036c5ff0a3a 0x33c0e981b50916 0x115c29086aa80df 0x19ea02dc05b0d16) (w 0x16a42838651053e 0x87e10f83ea83a7 0xdbc1bb82df01be 0x37e26d82ff081e))))))))) (q (q (q (q (q (q (q (q (w 0x6aa14fc3010279 0xb661b281ab87a6 0xb8e013829f0ffd 0xb8a172c1d30b4d) (w 0xb2171c0990286 0xba62f982e30d9e 0x148c27e84f305c9 0xba2172c5a90f2e)) (q (w 0xb9431e40df81be 0x1a8419b80df0b52 0x109c006859f0b16 0xb413c82e285cb) (w 0x156c17285ac8603 0xa0c1df84f685cb 0xb92141c4070662 0xe0436042e5889e))) (q (q (w 0xb141d343158706 0xcc4360841e863f 0xcee3598146865f 0x1b3c26d82e30059) (w 0xe5420e844885c7 0xde414282890456 0x63427285d68683 0x25401b43438782)) (q (w 0x161a1a2c6d10046 0xa0c2d943598506 0x101c1a1435d8b3a 0xd9617d86d08687) (w 0x37a1bfc4410b59 0x37e213800d089e 0x11e023805d0071 0x26c31c836506ed)))) (q (q (q (w 0x16b436f859480bb 0x1ad416c83658b4e 0x9d4304844f0452 0x1c1a16cc427001a) (w 0x1bfc16c814702ae 0xb66213800d04ea 0x148c27e84f303a5 0x16a41be84430c7a)) (q (w 0xcdc3ab85a70b5a 0xbe617c800a83a7 0x37c227822b03a5 0x34c32e836483a7) (w 0x7c04c806b00aa 0x6940788345006e 0x113c16c81d306e6 0x81406f8427001a))) (q (q (w 0x74c320403785ca 0xde172859f006e 0x1d421b83bb0c6d 0x45c019802700ca) (w 0xdc06f844f09ba 0x9d430481f50df6 0x38c1728427001a 0x3417281f50df6)) (q (w 0xf04311406b884e 0x162c2a485ad0b52 0xdf425640758b4e 0x15242d685a9031a) (w 0x37c22785a70ada 0x114c2cf806b006e 0x1ae33780f2806f 0x111c12882fb0dc1))))) (q (q (q (q (w 0x3ce0b7813081bf 0x5be1bb870f06e1 0x85c2a583cb0b2d 0xbb418b8332831b) (w 0x17400541d385de 0x85e3ab807480bb 0xa7e0138029053d 0x17a40a0813b05f1)) (q (w 0x15b41a385488277 0x4c216cc5950b4e 0x156a098c43705ba 0xc6c1b742dd8f4e) (w 0x1c7a172c02b0052 0x19c06b42fb8592 0xc4e18984ba81af 0xe3c0a380bb0dd1))) (q (q (w 0x98c1b840bb85be 0x26c18985e884c7 0x167c16e81de8627 0x15b427f8536862f) (w 0xd961898678868b 0x9c19dc33b0451 0x153c044859c86e7 0x9dc38b40898b26)) (q (w 0xbdc22780ba872b 0x17a4016837705fe 0xdc1ca80050136 0x4c205dc0370cf2) (w 0x81c2584131840a 0x127c18b855a874b 0x16a43ad86610a42 0x1d5c1bf43178b5a)))) (q (q (q (w 0x69e0d3803b0b3e 0xdce04c827906e5 0x189406b8207034d 0x98c06e80e10496) (w 0xdcc11182290456 0x114c206844f0d36 0xdc05d82790132 0xdbc05882fc8177)) (q (w 0xc241d540b186ee 0xb0c07f81d700b2 0x3761fe800881af 0x157207fc3590b19) (w 0x8f40cd40cb8196 0x69e18e80088337 0x1484381861d0b15 0x1bc2be41d7896e))) (q (q (w 0x472125c5370ada 0x196a06bc0d70846 0x165208ec1b10966 0x3fc2c741b187ba) (w 0x6c60c681b081ff 0x154a131c2050fad 0x2a184c43d0c3a 0x67c0dd43598d0a)) (q (w 0x1b9c381419f8d86 0x1484293849f08da 0x15520ddc3090b86 0x6ee0dd85770502) (w 0x164c2ba806f0a7d 0x158a037c1bb0b0a 0x164c2ba853f047e 0x66c38141bb8b0a)))))) (q (q (q (q (q (w 0x1484293849f08da 0x734362419b8b86 0xa061af84c8847f 0x3fe2c783ef01fd) (w 0x15f429b823f0ad9 0x1e541418570847f 0x171c00484368507 0x81c3f28363040e)) (q (w 0x13e1b186db009e 0x3ce01681d101e5 0x136c194862b0e11 0x81e226802f01e6) (w 0x8fe229823f0b15 0xc2639487250fd1 0x8fe227823f0b59 0x114c227804f033d))) (q (q (w 0xbc1b184370412 0x35c2a6419f847e 0x35e29d85710b32 0x1d5c06b84070361) (w 0x129c246807081af 0x33c0c0800f00b2 0x14e42a585970ade 0x143c227875701ae)) (q (w 0xe7c02e400f831a 0x3e0cf800f0742 0x32c3ab823d00e9 0x3e227800f08a6) (w 0xe7c3ff82cd08f9 0x8419a83a10d9e 0x47202ec44f0bc6 0x174007407184ca)))) (q (q (q (w 0xa0c2b4400f833e 0x113410d864080bb 0xf7420287e10e52 0x1d5c1df82630e4a) (w 0x3c0cf8595089e 0x1014052811c80eb 0xefc0c483dd00b2 0x101c1ff40a5819e)) (q (w 0x35c052853a81af 0x165411e83bf0662 0x17403a815f0196 0x129a03ac44f0eae) (w 0x137c27c8397062a 0x1d42d340a58662 0x10c40d3834e80eb 0x98c1028725025e))) (q (q (w 0xb404d860681af 0x47636787ff0016 0x156c16e807109b5 0x14dc067805905d2) (w 0x46406b856d02be 0x3c03a86cf0742 0x67c2278453002a 0x1c62e4861c801f)) (q (w 0xd3c1a983790076 0x85c10484370012 0x8f41fe875706c6 0x32c02e81cb0312) (w 0xd4202ec5a7009e 0x1d606980b3016a 0x2ce1d0839f0239 0x67c007845300ba))))) (q (q (q (q (w 0xe7c3af400f889e 0x3fa02ec2ff06ee 0x113c229800f0166 0xd0c2a4400f833e) (w 0xa042d3856d0b52 0xcf42e840b58eae 0xf425184250366 0x16433084610a42)) (q (w 0x14dc3ad855b05ba 0x169c3ab856d0b52 0x1cfc00484370392 0x18ac1fe835f016a) (w 0x1663ad8216807b 0xd7c01e804f0356 0x67c22784530166 0x3e229858b001e))) (q (q (w 0xf62d8875706b9 0x3e227800f0b59 0x7d42fe86ad037d 0x5dc26c844c816b) (w 0x1f8c1b740d7822e 0x35c15380510342 0x2d4071800b055a 0x2d600781f50c56)) (q (w 0x18ac3ba82570139 0x35e1b783770712 0x166405583bf0149 0x148c279851d0cf6) (w 0x35c17985a70ba6 0x3fc05a80cb0eae 0x702052c453089e 0x9d4315829d00ca)))) (q (q (q (w 0x1640fe80a50e72 0x114c007844f016a 0x3e41d4878a814b 0xbc39c86fb080a) (w 0x148429184e909fa 0x241a783790c3a 0x7fc21b80cb0776 0xff40528363009e)) (q (w 0x3fc007844f0eae 0x9d417140a588a6 0x7fc01784368157 0x113c00780ab06c6) (w 0x81c34f800a8197 0xe7c166866b0bb2 0x4240f68021066a 0x2ac065802f002a))) (q (q (w 0x35e229800f089e 0x3fe15e83490ce1 0xe8406b80810f99 0x2ac017843701fe) (w 0x30206bc00f089e 0x1b54099806307ca 0xe7c166866b0016 0x5ec0f68021066a)) (q (w 0x10dc1d080ff01ae 0x29405580cb005e 0x61a031c00f089e 0xfa4226816704f6) (w 0x1a541bb83e507c6 0x3c055825d06a6 0x3061848453089e 0x32c060839f0579))))))) (q (q (q (q (q (q (w 0xe840fe80f5086a 0x294031800f03ea 0xf6227803d00c7 0x5ec044822d0ac5) (w 0x16c42ce83bf0b26 0x2240fe80d68113 0xb0c00784530196 0x2cc2c2859d0b62)) (q (w 0xf6031844f007a 0x1ce437d80e30971 0x13c02c4063805e 0x2d439f40898e66) (w 0x296315803d06be 0x2405280890b59 0xf41af8453086e 0x22622783fd001e))) (q (q (w 0x2240fa80590b59 0xf4399844f08a6 0x18c21b4059801e 0x3c01e873306be) (w 0x3d41af80c080c7 0x1ccc02c817b0742 0x3c03181ff007a 0x29615181d28113)) (q (w 0x186414380cf0a61 0x146c293846f08da 0x156c2c5823d087e 0x9942d683770116) (w 0x175426d82ff06f2 0x10cc39a8089014a 0x5ec03181c903fe 0xd7c39980590156)))) (q (q (q (w 0x3c2278453007a 0x3c13a82a4801f 0xec40e2802c807b 0x19f202cc7310826) (w 0x113413e87090636 0x12401e873100b2 0x113c1fe800906a6 0xf60078363086e)) (q (w 0x70408986b50675 0x70a02cc275073a 0x19f2019c033075e 0xd4c019873f0342) (w 0xce00784370a0a 0x1d42031c10f025d 0x5243b040898bca 0x2d612e81ed0157))) (q (q (w 0x14427a81a10015 0xff40318187016a 0x114c3988431089e 0x54019800f073a) (w 0x56007803d00b2 0xce21b86a301b9 0xcc028c34906dd 0x16400a86a7057e)) (q (w 0x1cfa00ac00f007a 0x9d421a82b90d36 0x12a019c1f503fe 0xac0a4818707fa) (w 0x1a54003845302de 0xd3c1a9873f070a 0x3c1ce80f50572 0x7f40ff8033086a))))) (q (q (q (q (w 0xe141b7403383ea 0xcc01ec6a70dba 0x560078399002a 0x1e42019c0750c7d) (w 0x22427c851d0c3a 0x113420285ad0b16 0x5c1bc8033010e 0x120415c834f0eae)) (q (w 0x3c2298363009e 0x8f40384033802a 0x143c025c55b0312 0x542d6858b0ada) (w 0xde415c84530eae 0x13e1a9803b069e 0x120402784f50cf1 0xe2027c033001e))) (q (q (w 0x1ffc03485e90696 0x113c33b80070136 0x13c007839d002a 0xe6c165404f8066) (w 0x18e20981dc80b3 0x162a038c1cd03cd 0x21e1aa803b0496 0x31405ac39b02dd)) (q (w 0x1b142bc40c1889a 0x14da062c5690a6a 0x3141988397019e 0x149c270846d0b16) (w 0x21a062c7830a4a 0x113c2d680c506f2 0x13c00a84530066 0x10dc22780dc8067)))) (q (q (q (w 0xce01986a700a2 0x1dcc1248157044d 0x14621a8032809f 0x82c043c04d0cf1) (w 0x162c025856c818b 0x13fc24587f68097 0x12c2ba853f0ac6 0x81439f869b04ca)) (q (w 0x72400a800f018a 0x114c15c87570066 0xd3c1a9803b06f2 0x12433b403380a2) (w 0xe7402883530066 0x1c0b74033801e 0x18c043873f0d2a 0xcc00a800f08a6))) (q (q (w 0xd4c34c805106a6 0x5601e800f00a2 0x54019c399001d 0x5bc00f8704802b) (w 0xb9a01ec1330606 0xe140058333058e 0xc4c025c697069e 0xbb41a6803880a3)) (q (w 0x6ac090809b00d2 0xe6c08a87710016 0x104c16487270e72 0xcc1ca80510052) (w 0x3c1e684bd073a 0x1ba019c01506be 0xbc4365873500f6 0xde41c2803b0666)))))) (q (q (q (q (q (w 0x7241af834f06a6 0xf341ce804a80a3 0x17ec2bb404b86be 0x149c24f819b08da) (w 0x1e7411b81d701ce 0xff43ab825d0376 0x58410c406984ca 0x11bc236857d0462)) (q (w 0x1be3c1851b0a4e 0x153c2c280710a7d 0x162c03780718aea 0xb6c04180690502) (w 0x1c5c13286110772 0xb403a84150e62 0xde4392804b012e 0x5bc01e83510116))) (q (q (w 0x114c02882b7057e 0x1d5c01984bd0392 0x3c1af83cd089e 0x6e4226404b802a) (w 0x12c20980630e4e 0x5425e83cd08a6 0x3c1cc8033001e 0x561c38354801f)) (q (w 0x1aca019c00f08a9 0x1c94016804b8132 0x3c3218413072a 0x17d41b8405184da) (w 0x190c209839500a2 0xeb2019c00f0066 0x2640168051873a 0xcc1c383710bd2)))) (q (q (q (w 0x104c3e94033872a 0x1a61ca873904ea 0x13a037c5e900a1 0x1641dc4075809a) (w 0x165202cc415021a 0x20e28884fd0a32 0x1584198823307fd 0x10a42cd85b50b06)) (q (w 0x1132041c7570106 0x9c422a40878ffa 0x1672065c717018b 0x147427e843b0a32) (w 0x16ac214850b0a22 0x9c32287ee819f 0x15d206bc36f0056 0x22206ec593036a))) (q (q (w 0x16aa044c51109fa 0x2262f280890e8a 0xa4010839b0605 0xdc42288091015e) (w 0x19e2073c36f0d4e 0x104c01680f5812e 0x39c0658371010e 0x3c1b786a706d6)) (q (w 0x1d8c21640878066 0x8dc073c52108ce 0x3fe3d685ab0b5a 0x19f400284f50155) (w 0xa44149839b01fe 0x32c22a8749051e 0x3fe226800f07fa 0x42613f806300b1))))) (q (q (q (q (w 0x43c01683270771 0x426226810904f6 0xee2060c0290181 0x9fc03181750596) (w 0x3fa086c39b089a 0xe1c39283790066 0xf1c2ca4033810e 0x1d5c2d580cf01ff)) (q (w 0x181411b4113801e 0xcc2028112822f 0xce043838706f2 0xca043c1db0859) (w 0x193422a40338732 0x16b408b84288227 0x8b40f08464822f 0x13ac3a5876b0316))) (q (q (w 0x16ac21482970a22 0x88208cc36b0b72 0x47601681410be6 0x16bc2cc83470a99) (w 0x3cc37d82d88243 0x1444275844d03a2 0xac1ea85b90852 0x1fc03e8277004e)) (q (w 0x9dc09d86d700a6 0xae43f780ad006a 0xdc4019800f002a 0xac1b78645004e) (w 0xf6a029c00f08aa 0x1d5c2148643080a 0xdbc17980330b72 0x2b6007805308a2)))) (q (q (q (w 0x11342dc84050105 0xcc007836b015a 0x9c41b7802b0c8a 0x1122029c05308a2) (w 0x942056c21d02b6 0x169a079c2210bee 0x13ac0448121080e 0x1fc03e8511025e)) (q (w 0x1a5421485f901c6 0xae41ea85b90746 0xc741f6836b002a 0x3cc10d82750892) (w 0x25404c831b015a 0x14c1b8836f0066 0x1a9c08c407d801e 0x3c1b7803300fa))) (q (q (w 0x91203ec00f08aa 0xc6c005802d05ee 0x9b42f480950132 0x13ac27784a880ff) (w 0x142c28883210a3a 0x16e43ab84290106 0x1fc007836b052e 0xdc4029807d08a2)) (q (w 0xdbc353803306de 0x13ac21d84a880a7 0x10a428585110a3a 0xde401985b90eae) (w 0x14e0078053070e 0x16b203ec0e70875 0x1a5400a407f870e 0x1ce413a86d70f52)))))))) (q (q (q (q (q (q (q (w 0xdbc1b88095015a 0x3c2d54083870e 0x3aa029c0530113 0x186c2ca40ad853a) (w 0x7cc0e040e38b4e 0x3ae01985a681cf 0xaf2079c3f70569 0x4661c380910ce2)) (q (w 0x14c367802708aa 0x10440bc4121801e 0x93a090c12100a6 0x190a097c38707f6) (w 0x14c2f1812f001e 0x50420783008283 0x48402985e3025e 0x4641d0812a825f))) (q (q (w 0x115408cc053070e 0x19aa0a0c00f025e 0x2c41c282cd066a 0x14c01985d505fe) (w 0x4840c1802c8067 0xce09780330282 0xb0c18f80f305a5 0x13f4198841907ea)) (q (w 0x1aa428884eb098e 0xef4214850b0a3a 0x1654202833f0afa 0x46401980eb0b5a) (w 0x1a941b84033825e 0x1761d0805c80a7 0x562075c09706ed 0x2c1f5804d0d72)))) (q (q (q (w 0xe8401582ff0162 0xce01980888163 0x226289848f0ff1 0x16e4079c03b085e) (w 0x7c15d862c8233 0x4861eb86c8803f 0x15f2097c5b903f5 0x180428e82610466)) (q (w 0x5062d6855b039e 0x176c2b680e50689 0x3ca072c55b0a12 0x96439140f383b6) (w 0x1dec21641598f9e 0x16e430f415b83b2 0x5861bc861e82bf 0x5de3e781590801))) (q (q (w 0x162c38c8407063d 0x16a416e856d0b4e 0x144428484eb0bb6 0x16f4110842b04ca) (w 0x4fc00f845104a2 0xe742dc87390622 0x25431687a90be2 0xdbc01985e906e2)) (q (w 0x18b43d48643001e 0xdbc2f48033001e 0xb200fc371012a 0x55414d4179872a) (w 0x89412380d100f6 0x5bc22a82a90ce6 0x5e413c809906ee 0x3c32184130666))))) (q (q (q (q (w 0xd841c383850e4a 0x3c0af407b8066 0x1ec00f8379070e 0x7c019836106a6) (w 0x1fe03f801e80f7 0x1fc2ad81cf0ccd 0xe1c3ab837900d2 0xe1c0b04069803e)) (q (w 0x1ec03485b9003e 0x104c09e4069801e 0x3c1ca86430f52 0xde4007806902be) (w 0x12a00fc01f070e 0x7c2d5404b84f2 0xe1c1ac401f801e 0x190c3ff862080d3))) (q (q (w 0xe541ce839b00d2 0x20c0794069801e 0xcc35f8451002a 0x3c00f80690b72) (w 0x4741218454802b 0x3c2db82f705f2 0x2641b783550d0a 0x4ec252407b86e2)) (q (w 0x34605f864280ff 0x84124807f0636 0xdbc1b8809900f6 0x8600a800f003e) (w 0x1fea03dc2770e59 0x1ef43b987a10392 0x123c09080f10fae 0x10a43218513064a)))) (q (q (q (w 0x1afc016800b0556 0x5403485b90066 0x1ec0258385001e 0x7c01087250492) (w 0xd2c094832280d3 0x1dcc1368187024e 0xb411081670da6 0x92403d813f01de)) (q (w 0x1a404d807480f7 0x1c941c2804b00f6 0x1afc00a83fd0042 0x46200ac01f0066) (w 0x20c0ac85bf073a 0x1f7c2f8831102c6 0x3c1c384510dee 0xcc00a82bb0da2))) (q (q (w 0x3441b74021803e 0xcc15d82b7001e 0x1c941a6879880d3 0xadc15d802100d2) (w 0x16ac00f8033002a 0x1f9c0294015801e 0x863dc842c803f 0x56a00fc01f0065)) (q (w 0x1dec01040538eae 0x104c1a9814506c2 0x19e404b802d006a 0x32c3ab83790066) (w 0x86007801f070e 0x1cdc1e8866902cd 0x11540298293051e 0xc0c0a2844d064e)))))) (q (q (q (q (q (w 0x52433b8007033a 0xe143928379073a 0xe1c065801507fa 0xc3c019800f003e) (w 0x45a010c02106ee 0xde400a800f0b72 0x86010801f070e 0xd619382a902dd)) (q (w 0x8600780210b55 0x162c3b480f70a81 0x142c28a848708da 0x43c2a1842d0afa) (w 0xee43d7806304ca 0xdc404586f508a2 0xafc35182e105ae 0x19143d48033002a))) (q (q (w 0x18ac010838706de 0x2bc014801d013a 0xdc4228836f0c8a 0x760108015070e) (w 0x54028872b0281 0x3c00e87a9028a 0xdbc01086450066 0x5400e800f025e)) (q (w 0xa54332814080a3 0x304226827f0522 0x14c0658349057e 0x1441bc801d002a) (w 0x14e00780330042 0x104c01680f502dd 0x32c01082b700a6 0x14e019800f003a)))) (q (q (q (w 0x5bc01e87890cad 0x14c0a28413005a 0xadc00a800f0196 0x14e00e80330042) (w 0x1a63bc850b0f35 0x18ac14e87a90e11 0x1a403dc14500eb 0x1441bc80530b72)) (q (w 0x8400a800f003a 0x19e200ec00f0b56 0x2b41c380218d0a 0x541c383710122) (w 0x8400e4051803a 0x2c04084f48043 0xa44147839b0a3e 0x14e007844d08aa))) (q (q (w 0x1afc04383750a15 0x14400a801d0066 0x1fe07a837680d3 0x32433f82990fa9) (w 0x5242858067085a 0xdb41ce8779033a 0x1a4129827300fe 0xe140298413005a)) (q (w 0x32c01083790e4a 0x5400e80330d7e 0x86007805107fa 0x541b880ad0fdd) (w 0xb417e83a280a7 0xa3c13882730a3e 0x3c22684550522 0x16e4028861e80cf))))) (q (q (q (q (w 0x840298379001e 0xf43e581c68043 0x104c1cd83b302de 0x1a600781450196) (w 0xe1438482ad017d 0x1a4029862b053a 0x3c0288021028a 0xe1c0bb4021802a)) (q (w 0xa440d24051857e 0x1ebc3c4827f04aa 0x1c9c100811480a7 0x1c24016800500c6) (w 0x1fe1bb80f50066 0xbbc146811f0229 0xd422680630e4e 0xdb43d48645073a))) (q (q (w 0x14c1a4807f061e 0x32c1fe8009057e 0x3c01982bb00a2 0xcc15d805100d2) (w 0x1aec148851e8013 0x2b4315827f0ece 0xdbc1b880d70f5e 0xe2403a806680a7)) (q (w 0xcc15d805100a6 0x144004807b0012 0xcc00780210576 0x3c2d5801d002a) (w 0x177200ac3990013 0x24338801f0d0a 0x7e062844c803b 0xe1c010c00f0822)))) (q (q (q (w 0x17418040518012 0x74028838700a7 0x1ec439740518012 0xe641c383790b72) (w 0x740048051001e 0x15d40f285e680a3 0x1592031c53f0ac6 0x140c2a9853109fe)) (q (w 0x142428e85db00c6 0x16ac2e184290a16 0x14c007844d04ca 0x16e43d940538012) (w 0x19e2ef800880c7 0x176367805d05a1 0x1612034c1930e45 0x176c21f849b01ba))) (q (q (w 0x1d628585090a3a 0x15cc2c880c3087d 0x10a42c185b50a7a 0x18bc3c0822b00ea) (w 0x1d602680f10402 0x1ee19982cf0241 0x1d403d840f0161 0x13402e85b900d2)) (q (w 0x14435f8067000e 0x1c941c283870732 0xcc007801d06f2 0x39421440078012) (w 0x1d64394401d8b56 0x762dc801c80a3 0x152432384ab0b15 0x145c00e405d8a6e))))))) (q (q (q (q (q (q (w 0x1cac3b783990822 0xe1c228812b0bd2 0x140198009001e 0x3c00f401d80ce) (w 0x7e0048411003a 0xb404282ff0265 0x11541398291052a 0x3c1b08049089a)) (q (w 0x12600480b30066 0x25c1b8837900c5 0x2403380b30b56 0x14a031c00f002a) (w 0x124031876f06f2 0x542dc80670012 0x12600f801d001e 0x25c1b883790f65))) (q (q (w 0x16e4024840f005a 0x2403380b30b56 0x7c0078015003a 0xf94075802c8093) (w 0x7c0248145081e 0x740338009001e 0x35405e83f8803b 0x11443e782590e56)) (q (w 0x7e0268033070e 0x1260b281630c5d 0x141c3812b003d 0x1260248402803f) (w 0x19c004801f0041 0xcc00382bb003a 0x103c05887248043 0x4a026c02d0ede)))) (q (q (q (w 0xde41a480a500ea 0x25c0288371008e 0x124010804d0052 0x19c00f80b3005e) (w 0xaec00e80150b72 0x24019800f000e 0x2613c844c800f 0x1c9a007c03506ed)) (q (w 0x96c3464015821e 0x5ac08184bf0b9e 0x7616283370396 0x2a200fc0070b3d) (w 0xf3c02c4021831e 0x754010857c805f 0xe542d580218ada 0xce00f871704f6))) (q (q (w 0xabc02280d90b95 0x17fc00c837b09a2 0x1224216850b093a 0x53410a401988ee) (w 0x1432022c22f050a 0x1a0c02281b50032 0x125c046857d031e 0x11b404f847708f6)) (q (w 0x14542ff84870bb6 0x754216850b0a12 0xcc2c54019866e 0xc3c175403388a2) (w 0x124409c87d0808b 0x18c418f8357060e 0x142c28884f109d6 0x1132023c4070852))))) (q (q (q (q (w 0x742ad404984ee 0x142c2ff85db0322 0xd6c275831f0a12 0x15b4214851109fa) (w 0xea424283a708fe 0x10a428884eb0b4e 0xf5c0e980e2803b 0x1943aa807900ee)) (q (w 0x7437d81c70452 0x18542d383a70582 0x10140e881730dae 0x10a428884eb0092) (w 0x5a4013802b0b72 0x7600f82770066 0x1a02024c32d065d 0x1362eb86af07e6))) (q (q (w 0x1bb41c881530d11 0x118c2e684c304b6 0x7600e85aa80a3 0x118c26780470af9) (w 0x342d385b902d2 0x11e0038033003a 0x14e0df83e1038d 0x62023c0470b51)) (q (w 0x613380c70002 0x14242ed857d0ada 0x104428b85a70852 0x7400685b9008e) (w 0x5a40038033003e 0x34228858a801b 0xbd200cc0cb001b 0xc7c1c0838302a2)))) (q (q (q (w 0x18d43b6867b0836 0x147427884fd09d6 0xfbc203850b0a22 0x168c2d085c10b8a) (w 0x147437285ac803b 0x16e42d484290a16 0x16c437285ae8067 0x1b3c00c8032808f)) (q (w 0xb52019c01f001a 0x16b41be857d08f6 0x16e4214850b0a3a 0x64019800d02d2) (w 0x1a72006c5ab003e 0x44173401987c6 0x4612f830f008a 0x10cc0f184dd062d))) (q (q (w 0xe74017810d002e 0x1c5c227827b04e2 0x9c3a9802b082a 0x135c1ef8530802f) (w 0x1fb42e18521074a 0x16142bd85650e16 0x42c2a8402f8e8e 0xce1d285ad0e86)) (q (w 0x1160dd813100e1 0x1a3c09881c909b9 0x149c297855108da 0x1143f687430216) (w 0x46a019c3cd0066 0x164c2b38045831e 0xb04017859f0066 0x5c1e683b9073a)))))) (q (q (q (w 0xf40b7808b0ea6 0x5b413d827104ca 0x2ec1cd844f0eae 0x105438b8175004e) (w 0xac003800d006e 0x1c00680370732 0x5e07f85aa801b 0x9e226841306c9)) (q (w 0x11ca015c5290a91 0x165404f84090562 0x17fc23685a90b16 0x16f4214850b0a2a) (w 0xe343c2814b0b56 0x167c3e0837106f2 0x1c01382650776 0x69431f8054805f))) (q (w 0x34c1828123024a 0x1cba019c0950136 0x724101803d8112 0x1ac11c81a30076) (w 0xbc1268033044e 0x9e400683bb07b2 0xbe0038367004e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6288007527400438448349333489639470),(1,224854557343762),(3,213),(4,15973441695),(6,175),(7,15705104538),(8,74961961060231944987001001),(10,8560329695528098390185),(11,16644636777),(12,16980484331),(13,224855228514332),(14,8634112170966987513940),(15,84),(16,837769594369908801),(18,3317806),(19,128658364154043),(21,16644374633),(23,42041865983706036932695145546855661679),(24,15975263202939601338387),(25,317179059426547102452086676745201988649115),(26,128656485179546),(27,16711991508),(30,74960485185570015344525332),(32,4612100396326310027289),(33,186922681409565),(34,563009332753948727),(35,14020660531783652917333),(36,111225234170184439807090716),(37,12550774943),(38,7464226348882729889083288671559708),(39,7527113854721228750996),(40,911160442978835342169714737198),(41,7010587006258382094482),(45,309510701930247839942344720407),(46,1441257445150359612),(53,1053941830285353125),(54,126037305911864474783621202),(55,127008358654139),(62,6715425559490801270876),(79,102770500966292360578662429),(80,11806208975238511067165),(81,186922681638989),(83,4464580486933705687069),(84,66526158192690),(85,39216972425023949205077171292744253602),(90,128658364285082),(91,7822248249101095469207),(93,16711844027),(103,76171477121562603806326876),(111,1139539911026106515),(115,855784546662293654),(116,11363487112521276825641),(122,15503450267),(128,1612345848115879971),(132,4827787959670282339011250990948510),(137,1135043459365200046),(153,13557514391),(161,1058450378587398298),(162,138555110047927),(167,792374714829109685930913316909),(174,544971293200818201),(184,8633918499143734804627),(194,1040432131384615062),(233,8560262140983932141704),(239,93094372344644627551658034),(251,127006546518185),(252,58337681392420414828036242),(271,71939794188730202729177243),(283,14020579440598725927004),(284,1139513522209980564),(285,544971293200916509),(301,111233129390158786310217794),(302,1135012671898730676),(309,215508507385911),(334,131407344877727),(335,129205704024223),(336,886396504000013846228999831570),(366,12215287859),(367,138553297895597),(369,138554237239483),(370,14765646019),(381,75264155603635255375331496),(387,13356928957723068350506),(389,37479504587904174864564252),(396,16913170641),(399,1612349146718330947),(412,299607181247002889722991493148),(413,8633932013241286017178),(416,7464719092237574152580538948845616),(454,16980353196),(481,66527634972745),(510,16913375466),(518,15772475582),(555,213859441066002),(556,15973408927),(557,216058464321554),(558,216059135492124),(559,218257487577106),(563,3449209),(566,3547457),(569,41784529223708),(572,27716632626),(579,3416379),(585,3186971),(586,3219739),(590,3416373),(608,1139532214042009769),(613,186925366026308),(616,4464526443738177142804),(618,3383639),(621,15772278974),(625,1540287703114391574),(629,3481959),(632,3416427),(638,3481969),(646,213310356422684),(654,3416445),(673,864790095776915513),(674,11806208975238712434729),(684,932350688801276086),(732,16644882537),(734,864791196093849657),(735,7084396501100978446393),(738,25233924199),(741,11363739320698083385380),(742,3211310),(746,15772385487),(747,13577299093589848498217),(749,3383607),(752,1612347497450889254),(759,36573843236356631646584852),(761,13825990843),(767,3416405),(769,869299193969549462),(774,1139515171880214682),(779,111063695057058),(784,131407143092382),(793,1711436584052023349),(796,129205234262163),(801,138555110047931),(803,12886278193),(809,106115557154982),(812,1040435979809628329),(817,104466222637215),(830,15503736978),(832,44533308293148),(833,11437260581316170539046),(835,11806461178467314008105),(845,138551217315987),(852,208915598368797),(855,13577348634283650588713),(859,9187325324954648723604),(860,102266259726501),(862,105565801291950),(864,41785804333084),(867,11437274093764252966950),(873,918837140670292132),(875,1139515171880214698),(882,208915598762069),(888,14765187219),(893,102816686727334),(896,16913170629),(900,111063157948562),(912,9298154414233064259756),(923,1040445326866325670),(924,15973441719),(926,824251651682721945),(928,113262516953262),(932,138555109662903),(937,102265185853589),(939,16913350765),(960,824258248953856148),(966,64080005239605309669081234),(967,864790092890742843),(975,1878139595965022300),(976,846777347407683748),(987,131407411790018),(991,64080152534292386418294848),(992,15503679643),(993,1121496924677275796),(1005,96718529974004236287385648),(1006,227054654545973),(1013,26307584103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s940681,get4 s940681 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s940681 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x15b42c586c70ab5 0xddc01a83b901f2 0x14242ed82650f82 0x16ac01380170852) (w 0xec01e4055805e 0x13c2df803d8406 0x26c1c580f10da6 0xe74005806f02e2)) (q (w 0x13e00b824d0736 0x4541bb80350771 0x13c33e80050136 0x9e401ac02d0736) (w 0x154017800d004e 0x8ec024402f8b56 0x13f42d485950ab6 0x9942c584290a22))) (q (q (w 0x16ac00b802f004e 0x8e401e81a2805f 0xf64019822700d6 0x1c1268367001a) (w 0x340ea8035002e 0xbc2c5802704f2 0x3431085ab0ada 0x185a00bc02704f2)) (q (w 0xe6c164839d0022 0x3400383d1005a 0x6bc07d83388023 0x156c04f840901d2) (w 0x16a42c5854905ba 0x12742ff85bd0ada 0x11b428485db0a16 0x9942cf84290a2a)))) (q (q (q (w 0x5c008802b000e 0x902017c02704f2 0xe4c257842107e6 0x1a1c0508289004a) (w 0x152432381d50812 0x6642b685a90b16 0x145427e846d005e 0x83421c84290a22)) (q (w 0x5c008802b04ca 0x962d5802704f2 0x1abc36380fd0d01 0x127427e85db01d2) (w 0x8ec28585110a12 0x152416e855b0852 0x9942d5856d0b16 0x5c008802b004a))) (q (q (w 0xc2a017c02704f2 0x175c34383f107e6 0x17fc27e846d013e 0x75428585110a2a) (w 0x16a42c585490852 0xbc0cc85ab0ada 0x167c10684390056 0x5c008800704ca)) (q (w 0x46012802704f2 0x264025838d06e1 0x4439c8413005a 0x99c2be4011801a) (w 0x167c010858a802f 0x862d580070022 0xa2c20280cd0099 0x994134820f089a))))) (q (q (q (q (w 0x4b2012c1810792 0x7c405b80730d7a 0x61408787810f42 0xbe3ee855a804f) (w 0xba019c10f0e6d 0xbe2168509066e 0xb9407686f10015 0x1c0c284c1004e)) (q (w 0xd042048472804f 0x69401d84d106f6 0x8ac117853703e6 0x1524323868702ba) (w 0x142c2ff8337013e 0x1454236851109fa 0x9c2d48035885a 0x9942be859f005e))) (q (q (w 0x440068413089a 0x2a201dc0070042 0x14542368549004a 0x1964216851109fa) (w 0x43c39e4025805e 0x9f401285a8805f 0x77c0178548804b 0xf60c5822d0a8a)) (q (w 0xf42ad86590069 0x1454236850b093a 0x39a01ac27d085a 0xd42d4403d80c2) (w 0xb42be859f004a 0x84008800d0076 0xbc2964011800e 0x18429540258a86)))) (q (q (q (w 0xb401286590382 0x960e4844d0826 0x156c2a480270059 0x7840f4802504fa) (w 0x84006801103d6 0x4622885ab0b16 0x106c20c80a30d81 0x9608280508043)) (q (w 0x15b420385e1063e 0x13ac27e85a70786 0x1c2cf84290a22 0x9e00885b90022) (w 0xbe0bf83f30835 0xc7c2f083c30049 0x144427e840709d6 0x9c2d440258852))) (q (q (w 0x10c0478030804f 0x9e01385aa8063 0x1e340708157028d 0x183404a809b00a6) (w 0xc201ac24d0dae 0xfc4150850d0926 0x17fc28a80430042 0x13f4017831f0a16)) (q (w 0xef42e2851109d6 0x71c02b801f0ab6 0x13ac10685e101f2 0x10141de85c50a22) (w 0x1ce414e80350b4e 0x44013800d04ea 0x862c585a9000e 0x41a017c4590059)))))) (q (q (q (q (q (w 0x4dc10882130d0e 0xc24c84cf060e 0x11e40cb819508b6 0x101c2f0831f0afa) (w 0x13c428483bd066e 0x1454236851109d6 0x16a40d685c50a16 0x4401085a7003e)) (q (w 0xdec2864027804e 0x96c09a87bf014e 0x115c26684c3060e 0x65c0ca845f0006) (w 0x101c1e1831f08f2 0x13ac013858f0aee 0x144428484f109fa 0x7c19b85c50a16))) (q (q (w 0x8400385a7077a 0xe22885ab0022 0x942ba401188aa 0x10a4285851d0dca) (w 0x7600e85a48043 0x962f986630059 0x9e04c82790445 0x9f4019810906dd)) (q (w 0xc2d64031889a 0xcec08886528067 0x9e1378099004e 0xd63ab837d00f9) (w 0x104c01a82430049 0x44001800d0c86 0x15b2012c033003e 0x942be8757008a)))) (q (q (q (w 0x96001801f0066 0xaa013c0270059 0x1484233842903ee 0x33a01ac37d046e) (w 0xedc0e987570056 0x6fc1b480130762 0x1c0f78659007a 0x514209840504de)) (q (w 0x7c1be802d006a 0x51420980270066 0xc0068011004a 0x16c41de80208027) (w 0x1b942d440218b66 0x16e4214850b0a3a 0xc009859f0042 0x7e437d4021800e))) (q (q (w 0xea4023402584de 0x142c288851d09d6 0x74013c5b90852 0x9407c8405000e) (w 0x113414e80030d36 0x44010801304de 0x3e409981c6804b 0xca400e8025004e)) (q (w 0x9bc2268405082e 0xc00680130042 0xe2d58011000e 0xdbc1bb8445043d) (w 0x24226802d05fe 0x37c31c4009801a 0xa7c04c81430016 0x2420785f3005a))))) (q (q (q (q (w 0xa004c003001a 0x462f9800905c6 0xc008840f0c85 0x41400040098012) (w 0x14242ed80170d06 0x169c2be81d50852 0xe6400140018b72 0x162c00480008023)) (q (w 0x7c008856d08a2 0x4e3a0840c8003 0x1eda00bc00d005d 0xc0008017073e) (w 0x1d4c35c81a88003 0x17541bb83eb088e 0x103c17f80290032 0x12540468214802f))) (q (q (w 0xfc19c85cd01b6 0x1f6c0a785ef02fa 0x62c021822d0b96 0x121c24e855b03c2) (w 0x142c2ff851508da 0x113413280170852 0x15f42c5800d081e 0x442dc859f08a2)) (q (w 0xc0048001000e 0x34089840c8003 0x16b200bc0010006 0x16c0db40198002) (w 0x63c1358105063e 0x17342b687eb0202 0x10ec11a830d08ba 0xdf4265843f0d52)))) (q (q (q (w 0x17fc00f857d0032 0x14242ed851109d6 0x10a4285851d0b4e 0x5e00b80090b72) (w 0x138a00cc00108a9 0x156c159860300ae 0x8d4186801b0986 0x1aa4319843f0876)) (q (w 0x15f42d6837d0996 0x142426a85ff063e 0x144427585a70b3e 0x16e4214850b0a3a) (w 0x64137844d080a 0x1c00680170026 0x4e00080090006 0x156a00bc55909b5))) (q (q (w 0x15f41be863300da 0x142c28e801f066e 0xa442d685b90852 0x4c00b801109b6) (w 0x1d2400180090002 0xc000801309b6 0xe22780018b56 0xdc00686210899)) (q (w 0x70a004c001000e 0x40038037076a 0x16b4020855a8023 0x1adc00881ff0a6e) (w 0x4cc00282df0e42 0xc9c3a9870906de 0x114c13f82cb001e 0xdc006839b0012))))))) (q (q (q (w 0x405d80030afa 0x61c0554005800e 0xdc1e78030801f 0x3a008c0070176) (w 0x8c00887c304ba 0xb400582f70126 0x2ec1b8836f0ea6 0x172007c3fd000e)) (q (w 0x1e7c2d684b50f1e 0x6f402f83b9079e 0xe3c05c86b70072 0xcac00582f706da) (w 0x3c16f8721005a 0x112c2be8005073a 0x2ec004845304fe 0x34001839b0632))) (q (q (w 0x167c0038001006e 0xe740074005800e 0xdc1cd800506f2 0x114c13f844b0006) (w 0x405d800d0012 0xc6417d4005800e 0xf3401680150e02 0x34229827f000a)) (q (w 0x400380bb006e 0x2d2001c0090006 0xc014803701ea 0xdc1cc80070002) (w 0x70002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h47 h50 h58 h59 h61 h64 h89 h105 h107 h112 h114 h120 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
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
  have u111 := (R u47 Z2382 47)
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
  have u45 := (R u48 (R u47 (R u43 Z2383 43) 47) 48)
  have u39 := (R u48 (R u47 (R u43 Z2387 43) 47) 48)
  have u63 := (R u48 (R u47 (R u43 Z2388 43) 47) 48)
  have u15 := (R u48 (R u47 (R u43 Z2389 43) 47) 48)
  have u49 := (R u113 Z2488 113)
  have u109 := (R (R (R Z4133 u45 45) u50 50) u114 114)
  have u127 := (R (R (R Z4152 u50 50) u63 63) u114 114)
  have good : Claims4 f s940681 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1412,(R (R Z2802 u114 114) u120 120),(R u1 Z16 1)⟩,⟨Z574,Z1587,Z3386,Z574⟩,⟨Z911,(R u109 Z1895 109),Z3833,Z911⟩,⟨(R u56 Z1181 56),(R u48 Z2343 48),Z4085,(R u56 Z1181 56)⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1476 u89 89) u125 125),(R (R u56 Z2885 56) u64 64),(R u70 Z279 70)⟩,⟨(R u6 Z647 6),(R u1 Z1649 1),Z3572,(R u6 Z647 6)⟩,⟨Z985,(R u71 Z1988 71),Z3876,Z985⟩,⟨Z1312,(R u121 (R u113 Z2532 113) 121),Z4117,Z1312⟩⟩,⟨⟨Z437,Z1506,(R (R Z3183 u58 58) u61 61),Z437⟩,⟨(R u71 Z720 71),Z1746,Z3635,(R u71 Z720 71)⟩,⟨Z1041,Z2126,Z4032,Z1041⟩,⟨(R (R Z1371 u89 89) u123 123),(R u56 Z2654 56),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z506,Z1531,Z3327,Z506⟩,⟨(R u65 Z830 65),Z1839,Z3762,(R u65 Z830 65)⟩,⟨(R u70 Z1100 70),Z2264,Z4060,(R u70 Z1100 70)⟩,⟨Z1388,Z2729,Z1388,Z1388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1421,(R u56 Z2810 56),(R u65 Z33 65)⟩,⟨Z579,(R Z1612 u64 64),Z3417,Z579⟩,⟨Z926,(R u6 Z1918 6),Z3858,Z926⟩,⟨(R u57 Z1220 57),(R u109 Z2362 109),Z4091,(R u57 Z1220 57)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1480 u89 89) u125 125),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u71 Z312 71)⟩,⟨(R u6 Z653 6),(R u65 Z1679 65),Z3591,(R u6 Z653 6)⟩,⟨Z995,(R u71 Z2000 71),Z3881,Z995⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z2616 u49 49) u59 59),(R (R Z4148 u50 50) u114 114),(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z451,Z1512,(R (R Z3209 u122 122) u125 125),Z451⟩,⟨(R Z735 u111 111),Z1778,Z3658,(R Z735 u111 111)⟩,⟨(R Z1056 u69 69),Z2154,(R (R Z4041 u50 50) u114 114),(R Z1056 u69 69)⟩,⟨Z1375,(R u56 Z2665 56),Z1375,Z1375⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z1536,Z3335,(R (R Z525 u67 67) u107 107)⟩,⟨Z856,Z1847,Z3787,Z856⟩,⟨Z1110,(R (R Z2272 u107 107) u112 112),Z4065,Z1110⟩,⟨Z1393,(R u113 Z2745 113),Z1393,Z1393⟩⟩⟩,⟨⟨⟨Z187,Z1433,(R u127 Z2847 127),Z187⟩,⟨(R u109 Z610 109),(R u128 Z1620 128),Z3439,(R u109 Z610 109)⟩,⟨Z939,(R u70 Z1938 70),Z3862,Z939⟩,⟨(R u57 Z1231 57),(R u48 (R u47 Z2437 47) 48),Z4099,(R u57 Z1231 57)⟩⟩,⟨⟨Z391,Z1485,(R u128 Z3095 128),Z391⟩,⟨(R u70 Z668 70),Z1704,Z3613,(R u70 Z668 70)⟩,⟨Z1002,(R u56 (R u48 Z2028 48) 56),Z4018,Z1002⟩,⟨(R Z1345 u59 59),Z2627,Z4156,(R Z1345 u59 59)⟩⟩,⟨⟨Z466,Z1517,(R u128 (R u127 Z3294 127) 128),Z466⟩,⟨Z771,Z1799,Z3708,Z771⟩,⟨(R u6 Z1071 6),(R (R Z2166 u105 105) u122 122),Z4048,(R u6 Z1071 6)⟩,⟨Z1380,Z2683,Z1380,Z1380⟩⟩,⟨⟨(R Z552 u44 44),(R u127 Z1569 127),Z3372,(R Z552 u44 44)⟩,⟨Z882,Z1851,Z3803,Z882⟩,⟨(R u71 Z1150 71),(R (R (R u109 (R Z2325 u105 105) 109) u111 111) u125 125),Z4072,(R u71 Z1150 71)⟩,⟨Z1403,(R u56 Z2756 56),Z1403,Z1403⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z1451 u61 61),(R (R u56 Z2880 56) u64 64),(R u6 Z263 6)⟩,⟨(R u109 Z622 109),(R u128 Z1633 128),Z3500,(R u109 Z622 109)⟩,⟨(R Z950 u67 67),(R u70 Z1946 70),Z3868,(R Z950 u67 67)⟩,⟨Z1269,(R u121 (R u113 Z2525 113) 121),Z4108,Z1269⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1492,Z3158,(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z677 70),Z1724,Z3618,(R u70 Z677 70)⟩,⟨Z1022,(R u57 Z2072 57),Z4026,Z1022⟩,⟨Z1353,(R Z2645 u123 123),Z1353,Z1353⟩⟩,⟨⟨(R u43 Z484 43),Z1526,Z3318,(R u43 Z484 43)⟩,⟨(R u1 Z795 1),Z1828,Z3721,(R u1 Z795 1)⟩,⟨(R u70 Z1091 70),(R u47 (R u43 Z2183 43) 47),Z4052,(R u70 Z1091 70)⟩,⟨Z1384,(R (R Z2699 u114 114) u120 120),Z1384,Z1384⟩⟩,⟨⟨Z563,(R u127 Z1576 127),Z3380,Z563⟩,⟨Z898,(R u109 Z1883 109),Z3827,Z898⟩,⟨(R u71 Z1156 71),Z2329,Z4078,(R u71 Z1156 71)⟩,⟨Z1407,Z2787,Z1407,Z1407⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1415,(R (R Z2805 u114 114) u120 120),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z575,Z1595,Z3388,Z575⟩,⟨Z913,(R Z1901 u69 69),Z3835,Z913⟩,⟨Z1200,(R u48 Z2345 48),Z4087,Z1200⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z1477 u89 89) u125 125),(R u57 Z2928 57),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z648 6),(R u65 Z1670 65),Z3575,(R u6 Z648 6)⟩,⟨Z992,(R u71 Z1991 71),Z3877,Z992⟩,⟨(R (R Z1317 u89 89) u122 122),(R (R u113 Z2537 113) u114 114),Z4118,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z440,Z1508,(R (R Z3184 u58 58) u64 64),Z440⟩,⟨(R u71 Z723 71),(R u43 Z1754 43),Z3641,(R u71 Z723 71)⟩,⟨Z1048,(R (R Z2138 u44 44) u58 58),Z4033,Z1048⟩,⟨(R (R Z1372 u89 89) u123 123),Z2655,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z512,Z1533,Z3328,Z512⟩,⟨(R u113 (R u65 Z834 65) 113),Z1841,Z3763,(R u113 (R u65 Z834 65) 113)⟩,⟨(R u70 Z1102 70),Z2265,Z4061,(R u70 Z1102 70)⟩,⟨Z1390,(R u113 Z2732 113),Z1390,Z1390⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1422,(R u56 Z2813 56),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z580,(R Z1613 u64 64),Z3432,Z580⟩,⟨Z929,(R u6 Z1920 6),Z3859,Z929⟩,⟨(R u57 Z1223 57),(R u109 Z2363 109),(R (R Z4095 u50 50) u114 114),(R u57 Z1223 57)⟩⟩,⟨⟨(R u71 Z313 71),Z1481,(R (R (R Z3074 u58 58) u59 59) u64 64),(R u71 Z313 71)⟩,⟨(R u70 Z661 70),(R u113 (R u65 Z1682 65) 113),Z3596,(R u70 Z661 70)⟩,⟨Z997,(R Z2005 u111 111),Z4015,Z997⟩,⟨(R Z1321 u122 122),(R (R Z2618 u49 49) u59 59),(R (R Z4150 u50 50) u114 114),(R Z1321 u122 122)⟩⟩,⟨⟨Z454,Z1513,(R u128 (R u127 Z3246 127) 128),Z454⟩,⟨Z739,(R (R Z1794 u67 67) u107 107),Z3661,Z739⟩,⟨Z1057,Z2156,Z4042,Z1057⟩,⟨Z1376,(R u56 Z2666 56),Z1376,Z1376⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z1545,Z3337,(R (R Z526 u67 67) u107 107)⟩,⟨Z872,Z1848,Z3789,Z872⟩,⟨(R u7 Z1127 7),(R (R Z2274 u107 107) u112 112),Z4066,(R u7 Z1127 7)⟩,⟨Z1394,(R Z2750 u125 125),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1439,(R u127 Z2849 127),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u109 Z613 109),(R u128 Z1622 128),Z3441,(R u109 Z613 109)⟩,⟨Z942,(R u70 Z1940 70),Z3863,Z942⟩,⟨(R u57 Z1232 57),(R u48 (R u47 Z2444 47) 48),Z4100,(R u57 Z1232 57)⟩⟩,⟨⟨(R u65 Z396 65),Z1488,(R u128 Z3096 128),(R u65 Z396 65)⟩,⟨(R u70 Z670 70),(R (R Z1716 u2 2) u50 50),Z3614,(R u70 Z670 70)⟩,⟨Z1004,(R (R (R Z2061 u72 72) u112 112) u120 120),Z4019,Z1004⟩,⟨(R Z1346 u59 59),(R u113 Z2633 113),Z4160,(R Z1346 u59 59)⟩⟩,⟨⟨(R Z468 u66 66),Z1518,(R u128 (R u127 Z3297 127) 128),(R Z468 u66 66)⟩,⟨(R (R Z789 u72 72) u112 112),(R Z1820 u44 44),Z3710,(R (R Z789 u72 72) u112 112)⟩,⟨(R u6 Z1073 6),(R (R Z2167 u105 105) u122 122),Z4049,(R u6 Z1073 6)⟩,⟨Z1381,Z2693,Z1381,Z1381⟩⟩,⟨⟨Z555,(R u127 Z1570 127),Z3373,Z555⟩,⟨(R (R Z894 u66 66) u114 114),Z1852,Z3806,(R (R Z894 u66 66) u114 114)⟩,⟨(R u71 Z1152 71),(R (R (R u109 Z2326 109) u111 111) u125 125),Z4074,(R u71 Z1152 71)⟩,⟨Z1404,(R u56 Z2757 56),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1457,(R (R u56 Z2881 56) u64 64),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u109 Z625 109),Z1634,Z3512,(R u109 Z625 109)⟩,⟨Z951,(R u70 Z1949 70),Z3873,Z951⟩,⟨(R Z1291 u58 58),(R u121 (R u113 Z2528 113) 121),Z4110,(R Z1291 u58 58)⟩⟩,⟨⟨Z421,Z1493,(R (R (R Z3179 u58 58) u61 61) u64 64),Z421⟩,⟨(R u70 Z679 70),Z1730,Z3619,(R u70 Z679 70)⟩,⟨Z1032,(R u57 Z2074 57),Z4027,Z1032⟩,⟨Z1354,Z2647,Z1354,Z1354⟩⟩,⟨⟨(R u43 Z490 43),Z1528,Z3319,(R u43 Z490 43)⟩,⟨(R u1 Z798 1),Z1829,Z3724,(R u1 Z798 1)⟩,⟨(R u70 Z1093 70),(R u47 (R u43 Z2188 43) 47),(R (R Z4056 u50 50) u114 114),(R u70 Z1093 70)⟩,⟨Z1385,(R (R Z2721 u49 49) u61 61),Z1385,Z1385⟩⟩,⟨⟨Z567,(R u127 Z1578 127),Z3382,Z567⟩,⟨Z900,(R u109 Z1886 109),Z3828,Z900⟩,⟨Z1163,(R u48 Z2340 48),Z4079,Z1163⟩,⟨Z1409,Z2788,Z1409,Z1409⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1416,Z2806,(R u65 Z31 65)⟩,⟨Z576,(R Z1609 u64 64),Z3390,Z576⟩,⟨Z916,(R u6 Z1912 6),Z3837,Z916⟩,⟨(R (R Z1213 u72 72) u120 120),(R u109 Z2360 109),Z4088,(R (R Z1213 u72 72) u120 120)⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15) u39 39),(R Z1478 u125 125),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),(R (R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15) u39 39)⟩,⟨(R u6 Z650 6),(R u65 Z1673 65),Z3579,(R u6 Z650 6)⟩,⟨Z993,(R u71 Z1994 71),Z3878,Z993⟩,⟨(R (R Z1318 u89 89) u122 122),Z2594,Z4121,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R Z442 u2 2),Z1509,(R u128 Z3198 128),(R Z442 u2 2)⟩,⟨(R u71 Z726 71),(R u43 Z1760 43),Z3654,(R u71 Z726 71)⟩,⟨(R Z1051 u69 69),(R (R Z2140 u44 44) u58 58),Z4035,(R Z1051 u69 69)⟩,⟨(R Z1373 u123 123),Z2657,(R Z1373 u123 123),(R Z1373 u123 123)⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z1534,Z3331,(R (R Z522 u67 67) u107 107)⟩,⟨(R u113 (R u65 Z837 65) 113),Z1845,Z3784,(R u113 (R u65 Z837 65) 113)⟩,⟨(R u70 Z1103 70),Z2269,Z4063,(R u70 Z1103 70)⟩,⟨Z1391,(R u113 Z2738 113),Z1391,Z1391⟩⟩⟩,⟨⟨⟨Z141,Z1428,(R u127 Z2843 127),Z141⟩,⟨(R (R (R Z602 u5 5) u15 15) u45 45),Z1614,Z3434,(R (R (R Z602 u5 5) u15 15) u45 45)⟩,⟨Z931,(R u6 Z1924 6),Z3860,Z931⟩,⟨(R u57 Z1226 57),(R u109 Z2365 109),Z4096,(R u57 Z1226 57)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1482,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z664 70),(R u113 (R u65 Z1685 65) 113),Z3602,(R u70 Z664 70)⟩,⟨Z998,(R u56 Z2023 56),Z4016,Z998⟩,⟨Z1322,(R u113 Z2621 113),(R (R Z4151 u50 50) u114 114),Z1322⟩⟩,⟨⟨Z457,Z1514,(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127),Z457⟩,⟨(R u48 Z755 48),(R (R Z1796 u67 67) u107 107),Z3665,(R u48 Z755 48)⟩,⟨(R u6 Z1060 6),Z2161,Z4043,(R u6 Z1060 6)⟩,⟨Z1378,Z2681,Z1378,Z1378⟩⟩,⟨⟨Z529,(R u127 Z1564 127),Z3339,Z529⟩,⟨Z873,Z1849,Z3791,Z873⟩,⟨(R u71 Z1144 71),(R u109 Z2311 109),(R (R Z4070 u50 50) u114 114),(R u71 Z1144 71)⟩,⟨Z1395,Z2753,Z1395,Z1395⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1449,(R u127 Z2850 127),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u109 Z616 109),(R u128 Z1623 128),Z3443,(R u109 Z616 109)⟩,⟨(R Z945 u67 67),(R u70 Z1941 70),Z3864,(R Z945 u67 67)⟩,⟨(R u57 Z1234 57),(R u48 Z2450 48),(R (R Z4106 u50 50) u114 114),(R u57 Z1234 57)⟩⟩,⟨⟨(R u65 Z399 65),Z1490,(R u128 Z3097 128),(R u65 Z399 65)⟩,⟨(R u70 Z674 70),(R (R Z1718 u2 2) u50 50),Z3615,(R u70 Z674 70)⟩,⟨Z1013,(R (R (R Z2063 u72 72) u112 112) u120 120),Z4020,Z1013⟩,⟨(R Z1347 u59 59),(R u113 Z2636 113),Z4165,(R Z1347 u59 59)⟩⟩,⟨⟨(R Z469 u66 66),Z1519,(R u128 (R (R Z3316 u112 112) u120 120) 128),(R Z469 u66 66)⟩,⟨(R (R Z790 u72 72) u112 112),(R Z1824 u44 44),Z3716,(R (R Z790 u72 72) u112 112)⟩,⟨(R u70 Z1086 70),(R (R Z2168 u105 105) u122 122),Z4050,(R u70 Z1086 70)⟩,⟨Z1382,(R (R Z2694 u114 114) u120 120),Z1382,Z1382⟩⟩,⟨⟨Z557,(R u127 Z1573 127),Z3375,Z557⟩,⟨(R (R Z895 u66 66) u114 114),(R (R (R Z1874 u5 5) u39 39) u45 45),Z3823,(R (R Z895 u66 66) u114 114)⟩,⟨(R u71 Z1153 71),(R (R u109 (R Z2327 u105 105) 109) u125 125),Z4075,(R u71 Z1153 71)⟩,⟨Z1405,(R u56 Z2767 56),Z1405,Z1405⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1462,(R (R u56 Z2883 56) u64 64),(R u70 Z277 70)⟩,⟨(R Z627 u69 69),(R u1 Z1644 1),Z3564,(R Z627 u69 69)⟩,⟨Z976,(R u70 Z1950 70),Z3874,Z976⟩,⟨(R Z1292 u58 58),(R u121 (R u113 Z2529 113) 121),Z4111,(R Z1292 u58 58)⟩⟩,⟨⟨Z424,Z1494,(R (R (R Z3180 u58 58) u61 61) u64 64),Z424⟩,⟨Z682,(R (R Z1742 u66 66) u114 114),Z3620,Z682⟩,⟨Z1034,(R u57 (R u43 Z2078 43) 57),Z4029,Z1034⟩,⟨Z1365,(R u56 Z2652 56),Z1365,Z1365⟩⟩,⟨⟨Z501,Z1529,Z3320,Z501⟩,⟨(R u65 Z824 65),Z1834,Z3756,(R u65 Z824 65)⟩,⟨(R u70 Z1095 70),(R (R (R u43 Z2194 43) u44 44) u59 59),Z4057,(R u70 Z1095 70)⟩,⟨Z1386,(R (R Z2722 u49 49) u61 61),Z1386,Z1386⟩⟩,⟨⟨Z568,(R u127 Z1579 127),Z3384,Z568⟩,⟨Z903,(R u109 Z1889 109),Z3829,Z903⟩,⟨(R u56 Z1172 56),(R u48 Z2341 48),(R (R Z4083 u50 50) u114 114),(R u56 Z1172 56)⟩,⟨Z1410,(R (R Z2800 u114 114) u120 120),Z1410,Z1410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1417,(R u56 Z2807 56),(R u65 Z32 65)⟩,⟨Z578,(R Z1610 u64 64),Z3410,Z578⟩,⟨(R Z919 u3 3),(R u6 Z1915 6),Z3854,(R Z919 u3 3)⟩,⟨(R (R Z1214 u72 72) u120 120),(R u109 Z2361 109),Z4090,(R (R Z1214 u72 72) u120 120)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1479 u89 89) u125 125),Z3052,(R u71 Z311 71)⟩,⟨(R u6 Z651 6),(R u113 (R u65 Z1676 65) 113),Z3589,(R u6 Z651 6)⟩,⟨Z994,(R u71 Z1997 71),Z3879,Z994⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R Z2615 u49 49) u59 59),(R (R Z4147 u50 50) u114 114),(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z450,Z1510,(R u128 Z3200 128),Z450⟩,⟨(R u71 Z729 71),Z1775,Z3656,(R u71 Z729 71)⟩,⟨(R Z1053 u69 69),(R (R Z2141 u44 44) u58 58),Z4036,(R Z1053 u69 69)⟩,⟨(R (R Z1374 u89 89) u123 123),(R u56 Z2664 56),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z1535,Z3333,(R (R Z524 u67 67) u107 107)⟩,⟨Z845,Z1846,Z3786,Z845⟩,⟨Z1105,(R (R Z2270 u107 107) u112 112),Z4064,Z1105⟩,⟨Z1392,Z2742,Z1392,Z1392⟩⟩⟩,⟨⟨⟨Z161,Z1429,(R u127 Z2846 127),Z161⟩,⟨(R (R (R Z604 u5 5) u15 15) u45 45),(R u128 Z1617 128),Z3437,(R (R (R Z604 u5 5) u15 15) u45 45)⟩,⟨Z933,(R u70 Z1935 70),Z3861,Z933⟩,⟨(R u57 Z1229 57),(R Z2381 u112 112),Z4097,(R u57 Z1229 57)⟩⟩,⟨⟨(R u1 Z377 1),Z1483,(R (R (R Z3078 u44 44) u58 58) u64 64),(R u1 Z377 1)⟩,⟨(R u70 Z667 70),Z1698,Z3603,(R u70 Z667 70)⟩,⟨Z1001,(R u56 (R u48 Z2025 48) 56),Z4017,Z1001⟩,⟨(R Z1344 u59 59),(R u113 Z2624 113),Z4153,(R Z1344 u59 59)⟩⟩,⟨⟨Z463,Z1516,(R u128 (R u127 Z3291 127) 128),Z463⟩,⟨(R u48 Z758 48),(R (R Z1798 u67 67) u107 107),Z3670,(R u48 Z758 48)⟩,⟨(R u6 Z1069 6),(R (R Z2164 u105 105) u122 122),Z4046,(R u6 Z1069 6)⟩,⟨Z1379,Z2682,Z1379,Z1379⟩⟩,⟨⟨(R Z550 u44 44),(R u127 Z1567 127),Z3341,(R Z550 u44 44)⟩,⟨Z876,Z1850,Z3792,Z876⟩,⟨(R u71 Z1146 71),(R (R (R u109 (R Z2323 u105 105) 109) u111 111) u125 125),Z4071,(R u71 Z1146 71)⟩,⟨Z1402,(R u56 Z2755 56),Z1402,Z1402⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z1450 u61 61),(R Z2855 u120 120),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u109 Z619 109),(R u128 Z1626 128),Z3446,(R u109 Z619 109)⟩,⟨(R Z947 u67 67),(R u70 Z1944 70),Z3866,(R Z947 u67 67)⟩,⟨(R u57 Z1235 57),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z4107,(R u57 Z1235 57)⟩⟩,⟨⟨(R u65 Z405 65),Z1491,(R (R Z3102 u122 122) u123 123),(R u65 Z405 65)⟩,⟨(R u70 Z676 70),Z1721,Z3616,(R u70 Z676 70)⟩,⟨Z1019,(R u57 (R u43 Z2067 43) 57),(R (R Z4025 u50 50) u114 114),Z1019⟩,⟨(R Z1348 u59 59),Z2639,(R Z1348 u59 59),(R Z1348 u59 59)⟩⟩,⟨⟨Z474,Z1525,Z3317,Z474⟩,⟨(R (R Z791 u72 72) u112 112),Z1827,Z3719,(R (R Z791 u72 72) u112 112)⟩,⟨(R u70 Z1089 70),(R u47 (R u43 Z2181 43) 47),Z4051,(R u70 Z1089 70)⟩,⟨Z1383,(R (R Z2695 u114 114) u120 120),Z1383,Z1383⟩⟩,⟨⟨Z561,(R u127 Z1575 127),Z3376,Z561⟩,⟨(R (R Z896 u66 66) u114 114),(R u109 Z1880 109),Z3826,(R (R Z896 u66 66) u114 114)⟩,⟨(R u71 Z1155 71),(R (R (R u109 (R Z2328 u105 105) 109) u111 111) u125 125),Z4077,(R u71 Z1155 71)⟩,⟨Z1406,(R u56 Z2768 56),Z1406,Z1406⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1468,(R (R u56 Z2884 56) u64 64),(R u70 Z278 70)⟩,⟨(R u6 Z644 6),(R u1 Z1647 1),Z3566,(R u6 Z644 6)⟩,⟨Z980,(R u70 Z1951 70),Z3875,Z980⟩,⟨Z1307,(R u121 (R u113 Z2531 113) 121),(R (R Z4116 u50 50) u114 114),Z1307⟩⟩,⟨⟨Z431,Z1500,(R (R (R Z3181 u58 58) u61 61) u64 64),Z431⟩,⟨(R u71 Z714 71),(R (R Z1744 u66 66) u114 114),Z3632,(R u71 Z714 71)⟩,⟨Z1035,Z2117,Z4030,Z1035⟩,⟨(R (R Z1370 u89 89) u123 123),(R u56 Z2653 56),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z503,Z1530,Z3321,Z503⟩,⟨(R u113 (R u65 Z828 65) 113),Z1837,Z3759,(R u113 (R u65 Z828 65) 113)⟩,⟨(R u70 Z1097 70),Z2263,Z4058,(R u70 Z1097 70)⟩,⟨Z1387,(R (R Z2726 u49 49) u61 61),Z1387,Z1387⟩⟩,⟨⟨Z569,Z1581,Z3385,Z569⟩,⟨Z907,(R u109 Z1892 109),Z3830,Z907⟩,⟨(R u56 Z1178 56),(R u48 Z2342 48),Z4084,(R u56 Z1178 56)⟩,⟨Z1411,(R (R Z2801 u114 114) u120 120),Z1411,Z1411⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
