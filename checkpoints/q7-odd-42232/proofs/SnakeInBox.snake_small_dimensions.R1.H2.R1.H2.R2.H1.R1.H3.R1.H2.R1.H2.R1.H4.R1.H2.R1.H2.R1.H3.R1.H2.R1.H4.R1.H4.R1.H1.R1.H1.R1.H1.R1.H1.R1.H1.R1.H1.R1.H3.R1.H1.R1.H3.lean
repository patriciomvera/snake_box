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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138554169589866) (lf 286739) (lf 286739)) (lf 16040452267) (lf 12175256455500821782594) (lf 2089087)) (node (lf 30238247673875) (lf 35737953542185) (lf 1531270608053633044) (lf 3457321)) (node (lf 6375858207) (lf 106115557187757) (lf 8523604059) (lf 3457387)) (node (lf 89464347826477860678582308) (lf 106115691421881) (lf 16040943819) (lf 119858847760436))) (node (node (lf 368669) (lf 105564995961004) (lf 6241787981) (lf 16980582593)) (node (lf 10330428900450345598984) (lf 106115288719513) (lf 1540282755110715414) (lf 3359035)) (node (lf 106113677893785) (lf 9298023808194401697948) (lf 1827033) (lf 3473785)) (node (lf 8560118009301034107016) (lf 13624729795) (lf 130307833036972) (lf 138550679928886))) (node (node (lf 1543675923) (lf 103916265447573) (lf 6376005711) (lf 3211529)) (node (lf 102814874558611) (lf 34638710399019) (lf 12765561280206010400794) (lf 3375433)) (node (lf 29140078370853) (lf 69823216672799) (lf 1612349146718330918) (lf 3506559)) (node (lf 7315234859) (lf 4899528771) (lf 140203773485231) (lf 126456722931776))) (node (node (lf 46732801155093) (lf 105015642742935) (lf 114912858317001) (lf 3195157)) (node (lf 10537361557) (lf 35738222026805) (lf 14832853205) (lf 3473751)) (node (lf 56628540203047) (lf 140200551833775) (lf 66527500509225) (lf 102265856147496)) (node (lf 8707709976289488486564) (lf 12101532530700077006856) (lf 206716307046456) (lf 138552693194836)))) (node (node (node (node (lf 1597587) (lf 139654889193596) (lf 1597587) (lf 1597587)) (lf 8781505959783715651750) (lf 120410282221763) (lf 210015244501054)) (node (lf 3691175955) (lf 66524279119913) (lf 990910679573102740) (lf 3260715)) (node (lf 12819095707) (lf 103916399665309) (lf 8523604047) (lf 3441009)) (node (lf 97318121824421) (lf 12953575585) (lf 1941613) (lf 136351522422836))) (node (node (lf 1679517) (lf 3959857203) (lf 7315628109) (lf 3162371)) (node (lf 88520954912905) (lf 136901614297241) (lf 136903762026697) (lf 3277117)) (node (lf 2617548835) (lf 35738356244535) (lf 1810641) (lf 3219847)) (node (lf 129204361732267) (lf 46734143692867) (lf 8523735147) (lf 116560715481146))) (node (node (lf 5570256915) (lf 101167217803412) (lf 6375989319) (lf 3244301)) (node (lf 120409073868947) (lf 11584834534455804051482) (lf 122060556427466) (lf 3244363)) (node (lf 99517145063587) (lf 106115691405495) (lf 16040911015) (lf 100065759117336)) (node (lf 7315234853) (lf 6912811079) (lf 1144045712696983726) (lf 139650862661696))) (node (node (lf 117108257235091) (lf 855785096552431766) (lf 696403) (lf 3162395)) (node (lf 12684894365) (lf 33539064504349) (lf 121510733455565) (lf 3277149)) (node (lf 127004935774371) (lf 9371810785588751548574) (lf 136904835670185) (lf 119858042454056)) (node (lf 4228259887) (lf 128107132035269) (lf 16712016089) (lf 138553095848026)))) (node (node (node (lf 40134926082057) (lf 3288703017) (lf 129207314768067) (lf 17114587327)) (node (lf 100615985504407) (lf 66524816023577) (lf 990910679573102740) (lf 3391797)) (node (lf 14966841503) (lf 106115557138605) (lf 17114587355) (lf 3391859)) (node (lf 128105521160357) (lf 7121298999747529801888) (lf 68726792478797) (lf 105565330604086))) (node (node (lf 647199) (lf 3691405347) (lf 14027432133) (lf 3227907)) (node (lf 7969822190145161576596) (lf 101716973658265) (lf 14564270233) (lf 3309887)) (node (lf 11208532131) (lf 35738356211743) (lf 999920078052524192) (lf 3441021)) (node (lf 129205167055019) (lf 117111478853827) (lf 7449927727) (lf 128655343566906))) (node (node (lf 10403111059) (lf 34638441930791) (lf 13893198023) (lf 3162383)) (node (lf 6241361947) (lf 103916399583387) (lf 122060489179290) (lf 3211601)) (node (lf 98967322140834) (lf 106115691372719) (lf 7047274569) (lf 1245208)) (node (lf 12684992683) (lf 127007083520195) (lf 1657385143260479568) (lf 136352864600136))) (node (node (lf 117108525703317) (lf 31339772813337) (lf 680003) (lf 3277089)) (node (lf 2214846491) (lf 35738221977629) (lf 16980353237) (lf 3514795)) (node (lf 100617059360931) (lf 1581121) (lf 136355079848104) (lf 136350717116456)) (node (lf 7449468971) (lf 7969930299079227113608) (lf 2072701) (lf 2031736)))) (node (node (node (lf 110512261243017) (lf 97318524526761) (lf 1679437) (lf 2089209)) (node (lf 1253401) (lf 101717107974313) (lf 188022797254726) (lf 3408183)) (node (lf 35736342732825) (lf 139100905971885) (lf 140202699612367) (lf 3375481)) (node (lf 8560118009301034123428) (lf 5033746499) (lf 139104127639757) (lf 1490998))) (node (node (lf 1695903) (lf 11363464596172608782372) (lf 8707854109071898132676) (lf 3449251)) (node (lf 1269787) (lf 136901614182553) (lf 52233044189211) (lf 3440961)) (node (lf 1368227) (lf 69823216705591) (lf 1925315) (lf 3383707)) (node (lf 1417261) (lf 116561655931074) (lf 61030076833839) (lf 109964048269376))) (node (node (lf 46730922074131) (lf 11437260579666835947542) (lf 8781650092566125297862) (lf 3293455)) (node (lf 4093878293) (lf 855787295844155546) (lf 68725718605853) (lf 3424597)) (node (lf 56628003282983) (lf 105015911309471) (lf 57731273269289) (lf 138548666662936)) (node (lf 15906250925) (lf 1646665) (lf 679987) (lf 1736788))) (node (node (lf 954848893111279762) (lf 66524816023607) (lf 1744981) (lf 3309861)) (node (lf 4228112411) (lf 68723570810925) (lf 139103053717709) (lf 3457383)) (node (lf 1035927981531652258) (lf 11806208975238779568176) (lf 1630363545428901930) (lf 102266661453876)) (node (lf 11879702699) (lf 8560262142083443753096) (lf 208915598639164) (lf 136354877866086))))) (node (node (node (node (node (lf 548883) (lf 139653681234026) (lf 548883) (lf 548883)) (lf 12819226791) (lf 12175328513094859710530) (lf 69826438225983)) (node (lf 1677910035) (lf 35737953542169) (lf 119311307415701) (lf 3162411)) (node (lf 10805829787) (lf 106115557187741) (lf 6376087583) (lf 3285391)) (node (lf 89464347826474012186542088) (lf 12953575613) (lf 16040943787) (lf 1474612))) (node (node (lf 630813) (lf 105564995961000) (lf 7315529805) (lf 2072769)) (node (lf 10330428900450345582600) (lf 136902151184567) (lf 14564368585) (lf 3391803)) (node (lf 10805813401) (lf 9298023808194401632412) (lf 1827025) (lf 3506553)) (node (lf 1400875) (lf 1630403) (lf 138554371571884) (lf 139650191573046))) (node (node (lf 1812111379) (lf 103915996881045) (lf 7449747535) (lf 3227913)) (node (lf 120409073885339) (lf 33539064487979) (lf 12765570287405265141786) (lf 3457353)) (node (lf 1315075283132653602) (lf 96111964126363120197550110) (lf 1612345848116068390) (lf 3539327)) (node (lf 4094042157) (lf 56629748359235) (lf 140203773452495) (lf 128655746220096))) (node (node (lf 46732801187861) (lf 104465954168998) (lf 14027448521) (lf 3227925)) (node (lf 12684861595) (lf 35738222026797) (lf 14832853197) (lf 3490135)) (node (lf 10846928735012546469922) (lf 140200551833759) (lf 136904835915977) (lf 105564391079976)) (node (lf 1433647) (lf 128106595147973) (lf 25233924152) (lf 139652204838996)))) (node (node (node (lf 1597603) (lf 1450033) (lf 129207314784459) (lf 1720444884026638398)) (node (lf 3691241495) (lf 66524279119897) (lf 120960776315028) (lf 3309867)) (node (lf 14966579355) (lf 139100906021045) (lf 8523603999) (lf 3457393)) (node (lf 128104447402149) (lf 12953559225) (lf 8389501035) (lf 138550545711156))) (node (node (lf 1679533) (lf 3557187619) (lf 13758980293) (lf 3187075)) (node (lf 101715631349909) (lf 106115288703145) (lf 119311307448473) (lf 3162431)) (node (lf 2885984291) (lf 35738356244527) (lf 1810593) (lf 3375485)) (node (lf 102815948431523) (lf 46734412161093) (lf 7449960495) (lf 119859250413626))) (node (node (lf 82814444134824463330082835) (lf 103366241058964) (lf 7449731143) (lf 3260685)) (node (lf 837756402579759250) (lf 11584825526706189451290) (lf 122060556427418) (lf 3293515)) (node (lf 99517413499043) (lf 106115691405487) (lf 1071984270166769830) (lf 102264782405656)) (node (lf 7315365933) (lf 6912794691) (lf 1076488969238724782) (lf 1638472))) (node (node (lf 117108525670547) (lf 104465886920854) (lf 6107603027) (lf 3195163)) (node (lf 12684861589) (lf 68723570860085) (lf 139103053766869) (lf 3162463)) (node (lf 100617059377319) (lf 9371810785588751483038) (lf 136355080093896) (lf 1376296)) (node (lf 7449485359) (lf 128107668906181) (lf 16712016057) (lf 139652607492186)))) (node (node (node (lf 145138219417609) (lf 4362477613) (lf 981897982156300482) (lf 140203706269886)) (node (lf 100615985488019) (lf 66524279021593) (lf 6376022087) (lf 3424565)) (node (lf 8191210140627843104918) (lf 106115557138589) (lf 14967070879) (lf 3424627)) (node (lf 128104447385737) (lf 1597507) (lf 68726792478765) (lf 109963377180726))) (node (node (lf 647215) (lf 3691405331) (lf 14832738501) (lf 3260675)) (node (lf 7969822186296669536392) (lf 136901614280873) (lf 16711884953) (lf 3350935)) (node (lf 11476967587) (lf 69823350956087) (lf 1925351) (lf 3473789)) (node (lf 129205167022243) (lf 117111747289283) (lf 8523735119) (lf 136351925076026))) (node (node (lf 84672462880915) (lf 30239992635415) (lf 14966972619) (lf 3211535)) (node (lf 2214830101) (lf 105015911211163) (lf 1810525) (lf 3342673)) (node (lf 98967590576290) (lf 106115691372703) (lf 7047274537) (lf 126454038577176)) (node (lf 15906218155) (lf 127007486189767) (lf 1657385143260479536) (lf 138551887888456))) (node (node (lf 117110136316053) (lf 66524279136309) (lf 679955) (lf 3178789)) (node (lf 2214846487) (lf 68723839311925) (lf 14832803997) (lf 3359079)) (node (lf 127005875298467) (lf 35738356260913) (lf 1925227) (lf 138549740404776)) (node (lf 4228243495) (lf 8560226109437932765320) (lf 68726792364093) (lf 2064508)))) (node (node (node (lf 11275534473) (lf 106114751783081) (lf 6241755211) (lf 17114800321)) (node (lf 18143619768341) (lf 101717107974297) (lf 188022797254678) (lf 3424567)) (node (lf 1297054836638056472) (lf 139100905971869) (lf 140202699612319) (lf 3408249)) (node (lf 8560081976655523119240) (lf 13356277955) (lf 139104127639725) (lf 126456051843126))) (node (node (lf 1695919) (lf 11363464596172608782356) (lf 1695823) (lf 3482023)) (node (lf 10404224882845128286226) (lf 9150449853405433495704) (lf 51133398278171) (lf 3522881)) (node (lf 1400995) (lf 69823216705583) (lf 1925283) (lf 3408255)) (node (lf 3288703019) (lf 116561924366530) (lf 69826438291535) (lf 116561118134336))) (node (node (lf 46732801122323) (lf 11437233557518980268054) (lf 1712209) (lf 3326223)) (node (lf 6241361941) (lf 103366643761306) (lf 68725718556749) (lf 3359063)) (node (lf 56628540153895) (lf 140200551866551) (lf 8121032777) (lf 139648178307096)) (node (lf 12684992677) (lf 12101532530700077023300) (lf 24830951474) (lf 126458065109076))) (node (node (lf 954862087519248530) (lf 31339772715033) (lf 51132995624981) (lf 3227943)) (node (lf 6375596059) (lf 68723570810909) (lf 139103053717661) (lf 3359083)) (node (lf 1384489) (lf 11806208975238779568160) (lf 131407546245323) (lf 105565196386356)) (node (lf 12819243183) (lf 1663051) (lf 16980484317) (lf 138553901154406))))) (node (node (node (node (node (lf 141841429446674) (lf 138555109113976) (lf 141841429446674) (lf 141841429446674)) (lf 16040452263) (lf 120410416455883) (lf 210015244632158)) (node (lf 2080579607) (lf 66524816023605) (lf 121510330671253) (lf 3195179)) (node (lf 12819112095) (lf 139101174472891) (lf 69825364451407) (lf 3375473)) (node (lf 89464347826477860678582280) (lf 106115691389105) (lf 15772246187) (lf 126455917625396))) (node (node (lf 147339658756124) (lf 105564995944616) (lf 6241755205) (lf 2040001)) (node (lf 88520954929301) (lf 101717107875993) (lf 16711885013) (lf 3440955)) (node (lf 12953329817) (lf 9298023808193998979228) (lf 1826977) (lf 3539321)) (node (lf 10994520702001000833058) (lf 1663171) (lf 1957999) (lf 105565599039546))) (node (node (lf 3422724115) (lf 103366442524836) (lf 5302214727) (lf 3178765)) (node (lf 120407194820755) (lf 94902964506261946789871642) (lf 122610379350171) (lf 3162443)) (node (lf 1315079681447600162) (lf 96114251527134608856825886) (lf 13208364209916567142438) (lf 92369177608216)) (node (lf 7315267629) (lf 5302198343) (lf 140203773452463) (lf 136352327729216))) (node (node (lf 10182981046451145187346) (lf 104465954168982) (lf 14027432137) (lf 3277077)) (node (lf 14832345243) (lf 68723839311931) (lf 16980353243) (lf 3359067)) (node (lf 96218610196643) (lf 7084410014100092207262) (lf 136904835915945) (lf 109962437656616)) (node (lf 3288719403) (lf 128107668906183) (lf 206716307046456) (lf 1785946)))) (node (node (node (lf 13020446866) (lf 3288719401) (lf 120410416439491) (lf 1720444884026638398)) (node (lf 87421443301523) (lf 35737953443865) (lf 118761551593620) (lf 3211569)) (node (lf 12819095703) (lf 139100906021037) (lf 12913288357382577569822) (lf 3482023)) (node (lf 128104984289447) (lf 12953559201) (lf 7315742797) (lf 139650057355316))) (node (node (lf 13691617436) (lf 3557187603) (lf 14832738507) (lf 3195139)) (node (lf 101715094446217) (lf 106115288703129) (lf 136903762026649) (lf 3211583)) (node (lf 2886000675) (lf 35738356244511) (lf 1777873) (lf 3391869)) (node (lf 129205167038635) (lf 1459208065542299714) (lf 8523735143) (lf 1523770))) (node (node (lf 10134659219) (lf 846777897163456660) (lf 7449862223) (lf 3293453)) (node (lf 981871590655615122) (lf 105016045559979) (lf 999920078253801626) (lf 3342667)) (node (lf 99517413531813) (lf 106115691405471) (lf 1908841) (lf 105563317338136)) (node (lf 11879686315) (lf 6912860231) (lf 1144045712696787118) (lf 126457259802696))) (node (node (lf 117110136283283) (lf 1515577) (lf 5704933395) (lf 3277083)) (node (lf 14832607389) (lf 68723570860077) (lf 121510733455517) (lf 3318163)) (node (lf 127005338443943) (lf 9371810785588483047582) (lf 136355080093864) (lf 126455112319016)) (node (lf 3154468903) (lf 128106595131529) (lf 16711884985) (lf 1884262)))) (node (node (node (lf 145140366901257) (lf 4362477609) (lf 1053955576194228418) (lf 17114833145)) (node (lf 86871620378770) (lf 94298575369917379513745432) (lf 6376022039) (lf 3522869)) (node (lf 1318945) (lf 139101174472877) (lf 17114587343) (lf 3539315)) (node (lf 128105521225897) (lf 5033730115) (lf 8389501005) (lf 116560447045686))) (node (node (lf 148439304618014) (lf 3959840803) (lf 15906480325) (lf 3350935)) (node (lf 7969822190145161576584) (lf 136901614280857) (lf 136903761928345) (lf 3375425)) (node (lf 1351843) (lf 69823350956079) (lf 1892547) (lf 3539325)) (node (lf 837765199746654370) (lf 117111747322053) (lf 8523735087) (lf 138550948364346))) (node (node (lf 1220629) (lf 34638307581975) (lf 16040714443) (lf 3244303)) (node (lf 4093911069) (lf 104466222637226) (lf 68725718605909) (lf 3375445)) (node (lf 1368103) (lf 140200686117047) (lf 66527500755017) (lf 128653061865496)) (node (lf 11879686309) (lf 113263121064130) (lf 1657385142991847472) (lf 139651399532616))) (node (node (lf 117110136348821) (lf 35737953558569) (lf 6107586627) (lf 3195173)) (node (lf 4228128799) (lf 68723839311917) (lf 16980353229) (lf 3408231)) (node (lf 127005875364007) (lf 35738356228145) (lf 1630363545496281162) (lf 139649252048936)) (node (lf 7449468967) (lf 8560262138234951729288) (lf 208915598770268) (lf 2080894)))) (node (node (node (lf 13423018121) (lf 106114751766697) (lf 7315497035) (lf 2089153)) (node (lf 10330428900450345598996) (lf 136901614297269) (lf 188021991850006) (lf 3506487)) (node (lf 1297071879269629980) (lf 7084401006900703232156) (lf 1144036915530023070) (lf 3424633)) (node (lf 8560118005452542083208) (lf 13624713411) (lf 138554371817676) (lf 128655075131446))) (node (node (lf 13825851550) (lf 11363464594523139899412) (lf 5436465227) (lf 3547567)) (node (lf 10404368998033204142098) (lf 9150449853405299277976) (lf 12765570287955625001034) (lf 3547567)) (node (lf 1351717) (lf 69823216705567) (lf 128658297077922) (lf 3441023)) (node (lf 3020251173) (lf 116561924391109) (lf 140203773485287) (lf 119859653066816))) (node (node (lf 29139004497941) (lf 11437260579666835849238) (lf 5436448841) (lf 3358995)) (node (lf 6241624093) (lf 104466155389082) (lf 68725718556701) (lf 3408215)) (node (lf 56628003266595) (lf 140200551866543) (lf 8121032745) (lf 98967321215016)) (node (lf 15906218149) (lf 12101532526851584983048) (lf 2039929) (lf 128657088397396))) (node (node (lf 954862087519273109) (lf 66524279136297) (lf 1531274456545771588) (lf 3309863)) (node (lf 4228112407) (lf 95507501207548606221221916) (lf 1826911) (lf 3391851)) (node (lf 26940786663461) (lf 11806208975238511067168) (lf 131407546245291) (lf 109963242962996)) (node (lf 11745452199) (lf 58829979623499) (lf 16980484285) (lf 139653412798566))))) (node (node (node (node (node (lf 1335443) (lf 139654620758136) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 129206509478091) (lf 210015244632126)) (node (lf 3691192343) (lf 31339638497305) (lf 120960776315076) (lf 3244331)) (node (lf 10671579287) (lf 103916399665325) (lf 69825364451359) (lf 3408241)) (node (lf 89464347826477860678565896) (lf 106115691323553) (lf 1071986469458493610) (lf 128654940913716))) (node (node (lf 1417373) (lf 3691421747) (lf 7315497029) (lf 139654890193088)) (node (lf 101715094462613) (lf 136901614297257) (lf 14564368537) (lf 3522875)) (node (lf 864779649745649816) (lf 1564735) (lf 1810649) (lf 3187075)) (node (lf 10994736874783114616866) (lf 1613893) (lf 7449960551) (lf 109963645616186))) (node (node (lf 1812127763) (lf 103366442524820) (lf 6375989323) (lf 3195149)) (node (lf 120409073901723) (lf 11584834534455804051498) (lf 122610245001371) (lf 3195211)) (node (lf 95119098552483) (lf 96114251522628260181950494) (lf 15638257831) (lf 98966247473176)) (node (lf 4094009381) (lf 56630151028807) (lf 1144045712696983758) (lf 138551351017536))) (node (node (lf 99516071190675) (lf 101167352037526) (lf 114912791199944) (lf 3490073)) (node (lf 10805813397) (lf 33539064504365) (lf 14832853149) (lf 3391835)) (node (lf 100616656707747) (lf 9371810785588751548590) (lf 128108608430249) (lf 116559507521576)) (node (lf 3288719399) (lf 128106595147913) (lf 206716307046456) (lf 136354072559706)))) (node (node (node (lf 1122313) (lf 4362477615) (lf 129207314800843) (lf 17114718399)) (node (lf 100615582834835) (lf 66524816023593) (lf 120960574849172) (lf 3375413)) (node (lf 14966579351) (lf 139100906021021) (lf 14967070927) (lf 3359091)) (node (lf 128105521160359) (lf 12953460897) (lf 7315742765) (lf 102266795671606))) (node (node (lf 385055) (lf 3959873587) (lf 15906480331) (lf 3219847)) (node (lf 7969714099905612644488) (lf 136902151184565) (lf 16711885001) (lf 3277119)) (node (lf 3422871587) (lf 69823350956091) (lf 1777825) (lf 3416479)) (node (lf 102816082649251) (lf 112713432342723) (lf 7449927759) (lf 126456320278586))) (node (node (lf 10403094675) (lf 1499191) (lf 14027448523) (lf 3326221)) (node (lf 4093878299) (lf 105016045559963) (lf 120960977551514) (lf 3178833)) (node (lf 94569275629730) (lf 140200686117051) (lf 8121032807) (lf 109961363914776)) (node (lf 11611234469) (lf 113812943986883) (lf 7449976881) (lf 128656283091016))) (node (node (lf 99516339658901) (lf 35737953558581) (lf 745555) (lf 3211553)) (node (lf 1302559) (lf 68723570860061) (lf 14832804045) (lf 3342687)) (node (lf 127005875314855) (lf 9371806279240076607646) (lf 128108541313192) (lf 128654135607336)) (node (lf 4228243499) (lf 8560262142083443769540) (lf 136904768684216) (lf 1917034)))) (node (node (node (lf 145140367032329) (lf 11215908654132681343016) (lf 1053962173398212802) (lf 2089213)) (node (lf 100066162565266) (lf 106115288719541) (lf 6375923735) (lf 3359031)) (node (lf 35736342749209) (lf 139101174472861) (lf 17114587295) (lf 3252619)) (node (lf 6789194545579406164104) (lf 5570601027) (lf 8389500973) (lf 119858981978166))) (node (node (lf 1433759) (lf 1482805) (lf 15906611405) (lf 3416479)) (node (lf 7969822190145161560200) (lf 106115288604825) (lf 1794139) (lf 3408193)) (node (lf 11476983971) (lf 69823350956063) (lf 1892515) (lf 3359103)) (node (lf 1053937981860438178) (lf 112163609419970) (lf 69826438324327) (lf 139650460008506))) (node (node (lf 29138736029715) (lf 11437260579666835947558) (lf 16040845519) (lf 3260687)) (node (lf 6241394717) (lf 104466222637210) (lf 68725718605901) (lf 3391829)) (node (lf 56627600613411) (lf 105015911309487) (lf 66527500754985) (lf 136349643374616)) (node (lf 12685025453) (lf 126457663250626) (lf 1657384043480219696) (lf 119860995244116))) (node (node (lf 810733705035423890) (lf 35737953558553) (lf 6107586579) (lf 3227941)) (node (lf 6375612447) (lf 68723839311901) (lf 16980353181) (lf 3424615)) (node (lf 1035923583082487970) (lf 35738221944865) (lf 1630363545496281130) (lf 100067638165556)) (node (lf 7449600047) (lf 8560262142083443769480) (lf 208915598770236) (lf 128658296356966)))) (node (node (node (lf 13423149193) (lf 97318457409704) (lf 5436448837) (lf 2072825)) (node (lf 10330428896601853558792) (lf 106115288719529) (lf 188022797156374) (lf 3309881)) (node (lf 106113677910169) (lf 9298023808194401697964) (lf 1827037) (lf 3449251)) (node (lf 8560118009301034123400) (lf 1614019) (lf 138554371817644) (lf 136351656640566))) (node (node (lf 1204243) (lf 11363464596172608667668) (lf 5436465223) (lf 3383707)) (node (lf 102815008792731) (lf 1531963) (lf 12765570287955625000986) (lf 3342661)) (node (lf 29139809902627) (lf 69823216672815) (lf 1612349146718330950) (lf 3473791)) (node (lf 4094009387) (lf 1630279) (lf 140203773485263) (lf 1572928))) (node (node (lf 46731190542357) (lf 105015777091751) (lf 1513254010252525640) (lf 3522835)) (node (lf 10805813403) (lf 1548349) (lf 12839352759550854397980) (lf 3424599)) (node (lf 56628540137507) (lf 140200551866527) (lf 7047028777) (lf 100066832859176)) (node (lf 15906349229) (lf 12101532530700077023240) (lf 25233924200) (lf 136353669906516))) (node (node (lf 1237015) (lf 66524279136281) (lf 1531274456545771540) (lf 3424553)) (node (lf 6375596055) (lf 106115557187765) (lf 6376087631) (lf 3441003)) (node (lf 31339370061863) (lf 11806208974138999439392) (lf 130307900137643) (lf 116560312827956)) (node (lf 12819226795) (lf 58829979607107) (lf 139104060407996) (lf 136355146301546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fb2405c0e10059 0x1dea406c7f10a9e 0x1dda407c27304f2 0x20464078791050a) (w 0x1f6a409c26d048a 0xa3c3af48158a9e 0x1e4240cc791102f 0x153c2ef481b850a)) (q (w 0x207e2a785e0903b 0x1c62410c2a50169 0x1cc2411c70f0e72 0x209e2fa88258c72) (w 0x194a414c6530069 0x1401a862d0e52 0x20ae0af81610c5b 0x181a416c2f30bed))) (q (q (w 0xbfc16b482f8672 0x20ce28c84c89063 0x16640164835881e 0x1c642ef48378b36) (w 0x1ce434b48398c7e 0x191241ec7191077 0x1401286290e4e 0x210629d800c907f)) (q (w 0x18a400248438a72 0x21162d385408c53 0x94317c62f0c8d 0xf2329c6530c8f) (w 0xb2423c5c10b7e 0x212e1878849861a 0x8ea426c30f106d 0x962427c6370d22)))) (q (q (q (w 0xd3416b4851810e 0x215606484ca90a7 0x1be242bc05508fd 0x1cbc38d46f98e1a) (w 0xd7c1ae803c90b3 0x2176063803c90b7 0x217e21781d30059 0x1bee39587390df5)) (q (w 0x8ec1bd809b04b1 0x18e434786b50d36 0x89c39b873d0c7e 0x2186188802c8137) (w 0x1bca431c06d0915 0xbac11c48658e72 0x1c0c34448678452 0xa7413346898cda))) (q (q (w 0x216642c869090d3 0x11bc27f83cd0931 0x1b7c38f873c90d7 0x1264226853e90db) (w 0x1c842f3486f879a 0x1a82438c6810c76 0x21ce16386a18c7e 0x1c8233dc7170cf5)) (q (w 0x1c2243ac6c30e1a 0x1c6243bc71d0e3e 0x1cda43cc53f10ca 0x21f638c887b8e72) (w 0xacc2f7487f8c0e 0x220e39786d69103 0xb2442c87d0bc5 0x1c6c2f14315862a))))) (q (q (q (q (w 0x1b5c31bc637110f 0x1a5631e86948daf 0x1a42444c4e10995 0x21c40c146378c6e) (w 0x21c614b82648307 0x1cb2445c34f1061 0x223e38d888d8e5e 0x18ec34048918bf2)) (q (w 0x1a0617285f88c77 0x1502449c29d04c9 0xb5a44ac7210df2 0x1cdc30448978616) (w 0x16cc30248998c7e 0x126422586049137 0x19ae394866a913b 0x227e304844d0c0d))) (q (q (w 0x19a2450c5691101 0x18e438e46698e4e 0x1a5c39c86b48c73 0x228e1da84868d2f) (w 0x229640f85ad10fd 0x1c8c333c6f10ccd 0x1a463978690914f 0xf2221c4430c09)) (q (w 0xd6c16b48a98406 0x22b61a482649157 0x1a4a457c8250db1 0x1c7c33f4825904a) (w 0x22c62dd86048cff 0x17ba459c0c905b9 0x176424048b5853a 0x22e617582c8916f)))) (q (q (q (w 0x18d601a86350cb5 0xe4232dc2ff0489 0x1c9c37548bb8436 0x110e22084428dd7) (w 0x153c45ec3c90a7d 0x195c38186ae917f 0x230639c86da8d5f 0x126236fc71f0dbd)) (q (w 0xccc30448c390da 0x231e43d872a918b 0x232631f86db0931 0x181a465c15504cd) (w 0x220c38d48cd8666 0x177a468c5e7119f 0x1c3436148d390fe 0x235631c85de8d87))) (q (q (w 0x1c6c2ef48d78e7a 0x236e13c85e291b3 0x2d246ec2850bc5 0x28a46fc2b7024a) (w 0x157c3b548e18022 0x10cc1dd48e38f96 0xc5618b831491cb 0xc7a18bc16f033d)) (q (w 0xeea18fc321004e 0x1b12190c39d0856 0xcbc30546c58e4e 0xffc1fe883e8c17) (w 0x239e17985f887fb 0x18a2474c3c90931 0x18423f46298c56 0x209c38e462b88d2)))))) (q (q (q (q (q (w 0x209e14585e28e3b 0xdea322c6450049 0x20e437948eb85c2 0x17602e823a8de7) (w 0x100241cc5b71199 0x10762bc8577083a 0x12722bcc22704b1 0x194c01a48ed810e)) (q (w 0x23be19482588ca7 0xa4c2f348f1810e 0x23d62db854091e7 0x1aea47bc5b70a7d) (w 0x18dc11f463d8c7a 0x1aee20a84d08c6f 0x208e2ed88230bc9 0x99a47cc46908fd))) (q (q (w 0x16a430248fb854e 0x23fe460868e91fb 0x174a480c46908f9 0x23fc11d4903842a) (w 0x18fc36d849a91ff 0x126a31fc6d5010e 0x230438c46db810e 0x56c10a8184920b)) (q (w 0x242616f85f8920f 0x242e00380090a79 0x1a7637186f10d39 0x11fa486c2910bc5) (w 0x1c7c37b46d78dae 0x1a6a487c73d0def 0x56c2a0469b8e3e 0x244e2c182dc9223)))) (q (q (q (w 0x14fa48ac06d0495 0x1c742f049178b4e 0x246646386048e3b 0x231c2fc491b8bea) (w 0x247e03980b6923b 0x1c1639b87390e09 0x1b6a39bc2eb0bf1 0x1bec2bb492188de)) (q (w 0x2406486ba8df7 0x24962c585f49247 0x156c492888f0bbd 0x21e643c85de924f) (w 0xd2494c3c90939 0x1a7412c46558caa 0x21c13b86db0666 0xf2446186049257))) (q (q (w 0xcbc303492d8b5a 0x24c6467847c925f 0x1c3438549338bbe 0x24d643e85e08e17) (w 0x182249bc5a50c0d 0x21f43024935926a 0x1b8249dc5df1273 0x126429f86e18df2)) (q (w 0x24fe2c282dc927b 0x1aee00480510d75 0x91a4a0c6f90a7d 0x1614268494380da) (w 0x25064a0873e928b 0x1b8c37887410c09 0x125e24b83de8dc7 0x11f236cc71f0db1))))) (q (q (q (q (w 0x175a378c5f5115e 0x13404b4741842a 0x8e24a3c0b5016e 0xe7420a49498452) (w 0x194639386509297 0x253611482270f1d 0xc724a7c3610079 0x1c442ed495183ae)) (q (w 0x254e19482568e23 0x1f0a4aac275045e 0x1e24abc7b105ca 0x2566124824501d6) (w 0x256e014802b0639 0xe0e1c5838304c5 0xb21c5c43f0931 0xb221fc4f509ee))) (q (q (w 0x181a27ac4fb09f2 0x142c30444fb9282 0xd9a1a0c3411283 0x16821b3c369006e) (w 0x1e421b4c029004e 0x20bc303895d865e 0x25860b7826292bf 0x16762ce802b0b3d)) (q (w 0x1c1a2cfc07f04d1 0x258e2e985f7111a 0xb524b2c46f0fad 0x16dc30249678366) (w 0xd4357834492d3 0x15021a2c5af0b62 0x73c16a46af82be 0x1cbc39685f692d7)))) (q (q (q (w 0x25b609b82d48e5b 0x85c012862f0d19 0x18be2c585f6842f 0x1404346c46f0931) (w 0x94376864c92df 0x25c606d823a8c9b 0x25ce0fb81f504ad 0x6da4bac2fb0bf1)) (q (w 0x194401a497783a6 0x25e60d682d48ca3 0x1c6a4bdc10b05ad 0x1cbc37e472d8e5a) (w 0x25f628087d68dfb 0x2da349c71f0d25 0x18e42f1497f8032 0x1cb42f149818e62))) (q (q (w 0x1c0638687009307 0x1162386c27110a1 0x6405a4985881e 0x26260158324930f) (w 0x196a4a5c42b1295 0x169c45f498b855e 0xd162d68344931b 0x1204dc2710135)) (q (w 0x18cc00246318c62 0x18ce3258024800b 0x92324c6490049 0x195c01a40258c9e) (w 0xd632c80348c97 0x12a327c65d0095 0x1c3c2ed404b8cbe 0x196638985da8caf))))))) (q (q (q (q (q (q (w 0x1a9a2edc7150bb5 0x1af4025465d8d7a 0x197e39c86e48097 0x195a327c7390c9d) (w 0x1cbc35146578e72 0x1a9e39786e68d47 0x196235ec72f0e21 0x1c9c34146598e3e)) (q (w 0x1aae39386aa8d07 0x19d2330c7290cc1 0x1ca434246758e52 0x1b1e39486c68d0b) (w 0x198a321c7170c85 0x1c5c33b46638e2e 0x18c638b86308cef 0x18ca002c7030009))) (q (q (w 0x1c0c32546338e06 0x1b2e37686ca8c97 0x9201ac6ed0069 0x1a5c1bc40258d66) (w 0xca413a815b04ae 0x9d41bc4697845e 0x158c2f746b38652 0x53a373c4a90dcb)) (q (w 0x1bb6124824703b6 0x32a381c55d0bc1 0x162c3f7470f8052 0xa3413a87488e23) (w 0x1d7c13b87448e27 0x4d412247138e26 0x1c5e2ae87f08e2b 0x182238fc3b507e1)))) (q (q (q (w 0x23143c747278672 0x14d400647298f4a 0x42c065472f8a6e 0x263e2d385748e73) (w 0x264639388fd0f39 0x2576304872712b9 0x264e19783390f21 0x105a394c95d0e51)) (q (w 0x14dc006441788a6 0xa4c0088186932b 0x9fc13e8744932f 0x1d7c14987489333) (w 0x21c24f49999332 0x1d418982469337 0x6a60d48586933b 0x1d7a4cfc22f04ad))) (q (q (w 0x1dda3afc75d04e6 0x1d7e3af827d0512 0x1dea4d0c32f0f7d 0x1d724d1c7630512) (w 0x268e4d1828f050a 0x1cea4d2c66b1051 0x26a639389a78d7a 0x1af24d2c9a50175)) (q (w 0x85434b49ab8452 0x26b614485e28d2f 0x26be19e833b0ca5 0x9624d8c20d0ba9) (w 0xa041bc49b38672 0x18f43a149b5842a 0x23264648718936f 0x19124dcc469134d))))) (q (q (q (q (w 0x56c47a46c58d8a 0xb9c0a082389377 0xb9e10a83788283 0x17824dec9b50ee1) (w 0x55c31649bf9272 0x15843e5415782b2 0x11de23b86309383 0x17520a0c2290281)) (q (w 0x19743a149c38416 0x114c4a549c58592 0x272614487f0938f 0x6121f0c01107c1) (w 0x19dc0a149cb8022 0x273e031823a939b 0x126a4e8c22905d2 0x16a43f749d388d2))) (q (q (w 0x2f434481a693ab 0x275e2d687c08d13 0x27663e483290f45 0x20a24edc3510079) (w 0x16b43c249dd8d8e 0x27860d382ca93bf 0x230e28488c31161 0x2272225c44b0931)) (q (w 0x16c05e489d8a12 0x278e11489d10476 0x1cac34986a10592 0x1a3a4f2c2290e62) (w 0x21ce0a081c110e6 0x17dc26d84dd0c8a 0x194433689e50e6e 0x279611482eb0c96)))) (q (q (q (w 0x136c4f186690c89 0x27440a087370592 0x1cec349888d0d46 0xbac4f2889f0e7a) (w 0x19b405e49d18452 0x50411d86330086 0x11c24d49e38452 0x16cc41449e788e6)) (q (w 0x21ce114887293d3 0x1ba24f5c9cd0c91 0x1a9226fc4df0c66 0x36c164823b0d26) (w 0x10a443984df01a2 0x8a417587370bee 0x1ba607c89e28d4b 0x21ce07e80f50141))) (q (q (w 0x18224f6c8c70c11 0x1a8c43d82c90972 0x26ca4f7c71b0e32 0x16d44d849b3845e) (w 0x17dc0e082c69363 0xba402e41c185da 0x1a140d3405d8452 0x27c621486468d0b)) (q (w 0x1af2174c2e912e1 0x8a4174497188d2 0x27ce41b85fe85d3 0x8ec01c82df082a) (w 0x13c065839d0856 0x132c264805501c2 0x27d627584870916 0x1da18ac3150bfd)))))) (q (q (q (q (q (w 0x1fba4fbc0e1009e 0x5c413149f98a66 0x27f603f809e93f7 0xf724ffc10b099d) (w 0x100c26143dd8022 0x280e1d8800c9403 0x281622e858d0ba1 0x1cba503c33910a1)) (q (w 0x1a0c0d34a0980d2 0x2836144876a9417 0x10524ffc9ff0991 0x1ce42674a0f88a2) (w 0x284e19786089423 0x191a4dac2e11369 0xa1e143805d0282 0x1262372c4b50dc9))) (q (q (w 0x16b43f64a1588d2 0xb2c09f81a6942f 0x1b0646086c09433 0x1ba643386e91431) (w 0x1a12412c8250475 0x7c4342c8290b52 0x227c303813f01f6 0xbac11486e883e3)) (q (w 0x8ea374c64d0d16 0x13ac2454a198d26 0xf6e1e483da9437 0x28761ce842b076d) (w 0xd4c4ed4a1f890e 0x28862cb85f693b7 0x8442eb4a2385da 0xbbc2fc4a258b2e)))) (q (q (q (w 0x28a631187f2944f 0x2012515c32f0f7e 0xb844de4a2d935a 0x188c4d689bd8f8a) (w 0x1d0c31c863d145a 0x26b651586090e7a 0xe42515c22912e1 0x28be2ea82df0416)) (q (w 0x28c611484690cad 0x1eec519c4a313e9 0x28de17082e6946b 0x7c41634a398f7e) (w 0x21ec0a089490592 0x1adc35a86930d46 0x26f417081f18d72 0x28ac51a87bc9477))) (q (q (w 0x13f411482bf0a02 0x178438d8691065e 0xcbc3e282890aba 0x28dc51887ba946b) (w 0x28c638c87250c7a 0x28c451ec7030fe1 0x8a415f87e51466 0x28c62808a3509fa)) (q (w 0x1f12519c7031379 0x28ca51fc2890502 0x1a5434887250d6e 0x189c51a8a3f1462) (w 0x20024d6c9ad1452 0x23f42d687fb0a66 0x28b438c887b0c0a 0x174421383e09453))))) (q (q (q (q (w 0x28c630189af08ba 0x47422e84970141 0x192c4148671050e 0x142451886070b6a) (w 0x17400881410a16 0x110c22483de8143 0xa242ae80a0850f 0x116c517823a892f)) (q (w 0x138405b853100aa 0x1e843f082a1094e 0xc9c19c86031456 0x49427e86910452) (w 0x192e28087e90eb2 0x103c233c40b08cd 0x129c27084c90a62 0x28bc4b887e0945f))) (q (q (w 0x192c30385a91002 0x157411485010fd2 0x1d6409284fd0512 0x21ec3338a29092e) (w 0x1c8c348870b0d86 0x1f4c38d87210e32 0xdc43118805145a 0x26dc3044497803e)) (q (w 0x1f02325c32f146e 0x23f42d687c30a66 0x1c0c38c887b0c0a 0x25c651f864b0f8a) (w 0x1ee400882871461 0x1ee2143c55d065e 0x1741438a370142 0x21ec333863d0282)))) (q (q (q (w 0x1c94348870b0d86 0x1c6c39087190e46 0x1a1202ec55d0e06 0x4fc0fa80a181f6) (w 0xb24163889f0c0e 0x21ec0c381850282 0x1ad433f86930d46 0x444de86b90d6e)) (q (w 0xcbc17082150abe 0x8a402e87c50fa2 0x129c4fa405d947e 0x140451587bd0f76) (w 0x8a434884fd057e 0x18f451c832f0e9a 0x61e381871b0e4a 0x61c3e2832f1475))) (q (q (w 0x189c51f897100ba 0x17611489ad092e 0x61e22f80250da5 0x181a0fac5a90c0d) (w 0xcee19d82878b6a 0x117a0f8c1f1146d 0x1743b544978d9e 0x23f42d687f680bb)) (q (w 0x189402e467f8c0a 0x192e140864a8d0b 0x122a342c6850f7e 0xa040f8497189c2) (w 0x187c3e3832f05c2 0x17411486850c4a 0x7c6107837880bb 0x28f202ec05d0ed5)))))))) (q (q (q (q (q (q (q (w 0x26ba342c6950e4a 0x26ba34ac4d709b2 0x1cdc2fb82e90b2a 0xbac381871b111a) (w 0x28f24d6c5b30282 0x182439e86391392 0x21ec4d68604935f 0x1a143f887030e32)) (q (w 0x1a1602e89af1392 0x1ba434184b913c1 0xba411482eb0c8a 0x27bc07d89e28dd3) (w 0x162c09f86e90592 0x8e419d82e90b2a 0x21ec39b85f71446 0x1c6444686910d46))) (q (q (w 0x8a414487030e36 0x2792374c7f105d6 0xb2419d889f01f6 0xbac11486a110f6) (w 0x278c4e2833a8e07 0x26b6175822913a2 0x197441487430675 0x135c26c82c90c8e)) (q (w 0x8a439b8a230972 0x1976283850505d6 0x1a1602e86e90d09 0x192c374c6250f7d) (w 0x26be31289a08c97 0x141444f88c70d49 0x197632e86a4937b 0xcec303813f0141)))) (q (q (q (w 0x219c0a082c70592 0x1cac34986a110f6 0x26f432e80a18e62 0x274209fc2eb0452) (w 0x50601880330a0a 0x136c26a850b1359 0x197609f873709ba 0x1a8639b84d50e05)) (q (w 0x4fc350868f0cb9 0xbac11481410142 0x34426f40a1827e 0x28414086e8827f) (w 0x174342864b135e 0x4ac0de81a680bb 0x50642c823a8143 0x1daa0dec061104e))) (q (q (w 0x13403b464b80ba 0x1a1623584be8cbb 0x1812350c5010fc9 0x17843f846a58a0a) (w 0x1cde28288b08e07 0x209e02b822d0475 0x21660b782a70339 0xf0623883c10939)) (q (w 0x11c612c81f304b5 0x11244d6c1011051 0x26f62e18612935f 0xb524e2c2ad0cb5) (w 0xd6404a49c986b6 0xa744348263009a 0xbd4210818693a3 0x27862fb85f505ee))))) (q (q (q (q (w 0x96423883310ca1 0xbdc08c837e93c7 0x8542ae85d493cb 0xb6c0ff897693df) (w 0x4b40d249f585ae 0x40c29841ed83da 0x174443b85e09453 0xb5c0e882dc90ef)) (q (w 0x213e42786989457 0x122a516c1d305b5 0xc6c0164a2f80aa 0xf343164a318632) (w 0x1cc1234a338796 0x133a51bc2b5146b 0x15a42f74a3988a6 0x18447f86da9477))) (q (q (w 0xf2448b48ff88d2 0x20fe26d883e947b 0x14c2359c2150d65 0x16b44b145e98bd2) (w 0x29060ad8180947f 0x95a521c2150301 0x223c4734a458666 0x25cc3034a478bc6)) (q (w 0xbac4c14973867e 0x37406c88f89493 0x35c06988f89497 0x2402526ca4b06f6) (w 0x11fa20fc41f0842 0xbfc16a4a4f88d6 0x294e32b871894a3 0xbf631986a905f9)))) (q (q (q (w 0x17d21c0c3810495 0x241424e46a989b6 0x288252bc5e314ab 0x10c05d42f985f2) (w 0x110e221845e9443 0x11ac31585010c7d 0x29662b285ee8c7f 0x23ae137832911d5)) (q (w 0x9624e7c2f1139d 0x89c13783310116 0x29760db82da94b7 0x239a52fc2f306f1) (w 0x27b626a850113da 0x95c0bec17d14bd 0x1a4c34d863d0472 0x89c137873d0e86))) (q (q (w 0xb7212bc2f30666 0xdb2530c1b106ba 0x22344734a63840e 0x112429f4a658d6e) (w 0x29a60d882dc94cf 0x11fa025c05b0095 0x17e202dc46b09aa 0xc2c125447f89aa)) (q (w 0x8cc23686bc94d7 0x29be0f3837894db 0x4a609781290471 0xe42537c1f314dd) (w 0x1ada150c2a1024a 0xbcc4b14a71911a 0x80c0bb4a73842a 0x8860fd822094eb)))))) (q (q (q (q (q (w 0x29de07a80f70c11 0x29e62df85190c25 0x182242cc56510b1 0xcdc3294a7b8a02) (w 0x29fe280849a94fb 0x181a465c07f1195 0x11bc53f4a818b6e 0x2a0e28488b094ff)) (q (w 0x252542c50111f9 0x233c2404a87820e 0x233e043809c8903 0x2a2614f834912c1) (w 0x127624e84490935 0x2a2e28583370c19 0x91c12582b3029d 0x26b622089ac951b))) (q (q (w 0x32a547c1cf0369 0x10ac2094a9181c6 0x2a5652985de9527 0xeda54bc5010c09) (w 0x39416c4a99886a 0x84c3294a9b81da 0x2a7e0758076953b 0x18c251cca390995)) (q (w 0x1e82536ca6d0462 0x2a863e387b512a6 0x227c53b81eb1051 0x3444d241eb8c0e) (w 0x130e26184bd01f2 0x105a23ac47508ed 0xad400d4417874a 0xbbc322401b8566)))) (q (q (q (w 0x11de2fa85f90b2a 0xa1a440c5651101 0xc2401641e983d2 0x2a8e12289a5860e) (w 0x29d61338a7504c9 0xe42552c30b05a9 0x4dc06f814f0312 0x93413182d505ae)) (q (w 0x6260138349052e 0xd240c480e11061 0xd433e81628313 0x19f61d183d6806b) (w 0x122a0cdc1690335 0x269c53d483180e6 0xe7c54c49a788de 0x2aa61cf83b6954f))) (q (q (w 0x133a555c90f0c0d 0xe7c1dd4aad8192 0x1bc62c586f0955f 0xdea558c0c905b5) (w 0x1bcc4c64ab3822e 0x9ac0c78264931b 0x6f403088b6831f 0x1344ac41bd8516)) (q (w 0x156c2ef48b78492 0x2ade20884c8956b 0x174255cc33310a1 0x92a220c441089a) (w 0xb942fb4abb80f2 0x230443d889c957b 0x112e226844a913b 0x260a226c29f12c1))))) (q (q (q (q (w 0x143255fc2f50b2e 0x181a560c6350dde 0x2ae219fc5b5067e 0x1841798227109e) (w 0xc9c49b484f84ee 0x165c10985d2926f 0x2a761078a9c9587 0x11f2562c2a90bdd)) (q (w 0x17e21d5c4db0756 0x2b2617b8ac789ba 0x126a565c4691265 0x32a07ec60901fa) (w 0x135c3234acd800e 0x14044744acf89b2 0x129c48f4ad188de 0x2b5606b837a95a7))) (q (q (w 0x1da56bc131029d 0x89c3864ad98012 0x96e113825a8e1b 0x25fa56dc3bb07f1) (w 0x2b7615884ab00e6 0x92a56fc16704c5 0x12ac2454ae180e6 0x2b9618585fe95c7)) (q (w 0x602573c133029d 0x17da574c1c70386 0xac41244aeb85d6 0xb943594aed80e6) (w 0x2bbe32389ac8d67 0x32a4c0c9810be9 0x1c03b4af18012 0x2bd61ad826295e7)))) (q (q (q (w 0x2a3a543c051150d 0x154451e4a8f8266 0x265e2b08996947b 0x2632138c27111fd) (w 0x180402e48ff8aaa 0x171c01d85c880bb 0x9c611382708b8f 0x192a2e4c2771571)) (q (w 0x5ec02e464b8c02 0x2636102803c80bb 0x253a0d0c0190341 0x10c41dd4ab986c6) (w 0xf5c57bc3f507ee 0x2bee10385ca95f3 0x98a57ec0eb0649 0x1440654aff82d6))) (q (q (w 0x1de411787769603 0x2c164638a129607 0x143c01e4b07957a 0x2c2e0b4819c9613) (w 0x2c3649788c71579 0x2882587c10d00a5 0x3ee26084bd01f6 0x1914537812d1415)) (q (w 0xb1c21480d10b16 0x2af4511899f0592 0x2234172822f0d02 0x1c6441d871b0d46) (w 0xde24cfc7250c7a 0xf2505c2f50426 0xb6a510c2070222 0x4242654b118186))))))) (q (q (q (q (q (q (w 0x2c5626a85f49627 0x1e1a589c1111625 0x39c0934b178b16 0x2c060838b009633) (w 0x25258dc5c50c25 0x1b8424f4b1d8012 0x150a24fc3c9147a 0x6d22acc15b0ab2)) (q (w 0x1b862c3853b03fe 0x1bb258fc3330c19 0x1c434829d009a 0x13bc279802c9643) (w 0x123c25183b69647 0x4444bd4b258916 0xb54100861292f7 0x3945804b2786ba))) (q (q (w 0x2ca640685de81cb 0x2cae46d8329133d 0xc8a330c6610cdd 0x1782076c1db01da) (w 0x1562337c279133e 0x10dc247455990ca 0x26341354865886a 0x2cb60ee824a933f)) (q (w 0x207a413c283104d 0x8a41428b2f94a6 0x2cce142881e9663 0x28d259ac2910bcd) (w 0x13a401640e981d2 0x29ec40444ed89da 0xf4c2a54b378fd2 0x2cee061802c9673)))) (q (q (q (w 0x2cf616a82d7035a 0x2cfe2348a530bc5 0x1fb25a0c1cb05f9 0x2b8a5a1c76b0aae) (w 0x9243af4ae380d2 0x6ac16a4b4584da 0x26f628a89bc968f 0xc0e18183010059)) (q (w 0x2d260a583190495 0x1502337c3290cdd 0x83c10a85cf02c6 0x2b3c23b4b4b86f2) (w 0x227c28386511052 0x1c6c4468a230c12 0x2b3e38c887b0676 0x288c34a865108ed))) (q (q (w 0x16cc3524695867a 0x21ec19d8acf0d2a 0x1a5638d8719111a 0x1f0a352c1490489) (w 0x1e42567c7550522 0x1d225a6c29104fe 0x2d365a6874d04f2 0x15a425482a70bdd)) (q (w 0x2d461868978969f 0x7140f580d713e1 0x297c1bd882d11ce 0xbcc35c87310e7a) (w 0x7ae252848a838b 0x236c3f849f18fb2 0x134c2ed847b13e2 0x223431c863d11ce))))) (q (q (q (q (w 0x1a4c11d80550d6e 0x89c179826f0d72 0xc4e18988608bb7 0x103c111859d03c1) (w 0xec01c802d019a 0x130626a84c08d6f 0x177a430c16f04cd 0x184a4f8c46914aa)) (q (w 0x2c8c2454a5586b6 0x440c14a5f894e 0x229c04f41838526 0x27e14980110bce) (w 0x256403c8027029d 0x256614c8afe914f 0x21825a9c5bf0c25 0xb7c1234b558532))) (q (q (w 0x2d6610a896296af 0x28825adc29912c1 0xa7c4304a2188ae 0xd5c1ac803c96bb) (w 0xd8c048826896bf 0x159c2e18b3884d3 0x2d8628f84869673 0x2d825b1c2a504d1)) (q (w 0xd8c01e4b618a42 0x2d9e5a185e696cb 0x184a4e0c9c10ed5 0xaf25b4c3630a2e) (w 0xa3c1734b6b811e 0x2db60a6824c85cf 0x2c2a2dec5bd0c25 0x252c2674b0b8292)))) (q (q (q (w 0x1bf437a4b6f9472 0x41c028809696e3 0x43408382dc96e7 0x2c464d28b1096eb) (w 0x1ada5bbc30f0059 0x17fc3138569026a 0x132c16982cf0186 0xdf25bcc405000e)) (q (w 0x1efc3cc85db050a 0x82c3f887830fe6 0x1cc09a811503c2 0xb4c2988b191016) (w 0xedc51c84a312e2 0xc9c202844f0642 0x14641ad80390016 0x45628c84c9069e))) (q (q (w 0x45608a82cf1471 0xdf626682cf0bfd 0x10142edc84b0bfd 0x15a435b437d86fa) (w 0x132420281351552 0x28e416982cf0186 0xdf408a834f000e 0x18243fa41158a32)) (q (w 0x1ade46b860886fb 0xc9c2a687f50fe2 0x4542648b7b89fa 0x14c41c48b7896fb) (w 0x131c22783b707d6 0x2c51c8b7d080a 0x171c22c4b79822a 0xf8c2b1850f0a76)))))) (q (q (q (q (q (w 0xeec19083b90862 0x2df65bc81150016 0xd244c5894700ed 0x7841118385070e) (w 0x1de09a803b0072 0xfac1f685690916 0x132420283b7005a 0x30c169800b000e)) (q (w 0x2de45be8a39059e 0xe1615982448447 0x1fbc3f68a3d0f95 0x1fd433f873d0dee) (w 0x122c03b802c870f 0xfac1f68569076a 0x88c27e853b070e 0x30c1698115000e))) (q (q (w 0x2df429b8a39059e 0x177c3f8407796f2 0x181c39e81158c72 0x1fbc2db87ec8447) (w 0x181a111c223070f 0x88c3fa498b870e 0x2de61568a348447 0x23da3afc75f0bc1)) (q (w 0x1fbc3f687cb0792 0x2dfe39e86f716fb 0xeec01480cb099d 0xe419080070016) (w 0x11a43d44b8180ee 0x2e1614b82449707 0x39c03d4b878626 0x177a059c0b3016a)))) (q (q (q (w 0xe2429840e78902 0x1e1c51e877c8713 0x8a445c44818f0a 0x2e261f5848a9173) (w 0xedc01480cb1471 0xe403b800b000e 0x2e3607080ca9717 0x2e1c03a814b0059)) (q (w 0x28e45c6848a8297 0x2e2c1f58039000e 0x133203bc0771702 0x88a5c0c1110212) (w 0xb943174b878a9a 0x1eb43f787f30f7e 0x1743c44b8b911a 0xa450884c8971f))) (q (q (w 0x2c00383bb0642 0x2a0448789ba9423 0x1dac3f687ef0f32 0x2e462b487f51377) (w 0xd741ab8537170e 0x153426680c7007a 0x17825c3c53b064e 0xd745bd4b93969a)) (q (w 0x2e440888b95807a 0xf41ae83570a6e 0xee429d8b870222 0x2c193854d0642) (w 0xeda508ca1100ee 0x2e340148b879712 0x2c0038b6f0196 0x284629d80371422))))) (q (q (q (q (w 0x17dc3d682eb0f05 0x1cec44687f30e22 0x1c443f94b978c12 0x2e6e10a87be9733) (w 0x1f4c40088ff0ff5 0x1e84043849e973b 0x1f4c40087fb0eb2 0x2c4c508803c893f)) (q (w 0x18e43af4a1180ee 0x1d7e30487f10e7a 0x2e525cfc2f31305 0x1dc4a584c91626) (w 0x17ac38a4b959422 0x1efc17987829743 0x1cec44685f71747 0x1c443fa8609174b))) (q (q (w 0x2e545d087f3174f 0x132427e834b064e 0x2dbc16785ff1296 0x1dc589803d06ba) (w 0xee203bc53b1422 0xc8a1f1c3e30736 0xef2191c0290056 0x1c3a508c3e90862)) (q (w 0xef61dc83bd0012 0x2da387c7110bed 0x2e560288095171a 0x2e525d0c39f0019) (w 0x2c841238095014a 0x2e9c16f829d10d2 0x1cec44687f30e1e 0x189c2b487f50c12)))) (q (q (q (w 0x13f4101832706ce 0xdc1de83ed07d6 0xc8426784c90c22 0x1d7e3af87f4972b) (w 0x53c3af83810dd9 0x2abc006802b009e 0xd44193854d0a6a 0x1d7e0278b8c8703)) (q (w 0xdc1de85670701 0x13f4193854d0446 0x88c2b18b908447 0x15343088b9506a2) (w 0x133c1de84c9064e 0x88e01b832100ee 0xc84264861116f5 0x242c54885fe8703))) (q (q (w 0xdc1de83810ac6 0x88e19084cf0446 0x13221c0c2970dd9 0x2e0401e83bd8a1e) (w 0x1c0a111c2230642 0x1fd4304873d0c72 0x203e407881a8e07 0x203c3cf826f0f89)) (q (w 0x206e0648ba0901f 0x2a461908077099e 0x32400642238446 0x2e1a5c6c4cf16f7) (w 0x1d7c264842b073a 0x2e1e1118b6f0212 0x2e1a5c8c2b1048d 0x2df43fa4b878c22))))))))) (q (q (q (q (q (q (q (q (w 0x177c39086f9172b 0x177c55e87c4974f 0x2525d4c7210e66 0x4543984bab80a2) (w 0xaac12382df0e1e 0xec4a584c8822b 0x2dbc3af8970975b 0xdac5d68521175f)) (q (w 0x2ec61118b13170e 0x325d9c26d0e05 0x2ede2458bb580da 0x1e625dcca1d0991) (w 0x325ddc78304e6 0x13453a4bbd809a 0x252c2278388977f 0xfac5dc43898992))) (q (q (w 0x2efc00643898712 0xd445848388889f 0xecc01643899626 0x1d40cb800d029a) (w 0x20c4245801d00da 0x2ecc3fa8b970a42 0x2ece2a684fd0ae2 0x344318b970fe9)) (q (w 0x13f45d983eb0762 0x2e5c2528bae972f 0xdbc10181fb175a 0xc9c5c38bb10712) (w 0xdbe1118b1300ee 0xfac50e85210991 0xdbc5b7875f1436 0x32111c2231626)))) (q (q (q (w 0x206c5b7436f873a 0xd92111c22300ee 0x28f43e043898076 0x1b6c3a5481b8f72) (w 0x162c4014b879706 0x11a42d3893c972f 0x200c3ea87fd0792 0xc7c0f0802c927b)) (q (w 0x1eba0f0c06d00d6 0x2e3c3b8431f8b5a 0x2baa5c7c7b3100e 0x1edc404878d172e) (w 0x1c64446887b0c12 0x114c5564bad8e36 0xdbc2644baf807a 0x243c540436f90aa))) (q (q (w 0x81c0d486e0921f 0x1b8601586e08353 0xf42648457155e 0x2ec61908b810352) (w 0x99c0f081910579 0x7ec0ff820306a2 0x1d425d9c04d00da 0x178413fc79904fe)) (q (w 0x1cf41be4bb98c72 0x15345d987f11772 0x8a40a0437d864e 0x1edc3fe878d103e) (w 0x1cf249ac9351767 0x284c1148bb99432 0x1ecc40387c50f12 0xd9c133826d126a))))) (q (q (q (q (w 0xdf42ff831505be 0x15410183270a9a 0xc56245804d00da 0x544312861f03c1) (w 0x13f430883150ad2 0x122c3af806d0996 0x102c00683eb15c6 0x6a41cf8a1d0a66)) (q (w 0x2ec458981ff03f6 0x2e220a8c0770446 0x13242658a1d0ebe 0x287437083b68353) (w 0x32c0148aa883c3 0x2c4c5018a1d099e 0xc5603b82231762 0x115c3af8b8903c1))) (q (q (w 0xc54004803d1472 0x88c5d88b130352 0xb4c267415182a2 0xc5651081e18b0e) (w 0x321b3ca9102a1 0x184655b837d90aa 0x1b860a8822300ee 0x1efc3c182570ed5)) (q (w 0x1fcc3fa86090f32 0xb418686270ad2 0xfac4d2848b00d6 0x3242058a1d05b6) (w 0x7fc1ab8ba103c2 0xc9c103834b06ba 0xd9c0a8822300ee 0xc520f0c6e109fa)))) (q (q (q (w 0x88c03b8a03143a 0x54437081e1175e 0x92a03bc3671626 0x17d43f94151934a) (w 0x262c3fa41e1911a 0x1f6456587f08447 0x23645cc81e084af 0x134c2a681e18fe2)) (q (w 0xd9e14b8246862b 0x91a370c0530019 0x1a043df48d98626 0xb943bd4a038f5a) (w 0x10cc5574a2185d6 0x1de03b84e11523 0x2402557c29b0491 0x28f43fd48d191a2))) (q (q (w 0x1dfa5c4c8010fa6 0x2e863d487e30c96 0x29ca5d8c4e70059 0x1e725dfc58b0b4e) (w 0x16fc4c24bc18b16 0x116401e49858a32 0x1efc47387829787 0x29761ab8a5c978b)) (q (w 0x1c043f7898f0fd9 0x143c22c4bc78e66 0x2f26157824688b3 0x252a5e5c3290f7d) (w 0x2f3626481a90072 0x23925e7c4e111c9 0xcbc3e14bd189d6 0x10cc2644bd38f62)))))) (q (q (q (q (q (w 0x1eb25eaca1d076e 0x2f3419049a19342 0xce43d64bd78992 0x1c0e3818bd98f32) (w 0x1c6443d8bd90c11 0x2f7623480e697b7 0x1fd43f88bdb0bbd 0x2f7e2a3826a97b7)) (q (w 0x286c5f0c10b0ebd 0xce43ca4a1b96de 0x340b8803c97c7 0x25345814be584c6) (w 0x2c0e035800c929b 0x2f9e265804f1081 0x2fa62648be1099d 0x325f5cb030059))) (q (q (w 0x2dae135826316d6 0xb2a5f6c0c51081 0xccc3c74bef85d6 0x14442644bf18f4a) (w 0x2fd6472832117e7 0x2dbc245851b0ebd 0x134c0f04bf7979a 0x15345fa8bf703c3)) (q (w 0x2c225fbc57107d6 0x2d143814bf98a26 0x2f7c0a787f50fe2 0x13f439c8b01000e) (w 0xac26484cf17d2 0x23941dd83210052 0x252a381c56d0a9a 0x2f842454b4588aa)))) (q (q (q (w 0xc545fdcbcd16de 0x15c41f58bf70e06 0x14445e6431580ee 0x15c62a681e117ea) (w 0x1324267890b0e71 0xee419080290ace 0x64412547038776 0x153408a8323048e)) (q (w 0x6465ec8bac822b 0x177a39cc80f0f05 0x15343f881150322 0x53412241158fe6) (w 0x2f7c08a87f48323 0xedc2b580291602 0x2fec27e83eb0906 0x15c43818bcd16de))) (q (q (w 0x1dc2a6831503c2 0x9ac1528baa822b 0xf40f0c16b04c6 0x1e6433787be862b) (w 0x2f9c24545718f5a 0x2eae03688408e07 0x1c6443d86050fe9 0x1ebc393879a975b)) (q (w 0x2eb443d87f50b5a 0x40c0d44bad8e32 0xfac1f483210a62 0x14445ea84c90996) (w 0x20bc3cc4bcd979e 0x2f663fa882f8f5a 0x6a41904be790f6 0x4525facbcf0992))))) (q (q (q (q (w 0x2eb42ef4bf78a66 0xc8426781e1175b 0x5ac5d64bfb89fa 0x161401682190412) (w 0x122c5f4806b0b02 0x14ec0068bfb076a 0x15b43f8803d07d6 0x13f42878bf70ad6)) (q (w 0x2f3c03b854d17ea 0x28a2035c115179a 0x2f5426583eb07d2 0x1ae5e7806b0a26) (w 0x1bb208ac2710ead 0x149418e80af0576 0x8662ff8bdf0c46 0x862138c9910f59))) (q (q (w 0x159c0658b01000e 0xa401583eb07da 0x286a065c3bb0772 0xc545ed42198a42) (w 0x2fa410c80cb0ada 0x1444287894b099e 0x1dc2a68bd709fa 0x14cc065c06b17a2)) (q (w 0xaee5c3878e8433 0x1d6c18ec4690db5 0xaec4ae87e30f46 0x2e4a15dc87b1182) (w 0x24aa15dc2bb0e32 0x1f143ab8469045e 0x1ecc40387df0f3e 0xc5429280af0576)))) (q (q (q (w 0x2c0427e850f0c46 0x13242678be90ada 0x14cc01483eb07da 0x15341dd83b90642) (w 0x2f340358bd100ee 0x26fc5d942bb8196 0x2ecc4c9831e8b03 0x2b8c5a68581126a)) (q (w 0x203c5dc45819086 0x1ecc403878912ba 0x2ef40c7894d0b02 0x28c410c856d0a76) (w 0x1545f4840b143a 0xb7c29084fd12e2 0xaec2ff81a90c46 0x1dc2a680cb179a))) (q (q (w 0x1782065c06b17a2 0x28a426541418282 0x28741f583e90a26 0x1ac5e880cb13fe) (w 0x32e5cd876a80d7 0x5c413542198ba6 0x1e4c474879a8577 0xa142c58a4887d3)) (q (w 0x1e6c47f879c8b03 0xbcc3d247b38f26 0xb240f781a6901f 0xaec00641a78596) (w 0x1b6c3a942cb807a 0xb1c07c80bc9257 0xef620783bc81f3 0x24d62898bed0995))))))) (q (q (q (q (q (q (w 0x9124aec2e909bd 0x1c424549918532 0x43c08384cc9437 0x27664ec87b69453) (w 0x92a571c0510019 0x162c2e94b8780aa 0xf8643a83e09737 0x9aa43ac4a71061)) (q (w 0x18125d6c263014e 0x24ba5d9ca1313ae 0x162c4ab49b7936e 0xf25dcc5f90bea) (w 0x2ee45c44bcd8122 0x203e407877897a3 0x1a024aac15b12a9 0xad403c4b05960a))) (q (q (w 0x1aa5ebc24b048a 0x4d43764bdb8c32 0x92a5efc29d0492 0x25543bb4bf597d2) (w 0x192c3c2875d0ef6 0x255601c875e8ebb 0x2fde5f48b6f1296 0x53a49ec93d0fc5)) (q (w 0x18941918bf5026a 0xeec015832111ca 0x2fd603583b90ad2 0x1cac43d867f0fe9) (w 0x2ff63f9870f17f7 0x17ac1328b01099d 0x196439e872897ff 0x2e84264846909fa)))) (q (q (q (w 0x1dc5ff894d0fea 0xa419088e517b6 0x1ac1dc85690776 0x2e86035862517ea) (w 0x1b45e7884117ed 0x1ac5d084a512e2 0x17ac4fd844e97eb 0x1a6c3ae87ac889f)) (q (w 0xf422787290e7a 0x1c0c49a83bd09fa 0x12944b88bcf00ee 0x15a45fa87f51742) (w 0x2f3c5fb8bdb00d6 0x1ac5d084a512e2 0x2fa21dec06b0c4a 0x2f3c1de844f943a))) (q (q (w 0x1ac5d084a512e2 0x1c0e0ba8262877b 0x1d763d6864b0f05 0x158c22749358fea) (w 0x2f3c2528971077a 0x2521dec06b1742 0x14dc3764a299452 0x1ac30f83bc9743)) (q (w 0xef63d9879e80d7 0x271617f89c51575 0x26f42668b1b10b9 0x169c5ac485d8a22) (w 0x1f244018b97137b 0x2aee40487fd0eea 0x2e5e3f88bdd0fb1 0x2f3e06385130999))))) (q (q (q (q (w 0x1fd41c389630fe5 0xb5410482df0416 0x116401e81af02ca 0x3429d8b990b8e) (w 0x2ab42a6856d17e6 0x2f3c57283e31422 0x2f6e03580770642 0xb5455681331389)) (q (w 0x2174313800d05fe 0x2b9403b8321155a 0x2f6c1dd802900d6 0x2716446870e90bb) (w 0x5542a087f30dea 0x8941c387ed0412 0xb5416f82ff1576 0x171c22c803d035e))) (q (q (w 0x18645e7800d0a76 0x15a42b18aad15ca 0x28441f1802b10ba 0xc842a683bb0772) (w 0x896472806b00ee 0xb416a81ab0019 0x15ac190c3b5134a 0xf8e245806d00ea)) (q (w 0x1bd6035822500ee 0x265242ec3330f7d 0x89424586f500da 0x1bd41f5856a8deb) (w 0x2aee42e87989423 0x287455689951421 0x1bd637a83eb00d6 0x258a508c2ff16f1)))) (q (q (q (w 0x65c10587f5070e 0x15bc24f8b990272 0xb5416f82430482 0x153429d803d035e) (w 0x224c006801d15ca 0x27fc27e850f1452 0x1ac1908a1d17aa 0x1d403b861910ea)) (q (w 0x1bd4252897100da 0x25c40368995044a 0x90e11286f5094a 0x1e643df83331375) (w 0x26944b581508643 0x10cc24284ed02a3 0x1ac03b82250486 0x90e0d982dc844b))) (q (q (w 0x1f04242c2f30c5d 0x1bd637e8576893f 0x224e3e083330f35 0x18ba4b1c2270f31) (w 0x1fd237dc58b0df6 0x324397496b8642 0x14cc035899596de 0x1e7419987c29377)) (q (w 0x132c2158b3a9453 0x271c5c64b3b8992 0x2f6e035836f179f 0x2e643f98bc70e1d) (w 0xb5416f8bc7861a 0x132459d83fb0356 0x1fcc39685e097bb 0x6f43a84be99732)))))) (q (q (q (q (q (w 0x178438d88830fb2 0x1f7c08a879e837b 0x1e0c39c80af037a 0x14445ee411596e6) (w 0x1ac5ed89bb00ee 0x65c1368be8837b 0x15ac1f6854d0272 0x75c3f8856d028e)) (q (w 0x6ac16a82df061a 0x6bc58447399676 0x2fec38782df05aa 0x452584c4fd0fe6) (w 0x8240ca80b3024e 0xf418a816516e6 0x1ec27e854d0a1e 0x171c2b683a7000e))) (q (q (w 0xb4416f83ed07d6 0xc3401683b5060a 0x30c2b589ff1612 0x6f439c89c7099e) (w 0x1dc11289bb17b6 0x27fc58485ff00d6 0x2f6c03b8739138e 0x2ce4dd81bd00d6)) (q (w 0x1ac08ac8551081 0x131c49f41658166 0x6f629d8b8d032b 0x2cc035807702ca) (w 0x1dc0ca806a8167 0x454035853b171a 0x4ec16a411580d6 0x2d1c59d4165979e)))) (q (q (q (w 0x1ac03b816506de 0x13f45fe4165822a 0x45416f8bcf0a6e 0xc92182c06b02ca) (w 0xedc263c02b0c36 0x1e64488876a8c37 0x1cc437b87ed0e73 0x8243f985a50e1e)) (q (w 0xb454f81d7175a 0xfac2b483b50916 0x82616f854d0c36 0x4e410484c70775) (w 0x14dc1828519007a 0x2cc1128077179e 0xb4406189ff155a 0x59408a89c7099e))) (q (q (w 0x2dfc302420980d6 0x8961da87f5070e 0x8941dc856912d5 0x98c186802d0a9a) (w 0x17ac00685370272 0x30c10486210c2a 0x13f44e38aad099e 0x454059806b00ee)) (q (w 0x14dc5e3407782ca 0x13241b78b3b07f6 0x4540b282df00ee 0x23143ce406b80d6) (w 0x9f43b140778f86 0x45640c80b384f2 0x1fdc0b2c46911d1 0x23143cc42098fba))))) (q (q (q (q (w 0xccc3e242258f7e 0xe7c03543058f3e 0x1de47e807680d7 0x2122104c2090f9d) (w 0x1eb21b7c5ff0766 0x12143df43bb9796 0x1fd21f5c7ef0f06 0x206c3e144c780ee)) (q (w 0x186e22b85cc8bd7 0x280a310c8910bbd 0x206e39d8819911a 0x2f5a424c4e100d5) (w 0x264c4ec48c5934a 0x1f141798788927f 0x2124548806a92d7 0xf406384d080d7))) (q (q (w 0x264e206803c9093 0x121a4ddc40d0019 0x138c5d849ff89c2 0x24a623489289523) (w 0x32442a8a2b1521 0x30c204802c953f 0x20ca584c4cb0992 0x2ebc42a48339376)) (q (w 0xc1618288069377 0x224a5a3c6fd0ae9 0x2dfe30486050b5a 0x15fe266857f05b5) (w 0x55a5d7c4e110e9 0x8a416341578202 0x1bdc47b4bb185d6 0x1c2622084490e12)))) (q (q (q (w 0x2d625e3c08f0019 0x136c3224b5985ca 0x18e440e4bcb89ba 0x1c0439f4bcf8e62) (w 0x2f7628984ca97b7 0x1d125a3cb470e35 0x49a5f4c28f0522 0x17e2081c10301be)) (q (w 0x191c5f9c4dd1496 0x29f25fac50b1052 0x73c5734a7d9592 0x121c1d883e295cf) (w 0x27fa1f1c4a309c2 0xbec56349ff8946 0x2fde21385f4958f 0x1f645fa84db04ae))) (q (q (w 0x10e212bc88d1106 0x2b542fc4bf58816 0x18f438d888d05ee 0x138c21c4ad58e4a) (w 0x2ff629c800c97f7 0x2dda5ffca310bfd 0x325bbcb3d16a2 0xd3401e4c0180d2)) (q (w 0xcd453e4c038696 0x2c46588802c94fb 0x2c3e54f8b0f0079 0x932602c3070321) (w 0x7b420e4c0780f2 0xaac0a6819683db 0x30260038078883b 0xb5a605cb6f091d)))))))) (q (q (q (q (q (q (q (w 0x12ac4184c0d83fe 0xdf6584837c9063 0x303e0a681491522 0x1d2c3a686810eb1) (w 0x304e13985789823 0x107260ac3b513fd 0x11942ea802d0416 0x2dc1f8806f08b6)) (q (w 0x107615581250032 0x1af40f9812f0069 0x12c420e40358c0e 0x7a42108aee825f) (w 0x174c2e886070386 0xc4c1c8441d81ba 0x4bc1938465031a 0xe9c1df860707e2))) (q (q (w 0x39c4f8870b10f6 0x15403f87210e32 0x2dc05a85df08d2 0x49425880190fb2) (w 0x4be155854d175e 0x2e411980590c9d 0xbfc16b89f11466 0x20bc04386af067e)) (q (w 0x21ec30383270f32 0x301a02cc4690b5a 0xbfc0c48c0f153e 0x288c12b41898556) (w 0x1640c487ad0676 0x142c28484fd0fb2 0x1c8437c871b111a 0x1c6443d8607064e)))) (q (q (q (w 0x1fc43f987510bbe 0x2ed202cc7ed0b5a 0x25c4417814b0762 0x128c1f18c1513fe) (w 0x21ec303832700b2 0x153409785df0e32 0x1fc431387ed0b5a 0x175202cc56d0ad6)) (q (w 0x139c0f4853108b6 0x142427e807b04ae 0x223417c87210e16 0x1d7a03dc7830e36) (w 0xe442658303020e 0x3054038802d043a 0x13427e807b09c2 0x6409280b7016a))) (q (q (w 0x181c19382b70962 0x153446b854d0bbe 0x110a03dc7f30b5a 0x136c2ea86470da2) (w 0x95c563862b03d2 0x1c2c44185090fb2 0xbe438c887b0e42 0xa2c2f0871b111a)) (q (w 0x17d420e85f6825f 0x27dc244806b0b12 0x4bc27084a30996 0x1c64446870b10f6) (w 0xa2c2f0871b0e42 0x1643c1807b0ea2 0x16b41ec854d09fa 0x1fc431387f30fda))))) (q (q (q (q (w 0x16b449d856d0ad6 0x1fd43f8854d0fda 0x1ee2328bf480b3 0x4be2728a310bfa) (w 0xac4037812312fd 0x4bc2ff41898962 0x4be272883700d6 0x2c442bf81ff17f1)) (q (w 0xc6c01380c316ee 0x636272802917fe 0x95e3e082850f09 0x251c01e83571679) (w 0x76c0eb819687c7 0x10760b3819683af 0xd2221c1ad1561 0x27dc5b7445b844e))) (q (q (w 0x268414888a48c9f 0x6240c687bf0ea2 0x176a097c12f0c46 0x1ee272806b00f6) (w 0x2c7c1f182a50f31 0x15fc27e850f0a26 0x20dc42680c30246 0x24bc3d6807b0b32)) (q (w 0x1efc599871910f6 0x16b400c84b10c46 0x1fb4097878309ca 0x15fc27e86048247) (w 0x1ec41b884d0186 0x1fb42d6892f0f5a 0x188c3df407b89ca 0x178438c887b00f6)))) (q (q (q (w 0x1e0c09187510516 0x1ee3f6854d025e 0x20e419382630f31 0x235c091c7bf1502) (w 0xac4379884502aa 0xd2097c6230a9a 0x20e422481010926 0x21ec47b88451502)) (q (w 0x1c8438c89bf0df2 0x1e0c59982850e36 0x153431187bf025e 0x48a01ac5ad02f6) (w 0x20e40aa87990532 0x1c6437c887b108a 0x1efc14885e10e42 0x116c59741238c46))) (q (q (w 0x2a0422481010926 0x1be443d88f7108a 0x26fc38d87210e32 0x48c3c1828b0bc2) (w 0x1ec3f780350ea2 0x1fb42d6817b0a9a 0x15b42b580590fe2 0x166079811a806b)) (q (w 0x3201ac0350fe9 0x206438d407b80ce 0x3244a28ab081e7 0x48e3af848e8237) (w 0x3ce26980f30bbd 0x22343bc882d0f49 0x28842fb412f8e36 0x1c6c446812f0313)))))) (q (q (q (q (q (w 0x1efc55e87ac825f 0x1fb40b287d8831b 0x48e09184ca87c7 0x132c24781090ebd) (w 0x116e21684d08893 0x124e1af8a9f0019 0x15fe01a84e11069 0x280c3f0862b0f15)) (q (w 0x1c6c441888d1822 0xf9c05786f38bbe 0x1164293852b0496 0x14a4580875f0c3a) (w 0x20d4268802709a6 0x14ec54781b503a2 0xe42b5854d0b0e 0x103c01a85bf0076))) (q (q (w 0x92c37941b58afe 0x1d7c0ef81dd015e 0x2a44273852b1602 0x103c41a84d109a6) (w 0x26141f283e70072 0x15fc2b5854d08c6 0xd430e8035036a 0x128c3af8488815f)) (q (w 0x195a0dac4e11112 0x1f843d08469045e 0x263c4ab41d18f6a 0x77e44686fd0bee) (w 0x17dc3e082e50f5d 0x177c38d888d03be 0x1fcc07984c907f6 0x18740578b990a9a)))) (q (q (q (w 0x6a409140af806a 0x55444a85de81e7 0xf9610e83908353 0x184a079c4e101e5) (w 0x222407983e78212 0x15ec03589fe81e7 0xd407984e10992 0x172c30940f38ad6)) (q (w 0x22240da80370212 0xd4079859d00d6 0x2362079c0af0ad6 0x2da44a741b58556) (w 0x1eb43df866f0f32 0x43405a456b8c26 0x15342b540b5820a 0x15ae01a861d015e))) (q (q (w 0x1fc4e9849d0a19 0x1bbc01e80ef031e 0x11a456484db004a 0x1f643df8a031446) (w 0x223446085710f5a 0x153425b871b0e32 0x183c2ef85c10c02 0x2bc2b6854d0ad6)) (q (w 0x3ce01a861d01e6 0x63e5b4894f0c25 0x2bec2e580370629 0x134c2668571031e) (w 0x22340ef8bb907f6 0x1efa0c7c7ed0e36 0x177a266c7ad05ca 0x15340798b99031e))))) (q (q (q (q (w 0xd430e80af0ada 0x10b426540af8fe6 0x14602886bb09a2 0x1ebc3d388ff0f61) (w 0xe401b85ca81e7 0x15ae22a85ca831f 0x1a1a2bdc29b0129 0xa143df457f939a)) (q (w 0x1a2235dc7830b7f 0xde41bd81e501e2 0x7961e6891681e3 0xe22344c3610c25) (w 0x21443aa43898072 0xd430b80ae8ddf 0x39426840358fe2 0x101426440af8992))) (q (q (w 0x16dc3f140e589c6 0xe1c3fa45b78fba 0x1e9e5f187a88de7 0x2f7c53a85391779) (w 0x3240cc29d0a76 0x20643cc41318262 0x18943df82e50d2e 0x1a5e3d680350ed6)) (q (w 0x13ee2d689a109f5 0x15a43e583c90c4a 0xd42a687f50d2e 0xd234bc0350c32) (w 0x2c34374482f8c32 0x20bc3d687f50de6 0x1fcc01a86971732 0x20e65de86ec8d2f)))) (q (q (q (w 0x211627084a5090d 0x23662ce889580d6 0x1fd248ac9151081 0x1a5c49a493b8b5a) (w 0x1fd41e484fa8d2f 0x15a42a686250f96 0x1fb44178697006a 0x20be32587f48d2f)) (q (w 0xd601a861f0d2d 0x1a5e2ec8857048d 0x1e242bc2b90bdd 0x1cea03cc04f01c2) (w 0x28640e249459356 0x27361418061129f 0xb2250cc6590389 0x24d209fc1c1027e))) (q (q (w 0x23c2510c2a7053a 0x2732478c22f04ee 0x19624e6c2e50452 0x28842f74a75845e) (w 0x181c39e8a750f32 0x18643fa893b1342 0x11a43f687ad006a 0x186427d87f49443)) (q (w 0x12bc3e585510792 0x18943ec87ed1442 0xe261c4861289f7 0x2b124e6c32f1399) (w 0x117c2ea4a218966 0x15442a9876494eb 0x24ae495879a951f 0x69a562c3a50a79))))))) (q (q (q (q (q (q (w 0x5842a041a78086 0x16bc41445b98b72 0x16c4537854095df 0x16c40ae854094df) (w 0x68615b81a082bb 0x1914414815d0c51 0xe745494afb8c8e 0x24fe15f893e873b)) (q (w 0x12a549c22917dd 0xac0a8404b88da 0x27e2b0809e82a3 0x230a0f0c03703c1) (w 0x9e4595446d879a 0x2c060648b0e9187 0x1302025c22d0095 0x15840c144c188d6))) (q (q (w 0x11de51184768307 0x2eca587c4fb0fe1 0x251623487f5128a 0x1cec44686a3027d) (w 0xcbc5838a130852 0x1f8c3f082e1160a 0x12dc4a282290f76 0x2c3c28884fd0c4a)) (q (w 0x1f4a09fc7ad0c3e 0x4fc3f8494582ca 0x1af44848696960b 0x23c234bc883111a) (w 0x1d443cc86db0d3a 0x24261b089588d3b 0x20e2583c13902ed 0x256413289fb0a72)))) (q (q (q (w 0x1e6411789a89073 0x14443fa49a98fea 0x1fc4e94b0f89f6 0x1c3c41c820310d2) (w 0x1efc14e803d05ca 0x1cec446873d0dbe 0x26a458787f31766 0x1444287851309fa)) (q (w 0x187c3ec846909f6 0x2862101c7ad0f06 0x13ee113833304de 0x215a41cc4111091) (w 0x12d625a88498ad2 0xdc28d88390925 0x2982249c0c70486 0xf428dc8430192))) (q (q (w 0x124a42bc85b0926 0x174a4d4c03d06be 0x14ec5c64a19841e 0x1502587c5390816) (w 0xf2c29f4b1182aa 0x2cae51581b6963f 0x146c53c84930079 0x29e620589a48927)) (q (w 0x2cbe064811b09a2 0xc82306c3870c19 0x1fb43fa876b0aa6 0x2dbe1198630967b) (w 0x1fcc3f785531379 0x26f63f687bf0ed6 0x26e63c182271371 0x2dfa412c8250bf1))))) (q (q (q (q (w 0x25a4514491d923a 0x183630688930c1a 0x212a2bcc26f0af1 0x23da449c5ff0872) (w 0x25a63f687ef1556 0x2bfa47bc90f11ed 0xe7c57b490f86ae 0x15444b44aab87ea)) (q (w 0x1efc3cc87cb0666 0x23da4b4c3870fda 0x157c3e648f78666 0x28ea2afca8f0eda) (w 0x1afc1d64a3b854e 0x29e42c343ad804a 0x29e660682da8d7f 0x1f6a547c16b033d))) (q (q (w 0x2e644de45b78b6e 0x28ac5488bdc937b 0x20e257bc0c706b2 0x3241cc0370072) (w 0x20e40638a9f0486 0x89c13788248487 0x14c257fc7bf0f06 0x41401c8b8108ce)) (q (w 0xb7c02a8afe820b 0x345588b0100ce 0x134c548853b035a 0xe401b84b3020a) (w 0x20e43f98af70f32 0x132a082c61f0486 0x269403e4243818e 0x6b40068ab11602)))) (q (q (q (w 0x138c2738a910a76 0xdc41c81050486 0xe1c466407d8072 0x1cac37b887b0bd6) (w 0x134c26541058e62 0x1c443fa81050bea 0x31c3cc87f300fa 0x23da03ec61f15ee)) (q (w 0x2a1a121c3c90aa2 0x2f9416584678552 0x20e641684808597 0x1bdc44685eb1712) (w 0xe1c303873d0e76 0x13442078b5e919b 0x14ec00680c9153e 0x2e9430348f78a72))) (q (q (w 0xc5429484589563 0x2dde2af8b7c9603 0x17d439886f71602 0xe9426884c909a6) (w 0x98a1d1cb990746 0x4e416e826b08ce 0x1f41d1800d0276 0x187c3fa85c70fe6)) (q (w 0x14f21d1c8f71216 0x134c38a84c91326 0x223438785f505be 0x2334303829d0e76) (w 0x1f41d1832706ae 0x1fd41c38b990fe6 0x181a03ec8f70c3e 0x21ec3c1857913ae)))))) (q (q (q (q (q (w 0x17e4398872b0d36 0x154029807f0fea 0x46c59782df15fe 0x2a7c42a832709a6) (w 0x1fcc29d8bfd0192 0x4d456240538f32 0x132c26480c317ae 0x134c42e88cd10aa)) (q (w 0x41438785f505be 0x1e640298b990fea 0x14e30f87f300fa 0x1f1c40082430f41) (w 0x1f63fd88090fa6 0x15d2082c8390bd5 0x1894029411b96e2 0x1bdc446810480a7))) (q (q (w 0x41633f873d0e76 0x17dc3f089450ff5 0x1cf439d86df111a 0x154449e413596fe) (w 0x6f2121c7fd0faa 0x14c287853916be 0x256437b8b76837b 0x1fcc33f81050e7a)) (q (w 0x187c01e8b5f1732 0x143c27e81bd0486 0x2dfa0dec0530a26 0xe8e3cc87d91372) (w 0xb7c5fa85890269 0x15bc0c983851546 0x148c29285ef128e 0x12cc28985390772)))) (q (q (q (w 0x1b7c36d8751056a 0x11a43cc8b7f0e7a 0x187c3ec87f50746 0xe1602984fd037a) (w 0xe4c200844512d1 0x340a48b3c8747 0x69434586cb0746 0x15d42bb82f517ae)) (q (w 0x8242f580c30192 0x1bdc37e8a790462 0xb7c26d86bd0dbe 0x246c234873d0e76) (w 0x78c3068105026a 0x1f645cc879900fa 0x90c1c3861f007a 0xafc25b81bd070a))) (q (q (w 0x14c287851309fa 0x4165af8a2a80fb 0x41448e82df14f1 0x2a4401e87f30fea) (w 0x1f426984c509ca 0x14c289850f09fa 0x189410140538c4a 0x1774029807d827e)) (q (w 0x4165488b0880a7 0x17da09ac1dd1189 0x2f5a09fc609118e 0xb5406180c915ce) (w 0xb4426741a585ae 0x1fda0deca91082a 0x14c2101c785093e 0x2c1c131420988c6))))) (q (q (q (q (w 0x90e2578a3b0552 0x2a7c04a8b0704d5 0x90c57b803d0a1e 0x26f2121c4af1476) (w 0xb5429c838585be 0x27ec0fe808f001a 0xaa430f826304ca 0xb7406482ca8747)) (q (w 0xdc01d81b10a72 0x7f41c282d48597 0xb2c2578a3b04d6 0xe144858094870b) (w 0xdc1d1861f0596 0x14c2578a3b0486 0xf3c4c984588487 0x13ec3c1438588c6))) (q (q (w 0x11a43cc87f30f7e 0xe8e30f87d90fea 0x2ac43f942438486 0x29ca1dccb99070e) (w 0xee43fa44598aa6 0x187c01e850f11ee 0x90c193835906ae 0x12bc45042438746)) (q (w 0x2fea1d1c24300a6 0xb2c1d784090b3a 0x17a4287803d17ca 0x22dc124808f014a) (w 0xc1c271846515ae 0x98c13281a5134a 0x12bc14e85ef0c3e 0x29443442cb80a6)))) (q (q (q (w 0x26ec298813113a2 0xb7c2698245048e 0x1cec446870f0bea 0x1fcc3fa829d1316) (w 0x20642e38b99070a 0xd5c5af850f08c6 0x187c57b82cb064e 0xe8c1218053095e)) (q (w 0x4c62a9890280a7 0x2cf4165c4e3161d 0xe8c12181a5134a 0x1afc53c41a580a6) (w 0x144c01e8a6303fe 0x340648b2f0a1e 0x4d20ffc53b0a72 0x26942d180270886))) (q (q (w 0x2cf430f81ff0596 0x90c1d18053034a 0x4d60fc82d480a7 0x177403e862500a5) (w 0x1cec44683ea80a7 0x14e30c805280fb 0x6963f785a90fe9 0x13220ffc9630f05)) (q (w 0x90e01d80391326 0xb2e2ba8bdb0c0d 0x248a103c2070b99 0x6ac16d438588b6) (w 0xee601489888747 0xe16064838510a9 0x1dd203ec07d0c0d 0x1f43e4878d14e6)))))))))) (q (q (q (w 0x1f60d287f31732 0xfae3cc870d0ea1 0x149c2f744438f06 0x1f212fc54b04be) (w 0x15342b285471642 0xdb422a845104be 0x2a7c42a84d1064e 0xe401d800d0192)) (q (w 0x14c29985370a6a 0xe14397407d8c3e 0x1894029853300fa 0x1cac43d84c680fb) (w 0xe1659582dc84bf 0x97e3f9825f0bed 0x116e3e383330f41 0xee2233c0370709))) (q (q (w 0x271c20a83f90036 0xf40648aad14f2 0x12bc2f7861f001a 0x143c29985370a6a) (w 0x14c03e85230a3e 0x804459800c8037 0x7f445943f98c36 0xfe401e854b001a)) (w 0x22a4103854a87f3 0x143c00d83d507f2 0x14cc29b853500fa 0x1b80a6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220456510832658),(13,628948804149519845395625631902),(18,224855228514332),(26,1049465171914481850),(37,15975263202939601338387),(40,8634076146023695310995),(41,136904634491092),(44,1297054836503805975),(45,1531292598890307604),(46,69822948220969),(53,129758010237125),(59,14094366420192233250910),(60,116558635663509),(61,873797844385079445),(62,9372067507812156735675),(77,115757045584086491657052185),(79,4464440851152175808532),(80,1342130966160039973),(87,999919527357005975),(89,864783495552507959),(90,7969853728537095381128),(101,12886278193),(114,122060489220301),(115,4464580486933705687060),(116,7859141737248313286809),(118,9298154414233064259749),(120,29231214808626033813761762493379106538569716686866),(121,8634112164374011387962),(124,52177918696913520918137652931048202258),(125,7018411948854286449054533474811925),(126,14094852773211955413023),(129,105563922063512),(130,999919526887252140),(138,864791195288543289),(141,1616852746614169674),(145,67103500542409780936261790),(148,11363464596172608692259),(151,13909709824972119056492),(152,13577299093589781389353),(154,855787295844212911),(159,4686036004055584063548),(160,36573843236356631646584852),(165,64382827035356422594650261),(168,855786745685713044),(171,255044362958993531783583424530),(174,1612345848115879971),(178,1540287703718469705),(190,6490680577825688097965428208623653),(193,4464440851153048338457),(195,2988723862498156314652),(196,14020390286112150356027),(198,1711473424000327788),(199,131407344877727),(200,846777897163530409),(202,8670974137770540777659),(205,70126220726137000102748296),(208,70125113998057619821199513),(210,17047568495),(211,52178243255081260601996605983754985491),(212,752167665607180391),(218,918840439003750548),(222,4746626127258904731301782721233067),(224,114859537981652103437107245),(226,126941897095516477280682037),(232,15238145628550903283836),(235,6973698017312745242760),(239,1032512722008842067634473984074),(240,855784546259771547),(242,1612347497450889295),(244,210015244132399),(245,136903963353236),(246,492783704000775463913650723540852478935079),(248,11806208975238779568175),(250,210015244607550),(255,12215287859),(257,114856586975549747159343206),(260,8191345279406211408032),(267,22971951976621062603735068),(268,13577668421745044717672),(272,105565935509676),(273,1720514711337615422),(274,1720480622986649694),(289,999920078253842627),(299,8486367063999016386617),(301,11437233557519181594646),(303,628949710917549918974093541436),(308,9408668240539762811033),(312,14094366416893698367582),(319,100065759666233),(323,210015244238895),(336,7121298999747462693017),(349,855784546259722390),(357,4685968450062046019646),(371,11806461178467314008105),(372,11363613216609780801565),(380,208915598319661),(382,22971952030670855738851356),(385,112163139592379),(386,9372062987717371166783),(393,112163139592373),(394,7600914342914192294043),(395,70126220762173494508462216),(398,1540282755311919129),(399,1035930177400332346),(400,70730646814520908402647144),(401,1135019818925662394),(413,210015244214319),(415,210015244181551),(416,210015244181535),(418,4095641090313740042270),(435,869298094457921684),(436,15906717853),(439,626468994619286449688080244892),(446,8191345281054136434850),(448,7121267470700773654676),(449,106115557154982),(450,8633932013241286017178),(451,128658296529007),(452,77077802650524625250238646),(453,1540282755110805583),(462,119860593516741),(465,846779545894019226),(469,12544348966810664149065),(470,2804229396314603225116),(476,1135019818925662388),(477,105565599031351),(478,9150639029330002755638),(480,188021387845654),(493,12101532543344930529348),(494,99135754459968184181399577),(496,113945095781774238230585369),(497,1540357530625753161),(498,58337681405931763935813792),(499,1148548761762652315),(500,103371643980144688172253238),(501,1396215950244036661),(510,32342123319906909152313362),(523,128657827512523),(526,55617340003330373889319048),(527,186922681638989),(543,16980353196),(544,1657384043480342607),(545,1396215952123822142),(548,67103500542409780936302778),(549,188023938105423),(550,1040437629546848425),(551,8117553790714981597333),(556,37782990633098766778277929),(557,9298023804342151118911),(563,8633932013240480686234),(566,69825901248591),(568,11437233557518980341782),(570,218259165700130),(571,1747605571018391611),(575,1711436583985127484),(576,13208922725546104094772),(578,1711436585058705461),(585,1148547112294138043),(587,1747441190875791432),(590,188021991923734),(602,136902687924377),(608,12765709898993914953754),(609,57491017589530227767376192838092308498),(614,105565599539261),(623,3431499767861028945948),(630,121510733455532),(634,139103053717676),(637,4686035989759986688053),(653,1148547112294113455),(684,15237474515782581280809),(687,126457260343401),(693,1076488969238700206),(696,7084387493899106459752),(700,11437274093764252966934),(701,6826119565520749650066),(703,1346600480524247074),(704,4612231012810534379573),(718,16913375466),(719,855785096552431639),(731,9371999958215322099796),(732,13208350699117684908079),(734,1148547113099706558),(735,105561236906037),(740,11437553318590417354777),(749,1139540462862434491),(757,13208922725546104193088),(773,14093884489946221781051),(774,115461049885357061880930398),(776,8670969634721742938274),(784,563016480854868028),(788,213859441066002),(789,1531274456545533977),(790,2877989338365145890834),(791,208915598762044),(792,218257487577106),(793,220457182003228),(794,224855362748446),(795,4464382312605236363284),(796,3449209),(797,3481897),(798,3547457),(799,38386789383548337880735769),(801,3252489),(802,213310356422684),(803,216059135492124),(804,217708402933788),(805,92367500042293),(806,222656205258780),(807,70730278001244871293337749),(808,213860246470686),(809,2878034374362090684444),(810,217708537167902),(811,27716632626),(812,28253503538),(813,869297544769216676),(814,810733705035440277),(815,3383643),(816,2367765),(817,3252501),(819,3514649),(820,3186971),(821,3219739),(823,4612231011161266937911),(826,3219749),(827,3252517),(829,3252519),(830,15436726471),(831,1720503715952058462),(832,1711436584052072507),(833,3186987),(834,12765570287955625025562),(836,1148548761762848943),(838,188022797328454),(840,3416373),(841,3449141),(842,1697926886896394299),(843,126037305911864474783621202),(845,3449143),(846,6715299441656187068475),(848,14630772831),(849,3416379),(850,846777897163497635),(851,3416411),(852,1711436585125978189),(853,3187007),(855,13208364209916567019555),(857,11806479192865622122537),(859,572023680109625406),(861,105565196853305),(862,27985068082),(864,2810185),(865,3481929),(866,181974275031068),(867,3219787),(875,4464526443738177142804),(876,3449173),(879,3449175),(880,873787398487720084),(881,188574767890526),(882,1121523314298650777),(883,1121523315104096440),(884,2039872),(885,3187039),(886,828761848514101396),(887,767593552125670840301001302066),(888,4612167954170756350020),(889,139653682085999),(890,1878061525001658410),(891,3449191),(892,3481959),(893,563010433741979690),(894,3416427),(896,3481963),(897,1040435979876753583),(898,3137905),(900,38387379751426739206348879),(901,3481969),(903,208922913775676),(904,15704498285),(905,819747501359243321),(907,16643858473),(910,4612231013362907709496),(911,65289853509026811628535944),(915,1720444882952609847),(916,14094177265709348806750),(918,207266331328572),(919,1892498),(923,1720444883556851791),(924,13208688504274579947623),(928,13577290084189959888937),(942,102266662355071),(943,102265185853589),(979,7822257256847622438975),(985,8634112164373742952502),(1029,112161730027669),(1030,16644882537),(1031,7084387492799594340410),(1032,864791196093849657),(1033,7084396501100978446393),(1034,1035944470648791124),(1035,6715371514092491055158),(1036,9187537021075908370600),(1037,1724984222882439260),(1038,25233924199),(1039,206716307038264),(1040,65288746528717261354745992),(1041,544992735019860018),(1042,37782326334113491792052244),(1043,11363487116369768685587),(1044,215509513912350),(1045,31132717844420014532444178),(1046,1711436585125814325),(1047,139649251500085),(1048,990909029500231833),(1049,9408830389920308936850),(1050,1148547112361484495),(1051,139104127639708),(1053,3383607),(1054,3088695),(1055,309513120482894863150660943890),(1056,15772172434),(1057,1925266),(1058,136903896244420),(1059,140203773485214),(1060,1121515067961319577),(1061,139101912670395),(1062,1139541013624758459),(1063,38388006841624609830641689),(1064,11437260579666835947545),(1065,869298094726176922),(1066,999920078253678739),(1067,1148547112294269115),(1068,9187518980837935972488),(1069,140201558532283),(1071,130305752391836),(1072,1040432681274646678),(1073,990910679572979859),(1074,130306423758996),(1075,11363757331797856657444),(1077,188023401308239),(1078,3137879),(1079,13209409045030117195855),(1080,869299193969549462),(1081,10330460438842279403528),(1082,120960574726297),(1083,4464607521177330122808),(1084,544996035031523398),(1085,3383679),(1086,3137913),(1087,207266465562686),(1088,1121523315305259177),(1089,3416405),(1090,25703686200),(1091,27918278712),(1092,122060489269402),(1093,1148524020402397338),(1094,3416445),(1095,3121529),(1096,207266331197500),(1097,76473265944734366996922555),(1098,1121526065225490645),(1099,1139515171880214682),(1100,227057674731582),(1101,210015244501071),(1102,227057674633295),(1103,210015244378174),(1104,1121515067961417897),(1105,990910679573176521),(1106,572023680042254392),(1107,524942193923181557990164701330),(1108,113262516822174),(1109,1148521271623344282),(1110,869297544769233046),(1111,3121493),(1112,1720444883556876367),(1113,986392784549527699),(1114,1121523865061089461),(1116,11585118262331840045082),(1117,58337681405931764070031520),(1118,1612349146718330953),(1119,1612355194434936905),(1120,3383639),(1121,563016478237351991),(1124,207264250740806),(1125,101167350997015),(1127,10330428913095199105044),(1128,4464580490782197710904),(1129,572023680512360510),(1130,28253823080),(1131,25703686248),(1132,9298280538115327877333),(1133,206716306726967),(1134,206716306726965),(1135,7969862727489610236040),(1136,84627500849882925092773908),(1137,13423149161),(1138,121510263562434),(1139,1711436584052072501),(1140,1540287703718445129),(1141,11806208973589176557600),(1142,1540276157235519513),(1143,93694149362606511313272854),(1144,1396151622572630041),(1145,1693419987324444697),(1146,13208440772759567261734),(1148,186923151433748),(1149,1121496923871953046),(1150,210015244607582),(1151,66527634972745),(1152,186923151433796),(1153,13577299093589848498217),(1154,3088727),(1155,732891939128577147048787517448),(1156,1148518522441556137),(1158,206716306726937),(1159,842274297670394025),(1160,13208364209916567019561),(1161,1076489516310028442),(1162,8670929088029365018788),(1163,1612347497450889286),(1164,209465488818270),(1165,4686036005156035477596),(1167,65289853400927223680278664),(1168,1540282755714572313),(1170,208915598762076),(1171,563016481056194633),(1172,1540287703114391574),(1173,103371643899063402742136914),(1174,572013783833788489),(1175,1720444884026400827),(1176,1697907642758479940),(1177,4464580490782197825604),(1178,139650460450984),(1179,210022761488511),(1180,207266465562718),(1181,17046560871),(1183,1144019870682701883),(1184,210015244238879),(1185,959370087072440467),(1187,65288783480752204265234568),(1188,11363464597822077575204),(1189,128656686538949),(1190,102266796671027),(1191,2576175524320915724159657292742676),(1192,7084401006900703273116),(1193,93694149362606511313272870),(1194,113811936993429),(1195,8633941019887496151101),(1197,923343489412317364),(1198,6247212441975951907946435300466732),(1199,14094177263506634424379),(1200,1040435979876753577),(1202,119860995194963),(1203,1058450378654703779),(1205,9150449850652828827709),(1206,855787295844130979),(1207,188025011920966),(1208,120411020501140),(1209,115463853326510728799469615),(1210,1711436584051974173),(1211,1067481766225600674),(1212,1058450378654703789),(1213,122608164495519),(1214,981901275522916436),(1215,65289410679062857581273236),(1216,563016481123303480),(1217,563016481123041336),(1218,9408897943914786971846),(1219,65289410679062857581273238),(1221,1720503715952058430),(1222,131405465313438),(1223,1630362445917511754),(1224,846777347407683748),(1226,8634116678970970251451),(1227,89464975092337560468619289),(1228,819747501359702073),(1229,1540282754305286169),(1230,959372835851509917),(1231,8818471513222290849942),(1232,105565599555647),(1233,864790095776915513),(1234,112162871140533),(1235,69825095778354),(1236,9408897943914652590254),(1237,229253677801525),(1238,1765463286167887918),(1239,1765463285496799278),(1240,13577375652582879780905),(1241,11437553315291949621270),(1242,11806208975238712434729),(1243,1445725306756800571),(1245,8117553783566612283539),(1246,9298212981919142182972),(1247,4686017990757257560120),(1248,109962438058089),(1249,1657421977034227792),(1250,229263878889532),(1251,128657827389637),(1252,1148521271623344298),(1253,732891938021731965830582026265),(1254,38388006841624610099077145),(1255,93090424349583742737989661),(1257,188022797279254),(1258,15704514671),(1259,1035933475935215680),(1260,9371810782839703584831),(1261,113262651236535),(1262,181974409265182),(1263,1035926878865449012),(1264,114852565035841494197010497),(1265,963211045193030827897044484118),(1266,96718677547953526690521113),(1267,188022796804115),(1268,1765480880367058974),(1269,2804103279580172009500),(1270,38388006868657203382304821),(1271,13577348634283650588713),(1272,544992735221301270),(1273,1139539913106489500),(1274,8744810636617775857818),(1275,98966449619093),(1276,1892458),(1277,855785096552505507),(1278,10330856755609085313032),(1279,120410819076292),(1280,57495804275338517997267879484906291226),(1281,1711473424000327772),(1282,13577299093040092782665),(1283,93696436758871651297673241),(1284,127007888449685),(1285,11806479192865823457325),(1286,92367097372725),(1287,1053954476615459010),(1288,959372836052836505),(1289,1720444882952659003),(1290,188022797279302),(1291,15436079215),(1292,13577299093589848498223),(1293,990910679572783257),(1294,13624737989),(1295,990910679573160136),(1296,136904768413849),(1297,208915598368813),(1298,13577366645383625023529),(1299,1711436584052023325),(1300,8633941017688607113279),(1301,104466155413658),(1302,1067456478330593434),(1303,120960776314901),(1304,139101912670389),(1305,3800349060048760324114),(1306,959370087072440473),(1307,1121513417821560985),(1308,120960977592474),(1309,1121515067961434281),(1310,196819762864201),(1311,38388006945228844958187568),(1312,732891939128536614101915607076),(1313,89464347867014655371427876),(1314,93696436785893249061896230),(1315,4612231004564197146677),(1316,4612231013359887515701),(1317,186922681475101),(1318,102770500966292360578662429),(1319,1531274456948449300),(1320,869299194237984938),(1321,25300713522),(1322,1148548761762881719),(1323,544980639586648086),(1324,1121523315305283753),(1325,1396151622304178207),(1326,579413671530262612657850040474),(1327,117109532336276),(1328,1148547110146531482),(1329,9372022455321329320094),(1330,1445724206037213237),(1331,13208364209916567347279),(1332,1058450378587496602),(1333,1139513522209980564),(1334,15386372533259505950771),(1335,886461786031288120993110229039),(1336,3121473),(1338,911225422741639624639832981552),(1339,210015244001311),(1340,103366643802266),(1341,210015244476478),(1342,7707630123939681408462028938928172),(1343,188025011920918),(1344,1720444883825385534),(1345,210015244574799),(1346,210015244607579),(1347,10403119255),(1348,1040437629345521833),(1349,1720444884026400799),(1350,9187325324954648723604),(1351,70124486763723117825433736),(1353,11585118260682169860122),(1354,66527433474098),(1355,210015244632155),(1356,130305551278274),(1357,995399983804268701),(1358,2878034384807786692636),(1359,999919526551707795),(1360,6288170956947120013103123057229862),(1362,1139515171880214698),(1363,15906439365),(1364,13691846853),(1365,8560262144282467025032),(1367,824258248618221716),(1369,96716463925156082222358553),(1370,25233924169),(1371,1058467972988494019),(1372,140201558532279),(1373,105565331120191),(1374,1711436585125814331),(1375,563016478237327405),(1376,4649007398022665322526),(1377,13577366648683770683437),(1379,1711436583582212125),(1380,1711436583582310429),(1381,544992735691186244),(1382,837759151493054619),(1383,8633941001195530043449),(1384,1540300898462031945),(1385,7859141737248246145160),(1386,13909408017268712341533),(1387,94569275646117),(1388,878300893853974677),(1389,574469468045031985667647225992),(1390,7859218298442515480729),(1391,855785096552456355),(1392,959370086870974617),(1393,106663500800151),(1394,1139540462862295221),(1395,11476992165),(1396,89464347849000257130405926),(1397,1711436585125765173),(1398,959366237774971033),(1399,1765472083737165854),(1400,878304192523108507),(1401,810737553594581141),(1402,1148520721666203814),(1404,574473699432992604957456220296),(1405,59485062437012990036642639330333130770),(1406,9298023808193998979221),(1409,959373384130732181),(1410,8486488678785503658037),(1413,70126220762172394527023240),(1414,4686036005156035239995),(1416,1612380483202383975),(1417,120960977461407),(1418,1711436585126027349),(1419,1053941277240696884),(1420,864779649745617045),(1421,1148544913472209071),(1422,107212988154007),(1423,1612349146718330947),(1424,9187302806956243468435),(1425,14832804012),(1426,990909029701664916),(1427,1148539963388158127),(1428,206724830904441),(1430,1067456477927940244),(1432,4464575981683669950517),(1433,1693419987257532469),(1434,1693419987324641305),(1435,14094456525172545388606),(1436,9408879922918737649830),(1437,8191345281054807646380),(1438,9371999958213980504232),(1439,66526158192690),(1440,32946032777861764011687964),(1441,126455112474729),(1442,131407344656581),(1443,1697917539906838602),(1444,1139510223138218132),(1445,3992269000817980228833243461162848717086572578),(1446,864791194214801465),(1447,1121513418693992617),(1448,1139539911093215405),(1449,1148547112495603902),(1450,1040432131384615062),(1451,101167217672253),(1452,37782990633099316534140969),(1453,1040435979809628329),(1454,1040437629076971670),(1455,113262516986039),(1456,14967021764),(1457,9408663729243554046105),(1458,1148531167496429742),(1459,1693479915003781176),(1460,140203705950367),(1461,5030517960476306921193488325591202),(1462,6936804533563641110676),(1463,1787965339641208866),(1465,12215083159),(1466,102815747006615),(1468,959372836119945369),(1469,986394983572717723),(1470,13208922725546103660648),(1471,14094348405793723768926),(1473,116560715472954),(1474,869298094457921700),(1475,103366241058837),(1476,13209003792540433449084),(1477,1878139598783643834),(1479,9372062984418702459000),(1480,846776247090618516),(1481,13872816334623797616744),(1482,13209012799739688190056),(1483,1117009262800306196),(1484,16913350765),(1485,13577366648683972329520),(1486,9298212981919678693497),(1487,4612231013360290168885),(1488,1040432681140420756),(1489,105565196886077),(1491,9371999958214516875368),(1492,128155287328971107636936763),(1493,1058463023441027221),(1494,855784545655660693),(1495,120410818912409),(1496,11585118262331840045098),(1497,14094348405790032511035),(1498,959373385405841557),(1499,8117540287062723698850),(1500,14020579443897663463516),(1501,100067638714425),(1502,106663500767381),(1503,37782879934619926011486249),(1504,1053942376752324662),(1505,71939277558298949392384158),(1506,1711473423597674588),(1507,873798943896707223),(1508,1121502422705283220),(1509,1747465381138309164),(1510,927842140230459543),(1511,25569468519),(1512,7708202090626723841262795682693212),(1513,8633941019887630368831),(1514,999919527222878402),(1516,1720514708115996782),(1518,120960977199258),(1519,1121496924677275796),(1520,122608030015637),(1523,1860126296564482158),(1524,756688308402659385),(1525,7859231816388424515733),(1526,1058466321975730331),(1528,7084387493899240202298),(1529,1711554783766814749),(1531,1711436584052170821),(1535,1139540462862434485),(1536,959373384130699413),(1537,113262651236539),(1538,842274297536159913),(1540,954852741670437013),(1541,8634067138824910356628),(1545,11437526295343385714710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7c30f8b9904bd 0x1f4029853309fa 0x1cbc064803d14f2 0x81e03e850f00a6) (w 0xee44598a2b0379 0xf4590861f06ae 0x32401e8a790192 0x1f428782070e5e)) (q (w 0x151c2b285330a6a 0x6e31280530036 0x6c063811108cd 0x14c03e85370a66) (w 0xde203ec6190037 0xd7458d41118196 0x81e15a86e4837b 0x1aa12fc8a70dd9))) (q (q (w 0x2a9c2c3435d954e 0x12a445043f9943a 0x134429c8b7a88cf 0x131628c840f093f) (w 0x96a263cba31379 0x1d043b6425b9056 0xd6c24945198abe 0x1496543826a8927)) (q (w 0xe221eac53507a9 0x1b439743898b86 0x151e18182d480db 0xf42bac5371065) (w 0x13844448855018e 0x152a2d1c511037a 0xf562e2816d07aa 0x1cba13ec27d0f31)))) (q (q (q (w 0x3162e1803d018a 0xd961b2838907a9 0x5bc01e84510a95 0xd96309836506c2) (w 0x178a1eac55b0f95 0x314309454b969a 0x132450e84491636 0x14442d184e11112)) (q (w 0x11264e2871a818b 0x168e3e088c30ff5 0x1c8444686f917a1 0x216c16a45c78e36) (w 0x342e6c03d035e 0x186e41687828bd3 0x1afe168885f0bfd 0x1b2e39886391651))) (q (q (w 0x2e7a36dc6170fe5 0x1b963e087850b16 0x1be42f584850901 0x178438d8721111a) (w 0x120640886e50aaa 0xaf405384a70911 0x2634131831504d6 0x29541ad8455168a)) (q (w 0x1b6c0628480814f 0x222426480c7014e 0xaf630c851109c2 0x1df4599888f0909) (w 0x31437282bd0f72 0x31c05388110db6 0x144427088890992 0x287424442bd8c32))))) (q (q (q (q (w 0xf0412d431589c2 0x22fc04388270b5e 0x296c18a84a70eaa 0x1be441d88c100aa) (w 0x1c8438c81410d22 0x2ccc17982270e36 0x1f3c3c387c30aaa 0x3141de82bd0fee)) (q (w 0x31c05388110db6 0x144427088890992 0x1c8459a40a78c32 0x2e243ac85550df2) (w 0x96e3fd87d30f8e 0x223431782df0bd1 0x267a15ec54b0e36 0x101415e8a5506b6))) (q (q (w 0x13842648105005a 0x2a1c06180c70192 0x29c5d7825b1112 0x32606285110c2e) (w 0xddc0a68b870139 0x137c22e85d70a32 0x249c317808701ba 0x6e43a9855b0b16)) (q (w 0x109421083da820b 0x18bc17b892509be 0x199c2f581050aaa 0x223438586c30df2) (w 0x152c38d87210e46 0x4160dc83bd169a 0xaf652a8b270ad5 0x12dc0648307020a)))) (q (q (q (w 0x1384264861908f2 0x185c0538baf04b6 0x2bea064c0c50a22 0x3dc08c85af157e) (w 0x233c1e088bd08e6 0x155404388ed1336 0x27ec1de40f78792 0x1542e6824101ee)) (q (w 0x1064202885b007a 0x2cec016837d091e 0x31c30c84e10992 0x1d5428888890186) (w 0x1c6446087210df2 0x2ebc40e87230cce 0x20aa07bc0c50fee 0x16bc2a188510662))) (q (q (w 0xf0445e85d908e6 0x4161e4808711da 0xc1c08282bd0779 0x1be441d88c101ee) (w 0x155440e87210e32 0x1fdc3e18acf0eaa 0x186427084c90192 0x185c0538baf04b6)) (q (w 0x2072064c0c50a22 0x1f3c2d3858b168e 0x2ebc12d80c90f9a 0xfec30b80c5014e) (w 0x29e28884e10992 0x1d7c064c18f07cd 0x132444480c5062a 0x1b9207bc51109c2)))))) (q (q (q (q (q (w 0xa144ae410584ae 0x2c5c2c885930bd6 0x171c34881df0df2 0x15542ef871b0e42) (w 0x4160798b9d020a 0x171c2ca869112b9 0x2ccc55f8a490e36 0x1fdc3c387c3159e)) (q (w 0x1df20c7c0f3173a 0x63c08287b90b02 0x2e7407980f7094e 0xfec0628479096e) (w 0x185c05384e10992 0xa444c140f78a22 0x1d4c082c2e50b16 0x162c0ef418f8f82))) (q (q (w 0x63c2aa85df0e36 0x1d3a0c7c25b01e6 0x3cc0c787b9020a 0x2e644c1410584b6) (w 0x96c0828957159e 0x1fb445f87ca820b 0x3dc5d78104831f 0xfec30b80c5014e)) (q (w 0x29e28884e10992 0x169c2c5811b1479 0x1f443ff87f9100a 0x185c0628619014e) (w 0x144427084c907f6 0x1a442040a78c3a 0x31614d826480d3 0x3de5118a711415)))) (q (q (q (w 0x1e143fd812f11b9 0x168c3cd41058f82 0x14ec262411b8f5e 0x29c28d89a9025f) (w 0x2adc5ea812283bf 0x144427081df014e 0x144455b888917da 0x1e2a053c0a709c2)) (q (w 0xfaa091c7870c5e 0x2cb20efc7990776 0x261a120cbff1462 0x27fc0534257856e) (w 0x49c054897084b7 0x14c41fb861d01be 0x1ac01c846308a2 0x13242ce825b1296))) (q (q (w 0x144425188890c2e 0x1ae42180a709c2 0x25c206fc1df0f05 0x2224251806b009e) (w 0xaea035c511014e 0x6dc4e440a786c2 0x1c6441d844283bf 0x153c2ad87cc84b7)) (q (w 0xaf603587d88577 0x194a0e8c1d10e31 0xa14523430785ea 0xcc62348a52862b) (w 0x14a1bbc81d045e 0x6ec162437d8a66 0x9aa0ddc2e306f2 0x9aa162c2630af6))))) (q (q (q (q (w 0x205a028c2c500a2 0x94c2a142e384f2 0x9e43df425394ae 0x20721dec7990777) (w 0xf543f841d183a2 0xf5638b876a8783 0x12721edc2790f31 0xf9e32886290112)) (q (w 0x2d8a1f5c16f1671 0x244062442182de 0x268c2108746818b 0x99404887448843) (w 0x170c01e842116b6 0x174a210c26d0c26 0x6da221c2130b1e 0x27842e841cf839e))) (q (q (w 0x31c1af82d688a3 0x21841b280ae88ab 0x2be309836307d6 0xd963df828f0ed5) (w 0x11c2240c3630189 0x191431883e70112 0x7443fd43e78c92 0x11c62a7854083a3)) (q (w 0xf9c33680bd0375 0x8bc12c8089000a 0x6ee5b285bc800b 0xf9e5118bcb08ed) (w 0xeee26683bb1305 0x1fc43cc8b990fe6 0x14440de85c50d12 0x27820dec6170c3a)))) (q (q (q (w 0x21dc44686f903ca 0x23fc2d3871b0e42 0x20542c582790bc2 0x1f743ca87db0f76) (w 0x278443b41e58fc2 0x169c13c886f08ef 0x1efc3f787ed11fe 0x1c6444686f91182)) (q (w 0x20342ef871b0e42 0x6f40f284691732 0x1b6c035861d0c2e 0x21bc4f044898f32) (w 0x153c2d387a50ba2 0x1af451e822f0b16 0x1be4385871b111a 0x207438c88c10e42))) (q (q (w 0x1ec446187c2898b 0x2af2262c469098a 0x1e443c78bc1179e 0x7940e8811b098a) (w 0x74624487f08237 0x11c44e9815705cd 0x18f402583cd0796 0x1c9443c86f91182)) (q (w 0x178c2a787210e32 0x1fec3e3878b0ee6 0x2efc3b341578fc2 0x1f6c3dd88150efe) (w 0x8ac41f41e58fba 0x223435e85f9158e 0x48c101804b0796 0x295c38d8725111a))))))) (q (q (q (q (q (q (w 0x1ac0f284690bc6 0x1162025c06b02ae 0x1f143c487710b16 0x12c3ff87f9100a) (w 0x30c0f083250372 0xb7c136807f0172 0x2bd413582dd058a 0x187401b8a9f1392)) (q (w 0x16941b081bd0c2e 0x74434482050402 0xec028404b8a22 0x1a241028361006e) (w 0x11a459840518a22 0x1fec3e3878b0247 0x18ba0abc7e10f6a 0x1c6c4468189101e))) (q (q (w 0x162c082854f0bbe 0x1fdc0918786820b 0x4143ee87b10f86 0x1e22082c06b02ae) (w 0x12c0288105160a 0x185c30e81bd03a2 0x1334317404b80d6 0x1e5440a866e80a3)) (q (w 0x1b240f641058f52 0x1bf435e8a6d0d0e 0x15041e583cd08d2 0x18bc16f84548247) (w 0x55e46d871b111a 0x1e620c4c61d0f7d 0xf43f7818902ae 0x260a0abc6db0096)))) (q (q (q (w 0x4dc57a8b9904da 0x22ac16e838505be 0x17c41af80c702ae 0x4de02586db007a) (w 0x15d20abc9e10e81 0x4dc02580391376 0x22345cc85f48313 0x6e62f885e30e36)) (q (w 0xb8c00c89270f25 0x643dc41bd84f2 0x6f43c889270166 0x6e41368b4d128e) (w 0x624269852b0a4e 0x170c52a80390c3a 0x1fbc36d81370a22 0x223438584508313))) (q (q (w 0x23fc40e871b0e42 0x20542c581bd8b4e 0x245a0e8c7db0f76 0x1fb440685a70246) (w 0x1be455f82bf096e 0x10ec0c481d10e42 0x1ac2f1871b0c3a 0x11da091c1370db6)) (q (w 0x1e6c1ec854f0b4e 0x144452a81230f66 0x178c38d888d0b16 0x1b6c09b843b0312) (w 0xb540d185768247 0x1bf409185a50c1e 0x178c4c1871b05be 0x6f2091c6db0b16))))) (q (q (q (q (w 0x6f62c5879b0a9e 0x134c16f896d1065 0x144454f89250c5e 0x6f41ad8af50d96) (w 0x624091826d04f2 0x48e36d81370876 0x1b1207fc0ff0a19 0x137426d8401037e)) (q (w 0x2494317898f0aee 0x1c6c1e5888d0dfa 0x153c2d3881d10f2 0x74409187c10b16) (w 0x10ec30e806b096e 0x48e36d8189026e 0x2cfc53683cb04a5 0x223456484690c92))) (q (q (w 0x6262ca86a8826f 0x5960b280ff1251 0x1742091c1230fdd 0x1eb20dec4410716) (w 0x7462c5898305ca 0x1de43a584810f1d 0x2d9421041e5807a 0xa44142861d07b6)) (q (w 0x2da401e41ed851e 0x18742f885cb0236 0x144403581d103da 0x1b6c09181d08237) (w 0x1534057876a83a3 0x14439886390bbe 0x187428885c30712 0x90c56d41ed8236)))) (q (q (q (w 0x134c23184b10032 0x2ee43a5876101e6 0x144401a80e5157a 0x7b4365861d00d6) (w 0x7441368291051e 0x1b6c025858b0236 0x83432840358246 0x3ce266898281cb)) (q (w 0x1e4208dc61d0b16 0x74630e858b0776 0x7b63b182930e99 0x1d32101cb5b018a) (w 0x268c145816f04d2 0x9b41b182030ef6 0x1b6c30e80508407 0x1574057876280a3))) (q (q (w 0x1cc431c85df0a9a 0x80c01e85c300a2 0x9b430e851103a2 0x1b6c09180350236) (w 0xb0c317404b8096 0x1c0444686bd0aee 0x169c40e8ba90e36 0x11a402587c10a9e)) (q (w 0xd43d287bb0b16 0x1b6c091861d00d6 0x2d6c1f58ab8806b 0xd601a87ee8097) (w 0x223413c8189026d 0x236c39086f90e36 0xd43f840518a9e 0x9e455f8050806b)))))) (q (q (q (q (q (w 0x2be299803480a3 0x14213842911a1 0x2b042258441163e 0x22c0448a33142a) (w 0x2a8412c816102be 0x20ec460863d149a 0x220c351870b0df2 0x1c6c39087190e4a)) (q (w 0x20741948279045e 0x1f843da854f08d2 0x163d087fb0f8e 0x2263d7854f0ae1) (w 0xb24096804701e1 0x254c4778ad5058e 0x224172832901ee 0x1c6441d871b0d46))) (q (q (w 0x9e42f187250c7a 0x8bc02887ae808f 0x1f02023c105008e 0x11c3d287bb06ee) (w 0x15cc30080050f32 0x185c42b806b096e 0x1601a80af0c3a 0x11e2de83610375)) (q (w 0xcc107816514e9 0x1aac37586d1068e 0x62456486450c8e 0x1c64460871b111a) (w 0x1c84385854f1586 0x170401e80ef103a 0x180419386130b4a 0x22e2e086888113)))) (q (q (q (w 0x2be142829103c9 0x191c54e86d114e9 0x29340c4886f117a 0x230431e8ac3015e) (w 0x220c446870b0df2 0x1c6c39087190e4a 0x3bc5b4881d0b4a 0x1ebc01e854f0112)) (q (w 0x93c3d487b51706 0x1fb2044c08b008e 0x177a023c511008e 0x2be15e854f0662) (w 0x19ec328832d1695 0x29bc43786490c8a 0x288c0c48ac90a9e 0x1be4460863d157a))) (q (q (w 0x1c8438c8725111a 0xb94127881f0e36 0x16940d4826281e3 0x9b401e8b6906c6) (w 0x2bc2ec823501e2 0x1b6c023854f057a 0x124c03584b70112 0xd4002808b0c2e)) (q (w 0x1630e87bf0a22 0x1fb2023c53b093d 0x22e01a80898a66 0xd4002812f0f59) (w 0x1a042698834815f 0x2bc40e871b111a 0xd400286db0116 0x27c407f8a148117))))) (q (q (q (q (w 0x1ee42318985077e 0x23041f386eb02ca 0x207438d8719111a 0x1eec29987c10a9e) (w 0x12dc36d808b0f4a 0x10ec035861d0c02 0x1fc401a8005025e 0xd613b8756800b)) (q (w 0x1daa035c07d0f59 0x12045c7bf16b2 0x2be3fa80058c32 0x18f411c817d1489) (w 0x71439a86930d36 0x3c6179833311ce 0xbcc10a8a6506f1 0x12b407480b681ef))) (q (q (w 0x25a05bc075056a 0x672074c3d70012 0x3fe04b814902ce 0xdc0744105801a) (w 0xb2074c1790076 0x10c408dc31316da 0x25fc1fb83f50242 0xe42090c2b70032)) (q (w 0xdc10d819f1152 0x9840bc41238076 0x48e091819f0722 0x4be0b6821b033d) (w 0x4de18983e50059 0x1bc1fb83f50862 0x47c006897f07a2 0x2c2c258808d021a)))) (q (q (q (w 0x2362b382b70032 0xf4c09080731555 0x159c097808d007a 0x23625882b70032) (w 0xc4c016821d0245 0x2a3a091cbbd075e 0xf3c01e80970436 0x3fc5de812307ea)) (q (w 0x64033806f014a 0x19e04684b1056e 0x67c0a4816b01d1 0xadc00c821b0342) (w 0x25e2588121011a 0x23c0bc838f033d 0xf41e78105000e 0x19c4bf8121012e))) (q (q (w 0x23425882b70032 0x48c33e83f480cf 0x1bc04680190072 0xadc033811f12fe) (w 0x2c57c408f8962 0xe408f8add011e 0x234258801900ce 0xfc4472853080cf)) (q (w 0x4dc087800b08ca 0x11941f8408d821a 0x4dc0468bbd075e 0x27c43f8408d821a) (w 0x25e1df808f8fb2 0x47c4bf806f011a 0x12c403f82b70032 0x23603385690a9a)))))))) (q (q (q (q (q (q (q (w 0x251a074c90513a5 0xadc00c808d024a 0x10cc0da408d8962 0x3fe039848d1062) (w 0x3fa046c4b1011a 0x4944bf40ff8962 0xfc2082c4b1056e 0x15a42a6807f012e)) (q (w 0x64258806701fe 0xf41a88136812f 0x2e5a090c46308ca 0x2940908097074e) (w 0x3fc082805500de 0x153415b808d0122 0x237a033c0670ad2 0x19e25880670032))) (q (q (w 0x253a046c1a517b1 0xf1c316409785e6 0x64401640a58786 0x257c5f8860681ff) (w 0x33e0678b40820b 0x4865158afd05ad 0x56c1e385af0a89 0x1f1c26a87ba8247)) (q (w 0x4de2348964825f 0x57e3cb83330f79 0x57a0b2c4d50fb1 0x57e30386050a02) (w 0x2fc20b6c05b0fe5 0xb540bcc9d9127e 0x13412f417d864e 0x206c394404d8dda)))) (q (q (q (w 0x68600287e48323 0x12944b841a98fea 0x6ee2238402836b 0xc02184c10d0a) (w 0x7961558c0483a3 0x2072101c8910bc1 0x178a102c5ad1272 0x218c04a40e981d2)) (q (w 0x13c4245410f821e 0x86e232871e841b 0xccc1378227012d 0x11bc280892c812f) (w 0x29fc28086e2846b 0x12641cc84028473 0x90e23785010986 0x1c8437c85570a81))) (q (q (w 0x2d41b6424f82b6 0x122c21a880a816b 0xa741234253890e 0x98601d836c84bf) (w 0x9a63df869d0f59 0x1822137ca970f45 0x1caa0fbc60503ee 0x21b453f42778cbe)) (q (w 0x129c10642b794f6 0x26ca161c073057b 0x21ec41d8727092a 0xb1e0e6821e858b) (w 0x1fa2171c0e90fb1 0x13543f342e78a02 0x13543f543258fbe 0x12c412b43298fc6))))) (q (q (q (q (w 0xc4c07f4257824a 0x2d6a07fc2ab133a 0x9fc2f1433193b6 0x1c6443d808c868f) (w 0xd7e1e085de86a3 0x1f921a6c34d05a9 0x17d4404436189aa 0xdde29485fe86c7)) (q (w 0xe263ad85a90ea9 0xe3e03a84f30915 0x16a0d9c1b305b5 0x16b454b43bb915e) (w 0xb54084836c8787 0x297416b436d85b6 0x33e06784be878f 0x145428b89090079))) (q (q (w 0xf4e1ab8a68879f 0x9821ebc29f1159 0x145c01e42618072 0xa6c12343db8a2a) (w 0x10f40c343eb80de 0x10062808a1287eb 0xb5209ac135043d 0x4d61c88135039a)) (q (w 0x1f8a049c0930019 0x14043fa41cd8f4e 0x165c17a8a3e8843 0x9de13b84be887b) (w 0x3c21ddc3bb11cd 0x7d43f740f18502 0x2ffa228c87b088f 0x296222ac02906d2)))) (q (q (q (w 0x2c343d64459854e 0x1fcc3fa87bf034a 0x187c5cc80050036 0x7540a9401b8c4a) (w 0x29620a9c859062e 0x193a23bc4ad0572 0x12060da884509c2 0x54e2b282a702a5)) (q (w 0x17ba244c9430e5d 0x1202249c01b094a 0x6c24982b90566 0x6c30f859d112a) (w 0x124e03f8a7e8903 0x2aba24ac3271131 0x2dc016449980e6 0x13062ac8718893f))) (q (q (w 0x131609284b10a61 0x133623489310bc5 0x178a279c4691139 0x1e42286c4691192) (w 0x1c4c3a6876304f6 0x23a4043874e8a23 0xfa649583e90936 0x16a22dc45b1011)) (q (w 0x2ecc18f451580aa 0x64410431f8c0a 0x146609787bc8a2f 0x25228dc28d1485) (w 0x1c0664095800e 0x2600480cc800f 0x3201fc03f0019 0x304006404f809e)))))) (q (q (q (q (q (w 0x3061178a06801b 0x3da064c10b0191 0x17741af40cd8502 0xd7e2f884c681ef) (w 0x131e29a85371779 0x14a62da83350c0d 0x1332295c3371281 0x1c6c44684db17ee)) (q (w 0xc420145438bc6 0x12fc25e81d10176 0x5bc135403188d6 0x155625685ee83a3) (w 0x226a2abc5531221 0x43404a45598a12 0xe3430f8322812b 0x76c05b891f005a))) (q (q (w 0x12b424c8a37003e 0x2de14e86e708ee 0xc8e28383370c11 0xe362ef888f158d) (w 0x299a08eca770239 0x2802256c8b10b76 0x11bc12189e70006 0x1c64460871b0d4e)) (q (w 0x2b8c08380088a0f 0x159408380068acb 0x3f628580fc820f 0x15962f1887d152d) (w 0x25d22b4cbaf0fc9 0x2aec53d456b89b2 0x15ee14d8a348aeb 0x11bc28180850935)))) (q (q (q (w 0xeee03083ba810b 0x126e4818705152d 0x1fd2281c5b115dd 0x232c0c145818c32) (w 0xf2443c4183813e 0x14144df45a38aa2 0x40d345058b66 0x27dc09041a780ca)) (q (w 0x16ce2b088f28b5f 0x75a18bc567062d 0x276c01e83e502d6 0x15416f825e83af) (w 0xf4589819484bf 0x2dec1e984cf1472 0x2ed20cac53b0c22 0x14e40ca414b8296))) (q (q (w 0xf960368bde832b 0x16ee3f685a70fdd 0x16022decbb5048d 0xdc28e45c193aa) (w 0x20bc3d645c38076 0x171e5af82d48b8b 0x97e23f825f00b5 0x121c038883706dd)) (q (w 0x12bc45a45cb8916 0x175e02986a08b9b 0xfd425e45e98fea 0x13542a9843d0baa) (w 0x1fb43b580cb026e 0x1fcc56481890fca 0x1cfc44686a70e16 0x17a450b86050e76))))) (q (q (q (q (w 0x1fd402987bf0fb2 0x1aa1fac62507b2 0x8e434d87e911e2 0x1e8430380870e7a) (w 0x8e63e3875908b6 0x18f43df82e50221 0x1eb40bc81050e86 0x1fd411c851100fa)) (q (w 0x1d4418e87988473 0x1f6439e86df0d42 0x17343fa823902be 0xfd410386250ac6) (w 0x81c29989d4840f 0x28a103c3f50fea 0x2f72051c0d501b2 0x99206ac4e1018e))) (q (q (w 0x3ea11cc703179a 0x19243368631072a 0x31c429431d8c66 0x116e26c820287eb) (w 0x27aa1cbc3970d79 0x8ec11e82810256 0x2f425c860a8503 0x1ad401785b510f6)) (q (w 0xcbc24289b50142 0x4ac0a188e701a2 0x11ee23d86bc890b 0x12144a4828300ca) (w 0x19e434586630cd2 0x10c32686490c8a 0x70434882eb0502 0x20b42148bb10452)))) (q (q (q (w 0x1a8c19788b901a2 0x18943df888d11ce 0x2ba140c7f50383 0x114c2c340af8382) (w 0x1fac23f87e288a7 0x70444682eb0c32 0x186414040af815e 0x11d40958a928503)) (q (w 0xd843ec44758976 0x121614087f086c3 0x12e6114846f0d79 0x11e426f84bb0d79) (w 0x17e417482290852 0x16fc43381c905d6 0x18745758691090a 0x7bc05044bd911a))) (q (q (w 0xbac11482c91526 0x1a8c31784bd0593 0x219c0e4864d0d16 0x16fc1748aeb0852) (w 0x18742fc8691090a 0x2ec225ec88d05d6 0xbe017832d0142 0x10c01784b90179)) (q (w 0x12f428c862f0592 0x18cc326866d0d16 0x219c11d82e90392 0x17e421484850b7e) (w 0x8a4002861d15d6 0x1a4444682eb0be2 0x11d435e402f8d46 0xbac2fc86a30452))))))) (q (q (q (q (q (q (w 0xa2c0d34043911a 0x1a2c0218949047a 0x18cc32686490cca 0x12dc23f84d9064a) (w 0x18bc35186910452 0x17e4575842905f2 0x10e44682eb0502 0x1994345847b034d)) (q (w 0xa2c06d86330c9a 0x1a441148949047a 0x10a417c862f0d46 0x223417585f915d6) (w 0x17e4114847a8143 0x3e205ec88d05d6 0x50c00080f98256 0xb2405e823b0512))) (q (q (w 0x193433486830cf2 0x1a441148ac707ce 0x10a417c862f0d46 0x223457582eb0bf2) (w 0x12407c40018142 0x1a2c35e81430592 0x18cc326866d0cf2 0xbe431786a30452)) (q (w 0x2bac17585f90852 0x4ac2bf4049911a 0x1240688a930592 0x43f1805d017b) (w 0x18bc2fc86a30142 0x223401782f905d6 0x11ec11e40018086 0x1a44114805d0092)))) (q (q (q (w 0x201c02182eb0bf2 0x401787df158e 0x2f2000c88d0502 0x17e417c862f0d46) (w 0x1214050888d05d6 0xbc144895c805f 0x10a417c8691090a 0x223417585f915d6)) (q (w 0x26aa017c00108f2 0x193434582c90976 0x17e4575842909b2 0x2234175862f05f2) (w 0x1fc2021c02f0d46 0x199434581a70516 0x252411e86330c9a 0x11e401784d90086))) (q (q (w 0x18bc17c84290002 0xbac1148aeb0bf2 0xa043518691111a 0xbe1f085b28003) (w 0x10e0168b231145 0x392024c2ab0cb5 0x2b2a02ec5d3037a 0xec424340a1874e)) (q (w 0x2bb40a68a5e817b 0x74c12940d180e6 0x1e0c23387ca81cb 0x57c03e810481f3) (w 0x4ae1b08bc4820b 0x1cec446828100d6 0x171c1b6406b820a 0x1e62082c0370072))))) (q (q (q (q (w 0x91a0afc75111da 0x69e14c8b55098e 0x1f8440482e70a19 0x8c45b741bd900a) (w 0x9f4033876a8393 0x2de41888a5e847b 0x138c298427d80e6 0x2894323428188ca)) (q (w 0xb265258b408513 0x178c38d88830a86 0xb540fc839085d3 0x15743b342eb8696) (w 0x157412a818487c3 0x1d843d4820b01d2 0x1c8431d82eb0722 0x1eb20c2c3270bc6))) (q (q (w 0x1c9c304818505fe 0x1fd42f1871910f6 0x2ebc3cc823d00ce 0x4944a3800f09fa) (w 0x143c289803d0962 0x6143044255855a 0x178c38c887b0e4e 0x180c4e18390830b)) (q (w 0x14cc3d84475864e 0x11d445281f50f5e 0x157431a86d308be 0x1ea41a084f30a86) (w 0x1c8438587b50ec2 0x78c2f1871910f6 0xb16162865688eb 0x1c640c28475045e)))) (q (q (q (w 0xab418982eb0bc6 0x2ebc03383d90fea 0x3c09284b10502 0x8f41568037128e) (w 0x49412a86230f32 0xb143fa400f8962 0x2fcc1444185845e 0x18d441486d308be)) (q (w 0xcfc27985430aba 0x1ed43db87610f52 0x1c6c4468883030a 0x1c6443d87210e16) (w 0x3bc1fa81858bc6 0x103c02342898626 0x134c01e85f50e22 0x2b9c5b982da808f))) (q (q (w 0x1f82162c24d0162 0xb1402a804711f2 0x1c6c4468883055a 0x118c29884d30bc6) (w 0xc4c3118289007a 0x8f43cc8baf0502 0x12c400783d900ce 0x1fd2007c12504aa)) (q (w 0x21ec00781850682 0x19c1ec85e30e32 0x188c5d78799047a 0x26cc53f87aa801f) (w 0xeb2023c8c11076 0x288c11782ef072e 0x135423f8189099a 0x1fac40487e30f6e)))))) (q (q (q (q (q (w 0x19441f34185911a 0x1c9c4b982e704ab 0x1ed2140c341045e 0x13cc14087ab00b6) (w 0x1f5a140c83b10f6 0x15414081cd14f6 0x614023807f0162 0x21ec38d888d1106)) (q (w 0x145405840478e32 0x230453f807f0fe6 0x1c6c44187d90fca 0x1fd4058c5e30e32) (w 0x3c092823d055a 0x616258831316f2 0x1f8c1b182c90405 0xba410141cd9012))) (q (q (w 0x25f406787d68503 0x4dc10185f50502 0x153405881cc819f 0x1c6c446888306e2) (w 0x732058c2bf0bc6 0xb241f040cf819e 0x33e2fc85f5019e 0x2c41f783bf037a)) (q (w 0x220c44686a7057e 0x10cc2f1871b008e 0xf642ee84d309de 0x19c156823706e2) (w 0x12c40928799047a 0x6142328419001e 0x220c06740b18c46 0x178c38d86a7111a)))) (q (q (q (w 0x2a144ee8506819f 0xd040fb855d0a0a 0x1fa43b98809166e 0x4de2f1871910f6) (w 0x33c19386090651 0xafc17f81370722 0x178c38c804710f6 0x9f4156823706e2)) (q (w 0x131427e85c3043e 0xac20c84650162 0x12c40078623030a 0x8f403383d9024a) (w 0x1c442fa400f8f32 0x2c60fc82c6808f 0x1792007c61d001d 0x2ce1e480b30982))) (q (q (w 0x256133809504c5 0x1efc3b580f10fe5 0x33e3c1879903fe 0x972078c4570a39) (w 0x1d9209bc08704f6 0x6163b4876d046a 0x21c42782b70f01 0x1bd438341bd8666)) (q (w 0x164c2c88644839b 0x80e2d88a1883f3 0x1c7210fc5a90ffd 0x21c04f423d9686) (w 0x97606e84de813f 0x66213dc1490091 0x22ea0ccc147043a 0x87601d829f13b6))))) (q (q (q (q (w 0x23d210fc5c1043d 0x1c2c37c85d303ce 0x7345cd41e78b5a 0x1cfc0fa81e903de) (w 0x234a0e6c5ad03ce 0x235a0f3c54f0b5a 0x106c32341ef8a9e 0x17dc2fa80dd037e)) (q (w 0x4b40bf816284fb 0x23d42f085d304a2 0x1ccc37b86390e16 0x263c2bb827d0e62) (w 0x195433d88290b5a 0x153c0e681e70202 0x4b446a86fe825b 0x4b62a781ef11fa))) (q (q (w 0x1bf429f8445131d 0x181439e873b0dee 0x153c09685ad0e12 0x58e2558490825b) (w 0x720bfc651092d 0x20da00ec153169e 0x22aa0a9c5fb1436 0x2db20e6c35b0a4a)) (q (w 0x16b424d41e78562 0xed41f6849e83df 0x302128c2b50aaa 0x14dc00e427d8d36) (w 0x1c004807a803b 0xb6c082807901c2 0xa06123824515ce 0x25fa144c5ad0aad)))) (q (q (q (w 0x7540cf42c5854a 0x24428b419d833a 0xa945e382668123 0x7564ef8a96833f) (w 0x168a0cdc0190335 0x38c08342c78b5a 0x1fe42d386fa8593 0x161a173c8050ffe)) (q (w 0x14cc00d42e98826 0x7dc414401b80a6 0x8d43f642eb8646 0xca630f87f285df) (w 0xd8e2e08919008d 0x165424b43978a66 0x4c439b86510baa 0x24ec19b83350aa6))) (q (q (w 0x1dac10a80cd0fda 0x1cac43d87330e16 0x81a066c7bf11ce 0x17c406742079142) (w 0x14041cb40cf89aa 0x11e403e87e509aa 0x1e0a1cbc6190fea 0x13541ec8397019a)) (q (w 0x12bc103807d0fca 0x18643fa85f108f2 0x13543158750819b 0x1b643c188490fca) (w 0x13540668bc50e62 0x12bc103807d0fca 0x18942f884790c32 0x1fd44e687be819b))))))))) (q (q (q (q (q (q (q (q (w 0x171442487510c32 0x12bc06686250f5a 0x12bc10387830c32 0x3362f884790c32) (w 0x13541dd863f0f21 0x1d2419989ec840f 0x1dda103c2070e9a 0x81c3bd8747037a)) (q (w 0x19ac05d41bd896e 0x197c44e82eb097e 0x1aa05dc50110f6 0x11e430c87f513aa) (w 0x6f43f2406b8f06 0x11e41be86190fea 0x29642eb8728837b 0x171405782b90e76))) (q (q (w 0x11e430c87f50f5a 0x1ac3c181bd0966 0x29643508b7e815f 0x33c39582b910f6) (w 0x2bc03e87e50256 0x18643fa81bd0966 0x1ae312806b08f2 0x1fd42b783970eb9)) (q (w 0x3340358a210c32 0x1f9417787ca815f 0x12cc057801b08b2 0x33423c86190fea) (w 0x239c374406b80d6 0x1840b686d90e62 0x1f943a8878309aa 0x1ac23c85f10036)))) (q (q (q (w 0x1ae35082248037 0x2be395887b152d 0x14041f4886d16fd 0x223412f40cf88d6) (w 0x2d2095c01b1106 0x91453c82d70326 0x1a1416f80b90502 0x11e444686a708fe)) (q (w 0x1cec03540b589aa 0x1fd42808191016a 0x6c15a85ef0c32 0x1ae3f284d50966) (w 0x22a020c04104b1 0x29ea045c71111c6 0x1eb416b80b5864e 0x5b436a8657045e))) (q (q (w 0xb7c123805500f2 0x1a5c39d879908fe 0x1f94235801b09aa 0x1fd42f8847900a6) (w 0x84c21e41918c32 0xc743df85510327 0x8c402f86250fda 0xeac23e822f0466)) (q (w 0x1b6432c865f02da 0x1f2c3a887310e56 0x135423587f5019a 0x1e6423c80530fca) (w 0x33a02fc6190be2 0x1fd402f8191055e 0x1f9400d80cd0c32 0xf8a02fc47900a6))))) (q (q (q (q (w 0x17c09586dd0d42 0x1fd402987cb0fca 0x17e06684790c32 0x275438880af1629) (w 0x18643fa805f0a66 0x1eb4312808a815f 0x2bc3f2807d0902 0x11e402f853313aa)) (q (w 0x17e06686190fea 0x1f41b086a106c5 0x11e43df8b0d0f5a 0x18643fa89d50c4a) (w 0x1ec5d0408b8e22 0x67a057c5370a6a 0x15bc124806b0316 0x14e4299807b00a6))) (q (q (w 0xad42f7808b0a76 0x6c02f84b30c4a 0x1f6400dc0cd08f2 0xc8c39b865080a7) (w 0x1ae517809680bf 0x19fa045c23706bd 0x120430c87f50d42 0x20b4395887b0116)) (q (w 0x11bc27d408b8e22 0x1aa04bc7f50fca 0x1294035c09709c2 0x113a04bc6190fea) (w 0x138442281b5032a 0x23ec2d68b10819b 0x1b7c37b84a100fe 0x1f9423783c90e7a)))) (q (q (q (w 0x3343f286a10786 0x1e6415385ef0a9a 0x1fd404587cb012e 0x25e02984a50c32) (w 0xccc04d893b0c0d 0x28ec25a87990ea2 0xbcc02984a5012e 0x239a04bc6190fea)) (q (w 0x122c23784d304ee 0x2e45bd804f0fca 0x28ac24a872a8137 0x2e62698b2311ce) (w 0x3c40d6858908a5 0xd64016813f007a 0x2c0c09083b5064e 0x2e42458487032a))) (q (q (w 0x17c427e809b07a6 0x1fd417984a5046e 0x33e29d85390c32 0xd6401e81270411) (w 0x122c6008b030242 0x22241e986a10172 0x26a078c2370be2 0x26e3fa8b7b0d42)) (q (w 0xe9c4b786c107b9 0x2e43a88185090e 0x1f9435083c91442 0x22242af87cb0ade) (w 0x14e429d809b01e2 0x25c32587ad0116 0x186402984a50fea 0x1824436896e81e3)))))) (q (q (q (q (q (w 0xf243f28121064e 0x2e43e580cd0916 0x26c07884fd019e 0x17c425282370a76) (w 0x25c32587ad0a72 0x14c04586190fea 0x22c03587988117 0x18643fa8053094a)) (q (w 0x4d2035c7bf0fda 0x49414d82ff0692 0x25e14989ca8117 0xdfa04dca8705b1) (w 0x173c281837901ea 0x3365f481ec8173 0x33e22585ab1051 0x121c24583b517d5))) (q (q (w 0x3d64b582e681e3 0x1c6444e85430ca5 0xe2c43b41278bc6 0x1c84385844b0882) (w 0x20b2095c7191182 0xb2416a41358e22 0x36606c82fc827f 0x952048c11f0121)) (q (w 0xc9c0fa416d8676 0x62e23986bc830b 0x6462e382c905b9 0xa6c44b807914d5) (w 0x7b605e8bb6837b 0x3c2103c30b034d 0x172c1db40bd817a 0xa425380710922)))) (q (q (q (w 0x19cc10a81428053 0xea406b862906fe 0x8ac11680e70dae 0x273c03186370bb2) (w 0x1c6c348802105e2 0xa142f087250c7a 0x3c607180068043 0x92c12382ab029d)) (q (w 0x8b4318420985fe 0x10602280408427 0x116519822d0315 0x2f20c5c5ab1431) (w 0x89c4d3422d89ea 0x10e2117c7f50f06 0x14c3f94249874e 0x1fc15b87f480a7))) (q (q (w 0x17c41944255864e 0x223430d405380a6 0x87a12cca970e76 0x1f942ee82590a66) (w 0x97e2998710843f 0x1fb43fa823501f1 0x7bc40c871081f3 0x22d42a680f90ed6)) (q (w 0x1f943c187bf0fda 0x189403584a50fea 0x97c10f40f980a6 0x3e422c83e50f7e) (w 0x1fd402984a50c4a 0x2a9c24740f98652 0x7623b801c83df 0x77a07cc61901f1))))) (q (q (q (q (w 0x17ba0efc02701c6 0x3e4252884506ba 0x23642f7421f80a6 0x187c029821f0952) (w 0x138451c421f81f2 0x8d44fb81b4846b 0x14c06a8357007a 0x87c14e80f90552)) (q (w 0xe7c2f6848c81ab 0x2a1c135813916f6 0xaa414e80d50b5e 0x187c029821f0546) (w 0x13b460541b581f2 0x3542d781b51456 0x87c14e82a30552 0x35607c80530c3e))) (q (q (w 0x3e406a84e10329 0x1ac3c140d580a6 0x10b4215848e80d7 0x3e62c282db134a) (w 0x26920cac84714c5 0x6d616d858710ca 0x6d40d682cd1519 0x1b8408680f9032a)) (q (w 0x14e406a853b1756 0xbfc5d58bc881f3 0x1fca07cc53901f2 0x14cc07c81b580d6) (w 0x8ba07cc61f0c4a 0x3543cc834f1792 0x1f9402782cf064e 0x3e429d853916f6)))) (q (q (q (w 0xe74216848e843f 0x92c0da422f8826 0x161c432802d03ba 0x65429982cf045e) (w 0x2dec027800d0212 0x3e416985390a76 0xfe2117c21f01aa 0x8d6245848f0952)) (q (w 0x87c117861904c1 0x984174422f81aa 0x8bc30a883709f2 0x3410f8195046a) (w 0x14e429d8b7b009e 0x35407c82d30212 0x14cc5a881b4801b 0x151c006802d02a2))) (q (q (w 0x3e600682351536 0x3e421b842d0b0d 0x13c16e40f9846a 0x3429d80f90a72) (w 0x14e402781ea81f3 0x6b4591853b0213 0x6b4591419581f2 0x18941dc41eb81f2)) (q (w 0x121c05e8aa90c3e 0xb5c0f584a5176e 0x3e40d68539032a 0x244a05ec00d0a76) (w 0x42407cc0bd001a 0x5440da41098a76 0x42430f8b230602 0x13c299858305aa))))))) (q (q (q (q (q (q (w 0x3429d80f90a72 0xca400d87d9017a 0x2f630c8420801b 0x14c252806d0915) (w 0x170405e891b09a6 0x1fd4006861f0fe6 0x1b44b840bd8c32 0x129438880bd0fca)) (q (w 0x14c006861f0fe6 0x13844ca8844817b 0x1efa07cc053001a 0x1f942e0862504b2) (w 0x186419487f501f2 0xca205ec00d017a 0x2f605e800d0e22 0x2f400680d51679))) (q (q (w 0x15342f782b30c02 0x20b41b88783094a 0x192207cc73b111a 0x135c1ff89a70392) (w 0x16dc3eb87dd0596 0x37417a80f900fa 0x2f400685f50bee 0x3543cc83330c02)) (q (w 0x3e639d888d0036 0x2f400686f30c0d 0x3437941098c02 0x2df20cac601017a) (w 0x2f4190878308ce 0x20b407c873d0dee 0xccc084873b111a 0x341b880d50f32)))) (q (q (q (w 0xbd411983fc835b 0x269c35782cb09b2 0x1f743ed85f50bee 0x6540d6807d0fae) (w 0x6c05e800d01f2 0x1cec446873d0dee 0x3543cc83330212 0x6c00687108037)) (q (w 0x73a006c5810652 0x34374401b8266 0x1ae0358328801b 0x1f630c800d1269) (w 0x1acc3a8827d0d71 0xca43fa87bf0ed6 0xa743cc82b50f5a 0x2f630c800d00fa))) (q (q (w 0x1fb41bc893b136d 0xb94197876b042a 0x1b9c3df800d0f5a 0xca430c87f5017a) (w 0x76c1288490817b 0x12642bd807301da 0x9d414687990ea2 0x1f405e87bf0ed6)) (q (w 0x129419485f1001a 0x1d7405b875080fb 0x15bc13a828d0f32 0x1fd4252826d0bde) (w 0x1f43b5800d0c32 0x113c42240b78f7e 0x129405ec97109c2 0x44203ec00d00fa))))) (q (q (q (q (w 0xcbc53d87430c7a 0x1fd403e87e505ca 0x343d683290c32 0x1d1a03ec7bf016e) (w 0x1cec34d81c110a2 0x2de3f28a7b0e7a 0x9b405b85330901 0x11dc3cc8179129a)) (q (w 0x1eb4035801d14b2 0x18643fa8329001a 0x1fb200ec07d094a 0x1cf436f87cb15a2) (w 0x119c3f2832f14f6 0x1f400e88810f7e 0x1eb430c87f5094a 0x7423380bd001a))) (q (q (w 0x14c03e84a5001a 0xf6c309400d8c4a 0xb5407882dc803b 0x9c083405396ea) (w 0x1f7a035c385036e 0x343ff83250de2 0x2de23283f280fb 0x295205ec00d0fe1)) (q (w 0x4e40bb854907b6 0x2206ac35b04d6 0xe14064853d03be 0x9ac06a816f02ce) (w 0x4fa064c35b000a 0x14a035c38500d6 0xd6c064806b0276 0x14d41af4053800a)))) (q (q (q (w 0x7f40d78b6b0fe6 0xec1ad81910c3a 0x1ae0068053000a 0x784090848b05c5) (w 0x2bd4136807f00d6 0x148428f84fd03fa 0x6441008a550c3a 0x14c002803b06b6)) (q (w 0xa6c08782e280d7 0x2bd4136807f00d6 0x148428f84fd03fa 0xd6c0c8820114aa) (w 0x1ae02980050076 0x73403e82491349 0x11bc57a829b021e 0x1d5a03ec0050fca))) (q (q (w 0x1b6419287df0c56 0x14d4398848b178e 0x1e2407a85f7098e 0x1ac402807d12d6) (w 0x18745cc859d082e 0x68c28f85230a42 0x80452a81af03fa 0x1401d835b0322)) (q (w 0x22035c00d00a6 0xb5416e853d01c6 0x9ac05381fd02ea 0x14029803700d6) (w 0xd43e2400586b6 0xd60068b4d0f3e 0x15b2029c00d1019 0x343ab406b801a)))))) (q (q (q (q (q (w 0x29e006878880fb 0x1ffa064c00d0f3d 0x343e240d5801a 0x3c6006862681c7) (w 0xc1207ac00d171d 0x341ea40f9801a 0x42600683c0820f 0x2582006c00d011d)) (q (w 0x5bc18b819d0442 0x43e26887e4811f 0x23e00c8567011d 0x86a088cbbb0179) (w 0xaac08d41218946 0x48e2a981228237 0xba082c34d0209 0xa4c470402f8ac2))) (q (q (w 0x25e2b080968267 0x2f2021c4a30085 0x63c05e41398ae2 0x4fe14f81d68277) (w 0xc2006c0530019 0x102c3f2403189aa 0x5de20887e482eb 0x1f920c7c4050fc9)) (q (w 0x13843f24191881e 0x67627187e4832b 0x1f920d1c4e50fc9 0x143c3f241ad89ce) (w 0x6d628987e4835f 0x1f920dbc4090fc9 0x31c3f241c189d6 0x30e06187e4818f)))) (q (q (q (w 0x1f920e6c4e90fc9 0x2dec3f241cf881a 0x77e26587e483af 0x1f920f5c4c90fc9) (w 0x12dc00441fd899e 0x1e25b80068013 0x902096c58b0259 0x156c01042018056)) (q (w 0x174c21185d48043 0x1eb400087588437 0x33c02e421f8516 0x2f1c43080ae80bb) (w 0x88629b85350536 0x77a117c4ab1145 0x8d64e3894b12aa 0x9060f58be103f9))) (q (q (w 0x91c125829915cd 0xc2c552889700f2 0xb6c53c801a8493 0x24003807a84a3) (w 0x97e03c825084b3 0x1eb2130ca7d1501 0x13f40ef426b85c2 0x9de1d08a0e84eb)) (q (w 0x14c213ec1a315c9 0x6b40164281835e 0x1cf41304285833a 0x75c0ef42618e62) (w 0x134c52781a2851b 0xa7e0d181ea853b 0x7aa151c0c303f9 0xaa60c882a7835e))))) (q (q (q (q (w 0xd0441442af850a 0x7aa159c87b09e6 0x16d44f442b589fa 0x18144d68606856f) (w 0x58405242b9867e 0x29635785410a7e 0x58629c81d705b5 0xb2629d85390b79)) (q (w 0x7aa165c6a51769 0x287424742cd8322 0x7044f980e1059f 0x122c07585fe81c3) (w 0x7062d0802d09ea 0x7aa020c04100c9 0x122c24785210856 0x77c2158b6080cb))) (q (q (w 0xb4e03289f703fa 0x25208cc1191539 0x7ec1b5417382e6 0x2b7c1338197021a) (w 0x59c04a410d82ce 0x1efc1488750812b 0x65e16180bd02cf 0x53a0b1c3b502c5)) (q (w 0x14e448a41fb8a6e 0xb660a489908523 0x1fd216ec07302c5 0xccc0fa42e394f6) (w 0xba6280807685cf 0xbbe3ce81c90ddd 0x105432a839303ea 0xdb40be803b03c6)))) (q (q (q (w 0x78e03b85090a16 0x7d429482ef0ca9 0x1d7c01c84150726 0x10bc24781e302f2) (w 0x7ac0ef8a1d10be 0x142428584fd05d2 0x1c6443d883b00ee 0xb0c3fa81090bce)) (q (w 0x2f40cb85ff08aa 0x73c15341e38f7e 0x7ac2908252839f 0x73c2e386bf03a6) (w 0x17fc22a800b13ea 0x14dc193898a854f 0x2ed40f5885f154a 0xa9c54c848f16c2))) (q (q (w 0x2bc2153c5ff08aa 0xe940f581fd0216 0x2b3401c84148217 0x9045da81df085e) (w 0x42c54c848f16c2 0x1c6443d8455054e 0x65c2ff81090bce 0x25dc0824039817a)) (q (w 0x2c4fa8009006e 0x14dc1c38a968217 0x42c54c848f176a 0x2f4a085c5ff08aa) (w 0x42c153ca7b150a 0x4242f3871910f6 0x78c01c80bd032e 0xa9c3fa40398fea)))))))) (q (q (q (q (q (q (w 0x179c085c71910f6 0x29ea177c10903c7 0x185c01c42f19342 0x27cc03a81ee8073) (w 0xe627880390bfe 0x1fd42f3887d0c19 0x14dc0f5805309fa 0xdb4003803b082a)) (q (w 0xac0d583a3020a 0xba43fa400b8016 0x7be2a5871910f6 0x7b403a800b0085) (w 0x2f427880390946 0x118c140400b832e 0x4142e38103000e 0x2c02181ab0746))) (q (q (w 0x13c425181ed00ea 0x8d4243400b8072 0x140413441038482 0x2c08187f508de) (w 0x8d601c84f10946 0x8d416c810703c5 0x128c0f6800b0206 0xe405e819709e2)) (q (w 0xe8c08280068017 0x16842ff40078356 0x7b42488b49076a 0x77a0d5c4f10946) (w 0x6aa0f1c1fd138e 0x6aa005c0390016 0x2e005803900e6 0x1dac2dd81310fd9)))) (q (q (q (w 0x185c00541318f7e 0xe4251820c8017 0x13c400589f300ea 0xe627c80648017) (w 0x122a032c8f10f6d 0x90401c40758206 0x28c427c830b02ea 0x1d6c03287a28207)) (q (w 0x14dc11140658f92 0x40c12081b7176a 0x28c427c830b0072 0xf1427f868c8357) (w 0x1c6446085050faa 0x45c08c42238bce 0x46653d875a822f 0x45e1bc811706f5))) (q (q (w 0x88c08b8a7b0f91 0x21ec31e81ab0232 0x65c2f387190e4a 0x42420c82df017a) (w 0x1eb208cc00b1462 0x14dc2f587f5065e 0x40c12081b7176a 0x28c427c830b0072)) (q (w 0x20c12140398016 0xcbc41486c714fe 0x23043fa8337066a 0x1d2c200875a8207) (w 0x1c6411181028357 0x6ac2f3871b0d4e 0x4242f3871910f6 0xe417785730f7e))))) (q (q (q (q (w 0x4642f387210df2 0xc2c05e81970212 0x10c0058a310832 0x2e005831b0632) (w 0xe6083804b00a5 0x2e16186170015 0x304a081c25b1725 0x1e7440180871452)) (q (w 0x40a08cc7870eaa 0xb4c2d081d302fa 0x27dc0ef41038212 0x13c408185fe82fb) (w 0xb4c42541038016 0x7d408c419789e2 0x40c0cb817900ca 0x2e4c38c887b1076))) (q (q (w 0x2d82081c00b0212 0x123a08cc1df03c6 0x2d840ef41ab83c6 0xa8c0618a1d036f) (w 0x77c07081ea8447 0x88c032872909fa 0x20ec43d84f113e6 0x2c08885e30e32)) (q (w 0x27dc16741038206 0x13f40ef823583d6 0x40c0cb80650e52 0x1c6441d887b09e2) (w 0x19600581110bc6 0x21ec03285750fe9 0x2c08885e30e32 0x27dc0f14065817a)))) (q (q (q (w 0x40e2788487041a 0x194251800b03de 0x6cc013822c83c7 0x2bcc116402793e6) (w 0x27dc01380eb061a 0x13c406f848b004f 0x20ec0f180650946 0x37e005854b0e32)) (q (w 0x212c0e08a2d0bfd 0x9c135823a83c7 0x7d406a820d00aa 0x1a6434d86910e7a) (w 0x1f425184f10b92 0x3e43fa80a7044e 0x44406f80e30192 0x1da032c0650016))) (q (q (w 0x121c50e81eb09fa 0x19425384f105d2 0x178438c887b0fea 0x1de00581110212) (w 0x172c29d8c010579 0x7aa064c4a709e2 0x13f453d80d5943e 0x13c406481790e52)) (q (w 0x21ec03b8065094e 0x2c08885e10e32 0x28bc0a040c98212 0x13c401489f305be) (w 0x19840204029894e 0x23ac0a080d300b2 0x5e43db857905c2 0x1f243d182270052)))))) (q (q (q (q (q (w 0x20ec31e80c90f1a 0x4242f087190e4a 0x264005811108f2 0x2aa2014c07700ca) (w 0xa405e404192b6 0x10602089f28053 0x14dc4a582b50c19 0x1c38c803b10f6)) (q (w 0x74c60085e306da 0x212c0e083b10bfe 0xaf4117848700e2 0x194253811109e2) (w 0xa9a01dc00b0052 0x13c401d8075110a 0x194253800b0222 0x16600587828077))) (q (q (w 0x1de11781530bb5 0x1534029819b020d 0x300416f89510282 0xb41d889f303b6) (w 0x8bc243805500e2 0x129c278800b057a 0xec02c8077129a 0x129c005811109e2)) (q (w 0x2f43fa802900ca 0x240e740298c2e 0x171c08289f7164a 0xee01681d305b6) (w 0x123c4fb8af3078d 0x17f401d802b086a 0xda401484f10016 0x1fd40d28a968077)))) (q (q (q (w 0xec2ff819700b3 0x177c38c887b09e2 0x46201dc1090016 0x13c40058521046a) (w 0x42408585de80cb 0xee01d80650193 0x21ec01d80590205 0x42400585df0e32)) (q (w 0x65c11189f28077 0x7543c6405989e2 0xb5c19382e280cb 0x4242ef871910f6) (w 0xfe449b82d481a7 0x14b42908bc281bf 0x37c129857d0362 0x2c9450e839b0fea))) (q (q (w 0x34c4fb80bf091e 0x166c41b884d0b32 0x177c38c887b09e2 0xec00580590212) (w 0xf41ac8112817f 0x19741e98893080e 0xc3c42589f70906 0x169409d40d38bfe)) (q (w 0x1b8206fc2d107f2 0x1c8437c80df0926 0x4242ef87191182 0xc3c247836f0a76) (w 0x13c405f85ff0fea 0x2c01d80590a66 0x14b429080d281bf 0x90a069c4f10a5e))))) (q (q (q (w 0x7dc15b80f98d8e 0x21ec2808a97113a 0x9b411d85d91182 0xc9c2b980ef04ca) (w 0x275c07c82ea81df 0x10ec27e860503ee 0x3bc58c803d0a62 0xfc06984870862)) (q (w 0x2b6432e8af307a6 0x29ec06f805513ee 0x212c18784190fea 0x19405f85ff05be) (w 0x1a4401484f10a66 0x230443d871b0d4e 0x15cc08485df0e32 0x2c01d8059057e))) (q (q (w 0x7ac290848a807f 0x3840db40598482 0x1962788059143a 0x2aa42478b6102f9) (w 0x13c4005806512b6 0x1c6443d82f080cb 0xec03281090bbe 0x171a01dc7f5007e)) (q (w 0x2eb201fc5ff01ca 0x212c1d98c0102e2 0x6bc01e8357007e 0xaf406a81fd036a) (w 0x129c2438029143a 0x32c4f10076 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,229256563482677),(2,1148556459149582519),(3,76773726363568916399358043),(4,878288799226093659),(5,139102516674741),(6,126458064846870),(7,7416460412427028340857),(13,128654538793125),(14,140203706007726),(16,4464494911942574907421),(18,224855228514332),(19,42041602277713729762177338558255399061),(20,139102516674742),(23,4464472393944639283225),(24,31608652914097814383393942218866687913352927346709),(26,105565331324985),(28,1148528418180472937),(29,76776124557406934305800313),(31,5131994388631011684589875775332507),(32,5132031528040636409736637785211036),(33,117111478648988),(34,126034317043888989319479326),(35,208922913775708),(36,869297544567791780),(37,9408879919618994905257),(38,64079857656638373778096279),(39,106663500800149),(40,4612231010612853350455),(41,1884265),(44,990909029567381594),(45,1531292598890307604),(46,65140062562023934328677056816179650590),(47,117582129842008784969932846),(50,628950012374277605835464974426),(51,905329640121639065),(52,1058463023440797845),(53,15638249640),(54,127007888679061),(58,8634067137175643177050),(59,626468692387845065626164355225),(60,116558635663509),(61,873797844385079445),(62,10201530392),(66,188022595510297),(68,1925222),(69,7121285486199667228825),(70,1720514711337255094),(71,69822882538654761886228633),(72,65289410719602951413031065),(73,873798943896756375),(74,828762948092846232),(75,89464975092337560468635673),(77,7010609527555322216599),(79,4464440858849830969364),(80,887275654025543765),(81,10330451431642890444808),(82,886398317425758357359148908562),(83,12080578612),(87,1040432681140420761),(88,11879669928),(89,475419754434590336815307612201),(90,210019539738715),(91,8560212598639050653832),(92,970641708960975439207005126712),(93,68623971376224419017267878135045783570),(94,120),(96,11437553315291949621273),(97,102814874558554),(98,855784546662342809),(99,102815008776282),(100,76775423522580939737604187),(101,12886278193),(102,864783497633407033),(103,14463787645890925838366),(104,117110136447129),(108,22971952030670855738851349),(113,12885884992),(115,4464580486933705687060),(116,544987237663047702),(118,9298154414233064259749),(120,17047716032),(121,7084387462562756526136),(122,1144016572014461048),(123,25234571385),(125,7018411948854286449054533474811925),(126,1720563082667376671),(127,959378883769442473),(129,76473192139746420951547994),(131,1376361),(132,1638505),(134,5152207464524449711859196377718920),(135,122059347935322),(136,12215287865),(138,864791195288543289),(139,792305202000323728472864653337),(141,7527140876318724554900),(142,14094609578830063738908),(144,959379434062266504),(145,13208332670973266812969),(147,21104030033893178147398022843131478044),(148,11363464596172608692259),(149,113945723097190577291780152),(150,572025880273838183),(151,9298113881829974696000),(152,13577857607019758157932),(153,84629271813875194875027476),(154,1711496509650378805),(155,11437260579116140511257),(156,864793395251355752),(159,510089633608660625748821000328),(165,64382827039865519914524821),(168,855786745685713044),(171,7708226811039465629076611249217577),(174,1612345848115879971),(175,1540331138320056390),(176,8670816494189181943898),(177,8117526771866264608916),(178,116556621914203),(179,105563317805113),(182,945901042652929911204654571550),(185,1040432681274597528),(186,129206375243866),(187,129206240960602),(191,2988723862498156331038),(193,455617247277708161600534552596),(194,210019539738731),(195,2988723862498156314652),(196,208915598581837),(197,13577290085840837943343),(198,1711473424000327788),(199,113813212455002),(200,129206509461594),(201,4686036001857164812333),(202,14832803930),(204,70124818809618394554613923),(206,14832738394),(207,7158160952250988773529),(208,2089050),(209,16980353114),(210,17047568495),(211,1040434880298000553),(212,1032282),(213,8634067135522416001114),(214,14832345178),(215,14966972506),(217,1058449279075770522),(218,14966579290),(220,1053911040402358328),(221,12175328522440708546626),(222,626461739957447017302272155812),(224,9335106462371389472940),(226,126941897095516477280682037),(228,218257487749171),(230,121510330736730),(232,1040435979809530006),(235,873801142919979098),(239,122060555894874),(240,855784546259771547),(241,626468390156390161969072005274),(242,869297544567824553),(243,6936791018366443921556),(244,210015244132399),(245,122060556288090),(246,8117540287063193460898),(248,11806208975238779568175),(250,210015244607550),(252,1747465382212231196),(253,127005137109157),(255,12215287859),(256,1139531664151912596),(257,13577290084191503392815),(258,69827109380190),(259,9335092935627575304361),(260,7121285485099551572116),(262,139102718173332),(265,1787965339506991138),(267,22971951976621062603735068),(268,13577668421745044717672),(269,1657385142991822896),(270,7121289989798891954336),(271,126039814691591342772396085),(272,127005875413145),(274,1720480622986649694),(284,8523323608043005337753),(286,69519433296866425078251576),(288,990902981179383898),(292,76472380365899293970047128),(295,13909390027611965939753),(296,1053945679448416410),(298,139650795757659),(299,905329639316201622),(300,54709723211336026663592027),(302,3431499767861029085228),(303,70729982713722604927254677),(304,69787045954245099477025600059384274988),(311,14094456486682390388790),(312,14094366416893698367582),(314,120956614598746),(315,128656552321223),(317,869297544567791779),(318,1139540460647653466),(319,100065759666233),(322,14832468058),(323,210015244238895),(324,1612358492499664937),(326,8191345267310241005658),(328,1058463023038374052),(334,1531362976358637588),(335,139103120736346),(336,7121298999747462693017),(339,14094366420192501686363),(340,129207381909594),(343,129206509207642),(345,15238776085762711937070),(347,215512802779166),(348,14463967798672314998839),(349,126457259958377),(350,139102516355220),(354,65289410674559257953902740),(355,69827109380169),(356,1058463023038398645),(357,64382458077957500022628501),(358,1058467972988395610),(366,8117526771866264838297),(371,1720444883825074231),(372,14094366420192233250907),(373,118488824206714809048744001),(380,208915598319661),(382,22971952030670855738851356),(385,112163139592379),(387,309508586679025420711510655004),(393,112163139592373),(394,563016480049340469),(399,14094348405793992204382),(401,1720444882751332383),(408,8523323609692205654185),(413,210015244214319),(415,210015244181551),(418,4095641090313740042270),(419,206720401080441),(424,1697996713200402614),(434,105564391546937),(435,869298094457921684),(436,15906717853),(443,139104060317884),(448,7121267470700773654676),(449,106115557154982),(451,128658296529007),(452,1144042958414012440),(454,4612231011162609066013),(455,118761551470749),(469,12544348966810664149065),(478,105565331071033),(481,210015244574811),(487,1148540512808378537),(489,1058448729051619482),(491,869297544702009494),(501,846777347407585433),(526,55617340003330373889319048),(527,186922681638989),(543,16980353196),(545,13577299093040092684333),(547,210022425419838),(548,207273646334012),(550,1040437629546848425),(552,227064855650366),(554,1139539363350618269),(557,37783396443447392473645085),(566,69825901248591),(568,1612355194434936870),(575,1711436583985127484),(580,1040448624528916661),(588,959367338091905177),(590,188021991923734),(598,14094924830806664601679),(609,57491017589530227767376192838092308498),(610,8191345275007762178201),(611,15503384725),(633,227057674657871),(642,4686017987457850138680),(653,89464347867006408832876569),(660,210015244263471),(661,210015244263455),(675,918840439607877802),(677,1693459025222631545),(684,25636626511),(690,572023680512254008),(692,117110136315994),(693,1711436583984865309),(701,959370087005331609),(718,16913375466),(719,855785096552431639),(732,13208350699117684908079),(735,105561236906037),(741,626468692387845065625761702041),(784,563016480854868028),(793,220457182003228),(796,3449209),(797,3481897),(798,3547457),(801,3252489),(802,213310356422684),(803,216059135492124),(804,217708402933788),(806,222656205258780),(808,213860246470686),(809,2878034374362090684444),(810,217708537167902),(813,869297544769216676),(819,3514649),(826,3219749),(827,3252517),(840,3416373),(842,1697926886896394299),(851,3416411),(859,572023680109625406),(861,105565196853305),(865,3481929),(867,3219787),(875,4464526443738177142804),(879,3449175),(886,828761848514101396),(892,3481959),(894,3416427),(901,3481969),(903,208922913775676),(904,15704498285),(910,4612231013362907709496),(918,207266331328572),(924,13208688504274579947623),(1029,112161730027669),(1033,7084396501100978446393),(1039,206716307038264),(1041,544992735019860018),(1042,37782326334113491792052244),(1044,215509513912350),(1046,1711436585125814325),(1053,3383607),(1054,3088695),(1059,140203773485214),(1061,139101912670395),(1077,188023401308239),(1080,869299193969549462),(1081,10330460438842279403528),(1082,120960574726297),(1084,544996035031523398),(1085,3383679),(1087,207266465562686),(1089,3416405),(1090,25703686200),(1091,27918278712),(1093,1148524020402397338),(1094,3416445),(1099,1139515171880214682),(1102,227057674633295),(1103,210015244378174),(1106,572023680042254392),(1110,869297544769233046),(1120,3383639),(1131,25703686248),(1148,186923151433748),(1150,210015244607582),(1152,186923151433796),(1153,13577299093589848498217),(1155,732891939128577147048787517448),(1158,206716306726937),(1159,842274297670394025),(1168,1540282755714572313),(1172,1540287703114391574),(1175,1720444884026400827),(1177,4464580490782197825604),(1181,17046560871),(1195,8633941019887496151101),(1203,1058450378654703779),(1207,188025011920966),(1212,1058450378654703789),(1213,122608164495519),(1216,563016481123303480),(1217,563016481123041336),(1227,89464975092337560468619289),(1228,819747501359702073),(1230,959372835851509917),(1232,105565599555647),(1234,112162871140533),(1238,1765463286167887918),(1239,1765463285496799278),(1240,13577375652582879780905),(1247,4686017990757257560120),(1248,109962438058089),(1255,93090424349583742737989661),(1258,15704514671),(1261,113262651236535),(1265,963211045193030827897044484118),(1266,96718677547953526690521113),(1271,13577348634283650588713),(1273,1139539913106489500),(1274,8744810636617775857818),(1275,98966449619093),(1276,1892458),(1278,10330856755609085313032),(1281,1711473424000327772),(1282,13577299093040092782665),(1284,127007888449685),(1286,92367097372725),(1288,959372836052836505),(1294,13624737989),(1297,208915598368813),(1299,1711436584052023325),(1305,3800349060048760324114),(1312,732891939128536614101915607076),(1317,186922681475101),(1320,869299194237984938),(1321,25300713522),(1328,1148547110146531482),(1333,1139513522209980564),(1340,103366643802266),(1341,210015244476478),(1342,7707630123939681408462028938928172),(1343,188025011920918),(1345,210015244574799),(1346,210015244607579),(1348,1040437629345521833),(1349,1720444884026400799),(1354,66527433474098),(1355,210015244632155),(1362,1139515171880214698),(1369,96716463925156082222358553),(1370,25233924169),(1374,1711436585125814331),(1375,563016478237327405),(1379,1711436583582212125),(1380,1711436583582310429),(1385,7859141737248246145160),(1386,13909408017268712341533),(1387,94569275646117),(1392,959370086870974617),(1394,1139540462862295221),(1395,11476992165),(1396,89464347849000257130405926),(1402,1148520721666203814),(1405,59485062437012990036642639330333130770),(1413,70126220762172394527023240),(1418,1711436585126027349),(1422,107212988154007),(1423,1612349146718330947),(1425,14832804012),(1426,990909029701664916),(1440,32946032777861764011687964),(1443,1697917539906838602),(1448,1139539911093215405),(1449,1148547112495603902),(1450,1040432131384615062),(1451,101167217672253),(1453,1040435979809628329),(1454,1040437629076971670),(1459,1693479915003781176),(1468,959372836119945369),(1470,13208922725546103660648),(1474,869298094457921700),(1477,1878139598783643834),(1480,846776247090618516),(1481,13872816334623797616744),(1482,13209012799739688190056),(1484,16913350765),(1485,13577366648683972329520),(1489,105565196886077),(1491,9371999958214516875368),(1498,959373385405841557),(1506,1711473423597674588),(1507,873798943896707223),(1523,1860126296564482158),(1529,1711554783766814749),(1536,959373384130699413),(1537,113262651236539),(1538,842274297536159913),(1540,954852741670437013)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2fe1c388d7152d 0x1a2069c1090fea 0x19450480d30b96 0x13c401d84a7057a) (w 0x90402080c880cb 0x121c0388a1d00ca 0x129c278800b057a 0x78a01dc0bd0076)) (q (w 0x121c1da802713ee 0xfdc20e806a804f 0x14c413b80ab0152 0x76423181af03d6) (w 0x70401f800703ba 0x1c46008a0903c6 0x212c2ff802700ee 0x121c1d883b5041a))) (q (q (w 0x1782013c4f10946 0xc7c39e86390d76 0x14cc27e8053007f 0x27dc278810303be) (w 0x178a020c20d0016 0xa9c39e86390d76 0x14c280803e80cb 0x2c02080650a66)) (q (w 0x14c2df85e0807f 0x1cf431c87831412 0x1fd401f8075054e 0x834014800b004e) (w 0x14ec01d84f10946 0x8343fa803f1802 0x13c425184870762 0x2c014803b004e)))) (q (q (q (w 0x29ec13a8608807f 0xa0c11d868f10f6 0x29c02a807d13ee 0x10c0a3810c8083) (w 0x1c46008019054a 0x8a4170832f0082 0x3d407187f5014e 0xec4013803f0f5a)) (q (w 0x128c005820d090e 0x2e27880290076 0x2a013c2a5011d 0xe64261400b8c2e) (w 0xcac0f840038006 0xee11582128053 0xfe02b80810139 0x1fbc3fa82e70f31))) (q (q (w 0x1c6443d80418f7e 0x19608485df00af 0x1a6604807913e9 0x29ac100829903f5) (w 0xc2c2ff8069048e 0x2c032822108aa 0x1ae54287dc80cb 0xa7402a80b502a1)) (q (w 0x10fc0d187f500d6 0x1c64441887b00ca 0x42400585df0e36 0x84221865280cb) (w 0x281429584f30a52 0x1fbc3e587d9034a 0x21ec390870b0f7e 0x177c3c187f50e32))))) (q (q (q (q (w 0x2e52010c0bd0212 0x1c8437c802100ca 0x2c08480bd0bbe 0x19600587d88043) (w 0x17fc21f84f7000d 0x21ec4d081f4800f 0x2f407b87f50e32 0x6ca010c7ef0042)) (q (w 0x212c016828d0186 0x68c14f817502ee 0x1c62d6808880d7 0x61c2ea40758042) (w 0x1f2c43f8ab480ef 0x6d401e407580ea 0x206163808880fb 0x75c0da83d30079))) (q (q (w 0x2d4429c806b055e 0x14ec0408793152e 0x27ca040c71910f6 0x276185824907d6) (w 0x3dc03880810f59 0x1d4199832f064e 0x2f43fa87bf0042 0xf441d780b68043)) (q (w 0x9440ee807b1016 0x2e4400c82451616 0x75a038c5670562 0x9440a482e90a6a) (w 0x1a438c8a6b10f6 0x2c10380710a96 0x1c62034c3690616 0x1a408385df08a2)))) (q (q (q (w 0x6f43cc40718042 0xccc5528ae7048a 0x840348071064e 0x1fd43df800b0616) (w 0x11ac36b4069817a 0x29ac3ec881300aa 0xc2c005814d040e 0x41c28086b680e3)) (q (w 0xfc405087d880eb 0x13c12283d1015a 0x225c0a88ae700f2 0x41c03a8327154a) (w 0x1fd4185800b00e2 0x10fc2938007017a 0x2b9413e837709a6 0x1e185802100d2))) (q (q (w 0x227c20f820f02fd 0x21ec2e885d31516 0x1c8438c88830e16 0x14c3ec85df0e36) (w 0x4ac0bf404f870e 0x1c2c2e885d306ea 0x1f642ef84690e42 0x2a940e9802d0832)) (q (w 0x13c1938337066a 0xe1c1b4858900a6 0x8400587bf07b2 0x2fa027c7f5000e) (w 0x13c13e87f500a6 0x27f2003c0bd000e 0x1d440e8801700c2 0x5e1ec817b004e)))))) (q (q (q (q (q (w 0x190c00b81070431 0x7d42948655064e 0x13cc3338a8b0082 0x1c64391870b10f6) (w 0x1e0c35d85e30e42 0x1efc3f787d9034a 0x4a200bc0bd0fea 0x150435d804506e6)) (q (w 0x62c54581f510f2 0x1efc3f787ed0f06 0x1c2c37c887b0ba6 0x1c6c39087190d22) (w 0x1fd41c380530bbe 0x50a00bc017017a 0x8fc115845f13de 0x273c03186750d9e))) (q (q (w 0x194c41486511496 0x163454584f30a52 0x220c3f781a50b1e 0x1c84385871b0d22) (w 0x2f42f1871910f6 0x1aec3ec87bf07b2 0x8400b80bd0f06 0x1e3fa80070016)) (q (w 0x1fbc4d088d703e9 0x1d440138798802f 0x178c486804584f2 0x1eb4497873d0c72) (w 0x5c08387bf034a 0x13e05e80070042 0x13c05e8053002d 0xf2003c7f5000e)))) (q (q (q (w 0x1ac53c897b035e 0x9f44f9859b0186 0x1a00bc30b0346 0x272027c5ad0112) (w 0xccc5a8826f087e 0x5e00b8607064e 0x41c13c82070f31 0x18e42ef85e300a6)) (q (w 0x1c00580170e7a 0xec54a400b809e 0x11a427985290caa 0x2c7c38c887b1516) (w 0x5e2f187210df2 0x18621384291201 0x14cc02980170fd9 0x19400587830d76))) (q (q (w 0x2e3df8007009e 0x2f200bc21b00ed 0x24ec044400b8016 0x1140834007800e) (w 0x177c48685e300a6 0x2684303873d0c72 0x2c01080070f7e 0x61a003c7f5017a)) (q (w 0x6d40ef400b883e 0x15c2f14021818e 0x13e0d28564808b 0x19607b80390bbd) (w 0x1e3118617000d 0x1fd438c85a917cd 0xd442f140698bce 0x21ec280827080d7))))) (q (q (q (q (w 0x1c63fa83470e32 0xf203ac1f3012d 0x1de16681df018e 0x1ee3f685ad0e71) (w 0x1fd2040c9db0471 0x1c3f940898c3a 0x1efc09a87f2812f 0x5dc146409d800e)) (q (w 0x3f409340a183d6 0x178c38c88c110f6 0x13740318824814f 0x1cec303406385f6) (w 0xc9c3ad821f0712 0x14dc29a844d033e 0xa2c544816f0a66 0x2a60038111141a))) (q (q (w 0x13cc00589b1014d 0x1c6c441871908d2 0x2e2f187210e16 0x1eb4544876b020e) (w 0x22340008ac705f2 0x1fcc1ec85e30e36 0x191c15940ab800e 0x21ec17c8189067e)) (q (w 0x1fcc38d8719111a 0x7fc03185e3000e 0x1fcc3fa80ab0f32 0x18e00387830152) (w 0xadc0f48b9b13f1 0x1c2c23480fd014e 0x1c64460887b0e42 0x223417c81890c8e)))) (q (q (q (w 0x1f2c1c68ab50e36 0x1e0c00387f30212 0x2832055c7f500c6 0x1eb405581111512) (w 0x1f2c55a871b0002 0x1c3c180630fe6 0xb4075821c80c7 0x118c232803d027e)) (q (w 0x39c1df83a707e2 0x1fc02a8469001a 0x24412b8019058a 0xa2c3a884b1024a) (w 0x14c3c18111141a 0x7a400b409180c6 0xacc1a140338066 0x181408086ad0066))) (q (q (w 0x62449d88a50c8e 0x21ec0008ac705f2 0x1fd43f6888d0e16 0x1c6c39087190fe6) (w 0xdc41ec80910bc2 0x1c03180530f06 0x7cc1e485448067 0x9cc01f40918c0e)) (q (w 0x2941ef81230026 0xd0c4d789ad0ca6 0x1ac4338811d0122 0x18cc32381010c86) (w 0x62430386490c9a 0x1be443d866705f2 0x1c8c44680010d86 0xe3438d87210e32))))))) (q (q (q (q (q (q (w 0x1fb455a893b040a 0xcc3f987cb0fea 0xdc43c1806300a6 0x29f2009c61d000e) (w 0x71417c81890ab2 0x1c6431c888d10f6 0x1c3df87f30e36 0x135418a40338bc6)) (q (w 0x1efc3f980330352 0x4c3c186bb000e 0x2482009c0bd0fb2 0x14cc02740338a02) (w 0x165426b871c807f 0xfec5a385e2809f 0x65447e84fd03d6 0xfc0d287ef1732))) (q (q (w 0x14cc44280070026 0x187404e403f8fea 0xfc3c18887111a 0xbdc22d403f8a66) (w 0x1c6443d805f0c8a 0x784530405f8bc2 0x6540f5406386b6 0x5d40d885468123)) (q (w 0xf0c0ca809100ee 0xc9c38d80010f5a 0x13f409687ef114a 0x207c38c887b0c0a) (w 0x1fb43fa893b0fe6 0x14ec0eb4077800e 0x17c04881df02ee 0x14a441684d30b2a)))) (q (q (q (w 0x13f403b87bf178a 0x24ec09686050fde 0x21ec02980130fea 0x1eb444682f90e32) (w 0x1fb440f871b0002 0x1c3f98783007e 0x208a03bc61d00bf 0x2e42378b1f0076)) (q (w 0x1dc3df8ba3105a 0x13c2b586490c8e 0x18f417c805f0342 0x1c84392888d0df2) (w 0x1fb4029881f0e36 0x1c01f87f30f06 0x17e00387728077 0x1f1a04ec0070b39))) (q (q (w 0x1c07840a5800e 0x2b60038b988157 0x4ba05ac0071715 0x1c07640b7800e) (w 0x1600380048173 0x17d2003c34905a9 0x2fe0fc864509ae 0x177c38d80010f59)) (q (w 0x30e29c8bc68003 0x191c10b82b90ba9 0x142c19e8608818f 0x84154803c8193) (w 0x16b419f80c68043 0x70c2fb40c78a9e 0x2069c5970ba6 0x243c01040018a9e))))) (q (q (q (q (w 0x4c3f7819501ab 0x4506826d025a 0x37e0d4803b0222 0x5c181820b0541) (w 0x12841df83cd0242 0x6417c856b00fe 0x1b7c446870b04ae 0x1cf439d873f0f96)) (q (w 0x2a5c280846f058e 0x4441a480130ea2 0xa2c06f80010b5a 0x2242a7803b141a) (w 0x604b87ed0f06 0x4e282804f0ca5 0x1e0c00080a900ed 0xfe088803e8113))) (q (q (w 0xd5403b844d1419 0xfc00080890f06 0x21cc35b40018002 0xc60dd8030807f) (w 0x117438e8425005d 0x71c4cb402f8b2a 0x1de2cb82110bee 0x1c8c333850b007d)) (q (w 0x7a403a403f8bc6 0x18ec15b88290c0e 0x191c38c887b0e42 0x1564008802f007e) (w 0x4ca017c71910f6 0x28c2fc80d701b6 0x157403b8011005e 0x1c8431d871b111a)))) (q (q (q (w 0x462f187230cce 0xbe0d784630989 0x25e2000c0010179 0x279400b403f8602) (w 0x1aec01d40178022 0x8dc000c0bd0002 0x11fc06c805a8077 0x137451340758076)) (q (w 0x5d40a58b2480ef 0x1fbc27e809102ee 0x40ca812d040a 0x26fa044c7f50fda) (w 0x1fd43f685011276 0x5b2044c08900a6 0x223443d80918192 0x11a438d871908da))) (q (q (w 0x1eb404487d90bc6 0x7b2044c7ed0fea 0x302051c0010946 0x2292054c5e3107a) (w 0x1fd43d687990672 0x22604b80890fda 0x2243f689a11149 0x16b406940898fea)) (q (w 0x3261968ab28183 0x2da06bc71101e5 0x11242f040b7957a 0x36e30e808881b3) (w 0x25206fc8750001 0x1942070c0010532 0xb94064886b0052 0x1c6446081a10f7e)))))) (q (q (q (q (q (w 0x1fb43a887250c7a 0x37c3d68a230c8a 0x280c26c84d709a6 0x14c2f0871b111a) (w 0xa604481a101b6 0x2234064c1651405 0x36c2f080e38e36 0xa404481a100a6)) (q (w 0x69c0004029812e 0x36e16f89828113 0x459182dd0059 0x1eb405b8a02805b) (w 0x36205bc88d0e22 0x2de408382df0a66 0xa2072c00100ce 0x134c01740e78a66))) (q (q (w 0x19c08387110e3a 0x3c01482ad0102 0x1a543f1402f8002 0x178438e84d50f5a) (w 0x39c0838711005e 0x4014806701ca 0x11840e68438805f 0xcc407f818f076a)) (q (w 0x14d45da40818002 0xa5c0b980810702 0x2060008029005e 0xaac2b381690331) (w 0x2a43ce40e58002 0x1fd43d680690eaa 0x28c02180e5020e 0x2042518195071e)))) (q (q (q (w 0x40738029005e 0xa5c06d848880d3 0x1c4403480710002 0xbe073802f0052) (w 0x1a63ee800b0edd 0x16a40fa82c10aed 0x21ec38d86fd00d2 0xbb406e85e30e32)) (q (w 0x22408387ad0fea 0x1c44023870f05be 0x178c38d888d07b2 0x1ac01480e7005e) (w 0x39c04e402f81ce 0x594023402f805e 0xbe30e802e80d3 0x2d542638b571305))) (q (q (w 0x4e2035c0010532 0xbc0554081820e 0x2a6446818c813b 0x4aa06dc0e30bc5) (w 0x1e943b0815708de 0xa40d0804b07b2 0x1c6c44687210e16 0x1c4404e80390bc2)) (q (w 0x396000802f01ce 0x191c042846f00b9 0xbb43a88763017e 0x255c02580e5157a) (w 0x135c01480d901ba 0x1c8438581a10e3a 0x1c6c44687191182 0x1c4404e80390bc2))))) (q (q (q (q (w 0x176000802f01ce 0xb7c02e857b016d 0xe42f080d90e36 0x39c04e81a1005e) (w 0x2d438d405d8002 0x39c01780d10a96 0xbc040800100ba 0x2740d080db00ba)) (q (w 0x1e408d402f805e 0x1d540c1876e80bb 0x60c3a840798f9e 0x4f402a87cb0ed6) (w 0x414b8b8506ce 0x35a040c0010af6 0x1c44054409d81ce 0x2d607f80008153))) (q (q (w 0x106405a80810119 0x21ec16f871d04ba 0x1eb417687110e32 0xbc08480d90bc2) (w 0x1c205bc47901ce 0xd4c58e407181ce 0xd9c5ad8b5d176a 0x1c414b8081012a)) (q (w 0xb7c01480b716f2 0xbc08480e701b2 0xc9c5ad40718002 0x44ea8607011a) (w 0x414b80ae8103 0x21c40c28078812b 0x9140268055027a 0x254000829706ce)))) (q (q (q (w 0xa4040808d0a6e 0x21ec3fa80d905be 0xbc08485e10e32 0x1c6c05480e700e2) (w 0x39c01781090bc2 0x29a014c09d0c3a 0xc8c009402f88d2 0xa601480968027)) (q (w 0x1363a882930ed5 0x1c6c4468b150fb1 0x6bc03e40718bbe 0x294147805e80f3) (w 0x1f6147876680bf 0x3fc277817500b1 0x1be45be86950002 0x10c3d685df0e42))) (q (q (w 0xa4136899d0056 0x1fd4000805301fe 0x174087402b812e 0xaa40c881ad033a) (w 0x13cc04840598002 0x1fd402ec87b111a 0x14c2ef871b0e32 0xac040c7d9012e)) (q (w 0x1cb42ef402b8f5a 0x2460688000811b 0x22204ac02904fe 0xae015816f0706) (w 0xacc14a4095812a 0x1dc32686470d3e 0x288c19d87d90312 0x1c6c38c887b111a)))))))) (q (q (q (q (q (q (q (w 0x1eb43fa803b01ee 0x26403380970052 0x404a817b06e2 0xae014802b04fe) (w 0x99c13182550399 0xc4c1888ad702c6 0x1cc0078b790932 0x49456940778002)) (q (w 0x9b403b801f0002 0xa4026802b0052 0x17404b401f8056 0x1fd42ef87190e36) (w 0xac3d687d9020e 0x2043d6401f803e 0x14cc054402b8122 0x4242ef871b003e))) (q (q (w 0x7c0158027012e 0x59c014801f077a 0x1eea013c029003e 0x9c1b2402b80fa) (w 0x23200fc029003e 0x187400f402785be 0x68407185de80bb 0x7c025805301a2)) (q (w 0x12e04b800100ba 0x223400f80c90341 0x25c02e80f70e36 0xef400080d10096) (w 0x37a025c02900ba 0x45424c857b0172 0x4025802900ba 0x1cc431c806480ef)))) (q (q (q (w 0x1dc01584d51406 0xa4025811500be 0x402e801f0342 0x7e014805d02ce) (w 0xf5c3cc80c1018d 0xeac3f6892900fe 0x1f2c23487f517e6 0x1f640bd83710a66)) (q (w 0x1c6c44688830212 0x230443d87210e16 0x7c50880f70e32 0x34a014c00100ce) (w 0x136c015c2fd13aa 0x1fd4023870f09ba 0x1c84446870b0052 0xdc415f80f70e36))) (q (q (w 0x42400f8a110fb2 0xa6000803b00ce 0x12e441888d00e9 0xa604b861d0051) (w 0x1be429982890fd9 0x3dc3fa876b0e42 0xa40458799001e 0x1c3a02ec001003e)) (q (w 0xafc26e805d0056 0x1fd408387210e16 0x3dc38d888d0312 0x3c50883710fb2) (w 0xec014801f0116 0x14cc03d402b8002 0x1be43fa802b008e 0x3dc38d8721111a))))) (q (q (q (q (w 0x7c045800f020e 0x962007c0010052 0x9341c8806f023e 0xd3c5288ae70162) (w 0xab417f81a11116 0x3c04b402b8002 0x3e00f80290056 0xa600082210575)) (q (w 0x982015c7110119 0x1fb43f782f5095a 0xc24016405d8f7e 0x424c857b03b6) (w 0xb7c29d802a805b 0x2704039857b0dda 0x2015c0010536 0xac4000405f8ad2))) (q (q (w 0x19e14d800080cb 0x2037c2990001 0xbfc00040738556 0x1de184800080eb) (w 0x203dc2470001 0xec0a2407d8496 0x20614b800080ff 0x2045c65b0001)) (q (w 0x26940004095933a 0x29601d8b40813b 0x2053cb5b0001 0x2c2c00040a996aa) (w 0x2c66028000815f 0x201dc03b05f9 0x79400040b7818a 0x2fe24480008173)))) (q (q (q (w 0x2060cbb50001 0x2e1400040c59116 0x1260248000818f 0x2064ca510001) (w 0x1b400040d183ce 0x35e13d800080db 0x206dc2090001 0x88400040e395c2)) (q (w 0x39e165800081cb 0x2075c2c90001 0xe400040ed8522 0x61e780008073) (w 0x2da077c53b02c1 0x14cc05640b786b2 0x1c6443d801281e3 0x15406840138bc2))) (q (q (w 0x67414288f9013a 0x1c6c44180d509a6 0x346032801f0bbe 0x1fd428082050fd9) (w 0x2d4c05b803c81ab 0x3541ad80630002 0x2443ec80ad01a2 0x1443f64001803e)) (q (w 0x1f6400087bf0f32 0x49a000c00f0122 0x2b2429585970a52 0x1c6c38c888d10f6) (w 0x177c23487bf06ca 0x68402f87d90fea 0x35401ec001001e 0x7c016802a80a3)))))) (q (q (q (q (q (w 0x190433a807e8057 0x294c00a81810462 0x11bc059890702b6 0x1efc3cc87ed0ed6) (w 0x1c8431d85970196 0x3c04c811516ce 0x30a000c03d0002 0x19c1ad82650a76)) (q (w 0x7c05680510002 0x5629483068003 0x11a43df84f301fa 0x292c38c88c110f6) (w 0x624000808d1106 0x14c2ef871b111a 0xb63ec81a9001e 0x4038403d8122))) (q (q (w 0xf4048805180a6 0x1e64520876a807b 0x38c09e87ed0196 0x223431d85f705be) (w 0x4545b3871b0e42 0x14c000800f0056 0xb60168001807a 0x6016800100a1)) (q (w 0x134c01084470fe9 0x1c64446887b0bea 0xd5c2ef80f10e36 0x23c01480a7064e) (w 0x7c03281a1001e 0x21ec29440298002 0xccc38c8ad5005e 0x1efc3cc85df04f2)))) (q (q (q (w 0x3c3ec87f50b2e 0xb6014805f0342 0x1efa01ec05f0fb1 0x62407e8015001e) (w 0x21ec46084f31496 0x1c6c38c8883111a 0x6a42ef8469011a 0xb60168015807a)) (q (w 0x10411284fd0141 0x3c42fa84d30352 0x1c6c38c888d10f6 0xef400c85e3015e) (w 0xa4016854d0212 0x4007801f00ca 0x3c400a40198342 0x5600c81070002))) (q (q (w 0x200cc0910055 0x3c4000402981ca 0x5400c80710003 0x1c7426980de8033) (w 0x40078091022a 0x5400080710032 0x6404881068033 0xef426a89808033)) (q (w 0x6400a800f0fb2 0x604b80290002 0x282007c0b901b5 0x81427e81950a76) (w 0x1c4400f87f50786 0x1cc07540158fda 0x11c200cc01f00ea 0x18c0aa801d0b4a))))) (q (q (q (q (w 0x7c0378af506b6 0x28cc10789e48053 0x208c118823315f6 0xa43cc815f0796) (w 0x21ac00c81670f7e 0x540d0846f010a 0x1be443d88c10c7a 0x177c39087190e4a)) (q (w 0x16542cb87510fda 0x1fba00ac7110002 0xa63f687f5025a 0x25405c8043174d) (w 0xae00c801f00e6 0x2406480370035 0xac0d080c5069e 0x25400780e70032))) (q (q (w 0x1d403980d70092 0x3e0558009803e 0x99400e8093108d 0x14ec1ad80630a72) (w 0x21ac329401980de 0x1efc0428abf0406 0x135c26c87510fda 0x1c6438e870b1182)) (q (w 0x642a580350e42 0x2400a8001003e 0x1e6200cc00f0342 0x21ac17a86530b72) (w 0x1fb43df87ef010a 0x1be446085f70ea2 0x1c6426b84d9111a 0x2e4c38e871b0e42)))) (q (q (q (w 0x7c00c8005006a 0x68400480150002 0x109c0254009801e 0x1884499871b0396) (w 0x135400f82bf0bbe 0x6c4064400f88d6 0xe1c2bb40158696 0xec0df87f50fde)) (q (w 0x135400785f48033 0x3e2ef871b111a 0xa1402c8c03007d 0xdc4007802100f2) (w 0x5400080090fb2 0x136c00c401b803e 0x223437e804709ba 0xafc2ef808d0e36))) (q (q (w 0x1f6400d8711003e 0x167a00cc00906e2 0x84074835702d6 0x1bc26980a109fa) (w 0xba00dc01f0a76 0x72c44e8a7d050e 0x18843fa8061014a 0x21ec00f82bf0bea)) (q (w 0x220c5f984690e32 0x1f642ef871b111a 0x17cc1998116803b 0xae00087510fea) (w 0x278c0e483cb0fd9 0x23417a86490c8a 0x3424e87bf0056 0x136c00d8799010e))))))) (q (q (q (q (q (q (w 0x11a45f9801d09aa 0x18f43a881670fb2 0x220c446883b1182 0x177c38d87190e4a) (w 0x3600c80090002 0x1f6426d805d0fe9 0x223437c887b008e 0x1c6c39087190c72)) (q (w 0x6400485df011a 0x682006c00d0e22 0x663ec8371001e 0xc200dc0090fb1) (w 0x1b3433680fb072a 0x17d421380250c66 0x220c44686a700b6 0x24cc38d82f705ea))) (q (q (w 0xafc2ef800f0c42 0x3e23584d5003e 0x340d085730036 0x1c6c44680688037) (w 0x1401a81a10bca 0x64000801f0036 0x31a004c009001a 0x1e03a800715ce)) (q (w 0x3ba006c00f0fb1 0x3e03a80ed15ce 0x24ec10a8193002d 0x18f4390870b0ed6) (w 0x1c6443d8a830e4a 0x1efc06680178bbe 0x43a8801f001e 0x3e3fa87ed0012)))) (q (q (q (w 0x13400e84d30041 0x24000801f002a 0x440054015801e 0x2fcc00b876d157e) (w 0x177c38d8883111a 0x1fd400087510012 0x1f6400a80cd0f7e 0x2e0008009001e)) (q (w 0x93c0ad8345026d 0xcc04287750ffa 0x2d9c38c883b1182 0xdc400389990f32) (w 0x1d4400f8009057e 0x2ea007c00b0002 0x1b1c201802309ae 0x20c17580030986))) (q (q (w 0x14044b7889d066a 0x7c15f8a7b14fe 0x2304042846f10f6 0x1c6c38c86a70fea) (w 0x3c06687bf16ce 0x43a885730012 0x2ba2001c0290016 0x1dac3f6879902b6)) (q (w 0x136426b82bf0076 0x1c8431d81a1047a 0x2d9c38d888d0bee 0x7c00180051332) (w 0x2e38880090002 0x259c01f814f01d9 0x7c0018075069e 0x1fc28d400f8012))))) (q (q (q (q (w 0x19240ae81590cee 0x21443589e50ca6 0x1efc0658abf009e 0x6843a8876b0fda) (w 0x1c8437c863b0006 0x1c9431e87191182 0x400780cd0bbe 0x6842b9800d0012)) (q (w 0xdc4005400d8006 0x1c843858131001a 0x1c44002899916ce 0x24000801f001a) (w 0x27c3e540038006 0x43cc87510ed6 0x7ac1a580788013 0x123c5738a1d0192))) (q (q (w 0x1d4004805500fa 0x1d42004c4d3003e 0x6aa005c7990066 0x14dc036853503ae) (w 0x33438e84d3001b 0x462998002801f 0x2a009c5290025 0x26642f087191182)) (q (w 0x272005c7f50002 0x1bc00680bf039a 0x1d403980be801b 0x5e02b854a802b) (w 0x400f800d002a 0x3a006c0030022 0x1c440018001000e 0x14dc0514007803e)))) (q (q (q (w 0xc2698009001f 0x1c4cc87110e3a 0x1040088001001a 0x26642f0871910f6) (w 0x44000800d000e 0x304013807a800f 0x29c0708359163a 0x400f806f0152)) (q (w 0xec0d280d28013 0x2234385804709b2 0x177c38d8721011a 0xafc1b880b50832) (w 0x443888007003e 0xc0008009002e 0x26a004c0110e22 0x31c1a488ad15ce))) (q (q (w 0x400f80750102 0x4e43d8012801b 0x240c2378085019d 0x4c3ba875b1006) (w 0x23043df82f50c8e 0x1c6426c84d70e16 0x178438e80d90e42 0x443888001019a)) (q (w 0x2a008c009000e 0x1c0048011001a 0x1fd44ea85d2800f 0x37426d803b0386) (w 0x14cc388870f008e 0x7c15f83710fb2 0x1c6c390870b111a 0x2ac00180070bbe)))))) (q (q (q (w 0x194a004c61d000f 0x11bc09582f50316 0x1d443f787bf010a 0x1c6446087210e16) (w 0x135c06c80dd1726 0x400480350e3a 0xc2998711000a 0x25c00381a1003e)) (q (w 0x1600081668007 0x1ea003c0530005 0x1d4000808b04be 0x14cc0034009803e) (w 0x1cc04a80428017 0xc084801f0172 0x2c403b8042801b 0x1c00f806f0112))) (q (q (w 0x3400b80030212 0x22006c00b0002 0x34005800980e6 0x140358044801b) (w 0x1c0058711001a 0x17d4269800e801b 0x1c442a5871b111a 0x7c0008533002a)) (q (w 0x4240068039000e 0x140dc40018006 0x1f6426a800b0012 0x600681a10002) (w 0x25c00081070005 0x17a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h50 h58 h59 h61 h64 h89 h105 h107 h112 h114 h120 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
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
  have u56 := (R (R (R Z4149 u50 50) u114 114) u120 120)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4160,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1152 71),(R Z1874 u5 5),Z3211⟩,⟨Z477,Z1386,(R (R Z2141 u44 44) u58 58),Z3512⟩,⟨(R u7 Z706 7),Z1509,(R u43 Z2394 43),Z3806⟩,⟨Z973,Z1614,(R u113 Z2738 113),Z4054⟩⟩,⟨⟨(R u6 Z261 6),(R (R Z1213 u72 72) u120 120),(R u6 Z1920 6),(R u128 Z3303 128)⟩,⟨(R Z552 u44 44),Z1407,(R (R u43 Z2196 43) u59 59),Z3589⟩,⟨Z777,Z1530,(R u128 (R u112 Z2467 112) 128),Z3862⟩,⟨Z1003,(R u65 Z1679 65),(R (R Z2802 u114 114) u120 120),Z4075⟩⟩,⟨⟨(R u1 Z370 1),Z1307,(R u7 Z1967 7),Z3352⟩,⟨Z612,Z1430,(R Z2301 u61 61),Z3652⟩,⟨Z856,Z1553,(R (R Z2616 u49 49) u59 59),Z3885⟩,⟨(R u6 Z1067 6),(R u43 Z1748 43),Z2847,Z4096⟩⟩,⟨⟨Z437,Z1365,Z2038,Z3413⟩,⟨(R u70 Z664 70),Z1482,(R u112 Z2356 112),Z3721⟩,⟨Z916,Z1578,Z2667,Z4034⟩,⟨Z1105,(R Z1825 u44 44),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4167,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1158,Z1883,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u43 Z490 43),Z1390,(R Z2165 u105 105),Z3522⟩,⟨(R u71 Z726 71),Z1513,(R u43 Z2399 43),Z3828⟩,⟨Z978,(R u128 Z1623 128),Z2753,Z4060⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1223 57),(R u6 Z1925 6),Z3317⟩,⟨Z564,Z1411,Z2263,Z3602⟩,⟨(R u1 Z795 1),Z1535,(R u128 (R u112 Z2475 112) 128),Z3868⟩,⟨Z1034,Z1695,(R u56 Z2808 56),Z4079⟩⟩,⟨⟨(R u1 Z386 1),(R (R Z1319 u89 89) u122 122),(R u7 Z1976 7),Z3375⟩,⟨Z625,(R Z1451 u61 61),(R (R Z2323 u105 105) u125 125),Z3665⟩,⟨Z873,Z1561,(R u113 Z2633 113),Z4017⟩,⟨(R u6 Z1076 6),(R u43 Z1754 43),(R Z2854 u120 120),Z4101⟩⟩,⟨⟨Z451,(R Z1373 u123 123),(R u57 (R u43 Z2067 43) 57),Z3441⟩,⟨(R u70 Z673 70),Z1487,Z2360,Z3746⟩,⟨Z928,Z1583,Z2693,Z4039⟩,⟨(R u7 Z1118 7),Z1837,(R u128 Z3095 128),Z4138⟩⟩⟩,⟨⟨⟨Z161,(R u56 Z1176 56),Z1895,(R u128 Z3247 128)⟩,⟨Z506,Z1394,(R Z2169 u122 122),Z3564⟩,⟨(R u71 Z732 71),Z1518,(R u112 Z2411 112),Z3835⟩,⟨Z992,Z1634,Z2761,Z4064⟩⟩,⟨⟨(R u7 Z296 7),(R u57 Z1231 57),(R u70 Z1944 70),Z3321⟩,⟨Z576,Z1415,(R u112 Z2267 112),Z3611⟩,⟨(R u65 Z821 65),Z1540,(R u112 Z2483 112),Z3876⟩,⟨Z1045,Z1721,(R u56 Z2813 56),Z4085⟩⟩,⟨⟨(R u65 Z405 65),Z1327,(R u71 Z1997 71),Z3382⟩,⟨(R u6 Z642 6),Z1462,(R (R Z2328 u105 105) u125 125),Z3690⟩,⟨(R (R Z895 u66 66) u114 114),Z1565,(R u56 Z2653 56),(R (R Z4025 u50 50) u114 114)⟩,⟨(R u70 Z1091 70),Z1775,(R (R u56 Z2880 56) u64 64),Z4110⟩⟩,⟨⟨Z460,Z1378,(R u57 (R u43 Z2078 43) 57),Z3472⟩,⟨(R u7 Z688 7),Z1493,(R u112 Z2367 112),Z3763⟩,⟨Z935,Z1587,(R (R Z2699 u114 114) u120 120),Z4045⟩,⟨(R u7 Z1126 7),Z1847,Z3158,(R (R Z4150 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨Z187,Z1190,Z1905,(R u128 (R u112 Z3296 112) 128)⟩,⟨Z527,Z1403,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3574⟩,⟨Z751,Z1525,Z2422,Z3858⟩,⟨Z999,(R u1 Z1653 1),Z2787,(R (R Z4070 u50 50) u114 114)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1291 u58 58),Z1952,Z3333⟩,⟨Z580,Z1421,Z2280,Z3616⟩,⟨(R u113 (R u65 Z834 65) 113),Z1547,(R u121 (R u113 Z2531 113) 121),Z3881⟩,⟨Z1057,(R (R Z1743 u66 66) u114 114),Z2819,Z4090⟩⟩,⟨⟨Z425,(R Z1345 u59 59),Z2005,Z3388⟩,⟨(R u6 Z650 6),(R Z1478 u125 125),Z2339,Z3710⟩,⟨Z905,Z1572,Z2657,Z4030⟩,⟨(R u70 Z1099 70),Z1799,(R u57 Z2928 57),(R (R Z4116 u50 50) u114 114)⟩⟩,⟨⟨(R Z469 u66 66),Z1382,Z2117,Z3495⟩,⟨(R u7 Z700 7),Z1499,Z2372,Z3789⟩,⟨(R Z950 u67 67),(R Z1609 u64 64),(R (R Z2726 u49 49) u61 61),Z4049⟩,⟨(R u71 Z1139 71),Z1851,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4161,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1153 71),(R Z1875 u5 5),Z3231⟩,⟨(R u43 Z478 43),Z1387,Z2158,Z3517⟩,⟨(R u71 Z714 71),Z1510,(R u43 Z2395 43),Z3823⟩,⟨Z975,(R u128 Z1617 128),(R u113 Z2739 113),(R (R Z4056 u50 50) u114 114)⟩⟩,⟨⟨(R u6 Z262 6),(R (R Z1214 u72 72) u120 120),(R u6 Z1921 6),(R u128 (R u112 Z3306 112) 128)⟩,⟨(R Z553 u44 44),Z1408,(R u112 Z2260 112),Z3591⟩,⟨(R u112 Z778 112),Z1531,(R u128 (R u112 Z2469 112) 128),Z3863⟩,⟨Z1004,(R u113 (R u65 Z1682 65) 113),(R (R Z2805 u114 114) u120 120),Z4076⟩⟩,⟨⟨(R u1 Z373 1),Z1312,(R u7 Z1968 7),Z3353⟩,⟨Z616,Z1433,(R Z2302 u61 61),Z3656⟩,⟨(R (R Z868 u2 2) u50 50),Z1555,(R (R Z2618 u49 49) u59 59),Z3886⟩,⟨(R u6 Z1071 6),Z1749,Z2849,Z4097⟩⟩,⟨⟨Z440,(R (R Z1370 u89 89) u123 123),(R u112 Z2042 112),Z3415⟩,⟨(R u70 Z667 70),Z1483,(R u112 Z2357 112),Z3722⟩,⟨(R Z919 u3 3),Z1579,Z2681,Z4035⟩,⟨Z1110,Z1828,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1163,Z1886,(R (R Z3235 u61 61) u64 64)⟩,⟨(R u43 Z493 43),Z1391,(R (R Z2166 u105 105) u122 122),Z3524⟩,⟨(R u71 Z727 71),Z1514,(R u43 Z2401 43),Z3829⟩,⟨Z981,(R u128 Z1626 128),(R u56 Z2755 56),Z4061⟩⟩,⟨⟨(R u70 Z279 70),(R u57 Z1225 57),(R u70 Z1938 70),Z3318⟩,⟨Z565,Z1412,Z2264,Z3606⟩,⟨(R u1 Z798 1),Z1536,(R u128 (R u112 Z2477 112) 128),Z3873⟩,⟨Z1035,Z1704,(R u56 Z2810 56),Z4081⟩⟩,⟨⟨Z391,(R (R Z1320 u89 89) u122 122),(R u7 Z1977 7),Z3376⟩,⟨(R Z627 u69 69),(R Z1453 u61 61),(R (R Z2325 u105 105) u125 125),Z3668⟩,⟨Z876,Z1562,(R Z2645 u123 123),Z4018⟩,⟨(R u6 Z1077 6),(R u43 Z1760 43),(R Z2855 u120 120),(R (R Z4106 u50 50) u114 114)⟩⟩,⟨⟨Z454,(R (R Z1374 u89 89) u123 123),(R u57 Z2070 57),Z3443⟩,⟨(R u70 Z676 70),Z1488,Z2361,Z3750⟩,⟨Z929,Z1584,(R (R Z2694 u114 114) u120 120),(R (R Z4041 u50 50) u114 114)⟩,⟨(R u7 Z1120 7),Z1839,(R u128 Z3096 128),Z4139⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u56 Z1178 56),(R Z1900 u69 69),(R (R Z3263 u123 123) u125 125)⟩,⟨Z512,Z1395,(R u43 Z2181 43),Z3566⟩,⟨Z735,Z1519,(R u112 Z2412 112),Z3837⟩,⟨Z993,Z1640,Z2762,Z4065⟩⟩,⟨⟨(R u7 Z297 7),(R u57 Z1232 57),(R u70 Z1949 70),Z3323⟩,⟨Z577,Z1416,(R u112 Z2268 112),Z3613⟩,⟨(R u65 Z824 65),Z1541,(R u121 (R u113 Z2525 113) 121),Z3877⟩,⟨Z1048,Z1724,(R u56 Z2814 56),Z4087⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1336,(R u71 Z1999 71),Z3384⟩,⟨(R u6 Z644 6),Z1468,Z2329,Z3696⟩,⟨(R (R Z896 u66 66) u114 114),Z1566,(R u56 Z2654 56),Z4026⟩,⟨(R u70 Z1093 70),Z1778,(R (R u56 Z2881 56) u64 64),Z4111⟩⟩,⟨⟨Z463,Z1379,(R u57 (R u43 Z2080 43) 57),Z3488⟩,⟨(R u7 Z691 7),Z1494,(R u112 Z2368 112),Z3784⟩,⟨Z939,Z1589,Z2700,Z4046⟩,⟨(R u7 Z1127 7),Z1848,Z3178,(R (R Z4151 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1194,(R u6 Z1914 6),(R u128 Z3297 128)⟩,⟨Z528,Z1404,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3575⟩,⟨(R (R Z761 u8 8) u48 48),Z1526,Z2424,Z3859⟩,⟨Z1000,(R u65 Z1670 65),Z2788,Z4071⟩⟩,⟨⟨(R u71 Z313 71),(R Z1292 u58 58),Z1958,Z3335⟩,⟨(R Z601 u5 5),Z1426,Z2283,Z3619⟩,⟨(R u113 (R u65 Z837 65) 113),Z1549,(R u121 (R u113 Z2532 113) 121),Z3882⟩,⟨(R u6 Z1060 6),(R (R Z1744 u66 66) u114 114),Z2823,Z4091⟩⟩,⟨⟨Z431,(R Z1346 u59 59),Z2011,Z3390⟩,⟨(R u6 Z651 6),(R (R Z1479 u89 89) u125 125),Z2346,Z3716⟩,⟨Z907,Z1573,(R u56 Z2664 56),Z4031⟩,⟨(R u70 Z1100 70),(R Z1820 u44 44),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4117⟩⟩,⟨⟨(R Z472 u66 66),Z1383,Z2124,Z3501⟩,⟨(R u7 Z701 7),Z1500,Z2374,Z3801⟩,⟨Z951,(R Z1610 u64 64),Z2729,Z4050⟩,⟨(R u71 Z1144 71),Z1852,(R u128 Z3198 128),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4165,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1155 71),Z1880,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u43 Z481 43),Z1388,Z2161,Z3519⟩,⟨(R u71 Z720 71),Z1511,Z2396,Z3826⟩,⟨Z976,Z1618,(R u113 Z2745 113),Z4057⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1215 u72 72) u120 120),(R u6 Z1923 6),(R u128 (R u112 Z3309 112) 128)⟩,⟨Z554,Z1409,(R u112 Z2261 112),Z3593⟩,⟨(R u112 Z784 112),Z1533,(R u128 (R u112 Z2471 112) 128),Z3864⟩,⟨(R Z1025 u5 5),(R u113 (R u65 Z1685 65) 113),Z2806,Z4077⟩⟩,⟨⟨(R u1 Z376 1),(R (R Z1317 u89 89) u122 122),(R u7 Z1971 7),Z3372⟩,⟨Z619,Z1449,Z2306,Z3661⟩,⟨(R (R Z870 u2 2) u50 50),Z1558,(R Z2619 u59 59),Z4015⟩,⟨(R u6 Z1073 6),(R u43 Z1751 43),Z2850,Z4099⟩⟩,⟨⟨(R Z443 u2 2),(R (R Z1371 u89 89) u123 123),(R u112 Z2048 112),Z3417⟩,⟨(R u70 Z668 70),Z1485,(R u112 Z2358 112),Z3733⟩,⟨Z925,Z1581,Z2682,Z4036⟩,⟨(R u7 Z1113 7),Z1833,(R (R (R Z3076 u44 44) u58 58) u59 59),(R (R Z4133 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u56 Z1170 56),Z1889,(R (R Z3236 u59 59) u64 64)⟩,⟨Z501,Z1392,(R (R Z2167 u105 105) u122 122),Z3546⟩,⟨(R u71 Z729 71),Z1516,(R Z2406 u48 48),Z3830⟩,⟨Z984,(R u128 Z1629 128),(R u56 Z2756 56),Z4062⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u57 Z1226 57),(R u70 Z1940 70),Z3319⟩,⟨Z567,Z1413,Z2265,Z3608⟩,⟨(R u1 Z804 1),Z1537,(R u128 (R u112 Z2478 112) 128),Z3874⟩,⟨Z1039,(R (R Z1716 u2 2) u50 50),(R u56 Z2811 56),(R (R Z4083 u50 50) u114 114)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1321 u122 122),(R u7 Z1978 7),Z3378⟩,⟨(R Z628 u69 69),Z1456,(R Z2326 u125 125),Z3670⟩,⟨Z882,Z1563,Z2647,Z4019⟩,⟨(R u70 Z1086 70),(R u43 Z1763 43),(R Z2856 u120 120),Z4107⟩⟩,⟨⟨Z457,Z1375,(R u57 Z2074 57),Z3446⟩,⟨(R u70 Z679 70),Z1490,Z2362,Z3756⟩,⟨Z931,Z1585,(R (R Z2695 u114 114) u120 120),Z4042⟩,⟨(R u7 Z1122 7),Z1841,(R u128 Z3097 128),(R (R Z4147 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u56 Z1181 56),(R Z1901 u69 69),(R u128 Z3291 128)⟩,⟨(R (R Z522 u67 67) u107 107),Z1396,(R u43 Z2183 43),Z3570⟩,⟨Z739,Z1522,(R u112 Z2416 112),Z3841⟩,⟨Z995,(R u1 Z1647 1),(R u56 Z2767 56),Z4066⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 Z1234 57),(R u70 Z1950 70),Z3328⟩,⟨Z578,Z1417,Z2269,Z3614⟩,⟨(R u113 (R u65 Z828 65) 113),Z1543,(R u121 (R u113 Z2528 113) 121),Z3879⟩,⟨(R Z1051 u69 69),Z1730,(R u56 Z2815 56),Z4088⟩⟩,⟨⟨Z421,Z1339,(R u71 Z2000 71),Z3385⟩,⟨(R u6 Z647 6),(R (R Z1476 u89 89) u125 125),Z2335,Z3707⟩,⟨Z898,Z1567,Z2655,Z4027⟩,⟨(R u70 Z1095 70),(R (R Z1794 u67 67) u107 107),(R (R u56 Z2884 56) u64 64),Z4112⟩⟩,⟨⟨Z466,Z1380,(R u57 Z2081 57),Z3489⟩,⟨(R u7 Z694 7),Z1496,(R u112 Z2369 112),Z3786⟩,⟨Z942,Z1592,(R (R Z2721 u49 49) u61 61),Z4047⟩,⟨(R u7 Z1129 7),Z1849,(R (R (R Z3179 u58 58) u61 61) u64 64),(R (R Z4152 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1200,(R u6 Z1915 6),(R u128 (R u112 Z3300 112) 128)⟩,⟨(R Z550 u44 44),Z1405,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3578⟩,⟨(R (R Z763 u8 8) u48 48),Z1528,(R Z2434 u107 107),Z3860⟩,⟨Z1001,(R u65 Z1673 65),(R (R Z2800 u114 114) u120 120),Z4072⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1294 u58 58),(R u7 Z1962 7),Z3339⟩,⟨(R Z602 u5 5),Z1427,(R Z2297 u61 61),Z3620⟩,⟨Z845,Z1550,(R (R u113 Z2537 113) u114 114),Z3883⟩,⟨(R u6 Z1063 6),(R (R Z1745 u66 66) u114 114),Z2843,Z4093⟩⟩,⟨⟨Z433,(R Z1347 u59 59),(R u56 Z2023 56),Z3401⟩,⟨(R u6 Z653 6),(R (R Z1480 u89 89) u125 125),Z2348,Z3718⟩,⟨Z911,Z1575,(R u56 Z2665 56),Z4032⟩,⟨(R u70 Z1102 70),(R Z1823 u44 44),Z3052,Z4118⟩⟩,⟨⟨(R Z473 u66 66),Z1384,(R (R Z2138 u44 44) u58 58),Z3505⟩,⟨(R u7 Z703 7),Z1502,Z2382,Z3803⟩,⟨Z952,(R Z1612 u64 64),Z2730,Z4051⟩,⟨(R u71 Z1148 71),Z1860,(R u128 Z3199 128),Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4166,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1156 71),Z1881,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u43 Z484 43),Z1389,(R (R Z2164 u105 105) u122 122),Z3521⟩,⟨(R u71 Z723 71),Z1512,Z2398,Z3827⟩,⟨Z977,Z1621,(R Z2750 u125 125),Z4058⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1220 57),(R u6 Z1924 6),(R u128 (R Z3312 u120 120) 128)⟩,⟨Z556,Z1410,(R u112 Z2262 112),Z3596⟩,⟨(R Z786 u72 72),Z1534,(R u128 (R u112 Z2473 112) 128),Z3866⟩,⟨(R Z1027 u5 5),Z1693,(R u56 Z2807 56),Z4078⟩⟩,⟨⟨(R u1 Z379 1),(R (R Z1318 u89 89) u122 122),(R u7 Z1973 7),Z3373⟩,⟨Z622,(R Z1450 u61 61),Z2317,Z3663⟩,⟨Z872,Z1560,(R u113 Z2624 113),Z4016⟩,⟨(R u6 Z1074 6),Z1752,(R Z2853 u120 120),Z4100⟩⟩,⟨⟨Z450,(R (R Z1372 u89 89) u123 123),(R (R Z2060 u72 72) u120 120),Z3437⟩,⟨(R u70 Z670 70),Z1486,(R u112 Z2359 112),Z3735⟩,⟨Z926,Z1582,Z2683,Z4037⟩,⟨(R u7 Z1116 7),Z1835,(R (R (R Z3078 u44 44) u58 58) u64 64),Z4137⟩⟩⟩,⟨⟨⟨Z141,(R u56 Z1172 56),Z1892,(R u128 Z3246 128)⟩,⟨Z503,Z1393,(R (R Z2168 u105 105) u122 122),Z3563⟩,⟨(R u71 Z730 71),Z1517,(R u112 Z2410 112),Z3833⟩,⟨Z986,(R u128 Z1633 128),(R u56 Z2757 56),Z4063⟩⟩,⟨⟨(R u7 Z295 7),(R u57 Z1229 57),(R u70 Z1941 70),Z3320⟩,⟨Z575,Z1414,(R u112 Z2266 112),Z3610⟩,⟨(R u1 Z806 1),Z1538,(R u128 (R u112 Z2480 112) 128),Z3875⟩,⟨Z1041,Z1720,(R u56 Z2812 56),Z4084⟩⟩,⟨⟨(R u65 Z399 65),Z1322,(R u71 Z1988 71),Z3380⟩,⟨(R u6 Z641 6),Z1457,(R (R Z2327 u105 105) u125 125),Z3689⟩,⟨(R (R Z894 u66 66) u114 114),Z1564,(R u56 Z2652 56),Z4020⟩,⟨(R u70 Z1089 70),Z1773,(R u56 Z2863 56),Z4108⟩⟩,⟨⟨Z459,Z1376,(R u57 (R u43 Z2076 43) 57),Z3470⟩,⟨Z686,Z1491,(R u112 Z2366 112),Z3757⟩,⟨Z933,Z1586,(R (R Z2696 u114 114) u120 120),Z4043⟩,⟨(R u7 Z1124 7),Z1846,(R (R Z3102 u122 122) u123 123),(R (R Z4148 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z1184 u8 8),(R Z1904 u69 69),(R u128 (R u112 Z3293 112) 128)⟩,⟨(R (R Z526 u67 67) u107 107),Z1402,(R u43 Z2188 43),Z3572⟩,⟨Z745,Z1523,(R u112 Z2418 112),Z3854⟩,⟨Z998,(R u1 Z1649 1),(R u56 Z2768 56),Z4068⟩⟩,⟨⟨(R u71 Z311 71),Z1269,(R u70 Z1951 70),Z3331⟩,⟨Z579,Z1418,Z2276,Z3615⟩,⟨(R u65 Z830 65),Z1544,(R u121 (R u113 Z2529 113) 121),Z3880⟩,⟨(R Z1053 u69 69),(R (R Z1742 u66 66) u114 114),Z2817,Z4089⟩⟩,⟨⟨Z424,(R Z1344 u59 59),(R u71 Z2004 71),Z3386⟩,⟨(R u6 Z648 6),(R (R Z1477 u89 89) u125 125),Z2337,Z3708⟩,⟨Z902,Z1571,Z2656,Z4029⟩,⟨(R u70 Z1097 70),(R (R Z1798 u67 67) u107 107),(R (R u56 Z2885 56) u64 64),Z4114⟩⟩,⟨⟨(R Z468 u66 66),Z1381,(R u57 Z2083 57),Z3491⟩,⟨(R u7 Z695 7),Z1497,(R u112 Z2371 112),Z3787⟩,⟨(R Z947 u67 67),Z1601,(R (R Z2722 u49 49) u61 61),Z4048⟩,⟨(R u7 Z1130 7),Z1850,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4153⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1212 u72 72) u120 120),(R u6 Z1918 6),(R u128 (R u112 Z3302 112) 128)⟩,⟨(R Z551 u44 44),Z1406,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3586⟩,⟨Z771,Z1529,(R u128 (R u112 Z2464 112) 128),Z3861⟩,⟨Z1002,(R u113 (R u65 Z1676 65) 113),(R (R Z2801 u114 114) u120 120),Z4074⟩⟩,⟨⟨Z368,(R Z1295 u58 58),(R u7 Z1965 7),Z3341⟩,⟨Z609,Z1428,(R Z2299 u61 61),Z3641⟩,⟨Z847,Z1552,(R (R Z2615 u49 49) u59 59),Z3884⟩,⟨(R u6 Z1065 6),Z1746,Z2846,(R (R Z4095 u50 50) u114 114)⟩⟩,⟨⟨Z434,Z1353,(R (R Z2033 u8 8) u48 48),Z3410⟩,⟨(R u70 Z661 70),Z1481,(R Z2351 u48 48),Z3719⟩,⟨Z913,Z1576,(R u56 Z2666 56),Z4033⟩,⟨(R u70 Z1103 70),(R Z1824 u44 44),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4120⟩⟩,⟨⟨Z474,Z1385,(R (R Z2140 u44 44) u58 58),Z3510⟩,⟨(R u7 Z704 7),Z1508,(R u43 Z2393 43),Z3805⟩,⟨Z956,(R Z1613 u64 64),Z2736,Z4052⟩,⟨(R u71 Z1150 71),Z1869,(R (R Z3209 u122 122) u125 125),Z4159⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
