import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138550545711156) (lf 286739) (lf 286739)) (lf 7449485359) (lf 8560262138234951729288) (lf 131407411994831)) (node (node (lf 100615985504407) (lf 2031736) (lf 100615985504407) (lf 100615985504407)) (lf 35737953558581) (lf 6510223437) (lf 139654621561024)) (node (lf 4228128799) (lf 35738221977629) (lf 68725987057693) (lf 3506487)) (node (lf 56628540203047) (lf 11806208975238511067168) (lf 13208364209916567371814) (lf 3375473))) (node (node (node (lf 1679517) (lf 119859250413626) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 129207314800843) (lf 1657385142991847472)) (node (lf 119309428007061) (lf 35737953443865) (lf 119860996096146) (lf 3195149)) (node (lf 14966841503) (lf 106115557138605) (lf 9298167940976408625308) (lf 3547567)) (node (lf 1384489) (lf 13356277955) (lf 8121032777) (lf 3473789))) (node (node (node (lf 10134659219) (lf 139650862661696) (lf 10134659219) (lf 10134659219)) (lf 3691405347) (lf 14832771277) (lf 208915598639164)) (node (lf 102814874558611) (lf 136902151184565) (lf 119311307448473) (lf 3277079)) (node (lf 1008911880453079196) (lf 69823350956063) (lf 8523603999) (lf 3424597)) (node (lf 32438747504683) (lf 1630279) (lf 13355929156955920744490) (lf 116558433779736))) (node (node (node (lf 117110136283283) (lf 139652204838996) (lf 117110136283283) (lf 117110136283283)) (lf 1499191) (lf 7449862223) (lf 17114718399)) (node (lf 6241361941) (lf 105015911211163) (lf 14967070923) (lf 3506473)) (node (lf 29139809902627) (lf 105015911309471) (lf 12986944728738600452128) (lf 3375457)) (node (lf 3288703013) (lf 44535120453701) (lf 138554371817644) (lf 1376296)))) (node (node (node (node (lf 1597587) (lf 109963377180726) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 58829979623499) (lf 140203773452495)) (node (node (lf 100066162565266) (lf 136354877866086) (lf 100066162565266) (lf 100066162565266)) (lf 35737953558569) (lf 123709085573325) (lf 3195139)) (node (lf 6375596059) (lf 68723570810925) (lf 105181121531399715726917660) (lf 3440955)) (node (lf 127004935774371) (lf 12953559225) (lf 128108608413863) (lf 3482023))) (node (node (node (lf 647199) (lf 128655343566906) (lf 647199) (lf 647199)) (lf 4362477613) (lf 1679437) (lf 2039929)) (node (lf 7969822190145161576596) (lf 106115288719541) (lf 186922681532436) (lf 3326221)) (node (lf 53328528793625) (lf 139100905971869) (lf 69825498701915) (lf 3162439)) (node (lf 97318121824421) (lf 1630403) (lf 136904835915945) (lf 3383707))) (node (node (node (lf 1237139) (lf 1638472) (lf 1237139) (lf 1237139)) (lf 1482805) (lf 15906611405) (lf 16980484317)) (node (lf 120409073868947) (lf 106115288604825) (lf 136904298930329) (lf 3195163)) (node (lf 2885984291) (lf 69823216672815) (lf 140202833862815) (lf 3408215)) (node (lf 129204227498147) (lf 5302181955) (lf 130857723322538) (lf 126454038577176))) (node (node (node (lf 954848893111279762) (lf 128657491050586) (lf 954848893111279762) (lf 954848893111279762)) (lf 11437233557518980268054) (lf 16040730831) (lf 17114833121)) (node (lf 12684861595) (lf 103366643761306) (lf 1810525) (lf 3260715)) (node (lf 99517413499043) (lf 140200551833775) (lf 15101304993) (lf 3490145)) (node (lf 11879686315) (lf 110514274869385) (lf 7449960551) (lf 138549740404776)))) (node (node (node (node (lf 40134926082057) (lf 1490998) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 12175328513094859710530) (lf 1076488969238724782)) (node (node (lf 10330428900450345598996) (lf 138554169589866) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279136297) (lf 123159329751244) (lf 3350935)) (node (lf 10805829787) (lf 106115557187757) (lf 139103053766869) (lf 3162431)) (node (lf 100617059360931) (lf 7121298999747529801888) (lf 127558852591782) (lf 3252619))) (node (node (node (lf 1695903) (lf 116561118134336) (lf 1695903) (lf 1695903)) (lf 97318457409704) (lf 6241787981) (lf 16712016089)) (node (lf 1269787) (lf 106115288719529) (lf 22952001606) (lf 3260687)) (node (lf 53330676293661) (lf 1564735) (lf 69825498701903) (lf 3490121)) (node (lf 128104447385737) (lf 46734412161093) (lf 1925227) (lf 3506559))) (node (node (node (lf 46732801122323) (lf 139651399532616) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 5436465223) (lf 2089087)) (node (lf 2214830107) (lf 7084382990303170461848) (lf 52233044189211) (lf 3178785)) (node (lf 6644097059) (lf 106115691405487) (lf 1008928926708908190) (lf 3539287)) (node (lf 129205167055019) (lf 113812943986883) (lf 1941613) (lf 98967321215016))) (node (node (node (lf 1677910035) (lf 1835104) (lf 1677910035) (lf 1677910035)) (lf 101717107859607) (lf 14966972615) (lf 17114603713)) (node (lf 14832378013) (lf 35738222026797) (lf 53332555816989) (lf 3375413)) (node (lf 98967590576290) (lf 9371810785588751548574) (lf 6913024067) (lf 3408231)) (node (lf 11879686309) (lf 128107668906181) (lf 8523735143) (lf 105565196386356)))) (node (node (node (node (lf 13423149193) (lf 139650191573046) (lf 13423149193) (lf 13423149193)) (lf 12819226795) (lf 129206375243971) (lf 7449976881)) (node (node (lf 119307280507029) (lf 139654889193596) (lf 119307280507029) (lf 119307280507029)) (lf 66524816023605) (lf 1745091) (lf 3514795)) (node (lf 12819095707) (lf 103916399665309) (lf 139103053717661) (lf 3408193)) (node (lf 819750800968704162) (lf 6644342851) (lf 8121032807) (lf 3375485))) (node (node (node (lf 1543675923) (lf 126456722931776) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 13758980293) (lf 136904768684216)) (node (lf 50031738707987) (lf 136901614297257) (lf 188022797156374) (lf 3195157)) (node (lf 123705863954585) (lf 69823350956091) (lf 6376087583) (lf 3342667)) (node (lf 8560118005452542083208) (lf 112163609419970) (lf 61030076801067) (lf 100065759117336))) (node (node (node (lf 10182836931263069331474) (lf 126458065109076) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 103366442524820) (lf 6375989323) (lf 1720444884026638398)) (node (lf 2214830101) (lf 11584825526706189451290) (lf 1558297154224209946) (lf 3211559)) (node (lf 11476967587) (lf 140200686117047) (lf 1843297) (lf 3490139)) (node (lf 1053944579064430763) (lf 113263121064130) (lf 13429788191944845393964) (lf 109962437656616))) (node (node (node (lf 3691241495) (lf 138553498501216) (lf 3691241495) (lf 3691241495)) (lf 101167352037526) (lf 1712209) (lf 16711950529)) (node (lf 8117414157133615939732) (lf 68723570860085) (lf 53332555767885) (lf 3359031)) (node (lf 56627600613411) (lf 35738356162593) (lf 1892455) (lf 3391851)) (node (lf 15906349229) (lf 128107132035209) (lf 8523735087) (lf 123157382692916))))) (node (node (node (node (node (lf 548883) (lf 139650057355316) (lf 548883) (lf 548883)) (lf 3154468903) (lf 8560262142083443769480) (lf 131407411994799)) (node (node (lf 100615985488019) (lf 2064508) (lf 100615985488019) (lf 100615985488019)) (lf 31339772813353) (lf 6510223433) (lf 138555109933248)) (node (lf 6375612447) (lf 68723839311925) (lf 68725718556749) (lf 3522871)) (node (lf 10847144907794660253730) (lf 11806208974138999439392) (lf 13208337187768711561254) (lf 3408241))) (node (node (node (lf 1679533) (lf 123157785346106) (lf 1679533) (lf 1679533)) (lf 8781505959783715651750) (lf 129207314768067) (lf 1657384043480219696)) (node (lf 101715631349897) (lf 66524816023593) (lf 1744981) (lf 3244301)) (node (lf 8191210140627843104918) (lf 106115557138589) (lf 1826911) (lf 3178821)) (node (lf 26940786663461) (lf 13624713411) (lf 8121032745) (lf 3506557))) (node (node (node (lf 10403094675) (lf 116561655005256) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 15906513101) (lf 1711436585126035516)) (node (lf 120409073885339) (lf 101716973658265) (lf 136903762026649) (lf 3424537)) (node (lf 1008911880453079192) (lf 69823216705591) (lf 123710025195727) (lf 3490133)) (node (lf 32438747488291) (lf 4899528771) (lf 131407546245291) (lf 119856968712216))) (node (node (node (lf 99516339658901) (lf 123159932829786) (lf 99516339658901) (lf 99516339658901)) (lf 34638441930775) (lf 14027448523) (lf 17114587327)) (node (lf 6241624093) (lf 104466222637226) (lf 14967070875) (lf 3162411)) (node (lf 29140078370853) (lf 140200551866551) (lf 1585320401457250336) (lf 3408225)) (node (lf 7315267629) (lf 12101532530700077023300) (lf 130307833036972) (lf 126455112319016)))) (node (node (node (node (lf 1597603) (lf 116560447045686) (lf 1597603) (lf 1597603)) (lf 7449600047) (lf 58829979639883) (lf 140203773452463)) (node (node (lf 1253401) (lf 138553901154406) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 123709085573321) (lf 3219847)) (node (lf 4228112407) (lf 68723570810909) (lf 123709890977997) (lf 3506491)) (node (lf 100617059377319) (lf 12953559217) (lf 131407143297191) (lf 3359091))) (node (node (node (lf 647215) (lf 138550948364346) (lf 647215) (lf 647215)) (lf 4362477609) (lf 5167996997) (lf 991336)) (node (lf 7969822186296669536392) (lf 101717107974313) (lf 14564368533) (lf 3162383)) (node (lf 53330676293663) (lf 7084401006900703232156) (lf 6510338127) (lf 3227975)) (node (lf 128104447402149) (lf 1663171) (lf 128108608430249) (lf 3408255))) (node (node (node (lf 1269907) (lf 126457259802696) (lf 1269907) (lf 1269907)) (lf 11363464596172608782372) (lf 8707854109071898132676) (lf 16980484285)) (node (lf 837756402579759250) (lf 136902151184553) (lf 136903761928345) (lf 3244315)) (node (lf 6644080675) (lf 69823216672799) (lf 140202699612367) (lf 3424599)) (node (lf 129205167038635) (lf 6912794691) (lf 1071986469458493610) (lf 128653061865496))) (node (node (node (lf 954862087250813074) (lf 136354072559706) (lf 954862087250813074) (lf 954862087250813074)) (lf 11437260579666835849238) (lf 13893198023) (lf 17114833089)) (node (lf 14832345243) (lf 104466155389082) (lf 53332555817045) (lf 3309867)) (node (lf 99517413531813) (lf 140200551833759) (lf 15101206689) (lf 3514795)) (node (lf 11611234469) (lf 114912455614601) (lf 8523735147) (lf 139649252048936)))) (node (node (node (node (lf 110512261243017) (lf 126456051843126) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 120410416455883) (lf 1144045712696787118)) (node (node (lf 10330428900450345598984) (lf 139653681234026) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279136281) (lf 123159329751240) (lf 3416479)) (node (lf 10805829783) (lf 106115557187741) (lf 139103053766861) (lf 3277119)) (node (lf 127005338427555) (lf 1597507) (lf 1071984270166769830) (lf 3449251))) (node (node (node (lf 1695919) (lf 119859653066816) (lf 1695919) (lf 1695919)) (lf 105564995961004) (lf 6241755205) (lf 16712016057)) (node (lf 50031738724379) (lf 106115288719513) (lf 188022797156374) (lf 3293455)) (node (lf 53330676293657) (lf 35738356244535) (lf 69825498701855) (lf 3162443)) (node (lf 6789194545579406164104) (lf 1459208065542299714) (lf 61030211084363) (lf 3539327))) (node (node (node (lf 29139004497941) (lf 119860995244116) (lf 29139004497941) (lf 29139004497941)) (lf 103916265447589) (lf 6376005711) (lf 210015244632158)) (node (lf 1946378261) (lf 1531963) (lf 1558297154291458122) (lf 3277089)) (node (lf 3422904355) (lf 106115691405471) (lf 1144037465621479582) (lf 3359067)) (node (lf 129205167022243) (lf 127007083520195) (lf 8389501035) (lf 100066832859176))) (node (node (node (lf 2080579607) (lf 126458870415456) (lf 2080579607) (lf 2080579607)) (lf 105015642742935) (lf 16040714439) (lf 16980582625)) (node (lf 12684861589) (lf 68723839311931) (lf 68725718605909) (lf 3391797)) (node (lf 98967590600869) (lf 9371810785588751483038) (lf 6913024035) (lf 3424615)) (node (lf 12685025453) (lf 119310502109321) (lf 7449927759) (lf 109963242962996)))) (node (node (node (node (lf 368669) (lf 105565599039546) (lf 368669) (lf 368669)) (lf 16040452267) (lf 129207314784459) (lf 1657385143260479568)) (node (lf 119307817394327) (lf 31339638497305) (lf 1745043) (lf 3547567)) (node (lf 14966579355) (lf 139100906021045) (lf 9298167940976811344076) (lf 3440961)) (node (lf 1035923583082487970) (lf 5033746499) (lf 7047274569) (lf 3391869))) (node (node (node (lf 1812111379) (lf 128655746220096) (lf 1812111379) (lf 1812111379)) (lf 3557187619) (lf 14832738507) (lf 2072701)) (node (lf 10404224882845128286226) (lf 136901614297241) (lf 188022797156374) (lf 3227925)) (node (lf 106113677893785) (lf 35738356211743) (lf 69825364451407) (lf 3342673)) (node (lf 8560118009301034123400) (lf 116561655931074) (lf 13355938164705535475786) (lf 102264782405656))) (node (node (node (lf 10182981046451145187346) (lf 128657088397396) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 101167217803412) (lf 7449731147) (lf 1720444884026638398)) (node (lf 4093911069) (lf 105016045559979) (lf 14832853195) (lf 3309863)) (node (lf 11476983971) (lf 140200686117039) (lf 53332689952801) (lf 3277149)) (node (lf 1417261) (lf 126457260597442) (lf 139104127639757) (lf 116559507521576))) (node (node (node (lf 10256632915856673923090) (lf 139653010145376) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 855785096552431766) (lf 53331750412361) (lf 139654890193120)) (node (lf 1302559) (lf 68723570860077) (lf 68725987057749) (lf 3408183)) (node (lf 56628003282983) (lf 35738222010401) (lf 61029808365607) (lf 3457387)) (node (lf 1433647) (lf 8560262142083443769540) (lf 69826438324327) (lf 1474612))))) (node (node (node (node (node (lf 141841429446674) (lf 102266795671606) (lf 141841429446674) (lf 141841429446674)) (lf 4228243499) (lf 8560262142083443753096) (lf 140203773485263)) (node (node (lf 86871620378770) (lf 2080894) (lf 86871620378770) (lf 86871620378770)) (lf 31339772813337) (lf 12396644407632502292552) (lf 3162371)) (node (lf 2080595991) (lf 68723839311917) (lf 68725718556701) (lf 3359035)) (node (lf 96218610196643) (lf 12953575613) (lf 13208364209916567142438) (lf 3441009))) (node (node (node (lf 13691617436) (lf 1523770) (lf 13691617436) (lf 13691617436)) (lf 1450033) (lf 981897982156300482) (lf 811059)) (node (lf 6789122479188201341064) (lf 66524816023577) (lf 186923151433796) (lf 3260685)) (node (lf 1318945) (lf 139101174472885) (lf 6510338139) (lf 3227973)) (node (lf 89464347826477860678582308) (lf 1614019) (lf 7047028777) (lf 3539325))) (node (node (node (lf 1220755) (lf 119860189937736) (lf 1220755) (lf 1220755)) (lf 3959840803) (lf 14832738501) (lf 1711436585126035516)) (node (lf 102815008776339) (lf 136901614280873) (lf 136904298930377) (lf 3522841)) (node (lf 1008911880453062808) (lf 69823216705583) (lf 140202833862875) (lf 3539285)) (node (lf 10994736874783114616866) (lf 5302198343) (lf 130307900137643) (lf 123155503644696))) (node (node (node (lf 117110136316053) (lf 1785946) (lf 117110136316053) (lf 117110136316053)) (lf 11437260579666835947558) (lf 14027448519) (lf 140203706269886)) (node (lf 10805813403) (lf 104466222637210) (lf 14698504347) (lf 3195179)) (node (lf 1315075283132653602) (lf 140200551866543) (lf 1585320401323032608) (lf 3440993)) (node (lf 7315234853) (lf 12101532530700077023240) (lf 138554371571884) (lf 128654135607336)))) (node (node (node (node (lf 13020446866) (lf 119858981978166) (lf 13020446866) (lf 13020446866)) (lf 91277957943850287122169894) (lf 58829979607107) (lf 1144045712696983758)) (node (node (lf 18143619768341) (lf 139653412798566) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023607) (lf 123709085556937) (lf 3227907)) (node (lf 6375858207) (lf 95507501207548606221221916) (lf 139103322218715) (lf 3522875)) (node (lf 127005338443943) (lf 12953559201) (lf 130857454854342) (lf 3391859))) (node (node (node (lf 148439304618014) (lf 139650460008506) (lf 148439304618014) (lf 148439304618014)) (lf 106114751783081) (lf 7315497035) (lf 8121024568)) (node (lf 7969822190145161576584) (lf 101717107974297) (lf 14832803989) (lf 3211535)) (node (lf 35736342732825) (lf 9298023808194401632412) (lf 8523620447) (lf 3342663)) (node (lf 101716168319113) (lf 1613893) (lf 136904835670185) (lf 3441023))) (node (node (node (lf 1220629) (lf 128656283091016) (lf 1220629) (lf 1220629)) (lf 11363464596172608782356) (lf 1695823) (lf 16980353213)) (node (lf 981871590655615122) (lf 136902151184537) (lf 1008925627771322520) (lf 3277083)) (node (lf 2886000675) (lf 96111964126363120197550110) (lf 140202699612319) (lf 3473751)) (node (lf 102816082649251) (lf 6912860231) (lf 129758144315562) (lf 138548666662936))) (node (node (node (lf 954862087519248530) (lf 138553095848026) (lf 954862087519248530) (lf 954862087519248530)) (lf 11437260579116744491030) (lf 14966972619) (lf 17114800353)) (node (lf 10805813397) (lf 1548349) (lf 53332555817037) (lf 3457327)) (node (lf 810742502202319010) (lf 7084410014100092207262) (lf 8302034753247350751392) (lf 3539297)) (node (lf 12684992683) (lf 119310502125705) (lf 7449960527) (lf 100067638165556)))) (node (node (node (node (lf 11275534473) (lf 128655075131446) (lf 11275534473) (lf 11275534473)) (lf 16040468655) (lf 129206509478091) (lf 1144045712428351662)) (node (node (lf 88520954929301) (lf 138555109113976) (lf 88520954929301) (lf 88520954929301)) (lf 35737953542185) (lf 123159329734856) (lf 3449251)) (node (lf 12819112095) (lf 139101174472891) (lf 139103053766813) (lf 3350935)) (node (lf 127005875298467) (lf 4765294659) (lf 130857387475110) (lf 3187075))) (node (node (node (lf 13825851550) (lf 123158187999296) (lf 13825851550) (lf 13825851550)) (lf 105564995944616) (lf 7315628109) (lf 16711884985)) (node (lf 50029859659795) (lf 136902151184567) (lf 22952001558) (lf 3326223)) (node (lf 10625612834976808796184) (lf 35738356244527) (lf 6376087631) (lf 3195211)) (node (lf 8560118009301034123428) (lf 112713432342723) (lf 59930565173291) (lf 92369177608216))) (node (node (node (lf 46732801155093) (lf 123159530176596) (lf 46732801155093) (lf 46732801155093)) (lf 103915996881045) (lf 7449747535) (lf 210015244632126)) (node (lf 4093878299) (lf 11584834534455804051498) (lf 1558297154291458074) (lf 3227941)) (node (lf 6644129827) (lf 106115691372719) (lf 1144037465621381278) (lf 3391835)) (node (lf 837765199746654370) (lf 127007486189767) (lf 8389501005) (lf 102265856147496))) (node (node (node (lf 3691192343) (lf 128657893703776) (lf 3691192343) (lf 3691192343)) (lf 104465954168998) (lf 16040845519) (lf 16980582593)) (node (lf 14832345237) (lf 33539064504365) (lf 68725718605901) (lf 3424565)) (node (lf 1368103) (lf 9371810785588483047582) (lf 7181459523) (lf 3457383)) (node (lf 12684992677) (lf 128106595131529) (lf 7449927727) (lf 116560312827956)))) (node (node (node (node (lf 147339658756124) (lf 109963645616186) (lf 147339658756124) (lf 147339658756124)) (lf 12819226791) (lf 120410416439491) (lf 1657385143260479536)) (node (lf 119307280507017) (lf 66524279119913) (lf 1794243) (lf 3383707)) (node (lf 12819095703) (lf 139100906021037) (lf 8265136760400524181660) (lf 3506497)) (node (lf 1035927981531660455) (lf 6644359235) (lf 7047274537) (lf 3416479))) (node (node (node (lf 1812127763) (lf 136352327729216) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 15906480331) (lf 208915598770268)) (node (lf 10404368998033204142098) (lf 106115288703145) (lf 136904298930389) (lf 3277077)) (node (lf 123708011454617) (lf 69823350956087) (lf 69825364451359) (lf 3375445)) (node (lf 8560118009301034107016) (lf 116561924366530) (lf 13355938164705535475754) (lf 105563317338136))) (node (node (node (lf 10182981059645553156114) (lf 136353669906516) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 103366241058964) (lf 6375989319) (lf 1720444884026638398)) (node (lf 6241394717) (lf 105016045559963) (lf 14832853147) (lf 3424553)) (node (lf 93469629776035) (lf 140200686117023) (lf 1585320401457348688) (lf 3342685)) (node (lf 3020251173) (lf 126457663250626) (lf 139104127639725) (lf 119858042454056))) (node (node (node (lf 87421443301523) (lf 1884262) (lf 87421443301523) (lf 87421443301523)) (lf 104465886920854) (lf 6510223439) (lf 139654890193088)) (node (lf 2214846491) (lf 68723570860061) (lf 53332555767837) (lf 3424567)) (node (lf 56628540153895) (lf 11806208975238779568176) (lf 56631493189671) (lf 3309933)) (node (lf 3288719403) (lf 7969930299079227113608) (lf 69826438291535) (lf 126455917625396))))) (node (node (node (node (node (lf 1335443) (lf 105565330604086) (lf 1335443) (lf 1335443)) (lf 7449468971) (lf 1663051) (lf 140203773485231)) (node (node (lf 100065759912082) (lf 128658296356966) (lf 100065759912082) (lf 100065759912082)) (lf 66524279136309) (lf 114912858317001) (lf 3187075)) (node (lf 4228112411) (lf 68723839311901) (lf 105180088500219139439820828) (lf 3391803)) (node (lf 100616656707747) (lf 12953575585) (lf 131407277777063) (lf 3457393))) (node (node (node (lf 385055) (lf 126456320278586) (lf 385055) (lf 385055)) (lf 4362477615) (lf 1053955576194228418) (lf 24831082546)) (node (lf 7969714099905612644488) (lf 66524279021593) (lf 186923151433748) (lf 3293453)) (node (lf 35736342749209) (lf 139100905971885) (lf 53332690034767) (lf 3342661)) (node (lf 89464347826477860678582280) (lf 13624729795) (lf 136904835915977) (lf 3359103))) (node (node (node (lf 10403111059) (lf 123158724870216) (lf 10403111059) (lf 10403111059)) (lf 3959840787) (lf 15906480325) (lf 1711436585126035516)) (node (lf 120409073901723) (lf 136901614280857) (lf 123709622395033) (lf 3162395)) (node (lf 2617548835) (lf 69823216705567) (lf 123710025195679) (lf 3359063)) (node (lf 102815948431523) (lf 6912811079) (lf 130857723322570) (lf 1245208))) (node (node (node (lf 117110136348821) (lf 126458467762266) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579666835947542) (lf 14966989007) (lf 17114833145)) (node (lf 10537361557) (lf 855787295844155546) (lf 999920078253801626) (lf 3244331)) (node (lf 99517145063587) (lf 140200551866527) (lf 15101305049) (lf 3473761)) (node (lf 7315365933) (lf 128106595147973) (lf 1957999) (lf 136350717116456)))) (node (node (node (node (lf 1122313) (lf 123157516910646) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 12175256455500821782594) (lf 1144045712696983726)) (node (node (lf 13745439023113) (lf 136355146301546) (lf 13745439023113) (lf 13745439023113)) (lf 31339772715033) (lf 114912791199944) (lf 3326211)) (node (lf 86441664369572614550798358) (lf 106115557187765) (lf 123709890977949) (lf 3277117)) (node (lf 127005875314855) (lf 12953460897) (lf 130857454854310) (lf 3424627))) (node (node (node (lf 1433759) (lf 109964048269376) (lf 1433759) (lf 1433759)) (lf 106114751766697) (lf 5436448837) (lf 991288)) (node (lf 7969822190145161560200) (lf 136901614297269) (lf 990910679573102740) (lf 3244303)) (node (lf 53328528777241) (lf 9298023808193998979228) (lf 6510338079) (lf 3424585)) (node (lf 128105521160357) (lf 46734143692867) (lf 128108541313192) (lf 3473791))) (node (node (node (lf 29138736029715) (lf 138551887888456) (lf 29138736029715) (lf 29138736029715)) (lf 11363446580124630417428) (lf 5436465227) (lf 139104060407996)) (node (lf 981886983818403986) (lf 136901614182553) (lf 1794139) (lf 3408159)) (node (lf 3422871587) (lf 106115691405495) (lf 1144037465621479630) (lf 3490135)) (node (lf 129204361715875) (lf 12027736546106405347394) (lf 130857655943338) (lf 139648178307096))) (node (node (node (lf 1237015) (lf 139652607492186) (lf 1237015) (lf 1237015)) (lf 105015777091751) (lf 16040714443) (lf 17114800321)) (node (lf 12684894365) (lf 35738222026805) (lf 68725987057755) (lf 3522863)) (node (lf 94569275629730) (lf 9371810785588751548590) (lf 7181492323) (lf 3359079)) (node (lf 15906218155) (lf 128107132035269) (lf 7449960495) (lf 102266661453876)))) (node (node (node (node (lf 13423018121) (lf 138550679928886) (lf 13423018121) (lf 13423018121)) (lf 11745452199) (lf 120410282221763) (lf 7449976913)) (node (node (lf 84122774184073) (lf 139654620758136) (lf 84122774184073) (lf 84122774184073)) (lf 35737953542169) (lf 1794261) (lf 3482023)) (node (lf 10671579287) (lf 103916399665325) (lf 139103053717709) (lf 3375425)) (node (lf 127005875364007) (lf 5033730115) (lf 1908841) (lf 3219847))) (node (node (node (lf 1204243) (lf 1572928) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 14027432139) (lf 136904835801273)) (node (lf 50031738740763) (lf 101717107875993) (lf 22951804950) (lf 3178773)) (node (lf 106113677910169) (lf 35738356244511) (lf 8523604059) (lf 3260747)) (node (lf 8560081976655523119240) (lf 117111747322053) (lf 61030076801099) (lf 98966247473176))) (node (node (node (lf 46732801187861) (lf 1736788) (lf 46732801187861) (lf 46732801187861)) (lf 103366442524836) (lf 5302214727) (lf 210015244501054)) (node (lf 6241361947) (lf 11584834534455804051482) (lf 1558296054712582170) (lf 3309861)) (node (lf 11208532131) (lf 106115691372703) (lf 1144036915530023070) (lf 3440987)) (node (lf 1053937981860438178) (lf 127007486173379) (lf 8389500973) (lf 105564391079976))) (node (node (node (lf 3691175955) (lf 136354475212896) (lf 3691175955) (lf 3691175955)) (lf 104465954168982) (lf 8781650092566125297862) (lf 16980385985)) (node (lf 14832607389) (lf 33539064504349) (lf 68725718605853) (lf 3506485)) (node (lf 30239321546787) (lf 1581121) (lf 7181459491) (lf 3359083)) (node (lf 15906218149) (lf 119311039013001) (lf 8523735119) (lf 119858847760436)))) (node (node (node (node (lf 1417373) (lf 116560715481146) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 129206509461699) (lf 1657385143260282928)) (node (lf 119307817394325) (lf 66524279119897) (lf 1794195) (lf 3178765)) (node (lf 14966579351) (lf 139100906021021) (lf 9298167940976811344028) (lf 3522881)) (node (lf 1035927981531652258) (lf 6644392003) (lf 57731273269289) (lf 3441021))) (node (node (node (lf 3422773267) (lf 138551351017536) (lf 3422773267) (lf 3422773267)) (lf 3959873587) (lf 14027432133) (lf 208915598770236)) (node (lf 102815008792731) (lf 106115288703129) (lf 136903762026697) (lf 3211543)) (node (lf 864779649745649816) (lf 69823350956079) (lf 8523604047) (lf 3391829)) (node (lf 1400875) (lf 116561924391109) (lf 13355938164705535279146) (lf 109961363914776))) (node (node (node (lf 99516071190675) (lf 138552693194836) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163456660) (lf 7449731143) (lf 17114718431)) (node (lf 4093878293) (lf 103916399583387) (lf 121510733373595) (lf 3457321)) (node (lf 1351717) (lf 105015911309487) (lf 1585320401457348640) (lf 3318163)) (node (lf 7315234859) (lf 1646665) (lf 138554371817676) (lf 123156577386536))) (node (node (node (lf 100615582834835) (lf 1917034) (lf 100615582834835) (lf 100615582834835)) (lf 1515577) (lf 53331750395977) (lf 139654889996480)) (node (lf 2214846487) (lf 35738221977645) (lf 68725987057741) (lf 3473719)) (node (lf 56628540137507) (lf 11806208975238779568160) (lf 13208364209916567371846) (lf 3285391)) (node (lf 3288719399) (lf 8560226109437932765320) (lf 140203773485287) (lf 128654940913716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21f244dc0e70049 0x1fc244ec8810b32 0x1fb244fc287051a 0x227e44f88070532) (w 0x201c450c2a30fa5 0x22962cc862a9147 0x1e7a453c16704b5 0x1ab401646958d2a)) (q (w 0x1a243cb86ac9153 0x604455c005005a 0xc0c31f48ad82fe 0x22c61a18654915f) (w 0x92459c30f05c9 0x15fa45ac5dd0bb6 0x1e5434f48b78ede 0x22e6002801d0d0a))) (q (q (w 0x1602342c6850009 0x1a2c35048bb8bd2 0x1a86356868b803a 0x1ab630386050069) (w 0x9245ec0c31169 0x17242e781f9087a 0xc7c18e8024917f 0x230e18f88b49183)) (q (w 0x32462c5130049 0x232624f88c7893a 0x932465c69d0e79 0xd2349c6930de6) (w 0xeca466c54d0a96 0xb435586870e46 0x23464658746919f 0x99a469c17d04c9)))) (q (q (q (w 0x51409148d580ea 0x236602684a691af 0x22b23bac7890ee9 0xd2456c07900ee) (w 0x21ca46dc36706ca 0x73417548dd8bd2 0x74c00648df9192 0x88401a48e18846)) (q (w 0x1e643d4877691c7 0x6242d485908eef 0x239e0e985ce91cb 0x1c8a471c47311c5) (w 0x103c1d987330f2a 0x92207c3970856 0x1ea43b743218642 0x8e417c824a8edf))) (q (q (w 0x1b343bf86e891d3 0x23ae15782788dd3 0x14d629a83cd0961 0x1eb2395c7910e55) (w 0x23be3a588ed8f26 0x1b8434cc6990e61 0x1c1634e87048dc3 0x13bc320473185aa)) (q (w 0x23ce3d487a691e3 0x1cfa47ac2c50c71 0x1dac37b48f78f3a 0x23e612787430def) (w 0x9da47dc2ab04f1 0x1e743cd48fd8552 0x1a5e34b86de8f37 0x9da36fc2f30c81))))) (q (q (q (q (w 0x117c32948ff855e 0x1e5c364445f8962 0x195c23086548d93 0x240e09083749203) (w 0x1b1a482c5ad11e9 0x1ea438b46c78f2a 0x23b432a46f98df2 0x1bce3ce86f291db)) (q (w 0x1c6222ac4550ca5 0x232c3d349078de6 0x242610e80349197 0x194c485c8f30ec1) (w 0x243e2968656921b 0x163a488c36305c9 0xd3c13b4913831e 0x245e34a8740922b))) (q (q (w 0x1b7234ac6950de9 0x17f432946dd8f26 0x246615786388bfb 0x1cfe39f879d0ec5) (w 0xb5a48dc4830ac5 0x1a4435a491d85f2 0xc3c12b4691805a 0x114e22984548d6b)) (q (w 0x1c4a22ac4890895 0xb41a686b10efe 0x247e3d487468e27 0x1d2a490c8d10961) (w 0x23bc258474b8f26 0xf1c296890f1247 0x249e19e8656924b 0x23cc3cc49298a5a)))) (q (q (q (w 0x24b619e86549257 0x1652497c343121d 0xa3431749318782 0x24d630480349267) (w 0x96249bc3d50b19 0x4f40564939864a 0x1454462413d8592 0x21242d287e0918b)) (q (w 0x24f622283bc9277 0x164249fc2b104e9 0x63c0dd49418326 0x1a743d388b09287) (w 0x96a4a2c6410f32 0xef2138c15704e2 0x1cca4a3c3a30872 0xce432c47338f2a))) (q (q (w 0x103420488b88cb3 0x252e02a824c9293 0x12c24a6c3030c81 0x1a1c342494f878e) (w 0x1a1e02a84a68d0b 0x12a234fc69f0039 0x14c12644a980aa 0x4ac19d838092a3)) (q (w 0x255611b826692a7 0x186c3c087a9116d 0x12da45bc3c70906 0xf0425b495780ea) (w 0x1a86350802c92b3 0x1bf2344c7970d11 0x189a476c26511da 0xccc133495b847e)))))) (q (q (q (q (q (w 0x17ec2c0495d80ea 0x2586241862292bf 0x95a4b1c4830c35 0x245c3224965855e) (w 0x194a322c4fb094e 0x17ec2bf49678a5a 0x1a6e34d871e92d3 0x164238fc1331235)) (q (w 0x6542ca491b832a 0x25b615c827892d7 0x32a4b7c3c107fd 0x17ac3294971893e) (w 0x25d648f86f092e7 0x18724bbc5250ab9 0x25d412649798456 0x1a743a384b492eb))) (q (q (w 0x12d24bdc73d00ea 0x4cc2af497d80ea 0x1a743b0855e92ff 0x1d409984b50e8e) (w 0x1d1e11581a68d3b 0x1e32490c921094d 0x1c024c0c7490f3a 0x18ba380c74f0ed6)) (q (w 0x1e4c3b94983854a 0x1bf24c2c7ad0ee7 0x261e3d686fd8f26 0x262619e892704ca) (w 0x16024c5c4830ab9 0x8dc125498d82fa 0x17a42b7857e931f 0x264e3cd87629323)))) (q (q (q (w 0x194a4cac55f0c82 0x266631e89979256 0x2ba4cdc92b0c81 0x1ea43c0499d80ca) (w 0x1dbc3cc47818f4e 0x1e9e2f886528edf 0x19024cfc91f0ec1 0x1ddc2de49a185f2)) (q (w 0x268e2e9863c8eef 0x18aa3b4c76b0ed1 0x1abc01649a58b42 0x99c45682648d5f) (w 0x1c00584a0934f 0x26a638082668943 0x1d4145897d067a 0x26b649186529357))) (q (q (w 0x26c62f889af878e 0x9324d9c3390ca9 0x1e1a37bc7430dee 0xf0425847438f12) (w 0x26d60c4858e8f0f 0x1d324dbc9850ca5 0xf1c258857f0eea 0x26ee3ba857e9373)) (q (w 0x1cba381c7210e05 0xb4431c472f8f26 0x26ee4dd87ae937b 0x194a361c7930d85) (w 0x1d3e3a7876b0f62 0x12923a0c7930e81 0x270631e89bf922e 0x129a311c22b0c45))))) (q (q (q (q (w 0x10404449c3811a 0x92a4e2c0ad015e 0x1dfc36049c78472 0x1b06016807b0d62) (w 0x272631389810961 0x1aaa4e5c3a3084d 0x26044be46ab8f2a 0xeac213495b92b6)) (q (w 0x8dc402498189ce 0xda401a49cd8472 0x27461f0855c939f 0x9923c6c78d0c4d) (w 0xa2411f89d38666 0x20a4179883a93ab 0x95c079806893af 0x174c30d49d984b6))) (q (q (w 0x276e24185e90b36 0xcae01080230655 0x27761c4838504e9 0x6be0d781ad0809) (w 0x277e28c85170049 0x26ee31289bb0ca9 0xd2c4f0c5410cad 0x190406d855e93c7)) (q (w 0x27963cf87650a02 0xdbe1b8802f06dd 0xdc6010801f0bc5 0x201a4f3c19504f9) (w 0x22c432a89e98672 0x8fc1a182d693d7 0x27be0c7827493db 0x1782394c7950e51)))) (q (q (q (w 0x17222efc5df0046 0x3a445f45e18ba2 0x1e0a4f8c2eb05c6 0x27d631f89f38f36) (w 0x47c01a49f78c3a 0x27ee0ab817093f3 0xb8a4fec5d310b5 0x15cc2c049ff83a6)) (q (w 0x23bc4be417f82fe 0x280e03a87c09403 0x2b2502c4ef0c79 0xb8a503c0130996) (w 0x4c0524a0982b6 0x10c073806c9417 0x1c963c88724941b 0x268a344c6890009))) (q (q (w 0x27d430d4a0f9256 0x19043cd874893eb 0x284e27788529423 0x3250ac5d30c7d) (w 0x14dc25840c5818a 0x743af86a6942f 0x28661d383d88d4f 0x93250dc0e10499)) (q (w 0x195a029c0530616 0x1902299c34b0a66 0x75a50ec5010616 0x10542e34a1f83de) (w 0x1aae355802c9443 0xb92511c1cb05c5 0x1e743bc4a258236 0x1bd63c986f48ef3))))))) (q (q (q (q (q (q (w 0x1dea513c013015d 0xa1446a477b8f12 0x108430085c69453 0x28b621085c69457) (w 0xcba517c0130159 0x3dc2908a318046 0x4cc14b837e9467 0x28de0f48232946b)) (q (w 0x5d44acc9590b25 0x10e44e54a3984d6 0x281e1678a069397 0x12346c68d0009) (w 0x1a9400e40058d1e 0x1a8e351801c8d1f 0xb200ec6a90039 0x1acc01646a58d62))) (q (q (w 0x43e367810e805b 0x832354c6ef0419 0x1e2c313420d8dda 0x189e3c786268d63) (w 0x1d62106c7890419 0x1c8436246b38ed6 0x1b3e390870c8d8b 0x1d4a354c7210d51)) (q (w 0x1ea435846ed8f52 0x1bbe3ce87068d63 0x1e32383c79d0ea9 0x1e4c313470d8f3a) (w 0x1b8e3ca86e28c4f 0x1ae2388c7950e21 0x1e5c37246b98f2e 0x1c863cb87348dcb)))) (q (q (q (w 0x1b5235dc7910d75 0x1e4434646d58f22 0x1cd63bf87368d1b 0x1a92347c77f0d1d) (w 0x1d7c01646a58efe 0x1638a8004805b 0x28da00ec7150039 0x13bc4104715841e)) (q (w 0x1be41be47379046 0xa240be82650ea7 0x5b23aac23f0666 0xa841c1416d83d6) (w 0x7bc2e747598266 0xa241be475f8b8e 0x169c31c476b8666 0x18f23c4c4bf0eff))) (q (q (w 0x7d40b747378e6e 0x1843c5c25b04b2 0x1e3e2d1862c8f1b 0x17920b6c15902d9) (w 0x1fea3c8c5c70ebe 0x1c3c647939342 0x1fe427787f68f1b 0x1cdc3c9863f05f2)) (q (w 0x1f0c03a880c8e6f 0x1e5e27788648f2b 0x1ea63c9879d90e2 0x1ee2410c5d310fd) (w 0x1ed251bc2a10512 0x28de51b87d30516 0x21d251dc5a31101 0xc42a748dd91ba))))) (q (q (q (q (w 0xbc2aa454f8aa6 0x28f623a86150aa7 0x28fe241801107c9 0x2012520c3430cad) (w 0x16ea521c81b124e 0x29044f44a458bd2 0xd0c40349e98cae 0x27a45214a478672)) (q (w 0x21d427788689487 0x257e2b7895e9493 0x292e3e489db0f7d 0x572526c1930b29) (w 0x12e2527c21b043e 0x11f435044b980ea 0x4a60948a518902 0xdf24f8c1d313e1))) (q (q (w 0x100a529c33305e6 0x992233c46708e2 0x14944374a55847e 0x14dc4314a5790f6) (w 0x20da52bca570a5a 0xa743f84a598672 0xa643e84a5b8fae 0x4d252dca5b0546)) (q (w 0x14944384a5d8da2 0x14944294a5f90ca 0x14943fb4a6190aa 0xf3c002872c94c7) (w 0x1a3c3694a6588ae 0x1eaa534c13514cf 0x29b65208a6b8e1a 0x1ca43428573079d)))) (q (q (q (w 0x1b2a537c3b30e46 0x10bc5374a718d1a 0x129c252805107c2 0x1c9a1f0c39d08a2) (w 0x1d52537c3b3000a 0xf842ae47558456 0x22e2539c7690962 0x1bc13b4a758172)) (q (w 0x29e614e862e94ef 0x29ee1a383450d41 0x194a53ec47307b1 0x15bc2fd870d0f56) (w 0x2a061a1826694ff 0x2f402d86bb0d95 0xdfc068803b01fa 0x2a0e12682d7146a))) (q (q (w 0x2a16115829506f9 0x28d4543c69b0f65 0x267c4c54a89921e 0x17c4486898a9517) (w 0x2a363b4855c921b 0x1d043a58a730c4d 0x1a7a539c7ad0f62 0x2132547c4110e66)) (q (w 0x5f44af4a918906 0x2a5611587589527 0xbd454bc1630495 0x2a6e115837c9533) (w 0x15723f3ca850fcd 0x2a76276847f88fe 0x2a7e0bd81791155 0x23e602a88f90d0d)))))) (q (q (q (q (q (w 0x1a2a54cc2391531 0x21ca550c4fd09f2 0x1b3c3d94aa38be2 0xbbc5414aa585ae) (w 0x1eb437a82390672 0x1ecc34d87ab0dde 0x2a9e09a85609507 0x71416c803b0179)) (q (w 0x592364c6c90dca 0x15c1264aa98daa 0x1ed2555c23905ee 0x4ac1bf4aad80ea) (w 0x241c1264aaf85de 0x157a483c055146a 0xad43dc4ab194d2 0x17ac43f4ab3859a))) (q (q (w 0x2f437481c4956b 0x2ade2f888388dd3 0x129a229c4530ab9 0xccc40c4ab98dee) (w 0xbbc4834abb9082 0x2af61aa8034920f 0x21d255fc15b03a9 0x14b425a4ac18bd6)) (q (w 0x2b162f887fc9587 0x17f2229c53108a5 0x117a298c53f1246 0x144253445f8a7e) (w 0x93402880bc8bfb 0x243a563c2391556 0xb5a564c79911e6 0x1e6437a8705158e)))) (q (q (q (w 0x1bc2565c2390f3e 0x1cc654c81df0e62 0x18fc28185050d3e 0x1aac3668acb1342) (w 0x2b2e11c82f90d4a 0x140c56386c70d3d 0x2aac54c89a105ae 0x1eac37a879b0dde)) (q (w 0xbe456589010f5a 0x1b3405e4aab8472 0x2a64126868f0076 0xf425a4ac78472) (w 0x2b3e0b088b8959b 0x20da568c9c71532 0x16d40e24ad3856a 0x2b560b182508b6b))) (q (q (w 0x11fa56bc0390969 0x1da42af447f89fe 0x8e43984ad98f46 0x287434a80528e63) (w 0x2b6e55486a280a7 0x141e283868f0eb5 0xb5c12686f50e11 0x1cc428380d701c2)) (q (w 0xbe44d0863f086a 0x41c56347098472 0x43429588a88e63 0x41401e80bc821b) (w 0x4d435586d08eb7 0x2b7e495865695bb 0x2b8627785291342 0x157c35580d914b9))))) (q (q (q (q (w 0x23425a4a5d88a6 0x13ec5094ae38abe 0xbcc099837e9427 0x2a02573c33915cb) (w 0xd144544a81847e 0x77c16a4ae9868e 0x1722575c2fb0c7e 0x8e44834aed837e)) (q (w 0x8e417b8950920f 0x2bbe37281c492a3 0x2202578c4350d15 0xbdc50d4af394f2) (w 0x1bbc38c42f78472 0x2bd60c882749437 0x165257bc39d0961 0x10c42af4af9832e))) (q (q (w 0x114c56e4afb8ac6 0x294455344538abe 0x2bf653c87e0954f 0x1362498c1751261) (w 0x6540064aff8e0e 0x2c0e05984d49603 0x1804582c6030069 0x2352584c595160f)) (q (w 0x3742b14b0b8686 0x2a0a586c4831316 0xbbc51a4a83852a 0x12045334b0f8672) (w 0x157c2ae80ff026a 0x2c0e2788b0294cf 0x1f8257ecafd1101 0x19d441b4b11853a)))) (q (q (q (w 0x8e417a8ad49627 0x2a0e541883685eb 0x195a56ac49b0019 0xbbc5424b158672) (w 0x254454c868a962f 0x1bb43b049518536 0x158c58681349633 0x1b4c5534b0d8906)) (q (w 0x2a8645486a51542 0x22a23bfc4cb0efd 0x14a42fc85eb0d92 0x240406981610212) (w 0x2a6416b86570caa 0x1bbc479824d138e 0x1c6c38c87170dea 0xbbc14a822b06fa))) (q (q (w 0x8e433a88370672 0x2a9e3f08afd1106 0x2ac05680ed0281 0x241e14b89069637) (w 0x1a7a58ec5f110f9 0x18fc35584ff0bae 0x14c17c879f1342 0xd141a382390536)) (q (w 0x13fc546870a963f 0x2ba452889510d92 0x9341a2834700a6 0x58454c82f90472) (w 0x21f2364c29b11d2 0x262c424470b8f12 0x2c863c3858c92a3 0x2c8e16c81610389)))))))) (q (q (q (q (q (q (q (w 0x8e406c80d104a2 0x1e6c3d44b258036 0x13bc4d047a98f56 0x26844c9855c964f) (w 0x294436484ef1653 0x14c58f86f51532 0xd141a382390536 0x195c32989730bee)) (q (w 0x2b4457b86268d93 0x9344d0804f09fe 0x1eac37a874b0f36 0xa6c02986c90f5a) (w 0x1f0a027c2f90472 0x2acc166834315c2 0x13fc2eb8a7a8d93 0xb4c4d08a1d0e6e))) (q (q (w 0x21143698b0c8e6f 0xd1c277870b0d4a 0x1cdc3d18769068a 0x1c2c4c588449567) (w 0x1c2e39b87a30ed2 0x189c269839f0821 0x2b72568c5610902 0x1b943908ad1164a)) (q (w 0x1da4559870b15d2 0x1e8c37a87050dda 0x8e439b879f0f32 0x13c364837705f2) (w 0x25cc57e8aa7092e 0x17dc32b8345068e 0x125c3d486530be2 0x165c31c404f954e)))) (q (q (q (w 0x13e296804e8d93 0x29645708a830cad 0x125c52b46e58946 0x13c29686e48e17) (w 0x1cc4591404f954e 0x1eac37a86ef11d2 0x17dc37586530f5a 0x174c2eb8a7b0d4e)) (q (w 0x268431f84ff09de 0xa6c029834505f2 0x15442b40538472 0x14c3cf86f5049a) (w 0x14e17c82390536 0x1b964d084fb10ad 0x140427f85f714f5 0xd1c2fb8aa08e63))) (q (q (w 0x1cde3298339068a 0x215c39b8057094d 0x194c3cf87410e62 0x1e8c3b4879911e6) (w 0x2b5c02d47318dca 0x13ec2fb8ae90d72 0x1cc400d82f514ba 0x1bd419c8345068e)) (q (w 0x23cc329879f0e96 0x1b943d187690f32 0x1a54126401b80a6 0x6e296801a80a7) (w 0x195c3d5879b0dc9 0x2a9c027801b0a5a 0x1e6c37d401b8fc2 0x22a42f58aee809f))))) (q (q (q (q (w 0x584084820705eb 0x21c2103c9010caa 0x1bd4126401b8036 0x16d60aa85b48d2b) (w 0x157a00dc01b1109 0x12c235cc13101c2 0x1da42b043c38786 0x6e00d87fa8ac3)) (q (w 0x5e62b981790b01 0xe02372c3571579 0x129a398c2a10266 0x1d043a5876915c6) (w 0x12d239bc7ad0f62 0x1ea63a587411386 0xbec4e1c5d70c7d 0x140417e864085f7))) (q (q (w 0x29ee1508ae694bb 0x1f9a53cca791129 0x2a6a3f3c83d05de 0x81c16a4a8385de) (w 0x23cc54c89c705ae 0x1c6438b86f50dde 0x1f9c17782078e36 0x296451d862d107a)) (q (w 0xa7414a883c8fcf 0x123e20d848e9537 0x195a33bc67714f1 0x29e619c8a83150e) (w 0x2a6c53c878f1079 0xbd608482f48f1f 0x19dc54d87e70f1d 0x1cea33bc2390036)))) (q (q (q (w 0x1c32242c485003a 0xec41f1473b8ade 0xd142fc865487c7 0x81e1038a828f1f) (w 0x221a33bc6770fc1 0x1f9e32989730be2 0x20f633b86790035 0x29e2541c74b129d)) (q (w 0x20f441b8a79852a 0x15d62ba88aa907b 0xce41778295040d 0x20f433c8673107e) (w 0x81e33b82390036 0x1f8233bc2971295 0x1b3c3d24207840e 0x1e6437684d2907b))) (q (q (w 0x24040848aca9297 0x1c1447982d70f1e 0x1e3a084c2f90472 0x8e45558ac7154a) (w 0x1ecc3c74a9b85f2 0xb5c34586cf1152 0xbec26884f509ee 0x14ec17c82391342)) (q (w 0x19e441b453d8a7a 0x296253cca790d9f 0x24ac3844aa18cf2 0x1c22552c53b1202) (w 0x58417a453d8a7a 0xb5416b878f0caa 0x1c1447988e91532 0x5863cf87990dea)))))) (q (q (q (q (q (w 0x8e42ac8aa50a7a 0x14ec55542f585f2 0x12da014c0290056 0x150454d453b8e96) (w 0x2684282850309e6 0x13cc084453d85ea 0x1bc429e41099342 0xa40b082f50212)) (q (w 0xa617a82f90472 0x2a8401482950d9d 0x81c00d8af314f2 0x4260a581648053) (w 0x5862fb83c51359 0x7760a481dd0389 0x2192103c0290fc1 0x15bc45d42f58a6e))) (q (q (w 0x63c15c81b88a7b 0x99c10482688de3 0xbe42798ab88e13 0x22ee15782748f1f) (w 0x9d402083610109 0x92a474c2af11d6 0xcec35549ad8c4a 0xe0a53cc2670e12)) (q (w 0x287a096c307025a 0x2a6617282e90432 0xbaa54dc2f30ea9 0x1bea550c2e503da) (w 0xe841ee46938d26 0x2a9e2758686954b 0x2aae19383290049 0x2ace1e583cd1155)))) (q (q (q (w 0x2af61d4846507b9 0x69c049837904d5 0x1d4434b86c50e06 0x167c00889570e9a) (w 0x24e0be8075078e 0xb1c0d3c06504b1 0x25f4468868684d7 0x1a5e35887988b3f)) (q (w 0xf62381c5ad0c71 0x23462c785950b4e 0x1a1c4abc73f0abd 0x242c4c54ac78266) (w 0x2a2e545894e9597 0x2bc05581130281 0x1544ba897c95a3 0x2b761e3899092eb))) (q (q (w 0x15b2570c22b0ed5 0x17c44fb4ae38c62 0x69611581a495d3 0xb9a34cc6990e39) (w 0xcf41324aef8236 0x2bde0e885c895e7 0x58257ec5251315 0x37c25341618a7e)) (q (w 0x3642534b0d81c6 0x2c36586837f01ba 0x10c621784310949 0x1992557c337155d) (w 0x1543c74b1f8a46 0x1a3c387830c8f1f 0x1c3e03c84b4861b 0x18f2101c2030d55))))) (q (q (q (q (w 0x2c41724b238a06 0x14a432b84d50662 0x270e18489c2964b 0x1652595c46b0b29) (w 0x14c31f4b2d8332 0x1a1c29b897a965f 0x15437b868692f7 0x1bd43cf894c8def)) (q (w 0xc0c02a84fb049a 0x2cce2d486389663 0x12c2089c1130111 0x2b3a29fc53f078a) (w 0x1e4133416382c6 0x2b3e11b82810676 0x262259ac30306f9 0x2b7c4a64b378a6e))) (q (q (w 0x2cd256fc4f30a6e 0x92c13281a38346 0x1ecc37a86fd0d36 0xcf411b82810f5a) (w 0xd941754b398606 0x8841ba4b3b83a2 0x2cfe10b85c8967b 0x26825a0c1d105d5)) (q (w 0x7841be4b4389f6 0x2a5a0f0c2ff0496 0x120c3104a9785fe 0x13cc2534b458456) (w 0x2d262798640968f 0x28e637e874b1471 0x1c3245cc0391171 0x7fc1be4b4b8486)))) (q (q (q (w 0x53c0a3824a83ff 0x7fe10481fe828f 0x27da104c79b0e31 0x66a5a6c22b0606) (w 0x84c1194b4f843a 0x40408186568427 0x18142a586648203 0x15c42b9868c8207)) (q (w 0x1bc62d486f096a3 0x12d25a9c4fb0949 0x14dc32b4b558a4a 0x2d6627d868696af) (w 0x12d25adc1330121 0x17ec32a4b5d8a6e 0x66c10f8b3e96bf 0x2d8629284b0967f))) (q (q (w 0x14dc4b94b63878e 0x2d9e08b808496cb 0x24257bc60315ed 0x117425a409180ea) (w 0xc0c323445d896e 0x2dae296855c96d3 0x96412e82c502dd 0x3ae07580cc96db)) (q (w 0x8ca5b7c1eb03a9 0x10e421241f383e6 0x2dce29b865296e3 0x12c25bac4470771) (w 0x8a43504395872a 0x96c02289d896ef 0x5f403a87c896f3 0x1aa5bdc26504ce))))))) (q (q (q (q (q (q (w 0x2af4200406b808a 0x4740424abd880a 0x157a5bec27504f2 0x2daa5bfc13109fa) (w 0x9925c0c48109f2 0x1b325c1c2370502 0x129a39ac4110e6a 0x15c5bf8b858e7e)) (q (w 0x18403380cc970f 0x2c061e98b009713 0x16325c5c3d30019 0x22a2580c58f1602) (w 0x195448081010402 0x11ec06d86a08403 0x36e23f855d0abe 0xc241a687110d3d))) (q (q (w 0x6342c7434d85f2 0x112407b802488f7 0x1ace35987b088ff 0x1c4616282c70029) (w 0x19042ea82fd0d3d 0x16a447a49018c7a 0x2e360fc802491eb 0x2e3e18b83190049)) (q (w 0x3cc5c64b9184ae 0x17325c6c25b04ae 0x286c16a4b9383a6 0x1dae199823f0ed6) (w 0x9da50dc00900d1 0x20a25a7c279169e 0x2e56402882d1526 0x10125cbc31b05c5)))) (q (q (q (w 0x1642552c403154a 0x29ac5ab4b9982ea 0x2e763cd89a29737 0x2e7e4ed84fb0f06) (w 0x27025d0c4fb1345 0xc0c12649c18ba6 0x2e9606482e89747 0x186432782ed06f9)) (q (w 0x78c1be46198ba2 0x96c02089d8974f 0x166c2b789b89753 0x2eae19e88d49373) (w 0x117a5d6c2f30c7d 0x27ba22fc91f11e6 0x150425a4baf8562 0x1a4c5d54bb180e6))) (q (q (w 0xa2c02a8303046e 0xdd40ad82ea9767 0x175c114861c976b 0x89e1138b76976f) (w 0x12925bbc2bb0c71 0x19021d8c5030762 0xc1e1838bb98a0a 0x42e32b810b0969)) (q (w 0x249a5ddc537129d 0x27ec0dd4bbd8a52 0x1d2c25a49fb837a 0x2f060ab816e977f) (w 0x5725e1c2bb0109 0x79c1c14bc582e6 0x13ec31e438383c6 0x2f264cd8654978f))))) (q (q (q (q (w 0xee2514c2371451 0x24fa5e5c4af0932 0x2c1ec4bcd86b2 0x2f4611b8268979f) (w 0x2f4e003815713b1 0x157a5eac5ad0809 0x289a58fc331163e 0x2f5e16184c100ca)) (q (w 0x17225ecc18704e9 0xc6c3274bdb83a6 0x2f7e0ac816e97bb 0x18fa5f0c33d1705) (w 0xb0c12d4be385f2 0xbcc5704be580ca 0x2cbe17c8b2e97cf 0x27645d48007169d))) (q (q (w 0x2fae1b1827497d3 0x10925f6c52d12e5 0x13bc2ae4bef8756 0xa044c74bf18a52) (w 0x9625f9c303131f 0x29525fac2ed009a 0x11c5b34bf78686 0x24de49b803496cf)) (q (w 0x2afa5b7c15916dd 0x77c2da4abf842e 0x16d62ff859483bf 0x25a256ec59b15b9) (w 0xe6c53249698ade 0x2a5e14a8a9694cb 0x25d2598c2971661 0x8e43c74975850a)))) (q (q (q (w 0x26e62f489b88f1f 0x24a103c249040d 0x194401440938512 0xd36185834c8053) (w 0x146e28d80210a3d 0x147e30680330c1d 0x2eaa306c23712e9 0x1944103460f8516)) (q (w 0xa60d08028840f 0x18f21a6c3030699 0x87c01a49759426 0x2fe600981ba9757) (w 0x273a5fdc0130379 0x47447149cf86d6 0x17442e3882097fb 0x30065cf887e97ff))) (q (q (w 0x1004201843f0779 0x2352602c3dd1807 0x56c0cd46938d26 0x2aa603c2b905d6) (w 0x5040a180ed0026 0x15414b8b5a9813 0x302e0c5827496b7 0x1242606c125140d)) (q (w 0x6d2231c463086e 0xfac22541b5844a 0x13cc43143e987d2 0x2b921f5ca1310aa) (w 0x1fbc509c28b0666 0x303e3f887ed0f6e 0x1482608c0470195 0x4741b64521803e)))))) (q (q (q (q (q (w 0x305634b863c9827 0x305e3f7823f0fd9 0x163a60cc92b1629 0x6240dc4c1b832e) (w 0x26cc4958bac983b 0xd0c11f826c983f 0xd0c11f89a884db 0x30860c980349353)) (q (w 0x8a6182822906f9 0x308e11081210069 0x18f2612c0c305d1 0x45c6084c2789e6) (w 0x30a630586649823 0x163a615c0090109 0xe9c2124c2d8b52 0x14b44d84c2f88d6))) (q (q (w 0x171c10d81d49863 0xcf432d41d58b9a 0x30d610f81989867 0x18aa512c1211449) (w 0x2ff42c74c37913a 0x139a5fec2790b22 0xb7401288c50836 0x172261cc31f063a)) (q (w 0x132c00a4c3b916a 0x30f62d383ff07f6 0xcb261fc2091759 0x310e0fa8c4181ee) (w 0x972316c28d0c59 0x7d40b84c4583ee 0x312607781a6988f 0x92625c3d50b25)))) (q (q (q (w 0xb8c17281cb0186 0x3ae08c80ea989b 0xc32627c2e905c6 0x13ac435430d83ce) (w 0x71c1714c5190ee 0x3340128119063a 0x9040bb8af298a7 0x79c5d341778512)) (q (w 0x31561a78274974f 0x230c0fc843d0bc9 0x1a8262bc8e70b92 0xc440124c598812) (w 0x46406643138626 0x73c01a4c5b85d2 0x163c53e8590839f 0x31760b3825694fb))) (q (q (w 0x23c262fc22b0e61 0x26dc4af4c618f36 0xda4614495f8bf6 0x2f360c78bcc936f) (w 0x51c07084351171 0x253445781e1049a 0x1e6c34d826504ce 0x1eac3d986f50dfa)) (q (w 0xa0411b86550f5a 0xa4c40341478606 0xa343dc41e1854a 0x18e20f0c1e10f7a) (w 0x99e2d684bf0572 0x3245cc31d1445 0x1d7c55f4a23893e 0x374578475f8b9e))))) (q (q (q (q (w 0x22bc4a681e30402 0x1e7c3d68b3506fe 0x51a06ec3030e36 0x51e19e857b0ae2) (w 0x135a0f1c3230641 0x63c13c420189e6 0xc8e15989148643 0x19921f1c43107c5)) (q (w 0x64056457b86c6 0x1824305803495e3 0x65c1b48274966b 0x119623283d898c7) (w 0x5ba632c79b1409 0x27640348c67803e 0x31ae1558c0a98d3 0x6ec0dc81f10465))) (q (q (w 0x2b94630871898db 0xaac1904c6185e6 0x31c6077813e98df 0x27ba639c22b13ed) (w 0x1b543514c758556 0x308e23a8c228dab 0xb9263bcbfd175d 0xac41904c79869e)) (q (w 0xd7c1b0803498f7 0x31fe181837e98fb 0x9ee1b5808104f5 0x9f2625c6091895) (w 0x6ca640c36b0106 0x16ac6254c83845a 0x321e15b827a990b 0xb5a644c36b0069)))) (q (q (q (w 0x28fc43c483d907a 0x7b40eb4a3f8f9a 0x322e08d82eb144a 0x1992646c5d31699) (w 0xffa2a4c36b0a92 0x8740cc4c8f928e 0x2ce0598a749923 0x97a30cc4e90c31)) (q (w 0x17fc3324a7582d6 0x30760b38c1c9927 0x325608b80470111 0xbaa64bc21d06e9) (w 0x309264cc11d022e 0x11242e34c25971e 0x327618f80249937 0x11da64fc497128d))) (q (q (w 0xef41dd843f07ce 0x2c3308c9f092e 0xb743274c9f8a96 0x23043274ca189ce) (w 0x2702650cca10826 0x13ec4384ca389f6 0x18ac4e0888e994b 0x23cc32b8884994f)) (q (w 0x32942524ca98e7a 0x1a2655c8571952 0x32b612b825d0586 0x2214657c52d10e1) (w 0x220c1988cab1963 0x15b41c3867c9957 0xfc421f8ca11956 0x327c00583bb077a))))))))) (q (q (q (q (q (q (q (q (w 0x32946534387875a 0x19f644188570b2e 0x19f432783150d01 0x251c5c983870a86) (w 0x220218acc9f075a 0x19f62cb83878c56 0x11da18ac4970629 0x21da340cb930a3e)) (q (w 0x3286447885d1946 0x328e43d8b5310c1 0x237632a890f11b9 0x2252653c62b1941) (w 0x19fa653cca70c56 0x2a4c4084cab869e 0x1dcc43f887d0fc2 0x32ac65186570f5a))) (q (q (w 0x21f2655c3311952 0x32aa659c87f0ade 0x21f2655c5230c76 0x257e442887f12be) (w 0x5cc16d815d02ea 0x32ac4418bdd0c9e 0x16b434085230a86 0x10fc5c983e70b4e)) (q (w 0xef44a383bb0046 0x327c00583ad0b2e 0x292c3e54315862a 0x327e29688729497) (w 0x3172655c2c504ad 0x125c18a4c5d858a 0x21fc2fd887c862b 0x69a65bc655196b)))) (q (q (q (w 0xf1c4b442bf857e 0x25a643f887d1092 0x193a65cc54b09cd 0x11d42e38ca7070a) (w 0xeb42cb84e70a86 0x840658cb906e6 0x251c003800b077a 0x329e18a80330062)) (q (w 0x18f4652cca510ad 0x328c32b87ab0f36 0x19d444188211952 0x148c2a184750b8e) (w 0x32e41b98ca709ce 0xef44a380210196 0x2c0038331075a 0xc5618a80330062))) (q (q (w 0x328e0f182a904ad 0x329e42d856f10b1 0x2ac05680ed00d9 0x1ffc56e87f29953) (w 0x8e448e4cbb8ffa 0xc5624b8314923b 0x209265ec0e70195 0x4642734cbf8036)) (q (w 0x198c2734cc18242 0x2852661c0070196 0x21fc441883705e6 0x1eac662c79b104a) (w 0xcc41aa88850cae 0x19f433c836f0ce6 0x171c2918cc30aaa 0xd4065822109ce))))) (q (q (q (q (w 0x251c6608021000e 0xd5618a800b077a 0x330e11082190b91 0x195c32a85f1193d) (w 0x2d7c4c28a92998f 0x1f8443e887f1022 0x19f42d688851993 0x332e1b2835f149a)) (q (w 0x139c06380350442 0x33365c983310b2e 0x4846118ccb0069 0xeec5c983e7199a) (w 0x2c1988597128e 0x57218ac355062a 0x125c18a4355839a 0x332e4108882862b))) (q (q (w 0x20da666c2390ff5 0xc0c3fd4ccf8456 0x1e6c31f8cd1906e 0xe841dd4cd38f56) (w 0x8c19643a187ce 0x10fc1df43e78042 0x208431f43bf87de 0x21465e80ae87df)) (q (w 0x328444a4cd5808e 0x32f60218cbc9943 0x1e2a18ac3151191 0x5f429e4cd78552) (w 0x2cb62d48b2c99b3 0x2212161c2c304b1 0x1840064cdb92d2 0x1fec143881099bb)))) (q (q (q (w 0x3386020800c99bf 0xa1e40c82871005 0xb5a671c03306d9 0x20e2672c23905de) (w 0x224a673c82f15ba 0x32f42734ce98ba6 0x328c154843904b6 0x328e2f888268553)) (q (w 0x1f5265ec49508ed 0x1fa25cac827172a 0x224440b888b1526 0x2d7e4c28b5e9527) (w 0x33ae40882930f8d 0x220a676c5a70c29 0x24f2677c79b0c7a 0xc5618a8cf1893a))) (q (q (w 0x1f82677cccb19dd 0x204441b8cf397ce 0x33d66778719104a 0x96267bc1690019) (w 0x125c18a4cf983c6 0x209436f8836862b 0x1fc267ec79f19f7 0x96a67fc2f905e6)) (q (w 0x2b744454d01855a 0x96a681c891109e 0x3dc12e4d058556 0xab403440f781ea) (w 0x1fd2683c25d04ae 0x342640f8861040e 0x1f3a685c50f0049 0x21844018841158e)))))) (q (q (q (q (q (w 0x108430a4d0d90f6 0x72c687c5c90b9a 0x72c2e64d119986 0x20dc4a687fa9a27) (w 0x345e2a184769a2b 0x20ba68cc2c104b1 0x303c3fc4d1b9316 0x20441998836981f)) (q (w 0x144449e4d1d904a 0x20a419c883a9a3f 0x348e2fd89b29a43 0x22c252cca591049) (w 0x222c44888170bf6 0x44c05548919056 0x2092089c0af0f1a 0x195c4088d258686))) (q (q (w 0x340c880349a4f 0x273460b4d2984ea 0x7260e485cc939b 0x203a60bc2f905b1) (w 0x2012695c8b10a5a 0x220a696c81b067a 0x33fc4124d2f994a 0x34ce0b582569a63)) (q (w 0x139c2b681110195 0x34de01786149a6b 0x217c40084a90f99 0x34e632988848953) (w 0x17c44138a411025 0x171c10d85cc9a77 0x73c23a84e69a7b 0x13ec43940cb8196)))) (q (q (q (w 0x34fe2a38d34839f 0x326a0c3331061 0x1f826a1c035149a 0x351630e8ccf999e) (w 0x23226a0cd411015 0x14f44394d47949e 0x253c4214d4990ea 0x1d43e24d4b90b2)) (q (w 0x353e11f89c89a9b 0x204a6a8c19104f9 0x1fe26a9c809129e 0x7126aac7f516a6) (w 0x71616c82d7040a 0x1f043ed8a951061 0xd46a8800c9aaf 0x356e4be87c89ab3))) (q (q (w 0x357616a81070179 0x194a6afc2ab04ad 0x45c2734d3b9a76 0xce441c4d61823e) (w 0x13ec40f4d63904e 0x20b26b2c82b1046 0x11c0064abb9576 0x34842fd8d62808f)) (q (w 0x348c41a4d218cae 0x2242691c8731046 0x194a448ca93130a 0x26ca4c2cb15156e) (w 0x174c4eb4a93950e 0xd24ebc6410c7a 0x253440d4d638102 0x359e3208cff0fde))))) (q (q (q (q (w 0x26ca4eac17d13a9 0x1b7a6b4c6df1256 0xb1c0344c199832 0xf9a6b5c25d04ae) (w 0x35b60108d6b0cde 0x73e42c81cf1115 0x34ba6b7c7830c39 0x33d44414d718cda)) (q (w 0x5640ab85cd1176 0x8c24f8d6d02de 0x26fc6b34cf59ae2 0x35c467a88571106) (w 0xeec4a385ad0cde 0xc5433e83ad077a 0x20dc54d8810937f 0x13c36f4cf58fc2))) (q (q (w 0x18cc5a74d6d93aa 0x35ce31982749ae3 0x19f24dfc497137d 0x35aa4dfc9bf0cce) (w 0x35840564d75893e 0x35de160838d138a 0x1fac4208a9b1031 0x32326bcc82d111a)) (q (w 0x1fbc40d88290be2 0x1f563ea8827105a 0x1f443f887550fd9 0x1f541038cff0ffa) (w 0x1dbc4d147d59af2 0x21043aa88188edf 0x20a6416888d0fd6 0x32363e98b17100d)))) (q (q (q (w 0x147c2a182230069 0x1c2e68d3f1a6a 0x35d40b7815902ae 0x8c01083e7046a) (w 0x19e449e8947077a 0xfc41df89bf062a 0x19f41dd85a70b5a 0x23cc3f388849a6b)) (q (w 0x171c44183ef0f32 0x95c2918a3d05da 0x22ec6b08bc10552 0xaa6160894711fe) (w 0x127c5b78d7713b1 0x35d61608d3d0b9a 0x23cc40888b11729 0x18fc3cf87990ee6))) (q (q (w 0x35d46658891196a 0xd0c6644b9585da 0x5642e688251022 0x22145ca825702de) (w 0x251c33f82a90582 0xc542cb8d350046 0xfc41de893d137e 0xeec2d385ad07ea)) (q (w 0x127c69442a98cfa 0x358460884e70a86 0x32a5cac63304ee 0x7542e6849f1a7e) (w 0x1f544484d358b8e 0x34d42cb8b95110a 0xefc49e89bf062a 0xef40118021128e))))))) (q (q (q (q (q (q (w 0xeec2d385ad07e2 0x19f433c82a90cfa 0x33b401880ca8fab 0x171c0ea85cd093e) (w 0x1f5465f40cb9a7a 0x19f41dd85ad0552 0x65c13a42a9937e 0x224610387fa8fab)) (q (w 0x33b64428b95904a 0x154a154c4970551 0x358404245538066 0x1dcc5618d489a6b) (w 0x22143f387ad0e96 0x139c2918a3d0ebe 0x22ec0378c1102ea 0x29646644a3d91fe))) (q (q (w 0x16b441485970196 0xeec2d38a3d0b4e 0x19cc4df83150b2e 0x10e419382ed0cea) (w 0x19f432783291556 0x32e24b82a91a3e 0xcac1dc85ad197d 0x193c33986750196)) (q (w 0x19f44df82a91a3e 0xaa65c9800c8197 0x31ca1aac3550069 0x224c67483b98bd2) (w 0x226444687eb1082 0x26fe0b388c89053 0x28f6063854709cd 0x1652608caf70069)))) (q (q (q (w 0x1e6c1f74d1f82b6 0x5d42c088830ee2 0x8d465a887d0446 0xb8c176830f1052) (w 0x147c68b8035039a 0x28f40068b931966 0x20a624f8bdd0cda 0x17a41158cef1add)) (q (w 0x1f8441b887f194a 0x33be665887d1106 0x352617181591ad5 0x2e4c6a4830f19dd) (w 0x16b42d38829001a 0xe8401080230cfa 0x165c1de83bb077e 0xc544a3849f17ba))) (q (q (w 0x28412b48298196 0x13244ec40a184ba 0x24f44144d498c6e 0x59c0c483549053) (w 0x35d619e88369adf 0xcf46644d779022 0x20a2664c811106e 0x74c1754829892e)) (q (w 0x35ee1818a149af3 0xcf44094d7d9072 0x8dc4084d7f9072 0x360e2d383ba9b03) (w 0x1dde2e987771429 0x2824271868106a9 0x24c3e7468185ca 0x1fac42888191082))))) (q (q (q (q (w 0x19bc6774093911a 0x199c33684970b2e 0x125c1dd85ad1b06 0x19e41974d858cfa) (w 0x32c18a8a3d0d02 0x841d08947077e 0x8c41485ad02e6 0x360c1dd800d077a)) (q (w 0x361424f84970cfa 0x204411b8d549b0f 0x2143a0862704ee 0xe3431f80af0f3e) (w 0x127c24b868105da 0x32d44cb46819966 0x148c442863f1aab 0x31c17284e705da))) (q (q (w 0xc54319867f0d02 0xe844a383bf0196 0x8403683f507e2 0xef401185ad02e6) (w 0x360c0068ccb1052 0x36146c38883093e 0xeb424b867d0776 0x9dc66488848743)) (q (w 0x5040578085077f 0x35841df468180da 0x19d431986730d02 0xc542cb8d850742) (w 0x844a38d83093e 0xeec2d683f507e2 0x125c1de88290cfa 0x125c24f89470552)))) (q (q (q (w 0x71c0ae40cb8196 0xe866108354862b 0xefe23884750b29 0xd41f8c0c705d5) (w 0x20a616f85cc8d03 0x308641d89271029 0x361601a8199077d 0x361e14682910fad)) (q (w 0x25f43de48a39146 0x20dc49388109b13 0x32e24e80ca9b17 0x194a610c9731841) (w 0x35ec41b4d219a42 0x202a6c6c87f0ff6 0x20ea6c7c80f09f6 0x11d43094ce799ce))) (q (q (w 0x364e15d8d349b23 0x212c40489d5105d 0x21c240ec81d0fb2 0x33ea6cac8491316) (w 0x36663d58d978f36 0x366e3ed817d1015 0x210a6cecb8f1ad5 0x2a826cfc8550906)) (q (w 0x2aac0504da189ba 0x291e5238aba8143 0x32e24b8cf10195 0xcba678c2c10f15) (w 0x8640eb4da383ea 0x14826d2c2e505d2 0x107401a45218046 0x369e1848640883b)))))) (q (q (q (q (q (w 0x341a685c50b1a15 0x7c55083170192 0x194c2f88d7e9a0f 0x8e416a4d7f8cae) (w 0x56c59f4da985f2 0x36ac0c88d0e9b57 0x15c42bf4d0f967e 0x36ae03f800c8aff)) (q (w 0x1a7a639c2f318e5 0x348a281c5050a06 0x1eba691cd210a5a 0x151c4c04dad8ef6) (w 0x2a4430d4daf8062 0x39409f4a9190ea 0x7ac5ef413f8222 0x2ee61858bb897bf))) (q (q (w 0x112a6d8c41b0895 0x14b441a4db38a16 0x36de555864e9b6b 0x327662688b91939) (w 0xd2626c3131899 0x921a8c35106a6 0x106c2e64c25984a 0x106c5c94db9984a)) (q (w 0x208c11c87f89b77 0xc740e582e89b7b 0x25c64b884e69b7f 0xb92065c0cb0895) (w 0x5646dc4dc18432 0x3bc12c4dc382de 0x74c0ae40ef81da 0x743ae85089b8b)))) (q (q (q (w 0x6160c28c828a13 0x193c16180631169 0x104c20b83dc8587 0x320e2968c328ebb) (w 0x12d25d2c1cb1749 0x17c0064dc794ce 0x372e67d88829b93 0x220a6e6cca519f5)) (q (w 0x33fc31f4d979b2e 0x37464f8800c9b9f 0x4cc0484dd386ca 0x375e4a7887c9bab) (w 0x21c44088dd50f8d 0x375c4244dd5906e 0xb542e88aec9baf 0xbcc3cd86ef175a))) (q (q (w 0x366c52a880a95db 0x1a1c4004d9b903e 0x11244b84dd990be 0x8bc1c84ddb8042) (w 0x377e08c86649bbb 0x33e264dc41b1935 0x47405642bd857a 0x7b41964cf9822a)) (q (w 0x10843c84de1917e 0x15be2b78a449bc7 0x1a24559810d0961 0x28b2086c5710ae6) (w 0xbc3084a2d8c0a 0x2aa43734a458062 0x2aa614c88368dcf 0x1a1c3dc4de58ff6))))) (q (q (q (q (w 0x1ba26f3c80b0fda 0xdf41bf81fd01fa 0x17740e4800c83fb 0x127c24e88c509b6) (w 0x1ba61b4866486ff 0x109a671c03119c5 0xccc41e4de988de 0x20f611f82f3175a)) (q (w 0x1e425d6c4fb1829 0x72264dc4db1936 0x72646284db0bba 0x2f42eb883d00f5) (w 0x1a2436586a30d7e 0x15c35885730d1a 0x1d043cc82390d0e 0xe417986410f3e))) (q (q (w 0x216c2fd886080f7 0x17ee65a888489b7 0x306235fc23f1049 0x37ae6528837195e) (w 0x1b26f6c1570019 0x130c089450f8a1e 0x299a089c065058e 0x1da456182fb14ba)) (q (w 0x1eac3d8874b0f36 0x32bc2f889670f5a 0xddc0458871194a 0x2fa40ab8b7c94bb) (w 0x127c24e800d14ba 0x25f46e34a5d8582 0x175c17e874b0ed2 0x26644a287ad0f62)))) (q (q (q (w 0x32bc40885f11482 0xddc52e8871194a 0x283c5f642fd9bd6 0x251643f8871194a) (w 0x21c46528caf1515 0xbf44124a0f9092 0xbf633e8a0f0b5a 0x22ec2f28a2d139d)) (q (w 0x9640ab816907ce 0x1d04253804d04b6 0x127467d800d0f3e 0x28b6157866f093e) (w 0x20443378a9b106d 0x215c3f08ca5145a 0x209417e867d110a 0x49405287c694bb))) (q (q (w 0x134007806f011e 0x129c1f284b70aca 0x1d04397874b0ed2 0x19bc67d879f0f46) (w 0x21c465283c70906 0xb14442884910ae 0x165c52e85ad001f 0x20da047c2fd0cfa)) (q (w 0x1f842f48c730cde 0x23c665859710fe 0xbf633e82fd110a 0x215c43f8b9f10e1) (w 0x19f417e85ad1092 0x2fa2047c825011e 0x22ec69481570102 0xbf615789cf11fe)))))))) (q (q (q (q (q (q (q (w 0xdca047c08f1105 0x22ec08e8a5d9986 0x20c2533cd0f11d6 0x204254dc7db18e6) (w 0x31cc3aa85d114ce 0x1f8433c883705e6 0x17c4412867d0b2e 0x80c16a4755910a)) (q (w 0x1dcc377869f0b0a 0x17543d687ab0a0a 0x26cc6b489bb0bae 0x20dc52c82f3183e) (w 0x19e4101c5f1104a 0xf1c4d881610a82 0x22143aa85ad1092 0x215c336867d0b2e))) (q (q (w 0x19f22c2c08f0cfa 0x307c36747558cda 0x1d5441288850bf6 0x23c33e85851996) (w 0x33843c5408f9106 0xcc45af853c8b0b 0x14f647588ff02ea 0x224a3aac19b1175)) (q (w 0x20924ddccb50bd2 0x125c0474b5f99ea 0x33d62f88884811f 0x37ae4418a0f1109) (w 0x1f32224c4490bc9 0xc469b4dd99bb2 0x37be2f888989a6f 0x80a6f8c08f19d9)))) (q (q (q (w 0x5864d881610a82 0x215c4248885078e 0x165c6f586791106 0x80e6f8867d0b5a) (w 0xf8c25b857100f5 0x1cbc3a58627094e 0x2a2c3cf852f0e82 0x20dc67d83c70472)) (q (w 0x21243fd8871194a 0x220c03dc857104a 0xcd408643e38b2e 0x1a6c0288b17155e) (w 0x1e943138ab90e96 0x33fc11c82950f3e 0x21c4652883719f6 0x215c41287e10ff6))) (q (q (w 0x19b41f188830b5a 0x19f404784cf0cde 0x2a0c3d6408f8406 0x33d44388967021b) (w 0x80e4248885195e 0x1d62047c497011d 0x21e43e68a3f0d32 0x1d4c5c143e38456)) (q (w 0x1cbe4fe8a9a8d33 0x1d4e141829b0f71 0x2df2047c08f10f9 0x2e3412c815700c6) (w 0x342ed88b50c96 0x19d424f849d14ce 0x5f4144898893fb 0x22146578811047e))))) (q (q (q (q (w 0x28fe41288370fc2 0x19d4319867313fa 0x2efa4fec67d011e 0x348c29e87ad00de) (w 0x14f6420883b1b6a 0x23ac0378ac310e1 0x1d2c3b9858102ea 0x32cc2cb89b30f5a)) (q (w 0x165c412853d110a 0x23c33989bb0cea 0x95a29ec9fd0cfa 0x19cc51f49bb83ee) (w 0x19f4047853d0cea 0x27f666089708a7b 0x26c251fcdb11b6d 0x19cc1014a67995e))) (q (q (w 0x14f629e887c8407 0x14f42d6820310f9 0x2212101c08f0cfa 0x80c676453d840e) (w 0x19d452c89248407 0x21f4424888510e2 0x19f410185ad011e 0x1f1c19c89068407)) (q (w 0x1fec442885710e2 0x80a483c837104a 0x80e33e808f0ce6 0x273a492c69b1aad) (w 0x18dc1fe4a9b8c0a 0x23c33382028c6f 0xb2c65f408f8cfa 0x306441c42038582)))) (q (q (q (w 0x209c445888d193e 0x366c37c8a7a955f 0x35043ed87c11062 0x2d6253dc85f10c2) (w 0xb3c4834ab9922e 0x348e55984b096b3 0x18e26cdc8d904b1 0x39c0344db5859e)) (q (w 0x37b44ec40438086 0x2df624f849d16fa 0x2aba6f5c1f50049 0x1a5406e41cf839e) (w 0x37234ac29700aa 0x27543da4aaf8c4e 0x1bf434d8ae70f72 0x20dc36f879f0f4a))) (q (q (w 0x35b43f54ae789f6 0x13ec57388411032 0x35b6265863895cf 0x283e4428a0f011e) (w 0x1f1c657873712cd 0x215c50784fb19ea 0x21c443e8883110a 0xb1c5738a7a941f)) (q (w 0x29ee13f82af058a 0x209453d8b5919d9 0x73c441820310e2 0x359a0e7ca0f0406) (w 0x2092101c4fb0d2e 0x80e42b8203199a 0x35b403d859b1091 0x20dc59887c7099e)))))) (q (q (q (q (q (w 0x215c10186250ff6 0x1ee438887d011e 0x1f1c16782bb16bd 0x1fec67f82390dee) (w 0x215c13f84fb104a 0x1ee03d887d10e2 0x1f1c5098b7d1021 0x1a6c4388837104a)) (q (w 0x80e6528cfb0f4a 0x21fc0078a2d16bd 0x132c4248add0b36 0x33ec3cf87730406) (w 0x18e443e8857194a 0x1ec0e78651011e 0xb145af887c801f 0x220c03d800f055e))) (q (q (w 0x1ef2007c1cf0cde 0xfea03dc281050a 0x33b20e7c3c108f2 0x2572101c2b9055e) (w 0x1a52312c23f0516 0x9b234ac2f30472 0xb543ad81df0302 0x1bf411f89ed0c4e)) (q (w 0x204410186388303 0x1a9c36686eb0302 0x175c28286ef0d1e 0x35a43d687ab0baa) (w 0x33d452c8655183e 0x23c267866d110a 0x209441b82f3001e 0x584442418190fa)))) (q (q (q (w 0x21242cd83c70cda 0x215c43e8181098a 0x220c0078679001e 0x58637c8624801f) (w 0x20c440587c115ca 0x20c43e0828b10aa 0x19920c0cd411016 0x2dbc2e6420399c6)) (q (w 0xa2c3db43c79a7a 0xce434a450580f6 0x1bde2648b768d2b 0x1a4e02a82850d25) (w 0x1f62284c4330a11 0x3a37cc59b0b3a 0x19d4483475b8cce 0x283e1578b7c92bb))) (q (q (w 0x20c43e086251015 0x28b66ad88129427 0x29ee40886250f8d 0x189403a8ac31069) (w 0x2b961678d6c95bb 0x3a573c75b1109 0x32fa4aec75b12ba 0x1d6c047895d15ca)) (q (w 0x29ee37e8a7a92bb 0x29ec3de8add100d 0x27ac3d6874b0dfa 0x1d2c6ad4a7b8be2) (w 0x331c64f88130f5a 0x30ca53dca4714f6 0x20142f8852d1402 0x209c411881b0f76))))) (q (q (q (q (w 0x1d6c33a8a0f14f6 0x1d6e007895d15ce 0x25743ad82c71ad9 0x26c4424408f811e) (w 0x23c43e8caf0eb7 0x3e007867315ce 0x22a2047c03b0389 0x4ac2af41c58be6)) (q (w 0x348a4aec52f0be7 0x129a095c12b0ab6 0x2fea2adc05709fa 0x1a5c4d04a7b8592) (w 0x11fa34bc23909f6 0xe8c5b8447f83f2 0x14161bb85048747 0x305a523c2d3148d))) (q (q (w 0x181c6e94add8472 0x2b9e11c8b2e95cb 0xa24bbc4eb12ed 0x13f45c340298492) (w 0x2cbe0178c8a89fb 0x33525acc1d318ad 0xf342984b5f822e 0x33e62980ce8a63)) (q (w 0x34fa34cc2810d31 0x167466c4b71947a 0x2cbe0908b2e970f 0x33a349c2370d25) (w 0xbec48040cf800e 0x2fee3288cbe9203 0x272260bc00f1101 0x110c24849c98796)))) (q (q (q (w 0x315e333888298a7 0x2b620a3c14715e5 0x1adc02c4ad98266 0x2dfc2af86850266) (w 0x129c1ca8247048a 0x1d2c313876916a6 0x1b7c3cf87a30e82 0x1c04312424589f6)) (q (w 0x1f1c408824792fa 0x322e3a58ac28e03 0x327e15c8bd91191 0x157401c843114dd) (w 0x2d4c253894f096a 0x1e8c3a0874b0ed2 0xbcc27d86410f3e 0x67a01cc5730ae2))) (q (q (w 0x8460de81b90422 0x3052218c23f14d9 0xa045574a6d846e 0x27c2557c237067a) (w 0x194c1988ccd8bce 0x301c13e4cd58cae 0x322c3b24c0784ee 0x112629084489917)) (q (w 0x20844ed840f0add 0x265c4a649db90fe 0x21f441b8caf19ea 0x21c4442885709f6) (w 0x12c456b8ab299b3 0x181447388c89567 0x108c2e74ce38842 0x108e30381d115ca))))))) (q (q (q (q (q (q (w 0x132c572c5ad1b69 0x14ac11d8ab299ff 0x32cc4ed86270056 0x2322015c74b10fa) (w 0x348e0638ab39af2 0x108e21180c91675 0x2cee46d8d23006a 0x1dec3b4895d0055)) (q (w 0x35ec3d087a30e86 0x338c59d402b90fe 0x1e7c01586449a7b 0x208443f8b691382) (w 0x21c465283031a7a 0x305c2678857106e 0x220a015c8830c52 0xae3fd802b19b2))) (q (q (w 0xa044d34cd98cce 0x18824d3c237067a 0x1d942b1865b06f2 0x157a1bcc7ad0f0a) (w 0x1a6c1c0412f825e 0x2ec43d984f9044e 0x196c14b8133158e 0x9dc26583310f8e)) (q (w 0x269c40882b90c72 0x16b403783cd0796 0x1d2c6eb8ac30962 0x13e627e887d0dfa) (w 0x196c4088331193d 0x13e627c87ad1866 0x1a142ec823d14fd 0x1766353869f0efa)))) (q (q (q (w 0x2a5c19f823d0255 0x2e042ec8ba70706 0x1da434d86210c3a 0x1ebc3d887b30e86) (w 0x12c40bc83cb0ca6 0x13f437a874b0ee6 0x4ae115859d052a 0x327419fcdbb1191)) (q (w 0x196c2e8887f0662 0x1e143d6861d17da 0x1f842ce822b0256 0x21c46578cf509f2) (w 0x215c442887d106e 0xac31d8629182e 0x2da2015c7fb19b2 0x120427f861b13e6))) (q (q (w 0xbc604412b8baa 0xa040a38aae8707 0x30c1754147846e 0x15fe1e5857e89f3) (w 0x12da2eccaa103ad 0x8ec537461d80ee 0xb9e26f82e68efb 0x2e3c01280c31b49)) (q (w 0x35ac6888dc289bf 0x317417480c3116a 0x74c003831b172e 0x21c43228882934f) (w 0x23244d3867e8c8b 0x34f43148c170056 0x33224d3c629182e 0x21f444287e10b3a))))) (q (q (q (q (w 0x1eb43a58dd6952f 0x224a5d3c65b155f 0x1eb446e888d1322 0x12dc3a6874b0eea) (w 0x18e423b85970782 0x138c03780990886 0x2f7421e833118fa 0x30945cb82e911d6)) (q (w 0x5a40ac8157118a 0xabc12b825916fa 0x305c18d89a70a3e 0x2a5c464802b0c52) (w 0x305c015831b18ba 0x1d3646489a70c52 0x1eac3cd8bc71105 0x332c65a852d0ca6))) (q (q (w 0x23764388857110a 0x21223a6c9a70e9a 0x21f443888831802 0xbac5b38cff1323) (w 0x305c1b188ff0cce 0x7ac6834c018c52 0xd8c6358c0103ae 0x1a72600c629182e)) (q (w 0x1f1c2b789db08b2 0x1e8426587430ef6 0x13ec32389c1120a 0x2044441887f1322) (w 0x332c43e883710e2 0x3096121868c93b7 0x199c26782ed13b5 0x276e4d3802b0e9a)))) (q (q (q (w 0x10c0a08a071321 0x369401080c7192a 0x32ac12c816b09be 0x1d343338c0113b6) (w 0xb144d38629182e 0xd8c5ec44df8056 0x137c62e89db1323 0x18a460b82c510ae)) (q (w 0x33ba26fc74d0056 0x21404c86390b2e 0x1e2c0cd8041005e 0x2fac26f89a70cce) (w 0x1d341b188ff055e 0x276e0158629182e 0x15ec31c84690195 0x152c20984dd0132))) (q (q (w 0xbf41758b9117d2 0x2c0ad815704e2 0x2fac47f89db000e 0x199c2ef82af06c6) (w 0x18a460b802b0e9a 0xee2015c4df134e 0x1f84441887f0b3a 0x1dba065c87d106e)) (q (w 0x220c43f8b8709f6 0x21f443888110fc2 0x137c4d3874d0cce 0x129a015c8570056) (w 0x82c1a642719196 0x259c487830d0202 0x27945e386410abe 0x1d2c3cd87650f5a)))))) (q (q (q (q (q (w 0x13ec2968ac30e92 0x31340378429110a 0x9841a782b5122a 0x406438837705a6) (w 0x259c3fd823714e5 0x204429684fb0be2 0x305c080888510fa 0x21c442b88830c52)) (q (w 0x305c69e802b0cea 0x19d401541018c52 0xac337810111ba 0xac33a88828203) (w 0x221467a896685fb 0x129c39e88f3069b 0x96402682fd09f6 0xb043148c17061e))) (q (q (w 0xac080885710e2 0xae015866f10fa 0x344a080c0530c81 0x7e419742e785ce) (w 0xee60fb817285fb 0x9d421082210c29 0x74c6878b930b92 0x1d360fa817289bf)) (q (w 0x23023b7c28112a9 0x1f42465c64f0896 0x302a46ec2810512 0x1e045a2495586be) (w 0x21fc42487e112e6 0x212a4d3c93b10e2 0x1be637c87e30b4a 0x202a3f1c2b90e05)))) (q (q (q (w 0x276e41887c10516 0x1f143fc82ef0ced 0x19de4118855106a 0x100c200843f0921) (w 0x2cc611b8b3097d3 0x7600e87270765 0x1c9e3e68b5b1001 0x20443e38b310ff5)) (q (w 0x2ae655c894c9663 0x1ee20b8c1710421 0x2ae627d87ed1572 0x290a5adcdc105d1) (w 0x62c0dd4c01930e 0x30ce0cf81ba9817 0x18f226dc4db10b1 0x7c2f24c4d9aaa))) (q (q (w 0x332c0654c6b8042 0x22ec010832e8197 0x34470815b1b5e 0x204685849d1a6a) (w 0xbac550849f05ca 0x31c0178361180e 0x15b421b8dae9543 0x3304247856c992b)) (q (w 0xba2247c1150062 0x288c4708c9f96b2 0x1274063849f1982 0x19cc6918c9b1957) (w 0xc401786150056 0x31c64a8a3c9937 0x24b665a892c992b 0x1e643b988f319ce))))) (q (q (q (q (w 0x8dc3fd4cd98f3e 0x1954677c7ad0c4e 0xba40ac83311ad6 0x105c010800d05ca) (w 0x13a424f8a3d1b5e 0x33641f7863d05da 0x20846598885196a 0x31c40888831936)) (q (w 0x326e01586731542 0x34a46ac82bb16cd 0x340c4578cba9a0f 0x1eac3b9879b19ce) (w 0x32ee65a86550f5a 0x61c5be85af0ded 0xaa417e88bb055e 0x35e44ff80c309ca))) (q (q (w 0x340e24f800d0056 0x16ba669ccd30ca9 0x1bdc689c2ed18ba 0xabc3cd8b7d0c7e) (w 0x221432a8cd30f56 0xaa42e785d10bce 0x340c1988c7d0842 0x127424f800d03a6)) (q (w 0x340e01586731106 0x61c3a186f90c35 0x7d41f783150f42 0x940e382e305da) (w 0x341c68b84790912 0x127c65a84e70186 0x9d21edc49d07b6 0x7340ad8c071786)))) (q (q (q (w 0x13741ed448985d6 0xf6e24f848909ca 0x1e6c37b8d1307dd 0x195415787ab16fa) (w 0x341ed83311976 0x221465a849d093e 0x326c681851f1996 0xf6e01586731106)) (q (w 0x1e644798d750ca9 0xaa42e888850c7e 0x27fc27285e705da 0x127c24e8d7913e2) (w 0x2d642728b5a8c37 0x186c59e83750b9e 0x127424f800d03a6 0x2a5a30dc8111106))) (q (q (w 0x35d465d88c918ba 0x221466c83ef05da 0xf6c408861b1996 0x326c01586731106) (w 0x1f3a1edc02b0cf2 0x19cc015461b8d26 0x1d6e3ad887c8def 0x3c1ed8523110a)) (q (w 0x127c0e688c687b7 0x200434987cc9787 0x186c4014c9b90be 0x30c6d1461b9032) (w 0x2eac17582e3036e 0x6de01780330436 0x2bcc13480750f79 0x32ee0fb8d9c84d3)))))))))) (q (q (q (q (q (w 0x18fa66cc0c305f9 0x2f7c6b5492b9256 0xb9417180c30192 0x11fc21e84e69a07) (w 0x368a689cb8f05ba 0xfea0b6c16d09f2 0x35f444343fb8eba 0x362440344f98ffa)) (q (w 0xbf468780ca8ebb 0x1fc24482ed0186 0x9dc550819b1412 0x1f8c15d867304ea) (w 0x36842b64489898a 0x4fc0cd8a09065e 0x214603827d0186 0xd42a1848b093e))) (q (q (w 0x1f8c24486731542 0xbb4065432f898a 0x2bd403f88c68197 0x341a244c2bb04ee) (w 0x74424e82eb0192 0xb8a064c02f0066 0x1f8c13e82170196 0x32e064802b098a)) (q (w 0x19cc065849f0109 0xf6c197802f0912 0x131457240cb8056 0x5b40ae432f8056) (w 0x127c46389ff03a6 0x32cc6778cb68913 0x22146ba848915eb 0x19cc408832f033a)))) (q (q (q (w 0xcbe06583db0056 0x27fc6bc8cd91725 0x108424f849d001a 0xac3398d23006a) (w 0x36bc4e583fa99b3 0x48c2b4856b09ce 0x151c063849f010e 0x345a1fdc4c50062)) (q (w 0x33be24583d1083a 0x326e41f833d1935 0x32d464d8d751791 0x29b44014bc99022) (w 0x15b42748bc91132 0x32cc40882ed18e2 0x342c2b64a6d9996 0xb94171813f038e))) (q (q (w 0x127c677800d14da 0xfec01a85430916 0x32c2628cd90a3e 0xac1ed832f0ce6) (w 0x6742448a96827f 0xac339813f0b5a 0x271209fc0cb07b6 0x4c1678aa50ad6)) (q (w 0x27c20cec4c50b5a 0x1274006816d149e 0x5b60e882e3093e 0x20dc43e81470ff5) (w 0x5b457a432f8dfa 0x20440ce88851aea 0x32c1ed802b0dee 0x5b609f802f0066))))) (q (q (q (q (w 0x1f1c6ba86930ff5 0xb8a1fdc81110ae 0x74406583fb05da 0x1226442816d027e) (w 0x24b437bc23714d5 0x1a22496c83f1002 0x90427c88a90796 0x2d2c5d8845d096e)) (q (w 0x1eac3a586270f36 0x35d403a8cb70f5a 0x1224659892d0f8e 0x204409f81fb110a) (w 0x32c015816d0ce6 0x220c66988848197 0x239c26f85e70ba2 0x220a09fc4211192))) (q (q (w 0x5b66658cb519a6 0xaa40e983b902b9 0x4fc24f88c904de 0xd4198849d0842) (w 0x221209fc36106be 0x19cc09f816d82da 0xac1ed84c50fc6 0x67209fc0cb0662)) (q (w 0xb3c67c83750066 0x12a20cec4c50026 0x1bec47b8dd90a12 0x326c514830105fe) (w 0x20fc40b88010f9a 0xc0c34941fb9132 0x210440c88030f9e 0x45464a42ff90c2)))) (w 0x5f447644898a8e 0x37bc46e82370953 0x20fc40b88010fd2 0x25bc88b1132))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(7,1121522765751025850),(13,1144037462735388731),(14,2804229396314603225116),(20,69822948220969),(21,1121522766086627540),(22,222656339492894),(28,309516143314092372867127189563),(33,116558635663509),(35,106663500800151),(39,3121463),(41,14056689230934203318292),(53,116560313385109),(61,864774695164502069),(71,52178243255081260601996605983754985491),(72,10330428913095199105044),(73,628943060571163441505410154622),(80,9335029894578506596505),(89,27505866598602031528951835),(98,873801142920011931),(100,75264303227118094164353199),(101,5152348602988403663673650790752436),(103,9335034398176925941915),(109,58488567355925535639224927048329166878),(110,126941897095516477280682037),(117,995415377235370130),(119,101167217778845),(123,121508182917277),(128,37782326334113491792052244),(129,1148547112294277310),(132,1315105519970877477),(133,1720563082667474975),(134,210563389702217),(135,125731753507048062728749078),(137,75263491403740715653734536),(148,29319439705384472763662361),(149,37782990615081070539317301),(150,96718677547953526690521113),(151,12986944728738600034329),(158,68010047216050380687458440),(159,5152348602988403663673650589393076),(163,93696437056135065898508341),(176,1445691218473705497),(177,22972025781609006702493714),(182,76776087758510871736123454),(184,4706088536082561941140490478174344),(187,11437553318590417281059),(188,13208364209916566904867),(191,13208364209916567019555),(192,554661217752659401508989337659),(194,58337459986447837324140680),(206,42208039755682815795715600149416059033),(209,6490680577825688097965428208623653),(210,89464347867014655371427876),(211,959370087072440473),(215,65289669010055928265121957),(218,8560118005452542083121),(219,2810219243509689133896737480422396232455233672),(226,1765472083737165854),(228,1139539913173852323),(231,8560262138234816569415),(234,8707921659766498492578),(238,1342130966160039973),(239,1342132618984276011),(240,864791194214801465),(241,112163139592373),(249,105565801291950),(253,345768759773886963690791091922936282169406),(254,29231214808626033813761762493379106538569716686866),(255,11806208974138999431207),(256,12765709898993914953754),(257,77077802650524625250238646),(259,92367500042293),(260,3121473),(262,128452426897000134244384806),(264,574473698252265855907775398024),(265,105565935509676),(275,2878034384807786692636),(276,11806479192865823457325),(290,309514632083017362537793937460),(291,423374103060602905),(307,1121513418693992617),(308,767580858404659458988239634470),(309,1121513417821560985),(310,11437553315291882373142),(312,210562651430932),(317,9408668240539762811033),(323,9371765743541136859193),(340,8707921659767035486354),(350,918840439003750548),(351,959372836119945369),(353,76473229051235223052034201),(371,4787230565081490412180596422189226),(378,14630772831),(379,11363613216609780801565),(381,208915598368813),(382,9298226471827102138524),(383,5152256983939336055995693985144894),(387,1711436583582310429),(390,32946032777861764011687964),(393,112163139592379),(394,842268249215500451),(400,1040432681274646678),(401,869297544701878422),(405,923343489412317364),(407,127247928881503720057053239),(415,1062978719374221499),(422,210023767400545),(424,113262651236539),(426,7600900822769125843102),(439,1144019871287689398),(440,15906717853),(444,1039908020453244319301531992129),(447,139103993307355),(449,4543794602070552273360911252856982),(451,2031720),(458,188022797148227),(464,8523323606392395554974),(465,119860593516741),(472,1531292598487588937),(476,130304208863397),(479,127008559980710),(481,188022797180995),(483,1062978718233215141),(493,9372067512210203246792),(496,102762347536947974739910709),(497,41875225503347320451060112248522899497),(499,1135019818925662394),(500,71334740848004541286244489),(501,1008926177526521949),(503,208922913775676),(504,986392784549527711),(509,64080152809053749156765756),(519,405366852450582597),(526,986399931912011934),(529,1148547112294113455),(536,572011035054530615),(548,1135037413259452628),(553,520009945263114716914978925390040601427992),(554,71334925383002021839847620),(558,22951878678),(559,27717001295),(561,15034097867),(562,114912388505794),(563,8560293671679284551816),(573,1071984270166581417),(575,15906611389),(578,29017208394613598349262876),(580,579423948580465091054539333791),(583,4766923396979321513162739130294431),(592,14631469219),(596,314470019238834525277763551273),(603,5152356030627643116660732501917758),(604,1540282754305286169),(621,9371999958215322099796),(638,3579091735398232530973),(641,1747465381138309164),(642,810731500172943415),(643,29017651170518961221894172),(647,68010231800608349406535826),(653,1135030266232520916),(655,139654017663206),(656,1135030266232471725),(664,8523669583),(665,1720444883153903647),(666,188023401308239),(669,28253405206),(670,139649251500085),(671,188025011822665),(676,1148548761964175519),(679,139653010940122),(681,139653010940079),(685,1531277205324603421),(688,15827743316089871400992),(695,1630362445917511754),(698,32342418481323986898894866),(701,1148548761762881719),(703,1612349146718330947),(706,7158165462447820128407),(719,3468402263756049391641),(730,1148547113099509926),(748,70729171052472615656767642),(751,16913375466),(752,130857655681133),(761,12986944728738600329247),(765,139653682085999),(766,1531274456545533971),(774,3468370724814762450969),(775,11437553318590417354777),(780,792358093796402129085296787512),(781,628928552723278128229940445244),(782,188021186420755),(785,13577290084189959888937),(786,1396151622572630041),(787,28253634610),(790,66527433334839),(795,616564567167862796102271443080),(802,9298167878845477650452),(812,14093884489946221781051),(827,6247536819142467168007055869739058),(830,2031849),(832,8080601750274177351850),(834,213859441066002),(835,1531274456545533977),(836,216058464321554),(837,216059135492124),(838,218257487577106),(839,220457182003228),(840,224855362748446),(841,3136225748696561000473),(842,38388006841624610099077145),(843,4612127424522888896565),(844,19647332235249081842532390),(845,3547457),(846,3579091739246523244569),(847,213310356422684),(848,2878034374362090684444),(849,217708402933788),(850,220457316237342),(851,222656205258780),(852,130870278536229392593797158),(853,213860246470686),(854,140203773485214),(855,217708537167902),(856,27716763698),(857,3137883),(858,869297544769216676),(860,12986944728736788094997),(861,3252501),(863,12482699315),(864,23576045938027306682605586),(865,3449113),(866,3547417),(867,3186971),(868,136903694680169),(871,16711950400),(874,161083554103324),(878,3449129),(879,1711436584052072507),(880,2695465),(881,3186987),(882,113262651236535),(883,1346600480524247074),(884,1148548761762848943),(886,3383643),(887,3416379),(888,9187518980837935972488),(889,3416373),(890,3449141),(891,210563053838389),(892,126457260343401),(894,3449143),(896,819738701373907003),(897,1121515067961442473),(898,3383611),(899,3416411),(900,11437233557518980341782),(901,139653010858079),(902,27985199154),(903,188022797033503),(904,136901614280841),(905,23576414949485369715179550),(906,12886352043),(911,12986944728737325260825),(912,3219787),(914,3252549),(915,5679698665209537801720185896837142),(916,3187015),(917,3252551),(919,4746608791865785890961614365687867),(920,96717644530288697490612249),(921,3187019),(922,10441334570166161858626),(923,14130642861308592693273),(925,229255355883570),(927,2892117),(928,3449173),(929,3481969),(931,89464347867014655371427848),(933,3449175),(934,103915929796773),(935,188574767890526),(937,819738698890780713),(938,616563659809334224336228516002),(940,96717644530287597978984473),(941,126457260007518),(942,12618437737611547885632),(943,1071985917487956135),(948,3514721),(949,19647258443769187041361961),(951,11437274093764252966934),(953,3449191),(954,3481959),(955,4612181473216847904810),(956,3416427),(957,3481963),(958,22972247214609230224318482),(959,1121523314298650777),(960,3137905),(963,22952861790),(964,1121523315104096440),(965,828761848514101396),(966,959367887847751827),(967,37782289553216984526004249),(968,1135037963753324746),(969,1711466822836650043),(970,981884784526180375),(971,119855156830301),(973,3416445),(974,123159933067357),(979,210015244574814),(980,15532581899011654688793),(1002,1040435979876753583),(1009,1121515067961434281),(1011,1720503715952058462),(1038,767592344971126034494074978376),(1040,15704498285),(1044,8707921659766699942043),(1054,4612172442925231693850),(1096,98967321829435),(1101,112161730027669),(1102,16644882537),(1103,864791196093849657),(1104,6715371514092491055158),(1105,864791195288543289),(1106,991335),(1107,828761848581218452),(1108,215509513912350),(1109,2877989338365145890834),(1110,3800380596242677555223),(1111,1711436585125814325),(1112,1720444884026351671),(1113,869299194237984922),(1114,139104127639708),(1115,33249445004553216240394313),(1116,1139539911093215405),(1117,1121500773102297254),(1118,9335119983616034562203),(1119,1071985916615409820),(1120,139101912670395),(1121,1139541013624758459),(1122,139103053766828),(1123,14698168466),(1124,1794210),(1125,76473265944734366996922555),(1126,140202699612334),(1127,23576857711881583510011934),(1128,9187550532426089906342),(1129,93695551328666912121307177),(1130,11437260579666835947545),(1131,4543809454630866704214562509619350),(1132,186926976696405),(1133,140201558532283),(1134,810740296265965623),(1135,986392784549568666),(1136,8670956114574864375954),(1137,131404995747998),(1138,1121523314097201315),(1139,1071985917487964323),(1140,75262532177552482250195093),(1141,1121496924677259414),(1142,38387453335714659312222246),(1143,3137879),(1144,1711436584387829820),(1145,3383679),(1146,1121523315305259177),(1147,3416405),(1148,27808430049859721188638745),(1149,824258248953872534),(1150,869299193969549462),(1151,1121500773102297238),(1152,1747605571018391611),(1153,9371950397727291392174),(1154,1121515067961417897),(1155,76775054641742661075501208),(1156,113262516822174),(1157,3137889),(1158,4685936918816468205641),(1159,210015244525630),(1160,1148521271623344282),(1161,1071984270166646953),(1162,869297544769233046),(1163,3121493),(1164,1121523865061089461),(1165,1044962120432017571),(1166,11585118262331840045082),(1167,3383639),(1168,423388948212531220),(1169,25703465030),(1170,1072120154173885306020161028156),(1171,1720444882952658999),(1172,1720444883153985591),(1173,210564866211900),(1175,1720444883153936439),(1176,130857386434599),(1177,8120705079),(1178,1148549312122568862),(1179,8781695141206379839646),(1180,1139516820946329748),(1181,13423149161),(1182,121510263562434),(1183,869299193969451174),(1184,1044962120431952035),(1185,70126220762173494508462216),(1186,1053965472335126653),(1187,14228742341),(1188,32342123319906909152313362),(1189,1715923141249425482),(1190,1711436584052072501),(1191,188023401332809),(1192,1585377026507522140),(1193,96717644530285399425548319),(1194,842274297670394025),(1195,1535780805556273184),(1196,12618644930687499812886),(1197,441404444488687641),(1198,1585320401322909727),(1199,9371999958208074203174),(1200,13577290084191100805168),(1201,13577299093589848760393),(1202,1121499673590669476),(1203,210015244632161),(1204,13208922725546103660648),(1205,1071983718196240547),(1206,1121496923871953046),(1207,8560226109437798056007),(1208,67103500542403732950991004),(1209,210015244607582),(1210,14020507397294648033377),(1211,1585320401255964752),(1212,13577299093589848498217),(1213,38386789383548337880735769),(1214,188022797033497),(1215,12986944728738600329241),(1216,70730351792736862132076698),(1217,8120705049),(1218,14094348405790032511035),(1219,3137847),(1220,38386863053415099488682022),(1221,1585320401457348681),(1222,108202919607636519910039593),(1223,11363487116369903132708),(1224,9408681751889541669027),(1225,3121505),(1226,4612122919274463854624),(1227,209465488818270),(1228,4686036005156035477596),(1229,210564866080828),(1230,65289853400927223680278664),(1231,2892119),(1232,1711436584052023349),(1233,208915598762076),(1234,991305),(1235,579423645610910691934163681345),(1236,12655038424156780027926),(1237,4685896368825018236953),(1238,11363640238757300838436),(1239,572017632728563785),(1240,69825901346889),(1241,1720444884026400827),(1242,1071984270166532259),(1243,1148544913472151727),(1244,58830785069129),(1245,1067456478129332397),(1246,616564265231515256430517354648),(1247,120408671330469),(1248,563008783468109892),(1249,208915598319661),(1250,65288783480752204265234568),(1251,11363464597822077575204),(1252,463924643997704242),(1253,128656686538949),(1254,102266796671027),(1255,140201558532279),(1256,106389051217826614434390085),(1257,93694149362606511313272870),(1258,11437445232199628939305),(1259,14020579443897663463516),(1260,7822248249101095469202),(1261,7822284278447064383545),(1262,106115557154982),(1263,139103053717676),(1264,210015244238879),(1265,210015244181535),(1266,1891580569482674205),(1267,1040435979809480854),(1268,14094177263506634293307),(1269,14094177263506634424379),(1270,11585127268431583174682),(1271,1040435979876753577),(1272,1071985916682657955),(1273,3121521),(1274,4612181473767006535740),(1275,4612181473767006371888),(1276,122609372348567),(1277,70124486750212318741995656),(1278,67103500542403733286764700),(1279,1058450378654703779),(1280,210562785402905),(1281,954846689523851287),(1282,1711436585126076507),(1283,9187383865151929393302),(1284,855787295844130979),(1285,60755311598650549368701076),(1286,116560313409685),(1287,9187464953586265792664),(1288,188574633525308),(1289,93699573304412208104112187),(1290,208915598762044),(1291,188025011920966),(1292,113263322398919),(1293,954870333856481429),(1294,1711436584387518493),(1295,1067481766225600674),(1296,1071986469458534605),(1297,14698430626),(1298,122608164495519),(1299,65289410679062857581273236),(1301,1062978720179642575),(1302,12618608874397388030046),(1303,65289410679062857581273238),(1304,9298082356639026282652),(1305,76170591772478738653487284),(1306,96717644530288698296016921),(1307,819747501359243321),(1308,1042417452724886877704731156502),(1309,16643858473),(1310,8302025745497400500383),(1311,626468995172720309192258781365),(1312,1720444882952609847),(1313,14094177265709348806750),(1314,131407344877727),(1315,1144019870682701883),(1316,8634085152667758051421),(1317,911194599560890415535616696344),(1318,1071983718196175011),(1319,131403384914083),(1320,3579033167161190498332),(1321,96718677547955176495046704),(1322,11437260581316170539046),(1323,139653010899039),(1324,105565599555647),(1325,864790095776915513),(1326,76775497467183221869854878),(1327,15034171487),(1328,1008926177526276180),(1329,981883681323606068),(1330,3763473600595984924690),(1331,123153825980489),(1332,22971951954095916701679640),(1335,2804229396314603143186),(1336,155585324793874),(1337,115758226319839991343521842),(1338,6936804533563641110676),(1339,104465954168855),(1340,963211045193030827897044484118),(1341,70125113998057619821199513),(1342,1044962120566325414),(1343,572015983461122098),(1344,11437553315291949621270),(1345,231454110629961),(1346,11806208975238779543593),(1347,3137857),(1348,38386973733882840616443929),(1349,463924094242095177),(1350,1932097572764876880),(1351,32039412254177979615510556),(1352,911194599339529463560217116776),(1353,1445725306756800571),(1354,11806353092076122742809),(1355,9371999958213980504232),(1356,8744810636617775857818),(1357,1148549312391143607),(1358,12986944728738533318729),(1359,31132717844412317951049746),(1360,5111783783781321715279837993033887),(1361,1035951068121260128),(1362,70126184012814281074090120),(1363,12544222869319833788441),(1364,105561236906037),(1365,139101912670389),(1366,756688303973269527),(1367,210571913396318),(1368,58487999441028388103494615459036364824),(1369,1058466321707524250),(1370,15704514671),(1371,1035933475935215680),(1372,450664581570134280069286731830),(1373,9371810782839703584831),(1374,8560325196876273451144),(1375,102266125508775),(1376,1053965466630742112),(1377,188025011970070),(1378,1035926878865449012),(1379,29319919527918514207105049),(1380,209465488711742),(1381,1724931989905834057),(1382,188022796804115),(1383,1396151622304178207),(1384,554662426678488025538321612936),(1385,136901614297152),(1386,14295777442),(1387,188022796754963),(1388,14056855885013754322969),(1389,2804103279580172009500),(1390,11585118260682169860122),(1391,38388006868657203382304821),(1392,11806208974139200823337),(1393,75264229467180991491211424),(1394,1121515067961319577),(1395,4612172439626495467540),(1396,38388006945228844958187568),(1397,114859537981652103437107245),(1398,1032513932520806920036964327474),(1399,8228103644170304176287),(1400,65289373785574160406356118),(1401,93696436785893249061896230),(1403,1062978720179380399),(1404,1071983718196240559),(1405,1585320401457225760),(1406,1585320401323122761),(1407,1878052727767515162),(1408,8781695141206379913362),(1409,12765583799854018551837),(1410,1076489519061647518),(1411,131407411994782),(1412,1058472919313989790),(1413,93696436758871651297673241),(1414,102770500966292360578662429),(1415,96718751479049958145302553),(1416,92367097372725),(1417,16980582464),(1418,1720444882952659003),(1419,11806208975238712434729),(1420,2892123),(1421,554662426678488026637833257096),(1422,15436079215),(1423,106394881037475003048124448),(1424,1540361930015563870),(1425,1711436585125978189),(1426,945890769034245210117151359067),(1427,14020088499305101877301),(1428,37782510954696409239478325),(1429,1071983718800384166),(1430,616566079247609626062098907298),(1431,1053964920901877919),(1432,55012766304948032235020353),(1433,1121523315305283753),(1434,140203773452446),(1435,38386752372950657231372326),(1436,115759333264081156944863273),(1437,1148547112294269115),(1438,9372022455321329320094),(1439,8707921675158453280930),(1440,1058450378587496602),(1441,14020088499304699224117),(1442,111225234156669792634282025),(1443,1531292598890307604),(1444,1711436583985127484),(1446,37782990633099316534091817),(1447,8486331036854419472534),(1448,218259971137554),(1449,1531292599292960836),(1450,188022998654998),(1451,210015244476478),(1452,1071985916615549091),(1453,103366643802266),(1454,188025011920918),(1455,65288857276735698156839048),(1456,188022998655046),(1457,1540287703919845449),(1458,210015244607579),(1459,10403119255),(1460,14020088505352482988085),(1461,1585336894333091920),(1462,9187325324954648723604),(1463,102266259726501),(1464,4564086920635569966909660834529426),(1465,210015244632155),(1466,130305551278274),(1467,1121523865061089433),(1468,954864288220348568),(1469,767592343199653063989620260905),(1470,8080628768573138313368),(1471,12986944728738130567197),(1472,1585336894333034573),(1473,11437274093764252966950),(1474,194069977014292),(1475,1612347497383387177),(1476,8043739782374401204373),(1477,1040442028197167250),(1478,1067465274222354596),(1479,112162871140533),(1480,918837140670292132),(1481,1062978718233223331),(1482,102266662355071),(1483,1139515171880214698),(1484,127558852591655),(1485,572011034853228594),(1486,229256563875932),(1487,4612167960218875633737),(1488,1711436585058967637),(1489,93091900089109639502118932),(1490,8670956106328527184019),(1491,8486403063658238951486),(1492,7822248249101095469207),(1493,131405465313438),(1494,4612172461069723934770),(1495,1040437629546848425),(1497,38388006841624609830641689),(1498,5152207464826607339253062608076954),(1499,13577366648683770683437),(1500,1711436583582212125),(1501,1540300898462031945),(1502,14093884482799194873911),(1503,28253601814),(1504,94569275646117),(1505,120409074032811),(1506,6641602579141110317219),(1507,1711436585126076501),(1509,8117540287063394943124),(1510,1148544911525994665),(1511,113263121064099),(1512,11437233557519181594646),(1513,7822248249101296885912),(1514,75263602201309745218134152),(1515,7859218298442515480729),(1516,855785096552456355),(1517,1071986469458370723),(1518,1139540462862295221),(1519,11476992165),(1520,11437553318590417379366),(1521,1711436585125765173),(1522,959366237774971033),(1523,11806479192865622122537),(1524,70125962651884296712274056),(1525,1148520721666203814),(1526,210015244607585),(1527,119860593524939),(1528,12987079853770187432016),(1529,11363757335096324431908),(1530,101167216959509),(1531,11437553315291949621286),(1532,70125113957525223174881433),(1533,1008908583193346175),(1534,8560329686730864517286),(1535,130855440719981),(1536,11474739607242592477278),(1537,70125667485961969869537416),(1538,574473699432992604957456220296),(1539,616563659809352239834249511062),(1540,4543794602070552273357612181078166),(1541,70124486763723117825433736),(1542,9187383865151459606561),(1543,6490925728341436736077993987776564),(1544,8707921675710759395486),(1545,7084410014100092207255),(1546,563009333626634290),(1547,1035948325047058552),(1548,4686035996358868475963),(1549,1071984270166646959),(1550,70126220762172394527023240),(1551,4686036005156035239995),(1552,14094366420192233250910),(1553,16040845503),(1554,1787965339641208866),(1555,1711436585126027349),(1556,1148544913472209071),(1557,107212988154007),(1558,1121527164602491046),(1559,119860459299015),(1560,69825901371465),(1561,4706088536082561923127191480320136),(1562,1076460377775333538),(1563,16644882553),(1564,76473229060259465408258235),(1565,1139541563380416668),(1566,75264155603631956639121576),(1567,1445724207110955067),(1568,9298154414233064259756),(1569,9298154414233064259749),(1570,1067456477927940244),(1571,103915929772194),(1572,7859141737248313286809),(1573,9408884439712907468966),(1574,70730646521755592515371100),(1575,8154442768665032343698),(1576,9150593986731289845845),(1577,130307161989326),(1578,869297544769233062),(1579,17114800252),(1580,264946674347497482404600463388),(1581,65893504672012992762839186),(1582,1121499673456353443),(1583,11806353092076256960537),(1584,309514329630070912962005499929),(1585,1148544910922014895),(1586,1878069771338784859),(1587,92370051023005),(1588,524942193923181557990164701330),(1589,16913375389),(1590,70124781916130796891324552),(1591,1040432131384615062),(1593,37782990633099316534140969),(1594,1040435979809628329),(1595,70126220802706441380372646),(1596,869298094726373530),(1597,1040437629076971670),(1598,113262516986039),(1599,96718677547956825762471968),(1600,1148518521434792083),(1601,14093884489946423107639),(1602,9408879922918737649830),(1603,9408663729243554046105),(1604,1148531167496429742),(1605,194072325922838),(1606,792339660297356359792320757813),(1607,70125519893996081396629640),(1608,860287595661549730),(1609,1148547113099706558),(1611,9371810785588482990238),(1612,102815747006615),(1614,9335110967619680190651),(1615,8781708627813925675162),(1616,76171477274747670279159876),(1617,1035930177400332346),(1618,123159530414173),(1619,1053968770869780564),(1620,534854176828936405283429826696),(1621,71939757227697406748352671),(1622,64080005230591513344573586),(1623,15033426015),(1624,17047486559),(1625,15705358435),(1627,1720503715952058430),(1628,9408830389920309264538),(1629,5050906838968482759243235243294866),(1630,589327166737026156099416948934),(1631,1144037463138140328),(1632,990912328102305951),(1633,129758144225455),(1634,1878139598783643834),(1635,1720501516526149694),(1636,70730646814520908402647144),(1637,16913350765),(1638,1058450378587398255),(1639,12886278193),(1640,105565196886077),(1641,58035080741394615360127038),(1642,14094370921041806483550),(1643,7121267470700773654676),(1645,13209012799739688190056),(1646,959373385405841557),(1647,100067638714425),(1648,106663500767381),(1649,1148547112294277307),(1650,11584848046354197815322),(1651,13208922725546104193088),(1652,1144042956669296749),(1653,100065759666233),(1654,139650460450984),(1655,589327468857800593664715899038),(1656,9187347842952517140628),(1657,11806672880635350573111),(1658,17046560871),(1659,873797845123375250),(1660,7969853728537095381128),(1661,1711473424000327772),(1662,1891617409095147612),(1663,136902687924377),(1664,824258248618221716),(1665,616560336075018552395773157544),(1666,824258248953856148),(1668,9371900854832117121108),(1669,123709890977964),(1670,5152286700545276938076911628435548),(1672,628944875251336105737189810349),(1673,71637046152928840081957045),(1674,1711473423597674588),(1676,1121502422705283220),(1677,106392851688461312272859200),(1678,105565600006207),(1679,1071983718196142243),(1680,115461049885357062149365854),(1681,1058466321707524255),(1682,102263104725047),(1683,1720477324451766366),(1684,62266837902639098355761298),(1685,115460680734267066616111163),(1686,7084387493899240202298),(1687,138553499222109),(1688,864793395117137981),(1689,846777897163530409),(1691,139654017630367),(1692,210023767457886),(1693,14094348402495188885598),(1696,7822284278442500808763),(1697,71939609590682877617750162),(1698,13577668421745044717672),(1699,131406337794212),(1700,616564567795124159898008715410),(1701,12618608890893283606612),(1702,1008889885857603607),(1703,441404445226917943),(1704,855784546259722390),(1705,12618608884295005880374),(1707,792345705295389363892958953532),(1710,52177918696913520918137652931048202258),(1711,846777347407683748),(1712,990912328102043799),(1713,927842140230459543),(1714,9298167936026860560442),(1715,14020390289414376366172),(1717,75263454537274165730443410),(1719,69823066983575850637877406),(1720,75264229489677545661284502),(1721,1121524413072072870),(1722,105561639608375),(1723,105565331120191),(1724,1058450378587398298),(1725,1711436585058705461),(1727,14094348405793723768926),(1728,12214247475),(1729,9187528014428355731650),(1730,69823694150352510267965598),(1731,864783495552507959),(1733,1720480622986649694),(1734,1711496514147614845),(1735,8265096208206829166646),(1736,1144045712696926382),(1737,616560638564781914630992879762),(1738,1585390227559268444),(1739,1878139595965022300),(1740,1724984222882439260),(1741,12544632748019657965653),(1743,1008922878185996369),(1744,995415926924337325),(1747,1711436584051974189),(1748,11585118262331840045098),(1749,873798943896707223),(1750,3137899),(1752,71335294317890093301997764),(1753,71334925378498971968291012),(1755,1139540462862434485),(1756,71335294313368899676373162),(1757,8707921669113622519971),(1758,1008908583192756275),(1759,1139539910891774106),(1761,584378731015118026148848926885),(1762,1058448727910678691),(1763,7140254960792178717244431379169304),(1764,873797844385079445),(1765,1711506409752313948),(1766,14020534418896909189245),(1767,14020390286112150356027),(1768,8781708631663558746258),(1770,84633072379160258322825236),(1771,188031925026910),(1773,71637046152936537535758494),(1774,58337681405931763935813792),(1775,1148548761762652315),(1776,76171108344352201986490524),(1777,9298230999068242993356),(1778,105565196853305),(1779,102766516906484831129141302),(1780,1076488967493869762),(1781,112162870960284),(1782,106663836426386)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ec17f8cd107f5 0xac2ac84cf0ce6 0xfee09f80cb0662 0x18f4197c32f0f3d) (w 0x13a468581cb0bc2 0xdd401886151956 0x174466144df910a 0x2adc19788ae89f3)) (q (w 0x137c27c8cd3158a 0x19cc40884b7110a 0x4fc1fd819d0662 0x4fe01583db0196) (w 0xcc409f867302d9 0x2412065c02b0196 0x32c01583db098a 0x105c2ef8db2827f))) (q (q (w 0xd469480c9076a 0x1fc04a8ae30a86 0x12345e08ba904b6 0x340c5c783170a16) (w 0x18e4339827504ee 0xac1ed84c5055e 0x23ac04a856c8193 0xba412c815709ba)) (q (w 0xaa40e98d1304ae 0x108424f8b7d1192 0xac2a182af093a 0x23a404a88ea82db) (w 0x96424f856d1bda 0x18f417684e904ae 0x32dc3d5879b07de 0x33bc4418885055e)))) (q (q (q (w 0x122c0b6851f1996 0xcc41af8c7d0a86 0x13143398aa10192 0x4fc065802b07b6) (w 0x5b62ce89788193 0x23cc0068ccd0ca9 0x35d431f8799093a 0xcfc2e888851022)) (q (w 0x2e3c54b8883093e 0x32c68182ed0636 0x28f20cec0c9027e 0xdd4685849f11c2) (w 0xaa66618d111b72 0x2cf41ba82190b9d 0xcbe285841b147a 0x179400f8ba51975))) (q (q (w 0x19cc154832f171e 0x3240ce8a970056 0xb8a064c0cb027e 0x19e406440cb841e) (w 0x2552007c00f0056 0x1e6c6c640c98572 0x2d9c13b413f8f56 0x83e0648034833b)) (q (w 0xaa62d682cf17f1 0xcbe25380550f8d 0x3e007866d0055 0xcfe2c784730b21) (w 0x16321edcda11189 0x321f7c46f08d6 0x16321fdc3d911ca 0xfea25bc5911756))))) (q (q (q (q (w 0x12c226fc49f093a 0x320a27cc885195e 0x137c00745099246 0x147e15c89ee89bf) (w 0x139a2a3c5dd0c9d 0x176c20d864f1052 0xfb40dd45e1993a 0x26ac3e348018c72)) (q (w 0x20a64428caf1022 0x1a4a284c52d0a11 0x1fe440787c5067a 0x1424405488b90f6) (w 0x1832470c85510c2 0x1fc440387bd0a5a 0x183641888351082 0x142644285091021))) (q (q (w 0xbb430688e11116 0x8546b782e30552 0x179c309802f1786 0x23940c483c10b1e) (w 0x127c2f0849d001a 0x3c28f84df0b52 0x22d40e582e68553 0x144c46088c50a2a)) (q (w 0xaa61ed82a885cf 0x221226fc829106d 0xfc2289c87f0bd6 0xfc62ca8d4302b6) (w 0x13944658b970771 0x184c46f8bc31a8e 0xf641dd800d07e2 0x127c1548493093a)))) (q (q (q (w 0x1a021dcc00f0bc2 0x14562c7819302b6 0xb8c18e8b9702e5 0x14543098bc31a8e) (w 0xee42d3849d001a 0xaa4007849f0bc2 0xee6560887a8553 0x350a154c3db0551)) (q (w 0x1a061ec85e1960a 0x37aa414cb0513e1 0x30c27282e30896 0x184c46f8bc31a8e) (w 0x3c00683bb07e2 0x163410f86129117 0xaa433f48e18b22 0x24b66918c108553))) (q (q (w 0x255644289451105 0x127c300849d1ba1 0x269e65789a69357 0x179c514c885106e) (w 0x3447289ab0b1a 0x28f6007849f0552 0x279c13a846f1b25 0x269a535c19512d6)) (q (w 0x183444289a78bd6 0x1b431880a710fe 0x2824176831f0282 0x28f447280190b2a) (w 0x26ac0068a6b0112 0xaa4018849f001e 0x2a866c087fa94db 0x18c405384df89be)))))) (q (q (q (q (q (w 0x139c0618a0d0282 0x239400c8a6d08de 0x345358089147a 0xaa4018849f001e) (w 0x28f418d8d02947b 0x127c006800f11ca 0xcfc3258a08947b 0x2bc13a84de8c97)) (q (w 0x162400c86310c66 0x504506864b0b52 0x340a26fc03106e2 0x139c26f831b18ba) (w 0x28f4232846b1196 0x26ac24f800d0776 0x2552232c00f0552 0x119400782a91356))) (q (q (w 0xb9c2244465893a 0xf6c4aa42e79456 0xaa4007846505ce 0xb9e173895487b7) (w 0x20dc65788dd1311 0x137e115869888cb 0x1fec408823708c9 0x19fa325c88508cb)) (q (w 0xef4223864b17ba 0x3453588e5187a 0x5d41ea849f093a 0x169c49b8469067e) (w 0x3c019803107b6 0x24f461e43bd8552 0xef4464800b11ca 0x169c1ea893708d2)))) (q (q (q (w 0xcc018800f07b6 0x20a446342a98552 0xef624f800f1a46 0x127c24983d91115) (w 0x19d41de85df093a 0xb2c0dd43db8552 0xc4c18883e902e6 0x237c17184e5061e)) (q (w 0x184c10a8d470436 0x169c47085150b16 0xef400685df07b6 0x19d424f800f093a) (w 0x19d44aa43118552 0x3c18889ab0627 0x112449643118552 0xc4400782a90cea))) (q (q (w 0xef418982a8877b 0xf6e1ea8c3c877b 0x19d418882e70779 0x235a154c00f0552) (w 0x22f417442e7810e 0x30e40e481d30c9e 0x16ec6d686548393 0x206426f87ea8623)) (q (w 0xc6c23288411006 0x6240ad82e905da 0x232463e833102ea 0x184a1dec00f0552) (w 0x31c1de43e98442 0xfa42c7890906a6 0xaa400788c90392 0x18344d3861a877b))))) (q (q (q (q (w 0x1b431880a710fe 0x215c176831f0636 0x47408a815b05d2 0x350c2ca8353018e) (w 0x16a42d3801907b2 0x31f40e483e9077a 0x3c24f88c90016 0x163a036c2a90662)) (q (w 0xef625b890911c6 0x3c1de83530cfd 0x36e2232c2a900da 0x5740fa81731a26) (w 0x31c1748b590b0e 0x1c15481d30d02 0x169c2d488c90016 0x1b44aa800f08ca))) (q (q (w 0x11960e382e880db 0x137e237846b12d5 0x16a42d385131451 0xc41ba8195067e) (w 0x3c0e4806d0066 0x72633a82a91192 0xaa6210860111cd 0x23240e4800f12aa)) (q (w 0x1424438406d80da 0x2ce432a41c9906e 0x203c5c187f88a13 0x8451845bb906a) (w 0x186e51989810c1b 0x327a325cd231051 0x74c32583bd018e 0x204434987c68d03)))) (q (q (q (w 0x29a349c8570ff6 0x1a4c264848f0a1e 0xcc400783fb0032 0x92a247c115023a) (w 0x1eb437a87fb1542 0x7ec0af82ff0caa 0x7ee0c48a0702ba 0x221440885090fc1)) (q (w 0x220c17fc7fb106e 0x131431c827f03f6 0x1c2ac84cf091e 0x45408e83310016) (w 0x2e3a0fdc00f077a 0x179c0fd8d131b76 0x31c17482ed0d02 0x74c1de836106a6))) (q (q (w 0x1b433988c90c96 0xc5c6e141fb801e 0x161c247815d1a26 0x31c17482ed16b2) (w 0x31f40e9800b000e 0x7ec2d385a90c96 0x1784007806d1192 0x2c0fd85a707b2)) (q (w 0x7ee00788c9000e 0x6da247cccf13ed 0x85452783e9035a 0x6b60c48c2d0c26) (w 0x220c0dbc51305fd 0x184c28a8b010662 0x6b43a683a1005e 0x2c47083d9000e))))))) (q (q (q (q (q (q (w 0x2dc44e58404835b 0x1c44285848d0742 0x6b45c7831904a6 0x131431c80070ce6) (w 0x2c0fd88e107b2 0x6b6007806d1192 0x163c10ac3e905c5 0x163a129c15702b2)) (q (w 0x31c30982e902b6 0x6b412983a1005e 0x6b646481fb001e 0x222c23c89f51105) (w 0x165468585e707d2 0x165c003815703ea 0x19cc0fd85df1996 0x6b42d383d900da))) (q (q (w 0xbb4464800b001e 0x3524285848884a7 0xcc444181b7171e 0xbc30983f112d6) (w 0x16a400382530742 0xf640fd806d0ce6 0x2c00781ad0b4e 0x8542ca41b79192)) (q (w 0xba210ac15702b2 0xbc06386131a3e 0xf640db82150742 0x7ec00781ad0b4e) (w 0x1b433c88c90016 0x6de15488c8835b 0x300c2b680a30029 0x13141ea848b0c72)))) (q (q (q (w 0x220c289848e8147 0x7ee49d82ed1996 0xbac50484dd0146 0x6240ca815b06ea) (w 0xcc0188673067e 0x3c03681ad036e 0xc52051c8c90016 0xba41ba81f5032a)) (q (w 0x342c26e81c71b42 0x7ee0fd8a08842b 0x30c27284550049 0x71e17182e5038e) (w 0x139c235846f0b29 0x71c3a6815d05be 0x169c2d4837503f6 0x28c2ef800b1b06))) (q (q (w 0x232410a8673036e 0x1b40d680310066 0x6546b941c7801e 0x4fe09f865483f7) (w 0x21044018b4d0fd5 0x144c4418ccb027e 0x19cc0e381fb0662 0x28c2d48597036e)) (q (w 0x3c03681ad1192 0x71e2098454827f 0x95c12c81691135 0xdd426f82af09ce) (w 0x4fc0e38b8f1a06 0x16a46c185df042a 0xcc01886730146 0x3c03681ad036e))))) (q (q (q (q (w 0x1b433c88c90016 0x138c0ca8bb480db 0xefc01980311192 0x163a051c06d001e) (w 0xbaa09fc2170436 0xf6452641698bb2 0xbac1de82210b4e 0x23420d6c035039a)) (q (w 0xbac6bc815b0c26 0x23240d6802f0242 0x1b4007849d09c6 0x11d42c640a38146) (w 0xcf440b41b788e2 0x19e405141c7907e 0x28e051867512aa 0x3c2a181ad1191))) (q (q (w 0x15520d6c4e3093a 0x127c0d6800d0552 0x1b400780a3093a 0x7ee4cd8652835b) (w 0x31c0908ab30145 0x5a2036c06d035a 0x1bf43b740a3805e 0x856336806c835b)) (q (w 0x94e30483d70b19 0x94c1de8c290069 0x94e036800f001a 0x29a16fc4cd1379) (w 0x29e0618a0d0282 0xbfe2738a3305d1 0x29c0a086350149 0xb7c17f80c3141a)))) (q (q (q (w 0x56c33383ef042a 0xcfc0c489370032 0x3c03686090112 0x35aa053c253006a) (w 0x213a16fc0c305ba 0xbfe41f87e907c6 0xdf218acd5710a9 0x1a6c41b83a1999e)) (q (w 0x9fc17f86470f4a 0xefe49d8ccb13b2 0x96c026864510ad 0x13a417683bf058e) (w 0x29c16f84e705d2 0x199c15483ef1996 0xcfc0ad81570312 0x24dc1e086650662))) (q (q (w 0x3c03686090b1a 0x29e10a8253006a 0x21c2129c3651851 0x220c42b88371662) (w 0x2b4021825905bf 0x6406182dd0282 0x6465482de8187 0x3be077814085bf)) (q (w 0x333c50a82090e61 0x21c443f87e10f8e 0xf0417682ff106e 0x55c0ac859505d2) (w 0xb7c07780ad13b2 0x18cc19880890186 0xaa433386650c62 0x6446480350c12)))))) (q (q (q (q (q (w 0x29c2cb85a90b4e 0x1b40078253093e 0x182c28a40a7842a 0x2002061c03511b6) (w 0xb1c3bf4209858a 0x3c06188c8842b 0x30e03680a70a96 0xd41ec860b1499)) (q (w 0x332c32242a98016 0xbfe12d804d10ae 0x30c2d382a91191 0x1b400780a70a96) (w 0x30e337806c814f 0x163a1b2c63318c5 0x65459a8beb0c66 0x3c06180a71192))) (q (q (w 0xd9c05140a780da 0xb1c17f40a3818e 0x56c18c88bb05ce 0xbac176861b02b2) (w 0x199c24f80a305ca 0x31c3378c930cda 0x29c018854d06ce 0x173a051c00f00da)) (q (w 0x31a43c540a78c06 0xfbc1d384b68187 0xae45fe89ee85ff 0x18046f143bf831e) (w 0xfa6301847a87c7 0x1fba1f8c3030495 0x303a22acdcf16d2 0x1e9437a869b1746)))) (q (q (q (w 0x11ae22a89cd0f3e 0x11ac40d8ae70fe1 0x1a6c1f88c0e88d7 0x27343cf87a50dea) (w 0x11d625f890487e3 0x4c40a4803b03f9 0xc0c63f8da9123a 0x8dc14080528263)) (q (w 0x9f2029c30316d2 0x262c3f941fd96ce 0x122e0c78c6c8913 0x317a101c6090405) (w 0x25e43f0416182c2 0x24ec67d87a10e86 0x12de1d3858c891f 0x1376408883d1049))) (q (q (w 0x1fa441581610f99 0x1eea0b0c879102e 0x303c1818a350262 0x1e941f887050d36) (w 0x11ac4388cfb0f32 0x6243048b2a8263 0xfc620e800d0552 0x20bc4048ae10fb1)) (q (w 0x11ae305847a883b 0xd6e614835b0d05 0x138e3f48979107d 0x2122284ccdf0c5d) (w 0x24cc41c450b8b42 0x145645787fa8a1f 0x220a2a1c5e910f9 0x29146ef454b8cd2))))) (q (q (q (q (w 0x168615682768a9b 0x204a2ecc5711391 0xe344e2450f8a1e 0x10bc2ae43898712) (w 0x2aac622442f8866 0xb2451744339b6e 0x333c3ac88368bc3 0x180e43887c70fc2)) (q (w 0x312a30dc3691aa1 0x253c4234645831e 0x11ec3f0464790e6 0x192e24b885688f7) (w 0x165c2d1860b08f5 0x30dc23dc8810c56 0x11aa349c8810d03 0xabc631446b8b52))) (q (q (w 0x120c6528b288e0b 0x209443887fb1106 0x1a623acc6671092 0x1fec667817505de) (w 0x20dc40883330b1e 0x21c46e787268d33 0x1d243a8879b0d8a 0x1bc25988370d8b)) (q (w 0x332c631827d0576 0xda42c986670782 0x20942358699032e 0x182c29187590b4e) (w 0x99449884b08e4f 0x220a3a8c6fd0e96 0x262c4b08b450c32 0x1c6c3b2878517ce)))) (q (q (q (w 0xa24199823f0ea2 0x21243f08ccf1022 0x11ac412883710e2 0x20da30cc7050c16) (w 0x854380c8250e02 0x1c1429186190ea3 0x3c051864b0e4e 0x24ea30cc693092e)) (q (w 0x1b14259472788d6 0x318c13e82bb00de 0x164c33383c11996 0x182c34c819706d2) (w 0x165c291846b106e 0x1d42235c857104a 0x28c291846b0e0a 0x125c00786190e4e))) (q (q (w 0x245c5a9446b8d26 0x207c0c0885e8c33 0xe601c82448303 0x12c42b783cd081d) (w 0x1e7c3d0874b0ef6 0x32842e98ba1173e 0x223c44a885d10ee 0x11ec34088890cd6)) (q (w 0x11ac2918497099e 0x2322122c46b0cde 0x18ac2cb858f0326 0xf3644082450c0e) (w 0x125c1e6862b182d 0xf3444e82450846 0x103e2d483e8879b 0x2bc2235caed0e31)))))))) (q (q (q (q (q (q (q (w 0x315c1e6447b8c62 0xccc2358be68adf 0x11ae40787df047e 0x107423c87871879) (w 0x2d4c4c5855d075a 0x1d043a587690d36 0x1b7c3cf87a30f4a 0x103c303846b09f6)) (q (w 0x20dc1798497001e 0xf34337864b104a 0x15bc29182450846 0x65c1b2858e881f) (w 0x103c24b800f0c0e 0x9164668245079a 0x22041b2c9331021 0x20dc1228c2906d2))) (q (q (w 0x118c64743cd8cd6 0x22041e68c36881f 0x107614688a0879b 0xd6e1e6824506b5) (w 0x30da1e6c52f0e1d 0xa3441b435b86b6 0xd6c44044239022 0x163c2d382a886b7)) (q (w 0x182c01780331192 0x30a410e8497001e 0x91424b835b001e 0xd6e28588808553) (w 0xcfa235ca3b0fc1 0xd6c315450b8312 0x192e09987be8adf 0x1a062d589b51191)))) (q (q (q (w 0x20da349c28d1021 0x117234cc88106ca 0x1176355868500ee 0x2ea404b81f30365) (w 0x63c6828d5f0556 0x63c642409798de 0x125c4df80968367 0x1b160c78c86812f)) (q (w 0x1eda2d0c0810b41 0x1ed2362ca5b0d8a 0x1b1463a82770102 0x9fc3328609006a) (w 0x1fec04b87e08d8b 0xaa431782990546 0x19ac44088370d32 0x16642874097986e))) (q (q (w 0x229443e450f8c56 0x1a0c04b88808b33 0x20dc15187e0812f 0xb6605e82d88cd7) (w 0x1a3422e80770e11 0x232222ec6a30d3e 0x1f1c2d58013183a 0x9fc14882930fc2)) (q (w 0x20444d2862f1092 0x2f3423542918a12 0x30dc04b82910c56 0x24cc41b40979102) (w 0xa4e6448c928523 0x2402284c15b0331 0x339217dc2fb0a06 0x199c04b45038dde))))) (q (q (q (q (w 0x91449a86648d07 0x25c24b800f0552 0x27f40728b5e8e13 0x1e7c6e540e589ce) (w 0x13a442b84a70e82 0x5740b98259009a 0x39429081d91882 0x18c4319801904f2)) (q (w 0x65426f833f185a 0x127424f8035001a 0x1984341800f048a 0xaa4384866f06da) (w 0x39624b80970146 0x3940ecc5a7126d 0x125c00782a90cc2 0xb7a072c709012e))) (q (q (w 0x18c43198cf913b2 0x642ca858d1bda 0x127424f83fb07b2 0x914332836b023a) (w 0xc43418497001e 0xb7e04b80e50cde 0x33143c1848f09c5 0xefa247c8371996)) (q (w 0x3dc6b547098b52 0x237437d8a5481ef 0x28c49d848e8e1f 0x1cbc42f448f8bce) (w 0x25e427d87de8e4f 0x20dc662878309c6 0x24ec2478d650e4e 0x179c24e849f07f6)))) (q (q (q (w 0x125c051800f05be 0x332c072866f0062 0x1fba16fc683012e 0x29521fdc8051706) (w 0x32343f6448f91ba 0x1bec38c83fb091e 0xf9c24844e39b2e 0xeb4026840504ba)) (q (w 0x1e7c3a084a5094e 0x27640b0863513ae 0x169c2718215002a 0x123a0b0c83710ae) (w 0x220c4088dcd009e 0x841f38d6b106e 0x5842748d651302 0x127c2c781751bda))) (q (q (w 0xcc41b58119093a 0x28c12286650d02 0x39433780310d06 0x125c00782df0b4e) (w 0x1374441404f812e 0x3c44c041619996 0x21c17381230042 0x33cc40840f18062)) (q (w 0x365c44188250e32 0x58405880f119fe 0x13c33082df048a 0x3943378837093e) (w 0x125c04b80a30d06 0x39634184971a5e 0x220c6e6853b0f3d 0x246c4f383c100de)))))) (q (q (q (q (q (w 0x13c33088c901ca 0x28c00782df0b4e 0x25c3378683092e 0x3c3378202809f) (w 0x4c2072c4970146 0x20dc43884fb146e 0x174444185e503b6 0x6042e489d90836)) (q (w 0x1c0ad81570ebe 0x18cc5968019015a 0x16d42c685a90c62 0x304c1b683d9022a) (w 0x16c415484cf01ca 0x28c649849d0662 0x3c02785ff0cde 0x1a0c24b8097048a))) (q (q (w 0x28ac6ed83e281cb 0x324c149836b0842 0x112455f85c881e3 0x123c40841318a42) (w 0x11520b0c6fd07f6 0x58644181610f3e 0x35946c78aed0e1d 0x273441b888302c2)) (q (w 0x7c0fc8d6b0146 0x55c2e485d10bca 0x106c24f818902b6 0x5d40988cc11446) (w 0xcc407285a70b1e 0x1a0c078836d093a 0x13c64985ff0cde 0x28c1548245001e)))) (q (q (q (w 0x1a62027c497012e 0x19c42a2860b0dd2 0x152c0274097809e 0x220404b8c3681cb) (w 0x13c3388836812f 0x9fc317413186ca 0xbac0b4815b17d6 0xd41b380c70262)) (q (w 0xb8465c40c7812e 0x59c2d5815d07e2 0x1514332850b0312 0x127c4648609009e) (w 0x227c45180970062 0x18242bd86710c5e 0x4c60278545018e 0x107400989a51011))) (q (q (w 0x4c4174161851a 0x58440389a51b0e 0x18bc13f81e1138a 0x19c409885690ace) (w 0x1514304857b0062 0x31e61b80c7009e 0x2c8a098c8a51071 0x322436241618baa)) (q (w 0xa9414c86710d26 0x152401a41698546 0x5a433886110a1e 0x5a602785450c5e) (w 0x18ac2cb89130fc1 0x19c42a286090406 0xa8c61b8169009e 0x31e06380970c5e))))) (q (q (q (q (w 0x13c3388291100d 0x1f5c15387bc82d3 0x1ef20c0cc750b42 0x296c14f818f04f6) (w 0x9fc1b581810fe2 0x168c48987d68303 0xd4304862b0b2e 0x13c33881690302)) (q (w 0x4c404b80c70c5e 0x22040278671018e 0x1d0c23c8622812f 0x5d42cb858e818f) (w 0x2bb437d89d30c5a 0x324c19885ff104a 0xa34072804f0a8a 0x19c459d88370d7e))) (q (q (w 0x39604b8811009e 0x39402786710a1d 0x324c1b4829281cb 0x5a630386e88263) (w 0x13c2a2813110f9 0x39604b80e5114a 0x151408180f106d9 0xcc6718031009e)) (q (w 0x13c338866910fa 0x2204452809701ca 0x3960518824812f 0x13a078cc730fc1) (w 0x2214027c0970cda 0x92c0d18af2812f 0x1e9437a86fd0d36 0xc0c19e894d01ba)))) (q (q (q (w 0x14ac1e484b08207 0x1b6436d8689005a 0x13bc34e402d8306 0x15644378a570263) (w 0x19c0fb80248303 0x21ba0c1c2591722 0x3c430887b12ee 0x68e3f18267098a)) (q (w 0xb1c2618c49015d 0x126456a41db80ce 0x80e09b8a0a83c3 0x2202122c3eb1105) (w 0x24044424b986e 0x61c0dc427b87ba 0x34148c08902ce 0xcc017827a8527))) (q (q (w 0x29d4012427b833e 0x100409d843f03c6 0xb240098a270806 0x6ec48483908533) (w 0xa8e019802f045a 0x6ec1c88273033d 0x13ac43642a78546 0x132c12542a987d6)) (q (w 0xd961f5864085bf 0x1d2c4328b5510e1 0xdb644183650f3e 0xed41e4c0490019) (w 0x16ac1648013183a 0x121c1ff43e385be 0x16421fdc3d507e3 0x341c883d30352))))))) (q (q (q (q (q (q (w 0xa8c01a807d023a 0x4c60e809b04be 0x26416f85ab0592 0x3424e836c84bf) (w 0x6ea151c06f00fa 0xfea0c6c18d045a 0xb7c2d5801307c6 0x63404c8035057a)) (q (w 0x4c16482df0b56 0xbb419282a28133 0x307404c803104be 0x131c26082df0b56) (w 0x9204cc2c90026 0x100421f81e31bba 0x289c1e980630806 0x1f408e8137001a))) (q (q (w 0xb240098c1d0132 0x244c044407d8b56 0xa64201805f08d2 0x63403e803507aa) (w 0x26416480130b56 0x9411782a680fb 0x78e67083b503c6 0xd4044822d1815)) (q (w 0x33840f1840107a2 0x17c03180950522 0x1f404c82c90026 0x59c0c5827a8113) (w 0x4c1168a7b0376 0x26414c807d0592 0x67c1c781ba812b 0xf44149800700fe)))) (q (q (q (w 0x289c14c8095006a 0x26416480130112 0x353c6b2407f80fa 0x295c40888571242) (w 0x193c659824b0cde 0x110c6b082e5078e 0xe9c012848d0882 0x10040b582550782)) (q (w 0x47467081e30422 0x4c0188aa5022e 0x1345eb807d0102 0x1fc09b8a2700c6) (w 0x3012044c0990592 0x4dc5eb80890016 0x264009807f0062 0xc94656407d80fa))) (q (q (w 0xaa4253407f82ce 0x2562d6867c8113 0x4ec513407d80fa 0x193a04cc2c900c6) (w 0xff42438c530882 0x25453d419f876a 0x9404ac16b045e 0x34192813d033e)) (q (w 0x17c032809900fe 0x4c164807d0156 0x78e1d4800c833f 0x17c032809900fe) (w 0x1f400982c90156 0x13c2aa407f833e 0x61401a419f8aa2 0x14944ab418582ce))))) (q (q (q (q (w 0x21744358c510112 0x846438889d0c56 0x2ac032804d027a 0x178409280130592) (w 0x30ca116c07f00fa 0x1f8c1c4838f18ba 0xb24009822d0b5a 0xcc03e85e1026e)) (q (w 0x5ac1178a7a845b 0xf542018487004a 0x26604c80130b56 0x4f4116802b0495) (w 0xb2403e80ab00ca 0x78a04cc0990026 0x178409b8099030a 0x4c16480ab00be))) (q (q (w 0x16b4108418580fa 0x63401a41e397d2 0x4dc00982c90b56 0x4de04c807d0bc2) (w 0x78c015867d17d1 0x1fc04c8185026e 0x17840268065024a 0xb2400980ab027a)) (q (w 0xed4006402b80fa 0x18c09d8a0a80ff 0xaa04cc07d0592 0xf441f8413785be) (w 0x21f209dc3b5006a 0x110c327413d869a 0x24e20c2c3250882 0xed41ff41e38592)))) (q (q (q (w 0x78c02f800d07a6 0x4c2d58c1d030a 0x25401281370592 0xd9442f41858132) (w 0x1e0c3a0879b0112 0xbb4665861f0f0a 0x1ad412b822503aa 0x4c2d58c1d14f6)) (q (w 0x21c404a81370592 0xac2608185098e 0xe441ae867a83c7 0x179c0f182550352) (w 0x4ec24e858d0b22 0x614164818d0996 0x11e426084c7081e 0x4dc2d583ff0886))) (q (q (w 0x26404a80250026 0x80c015809f009a 0x63403e800d0276 0xb2400985ab183a) (w 0x26404a8025026e 0x16ac60e807f1716 0x9409b82c90026 0x962015c099012a)) (q (w 0xe34164802b00be 0xb24015805f1416 0xc1e7402b80fa 0x1cb425a84b10d82) (w 0xfbc213407d8d22 0x16a404e8c6c80ff 0x256599818f0642 0x193455583b7095d)))))) (q (q (q (q (q (w 0x21c204cc26b00ca 0x27e42b886509d6 0x2d52097c4f1025d 0xcf43b7413780ea) (w 0x4ee3fc8835101e 0x6164f58d2d0ca9 0x249c19e81ad0f59 0x10b406a830c831b)) (q (w 0x20ca0d4c63d0c82 0x14dc0d6c80d067a 0x220a0f1c6550ca6 0x291c6964203968e) (w 0x46459e42119576 0x1f1a112c2e905c6 0x8b63d686fd0c1e 0x1a72117c5d10c7d))) (q (q (w 0x2804494424b89d6 0x97e3e382558a5a 0x127c006818914f9 0x104061427b893a) (w 0x65453e40418f16 0x208a061c49d1192 0x20d440787c50c4a 0xa4e5fe82748523)) (q (w 0x1f1a14ccd991485 0xbb40fd42a3826e 0x22140278864854f 0x17c429486528553) (w 0x1ec215ec8131032 0x13c40642c9951a 0xb7e29685251032 0x80426a84590821)))) (q (q (q (w 0x1642001c0030076 0x30fc5294201986a 0x23f40ca8040864b 0x22621a6c2c11176) (w 0x30ea1aec86109f6 0x1a721b6c01f0396 0x14dc4d843898a4a 0x2d7429b874e871f)) (q (w 0x1cc281810e874f 0x2dc09383370a72 0x43e27588f880e7 0x1a2a19bc4931b61) (w 0x14a458a43b582c2 0xf8e099856487a3 0xfbe53e83a90b21 0x1d8438388f31649))) (q (q (w 0x2f7c12b43f18ec6 0xff62338be887f7 0xbc08c81d7172d 0x19c2ed8a99019a) (w 0x34cc12c818300c2 0x18618d82c518ba 0x19c1ffcc5b172d 0x95c12c878d17be)) (q (w 0x4c5ea44018636 0x107667c83748807 0x100a210c4a71b3d 0x11042ae84210996) (w 0x75c1618025088a 0x2d6c5ef815903d6 0x19cc26a80b105d2 0x964031804d04ae))))) (q (q (q (q (w 0x1eb43a0831b058e 0x1ec43b487ab0e0e 0x69c051809e8807 0x1086339831b058e) (w 0x108420184a710a5 0x9643338a57009a 0xc6c0d380a30ce6 0x21c43d68741058e)) (q (w 0xd8406644038ce6 0x108618d8b9705d2 0x3ae07585a10199 0x3ac17283310cb5) (w 0xb0c20c85c70bce 0x2f7c06481d7116a 0x19cc3338a570806 0x7ac0128159001a))) (q (q (w 0x69c051805f0842 0xb1c12c806304ae 0x3ae33388850636 0xffa161c6671109) (w 0xdd417243ff8636 0x2f7a210c0cd16b6 0x100c32944279666 0x22d420c85c70bce)) (q (w 0x295c210802f03ae 0x19d433380eb0586 0x340f580250ce6 0x28c03183ff02b2) (w 0x96402f8257034e 0x2db202fc31b058e 0x1b2075c01f01ea 0x1a45b640f58a22)))) (q (q (q (w 0x3dc0ac81eb01d6 0x7ac256825c81d7 0x3d462780eb13be 0x3ae333805f0636) (w 0x7c0f7849707fd 0x12ba07ac0eb17ba 0x163c5528b8916ea 0xcc6298499092e)) (q (w 0x18d41128375192e 0x46415787110c66 0x1c7c42541eb85d2 0x2e220f7c7c910e6) (w 0x4640f58259092e 0x19cc18d8b9705d2 0x3ac5ee86670cea 0x75c10b81ba83d7))) (q (q (w 0x5c0ac8bdf0bb6 0x18c425f82570306 0x1c5402f831b0c6a 0x19c45a41598cea) (w 0x85c0ad8a1f16da 0x19c5e541838636 0x2a5a0ebc8b50bb6 0x1004319891914fa)) (q (w 0x75c24b80610932 0x75e5ee86670cea 0x5420086330809 0x111c221849700c2) (w 0x74c5b6406180be 0x18401285e300ce 0x7ac0ac818303ae 0x3d40758bdd0636))))))))) (q (q (q (q (q (q (q (q (w 0x173c019842480c3 0x464010837106ea 0xba411283ff0016 0x7dc5ef816f172e) (w 0x1b0c6ea40f58636 0x56652b8d7f0f5a 0x5be409825510e5 0xe9455e81590125)) (q (w 0x74c0cc858f001a 0xdc41748b5b0b86 0x9746b5804d0086 0x1c44319863501ea) (w 0xc6c13f82c5055e 0x199c33a867300be 0x18405180eb17ba 0x1f240b7888c8127))) (q (q (w 0x13ac1388b5681eb 0xe9a0acc25f101a 0x202c501816f8be2 0x1f3a0acc15910a6) (w 0x2064430886f0496 0x3d452b887102b2 0x3d20acc42701eb 0x56431883a90b1a)) (q (w 0x25da07ac3310146 0x21940acc7b10ed2 0x17c432d885710e2 0x5660ac8b568307) (w 0x21bc0d184eb1709 0x295c0c1886110f6 0x21640ac88728307 0x12540c1888d10ce)))) (q (q (q (w 0x153c23b818f08f2 0xd8410783a911d2 0x2f7c198800d01ea 0xb942e181d30b8a) (w 0x10c010837105d2 0x95c12c804d00d2 0x1840518b130126 0x17c18d80eb17ba)) (q (w 0xf3a02fc6670ce6 0xe6c365872b15fa 0x135426984510176 0x2dfc275897712ba) (w 0x1f2c34e881480c3 0x199c24b806c8127 0x3d6157825881d7 0x8c00f851d0865))) (q (q (w 0x1c339831b16da 0x17c02280eb00be 0x3ae0198374803f 0x7e02f849b003d) (w 0x81a02fcb731031 0x82c32b41598b52 0x191401a41838ca6 0x20ca0d1c36906d6)) (q (w 0x2d5a0ebc841009e 0x2d720f5c5371246 0x92e5ab820b91de 0x36a138c1570331) (w 0x36e29485330306 0xd218dc5971835 0x11ac0c781b31902 0x1d2c25841b386b6))))) (q (q (q (q (w 0x149468a879f06b7 0x220c432887109de 0xad4027866d0cce 0xdac041827711fe) (w 0x24ec58089370366 0x16341e089130636 0x18943e441b38b2e 0xc6e41388391026)) (q (w 0x21aa1d2ca570e01 0x7821ffc85d09e6 0x25f4408416782ce 0xcfc30944018f8e) (w 0xd4c17144038b1e 0x109e27988648843 0x1792219c63d1131 0x15c4386443f83ee))) (q (q (w 0x13bc4a58a048883 0x111e0e982e8888b 0x2d3c017811d0ea9 0x245c5a34449855e) (w 0x2fc222acc2708a3 0x218442a88531b3e 0x191c0448d4a88b3 0x2662233c74b0e82)) (q (w 0x19d428d44698a52 0x120c1f1448d8146 0x2bf44cf894e87c7 0x210c4298855091f) (w 0x218c56387c28923 0xeca24dc7f71066 0xe6405d86cb0e4a 0x12b6383870d09aa)))) (q (q (q (w 0x130611b8a731779 0x131e3f68ac70f71 0x1fc4403859f0f79 0x2ec227873489bb) (w 0x1cd2271c95d0aba 0x12c405d84ad078a 0x1d9437e874b159e 0x134c1cc842b09c6)) (q (w 0x1c1c11b870d09aa 0x23dc2ad85fd094a 0x146c333887114ae 0x20dc16980a309d2) (w 0x262c4284399891a 0x4945038d1b177a 0x1eac25a855f00de 0x295c1cc87490ec6))) (q (q (w 0x123428d866710e2 0x28c43280a309d2 0x134c5c084e28733 0x12942fe839509aa) (w 0x1d043a587070ed2 0x13f43d687ab0f62 0x163421d8c2e878b 0x17c2d485e70b8e)) (q (w 0x206440a83c5057a 0x21c41cc8807101a 0x192424684e905a6 0x28c28d866714ae) (w 0x16b4009817080bf 0x210c5c98dbf0efe 0x13544c584070162 0x1ec4383876909a6)))))) (q (q (q (q (q (w 0x218442d8bbd0f56 0x20c442a88531016 0x123400f84e900be 0x146c3338a570c92) (w 0x216202fc2cf0146 0x2c920b8c4910e12 0x2bf41e287630e0e 0x21cc433884b111a)) (q (w 0x2dca15eca5705a6 0x21441e283998be2 0x2112215c8711516 0xaf421588631516) (w 0x25215eca5705a6 0x2a2c41c4095859e 0x12b641a842b905e 0x33fc0b88095057a))) (q (q (w 0x1234274805f0192 0x146c3338a570c9a 0xe54537405f8146 0x1d2c3b484a51702) (w 0x1ec411e823b0e82 0x21445b28a7f0f5a 0x2d920b8ca8b108a 0x212c4468afd1216)) (q (w 0x295c438817110ce 0x5c4248885882e3 0x13a40648cff012a 0x146c3338a57091a) (w 0x31b204ac05f0146 0x5d403780ad0706 0x6342d680130996 0xa0411b8491166e)))) (q (q (q (w 0x214c405886110b2 0x5c61678a571062 0xba4171811906e9 0x20242608850847b) (w 0x130444642bd908a 0xaf454588671026 0x21c467f8a57095a 0x199c24684e902e2)) (q (w 0x5c604a80a30a36 0x1d8447989731109 0xaf441743759316 0x1234274887106ea) (w 0x28c28d866714ae 0x210c5658bec857b 0x1dfc15e885510c2 0x13a402f809502e2))) (q (q (w 0x28c28d866714ae 0x30343f9405f859e 0x12d44c5855f00de 0x1eb43d8874b0ed2) (w 0x2b1419889ee812b 0x2ef45b98b570fda 0x1fdc3f88803012a 0x13a4167805f0ff2)) (q (w 0x199c52b848d003e 0x157a02fc0a30a36 0x1fc404ac13307e2 0x5c63db87f90fee) (w 0xae44f785f10f91 0x2ada15ecac7098e 0xaf615e88070a3e 0xaf4130833d09b9))))) (q (q (q (q (w 0xaf65b98b570662 0x27441e2877d14fd 0x1ef41ca842f00c2 0x1a1c2fe84a50962) (w 0x1d043a587070ed2 0xaf43d687ab0f62 0x295c24d887105a6 0x214c04a87c080c3)) (q (w 0x5c4030883110aa 0x13a452b805f1a1a 0x1934333848d003e 0x254202fc0a30a36) (w 0x2563d880618ed2 0x1e6c1018bf51691 0x5c63b287630e82 0x84c11082090b25))) (q (q (w 0x2ea408e816b06e6 0x16b46378c75031e 0xf745f44209842a 0x281c0048c090062) (w 0x132c00985ad1952 0xc40198372857b 0xe0e1af8b4086eb 0x10921e2c6f7124d)) (q (w 0xf762e485cf087a 0xfc62e4846f0b99 0x92a075c03101d5 0xc1c1da448d80ea) (w 0xed638d879f0452 0x18e424dc4c50cfd 0x18f2256c5ab0572 0x11cc30944c19296)))) (q (q (q (w 0x11ce003891b1602 0x29f2263c99315f9 0x11c44fc44f18016 0x2c1d581d489fb) (w 0x2d143c089b283ab 0x143e03783a68a07 0x20ba28ec5a51689 0x149454545218c96)) (q (w 0xa3c4d4897c8a57 0x13c401453980ea 0x2c5229dca630a5a 0x113c24242c98592) (w 0x157c094855c889f 0xf4454387308253 0x8042c643d18672 0x1c340a785828403))) (q (q (w 0x32c11844858ae6 0x32c0f482e28197 0x329c4ad40cb8722 0x320f4c81f1016) (w 0x2b1c3e440838106 0xe4629b88848463 0x86457c8a19014d 0x8662058c58814f)) (q (w 0x219c4398aa70ff9 0x1ec3f8440b8f92 0x1cfc1f1407b8a0a 0x21cc425840b09d6) (w 0x20e43e4886710b2 0x14160c48c2c87c7 0x88c0ae81f10469 0x88e4c98b4882bb))))))) (q (q (q (q (q (q (w 0x8d62eb830515d1 0x21c2228c4511299 0xa5408145458cf2 0x37a401782fe8207) (w 0x1fa17fc46f0c26 0x32fa03fc2ff096e 0xbfe24b804f00da 0x7e433986331376)) (q (w 0x10f403f85a90bc6 0x7e624b800f009e 0x1ecc25bc69b0c05 0x16542f38885030a) (w 0x96c0ab8b7d07b2 0x105c2098069001a 0x1b417f8db70652 0xbb402786730cea))) (q (q (w 0x3c2d485a70c9e 0xbfe0fc8633092e 0x64c0ae85e70391 0xdbc1738035027e) (w 0x13942708021141e 0x193c03686750656 0x23841e081f90ce6 0x1fc2098417001a)) (q (w 0x13c24b800f05fe 0x72616288a682bb 0xcac034800d02ba 0xbfc03f8021082e) (w 0x1b40fc864f0cea 0x1a624b800f009e 0x13c017855312e1 0x2214296870080ff)))) (q (q (q (w 0x13c0368a0f10e2 0x30b20aec673092e 0x232428581890c26 0x16a4027806d00fe) (w 0x1a465f8497001e 0x125c036815d0ce6 0x141465f407f809e 0x12742a9800d1b22)) (q (w 0xdc432780e909ce 0x1b40ae867300fe 0x125c0078069009e 0x1b448340698cea) (w 0x2cca03fc04f092e 0x140c3f0415d8572 0x24ec41b88710a26 0x127c03441f99092))) (q (q (w 0x85467f8cbe80d3 0x125c007804f00da 0x25c0fc882485cf 0x1a4173849700da) (w 0x9ea0fcc675009e 0xb9c00781f90b52 0x1a6339849700d2 0x209465784830591)) (q (w 0x221441b88711092 0x13a424b804f00da 0x7e6034850d05ce 0x127424f8cf701ed) (w 0x1fc33a81f881ef 0x1fe33a80690a1a 0x231403f832701ed 0x2552034c49700d2))))) (q (q (q (q (w 0x1fe33c8069009e 0x20dc2898c1f1049 0x13c0368883110a 0x1b603f80691996) (w 0x1fe26182cf1665 0x203a036c49700d9 0xa5c40340f785be 0x1ee03d87b90fda)) (q (w 0x7e6034804f0cfd 0x2b42164cc3110f9 0x4841de42df80ca 0xb9e19482588243) (w 0x340217fc4ef08d1 0x64089432980ca 0xcae0ed80248227 0x24da1e7c729079d))) (q (q (w 0xfa4209c0350c02 0xa6c02a8ae687d3 0x21843e787eb1006 0xd7443d4417905a) (w 0x1fa429c87cc86bb 0x11a644c882b102e 0x127e3e285290f85 0x21521e8c22b07a1)) (q (w 0x207c3e0883118c2 0x201a273c85f10a6 0x28dc3de87d7051e 0x253c03a87be8a07) (w 0x14165168d53096a 0x21a285c4ef0711 0x25e441740498092 0x4cc3e6450d92c6)))) (q (q (q (w 0x258229cc879107e 0x1864502454993e6 0x45407c454b907e 0x71e0e388988aa3) (w 0x262a205c40b10b1 0x127e3df87c5093e 0x154e32989851945 0x2bf42b184ef0a71)) (q (w 0x1f3a29cc5250906 0x149443c449f893e 0x67c0b4455590da 0x17ca0b4c033005e) (w 0x2c5c3dd455b89d6 0x6922b3c7bd0f6a 0x1c04241a58542 0x1e00380cc810b))) (q (q (w 0x332043c009010d 0xdc00640098012 0x116022800c806f 0x32025c04b0019) (w 0x17fc2e3400d8182 0x33624b8b7c8183 0x19da2b4c23f1615 0x46c2a645839b7a)) (q (w 0x60612a81808a9b 0x22da2b7c6290add 0x128c04445958b36 0x82613382088113) (w 0x17042f785ed0ae9 0xd044f045758b7e 0x168e0ca80828683 0xa5411b833d0951)))))) (q (q (q (q (q (w 0x16d624b800e8953 0x12a22dfc4c30c71 0x13ac29544a98be2 0x17061da88a88a57) (w 0x188a2e2c2ed0c7d 0x47404245e18b4a 0x65413a88eb0bc7 0x19cc1f345e5855e)) (q (w 0x204012838d0282 0x2ac0fa81db133a 0x194194826b0032 0xabc3c4807f0986) (w 0xcec0938380871b 0x44e10a81128be7 0x22305c2bb0efd 0x1a307c047022e))) (q (q (w 0x42a08bc60f022e 0x261c497410b8a82 0x183e24b88648a83 0xaa2308c13710e1) (w 0x2d5a309c52d0a4a 0xab40d346199aee 0xf2402280aa855b 0x114602a84508c47)) (q (w 0x13bc22285b71829 0x25e43c08b728c5b 0xd464c89e68c8b 0x2e4c0e984df18fa) (w 0x1fc226fcaf703c2 0x16a4489464b840e 0xd563a683548c9b 0x1ffc3f2829b0f1d)))) (q (q (q (w 0xa6e434885b0f96 0x1d4c3db828f0fd9 0x19a627986de8cb7 0x2de40228c671435) (w 0x17d40e246778f16 0x17d63368884838b 0x369a33dc0e7022d 0x2e64136467d89de)) (q (w 0x28a136c0750782 0x40474681892e 0x14b40eb408f80b6 0x16ac4a141d78a4a) (w 0x1a2e17680f48d07 0x13c2894691809a 0x21fc2d385428d27 0x21f42f4887e8a87))) (q (q (w 0x130c0ed82de8bd3 0x15244d141db858e 0x8ac441884905bf 0x13bc41f4549906e) (w 0x1e5c44146999066 0x268a2a4c7e10a92 0x19b443884ef098e 0x150c424851310ca)) (q (w 0x33c22a1c87f1106 0x1a4c2a146b5809a 0x17822a1c5130cce 0x1e7c5e346bf8e86) (w 0x2dac2af86170f52 0x17cc45446178a5a 0xa84115871b076a 0x1cf448f8b5c876b))))) (q (q (q (q (w 0x1b3405d84d68d8b 0x1d8a26bc6a50432 0x35ec52446d9973a 0x1b843a346db929a) (w 0x19bc44243e587ca 0x16fa374cab50dc3 0x7c410942cd859a 0x63c15c894304ea)) (q (w 0xaec2df46f18de2 0xf040ba83e48def 0xa842d2858d0b1e 0x17a42a185e70022) (w 0x5c37887e10906 0x462a185e90dee 0x144c0278ccb0a91 0x1ba43eb85a51076))) (q (q (w 0x174c35f876687cb 0x1ed43e187cd0a72 0x120c1f280110f96 0x1bdc00b86f1009e) (w 0x150c2f485130cce 0x862008c8710dd2 0x1cc40968305020e 0x1a6c32184d509a6)) (q (w 0x1d8c3b6879b0e0e 0x14942e984ef0abe 0x17bc099822b0542 0x1efc3ec8845109e) (w 0x44423884d105e 0x1bdc00b86f10cce 0x13c37485e90a86 0x156c46740118a26)))) (q (q (q (w 0x1e8c20684090ed2 0x14942e98ba10982 0x213c2f785ed1382 0x8664268843108a) (w 0x178216fc5d305bd 0x1c1c3a184d30b66 0x155457e87630ece 0x8ac2d282df10da)) (q (w 0x131c5d042df8906 0xb7c3ed87dd0fd2 0x91410c887f048a 0x133404e896c8433) (w 0xb7e0ae818f0de2 0x20fc0eb86d91315 0x91410c883b105e 0xb7c289804f10e2))) (q (q (w 0x150c2f486e90022 0x242008c5130cce 0x29e4093824300ba 0x1a8c34f86bb0d56) (w 0x2c8202ec0750516 0x13bc57e87650e96 0x13c2a188650a4a 0x2462f385e90a26)) (q (w 0x9043a58a650961 0x18b4222879f0486 0x174c093c525140a 0x2444268809108a) (w 0x144c008804f0af2 0x1872008c8710bd2 0x2b3c2c685750782 0x1dec2bb85b70b72)))))))) (q (q (q (q (q (q (w 0x1e8431386fd0e96 0x179c36d82370f3e 0x4444140918ba6 0x144a008c5130cce) (w 0x1b0210cc8830cce 0x1a6c2c184b3152a 0x17bc2f686f50e96 0x359c14d879f0f4a)) (q (w 0x209469881e107d6 0x3ec01b88ff165e 0xf041e984fd032a 0x16342c78c1b126e) (w 0x182c13083770bce 0x150c10c86650a46 0xde2f480110bce 0x198c3d080c708ed))) (q (q (w 0x9bc3c48dcd081e 0xf5462581b31996 0xd8c1b4836b006a 0x179c3058015006e) (w 0x18ec00885e90a86 0x2ad4442821906ee 0x1ee201bcab5012e 0x1a6c1488a9514a6)) (q (w 0xbcc3cf87a50dfa 0x8ac1bb882513ae 0x1ee456c89a2818f 0x94a07dc81501ee) (w 0x6ce019802f033e 0x1a742e981270f85 0x28e41da40938126 0x1e5442983310bde)))) (q (q (q (w 0x149433288690f86 0x3ec049852308c2 0x13c1f585790bce 0x1d2c0cc895884df) (w 0x268c03a879f0942 0x9bc43a880f0f8a 0x179c1f580c70366 0x441ef85e90a86)) (q (w 0x140c289804f0432 0x135a0d9c377006e 0x8a611488d50486 0xff4137c3c10975) (w 0x8a419886650a46 0x1bb434d85f3025a 0x1e643d286fd0e96 0x17b44d180750f3e))) (q (q (w 0x203c43187c50bde 0x4b602785e710ea 0x1e8c51c8769163d 0xe2443489a30f3e) (w 0x8a602780750266 0x90c12089531155 0x1e94316840d0d36 0x174c4d18525088a)) (q (w 0x1f2c3e185ef0bda 0x3ec02785e70452 0x150c06382d3025a 0x8ac10c80110bd2) (w 0x1741828a94818f 0x1e9436186fd0d36 0x28e438d405d8f3e 0x1a7c355833b12a6))))) (q (q (q (q (w 0x1e5402e863f060a 0x140427f880d0f86 0x17bc2f6822b09de 0x21c406385e71492) (w 0x12fc16882491996 0x540d984a30f12 0x442f485430a06 0x13c1bb82190c76)) (q (w 0x21fa02ec0370a26 0x219452f8aa10c5a 0x17a400882150432 0xdc289804f00ba) (w 0x21c410c863b1996 0x17611b862c806f 0x49a01bc0370fc1 0x20ca063c3df0af2))) (q (q (w 0x201a096c86f0cde 0x20ea0d9c8190cde 0x31c148c8930cde 0x17a455a812d0366) (w 0x1a4c10c80370022 0x6ce5698788818f 0x11e4046826f1879 0xeb425389770abe)) (q (w 0x152c3a0874b0ed2 0x20c43cf87a30f7a 0x1a644ba860b03ae 0x18ec027866f025a) (w 0x103407e88ce811b 0x111421784d50abe 0x17bc1ef812d14ae 0x12ca137c9c10bda)))) (q (q (q (w 0xf6c1e086e514ee 0xad42ae8479187a 0x9dc2d180348537 0xf4c37287d504ea) (w 0xb4615a8c3d07b6 0x22c20b85e519e1 0x11e42b280d9026a 0x14bc35286d305a2)) (q (w 0x13413780a30536 0x1bb43b483ad094e 0x1e8c4e087410e96 0x10cc430879f0f32) (w 0x6cc046884106ba 0xa4431d85ef0bda 0x4410c8037018e 0x20d2046cab50bd2))) (q (q (w 0x208404683b90cde 0x147a01bc219006e 0x49c403408d8346 0x2ad4410812d1076) (w 0x86443883df0af2 0xdc046866f009e 0x31e2a185e90022 0x1f0c06cc28b0451)) (q (w 0x33fc07d80930a4a 0x179c3c483eb018e 0x21c410c83df0af2 0x4401b808d009e) (w 0x172049c5430bd2 0x1f0c3db85d30a4a 0x2443fb405d8f96 0x17406c8a4909de)))))) (q (q (q (q (w 0x20ea02ec04f0bce 0x174410812d024e 0x21c41ef8579156a 0xb14167866f009e) (w 0x4410c80370126 0x3ea02ec5430bd2 0x174403880d09de 0x19bc0468093059e)) (q (w 0x442f48543009e 0x17643880370432 0x2ebc2c983d50dc9 0x21ba048c4ad031e) (w 0xf7c2bc812700da 0x2064674889310e2 0x86431d80370122 0x179c2a185e90022))) (q (q (w 0x17d4008c05d156a 0xbc2ab4037956a 0x14f4412405d8066 0x24e63e82e28123) (w 0x89411e821d0b1d 0x183404940c785c6 0x1734237842481b3 0x22fc22340fb8b92)) (q (w 0x1a093c1e103a6 0x179433b412d8232 0xfc406c41a3855e 0x12640f081d301f6) (w 0x2d243488b4681b3 0x86604285848367 0x2d3c0ab838512c9 0x86210ec2c104f2)))) (q (q (q (w 0xb041ab821d1856 0x8765e980408433 0xe542fe877d14e5 0x1d2c3a084a51702) (w 0x8a63d887690f5a 0xeb42ae81cf0961 0x126c48c41cf894a 0x914626888284df)) (q (w 0x34aa145ca571996 0x295c05188250346 0x19da148cd39110a 0xa442f3858f17a6) (w 0xa4616086390996 0x2f4c4648a570961 0x132c2c6858f0782 0x215a14dc2c10c72))) (q (q (w 0x9143d68741094e 0xc3c0fd846885a3 0xb440268d1905da 0xd321aec245110a) (w 0xf0427c434d8dca 0xd744648bd30b22 0x32bc3d6874b0582 0xa6c2f38601069a)) (w 0x221414887ad0e96 0x18e426583130cea 0x2918582 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,57495804322383866304505198210952896531),(2,224854557343762),(3,981874339568910491),(4,981891931754954907),(6,873801142919995547),(7,136904634491092),(8,136904902967407),(13,1144037462735388731),(14,2804229396314603225116),(15,139104932552885),(20,69822948220969),(21,905329640121639065),(22,6936836653535033908841005980041234),(27,16712024175),(28,309516143240291880824262320180),(32,64079857656638373778096279),(33,116558635663509),(34,13020446869),(35,106663500800151),(36,12215058583),(37,13020446875),(39,2089179),(41,37782916774043986510127124),(46,139652943790255),(47,9187487476534151176361),(48,1932154197815050332),(52,139104932937947),(53,116560313385109),(54,16712024283),(57,3357600187830067519513),(61,864791196094103609),(62,6936836652629520279874186728685592),(63,1121523315103834265),(65,873798943896756375),(66,89620802109591),(67,107214598766743),(68,102767992835182799272714260),(70,77078208523943437877567657),(71,3501622658611193589859203467763243903359320085),(72,139650460352565),(73,927844889882189994),(74,1724988614956007516),(75,1794174),(76,76473745542068633647620249),(79,123159933780061),(80,9335029894578506596505),(81,136903896236219),(83,589330491615066983857030357167),(89,27505866598602031528951835),(96,1148547663124029642),(97,1044962121841442999),(98,873801142920011931),(99,628943666177771384689799905450),(100,1121499123834806441),(101,58337681405933413941444768),(102,986389485746299032),(103,9335034398176925941915),(108,5111751598851199288472347386241204),(109,520009945263184042463873393008442259988524),(110,126941897095516477280682037),(114,136903896236090),(117,1144028117692047542),(119,8265006137317552038046),(120,50779496605288192344072251),(122,1121499673590669460),(123,123157516902454),(125,8707921668563799654570),(128,37782326334113491792052244),(129,314474552304843220764550643753),(132,1315105519970877477),(133,210029673177119),(134,210563389702217),(135,240187873819958729394325061657),(137,75264155626139508274430105),(139,119857237680279),(144,1044962122109927615),(147,8781708642108717629594),(148,871539107576435610601304326169),(149,37782990615081070539317301),(150,981889733067243675),(151,12986944728738532925465),(152,37782510954695858476998681),(155,1540284404982013977),(157,767590531287203668072459927574),(158,210023768440929),(159,127558852403371),(163,93696437056135065898508341),(172,9187528014422650347573),(174,1121523315305275561),(176,208915598581837),(177,22972025781609006702493714),(179,117110136447141),(180,1148547112629625007),(182,13577299093589781389353),(183,69825901322262),(184,106697001568766019909673045),(187,11437553318590417281059),(188,13208364209916566904867),(191,13208364209916567019555),(192,76774832888948374056132633),(193,210015244501039),(194,14094177265709348806766),(198,4685896368825018261526),(206,855785096552341656),(207,123160269275294),(209,75264155621636458402873496),(210,89464347867006408832876569),(211,959370087072440473),(212,940872212183290680807919091739),(214,8043645207329901330495),(215,65289669010055928265121957),(217,940937197738859059356541608021),(218,8560118005452542083121),(219,127558852796623),(226,215511728971806),(227,9372081002115880681535),(228,1121495824360300692),(231,58492969240490099660547452736063111253),(234,1062978717763453100),(235,105559626604608),(236,9187550532425754198174),(237,75263897371727973898723464),(238,1342130966160039973),(239,1342132618984276011),(240,1745058),(241,14094294362598195322990),(244,579425459442443066675743588377),(245,69825095843902),(247,871579309156577703223611867201),(249,105565801291950),(252,1121524965109883072),(253,4686036005155095937084),(254,855784545655677080),(255,11806208974138999431207),(256,8560329690579020873890),(257,1531362417878671380),(259,92367500042293),(260,42208039758151441987300254151406428329),(261,210565000290326),(262,128452426897000134244384806),(263,9187406393047214530718),(264,1144019870952112191),(265,105565935509676),(266,1121523314298626201),(268,616563659920050718675486179480),(270,64079857656638374113640599),(273,1589839394046124092),(274,76775607953990680858509482),(275,2878034384807786692636),(276,948300457066465794296891637813),(278,14130890577428227743794),(279,208923115102268),(280,4665330573443014445023728950059061),(282,38388006927213894142656557),(286,76773873942032803559751850),(290,1135030266031145053),(291,423374103060602905),(293,69825095778326),(297,1148544913472184495),(298,572010483352526873),(303,684616968858771511),(307,1121513418693992617),(308,767580858404659458988239634470),(309,1121513417821560985),(310,767592950577441177172701536281),(311,628949711471132395621473247413),(312,819750800968704165),(317,1044962121841442985),(323,9371765743541136859193),(325,628949710917721078857060745343),(328,42208039760636390190226848074257834152),(329,1044962119492493478),(332,58035302350022579898269788),(337,1540314641954725943),(339,6973441285741746045020),(340,1032282),(342,959370087005331609),(350,338959457301918224491105083776485037383830),(351,959372836119945369),(353,16980582526),(356,126452360814665),(358,1121523864859844761),(360,14131340990727547682836),(364,52177918696913520918137652931182428178),(367,5050894465311225530973360533987497),(371,1139511872942481556),(378,14630772831),(379,11363613216609780801565),(381,1747605571018334267),(382,9298226471827102138524),(383,4686036005156035502171),(387,1711436583582310429),(390,32946032777861764011687964),(392,38387453542908282603651134),(393,9372067514409562046657),(394,792349332810826065919706038332),(397,93700237387201062685048934),(400,1040432681274646678),(401,869297544701878422),(402,37782916652443498103365680),(404,959367338091905177),(405,75263491502819907724320904),(407,1531307442364391477),(411,4787230565988221800994001728897220),(415,127558852665510),(416,210015244263455),(424,113262651236539),(426,510088424830446488357361180830),(429,28253601862),(434,14020534422196785750076),(438,1139541563380555949),(439,1144019871287689398),(440,15906717853),(442,1144028117692047546),(444,1039908020453244319301531992129),(447,139103993307355),(449,1058448729051619482),(451,2031720),(452,3579082731497512689689),(454,75264155626141707432009881),(455,69825901322313),(456,17046429787),(458,188022797148227),(460,210015244574811),(464,96721149875535114131701816),(465,119860593516741),(466,76775054668764258839740568),(467,69826371084310),(472,1531292598487588937),(478,1044962120968954014),(479,1121523866067722409),(481,188022797180995),(482,4685914399167117451317),(483,1062978718233215141),(484,13020446871),(486,188022998360095),(487,14352026299393808851010),(488,38386973850978080128311321),(494,8781708644858772078762),(496,102762347536947974739910709),(497,4665508871871763537181056146014310),(499,1135019818925662394),(500,8671014676764122488990),(503,127558852608166),(504,129758144356522),(509,846777897163514024),(511,9150566961835326505053),(512,188028703408222),(513,9371999959316109312166),(517,841868748213809674409909354598),(519,70125962633868248935350408),(521,8671014676764122529950),(526,5152266887459982398462114355421320),(528,869298094726267039),(529,105565331071033),(531,119855156797525),(533,69520614190215122444320832),(535,1585320401457225797),(536,572011035054530615),(543,138554371571877),(544,229255087153202),(546,4612172460519766843466),(547,1058449279075770522),(548,75264118597542821405933727),(551,29017208385605849338707996),(552,37782326473741023964471321),(553,520009945263114716914978925390040601427992),(554,563009333156814868),(556,871586562711576488783878529108),(558,465557787074307038397674949563611961606172),(559,27717001295),(561,15034097867),(562,846779545894019226),(563,8539518434438652831227821796605972),(565,16644374633),(569,628944270677750327683830890659),(570,1121513418693976233),(573,616564566872638313234162720918),(575,15906611389),(578,15386196903321882116131),(580,106392851634418116744413236),(581,574474000778877679640929181832),(582,572007184616316953),(583,3800466180031243837513),(584,554663031879339624254310940756),(591,871586562711576482183587266584),(592,14631469219),(596,4685936901221664596009),(603,15975889279713394491452),(604,1540282754305286169),(621,9371999958215322099796),(622,475423987851890956550732947520),(623,8707921675711229157559),(625,32154218092820564983952037389842081774896660307986),(627,41875225666782005251897739189076607032),(632,1044962120566096035),(641,864791195288797241),(642,12618608884295006355550),(643,29017651170518961221894172),(644,819750801170038951),(645,4612122917623384432665),(646,911184322289065793428577329193),(647,83021651624027),(650,1711466822836781121),(653,1135030266232520916),(654,13577299087540454170665),(655,1121523313560445097),(656,7379562404181669642273),(661,463924094040711241),(664,8523669583),(665,1720444883153903647),(666,188023401308239),(669,98962556837940),(671,188025011822665),(672,1400689309610631223),(674,16711688288),(675,1139539913106489517),(678,1148546563276267675),(679,139653010940122),(680,66497967581804913314971796),(681,14094348405793992204382),(688,15827743316089871400992),(691,792339660444930361860221739032),(692,11437553315291949621273),(695,1638521),(701,1148548761762881719),(703,1612349146718330947),(714,4058770141607283662921),(716,1884281),(719,3468402263756049391641),(720,855784546662342809),(730,16711991515),(733,767590531287203668070379274278),(735,1121523864859771033),(736,8518921544236074574781003371757598),(738,208919893876844),(748,56631157612594),(751,16913375466),(753,105014300442775),(754,9187518980838741270680),(765,139653682085999),(766,1531274456545533971),(769,11806925119055035826236),(773,1121523314298642585),(774,1135019818925662388),(775,1744986),(776,1540354223970377753),(777,794719),(779,871548175663866449323795062809),(780,1720480622986649691),(781,1148518522038804630),(785,7969867239336178819208),(786,1396151622572630041),(787,28253634610),(795,616564567167862796102271443080),(802,38387453542906632866373673),(803,12618608897490353389662),(805,7084360464604894593083),(806,1121527164602605737),(812,14093884489946221781051),(813,819754098428944425),(820,14020088496006164389947),(821,105564391546937),(829,119857170538645),(830,14020088499305101828141),(832,16711901371),(833,69822882502625414641688712),(834,213859441066002),(835,1531274456545533977),(836,216058464321554),(837,1121496924677111869),(838,218257487577106),(839,220457182003228),(840,1121496924676399125),(842,38388006841624610099077145),(843,4612127424522888896565),(845,3547457),(847,213310356422684),(848,2878034374362090684444),(849,217708402933788),(851,222656205258780),(852,130870278536229392593797158),(853,213860246470686),(854,140203773485214),(855,217708537167902),(856,27716763698),(857,3137883),(858,9187347842952517140501),(860,12986944728736788094997),(861,3252501),(866,187475256107030),(867,3186971),(868,136903694680169),(871,16711950400),(874,161083554103324),(878,3449129),(879,1711436584052072507),(880,16711688318),(881,3186987),(882,113262651236535),(883,1346600480524247074),(886,3383643),(887,3416379),(888,75264192600697946678567048),(889,3416373),(890,3449141),(891,1121523864859762841),(892,126457260343401),(894,3449143),(896,864793395251576926),(897,1121515067961442473),(898,9408961000904961990831),(899,3416411),(900,136904701305001),(901,139653010858079),(902,27985199154),(904,136901614280841),(905,23576414949485369715179550),(912,3219787),(921,3187019),(923,14130642861308592693273),(925,229255355883570),(928,3449173),(929,3481969),(933,3449175),(934,103915929796773),(941,126457260007518),(942,12618437737611547885632),(943,1071985917487956135),(948,3514721),(949,19647258443769187041361961),(953,3449191),(954,3481959),(955,4612181473216847904810),(956,3416427),(959,1121523314298650777),(963,22952861790),(964,1121523315104096440),(965,828761848514101396),(968,1135037963753324746),(969,1711466822836650043),(970,981884784526180375),(973,3416445),(974,123159933067357),(979,210015244574814),(980,15532581899011654688793),(1002,1040435979876753583),(1009,1121515067961434281),(1011,1720503715952058462),(1024,616564264678144460515865600166),(1038,767592344971126034494074978376),(1040,15704498285),(1096,98967321829435),(1102,16644882537),(1106,991335),(1108,215509513912350),(1110,3800380596242677555223),(1111,1711436585125814325),(1112,1720444884026351671),(1113,869299194237984922),(1114,139104127639708),(1116,1139539911093215405),(1117,1121500773102297254),(1119,1071985916615409820),(1120,139101912670395),(1121,1139541013624758459),(1124,1794210),(1125,76473265944734366996922555),(1129,93695551328666912121307177),(1130,11437260579666835947545),(1132,186926976696405),(1133,140201558532283),(1134,810740296265965623),(1136,9371999959316109574342),(1138,1121523314097201315),(1141,1121496924677259414),(1142,38387453335714659312222246),(1144,1711436584387829820),(1145,3383679),(1146,1121523315305259177),(1147,3416405),(1149,824258248953872534),(1151,1121500773102297238),(1153,9371950397727291392174),(1154,1121515067961417897),(1156,113262516822174),(1158,4685936918816468205641),(1159,210015244525630),(1160,1148521271623344282),(1162,869297544769233046),(1164,1121523865061089461),(1166,11585118262331840045082),(1167,3383639),(1170,1072120154173885306020161028156),(1171,1720444882952658999),(1172,1720444883153985591),(1173,210564866211900),(1175,1720444883153936439),(1179,8781695141206379839646),(1181,13423149161),(1183,869299193969451174),(1184,1044962120431952035),(1186,1053965472335126653),(1187,14228742341),(1188,32342123319906909152313362),(1190,1711436584052072501),(1191,188023401332809),(1192,1585377026507522140),(1199,9371999958208074203174),(1201,13577299093589848760393),(1202,1121499673590669476),(1203,210015244632161),(1204,13208922725546103660648),(1206,1121496923871953046),(1207,8560226109437798056007),(1210,14020507397294648033377),(1211,1585320401255964752),(1212,13577299093589848498217),(1213,38386789383548337880735769),(1214,188022797033497),(1215,12986944728738600329241),(1217,8120705049),(1218,14094348405790032511035),(1219,3137847),(1220,38386863053415099488682022),(1221,1585320401457348681),(1222,108202919607636519910039593),(1223,11363487116369903132708),(1224,9408681751889541669027),(1226,4612122919274463854624),(1227,209465488818270),(1228,4686036005156035477596),(1232,1711436584052023349),(1233,208915598762076),(1238,11363640238757300838436),(1239,572017632728563785),(1243,1148544913472151727),(1244,58830785069129),(1249,208915598319661),(1250,65288783480752204265234568),(1251,11363464597822077575204),(1254,102266796671027),(1255,140201558532279),(1258,11437445232199628939305),(1259,14020579443897663463516),(1261,7822284278447064383545),(1262,106115557154982),(1263,139103053717676),(1265,210015244181535),(1266,1891580569482674205),(1268,14094177263506634293307),(1270,11585127268431583174682),(1271,1040435979876753577),(1272,1071985916682657955),(1273,3121521),(1277,70124486750212318741995656),(1279,1058450378654703779),(1280,210562785402905),(1281,954846689523851287),(1282,1711436585126076507),(1284,855787295844130979),(1288,188574633525308),(1289,93699573304412208104112187),(1290,208915598762044),(1291,188025011920966),(1292,113263322398919),(1294,1711436584387518493),(1296,1071986469458534605),(1298,122608164495519),(1306,96717644530288698296016921),(1308,1042417452724886877704731156502),(1311,626468995172720309192258781365),(1312,1720444882952609847),(1313,14094177265709348806750),(1314,131407344877727),(1317,911194599560890415535616696344),(1320,3579033167161190498332),(1322,11437260581316170539046),(1323,139653010899039),(1324,105565599555647),(1326,76775497467183221869854878),(1327,15034171487),(1328,1008926177526276180),(1331,123153825980489),(1332,22971951954095916701679640),(1335,2804229396314603143186),(1336,155585324793874),(1337,115758226319839991343521842),(1344,11437553315291949621270),(1345,231454110629961),(1346,11806208975238779543593),(1347,3137857),(1348,38386973733882840616443929),(1351,32039412254177979615510556),(1352,911194599339529463560217116776),(1353,1445725306756800571),(1354,11806353092076122742809),(1355,9371999958213980504232),(1357,1148549312391143607),(1358,12986944728738533318729),(1359,31132717844412317951049746),(1360,12215287859),(1361,1035951068121260128),(1363,12544222869319833788441),(1364,105561236906037),(1366,756688303973269527),(1367,210571913396318),(1368,58487999441028388103494615459036364824),(1370,15704514671),(1371,1035933475935215680),(1372,450664581570134280069286731830),(1375,102266125508775),(1377,188025011970070),(1378,1035926878865449012),(1380,209465488711742),(1382,188022796804115),(1384,554662426678488025538321612936),(1386,14295777442),(1387,188022796754963),(1389,2804103279580172009500),(1390,11585118260682169860122),(1391,38388006868657203382304821),(1392,11806208974139200823337),(1394,1121515067961319577),(1397,114859537981652103437107245),(1398,1032513932520806920036964327474),(1399,8228103644170304176287),(1401,93696436785893249061896230),(1405,1585320401457225760),(1406,1585320401323122761),(1407,1878052727767515162),(1409,12765583799854018551837),(1411,131407411994782),(1412,1058472919313989790),(1414,102770500966292360578662429),(1415,96718751479049958145302553),(1416,92367097372725),(1417,16980582464),(1419,11806208975238712434729),(1420,2892123),(1421,554662426678488026637833257096),(1422,15436079215),(1427,14020088499305101877301),(1430,616566079247609626062098907298),(1433,1121523315305283753),(1438,9372022455321329320094),(1439,8707921675158453280930),(1441,14020088499304699224117),(1444,1711436583985127484),(1447,8486331036854419472534),(1448,218259971137554),(1449,1531292599292960836),(1450,188022998654998),(1451,210015244476478),(1453,103366643802266),(1454,188025011920918),(1456,188022998655046),(1457,1540287703919845449),(1459,10403119255),(1461,1585336894333091920),(1462,9187325324954648723604),(1463,102266259726501),(1465,210015244632155),(1467,1121523865061089433),(1468,954864288220348568),(1469,767592343199653063989620260905),(1471,12986944728738130567197),(1472,1585336894333034573),(1475,1612347497383387177),(1476,8043739782374401204373),(1478,1067465274222354596),(1479,112162871140533),(1481,1062978718233223331),(1482,102266662355071),(1485,572011034853228594),(1491,8486403063658238951486),(1493,131405465313438),(1494,4612172461069723934770),(1497,38388006841624609830641689),(1499,13577366648683770683437),(1500,1711436583582212125),(1501,1540300898462031945),(1502,14093884482799194873911),(1503,28253601814),(1504,94569275646117),(1506,6641602579141110317219),(1509,8117540287063394943124),(1511,113263121064099),(1512,11437233557519181594646),(1513,7822248249101296885912),(1516,855785096552456355),(1517,1071986469458370723),(1519,11476992165),(1520,11437553318590417379366),(1521,1711436585125765173),(1522,959366237774971033),(1523,11806479192865622122537),(1524,70125962651884296712274056),(1525,1148520721666203814),(1527,119860593524939),(1528,12987079853770187432016),(1529,11363757335096324431908),(1531,11437553315291949621286),(1533,1008908583193346175),(1534,8560329686730864517286),(1535,130855440719981),(1536,11474739607242592477278),(1539,616563659809352239834249511062),(1548,4686035996358868475963),(1549,1071984270166646959),(1551,4686036005156035239995),(1552,14094366420192233250910),(1553,16040845503),(1554,1787965339641208866),(1557,107212988154007),(1558,1121527164602491046),(1559,119860459299015),(1560,69825901371465),(1566,75264155603631956639121576),(1569,9298154414233064259749),(1571,103915929772194),(1578,869297544769233062),(1579,17114800252),(1586,1878069771338784859),(1589,16913375389),(1590,70124781916130796891324552),(1594,1040435979809628329),(1595,70126220802706441380372646),(1596,869298094726373530),(1597,1040437629076971670),(1605,194072325922838),(1608,860287595661549730),(1609,1148547113099706558),(1612,102815747006615),(1619,1053968770869780564),(1623,15033426015),(1624,17047486559),(1625,15705358435),(1630,589327166737026156099416948934),(1631,1144037463138140328),(1633,129758144225455),(1635,1720501516526149694),(1636,70730646814520908402647144),(1637,16913350765),(1639,12886278193),(1640,105565196886077),(1642,14094370921041806483550),(1643,7121267470700773654676),(1645,13209012799739688190056),(1646,959373385405841557),(1647,100067638714425),(1648,106663500767381),(1651,13208922725546104193088),(1653,100065759666233),(1654,139650460450984),(1657,11806672880635350573111),(1658,17046560871),(1660,7969853728537095381128),(1661,1711473424000327772),(1662,1891617409095147612),(1663,136902687924377),(1664,824258248618221716),(1666,824258248953856148),(1668,9371900854832117121108),(1674,1711473423597674588),(1676,1121502422705283220),(1678,105565600006207),(1680,115461049885357062149365854),(1682,102263104725047),(1683,1720477324451766366),(1688,864793395117137981),(1691,139654017630367),(1693,14094348402495188885598),(1696,7822284278442500808763),(1698,13577668421745044717672),(1701,12618608890893283606612),(1702,1008889885857603607),(1704,855784546259722390),(1710,52177918696913520918137652931048202258),(1713,927842140230459543),(1715,14020390289414376366172),(1720,75264229489677545661284502),(1722,105561639608375),(1724,1058450378587398298),(1725,1711436585058705461),(1727,14094348405793723768926),(1730,69823694150352510267965598),(1733,1720480622986649694),(1738,1585390227559268444),(1741,12544632748019657965653),(1743,1008922878185996369),(1748,11585118262331840045098),(1749,873798943896707223),(1762,1058448727910678691),(1763,7140254960792178717244431379169304),(1764,873797844385079445),(1771,188031925026910),(1776,76171108344352201986490524),(1777,9298230999068242993356),(1778,105565196853305),(1779,102766516906484831129141302)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22469d8cd50d69 0x1d243a588f70f5a 0x21c4442881112fa 0x87447f408994ae) (w 0x22604482191176 0xa4400788570f8e 0xb0418986390996 0xb443d342198cea)) (q (w 0xd9210eca5710fa 0x34ec44187ab0f36 0x295c68c82ed061e 0x2772148c00f110a) (w 0x340466b80f502ae 0x1f1c10e804d0522 0x8642d38885001e 0x8740458088843b))) (q (q (w 0xb0444288570516 0x19d410c85a7001e 0x3c17a40898cf2 0x134a10ec8850433) (w 0x167411a8621089e 0x21f43f08ccf09e6 0x220c183816110ca 0x1ebc3cd87070e86)) (q (w 0x87458e86530f56 0x2214007883710ae 0x8762ac808907be 0x1bf4436862501c9) (w 0x195403a87ad074e 0x20fc3e681c7102e 0x20dc17983a081cb 0x8440c287b30d36)))) (q (q (q (w 0x39428180a3104a 0xbd420040e5910a 0x78c11ac7ad0e96 0x169c137888501ca) (w 0x39610e82150112 0x20343ca8a390b81 0x140c1a08619035a 0x21b20d6c857046a)) (q (w 0x1f340e38817091a 0x169c1378837035a 0x179c10e82150112 0x221407285f70bf2) (w 0x10142b58122835b 0x104c4a384e509c2 0xdbc02481930ebe 0x163c0d680a31192))) (q (q (w 0x221407285e7156a 0x2242d3826f098a 0x12610e8215002a 0x19fa072c4cb039d) (w 0x3ea024c0490112 0x358c13b41938016 0x1e6c5dc41ad8faa 0x11f4293855c838f)) (q (w 0xa540a48ada843b 0x1962137c24d04a2 0x17e447980bd09a2 0x2c5c0ee8717004e) (w 0x253406b83391af6 0x1c32145c14902ca 0x19a405e802703be 0xa2c4e3829700b6))))) (q (q (q (q (w 0x1b5c37586bb0d8e 0xec35386a30d3e 0x2bac37982f904de 0x22bc21a8da90472) (w 0x1bbc19c891d01ae 0x2682137c79b129a 0x9bc41b428b848a 0x2d0c438426f8cf2)) (q (w 0xa463cd826f10ae 0xa4443888f10c1d 0x2f2148c79b05f2 0xa143da4027804e) (w 0xa16124865b0fa6 0x482137c26f0521 0x9bc4424121836e 0x25e13780968523))) (q (q (w 0x1e6c31d866d0515 0x2d24430428b812e 0x1e6c17c828b10de 0x422145c09704de) (w 0x219214ac1e50daa 0x19b414bc871164e 0xa46148879b012e 0xa5e027879b052d)) (q (w 0x215a14dcbcf0331 0x19c414b42d1884e 0xc1e1488880852f 0x18ba14ac2950e19) (w 0xa5e14b83071552 0xb5c56e820503b9 0xa520eec2f90472 0x2f8c102c4350472)))) (q (q (q (w 0x1e6c17c864109ee 0x94414f808e852b 0x1bac0148295138e 0x218434786a70d7a) (w 0x133c5a484f707fe 0x285437786f30472 0x19045f184351386 0x1e6c17c8291052e)) (q (w 0x247401381de852b 0x77c16c40279b52 0x22320efc345068e 0x77c14389ef16a2) (w 0x14438680270662 0x1b3435e86eb011e 0x1f8434786a70d46 0x9fc14e829f01c2))) (q (q (w 0x8e412489c704a2 0x270c50a86ef0de6 0xa5c3208be3086a 0x9a070c79b05f2) (w 0x14438680bd020e 0x2ee45f186ef0472 0x5246ae40278f36 0x93414e81650002)) (q (w 0x1b8c36b81dd004e 0x2ee417d86a70d8e 0x285437786f30472 0xbe432084351386) (w 0x6070879b17c6 0x2f8c17c82050c81 0x52437340bd8f36 0x2f406b8add03ba)))))) (q (q (q (q (q (w 0x4430802901af 0x285432086ef01c2 0x1e6c14b89c305f2 0x77c16b4001852a) (w 0x94402880270e1a 0x1bcc11c8029017a 0xa5417c8be30dde 0x1b8c3638bb9112e)) (q (w 0x414b885d05f6 0x35a000c79b0522 0x19044e18a150dde 0xc1c070879b05f2) (w 0xbdc2ac8506804f 0x9c0d0829d0036 0x270c3798249060e 0xa5c3208be3086a))) (q (q (w 0x4251879b05f2 0x4240148884804f 0x1a9c36b82390e1a 0x19045f1843509ee) (w 0x1e6c17c82971386 0xa7c4404029804e 0x1a9c35e86eb011e 0xa44e382510d1e)) (q (w 0x4251802709ee 0x190450a89c3086a 0x1e6c17c823917c6 0x614886ef0de6) (w 0x9e00c867503b5 0x2122014c16717c9 0x1f1a047c7fb08ea 0x19b443840bd8a16)))) (q (q (q (w 0x2f63378837017a 0x101c50285d10181 0x1d8c3cd870709a6 0x203c27781330abe) (w 0x193405e80f7100e 0x1f1c33685ff0cde 0x91205ec04f10ca 0x20fc40b838903c2)) (q (w 0x1f1c05e887910da 0x163c0c4866d009e 0x17fc333866f0c9a 0x1d944a840bd8b52) (w 0x35e258874b10e2 0x16341e0804f14be 0x1dfc02782450bfe 0xb3c03f86670cda))) (q (q (w 0x61205ec0bd0b52 0x3452070c1e30146 0x624623410985a2 0x5261c581bb037a) (w 0x3de45880f70ca5 0x16346f18a190f21 0x17f403b86c482cb 0xc4049823c82cf)) (q (w 0x14ec3fc4185805e 0x31d41558bfc837b 0x88405341dd831e 0x2d3a053c37506e6) (w 0x77e15781a30082 0x114a102c2411849 0x18f2110c18313ca 0x16ac1f4423d9042))))) (q (q (q (q (w 0x9e42f182748483 0x2e4c21d819284a3 0x1f840818882850f 0x1fec4088aa1106e) (w 0xa562f382a68207 0x2a44443859b1099 0x75e0eb8834852f 0x20da147c28f0fc1)) (q (w 0x21c212fc87104be 0x1d43e3425584aa 0x1f8425487fa853b 0x1fda14fc87d106e) (w 0xcf403a8bb30496 0x37437e81468557 0x29040d440dd8502 0x1e7c3d684d509a6))) (q (q (w 0xb3c15e41478eae 0x21120d4c885053e 0x1fca14fc867129e 0xa7c2758afd14e6) (w 0x1da40d48d4b0c8e 0x1d2c25a806f0f62 0x221452b8d7f0f5a 0xe6c22b8a8e8353)) (q (w 0x134c2eb85d501aa 0x268c31e864109aa 0x356383879b048a 0x8820a3c74b028d) (w 0x1d243b187ab026e 0x2e6c38686270696 0x278c0c186ae853f 0xa7c2b98a730d1a)))) (q (q (q (w 0x59c29882370bb2 0x8863b2822082cf 0x26b4127830b00b5 0x1bd435d868d0296) (w 0x60c11082630d5e 0x88603b8237121e 0x287433e8a9d1561 0x1eac3d8879b0ed2)) (q (w 0x14fc5aa83cd0442 0x8dc277829f0786 0x190433e80da8443 0x1d2c3cd87650f5a) (w 0x1f1427782210e92 0x128c25f84c30f7e 0x93e1fd85c88443 0x1d40c0814716a9))) (q (q (w 0x60612a8836828f 0x223a0e7c769039d 0x172412ac0370bd6 0x62427842638bce) (w 0x2ef44c38af2853f 0x219c2858812857b 0xa7c0f042d18f92 0x7840ca83ee853f)) (q (w 0x6041c482a885af 0x297a154c871106e 0x2c3c2b342d9809e 0x4ea17bc8250672) (w 0x4ee3e2880f00ea 0x204217cc0b309a9 0x782151c8650546 0x7f448842fb8bca))))))) (q (q (q (q (q (q (w 0x5f415e41fd86c6 0xc1e2f88644857b 0xdca04cc4bf0131 0xfd419543139a6e) (w 0xcae16385bf076e 0x273c330866308ed 0xd16179876a8683 0x30aa1a3c1d303c1)) (q (w 0xc4a1a6ccdd0892 0x1bf42b4435d9536 0x2c0c58c812e86cb 0x53c0a9820c825f) (w 0xcc017819e829f 0x67e479892882a7 0x221448a80891729 0x1d043a581ce8113))) (q (q (w 0x8363cf87a3039f 0x2f121b4c6910c81 0x17740ca838983a6 0xe2e00f84df03c2) (w 0x39c00380091b91 0x2f7c17481850086 0x2db2004c25904ae 0x7c40dd40e78396)) (q (w 0x33c23241858372 0x145c4ef85111182 0xac40c78c76819f 0x14344b187d88373) (w 0x7c616c8cb08377 0xb7a158c41b0ebd 0x23424580170986 0x16a415c89b702ba)))) (q (q (q (w 0x244433d88fe85b3 0x3d441283b586c6 0x3d21dbc2ed05e6 0x3a408b43b5876a) (w 0xf0e1fa84ae8773 0x27c20a9c1530cc9 0x2fbc2e643cd86c6 0xcb45c6860503da)) (q (w 0x96c07983e71bc2 0x66a0f6c04f12ca 0x10f421f432d82ae 0x22ec33085cf0b92) (w 0x35e2196cbdf065a 0x2fac47f819b022e 0x96c0f680f306c6 0x3ce027832d12ca))) (q (q (w 0xf740f6c2170a11 0x163c2c683d507a6 0x2dda10bc04f0bfe 0x12fc381432d8996) (w 0xf962a08a8087b7 0x16321f3c709001d 0x73c3d843e98bce 0x1245ca41cf8f5a)) (q (w 0x21f21f5c0a307ce 0x19cc44143fb871e 0x3b6076814487fb 0x1a7c34687330005) (w 0x268c1d780df0d46 0x1c1c1d884a50c82 0x85a001c8f70f36 0x60c09440df817a))))) (q (q (q (q (w 0x2ae40cf87988253 0x13ec0f884dd129a 0x67e124888510e2 0x85e40882351779) (w 0x85c3de8147100d 0x21942948cff09f6 0x34620a3c871110a 0x85e459830f0086)) (q (w 0xebe44285291a4d 0xcc41d782170ff5 0x14a40a382350cae 0x21c444284a310ca) (w 0x2804520414799fe 0x20940f887c71022 0x221467f81470146 0x3946f341478946))) (q (q (w 0x16b427d81f11482 0x1eac3b187490492 0x1e7c3a084a30516 0x21c40a388851686) (w 0x33fc0cf40e5904a 0x21f210bc147033f 0x85c1bb881102ce 0x2194294814709f6)) (q (w 0x221425180e50146 0x128c4a2416790e2 0x3140a482e4842f 0x179c2c683d307da) (w 0xd4c11a865319aa 0x85c1208cff0c72 0x51c12485ad0596 0x39405188650a52)))) (q (q (q (w 0x59c43888850946 0x40a072c147033e 0x18ec25184fb0092 0x51e0728871110a) (w 0x18045d582a70841 0x16342c8815b0bce 0x132c0e741498402 0x7c42d384fb046a)) (q (w 0x18ec0248bfb0146 0x128c438888501ca 0xf740e8819882cf 0x194c66a85e70b1e) (w 0x5241ea83d302ce 0x85c0248bfb0146 0x18ec25184fb03e2 0x169c0728871110a))) (q (q (w 0x1d8c0944147828e 0x23dc0f2830b11e6 0x43c22a81010e7a 0x1f1c14280550d0e) (w 0x204411b852909f6 0x29a452885608203 0xc2c3d883490696 0x194c47685d70baa)) (q (w 0x5f415e899903f6 0x1f84141887d0be2 0x1fec11b81010116 0x18ec27d80491022) (w 0x128c00788650a52 0x51c43880e5110a 0x1da4294895081cb 0x40627d88850f62)))))) (q (q (q (q (q (w 0x43e25180a319f5 0x1e6c087810110c9 0x362a080c4fb0f56 0x43e08088850a52) (w 0x21940518211121d 0x22142518101021e 0x2902080c0e510e2 0x128c051882503e2)) (q (w 0x262a087c8851022 0x43c3d8876903e2 0x39443884fb1092 0xdc4cb823c821f) (w 0x25627d80948253 0x2124408817101b5 0x18ec320863d03ce 0x349206dc88509f6))) (q (q (w 0x262c05888091166 0x1e8c376876909aa 0x195c19880db0f32 0x14a427d82c1012a) (w 0x1843d140db910a 0x221429484fb00c3 0x14cc50e86a0828f 0x17dc0b088110ff6)) (q (w 0x13ec320863d03ce 0x2543298183028e 0x39406d88850a52 0x21c408788650202) (w 0xec06980ba81b7 0x14a4553848881cb 0x4064428865093e 0x21c2087c0950279)))) (q (q (q (w 0x33fc3e38737027a 0x7c443884fb021e 0x1bc645898a827b 0xcc42f888ff1096) (w 0xda20a3ccc70ca6 0x1eb43d584670f36 0x36c438863b09f6 0x51c251800f03e2)) (q (w 0x128c27d813d0092 0x7c443888850c76 0x10447f413d81b6 0xabc32b85e50662) (w 0x11e40b88bf0828f 0x153c20f83d708ee 0x6544648dab10ca 0x2ad447f88bb035a))) (q (q (w 0x195c32983310bce 0x7c44388885028e 0x18ec09e80db055e 0x236407a41478946) (w 0x1d043cd864105da 0x13ec0a387ad0f56 0x7720a3c0db10e2 0x36c09e81470b52)) (q (w 0x63c19f86e4827b 0x63c33f893f0b52 0xa542c641478c76 0x36ac04d83d70196) (w 0x6c4128323035a 0x9d40ca8639099a 0x13ec0f88147056a 0x128c4388885027a))))) (q (q (q (q (w 0x179c1d3409b81b6 0x16320a4c9370197 0x52404183d30196 0xfac044886500de) (w 0x9d40ca81970136 0x128c4428147056a 0x18ec33f80db0c76 0x262c30b807c8113)) (q (w 0x117c3a587690216 0x60c3cf87990f46 0x15e41308d150ca6 0x36c27d813d012a) (w 0x21c444285a703e2 0x1da40d68100812b 0x1e7c3d184770e82 0x1e442e38a050886))) (q (q (w 0x169c1e483ab17fe 0x2454051854f10ca 0x31542c48587032a 0x51c5ca8095056a) (w 0x21c427d8885027a 0x22406d863b0946 0x26c01b83a68137 0x25415a891500de)) (q (w 0x2245ca80a310ca 0x221406d813d028e 0x2b2468a40898946 0x4f40a38b95069e) (w 0x21c427d888501b6 0x1fca044c0890662 0x1ec43b4898b0452 0x26e11487fa812b)))) (q (q (q (w 0x331c3d887691316 0x7c443884fb0662 0x32e4428089027a 0x40644284fb0451) (w 0xb940cd8cff16cd 0xad448a8c5503a2 0x209455b82e313fe 0x19045a1894d05da)) (q (w 0xe6403e414789f6 0x1d2c22f8aa70216 0x51c3cf87990e82 0xf7c08086530306) (w 0x13ec3fd810f0252 0x3c432888504c2 0x4f404480cb0946 0x1f606d887103e2))) (q (q (w 0x1354083845b0e25 0x195c329818309a6 0x162044c8f30dda 0x13544bf8b7f0076) (w 0x1d043768769094e 0x1663cf87990f46 0x1d1434d8cd10c05 0x1fec43884fb065e)) (q (w 0x2d52065c2bb0572 0x1bc5a4879f0e96 0xf844bb40db84ee 0x32c06d41018962) (w 0x40434b882506c6 0x1e7c3a587410492 0x19bc5a487a30ed2 0x21940f8887109f6)))))))) (q (q (q (q (q (q (q (w 0x53a065c07d009e 0x39420885ef066a 0x1b1c39986ab0d0a 0x20dc02c82270d6e) (w 0x10bc06880fd072e 0x265425384a5043a 0x1da43cf87410f42 0x135401f84d30f46)) (q (w 0x13ec5a487990dda 0x2d243cc86b10196 0x21940f888710cde 0x25b201fc07d009e) (w 0x1bc0268d050356 0x5a425a84a701e6 0x1fec65982af1232 0x1d2c3a080cb007e))) (q (q (w 0x13c4328b490f3e 0x7c403e866f0c76 0x20da01fc87109f6 0x3344065c04f076e) (w 0xfe01f807d0cde 0x10442f781c30eed 0x1b1c39986ab01ca 0x3f41d98a6f0e46)) (q (w 0x10bc4c5803b072e 0x129426984d5043a 0x1d043768769094e 0x26543cf87990f46) (w 0x34c2068c4fb1692 0x135407a80b11222 0x1d8c2338707009a 0xbb4337898b0eca)))) (q (q (q (w 0x21c427d84a30c76 0x7c403e804f10ca 0x262a06dc03f0996 0x375a07ec4fb0446) (w 0x21c427d80db1422 0x212401f84cb03e2 0x244206dc03f0996 0x359c1768363033a)) (q (w 0xbb41da41079692 0x13ec67d8b49020e 0x19bc027886510e2 0xfc31a807d01b6) (w 0x157c3d487c6807f 0x1e7c3d18769020f 0x13ec0f880db007e 0x23461e403f90e2))) (q (q (w 0x12c43df83c10b4e 0x12941d6874b0f52 0x1e7c01f84830e82 0x157423c855f00fa) (w 0x13ec3d1876903e2 0x33445a440db90e2 0x19bc06d804f10ca 0x17fc2e4410b80fa)) (q (w 0x25941da8b6f13ae 0xbb42e8810b0e0a 0x19bc06d8b490c7a 0x13c432887109f6) (w 0x1f206dc03f00fa 0xf5c1e4410b8cca 0x11e405283410942 0x157c2ae804d024a))))) (q (q (q (q (w 0x128c0ec8019094e 0xdac4e782bb009e 0x21c401f81f109f6 0x6ea052c0db00fa) (w 0x101c052410f9042 0x1d04376876909a6 0x33ec3cf87990f46 0x219443884fb05b2)) (q (w 0xfc4db81f1009e 0x1f408583590af6 0x18244e781ac814b 0x36c15d807d014a) (w 0x49405740a5807e 0x1da4253855f009a 0x25d43cf87a30e82 0x11b42c68bff0c62))) (q (q (w 0x13ec00c81ad08e2 0x7c415d804f10e2 0x182c03e80a50cbe 0x2be01f80db0946) (w 0x2bc085c5a905bd 0xfc06d84a30c16 0x294331807d0cde 0x165c087403f80fa)) (q (w 0x16a401b823d13e6 0xbb42e8824e814b 0x13ec5a4863d1a2a 0x107c0e98622815f) (w 0x2712060c0c10b92 0xd40608c6b0282 0x33cc41240c184a6 0x1e9434d88110182)))) (q (q (q (w 0x6467c80a5015e 0x16a43198631106e 0x219443884fb0c76 0x1984337803f009e) (w 0x3242060c07d0cc6 0x35a06dc58f0942 0x3040f8858d0782 0x1f4330887109f6)) (q (w 0x169c67f80da8183 0x13c25186610182 0x402060c03f00fa 0x1e8c3a0874b0ed2) (w 0x208411e8bad0f3e 0xf0411b858d0bfe 0x36e27d80d71022 0x1da435b898b079d))) (q (q (w 0x1e8c02c84570736 0x35c41b80db088a 0x15e427d8821047a 0xfc027886503e2) (w 0x16603e866f10e2 0x163c0db81530535 0x2f42ff8c930b1a 0x1f4060803f00b2)) (q (w 0x2bc291806080b3 0x18cc05285ff1926 0x13ec33780590b52 0x30403e804f10ca) (w 0x83411e405990e2 0x132c01f80df09f6 0x21c403e80590b4e 0xaa43e3405983e2)))))) (q (q (q (q (q (w 0xfc43884fb1022 0x16603e866f00b2 0x20443e3859f0ff5 0x7c401f887109f6) (w 0x3442b9868480c3 0x371c09a83090da2 0x12c41e5805700a2 0x157c3a48b5501fe)) (q (w 0x371a028c4fb0ec6 0x1d043cf89e51386 0x1d243b18051094e 0xe5c00e405189f6) (w 0x12944e1816109a6 0x23dc3cd8707038e 0x21f429584fb00a2 0x29c200ec4fb129a))) (q (q (w 0x189c34b80e50476 0x157c1ca810101fe 0x2d4c2fe8b5509aa 0x1d2c3768769094e) (w 0x1e7c3cc87a30e82 0x22c3fd84fb003a 0x219443881f100c2 0x7602c807d009e)) (q (w 0xa8a028c2830fad 0x8f43cf80578e96 0x13c438806189f6 0x12c2045c03f00fa) (w 0x2962ae847912de 0xfe42258b8f1b35 0x27143a0840707ea 0x18e4077879f088a)))) (q (q (q (w 0xb1c2ef823d1042 0x13ec522808b0996 0x2194251851b10e2 0xfc02c81f1009e) (w 0x18ec00e807d0cde 0x2b34271830c8117 0x13544ba8b4902c2 0x1d8c3cf89e509a6)) (q (w 0x23dc3a0891f0dda 0x13ec25184a70e7a 0x924027886510e2 0x7403e82d303e2) (w 0x1e2c0268dc90726 0x16c426582c715ca 0x1f4027801d0942 0x21c67040af8946))) (q (q (w 0x10e07680430246 0x1ae456b839709c5 0x12943ae84d309aa 0x1d2c3768769094e) (w 0x1e7c3cc87a30e82 0xbb45c786410852 0x39a043c2d309f6 0x21c51282e30086)) (q (w 0x7c44328871015e 0x12842d8866f007e 0xd9c251804f003a 0x22c3038605006a) (w 0x247c151404380fa 0x1f402788710e7a 0x18dc207408b807e 0x7dc2e58463185e))))) (q (q (q (q (w 0x97438880230396 0x1341d6825916da 0x21c04584a7094a 0x128c2d884a1015e) (w 0x13c432887109f6 0x1f4337803f03e2 0x2a2021c043003a 0x157c037804d024a)) (q (w 0x132c1638b55094e 0x1d043a5876900c2 0x13ec11e879f0f46 0x1f4027886510e2) (w 0x10c01f81f1003a 0xb140b889508087 0x13c432887109f6 0x18ec00e807d03e2))) (q (q (w 0x10c42440618086 0x3542428002810f 0x1d943b1877308ce 0x21c07e898b060a) (w 0x13c432887109f6 0x128c31d807d03e2 0x10c02c80610df2 0x96402684668007)) (q (w 0x3f4163876505da 0xc42582d11316 0x219443884fb0946 0x7c402c803f009e) (w 0x10c31d801d00fa 0x16443884fb0856 0x10c03e866f03e2 0xfe337807c8007)))) (q (q (q (w 0x92441b803910f9 0x740f88003104a 0xe01f887100b2 0x74c00ec12d05d1) (w 0x12dc3d2403993fe 0x10e4828048807f 0x126279863b0205 0xb9402ccc6b05f9)) (q (w 0x179c20380b10b8e 0x4a426984d50662 0x1bb429b8b5716e6 0x18ec68a879911e6) (w 0x128c051886509e6 0x186001866d110a 0x18ec25184c50086 0xc33c80030cda))) (q (q (w 0x21e33c800280fb 0x19b44428695106d 0x24457287c70006 0x131403e8087104a) (w 0x10c3fd80030cda 0x128c001866d098a 0x25ec40340438c76 0x2b7a03ec4f308a2)) (q (w 0x1f43de87b9067a 0x1edc15587ec80fb 0x1f6267807d0fe2 0x21e34380890e79) (w 0x22e2f381751859 0x19b4442807d10c9 0x22c103407d8006 0x1eac40882651162))))))) (q (q (q (q (q (q (w 0x2734108828b0df6 0x1f400780a3104a 0x19b4251888500f6 0x864521407d8006) (w 0xa2c16787ab1666 0x19b444288250122 0x1fec03e84c90946 0xbd46bf408b8006)) (q (w 0x1e6416788f31666 0x28c43281090092 0x221403e84c90116 0x1fec25180030cda) (w 0x2e52024c0030cf2 0x19e4336888500c2 0xfec42440618006 0x1841f3815d10ca))) (q (q (w 0xc33688850992 0x18602480430946 0x1d043cf894d0d9d 0x1fec27980550406) (w 0x18ec1f388650f8e 0x18402480030946 0x1f1c3a0868680ab 0x1f625181090f3e)) (q (w 0x1f1c44882f5010d 0x22143fd807d06ee 0x12413080030cda 0x2194279805500c2) (w 0x1240518b948093 0x19b444284a300aa 0x20405640498006 0xbd46c540558272)))) (q (q (q (w 0x23dc3cd81b280c3 0x8b4070407d8092 0xc33684a3110a 0xac40b24087847e) (w 0x1ed2045c5a9185a 0x2f9c045850311aa 0x179c57686fb0e32 0x3c021863b010e)) (q (w 0x8fc001866d0422 0x20dc25180a3104a 0x307c41b40879022 0x20940438821156a) (w 0x19b425188850146 0xa7412540878006 0x21c43288111aea 0x21e001866d110a))) (q (q (w 0x2d6c17281b10839 0xbb4058800904ae 0x1e6c3838b4909aa 0x182004c4f30946) (w 0x14dc14c80090f56 0xb1c31c866d110a 0x13cc00184c90092 0x98c070400990ca)) (q (w 0x1c5c0df85d111e6 0xa245f38345064a 0x18a441b87e1199e 0x19b40518825110a) (w 0x2ccc40884a30006 0x13241638009001e 0x1242518003010e 0x23240ca88ba8013))))) (q (q (q (q (w 0x132402a4061814e 0xabc33680610346 0x2ad407840558032 0x209402a893b1042) (w 0x128c00780a307ce 0x10c001866d110a 0x1eaa021c0090092 0x10c4328b5700fa)) (q (w 0xc3368885106e 0x1f43a440438012 0xc336888516ba 0x21940518a5880ab) (w 0xcc413b806f00aa 0x19b444284a30086 0x12400482af0006 0x215c001c0030cf2))) (q (q (w 0x10e19e80dc8013 0x19b444282f50fcd 0x22bc3cc88f300da 0x10c44240499042) (w 0xa443d540438cda 0x36202ac8250aa6 0x1eac3cd863f0ba2 0x1541cc82490c76)) (q (w 0x204424b886505ea 0x221402483030086 0x20dc43e80090cda 0x27fc30681928087) (w 0x13bc307404983a6 0x34dc2378baa80ab 0x220a03ec5cd0b92 0xee413e40878006)))) (q (q (q (w 0x86c10f838305c6 0xbac18f81168117 0xee417540a785c6 0x1a049c093015b) (w 0x27fc6bc811b01d2 0x2f628c80ce815f 0x30613c8bd3169d 0x21c2067c3010499)) (q (w 0x3463d787430376 0x21f206ac7090715 0x1d6a06bc849135e 0xff426780d514ae) (w 0x36633388850c76 0xb8a06dc0bd03c1 0x99c3f2401d803a 0x20ec443816d052e))) (q (q (w 0x174400e81bf0b7a 0x1a431d83fd0c9e 0xaec30140dd806e 0x56c16d82750572) (w 0x37417687b30d36 0x1d0c06d849915aa 0x1f9c3d587790f5e 0xff43338a57110a)) (q (w 0x32cc33a80690c76 0x21c4275809481b7 0xff44328a5716e6 0xc4418037003e) (w 0x12941d680a4812b 0x1ec43a0874b0ed2 0x2962758b730f5a 0xdc1fe801510e2)))))) (q (q (q (q (q (w 0x143c19040df8006 0x169c52b80df0572 0xff443280950c16 0x41a04ac003006e) (w 0x2214275852919fe 0x1da44c5884901bf 0x13ac32987ad0f62 0x22144328529006e)) (q (w 0x18ec1fe887110ae 0x39e004888281c3 0x1bc076c24b1109 0x147c1908beb0662) (w 0xae40518865031e 0xcc45578cc681df 0x21f2078c2b904ee 0x3c4037886502de))) (q (q (w 0x28c44287e314ae 0x18ec1fe80ef0cce 0x8cc4fd40fd81ce 0x27463682731172) (w 0x32415c84cd01e2 0x18c44428675003e 0x28c52b80e101fa 0x18ec1fe80ef0cce)) (q (w 0xfcc465409d81ce 0x7cc4fd8487082a 0x3c6327831d1182 0x135402680b101f1) (w 0x22d4461809f094e 0x1eac3a0870701e2 0x331c10781430f5a 0xae413b833106c2)))) (q (q (q (w 0x221433a801f0192 0x3f4318886510ae 0x199c0518a5701c2 0x18ec1fe805f01de) (w 0x3be073809d19fe 0x20a06fc76901bd 0x3c446580350832 0x230446183f307ee)) (q (w 0x22e4172823313f6 0x2194076833117b2 0x19d400f80c90572 0x199c07080fd0c62) (w 0x18ec1fe805f0146 0x33fc0778b6700de 0x215a02fc0e7013a 0x5ec354408389d6))) (q (q (w 0x1c8400280b51152 0x25e421684110e72 0x1f8441b822b02f2 0x2b0c43940058ee6) (w 0xfc446182e8813b 0x20d42e88644816b 0x134c27484eb0c9e 0x2d40df82db000a)) (q (w 0x113419885b10162 0x1642b87e10be2 0x274002809f09a9 0x1ecc3a587070e86) (w 0xd43d687ab0f5e 0xcc41b0835f198e 0x1bc02f85970cea 0x295c25083c90726))))) (q (q (q (q (w 0x199c442863b07fa 0x66a002c0a310ca 0x28c053827503a2 0x1284002863300be) (w 0x28c2508d710146 0x230c2e3400580be 0xe9c08e85e705ca 0x2760378b671856)) (q (w 0x171c0d685db1979 0x2045848b0704e6 0xf241d483ab013a 0x12c27480f88103) (w 0x11dc20383ab09a6 0x12e010831f092a 0x12c45a8a210049 0x50c5ab87ab0e0e))) (q (q (w 0x24241b68b1b00d6 0x161c2c4833106c2 0x153c040827904ee 0x18cc318888514ae) (w 0x19d400f88650cce 0x28c250863b07fa 0x1402f85a70032 0x16341e081ea800b)) (q (w 0xd8c1de88850c02 0x14432833106c2 0xf041f440258146 0x1d2c4798a170ca6) (w 0x3652025c7650ec2 0x194452b804b013e 0x18ec1fe80a310ca 0x48c18f814480d7)))) (q (q (q (w 0xf4c06283c905ca 0x20660d858d126e 0x9f42c5863517d1 0x180402f801504ee) (w 0x2214035860b0102 0x128401286670a9e 0x18ec1fe80050146 0x2042f3850f0cea)) (q (w 0x22142a7806b0c16 0x219425080250cce 0x28c31d83fd0cea 0xd7c0454025800a) (w 0x221452b8ba680d7 0xff4051833106c6 0x17c41f140818c76 0x24c13b808b8576))) (q (q (w 0x28c0cd803303a2 0x22c13a409d80be 0x221452b80d7013a 0x19d400f80a30cce) (w 0x2d3a04ec63b07fa 0x2214125806f0116 0x27419883630102 0x7c02f80a310ca)) (q (w 0x20631d83fd0cea 0x2adc56285f10461 0x21c442b84eb014a 0x199c4428a57002a) (w 0x942508081065a 0x7c02f8865000a 0x28c31d83fd0cea 0x199c04a8884800b))))))))) (q (q (q (q (q (q (q (q (w 0x26a00ac0050146 0x295c329887d121a 0x13ac00a8667110a 0x4400f80a310ca) (w 0x215c002863b07fa 0x39c31d83fd10e2 0x1eac3cd8514800b 0xbf401c401196e6)) (q (w 0x95426f8c6b03c2 0x219400286290022 0x137c41040158c76 0x23a012c0050ba2) (w 0xe643e8885071e 0x2f6c1f8806b0c29 0x174441081e1068e 0xe43f08307000a))) (q (q (w 0x20dc43e89190b2e 0x12f444288650ff6 0xe600286790086 0x5641b80250029) (w 0x78463588bf0039 0x179c12a84df068e 0x5415786c90c8a 0x57441b80250fc2)) (q (w 0x18a425e86790072 0x18ec4428865000a 0x1fe41818834802b 0x19fa00eca050c7e) (w 0x31e2012c0150c76 0x190417689ff008e 0x4a424c80890f32 0x2214002826105a6)))) (q (q (q (w 0xad448a834f06ee 0x219452b887109de 0x1f8200ac025002a 0x257c012c87d0b3a) (w 0x173c2f38d448073 0x111c05884d9080e 0x174446187070e86 0x335403e87ab0f5e)) (q (w 0x61c38580250072 0x140ba819502b6 0x19d41fe8865110a 0x37202fc0151106) (w 0x2f433a864f06e2 0x12035ccb3000a 0x2a143fd408181b6 0xc7c04082eb0662))) (q (q (w 0x1d0c34d806b05da 0x1eac3d787b30ef2 0x220c00f88850fce 0x1d346e24081802a) (w 0x220c00f8081088e 0x1f9a040c05f002a 0x45c13e408999aa 0xe22045c31f05ba)) (q (w 0x7c327806b0bba 0x1eac3bc8005017a 0x1f82035c7af0e86 0x224035808b0102) (w 0x17c00a8883110a 0x544418675106e 0x1d342a3817280d7 0x14a403540819b8a))))) (q (q (q (q (w 0xff4442886510e2 0x36466d406b802a 0x1bdc3d685970ee6 0xae452b82510112) (w 0x2194442806b04ce 0x1400a888307fa 0x143c13c406b80be 0x22644282d70c66)) (q (w 0xd7c09f80931aa1 0x17c2d38473067e 0x54441806b01aa 0x35401b8089000a) (w 0x54441886500d6 0x140f0805f000a 0x319438c8602802b 0x7f4176882110e2))) (q (q (w 0x19bc0ca8beb0576 0x5433688651106 0x56c0568a0880bf 0x291408f857a80d7) (w 0x1ac5f582bb010a 0x1a035c01506c6 0x282460380e90a9a 0x17c035827d0c36)) (q (w 0x78400a866706c6 0x784002405f800a 0x12617e804880d7 0x1ab40748c9911fe) (w 0xf344ff8d7903a6 0x19bc333805f00d6 0x5202fc01506c6 0x2efc3cf406b8cce)))) (q (q (q (w 0x2444176879d0c82 0x19b424c804703e2 0x9dc03780051322 0x541b1805f0572) (w 0x1200ac06b1106 0x1fea002c015092e 0x1ab459e40158086 0x11e11788828087)) (q (w 0x134a02fc4bd0ad9 0x10dc02f81f10f3a 0x11c1438b93080e 0x19543d5879b0e0e) (w 0x10c08a8367110a 0xc6409385e71846 0xd1c22382ed171e 0x220c198800503c2))) (q (q (w 0x11e24b8865003e 0xc3c68c84470089 0xa1a023c499008e 0x162035c1d308fe) (w 0x78422388c3008e 0x22617f887080b3 0x784223838500b1 0x1fc0ba808080b3)) (q (w 0x22e002813b0b76 0x20046e284bf035d 0x23940c485a907b2 0x14743e8400b8016) (w 0x992047c7f10fe6 0x23c11b8be100a2 0x2040ba858b187a 0x1bf43a1808b0016)))))) (q (q (q (q (q (w 0x185432e87ad0f5e 0x221402f8a570426 0xd4446d81150c1a 0x10dc2f38c23006a) (w 0x330c1f880230872 0x1640c98b9317b6 0x7840e9844700d6 0x144088497008e)) (q (w 0x199c635400b8662 0x1402183dd01d6 0x4b401080fb0232 0x2c17084970932) (w 0x8c33a8c6a8047 0x125c096802101f6 0x784005849905c2 0x2c4f881e08017))) (q (q (w 0x1d411087b68047 0x2bf44244043897a 0x1463d18769008f 0x4ea021c043074d) (w 0x1eb437e874b0546 0x206359865280b3 0x35e44ff80e90091 0x110c21b8b928093)) (q (w 0x15b433c8049171e 0x1ac05784bd0ce6 0x27fc07480070222 0x2c0f08d79092e) (w 0x19415188708117 0xe8c0358005095e 0x27fc07480070062 0x101c26c87570e96)))) (q (q (q (w 0x219404581f11726 0x7846bc80b1092e 0x1644282406b8016 0xf640e4825b1782) (w 0x130c25586350c62 0x1d5c3a5806b097e 0x145c9840709b2 0x1c01880b10932)) (q (w 0x125c4328d7901d2 0x27fc18b808b03e2 0x1352035c00b03c2 0x1e64376887100aa) (w 0xbb403585d10c7e 0x125c4328d790162 0x27fc045888303e2 0x136202ac00b03c2))) (q (q (w 0x7c42f384070102 0x24ac66a406b910a 0x1ac5c940818ba2 0x12433788850102) (w 0x8c44181f100aa 0x27fc05882ed10ca 0x2c0f08d79092e 0x2bfc3d540498116)) (q (w 0x1c2c5c981e3080e 0x19d433388b5110a 0x3a4058808b0092 0x21940f089ff1af2) (w 0x2c01185e7092e 0x28c250400b800a 0x2cb42c640238016 0xf741d585ce8093))))) (q (q (q (q (w 0x22b202ac00b0146 0x102c13484b50a62 0x1eb43a086fd0e96 0x20440d48d7f00f6) (w 0x7aa035ca57110a 0x204402483c11aea 0x124550806a8093 0x1261c9888510ca)) (q (w 0x199c00f80a3000a 0x1142a840818cea 0xd405f808105ca 0x8c005805503a2) (w 0x11632488b51186 0x3ac024800d05c9 0x28c00280450066 0x19d4333801f0016))) (q (q (w 0x3601188c3116a 0x1400685c30449 0x3633a86671186 0x1ac22087ab1afd) (w 0x295a011c579110a 0xce00580a30cce 0x2ea022c01f0ff5 0x1a3436580e5019e)) (q (w 0x134c01e8105073e 0x54437a870709aa 0xf144c487ad0f56 0x8dc1408927031a) (w 0xb4c4428b13007b 0x28c43280051022 0x199c02280330016 0x20c427588348093)))) (q (q (q (w 0x52c0ff802c80ab 0xa041e28be10046 0x13ac3fa8237131e 0x1e43d9869b0dea) (w 0x1d2c37e84b500ee 0x221402a89270f5a 0x8e0d088651022 0x57c1be85a90369)) (q (w 0xa040d482cf02ea 0x4ec2dd8237131e 0x1bd419e80230ff2 0x1ecc34d87ad0dfa) (w 0x21944088055124e 0x13ac3ed4023910a 0x23741be822b0fbe 0x249c3d9869b0046))) (q (q (w 0x199c4428055067a 0x124274864f05da 0x219400288110066 0x19d400f800b0146) (w 0x2c073400d801a 0x2c42b400d801a 0xcec51a400b8006 0x1b2c35b80e500b6)) (q (w 0x52c1cf868d0d0a 0xff2011c0d30076 0x21c2005c00d0016 0x3642b800307fa) (w 0x13ac294803d0ff5 0x28c43282d3001a 0x144088885003e 0x20dc42b80031106))))))) (q (q (q (q (q (q (w 0x215c00188830cea 0x215c00188830cce 0x1a402c81e2801b 0x199c442800b006e) (w 0x1fc3398033800a 0x15c6a6403b801a 0x15e37e8bd10093 0x1fc43fc81310f6d)) (q (w 0x7c403d805710ca 0x2194410801d0f3e 0x2c00288111106 0xf0402484ba80af) (w 0x1d2c0f885a90b22 0x7402b81750f3e 0x220c00588651042 0x2044006807f0076))) (q (q (w 0x126005806d000a 0x31c0c481cd0805 0x18fc17685a903c2 0x1e6c01d88831042) (w 0xdc34081e30f56 0x19b4442800b001a 0x148201dc0050092 0x1262ae855f0906)) (q (w 0x2044036804310c9 0xdc599837700fe 0x19d4441867903e2 0x1433788850016) (w 0xee006803b0596 0x16a401d8475053d 0x4dc3da403b801a 0x31943a482a28087)))) (q (q (q (w 0xec00681131042 0x13c4328883000a 0x19fc438801f0016 0x20840444057803e) (w 0x221401b868110ca 0x2c02b866f00b3 0xe4202bc01f1106 0x17a02dc0570cda)) (q (w 0x187c1c08479024a 0x1d0c01b805f999e 0x13a43d9869b0f5e 0x44c281833d0252) (w 0x204402d8c210076 0x19e43368885000a 0x220c005800d00ae 0x7b4577406b803e))) (q (q (w 0x4840db8403006a 0xbb441b806b00ba 0xec44185a70c7e 0x30843d5879b099e) (w 0x19b4442800500b6 0x2c00f80570cf2 0x1c0108bca806b 0xb9408d8d851712)) (q (w 0x17448184bd0076 0x15c336800d0cf2 0x1e6c44185c5000a 0x22140028c210f56) (w 0x7c02b86790cda 0x140c02f40078016 0x1c3d9869b0226 0xcf401a84cf09d2))))) (q (q (q (q (w 0x1ebc3a18999106e 0x19e401b805b1842 0xec00f8883001a 0x15c33688850016) (w 0x208430780051022 0x34005801f1106 0x19e40088836800f 0x22143408865006e)) (q (w 0x2c003866d07fa 0x220c00580588023 0x14c0118bf2803f 0x8dc31388370606) (w 0x1bd437687fb09aa 0x1e7c3cc8719088a 0x21c400e84ef18ca 0x128c002881105a6))) (q (q (w 0x4444181f1000e 0x4a200ec865001a 0x7433788850f3a 0x4444181f10016) (w 0x31a00ec00d092e 0xbc09f81e106aa 0x23b40ba833f0806 0x20443c485a704fe)) (q (w 0x1c01d800d000a 0x86442800b006e 0x35d4010893b01a1 0x204433a87fb046e) (w 0x221432980070076 0x740348a57006e 0x199c00280110016 0xcf41d04011803a)))) (q (q (q (w 0xcc2df883704fe 0x194c3d9869b05da 0x1c33a88710a52 0x1a443283fd0076) (w 0x20443338885006e 0x2084441800d000a 0x932006c00b0022 0x2b4441b804d11ba)) (q (w 0x8dc18f82ed0066 0x194c3d686f50ff6 0x1c33a88710a52 0xdc034886507fa) (w 0x144088667110a 0x208444186330c62 0x169c00c800b0022 0x20da006c03b001a))) (q (q (w 0x21c44428529007a 0x1fec43284e90cce 0xff403486750c9e 0x204416988211106) (w 0x1744003800b000a 0x2a5a003c00d0022 0x1944003800b000a 0x362cb8639058a)) (q (w 0x9ac00684bd04bd 0x1440883770ff6 0x1e6c31f82ed115e 0x814351400d8f56) (w 0xc4427a840d1736 0x136c429885b194e 0x38c182800d0146 0x1c005863d0c7e)))))) (q (q (q (q (q (w 0x14408833d0ca2 0x363d5879b0006 0x1c00585fb0ca9 0x2c2fd40118ca2) (w 0x25a200ec651000e 0x1c66487fb08ea 0x22bc00687ad0ee6 0xcf400887ab0f36)) (q (w 0x2c1bb80051022 0xc1412189488043 0x2e6c0bf831109ee 0x2164653863d0c7e) (w 0x84051885310b6 0x1c005800d003a 0x1e6c3d687730006 0x204419e80110f56))) (q (q (w 0x2c410400d800a 0x1cec43f400d801a 0x331c3d58045046e 0x220c00383fd067a) (w 0x14408800b001a 0x34003887c801b 0x460018c56801b 0x34442801d90ae)) (q (w 0x12fc57287e08043 0x1dc442487c7170e 0x1e7463285950552 0x32cc43f882110e2) (w 0xdc00380051022 0xddc33388830016 0x2214336804f10ca 0x1c43e8021001a)))) (q (q (q (w 0x19d4337801e800b 0x20dc33c8005106e 0x26e44174005800a 0x1e0eb883b1072) (w 0x2e42b8675010d 0x33b2006c01507f9 0x1c6a00ac66d000a 0x1f845f387c706ca)) (q (w 0x20941fe8885106e 0x541578811058e 0x2a4a00fc66d000a 0x8ac43e837d19ea) (w 0x209417983390fc2 0x7c3c48837000a 0x7e1fe866d110a 0x310c0fa832b095d))) (q (q (w 0x1f1c19482ad00ca 0x1f8414482a11022 0x1400a801f106e 0x5625e83fd0c76) (w 0x20445ca838d0f8d 0x18e42d782890542 0x19b444284bd04fe 0x20dc00a87e1000a)) (q (w 0x1ecc34d83a0802b 0x2194179833916ae 0xff43368885092e 0x20dc00a8005104a) (w 0x9bc46a87b6802b 0x2d5c3d687ab0dfa 0x273413f849710ca 0x2ccc03f88110422))))) (q (q (q (q (w 0x14412800d0e12 0x12f4336888507fa 0x2eec43e400d802a 0x2d5c3d6874b1092) (w 0x20dc23a88650672 0x12f400a800d11ea 0x14412866d110a 0x2ab4540400d892e)) (q (w 0x2094408823f16f6 0x241fe4015800a 0x364388009801a 0x6407a8c430785) (w 0x140ed80650652 0x7e37b84c30012 0x1bc2010c099004d 0x5e2d4808d002e))) (q (q (w 0x8e3c5834d169d 0x3430980050e01 0x1fc089402785f6 0x14013802f871a) (w 0x1401782fa804f 0xd600481f88067 0x2b841ce82f108b9 0x2c342188b8102ee)) (q (w 0x1a6c25887bd0f6a 0x1d0437e874b0ed2 0x1ecc501807500f2 0x8fc1f287ad0f62) (w 0xabc408821113d2 0x209413f82c5058e 0x22140068613000a 0x3430984008077)))) (q (q (q (w 0x19fa01ec7ad0e96 0xf44f440458012 0x184c0028825019a 0x13c01d8885001a) (w 0x174419b403d804e 0x9c40dd86010142 0xfbc4a083e90b1a 0x854004800d0c72)) (q (w 0x2324472806906fe 0x124c45a8a3e80a7 0x2c6c055803100c6 0x6449d80530c62) (w 0xeec1e0806f11ca 0xdfc24e84b1096a 0x85401d80691192 0x1eb43a58027007a))) (q (q (w 0x244f487af0e86 0x13c4428005104a 0x9c073800d0c26 0x18c467c85a08063) (w 0x1c2406180610032 0x85401880e700d2 0x14027803b007a 0xc9c4b24031804e)) (q (w 0x22d41d581d5078e 0x143c580631b92 0x238201dc709058e 0xdcc1e08cf90c62) (w 0x23fc50b819706ea 0x1eb4037874b11d6 0xec01b8b73074e 0x219425087090032)))))))) (q (q (q (w 0x85416380050062 0xee3338885004e 0x158c2af84eb1b3d 0x27b41bd8054807b) (w 0x2fdc09180b109aa 0x16340ba86011756 0x14412800907de 0x16a423d4053824a)) (q (w 0xdbc2a7805280af 0x1bf40f583c11022 0x1eac38386ef0f5a 0x1da401e812500ae) (w 0x184c41289e90f62 0x844125806f001a 0x9c00480050076 0xc44328667110a))) (q (q (w 0x1aba029c2c7042a 0x55434680b30382 0x16611f89ed05aa 0x16424084ed16d5) (w 0x2384226883706f6 0x16440ba8bf700a6 0x1da401e812500ae 0x1dc03c86fd0dde)) (q (w 0x1ec41ce83c100de 0x7ac12587ad0f56 0x204410889e90862 0x209433388850076) (w 0x21940068613000a 0x2410a82c70062 0x3b804e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229256563482677),(1,16711131221),(2,2039995),(3,8634112177569091027008),(4,16711950528),(5,16711844033),(6,16711680096),(7,136904634491092),(8,17114800213),(10,6288163540791531950172864290209848),(11,77078208519418396565381272),(13,1144037462735388731),(14,17114800340),(15,623997043291280436361470214297),(16,76473745578097429324300441),(17,5050889508109426331045696722190488),(18,15436415081),(19,1121523315104022709),(20,117110136447129),(21,905329640121639065),(22,6936836653535033908841005980041234),(23,9187518997331751379097),(24,1121523315506675893),(25,1121523315103948981),(26,136904902926528),(27,16712024175),(28,9371999958212369170470),(29,9335174024610727764121),(31,14057427896047601123388),(32,64079857656638373778096279),(33,103369356367660036628340776),(34,139654890201280),(35,1585377026507505755),(36,106392851688491549043966044),(37,13024446278154609999963),(39,2089179),(40,1715981415701250139),(42,8265096213702239805504),(54,16712024283),(57,3357600187830067519513),(62,9372008968164564353191),(63,1121523315103834265),(65,116554742866011),(66,89620802109591),(70,77078208523943437877567657),(72,139650460352565),(75,15385706074185893634101),(76,9335174014715727093913),(96,569516497928940579173858214038),(101,77078208343773063161028669),(111,8702196142255621831458936159166549),(121,347129889992126350230687640123301476810920),(123,14094321378694710280251),(133,616563963295298339841533993129),(134,210563389702217),(149,37782990615081070539317301),(151,3579091738696364564505),(155,1540284404982013977),(172,9187528014422650347573),(177,22972025781609006702493714),(188,13208364209916566904867),(192,1008911878170533913),(194,8560118007651766681736),(210,89464347867006408832876569),(211,959370087072440473),(220,1044962120096473257),(222,123157382684724),(226,215511728971806),(228,1121495824360300692),(237,75263897371727973898723464),(239,75263454514756167862075544),(240,1745058),(244,579425459442443066675743588377),(247,871579309156577703223611867201),(248,1835103),(255,11806208974138999431207),(260,42208039758151441987300254151406428329),(261,210565000290326),(264,1144019870952112191),(265,105565935509676),(266,1121523314298626201),(276,948300457066465794296891637813),(290,1135030266031145053),(291,423374103060602905),(293,69825095778326),(296,828762947891519640),(307,1121513418693992617),(310,767592950577441177172701536281),(317,1044962121841442985),(327,92362802389017),(329,1044962119492493478),(337,1540350931543195745),(351,959372836119945369),(353,16980582526),(356,126452360814665),(358,1121523864859844761),(371,1139511872942481556),(379,6490846498364869524394673567178805),(380,7017946483399515119045175660609570),(383,4686036005156035502171),(393,76775608125129665990312110),(394,792349332810826065919706038332),(397,93700237387201062685048934),(429,28253601862),(430,591806371656681200916488446126),(442,1144028117692047546),(444,1039908020453244319301531992129),(451,2031720),(460,210015244574811),(466,76775054668764258839740568),(479,1121523866067722409),(484,13020446871),(488,38386973850978080128311321),(493,1121513418694000809),(498,4685909876325432614934),(529,105565331071033),(536,572011035054530615),(548,75264118597542821405933727),(556,871586562711576488783878529108),(565,16644374633),(570,1121513418693976233),(583,3800466180031243837513),(584,554663031879339624254310940756),(592,14631469219),(604,1540282754305286169),(627,41875225666782005251897739189076607032),(641,864791195288797241),(661,463924094040711241),(666,188023401308239),(674,16711688288),(681,14094348405793992204382),(695,1638521),(703,1612349146718330947),(716,1884281),(730,16711991515),(735,1121523864859771033),(769,11806925119055035826236),(773,1121523314298642585),(776,1540354223970377753),(777,794719),(787,28253634610),(805,7084360464604894593083),(821,105564391546937),(833,69822882502625414641688712),(836,216058464321554),(837,1121496924677111869),(838,218257487577106),(845,3547457),(849,217708402933788),(878,3449129),(879,1711436584052072507),(880,16711688318),(886,3383643),(887,3416379),(891,1121523864859762841),(894,3449143),(899,3416411),(900,136904701305001),(928,3449173),(929,3481969),(933,3449175),(948,3514721),(953,3449191),(954,3481959),(963,22952861790),(964,1121523315104096440),(969,1711466822836650043),(973,3416445),(1011,1720503715952058462),(1038,767592344971126034494074978376),(1102,16644882537),(1106,991335),(1114,139104127639708),(1117,1121500773102297254),(1119,1071985916615409820),(1129,93695551328666912121307177),(1141,1121496924677259414),(1144,1711436584387829820),(1146,1121523315305259177),(1149,824258248953872534),(1151,1121500773102297238),(1164,1121523865061089461),(1170,1072120154173885306020161028156),(1175,1720444883153936439),(1202,1121499673590669476),(1203,210015244632161),(1215,12986944728738600329241),(1217,8120705049),(1218,14094348405790032511035),(1219,3137847),(1220,38386863053415099488682022),(1221,1585320401457348681),(1222,108202919607636519910039593),(1254,102266796671027),(1258,11437445232199628939305),(1261,7822284278447064383545),(1271,1040435979876753577),(1289,93699573304412208104112187),(1312,1720444882952609847),(1317,911194599560890415535616696344),(1322,11437260581316170539046),(1323,139653010899039),(1326,76775497467183221869854878),(1328,1008926177526276180),(1331,123153825980489),(1337,115758226319839991343521842),(1345,231454110629961),(1347,3137857),(1348,38386973733882840616443929),(1354,11806353092076122742809),(1359,31132717844412317951049746),(1361,1035951068121260128),(1367,210571913396318),(1375,102266125508775),(1377,188025011970070),(1378,1035926878865449012),(1392,11806208974139200823337),(1405,1585320401457225760),(1406,1585320401323122761),(1409,12765583799854018551837),(1416,92367097372725),(1422,15436079215),(1439,8707921675158453280930),(1456,188022998655046),(1457,1540287703919845449),(1468,954864288220348568),(1499,13577366648683770683437),(1501,1540300898462031945),(1513,7822248249101296885912),(1527,119860593524939),(1536,11474739607242592477278),(1548,4686035996358868475963),(1557,107212988154007),(1560,69825901371465),(1569,9298154414233064259749),(1579,17114800252),(1586,1878069771338784859),(1594,1040435979809628329),(1597,1040437629076971670),(1623,15033426015),(1625,15705358435),(1631,1144037463138140328),(1635,1720501516526149694),(1637,16913350765),(1647,100067638714425),(1651,13208922725546104193088),(1653,100065759666233),(1661,1711473424000327772),(1662,1891617409095147612),(1663,136902687924377),(1668,9371900854832117121108),(1678,105565600006207),(1680,115461049885357062149365854),(1688,864793395117137981),(1691,139654017630367),(1696,7822284278442500808763),(1778,105565196853305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x24151868b0c05 0x1a6c253804d001a 0x1d943b687410e96 0x23d442b84eb0092) (w 0x21940068613099a 0x9c004803b0062 0x25fc02582c2807b 0xec30988370f8e)) (q (w 0xc4432800d09d6 0x1f6a025c03d0b4e 0x199c442820907a2 0x20c41238811055e) (w 0x209401e804b0f82 0x21940068613000a 0xee013803b0062 0x11418a80171425))) (q (q (w 0x1a6c57e8843042a 0x1e8c3d286fd0ed2 0x20c417986df0f3e 0xec44182450006) (w 0x2094013803110ca 0x5e0068009000a 0x144128d4109cd 0x9e44180030012)) (q (w 0x2a2018c06305cd 0x1bc02681250996 0x92c253855f103a 0x1da442b84eb1316) (w 0x219452b87410dfa 0x331c00787ad0f62 0x24163800d0042 0x141088017110a)))) (q (q (q (w 0x3064418403b808a 0x220c00f82450006 0x7e0048005104a 0x2cfc2248a5d1175) (w 0x8401884a1116a 0xec2da8a57003e 0xb1c00b8009000a 0x2abc2a9401f910a)) (q (w 0x344428529000a 0x5c2da886519fe 0xc60e481e08043 0x124200fc021003d) (w 0x7a010c85914c2 0x310c257401d803a 0x141fa81a704b6 0xb1c2df800903b6))) (q (q (w 0x6201dc0650986 0x194333803b0062 0x2400f801d03b6 0x1e8c3b48048803b) (w 0x7400481f119f6 0x13c43284ef000a 0x5200fc883001a 0x261c00a40319802)) (q (w 0x8442818030802b 0x112018c885000a 0x13bc247401f803e 0x4342a9403d801a) (w 0x14442852d1092 0x3400b801f0cce 0x1140f78838808b 0x14b42a987b10ed2))))) (q (q (q (q (w 0x7400b800d0012 0x1400f8667110a 0x240f88030803f 0x4dc4ea87bc8063) (w 0x1bf43a5831b0086 0x20440068005104a 0x13c43284ef19fa 0x3400288830062)) (q (w 0x84400a8cc68063 0x240028667110a 0x7c23a8503002e 0x7423a8031003a) (w 0x3ca00ac017003e 0x23fc0428d370cce 0x259403388bf06ba 0x55c0ad819104b6))) (q (q (w 0x54157802304a2 0x5c002801f08ea 0x7c42af4015803a 0x1da400687c10266) (w 0x209441886df0f46 0x7e0048003000a 0xc60048883048a 0x10e00784a103bd)) (q (w 0x1f42ed8bef0b9d 0xc4c5bc816b157e 0x23ec47f818b06ea 0x295c2a9820b00de) (w 0xc40218667110a 0x3c432801d0012 0xabc0028017002a 0x9c00189da8063)))) (q (q (q (w 0x199c1d240279106 0xc40138009000a 0x5c00a800f003a 0xdc012898c802b) (w 0x234c37f87751966 0x204411f8015002e 0x34742818005104a 0x7a200ec7e1000a)) (q (w 0x7423a87c114c2 0x5400b8009000a 0x11d442b401d899e 0x4740428022804f) (w 0x16040ba88eb1176 0x14a42a987ad0ee6 0x32cc0068005110a 0x5401b82af002e))) (q (q (w 0x32c01f86428047 0x199c4418ccb09de 0x12fc48c85970046 0x2400e802710ae) (w 0xd200ec015001a 0x3dc4424023802a 0x8fc31387ad0cce 0x2400288251022)) (q (w 0x220c01b80171966 0x8c432801d0006 0x37c3d84027802a 0x295c44285530f5a) (w 0x5c00480050cce 0xc4418865001a 0x1045e982508063 0x9c15780310182)))))) (q (q (q (q (q (w 0x8c432801d0946 0x7600b887d002e 0x1d8c3c1897f1495 0x7c42778ccb18ca) (w 0x219400386671106 0x5c0068009009e 0x7c2003c01d002a 0x2eec0f740238012)) (q (w 0x339c03688651092 0x1dcc3a5801d0012 0x34843d887690f5a 0x1c00288850046) (w 0x62003c015002e 0x1c00481db0052 0x21f429580208033 0x3c432800d0012))) (q (q (w 0x20c42480170032 0x3400c800f10ca 0x1bc5614019802e 0x5d43d688eb0e96) (w 0x10c440880390fce 0x220c33388850a52 0x3c43288570006 0x32cc0068005104a)) (q (w 0x5c00c8cff002a 0x26401d4015800e 0x1e0038019002a 0x220c27780510f25) (w 0x2194003800d0cce 0x560028825009e 0x34c4277803f0f25 0x5430586671106)))) (q (q (q (w 0x14412804f10ca 0x56003800d0012 0x209400480070035 0x5600a8017800a) (w 0x1c40b18a9f0349 0x9457d83cb096a 0x1da443e853516c2 0x1c6c38e86dd0e96)) (q (w 0x4cc54a8073025e 0x1441282ef0c26 0x13c43287c7001a 0x2a1c17b4019802a) (w 0x144128885130a 0x643f0401b801a 0x3430980150036 0x6641b80070ff6))) (q (q (w 0x1a8a00dc0070ff5 0x1a240e2812b176e 0x189c2b885730d1a 0x2dc05c801b0472) (w 0x1e7c2cb8b0309aa 0x1e6437687a10e86 0x13bc00288250dbe 0x220c00481f1001a)) (q (w 0x13c432866710fa 0x6437b8837002e 0x1c2443e4015802a 0x1d8c0234019802a) (w 0x199c44184ef0002 0x14412804f10ca 0x7600a8267001a 0x1eb43a58b631091))))) (q (q (q (q (w 0x125c432852d130a 0x99c006801d110a 0x209400c80150e12 0xce4544401d800a) (w 0x219401e8c568043 0x1c00481bd009e 0x2b1454183788047 0x166c2418023110a)) (q (w 0x743f881bd0fe6 0x5413387090032 0x56003800d0012 0x169c00383bf0c95) (w 0x664428005104a 0x6419c8a730cad 0x34333888514ae 0x14412801b0472))) (q (q (w 0x7c4418009099e 0x249200cc60b002a 0x157c442876d011a 0x1f0417781330042) (w 0x209400c883114c2 0x169c00d800d000a 0x54004860b099e 0xbbc01082c28033)) (q (w 0x13ac12280550f82 0x34004860b0032 0x14412801b002a 0x1c2400b4019899e) (w 0x6600c8865009e 0x64008810b002d 0x5442b80150012 0x13ac11489848023)))) (q (q (q (w 0x6c30982c30a56 0x21940068005104a 0x220c00a8011001e 0x215c008887d0006) (w 0x462b400f802a 0x4600288250e32 0xbbc0088ae10fc1 0x14412800f1022)) (q (w 0x5c41b80070ff6 0x2124541802c8023 0xb540ff814d19fe 0x1dc3a586ef0d36) (w 0x1eb43d587b300f2 0x24bc1f289890f8e 0x27340048caf0302 0xccc00881a1000e))) (q (q (w 0xa04002882505de 0x3c408800d0036 0x1e7c4788c568013 0x2094177804f10ca) (w 0x2214002800d0036 0x1e1c2c840098012 0x184c3a580110b52 0x1bf452a8175001a)) (q (w 0xccc00d82810012 0x14412800f1022 0x561ed88488023 0x36006861306b5) (w 0x34313857d10f9 0x1bf452a8007139a 0xccc00d82810012 0x14412800f1022))))))) (q (q (q (q (q (w 0x52003c8370022 0xf92004c0070596 0x22143e38075051e 0x20443378005104a) (w 0x2192004c009000e 0xafc24b82ed11e2 0x156400285ad197e 0xb3433a88830cde)) (q (w 0x1eac3cd8849000e 0x19bc44283430cae 0x1441288110012 0xbe2004c613000e) (w 0x184c002882509de 0x1c1c43e857f02f2 0x1eac2eb85d50ee6 0x2c744b382ff0f5a))) (q (q (w 0x125c43287e11106 0x19bc31c88850b2e 0xf6c25f87890cea 0x1c00482b51092) (w 0x242a280068013 0x2e00580068013 0x19bc00340098012 0x43d58398801b)) (q (w 0x220c3fc8873110a 0x209433a86790cde 0x3e4328007000a 0x1ff4000876315f9) (w 0x13bc0048005104a 0x246188865001e 0x1c33a8883001e 0x1eaa007c0070dc2)))) (q (q (q (w 0x19e40034011812e 0x1fe40088652802b 0x221400288251546 0x13c00386751106) (w 0xb240044011801e 0x7c4008804f110a 0x12e2007c015001e 0x1d2c00087b704da)) (q (w 0x29043d687ab0dfa 0x7c40078005104a 0x1fec33780908023 0x220a00bc007000a) (w 0x19e444288110022 0x16a433787090cea 0x3c003801700fe 0x5e30887c48023))) (q (q (w 0x1164684815904f5 0xc3fa80010ec6 0xf7c00288251106 0x2214008800f0012) (w 0x540038675001a 0x1c33c8a668003 0xe00688850012 0x36003867903e1)) (q (w 0x2a001c00310f9 0xcc000400f892e 0x262a008c00b0006 0x3c432800909de) (w 0x195c3d887691106 0x3400288250686 0x4440880070cea 0x195c3d6874b002e))))) (q (q (q (q (w 0x3433c88250686 0x40028003005e 0x1c005800f10ca 0x1c37080111022) (w 0x2272001c8810003 0x423540058002 0x60008386800f 0x1a0c0c2821313dd)) (q (w 0x2600985ab031e 0x6e2005ccdf0005 0x14000400d8b56 0x9441e482788003) (w 0x3e003862a800b 0x4641b82a50f8d 0x22009c56f0005 0x37943174009856e))) (q (q (w 0x1f1c0048810802b 0x20dc3178983051a 0xc009862b000e 0x63c14940078002) (w 0x229443e856f0b56 0x15ba003c0070566 0x3458840098056 0x15bc3fd862f0016)) (q (w 0x600180150002 0x63c00240098012 0x31d41ab8c7b1856 0x24317827f0b32) (w 0x2467540018002 0x6007862f0002 0x18bc00080070845 0x19ac31780010022)))) (w 0x1862f0002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  intro h44 h50 h58 h59 h61 h64 h89 h105 h107 h114 h120 h122 h123 h125 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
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
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4061,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1120 7),Z1849,Z2844⟩,⟨⟨Z506,(R (R Z4150 u50 50) u114 114),Z506,Z506⟩,Z1376,(R u56 Z2025 56),(R u128 (R Z3315 u120 120) 128)⟩,⟨(R u7 Z694 7),Z1493,Z2345,Z3578⟩,⟨Z916,(R Z1612 u64 64),(R Z2616 u59 59),Z3826⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4081,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),Z1892,(R (R u56 Z2884 56) u64 64)⟩,⟨Z569,Z1392,(R (R u105 Z2112 105) u107 107),Z3373⟩,⟨(R u71 Z732 71),Z1518,Z2381,Z3620⟩,⟨Z951,(R u65 Z1670 65),(R u56 Z2664 56),Z3877⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4101,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1231 57),(R u70 Z1946 70),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z612,Z1414,Z2264,Z3427⟩,⟨(R Z789 u72 72),Z1544,(R u43 Z2401 43),Z3710⟩,⟨Z1006,Z1746,(R Z2725 u61 61),Z4021⟩⟩,⟨⟨⟨Z457,Z4122,Z457,Z457⟩,Z1322,(R u7 Z1978 7),(R u128 Z3246 128)⟩,⟨(R u6 Z651 6),Z1468,(R u105 Z2313 105),Z3514⟩,⟨Z847,Z1572,(R Z2459 u64 64),Z3758⟩,⟨(R u6 Z1069 6),Z1800,(R (R Z2801 u114 114) u120 120),(R (R Z4041 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4065,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1127 7),Z1860,Z2849⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4155,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1380,Z2039,Z3319⟩,⟨(R u7 Z701 7),Z1499,Z2353,Z3593⟩,⟨Z928,(R u128 Z1626 128),Z2630,Z3830⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4085,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u56 Z1178 56),Z1905,Z3052⟩,⟨Z576,Z1402,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3380⟩,⟨Z746,Z1526,Z2385,Z3642⟩,⟨Z978,(R u105 (R u65 Z1681 65) 105),Z2682,Z3881⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),(R (R Z4106 u50 50) u114 114),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1269,(R u70 Z1951 70),(R u128 Z3198 128)⟩,⟨Z625,Z1418,Z2268,Z3443⟩,⟨(R u1 Z798 1),Z1552,Z2418,Z3718⟩,⟨Z1037,(R u43 Z1757 43),(R (R Z2748 u113 113) u125 125),Z4026⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4135,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1346 u59 59),(R u71 Z1994 71),(R u128 Z3293 128)⟩,⟨(R u70 Z667 70),(R (R Z1479 u89 89) u125 125),Z2329,Z3522⟩,⟨Z876,Z1578,(R u128 Z2477 128),Z3762⟩,⟨(R u70 Z1086 70),Z1829,(R u56 Z2807 56),Z4046⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z4070 u50 50) u114 114),Z161,Z161⟩,(R u71 Z1142 71),(R Z1875 u5 5),(R Z2855 u120 120)⟩,⟨⟨(R Z550 u44 44),Z4160,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1384,(R (R Z2061 u72 72) u120 120),Z3328⟩,⟨(R u71 Z714 71),Z1509,Z2361,Z3606⟩,⟨Z935,Z1634,(R (R Z2644 u113 113) u123 123),Z3854⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4091,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1212 u72 72) u120 120),(R u6 Z1920 6),(R u128 Z3095 128)⟩,⟨Z580,Z1406,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3386⟩,⟨Z755,Z1534,Z2390,Z3658⟩,⟨Z993,Z1704,Z2700,Z3885⟩⟩,⟨⟨⟨Z431,Z4112,Z431,Z431⟩,(R Z1294 u58 58),(R u7 Z1965 7),Z3211⟩,⟨(R u6 Z635 6),Z1422,Z2280,Z3469⟩,⟨(R u1 Z808 1),Z1562,(R Z2430 u107 107),Z3724⟩,⟨Z1045,Z1773,Z2753,Z4032⟩⟩,⟨⟨⟨(R u43 Z478 43),(R (R Z4140 u50 50) u114 114),(R u43 Z478 43),(R u43 Z478 43)⟩,Z1356,(R u71 Z2002 71),(R u128 Z3300 128)⟩,⟨(R u70 Z674 70),Z1483,Z2333,Z3563⟩,⟨(R (R Z896 u66 66) u114 114),Z1583,(R u57 Z2502 57),Z3786⟩,⟨(R u70 Z1095 70),Z1839,(R u56 Z2811 56),Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4076,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1150 71),Z1884,(R u56 Z2863 56)⟩,⟨⟨Z557,Z4167,Z557,Z557⟩,Z1388,(R u121 (R u105 Z2098 105) 121),Z3337⟩,⟨(R u71 Z726 71),Z1513,Z2374,Z3615⟩,⟨(R Z945 u67 67),(R u1 Z1650 1),(R u56 Z2652 56),Z3873⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4096,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1223 57),(R u70 Z1938 70),(R (R Z3102 u122 122) u123 123)⟩,⟨Z599,Z1410,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3413⟩,⟨Z772,Z1538,(R u43 Z2395 43),Z3670⟩,⟨Z1001,(R (R Z1742 u66 66) u114 114),Z2713,Z4017⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4117,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1973 7),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u6 Z644 6),(R Z1453 u61 61),(R (R Z2302 u41 41) u61 61),Z3500⟩,⟨(R u65 Z824 65),Z1567,Z2435,Z3739⟩,⟨(R Z1054 u69 69),(R (R Z1794 u67 67) u107 107),(R Z2778 u50 50),Z4036⟩⟩,⟨⟨⟨(R u43 Z493 43),Z4145,(R u43 Z493 43),(R u43 Z493 43)⟩,(R (R Z1372 u89 89) u123 123),Z2011,(R u128 Z3309 128)⟩,⟨Z682,Z1488,Z2340,Z3572⟩,⟨Z902,Z1595,Z2594,Z3803⟩,⟨(R u70 Z1103 70),Z1844,(R u56 Z2815 56),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4062,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1122 7),Z1850,Z2845⟩,⟨⟨Z512,(R (R Z4151 u50 50) u114 114),Z512,Z512⟩,Z1377,(R u56 Z2028 56),(R u128 (R Z3316 u120 120) 128)⟩,⟨(R u7 Z695 7),Z1494,Z2346,Z3579⟩,⟨(R Z921 u3 3),(R Z1613 u64 64),(R Z2618 u59 59),Z3827⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4082,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1158,Z1895,(R (R u56 Z2885 56) u64 64)⟩,⟨Z570,Z1393,Z2117,Z3375⟩,⟨Z735,Z1519,Z2382,Z3632⟩,⟨Z952,(R u65 Z1673 65),(R u56 Z2665 56),Z3878⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4102,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1232 57),(R u70 Z1947 70),(R (R Z3182 u61 61) u64 64)⟩,⟨Z616,Z1415,Z2265,Z3434⟩,⟨(R Z790 u72 72),Z1547,Z2410,Z3713⟩,⟨Z1015,(R u43 Z1748 43),Z2730,Z4023⟩⟩,⟨⟨⟨Z459,Z4132,Z459,Z459⟩,Z1328,(R u71 Z1988 71),(R u128 Z3247 128)⟩,⟨(R u6 Z653 6),(R (R Z1476 u89 89) u125 125),(R u105 Z2315 105),Z3517⟩,⟨Z856,Z1573,(R (R Z2460 u44 44) u64 64),Z3759⟩,⟨(R u6 Z1073 6),(R Z1820 u44 44),(R (R Z2802 u114 114) u120 120),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4066,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1130 7),Z1866,Z2850⟩,⟨⟨Z527,Z4156,Z527,Z527⟩,Z1381,Z2042,Z3320⟩,⟨(R u7 Z703 7),Z1500,Z2357,Z3595⟩,⟨Z929,(R u128 Z1628 128),Z2639,Z3833⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4088,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u56 Z1181 56),(R u6 Z1912 6),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨Z577,Z1403,(R u105 Z2147 105),Z3382⟩,⟨Z749,Z1528,(R u43 Z2387 43),Z3645⟩,⟨Z981,(R u105 (R u65 Z1684 65) 105),Z2683,Z3882⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z4107,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R Z1291 u58 58),Z1952,(R u128 Z3199 128)⟩,⟨(R Z627 u69 69),Z1419,Z2269,Z3445⟩,⟨(R u1 Z802 1),Z1553,Z2422,Z3719⟩,⟨Z1039,(R u43 Z1760 43),(R Z2750 u125 125),Z4027⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4137,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1347 u59 59),(R u71 Z1997 71),(R u128 Z3294 128)⟩,⟨(R u70 Z668 70),(R (R Z1480 u89 89) u125 125),Z2330,Z3524⟩,⟨Z882,Z1579,(R u128 Z2481 128),Z3763⟩,⟨(R u70 Z1089 70),Z1832,(R u56 Z2808 56),Z4047⟩⟩⟩,⟨⟨⟨⟨Z187,Z4071,Z187,Z187⟩,(R u71 Z1144 71),Z1880,(R Z2856 u120 120)⟩,⟨⟨(R Z552 u44 44),Z4161,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1385,(R (R Z2062 u72 72) u120 120),Z3331⟩,⟨(R u71 Z717 71),Z1510,Z2363,Z3610⟩,⟨Z937,Z1640,(R Z2645 u123 123),Z3861⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4093,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1213 u72 72) u120 120),(R u6 Z1923 6),(R u128 Z3096 128)⟩,⟨Z590,Z1407,(R (R u43 (R Z2192 u41 41) 43) u44 44),Z3388⟩,⟨Z758,Z1535,Z2392,Z3661⟩,⟨Z998,(R (R Z1716 u2 2) u50 50),Z2703,Z3886⟩⟩,⟨⟨⟨Z433,Z4114,Z433,Z433⟩,Z1306,(R u7 Z1967 7),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z638 6),Z1428,(R (R Z2297 u41 41) u61 61),Z3472⟩,⟨(R u1 Z809 1),Z1563,(R Z2431 u107 107),Z3733⟩,⟨Z1048,Z1775,(R u56 Z2755 56),Z4033⟩⟩,⟨⟨⟨(R u43 Z481 43),Z4141,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1365,(R u71 Z2003 71),(R u128 Z3302 128)⟩,⟨(R u70 Z676 70),Z1485,Z2335,Z3564⟩,⟨(R (R Z897 u66 66) u114 114),Z1584,(R u57 Z2503 57),Z3787⟩,⟨(R u70 Z1097 70),Z1840,(R u56 Z2812 56),Z4051⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4077,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1152 71),Z1886,(R (R u56 Z2880 56) u64 64)⟩,⟨Z560,Z1389,(R u121 (R u105 Z2100 105) 121),Z3339⟩,⟨(R u71 Z727 71),Z1514,Z2376,Z3616⟩,⟨(R Z947 u67 67),(R u1 Z1653 1),(R u56 Z2653 56),Z3874⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4097,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1225 57),(R u70 Z1940 70),Z3158⟩,⟨(R Z601 u5 5),Z1411,(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3415⟩,⟨Z777,Z1540,Z2396,Z3696⟩,⟨Z1002,(R (R Z1743 u66 66) u114 114),(R Z2721 u61 61),Z4018⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4118,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1974 7),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u6 Z647 6),Z1456,(R u105 Z2307 105),Z3505⟩,⟨(R u65 Z830 65),Z1569,Z2444,Z3746⟩,⟨Z1057,(R (R Z1796 u67 67) u107 107),Z2787,Z4037⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4146,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1373 u123 123),Z2016,(R u128 (R Z3311 u120 120) 128)⟩,⟨Z686,Z1490,Z2341,Z3574⟩,⟨Z905,Z1599,Z2607,Z3806⟩,⟨Z1110,Z1846,Z2817,(R (R Z4056 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4063,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1124 7),Z1851,Z2846⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R (R Z4152 u50 50) u114 114),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1378,(R Z2033 u8 8),Z3317⟩,⟨(R u7 Z697 7),Z1496,Z2348,Z3589⟩,⟨Z925,(R u128 Z1617 128),(R Z2619 u59 59),Z3828⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4083 u50 50) u114 114),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1163,(R Z1900 u69 69),(R u57 Z2927 57)⟩,⟨Z574,Z1394,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3376⟩,⟨Z739,Z1520,(R u43 Z2383 43),Z3635⟩,⟨Z973,(R u105 (R u65 Z1675 65) 105),(R u56 Z2666 56),Z3879⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z4104,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u57 Z1234 57),(R u70 Z1949 70),(R (R Z3183 u58 58) u61 61)⟩,⟨Z618,Z1416,Z2266,Z3439⟩,⟨(R Z791 u72 72),Z1549,Z2411,Z3715⟩,⟨(R Z1027 u5 5),(R u43 Z1751 43),Z2736,Z4024⟩⟩,⟨⟨⟨Z463,(R (R Z4133 u50 50) u114 114),Z463,Z463⟩,(R Z1344 u59 59),(R u71 Z1991 71),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u70 Z661 70),(R (R Z1477 u89 89) u125 125),(R u105 Z2320 105),Z3519⟩,⟨(R (R Z868 u2 2) u50 50),Z1575,(R (R Z2461 u44 44) u64 64),Z3760⟩,⟨(R u6 Z1076 6),(R Z1824 u44 44),(R (R Z2805 u114 114) u120 120),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4068,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1132,Z1869,(R Z2853 u120 120)⟩,⟨⟨Z528,Z4157,Z528,Z528⟩,Z1382,Z2048,Z3321⟩,⟨(R u7 Z706 7),Z1502,Z2358,Z3596⟩,⟨Z931,(R u128 Z1629 128),(R (R Z2641 u113 113) u123 123),Z3835⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4089,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1194,(R u6 Z1915 6),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨Z578,Z1404,(R u105 Z2150 105),Z3384⟩,⟨Z751,Z1531,(R u43 Z2388 43),Z3651⟩,⟨Z991,Z1693,Z2693,Z3883⟩⟩,⟨⟨⟨Z421,Z4108,Z421,Z421⟩,(R Z1292 u58 58),Z1958,(R u128 Z3200 128)⟩,⟨(R Z628 u69 69),Z1420,(R Z2271 u107 107),Z3446⟩,⟨(R u1 Z804 1),Z1555,Z2424,Z3721⟩,⟨Z1041,(R u43 Z1763 43),(R (R Z2751 u113 113) u125 125),Z4030⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4138,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1348 u59 59),(R u71 Z1999 71),(R u128 Z3296 128)⟩,⟨(R u70 Z670 70),Z1481,Z2331,Z3540⟩,⟨(R Z892 u66 66),Z1581,Z2483,Z3764⟩,⟨(R u70 Z1091 70),Z1834,(R u56 Z2809 56),Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4072,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1146 71),Z1881,(R Z2857 u120 120)⟩,⟨⟨Z554,Z4165,Z554,Z554⟩,Z1386,(R (R Z2063 u72 72) u120 120),Z3333⟩,⟨(R u71 Z720 71),Z1511,Z2365,Z3613⟩,⟨Z939,(R u1 Z1644 1),(R (R Z2646 u113 113) u123 123),Z3866⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4094,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1215 u72 72) u120 120),(R u6 Z1925 6),(R u128 Z3097 128)⟩,⟨Z593,Z1408,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3390⟩,⟨(R Z760 u8 8),Z1536,(R u43 Z2393 43),Z3663⟩,⟨Z999,Z1720,Z2707,Z4015⟩⟩,⟨⟨⟨Z437,Z4115,Z437,Z437⟩,Z1312,(R u7 Z1968 7),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z641 6),(R Z1450 u61 61),(R (R Z2299 u41 41) u61 61),Z3491⟩,⟨(R u1 Z811 1),Z1565,(R Z2433 u107 107),Z3735⟩,⟨(R Z1051 u69 69),Z1778,(R u56 Z2767 56),Z4034⟩⟩,⟨⟨⟨(R u43 Z484 43),Z4142,(R u43 Z484 43),(R u43 Z484 43)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2004 71),(R u128 Z3303 128)⟩,⟨(R u70 Z677 70),Z1486,Z2337,Z3566⟩,⟨Z898,Z1585,(R u57 Z2505 57),Z3789⟩,⟨(R u70 Z1100 70),Z1841,(R u56 Z2813 56),Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4078,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1153 71),Z1889,(R (R u56 Z2881 56) u64 64)⟩,⟨Z562,Z1390,(R u121 (R u105 Z2107 105) 121),Z3341⟩,⟨(R u71 Z729 71),Z1516,Z2377,Z3618⟩,⟨(R Z949 u67 67),(R u1 Z1656 1),(R u56 Z2654 56),Z3875⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4099,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1226 57),(R u70 Z1941 70),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z602 u5 5),Z1412,Z2261,Z3417⟩,⟨Z784,Z1541,Z2398,Z3707⟩,⟨Z1003,(R (R Z1744 u66 66) u114 114),(R Z2722 u61 61),Z4019⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4120,(R Z446 u2 2),(R Z446 u2 2)⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1976 7),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u6 Z648 6),Z1457,(R u105 Z2309 105),Z3510⟩,⟨(R (R Z840 u89 89) u113 113),Z1570,(R (R Z2456 u44 44) u64 64),Z3749⟩,⟨(R u6 Z1063 6),(R (R Z1798 u67 67) u107 107),Z2788,Z4039⟩⟩,⟨⟨⟨Z501,(R (R Z4147 u50 50) u114 114),Z501,Z501⟩,(R (R Z1374 u89 89) u123 123),(R u56 Z2019 56),(R u128 (R Z3312 u120 120) 128)⟩,⟨(R u7 Z688 7),Z1491,Z2342,Z3575⟩,⟨Z907,(R Z1609 u64 64),Z2610,Z3816⟩,⟨(R u7 Z1113 7),Z1847,Z2823,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1126 7),Z1852,Z2847⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4153,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1379,Z2038,Z3318⟩,⟨(R u7 Z700 7),Z1497,Z2351,Z3591⟩,⟨Z926,(R u128 Z1623 128),Z2627,Z3829⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4084,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u56 Z1172 56),(R Z1901 u69 69),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨Z575,Z1395,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3378⟩,⟨Z745,Z1525,Z2384,Z3641⟩,⟨Z976,(R u65 Z1679 65),Z2681,Z3880⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4105,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1235 57),(R u70 Z1950 70),(R (R Z3184 u58 58) u64 64)⟩,⟨Z622,Z1417,Z2267,Z3441⟩,⟨(R u1 Z795 1),Z1550,Z2412,Z3716⟩,⟨Z1035,(R u43 Z1754 43),(R (R Z2747 u113 113) u125 125),(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨Z466,Z4134,Z466,Z466⟩,(R Z1345 u59 59),(R u71 Z1993 71),(R u128 Z3291 128)⟩,⟨(R u70 Z664 70),(R Z1478 u125 125),(R Z2326 u125 125),Z3521⟩,⟨Z873,Z1576,(R u128 Z2473 128),Z3761⟩,⟨(R u6 Z1077 6),Z1828,Z2806,Z4045⟩⟩⟩,⟨⟨⟨⟨Z141,Z4069,Z141,Z141⟩,(R u71 Z1139 71),(R Z1874 u5 5),(R Z2854 u120 120)⟩,⟨⟨Z529,Z4159,Z529,Z529⟩,Z1383,(R (R Z2060 u72 72) u120 120),Z3327⟩,⟨Z709,Z1508,Z2359,Z3602⟩,⟨Z933,(R u128 Z1633 128),(R (R Z2642 u113 113) u123 123),Z3837⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4090,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1200,(R u6 Z1918 6),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨Z579,Z1405,(R Z2169 u122 122),Z3385⟩,⟨Z752,Z1533,(R u43 Z2389 43),Z3654⟩,⟨Z992,Z1695,(R (R Z2696 u114 114) u120 120),Z3884⟩⟩,⟨⟨⟨Z424,Z4111,Z424,Z424⟩,(R Z1293 u58 58),(R u7 Z1962 7),(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z631 u69 69),Z1421,Z2276,Z3462⟩,⟨(R u1 Z806 1),Z1561,(R Z2429 u107 107),Z3722⟩,⟨Z1043,(R Z1769 u3 3),(R (R Z2752 u113 113) u125 125),Z4031⟩⟩,⟨⟨⟨Z474,Z4139,Z474,Z474⟩,Z1353,(R u71 Z2000 71),(R u128 Z3297 128)⟩,⟨(R u70 Z673 70),Z1482,Z2332,Z3543⟩,⟨(R (R Z894 u66 66) u114 114),Z1582,(R u57 Z2499 57),Z3784⟩,⟨(R u70 Z1093 70),Z1837,(R u56 Z2810 56),Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4075,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1148 71),Z1883,(R u56 Z2862 56)⟩,⟨⟨Z555,Z4166,Z555,Z555⟩,Z1387,(R u121 (R u105 Z2096 105) 121),Z3335⟩,⟨(R u71 Z723 71),Z1512,Z2372,Z3614⟩,⟨Z942,(R u1 Z1647 1),Z2647,Z3868⟩⟩,⟨⟨⟨Z368,(R (R Z4095 u50 50) u114 114),Z368,Z368⟩,(R u57 Z1220 57),(R u70 Z1935 70),Z3098⟩,⟨Z596,Z1409,(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3412⟩,⟨Z771,Z1537,(R u43 Z2394 43),Z3666⟩,⟨Z1000,Z1730,Z2712,Z4016⟩⟩,⟨⟨⟨Z440,(R (R Z4116 u50 50) u114 114),Z440,Z440⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1971 7),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u6 Z642 6),(R Z1451 u61 61),(R (R Z2301 u41 41) u61 61),Z3495⟩,⟨(R u65 Z821 65),Z1566,(R Z2434 u107 107),Z3737⟩,⟨(R Z1053 u69 69),Z1784,(R u56 Z2768 56),Z4035⟩⟩,⟨⟨⟨(R u43 Z490 43),Z4144,(R u43 Z490 43),(R u43 Z490 43)⟩,(R (R Z1371 u89 89) u123 123),Z2005,(R u128 Z3306 128)⟩,⟨(R u70 Z679 70),Z1487,Z2339,Z3569⟩,⟨Z900,Z1587,(R u57 Z2506 57),Z3801⟩,⟨(R u70 Z1102 70),Z1843,(R u56 Z2814 56),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4079,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),Z1890,(R (R u56 Z2883 56) u64 64)⟩,⟨Z566,Z1391,(R u121 (R u105 Z2109 105) 121),Z3372⟩,⟨(R u71 Z730 71),Z1517,Z2378,Z3619⟩,⟨(R Z950 u67 67),(R u1 Z1659 1),Z2657,Z3876⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4100,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1229 57),(R u70 Z1944 70),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z609,Z1413,Z2263,Z3424⟩,⟨(R Z786 u72 72),Z1543,(R u43 Z2399 43),Z3708⟩,⟨Z1004,(R (R Z1745 u66 66) u114 114),(R Z2724 u61 61),Z4020⟩⟩,⟨⟨⟨Z450,Z4121,Z450,Z450⟩,(R Z1321 u122 122),(R u7 Z1977 7),(R u128 Z3245 128)⟩,⟨(R u6 Z650 6),Z1462,Z2311,Z3512⟩,⟨Z845,Z1571,(R (R Z2458 u44 44) u64 64),Z3756⟩,⟨(R u6 Z1067 6),Z1799,(R (R Z2800 u114 114) u120 120),Z4040⟩⟩,⟨⟨⟨Z503,(R (R Z4148 u50 50) u114 114),Z503,Z503⟩,Z1375,Z2022,(R u128 (R Z3314 u120 120) 128)⟩,⟨(R u7 Z691 7),Z1492,Z2343,Z3577⟩,⟨Z913,(R Z1610 u64 64),(R Z2615 u59 59),Z3823⟩,⟨(R u7 Z1116 7),Z1848,Z2843,Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
