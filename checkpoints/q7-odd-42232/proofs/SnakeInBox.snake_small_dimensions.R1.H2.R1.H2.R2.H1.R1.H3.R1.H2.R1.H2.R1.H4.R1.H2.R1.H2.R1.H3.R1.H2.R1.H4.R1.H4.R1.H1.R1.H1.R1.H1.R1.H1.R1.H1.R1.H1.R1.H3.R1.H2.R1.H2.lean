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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 102264782405656) (lf 286739) (lf 286739)) (lf 58827831894059) (lf 35738356260913) (lf 140202699612319)) (node (node (lf 1237015) (lf 128655746220096) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 128106595147913) (lf 495455339820105770)) (node (lf 4093878293) (lf 35737953443865) (lf 14966972619) (lf 16712016089)) (node (lf 11476983971) (lf 68723570810925) (lf 14698504347) (lf 3195157))) (node (node (node (lf 13423149193) (lf 119858042454056) (lf 13423149193) (lf 13423149193)) (lf 3020251173) (lf 5033730115) (lf 15101305041)) (node (node (lf 18143619751945) (lf 139652204838996) (lf 18143619751945) (lf 18143619751945)) (lf 33538661720085) (lf 120410416455883) (lf 8389501005)) (node (lf 6375612447) (lf 106115288703129) (lf 123709085573321) (lf 8523726942)) (node (lf 30239321546787) (lf 139100905971885) (lf 68725718556749) (lf 3227941))) (node (node (node (lf 13825851550) (lf 128654940913716) (lf 13825851550) (lf 13825851550)) (lf 15906218149) (lf 112713432342723) (lf 495453140528185382)) (node (node (lf 6789122479188201341064) (lf 2064508) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307680279) (lf 6241787981) (lf 7449927727)) (node (lf 8191210140627843104918) (lf 33539064487963) (lf 14832803989) (lf 16980385985)) (node (lf 127005338443943) (lf 34638576148511) (lf 139103322218653) (lf 3277119))) (node (node (node (lf 46732801122323) (lf 109963645616186) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 127007083520195) (lf 8121032777)) (node (lf 120409073885339) (lf 1515577) (lf 1695823) (lf 1144045712696983758)) (node (lf 123705863938201) (lf 104466155389082) (lf 136903761928345) (lf 3178761)) (node (lf 97318121824421) (lf 140200686117039) (lf 69825498701903) (lf 3342685)))) (node (node (node (node (lf 1335443) (lf 1245208) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 292768064398032928) (lf 1144037465621381278)) (node (node (lf 3691192343) (lf 1638472) (lf 3691192343) (lf 3691192343)) (lf 105564995944616) (lf 128107668971721) (lf 131407546245323)) (node (lf 10537361557) (lf 94298575369917379513745432) (lf 16040845519) (lf 136904768684216)) (node (lf 29140078338083) (lf 106115557187765) (lf 53332555817037) (lf 3211543))) (node (node (node (lf 147339658756124) (lf 128654135607336) (lf 147339658756124) (lf 147339658756124)) (lf 4094042157) (lf 6644392003) (lf 7181492323)) (node (node (lf 252219172996677640) (lf 136354072559706) (lf 252219172996677640) (lf 252219172996677640)) (lf 270245118056103956) (lf 129207314784459) (lf 139104127639725)) (node (lf 4228112407) (lf 136901614280857) (lf 123159329751240) (lf 17114718431)) (node (lf 56628540153895) (lf 9298023808193998979228) (lf 123709890978005) (lf 3309863))) (node (node (node (lf 3422724115) (lf 105565330604086) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 116561924366530) (lf 130857454854342)) (node (node (lf 7969822190145161576584) (lf 139653412798566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 279253966913945622) (lf 7315628109) (lf 69826438324303)) (node (lf 53330676293663) (lf 279256166205636650) (lf 6308806678) (lf 139654889996480)) (node (lf 127005875298467) (lf 69823216672815) (lf 8265136760400524181660) (lf 3342661))) (node (node (node (lf 46732801187861) (lf 1523770) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 126457260597442) (lf 136904835915977)) (node (lf 120409073868947) (lf 35737953558569) (lf 5302214727) (lf 1144045712428351662)) (node (lf 1008911880453079196) (lf 35738222026781) (lf 1117015867454455960) (lf 3195149)) (node (lf 128105521160359) (lf 140200551866551) (lf 6376087583) (lf 3195235)))) (node (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (lf 129204361715875) (lf 12953575585) (lf 53332689952801)) (node (node (lf 87421443301523) (lf 139651399532616) (lf 87421443301523) (lf 87421443301523)) (lf 3557187603) (lf 8560262138234951729288) (lf 130857723322538)) (node (lf 12684894365) (lf 136901614297269) (lf 6510223439) (lf 8389492796)) (node (lf 99517145063587) (lf 103916399665325) (lf 68725718605909) (lf 3195163))) (node (node (node (lf 13691617436) (lf 100067638165556) (lf 13691617436) (lf 13691617436)) (lf 7315365933) (lf 13624729795) (lf 7181459491)) (node (node (lf 119307817394327) (lf 126458870415456) (lf 119307817394327) (lf 119307817394327)) (lf 101716973625493) (lf 129207314768067) (lf 138554371571884)) (node (lf 10805829783) (lf 7084382990303170461848) (lf 1745043) (lf 17114833145)) (node (lf 56628540203047) (lf 35738356244511) (lf 121510733455565) (lf 3309867))) (node (node (node (lf 10403094675) (lf 123157516910646) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 56629748359235) (lf 130857387475110)) (node (node (lf 32437673615379) (lf 138555109113976) (lf 32437673615379) (lf 32437673615379)) (lf 105015777091751) (lf 15906480331) (lf 110621361574202983892762670)) (node (lf 53330676293657) (lf 105016045559979) (lf 136904298930389) (lf 3187075)) (node (lf 1035927981531660455) (lf 96114251522628260181950494) (lf 1826911) (lf 3162443))) (node (node (node (lf 99516339626131) (lf 138550948364346) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 468418346611163204) (lf 136355080093896)) (node (lf 1286173) (lf 66524279136297) (lf 7449731143) (lf 60480388137040)) (node (lf 2885984291) (lf 68723570860085) (lf 51683221266458) (lf 3326221)) (node (lf 128104447385737) (lf 140200551833759) (lf 8523603999) (lf 3285391)))) (node (node (node (node (lf 145140367032329) (lf 102265856147496) (lf 145140367032329) (lf 145140367032329)) (lf 1053937981860438178) (lf 12953460897) (lf 53332622835744)) (node (node (lf 100065759912082) (lf 126458065109076) (lf 100065759912082) (lf 100065759912082)) (lf 3959840803) (lf 58829979623499) (lf 1941613)) (node (lf 8117414157133615939732) (lf 101717107875993) (lf 6510223433) (lf 16980484285)) (node (lf 94569275629730) (lf 139100906021021) (lf 68725987057749) (lf 3211553))) (node (node (node (lf 148439304618014) (lf 119858847760436) (lf 148439304618014) (lf 148439304618014)) (lf 15906218155) (lf 46734143692867) (lf 61029808136231)) (node (node (lf 119307817394325) (lf 139653010145376) (lf 119307817394325) (lf 119307817394325)) (lf 101167217803412) (lf 1679437) (lf 7449960527)) (node (lf 14966579355) (lf 1531963) (lf 1744981) (lf 17114800321)) (node (lf 96218610196643) (lf 69823350956087) (lf 123709890928845) (lf 3277117))) (node (node (node (lf 1269907) (lf 136351656640566) (lf 1269907) (lf 1269907)) (lf 7449600047) (lf 6912794691) (lf 7047274537)) (node (lf 10404369013426501156891) (lf 104465954168982) (lf 14832738501) (lf 140203773485263)) (node (lf 123705863954589) (lf 104466222637226) (lf 136903762026649) (lf 3260675)) (node (lf 3837174995301750325284) (lf 140200686117051) (lf 53332690034719) (lf 3178833))) (node (node (node (lf 117110136316053) (lf 119859653066816) (lf 117110136316053) (lf 117110136316053)) (lf 3288703017) (lf 110514274869385) (lf 1925227)) (node (lf 6241361947) (lf 66524816023605) (lf 14027448519) (lf 59380607877168)) (node (lf 6644097059) (lf 35738221977629) (lf 14832853147) (lf 3260687)) (node (lf 8560118009301034123400) (lf 9371810785588751483038) (lf 123710025195679) (lf 3219847))))) (node (node (node (node (node (lf 548883) (lf 105563317338136) (lf 548883) (lf 548883)) (lf 58827831861283) (lf 35738356162593) (lf 1144037465621479630)) (node (node (lf 30238247673875) (lf 136352327729216) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766697) (lf 128107132035269) (lf 495455339819909162)) (node (lf 6241361941) (lf 66524816023593) (lf 16040714443) (lf 16712016057)) (node (lf 93469629776035) (lf 68723570810909) (lf 999920078253801626) (lf 3227925))) (node (node (node (lf 368669) (lf 123156577386536) (lf 368669) (lf 368669)) (lf 4094009387) (lf 6644342851) (lf 15101304993)) (node (node (lf 252219172996694036) (lf 123159932829786) (lf 252219172996694036) (lf 252219172996694036)) (lf 270246767524986916) (lf 129206509478091) (lf 8389500973)) (node (lf 2080595991) (lf 136902151184565) (lf 123709085556937) (lf 8523726910)) (node (lf 56627600613411) (lf 139100905971869) (lf 68725718556701) (lf 3309861))) (node (node (node (lf 1204243) (lf 138550545711156) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 117111747322053) (lf 131407277777063)) (node (node (lf 7969714099905612644488) (lf 2080894) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 30239992635415) (lf 7315529805) (lf 8523735119)) (node (lf 1318945) (lf 34638576115755) (lf 990910679573102740) (lf 16711950529)) (node (lf 127005875314855) (lf 69823216705591) (lf 139103053717709) (lf 3309887))) (node (node (node (lf 29139004497941) (lf 116560715481146) (lf 29139004497941) (lf 29139004497941)) (lf 11745452199) (lf 127007486189767) (lf 8121032745)) (node (lf 102815008776339) (lf 35737953558581) (lf 5436465223) (lf 1144045712696983726)) (node (lf 123708011454617) (lf 1548349) (lf 1117015867454554312) (lf 3211529)) (node (lf 92919941079177) (lf 140200686117023) (lf 69825498701855) (lf 3162463)))) (node (node (node (node (lf 1597587) (lf 126454038577176) (lf 1597587) (lf 1597587)) (lf 129204227498147) (lf 292766964886405152) (lf 1144036915530023070)) (node (node (lf 3691175955) (lf 126457259802696) (lf 3691175955) (lf 3691175955)) (lf 3691421747) (lf 8560262142083443769540) (lf 131407546245291)) (node (lf 12684861595) (lf 106115288719541) (lf 8781650092566125297862) (lf 2072701)) (node (lf 29140078370853) (lf 106115557187757) (lf 68725987057755) (lf 3277079))) (node (node (node (lf 1417373) (lf 136350717116456) (lf 1417373) (lf 1417373)) (lf 7315267629) (lf 13356277955) (lf 6913024067)) (node (node (lf 88520954929301) (lf 138553095848026) (lf 88520954929301) (lf 88520954929301)) (lf 270246767524872212) (lf 120410416439491) (lf 138554371817676)) (node (lf 6375596055) (lf 106115288604825) (lf 123159329734856) (lf 17114718399)) (node (lf 30239724199971) (lf 1564735) (lf 123709890977997) (lf 3162411))) (node (node (node (lf 1812127763) (lf 109963377180726) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 116561924391109) (lf 130857454854310)) (node (node (lf 7969822190145161560200) (lf 136355146301546) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 252231819058266134) (lf 14027432139) (lf 69826438324271)) (node (lf 35736342732825) (lf 279256166205636634) (lf 770070) (lf 139654621561024)) (node (lf 127005875364007) (lf 69823216672799) (lf 9298167940976811344028) (lf 3162439))) (node (node (node (lf 10182836931263069331474) (lf 126456320278586) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 16040452263) (lf 126457663250626) (lf 136904835915945)) (node (lf 837756402579759250) (lf 35737953558553) (lf 6375989323) (lf 7449976913)) (node (lf 1008911880453062808) (lf 68723839311931) (lf 1794139) (lf 3244301)) (node (lf 128104984289445) (lf 140200551866543) (lf 69825364451407) (lf 3309923)))) (node (node (node (node (lf 40134926082057) (lf 139648178307096) (lf 40134926082057) (lf 40134926082057)) (lf 129205167055019) (lf 12953559225) (lf 53332555735073)) (node (node (lf 100615582834835) (lf 119860995244116) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 8560262142083443769480) (lf 1071986469458493610)) (node (lf 12684861589) (lf 106115288719529) (lf 53331750395977) (lf 8389361724)) (node (lf 99517413499043) (lf 103916399665309) (lf 68725718605901) (lf 3244315))) (node (node (node (lf 385055) (lf 102266661453876) (lf 385055) (lf 385055)) (lf 11879686315) (lf 1630403) (lf 13060772241828601151522)) (node (node (lf 101715094462601) (lf 128657893703776) (lf 101715094462601) (lf 101715094462601)) (lf 103915996881045) (lf 981897982156300482) (lf 1957999)) (node (lf 12819112095) (lf 9150449853405433594024) (lf 1794243) (lf 17114833121)) (node (lf 10846928735012546469922) (lf 69823350956091) (lf 139103053766869) (lf 3211569))) (node (node (node (lf 1220755) (lf 1490998) (lf 1220755) (lf 1220755)) (lf 7449468971) (lf 5302198343) (lf 1908841)) (node (node (lf 50031738707987) (lf 139654620758136) (lf 50031738707987) (lf 50031738707987)) (lf 101717107859607) (lf 14027432133) (lf 140203773485287)) (node (lf 10625612834976808796184) (lf 105016045559963) (lf 123709622493337) (lf 3195139)) (node (lf 1035927981531652258) (lf 106115691405495) (lf 6510338139) (lf 3195211))) (node (node (node (lf 117110136283283) (lf 139650460008506) (lf 117110136283283) (lf 117110136283283)) (lf 3288719401) (lf 468418346611163144) (lf 136355080093864)) (node (lf 2214830107) (lf 66524279136281) (lf 7449862223) (lf 60480388137008)) (node (lf 6644080675) (lf 68723570860077) (lf 50583642390554) (lf 3162383)) (node (lf 6789194545579406164104) (lf 7084410014100092207262) (lf 105785658228184424664121374) (lf 3342703)))) (node (node (node (node (lf 110512261243017) (lf 105564391079976) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064430763) (lf 7121298999747529801888) (lf 53332488618016)) (node (node (lf 100066162565266) (lf 128657088397396) (lf 100066162565266) (lf 100066162565266)) (lf 3959840787) (lf 58829979607107) (lf 8389501035)) (node (lf 1302559) (lf 136901614297257) (lf 12396644407632502292552) (lf 139104060407996)) (node (lf 98967590576290) (lf 106115557138605) (lf 53332555767837) (lf 3277089))) (node (node (node (lf 1433759) (lf 123157382692916) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 46734412128323) (lf 495453140528414790)) (node (node (lf 101715094446217) (lf 1884262) (lf 101715094446217) (lf 101715094446217)) (lf 103366241058964) (lf 6241755211) (lf 7449960495)) (node (lf 12819095703) (lf 34638710399027) (lf 6174711876) (lf 17114603713)) (node (lf 100616656707747) (lf 69823350956079) (lf 139103322218709) (lf 3309885))) (node (node (node (lf 1220629) (lf 138550679928886) (lf 1220629) (lf 1220629)) (lf 11879702699) (lf 6912860231) (lf 66527500755017)) (node (lf 102815008792731) (lf 101167352037526) (lf 15906480325) (lf 140203773485231)) (node (lf 106113677910169) (lf 104466222637210) (lf 136904298930377) (lf 3293443)) (node (lf 3837174991453258285064) (lf 106115691372719) (lf 6510338127) (lf 3211601))) (node (node (node (lf 117110136348821) (lf 123158187999296) (lf 117110136348821) (lf 117110136348821)) (lf 4362477613) (lf 114912455614601) (lf 59930565173291)) (node (lf 2214830101) (lf 31339638497305) (lf 14966989007) (lf 811059)) (node (lf 6644129827) (lf 68723839311925) (lf 121510733373595) (lf 3293455)) (node (lf 8560118009301034107016) (lf 9371810785588483047582) (lf 140202833862863) (lf 92369177608216))))) (node (node (node (node (node (lf 548899) (lf 116558433779736) (lf 548899) (lf 548899)) (lf 10994520702001000833058) (lf 292768064666533936) (lf 1008928926708908190)) (node (node (lf 1677910035) (lf 138551351017536) (lf 1677910035) (lf 1677910035)) (lf 97318457409704) (lf 128107668906181) (lf 486447590205374506)) (node (lf 6241624093) (lf 66524816023577) (lf 14966972615) (lf 16711884985)) (node (lf 1351717) (lf 95507501207548606221221916) (lf 1810525) (lf 3277077))) (node (node (node (lf 630813) (lf 1376296) (lf 630813) (lf 630813)) (lf 7315234859) (lf 5033746499) (lf 15101206689)) (node (node (lf 252215324504653832) (lf 1785946) (lf 252215324504653832) (lf 252215324504653832)) (lf 270246767524986900) (lf 120410282221763) (lf 13429788191944845393964)) (node (lf 4228112411) (lf 101716973658265) (lf 114912791199944) (lf 8523595838)) (node (lf 30239724216359) (lf 7084401006900703232156) (lf 105180088500219139439820828) (lf 3211559))) (node (node (node (lf 1543675923) (lf 139650057355316) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 112163609419970) (lf 128108608413863)) (node (node (lf 7969822190145161576596) (lf 128658296356966) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307581975) (lf 6241755205) (lf 8523735087)) (node (lf 35736342749209) (lf 32439015923739) (lf 6375923735) (lf 139654890193120)) (node (lf 100617059360931) (lf 69823216705583) (lf 139103053717661) (lf 3350935))) (node (node (node (lf 46731190542357) (lf 119859250413626) (lf 46731190542357) (lf 46731190542357)) (lf 12819226795) (lf 127007486173379) (lf 7047028777)) (node (lf 120407194820755) (lf 31339772813337) (lf 6376005711) (lf 1076488969238724782)) (node (lf 864779649745649816) (lf 35738222026805) (lf 1008925627771322520) (lf 3227913)) (node (lf 128104447402149) (lf 105015911309487) (lf 6376087631) (lf 3318163)))) (node (node (node (node (lf 1597603) (lf 128653061865496) (lf 1597603) (lf 1597603)) (lf 129205167038635) (lf 12953575613) (lf 1843297)) (node (node (lf 3691241495) (lf 128656283091016) (lf 3691241495) (lf 3691241495)) (lf 3959857203) (lf 7969930299079227113608) (lf 130307900137643)) (node (lf 14832345243) (lf 101717107974313) (lf 1712209) (lf 68726792364093)) (node (lf 1315075283132653602) (lf 106115557187741) (lf 53332555816989) (lf 3326231))) (node (node (node (lf 1679517) (lf 138549740404776) (lf 1679517) (lf 1679517)) (lf 4094009381) (lf 13624713411) (lf 6913024035)) (node (node (lf 84122774184073) (lf 139652607492186) (lf 84122774184073) (lf 84122774184073)) (lf 103916265447589) (lf 129206509461699) (lf 138554371817644)) (node (lf 6375858207) (lf 136902151184553) (lf 1794261) (lf 17114587327)) (node (lf 56628003266595) (lf 35738356244535) (lf 139103322218715) (lf 3195179))) (node (node (node (lf 225194276496244755) (lf 116560447045686) (lf 225194276496244755) (lf 225194276496244755)) (lf 7449485359) (lf 1630279) (lf 127558852591782)) (node (node (lf 1269787) (lf 138554169589866) (lf 1269787) (lf 1269787)) (lf 279253966913847318) (lf 13758980293) (lf 69826438291535)) (node (lf 53328528777241) (lf 270248416591036442) (lf 573462) (lf 138555109933248)) (node (lf 819750800968704162) (lf 96111964126363120197550110) (lf 9298167940976811278492) (lf 3227975))) (node (node (node (lf 10182981046451145187346) (lf 128655343566906) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040583343) (lf 1646665) (lf 128108608430249)) (node (lf 981871590655615122) (lf 66524816023607) (lf 7449731147) (lf 7449976881)) (node (lf 1335331) (lf 33539064504365) (lf 52233044189211) (lf 3260685)) (node (lf 101716168319113) (lf 140200551866527) (lf 69825364451359) (lf 3309933)))) (node (node (node (node (lf 145138219417609) (lf 98967321215016) (lf 145138219417609) (lf 145138219417609)) (lf 129205167022243) (lf 12953559217) (lf 53332622934096)) (node (node (lf 100615985504407) (lf 123159530176596) (lf 100615985504407) (lf 100615985504407)) (lf 3691405347) (lf 8560262142083443753096) (lf 129758144315562)) (node (lf 14832345237) (lf 106115288719513) (lf 5436448841) (lf 68726725247036)) (node (lf 99517413531813) (lf 139100906021045) (lf 68725718605853) (lf 3277083))) (node (node (node (lf 647199) (lf 105565196386356) (lf 647199) (lf 647199)) (lf 11611234469) (lf 1663171) (lf 1892455)) (node (node (lf 119307280507017) (lf 136354475212896) (lf 119307280507017) (lf 119307280507017)) (lf 103366442524836) (lf 1053955576194228418) (lf 7449960551)) (node (lf 10671579287) (lf 9150449853405433495704) (lf 1794195) (lf 17114833089)) (node (lf 10847144907794660253730) (lf 35738356211759) (lf 139103053766861) (lf 3178809))) (node (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 56630151028807) (lf 8121032807)) (node (node (lf 10404224882845128286226) (lf 139654889193596) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015642742935) (lf 14832771277) (lf 131407411994831)) (node (lf 10625756950164884652056) (lf 103916399583387) (lf 136903762026697) (lf 3219847)) (node (lf 1384489) (lf 106115691405487) (lf 53332690034767) (lf 3244363))) (node (node (node (lf 99516339658901) (lf 109964048269376) (lf 99516339658901) (lf 99516339658901)) (lf 4362477615) (lf 468418346611146760) (lf 128108541313192)) (node (lf 1946378261) (lf 35737953542185) (lf 4058707078566841499718) (lf 60480387940400)) (node (lf 2886000675) (lf 68723570860061) (lf 51683154018330) (lf 3211535)) (node (lf 8560081976655523119240) (lf 9371810785588751548590) (lf 123710025195727) (lf 3252619)))) (node (node (node (node (lf 11275534473) (lf 109962437656616) (lf 11275534473) (lf 11275534473)) (lf 1417261) (lf 1597507) (lf 15101321377)) (node (node (lf 1253401) (lf 136353669906516) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 12175256455500821782594) (lf 7315742797)) (node (lf 2214846487) (lf 136901614297241) (lf 114912858317001) (lf 2089087)) (node (lf 98967590600869) (lf 106115557138589) (lf 68725987057741) (lf 3178789))) (node (node (node (lf 1695903) (lf 1474612) (lf 1695903) (lf 1695903)) (lf 12685025453) (lf 46734412161093) (lf 495453140528414758)) (node (node (lf 119309428007061) (lf 1917034) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163456660) (lf 7315497035) (lf 8523735143)) (node (lf 14966579351) (lf 34638710399019) (lf 6174711828) (lf 16980582625)) (node (lf 127004935774371) (lf 69823350956063) (lf 123709890928797) (lf 3162431))) (node (node (node (lf 29138736029715) (lf 139650191573046) (lf 29138736029715) (lf 29138736029715)) (lf 11879702695) (lf 12027736546106405347394) (lf 66527500754985)) (node (lf 120407194837147) (lf 855785096552431766) (lf 15906611405) (lf 140203773452495)) (node (lf 123705863954585) (lf 855787295844155546) (lf 123709622395033) (lf 3326211)) (node (lf 3837174995301750325256) (lf 106115691372703) (lf 8523620447) (lf 3342673))) (node (node (node (lf 954848893111279762) (lf 1572928) (lf 954848893111279762) (lf 954848893111279762)) (lf 4362477609) (lf 128107668906183) (lf 61030076801067)) (node (lf 4093911069) (lf 66524279119913) (lf 16040730831) (lf 802866)) (node (lf 11208532131) (lf 68723839311917) (lf 14967070923) (lf 3326223)) (node (lf 1400875) (lf 9371806279240076607646) (lf 140202833862815) (lf 98966247473176))))) (node (node (node (node (node (lf 141841429446674) (lf 123155503644696) (lf 141841429446674) (lf 141841429446674)) (lf 10994736874783114616866) (lf 292768064666533920) (lf 1144037465621479582)) (node (node (lf 2080579607) (lf 139650862661696) (lf 2080579607) (lf 2080579607)) (lf 105564995961004) (lf 128106595131529) (lf 495454789460115498)) (node (lf 10805813403) (lf 66524279021593) (lf 16040714439) (lf 136904835801273)) (node (lf 29139809902627) (lf 95509714816837451367415836) (lf 53332555817045) (lf 3326229))) (node (node (node (lf 630829) (lf 126455112319016) (lf 630829) (lf 630829)) (lf 3288703013) (lf 6644359235) (lf 8302034753247350751392)) (node (node (lf 252219172996694024) (lf 126458467762266) (lf 252219172996694024) (lf 252219172996694024)) (lf 252230719546621972) (lf 129206375243971) (lf 139104127639757)) (node (lf 6375596059) (lf 136901614280873) (lf 123159329751244) (lf 69826371108926)) (node (lf 56628003282983) (lf 9298023808194401632412) (lf 105181121531399715726917660) (lf 3227943))) (node (node (node (lf 1812111379) (lf 102266795671606) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 116561655931074) (lf 131407143297191)) (node (node (lf 7969822186296669536392) (lf 138553901154406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 279253966913945638) (lf 7315497029) (lf 69826438324327)) (node (lf 53328528793625) (lf 2287666513556575436826) (lf 770118) (lf 139654890193088)) (node (lf 127005338427555) (lf 69823216705567) (lf 9298167940976811344076) (lf 3178821))) (node (node (node (lf 46732801155093) (lf 123157785346106) (lf 46732801155093) (lf 46732801155093)) (lf 16040452267) (lf 113263121064130) (lf 66527500509225)) (node (lf 120409073901723) (lf 66524279136309) (lf 7449747535) (lf 1144045712696787118)) (node (lf 1008894837821505688) (lf 35738222026797) (lf 1117015867454554264) (lf 3178765)) (node (lf 128104984289447) (lf 105015911309471) (lf 8523604059) (lf 3342687)))) (node (node (node (node (lf 13020446866) (lf 136349643374616) (lf 13020446866) (lf 13020446866)) (lf 102816082649251) (lf 12953575601) (lf 53332690051153)) (node (node (lf 10256632915856673923090) (lf 138551887888456) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3557187619) (lf 8560226109437932765320) (lf 130857723322570)) (node (lf 10805813397) (lf 101717107974297) (lf 53331750412361) (lf 8389492828)) (node (lf 1315079681447600162) (lf 139101174472891) (lf 51133398294605) (lf 3162395))) (node (node (node (lf 1679533) (lf 139649252048936) (lf 1679533) (lf 1679533)) (lf 7315234853) (lf 1614019) (lf 7181459523)) (node (node (lf 119307280507029) (lf 1835104) (lf 119307280507029) (lf 119307280507029)) (lf 103916265447573) (lf 129207314800843) (lf 130307833036972)) (node (lf 10805829787) (lf 136901614182553) (lf 1745091) (lf 140203706269886)) (node (lf 56628540137507) (lf 35738356244527) (lf 123709890977949) (lf 3244331))) (node (node (node (lf 10134659219) (lf 119858981978166) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 4899528771) (lf 1071984270166769830)) (node (node (lf 50031738724379) (lf 139653681234026) (lf 50031738724379) (lf 50031738724379)) (lf 279253416822489110) (lf 14832738507) (lf 69826438291503)) (node (lf 53330676293661) (lf 279255615845777434) (lf 123709622493385) (lf 3162371)) (node (lf 1035923583082487970) (lf 96114251527134608856825886) (lf 9298167940976408625308) (lf 3342663))) (node (node (node (lf 99516071190675) (lf 136351925076026) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 44535120453701) (lf 136904835670185)) (node (lf 981886983818403986) (lf 31339772715033) (lf 6375989319) (lf 7449944113)) (node (lf 2617548835) (lf 33539064504349) (lf 51683221266506) (lf 3293453)) (node (lf 128105521160357) (lf 140200551833775) (lf 8523604047) (lf 3342701)))) (node (node (node (node (lf 145140366901257) (lf 100066832859176) (lf 145140366901257) (lf 145140366901257)) (lf 837765199746654370) (lf 12953559201) (lf 53332622934048)) (node (node (lf 86871620378770) (lf 1736788) (lf 86871620378770) (lf 86871620378770)) (lf 3691405331) (lf 1663051) (lf 130857655943338)) (node (lf 14832607389) (lf 136902151184567) (lf 6510223437) (lf 16980484317)) (node (lf 810742502202319010) (lf 139100906021037) (lf 53332555767885) (lf 3178785))) (node (node (node (lf 647215) (lf 109963242962996) (lf 647215) (lf 647215)) (lf 12684992683) (lf 1613893) (lf 56631493189671)) (node (node (lf 119309428007063) (lf 138553498501216) (lf 119309428007063) (lf 119309428007063)) (lf 103366442524820) (lf 1053962173398212802) (lf 8523735147)) (node (lf 12819095707) (lf 9150449853405299277976) (lf 119860996096146) (lf 17114800353)) (node (lf 10847144912193109418018) (lf 35738356211743) (lf 139103053766813) (lf 3309881))) (node (node (node (lf 1237139) (lf 128655075131446) (lf 1237139) (lf 1237139)) (lf 7449468967) (lf 6912811079) (lf 7047274569)) (node (lf 10404368998033204142098) (lf 104465954168998) (lf 15906513101) (lf 131407411994799)) (node (lf 10625756967207516225564) (lf 105015911211163) (lf 119311307448473) (lf 3227907)) (node (lf 2066251531580122365960) (lf 106115691405471) (lf 69825498701915) (lf 3342667))) (node (node (node (lf 117108525703317) (lf 116561118134336) (lf 117108525703317) (lf 117108525703317)) (lf 35737416605737) (lf 128106595147973) (lf 136355079848104)) (node (lf 4093878299) (lf 35737953542169) (lf 14027448523) (lf 60480119504944)) (node (lf 3422871587) (lf 35738221977645) (lf 14832853195) (lf 3244303)) (node (lf 8560118005452542083208) (lf 9371810785588751548574) (lf 140202833862875) (lf 3187075)))) (node (node (node (node (lf 13423018121) (lf 116559507521576) (lf 13423018121) (lf 13423018121)) (lf 3288703019) (lf 4765294659) (lf 15101305049)) (node (node (lf 18143619768341) (lf 138552693194836) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834773) (lf 12175328513094859710530) (lf 7315742765)) (node (lf 4228128799) (lf 106115288703145) (lf 123709085573325) (lf 69826438225983)) (node (lf 1368103) (lf 139101174472885) (lf 68725987057693) (lf 3195173))) (node (node (node (lf 1695919) (lf 126455917625396) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 1459208065542299714) (lf 468430992672604198)) (node (node (lf 101715631349897) (lf 2031736) (lf 101715631349897) (lf 101715631349897)) (lf 1499191) (lf 5436448837) (lf 7449927759)) (node (lf 14966841503) (lf 33539064487979) (lf 5704810516) (lf 16980582593)) (node (lf 100617059377319) (lf 34638576148527) (lf 139103322218701) (lf 3211583))) (node (node (node (lf 46730922074131) (lf 105565599039546) (lf 46730922074131) (lf 46730922074131)) (lf 12819243183) (lf 113812943986883) (lf 57731273269289)) (node (lf 102814874558611) (lf 104465886920854) (lf 8707854109071898132676) (lf 140203773452463)) (node (lf 106113677893785) (lf 103366643761306) (lf 136904298930329) (lf 3350935)) (node (lf 3837174995301750308872) (lf 140200686117047) (lf 6510338079) (lf 3277149))) (node (node (node (lf 954862087519248530) (lf 126456722931776) (lf 954862087519248530) (lf 954862087519248530)) (lf 11215908654132681343016) (lf 119310502125705) (lf 495455339820105802)) (node (lf 6241394717) (lf 66524279119897) (lf 13893198023) (lf 2039929)) (node (lf 11476967587) (lf 68723839311901) (lf 14967070875) (lf 3178773)) (node (lf 58827831877675) (lf 1581121) (lf 140202699612367) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ea46bc1090061 0x20d246cc8bf0caa 0x20c246dc2e705da 0x237646d884905f2) (w 0x205a46fc6551131 0xae2470c8490606 0x239600788e38322 0x1dd2473c7750071)) (q (w 0x1c01c87530ff2 0x23ae0d781b111d3 0x1c8a476c37b0e21 0xe241ad48ef8786) (w 0x1aa4353803091e3 0x23d63fb874e91e7 0xa43a787f70ecd 0x12c434a48f7800e))) (q (q (w 0x23ee3a7800691f3 0x1da247ec6b50c79 0x1da601487558eaa 0x1b6402048ff8eea) (w 0x38447949018db6 0x90c26880309207 0xc2482c6910d2e 0x23ca483c399072e)) (q (w 0x16d401849098732 0x2436299800e9217 0x17fc020490f8a6a 0x1f1c21f49118c02) (w 0x244e01c87730ea2 0xb2248ac1a9058d 0xf5c1ad49178112 0x246e0b581409233)))) (q (q (q (w 0x23aa48ec05b0a79 0x102475c08d0116 0x10248fc3ed07d6 0x1ad4458492181ce) (w 0x243c10783609247 0x12c410a800e924b 0x24a61368040924f 0x24ae0de866b0c99)) (q (w 0x24a2496c2150d2d 0xe6c01849298a0e 0x133c26e8694925f 0xa8a2e6c1170b9a) (w 0xb6a498c28d06e2 0x116c2a349338622 0x1fd43e649358bca 0x18ea49bc7770f9b))) (q (q (w 0x24e622d854709e6 0x1c4a3d3c7f50f4d 0xc9c384493b8b16 0x24fe18682da927b) (w 0x1c924a0c30b05b1 0xf6447849438bae 0x251e1b58712928b 0xd6a4a4c31105b1)) (q (w 0x1b0c390494b872a 0x1e463fc8790929b 0x1dd601c80d70eea 0x253e39284f30e45) (w 0x1e3a49ec66f1279 0x1af4391478f8fee 0x139e273872092a3 0x1024a9c5e10c32))))) (q (q (q (q (w 0x1774392495584d2 0x25661f4835a92af 0xb624adc1c30c95 0xf7c4a0495d87a6) (w 0x2586366872092bf 0x1c224b1c0e906c1 0x174c2b849658622 0x25a628c861892cf)) (q (w 0x1df24b5c3710695 0xad23afc0390ebe 0x1fdc3f1477d8712 0x139e27284e68fc7) (w 0x19544b6c4570c75 0x1f024b8c62912df 0xf343e0c7790fe2 0x9f40ef49738072))) (q (q (w 0x25de1dc872492eb 0x1a6437a49798bba 0x25f60cf864a92f7 0x255a4bfc3b90e45) (w 0x113432849818786 0x26162e986169307 0x19224c3c6dd0081 0xe7c15b498988c6)) (q (w 0xcac0b180c89317 0x242e2db890a931b 0x20924c7c0130151 0x11224c8c8890cca) (w 0xc4c16b44d989b2 0x26560e181f89327 0xb4e0be82d30571 0x265e21684cd0891)))) (q (q (q (w 0x23da3e8c7f70fa1 0xa924ccc49b0932 0xdec389499b80ce 0x267e22b8546933b) (w 0x123a3a8c75111f5 0x19c29e48fb886e 0x268e3b380289343 0xbe414683650545)) (q (w 0x269e033853e934b 0x25fa031c0630549 0x12f424e497f8d8e 0xb2225ec6870d02) (w 0x89c20546878516 0x2242a649a9845a 0x26b6226854c9357 0x1d4a47fc8ff0071))) (q (q (w 0x1c3d287538ff2 0x26c614986fc935f 0x26ce04483ad0591 0x1be24dac6c70c79) (w 0x146437849b78a32 0x26ee18882b49373 0x1c824dec5990a79 0x1b1c31d49bf8bba)) (q (w 0x270e0a889689383 0x19424e2c1c90c99 0x1f443b349c78392 0xb6a3b3c029093a) (w 0x14d407549c98636 0x273635b87209397 0x1bca4e7c5d30c29 0x2242a549d184fa)))))) (q (q (q (q (q (w 0x27560a8861693a7 0x275e0d4827d03b9 0x18f24ecc5190c29 0x19c15349db8352) (w 0x24de49b803893bb 0x18ea4efc4370919 0x32a4f0c6b50c52 0x1af439049e380f2)) (q (w 0x1c47a879693cb 0x279e1b8871291eb 0x15324f4c69b0e1d 0x1ddc01c49eb88ae) (w 0xb2447582c68eef 0x27be162864093db 0x14de004800d0a6d 0xd6a4f8c3b30e45))) (q (q (w 0xcac20d49f380aa 0xcc6198870893eb 0x1be24fbc54508e5 0x13c04d49f984fa) (w 0xa8a4fdc0c90196 0x1fc43c549fd851a 0x1e2e01c808f0ef2 0x1dca4ffc42d0969)) (q (w 0x10d425a47738fee 0xa2c4234a018b06 0xfbc0204a03851a 0x281e1f18040940b) (w 0xa4c504c3ad058d 0x283604a82d89417 0x44c03e4a0f87ba 0xe92089c2b9056a)))) (q (q (q (w 0xb5a1d2c02d005e 0x151a508c413081a 0x176c30c8a1389c6 0x16fc2e08030942b) (w 0x17142e180308b7f 0x285e2f887248b8b 0x3f430b4a198796 0xfd250dc59f0e26)) (q (w 0x1aba1fac3f70076 0xb7a1fbc02d0056 0xecc4244a1d8392 0x28864778723143f) (w 0x1f2a511c1c305ad 0xbc35647cb8fee 0x1a6434846ab8d56 0xd6408589048d5b))) (q (q (w 0x8541ac4a2586c2 0x28a62eb8720944f 0x1b0401c87c1079d 0x148c31343cf8d7e) (w 0x6bc316863c8f83 0x28b611a83589457 0xd62517c58b0e1d 0x6c0604a318302)) (q (w 0x28d60bf819a9467 0x28de028810900fd 0xb1a51cc21306b1 0x1eca51dc24b0492) (w 0x9fe13f80290eaa 0x224a3a9c753000d 0x1a6c38847558b16 0x38e071800e8f67))))) (q (q (q (q (w 0x1dba51ec5e70a8d 0x119a3b7c0290fca 0x40c1524a3f8862 0x290e2f187249483) (w 0x95c1634a458796 0xe0c3894a4784b2 0x862525c59f1493 0x1dcc01c4a4d8472)) (q (w 0x293e10685be8ee7 0xd6a528c20d06b1 0x179c4494a538272 0x295e00d80ca94ab) (w 0x142a172c2e5122d 0x1b543474a59895e 0x12bc3474a5b895e 0x297e28e848c94bb))) (q (q (w 0xea2530c01b0191 0x45c2e78a63805e 0x299e119828694cb 0x6343a787f70f39) (w 0x1d3e315862d000e 0x29a60c881950431 0xb340cf89ad0c9d 0x13344ff4a6b8112)) (q (w 0x28d611a8a3493ff 0x25c2536c315141d 0x1af41e749718d6a 0x29ae1798a6a879f) (w 0x1a3abc757000d 0x1d6c00347598eb2 0x1e3ae80068eb7 0xa23aec76d0051)))) (q (q (q (w 0x1dc4014476b8ed6 0x1db63bc80388053 0x18ca01cc77b0071 0x1fa431947718fd6) (w 0x1de63fb87aa8c67 0x1e023bdc7f70f79 0x1fe43cf47818ff2 0x1eae3fc87ac8f3f)) (q (w 0x18ca3d6c7f90fa5 0x1fd43b246338ff2 0x1e0e3fa87828ecb 0x1d5a3d0c7f50f41) (w 0x1fc43ac47578fea 0x1d763f8875c8eb3 0x1d6a3b6c7f10ed9 0x1f9401c475b8fca))) (q (q (w 0x1e1e3e287868073 0x1a3c6c7c50f19 0x1f1401440078f8a 0x1ef612d8a668053) (w 0x1f16433858b10c9 0xa4c1d682e91229 0x65e11a81968fa7 0x1f960a883010815)) (q (w 0x1fa634782390d2d 0x1fae1d682e90809 0x15543f8c6690e11 0x1f163e2870e8feb) (w 0xae415b823f0331 0x65a3fcc0730fef 0x1fa4358419782fe 0x11f433b4a678d1e))))))) (q (q (q (q (q (q (w 0x20f2537c64b0ca2 0x243fc4a7193ce 0x29ce03c80c48ff3 0xdc441d858b1071) (w 0x1f163e28a710e22 0x22f253ac2630081 0xba43ff4a778d36 0xbac3fd4a798602)) (q (w 0x22fa53cca79102e 0x248c4594a7b8cc6 0x29f6221848c9247 0x180a53fc13d012d) (w 0x1822301c607007a 0x142437486078076 0x146400984729503 0x2a161e187249507))) (q (q (w 0x2a1e42f8977108d 0x215a33fc6b50cfd 0x287a544ca85139a 0x212250fc725150a) (w 0x2a1a545c3b30786 0x18a44da4a87943e 0x2a360e38650936b 0x2a3e133826b0305)) (q (w 0x2a46183801303bd 0x2a4e17982f10ff5 0x2a4c40b83070ffd 0x1ec1ce82b6902f) (w 0x22041d6834a9527 0x144447f4a9590da 0x5340a38a978a2e 0x22d440786170c2a)))) (q (q (q (w 0x22d610a8a24828f 0x22b2512c293058d 0x228a54cc8b90ba6 0x2a6654c85dd0bce) (w 0x20d254dc3b310f9 0x205254ec81b05fa 0x2a7654e830305f2 0x185c4a9859711fd)) (q (w 0x2a863c888e6953f 0x1e6c0a980f30ae1 0x185430b84e70eda 0x1e5c0a94aa38b0e) (w 0x22942e988ae954b 0x22542e98892954f 0x20e62e988389553 0x13a422e80070f9d))) (q (q (w 0x2aae3ae879a89d3 0xf143c54aad82a6 0x12c07980d4955f 0x1d5c3c94ab1823a) (w 0x2a8655080d49567 0x1f2255ac28d0df9 0x117255bc43f000e 0xf1439084f1126e)) (q (w 0x2aee04082d89573 0x2af61e383c511fd 0x122a55fc2730ded 0x141c2334ac18aae) (w 0x2b161e182c89587 0x2b1e13e82f50809 0x10fc03587870f91 0x2b264e6889a8f0f))))) (q (q (q (q (w 0x22323e8c7d11345 0x6a44da488d8a32 0x2b3613e87e49597 0x6da567c7cb0f8d) (w 0x6de0ef81dd02de 0xdb4568c18b0545 0x2b5613e840495a7 0x185256bcac71055)) (q (w 0x2b662c485138a26 0x1fba56dc62f0df9 0x161c4d047ef8052 0x2b7e2c4876895bb) (w 0xbf4569c28d15a5 0x166c2cb876895c3 0x2b9613886f695c7 0x22fa3bac2530ee9))) (q (q (w 0x4c23a4ae785fa 0x2ba600981dc88eb 0xa92575c7a10319 0xa341b78aed80d2) (w 0x2bc60a4840695df 0x1adc45e4af386ca 0x2bde35e887e95eb 0x185257cc0610a7d)) (q (w 0x1dcc5718afb89ce 0x14ea57ec7970f32 0x18429e443b8876 0x2b8c21d875715ff) (w 0x1dcc3bb88e71346 0x178c2f083c51603 0x2c0e57787210e46 0x1ddc06b8253069d)))) (q (q (q (w 0x2c163ac87570f2a 0x14ec583c4230df9 0x14fa582caff160a 0x1dc421183490542) (w 0x1bf436586cf04a6 0x165c571876f11ce 0x2c140c58187051a 0x1c8c5778187051a)) (q (w 0x1b3e39285e10bc6 0x1bf429f84230ee1 0x2c263b28016960b 0x76406b86670f26) (w 0x94c12b81d7069e 0x145c30d41d7849a 0x1e5c4d18ae302a6 0x17840eb877311ce))) (q (q (w 0x2bbc39187250bc6 0xa9c033806115a6 0x54c54f41d7851a 0xeb442e425395fa) (w 0x5c0ed4a9f910e 0x1c7c1294afd8346 0x1b3c58183c7078a 0x2c0e5698aef030e)) (q (w 0x102585c6cf1349 0xf1c5574b0d87b6 0x48c3c980d6955f 0x60410b4b0f8eae) (w 0x14f4262853e9623 0x2c562ee854a9627 0x1d4a58bc7ad11cd 0x17c21dc9a30876)))))) (q (q (q (q (q (w 0x239c571853d00ca 0x1adc42040658ee6 0x2c6e35e883e9633 0x239a58eca970c29) (w 0x2bea21dc7730876 0x81c1a64afb8bc2 0x2c862f78960963f 0x2532591c4f10a8d)) (q (w 0x18406b4b258bde 0x2c9e1468aef054a 0x186233ec67d040d 0x1e6447384e702a6) (w 0x11c3ca80d69653 0xa3456982a50eba 0x239c2f08b289657 0x152a594cad30ed2))) (q (q (w 0x61c47b4b2d8096 0x2ca247bc9fd15a6 0x2ca61d983c5078e 0x1a42597c67b040d) (w 0x1142a54a7594ea 0x2cce36188e69663 0x17743b48b358e42 0x1c444fe859d045e)) (q (w 0xf1c1b889e71496 0x16742894b37878a 0x2ce6575876a8a27 0x16962d2875d0fbd) (w 0x29a3efc1251655 0x35a59dc129023e 0x1e5a091c1230096 0x279a59ec1530ee6)))) (q (q (q (w 0x3ec5524b3f8b16 0x2a9657d86170ee6 0x2d061a5856d0e49 0x2d0e30b809f0a95) (w 0x23fa3aac5990ea9 0x185457d83730986 0xf141e387130e1e 0xa4c5624b458e4a)) (q (w 0xf1c1e288e6958b 0x2afe3628abe968f 0xdcc38882250691 0x2d2e17e8aee9693) (w 0x75e17e8b0303ad 0xf1c5708b4b04a5 0x2c0e39283b3078a 0xd345a6c1fd0d21))) (q (q (w 0x3c41b780f311e6 0x1e5c146861702a6 0x1b0c46580f38ee6 0xf1c58188d1139a) (w 0x1acc39283b3078a 0x1b0c0794b4f8e42 0x1acc5a7889f1592 0x1c841e383c50766)) (q (w 0x20a2564c5dd0e4a 0x1acc4e686c301e6 0x1c841e383c50766 0x2b2441685dd0e4a) (w 0xa9c0c3806481e7 0x19c17d828d15c2 0x17841e288bf00cb 0x1b3c1534ac98bc6))))) (q (q (q (q (w 0x1b3e03382fb051a 0x18a564cac90ad6 0x225a031c28d06de 0xa9a564c8251592) (w 0x18c58e4b4f830e 0xbec4d0889d15c2 0x2c7639283c5078e 0xa9430a836d152d)) (q (w 0x207c17f806715de 0xf1c1e28b1d1056 0xa340798ac90e4a 0xbf458581d681e7) (w 0x1941e286ce83af 0xd3a367c5e10bc6 0x13243b44ac9840e 0x1c7c5a386f11617))) (q (q (w 0xf1c5708252963b 0x94e39283b3078a 0x186421385191571 0x94c45f4ab98a8e) (w 0x2a5c30c42538b36 0xdbc5204b5182a6 0x1e6c5708b511483 0x227417e86c30eda)) (q (w 0xf1c390828d04a6 0x94e39283b3078a 0x1dbc4b086c91609 0x2b84153818700ca) (w 0xf141e38721051a 0x19603382fb0e4a 0x225c2cd8597117e 0x8841a6425384a6)))) (q (q (q (w 0xdb414689fd164e 0xf1c55c86fc960b 0x54c39086bd0e4a 0x1b0c3b6879b0766) (w 0x1c8439283c5078e 0x2ae417f8b049573 0x1b0c473879115c6 0x94c415881f0b36)) (q (w 0x1c9439083c7078a 0xa342b580f30bba 0x54c54b861a81e7 0x2d1c3b68ae30f36) (w 0x2d2c0eb83c50766 0x224c45486cf15c2 0x175c2f185e11042 0x2c0c55188a883af))) (q (q (w 0x1c941d983c5078e 0x2a941b782a484a7 0x1e6c1d9828d16a2 0xf1c39086c30eda) (w 0x2b7a367c725078a 0x2d1c57086cf0b1a 0x227444982fd0d86 0x94e392872104a6)) (q (w 0x22a42cd859700c9 0x1852032cadd1342 0x2d1c3b48a970b12 0x224c57086c300c6) (w 0x94c17d8065113a 0x1c941e283c70e42 0x161c4d08aa280cb 0xecc0328821103e)))))))) (q (q (q (q (q (q (q (w 0x75c39283c7078a 0x10f422e406581e6 0x153437e853b0c5a 0x1ddc3b480050f9a) (w 0xf1c5a38aaf0876 0x1da2002c3c50786 0x3ce5a38b1d0982 0xd2403081270ee9)) (q (w 0x75e14682a50696 0x2902032c065115d 0x23cc38d4253851a 0x94c55282a48d9f) (w 0xf141e3828d06de 0x22ea1b7c7250766 0x162445247758c92 0x2a5c5a386150ed2))) (q (q (w 0x151a410c3c5078e 0x2040524a41884e 0x1b0c29688209547 0x18c57087210e4a) (w 0x72c328482185fa 0x18642608616954b 0x1db43cd8153155f 0xf1c1b78b29129a)) (q (w 0x1c941d982fd078a 0x185c57d8b3c86df 0x1774410836e929b 0x260a1b7c82500ca) (w 0x16240a34821833e 0x1b0c5a383c50ed2 0x2b4c04e87250e42 0x14b445482fb00c6)))) (q (q (q (w 0xecc5a841479056 0xf1c1e2876d0f36 0x163406785708b13 0xaa4598806c9307) (w 0xa342c4836d0316 0x1c843618b470f02 0x127c2ba418b8e4a 0x16260e4800e86db)) (q (w 0x14b445489830315 0x17741b7882b028e 0x102032c0650a72 0x62e36a81478dae) (w 0x1a74378436f8ca2 0x194457482b8a2a 0x2ae61e1891680cb 0x4740a985171555))) (q (q (w 0x81a555c6170c2a 0x16644f34adf8ef2 0x19459b89569607 0x2c1617e882480cb) (w 0x19645f88af00ca 0x3a58ec73f10f9 0xecc3924b278a62 0x2b1e1b28ac69653)) (q (w 0xbec0318ad30ed1 0x2d1e213845c966f 0x2b1a3f8c5610fe1 0x2d4643e8b4b8766) (w 0x209403288c10e7e 0x2d4e4ec888880cb 0x2d561a68187040d 0x1f142ce86a31579))))) (q (q (q (q (w 0x14b419c89e71496 0x1c84361872500ca 0x292e32987088f8b 0x2d5e13c86a30de5) (w 0x2a623e2c5dd0f89 0x1f7c5aa4b598a5a 0x166444b47df9262 0x22bc03287c513ce)) (q (w 0xdc414687de80cb 0x2cba3e2c76f0f62 0x92c0ee47df82f6 0x19603288c2965f) (w 0x2d5628b84c70de1 0x2d6e30a81210c35 0x1112032c0651079 0x18f2216c42d099a))) (q (q (w 0x2c320d1c62d0346 0x5442044b0d87ba 0x1a8c3884b5d8602 0x1be25b0c37316bf) (w 0x1c4a5b1c6a304f2 0x2d9e2cf8b6586ea 0x268c2ce86a10e1d 0x1be25b4cb6116ce)) (q (w 0x1d044604b6b8d5a 0x2dbe1d9887d16db 0x2b5e441836515ad 0x125b7cb6f0e49) (w 0xa3457780f315fe 0x9c420d40058bde 0x2b22079c6f706c6 0x1840ed80d702f2)))) (q (q (q (w 0x1da4589828d0542 0xa3457781d70dfa 0x1eac3c88ae105fa 0x14b443b41d791ce) (w 0xa861b28ad483b7 0x2a6c17d87ab90fa 0x140ed88789593 0x2b840edc3b30bce)) (q (w 0xecc44182fd0cc6 0x1ddc58481d69627 0x2b5c33182a110ee 0x1adc36288a50a5a) (w 0x17c45648b1308da 0x2c4c39185e70bde 0xbd444141d79592 0x2db40eb8ac985fa))) (q (q (w 0x19220ebc06516de 0x2c262a3844d0cee 0x1c8435986bd118e 0x1bc426384749627) (w 0x2db638f8abd0a2a 0x55c28a89f7014d 0x1db4473879b166e 0x17bc5b687230d8a)) (q (w 0x18c0098ad30be2 0x139c2778472814f 0x198c30680a693ef 0x3cc1524b3785fa) (w 0x32c313805b0a1a 0x227c18a85530b52 0xf0c38f800510b6 0x58c2e8828d0756)))))) (q (q (q (q (q (w 0x162f388ab1022 0xd3a079c4a90a49 0x18431980d702f6 0x10f4238853f089e) (w 0x2bbc37e87690a2a 0x239c3ca852d113e 0x254435b86c50eda 0x179c45580050e46)) (q (w 0x223c14685f10bde 0x2cdc17e8ad30cc6 0x1d04468888f1626 0xa82002c02107fe) (w 0x2c2443f417b8766 0x5ec39086b30d7a 0x27dc5b6417b9592 0x198c1d988750026))) (q (q (w 0xa840538874889f 0x198c5698063089e 0xecc56b40a78c1a 0x2b2405382a19106) (w 0x2b4c0ed87aa814f 0x5ec05382a10cc6 0x1940eb80051592 0x146c01487dc800b)) (q (w 0x5ee31486fc814f 0x1c8a0ebc761002d 0x10f423841db8d6e 0x113e36287228543) (w 0x1f6428d4471878a 0x1600288248a4b 0x1c844e686bd1189 0x143a180648b53)))) (q (q (q (w 0x10c427f8466800b 0x160028b508c67 0x10123b0c2f71335 0x1441247ab84ea) (w 0x34c067806c800b 0x164c2ca8abc819f 0x94c3508abc918b 0x2b4c1b889e70e22)) (q (w 0x1c9457387210d86 0x15b458f48d1800a 0xdc44d187c50ef2 0x2caa3e2c253051a) (w 0x1f141a58b41024e 0x94c350869b030e 0x1c445b082a308e2 0xdc414682fd13ce))) (q (q (w 0x1600288d1117e 0x145a5874310f9 0x5cc0c6400580ca 0x234622e854c8f8b) (w 0x27de0b88221040d 0x229255ec0051049 0x17ac3904ac98bce 0x23f631488fc8bd7)) (q (w 0x2b4e02e82910549 0x2b5e0e1831b03ed 0x2b9e16482550595 0x13bc577c12d11cd) (w 0x2c4e36e872e9613 0xb5a58fc3210ef9 0xfa41ac4b2b8622 0x13c1f38096966f))))) (q (q (q (q (w 0x2d06188893305ae 0xdfc1be84c1014d 0x1dca5a8c7110e1e 0x2db61648ae7076e) (w 0x2dbe1bf814b0815 0x2dc613e86630ded 0xd6c1af82651499 0x93c0ba820496e7)) (q (w 0xd6c11b8360840b 0x2dd6215846a849f 0x2dde1d083a30061 0x2de622c845b11d1) (w 0x13e621984f908d5 0xada5bdc4571355 0x2dfe1948b7d80f2 0x18ac165808b0ead))) (q (q (w 0x19bc3844b818352 0x194433484669707 0x9f43f54b858c96 0x2e1e38086268fd7) (w 0x7625c4c6bd0de5 0x9f40ec4b8b8352 0x2e3e1098690971b 0x2e461e48a470e45)) (q (w 0x2e4e0df83db05b9 0x1c825cac5d313b1 0x186a5cbc6c30bc2 0x14f25ccc6f70806) (w 0x2e760828b9b8202 0x101c07f80fb0a79 0x130429d4b9f973a 0x3f42024ba1897e)))) (q (q (q (w 0xbfc4cd4ba38812 0x2bce1d88af2974b 0xe125d3c38906b1 0x152a1c2c75d0f72) (w 0x16843874ba9811a 0x1ee63ae87b89757 0x3525d6c38116bd 0x4ac3924baf808e)) (q (w 0x19425d8c3cb0592 0x139c28d4bb389fe 0x1b26364877289cf 0x1c224cdc37b1335) (w 0x4c404d4bb58cd6 0x2bb61bc8aec976f 0xb8c1db808d0591 0xdec2024bb98516))) (q (q (w 0x2ef62c8899c9777 0x2efe10983eb06c1 0x1a425e0c26d07f5 0x13bc31d4bc384c6) (w 0xde40a78406978b 0x2f26030804c978f 0xa8c5e5c2270809 0x26bc0da4bcd86ee)) (q (w 0xdde1bb8ad0935f 0x2b4613e85190ded 0x1c4a5e7c5910a79 0xe5415d4bd18b22) (w 0x2f5614b86fc97a7 0xa8a5ebc2490809 0x2f5a5ecc17702de 0x9a40e74bd784aa))))))) (q (q (q (q (q (q (w 0x97e12f828697b7 0x48608f81210e49 0x2f7636c85ff0e5d 0x2f7e315862d0ead) (w 0x14ea56bc66b15ad 0x174c2a54be18b32 0x2f962f3872497c7 0x152a5f3c3bd11fd)) (q (w 0x1b1c3914be98bce 0x2fb61ee809697d7 0x2f0e0e7826b1785 0x115c5f7c5d30a8d) (w 0x2fce2f389cc97e3 0x2e3a5fac135012d 0x2240514b8f8dae 0xc4c1e98a2297ef))) (q (q (w 0x1534277854a97f3 0x2ff629184de97f7 0x1c9a5ffc5dd0c29 0x662600c5f1077a) (w 0x300e15b82bb064e 0xa8a577c4e515dd 0x3b2602c2e70516 0x8d410b410d821a)) (q (w 0x302608580ea980f 0x1c8211ec23d050d 0x136c2224c0b8bce 0x303e20f8546981b) (w 0x44a608c27b11fd 0x1242609c2b900a6 0x25a27cc49509f2 0x305616b82db0276)))) (q (q (q (w 0x305e0a7859b0c2d 0x145e28b859717fd 0x306614582e3058d 0x3b253fc05714fd) (w 0x1d5a60dc07300f6 0x16225eacbd5052a 0x1184007458988c2 0x192c2c48648983b)) (q (w 0x21c4504885a8b13 0x9344734c1f910a 0x936391894f0242 0x185c28780fd11fd) (w 0x192a287c5130c2a 0x3e455045138382 0x2a862ba856f024a 0xc2610c10701d9))) (q (q (w 0x72611c4dd022e 0x268a612c3270652 0x1c3c38986a106ea 0x92e125844e984f) (w 0x1c842a384f108b9 0x1d7c3f94c298bba 0xe441c980308fe7 0x1a52616c2b51857)) (q (w 0x2c03e4c2f842a 0xb6c5ed82d89863 0x30ce1ca835897b7 0x30d601c87a90365) (w 0x2dd62498b750929 0xd7a5a7c28f169d 0x5142034c3781d2 0xb7c0f482d89873))))) (q (q (q (q (w 0x1c6c1b184049877 0x101261ec6990dda 0x13c0894c3f8456 0x7a433b4c418572) (w 0x102a0f4c6510c92 0xee448b4c4384fa 0x139427986f0922f 0x311603e82ba89cb)) (q (w 0x25d2623c36b0e21 0x2c8a4bac0130602 0xc4c51144f389e6 0x2d7e1be8b5e9647) (w 0x1f9e3af87e70be5 0x312636283c90e45 0x312e175828b122d 0x31361fd818106c1))) (q (q (w 0x1c3c24b86990d1d 0x9ec3794c4f8ade 0x9d46084c518d46 0x314e18e87089823) (w 0x168462ac43d0a75 0x31662d1871298af 0x4a42a54c5b86fe 0x164c3b44c5d8e4a)) (q (w 0x154c4f14c5f8b2a 0x318e2eb897698c3 0x25a632c17d0331 0x6740c14c67863a) (w 0x1324261861a98d3 0x8ac118840a98d7 0x31be2cc870e98db 0x1112172c28b05c9)))) (q (q (q (w 0x1b42638c5430a5e 0x5f408946d18fe6 0x1e452b47f38012 0xb5a639c3250aae) (w 0x1e415d4c758376 0x31e610a869098ef 0x1c6a3dcc7b9070d 0x5fc0cc4c7b872a)) (q (w 0x8b411481d898fb 0x32061b8871098ff 0x1e4641c3250571 0x321e1b587ea990b) (w 0x2732644c3e905ad 0x162c30a4c8b8bba 0x162c4a34c8d8bae 0x324602d82b6991f))) (q (q (w 0xb5a649c3c31449 0x2fd264ac30b07be 0x26240204bf580aa 0x301e0bf8c069313) (w 0x1f7a588c2631621 0xc4c5c94225844a 0x2e4e36986508fbf 0x2a424e0c6291381)) (q (w 0x10942744a918cce 0xdde17a837689d3 0x2af24cdc2f71335 0x1c740024abd853a) (w 0x2f5637d8bd4800b 0x171e2e3802d0b95 0x172e370803f0dc5 0x2af2370c2eb122d)))))) (q (q (q (q (q (w 0x75400246e38e3a 0x245e1358040800b 0x7ea55ec01b03f1 0xfc45024c978036) (w 0x326609d8928940b 0x326e34c868f14ed 0x124424984d30891 0x73a64fc46b193b)) (q (w 0x328618d83610302 0x149a651c1bf05ad 0x137a27bc4f70996 0x228a23dc47908f6) (w 0x1d563aa88950b22 0x173a451c05501d5 0x4ec1f945cf8056 0x20cc1498830994b))) (q (q (w 0x32a60e5864a994f 0x264a655c1bd03ed 0x71c0204cad837e 0x15bc0938bae995f) (w 0x6c2b341278ae6 0x2f5c0ba8ade8acf 0x132407c869b1346 0x2d84512834b0692)) (q (w 0xdac1498947188e 0xdf413d840482eb 0x2ebe28886f095bf 0x32c6136813f0081) (w 0x1c3a659c0e106bd 0x4d44514cb58b22 0x32de36f872e9147 0x192a65cc00b012d)))) (q (q (q (w 0x12b410c4cbb8cd6 0x10c42594cbd801a 0x197c31f4cbf89fe 0x17744f2465f8352) (w 0x330e13282169983 0x33161d682ed13d9 0x1a543478267042d 0x33262e989d4998f)) (q (w 0xc2665c3b90e4d 0x294a2dec5b90b7a 0x99c3974a53827e 0x192a666c3eb06b2) (w 0x326616d864d1932 0xc448584a90b05 0x333e1cc839706a6 0xada668c8f30d21))) (q (q (w 0xe9a669c0750642 0x5d266ac23f022e 0x1bec165417585da 0x18040204cd78cbe) (w 0x336e12082ba99b3 0x66a66ec2f715a5 0x4445be419b847e 0x14bc29888e499bf)) (q (w 0x22ac5f288d491cb 0x834070803099c3 0x432671c35906b6 0xd7c1ac810d826e) (w 0x339e118838499cb 0x30fa5e5c22d1795 0x17ec5894c3f8462 0x1cbc28286509627))))) (q (q (q (q (w 0x13443584ce98dba 0x24b434889090486 0xe341c5803099d7 0x33b603d82ba871b) (w 0x33be1af813701d9 0xaea678c6291569 0x102679c1930742 0xeb40ba4cf58422)) (q (w 0x18f437d834882eb 0x9f437681b3040e 0x309a67bc40504ea 0x17b43b988e718be) (w 0x11c45b08725129e 0x23143b98c2698bf 0x17aa462c3c716c2 0x317c46285eb8d86))) (q (q (w 0x2b0c32648c588e2 0x64415a4ac38c96 0x2d7613e8b5c98bf 0x86a67cc3ef196d) (w 0x6ec0074237846e 0xbcc4244cfb982a 0xbb43ff4cfd860a 0x1c223ffccfd1006)) (q (w 0x33f633785550636 0x3a528c39714a1 0x1fa45884cff8a6a 0x3fc5854d018d2e) (w 0x23b44ce822b049a 0x9361bd8bbb080e 0x15ca497c39d125d 0x70c16d4b0b8b22)))) (q (q (q (w 0x340e03a82b69777 0x1b22150cba10541 0xfa439746c98d96 0x1b7436f80409a0b) (w 0x34261f782d69a0f 0x8ec1424d0b8396 0x343e01581989a1b 0x328a688c11300fa)) (q (w 0x1b643974d13861a 0x345e20e849e9a2b 0x2eea68cc369152d 0x4440b24d1b861a) (w 0x347e1868a229a3b 0x77a690c7a10ed5 0x32c213bcbcb04ee 0x32645914cb18a12))) (q (q (w 0x34961e9835a9a47 0x1025ddc3131775 0xb72693c3e507ce 0x7ca694c3f1012a) (w 0xc646944d2b8502 0xb760df82dc9a53 0xb7a696c3f10081 0x198c4114d2f837e)) (q (w 0x204454188b69a63 0x34ce34d89d09507 0x34d61f885fd0e5d 0x2b5269bc997091d) (w 0x161461e4ad58606 0x34ee0ca82bc9a73 0x34f6330827d136d 0x32aa69fc6d30e5d))))))))) (q (q (q (q (q (q (q (q (w 0x24bc6814cab8322 0xf044734d038062 0x15404d4d41877e 0x9a41fd4d43826a) (w 0x4ec09a83609a8b 0x32ce6158cb29a8f 0x23fa6a4c4dd0d1d 0x130c6734d4b8462)) (q (w 0x353e1cc80309a9b 0x142a6a8c52d132d 0x112422384d308ee 0x343958d510a5a) (w 0x19140c14d518bfe 0x160c1a9871a9aa7 0x355e483871a9aab 0x22ba6aacd550942))) (q (q (w 0x225c29d8d598b32 0xaec192807c9ab7 0x17744574d5d856a 0x23026b0c8c31abf) (w 0x10443a34d5b9ab6 0x134c6aa8d5b0c4e 0x342238449090a 0x1d2a6aac4371aa2)) (q (w 0x356c6b1c71b071e 0x354421b8d550bea 0xeac39288c29aab 0x14b46aa4d658ba2) (w 0x30bc2e5850a9aab 0x22e45f088a09acf 0x1c8c4ab89229ad3 0x322c45b4d6b9ad2)))) (q (q (q (w 0x35ae6b588d5119a 0x35b61d587251ad1 0x35be45e86291175 0x22ea6b6c5d11ad9) (w 0x35c646188bd136a 0x6741a88183033e 0x35b44608c7b0e36 0x19a43378d670bea)) (q (w 0xbc2698c2f08ee 0x194c2248997088e 0x35546a8800d086e 0x35462ee88b086a3) (w 0x355646a85dd116d 0xd426b6c32718bd 0x35a446a43518a5a 0x22f436388ba9ad3))) (q (q (w 0x230c6b9c7230d8f 0x35de1908b7c9aeb 0x22ec44484571381 0x17fc2c14d79917a) (w 0x35ac206871a9af7 0x17d4284868f138e 0x11dc1d584370b06 0x35ec1fc83fd088e)) (q (w 0x34224802d01d6 0xfc01e89970012 0x356444b435186a2 0xad26b5c70f1ab3) (w 0x35fe4978d7d8616 0x1fa6c0c3df0e99 0x360e06380c9021e 0xd424b5c28d12d5))))) (q (q (q (q (w 0x42407543518a5a 0x361e03288689b0b 0x362609f81370b05 0x160a6c5c00d088d) (w 0x363600480eb0e5a 0x1eca6c7c3ab1ae9 0x22f4460887d06d6 0x2a346c74d9190d2)) (q (w 0x104136868f1b1a 0x11244cb8d89005a 0xd446c58477001a 0x9b413286909b17) (w 0x218c5d288009b1b 0x1af46a8486f90de 0x35d26a8c7250e46 0x10413683eb151a))) (q (q (w 0x30bc1d5858301ce 0x1041f58d649b1f 0x111c23b8d8f027e 0x362c1a8800d132e) (w 0x3596107818286a3 0x23021a8c52d06a1 0x9f443e4d8b94ee 0x21f41bd883c9b1f)) (q (w 0x11dc21584469b27 0xb401783a68857 0x120c269844a88ef 0x120e53b87108897) (w 0x35ae4608a771ad5 0x3612637cc6f115d 0xd444874d8580a2 0x365618587f686a3)))) (q (q (q (w 0xada6cbc0e9001d 0x35e44614d99864a 0x366e02a80969af3 0x214a6cec073001d) (w 0x3a6cfc83d05ce 0xb9c4224da1809e 0xd941a54da390ba 0x274c4004da5851a)) (q (w 0x36a634d88ce9b4f 0x133415c8d850b05 0x21aa6d5cd7f0616 0x2c644224dad8d7a) (w 0x231c565882c9633 0x2022565c8cd10b6 0x1ba26d7c85305e6 0x30ac15d4db18cd2))) (q (q (w 0x36d638788c09b67 0x225a6dbc53309b1 0x36dc1a84db98a76 0x36d66c58db486a3) (w 0xada6ddc6511add 0x14b41a84dbd925e 0x21a44a3887c86a3 0xdc41b588349b7f)) (q (w 0x370e53888689b83 0xae26e2c30f0571 0x45c15d4dc7861a 0xc3c03e4117822a) (w 0xc26e4c2bb056a 0x1ad44e84dcb8b5e 0x1a5425786e89b9b 0x36341068dcf8d22)))))) (q (q (q (q (q (w 0x365e6cb835e9ba3 0x29662ff86d914b1 0x20f26e9c20d0d29 0x142a6eac87d133a) (w 0xc8c15b4dd78bea 0x376e1d6887c9bb3 0x377e4348ddd90a6 0x136254aca9510ad)) (q (w 0xecc4404de18b66 0x2a6c4344de390da 0x1fe45db80c69537 0xf0c4344bb78196) (w 0xb7a6f2c72510a6 0x37944614de78396 0x37ae22c85469bd3 0x1026f6c3c31099))) (q (q (w 0x37be16b800f038a 0xb7c16b830f14fd 0x280e5018ca694ff 0x3a653cd850575) (w 0x4d407282df0302 0x82e105869481cb 0x21426c2c3710699 0x211a6f8c8ef0bba)) (q (w 0x27fa6f9c85f0772 0x35644604df58a06 0x37e62d488c29bef 0xad26fdcc811075) (w 0x7043284dfd832a 0xc646cd4dff8dbe 0x366e0df82d705be 0x189c6ad4e018082)))) (q (q (q (w 0x380e2c180eb025e 0x230c702c6b30e41 0x17d4020890f151a 0x17446ad85f70bf2) (w 0x14d429686731c06 0x189c09780ea9c07 0x17dc6fc4e078b06 0x19b46b58e070ba2)) (q (w 0x10ac01684851c06 0x1124223844b132e 0x10dc296853509b2 0x1ca453a8b929c07) (w 0x29d669f8a5b0c02 0x21a4429817510f9 0x382e01d86e89c13 0x20426e1cd591b85))) (q (q (w 0x204644f8843134e 0x21a2706c7211185 0x23bc4294e0f9652 0x384e4618e1190d2) (w 0x385634782670d29 0x3ac67a85090b05 0x35a67088d689c2f 0x35a453f80e50b05)) (q (w 0x14b4369866d1b0e 0xc7c15c4d698d66 0x38646e188109c33 0xc7c06448118186) (w 0x4d4408807f00fa 0x18042c1874d025e 0x14b46b486730dd2 0x204601e8c070a6a))))) (q (q (q (q (w 0x20446b4c5f91c0d 0x385466381811c2e 0x1214243868f0d2a 0x112c4cb802d005e) (w 0x14d426c8449088e 0xd4421b8e030a5a 0x1d2c1cf8d869023 0x2a244344dc38e36)) (q (w 0x380e14988529513 0x211a70cc3ad10ed 0x274c4094da79b4e 0x369c50f8e1b90ba) (w 0x387e0458b789c3b 0x38860208a8d001d 0x369c6b789b110a5 0x152c04080c31876))) (q (q (w 0x37bc4fd4c3b8ce6 0x388461d807d055e 0x1cd43948169074a 0x1c6c21583510bfe) (w 0x17442238487090a 0x112401680eb0b06 0x14b44cb8de10a6a 0x33ec6f447299022)) (q (w 0x105c6e1807f14ae 0x1ca43a5839f0826 0x174422384850e36 0x112401680eb0b06) (w 0x14b44cb8de10a6a 0x27ec70e47299022 0x243c5478a7f055a 0x14d47108041122e)))) (q (q (q (w 0xc346f74c3b8ba2 0xe9461d86731bd2 0x17dc30e87410bea 0x10ac38d83510e52) (w 0x17442238487090a 0x112401680eb0b06 0x14b44cb8de10a6a 0x385c66340eb9022)) (q (w 0x3784075868f0d2a 0xb44cb85351022 0x3ae2968449005e 0x1bf41a6867b1529) (w 0x19ee6c788248c3b 0x380c30e87298de6 0x1b943368a1d10d2 0x1cbc06681350d66))) (q (q (w 0x194c30087350b06 0x1c6c1b1899706a2 0x1bf230ec03b007a 0x19b467d8d6f1406) (w 0x105c03f80cb1b86 0x1c6c3a5839f0826 0x35a400784870c3a 0xb4223848501d6)) (q (w 0x14b422589970892 0x18764088de10a6a 0x2a5629f81030a75 0xd1a61dce191099) (w 0x3944348e031bba 0x180439a8583019a 0x378438d836306a2 0x265c30e869503fa))))))) (q (q (q (q (q (q (w 0x363e07588110a5a 0x280c032886f1065 0x2844336807f0196 0x1ba41cf8413082e) (w 0x1a540c08d8f0e96 0x3c6b4861d0d1e 0x121c075803d0076 0x265c1b1802d090a)) (q (w 0x1c6c22484470896 0x20446f0852d0a6a 0x104e547890e81d7 0x187645988fd1161) (w 0x197a408c1c505bd 0x25c442b486f88ae 0x81a501c84b10aa 0x81e1a6834b04a2))) (q (q (w 0x284643f8c43104d 0x8ae37b822b0de1 0x310e4118c4310f5 0x363e3978df50b05) (w 0x369e0208811001d 0x35a6e1c9d31015 0xad26eec349024a 0x4d42c14de9861a)) (q (w 0x380e1dc885e9beb 0x218a6fac13d1be9 0x386643888670b32 0x3a54fca9f10e5) (w 0x1a6c379405580aa 0x2ca457b87209c3b 0x389604a80409c47 0x3704419899d10bd)))) (q (q (q (w 0x14ec43b4dc18e26 0x38a636087729c4f 0xaec15a832900f9 0x38ac39c84769c57) (w 0x1cdc6fb4e2d805a 0x5fc34a8db49bef 0xbc29a8e2d0332 0x37044604db59bee)) (q (w 0x19bc39c8df71b6a 0x3ac2248447132e 0x21fc1d688549b6b 0x36d62968db49b83) (w 0x36d66da873101d5 0x3226fbc5351c55 0xc8c20b89fb1bea 0x221c3e9885c9c5b))) (q (q (w 0x38be43988c9105e 0x217c43686bd1a65 0x34ce40c886b10e6 0x205441a87d31061) (w 0x38bc69986e3107e 0x17d413780408fa7 0x1a546b48e070b96 0x6640bf817d0012)) (q (w 0xb423b82891bee 0x13644cb8449005e 0x112c6da83510e86 0x111c334866f090a) (w 0x120c460483181d6 0x2a041b1868f1a67 0x37d46328dab056a 0xc8c4cb89491656))))) (q (q (q (q (w 0x301c71681129b57 0xc8c70a86950a6a 0x362c3888aca9bef 0x35ca6fbc3631bee) (w 0x1a5443488530786 0x37dc15a819902fe 0x1d246d583231186 0x194c418802f132e)) (q (w 0x112426c8db506a2 0x19a43378487090a 0x37ba418c0eb088e 0x228c2c185f50a6a) (w 0x36ae38182d91bea 0x1a5429a8d691c2d 0x2b2a6fbc68f198e 0x194c6d588c30fa6))) (q (q (w 0x13646da83511bee 0xbc01689970896 0x19a433784850892 0x1d0c41880eb088e) (w 0xf470b47d381d6 0x331c34a85351b62 0x361a565ce150d1e 0x111c33788310fa6)) (q (w 0xb5a3e9cdb501d6 0x1b8c41e48318396 0x14b43e94dab90d2 0x181e01f86068fa7) (w 0x37e26d8cdf5012d 0x160c2e88a811a02 0x228e4a48b2b1146 0x38bc5658a9b1ae5)))) (q (q (q (w 0x19a445186690cde 0x1cf46da8351088e 0x2ddc26683a10e7e 0x3784075871b0746) (w 0x361a266c52d0fa6 0x13341d284450cde 0x378438d873d0e7e 0x3ae0758db50fa6)) (q (w 0x3112266cc2f001d 0x24823e9c389163e 0x17dc5898583196e 0x388420980409147) (w 0x2a066b280409243 0x221c4678da91b99 0x2b2e46a88c9105e 0x83c6c78d7b19b1))) (q (q (w 0x14fc44b4b1386aa 0x320c66cc05b188b 0x35960c8890e9907 0x39c39d81651906) (w 0x320e2fb85830c4e 0x36a654081b90081 0x36d607385f90b05 0x9c446186c70de5)) (q (w 0x10410781b904de 0x30bc6c585cb1bae 0x194c3398c83001e 0x10ac2258535086e) (w 0x36d4224802d18f6 0x356c0758351132e 0x320e075843718f6 0x1f4a6f0cb8f0081)))))) (q (q (q (q (q (w 0xe241ac853502fe 0x14d44518747001e 0x3ac63d8351132e 0x1f4e6418449005a) (w 0x31ec3e984371ab5 0x60432847d381d6 0x39c37383611147 0x18f2641c03d0076)) (q (w 0x22ec1378df7833e 0xe2456582890d8e 0x375c020820f06b2 0x3c6178d6f0b96) (w 0x14d463d87371b6a 0x39c3008d8e9597 0x37e62cc889a9b1f 0x2b2c0078c2f1ad5))) (q (q (w 0xbc3e9866f0cd2 0x1124223844b0856 0x265c29a8c7b0ca6 0xad23e9c0eb06a2) (w 0x111a05ec2bb017a 0x1f4e26c87d3090a 0x2b2e0c881bd1501 0x214c703c3b910f9)) (q (w 0x38b61c48d769c2f 0x38c643e83b91ae5 0x14b43e94e3390a6 0x30ac5168db28fa7) (w 0x36ce10a8360945b 0x60c2bf86430e5d 0x2a0271acb1306c2 0x363c71a8a3119d2)))) (q (q (q (w 0x60c1aa85829c6b 0x354a71bc6430a12 0x38dc2c1850b06aa 0x8a431787669aa7) (w 0x41437986810d06 0x38de3d989e90d36 0x1adc45089a71025 0x203258cce371632)) (q (w 0x2c6444d8841134e 0x21fc1dc88549083 0x29d471a800e9633 0x265c29a80eb06a2) (w 0x111c336819d0856 0x1f4c2968449005e 0x58c0fe884094eb 0x189c6a9874706b2))) (q (q (w 0x14b4329856b0bea 0x14b46ad88c109c2 0x14d40078c831242 0xd4421b8a75099a) (w 0x265c225853501d6 0x67424284b90856 0xbc3e984470cda 0x354a420c52d0892)) (q (w 0x14d400789210bea 0x1c6c53a8d631b6a 0x1f4c336819d1082 0x265c225844701d6) (w 0x14b4224802f0856 0xd6439d83a89083 0x24862968a351ab6 0x1bf453ac28b10a5))))) (q (q (q (q (w 0x28c40f98319107a 0x1cec0b283a9050e 0xfc2ff8d5b0c4e 0x35bc29689211b52) (w 0xb421b8d8f19fe 0x13342968449005e 0x248629689970a6a 0x83c0dc81eb04dd)) (q (w 0x36d46eb80411b52 0x3c26685cb1ab6 0xd4421b86731242 0x112c29a87d301d6) (w 0x121c242842b132e 0x2486420852d088e 0x35bc641c63d1175 0x22744d3880e9aa7))) (q (q (w 0x194c0cf8d529ab7 0x356c60288529aa7 0x7bc6448a57107a 0x1acc6a98183030a) (w 0x5a41b0857f0e5e 0xd443998b131b1e 0x1fc2238485132e 0xd8c2968449005a)) (q (w 0x3c339871b071e 0x14d442080eb1242 0x9ba589c4370fa6 0x10451a81eb03ca) (w 0x172c6da8dd71b52 0xd440078b131ac6 0x265c22585350fa6 0x3ac490852d0856)))) (q (q (q (w 0x14d426688410ce6 0x2106075852d132e 0x2a02490c669088d 0xd6c518857f1ace) (w 0x21745bd8812946b 0x35aa589c8c91122 0x210439887370a5a 0x30161b1871096f7)) (q (w 0x30141ad4a35946a 0x3ac1a88a3501ce 0x67421589970896 0x1f4c224802f0cde) (w 0x14d4490800f1b16 0x21042238b7b1182 0x38cc461442b8a5a 0x25c51ac2d90897))) (q (q (w 0x301603f81690196 0x1cf46028df51469 0x2dec215873f0e06 0x265c490853506a2) (w 0x111c2438485005a 0x14b422487d31082 0x14b429a8997099a 0x8240c140eb81d6)) (q (w 0x10ae6578a8086a3 0x112628285090ca1 0x104242c0e706c1 0xd561aa8694890f) (w 0x1f4e440897710ad 0x238417682f11035 0x3ae29980ea9083 0x19da3e9c9cd0fa5)))))))) (q (q (q (q (q (q (q (w 0x376c43448579bfe 0x24866048ca691c3 0x1b9a51acdf91165 0x1c4c46045098a12) (w 0x22244ec88ae96f7 0x30261c6835c980b 0x93a653cc2b1c55 0x2a2c54f4caf8af2)) (q (w 0x14b46db80ea9517 0x354e11f83a881d7 0xd6c1af82650431 0x173e01785ce9ab7) (w 0x372a255c4ab0081 0x363451c4d638b56 0x340e1908d029473 0x1a0c34084290ecd))) (q (q (w 0x1c8435e8b188853 0x1a341af4b198e4a 0x69c5974d678b06 0xbf418387fc965f) (w 0xdc414683488ffb 0x36a60c08bc29b1f 0x27aa6dbc62d1869 0x373a4f7c45713de)) (q (w 0x36a65e18da9038a 0x3a6e5c62b0c75 0x16844d14dcf8126 0x17e45004ddb8b46) (w 0xc143fd4df9807a 0x2c3416c47fb8606 0x4bc08381649bff 0x168c5ce8712820f)))) (q (q (q (w 0x17c447387691c6b 0x2f9e62d8be69c6f 0x316263ec23518f9 0x131c38743838706) (w 0x225c71b85a11b72 0x38de25484de98b3 0x1c4a71cc5ab09bd 0x239c3b4859f06fe)) (q (w 0x1c6a2cfc5e10bc6 0x29446a745e196ee 0xa6c5bc4ce399c6 0xf541eb80409a9f) (w 0x2f9e1dd8be69c77 0xc271ec5771ba5 0x12a434a4cb39966 0x12a46174cb39966))) (q (q (w 0x219c4f3883a9c7f 0x390e297800e9c83 0x3916433828d1075 0x391e1b282f90809) (w 0x7ca102c2050979 0x1f2724c31f032a 0x272c2c14e4b8012 0x3936132835a9397)) (q (w 0x393e0cc817f1965 0x4460878111056d 0x1c822cec59d0e1d 0x22ec728c6bd1abe) (w 0x395610a81829ca7 0x3922343c2e70d0d 0x148c37b803104e2 0x32c24680750a1a))))) (q (q (q (q (w 0x395e18f81630036 0x1bf412a81771869 0x157472b41778e46 0x14cc29a8cfa986b) (w 0xa43f085a699f7 0x6e60dc8d2a8b4f 0x148c0f3892f0835 0x1c8c2468c350756)) (q (w 0x14fc2a68437089a 0x32c064805b0102 0x58c2ae801b112e 0x1f8618f86530a5a) (w 0x33414b805f0099 0xe241ad854d16f2 0x38440448a2b1892 0x1af439183ab10a6))) (q (q (w 0xc7c2f8889719f6 0x1f8429688bb1012 0x1d1c45d86bd0ca6 0x1bda026c6730ce2) (w 0x16bc12586270a1a 0x17bc2e8807f18b2 0x13c296883d175a 0x6c0b180cb0192)) (q (w 0x1af4329832b0aba 0x1f6c273405f9182 0x92c2d086f70ed2 0x225c62c83831342) (w 0x20242968bad0bde 0x194c026883d00be 0x22ec35e860d08da 0x19cc33887471182)))) (q (q (q (w 0x394c45d86bd0e42 0xeac619404d9186 0x139e03a88f280bf 0x38da2f7c71b1b32) (w 0x129423547e18a46 0xbe441f4c358942 0x17746654c5990fe 0x30de1068c3699f7)) (q (w 0x27b20bbc28b02ed 0x25421dbc2ed076e 0x1f846ab49ed9536 0x1c82075c5ad01d6) (w 0x24240708d670ba2 0x27c443480eb11e6 0x3ae2d688bb0d7a 0x3ae075874110f9))) (q (q (w 0x25fc1d582d710a5 0x214c186887d17d6 0x21f447e897f033e 0x5dc0bd47e18e82) (w 0x23f45f584ef025a 0x1f8441e87211382 0x194c0758d6f117a 0x394c45d86bd03aa)) (q (w 0x1363398671009a 0x239a075c11d02a9 0x5de36086eb16b6 0x3a026c04d1185) (w 0x35646df44ef80de 0x1f8645a800e8dd7 0x5445fb497f87d6 0x21f462388689383)))))) (q (q (q (q (q (w 0x214c4e0880896b7 0x23324e0c87d115e 0x1a645a64bf7946a 0x2d361b58c470692) (w 0x272a695c2e105b5 0x216a6b3c02d09ba 0x106a708c8711362 0x4dc3974e378506)) (q (w 0x35262548d489caf 0xaf26dec31f1b79 0x32272cc31f0322 0x17ca72dc1330276) (w 0x397e2a58e5d97f6 0x21a4730c36b10f9 0x33161498cc49cc7 0x1cba732c4af14cd))) (q (q (w 0x12bc3f44d819b02 0x19fe314867e9ccf 0x1b9252ec6d914b9 0x25a734c03d0076) (w 0x6546f44e6b861e 0x2bae57587ae9cdb 0x1fa648585770fd1 0x20f4737c2f910f9)) (q (w 0x1aa4105800e9ce3 0x1cba739c90b0aee 0x2acc06b4e7587e2 0x39de1f7872e9567) (w 0x21a441e8d6f1569 0x39b61d08e6c9cf3 0x203645981511019 0x299a73dc5030969)))) (q (q (q (w 0x82a533c5771a92 0x82e48585770d52 0x21a26a4c62b0ead 0x37b44314e7d8526) (w 0x39fe0be800e9bdb 0x2eda2d7c5af00fd 0x2ede03c83290ab2 0x3a066af8a8510a5)) (q (w 0x22f4741cc8b115d 0x27c64f8887c9d0b 0x36843fb4e8790d2 0x3a2e35e88c29d13) (w 0x382a746c4dd0d61 0x9a40e94e0b807a 0x27b64f688c29d1f 0xad2375c6eb1181))) (q (q (w 0x1b8c4614e918482 0x1c1e383848c9d27 0x1c2274ac91d056d 0x42403e4e97865e) (w 0x39fc0894e9980a2 0x305629a8533182a 0x93274dc23f0061 0x3a2c4df4e9d85ee)) (q (w 0x22bc74fc8bb1186 0x3a8439c86ea9d43 0xa4c17589b29d47 0x3a8c39b89ec9367) (w 0x27b675187431176 0x3a8e70a8c070d29 0x3a961b2828d0ec1 0x314a74ec3b31d39))))) (q (q (q (q (w 0x146c37b4c538abe 0x169e26285a69d4f 0x3aa632b86591039 0x3052755c73113d9) (w 0x370c42a4ead8622 0x3abe6b786fc9b87 0x1cf47298eab1185 0x11c10349ed93da)) (q (w 0x3ac635f88e69d57 0x2f5e3608bd70c79 0x6b636081ad0c79 0x14f2759c1490c2d) (w 0x2bc275ac0690b36 0x184437c4af18762 0x89e113822f1352 0x37aa5aacb55087d))) (q (q (w 0x268c58087510bbe 0x325e1958c969bd7 0x268c47381ad0ea1 0x90c6114eb78ed2) (w 0x30860978c209847 0x262a65ec03f1979 0xce45454eb98616 0x2d3e17e8b4e9517)) (q (w 0x39226c2c28d1b09 0x1b6c4bf4e498506 0x2f1e17c8bc692ff 0x28b24e7c587139d) (w 0x18b40d64a2d805e 0x1614e8004835b 0x33aa66bc1a919ad 0x19844db4ceb842a)))) (q (q (q (w 0x39609b80e49d77 0x35a26cdc03b1b35 0x30fc67b4d699b6a 0x2f261488bc8987f) (w 0x27ba1cec39d19a5 0x2d84613465b8cb6 0x309e38e8d8693df 0x6325c0c62d1701)) (q (w 0x18415282a905ea 0x268c3b587510f42 0x33de4f688be99a7 0x3af644b8b03115d) (w 0x3afe0208a051021 0x2302760c4d70a4d 0x3af44604ec38e62 0x3b1e4f288d49d8b))) (q (q (w 0x3b2643e87611011 0xb72765c99f111d 0x16644a34ecd8632 0x3b464e988529d9f) (w 0xfbc6894ed39012 0xc6c63a890e9a27 0x7dc12e81d29dab 0x1d445b4425d83f6)) (q (w 0x23470f4ed78116 0xeac35988b49c3f 0xb7a76cc7250e42 0x3a32650c2d91942) (w 0x267443e45cf8b9e 0x3a3645788970b32 0x1b6476dc92d121d 0x12c434b4edd895e))))))) (q (q (q (q (q (q (w 0x25fe36d821312fe 0x158474bc66f1d2d 0x3b866d9890e9dbf 0x3a45df4ee381ce) (w 0x3b8c020897f92fe 0x3b9e76e8ee5923e 0x3a3641e8e8d1181 0x3a32774c2750de5)) (q (w 0x100c37b4eeb8e62 0x185a201c6190e4e 0xeac76a414d829a 0x332e665872710a6) (w 0x338c71fce3f121d 0x1c9c34c88bd0756 0x196413e86f31916 0x357c7458ccb104a))) (q (q (w 0x230c45d887d115e 0x3bac74686ff19ee 0x3a3607083609997 0x372a76ac597156d) (w 0x21476a4dcb88b2 0x1bda76ac9a1134e 0x1022775c5191822 0x862776c3b504ea)) (q (w 0x3b8c0204eef849e 0x1c6a779cbdd1de3 0x10241b1861312f6 0xd72309c585080a) (w 0x3744727497b8af6 0xd7c07088f31c56 0x241ca8c331ada 0x26f44604ef5842a)))) (q (q (q (w 0x3bd43a44ef7915e 0x1bfc67b8ccb121e 0x332e37f8cf71dce 0x22bc46186c7137d) (w 0x1c5277acccb137f 0x1cc46b54ef98b32 0x3732665cef51996 0x209445e8dcd8cb2)) (q (w 0x230a77ac8bb10fa 0x3b9c7504b15962a 0x1ce44df86ff19ee 0x29a463e49bf9996) (w 0x25ee4bd8dd294d3 0x672665c2430751 0x8fc0ce4ee78482 0x1c6c26f89069df7))) (q (q (w 0xb8c17488149dfb 0x328e1f28ca2902b 0x22cc406888d0c31 0x209c332888a901b) (w 0xc6c5c146659d52 0x7160e2800e911b 0x22023f7c7ef0d49 0xd943b0480d901a)) (q (w 0x225443d88071076 0x2b14701476190ce 0x134c2934b838592 0x266a293c4930922) (w 0x1f2421f499b8516 0x266c41e4e038052 0xd7a4cdc8531012 0x6fc0fc4e4d9c9a))))) (q (q (q (q (w 0xb401586b09d53 0x3c066c58ef49dff 0x37e4595802d0751 0x36c400789270302) (w 0xd6c04a8d630a66 0x32841b0824f0a6a 0x36c6073803b07ce 0xf46c480f30c4d)) (q (w 0x33ac1af40f38266 0x362467f89271e07 0x3c1629980e70a6a 0x26fc39e8ee314ce) (w 0x299e01e803b0dd2 0xd8c1ad83ab0e45 0x299c46186c70906 0x26fc39e80e71182))) (q (q (w 0x369c18e8bf494cf 0x19d46294da79bde 0x2cac18881bb182a 0x3842c084cd1996) (w 0x3c4df8db3144e 0x1c8c46146758a6a 0x1a5c783c6b318a7 0x19d41d58d27095e)) (q (w 0x14cc29a800f042a 0x120a33ac9bf0e7a 0xc4104835906c6 0x3846d38dd70a3e) (w 0x14cc23485350b06 0x328463382d688d3 0x147e1b0820f0302 0x147c2c0857908d1)))) (q (q (q (w 0xeac6b944698a6a 0x14cc29a800f08d2 0x299c33a85cb1186 0x11a64df873d1182) (w 0x133433ac6990e21 0x36cc513858106c6 0x3932633c5350a66 0xfec34b8ceb0b02)) (q (w 0x3c10a8c671782 0x319e46085330a6a 0x214c6338e311185 0x299c4df873d08d2) (w 0x204a234c9bf0e86 0x1cf44df4a6785ca 0x38c64f288ba98cf 0x27b423485d11186))) (q (q (w 0x14d4107890c88d3 0x217453388449e13 0x7d40708d5294cf 0x99c48b836106b2) (w 0x329a785c03b007e 0x3846654ca78482 0x3a463e8e2a9e1b 0x3c3e1ad835901c2)) (q (w 0xd4c61184d10b05 0x21bc4124f119856 0x21be44488bb10a6 0x65e0cb8e8d1aa5) (w 0x189a61acc350915 0x36a47804d538a42 0x24c28f80e11996 0xb646d881cf1462)))))) (q (q (q (q (q (w 0x223418e873d05ae 0x32bc313451f8ab6 0x41c0e78a310752 0x25c65082df01c2) (w 0x1042fa85210a6a 0x223428f873d1b62 0x3a46d343a98ab6 0xfc109853306c2)) (q (w 0x2234780451f8076 0x1cf428f89bf0ab6 0xea64df84690752 0x32864df855b1d2d) (w 0x289c10a81970305 0x35cc6d3c535121a 0x32840e888c31c0e 0x11a44df873d10a6))) (q (q (w 0x3c346174ca18752 0x14cc0078a271b66 0x3b8c02084af0a6a 0x30d26d4c9bf0e7a) (w 0x18942c18df913fe 0x14d404c81410c46 0x156c01e85f901ce 0x117c2558dd68c47)) (q (w 0x1c3c46a4c358a42 0x189c2c28e331baf 0x189a68ecd8b1a3a 0xd6408382091ac6) (w 0x30d40078d1d06b6 0x1042fa85210a6a 0x156c6d485cb0c46 0x11a4650873d0752)))) (q (q (q (w 0x369c22545cb937e 0x1cf42e5866f03a2 0x7461d48469137e 0xcbc5ba862513f5) (w 0x172e2ad866f0036 0x3c0cb8a8f1169 0x84c1ac85350a66 0x172c4618e071ae6)) (q (w 0x11a44df8c6710a6 0x74401d803f0752 0x381c172883c832f 0xea40e8c8531012) (w 0x24b20cbc8c3032e 0xeac257890f1e0e 0x35d41f383e50082 0x172a1d4c1970756))) (q (q (w 0xcbc72d83fb007e 0x24522e5c55b0036 0x210c41688150516 0x188e463888510b6) (w 0x65c1d581d114cd 0x1ab438741d18752 0x3c142c28d63041a 0x1ab61fd803d0dd2)) (q (w 0x2bda374c6991b19 0x1ba43918b1b11da 0x1cf431188c30d5a 0xea40e885cb0756) (w 0x35d44df8469032e 0x24f20cbc1970756 0x65c4df84690ab6 0x12943558e3883a3))))) (q (q (q (q (w 0x1046f7851f0882 0x24c0558b870bea 0x148c6328c410572 0x3c3c61583910b56) (w 0x1c2439e82d705b2 0x26fc234855b0622 0x24cc05586268753 0xd7c15b817d0af2)) (q (w 0x133410a8f11056a 0x12bc29a8c15121e 0x26fc2fa83110a66 0xeac69385211aea) (w 0x156c39e8db10752 0x7440cb89bf08d2 0x11a631486808753 0x112c46086751c7d))) (q (q (w 0x3c3c1b183951856 0x7461d481d1032e 0x358c29a89271b69 0x36346e88cb307f6) (w 0xfec1328696899b 0x16ac2548db51782 0xac61b8ca68a3f 0x133428f8c2b0d62)) (q (w 0x74422589bf0e7a 0xd620cbc1970752 0x1d0c0cb41d184b6 0x328a0cbc9ed137e) (w 0x133602083a98636 0x147e337832f1579 0x65e0cb8737137d 0x172e32585070c99)))) (q (q (q (w 0x1922311ccaf1215 0x3a356c50309fe 0x1922374c4671256 0x1ba240ac64d122e) (w 0x151a493c5350a66 0x65a495c8c31abe 0xc6c5114927924e 0x1c6c1aa858293db)) (q (w 0xd5667186a70952 0x2af64618d5f1da5 0x20ec4288c4b100d 0x17744e94af79172) (w 0x21ec44388491006 0x230c67d8852970f 0x147c5c38af7186b 0x1b9c01d82611596))) (q (q (w 0x3c0de864b0d66 0x19ac29a83550a66 0x147e0cb89ed124e 0x16dc479820d12f5) (w 0x249e2da89071216 0x230a28fc6230a3d 0x12124bdc8bd0d6e 0x12163288e210302)) (q (w 0x160477e8c331dcd 0x1b9c4928f090826 0x119c223800f090a 0x14d428f85290a66) (w 0x121a565c19706aa 0x121e32581c70302 0xd641cb8c330339 0x121c3738f090826)))))))))) (q (q (q (q (q (w 0x2b2c3348533001e 0x147c0cb853506aa 0x51c71043558c46 0x22d228fc467072f) (w 0x137c74d4147828e 0x104c070858106b2 0x121437389251e12 0x111e0cb800f088e)) (q (w 0x1934324826b0dcd 0xd561aa874884d7 0x230a311cee31bc1 0x14cc3f04acb9d0a) (w 0x1f8656585350daa 0x20f21aac19706aa 0x249c2e74a7594ea 0x25da493cacb14b6))) (q (q (w 0x2bde429887d1abe 0x65c77181471219 0x119c2234b878a6a 0x1aac29985350a52) (w 0x14a61aa873f170e 0x11ec0ce832d03f1 0x16041c4838d0716 0x104c133892506b2)) (q (w 0x121c32386e704c2 0x1aac294866904d6 0x65c2998b87001e 0x1f841aa873f0a6a) (w 0x173c311438b832e 0xe2c0cb83550e7e 0x65c1c589271596 0xe2e04c891a86ab)))) (q (q (q (w 0x85438d890306bd 0x2172105cccf0416 0x2bdc44388451832 0x67c0c0835f072a) (w 0xd544878d270756 0x104e13686e6871b 0x25541eb80e70719 0x243c10584130c96)) (q (w 0x299a1c6c355032e 0x1fc38080c31d0a 0x6041af8399072a 0x1944073813b0266) (w 0x19a401084671c42 0x82c209838d0cd6 0x14d4487800d1a4e 0x1fe1aa83ab032e))) (q (q (w 0x20544aa89290c95 0xe3653a82c68417 0x65c10583d70e91 0x32ca03fc35500fe) (w 0x60c11f819d1e22 0x39c1af8ceb0c86 0x241aa82150a3e 0x19a4335890f001a)) (q (w 0x1fe565819700fe 0x241c0cec20906bd 0x271a1aac5b51216 0x160a23dc50309fe) (w 0x1b54496435586aa 0x65c565851f895e 0x22ba03fc07f121e 0x20ea294c87d186a))))) (q (q (q (q (w 0x173e43d88511832 0x2804311c02d14c5 0x3b8c0a347e194ca 0x82c0738f02828f) (w 0x202242ec215028e 0xb9641e885305ca 0x157c07985af0185 0x65c374802105ca)) (q (w 0x3ce099813b0756 0x1acc2d7c3ab18a5 0x65c487814710ba 0x3c441c88e4e8dd3) (w 0x33ac32180f30306 0x3400480e706be 0x19ac0a38d27042a 0x1fc48786e90cd2))) (q (q (w 0x19a42338397032e 0x243c004800d0dd2 0x7b478540f3832e 0x1b9c1308a8f0826) (w 0x314a0a3c1bd1976 0x121c0f6c3ab12f6 0x3bec215803b0dce 0x27fc24a4147828e)) (q (w 0x16ac291842b1ad2 0x30ac1c982ad184a 0x1c24004873d028e 0x3cc13584670ab6) (w 0x65c03f890f001a 0x9862098358828f 0x9ae0be817f0c96 0x1b9c1af81810c95)))) (q (w 0x9ac215803b01ce 0x243c0798197028e 0x111c28686f0828f 0x19446b186b30826) (w 0x194c004817d047e 0x1cf407986ab1b16 0x51c334846700fe 0x9ae487800d032e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,69822948220969),(3,224854557343762),(20,224855228514332),(28,222656339492894),(38,1144050660432199899),(42,106663500800151),(47,1139513522210029631),(49,265743167897444377),(50,1144037462735388731),(63,76775977033006036970799291),(83,29017208394613598349262876),(94,977384485380456601),(103,83419239239165634297397269),(113,873801142920011931),(114,8080547703229284343963),(117,10625756950164750401559),(121,628948804260213824486398083259),(131,105563922063512),(134,995415377235370130),(136,101167217778845),(137,7822248249101095469202),(139,121508182917277),(144,8523096095),(145,1270064574820999191),(147,85232664893609171287769109),(163,5152348603592977285481601217069243),(166,436900847075696665),(186,563016478237351991),(187,118478825990367013384192078),(189,7181492274),(197,131407411994782),(203,136904634491092),(205,103915929772194),(206,846779545894019226),(209,495453140527947811),(214,57181517242403),(219,5963285945831437142467741565132808),(220,58337459986447837324140680),(226,873798944769237138),(232,855787295844212911),(235,213310087823369),(237,8523702334),(244,9150657044278268182713),(246,17047568575),(258,449222240309811765080014312444696746885159),(259,737844302162181460226912567322),(261,1044962120968954014),(274,1342132618984276011),(275,31435650406208360681938981),(277,60480119504941),(283,1053946229137195179),(286,105565801291950),(293,8523227183),(294,4686035980413936533557),(295,104466155413658),(297,418867204697006109),(302,574473698252265855907775398024),(303,105565935509676),(304,76775608143151760879870122),(309,42208039735873962184311514373887058085),(315,31434469665963907026853896),(319,22971951976621062603735068),(336,468421095658692678),(361,6752323574330410852500),(366,7010591510958125162646),(370,100067638968382),(408,616564265231515256430517354648),(424,842268249215500451),(426,76472749431393403960320154),(438,817072465930968525416092418074),(439,1058472919313989790),(443,292763116193030185),(449,68725181423645),(450,22971952030670855738851356),(453,37222887052336060889489435367969063058),(454,6715425524851822485542),(462,106115020071065),(466,923343489412317364),(468,1121499123834806441),(475,299612622224906452038752550943),(487,4095641090313740042270),(506,1144019871287689398),(507,15906717853),(513,38387453524888386267643969),(532,2231332483792255828720729324863516),(533,8523323606392395554974),(534,13624737989),(541,1866192156918382974767007470419986),(548,127008559980710),(549,1144042963649167542),(551,8523333679),(564,495455339820146730),(568,8523309103),(570,3837283095438514528281),(571,1135019818925662394),(573,1040445327000658083),(577,15704498236),(578,39549218653499694947247361649548746898),(579,589329584920760822978772951203),(597,986399931912011934),(606,817073675336435017756311044138),(614,9187406393047214530718),(620,121510263562434),(626,59380608000079),(627,9335119983613484146837),(628,3763473600595984924690),(631,873797844385079445),(633,909391),(635,15034097867),(636,8560325196876273451144),(644,1144045712696926382),(647,2535541389237231457416395994005534),(649,1071984270166581417),(651,69825498619981),(655,8671010166567828152483),(658,14315105791298295660616),(659,70125962651884296712274056),(660,1144037463540809838),(667,14631469219),(691,74961665934849711573115017),(708,8781695141206379913362),(718,68726725288013),(719,314474552489445781036144640044),(722,29017651170518961221894172),(723,37480242601799904649379868),(724,128658296528990),(727,17047216238),(734,123709890928812),(735,139103322218668),(738,139103053717676),(739,1135030266232520916),(741,127558852665510),(742,76170997614364108692889770),(743,67706930267897632922255398),(752,1139540462862434485),(757,8523571279),(759,76473229051235223052034201),(769,139653010940122),(771,139653010940079),(777,626430908917529042204548857904),(782,8634112177562647789606),(785,1135019818925662388),(793,13624737991),(813,4464607518426470539319),(815,3800470672084522426409),(818,126457260343401),(826,15905824828),(829,12886278193),(830,90069069184355891866329122),(831,59380809392202),(835,544969643463712790),(853,16913375466),(854,127558852665547),(867,128658296529007),(868,1751970081485447198),(871,1139539913106489500),(872,38085258972482823352860702),(880,571992890495352857),(881,92367500042293),(885,1135030265628328122),(899,616564567167862796102271443080),(916,864783494814728296),(935,3800475159739217780754),(936,213859441066002),(937,216058464321554),(938,1008926177526521949),(939,218257487577106),(940,220456510832658),(941,222655534088210),(942,220457182003228),(943,224855362748446),(944,554661217752677431302473646130),(946,3252489),(947,27203708975719462916685852),(948,216059135492124),(949,217708402933788),(950,220457316237342),(951,222656205258780),(952,14905446649199556313122),(953,213860246470686),(954,130857454583910),(955,217708537167902),(956,3186987),(957,3187007),(958,869297544769216676),(960,3219733),(961,3252501),(963,1541641414099589639752234892959762),(965,23576045938027306682605586),(966,3350807),(967,3186971),(968,3219739),(975,3219749),(976,3252517),(979,3252519),(981,292768064666533935),(982,3219787),(985,8389484604),(988,37479504587904174864564252),(990,12886352043),(992,68010268698602297154412704),(994,1315105519970877477),(997,3187015),(998,3252551),(1000,181974275031068),(1001,1053947878135816286),(1007,869295345141883030),(1008,343043510318992142752291895689264261136538),(1009,3187039),(1010,3578961117264002490393),(1011,38084705520614419095470110),(1012,1139541563380834523),(1013,292766965087789097),(1015,4575283480918569091100),(1016,1121523314298650777),(1017,7822248249101296885912),(1018,1121523315104096440),(1019,828761848514101396),(1020,959367887847751827),(1021,756688308402659385),(1022,810731503931039785),(1023,864791194214801465),(1030,70730425489626317391216734),(1032,855784546259722390),(1034,1044962120969011358),(1035,819747501359702073),(1040,130857386434599),(1045,495454789862793289),(1048,1040435979876753583),(1052,981883681323606068),(1056,864791195288543289),(1067,77078171634958890018848943),(1079,1035937877673181282),(1094,1121515067961434281),(1105,1071983718196142243),(1114,1071985916682657955),(1122,69827377717307),(1128,12027736546106405306390),(1131,112161730027669),(1132,16644882537),(1133,864790092622274615),(1134,864791196093849657),(1135,1035944470648791124),(1136,105565599031351),(1137,828761848581218452),(1138,959367887847760020),(1139,215509513912350),(1140,2877989338365145890834),(1141,3800380596242677555223),(1142,68726725025845),(1143,69826370822199),(1144,869299194237984922),(1145,139104127639708),(1146,158883859677202),(1147,1541626556098776884667132072394770),(1148,1062978719374139562),(1149,8560226109437932273733),(1150,58830852251686),(1151,2878034374362090684444),(1152,140203773485214),(1154,1071985916615409820),(1155,139101912670395),(1156,1139541013624758459),(1157,139103053766828),(1158,14698168466),(1159,1794210),(1160,140202699612334),(1161,23576857711881583510011934),(1162,3800308533151081578537),(1163,131405465313438),(1164,869298094726176922),(1166,9999974485),(1167,140201558532283),(1168,6863004037123065208978),(1169,1053968771675185248),(1170,986392784549568666),(1173,17047486534),(1174,1071985917487964323),(1175,112163139592373),(1176,562982392772861988),(1177,1121496924677259414),(1178,6912958543),(1179,179775386009630),(1180,57181517660239),(1181,68725987041340),(1182,1121515067961417897),(1183,824258248953872534),(1184,869299193969549462),(1185,69825498669118),(1186,1148524020402397338),(1187,68725651284027),(1188,1121500773102297238),(1189,1139515171880214682),(1190,2576106208444534757723646439161880),(1191,8523472958),(1192,8523669566),(1193,69825498570784),(1194,113262516822174),(1195,8523620414),(1196,1148521271623344282),(1197,1071984270166646953),(1198,869297544769233046),(1199,1148524020133961878),(1200,69825901346895),(1201,986392784549527699),(1202,1121523865061089461),(1203,53332488708122),(1204,53332622778400),(1205,562984042241630234),(1206,495453140528414793),(1207,544996034964373577),(1208,66527634972745),(1209,23576414949485369715179550),(1210,3837251565841264443417),(1211,69825297129527),(1212,69825498456119),(1213,17047568495),(1214,130857454854183),(1215,1148547112294113455),(1216,69825498406967),(1217,436900847008833565),(1218,53332488708128),(1219,1148549312122568862),(1220,8781695141206379839646),(1221,1139516820946329748),(1222,68010047216050380687458440),(1223,2693476858882863341588),(1224,13423149161),(1225,869299193969451174),(1226,70126220762173494508462216),(1227,14228742341),(1228,32342123319906909152313362),(1229,6715425574334476492865),(1230,68725651284021),(1231,6912983113),(1232,50583239565337),(1233,213310356422684),(1234,544971292999589924),(1235,46733808017433),(1236,292764765124861984),(1237,4698071065),(1238,1630230),(1239,30830043577578349324943378),(1240,6577152055),(1241,35738087776281),(1242,572015983528304678),(1243,486445940870815792),(1244,495455339618771017),(1245,1121499673590669476),(1246,68725986992148),(1247,1121522766086627540),(1248,8265006136216093392916),(1249,436900845800923161),(1250,1044962120432017571),(1251,1071983718196240547),(1252,1121496923871953046),(1253,67103500542403732950991004),(1254,8523702366),(1255,53332421550160),(1256,495455339618508841),(1257,6308683801),(1258,436900847075991577),(1259,31435871632024308505976840),(1260,53332622934089),(1261,4058752127208773836841),(1262,3136198723250170396697),(1263,7969930299079226622021),(1264,58830852251718),(1265,65289853400927223680278664),(1266,8523669598),(1267,68725651234869),(1268,8389484636),(1269,6912811030),(1270,1121523313560445097),(1271,213313645150267),(1272,105561639993403),(1273,855787295843999891),(1274,58337681405927365620793497),(1275,1342130966160039973),(1276,486445939729899561),(1277,65288783480752204265234568),(1278,270248416993779748),(1281,8634112164373742952502),(1282,140201558532279),(1283,1148531167630713006),(1284,2398342472750273544230),(1285,292766415130648614),(1286,855785096552374425),(1287,869295895434485913),(1288,69520318934226298531676192),(1289,6308896847),(1290,6510207008),(1291,8523333663),(1292,8523276319),(1293,68725987065885),(1294,1040435979809480854),(1295,864791192536858683),(1296,864791192536989755),(1297,1040435979876753577),(1298,279255616248537126),(1299,1058450378654703779),(1300,69826371133531),(1301,495453140528062499),(1302,855786745685713044),(1303,68726725288027),(1304,855787295844130979),(1305,60755311598650549368701076),(1306,8634085149369223168093),(1307,116560313409685),(1308,1062978717293699247),(1309,252231819058356271),(1310,8523571270),(1311,113263322398919),(1312,6644547651),(1313,69825498431519),(1314,69825498374175),(1315,499930348655099951),(1316,68725651185693),(1317,136903694680169),(1318,1067481766225600674),(1319,9335110970919355900075),(1320,1139539911093215405),(1321,122608164495519),(1322,981901275522916436),(1323,65289410679062857581273236),(1324,9408897943914786971846),(1325,1062978720179642575),(1326,1148547663123931343),(1327,65289632134584929007206536),(1328,65289410679062857581273238),(1330,76170591772478738653487284),(1332,1053941830285353125),(1333,71939646596718675664232473),(1334,106115154305177),(1335,9150657044279408787622),(1336,98964435861563),(1337,65289853400927223680278678),(1338,12215287859),(1339,15704498285),(1340,819747501359243321),(1341,16643858473),(1342,65289853509026811628535944),(1343,1004407182790664358),(1344,7600900822769125843102),(1345,623989485254098779723943952425),(1346,69825297080375),(1347,864793395251372126),(1348,1053944579600932958),(1349,1144019870682701883),(1350,1071983718196175011),(1352,4464440855001540362265),(1353,959372835851509917),(1354,5704810525),(1355,3579033167161190498332),(1356,139653010899039),(1357,105565599555647),(1358,864790095776915513),(1359,9371810782839703584831),(1360,232760233326073101004384354322),(1361,680074331736408072),(1362,1071983718196240559),(1363,15034171487),(1364,1008926177526276180),(1365,240188780772613881245879959575),(1366,22971951954095916701679640),(1367,53332622811168),(1368,1270046982970499095),(1369,27203266064685767975985170),(1370,6577152053),(1371,2804229396314603143186),(1372,4685738737890257944601),(1373,104465954168855),(1374,139653010604184),(1375,572014332649791529),(1376,70125556787483129102762137),(1377,1044962120566325414),(1378,571989592027619350),(1379,292768064599400489),(1380,14630772831),(1381,17047568608),(1382,436884902009708569),(1383,2679109),(1384,4058752123908561313833),(1385,270246767524782099),(1386,544971293200973865),(1387,9187518980837935972488),(1388,436900847008981065),(1389,7181197362),(1390,436899197338689561),(1391,562985691710423085),(1392,544967994061987881),(1393,1769967986112372780),(1394,97314161885264),(1395,252231819058339862),(1396,31434764786843090300485657),(1397,1346600480524247074),(1398,3136239257296285614109),(1399,1765463286167887918),(1400,3578961117264740810783),(1401,3578961116714783645727),(1402,15704514671),(1404,46733808017427),(1405,69825498677327),(1406,5354813658024708789466690318786584),(1407,50583239565331),(1408,1967604204936899590316472741904412),(1409,563003285439995957),(1410,92367097372725),(1411,4631060530),(1412,1765463285496799278),(1413,562999986905235482),(1414,113262651236535),(1415,27203266064684668397215762),(1416,102266125508775),(1417,9371981927322125271166),(1418,17046446102),(1419,181974409265182),(1420,1035933479626334302),(1421,1035926878865449012),(1422,16980582464),(1423,869297544567750809),(1424,8523669583),(1425,1040437629546848425),(1426,1040463),(1427,14295777442),(1428,69825297129531),(1429,1121500773102297254),(1430,6308454419),(1431,31435871623017108714364936),(1432,6308405267),(1433,1765480880367058974),(1434,1765480879226208286),(1435,1148521271623344298),(1436,2804103279580172009500),(1437,283757564930498568),(1438,23576414872910430543773720),(1439,563003285842649141),(1440,75262532177552482250195093),(1441,436900847075663893),(1442,38388006895683750760767516),(1443,12027736557651680100423),(1444,562984042241605677),(1445,571992890763812905),(1446,71939756799770771094724658),(1447,544964694721716244),(1448,37782916792067182656290881),(1449,109957673107548),(1450,97927050140908871645438018),(1451,563010433540530217),(1452,139653010858079),(1453,105565599539308),(1454,436884902143926297),(1455,8389140525),(1456,8389091373),(1457,563007133395034153),(1458,68725651234845),(1459,68725986779165),(1460,213313645191227),(1461,8781708618463646974000),(1462,117570913942362951726284822),(1463,4611978783192714027033),(1464,544996033420599337),(1465,8744810636617775857818),(1466,70126184012814281074090120),(1467,139101912670389),(1468,3800349060048760324114),(1469,16912187452),(1470,959370087072440473),(1471,1121513417821560985),(1472,119989688071918282883874857),(1473,58035302102285563032125462),(1474,9187550532426089906342),(1476,572016533284118576),(1477,31435871591491361634066468),(1478,3837215532096443170852),(1479,1062978720179380399),(1480,571987942693027887),(1481,1148547113099509926),(1482,53332488708169),(1483,8523620431),(1484,33249297399069380650213439),(1485,50583239630877),(1486,5704753181),(1487,382841706615603229),(1488,5704917069),(1489,292768064398032925),(1490,4464494904794943995929),(1491,869299194237984938),(1492,6308683807),(1493,68726725189709),(1494,8389042221),(1495,495455339618771023),(1496,571987942693027871),(1497,1071983718800384166),(1498,1121523315305283753),(1499,75263491403740715653734536),(1500,35737819324447),(1501,1040437629076971670),(1502,562999986905161781),(1503,1148547110146531482),(1504,9372022455321329320094),(1505,8707921675158453280930),(1506,4058752127208774164559),(1507,4464548950739855515677),(1508,382835107129638931),(1509,292768064398008357),(1510,2398355983549021437997),(1511,68725584338964),(1512,68725584339004),(1513,1139513522209980564),(1514,218257487749171),(1515,31435871780648044347195439),(1516,270246767524896803),(1517,8486331036854419472534),(1518,1148547112294277310),(1519,218259971137554),(1520,68725986992196),(1521,6510305302),(1522,8523571262),(1523,314474552046647362073450242092),(1524,8523571222),(1525,69826169856062),(1526,7121303500596230414482),(1527,6510305350),(1528,56631359135817),(1529,8523702363),(1530,10403119255),(1531,9298212978621948969053),(1532,1040437629345521833),(1533,647190),(1534,71334925383000922126885060),(1535,69825498677328),(1536,69826370871327),(1537,9187325324954648723604),(1538,123158724853852),(1539,102266259726501),(1540,7527140881267734954138),(1541,8523726939),(1542,130305551278274),(1543,6308798531),(1544,2878034384807786692636),(1545,954864288220348568),(1546,8080628768573138313368),(1547,436900846606229533),(1548,292768064330965030),(1549,8043739782374401204373),(1550,1040442028197167250),(1551,623979815102181679475158564902),(1552,119857573224594),(1553,15906611389),(1554,136901614280841),(1555,1008908583193346175),(1556,12027849149292906872898),(1557,112162871140533),(1558,918837140670292132),(1559,1062978718233223331),(1560,954870333856481429),(1561,1139515171880214698),(1564,2398355985748245864473),(1565,7822284278442500808763),(1566,76472675157977213887299640),(1567,27223746353212977211244390040472902512457197994018),(1568,7822248249101095469207),(1569,67706930204801056234733600),(1570,14227636244),(1571,68726725025851),(1572,8523276335),(1574,5152207464826607339253062608076954),(1575,8781708593723964358747),(1576,563010433540694061),(1577,17046552638),(1578,50583239761993),(1579,68725181620297),(1580,8486367063999016386617),(1581,68725181521949),(1582,8523595807),(1583,846777897163497635),(1584,68009936495060139323367560),(1585,572010485097439287),(1586,94569275646117),(1588,6641602579141110317219),(1589,59929893904416),(1590,490928097269751840),(1591,123153691803733),(1592,8117540287063394943124),(1593,7859218298442515480729),(1594,855785096552456355),(1595,959370086870974617),(1596,1071986469458370723),(1597,1139540462862295221),(1598,11476992165),(1599,3837197517698202148902),(1600,68726724976693),(1601,1035888394414866470),(1602,959366237774971033),(1603,562985691509088297),(1604,1148520721666203814),(1605,8523702369),(1606,572025878663094352),(1607,563003285842698299),(1608,103366442524693),(1609,571989592027619366),(1610,1148524020133961894),(1611,70125113998057619821199513),(1612,8560329686730864517286),(1613,130855440719981),(1614,70125667485961969869537416),(1615,574473699432992604957456220296),(1618,7084410014100092207255),(1620,1071984270166646959),(1621,70126220762172394527023240),(1622,869299193969500329),(1624,16040845503),(1626,68726725238869),(1627,1148544913472209071),(1628,107212988154007),(1629,1121527164602491046),(1630,932356736383549611),(1631,119860459299015),(1632,8523669601),(1633,860289794953273506),(1634,36573806423938775883669559),(1635,8707921659766498492578),(1636,436899747497254937),(1637,9298226471827102138524),(1638,1148539963388158127),(1640,1139541563380416668),(1641,14124589081772341120642111133490364444),(1642,9298154414233064259749),(1643,31132533394994226776055830),(1644,14228299844),(1645,1067456477927940244),(1646,292766964684890131),(1647,7859141737248313286809),(1648,1144052858447953982),(1650,8154442768665032343698),(1651,32946032777861764011687964),(1652,1148544912465576102),(1654,959370086870974621),(1655,65893504672012992762839186),(1656,58830784782389),(1657,1139510223138218132),(1658,1058459173606678686),(1659,126458065797240),(1660,1148544913472151727),(1662,1121513418693992617),(1663,14698430626),(1664,1071985917487956135),(1665,918840439003775129),(1666,1148548761762881719),(1667,140203773452446),(1668,1148519072331587750),(1669,1148544910922014895),(1670,97318457376933),(1671,92370051023005),(1672,524942193923181557990164701330),(1673,1148518522441556137),(1674,1148547112495603902),(1675,12175729348854992699467),(1676,240184850767562451169409597470),(1677,1040432131384615062),(1679,1040435979809628329),(1680,161083554103324),(1681,70126220802706441380372646),(1682,869298094726373530),(1683,113262516986039),(1684,9408663729243554046105),(1685,100616455241785),(1686,1148531167496429742),(1687,855784546259771542),(1688,1008898683628757088),(1689,16913350716),(1690,1148548761964175519),(1691,70125519893996081396629640),(1692,76468653758753149857284152),(1693,6936804533563641110676),(1694,4464598507928680931369),(1695,1148547113099706558),(1696,1765453939111059511),(1697,12215083159),(1698,9371810785588482990238),(1699,102815747006615),(1700,1787985683558973458),(1701,32946106618881253572853788),(1702,32946217245302501107204124),(1703,31132459558475586653667358),(1704,126458870620222),(1705,68010268698602297288630432),(1706,1144052858850607199),(1707,1139540462862434491),(1708,123159530414173),(1709,8633923006041897058458),(1710,64080005230591513344573586),(1711,15033426015),(1712,17047486559),(1713,123709890977964),(1714,120408671330469),(1715,71637046152936537535758494),(1717,138554170409172),(1718,1121499673456353443),(1719,15705358435),(1720,1144042963648446502),(1723,959372836119945369),(1724,1144042963649233000),(1725,9408830389920309264538),(1726,869298094457921700),(1727,918840439138066596),(1728,77078319276469324007325879),(1729,534854176828936405283429826696),(1730,562982392571445274),(1731,1144037463138140328),(1732,990912328102305951),(1733,16913350765),(1734,129758144225455),(1735,562984042241630250),(1736,138554170147002),(1737,105565196886077),(1738,7121267470700773654676),(1739,8080547705979137245346),(1740,846776247090618516),(1741,855784546259771547),(1742,959373385405841557),(1743,100067638714425),(1744,106663500767381),(1745,9371765743541136859193),(1746,292768064599400474),(1749,102266662355071),(1750,1035930177400332346),(1751,100065759666233),(1753,1058450378587398298),(1755,255045571884759093871313739806),(1756,14227832900),(1757,1071985367463542883),(1758,918840439003750548),(1759,105565599539292),(1760,8486367065097252626491),(1761,1035927980054724702),(1762,824258248618221716),(1763,824258248953856148),(1764,64080005239605309669081234),(1765,60480119693379),(1766,486447590540845097),(1767,873798943896707223),(1769,1062978718233223341),(1770,105565196886108),(1771,1144052852273807452),(1772,1121502422705283220),(1773,1747465381138309164),(1774,5719862355572906663225815044677650),(1775,105565600006207),(1776,8707921675710759395486),(1777,8633941019887630368831),(1778,102266796236894),(1779,1040435979809579158),(1780,846777347407683748),(1781,140212453785073496979935937020436953661458),(1782,7822257256847622438975),(1784,8264961069980431671355),(1785,7084387493899240202298),(1786,990912328102043799),(1787,752161617890566242),(1789,8264952061681531093051),(1790,846777897163530409),(1791,927847638459932822),(1792,7600914342914192294043),(1793,2804229396314603225116),(1794,16040058974),(1796,864793395251355769),(1797,139654017630367),(1798,17046552670),(1799,102263104979009),(1800,1135009372893577314),(1801,139650460467310),(1802,129758144315567),(1803,105565331120191),(1804,9298167936026860560442),(1805,1144014371111813214),(1806,563010433742340144),(1807,3800349064997367988247),(1809,1035933475935076411),(1810,927842140230459543),(1811,954868680293384256),(1812,1751961284855316510),(1813,75263454537274165730443410),(1814,959372836052836505),(1815,76775275912596254239293566),(1816,15436079198),(1818,8389304349),(1819,58337681405931763935813792),(1821,113262651236539),(1822,8707921670214073671853),(1824,8264979113517005930588),(1825,14295515282),(1826,1008908583192756275),(1827,4464404833902310891568),(1828,7121258459103539544200),(1829,954852741670437013),(1830,103366643802266),(1832,15033426023),(1833,15436873855),(1834,1058448727910678691),(1835,1148548761762652315),(1836,7121289988698977624212),(1837,7969853728537095381128),(1838,105785658228184424663728150),(1839,12913288357932332990486),(1840,105561505374267),(1841,105565599539261),(1842,9298230999068242993356),(1843,1071985918628978861),(1844,131407344877727),(1845,6826119565520749650066),(1846,1139511323186798761),(1847,105561236906037),(1848,105565196853305),(1849,9335110968720198484114),(1850,1148548761762848927),(1851,1148548761762848943),(1852,128658297012404),(1853,1076488967493869762),(1854,12482699315),(1855,106663836426386),(1856,123157517164603),(1857,15033426027),(1858,15705309311),(1859,105565599555694),(1860,7158165462447820128407),(1861,17046560871),(1863,1035932929870848162),(1864,1067456478129332397),(1865,139649251500085),(1866,846777897162866773),(1867,1121515067961319577),(1868,116558635663509),(1870,4686035980413735182361),(1871,17047535713),(1872,17047535840),(1873,1062978718233215141),(1874,382841706414252057),(1875,831928955697170102816384548912),(1876,70124486763723117825433736),(1877,6044420523312590522178867751460883),(1878,9187464953586265792664),(1879,15705358386),(1880,1765472083737165854),(1881,436900847075991583),(1882,53332018634781),(1883,17282053276052907027422538470189662226),(1884,1139516820879220884),(1885,544994935049887792),(1886,1008922873152626741),(1887,9408767319731363627158),(1888,130307161989326),(1889,17114800252),(1890,1135030265627238453),(1891,1144052852139548766),(1892,7084234318181099282482),(1893,1135017065582485598),(1894,7010587002960048496790),(1895,563003285440045115),(1896,12214583321),(1897,12215058526),(1898,240186059951658997529314533399),(1899,37782510828577476053319703),(1900,1058448727709048926),(1901,1071985918628937915),(1902,1148547112294277307),(1903,136902687924377),(1904,1058466321707524250),(1906,1148547112294269115),(1908,495455339618508847),(1909,2231322577249184265775341052870684),(1910,292764765796032544),(1911,70729171052472615656767642),(1912,8670956116224333275310),(1913,9408897943913578848430),(1914,1053968769528168556),(1915,138553498181652),(1916,563009333559468092),(1919,16913375389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec37381ed0909 0x3cc004826b0856 0x65c0a3866908ce 0x19420f6c90f001a) (w 0x9860be817f04c2 0x39c37388a306bd 0x7b4130842b0076 0x65c0a3866908ce)) (q (w 0x1d0c487800d01e6 0x147c48740f380fe 0x189c05f801c828f 0x118c2908709193a) (w 0x25ec39440bf8ab6 0x2fc0f6c9911b16 0x6041fd83610af2 0x1cf42e581bd0392))) (q (q (w 0x3cc0a3803f007a 0x243c006819700fe 0x19a433581ec817f 0x3cc39e8147017e) (w 0x1fc3a1819700fe 0x15fc0e48c4c80ff 0x112401f803d121e 0x192a05fc07f032e)) (q (w 0xd82079c26304ce 0x119c54641479dde 0xd84105826d0cd2 0x2e120f6c041041e) (w 0xd846d981810dce 0x243c0f6803b027e 0x1fc0cb85330afe 0xee442d40bf817e)))) (q (q (q (w 0x1d0c05f4261910a 0x7b448740bf9596 0x15fc29981970bea 0x3c28f860883db) (w 0x2fc299853503da 0x2fa0f6c07f032e 0x7b4073813f1dc2 0xec0a3407f80fe)) (q (w 0x4fe39b807e817f 0x7b636e84650c91 0x7b41058cb70081 0x9ae03f8197001e) (w 0x30a198c5650661 0xe460708a3702d2 0xe5e2c18a6506bd 0xe440b487050181))) (q (q (w 0xcc41cb80e1146e 0x60439886ad027e 0x172c0de89890042 0x65c03f86dd0136) (w 0x38aa198c26b0082 0x223a1c8c0e106a6 0x1c541cbc82d1506 0x225a209c9911b16)) (q (w 0xae402d842b9dee 0xd8c20984478652 0xe442c1835f0b0a 0x1cc428f86ad0662) (w 0x172c0c0817d037a 0x19244c4844d0e5e 0x1040cb807f0dba 0x32da135c13f04d6))))) (q (q (q (q (w 0x266c43e433187d6 0xadc1c8c8c1112e 0xd4c0b480c91d32 0xe421a9c02101c2) (w 0x5a21c8c0211b06 0x120c1cb44138222 0x19441af844d06c6 0x324089817d02fe)) (q (w 0x26c1a983910826 0x1cc439787010e06 0x243c02086dd0a3e 0x194c33586690042) (w 0x65c198853504d6 0x121a089c13f00fe 0x4fe020891f0dbe 0x243a135c3290fe1))) (q (q (w 0x44c2ff8197027e 0x1b7c546413f80fe 0xd4e006804108ce 0x17fc09f8669121e) (w 0x44e03f81970226 0x342a09fc73900fd 0x1c0c32543918e06 0x243c0e48d071912)) (q (w 0x1fc0cb813f0226 0x39c1f680be8227 0x2cac223838a827f 0x1f840bf81810726) (w 0x14d409f835b06c2 0x1ce469f87370e62 0xf430083ed01ce 0x44e0cb807f0226)))) (q (q (q (w 0x1fda09fc6d70d2d 0x10c440a43979a22 0x326451144138d5a 0x3992223c1c30636) (w 0x1b5c28944498daa 0x121e5fa82de890b 0xe2a28fc3ef1bcd 0x10c4324464381ce)) (q (w 0x1c560a888088dd3 0x20923f0c1c10c9d 0x22fc44488af1a7a 0xdee1bd82a490bb) (w 0x93a447c15b13e9 0x1b745d9424f81ce 0x12ac0078353037a 0x228e6fd88668957))) (q (q (w 0x240e4288a0b10f5 0x214a289c6df0a25 0xf843a6491b85e2 0x19844444927996e) (w 0x205642b88149253 0x21ba42bca070e99 0x524608486f9ade 0x27d66c5870e9337)) (q (w 0x395a4ffc7331181 0x25bc4444a019cd2 0xc3c16c496f9176 0x298e31586fc940f) (w 0x12fe26284bf0c29 0x29962f08b7719b5 0x1aba533c3ef05bd 0xfb41274a8394ca)))))) (q (q (q (q (q (w 0x29861958a60849f 0x21f2547c3ef1a5d 0x2024412867b0fca 0xfbc40847e5915e) (w 0x7d600d81f49597 0x2cda57bc3ed0e5d 0x14f444a4b858432 0xfac2bf8924970f)) (q (w 0x1f8633687e08aff 0x214a492c6b916e1 0x204475819f05be 0x152c47e845b08b2) (w 0xfac45e88bb0a8e 0x30d646c8e791767 0x1da461bcba10c29 0x2d5457c4c4b95c6))) (q (q (w 0x6bc5dc87c716f2 0x116422d82e316da 0x2be6296889685c7 0x2056226846d1029) (w 0x1bf4163819f1b75 0x214c181829311c2 0x205444487e1104a 0x151c22686df10d2)) (q (w 0x147e2a580810a3e 0x18623f0c90310cd 0x146422989b71336 0x18042ff851e902b) (w 0x22fc43e857f0ba2 0x67c53388528a3f 0x24e422c88fd11d6 0x2042a38d6f1176)))) (q (q (q (w 0x147c46c85d10a96 0x303c29f451f917a 0x1e043e6806b08ba 0x274c2a388e70eee) (w 0x15fe2a5808b011a 0x21c0358b550a7d 0x1d445bc877f0f8e 0x1ad437e829b0532)) (q (w 0x8b447f45ff88b2 0x7642cb8a151422 0x27540a8808704fa 0x21fc4058827182e) (w 0xc3c0cf88fd0c3a 0xb6416f8a8f05c2 0x152c040824707de 0x144e33585128c03))) (q (q (w 0x20f230ec3111a15 0x1e0639888691d8a 0x192c41e819f1831 0x1f3643e8853075a) (w 0x113416f80810a91 0x1f340e583ef0c9e 0x2b4469c88c08a93 0xeb464389d9136e)) (q (w 0x209433d885305d2 0x21a443e88af1112 0x3b4a174c61d0a26 0x1744174864f84d6) (w 0x65c08987810c3a 0x2642174c51f0a5a 0x1b7c2a445138a26 0x152643486530ba2))))) (q (q (q (q (w 0x17442a4861d0c9d 0x65c17485130226 0x23fa174c51f0a5a 0x27c59e451386fa) (w 0x31bc460409f823a 0xba439a851f9b16 0x2a3448742e995f2 0x1b6c2e88547089a)) (q (w 0x2de42a3454985d2 0xb240d7808b011a 0x30ec1768293144a 0x71230ec877109a) (w 0xfbc53f85350a66 0x18b414a86fc838b 0x152c045808d16f2 0x193e43588470a8e))) (q (q (w 0x214a3c0c5d10a8d 0x1f3622d8459198a 0x25fc67b864f1176 0x14b42e8824705d2) (w 0x21a23c0c87d0f02 0x1e2a470c2e912fe 0x3b345988c43023a 0xd943b082a5174a)) (q (w 0x20ec722845b05f2 0x20415f82471162 0x13c45b847618a96 0x3b343c588270a22) (w 0x2bcc152880b1662 0x20fc1b2828d1d4a 0x20415f824718b2 0x10c48644f18a96)))) (q (q (q (w 0x30441b3840a9207 0x27540a8859715c6 0x20f2486c8e70f16 0xafc123890d15e6) (w 0xb7454e490d982e 0x240c48682dd85c2 0x2b2c3b084f108b6 0x14b44bf854b0102)) (q (w 0x25fc67b854707de 0x1e040e2852d0ba2 0x61c57e44f185d2 0x2b843b48deb0ec6) (w 0x2abc4018ecd1036 0x267c123811d010e 0x20475a854708b6 0x62457141878a96))) (q (q (w 0x1e2c5bc89a113ba 0xb74481818711ce 0x116c14680811596 0x21fc41a85470a96) (w 0x71447084f110f6 0x17443c082bf07de 0x14b42a48cf7048e 0x236457c82e912fe)) (q (w 0x387c2a541878a92 0xa4c37e862d0a8e 0x626463887110b6 0x185430b84e3013d) (w 0x286c29e85470a96 0x91c0c4809f8b32 0x1744457818987fe 0x25fc2a481870e6a))))))) (q (q (q (q (q (q (w 0x23da0e2caf905d2 0x1a8438685a305fa 0x228c720883b1046 0x2b2c4af87df1206) (w 0x151c2a584590102 0x25fc45888b710ce 0x165c55542dd8e6a 0x152c3168ed51bd6)) (q (w 0x3ad42a3845908b6 0x20b41468ae10dfa 0x257c3ef89031086 0x11b42a580811596) (w 0x91c46388711d96 0x2be40e282dd07fe 0x1cd42a4897f19ee 0x1744174852d030e))) (q (q (w 0x91c2e882dd013e 0x14b42a48cf707fe 0xba40e28af912fe 0x19ac242409f830e) (w 0x716761809e830f 0x3b3c4288c871045 0x21f42968197030e 0x27c39c8af910d2)) (q (w 0x61e0e282e912fe 0x1b6c0e583910c95 0x27c0c3852d032e 0x312a04fc91105d2) (w 0x23c1d78789179a 0x151c030845b0f16 0x2bc45d282a50a96 0xa3460b82f906ca)))) (q (q (q (w 0x7160d68ab6830f 0x23422d80fb167a 0x151c4e98b310c2e 0x303c25f853d0a96) (w 0x3ee32a89d90a76 0x2e4c6dd89b110d1 0x214c36f8547089a 0x32dc1f782690662)) (q (w 0x2b8c21d41cb813e 0x21a451281b504ee 0x1ddc3d48765002e 0x2245cf803911ce) (w 0x1da213bc2ed0116 0x9dc42942dd86ce 0x1134329846d0a9a 0x1944105816d06a6))) (q (q (w 0x18d4123803b001e 0x1b7c13483ef0756 0xd9c202420b807e 0x269213bcc110ed2) (w 0x14f421d806b02de 0x1db43c280270b2e 0x101410f8346804f 0x9c4d1416f86ce)) (q (w 0xa4c512816f1366 0x1dcc3ca80d710d2 0x177c1768b9f0eda 0x2e7c13b40278bb6) (w 0x10c0138852843f 0xeac123856b0416 0x22fc2ed85df07de 0x14cc57c88af0396))))) (q (q (q (q (w 0x21f404f8cb70662 0x23ac2a540438e6a 0x34da0e5c45908b6 0x80c6a7420b89ee) (w 0x27846e584bd0dfa 0x372c66242038d6a 0xfac04f872e85d3 0x2f54171883c8723)) (q (w 0x1ddc42985451b96 0x18ec49c88af0bbe 0x35bc45d863d12da 0x19cc293896e85c7) (w 0x25c70080b70166 0xb8c64482df06c2 0x2ecc45d863b089a 0x245c1338c3312c6))) (q (q (w 0x23646b783910d66 0x10c123803b007e 0x2ce57c83eb12fe 0x2a5a05bc82b1dd5) (w 0x99e4e88b710d3e 0x14ec307822b15c5 0x1d7c47387c916aa 0x2cc45f42e38bbe)) (q (w 0x1f5c10188688167 0x30d4101c5df0ebe 0x23646b78939048e 0x18040e588528723) (w 0x80c4f088fd07fe 0x24e412388af0722 0x23646b7856b1176 0x80e57c80430166)))) (q (q (q (w 0xe4616b8e6b05bd 0x193a101c2031179 0x1b6c73b85470f9a 0x14b40218cf7013e) (w 0xc01343eb848e 0x10ee2ed83ad198a 0x22ec1f5886910a6 0x80c36d8e77115e)) (q (w 0x2be4059809f19ee 0x15ac123852d0086 0x6d428889248087 0x18c43a987a511ce) (w 0x1bf4045808d0c5e 0xeb41498a090592 0x305c2ff40b385da 0x24e46e582e30a96))) (q (q (w 0x1ad44b88cf113c2 0x21f2101c6550c52 0x3aba021c0430e6a 0x249a1f5c8550526) (w 0x2ea225fc043013e 0xb0c31f44f18bbe 0x195445842c38a9a 0x10c4bf851e8a93)) (q (w 0x176c3b9451f95f2 0x214c4f7818909e2 0x22bc2cc88691c12 0x35ac36d8e771182) (w 0x147c2968043048e 0x10e57c84bf013e 0x62642982ed10f9 0x12fe46686291c21)))))) (q (q (q (q (q (w 0x21ea021c043117d 0x147e4338851075a 0x13dc10585670915 0x161429e448b932e) (w 0x192c33483528acf 0x1b7c01d803f121e 0x32dc134852d032e 0x27c2968043032e)) (q (w 0x2a5c75a88368087 0x236c30d8eed0a32 0x204343883c84d3 0x50c30881411732) (w 0x22fc602885304d2 0x22bc08d889710fa 0xd4e49488be84d3 0x114c27a426984d2))) (q (q (w 0x222428c8eeb0bb6 0x8c2cd826889eb 0x21f408d88af09ea 0x12e43268653112e) (w 0xd8424b84b50302 0x39c05f83551296 0x1acc29680430082 0x1cbc36e853308ce)) (q (w 0xed454b4269813e 0x21f44128ad516e2 0x20f4429869f1d6a 0x22f445f88af0d06) (w 0x17fe336859b912e 0x166a300ca7b1049 0xe6432185ff03ea 0x7f40bf818106c6)))) (q (q (q (w 0xd841ad8287092e 0x2fc12783551296 0x10c4c3811b01ce 0x27c39786b30a5a) (w 0xb9205fc2690a6a 0x5a40c181ef018a 0xd540708a3706ae 0x3c0de865109fe)) (q (w 0x14cc29a80410136 0x2fc1f683ab0086 0x27c33b852d0ac6 0xadc4fd8e9883eb) (w 0x5a46ae81ef03e2 0x27020f7c0e101d2 0xad402d82e1064a 0x7bc1af8a6917a6))) (q (q (w 0x10c33b81f5072a 0x14b42b180bf07da 0x93e0de85ca83eb 0xfb40208269921e) (w 0x16dc3568582850f 0x27ec172459b81c2 0x158c14380210666 0xfb4020859b02d2)) (q (w 0x10c04f80bf0756 0x2702143c1f50a5a 0xcce19282e580b6 0x21741aa85791879) (w 0x214c43e86ad05da 0xeac1348535001e 0x2fc1f6804103da 0x22fc04f81f50086))))) (q (q (q (q (w 0x2f4c19982b483eb 0x19dc0f7835f14d2 0x14b41ca85630086 0x14f433d861283df) (w 0x172c73f8bd300b6 0x1040f682690a6a 0x10c17688af03de 0x21f405f83ed0756)) (q (w 0x7d44298287112e 0x10c4c388bf0a5a 0x26220f6c0bf07da 0x2c020f7c0430cda) (w 0x1aec1bb82c70342 0x20f42708b9f1772 0x22f443e882514ea 0x2374457804110a6))) (q (q (w 0x14b402183ab112e 0x2fc1f681ed03de 0x1be434f83868343 0x15fc01c86110f76) (w 0x1aec56a8ba30812 0x19ec27084f105da 0x22f4457887d104a 0x68414e804110a6)) (q (w 0x11b419c86350e16 0x14b402183ab112e 0xfb40f681ef0c02 0x2a5a0d0c8bf017e) (w 0x2dc460c8bb9034a 0x29d441e8bc706ee 0x214c457887d104a 0x7bc0d083ab117e)))) (q (q (q (w 0x69605f83ed03da 0x2b5434e869f0f71 0x20941768b9f13a2 0x22fc42988bd10fa) (w 0x1c2c30081a5053a 0x14b41d588970672 0x2fc1f681ed03de 0xfb402189870342)) (q (w 0x3ad441e40bf817e 0x225c43e88af09ea 0x26b424541a186a6 0xcdc24b81a10cda) (w 0x12e46448081012a 0x241c0c08a1d06aa 0x252c4ac8361028e 0x1b74020811b01ce))) (q (q (w 0x2fc68283e90d66 0x2fe04f852d0086 0x21420d0c3ad10d1 0xd3a0d2c8671362) (w 0x8040d5862f161e 0xb1c05986fd0116 0x377c5cf82930592 0x15ac4348853115e)) (q (w 0xbb442941ab8c6a 0x225c45e887d0356 0x151a0d5c52d017e 0x6ac45f41ed8bb6) (w 0x1acc0a782668357 0xebc19d872f0816 0x7be13e86630756 0x1dcc3a8808b17f5)))))))) (q (q (q (q (q (q (q (w 0x1a7c13c86f283eb 0x2b411e81f284cf 0x371c6f4830d1882 0x23a2056cd1b0386) (w 0x11c13a862f0c62 0x36947238ab5054a 0x20f4146836515e6 0x8f645788bd09c2)) (q (w 0x2b62968d650159 0x184c134c6bb11fd 0xadc02d853d0b2e 0xd9c4048149061e) (w 0x2b545ae840906c6 0xa1e5cf88250cf6 0x8f445780ad117a 0x1cbc1d58869112e))) (q (q (w 0x27c02184e10dba 0x8f629681ab017e 0x1ddc3c4808f17f5 0x18c403087570ea6) (w 0x3a9455a82a50c5e 0xebc41e828d06ca 0x305c31782e28667 0x7bc2888a970dfa)) (q (w 0x20945b8826715a2 0xccc68f8601075e 0x1cbc35982bf115e 0x99e0e18d2883df) (w 0xfc408d81ef1179 0x3b24133882483df 0x99e1468365158e 0xa1c412851116e1)))) (q (q (q (w 0xfc4133883d1a3e 0x2545034267915e 0x7bc13388bc850f 0x1cbc3598869112e) (w 0x10c11e804107e2 0x14b40d580bf013e 0x20f40568824817f 0x10c05f82f90606)) (q (w 0x1cd445f887d0356 0x1b9457b8040815b 0x1bc45d08c10817f 0x27c05f41ab8de6) (w 0xb8c0e540bf8086 0x23f46e589e10362 0x22ec4b888530d6a 0x225c05f84e1115e))) (q (q (w 0x2b446c80ad0a5a 0x9ec34f86f2817f 0xdc2ed861c8397 0x213446f86b505d2) (w 0x225444c886310ee 0x22c431481a483df 0x8f61f5886a834b 0x6c447582e30a95)) (q (w 0x24e46e588fd12e2 0x80a133c6b50c52 0x1d5c3ea84bd0402 0x211c37e829b0532) (w 0x372c49c82671092 0x69411e86b50c52 0xd3c0458ab2834b 0xcc1008ae7173e))))) (q (q (q (q (w 0x1bf431786310166 0x21546e0829305da 0x19542a4886b10fe 0x15ac05f81ef034a) (w 0x7b2059c0ad0a5a 0x2cc45e40bf88b6 0x3ad406c8bc88167 0x2ce05988be81b3)) (q (w 0xb7c20383631461 0x152c0408129121e 0x6961f485df0292 0x6040f6c2350431) (w 0x38407483911b92 0x3a61ca8c331296 0x3adc4d1878f01b1 0x372c75a81ab0d3a))) (q (q (w 0x20f432a86290396 0xb840408af9034a 0x23f40cf8c8905be 0x1b9427083390ad6) (w 0x22bc45d86b30caa 0x27c6828e6901d2 0x2b4059804307d2 0x36643e88bd0a5a)) (q (w 0x1b94074ce750081 0xd0c56a81b2834b 0x1f5c25e8201067e 0x6ce3a980070f4a) (w 0xa6c14c88fd1b96 0x248c43d86290dfa 0x7be32a88671166 0x1bf414d82990365)))) (q (q (q (w 0x1ad447e8dcb10d2 0xafc27086550c52 0x10c0d288bd0ad6 0x27c05680d91176) (w 0x165c4d141b38166 0x2d540ff8e27152a 0x1d443ea87c9097a 0xa6c14c8757000e)) (q (w 0x1ad44b88dcb0dfa 0x6cc440885f0c52 0x69427081ef15f2 0x10c2b588bb0caa) (w 0x36405982bf0a5a 0x1cd445f80ad013e 0x2b65a886f0800f 0x2ce07383ed06b5))) (q (q (w 0x209206cc0071181 0xa1a0d2c87d0606 0x35c1a641b387e2 0x7d40458ae683df) (w 0x7fe3b589a30eae 0x2be40038d8b18dd 0x27a445e400781b2 0x80e457859901b3)) (q (w 0x3b6a11ec4bf118d 0x10c57b8041095e 0x247c7784267813e 0x1c02182670db2) (w 0xb8e021804084cf 0x5ba199c3e91de5 0x1d640ff879501ae 0x5be14982c90116)))))) (q (q (q (q (q (w 0x6c431c843b0a8d 0x2fc0d08a2505d2 0x22ec457886905da 0x225c174c8d90343) (w 0x99c003809f1a7e 0x1cd443e856b0a5a 0x1fa46c4433b90a6 0x14fc1b385a6867f)) (q (w 0x208c02d87eb0a7a 0x11f4240866d0186 0x67c403865108ce 0xbb443387e11366) (w 0x1c6c27382ba8687 0xd5629a87e91cfe 0x291c20486110ded 0x11342a380271476))) (q (q (w 0xb240cf808b0ca2 0xd0c43482931412 0x1cd4385856b0ca6 0xd52013c2ed173e) (w 0x2894419880116ee 0x192c535819f1832 0x1cd443e82ed004e 0x329429983ab10a6)) (q (w 0xfcc19f84a90266 0xcec39a804304ce 0xba2013c00715f2 0x1cd443e856b04ce) (w 0x9e57c802710a6 0x15ac42981a110f9 0x1b4c46c826715f2 0x9e39a8007004e)))) (q (q (q (w 0x3a20d0cd2d1a7d 0x1a52074c09f0086 0x37606e80e511e6 0x27c02181a11175) (w 0x160c29a8e7281cb 0x50c63540dd81ba 0x89c04a8cd30282 0x26940c38ec90356)) (q (w 0xd8c17c828d1d6a 0x16042f0871b107a 0x1a2467f816d0aee 0x372c15f80dd0952) (w 0x21f408d80bf0d66 0x14cc17188690e6a 0x99c07480e5115e 0x9c0d088d915f2))) (q (q (w 0x34b4003809f0086 0x35ea013c0270086 0x14d44858c071242 0x1b6401e8e670d2e) (w 0x35c1a340dd895e 0x2c0447381710f22 0x2f34152827500c2 0xd944d28af31c8e)) (q (w 0x20f417c828d1d6a 0x1cbc1d580dd0ad6 0x10c45784e10db2 0x1cd4434887d013e) (w 0x99c013852d112e 0x215c69f4027800e 0x9c0038043013e 0x39601388c081bb))))) (q (q (q (q (w 0x6c46e58ed7059d 0x5dc0d682931a82 0x131c3b488e710a6 0x2d9c08d870f06e6) (w 0x1042cc8be10e26 0x22bc05f886901ca 0x99c46c88bb15f2 0x1d3205fc0dd0086)) (q (w 0x2044f540dd804e 0x1f2441e843f1282 0x1c3c1b984c70052 0x2f845b389e70e26) (w 0x21a445788c10b32 0x236445d88971b96 0x3741ef872f0d66 0x10c04f80bf0342))) (q (q (w 0x9c13380070a5a 0xefc04582ce8087 0x372c0fa87510362 0x38a204fc2931456) (w 0x237c5b4809f0d7e 0x213402088990236 0x27e44a889f10c6 0x2fe5b08ddb13dd)) (q (w 0x1c3a06ec3151419 0x2be445785991936 0x10c36c88c1095e 0x1e45f8007004e) (w 0x19ac22340278e62 0x39608b8e2a8087 0x1ce401381130dd5 0x296c6b38448804f)))) (q (q (q (w 0x34fc0d083f1095e 0x14b4013800681d3 0x17dc1988d90800f 0x9e00387330e76) (w 0x2b208bc9ff000d 0x22ec4b886b51272 0x35bc46c887d117a 0x1cec39980271b16)) (q (w 0x9e08b80070c1a 0x18b40ff8035076d 0x22fa0bbc6fd0c56 0x398c3d94027804e) (w 0x1ebc3ea8204830f 0x116422d86fd17aa 0x2ca0fac6290c7a 0x10445e87b306c6))) (q (q (w 0xb32059c117004e 0x10220ffc54d1042 0x2340448c1102aa 0x1da43cc885303fe) (w 0x3414270860d16be 0x1c2fb872f0756 0x16843d98b9d0dba 0x1cec43e8af913d2)) (q (w 0x7fe0598117000e 0x60c25583571af5 0x93c0de81910cda 0x1b7400385f70e5e) (w 0x9c01e8535121e 0x1cec0ff88dd1082 0x17dc05986dd1a0a 0x161406c4027800e))))))) (q (q (q (q (q (q (w 0x9e45e8117004e 0x1a6c35a89710159 0x7fe44c887711be 0x236435a81f513c1) (w 0x2d7c19c856b1176 0x2b20fac117004e 0x215423686550d6a 0x17dc68281f51406)) (q (w 0x2cc27080270d36 0x2b6003860d022e 0x1cac1ac81fd0851 0x27a42d080ad0d66) (w 0x2d7c388836306fe 0x138401381ff0ad6 0x1c306873b0166 0x2b608b869b0a5a))) (q (q (w 0x1f42095c12b0be5 0x168c2d0849d0446 0x27a43d9867f08d2 0x195435a863b08b2) (w 0x2b443f869b0c52 0x14b4306856b03fe 0x2cc27080070e76 0xb0a013c117004e)) (q (w 0x5dc5ea86fb08b2 0x2eaa056cc5b0ed6 0x4ac4f540b38d42 0x9c45e4177933e) (w 0x139450986f0804f 0x20040d9884683eb 0x61a0d9c0411066 0x1dca0c3c0070e76)))) (q (q (q (w 0xc1c40141ff84e6 0x9c0c342059036 0x2b2013c8bd022e 0x2b632a82ed0166) (w 0x2b2013c027117d 0x2d3443440ad96be 0x17dc69f83ab0da6 0x21f473e8117000e)) (q (w 0x214c003873b1dca 0x132429d4187804e 0x372c0b78227898e 0x151c3f384f309ca) (w 0x6bc046808b16f2 0x2e7c60f82c90362 0x19541d682ed0526 0x231c442889f10e2))) (q (q (w 0x34472e416f90b6 0x1d441038123165a 0x1e3c37e862b0c5a 0x5ba068c7e30ef2) (w 0x15ac306871d1c12 0x1cec3998ee50a5a 0x5be0138187000e 0x6820c3c97f0665)) (q (w 0x3a9a0d0cd3f07de 0xf4401b827502ee 0x1da43bd87e30fb6 0x31440598c5b1346) (w 0x1b6c020811b0caa 0x1c741d5872f0d66 0x99e36d8e76835f 0x214022837b0365))))) (q (q (q (q (w 0x18b43f187511cbe 0x1c7405986fd1346 0x31445cf80410236 0x6ca139c6551b96) (w 0x3a9a0d9c2f9060a 0x25b43b48c110fb6 0x9cc37d80b31272 0x1acc62881b3173e)) (q (w 0x19540d7811b1a6a 0x218c438886b0082 0x99c0d082bf0c1a 0x17dc0d088ba835f) (w 0x34405f41b3800e 0x15ac1b58c5b16c2 0x1c33c860d0e3a 0xec461f40d195f2))) (q (q (w 0x268c3d387b10ee6 0x2f5c49c876b0ede 0x2d840598c5b0caa 0xdac15f8679188e) (w 0x1acc6fb82d684e7 0xb840208d3507e2 0x34437d829904e6 0x45c0d9865515f2)) (q (w 0x61c296856b035e 0x9c0b782670e66 0x1cec43e80070bee 0x3a41f940d1800e) (w 0xf400385f717ba 0x21a2074c03f1dba 0x5be01380d11dba 0x5bc623869914b9)))) (q (q (q (w 0x5be01380d1022e 0x11342a6812b0a8d 0x5dc43a852114b2 0x3a443f80bf0fc6) (w 0x45c0b7885f10ee 0x1cec306871d0ad6 0x1c270852d0e66 0x22fc01380d11dba)) (q (w 0x346175880e804f 0x1a074c9d11049 0x230c003c0270e6e 0x47c08e82c8804f) (w 0x1ec1208030822f 0x22b2095c2b7185a 0x65c45088b9139e 0x5be4468cfd0ab6))) (q (q (w 0xca42ac8cdf0195 0x14bc59340cb80f6 0x61e0ad8a3282ef 0x27d20d7c7551181) (w 0x8f611e81b38eaa 0x11ac139c00b0135 0x6440dd81f68587 0x3c171c09b059f)) (q (w 0xfc01d82c285d3 0x34ec01842c383a6 0x57c26982eb925e 0x6c52b84930922) (w 0x255420d43338656 0xfc01d828103f2 0x106c16a81d28677 0x22aa16ac33b03f2)))))) (q (q (q (q (q (w 0x22ba19fc7550b0e 0xd0e040855d162a 0x22aa1a3c7550e25 0xe7c1a388b717c6) (w 0x155c2ae808106c6 0x8f21aac343000e 0x11f4018850b0946 0x350c16a81190912)) (q (w 0xf8c1ef840f0082 0x3964396872b07c2 0x1cd42e382bd032a 0x23ec29d423d800e) (w 0x27d468a84fb0a0a 0x174c07d437b912e 0x22ec42988a5115e 0x225c1bd804101ba))) (q (q (w 0xa044608755117e 0xffc11e841b03d6 0xd5439a82bd000e 0x2bc2ab80b10036) (w 0xd0c19585610aba 0x4d40f0839081bb 0xd6c20d89f31a86 0xd5415e80dd07b2)) (q (w 0x2c4057832b0686 0x3ee5f188ae81bb 0xd1c460423d914a 0xd1e02b800e8687) (w 0xcac00d8cab0882 0x123a1aac0dd0cda 0xe1e231837b8a3a 0x11841c8c1e10c99)))) (q (q (q (w 0x24409d800f0836 0x2c415e833b0082 0x19b4195801b1956 0xd0a058c0af01ba) (w 0xede048800f0a66 0xf460e0828103f1 0x19b400d8355070d 0x2bc0208dbd01ba)) (q (w 0xcac06e866d07a2 0xe7c1db43558036 0xd5401e80b106c6 0x155c06e866d1956) (w 0x2c6195801b0aba 0x3764978e370061 0x1d4249849109a6 0x56c0078a5708c2))) (q (q (w 0x32ac05880910276 0xd56336832b0036 0x1bc27e895b0135 0x10423183330926) (w 0x6c33683d106aa 0xb521aac0b10656 0x110449780310506 0xa0475442d59b42)) (q (w 0x124422f80410136 0x2ac1718da105aa 0xcac00d806f00ea 0xb0a171c3550162) (w 0x325c0fc8191037e 0xd54195801b0502 0x7e20dfc0b10666 0x2404981d30832))))) (q (q (q (q (w 0x6fc020845f05d2 0x6c1718a570666 0x6fe1aa80b10656 0x3a8c38d81b31181) (w 0x135426b8df506b6 0xacc21880310a46 0xb5412e8491032a 0x2dd409a813b1b42)) (q (w 0xd5404a801b007a 0x56c52b807518e6 0x6ce058832b037e 0x31cc0d9800d193d) (w 0x6c0df803d02b6 0x35720d9c3550162 0x189a0dfc191073e 0x976291848d09b2))) (q (q (w 0xd6c29f809f1139 0x27e0df803b007a 0x37d404f83630685 0x350c21b899709b2) (w 0x27e0df800d0276 0x224a161c33f0a79 0xb5645782c317c6 0x123427b84d51bea)) (q (w 0x340df825d013e 0x37409e866f0102 0xe7c38d409f8276 0x135c2658df505aa) (w 0x1104246852309aa 0x16c040809f1b42 0x1d44d6813b01ba 0x6c048815b14ae)))) (q (q (q (w 0xd5405880810656 0x1c02640918366 0x27e0b1823c809b 0xcac00d809113f6) (w 0x19bc02680b10102 0x2392048c3550366 0xcac048825d80f2 0x976195825c8123)) (q (w 0x204195809f14ad 0x6cc337804d0162 0x20416a409f86aa 0xd540d9866f009a) (w 0xb5604f805b04ba 0x1104586845f14bd 0x6540f580310836 0xe7c0df8dc91b42))) (q (q (w 0x2044d6848c85c7 0x372174c01b0162 0x1484291804107b6 0xcfe21b8c448667) (w 0xb8c16a833305d2 0x27c02d80750156 0x24404a809304ba 0x6cc058832b0036)) (q (w 0x1d40af8a568123 0x135438d40938656 0x1104246851d1d82 0x3b044ef8cd8813f) (w 0x91400d81d3007e 0x325c33681d304c6 0x65472482831afe 0xe7c4c6809f0062))))))))) (q (q (q (q (q (q (q (q (w 0x1e404981bf001e 0xcac04880c700de 0x10cc007409f8036 0x1e404981bf0157) (w 0x6c19580c700de 0x182204fc09f0122 0x102058c605000e 0x227a0d9c1910372)) (q (w 0x6e616186170eaa 0xb0c449854517dd 0x6e6457823d0372 0x31c03c805b131a) (w 0x29840a1801b0656 0x325a11ec09f0122 0xc4122c1950506 0x19b423184930a3a))) (q (q (w 0x243a12ec0930036 0x1340fc8c9702fa 0xcac0638079137e 0x974048801b131a) (w 0x147419f84948587 0x13416182830062 0x24c4c6823d137e 0x244063807900b6)) (q (w 0x24e12e801b0656 0x56c04981b30155 0xcac063806f14c2 0x102055c0910036) (w 0x6c195866d07a2 0x24c0488a6102b6 0x26fc02685268367 0x24c05581b30372)))) (q (q (q (w 0x16c03c8143013e 0x6c063898d14c2 0x3a049c0910656 0xf74447409f8882) (w 0x1d40af8a328157 0x74a0d9c0910656 0x10aa055c1e10156 0x6e604985570aba)) (q (w 0x24419584171465 0x22ba11ec1b900b6 0x117c1bd425d8c2e 0xada161c4410082) (w 0xcac0dc805b047a 0x135426b871a8373 0x2ac161423d873e 0x1bc05c8e7f0676))) (q (q (w 0x7e40dc839f0126 0xc40c8832b0036 0x262c0d98c97032a 0x262a055c1b90656) (w 0x10cc24742d58656 0x6fc007823d0882 0xa0c01882d500de 0x24c2ab801b0156)) (q (w 0x24fa055c1b90366 0x17ba141cdc903ca 0xff444b8d5b0ace 0x106c02d839f0e6a) (w 0xcac07680bd03d6 0x6fc05c802f073e 0x3a2c70940bd80de 0x106c1eb82e39176))))) (q (q (q (q (w 0x502174c73503d6 0x1df40f980ef081e 0x2f439a860305d2 0xe7c195828303a6) (w 0x1bc0df80b9009a 0xf541f082e2809b 0x13414087df0836 0x262c1cf832b0172)) (q (w 0x37a4747404d8656 0x65472481bf01ba 0xbac018806f0172 0x6e41cf80ab009a) (w 0x1584048832b0036 0x6cc04985570aba 0x1343368244809b 0x1184220848e8157))) (q (q (w 0x8f416a806f001e 0xcac00d866d1956 0x6cc0558031009a 0x331c6c586f4817b) (w 0x32ac64b877d04e2 0x134195801b0cda 0x1d1206ec0bd0156 0xacc0f0841b07c6)) (q (w 0x192432686b301ba 0xcac1e885610586 0x155c2ae820b017a 0x19b424784d70a1a) (w 0x2ac018801b009a 0x61c04980b90366 0xf44048800f0586 0xcac00d866d1956)))) (q (q (q (w 0x6cc0558031009a 0x19b4655809f183a 0xc4026832b0036 0xada026c1b30156) (w 0x105c195804d00de 0xcac026806f1466 0x4f4058404d8122 0x24e35684b48123)) (q (w 0x1bf204fc97b1c25 0x161c45740ab8c62 0x2f644b88a50173 0x23a206ec58d0299) (w 0x2f8a077c45108aa 0x37f4018414d8112 0x28846f98722830f 0x6e607b8ce68367))) (q (q (w 0x6a422a86bf0c81 0x22142c8887683a7 0x213c1dc887883c3 0x9162c88896847b) (w 0x1c8c39085e70479 0x2a7c5458df28503 0xd6409b8bc08507 0x6f456142b386be)) (q (w 0xb0e2998535001e 0xe5a048c5010121 0x2b0a16ac7f7009e 0xba6299890f0392) (w 0xb5a175c7150c2d 0xb72199c1c91932 0x53440442dd86d2 0xcfe00388a48677)))))) (q (q (q (q (q (w 0x13ac24f43439186 0x11c585857106ab 0x14f4450437b8006 0x1f021c3c05b00f2) (w 0x18b437e43978b72 0x83466843b78eae 0x148c53e43d18056 0x1dc0b080c287c3)) (q (w 0xfae2f389e48187 0x2a842a38425093d 0x75c59743f38bce 0x2240458b790ea2) (w 0x18ac32081a30cb6 0x1bec16582c70252 0x6a4178865d0c7a 0x26c45c087768347))) (q (q (w 0xefc1e08293126a 0x75e17881a9144a 0x2ca21dfc0b30ed1 0x10cc32643c18bae) (w 0x86461943fd9586 0x2dcc076803b026e 0x4ac039807b0d4e 0xc9c6b68dfd056e)) (q (w 0x33bc619440f872a 0x1fe463e807b0833 0x10a61ca82b5056e 0x30cc1af83e701d9) (w 0xa1c076442b872a 0xeac393410d821a 0x1a3c359810d06b6 0x86447985ef094e)))) (q (q (q (w 0x1cc454c8c7d0752 0xc40bf800f0e7a 0x44c037842b046a 0xadc03a82b516fa) (w 0x1cc446183950652 0xea639888c2821b 0xd6a20cc3950831 0x10ae0768e4d07f6)) (q (w 0x23cc2538e050d1d 0x2a64215803b0432 0x1cfc398810d0752 0x3c11a80310e7a) (w 0x44c03a841902fe 0xadc03782b516fa 0x300a086c3950652 0x1fa08ac02b022a))) (q (q (w 0x1f4601442b8b66 0x3940bf8235022a 0x8d42a082ba81cb 0x10ac67280e50b8a) (w 0x396398810d072a 0xac11c852d0831 0x150a08ac0e518f6 0x192c5ba8c1b181a)) (q (w 0xfc760852f0a5a 0x1c1415983fb1a8a 0x4dc1888c250e06 0x270c445423586be) (w 0x306a215c80b1162 0x4dc11a82b70a5a 0x1cf41ca8c3306be 0x39463d87310e7e))))) (q (q (q (q (w 0x86413181f8846b 0x7c0bf8c7d0d4e 0x1c042aa82b50256 0x1ef408683950e0a) (w 0x1ec479412b8e7e 0x98c0c08a4d1806 0x1ec6384431872a 0x112a21dc8f30d4e)) (q (w 0x10a438189651586 0x10ec296840f0a5e 0x10ee63d87310e7e 0x7421487030929) (w 0x136c26b852d081e 0x854601440f821a 0x103c01886af00f6 0x8d409584310876))) (q (q (w 0x4540728c7b072a 0x1a5c01f84b2822b 0x4dc01683f707f6 0xd7c1598419001a) (w 0x90463e81991866 0x2a6458c412b872a 0x3c21784f91626 0x1a2c10a81cd0c96)) (q (w 0x3a641fb835f1c9a 0x1c1409582bb1c56 0xc9c1888c250e06 0x1cfc39e810d072a) (w 0x44c0728c7b0e62 0x2f94427412b822a 0x2a644578e1b12f2 0x1c9a11ac3ab0226)))) (q (q (q (w 0x5be54c816f0d7a 0x5bc4648be5114d 0x142c0e1850d0a56 0x13342198b410c06) (w 0xeac007823507ce 0x1a2c10a868d18fa 0xb41fb835f06b6 0xad415b807d1d32)) (q (w 0x4540898b1d0256 0x4341ca80e518f6 0x1fa072c7310e7a 0xada086c7310a5a) (w 0x172453241158622 0xe54601802f0056 0x43407280090e7a 0xfea086c0e500a6))) (q (q (w 0x14c4086412b807e 0x150467940e581ca 0x964392410d8b8a 0x107c29f416f8e42) (w 0x1c43c42358ea6 0x5bc28742b3910e 0x22e2207c5d7148a 0x8cc142441f97c6)) (q (w 0x10c654c8ed28853 0x22a221dc5e71155 0x22b2224c89d0b22 0x150a225c8a10b22) (w 0x6440bb44518ad2 0x117e3878ce088ab 0x61a23eca891185 0x120618f8a93125e))))))) (q (q (q (q (q (q (w 0x1cc244c1911c85 0xc7c039c2b7056a 0x12465868d1e8917 0x19b400f841503e5) (w 0x60c355868b0c96 0x390c0de8191190a 0x7ce298831f0916 0x7cc1cf84890569)) (q (w 0xad20f9c31f0a62 0x10c41cf831f1aca 0x2fb2218c7350e82 0x346c68f8eb9009e) (w 0x1c9420f404f8862 0xeac4878a99114a 0x107e68d8d1f0102 0xc7c057813b13f5))) (q (q (w 0x2bc2b180c8815f 0xad4026831f03e2 0x2be20f831f0822 0x7040f3888f0081) (w 0x30841ad847c83cf 0xad454c81eb0836 0x2bc007841f0a66 0x1d0403a806f037e)) (q (w 0x1cfc027831f0e6a 0x11f2057c1f3073e 0x19340e08a4d0832 0x2bc16184331532) (w 0x1bc0df800f083e 0x13c02681f300ea 0xe7c15b87410e6a 0x1aa468140af863e)))) (q (q (q (w 0x13e02780af0d4e 0x1942057c31f056d 0xd620dfc64903ca 0x7ac1c841e587ae) (w 0x7ac2d7841a83d7 0xc7c15a815b063e 0x1acc36986d70082 0x7c62c888a483d7)) (q (w 0x218a1c8c8c108be 0x230c1c88893118a 0xeac1eb83e31182 0x3c0f380410a66) (w 0x192432881c1037a 0x7cc027869903d6 0xad2027c0af00de 0xc7c02786d5037e))) (q (q (w 0x317c007404f8866 0xc7c057806f009e 0x1be1208198809f 0x1bda057c6210e35) (w 0x2a1443341bf8cf6 0x8541af41c190a2 0x59e088816683cf 0x7ae42489d31005)) (q (w 0xe4643a899f10fd 0xd7c1ac813707f5 0x6e60dc857087c7 0x17ec2fe8d130081) (w 0x10462c388ac87f7 0x106601e803f07f1 0x12ca20fc31312b9 0x10c6348869709a2))))) (q (q (q (q (w 0x117e34885030d29 0xefa095c03d0255 0x1d221dfcadf18b6 0x141c373447d8ab6) (w 0x122600489c50b12 0x102245c00d1585 0x10d466344938bfa 0x2045f4449d801a)) (q (w 0x124e2fd84928957 0x1722038c071001d 0xada25ac0070e66 0x211225ec075061e) (w 0x12fe41c85dd000e 0xebc1d883671a31 0x134e2f38b28899b 0xd620e8c1d10509))) (q (q (w 0x74620d81d10466 0x8ce40e899f104d 0x10226acded1141 0x28fc09f44d9941e) (w 0x20fa132c265154a 0x202c45388b115ba 0x140434744e79132 0x104620888a089eb)) (q (w 0xa2227cc1bd1975 0x9be13781830476 0x22f2144c6a31711 0xec20944fb83b6) (w 0x104e28186e71cf6 0x24e20986e90125 0x14b4003807f1b0d 0x1cf43818e910827)))) (q (q (q (w 0x24c33586af0486 0x14b40cb800709a2 0x1acc0d988c28487 0x5f460a84670ca2) (w 0x128403e800f0572 0x104c2f083a3094a 0x1c39e873f00fe 0x65c33586690e36)) (q (w 0x104e12187030a5a 0x71c13786b30a51 0xfd41c5804101e6 0x16042be802d1d5a) (w 0x1c6c03f873f074a 0x129400782430e7a 0x65c20980930942 0x238a137c0070a5a))) (q (q (w 0x1f4007826f064e 0x24c01684a5074a 0x90c38d873f0826 0x14b40cb800700fe) (w 0xec30389ca80fb 0x3ab455e4093800e 0x90e39e852d000e 0x9be01683f70bc1)) (q (w 0x93c0de86e71975 0x1c03f8093121e 0x361c29681970cd6 0x1fc121873d00fa) (w 0x361a049c0070a5a 0x181c007850909f2 0x1c6c08585830a66 0x90c39e809307ee)))))) (q (q (q (q (q (w 0x65c03e800700fe 0xc6c5da407d8a5a 0x25ec56888248127 0x22244c8887d115e) (w 0x1f629a807c8487 0x1fc1358edf1b0d 0xc9e2968197000e 0x1cfc003807d0486)) (q (w 0x90c33582c28487 0x14b403e8327032e 0x357c594407d8e7a 0x1fc461887d10d2) (w 0x1f42d6852d000e 0xcbc5da407d8e7e 0x53c30c407f8ab2 0xb0e03c8dc48487))) (q (q (w 0x1dda193c021176d 0x2e04279832f948e 0x335c32f808d0df6 0x11721c5c2f10346) (w 0x54c27187970f96 0x14ec30b8615181e 0x1b544c441538a8e 0x157431343a58082)) (q (w 0x3554763441382c6 0x128624283a488cf 0x200c40d82ef1091 0x15c04c44a594f2) (w 0x98613088d480af 0x36b2268c05b179d 0x22da27cc7211c46 0x99a27ec8ab0ba6)))) (q (q (q (w 0x99e01f803b0162 0x3aca282c58f18a9 0x78443c45078b0e 0xc061808b8c8a13) (w 0x202c445897510fd 0x2404d450f904e 0x25e00480968137 0x262004c00901d9)) (q (w 0x2c07640998016 0x146028800e8017 0x3a029c053001d 0x37c007405980b2) (w 0x37e369868e801f 0x2ae2076c52d1829 0x4e4500451d8526 0x143e332850e8a53))) (q (q (w 0x14ea295c6fb1701 0x184153446f88de 0x48430b42a78522 0xeec39145318bc6) (w 0xef450b45338d8a 0x35401a849e8a6b 0xd62b8856f06f6 0xb2a2a0c1c305bd)) (q (w 0x276a2a4c6fb0c6e 0x155632c89150df6 0x25a1dfc3bf11cd 0xb5c499813b8276) (w 0x11da2b1c3110392 0xc420b81690e7a 0x8fc06589e3012a 0xb0c5bf8021018e))))) (q (q (q (q (w 0x1fd403f855900f2 0x9ac19340c78622 0xc9e18e87f08197 0x105e2f683bd0e49) (w 0x2f12090c12102ad 0xdb22acc9610d9a 0xdb61f98b2d0006 0x15602a81350015)) (q (w 0x15602a81350011 0x22ba2b4c5f118b9 0xa5405545778b16 0x15e629688a48157) (w 0xd0a2bfc5951491 0x2f922c4c5dd0ba6 0xc3c5be459b9c2e 0x16be1de8a428b4f))) (q (q (w 0x21e2f480870a95 0x349c0208d471439 0x5dc617821508f6 0x1b8c41a45b3971e) (w 0x176e2c889468b8f 0x304c0298d0f1861 0x1b0475845df8fee 0x42608480548bc7)) (q (w 0x34b22f4c5d31685 0x17b632882df0dba 0x256a2f7c52d0225 0x475545f38cda) (w 0x177415945f780da 0xc8453942b38ba6 0x17f633689948bf7 0x22f22ffc00712f5)))) (q (q (q (w 0x27a2302c8bb0d6a 0x229439b88af0b16 0x17fc45e88c112f6 0x34922ffc97b0e62) (w 0x230a303c95d17ea 0x8ec12f46098e72 0x70c18d899505ae 0x2d44e4460f95ae)) (q (w 0x24c0e1860f0aca 0x15962c58b94816b 0xfc01d80b10661 0xfc01d860a8663) (w 0x183e74988688c17 0x12ca308cd2706b1 0x184e34886950a06 0x5dc10a890503cd))) (q (q (w 0x187609b80088c33 0x188618885630bbd 0x26ea31bc0971d11 0xb6c5ed817d081a) (w 0x32e431b46398646 0x18de19183dd0c72 0x259231cc7f305a9 0x18846f8447d88fa)) (q (w 0x230c54c811310d2 0x1fcc2ef463f9c1a 0x158431f86b30c96 0x3b422efc3230e12) (w 0x18e44a4463f9532 0x202431f86371656 0x1c242b085df032e 0x2a6471843238646)))))))) (q (q (q (q (q (q (w 0xc8c33488c3032e 0x65c56443238e86 0x177e4618e311186 0xa0446181130365) (w 0x19a423e86379186 0xefa31cc5df0646 0x129429a859b047a 0x2f94455423d912e)) (q (w 0x11f443e823d04c2 0x177c13583230cd2 0x230c31c86c30d8a 0x12543128140847b) (w 0xe944cb85810afa 0xfd402b81c71a02 0x192c11e8113121e 0x230c31c86b315ea))) (q (q (w 0xc8c334847d0ab6 0x15e2ef826b003a 0x15e02b83230e91 0x2a20e3c00d0c25) (w 0xb62054c0fd0202 0x141a07ec8311c4a 0x155c2fd423d8bb2 0x3740428eb684c3)) (q (w 0x14442ea861481bb 0xe9607389188647 0x117214fc29f0a79 0x23da1dfc43f159e) (w 0xbec1b88ad300c6 0xbd40b88b3880c7 0x63217ac2a50552 0x1bf217dc1711696)))) (q (q (q (w 0x176c06b8033044a 0xbec4fe82f700da 0x1e8c3d887830f1e 0x11c3b7876b1346) (w 0xa345a4837105ea 0x3e447684c91b1e 0xbd64ce83b312d6 0x21f217bc1af13cd)) (q (w 0x3af417ac74305ea 0x22bc49d857885f7 0x35a17dc37105f6 0xbd417d43f58066) (w 0x9a17dc8c305eb 0x1cdc17b402785ea 0x228217bc0270e16 0xdc417b88ad17a2))) (q (q (w 0x1f1217ac02705ea 0x229217bc22f1a42 0x1cdc23ec8af167e 0x11f2013c2fb004e) (w 0x7c444b42fb800e 0xbee39d82fa83e3 0x1bf223ec027117d 0x290447b44a585ee)) (q (w 0x1f140b982070ada 0x1dbc3d887a30dfa 0x13241468931045e 0x2b4c38982531902) (w 0xdc417d847d1cde 0xebc05081b6840f 0x5d413e8ac70816 0x1da43d2862b10fa))))) (q (q (q (q (w 0x17dc3d187c50cc6 0x1ec415285390f66 0x13243ae87850ede 0x8bc3898253051a) (w 0x11f47378c811262 0x1f14031837105f6 0x1ecc2fb87a30dfa 0x1dbc3d882a50a72)) (q (w 0xa34264875d0f0a 0x8bc1b8871304a6 0x320423e8e6f1262 0x9444fb406385f6) (w 0xdc4146834b1b0a 0xec44fb8d8e8143 0x81c06740338066 0x11c01980d717a2))) (q (q (w 0x18c28487b30142 0x1dbc3ca87850f62 0xa94129822f0eba 0x132423e8e6f1262) (w 0x1c17d8c810e26 0xce1b8870b051a 0x18e264828d0949 0xdc438985951902)) (q (w 0xaa417f85f682eb 0x1ec4002817513fa 0x22843ae876f0f0a 0x15ac5e885950892) (w 0x13245d687b3051a 0x9c01987131902 0xfd4112417586e2 0x7ba0dbcd8f12d6)))) (q (q (q (w 0x7be1e283c7044a 0x368c5118bdf1191 0x1bf40db83ab03de 0x1e143d885f700c2) (w 0x1d743b7876b0f2a 0xbf417f8103104a 0xa744fe82a905c2 0x13245d687b3051a)) (q (w 0xdc401987131902 0x35c09281b6840f 0x320414680610dfa 0x5c46ee40d78706) (w 0xa9417e818d0002 0x1de43d180a101ae 0xe0c05f876f0f1e 0x13245d687b3051a))) (q (q (w 0x81c64083710e26 0xdc403187128003 0x5c457540639902 0x18c07c8d850142) (w 0x445080050143 0xdc43d98713040e 0x60ba8033175a 0x35c37e81ef0695)) (q (w 0x1403182a900c2 0x5d41b88c81051a 0x1de43c7838311a6 0x4019889d017e) (w 0x1ecc0504001804e 0x81c1b88713175a 0x18342d2406188fa 0x75417e806504a6)))))) (q (q (q (w 0x2eb414e847d00c2 0xcc3898c810992 0x186000853906e2 0x1bf43e280051185) (w 0x16543b787a3051a 0x2eb43898c810992 0x1603083710066 0x1ec42fb82ff117d)) (q (w 0xaa43ae876f0f0a 0x1842ca800513fa 0x2eb426480010a72 0xa3464087130f66) (w 0x7fa000c02706e2 0x14ea002c6f303ea 0xe7c6be4027886e 0x18622a8c848067))) (q (q (w 0x2c42031c00f0061 0x7c46ea40a1805e 0x7ec0de819a81af 0xf8a07cc41503f2) (w 0x5c601d803d0c22 0x38c06d84a70061 0x20ea06dc215041a 0x26ac4294175897e)) (w 0x2f44432419b9012 0xdbc86310e2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389091381),(2,14352062344685649469470),(3,2089179),(4,981874339568910491),(5,981891931754954907),(7,873801142919995547),(19,13221199957),(20,224855228514332),(25,1139516820879220900),(26,30146615845181663144001649294737274715635636731925),(28,222656339492894),(33,136904701305001),(38,905329640121639065),(39,586854611536437669914335322265),(40,106663500800149),(41,13020446869),(42,119857237680279),(43,76776087826054971146018984),(44,13020446875),(47,1139513522210029631),(48,117110136447129),(49,7527145383217088184475),(50,1144037462735388731),(55,130303403532450),(56,873797844385112213),(57,959370087072440489),(62,139104932937947),(63,1121523315103834265),(67,6107160601),(72,123160269250711),(73,1121523315305275561),(75,89620802109591),(76,107214598766743),(77,100066498166935),(79,139653681725622),(80,112712425496743),(83,29017208394613598349262876),(84,274750365541539848),(85,7181099043),(86,4612231010612853350455),(87,1139540463198019772),(88,123160269275294),(89,8389304397),(90,5050894465311225530973360533987497),(91,2231330007005741147664591721054236),(92,123151544180821),(94,123159933780061),(95,213313645092923),(97,68010047306115776165101704),(99,75264155626141707432009881),(101,75264155626139508274430105),(103,83419239239165634297397269),(104,9150269673678358126647),(107,981901279885688957),(108,15704498268),(109,8670884048183659585691),(110,9500909264435399924644341692013329699552853434391),(111,1148547663124029642),(113,873801142920011931),(114,139104932552885),(116,756665217786380353),(117,10625756950164750401559),(118,986389485746299032),(119,31132533399492327435911186),(121,127558852403371),(124,574474000815793686336643604616),(125,15033131030),(126,8523323608043005337753),(131,105563922063512),(132,119857170538645),(134,1139532216055275683),(136,101167217778845),(137,136903896236219),(138,1121499673590669460),(139,252231819058225183),(144,10625896596390231154716),(145,1270064574820999191),(147,85232664893609171287769109),(149,1144028117692047542),(157,105014300442775),(159,1058472919582498986),(163,8633932013241286017178),(166,53332421304345),(169,16949624572749767407328077944182767640),(179,8264970106869923430552),(183,8523595823),(184,9371810783939551117471),(186,123157382684724),(187,1745058),(189,7181492274),(195,7527118359970660556956),(196,105565331071033),(197,131407411994782),(203,136904634491092),(205,12215058502),(206,846779545894019226),(208,9408897950512796254391),(209,544996034964021289),(210,105564391546937),(213,272379453477218871650753429532),(214,57181517242403),(215,1135030266031145053),(217,864793395251372142),(219,9298140914429096067130),(220,2211015407334069228568577728528436),(223,864783494814695504),(224,8264979114616651776094),(226,257522660815443570194869772306),(227,8707921668563799457955),(229,495454789862694957),(232,58337681405933413941444768),(233,3837386681528814592041),(235,4464575986631069589545),(237,8523702334),(240,9298113881829974696000),(242,869298094726267039),(243,1058449279075770522),(244,9150657044278268182713),(245,864791194214580288),(246,1053937981793280162),(249,8744797139563191902377),(250,60480388137039),(257,128657893859413),(258,7084306412612870471737),(261,70125962633868248935350408),(271,7971197447618642671610539964563486),(275,7315562573),(277,60480119504941),(281,1035937876733050920),(282,14499523686938978713618),(283,1053946229137195179),(286,436899197338787871),(289,436900846270685213),(290,116556621914203),(293,8523227183),(294,4686035980413936533557),(295,1044962121035882659),(302,123151611297824),(303,105565935509676),(304,64382716354890879416344726),(306,589330491615066983857030357167),(307,1148547112629625007),(308,33551639448860288771932188),(309,1121523314298626201),(311,1139539363350618269),(313,107214598815895),(315,7971180115853223924597306828242972),(319,22971951976621062603735068),(320,981890284097888366),(321,1144019870952112191),(323,855784546662342809),(324,4686036001857164673069),(335,414377899056341043),(336,468421095658692678),(339,382836758209134611),(345,105559626604608),(353,959367338091905177),(359,70124486763725866201800840),(361,6752323574330410852500),(362,64079857656638373778096279),(366,1769956439361036347),(369,139653413290166),(370,8265006136216094154808),(372,1044962121841442999),(373,684600475983249473),(378,1121512863836889141),(379,4021836106215918444572),(384,3837215523849904619545),(401,53332488708175),(403,1121523314298642585),(407,119687751670344212768243742),(408,1148544913606402223),(409,1044962119492493475),(413,83569394016311),(415,2089050),(417,1032282),(419,13020446871),(424,842268249215500451),(425,16644636777),(426,12175328522440708546626),(438,54833230954619144962346188573440950318),(439,1058472919313989790),(443,292763116193030185),(445,6693504686254801415542853827993619),(449,68725181423645),(450,22971952030670855738851356),(451,9371761225099646058588),(453,4464575976736203137065),(454,6715425524851822485542),(456,1035937878343663680),(459,68010268680586249377489056),(462,106115020071065),(466,986394433884217503),(468,16980582526),(475,1787985681344512018),(479,30830486434561701509111874),(480,572010485097439291),(487,4095641090313740042270),(488,1139541563380555949),(496,68010047306142167665787016),(497,76773873942032803559751850),(501,8523669595),(505,54833230954618237788357117338695614482),(507,15906717853),(509,9408852910115858587817),(510,127558852608166),(513,38387453524888386267643969),(519,2576175533993429225342048097722412),(520,9371927890719908044893),(521,68010268698597898839400601),(523,69825095802911),(524,1144028117692047546),(527,869297544702009494),(532,97318457401512),(533,69521499669989694628413505),(534,13624737989),(536,8781708644858772078762),(541,1135026961388634207),(547,1121523866067722409),(549,9371927890719908274269),(551,8523333679),(552,614085967448973804700899147924),(559,129758144356522),(563,1144052858850607207),(564,495455339820146730),(567,414377900398682183),(568,8523309103),(570,3837283095438514528281),(571,1135019818925662394),(573,1040445327000658083),(576,959378883769442473),(577,15704498236),(578,1058473471284469929),(579,855784545655677080),(580,628944270677750327683830890659),(581,1044962120566096035),(584,8523323609692205654185),(585,140202833862830),(590,1062978717763453100),(592,8671014676764122488990),(597,10134478939),(602,9408979009807859679388),(606,846777347407585433),(614,3579033177607826284603),(616,81922005622869),(617,69825095802939),(618,9371900854832250650687),(620,7600927854263769874585),(626,59380608000079),(627,69521499751087478504882278),(628,3763473600595984924690),(631,873797844385079445),(632,6510010399),(633,909391),(634,1071986469458665679),(635,15034097867),(636,1035933479894769758),(637,15704514622),(638,1135030266030424159),(642,50033483948105),(647,69520614190254158999502884),(649,309508586679025420711510655004),(651,69825498619981),(654,571989592027619353),(655,8265006138417130242111),(658,14315105791298295660616),(659,70125962651884296712274056),(660,1148546563276267675),(661,14647178719716587266089),(664,69825498677279),(665,8523358255),(666,8523358239),(667,14631469219),(672,1040435979809530006),(676,3800475174583698645014),(682,4058747601066339524649),(684,572014334193713231),(689,9187518980838741270680),(690,68725987041353),(691,14831755284),(692,1040415),(699,123153691680859),(700,1744986),(703,68725584076829),(708,794719),(717,105565331120219),(718,68726725288013),(719,314474552489445781036144640044),(723,959370087005331609),(724,128658296528990),(727,69825498456095),(729,8707921675711229157559),(734,123709890928812),(735,139103322218668),(738,139103053717676),(739,7084360464604894593083),(741,127558852665510),(742,76170997614364108692889770),(743,67706930267897632922255398),(752,1139540462862434485),(753,215511728971806),(756,436899747496927253),(757,8523571279),(758,77077544288008006911967382),(759,16711901371),(761,1071983718397567145),(766,69822882502625414641688712),(767,16712024175),(768,16644374633),(769,139653010940122),(770,15705358447),(771,7121289991998519304344),(772,16711688318),(773,139652943790255),(775,139650460352565),(776,927844889882189994),(777,8707921668563799654570),(780,8781708642108717629594),(782,981889733067243675),(784,75264155621636458402873496),(785,1135019818925662388),(793,13624737991),(795,9372067502312786411630),(826,15905824828),(829,12886278193),(830,90069069184355891866329122),(831,59380809392202),(853,16913375466),(854,127558852665547),(867,128658296529007),(868,1751970081485447198),(871,1139539913106489500),(872,38085258972482823352860702),(880,571992890495352857),(899,616564567167862796102271443080),(906,83569393803297),(916,864783494814728296),(935,3800475159739217780754),(936,213859441066002),(937,216058464321554),(939,218257487577106),(941,222655534088210),(942,220457182003228),(943,224855362748446),(946,3252489),(947,27203708975719462916685852),(948,216059135492124),(949,217708402933788),(950,220457316237342),(951,222656205258780),(952,14905446649199556313122),(953,213860246470686),(954,130857454583910),(955,217708537167902),(958,869297544769216676),(961,3252501),(963,1541641414099589639752234892959762),(965,23576045938027306682605586),(966,3350807),(968,3219739),(975,3219749),(976,3252517),(981,292768064666533935),(982,3219787),(1001,1053947878135816286),(1010,1008911880922791996),(1013,292766965087789097),(1015,4575283480918569091100),(1019,828761848514101396),(1021,756688308402659385),(1022,810731503931039785),(1023,864791194214801465),(1030,70730425489626317391216734),(1032,855784546259722390),(1034,2190757758042471220737805658890268),(1035,819747501359702073),(1045,495454789862793289),(1048,1040435979876753583),(1056,864791195288543289),(1079,1053968770065154216),(1114,1071985916682657955),(1122,69827377717307),(1128,12027736546106405306390),(1131,112161730027669),(1132,16644882537),(1139,215509513912350),(1142,68726725025845),(1143,69826370822199),(1144,869299194237984922),(1145,139104127639708),(1146,158883859677202),(1148,1062978719374139562),(1151,2878034374362090684444),(1152,140203773485214),(1154,1071985916615409820),(1155,139101912670395),(1156,1139541013624758459),(1157,139103053766828),(1159,1794210),(1161,23576857711881583510011934),(1163,131405465313438),(1165,100063678767145),(1166,9999974485),(1167,140201558532283),(1173,17047486534),(1174,1071985917487964323),(1175,112163139592373),(1178,6912958543),(1179,179775386009630),(1181,68725987041340),(1182,1121515067961417897),(1185,69825498669118),(1186,1148524020402397338),(1187,68725651284027),(1188,1121500773102297238),(1189,1139515171880214682),(1190,2576106208444534757723646439161880),(1191,8523472958),(1192,8523669566),(1193,69825498570784),(1195,8523620414),(1196,1148521271623344282),(1198,869297544769233046),(1199,1148524020133961878),(1203,53332488708122),(1204,53332622778400),(1206,495453140528414793),(1207,1035937873579065442),(1209,23576414949485369715179550),(1211,69825297129527),(1213,17047568495),(1214,130857454854183),(1216,69825498406967),(1217,436900847008833565),(1218,53332488708128),(1220,8781695141206379839646),(1221,1139516820946329748),(1223,2693476858882863341588),(1224,13423149161),(1225,869299193969451174),(1228,32342123319906909152313362),(1229,29319329160039565273341980),(1230,68725651284021),(1231,6912983113),(1233,213310356422684),(1234,544971292999589924),(1235,46733808017433),(1236,292764765124861984),(1239,30830043577578349324943378),(1242,572015983528304678),(1243,486445940870815792),(1244,495455339618771017),(1245,1121499673590669476),(1246,68725986992148),(1248,8265006136216093392916),(1251,1071983718196240547),(1254,8523702366),(1255,53332421550160),(1256,495455339618508841),(1257,6308683801),(1259,31435871632024308505976840),(1260,53332622934089),(1266,8523669598),(1269,6912811030),(1270,1121523313560445097),(1272,105561639993403),(1276,486445939729899561),(1277,65288783480752204265234568),(1282,140201558532279),(1285,292766415130648614),(1292,8523276319),(1293,68725987065885),(1294,1040435979809480854),(1295,864791192536858683),(1297,1040435979876753577),(1298,279255616248537126),(1299,1058450378654703779),(1300,69826371133531),(1301,495453140528062499),(1302,855786745685713044),(1303,68726725288027),(1304,855787295844130979),(1306,8634085149369223168093),(1308,1062978717293699247),(1310,8523571270),(1311,113263322398919),(1314,69825498374175),(1315,499930348655099951),(1317,136903694680169),(1318,1067481766225600674),(1319,9335110970919355900075),(1320,1139539911093215405),(1321,122608164495519),(1322,981901275522916436),(1329,6912761906),(1330,9335043405377388781716),(1334,106115154305177),(1335,9150657044279408787622),(1336,98964435861563),(1338,12215287859),(1339,15704498285),(1343,1004407182790664358),(1344,7600900822769125843102),(1345,76473302901279506403074196),(1346,69825297080375),(1347,864793395251372126),(1348,1053944579600932958),(1352,4464440855001540362265),(1356,139653010899039),(1357,105565599555647),(1360,232760233326073101004384354322),(1361,680074331736408072),(1362,1071983718196240559),(1363,15034171487),(1364,1008926177526276180),(1365,240188780772613881245879959575),(1366,22971951954095916701679640),(1367,53332622811168),(1368,1270046982970499095),(1370,6577152053),(1371,2804229396314603143186),(1373,104465954168855),(1375,572014332649791529),(1376,70125556787483129102762137),(1378,571989592027619350),(1379,292768064599400489),(1381,1148518522038804630),(1382,436884902009708569),(1386,544971293200973865),(1388,436900847008981065),(1389,7181197362),(1390,436899197338689561),(1394,97314161885264),(1396,31434764786843090300485657),(1398,3136239257296285614109),(1399,1765463286167887918),(1401,3578961116714783645727),(1402,15704514671),(1405,69825498677327),(1407,50583239565331),(1409,563003285439995957),(1410,92367097372725),(1411,4631060530),(1412,1765463285496799278),(1414,113262651236535),(1416,102266125508775),(1419,181974409265182),(1421,1035926878865449012),(1422,16980582464),(1423,869297544567750809),(1424,8523669583),(1425,1040437629546848425),(1426,1040463),(1428,69825297129531),(1429,1121500773102297254),(1430,6308454419),(1432,6308405267),(1433,1765480880367058974),(1434,1765480879226208286),(1435,1148521271623344298),(1437,283757564930498568),(1438,23576414872910430543773720),(1442,38388006895683750760767516),(1443,12027736557651680100423),(1446,71939756799770771094724658),(1447,544964694721716244),(1449,109957673107548),(1451,563010433540530217),(1452,139653010858079),(1453,105565599539308),(1454,436884902143926297),(1455,8389140525),(1456,8389091373),(1457,563007133395034153),(1458,68725651234845),(1459,68725986779165),(1461,8781708618463646974000),(1462,117570913942362951726284822),(1463,4611978783192714027033),(1464,544996033420599337),(1465,8744810636617775857818),(1467,139101912670389),(1468,3800349060048760324114),(1469,16912187452),(1473,58035302102285563032125462),(1474,631420149132809441467375648930),(1475,1008922871206739988),(1477,31435871591491361634066468),(1479,1062978720179380399),(1480,571987942693027887),(1481,1148547113099509926),(1482,53332488708169),(1483,8523620431),(1485,50583239630877),(1486,5704753181),(1487,382841706615603229),(1488,5704917069),(1491,869299194237984938),(1494,8389042221),(1495,495455339618771023),(1496,571987942693027871),(1500,35737819324447),(1501,1040437629076971670),(1502,562999986905161781),(1503,1148547110146531482),(1504,9372022455321329320094),(1505,8707921675158453280930),(1509,292768064398008357),(1511,68725584338964),(1512,68725584339004),(1513,1139513522209980564),(1514,218257487749171),(1516,270246767524896803),(1517,8486331036854419472534),(1521,6510305302),(1522,8523571262),(1523,314474552046647362073450242092),(1524,8523571222),(1525,69826169856062),(1527,6510305350),(1528,56631359135817),(1529,8523702363),(1530,10403119255),(1531,9298212978621948969053),(1532,1040437629345521833),(1533,647190),(1534,71334925383000922126885060),(1535,69825498677328),(1536,69826370871327),(1537,9187325324954648723604),(1538,123158724853852),(1539,102266259726501),(1540,7527140881267734954138),(1541,8523726939),(1542,130305551278274),(1543,6308798531),(1544,2878034384807786692636),(1545,954864288220348568),(1553,15906611389),(1554,136901614280841),(1555,1008908583193346175),(1556,12027849149292906872898),(1557,112162871140533),(1559,1062978718233223331),(1561,1139515171880214698),(1563,436900847076155469),(1564,2398355985748245864473),(1566,76472675157977213887299640),(1571,68726725025851),(1572,8523276335),(1575,8781708593723964358747),(1577,17046552638),(1579,68725181620297),(1581,68725181521949),(1583,846777897163497635),(1584,68009936495060139323367560),(1585,572010485097439287),(1586,94569275646117),(1588,6641602579141110317219),(1589,59929893904416),(1590,490928097269751840),(1594,855785096552456355),(1595,959370086870974617),(1596,1071986469458370723),(1597,1139540462862295221),(1598,11476992165),(1599,3837197517698202148902),(1601,1035888394414866470),(1604,1148520721666203814),(1605,8523702369),(1606,572025878663094352),(1607,563003285842698299),(1608,103366442524693),(1609,571989592027619366),(1610,1148524020133961894),(1612,8560329686730864517286),(1613,130855440719981),(1620,1071984270166646959),(1621,70126220762172394527023240),(1622,869299193969500329),(1624,16040845503),(1626,68726725238869),(1627,1148544913472209071),(1628,107212988154007),(1630,932356736383549611),(1631,119860459299015),(1632,8523669601),(1633,860289794953273506),(1636,436899747497254937),(1637,9298226471827102138524),(1638,1148539963388158127),(1640,1139541563380416668),(1642,9298154414233064259749),(1646,292766964684890131),(1648,1144052858447953982),(1651,32946032777861764011687964),(1652,1148544912465576102),(1654,959370086870974621),(1657,1139510223138218132),(1658,1058459173606678686),(1660,1148544913472151727),(1662,1121513418693992617),(1664,1071985917487956135),(1665,918840439003775129),(1666,1148548761762881719),(1668,1148519072331587750),(1670,97318457376933),(1674,1148547112495603902),(1675,12175729348854992699467),(1677,1040432131384615062),(1679,1040435979809628329),(1681,70126220802706441380372646),(1683,113262516986039),(1685,100616455241785),(1688,1008898683628757088),(1689,16913350716),(1690,1148548761964175519),(1695,1148547113099706558),(1697,12215083159),(1699,102815747006615),(1700,1787985683558973458),(1701,32946106618881253572853788),(1702,32946217245302501107204124),(1704,126458870620222),(1705,68010268698602297288630432),(1706,1144052858850607199),(1707,1139540462862434491),(1708,123159530414173),(1709,8633923006041897058458),(1711,15033426015),(1712,17047486559),(1713,123709890977964),(1719,15705358435),(1720,1144042963648446502),(1723,959372836119945369),(1724,1144042963649233000),(1726,869298094457921700),(1728,77078319276469324007325879),(1733,16913350765),(1734,129758144225455),(1736,138554170147002),(1737,105565196886077),(1738,7121267470700773654676),(1739,8080547705979137245346),(1740,846776247090618516),(1741,855784546259771547),(1742,959373385405841557),(1743,100067638714425),(1744,106663500767381),(1749,102266662355071),(1751,100065759666233),(1753,1058450378587398298),(1755,255045571884759093871313739806),(1756,14227832900),(1759,105565599539292),(1761,1035927980054724702),(1762,824258248618221716),(1763,824258248953856148),(1765,60480119693379),(1766,486447590540845097),(1767,873798943896707223),(1769,1062978718233223341),(1770,105565196886108),(1771,1144052852273807452),(1772,1121502422705283220),(1775,105565600006207),(1776,8707921675710759395486),(1777,8633941019887630368831),(1778,102266796236894),(1780,846777347407683748),(1791,927847638459932822),(1793,2804229396314603225116),(1794,16040058974),(1796,864793395251355769),(1797,139654017630367),(1799,102263104979009),(1802,129758144315567),(1804,9298167936026860560442),(1806,563010433742340144),(1807,3800349064997367988247),(1809,1035933475935076411),(1814,959372836052836505),(1815,76775275912596254239293566),(1816,15436079198),(1818,8389304349),(1821,113262651236539),(1822,8707921670214073671853),(1829,954852741670437013),(1830,103366643802266),(1832,15033426023),(1833,15436873855),(1834,1058448727910678691),(1837,7969853728537095381128),(1840,105561505374267),(1846,1139511323186798761),(1848,105565196853305),(1856,123157517164603),(1857,15033426027),(1858,15705309311),(1859,105565599555694),(1861,17046560871),(1866,846777897162866773),(1867,1121515067961319577),(1868,116558635663509),(1870,4686035980413735182361),(1871,17047535713),(1872,17047535840),(1873,1062978718233215141),(1883,17282053276052907027422538470189662226),(1884,1139516820879220884),(1885,544994935049887792),(1887,9408767319731363627158),(1889,17114800252),(1897,12215058526),(1900,1058448727709048926),(1901,1071985918628937915),(1903,136902687924377),(1908,495455339618508847),(1909,2231322577249184265775341052870684),(1914,1053968769528168556),(1916,563009333559468092),(1919,16913375389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70c68f830d1931 0xfe4136826483df 0x19844dc41f18832 0x246c026882483f7) (w 0x9cc04d834683ff 0x26e0b18261027a 0x4f629185ab0c4d 0x1da2103c5870a79)) (q (w 0x2e74673422596c6 0x106a129c0b304a3 0x9861ea835904b6 0x152c33182c503b9) (w 0x98420d881904e2 0xe2443441dd8756 0x230c542872503ba 0x174442981ff009a))) (q (q (w 0x15740b189fb0022 0xc842fa85f90082 0x2a140ee872484cb 0x1c7c572841a83bb) (w 0x96c5b5426d8756 0x9e41c2427184e2 0x1c3c38886f9020a 0x9c420d8d8d0d32)) (q (w 0x1c8c0ed86b310da 0x1d7c3ee851b04da 0x286459280b30cc6 0xffc438881910c6) (w 0x3dc091426d848e 0x87433e8349069e 0x1ec437e803102f2 0x1db401c80750f2a)))) (q (q (q (w 0x3de040894f018a 0x324c1e188ef1762 0x7741368293158a 0x984123856b053a) (w 0x11b44618321125e 0x4f4296860d009a 0x27ec00881630aba 0x214c0ff83210076)) (q (w 0x15740b182650e82 0x324c07b88ee8247 0x230c5628b910786 0x3de2b583210526) (w 0x1f7428d8e350449 0x2cc331875f11ce 0x20644318c49164a 0x3de07b887110e6))) (q (q (w 0x46e497811b074a 0x1c3c34c8e3d14ed 0xd7a0eecd630b0a 0xaf40628c7d1a86) (w 0x77429e889e843b 0x1614190821d00b6 0x46c02085210c4e 0x14b409e892f0e82)) (q (w 0x1340ff88530c1a 0x9942ae812308da 0x2864461411b82c6 0x134236811b01ee) (w 0x14b4306885303fe 0x58c132813d0e82 0x2fa443240f78aba 0x2c1c701411b958a))))) (q (q (q (q (w 0x14ec5b0829306ea 0x21cc2c88bd10166 0x48e45688d51142 0x10ec05fc773017d) (w 0x28641498a851722 0x21945e78870827b 0x224a09ecb25027a 0x16c09e84d517ca)) (q (w 0x48c08d8081018a 0x230426880c48237 0x225c4528be90102 0x58c19088c3018b) (w 0x15744978d7701ee 0x375c12887128247 0x1c4a09ec8d51142 0x6e444941dd84a6))) (q (q (w 0x1c4c38781dd14aa 0xffc062813c8373 0x6e409e40c58672 0x16e4062811a827b) (w 0xc8414e846d0b0a 0x15740b1885303fe 0x1d0409184b901ee 0x2fcc58b836c818b)) (q (w 0x338450c816f0bd6 0x112a0dcc8ab11aa 0x106c09e83ab0e4a 0x46c19c83890372) (w 0x26c190829d07fe 0x104c2e8860b050a 0xbc25c8523018a 0x157407b87410246)))) (q (q (q (w 0x7fc026846d02c6 0x1734544409b90a6 0x301c46184430a86 0x35dc15c898b1a06) (w 0xc842ab80791c5a 0x3de37f8744818b 0x1d7c28b87d706d9 0x218c1e586c30d6e)) (q (w 0x1c840b781c110ca 0x54a08dca850e4a 0x48e4c184f103ae 0x22b420888a110e6) (w 0x2a6408d882f1172 0x22e420883868237 0x1c9463e805e827b 0x46c58f898b027a))) (q (q (w 0xc8404e83ff01ee 0x3854544405f9532 0x110c2a184dd099e 0x38b40628d031186) (w 0x11b402f855700f2 0x26c54c8853009a 0xe6c6bb805e818b 0x214c026846d018a)) (q (w 0x286c4a6405f8136 0x322c5c340c582de 0x3dc02d898a81ef 0x3de04d88c30642) (w 0x1bc43ec84c10a35 0x208c6988b25000a 0x76c1e586b71916 0x3dc2c2871b0d32)))))) (q (q (q (q (q (w 0xe7c42988c308da 0x1645e804d0136 0x3de1cf839d0d9d 0x8340c988f91b2d) (w 0x1f3c22e411b963e 0xe7c1908e94827b 0x22544c0886282a7 0x1c5c485811b02a6)) (q (w 0xe7c00280f70b0a 0x214c04d805f1186 0x28642ee80c4800b 0x10fa062c895113e) (w 0x2ffc29d84231742 0x2bec3b987c70dfa 0x10fa07bcb911762 0x46e29d8b07098e))) (q (q (w 0x1c4c3878e351a95 0x3dc45b8b250166 0x234207bcbb11722 0x2c1c48941538116) (w 0x6e65928a191722 0xa5447382351255 0x1acc76d41c1852e 0xf240208723095e)) (q (w 0x38641d281c1048e 0x14fc26281b90526 0x32445928a1908da 0x3b6448741b99d2a) (w 0x3142ee89811c32 0x6e61ff81b9112a 0xd2c2e880cd0b05 0x386414983c3150a)))) (q (q (q (w 0xa4c43841d78b0a 0x75c062871301ee 0xd8c49783890952 0x6e61ff846d0372) (w 0xd8c1c4871310e1 0x1c9406c8d5483af 0x21a463e83590756 0x14f402d81d7057a)) (q (w 0xffc06280f70526 0x1dfc03581c0818b 0xa7439186cb0d92 0x8d207bc297013a) (w 0x239c2a6877f00d6 0x3dc1e482c10ee6 0x286404e829d0b46 0x152a07bc297052a))) (q (q (w 0x7062ee89570582 0x70444a80f7116d 0x1d5a07bcbf7164a 0x1d7c3bb87cf02a6) (w 0x1bf459286310c52 0x3dc56d8b911432 0x140dc80c517ee 0xc8404e846d1186)) (q (w 0x26c42981ff009a 0x1602f852d00be 0x150c2c2836316f5 0x262c6bb892f0886) (w 0x17e03c83210aae 0x20b444f8123116d 0x13f404dc1af1156 0x3160d781b70e26))))) (q (q (q (q (w 0x2aac3e4811b1129 0x3de2a586a10052 0x46e01487c90235 0x1c3c5b0837501ed) (w 0x31414981af0136 0x46c554409b8672 0x1c3c5b083750d42 0xa4c062809b09fa)) (q (w 0x1c3a04dc1af0672 0xffc554871304a6 0x13f400381af053a 0x96c21440c5800e) (w 0x106c0a1825c81ef 0xe241ec835901ee 0xffc04d80c510d2 0x11b439d8007035e))) (q (q (w 0x17c0268321013a 0x1439a8853000a 0x17e33684a0800b 0xe2a04dca0505ad) (w 0x4ec16b40c588ae 0x133c0e3411b85b6 0xacc43d4123985e 0x22417782cc8277)) (q (w 0x28640b7877682a7 0x298c37e862d0eae 0x6de57f8b210516 0xbc40d1852b065d) (w 0x373c5ed41b98df6 0x7060c98195061e 0x232a0ebc6c11dd1 0x26d20eec5ff0d6e)))) (q (q (q (w 0x7fe35e86f30492 0x41411184bb0ed1 0x19fc23487110e1e 0x254409688e70d7a) (w 0x7fe4e6865503fe 0x7fc35e84e50e41 0x18441241ff8caa 0x87618283031012)) (q (w 0x150a111cad51049 0xbac45742258aae 0x1de03b8118846b 0x19844b4899b136d) (w 0x9263b98524848f 0x9460bb81c907f9 0x214a129c007154d 0x1b5434b425b8676))) (q (q (w 0x9862b1817684bb 0x9961f4848712b1 0xaea136c1911b8d 0x4340bb427180de) (w 0x9ce35e89d0821b 0x2da142c44317f9 0x37205bc14f0292 0x8540bb40dd810e)) (q (w 0xfc01d80b08517 0x72410a8c688163 0x3942d981770d52 0xace1068c028553) (w 0xae61be8c6d0e21 0x7e2160c6bd0aa9 0x348a0fbc1f70476 0x35820fcc3130386))))))) (q (q (q (q (q (q (w 0x32e46d0423b84a6 0x2564084894884a7 0xdac08a886907d2 0x42c02a410986c6) (w 0xb161f488b4822b 0x65a166c17d039d 0x6ec72a42ef8086 0x105c0b788e685f7)) (q (w 0xc4e39e88c085fb 0x7aa087c10f02d5 0x22bc2cc823b133a 0xcbe631885283d7) (w 0xcee401814d1091 0x230c4528edf065e 0x3a646ec432f915e 0x37921a4c8f10712))) (q (q (w 0x20f21a7c8c30bae 0x1c941d5834f0692 0x14e445285d7065e 0xcbe76f88af1186) (w 0xcbc0898e8110d1 0x2c0c197c5391186 0x7aa1a4c869115e 0x6dc45d41eb9dbe)) (q (w 0x175c197859910a6 0x14e41a48113114a 0xd6a0dbc8af1186 0x118423f80e301f2) (w 0x1c8476c86b30c92 0x3a1402f870907ae 0xcbc14e866f065a 0xd2408988a50bae)))) (q (q (q (w 0x6dc45788c30a72 0x192207cc32f03d6 0x84c0e641b79c0a 0x3b64359864b0862) (w 0x6dc23184610e42 0x3a1402b8c270226 0x230c38585390476 0x38c207cc66901f2)) (q (w 0x14e40cb88a50bae 0x3e607c88af1186 0x21a40dbc23b1509 0x230c42985390226) (w 0x22242078852839b 0x1664389870f0462 0x73445280f91186 0x3d406a40f9915e))) (q (q (w 0xb544a440f5808e 0xc4439285630756 0x142c2868c8c839b 0x229430184ad08ca) (w 0x3f40e4890f1b9e 0x1acc57a89491656 0x73439287210756 0xc4411d88af1186)) (q (w 0x73629c8ea101f2 0x3a840e6866b03dd 0x172c58641cd81f2 0x1d244c9866b0386) (w 0x22920f5c70b0386 0x7346ea42d58956 0x2572196c8af0b32 0x229419683170956))))) (q (q (q (q (w 0x7340f58dab0226 0x3e629c88c301f2 0x3a7a0e6c3ab1aa1 0x25ca07cc8af01f2) (w 0x15bc2b8812509da 0x496392872102de 0x3e40038bd11149 0x1c084887c83d7)) (q (w 0x7ac07c87391b26 0x22946c98bd08213 0x3e439c800703d7 0xcb62cc8dbe862f) (w 0x21f205ac66b0169 0x26f4457432f8e2a 0xca474b87f700b6 0x1c18b85370ac2))) (q (q (w 0x36821a4c53901f2 0x43c74c81410132 0x16641b187128133 0xd6404c82b2821f) (w 0x22bc1a4810f14a6 0xc5c29b87390212 0x1041f68539000e 0x3e410186db0db2)) (q (w 0x32fc383820a8133 0x834120869309ee 0x300c15d8c25005e 0x14ec02d8437056e) (w 0x14e429b810f0a7a 0x3e400388af0b32 0x2661018099062e 0x8ec457859916a5)))) (q (q (q (w 0x1ce407c40998132 0x22bc04c832c81f3 0x18741af409981f2 0x426513821501f3) (w 0x15a087ce9903cd 0x3bfc6654057927a 0x14e408981ea8407 0x1c2c29c855b00ae)) (q (w 0x2643a180990e6e 0x82e3a1809883d7 0x1cdc4618e9d10f9 0x183c74b88090132) (w 0x156c0f5820b10d2 0x15c41e80990e6e 0x14e404c87370ab6 0x1e4406a40578e16))) (q (q (w 0x179c59282fd0ae2 0x14e417a886883d7 0x44c06b420b907a 0x2643a185390416) (w 0x57404a80c881af 0x1cdc29c8636812b 0x1acc5a640c98132 0x26439b82830192)) (q (w 0x14e408988690526 0x27c2064c85310fa 0x44c43480c915ea 0x26439b85391186) (w 0x5762cd88a48193 0x26439b88c30192 0x11602282c88193 0x7c448781c91655)))))) (q (q (q (q (q (w 0x18842af809483e3 0x84188873703e2 0x29dc57a80e8812b 0x44c17780951322) (w 0x1cdc4618539032e 0x32406b80570132 0x15c5f288a480af 0x26439b88c310fa)) (q (w 0x1cdc5f488c280af 0x44c54d40958132 0xb640408095114a 0x230c29c80570756) (w 0x32418880990e6e 0x15e04c874301ae 0xa2204ac3ab17c9 0x1ab451f409984f6))) (q (q (w 0x35e02b88968193 0x2292074ca7711d9 0x65e461852d07d6 0x8545138623038d) (w 0x12642c7856e8417 0xe241e981d08513 0x2ba20e8c163061e 0x55420542b3860e)) (q (w 0xb265fa835c82ab 0x47e202811f0815 0xb1a177c6ed0bc6 0x812163c1b1076a) (w 0x2d146a642058ff6 0x286c30a870f0e26 0xc5e2c589d885eb 0xcb627986bb11cd)))) (q (q (q (w 0xd262988afb12e5 0x1a447058503122d 0x15c460434f8d2a 0x2c9405988fe86bb) (w 0x7d627981f486db 0xe121bac11506b1 0x124c3a643878202 0x2fe23880be8717)) (q (w 0x106c0b381311bfd 0x1d9a098c30b161a 0x1a0c31784bb09d6 0x32f403141678d02) (w 0x83406d80410946 0xc5407e40638426 0x45608a836081b7 0x3a645e9439d8c22))) (q (q (w 0x19021d2c30f1296 0x2c9422b896d1b6e 0x9f40c643b58d7a 0x3fc3a8840b0f3a) (w 0xa4429f853d0872 0x2bb403482ab051e 0x8e17c802306f2 0x4e417cc10b0011)) (q (w 0x33b209cca271b66 0x28721e1c8f30e32 0xc2c16b43c58102 0xe043518ef88793) (w 0xf561ec8d3e8703 0x15321ebc2910ead 0x2bb43f743f58a92 0x8342e243f9845e))))) (q (q (q (q (w 0x103e38d840b86b2 0x186c34c85850e35 0x2b341b184cd0df2 0x104613e815116ba) (w 0xb6220ac0791b31 0xfa425e895900aa 0x198c0ef4419861e 0x108e0d486d083bf)) (q (w 0x61e5bb84bd030d 0x1672022c0490089 0x2abc4d1404998d6 0xa4437e44299436) (w 0x1afc5d7429196f2 0xde415244378caa 0x2abc30b89a30206 0x10ee35d8ee886f3))) (q (q (w 0x1a441f185030c21 0xaa21f1ca390d2a 0x3e41ac42a98086 0x17fc60588a481f3) (w 0x11262ff8c0a887f 0x22942eb85ff0e41 0x2302225c8af1186 0x2f94461445581ae)) (q (w 0x3224234c3ab08cb 0x44c45281c313da 0x73416c447d8636 0x44c46182d50636) (w 0x1c2c189847d0e62 0x25416c41cd88aa 0x1cc438188c30956 0xb7a16ac113114a)))) (q (q (q (w 0xc6e2198645068e 0x10ce1d583e908c9 0x301223ec113114a 0x44c38e8a99017a) (w 0x5aa05ec70b0626 0xd1c1ad81410732 0x19244c4846101c6 0x1c1429340e39952)) (q (w 0x7416c82df0c8e 0xc9c07186d5039a 0x1cc430188c3017a 0xb54089853708fa) (w 0x12ac39f870b0626 0x44c45287311186 0x38e54c8726817b 0x50618e86bd09cd))) (q (q (w 0xfc109839d05b2 0x5ae0e68113039e 0x1c840b5814105ad 0x44c39888c31532) (w 0x10cc385831301ca 0x2f429b8113114a 0x10fc46140bd8226 0x115405e81130e62)) (q (w 0x5dc6658108817b 0x302c0ee85b31dfe 0x1c2c45280bd0dfe 0x1a642d98a7681cb) (w 0xfac4614109817a 0x22940b5c8bb0283 0x3bfc48280f8839b 0x7742d9828b02ee)))))))) (q (q (q (q (q (q (q (w 0xc4452589d10d66 0x21f4084882501ca 0x15443a181cd0126 0x1c2c46180bd0dfe) (w 0x24c38587488127 0xafc19c812481cb 0x22bc2c583ff1186 0x39404988a51532)) (q (w 0x22ec32c88248127 0x6ec5ac8ed91ae2 0x230c05e819f0392 0x16a2072c0930626) (w 0x175c46180f99db2 0xc4c46188a5115e 0x12ac16d41098126 0x49646182510e06))) (q (q (w 0xf94079839d1021 0x39433484890b96 0x24c46081090552 0x22940848125017a) (w 0x2f40bb80e5017a 0x39651788ae8127 0x229446080f394ee 0x28c2084c0930e6e)) (q (w 0x42208ac181022a 0x2f2084c0930e62 0x332c105412582ee 0x42c6a38949039b) (w 0x289c6d982151202 0x1cc40848125058a 0x24e04983e90e72 0x426015810b1709)))) (q (q (q (w 0x24e049852d0179 0x2f0205ec6811179 0x154431341259202 0x4941f68c5283bb) (w 0x79c1c986190d66 0x82e1d5809302ee 0xe246ec81e700a5 0x48a105c52f0416)) (q (w 0x80a091c2151846 0x5dc0f389090416 0x80e0bb81e7081a 0x4cc46181dd01c5) (w 0x1acc6588041123e 0x31e46c6845f0996 0x48c10181c7185e 0x14b40bb821503ce))) (q (q (w 0x1cc477f40e38756 0x24c09284310256 0x18740168613026e 0x38c1ab852d0a5e) (w 0x49439f8efe824b 0x14b430e802d0c26 0x5dc071852f06ae 0xb445a8176805b)) (q (w 0x4965ca888881c7 0x36cc513810b0399 0x135c2658c2e8257 0x189c3a1812b1856) (w 0x48c09c85510e7a 0x289c0858009025e 0xb40bb8db30a5a 0x30bc24b85748247))))) (q (q (q (q (w 0x14b44528db3019a 0xb40bb81230476 0x289c46083630cea 0x230a016c02d02ee) (w 0xb439f87310502 0x24c07186b30a5a 0x24c0ae88c2805b 0x38e39f87310226)) (q (w 0xb408987311531 0x230c4bb8b1c8227 0x1cc4089809310a6 0x21dc2c3887a8127) (w 0x24c01684548227 0x15c01688968127 0x2302016c0930626 0x24e44b805701c6))) (q (q (w 0x10fa071c0f31149 0xb439b88c30bde 0x230401680e28247 0x24e049852d0246) (w 0xb4049807d0895 0xb604987310246 0x7b2049c0571d85 0x4ec1c840e382fe)) (q (w 0x225c39f835c8247 0x14b426988a48257 0xb443487371186 0x35c189412f90fa) (w 0x4be45780d7825e 0x98409785891da5 0x31c03f80ca8267 0x31e016813300ff)))) (q (q (q (w 0x1fe016807f04c1 0xb44348311143d 0x32e461812f0b12 0x287a099c0d70e91) (w 0x1624016886901da 0x1c06588c3025e 0x230c0168a8681db 0x4e60978589000e)) (q (w 0x843808e5b050d 0x1f402182e903e2 0x3b4135813908aa 0x31c01680070196) (w 0x3a8c1d089ba80fb 0x13bc4798435093a 0xca401687f700ea 0x229429b84490086))) (q (q (w 0x1cc446180c700fa 0x21a439888c3143e 0x32e0978589005a 0x32c2c482eb10f9) (w 0x1f4452812f0b0e 0x1cc41e088c28197 0xb443480cb10ee 0x31c03e88a5025e)) (q (w 0x3b64a388768197 0x32c46081af00ae 0xb443480c700fa 0x53c4cd407d81ae) (w 0x162c0168dbe818f 0x23040978007114a 0x159409740cb8266 0x4bc2ee84f88267)))))) (q (q (q (q (q (w 0x32c39888c300fa 0x3b4434407d805a 0x22ea065c057005a 0x162c53840ed97e2) (w 0x1f409787311182 0xb44348007114a 0x35c03e80648273 0x4e40aec02d10d2)) (q (w 0xb44a388688273 0x1cc4460812f0b16 0x22ea0e3c007114a 0x23020e6c1390086) (w 0xb443487310002 0x230c2ee8e2283bb 0x4e4021812f03ba 0x255a0eec02d10d2))) (q (q (w 0x4cc76141ed8766 0x100a099c007114a 0x146409988c31636 0x20d40ba88370cae) (w 0x33f402181cd03ba 0x1f409780d70272 0x1f422385c68267 0x230c01688690cd2)) (q (w 0x1cc44618a991652 0x35c2b5802d10d2 0x1f609980cb1182 0x6bc08981ed0751) (w 0x4cc09780d700fa 0x1f62b5802d10d2 0x2294003804302b9 0x2d40ae407d80fa)))) (q (q (q (w 0x4cc06b807d0126 0xea203ec133112e 0xb443485891c46 0x15c460807d025e) (w 0x21a202bc133112e 0x214c097802d1302 0x71c461405780ae 0x4ac02bc87d00ae)) (q (w 0x24e39c805680fb 0x1d0c46080011075 0x15c01688690e7e 0x21a4000883e816b) (w 0x230405a8cc1005a 0x15c30480570e7e 0x32e5428868816b 0x183a06bc23b005a))) (q (q (w 0x15c016883d0e72 0x230c06b88528227 0x44c39c80430e86 0x3942021c0b500ae) (w 0x24c46180570e86 0x15c3a1823a8127 0x24e04988ba816b 0x1f4049807f0085)) (q (w 0xb405a80ca8087 0x15c304804310a6 0xb41c58d3e805b 0x1a44031868e8087) (w 0xd6417c836080af 0x15203ecd4700c7 0x1560a382190056 0x230403fccb5112d))))) (q (q (q (q (w 0x1c45280939b16 0x32e291848e816b 0x2d206bc02d117d 0x2d61f48a1d02ee) (w 0x604031852906c1 0xb7c00380b5039e 0x424005406387d2 0x6ec0a3852900b2)) (q (w 0x1c16f80630386 0x1541ba406387d2 0xd8c6994055828e 0x362c6b780bc816b) (w 0x17442a540bd8d66 0x2a0467480bd1a0a 0x7f40bf8081026a 0x18c02a811500fa))) (q (q (w 0xd6a02ac00707d2 0x1561f48055016a 0x83c45281770125 0x1c01f83e9073a) (w 0x42c005403f80aa 0x98c1ac836100b2 0xec01f82df1596 0xfe1f4800700aa)) (q (w 0x1564578a2f1181 0x1ffc42c80d11105 0x3243244059805a 0x1f601688d880c7) (w 0x19da049c02d0ce5 0xb433840b5805a 0x326016874c817b 0x1d2a068c02d0e89)))) (q (q (q (w 0xb43a34109805a 0x44e01683368217 0x29ba08ac02d0669 0xb40f4412b805a) (w 0x4ce0168d80825f 0xd4a09cc02d0c01 0xb42284147805a 0x7dc12f8a22805b)) (q (w 0x57633681c30bfa 0x5720d7c5831149 0x367c06b415d8036 0x30e2a980c2838f) (w 0xe5a0e6c54f07c1 0xc3416741cf8a9e 0x7a633681f883bb 0x61a06dcb0d01b5))) (q (q (w 0xf6c6564187861e 0x74e32c81d283db 0x11d20b8c1e502e1 0xc1c4c741e58cce) (w 0x7de33382b283e3 0x35a003c0070831 0x25bc06b41f99c12 0x80e18a84d883fb)) (q (w 0xd2105c59106f5 0x243c45240358b22 0x84e25488a4841f 0x229210cc4b11149) (w 0x16b4452423b895e 0x9862fa88a484bf 0x2292135c5f91149 0x160445242818b6a))))))) (q (q (q (q (q (q (w 0x39e07388a48517 0x2292070c0e11149 0x16dc45242a98af6 0xb3e2d888a48567) (w 0x12ca16ac56b096d 0x15ac29b42e98ad6 0x2e2b5800a85d7 0x1722004c56b0011)) (q (w 0x1a6c0ff42f98ad6 0x15e63c805683ff 0x9ca188c02f14c9 0x1644e042738cb2) (w 0x1bcc26186f680b3 0x23604681b88627 0xa242b88047156d 0x18c4317853d0a76))) (q (q (w 0x6e65988786808f 0x313a063c0c70c35 0xd142b942898b22 0x3aea18ac6fb0d0a) (w 0x30f2063c519018e 0x205477586d104b2 0x2b6438e8bef08a6 0x161428c8243067e)) (q (w 0x19844b4814913b2 0x53c13480b684b3 0x7ea05bc69f0d3a 0x146412182470d72) (w 0x23c596857083f7 0x138c22e87cf0f1a 0x90e2e88288811f 0x35a123c4850085)))) (q (q (q (w 0x2304730887d0446 0x13fc32881c310d2 0x10c0208d050756 0x1cec3998d350926) (w 0x9a634c86d301be 0x324099809112bd 0x5dc01584b48123 0x128c23d8cc30bc2)) (q (w 0x1a4406f85011a2a 0x28453f402b8da6 0xac50281a105d2 0x37c19f8091086a) (w 0x242015c6d30d22 0xac1f480571296 0x1a6406f86d304d2 0x2a94108831a8123))) (q (q (w 0x1a440488ca907de 0x24634c883d0da6 0xd1c16d40a19b16 0x52404741a18236) (w 0x26144e78c0f1006 0x17a42a58bef172a 0x1fdc18788af0ba6 0xafc6dc853d00b6)) (q (w 0x1cd444b80b9112e 0x18d419f80b985d6 0x20f40bb82119a3e 0x8dc0c142698142) (w 0x32dc38d8c7b055a 0x72416b8a7f021a 0x24434c821104d2 0x284399883d0142))))) (q (q (q (q (w 0xd8c2d380b88123 0x22bc5ae88090446 0x18d419f887d104a 0x35c1ef87330756) (w 0x24641e80a10122 0x346c05cc08101f5 0x284399833f0122 0x18146414091907a)) (q (w 0x2f8c04082db033e 0xc3c03e8d6f067e 0x2866c58733115e 0x1a7c34e845b01b9) (w 0x22f445d88091b96 0x174c03e8d6f0c0a 0x22bc0508bef17c6 0x20f419f8d8b0e66))) (q (q (w 0x78c16640a18122 0x2046e282db0182 0xc3c29e854b00b6 0xaec1868c7c81bb) (w 0x30cc4a58e99056e 0x38c0b84211872a 0x393407142238076 0x24277423786be)) (q (w 0x175c17a42698016 0x1a7c34e89a2859b 0xc6e74c823685eb 0x31ea18ecbe717d5) (w 0x984313432784be 0x30a427989368653 0xcd6605816f0ad2 0xbcc41e80611011)))) (q (q (q (w 0x1a3a179c85305ce 0x79c107423b8476 0x33d409f433781c2 0x2864473413f8082) (w 0x84c0184345964a 0x1b5411d43538d1e 0x31245228b348477 0xd763628b3286af)) (q (w 0x1c8a1bacc2f041d 0xdee624872115de 0x18f431d81b101dd 0x3be5158d491456) (w 0x374c71d82a91811 0xd6a0d8c45f041a 0x2e3c71d804101ce 0x3672154c3890476))) (q (q (w 0x52c608438b98be 0xe460e4811a8297 0x18408dc1bb0235 0xc14404439782ee) (w 0x87443e430590fa 0x110c112421d81ae 0xe7608d8176844b 0xea605a848b0331)) (q (w 0x37e06f86d300c5 0xf0615b81910229 0x1b3c03d83db8576 0xf962178c0c87c3) (w 0x98c526402d805a 0x99459b83e91462 0x88c005857884c7 0x64415b838b1ab6)))))) (q (q (q (q (q (w 0x1ccc1868e6d1bd2 0x99603c82248447 0x1f4a1c5c3b903b5 0x100e2bc83ef8bce) (w 0x1e42a983e50a85 0x100e20188c287cb 0x2c01d8a4d02e1 0x302a005c00d16e6)) (q (w 0x2fcc6f1403b8d8e 0x94401d440d97ca 0x9bc2068223016a 0x42446184030af2) (w 0x103620688c28833 0x166016805b00b1 0x2d4632848b10dd 0x5dc0308cf318ee))) (q (q (w 0x1c6c399805900f2 0xc340d040598832 0x3412881c9016a 0x3734215443182ee) (w 0x7742e9880d0466 0x10c405e8123115e 0x7c34c833f02ee 0x1ccc38d80590b4e)) (q (w 0xf840bb401f8832 0x1c6c08483e500b3 0x50428740bd803e 0xc3405a82510af2) (w 0x2f415d82b7030a 0x1b3c03d810907ca 0x222205ec01f0e36 0xff4076c8af01da)))) (q (q (q (w 0xf0c030817d016a 0xcfc00f871b02ee 0x1ccc01680bd0e66 0x1b3c38d807b017a) (w 0xfbc461401f803e 0x7e086801e805b 0xca205ec5bb0211 0x184408380090a42)) (q (w 0x41e104819d02e2 0x118c0408d271439 0x125422680930a9a 0x1abc26d84d7039a) (w 0x100c111801d020e 0x153c0bb807b18f6 0x3b4a00ec01f0b76 0x15e446181078bce))) (q (q (w 0x7420685788247 0x5c4004401d8212 0x1c6a0a0c209033a 0x150c67984430d5e) (w 0x4242dd854f02ee 0x7600f801d02e3 0x6760bb83c119d9 0x7400f807902e1)) (q (w 0x1ccc10e82e4803b 0x2c467c4171803a 0xac40c182390436 0x5dc00681c90342) (w 0x60e18683968163 0x5c413180b11dea 0x7438d86990e66 0xf6c0bb40b1821a))))) (q (q (q (q (w 0x2e450e41718162 0x3bd419f812b0e56 0x1abc63284db0a86 0x1ccc38d831100de) (w 0xc3415d829d0142 0x740b880b1056e 0x21f466488ae8163 0xcfc05885851012)) (q (w 0x1c6a00ec01d0e66 0x43403c82651506 0x97200ec01f003a 0x4dc50e40b188f6) (w 0x4fc0ac811917ea 0x22ea05cc0b105d2 0x21f4461882504e6 0x10bc136817f0172))) (q (q (w 0x5dc2bc83c3033a 0x7c084854f0a86 0x1ec38d86a70d32 0x7205cc01d0d9e) (w 0x1044434405980b2 0x202443e88af104a 0xc3409c8c7d166e 0x1ccc02c82bb056e)) (q (w 0x74367807b0172 0x11e43284059821a 0x350c45d86b30186 0x209408c827313a2) (w 0x4e40b0887d1186 0x5dc34c817d0212 0x169c38d86cf0a86 0xaec20a801d0aae)))) (q (q (q (w 0x2f400f805900f2 0x13cc12b8422803f 0x19ec27889d103b2 0x21f44578853104a) (w 0x19e410e871b0d32 0x1c7415d81850b4e 0x105400f81390e66 0x43400e805900f2)) (q (w 0xf40b281ce803b 0x1c6426f82d50a02 0x148c0bb8579001a 0x2ddc2e183a30886) (w 0xf63998122803f 0x22bc19d832f080d 0xd8c10e8ddf067e 0xf4091801d072a))) (q (q (w 0x114c2f28546807b 0x52a02cc5eb1122 0x2f94409407b828a 0x101403d84068173) (w 0x1ec5f2888680f7 0x8742bc80b900b2 0x745bb84b906c6 0x2fa404283f28173)) (q (w 0xeec1d988e70f5a 0x204a05ec8c3077a 0x2f2086c80109a6 0x19e443e810d00b2) (w 0xe5405c8579081a 0x16600e8b770972 0x6840e48181069d 0x150c29786a7055e))))))))) (q (q (q (q (q (q (q (q (w 0x110c2a7801f02ee 0x745bb85c300b2 0xe7200fc109007a 0x1ccc1b187e5061a) (w 0x7e00e803d003e 0x2c4424581b31c5d 0xb434786950d66 0x3a8c206402d816a)) (q (w 0x150c216802d0586 0x1842bc83e502ee 0x1e41d083950aa6 0x2ddc2e1801f04ca) (w 0x11942bc402d803a 0xf600e83950506 0x16645c83b310cd 0xeac02c8abb17c5))) (q (q (w 0xc3c1ca857908ca 0x7400f802d007a 0x2dc0fd402d90fa 0x52444488bd08a6) (w 0x12e445785d317de 0x9940a38407067e 0x267c12c403d9bbe 0x16619f85d310c2)) (q (w 0x9ec47f84531111 0x53c0a48bef04ea 0x101419f84b9115e 0x9940168733080e) (w 0xd8c5bb85c3003e 0x96205cc21d003a 0x1641d6884b17e2 0x2e428f833f0ba6)))) (q (q (q (w 0xe541b1803d0cf2 0x7c132802d0e66 0x87400e8b770b86 0x291c115403d81ae) (w 0x45c2298b3d155a 0x14644c189690526 0x21ec09d884917de 0xe5401e885f10ea)) (q (w 0x1ccc19f809d0972 0x7c132802d028e 0x87400e8b770b86 0x5a40f180c0807b) (w 0xb6416d83f118ca 0x20407d833e80b3 0xb0c18780590173 0x1e40168733007a))) (q (q (w 0x741d083a3003e 0x15e42cd88c2803b 0xf1407c401f8e66 0x2f942f38be90756) (w 0xb62bc81771186 0x1acc22689c709f1 0x230c6058a3d0bce 0x7c2bc8177005a)) (q (w 0xb618c815c803f 0x42400fc733003d 0x166253868e807b 0x2a8205ec01f115d) (w 0x103a001c003084a 0x2f2060c7250756 0x2f601e833f0ba6 0x114c40a811d016d))))) (q (q (q (q (w 0xcfc56c896904b2 0x53c2c6898481f3 0x2fbc4cf80f881f7 0x222419f80fb17c6) (w 0xf40a380bd115e 0x21f400e801f1ce2 0x1e4c06a40bd81ae 0x2b6c27487570aea)) (q (w 0x29d45dc808b0156 0x7242f6408b90a6 0x22f407d808a81ab 0x18d419880d510fa) (w 0x174c2368339107a 0x2fbc2268be30102 0x14a4004408b867e 0x60451883610732))) (q (q (w 0x35619f83e905be 0x22ec45e8a7502f5 0x20405e808b01aa 0xcfc0bb88af17c6) (w 0x22e00f801d007a 0x67c2e785d30ae9 0x13fc0f38651019a 0xe641d5891f092e)) (q (w 0x334416288b5125a 0x7410a833f0da6 0x44c0498ac081ab 0xb7c16c84f70376) (w 0x4d42358443185e 0x240436c89071212 0xfa41628b371b66 0x24e10a800d003a)))) (q (q (q (w 0x2f8c5f782c71c3d 0x22bc45d885314ea 0x39c406a809310fa 0xf419f801d003e) (w 0x22c05e817702da 0x26a41bc408b81ae 0x1d443bf806d02a2 0x2b6c15281731662)) (q (w 0xa344d28365156a 0x21a445e85d301f6 0xcfc29c887d115e 0x7c738803d107a) (w 0x1dc2036c08b003a 0x2fbc59884270eb6 0x1bf44d282a502e6 0x21a414683650ba6))) (q (q (w 0x1b433c887d115e 0xf441e833f0c6a 0x7400f8e710116 0x2de41d78ac680db) (w 0x174c5f78b310e9e 0x269419f8173115e 0x1db43c280ce8127 0xebc0a88437069a)) (q (w 0x2f2c4d4822f0442 0x26945798ab50126 0x22ec1468365054a 0x1b443e88af10d2) (w 0xcfc00f85391ce2 0x22c00e803d107a 0x7e1d787aa803b 0xf5a00ec01d01ad)))))) (q (q (q (q (q (w 0x20c051403d851e 0xe2c429405d80ba 0x1b643e88bd1186 0x20e7258e9916e5) (w 0x83c19981910169 0xea2045c30f056a 0x2f4c188830d05a2 0x1c6c1088083056e)) (q (w 0x14a049c26f072a 0x22c15b800b05d6 0x9bc0368093061e 0x2e1ca801d0e36) (w 0x28b2029cbf31135 0x14c2b3805b012a 0x2c2df825f1186 0x72c47f400b803a))) (q (q (w 0x14d459285330046 0x222444b897b1056 0x20f4461887d117a 0x35e2011c0d7028e) (w 0x740a380230016 0x8e00e88968017 0x1c6c2df85c10281 0x22e54d81da80a7)) (q (w 0x9da005c00b1186 0x24e5cf85450542 0x83a005c00b1179 0xcdc0184095925a) (w 0x25604a8213120e 0x23cc1a940a387a2 0x1acc5f280a2817b 0xbb40498b82819f)))) (q (q (q (w 0x222442982931652 0x33c29a835d10d2 0x17c470740cf8d86 0x19440e180b481ab) (w 0x24a07cc8bb0eea 0x153468080811a56 0x2ca407c844d0c66 0x28c06a886906ba)) (q (w 0x51c067888917ca 0x225c36186bd0d66 0x355a049c01d0016 0x39c0d782130d12) (w 0x33e36b86d50082 0x1bda086c25f0146 0x24c3914113814e 0x20409782d88127))) (q (q (w 0x28c51e8be9089a 0x45e431884d1132 0x3340078d170ae9 0x19e4479890906b6) (w 0x1a3c31980f88233 0x222445a85050232 0x214c43483ab0146 0x1c7c1ae87ad022e)) (q (w 0xeac35986bd0d86 0x4661358040822f 0x33a051cc0b0145 0x33e36b86d50232) (w 0x1a9463d83771079 0x1bec4e882a10d32 0x22ec0fe83b508ae 0x302c01c87ed019e))))) (q (q (q (q (w 0x1c2c52885bf164a 0x1b3a051c0a30cf2 0x4661ca8211097a 0x8c43480a31111) (w 0xef41d5801d022e 0x51c1dc83bb0766 0x2e43e800b0126 0x230a049c2ed1415)) (q (w 0x384726400b8016 0xf4405e80410732 0x434067826b04c2 0x2c06b40a384be) (w 0x31ec52783e28017 0x110406540bd872a 0x90427788d708c2 0x6c15a8cab046e))) (q (q (w 0x6e33683251b32 0x2f4c0c883ef041d 0x19b40f7801b0106 0x6e1fb8395003a) (w 0x31f415a83a510a5 0x13ec1d583b91866 0x741ca800b0036 0x225a00dc8c310fa)) (q (w 0x740ca8bd3123a 0x123401388968107 0x14415a84610176 0x252c5168c7d1d32) (w 0x20c5f283ab1866 0x14c4618395003a 0x2bc2c285bf0c3e 0x2c00d8c7b064e)))) (q (q (q (w 0x9d4124401b872a 0x1bcc600894f1742 0x1f430688970de2 0x7d412440278d8e) (w 0x8e401884b90de2 0xeac1de83bb1866 0x1a6403e860d004e 0x21f423686c707ee)) (q (w 0x230c00d800b003a 0xc9c01d88c2804f 0x2a8a00dc01b004e 0x20242a0801900ce) (w 0x6623681d5005a 0x1d9400c81390e51 0x76c29987770756 0x39c45928c0100da))) (q (q (w 0x22f444b897b107a 0x6606b88c310fa 0x39c4148840117b1 0x30040ed863b0c7a) (w 0x22f445d883d0876 0x1f46b786f310fa 0x6406b88c30d8e 0x146c5b8818c8033)) (q (w 0x1e7c3ec82ab051e 0x1dcc5ce8aed00d2 0x2c9429988ff11ce 0x25ec34f869d1802) (w 0x21f423680d7117a 0x35c41e8e71112e 0x74306800b0032 0x22f200cc8c30036))))))) (q (q (q (q (q (q (w 0x6646180190116 0x6e19386a90129 0x1b3c34580e106bd 0xe5412f83270036) (w 0xee408c88528037 0x2f438b87250756 0x6400e801b0bce 0x1d7c001813c8037)) (q (w 0x179c2a3841717ca 0x1b0c36288bb0146 0x64005846d0d7a 0x13241fc40278672) (w 0x6ac3a982a715fe 0xf437e8aed0c5a 0x2c9429988e70eee 0x1f445d8dcb1802))) (q (q (w 0x20f47388c0b0146 0x1c2c01380230036 0x6643e80190cf2 0x35a00dc3130225) (w 0x5e40da40198032 0x214c14980930dfa 0x1be44fc867b0be6 0x22ec43e82271742)) (q (w 0x214c176821e804f 0xb7456a88250be6 0x1ea445d887d004e 0x3ac20440278072) (w 0x2d1c2a68b9f0dc2 0x214c17682930dfa 0x9c09c86ef0be6 0x1dcc3af87970f9e)))) (q (q (q (w 0x11b430680d506ba 0x21a454d887d0d66 0x3a2c45d86c50d86 0x64005801d112e) (w 0x230c06b80191d0e 0x665d080a68017 0x15c2005c00b0211 0x30da013c53d01ea)) (q (w 0xda4203402d8b2e 0x34c4d74039829e 0xa4c00f87eb0696 0x146399800a8077) (w 0x14e21d823d0eed 0x146406380b70c35 0xeac0228ab70cc2 0x174466680e31866))) (q (q (w 0x15cc2b884990936 0xe545e98237019a 0xbb429e805b117a 0xcfc2c38323047a) (w 0x1aec100868280b7 0xd9c47382f51332 0x2b6c01d87530ea2 0x2894022829302f6)) (q (w 0x16c6ef88690072 0x2ac29d823d0646 0x214c2c382ed0a7a 0x21f44578897117a) (w 0x144005833f003a 0xfa400382108073 0x1e005801d072a 0x2adc3ab866100a5))))) (q (q (q (q (w 0xc5414c84990936 0xee2c383230536 0x49423685d3008d 0x161c29d803b0dfa) (w 0x22bc44b88bd10d2 0xa7419f80a110fa 0x2c00e8039000e 0xb40dc403980a2)) (q (w 0x174c0a680fb181e 0x21f4103812508da 0x225c42985870a76 0xa7419f801d115e) (w 0x9c201dc0510016 0x10d41a380711a36 0x1aa447982170d2e 0x1b4c01582eb0e32))) (q (q (w 0x99c003833f003a 0x50c06e40078016 0x1c2e98985046a 0x22bc2c3887d04ce) (w 0xec0288897067e 0x1e00e800b0072 0x17a4607846f011d 0x174c5f78be3139e)) (q (w 0x8f42c3853b0a7a 0x1e00380d68057 0x2e54607802d077d 0xc8c29d85d317de) (w 0x22bc31a80398b0e 0xeda01dc897067e 0x2bfc3bb804594c6 0x161c11e8323058e)))) (q (q (q (w 0x22bc53a88531176 0xcfc01d889710fa 0x2c00e8e71107a 0x22ba00ec00700a2) (w 0x18d4011887d0056 0xafc028800b067e 0x7143c5402b803a 0x2f8c4cf8c0f005a)) (q (w 0x161c191853b0ba6 0x8f445d82bf00fa 0x22bc56e858715fe 0x8c00e883d067e) (w 0x2c02880070056 0x1d04003c0d710fa 0x55c04288f48017 0x7600981f1014a))) (q (q (w 0x8e46185e71511 0x2092015c25503ed 0x8340d8402d8ffa 0xacc14088f30062) (w 0xcdc367403b800e 0xee01d8007071e 0x11e769800b1abd 0x29141ab8791004d)) (q (w 0xcd2013c5d70b0e 0x3c59e841d12d2 0x23cc078815f00ee 0x2741ff80c10816) (w 0x175c76c8007071e 0x1b0c50c89430756 0x175c60589e50d8a 0x225a007c00b115e)))))) (q (q (q (q (q (w 0x22bc19c800f004e 0x214c023800b0076 0x22f40058e82801f 0x6da007c00f004f) (w 0x214c00788690016 0xee5138176801f 0xe3c1e98a27041d 0x4a45f14047800e)) (q (w 0x1b14361872512e6 0xce40238a290bae 0x11e15f800707fe 0x3a028cb23000d) (w 0x11e00588af008e 0x22ec02883ab12ad 0x1944578d5f13ca 0x3c005804710d2))) (q (q (w 0x94a023c00b1d0a 0x14668f8d1b07ba 0x31f422f80b100dd 0x4c44188d0c80a7) (w 0x16e1858053161a 0x13bc02c86b31815 0x3ae40c381910502 0x12f436788f30066)) (q (w 0x166003839f001e 0x14c032cb0d01f9 0x1a5417c821880a7 0x31f42778199005e) (w 0x1a542678d0280d3 0x16463e80690326 0x12f42d388f30d9e 0xcc75c839f0016)))) (q (q (q (w 0x394a02cc00f000e 0xcc75c819100a2 0x11c02c800f000e 0x16c72940518016) (w 0xe7c005805900a2 0x3c00380470066 0x1a005c8c3004e 0x230a003c00b0e6a)) (q (w 0x1c460400b8e76 0x2d3c21c801c801f 0x222403389a70ad2 0x23041c188251012) (w 0x230200ec007005a 0x9e003887d01d2 0x2afc016c56906d9 0x4e400ccb250032))) (q (q (w 0x2eb44348bf9104a 0x11b430680010706 0xd12019c0071182 0x2eb40598c490ed2) (w 0x214c1c180071182 0x20f446088c30066 0x36c00e4033800e 0x2fe445e86990476)) (q (w 0x302c4298e1d0de6 0xb41ae8c490496 0x443483ff0ad2 0xe0c5d680b30ed2) (w 0x20f400388c1028e 0x7630688c30066 0xce01b824b0035 0x1efc01983450799))))) (q (q (q (q (w 0x25443b48721025a 0xe0c5d680b31d16 0x230446188bb0002 0x20f41ff860d08da) (w 0xce003801d00fa 0x1c8c12a84570c81 0x54173805c806f 0x23fc077847303a6)) (q (w 0xdc1e68b0915de 0x1d943e1879b0242 0x1dbc3ae8769025a 0x2eb405987230ed6) (w 0x3a2c4f283830002 0x230444488c31176 0x20f400e807d0066 0x1cec00383ff0c1a))) (q (q (w 0x8540588d26802b 0x2f9a00ec20f144e 0x9345d680b3164a 0xce003887d1182) (w 0x23040198bbd0685 0x20f4738800710fa 0x7200ac897002a 0x31240b788530bae)) (q (w 0x3645cb853111fe 0x1c460871306c6 0xf5436982428067 0x36401988c30686) (w 0x21a41c18bad0166 0x22bc4ce887d1606 0xce00388c11ab2 0x2c145fc800110d1)))) (q (q (q (w 0x54019883c806f 0x1143b54033912e 0x1c4c059829f008f 0x22ec1c0838315fe) (w 0x23046ac88af107a 0x225c0038033002a 0x2c9447f401581ae 0x8ec6f040338ad2)) (q (w 0x1662f389d280a3 0x16e35085930e1d 0x15fc2f3816f0065 0x3c02d883d175a) (w 0x52019c0150af2 0xcc461405d8af2 0x17c1f682468067 0x9a033c0070cda))) (q (q (w 0x9e019883d0e76 0x1a641d58b8f0085 0x4434871115aa 0x1c43e88c1104a) (w 0x67c1c6885280d3 0x10c5c980f90756 0x326c0338b8f0c66 0x438888690d32)) (q (w 0x364c369883d0c6a 0x1a400388c10e76 0x20f4013873b1b26 0x9e00388c10066) (w 0xcc19f88c101e6 0x15c1ad4043800e 0x364c34c886907b2 0x1c4c387836306e2)))))))) (q (q (q (q (q (q (w 0x9c457858b107a 0x10c369833f1182 0x2efa013c0070066 0x152019c3e91b36) (w 0x65c45d4043800e 0x15e013801500ab 0x2f8c4c28ab112cd 0x1e5400088af0b16)) (q (w 0x20f45d6857f0eba 0x230402b833f00b6 0x15c39d8069800e 0x9f408f815480df) (w 0xa8c02282f719ba 0xbbc6e5803d0dfa 0x1bc43e8d9311da 0x1da43cd80690c1a))) (q (q (w 0x16c2bf876b0eba 0x1f45d68057067e 0x9c460883d1176 0x1c4164027800e) (w 0x11600386aa807b 0xe9a02bc0070d61 0x1c4634069800e 0x1de00380c880e3)) (q (w 0x216a041c0071109 0x1c068408b800e 0x24e003810a811f 0x362a04ac00708ed) (w 0x1c09940a1800e 0x2960038d908147 0x3352053c00703c1 0x1c77f40ab800e)))) (q (q (q (w 0x2de0038466815f 0x35a003c007007d 0xf4c1ac403f804e 0x250c0b783488177) (w 0x225205ec5d70b16 0xbfc40440c18b16 0x2f42bc403f807e 0x54457800f0002)) (q (w 0x646182bf07fe 0x441f817513c9 0x5dc00a40019186 0xcac00083df18ea) (w 0x9fc1bd86f68003 0x71c01340158ed2 0x2c1401340018002 0x20f401f8001107a))) (q (q (w 0x17c41e387248003 0x1af46248014807f 0x8a438840158caa 0x17205ec6a30de6) (w 0x22ec000800b07d6 0x1afc04682ca8003 0x2e0d481a30dfa 0x1762f5805b11fd)) (q (w 0x28bc38785911129 0x31e59d8724811b 0x79201ac3550069 0x1a8428a870f098a) (w 0x1c441168a908193 0xb2065c6a304f2 0x17c406340cd9c6a 0x1c8c125802a818f))))) (q (q (q (q (w 0x31c3b4835d11ce 0xae59280130192 0x1c4c07f810303e1 0x32c009802b0152) (w 0x71c01b80008027 0x1484209400180de 0x441e402b84c2 0x6a000c0d7001e)) (q (w 0x9a00dc01316de 0x606b80011ce2 0x162c1664027853a 0x167c3b98428806f) (w 0x2f441c38bce80df 0x33444a40a9804e 0x3262d18b64818f 0x2c84065c03f017d))) (q (q (w 0x230c4348055112e 0x2f2066c00f1176 0x9c01b40cf8d7a 0x3461d88c38806f) (w 0x29a069ca7716b5 0x218a053c70f188e 0x2252053c0a7196a 0x36fc2c88877191e)) (q (w 0xcfc026806110d2 0xcfa06ac001019a 0x35606a80cd01da 0x365206dc5771b7d) (w 0x376000807905a6 0x240410184f50145 0x23434c8a7704ce 0x32544af8a6d01ba)))) (q (q (q (w 0x28e000833f000a 0x37664a80dd12bd 0xcfc06d80a301d9 0x2ab206ac0cd01aa) (w 0x3a070c61b0bb2 0x2e44af40d581aa 0x130c02340b98002 0x12c6e186150682)) (q (w 0x8c45f185d312ce 0x162c5b38a2f1276 0x22bc05c833f10d2 0xcfa023c0cd01aa) (w 0x11c066804b81b6 0x33439d8047801e 0x26c22f848281ab 0x31f40be836300ae))) (q (q (w 0x18413281c1061e 0x5dc00682c30b4e 0xc3408d40578002 0x146c0df40e38002) (w 0x1f6c04389350bc6 0x1da407188091176 0x183402b886916c2 0x33419f85950b26)) (q (w 0x36fc2c2817708da 0x7e402380d500fa 0x10bc222405781aa 0x1e42d38543012a) (w 0x1dca04ac0010aa6 0xdac0688935003e 0x22ec404833f10fa 0x2544348b611346)))))) (q (q (q (q (q (w 0x16542c98585008e 0x33419f80d51b7e 0x7e06a81f900ae 0x354023c2451b7d) (w 0x3c00f80cd067e 0x15e1fa86fc803f 0xc2066c1ef0001 0x34600085bd04ca)) (q (w 0xe6c632836f0905 0x1346bb82c306c6 0xc84032846314da 0x231446140d58002) (w 0x8ec075c86901d3 0x322c06340ef803e 0x31e4618a3508e2 0x161443483730056))) (q (q (w 0x35453b84830e1e 0x1400f832100ca 0x2314450402b8002 0x1c3c2c880f190d2) (w 0x3540778a770056 0x7c002832100ca 0xe440bb402b8002 0x400f80658616)) (q (w 0xf240e4820e81df 0x3ac000823b161a 0x64460940f3803e 0x201207ac001041e) (w 0x2c9405f884d0a3a 0x3cc43488c3007e 0x211a079c02b0af2 0x230c462880100b2)))) (q (q (q (w 0xdc462886681f3 0x3ac07940379186 0x8c032800081e7 0x3cc015801f0af2) (w 0xae33680cc8047 0x19644d80191051 0x27340ed833d02cd 0xdcc08280650d6e)) (q (w 0xdcc063860d1186 0x120c015813910d2 0x8c2368a7701b2 0x3cc04f801f01e6) (w 0x3c42c880d880cb 0x8e079802300ca 0x418580530569 0x14c1c8820e80a7))) (q (q (w 0xc2c0f4871106c6 0x4011801f0d32 0x214c28e880880a7 0x14c00288691186) (w 0x14e01180450002 0x164407880d501dd 0x8c02986990e1e 0x3e40294023803e)) (q (w 0x8e0008023000a 0x464a81c902ed 0x14c39d808c80a7 0x14e013833f0122) (w 0x362032c25b115d 0x1cec032409f848a 0x8c0298005067e 0x24c011c001003e))))) (q (w 0x25c2318ebe80a7 0x1b4c0bb85a7138e 0xd8c69a80a70002 0xcfc048871101b6) (w 0x7c01180530da6 0x53804e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,180),(1,232760233326059592404861141038),(2,7416460412427028340857),(3,140203437547703),(4,734173611150237787),(5,4464575967389347627049),(7,124),(9,38388007003758594529501209),(10,2576165632285913254304347276509212),(12,2576175536109196956598090168868892),(13,11602063207603894661472660095371602881284036435993),(14,8671010149524055711834),(15,126456320434232),(17,7416460414622293237816),(19,53),(20,224855228514332),(21,127007083389097),(22,4686035991407978971164),(25,9408897926320922943657),(26,3680006817038777231828257420580012773830000661),(27,9371954898023953948736),(28,56081603321941),(29,1058463023172649147),(30,11275305000),(31,8523309087),(33,15033270363),(34,1941738),(35,954868686602084443),(36,68725986926624),(37,1148541063168213117),(38,905329640121639065),(39,586854611536437669914335322265),(40,8707921675709484089434),(41,71031808331247239648190520),(42,17047535829),(43,463901551636135958),(44,69825095720985),(45,8389353549),(46,38388006868635761496014876),(47,1058472919515340958),(48,117110136447129),(49,1071984270166810824),(50,123157517369435),(51,77077692010589281104388265),(52,864795044787617948),(54,139653681774774),(55,21104029974469940420195047559049510942),(56,15436054630),(57,959370087072440489),(59,1835200),(61,23576857680352537425149977),(62,1884265),(63,116556622037083),(65,12885917760),(67,6107160601),(69,12214829110),(70,1008922873153028187),(71,2080992),(72,1148544910854299700),(73,2080960),(74,557139516457713729200557842585),(76,4686036001857164812333),(77,1148531167026667686),(79,128657088553051),(80,1917037),(81,631417127297902764160904568953),(82,15705047226),(84,37782289553226330911752236),(85,995401083450245285),(86,4612231010612853350455),(87,1941661),(88,8671010159969147633827),(89,8389304397),(90,15638003880),(91,139653010128999),(92,140202766508215),(93,869298094726373546),(94,68726859563053),(95,4686035991410126577694),(96,8265096176868600275028),(97,8301994186211859808392),(98,544992184660058153),(100,68725181472797),(101,572025877857681467),(103,572025879132954669),(104,8301994210402390737049),(105,128655746875517),(107,120),(108,15704498268),(110,77076880182703355701035161),(111,9408902456312118173896),(112,16118816505612925110376499542468296728),(113,100616656674968),(114,123153691803739),(115,102815008776282),(116,139646366081083),(117,139650460000347),(118,126458871218267),(122,954864287414943834),(123,11879669928),(131,100065759715419),(135,71032214168626262086713493),(136,101167217778845),(138,864792845495894168),(147,85232664893609171287769109),(156,1376361),(163,1638505),(169,279253416218509337),(181,17047535707),(187,1745058),(193,117110270763177),(196,105565331071033),(197,131407411994782),(205,12215058502),(208,873799495061913752),(209,544996034964021289),(210,105564391546937),(214,57181517242403),(232,68009198638809090744451225),(233,463914197227855913),(235,486445941273403439),(239,4464364293807875063816),(243,1058449279075770522),(245,314464578629937913574163972114),(246,106115154436265),(249,8744797139563191902377),(250,7248609359),(252,105565600006269),(255,572025880273838183),(258,864783497633407033),(261,817078208771333556521991839763),(263,1327194),(265,129206375243866),(274,8117526771866264608916),(275,7315562573),(295,1044962121035882659),(302,1058472919918264490),(308,54709723211336026663592027),(322,71334925383005320374730953),(323,855784546662342809),(324,8781708593723964350549),(325,13624369242),(340,71335294367415394142429274),(348,562985691307679776),(352,4685936899572464279593),(353,959367338091905177),(356,7010609527555322216599),(359,121510330736730),(362,1053955576127045723),(369,139653413290166),(377,959366787530432569),(381,8670811988390464225443),(382,14462819362624118571073),(384,3837215523849904619545),(386,105563317805113),(395,563003286044237897),(397,70729982713722604927254677),(398,2576175537016149575729394666184748),(406,215511729004574),(409,1044962119492493475),(415,2089050),(417,1032282),(418,215512802320430),(424,842268249215500451),(438,38388006841614163731791900),(442,1062978718233223258),(450,22971952030670855738851356),(456,1040432681274597528),(459,959367887982076073),(487,4095641090313740042270),(490,9408897950512796147899),(509,9408852910115858587817),(523,69825095802911),(527,869297544702009494),(534,13624737989),(541,486447590607953967),(551,8523333679),(564,17047216219),(568,8523309103),(576,959378883769442473),(577,15704498236),(584,8523323609692205654185),(585,140202833862830),(649,309508586679025420711510655004),(665,8523358255),(666,8523358239),(676,3800475174583698645014),(684,572014334193713231),(692,1040415),(700,1744986),(717,105565331120219),(723,959370087005331609),(727,69825498456095),(734,123709890928812),(771,7121289991998519304344),(776,927844889882189994),(780,8781708642108717629594),(829,12886278193),(942,220457182003228),(948,216059135492124),(949,217708402933788),(951,222656205258780),(953,213860246470686),(958,869297544769216676),(961,3252501),(975,3219749),(976,3252517),(982,3219787),(1019,828761848514101396),(1035,819747501359702073),(1056,864791195288543289),(1114,1071985916682657955),(1151,2878034374362090684444),(1152,140203773485214),(1174,1071985917487964323),(1175,112163139592373),(1178,6912958543),(1186,1148524020402397338),(1193,69825498570784),(1198,869297544769233046),(1213,17047568495),(1214,130857454854183),(1233,213310356422684),(1256,495455339618508841),(1259,31435871632024308505976840),(1269,6912811030),(1299,1058450378654703779),(1303,68726725288027),(1310,8523571270),(1321,122608164495519),(1339,15704498285),(1360,232760233326073101004384354322),(1402,15704514671),(1424,8523669583),(1426,1040463),(1451,563010433540530217),(1455,8389140525),(1456,8389091373),(1462,117570913942362951726284822),(1463,4611978783192714027033),(1468,3800349060048760324114),(1477,31435871591491361634066468),(1485,50583239630877),(1486,5704753181),(1491,869299194237984938),(1501,1040437629076971670),(1505,8707921675158453280930),(1511,68725584338964),(1512,68725584339004),(1514,218257487749171),(1522,8523571262),(1523,314474552046647362073450242092),(1524,8523571222),(1533,647190),(1539,102266259726501),(1557,112162871140533),(1572,8523276335),(1579,68725181620297),(1581,68725181521949),(1584,68009936495060139323367560),(1586,94569275646117),(1595,959370086870974617),(1596,1071986469458370723),(1598,11476992165),(1599,3837197517698202148902),(1604,1148520721666203814),(1626,68726725238869),(1628,107212988154007),(1651,32946032777861764011687964),(1654,959370086870974621),(1664,1071985917487956135),(1668,1148519072331587750),(1674,1148547112495603902),(1677,1040432131384615062),(1679,1040435979809628329),(1697,12215083159),(1705,68010268698602297288630432),(1719,15705358435),(1723,959372836119945369),(1726,869298094457921700),(1738,7121267470700773654676),(1751,100065759666233),(1753,1058450378587398298),(1759,105565599539292),(1806,563010433742340144),(1814,959372836052836505),(1818,8389304349),(1821,113262651236539),(1834,1058448727910678691),(1861,17046560871),(1883,17282053276052907027422538470189662226),(1914,1053968769528168556)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x14e029802303f1 0x8e02980230149 0xfc59280bf112d 0xcfc2bc88691186) (w 0x25e2c880c080a7 0x38a052c0eb00a5 0x1a4c60382170586 0x120436a802f0946)) (q (w 0x40f9849103da 0x1cec0308064805f 0x7c029802f014a 0xe4457402f8002) (w 0x21a4074873b112e 0x7c0298635005e 0x192c0318d00805f 0x7c05286d30073))) (q (q (w 0xbe011802f016a 0x7e4031c1830001 0x2d401c4065805e 0x7c369802300ca) (w 0x36fc2c88897014a 0x34c00fc053005e 0xbe39d80e48047 0x29419f801f14ee)) (q (w 0x105c02e401f8046 0x7e00f800e8047 0xe641182f110a1 0x14e40483071049) (w 0x400f82e1072d 0x20c181803c80bb 0x20e181881e80cb 0xf601e82f10115)))) (q (q (q (w 0x32a01bc0370af1 0x225c00788c3164a 0x176434805d0117 0x7a052c0610001) (w 0x17417140a785e6 0x11c401f8772817f 0xc243da88691186 0x7541ff801f013a)) (q (w 0x2fc24884e1057e 0x68201fc001004e 0xf745dd8cb90386 0x7c17080bf1a3e) (w 0x29c01fc001007e 0x1edc1a28308817f 0x2cc064876f0ed2 0x9c5b08471112e))) (q (q (w 0x3c00f88691186 0x2fc0ea83ff013a 0xfe00f803f1b5e 0x89416b8469059d) (w 0xb0c497839b18ca 0x403c80051aee 0xde1ff8036817f 0x1c400083331b29)) (q (w 0x1e401b803d016e 0x7c17080bf016a 0x318201bc001007e 0x8401b800102c6) (w 0xfc00f82e1017e 0x8601f801f00a6 0x86010808b10d1 0x7c010805d0311))))) (q (q (q (q (w 0xf60418876806f 0x7c01080370349 0x8439d80b88043 0x38201fc0a7006f) (w 0x222428c83170192 0x225c35086a3115e 0xcfc4348097011a 0x8439d805d8042)) (q (w 0x13404e803f07fe 0xdc6d7800f0002 0x3740004037803e 0x2d406f80ec807f) (w 0x162c51780d90d32 0x1400f833f0072 0x401b8021007e 0x17201cc0210e76))) (q (q (w 0x27401b83ff0146 0x8439d80210072 0x7c01b8053001e 0x184023833e806f) (w 0x3c00080370042 0xdc02580208073 0x2542498d52807f 0x26c088803f0aa6)) (q (w 0x319405580691a12 0xb0c2d387f70326 0x19401082e100f2 0xe400f80371082) (w 0x16446df403f8002 0xe4032803f007a 0xdc010833f003e 0x7e00f8037060a)))) (q (q (q (w 0x41c4804f0551 0x214c06780148043 0x22ec4f58081083e 0x22244618e3518ae) (w 0x225c0ea83ff0042 0x13400f8e2d028e 0x2bd405e40158002 0x168c2d08021870a)) (q (w 0x5446180d90906 0x38b444b83ff0672 0x9c0268147003e 0x1a8c65a40158002) (w 0x14ec444843d0152 0xde2c8801f0672 0x38b444b83ff002a 0x56000804d003e))) (q (q (w 0x23435086a30151 0xcfc39d801f0672 0x38b444b83ff002a 0x560078001003e) (w 0xb040e983cb11fd 0x1a6435182a91176 0x25f445d40398002 0x2d5c0678c7f0d66)) (q (w 0xce401c8711070a 0xbc44448139016a 0x230c62480b3104a 0x225c2d18853000a) (w 0x38b400a808f03a2 0x9c00083ff003e 0xe401084828073 0x230c09c83390b46)))))) (q (q (q (q (q (w 0x38b41ff88970166 0x40138015003e 0x1c3c5cd8ce68043 0x225c05980210e26) (w 0x7c71683ff0672 0x225a010c0270002 0x7440028021006e 0x7c71683ff011e)) (q (w 0x9a2002c001002a 0xaf420d807502b6 0xf645d38c7d01ee 0xc841c4833f128a) (w 0x1400740218002 0x1600f80150042 0x56000819105f5 0x22f41be85590639))) (q (q (w 0x866b7887d1176 0x169c11f839301a1 0x120a01bc0010586 0x150c21684db0d2a) (w 0x8fc1b18c2b0b7a 0x154c16185a718fa 0xe6000801f00f2 0x201ec30f0001)) (q (w 0x644000403f863e 0x12e1568000808f 0x1aa026c3890001 0xadc000404f804e) (w 0x176013818e80a7 0x2030c30b0001 0x30ac00040658efa 0x1ae0138ce680d3)))) (q (q (q (w 0x2038cd1b0001 0x9c1c2407599da 0x20e143800080f3 0x2045cd7d0001) (w 0x9c048408d98ee 0x1ce0398000804f 0x13a000c3fb0001 0x1dac3eb87830416)) (q (w 0x27429e81010052 0x1de0028076809f 0x282047c3e70105 0x1c4a028c69900a2) (w 0x19e435086a3009e 0x13e44b85910142 0x5600f8015041d 0x468a808f0081))) (q (q (w 0x540b583e90066 0x603b801f0142 0x21f442980ad1175 0x1405288970002) (w 0x1a8c299836c8003 0x230c43e8c5b0a6a 0x1419f8579112e 0xe2020c16b0067)) (q (w 0xde03b801f006e 0xa543b1879f00b9 0x6a4005801703b2 0x22ec41280c513ae) (w 0x1a8c33d887d10a6 0x4002809d1082 0x240463c8bc28017 0xf464483e90106))))) (q (q (q (q (w 0x28400080410016 0x144a000c699003e 0x2c942b4800b8a66 0x43888b9d10fa) (w 0xd0c002807d0166 0xe60528017912e 0xf603e800100fd 0x209201cc039014a)) (q (w 0x22ec33d88531716 0x1c441b1808d030a 0x400280371082 0x5c000c03900fa) (w 0x5c000803c802f 0x5e2bc88968003 0x15a4005800510f9 0x1c445928b9d0166))) (q (q (w 0x2e01980170686 0x5da00bc0a5006d 0xa22019c6d318f2 0x28444b818b0bce) (w 0x404780170016 0x401388c3003e 0x2c002859a804f 0xcc0274027804e)) (q (w 0x9c34c80a11186 0x6005801f0002 0x5e005801700fe 0x77c00480110185) (w 0x19ec4128d43026e 0x61463e835f06b2 0x1c440bb8363011a 0x1400f80a51082)))) (q (q (q (w 0x5c000800b00ee 0x3c005800100fe 0x13401f80728003 0x9d45b74005803e) (w 0xa5414b8eb716f2 0x2242a4845900ae 0x21f403188530336 0x21c49a8005060a)) (q (w 0x202445d8055067e 0x2e00086a10d46 0x22ec46181ff1179 0x5e00280928023) (w 0x2d7c0eb893511fd 0x202445d887d010e 0x438785930b2a 0x5c19f80050016))) (q (q (w 0x8c426380a88017 0x7c19c87130a76 0x5e2c8870f0b22 0x225c01f83ff01ea) (w 0xde000800b004f 0x2c945f3844f0059 0x230c113806b0462 0x7c19c870f0e26)) (q (w 0x1ea016c8971c6a 0x2024461870d0772 0x116445d40398002 0x1dac4d18b6d17aa) (w 0x21f401c871106fa 0x214c044854d17f6 0xb42c885a1002a 0x202418288971c6a))))))) (q (q (q (q (q (q (w 0x5601b800b0002 0x225c2d080211185 0xdc005871101b2 0x225a00ac01514ee) (w 0x108401a40218016 0x1d743eb8795024e 0x2f3c38784c70052 0x1c4c29d837f06fa)) (q (w 0x164400f8339002e 0xcfc33c8021002f 0x27c19f4021802a 0x2e00580150042) (w 0x13405d8c7d0115 0x5e00b8896802b 0x254c299804900dd 0x230c0a885af0572))) (q (q (w 0x21f40008809115e 0x9f404c801a8043 0x6e59088251d16 0xa2c39186b31259) (w 0x83c51381e70756 0xa6461801f009a 0x209c5af80130031 0x20240058e350036)) (q (w 0x8430688c30002 0x225c014820510fa 0x4e000800b0af2 0x68c0d483cf02a5) (w 0x164043882f1192 0xce41ff801510a6 0x4404801f0016 0x164c0f540158026)))) (q (q (q (w 0x2a843d6849f004a 0xeec04282fd0006 0x2fa42f38a3d164a 0x21c00f833917ca) (w 0x19e400a887d1186 0x4400980011012 0x214c0d48c7e8007 0xce403c88251176)) (q (w 0xcfc38785950b26 0xc00388170e22 0x29dc0058001003e 0x1341ec803a800f) (w 0xc02008c01f0006 0x6b40d387a100ba 0x24d45b788ff0ed6 0x19ec5af805b010e))) (q (q (w 0x202441288bb10fa 0x441028003067e 0x19e400b800b0002 0x1a001c003067e) (w 0x29dc77a800307fe 0x1c2001c00b0006 0x1645f488530102 0xc00088c31012)) (q (w 0x2e2998022800f 0x41a003c0070af1 0x12c30840118002 0x7241c880b11caa) (w 0x7c0008177042a 0x4600888c28027 0x4e00185790026 0xf4c4ae8c7d0591))))) (q (q (q (q (w 0x7c02680610116 0x21c19640158002 0x20bc40988cf13a2 0x21f41be87690016) (w 0x1c3c24185950b26 0x15e40098a770002 0x54008400b800e 0x1e2bc80070016)) (q (w 0x8a445e897b1c39 0x9a005c5a100f2 0x3952008c001000e 0x24a009c047037a) (w 0x18430340118022 0x5600f804d0002 0x289c145825d1c75 0x134107821503ce))) (q (q (w 0x83a00cc01f0006 0x14407383e71b66 0x7200dc01f0006 0xc00d871106c6) (w 0x1a40f3401b803e 0x1a641ba820f0426 0xc00f805101ce 0x83c0878052803b)) (q (w 0x45400e871106c6 0x1c00f80190036 0x19e400b80110002 0x540494011800e) (w 0x7c19c800a802b 0x4406c8483020a 0x1b400383ff112e 0x22003c011002a)))) (q (q (q (w 0x2bc45a861907da 0xcfc01986d302ee 0x29dc017833e8013 0x7c00380030012) (w 0xdf421d88fe8017 0x22f443e808703ea 0x164c24181051012 0x29dc000800b0e1e)) (q (w 0xcfc00f80030012 0x19e400b4003800e 0x27c0018007067e 0x3c003833f0006) (w 0x1e263806a8007 0x14a005c07d0005 0x13400080650636 0x4c0bb4001803e))) (q (q (w 0x1a008c01f0016 0x2f44387853b0202 0xffc1078bcf0b22 0x83a003c01f0672) (w 0x166c005801f0026 0x4444b80071186 0x2c00f80130056 0x1b2003c003028e)) (q (w 0x16003800500c6 0x14003803f0001 0x4015806c8003 0x2c0018147000e) (w 0xb5414280308003 0x6f4127835100ea 0x10c0bb800d008e 0x120c38783630b0a)))))) (q (q (w 0x194c0048a77008a 0x4005801f067e 0xf52002c003028e 0x19c02f804d14a6) (w 0x164406c800b003e 0xc0a38005112e 0xa000c001067e 0x35c00780010272)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have u56 := (R (R (R Z4149 u50 50) u114 114) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4018,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1019,Z1589,Z2424⟩,⟨⟨Z474,Z4097,Z474,Z474⟩,Z1194,Z1835,(R (R Z2722 u61 61) u181 181)⟩,⟨(R u6 Z650 6),Z1392,(R u71 Z1999 71),(R u128 Z3095 128)⟩,⟨(R u65 Z830 65),Z1499,(R u105 Z2320 105),Z3413⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4039,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1063 6),(R u1 Z1647 1),(R u128 Z2475 128)⟩,⟨⟨Z538,Z4122,Z538,Z538⟩,Z1286,Z1880,(R u56 Z2767 56)⟩,⟨(R u7 Z695 7),Z1413,Z2042,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z900,Z1525,Z2346,Z3491⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4058,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1102 70),Z1720,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z574,(R (R Z4151 u50 50) u114 114),Z574,Z574⟩,Z1334,(R u6 Z1920 6),(R u56 Z2813 56)⟩,⟨Z735,Z1434,(R u105 Z2150 105),(R u128 Z3306 128)⟩,⟨Z931,Z1546,Z2371,Z3610⟩⟩,⟨⟨⟨Z431,Z4078,Z431,Z431⟩,(R u71 Z1146 71),Z1775,(R u56 Z2664 56)⟩,⟨Z616,Z1375,Z1958,(R Z2853 u120 120)⟩,⟨Z778,(R (R Z1480 u89 89) u125 125),Z2269,Z3351⟩,⟨Z978,Z1569,Z2390,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4025 u50 50) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1035,(R (R Z1612 u64 64) u160 160),(R Z2433 u107 107)⟩,⟨⟨(R u43 Z484 43),(R (R Z4106 u50 50) u114 114),(R u43 Z484 43),(R u43 Z484 43)⟩,(R (R Z1215 u72 72) u120 120),Z1842,Z2729⟩,⟨(R u70 Z664 70),Z1396,(R u71 Z2004 71),(R (R Z3102 u122 122) u123 123)⟩,⟨Z850,Z1508,Z2331,Z3424⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4043,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1071 6),(R u1 Z1659 1),(R u57 Z2499 57)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4137,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1294 u58 58) u154 154),Z1886,Z2788⟩,⟨(R u7 Z703 7),Z1417,(R (R Z2062 u72 72) u120 120),(R u128 Z3245 128)⟩,⟨Z907,Z1533,Z2356,Z3505⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4064,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1116 7),(R (R Z1744 u66 66) u114 114),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z578,Z4157,Z578,Z578⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1925 6),Z2820⟩,⟨Z749,(R (R Z1450 u61 61) u157 157),(R (R (R u43 (R Z2192 u41 41) 43) u44 44) u171 171),(R u128 (R Z3314 u120 120) 128)⟩,⟨Z939,Z1552,Z2377,Z3641⟩⟩,⟨⟨⟨Z440,(R (R Z4083 u50 50) u114 114),Z440,Z440⟩,(R u71 Z1153 71),(R (R Z1796 u67 67) u107 107),Z2681⟩,⟨Z625,Z1380,(R u7 Z1971 7),(R Z2857 u120 120)⟩,⟨(R Z789 u72 72),Z1484,(R Z2274 u107 107),Z3373⟩,⟨Z986,Z1573,(R u43 Z2395 43),Z3767⟩⟩⟩,⟨⟨⟨⟨Z141,Z4030,Z141,Z141⟩,Z1043,(R u128 Z1623 128),Z2444⟩,⟨⟨Z501,Z4112,Z501,Z501⟩,(R u57 Z1226 57),Z1849,(R (R Z2748 u113 113) u125 125)⟩,⟨(R u70 Z673 70),Z1405,(R u56 Z2019 56),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z873,Z1512,Z2335,Z3443⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4048,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1077 6),(R u65 Z1679 65),(R u57 Z2506 57)⟩,⟨⟨Z560,Z4141,Z560,Z560⟩,Z1309,Z1895,(R (R Z2805 u114 114) u120 120)⟩,⟨(R u71 Z717 71),Z1422,(R u121 (R u105 Z2100 105) 121),(R u128 Z3291 128)⟩,⟨Z916,Z1537,Z2360,Z3524⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4069,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1124 7),Z1749,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z592,Z4165,Z592,Z592⟩,Z1353,(R u70 Z1941 70),Z2832⟩,⟨Z758,Z1456,Z2261,Z3318⟩,⟨(R Z949 u67 67),Z1560,Z2382,Z3661⟩⟩,⟨⟨⟨Z453,Z4088,Z453,Z453⟩,Z1163,(R (R Z1820 u44 44) u164 164),(R (R Z2694 u114 114) u120 120)⟩,⟨Z633,Z1384,(R u7 Z1977 7),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u1 Z798 1),Z1488,(R (R (R Z2299 u41 41) u61 61) u173 173),Z3380⟩,⟨Z993,Z1579,(R u43 Z2401 43),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4034,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R Z1053 u69 69),(R u128 Z1633 128),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4117,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R u57 Z1234 57),Z1860,Z2753⟩,⟨Z682,Z1409,(R u56 Z2028 56),(R u128 Z3199 128)⟩,⟨(R (R Z894 u66 66) u114 114),Z1517,Z2341,Z3470⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4054,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1093 70),Z1695,Z2613⟩,⟨⟨Z566,Z4146,Z566,Z566⟩,(R (R Z1319 u89 89) u122 122),Z1905,(R u56 Z2809 56)⟩,⟨(R u71 Z727 71),Z1428,Z2117,(R u128 Z3297 128)⟩,⟨Z925,Z1541,Z2366,Z3602⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z4074,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u7 Z1130 7),(R u43 Z1760 43),(R u56 Z2654 56)⟩,⟨(R Z604 u5 5),(R (R Z1371 u89 89) u123 123),(R u70 Z1949 70),Z2846⟩,⟨Z769,(R (R Z1476 u89 89) u125 125),Z2265,Z3323⟩,⟨(R Z973 u148 148),Z1564,Z2386,Z3689⟩⟩,⟨⟨⟨Z463,Z4093,Z463,Z463⟩,(R u56 Z1176 56),Z1829,Z2700⟩,⟨(R u6 Z642 6),Z1388,(R u71 Z1991 71),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u1 Z808 1),Z1493,(R u105 Z2309 105),Z3386⟩,⟨Z1002,Z1584,Z2412,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4019,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1022,Z1595,(R Z2429 u107 107)⟩,⟨⟨Z477,Z4099,Z477,Z477⟩,Z1200,Z1837,(R (R Z2724 u61 61) u181 181)⟩,⟨(R u6 Z651 6),Z1393,(R u71 Z2000 71),(R u128 Z3096 128)⟩,⟨(R (R Z840 u89 89) u113 113),Z1500,(R Z2326 u125 125),Z3415⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4040,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1065 6),(R u1 Z1650 1),(R u128 Z2477 128)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4132,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1291 u58 58) u154 154),Z1881,(R u56 Z2768 56)⟩,⟨(R u7 Z697 7),Z1414,Z2048,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z902,Z1526,Z2348,Z3495⟩⟩,⟨⟨⟨Z368,Z4061,Z368,Z368⟩,(R u70 Z1103 70),Z1730,Z2627⟩,⟨⟨Z575,(R (R Z4152 u50 50) u114 114),Z575,Z575⟩,Z1336,(R u6 Z1921 6),(R u56 Z2814 56)⟩,⟨Z739,Z1439,(R Z2169 u122 122),(R u128 Z3309 128)⟩,⟨Z933,Z1547,Z2372,Z3611⟩⟩,⟨⟨⟨Z433,Z4079,Z433,Z433⟩,(R u71 Z1148 71),Z1778,(R u56 Z2665 56)⟩,⟨Z618,Z1376,(R u7 Z1965 7),(R Z2854 u120 120)⟩,⟨Z784,Z1481,(R Z2270 u107 107),Z3352⟩,⟨Z980,Z1570,Z2392,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4026,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,(R (R Z1613 u64 64) u160 160),(R Z2434 u107 107)⟩,⟨⟨(R u43 Z490 43),Z4107,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u57 Z1220 57),Z1846,Z2730⟩,⟨(R u70 Z667 70),Z1402,Z2005,Z3158⟩,⟨Z856,Z1509,Z2332,Z3427⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4045,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1073 6),(R u65 Z1670 65),(R u57 Z2502 57)⟩,⟨⟨Z554,Z4138,Z554,Z554⟩,(R (R Z1295 u58 58) u154 154),Z1889,(R (R Z2800 u114 114) u120 120)⟩,⟨(R u7 Z704 7),Z1418,(R (R Z2063 u72 72) u120 120),(R u128 Z3246 128)⟩,⟨Z909,Z1534,Z2357,Z3517⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4065,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1118 7),(R (R Z1745 u66 66) u114 114),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z579,Z4159,Z579,Z579⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1935 70),Z2821⟩,⟨Z751,(R (R Z1451 u61 61) u157 157),(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),(R u128 (R Z3315 u120 120) 128)⟩,⟨Z942,Z1553,Z2378,Z3642⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4084,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1155 71),(R (R Z1798 u67 67) u107 107),Z2682⟩,⟨(R Z627 u69 69),Z1381,(R u7 Z1973 7),(R u56 Z2862 56)⟩,⟨(R Z791 u72 72),Z1485,Z2276,Z3375⟩,⟨Z990,Z1575,Z2396,Z3773⟩⟩⟩,⟨⟨⟨⟨Z161,Z4031,Z161,Z161⟩,Z1045,(R u128 Z1626 128),Z2450⟩,⟨⟨Z503,Z4114,Z503,Z503⟩,(R u57 Z1229 57),Z1850,(R Z2750 u125 125)⟩,⟨(R u70 Z676 70),Z1406,Z2022,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z876,Z1513,Z2337,Z3445⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4049,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1086 70),(R u105 (R u65 Z1681 65) 105),(R Z2511 u50 50)⟩,⟨⟨Z561,Z4142,Z561,Z561⟩,Z1312,(R Z1900 u69 69),Z2806⟩,⟨(R u71 Z720 71),Z1423,(R u121 (R u105 Z2107 105) 121),(R u128 Z3293 128)⟩,⟨(R Z919 u3 3),Z1538,Z2361,Z3546⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),(R (R Z4070 u50 50) u114 114),(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u7 Z1126 7),(R u43 Z1751 43),Z2647⟩,⟨⟨Z599,Z4166,Z599,Z599⟩,Z1356,(R u70 Z1944 70),Z2843⟩,⟨(R Z760 u8 8),Z1457,Z2262,Z3319⟩,⟨(R Z950 u67 67),Z1561,(R u43 Z2383 43),Z3663⟩⟩,⟨⟨⟨Z457,Z4089,Z457,Z457⟩,(R u56 Z1170 56),(R (R Z1824 u44 44) u164 164),(R (R Z2695 u114 114) u120 120)⟩,⟨(R u6 Z635 6),Z1385,(R u7 Z1978 7),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u1 Z802 1),Z1490,(R (R (R Z2301 u41 41) u61 61) u173 173),Z3382⟩,⟨Z998,Z1581,Z2406,Z3825⟩⟩⟩,⟨⟨⟨⟨Z187,Z4035,Z187,Z187⟩,(R Z1054 u69 69),Z1634,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4118,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u57 Z1235 57),Z1869,(R u56 Z2755 56)⟩,⟨Z686,Z1410,(R Z2033 u8 8),(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z896 u66 66) u114 114),Z1518,Z2342,Z3472⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4055,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),Z1698,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z567,(R (R Z4147 u50 50) u114 114),Z567,Z567⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1914 6),(R u56 Z2810 56)⟩,⟨(R u71 Z729 71),Z1429,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u128 Z3300 128)⟩,⟨Z926,Z1543,Z2367,Z3603⟩⟩,⟨⟨⟨Z421,Z4075,Z421,Z421⟩,(R u71 Z1139 71),(R u43 Z1763 43),Z2655⟩,⟨Z609,(R (R Z1372 u89 89) u123 123),(R u70 Z1950 70),Z2847⟩,⟨Z771,(R (R Z1477 u89 89) u125 125),Z2266,Z3325⟩,⟨(R Z975 u148 148),Z1565,(R u43 Z2387 43),Z3690⟩⟩,⟨⟨⟨Z466,Z4094,Z466,Z466⟩,(R u56 Z1178 56),Z1832,Z2707⟩,⟨(R u6 Z644 6),Z1389,(R u71 Z1993 71),(R u57 Z2927 57)⟩,⟨(R u1 Z811 1),Z1494,Z2311,Z3388⟩,⟨Z1003,Z1585,Z2416,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4021,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1025 u5 5),(R (R Z1609 u64 64) u160 160),(R Z2430 u107 107)⟩,⟨⟨(R u43 Z478 43),Z4100,(R u43 Z478 43),(R u43 Z478 43)⟩,(R (R Z1212 u72 72) u120 120),Z1839,(R (R Z2725 u61 61) u181 181)⟩,⟨(R u6 Z653 6),Z1394,(R u71 Z2002 71),(R u128 Z3097 128)⟩,⟨Z845,Z1502,Z2329,Z3417⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z4041 u50 50) u114 114),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1067 6),(R u1 Z1653 1),(R u128 Z2481 128)⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R (R Z4133 u50 50) u114 114),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1292 u58 58) u154 154),Z1883,(R Z2778 u50 50)⟩,⟨(R u7 Z700 7),Z1415,(R (R Z2060 u72 72) u120 120),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z903,Z1528,Z2351,Z3500⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4062,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1105,(R (R Z1742 u66 66) u114 114),Z2630⟩,⟨⟨Z576,Z4153,Z576,Z576⟩,Z1339,(R u6 Z1923 6),(R u56 Z2815 56)⟩,⟨Z745,Z1445,(R u43 Z2188 43),(R u128 (R Z3311 u120 120) 128)⟩,⟨Z935,Z1549,Z2374,Z3613⟩⟩,⟨⟨⟨Z434,Z4081,Z434,Z434⟩,(R u71 Z1150 71),Z1784,(R u56 Z2666 56)⟩,⟨Z619,Z1378,(R u7 Z1967 7),(R Z2855 u120 120)⟩,⟨(R Z786 u72 72),Z1482,(R Z2271 u107 107),Z3353⟩,⟨Z981,Z1571,(R u43 Z2393 43),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4027,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1039,(R u128 Z1617 128),Z2435⟩,⟨⟨(R u43 Z493 43),Z4108,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u57 Z1223 57),Z1847,Z2736⟩,⟨(R u70 Z668 70),Z1403,Z2011,Z3178⟩,⟨(R (R Z868 u2 2) u50 50),Z1510,Z2333,Z3430⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4046,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1074 6),(R u65 Z1673 65),(R u57 Z2503 57)⟩,⟨⟨Z555,Z4139,Z555,Z555⟩,Z1306,Z1890,(R (R Z2801 u114 114) u120 120)⟩,⟨(R u7 Z706 7),Z1419,(R u121 (R u105 Z2096 105) 121),(R u128 Z3247 128)⟩,⟨Z911,Z1535,Z2358,Z3519⟩⟩,⟨⟨⟨(R (R Z391 u41 41) u137 137),Z4066,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,(R u7 Z1120 7),Z1746,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z580,Z4160,Z580,Z580⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1938 70),Z2823⟩,⟨Z752,(R (R Z1453 u61 61) u157 157),(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),(R u128 (R Z3316 u120 120) 128)⟩,⟨(R Z945 u67 67),Z1555,Z2379,Z3645⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4085,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1156 71),Z1799,Z2683⟩,⟨(R Z628 u69 69),Z1382,(R u7 Z1974 7),(R u56 Z2863 56)⟩,⟨Z792,Z1486,Z2280,Z3376⟩,⟨Z991,Z1576,Z2398,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4032,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1048,(R u128 Z1628 128),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z506,Z4115,Z506,Z506⟩,(R u57 Z1231 57),Z1851,(R (R Z2751 u113 113) u125 125)⟩,⟨(R u70 Z677 70),Z1407,(R u56 Z2023 56),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z882,Z1514,Z2339,Z3446⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4050,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1089 70),(R u105 (R u65 Z1684 65) 105),Z2594⟩,⟨⟨Z562,Z4144,Z562,Z562⟩,(R (R Z1317 u89 89) u122 122),(R Z1901 u69 69),(R u56 Z2807 56)⟩,⟨(R u71 Z723 71),Z1426,(R u121 (R u105 Z2109 105) 121),(R u128 Z3294 128)⟩,⟨(R Z921 u3 3),Z1539,Z2363,Z3581⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4071,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1127 7),Z1752,(R u56 Z2652 56)⟩,⟨⟨(R Z601 u5 5),Z4167,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1365,(R u70 Z1946 70),Z2844⟩,⟨(R Z761 u8 8),Z1462,Z2263,Z3320⟩,⟨Z951,Z1562,Z2384,Z3665⟩⟩,⟨⟨⟨Z459,Z4090,Z459,Z459⟩,(R u56 Z1172 56),(R (R Z1825 u44 44) u164 164),(R (R Z2696 u114 114) u120 120)⟩,⟨(R u6 Z638 6),Z1386,(R Z1979 u167 167),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u1 Z804 1),Z1491,(R (R (R Z2302 u41 41) u61 61) u173 173),Z3384⟩,⟨Z1000,Z1582,Z2410,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4036,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1057,Z1640,(R u128 Z2471 128)⟩,⟨⟨Z527,Z4120,Z527,Z527⟩,Z1269,(R Z1874 u5 5),(R u56 Z2756 56)⟩,⟨(R u7 Z691 7),Z1411,Z2038,Z3211⟩,⟨(R (R Z897 u66 66) u114 114),Z1519,Z2343,Z3488⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4056 u50 50) u114 114),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1097 70),Z1704,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z569,(R (R Z4148 u50 50) u114 114),Z569,Z569⟩,(R Z1321 u122 122),(R u6 Z1915 6),(R u56 Z2811 56)⟩,⟨(R u71 Z730 71),Z1430,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u128 Z3302 128)⟩,⟨Z928,Z1544,Z2368,Z3606⟩⟩,⟨⟨⟨Z424,Z4076,Z424,Z424⟩,(R u71 Z1142 71),(R Z1769 u3 3),Z2656⟩,⟨Z610,(R Z1373 u123 123),(R u70 Z1951 70),Z2849⟩,⟨Z772,(R Z1478 u125 125),Z2267,Z3327⟩,⟨(R Z976 u148 148),Z1566,(R u43 Z2388 43),Z3696⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4095 u50 50) u114 114),(R Z469 u66 66),(R Z469 u66 66)⟩,(R u56 Z1181 56),Z1833,Z2713⟩,⟨(R u6 Z647 6),Z1390,(R u71 Z1994 71),(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u65 Z821 65),Z1496,(R u105 Z2313 105),Z3390⟩,⟨Z1004,Z1586,Z2418,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4024,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1027 u5 5),(R (R Z1610 u64 64) u160 160),(R Z2431 u107 107)⟩,⟨⟨(R u43 Z481 43),Z4101,(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R Z1213 u72 72) u120 120),Z1841,(R (R Z2726 u61 61) u181 181)⟩,⟨(R u70 Z661 70),Z1395,(R u71 Z2003 71),Z3098⟩,⟨Z847,Z1506,Z2330,Z3420⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4042,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1069 6),(R u1 Z1656 1),Z2483⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4134,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1293 u58 58) u154 154),Z1884,Z2787⟩,⟨(R u7 Z701 7),Z1416,(R (R Z2061 u72 72) u120 120),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z905,Z1531,Z2353,Z3501⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4063,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,(R (R Z1743 u66 66) u114 114),Z2639⟩,⟨⟨Z577,Z4156,Z577,Z577⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1924 6),Z2817⟩,⟨Z746,(R Z1449 u157 157),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),(R u128 (R Z3312 u120 120) 128)⟩,⟨Z937,Z1550,Z2376,Z3632⟩⟩,⟨⟨⟨Z437,Z4082,Z437,Z437⟩,(R u71 Z1152 71),(R (R Z1794 u67 67) u107 107),Z2667⟩,⟨Z622,Z1379,(R u7 Z1968 7),(R Z2856 u120 120)⟩,⟨(R Z787 u72 72),Z1483,(R Z2272 u107 107),Z3372⟩,⟨Z984,Z1572,(R u43 Z2394 43),Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4029,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1041,(R u128 Z1622 128),Z2437⟩,⟨⟨(R Z495 u3 3),Z4111,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1225 57),Z1848,(R (R Z2747 u113 113) u125 125)⟩,⟨(R u70 Z670 70),Z1404,Z2016,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R (R Z870 u2 2) u50 50),Z1511,Z2334,Z3441⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4047,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1076 6),(R u105 (R u65 Z1675 65) 105),(R u57 Z2505 57)⟩,⟨⟨Z557,(R (R Z4140 u50 50) u114 114),Z557,Z557⟩,Z1307,Z1892,(R (R Z2802 u114 114) u120 120)⟩,⟨(R u71 Z714 71),Z1421,(R u121 (R u105 Z2098 105) 121),(R (R Z3263 u123 123) u125 125)⟩,⟨Z913,Z1536,Z2359,Z3521⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4068,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1122 7),(R u43 Z1748 43),(R Z2645 u123 123)⟩,⟨⟨Z590,Z4161,Z590,Z590⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1940 70),Z2824⟩,⟨Z755,(R (R Z1454 u61 61) u157 157),Z2260,Z3317⟩,⟨(R Z947 u67 67),Z1558,Z2381,Z3651⟩⟩,⟨⟨⟨Z450,Z4087,Z450,Z450⟩,Z1158,Z1800,Z2693⟩,⟨(R Z631 u69 69),Z1383,(R u7 Z1976 7),(R u56 Z2866 56)⟩,⟨(R u1 Z795 1),Z1487,(R (R (R Z2297 u41 41) u61 61) u173 173),Z3378⟩,⟨Z992,Z1578,(R u43 Z2399 43),Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4033,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1051 u69 69),(R u128 Z1629 128),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R (R Z4116 u50 50) u114 114),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u57 Z1232 57),Z1852,(R (R Z2752 u113 113) u125 125)⟩,⟨(R u70 Z679 70),Z1408,(R u56 Z2025 56),(R u128 Z3198 128)⟩,⟨(R Z892 u66 66),Z1516,Z2340,Z3469⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4051,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1091 70),Z1693,Z2610⟩,⟨⟨Z563,Z4145,Z563,Z563⟩,(R (R Z1318 u89 89) u122 122),(R Z1904 u69 69),(R u56 Z2808 56)⟩,⟨(R u71 Z726 71),Z1427,(R (R u105 Z2112 105) u107 107),(R u128 Z3296 128)⟩,⟨(R Z924 u3 3),Z1540,Z2365,Z3586⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z4072,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u7 Z1129 7),(R u43 Z1754 43),(R u56 Z2653 56)⟩,⟨(R Z602 u5 5),(R (R Z1370 u89 89) u123 123),(R u70 Z1947 70),Z2845⟩,⟨(R Z763 u8 8),Z1468,Z2264,Z3321⟩,⟨(R Z972 u148 148),Z1563,Z2385,Z3670⟩⟩,⟨⟨⟨Z460,Z4091,Z460,Z460⟩,Z1174,Z1828,(R (R Z2699 u114 114) u120 120)⟩,⟨(R u6 Z641 6),Z1387,(R u71 Z1988 71),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u1 Z806 1),Z1492,(R u105 Z2307 105),Z3385⟩,⟨Z1001,Z1583,Z2411,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4037,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1060 6),(R u1 Z1644 1),(R u128 Z2473 128)⟩,⟨⟨Z528,Z4121,Z528,Z528⟩,Z1275,(R Z1875 u5 5),(R u56 Z2757 56)⟩,⟨(R u7 Z694 7),Z1412,Z2039,Z3231⟩,⟨Z898,Z1520,Z2345,Z3489⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4057,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),(R (R Z1716 u2 2) u50 50),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z570,(R (R Z4150 u50 50) u114 114),Z570,Z570⟩,Z1322,(R u6 Z1918 6),(R u56 Z2812 56)⟩,⟨(R u71 Z732 71),Z1433,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u128 Z3303 128)⟩,⟨Z929,Z1545,Z2369,Z3608⟩⟩,⟨⟨⟨Z425,Z4077,Z425,Z425⟩,(R u71 Z1144 71),Z1773,Z2657⟩,⟨Z612,(R (R Z1374 u89 89) u123 123),Z1952,Z2850⟩,⟨Z777,(R (R Z1479 u89 89) u125 125),Z2268,Z3328⟩,⟨(R Z977 u148 148),Z1567,(R u43 Z2389 43),Z3746⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4096,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1184 u8 8),Z1834,(R (R Z2721 u61 61) u181 181)⟩,⟨(R u6 Z648 6),Z1391,(R u71 Z1997 71),Z3052⟩,⟨(R u65 Z824 65),Z1497,(R u105 Z2315 105),Z3412⟩,⟨Z1013,Z1587,Z2422,Z4017⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
