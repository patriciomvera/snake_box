import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2451806 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3539303) (lf 548883) (lf 548883)) (lf 3020251173) (lf 129207314768067) (lf 129758144315562)) (node (node (lf 47830433718291) (lf 119858042454056) (lf 47830433718291) (lf 47830433718291)) (lf 33538661720085) (lf 1008921229322191048) (lf 1657386792527724592)) (node (node (lf 12684894365) (lf 123159530176596) (lf 12684894365) (lf 12684894365)) (lf 11584834534455803985946) (lf 122610245001371) (lf 3547567)) (node (lf 99517413531813) (lf 4899512387) (lf 123710025162911) (lf 3440955))) (node (node (node (lf 368669) (lf 3473779) (lf 368669) (lf 368669)) (lf 15906218149) (lf 15906480331) (lf 8389500973)) (node (node (lf 963870386419851410) (lf 131953475846196) (lf 963870386419851410) (lf 963870386419851410)) (lf 30239992635415) (lf 186923151433748) (lf 3080313)) (node (node (lf 6375858207) (lf 136354072559706) (lf 6375858207) (lf 6375858207)) (lf 68723570810925) (lf 68725987057741) (lf 3326223)) (node (lf 95668787273890) (lf 47833655337027) (lf 53332690051153) (lf 3424585))) (node (node (node (lf 3422724115) (lf 3441021) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 7449731143) (lf 69826572574827)) (node (node (lf 7969822190145161560200) (lf 1523770) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813337) (lf 123709622509781) (lf 1711436585126035516)) (node (node (lf 123705863954589) (lf 139654620758136) (lf 123705863954589) (lf 123705863954589)) (lf 1564735) (lf 139103322218653) (lf 3178789)) (node (lf 101716705222821) (lf 1477224663142154308) (lf 1013431976714698912) (lf 3539285))) (node (node (node (lf 29139004497941) (lf 116558433779736) (lf 29139004497941) (lf 29139004497941)) (lf 131953275011240) (lf 53331750395977) (lf 132507192090799)) (node (node (lf 1286173) (lf 1917034) (lf 1286173) (lf 1286173)) (lf 136901614280873) (lf 136903761928345) (lf 17114710238)) (node (lf 11476983971) (lf 1144019321196298414) (lf 53332690001951) (lf 3178801)) (node (lf 10994736874783114616866) (lf 8560262138234951729288) (lf 136355549880520) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3457387) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 5436448843) (lf 68727060930667)) (node (node (lf 47832446984211) (lf 136350717116456) (lf 47832446984211) (lf 47832446984211)) (lf 11363464594523139899412) (lf 1794261) (lf 132507192074449)) (node (node (lf 14832607389) (lf 138552693194836) (lf 14832607389) (lf 14832607389)) (lf 105015911211163) (lf 53332555817045) (lf 3227913)) (node (lf 1368103) (lf 5167980613) (lf 140202699612375) (lf 3277119))) (node (node (node (lf 1417373) (lf 3375481) (lf 1417373) (lf 1417373)) (lf 3288719403) (lf 14832738501) (lf 132507057873069)) (node (node (lf 10330428900450345598996) (lf 102266795671606) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11437260579666835849238) (lf 14832803989) (lf 25233924152)) (node (node (lf 14966595743) (lf 131956428636256) (lf 14966595743) (lf 14966595743)) (lf 103916399665325) (lf 105180088500219139439820828) (lf 3162391)) (node (lf 1384489) (lf 5839069255) (lf 1585320401457250336) (lf 3195211))) (node (node (node (lf 10109040946669330530323) (lf 3359103) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 12819226791) (lf 14966989007) (lf 7584210991)) (node (node (lf 50031738724379) (lf 119859250413626) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136281) (lf 136903762043081) (lf 16980476092)) (node (lf 123156108132508) (lf 69823216672815) (lf 8265136760400524181660) (lf 3211559)) (node (lf 6789194545579406164104) (lf 128106595147973) (lf 23891640356) (lf 3473751))) (node (node (node (lf 10182836931263069331474) (lf 128653061865496) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3557187603) (lf 12396644407632502292552) (lf 140203773485231)) (node (node (lf 6241361947) (lf 2080894) (lf 6241361947) (lf 6241361947)) (lf 1116994424628740264) (lf 9150562459341049888920) (lf 140203706269886)) (node (lf 2751766563) (lf 4765294659) (lf 69825364451415) (lf 3391797)) (node (lf 102815948431523) (lf 58829979623499) (lf 1925227) (lf 3514795)))) (node (node (node (node (lf 40134926082057) (lf 3375473) (lf 40134926082057) (lf 40134926082057)) (lf 11879686315) (lf 6241787981) (lf 68726792478797)) (node (node (lf 100615582834835) (lf 102266661453876) (lf 100615582834835) (lf 100615582834835)) (lf 103366442524820) (lf 1761475) (lf 1085498367919587536)) (node (node (lf 2214846487) (lf 128657222615126) (lf 2214846487) (lf 2214846487)) (lf 103366643761306) (lf 51133398294605) (lf 3260685)) (node (lf 3154436131) (lf 112713432342723) (lf 140202699579551) (lf 3490115))) (node (node (node (lf 148439304618014) (lf 3473785) (lf 148439304618014) (lf 148439304618014)) (lf 3154468903) (lf 1695823) (lf 139104396091565)) (node (node (lf 101715631349909) (lf 117659958689846) (lf 101715631349909) (lf 101715631349909)) (lf 105015642742935) (lf 188022797295686) (lf 16711876792)) (node (node (lf 12819095703) (lf 131957099724906) (lf 12819095703) (lf 12819095703)) (lf 139100906021021) (lf 123709890977949) (lf 3490073)) (node (lf 10920724715757726105608) (lf 113812943986883) (lf 123710025179345) (lf 3211601))) (node (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 16040714443) (lf 7449960527)) (node (node (lf 10404369013426501156891) (lf 136351925076026) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279021593) (lf 136904298930389) (lf 2089087)) (node (lf 2617548835) (lf 105015911309487) (lf 9298167940976408625308) (lf 3375401)) (node (lf 8560118009301034123400) (lf 128107668906181) (lf 24025874502) (lf 3391835))) (node (node (node (lf 117110136283283) (lf 139648178307096) (lf 117110136283283) (lf 117110136283283)) (lf 3959840803) (lf 123709085573325) (lf 1144046262788145326)) (node (node (lf 4093878293) (lf 123158724870216) (lf 4093878293) (lf 4093878293)) (lf 34638710399027) (lf 1558297154291458074) (lf 3219847)) (node (lf 29140078370853) (lf 13356277955) (lf 69825364418639) (lf 3522869)) (node (lf 129204361715875) (lf 12175256455500821782594) (lf 1630363545428901930) (lf 3457381)))) (node (node (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 7315628109) (lf 7584194605)) (node (node (lf 118209782210711) (lf 117659824472116) (lf 118209782210711) (lf 118209782210711)) (lf 1499191) (lf 981902380739608722) (lf 1085498367650955440)) (node (node (lf 4228112411) (lf 139652339056726) (lf 4228112411) (lf 4228112411)) (lf 33539064504349) (lf 68725718605853) (lf 3211535)) (node (lf 96218610196643) (lf 116561655931074) (lf 9371954918371161129118) (lf 3227975))) (node (node (node (lf 13825851550) (lf 3219847) (lf 13825851550) (lf 13825851550)) (lf 7449600047) (lf 5302214727) (lf 1135037413930401964)) (node (node (lf 7969714099905612644488) (lf 131953610063926) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855785096552431766) (lf 14967054551) (lf 68726792364093)) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (lf 1135011022429913260) (lf 123709890928845) (lf 3244315)) (node (lf 128104447402149) (lf 117661570228418) (lf 123709622460577) (lf 3391829))) (node (node (node (lf 29138736029715) (lf 100065759117336) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849705) (lf 8781650092566125297862) (lf 8523735087)) (node (node (lf 120409073868947) (lf 1736788) (lf 120409073868947) (lf 120409073868947)) (lf 101717107875993) (lf 136903762026649) (lf 210015244501054)) (node (lf 3422871587) (lf 140200551866527) (lf 69825498701915) (lf 3162411)) (node (lf 58827831877675) (lf 128107132035209) (lf 136905372803273) (lf 3277149))) (node (node (node (lf 117110136348821) (lf 1376296) (lf 117110136348821) (lf 117110136348821)) (lf 31339638579221) (lf 123709085556937) (lf 62129856946225)) (node (node (lf 10537361557) (lf 138551887888456) (lf 10537361557) (lf 10537361557)) (lf 34638576115755) (lf 122610379350219) (lf 3416479)) (node (lf 10773132750418941878306) (lf 1630403) (lf 140202833862875) (lf 3473719)) (node (lf 1053937981860438178) (lf 120410282221763) (lf 131407411765419) (lf 3408231))))) (node (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (lf 4094009387) (lf 981897982156300482) (lf 130857655943338)) (node (node (lf 47830836387863) (lf 123156577386536) (lf 47830836387863) (lf 47830836387863)) (lf 11363464596172608782372) (lf 1080978823360118984) (lf 132507192107241)) (node (node (lf 14832378013) (lf 128657088397396) (lf 14832378013) (lf 14832378013)) (lf 11584834533905444192282) (lf 14698504347) (lf 3383707)) (node (lf 94569275629730) (lf 46734412128323) (lf 140202833862863) (lf 3178813))) (node (node (node (lf 630813) (lf 3506547) (lf 630813) (lf 630813)) (lf 15906349229) (lf 14027432133) (lf 110016824881924623630434348)) (node (node (lf 1253401) (lf 136351522422836) (lf 1253401) (lf 1253401)) (lf 11437260579666835947558) (lf 186922681532436) (lf 25233924152)) (node (node (lf 10805829787) (lf 138553095848026) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 68725987057693) (lf 3391763)) (node (lf 100066833784994) (lf 4899528771) (lf 1585320401457348688) (lf 3457353))) (node (node (node (lf 1812127763) (lf 3473789) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 7449862223) (lf 62129856929871)) (node (node (lf 1269787) (lf 109963645616186) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 136903762043093) (lf 1711436585126035516)) (node (node (lf 123705863954585) (lf 139654889193596) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705591) (lf 139103053717709) (lf 3195173)) (node (lf 128105521160357) (lf 1477220814650114056) (lf 1013431976446263456) (lf 3359063))) (node (node (node (lf 46731190542357) (lf 117657945423896) (lf 46731190542357) (lf 46731190542357)) (lf 3691421747) (lf 62127843418185) (lf 140203907735759)) (node (node (lf 2214830107) (lf 1966192) (lf 2214830107) (lf 2214830107)) (lf 136901614280857) (lf 9150593986187843240136) (lf 17114710206)) (node (lf 93469629776035) (lf 1144019321196298398) (lf 69825498701903) (lf 3211569)) (node (lf 96218878664867) (lf 8560262142083443769480) (lf 136355549880488) (lf 3408225)))) (node (node (node (node (lf 1597603) (lf 3342701) (lf 1597603) (lf 1597603)) (lf 4094009381) (lf 5167996997) (lf 8389501035)) (node (node (lf 47832447049751) (lf 138549740404776) (lf 47832447049751) (lf 47832447049751)) (lf 11363464596172608667668) (lf 1745091) (lf 132507192074417)) (node (node (lf 8117414157133615939732) (lf 139652204838996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104466222637226) (lf 53332555817037) (lf 3178765)) (node (lf 2751782947) (lf 5704851525) (lf 140202699612367) (lf 3309887))) (node (node (node (lf 1679517) (lf 3408249) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 15906480325) (lf 139104127639757)) (node (node (lf 10330428896601853558792) (lf 1490998) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 105015777091751) (lf 990910679573102740) (lf 136904835801273)) (node (node (lf 10671579287) (lf 136354475212896) (lf 10671579287) (lf 10671579287)) (lf 103916399665309) (lf 105181121531399715726917660) (lf 3211543)) (node (lf 26940786663461) (lf 5839052867) (lf 1585320401323032608) (lf 3244363))) (node (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (lf 16040452263) (lf 16040730831) (lf 69826572574799)) (node (node (lf 50031738740763) (lf 123157785346106) (lf 50031738740763) (lf 50031738740763)) (lf 31339638497305) (lf 119311441666201) (lf 16980345020)) (node (lf 123156108132504) (lf 69823216672799) (lf 9298167940976811344028) (lf 3227943)) (node (lf 8560118009301034123428) (lf 128107132035271) (lf 23891312676) (lf 3490135))) (node (node (node (lf 10182981046451145187346) (lf 131951596797976) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959873587) (lf 12396716465226540220488) (lf 1144046262788374734)) (node (node (lf 2214830101) (lf 116561655005256) (lf 2214830101) (lf 2214830101)) (lf 1116994424628641944) (lf 1794139) (lf 3162371)) (node (lf 29140078338083) (lf 5033730115) (lf 52232909938719) (lf 3424565)) (node (lf 129204227498147) (lf 50033081278531) (lf 1630363545496281162) (lf 3375461)))) (node (node (node (node (lf 145138219417609) (lf 3408241) (lf 145138219417609) (lf 145138219417609)) (lf 11611234469) (lf 7315529805) (lf 68726792478765)) (node (node (lf 100615985504407) (lf 1474612) (lf 100615985504407) (lf 100615985504407)) (lf 101167217803412) (lf 1761427) (lf 1085498367919587504)) (node (node (lf 4228128799) (lf 131955757547606) (lf 4228128799) (lf 4228128799)) (lf 104466155389082) (lf 68725718605909) (lf 3293453)) (node (lf 3691307043) (lf 117111478853827) (lf 9371954918371161194702) (lf 3178821))) (node (node (node (lf 1433759) (lf 3506553) (lf 1433759) (lf 1433759)) (lf 4228243499) (lf 5436465223) (lf 1135039063399416012)) (node (node (lf 119307817394325) (lf 119858981978166) (lf 119307817394325) (lf 119307817394325)) (lf 104465954168998) (lf 188022797295638) (lf 136904768684216)) (node (node (lf 14966579351) (lf 136355146301546) (lf 14966579351) (lf 14966579351)) (lf 139100905971885) (lf 139103053766869) (lf 3522841)) (node (lf 10920724719606218145800) (lf 118211393167559) (lf 123710025179297) (lf 3244369))) (node (node (node (lf 1237139) (lf 3506559) (lf 1237139) (lf 1237139)) (lf 1369121227842879528) (lf 14966972615) (lf 7449960495)) (node (node (lf 120407194837147) (lf 138550948364346) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974313) (lf 123709622493337) (lf 69826438225983)) (node (lf 2885984291) (lf 105015911309471) (lf 1826911) (lf 3408169)) (node (lf 8560118009301034107016) (lf 128106595131529) (lf 24025874470) (lf 3440987))) (node (node (node (lf 99516339658901) (lf 98967321215016) (lf 99516339658901) (lf 99516339658901)) (lf 3959840787) (lf 123709085573321) (lf 1144045712696787118)) (node (node (lf 6241361941) (lf 128656283091016) (lf 6241361941) (lf 6241361941)) (lf 34638710399003) (lf 12765570287955624935450) (lf 3227907)) (node (lf 3020234789) (lf 13624713411) (lf 69825364418591) (lf 3359031)) (node (lf 129205167055019) (lf 12175328513094859710530) (lf 131407546245323) (lf 3506533)))) (node (node (node (node (lf 11275534473) (lf 3359091) (lf 11275534473) (lf 11275534473)) (lf 12685025453) (lf 14027432139) (lf 68727060930637)) (node (node (lf 819742003801809042) (lf 119858847760436) (lf 819742003801809042) (lf 819742003801809042)) (lf 31339772698647) (lf 1744981) (lf 1085497268139327664)) (node (node (lf 6375596059) (lf 123159932829786) (lf 6375596059) (lf 6375596059)) (lf 68723570860085) (lf 53332555767885) (lf 3244303)) (node (lf 100616656707747) (lf 116561924366530) (lf 9371954918370892693662) (lf 3342663))) (node (node (node (lf 1204243) (lf 3375485) (lf 1204243) (lf 1204243)) (lf 11879702699) (lf 6375989323) (lf 1135039063399170220)) (node (node (lf 7969822190145161576596) (lf 136351656640566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104465886920854) (lf 14564384919) (lf 208915598770268)) (node (node (lf 53328528793625) (lf 138554572243056) (lf 53328528793625) (lf 53328528793625)) (lf 1135011022429913244) (lf 139103322218709) (lf 3277083)) (node (lf 101716705222823) (lf 1646665) (lf 1013431976714764496) (lf 3424597))) (node (node (node (lf 46730922074131) (lf 102264782405656) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 1712209) (lf 110621361578709332567638062)) (node (node (lf 837756402579759250) (lf 1753174) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297257) (lf 136904298930377) (lf 1720444884026638398)) (node (lf 3422904355) (lf 140200551833775) (lf 53332690034719) (lf 3195179)) (node (lf 58827831894059) (lf 8560262142083443769540) (lf 136905372803241) (lf 3342685))) (node (node (node (lf 954848893111279762) (lf 109962437656616) (lf 954848893111279762) (lf 954848893111279762)) (lf 33538661834789) (lf 132505178579145) (lf 1657386792662171728)) (node (node (lf 12684861595) (lf 139651399532616) (lf 12684861595) (lf 12684861595)) (lf 34638576115739) (lf 14832853195) (lf 3449251)) (node (lf 95119098552483) (lf 1663171) (lf 123710025195679) (lf 3506487)) (node (lf 1053944579064430763) (lf 129206375243971) (lf 130857723322570) (lf 3424615))))) (node (node (node (node (node (lf 141841429446674) (lf 3391851) (lf 141841429446674) (lf 141841429446674)) (lf 3288703013) (lf 1053955576194228418) (lf 1941613)) (node (node (lf 47832447000599) (lf 128654135607336) (lf 47832447000599) (lf 47832447000599)) (lf 11363464596172608782356) (lf 1080987069898670284) (lf 132507192107217)) (node (node (lf 12684861589) (lf 131955623329876) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 999920078253801626) (lf 3178761)) (node (lf 98967590576290) (lf 5704818755) (lf 140202833862815) (lf 3277117))) (node (node (node (lf 630829) (lf 3539315) (lf 630829) (lf 630829)) (lf 8707709976289488486564) (lf 14832771277) (lf 139104396091627)) (node (node (lf 18143619768341) (lf 138550545711156) (lf 18143619768341) (lf 18143619768341)) (lf 11437260579666835947542) (lf 1531274456545656852) (lf 25233924152)) (node (node (lf 10805829783) (lf 139652607492186) (lf 10805829783) (lf 10805829783)) (lf 11658617006051033448476) (lf 68725718556749) (lf 3522835)) (node (lf 100067236446375) (lf 47834058006599) (lf 1585320401457348640) (lf 3490121))) (node (node (node (lf 3422740499) (lf 3506557) (lf 3422740499) (lf 3422740499)) (lf 12819226795) (lf 14027448523) (lf 8523751535)) (node (node (lf 50029859676187) (lf 116560715481146) (lf 50029859676187) (lf 50029859676187)) (lf 31339772715033) (lf 123709622509769) (lf 139104127525053)) (node (lf 123705863938201) (lf 69823216705583) (lf 139103053717661) (lf 3227941)) (node (lf 128104447385737) (lf 1477224663142154248) (lf 1013430876934635680) (lf 3408215))) (node (node (node (lf 46732801155093) (lf 119856968712216) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 62128917192781) (lf 140203907735727)) (node (node (lf 1946378261) (lf 2031736) (lf 1946378261) (lf 1946378261)) (lf 136901614182553) (lf 8265118743802991411352) (lf 17114579134)) (node (lf 1351717) (lf 1144019321196232862) (lf 69825498701855) (lf 3326257)) (node (lf 102816082665643) (lf 8560262142083443753096) (lf 131957033337000) (lf 3440993)))) (node (node (node (node (lf 13020446866) (lf 3162479) (lf 13020446866) (lf 13020446866)) (lf 7315234853) (lf 7315497035) (lf 7315742797)) (node (node (lf 10256632915856673923090) (lf 139649252048936) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 103916265447589) (lf 1745043) (lf 132507057856721)) (node (node (lf 1302559) (lf 119861129461846) (lf 1302559) (lf 1302559)) (lf 104466222637210) (lf 68725987057755) (lf 3195149)) (node (lf 3154452519) (lf 5704884293) (lf 140202699612319) (lf 3350935))) (node (node (node (lf 1679533) (lf 3424633) (lf 1679533) (lf 1679533)) (lf 4228259887) (lf 15906611405) (lf 139104127639725)) (node (node (lf 119307280507029) (lf 109963377180726) (lf 119307280507029) (lf 119307280507029)) (lf 105015777091735) (lf 1761367) (lf 16712007896)) (node (node (lf 12819095707) (lf 138553498501216) (lf 12819095707) (lf 12819095707)) (lf 139100906021045) (lf 123709890977997) (lf 3227927)) (node (lf 22542605918217) (lf 5839118407) (lf 123710025212121) (lf 3342667))) (node (node (node (lf 10403094675) (lf 3408255) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 13893198023) (lf 69826572574767)) (node (node (lf 50031738707987) (lf 128655343566906) (lf 50031738707987) (lf 50031738707987)) (lf 66524279119913) (lf 136903762043033) (lf 139104060407996)) (node (lf 123156108116120) (lf 11732412989545260630046) (lf 9298167940976811278492) (lf 3309863)) (node (lf 8560081976655523119240) (lf 128106595147913) (lf 195720318058532) (lf 3539287))) (node (node (node (lf 117108257235091) (lf 136349643374616) (lf 117108257235091) (lf 117108257235091)) (lf 3691405347) (lf 12396716473473078771788) (lf 1144046262788374702)) (node (node (lf 4093911069) (lf 117661166649416) (lf 4093911069) (lf 4093911069)) (lf 1116994424494424216) (lf 52233044189259) (lf 3187075)) (node (lf 3020202019) (lf 5033746499) (lf 69825364451407) (lf 3473717)) (node (lf 129205167038635) (lf 58829979639883) (lf 1630363545496281130) (lf 3391845)))) (node (node (node (node (lf 145140366901257) (lf 3441009) (lf 145140366901257) (lf 145140366901257)) (lf 12684992683) (lf 6241755205) (lf 8389533805)) (node (node (lf 118209782161559) (lf 109963242962996) (lf 118209782161559) (lf 118209782161559)) (lf 103366241058964) (lf 1794243) (lf 8892402629997261095088)) (node (node (lf 6375612447) (lf 136353804124246) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 51133398294557) (lf 3326221)) (node (lf 3691372583) (lf 117111747322053) (lf 8265145767599913156766) (lf 3342661))) (node (node (node (lf 1695903) (lf 3539321) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 6376005711) (lf 1135039063399415980)) (node (node (lf 101715631349897) (lf 123157516910646) (lf 101715631349897) (lf 101715631349897)) (lf 104465954168982) (lf 188022327394326) (lf 136904768684216)) (node (node (lf 14966841503) (lf 138554169589866) (lf 14966841503) (lf 14966841503)) (lf 139100905971869) (lf 139103053766861) (lf 3162395)) (node (lf 97318121824421) (lf 113263121064130) (lf 123709890961617) (lf 3342673))) (node (node (node (lf 1269907) (lf 92369177608216) (lf 1269907) (lf 1269907)) (lf 1369155862660497452) (lf 16040714439) (lf 69826438324303)) (node (node (lf 120409073885339) (lf 139650460008506) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 136903762026697) (lf 210015244632158)) (node (lf 3422855203) (lf 140200551866551) (lf 53332690034775) (lf 3457321)) (node (lf 1400875) (lf 128107668971721) (lf 24025546790) (lf 3490139))) (node (node (node (lf 117108525703317) (lf 100066832859176) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 132505178595529) (lf 1974385)) (node (node (lf 6241624093) (lf 131954818023496) (lf 6241624093) (lf 6241624093)) (lf 33539064487979) (lf 1558296054712582170) (lf 3326211)) (node (lf 3557105701) (lf 1614019) (lf 105784551419033653416149022) (lf 3408183)) (node (lf 129205167022243) (lf 12175328519692063703115) (lf 131407546245291) (lf 3539301)))) (node (node (node (node (lf 13423018121) (lf 3391859) (lf 13423018121) (lf 13423018121)) (lf 15906250925) (lf 13758980293) (lf 68727060930605)) (node (node (lf 963857191877664914) (lf 123157382692916) (lf 963857191877664914) (lf 963857191877664914)) (lf 34638307680295) (lf 51132995510293) (lf 3031090)) (node (node (lf 4228112407) (lf 128657491050586) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 68725987057749) (lf 3260687)) (node (lf 100617059377319) (lf 116561924391109) (lf 9371950412022486253726) (lf 3375433))) (node (node (node (lf 1543675923) (lf 3391869) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 7449731147) (lf 1957999)) (node (node (lf 7969822186296669536392) (lf 138550679928886) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 14967038103) (lf 208915598770236)) (node (node (lf 53328528777241) (lf 139654083887216) (lf 53328528777241) (lf 53328528777241)) (lf 1135011022429847708) (lf 123709890928797) (lf 3178785)) (node (lf 128105521160359) (lf 44535120453701) (lf 8302034753247350751392) (lf 3473749))) (node (node (node (lf 46731190509587) (lf 1245208) (lf 46731190509587) (lf 46731190509587)) (lf 97318457409704) (lf 53331750412361) (lf 140203907735787)) (node (node (lf 981871590655615122) (lf 1785946) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297241) (lf 123709622395033) (lf 1720444884026638398)) (node (lf 11208532131) (lf 140200551833759) (lf 53332690001999) (lf 3244331)) (node (lf 58827831861283) (lf 7969930299079227113608) (lf 132506789159081) (lf 3318163))) (node (node (node (lf 954862087519248530) (lf 116559507521576) (lf 954862087519248530) (lf 954862087519248530)) (lf 33538661834773) (lf 132506252353741) (lf 1657386792662171696)) (node (node (lf 14832345243) (lf 117661971955796) (lf 14832345243) (lf 14832345243)) (lf 11584834534455804051498) (lf 14832853147) (lf 3482023)) (node (lf 99517145063587) (lf 1613893) (lf 123710025162959) (lf 3522871)) (node (lf 1417261) (lf 129207314784459) (lf 130857723322538) (lf 3457383))))) (node (node (node (node (node (lf 1335443) (lf 3441003) (lf 1335443) (lf 1335443)) (lf 4094042157) (lf 1679437) (lf 7584194667)) (node (node (lf 47830836371475) (lf 131952670539816) (lf 47830836371475) (lf 47830836371475)) (lf 11363446580124630417428) (lf 1761493) (lf 132507192107185)) (node (node (lf 14832345237) (lf 136353669906516) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 1810525) (lf 3211529)) (node (lf 98967590600869) (lf 46734412161093) (lf 122610245099727) (lf 3309885))) (node (node (node (lf 147339658756124) (lf 3252619) (lf 147339658756124) (lf 147339658756124)) (lf 1433647) (lf 15906513101) (lf 132507057873101)) (node (node (lf 13745439023113) (lf 139650057355316) (lf 13745439023113) (lf 13745439023113)) (lf 11437233557518980268054) (lf 1531274456545656852) (lf 25233924152)) (node (node (lf 12819112095) (lf 128657893703776) (lf 12819112095) (lf 12819112095)) (lf 11658900734477227884572) (lf 68725718556701) (lf 3277077)) (node (lf 100067236438178) (lf 5302198343) (lf 12986944728738600452128) (lf 3162443))) (node (node (node (lf 3422773267) (lf 3539325) (lf 3422773267) (lf 3422773267)) (lf 16040452267) (lf 14027448519) (lf 7584211023)) (node (node (lf 32437539397651) (lf 117660227125306) (lf 32437539397651) (lf 32437539397651)) (lf 66524279136297) (lf 136904298930391) (lf 16980476124)) (node (lf 88521290514584) (lf 69823216705567) (lf 9298167940976811344076) (lf 3309861)) (node (lf 101716705222793) (lf 1477224663142137864) (lf 23891640388) (lf 3424599))) (node (node (node (lf 46732801187861) (lf 123155503644696) (lf 46732801187861) (lf 46732801187861)) (lf 3557187619) (lf 62128917192777) (lf 140203773485263)) (node (node (lf 4093878299) (lf 2064508) (lf 4093878299) (lf 4093878299)) (lf 833265998702641304) (lf 9150593986187843240088) (lf 140203706269886)) (node (lf 29139809902627) (lf 1144019320927797406) (lf 52232909938767) (lf 3375413)) (node (lf 129204361732267) (lf 1663051) (lf 136355079848104) (lf 3490145)))) (node (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 5436448837) (lf 7315742765)) (node (node (lf 10256777031044749778962) (lf 100067638165556) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 103366442524836) (lf 1794263) (lf 132506789224625)) (node (node (lf 2214846491) (lf 123159664394326) (lf 2214846491) (lf 2214846491)) (lf 855787295844155546) (lf 53332555816989) (lf 3244301)) (node (lf 3691323431) (lf 11953868503918762827842) (lf 140202699579599) (lf 3547567))) (node (node (node (lf 13691617436) (lf 3449251) (lf 13691617436) (lf 13691617436)) (lf 7449485359) (lf 8707854109071898132676) (lf 139104396091597)) (node (node (lf 101715631349911) (lf 116560447045686) (lf 101715631349911) (lf 101715631349911)) (lf 101717107859607) (lf 52232641372183) (lf 16712007864)) (node (node (lf 14966579355) (lf 139653010145376) (lf 14966579355) (lf 14966579355)) (lf 139100906021037) (lf 139103322218715) (lf 3277079)) (node (lf 10920724719606218145828) (lf 12027664488512367419458) (lf 123710025212113) (lf 3178833))) (node (node (node (lf 1220755) (lf 3441023) (lf 1220755) (lf 1220755)) (lf 8781505959783715651750) (lf 14966972619) (lf 8523735147)) (node (node (lf 10404224882845128286226) (lf 131953878499386) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279119897) (lf 123709622493385) (lf 139104060407996)) (node (lf 1335331) (lf 11732696719070832476190) (lf 9298154428528259072156) (lf 3326247)) (node (lf 8560118005452542083208) (lf 128107132035269) (lf 195720318058532) (lf 3359067))) (node (node (node (lf 99516339626131) (lf 138548666662936) (lf 99516339626131) (lf 99516339626131)) (lf 3691405331) (lf 114912858317001) (lf 1080995317913600174)) (node (node (lf 6241394717) (lf 119860189937736) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 1558297154291458122) (lf 3195139)) (node (lf 3557072931) (lf 1450199766641705027) (lf 69825364451359) (lf 3506485)) (node (lf 102816082649251) (lf 58829979607107) (lf 13355938164705535279146) (lf 3424613)))) (node (node (node (node (lf 145140367032329) (lf 3457393) (lf 145140367032329) (lf 145140367032329)) (lf 15906218155) (lf 7315497029) (lf 7584194637)) (node (node (lf 118209782145171) (lf 116560312827956) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163456660) (lf 1794195) (lf 1085498367919390896)) (node (node (lf 2080595991) (lf 138552827412566) (lf 2080595991) (lf 2080595991)) (lf 33539064504365) (lf 68725718605901) (lf 3162383)) (node (lf 10846928735012546469922) (lf 112163609419970) (lf 9371954918371161194654) (lf 3211591))) (node (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 7449747535) (lf 1080994218401956012)) (node (node (lf 6789122479188201341064) (lf 128655075131446) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101167352037526) (lf 1540282755446259734) (lf 2072701)) (node (node (lf 8191210140627843104918) (lf 139653681234026) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 851282596235411612) (lf 139103053766813) (lf 3195163)) (node (lf 92919941079177) (lf 117661167575234) (lf 123709890961569) (lf 3375445))) (node (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (lf 132503030849709) (lf 16040845519) (lf 8523735119)) (node (node (lf 120409073901723) (lf 1638472) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297269) (lf 119311307448473) (lf 210015244632126)) (node (lf 2886000675) (lf 140200551866543) (lf 53332690034767) (lf 3522857)) (node (lf 32438747504683) (lf 119311039013001) (lf 196819963920422) (lf 3195229))) (node (node (node (lf 117110136316053) (lf 102265856147496) (lf 117110136316053) (lf 117110136316053)) (lf 31339638579237) (lf 132506252353743) (lf 62129856946257)) (node (node (lf 10805813403) (lf 136352864600136) (lf 10805813403) (lf 10805813403)) (lf 33539064487963) (lf 1558297154224209946) (lf 3350935)) (node (lf 3557138469) (lf 13624729795) (lf 123710025195727) (lf 3424567)) (node (lf 837765199746654370) (lf 120410416455883) (lf 130307900137643) (lf 3359079)))) (node (node (node (node (lf 13423149193) (lf 3424627) (lf 13423149193) (lf 13423149193)) (lf 12684992677) (lf 14832738507) (lf 8389501005)) (node (node (lf 963870386017198226) (lf 128654940913716) (lf 963870386017198226) (lf 963870386017198226)) (lf 34638307680279) (lf 186923151433796) (lf 2039929)) (node (node (lf 6375596055) (lf 131956025983066) (lf 6375596055) (lf 6375596055)) (lf 68723570860061) (lf 53332555767837) (lf 3293455)) (node (lf 100617059360931) (lf 1630279) (lf 1843297) (lf 3408201))) (node (node (node (lf 1812111379) (lf 3416479) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 6375989319) (lf 7584211051)) (node (node (lf 7969822190145161576584) (lf 139650191573046) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772813353) (lf 999917878962077846) (lf 208915598639164)) (node (node (lf 1297054836638056472) (lf 138555109113976) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1135011022027194524) (lf 139103322218701) (lf 3277089)) (node (lf 128104447402121) (lf 40136939708425) (lf 1013431976714764448) (lf 3490133))) (node (node (node (lf 46732801122323) (lf 109961363914776) (lf 46732801122323) (lf 46732801122323)) (lf 131953275027628) (lf 62128917192783) (lf 132507192090831)) (node (node (lf 981886983818403986) (lf 1835104) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973658265) (lf 136904298930329) (lf 140203773386943)) (node (lf 11476967587) (lf 860289795624386718) (lf 69825498701911) (lf 3309867)) (node (lf 10994520702001000833058) (lf 8560226109437932765320) (lf 136904835670185) (lf 3342687))) (node (node (node (lf 1237015) (lf 117659019165736) (lf 1237015) (lf 1237015)) (lf 29140480991253) (lf 132506252353737) (lf 13577312605488510795824)) (node (node (lf 10805813397) (lf 119860995244116) (lf 10805813397) (lf 10805813397)) (lf 11584834534455804051482) (lf 14967070875) (lf 3514795)) (node (lf 99517413499043) (lf 46734143692867) (lf 140202833862871) (lf 3391803)) (node (lf 3288703019) (lf 129207314800843) (lf 1071986469458493610) (lf 3506535))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ac4a2c2c31125 0x252615e828f128f 0x252e24884930019 0x20a24a6c2d9017d) (w 0x1a74351881b1096 0x254637d8840929f 0x1c6401849538d76 0x1bbc41c871892ab)) (q (w 0x6544abc0050062 0xe2c47849598326 0x25761a186d692b7 0x257e316862b005d) (w 0x1e9c4b0c8370f5d 0x1c0c41486a092c7 0x1c5a4b3c7c312cb 0x5942e4496192c2))) (q (q (w 0x25ae425877292d3 0x1a9c151896d9052 0x1bac41b870a92df 0x25ce0028971804e) (w 0x124bac4010c01 0x18fc2e946eb8dd6 0x1bc6378870c92ef 0x1c6638c870d804e)) (q (w 0xba4bcc16502c5 0x17f430182230842 0x25f6198895e92f7 0x25c24bfc535005d) (w 0x1eda4b8c00502ee 0x1da414249818e06 0x162c01c49838df2 0x256c48049858b1a)))) (q (q (q (w 0x261e4c087c292b7 0xa8a4c4c4b30942 0x214152498b831e 0x263e37e87f0931b) (w 0x15c25049918b8e 0x265640c87fc9327 0x2244ac49978ef2 0x20fc41549998116)) (q (w 0x1b824cec7ed1337 0xd5c01c499f8cc6 0x108436349a186b2 0x269642587509347) (w 0x7bc18949a78fee 0x26ae0c481629353 0x26b62108217005d 0x200a4d7c24d0071))) (q (q (w 0x26c641d88039096 0x17b24d9c60b0bd5 0x7d430149b58c0e 0x26e622a89ae936f) (w 0x268a114c22903bd 0x137c35849a3883e 0x107c21686009377 0x172a4dec1090a9a)) (q (w 0x212c3fb49bf8716 0x99418d82829383 0x271616b82b69387 0x266e353899b0ed1) (w 0x159c4e3c3ad0961 0x1e6641387989393 0x1f1c4e5c82f109d 0x12c422185d0939b))))) (q (q (q (q (w 0x1bfc3d249cf875a 0x1c0c41486a88f4b 0x1d2e413874a93a3 0x20ac37c87ed0b95) (w 0x17424eac6a713a7 0x270441449d7874e 0x212c42449d98ba2 0x1db24eec82913b7)) (q (w 0xb8435949df931e 0x278e41f87b893c3 0x1fa43b749e58f3e 0xa1c4f4c7bf13cf) (w 0x1fc440c87bc93d7 0x1efa4f7c4a313db 0x27ce25189f18dfe 0xe24eec9dd0d49))) (q (q (w 0x27de2c889f58cca 0x1be44fcc82b0d49 0x1c043b849fb8f72 0x27fe4cd828293fb) (w 0x1fe2500c5590db1 0x1d440d84a038df2 0xed23a8c7730e06 0x124422386ad0796)) (q (w 0x131c2bf85c3097e 0x281e26186b0940b 0x282637c883d0d7d 0x20ac505c83f1079) (w 0x283e35486bf141b 0xad23aac6fd0ea9 0x204433e4a1185ae 0xc32509c8490e06)))) (q (q (q (w 0x192c36a4a15865a 0x12c422086d4942f 0x286e30a85c89433 0x1b2a39bc8390e6d) (w 0x1b5a50ec507062a 0x278250fc6d90886 0x20b43514a218bbe 0x20dc39a4a238df6)) (q (w 0x289637d882c8e6b 0x1ab2513c7eb0b95 0x272c36b4a298bb2 0x1cc63f487309397) (w 0x1fb2515c631005d 0x277436a4a2d907e 0x1da641f8768945f 0x1b523c1c783064d))) (q (q (w 0xb5c3584437886e 0x28ce1cf85d09463 0x1efc35f86ff1089 0x28d612480388dff) (w 0x27de37189f70dc9 0x1b5c51bc9651091 0x28ee2af86d89473 0x174a51ec3550619)) (q (w 0x19142e84a3f8c8a 0x290e4a887ba9483 0x26fa515c62f1455 0x1c0c5134a4593de) (w 0xd92513c6d71092 0x1faa523c1350492 0x195c36a4a4993b6 0x1c0638087569497)))))) (q (q (q (q (q (w 0x13c23abc6150d75 0x1bdc3904a4d8aaa 0x1c863ef86f78062 0x10da3efc62f005d) (w 0x20dc39e4437886a 0xea42e847298e52 0xcd419987de8e7b 0x1c7440787888fbf)) (q (w 0x2946018834d149f 0x1f0a529c9c10fd5 0x20bc3e34a559096 0x295e4e684b08f8f) (w 0x29661d4855f1476 0x1aea52dc84b0fd5 0x19743704a5d9082 0x29864ed883a94bf))) (q (q (w 0x1fc42e54a638d76 0x1aba37ec7bd0dfa 0xb8c3584a6585c6 0x29a64f1882a94cf) (w 0x1692535c3431475 0xecc25f4a6d8aaa 0x20643d14a6f8afa 0x29c651b86d88f47)) (q (w 0x1be4539c82b0d41 0x29de25187b914eb 0x1a4253cc19b056d 0x1a8253dc69b0482) (w 0x206c34e4a7d933a 0x2a0641d8a7f8e06 0x111434c4a838d82 0x14dc4bf4a8588a2)))) (q (q (q (w 0x2a1e214839a92ff 0x2a2626484db121d 0x2a2447884c711d9 0xbc2a086389513) (w 0x268c2014a8b885a 0x1b242a28a2a951b 0xabc1494a8f8d96 0xa419c42af82ba)) (q (w 0x10741cd43398676 0x20dc3d3433b86e6 0xfbc1f489728f4f 0x13bc06480cd1523) (w 0x2a4e0ec81dd09e2 0x2a562e389ed093d 0x29d441e4a978716 0x1fba54cc6bb14eb))) (q (q (w 0x2a762e38a9b92a6 0x27c42504a9f8716 0x182c35d4aa19066 0x2a961d484b09547) (w 0xf7a375c6ed0dd5 0x27bc2e346ed86fa 0x2aa653e85c6954f 0x1282555c38b0b8d)) (q (w 0x254c4164aad80ca 0x2abe16786a4905b 0x9a558c5530b81 0x18142e4470b8e16) (w 0x256255ac1651567 0x25943fb4ab780b2 0x2ae603284a292cb 0x17c42f6840d07e1))))) (q (q (q (q (w 0x2af604284b49577 0x1bba38cc7190061 0x181c2e346ef9072 0xa8c4e58776957f) (w 0x2b06135869c9397 0xa4a561c60b0d79 0xe342e34ac580ae 0x1752564c60d158f)) (q (w 0x18143674acb831e 0x2b3e28e86ba959b 0x174a568c3890b8d 0x119c3404ad38c9e) (w 0x2b5e233867a95ab 0x1fba56cc2d7051d 0x6ac33e495192a2 0x26064c0881a95b7))) (q (q (w 0x1b0256ec9511585 0x2b7e28e84a11486 0x1904570c55f0da9 0x2b9632785d095c7) (w 0x1c0c573c7eb0b91 0xe2c4f748499092 0x1fb42e44ae99556 0x1fb6352882b0df2)) (q (w 0x1722575c52f0d95 0x4ec2d44aed94fa 0x2bc617086ae95df 0xada579ca7d137d) (w 0x18f43704af585b6 0x2be61cf83de95ef 0x1b5257dc49701b5 0x29543b34afd8c82)))) (q (q (q (w 0x119c2aa85a295ff 0x2c0e1c5849e9603 0xa0a582c5070d8d 0x2bfc1424b07862a) (w 0x2c263e184b295ff 0x1edc0428b0b8e06 0x1c0c03f8b08961b 0x2c3e04284b29613)) (q (w 0x20a24fdc9fb0941 0x1f842d24b1194aa 0x172a3e1c7c30e06 0x261c24f4b1382ea) (w 0xea41c58b158962 0x1f1441f881c962f 0x64e0c985d29633 0x26fa58dc06513f5))) (q (q (w 0x2c760ba828313be 0x213c58fc82f0ff5 0x1dde41787769643 0x280c40e4b23909e) (w 0x1a74592c5d31407 0x119c2d14b27831e 0x2cae0c785d29653 0x1aca596c065050d)) (q (w 0x27043db4b2f8992 0x2cce30285c69663 0x1ee637c87b91605 0x213c36a4b358fc6) (w 0x1bee3fd86fb166f 0x1b5259cc6450da9 0x13345334b3b946e 0x296e52d8772967b))))))) (q (q (q (q (q (q (w 0xbaa59fc1750b91 0x1b8a174c2e900ee 0xa8c2e983410c7a 0x17423b9c7730fee) (w 0xb7405f4b418c7e 0x2d1650587e29687 0x2cea5a3c5a50d7e 0x288c4204b498c8a)) (q (w 0x2d2e41686a29447 0x1afa5a6ca610da9 0x212c4084b4f94c2 0x6c44d2881a96a3) (w 0x20f435d49a58d3a 0x20ec35d46f98df2 0x1f82381c7f70e06 0xc6c35f4b5394aa))) (q (q (w 0x2d5e03f84b696ab 0x1aea4d8c9b10bd9 0x1fa43f34b598c12 0x1b6459182a48fcf) (w 0x2cea5adc34304d6 0x18f434b4b5d8c9e 0x203c39f813e96bf 0x17425b0c0310e3a)) (q (w 0x1f245b1c8190ffa 0x2d9e1d48b658962 0x12d24ecc9d90d41 0x1c6c0184b698752) (w 0xa944cc82a28e37 0x1a843dc882a96d7 0x1c005849896db 0x2dbe52b86d48933)))) (q (q (q (w 0x17225b8c6450752 0x279c1424b738c0e 0x29a424f49e78f7e 0x119c1e04a698d42) (w 0x206440b4b758752 0x27464e887f6902f 0xf025bbc9950f91 0x2dee2338b798716)) (q (w 0x17f25bec38b094d 0x18545554b7f8c7a 0x2e0e30a867a9703 0xa923bec78f0ef9) (w 0x3b42d24b858eee 0x1e8641787a0970f 0x1c0e30a87031481 0x1b525b1cb6310a1))) (q (q (w 0x2e263e587e910a6 0x204a3f7c82f0fdd 0x1eea37cc67b0df2 0x1eea4a9c49f12a6) (w 0x185454f47bb905e 0x2e3618a86c09717 0x127a5c7c6190b91 0x27961c583c113ca)) (q (w 0x127a5c8c4670752 0x99414146fd8dfa 0x1c74407872e9727 0x2032397c031011a) (w 0x2c64258480d906e 0x4145154b958d3a 0x174452985c6972f 0x248426a88ee94a7))))) (q (q (q (q (w 0x2e6e1d48a529733 0x1a724efc9df0505 0x2e7e4618b9d84ca 0x2e7c26a8b9d11a1) (w 0x26464c888209743 0x1c5a5d0c37d1742 0x76c38c4717906e 0x5dc1f683e903b7)) (q (w 0x20242e685eb0bda 0x1a7441088190fe2 0x234401c8265021a 0x2e8435689331242) (w 0x28ac07083311736 0x1a0c302866506fa 0x18f432e86630d8e 0xfa40ec81da8b9b))) (q (q (w 0x1f142f585ed1392 0x207440c883f1012 0x9940edc69d1042 0x434070833111a2) (w 0x24cc49080391456 0x25e42e44ba18c0a 0x1ff42e98189001a 0x2e8e41088190fe2)) (q (w 0x2d942aa8b9d1195 0x2e765d18b9f0752 0xea434e8a030ba1 0x2e645cfc2651407) (w 0xcc40fd8b9d1192 0x135411186051456 0x2c3a5cccba109a2 0x2e6258ccac11632)))) (q (q (q (w 0x1734255848b091a 0x198c3638b970cca 0x1736244863d0cba 0x2e66282837b0809) (w 0x76c47f4b9d930a 0x3ec4628265173a 0x18bc51580e10662 0xe4363810d0c0a)) (q (w 0x198c31e85cd1206 0x2ada0edc65d0cca 0x174c1428381074e 0x1ff43b385c70ba2) (w 0x206c40c884b0fe2 0x9942e6cac11042 0x2314457886111d6 0xd7415e84cd0992))) (q (q (w 0x1b9435786ad0662 0x164430286831456 0x241c01c86c7021a 0x1994331863d11fa) (w 0x121c48a47fd862a 0x5d44ef8b3e956f 0xb6c2e688b093bf 0xc5431e89df10fe)) (q (w 0x218c35782bd0c0a 0x43426a88ed09b2 0xcc446382650072 0x1a0c35684c31456) (w 0x76c3fe86c7156e 0x12820edc6630cca 0x23bc3c785090f82 0x3ec1428b9d0ee2)))))) (q (q (q (q (q (w 0x2a2442f8a2b00ca 0xc5433286630cba 0x1dca2e6c6c70c5e 0xb6c0e688590312) (w 0x1940b28855003a 0x20643b682850506 0x171c3f587f11096 0xc542e6838b163a)) (q (w 0xaf435686870c0a 0x173636386830d5e 0xd743b8c5910dc9 0x1ff645487738072) (w 0x1dc601c89a10ee1 0x109436347fd8ffa 0x2ade3468a898902 0xe2c4c8c9910d39))) (q (q (w 0x2e7643d887d163b 0x2e744ef82bf1155 0x99413188a89743 0x18142438ba11747) (w 0xc541af823f0d2e 0x2e961ad80389743 0x17642ed8ab71742 0x1b842c785910afe)) (q (w 0x2e941734ba18dc6 0x18bc2404ba784ea 0x8fc5d4c6930d32 0x13245d382db06be) (w 0x2e8435786ad099a 0x1b8c2bf858f0b22 0x1a145444ba18dc2 0x1a7c2e681da9513)))) (q (q (q (w 0x99413187fc83b7 0x1ab426681da8b9b 0x173425686c70d06 0x76e5d086630cca) (w 0x17360ba838b0df9 0x76c0848275066d 0x281424385488ffb 0x164437281270262)) (q (w 0x19943fe802d0072 0x76c0848ba10cc6 0x132451441db891e 0x231458188c28ffb) (w 0x2e9e58188d69743 0x1fc440c87bd11b2 0x2e8c5ce81750b92 0x1644547803906b6))) (q (q (w 0x1a0c37086e30b1e 0x1b2c28386ad0bb6 0x1ff40ed86c90c0a 0x16442c780388fe3) (w 0x96433286989757 0x2ebe1c588d6975b 0x2ec646c8a95952a 0x2ec25d9c58f133d)) (q (w 0x1ff40ed86cb0a0e 0x19941ab86e29763 0x2ec45dbc771176b 0x1fa44114bb19766) (w 0x76a3dfc7bf0d3a 0x2ec430286c9176e 0x1fc20edcbb30ffa 0x2ecc0ed84c3176e))))) (q (q (q (q (w 0x1abc3ef82e683b7 0x1fc636386cb0d06 0x206c5604bb18a0e 0x230c456881b9096) (w 0x1bf42e4838b0fd6 0x1524083829502ca 0x2ede30286c50c5e 0x1b2434d833304b9)) (q (w 0x2ee635782e7176e 0x22b40c78b251581 0x1bf41c588c310f6 0x252c0fd816302ca) (w 0x1b240848549005a 0x2a2431e8bb90d06 0x297c3f88bb1034a 0x2ecc01c85910dc2))) (q (q (w 0x268446c87fd091e 0x121c0938a0506ba 0x12441da84bf099a 0xe42c881310ffa) (w 0x260456047f19766 0x225c1c58509093e 0x2244447889b113a 0x176c35782e1112a)) (q (w 0x268424781db0fe2 0x121c0938a0506ba 0x2ecc01c81310ffa 0x20fc40e869c8fe3) (w 0xa8c4c0c775103b 0x2172502c18f0682 0xaf416286b1099a 0x121c5ce4a05940a)))) (q (q (q (w 0x1a5c1358a050c0a 0x1b842bf8ba9156e 0x2ecc3f88665047e 0x2edc4624a058ffa) (w 0xcd43658a8f0a0e 0x1a5c50288911456 0x1b842bf8ba9156e 0x1fc4332823f06b6)) (q (w 0x2ecc0ed848f1342 0x2edc4574a058ffa 0xcd43658a8f0a0e 0x1a5c502888f1456) (w 0x1b842bf8ba9156e 0x1fc4332823f06b6 0x2ecc0ed848f1342 0x15fc5d485db0ffa))) (q (q (w 0x1fc4332823f0dc2 0x2ecc4fb8bb30ffa 0x1fc62ed8af083b7 0x1ea4fbc4270901) (w 0x2816149828f020a 0x119c31f86090cf5 0x2ade09a83649513 0x2b06015802d066d)) (q (w 0x2c9629f8541005d 0x2e762a28543005d 0x1b5a5d4c3531371 0x15cc36c4bb196c6) (w 0x2e1c35f4bb78696 0x2e1e42087e50a46 0xd861b1803306c1 0xd8e01580290c6d)))))))) (q (q (q (q (q (q (q (w 0x174a5dcc95d1155 0x18d23fdc82f0ff6 0x25ea319c633005a 0x18d6189830b01f6) (w 0x19f435e8a0b1025 0x1fde5a887f69777 0x116c1ee4b518cf6 0x7544da4bbd86fa)) (q (w 0x9440c481c8977f 0x2f0e0fa830a9783 0xc25e2c5591675 0x1b524b0c46b12c2) (w 0x293c1a74bc78c9e 0xd3e32386490062 0xc2a527c55f1675 0x20f435e4b3b8426))) (q (q (w 0x298435e483d907e 0x2f2e28686ba9793 0x2f3600c84e1017d 0x6125e7c1610615) (w 0x138435a418582be 0x240a5e9c5df17a3 0x7cc1854bd58c0e 0x9c378876297af)) (q (w 0x1bbc00246f184a6 0x1a4c21386988ddf 0x2f6e28688fe97b3 0x12c25eec6090d79) (w 0x1f743894bdf8ad2 0x159436c4713804e 0xc8c35f4be18696 0x15fc3724be38a46)))) (q (q (q (w 0x2f9e2a986e497cb 0x7e25f4c5790dc9 0x1c5c0184beb842e 0x2fb60f6830a8e2f) (w 0x2fbe3138629005d 0x20aa5f8c12f0619 0x20fc402483d907a 0x1dae417876a900b)) (q (w 0x1a925f9c0190181 0x2064404483d907a 0x2066160898c9013 0xf8a5fac3ff08b1) (w 0xef433d4bf78032 0x1a4c225869a97f3 0x115c224869897f7 0x2ffe1ff85fa97fb))) (q (q (w 0x97a600c02d067d 0x7fc1144c038422 0x616109818483ff 0x2f4a114c2e51799) (w 0x18fc39e4bcd85ca 0x2c6e1678b1a97a7 0x121a7c645069d 0x1bd400246f38de6)) (q (w 0x1bd63888026800b 0x9a387c70f004d 0x1c7401840278e2a 0xc638f80308e23) (w 0x12238ac7250091 0x1e441b740498e46 0x1c76410869c86df 0x1a7238fc81f0d39))))) (q (q (q (q (w 0x209434e47239046 0x1c963f487ca8d3b 0xdba3c8c7e90fa9 0x1e3c399436f8fd2) (w 0x1c563c787148e67 0x1dfa3c7c84b0f9d 0x20fc3e8477f907e 0x12641f80488f97)) (q (w 0x1d6238fc82f0e3d 0x20e43a14759906e 0x1d6e41c875a8e87 0x1f5a3d4c8390f51) (w 0x209c38447cf9072 0x1cb6413872c8e13 0x1bca3a2c8270e89 0x203c37a46f3904e))) (q (q (w 0x1c4640787108deb 0x1d3a018c7dd0061 0x1e343b2474f8f1a 0x163c680048ecb) (w 0x300a013c78d004d 0x5cc2e4478d8476 0x17ec10b86028fa3 0xa4410f81828fab)) (q (w 0x1f7603887d78526 0x18ea3f4c1751385 0x1f72407c5fb0faa 0x21445947dd800e) (w 0x18fc493481f90ca 0x208e1ca83dc9043 0x164a412c1330139 0x166a2c9c597006a)))) (q (q (q (w 0x115c33885978066 0x20be1a186d8904f 0x20de30a860b1261 0x17aa41cc60b0b8d) (w 0x182c49b483f8c7e 0x22aa4e1c5c71097 0xd0c4554c03905e 0x301e60188c0980b)) (q (w 0x7da604c4530771 0xdc22786030faa 0x30365f785fa9817 0x303e0fa8bef0bf9) (w 0x3046123824b02c5 0x304e497850d1249 0x215260ac60b116d 0x216260bc2c9058e))) (q (q (w 0x305e60b887505a2 0x3066232845f0e31 0xf8a60dc1f50c69 0xa8a60ec44908a6) (w 0x15544924c1f84d6 0x2432492c92f1232 0x243a610c5590abe 0x2494610891b0ad2)) (q (w 0x21cc1618874924b 0xb1c166888e9843 0xb344494c219842 0x1cdc4aa4c2390f2) (w 0x12843dd87d2984b 0x4fc07180eb09e2 0x169421b87110e7e 0x20aa613c5090b46)))))) (q (q (q (q (q (w 0x30ae1328c29903a 0x309c4324c2d8d42 0x155447e4c2f90ce 0x2262618c90111fe) (w 0x2274619c89b0aaa 0x30de1c6849e986b 0x99440e4c398a36 0x2c163028b049877)) (q (w 0x1cfa61ec0050f35 0x310609f8c3f8dea 0x3242048065062e 0x13c427784a11726) (w 0x1a743e989f113fa 0x5d4132871f0e46 0x4fc394808c9887 0x1ca608880c9019a))) (q (q (w 0x1ca4278871f0fa5 0x44462182bf0596 0x1f8c25985a30b4a 0x9942848c3b0f8a) (w 0x249446d88df1887 0x311e40e884c988b 0x311443c4c49905e 0x1f42622c8d911ba)) (q (w 0x1eac38783f30c1e 0x10e440e82710de6 0x31144494c4b945a 0x313616e86ae988b) (w 0x44402180e3019d 0xe34322846a989f 0x1eec5d0849f0776 0x1cec62784f10fa6)))) (q (q (q (w 0x8e437b87110f6a 0x1b6436a84330222 0x12c425985a30b4a 0x14243e287e3109a) (w 0x2e8646288cb1192 0x1ce613386f30e71 0x12cc08b881d019e 0x309661280ce98a3)) (q (w 0x1694089843d0472 0x214c3f086d90daa 0x17c628872514aa 0x13c4277838500ce) (w 0x278c3e5849f0942 0x232446385091742 0x232c46288d51122 0x17b25d0c925188a))) (q (q (w 0x31163c788031526 0x311a5d0c6e51741 0x30ec4394c5384ca 0xf41b6840b1896) (w 0x13bc24f85a501d6 0x312e3e585090942 0xaf416e8b6b10e9 0x215443d84e10d62)) (q (w 0x127c032838b070a 0x27c42d184330942 0x1c8c5ca87750fc6 0x14241328c43103a) (w 0x23741a088df1126 0xb744c588b098ab 0x23b427086b1057a 0x127c032838b10c6))))) (q (q (q (q (w 0x30ec3ba87bf0942 0x243c1328c578a12 0x315443f890d1132 0x253a62ac8d90682) (w 0x316e1668c5984ca 0x3176441892b113a 0x12cc27882c30e51 0x1e442d286a3155e)) (q (w 0x1c8c3f088290e4a 0x1424621888914fe 0x316c4904c4384ca 0x310e6218c5f9102) (w 0x1f9c2588c4b0965 0x20a441989e314aa 0x228c44d86a11056 0x2262621cc5d1886))) (q (q (w 0x310c48a887f18b6 0x225c62d89069887 0x310e62a8c4310fa 0x312e46f855511b9) (w 0x21fc4868c57121d 0x30d413283411896 0x245462d887e9897 0x30d462f8c5d0aaa)) (q (w 0x30d66218c311896 0x310e16e84e10d61 0x13c2625c2bd0d61 0x230262ac7cb18a2) (w 0x2e4a5d0cba1186a 0x30d6179813f0596 0x2e4c01e82cb00d5 0x142c38583170512)))) (q (q (q (w 0x30d2035c2650a1e 0x1ac27885a50192 0x1c4438b87270e7e 0x4741a286d50882) (w 0x1e4442684b311d2 0x2e543f087670e4a 0x126c53f8723103a 0x23a2035c17504ca)) (q (w 0x207442682898db2 0x1ae43c806b04ca 0x224a066c0cd12e5 0xb74358406b80d6) (w 0x217439fc4d90a17 0x1ae03588de986b 0x315e35882dd10b9 0x237262ec26b188d))) (q (q (w 0x2942d2406b80d6 0x249403588da98c3 0xd1c1a2871880d7 0xbbc0358ba098c7) (w 0x135c1ed406b8b26 0x2e8632288e28b27 0x1282632c3430549 0x2ca2633c0650a12)) (q (w 0x4242a44c6996a6 0x31b65d086d498d7 0x2b4a637c7a70e15 0x5c41414c71831e) (w 0x25415a4171862e 0x118623085a298e7 0x31d60c6818b12ad 0x1aa63bc4c30d59))))))) (q (q (q (q (q (q (w 0xd1c36c4c79890e 0x31f62ac88dc98f7 0x188e31180271015 0x1b24365854512bd) (w 0x2c0a63fc8e11017 0x2ca44354c818a12 0x3216132871e9907 0x27ae03289eb1559)) (q (w 0xaf44f58c57180d 0xb2c4f54c878d62 0x30bc59a885e9913 0x321c26684c91912) (w 0xbcc1424c2f82ea 0x1f043c789fd09e2 0xb2c0328aad0f6e 0x30ba179c50904ca))) (q (q (w 0x99417788d90a12 0x239436c8345068e 0x30be6298c7d11ba 0xd141a382f3184d) (w 0x1a7c62f42f38db2 0x276c3f382f3184f 0x236435288291066 0x5c2179c879059a)) (q (w 0x317e166817184ca 0x321e28f851b0e19 0x30bc1798559184d 0x23a463c806b10f2) (w 0x144461b406b91be 0x1ae035889285e7 0x2362613c95f0d91 0x31e60358c2f8912)))) (q (q (q (w 0x2392644c1750b9d 0x119433d4c8b859a 0x441e34c8d8c2e 0xc640338284991f) (w 0x21442a4c9184ca 0x32560f585fc9927 0x325e42e84cd18ad 0x236a64ccc530da9)) (q (w 0x1945be4c9b891e 0x32762af8c9a96fb 0x19044714c9f9932 0x1a5c4714ca191c2) (w 0x168c09e845b1832 0x13845d34ca38b4a 0xd14651885d18ae 0x1f9c60386d9068e))) (q (q (w 0x7f410d89db13e2 0x2e4c19b87670ede 0x1b1c18a85070a6e 0x1dbe31e82ef0d92) (w 0x328e515895f1941 0x277a652c38b0b9d 0xc5443c860504ca 0x1dbc65185370d96)) (q (w 0x327c64e887902ea 0x1fac58480b68edf 0x328c2e781050202 0x141c36586c70c0a) (w 0x1b540ba838b162e 0x235c2af871f109e 0x315c27088db003e 0xb2c455885d192e))))) (q (q (q (q (w 0x21e43b782bd057e 0x10dc2d1476f84ca 0xe0e1c1849e9613 0x239264bc05f13f5) (w 0x1bca64fc76f18b2 0x1c2c6438383192e 0xe0e38b871b12aa 0x1c2c643838d094d)) (q (w 0xe0a64bc71712aa 0xe0e352882b13c6 0x328e1178237035d 0x329e64f876f1915) (w 0x2222654c9670965 0x1dbc64f8ca71846 0x327e266850a8edf 0x23a2573ca7f15cd))) (q (q (w 0x540d8476f8ede 0x1dbc03540158316 0x157c59c406b98f2 0x1ae03588e68edf) (w 0x237a63cc64f124d 0x157c259406b80d6 0x32ae1c583c2994f 0xe14385805d0ddd)) (q (w 0x321c4fd849f071a 0x224a656c71712aa 0x158c584406b80d6 0x2d5464288409613) (w 0x292a658c51d195f 0x2862659c57114ae 0x265438e4a198ae2 0x32de65888de996b)))) (q (q (q (w 0x17c2504cb980d6 0x32f603384a09977 0x12ca65fc1130b49 0x123c47e40438086) (w 0x148462085a89983 0x330e2b18b09086e 0x255265cccb9185d 0x12ca661c70d1986)) (q (w 0x254435e4cc5807a 0x30d661a8c04998f 0x1ac2230c52108c1 0x1bd43ec4cc989b2) (w 0x298436c45298a52 0x14342ac87d996aa 0x333628688dc9997 0x1fa44fe884716aa))) (q (q (w 0x21e446f8cb900d6 0x2f6e28e8bda908f 0x32ba667cc9f1249 0x322c4234cd197b6) (w 0x22cc39f886499a7 0x334461a8cd299ab 0x211c1658cb900d6 0x144c5408b54986b)) (q (w 0x24ac433873f1202 0x1ac61a891b116a 0xb3415f8cb904ca 0x2d5261ac8470596) (w 0x2f6c3ec4cd194c2 0x24844328cd5199e 0x33423eccccb1166 0x333c48086d90a26)))))) (q (q (q (q (q (w 0x22d449588670e7e 0xb2c61a87d91236 0x32e403582bf059a 0x32ba3ecc879108e) (w 0x1ac65c87d91826 0x1f6620d848080d7 0x1af2423c18f12dd 0x25be18e89218c42)) (q (w 0x2c2418e84130e31 0xd1c35f86bb0b46 0x224a609c6d9068a 0x9ac632406b80d6) (w 0x319631087d0986b 0x32be1a3834512a9 0x236a65ccc8712a9 0x121c4924ccb890e))) (q (q (w 0x257c3674ccf8912 0x1a8c4b68c1e99a3 0x122446e496d831e 0x33560cf82b299a7) (w 0x169266bc4010019 0x2d8266cc5a90822 0x13c266dc5a51612 0x3bc2d44cdd8192)) (q (w 0x30fa077c4671652 0x168c088813f08ca 0x143c66e413f8b4a 0x33762338c8e987f) (w 0x3266fc51f1979 0x2382246c48b091a 0x125c0064ce18c0e 0x2542668b4299c7)))) (q (q (q (w 0x2fc07f81489687 0x29543ce4ce5817a 0x2d545a285a299cf 0xe9c5b18a4a968b) (w 0x326c46e43a78cae 0x33a61d084b096c7 0x33ae23284170cf5 0x1c3a673cce70781)) (q (w 0xea41e04ced8e12 0xdcc20e839699df 0x33c60c585d286e7 0x12ca679c18f183d) (w 0x1f1c3f384a118c2 0x2b6c2e44cf58f76 0x1af256dca3f0c2a 0x1afa67bc31d0c3a))) (q (q (w 0x33ee2918cf9863e 0x239267ec26514fd 0x123c46e4c5b98b6 0xe3430b8c8899ff) (w 0x340601387b49913 0x190436b4d0388d2 0x341e29d86ca9a0b 0x1b5a684c38b157d)) (q (w 0x34361a28d0b8c9a 0x2de621b843f16f1 0x1c72687c8170cf5 0x1c346448d11931e) (w 0x5c613281711922 0x344e55f8a4915f9 0x34562c0857d0071 0x128a62dcc5b10f1))))) (q (q (q (q (w 0x5d45b94d1793d2 0x34663e38aa496e7 0xc540328c7f11b1 0x1dac5b98b93050e) (w 0xb2c59c884f0fde 0x346e471817504ca 0x347661385410d95 0x2dcc5c988e1062a)) (q (w 0x213c15f87ef0ed6 0x346c62b8c071156 0x1dae47182ef02ea 0x32bc1c58d1702e1) (w 0x213c36c86d50c96 0x235c1658065190a 0x134426d885d11b2 0x239c471876b09be))) (q (q (w 0x15d23b5cc5b00d6 0x4465545758e42 0x321611183368e43 0x1b1c3658cab8202) (w 0x237268bc52f0b7e 0x2e144554d1b8ad2 0x23c6868c57109e 0x2554657806500be)) (q (w 0x5d40b882870e56 0x15bc66588d904ca 0x23e68d88dd0ada 0x312c0478a7f0ecd) (w 0x154c13282ef1a2e 0x1114241408f91c6 0x3ec08085050b82 0x1b2c5608223066e)))) (q (q (q (w 0x236a0b8c52f0d8e 0x136c0b8872b9a36 0x154c177808f098e 0x316c035876b11ce) (w 0x1ab41e78482811f 0x17142df84490846 0x21e20b8c53b0956 0x1e3c277408f811e)) (q (w 0x118c33d476b9076 0x1cce39987cc970b 0x1af442087ef0b91 0xc6c0ba86151897) (w 0x221a047c08f11c6 0xe945b74c5b8c2a 0x8040f04b6f8c96 0x23c43c415382a6))) (q (q (w 0x347e2b68a4a9a2f 0x16602c82690509 0x348621f812112a9 0x144c14289e90941) (w 0x1fdc33e49e98636 0x185411a822d147e 0x81c38647f78c8a 0x1af43fb8d2101ea)) (q (w 0x276c42186d70d76 0xef42e387eb131e 0x185433d867d08c6 0x1c3469043bd8c8a) (w 0xe2407a87f708c7 0x1aec35e86d70416 0x282c4ed85c90b8e 0x205440988110fde))))))))) (q (q (q (q (q (q (q (q (w 0xef61de86450c2a 0x1fbc40b8bf90b8d 0xef436a884f10a2 0x1bc21dec6450c2a) (w 0x82c20a822b01ea 0x2b6c35d86bd0cfa 0x205c2e485c7147e 0x21443f78b1f1416)) (q (w 0x191430a884f109a 0xebc2af846895b7 0x2fe621f8369081e 0x1aec20885a108d1) (w 0x2fe42e3898f1086 0x1c5c37b87af0f36 0x1fdc09086150cf6 0x1b5421f83bd0dae))) (q (q (w 0xaca1dec64515b6 0x82c2314bf985ae 0x1af4691c41501ea 0x282c2e485c70d76) (w 0xef440a88130fde 0x1b5c3fb86d50c2a 0x1c5a1dec64515b6 0x3d4105870b086e)) (q (w 0x20542e486bd0cf6 0x2c7c20a8a2d1416 0x174452987030ff2 0x1b5409087f7077a) (w 0x18543228adb0dae 0x1c0e133881c877b 0x25c23fbc3211241 0x102c1c7492182de)))) (q (q (q (w 0x2b6e1aa830a92e3 0x5c6080810502e1 0x16ec2e28129028d 0x5c401784271a4b) (w 0x14ec36386cb0446 0x34466888b7282e3 0x2faa693ca2d1025 0x34a61868311048a)) (q (w 0x8c6118815703bd 0xa9c151811d069d 0x1fac4e0896b0ba6 0xd3e1318b3f031e) (w 0x34ae18682150625 0xc424c1c9830ee9 0x1fe42e94d2d81fa 0x34c63f785c69a5f))) (q (q (w 0xee2699c47f0b89 0x279c2514d3586e2 0x10ac3634d3780ca 0xcbc1988b9d005e) (w 0xccc19a802e9a73 0xeac1d689569a77 0x34fe2ec83e49a7b 0x12d46a0cb770ba9)) (q (w 0xac01486389a87 0x351e03b82909a8b 0x5226a4c1770b91 0x49c3724d4b8252) (w 0x16ce0a681470b66 0x261e58789871559 0x35361c6838512e5 0x32ec0bb816f00ce))))) (q (q (q (q (w 0x35462ef86b29a9f 0x522634cc691549 0x354e06080bd024a 0x2bfe0328aff161d) (w 0x2af269bc38b1a6d 0x2aa6aac7230e4a 0xb9435847338e66 0x2d7a6acc4cd1aaf)) (q (w 0x174c302825108b6 0x26542e381b3078e 0x1de451687550f46 0x6ce0c78c1f0eea) (w 0x1fb25afc583133d 0x29d435e47ed82ea 0x2dbe2b88b6e9ab7 0x357632585630da9))) (q (q (w 0x357e07a80f10941 0x10462078411093d 0x2af26b0c63f164d 0x16343724d638752) (w 0x1bd43c283249acb 0x359e04584b2864b 0xa9a65fc561197d 0x29d435f4d698efa)) (q (w 0x35b61b583f09ad7 0x2e526b7c5250d75 0x1bd43c24d718752 0x30c1864785864e) (w 0x35d620a86ba9ae7 0xd2c152811f0db1 0x34be0c78d2e9aef 0x2c3655685691619)))) (q (q (q (w 0x279e03289e71559 0x2c3a6bcc5db05cd 0xe143794d7b8aaa 0x35fe09280a09afb) (w 0x12c2588cb111549 0xc4a6c0c571074a 0xd9a6c1c1f306ae 0x90c2fe4d85849a)) (q (w 0x362621f85d09b0f 0x12826c5c1f30625 0x144c35f4d8d8a26 0x364628385ba9b1f) (w 0x2ac26c9c32d0529 0x160c3704ab18272 0xdfe1bf89729b2b 0x20726cbc43308d9))) (q (q (w 0x141c35d4d9984de 0x3676134881c9b37 0x1ba26cfc2490341 0x45436c4da186aa) (w 0x197c2fd41158226 0x147424f4da387fe 0x369e2aa84b29b4b 0x1b8a6d4c5690db1)) (q (w 0x1c140094dab86aa 0x36b62b484b28e0b 0x1b5a6d7c45b07bd 0x5d44df4db18c9e) (w 0x6841258d869b67 0x36d63e38ca69b0f 0xa2a6dbc5711495 0x1b62030c32300c2)))))) (q (q (q (q (q (w 0x146435f428b8ade 0x1c861d487209b73 0xaea6ddc5790dc1 0x15542584dbd80fe) (w 0x36ca6e0c3a91b7f 0x17024f7c38b13de 0x15a457e4db38d0a 0x3716095809c9b87)) (q (w 0x1ab24f7c06513dd 0x25ca6e3c5d909b6 0x5ce0b9816982d2 0x2a62598ab10151) (w 0x2ac60c68ca30ba5 0x25540d782090e19 0x1f440b4420998ea 0x2ac410441698b92))) (q (q (w 0x2482104c17302d2 0x168a3e8c38d070a 0xb840c149218abe 0x27fa651c291052a) (w 0x3724ffc2c304c6 0x14ec3634dc981fa 0x373607d80da9b97 0x1b526e7cc290d41)) (q (w 0x343c4184dd18ad2 0x374e21583969a1f 0xd3a6a7cd4f0941 0x3f4187434f857e) (w 0xda42584dd58212 0x376667988c69baf 0x376e37288250575 0x2d946eec63f113d)))) (q (q (q (w 0x225445088990752 0xadc098809c9bbf 0x146c4904de18566 0x98c5ca446588ca) (w 0x379602988249bc7 0x379e351899d157d 0x169422e80ed0e31 0x2b4222ec4610b46)) (q (w 0x133c2dd44618c3e 0xcd43654ad188fe 0xcc45154de992be 0x30926f5c6cb0d8e) (w 0x13dc277811901d2 0x28ac19786c881d3 0x30966f58541164a 0x168c08c823912c1))) (q (q (w 0xe2c27886d91612 0x1f2c4ed87e7071a 0x20a44198bc514d2 0x2c262ac86a11056) (w 0x37b62168109005d 0x125c6f7c4950019 0x37ce00d83de9be3 0xb8c00d4df589ca)) (q (w 0x29542584df785c2 0x8b61168d0a9bf3 0xba685c223005d 0xa3c6fdc3290656) (w 0xa3c0828d0a9bfb 0x7d43004d0b8526 0xadc6cf82b49bff 0x380630385ea9b3f))))) (q (q (q (q (w 0x1aba701c32d0615 0x381e2ed8e0585b6 0x3826018874d032d 0x382e1f18d3507c9) (w 0x282706c6050d29 0x383e06080bf0096 0x36a250bc9db142d 0x28b43e24e11988e)) (q (w 0x385628e8a9e9c27 0x171a70bca551549 0x119c1c5867b1a4e 0x204c5058b589a4f) (w 0x2d9a70cca890a3a 0x144c35d4e1b8aa6 0x254e30489529c3b 0x2d6270fc6151539))) (q (q (w 0x34042354e218a26 0x2c4658886a09a03 0xc42711c60b0b91 0x274c3504e2581b2) (w 0x389e3038a5293a7 0x38a615d81bd0569 0x2812715c13b0b49 0x2bb2716c2930096)) (q (w 0xcb45664e2f8c0e 0x38c60328ae8959b 0x10d621a84430cf5 0x2862221c6590dad) (w 0x12ca50cca5513b6 0xc4a719c0830ae6 0x1fc5084e3582c2 0x38e616e86b29c6f)))) (q (q (q (w 0xe1e2928387093d 0x12ca71dc5270d7d 0x2a9271ec6d9023a 0x18943634e3f8ad2) (w 0x390e3e384b29c83 0x1c2a722c8510dad 0x5740c14e478c32 0xc540b2828e9c93)) (q (w 0x182c56185c91c97 0x393e16e809c9c9b 0xf8a728c18702c5 0x1b5a69acd3f1a6a) (w 0x2c8436d4b4f969e 0x206613188189a7f 0x2bb23a8c751054d 0x8d42e94e5382ca))) (q (q (w 0x1f1272ac6590dae 0x5442e44e57903a 0xe2c28e8e1e9cb3 0x39760ae8a049cb7) (w 0x39723b2c76504a5 0x18541a74e5d800e 0x397e003807c869f 0x127a730c19b0565)) (q (w 0x1dc14a4e6393c6 0x399e18a8d5a9ccb 0xf72734c1f50bf9 0xcb43674a339466) (w 0x39b60af81829cd7 0x1af2400cd691001 0xb7c1494d698636 0xa12738c0771cdf))))))) (q (q (q (q (q (q (w 0x2112739c0650582 0x367a67ac84119ea 0x39d65028e2d000e 0xada65cc6491971) (w 0xaca73bc09505aa 0xdec2014e7986aa 0x156428685a286f7 0x39f6135881c9cf7)) (q (w 0x371273fc55d0961 0x111c1f24dc580a2 0xdac4b84e8187c2 0x302e22b8c0a92e3) (w 0x1fb257fc2c115fd 0x18fc5b347ed859a 0x345e13a8d169d07 0x23a4f4c26513d1))) (q (q (w 0x10c628408f8da2 0x151c015854a98a3 0x19ac01b866c8a8f 0x19ae3078d488a97) (w 0x345a336c26315fd 0x6a40474aff8da2 0x345e5ed86ba811f 0x2e92742c24b0071)) (q (w 0x8fc0e84e8786ba 0x2cc6598849e9d13 0x2a24c1c9831319 0x1cc439284a10a0e) (w 0x26343ba877b13c6 0x98c04280650582 0x3a2e126866e8153 0xe2c2338ce71549)))) (q (q (q (w 0x19a43714e8d8752 0x3a4633386e09d1f 0xd6c7474e938b1e 0xeac3be8b6a9d1f) (w 0x2dae5ca869d075a 0xb6c18981610341 0x3a5e0ce82b29d2b 0x121274cccb51681)) (q (w 0x72a74dc4450836 0x9460b2818904a2 0x2f6c48085131235 0x2f6e6ee88a09237) (w 0x22526eece1f1209 0x3a7645088971702 0x1aec74fc61511c5 0x154601485509d43))) (q (q (w 0x21da751c13106bd 0x2a0435d4ea582ea 0x3aa628e86151d4f 0x3aae46f88e311b2) (w 0x3ab6448826b111d 0x2e6a757c26b1d4d 0x56c0f04eb18716 0x786096803882b7)) (q (w 0x1b725a6cb4d1545 0x972759c81d109a 0x3ade3498eb58422 0x2fca75cc4830b75) (w 0x3840174ebb85ca 0x71e0e3801a9d7b 0x18846804d359a6a 0x24841c680f1075a))))) (q (q (q (q (w 0x128425886bb0d7e 0x1f1c50587e7093e 0x213c42688530f76 0x248628e855f162e) (w 0x3406302845b0d21 0x3afe42087bb093d 0x253a614c26b1851 0x9ac6e74ec184d6)) (q (w 0x3b1606a83109d87 0x2f1428486451611 0x2f16004809c9613 0x1bbc02e80c70e29) (w 0xddc201405d8e1a 0x2ddc25b40c7889a 0x1dba1bbc3a917a6 0x1c3225bc99510a2))) (q (q (w 0x1aec4aa8411041e 0x19642d18b870d7e 0x2b8428e8be11b6e 0x104642787e50abe) (w 0x309a38acde90d8d 0x14d429b876f9a76 0x2f8612281f696ef 0x18042fd824703ed)) (q (w 0x191469f8a3e9b6f 0x1b6c59085d29a7f 0x14e429e802e9bd3 0x14f667384b48a73) (w 0x81c07887170f05 0xa0c1438441023a 0xa8c1538ab1035e 0x1c044fe85d30baa)))) (q (q (q (w 0x1fac3fa89c112d6 0xafc0c781750b96 0xa8e09a8bf0840f 0x17f2153c6a11175) (w 0x1474551444192be 0x1e0e084833c8e03 0x27746d44ab1843e 0x12fc249809a93bb)) (q (w 0x2f9437083591372 0xf2c2e14bf18afe 0xd7c7518127097e 0x15fc5f286e1049a) (w 0x170c21284828797 0x27045654ce78b7e 0x1b8c74282ba9d8f 0x2a7e3058a9e9d93))) (q (q (w 0xa52765c58d0071 0x34ec3648ecd8442 0x3b460808d469d9f 0xc340f680d5005d) (w 0x4b46e44ed38616 0xc926e4c3110616 0x197c01c4ed5841e 0x3b5e2fd8601048e)) (q (w 0x3b6632f86610071 0x308615e82931841 0x4b419781e90615 0x26c276dc0dd005e) (w 0xa524d8cac30c16 0x2e72174c28f05d2 0x108431d4edd865e 0x26dc2fe897d0446)))))) (q (q (q (q (q (w 0xcc4197802e9dbf 0x5fc19982949dc3 0x3b9610b86c89dc7 0xf720f8c1f10071) (w 0x181456b4ee78036 0x1b2c3ef86c695af 0x3bae0be828e9dd3 0x1bee32786fb15a5)) (q (w 0x9cc18f831d12e5 0xc0e181830104e2 0xa3c0fdc21503f5 0x150c69d4eed82c6) (w 0x3bc636486c71ddf 0x3bc2779c4d51451 0x323efca8f0fbe 0x22aa778cde10336))) (q (q (w 0x1aca164c85d0592 0x3bd62ef84d505b6 0x6a5f6c32f17d9 0x179277bc2dd05b6) (w 0x3be65328a6709c2 0x85c6e480550621 0xba77dc32f0d92 0x14244fd4efd80ea)) (q (w 0xa440398a2a9dff 0x198c01c46c58d8a 0xaca780cbb50dc6 0x282c5e54f0386b6) (w 0x1ec01481829e0b 0xb4c74b4f07940a 0xf0c6cb83c69d2f 0x365e0808146878f)))) (q (q (q (w 0x1c3a784c4011b6d 0x87412e4f0b8e8a 0x25e2786c6990d22 0x4d44d74f0f83aa) (w 0x8fc34b49af88ae 0xd441a980389e23 0x23044f488e69e27 0x67415c49e980ca)) (q (w 0x3c561ae80388573 0x1b8a78bc19d0575 0x1cd40674f198cca 0x3c6e5d286e28e6b) (w 0xc4c151821503f1 0xcec1ef4f1d825e 0x32606480cc9e3f 0xa12066c27314fd))) (q (q (w 0x18c436442859336 0x194c2e9499b8666 0x27442e94f21831a 0xf043d2872293a3) (w 0x9241b347a58752 0x4c409583129e47 0x3b166fd8ec49e4b 0x3c9e2fe862717de)) (q (w 0x3ca601783fd1819 0x16ea795c42d0bf5 0x25146f34f2d935e 0x251644788a1113e) (w 0x11626f3c4890675 0xe6c1cc84230792 0x6f40b14f2f8912 0xcec2828309051e))))) (q (q (q (q (w 0x25144514f3182fa 0x3cce28e88de928b 0x282c79ac6bb11b2 0x21b440c89149e6f) (w 0x1dd441586a11176 0x239c41b8f369e73 0x28405c89451e72 0x37fc247814900fa)) (q (w 0xdf41cd833b0056 0x16ec798800b000e 0xf4c1e7848907a2 0xd41a085e30bc2) (w 0x14124a2c58b06aa 0x162c4a283071bce 0x141418386ce928b 0xfdc77086ce9bcf))) (q (q (w 0x14744a94f319bce 0x24a428e86fc9e6f 0x254c4704f39920a 0x239c79c88d91e66) (w 0x3cb40d2816302ca 0x3cbc1e885df0612 0xe642118dff0a0a 0xdc1be839b0676)) (q (w 0x162c798894506aa 0x270a4a2c4890016 0x1ef44ed898f0db2 0x344c48249538f6e) (w 0x24d2796c90b1206 0x344e49d89431a26 0x244c49489210db1 0xb7c03d4f39927a)))) (q (q (q (w 0x250279dc28f052a 0x263c41886a9077a 0x97c0e482bd0b8e 0x2454208892a9e7b) (w 0x210c35082a71282 0xa9e4c787ef1062 0x2c6ff854b1e5d 0x58a208c9450676)) (q (w 0xd40be83670336 0x270a79fc305006e 0xa9e4a982a7077a 0x3cf279fcf3f067d) (w 0x66c79f831102be 0x20dc2f18f39054e 0x344c79680370682 0x154c27f85770d8e))) (q (q (w 0x37fc1e9848f0822 0xcec1cc802b005a 0x2514005837d0736 0x104652485c6854f) (w 0x12241534d138db2 0x37fc2a58458854f 0x3ce628e8a689e5b 0x24cc4838f371255)) (q (w 0x24bc6d2890a9e6f 0x3cde79b89389e7b 0xd044a98d131e79 0x2b8a4a9c553106e) (w 0x24b430385c71492 0x24ec4a18917126a 0x24c43278de89a27 0x58c0c488e91a7e)))))))) (q (q (q (q (q (q (q (w 0x39ac3678187060a 0x161c2bb89531a26 0xf242ef8f2d0aa6 0xe6401684231bfe) (w 0xd041be839b0676 0xa9e15389450016 0x24a22c3c3a911e9 0x251649e89130abe)) (q (w 0x2234453834f117d 0x245c2af892c869f 0x63c6f449539286 0x81e13182069a27) (w 0x34fe44588bd114a 0x3baa79fc2e1051d 0x63c37d4eeb85c2 0xa9e24482a69e83))) (q (q (w 0xa5403d82d506cd 0x3d0e01b8035051e 0x223442587ed114d 0x97434b484b9282) (w 0x1a8441c89329e8b 0x25027a3c7ef144a 0x198c7974f4993a6 0x212c4a14f4b8b16)) (q (w 0x39144ca85d29097 0x3d0c0b181891096 0x3d22425c0070682 0x18f44258165144e) (w 0x14147978309060e 0x17746ff83411e62 0xdf41cd802b0732 0x2c153833b1e96)))) (q (q (q (w 0x115c01b8f449097 0xb421185dd1096 0xa9c005839b0732 0x242c79c892e9097) (w 0xe62513c9411286 0xa9c005884b0bb2 0x1a844ce89c2854f 0x20e2425c9411286)) (q (w 0x24cc49f8db11492 0x227c0ba88849493 0x1fbc722c5cb1072 0xa9e24482a69e5f) (w 0xd94798c58b0a09 0xe6c19d802b01b6 0xdc01a800b000e 0x3fc03e42a7854e))) (q (q (w 0x225279cc0bd017e 0x3d0e44c889f17a6 0x171a7a4cabf1269 0x3d2449d4f4b906e) (w 0x3d2e5168f4b1e93 0x36c2153c489054d 0x3e406d4f4d93b6 0x28d412281629e9f)) (q (w 0x4b42824f518072 0x3d467a88f53826a 0x22aa7aac00b0731 0x3d664c88f5784d6) (w 0x3d627adc8371182 0x234c49d89350c0e 0x3a1c34b86c71eb6 0x3d6601c823f049a))))) (q (q (q (q (w 0x172c3f589db0511 0x25027adc5530513 0xa22524c9d31492 0x17ec2a98f590682) (w 0xe406d824d0a0a 0xac7a88165000e 0xdf41cd833b1ea6 0xa9c7aa83cf0016)) (q (w 0x93412285fc8513 0x1b5c32289449ea3 0x27044bb4f558db2 0x22fc4e1818f0fd6) (w 0x22344a18937127a 0xef46d889309eb3 0x3d762e587eb13b6 0x24d27afcb2118e1))) (q (q (w 0x172c7ae87eb1e9a 0x177c2ec8f591e9b 0xd440b181651492 0xc2401c8a3506ae) (w 0xd046f3850501ae 0x1a844724a499bfe 0xd044bc8f5a9bcf 0x3d6616486a292f3)) (q (w 0x28d44bc4f5b91ca 0x4d401c835703de 0x24d4303893a92f3 0x25e45244f5d906e) (w 0x2c1be833b0732 0xe2144c289054e 0x7bc0b142a786b2 0xa22524c24912f3)))) (q (q (q (w 0x2141bb42898912 0x24ec43788bd1ec3 0x3d8e47c8935122e 0xf261e483710731) (w 0x3d96015802d0679 0x108e1e784230739 0x1af27b3c9c31285 0x3cdc49f4f69906e)) (q (w 0x1a847a5882a9e6f 0x3d3a79bcf371e97 0x2afc49e4f4f809a 0x29f64a08a7d126e) (w 0x2f4a144c2891be1 0x246447d87eb1382 0x3d9e49b893d1ece 0x25da7b5c94711c9))) (q (q (w 0x3640064f6d831e 0x3dc616f82909edf 0x379a7b9c64f1269 0x1c40064de79062) (w 0x3a96752889080e3 0xd7a7bac64f0db9 0x36c44704f77806e 0x227c70c88969ef3)) (q (w 0x38664508895113a 0x236c46b8bd311c5 0x21847b089049ef7 0x240c47e88af11d6) (w 0x24f474189189ec3 0x21fa7bec93711f6 0x22926ecc8b11bb2 0x23e469888b011e)))))) (q (q (q (q (q (w 0x24d445e8c711115 0x3e065908db09eff 0x24f27c1c5d90ce1 0x37ec14a434f869e) (w 0x2a767ae8a9c9f0b 0x3e1e4848a69127d 0x26427c4c495150d 0x127c4834f8b84d6)) (q (w 0x263c4f888310d42 0x3e241444f8d8fe6 0x282c35f88e68513 0x20e27c7c6a11056) (w 0xa226f3cde7131e 0x2e417342898912 0x3c461268f109f23 0x23444448cf31175))) (q (q (w 0x33ce3bb8a250d46 0x224a7c9c6670071 0x12247c44f958636 0x3e6616a82929f2f) (w 0x1b827cdc26b1ac1 0x2f4c49d4f9d849a 0x3e7e49a88f9122e 0xa527d0cf431141)) (q (w 0x25027d1c1070212 0x28944ed86a10dae 0x1ea4a0c8411076 0x3e9614a828f05aa) (w 0x3e9e4818db11215 0x23527d4c531005d 0xb1c4234fab80d6 0x3eb609a8038908f)))) (q (q (q (w 0x19c27d7c1310071 0x7b42fe860107fe 0x199c5fa4fb19ea2 0x7b43004bf58b16) (w 0x24cc55f89389f67 0x240a7dacf8d14d2 0x3e347da8905157e 0x3ede4ed8f789f6b)) (q (w 0x3ee6122823f0449 0x235a7ddc57708b1 0x2a8c4704fbd9652 0x379e6f388e09f7f) (w 0x22927e0c533150d 0x379c4734fc382ea 0xdf42448a870d8e 0x282c7df88e69bcf))) (q (q (w 0x3f1628386a11056 0x25727e3cc150b8d 0x234c49a88bd0c9e 0xf441e785ba9f93) (w 0x1f746bf80bc879f 0xeac25847dd8182 0x3f2e0ba88749aff 0x3d127e6c343115d)) (q (w 0x3f3e01a80330ce6 0xacc006819f0071 0xacc16a8de49fa3 0x2e8c7564fd38576) (w 0x3d3e7a782949d5b 0x27527eac2890dc9 0x1ac4688ea51846 0x3a960f5860093ab))))) (q (q (q (q (w 0x327ebc1f10bf9 0x33cc4274fd98096 0x2312679cbb9180a 0xaf467988d114ee) (w 0xa547d2828f00ae 0x2754513802b1eca 0x15ec1e748d18c7a 0x197c0af81f111a2)) (q (w 0x17ec3008db70cba 0xe6419d802d0bba 0x122424b8a870736 0x23021e7cde706fa) (w 0x3f0472048d180d6 0x1b521e7cde7079e 0x104653e8ca10822 0x239c4eac3bd11c5))) (q (q (w 0x29f61de88b8944f 0x36a679c181051d 0x379e28285bd0246 0x379c2a985790821) (w 0xcec01583d11e6e 0x2a1c1cd83990846 0xdf47ae8489092e 0xcc3384411879e)) (q (w 0x5ee0bd81629fb7 0x18027eec6690071 0x14127efc5fb048e 0x3f8606d81f108ae) (w 0x3f8e01a8d650ce1 0x3f827f2c57b1bcd 0x18047ef8db71fc6 0xcec015802d0bf6)))) (q (q (q (w 0x122424b8a870736 0xf3e1e782890822 0x29a2208c0891a79 0x5e26dbca7701e6) (w 0x3f043634f0b9e16 0x23f21e7c3cf1fc3 0x37c27f1c90f0a3a 0x2a944754fe79822)) (q (w 0x67c15d4fe991fa 0x33be67788ac9fd7 0x2b2a7f6caa51159 0x119c6774fef8752) (w 0x33be45688b51162 0x22727eac58d1fa9 0xba7f8c8971b4a 0x17e40f5850501a6))) (q (q (w 0x227455c886681a7 0x161c55e45f99202 0x327f9c86b1172 0x237a7fac0391fd6) (w 0x3fde46c88e71b4a 0x58a7fcc2d3051d 0x48c2e04ffb83e2 0x14127fec57b0a0a)) (q (w 0x23127ffc1330256 0x400646988cb0a3a 0x2282801c0510019 0x3fd2802c8cf15fe) (w 0x193c4705007892e 0x249c6d28902a013 0x32d4638500b926a 0x3dfc5908fc898e3))))))) (q (q (q (q (q (q (w 0x40367ca88c09f93 0x24ec4968b7511f1 0x403435f4b75922e 0x404653488d8a01f) (w 0x1ea809c3b5097d 0x405614a828f05c6 0x24a280bc02b1eca 0x245a80cc93b0a3a)) (q (w 0x14744734fe39fc6 0x236480ec8df2037 0x1bf4484501f97d2 0x60c0af8601153a) (w 0xb424b901702ca 0x3afc8075017a03e 0x22940ba86fca043 0x2422810d0211116))) (q (q (w 0x407c80b90211bba 0xe6419d85d90bbe 0xa241e7837d0736 0x40526eecfe10912) (w 0x2bfc4495017892e 0x407e47488c115ff 0x152c2bb824f0071 0x1c3008fe51bce)) (q (w 0x405c0c1815f02ba 0xb40158f6504c2 0xa24543833b0736 0x17641e884231bba) (w 0x9861e783990bbe 0x3d3454e8c052001 0x57c30088e91f92 0x28c480b81650306)))) (q (q (q (w 0xcec016802b1eca 0xe6c6ee826106fa 0xe642ef85d907a2 0x377480f4261879e) (w 0xf3c1cc85df0bb2 0x165a130c48904c2 0x157c46d43cf806e 0x2a767ff809c8b2f)) (q (w 0x9822cbc59711bd 0x37fc00642619fc2 0x379e32e8f289bbb 0xe27a6c5790b75) (w 0x1b942c584ff1352 0x25e401c4fc99be2 0x2fd47ef803892f3 0x1fac4e085d29fbf))) (q (q (w 0x97c0e481890b8e 0x3d7416f863d1fce 0x97c0be8df084bf 0x35c37481471fbe) (w 0x39ac2bc85050b7a 0x25e40cc803884bf 0x35c2bd85049fbf 0x152c7dd8fde9fc3)) (q (w 0x97c0068dff02fa 0x108c24b837d0bc6 0xe6c016802b0792 0xcec7f0839907a6) (w 0x3f4a12fc2610512 0x123c2dd84ff1c6a 0x3ffe72a87189fcb 0x171c7e38621176e))))) (q (q (q (q (w 0x26544ed8a191efe 0x20c44148db7145a 0x236446d86a11056 0x3f940064bb791ca) (w 0x23a424b848f176e 0x17742118ed71e9a 0x101c7f0825f0732 0xa2419d8e6b0736)) (q (w 0x2eda12fc37d04c2 0xc2c14688e90566 0x3b5e0c18e4902be 0xdf40068dff1e6d) (w 0x984735833b092e 0x21045614f3784be 0x14744954f7f9e8e 0x274c7c68907127e))) (q (q (w 0x3f547e449078b96 0x25e27c6c28904c2 0x24427e3c039033e 0x3dfc427892715c2) (w 0x3d1431e88e71e8e 0xc546ff884b006e 0x304411e86969e8b 0x2eda7a3c03912f2)) (q (w 0x125c7a38f451f4a 0x37fc7e7837d1096 0xb40158ed71cd6 0xe6c203800d1bfe) (w 0x212e735837d092e 0x212a56ecadd1071 0x3cdc2ee8f8d091e 0xe64144833b04be)))) (q (q (q (w 0x3da212fc2610846 0x1474481484b9416 0xc2c0af9014976f 0x210c7b488e69daf) (w 0xc547ae85c7131e 0x17640068dff1dae 0xe6c1cc802b04be 0xcec24b8e6b06fa)) (q (w 0xe6212fc2610512 0x97e543825f07a2 0x20f476bc60b11c1 0x97e244825e9e6f) (w 0x2cee6fd8b3b1f09 0x22c27a2c1f50625 0x13fc2dd4f479fda 0x40644824f7f861a))) (q (q (w 0x3e961318d109f1b 0x37741be8f4b11c9 0x984244833b092e 0x3dfe19f8f7e9e97) (w 0x2b727e1cfc31115 0x27c48058ff104f6 0x39143f587f314fe 0xdf47bf89071f86)) (q (w 0x17741e8802b0846 0xe6c016825f0732 0xa241308f4b0912 0xcec24b82611bba) (w 0x19ba1e8c6c70912 0x1b94371858b1822 0x13fc79689788fe7 0x32483c30d179e)))))) (q (q (q (q (q (w 0xa240c384970fe6 0x17641cd802d04be 0xf4424483990bbe 0xc3406b89068fe7) (w 0x984144800d067e 0xf2419d8423092e 0x177c0c385d90056 0xe6c016825f0732)) (q (w 0x1b1c24483d10fe6 0x122424b833b1bba 0x7a40b1425f84c2 0x2bf43208a1284c3) (w 0x4404287508513 0x328436a43c9857e 0x108e80486d487a3 0x1d46350882913b6))) (q (q (w 0x328425bc4b70e79 0x23cc48889271262 0x115c34b47f3926e 0x3cdc47349078892) (w 0x22ac16388789427 0x3cde35c84a69e5b 0x21727a5c19d049d 0x5d443e4f7f961e)) (q (w 0x19046934fc3912e 0x3b5c2e34fc98c0e 0x3d3e6e68f4e9f9f 0x21a27eac84f0845) (w 0x221444f890313de 0x19b44354fe591e6 0x3fc648289131172 0x23825dbcbb7124d)))) (q (q (q (w 0x15ec01c4f7b9ef6 0x20144da50098aee 0x406603d87d6a017 0x3efa12fc49504bd) (w 0x193c5a6501f9416 0x408e3fc8f7aa043 0x22ba812c4771f75 0x4052813c87d031e)) (q (w 0x358445a50299bf6 0x23aa6b0c883124e 0x34aa815c90108ce 0x2cac458502d89fa) (w 0x3014474502f90fe 0x40ce10a86c8a063 0x40d601a812519cd 0x24ca12fcf9704bd))) (q (q (w 0x87c19f4f9795ca 0x40e6379875ca06f 0xc34188824503f1 0x15460168550a077) (w 0x95281ec64f16c9 0x1afa12ac7170ec2 0x14b47d4503f8642 0x2f5e7a88bd69f53)) (q (w 0xf562e083d50b7d 0x19c2531ca630dad 0x58c1ff85fd0496 0x245a820cdff03ea) (w 0x267a821c8f90752 0x3fbc43950458b16 0x23c27f7c263112a 0x23e4823c8eb0a3a))))) (q (q (q (q (w 0x412e4ca8976a093 0x413628285f70621 0x1b72827c1f50019 0x103c23650518ae6) (w 0x2dfa1e2c3c3078a 0x213c17e86d703aa 0x1ed41e2446d8f02 0x181423643c58dee)) (q (w 0x282c512831b1ad2 0x244006446d9056 0x1e062cb84228123 0x2e62404c80910a1) (w 0x23025bfc0350af6 0x257445c50539772 0x193c466495d919e 0x415e5698930a0ab))) (q (q (w 0x207282cc1751c45 0x32443c5834d04c6 0x48411a84630062 0x276c3358ac91b62) (w 0x20ac4148a2d0ed2 0x2b9421f8ad30d46 0x416e07b81469923 0x10ac12f505d8246)) (q (w 0x31d41b685f0a0bf 0xd3440e827305f2 0x63c0c680310f16 0x193c090843f100a) (w 0x39322f8cae51b62 0x2b4a63aca2d1416 0x20a44ca89db0be2 0x2d7453986a11062)))) (q (q (q (w 0x39546918db08be3 0x20e45518ac315ca 0x282c4ca89db1c46 0x20ac4188829145a) (w 0x10e46378d6c96bb 0x26cc20a820b01ea 0x2d3471188391586 0x2014505884f0fde)) (q (w 0x21e24d9c6d5109a 0x10ec6b645f18be2 0xe3430f85c68877 0x62c1d785d498df) (w 0x357c35f40038006 0x1594656418b8a4e 0x25540c5870c995b 0x17c44704d238ae6))) (q (q (w 0x357e76a86be8be3 0x2b3c28e8b871826 0x1e2c138834c9c9b 0x12c414f80311a7a) (w 0x12cc4a7811d008a 0x1e2e1098e6c8063 0x2cce1be8b3304bd 0x38ea001c7990005)) (q (w 0x14bc72043238646 0x10fc69185748f33 0x278c36981210ba2 0x20c44ca8e551416) (w 0x28b4637882913b6 0x35d42e34e3b9056 0x35d65058a2d0c3e 0x189c1fe852d085d)))))))))) (q (q (q (q (q (q (w 0x25d64ba800ca0c3 0x38ec50f8d231935 0x282c4f1859f09d6 0x265472a8a2d18ca) (w 0x35d441489db1062 0x171a64dc8d91056 0xe347c390638832 0x19642e94f879212)) (q (w 0x326c473418d831a 0xc38d4c9b8d42 0x157c2b18565195a 0x26540c6882b13c6) (w 0x31941dd88df1062 0x16aa001c82b145a 0x148c23586bf01da 0x255438b870d0f5e))) (q (q (w 0xc48085630aca 0x20cc3f38a0b0776 0x35d44188995031a 0x239c4158a2d18ca) (w 0x327446f40038cea 0x3b423585aa8a47 0x1c5c66186bf0f5e 0x16ae2b185650a3a)) (q (w 0x123c50f8d23121d 0xeec27585ab1c76 0x20a44ed8a0b13c6 0x20ac6ba88330fce) (w 0x24042af8cc08b57 0x28b463285aa993b 0x20c44ca818d1056 0x16ac24789528b57)))) (q (q (q (w 0x19d400182d1193a 0x21e43508c9b0bce 0x189c12f90608007 0xc3cc85228b57) (w 0x37ec76940038be2 0x123c01888da8be3 0x29544ed8a4b0db2 0x20c44ca818d1052)) (q (w 0x232018c0030d46 0x207438d80450e5a 0x123c46d84b3023a 0x29540c68a4b0db2) (w 0x20c4414899513b6 0xb1c16886a11056 0x33e2001c0030062 0x23663180318a4e))) (q (q (w 0x33ec63142c79196 0xe00188788e5b 0x10ba3cccd3b0d9d 0x171a4a9c3fd08f6) (w 0x1ebc235838d0826 0x16942d181150e2e 0x1ebe21985d08827 0xa036c06d0019)) (q (w 0x56c17f40038912 0x1d7c4aa811b0602 0x1dfc63287130e1a 0x2544567411b945a) (w 0xaca0adcc650c42 0xc47242ff8312 0x25542358aee8007 0x195c1d685d08603))))) (q (q (q (q (w 0x1c343da830088d7 0x2c847cb4301804e 0x24cc32789b30daa 0x7b40c082248ebf) (w 0x41824a8c32904b6 0x13ec7d949b388fa 0x326e762802e95df 0x327664d83fd0c01)) (q (w 0xc4a656c1f519c5 0x18f428186d70682 0x125465685fd0c02 0x32b6350882913b6) (w 0x37fa660cbe31ffd 0x4042e04cc387fa 0x3547d4904d19f3 0x23e455589089d8b))) (q (q (w 0x141c18a904c9da7 0x3b4c30286bb0d7a 0x1a844158a2d1416 0x18145f7848901aa) (w 0x154c00185dd195a 0x23e45b68908995b 0x18f40c485d296db 0x340f58c9502f6)) (q (w 0x20c44ca8495092e 0x22420f5c0030d42 0x2d5444e4cc19982 0xc7c7ff4b559196) (w 0x2d542b185651982 0x2d5635f86bb0c3e 0x330601c86611fad 0x274c2e3820d1a45)))) (q (q (q (w 0xe2c6ba8e550ae2 0x3ece1c588d89f2f 0x39ba808d01111ae 0x5042df84e900e6) (w 0x368c0be85dd1fae 0x17040a284e88283 0x340a086890b76 0x26cc01785dd091e)) (q (w 0x154c7d4849504be 0x3c476a4141892e 0x23141c584a71cdf 0x187c41589e31186) (w 0x3c260058f089faf 0x400470a8fd70d7d 0x282c46188c51196 0x36dc3894fd79056))) (q (q (w 0x26fc31081790e8e 0x35d41c5814f1556 0x28b44788901001a 0x33066d18cc08e8f) (w 0x2362830c5dd2021 0x1d1c83090658a3a 0x9d44158f090352 0xc0a084970bba)) (q (w 0x1c5a0a0c1eb195a 0x1c2c71d810d143e 0x1fdc6ba8e551982 0x13ac4628891001a) (w 0x20c44ca882b1416 0x2262830c82913b6 0x28b444a88971f2e 0x123c67e8a0b13c6)))))) (w 0x20c44ca882b20c2 0x3842cf882913b6 0x97c4d9802f092e 0xf979e12)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,76775940216085130530586751),(2,224854557343762),(10,732940295017623059001524903960),(19,224855228514332),(24,1711436583582261277),(33,1540282755445907475),(36,15384809751750262292499),(44,11363464596172608577555),(46,71952436469305585431718450693019025430),(48,93091900048575592447320089),(53,1144037462735388731),(54,959373384130699413),(56,959373385405841557),(70,7707630123939681408462028804677676),(71,76171181910645516604006524),(72,873798943896707223),(84,557135885031157393304030978073),(99,119860459299015),(100,27505866598602031528951835),(102,27716444179),(105,4848077794194713902457427101769887),(116,7017946483096804039786753329315858),(119,12987016787982039982109),(138,210015244001311),(141,4649875532691293360446029178575132190579171356),(159,7139687984254186013067531390222359),(160,2311193364012108416104851333328914790322644085145867329631),(169,1342130966160039973),(173,563003285439881257),(180,107598382784731776127565842),(184,76473745650161622781173912),(185,2804202359321729925138),(189,779216205366214819),(194,12080996517),(197,1711554783766814749),(198,196821104582697),(201,196819963797539),(217,4888241474279814833148426818232328),(227,101716705083529),(237,1148557009912471767),(240,113262516879515),(245,42208019500511218808890742469706113145),(248,1058459173606678686),(253,1053946229137195179),(255,1342104578082299938),(259,4575098806944158621737),(260,487343506080382692734945417187550313021458),(276,9187383865151929393302),(278,1720444884227596335),(280,1342104577746755623),(296,8560118005444689322021),(298,4132421980222996709406),(303,129758010237125),(304,842268249215500451),(322,4464382312605236477972),(324,4685981960860928294960),(325,1720444882751307807),(337,122608164495519),(339,1148531167496462510),(343,6752323574330410852500),(348,7010591510958125162646),(355,517266419876551102940433916006156972056620),(356,100065759666233),(372,74961259975859206752632996),(377,186923084324941),(383,104465954168871),(384,479136183784248833237107495046275626401817),(385,777464126407284140666438107162),(401,1711436583582212125),(402,2804179850670448672796),(412,138551150198964),(413,14228742341),(423,628946082221575640529874427962),(432,139650796044470),(433,131957302050973),(439,1932084926770348099),(441,13624737989),(443,4169446097501372882966),(445,119860593524939),(447,210472778962622732014591377426),(449,164712784203381060304669810682378391371804),(451,1531292598487588937),(467,69825297244233),(478,8523849841),(482,6652907677583645515864133500911624),(483,831994842449487004186045874184),(484,1764750391388116592179034406027289),(485,631419848266544221247780634806),(487,1144037465621446831),(488,1720507014755377246),(490,8597196170325365694624),(520,26296756261999921860952087),(521,4259926953498452394289144924881271931307360302),(529,210022425419870),(538,1657386792527847503),(539,210015244394575),(541,12175278980096028401733),(544,1139541563380416668),(545,210015244238895),(558,58488567355925535639224927048329166878),(560,195721458982985),(561,28714792440736857998065692),(562,106390158108042179646234701),(565,196821104910415),(566,933477818699115065502421393458),(582,1745058),(588,119861130461347),(603,4685981961959768776777),(645,136903694672025),(657,123160000192607),(660,29017651170518961221894172),(668,123709890928812),(670,3210093796932524212246),(675,1135030266232520916),(677,139654084813034),(680,1135030266232471725),(698,29017724957496355705962526),(707,1080973869248602183),(713,70125556787483129102762137),(715,123159664648287),(725,72846451650958474199302349),(729,1148537212796895384),(742,414377899861647401),(760,8670956115124821647541),(764,102766959763450588979527748),(785,37480832969676653955743772),(793,138554573168874),(794,1071985916682657962),(821,195720250826797),(822,28412966877251568434323481),(846,3538994),(866,76473450488743443375235225),(885,213859441066002),(886,8560226109437932273733),(887,216058464321554),(888,2804125800877313556508),(889,218257487577106),(890,220457182003228),(891,224855362748446),(892,4612194985665668808784),(893,69826169782310),(894,50583239688228),(895,187475121897532),(896,1711436585058967637),(897,27984830499),(898,213307940339721),(900,3252489),(901,213310356422684),(902,216059135492124),(903,217708402933788),(904,220457316237342),(905,222656205258780),(906,139103993299125),(907,213860246470686),(908,2878034374362090684444),(909,217708537167902),(910,3473458),(911,3448882),(912,12101455972255190556697),(913,3506226),(914,3514711),(916,27505239355246035083657239),(917,119861129764959),(918,7707630123940124130319797833916460),(919,23576045938027306682605586),(920,3514649),(921,12654718649889257062408),(922,14351828114618972332050),(923,3219739),(924,1274554981986754578),(926,196819964059721),(927,136903493345433),(929,3219749),(930,3252517),(931,567628210708373405329507697376172628672552),(933,3252519),(935,3350823),(936,128651384266846),(938,3481897),(939,208915598811228),(940,3186987),(941,3219755),(943,74962034464359385108562010),(946,1841999188716781608),(948,3416373),(949,1715923141249425482),(951,1139539912032690332),(952,1148536116305420462),(953,1148536116305387694),(955,3449143),(958,3547447),(959,3416379),(960,1720503715550118015),(961,1135028614817333420),(962,4575134837390646280220),(965,11476992165),(966,16107577515),(967,3383643),(968,3514715),(972,1139540462862434485),(976,3449161),(977,3481929),(978,391857152945848370),(979,3187019),(980,3219787),(983,196819964010575),(988,229254349103177),(989,3449173),(991,2793522),(993,1544788004811014176),(995,3449175),(997,3416411),(999,3219805),(1000,3136257270044453732370),(1002,130857655943341),(1003,828761848514101396),(1004,1008921229322182856),(1006,35893496849265984064577872120484364424),(1007,139104395894965),(1011,3514721),(1012,11363757331797856657449),(1014,66527701671977),(1015,3449189),(1016,136905372377257),(1017,76775645036649805648560234),(1019,208915598319661),(1021,28253732902),(1022,136905372655817),(1024,13245014476742516326422),(1025,3383659),(1026,3416427),(1028,3137899),(1029,139103993241788),(1030,3187055),(1031,9298240007917838893258),(1035,3481969),(1036,11437373172956055117849),(1037,27716444215),(1038,3416114),(1039,8043600154838470156311),(1040,1053965465691218016),(1041,65289853509026811628535944),(1042,1004420374849577106),(1043,9372026984761694871766),(1046,207266331328604),(1047,1720444882952609847),(1051,131957099831405),(1052,195721459228740),(1054,563016481123041336),(1055,1630365194763722826),(1059,544969643463688233),(1060,25703579684),(1061,1878133001713328188),(1128,1144037463138140328),(1155,1085497267535339696),(1165,1008926177526521949),(1168,115759333264106998286966869),(1170,1144037465285902431),(1184,1716011112648785982),(1186,9372026976514685665375),(1187,100067638714425),(1188,846776796510625849),(1189,1761442),(1190,65288746528717261354745992),(1191,8120631346),(1192,72846488553432927601795241),(1193,596758434229871182594478514372),(1194,215509513912350),(1195,2877989338365145890834),(1196,2877989343313283760146),(1197,1008922878186094661),(1198,115461271048122061541998702),(1199,139104127639708),(1200,33852911673072115048103966),(1201,2761035),(1202,2941049),(1203,2809977),(1204,23892107372),(1205,3383607),(1206,4464391321453960028201),(1207,208915598368813),(1208,1459212463790161989),(1209,2804202360970796040210),(1210,8707921669111273504914),(1211,196820165550118),(1212,7600900822769125843102),(1213,1071985916615409820),(1214,1139541013624758459),(1215,139103053766828),(1216,2547762),(1217,1764723158218520291320311362822164),(1218,140202699612334),(1219,28413151353713248679927833),(1220,3468402264857574031380),(1221,11437260579666835947561),(1222,93694961032856553415655449),(1223,3481957),(1224,7248314418),(1225,186926976696405),(1226,3481959),(1227,2941239),(1228,3210084785883971903511),(1229,139104395632813),(1230,3088741),(1231,140203907596495),(1232,140201558532283),(1233,16980222155),(1234,2066260538779377106952),(1235,2941225),(1236,855786745282977946),(1237,93469495549991),(1238,130305752391836),(1239,16040845503),(1240,563010433741979690),(1241,8892389113150192591044),(1242,1630365194897940522),(1243,1071985917487964323),(1244,131404995747998),(1245,136904298659993),(1246,76170997614364108692889770),(1247,195718774595620),(1248,3383655),(1249,13135225823437870047300),(1250,1121496924677259414),(1251,188022797295695),(1252,188022595969103),(1253,38387453335714659312222246),(1254,3137879),(1255,196835533316175),(1256,66527835914278),(1257,8120729636),(1258,16107167869),(1259,196819963994185),(1260,8121073734),(1261,3383679),(1262,4686017980310755983416),(1263,3984766966688788135977),(1264,1121523865061073065),(1265,3416405),(1266,414377900331573318),(1267,27808430067875769167003673),(1268,76169189234391357053116441),(1269,27808430049859721188638745),(1270,2924885),(1271,382846104058011673),(1272,3514709),(1273,235850948968468),(1274,1148550412171329694),(1275,1067476271016558792),(1276,27918278712),(1277,544986138151419924),(1278,3547445),(1279,544968543952085028),(1280,1720444883154198590),(1281,60478978596914),(1282,7822248249101095469202),(1283,136903627808952),(1284,229256563753020),(1285,3416445),(1286,3121529),(1287,563016480049299512),(1288,1121500773102297238),(1289,1135035757078478904),(1290,1139515171880214682),(1291,1860056472676450383),(1292,227057674674255),(1293,195721459277860),(1294,16979304509),(1295,210015244378174),(1296,1121515067961417897),(1297,25569468472),(1298,3449209),(1299,16913399935),(1300,136905372664009),(1301,139104396091548),(1302,3416421),(1303,572023680512278584),(1304,136903694672053),(1305,108206830785808390228607086),(1306,113262516822174),(1307,3137657),(1308,69827109437502),(1309,1720444883154165822),(1310,1148521271623344282),(1311,196821105123366),(1312,196821105123398),(1313,3121493),(1314,382846105064603668),(1315,1144036913717919911),(1316,860290344910356643),(1317,210015244501071),(1318,12765583798754507153434),(1319,572023680512303191),(1320,2877975834164675854366),(1321,60480387858500),(1322,3383639),(1323,210562785665094),(1324,572010484829069374),(1325,2924855),(1326,230905831325788),(1327,140203907703006),(1328,3137917),(1329,4686036005156035461182),(1330,136904768397465),(1331,136903694655641),(1332,66526628192324),(1333,14093884482798926389303),(1334,12986944727639021772832),(1335,8302007728900203421846),(1336,69827109306430),(1337,3407993),(1338,3121273),(1339,66526158290964),(1340,828762948092846230),(1341,1085497268139327663),(1342,1080963974650896438),(1343,3383346),(1344,3121202),(1345,563009333223718962),(1346,1085495067438309552),(1347,121510263562434),(1348,13577366650333239713865),(1349,1067481769648562348),(1350,1139530566318252226),(1351,139104395894972),(1352,32342123319906909152313362),(1353,104576031423286146071224363),(1354,109958411288661),(1355,59379802611785),(1356,68727597793372),(1357,196271215050844),(1358,66499000716590270525923474),(1359,563008783468109897),(1360,207264116547604),(1361,208915598762076),(1362,188022797295689),(1363,59379332710420),(1364,8121057348),(1365,195720318197833),(1366,1531274456545533977),(1367,206716306628633),(1368,1135028614817333413),(1369,23892697124),(1370,23892697253),(1371,1144036913717919918),(1372,1531270607113986073),(1373,896368328881499156793367478314),(1374,1540278906014588953),(1375,195720653922372),(1376,112712626946228),(1377,208915598762044),(1378,101167217803285),(1379,195720318197837),(1380,195720251088973),(1381,196817279442985),(1382,1139531664554631277),(1383,1711436585126076501),(1384,8892344075504718618825),(1385,196821105074214),(1386,13577312604388260913200),(1387,13577871053491706536009),(1388,1121499673590669476),(1389,1148521271623344298),(1390,68726657941564),(1391,4612172460519162609684),(1392,1720444884026662999),(1393,14093884491596361900119),(1394,196821105074246),(1395,7248166948),(1396,59379332751380),(1397,139103322202300),(1398,8121057316),(1399,8707921670214073671853),(1400,136904768397481),(1401,66526158331940),(1402,1121496923871953046),(1403,17114579055),(1404,8560226109437798056007),(1405,986390583580000411),(1406,1720444884228071518),(1407,1080962877890748475),(1408,106389641527147773230243913),(1409,186923151433801),(1410,16979435613),(1411,11364045560524539576356),(1412,572023679639838805),(1413,227055460081686),(1414,314464578630037007611051024409),(1415,1540282755446136857),(1416,66526762426441),(1417,195717633581097),(1418,3468402264857574424644),(1419,423388948346871881),(1420,423386197688508441),(1421,544986138151395353),(1422,59379332751410),(1423,3449191),(1424,3137895),(1425,3137847),(1426,139103322218668),(1427,60476830924841),(1428,12987016787982040137801),(1429,196819963797545),(1430,93090424309049696622772249),(1431,1121523864994128056),(1432,197368511897668),(1433,195728707903685),(1434,194069977014345),(1435,230905965559902),(1436,210015244656734),(1437,7527127368819182772372),(1438,136903627546777),(1439,195720317935657),(1440,196820165550150),(1441,9187446923243293974664),(1442,37782510954696409239478325),(1443,4612122919274463854624),(1444,69827109462110),(1445,563016481123303480),(1446,4686036005155968368732),(1447,4686036005154961473596),(1448,1616854396015837264),(1449,2892119),(1450,520014602246651047142589205100046502821932),(1451,1540314091997552710),(1452,1711436585461702748),(1453,4685896365526550503446),(1454,1697926886896525407),(1455,140203907621071),(1456,2877899259225504448536),(1457,737366),(1458,60479448473670),(1459,60479448473673),(1460,188022327418902),(1461,3468379733113595945010),(1462,9298113886230101827676),(1463,572019280922140745),(1464,572019281391968329),(1465,1603343596931948585),(1466,812164836953291261330114707524),(1467,1139539913173852341),(1468,115464517409318824833572937),(1469,12101573072443377524806),(1470,12544200348022356746265),(1471,70730462473201304254800026),(1472,1603350194404630601),(1473,1657393389933281360),(1474,13577312605488510771273),(1475,1891580569482674205),(1476,188574767890526),(1477,563012082002993225),(1478,1711471770639106140),(1479,195720653414436),(1480,4169401060405587648585),(1481,11363464597822077575204),(1482,51682885550130),(1483,1139543212782231701),(1484,70730351792736862132076698),(1485,495455338477723716),(1486,139103053717676),(1487,495443792665993269),(1488,16107167855),(1489,102266795630643),(1490,1148531167496429726),(1491,186930399248469),(1492,1076469725167837367),(1493,140202699579566),(1494,9408924972659376513193),(1495,13422469189),(1496,69826370912318),(1497,140203907539151),(1498,140203907309743),(1499,8634085149369223168093),(1500,1720475121737383995),(1501,4612194985665668546608),(1502,7969898772228406386757),(1503,1630397080936497259),(1504,6789163017631221293095),(1505,1058450378654703779),(1506,963877533245440151),(1507,210015244607582),(1508,210564866211900),(1509,1711436585126076507),(1510,136902687924377),(1511,855787295844130979),(1512,1121523864054464665),(1513,1612350796186968137),(1514,1053958868621434964),(1515,1062978717293699247),(1516,1085498367650930864),(1517,1080992565509873716),(1518,1711436585461702716),(1519,1540300897656692806),(1520,860289794953273506),(1521,1711436584387518493),(1522,140202833797310),(1523,17114316895),(1524,140202833830078),(1525,1067481766225600674),(1526,1139539911093215405),(1527,132507057873052),(1528,77077323008161508748607640),(1529,65289410679062857581273236),(1530,9408897943914786971846),(1531,70125667467947571359850649),(1532,1121500773102297254),(1533,1085497268139319472),(1534,1085495068512084144),(1535,1071986469458632911),(1536,1135019818724262044),(1537,1720475121737252923),(1538,100064081469499),(1539,1720477324451766366),(1540,122609909424322),(1541,1058468521871622306),(1542,1085498367852232860),(1543,8892402629444485013660),(1544,131403384914083),(1545,63478344985927296229721284363619360796),(1546,1053942376752324662),(1547,819747501359702073),(1548,34155733437280435375947804),(1549,1071985916682657955),(1550,8560293671679284551816),(1551,11437260581316170539046),(1552,6715371537737561612345),(1553,98967321780281),(1554,139104395993275),(1555,139103993036956),(1556,25300525111),(1557,25300525109),(1558,8120655925),(1559,1794132),(1560,8265123247402617921620),(1561,8043744285420178628660),(1562,11437553315291949621270),(1563,186923151433805),(1564,186923486978125),(1565,27984879669),(1566,179774580604946),(1567,12765583799854018551837),(1568,2804103275731411501080),(1569,136902688039065),(1570,1022571721894742166133594087483),(1571,3137586),(1572,572008833682432050),(1573,68726724984868),(1574,136904768413849),(1575,1270046982970499095),(1576,8458611584122584558576110655471643),(1577,25703178293),(1578,567647814427719473427233439740743408386066),(1579,136903694671896),(1580,66524413362229),(1581,1080956277935153192),(1582,25703178295),(1583,11363739317399145783337),(1584,106389051217826611212771349),(1585,38386272807148185243189276),(1586,195721458720809),(1587,12544222869319833788441),(1588,4169401061505434837065),(1589,8265136760400524181693),(1590,210022828073054),(1591,195721459048525),(1592,572015980239536169),(1593,968378385838825625),(1594,1878102211830980715),(1595,136904768676053),(1596,1053965466630742112),(1597,1720444882952609823),(1598,119855291048031),(1599,139102516641898),(1600,1531277205727518793),(1601,871582328814331690534245572632),(1602,1067457028019355804),(1603,1769967986112372780),(1604,13134590733973505613865),(1605,136343267483689),(1606,1657386792662081613),(1607,12101424440460393652249),(1608,886403455987699044534417031221),(1609,6198790603742216781847),(1610,1071986469458256035),(1611,6896259451301740873991538648252436),(1612,572017632124297269),(1613,8080592741425252499626),(1614,71335294313368899676373162),(1615,136903627563161),(1616,131957099847791),(1617,9187325324954648723604),(1618,1603340846676647972),(1619,1540300898059345942),(1620,66526762426390),(1621,1067457028019355809),(1622,345768760504175043566323960993438950695007),(1623,1765480878152605755),(1624,563003285439995957),(1625,69824827482182),(1626,2940978),(1627,1008875041712463925),(1628,279808000149077479886277672990),(1629,1531274456545533971),(1630,1531274456545533981),(1631,12986944727638753140767),(1632,8892393622247377756318),(1633,8707921669113622519971),(1634,1540282755445858323),(1635,196271215050812),(1636,136903493353625),(1637,1744982),(1638,119855156830301),(1639,139653010858079),(1640,1139539913106489500),(1641,1744986),(1642,855785096552505507),(1643,1058466322579734674),(1644,1585320401457225760),(1645,63477776521376308217160503456598032408),(1646,99136086609449551277662233),(1647,1531277205324603421),(1648,15704399981),(1649,14698430626),(1650,67707815720608279433494664),(1651,72543851211628798138712224),(1652,1540282755446284355),(1653,13577312605487772573765),(1654,145690391314460),(1655,812156373513215163103913214006),(1656,196819963682851),(1657,846777897163530409),(1658,115153763410032676890648601),(1659,1711436585461309485),(1660,8302034753246813724829),(1661,1711436584387567645),(1662,27716444213),(1663,1761370),(1664,1085498367650144337),(1665,29017208394613598349262876),(1666,1720444884228071486),(1667,139103322153148),(1668,1603343596932210761),(1669,1067465274222354596),(1670,1720444884227678255),(1671,1697919189308506192),(1672,508965585322131497),(1673,4685968442362444570665),(1674,123710025162926),(1675,14020507397294648033377),(1676,231453506592841),(1677,119855291031639),(1678,139103993340092),(1679,210015244476495),(1680,1765463285496799278),(1681,517285692485822856777709636171498032316460),(1682,8302025743848535457944),(1683,4169459615997507575881),(1684,8744810636617775857818),(1685,104466155413658),(1686,995398884292640925),(1687,228705801003049),(1688,28253716548),(1689,8892344074404938457248),(1690,338961285152681613029557281593611397767320),(1691,25692367161692399082029081),(1692,1139527816935088315),(1693,139101912670389),(1694,3210053249690054672402),(1695,76169042061304768508756026),(1696,23018913830),(1697,47833453740054),(1698,138554371817629),(1699,959370087072440473),(1700,195720317935661),(1701,123160268906652),(1702,3136257265096450080786),(1703,12544200348022088310821),(1704,1121515067961442473),(1705,67707815720607179921850504),(1706,391851654179602457),(1707,136903694557337),(1708,136903627448473),(1709,68727597793340),(1710,1720444884227989583),(1711,940872212810556547104778911772),(1712,70730425408548327341686834),(1713,1540278906215915545),(1714,140202430939295),(1715,1540282755446136863),(1716,1711436585125765173),(1717,68727597662268),(1718,12175256455500821782597),(1719,1711436585125978189),(1720,51682885574706),(1721,104466222637083),(1722,27985420365),(1723,115463853326510728799469599),(1724,75264524651094624347521176),(1725,12618009845614806229017),(1726,1787975785941057554),(1727,188022797295683),(1728,1540300897388191817),(1729,1148547110146531482),(1730,1144045709810909342),(1731,1062978715951358114),(1732,196819964125263),(1733,1058450378587496602),(1734,1531292598890307604),(1735,1711436583985127484),(1736,1013431976446263389),(1737,1139513522209980564),(1738,140203706294479),(1739,103914654646424),(1740,27984846867),(1741,208922041360492),(1742,27984830483),(1743,828762948025729174),(1744,1148548761762881719),(1745,1085497268340744399),(1746,1531292599292960836),(1747,1540284404982276118),(1748,1720444882751512638),(1749,140203705983159),(1750,1540300897656692758),(1751,8560194582591139020881),(1752,210015244607550),(1753,72846599242925462586622112),(1754,1896085268621615126),(1755,66526158290973),(1756,1711436583984922653),(1757,140203706294491),(1758,104465886920727),(1759,1540284404982276166),(1760,1540284404982276169),(1761,14093884491596361850967),(1762,117658147291287),(1763,136905372737737),(1764,8154442768665032343698),(1765,139104060448981),(1766,851282594758877330),(1767,991282),(1768,1720444884026613847),(1769,130305551278274),(1770,995399983804268701),(1771,1540282755446251587),(1772,767587508751293696015187034168),(1773,77076917062680703231262866),(1774,8707921659767035486354),(1775,72544183216984530052956212),(1776,7896035226495579521170),(1777,423386198426705973),(1778,122609909039255),(1779,9408924974309382127772),(1780,572017632124321830),(1781,139104395952315),(1782,130306960498860),(1783,14698168466),(1784,1794210),(1785,70125372288515545213763736),(1786,38552155674844440691946135739633565848),(1787,136901614280841),(1788,227055460081734),(1789,112162871140533),(1790,918837140670292132),(1791,1062978718233223331),(1792,1630365194897940554),(1793,1139515171880214698),(1794,136904768413865),(1795,136905372393641),(1796,23576045938032805247467550),(1797,70125667494973017951903880),(1798,8892402627796626964589),(1799,534854781291855223646099546248),(1800,572007186294095922),(1801,2924887),(1802,563009333559468105),(1803,227055460081737),(1804,594281949282526205864425005108),(1805,122602929184841),(1806,1711436585126027349),(1807,68727060791364),(1808,14020088508102268903509),(1809,195721459228708),(1810,986391685037899923),(1811,508967238213615684),(1812,1049443179064270998),(1813,12986944728738600050713),(1814,7822248249101095469207),(1815,66528037658660),(1816,486435493899575321),(1817,1540300897387798553),(1818,855786744746107034),(1819,1121500773102297111),(1820,1121523865061089433),(1821,7646782895129132302128700384075820),(1822,14094852773211955453983),(1823,1540300897656692809),(1824,139104396075228),(1825,231453506592790),(1826,13135135721761327259716),(1827,1747458785142210588),(1828,94569275646117),(1829,101167216959525),(1830,571737854772162545914699061769733744984116),(1831,75263528310740760795472018),(1832,6641602579141110317219),(1833,11073953900),(1834,210030746918959),(1835,2809906),(1836,195720317820963),(1837,563012082338537545),(1838,7822248249101296885912),(1839,954862087989067925),(1840,855785096552456355),(1841,229254349103172),(1842,959370086870974617),(1843,103912238424172),(1844,1071986469458370723),(1845,1139540462862295221),(1846,94569476980901),(1847,4021732515179359797269),(1848,959366237774971033),(1849,93090424327065194845323289),(1850,64079857665652720261169304),(1851,968374537346662553),(1852,1148520721666203814),(1853,12987079853770187432016),(1854,27984879671),(1855,1540284404713775174),(1856,8560262141533687939208),(1857,508965588073898057),(1858,131405465313438),(1859,140201558532279),(1860,70124745022643199228035208),(1861,1080995317913600191),(1862,4169401061505099276361),(1863,140203504623791),(1864,140203504943311),(1865,140203504885967),(1866,616551570440466621900990505114),(1867,855784546662473897),(1868,62129588191282),(1869,131956429430987),(1870,107603253337730461379567668),(1871,16107151469),(1872,208923316428892),(1873,860289795624386711),(1874,1062978718233108643),(1875,68726725247026),(1876,563012082338537522),(1877,1080987070099333170),(1878,102266796671027),(1879,563009333223710775),(1880,495455338477822025),(1881,572017632124321842),(1882,97318457401512),(1883,72846562344937560609218728),(1884,594279229125681134248801173704),(1885,75263602169766953224446100),(1886,13691617309),(1887,209463139803204),(1888,66524413362231),(1889,8120655927),(1890,4807512975894178713298999415505053),(1891,227053849206825),(1892,9408767323580996501654),(1893,1148540515224502446),(1894,1067456477927940244),(1895,1139522868058890388),(1896,7859141737248313286809),(1897,13135216804148953448556),(1898,4021732515179359797276),(1899,15704498285),(1900,132507192090782),(1901,626463553862685261213461602450),(1902,1139532216055341243),(1903,72544330885506665060581539),(1904,139101912670395),(1905,1139510223138218132),(1906,139100838797483),(1907,65289669010057028514939032),(1908,139104395952309),(1909,1121499673456353443),(1910,579412160225387115235736060067),(1911,1139532216055341237),(1912,64684689514846208245563538),(1913,136905372639433),(1914,1121513418693992617),(1915,136901614297225),(1916,1121528260758667417),(1917,1139532216390869165),(1918,959378882359926933),(1919,4464548965035050205204),(1920,1148550408882839710),(1921,1148519072331587750),(1922,1878069771338784859),(1923,524942193923181557990164701330),(1924,8707921669112951423148),(1925,22971509232241996432949276),(1926,8892402627796626948264),(1927,91270404202533),(1928,1085497266528575663),(1929,113262516986039),(1930,1148531167496429742),(1931,855784546259771542),(1932,140203907334319),(1933,1148548760689107102),(1934,70730388551099426396192927),(1935,70125519893996081396629640),(1936,196819762405417),(1937,1144019320927740062),(1938,102815747006615),(1939,72846562340426815028764842),(1940,8892402629446632571036),(1941,1071985918763180234),(1942,100066833408057),(1943,15533212451343568969796),(1944,9408830389920309264538),(1945,123153691680853),(1946,1711491017931202668),(1947,102763306844201000429395988),(1948,534854176828936405283429826696),(1949,64080005230591513344573586),(1950,102768066622155797522522180),(1951,1121499673456353444),(1952,572015982856822825),(1953,108207494895616090706944052),(1954,1058450378587398298),(1955,12618536826700967952438),(1956,13135216819544397938756),(1957,71938096854073946102120617),(1958,9408852908469007352016),(1959,6863004037123065208978),(1960,129758144225455),(1961,990912328102305951),(1962,115461787800173600870228030),(1963,12214296627),(1964,206720401080441),(1965,206724830511256),(1966,138554573144173),(1967,1724948483452362793),(1968,4868357725500140129405898028990548),(1969,5111761502069134484106004545896542),(1970,138552223965370),(1971,628949711139100016641318043716),(1972,1711499815500619836),(1973,136351657132089),(1974,1612350796186705961),(1975,986394983572717723),(1976,846776247090618516),(1977,1135035757481656431),(1978,1720444883825311806),(1979,932350138709885086),(1980,210022425419838),(1981,1612420623699198152),(1982,76775645036644307150291038),(1983,1540314641753366583),(1984,197370860888126),(1985,76775977100566077822804142),(1986,918837140468826260),(1987,13135216823940968054861),(1988,121510733447365),(1989,59378191786039),(1990,9298240000219713241181),(1991,138546586026044),(1992,4381458567216062779299190237462664),(1993,1148549312391004318),(1994,98964435607611),(1995,18933216336245258146197263546890448423083939871497664907386975),(1996,824258248618221716),(1997,508965585724825641),(1998,140202632274095),(1999,108208159095515028542521468),(2000,108207716346624665693093940),(2001,121508182917277),(2002,508965585456373801),(2003,14094456515276537757758),(2004,123709890977964),(2005,9371954898027645567102),(2006,122609372487854),(2007,113262516879511),(2008,628946084214071726511920472237),(2009,14227677253),(2010,9150666053127594803268),(2011,227064855650366),(2012,8707723493685574607012),(2013,71939388288306286689861830),(2014,12987408609945915736156),(2015,208922913775708),(2016,1139532216458059970),(2017,954862088324022309),(2018,138554170384505),(2019,7600900832114974679198),(2020,4685981960310501318729),(2021,819747494782476325),(2022,7822239212209657339963),(2023,195728774242372),(2024,62266837902639098355761298),(2025,8228211731660604350630),(2026,230913146347614),(2027,7647092410064147800215337971433524),(2028,106663500767381),(2029,1144046262788145311),(2030,1148549312391266462),(2031,7600900824418393284766),(2032,8302025745497400500383),(2033,9298167937128117018710),(2034,70729982767761952366329962),(2035,131406337794212),(2036,12618536833299245678676),(2037,855784546259722390),(2038,12618473766404674478134),(2039,108206240363879092699193395),(2040,4868308207292998783531895990222901),(2041,103372012915026166255845463),(2042,62266837902638546922160274),(2043,1531362426805190724),(2044,846777347407683748),(2045,8670897547437199876254),(2046,8302025745497803276447),(2047,945894393560710356611623010332),(2048,9298167936026860560442),(2049,106663500800151),(2050,8855274923878597517424),(2051,66196289556262109247160470),(2052,123710025195694),(2053,1878063174403317802),(2054,102266662002749),(2055,1711470125062791260),(2056,116561655308380),(2057,67103352950438944728170646),(2058,75263454537274165730443410),(2059,75263712899781438152671388),(2060,524942193923181557990433161362),(2061,138544975421525),(2062,138553498247253),(2063,229263878889564),(2064,572025879334207580),(2065,1873629402086686920),(2066,72846562295390820097409222),(2067,954863187835650087),(2068,616558220159672806966648078482),(2069,8265096218101628436561),(2070,995415926924337325),(2071,13208832627163129561174),(2072,139650191056955),(2073,139104060022955),(2074,72543851211628797735723159),(2075,1135011022027137180),(2076,164381417816082),(2077,8633923006041897058458),(2078,572015982857084998),(2079,1711436584051974189),(2080,628946084214071726511651848355),(2081,1135024767264325703),(2082,140203907571919),(2083,8265096218102433816648),(2084,9298167936027800084552),(2085,233653805080614),(2086,586854611204517890820402536602),(2087,1058452577610719378),(2088,14093884489945751994399),(2089,1720477324451766382),(2090,1053944575909814330),(2091,13208949749337992069158),(2092,1603350194001715241),(2093,88521290506392),(2094,10805797016),(2095,128107803156677),(2097,195719311499332),(2098,116556621946973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1afc35d820f16a9 0x1fdc71d846c96ab 0x13ac480874704ca 0x1c2a236c82b1416) (w 0x225c72a87170fee 0x158c67d851d0a42 0x34660810d08da 0x20c44ca882b1416)) (q (w 0x400424b882913b6 0x276c0a08f9716aa 0x20c44148a0b132a 0xc2ee81a91056) (w 0x1a8465681eb1e12 0x106407086228283 0x19d44d98b6d005e 0x23e4579820d0bd2))) (q (q (w 0x36dc31144199212 0x19d420c892d1872 0x8344f1838b0bd2 0x1a844158a2d1da6) (w 0x106648488f915e6 0xc2ee84890282 0x13a20a0c1eb04be 0x16ec2e08145091e)) (q (w 0x14847ff41eb9f52 0x2402236c5630aca 0xc74824846d1556 0x10647eb86bd0d76) (w 0x276c41889951416 0x1a844158a2d1052 0x1aec6b490008833 0x28b450584191da6)))) (q (q (q (w 0xe740f586a11056 0x177424480e10aa6 0x1a343028cad0006 0x5043138bef0c52) (w 0xe2c14084a68283 0x23cc481889f137e 0x278c5058aa30d7e 0x4c1e341eb945a)) (q (w 0x2ae438687070f62 0x23cc481838b0a4e 0x118a140c60b0c3e 0xbf21cec2351b6e) (w 0x1d140a9817904e2 0x38ec72a89bf0eb2 0x23cc466870b0e1e 0x26543bf860b0d72))) (q (q (w 0x31bc41489db1062 0x54e293882b145a 0x54c5558b5d11e5 0x240a0a9c82b145a) (w 0x407c0a983c796ba 0x106613a81a91056 0x287c691848f1221 0x2bcc555820d1c76)) (q (w 0x278c27588f31caa 0x276c41889951416 0x28b4637859f1052 0x249a231cb5d1056) (w 0x39bc79b446d96ba 0x2b3c47986bf0716 0x118c23687010a3a 0x282c4f182ef04ea))))) (q (q (q (q (w 0x20ac51683c718de 0x2aac3fb828088c7 0x2d7428e88f3113e 0xf1c23181eb83d6) (w 0x28b44f18a0b0f46 0xe72140c82b1062 0x36c41c58ac90c1e 0x24247698ad315ca)) (q (w 0x26544ed893511f2 0x20a4140839d945a 0x19d4350882b1062 0x50400185dd0352) (w 0x2aac10684188503 0x28b41e388f315e6 0x54a20cc59f1056 0x388c5618aa30416))) (q (q (w 0xf1c0d4859f0832 0x9d44158a0b145a 0x2b3c3108ffe82a7 0x11b42b1856519f6) (w 0x282c13a81531fae 0x20a44ed8831132a 0x20ac51683c718de 0x278c50587a303d6)) (q (w 0x20ac41883c7145a 0x20a41ce81a90cea 0xa04350882b1062 0x50400185dd09d6) (w 0x8042e441418912 0x65c1a182310c1e 0x1ea43a58abb02ae 0xe8c090871b0eb6)))) (q (q (q (w 0x36c411a843f1a42 0x26544ed8ad315ca 0x20c44148a2d100a 0x18a44a841539056) (w 0x7ae11a86d682af 0x3ca20a0c14111c9 0x18f41a085f10056 0x20a44ed86d50db2)) (q (w 0xc0ab81410d42 0x8c623e85aa8403 0xa0600185dd11ad 0x20ac5058d750119) (w 0x1b6446088d90d42 0x23651b81fd074e 0x2aac3108c631181 0x1a844158a2d1aea))) (q (q (w 0x28dc1d386d911b2 0x8c4046802f01c2 0x23614082010282 0x2aac3108e4d058d) (w 0x1b646ba8a0b145a 0xe764b7872c858f 0x1b641638901118a 0x282c6ba89db0fce)) (q (w 0x20ac4148833144a 0xa041d3808d0d42 0x239c10082750282 0x29fc13f84a2811b) (w 0x278c1c58af31126 0x20ac41488d711b2 0xc04685dd0d42 0xe72046c48911ca)))))) (q (q (q (q (q (w 0x8065168a0b08c2 0xb1e0a0808d0ea1 0x234163875f127d 0x1802046c4eb0282) (w 0x18944bf84fb2066 0x23b42af88f08283 0x232c132889c858f 0x231c1328898873b)) (q (w 0x18940a086c68747 0x141c808408d811a 0xf1e60d800c8283 0x238220cc27f14ed) (w 0x54c5e3408d811a 0x1a84327882913b6 0x6a4140808d09d6 0x1ea001c8e50006))) (q (q (w 0x1df4154408d800e 0xa064f68b3e82a7 0x2ab2154cafb0a09 0x97c21744638f6e) (w 0x129e122830c88db 0x28aa290c26318e1 0x27422d5c68d19f2 0xc47446238312)) (q (w 0x1cb602b8f988007 0x207413982710dd5 0x57c64e4745870a 0x189c66147478306) (w 0x33606686ea8e97 0x1d4634b87d90bfd 0x1d7e48983bd122d 0x1f6648283bd1211)))) (q (q (q (w 0x254629684790b75 0xa4251bc6bb11cd 0x289a551c0ff0202 0x7d40b14abb8006) (w 0x125424b8ef0959f 0x9c3ed852a95a7 0x2bce1de89288fb7 0x1c2a55dcabb11d1)) (q (w 0x82c29383250e8a 0x1d1650586bd0d76 0x1c5257dcb770e29 0x5145f94b558a5e) (w 0x2d7626e82df00e6 0x1b3c3028e53051d 0x12546044b6d8a5e 0x6426e83dd12a2))) (q (q (w 0x34ec82f8d3b08f2 0x58a5b6c2df16da 0x3e400685050bee 0xa3c14a81bd00de) (w 0x12540158799066a 0x17de5aa8aba837b 0x3cec00380d91a51 0x2bb40b28ff920a6)) (q (w 0x276c367860506c6 0x2d5665086a11052 0xcb482982d315a5 0x276c2fb8ca116aa) (w 0x178c5b686a11052 0x14bc24780030bc2 0x414a2fbc4891576 0x1e025aac82913b6))))) (q (q (q (q (w 0x2bec350882913b6 0x239455d848f0bee 0x2d565aa86a28bef 0x25fc29b821f184d) (w 0xb645aa4b6d9576 0x14dc6134b55857a 0x259451f4b779576 0x640e488e30312)) (q (w 0x276c5d0905297e7 0xaf416c86a31052 0x2ddc197821b17e6 0x17842f1897f16da) (w 0x28ca5b6cabb0006 0x19ec22d86451666 0x20c45168817132a 0x6435086451056))) (q (q (w 0x178426e8a338bc6 0x28cc2f04b338006 0x103c3784a338006 0x19ec51f82050456) (w 0x205c4ca85c70cfa 0x2bb44158831145a 0x178c0d486450d42 0x257c07088e30006)) (q (w 0x2aec00186cd0c0a 0xc4714b7796da 0x2d563228b5497e7 0x2db65b686c71575) (w 0x19f451f8b551781 0x644188817132a 0x178c72986a10c8a 0x18144be80030bc2)))) (q (q (q (w 0x2aec5bb8bf316da 0x33845994b5591ca 0x2cce0018b5511c6 0x28cc2658a4f11b5) (w 0x328446f88e10c0e 0x2ccc2f08b5511c6 0x2902265c8e50006 0x213c36d4a3392ca)) (q (w 0x329c06887c70232 0x1bd404480490e76 0x28b42e481770fa2 0x1261c682631932) (w 0x34629a8ee10d91 0x2ab2527c1ed1c49 0x217444988d913c6 0x1a8441585330a0e))) (q (q (w 0x2cce26585f71576 0x21ac46782cf18b1 0x2ccc3634b559142 0x2c6c46c4b339576) (w 0x26546484b6d90ba 0xb3c5578831145e 0x26aa5bbc86b1262 0x28fc00689ab83aa)) (q (w 0x265424a8497136a 0x5944158831100a 0x227c3038aed0d42 0x2ddc4824bc19142) (w 0x25145174b779942 0x21ac5bb82cf090e 0x1ea46904b779942 0x36c46ae8d6d045a))))))) (q (q (q (q (q (q (w 0x380433e8a4107a2 0x205c4ca89db1592 0x20a451688051cc6 0x225c350882b1062) (w 0x3284450889d113e 0x10cc681422d96da 0x19ec5208177081e 0x205c4ca85c90b8e)) (q (w 0x19144158831145a 0x1643c3832696db 0xe343e882ef0e26 0x38435b890516aa) (w 0x20ac3b482cf12be 0x21ac5768177155e 0x28b42e384890c0a 0x224c4358aaf1056))) (q (q (w 0x17dc2658b330c0a 0x12202cc0031576 0xe3c1d7819700be 0x1e6c3a686f30aca) (w 0x1c3c1b48c190f2a 0x8ac22f80270e26 0x290451f816f02ee 0x171c33e867b19d6)) (q (w 0x28b440b89950b92 0x1914415883116da 0x224c02c86a10093 0x6a4275895f01c2) (w 0x2aec2fb8b330c0a 0xc2f185e10776 0x11a43b287b480b3 0x290451f822b0866)))) (q (q (q (w 0x84011867d0cf6 0x20c45b68817132a 0x167c47186a1064f 0x32845e086050352) (w 0x178c1dd8b3300b2 0x1c4e00185e10bee 0x1d366508b771781 0x147c2d08bc71205)) (q (w 0x205c4ed867b045a 0x20c44148049064e 0x12243508ca10352 0x32845e087130e9a) (w 0x2ccc30284eb00b2 0x17841dd85f70996 0xe47280030bc6 0x1262e487d10b8d))) (q (q (w 0x14dc02cc97d0d95 0x30f41d7422d92be 0x132e6ce8048864f 0x1f42001c00311d1) (w 0x4fc25945a180be 0x174c115867c827f 0x8ae4ca88170c92 0x1a844158a2d0995)) (q (w 0xc32e8dba8997 0x1c4e2a88de68bef 0x4242fe8e6d0529 0x154432e8713020e) (w 0x23044b688788aa3 0x1d361a087139156 0x17742fb85510005 0xbac74386e48aa3))))) (q (q (q (q (w 0x1d96822803885d7 0x50657d85510281 0x7b41948a4f12e9 0xbc001865d192a) (w 0x50412f85e712a6 0x15461fe85fa8283 0x5023c3c65d005e 0x506001878702ae)) (q (w 0x7d40abc49719ad 0xac0148c9b0bf6 0x506001865d0282 0x197464a81570bf5) (w 0x1ed60018de702af 0xa4a9c6e30005 0x1d34372415782ae 0x33042c68f991842))) (q (q (w 0x39b40a080731be2 0xa4001865d0bfa 0x2f844a9496d8f6a 0xbac50249538052) (w 0x254c0038cc10b1a 0x1ed40148e6d12da 0x19742fe8da30282 0xe2c82441418006)) (q (w 0x3fda175c4a10946 0xa5418a8f8f093a 0x20ac4f182eb00ae 0x37c40be88d90d42) (w 0x17dc57d81410bba 0x360c1ac87648283 0x2fbc175c0d50be2 0x1624370449d8c4e)))) (q (q (q (w 0x180c5f086e28ecb 0x1b8a3dacce30802 0xa5c15e82d50e9a 0x1b823a6c0731ca6) (w 0x6c27383dd1812 0x239c35e83150e9a 0x12743da800b0736 0x2fbc34686050bce)) (q (w 0x20ac50586270c52 0x19740a087650d42 0x12760018afb0bee 0x2f8214bc1c5052d) (w 0x163427c860303e2 0x197437186e1208a 0x1bc6f744f98c52 0xb7c14b80bc80df))) (q (q (w 0x42c2808602852f 0x12cc03f82970296 0x1b845f085530b1a 0x1bc3b288db0dc6) (w 0x163451a8ffa80df 0xedc5fa86e30dc2 0xc54037800b02fa 0xbac27c8ed30d7a)) (q (w 0x181424e85dd09c6 0x189c3148bef0d1a 0x29544158a0b145a 0x5043b286a11052) (w 0xc57d85f70cba 0x7b42fe406f8912 0x52e0158de68283 0xa5e82289a10dc5)))))) (q (q (q (q (q (w 0x37c466083591e89 0x55c001878701aa 0xbae80788e682af 0xd0401c835b0e25) (w 0x411437086e30b1a 0x55c61180030cba 0x79c0a5415780de 0x96434b87510902)) (q (w 0x297c2c5858d0072 0x19740ab85dd0bee 0x120434b414b8006 0x55e4bf853504b6) (w 0x23040f3cf950d79 0x1a84473882b1416 0x52c312860500de 0x52e1ab83c680df))) (q (q (w 0x2ed432e89850dc1 0x237a037c00300de 0x3efc5db88d90e02 0x20ac50588e7078f) (w 0x3c5224ec4890d42 0x138e37086e50cca 0x199427cc35b0dc5 0x17de037849c8a03)) (q (w 0x1b84372866503c1 0x3a1c75641e1a08a 0x20a453f90450dca 0x17dc2bc81e08e03) (w 0x2cc7b841e18006 0x3d947a685c109d2 0x1b8482284050d12 0x1c040f08505092a)))) (q (q (q (w 0x15e40378fbf0a0e 0x1a844158a0b0bce 0x122400185f7091e 0x78657b873c8167) (w 0x265405988f9122e 0x123c2bc86a11062 0x2e62059c0030bee 0x41142d9802b01ee)) (q (w 0x15e41ea8f4d09ba 0x411427144e988fe 0x2cc7e284e889c7 0x1be03780030bee) (w 0x1b84059c6830d8d 0x25fc4cd870089d3 0x1cf447545f789d2 0x17dc350470191fa))) (q (q (w 0x55a2fbc00300de 0x230a0abc97f0c62 0x224a389c8c7154a 0x1a84415874d9876) (w 0x1e1e67e88948ecb 0x20a452a87650e25 0x27d40ab8ee90d42 0x17dc2a9858b0b1a)) (q (w 0xc03785e7091e 0x224c6118c5882af 0x25fc4cd85f79182 0x1c4c77485f68e27) (w 0x55e03781570bba 0x55c2bc852f09d1 0x24d2037c00300de 0xa8453f4157976e))))) (q (q (q (q (w 0x27d437042a18baa 0x1bc3728359208a 0x27d414b45f78006 0x17dc2c6858b00de) (w 0xd54780406f8006 0x233461488b6852f 0x1bc47245f78d42 0x1704093835e80df)) (q (w 0xaa2389c6890cca 0x22f23b2c02b085a 0x1eb23dac8d31036 0x4b4374474f8e9e) (w 0x3d742838a9892a7 0x25d61fe8f2a92db 0x19f24face7d1171 0x17430c8aed040a))) (q (q (w 0x20ac5058ea0955f 0x10543a288d89577 0x185450d85c71ad2 0x2fa3a2c8c113ea) (w 0x3a82599c1270262 0x20ac5058a2d0e8a 0x25ec10a833c8e8b 0xe40498e2896ab)) (q (w 0xeb41d5899896db 0x2aee55d86a096ef 0x1d125dbca0b078d 0x20ac5db86671e2a) (w 0x1b8412684890d42 0x2ede03780030dca 0x3c525e0c6e10005 0x2fce3728be1849a)))) (q (q (q (w 0xa640cb874f1ad9 0x1ed41158e590bd6 0x199c7ae89351e92 0x174c49d84eb0862) (w 0x2552218c9950c7a 0x26642598561155e 0x123c48b83ad0756 0x22f41358193032a)) (q (w 0x174c2e8843117e6 0x2954370863d191a 0x28b44028817132a 0x20ac4188829106a) (w 0x24b424489090d42 0xc5db893b11a6 0x1d3e03785e30352 0x3cc407bc0f70551))) (q (q (w 0x282c35d850707aa 0x11447ae86a11056 0x1d1241ac0350cce 0x20d4350848917e6) (w 0x1bc2f0874f1782 0x2fcc3da45e18006 0x28b44028f870862 0x1a8441588311052)) (q (w 0x6a424485e10dc2 0x10c603780030bc6 0x19ba2f0c66717fd 0x19ba3a2c0350066) (w 0x3d3c7f3850508a2 0x20d60bc85c88e9f 0x1f564bf84fb0fa9 0x17840f8821503ed)))))))) (q (q (q (q (q (q (q (w 0x224a0fbc6cf0bfa 0x257c07088d90996 0xd6c1ae81f70c0a 0x105483141f78faa) (w 0x3ab47b5894e8997 0x1e620fbc1f70bc3 0x5f40de45518aa2 0x7dc2a8895f001a)) (q (w 0x125424b86e90faa 0x6f600184310912 0x22bc4478aad10b1 0x18b4752800c83ef) (w 0x125c24a897f09f6 0x141407d86ca8aa3 0x1f56363895f0be6 0x178c21881bd0aa2))) (q (q (w 0x353c71741bd80de 0x231446688910aa3 0xd743744aaf919e 0x2f6c70088a0976f) (w 0xd6c3744bc1913e 0x23642a888e097eb 0xd47bb455191c6 0x36c1b186ce97ff)) (q (w 0x36e5db80551b9a 0x22825dbce2f11c5 0x278c2a84c1999fa 0x1d022a8c6a11056) (w 0x181c0a88835019a 0x225c2e983851c5e 0x23044708c190aa2 0x26544158a2d1052)))) (q (q (q (w 0x2f6a2a8c6a11062 0x20a4557855119fa 0x3ed4350882b13c6 0x6041998f3a8aa3) (w 0x25fc29b81fd0aa2 0x2f02199c1a90a0e 0x230428283e7185a 0x1a84415880501b6)) (q (w 0x66c77640db8bc2 0x2fd400682d302fa 0x26d40be89aa8aa3 0x27d46f8863f12ee) (w 0x36c2a888c10bee 0x26544158805092a 0x125c19986a11062 0x66c78740db8912))) (q (q (w 0x306400689b51c5e 0x201441488c111c2 0x20722a8c6a11056 0x1a8441585511d5a) (w 0x178622885048aa3 0x15446f8817d0e9d 0xccc06d863d0e8a 0xc24b8489092a)) (q (w 0x1bc2f181bd0862 0x37342f08e8a80df 0x1d1424b8aeb0dca 0x21a206dc52f0dc2) (w 0x10120dec911131a 0x2cb442e433388a2 0x2392202c8d91126 0x1474753406f80de))))) (q (q (q (q (w 0x13ec4ba880e8863 0x19e03385a08aa3 0x25fc27d862d1d49 0x5ec0fd8ee489f7) (w 0x99474c41fb8336 0x178665a8aca8b43 0xea474c45f784d6 0x1d3e1c58f8a8e83)) (q (w 0x2552079c0f30fb5 0xeb40ca899900ba 0xe142e885d30326 0x1a744c88995071a) (w 0x235a02ec26b0e3a 0x1f6e38e89950e7a 0x23f4817838b1661 0x3ac2407c63d11da))) (q (q (w 0x9ac45e88ad182a 0x1f6c460883591b2 0x17643898507101e 0x1b94271863d0bb6) (w 0x122403786e1091e 0x230c8008a9e8e27 0x20d446688c511a6 0x3f8c40749758fb6)) (q (w 0x1764271863d12ea 0x1bc370848f0bb6 0x21047df44e38e26 0x138e24484e28e27) (w 0x203e481864f1215 0x25d6479864f11f5 0x1b5c7d3838b1385 0x1fe44ca8a2d10a2)))) (q (q (q (w 0x3cc25149ab8e7a 0x2abe7e688c481e7 0x391217fc2ff1a85 0x2b944744bc18716) (w 0x20e43f589c10752 0x236447088db0716 0x3cc24f483991ae 0x183c3fc80f393c6)) (q (w 0xe2c52985d10c1a 0x24d447c83a91ee6 0x236441c89171286 0x1764275848f0b3e) (w 0x20e6244806f09c6 0xe9c42682011355 0x242c407855f15c2 0x240447e88c511d6))) (q (q (w 0x3cf44f689c28403 0x21047f186ba874f 0x182c3278d311736 0x270e2af8b169357) (w 0x26ac488892702ae 0x2d321d3c38b074e 0x23ec8238975058e 0x80610083a711e6)) (q (w 0x441a182c50365 0x176424782008367 0x20e4473806f09c6 0xea42fb42018912) (w 0xe9e441890f116a 0x236446d851d1385 0x123c46b88df09c7 0x322fbc06f0bb2)))))) (q (q (q (q (q (w 0x25d66f0883982ba 0xa3c02b81651489 0x26fa4d5c38b0522 0x29160ba8a7f0fd6) (w 0x294e42b885504ca 0x149c35c86d30235 0x127c39e818d154a 0x270452a84610b8e)) (q (w 0x1e7c3ce8a2d13c6 0x218208dc38b0e42 0x409c44b8fc30792 0x21ca1e4c87d115e) (w 0x29fc08d87b71572 0xf241c58cb314a6 0x39d21e4c5db0752 0x118624b849512ea))) (q (q (w 0x1ae651882d709be 0x22aa390c4df14cd 0x25d61c5885d0366 0x21545a6c26b1aa9) (w 0x2364390897510ea 0x1ae446b88db0752 0x176c2fb85d9091e 0x142a5edc8c100de)) (q (w 0x46c43c450b89be 0xea4659850b14a6 0x403a08dc5e90bb6 0x137c420845b1b22) (w 0x3ab41e4871f0f4a 0x17a41c588db0236 0x23042ec88d711b2 0x8042fb848f17b6)))) (q (q (q (w 0x54c3e6411b80de 0x54e55e8085058a 0x1dc17184d90fb9 0x239c244811a8793) (w 0x46e1008a5f11d2 0x80616b8ef908c1 0x3af2230c1651589 0xa44385817f1eca)) (q (w 0xe1402b80cd0526 0x31946378da50942 0x210441d87ef0f76 0x24a40068ea1029e) (w 0x1282066c8871f1a 0x1fbc3dd8a1b08c2 0x17de28e8ea11082 0x125c06687cd91be))) (q (q (w 0x46c16b88d9092a 0x3d5c75540cd80de 0x230408d80cd0fbb 0xe2c75f8ea0819b) (w 0x1f34529c8f51f1a 0x9ac45647cd91b2 0x177c17087cc958b 0x33608d806f019a)) (q (w 0x221c45c89f51a5d 0x241456f89288f9b 0x3854562843097b7 0x5740498e749843) (w 0x3a1c5088bf91fa2 0x3344734c2985ae 0x1cf41068cb8819b 0x28b44e089bf0b8e))))) (q (q (q (q (w 0x15742b0879f0f3a 0x119c7468b7513ca 0x24ec47c838b0752 0xd92106c92d122e) (w 0xef447443659ea2 0x46c4f2c8e30f3b 0x1f3430a86f896eb 0x170c283845b1182)) (q (w 0x19a41af812707aa 0x2fa451886e10c7a 0x1bc2f284db16ea 0xbfa3e6c0cd0236) (w 0x1f1217fca1100fe 0x21ac45c8abd13ea 0x233c61ec9130b0e 0xe2c5cd88da98b3))) (q (q (w 0x230a638c8d70c2a 0x2362648c8c71d62 0x199c78a8c5918e2 0x26ec370863d0cd2) (w 0x177c1708b7517d2 0x334037811b0f9a 0x23ec1c58f668f9b 0x136c7734c959216)) (q (w 0x2ffa64ec5e51df2 0x327417089bb15a6 0x1d1474589b90896 0x26ee0378be90dc2) (w 0x2dd264ec4db1461 0x1f34319825f1376 0x3ca066c0cd0236 0x2e6c3fc86190c2e)))) (q (q (q (w 0x239a079c38b0e7a 0x86c14a40cd819a 0xe2c47d47cd8432 0x3f643eb49bb9216) (w 0x33624780cc96eb 0x6241a08f8112ed 0x2572656c9c51422 0x24c444388b91ebe)) (q (w 0xea40c7815292bb 0x3a3c3338f1482a7 0x330637286e11973 0x330e650863f126d) (w 0x1b943708bff1d15 0x33624480cc99af 0x279e48589e710e1 0x239a670c42d0c75))) (q (q (w 0x3cc48b4ceb93ca 0x33e649d890911f2 0x250a67dc0351fb5 0x23a681c93b0c8a) (w 0x23e4749005077a 0x23e448b8d0301e5 0x2e043c34d039276 0x79c420883b0fde)) (q (w 0x99444947878c2a 0x79c420871f1a43 0x239c47188c10c2a 0x23d45cf88a09a47) (w 0x3242697c8cf1226 0x236469786150f0e 0x1e1e31e8cf90c7a 0x174c13281ab10e5))))))) (q (q (q (q (q (q (w 0x1fbc58f871f1436 0x18540f38bbb1082 0x46c6914c919f2a 0x2cfc43c40cd819a) (w 0x33e61d488d68237 0x348e4cd897f1dd1 0x2e84602855f1a25 0x23a446d88ab10f2)) (q (w 0x34be46088df1a27 0x238a6a1cafb0199 0x35760668d559a46 0x32b4427807f1c85) (w 0x236c47085230f02 0x32742478d5d11d2 0x1bc0668d230bca 0x32844ae45239a86))) (q (q (w 0x2576110828e8f03 0x136c57589511a75 0x25442478d2e92a3 0x33469185e50a46) (w 0x3d4c154452380de 0xcd429a89a312a3 0x161c4d582ff1a76 0x348c48288f51226)) (q (w 0xb842ef806f019a 0x32b6291848f00de 0x235c46d84b711bd 0x349c4974d5d8c8a) (w 0x181c6ae88fb1216 0x2b4a3f9ccc30fe6 0x32b46a187f30a16 0x177c0668d23091e)))) (q (q (q (w 0x1fce037852305c2 0x244c5018afb1941 0x348c45c826b127a 0x33bc135871e95a7) (w 0x12ca656c7a10716 0xb1c47688ad16ee 0x1c042e885d3195a 0x2ee442787c7163e)) (q (w 0x12dc46542c78c8a 0x191416388c71186 0x3ff43b242c791d2 0x1b1c69d8421084e) (w 0x23d225bc52f15d6 0x148c2ef848f15a6 0x1bc0668d23119e 0x123c16347018fe6))) (q (q (w 0x1fcc38085230bbe 0x148e066806f096e 0x231446189c31195 0x1c067d5806b118e) (w 0x229c47d85cd1119 0x157c82a8b648b9b 0x230c4658e410752 0x1c040358507118e)) (q (w 0x3342f285231f56 0x14bc2d586c68e03 0x3342f2870115d6 0x1c042ec88e28e03) (w 0x1efc24f470180de 0x1c0624787008ecb 0x244c4a285871729 0x1c042ed88e28fe7))))) (q (q (q (q (w 0x32ac363470180de 0x23442978aeb07aa 0x19d429180cd0bca 0x3cc48749458e02) (w 0x119c3d249c391e2 0x242c49782650716 0x2354453891911f6 0x177c38085231aba)) (q (w 0x1c06247806f128a 0x17041ff83d50905 0x18dc07d81010a0a 0x16ac1118ac1066e) (w 0x1c042978aeb0d8e 0x367a1eac0cd0a46 0x11142e04097812e 0x3ec0808b990a0a))) (q (q (w 0x34ec11086c88a47 0x2542380c53512fe 0x251637286c706c6 0x3be466b82d71ce9) (w 0x3a2c22889450e02 0x348c57d86e10dca 0x2546066806f07aa 0x34ec4a88ff919ad)) (q (w 0x11444a285350e02 0x1b846918afb1d16 0x25461ea80cd0dca 0x2b4e35880b709c9) (w 0x1f456986ab1f21 0xd7c7518127092e 0x7c27485371d0e 0x9342ec81db133e)))) (q (q (q (w 0x1bc1ea86e10dca 0x3e4a274c951019a 0x32e43724ad3849a 0x174c3a687f896ef) (w 0x227a3a6cde10312 0x123c3a64cab8c0e 0x13a42f28c43092e 0xf54370863d12a2)) (q (w 0x21e23a6c8c100de 0xf72656c2651a22 0x3f043a68cb98d56 0x11442258945092a) (w 0x26e400d8b771d16 0x1794372835d1886 0x33403786e109d2 0x269c595474d87aa))) (q (q (w 0x21e40c781750362 0xf7400788931156 0x125424283b91f82 0x1b945ff863d0a6a) (w 0x1d3437085e5091e 0x1ac415e895109d2 0x269e03780cd07aa 0x1b8436385f30a09)) (q (w 0xd7c09689a716ef 0x335c37286e1049a 0x3341ea84e90e9a 0x5d415f89ea934f) (w 0x22ac46c887910ba 0x141c4d3889309c2 0x335c1af812d16ee 0x13a42f2874d1d5a)))))) (q (q (q (q (q (w 0xf5437086e5049a 0x13a64a880cd00de 0x1d3644b8a971129 0x37c24d3c38b0ec9) (w 0x9344bf8ad303f6 0x334372835d0dc2 0x88c3ea863683f7 0x7ec36386cb1582)) (q (w 0x1bc2ed80cd0dc2 0xe2c598873c83f7 0x1f5648988f5120a 0x27ae46b8b9111b5) (w 0x141c3ea88d91386 0x335c1af812d16ee 0x177c2ed848f03f6 0x18f435b84eb09d2))) (q (q (w 0xf5437086e5049a 0x1be4a880cd00de 0xcdc06d80fb16ed 0x2bac36382230b56) (w 0xf544a8806f0a5e 0x23c2037c489019a 0x28ea066c8cb074e 0x23a460288db1242)) (q (w 0x235a0fdc8d911ce 0x7ec46f43a789c6 0x138e16d88d087ab 0xf5446044e985ae) (w 0x2a0480743d589d2 0x239a2d5cead09d3 0x2df442e47d589d2 0x254642087bb11ae)))) (q (q (q (w 0x1f5644982650fa9 0x23020fdc1fb1181 0x264c14847d58faa 0x2b4e71188e09387) (w 0x1334598c2e50d65 0x13407c807a96fb 0x171c31e8d009987 0x263c1c5873d0f4a)) (q (w 0xe9c47447a58e3a 0x20e450243a789c2 0x20e624b84951bc2 0x1bc35983a703f6) (w 0x23820fdc8e70cea 0x33be46b83a7953e 0x1f520fdc48f03f5 0x239c0fd88d90a3a))) (q (q (w 0x1f561c58adc83f7 0xf520fdc1fb11bd 0x7ee24781fb0cea 0xf564968af3125d) (w 0x2a020fdc1fb19d5 0x297c1e38f151d5a 0x1b9482286e10cca 0x2cac43b4af383f6)) (q (w 0x2c7c53f8f571152 0xb841e388411076 0x18f452f8af305ae 0x7ec370806f0d5e) (w 0x147427441fb91ce 0x286c13f84a089d3 0x13a469088cf1122 0x403c42087bb0fde))))) (q (q (q (q (w 0x237c0fd88d90a3a 0x2bce0fd8eaa89d3 0x59450d88391171 0x9ac25080570526) (w 0x1eec3f784e915e6 0x236428e8ea11082 0x396c46b4af383f6 0x2bcc5978d0191c6)) (q (w 0x230446c81fb00de 0x23642fb8a5295e7 0x1acc0fd8af309c2 0x17de46f84e900de) (w 0x17dc16b87dd1181 0x8320fdc1fb09d2 0x239a106c4cd09c2 0xb0442e41fb83f6))) (q (q (w 0x2fa48228e8689d3 0x217469b88d68bef 0x1e92529c2651f2a 0x2bce42f8863196a) (w 0x2d3265ac06f0d5d 0x246443888bf0752 0x9ac5794b4d91f6 0x1e944564d3790b2)) (q (w 0x20743ba87f9131a 0xd0431e88350f4b 0xaf45f48a5f0dc2 0x22b44ba8874906b) (w 0x1e94756826b05c2 0xaf441a8b4d180a 0x236c26d84df1a6e 0x7ec65a88d900de)))) (q (q (q (w 0x1a643148672906b 0xd40198d350d36 0x16ec0818fa9028e 0x1ab24bac47f0b86) (w 0x230441a8c0580de 0xaf45298892906b 0x136c16b82dd11b2 0x1ab465a883503f6)) (q (w 0x17dc4ba4a5380de 0x216c4f788c309b6 0xb74529889110ee 0x1bc41a82d705b6) (w 0x123c0fd8cb511b2 0x7ec26d8c048bef 0x1b8431e8c90906b 0xb9417188e3011e))) (q (q (w 0x18f4638408f8d6a 0x31641de8b4d0dc2 0x25d426f808e92eb 0x23642fb81fb00de) (w 0xb5c357408f906a 0x13ac3c386e092eb 0x1bc4ba81fb0b3e 0x20d404785f713ca)) (q (w 0x1f64485408f9182 0x7ec2638c048bef 0x1aba047c8e7011e 0x416c28241fb85ca) (w 0x137c71c47878b82 0x137c17186b48fb3 0x235c0a98878906b 0x54e46d88ab10ba))))))))) (q (q (q (q (q (q (q (q (w 0x3aea529c4df1661 0xb044c14b4d89c2 0x33f4460498380ca 0x260440c4c059126) (w 0x236c42e88931156 0x1f6c6ec4c599d5a 0x1384756869d0efa 0x18f462c82bd05ca)) (q (w 0x1abc37086e50682 0x348c0ed806f0d5a 0x9348228f15011e 0x335c3edc6e10dca) (w 0x224c4c1885c98b3 0x3ab446d88d91156 0x23644f588de98e3 0xc5463884e111c6))) (q (q (w 0x141c29b852f184e 0x31641af812d16ee 0x1b84372824d0682 0x1bc35687db091e) (w 0x3e244a249eb811e 0x112c1ef86e108a2 0x123c06d8e8b09ca 0x3bdc62686ad0fb6)) (q (w 0xd744dc806f0d5e 0x23c37286e113d6 0x335a4a2c9eb1982 0x1f6c4a28afb05ae) (w 0x1f6e047806f0d5e 0x224c4f38c470dad 0x19cc12581cb057a 0x2fec18a821f0c7a)))) (q (q (q (w 0x28ac12d86c90d26 0x72e283853712fe 0x113422281c707bd 0x14145cc84e5150a) (w 0x3ec35786ad0736 0x1b2c515862f092a 0x72c03541c78d8e 0x23048188d23038e)) (q (w 0x348c75687db00de 0x2fec24041cb811e 0x123c0e5439b8d36 0x12065e6806a8397) (w 0x28ac364821b0735 0x251629a853712fe 0xccc01b84451e19 0x1abc2828b9905ca))) (q (q (w 0x28ac317849501f6 0x2302199c6c70d96 0x72c19989450902 0x23c69187db00de) (w 0x92c04e82ba8397 0x19cc24b8033049a 0x1b2410d869317f6 0x71c29b897f1456)) (q (w 0x23c03781cb189a 0x2e620e3c48f0fb6 0x40407d85c108ee 0x2bac3638ac11456) (w 0x23c69181c70a5e 0x73427d81a6838f 0x1abc35682e707ae 0x1a4c330869b043e))))) (q (q (q (q (w 0x348c29789450436 0x390431286c912fe 0xcce27086ac8397 0x390429789450396) (w 0x72c70388d08397 0x348c0e38e410a5e 0x71e3ed808f00de 0x12844388065114d)) (q (w 0x29fc42687b71eaa 0x230446c9031103a 0x181c69341cb9d5a 0x71c24781ca87af) (w 0x24f20e5c5070fb6 0x2ebc73144458f02 0x349c4654481909a 0x32842408bb911ae))) (q (q (w 0x1ab4264844511d2 0x1b2430288d91a5e 0x1bc0e58af11a76 0x14d428381c70fb6) (w 0x7ec46841cb811e 0x1f6c03781cb14ca 0xb8c1708df48397 0xaa401a83b91582)) (q (w 0x18dc4d1842b084e 0x125424781c706c6 0x1abc36386cb0446 0x72c047806f0d5a) (w 0x2b0429183368397 0x12dc57586c70446 0x138c35742a98a5e 0x1bc15481cb12ea)))) (q (q (q (w 0x1aca0e5c7db011e 0xf5c46b42a9899a 0x1fca222c8df11c2 0x20e2271c8cf04ca) (w 0x329c46f44fb85ae 0xe7c6d74523810a 0x1e064fa884c8c5f 0x2f423f9c7db11d1)) (q (w 0x157c64c48d185c6 0x224c4a2c8df11b6 0x71c47188c10c8a 0x148c45549e78fe6) (w 0x2ee442787c710ba 0x2304291c8db0c8a 0x1fcc0e388e309f6 0x1bc4f388d113ce))) (q (q (w 0x357427188a089f7 0x1f6c3f984fb15f6 0x138e0e3808f0396 0x170426d83ff0905) (w 0x3ec08086ad0a0a 0x2bac3638ac112be 0x138a241c52f096e 0x72c0378483091e)) (q (w 0x2f1a047c1c7011e 0x6542e941c78abe 0xfd2241c6530397 0x1c941b784b10aba) (w 0xfd6323895486df 0x64632481910ba5 0x35fa25bc08f11c9 0x1c2c1c186eb0ac2)))))) (q (q (q (q (q (w 0x25540c886ea8707 0x37b2271c70d0e16 0x12f46f244fb8446 0x15762058d6c897b) (w 0x10ea3edc2751ed5 0x12b4665443b8816 0x52e334814a8fe7 0x2cea468c495200d)) (q (w 0xb476749e7805a 0x29960198f1c93d7 0x32ca542c1f51dbd 0x13440b84af1875a) (w 0x15c62b88a1682e3 0x3b1206fcedb01bd 0x13141e54a178052 0x266c5928ee88797))) (q (q (w 0x299609a8a649677 0x20e204bc007012d 0x98c4c14839891e 0x37e00380de9307) (w 0x35225b6ce9716d9 0x321c65e4b778c32 0x30e45bb8b998e1a 0x2f463228c989773)) (q (w 0x2fde26e847f17ed 0x316626e81430b7d 0x1a4a638c3ab1729 0x32dc46c4c918bb6) (w 0x32ec0244c999182 0xcce2ec83329967 0x22aa0fdc5db03f5 0x3c641ad8cb59632)))) (q (q (q (w 0x154c46d803910ba 0x235a65bc58d0b16 0x154c1328cd79ae2 0x12dc65b833311b6) (w 0x23a46238c06996f 0x99413a806b1c0e 0x32de25b8553196e 0x2c165168b050b8d)) (q (w 0x381265bccb71181 0x13943584d278bbe 0x261a697c2db1a4e 0x238250ec66d143a) (w 0x22ac6978e8f195a 0x21744718039143a 0x23642a988e711b6 0x32642c6858b196e))) (q (q (w 0x3a344564c99896e 0x2c5c58287c49a6b 0x2c1647a838b154a 0x2cfc0d786790ba5) (w 0x1de45168755132a 0x1b8c1a08c1f0eea 0x5d40c788e10cd2 0x22ac43c8cad057a)) (q (w 0x13846218bcd0d62 0x238c01c8e8d11ae 0x18fc1eb467991be 0x326433c88da995b) (w 0x23642a9858b0b1a 0x251233cc4b7196e 0x251647488e30c8a 0x8a2629cc5318d9))))) (q (q (q (q (w 0x30742cd81330252 0x8a627080190bbe 0x230465b86791289 0x251655688708cf3) (w 0x27de34c89f70d25 0x29ea648c2591921 0x24f253dc5d908fe 0x235c53d8c530c2a)) (q (w 0x2a940f380390c0a 0x1c8c53f87251076 0x236c132827511ce 0x161c5e888fa94f7) (w 0x2f461328b950752 0x15dc2bd855314f5 0x29ee25b86790af2 0x236a629c4db1a65))) (q (q (w 0x4041328c5319ae 0x9d43638223066e 0x1b72629c52f0d96 0x23a48188ff10c8a) (w 0x213408d8b4d1a4e 0x99453f881d0fd6 0x2f4446d4b4d8c0a 0x4040828c53169a)) (q (w 0x88c18a8275066e 0x29ec29786c70d96 0x12dc33c85790aa6 0x176c59844b79182) (w 0x29ee25b88e48cf3 0xfc25a6c2d90571 0x16aa5e8ce011592 0x229478c851d1d0e)))) (q (q (q (w 0x1c7a2d5c89d0072 0x32664208c539eae 0x1aea1e3c8e7078e 0x326664c8cb79e66) (w 0x245c45e826b16d5 0x8fc34986051932 0x1974371834106be 0x176435782bd078e)) (q (w 0x1d443028c20878f 0x1b8c1af823f048a 0x33428e8cef0cba 0xe2066c3c711ce) (w 0x16ac3f880cd0a02 0x23c2c6858b0aa6 0xf1e6918892819b 0x314c42740cd819a))) (q (q (w 0x23a43a8cc030b57 0x3832610c55316d7 0x282c0d08cb7036a 0x12cc71687c502ba) (w 0x1fc2ec86b309c2 0x235c1d482fe836b 0x2fe416b88db036a 0x112422b88e71422)) (q (w 0x308450881330072 0xf3c55b85531126 0x33604780cd078e 0x37c20dac7dd11cd) (w 0xe41ad82ff99aa 0x16342c5889305ae 0x6d606681b5011e 0x12cc1e3c99912ed))))))) (q (q (q (q (q (q (w 0x31c41d687c50ff2 0x23cc1358e99103a 0x177c5828e8d1a6a 0x23823eec2e10d5e) (w 0x2c1643c88ab1f36 0x2bec3ee8c2191c6 0x177c35747dd9126 0x35844788c5385c2)) (q (w 0x2bec135882101e6 0x1f7444e88b51252 0x3ce46d86b709d6 0x25d46978ba516d9) (w 0xb5c77c88388fbb 0x163407988930fba 0x23c0da85530b16 0x1e0463640f3819a))) (q (q (w 0x148c47441b5927a 0x154c0da82c70452 0x23c46c80cd01e6 0x3cc68941b594f6) (w 0x6d453d88d9019a 0x21e47b688aa836b 0x6d60da88de8453 0x213c163cc6d11d1)) (q (w 0x1fc2a984b30f8e 0xf3c55b88931422 0x236c06680f3011e 0x230453d88d9036a) (w 0x8f40d340cd91ca 0x3122079c1d3039e 0x381c35c41a784d6 0x23c2bc855316d6)))) (q (q (q (w 0x23c2bc88e8836b 0x1b720dac1b5144e 0x20e2291d0310b56 0x148c35cc2d70a16) (w 0x14bc38a88e91942 0x15e42a981b51a46 0x6d64608893011e 0x22f2208c08b0821)) (q (w 0xa9c372452394fa 0x41147658bb5054f 0x1a7c0668781976a 0x29ee200904e8fbb) (w 0x1aca53ec2631d4d 0x104a57dc4e10bb2 0x29fc1a487e50fd6 0x2c5c57882630e3e))) (q (q (w 0x306a209ca3b0abe 0x1b6436a83410c7a 0x8e42098a5096d7 0x2bc44908a3b15c2) (w 0x3a5415d44138a3a 0x36d43f24ae1856a 0x248451d8cbf023a 0xbbc46f851d0826)) (q (w 0x236433a869f019a 0x239c46d87dd11d2 0x28ac364411d9126 0x37ac29a85371dc2) (w 0x47634f80cd023a 0x122209c2631501 0x21043f787bb19be 0x238c13486151e6a))))) (q (q (q (q (w 0x236408e88df1d56 0x26dc6f847dd91ce 0x2a061ff86671477 0x7cc0a584010c05) (w 0x177c598414b8cd2 0x35c7a28df09663 0x52c06c8d8296db 0xe41ac8b6c8297)) (q (w 0x1f763ee8892974b 0x2aa068c0d10d8d 0x1dec1ef8731001e 0xd0474582a50896) (w 0x1b8437287451372 0x2874553855306fa 0xaf4131808500ca 0x2f3435788ab10ba))) (q (q (w 0x3ac446b85df1a4e 0x3e47188e10c7e 0xd5462184971bb5 0x27042e982290312) (w 0x3c43c8b730fd6 0x238431f8eb111ae 0x47446c88db11c6 0x334068822d0c0a)) (q (w 0x3e44987dd0d3e 0x18fc2338b5117a5 0x1cc61d48b7a8157 0x26640c48af51155) (w 0x2c7c6538a3f00fe 0x4f42d2477b8f8e 0xeb43bd8b36827b 0x2e842af8b650756)))) (q (q (q (w 0x238c46f800f11d2 0x1bca3bdc8db023a 0x33c43878955010e 0x2ee466f8ca7031a) (w 0x1f1c58f8b771912 0xeac1d687ef0f76 0x21e459b855f16ca 0x238c5d0855f0ef6)) (q (w 0x3c46d88e911be 0x3e44988d9023a 0x268408ecd650071 0x16341ac86e48ef7) (w 0x1f7669581f88b1b 0x24d2553c0ab11ad 0x2bd649d88f90156 0x257c80a8fb10e8d))) (q (q (w 0x380c775831101aa 0x2cde0fa8007065a 0x2f0c18a8c4b11cd 0x209c28280d71b0a) (w 0x18146708421136e 0x5fc10087471936 0x2cdc0fa816502fa 0x1a7c066800f1be2)) (q (w 0xf5456f820c8e8f 0xa4c502805714ce 0x181479f82e1062a 0x92c31a420d8bee) (w 0x83410081a50492 0x2cdc3a3904102c6 0x3c6f8800703ea 0x2e920d2c69f019a)))))) (q (q (q (q (q (w 0x69454082018296 0x3c9a0d2c69f019a 0x37ea106c66103e6 0xe406b83110e96) (w 0x7d41068f270cbe 0x6943a5cdf10e8f 0x69634f80cd001e 0x209e2af8ca10db5)) (q (w 0x276c474855f18d9 0x239c28e86bb1076 0x28167ae83d50bee 0x380c1a08849104d) (w 0xd8c80a816502be 0x6940038e6b0c0a 0x1a7c066832d11be 0x4052413cdf1001e))) (q (q (w 0x1c29b897f02fe 0x212441388e89093 0x1a7c066800f065a 0x209e0d28a051be2) (w 0x1c0410b8e252029 0x1b24365836312fe 0x9bc3794701865a 0x28166778af49093)) (q (w 0x286c2e982510cf9 0x210c3f78b1f102e 0x94647386c31082 0x944540c63f11c1) (w 0x238c1708a050bbe 0x1c047ae8315203a 0x1a7c066800f034a 0xe1481c81fe84a3)))) (q (q (q (w 0x26c45dd826f04da 0x22d44968ea71c3e 0x9444948821124e 0x3d741778315203a) (w 0x1a7c066800f0e02 0xd547304251834a 0x23646f88eeb04a2 0x3c34f80cd05c2)) (q (w 0x412c0ab4251904e 0x55e25989890f92 0xc540ab8bdb1275 0x90c6d08adb0aa6) (w 0x1f5c0d080570496 0x9440d287011eba 0x1fc16b8e790312 0x33441383551422))) (q (q (w 0x11b20abc00f0d3e 0x2b46d086b30896 0x39d42c583f709fa 0xabc61483131bfa) (w 0x1c005816102ba 0xd5473c8a1102ae 0x209c380863305ae 0x69434f80cd001e)) (q (w 0x8a447040ad84a2 0x210458f822882af 0x239c80d88e116b2 0x334007870111be) (w 0x2b412881a50d3e 0x239a056c8d911c6 0x10ec4e342519dae 0x25a414942af87e2))))) (q (q (q (q (w 0x1fbc3dd84a100ae 0x239c28e86bb1082 0xb8446f83f184a2 0x3c0568d23034a) (w 0x71c470443b91b2 0x21c4031816888db 0xe14020846d111a 0x276c6d28c390942)) (q (w 0x210441d87ef0f76 0x147476b84310d76 0x239c46f83f105c6 0x3c0568d23034a) (w 0x1a7c06687810876 0x35f2007c8d9015a 0x1c7c24f826f04da 0x3c46d40ad8f76))) (q (q (w 0x6961a08de8801f 0x2ab21f8c78b0615 0x8b406844318f7e 0x10ee04a8a78845b) (w 0x1ab2236c223067d 0x1c06264858b8bbe 0x3a413c21f030d 0x3d04470400f891e)) (q (w 0x181c45c493b90f2 0x32ac4504989916e 0x111622288e2938f 0x22d445c8cad1159) (w 0x14844704a05916e 0x22ac290c89310f2 0x24ee49d88aa94f3 0x22ba37dc6fb11c1)))) (q (q (q (w 0xb6c6a84a05940a 0x271451a8a1095bf 0x23c4684892695eb 0xb8c1544b379252) (w 0x2d4628e8fbe8553 0x23823fdc7fb1081 0xe2c69f4b7ba042 0x23e25dcc90911f2)) (q (w 0x21bc452888b13de 0x90412e4bbb9212 0xc425edc69b0d22 0x176c5be44a7894e) (w 0x2c8e5918c0696fb 0x742614c18f10f1 0x3542624c259033a 0xa431d4c4b8992))) (q (q (w 0x137c0a34c898056 0x268c2e085bb1fc2 0x3441988ee1084e 0xcfa068c52f15d6) (w 0x5845bf8bf90056 0x125454e800d14f6 0x125c18680931f52 0xd4c57083131a56)) (q (w 0x3254ec0d70066 0x148c45f4c999e8a 0x29ec54283108a47 0x35c24b8f5319c6) (w 0x3445b68551092a 0xd40198671001e 0x32ae58f8f7a8aa3 0x98c74e4cad9082)))))))) (q (q (q (q (q (q (w 0x32de42787ef0e3e 0x57c1a090150dae 0xac006830d0622 0x125c7f08b7f07f2) (w 0x3da435d83150a0e 0x20dc64a8ca1195a 0x17dc2918d030aa2 0x2a7406b859f09d6)) (q (w 0x32621fcc00f01a2 0xb746e245519e26 0x2ec241bcfd11fea 0x32ac4274c998752) (w 0x32b665086d71957 0x66c41c85e50fb1 0x37742368bf905ae 0x3d145e180d50a06))) (q (q (w 0x1f6624b800d001e 0x275448c8eb111f5 0x180c302863d1073 0x1f6478983ff1bba) (w 0x125424b800d03ea 0x167c06885f71a06 0x32b23ecc4eb001e 0x19ec82b4cad8682)) (q (w 0x210c0c48b1f102e 0x87c7b482611082 0xbc0f4830b062a 0x20dc7dd845b08e2) (w 0x125c650850501aa 0xaca130c495076e 0x7bc0b08ae11c9e 0x13f413044718626)))) (q (q (q (w 0x32b424b84710a06 0x325424a8497001a 0xfe43ec854b1eba 0x167c06885f71a06) (w 0x20e2130c4eb001e 0x140c31e8ddd0c0a 0x125c24a8f451836 0x2a1428184a688e3)) (q (w 0x11c46c283670c06 0x125424b800d03ea 0x13ac2cf85f71a06 0x11c44ea8c9488e3) (w 0x13ac2fb8d0304c2 0xfe400780d10b3e 0xfe61de886a84c3 0x1542238c2631ce5))) (q (q (w 0x15dc24b849509fe 0xf42281c00f04c2 0x260c438454b9956 0x1f6655288f28aa3) (w 0x140c41bc54b1ef9 0x1c7a281c2610aa6 0x32dc636483984c6 0x384c5c049838a46)) (q (w 0x246447d893d154a 0x2c3c39083f8950b 0x148c636884f0f8e 0x340c54289830ebe) (w 0x8b4275859f0bee 0x9842a98503001e 0x355c2f286ac87f3 0xfe441b450389be))))) (q (q (q (q (w 0x1f62130c2610aa6 0x12dc0da43f98f8e 0x3c34f8261036b 0x12de25e88d084c3) (w 0x148e24b81ef1bdd 0x41740a381010619 0x108434845f78b82 0x16dc2dc8ffd16fe)) (q (w 0x27c33981370d5a 0x294c703849716da 0x1f6606b80350bb6 0x20de4588c991159) (w 0x14f23d2c7a515e5 0x225404283a90716 0x236c3d2826310ae 0x1e9641b853d91b2))) (q (q (w 0x246445f8551114d 0xc4418a87a51216 0x116c2da8ce301a6 0x35c349869b0c7a) (w 0x12541cc89b30682 0x29ec0b140d3801e 0x3ea424b8fe119c6 0x34c12d81c10376)) (q (w 0x381c35686af057a 0x3c13085db14a6 0x3c13087d9092a 0xaf429e88aa81a7) (w 0x285c22d86af0383 0x294c70380d317de 0x9843ec83410bb6 0x176c35640d3801e)))) (q (q (q (w 0x11f42da8b7e8733 0x1a6410e8fa88a7b 0xe6429e85c10d22 0x1f6409380d30ce6) (w 0x176c007803501ae 0x11b418540d384c2 0x96c5fd8217043b 0x11dc2fb85311f52)) (q (w 0x309406983670072 0x9842ed8a531c0e 0x34e13087f1001e 0xc2c0e680d5206d) (w 0xdc1238e850626 0x14f664881cd8066 0x10122a8c5230625 0x14f2202ca7f0ece))) (q (q (w 0x3c2ed8a53003a 0x148c185453d84b2 0x154406a853d08da 0x984069800f184a) (w 0x74422d81c08a7b 0xd046c28f230d32 0x294c00e8e070a7a 0x964019800f0bb6)) (q (w 0x37c20e0c26101a6 0x70417081d10332 0x294c00e80d304b2 0x34e00782610bb6) (w 0x1ab42d881cd0d31 0x70612c85db184a 0x1a640e6c5b10d59 0x96400e81c11b0a)))))) (q (q (q (q (w 0x34c2bb857b0072 0x3c70385db14a6 0x92c34c41c184c2 0xb8435a81d10b62) (w 0x15ec01c82590382 0x294c00e80d30aee 0x34e130800f0bb6 0x70601a8b6d0ce5)) (q (w 0x974108821b0615 0x3c26f86ac8a7b 0x236c75888d68af7 0x3f9430585b191b2) (w 0x11dc786863d0cbe 0x15ec5dd8a9d0072 0x9840078c2501a6 0x1e9417386ae8f4b))) (q (q (w 0x40522bdc0d30af6 0x17c431c8d450442 0x17c65ec86931bf6 0x35147d4807b13cd) (w 0x11dc5fd865f0bee 0x14f42f881c10072 0x20d40698c25092e 0x1ee00782610af6)) (q (w 0x85c7d4904d0c71 0x11f46fd83111d6e 0x1d2c33945f19e1a 0xd9c01a80d70be2) (w 0x30942bd897500f6 0x1ee0698261001e 0x1a5c0d084fb179d 0x27423b82bb0bee)))) (q (q (q (w 0x142c54e853d0072 0x15ee0078c25092e 0x50c2df8d2b1f51 0x17c600780d709be) (w 0x3ff434b842116fd 0x4dc35885b90b6e 0x2db42f882e7013e 0x40242bd849701ae)) (q (w 0x15ee0698261001e 0x40922dbca1717dd 0x26b40058039076e 0x137c2dd43b797d6) (w 0xedc18545b98bee 0x1a5c2db8d4508da 0xe22f8c00f2012 0x17c600785f108ee))) (q (w 0x97410d8211061d 0xc3e06980d70af6 0x34c187853d0be1 0xc3e0078261184a) (w 0x7042dc902d1f51 0x402403d830f0d12 0x187c00f04c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139654621634779),(2,224854557343762),(7,136904231837908),(10,732940295017623059001524903960),(19,224855228514332),(24,1711436583582261277),(33,1540282755445907475),(36,13134568215973757943826),(44,1139541013625012411),(46,272379452850029562698597236766),(48,93091900048575592447320089),(51,382843905034723349),(53,1144037462735388731),(54,959373384130699413),(55,128108004597946),(56,959373385405841557),(61,42208039760633669922674287668557734062),(70,954852741670437013),(71,1121518367704514746),(72,873798943896707223),(75,968375087236710547),(84,557135885031157393304030978073),(85,4169450608248497037385),(86,1896233702355804215),(89,1139543212916809948),(99,119860459299015),(100,27505866598602031528951835),(102,8265127751002246037624),(104,9335174021314206458043),(105,628948803669881981481577308329),(109,631425893449125686897201078458),(111,9335034398176925941915),(116,7017946483096804039786753329315858),(119,12987016787982039982109),(121,70124486759215669169111176),(123,549711876443371380334719647899),(138,210015244001311),(141,195724344918069),(142,1148538315328700590),(158,12986944728738600034329),(159,58492968678424516077076362351786295320),(160,1071986469458370733),(165,1148547112294113455),(169,7896107283539995852862),(171,1612417321674276977),(173,563003285439881257),(180,107598382784731776127565842),(184,9335174029560744943768),(185,2804202359321729925138),(189,779216205366214819),(194,12080996517),(197,1711554783766814749),(198,196821104582697),(200,196820165058595),(201,196819963797539),(210,860257355198873638),(211,69825297080375),(217,596725485023856968953214869529),(218,75263934292249815790600312),(222,6288126397753543026389018359554098),(224,76775608075588970309075103),(227,1720444883825336407),(229,196819963797551),(230,1121523865665396945),(237,1148557009912471767),(240,1612428869230059593),(243,1711466822836781115),(245,1720444884026253351),(248,1058459173606678686),(251,102766516906484831129141302),(253,136905372278937),(255,1342104578082299938),(256,1148547112294269115),(259,4575098806944158621737),(260,487343506080382692734945417187550313021458),(262,8892389109849510027439),(270,76171071248199321952534684),(276,1612388733431980139),(277,233653805088815),(278,139103993290939),(280,8892389117548641870029),(296,16913350765),(298,4132421980222996709406),(303,129758010237125),(304,76775977105061981405741256),(320,187473980727337),(322,4464382312605236477972),(324,4685981960860928294960),(325,1720444882751307807),(331,1148550408681480350),(336,1860183463383457815),(337,122608164495519),(339,1148539964596117678),(340,1121523864993964185),(343,846850726572124103159690338370),(348,7010591510958125162646),(355,210023768522846),(356,100065759666233),(372,74961259975859206752632996),(373,1711506409349611612),(377,186923084324941),(383,986392784348307631),(384,479136183784248833237107495046275626401817),(385,777464126407284140666438107162),(391,42208039728444810791297691740613804206),(401,1711436583582212125),(402,2804179850670448672796),(403,25994783138088236209160210),(409,136905372541081),(412,138551150198964),(413,14228742341),(423,628946082221575640529874427962),(432,139650796044470),(433,131957302050973),(434,9372008968161947238558),(439,71286544731607926836138617457999380547),(441,13624737989),(443,4169446097501372882966),(445,119860593524939),(447,210472778962622732014591377426),(449,255925836391027314059510324611895897661486430173757458),(451,1531292598487588937),(460,136905372663977),(461,72846488539942471228522672),(462,1008908583192756275),(465,963872586918969395),(467,1053911038456143945),(475,2687563784619374838086872673287194216485863580),(478,8523849841),(482,6652907677583645515864133500911624),(483,886399224230731477928766791703),(484,616558824954601489610138919048),(485,77077618196599085687324854),(487,1144037465621446831),(488,1720507014755377246),(490,1144052859925168224),(491,4169459615447751761993),(504,855787295844139173),(506,1765473183785664542),(508,15533212462334524244055),(514,7822230218752418791460),(520,3210053254638662336535),(521,25568927797),(524,4464494909192990515237),(529,210022425419870),(536,414377898519445529),(538,1657386792527847503),(539,210015244394575),(541,7932928714643200041113),(544,1139541563380416668),(545,210015244238895),(546,8855491120852114456661),(558,58488567355925535639224927048329166878),(560,101167216762901),(561,1855533629716209689),(562,106390158108042179646234701),(565,196821104910415),(566,1135037410910306460),(568,11363577188362450542617),(576,210569899245653),(577,196819762470959),(582,1745058),(588,119861130461347),(590,1135035763991994489),(595,103366643802266),(603,67405695045265850398654616),(606,14966522007),(613,23891517517),(625,7261382436133034192561482596843538),(628,83566709366837),(636,140203705950383),(637,15906611389),(640,140203907276975),(641,1121528263711719577),(645,136904298651801),(656,1053941280126525495),(657,120409074032811),(660,29017651170518961221894172),(668,123709890928812),(670,855786745417285800),(675,1135030266232520916),(677,8855491115354556457054),(680,986392784549568666),(686,1486237360290619461),(696,1860056472676393039),(698,29017724957496355705962526),(707,1080973869248602183),(709,136903694819497),(710,140202430914719),(713,70125556787483129102762137),(715,123159664648287),(720,508965586463055925),(725,25704185915),(728,963886881912504428),(729,1148537212796895384),(731,596758736461348605900116066491),(732,616562149832817974797865017502),(742,76774169053898736774381653),(752,38486598369321),(764,102766959763450588979527748),(785,91817341993016),(791,8560194581487600410695),(793,138554573168874),(794,1071985916682657962),(821,195720250826797),(822,28412966877251568434323481),(828,1121528812863299737),(846,3538994),(860,9187491979034266886325),(866,76473450488743443375235225),(885,213859441066002),(886,8560226109437932273733),(887,216058464321554),(888,2804125800877313556508),(889,218257487577106),(890,220457182003228),(891,224855362748446),(892,4612194985665668808784),(893,128651384045606),(894,50583239688228),(895,187475121897532),(896,136903627710633),(897,27984830499),(898,213307940339721),(900,3252489),(901,213310356422684),(902,216059135492124),(903,217708402933788),(904,220457316237342),(905,230913146331228),(906,139103993299125),(907,213860246470686),(908,2878034374362090684444),(909,217708537167902),(910,3473458),(911,3448882),(912,136904298635417),(913,3506226),(914,3514711),(916,27505239355246035083657239),(917,119861129764959),(918,824258248618221589),(919,23576045938027306682605586),(920,12101573072443511840841),(921,12654718649889257062408),(922,14351828114618972332050),(923,3219739),(924,1274554981986754578),(926,196819964059721),(927,136903493345433),(928,508965587604021298),(929,3219749),(930,131957436268703),(931,8892389109849510027427),(934,7822320306141618995252),(935,486435493899624503),(936,100064081723451),(938,3481897),(939,208915598811228),(940,3186987),(941,3219755),(943,1135039061855035478),(946,50583239688242),(948,3416373),(949,1715923141249425482),(951,1139539912032690332),(952,1148536116305420462),(953,1148536116305387694),(955,3449143),(957,1148538315328676014),(958,3547447),(959,3416379),(960,140203907571899),(961,1135028614817333420),(962,4575134837390646280220),(963,557140121178963530737165516952),(965,11476992165),(966,16107577515),(967,3383643),(968,3514715),(972,1139540462862434485),(974,17046675569),(976,3449161),(977,3481929),(979,3187019),(980,3219787),(983,196819964010575),(986,1860125197052854396),(988,229254349103177),(989,3449173),(991,2793522),(993,1544788004811014176),(995,3449175),(997,3416411),(998,99517682000020),(999,3219805),(1000,3136257270044453732370),(1002,563008782998249532),(1003,828761848514101396),(1005,136351656124469),(1006,70729171052472615656767642),(1007,139104395894965),(1011,3514721),(1012,11363757331797856657449),(1014,66527701671977),(1015,3449189),(1016,136905372377257),(1017,1761493),(1019,208915598319661),(1021,25569378342),(1022,136905372655817),(1024,13245014476742516326422),(1025,3383659),(1026,3416427),(1028,3137899),(1029,139103993241788),(1030,3187055),(1031,1144042962440544340),(1035,3481969),(1036,11437373172956055117849),(1037,27716444215),(1038,3416114),(1039,8043600154838470156311),(1040,1053965465691218016),(1041,65289853509026811628535944),(1042,1004420374849577106),(1043,103915929796773),(1046,207266331328604),(1047,1720444882952609847),(1052,28253282357),(1054,563016481123041336),(1055,1630365194763722826),(1059,544969643463688233),(1060,1787965339641208866),(1061,1878133001713328188),(1128,8080601750273908785302),(1155,1085497267535339696),(1165,1008926177526521949),(1168,115759333264106998286966869),(1170,1144037465285902431),(1181,1053942379638153310),(1184,1716011112648785982),(1186,102768066297849343069823029),(1187,100067638714425),(1188,846776796510625849),(1189,1761442),(1190,65288746528717261354745992),(1191,8120631346),(1192,14057319787661210853429),(1193,1148548761762652315),(1194,215509513912350),(1195,2877989338365145890834),(1196,2877989343313283760146),(1197,1008922878186094661),(1198,1067456478129332397),(1199,139104127639708),(1200,33852911673072115048103966),(1201,2761035),(1202,2941049),(1203,2809977),(1204,23892107372),(1205,3383607),(1206,9298240005717875466361),(1207,208915598368813),(1208,1459212463790161989),(1209,2804202360970796040210),(1210,136904768413877),(1211,196820165550118),(1212,7600900822769125843102),(1213,1071985916615409820),(1214,1139541013624758459),(1215,139103053766828),(1216,2547762),(1218,140202699612334),(1219,28413151353713248679927833),(1220,1080992565644075062),(1221,11437260579666835947561),(1222,93694961032856553415655449),(1223,3481957),(1224,7248314418),(1225,186926976696405),(1226,3481959),(1227,2941239),(1228,3210084785883971903511),(1229,139104395632813),(1230,3088741),(1231,140203907596495),(1232,140201558532283),(1233,16980222155),(1234,2066260538779377106952),(1235,50583239729202),(1236,855786745282977946),(1237,846777897162809417),(1238,130305752391836),(1239,16040845503),(1240,563010433741979690),(1242,1630365194897940522),(1243,1071985917487964323),(1244,131404995747998),(1245,1144030867007455301),(1246,76170997614364108692889770),(1247,195718774595620),(1248,3383655),(1249,12544632748019657965653),(1250,1121496924677259414),(1251,1080992565509857332),(1252,188022595969103),(1253,38387453335714659312222246),(1254,3137879),(1255,196835533316175),(1256,66527835914278),(1257,8120729636),(1258,16107167869),(1259,196819963994185),(1260,8121073734),(1261,3383679),(1262,4686017980310755983416),(1263,3984766966688788135977),(1264,1121523865061073065),(1265,3416405),(1266,17047617661),(1268,76169189234391357053116441),(1269,139100369035412),(1270,2924885),(1271,382846104058011673),(1272,3514709),(1273,235850948968468),(1274,1878132998223560763),(1275,72846562326918766200946864),(1276,27918278712),(1277,544986138151419924),(1278,3547445),(1279,544968543952085028),(1280,1720444883154198590),(1281,60478978596914),(1282,72544183262027124739326006),(1283,136903627808952),(1284,229256563753020),(1285,3416445),(1286,3121529),(1287,563016480049299512),(1288,1121500773102297238),(1289,1135035757078478904),(1290,1139515171880214682),(1292,227057674674255),(1293,195721459277860),(1294,76468026470371053212704793),(1295,210015244378174),(1296,1121515067961417897),(1297,25569468472),(1298,3449209),(1299,16913399935),(1300,136905372664009),(1301,139104396091548),(1302,3416421),(1303,572023680512278584),(1304,136903694672053),(1305,69827109462086),(1306,113262516822174),(1307,208924121595996),(1308,69827109437502),(1309,1071985918628937915),(1310,1148521271623344282),(1311,196821105123366),(1312,196821105123398),(1313,3121493),(1314,382846104058085417),(1315,1144036913717919911),(1316,860290344910356643),(1317,210015244501071),(1318,12765583798754507153434),(1319,8670956106328527184019),(1320,2877975834164675854366),(1322,3383639),(1323,210562785665094),(1324,572010484829069374),(1325,2924855),(1326,230905831325788),(1327,140203907703006),(1328,3137917),(1329,4686036005156035461182),(1330,1053964920901877919),(1331,136903694655641),(1332,66526628192324),(1333,14093884482798926389303),(1334,12986944727639021772832),(1335,8302007728900203421846),(1336,69827109306430),(1337,3407993),(1338,3121273),(1339,66526158290964),(1340,1053942380443795583),(1341,8670956114574864375954),(1342,563009333223678005),(1343,3383346),(1344,15704399983),(1345,563009333223718962),(1347,121510263562434),(1348,13577366650333239713865),(1349,1067481769648562348),(1350,1139530566318252226),(1351,139104395894972),(1352,32342123319906909152313362),(1353,104576031423286146071224363),(1354,109958411288661),(1355,59379802611785),(1356,68727597793372),(1357,196271215050844),(1358,623997043734123908363271463071),(1359,563008783468109897),(1360,207264116547604),(1361,101167217778845),(1362,188022797295689),(1363,7379206595622522855511),(1364,8121057348),(1365,195720318197833),(1366,1531274456545533977),(1367,7822257256847622438975),(1368,1135028614817333413),(1369,23892697124),(1370,23892697253),(1371,1144036913717919918),(1372,1531270607113986073),(1373,131949784932444),(1374,1540278906014588953),(1375,195720653922372),(1376,112712626946228),(1377,208915598762044),(1378,900819985864548403),(1379,195720318197837),(1380,195720251088973),(1381,196817279442985),(1382,1139531664554631277),(1383,1058448727910678691),(1384,8892344075504718618825),(1385,195728774242340),(1386,13577312604388260913200),(1387,13577871053491706536009),(1388,1121499673590669476),(1389,1148521271623344298),(1390,68726657941564),(1391,1121515067961434281),(1392,75262642876032423065501846),(1393,14093884491596361900119),(1394,196821105074246),(1395,7248166948),(1396,59379332751380),(1397,139103322202300),(1398,8121057316),(1399,8707921670214073671853),(1400,8523538511),(1402,9187406390848056967318),(1403,17114579055),(1404,8560226109437798056007),(1405,1121528811856789657),(1406,1720444884228071518),(1407,1080962877890748475),(1408,106389641527147773230243913),(1409,186923151433801),(1410,1053942379638038587),(1411,11364045560524539576356),(1412,572023679639838805),(1413,227055460081686),(1414,314464578630037007611051024409),(1415,1540282755446136857),(1416,66526762426441),(1417,195717633581097),(1418,3468402264857574424644),(1419,423388948346871881),(1420,423386197688508441),(1421,544986138151395353),(1422,59379332751410),(1423,3449191),(1424,3137895),(1425,1400721750908461150),(1426,139103322218668),(1427,60476830924841),(1428,12987016787982040137801),(1429,196819963797545),(1430,93090424309049696622772249),(1431,1121523864994128056),(1432,1121515067961319577),(1433,7969853728537095381128),(1434,194069977014345),(1435,107603253436822848663191637),(1436,210015244656734),(1437,139104395993269),(1438,136903627546777),(1439,195720317935657),(1440,196820165550150),(1441,9187446923243293974664),(1442,37782510954696409239478325),(1443,4612122919274463854624),(1444,69827109462110),(1445,563016481123303480),(1446,7010587002960048496790),(1447,4686036005154961473596),(1448,1711496509650640981),(1449,2892119),(1450,9298230999066229555356),(1451,1540314091997552710),(1452,1711436585461702748),(1453,4685896365526550503446),(1454,8301940156211544694937),(1455,140203907621071),(1456,2877899259225504448536),(1457,737366),(1458,60479448473670),(1459,60479448473673),(1460,188022327418902),(1461,14094370921041806483550),(1463,572019280922140745),(1464,572019281391968329),(1465,1603343596931948585),(1466,7158165462447820128407),(1467,195720653479981),(1468,115464517409318824833572937),(1469,1053912140182437980),(1470,1121528812796190873),(1471,70730462473201304254800026),(1472,1603350194404630601),(1473,1657393389933281360),(1474,13577312605488510771273),(1475,1891580569482674205),(1476,188574767890526),(1477,563012082002993225),(1478,1711471770639106140),(1479,195720653414436),(1480,4169401060405587648585),(1481,11363464597822077575204),(1482,51682885550130),(1483,1139543212782231701),(1484,118789506000003337109807148),(1485,495455338477723716),(1486,139103053717676),(1487,495443792665993269),(1488,16107167855),(1489,102266795630643),(1490,9408897943914652590254),(1491,186930399248469),(1492,1076469725167837367),(1493,140202699579566),(1494,9408924972659376513193),(1495,13422469189),(1496,69826370912318),(1497,140203907539151),(1498,140203907309743),(1499,131949516382244),(1500,623985860247788617478741917754),(1501,76170148956027783652507772),(1502,7969898772228406386757),(1503,1630397080936497259),(1504,107603031832668792911732809),(1505,1058450378654703779),(1506,963877533245440151),(1507,210015244607582),(1508,210564866211900),(1509,1711436585126076507),(1510,136902687924377),(1511,855787295844130979),(1512,60154788164160925385088920266708992066),(1513,1612350796186968137),(1514,1053958868621434964),(1515,1062978717293699247),(1516,1085498367650930864),(1517,8892393620597372190888),(1518,1711436585461702716),(1519,1540300897656692806),(1520,1148549310444986551),(1521,1711436584387518493),(1522,140202833797310),(1523,17114316895),(1524,140202833830078),(1525,1067481766225600674),(1526,1139539911093215405),(1527,132507057873052),(1528,77077323008161508748607640),(1529,1148549311518851255),(1530,1148548761762848943),(1531,72846340934452039373889689),(1532,1121500773102297254),(1534,1085495068512084144),(1535,113812272791734),(1536,1135019818724262044),(1537,1720475121737252923),(1538,27717484724),(1539,1720477324451766366),(1540,122609909424322),(1541,1058468521871622306),(1542,1085498367852232860),(1543,8892402629444485013660),(1544,131403384914083),(1545,63478344985927296229721284363619360796),(1546,1053942376752324662),(1547,819747501359702073),(1548,1860118599579861051),(1549,1071985916682657955),(1550,8560293671679284551816),(1551,11437260581316170539046),(1552,1080992565644558395),(1553,98967321780281),(1554,139104395993275),(1555,139103993036956),(1556,11274739751),(1557,25300525109),(1558,8120655925),(1559,1794132),(1560,8265123247402617921620),(1561,8043744285420178628660),(1562,11437553315291949621270),(1563,186923151433805),(1564,186923486978125),(1565,27984879669),(1566,72543445284161289404153915),(1567,12765583799854018551837),(1568,2804103275731411501080),(1569,136902688039065),(1570,1022571721894742166133594087483),(1571,3137586),(1572,72846340749794557503545480),(1573,1121514518205628585),(1574,136904768413849),(1575,1270046982970499095),(1576,8458611584122584558576110655471643),(1577,136902688022697),(1578,567647814427719473427233439740743408386066),(1579,136903694671896),(1580,8302034753246343717017),(1581,1080956277935153192),(1582,25703178295),(1583,11363739317399145783337),(1584,106389051217826611212771349),(1585,38386272807148185243189276),(1586,195721458720809),(1587,12544222869319833788441),(1588,4169401061505434837065),(1589,8265136760400524181693),(1590,210022828073054),(1591,195721459048525),(1592,51682885525554),(1593,968378385838825625),(1594,1878102211830980715),(1595,136904768676053),(1596,1053965466630742112),(1597,1720444882952609823),(1598,119855291048031),(1599,139102516641898),(1600,1531277205727518793),(1601,871582328814331690534245572632),(1602,1067457028019355804),(1603,1769967986112372780),(1604,138554573168797),(1605,136343267483689),(1606,1657386792662081613),(1607,12101424440460393652249),(1609,6198790603742216781847),(1611,6896259451301740873991538648252436),(1613,8080592741425252499626),(1614,1121520015763759285),(1615,136903627563161),(1616,131957099847791),(1617,9187325324954648723604),(1618,1603340846676647972),(1619,1540300898059345942),(1620,66526762426390),(1623,1765480878152605755),(1624,563003285439995957),(1625,107606942218111462039527452),(1626,819706815066890265),(1628,616564567167862796102271443080),(1629,1531274456545533971),(1630,1531274456545533981),(1632,140203504943287),(1633,116558635663509),(1634,1540282755445858323),(1635,196271215050812),(1636,136903493353625),(1637,1744982),(1638,119855156830301),(1639,139653010858079),(1640,1139539913106489500),(1641,1744986),(1644,1585320401457225760),(1645,63477776521376308217160503456598032408),(1646,99136086609449551277662233),(1647,1531277205324603421),(1650,67707815720608279433494664),(1651,72543851211628798138712224),(1652,1540282755446284355),(1653,17047716080),(1654,145690391314460),(1655,1053952272356835413),(1657,846777897163530409),(1658,115153763410032676890648601),(1659,1711436585461309485),(1660,13422485575),(1661,139654084812959),(1662,27716444213),(1663,1761370),(1664,1080973870121099349),(1666,1720444884228071486),(1667,139103322153148),(1668,1603343596932210761),(1669,1067465274222354596),(1670,1720444884227678255),(1671,1697919189308506192),(1672,508965585322131497),(1674,123710025162926),(1675,14020507397294648033377),(1676,231453506592841),(1677,119855291031639),(1678,139103993340092),(1679,210015244476495),(1680,12080078899),(1681,139104395944117),(1682,8302025743848535457944),(1683,136902688039081),(1684,8744810636617775857818),(1685,104466155413658),(1686,995398884292640925),(1688,28253716548),(1689,8892344074404938457248),(1692,1139527816935088315),(1693,139101912670389),(1694,3210053249690054672402),(1695,76169042061304768508756026),(1696,23018913830),(1698,138554371817629),(1699,959370087072440473),(1701,123160268906652),(1702,3136257265096450080786),(1703,12544200348022088310821),(1705,67707815720607179921850504),(1706,139102919237744),(1707,136903694557337),(1708,136903627448473),(1709,68727597793340),(1711,940872212810556547104778911772),(1713,1540278906215915545),(1715,1540282755446136863),(1717,68727597662268),(1719,1711436585125978189),(1720,51682885574706),(1721,104466222637083),(1722,27985420365),(1723,115463853326510728799469599),(1724,75264524651094624347521176),(1725,12618009845614806229017),(1728,1540300897388191817),(1730,1144045709810909342),(1731,1062978715951358114),(1732,196819964125263),(1733,1058450378587496602),(1734,1531292598890307604),(1735,1711436583985127484),(1737,1139513522209980564),(1738,140203706294479),(1739,103914654646424),(1740,27984846867),(1741,208922041360492),(1743,828762948025729174),(1744,1148548761762881719),(1745,1085497268340744399),(1746,1531292599292960836),(1747,1540284404982276118),(1748,1720444882751512638),(1749,140203705983159),(1750,1540300897656692758),(1752,210015244607550),(1753,72846599242925462586622112),(1755,66526158290973),(1756,1711436583984922653),(1757,140203706294491),(1758,104465886920727),(1759,1540284404982276166),(1760,1540284404982276169),(1761,14093884491596361850967),(1762,117658147291287),(1763,136905372737737),(1764,8154442768665032343698),(1765,139104060448981),(1767,991282),(1768,1720444884026613847),(1769,130305551278274),(1770,995399983804268701),(1771,1540282755446251587),(1775,72544183216984530052956212),(1777,423386198426705973),(1781,139104395952315),(1783,14698168466),(1784,1794210),(1785,70125372288515545213763736),(1787,136901614280841),(1788,227055460081734),(1789,112162871140533),(1790,918837140670292132),(1791,1062978718233223331),(1792,1630365194897940554),(1793,1139515171880214698),(1795,136905372393641),(1796,23576045938032805247467550),(1797,70125667494973017951903880),(1799,534854781291855223646099546248),(1800,572007186294095922),(1803,227055460081737),(1804,594281949282526205864425005108),(1805,122602929184841),(1806,1711436585126027349),(1807,68727060791364),(1808,14020088508102268903509),(1809,195721459228708),(1810,986391685037899923),(1811,508967238213615684),(1812,1049443179064270998),(1813,12986944728738600050713),(1814,7822248249101095469207),(1815,66528037658660),(1816,486435493899575321),(1817,1540300897387798553),(1818,855786744746107034),(1819,1121500773102297111),(1820,1121523865061089433),(1822,14094852773211955453983),(1823,1540300897656692809),(1824,139104396075228),(1827,1747458785142210588),(1828,94569275646117),(1829,101167216959525),(1832,6641602579141110317219),(1834,210030746918959),(1835,2809906),(1836,195720317820963),(1838,7822248249101296885912),(1839,954862087989067925),(1840,855785096552456355),(1842,959370086870974617),(1843,103912238424172),(1844,1071986469458370723),(1845,1139540462862295221),(1848,959366237774971033),(1850,64079857665652720261169304),(1851,968374537346662553),(1852,1148520721666203814),(1853,12987079853770187432016),(1854,27984879671),(1855,1540284404713775174),(1856,8560262141533687939208),(1857,508965588073898057),(1858,131405465313438),(1859,140201558532279),(1860,70124745022643199228035208),(1861,1080995317913600191),(1863,140203504623791),(1864,140203504943311),(1865,140203504885967),(1867,855784546662473897),(1868,62129588191282),(1869,131956429430987),(1871,16107151469),(1872,208923316428892),(1873,860289795624386711),(1875,68726725247026),(1876,563012082338537522),(1878,102266796671027),(1879,563009333223710775),(1880,495455338477822025),(1881,572017632124321842),(1882,97318457401512),(1884,594279229125681134248801173704),(1888,66524413362231),(1889,8120655927),(1891,227053849206825),(1892,9408767323580996501654),(1894,1067456477927940244),(1896,7859141737248313286809),(1898,4021732515179359797276),(1899,15704498285),(1900,132507192090782),(1902,1139532216055341243),(1904,139101912670395),(1905,1139510223138218132),(1908,139104395952309),(1911,1139532216055341237),(1913,136905372639433),(1914,1121513418693992617),(1915,136901614297225),(1916,1121528260758667417),(1917,1139532216390869165),(1918,959378882359926933),(1919,4464548965035050205204),(1920,1148550408882839710),(1921,1148519072331587750),(1922,1878069771338784859),(1923,524942193923181557990164701330),(1925,22971509232241996432949276),(1926,8892402627796626948264),(1928,1085497266528575663),(1929,113262516986039),(1930,1148531167496429742),(1931,855784546259771542),(1932,140203907334319),(1933,1148548760689107102),(1935,70125519893996081396629640),(1936,196819762405417),(1938,102815747006615),(1942,100066833408057),(1943,15533212451343568969796),(1944,9408830389920309264538),(1946,1711491017931202668),(1948,534854176828936405283429826696),(1953,108207494895616090706944052),(1954,1058450378587398298),(1955,12618536826700967952438),(1957,71938096854073946102120617),(1960,129758144225455),(1961,990912328102305951),(1963,12214296627),(1964,206720401080441),(1965,206724830511256),(1966,138554573144173),(1968,4868357725500140129405898028990548),(1969,5111761502069134484106004545896542),(1970,138552223965370),(1973,136351657132089),(1974,1612350796186705961),(1975,986394983572717723),(1976,846776247090618516),(1977,1135035757481656431),(1978,1720444883825311806),(1980,210022425419838),(1981,1612420623699198152),(1983,1540314641753366583),(1985,76775977100566077822804142),(1986,918837140468826260),(1996,824258248618221716),(1998,140202632274095),(1999,108208159095515028542521468),(2000,108207716346624665693093940),(2001,121508182917277),(2002,508965585456373801),(2004,123709890977964),(2006,122609372487854),(2007,113262516879511),(2009,14227677253),(2011,227064855650366),(2012,8707723493685574607012),(2014,12987408609945915736156),(2015,208922913775708),(2017,954862088324022309),(2019,7600900832114974679198),(2020,4685981960310501318729),(2021,819747494782476325),(2023,195728774242372),(2025,8228211731660604350630),(2026,230913146347614),(2028,106663500767381),(2030,1148549312391266462),(2031,7600900824418393284766),(2032,8302025745497400500383),(2036,12618536833299245678676),(2037,855784546259722390),(2038,12618473766404674478134),(2039,108206240363879092699193395),(2041,103372012915026166255845463),(2042,62266837902638546922160274),(2044,846777347407683748),(2047,945894393560710356611623010332),(2049,106663500800151),(2052,123710025195694),(2053,1878063174403317802),(2054,102266662002749),(2055,1711470125062791260),(2057,67103352950438944728170646),(2058,75263454537274165730443410),(2059,75263712899781438152671388),(2060,524942193923181557990433161362),(2065,1873629402086686920),(2067,954863187835650087),(2068,616558220159672806966648078482),(2069,8265096218101628436561),(2070,995415926924337325),(2071,13208832627163129561174),(2072,139650191056955),(2074,72543851211628797735723159),(2077,8633923006041897058458),(2078,572015982857084998),(2079,1711436584051974189),(2081,1135024767264325703),(2082,140203907571919),(2083,8265096218102433816648),(2088,14093884489945751994399),(2089,1720477324451766382),(2092,1603350194001715241),(2094,10805797016),(2098,116556621946973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51c18884fd0b81 0x35141db846d09fb 0x309454e850b0b6e 0x84427e43b788ee) (w 0x1a5c12e821b0052 0x2a7401c8477076e 0xede0078c250a16 0x3f845bf8a7b0bf9)) (q (w 0x3de227ec0d7092e 0x23641c58f2f109e 0x13f47d4814111ae 0xd9c1a0847d0d1a) (w 0xedc5dc88e9061e 0x3c612900900f6 0x50617780d304c2 0x5042e184df02a5))) (q (q (w 0x40241db8367024e 0xd04007826101a6 0x17344854141861e 0x89418a8b4f076f) (w 0xadc6cf815d02c2 0x51c04e85c30d56 0x141c2988fa9092e 0x2eec01c84510f0e)) (q (w 0xc3c1a0850b153a 0x1a0c34586890c7a 0x34c804807b0282 0x15ee0078261184a) (w 0x19cc2e08aef1f51 0x15ec1b38035024e 0xc3c0a086890d06 0x3c130900900f6)))) (q (q (q (w 0xc3e35c800e8283 0xcac7d489ad1fc1 0xc3469583130d2e 0x40622bdc0d70a7a) (w 0x1aac24b902902fe 0x14b42988fa909be 0x15ec09385c10b86 0x173611090288af7)) (q (w 0x1a5c29685311f52 0xd9c24b853d0b72 0x1e2c80b453d8af6 0x35c27e83110a62) (w 0x11dc34680391bf6 0x402403d853d08fa 0x9840698141061e 0x293c7d444fd801e))) (q (q (w 0x12542e08dfb001a 0x19cc09387470462 0x70634480350382 0x14c46fd83f12051) (w 0xd9c24b85b90a5a 0xc3c27e86890382 0x3c804807b0282 0x11b203dc0d304c2)) (q (w 0xc2c189869301aa 0x27415d8243047a 0x30942858351092e 0x3ea42dc41418066) (w 0xcc34c823f04ae 0x8c660d8dee8383 0x93c2368bcf0345 0x35401782570d26))))) (q (q (q (q (w 0x50461285230aa2 0x70600781c108fa 0x18a4006818712f1 0x125c0198037092a) (w 0x92434988ab0a42 0x50447481c1047e 0x1ec0698261001e 0x1a5c27d830a8283)) (q (w 0x16e47d481e504ae 0x1fbc5e041c18066 0x142c04e88d083cb 0x125c03d8033006e) (w 0x3fbc60a423d801e 0x2f3c18a8a7f0d7a 0x2704291824f0346 0x2f0442087eb11b6))) (q (q (w 0x2ee446b88d903ca 0x7043478231047a 0x3c61282ef092e 0x50403d80d304c2) (w 0x3c442db8a788347 0x1482118c35111d2 0x8c434688ab0bfa 0x68c1a8824511d2)) (q (w 0x34c130800f0282 0x3714189414180f6 0x8c628582bb0347 0x17f45f780d50625) (w 0x142c25b423d83e6 0x213a124c033006e 0x235c46c842303ca 0x8f41248bb911d2)))) (q (q (q (w 0x9840078c2505de 0x5042a9807b01a6 0x9265e486d883cb 0x1f1c46b8aa511b5) (w 0xd0447486d9109e 0x5060a0855303ca 0x236446d8ed71d61 0x92c1188bb911ae)) (q (w 0x18f43308247049a 0x3c61282ef0282 0x50603d80d304c2 0x35406c878b2029) (w 0x2d9a06cc30d0616 0x245c4a188f91ee6 0x2b741fc884e83cb 0x23641c588db0846))) (q (q (w 0x1f5449b423191ae 0x794118890b11f6 0x7042a9823d03cb 0x36418a8dfb08fa) (w 0xa42e640d9801e 0x1a4c6fd8c9b1c4a 0x108428241c197b2 0x8c66fd830709f6)) (q (w 0x16ec2e084df20b9 0x129c80a82211f52 0x8c612282311c4a 0x23641c58d311fa9) (w 0x8c42a988e911ae 0x83478886051a8a 0x1ec0a080d301b2 0x8c6130800f184a)))))) (q (q (q (q (q (w 0x23644df8fb70fd5 0x3ee40b288e911ae 0x11f43468dfb1936 0x9140e0820d0462) (w 0x309406c8341047e 0x984069814100f6 0x154c0f240d3801e 0x37ec23e852d0b72)) (q (w 0x91c126830b062a 0xcc0a080d30cc2 0x9840078c2500f6 0x34e1318a0280f7) (w 0x3c34f807b0369 0x236c7bf88aa80f7 0x50623985bc81b3 0x16f20e0d00901a1))) (q (q (w 0x6845e7833f205a 0x2b8415d80d520ba 0x15dc2398497013a 0x142c0e08a9d0072) (w 0xbfa0f2c4db15be 0x11e4692420d85ba 0x1b2c1988ee10463 0x234211ec4db0a5e)) (q (w 0x272127c033006e 0xcc106824f092e 0x796007807b03ca 0xd3a106c4db1661) (w 0x23a2127c8e713aa 0x8b45e685531276 0x794007807b01a2 0x8b4106824e845b)))) (q (q (q (w 0x794177807b001e 0x8b63e380d883cb 0x8f46754257909e 0x986007807b047b) (w 0x142c00741e583ca 0x8f6007807b047a 0xcbc0c38a491be1 0x93c29786cb0382)) (q (w 0x79411e8261041a 0x706177807b001e 0x33ac297832d0d95 0x170a0e0c00f0382) (w 0x28a40e041e5824e 0x6d4007807b09b6 0x1ee247800f0d3e 0x16c20dac3a91bc5))) (q (q (w 0x18f44d086671eba 0x2fa424785790dc2 0x1ec2bc808f01a2 0x15e40478781001e) (w 0xf720e0c00f00f6 0x14c412f8147016a 0x199c2dd85c30c66 0x1ac42ec89a108e6)) (q (w 0x3440e084db0d5a 0x2fa41ac86e11372 0x1ec0078579011e 0x23e22288d880f7) (w 0x22ac42e855f0cd9 0x236c46f88e91126 0x27bc43840d191b2 0x242c47d88a7111a))))) (q (q (q (q (w 0x83665288f28383 0x8f6470860711c5 0x9220f4c1e90621 0x92647488e70b2e) (w 0x832127c02b1801 0x2514485420d9c46 0x221c4f788f484bf 0x986450890510d6)) (q (w 0x229c45f881910e1 0x1f7418942ff9232 0xd3e5a888de861f 0x12121f8c78b0621) (w 0x2a8c0a443f9884a 0x8b61168840890b 0x2b2a25bcf070fad 0x63c16280851002))) (q (q (w 0x2a9c46d44fd8752 0x13542c5452191be 0x238c29088e08a47 0x21e427e88aa8a43) (w 0x14c642e88db11ae 0x355a08ecf150239 0x199c4d0453d89b2 0x165e26a8a208af7)) (q (w 0x2ffc1af8a351d11 0x16e63f78a1a8b6f 0x24fa2e6c1751145 0x1a822f8c9330c16) (w 0x24e22fbc6071a1e 0x2454499892b0156 0x34e436540ab91ee 0x24e430380aa8c73)))) (q (q (q (w 0x26547bd40ab9266 0x1a2e35086739062 0xd8c64240ab8156 0x19ce33986a48d1b) (w 0x96c0e982210d29 0x96c0c081d28d1f 0x96e3a2895283a7 0x243a34cc2d50569)) (q (w 0x178c6f9469f8e7a 0x234c67e88a48d73 0x105420785a28e8f 0x157621c855c882b) (w 0x3b323a5c35b1e2d 0x1854473478189f6 0x1e9662d888a8f0f 0x3d2a3eac0191c15))) (q (q (w 0x64624425984b2 0xd6c7f547d985b2 0x20061ac86e88fbb 0x240241ac1f915b5) (w 0x2a944874837966e 0x1624055488791e2 0x13fe27f85508157 0x15462f7855d0b8d)) (q (w 0x1576365868d0d8d 0x13fa2f7d02b1209 0x12c446d44ff86ae 0x17dc4b184688d1b) (w 0x2b2441089cf17a2 0x15422fbcabf070a 0x1e9c64b81df0c86 0x1f4438580870eb2))))))) (q (q (q (q (q (q (w 0x12cc03385f719be 0x265440289e30962 0xbbc4148a551062 0x181c564866b157e) (w 0x5bc350882b145a 0x154646c88db1c5e 0x1c6404387030dd5 0xeb461c83ab0e16)) (q (w 0x337c25884b316ee 0x154448189271222 0x295441589e3145a 0x238c44986a11052) (w 0x65c4bb4551844e 0x321c3e887490112 0x12cc6a788df19be 0x19ac46d816f14aa))) (q (q (w 0x20a47178abf16e6 0x265441589e3145a 0x238446c86a11062 0x306446741979126) (w 0x1a844148551032e 0x12242a984eb044e 0x23942c480ab0776 0x22a44e783c68157)) (q (w 0x1eb4157883e832f 0x20741398271000a 0xf820cbc805032e 0xb542f184e70036) (w 0x65c1ad82b50e96 0x2afc1be838509fe 0x28b42758ac90c0e 0x20ac3458831132a)))) (q (q (q (w 0x12cc03f84b1073e 0x29542a980ab11b2 0x12242c486a11052 0xb54041886a832f) (w 0x9c41ad82b51a7a 0x233c40e89f504e6 0x20ac113819709fe 0x2ac259807f0962)) (q (w 0x1a844148a550aa6 0x18640b68aec8157 0x22c04484e31a7a 0x2ac470416d8756) (w 0x332055c58911b6 0x2ac244858909fe 0x65e244807a8157 0x295434640ab8156))) (q (q (w 0x2ed405542af9052 0x227467e88ca878f 0x348c602882887c3 0x251c35280ab078e) (w 0x2ac3328d2309f2 0x162424483c7019a 0xf8428e900e89cf 0x20ac4148a0b0e8e)) (q (w 0x1a9427c894687c3 0x2ac33288d907c2 0x139c2c483c7019a 0xb5443740ab8912) (w 0xd6c69e82b50106 0x89c46987b504e2 0x2d821f0c04500fe 0x128427cc111014a))))) (q (q (q (q (w 0xf8428e85a5170e 0x278c113881d11be 0x29543f384b3075a 0x20a44198a25055e) (w 0x2ac46c86a11056 0xf1c066855309ce 0x162446d85890912 0xabe4fa88ce8157)) (q (w 0x125c24a819f0019 0x67e1ad85891fa6 0x20a4460881b1155 0x162406683c78d42) (w 0xf8624480ab0296 0x1256055814b1181 0x308a24bc03b1bdd 0x5215cc2bd0572))) (q (q (w 0x1c341c1870702ce 0x21745a6887918be 0x89c088808319b2 0x1f9c41887550ed2) (w 0x12c41d68aa51066 0x1fc41589e319be 0x1a844148a550966 0x2cb40b58c86802b)) (q (w 0x25543978d3d1636 0x1f7415c8497002a 0x12cc1d6826500fe 0x237c46d88930962) (w 0xa641ad819f092a 0x20a43b48a5507c2 0x89c2a986a11056 0x52c2c48489019a)))) (q (q (q (w 0x22aa00acc2f0156 0x5b425940ab9cfa 0x12c44188995139e 0x59e350882914aa) (w 0x168c2d2843309f1 0x2e1c25084b10966 0x28944f18a550fce 0x147441588291066)) (q (w 0x5600a898482d7 0x30e40b686490ba5 0x20c44ca882b13c6 0xeac04589590d42) (w 0x16940758089075a 0x1f9c25084b30962 0x20a441989e314aa 0x3c7a045c6a11056))) (q (q (w 0x1994370416d9d36 0xae61c2836e833f 0x17da1b7c0190b6d 0x201451689271a12) (w 0x295441889951056 0x5e21c1c6a11052 0x1bc43b18cdf0e86 0x19f40d5820504a6)) (q (w 0x38bc3038ac902a2 0x205c41589e3145a 0x25dc0a8c6a11062 0x20c44ca81798c7e) (w 0xe0c47083e18d42 0x13ac0a588e511c6 0x540cf8c2f044e 0x89c0bc88de8297)))))) (q (q (q (q (q (w 0x3343508831132a 0x5e647084ad0912 0x22e0b3851f0115 0x2242ea82b912b1) (w 0xb220b3c561095e 0x59c15282bd06de 0x22c2b086f70f5a 0x1ba41a0884710f2)) (q (w 0x30e413589cf11ae 0x230446f88ab0e62 0x5e42f4866917ea 0x1bc113803309d6) (w 0x20c44ca87a31066 0x295441589e312d6 0x33400a86a11052 0x12242568c2f0296))) (q (q (w 0x22e00a819f11c6 0x24a2066c5611acd 0x19ac5cc414b8706 0x22c46d41679592) (w 0x342446b408b891e 0x1a844158a2d02f3 0x122403d808a854b 0xae6131894e8117)) (q (w 0x28b41b7c17911c1 0x10ce1c58a768707 0x1a6224acec31181 0x52c48044978126) (w 0x25dc0ca81508297 0x20c44ca88ab0c7e 0x13ac46c86a10296 0x54646d86750912)))) (q (q (q (w 0x23820cac3ad1cfd 0x267c01c415182a2 0x59c44944af8b1a 0x120c4718d2312aa) (w 0x278c4188995145a 0x29540ca80cd1056 0x30bc46f86a51052 0x35544a3416782a2)) (q (w 0x59e0a88167032b 0x540b384af1171 0x253a0b3c1510116 0xabc69184839d5a) (w 0x59c0ca86a51056 0x239447088db02a2 0x59e10981f882a3 0x122433a84eb0295))) (q (q (w 0xf84303822a8297 0x236447086a11062 0x52e46d84890296 0x656372899f1e29) (w 0x22c00a814b11c6 0x239424e88e502a2 0x54616182b88297 0x200401c83ff1475)) (q (w 0x2e92109c0150116 0x52c04582130cce 0x72e32481ca8427 0x1b92109c213078d) (w 0x5404582131e2a 0x23940a580151d22 0x1c9425a4015891e 0x236c4c0898c8117))))) (q (q (q (q (w 0x84e7d190148297 0x56244807b0029 0xabe40e826b1181 0xb0e351884b1055) (w 0x542bc83570dc9 0xdc5f98bf487c3 0xf861f083c687ff 0x239224ecf9d17c9)) (q (w 0x542bc83ff07c2 0x3d4c4d18b7e87c3 0x15e4372852f025a 0xc1c57543ff802a) (w 0x14bc6dd84511e62 0x268400a85790dca 0xc1e00a85790dca 0xc1c06d8b5f0071))) (q (q (w 0xffc1f080150af2 0x186c6b740db91ce 0x21e4168885c860f 0x12be1aa86e487ff) (w 0x98c07a82030649 0x2d645ee83070bda 0x20ac5058805103a 0x2364455863f0d42)) (q (w 0x12bc17784890c12 0x1dea101c0150af2 0x411447144e787c2 0x238406d820309ce) (w 0xf8408e83c70407 0x3cc407b85c087c3 0x114401a80150af2 0x1b84822896d0896)))) (q (q (q (w 0x15e41f080db0d6e 0x36e4728203002a 0x47207bc66917e9 0x36c10083c71d1e) (w 0x36c00a85791d22 0x9ac0a5401591ca 0x5206dc8ab10ba 0x19047004015832e)) (q (w 0x1e4110802e823b 0x34ea100c2911bfa 0x1b2436382038a7e 0x136476880c087c3) (w 0x170a273c07905c6 0x171227cc44b08ae 0x18ba27fc6c7084e 0x127c6df85a306fa))) (q (q (w 0x20cc4f18a550fce 0x28228fc82b1052 0x1d7c48c40a18012 0x246c28489228aa3) (w 0x147e2aa851e8ac3 0x12822bcc46f07bd 0x5400145618ac2 0x152621685488007)) (q (w 0x16262ca80150b35 0xe4401c83b10af1 0xec609985888723 0x127a230c4610945) (w 0x2ccc24245798a12 0x6e40e282b30182 0x1dc26c8e710d66 0xcbc59240c185ba)))))))) (q (q (q (q (q (q (q (w 0x7a0e2c6c90d8e 0x142448443cd879a 0x163648d8923125a 0x16564948b39125d) (w 0x396410281ab1e15 0x4f20d5c5c90cfa 0x1344356413d8a1e 0x166e04a8f388a1f)) (q (w 0x16de365862d1649 0x31da2fbc6171c8d 0x33cc01746178bb6 0x18be63e88de8c37) (w 0x1afc20680e71da9 0x14ec31c46438d76 0x19ae2ed89e08c73 0x307a345c4c70d59))) (q (q (w 0x144c46c468da062 0x2f6a374c8e70d33 0xe2c47c470788fa 0x1d0e6c684a30e63) (w 0x23023a3c81f1219 0xd041858749a062 0xc2c0968d848e97 0x52c42e475f8622)) (q (w 0x1d8e30286bc8297 0x23b23bdc0db1181 0x1ab23a7c8b10e9e 0x3f41f847b589ca) (w 0xcb43648a2b1f46 0x256c24f43f19bd6 0x163240dc9011003 0x207e28380151dd2)))) (q (q (q (w 0x239a3d0c7a1191d 0x12c25b4821999a 0x28440ae804b8fae 0x187c76a484797f2) (w 0x1aec35f8c131097 0x306c246486f970e 0x1536014854c9147 0x155445f80151165)) (q (w 0x10440e48cf8abe 0x1a413e881c8083 0x105c37a87270082 0x1aec24f820f01e2) (w 0x10650589e31b1e 0x388a034c01511b9 0x17aa13ec6a7133a 0x51a328c3ed0ca2))) (q (q (w 0x16ec2e187278206 0x248c2c68b8a91a3 0x49c242492391fe 0x24ae1718b4318e6) (w 0x72249bc3630a91 0x208a0c2c1850f1a 0x88c36341c988f2 0x2dc2111cd070a76)) (q (w 0x15a45c4478d8ad2 0x25f42db48239b5a 0x24e62a98b648b6f 0x24ee23f85dd07c5) (w 0x3a4258836d07e5 0x16dc0e249458ad2 0x195c21f85d68b6f 0x105424f49479496))))) (q (q (q (q (w 0x3c4107878492a7 0x12723c2c2870506 0xf3425f449d8afe 0x24ac73b8095037e) (w 0x2f2a0dfc2a9099a 0x342445b43cd8c2a 0x256659a8b289257 0x57c651495b8a12)) (q (w 0x2e740178213020e 0x1b2c2168dc9042e 0x328a109c32d0d92 0x27aa083c029020e) (w 0x309c0178d29009a 0x1b2c2168007020e 0x1ea216c32d0d92 0x1b2c21682130a66))) (q (q (w 0xb5c1484213865a 0x258e1c5885e885b 0x3b8a4b6c03706cd 0x1b92254cb9d0952) (w 0x260e5ff86e308ae 0x10124c2ce111131 0x101643c827502ea 0x22aa4c6c2e70d61)) (q (w 0x15a481e447188e2 0xe42c18e90935b 0x119c28686f89367 0x1b5411c86d88df3) (w 0x1bbc1b484a29373 0x128e03488e886d3 0x36a24f3c9a711ad 0x36b24f5c56914ae)))) (q (q (q (w 0x35aa4e6cda9139a 0x1c9c2dd49f58a1a 0x137400c893a8e4f 0x285e4dc845c9277) (w 0x22c2510c2d518e5 0x23f2514c8c704d6 0x218c43f88ed13de 0x249412b8c06946b)) (q (w 0x544864a3b8da2 0x32bc82889549493 0x288e5118d9a949f 0x18da529c5131695) (w 0x8840c1495d92ba 0x2a1c2d783dc94af 0x1b1c21386368b5f 0x29ee59285bb0e2a))) (q (q (w 0x2a16286876b1795 0xdfa54ec1f50621 0x127c1c3806300b6 0x6845fc437f9b1a) (w 0xb5c6cf80330262 0x38745218d8c954f 0x23fc2f78e7a9487 0x3fa2564c90b1202)) (q (w 0x1f1c3dd88870ac2 0x1cce39984b28ac3 0x2bae44a8aa51131 0x18ba577c55911bd) (w 0x2172317c8e900f6 0x2c6e4498af3955a 0x22e4596c2630e45 0x22ac1318430966b)))))) (q (q (q (q (q (w 0x2cb65968858966f 0x2c6c4f88893166e 0x2c6a59ccd591637 0x2f347bd4b1b8146) (w 0x27c44e08b2d1687 0x15544764b4d8f6e 0x2f3424f838b11de 0x21942aa886296db)) (q (w 0x30cc58d8b4d16da 0x219c5e688f09637 0x1df44ca881917a6 0x243c131869d0e3a) (w 0x227445a8929124e 0x267c3338b391636 0x9341a083590072 0x18bc37084af0dca))) (q (q (w 0x1ec2a382130a0e 0xad2317c8d90aa6 0x2d4c55248198976 0x240447e8b019602) (w 0x224a58dc8eb11fe 0xd8c3644a1d943a 0x287650e88da9673 0x2d3651689e31965)) (q (w 0x151c1098a1d10b9 0x287646c862f00f6 0x219c435895910bd 0x278c3f18fbc96a7) (w 0x2a5c47a4b6d955a 0xc54364860516da 0x2ab43e089fd08e2 0x256c44a47c18532)))) (q (q (q (w 0x2d4c3e088a11136 0x2d4e13189a68f83 0x1c043e0889d11e2 0x151c1098507143a) (w 0x1f0646c862f00f6 0x243c50ecb1711e1 0x2a94594891296e3 0x1edc4f18a550fc6)) (q (w 0x2ca646b838b093e 0x1f045e68d5916e2 0x1f0646c862f0a0e 0x236431785071651) (w 0x2ca469388aa9653 0x349c50e4b298f82 0x141c59488b5121e 0x28763e088d90c5e))) (q (q (w 0x276c40c83550b29 0xb6c40086b10f6e 0x1f043178507116a 0x165650e88d90e02) (w 0x1f0646e895b11c5 0x2db442f480191ae 0x141c3e088f5112a 0x2364380862f0426)) (q (w 0x1ec2a38a1d1ab2 0x1efc63345958b2a 0x22ac42e82630f7f 0x381c46f889311ba) (w 0x16523e0c8d91ab2 0x261c42e481983f6 0x256e46d88931156 0x16543e08e071032))))) (q (q (q (q (w 0x141c2a382130c5e 0x37422cac8d900f6 0x31a446b462f8c8a 0xc2c09683669033) (w 0x2c0c47a43678622 0x26fc13f84a4943b 0x9fe3f787bb0e3e 0x2572491c923123d)) (q (w 0x16cc2e084fb0a7e 0x2f84333844b06c6 0xf8426f86e10dca 0x2ddc30c81aa92bb) (w 0x26d454981fe8357 0x1eac1f986070512 0x11c21c86f30eba 0x1f2c40284f109de))) (q (q (w 0x1c7c36a8159109a 0x2c7c51f86451482 0x37aa144c385071a 0x362a3d5cee10a86) (w 0x2ed47d64a9386a2 0x2402594c6e10dc6 0x121c6614b6d93de 0x4b4749803896e3)) (q (w 0x2dfe185831106ce 0xb5c5bf81f51295 0x1e2c5b8831096ff 0x2dc65bf828f0522) (w 0x17f430184210805 0x2dfe248848f0843 0xdc0f9830b049a 0x11443004b7196e2)))) (q (q (q (w 0x104c45f4b898bfa 0x33345a786c3114e 0x1b0e1a088df11ce 0xc54361832b06c1) (w 0x250c51c893e8d87 0xce44ba89410d7a 0x3d4c6d986c306a6 0x18141a0831509f6)) (q (w 0x49c09a86830c7a 0x36cc03c891a8673 0x298c283810b1ea6 0x4b431e86050682) (w 0x79a085c127026a 0xd0408586d714c2 0x239c474863d0c0a 0x79e1a988c08217))) (q (q (w 0x260460f410b8216 0xc441b0468384d6 0xce4085812d0bea 0x17cc330865f0072) (w 0x42e32e862517de 0x98c59f8a5b1315 0xd44b64339857e 0x191c3d7867a86c3)) (q (w 0x197e3b586ba8be7 0x31cc73b8a47037d 0x22c39141bf85ba 0x19863d087e48117) (w 0x1792361c5850071 0x16223b5c975193a 0x1b8c3a287a188ae 0x160c36147af8dca))))))) (q (q (q (q (q (q (w 0x246e16a82908d87 0x246a4a0cb250d8d 0x31ac364491b80e6 0x306c4a549438d8e) (w 0x3a4c747877292db 0x1c541018d1c9303 0x291e19a8b388407 0x152636585490d91)) (q (w 0x2182366c53b0d99 0x5642ea496392c6 0x26e43974a5b903a 0xac0818eb894c3) (w 0x2c644574a6399ce 0xcda59cc8c511fa 0x10945ed85950fe2 0x424016853f0a86))) (q (q (w 0x13540078942969f 0x86c34d85b50736 0x4243568b4f005e 0x3dd21cdc6c70d92) (w 0x20242f643438686 0x41a2dac64f0dba 0x2ebc37e41078932 0x13247d1816511b2)) (q (w 0x13ec5158507020e 0xe6c3188b9d12fe 0x4d437141078d5a 0x230c54b88c48d37) (w 0x27bc46b46dd80d6 0x240a37ec85d10f2 0x23fa2daca950b6a 0x16d2404c8ef152e)))) (q (q (q (w 0x219a2dac8090ab2 0x227444188f116da 0xc441a081d50b6a 0x7060e086dd061a) (w 0x229c446828104bd 0x45c278886484bf 0x12c42598d3d1c66 0x634133826911b6)) (q (w 0x270452a878f14fe 0x21e44928b3f0fd6 0x704264889304be 0x13ec2838605189a) (w 0x28ac07e897f1516 0x41c3568631173a 0xb9a0e0c39b0c4a 0x97e35686af09c2))) (q (q (w 0x70412f8a79076d 0x41c3188b9d0a0e 0x16c212fc39b0c4a 0x2e741a086e30c7a) (w 0xede5fe899e8503 0x21f22dac50713cd 0x98c14085b50672 0x76c5ce85070e9a)) (q (w 0x22bc54b88ac8503 0x181427282dd0502 0x2e743128a8b0a0e 0x1ab4357839b0c62) (w 0xa0612f81db020e 0x171a19cc2650809 0x2d943f5839f0dda 0xce444f889b188a))))) (q (q (q (q (w 0x319a19cc01b11b6 0x232442d8b3f13da 0xce444888771196 0x18f43428339118a) (w 0xd7437286e30aa6 0x141c30282e7147a 0x3f44bf8a8b09f6 0x2e7431282bd1456)) (q (w 0x16240cf43398c62 0xccc19c819f8072 0x97c0ed83b70502 0xe6c31286311516) (w 0x1b82140c1070d5e 0x52a19cc6e3026a 0x3642a986e50682 0x1c8c3e289f103ee))) (q (q (w 0xaf428381db103a 0x1abc16d8ead03f6 0x2a2c1408595020e 0xe6c3128631173a) (w 0xede51d88e88297 0x165416d814b0f82 0x1abc083828103f6 0x2e744bf86251516)) (q (w 0xb9a0a5c39b0c62 0x133408386af0382 0x189454587c10d5a 0xe6c3188b9d12fe) (w 0x7ec1db4107820e 0x41c12f85951c0e 0x2e744bf86251516 0x260a083c39b0c62)))) (q (q (q (w 0x162412e85951c0e 0x1b8c3708339047e 0x52c343810703b6 0x18c43128a8b173a) (w 0x2c3c44741078736 0x1b9423885531132 0x23643bd834110ba 0x1a7439189fd0e4a)) (q (w 0x1b920a5c1db1d5a 0x97e78c81c18d86 0x73636181cd1759 0x7360e68db30dc1) (w 0x22b41d488cf1729 0x6d2140c8b51162 0x232c46488c30aaa 0x2c621dbc891118e))) (q (q (w 0x217437288db0aa6 0xa041db80db0682 0x76c0e6814b1de6 0x1b2c0808315002a) (w 0x381c756839b1456 0x7ec0838ee91bd6 0x6f206dc6af057a 0x213c3be82ff0686)) (q (w 0xa041db871f0d3a 0x3ab42448617124a 0x1abc15e81fb1dd2 0x381c06d87490c4a) (w 0x52e1cd81071bd6 0x3ab446c8b1d11ad 0x381c77486050296 0x52e1cd81071bd6)))))) (q (q (q (q (q (w 0x52c26484d501a1 0x7ec3568ee9062a 0x41c3658e0701b6 0x131c3a4877a81a3) (w 0x1abc15e81fb01a2 0x37ac70380db0d5a 0x1d9c5c940d1820e 0x21e4460817519fa)) (q (w 0xc547748deb1126 0xaf406881070d96 0x27bc46c40d18d5e 0x21ca06dc85d1126) (w 0x3c52083c87704ca 0x52e5af825f0a02 0x2a3a0deca351131 0x35c446d41cd8f56))) (q (q (w 0x3442ec88d71d5a 0x2bac103887e83f7 0x1edc52a8f47154a 0x176c35b838b093e) (w 0x141c06885d905de 0x176446b81fb1bd6 0xea46a041fb81a2 0x21f44578fe9031e)) (q (w 0x176c0fd88fd11d6 0x1c720fdc0d10bb2 0x21ca140c9951d5a 0xa041d48acb036a) (w 0x3442ed81fb039a 0x176446b88db1156 0xefc2e541b581a2 0x2b2c0ba82bf0362)))) (q (q (q (w 0x28b443c88ab031e 0x1de44ca87550eea 0x176c2ec88d70363 0x3eca0fdc89301a2) (w 0x1a344608207039a 0x21e4455818f057e 0x235c35b81fb1126 0x176c2ec81b503b6)) (q (w 0x2a9443f41b581a2 0x2abc48541fb90f6 0x6c434682068503 0x224c1c5818f057e) (w 0x176c35b88791156 0x6b408341b181a2 0x35c42ea83c3137e 0x1f1451683a90716))) (q (q (w 0x2a943e489950f46 0x176c46d8569020f 0x45c53041ad81a2 0x276c6c08dad0086) (w 0x1edc3c784f114aa 0x2262021c38b093e 0x263c0fd8b171626 0x127c3db87bd14aa)) (q (w 0x37ac49285070716 0x17642ed81ad184a 0x385a08bc0d1032e 0x172c28587eb124a) (w 0xe2c4f7817510ca 0x6b648688811136 0x176c0d6811711d1 0x45e0d8819701a2))))) (q (q (q (q (w 0x6c408b8c9f01b5 0x3442ed88790936 0x141c38a892681b7 0x243c1d48b17135a) (w 0x142402188da822f 0x142c49288e9022e 0x2cf405181970532 0x15a46b8404381b6)) (q (w 0x23a446d88c104d6 0x2cf402181179156 0x1392021c0db0426 0x3442ec8a311676) (w 0x36c10981170936 0x6cc42e41178086 0x176c43c88ab1182 0x36c1c5821301a2))) (q (q (w 0x27120d6c8e90086 0x25c25b815d0976 0x6b416b8a311cea 0x3442ed8043022e) (w 0x65c46e849b01b6 0x10e06885d911ae 0xd5415a81331e01 0x125a04bc4af05ba)) (q (w 0x1a5c331819f17c2 0x1b1412e8943084a 0x65c06885db0a02 0x3ba4171872103b6) (w 0x176446b40db9336 0x270439e411781a2 0x127c3b28a290f6e 0x67c19c863d0716)))) (q (q (q (w 0x207c06d8983035b 0x10c0ed849b0e42 0x280c46d40db822e 0x3ab42a986e10c7a) (w 0x6520d8c1db036a 0x41a0d9cb670aa6 0x6cc31e86e10aa6 0x250a0d9c8db0a02)) (q (w 0x6c20fdc6c91582 0x3442ed80db0366 0x36e08b804303b6 0x1b944cf8359033d) (w 0x25c0da85530367 0x176c06d8c2507e2 0x25e02181db01a2 0x154c371863d16cd))) (q (q (w 0x1ac417384af06aa 0x30941f884e5037a 0x126c06885d90bb6 0x25c08b804303b6) (w 0x28c408381bc81b7 0x176c2a986c309ca 0x76c24d80d10bb2 0x140406d8097022e)) (q (w 0x10c28081950086 0x2cec40f81ac812f 0x36c04b89830362 0x126c02181db022e) (w 0x209400381a08087 0x225204bc2b50566 0x444d240db934e 0x3ab42ed8530820f))))))))) (q (q (q (q (q (q (q (q (w 0x65606885d9090e 0x3f0c81382cb020d 0x23ac43e8861112e 0x3442ec85db032a) (w 0x2692083cead0086 0x409c165801104c6 0x22bc43088971f86 0x41c0e688eb10fa)) (q (w 0x10c06885d90bb6 0x23f40ed8280820f 0xb1413584fd0d06 0x22bc43088c5204e) (w 0x17642ed88eb10fa 0x41c109804301a2 0x2362083c1070fbe 0x14ec05941958086))) (q (q (w 0x155447488df0dc2 0xf240da85530ad2 0x176400f8107090e 0x23740ca80d10bb6) (w 0x65424388db032e 0x39044d688e08167 0xea4474806b0a76 0x176c08b87df11b6)) (q (w 0x3c5412f410781a2 0x24e4372419596be 0xea419c835d0c7a 0x6c61328722835b) (w 0x154c55287251126 0x6540d6819f133e 0x236c05981070a02 0x65c46e81170fbe)))) (q (q (q (w 0x41e460804311b2 0x8ec28085ff101d 0x268c212869704ba 0x28b45598943005a) (w 0xea45b287c50c7a 0x23f42aa8dc102ea 0x225c47588ff10fa 0xfc46f581cd1202)) (q (w 0x17642ed8107184a 0x2cc021819701a2 0x34624388d88167 0x5c4021c0b30086) (w 0x2474633889e8167 0x13a4449410790d2 0x224c3df88dc822f 0x41c481417190ba))) (q (q (w 0x2874684885e820f 0x7ea0cac50918ce 0x3f720d6c55d126e 0x12f47fa41b58cce) (w 0x124437285910b1e 0x7c45bf41bd8926 0x70c17341db9296 0x1b8c35686b11822)) (q (w 0x252c25c85910072 0x27a446e41bd837a 0x81e46c885d1126 0x249a0dec1bd0dc9) (w 0x2cdc42e4107820e 0x163444988d90477 0x6f42c786e484bf 0xa0657988d8837b))))) (q (q (q (q (w 0x128424f806512c5 0x121c247825e8687 0xbae42082ea84bf 0x224c17587bb0501) (w 0x16340de825f06aa 0x1ac212fc48f090e 0x237a175c6ad1af2 0x123c46c8ead02e2)) (q (w 0x2f5433d4171890e 0x225c1318a7f1022 0x121c48285ef115e 0xf5c477439b8086) (w 0x20dc0838195123e 0x98c53f87eb0f6e 0x22541eb889e820f 0x281408388a1113a))) (q (q (w 0x163c370863d0736 0x6f40b889a11d26 0x97c243848f0086 0x12fc15686b0820f) (w 0x6564c081ac82e3 0x97c021810706aa 0x41e2478487037a 0x2fc47518bff2025)) (q (w 0x11540b841ad8afe 0x127437081ad1d0e 0x6f408384c70afe 0xd446841078922) (w 0x17920b8c3b5088e 0x6f62e181ad88ee 0x51c0de425f8206 0x6f626386ad04be)))) (q (q (q (w 0x1ab40de81ad0b75 0x298c0a341ad898e 0x11f42a741bd99ce 0x51e0a385bf0b86) (w 0xa40c38fc7040d 0xaf4247894b028e 0x12fc04c81ad037a 0x1ac416d849102e2)) (q (w 0x6f40218487098e 0x5c425f8099035a 0x131c24886b105b6 0x224c16588788133) (w 0x49c673414790ba 0x112c39341ad837a 0x41c67541bd89f2 0x12fc81a809a84bf))) (q (q (w 0x124c24885db02e2 0x26343458099098e 0x81a04cc4c70132 0x10c1758ff51e26) (w 0x124c24881470bca 0x12f42638487091e 0x5c604c857d0b02 0x7c40f18b250ab9)) (q (w 0x1ac40e181631fbe 0x5c42ed819904be 0x160401c84c71296 0x26634580990afa) (w 0xf9c3028dff16a1 0x2104277900f1e6a 0x16343db87bb0f1e 0x163446e83430086)))))) (q (q (q (q (q (w 0x239c63e80431126 0x237c46c804311d2 0x41c243894b091e 0x26446f41718132) (w 0x23742ac88008133 0x123c04c88e911b2 0x2660b88107090e 0x121c24982dd0b35)) (q (w 0x15fc3704107899a 0x26428188de82e3 0x10ec00f41998cea 0x2644a582dd020e) (w 0x29120f1c8ab020f 0x236446b889304c6 0x78e0f18879090e 0x6640f18b7d11c5))) (q (q (w 0x10c47140998132 0xcc402880dc8333 0x3b241238adb0626 0x1b8c22b87450cde) (w 0x140a028c355095e 0xd8c3cc41e3979a 0x3f2448941f18056 0x97e476890f1222)) (q (w 0x236442e8e3111ad 0x45c45542cb9126 0xe6e66385ce822f 0x24ba1dbc4c30cd5) (w 0x135435843bf98f2 0xfc603b8d5287af 0x9c0ff855b187d 0x1e4c3ca87590e2e)))) (q (q (q (w 0x10162848a96804f 0x1096131817515cd 0x2f459980750291 0xa420a4c2b5017e) (w 0x2ad40b14447866a 0x16142c18e8488e3 0x39e41aa86e50dc6 0x6344a38254891f)) (q (w 0x1fe442681af1aee 0x6be0c787530eea 0x3e6212ac4d90d65 0x121c1e4449380ee) (w 0x3d42d243c9803e 0x3b1c41440ed81da 0x5ac4ed89b8893b 0x1314537416b9052))) (q (q (w 0x219c2ac8864896f 0x1b8c33486c28973 0xd5c4d944bb8dca 0x22aa274c4bb06b2) (w 0xb1642e8879058a 0x13f6747835d1365 0x12cc552808510bd 0x12e4641458d9fda)) (q (w 0x12e6438885f10ce 0x3da2c7c0191299 0x3de01b80330b12 0x23722c8c1bd0dc1) (w 0x144c43e459b8dd2 0x1c04e45b59102 0x26e003809a813b 0x27a003c00701b9))))) (q (q (q (q (w 0x2406e409f8012 0x26004807c81bb 0x3201dc03b0019 0x134006405380a6) (w 0x13e027800c809b 0x2b42006c0550019 0x4bc12d40558a76 0x96e02187ae80fb)) (q (w 0x1421dec3bd1241 0x940d54051802a 0x12843608908804b 0x7020d5c7b71076) (w 0xa1a2dfc4fd1d1e 0x363202fc26900be 0x38aa020c9e30082 0x4542d242878aca))) (q (q (w 0x35d47ff46178aca 0x19ae03189fa8c63 0xea342c5070e29 0x8542fe403b87f6) (w 0x2eb21fdcd1d1282 0x14245c846878bba 0x144c67a83cc8d1b 0xa2424f46dd8aaa)) (q (w 0x1424317884f0f76 0x2adc04b42898ab2 0x20c1e24097879e 0x1e7c3e284b51392) (w 0x3bbc38a43cf8752 0x1f0c6e046ed9016 0x1d5628687278aaa 0x2723accf21079d)))) (q (q (q (w 0x4c45e247798262 0x4c616b82b3138a 0x1af23bdc9b914a1 0x207450d877d84f6) (w 0x36323caca2d1416 0xc8a3ccc32501e2 0x1b8a191c6a1141a 0x195c6c444fd89fa)) (q (w 0x4ac06e46579496 0x4ac00347aba006 0x15cc71e47ab8f56 0x1efe28980408f5f) (w 0x35ca3e0ca870b75 0x1b0c37047c3862a 0x14e45684801976a 0x1c2c17b87349013))) (q (q (w 0x20742788111008a 0x1f2c25980ed0b4a 0x29543f386bf041e 0x20ac41488331416) (w 0x2072076c5550a1a 0x1b405e4735853a 0x5d440e81ae80db 0x1dc2407c263017b)) (q (w 0x351a3b8cbb51766 0x8dc2e8481185aa 0x20c25942378baa 0x134435a456b8ad6) (w 0x443fc8758903f 0x162e26d858a8eb3 0x24343048513152d 0x244426888fd002a))))))) (q (q (q (q (q (q (w 0x131c26d88ed0976 0x1fac5148a7e904b 0x1b8c1258d0917f2 0x23b441289170426) (w 0x244426888fd09b6 0xe9a412c4bb098e 0x10c48b83a78a26 0x136c47688251226)) (q (w 0x134447e8015121a 0x38c2412c4bb098e 0x209436388990c0a 0x245c37286c30b5a) (w 0x134447e84db11da 0x209626384df10c6 0x2092431cbb50381 0x23b448688fd074e))) (q (q (w 0x131c26884db002a 0x1ee43ac48258976 0x216445988af0a26 0x1d6602188bd115a) (w 0x154c373863d0ba5 0x1c7439289950b1a 0x1d640c7826b0e46 0x16323acc8c1002a)) (q (w 0x1ee6391872517ce 0x3ab413587f110e9 0x1d663ac87b91182 0x1ee615e82d7040d) (w 0x21cc423c8471ce9 0x219467e846290cb 0x222c43e88550b6a 0x31240e044638086)))) (q (q (q (w 0x543dc84630bb6 0x136c26f801d09a2 0x416200ec0431182 0x9d467e8bbb0fd6) (w 0xe9c44a41c18352 0x211c5dd889b112e 0x10c46080150382 0x12ec3ac801d0352)) (q (w 0x167c26884df09b6 0x167c3ac87b9104a 0x134426d84df002a 0x240a00ec043104a) (w 0x24d448e88f3074e 0x134400a8043003a 0x1b0200ec4bb09b6 0x9c41bf831d0c26))) (q (q (w 0x144c4f18a0b103a 0x1b9431e8e1a8383 0x136c47a88250dc6 0x2fe42ae401d803a) (w 0xe0c3e244638cea 0x92c231858d1ec2 0x1b942a986c30b5a 0x134426d84df0dc6)) (q (w 0x7433a84bb098e 0x38dc45e4383904a 0x99413584b5114a 0x1ffc40e83a90e4a) (w 0xe0c7cf88f90ff2 0x209425d84c709b6 0xe0e00e86751182 0x26544bb8d8f1239))))) (q (q (q (q (w 0x23643e287c91416 0xa442a983150966 0x2f141258fd90dce 0x6e40ae8aa70342) (w 0x28440c4807f1c5a 0x545fc897505ae 0x12ec26384d109be 0x6e64128383003a)) (q (w 0xdfc18e861d0d81 0x21a428983a914b6 0x278c48e88f31206 0x1f244ca87c51416) (w 0x16b6562881c88c7 0x1f244ca846317a6 0x144c1bf44638f8a 0x22cc4568859115e))) (q (q (w 0x17b4135827103b2 0x20144f18609103a 0x21a46b188b686ff 0xc7402e45b591e6) (w 0x144c2b5826b1506 0x23ac477885f115a 0x18241bf87f917a6 0x154c373863d0b6a)) (q (w 0x540dc84630b1a 0x12ec26884db09be 0xe0c00e88c1104a 0x6e62898a9e80bb) (w 0x24721bfc5131605 0x7043fc44638e82 0x240c2d088968c27 0x23bc13284628b43)))) (q (q (q (w 0xe9c2d044639136 0x6aa1d3c4630752 0x1824289806514fe 0xe9c47988eb10be) (w 0x118c35b82650636 0x215c30988948357 0x6ac44f8f43112e 0x741c1805d08c6)) (q (w 0x136c26f80151182 0x209425d84c709a2 0x1760d18ec8803b 0x1d1c48e837711dd) (w 0x2cd45968aad0a26 0x1c947b080151bbe 0x68e2c687c513c6 0xc541c5866d1159))) (q (q (w 0x3e7c59686cb1572 0x1c947b081a31f42 0x1f244ca87c513c6 0x68e37285530b1a) (w 0x3ec06e80070019 0x1b0c12383130616 0x1b8c43186e50e8a 0x7600a84bb003a)) (q (w 0x24344888e211225 0x1ffc50587250b1a 0x6ae7bd8f610ff2 0x1b8433184e91ef5) (w 0xd641ab80390d86 0xdde26d84c7003a 0x2d621c1cff31225 0xea425a874709da)))))) (q (q (q (q (q (w 0x388447743a78706 0x182441f83a711d6 0x282c1c188050b6a 0x23f47108910874f) (w 0x1c941c183a7121a 0xddc3fc87ff1416 0x136c26f80150356 0x13a41aa84c709a2)) (q (w 0xe436186e10cc6 0x6ae00e835906ae 0x226430282631639 0x22c448b8213038a) (w 0x136c26888ed11fa 0x1cc45cd4377898e 0xe0e48488f91eba 0x3ac442f80a91159))) (q (q (w 0x23ac06988ae8153 0x1704283874d0152 0x71430283630b66 0x137c1bb83830426) (w 0xd541a084d109b6 0x1b84331863d0896 0xd641ab80390d86 0x2a627481ab003a)) (q (w 0x171a069c7c5055e 0xea439e83c10cee 0x34c45788ad0716 0x1f2451687a3132a) (w 0x34e26884db0f8a 0x127c75686851179 0x278c40e8b811256 0x2ba20d5c38b145a)))) (q (q (q (w 0xf0c39e80a70cee 0x6ac3cf87f90782 0x21641c583a9096a 0x235a053c8af115a) (w 0x16342a987f903c2 0x137c26d8c3d01a6 0x207405488c1098e 0x30f406980a704d6)) (q (w 0x136c26880a91182 0x4a053c4c709be 0xea413585e1157a 0x22bc0dc88bc8027) (w 0x1c6c1e287090026 0x8dc4e78747023e 0x235c2c683a9096a 0x16342a98a5f0b6a))) (q (q (w 0x543cf87c50ff2 0x39f4009c0430cea 0x136c05488c1014e 0x167c26384d109be) (w 0x22cc1bf88bc81a7 0x278c2d680d3115e 0x167c05380430026 0x134426d84df002a)) (q (w 0x4e26380a91182 0x2382053c5e512e9 0x235c42e88dd0382 0x5446c88e72046) (w 0x136c26f899f1182 0x16fc05484c709a2 0xd6c1ae80390d86 0x280a069c01d0026))))) (q (q (q (q (w 0x136c3b588d71a42 0x18f402180a91182 0xd6c36180d30dc2 0x1d320d5c01d0026) (w 0x141c46b8b9f138e 0x6ac16d895d0aba 0x34c02186e10c7a 0x4c2df835b0d86)) (q (w 0x230400e84d109b6 0x4e26388db0152 0x761c589f30361 0x1b8453d862d0cdd) (w 0x260c1f080430d86 0x2a610980131462 0x3b8425580b109fd 0x160c123805c8163))) (q (q (w 0x2f9416e85850d86 0xd5424784af0dc6 0x34e68888e080bb 0x6ae6ca83391e35) (w 0x1b8c37083570d85 0x6e40d58eac8373 0x29fc3f5811a8383 0x7867ae88930237)) (q (w 0x1e1c473831b13bd 0x46a157c1b91182 0x238c44982af0f4a 0x176435882bd0382) (w 0x46e2c580130d5a 0x2e40508a8d0c05 0x51408285c507b2 0x34741fd895f09f6)))) (q (q (q (w 0x15fc12286ad002a 0x365401c82e70dc2 0x6ac08d86e30672 0x28600986b10b16) (w 0x28440e87f902ad 0x7042ec858b11c6 0x28600986ad0356 0x29fc3b387e910f1)) (q (w 0x179402188e71182 0xaf435681c10372 0x46e05080130d62 0x55e3738bff0359) (w 0x1c8c3928d6311b5 0x15fc46b88ab10ba 0x46c2ed81e302ae 0x1ab40d581c10372))) (q (q (w 0x28644980a10026 0x22ac08dc18f0d05 0x12ec582415790f2 0x23040ab834111c6) (w 0x58e0b1848c82af 0xb846e382bd02ad 0x7060098a310d62 0x14c20f1c0a10372)) (q (w 0x6e4122c8c104d6 0x1ac41708a310e42 0x22ac0f180a10026 0x5c405080131462) (w 0x170c0938be48143 0x199433186890072 0xb8404c41e38afe 0x78c358859f0bca)))))))) (q (q (q (q (q (q (w 0x78e00980a10d16 0x1b944d08e870795 0xabe0f1857f0d16 0x12dc27c80af11a1) (w 0x78c157803508e6 0x284009857f0d62 0x234405786b083c7 0x4c01a847309f2)) (q (w 0x9347d740af8142 0x78669081e0855f 0x28405782af0dc9 0x7845188bfe815f) (w 0x55a0f0c8c11d16 0x28437281e10b7e 0x1ac415e858b1b8e 0x387c69f41578026))) (q (q (w 0x1c8447183dd06fa 0x16ec46880b50a0e 0xd6423984f908aa 0x55c17783551342) (w 0x371c35886e50142 0x2c9205ac0130b16 0x3a2c23985bb1df6 0x4c6e3801509d2)) (q (w 0x55e37280a1016a 0x1d145ff850b0b21 0x13a0f0c0131d16 0xf6405c80091cbe) (w 0x31642e185410a76 0x16fc1af82e7024e 0x2d4054815703c2 0x1ab43588dc70b16)))) (q (q (q (w 0x1b9412680af0026 0x162c43c40098142 0x2be21288aa8153 0x2d630281c51eb9) (w 0x19a4332805d015e 0x2a405080090d86 0x238c13280d280bb 0x19a4332805d1182)) (q (w 0x2a405080090d86 0xc2c146816280bb 0x1b7c44980130d62 0x2436182470496) (w 0x224a054c05d0142 0xee42d740af80ba 0x365c06e84790b8a 0xc2c1898dfb0656))) (q (q (w 0x2a405787211bee 0x160c2c281e3002a 0x2436182470dbe 0x70400986b10142) (w 0xdba004c05d1126 0x3ab461e871d131e 0xc2a02ecf6105de 0x2c9402e88c1065e)) (q (w 0x199400481e30166 0x2a60508669048e 0x98c456873d1161 0x2c7c7d0871f015f) (w 0x89418a86c11082 0x18cc7b185b10a72 0x18f428380a91eba 0x91c12086df0aa6))))) (q (q (q (q (w 0x179416d81c30cd2 0x78c00986b10d5a 0x28436186650a06 0x270405740a98012) (w 0x2be2e389910fd6 0x242f281c302c5 0x2e600986b10d5a 0x34e1c581a311d9)) (q (w 0x230406980b5015d 0x18f405c8f6100ba 0xb6c28181e30142 0x1ac435680090bca) (w 0x91c0548ddf0026 0x1b7c33486650496 0x78c05085530d86 0xd40de405d8012))) (q (q (w 0x240508503035a 0x79401c40a98026 0x93405486630d12 0x4c356805d0dca) (w 0x914455405d8142 0xe42e1812710c6 0x199433186890d86 0x240f180a10bca)) (q (w 0xb843568a310e42 0x2602e80130d62 0x23a2009c64907e9 0x167c04c405d95fe) (w 0x2642638a668133 0x2866fd8b708133 0xa9a054c9971315 0xd5c5d540af8d86)))) (q (q (q (w 0x40fa05ac6e10dc6 0x31846d340b98a1a 0x15b451740d38aaa 0x2c8451f41578c96) (w 0x157c25141638c5e 0x8bc37841a38aaa 0x6b633d8681040a 0x131c46f84c320c9)) (q (w 0x21043dd881a837b 0x130c0de84c90d76 0x131c4948615098e 0xa1c2ac8a168383) (w 0x223466e893c8387 0x1afc35d820f0386 0x1e8c3f188410972 0x1ef44f187bb13b6))) (q (q (w 0x2b220e1c49f0f6e 0x21842f7887d0cc2 0x282c1e641c38386 0x26ec2338e7b0fc6) (w 0x6f40e088d70386 0x130c26484cd098e 0x7841c5890483c3 0x6f40e088d70386)) (q (w 0x130c26484cd098e 0x1adc2618922837b 0x6f426488ef098e 0x70654088e2837b) (w 0xb8c26c84e707e1 0x7860428dac8387 0x28720f1cb7311c1 0x11842e541e58a12)))))) (q (q (q (q (q (w 0x2ca112ca2d13c6 0x14ec31c8d070162 0x28da058c4d10d62 0x952117c7bb1082) (w 0x2044ab424185ba 0x3c4c18540838106 0x95639586d4848b 0x371c460800900b9)) (q (w 0xa1e127824480bb 0x17f430084510805 0x7d44bd8a9c851b 0x4b400342a7891a) (w 0xa345c48286855f 0xa1e245848d03ea 0x1da44ca8237079d 0x210218dc3a90eda))) (q (q (w 0xfca197c3cd0b72 0x1ea470f840b070a 0x26e4325811912aa 0x20ec4ed86d50db2) (w 0xdbe27886150d76 0xdde30f8a9b18dd 0x36646d8d1b01b1 0x1b1a1bfc00b0519)) (q (w 0x3b74405405980b2 0x9c453f438380b2 0x4f404084e2874f 0x117c2ab85a28783) (w 0xf2e24580708787 0x2d6a1e7c519141d 0x176c28742c18582 0x2c6e984aa87e3)))) (q (q (q (w 0xfee1be84aa87eb 0xfcc062855b09e5 0x94c3b087a70e2e 0x1a92062c205035a) (w 0x142455041ad84ee 0x7c0e142538d42 0x39c40be848c8807 0x38b40be894a8817)) (q (w 0x2ed433180ae88bf 0x33b400b40af9002 0x11862928c36802f 0x952231c3cd11c5) (w 0x166c3ab425580f6 0xd6415186e4891f 0x23f4284890e8947 0xb5c0258d9e8973))) (q (q (w 0x1b6414f8a7e8977 0xa7e52a84b313b6 0xdac3d4860b07e5 0x139e1368848899b) (w 0x35aa21dc2d90875 0x2bf41b744e98a0e 0x1aec41d89db0f1e 0xdbe28986150cbe)) (q (w 0x13b64dc8b8719b5 0x13ce301844f0841 0x1abc35884c90bc9 0x140e74382b289f3) (w 0x143e1968d2d0a91 0x22cc45a84051159 0xd761ae809c880b 0x1e82298c9c517f2))))) (q (q (q (q (w 0x15063718313025e 0x27145fc850b0ef1 0x13f632e84fc8aaf 0x15fe15b87790565) (w 0xd7615b835d0565 0x162e34b8f1104b9 0x16466ff841f06fd 0x236a2cdce231265)) (q (w 0x207a2d0c8df0346 0x190a2d7c5db05c2 0x213c27884ef105e 0x13b22d8c7d31082) (w 0x1f143f1884d1af6 0x384440e871f0696 0x1f9427645b584c6 0x369c3e385b089db))) (q (q (w 0x16d444945b9810a 0xa8425a45b58a1a 0x295441889950b97 0x34f42e845db9052) (w 0x2446cf45e18326 0x17be0bf818105aa 0xadc15a81890349 0x182e1318fca834b)) (q (w 0x12aa309cac3127d 0x21c375461d89ae 0x1ea44aa40878e2e 0xe47ce86e48c5f) (w 0xb42a646398b12 0x12a6254848c8a9b 0x1c5a321c6c30b81 0x10c77c465f8ad6)))) (q (w 0x2a47b646618b2e 0x191437188e88153 0x18bc1f946658c7a 0x19be0fa848c8c5f) (w 0x19de4db8dfb1945 0x1c60388aa71789 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16644907227),(2,224854557343762),(3,981874339568910491),(4,17114800353),(6,13020446875),(7,136904231837908),(9,215511863255070),(10,2089179),(11,2804229382568962916361),(14,382846104460763156),(18,111234309995293599326330908),(19,471004797673526655858866752466452329357346),(24,1711436583582261277),(29,1058458625998340115),(32,15385147558010829840408),(33,16980582641),(36,13134568215973757943826),(37,64079857656638373778096279),(38,106663500800149),(39,13020446869),(40,9408979020254696399031),(41,13020446871),(42,9335137992517187444937),(44,139103993299131),(46,9187491969136917381288),(47,11363577186163292930067),(48,93091900048575592447320089),(51,382843905034723349),(52,2089050),(53,1144037462735388731),(54,534854479429344209761427701896),(55,128108004597946),(56,41376562331878459771899134345670221973),(61,16711901396),(62,1148549862079586459),(65,26297014565956549695709207),(67,117571246042308570608058391),(69,47833453838358),(70,954852741670437013),(71,8855491120852920500334),(72,873798943896707223),(75,5152286703870634625795578855227544),(76,1121520016703422617),(77,819744752983539863),(78,963859941059395735),(79,963877534856052887),(80,616565171889040525199353905304),(83,9187559522581370806440),(84,34156102286599014943440937),(85,27985887291),(86,1896233702355804215),(87,140203907621051),(88,1139547610023633083),(89,1139547610023633048),(90,140203706212539),(92,14020088499305101828141),(94,314470621967718862816658423849),(96,75263897371723026096529561),(98,18481908567373451606452775212955410030834409605143582583619621),(99,119860459299015),(100,27505866598602031528951835),(102,1540284404713578527),(104,1761364),(105,871613154393567495822409670677),(108,12618554848796059304063),(109,7379508327999986892850),(110,981891931754954907),(111,9335034398176925941915),(116,7017946483096804039786753329315858),(118,113945870675642918908911692),(119,12987016787982039982109),(121,70124486759215669169111176),(123,9408897946663968497839),(131,1121514518138511540),(133,1085498917742534847),(138,210015244001311),(139,100067638968377),(141,279255616248537129),(142,1630372891680661578),(152,75263528355776758612803736),(158,12986944728738532925465),(159,58492968678424516077076362351786295320),(160,68010268698602297288630432),(163,98967322034233),(164,554662427453251291477529772168),(165,140203907621047),(168,8120623157),(169,7896107283539995852862),(171,4686017992405652463672),(173,563003285439881257),(177,572019281190641702),(179,1053937981793280162),(180,107598382784731776127565842),(181,113945944534676807986372693),(182,594281344819616400200514977928),(184,140203706294487),(185,2804202359321729925138),(188,1603391426090852437),(189,779216205366214819),(194,72542338389438828110987400),(197,1711554783766814749),(198,196821104582697),(200,196820165058595),(201,196819963797539),(202,42374274409552844068055866504339972276),(203,2040027),(204,16980582512),(207,9408924968261732909214),(209,6510338135),(210,6789226060328819605598),(211,69825297080375),(213,140203706294455),(214,1693419983901974565),(215,8437796865741062615223223523287076),(216,28723077173),(217,9408924968262269845691),(218,140203773485214),(220,140203706294459),(222,628948804444663249725673504893),(223,628948803854353911523508134041),(224,16108044399),(225,9187487472134024011912),(226,139104060448955),(227,1720444883825336407),(228,68010047306142167665787016),(229,196820165124143),(230,139104395894971),(233,72846340749793457857699976),(237,1071985918360535198),(240,12618144953603627343897),(241,1603410117788082217),(242,102767550005180365070360661),(243,105015642677306),(244,846779545894019226),(245,1720444884026253351),(248,9335133493865227919517),(251,102766516906484831129141302),(253,76473265962754263735550132),(255,1342104578082299938),(256,71636714043979869497786549),(257,139103993340085),(259,76170370371003163035762744),(260,487343506080382692734945417187550313021458),(262,107603031922717144818294820),(265,139104932552885),(270,76171071248199321952534684),(273,139103322153133),(274,1878102211830652996),(276,1612388733431980139),(277,233653805088815),(278,1715989117987389534),(279,187483644854364),(280,68010194893605556223967384),(283,24025546799),(285,819738701239853109),(286,16108044397),(288,1121523864859762841),(290,927844889882189994),(292,76776087713466073731285052),(295,138552223965364),(296,16913350765),(297,544988887333380116),(298,14094433986283284979822),(299,1724996317242130526),(300,72846562137745039782396073),(301,77078356174458872030478526),(303,594281949282535213060122656853),(304,72543371497183896128389232),(318,563016481055899684),(319,15532572887963304230965),(320,1531340431739813941),(322,4464382312605236477972),(323,623993115094140538143261515956),(324,4685981954812540543061),(325,1720444882751307807),(326,8707921668563799654570),(331,1148550408681480350),(335,1860056471401324599),(336,1860183463383457815),(337,122608164495519),(338,900786453511757909),(339,8781708642108717629594),(340,1121523864993964185),(343,981889733067243675),(348,66524212027445),(352,38386863026392951834222614),(353,8855491066420986871864),(354,100066833662009),(355,210023768522846),(356,100065759666233),(357,954873084246163564),(372,74961259975859206752632996),(373,9187564034977024082072),(377,186923084324941),(383,767599599042507517036168462398),(384,479136183784248833237107495046275626401817),(385,777464126407284140666438107162),(387,1711436585461522509),(391,8633932013241286017178),(397,765080797743498957056530128904),(401,563016479579480093),(402,2804179850670448672796),(403,25994783138088236209160210),(407,563012082338586660),(409,136905372541081),(412,17114710175),(413,14228742341),(417,102766516987534227232432181),(423,1711496516294647893),(430,77076917035659105467130008),(432,139651869827254),(433,131957302050973),(434,9372008968161947238558),(435,9371792768990950310058),(436,118789505945952442181124114),(439,4686036006804363370581),(441,13624737989),(443,68725651447885),(445,119860593524939),(447,8707921668563799457955),(449,139103993241787),(451,1531292598487588937),(456,70125261608049452212535432),(460,136905372663977),(461,563009331613106212),(462,1008908583192756275),(465,963872586918969395),(467,27716444195),(472,1008928926440472727),(475,9187564034429348651177),(478,14130777986340179599445),(479,1144042963245850720),(480,267919558412350610054883492956312944318928423110254615),(481,12987016787981905911887),(482,6652907677583645515864133500911624),(483,12483739769),(484,75263491484806059574755481),(485,117110136389781),(486,1711436585461620827),(487,4612231004014105788445),(488,1720507014755377246),(490,1144052859925168224),(491,136903493492920),(496,139104060448949),(504,1121528813467639977),(506,71636972352453841727545492),(508,1080987070704001230),(509,990910679572709445),(511,92369178271801),(513,75263897371732371945357465),(514,67707889579655359428730934),(517,117110136447129),(520,3210053254638662336535),(521,25568927797),(522,1585320401457225797),(524,4464494909192990515237),(528,8781708644858772078762),(529,210022425419870),(530,59377319321641),(534,1121499673590669460),(536,414377898519445529),(537,66526158331924),(538,1657386792527847503),(539,210015244394575),(541,968374536541331609),(544,1139541563380416668),(545,210015244238895),(546,8855491120852114456661),(547,1139511872942481556),(558,58488567355925535639224927048329166878),(559,64987585052535419571470487),(560,186925366026317),(561,1711499808185524315),(562,106390158108042179646234701),(565,196821104910415),(566,1135037410910306460),(568,1603411770881654947),(576,210569899245653),(577,837769598329626680),(578,1008907483748769950),(582,1745058),(583,14020660522986352124017),(585,959367338091905177),(586,12483239991),(587,855784546662342809),(588,119861130461347),(590,207262639906857),(593,140200350539935),(595,103366643802266),(596,139103053717685),(599,140202632241335),(603,1013428127551529110),(604,8265105231896610824278),(605,75263454514756167862075544),(606,14966522007),(613,23891517517),(614,118781573954090989240541253),(625,7261382436133034192561482596843538),(627,218257487749171),(628,121504424468540),(630,8519557858111722504271619231563800),(633,8781708647608356454570),(636,1121528263040499880),(637,15906611389),(638,1148550411903049911),(639,9335065932173967728800),(640,140203907276975),(641,1148531167026667686),(645,136904298651801),(647,626465367878743620191912370346),(655,7647042885508448553198579452928085),(656,8855491120853054718060),(657,136903493492905),(660,29017651170518961221894172),(664,631424683563845672661119426712),(668,123709890928812),(670,136903493230745),(672,77077286146198009166651562),(675,1135030266232520916),(676,9335061427474560155804),(677,8855491115354556457054),(678,1135030266232520877),(680,1144052859925086294),(683,75263934269714773142978723),(686,9335133493865227960500),(688,8539518432625042722862595010445332),(693,1540281106178498585),(696,1860056472676393039),(698,29017724957496355705962526),(700,1531277205727518788),(701,1148549312391143611),(703,7896035226495579611288),(707,1080973869248602183),(708,1008928926440472734),(709,72846562344924367610544296),(710,12618473766408566849623),(711,65289410674559257953902742),(712,71335294322393141763981475),(713,70125556787483129102762137),(714,9187487476534151176361),(715,1121513418693976233),(717,13135198801840038674468),(720,15034138719),(725,25704185915),(726,1878111007990677563),(727,9187564039926906790057),(728,1039908021006601602767564234804),(729,1148537212796895384),(730,445696802149632582714378608695),(731,139103993340091),(732,21104029974474776713886432565492351001),(735,140203504967863),(741,15238623081573015666743),(742,1116991671687782437),(749,207263780880439),(752,108202919531048934475808786),(759,7158160958848528326809),(760,1135043461243666541),(761,1657521483037900879),(763,213312839983132),(764,102766959763450588979527748),(773,819747494715351077),(777,14020660539472852377660),(779,14094897809208430526495),(781,7527118359970660556956),(782,8117526769666905809044),(785,91817341993016),(791,32039412254177979615526942),(792,8458710699116307488812897407320092),(793,138554573168874),(794,1071985916682657962),(796,1148541064644771998),(801,9408852908468268810400),(808,1630362445917413455),(811,210030746918991),(815,117580653940344504654872601),(816,9335174014715727093913),(818,12751609967),(821,4464526443736432091161),(822,28412966877251568434323481),(823,129206911983787),(825,8855491115354556407864),(827,5050909321799884860345196278546580),(828,1121528812863299737),(835,9408924959464767217833),(837,136904768757975),(838,4169401059855831834697),(839,596759038582046463027678879880),(844,116556621914203),(845,140203706278047),(846,3538994),(847,13208877680747696881737),(860,614090802709476361153528791192),(865,140202833862830),(866,76473450488743443375235225),(870,1139540463198052540),(878,37783101264017017541402649),(884,138552692940891),(885,213859441066002),(886,139103993241781),(887,216058464321554),(889,218257487577106),(890,220457182003228),(891,224855362748446),(892,37783101322573159217193033),(893,128651384045606),(894,900812294652076085),(895,187475121897532),(896,136903627710633),(897,27984830499),(898,213307940339721),(899,72846488539943021051216040),(901,213310356422684),(902,216059135492124),(903,217708402933788),(904,220457316237342),(905,230913146331228),(906,139103993299125),(907,213860246470686),(908,2878034374362090684444),(909,217708537167902),(910,3473458),(911,3448882),(912,136904298635417),(913,3506226),(914,3514711),(915,3579082731498989232160),(916,27505239355246035083657239),(917,119861129764959),(918,824258248618221589),(919,23576045938027306682605586),(921,28412966746627935572230152),(922,229252402700327),(923,3219739),(924,1274554981986754578),(926,196819964059721),(927,136903493345433),(929,12544920987185862844436),(930,131957436268703),(932,139650460467263),(933,1144017671660322879),(935,64684910866726656248815675),(936,100064081723451),(938,4612122917624860975136),(941,3219755),(943,9372022453122037629098),(945,208923115102268),(946,50583239688242),(948,3416373),(951,1139539912032690332),(952,140203907539131),(953,1148536116305387694),(955,3449143),(957,945824576877142495766067462174),(958,14020088505349865627685),(959,3416379),(960,1067474619869798548),(961,1135028614817333420),(962,6247289200000490015721345511735332),(965,11476992165),(966,572019281190641737),(967,3383643),(968,3514715),(970,1878069771674419253),(972,6896328777757587974243245244186668),(974,17046675569),(976,1076483471210889374),(977,3481929),(980,3219787),(981,119857237680279),(983,1720563082667417631),(986,75264192569184845861290136),(989,3449173),(991,1878069770197835800),(992,68010268680585699822969026),(993,104466154496027),(995,3449175),(997,3416411),(998,99517682000020),(999,3219805),(1000,3136257270044453732370),(1002,574469468118818963061996855449),(1003,828761848514101396),(1004,72846340826355751168843929),(1005,136351656124469),(1006,1148518522038804630),(1007,139104395894965),(1011,3514721),(1012,11363757331797856657449),(1014,66527701671977),(1015,3449189),(1016,136905372377257),(1017,1761493),(1019,208915598319661),(1021,25569378342),(1022,136905372655817),(1025,3383659),(1026,3416427),(1028,8892344075504248758444),(1030,3187055),(1031,38387527095668806496124969),(1032,959370087005331609),(1035,3481969),(1036,7379206589574336446551),(1038,3416114),(1040,138553095626845),(1041,572017631923200022),(1043,103915929796773),(1046,207266331328604),(1050,631420149132809441467375648930),(1051,107603253436822849469349984),(1052,28253282357),(1054,563016481123041336),(1055,1630365194763722826),(1059,616558219643150463204551098520),(1061,4612176944325768675356),(1079,69792218600117498280602912813688258612),(1091,12618581870395031027806),(1105,1071985918226186427),(1128,8302034751047790215320),(1155,1085497267535339696),(1165,846777347407585433),(1170,1144037465285902431),(1181,8892344063958369771673),(1186,31608786783903552322944493797692688067226759446546),(1188,846776796510625849),(1189,1761442),(1191,8120631346),(1192,14057319787661210853429),(1193,106398016348958336945397837),(1194,215509513912350),(1196,4169401061505434820681),(1197,64684246774956993242955861),(1199,139104127639708),(1200,33852911673072115048103966),(1201,954873082366435352),(1202,2941049),(1203,2809977),(1204,23892107372),(1205,3383607),(1206,1071985918360404155),(1207,208915598368813),(1208,1459212463790161989),(1209,2804202360970796040210),(1210,136904768413877),(1212,7600900822769125843102),(1214,1139541013624758459),(1216,140203504885943),(1217,140201625600182),(1218,64684172749256380901654578),(1219,28413151353713248679927833),(1220,1080992565644075062),(1221,11437260579666835947561),(1223,3481957),(1225,186926976696405),(1226,3481959),(1228,3210084785883971903511),(1230,3088741),(1231,140203907596495),(1232,140201558532283),(1235,50583239729202),(1236,855786745282977946),(1237,846777897162809417),(1238,572015982655758406),(1239,16040845503),(1240,563010433741979690),(1242,1630365194897940522),(1243,1071985917487964323),(1244,210015244501039),(1246,76170997614364108692889770),(1248,3383655),(1249,12544632748019657965653),(1250,1121496924677259414),(1252,188022595969103),(1253,38387453335714659312222246),(1254,572007186294095894),(1256,66527835914278),(1257,8120729636),(1258,16107167869),(1259,196819963994185),(1260,8121073734),(1261,3383679),(1262,4686017980310755983416),(1263,3984766966688788135977),(1264,1121523865061073065),(1265,3416405),(1266,17047617661),(1267,109957337489458),(1269,572007186294161470),(1274,563016480385097788),(1275,72846562326918766200946864),(1276,27918278712),(1278,3547445),(1279,544968543952085028),(1280,1720444883154198590),(1283,136903627808952),(1284,229256563753020),(1285,3416445),(1287,563016480049299512),(1288,1121500773102297238),(1289,1135035757078478904),(1290,1139515171880214682),(1291,520009945263184042463947184488336725475358),(1292,227057674674255),(1293,195721459277860),(1295,210015244378174),(1296,968378385771700377),(1297,995364245246672952),(1298,3449209),(1299,16913399935),(1300,963872587053187123),(1301,139104396091548),(1302,3416421),(1303,572023680512278584),(1304,136903694672053),(1305,69827109462086),(1308,69827109437502),(1310,1148521271623344282),(1311,196821105123366),(1312,196821105123398),(1313,563009333156814868),(1315,1139542662825025693),(1316,140202094575702),(1318,12765583798754507153434),(1319,970660447901479771122325479470),(1320,2877975834164675854366),(1321,4612231013362035236920),(1322,3383639),(1323,130303403532450),(1324,572010484829069374),(1326,230905831325788),(1327,140203907703006),(1330,1053964920901877919),(1332,66526628192324),(1333,14093884482798926389303),(1334,12986944727639021772832),(1336,69827109306430),(1337,3407993),(1338,3121273),(1339,66526158290964),(1342,563009333223678005),(1343,3383346),(1346,4612172460519766843466),(1348,13577366650333239713865),(1349,1067481769648562348),(1352,32342123319906909152313362),(1353,1058448729051619482),(1355,59379802611785),(1356,68727597793372),(1358,1058449279075770522),(1361,101167217778845),(1362,188022797295689),(1363,9187302806956243435679),(1364,8121057348),(1365,195720318197833),(1368,1135028614817333413),(1373,131949784932444),(1375,195720653922372),(1377,208915598762044),(1379,195720318197837),(1382,1139531664554631277),(1383,1058448727910678691),(1384,8892344075504718618825),(1385,195728774242340),(1386,13577312604388260913200),(1387,13577871053491706536009),(1388,1121499673590669476),(1389,1148521271623344298),(1390,68726657941564),(1391,1121515067961434281),(1392,75262642876032423065501846),(1393,14093884491596361900119),(1394,196821105074246),(1396,59379332751380),(1398,8121057316),(1399,123153825914971),(1400,8523538511),(1402,9187406390848056967318),(1403,17114579055),(1404,8560226109437798056007),(1405,1121528811856789657),(1406,1720444884228071518),(1408,34155733495852522453786697),(1409,186923151433801),(1411,11364045560524539576356),(1412,572023679639838805),(1413,227055460081686),(1414,314464578630037007611051024409),(1416,66526762426441),(1418,3468402264857574424644),(1419,423388948346871881),(1420,423386197688508441),(1421,4543799557760456270416008192950356),(1423,3449191),(1425,1400721750908461150),(1426,139103322218668),(1427,60476830924841),(1428,1148550412104220859),(1429,196819963797545),(1431,1121523864994128056),(1432,1121515067961319577),(1433,7969853728537095381128),(1436,64685353606639506254626841),(1437,139104395993269),(1438,136903627546777),(1440,196820165550150),(1441,108208048415050586284957849),(1442,37782510954696409239478325),(1443,4612122919274463854624),(1444,69827109462110),(1445,563016481123303480),(1446,15385070996816761626652),(1449,414377899861663797),(1450,9298230999066229555356),(1451,1540314091997552710),(1454,8301940156211544694937),(1456,2877899259225504448536),(1457,737366),(1458,60479448473670),(1460,188022327418902),(1461,14094370921041806483550),(1463,572019280922140745),(1464,616565171888968467605315977368),(1465,1603343596931948585),(1466,7158165462447820128407),(1467,195720653479981),(1468,115464517409318824833572937),(1469,1053912140182437980),(1470,1121528812796190873),(1471,1071985918360535210),(1473,1657393389933281360),(1474,13577312605488510771273),(1475,1891580569482674205),(1476,129758144356522),(1477,563012082002993225),(1478,1711471770639106140),(1479,195720653414436),(1482,51682885550130),(1483,1139543212782231701),(1486,139103053717676),(1488,16107167855),(1489,102266795630643),(1491,186930399248469),(1492,1076469725167837367),(1493,140202699579566),(1496,69826370912318),(1497,140203907539151),(1498,140203907309743),(1499,131949516382244),(1502,7969898772228406386757),(1503,1630397080936497259),(1505,1058450378654703779),(1506,963877533245440151),(1507,210015244607582),(1509,1711436585126076507),(1510,136902687924377),(1511,855787295844130979),(1515,1062978717293699247),(1517,8892393620597372190888),(1519,1540300897656692806),(1521,1711436584387518493),(1525,1067481766225600674),(1526,1139539911093215405),(1527,132507057873052),(1531,72846340934452039373889689),(1532,1121500773102297254),(1537,1720475121737252923),(1538,27717484724),(1539,1720477324451766366),(1540,122609909424322),(1541,1058468521871622306),(1542,1085498367852232860),(1543,8892402629444485013660),(1544,131403384914083),(1547,819747501359702073),(1549,1071985916682657955),(1550,8560293671679284551816),(1552,1080992565644558395),(1553,98967321780281),(1554,139104395993275),(1556,11274739751),(1557,25300525109),(1558,8120655925),(1559,1794132),(1560,8265123247402617921620),(1562,11437553315291949621270),(1564,186923486978125),(1565,27984879669),(1567,12765583799854018551837),(1568,2804103275731411501080),(1569,136902688039065),(1571,3137586),(1573,1121514518205628585),(1574,136904768413849),(1575,1270046982970499095),(1576,8458611584122584558576110655471643),(1577,136902688022697),(1578,567647814427719473427233439740743408386066),(1579,136903694671896),(1582,25703178295),(1585,38386272807148185243189276),(1586,195721458720809),(1587,12544222869319833788441),(1590,210022828073054),(1591,195721459048525),(1592,51682885525554),(1594,1878102211830980715),(1595,136904768676053),(1597,1720444882952609823),(1599,139102516641898),(1600,1531277205727518793),(1604,138554573168797),(1605,136343267483689),(1606,1657386792662081613),(1609,6198790603742216781847),(1614,1121520015763759285),(1615,136903627563161),(1616,131957099847791),(1617,9187325324954648723604),(1618,1603340846676647972),(1619,1540300898059345942),(1620,66526762426390),(1624,563003285439995957),(1626,819706815066890265),(1628,616564567167862796102271443080),(1629,1531274456545533971),(1630,1531274456545533981),(1632,140203504943287),(1633,116558635663509),(1634,1540282755445858323),(1636,136903493353625),(1637,1744982),(1639,139653010858079),(1640,1139539913106489500),(1641,1744986),(1647,1531277205324603421),(1650,67707815720608279433494664),(1652,1540282755446284355),(1653,17047716080),(1655,1053952272356835413),(1659,1711436585461309485),(1660,13422485575),(1661,139654084812959),(1662,27716444213),(1663,1761370),(1664,1080973870121099349),(1666,1720444884228071486),(1667,139103322153148),(1668,1603343596932210761),(1669,1067465274222354596),(1670,1720444884227678255),(1672,508965585322131497),(1674,123710025162926),(1675,14020507397294648033377),(1676,231453506592841),(1678,139103993340092),(1679,210015244476495),(1682,8302025743848535457944),(1683,136902688039081),(1684,8744810636617775857818),(1689,8892344074404938457248),(1693,139101912670389),(1694,3210053249690054672402),(1698,138554371817629),(1699,959370087072440473),(1701,123160268906652),(1702,3136257265096450080786),(1705,67707815720607179921850504),(1707,136903694557337),(1709,68727597793340),(1711,940872212810556547104778911772),(1717,68727597662268),(1722,27985420365),(1725,12618009845614806229017),(1728,1540300897388191817),(1730,1144045709810909342),(1731,1062978715951358114),(1735,1711436583985127484),(1737,1139513522209980564),(1738,140203706294479),(1740,27984846867),(1743,828762948025729174),(1744,1148548761762881719),(1745,1085497268340744399),(1746,1531292599292960836),(1747,1540284404982276118),(1748,1720444882751512638),(1749,140203705983159),(1750,1540300897656692758),(1752,210015244607550),(1755,66526158290973),(1756,1711436583984922653),(1758,104465886920727),(1759,1540284404982276166),(1760,1540284404982276169),(1761,14093884491596361850967),(1762,117658147291287),(1763,136905372737737),(1765,139104060448981),(1767,991282),(1768,1720444884026613847),(1769,130305551278274),(1770,995399983804268701),(1771,1540282755446251587),(1777,423386198426705973),(1784,1794210),(1787,136901614280841),(1788,227055460081734),(1789,112162871140533),(1791,1062978718233223331),(1792,1630365194897940554),(1793,1139515171880214698),(1795,136905372393641),(1796,23576045938032805247467550),(1797,70125667494973017951903880),(1799,534854781291855223646099546248),(1804,594281949282526205864425005108),(1806,1711436585126027349),(1807,68727060791364),(1811,508967238213615684),(1812,1049443179064270998),(1815,66528037658660),(1818,855786744746107034),(1820,1121523865061089433),(1823,1540300897656692809),(1824,139104396075228),(1828,94569275646117),(1829,101167216959525),(1832,6641602579141110317219),(1834,210030746918959),(1835,2809906),(1838,7822248249101296885912),(1839,954862087989067925),(1840,855785096552456355),(1842,959370086870974617),(1843,103912238424172),(1844,1071986469458370723),(1845,1139540462862295221),(1850,64079857665652720261169304),(1851,968374537346662553),(1852,1148520721666203814),(1854,27984879671),(1856,8560262141533687939208),(1857,508965588073898057),(1858,131405465313438),(1859,140201558532279),(1865,140203504885967),(1867,855784546662473897),(1868,62129588191282),(1869,131956429430987),(1871,16107151469),(1872,208923316428892),(1875,68726725247026),(1876,563012082338537522),(1878,102266796671027),(1879,563009333223710775),(1881,572017632124321842),(1882,97318457401512),(1888,66524413362231),(1889,8120655927),(1898,4021732515179359797276),(1899,15704498285),(1900,132507192090782),(1904,139101912670395),(1908,139104395952309),(1913,136905372639433),(1914,1121513418693992617),(1915,136901614297225),(1916,1121528260758667417),(1918,959378882359926933),(1919,4464548965035050205204),(1921,1148519072331587750),(1922,1878069771338784859),(1925,22971509232241996432949276),(1926,8892402627796626948264),(1929,113262516986039),(1938,102815747006615),(1942,100066833408057),(1954,1058450378587398298),(1960,129758144225455),(1963,12214296627),(1964,206720401080441),(1965,206724830511256),(1966,138554573144173),(1970,138552223965370),(1973,136351657132089),(1975,986394983572717723),(1976,846776247090618516),(1985,76775977100566077822804142),(1986,918837140468826260),(1996,824258248618221716),(2001,121508182917277),(2002,508965585456373801),(2014,12987408609945915736156),(2015,208922913775708),(2023,195728774242372),(2025,8228211731660604350630),(2028,106663500767381),(2036,12618536833299245678676),(2044,846777347407683748),(2053,1878063174403317802),(2054,102266662002749),(2055,1711470125062791260),(2057,67103352950438944728170646),(2071,13208832627163129561174),(2077,8633923006041897058458),(2081,1135024767264325703),(2083,8265096218102433816648),(2089,1720477324451766382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172a340c4d11461 0x16222e5c9c114aa 0x2b82341c0370066 0x140414b8133025e) (w 0x8fc4fb429786aa 0x6f60de8a30847f 0x2552342c1f51ca1 0x18840d7464b8c96)) (q (w 0xafc14189df0ed2 0x39d20d7c17504c6 0xa0e16b86810e42 0x3132373c1ed1945) (w 0x2fa378cc430bca 0x30741d885890252 0xe5423783e48253 0x73c10c81d088df))) (q (q (w 0x66c048806c839f 0xbc7408393039e 0x1b600c82d908de 0x323433e802712e1) (w 0x9e31f883f0bda 0x246091812b017d 0x244c2a883cd1491 0x26742e741cf922e)) (q (w 0x7a20e8c1650d46 0x2e742998ee101be 0x1a7c47840df8a86 0x17f40c4847083d3) (w 0x1cf41d4863d0baa 0xe3c04387928433 0x20c4554822b082a 0x21e35088330fce)))) (q (q (q (w 0x22c3fc829b0ba9 0xe3e30a89288537 0x12aa1c9c0fb0f55 0x1d6c4aa446f87a6) (w 0x14ce1aa8c1a88e3 0x199c10a837b0c01 0x3d945aa833d1a16 0x5456c8293020a)) (q (w 0xdee0ae81a0820b 0x17440c985f3064d 0x38e20c9c7f91026 0x10dc4b0455189c2) (w 0x4c60988b74886f 0x13c22e7c19b159d 0x1eec28a84a101ca 0x1a7e42687cb109e))) (q (q (w 0x22ac43c826b0151 0x1c263a488e111c6 0xb9c10982031182 0xaf435685df0086) (w 0xb9e00484db0d62 0x1d7423481ff0cfd 0xfa437786f30f62 0x4744da83ed07de)) (q (w 0x1fac51688031026 0x714302864116e6 0x99c13482651182 0x23a42cf88931a22) (w 0x240cb88dd0776 0x16dc02e41ff993a 0xb9c64e86ad0bbe 0x7fc470405d89b6))))) (q (q (q (q (w 0x10c471805d05ce 0x1ab42ef887911ce 0x2c1c68e405d89b6 0x34443fc88e10ed2) (w 0x22ac0c78263147e 0x21e435882bd02ea 0x7fe00488e91126 0x174390850b11c6)) (q (w 0x10c26d86ad0bbe 0x355c0ff405d91ce 0x137c390850b11c6 0x19400e41ff8086) (w 0x217446080b311b2 0x760ff88d71126 0x236c51885691969 0x24474848709a2))) (q (q (w 0x25ca059c1ff10ba 0xfa40ee81d983b2 0x200c08e89b507de 0x2ba43f5805b00c6) (w 0x181c05988d902f2 0x217447188d711d2 0x70400488dd03fe 0x2ce10188e10086)) (q (w 0x9c41f783e903b1 0x200c53f85eb0bda 0x2304059801c823b 0x76473805d032e) (w 0x71405886050595 0x1740ff801d0426 0x3fc0a6401d91ce 0x286c13d86c080bb)))) (q (q (q (w 0x1eec53f898f1082 0x2ce30a87b70f7a 0x237c28e85a112b5 0x16e446d40ff84ea) (w 0x2784264885d1156 0x15645e685df0a3a 0x224c46f88e911ba 0x8ea0a6c49b00f6)) (q (w 0x31b45be81798a3a 0x1ec46e8559029a 0x71646f88e90936 0x213c0ecc8391155) (w 0x3fa0e2c14d038a 0x5360e2814d179a 0x23742ac836f11c5 0x716474849b00f6))) (q (q (w 0x21e413182bf0179 0x210205ec3211156 0x224c05e8d8f03b2 0x126c03d88dd0552) (w 0x7142ec867511d2 0x237c0bc889283b3 0x2b4031870e82f3 0x56c3dd84610942)) (q (w 0x22ac42e88790b62 0x156428e817904ea 0x23a424d807b11ba 0x56e46f814d03b2) (w 0xc340f68cc31945 0x1b645b583410e96 0x156407f82571126 0xc5428e8fbf02b6)))))) (q (q (q (q (q (w 0x237446f88e91b1e 0x2bea07fc49b00f6 0x23a405e889305c6 0x23746c780ff0cea) (w 0x5340e2849b00f6 0x10dc2d340ff91be 0x11c067802301c6 0x4644aa871f0e6e)) (q (w 0x26e427784f1087a 0x1e3c3f386d50db2 0x210441d884513b6 0xeec28e88c101fe) (w 0x126c03d88dd0ab2 0x237c0e2867511d2 0x300c1de88da81ff 0x23742ac815b01fe))) (q (q (w 0x237c474849b00f6 0x53628e848081ff 0x285a0adc49b00f5 0x1aec35f810f041e) (w 0x1f8c42084f10b4a 0x1edc4f187bb0f1e 0x14742ac88d71606 0x23720a6c14d11d2)) (q (w 0x237c07f814d02b6 0x53658188ac81ff 0xfe01f80e5019d 0xc54067c9930859) (w 0x46421e8a5081cb 0x1b544dc84ef09e2 0x4664ed878f0db2 0x169442681151881)))) (q (q (q (w 0x2bec46b83870082 0x319c1408be305ba 0x1edc2ac89e501fe 0x126c35f820f0fc2) (w 0x1474474883b0d76 0x33c449404191be 0x20ec35f83150082 0xa6428e81190f6e)) (q (w 0x237c474855901fe 0x1afc072900e8083 0x237c28e87b71076 0xbec53f40cf81fe) (w 0x276c3c786d909e2 0x156402082ef019e 0x10646f88e90a3a 0x104067c07b11b9))) (q (q (w 0xa5c25740418936 0x126c35b820681cb 0x45621d894a81ff 0xd0c3dd88411a2d) (w 0x5446f851d0936 0x1fbc4b4415b8082 0x15c42082d70526 0x8bc2508fbf1c32)) (q (w 0x147424d86b702b6 0x3b5c2648c9f11be 0x1dca0adc0411302 0x56c0bcc5011766) (w 0x51c07f415b8082 0x71668088de81ff 0x224c43c8175065d 0x5446e88df11c6))))) (q (q (q (q (w 0xcbc47141d98082 0x39d40ffc16503bb 0x71456f81d905ae 0x5446e88df0936) (w 0x716020815b193e 0x381c0728a3101fd 0x5464f815b038a 0x1bfc5d340ff8082)) (q (w 0x56e80688df0a3a 0x1ad415e82dd040d 0x126c35b815b0bb2 0x1040728a31002a) (w 0x43c5bb84e282b7 0x13c41e1841506d6 0x127c65d8cdf09de 0x1eec58f878f0fce))) (q (q (w 0x210441d88450fde 0x238c28e8d8f168e 0x3fc2d088df02b6 0x43e020801511ba) (w 0x128402b81ff0525 0x14746c788410f76 0x56c087889305ae 0x10400a88dd11be)) (q (w 0x23740ff8ad8821f 0xf320e2c315002a 0x13c43c788e31076 0x7148068a3d0186) (w 0x237446f851d062a 0x3fc0ad85a1002a 0x269a087c10f0082 0x39446086bf05ee)))) (q (q (q (w 0x210427883cd11c6 0x2c0c3db87bb0f1e 0x5446e88df0a3a 0x235c07f85a10082) (w 0x7620adc10f09c2 0x349c35785d9108e 0x56c24d810f09ca 0xd7425d41c581fe)) (q (w 0x17640ec8e7506f6 0x43c2728d270d5e 0xd6c07f815b0936 0x81a07fc041038a) (w 0x5435b81d901ca 0xaf4020815b0936 0x3fe07f82db05ae 0x3fc46f851d12b5))) (q (q (w 0x8b47df410f8b42 0x3fc46f815b8a3a 0x337c10441c58b42 0x1edc1c680cd00be) (w 0x1f143fc898f13fa 0x29fc3b283ad0ea6 0x5d440e871d0d3a 0x17e1318c711bc6)) (q (w 0x7661998b171129 0x22ac02fc2bf00bd 0x2c5c46b8bcd10f2 0x168446f851d03b2) (w 0x236c08788e301fe 0x226420981ce821f 0x1ce401f41d99162 0x375c088871f1962))))))) (q (q (q (q (q (q (w 0x32ec6d384f10b4a 0x1e3c3f384a11b4a 0x20ec42287bb0f8e 0xfe28e83cd1082) (w 0x172c21c80cd0e35 0x2a143e380ad0456 0x185442088431076 0x76401f888f079a)) (q (w 0x1adc2d0810f0cea 0x5446e88df0a3a 0x2a1201fc0ff0082 0x255431f855b07e6) (w 0x1bbc2f981930f5a 0x9bc1c2838d000a 0x55458f88170456 0x210c5058ea71c3e))) (q (q (w 0x2e2c30a832f1082 0x36a002c51d079a 0x22843b887fd1d5a 0x237c28e888f000a) (w 0x3fc020801511ba 0x235a06dc03f095a 0x1edc581885d0666 0x237c28e843114fe)) (q (w 0x43c3b88ba2821f 0x36c01f80ff0082 0xcbc3058ea6821f 0x237c28e88e30c2a) (w 0x3fc020801511ba 0x1c7c131814c8223 0x2d4c47a414d8f76 0x53442083cd1172)))) (q (q (q (w 0x3a7c753414d8a3a 0x354a0c9c8df0a3a 0x6407080f31cbe 0x5940fb87d105ca) (w 0x22e419780b31c3e 0x13240c9826304d2 0x126c088814d0bbe 0xfc06d810f0a3a)) (q (w 0x10400a88dd01fe 0x3fc455403f91be 0x3b5c75784048167 0x3fc00a88df0a3a) (w 0x36e02087711182 0xd04059811b10f1 0x36c32e82c50dc6 0x3fc3b88b3d1182))) (q (q (w 0x2ce020803f0fe2 0x17fc48382110b15 0x113c32e86e30fe2 0x297206dca5f0892) (w 0x302c33b80570ac2 0x181431486270932 0x4d40cf844f01b6 0x1adc52f865d0dc6)) (q (w 0x5446f851d0936 0x2cc2d08041007e 0x21045c6903a81b7 0x15c027856101ba) (w 0x13e00a849b0d6e 0x3fc14982e302a5 0x35140278183007e 0x237c28e86b70b16))))) (q (q (q (q (w 0x36c76b85a10fe2 0x112409a8341007e 0x1040d986df1652 0x1584389404f8166) (w 0x38624d851d0d6e 0x3e143e68a570d2d 0x13c01680e100ae 0x16843f8801511be)) (q (w 0x2ca4224803f01b6 0x2cc02081b30dbe 0x10400a849b0932 0x1264187404f8166) (w 0x13c37187a1025e 0x5424d81b3176a 0x13e06d80b30082 0x12846628c3f02d1))) (q (q (w 0x1c943c8887b18de 0x1c8c1d487eb0f6e 0x9ac5ca8c7114fe 0x38676b851d0e9e) (w 0x1014070804f1181 0x237446f80db1dae 0x10401f87f1002a 0x13e05980ff0b42)) (q (w 0x67c3d084751e19 0x2ce5da81b30bb2 0x236c4558b1910b9 0x260c34d819e81b7) (w 0x3fc06d88c081c3 0x13c3fe85a10666 0x2c60483de81b7 0x2f6c32e81f90856)))) (q (q (q (w 0xca4371854108f6 0x2cc15181351bf6 0x6c06d81b3176a 0x13c19985d90ffa) (w 0x13e01f80410fe2 0x236c22d8af90961 0x37ec4e140b38b46 0xf9c1e983d9085e)) (q (w 0x21045428e0f0f76 0x3efc76b86b3090a 0x71427082e30c66 0x151c46f851d0e8a) (w 0x168400a88dd0936 0x1adc01f804101fe 0xc1c76a40db809e 0x21045c38d171b1e))) (q (q (w 0x147424d84a10f76 0x9d400a88dd11be 0xfc02082ef0b42 0xb8c59887d700ae) (w 0x126402784e111c6 0x126c0208015007e 0x4dc04f8fd881e7 0x1afa02ec05d1986)) (q (w 0x27e28e8315045a 0xa8c185805d0dcd 0x168446f80f3013e 0x5401f849901fe) (w 0x199c01c83590936 0x17602080db0cd2 0x237c3dd884108c5 0x13c020801511ba)))))) (q (q (q (q (q (w 0x31c65c816c81b7 0x7b411085ff1d36 0x328c14a8df7005a 0x127c02b837d0522) (w 0x3cc04f80db0942 0x237c28e849b0932 0x10407f85a1002a 0x17602e804f007e)) (q (w 0x1fc02b81390175 0x27e6d384a10b4a 0x13841718b31205e 0x1f1c58f87e702b6) (w 0x3efc42088450f76 0x5446e88df0a3a 0x3fc2d0803f0082 0x17602e804f0382))) (q (q (w 0x237c28e881911b5 0x13c471805d0b42 0x2ee1358ea880bb 0x2ee05d86dd10b1) (w 0x31e46f804f1a01 0x1eec3e387e7013d 0x3a8446d8841108a 0x168428e82e309c2)) (q (w 0x5446e803f009e 0xfe06388df0082 0x17447180bb1181 0x5446e80ff009e) (w 0x236c01f88df0082 0x1761578310807f 0x37fa002c0051155 0x1446e409f87ce)))) (q (q (q (w 0x12b407f8041002a 0x238a002c8df007e 0x1e72002c005009e 0x238c01fc0050012) (w 0x13e00489e48083 0xdba05dc7fd0081 0x238c063c8db0ad2 0x2ec6e3807b11ba)) (q (w 0x1400488e90936 0x236c58688aa8177 0x33c449885d0a26 0x123c2898950819f) (w 0x2ec35b849b11ba 0x36e24d88e300f6 0x26403d80c711b9 0x2447488e301b6))) (q (q (w 0x224c05d849b000a 0x21041c5827e8133 0x144c05e86bf11ae 0x137c33c807b11ba) (w 0x2ec24d800911d2 0x1404c86751126 0xbac26380ce817b 0x244748099017a)) (q (w 0x1204cc49b000a 0x1bf205ec0990a16 0x26470380bd0176 0x2fa020c8930082) (w 0x1a5a04cc1430126 0x21ea05ec5fd1d6a 0xe2c02d806302d2 0x127c4b18385071a))))) (q (q (q (q (w 0x290c42087ef0f76 0x2fe289849b1c3a 0x1c7c456826d1a99 0xe2c310805b00c6) (w 0x1eec250849f12c6 0x237428980bb0936 0xc544d588d680b7 0x1aac02d88411b1e)) (q (w 0x126c03d88dd0e42 0x31e00280410176 0x127c3db8a5501b1 0x1c8447488d70716) (w 0x126c03d88dd0a26 0x1400480410176 0x2bd404e804a819f 0x1fc424d80cf05ae))) (q (q (w 0xdc00280410e42 0x154c5bd40d98066 0x26c1da84bf03b6 0x252c01980370016) (w 0x23a406c84c71462 0x144c39080bb0012 0x104002807b11ba 0x1a24468409b8936)) (q (w 0x154c81784c70d16 0x2c7c4ed86d51ba2 0x3efc5fc88411076 0x18f476c824b049a) (w 0x2447480330136 0x1ec46e85130e42 0x10400287f10936 0xe42be88d08137)))) (q (q (q (w 0x494248901281b3 0x36401a85810b86 0x2fc02d884e81b3 0x18f434480d904aa) (w 0x1c843f880bb11d2 0x1ab424d807b11ba 0x10400280091462 0x2fc30280bc80b7)) (q (w 0x1c843f880bb19de 0x126c03d88dd0a26 0x26c02d8041000a 0x187c32c871880b7) (w 0x1d24829831f143e 0xc541078b711182 0x213c70e8d8f1f7e 0x1c843f888e91082))) (q (q (w 0x126c03d88dd0a26 0x2f602080050012 0x237428980ad1155 0x2f438d849b00f6) (w 0x1400488e90cb2 0x1d244748a1f20a6 0x23042d580050012 0x1c843f88ed70142)) (q (w 0x235a050c041000a 0x2f43f780a11556 0x11dc01c810d019e 0x14518805b08fa) (w 0x16e04d80bb0082 0x18f43db89db04a9 0x97402b86930e86 0xd9c3c581ed1f0a)))))))) (q (q (q (q (q (q (q (w 0x1fc424d88e91bf6 0x2b601687068143 0x2b4050874902a5 0x33bc05f8605018e) (w 0x1c843f880bb0d6e 0x126c03d88dd0a26 0x140048041098e 0x27142ab804a8143)) (q (w 0x28414182d706f6 0x1fc424d805b098e 0x26c00280410e42 0x2382002c03f11c6) (w 0x236201fc84d18ea 0xe645134041800a 0x134400488e90d6e 0x93c1bf405b8082))) (q (q (w 0x203a04dc1f51786 0x13c33a81af0642 0x22ac02d8879057e 0x86202dc00911d2) (w 0x1fac46081f5132a 0x37e43f488e10f92 0xea418d89ad17be 0x123446d88dd0ad2)) (q (w 0xaf400884870912 0x1ac462b887911ae 0x167c33a8e071b8e 0x24474804109a2) (w 0x244748a2700b6 0x2c0446d40118d6e 0x135426188d70b42 0x16e00288d911be)))) (q (q (q (w 0x208456f8a7d1155 0x312050c6b711be 0xe0454486490c8e 0x119c37c8ad50712) (w 0x205c3c780a111ae 0x5d4421883b10f2 0x7741e686151c3e 0x5446e882100b6)) (q (w 0x1adc47189d511d2 0xe6402dc01111be 0x2b60028c2e8143 0x117205dc00501a1) (w 0x1f9405c86bf031a 0x1f1c0898a0b132a 0x1d5452c87c50f92 0x156405d88db1b82))) (q (q (w 0x23a405688dd1042 0x235c00888df0d6e 0x230205cc0a110f2 0x2e54455826501ca) (w 0x2f646d83a91bc6 0x2fe52f8553090e 0x1fa446d87711181 0x1fd452a89fd1b82)) (q (w 0x5d405f8ad30fd6 0x5446e86b1057a 0x237c05088790172 0x16c00288d90022) (w 0x2f402d40a191ae 0x130c00885a111ae 0x2e600288d90142 0x4ec61d884f0ef5))))) (q (q (q (q (w 0x296457887c50f8e 0x9d46e087550b6a 0x136442e88d711be 0x28426188db0b42) (w 0x23a4008800511b2 0x2b446e40a18172 0x3bcc02d40a18142 0x16e00288d90142)) (q (w 0x185a05ccb6b0845 0x20cc3f3882913b6 0xfa428884ee817b 0x1b43ec8038817f) (w 0x3163348baa80db 0x143c7d182df0f15 0xcb436485490d8a 0xaea063cee9002a))) (q (q (w 0x1b22067ca651c6a 0x267c22785ff060a 0xd5c01c86630c4a 0x213c43740d186b2) (w 0x9a06cc7e51082 0x8dc70440278ca2 0x73475640db8baa 0x9cc08e40f38fbe)) (q (w 0x2f427640ff903a 0x1144742410f944a 0x44630085fd19f6 0x1e841d8812f019d) (w 0x3a1a067c3550cc6 0x142089c6e5133e 0xe4c185411b8b7e 0xc2c1c982ba823b)))) (q (q (q (w 0x496123824b1526 0xc2c18983310f55 0x135c2ee806c8277 0x53632b863080db) (w 0x1a9a0a9c51d1ad5 0xe4c189415b8bb6 0xcda0b6c24502d3 0x1c141e2418386c6)) (q (w 0x2c94566418d8e2e 0x64e0b281810b92 0x332c667807f1951 0x33ec2cc419f856e) (w 0x3ec00341af88ae 0x2f0c7a2812f0367 0x37e2a280de838b 0x2b6c6d081f31755))) (q (q (w 0x252c0fa8b8883b3 0x776805882a83b7 0x110a01ec03d0ddd 0x8d452841f78692) (w 0x4fe66f813e83ff 0x1b8a103c2690de5 0x3dc2068c65d01a2 0x196c2e8420980ee)) (q (w 0x1eac15a4211846e 0xb541aa891b147a 0x34ec48d861a8443 0xadc72e8d9e845b) (w 0xd9c2288244845f 0x8de5eb86010bfa 0x8ee4278d1911b5 0xc2a028c04300a1)))))) (q (q (q (q (q (w 0x17b4470405d80ba 0x1b3c302805d03aa 0x17602181c1032e 0x13c41c28c511129) (w 0x20dc284849f1606 0x1fbc3dd87c70f96 0x3744427884d0d3e 0x126c46e892504be)) (q (w 0x70410982ef003a 0x92e00288e70086 0x1f9c24f837d0165 0x213c42987bb0f8e) (w 0x237c46d85091ba2 0x95614488da8167 0x23a416d85df165e 0x95c083824a84af))) (q (q (w 0x2374021821311c6 0x7446f88d911d2 0x104473424b8d6e 0x97e02c805084af) (w 0x92a136c213020d 0x742ca825f00b2 0x92e03d82570d6e 0xecc25f81af09e5)) (q (w 0x2f0c7898adb0562 0x252c24881f5159e 0x61e316897d030e 0x1644092825f0ce1) (w 0x252c0fa8e691e26 0x1ec0c3804303b6 0x7410980430496 0x61e13684c90d6e)))) (q (q (q (w 0x174421c836d064d 0x1f2c27884ef008e 0x213c4268b1f0e3e 0x53c46c85090daa) (w 0x23a446f85591296 0xeec0c381c100a2 0x10c03d88dd04da 0x11e25686b7003a)) (q (w 0x236446d828911bd 0x6be28488de830f 0x4ec15981f30341 0x2f1209dc24b00f6) (w 0x10c12583530de2 0x1ec023849900a6 0x16401a83f883b7 0x1aac77b8bc507ba))) (q (q (w 0xdd40ed813b05ba 0x1adc00e805306f2 0x1264021824b0bca 0x375209dc07b008e) (w 0x361c0d0895f03e6 0x61c47141db8576 0x1640ed835511d2 0x7446e84990276)) (q (w 0x92c03d80470d6e 0x2564476413b8086 0x244c48788fd0972 0xe442578cfa830f) (w 0xc347708053097a 0x11c0218dc51e8a 0x92c09d85510036 0x14e15d807b024a))))) (q (q (q (q (w 0x1eec2fc857911b1 0x1b6c1ef884f06fa 0xe447489250896 0xd041a983551752) (w 0x84c46e81a100a6 0x7431e807b0932 0x154400d80470d6e 0x492029c24b0276)) (q (w 0x1ec029812586a2 0x76e1448fe880a7 0x27ac3e38587110e 0x249436d8187109e) (w 0x23741a0835511d2 0x1adc00e804300f6 0xacc16e87b484db 0x4940d0805304da))) (q (q (w 0x1adc00e824b0c7a 0x1ec02384990276 0x6240b1826080a7 0x1fc15a82bb05ba) (w 0x49646e81871046 0x92c0d081f30c69 0xb74322826082c7 0x249409281630566)) (q (w 0x84c03d86e311d2 0x10c12586b7003a 0x27ac3228586824b 0x9b44748925030e) (w 0x2374092834106aa 0x1adc00e804300f6 0x2e8405988d8824b 0xd5447489250167)))) (q (q (q (w 0x7403d804311ba 0x58e125801b0d6e 0x23a4492801b0165 0x4942a881630dc6) (w 0x237409d849900a6 0x1adc00e80430496 0x23a2029c07b008e 0x1ec46e805104aa)) (q (w 0x236402380530332 0x95c35b801d11be 0x1460de88e6808f 0x28c4029c0111125) (w 0x237a059c04709a2 0x143408c41259796 0x28605088928233 0x237446f85590a95))) (q (q (w 0x144050413b91d2 0x2842028c6b70276 0x19bc5c48f1302da 0x37ec10040a1808e) (w 0x11c16b80a10c4e 0x16845b5848c8143 0x276c243804711d2 0x237430281251076)) (q (w 0x28414380470166 0xefa050c6b7008e 0x20ec4ed86d50232 0x3b5c4748299024a) (w 0x28424388dd0b42 0x289c059804705de 0x23a2050c6b711d2 0x18f40d240b38df6))))))) (q (q (q (q (q (q (w 0x30c27b83e70c06 0x2f0c54e82b10556 0x444426897d0f96 0x58466780b316d6) (w 0x237447480470312 0x2844738043003a 0x1b3c1b1805c8167 0x17602380df0086)) (q (w 0x1a12088cb6b07a1 0x84c367805d0c5a 0x2134402804701be 0x238c0f1889280bb) (w 0x28b44138acf10f2 0x23a4088884d00ba 0x28447382130086 0x237446f85590166))) (q (q (w 0x176050801d11d2 0x121c16d873f0afd 0x1234059804700ba 0x5a45e7405d808e) (w 0x4cc6d040a182c2 0x121c04e40b38e8a 0x28473c82dd0166 0x1740728355008e)) (q (w 0x3ec03e8006813b 0xaec3ee8bcf15c2 0x1740728355013a 0x11a04ec047091a) (w 0x11b404d40b3891a 0x3ec7928a110137 0x2f0c7a281f5036a 0x97c04e80b30a66)))) (q (q (q (w 0x26f204ec05d06aa 0x2842059cbc303ea 0x1741aa8bf90142 0x466084833e8223) (w 0x28f403e80fd000d 0x153405981110232 0xd54004804701be 0x123404e805d01ca)) (q (w 0x3ec41a405d808e 0x122402e409d8052 0x6d46c24047808e 0x2ce3b188e680bb) (w 0xf6a06fc4d10b79 0xee40f484d51f06 0x37c2d084ef0a1a 0x37fc1f3841d0836))) (q (q (w 0x282c3e580b30b22 0x1b5c427884d163e 0xd4093835911d2 0x18f44d7824d00ba) (w 0xc546fd832b054e 0x1234243866f153a 0x239c2458341008e 0x37e24488dd0426)) (q (w 0x1642072c05b1125 0x3222088c1f509f6 0x241b084210216 0x12240fa800b008e) (w 0x2a744be80df08da 0x297c644410b891a 0x9244d0866709e6 0x12241a0846d0216))))) (q (q (q (q (w 0x121c0fa800b01be 0x2a744be8605062a 0x10c338410b891a 0x3d445c489a1049e) (w 0x2a74085837f1cd2 0x122406f848d03ea 0x297c1c18c8881bf 0x17421084f306c2)) (q (w 0xac146812d008e 0xc24244848b055e 0x12ca02ec48d01be 0x17445140df9cae) (w 0x2f0c07d809a8217 0x106c6ff409b9e8a 0x16f404d8dfb084e 0x4440e284d10162))) (q (q (w 0x2f0c07d80070246 0x1742468f450912 0x2cc04f84f68137 0x1b544268a0b0f96) (w 0x42c31e86e511d2 0x2f0c0618315038a 0x237402e848d1e8a 0x26c24385a10912)) (q (w 0x1644363405d8706 0x26e02e807b03ea 0x257c54e80fd00b1 0x21e204dc09b12fa) (w 0x22ac46d88df00be 0x15ec372405f91b2 0x1ec2a989250dc2 0x17c449409f80ba)))) (q (q (q (w 0x27c02e8213008e 0x17c2ca805880bf 0x6bc46c405980ba 0x1ec46e805900bf) (w 0x26c4a5405980ba 0x17446c405980b2 0x164473805d800a 0x16402e801c80b3)) (q (w 0x2f34218885c80b3 0x224c02f844504c6 0x84c00e807b11ba 0x22ac02c80430382) (w 0x236400288e7008e 0x238c7d2887880bb 0x10c02c889311c2 0x236400288e70426))) (q (q (w 0x121c02e80471156 0x21546bd887e80bb 0x27e6bd885c8137 0x143446f40b191b6) (w 0x30e04280de8167 0x1c3a085c04304ad 0x11c40ef411189ce 0x48e78287f88233)) (q (w 0x2372093c15f02cd 0x165c0cb82290246 0x1430488d90a42 0x224c46f821311ce) (w 0x16402388e311c2 0x3bcc46c412380ba 0x4b602188e7000a 0x13c430880e31abd)))))) (q (q (q (q (q (w 0x1f1450587cb1e0a 0x4b446b8dc10e4e 0x168417788dd1042 0x236c091804311ce) (w 0x237c02c88e100ba 0x239c00288d90912 0x72071c1230086 0x1bea056c0e3015a)) (q (w 0x63c05688dd0ad2 0x11c02c88ab10f2 0x17446d800911d2 0x16bc51340ad81c6) (w 0x224c35b800911d2 0x38c00e800511b2 0x4400e40ad815a 0x30c42e4011815a))) (q (q (w 0x236c2d086b105ca 0x22ac056826300ba 0x235a061c011008e 0x168447088e31d06) (w 0x16402180e391b6 0x30c26a801100ba 0x30c02d88e68187 0x10c5a140c3815a)) (q (w 0x2074473895b0ff2 0x168402d88d900be 0x164061807b11ba 0x2b4131827500ba) (w 0x30e00880471156 0x214412d8ae311d1 0x8a405489950682 0x239c15f804311c6)))) (q (q (q (w 0x238402d88df10f2 0x98c02e805911b6 0x4402388ab015a 0x121c07040118186) (w 0x240088a5f0cba 0x13e027801c808f 0x236a029c0530039 0x9ac4c58c351926)) (q (w 0x16600888c11156 0x300c2a9806f0e55 0x121c02c8777109e 0x14c34082e30e92) (w 0xfc435686b1057a 0x2447484d1009e 0x1446c80111182 0x2ec4734009803a))) (q (q (w 0xb5c27c401d8086 0x2400881fa809f 0x10b4558846e80a7 0x70c03b8493003e) (w 0x90426c80090022 0x2a6330840280bb 0x4c2056c00911bd 0x367a05dc9c50a62)) (q (w 0x27a038c7d700e2 0x24047409f8f8e 0x1ce0398446811f 0x2a403d8925034d) (w 0x2cf446088e90012 0x2362061c0111156 0x1477c8afb0792 0x30e17180c311ce))))) (q (q (q (q (w 0x176473805d0081 0x361c553836517f1 0x2a4039849912be 0x2cf4061819700ba) (w 0x17617180090022 0x61c42787c703b5 0x23a42ac88e318da 0x3040858009015a)) (q (w 0x2f340048011037e 0x15643a8819711ba 0x2b402e819711ba 0x17600888c111d2) (w 0x17ea039cc311635 0xd7c227822d0c56 0xce434186390153 0x4431e866515ee))) (q (q (w 0x3be459e88e305c6 0x306004805d0086 0x4d436f80a90071 0x2242f040a98d06) (w 0x1fe408680df0396 0x22ac2d681b504d6 0x444608cc10dc2 0x37c4cc85d28113)) (q (w 0x22ac2d6826b0ff2 0x2a437181b5092e 0x2d941d683ab0112 0x2b40c38b010182) (w 0x238c00888c111ba 0x2cf400a80431df2 0x1c5428382e30012 0x1d92044c05d04ae)))) (q (q (q (w 0x3304476838b1452 0x1cc04485530346 0x238c59e87150a0e 0x2b400482570086) (w 0x176008805d002a 0x2bec039cbcd1df1 0xb8c66482e300ba 0x236c55288f480bb)) (q (w 0x21143e387e71f7a 0x162044cea11082 0x1d242d080599646 0xaf417082d7003a) (w 0x2a647480110012 0x443a482c500b1 0x1f1c06c405991d2 0x143446d88d71b82))) (q (q (w 0x9d4056819711ba 0x239c00485a111d2 0xb8400e85e48183 0x304061ca0718ee) (w 0x16843f880888183 0x5446e850d0012 0x238a044c8e7015a 0x2b428680d99602)) (q (w 0x236c00485a111ae 0x37e473801511ba 0x1c405d815d0209 0x22406f804705ae) (w 0x30c02e80110182 0x235c11d8c6c808f 0x11e37680468113 0x162060c98b10f1))))))))) (q (q (q (q (q (q (q (q (w 0x2b202cc0090b42 0x3a8204fc8ab013e 0x143446d809f1082 0x16400a88dd1de6) (w 0x121c37680ad11ce 0x28c4023805d0b2e 0x13a023c04709aa 0xb5c12b80431896)) (q (w 0x126425d409f808e 0x17404f8d2700f6 0x3ef40f2409f808e 0x213c42987bb0fce) (w 0x23a42ac88d918da 0x17c056807b11ba 0x30e03d88dd0012 0x30c358898109c9))) (q (q (w 0xb5c023805d0012 0x176023810b013e 0x279a04fc04711b1 0x2374056809f0a12) (w 0x22ac135804700f6 0x27e00888c100ba 0x1d242ac8c470db1 0x9ac46e80ad11d2)) (q (w 0x30e00888c11156 0x26541c281cb0c5d 0x1024065871d0eca 0x13c42d188e30786) (w 0x1c7c3e987e509de 0x4446088ab04d6 0x21e2065c0ad0a12 0x154c57b80df964e)))) (q (q (q (w 0x22ac13580c30196 0x237402180111182 0x17a4629807b04ae 0x2364023809f00ba) (w 0x7045954047808e 0x70406f405d8086 0x9ac02388d91de6 0x27e45580111182)) (q (w 0x312c4308c311671 0x4404f82e10b2e 0x28c204fc4eb0012 0x27e04f88d909aa) (w 0x23843278c291395 0xb5c455874904d6 0x23a42cb83d7057a 0x444608015001e))) (q (q (w 0x2ef2007c0470012 0x19ec2e3839f0992 0x238c74c809b0c0e 0x2b400d805d11c2) (w 0x1447380430382 0x29fc3f5871f102a 0x1c8c392871d132a 0x22ac00888c104d6)) (q (w 0x3c46e809f008e 0x13c2bf405d98a6 0x349c117804b1cba 0x239c021805d05ae) (w 0x237404f849b000a 0x10c053400f801e 0x23040218c21001e 0x235a025c0470022))))) (q (q (q (q (w 0x143466581a301b2 0x239c056801511ba 0x239c002800f11b2 0x25c037404f8096) (w 0x16416b805112ea 0x444738047001e 0x146004804b009e 0x281c51882bd0e11)) (q (w 0x236402780510986 0x1402380111182 0x108a027c04b11ce 0x2405485a1007e) (w 0x239c027801d11d2 0x32201fc0470096 0x103c27784f106d6 0x23042d188e115ba))) (q (q (w 0xcf40fe814f0b42 0x1f8c008829300f2 0x1b0441d878f1412 0x2ec0ae8ad9062a) (w 0x7402082d700e2 0x5446e850d0012 0x13c01f8ed7015a 0xfe023804b11ce)) (q (w 0x332c2c680ab0f89 0x4446080410b42 0x239c027801d007e 0x76004800f0096) (w 0x11c00487f101c5 0x95a01fc01d001e 0xfc00e8043076e 0x238c3038a96803b)))) (q (q (q (w 0x235c46c805f11c2 0x65c007800911ba 0xfc2438047003a 0x70c205801e801f) (w 0x23a00ec00f0012 0x1cc023801d0382 0x74020401f801e 0x7c0218afb11ce)) (q (w 0x394007c00f05c6 0x1aa00ec04311ce 0x444608009001e 0x31fc4fe8b06803f) (w 0x239c68881750d3a 0x21e4471826500b6 0x4446081471126 0xfe39f801d001e))) (q (q (w 0x7405685590111 0xfc77a8cd311d2 0x370439281b08083 0x5446e88db11ae) (w 0xfc77a80ad0082 0x3c44980111182 0x1060078892807f 0x217446c805f0861)) (q (w 0x237402082650012 0x44460803f00f6 0x10462188d68083 0x2b400e88e30d1a) (w 0x236c01f807b11ba 0x121c01fc03f11b2 0x3c083404191b2 0x440ca4043807e)))))) (q (q (q (q (q (w 0xfc00e800f0012 0x126c03d800511ce 0x132456f806b0082 0x44460803f0086) (w 0x3aca01fc00f0012 0x1ec46e85590c8a 0x23a43a48ead015a 0x4400788e3007e)) (q (w 0x1092020c487003a 0x1447380530c0a 0x3c44988d910f2 0x10400a803f1156) (w 0x279a002c4870e02 0x3ab400488d900be 0x2374002800f007e 0x16008848700f6))) (q (q (w 0x18e419c863d01bd 0x140048ead1306 0xfc4558011001e 0x20845a2401f803e) (w 0x224c00888c111ce 0x119c00485a1001e 0x2b4002801d11c6 0x17c3028a968083)) (q (w 0x10429e805311b2 0x237400f800f0012 0x2f3446b4043802a 0xbf2021c01f0086) (w 0x31045b0831703ae 0x3ab423280cd16de 0x213c3e387490146 0x16842d480ef0efe)))) (q (q (q (w 0x21345e688d708ce 0x238c00f800f1126 0x29ac42987e7003a 0x2304004804311d2) (w 0x2b400288db0022 0x2372023c03f1156 0x11c46c84890f1a 0x10c4748bcd11ae)) (q (w 0x236c00e88e3003e 0x2b5c3634043800a 0x3ef419c85070c7a 0x260c40b87e50c72) (w 0x1046d387c90f8e 0xb04474801511ba 0x168444980111182 0x22ac042800f0012))) (q (q (w 0x236c021885d007e 0x238c05683bb000a 0x5c399401d803a 0x19428d83170632) (w 0x5e042866d130e 0x235c00b852311b1 0x10c08b885d003a 0x6a444988db0b42)) (q (w 0xfc4558005003e 0x230400480ad001e 0x267ad80058022 0x127c25080631a99) (w 0x10a4036854e801f 0x170c2dd83e50206 0x11fc26e86c30132 0x642ee82d9002a))))) (q (q (q (q (w 0x7cc1a882588023 0xaec15e8622802f 0x1431e893f056a 0xc2c0d98312803b) (w 0x1eaa01fcf25003f 0xa618781f90052 0x1a52020c00511c9 0x294c02040438892)) (q (w 0x11e7ae88e711b2 0x274449987fb0c25 0xc540978da10c7a 0x5845e7801f0626) (w 0xaec0c480150342 0x141aa82b5057a 0x28943518040803f 0x7476b81251082))) (q (q (w 0xaf400a88dd1b42 0x760578355056a 0x12e6a28beb0439 0x2eac06780430b11) (w 0x38a4057801d14ca 0xaec0cd804b0376 0x761aa82b505a6 0x1f4006809d01b9)) (q (w 0x7c0cd830f003a 0x761aa80150576 0x7e18780290239 0x398416c84bd095d) (w 0x26c4499402986aa 0x227a021c005127e 0x20142f688850fda 0x3d7447286a31056)))) (q (q (q (w 0x12e002863d0cc6 0x1a8c6658b0b1051 0x154c5d584990082 0x3e47c2804b1b42) (w 0x4ac3d589790056 0xa40ea815f00fe 0x28473c82bd007e 0x541aa801d003e)) (q (w 0xc5415e8a128097 0x28473c804b061a 0x541aa801d003e 0x166c7e985cc809f) (w 0x21046d087ef1756 0x222402186bd0c7a 0x284027893f0be2 0x7c01f802903aa))) (q (q (w 0xc3418a801d002a 0x7600283550096 0x7bc46e848d008d 0x2bc1218e79057a) (w 0x5b41238da10d06 0x7400a803706aa 0x540b681ef1296 0x7e00e803706aa)) (q (w 0xc4c00680fb01b9 0xaec3ee82430616 0x5400e8033003e 0x19746ca400d86aa) (w 0x1416488e4803b 0xa640e829a803f 0xa201fc3a902b5 0x9ac46b894f0752))))))) (q (q (q (q (q (q (w 0x10445588c111b6 0x1374705402982e2 0x1f52021c5dd0032 0x3cb406040478bba) (w 0x20ac00484dd008e 0x22ac135881d0eea 0x2684014817108fe 0x197427e8341003a)) (q (w 0x239400e89a11182 0x2632e86e3000a 0x35ac18a8d472019 0xa440be83ca803b) (w 0x224c43c83151ff2 0x217416782d11ad6 0x7615e88ab003a 0xbdc178877f0605))) (q (q (w 0x20ac1c6838505ea 0x1a8453481531b9e 0xdb41f582108053 0xbdc40686eb09ea) (w 0x26541d3870b04e6 0xc7430f87cb103a 0x20ac4188829063e 0x743518a0f1696)) (q (w 0x1b442f4802911b2 0x230446f801511ba 0x237c41088e7092a 0x7633a8009002a) (w 0x3b2014c00911bd 0x212c35f404b8c3e 0x28945058f05170e 0x13e2d086a11056)))) (q (q (q (w 0x13c3028e691295 0x237417788e71042 0x239c4108a99002a 0x2400e865d002a) (w 0x1f6c15c40098052 0x283a027c0051156 0x2eac18a80171846 0x5e32e8da103b2)) (q (w 0x35ac13d804b15d9 0x5c46d8dcf0d42 0x20840048275009e 0x237400e802911ce) (w 0x107c2fd4009802a 0x197436487151a76 0x85422040178c4a 0x34432e8109066e))) (q (q (w 0x18943648e41002e 0x5c00488e4802f 0x259c6df4009800a 0x5e821892d122e) (w 0x178a00ec0050bcd 0x144364029800a 0x13e00289148097 0x24fa028c00511ed)) (q (w 0x1445d4053800a 0x16e00282ec80b3 0xba202ec0051915 0x140014063800a) (w 0x19600286b88007 0x42002c0051ed5 0xad2008c5dd0fb2 0x18946d1803906a6))))) (q (q (q (q (w 0x16ec3128a8a80db 0x115422986910d1e 0x26423f8bf70072 0x1be2ee87d90032) (w 0xd41cf8b5719c9 0x642ee804707c6 0x2ccc0488136808f 0x16a401c81390126)) (q (w 0x1f9c023845b08ea 0x1a84414883314aa 0x45446d81290b42 0x1f6400c806f11be) (w 0x1b447040478bba 0x30ec4ed88c1038e 0x2c24415882911ba 0x11c26b88d90d42))) (q (q (w 0xaf44748b1111ae 0x168446f80331846 0xb3c42e8093095a 0x3a1c15a4033800a) (w 0x24c01a82bd0066 0xce00282cf10ba 0x259c2d084b311b5 0x454037c07f00db)) (q (w 0xaf40028c23056e 0x1c644982cf10ba 0x208435f87c309e1 0x30ec4608df111ba) (w 0x79c4738a0b0f96 0xcc350882b1876 0x4542d088db11be 0x66c44982cf10ba)))) (q (q (q (w 0xce611800500e2 0x1ce0028e87058d 0xad203dcb4911c5 0x1a8441489db00e6) (w 0x4542d082bd0066 0xe444982cf10ba 0x1c46118005033a 0x1ce6f888dc8067)) (q (w 0xf7c1be849f00be 0x278c52a84b1073e 0x135c46c882b1052 0x1a8415e803519ca) (w 0x45446d80190b42 0x66c23a82cf10ba 0x224c611800500e2 0x17c28f40718066))) (q (q (w 0x1ec474801511ba 0x135c46c80710d42 0xaf4019803519ca 0x168446d801911be) (w 0x14167885d022a 0x45403788931846 0x1444982cf10ba 0x17c09f40339846)) (q (w 0x52201ac8df11b2 0x12cc03f803509ae 0x278c52a87e716ee 0x20ac4148833145a) (w 0x177446e88e30d42 0x236c2d080330006 0x1415e81150032 0x224c167885d1846)))))) (q (q (q (q (q (w 0x236c2d08aa48007 0xce350882914aa 0xca01ac50511b9 0x21746118005022a) (w 0x224c00188d7059e 0xce08a88da8007 0x36c42b98cfd14a1 0x1be4ed83ad178e)) (q (w 0x1bc4748e791809 0xa6415e86a11052 0x236c470819d044e 0x224c167885d022a) (w 0x2d02037c0051846 0x1be470806f12ca 0x2e8415983411761 0x67415e8f0311d2))) (q (q (w 0xa038c0051846 0x72203dc0050b7e 0x2bc08d4089899e 0x24620b84cc811f) (w 0x13fa00ac0150441 0x5c02940938a7e 0x14e4e082a0802f 0x237204bc3fd11b9)) (q (w 0xfdc46e409b8802 0x27e29688dc813b 0x2372050c52f11b9 0x14d446e40a78aee) (w 0x2ae06b88dc8153 0x2372056c0d511b9 0x3dbc46e40bb8a6e 0x30e27580dc8183)))) (q (q (q (w 0x1672003c4eb000d 0xea424e40cb89d6 0x3562af816a81a3 0x912012c0210049) (w 0x2384770803903e6 0x38bc23c847311ce 0x29dc1be83dd1436 0x99413b82791182)) (q (w 0x137415e80190132 0x1a844158a2d11b2 0x224c167885d073e 0x373c0028c230006) (w 0x9dc6e740d791c6 0x3661be889313a6 0x1234255817b1df9 0x6144748a270a76))) (q (q (w 0xe40ce806f00f6 0x22406c83dd08e6 0x264471839f01ae 0x137415e8c230032) (w 0xc44982cf10ba 0x28cc471406f800a 0x2260d588e880f7 0xf7422a80d780f6)) (q (w 0x389c47040d988e6 0x238c06b863d0cce 0x35c03d88e881af 0x26401c80d906fa) (w 0x1bc03884dd0032 0x308c0028003057a 0x1be44982cf10ba 0x174431e86450111))))) (q (q (q (q (w 0x238c3508831132a 0xca038c003000a 0x1bc46b80710752 0xb3c42e8c23000a) (w 0x33e446d406f9126 0x1c61cf81151276 0x175a03dc0af1809 0x47c0c6865903d6)) (q (w 0x23a45528b691b02 0x26544ed8a5500f6 0x1a8441888290f46 0x1c402e86750b3e) (w 0x224c167885d00de 0x17600180051846 0x1fc2c781451819 0x295457284b511c2))) (q (q (w 0x1a844188829132a 0x115442e84dd00e2 0x23a442e893b089a 0x11fc70580470022) (w 0x235c2ee801909ba 0x1bc15e84ad00ba 0x308c44982cf10ba 0x21740198003000a)) (q (w 0x224c0028c23059e 0x1a84289882c8023 0x20ac07f88288067 0x1bbc0c886f6808f) (w 0x1761d787970f36 0x174a037c0d310b9 0xc0432986eb02b2 0x37041d683ab103a)))) (q (q (q (w 0x183c2aa813d0e16 0x36fc04088e10c1a 0x20ac33a80691b4e 0x20a452a8831132a) (w 0x237c35088330fce 0x6dc1bd407190ba 0x1fc7cc82b7016e 0x295425084b300ae)) (q (w 0xb54415882913c6 0x13c413880c880f7 0x2c52040c7cb103a 0x1a82044c3ab070a) (w 0x141c2a9850100f6 0x1b2408981091a96 0x2a4204cc6050d8e 0x9cc3e584ef187e))) (q (q (w 0x1a846e7882b04e2 0x240c46289010c1e 0x154c06385070132 0x18143ef81130d8e) (w 0x135c1fd409980d2 0x5943c1801713a6 0x20442498077043e 0xe14040401780d2)) (q (w 0x1a8453480819056 0x234c49a860f0c1a 0x3b5c4968555001a 0x5c484850900d2) (w 0x1c404c800d125a 0x231a00bced700d2 0xcb43508a690102 0x1b2447e84b90aa6)))))))) (q (q (q (q (q (w 0x183430787df0226 0x1a400b8911122e 0x1e2a00bced70c0a 0x330c148829505a6) (w 0x1c61968e03142a 0x20618884a7024d 0x26608980cf1b55 0x22a05bc2330231)) (q (w 0x284735408b8752 0x136061804c818f 0x972061c6051b95 0x1a5c348821b0bba) (w 0x198c74340c988fe 0x1eca067c6e50356 0x234a06bc4690de6 0xf0206cc8bd001a))) (q (q (w 0x8ac01340dd8aaa 0x5dc3e58805102e 0x2aa4415883102de 0x43a013c6a11c5e) (w 0x20a44ed85590a1a 0x386326864a81bf 0x30204dc09b0bf5 0x26e056809b181e)) (q (w 0x275a060c0970c01 0x6b42e440e38c8e 0x3963f78a250e3e 0x7c2058f2d0081) (w 0x102c0cd857e81db 0xffa077c487091a 0xa3c03c802f0302 0xaf469d88110522)))) (q (q (q (w 0xffa03cc04101da 0x3b415e80f981de 0x12ac21583e081f7 0x2bb2081c07709a6) (w 0x257c5c44105847a 0x27344748e87020a 0xadc159807f0682 0x5940158cd31996)) (q (w 0xb4724878b0082 0x3b403c82bd0926 0xb61ca861c8057 0xaf407787df0055) (w 0x3b402080f901da 0xdd46e9402b857a 0x20145df8e0280f3 0xb603b802c81db))) (q (q (w 0x3e65008da9121d 0x41626980790955 0x238446d8dc311c5 0x20a44ed88e9020f) (w 0x3d5c6e741098d52 0x43625486ca8217 0x3ba058c0b111bd 0x295405840ef85a6)) (q (w 0x2c645586a91052 0x8c2084c10919a5 0x34ec2a18335099e 0x4566d488da821f) (w 0x1aa441489db11d2 0x10401584870e92 0x45e0868cd3065a 0x43c69284c10ce5))))) (q (w 0xac1f086ed084e 0x34ec2a183350082 0x2c208cc7df021a 0x1040158069090e) (w 0x12c208bc119022e 0x23ec48c83a50ace 0x1aa44148a5502ae 0x233)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,123157382897721),(2,12215287865),(3,734173611150237787),(4,17114734827),(6,1148556459149582519),(7,102762089250983202271731730),(8,12080586809),(9,215511863255070),(10,9408686257138436579481),(11,5172611206760537064070816774168685),(14,15638003880),(15,12215058489),(18,13578406981847363199015),(19,2454451369135675786965703440531509),(20,16108036264),(21,139102516584505),(22,8117526771866264838297),(24,1711436583582261277),(25,563016481123295317),(26,999920077112557658),(29,1058458625998340115),(30,1769950939722211349),(31,544983388567044151),(32,120),(33,596755108909049940925824180377),(35,113945317268822605552902172),(36,13134568215973757943826),(37,10201530392),(38,5977456734395329323099),(39,14362280022),(40,13422755912),(41,227053849206807),(42,9335137992517187444937),(44,12214796342),(45,101716906541208),(46,7261382438550959645803479371595794),(47,123159530152027),(48,93091900048575592447320089),(49,7859159752197920850084),(50,72543223927744803563176088),(51,382843905034723349),(52,2089050),(53,1144037462735388731),(54,123159664599062),(55,871613156422731862478621958165),(56,76472380365899293970047128),(57,1327194),(60,15906439365),(61,62643581430508517164387591958544703573),(62,1148549862079586459),(64,1053945679448416410),(65,26297014565956549695709207),(67,1349348910087496533835339518682737834075635735),(68,423388948346871875),(69,47833655164950),(70,954852741670437013),(71,1148557008301416631),(72,14499703851817747701829),(73,1139534415280054432),(75,129206375243866),(76,77077913385041610361233591),(77,72846562344939210748944474),(78,113813212455002),(79,123709890863194),(80,139103322218586),(83,123710025097306),(84,139103053652058),(85,102815008776282),(86,102814874558554),(87,140203907621051),(88,67707741924621484657696824),(89,123153691680859),(90,140203706212539),(91,23576378033471526839533598),(92,1720477872932511838),(93,139103053258842),(94,1697926885017354271),(95,12765628835850292469837),(96,1062978718434410586),(97,139103322153069),(98,1148549312391405783),(99,9335115474516701519962),(100,72846562344933714130608302),(101,9371950409822925733979),(102,1540284404713578527),(103,1148550411231936695),(104,1697904893173882921),(105,871613154393567495822409670677),(106,13909417057455664980053),(107,237708971168674597678637924370),(108,9408974513349151113270),(109,108201738862866473240772638),(110,32705024220257642768108135084842449489463422951447),(111,13909417057455665012760),(112,1765480880501809182),(113,196820165320777),(114,231455318704181),(116,7017946483096804039786753329315858),(118,1032518464332702795214504181867),(119,117110270763177),(121,1139543211171561523),(123,9408897946663968497839),(124,14094321396286896169022),(125,959366236633767993),(127,1032566818413652503533994860572),(129,76472860116367494367060121),(130,71637156837908977332461716),(131,14094393464881889140827),(132,76775645036644308022665272),(133,12214804539),(134,139102516641973),(135,76472860084835698831958168),(136,2804202367019250974748),(137,140203907596471),(138,1720492713923272766),(139,1139527815928389784),(140,628938224867565189476848885816),(146,1711491012092592219),(160,68010268698602297288630432),(165,140203907621047),(166,1032557458388221129003198824476),(168,8120623157),(171,4686017992405652463672),(185,2804202359321729925138),(188,140203907539127),(193,72544293987514917947080876),(197,1711554783766814749),(201,107603733011616026225615013),(207,76775054646241862454919289),(213,140203706294455),(218,140203773485214),(220,140203706294459),(229,196820165124143),(230,139104395894971),(231,14020660535081114017878),(232,743160466217926712),(233,72846340749793457857699976),(238,1697919189308497962),(240,12618144953603627343897),(248,9335133493865227919517),(251,210015244181551),(255,2877975834164675797022),(257,139103993340085),(259,1787965339506991138),(260,959370086871015577),(262,107603031922717144818294820),(268,108211995995729174196838473),(273,139103322153133),(274,1878102211830652996),(277,233653805088815),(283,9372008968161745920170),(286,16108044397),(287,596759038582118532718156832943),(296,16913350765),(297,544988887333380116),(318,563016481055899684),(322,4464382312605236477972),(325,1720444882751307807),(335,1860056471401324599),(338,900786453511757909),(348,66524212027445),(353,8855491066420986871864),(377,186923084324941),(383,767599599042507517036168462398),(401,563016479579480093),(402,2804179850670448672796),(413,14228742341),(423,1711496516294647893),(432,139651869827254),(433,131957302050973),(435,9371792768990950310058),(436,118789505945952442181124114),(441,13624737989),(443,68725651447885),(455,1080987064260730976),(461,563009331613106212),(462,1008908583192756275),(465,963872586918969395),(467,27716444195),(481,12987016787981905911887),(483,12483739769),(487,4612231004014105788445),(490,1144052859925168224),(496,139104060448949),(506,71636972352453841727545492),(511,92369178271801),(517,117110136447129),(520,3210053254638662336535),(524,4464494909192990515237),(537,66526158331924),(538,1657386792527847503),(539,945824577541238800366258470942),(559,64987585052535419571470487),(565,196821104910415),(577,837769598329626680),(582,1745058),(585,959367338091905177),(587,855784546662342809),(593,140200350539935),(603,1013428127551529110),(613,23891517517),(628,121504424468540),(641,1148531167026667686),(660,29017651170518961221894172),(665,9408911463508352622755),(668,123709890928812),(686,9335133493865227960500),(693,1540281106178498585),(696,1860056472676393039),(698,29017724957496355705962526),(713,70125556787483129102762137),(720,15034138719),(728,1039908021006601602767564234804),(729,1148537212796895384),(731,139103993340091),(735,140203504967863),(743,8670811988390464225443),(759,7158160958848528326809),(761,1657521483037900879),(763,213312839983132),(791,32039412254177979615526942),(792,8458710699116307488812897407320092),(801,9408852908468268810400),(811,210030746918991),(815,117580653940344504654872601),(821,4464526443736432091161),(825,8855491115354556407864),(835,9408924959464767217833),(844,116556621914203),(865,140202833862830),(870,1139540463198052540),(884,138552692940891),(887,216058464321554),(890,220457182003228),(897,27984830499),(901,213310356422684),(902,216059135492124),(903,217708402933788),(904,220457316237342),(906,139103993299125),(907,213860246470686),(916,27505239355246035083657239),(918,824258248618221589),(919,23576045938027306682605586),(922,229252402700327),(926,196819964059721),(932,139650460467263),(943,9372022453122037629098),(948,3416373),(951,1139539912032690332),(958,14020088505349865627685),(960,1067474619869798548),(962,6247289200000490015721345511735332),(965,11476992165),(970,1878069771674419253),(972,6896328777757587974243245244186668),(977,3481929),(980,3219787),(983,1720563082667417631),(991,1878069770197835800),(992,68010268680585699822969026),(997,3416411),(999,3219805),(1000,3136257270044453732370),(1003,828761848514101396),(1007,139104395894965),(1011,3514721),(1015,3449189),(1017,1761493),(1019,208915598319661),(1026,3416427),(1028,8892344075504248758444),(1032,959370087005331609),(1035,3481969),(1038,3416114),(1054,563016481123041336),(1165,846777347407585433),(1181,8892344063958369771673),(1186,31608786783903552322944493797692688067226759446546),(1188,846776796510625849),(1189,1761442),(1191,8120631346),(1193,106398016348958336945397837),(1194,215509513912350),(1199,139104127639708),(1205,3383607),(1206,1071985918360404155),(1207,208915598368813),(1214,1139541013624758459),(1216,140203504885943),(1218,64684172749256380901654578),(1220,1080992565644075062),(1226,3481959),(1232,140201558532283),(1236,855786745282977946),(1242,1630365194897940522),(1243,1071985917487964323),(1244,210015244501039),(1252,188022595969103),(1256,66527835914278),(1257,8120729636),(1260,8121073734),(1261,3383679),(1262,4686017980310755983416),(1265,3416405),(1266,17047617661),(1274,563016480385097788),(1276,27918278712),(1279,544968543952085028),(1285,3416445),(1287,563016480049299512),(1292,227057674674255),(1296,968378385771700377),(1297,995364245246672952),(1298,3449209),(1301,139104396091548),(1302,3416421),(1303,572023680512278584),(1308,69827109437502),(1311,196821105123366),(1312,196821105123398),(1315,1139542662825025693),(1318,12765583798754507153434),(1319,970660447901479771122325479470),(1320,2877975834164675854366),(1322,3383639),(1332,66526628192324),(1334,12986944727639021772832),(1336,69827109306430),(1337,3407993),(1338,3121273),(1343,3383346),(1358,1058449279075770522),(1361,101167217778845),(1364,8121057348),(1365,195720318197833),(1368,1135028614817333413),(1373,131949784932444),(1375,195720653922372),(1377,208915598762044),(1379,195720318197837),(1384,8892344075504718618825),(1389,1148521271623344298),(1398,8121057316),(1399,123153825914971),(1406,1720444884228071518),(1412,572023679639838805),(1416,66526762426441),(1426,139103322218668),(1437,139104395993269),(1444,69827109462110),(1445,563016481123303480),(1446,15385070996816761626652),(1454,8301940156211544694937),(1456,2877899259225504448536),(1457,737366),(1461,14094370921041806483550),(1468,115464517409318824833572937),(1471,1071985918360535210),(1473,1657393389933281360),(1474,13577312605488510771273),(1476,129758144356522),(1479,195720653414436),(1483,1139543212782231701),(1488,16107167855),(1492,1076469725167837367),(1499,131949516382244),(1505,1058450378654703779),(1509,1711436585126076507),(1511,855787295844130979),(1519,1540300897656692806),(1526,1139539911093215405),(1527,132507057873052),(1539,1720477324451766366),(1544,131403384914083),(1547,819747501359702073),(1554,139104395993275),(1557,25300525109),(1558,8120655925),(1564,186923486978125),(1575,1270046982970499095),(1578,567647814427719473427233439740743408386066),(1582,25703178295),(1585,38386272807148185243189276),(1586,195721458720809),(1590,210022828073054),(1597,1720444882952609823),(1600,1531277205727518793),(1616,131957099847791),(1618,1603340846676647972),(1619,1540300898059345942),(1629,1531274456545533971),(1630,1531274456545533981),(1633,116558635663509),(1637,1744982),(1639,139653010858079),(1640,1139539913106489500),(1641,1744986),(1652,1540282755446284355),(1653,17047716080),(1659,1711436585461309485),(1662,27716444213),(1663,1761370),(1666,1720444884228071486),(1667,139103322153148),(1668,1603343596932210761),(1670,1720444884227678255),(1674,123710025162926),(1679,210015244476495),(1682,8302025743848535457944),(1684,8744810636617775857818),(1689,8892344074404938457248),(1693,139101912670389),(1694,3210053249690054672402),(1702,3136257265096450080786),(1709,68727597793340),(1717,68727597662268),(1722,27985420365),(1735,1711436583985127484),(1737,1139513522209980564),(1740,27984846867),(1747,1540284404982276118),(1748,1720444882751512638),(1750,1540300897656692758),(1755,66526158290973),(1756,1711436583984922653),(1758,104465886920727),(1759,1540284404982276166),(1760,1540284404982276169),(1765,139104060448981),(1767,991282),(1768,1720444884026613847),(1769,130305551278274),(1771,1540282755446251587),(1789,112162871140533),(1791,1062978718233223331),(1792,1630365194897940554),(1793,1139515171880214698),(1815,66528037658660),(1823,1540300897656692809),(1828,94569275646117),(1829,101167216959525),(1834,210030746918959),(1842,959370086870974617),(1843,103912238424172),(1845,1139540462862295221),(1851,968374537346662553),(1852,1148520721666203814),(1854,27984879671),(1858,131405465313438),(1859,140201558532279),(1865,140203504885967),(1867,855784546662473897),(1869,131956429430987),(1871,16107151469),(1872,208923316428892),(1878,102266796671027),(1888,66524413362231),(1889,8120655927),(1899,15704498285),(1900,132507192090782),(1904,139101912670395),(1908,139104395952309),(1919,4464548965035050205204),(1921,1148519072331587750),(1925,22971509232241996432949276),(1942,100066833408057),(1954,1058450378587398298),(1963,12214296627),(1964,206720401080441),(1970,138552223965370),(1996,824258248618221716),(2001,121508182917277),(2015,208922913775708),(2023,195728774242372),(2025,8228211731660604350630),(2044,846777347407683748),(2083,8265096218102433816648),(2089,1720477324451766382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2451806 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2f7c1d383a10105 0x236c2b88d0d1b5a 0x23a442e88e31182 0x276c52a8cd311ae) (w 0xac24386a91052 0x2cec086832d0082 0x13da087c10d021e 0x20c1b68a7f05f6)) (q (w 0x1f2c52a8dbf1b4e 0x20ac41483a71432 0x168435289dd068a 0x217446f88c111b6) (w 0x43c2438cd311d2 0x43419680410056 0x3a1c7428fd2821f 0x16cc2e085830b0a))) (q (q (w 0x6ac21384871a4a 0x34ec2a1833507c2 0x37430c80868237 0x15ac4e48dc10756) (w 0x29543f38dbf1b4e 0x20a441983a7132a 0x168447186a51062 0x217446f88c111b6)) (q (w 0xcb4020802b0936 0x1f7c0348d3b080e 0x43408b810f0236 0x3b0c46a402b890e) (w 0x40c0154087917e 0x3760868d3b0a86 0x235c06e85a11621 0xac3f9802d11b6)))) (q (q (q (w 0x43469d85430082 0x2de05b89b48057 0x41c45382b9117d 0x3d6441489db000a) (w 0x334c015848701bb 0xd045e1848c8207 0x23a408a8749022a 0x20a44ed810319a6)) (q (w 0x41e01580050d4a 0x1ea44a2803b0bf5 0x18f411c80e116d6 0x17a46e885690f5e) (w 0x46446d840705de 0x3b844be811511c6 0x3863a481148077 0x276c41587cb0076))) (q (q (w 0x14352882914aa 0x40c669810711d2 0xee02084870056 0x25ac17f811519a5) (w 0x14352882913b6 0x121c02087490056 0x334a01dc03b184a 0x2daa06ec02b01ba)) (q (w 0x40e665848d0ad2 0x334c4ed80dd01c2 0x121c4748f591052 0x40436540dd8082) (w 0x37423f8d250b8a 0xee29d803b099e 0x37601580050211 0x231a070c10319a5))))) (q (q (q (q (w 0x334c6d488b11cfa 0x20ac06e80e10e92 0x14351882913b6 0x10424388e90056) (w 0x1b3418a828481bb 0x1402b80751456 0x1d6612802b1d5a 0x1d425580790d8d)) (q (w 0x334c269853b130a 0x21c0158c251d5a 0x37461287490076 0x1b1a03ac041090e) (w 0x11fc2e281451456 0xec269807501ba 0x3044321403b8a76 0x59424681b90b66))) (q (q (w 0x109c69288ab13fe 0x88c31b855d06c6 0xac449853b0d8e 0x1d601d8d07062a) (w 0x1b0c00389a11351 0x24c2dd81430b06 0x18dc2ae8363084e 0x1b1c11180690056)) (q (w 0x1d424684d30a76 0x25f4241403b8076 0xac68380050076 0x22a01dc53b0d8e) (w 0x12c042889304c6 0x102025c04f00a2 0x144a7403b8076 0x1601d802b01e6)))) (q (q (q (w 0x13e29d81050d8d 0x13c002804b00b1 0x121c01d8b970056 0x1629d86c71a0e) (w 0x40400284cf1a65 0x341c363803b1456 0x15a463640058a76 0x1a8441489db11d2)) (q (w 0xee0208cd31996 0x14ec3658b971b95 0x28b406185c68097 0x20a027c6a51056) (w 0x15a46d68dd71372 0x29544ed8a19009e 0x217447486a51052 0x53c0158ccb0022))) (q (q (w 0x13e0208cd3091a 0x1234363804b07e9 0xec02784d30a76 0xdc22b80c88097) (w 0x50c51580cb0d9a 0x15423f85c5028a 0x12c66984d30a76 0xde243803b009e)) (q (w 0x88c36385bf0305 0xdc0a58d07011e 0x16015853b000a 0xde04d80ab1db1) (w 0x1e2444982b90699 0x3e44dc87af0e22 0x20a44ed8a551432 0xac0018ccb0d4a)))))) (q (q (q (q (q (w 0xbbc0028487199e 0xee474804119a6 0x6000836d01d1 0x437780451039) (w 0x1ebc5ef84b312aa 0x295450c89b90db2 0x20ac41487cb13b6 0x53c0018ccb0d4a)) (q (w 0x36f2000ccd3091a 0x301c25983410336 0x20a44ed8a550db2 0x332c00086a500d6) (w 0x104667848d0006 0x23a401d802b000a 0x22dc4c480268003 0xee0e58410804f))) (q (q (w 0x73401580030ce5 0x1160208005090e 0x28b44ca821911ad 0x332c351882b1062) (w 0x7d4002802b0006 0x116020848d008a 0xc4c198807d000d 0xd5415d8161179e)) (q (w 0x544013404b80d2 0x224c24d88e30096 0x369c03f80450776 0x1a40e6848d11be) (w 0x20a452a8ccb0002 0x1401580030d4a 0xec45540278082 0x26540a788e300da)))) (q (q (q (w 0xc35281cd1062 0x12340028ccb090e 0x14c45a403b8056 0x1a401d8dbf096a) (w 0xc352882914aa 0x40028ccb0056 0x16c01485928077 0xaec15a8e9b0336)) (q (w 0x4ac1dc83951bfe 0x6d43338ee112fa 0xd542998adb1e8a 0x7d400581cd0056) (w 0x121c00080050076 0x1040138045091a 0x224c61688c08003 0x1040158001000b))) (q (q (w 0x9e71f890e8003 0x34a2015c267040d 0x2da01dc08d1986 0x341432084350242) (w 0x446c404595fa 0x13e51080708097 0x238447182a50095 0x145433540518082)) (q (w 0x1ca029c56d18c6 0x2de45174055936e 0x1cc0568a9c80b3 0x15404b8ee1005e) (w 0xd840fa8b7e80ab 0x334202dc96d1296 0x1ae19680711236 0x20a44ed8ba10dad))))) (q (q (q (q (w 0x16c46d40758d42 0x22ac31e86d3053e 0x167c071857480b7 0x19f41028ca480f3) (w 0x1c5c385807d8bee 0x1e4179856d1b6e 0xd2c02d86d50e7a 0x278c51688ab0692)) (q (w 0x20c44ca88171056 0xe2c350882913b6 0x1d400088d911c6 0x294411a8a3e80b7) (w 0x2e8436a80590242 0x2fb4592806b0022 0x1e8c177805b0532 0x20a44ed8831132a))) (q (q (w 0x446c88e30d42 0xf202cc0750682 0x33a42598433074e 0x17dc5c2403d94aa) (w 0x36dc38b87cf0a56 0x15c424f8dd1149e 0x20c440b882b13c6 0x20a44ed8d0d0716)) (q (w 0x1f4631405b8d42 0xbcc2b68db70e2e 0x2e8436a805b16c6 0x1644608d0d068e) (w 0x167c35b838b00ea 0x205c41589e3145a 0x1a8441489db1062 0x235c00088d911c6)))) (q (q (q (w 0x14602088e900a2 0x20aa02ccca11471 0x164350834101da 0x23a465088e111c6) (w 0xb7c01d405b8082 0xee1968d93051e 0x201c40a884f0089 0x2edc133817701ca)) (q (w 0x238c47088931b9e 0x8f4177804111d2 0xbe40ee404580b6 0x1646e788c10d42) (w 0x11447188e10c82 0x152022c8e90082 0xc4202ac0c70c5a 0x15466885f5015a))) (q (q (w 0x15619680a1018e 0x1b5c3d7815103fd 0x4444989d108d6 0x29545d08dd100aa) (w 0x20c4414899513b6 0xbbc02288db0d42 0x1c342fb8ac680ab 0x10202cc9550e2e)) (q (w 0x9cc6e7405580aa 0x34343d785d11a7a 0x26544ed8a55074e 0x230435088311052) (w 0x1545d088e311b6 0x64c7fc40558082 0x604592405b865a 0x15602a88e880d7))))))) (q (q (q (q (q (q (w 0x116422f833b00c9 0x11cc1d98095055a 0xd4c1a88039096e 0xd4468a4039809e) (w 0xf8a01cc04f0072 0xa400d867108e6 0x16c01c8e7706a2 0x23a200dc4c5009e)) (q (w 0x1cd451f40299742 0x238c45580290dae 0x276c41889951056 0xa647486a31052) (w 0x1b5c36a812103fd 0x276c1778cff02ae 0x217202dc6a31052 0x16404a802300a6))) (q (q (w 0x154c1a384bf0aea 0x343463686d70cae 0x941cf805b1182 0xa645d08a41147e) (w 0x276c46c88e90052 0x20a45168817132a 0x4351882b1062 0x15426284ad0b3e)) (q (w 0xa3a011c8e300a2 0x961968e6b00d6 0x12fc3f782b10035 0xd4436b8d15109e) (w 0x13c01c83411752 0x3174829401b898a 0x257c5d080251182 0x22ac00f8f2d16ba)))) (q (q (q (w 0x172012c011057a 0x9cc1128995070a 0x20ac418843f0ade 0x1a845a489d91b9e) (w 0x33fc5d0801b1182 0x23644748011004a 0x44718023057a 0x11402a84ad0776)) (q (w 0x32f200dc04100a2 0xac38740238a2a 0x2cec6128004804b 0x1b22002c0410036) (w 0x2a43b7401b865a 0x2942014c7150176 0x373c14e823504ca 0x276c2b285630dae))) (q (q (w 0x20c44ca8a3f1052 0xc4498a2f0d42 0x238c5d08b090052 0x23a400088d911be) (w 0xa60208045000a 0x2bbc67f80050b41 0xa7c5b1402b800a 0xac35088ab1052)) (q (w 0x10dc05285a88073 0x9c401e872f06d2 0x30e44aa8a5104e6 0x1ebc65384b1103a) (w 0x276c4dc8a5513c6 0x1b5432a803d96c6 0x20cc4ed87e70db2 0xa433a882b1052))))) (q (q (q (q (w 0x237c00088d90056 0xe414c88e1000a 0x2f421b40458d42 0x17c05f8c810b46) (w 0x26e446c88df11c2 0x278c3e589db0fce 0x441588291066 0xac0148675000a)) (q (w 0x10447486a1008a 0x11628d89528057 0x168201cc03911d1 0x23a4538804f99fe) (w 0x13c01e4051800a 0x236414c867500a2 0x195c41987e71056 0x20a44ed8831132a))) (q (q (w 0x1446f80010d42 0x10401c802911d2 0x347c1b5862e8053 0x11424f84ef1372) (w 0x278c3e589db0fce 0x20ac4148833017a 0x237c02f86a10ab2 0x17a4002800111b2)) (q (w 0x10447480290056 0xd64003804c800b 0x85c3c08e030622 0x1a419686cb164a) (w 0x291c1e3800787c2 0x3e62014c0051676 0x2bb402b886b02ca 0x145413984a1001e)))) (q (q (q (w 0x24c407f881d0042 0xae03489e3074e 0x9cc1c283ed01ad 0x373c6848abf1c02) (w 0xbcc015867b11c2 0x278c4028817074e 0x20ac4188829145a 0x18f403488d90d42)) (q (w 0x1c46080290356 0x2cec2cf8001148e 0x1e00283e10c0a 0x12840b2872d10b9) (w 0x14542e48273001e 0x278c40e83a70042 0x20ac4148047145a 0x1e1018006801f))) (q (q (w 0x39ac0b9803b1105 0x141c28a8d9903e2 0x15c77f84a1116a 0xbcc1968d931292) (w 0xe14717816513c6 0x1a844158a2d157e 0x1403488e30096 0x238446080070002)) (q (w 0x3f404040218216 0xcb400d8a2b1f46 0x6e01083c71dd2 0xcb41aa801500e1) (w 0x3a00ac0050002 0x8f447188c10c7e 0x238403488d90d42 0x1f9c7cc806e801f)))))) (q (q (q (q (q (w 0x20cc0b2805714aa 0x1a8457682531052 0x1a446f88db002e 0x3ba4283804b02f2) (w 0x540008005001e 0x2d2007c0070036 0x5e19684a3036a 0x1c034800100bd)) (q (w 0x72c5b0401b800a 0x28c2d280cd01d6 0x22ac05885a111b6 0x20a452a8831132a) (w 0x1a8441987e70786 0x15c14882bd0036 0x2403488e304a6 0x1c46f8005001e))) (q (q (w 0x1400b832d0096 0x237a00bc3c7001e 0x1ec42d4021800e 0x155453680d30272) (w 0x1f9c4148a55118e 0x20ac4f184a11066 0x13c406987288053 0x168446d806d0b4a)) (q (w 0x5414c80f70052 0x1f9c4148a550f96 0x20ac4f184a11066 0x3c00b80070d42) (w 0x12c00280690036 0x1400789810042 0x3a5a003c041002e 0x3e2c186c31d0e)))) (q (q (q (w 0x12200ac2b9115d 0x29fc13182691312 0x28b44f180150046 0x44353882b1052) (w 0x540578482802b 0x224c00880690002 0x120a00ac007000a 0x1c00880150b6e)) (q (w 0x23c61588c0802b 0x140038893002a 0x10400380110d4e 0x19c67e8784802b) (w 0x3bfc24f8263169a 0xbcc46f805f1156 0x236401187691052 0x1a4352882b13c6))) (q (q (w 0x435b80031126 0x5e0038015000a 0xe8c284808918a9 0x2074132839d04d2) (w 0x5e408980990aa6 0x278c03480230012 0x6e00280071126 0x33f45c780250f09)) (q (w 0x2d343e8838511c6 0x30e465d849f0036 0x12c01188df00be 0x28b44f1876914aa) (w 0x1adc352882b1052 0x1444980690002 0x5c00380150006 0x15ac52840018082))))) (q (q (q (q (w 0x1600088e68007 0x1e35087bf1055 0x9a46a6841913a5 0x282c3fb83231b9e) (w 0x20ac38186a11056 0x2fbc01b40158d52 0xb340304017815a 0x12d406d872f02ea)) (q (w 0x98c1348d3d0c62 0x1da46e787030f5e 0x20ac50587f714aa 0x20a44ed8e550cae) (w 0x6e3508831132a 0x52010c52506ed 0x5644980050022 0x2362011c00119d5))) (q (q (w 0x14a200ac041002a 0x3d42e484cb0416 0x33f413180d8804b 0x44158829103a) (w 0xe0018da88053 0x54243801b11b5 0x5647480051126 0x35d43188c630515)) (q (w 0x6e505896f0cae 0x20ac00d831f079d 0x20a44ed8831132a 0x82c2e4402b8d46) (w 0x1e5201bc6210d7a 0xe6351882b0c2a 0x224c00480290d51 0x1df440e4029802a)))) (q (q (q (w 0x27e45168a0b0b92 0x240148ed71126 0xe44714015802a 0x564498015000a) (w 0xcf2014c0010c75 0x47b240398002 0xf600083d48077 0x2ac2022c0010dd1)) (q (w 0x412840478002 0x12e00081ce8093 0x1b92000c0010019 0x3a4c05a89a1018a) (w 0x13606a88da801b 0x36e2021c47f0085 0x29b200dc01b063e 0x13e5268da7189e))) (q (q (w 0x2402028c57318f5 0x14e5e586bb0a26 0x4602080110029 0xac67f401584ea) (w 0x15600288e91182 0x15e00a87991b1d 0xae460802b19a5 0x1440a6803111b1)) (q (w 0xdc01588c111b6 0x28b4505899513b6 0x1a8c41588311052 0xae00288e900aa) (w 0x54018c0370649 0x3b5c0598b4a80ab 0x4202cc02b00d2 0x288c568405b8816)))))))) (q (q (q (q (q (q (q (w 0x17623f86870d86 0x3e008800f019d 0x22a4463803f1185 0x17e76088aa807f) (w 0x174243800f007e 0xac0048ed700b2 0x59418a8062801f 0x3b5c46685c91586)) (q (w 0x3d5c0088a0b145a 0x1640a5800f103a 0x1a8c415802b0012 0x1a40228b4a801f) (w 0x2476b800f0056 0x1f02007c0050056 0xdc40e986c31012 0x24ec00c868707ca))) (q (q (w 0xb7c23f85dd09ba 0x1a64750403f8022 0x1a8c4158a0b00b3 0x1860598ea080bb) (w 0x1a4351882b1416 0x18e002800f0056 0xa42818b890585 0xb543c5815d062a)) (q (w 0x2044205802d0bde 0x44246800b0926 0x4c2348b828017 0x332c3d8856b1392) (w 0x20a452a8831102e 0x33dc386885d0d46 0x167c00588e31182 0xac03485190a2e)))) (q (q (q (w 0x282c75085070776 0x18c00786a31056 0x4e02f88c08017 0xdd41cb400b8016) (w 0x1dc40884ab0076 0x238a014c01109a6 0x197c46d403b801e 0x205c30a85f30456)) (q (w 0x20a452a8831132a 0x1c2c42e8069090e 0xa401d88c119ee 0x146428b850700c6) (w 0x1a8c4158a0b1d42 0x2c0158069001e 0x174034400b8026 0x14005800f0056))) (q (q (w 0x14e4016802e8017 0x11435d400f8022 0xae07780108027 0x235c01dcaab11b1) (w 0x1765398ed7145a 0x26544ed801b1181 0x20ac41888291416 0x23a4669801b8d42)) (q (w 0x23a400d8cfe80bf 0x1440c5814c8037 0x230446d88d912de 0x26544ed89e31416) (w 0x1a8441588311052 0x1402f801b11d2 0x14653a80528037 0x27c053809d0069))))) (q (q (q (q (w 0x356c7258aec806b 0x3b5c02840538022 0x6c02c806880bf 0x166350882b1416) (w 0x1476b8a750249 0x2401f801b00d2 0x29d4009403f8036 0x238c30a805b0027)) (q (w 0x1400d8069007e 0x2402d805c807f 0xfe01f80050036 0x1401f805b00b1) (w 0x147338810807f 0x6c00480491e5a 0x176008800b007e 0x124002803300d1))) (q (q (w 0x17446c801b0012 0x1a453a80608067 0x1b0c0a040498036 0x2a8c02484d30052) (w 0x11c01c8f030a06 0x20443eb817f1c92 0x6c15e80770926 0xcc0058f2d000a)) (q (w 0x2aea014c011007e 0xcc01488d90a26 0xa600d8069000a 0x3b5c00582bd00a5) (w 0x3ea00dc01b0012 0x164008800b0052 0xc2005c0050036 0x3efc41e84cb01ea)))) (q (q (q (w 0x282c00582ef1dae 0x54351882b145a 0x278c50580568037 0x4420588d88053) (w 0x37ec31380c08067 0x1cc01cc1f5153a 0xfe008800b002e 0x1a844158a0b069e)) (q (w 0x5f42e740478066 0x411a024c0730022 0x28b45058fbf0076 0xee76b86a11056) (w 0x1cc00880170071 0xee01f803a8073 0xdc78581551039 0x28b4012802115da))) (q (q (w 0x20ac5058fbf01ea 0x5476b8d5b0d42 0x11c2cf81a90092 0xd402140218016) (w 0x2d740178cff002e 0x177416f801903a6 0xdf455440178022 0x6426e847f07ca)) (q (w 0x11c00b8ed70bba 0x4446e740178016 0xe2c1c2820b115a 0x356c07a85c7041a) (w 0x282c7df80250a4a 0x356c350882b145a 0x2c01c8ed70b3e 0x140238021002e)))))) (q (q (q (q (q (w 0x6600388d8802f 0x1c48540218146 0x28c0038032805f 0x237a003c005002e) (w 0x1a8446c8cff009a 0x132c018401799a6 0x1aec07a800b05de 0x13a40164033802a)) (q (w 0x2c40883151bf6 0x237a016c0210022 0x3cb405186a301be 0x23a40038017005a) (w 0x5c669803a802f 0x1f5c0ae819e805b 0x4403b82d50926 0x14343f98026806b))) (q (q (w 0x1d7c1b0823e804f 0x39943c5830b06ce 0x235c0138a0f062a 0x1a844148a550016) (w 0x7401680351e5a 0x760088007002e 0x22fc06884871231 0x1a8400e888d11f6)) (q (w 0x640038017006a 0xc200bc0a3005a 0x28b4505800b05de 0x3b5c6ad86a11056) (w 0x3d40128525002a 0x2c01c8ed71ab6 0x1a844158a2d0b3e 0x6401c8fbe8033)))) (q (q (q (w 0x1a844158a0b0016 0x3b5c0194019802e 0x2c01c8ed7107a 0x1a944158a0b145a) (w 0xcac007401d9e5a 0x442498811043e 0x5c0058021001f 0x15a405c40258032)) (q (w 0x276c005848d1996 0x23a479686a31052 0x9e00380250032 0x129427a809112a9) (w 0x16c407880e70ade 0x22ac19281f71a3e 0x83c00582ef11b2 0x1f2c4f1861f002a))) (q (q (w 0x2d2c4ed8f2d141e 0x1144158829144a 0x9c0178f2d0d46 0x1c0518019004a) (w 0x180476b839a804b 0x12ac1be83730856 0x87c18a8dfb0a72 0x124c40881650f16)) (q (w 0x44005807709a6 0x1c00c8021004f 0x3f3a00cc025002e 0xdcc1ba8dd31bfe) (w 0x2c255848d06fa 0xb600884d300ee 0xca43c081ed046d 0x4428385391f7e))))) (q (q (q (q (w 0x5c0058077005a 0x1a8c4158a0b145a 0x1c01280191e5a 0x8400e40178022) (w 0x1400b80070032 0x447338208800f 0x2f2c13e8926802f 0x20ac7328a0b02ca)) (q (w 0x3cb441e86a5062a 0x2c0008069002e 0x4400380091dae 0x240348ed700a2) (w 0x2c0578005000e 0xb540084007800e 0x661948010802f 0xc9200ec0770021))) (q (q (w 0x125c0084021802a 0x5600a8f0a804b 0x42016c4930021 0x3994008402f9022) (w 0x1c03489e48023 0xce00389e48063 0xc4019800d00bd 0xd2006c00b090e)) (q (w 0x27d401e403580d2 0xd47248e79000e 0xbc18a801900b6 0x5e0058017005a) (w 0x83c277840d0de9 0x1afc2aa80e70e76 0x12c5e58a4d009e 0x1c00582ef0a1a)))) (q (q (q (w 0x1f2c50588df0033 0x20cc3f38a551056 0x3cb4352882919a6 0x5e006801700b6) (w 0x1f2c52a87e70031 0x20a4419838f1416 0x1c35080511056 0x3600b8031001a)) (q (w 0x9a00bcf2d1695 0x3e006800b001e 0xc2003c0071d3d 0x4e003805b0026) (w 0x1af418a81d10021 0x12ac415837d1416 0x5c79685070d46 0x740098007001e))) (q (q (w 0x1b8a006c00d09a6 0x41aa8025036a 0x3c0228016801f 0x1c00580310066) (w 0x1e002800d0026 0x236c68f8e550005 0x2c17788e910ba 0x217446d81e1000e)) (q (w 0x276c52a800711d2 0x1a844188829132a 0x238a006ccd3090e 0x185476b800d0012) (w 0x540aa8a7e801f 0x146428b85c9006e 0x20a450580691696 0x3d644158a2d003e))))))) (q (q (q (q (w 0x3c0d4802b000e 0x105c014400f801a 0x35ac534882b041e 0x144c00582ef0d42) (w 0x20ac50585130d76 0x149402a40118d42 0x28b45058fbf0a4e 0xbbc3508d5b1056)) (q (w 0x2362009ced70016 0x5e00780158022 0x236200cc023007e 0x3e00c800f0026) (w 0x3e007801700d1 0x4e006801519fd 0x11ac72a81e10005 0x23f44ca89db14aa))) (q (q (w 0x20c441488611216 0x2c17786a10022 0x34009803f000e 0xffc00d40038046) (w 0xe001800f000e 0x1af400582ef00a9 0x146428b80091dae 0x282c51680691696)) (q (w 0x460b86a31056 0x3b5c00780070016 0x674f80030012 0xbbc43c8c650041) (w 0x1af428b85190016 0x282c1ff80011696 0x1c350882b145a 0x140018069001e)))) (w 0x82 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h105 h114 h115 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u51 := (R (R (R Z4096 u32 32) u96 96) u115 115)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3792,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1063 6),Z1895,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z478,Z4039,Z478,Z478⟩,Z1286,(R Z2059 u72 72),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4115,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1452 u61 61),Z2317,Z3339⟩,⟨Z882,(R u50 Z1696 50),Z2415,Z3593⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3839,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),(R u70 Z1941 70),(R u50 Z2771 50)⟩,⟨⟨(R Z526 u67 67),Z4059,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1336,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4137,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1499,Z2343,Z3390⟩,⟨(R (R Z947 u67 67) u115 115),Z1748,Z2437,Z3654⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3876,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1146 71),(R u7 Z1977 7),Z2808⟩,⟨⟨Z579,(R (R Z4077 u32 32) u96 96),Z579,Z579⟩,Z1378,Z2250,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z769,Z4166,Z769,Z769⟩,Z1534,Z2371,Z3488⟩,⟨Z988,(R (R Z1820 u44 44) u52 52),(R Z2485 u128 128),Z3715⟩⟩,⟨⟨⟨Z433,Z4021,Z433,Z433⟩,(R (R Z1215 u72 72) u96 96),Z2022,Z2836⟩,⟨⟨Z633,(R (R Z4097 u32 32) u96 96),Z633,Z633⟩,Z1416,Z2269,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u65 Z830 65),(R Z1582 u96 96),Z2389,Z3545⟩,⟨(R Z1027 u5 5),Z1849,(R (R Z2694 u114 114) u115 115),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3806,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1073 6),(R u6 Z1909 6),Z2755⟩,⟨⟨Z490,Z4045,Z490,Z490⟩,(R Z1294 u58 58),(R u121 (R u105 Z2096 105) 121),Z2891⟩,⟨⟨(R u70 Z679 70),Z4121,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1468,Z2330,Z3353⟩,⟨Z898,(R u50 Z1705 50),Z2420,Z3610⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3858,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1113 7),(R u70 Z1949 70),Z2783⟩,⟨⟨(R Z550 u44 44),Z4063,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1347 u59 59),(R u105 Z2150 105),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4143,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1512,Z2351,Z3422⟩,⟨Z951,(R u51 Z1754 51),(R (R Z2460 u44 44) u64 64),Z3663⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3880,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u71 Z1153 71),(R u71 Z1993 71),(R u51 Z2813 51)⟩,⟨⟨Z590,Z4081,Z590,Z590⟩,Z1385,Z2257,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R (R Z789 u72 72) u96 96),Z1552,Z2377,Z3500⟩,⟨Z998,Z1828,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3721⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4027,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1226 57),(R Z2033 u8 8),Z2847⟩,⟨⟨(R u6 Z642 6),(R (R Z4101 u32 32) u96 96),(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1423 u96 96),Z2273,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u50 Z849 50),(R u1 Z1644 1),Z2394,Z3564⟩,⟨Z1035,Z1860,Z2700,Z3763⟩⟩⟩,⟨⟨⟨⟨Z161,Z3826,Z161,Z161⟩,(R u70 Z1086 70),(R u6 Z1920 6),Z2761⟩,⟨⟨Z503,Z4049,Z503,Z503⟩,(R (R Z1318 u89 89) u122 122),(R u121 (R u105 Z2104 105) 121),(R Z2906 u128 128)⟩,⟨⟨(R u7 Z691 7),Z4127,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1479 u89 89) u125 125),Z2334,Z3376⟩,⟨(R u51 Z911 51),Z1720,Z2427,Z3629⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3862,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1122 7),Z1958,Z2794⟩,⟨⟨Z565,Z4067,Z565,Z565⟩,Z1365,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z729 71),Z4158,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1517,Z2359,Z3437⟩,⟨(R Z975 u52 52),Z1773,Z2466,Z3690⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3884,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1163,(R u71 Z2000 71),(R u51 Z2818 51)⟩,⟨⟨(R Z604 u5 5),Z4087,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1395,Z2261,Z3211⟩,⟨(R u1 Z795 1),Z1571,Z2381,Z3508⟩,⟨Z1002,Z1839,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3735⟩⟩,⟨⟨⟨Z457,Z4031,Z457,Z457⟩,(R u57 Z1234 57),Z2039,(R Z2857 u115 115)⟩,⟨⟨(R u6 Z650 6),Z4105,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1429,(R (R Z2299 u41 41) u61 61),Z3320⟩,⟨Z856,(R u65 Z1670 65),Z2399,Z3570⟩,⟨Z1043,(R Z1874 u5 5),(R (R Z2726 u49 49) u61 61),Z3780⟩⟩⟩,⟨⟨⟨⟨Z187,Z3830,Z187,Z187⟩,(R u70 Z1095 70),(R u6 Z1925 6),(R u50 Z2766 50)⟩,⟨⟨Z519,Z4053,Z519,Z519⟩,Z1322,(R u105 Z2112 105),(R Z2910 u128 128)⟩,⟨⟨(R u7 Z700 7),Z4131,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1487,Z2339,Z3384⟩,⟨Z925,(R (R Z1743 u66 66) u114 114),Z2432,Z3645⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3868,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1130 7),(R u7 Z1971 7),(R Z2804 u114 114)⟩,⟨⟨Z575,Z4073,Z575,Z575⟩,(R Z1373 u123 123),(R u105 Z2197 105),Z3178⟩,⟨⟨Z739,Z4162,Z739,Z739⟩,(R Z1529 u96 96),Z2366,Z3445⟩,⟨Z981,(R (R Z1798 u67 67) u115 115),Z2479,Z3708⟩⟩,⟨⟨⟨Z424,Z4017,Z424,Z424⟩,Z1196,Z2005,(R u51 Z2824 51)⟩,⟨⟨Z625,(R (R Z4091 u32 32) u96 96),Z625,Z625⟩,Z1409,Z2265,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z806 1),Z1576,Z2385,Z3517⟩,⟨Z1013,Z1844,Z2690,Z3746⟩⟩,⟨⟨⟨Z466,(R (R Z4035 u32 32) u96 96),Z466,Z466⟩,Z1272,Z2048,Z2863⟩,⟨⟨(R u70 Z664 70),Z4111,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1439,Z2304,Z3331⟩,⟨(R Z866 u2 2),(R u105 (R u65 Z1681 65) 105),Z2411,Z3577⟩,⟨(R Z1053 u69 69),Z1883,Z2742,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1065 6),(R Z1900 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z481,Z4040,Z481,Z481⟩,(R Z1291 u58 58),(R Z2060 u72 72),Z2886⟩,⟨⟨(R u70 Z674 70),Z4118,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1454 u61 61),(R u105 Z2320 105),Z3341⟩,⟨(R (R Z894 u66 66) u114 114),Z1698,Z2416,Z3598⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3840,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1103 70),(R u70 Z1944 70),Z2777⟩,⟨⟨Z527,Z4060,Z527,Z527⟩,(R Z1344 u59 59),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4138,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1500,Z2345,Z3403⟩,⟨(R (R Z948 u67 67) u115 115),(R u51 Z1749 51),(R (R Z2456 u44 44) u64 64),Z3656⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3877,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1148 71),(R u7 Z1978 7),Z2809⟩,⟨⟨Z580,Z4078,Z580,Z580⟩,Z1379,Z2252,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z772,Z4167,Z772,Z772⟩,Z1547,Z2372,Z3489⟩,⟨Z992,(R (R Z1823 u44 44) u52 52),(R Z2486 u128 128),Z3716⟩⟩,⟨⟨⟨Z434,Z4022,Z434,Z434⟩,(R u57 Z1220 57),Z2023,Z2840⟩,⟨⟨(R u6 Z635 6),(R (R Z4098 u32 32) u96 96),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1417,Z2270,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1583 u96 96),Z2390,Z3546⟩,⟨Z1031,Z1850,(R (R Z2695 u114 114) u115 115),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3817,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1074 6),(R u6 Z1912 6),(R u50 Z2758 50)⟩,⟨⟨Z493,Z4046,Z493,Z493⟩,(R Z1295 u58 58),(R u121 (R u105 Z2098 105) 121),Z2892⟩,⟨⟨Z682,Z4122,Z682,Z682⟩,(R (R Z1476 u89 89) u125 125),Z2331,Z3372⟩,⟨(R u51 Z902 51),(R u50 Z1707 50),Z2422,Z3611⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3859,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),(R u70 Z1950 70),Z2787⟩,⟨⟨(R Z551 u44 44),(R (R Z4064 u32 32) u96 96),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1353,(R Z2169 u122 122),Z3098⟩,⟨⟨(R u71 Z723 71),Z4144,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1513,Z2353,Z3424⟩,⟨Z952,(R u51 Z1760 51),(R (R Z2461 u44 44) u64 64),Z3665⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3881,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1155 71),(R u71 Z1994 71),Z2814⟩,⟨⟨Z596,Z4082,Z596,Z596⟩,Z1389,Z2258,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R (R Z790 u72 72) u96 96),Z1553,Z2378,Z3501⟩,⟨Z999,Z1831,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3722⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4028,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1229 57),(R Z2034 u8 8),(R Z2853 u115 115)⟩,⟨⟨(R u6 Z644 6),Z4102,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1426 u96 96),Z2276,Z3317⟩,⟨Z850,(R u1 Z1647 1),Z2395,Z3566⟩,⟨Z1037,Z1863,(R (R Z2721 u49 49) u61 61),Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3827,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u70 Z1089 70),(R u6 Z1921 6),Z2762⟩,⟨⟨Z506,(R (R Z4050 u32 32) u96 96),Z506,Z506⟩,(R (R Z1319 u89 89) u122 122),(R u121 (R u105 Z2106 105) 121),(R Z2907 u128 128)⟩,⟨⟨(R u7 Z694 7),Z4128,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1480 u89 89) u125 125),Z2335,Z3378⟩,⟨(R u51 Z913 51),Z1721,Z2429,Z3632⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3863,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1124 7),(R u7 Z1965 7),(R Z2800 u114 114)⟩,⟨⟨Z566,Z4068,Z566,Z566⟩,(R (R Z1370 u89 89) u123 123),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z730 71),Z4159,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1525,Z2361,Z3439⟩,⟨(R Z976 u52 52),Z1777,Z2468,Z3691⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3885,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R (R Z1184 u8 8) u32 32),(R u71 Z2002 71),(R u51 Z2819 51)⟩,⟨⟨Z610,Z4088,Z610,Z610⟩,Z1403,Z2262,Z3231⟩,⟨(R u1 Z798 1),Z1572,Z2382,Z3509⟩,⟨Z1003,Z1841,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3737⟩⟩,⟨⟨⟨Z459,Z4032,Z459,Z459⟩,(R u57 Z1235 57),Z2042,(R Z2858 u115 115)⟩,⟨⟨(R u6 Z651 6),Z4108,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1431,(R Z2300 u61 61),Z3321⟩,⟨(R u50 Z858 50),(R u65 Z1673 65),Z2401,Z3572⟩,⟨Z1045,(R Z1875 u5 5),Z2729,Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3833,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1097 70),(R u70 Z1935 70),Z2767⟩,⟨⟨(R Z521 u67 67),Z4054,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1330,Z2117,(R Z2911 u128 128)⟩,⟨⟨(R u7 Z701 7),Z4132,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1488,Z2340,Z3385⟩,⟨Z926,(R (R Z1744 u66 66) u114 114),Z2433,Z3651⟩⟩,⟨⟨⟨Z368,Z3873,Z368,Z368⟩,(R u71 Z1139 71),(R u7 Z1973 7),(R Z2805 u114 114)⟩,⟨⟨Z576,Z4074,Z576,Z576⟩,(R (R Z1374 u89 89) u123 123),(R u105 Z2200 105),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z746,Z4163,Z746,Z746⟩,(R Z1530 u96 96),Z2367,Z3446⟩,⟨Z982,Z1799,(R Z2482 u128 128),Z3710⟩⟩,⟨⟨⟨Z425,Z4018,Z425,Z425⟩,Z1202,Z2011,Z2830⟩,⟨⟨(R Z627 u69 69),(R (R Z4092 u32 32) u96 96),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1410,Z2266,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z809 1),Z1578,Z2386,Z3519⟩,⟨Z1019,Z1846,Z2691,Z3749⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4036,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1274,Z2049,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4112,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1440,(R u105 Z2307 105),Z3333⟩,⟨Z872,(R u105 (R u65 Z1684 65) 105),Z2412,Z3578⟩,⟨(R Z1054 u69 69),Z1884,(R (R Z2747 u113 113) u125 125),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3803,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1069 6),(R Z1901 u69 69),Z2753⟩,⟨⟨Z484,Z4043,Z484,Z484⟩,(R Z1292 u58 58),(R Z2061 u72 72),Z2888⟩,⟨⟨(R u70 Z676 70),Z4119,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,(R Z2326 u125 125),Z3351⟩,⟨(R (R Z896 u66 66) u114 114),(R u50 Z1701 50),Z2418,Z3602⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3841,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1105,(R u70 Z1946 70),Z2781⟩,⟨⟨Z528,Z4061,Z528,Z528⟩,(R Z1345 u59 59),(R (R Z2142 u41 41) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4139,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1502 u32 32),Z2346,Z3410⟩,⟨(R (R Z949 u67 67) u115 115),Z1751,(R (R Z2458 u44 44) u64 64),Z3658⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3878,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1150 71),(R u71 Z1988 71),(R u51 Z2811 51)⟩,⟨⟨Z584,Z4079,Z584,Z584⟩,Z1383,Z2254,Z3204⟩,⟨Z778,Z1549,Z2374,Z3491⟩,⟨Z993,(R (R Z1824 u44 44) u52 52),(R Z2487 u128 128),Z3718⟩⟩,⟨⟨⟨Z437,Z4023,Z437,Z437⟩,(R u57 Z1223 57),Z2025,Z2841⟩,⟨⟨(R u6 Z638 6),(R (R Z4099 u32 32) u96 96),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1421,Z2271,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z845,(R Z1584 u96 96),Z2392,Z3551⟩,⟨Z1032,Z1851,(R (R Z2696 u114 114) u115 115),Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3818,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1076 6),(R u6 Z1915 6),(R u50 Z2759 50)⟩,⟨⟨(R Z495 u3 3),Z4047,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1306,(R u121 (R u105 Z2100 105) 121),Z2897⟩,⟨⟨Z686,Z4123,Z686,Z686⟩,(R (R Z1477 u89 89) u125 125),Z2332,Z3373⟩,⟨(R u51 Z905 51),(R u50 Z1710 50),Z2424,Z3613⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3860,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1118 7),(R u70 Z1951 70),Z2788⟩,⟨⟨Z557,Z4065,Z557,Z557⟩,Z1354,Z2170,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z726 71),Z4145,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1514,Z2357,Z3425⟩,⟨Z954,(R u51 Z1763 51),Z2462,Z3670⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3882,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1156 71),(R u71 Z1997 71),Z2815⟩,⟨⟨Z599,Z4085,Z599,Z599⟩,Z1390,Z2259,(R (R Z3208 u125 125) u128 128)⟩,⟨(R (R Z791 u72 72) u96 96),(R Z1555 u32 32),Z2379,Z3505⟩,⟨Z1000,Z1835,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3724⟩⟩,⟨⟨⟨Z451,Z4029,Z451,Z451⟩,(R u57 Z1231 57),(R Z2035 u8 8),(R Z2854 u115 115)⟩,⟨⟨(R u6 Z647 6),Z4103,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1427 u96 96),Z2278,Z3318⟩,⟨(R u50 Z852 50),(R u1 Z1653 1),Z2396,Z3568⟩,⟨Z1039,Z1866,(R (R Z2722 u49 49) u61 61),Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3828,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1091 70),(R u6 Z1923 6),(R u50 Z2764 50)⟩,⟨⟨Z510,Z4051,Z510,Z510⟩,(R (R Z1320 u89 89) u122 122),(R u121 (R u105 Z2107 105) 121),Z2908⟩,⟨⟨(R u7 Z695 7),Z4129,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,Z2336,Z3380⟩,⟨(R u51 Z916 51),Z1730,Z2430,Z3641⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3864,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1127 7),(R u7 Z1967 7),(R Z2801 u114 114)⟩,⟨⟨Z570,Z4069,Z570,Z570⟩,(R (R Z1371 u89 89) u123 123),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u71 Z732 71),Z4160,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1526,Z2363,Z3441⟩,⟨Z978,(R (R Z1795 u67 67) u115 115),Z2472,Z3696⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z4015,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R (R Z1187 u8 8) u32 32),(R u71 Z2003 71),Z2820⟩,⟨⟨Z616,Z4089,Z616,Z616⟩,Z1404,Z2263,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z800 1),Z1573,Z2383,Z3512⟩,⟨Z1004,Z1842,(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3739⟩⟩,⟨⟨⟨Z460,Z4033,Z460,Z460⟩,Z1269,Z2043,Z2859⟩,⟨⟨(R u6 Z653 6),Z4109,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1433,(R (R Z2301 u41 41) u61 61),Z3327⟩,⟨(R u50 Z860 50),(R u105 (R u65 Z1675 65) 105),Z2404,Z3574⟩,⟨Z1048,(R Z1876 u5 5),Z2730,Z3783⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3835,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1099 70),(R u70 Z1938 70),Z2768⟩,⟨⟨(R Z522 u67 67),Z4055,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1333,Z2135,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z703 7),Z4135,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1490,Z2341,Z3386⟩,⟨Z929,(R (R Z1745 u66 66) u114 114),Z2434,Z3652⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3874,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1142 71),(R u7 Z1974 7),Z2806⟩,⟨⟨Z577,Z4075,Z577,Z577⟩,Z1375,(R u105 Z2209 105),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z752,Z4164,Z752,Z752⟩,(R Z1531 u96 96),Z2368,Z3469⟩,⟨Z986,Z1800,Z2483,Z3712⟩⟩,⟨⟨⟨Z428,(R (R Z4019 u32 32) u96 96),Z428,Z428⟩,(R (R Z1210 u72 72) u96 96),Z2016,Z2834⟩,⟨⟨(R Z628 u69 69),(R (R Z4093 u32 32) u96 96),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1411,Z2267,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u65 Z821 65),Z1579,Z2387,Z3521⟩,⟨Z1022,Z1847,Z2692,Z3756⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4037,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1275,Z2051,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4113,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1450 u61 61),(R u105 Z2309 105),Z3335⟩,⟨Z873,Z1693,Z2413,Z3579⟩,⟨Z1057,Z1886,(R (R Z2748 u113 113) u125 125),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3805,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1071 6),Z1905,(R u50 Z2754 50)⟩,⟨⟨Z487,Z4044,Z487,Z487⟩,(R Z1293 u58 58),(R u121 (R u105 Z2093 105) 121),Z2889⟩,⟨⟨(R u70 Z677 70),Z4120,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,Z2329,Z3352⟩,⟨(R (R Z897 u66 66) u114 114),Z1704,Z2419,Z3603⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3854,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1110,(R u70 Z1947 70),Z2782⟩,⟨⟨Z529,Z4062,Z529,Z529⟩,(R Z1346 u59 59),(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u71 Z720 71),Z4142,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1505 u32 32),Z2348,Z3417⟩,⟨(R (R Z950 u67 67) u115 115),(R u51 Z1752 51),(R Z2459 u64 64),Z3661⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3879,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1152 71),(R u71 Z1991 71),(R u51 Z2812 51)⟩,⟨⟨Z586,Z4080,Z586,Z586⟩,Z1384,Z2255,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R (R Z786 u72 72) u96 96),Z1550,Z2376,Z3495⟩,⟨Z994,(R (R Z1825 u44 44) u52 52),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3719⟩⟩,⟨⟨⟨Z440,Z4024,Z440,Z440⟩,(R u57 Z1225 57),Z2028,Z2846⟩,⟨⟨(R u6 Z641 6),(R (R Z4100 u32 32) u96 96),(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1422 u96 96),Z2272,(R (R Z3261 u125 125) u128 128)⟩,⟨Z847,(R Z1585 u96 96),Z2393,Z3563⟩,⟨Z1034,Z1852,(R (R Z2697 u114 114) u115 115),Z3762⟩⟩⟩,⟨⟨⟨⟨Z141,Z3823,Z141,Z141⟩,(R u6 Z1077 6),(R u6 Z1918 6),(R u50 Z2760 50)⟩,⟨⟨(R Z496 u3 3),Z4048,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1317 u89 89) u122 122),(R u121 (R u105 Z2102 105) 121),Z2904⟩,⟨⟨(R u7 Z688 7),Z4124,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1478 u125 125),Z2333,Z3375⟩,⟨(R u51 Z907 51),(R Z1715 u2 2),Z2425,Z3620⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3861,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1120 7),Z1952,Z2793⟩,⟨⟨Z559,Z4066,Z559,Z559⟩,Z1356,Z2188,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u71 Z727 71),Z4146,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1516,Z2358,Z3427⟩,⟨(R Z973 u52 52),(R Z1768 u3 3),Z2463,Z3689⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3883,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1158,(R u71 Z1999 71),(R u51 Z2817 51)⟩,⟨⟨(R Z601 u5 5),Z4086,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1391,Z2260,(R (R Z3209 u122 122) u125 125)⟩,⟨Z792,(R Z1558 u32 32),Z2380,Z3506⟩,⟨Z1001,Z1837,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3733⟩⟩,⟨⟨⟨Z453,Z4030,Z453,Z453⟩,(R u57 Z1232 57),Z2038,(R Z2855 u115 115)⟩,⟨⟨(R u6 Z648 6),Z4104,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,(R (R Z2297 u41 41) u61 61),Z3319⟩,⟨(R u50 Z854 50),(R (R Z1661 u41 41) u49 49),Z2398,Z3569⟩,⟨Z1041,Z1869,(R Z2724 u61 61),Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3829,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u70 Z1093 70),(R u6 Z1924 6),(R u50 Z2765 50)⟩,⟨⟨Z516,Z4052,Z516,Z516⟩,(R Z1321 u122 122),(R u121 (R u105 Z2109 105) 121),(R Z2909 u128 128)⟩,⟨⟨(R u7 Z697 7),Z4130,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1486,Z2337,Z3382⟩,⟨(R Z919 u3 3),(R (R Z1742 u66 66) u114 114),Z2431,Z3644⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3866,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1129 7),(R u7 Z1968 7),(R Z2802 u114 114)⟩,⟨⟨Z574,Z4072,Z574,Z574⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2195 u44 44) u59 59),Z3158⟩,⟨⟨Z735,Z4161,Z735,Z735⟩,(R Z1528 u96 96),Z2365,Z3443⟩,⟨Z980,(R (R Z1796 u67 67) u115 115),Z2474,Z3707⟩⟩,⟨⟨⟨Z421,Z4016,Z421,Z421⟩,Z1193,(R u71 Z2004 71),(R u51 Z2823 51)⟩,⟨⟨Z622,(R (R Z4090 u32 32) u96 96),Z622,Z622⟩,Z1405,Z2264,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z804 1),Z1575,Z2384,Z3515⟩,⟨Z1006,Z1843,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3743⟩⟩,⟨⟨⟨Z463,Z4034,Z463,Z463⟩,Z1271,Z2045,Z2862⟩,⟨⟨(R u70 Z661 70),Z4110,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1434,(R (R Z2302 u41 41) u61 61),Z3328⟩,⟨(R u50 Z863 50),(R u65 Z1679 65),Z2410,Z3575⟩,⟨(R Z1051 u69 69),Z1880,Z2736,Z3784⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3837,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1100 70),(R u70 Z1940 70),(R u50 Z2770 50)⟩,⟨⟨(R Z524 u67 67),Z4058,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1334,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3052⟩,⟨⟨(R u7 Z704 7),Z4136,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1491,Z2342,Z3388⟩,⟨Z935,Z1746,Z2435,Z3653⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3875,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1144 71),(R u7 Z1976 7),(R u51 Z2807 51)⟩,⟨⟨Z578,Z4076,Z578,Z578⟩,Z1377,(R Z2221 u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4165,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,(R Z1533 u96 96),Z2369,Z3472⟩,⟨Z987,Z1803,(R Z2484 u128 128),Z3713⟩⟩,⟨⟨⟨Z431,Z4020,Z431,Z431⟩,(R (R Z1213 u72 72) u96 96),Z2019,Z2835⟩,⟨⟨(R Z631 u69 69),(R (R Z4094 u32 32) u96 96),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1415,Z2268,Z3257⟩,⟨(R u65 Z824 65),(R Z1581 u96 96),Z2388,Z3524⟩,⟨(R Z1025 u5 5),Z1848,Z2693,Z3757⟩⟩,⟨⟨⟨Z474,Z4038,Z474,Z474⟩,Z1277,Z2054,(R Z2882 u52 52)⟩,⟨⟨(R u70 Z670 70),Z4114,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1451 u61 61),(R u105 Z2315 105),Z3337⟩,⟨Z876,Z1695,Z2414,Z3591⟩,⟨(R u6 Z1060 6),Z1892,(R Z2750 u125 125),Z3791⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
