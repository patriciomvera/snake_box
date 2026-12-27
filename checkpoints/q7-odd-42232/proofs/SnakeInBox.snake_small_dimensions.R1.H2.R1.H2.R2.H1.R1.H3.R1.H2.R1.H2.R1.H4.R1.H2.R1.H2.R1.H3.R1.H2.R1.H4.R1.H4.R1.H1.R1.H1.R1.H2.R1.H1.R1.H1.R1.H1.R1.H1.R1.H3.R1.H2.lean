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
private def s2451806 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3441021) (lf 286739) (lf 286739)) (lf 7449485359) (lf 6375989319) (lf 8389500973)) (node (node (lf 47832446984211) (lf 139650191573046) (lf 47832446984211) (lf 47832446984211)) (lf 855785096552431766) (lf 1540282755446259734) (lf 136904835801273)) (node (node (lf 12684861589) (lf 139654620758136) (lf 12684861589) (lf 12684861589)) (lf 1135011022429847708) (lf 139103053766869) (lf 3326231)) (node (lf 1324087980348203042) (lf 1646665) (lf 1013431976714698912) (lf 3424597))) (node (node (node (lf 368669) (lf 109961363914776) (lf 368669) (lf 368669)) (lf 62125695688745) (lf 62128917192783) (lf 62129856929871)) (node (node (lf 1253401) (lf 1917034) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 123709622493337) (lf 2089087)) (node (lf 10805829783) (lf 140200551833759) (lf 53332690034767) (lf 3162411)) (node (lf 92919941079177) (lf 8560226109437932765320) (lf 16040927399) (lf 3277151))) (node (node (node (lf 3422724115) (lf 117659019165736) (lf 3422724115) (lf 3422724115)) (lf 3959840787) (lf 1008921229322191048) (lf 140203907735727)) (node (node (lf 7969822190145161560200) (lf 123159530176596) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 32439015923739) (lf 1558297154291458074) (lf 3260675)) (node (lf 123705863954585) (lf 13624729795) (lf 123710025195727) (lf 3522871)) (node (lf 10994736874783114616866) (lf 129207314768067) (lf 136904835670185) (lf 3391851))) (node (node (node (lf 46732801155093) (lf 128654940913716) (lf 46732801155093) (lf 46732801155093)) (lf 103366241058964) (lf 51132995510293) (lf 132507192107217)) (node (node (lf 1946378261) (lf 136354072559706) (lf 1946378261) (lf 1946378261)) (lf 33539064504365) (lf 68725718605909) (lf 3293453)) (node (lf 29139809902627) (lf 116561655931074) (lf 9371954918371161194654) (lf 3227975)) (node (lf 7315267629) (lf 15906480331) (lf 129758144315562) (lf 3473779)))) (node (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 14027448519) (lf 132507057873069)) (node (node (lf 10256777044239291965458) (lf 117660227125306) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 31339772813337) (lf 14967038151) (lf 136904768684216)) (node (lf 1302559) (lf 69823216705583) (lf 139103322218709) (lf 3162395)) (node (lf 11745435815) (lf 1477220814650114056) (lf 811075) (lf 3359063))) (node (node (node (lf 1679517) (lf 123155503644696) (lf 1679517) (lf 1679517)) (lf 132503030849705) (lf 62128917192777) (lf 69826438324303)) (node (node (lf 10330428900450345582600) (lf 2080894) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101716973658265) (lf 136904298930377) (lf 210015244501054)) (node (lf 12819095707) (lf 1144019321196232862) (lf 69825498701911) (lf 3211569)) (node (lf 128105521160357) (lf 1663051) (lf 15570878630) (lf 3408225))) (node (node (node (lf 10403094675) (lf 131952670539816) (lf 10403094675) (lf 10403094675)) (lf 33538661834773) (lf 1080987069898653896) (lf 140203773485263)) (node (node (lf 50031738707987) (lf 138552693194836) (lf 50031738707987) (lf 50031738707987)) (lf 11584825526706189451290) (lf 14832853147) (lf 3449251)) (node (lf 123156108116120) (lf 4899512387) (lf 140202833862871) (lf 3440955)) (node (lf 102816082649251) (lf 5436448843) (lf 61030076801099) (lf 3285391))) (node (node (node (lf 99516071190675) (lf 139650057355316) (lf 99516071190675) (lf 99516071190675)) (lf 11437260579666835947558) (lf 1531274456545656852) (lf 8892402629997261095088)) (node (node (lf 4093911069) (lf 131956428636256) (lf 4093911069) (lf 4093911069)) (lf 68723570860061) (lf 53332555767885) (lf 3244303)) (node (lf 3020234789) (lf 47834058006599) (lf 53332690051153) (lf 3457353)) (node (lf 11611234469) (lf 14832738501) (lf 68727060930667) (lf 3375481)))) (node (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 14966972619) (lf 139104396091565)) (node (node (lf 118208171548823) (lf 131953878499386) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136281) (lf 123709622509781) (lf 208915598770236)) (node (lf 6375612447) (lf 11732412989545260630046) (lf 139103053717709) (lf 3178785)) (node (lf 12282290339) (lf 119311039013063) (lf 7315677253) (lf 3490135))) (node (node (node (lf 148439304618014) (lf 138548666662936) (lf 148439304618014) (lf 148439304618014)) (lf 3691421747) (lf 123709085573325) (lf 16175194347)) (node (node (lf 101715094446217) (lf 123158724870216) (lf 101715094446217) (lf 101715094446217)) (lf 833265998702641304) (lf 9150593986187843240136) (lf 17114579134)) (node (lf 14966841503) (lf 6644342851) (lf 52232909938767) (lf 3424565)) (node (lf 8560118005452542083208) (lf 12175256455500821782594) (lf 16175145161) (lf 3514795))) (node (node (node (lf 1269907) (lf 100067638165556) (lf 1269907) (lf 1269907)) (lf 11363464596172608782356) (lf 1745043) (lf 9372026984762365821102)) (node (node (lf 102815008776339) (lf 128657222615126) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 14698504347) (lf 3383707)) (node (lf 3422855203) (lf 46734412161093) (lf 122610245099727) (lf 3277119)) (node (lf 1053937981860438178) (lf 5436448837) (lf 109411845445267746617638954) (lf 3408241))) (node (node (node (lf 117110136316053) (lf 116560447045686) (lf 117110136316053) (lf 117110136316053)) (lf 11437260579116744491030) (lf 14295802005) (lf 811059)) (node (node (lf 6241624093) (lf 131957099724906) (lf 6241624093) (lf 6241624093)) (lf 103916399665325) (lf 68725987057693) (lf 3490067)) (node (lf 99517145063587) (lf 13490512067) (lf 1585320401457250336) (lf 3260747)) (node (lf 12685025453) (lf 1695823) (lf 68726792478797) (lf 3473785)))) (node (node (node (node (lf 110512261243017) (lf 98966247473176) (lf 110512261243017) (lf 110512261243017)) (lf 16040452267) (lf 16040845519) (lf 1135037413930401964)) (node (node (lf 118209782210711) (lf 1736788) (lf 118209782210711) (lf 118209782210711)) (lf 66524279021593) (lf 136903762043081) (lf 16980476092)) (node (lf 4228112407) (lf 140200551866551) (lf 9298167940976811344028) (lf 3211559)) (node (lf 10920724719606218145828) (lf 128107132035269) (lf 195720318304292) (lf 3440987))) (node (node (node (lf 13825851550) (lf 102265856147496) (lf 13825851550) (lf 13825851550)) (lf 3959873587) (lf 123709085556937) (lf 17114734831)) (node (node (lf 7969714099905612644488) (lf 138551887888456) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1531963) (lf 1794139) (lf 3187075)) (node (lf 1297054836638056472) (lf 11880144576919061954627) (lf 69825364451359) (lf 3359031)) (node (lf 58827831877675) (lf 129206375243971) (lf 15638012073) (lf 3457381))) (node (node (node (lf 29139004465171) (lf 116560312827956) (lf 29139004465171) (lf 29139004465171)) (lf 103916265447573) (lf 1794243) (lf 1657386792662171728)) (node (node (lf 981871590655615122) (lf 139652339056726) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844155546) (lf 53332555817037) (lf 3178765)) (node (lf 11476967587) (lf 11953868503918762827842) (lf 140202699579599) (lf 3178821)) (node (lf 4094009387) (lf 7315628109) (lf 131407546245291) (lf 3506545))) (node (node (node (lf 1237015) (lf 128655075131446) (lf 1237015) (lf 1237015)) (lf 105015642742935) (lf 188022797295686) (lf 25233924152)) (node (node (lf 14832345243) (lf 136355548954736) (lf 14832345243) (lf 14832345243)) (lf 139100906021021) (lf 105181121531399715726917660) (lf 3162391)) (node (lf 98967590576290) (lf 13893165251) (lf 123709890961569) (lf 3244369)) (node (lf 15906349229) (lf 7449747535) (lf 7584194605) (lf 3219847))))) (node (node (node (node (node (lf 548883) (lf 3473789) (lf 548883) (lf 548883)) (lf 4228243499) (lf 7449731143) (lf 110016824881924623630434348)) (node (node (lf 47832447049751) (lf 1523770) (lf 47832447049751) (lf 47832447049751)) (lf 104465886920854) (lf 14967054551) (lf 16712007896)) (node (node (lf 14832345237) (lf 139654889193596) (lf 14832345237) (lf 14832345237)) (lf 1135011022027194524) (lf 139103053766861) (lf 3424537)) (node (lf 100616656707747) (lf 44535120453701) (lf 1013431976446263456) (lf 3473749))) (node (node (node (lf 630829) (lf 116558433779736) (lf 630829) (lf 630829)) (lf 62125695672361) (lf 53331750395977) (lf 62129856929839)) (node (node (lf 18143619768341) (lf 1966192) (lf 18143619768341) (lf 18143619768341)) (lf 101717107875993) (lf 136903762026697) (lf 69826438225983)) (node (lf 12819112095) (lf 860289795624386718) (lf 69825498701915) (lf 3195179)) (node (lf 101716705222823) (lf 8560262138234951729288) (lf 16040648871) (lf 3318163))) (node (node (node (lf 1812127763) (lf 119858042454056) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 1080978823360118984) (lf 17114718443)) (node (node (lf 1269787) (lf 128657088397396) (lf 1269787) (lf 1269787)) (lf 94902964506261946789871642) (lf 1558296054712582170) (lf 3326211)) (node (lf 123705863938201) (lf 1630403) (lf 140202833862875) (lf 3178809)) (node (lf 102815948431523) (lf 981897982156300482) (lf 1117024664621220008) (lf 3441003))) (node (node (node (lf 46732801187861) (lf 131953475846196) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 186923151433796) (lf 132507192107185)) (node (node (lf 4093878299) (lf 138553095848026) (lf 4093878299) (lf 4093878299)) (lf 33539064504349) (lf 51133398294557) (lf 3326221)) (node (lf 2751766563) (lf 116561924366530) (lf 9371954918370892693662) (lf 3342663)) (node (lf 4094009381) (lf 14027432133) (lf 130857655943338) (lf 3506547)))) (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 14966989007) (lf 139104127639757)) (node (node (lf 87421443301523) (lf 119859250413626) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136309) (lf 14967038103) (lf 136904768684216)) (node (lf 2214846491) (lf 69823216705567) (lf 123709890928797) (lf 3195163)) (node (lf 12282306727) (lf 1477224663142154248) (lf 811043) (lf 3408215))) (node (node (node (lf 1679533) (lf 128653061865496) (lf 1679533) (lf 1679533)) (lf 132503030833321) (lf 12396644407632502292552) (lf 69826438324271)) (node (node (lf 84122774184073) (lf 116561655005256) (lf 84122774184073) (lf 84122774184073)) (lf 136901614280873) (lf 123709622395033) (lf 1720444884026638398)) (node (lf 14966579355) (lf 1144019320927797406) (lf 53332690001951) (lf 3309873)) (node (lf 128104447385737) (lf 58829979623499) (lf 130857454583974) (lf 3440993))) (node (node (node (lf 1220755) (lf 136350717116456) (lf 1220755) (lf 1220755)) (lf 29140480991253) (lf 1761493) (lf 140203773485231)) (node (node (lf 10404224882845128286226) (lf 139652204838996) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834533905444192282) (lf 121510733373595) (lf 3482023)) (node (lf 1335331) (lf 46734412128323) (lf 123710025162911) (lf 3522875)) (node (lf 129205167055019) (lf 5167996997) (lf 61030076801067) (lf 3309935))) (node (node (node (lf 117110136283283) (lf 102266795671606) (lf 117110136283283) (lf 117110136283283)) (lf 11437260579666835947542) (lf 1531274456545656852) (lf 1085498367919390896)) (node (node (lf 6241394717) (lf 136354475212896) (lf 6241394717) (lf 6241394717)) (lf 68723570810925) (lf 68725987057749) (lf 3260687)) (node (lf 3557105701) (lf 1468216364308684866) (lf 53332555735073) (lf 3162443)) (node (lf 12684992683) (lf 15906480325) (lf 8389501035) (lf 3408249)))) (node (node (node (node (lf 145138219417609) (lf 3506559) (lf 145138219417609) (lf 145138219417609)) (lf 16040468655) (lf 16040714443) (lf 1135039063399416012)) (node (node (lf 118209782161559) (lf 138550948364346) (lf 118209782161559) (lf 118209782161559)) (lf 31339638497305) (lf 136903762043093) (lf 208915598639164)) (node (lf 2080595991) (lf 11732696719070832476190) (lf 139103053717661) (lf 3244321)) (node (lf 12282355879) (lf 128107132035271) (lf 7315677221) (lf 3539287))) (node (node (node (lf 1433759) (lf 139648178307096) (lf 1433759) (lf 1433759)) (lf 3959857203) (lf 123709085573321) (lf 140203907735787)) (node (node (lf 119309428007061) (lf 128656283091016) (lf 119309428007061) (lf 119309428007061)) (lf 1116994424628740264) (lf 8265118743802991411352) (lf 140203706269886)) (node (lf 8191210140627843104918) (lf 5033746499) (lf 69825364451415) (lf 3473717)) (node (lf 8560118009301034123400) (lf 12175328513094859710530) (lf 16175145129) (lf 3375461))) (node (node (node (lf 1220629) (lf 102266661453876) (lf 1220629) (lf 1220629)) (lf 11363446580124630417428) (lf 1794263) (lf 1974385)) (node (node (lf 120409073901723) (lf 131955757547606) (lf 120409073901723) (lf 120409073901723)) (lf 105015911211163) (lf 999920078253801626) (lf 3178761)) (node (lf 6644097059) (lf 5167980613) (lf 140202699612375) (lf 3350935)) (node (lf 1053944579064430763) (lf 6241787981) (lf 13355938164705535279146) (lf 3441009))) (node (node (node (lf 117110136348821) (lf 117659958689846) (lf 117110136348821) (lf 117110136348821)) (lf 105015777091751) (lf 990910679573102740) (lf 24831082546)) (node (node (lf 10805813403) (lf 136355146301546) (lf 10805813403) (lf 10805813403)) (lf 103916399665309) (lf 68725718556749) (lf 3178773)) (node (lf 99517413499043) (lf 118211393167559) (lf 123710025179345) (lf 3342667)) (node (lf 15906250925) (lf 5436465227) (lf 68726792478765) (lf 3506553)))) (node (node (node (node (lf 11275534473) (lf 100065759117336) (lf 11275534473) (lf 11275534473)) (lf 12819226791) (lf 8781650092566125297862) (lf 1135039063399170220)) (node (node (lf 963857191877664914) (lf 1753174) (lf 963857191877664914) (lf 963857191877664914)) (lf 11511308765289750265880) (lf 136903762043033) (lf 16980345020)) (node (lf 6375596055) (lf 140200551866543) (lf 9298167940976408625308) (lf 3227943)) (node (lf 10920688686960707141640) (lf 128106595131529) (lf 195719646969892) (lf 3490139))) (node (node (node (lf 1204243) (lf 1376296) (lf 1204243) (lf 1204243)) (lf 3691405347) (lf 132505178579145) (lf 16175194319)) (node (node (lf 7969822190145161576596) (lf 139651399532616) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638710399003) (lf 52233044189259) (lf 3195139)) (node (lf 1297089471455674396) (lf 13356277955) (lf 69825364418639) (lf 3408183)) (node (lf 58827831894059) (lf 129207314784459) (lf 136905372803273) (lf 3506533))) (node (node (node (lf 46732801122323) (lf 117659824472116) (lf 46732801122323) (lf 46732801122323)) (lf 103366442524836) (lf 1794195) (lf 1657386792662171696)) (node (node (lf 981886983818403986) (lf 123159932829786) (lf 981886983818403986) (lf 981886983818403986)) (lf 103366643761306) (lf 68725987057755) (lf 3195149)) (node (lf 11476983971) (lf 117111478853827) (lf 140202699579551) (lf 3195205)) (node (lf 7315234859) (lf 14027432139) (lf 130857723322570) (lf 3359091))) (node (node (node (lf 47830433718291) (lf 131953610063926) (lf 47830433718291) (lf 47830433718291)) (lf 104465954168998) (lf 188022797295638) (lf 25233924152)) (node (node (lf 10805813397) (lf 138554572243056) (lf 10805813397) (lf 10805813397)) (lf 139100905971885) (lf 123709890977997) (lf 3211543)) (node (lf 98967590600869) (lf 14430036163) (lf 1013431976714764496) (lf 3342673)) (node (lf 1433647) (lf 5302214727) (lf 68727060930637) (lf 3375485))))) (node (node (node (node (node (lf 548899) (lf 3506557) (lf 548899) (lf 548899)) (lf 7449468971) (lf 7449862223) (lf 139104396091627)) (node (node (lf 10256632915856673923090) (lf 109963645616186) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1515577) (lf 14564384967) (lf 16712007864)) (node (lf 14832607389) (lf 1564735) (lf 139103053766813) (lf 3490073)) (node (lf 11342766243) (lf 44535120437257) (lf 1013430876934635680) (lf 3490133))) (node (node (node (lf 147339658756124) (lf 117657945423896) (lf 147339658756124) (lf 147339658756124)) (lf 1369121227842879528) (lf 62127843418185) (lf 69826572574799)) (node (node (lf 10330428896601853558792) (lf 2031736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136901614297257) (lf 119311307448473) (lf 210015244632158)) (node (lf 14966595743) (lf 1144019321196298414) (lf 53332690034719) (lf 3309867)) (node (lf 101716168335497) (lf 8560262142083443769480) (lf 15973810374) (lf 3342687))) (node (node (node (lf 10109040946669330530323) (lf 123156577386536) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 31339638579237) (lf 1080987069898670284) (lf 16040943823)) (node (node (lf 50031738724379) (lf 131955623329876) (lf 50031738724379) (lf 50031738724379)) (lf 11584834534455804051498) (lf 1558297154224209946) (lf 3350935)) (node (lf 88521290514584) (lf 1663171) (lf 123710025195679) (lf 3359035)) (node (lf 129204227498147) (lf 1053955576194228418) (lf 1925227) (lf 3457387))) (node (node (node (lf 10182836931263069331474) (lf 136351522422836) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1499191) (lf 186923151433748) (lf 1085498367919587536)) (node (node (lf 6241361947) (lf 139652607492186) (lf 6241361947) (lf 6241361947)) (lf 68723570860085) (lf 68725718605901) (lf 3162383)) (node (lf 3557072931) (lf 1630279) (lf 9371950412022486253726) (lf 3408201)) (node (lf 7315365933) (lf 14832771277) (lf 1941613) (lf 3539315)))) (node (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 16040730831) (lf 139104127639725)) (node (node (lf 100615582834835) (lf 123157785346106) (lf 100615582834835) (lf 100615582834835)) (lf 31339772715033) (lf 14430036119) (lf 2072701)) (node (lf 2214846487) (lf 69823216672815) (lf 139103322218701) (lf 3244315)) (node (lf 100617059360931) (lf 1477224663142137864) (lf 7181459523) (lf 3424599))) (node (node (node (lf 13691617436) (lf 131951596797976) (lf 13691617436) (lf 13691617436)) (lf 97318457409704) (lf 12396716465226540220488) (lf 13503521126143666798638)) (node (node (lf 101715094462601) (lf 117661166649416) (lf 101715094462601) (lf 101715094462601)) (lf 136901614280857) (lf 136904298930329) (lf 17114710238)) (node (lf 12819095703) (lf 4765294659) (lf 69825498701903) (lf 3375413)) (node (lf 6789194545579406164104) (lf 58829979639883) (lf 15973531814) (lf 3473761))) (node (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 33538661720085) (lf 1794261) (lf 17114718415)) (node (node (lf 10404368998033204142098) (lf 119861129461846) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559979) (lf 14967070923) (lf 3514795)) (node (lf 2617548835) (lf 5167947843) (lf 140202833862863) (lf 3277117)) (node (lf 129205167022243) (lf 6241755211) (lf 13355938164705535475786) (lf 3342703))) (node (node (node (lf 99516339658901) (lf 1490998) (lf 99516339658901) (lf 99516339658901)) (lf 11437233557518980268054) (lf 14832804037) (lf 1085498367650955440)) (node (node (lf 4093878293) (lf 138553498501216) (lf 4093878293) (lf 4093878293)) (lf 68723570810909) (lf 53332555767837) (lf 3293455)) (node (lf 3557138469) (lf 1468220762757857351) (lf 1585320401457348688) (lf 3195211)) (node (lf 15906218155) (lf 15906611405) (lf 7315742797) (lf 3424633)))) (node (node (node (node (lf 145140366901257) (lf 3539327) (lf 145140366901257) (lf 145140366901257)) (lf 11745452199) (lf 14966972615) (lf 1135039063399415980)) (node (node (lf 100615985488019) (lf 139650460008506) (lf 100615985488019) (lf 100615985488019)) (lf 66524279119913) (lf 123709622509769) (lf 1711436585126035516)) (node (lf 4228112411) (lf 105015911309487) (lf 9298167940976811344076) (lf 3277089)) (node (lf 819750800968704162) (lf 128107668906183) (lf 6644342821) (lf 3359067))) (node (node (node (lf 1695903) (lf 98967321215016) (lf 1695903) (lf 1695903)) (lf 3557187619) (lf 132505178595529) (lf 132507192090831)) (node (node (lf 101715631349897) (lf 131954818023496) (lf 101715631349897) (lf 101715631349897)) (lf 1116994424628641944) (lf 9150593986187843240088) (lf 140203706269886)) (node (lf 53328528793625) (lf 6644359235) (lf 52232909938719) (lf 3506485)) (node (lf 8560118009301034107016) (lf 120410416455883) (lf 16712016073) (lf 3391845))) (node (node (node (lf 29138736029715) (lf 1474612) (lf 29138736029715) (lf 29138736029715)) (lf 11363464594523139899412) (lf 1761475) (lf 62129856946257)) (node (node (lf 120409073868947) (lf 136353804124246) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637226) (lf 1810525) (lf 3211529)) (node (lf 6644129827) (lf 5704851525) (lf 140202699612367) (lf 3547567)) (node (lf 1417261) (lf 6241755205) (lf 13355929156955920744490) (lf 3457393))) (node (node (node (lf 954848893111279762) (lf 119858981978166) (lf 954848893111279762) (lf 954848893111279762)) (lf 105015777091735) (lf 1761367) (lf 2039929)) (node (node (lf 10537361557) (lf 138554169589866) (lf 10537361557) (lf 10537361557)) (lf 139100906021045) (lf 68725718556701) (lf 3195157)) (node (lf 99517413531813) (lf 13893181639) (lf 123710025179297) (lf 3178833)) (node (lf 12684992677) (lf 5436465223) (lf 8389533805) (lf 3539321)))) (node (node (node (node (lf 13423018121) (lf 102264782405656) (lf 13423018121) (lf 13423018121)) (lf 16040452263) (lf 1712209) (lf 1957999)) (node (node (lf 963870386017198226) (lf 1785946) (lf 963870386017198226) (lf 963870386017198226)) (lf 101717107974313) (lf 123709622493385) (lf 139104060407996)) (node (lf 6375858207) (lf 140200551866527) (lf 1826911) (lf 3424553)) (node (lf 10920724715757726105608) (lf 8560262142083443769540) (lf 195720318058532) (lf 3195229))) (node (node (node (lf 1543675923) (lf 109962437656616) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 132506252353741) (lf 16175194287)) (node (node (lf 7969822186296669536392) (lf 117661971955796) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638576115755) (lf 52233044189211) (lf 3219847)) (node (lf 88521357631641) (lf 13624713411) (lf 69825364418591) (lf 3424567)) (node (lf 58827831861283) (lf 129206509461699) (lf 136905372803241) (lf 3539301))) (node (node (node (lf 29139004497941) (lf 119858847760436) (lf 29139004497941) (lf 29139004497941)) (lf 103366442524820) (lf 981902380739608722) (lf 1657386792661942320)) (node (node (lf 1286173) (lf 128657491050586) (lf 1286173) (lf 1286173)) (lf 104466155389082) (lf 53332555816989) (lf 3244301)) (node (lf 93469629776035) (lf 117111747322053) (lf 9371954918371161194702) (lf 3227973)) (node (lf 3288703013) (lf 13758980293) (lf 130857723322538) (lf 3391859))) (node (node (node (lf 47830836387863) (lf 136351656640566) (lf 47830836387863) (lf 47830836387863)) (lf 104465954168982) (lf 188022327394326) (lf 25233924152)) (node (node (lf 12684894365) (lf 139654083887216) (lf 12684894365) (lf 12684894365)) (lf 139100905971869) (lf 139103322218715) (lf 3227927)) (node (lf 1368103) (lf 14430101703) (lf 8302034753247350751392) (lf 3375445)) (node (lf 3288719399) (lf 6375989323) (lf 68727060930605) (lf 3391869))))) (node (node (node (node (node (lf 141841429446674) (lf 3539325) (lf 141841429446674) (lf 141841429446674)) (lf 4228243495) (lf 14027448523) (lf 132507057873101)) (node (node (lf 10256777031044749778962) (lf 116560715481146) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 31339772813353) (lf 122610110881991) (lf 16711876792)) (node (lf 8117414157133615939732) (lf 69823216705591) (lf 123709890928845) (lf 3522841)) (node (lf 100617059377319) (lf 1477224663142154308) (lf 876643) (lf 3539285))) (node (node (node (lf 1417373) (lf 119856968712216) (lf 1417373) (lf 1417373)) (lf 1369155862660481064) (lf 62128917192781) (lf 69826572574767)) (node (node (lf 10330428900450345598984) (lf 2064508) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614297241) (lf 136903762026649) (lf 210015244632126)) (node (lf 10671579287) (lf 1144019321196298398) (lf 53332690001999) (lf 3178801)) (node (lf 101716168319113) (lf 8560262142083443753096) (lf 15973810342) (lf 3375457))) (node (node (node (lf 10134659219) (lf 128654135607336) (lf 10134659219) (lf 10134659219)) (lf 33538661834789) (lf 1080987069898670280) (lf 16040943791)) (node (node (lf 50031738740763) (lf 136353669906516) (lf 50031738740763) (lf 50031738740763)) (lf 11584834534455804051482) (lf 14832853195) (lf 3416479)) (node (lf 123156108132508) (lf 1613893) (lf 123710025162959) (lf 3391803)) (node (lf 129205167038635) (lf 1679437) (lf 59930565173291) (lf 3342701))) (node (node (node (lf 10182981046451145187346) (lf 138550545711156) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 34638307680279) (lf 186922681532436) (lf 1085498367919587504)) (node (node (lf 2214830101) (lf 128657893703776) (lf 2214830101) (lf 2214830101)) (lf 68723570860077) (lf 68725718605853) (lf 3211535)) (node (lf 29140078370853) (lf 47833655337027) (lf 1843297) (lf 3424585)) (node (lf 11879686315) (lf 15906513101) (lf 7584194667) (lf 3252619)))) (node (node (node (node (lf 13020446866) (lf 3441023) (lf 13020446866) (lf 13020446866)) (lf 11879702695) (lf 13893198023) (lf 139104396091597)) (node (node (lf 100615985504407) (lf 128655343566906) (lf 100615985504407) (lf 100615985504407)) (lf 66524279136297) (lf 999917878962077846) (lf 208915598770268)) (node (lf 4228128799) (lf 69823216672799) (lf 139103322218653) (lf 3277083)) (node (lf 11745419427) (lf 128106595147973) (lf 7181459491) (lf 3473751))) (node (node (node (lf 385055) (lf 136349643374616) (lf 385055) (lf 385055)) (lf 131953275027628) (lf 12396716473473078771788) (lf 13503584176538449985582)) (node (node (lf 101715631349909) (lf 119860189937736) (lf 101715631349909) (lf 101715631349909)) (lf 136901614182553) (lf 136903761928345) (lf 17114710206)) (node (lf 14966579351) (lf 5033730115) (lf 69825498701855) (lf 3391797)) (node (lf 8560081976655523119240) (lf 58829979607107) (lf 16712081641) (lf 3490145))) (node (node (node (lf 1237139) (lf 139649252048936) (lf 1237139) (lf 1237139)) (lf 11363464596172608782372) (lf 1745091) (lf 17114718383)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 14967070875) (lf 3547567)) (node (lf 2885984291) (lf 5704818755) (lf 140202833862815) (lf 3244351)) (node (lf 837765199746654370) (lf 7315497035) (lf 13355938164705535475754) (lf 3375473))) (node (node (node (lf 117108525703317) (lf 109963377180726) (lf 117108525703317) (lf 117108525703317)) (lf 11437260579666835849238) (lf 14832803989) (lf 1085497268139327664)) (node (node (lf 6241361941) (lf 139653010145376) (lf 6241361941) (lf 6241361941)) (lf 11658617006051033448476) (lf 68725987057741) (lf 3326223)) (node (lf 10773132750418941878306) (lf 1468220762757849154) (lf 1585320401457348640) (lf 3244363)) (node (lf 11879686309) (lf 8707854109071898132676) (lf 7315742765) (lf 3449251)))) (node (node (node (node (lf 145140367032329) (lf 92369177608216) (lf 145140367032329) (lf 145140367032329)) (lf 12819226795) (lf 16040714439) (lf 1080994218401956012)) (node (node (lf 118209782145171) (lf 1638472) (lf 118209782145171) (lf 118209782145171)) (lf 66524279119897) (lf 136904298930391) (lf 16980476124)) (node (lf 6375596059) (lf 105015911309471) (lf 8265136760400524181660) (lf 3227941)) (node (lf 1384489) (lf 119310502125705) (lf 195720318304324) (lf 3391835))) (node (node (node (lf 1695919) (lf 100066832859176) (lf 1695919) (lf 1695919)) (lf 3557187603) (lf 132506252353743) (lf 132507192090799)) (node (node (lf 6789122479188201341064) (lf 136352864600136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116994424494424216) (lf 9150562459341049888920) (lf 3162371)) (node (lf 53328528777241) (lf 6644392003) (lf 69825364451407) (lf 3522869)) (node (lf 1400875) (lf 120410282221763) (lf 16712016041) (lf 3424613))) (node (node (node (lf 46730922074131) (lf 109963242962996) (lf 46730922074131) (lf 46730922074131)) (lf 103916265447589) (lf 1761427) (lf 62129856946225)) (node (node (lf 837756402579759250) (lf 138552827412566) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637210) (lf 53332555817045) (lf 3227913)) (node (lf 11208532131) (lf 5704884293) (lf 140202699612319) (lf 3391811)) (node (lf 3020251173) (lf 7315497029) (lf 131407546245323) (lf 3482023))) (node (node (node (lf 954862087519248530) (lf 123157516910646) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107859607) (lf 52232641372183) (lf 3080313)) (node (node (lf 12684861595) (lf 139653681234026) (lf 12684861595) (lf 12684861595)) (lf 139100906021037) (lf 105180088500219139439820828) (lf 3277077)) (node (lf 94569275629730) (lf 14430052551) (lf 123709890961617) (lf 3211601)) (node (lf 15906218149) (lf 6376005711) (lf 7584194637) (lf 3187075)))) (node (node (node (node (lf 13423149193) (lf 1245208) (lf 13423149193) (lf 13423149193)) (lf 16040583343) (lf 53331750412361) (lf 69826572574827)) (node (node (lf 963870386419851410) (lf 1835104) (lf 963870386419851410) (lf 963870386419851410)) (lf 101717107974297) (lf 136904298930389) (lf 139104060407996)) (node (lf 10805829787) (lf 140200551833775) (lf 53332690034775) (lf 3457321)) (node (lf 10920724719606218129416) (lf 7969930299079227113608) (lf 16040927431) (lf 3277149))) (node (node (node (lf 1812111379) (lf 116559507521576) (lf 1812111379) (lf 1812111379)) (lf 3959840803) (lf 132506252353737) (lf 140203907735759)) (node (node (lf 7969822190145161576584) (lf 119860995244116) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34638576115739) (lf 1558297154291458122) (lf 3227907)) (node (lf 123705863954589) (lf 1614019) (lf 105784551419033653416149022) (lf 3506487)) (node (lf 10994520702001000833058) (lf 129207314800843) (lf 132506789159081) (lf 3359083))) (node (node (node (lf 46731190542357) (lf 123157382692916) (lf 46731190542357) (lf 46731190542357)) (lf 101167217803412) (lf 1744981) (lf 1657386792527724592)) (node (node (lf 2214830107) (lf 131956025983066) (lf 2214830107) (lf 2214830107)) (lf 1548349) (lf 51133398294605) (lf 3260685)) (node (lf 1351717) (lf 112163609419970) (lf 8265145767599913156766) (lf 3162439)) (node (lf 4094042157) (lf 14832738507) (lf 1071986469458493610) (lf 3424627))) (node (node (node (lf 47832447000599) (lf 138550679928886) (lf 47832447000599) (lf 47832447000599)) (lf 101167352037526) (lf 1540282755446259734) (lf 25233924152)) (node (node (lf 14832378013) (lf 138555109113976) (lf 14832378013) (lf 14832378013)) (lf 851282596235411612) (lf 123709890977949) (lf 3277079)) (node (lf 1324083581899038754) (lf 963883583378350274) (lf 1013431976714764448) (lf 3391829)) (node (lf 4228259887) (lf 7449731147) (lf 8389501005) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2152482c0f50059 0x96c483c86d0516 0x5c412f4909850a 0x24360c285a89217) (w 0x1154487c457001d 0x1f6c40587e89223 0x2002489c6730cf2 0x245e34789158d92)) (q (w 0x1b9a48cc6e70061 0x1c01886bb0ff2 0x24761aa88b09237 0xb248fc3070d4d) (w 0x1dd2490c60d0c16 0x1fa433b49238fee 0x249e3c489258da2 0x1ce2491c9230dc9))) (q (q (w 0x9a43f487399016 0x1fdc36c49298cfa 0x1c495c0250d6e 0x24be02d8063125b) (w 0x1b6a35bc6b7000d 0x24ce01289318d7a 0xf8401649358dce 0x24de2ee85e303f2)) (q (w 0xb249cc2f91241 0x5b4495493b8a06 0x1b443be492b800e 0x24fe35d8006927b) (w 0x25062ab85550071 0x1e2248ec91d1181 0x1fc135493d927a 0x251636587b89287)))) (q (q (q (w 0x14c23249478b2e 0x252e3ff87ea9293 0x18fc356494d8f6a 0x17462f385d0929f) (w 0x254618e831b0071 0xb724a9c3e10d2d 0x87c01c49558392 0x1efe40587be92af)) (q (w 0x17ac2e649598ff6 0x18c42f1495b8b0e 0x6142db85a892bb 0x161c2f385ce92bf) (w 0x258e0e685e292c3 0x259632784170071 0x1a4b3c41712ad 0x25a635e86bb0b12))) (q (q (w 0x166a4a9c3df12a5 0xb94127496b86aa 0x16bc341496d8466 0x25c6150827e92df) (w 0x252e33e894b0e5d 0x1ba43b0c7e70ec1 0x1e343f7880e92e7 0x25de23c86ab12eb)) (q (w 0x1c6a3a2c6d10e89 0x136c349471b8fce 0x1fb43f787d292f3 0x25f6405880892f7) (w 0x2514399497f8fd2 0x260e15586889303 0x1d944c2c7ff0efd 0x261e3d887348ecb))))) (q (q (q (q (w 0x262e12989898f0a 0x1ee63dc87d70f05 0x1b343c2498d88ce 0x264614e827e931f) (w 0x19ea4bfc97f0cf5 0x1dfc36389938fd6 0x1b3e3678736932b 0x1aa239bc94b049d)) (q (w 0x1ffc3fe49978a46 0x1aba4cdc7eb1333 0x1b2c38f499d8c72 0x267e150827c8e3f) (w 0x202436887cf0cb5 0x268e17a82d69343 0x1a924d2c6250d49 0x1c2a4d3c4790806))) (q (q (w 0x334373870b8ff2 0x101435346e78062 0x17044c149a98d52 0x1b243f686789357) (w 0x1c263fb8708935b 0x123a4d7c6c90fd9 0x16ec34149b186ee 0x1c163d887049367)) (q (w 0x1ed24dac6110059 0x25fc35249b78ffe 0x1cbe3ff872e9373 0x1b3636687f30cf5) (w 0x1a1a4ddc3f90d49 0x1b243d549bd8542 0x270610d8038937f 0x20224c8c18b1321)))) (q (q (q (w 0x270e3538925924a 0x1ab24e2c3770b49 0x27262ac89c78c9a 0x1aa24e5c4170cd9) (w 0xc6416b49cd8a52 0x27460c585a6939f 0x1cc24e9c9150f01 0x183c4da49d5922a)) (q (w 0x275e4be87b2936b 0x1a3a38ec7ef0e39 0x15ac1c649d98bea 0x1dfc3ff87a88ad7) (w 0x2776214857093b7 0x1bba4efc2e5058d 0x1e94362c0310d8a 0x1e96307802c8ddf))) (q (q (w 0x1c424ddc3f71375 0x1a4237cc6f90fee 0xbec3d249e18bea 0x10c41f747a585fa) (w 0x1bac3e487508863 0x1e224f1c0310622 0x1fbc3c649e59016 0x279e4ba84788f1b)) (q (w 0x1ab24f4c529139a 0x25f43fd49eb8c66 0x1a1a4f7c68f13db 0x26143f549f1855a) (w 0x27d61b285ac93e7 0x123a4fbc17d0b59 0x270a1b9c54706e6 0x1f5c3b449f98c3a)))))) (q (q (q (q (q (w 0x27ee49286a88ed3 0x1b1c4fec7eb0ced 0x2806233877f13ff 0x19da501c18304fd) (w 0xdd42d24a05929a 0x18fc21a866c940f 0x1b443ed86729413 0x24ea505c7fb0fb7)) (q (w 0x44054493b8a0a 0x18f433640a98526 0x283e1f48362941b 0x16942d4863d0329) (w 0xb428786189423 0x63c2d34a1387da 0x62c0d94a158c7a 0x1a6428989b4942f))) (q (q (w 0xf741b14a198d36 0x1fdc3b54a1b867a 0xebc1d5892c8ed7 0x1e8c3e54a1d8192) (w 0x287e018862d0dda 0xd542cb87b908c5 0x27fe4ff87fc9443 0x245c3db4a238d1e)) (q (w 0x263c2324a258b2e 0x17ac3474a278fe6 0x1ade35c86b69453 0x165a35cc98d0b2d) (w 0x1842324a2b86aa 0x28be48b87ec945b 0x19ea518c78b08f9 0x1b640124a33852e)))) (q (q (q (w 0x28de0c58282946b 0x94251cc5b90b49 0x1fc23e405d80ba 0x24d649a80309477) (w 0x1af635e834f127d 0x165a35dc7f90d75 0x12ca49fc5870bce 0x19ca51ec3650742)) (q (w 0x17ac3484a3f8472 0x290e2d786849483 0x161c2f683570b2d 0x2916275868e8bdb) (w 0x291e1a483670711 0x1eda524c4290cb1 0x14a43524915922a 0x1b243db85989497))) (q (q (w 0x187c52546c99002 0x293e3d98598949b 0x2632528c8090da2 0x1662529ca2b06aa) (w 0x1ed42cc4a558b0e 0x1ed633d87eb0d8e 0x16a252bc4fd0d35 0x6442d64a598322)) (q (w 0x2976502859894b7 0x941d8876b0db1 0x297e09a85708db3 0x25aa530c2ab0d09) (w 0xc143544a05940a 0x29961b283a094c7 0x1a92533c45b01ad 0x27943964a698c3e))))) (q (q (q (q (w 0x29b628f856c94d7 0xd542314a6f8852 0x29ce26a869694e3 0x11ea535ca6b04a1) (w 0x1fc36887898f12 0x1e43c44a758efa 0x1b343c847898da2 0x1fc23d46cd88f6)) (q (w 0x29e64ca846494ef 0x94a53dc9e50fd1 0xb7c3494a7d82d6 0x1fb64df87ec94ff) (w 0x26fe3c587ff0fb9 0x1cfe3c887b10e7d 0x5ac127898112d5 0x1cf63f7873c9503))) (q (q (w 0x10a42b64a83901e 0x2a1e0308252950b 0x19da544c4990d11 0xc2545ca850fda) (w 0x1dfc538497392e6 0x2a363d4877f8d8e 0x27c2492c9250d49 0x1c415a4a8f8936)) (q (w 0x1eb42b64a918566 0x1ea2365c7d50d96 0x26b440047ad9332 0x2a4e5178678935b) (w 0x1a3c54ac9ed0d49 0x2a664f68692952f 0x276254dc0710181 0x1b4640486d10ff6)))) (q (q (q (w 0x1964404880b0f9d 0x20262fa8a2e8f9f 0x1ff43474a9d8cf2 0xb9434946c78d8e) (w 0x25664ac85ce953f 0x9aa3d7c7b10f5d 0xc1c11c86a91506 0x1f2438a81389507)) (q (w 0x19da550c0310dd6 0x1ba401848099012 0x19dc3bf87ea8dd3 0x24006845c8eff) (w 0x1cfe39f826a9547 0x2952552c9e70d49 0x261c1284aa78bce 0x27cc23149878f0a))) (q (q (w 0x1f5c3ea49f38cee 0x2aa61b284788fab 0x1ab2555c1850b4d 0xd541c34aad8c72) (w 0xd5423543878852 0x2abe32186ac88d7 0x1d02558c5f50cb1 0x1cf413547418eaa)) (q (w 0x2ad6074856e9567 0x1c0a3b3c7ef0ecd 0xd944f347038fde 0x1ec440986a4956f) (w 0x1fbc3db4ab98f22 0x1b26364868e8f6f 0x1f4223bc4770715 0x1e0255dc6590d8e))))))) (q (q (q (q (q (q (w 0xd5448bc463122e 0x1e063f78780957b 0x119255ec5f51579 0x8cc1274abf8146) (w 0x1bac3e486fe9583 0x11e2561c031010a 0x26d2562c673137e 0xcf41e24ac78202)) (q (w 0x251e4a387e09593 0x29da372c7f70dc9 0xf124dfca3f137e 0x1ac251fc4d3068a) (w 0x2b2e01c83210ab6 0xd544a3c9470ce5 0x8cc118886a959b 0x2b4618f8038959f))) (q (q (w 0x2212569c4991365 0x225a56ac88714e2 0x2b6644c8ad794e2 0x2b6e2ad85590071) (w 0x2b7611486410cd9 0x253a56fc355112d 0xc6c3574ae18ab2 0x1ec43f14ae38c82)) (q (w 0x16aa3c2c7850ce6 0x156c572c4871382 0x2ab44b785af0d5e 0xe22573cae10c72) (w 0xd5400884630eca 0x1ffc3ee86728ecb 0x2982574c73b0fbb 0xf9c2204aeb8b7a)))) (q (q (q (w 0x96c080807495db 0x4c41944aef84be 0xa401582fe95e3 0x2bd61fa847895e7) (w 0x2bde0d481a7074d 0x2be6286850f0059 0x2bee28985110059 0x19a257ec31712cd)) (q (w 0x2bfe1bf8409082e 0x1aa23e7c7cf123d 0x1a4a580c30f0a7a 0x20043d584f1156a) (w 0xc9c0198324956b 0xa40138616864b 0x2c0e0c88282864f 0xb1a582c91f10d9))) (q (q (w 0x9ea583c239060e 0x16241ac4b098316 0x1d7a585c5990b3a 0xac30a475f8fee) (w 0x3dc49b46138c26 0x1f4230ac2dd05aa 0x2c3632d86911332 0xb52587c1b712c1)) (q (w 0x148c4924b11839a 0x10b44918030924b 0x2c4e32186b49247 0x2c563ff87fd0d21) (w 0x29da58bc9ed0d21 0x136c3474b1992ea 0x2c760ad82d49637 0x1a2a1fcc3f90cbd))))) (q (q (q (q (w 0x230a58fc5c1095e 0x1fe43ad4b218bce 0x2c8e0e582d48eb7 0x8940ff81fd04d1) (w 0x9436d87f90e52 0x1b6e3f3875c83fb 0x89401289310e51 0x1aee35d80068e53)) (q (w 0x27823aec4db117d 0x11e23fec7ff0ffa 0x1e8c37049318a66 0x14bc35446e1804a) (w 0x9a2593c30f164b 0x1a4a594c20b0412 0x2cb62788b2b85da 0x1ac2597c5490d61))) (q (q (w 0x7b40e84b318a86 0x1b9637280309667 0xb259ac1c705a9 0xb5a59bc6070c12) (w 0x3e416b4b398256 0x2c5658a87ea9677 0x1cc23e0c7ff0f81 0x6406047318fde)) (q (w 0x2c5658a867a967b 0x250a3e2c7d70f89 0x19142ed47d78512 0x5f44944b3f877e) (w 0x199c206866e9253 0x1064205866c9683 0x2d161be85ac9687 0xc0a5a3c80f1399)))) (q (q (q (w 0x41428d8b498056 0x5c40ba81d09697 0x2b261ee8ac8969b 0x23aa58fc2af163d) (w 0x17d43644b4f8cf6 0x2d462c38acc8d93 0x1a35fc6bf000d 0x1b0c00346c18d82)) (q (w 0x1b0e36f8024800f 0x9236ec6dd0049 0x1bac01840258dc6 0xc637680308dbf) (w 0xce2022c6f10089 0x1f8433943398eae 0x1bae3ef86728dc7 0x19ca376c7e30ce5))) (q (q (w 0x1ec43c846738fca 0x1d5e3d8879a8de3 0x1c1a022c7b10089 0x1d543a547078eaa) (w 0x1d5640587948e97 0x1e5a3a3c7ff0e8d 0x1ffc19c47918ffe 0x1bae3f786ea8673)) (q (w 0x1bd2390c7f70e41 0x1fe439146f58ff2 0x1db63fc876c8e47 0x1b5a3cac7f90f39) (w 0x1f9c37e46d78fce 0x1c5e3f387168dfb 0x1dc235fc7e70d7d 0x1f2436047718f92)))))) (q (q (q (q (q (w 0x1b0e3e486c28d83 0xc236fc7c90dbd 0x1d4c38040318f46 0x1e3a980068e03) (w 0x178a012c7530049 0x1a223a9c5db03da 0x5da3cbc4a30b6a 0x1e6e12f825d03ea)) (q (w 0x5ac4b6479d80d6 0x176c3a9861a8f47 0x1f264ea86908f63 0x1f7e17285f50f46) (w 0x169c2d683950b85 0x1e76004879c872b 0x26a3f0c1e70bb9 0xd42ae47e3825e))) (q (q (w 0xcc2b1455d8ac2 0x1f9618386a88ac3 0x1f9e2fa85eb11e1 0x23dc3f7c5870b2d) (w 0x1fe62f588f68fef 0x1f9443647f78fee 0x202e183886c8fff 0x206a4b6c7ff1105)) (q (w 0x16924eac81d0fca 0x1d4c0e74b538b62 0x2d5601b84110bc6 0x2d5e0e68b370bb9) (w 0x5725acc18f0b59 0x23925adc219043a 0x205a5aec8ef09b6 0x206a5afc291051e)))) (q (q (q (w 0x2d7e5af88370532 0x24d25b0c07f08fd 0x18525b1c4270842 0x156c01c4615839a) (w 0x2d9e11c826896cb 0x23bc46c851f11c9 0x148c29488cc96d3 0x236c29988ce96d7)) (q (w 0x21525b4cb6916d6 0x1925b5c83b052a 0xfc05189190dea 0x130423d840301ce) (w 0x135c23c84650ade 0x216442f885d10b6 0x2dbe2c5891a96db 0x1aa4063830916d9))) (q (q (w 0x27944be87af0982 0x1fa43f989850f22 0x135c33b89250fd6 0xa5442c885f10ba) (w 0x2dc6385891896db 0x130423287810f31 0x1c5409c80df01ce 0x15b42b789bb0dbe)) (q (w 0x1c4409c40e789ae 0x38403086b7018e 0x162c260856f007e 0x24b25b9c4650b12) (w 0xfc0708b7585c2 0x119412784c10b16 0x1e443ee8357069e 0x1fac4f989850e5e))))) (q (q (q (q (w 0x19dc26b82950466 0x232c472886902d6 0x2404477884f112a 0x39c4134b7796d2) (w 0x18453e4b799052 0x2dbe2c48b6e96f7 0x239a5bec64311a1 0x2df428f8b7f8c86)) (q (w 0x147c45e4b818b0e 0x216a5c1c8c1117e 0x2e1642f885d0a3e 0x118a3b7c6bf0edd) (w 0x2e262748b8786ae 0x16c17086b7146a 0x2b042c4858b00c6 0x261439787dd04a6))) (q (q (w 0x17945394b8b8466 0x2e362ce846314e7 0xd5445685b50d09 0x26145c58463050a) (w 0xdac0038762971f 0x1c525c8c3fb000f 0x1dc609c83b30ee2 0x1e9c2b6856f07e6)) (q (w 0x31c5c8847913ca 0xd5c031806100b6 0x16242c5858706aa 0x118c23284c1097e) (w 0x8cc4c287910fba 0x1b0c38a4b9389ae 0x1841708b958272 0x119456080c50792)))) (q (q (q (w 0x263c36784c1097e 0x1bac37686730f32 0x1a339c16b0466 0x118c232835500b6) (w 0x2dd2003c58b0b12 0x2b0406280c90792 0x1d5436784c1097e 0x162c003877d0f0e)) (q (w 0xfd40b586730b12 0x4e437c80848793 0x19ce08680c50192 0x1e643c080070dd5) (w 0xa1c14986730982 0x15bc1fa810d0792 0x1ea423c847b0ada 0x8cc26b8b930f16))) (q (q (w 0x1b7426a8b868793 0xb7c17086bf0d36 0x94c560806300b6 0x179434b46f98466) (w 0x29ce539859c96eb 0x16d445883551719 0x162c37c82850d0a 0x261439787dd0b12)) (q (w 0x227a37cc233136e 0x2e365b4889b0792 0x20ea5c9c7dd1019 0x1ba25c6c89d171a) (w 0xc2456146fd8dfa 0xd4c1e7859c972f 0xd4e1fd8b910766 0x2e425c6cb8d1131)))))))) (q (q (q (q (q (q (q (w 0x8fc5c84b998b16 0x21525cdcb990fba 0xa9c3424b8d971a 0xe041a7836a973b) (w 0x223426b8ad508c6 0x32a5cfc8871116 0x37e086804301be 0x13043cc8781173d)) (q (w 0x1b7c3b1870f01be 0xfd4086820b0d8a 0x15b42b786a90d4a 0x1ea4406847908f6) (w 0x223444584d70f16 0x1afc38640df910e 0x44c3ee80cb046a 0x44e23c847b1732))) (q (q (w 0x82c386cb710195 0x1a942b7810f07fe 0x279440987a70d52 0x18c02d81130de2) (w 0x130425f8381069e 0x1e4456a846308ca 0x222426b80df130a 0x221c44a88531116)) (q (w 0x1ac45b48b8d111a 0x21140b586f896e3 0xfec00346f991da 0x11e437c84d7097e) (w 0x1e043c686eb0f22 0xfee119880f101a 0x1aa447783c9109d 0xf45cd43fb87f6)))) (q (q (q (w 0x12fc37cc355069e 0x118c232847908f6 0x20343c0878d0f22 0x217c35484d7101e) (w 0xfee44e83fb10d2 0x5ac26b8b8f1019 0x233442d88cf0d52 0x2da41fd88d91082)) (q (w 0x16c08943fb9132 0x12fc1c0834f00c6 0x2b5423184650982 0x203c4c287910f1a) (w 0x222426b86a901be 0x221c44a88531116 0x2d3a06fcb69111a 0x222e42288eb16da))) (q (q (w 0x238456acb6d0cf1 0x8cc3ee4b4f9086 0x235456a884096db 0x12fc37c8462971b) (w 0x1be63c884d708ca 0x1be441f8ad5118d 0x2d3c5c6847908f6 0x1e043c689af1116)) (q (w 0x2ddc354880f101a 0x37e5b480df07f6 0x1a0a1fdc58716fd 0x2b56257888b8b6a) (w 0x1841aa8817107a 0x211a5a7c46508c6 0x2d3a5bbc5870c86 0x1ab45bb86ed131e))))) (q (q (q (q (w 0x215426b82330792 0x22b25a7c89d113e 0x1841aa882515aa 0x2df25bfc46508c6) (w 0x2dfc3be87db0b0e 0x233c356823309ae 0x2d3e5a788cd10b6 0x2df62c386431185)) (q (w 0x1ab25a7cb4f1131 0x19ec3f587dd07f6 0x23ac42f82950466 0x2ddc35643fb908a) (w 0xa2c3394b778792 0x19e4519847b0982 0x1fa437887570ade 0x2ddc3ed86ed0f4e))) (q (q (w 0x8cc26b83c91096 0x19ec5c587ea8793 0x28ce0b582950ce7 0xf245bbc84311c2) (w 0x11e437c847a8793 0x1fac3f4898513ca 0xf24432885d0cee 0x5ac33943c987f6)) (q (w 0x216c51988ce8ce7 0xf261e488d51082 0x1fac3ee8b7d0d59 0x231c11982950cf6) (w 0x2d3c1e4883f10b2 0x227c28f889c8793 0x1f6c3be8b7e8df3 0x233c35684d71702)))) (q (q (q (w 0x2e1411986f9119a 0x235451988408df3 0x236a1fdc3fb0a3e 0x1be45c283fb16ee) (w 0x1a1a1e4c3c91706 0x1be615383fb895e 0x12fa519c2850d0d 0x44e3c884c10226)) (q (w 0xc1406f83c91105 0x1ec09c40df96e2 0x10a438a86bb0ae2 0x16bc45186df1232) (w 0x1a9430e81190b4a 0x22a42c585890612 0xd9440687a906d2 0x100c4b9836a8793))) (q (q (w 0x222a5a7c3090d4a 0x2d3c45d8b718946 0x46440685890792 0x1e2c23d847909ba) (w 0x2a143e5862c8793 0xc243528b4f0062 0xf242b683f51152 0x203423c847b0232)) (q (w 0x161c2c4878b0f52 0x18b602184c48793 0xaec09c82931581 0x1a1c253881e96fb) (w 0xb7c56082850526 0x2dfe26a816b0d36 0xa4c03386b70de5 0x32415d82551582)))))) (q (q (q (q (q (w 0x1e445bf84c1018a 0x8cc22f83c90e5e 0x229c2c5858902d6 0xf414980668793) (w 0x28d417082551582 0x1bce11984dd09b2 0x13042b780c516f9 0x1b9437b87150de6)) (q (w 0xc2435284030dbe 0x2dd42cc46f38232 0x2df6481816b09aa 0x203423d86f31151) (w 0x1e9c39686f10eae 0x1f6c37687dd158a 0x5ac119845f0792 0x1aec37d80848793))) (q (q (w 0xf41438293018e 0xb7c12a8ac1058e 0x1e343a3847b0d36 0x2734407880d0e62) (w 0x162c2c4816b0466 0x1d5e26a88a71152 0x1ecc40686a916f9 0x8cc3ab87db0fba)) (q (w 0x3243b783528eaf 0x1e4423c84c1097e 0x203c40687b70f1a 0xd4e2c3858b0b12) (w 0xd4c3b7c6a91151 0x20343b7435382d6 0x1d5c11983530fba 0x24b21a9c83b0792)))) (q (q (q (w 0xd4c42a43c98192 0x1d5e153868686a7 0x2df640f876f894e 0x207a1a9c353113d) (w 0x22725bfc687054e 0x28c2b7435386a6 0x2da41a9889a9703 0x2e0e2c387dc86a7)) (q (w 0x11e423d86f30d51 0x1e444f2897d0f5e 0x1fac3f487f30e5e 0x5ac45282950cf2) (w 0x22a444e883b08be 0x19e2379c89f16d2 0xc2449a4b85852a 0x1bcc42a4b8d8616))) (q (q (w 0xae406f83531136 0x88432e40df8aba 0x1bce20b837e86a7 0x9aa5c7c80d0d49) (w 0x135c2324b9b860e 0x41428b4b9f80c2 0x276e4ed84629743 0x1d625d1c76b1469)) (q (w 0x59c12747598ebe 0x108c2b6475f85c2 0x1a0a26cc4d90847 0x112c06f4ba58926) (w 0x2ea618586a8974f 0xdba5d5cb6b0cf1 0x148c44e436f865a 0x180c01287c6975b))))) (q (q (q (q (w 0x1a6c28989208c07 0x2ebe45087c78d32 0x5ac4068b8b1131 0x2ece26b8a709763) (w 0x126c24c88231042 0x2ec414282930d0e 0x20b25d8c80f0f02 0x2ec444e4bb5950a)) (q (w 0x148c5b986ea9763 0x2ec446388e109ae 0x1e4440787810466 0x2dce40987af101a) (w 0x262e030898b1459 0xa144c58b7f12d9 0xa4c4c54bb18d0e 0x2de45468820976f))) (q (q (w 0x2ec424d8499176e 0xaec1284b7982d6 0x1e1c3aa86cf0982 0xa4c0308a2d0efa) (w 0x2de215dc4d70466 0x8cc15c889909ae 0x229435483090616 0x2dce5b98bad113a)) (q (w 0xc2418582bb01cd 0x19d45bb40e78d52 0x25f43d780e70577 0x226433d87e90fe6) (w 0x1d7a073c83b052a 0x2dde14a875f8466 0x2de627684e91265 0x39c29182bb117d)))) (q (q (q (w 0x2e9c06f883b16e6 0x39e0b58b8a81bf 0x37e44f80df1151 0x2e1a15dc6310b49) (w 0x37c42a4b7389be 0x2e2e490869881bf 0x2262373c2050dcd 0x2ec606f8ba7889a)) (q (w 0x2b025dbc16b0b39 0x22925dcc16b1296 0x441c64bbb852a 0xb2401f80cc977b) (w 0x2efe38587230382 0x8cc171806304a1 0x161c0b585989783 0x179428289211142))) (q (q (w 0x207c24d8b7e9787 0x1a94073880c978b 0x5ac41d40e79076 0x2f26229889a978f) (w 0x2342235c06108d5 0x14a45e44bcb8b0e 0x228a073c0e7179b 0x228a5e7c8a10c3e)) (q (w 0x4dc20e8b630cd6 0x2b5a5e8c56f0ada 0x2f4440f8b7f095e 0x25b4354830b0612) (w 0x7c44be898f0f5e 0xbfc396873503aa 0xb7c26a85051582 0x187415c86990d2e))))))) (q (q (q (q (q (q (w 0xb7c5e1869a95af 0x2f0e3db87311582 0x2f464da8921179d 0x225c5e9c4991115) (w 0x17942ce835517ab 0x2f661aa859c97af 0x11e43ed8589169e 0x17941198bd71136)) (q (w 0x2f0c40786a90616 0x279439989451076 0x1a6c16f8ac10e5a 0x5ac56b8bd10a0a) (w 0x39e0738bcd1076 0x5ac1aa8a73000d 0x1e34375847906d2 0x228a003c7b70f02))) (q (q (w 0x2da539ca850b5e 0x40407e87b30f12 0x1a5c2f28bd10b3a 0xd5453984d50d36) (w 0x1eac40786a502d6 0x7c44b8529000e 0x2dfc25786851136 0x1e436881f178a)) (q (w 0x1a3c4c7a91509 0x39c14282870526 0x2292003c2331076 0x203c4d780e78cf6) (w 0x2b5e4dd856c94e7 0x9ac59486fd010d 0xd2e1a584628dfb 0x22925a7c05b14f1)))) (q (q (q (w 0x19ce003883b0ce6 0x2de41a58b4f0d7d 0x1b943748919146a 0x33410282ca9787) (w 0x1b0435f870f0dd2 0x1fac4c28bc28d83 0x8240cc4bc38cf6 0x161c47942018402)) (q (w 0x2f3636b8014978b 0x2eea5ebc35508cd 0x11ea5edc673000e 0x2dac4254927924e) (w 0x1e003867317b6 0x293a339c49b0ead 0x1c4544a4f8fb6 0x2e5a003cbb101be))) (q (q (w 0x56c0e740df8616 0x29c42b580a8972f 0x1da4030801106aa 0x1cd4382898f0e66) (w 0x1e00388a68ad7 0x2ec6474861f11cd 0x1f6c2c585890d81 0x119a360c4050a7a)) (q (w 0x227a5edc46507aa 0x14a423d4007800e 0x2f7e2c5818097bb 0x1af24b4c58b12d1) (w 0x25a43ed859b047e 0x28d41a586ba8d7b 0x2f862d889c48697 0x2f8e430861f10c5))))) (q (q (q (q (w 0x21525f2c58710c1 0xd2c48c4007800e 0x14b456b434b8dca 0x16c5f3c34b15af) (w 0x2f043af825102c2 0xc2c11982e51582 0x200439887810612 0x20143d787fb12fa)) (q (w 0x2fa65dd84eb153e 0x163406681c10591 0x1afc3ed87090e42 0x58402d8a350dba) (w 0x2b045e0825107b2 0x1d1c54f869116ee 0x1fac3f489990e5e 0x19e414a823305ca))) (q (q (w 0x12e45f488eb052a 0x2a7a384c3090616 0x211442584eb13fe 0x1cc43d147098e12) (w 0x13ac390ca9f1002 0x24644b486ea97d3 0x95402d8ad717d7 0xc2c11982e502d6)) (q (w 0x25f440087310612 0x2a7c40287af0ff6 0x5b45f34bed89d6 0x94402d897d02ca) (w 0xc2c1198ac11782 0x28b414d4be78612 0x19d456b86e50e86 0x25f43d78bed17ce)))) (q (q (q (w 0x1fec40287810e62 0xb942758a9f1002 0xa6e18483070616 0x269a33ac40308f1) (w 0xa6c44f47438a76 0x119214dc0070e12 0x18c232470980b6 0x1b7c38780cd134f)) (q (w 0x20043c084b90e12 0x1d141628205058e 0x14bc35382e50466 0x1fec4be86a90a5a) (w 0x702102c4eb153e 0xa545dc4be78b96 0x2fbe02d825497db 0x1c14d8205113d))) (q (q (w 0x10c23d42059152 0x2fc60b0892c8537 0xfc37585cb0591 0x246437b8bbf00ce) (w 0x171c0e045cb8dbe 0x13bc5ca85708b8f 0x14b62968ad71376 0x19a102c205174d)) (q (w 0x1b7c2e586f70002 0x24cc29689188b97 0x2efe01e847a8a5b 0x202a5f9c9150d21) (w 0x13bc2114b7d96fa 0x13dc361879e8847 0x24043b7883289ef 0xa1c14a82931102)))))) (q (q (q (q (q (w 0x2a7c4f686a88f3f 0x2fde26d852317eb 0x2a7c5fcc4db1139 0x1c3d186cf100e) (w 0x201e41d889f040a 0x2da23aec4eb0eb9 0xf443b846738ce6 0x1dc6231856f0ada)) (q (w 0xffc2e48337018a 0x8cc37584bf0982 0x226429187810616 0x1ebc44e85230d4a) (w 0x1fec402875512fa 0x2fee3ae8a9f1002 0x209a5fecbbb100d 0x2ff25ffc8750ede))) (q (q (w 0x8140038bfb16fa 0x2dba5bec8070526 0x130435283ff0192 0x1bac3aa897d097e) (w 0x138454f88010ff6 0x20a43b786731182 0x2df446d887711d6 0x8cc003830b0612)) (q (w 0xa4c14a8287040a 0x27b454f4b7d900e 0x19cc3ae8bf497f7 0x21d4470882717fe) (w 0x13845fd48e197ee 0x1dbc33988c10d52 0x236c43b88eb1052 0xa541498b7d11c2)))) (q (q (q (w 0x201c1028007050e 0x163c35b48079076 0x4e41f987110ee2 0x31c19b856f0ada) (w 0x12fc26080c50192 0x220448088330ce6 0xa1c14a82930dd6 0x2394477823317d2)) (q (w 0x1fec3aa88010f02 0x2d7454f88050f5e 0x213c5ae872087e7 0x213c1f988cb0f3e) (w 0x1e0038205100e 0x2faa102c3db0881 0x12fc06482bf07fe 0x20043fd87550982))) (q (q (w 0x163e300869087e7 0x1c42a467385ce 0x1c4611c8b9a800f 0x100e4dd84030715) (w 0x1c8618583091231 0x22921a9c62706a5 0x29f23b8c9af170a 0x1723cfc7eb0e5e)) (q (w 0xb2a02ec23305c6 0xf6449948078382 0x238635187210cb2 0xdaa472c9690fb9) (w 0x14fc23e846306a2 0x24cc00287610f42 0x37c1a586e90dbe 0xc1c18589850e42))))) (q (q (q (q (w 0xf4c49940df8612 0x1b9a1a5c72111c2 0xb1c162805b022e 0x2e12373c23304a2) (w 0x112c44d479f8f3e 0x11342258b6891c3 0x2406490869e91d7 0xe3253ec44d1139)) (q (w 0xdbe008838b06de 0x1aec3ee833508f1 0x1e40524b5d80f6 0x2e160c985ac96fb) (w 0x2a82201c0110805 0x13125cdc56f15ae 0x3142604be98766 0x2fd6323803897d7))) (q (q (w 0x2fee2d68bf78c8a 0x2a405380550111 0xc1c4a140898022 0x2a14075857097fb) (w 0x13745f540eb8852 0x2ffe2148bbc97d7 0xb2a600c4ed134d 0x11440074c03807e)) (q (w 0x301e0c88c05889e 0x16a2604c5e71141 0x24ca554c89b1552 0x302e149805d0ebe) (w 0x2262606c7550f4d 0xcd41b54b7b96f6 0x303e5b3886c866b 0x15b24f0c2e513c1)))) (q (q (q (w 0x196a3d6ca9f0f5a 0x2272608c2230bfa 0x1ff44064bc99792 0x5ac5f789688ffb) (w 0x1ff63fe86a897df 0x11e22e3c1550b8d 0x1b5c36e4c1386ce 0x24cc0b48b0a982b)) (q (w 0xf741af4c178eb6 0x2e0423d433d867a 0x1e043c687af08ca 0x1e0455f847a9833) (w 0x17f43484c1b8f1a 0x1a4a60fc2e7183b 0x25a2610c4f105d2 0x17dc129859900aa))) (q (q (w 0x30966058c2382d6 0x542cc8bdf0339 0xb8c5c68c230bee 0x1c7c5bb816b1772) (w 0x1b5c38d89b70e5e 0x1c8437487eb0fe2 0x2dac45186250cf2 0xe0411986a5114a)) (q (w 0x1b5e18483070616 0x203c4d78bab1149 0x1dc440746d78dae 0x37a36bc6d70d52) (w 0x26145e0834b0e12 0x37e299853b0e5e 0x201a3b8cc251231 0x16c0ce80cd02a6))))))))) (q (q (q (q (q (q (q (q (w 0x24cc5ed8233049a 0x8cc5e086e70fb6 0x1c8c3858b77052a 0x28b45d3424d9232) (w 0x14ec299834b113a 0x112c5bd434b80ba 0x1f545bb834b1136 0x1fac3f889850e5e)) (q (w 0xa4c11988a50cf2 0x22742268b7a8697 0x1dc2385c2930466 0x1a9c313870b0a72) (w 0x26dc397897d1352 0xa4c11987eb0fd2 0x228c149834b01ce 0x1c2e5d3889c8697))) (q (q (w 0x37e2b3853301be 0x27943f887d50fd6 0x26c23b8c6790fd2 0x2ddc3b8889b0126) (w 0x19e425587eb0e5e 0x202c452881f052a 0x2f3412647718a3a 0x1c7c45288990dd2)) (q (w 0x1fc43f489850e8e 0x227422680e70fd6 0x1dc41c0861f0c4e 0x14ec29e88a30696) (w 0x29cc353424d8a66 0xd2c3b8824d100f 0x24c607424d9146 0xddc2d6848f02fa)))) (q (q (q (w 0x1ce440f889b0956 0x201c30e80e70fd2 0xd2c3b8851d049a 0x1fd4073424d9146) (w 0x1b5c5dd824d0d9e 0x54c0ce40e7800e 0x2245ae81610fba 0x4402e813b014e)) (q (w 0x22639782950466 0x2ef20cec5c30b49 0x2e34212865907ae 0x11dc053424d8d46) (w 0x1c54605813b084a 0x1a9c31386df1232 0x1d7c29e853b049a 0xe2a053c05d0022))) (q (q (w 0x4ea1a5c9bb0802 0x2a408886df0e2a 0xeec22140a980c2 0x1bfc38a80888277) (w 0xc2431287210dbe 0x1aa43f286a50616 0x1c7c4f2897d0e0a 0x1fc43f487f3112e)) (q (w 0x243a044c6790fd6 0x226c049837b1606 0x18740ce836508f2 0x1aa4352896d060a) (w 0x1fa440f89e512fa 0x228c45286790112 0x2265dd85670572 0x225c008834b0499))))) (q (q (q (q (w 0x112c0548898833b 0x189c44b80a71136 0x1740ce89a90d4e 0x1da44be87050ebe) (w 0x1fa43f9872f0faa 0x159c33c87eb0fe2 0x29e4518bbb114a 0xa0c054c191001d)) (q (w 0x24c22b819d88aa 0x207c06f889b049b 0x1b0206fc3051016 0x24cc1a8846700b6) (w 0x227422688991782 0x8cc29e85331232 0xd4426f84628697 0x24643d0853f1266))) (q (q (w 0x114c44e438b8dbe 0x2f041c585390803 0xd2c44d844b1132 0x26a435388970c4e) (w 0x27944be875f01be 0x261439787470faa 0x19e43f587f10fd2 0x228c05388a50ace)) (q (w 0x1c0738bbb0112 0xd5c2fb8bb68113 0x37e20e8584814f 0x39e21580250ef5) (w 0x1a6a1a5c61f0d4d 0x324022438b8a12 0x24fa022c23300b6 0x189c353447786aa)))) (q (q (q (w 0x196236bc3090d83 0x251437146ff8faa 0x16c05389690e2b 0x1d7c5e082531266) (w 0x1baa3b8c16b0466 0x275c53447a18b0e 0x152c2a380388feb 0x243e3ba842a900f)) (q (w 0x119a044c0891075 0x5ac55349d79312 0x1614205844294e7 0x2bcc5e880fd0afe) (w 0x2a9e2848baf0d2e 0x1c7c5db8657033d 0xd541298733128a 0x44553889900c2))) (q (q (w 0x1a94534888b112e 0x226232bc29302d6 0x94c16f8061175e 0x1edc3988a731582) (w 0xae41498657101e 0x195e451816b0466 0x2a9e5c5850f0d35 0x29cc56088a105be)) (q (w 0x203c14387b70e62 0x195c5bf896d10da 0x195e45182b902d6 0x2d761a0840f06fd) (w 0xd44198807b17e1 0x294129805d0ebe 0x1c0c39886eb08ce 0x18414982330f02)))))) (q (q (q (q (q (w 0x275c3b8405d8022 0x1a94312872106aa 0x18402e880f0d52 0x226444d88970526) (w 0x127c24b84a9103e 0x229c4518657095a 0x1f6a02ec089000e 0x1bbc29f465792d2)) (q (w 0x1bbe0308bd68a7f 0xbfa32bc6571231 0x1a6c07e870383f2 0x1d7e27e857f0d2e) (w 0x21b25bdc5331139 0x1b5c5bf880f1566 0x1c84030805b010e 0x1dc412986fb1232))) (q (q (w 0x238444c823302d6 0x2dec44e85370a72 0x1a5c3058442810f 0x222c1be84d50af6) (w 0xecc03c84c3091e 0x1af400180450192 0x22842258899014e 0x24640b58a730eda)) (q (w 0x227444d85370a72 0x25143aa897d0dae 0x21c399872d0e6a 0xae43af8b7b1466) (w 0x110a022c8a30a3a 0x3f42698581080e 0x2bcc0fc82ff01ee 0x21e27e86970d36)))) (q (q (q (w 0x21c053cb7b1135 0xae402284970952 0x1c02e88a70a3a 0xe6422140458112) (w 0x15fc20583e30d06 0x17628484730b0a 0x19a022c0451075 0x12fa043c0c9018a)) (q (w 0x2e32044c7fb0eaa 0x19621ccc4e509ce 0x205436b4425884a 0xb1c499874b1232) (w 0x307c25e84e509ce 0x14dc1728233153e 0xe140cd46bd8a72 0x8c11183590cbe))) (q (q (w 0x1c6c02c81810b96 0x2464374875b12d2 0x1cc411982550e3a 0x16642c4858b176e) (w 0x2fa20c0c7b702d6 0x1db41f9808707aa 0x1f5448c81810dea 0x1fec3aa87451006)) (q (w 0x2edc398823304aa 0x1edc0b585990b12 0xc2c17285f51002 0x1f7c1498309060e) (w 0x25f4352862514d2 0x2fbc2cc40878ff6 0xc2c48c816b0bea 0x200439887b70612))))) (q (q (q (q (w 0x1a94312823305ca 0x278404387fb12fa 0xb9445187fd1146 0x6063838792810f) (w 0x1c84499805912d1 0x95432c89bb07a2 0x1f544be8599176e 0x1fec11187b70e62)) (q (w 0x1a4458688011006 0xb94119816b0bea 0x16645180870d46 0xb1c2fd80e509ed) (w 0x2a7c3488c1f0d7a 0xb9411989990e8e 0x45c01f891a8337 0xb1416381550b12))) (q (q (w 0x1cc43a2859904aa 0x1a4440087fb0f6e 0x1b5c4d4816b0bea 0x8cc2b3819b101a) (w 0x2fbc48c415585ca 0xb1c36b89a9022e 0x1cc43a2897d0b32 0x1a4440087fb0f6e)) (q (w 0xb94119816b0bea 0x21c451805902aa 0x2a92022c045000e 0x70202cc62506d2) (w 0x20ea043c14f03ae 0x14dc3524045808a 0x55631885a6822f 0x66e0c582a50361)))) (q (q (q (w 0x81e135820704d9 0xfce128898908c9 0x9ea2e5c2e509c2 0x8d43ee46bd8542) (w 0xbac2c746f58b16 0x1bee0b2892a8b1f 0x1c1e2c582350dd5 0x17607e810100b9)) (q (w 0x15ec2c281250289 0x17401683e7024b 0x142434b869b03f2 0x1c76338824e80bb) (w 0x1cce3db87310b32 0x1d2e2158c170eed 0x1c562c3871514e5 0x2cca3adc9b70fa1))) (q (q (w 0x1d7e16b82db042e 0x1dc632c897b0cf1 0x1f7e16b81eb05b9 0x1a5a3fec43f0b09) (w 0x2bec016881587d6 0xb2495c2f705f2 0x18624c4c2fb05fa 0x972519c029004e)) (q (w 0x5b452a4a9f80e2 0x15d409186b094ab 0x28b22bac149028a 0x24b249eca77127a) (w 0xdfa552c357069e 0x190c3574ab38b6a 0x2f40908146961b 0x29ac53b4b338182))))))) (q (q (q (q (q (q (w 0x20043484a6b80c2 0x1f263e4825096f7 0x1a1a052c1810149 0x2dfe24d8181855e) (w 0x5ac1aa89d704a5 0x5ac2b5825293af 0x16242c586b68ad7 0x2ebe4bf896c9757)) (q (w 0x1ed25dcc54d129d 0x16442314bbb82d6 0x2f822c8c9850fba 0x16443474bcd8c62) (w 0x72c2ee45919332 0xc3459486a697b7 0x2fa64ff869097bf 0x1afa02cc53b00b1))) (q (q (w 0x3b42324bef82ca 0xf4c2314bf181e2 0xc2c5924c0b87a2 0x303e16f8b14964b) (w 0x1ac260bc7db0fd1 0x1d341774c238aae 0x20c23d42ef8d86 0x30962c389128e9b)) (q (w 0xec2613c9ff0d25 0x13cc3474c29865e 0xc1406182d69857 0x30b629186a90982) (w 0x307253dca7b08f9 0xf5434742eb85d6 0x1aa260ec5ff176e 0x46e187826b0236)))) (q (q (q (w 0x16b2617c6290dc9 0x187c4b04c31832a 0x1b260b586c89867 0x29d22b5c0610ad5) (w 0x28b253aca2d0a66 0xac24c3c061130e 0x86416e4c358b7a 0x30e628f8a76986f)) (q (w 0x14fe35489a90a7d 0x1a2261dc34f0d7d 0x48404f4c3d8b6e 0x291e0098a46987f) (w 0x310629d836908f1 0x169a621c21f0655 0x13842324c458b66 0x31262708692988f))) (q (q (w 0x1ab2625c2f504c1 0xfd42174c4d8a9a 0x313e11e87dc885f 0x1ad2628c4d50d1d) (w 0x8441174c538632 0x43c08886a898ab 0x66e2db819a8223 0x11ea62bc4eb08c5)) (q (w 0x14cc3544c598a3e 0x317618c86ae98b7 0x25aa62fc53308f5 0x25ae0b589d70ce2) (w 0xa0a4ebc4e70d25 0x147c23c4c6180f2 0xd544c6896a98c7 0x31962d989d0931b))))) (q (q (q (q (w 0x29a2633c6610b01 0x49c04d4c698a66 0x2ef4217838898d7 0x191c5ed43898022) (w 0x2f6e04c827c885f 0x222a4c6c0611319 0x12a43414c6d8952 0x58c4964c6f8b76)) (q (w 0xd3c37d4c7182d2 0x14a42b646fb86ae 0x984155817698e7 0x190c2d64c7584ba) (w 0xa2c118873698ef 0x31e607c80d88e6f 0x19da63dc1f1045d 0x31f62c38c17982e))) (q (q (w 0x1fc263fc5330d49 0xfac1af4c818dfe 0x41407c82d89907 0x321e1968478990b) (w 0x322612f804b15dd 0x9ec13f812d0135 0x109c2748c729917 0x1f8e02787e2884f)) (q (w 0x247c134861d13ed 0x253449f49f7860e 0xdc40544c8d8cf2 0x24d2054c5a70b4a) (w 0x15b42b7841f01d2 0x6242d340e98846 0x10fc24e857a883f 0x1cc438e859a8847)))) (q (q (q (w 0xbf434d471d8f6e 0xbe44da4c8f9242 0x1c32648c69b0d2e 0x131425f811501ca) (w 0x26d417b869881cb 0x1c36648850f15f2 0x25a4065823f0fb9 0x1ba448c870f0d7e)) (q (w 0xfc070820b0dbe 0x130435483ff022a 0xb2065c791097e 0x3a649c3ed020a) (w 0x325e22d8c9588b2 0x326615582ad0035 0x1a4c2fd82e91469 0x16dc4c14c9b8d1e))) (q (q (w 0x7fe0ff86c0993b 0xb2360c6c50f99 0xbcc01647cd83f2 0x328612d8c9f85e2) (w 0x97c12d81010f99 0x1f360e685e08203 0x1732651c00b00e9 0xbd416a4ca58bce)) (q (w 0x32a61528684994f 0x11c04f4cab8b7a 0x16a204fc0c1017e 0x25f44d24cad82fa) (w 0x2e4e5c98c5a995f 0x32c63ee873b1285 0xd5432c875b0b2d 0x1384347475b8852)))))) (q (q (q (q (q (w 0x17a62f489169967 0x1a3a48bc5f51449 0x17fc3474a2589ca 0x32de2f58598996b) (w 0x32e633b894d0b35 0x2bba65dc1350add 0x297265ec25f008e 0x1845294cbf8bce)) (q (w 0xfdc20286589983 0x27944be874287ef 0x19d620286748e87 0x17f434881df0cb5) (w 0x189c18686a68bfb 0x3316215865e9987 0x331e195815b05b9 0x1a22664c079133d))) (q (q (w 0xd442314ccb854e 0x13d4349435189e6 0x1b1e363878a999b 0x333e354811908f5) (w 0x334627384e51265 0x28d2669c6050d2d 0x55c0bb4cd58bf2 0x96a66cc27b19af)) (q (w 0x166466dc2df02be 0x33762f585871482 0x11e266fc17b02b9 0x1b1e29484eb0d8e) (w 0x32fa3ebc2310fad 0x1f743c54cbf8b0e 0x1b06360862e99c3 0x5362c5814d0b31)))) (q (q (q (w 0x338e1aa84eb122d 0x9ea672c23104d9 0x26142314ce78306 0x33ae038826099d3) (w 0x1772676c2df17d1 0xbd434f4cef839a 0x33ce0ac817699e3 0x5ac5db89811581)) (q (w 0xb943484cf5850e 0x1c4154825e99ef 0x184144825099f3 0x33f617287c899f7) (w 0x30664008c191009 0x33fe049829f04fd 0x16a2680c31904f5 0x12143414d0382ae))) (q (q (w 0x148c26d856c890b 0xb7c029825c9a0b 0x34261838b669a0f 0x1772635c04d18d5) (w 0x281c01c4d0b8c86 0x34363268038940f 0x8545cb4d0f8642 0x76e0ed85c6972f)) (q (w 0x2e622e3c41916a9 0xccc5c84337866e 0x2e462c38ca496ab 0x2eea535c28914d5) (w 0x1a840034b99852a 0x11612180449777 0x14622e5c2330b95 0x295228ac5150052))))) (q (q (q (q (w 0x8c453545198bde 0x29ae1218bba94ab 0x15aa022c6a10089 0x8e44fb456b8526) (w 0x2eee10e803893ef 0x2b42652c0190365 0x4b44b34d118642 0xe941f183629a27)) (q (w 0x192c35743e38746 0x345e32486ac9a2b 0x9ea68ac31f1a29 0xf6c2224d19830e) (w 0x138446d4d1b880e 0x228a3aec75d1182 0x347634788db8bea 0x146a68fc5f51121))) (q (q (w 0x282c347451b804e 0x214c11c88509417 0x34861e0837e90a7 0x153c691c64f0071) (w 0x2acc2d34d258832 0x82c1ff8a1e9a4f 0x1d5435486a5097e 0x2a545144d2992fa)) (q (w 0x1f7440686aa952b 0x34b60c985a69a57 0x215a697c1850361 0x79c1164d3199c6) (w 0x34d6221857a9a67 0x9c2045c08b001d 0x1cfa138c3070472 0x81239fc3070472)))) (q (q (q (w 0x1e042314205880e 0x6425a4d379002 0x34ee11c8c7c9a73 0xb6a5c1c2391705) (w 0x193c35a4d3d819e 0x3506005809a9a7f 0x350e019803706fe 0xf0a6a2c5b70b4d)) (q (w 0x1a5a6a3c40f0682 0x26245c54c8f991e 0x352e28185051a93 0x141e283850b0059) (w 0x2ce2285c21d0329 0x344c2d34b398262 0x134a689c27f0b52 0xb3c016893b0776))) (q (q (w 0x17726a6c2f905ee 0x12bc00d4d4f9242 0x35462da83a1073a 0xc026a9c4eb1451) (w 0x316a6aac1f5020a 0xf942214d5792fe 0x9826acc57f0b06 0x262434c8d5b83ee)) (q (w 0x32de2c38cb69abb 0x16aa6afc0fd153d 0x16c431d8d6186ea 0x71c067802c9ac7) (w 0x31e26b2c2d505ae 0x31e616d82d50252 0xe26b3c1e505dd 0xb5231ac6350c6e)))))))) (q (q (q (q (q (q (q (w 0xb409482f70386 0x26a450f463781b2 0x10542d64d698d4e 0x25626b5c64d0d6a) (w 0x25662c38a410bd6 0x2a4612d8a9104c1 0xcaa6b6c2f715f5 0xf8430d4d6f8322)) (q (w 0x258c2ee893903f2 0x35ce1d589349ae3 0x35d617c82f70059 0x9826bbc64f0d5d) (w 0x1a626bcc17305f6 0x6c1cf4d7b83da 0x24646688c9a9afb 0x1aa44d485390dca))) (q (q (w 0x1b5c3f58999183e 0x326a668c7e912fa 0xc2c60f83990dca 0xe6431281168733) (w 0x26644be86d719a2 0x292208bc7eb0fd2 0x1bcc2d443998bca 0x1e9434b46f38b4e)) (q (w 0x5c412d4cd18d36 0x360618f8d3e9aff 0x29b26c1c1eb03a5 0x276e26b835513b6) (w 0x1a5c6c2c5111311 0x128c4d94d878d32 0x28643d28d869367 0xa46148886c8f4b)))) (q (q (q (w 0xbdc59a4d87903e 0x178c3a98b96966b 0x362e26b8a789b13 0x19da6c6c18b04fd) (w 0x18ac6174a7b94f6 0x363e1148668985f 0x9ea6c8c64d1a45 0x36560c98d93863e)) (q (w 0x281a6cbc40906fd 0x2c6a6ccc5a70326 0x9c0bb4d9b9332 0x367e57780751b3b) (w 0x2d126d0c10300e9 0x368e0c880390c9a 0x1b726d2c29d1611 0x7cc11647178e2e))) (q (q (w 0xe26d3c66d0cca 0x255a31ec63b0c7a 0x36324abc4190262 0xdec2d64da98546) (w 0xc5418b80389b57 0x36426d7c37d1b5b 0x172c4534d918132 0x31122e5c0611106)) (q (w 0x19346b04c458c72 0xe26d8c5b91ac3 0x19043574db38642 0x36de13c85ac9b6b) (w 0xc846d18455001d 0x36440ce4db9863e 0x67622b8db90d6a 0x6742ac855b1a45))))) (q (q (q (q (w 0x2b4656886ae9a47 0x6742ac855b1a46 0x2ce40f581d0833b 0x1ad22acc12b05ba) (w 0xe82691c3210a9e 0x86c0ca4d919436 0xf2606283c89b73 0x34ba6ddc6431389)) (q (w 0x252c1284d2f82e2 0xbec30886989297 0x36fe2fa8a5c9b7b 0x37062f38587128d) (w 0x370e096812705b9 0x13da69ecc9f1a79 0xbe40164dc587a6 0x3726275889e9b8f))) (q (q (w 0x9a26e5c68f1132 0x35d434f4dcd8462 0x17a627585e89b9f 0x1d26e8c5871971) (w 0x374e12d82610552 0x23a26eaccbf11e9 0x375e47e88d30a52 0x1aa26bfc2ab1afd)) (q (w 0x15542694dd9901e 0x2fc07d80769bb7 0x8cc4ef4ddd817a 0xd401b832893bf) (w 0x4c409484d29bbf 0x378e11c886c9bc3 0x379610f82170bb9 0x23ea6f3cd870cf1)))) (q (q (q (w 0x37a63f388f50bce 0x5726f5c31d0071 0xac1804ded8392 0x1fdc4814def8052) (w 0x1f9e3f386909be3 0x23f4477858719c5 0x232c47b88bb1206 0x37ce48388a499c7)) (q (w 0x30c26fac0d5001d 0xaa412e4c318b6e 0x37e619d837e9bef 0x37e204bc097001d) (w 0x1ac007438f871e 0x37e601b832280d7 0x37ee4448a771039 0x106a5f1cbe310d1))) (q (q (w 0x236c34844498892 0x9826fec80d1332 0x8e44a34dff993e 0x19dc23188c69c03) (w 0x1eec4a2898f0fe2 0x251617288548f77 0x97a54bc529152d 0x26542314e03853e)) (q (w 0x381610f86ac932b 0x381e444807f1039 0x982704c29d04bd 0xb2705c103020a) (w 0x4c401c4e0d89fe 0x384609680389c1f 0x219c43f87d71061 0x71c2f0487f91ae)))))) (q (q (q (q (q (w 0x23cc49f88f89c27 0x230a70ac7bb13e6 0x1eec70a88c5127e 0x385654288968f77) (w 0x283a70bca291141 0x24545144e198a02 0x37c647b89031be2 0x3043ce8c3f0179)) (q (w 0x1e760c98282817b 0xa0c13d829f0fc5 0x214e5678852987f 0x292e44d8a4b113d) (w 0x1782567c5291371 0x1c44141c5838a 0x15f408f80d69c37 0x192c01c40d789a6))) (q (q (w 0x35e2a280d69c3b 0x21aa70fc2b50f35 0x2d640074dfb9bf6 0x179c7004e218072) (w 0x3bc4f94e238b0e 0x1c5c0b74e259402 0x233c27588bc82df 0x389e0308a008e2f)) (q (w 0x20a2714cb5b192d 0x6341414e2b80fe 0xb1c10181c0831b 0x78432c41c18592) (w 0xa7412d41e18cba 0x134c08f85808593 0x49c269465d8a8a 0x1340074e2d825e)))) (q (q (q (w 0x239c62b88c2809b 0x23c01c4e2f91ea 0x38ce4a288829c63 0xab403a4e358d26) (w 0x23a271bc26104b6 0x49271cc8fb09d6 0x11442a4e3b854e 0x22a471fc8831c7b)) (q (w 0x64e0c9827a9c83 0x226a2b0c0370ac1 0x38b404d4e438a52 0x390e721889e9c5b) (w 0x134a6f6cded0071 0xe2722c0d30a8a 0x56c2d64e47885e 0x392e4cc87e69c93))) (q (q (w 0x96a726c4eb1185 0x2bba727c2610166 0x37b2728c681095a 0x2282729c171030a) (w 0x395e58a8e558bd6 0x231272cc1cd05b9 0x8c438a4e399c72 0x39762da83609cb7)) (q (w 0xe272fc1c302b9 0x398e6f68e61831e 0x399620a84190b59 0x21e4733c16b0e6d) (w 0x39a64798861108e 0xe4735c0d305b9 0x39be16885e09cdb 0x39c620584190cd5))))) (q (q (q (q (w 0x39ce01c81951cc9 0x20ea72bce57114d 0x207a147c86d051e 0x29a44514e7594ee) (w 0x187c3ad4e779142 0x1fbc4504e798b0e 0x26344154e7b9caa 0x22cc42388611186)) (q (w 0x1fbc5db88469cfb 0x39fc3f788609cff 0x203c740c7b71cff 0x3a044004e839bd2) (w 0x393672688e69d03 0x22e44648e7911d9 0x13ac4384e7991ea 0x1f044b04e8590ee))) (q (q (w 0x37a473c88fa9d0f 0x3a261538e2c9cf3 0x1a9440689991c2d 0x3a3629488d09d17) (w 0x3a3e46084291155 0x22a2748c4c90fbd 0x161c450480b9016 0x3a560fa83029d27)) (q (w 0x383228dc02b0a35 0x37945914e0d89f6 0x27be4f786a69647 0x22c274bc555129d) (w 0x22e474cc8ab09d6 0x1bfe21486fe9d37 0xb1274ec53d0d55 0x3a74fc2e50466)))) (q (q (q (w 0x13cc51a408d811a 0x1f144084ea189ea 0xd42a28a3e9d47 0x2c1658288829d4b) (w 0x1f72753c16b196d 0x512123ca41048e 0x3372754c11f01e6 0x30a266ec9b71332)) (q (w 0x2fc43494ba39746 0x7a46794c2989ea 0x32d62778cb499e7 0x165a666c2ed1999) (w 0x262434f4eab87b2 0x359459a8dc69d5b 0x24642168a5e9acb 0x10b601289330ef6))) (q (q (w 0x178252fcd3d0059 0xe3252fca5f0776 0xd5444c40138026 0x34f62758898871b) (w 0x1f6a6e3c58f1469 0x92c2334eaf8466 0x3ace227800e9d63 0x3ad60df83b10ba9)) (q (w 0x3ade45685291161 0x2236446823310bd 0x4a75cc24b1401 0x2403a40138daa) (w 0x299e53384d29d77 0x19aa75ec21705ad 0x56452f4ebf841a 0x3f412e4ec182ee))))))) (q (q (q (q (q (q (w 0x7340ae4ec381f6 0x352e6a58c8e9d8b 0xaa403681431679 0x2db45c74b3d8956) (w 0x140c6ba869896db 0x3b1e1198912971f 0x1414764c9390d35 0x16c37d4ecb9242)) (q (w 0x1a6034800e8df7 0x119423383551d35 0x3b362a986ac9d37 0x220c4a2c9450d21) (w 0x22646a9889e9d9f 0x229c768ce171c9a 0x113433b87eb1332 0x3b5618f86ae9da7))) (q (q (w 0x8e41634ed78c82 0x393672688f49db3 0x299a76dc1230645 0x23ea76ec02907da) (w 0x135451148fb9baa 0x266468e4dd59bd2 0x1ec276fc6770fd6 0x87c6d94ee1877e)) (q (w 0x3ce0798a669dc7 0x3aaa25ac4b51af9 0xd46fc4d7d87aa 0x3aae65f88a29bf3) (w 0x1f044508b911145 0x23444a1882a9dcb 0x3ba620983c49dcf 0x226442a8a87103d)))) (q (q (q (w 0x3bb62758a0a9dd7 0x712031c0630df5 0x71649d84c70c1a 0x228237dc3551c01) (w 0x55c007495b92b6 0x1de27f80769c03 0x1d5a777c4ad13e1 0x129c05e4757895a)) (q (w 0x347205ec071055a 0x98269bc3551a6e 0x22ea778c1ef03e2 0x3bd64658ef386aa) (w 0x186a77bc9ed1489 0x8cc42a4ef987da 0x33261828cc89df7 0x3b7277ec1f704b5))) (q (q (w 0x26241f083e70cba 0x3b7627e8a570d2e 0x2db277fc78508c5 0x16025b6c8851d6e) (w 0x3f451f84d3080e 0x7dc34c440781ee 0x1a1c05b84b29e03 0x3c1638a883a9e07)) (q (w 0x1e0444b846b103d 0x252412e446b9002 0x3c2615786889e0f 0x3d403a4f0b8936) (w 0x380457740f58092 0x322e22d84591916 0x207a786c1f50059 0xa4c4c64f0f8512))))) (q (q (q (q (w 0x251646d8944931b 0x1a12788c2a10d09 0x12b46654f13855e 0x12b4156868a9997) (w 0x3c5e2568f089e2b 0x3c6642a8eaf1105 0x2d063378b410881 0x3c6e4418b1f000d)) (q (w 0x21223adc5e70eb5 0x218c41688b50ad6 0x203456f8ce89e3b 0x2bcc20382fe99d3) (w 0x3b7452b869703f2 0x126c344440789fa 0x22843ad88969e3f 0xf8430b4f21913e))) (q (q (w 0x3c9601f81c09e47 0x1f8a649c1f91925 0x90c6f9448b8916 0x3c9e23a88e08fc7) (w 0x29b267ec23319f9 0xac6ae4a6d89ae 0x156601985589abb 0x1726b8c1cd1ae1)) (q (w 0x14ec657405d893e 0x36e31b80da995f 0x1b9a06bce4501ad 0xf846a34637880a) (w 0xe410b85e31bca 0x4c4373c9c10b5a 0x1ab42a1854d0d5e 0x2be46684d478c86)))) (q (q (q (w 0x156c3734dbd9b7a 0x3b3458689c90d5a 0x4c42ac455b8c86 0x1b9e2b38a6a8ab3) (w 0x36a535c4531915 0x1a0471d40db8012 0x322e60f8c9a8d03 0x326e01c8d110319)) (q (w 0x21b271dc5bd1e25 0x17046544ecd937e 0x19b457686669e27 0x266453f8f0695db) (w 0x37ac3584a7f930a 0x13ac1188a0a9e0f 0x23bc48188810ff2 0x16ec3444a0b9196))) (q (q (w 0x18c12745bb895e 0xc1430e861480c7 0x1a62127c6a90d4a 0x140c2828d75136a) (w 0x146c77c4f299922 0x3be62e08f088a37 0x3c260698e59192d 0x15ba5c7cb8f0d2d)) (q (w 0x3cae2768137826e 0x2544611cc230071 0x155c18e86b09e5b 0x540b3819e9e5f) (w 0x74200ac6d3146a 0x132c16c41678fbe 0x3cc611e86be8997 0x229a799c31919cd)))))) (q (q (q (q (q (w 0x8ec61d4f359caa 0x1e043758463047a 0x2d365a68cf2847b 0x384a3c2c7851459) (w 0x3b2c5c744cb8996 0x280e0498a029877 0x1a0a709c1f90605 0x3cde24c8ecb8b82)) (q (w 0x5ea79cc1f702f5 0x3c844514f3b83ea 0x1a7c1f78d749e43 0x346618a8d189e7b) (w 0x3cfe4b889c1133d 0x23a4458847711cd 0x3d0e4be896c9e83 0x3c7a7a2c7111105))) (q (q (w 0x13ac70b4f1f855a 0x3d2611481b29e8f 0x1a4c34885eb1c99 0x3d3604c80389e97) (w 0x219c426898d1171 0x15aa418c8c91062 0x207c41d88550462 0x8b22b5c86d112e)) (q (w 0x213633786650426 0x226275ecebd05b5 0x61c0d94f4f9e8e 0x25b445441878452) (w 0x9c30d422992fa 0x12b40a24f518052 0x254c2c0857b1c8a 0x2e3c17c8d7507ce)))) (q (q (q (w 0x3a925c7c4fd14ae 0x225a7a9c57d07b6 0x4ec2be4d379a6e 0x4ee09180351bc2) (w 0x39127aacd7105b5 0x33ea722c0d31ea6 0x72464a4cfb8462 0x15dc7524f5388b6)) (q (w 0x33c74a4f57887a 0x2eec16e82d5035e 0x3d6601980370432 0x1a0a7adcf5305b9) (w 0x7c416a45738ae6 0x1a0a0f3c22d03ce 0xa845354f5d895a 0x3d8630a8c949ebf))) (q (q (w 0x38da58bcb170d51 0xb5406780d519e6 0xf842694f6385ae 0x3d9664f82cf1926) (w 0x21b27b3c4ad1d51 0x15f273ac89b1cea 0x10e40924f698866 0x3db611888549ed7)) (q (w 0x203c7b7c78d1ce9 0x15140918e449ee3 0x3c5e2de8f169c8b 0x32962e082af1949) (w 0x3dce2d384170b51 0x16927bace911275 0x3a7bbc413081e 0x16927bcc37f12be))))) (q (q (q (q (w 0x3de27bdc5a91776 0x22ca7bec45b08b2 0x161c7904f7f870e 0x3e0644c8f219142) (w 0xa945844f838c3a 0x3e1e306869e9f0b 0xeec34f8e6f09a5 0x6ca6b2cd650c16)) (q (w 0x2952737c689072e 0x2154436881f0a52 0x226444d889f1152 0xb5465282df1f13) (w 0xcc7a982131ca6 0x3c0c285a70ca2 0x16dc22d8d6508b2 0x132a652cf851efa))) (q (q (w 0x24ec2828921038e 0x3292265c5031aea 0x56c7354ca59eea 0x3ce2729c5ad1c42) (w 0x38a42688f3d194e 0x394c3288f5b1ea6 0x11641bf8361001e 0x359422d8ca5088e)) (q (w 0x63c0ad8e6c9cd7 0x329c0bd4e6d8b4e 0x3d4c71482d505ee 0x11640078e6d0ca2) (w 0x116c6b28e6b0b6a 0x2ec44774ca5994a 0x359630f88c29763 0x3882652cf751949)))) (q (q (q (w 0x3ce61bf8e6b97ea 0x3c5facbf50c29 0x3df622d8f0908b2 0x134416a83ef1e19) (w 0x3d6c7a98e29019e 0x3c1b08e530ca2 0x3df4309845b08b2 0xdfa223c447194a)) (q (w 0x1942223c44708b2 0x8762d485a5043a 0x33c16a82571d29 0x19447148f5b1ea6) (w 0x8741b8800f1cda 0x3df422385b50d0a 0x391a223cca508b6 0x2af444c4f0d9e12))) (q (q (w 0x25f473b8dd71d6e 0x338c73c868f0ff6 0x146c26a8f0d1bd2 0x19427a9cca5088e) (w 0x3c73684c9186e 0x16d4786821d06e2 0x116c223851b1ea6 0x19147b04447994a)) (q (w 0x3e0c2d24c3788b6 0x3a22652c447186e 0x296c581827b0826 0x26344194e898322) (w 0x232c45d8869109e 0x106c1f386969e1b 0x16b458e8d75076a 0x3d4e223845b001e)))))))))) (q (q (q (q (q (w 0x1a6c17b82d119bd 0x3d4c2d0841309a6 0x116c0078ca512be 0xbd47b14ca5888e) (w 0x116c007895f194a 0xc9c5e88f80994b 0x8c44364bd19152 0x35fe6bf8f629ea7)) (q (w 0x365c2078bd11e79 0x111c61b8361194a 0x32965ec88b297a3 0x1bac2c385951186) (w 0x372c4008e810f6e 0x21b47c08be30462 0x39e46f4895f1d12 0xe3475b4f3d99c6))) (q (q (w 0x6144be8e811cee 0x3a547a58e5f0ff6 0xb40e182d505be 0x103c1f784d3019e) (w 0x116c0078f3d1b2e 0x184c6f4845906c2 0x111c61b8ce31cf2 0x2ec430f8e8c871b)) (q (w 0x25f473b8dd70cb2 0x200c3fd841d0faa 0x327c7a583b507de 0x37a44af8f6305be) (w 0x2ec66718e790c26 0x103c1f78c9f1afd 0x184c1c68bb11b2e 0x1164007836117a2)))) (q (q (q (w 0xe36223845b186e 0xfbe59f84cb0a35 0x3adc55e8c331185 0xb740db8e771bae) (w 0x1fec3e2897d0992 0x338c73c868f1006 0x13541f78f751bd2 0x228a1c6c447071a)) (q (w 0x251a1f7c8a10bce 0x21b445085871eda 0x17a445144cb87de 0x228444c889f114e) (w 0xd8c1f584cb19e2 0x3a244af8d51068e 0xdd422d8459001e 0x16d4503840d0c8a))) (q (q (w 0x111c01b8035071a 0x257c5078d5086c7 0x10341b18c97001a 0xe342da8375140e) (w 0x114c2238037006a 0x22d452688b286c7 0x2a5a1c6c8ad1162 0x239c46888f51c9a)) (q (w 0x239c7bf88f0888f 0x146e2dd8aee8997 0x17a604e81490265 0xc0c35e851b055a) (w 0xa40828a3e91eb 0x56c2d4837f11ea 0x1f7c16b82dd02b2 0x39b401c863101a6))))) (q (q (q (q (w 0x16bc64b800d142a 0x22b247acf2908b6 0x13ac363846306aa 0x21dc51d8828952f) (w 0x97c1568a97119e 0x1e3444c8e9b00a6 0x229c7a588010f02 0x13ac1aa8df084bf)) (q (w 0x232c47788bb1206 0x2bfc2f28e1304be 0xb7c1b285af03ce 0x56c58e82dd019e) (w 0x380430a81850322 0x281c2d28379001e 0xd401b863b1ee6 0x3ca422d85af11ea))) (q (q (w 0x24820f3c45306c6 0x73434f82db019e 0x1a9a0e2cd4d038a 0x2b1212fc5cd1d46) (w 0x187c11888d31bae 0x161c436825f17c6 0xea445483ef1142 0xbd46ba850309a6)) (q (w 0x36b4182815b05b6 0x114c0e2821d06ca 0x194212fc1e7192e 0x34c12f4363843e) (w 0x7141b185a71382 0x134a12fc1e7192e 0xb6c6ba850312a6 0x38842d680d302b6)))) (q (q (q (w 0xd8c12f85b506fe 0x325c0068453038a 0x169a0e2c1e708b6 0x97e7bd89c112ce) (w 0x218c42c8d3110cd 0x9a4338823110be 0x1a9c407873d10da 0x257c0be8d511152)) (q (w 0x12bc7c4469f8b52 0x286c30e869f06fe 0x346c1dd8c9f1ae2 0xa143418453001a) (w 0x178234fc2df0d0a 0xb6c34f8de11926 0x34c6d68305039a 0xd2c454469f84be))) (q (q (w 0x1fec4be88a110b3 0x229c16f86911146 0x169c0ad82db1bd2 0x97c069869f06c6) (w 0x79c64b81c5060a 0x5ec7b28a5e8d3f 0x35c42d0815d03ea 0x114c79c80d305b6)) (w 0x3400481e7039a 0x1a7c2da85b7192e 0x10cf 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1144037462735388731),(9,118486831746674119514849304),(10,64473561576999749432685049346540142616),(18,224855228514332),(24,222656339492894),(34,1080956278068961333),(38,106663500800151),(44,572019280922140745),(46,9335174029560744943768),(49,762596756419381989147266138133),(52,873797844385079445),(53,959373385405841557),(59,68010231800608349406535826),(67,1342130966160039973),(68,1715923141249425482),(69,873787398823288983),(70,873798943896707223),(75,968380584794800279),(79,534854781291855223646099546248),(82,12654718649889257062408),(83,119861129764959),(84,1071984268153381010),(94,616558824954601489610138919048),(101,8458710629300250970653815149707285),(107,4564086920635569966909660834529426),(109,9335034398176925941915),(111,1013430876934242385),(114,7017946483096804039786753329315858),(115,29017208394613598349262876),(116,58488567355925535639224927048329166878),(117,12987016787982039982109),(121,549711876443371380334719647899),(122,116558635663509),(128,1067465274222354596),(136,210015244001311),(137,4650170895791877926315896559753130433489109010),(139,13909417057456738754619),(141,115463853326510728799469599),(146,8302025743848535457944),(155,12986944728738600034329),(157,39881606796944455508627374547540631711),(166,195720317820963),(170,132506923630758),(179,70729171052472615656767642),(183,22971509232241996432949276),(192,136903694557337),(195,72846340749794557503545480),(198,855784546259722390),(201,104465954169007),(205,1121496923871936648),(206,17114521783),(224,6369414459848786694579663816376346),(226,42208120932367486215750652018629918907),(237,1342132618984276011),(240,1657386792661942317),(243,628948803854385454864787816635),(254,6287735160944980050885271418634268),(255,1720444884227596335),(256,10920972421984172711972),(258,123159329726664),(259,11437233557518980341782),(270,9372026982013452533958),(276,1860126296564482142),(286,15533946492997753020471),(291,126044536783329894592847909),(294,118210252169369),(295,14094370921041806483550),(303,127557174812830),(312,11437553315291882373142),(327,100066833408057),(328,100063678767129),(333,1540282755445907475),(349,132506923630790),(356,846777347407683748),(373,1711436585461260333),(375,2804179850670448672796),(402,139650796044470),(403,131957302050973),(410,1468227909583437895),(411,445897599628140562),(412,15385025950923876761667),(414,13624737989),(421,1720444884228071486),(424,1531292598487588937),(425,13577375657530682105897),(433,9372026984762365821119),(439,812187196398708364145649328153),(441,8302007728900203421846),(451,12101573072443377524806),(452,6815701749346197538292087801585689),(453,139103322153148),(454,945858734197292558247181410376),(455,1049456374747553989),(458,9150666055326954225830),(460,13577871053491706536009),(484,27505866598602031528951835),(497,70125667485961969869537416),(503,16108044397),(505,27808430067875769167003668),(507,1657386792527847503),(508,13577312606038266601520),(509,136902688047257),(512,1761370),(513,945885326617211867331729629209),(515,9335106467319795900602),(527,130857454395561),(529,8892344075504718618825),(530,13577312605488510771273),(531,106390158108042179646234701),(534,479136183784248833237107495046275626401817),(535,129758144192687),(536,71334925383002021839847620),(547,5111746643766348564519088959619178),(548,4868367632043137927903439725592774),(565,14057319787661210853429),(571,1603343596932210761),(578,136904768676039),(581,14966522007),(602,41210611658986027591526183109144150168),(613,812161209954471480855186022470),(620,12986944728738533318729),(635,29017651170518961221894172),(643,123709890928812),(645,1076460377775333538),(650,1135030266232520916),(652,195720250826797),(653,616566985167075970252709068946),(662,520009945263184042463282894520155323465752),(671,945824576950983527901086203934),(684,1053964920901877919),(685,17114685655),(686,1144037465621479638),(688,1144037465621446831),(693,60453006406314591116861525),(697,1121523865665396945),(698,1148537212796895384),(711,208915598319661),(712,1878069770264944690),(733,1121528811856789657),(739,1058468521871622306),(741,76169189234391357053116441),(744,109411956134739388129689642),(756,37222887106805422618046167463530528914),(758,195720251088973),(766,14021182889409192509485),(769,37480832969676653955743772),(777,138554573168874),(778,1071985916682657955),(790,12765570287404727853075),(794,132507192090782),(795,3501636242490319922691048324254520553920438300),(798,16175194270),(811,15237361913145902481426),(814,8302025745497803276447),(825,208915598368813),(826,188023938146383),(832,616564567795137668498136162460),(847,42208039780443733050292882023091126459),(859,213859441066002),(860,486442641530585108),(861,216058464321554),(862,1121500773102297254),(863,218257487577106),(864,4649079464412796272670),(865,220457182003228),(866,224855362748446),(867,38388006945224995593953350),(868,4612194979067524980777),(869,1661881595122647120),(870,544987237797265430),(871,3547445),(872,210564866252892),(875,1720444884227678255),(876,27203708975719462916685852),(877,3252549),(878,217708402933788),(879,220457316237342),(880,222656205258780),(881,28454961202),(882,213860246470686),(883,756674562896650293),(884,217708537167902),(885,28253634610),(886,28723396658),(887,1531270607449530393),(888,3514711),(889,1044952774717489318),(890,27984830499),(892,136902688039065),(893,3984938119418889068599),(894,421968579764885573702909716409178833223698),(895,15680241429891399819337),(896,3350807),(897,1067457028019355804),(898,3514649),(899,28253265955),(900,1531274456545533971),(901,737364),(902,139104395993275),(904,11437553315291949621270),(906,508965585322131497),(907,8265105231898758324310),(909,3252519),(910,15532464787827211018276),(911,3481897),(912,1765480878152605755),(913,3219755),(916,2804125800877313556508),(919,3416373),(920,3449141),(921,15532644931812305838116),(923,544968543952085028),(924,3383607),(926,3449143),(927,12655038424156780027926),(928,3547447),(929,227057674674255),(930,3383611),(931,3416379),(933,59152836550375828698353982977071194140),(934,1540282755446136863),(937,130857655943341),(938,3383643),(939,136904298651801),(940,2679109),(941,34156213169748532995465289),(942,1008926177526521949),(943,8744810636617775857818),(944,3252551),(946,3394583755667756359705),(947,3449161),(948,3481929),(949,3187019),(950,3219787),(951,136903493345433),(952,4464621033075992297528),(959,66526628192329),(960,3449173),(962,3615976216345591562265),(964,15348200029416862744649),(966,3449175),(968,3416411),(970,3219805),(971,136903493492920),(973,828761848514101396),(974,104465886994582),(975,4464364296557258154004),(976,28253708338),(977,11363757331797856657449),(978,139104395894965),(982,37782510954696409239478325),(983,3514721),(984,9298240007917838893258),(986,544994935116857380),(987,3449189),(988,2924885),(989,9150666053127594803268),(991,3383659),(992,3416427),(994,3481963),(995,139103993241788),(996,37782916629923850497703956),(998,1062978718233223331),(999,38387564232380472663433271),(1002,3481969),(1003,11437373172956055117849),(1005,27716763698),(1006,27985199154),(1007,104466155413658),(1008,1071986469458288813),(1009,136351656124469),(1010,1720444882952609847),(1011,1711499815500619836),(1014,3088737),(1015,195720318378052),(1018,1607854893543809118),(1019,13135225823437870047300),(1020,1144042956669296749),(1022,8892344074404938457248),(1023,1720475121737252923),(1027,123710025162926),(1028,68727597834332),(1029,139650191056955),(1034,139102986543301),(1048,76170148956027783652507772),(1062,8892393620597372190888),(1065,102266796671027),(1068,1720514703216435262),(1075,42208039780444639744657592994972156091),(1087,767598994579597709721581092926),(1093,16711876809),(1094,1008908583192756275),(1133,16107151469),(1136,1744982),(1138,229274548584466),(1141,139653010858079),(1149,9298240005711365873700),(1152,1139539913106489500),(1154,112161730027669),(1155,100067638714425),(1156,846776796510625849),(1157,828761848581218452),(1158,127556637761699),(1159,14315105791298295660616),(1160,1761442),(1161,66527030607922),(1162,3121509),(1163,563012082405703748),(1164,215509513912350),(1165,2877989338365145890834),(1166,1008922878186094661),(1167,1720444884026351671),(1168,139104127639708),(1169,33852911673072115048103966),(1170,572023680512303195),(1171,66526762426390),(1172,6161757490262521077810),(1173,1139527816935088315),(1174,2804202360970796040210),(1175,25692477869176789232009237),(1176,1540300897656692806),(1177,216059135492124),(1178,2878034374362090684444),(1179,1071985916615409820),(1180,1139541013624758459),(1181,139103053766828),(1182,28413151353713248679927833),(1183,195720653922372),(1184,140202699612334),(1185,93694961032856553415655449),(1186,1711499811876741179),(1187,59380205125682),(1188,186926976696405),(1189,4464382312605236477972),(1190,3088741),(1191,140203907596495),(1192,140201558532283),(1193,16980222155),(1194,855786745282977946),(1195,16040845503),(1196,563010433741979690),(1197,1630431716358078538),(1198,132506923385002),(1199,136902486597795),(1200,1630365194897940522),(1201,1071985917487964323),(1202,140203773190302),(1203,131404995747998),(1204,26374594578),(1205,107597534220988089853354004),(1206,1720477324451766366),(1207,16712081624),(1208,1121496924677259414),(1209,179775386009630),(1210,3137879),(1211,4685968442364122415166),(1212,1711436584387829820),(1213,3088753),(1214,3383679),(1215,25703686200),(1216,2924853),(1217,1121523865061073065),(1218,3416405),(1219,27808430067875769167003673),(1220,139101912670389),(1221,27808430049859721188638745),(1222,382846104058011673),(1223,3514709),(1224,100617462030486),(1225,27918278712),(1226,544986138151518264),(1227,1720444883154198590),(1228,3416445),(1229,3121529),(1230,17114734782),(1231,1121500773102297238),(1232,1724940787072729136),(1233,1139515171880214682),(1234,1720444884227965007),(1235,1531274456545533981),(1236,210015244378174),(1237,1121515067961417897),(1238,25569468472),(1239,3449209),(1240,999917878962102422),(1241,136905372639433),(1242,139104396091548),(1243,3416421),(1244,572023680512278584),(1245,210015244394575),(1246,136903694672053),(1247,3615985224644760625177),(1248,113262516822174),(1249,69827109437502),(1250,130857454723273),(1251,17114579151),(1252,17114521807),(1253,8892375593004656287920),(1254,1720444883154165822),(1255,1148521271623344282),(1256,130857454461097),(1257,3121493),(1258,115459278781731209726378008),(1259,1711436583984922653),(1260,208915598811228),(1261,3579078225700204445769),(1262,12987016787982039982112),(1263,11585118262331840045082),(1264,1711436585461309493),(1265,2877975834164675854366),(1266,3383639),(1267,210562785665094),(1268,572010484829044798),(1269,140203907703006),(1270,3137917),(1271,4686036005156035461182),(1272,136903694655641),(1273,66526628192324),(1274,15973269575),(1275,115463853646305335274045495),(1276,131400163336254),(1277,69827109306430),(1278,3407993),(1279,3121273),(1280,66526158290964),(1281,7932928714643200041113),(1282,544989436686442532),(1283,1071984268153307294),(1284,9408924972659309617328),(1285,5152356031837749663005164601884725),(1286,1085495067505197231),(1287,121510263562434),(1288,8892375587505420173474),(1289,1067481769648562348),(1290,132506721837219),(1291,8560118013149794607240),(1292,139104395894972),(1293,14228742341),(1294,264946674236744959268122492955),(1295,4132570630348928827422),(1296,486442642000486473),(1297,68727597793372),(1298,1711436585126027341),(1299,207264116547604),(1300,208915598762076),(1301,1603340847549161545),(1302,1531274456545533977),(1303,207266331328604),(1304,228704257622038),(1305,138554371817629),(1306,213310356422684),(1307,104465886945430),(1308,130855374209193),(1309,1540278906014588953),(1310,38552155674844440691946134637168885831),(1311,70730351792736862132076698),(1312,208915598762044),(1313,16712081592),(1314,1711436585126076501),(1315,99141657481123815221428248),(1316,13577312605488510935113),(1317,1720498217320177774),(1318,14093884491596361900119),(1319,59380204978212),(1320,210563725279268),(1321,486442641530626068),(1322,28412966877251568434323481),(1323,139103322202300),(1324,127556637876387),(1325,130855172759715),(1326,66527702040612),(1328,136904768397481),(1329,210019539738718),(1330,8560226109437798056007),(1331,67103500542403732950991004),(1332,1720444884228071518),(1333,8080628768573138313368),(1334,12986944727088997507152),(1335,106389641527147773230243913),(1336,186923151433801),(1337,1603343596931948585),(1338,314464578630037007611051024409),(1339,1540282755446136857),(1340,544986138151419924),(1341,66526292525078),(1342,1744986),(1343,15385413319319393894485),(1344,242661940067096226279310377001),(1345,4685896365526550503446),(1346,12987016787982040137801),(1347,93090424309049696622772249),(1348,1121523864994128056),(1349,4464621025928227291209),(1350,194069977014345),(1351,136903627546777),(1352,74961259975859206752632996),(1353,563016481123303480),(1354,4686036005155968368732),(1356,210564866080828),(1357,65289853400927223680278664),(1358,563016481458847800),(1359,959370087072440473),(1360,2877899259225504448536),(1361,119861130461347),(1362,3136257265096450080786),(1363,139103993340092),(1364,1540358630272188510),(1365,130857454346403),(1366,17114734814),(1367,17114685662),(1368,1657393389933281360),(1369,9187528005082104258754),(1370,1891580569482674205),(1371,210569832153175),(1372,188574767890526),(1373,4612194985665668808784),(1374,563012082002993225),(1375,12544200348019672162327),(1376,11363464597822077575204),(1377,23576045938027306682605586),(1378,441404446367858738),(1379,1139543212782231701),(1380,128656686538949),(1381,1148536116305387694),(1382,486442641530626098),(1383,4686017990756787740728),(1384,1148548760689107102),(1385,136905372655817),(1386,16711753881),(1387,14094897809208430526543),(1388,186931205439580),(1389,140202699579566),(1390,9408924972659376513193),(1391,13422469189),(1392,140203907539151),(1393,140203907309743),(1394,589329584625603915549041483934),(1395,140204444623063),(1396,20871659570),(1397,136905372377257),(1398,72846562326918766200946864),(1400,1144036913717919918),(1401,112712626946228),(1402,1540282755446349903),(1403,65289669010055928265121957),(1404,139103322218668),(1405,139103053717676),(1406,1076469725167837367),(1408,1720444882482815007),(1409,104465886896278),(1410,1720477324451766382),(1411,11585127268431583174682),(1412,104465954169001),(1413,107606351922296704683540516),(1414,17114685630),(1415,1630397080936497259),(1416,1058450378654703779),(1417,140203504943294),(1418,563016481123041336),(1419,4686036004055584063548),(1420,1724930340168327193),(1421,1711436585126076507),(1422,855787295844130979),(1423,136902687924377),(1424,1053958868621434964),(1425,1062978717293699247),(1426,1720444883153936415),(1427,1720444883153903647),(1428,11437481256048577101871),(1429,1711436584051974173),(1430,1711436584387518493),(1431,140202833797310),(1432,140202833830078),(1433,67707815720607179921850504),(1434,1139539911093215405),(1435,132507057873052),(1436,122608164495519),(1437,995399983871516829),(1438,8301940156211544694937),(1440,72846488539942471228522672),(1441,1085495068512084144),(1442,130856313807014),(1443,1891581668994244670),(1444,1135019818724262044),(1445,9298167940976408502452),(1446,1053941830285353125),(1447,4464526443736432287763),(1448,486447589332951090),(1449,132507124703430),(1450,337809559236395026),(1451,8892402629444485013660),(1452,130855172694179),(1453,131403384914083),(1454,117661368910023),(1455,819747501359702073),(1456,12617996332615760011289),(1457,34155733437280435375947804),(1458,1148540514956066990),(1459,11437260581316170539046),(1460,1144037465285902431),(1461,98967321780281),(1462,4543789650007942059266352194584629),(1463,445899247150415890),(1464,16711852233),(1465,186923084324941),(1466,16980344941),(1467,11363739317399145783337),(1468,1769967986112372780),(1469,230905831325756),(1470,10330856755609085313032),(1471,136903627448473),(1472,106389051217826611212771349),(1473,229255355523127),(1474,130855172759727),(1475,186923151433805),(1476,186923486978125),(1477,139103993036956),(1478,38386272807148185243189276),(1479,9335174021314206458043),(1480,1630365194897940554),(1481,4685914397519326462002),(1482,2804103275731411501080),(1483,102266125508775),(1484,544994935116832809),(1485,63477776521376308217160503456598032408),(1486,136904768413849),(1487,12544222869319833788441),(1488,8265136760400524181693),(1489,27203708975719463118012444),(1490,136904768676053),(1491,1794132),(1492,1720444882952609823),(1493,26106159122),(1494,119855291048031),(1495,6863008520379243937848),(1497,1531277205727518793),(1498,871582328814331690534245572632),(1499,1603340845535633449),(1500,140203907621071),(1501,131405465313438),(1502,12101424440460393652249),(1503,1540282755445858323),(1504,11363577187812761837597),(1505,164712784203381060304669810682378391371804),(1506,136355146301539),(1507,11274723365),(1508,737366),(1509,128657222557782),(1510,132506923491529),(1511,131957099847791),(1513,16711868617),(1514,16711868488),(1515,186922681573396),(1516,1603340846676647972),(1517,968378385838825631),(1518,1540300898059345942),(1519,115463853326510728799469615),(1520,132507124818121),(1521,9372026982009962094644),(1522,128654940856372),(1523,90069069184355891866329122),(1524,68727597793340),(1525,12765583799854018551837),(1526,544968544220520489),(1527,1787965339506876434),(1528,186922681475101),(1529,196271215050812),(1530,8670897560632882913438),(1531,16040943774),(1532,119855156830301),(1533,129205905178782),(1534,767561210961707746907247755289),(1535,99136086609449551277662233),(1536,1531277205324603421),(1537,94902964501753398823133203),(1538,1745058),(1539,14295687335),(1540,15704399981),(1541,186922681638989),(1542,2892123),(1543,851249057170817080),(1544,13577366650333440614441),(1545,1540282755446284355),(1546,145690391314460),(1547,8120975410),(1548,115153763410032676890648601),(1549,127242910916704578211946521),(1550,14021128846211247677481),(1551,1711436585461309485),(1552,1711436584387567645),(1553,1148538315328700590),(1554,66527634587698),(1555,68727597662268),(1556,1711554783766814749),(1557,1711436585125978189),(1558,945890769034245210117151359067),(1559,1751970081485447198),(1560,75264413970637328915742882),(1562,75264524651094624347521176),(1564,12618009845614806229017),(1565,139103993290939),(1566,136903694680233),(1567,8228211731660604350630),(1568,1540300897388191817),(1569,1144045709810909342),(1570,140203907162278),(1571,1531292598890307604),(1572,1711436583985127484),(1573,1139513522209980564),(1574,140203706294479),(1575,229254751510547),(1576,208922041360492),(1577,1148548761762881719),(1578,131954214576300),(1579,1531292599292960836),(1580,1540284404982276118),(1581,1720444882751512638),(1582,140203705983159),(1583,1540300897656692758),(1584,104465886920727),(1585,1540284404982276166),(1586,132507124555945),(1587,72846599242925462586622112),(1588,14093884491596361850967),(1589,117658147291287),(1590,16711950537),(1591,136905372737737),(1592,2804202359321729925138),(1593,12987079838376689066064),(1594,9187325324954648723604),(1595,140203504746662),(1596,8154442768665032343698),(1597,131954080358574),(1598,8121049138),(1599,1720444884026613847),(1600,1697919189308506192),(1601,130305551278274),(1602,995399983804268701),(1603,1540282755446251587),(1604,954864288220348568),(1605,14316384837784073633851),(1606,544997684500004920),(1607,139103993299125),(1608,139104395952315),(1609,15906611389),(1610,14698168466),(1611,1794210),(1612,136901614280841),(1613,9408767319731363627158),(1614,136903694655657),(1615,112162871140533),(1616,918837140670292132),(1617,954870333856481429),(1618,107603031922707798835240996),(1619,1139515171880214698),(1620,136904768413865),(1621,136905372393641),(1622,15570878503),(1623,1860056472676393039),(1624,29621892593281207156228121),(1625,1711436585126027349),(1626,208915598680141),(1627,195721459228708),(1628,66527030706212),(1629,12986944728738600050713),(1630,7822248249101095469207),(1631,66528037658660),(1632,3984938119418889019417),(1633,1720444884227645487),(1634,7464758664006353824778966415245360),(1635,628930063954438724548272832666),(1636,1121496924676415511),(1637,1121523865665069209),(1638,1711436583582212125),(1639,14094852773211955453983),(1640,139104395952309),(1641,139104396075228),(1642,1747458785142210588),(1643,94569275646117),(1644,7010591510957923827877),(1645,101167216959525),(1646,1878102211830980715),(1647,6641602579141110317219),(1648,23019143218),(1649,628949711139100022139682095230),(1650,11437233557519181594646),(1651,855785096552456355),(1652,210569899245653),(1653,959370086870974617),(1654,103912238424172),(1655,1071986469458370723),(1656,1139540462862295221),(1657,11476992165),(1658,32643506157037429142757417),(1659,1711436585125765173),(1660,959366237774971033),(1661,11363577188362450542617),(1662,4612172439626495467540),(1663,968374537346662553),(1664,1148520721666203814),(1665,127556637728931),(1666,12987079853770187432016),(1667,101167216959509),(1668,11437553315291949621286),(1669,140203572158634),(1670,140203772985502),(1671,1148549309438288046),(1672,140201558532279),(1673,1044940129259937958),(1674,140203504623791),(1675,140203504943311),(1676,842274297670394025),(1677,131956429430987),(1678,208923316428892),(1679,1080966173539803194),(1680,71032472540147332377280711),(1681,1148548761964175519),(1682,140203773403359),(1683,75264413885073335183229094),(1684,1022576859977044977297635631134),(1685,4685968444563615367218),(1686,130857454461103),(1687,8560118012049813168264),(1689,97318457401512),(1690,594279229125681134248801173704),(1691,1080973870121058389),(1692,614085967338297850455674658953),(1693,66527634612279),(1694,116556621946973),(1695,140202632265903),(1696,963877533245440151),(1697,7896107292886314451095),(1698,136905170952358),(1699,17114685665),(1700,1139539912032690332),(1701,139103993290933),(1703,1139541563380416668),(1704,9187415407944057520296),(1705,1711436585058967637),(1706,1135028614817333413),(1707,4686017980310755983416),(1708,72543851211628798138712224),(1709,1067456477927940244),(1710,139100369035412),(1711,7859141737248313286809),(1712,1148545462221480102),(1713,132505044328614),(1714,8634031059443645276244),(1715,4021732515179359797276),(1716,115457101750653244953444382),(1717,140201625632934),(1718,1139532216055341243),(1719,9371806272642000117918),(1720,8855509141297200324771),(1721,264946674347497482404600463388),(1722,139101912670395),(1723,17114316975),(1724,1139510223138218132),(1725,139100838797483),(1726,195719647174733),(1728,140202632208559),(1729,1053946229137195179),(1730,1139532216055341237),(1731,100065759666233),(1732,1071985917487956135),(1733,4464548965035050205204),(1734,101167352062102),(1735,72846562344937562890952873),(1736,70125519893996081396629640),(1737,1148519072331587750),(1738,140200082071727),(1739,963885232645791938),(1740,1071984268153381022),(1741,1878069771338784859),(1742,92370051023005),(1743,524942193923181557990164701330),(1744,995412076083191954),(1745,9408807852128748200094),(1746,104465887043753),(1747,8892402627796626948264),(1748,100616656593046),(1749,130856313708710),(1750,113262516986039),(1751,968383334110945463),(1752,1148531717923217574),(1753,1148531167496429742),(1754,140203907334319),(1755,1071965575784620183),(1756,860287595661549730),(1757,1148547113166758089),(1758,139104395993269),(1759,563016481458896932),(1760,62129588174898),(1761,102815747006615),(1762,29017651170518961557438492),(1763,14316384837781590286364),(1764,123153691680853),(1765,1711491017931202668),(1766,11437260579666835972134),(1767,1139540462862434491),(1768,66527634685988),(1769,64080005230591513344573586),(1770,9298240005717875466361),(1771,9372026976514685665375),(1772,230905965428798),(1773,9408830389920309264538),(1774,534854176828936405283429826696),(1775,139651869827258),(1776,990912328102305951),(1777,12214296627),(1778,129758144225455),(1779,206720401080441),(1780,138554573144173),(1781,1148531167496462510),(1782,7600900822769125843102),(1783,138552223965370),(1785,136351657132089),(1786,986394983572717723),(1787,846776247090618516),(1788,113812272791734),(1789,103371053621283938575827002),(1790,210572583870524),(1791,918837140468826260),(1793,824258248618221716),(1794,140202632274095),(1795,7896044216645155479575),(1796,824258248953856148),(1797,121508182917277),(1798,123709890977964),(1799,122609372487854),(1800,113262516879511),(1801,1135037410910306460),(1802,12987408609945915736156),(1803,208922913775708),(1804,1139532216458059970),(1805,1144037463138140328),(1806,1148549312391266462),(1807,74960116246193741512245396),(1808,8781578029473656455314),(1809,508965586328838199),(1810,66526158290973),(1811,544982288719847449),(1812,131406337794212),(1813,8264825944947636494359),(1814,66499000716590270525923474),(1815,102767992880222101798993988),(1816,927842140230459543),(1817,102266662002749),(1818,1711470125062791260),(1819,75263454537274165730443410),(1820,9298240000219713241181),(1821,136905372278937),(1822,1080962877890748475),(1823,1080966177231274111),(1824,1144046259231162536),(1825,123159664648287),(1826,579423948580465091054539333791),(1827,1062978718501658782),(1828,130855172661411),(1829,1878133001713328188),(1830,9298212978621948969053),(1831,977384485380456601),(1832,616564567795124159898008715410),(1833,4827755765673290052069236967497874),(1834,15704498285),(1835,1135035757078478904),(1836,1058450378587398298),(1837,508965585456373801),(1838,1121524414548582594),(1839,842268249215500451),(1840,113260906176670),(1841,927844338582708382),(1842,14966972582),(1843,544968543952085033),(1844,74962034712087604405026876),(1845,8670897565031399145618),(1846,71939646542722217970983075),(1847,616564264678144460515865600166),(1848,1085497267535339696),(1849,8228067607675428683934),(1850,1540348732519940190),(1851,1720507014755377246),(1852,623994323983093685673897484412),(1853,195728774242372),(1854,579420018833505913784975048760),(1855,13135135721761327120452),(1857,115763945468106458602471492),(1858,8265096208206829166646),(1859,1878063174403317802),(1860,41376684041200732287814069921032462482),(1861,8633648252375605690460),(1863,8265096218101628436561),(1864,995415926924337325),(1865,1917027),(1867,140203907571919),(1868,8265096218102433816648),(1870,14093884489945751994399),(1871,11585118262331840045098),(1872,1747465381138309164),(1874,70730462473201304254800026),(1875,1603350194001715241),(1876,10805797016),(1877,131949516382244),(1878,1139540462862434485),(1879,227055728287797),(1880,12544168813477774123045),(1881,14295515282),(1882,270910706263686874688216748756871326630675633920114722),(1883,8265105225301822791752),(1884,4464494909192990515237),(1885,954852741670437013),(1886,103366643802266),(1887,8892402629995650212011),(1888,584378731015118026148848926885),(1889,101167217778845),(1890,1058448727910678691),(1891,544989434941472821),(1892,1139541013625012411),(1893,136903694819497),(1894,6715056247276644556825),(1895,1711470125062791276),(1896,1711496516295360637),(1897,1135035763991994489),(1898,140203705950383),(1899,140203907276975),(1900,11584834534455804092442),(1901,860289795624386721),(1902,9335065933273680527541),(1903,131949784932444),(1904,76171182144862937220243660),(1905,1148549310444986551),(1906,1878133001713205322),(1907,6288126397753543026389018359554098),(1908,1076488967493869762),(1909,93095110340545198871167012),(1910,4612172461069723934770),(1911,136904298635417),(1912,99517682000020),(1913,1144024264971296837),(1914,1144030867007455301),(1915,1724947384008187989),(1916,1121515067961319577),(1917,12080078899),(1918,1067456478129332397),(1919,441403346721996850),(1920,139100838797477),(1921,41376765158459141780414671724852969608),(1922,756666866986295346),(1923,1148539964596117678),(1924,1058466321707524255),(1925,1121523864993865881),(1926,76774611865835098239860862),(1927,83566709366837),(1928,136904768413877),(1929,136902688039081),(1930,1121523865665052825),(1931,1121528813467279513),(1932,227061634859106),(1933,76775977032994489883852953),(1934,4868273535299975727133101751181362),(1935,1121523864993964185),(1936,8855491120852114456661),(1937,1080994218401947820),(1938,52178243255081260601996605983754985491),(1939,1761493),(1940,139104395944123),(1941,12986944728738130272281),(1942,1148538315328676014),(1943,140202430914719),(1944,1787965339641208866),(1945,9408681751889541669027),(1946,16913350765),(1947,136903627710633),(1949,103915929796773),(1951,9187406390848056967318),(1952,107603253436822848663191637),(1953,1860088912900251742),(1954,11437819065053359824918),(1955,1711496509650640981),(1956,72846340749790159054356616),(1957,114857251076368393546211388),(1958,968387181864665239),(1959,1711496515489341537),(1960,138554573168797),(1961,12214247475),(1962,72544330885505564408045722),(1963,596757829398021989106829222042),(1964,343044341248741348748055465166471213424776),(1965,986392784549568666),(1966,136904768757913),(1967,9187464953586265792664),(1969,616560336075018552395773157544),(1970,71637046152928840081957045),(1971,1121520016837320859),(1972,68010268698602297288630432),(1973,68010194893605556223967384),(1975,1896133103082209374),(1976,1724996317242130526),(1977,15570952358),(1979,15570952395),(1980,75263528405325701235155090),(1981,127557174870174),(1984,8855491120852920500334),(1985,8855513644349420896456),(1986,136901949841577),(1987,1139539913106489517),(1988,628941247699032925618868256828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e041aa84771c5d 0x20046eb8eb70f6e 0xb6c16f8f4b162e 0x38842d680d302b6) (w 0x39e4229837f1132 0x219c1b18de919c6 0x325c0068009060a 0x71434f85b503ce)) (q (w 0x1a7e0e182da838b 0x219e281893b1aea 0x23d6209840f14b5 0x1ae2433c86709a5) (w 0x1a6a52fc3550b0e 0x23d443382cf0992 0x71401b80350656 0x258a167c1e7192e))) (q (q (w 0xd541c64a978c8a 0x1fec3c0897d08c6 0x39e46e4868f1002 0x2a5c6f48ce31132) (w 0x23d47b985b508a6 0xd40f3832b0322 0xb3c64b81c5006e 0xb3e1df8a96838b)) (q (w 0x21a447b85871415 0x229c7218b16871b 0xb7c2298a0b9152 0x177406785e505b6) (w 0xc1431881cd16ae 0x325c0e28f2903ce 0x2bbe0148b48952f 0x229a57fcb4b147e)))) (q (q (q (w 0x1a9c40689991e9e 0x169c30e838d113e 0xc1457f82db02b6 0x16bc12f80d3152e) (w 0x79c6d681c51e52 0x3d2c453438d992e 0x1a9c57fc80d1332 0xb6c16f88a9167f)) (q (w 0x16942d4861d02b6 0x5c428d4b498b5e 0x28fa28dc0090556 0x56471b80291c16) (w 0x28c251fc00905b6 0x20cc275807f14fe 0x236447788811206 0x95c59f83fb1196))) (q (q (w 0xb7c2d3861d02ba 0x28c42d186689463 0xbc47b2843b045a 0x146c51f82cd193e) (w 0xe345a4836506fe 0x97c6d680d308a6 0x3479481e7060a 0x7142d78c97142a)) (q (w 0x35bc7b9438d952e 0x325c50a838d006a 0x7160e285af03ce 0x2fd20f3cc1105dd) (w 0x34c7aa438d9e12 0x10ee0e6838d04be 0x146e4548dfd0d4d 0x1dc05c4a319062))))) (q (q (q (q (w 0x7c51884ad0276 0x48c09683051ef2 0xc1428d88a680ef 0xb6c16f843b0c3a) (w 0xe340e6825f01a6 0x4ee0e28b8f192e 0x5747b282f11d81 0x35c430e85a100ee)) (q (w 0x2406982db05be 0x2e3c1c681cd001a 0x4ec22985b50b6e 0xdfc73581c5192e) (w 0x3409d85b508a6 0x20f203bcc970012 0x1a8c73b413b8e2a 0x22d430f88b2871b))) (q (q (w 0x28c665b8ca48877 0x28fe40087b71132 0x2d6c1b181a71eb1 0x6146a286510426) (w 0x29fe5e788a8834f 0x39b418288a70a36 0x3cec73180330ca2 0xe9a0d3c2df034e)) (q (w 0x10e473180d71592 0xbcc12b8c9909f6 0x245c781a7193e 0x8741bf84a90d12) (w 0x114c64b800d00ee 0xd8c16a40d7838a 0x55c0ac85a7034f 0xb6c0ad85a68873)))) (q (q (q (w 0x398c01980d30ca2 0x325c03b80d70872 0x229c51f869081af 0x2e3c03b8de902be) (w 0xb7c06b85b5038a 0x2f3c7798e7e8873 0x13ec722451b8a36 0x1edc28d8c9f1ca2)) (q (w 0x226445386911002 0xcc3288e53060a 0x2416f84391cc6 0x7145c78de90b6e) (w 0x35c2da837f00ee 0x10e62298c97001a 0x55c0ac81a70b59 0x194472482da834f))) (q (q (w 0x69c731803301a6 0x35c2da837f0872 0x114c64b800d00ee 0x1a0c254837e80ef) (w 0x71c30485dc81af 0x116422980d6834f 0x327a06bc5af0576 0x48c158858109f6)) (q (w 0x29640ad82db05ba 0x3d5c7bc837f0b52 0x1a1434184a9095a 0x285401c80d308a6) (w 0x35c64b8009001a 0x1de0e280770b5e 0x22a206bc2cf192d 0x5ac41e42cf8d4e)))))) (q (q (q (q (q (w 0x13ee28d88988873 0x22d228dcd651189 0x28fe4168849131a 0x2d400d4a97918a) (w 0x10cc34483e30afa 0x225a05ac4a906ea 0x34dc44c4433957a 0x13cc5d18e7e9593)) (q (w 0x1edc44c895b09ea 0x1a4440187c51002 0xe3477a8e7e92b7 0x75427d8ac912b6) (w 0x25f440087b70606 0x37a445386910ff6 0x10c464f430385be 0x184c05a83610606))) (q (q (w 0x2c7406784c907e2 0x6440ad832b05ba 0x12e47b98f77030a 0x35c01b8035171e) (w 0x325c00681c500ee 0x7d40c88e5e816b 0x70c74882db0656 0xc0a1b0ce0d0992)) (q (w 0x56c58e82dd019e 0x10c401643038972 0xb5c0e180cf09a2 0x104c2d641c385aa) (w 0x57416884d3081e 0xcac18181c31e76 0x39742da85b707e2 0x35c05a8613001a)))) (q (q (q (w 0xdc64b8361171e 0x70e0e28077006a 0x9ec74484090d01 0x3a0a168c1910012) (w 0x2f3c45486a715be 0xb4418288a91132 0x70c47a84d3019e 0x16dc22980d7171e)) (q (w 0x325c1b080b50b6a 0x71403b8035006e 0xb461da84308387 0x96c12e81731209) (w 0xcac47a82a109a6 0x70c1688c9f1ec6 0x16dc72e861306c2 0xdc01a8b8f016a))) (q (q (w 0x340e2807701ae 0x2a5c43140b5992e 0x22043eb883281af 0x134a0e1c8d910d2) (w 0x38342c0857b1ece 0x3ddc336866503e6 0x2d42d7863b086e 0x331a03bc1c500ee)) (q (w 0xd464b84cf0322 0x2d603b8e65006e 0x71610a82190b4d 0x83e109820f0b4d) (w 0x2d620b3c16705b9 0x97c10f85b506fe 0x84e01c81c905ba 0x394a168c4cb1185))))) (q (q (q (q (w 0x39643288e6d1566 0x133c10980330262 0x116c64b800d08a6 0x169205ac077016a) (w 0x227a109c4150832 0x2bfc35243039e8e 0x23dc4ac890286c3 0xb7c0db861d06c2)) (q (w 0x2ce416e8e591cda 0xe42a280d30262 0x3ca41098c97142a 0x1dc28e80b50b5e) (w 0xd8667982da816b 0xe21c6ca990d49 0xcc0b343b5942a 0x19341bc85a48813))) (q (q (w 0xe44e380b48863 0x132618d8d3e886f 0xe2265c5870eb5 0x132421b44fb938e) (w 0xdc42d24437816a 0x35da309c64f001e 0x193c73646818636 0x20023adc03912a2)) (q (w 0xab41fd47d79ede 0x15543ad8c96920b 0x2d623adc0b5086e 0x3401c837f0c9e) (w 0x16d454bcc9712b7 0x10dc2a985550eb6 0xc742044437816a 0x2d479784368eb7)))) (q (q (q (w 0x2a6632385e2886f 0x3dea559cd9f0f35 0x3dea564cf770682 0x191c20f4adf86fe) (w 0x2cfe2aa89c695ff 0x308a5a4c4a31d95 0x19244a84b4b9b66 0x2ec625189aa9747)) (q (w 0x35da5e8cc6b0505 0xc7c3ce4bf5863e 0x1b262c386c88f3b 0x3cb22f4c0d30bd1) (w 0x385444f4c23967e 0xdfc2d24c339146 0x32961a085a4986f 0x227c663ca49112d))) (q (q (w 0x21960b5886499c7 0x34c647985eb11fd 0x32062f38c810ced 0x223a20fc64f083d) (w 0x24ac34d4a419482 0x35360fc8f229257 0x6d2381c3270e05 0x9f20dac22b02ea)) (q (w 0xf442b64d65853e 0x34c3ef43d187aa 0x33f444147df863a 0x356e6498d5a99fb) (w 0x6ba6b7c31f0319 0x62c6b041af8032 0x35c67a088c09ac3 0x15542a98557152d))))))) (q (q (q (q (q (q (w 0x35fe2678f5a952f 0x1c0e34d87030d2d 0x21126cfce8f1189 0x3726473885f14e6) (w 0x184a6bfc31b1afd 0x2e0c441461388b6 0x11ec03c879d10da 0x19dc3f489e50fd6)) (q (w 0x154c44d8d7f0a3a 0x107a3cec8a51142 0xa846ca441f8b6e 0x214c2f38acc9707) (w 0x214c78288549aff 0x35fe2c38d7e9b2b 0x214c6bf813b10ad 0x365209dc41f17ea))) (q (q (w 0x4ec2da841f1a5a 0xd54711413b8c9e 0x2e0c441889710da 0x26fe2c389be883f) (w 0x226c4368d7f903e 0x147420f89051106 0x10dc5d3813b1706 0x22843ce844d0aa6)) (q (w 0x2854309413b9146 0x4ee09d8a970b62 0x38d220fc99b1da1 0x28c550461389d6) (w 0x2d6464b479d821a 0x192c28e847906ca 0x226c09d87e913ca 0x2a5e45286770aa6)))) (q (q (q (w 0x15b42b783f50f39 0x2ad4232847908f6 0x26bc4c289e50f5e 0x13ac3f587e90fe6) (w 0x178c2da8d208f3b 0x86c10b825f18ee 0x192c2ab85550aa6 0x15562db8afe8aa7)) (q (w 0x4ec54b85531619 0x161c562413b9282 0x20447289188aa7 0x11e453d852b0a4e) (w 0x1fa44f285ad06ca 0x21b411c86770fd6 0x86c44f8883114a 0x34fc264864f063e))) (q (q (w 0x36420fdc1fb0276 0x190435645279a36 0x14ae295874c8aaf 0x7ee22981fb1135) (w 0x26dc320c477112d 0x225a325c6770fd6 0x34e41ce4387870e 0x149e50d8d1b0a4e)) (q (w 0x229c43682391dd9 0x169c2da895a8e9b 0x193c0198037192e 0x4ec0fd8d3f0436) (w 0x3a3c64041fb88a6 0x22da472c8c71186 0x3c8447248b786aa 0x17462c385d091cb))))) (q (q (q (q (w 0x28d436a8a470d6d 0x16c0b6876916f2 0x1cdc3f887bb1c4a 0x19dc1aa82311296) (w 0x21ec45a8863120e 0x231447488d311f2 0x170c050819711ca 0xbe41e385a90bd2)) (q (w 0x52c1e2815b05be 0x219c4d182dd05ae 0x7ec01c80d30812 0x116c30e8aad089a) (w 0x1ad4326845906fe 0x1f042e846d58276 0x39a445286770fd6 0x212473388628ba3))) (q (q (w 0x17462e888f910f6 0x6bc2e847bb8b72 0xb7c17c85e90f76 0xea40db815902b6) (w 0x268c16e82d7045e 0x34c20487df10ce 0x187455681fb1a1a 0x1b5422d813b0d6a)) (q (w 0x8be1188912835f 0x218c48385d18b0e 0x17a647c88f110f6 0x1fc43b48cbf05a1) (w 0x5740af88a50cee 0xd94207886705a6 0xe400781850b5a 0x7ec2f4845908b6)))) (q (q (q (w 0x170c22681af063a 0x3d2168c13b155a 0x6a40d5825d013e 0x33c06a81471ba6) (w 0x6a632088a081ab 0x1ae20d5c7eb136e 0x23cc45b85870bce 0x28020d5c1ab0cee)) (q (w 0x23e445a840f86aa 0x2d3462580530356 0xbd444c80d505b6 0x2ab40fd85c305a2) (w 0x12c40d7831d0276 0x6147b940d5889a 0xc7401c8c970357 0x14147bb84d285a3))) (q (q (w 0x27c2b545e9819e 0x35c4168801f0566 0x12c433b87eb136e 0x226401c85e9028e) (w 0x4ec55681af063a 0x354452844d03f6 0x16941b28386813f 0x26dc6b887f10ed2)) (q (w 0x226406a86770fd6 0x2294226813b155a 0x57c0298c4a81ab 0x161c1aa8a051402) (w 0x35447c88f1116a 0x2ab4226809f1132 0xc740fd8d0d0276 0x16e4503409f835e)))))) (q (q (q (q (q (w 0x373442a40d583f6 0x1ce42d6817d10da 0x241c33b83750fd2 0x27c0fd83051bd6) (w 0x1c9475a42b3835e 0x13b401286e10ee6 0x197c0ee8a79113e 0xe7c64b841d0296)) (q (w 0x14c15a8e4f0162 0xd3c4848c4b04b6 0x24fc2f6815f068e 0x188c2c385e7197e) (w 0x1f044db82b90972 0x19dc3f887d50fd6 0x22841ba83f105ea 0x354226889912a2))) (q (q (w 0xacc0d7831d013e 0x4ec55688a3114a 0xace15988a485a3 0x12d405880b3073d) (w 0x10741a38c4b04b6 0x32fc640893f02be 0x25441ba88a105ea 0x229433b87eb136e)) (q (w 0x27c06a844d0566 0x228c16881af063a 0x7ec686813b155a 0x226a04fc1af063a) (w 0x19ec3f489e508fa 0x16e42938365114a 0xa1415b88a311ca 0x219c6808079011e)))) (q (q (q (w 0xb740b3815b1606 0x193401c80d31346 0x27c62983190c3a 0x4ec556844d03f6) (w 0x2c63108c80813f 0x2ce4368d3b1105 0x229404f80d59142 0x2ac63d81ac835f)) (q (w 0x3824164829d197a 0x3592055c9910316 0x380c40f42b3811e 0x13b4232805300be) (w 0x2ac1a7883b18e2 0x3c6449f85ed0482 0x1fa44db89850fba 0x32fc33b815f0fd6))) (q (q (w 0x228444188990b0e 0x2ab422681fb113e 0x22940d7809f0276 0x27e09d8aad1146) (w 0x3b4a055c1e903a1 0x8ba04fc8a5013e 0xe20d7c5870516 0x56c0ca41e983f6)) (q (w 0x8be09d8aae83f7 0x3a84645409f813e 0x18c23142c9983e 0x27a031c9850e5e) (w 0xe1c451409f88a6 0xb463b48899113e 0x23121c3c1851889 0x2ba21cfc8c91012))))) (q (q (q (q (w 0x228423ec9430b0e 0x1a1414284b19136 0x378225ac81f0472 0x13b634b869b1a9a) (w 0xc1444184b510d9 0x271c22c837f15aa 0x259422983210b3e 0x4ec35886ad0c86)) (q (w 0x12d6226809f086e 0x7a609d89c703d1 0x1ab43218aad1f05 0x11146a8844d0276) (w 0x257c27685031c32 0x2ab422c845b001e 0x1ab432189c70d62 0x7a425a809f0276))) (q (q (w 0x12d61a0837e888b 0x1d32276ce0b1c6d 0x227c45088830b0e 0x16dc53045279132) (w 0x18e46f485268ad7 0x4ec35886ad0642 0x7a4222844d086e 0x27e09d8aaf013e)) (q (w 0x228209dc3910b55 0x1e8445041e998fa 0x19e472587ea888b 0x167e32786ac8a4f) (w 0x2cba2f4c09f0a86 0x254c75245ed9c0a 0x1ac427e81291bc2 0xe236ac09f0a86)))) (q (q (q (w 0x229c36a85e9167e 0x1d362fd8c2a8dab 0x1dce1fb8af50cb1 0x207a3d0c2210dc9) (w 0x1ac23ddc83b0532 0x17a461147df8632 0x17a45a580d510cf 0x376c07985808bd3)) (q (w 0x104c01a809f0a86 0x1ab474b8dd5081a 0x150c2f486d50d1a 0x8bc4528867013e) (w 0x18243f0866681e7 0x17a621b8882845f 0x1bea304c44d01e6 0x228443688970b0e))) (q (q (w 0x182444c8de90b6a 0x10dc2a18407155a 0x113404f80f31a8e 0x207c11c84b0880f) (w 0xa1425684b190da 0x351c22986850d06 0x3cc5988609060a 0x167c5a58407013e)) (q (w 0x27e04f8543167e 0x43413540f39152 0x121c10e410f821e 0x2e42203c09f0aa2) (w 0x27b471a44878c3e 0x7dc016454392da 0x154612e8ca100e6 0x1a5c304c50d1311)))))))) (q (q (q (q (q (q (q (w 0x357c06046d58d32 0x30603982ad094e 0x219e02080ed1259 0x160e20684190b05) (w 0x22de34b83e70b09 0x32dc4cc8587048d 0x1541294247936e 0x238a472c297046e)) (q (w 0x23e6232875d09ae 0x158a28bc3ed0a2d 0x23da2afc55f013e 0xc1b545538aa6) (w 0x1d8c23d84791586 0x4bc2af40038d8a 0xf167bb83c48ac7 0x1a12483c5b71951))) (q (q (w 0xbdc57c49418b6e 0x232217bc6990d2e 0x1d7447188ed09ae 0x4de26e81368ebb) (w 0x3772464c49f0d05 0x183457c48ed8126 0x17dc66a495b8d36 0x16f62de8ba492cb)) (q (w 0x2a12502cbad113d 0x38c6b34a1b8a46 0x38e3478693079e 0x1f9426d84c1097e) (w 0x24aa1e7c8010f32 0x1b405b492b8a12 0x1a0a09ec08f027a 0x202c5b34a47892e)))) (q (q (q (w 0x2a5e270889894f3 0x18ec6d34ac5914e 0xc0405a845c9663 0x245198e3703f2) (w 0x221452f888e967f 0x21e452f886e9697 0x1aac407873d14f2 0x22a444c8b4b1016)) (q (w 0x9842c080530a3a 0x183c4c4850f027e 0x198459f870d136a 0x12a47888a470bca) (w 0x1a141428683093e 0x4fe31c861d0b5e 0x96403a81030d39 0x262421e884c84b3))) (q (q (w 0x96612c826105f6 0x311c23383551171 0x238c2f588dc8a1f 0x19863fc89028c1f) (w 0x127c0048a4708b9 0x4ca22ec5af0d06 0x3ee07a807501f6 0x9be5b38e0704dd)) (q (w 0x151426985790265 0x3b6452088928af3 0x9bc39d89990e8e 0x202c44147f990da) (w 0x15e406187f91017 0x98416f8def078a 0x151403b832501f6 0x5f409f825908ba))))) (q (q (q (q (w 0x16a431c863b1776 0x3c54004809d0b4a 0x127c5308f11148e 0xaec34282850d06) (w 0x29847888a110b5e 0xdc59840778b5e 0x310a07dc37f1b2e 0x4fe16d82d50252)) (q (w 0x1a0c25480fb1421 0x16bc7888a61148e 0x291c07d80771a06 0x16bc34184a914c2) (w 0x3ee2f2869080ef 0x284212cc4b11105 0x298403b800d0686 0x1a0a03bc5af1e22))) (q (q (w 0x117603b85af0966 0x117622e82ad1485 0x22a42948f711399 0x227a258c80b1136) (w 0x2414258857980ee 0x3e41b0445d88ba 0xbd434c89b51c16 0x203c1e743619922)) (q (w 0x22a444e8e750f1a 0x2842bc88a710da 0xd8403b8b690486 0xf3a258c45d086e) (w 0x315c3be878112fa 0x2274482889706aa 0x207c43688a91132 0x1dc5b48243114e)))) (q (q (q (w 0x12c422e843706c2 0x118a1e7c077113e 0xf3a22ec8c1123a 0x1d9444b44b188a6) (w 0x1ba23b2c36506ee 0x18a411e897d164e 0x2a5431588010ff6 0xaec45085871aa6)) (q (w 0x226444e85230eca 0x3c7c40f886d1076 0x22a403b875d0b5e 0xf3c2bc84b1114e) (w 0x3bfc15d8e92847b 0x225c11c83550eca 0x21b441d88991106 0xd842d78f1f103e))) (q (q (w 0xf3c11e896f0932 0x27c668875c86c3 0x1d9c5de43cf89aa 0xf3c668823c8963) (w 0x229a1e7c4d500ee 0x34379457997f2 0x227c26d8a7c8ecb 0x13541e78cd1114e)) (q (w 0x1bca1e7caeb00ee 0x116422d800f030a 0x1e6c0238ab28ff3 0xf3c1508a42808f) (w 0x227c26d88a6879f 0x32947bb8c369127 0x24766b180389173 0x220a2ffc5ff1acd)))))) (q (q (q (q (q (w 0x5f4407873d14f2 0x21b431885a712da 0x1fea508c6a11c2e 0x2eb45088a419e86) (w 0xa141e78077113e 0x113452182a10b5e 0xa8434686a1047a 0x8f2508ca430556)) (q (w 0xaac34686a11d66 0x36252fca430542 0xcac58e82dd05e6 0xb7c1c64a6182b6) (w 0xdfc2d2861d027e 0x1bcc0ad8a61006a 0x34350844b11d6 0x1dc2288a5f142a))) (q (q (w 0x1a8411e8a11089a 0x290c15082ab0d1a 0x30121c6c5af079e 0xc1430e86f38c2a) (w 0x1aa4352896d1142 0x8f44d9838c9423 0x290c15082ab0d1a 0x27c307423d8d42)) (q (w 0xd9434782bb0cc2 0x1e343468b611872 0xe363d489990f56 0x266433285e51635) (w 0x31642b6878b083a 0x18e403f838d113a 0x16bc454886d013e 0x8f452182a1079e)))) (q (q (q (w 0x290c156881e871b 0x2e9456c438d871a 0x20043c0889b15a6 0xea42ed8e168c1f) (w 0x15b43d48791097e 0x2c6c2f28665083a 0xf3c1c6860f0c72 0x28a446e46618b5e)) (q (w 0x183c33088cd0ab6 0xe341e785af013e 0x8b21c6c23d1152 0x22a2307c4410056) (w 0x8f41c6851d155a 0x2dea11ec077113e 0x24545db438d8e66 0x1042c846618d1e))) (q (q (w 0x9245d587dc8083 0x1b0c37b804100ca 0x79407683d7146a 0x2614624868f08c6) (w 0x27c44e40419332 0x19f44a68cb680cb 0x1cce07f81448493 0x2224137873d168d)) (q (w 0x142e28585a8919b 0x22fc471875d1579 0xf3c150836091bb 0x286c42743619486) (w 0x26143b487a9177a 0xd5421484630f06 0x32c35243cf89ae 0x1e22065c465069e))))) (q (q (q (q (w 0x118c41989850a46 0x2a3c5ea8355079e 0x145a1e7c56b09ae 0x183c6d34789864e) (w 0x13ac481460f95da 0xcfc1f148e39196 0x12544d8491586ee 0x9c0e38d4e892b)) (q (w 0x14240fc86969363 0x14246694a1b8716 0x1eac3c08b9e9453 0x317c2998ab894bf) (w 0x256e49c895a94c3 0x29e621f85bf0749 0xeca559c4d71315 0x14cc07284790666))) (q (q (w 0x256e4ad82f681cb 0x1a6255cc5e71165 0x15242f64ad985f6 0x2bb62fa8b1a8bdb) (w 0x208c40d86fb1039 0x2a365468a848df7 0x1d546164b3189ae 0x56463a4b3f92fa)) (q (w 0x2bec01684ed0206 0x1a6c1f68c7903da 0x31d25a3c2f50d32 0x35725a5c0270206) (w 0x2e2c016875f0092 0x1a6c1f680091696 0x2d21f6c2f50d32 0xfb45a3809f0a02)))) (q (q (q (w 0x9721f6c2f50d36 0xd544104b478542 0x2d8601b832a969b 0x11be57d846f1af1) (w 0x37e435784190d61 0x2dee5c9885a96f3 0x90c5c1c2b10d0d 0x2e2e2548ecb0142)) (q (w 0x225a5c9ccfb10d9 0x1cd44c7806117ae 0x2e2c55382df1726 0x14cc6348a108e6b) (w 0x2e2e76d8d589423 0x2e4e01c854d1a2d 0x2aee21484db1575 0x2ef62d785b70089))) (q (q (w 0x2f56352820b0d51 0x263c3788abf18bd 0x14a444c84d70ade 0x178a4c7c81f1136) (w 0xea41f68abf972e 0x1e4451684bf10aa 0xd9423c878b130a 0x7542d385a5114e)) (q (w 0x19545b185b51966 0x1a945ea861d179e 0x4d44c788051026 0x14a45368f2b0ade) (w 0x135c451889b103e 0x332442a41359132 0x28b462f8e750d52 0x1e9c3c0878d12fa))))))) (q (q (q (q (q (q (w 0x14a426b81350f56 0x4d644d8899103e 0xc7c1908d610071 0x1aec196846683ab) (w 0x2d8e03288a8931f 0x279e29989e718b5 0x25d662d897518bd 0x15ea611c0730249)) (q (w 0x6453c47338e66 0x18e45f04a798956 0x3a65ea80e897c3 0x30ae444823910e5) (w 0x2104456898d1179 0x3dc44b64841904a 0x20aa616c6a116d2 0x2d4a61bc5871a8e))) (q (q (w 0x3a7448c4c4586ea 0x10fc25b4c578e42 0x25ba63ac5810afe 0x26044b54c79895a) (w 0x5ac1438231150e 0x16cc0aa4a8780c2 0x10f43324c7b8316 0x26b46284c818c0e)) (q (w 0x31462708a92935b 0x1942645cefd0c2d 0x31da65ec5a71ee6 0x15f255fc643157e) (w 0x2d6c2d34cc98242 0xd6c1ce4cd5831e 0x22458d435b86e2 0x73416d439d89b6)))) (q (q (q (w 0x32cc4e98c469a07 0x22fc6cf8d0493a7 0x11ea68bc8cb1182 0x148c44f4d1b814a) (w 0x22a421b8a049a43 0x34e6516881e940b 0x1ac410f831d1a19 0x14745028d0d8d5a)) (q (w 0x1ac46bb8b64940b 0x27244a88b659392 0x207c52f8a849a7f 0x228c44b8855113e) (w 0xfb426a8f37113a 0x25041578899140a 0x20a252fc4370a2a 0x4d442f88cf14ea))) (q (q (w 0x4d621b88a9113a 0x15545868131140d 0x15562db8643155e 0x10c40d28a0f0741) (w 0x36c44e384150816 0x69618e831b0072 0x10221d0c3270d31 0x19342af812b1546)) (q (w 0x15540d286af0d62 0xabc52f84b3026a 0x13542db89410d06 0x226421b851507da) (w 0x26143d48e14826b 0x3c4c43641a5945a 0x1a0c15784b28813 0x4d420485b71282))))) (q (q (q (q (w 0x4d448388768813 0x227459888a2826b 0x20822aac8970863 0x10c445a8857034a) (w 0x3cdc50283ed09aa 0x14542048b7f1132 0x3a4a09ac135086e 0x33ec16f86990c0a)) (q (w 0x1df43c387db0d9e 0x21b440f8231173e 0x32ac44f8855113a 0x4d20d2c89916fe) (w 0x24f440f44099c76 0x10c644d885510da 0x4d40d28cab0812 0x135428a83ed140a))) (q (q (w 0xcaa09ac899086e 0xcae16d82d50252 0x11a2204ca711169 0x237446f45158496) (w 0x143c6838c488f0f 0x1eac3d487811332 0x324c2868c8a8a1f 0x103419385750b02)) (q (w 0x1ab43588ee30c92 0x324246ec6d5095a 0x383a46fcd750a22 0x271e35686af15c6) (w 0xf0a502c98d1181 0x28b62ee85e307c2 0x2d1252fc45508a6 0x104c2f04b318c8a)))) (q (q (q (w 0x2ba45b34b458bba 0xd344994ae98472 0xd45b0434d8d76 0x2d9e2c5817e96c3) (w 0xa0a044c0890d1d 0x1942090c1230242 0x2452c80a9082e 0xdfc6cb89ca8153)) (q (w 0x12c625887aa882f 0x123a4e5c54f0071 0x1a1c356827512ce 0x2cbc24b85490642) (w 0x106620c855e92cf 0x34fc4e489671715 0x2cbc24b85490bda 0x15344e545ed98da))) (q (q (w 0x1b414f825c92cf 0x1a5c5d086989397 0x2e2e30a8910965f 0x1fc146873f14ed) (w 0x323c3048aa68e7f 0x23764b388dc8c13 0x1a621d0c2fd0741 0x169228bc69b0a2e)) (q (w 0x142434e450b8a16 0x2d365a6882294ef 0x27725d0cb51108d 0x34d23f6c6770fda) (w 0x322e6ac802901fe 0x213409a8aeb05fd 0xac286851107ca 0x2964158484d820a)))))) (q (q (q (q (q (w 0xe445978c9712be 0x15dc5a084af0946 0xb44c481f10cde 0x4143428683109a) (w 0x2d2a0f8c6970d32 0x2bac1b08ae71546 0x2bec49d8c93136a 0x142a257c1f10c22)) (q (w 0x142a20bc4171546 0x105e20b800d0686 0x142e69589771795 0x1a0c24d8ad5082d) (w 0x20ac5a88820882f 0x1e122bbc16b1316 0x211c40b884d8b0e 0x2d4442b45778aee))) (q (q (w 0xac22bbc57710c2 0x184457d893b082e 0x105e257868503e2 0x16643de86cf1dd5) (w 0x15dc46146cf82d6 0x1b3c42a45778b0e 0x15de24c883b0aee 0xc5c139863d0b4d)) (q (w 0x17942bb46cf85ae 0x184457d860509aa 0x4ee09d866c8aef 0x142e285855311b1) (w 0x187428583650b51 0x142e18282730276 0x18f409982770b51 0x254007427796a6)))) (q (q (q (w 0x168c0e9813302ba 0xe443368a0d0c7a 0x142c04ac27706e2 0x12cc0bd8b690aba) (w 0xe409886ae83a7 0x3b5c31c8aad1412 0x15dc25981d304ef 0x3fc57d893b1426)) (q (w 0x2e7425782850d06 0x3e434284170d9e 0x18143088c93136a 0x8cc43441d383e2) (w 0x1e345544391912a 0x4ec30e86ab101e 0x254259830504e6 0x9dc5b4855d0722))) (q (q (w 0x3fc57d8a130966 0x2e74257817b0d06 0x3e434284170d9e 0x184449d8c93136a) (w 0x2560e981f10c0a 0x8cc443898d1039 0x126444b883b10aa 0x2e7436781d3012a)) (q (w 0x184457d8c93082e 0x1a140f889b501f2 0x225a04ac4af0d06 0x4ee40f883b131a) (w 0x21144588a051051 0x2d0c4a741d390be 0xe42af855684ef 0x1abc09886ac882f))))) (q (q (q (q (w 0x105e20b86390a17 0x18445098ae704ee 0x22a213bc1f10c0a 0x9dc0d28553985a) (w 0x25471d8135054a 0x18145098685095e 0x7c43088afb1276 0x1844107822c812b)) (q (w 0x284c0d2809503e2 0x184457d893b0c0a 0x386a0d2c4af03e2 0x8b4108820d190a) (w 0x2bec04a89b506c2 0x7c430286111426 0x32ac71d8552841f 0x284c0d2820f026a))) (q (q (w 0x184457d893b0c0a 0x32ac5bc41a583e2 0x8442af822d026a 0x2b9c35786ad0a16) (w 0x2bec04a8663034a 0x7c430886051426 0x6965bc8416812b 0x259c358420f95ce)) (q (w 0x2b7220bcdb504ef 0x1ab2257c9670ae6 0x3f410784af18ce 0x32ac0f889b50d36) (w 0x2b7a107c0951922 0x3c04e81330356 0x16f42ae844f08a2 0x38ec07e80f7089a)))) (q (q (q (w 0x3244655820f064a 0x7c44da80950d36 0x2264566889688a3 0x17942288e9310a6) (w 0x3244655860519a2 0x3e22228c1f1012a 0xb7c22884990946 0x83c71d868319a2)) (q (w 0x114604a869b1956 0x114424b880b04b1 0x1a0c34282851c76 0x3244655820f0c0a) (w 0x2b02107c1f1012a 0x220c0b58eaf0e5a 0x22842c388551076 0xb7c6688c910c0a))) (q (q (w 0x83c0f880950d36 0x36ca04ac685050a 0x7c65dc84171dae 0x223c423873f1055) (w 0x83e5e5858710f2 0x22fa20bc84110b5 0x210c42e8827150e 0x237c50c4451915e)) (q (w 0x11462288874895f 0x21c440d898d10dd 0x2522a9c851106e 0x2bcc59740958b5e) (w 0x112c44c45578d32 0x17604a805c8ae7 0x2de42e3841514b5 0x190c55781310abe))))))))) (q (q (q (q (q (q (q (q (w 0x12d454c4577961a 0x35ca2dec217170a 0x184c44f45c7875a 0x2152308c8a71132) (w 0x12144af46139e1e 0x2aea242c9110b6e 0x155a331c8311bd2 0x198c2abc7030f12)) (q (w 0x159c44c8f1d112e 0x1214225845110a6 0x2ab430e889f08a6 0x125c2ad8d3f0d5a) (w 0x120c24282b10d0e 0x344424282b10d0e 0x3872228cb651392 0x172c44e44838c92))) (q (q (w 0x172e44c881f10aa 0x2d32331cd391131 0x1b3e232846300c2 0x1e263418c350d0d) (w 0x9d624782750d0d 0x5166ac8c8b0289 0x207c42a82931075 0x1ef60918d58891f)) (q (w 0x125c6ef8817828a 0x103439948318b5e 0x26452d81450b06 0x244424b8b03091a) (w 0xdf413a41458b5e 0x291c0a288311b5a 0x2e0a0a2c49708a2 0x16dc5c14275892e)))) (q (q (q (w 0x5165238497028a 0x38844ab8b0304e9 0x122422b84551222 0x5142a3854b0916) (w 0x3c020a2ca470b6e 0x3d1a13ac17b1e76 0x372c1d485e50f9a 0x1d5440084bf1c6a)) (q (w 0x2543ae877d0f02 0x21543ae889d0d9e 0x22a44538bad012a 0x114c44f8899012a) (w 0x514228844b1222 0x5160a2889e891b 0x226444e85230aa9 0x112c22981451152))) (q (q (w 0x19820a2c48d08a2 0xa9c47644518bea 0x115e24d844b08ae 0x1142246c5490d59) (w 0x227445384e106aa 0x112c2298899112e 0x20ec0a28c791146 0x17b2228c89f10aa)) (q (w 0xf245834547812a 0x17e42fb87490b12 0xb7c67a871d1502 0x22844ad8aa71106) (w 0x22a41aa816b0e2a 0x114c44c8897113a 0xa14488814b0896 0x151c0a2849b0d0e))))) (q (q (q (q (w 0x2e822aac8550462 0x20e417b895b0bca 0x20fc41e884f008a 0x112c42a82310aaa) (w 0x115c4368547012a 0x2544518145003e 0x5145bf889f08a2 0x115c501801e88a3)) (q (w 0x5160a28911054e 0x250222bc0951145 0x113421b42af855e 0x3ba40198ac88a8f) (w 0x16922aac4130ca2 0x32941e2437b86f6 0x2d470d43c58aaa 0x1a6a2aac44d013e))) (q (q (w 0x2541f0861703f2 0xaac48545838d2e 0x2f2c57488888bdb 0x28f44f445f790e6) (w 0x150456f46618ace 0x19766368edd0cba 0x6c44f86611151 0x27c22680b51016)) (q (w 0x5740be85f70cba 0xa1412b8cd51b06 0x3c4434186851016 0x114c006869707ce) (w 0x1976226809f016a 0x27c019856114cd 0x197640a865c8ac3 0x2334294820f15d1)))) (q (q (q (w 0x95c0ae817d0bee 0x22a44368f03050a 0x15844058d83113e 0x114c00d81491ebe) (w 0x35e4016865d0b6a 0x1586226809f016a 0x57c355820f14a1 0x202c4548e290c3a)) (q (w 0xdfc79f80391c42 0x179428e85410a8a 0x16d42b086d51dba 0x114c716800d0cba) (w 0x27c05a8d79005a 0x1a6c22680750b06 0xc9c756420f992a 0x17b464a45618052))) (q (q (w 0x158403a820f0b07 0x2d43818095089a 0x83e04a844d013e 0x367c438851b0f9d) (w 0x83a2fbc8c51196 0xa9461e420f88b6 0x2d44828f1a8cbb 0x3702330c44d013e)) (q (w 0x220411c86cf9dea 0x1c7647b88fd112a 0x2162367c6cf11f9 0x1cce40587b312fa) (w 0x190459085f7110d 0x198445088a30e66 0x113405a820f012a 0xd8c71045f7813e)))))) (q (q (q (q (q (w 0x9ec0478ddf06fe 0x116c007819104fe 0x25404f80b508b2 0x19842fb8453054e) (w 0x1c0a2fbc44d041e 0x83c2fb84ad13e2 0x254226809f016a 0x23dc1c886ce841f)) (q (w 0xd544468efe8723 0x215a265c5870996 0x187c2c384cb16da 0x226445083911146) (w 0x113404f80b508a6 0x13f433084d5012a 0x5cc0074391841e 0x132e22c845b09da))) (q (q (w 0x24ec1c882fb089a 0x13f42aa4391841e 0x213442a44ed841e 0x13544508899103e) (w 0xe46226820f0722 0x16dc1c88ca910a5 0x113404f80b509da 0xe4417d84ca8723)) (q (w 0x83e226820f1276 0xe4604f83b70789 0x16dc25484970ff1 0x17b400743b7993a) (w 0x116c07a85828997 0xa403a84ca89db 0x16dc04f83c50722 0x36842c1407595d6)))) (q (q (q (w 0x116c03a84ed09a6 0xdc4697800e80eb 0x101c10e84b3072e 0x116c1db80750426) (w 0x27c5758c9d0556 0x3b3c43f40758b6e 0x203c406873d1332 0x2c0c454880b0d4e)) (q (w 0x187404f80b50136 0x16dc00781850b4e 0x19441b1803308a6 0x3c0d581850b4e) (w 0x37a403a85b7013e 0x6ae22d8459041e 0xd540308e930d71 0x215444c881f112e))) (q (q (w 0x22842c38f188557 0x229c76887fb06c7 0x169c0d1866c8723 0x2d46378390872f) (w 0x83c03a81ab013e 0x21b478782588357 0x5e21c8c8551016 0x66c50b876503de)) (q (w 0x741c882a50316 0x16dc04f80b50356 0x1d6157845300ea 0x1d205ac4a70301) (w 0x184c4364179889a 0x6ae5f9859c8337 0x28821c8c0711665 0x296448843b789ae))))) (q (q (q (q (w 0x97a203c377078b 0x10444b1445b8262 0x142c18d8e730abe 0x2c346a38aaf0aee) (w 0x5ac52744cb8c86 0x15562c384ed8462 0x2f22c1c0711c05 0x2f5205ec01f0896)) (q (w 0x17b63f4879d12fa 0x281a2fbc753157d 0x2682309c0390c8a 0x184a110c6d70442) (w 0x238c477465195fe 0x40e08180b68cc3 0x1ae64148523104d 0x207c41d828d10d9))) (q (q (w 0x34541908b928e67 0x276027809c8e93 0x208441486b91769 0x2b1444e46b99066) (w 0x26e004809a8ea7 0x362004c00901b1 0xec007400b8016 0x13e027800e8077)) (q (w 0x3a024c049001d 0x144007404b8096 0x3e068800e80a3 0x29aa068c6430bb5) (w 0x2e3c76e40d9889a 0x1f3e61d820e8f3b 0x2ff21b0caeb06c1 0x190c2fb47f98472)))) (q (q (q (w 0x205622f88f88bef 0x118a31bcbc10c6d 0x5941a643838706 0x5964b485990b2e) (w 0x16cc4ce8b7908b5 0x345413b434d955a 0x16c12948278e92 0x1046234831846e)) (q (w 0x14bc65d4041930a 0x14bc088856e9083 0x26541eb868e9087 0x19ec3f5899909e6) (w 0x152c0488494909b 0xe8c22589148123 0x26ac00d85b506ee 0x347c65943a38932))) (q (q (w 0xee401d454b910e 0x17e40b48bd890a3 0x21664be8b008bf3 0x323a42ec5bf15b9) (w 0x2692430c7c71b0a 0x4b404d48758a76 0x64413d897110f3 0x127c4b7487f8542)) (q (w 0x15de2ad8576911b 0x3b617780ed188d 0x46a45fc4a108e5 0x3332145c28b0462) (w 0x4a466c6771336 0xf641e98165176e 0x344c13d40138046 0x5963a486ae8047))))))) (q (q (q (q (q (q (w 0x28d44b2816d0b39 0x134093800a87a7 0x1340938008809b 0x1d264b386b2809b) (w 0x363246fc53d199d 0x243448848e38126 0x238e15188e291db 0xe247cc4e10081)) (q (w 0x267433283210816 0x16bc5fa8639155a 0x2436270877e9217 0x16aa48aca0f0af5) (w 0x1ab249dc5b30316 0x271a4b8cae312ce 0x25ba4bbcd0d0816 0x139c595498b894e))) (q (q (w 0x108e2838422932b 0x11ea4cdc29f153d 0x2c0a29ac53500fa 0x23d46d680391b86) (w 0x10bc60287cd039a 0x26962db89d09343 0x165c23380571755 0x259a4f4c7b70f02)) (q (w 0x9da340cd0d0d02 0x1ee43f742779aee 0x17ae1aa85eb08c6 0x1bea3dcc30504b1) (w 0x208461b882b0bce 0x1a0424f84a9095a 0xa143dc46fb9a8e 0x351c13b8497095a)))) (q (q (q (w 0x11f473e47b98d02 0xa2441a447d882e 0x1bec2a9847d051a 0x12b43dc894101ae) (w 0xc1424b849f0952 0x1a044298d4704ee 0x12b404f85ca81af 0xa1404a8681093e)) (q (w 0x13ea06bc0d71486 0x35c18f832112ce 0x367465140d784ee 0x12e3cd8c890096) (w 0x229a12cc73304b1 0x226445087530bd6 0x351c24f809f112e 0x15ac12c428d8952))) (q (q (w 0xc143408d4701ae 0x11f624b84ad04ee 0x9dc18f82a111b9 0x11f414680d700ee) (w 0x11cc05788b681af 0x3a4c27640af9aea 0x351c06b896f1bd2 0x228c38a88a0851b)) (q (w 0x21546a3828d012a 0x1a0c2db883a851b 0xa36436828d01ae 0x11f6626850b15a1) (w 0x1a044418efb051a 0x1ab418d8966851b 0x37e440b44fb8d5e 0x35c44545538d66))))) (q (q (q (q (w 0x226c4df88a08b97 0x1dc2a9851d103e 0x3bbc27d88831a8e 0x172c14680d7137a) (w 0xa3406b89bd10da 0x87c708428d891a 0xe401a87bc891b 0x193c326827712ce)) (q (w 0x172c14680d70c72 0x114206bc8a9006b 0x125c4f8428d8ace 0x259c783428d851a) (w 0x1abc18d8ada88a3 0x2e0462c45538d5a 0x343c14145cb8a3e 0x34cc33445eb8b5a))) (q (q (w 0x1fe440f464f838a 0x9c2359c285055a 0x28ec03f8365195a 0x1acc34484ad103e) (w 0x227c2a3888310da 0x9c63c6873d0a52 0x9c41508ccb01b1 0x2e9a06cc529113e)) (q (w 0x203c36b86e50592 0x151c44180d91002 0x14f444f879d114e 0x228c28e85290a76) (w 0x26e206cc89b1152 0x2742138c6250a6e 0x4792453b8b72 0x14a45b1406780ce)))) (q (q (q (w 0x16e450b46898a3e 0x1bee31885dc8d67 0x34f23cec2df168d 0x1ee624b889f0926) (w 0x1a3c400878108b9 0x125c24987b90932 0x117624b88e90bea 0x1ef6420852301d1)) (q (w 0x1ef44278bff11f9 0x1ae4349868f03ca 0x25f43b487a91002 0x1df43c189850f02) (w 0x12c468b46b988c6 0x1ae44118d9f107e 0x1ae6029879c8963 0x34143d4899915d9))) (q (q (w 0x225c2588ef50852 0x126c24b87b908ba 0x23123c1c4930932 0x225c258878306aa) (w 0x126c24b87b908ba 0x1e1a22ec4930932 0x22bc24b868d0926 0x1fba22ec45d0932)) (q (w 0x3041c8449386aa 0x25ca060c2ad094e 0x29bc542836f0a4a 0x3043b387af103e) (w 0x10a444c8801100a 0x225c2c383b715da 0x229c5fc801f113a 0x188c44f883b1bd2)))))) (q (q (q (q (q (w 0x3062da85b70c42 0x15e445386c910a9 0x228c060889f1076 0x29fa060c8a10b6e) (w 0x317a060c0c1006a 0x14f46ec436f80fe 0x307c37289e9171a 0x17e451a43918592)) (q (w 0xe4440087b713d2 0xd5455e84f309ea 0x3045e780f28723 0x12cc4de85568183) (w 0x296c6028035041e 0x1054357831915b6 0x1ab42858ed50072 0x3ce060861d0b6a))) (q (q (w 0x225c21489db1131 0x12c601a889f094f 0x2f2c45e85e7076d 0x227425888ad11a2) (w 0x1be4451876f113e 0x83c76a8adb01e6 0x22a406086ad006a 0xfb45bc40f38c3a)) (q (w 0xa241188cb0876f 0x21dc72d885e8963 0x2152292c84511ce 0x13b62c385e709da) (w 0x1664374808117dd 0x1ecc1a4852b08f6 0x1bb43ed89470de2 0x161c27688350462)))) (q (q (q (w 0x1ab428e86230bce 0x226c29288a10c3a 0x16dc01a855f07e2 0x187428586ad01e6) (w 0xedc079886d1152 0x142c356855f01e6 0x22a401a861d0182 0x21bc2aa885687e3)) (q (w 0x22d4459883d1572 0x13b41f888a289db 0x1ab401a855f076e 0x30430e88a90a16) (w 0x3062da85b701e6 0x3ce41d8a731141 0x2b6c2448b591221 0x187445486ad0182))) (q (q (w 0xede26b84088183 0x172060cbcf0181 0x1424495838b015e 0x24c2057c49f0d0e) (w 0x200452243f186ca 0x31cc2b786551836 0x14c52944098a52 0x1df44f28c5e8913)) (q (w 0x169c1be8e608cab 0x2b92364c9110b4a 0x1ab4357850b1392 0x30430e88a90d06) (w 0x105435646ed979e 0x217c25888288de3 0x157a258c8cf10ee 0x1ab435781310426))))) (q (q (q (q (w 0x187453f80c10dda 0x235c55e88bc8ddb 0x116c3574767915a 0x7546d247838d5a) (w 0xcc2af84c88f0f 0x7547c244c9806e 0x2f8c11886ce8f3b 0x30463688c911ee)) (q (w 0x1b3e5e786ed006a 0x232436783ed0e39 0x2f3c4818c6d0182 0x1b3e13286ed006a) (w 0x220478889a51e19 0x3d744648c6d0d9e 0x1bb401a80c10c3a 0x35c37640c1979e))) (q (q (w 0x241405e40d7979e 0x1f403d891a8d9f 0x1ee66d682d48e3b 0x4fc195821b0b4d) (w 0x29c352421b85aa 0x178420983c2814f 0x24dc68147bd8bba 0x2240bcc05039a)) (q (w 0x21fc02548358252 0x1ae4623404b8542 0x193c2ee46b99892 0x36606c8e748c9f) (w 0x203241ec9ed1965 0xfc4b448418b22 0xeca01fc91708d2 0x1db401f83cb069e)))) (q (q (q (w 0x2f5431281151232 0x20043c086a50d52 0x17d434787fb12fa 0x1e3406c403f8982) (w 0x22a421b8b05101e 0x4cc013814881b3 0xeec26884cd0c36 0x63c6c485dd0c26)) (q (w 0x325c2d3809d02b6 0xc9406c861d179e 0x16d44828bd31e22 0x27663688a9086e) (w 0x24da06cca411a39 0x65475e81cb05e6 0x16942d3837100a2 0x187436886a4831f))) (q (q (w 0x1d744548aa3031e 0x111a0c7c8a716d2 0x63c5e78de9152a 0x1d7445488a701b2) (w 0x228c04e8c6d16d2 0x16d4788409d8b6a 0x1ef204ecbd3013a 0x38c413e418f801a)) (q (w 0x3b2434b41cb8326 0x175431181be864b 0x1c9435f832f1722 0xf2e2c386e10dba) (w 0x111e1928d6d0f8d 0x1f6a058c4210161 0xd62234c58b047e 0x197a1acc36b0eb2)))))))) (q (q (q (q (q (q (q (w 0x15b2266c67712f6 0x11e2210c4210a42 0x2512290c4bf066e 0x26644f046139e2e) (w 0x225c377881e8da3 0x207a377c4a9095a 0x1e8c030883b0c26 0x1bbc345828504a2)) (q (w 0x22644f088a30b5e 0x8cc12182b90c22 0x26644c282e50d1a 0xbc06646118e5e) (w 0x26644f088a2805f 0xa261448a828c27 0x25e444e844d0c21 0x1a2e44f899905ca))) (q (q (w 0x184c345888d0c21 0x84e109845a8c27 0x3a7c4ef802f03b5 0x16c3ee80cd022a) (w 0x333467b87470466 0x19c0e084e11332 0x1b8438786f70e4a 0x8cc2c786f50d86)) (q (w 0x3bc67b83d90e8e 0x9544cc82e50d26 0x39542e2872f05ca 0xbe119899919ee) (w 0xbc02a8bab1b8d 0x3bc67b83d90fba 0xb9412a89990d26 0x7a017c72f0466)))) (q (q (q (w 0x15605b80bb0956 0xbc11985930fb9 0x19ea017c99919ee 0x1dcc3d04067848a) (w 0x7fc11240cd8cb6 0x70604c8bf681df 0x8b20edc1eb15f1 0x1774333822f041a)) (q (w 0x836318860503ff 0x289a117c17d02a9 0x3012122c67709ae 0x114212accf902e2) (w 0xb964b88ae30c7e 0x2e1a1eccc15002d 0x1bc43c1445189e6 0x2bb4451445b8b4a))) (q (q (w 0x2c6c2f280d08b27 0x26643c884bf0752 0x1b0e321845a8d17 0x10dc58246ef8b6e) (w 0x1d4c4ec46f1814e 0x266430985e90def 0x1ec22f4c6f1101a 0x12d62d28ee1096a)) (q (w 0x1952387c433114d 0x1ac232ac7090102 0x344a3a9c31d1672 0x1d660c58da5053a) (w 0x377c194821f0b79 0x22f426b88ce843f 0x2f5413386568b7b 0x2044be87430d52))))) (q (q (q (q (w 0x2672133c9e508f6 0x195e2d88a0d0422 0x25aa3aec23b1e61 0xddc476477380c2) (w 0x2646d147838b72 0x152424a8d811222 0x1e8631e8d988a93 0xfa3d1c4d5184d)) (q (w 0x1fec4be875514d2 0x13842fa80890d1e 0x226615811a807f 0x232c47e84e11539) (w 0x2f5455a8b9a8f8f 0xb2c0ec8be69117 0x10c39287dd160e 0x46c20286fd0062))) (q (q (w 0x1f94183871117be 0x10e3a38239123e 0x28b20ecc5b90ca1 0x9ea165c5e30822) (w 0x18cc0b244059a22 0x9fc43c827a82cb 0x1f341ef818e8ca3 0x21e665b88f28e4b)) (q (w 0x22be44f86891135 0x317a080c1f70201 0x1f9407140a5814a 0x200440784c1097e) (w 0x1eac44540e38f32 0x31643c680e28f33 0x17c451a40e380fe 0x3c427b45f18be6)))) (q (q (q (w 0x222e25284728be7 0x243a464c06f020d 0x6143b248d18dca 0x157c2cf80388ecb) (w 0x10a43658a488b3f 0x235e32285e28d97 0x273a46ec87f1809 0x3012476c31917a2)) (q (w 0x259c2c0446f88de 0x245e0e68c04921f 0x1ab4307840b1b4d 0x6ec0dc85c68817) (w 0x2fac60681368c1f 0x50404580b89237 0xdc019855e8117 0x17d460c868e8173))) (q (q (w 0x117622e89bc8abf 0x18340c881cd19bd 0x18361f689a1180a 0x2f2495c6251231) (w 0x189c11040bd8ede 0xa4e14987728443 0x16c431c86571b4d 0x6c40f781b2926f)) (q (w 0xdd421a83a48363 0x19e44a6859c8367 0xa543cf41ef82be 0x35d406d869e852b) (w 0x36e2888afb0a02 0x23a21d2cd0d16d1 0xeec6c445018bea 0x1e7e07b804c8d3f)))))) (q (q (q (q (q (w 0x1ad24a0c7231231 0x1f4467146b58172 0x102a368c8550da2 0xd431c8aad0172) (w 0x1f4618c86148817 0x248a0fdc21503f5 0x60c76249239376 0x251e5df8baa928b)) (q (w 0x25361a785890b2d 0x118a4b5c61d0b49 0x1e344c2880f0196 0x27471f40cb8f16) (w 0x110a4b7c437120e 0x50c2bf85850a82 0x295c34b8af31242 0x25427e820f0f9e))) (q (q (w 0x2dba221c4ad1dde 0x189c31280830102 0x1ce43ed86ab1e8a 0x202c560872d12fa) (w 0x2a9c4ad82df1106 0x5ac29987151142 0x20ec42a889b0462 0xa14221889d10da)) (q (w 0x1d5c45181810d0e 0x2542568eef051a 0x20ea221c0351152 0x22644c68735120e) (w 0x1cb642a881f00ba 0x161c660805d1131 0x215439688a10bce 0x207c04a88a3112e)))) (q (q (q (w 0x14cc766405d8886 0x112c24f889b137a 0x110c40f80351152 0x1cb630488a10b0e) (w 0x6f43e7c1b91259 0x121c4b083af0756 0x1ecc02b805f0f7e 0x1cb444c864114a6)) (q (w 0x225c45485e70b0e 0x2274221881f1146 0x228404a80d7006a 0xeac3e744878c12) (w 0x17342e7823f075e 0x1721d7c7bf0fb6 0x1dca02ec883090e 0x123c41d82511302))) (q (q (w 0x1841198735120e 0x352c44c82df10aa 0x174107844d14ae 0x220c2218897103e) (w 0xaaa02ec8a718da 0x256c17b80af0bca 0x31b4221805d07da 0x15dc381405d914e)) (q (w 0xaae2d7840a84a3 0x165c23389470591 0x1edc3c0878d1332 0xbde2fa880f101a) (w 0x227c27588af0861 0x38c44d44318486 0x260c24c881f10da 0x148c58f85c109d6))))) (q (q (q (q (w 0x215444f88a9113a 0x110e58c87e481c7 0x13ac221855f10f5 0x1f942fa8ef68887) (w 0x2102243c8d310e6 0x110c40d89d50472 0x2152221c4eb090e 0x114c457844306c2)) (q (w 0x2c7c07184371106 0x38e22f88a9113e 0x10c2221c5230801 0x38e3c180e3163e) (w 0x16e02d870716a9 0xe7442a89d31002 0xd9415d8e551c2e 0x10dc44e80cb1262))) (q (q (w 0x13ac1b0889b0a86 0x274a218c8a908be 0xe7442a86c700b6 0x227457685f51002) (w 0x27421b889b1146 0x13ac457843101b2 0x227c454868d08be 0x2f4c2da80e30702)) (q (w 0x3662758ce880b7 0x10dc71983611a39 0x3a2071c45f0d26 0x1a3c349810b03ca) (w 0x1ea440084c10ade 0x1df44c287810eaa 0x13ac291889714e2 0x3c3a074c0d91152)))) (q (q (q (w 0x1c42a86371e16 0x228c2d783611c66 0x2004398888310da 0x13ac07187fb0e8a) (w 0x36435488af160a 0x3a444e84371016 0x227c454845f00b6 0x225c44f84eb157a)) (q (w 0x35c745405b80b6 0x266457683b681b3 0x38e407880d0f02 0x16c074cbd30289) (w 0x215c0308820873b 0x10c606b8f20876f 0xe74483845308b9 0x11c4cf439d80b6))) (q (q (w 0xa84354887f060a 0x10742878d04808f 0x15741de83790836 0x64464b808d113a) (w 0x2f3c4cf86bd0396 0x1aa435283050c3a 0x22bc44f88a9008e 0x1a3404e805b0542)) (q (w 0x2d1a023c39d08be 0x106e16f83bd9292 0x20343c089990d26 0x227c2758047101e) (w 0x2a82023c56b00b6 0x3840858c1b17aa 0x13042b784211136 0x25f43aa87af102a))))))) (q (q (w 0x20043fd88050f02 0x25bc44e88a313b2 0x1a343418b9d0966 0x22a402d839d115e) (w 0x38622f889f09d6 0x237c54284090005 0x20143a1878d0f5e 0x1a945ea88010ff6)) (q (w 0x99445189d90ece 0x38fc21b889d01c6 0x1a342758047120e 0xe74457845f00b6) (w 0x38444f88a90b6a 0x8f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6936816843473271529464187286962200),(3,1144037462735388731),(4,981874339568910491),(5,981891931754954907),(7,873801142920011931),(9,59157298673058875914757690298940456978),(10,64473561576999749432685049346540142616),(17,127555698352294),(18,224855228514332),(23,229256563482677),(24,222656339492894),(26,17114800353),(29,13020446739),(31,4686036006804363370581),(32,15385147558010829840408),(33,69293757928318545738027149626932740120),(34,1080956278068961333),(35,9372067517708096217173),(36,106663500800149),(37,75263528432337952278118552),(38,119857237680279),(39,13020446871),(40,13020446875),(42,68008866511834724789567636),(44,572019280922140745),(45,9372067508909184622677),(46,16711950460),(49,1032469801194075025035036606485),(50,2089050),(51,1693419983901974565),(52,873797844385079445),(53,959373385405841557),(58,1121524964774281385),(59,136905372737717),(67,1342130966160039973),(68,63476924875601423528929895955445506079),(69,557138306830746684840423358600),(70,873798943896707223),(72,1013428127148531865),(74,16980582641),(75,968380584794800279),(77,963859941059395735),(78,628949711471168430466410127528),(79,2089179),(82,314464276250868506788068753416),(83,1720494918785294446),(84,628946084140271229522058526883),(85,1053937981793280162),(87,1139547610023633083),(88,544997684500242511),(89,102266796187755),(90,136903493230745),(92,123160269340847),(94,9187437925391297478809),(96,1121528264315076719),(101,12655038443400649728085),(102,7890768563056740871464597779193886),(104,140203572158666),(106,128655344189561),(107,136905305702511),(108,75264487762078186892673116),(109,9335047913925221048476),(111,1013430876934242385),(114,31608786783903552322944493797692688067226759446546),(115,29017208394613598349262876),(116,136903627563188),(117,12987016787982039982109),(118,6896328777757587974243245244186668),(119,115463631965613179963539496),(121,1603410121479561269),(122,116558635663509),(125,208923115102268),(128,1067465274222354605),(129,66799940656189649328455816),(135,11437233557518980227103),(136,210015244001311),(137,4650170895791877926315896559753130433489109010),(139,13909417057456738754619),(141,115463853326510728799469599),(144,100616455331999),(146,8302025743848535457944),(154,9187487476534151176361),(155,12986944728738532925465),(157,900812294652076085),(158,55617340025842873998188680),(159,9372022453122037629098),(162,1121514518138511540),(166,195720317820963),(170,132506923630758),(178,1148550411903049911),(179,8633932013241286017178),(183,22971509232241996432949276),(188,136904902926505),(192,136903694557337),(195,72846340749794557503545480),(198,855784546259722390),(199,8707921668563799457955),(201,104465954169007),(205,100067638968377),(206,17114521783),(210,9408924968261732745398),(211,1085498367852109997),(212,1603410123627044949),(213,563009331613106212),(215,66527634579509),(216,8560118007651766681736),(217,8892375597402702815368),(218,72846340749793457857699976),(224,1076489517987717271),(225,767599599042507517036168462398),(226,15570690219),(229,927845989192491161),(233,67707668218725379429564512),(234,9408884423219159163049),(236,129206106529950),(237,1139534415615467691),(240,1657386792661942317),(243,61147023387114283755093313279261745180),(244,15704465458),(247,743160466217926712),(248,140203907621047),(253,100067035119783),(254,6287735160944980050885271418634268),(255,8892402629997462618280),(256,10920972421984172711972),(258,123159329726664),(259,11437233557518980341782),(262,1139543212648366248),(263,139104932937947),(265,15571083455),(269,9371990927924646035626),(270,9372026982013452533958),(271,628944572244982827601775485086),(272,4685981960857706684457),(276,1860126296564482142),(279,132506923630631),(286,136905372377213),(290,544988887333380116),(291,229256563875893),(292,563016481055899684),(294,118210252169369),(295,14094370921041806483550),(296,77078356133920977557340340),(298,117110136447129),(300,70730056491688951932977214),(303,127557174812830),(307,15237582613719651115038),(311,767587508751158529750236323878),(312,4686017992405652463672),(314,139100301885605),(315,17114603710),(324,38386863026392951834222614),(325,115463853326546462927396895),(326,1121520016703422617),(327,100066833408057),(328,100063678767129),(329,13134464626585258762265),(330,544964695325745172),(333,1540282755445907475),(341,9408961006404600660136),(343,16711491737),(345,855784546662342809),(349,132506923630790),(356,14316384837784073576507),(357,8781708647608356454570),(359,210023767457854),(360,15680813449723218821190),(370,140203907621051),(373,1711436585461260333),(375,2804179850670448672796),(379,948299853193851794592230834235),(385,1711496516294647893),(402,139103993299131),(403,131957302050973),(405,9371792768990950310058),(410,1468227909583437895),(411,445897599628140562),(412,15385025950923876761667),(414,13624737989),(421,1720444884228071486),(422,1148550408614363305),(424,1531292598487588937),(425,13577375657530682105897),(428,25390320246295870222934082),(429,8560262144832692625603),(432,1144051210724737205),(433,227064856133812),(439,12618144953603627343897),(441,8302007728900203421846),(445,130857454723267),(449,12544200348022893781063),(451,140203907162275),(452,6815701749346197538292087801585689),(453,139103322153148),(454,4612172440176251281444),(455,1049456374747553989),(456,1416267480067691194845640270132797281912823833),(458,9150666055326954225830),(459,8892402627796627038377),(460,13577871053491706536009),(463,9298239993616536404052),(464,1139542662825025693),(465,1121514518205603992),(466,8265141264000285630559),(471,8376907545761727842980249370591250),(474,1085495067370872990),(475,7379508360985335889941),(478,102767881992569534613782613),(482,127557778849975),(484,27505866598602031528951835),(485,492747644837724536366595159594154544300050),(487,628948803522159355671459094613),(488,1585320401457225797),(489,117278939093348055045808156),(492,2804229382568962916361),(497,70125667485961969869537416),(502,139104932552885),(503,16108044397),(504,1540340482491244631),(505,27808430067875769167003668),(507,1657386792527847503),(508,13577312606038266601520),(509,136902688047257),(512,1761370),(513,945885326617211867331729629209),(514,1148531167026667686),(515,127557778874551),(517,77078208564476385152270504),(519,66526158331924),(523,64685353669688806492799062),(524,1076483471210889374),(525,102767881970050430992556093),(527,1697985717413249149),(529,8892344075504248758444),(530,13577312605488510771273),(531,106390158108042179646234701),(534,479136183784248833237107495046275626401817),(535,129758144192687),(536,9187559541275820097621),(537,900788652534890581),(539,136903896236219),(540,900812289283104805),(541,8855491107653075984456),(545,118206023606367),(546,28254748722),(547,139103993241787),(548,4868367632043137927903439725592774),(552,186925366026317),(555,16980582512),(557,17114710248),(564,27716444195),(565,14057319787661210853429),(567,139103053717685),(571,1603343596932210761),(574,140203706294455),(577,140203773485214),(578,16711868585),(580,671095724683468873),(581,14966522007),(582,131405465510039),(583,98967322034233),(585,1603340848153141321),(586,1013431976379097238),(595,7822320269307241259095),(599,139104395894971),(600,554661821846625320148319076414),(602,5111761503278835211107262724145352),(612,1148541064644616367),(613,1148547111958528168),(614,544997684567212080),(620,12986944728738533318729),(630,72544183153924239665725512),(635,29017651170518961221894172),(637,140203706294459),(640,1080987064260730976),(643,123709890928812),(645,17114710175),(650,102762089250996397686546469),(651,9335061427474560155804),(652,195720250826797),(653,8855491114250145751124),(656,7018560503774731604522908751822866),(658,70730425408554928102580320),(659,8855491066420986871864),(661,1540284404713578527),(662,520009945263184042463282894520155323465752),(666,1540281106178498585),(669,130855374086313),(671,945824576950983527901086203934),(675,16711901371),(676,1148541614467653815),(677,114856808255410536155144250),(680,71636714043979869497786549),(681,140203706212539),(682,486447587319521321),(683,626470204061664449523036405940),(684,1053964920901877919),(685,17114685655),(686,1144037465621479638),(688,9335133493865227919517),(689,1008928926440472727),(697,1761364),(698,1148537212796895384),(699,140203504959674),(700,138553095626845),(705,959367338091905177),(711,208915598319661),(712,1878069770264944690),(713,1711499808185524315),(719,1148541064644771998),(733,1121528811856789657),(734,8265105231896610824278),(739,32342123319908009335046172),(741,871613154393567495822409670677),(744,544994382542463029),(756,41875732717118575860174686977499447349),(757,9408731290935082926230),(758,113945944534676807986372693),(760,1747465382212231196),(761,29017651170518961222033452),(763,1148547111153352890),(764,13134590733973237112873),(766,14021182889409192509485),(767,4612176944325768675356),(769,37480832969676653955743772),(772,139103993340085),(774,76473745627637025628151976),(775,32342123319915156093517852),(776,15385706070337602936885),(777,1878137942200246325),(778,1071985916682657955),(790,12765570287404727853075),(794,132507192090782),(798,16175194270),(800,1603391426090852437),(805,900786453511757909),(807,72846562344939213769277608),(808,7896035226495579611288),(810,314464578630037007611051024403),(811,1148550410090913967),(814,136903694672041),(816,9372081019710080008285),(817,1531340431739813941),(825,208915598368813),(826,188023938146383),(832,17114603707),(836,6510338135),(837,1032519070455540299805290627163),(847,8781708645408460718247),(857,7416419880579802407048),(858,9408911457462850666671),(859,213859441066002),(860,940937197738859059356541608021),(861,216058464321554),(862,1121500773102297254),(863,218257487577106),(864,4649079464412796272670),(865,17114685672),(866,224855362748446),(868,130857454723230),(869,34156213174251582665752649),(870,544987237797265430),(871,9187437915495692828825),(872,554657590532221973232192684091),(874,139104060448949),(875,1720444884227678255),(876,27203708975719462916685852),(877,3252549),(878,217708402933788),(879,220457316237342),(880,222656205258780),(881,28454961202),(882,213860246470686),(883,756674562896650293),(884,217708537167902),(885,28253634610),(886,1121528264315895919),(887,140204444573865),(888,115461603215632674245828718),(889,1071985918226186427),(890,27984830499),(891,14020660522986352124017),(892,136902688039065),(893,132506990764202),(894,421968579764885573702909716409178833223698),(895,15680241429891399819337),(896,3350807),(897,9335133493865227960500),(898,3514649),(900,1531274456545533971),(901,737364),(902,139104395993275),(903,1135017064844197973),(904,11437553315291949621270),(906,508965585322131497),(907,8265105231898758324310),(909,3252519),(910,26297014565956549695709207),(911,3481897),(912,1765480878152605755),(913,3219755),(914,71335294322393141763981475),(916,2804125800877313556508),(919,3416373),(921,100066833662009),(923,544968543952085028),(924,3383607),(926,3449143),(927,38386863152495940558200857),(928,3547447),(929,227057674674255),(931,3416379),(932,1148548761964232878),(933,59152836550375828698353982977071194140),(934,1711436585461522509),(937,140200350539935),(938,3383643),(939,136904298651801),(940,127555631227049),(941,9408893422719886155930),(942,218257487749171),(943,8744810636617775857818),(944,3252551),(946,1044952774717284515),(948,3481929),(949,3187019),(950,3219787),(951,136903493345433),(952,4464621033075992297528),(959,66526628192329),(960,3449173),(961,14430052521),(962,3615976216345591562265),(963,9408884423218622275753),(964,9187564034977024082072),(966,3449175),(968,3416411),(970,3219805),(971,136903493492920),(972,8519557858111722504271619231563800),(973,828761848514101396),(974,9408961001455925780649),(975,119859452272791),(976,1085495067035492510),(977,121504424468540),(978,139104395894965),(982,37782510954696409239478325),(983,3514721),(984,9298240007917838893258),(986,544994935116857380),(987,3449189),(988,927844889882189994),(989,92369178271801),(990,8707921668563799654570),(992,3416427),(994,3481963),(995,628946083328137066932733698104),(996,37782916629923850497703956),(998,1062978718233223331),(1000,9408911463508352622755),(1002,3481969),(1003,1715989117987389534),(1005,27716763698),(1006,27985199154),(1007,140202632241335),(1008,1071986469458288813),(1009,136351656124469),(1010,1720444882952609847),(1011,1711499815500619836),(1014,4464621025928227135520),(1015,195720318378052),(1018,1607854893543809118),(1019,13135225823437870047300),(1020,93696436884974090198638617),(1022,8892344074404938457248),(1023,1720475121737252923),(1027,123710025162926),(1028,68727597834332),(1029,139650460467263),(1035,8781708642108717629594),(1043,140203504967863),(1048,11363577186163292930067),(1050,981889733067243675),(1054,1724947384008138837),(1057,14094897809208430526495),(1062,563016479579676728),(1064,1058458625998340115),(1065,102266796671027),(1068,1860056470931300383),(1070,9408924959464767217833),(1072,139103993241781),(1074,1116991671687782437),(1075,22972025817643301749407765),(1082,1720444884227907663),(1084,13135198801840038674468),(1087,9187442419645075972248),(1093,8117526769666905809044),(1094,136905372737749),(1097,138553498247259),(1111,15034138719),(1115,9335065932173967728800),(1116,1071984269025960136),(1119,8302025742198462685332),(1124,66498779238544706291056793),(1126,563016479579480093),(1128,29017208394613598349279262),(1131,129206509453482),(1133,16107151469),(1134,9187442436137884754072),(1135,1720563082667417631),(1136,1744982),(1137,118209782292633),(1138,11363739314099469885459),(1141,139653010858079),(1142,77076917053675704140742808),(1146,113813078073507),(1148,1878069770197835800),(1149,9298240005711365873700),(1152,1139539913106489500),(1154,136902688022681),(1155,16711606441),(1156,846776796510625849),(1157,1148554810352304311),(1158,563016479982395465),(1159,9408852908468268810400),(1160,1761442),(1161,66527030607922),(1162,68010268680585699822969026),(1163,129206911983787),(1164,215509513912350),(1165,3579091738696364564505),(1166,1085478022793183390),(1167,1720444884026351671),(1168,139104127639708),(1169,945824577541238800366258470942),(1170,572023680512303195),(1171,66526762426390),(1172,6161757490262521077810),(1173,14462819373070820950046),(1175,25692477869176789232009237),(1176,1540300897656692806),(1177,216059135492124),(1178,2878034374362090684444),(1179,1148550410090913960),(1180,1139541013624758459),(1181,1085498365369049257),(1182,28413151353713248679927833),(1183,195720653922372),(1184,164382223220766),(1185,93694961032856553415655449),(1186,8670811988390464225443),(1189,4464382312605236477972),(1190,195720318197827),(1191,140203907596495),(1192,140201558532283),(1193,16980222155),(1194,855786745282977946),(1195,16040845503),(1196,563010433741979690),(1198,132506923385002),(1199,136902486597795),(1200,1630365194897940522),(1201,1071985917487964323),(1202,213312839983132),(1203,140202833862830),(1204,26374594578),(1205,15570878575),(1206,1720477324451766366),(1210,572007186294095894),(1211,1148550412104245435),(1213,3088753),(1214,3383679),(1215,25703686200),(1218,3416405),(1219,27808430067875769167003673),(1220,139101912670389),(1221,136905372639385),(1223,118789505945952442181124114),(1224,100617462030486),(1225,27918278712),(1226,1711436583984865309),(1227,1720444883154198590),(1228,3416445),(1229,959370087005331609),(1230,17114734782),(1231,1121500773102297238),(1232,1062978718971420855),(1233,1139515171880214682),(1235,1531274456545533981),(1236,210015244378174),(1237,1121515067961417897),(1238,995364245246672952),(1239,3449209),(1240,1139541563380555949),(1241,136905372639433),(1242,139104396091548),(1243,3416421),(1244,572023680512278584),(1245,210015244394575),(1246,136903694672053),(1248,113262516822174),(1249,69827109437502),(1250,130857454723273),(1251,1148550412104220859),(1253,846777347407585433),(1254,1720444883154165822),(1255,1148521271623344282),(1256,130857454461097),(1257,563009333156814868),(1259,1711436583984922653),(1260,208915598811228),(1262,12987016787982039982112),(1265,2877975834164675854366),(1266,3383639),(1267,572007186294161470),(1268,15533910469697822294041),(1269,140203907703006),(1271,4686036005156035461182),(1273,66526628192324),(1274,15973269575),(1275,115463853646305335274045495),(1276,131400163336254),(1277,69827109306430),(1278,3407993),(1279,3121273),(1280,66526158290964),(1283,1071984268153307294),(1285,76776087713466073731285052),(1288,115460274905897445207269463),(1289,1067481769648562348),(1290,132506721837219),(1293,139103322153133),(1294,264946674236744959268122492955),(1295,4132570630348928827422),(1297,68727597793372),(1298,1711436585126027341),(1300,1139543212648308949),(1301,1603340847549161545),(1302,8781708644858772078762),(1303,207266331328604),(1304,107603031922717144818294820),(1305,138554371817629),(1306,213310356422684),(1307,104465886945430),(1308,130855374209193),(1311,72542928631195542101860405),(1313,16712081592),(1316,13577312605488510935113),(1317,1720498217320177774),(1318,14093884491596361900119),(1322,28412966877251568434323481),(1325,130855172759715),(1326,66527702040612),(1327,1071985918360535210),(1328,572017631923200022),(1329,210019539738718),(1330,8560226109437798056007),(1332,1720444884228071518),(1334,12986944727088997507152),(1335,106389641527147773230243913),(1336,186923151433801),(1338,314464578630037007611051024409),(1339,1139540463198052540),(1340,8892344063958369771673),(1341,66526292525078),(1342,1744986),(1348,1121523864994128056),(1349,4464621025928227291209),(1350,4169401061505434820681),(1351,136903627546777),(1352,74961259975859206752632996),(1353,563016481123303480),(1355,116556621914203),(1356,129206173687978),(1357,65289853400927223680278664),(1358,563016481458847800),(1360,2877899259225504448536),(1361,119861130461347),(1362,3136257265096450080786),(1363,139103993340092),(1365,130857454346403),(1366,17114734814),(1367,17114685662),(1368,1657393389933281360),(1369,240187873819958729394325061657),(1370,1891580569482674205),(1371,210569832153175),(1373,37783101322573159217193033),(1374,563012082002993225),(1377,23576045938027306682605586),(1378,138552692940891),(1379,1139543212782231701),(1381,1148536116305387694),(1383,4686017990756787740728),(1385,136905372655817),(1386,16711753881),(1387,14094897809208430526543),(1388,139104060088493),(1389,140202699579566),(1392,140203907539151),(1393,140203907309743),(1395,140204444623063),(1397,136905372377257),(1398,1711436585461620827),(1399,138552223965364),(1400,1144036913717919918),(1402,1540282755446349903),(1403,65289669010055928265121957),(1404,139103322218668),(1405,139103053717676),(1406,1076469725167837367),(1408,1720444882482815007),(1409,104465886896278),(1410,1720477324451766382),(1412,104465954169001),(1413,107606351922296704683540516),(1414,17114685630),(1415,1630397080936497259),(1416,1058450378654703779),(1417,140203504943294),(1418,563016481123041336),(1419,4686036004055584063548),(1421,1711436585126076507),(1422,855787295844130979),(1423,136902687924377),(1425,1062978717293699247),(1426,1720444883153936415),(1427,1720444883153903647),(1428,11437481256048577101871),(1430,1711436584387518493),(1431,9335115473969026334924),(1432,129207046365350),(1434,1139539911093215405),(1435,132507057873052),(1437,995399983871516829),(1438,8301940156211544694937),(1439,124828527693225132896780379),(1442,129758144356522),(1444,136903493492905),(1447,4464526443736432287763),(1449,132507124703430),(1450,337809559236395026),(1451,8892402629444485013660),(1452,130855172694179),(1453,131403384914083),(1454,117661368910023),(1455,819747501359702073),(1456,139651869827254),(1459,1324112719359836199),(1460,1144037465285902431),(1461,98967321780281),(1464,16711852233),(1465,186923084324941),(1466,16980344941),(1467,11363739317399145783337),(1468,140201625600182),(1469,529892743161939813487335604274),(1470,10330856755609085313032),(1476,186923486978125),(1477,1071985918360404155),(1478,38386272807148185243189276),(1480,1630365194897940554),(1482,2804103275731411501080),(1483,102266125508775),(1484,544994935116832809),(1487,12544222869319833788441),(1489,1148549312391143611),(1490,136904768676053),(1492,1720444882952609823),(1493,26106159122),(1495,6863008520379243937848),(1496,1121513418693976233),(1497,1531277205727518793),(1499,1603340845535633449),(1501,131405465313438),(1502,1121524408843198517),(1503,1540282755445858323),(1504,11363577187812761837597),(1505,164712784203381060304669810682378391371804),(1506,136355146301539),(1507,11274723365),(1508,737366),(1510,132506923491529),(1511,131957099847791),(1513,16711868617),(1514,210015244501039),(1515,186922681573396),(1516,1603340846676647972),(1517,968378385838825631),(1518,1540300898059345942),(1519,115463853326510728799469615),(1520,140203907539145),(1522,128654940856372),(1524,68727597793340),(1525,12765583799854018551837),(1526,544968544220520489),(1528,186922681475101),(1531,16040943774),(1533,129205905178782),(1536,1531277205324603421),(1537,94902964501753398823133203),(1538,1745058),(1539,14295687335),(1540,15704399981),(1541,186922681638989),(1543,851249057170817080),(1544,13577366650333440614441),(1545,1540282755446284355),(1547,8120975410),(1549,127242910916704578211946521),(1550,14021128846211247677481),(1551,1711436585461309485),(1552,1711436584387567645),(1553,557139516568452749233728192661),(1554,66527634587698),(1555,68727597662268),(1556,1711554783766814749),(1559,1751970081485447198),(1560,75264413970637328915742882),(1561,12987588814960818110556),(1564,12618009845614806229017),(1566,136903694680233),(1567,8228211731660604350630),(1568,1540300897388191817),(1569,1144045709810909342),(1570,132507124752585),(1571,1531292598890307604),(1572,1711436583985127484),(1573,1139513522209980564),(1575,229254751510547),(1576,4612231013362035236920),(1577,1148548761762881719),(1578,131954214576300),(1579,970660447901479771122325479470),(1580,1540284404982276118),(1581,1720444882751512638),(1582,140203705983159),(1583,1540300897656692758),(1584,104465886920727),(1585,1540284404982276166),(1586,132507124555945),(1588,14093884491596361850967),(1589,117658147291287),(1591,136905372737737),(1592,2804202359321729925138),(1594,5030634336814818517032617809019032),(1595,140203504746662),(1596,136905372737689),(1597,132506923229353),(1598,8121049138),(1599,1720444884026613847),(1600,8892402629447505420493),(1601,130305551278274),(1603,1540282755446251587),(1606,544997684500004920),(1607,139103993299125),(1609,15906611389),(1611,1794210),(1612,136901614280841),(1613,9408767319731363627158),(1614,136903694655657),(1615,112162871140533),(1616,918837140670292132),(1619,1139515171880214698),(1621,136905372393641),(1623,1860056472676393039),(1624,29621892593281207156228121),(1626,208915598680141),(1627,195721459228708),(1628,66527030706212),(1630,9372026982013452271782),(1631,66528037658660),(1633,1720444884227645487),(1634,7464758664006353824778966415245360),(1635,13577704420305493917793),(1636,68010268698602297355395223),(1638,1711436583582212125),(1640,139104395952309),(1641,139104396075228),(1643,94569275646117),(1644,7010591510957923827877),(1645,101167216959525),(1646,1878102211830980715),(1648,23019143218),(1649,13577812554525507960940),(1650,11437233557519181594646),(1651,855785096552456355),(1653,959370086870974617),(1654,103912238424172),(1655,1071986469458370723),(1656,1139540462862295221),(1657,11476992165),(1662,6862751804750760943636),(1663,968374537346662553),(1664,1148520721666203814),(1665,1058449279075770522),(1668,11437553315291949621286),(1669,140203572158634),(1670,17114579131),(1672,140201558532279),(1673,1044940129259937958),(1676,842274297670394025),(1677,28412966746627935572230152),(1678,208923316428892),(1679,1080966173539803194),(1680,123153825914971),(1681,1148548761964175519),(1682,140203773403359),(1683,75264413885073335183229094),(1684,1022576859977044977297635631134),(1685,4685968444563615367218),(1686,130857454461103),(1687,8560118012049813168264),(1688,1135043461243666541),(1689,97318457401512),(1691,1080973870121058389),(1693,66527634612279),(1696,963877533245440151),(1697,7896107292886314451095),(1698,136905170952358),(1699,17114685665),(1700,1139539912032690332),(1701,139103993290933),(1703,1139541563380416668),(1704,9187415407944057520296),(1706,1135028614817333413),(1707,4686017980310755983416),(1709,1067474619869798548),(1716,115457101750653244953444382),(1717,140201625632934),(1719,1148518522038804630),(1722,139101912670395),(1725,139100838797483),(1726,195719647174733),(1727,5608292135250717794359),(1731,100065759666233),(1732,1071985917487956135),(1733,4464548965035050205204),(1734,101167352062102),(1735,72846562344937562890952873),(1737,1148519072331587750),(1739,963885232645791938),(1741,1878069771338784859),(1746,104465887043753),(1747,8892402627796626948264),(1748,100616656593046),(1749,130856313708710),(1750,113262516986039),(1751,968383334110945463),(1755,1071965575784620183),(1756,860287595661549730),(1757,1148547113166758089),(1758,139104395993269),(1759,563016481458896932),(1761,102815747006615),(1762,29017651170518961557438492),(1764,107603032030833776471711840),(1765,1711491017931202668),(1767,1139540462862434491),(1768,66527634685988),(1775,139651869827258),(1777,12214296627),(1778,129758144225455),(1779,206720401080441),(1780,138554573144173),(1782,7600900822769125843102),(1783,138552223965370),(1785,136351657132089),(1786,986394983572717723),(1787,846776247090618516),(1788,113812272791734),(1789,103371053621283938575827002),(1791,918837140468826260),(1793,824258248618221716),(1797,121508182917277),(1801,1135037410910306460),(1802,12987408609945915736156),(1803,208922913775708),(1807,74960116246193741512245396),(1810,66526158290973),(1811,544982288719847449),(1813,8264825944947636494359),(1817,102266662002749),(1818,1711470125062791260),(1820,9298240000219713241181),(1822,1080962877890748475),(1823,1080966177231274111),(1824,1144046259231162536),(1827,1062978718501658782),(1830,9298212978621948969053),(1834,15704498285),(1835,1135035757078478904),(1836,1058450378587398298),(1837,508965585456373801),(1841,927844338582708382),(1847,616564264678144460515865600166),(1848,1085497267535339696),(1851,1720507014755377246),(1853,195728774242372),(1858,8265096208206829166646),(1859,1878063174403317802),(1865,1917027),(1868,8265096218102433816648),(1875,1603350194001715241),(1876,10805797016),(1877,131949516382244),(1878,1139540462862434485),(1880,12544168813477774123045),(1884,4464494909192990515237),(1885,954852741670437013),(1886,103366643802266),(1887,8892402629995650212011),(1889,101167217778845),(1890,1058448727910678691),(1891,544989434941472821),(1896,1711496516295360637),(1899,140203907276975),(1903,131949784932444),(1906,1878133001713205322),(1907,6288126397753543026389018359554098),(1909,93095110340545198871167012),(1912,99517682000020),(1914,1144030867007455301),(1916,1121515067961319577),(1928,136904768413877),(1929,136902688039081),(1936,8855491120852114456661),(1939,1761493),(1945,9408681751889541669027),(1946,16913350765),(1947,136903627710633),(1949,103915929796773),(1956,72846340749790159054356616),(1958,968387181864665239),(1960,138554573168797),(1961,12214247475),(1972,68010268698602297288630432),(1973,68010194893605556223967384),(1977,15570952358),(1984,8855491120852920500334),(1987,1139539913106489517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130408a83ff13c5 0x1aa43528bd5097e 0x2e52070c97d0eaa 0x1042b7880d0222) (w 0xa9c2dd889706a2 0x16c5cf8663165a 0x1e9c3be8523008e 0x1a3c22f869303ca)) (q (w 0x227c27588a90ff6 0x1041de88548083 0x1df43fd869305be 0x16c13284eb01c2) (w 0x10644f88a90a46 0x1fec349841b1c69 0x16c44f84eb0efa 0x1f6c2e48d2881c7))) (q (q (w 0x2c9425f84c1057e 0x25f43aa86a90d4a 0x148c02082b901c6 0x194c44f88a909d6) (w 0x241c0034041808e 0x227421b83611106 0x11c02d845f0082 0x3b5c5708aca8083)) (q (w 0x16e2758d36808f 0x1e746a840e3913e 0x11e441083650b6a 0x118c1a3878d1836) (w 0x10440084290f02 0x226c2b6841d0ade 0x13ac40287af115e 0x24dc259410b913e)))) (q (q (q (w 0x228c2d786831956 0x15b420e80410216 0x117c45788050f5e 0x242a085c89f09d6) (w 0x227208ac68f0bca 0x42c08a809f0b26 0x67444f84eb0082 0x290c02d410b8082)) (q (w 0x227c08582a707f6 0x227c56a805a8217 0x1a0c24d840a822b 0x2b5402081150b5e) (w 0x2a8c6dc4115855e 0x3954365889686c3 0x2a8c0ca439d9146 0xef604f86b50b4e))) (q (q (w 0x1045e98ae701c5 0xfee3eb8e1681c7 0x22bc085889f09d6 0x104377811501c6) (w 0xef41b085a687ff 0x13ac1fd809f0c86 0x22bc0858041113e 0xffc08a845f01c6)) (q (w 0x16bc2da805a8083 0xcda020c89f0082 0x130202dc4790e12 0xa1c41d40e38eaa) (w 0x107453284788217 0x1f3208ac56d1136 0x3d468142878752 0x26ac569809c866f))))) (q (q (q (q (w 0x2eea1b0c4a9006a 0x16a415886450122 0xddc2038a89138a 0x117c02083610b6a) (w 0x2b41b943bd8d1a 0x115410e82b107c6 0x16d41bb84071512 0xd841de84a9006a)) (q (w 0x3cdc346845f0082 0x26ac04e40ad95a6 0x226c299803e813b 0x10dc44e88a3007f) (w 0x22a422f80ad18de 0x22a2056c041006a 0x1f2210ec883008a 0x18432e85f50336))) (q (q (w 0x3be440f88a30466 0x2b47198883043a 0x10401a84a9013a 0x27442a868d08be) (w 0x117c02080350952 0x2760208c6f0d1a 0x138444d8a7510d9 0x6a2056c855103e)) (q (w 0x276440087b7013a 0x1d471f41a99146 0x6a4270889d086e 0x22a422f84970f12) (w 0x1a120d4c041006a 0x220c42a82b1177a 0x2b444e843700ea 0x10401a88a90352)))) (q (q (q (w 0x10463c807588be 0x228c5e785e88353 0xd445481a9051a 0x274346845f0082) (w 0x351203ac85500ea 0x11aa0d4c61d02fa 0x117c44e86f709c2 0x33f21b0c09d0d1a)) (q (w 0xdce40d85f500c2 0x9a448f81a90089 0x184439d880d06e6 0x10dc44188531016) (w 0x228c454819b06c2 0x116020803508be 0x12b401a81810439 0x6060208855008a))) (q (q (w 0x60421b803f1139 0x22a44518045051a 0x27422f8041006a 0x10463c803f90aa) (w 0xe5c22c8d96808b 0x290c31882bb0562 0x125c056889d0b5e 0x1d401f80450f12)) (q (w 0x27402080351152 0xfc3ab8040807f 0x1d6483803e808b 0x218a056cabd147d) (w 0x27405684e1157a 0x22742708075008a 0xedc2fa89d2815b 0x11444e80ad116a)))))) (q (q (q (q (q (w 0x10dc71f40ad813a 0x22a422f8075015a 0x4ea03ac041006a 0xfc6558045013a) (w 0x2fa01fc85500ea 0x19aa022c141011e 0x10203ac5dd1a66 0x1ae203bc03f00ee)) (q (w 0x2b601f89851332 0x12d205fc0771145 0x4ee2db8d450d3e 0x189c09d83911075) (w 0x10401a88a90c3a 0x10dc44180770d1a 0x225c2fa889b08be 0x2664164413b813a))) (q (q (w 0x1bc4407880d13d2 0x17d41aa80590276 0x22a440f88971136 0x27405f8041006a) (w 0x4ee22f84371106 0x202c09d817904b1 0x10401a845f086e 0x2274270870e8277)) (q (w 0x2fc04e868d0276 0x138404e84328277 0x5a449a4181913a 0x6a658b81ab0a7a) (w 0x1b94580853d05ed 0x13cc0d482e7146a 0x2af402c822109ea 0x17d444b883b06aa)))) (q (q (q (w 0x202c44d809d1152 0x10401a84371106 0x60461e886d08be 0x2fc09d84ad055a) (w 0x1af205fc03f0082 0x4ee10f8c970322 0x1a9c4068cdd1141 0x10401a88a9179e)) (q (w 0x60601f82a100ee 0x4ec02584ad0089 0x12e00f82a1006a 0x60209dc83d18b5) (w 0x2fc01f80410096 0x10dc483809d08be 0x117c2fa813b113a 0x10401a88a9017e))) (q (q (w 0x317c056878a8277 0x2b602080351152 0x1e6c2fa85870911 0x64402588971142) (w 0x2b444e8437120e 0xc1435e827d00f2 0x274020845f0276 0x228c01f80bf0542)) (q (w 0x34da01fc89b00ee 0x10042708077013a 0x10644c803f807e 0x7345888aef031d) (w 0x1de01f85728097 0x1ebc3f4897d1085 0x137c25f409d8fe6 0xc439540ad8756))))) (q (q (q (q (w 0x2fe11882068063 0x4ee1bb85b10789 0x267449d84151a21 0x1a620c0caad0c72) (w 0x253c20885df059a 0xc6c01c863f0c0a 0x39c44a741a9863a 0x1e942578852840f)) (q (w 0x19d43118918843b 0x1f7412083ae84b3 0x26bc04e8798851b 0x27456b89e28563) (w 0x3322166c7f30f5e 0x18c4334412f825e 0x1d0c426893485ef 0x1dc218dc67b0fd2))) (q (q (w 0x1f5433a83f715ea 0xd863f489e50fe2 0xdce27d8d250d61 0x9a21c8c79f05a9) (w 0x309a0a6c14d0476 0x1b94164423b89d6 0xff436c42c98dae 0x173c2e9858d079a)) (q (w 0xeae3cf82dc872f 0xc9c17f43af8f72 0xef621f8936876f 0x11ea1e2c8d10999) (w 0x1ee21e6c119023a 0x24440c881cd1662 0x23945d58dbe87c7 0x26642c7816b146a)))) (q (q (q (w 0xfee33d87eb0e5e 0x249a1fec12b0eb5 0x9fc47088eb00f2 0x102607b800887ff) (w 0x102e5888e590256 0xe5a06dc51301b5 0x3a1c3f543978376 0xf601e86ba8837)) (q (w 0x1afa20ec9291661 0x6a43574421846e 0x1c46fb41a98c66 0x273c026827c8867) (w 0x115614f83191396 0x1bf222cc5951401 0x26a411c80430002 0x10e0c889108003))) (q (q (w 0x24445818daf14b5 0x80436040938126 0xcac20987b88403 0x104e59185e10bba) (w 0x228a22ec4d71131 0x1f545b8846b99c6 0x35c45480a71022 0x331c6e444878972)) (q (w 0x20443ea880f0f6e 0x179422584868913 0x17426a83250d2e 0x226a243c0950d1a) (w 0x35c454849798fe 0x126e483860c8933 0x3c82254c9611141 0x229c04a80c100ba))))))) (q (q (q (q (q (q (w 0x16d420344ad807e 0x118c1a38114880f 0x204c3c0878d0f5e 0x226c26b8c7f101e) (w 0x17400d889f022b 0xfc45380950182 0x1e4530889a896b 0x12d41528d8d09bf)) (q (w 0x1be42da840716d2 0x30402e889d095a 0x30601f88a7012a 0x512020c041114d) (w 0x227a0a2c40707da 0x24e42ed440789ae 0x2984096861d05ae 0x1e420b8c6b1a82))) (q (q (w 0x72c3058448895b 0x2fec5fb82790bb6 0xd0c1a284ad011e 0x2adc2d64279809e) (w 0x22a45b4864518b6 0xc5418c82730072 0x17444e8305062e 0x176a139c4370d1a)) (q (w 0xd166ba893912a6 0x2982224cb3b0a2d 0xd1430e85a118c2 0x9cc58688a90892) (w 0x227425984170d0e 0x16d421b83ed120e 0x514192868d00ba 0x11242d0834484e7)))) (q (q (q (w 0x40a20bc32504f6 0x9e41a2851701fe 0xe4454855d0c8a 0x105c18b83150632) (w 0x7c1928273054e 0x241c44e85b51546 0x1a3402e83ed012a 0x226a07fc437028a)) (q (w 0x19142d2836513ce 0xc5c18c825f1152 0x51407f889d060a 0x2a344564103886e) (w 0x234c46788bd0b7a 0x9ce1b2896a84bf 0x1e344be89310d4a 0x9f21a2c7ab0f4e))) (q (q (w 0x11740e9427984f2 0xd146198279054e 0x1a845b4855d04be 0xfb404a8907113a) (w 0x1a3402e84371546 0x4cc17c814883a7 0xdc4007804f05ae 0x3e69685a5140e)) (q (w 0x35d41f283e91aa1 0xa0c2d183250892 0x74c37c800f120e 0x40c361855d1152) (w 0x3fc21b81451546 0x187426f868d00ba 0x15740e986f9001e 0x2a8c08186c31152))))) (q (q (q (q (w 0x514346805d113a 0x2a8a007c0ff086e 0x30445440ff886e 0x1f7c1fe84188183) (w 0x3fc06083190d5e 0x514346805d086e 0x3e0208899001e 0x3a9a060c3191339)) (q (w 0x3d4441a40ff8fea 0x22844d08b111a06 0xe3416f8c0501fe 0x112c44d85f50a66) (w 0x20ec0b5888d1146 0x26f414282a510aa 0x1a3444e88a90d0e 0x395207fc00f093e))) (q (q (w 0x40e00785e51342 0x4ce37684890931 0x227a0a2c44b001d 0x136c07041499636) (w 0xae40a288af113e 0x40c0a487fb04ca 0x38644e88a901fe 0x5ea07fcc9f0aa1)) (q (w 0x40e7628f3b1f0e 0xc540e283af0319 0x2542da80a91ee6 0x384453849b0322) (w 0x2dd409940a9801e 0x241c05488a3012a 0x17444e849b0896 0x229c06d83ed012a)))) (q (q (q (w 0x3c602800f01c2 0x158c58185588153 0x111c225864d0832 0xd400786af0fbe) (w 0x1f1425440db8632 0x6dc16f87e71006 0x228c15383af11da 0x6442258d011ad6)) (q (w 0x229c18c800f1606 0x2a406080350dda 0x56c1d58b1c8183 0x2a406d80c081c3) (w 0x3a060c00f180a 0x384c0254133980a 0x3dc6e1899f0097 0x2c4472c81cd0906))) (q (q (w 0x36c06081330fa2 0x3c22680a90632 0x2a62418c42801f 0x15f2060c0fb114d) (w 0x8f447440db893e 0x12fc26d86910bea 0xea41ed80db115e 0x1e4406087250f9a)) (q (w 0x22a4353880d1332 0x255c0548123063a 0x327c17988170c3a 0x112c48b8d0305be) (w 0x229c182800f180a 0x3ee226889d07da 0x4ce0e68c930e49 0x2d8451686311ea1)))))) (q (q (q (q (q (w 0x734006800f006a 0x24e407d8e13089a 0x22a20a2cc051a06 0x27ac7a8415b962e) (w 0x282c4a886490596 0x11341828e13028a 0x112c0e6800d01f6 0x340c49c85e505be)) (q (w 0x128c57b4145980a 0x16dc1bf8e6f1d8a 0x112c006895f030a 0x8c4085826882f7) (w 0x5ec081817d10aa 0x3154355880f0e7a 0x22a406d809516d2 0xe44a8812315de))) (q (q (w 0xf741ed861d12ae 0x33bc6f28b450056 0x4cc0a2818f0f9a 0x30140e68d030896) (w 0x3c436844d01f6 0x111c7a840db860a 0x28b41658b6113d6 0x1ef4094800f0152)) (q (w 0x113422788350052 0x2a660280db05a6 0x1bca06dcce108f5 0x1f5423540fb8152) (w 0x2c4407b804a8207 0xf6c3e6404b9cb2 0x15f40258c9f07ce 0x4cc205849f015e)))) (q (q (q (w 0x2c4407b8009023e 0x2a46028e59089a 0x30414384c48097 0x1a9440689990f22) (w 0x3ec30e86b11152 0x2c4406182df0816 0x22740548c051cb2 0x12c22588af089a)) (q (w 0x1c9434b404b888e 0x2a60258437039a 0x248468180f90649 0x1692054c0a91272) (w 0x2044b440c19862 0x24c4168878e81f7 0x3041b2837104be 0x42e454889d16d2))) (q (q (w 0x47e0fd8db905b1 0x2d840858d270181 0x17642658437001e 0x112475e891105b6) (w 0x3c07c811f086e 0x25405489391242 0x42e0258325026a 0x2da43568ba30d61)) (q (w 0x47e02584370a3a 0x44a094c3ed10a9 0x30041988a710196 0x44e4c287dd08c6) (w 0x1bc41b2861d0181 0x44c3c5880d1262 0x226c44f8655085e 0x42c05482b91132))))) (q (q (q (q (w 0x21b40948231023e 0x10dc44e88a9001e 0x254c59740c18096 0x12c21b80c101a2) (w 0x101c44c40c18216 0x10dc44e80c10217 0x2a448840c18096 0x12c44c40a98182)) (q (w 0x2a4453804b807e 0x2a4025805c8153 0x10540d185aa8097 0x25dc6d38a430cda) (w 0x18e45568ae3138e 0x1e1440f40a98b5e 0x3c841188b1f0b0e 0x227442a88a10216))) (q (q (w 0x35c1f6805d086e 0x3c436804b012a 0x30644c803f114e 0x22844518e5b1075) (w 0xfb404a804b10aa 0x21b444c803f114e 0x2da2060c0c1001e 0x36c182851d0d62)) (q (w 0x8c42c3807f0962 0x239c42f88cf1052 0x44e025800f10da 0x228a08fc51d0749) (w 0x204c3d7889b14de 0x22a424380a7112e 0x83c44e809501ae 0x1bfc37141298096)))) (q (q (q (w 0x20ac41085870bce 0xc4a099c0d71146 0x4240bf871b0e9e 0x2fc672841902a6) (w 0x1e4c3a0845b04d6 0x4cc03f8c3901b6 0x2bc04a81970572 0x16dc025820f113a)) (q (w 0x21b411886a10896 0x215406080b5001e 0x47c0948d0d1136 0x3c0cd8b710226) (w 0x30422580af016a 0x20aa057c04b041e 0x2fe61c86eb0b0e 0x8c43c6889d1136))) (q (q (w 0x226c3c680be81b7 0x36c71588ce817f 0x215439e8ce501b7 0x39540a488010336) (w 0x3c43688a7113a 0x36c24041138096 0x16dc44d85a906ca 0x5f4400878d115e)) (q (w 0x227472a81490226 0x2d405788a70096 0x36e007886d0182 0x217c42d8c391031) (w 0x524400878d01b6 0x229c025889d1caa 0x2d4007886d015e 0x36e02581790182)))))))) (q (q (q (q (q (q (q (w 0x32f2089c04b02f1 0x301410d81850392 0x395434882df0b6e 0x20344cc80af114e) (w 0x223406b8113014e 0xd4454804b0182 0x200a057c00f01b6 0x2ba06dc1490206)) (q (w 0x302057c0c10896 0x36c44e41038896 0x127c72a817901ae 0x32745d88aeb114e) (w 0x30402580af07da 0x36e61c881e815f 0x366c3c581139136 0x1b3c43683a31caa))) (q (q (w 0x229c00780af0182 0xfb4025809f113a 0x22bc1ce4129913e 0x112c26d804b01ae) (w 0x2274054889f0252 0x3041f688a7013e 0x203472a8d9a8153 0x22a402585231cee)) (q (w 0xfb405488a7047a 0x2a6060889f14fa 0x22a429981031135 0x228a094c0a9006a) (w 0x1394273883b03ce 0x90c15c80d90d22 0x266405780d7114e 0x39dc40887d5101a)))) (q (q (q (w 0x223401a88a90252 0x12c1f680c10152 0xfb44538e5514fa 0x2032054c0c10096) (w 0x29c42a88a1048e 0x223406b805d0152 0xd4454804b0182 0x29e060844b0a8e)) (q (w 0x218c47885551091 0x2154118844481b3 0x3c43681491002 0x29c45380a90096) (w 0x4a6060844d113a 0x13b406c8a490a49 0x1afc38981388267 0x204602814b026b))) (q (q (w 0x304c23d852b0ae2 0x1e343d784dd1872 0x10a43e987d90d96 0x226c276813301b2) (w 0x22745b8811f113e 0x35c0818129041e 0x304025800f10da 0x3e05380a9015e)) (q (w 0x224a06cc4db113d 0x29e053800f012a 0x228441d8ea710a9 0x1a3c40087b7015e) (w 0x3c04a88a7014e 0x30453e804b0152 0x35d42888696801f 0x395445385e50182))))) (q (q (q (q (w 0x229a053c04b001e 0x17940258e550d32 0x1b72007c0a7001e 0x25040df404b8eba) (w 0x2a60ac80aa814f 0x2ae01a800f1c81 0x1cf44078a1114f9 0x112c44d881f0ff2)) (q (w 0xa84156886d1146 0x3c44180351152 0x1e5a055c7970156 0x1cca055c0ab050a) (w 0x1baa057c0bd11ba 0x1c74407823f0b16 0x113444e897518b6 0x220c01a88a90c4a))) (q (q (w 0x2bc71e40c1801e 0x3c44180351152 0x34aa057c0ab0896 0x24640608969047e) (w 0xd9c03d807d0e3a 0x16429989e712ea 0x3c44180351152 0x14c03c80a480b3)) (q (w 0x21fc182879b133e 0x1cfc43682a100b2 0x207c0088a7d0a66 0x17d471e8221017a) (w 0x228c44d88971076 0x3c441844b015e 0x2ac01a88a900ba 0x184c4a188188023)))) (q (q (q (w 0x316c407880d0e7a 0x214c142844d113a 0x30f405a886d1016 0x1740078883120e) (w 0x4424f80351152 0x238424f8011193a 0x17401f8899111a 0xd603b88a68023)) (q (w 0x203202cc011113d 0x8f4453405d805e 0x35fc4504077812a 0x3c441807d90da) (w 0x11d446e80590d12 0x1dbc05a86ce814b 0x2372052c0a50157 0x36a057c0ab08ea))) (q (q (w 0x136c68e88010f1a 0x22740558059114e 0x29443080af10da 0x83a03bc44d00ee) (w 0x29603b80411a96 0x227403b84a700b1 0x228c48280ab814a 0x9cc23c40af812a)) (q (w 0x1a2423a80cb022a 0x2d602c84d70b6a 0x22a43618f1100f9 0x3c4418689016a) (w 0x227402c85b5015e 0x3264342407d814a 0x226405585b500fa 0x10404a88a300ee)))))) (q (q (q (q (q (w 0x1de44d804180ee 0xd602080351135 0x1062e7860f0b99 0x226203ec44b00ed) (w 0x227402c855b079e 0x1f4052c07708a6 0x1f40088f808157 0x2ac03b80950746)) (q (w 0x1f603b8a8f006a 0x228a055c4570069 0x1f601a809500fa 0x35c22580a50155) (w 0xd403b807d012a 0xfc55d88aa806b 0x1de06b88a71bd2 0x22bc42a805d0ffd))) (q (q (w 0xd4008800f1106 0x22a404a88a70896 0x229c01f8899120e 0xd40088007012a) (w 0x200202ec00f1106 0x214c72a8695017e 0xd40078e3310da 0x16404f889d09b6)) (q (w 0x1745d2898b0d86 0x1f604a88a70b5e 0x2e9403e8cab0555 0x226402e85af1366) (w 0xfe04a88a7007e 0x229c4518de90da1 0x3c44180350022 0x35ea02ec03f01ae)))) (q (q (q (w 0x9d457d815d03d6 0x301c2bb805d04a2 0xd4008800f180a 0x1a02ecb71007e) (w 0x3c4418011006a 0x176483805d00fb 0x228204ac03510a9 0x1b0c26084bf143a)) (q (w 0x22a417081610eaa 0x246c4c38ab30efa 0x207c41d86631c7a 0x123c02c803f0d12) (w 0x3c4418233006a 0x16d404a8f131136 0x17444c86f900ba 0x25602e80110216))) (q (q (w 0x27c052c90700f9 0x10c204ac095113a 0xfc008800f0aee 0x17444c8095014a) (w 0x17401a80e880bb 0x3c2ab807680bb 0xfc01a80590022 0x27c44e844b17a6)) (q (w 0x1214451807d0ab6 0x132c4504077807e 0x214c42a883b0e2a 0xd403b805d1146) (w 0x1f603e800f007e 0x220c45385790f59 0x22bc01a8855001e 0xfc45184290022))))) (q (q (q (q (w 0x1f204ac05900ee 0xe6434b40a5855e 0x385428584d50c3a 0x2de43ea87ab0b3e) (w 0x25462c878f0f1a 0xa24454809f113a 0x22bc42a800f1106 0x21b403f80350022)) (q (w 0x226c052881f00ba 0x228c02c838100ee 0xf6468d403f807e 0x18427482e105c6) (w 0x1fe03f8a55127a 0x225c03f8b491131 0x2940cd881f007e 0x65c42a889b115e))) (q (q (w 0x174436807700fa 0x220c0088059006a 0x17c552400f801e 0xb72008c46308ca) (w 0xd66e182d50812 0x59c0e880270099 0x13600788a4807f 0x37a4453889918a2)) (q (w 0xff4629863900b3 0x27c44e80270016 0xc64581827d050a 0x2c1fe87de804f) (w 0x9c0e882d501ee 0x2c0c0b38c0500a2 0xe42013c319013e 0x1f7a01fc167007e)))) (q (q (q (w 0xc6467382a30916 0x23fc4ac88f280bb 0x35ac6f6405f801e 0x38401a8159024e) (w 0x27c18c8027007e 0xb7c1428e5680ef 0x384680807705ae 0x27c18c8027007e)) (q (w 0x21e461f886480fb 0x200462987b715b6 0x212c02f86910c3a 0x38403e88ff1a62) (w 0xfc01a805d036e 0xb5c16f8027013e 0x9e007831900ee 0x72444e8c0500b1))) (q (q (w 0xb9410a8d01050a 0xebc10c8c530172 0x9c04f80370632 0x27c1d781c91222) (w 0xd601380370632 0xb7402880f70015 0xa0c6b7821505aa 0x27c0138033006a)) (q (w 0x39540a440278632 0x3c6c388a4806b 0x2a641a08a2c807f 0x259c4e0821718ee) (w 0x37e404f8aaf0262 0x1abc17281650c66 0x22bc25f40518c66 0x16604f889d0896))))))) (q (q (q (q (q (q (w 0x130c3ee85890791 0x16202ec79108d2 0x2c6c2f280d10752 0x22743f589990f22) (w 0x27c028889f0af2 0x219a02cc677114e 0x11442c8834f05ce 0x11a44f9823b08ca)) (q (w 0x1fac3f48899130a 0x220c2bc867700b2 0x14404f889f114e 0x17e028889e80b3) (w 0x366c55a85ff0d25 0x19dc3f589af1332 0x33bc4884077915e 0x229c2bc80770bca))) (q (q (w 0x288c04f889d0572 0x18cc04f88a70af2 0x1de02f805100b2 0x227433b868b0fd5) (w 0x27c02f8579114e 0x2544118841c80bf 0x2c4c43687e3060a 0x17c28e88af18a6)) (q (w 0x1dc02880590c66 0xf7c2ed4051801e 0x18cc34c8c8f1312 0x7ac6a740598c0a) (w 0x6a4319810505fe 0x181434c8cd300b2 0x16402888a480b3 0x3c2e14051801e)))) (q (q (q (w 0x17e007882e80b3 0x12da03bc00f118d 0x3c46a407d801e 0x25600788fe80ff) (w 0xada052c00f10f9 0x3c15a40ab801e 0x2d60078394815f 0x31d205cc00f1521)) (q (w 0x3c5e240bd801e 0x3060078e1e817f 0x2c22007c00f1be5 0x62c35981b118aa) (w 0x3460478d8c8197 0x3c1428297103e 0x61c48e40d796d6 0x227206dc5b90196))) (q (q (w 0x134c44e40e1992e 0x319406b863c81d3 0x35e0078b6b10aa 0xbac5ea81110a59) (w 0x13bc4cc897d0f5e 0x1fac3f487f309e2 0x3de33b8a8b0fda 0x32e00c85b90195)) (q (w 0x40e0c58a630501 0x23c5fb89f508fd 0x2934450810300f2 0x40e471889b0316) (w 0xd941198c7703d1 0x22746808c631106 0x22bc08188a9013e 0x25f44f288e31136))))) (q (q (q (q (w 0x35c45186770fd2 0xa5c44f881f0316 0x2dac007828510aa 0x62c00c80da81af) (w 0x161c41388a081b7 0x34044418233182e 0x87c58441038316 0x258c04641058572)) (q (w 0xe457e8b5d06f2 0x2c2468c8d8d17f6 0x40c0c581051106 0xa5c40f88e30702) (w 0x31945e7408d850a 0x2c22082c00f0c3a 0x1fa44be86a7060a 0x22a404681050cee))) (q (q (w 0x2dac06b88550206 0x207c0688285001e 0x3c5b58855052e 0x11406d408d850a) (w 0x225a022c0190956 0x3c1428045011a 0xa5c40f80d716d6 0x144454408d90aa)) (q (w 0x36e2dc81d481a3 0x1e1a081c63b1889 0x16c40d941058b72 0x45619683588223) (w 0x25204fc09f08a9 0xe7c03b409591f6 0x47e28688b680ef 0x4a031c06307e5)))) (q (q (q (w 0xeec44e401387aa 0x4a61e0889c824f 0x2272099c3bf1139 0x13fc44e413989fa) (w 0x54e2a0889c828b 0x22720acc5451139 0x131c44e41618a06 0x59e268889c82cb)) (q (w 0x2272069c0d31139 0x133c44e40cf819e 0x5ee282889c82f3 0xf0a0c3cdf51139) (w 0x12e4551418d8972 0x2e25c800a831f 0x1592004c4b90011 0xc641b9419b8972))) (q (q (w 0x4f614f813c8347 0x17b20d4c1f10699 0x3bc11341b18a52 0x50c0a2857c81df) (w 0x6de0c880228367 0x14820dfc5b10045 0x96406641c5977e 0x72604086ba819b)) (q (w 0x74633b84e1145d 0x19c42ea82c10985 0x13020e9c7c10f22 0x1d8c38080850536) (w 0x632042c3f506d6 0x178c006860b0822 0x6560fd81950bba 0x190c6a38c5d0aed)))))) (q (q (q (q (q (w 0x9fa0f3cf3503ab 0xfba027c651009e 0x8b20f4c1d5133a 0x6060c0820715b2) (w 0x60445181d51811 0x79c0f48d11063e 0x33fa0c0c5e510aa 0x36ac04b41d58086)) (q (w 0x377c04c848d076a 0x36944c885b30316 0x98414e8cf283cf 0x329c4d180f504ba) (w 0x3af405441e985ea 0x38c3be40a985b6 0x96c07a80a881c7 0x80c05341eb84ba))) (q (q (w 0x2e0058048814f 0x1260c98f4d04f9 0x138c06280e308c5 0x10ac35f877881c7) (w 0x148c26d82b08327 0x3ba101c7e912fa 0x1d9407040318062 0x83e09985da840f)) (q (w 0x85633b897b1491 0x266439481df0d21 0x20243f584f109de 0x85433b84cd0c4e) (w 0x189c11242178852 0x162c0f1816e8433 0xb2110c5970b3a 0x83a112c5db024e)))) (q (q (q (w 0x1894550420f8c8a 0x89e6618b270d4a 0x330c593892b0d49 0x8f6313892a8477) (w 0x1692128c7cd01c1 0x4a42ed425986fa 0x97c5ab818684bf 0x49c2f04187819e)) (q (w 0x173c31483b084d7 0xa40c642738baa 0x360068b5712c6 0x194208ac3d10229) (w 0x19c2cc42758322 0x19e3db89af0dd6 0x27ea13cc28f0099 0xa06350880b115e))) (q (q (w 0xa0e01f825504f1 0x6b409682110651 0xa1e0c18ce704fe 0x9540c1c1830ca1) (w 0x1eea144c44b180a 0x96c039802d02ea 0xa144c4899b04ba 0x1eea0bac04d0506)) (q (w 0xa0c14282978512 0x11cc1f586d48537 0x6da150c0710942 0xa143cd82a580b2) (w 0x222a153c28300e2 0x1e9415342ab86ba 0x5d428880710556 0x5d614182850512))))) (q (q (q (q (w 0xa5a143c171050d 0xa14141804d02ea 0x9740b880ae82eb 0xcfc641428384c2) (w 0x1f045878ca6852f 0xaae03882aa854f 0xab64cb8c5b119d 0xabe250829708e5)) (q (w 0x31a445142b180e2 0x22a415ac8a11136 0xade33f87e912fa 0x31f2160c97f0569) (w 0x226a165c8a11bc6 0x11bc34d42d198c6 0x1a9429188ce85a7 0x44c44f42d998fe))) (q (q (w 0xb7614e82888227 0x235a141c2831809 0x120c4d842e191ea 0x279408942e38ea6) (w 0x44e436867f0fd2 0x3daa15bc2b714f9 0x262428882fd093a 0x22a4457896c85ff)) (q (w 0xc4e33d87e912fa 0x316c44d43158896 0x1fa44be88a9063f 0x5d4225880b0cfe) (w 0xb4c53e82f5009a 0x1b9431085cc864b 0xf242e38a350b1a 0x6e40dd80c7018a)))) (q (q (q (w 0xb141638ee7037a 0xc1413b40c58472 0x1ce445180c5018f 0x1fac3f487470f82) (w 0x49443684910cfe 0x21842f283e71106 0xb7c02681750daa 0x14441e382fd05ea)) (q (w 0x1e9403282d31312 0x112c08940c5864a 0xc94026817500ca 0x14c423c40c5818a) (w 0x9c445d88d906d2 0x6e633f87e913ca 0x24c423483670e39 0x226c65786d718be))) (q (q (w 0x22a440f88a31106 0x25f44f28a7d112e 0x5d4225867f0fd2 0x36f416982f5009a) (w 0x13120ddc2d305fe 0xccc3ed81bd857e 0x316403d871d12d2 0x1e444f2891918c6)) (q (w 0x1fac3f484690e86 0x19ec6ab830b0612 0x227c441889b115e 0x112c53e88a9103e) (w 0xbd402681750376 0x2eec61f41bb85a6 0x16042a6854f1a22 0xf9c22581250aea))))))))) (q (q (q (q (q (q (q (q (w 0x144417e86d508fa 0x188c38e42779312 0x161c49f8041190e 0x228c1f788a106c2) (w 0x1fac3e089b708d2 0x19ec3f489e50a6a 0x279462c857700ca 0x22bc33d87e91236)) (q (w 0x207c44f88831136 0x19417a804d02ea 0x3140dd82770f4a 0x23da020c44b05a6) (w 0x31644088951a76 0x1020ddc2b10d2d 0xb4c4c485110542 0xa7c6d28cd884ef))) (q (q (w 0x27344b683050b06 0x25f413b889f115e 0x22a444d867f0fd2 0x3c9c17d82f502ea) (w 0x9de169804d0082 0x2a845ca8b2903c1 0x277411c810f06d2 0x21b4631842917d6)) (q (w 0x225c451889f115e 0xf1c17a88831136 0x1fac3c880650142 0x279439c87f10faa) (w 0x19fc3f987af0fd2 0x9dc3d28f270376 0x262428880410556 0x43e026817505a6)))) (q (q (q (w 0x335c0a381a1016d 0x2de13e827f0642 0x1e44708c59113d 0x43c2c1829f016e) (w 0x6ec33f87e913ca 0x1c4155827700ca 0xbec17e85110082 0x5d402682d31312)) (q (w 0x29e05389608083 0x21a447b85d11101 0x1fa44be800f056a 0x10422580b79bce) (w 0x2c44602410f94fa 0xc7c405831f060a 0x25f40878a7d1152 0x104007867b0fd2))) (q (q (w 0x39442885da828f 0x82c11e824f0eda 0x31fc29988df0c3a 0x226c1e382b90b8a) (w 0x24e418f88a30372 0x202c18f40e59aea 0x1fac3c880e502eb 0x19ec3f489e512fa)) (q (w 0x29f40a388a9001e 0x1342258041021e 0x70c18f8a7c81cb 0x19ec3f4897d0e72) (w 0x1344058041001e 0x396072870d0896 0x2de02080b714f9 0x23846028533049d))))) (q (q (q (q (w 0x25f405b8175021f 0x22a46f387e914fa 0x1a6a05bc04d0896 0x10fc092858501fa) (w 0x1424072849d016e 0x10400782b6816f 0x43e0878a7c81cb 0x14e443980011111)) (q (w 0x25b43538a7d18b6 0x2dc050810f1016 0x1ce44be87eb01ca 0x10400786790fd2) (w 0x6026844b1152 0x252a072cbe516f5 0x1bc4da8a7705be 0x104429800f00a6))) (q (q (w 0xa5c34b406f8e1a 0x1424072806f08e6 0x214c53e8a290942 0x28a406280410e1a) (w 0x4386880b016e 0x29f2000c04d0896 0x1be020800f0582 0x2384299897f049d)) (q (w 0x1040078a7d180a 0x29f46ab88e0818b 0x3c03780c51016 0x112c02688a90082) (w 0x50c4da869680df 0x4037843f0b0a 0x628480b70942 0x13ec2ba8b5b121d)))) (q (q (q (w 0x21b439b815f180a 0x1c0c19383e7024a 0x142434b8a1b0c2e 0xe2c16f804110aa) (w 0x25444aa406f8002 0x5042a689670012 0xc9c1f3811f0af6 0x19402086170e06)) (q (w 0x128428486971436 0x351c000806f180a 0x31c658406f8002 0x17c42a8231017e) (w 0x1bc026405f80fe 0x161c0d4884680df 0x19ec3f58bed0fba 0x87416f8855001e))) (q (q (w 0x1c3444180410716 0x1fe000806f1452 0x2de28482af0d2d 0x2dc03f805f0149) (w 0x2b1c5148041001e 0x1a5c1c5844b00de 0x1ff2000c5090002 0x26d407e8001093a)) (q (w 0x14241c5869700de 0x18741b28a5a8003 0x22a424b800f9262 0x19dc3f4897d13ca) (w 0x453e8c0511c2 0xa8c065405f809a 0x17e225805e80df 0x286c34b8827076d)))))) (q (q (q (q (q (w 0x17c0f8838b0346 0x602085090002 0x17e0c380d30c69 0x1fe06b8d21175d) (w 0xc441188e931225 0x237c36f875110aa 0x1d0c156824f17aa 0x19ec3f4897d13ca)) (q (w 0x301402080d711c2 0xae4000844b11d6 0x296454804d14fa 0x25f44f2800f05b1) (w 0x238433d807f0fd2 0x29f42258c0501ae 0x405288a9009a 0x20409a400f8082))) (q (q (w 0x226c089886d0142 0x1ec1e5407f821a 0x4dc26c8c8d0a32 0x22841f7881f18b2) (w 0x228c3e0889f115e 0x1fa44f287f30f5e 0x19433c87eb136e 0x52c15c8855112e)) (q (w 0x12bc470844b180a 0x10400080d7001e 0x21dc1518f3280f7 0x239c6e48c7d0462) (w 0x2c408a408190aa 0x2c645980a5991a 0x304c0798da900fd 0x1e405880eb13ba)))) (q (q (q (w 0x20428f8c5918c6 0x19422f807b1146 0x112c602814b10aa 0x27943f589b711c2) (w 0x19e43f987af0fd2 0x406b800f095e 0x169203dc04d0082 0x31dc321818500b2)) (q (w 0x227c631836500ff 0x238433c87e913ca 0x12bc020806501ae 0x301403d8001001e) (w 0x2065ae896280f7 0x17aa03dc07b0099 0x6bc43d40b18322 0x29445040b791e2))) (q (q (w 0x1fcc3d7838108be 0x1fa44f28c630a3e 0x215405b80d70cf6 0x1e426480b100ca) (w 0x194631836518b2 0x35c33d87e913ca 0x12bc602889f00f6 0x402088e1001e)) (q (w 0x131203dc04d0896 0x340c061889f0a3e 0x353c4b182f90752 0x1e440e680650c86) (w 0x35c470867b0fd6 0x301400780410002 0xd8c03dc04d00f6 0x406b867b0fd2))))) (q (q (q (q (w 0x35bc05840a58082 0x318c62c836500f2 0x37e40c6407980ca 0x6546a78b130052) (w 0x31dc51c8b5903f6 0x318c1b285f700fe 0x1440328c0511c2 0x279444f844f0c86)) (q (w 0x406b867b0fd2 0x294020807b001e 0x227c03c8c048053 0x19ec3f489e51136) (w 0x406b80290896 0x6026800f0082 0x24da007c2350841 0x69406d8d11086a))) (q (q (w 0x3d43af4029933a 0x47405340419d76 0x29a41a5861f07ee 0x54c47a80e880f3) (w 0x226203dc2d71b5a 0x228c325807f8002 0x25a2052c04d1142 0x28ac04386711806)) (q (w 0x258c070408797b2 0x3840678d02814f 0x29c0938d75005a 0x248411240a79362) (w 0x2de4b48a2a8163 0x20e29e80830d99 0x4b410f40898112 0x297a05fcda51322)))) (q (q (q (w 0x2e2c4888b61039a 0x49c2eb8dce8187 0x191401c80d301d2 0x4e405380c58c8e) (w 0x2de4b280b6818f 0x191406281590071 0x272c48040c58c8e 0x28da065c2f503d2)) (q (w 0xe412680ab0132 0x12632386450092 0x31c4b280871105 0x8f428e86e50e46) (w 0x1a9c35488df0c4e 0x32bc62d840f1c4a 0x1fac3a389b70b8a 0x19dc3f489e512fa))) (q (q (w 0x444c83551146 0x226c30e80c2810f 0x15c05b4099810e 0x103c71289190dca) (w 0x31c0498539103e 0xd543f589b70132 0x18744d480871136 0x1aa428e86a70c4e)) (q (w 0x228c33b87e912fa 0xb0a04cc0011132 0x2f64110867103ae 0x25941e985f91456) (w 0x389437284bd146a 0x2f245b985390efe 0x1aa431380991106 0x26dc04386a71352))))))) (q (q (q (q (q (q (w 0x25f43f58747130a 0x228c1aa86770fd2 0x226a043c0011132 0x187435182670186) (w 0x31a04cc86d061e 0x147406340ab98fe 0x196c0ee8bd8816f 0x1b9451a80db92ca)) (q (w 0x2dc5b985371c4a 0xc3418780990d4a 0x1fac4c289b710da 0x1fa44be87f10faa) (w 0x226445183550cee 0x207a04cc0870002 0x226c71380938126 0x189431389e3079a))) (q (q (w 0x228c00088990c3a 0x24a05bc2650572 0x2ac44d8e270092 0x215405b86a50a3a) (w 0x26459a8af90196 0x19dc3f489e512fa 0xc14000889906aa 0x11a401e4049810e)) (q (w 0x2794609847b081e 0x21546d2883a807b 0x38c5c683d30bf2 0xf444d840116e6) (w 0x1894351823d0dca 0xd543f58985136e 0x1fa44be86d7060a 0x228c00088990cee)))) (q (q (q (w 0x259421240938616 0x3894372879509f2 0x32bc2318c7f18ae 0x1fc43ea87eb130a) (w 0x1fa44be86d706aa 0x36c5c640998cee 0x2dcc29b8e250dca 0x24c35280991792)) (q (w 0x202c44186d70616 0x1a341aa80870092 0x1fac4c289b70ace 0x1fa44be87f10faa) (w 0x444c88a30cee 0xf8a024c0a5112e 0x49c756408785ea 0x12602488a88127))) (q (q (w 0xe417c80cf1d79 0x5640a989b10162 0x26609c80c7018a 0x30c48881cd027d) (w 0x132043c2f5010e 0x2f3c4e140498092 0xc1415387ea814b 0x228445180a50cee)) (q (w 0x2ae02688a9179e 0x312c12d82a90081 0x1845be404185ea 0x1f4c407807880c3) (w 0x8d40b680670f86 0x215463e8eab0b0e 0x13445488a31142 0x19e05583ef0572))))) (q (q (q (q (w 0x220c33b82bd0835 0x187c2c380a5182e 0x13403388a31142 0x12ec28a40679152) (w 0x3c1a783390b36 0x3e4c289b70fba 0x316c46f826713c5 0x189431380990a66)) (q (w 0x1fa44f2897d0572 0x26203cc8a30cee 0x1fa44be807918fe 0x134033889b0cee) (w 0x2c40158eac80f3 0x3ec60b402b9242 0x226c11c87110133 0x29633b87e90e72))) (q (q (w 0xd9453d894d0e39 0x25944e58a5b103e 0xac06e82fd01c2 0x2ae00088990272) (w 0xdac60b83330379 0x14cc62d8931066a 0x25f43f587911136 0x2c633b87e913ca)) (q (w 0x226c29d80ab1c79 0x228c33b87eb136e 0xfc59e802a8157 0x21b4052808d051e) (w 0x1d8c05881390156 0x237c11e86e50d8a 0x1fa44be89e508d2 0x220c31286270cee)))) (q (q (q (w 0x1241c088a31136 0xae30e807900ce 0x5c40f806110a9 0x65c0378da5146e) (w 0x175c04940178702 0x3845818c6b01d2 0x191c32280390566 0x23400b8e3c80c3)) (q (w 0x1fcc38280ab00c2 0x4e400088990cee 0x147418286e50da6 0x1a9c58286d711be) (w 0x1d0c2348c7f0d4a 0x19dc3f4897d13ca 0xac451889b1106 0x5e03c80670092))) (q (q (w 0x8e2dc818b0045 0x5e45480170099 0xae1bb8a5b1221 0x18601581c10929) (w 0x201a03cc3770b59 0x18601580610c8e 0x8f4049c83112d1 0x2154145816b1732)) (q (w 0x220c2ee80870bca 0x1e441d89f703f6 0x228c30e878306ee 0x1ce44be87eb0e5e) (w 0x19c00b86790fd2 0x22a400088990092 0x24c00740a590da 0xdb441d885502d6)))))) (q (q (q (q (q (w 0x11d41c08783010e 0x100400088990e5e 0x47448c86e90ec2 0x9c466186a70d4a) (w 0x29448f88830802 0x25f43f588a310da 0x19c00b86790fd2 0x5c03088a90092)) (q (w 0xa3a007c04900ce 0x5c00780610f06 0x3e026804900ce 0x3a00bcc0b01cd) (w 0x6bc42a40499b7a 0x18602488a110da 0x1d2049c5871185 0x10f464080a58b66))) (q (q (w 0x69c57c869d1aea 0x2ae3188605085e 0x177466981db154d 0x3c03086050c62) (w 0x161c7634061809a 0x2154441808d0163 0x3c38680491142 0x2de27189a68093)) (q (w 0x8dc5528eb10b35 0x20c40098602818b 0x2ddc1498bd914e2 0x20ec44b8bc102d6) (w 0x2614397876910aa 0x19f43f587f1136e 0x8345b585b11106 0x194c34680ab18f6)))) (q (q (q (w 0x12403f8dbd0b8a 0x3e026800f00c2 0x4e4548bcf1495 0x227a024c2f50d31) (w 0x5846a44061801e 0x99a055cc8f02f6 0x22bc44d80c790b2 0x3c45486770fd2)) (q (w 0x2ac291896c8197 0x30e03388a90186 0x2dc5cf82270add 0x1f9444180a709ae) (w 0x215422180011132 0x22a430e80cb0186 0x25f43f5898500ce 0x19dc3f987af0fd2))) (q (q (w 0x30e43680611146 0x19dc3f4897d1495 0x30c065c9250802 0x30e030800f1152) (w 0x237c12285cb0005 0x25f464780ab09aa 0x1fcc3d787e913ca 0x88c49a40038cee)) (q (w 0x30040b5819911be 0xe0400180d710aa 0x5f40c580591076 0x109c1b285ad0b4a) (w 0x19c457889b08f2 0x1fc438f87eb130a 0x1ebc3f489e512fa 0x444c86770fe6))))) (q (q (q (q (w 0x1874061826500c2 0x3c45486270c4a 0xcbc35d40039146 0x27cc39084690192) (w 0x148c4cb84c1097e 0x21c05584d51106 0x1fac3c88067191e 0x226433b87e912fa)) (q (w 0x22a431280610002 0x3baa043c0031146 0x1bd44718bc302da 0x2c9437382331782) (w 0x1fa44be87eb0e5e 0x2ae42a88990cee 0x29c26b82cd132d 0x21c06b80ab1106))) (q (q (w 0x187431286270006 0x1fa44be80671152 0x444c88a30cee 0x30c1328061001e) (w 0x3c45480610196 0x3c4574003809a 0x1860078d210802 0x2f22033c1690b31)) (q (w 0x1fa44be8b2704ce 0x19dc436800f113e 0x28c2b8408780c2 0xf4561898f1246) (w 0x24644f18241047e 0x2f7423c87dd1712 0x2f544f2898511be 0x1a943148bc912fa)))) (q (q (q (w 0x1fcc4be87af0d52 0xc32987eb0fd2 0x227c000889900c2 0x9944508587001e) (w 0x248a01ec677010e 0x2b45d9856d013a 0x226444f88a10216 0x1e444be87af17aa)) (q (w 0x1fac3f487f3130a 0xc329800f0002 0xf633b803d00c2 0x1862c385ef00cd) (w 0x2a94233824b1ba1 0x161c37a87dd046e 0x19e4db8519130a 0xf6026803d1151))) (q (q (w 0x382043c0871151 0x942051cd751a06 0x181402f80a3024e 0x49c0b28eac8147) (w 0x18c463d85db000e 0x28c441800f0c0a 0x1340438003007a 0x1fa404e8d28800f)) (q (w 0x227c08586770a46 0x1714329800f0002 0x22a40038003007a 0x240054003809a) (w 0x356c65382db063a 0xbd434d8af903da 0x354003c6d500ca 0x2e0018dbd0742)))))))) (q (q (q (q (q (w 0x14c416815f1c05 0x904232801114ba 0xa343ee802109c6 0x261423488f10b0e) (w 0xeb40c9400f80ca 0x24fc5c88241069e 0x19644508c7d08ee 0x1f542348b73001e)) (q (w 0x1fa44db89850f82 0x226433b87eb0fe2 0x2c23e861d00ca 0x41d080071106) (w 0x1b542f28dbd0ace 0x2112003c6090006 0x15846788c710082 0x21dc26a84e3189e))) (q (q (w 0x24240298d8b08ca 0x26145b982f51896 0xd3c65f815f0b0e 0x19dc3f589b7127e) (w 0xc03288a300fe 0x228444180070002 0x3e4054400b8596 0xbd402489b51c16)) (q (w 0x2f840d2400f99a2 0x2cc461877f1166 0x334426a80070002 0x2e001800b001e) (w 0xbd418c809f03d1 0xb42007c0030002 0x11a41208b55033a 0x227c085888303a6)))) (q (q (q (w 0xfbc2c387dd1456 0x1fac3f489e5136e 0x228403288990cee 0x1dfc01488968043) (w 0x334426a807f008e 0x3c00080030042 0x154a005c0070016 0x8617a87530906)) (q (w 0x1c03280010215 0x63c0bb40298006 0x19400081d905c6 0x225c17a80030ea6) (w 0x14c0148c4b0efe 0xc0058065048a 0x8403f8007113e 0x226a010c00b0006))) (q (q (w 0x17201ec8af038a 0x20ec1d481990446 0x16e42fb817d04f2 0xf46dd837700f2) (w 0x1e4438f89e50c86 0x1fc43f483570b2a 0x27cc1228c170fd6 0x220c44b82390cee)) (q (w 0x1dfc44f88a310da 0x19400080291132 0x1c001800b00a2 0x15dc00140218042) (w 0x2c0108007001e 0x321c1c18084800f 0x318c62c8a6d0b96 0x135c23184650a3e))))) (q (q (q (w 0x1c026400b821a 0x3e05781ea800f 0x215404680b11141 0x351c3408883000e) (w 0x1f72010c04d0006 0xa633d87eb1ea6 0xf6497845904a5 0x226c5d9805b097d)) (q (w 0xa444f810b115e 0x27943f58791130a 0x20ea014c67b0fd2 0x1adc3c181df002a) (w 0x225c1a78063125e 0x118c1188b730dea 0x2e7c6c58bb3169e 0xa444f810b10da))) (q (q (w 0x261405b87f10e3e 0x226406b867b0fd6 0xc000885500ca 0x198a00ac0070042) (w 0x228c32080f300de 0x26dc03288a10216 0xa633d87eb130a 0x226c2b7800b18b1)) (q (w 0x2ecc44b802b115e 0xa4321889f0216 0x26143c889e50f5e 0x19ec3f587e90fe6) (w 0x99406b885500ca 0x17 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072789),(1,2081021),(3,2072757),(4,734173611150237787),(5,631421963849817026709311922261),(6,72846562340419668203036763),(7,579420018390815588911865462936),(8,102762089250983202271731730),(9,14094456518576550183126),(10,16980033657),(11,841828244070040665017823887388),(16,2072801),(17,110513268121769),(18,224855228514332),(19,1148556459149582519),(23,229256563482677),(24,945824576286716071671379591198),(26,1711496516294647899),(29,13020446739),(30,419247982628201457379674868181639432077346),(31,12215058489),(33,14429905063),(34,8301940157861751759001),(37,2804202367019250974748),(38,120),(39,7896080263042750005400),(40,17114734827),(42,68008866511834724789567636),(44,131957033337000),(47,8892393622245230207066),(48,195720250761257),(50,2089050),(51,15385129551858254651420),(52,873797844385079445),(53,959373385405841557),(55,1080974423769817241),(58,72846562344939212158386344),(59,1135039061720531028),(61,557139515535317973770578378842),(62,977398781112287384),(63,2072660),(64,71939757200665364160536739),(65,4686017978109652295711),(68,63476924875601423528929915196898992159),(69,557138306830746684840423358600),(70,12080586809),(72,1013428127148531865),(73,128657088340052),(74,1135039063197188132),(75,968380584794800279),(76,14499685825323066605591),(77,963859941059395735),(82,72846562344939213836386478),(84,1053945679448416410),(87,101717040758936),(90,1080994767016624294),(91,1531273906789720093),(92,7859159752197920850084),(94,596755109204251893699490087064),(95,628944572244982824852795072681),(96,6715430086732680462484),(98,7221379647748527495281919016583196),(99,1860056471401324599),(102,65140062562023934513149002802505523230),(103,102814874558554),(104,16175161470),(105,102815008776282),(107,123157382897721),(108,123153691680859),(111,1013430876934242385),(112,1327194),(118,6896328777757587974243245244186668),(119,14094681636423095124008),(123,2576175541247758933314062388731928),(127,8744716069821694279861),(128,1067465274222354605),(129,16174932169),(130,1148528418180473001),(136,1085486271345270920),(139,13909417057456738754619),(141,115463853326510728799469599),(144,100616455331999),(147,129206375243866),(148,129206240960602),(151,8302025743848535482519),(153,129206509461594),(157,132505581199543),(158,6752323569931961704584),(162,123709890469978),(164,1711491012092592219),(166,107605835413450544845873187),(170,132506923630758),(173,9371508998777810174012),(179,13624369242),(183,22971509232241996432949276),(188,14966546522),(192,140200014356532),(193,7896035226495780937880),(198,927853687049044059),(205,9371950409822925733979),(211,1085498367852109997),(213,563009331613106212),(216,13909417057455664980053),(217,68010268680583497376800858),(218,72846340749793457857699976),(219,127555698352291),(223,1085478023464411302),(228,14499532691390863786007),(229,927845989192491161),(232,563016481123295317),(234,118209782390937),(243,76775681844548667346165929),(247,743160466217926712),(253,100067035119783),(254,6287735160944980050885271418634268),(255,8892402629997462618280),(256,6003905237122396916678806995238942),(257,13909417057455665012760),(258,123159329726664),(259,1044952774717284442),(263,129758144356442),(265,15571083455),(266,4464621033075992436809),(267,314474553374970578961829535784),(268,91883048272674323580682280),(269,9371990927924646035626),(271,628944572244982827601775485086),(272,881445951772531728233001189404),(276,1860126296564482142),(279,132506923630631),(285,118488824206725254811992119),(286,1765480880501809182),(291,229256563875893),(292,563016481055899684),(296,1062978718233223258),(298,117110136447129),(300,130857454723279),(303,1071986469458436186),(309,1062978718434410586),(311,767587508751158529750236323878),(312,4686017992405652463672),(313,60154260318906063223797990903155015722),(314,963871487609299096),(320,8265105217608932647033),(321,7859159752197920718996),(323,628929761796811337279447785608),(324,959367887982076073),(327,100066833408057),(328,100063678767129),(330,544964695325745172),(333,959366236633767993),(338,8855337976473410928803),(341,8117526771866264838297),(345,855784546662342809),(346,14094393464881889140827),(349,132506923630790),(356,7748821341412801958693169382514718),(359,210023767457854),(366,117110270763177),(368,1058459724167856291),(370,140203907621051),(373,1711436585461260333),(375,2804179850670448672796),(379,8892393622248250540208),(385,1711496516294647893),(393,76775054650746561526439992),(394,76775054646242961899069496),(397,21104030033893782720988294599976140828),(405,9371792768990950310058),(411,71032214168626262086713493),(414,13624737989),(424,1531292598487588937),(425,13577375657530682105897),(429,8560262144832692625603),(432,113945723119710774787432504),(439,12618144953603627343897),(445,130857454723267),(451,140203907162275),(452,6815701749346197538292087801585689),(455,1049456374747553989),(459,492747146377226122766426051674968863113244),(474,1085495067370872990),(478,1148550411231764648),(482,20106865615956130799775266960549724190),(486,188022327336991),(503,16108044397),(504,1540340482491244631),(507,1657386792527847503),(508,13577312606038266601520),(509,2535600816100924426463128978685977),(511,76775054646241862454919289),(512,1761370),(513,945885326617211867331729629209),(514,1148531167026667686),(521,9372008968161745920170),(524,1076483471210889374),(527,1697985717413249149),(529,8892344075504248758444),(534,479136183784248833237107495046275626401817),(535,129758144192687),(537,959370086871015577),(540,900812289283104805),(541,8855491107653075984456),(552,186925366026317),(556,544989986441961492),(564,27716444195),(582,131405465510039),(585,1603340848153141321),(614,544997684567212080),(635,29017651170518961221894172),(640,1080987064260730976),(643,123709890928812),(653,8855491114250145751124),(659,8855491066420986871864),(666,1540281106178498585),(671,945824576950983527901086203934),(676,1148541614467653815),(677,114856808255410536155144250),(685,17114685655),(705,959367338091905177),(711,208915598319661),(760,1747465382212231196),(761,29017651170518961222033452),(764,13134590733973237112873),(766,14021182889409192509485),(778,1071985916682657955),(790,12765570287404727853075),(798,16175194270),(807,72846562344939213769277608),(811,1148550410090913967),(816,9372081019710080008285),(825,208915598368813),(863,218257487577106),(868,130857454723230),(875,1720444884227678255),(877,3252549),(878,217708402933788),(880,222656205258780),(882,213860246470686),(884,217708537167902),(890,27984830499),(893,132506990764202),(901,737364),(904,11437553315291949621270),(907,8265105231898758324310),(909,3252519),(911,3481897),(916,2804125800877313556508),(919,3416373),(924,3383607),(929,227057674674255),(932,1148548761964232878),(933,59152836550375828698353982977071194140),(934,1711436585461522509),(940,127555631227049),(948,3481929),(949,3187019),(950,3219787),(961,14430052521),(968,3416411),(973,828761848514101396),(976,1085495067035492510),(977,121504424468540),(983,3514721),(984,9298240007917838893258),(986,544994935116857380),(988,927844889882189994),(989,92369178271801),(992,3416427),(995,628946083328137066932733698104),(998,1062978718233223331),(1002,3481969),(1005,27716763698),(1006,27985199154),(1007,140202632241335),(1008,1071986469458288813),(1010,1720444882952609847),(1011,1711499815500619836),(1015,195720318378052),(1019,13135225823437870047300),(1029,139650460467263),(1035,8781708642108717629594),(1062,563016479579676728),(1070,9408924959464767217833),(1082,1720444884227907663),(1111,15034138719),(1116,1071984269025960136),(1119,8302025742198462685332),(1124,66498779238544706291056793),(1126,563016479579480093),(1128,29017208394613598349279262),(1133,16107151469),(1135,1720563082667417631),(1136,1744982),(1137,118209782292633),(1138,11363739314099469885459),(1142,77076917053675704140742808),(1148,1878069770197835800),(1158,563016479982395465),(1160,1761442),(1162,68010268680585699822969026),(1164,215509513912350),(1167,1720444884026351671),(1177,216059135492124),(1186,8670811988390464225443),(1198,132506923385002),(1203,140202833862830),(1204,26374594578),(1206,1720477324451766366),(1214,3383679),(1215,25703686200),(1218,3416405),(1224,100617462030486),(1225,27918278712),(1226,1711436583984865309),(1228,3416445),(1229,959370087005331609),(1238,995364245246672952),(1243,3416421),(1244,572023680512278584),(1245,210015244394575),(1256,130857454461097),(1259,1711436583984922653),(1265,2877975834164675854366),(1266,3383639),(1271,4686036005156035461182),(1273,66526628192324),(1275,115463853646305335274045495),(1276,131400163336254),(1277,69827109306430),(1278,3407993),(1279,3121273),(1289,1067481769648562348),(1290,132506721837219),(1295,4132570630348928827422),(1297,68727597793372),(1298,1711436585126027341),(1304,107603031922717144818294820),(1305,138554371817629),(1306,213310356422684),(1316,13577312605488510935113),(1317,1720498217320177774),(1325,130855172759715),(1326,66527702040612),(1332,1720444884228071518),(1340,8892344063958369771673),(1342,1744986),(1353,563016481123303480),(1355,116556621914203),(1357,65289853400927223680278664),(1358,563016481458847800),(1362,3136257265096450080786),(1365,130857454346403),(1368,1657393389933281360),(1378,138552692940891),(1383,4686017990756787740728),(1398,1711436585461620827),(1400,1144036913717919918),(1409,104465886896278),(1410,1720477324451766382),(1413,107606351922296704683540516),(1415,1630397080936497259),(1416,1058450378654703779),(1418,563016481123041336),(1421,1711436585126076507),(1428,11437481256048577101871),(1435,132507057873052),(1438,8301940156211544694937),(1439,124828527693225132896780379),(1449,132507124703430),(1454,117661368910023),(1455,819747501359702073),(1459,1324112719359836199),(1483,102266125508775),(1484,544994935116832809),(1492,1720444882952609823),(1493,26106159122),(1499,1603340845535633449),(1507,11274723365),(1510,132506923491529),(1514,210015244501039),(1515,186922681573396),(1516,1603340846676647972),(1517,968378385838825631),(1519,115463853326510728799469615),(1524,68727597793340),(1528,186922681475101),(1531,16040943774),(1533,129205905178782),(1538,1745058),(1539,14295687335),(1543,851249057170817080),(1544,13577366650333440614441),(1545,1540282755446284355),(1547,8120975410),(1550,14021128846211247677481),(1551,1711436585461309485),(1552,1711436584387567645),(1553,557139516568452749233728192661),(1554,66527634587698),(1555,68727597662268),(1556,1711554783766814749),(1559,1751970081485447198),(1568,1540300897388191817),(1571,1531292598890307604),(1572,1711436583985127484),(1581,1720444882751512638),(1582,140203705983159),(1583,1540300897656692758),(1589,117658147291287),(1597,132506923229353),(1599,1720444884026613847),(1601,130305551278274),(1613,9408767319731363627158),(1615,112162871140533),(1616,918837140670292132),(1626,208915598680141),(1627,195721459228708),(1628,66527030706212),(1633,1720444884227645487),(1634,7464758664006353824778966415245360),(1638,1711436583582212125),(1643,94569275646117),(1645,101167216959525),(1646,1878102211830980715),(1653,959370086870974617),(1654,103912238424172),(1655,1071986469458370723),(1657,11476992165),(1663,968374537346662553),(1664,1148520721666203814),(1665,1058449279075770522),(1668,11437553315291949621286),(1669,140203572158634),(1673,1044940129259937958),(1676,842274297670394025),(1678,208923316428892),(1679,1080966173539803194),(1681,1148548761964175519),(1686,130857454461103),(1687,8560118012049813168264),(1696,963877533245440151),(1697,7896107292886314451095),(1706,1135028614817333413),(1709,1067474619869798548),(1716,115457101750653244953444382),(1726,195719647174733),(1732,1071985917487956135),(1735,72846562344937562890952873),(1737,1148519072331587750),(1746,104465887043753),(1749,130856313708710),(1750,113262516986039),(1755,1071965575784620183),(1762,29017651170518961557438492),(1765,1711491017931202668),(1775,139651869827258),(1779,206720401080441),(1783,138552223965370),(1787,846776247090618516),(1789,103371053621283938575827002),(1791,918837140468826260),(1803,208922913775708),(1817,102266662002749),(1820,9298240000219713241181),(1827,1062978718501658782),(1830,9298212978621948969053),(1834,15704498285),(1836,1058450378587398298),(1841,927844338582708382),(1853,195728774242372),(1858,8265096208206829166646),(1865,1917027),(1868,8265096218102433816648),(1876,10805797016),(1877,131949516382244),(1884,4464494909192990515237),(1887,8892402629995650212011),(1889,101167217778845),(1890,1058448727910678691),(1896,1711496516295360637),(1903,131949784932444),(1906,1878133001713205322),(1912,99517682000020),(1914,1144030867007455301),(1946,16913350765),(1956,72846340749790159054356616),(1960,138554573168797),(1972,68010268698602297288630432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x261405b80671141 0x2c028867d0fd6 0x8406b885500ca 0x40018015000e) (w 0x8f2000c04d00fe 0x247c388853f0132 0x1b5c39c811b060e 0xe33d87e912fa)) (q (w 0x27944be87e51bf5 0x2e24e83a6800f 0x1b2200ac001114d 0x8604885b10c7a) (w 0x1faa014c2a30089 0x644070402b91f2 0x382020c5b102aa 0x83c12f837f14b6))) (q (q (w 0x1041f88b52808f 0x237c18d40498c62 0x19ec3f489e512fa 0x176555891080b7) (w 0x15ea031c6310b66 0x19944b381f31426 0x12ac21f86570cda 0x19e31c80510b62)) (q (w 0x32e2015c02b0ced 0x305c11b8aa51d72 0x1fac4cc858f119a 0x19fc3f586f50cee) (w 0x33c59b805e80f3 0x163c66680c480bf 0x26144cc86f50fba 0x114401e407f936e)))) (q (q (q (w 0x1fa01ec58b0b12 0x1fe33d87eb0ce2 0x163c03f803d00f1 0x1fac4c2872f1332) (w 0x1dd4662403d8cf6 0x1d0c02d86e503be 0x1a443f887d50106 0x25f466187eb1332)) (q (w 0x16a03cc6790fd2 0x1fa43a1801706a6 0x1fc43ea87eb130a 0xb846d640178cf6) (w 0x1fe0708b11039a 0x215400a808d0079 0x26ec558403d9132 0x132041c919047a))) (q (q (w 0x16c4332403d807a 0x82c50f4085887e 0x316c63f88df1882 0x13da043c9e512fa) (w 0x3c42cc8d7d03c6 0x10fc2d8864e8123 0x31fa04ec6310133 0x27e4be8087185e)) (q (w 0x197c0cf83850e95 0x26dc0f182230b3a 0x1fc438f87d50fd6 0x2bb427282ef0cf2) (w 0x1a440788271022e 0x17d433c87eb1332 0x5340bf40a3953a 0x8e41838d0917be))))) (q (q (q (q (w 0x26dc49982ef0e32 0x1fa439c897d0fd6 0x1a8c31640a78cf2 0xecc5b3826904da) (w 0x1ba43b689690e36 0x19c42c4811b0106 0x77c65b87b50cb6 0x1e444db85f503c6)) (q (w 0x1ce43f887d50fd6 0x19e43f4897d1986 0x13940538a9d09ca 0x266434880f104e2) (w 0x2a742fa86790fd6 0x16c421f800a8107 0x27c1e68c5a8017 0x287a04fc9e512fa))) (q (q (w 0x31fc3a188df17aa 0x29e4f2897d0a66 0x29c44d40ab91a6 0x2282056c247014f) (w 0x112c05640b1848e 0x8142ed40ad807a 0x1fac05687e88167 0x2b633c801510aa)) (q (w 0x240c33c82470fd5 0x442a80d111ee 0x2112056c0ad11fa 0x2c2a05bccb5183a) (w 0x30742f940c38872 0x26642c786911076 0x19e454987eb136e 0x81475f8074818b)))) (q (q (q (w 0x17742ed81ff0b62 0x1d62f28e550c62 0x2c633d80b10fd5 0x1992064ca7d0079) (w 0x2b406440b38166 0x3261078e46815b 0x2ac432f816b0431 0x1ddc36d842b1616)) (q (w 0x1b8449986dd0e56 0x9c42fa8a9d09ca 0x26543f887d5136e 0x19e43f5899905d6) (w 0x8f40e489e28197 0x1bd41e68bd518be 0x304c2998c7f18b6 0x117c06588e10a66))) (q (q (w 0x27944be82710ace 0x19e43f5802f0fd2 0x17ec2728a928197 0x2154065803c819f) (w 0x2a72065c015015a 0x2b4065801501b2 0x159c2fa80c48197 0x32c056885508be)) (q (w 0x2c2a062c015007a 0xf422f8381178e 0x1fac4db8999016e 0x14bc07b40d58cf2) (w 0x85c10a83fb047a 0x24cc36d80d50186 0x1a442f982ed0dba 0x117c2fa8a9d016e)))))) (q (q (q (q (q (w 0xbac4db80cb007a 0x5433c87eb1332 0x2de0628855015a 0x2c600a80b110a9) (w 0x42401d8e631c65 0x4a409986e51756 0x3bc0af87b10e4e 0x167430e86270c4a)) (q (w 0xf1c1ea8ab10cbe 0x24417685f31b8a 0x1f544be82eb0d22 0x1fc43f489b71332) (w 0x17d454e86790fd6 0x194c42a803d08be 0x2dc0cb8015015a 0x406580b10ace))) (q (q (w 0x237c31380308077 0x233c558865f10ea 0x21ca018c5f51b8a 0x8ec4e8811908f6) (w 0x15a430e823d0d52 0x1cac077865f0cb6 0xc465a86e11266 0x65c22f85b90896)) (q (w 0x17d434882ed05d6 0x227c10b88968063 0x1f544be89e50062 0x1fac3f887e91332) (w 0x65c2fa8a9d0cf2 0x32c00a80b70076 0xc601e8855015a 0x2ca439483f90c5d)))) (q (q (q (w 0x196a01dc6e10f96 0x8c401dc03b03fa 0xc601888a8815b 0x228c02882e5111d) (w 0x19e43f5802f048e 0x2c600a803110aa 0x228c03280510069 0xc433c87eb1332)) (q (w 0x207a01ac0b1002a 0xa544728053117e 0x2edc3388bab068e 0x23b2058c16b1732) (w 0x2de0c58d010546 0x20ec05b80ad10d9 0x1a84441844b0162 0x1f543f5872f136e))) (q (q (w 0x19e43f487390fe2 0x91c16f889f146a 0x2bb44ca869109aa 0x2a74067802f05d6) (w 0x1fac4cc80150bea 0x19401e80350cf2 0x3012017c03110aa 0x78c2cc4031870e)) (q (w 0x186a01ac6010d22 0x430c403d8002 0x2c60008300815b 0x37ba05bc0011465) (w 0x471c40c38002 0x32e0008e4c818b 0x1da04ac0010129 0x456240778002))))) (q (q (q (q (w 0x3560008660819f 0x3cd206bc0011aa9 0x47a840db8002 0x6000802681c7) (w 0x176c05982050149 0x28d2013c631085e 0x7fa052c5f1144a 0x6c444d40b38c62)) (q (w 0x39e0c48f4881cb 0x2f6a074c09f0149 0x136c46040eb862e 0x3ce17489d681df) (w 0x230207ac53d1751 0x3de58d868f09c2 0x234c416836f10f5 0x134046802e81f3))) (q (q (w 0x42046c243005f 0x1384623846900ae 0x2340768c488023 0x4600888f880af) (w 0x1602076c11710f5 0xd417740fb9d52 0x395406c8a928213 0xba086c0650217)) (q (w 0x33c549410f84aa 0x245208ac0650227 0xcec0da89670846 0x29e400c885d074e) (w 0xaa421f85bf0956 0x2a5c68e4119805e 0x19e43f589990237 0x47e06c8d1c823b)))) (q (q (q (w 0x60a092c02b1189 0xd7a094c02f053a 0x266c23980c3067e 0x4d601784a100e2) (w 0x2b3c51a8c2f1055 0x19cc65a8c210092 0x2074414882501ea 0x25f43f589991066)) (q (w 0x112c33d87e913ca 0xa7c0db879a8093 0xbc12a813780e2 0x16c460381548273) (w 0x2f54314842c827f 0x227c4578a4b09de 0x3c444182e71152 0x385c72a86911142))) (q (q (w 0x1ebc09c8049027e 0x1fa43f9899912fa 0xe04225867b0fd6 0x19ea024c5b10ca6) (w 0x8b209ccbcd083e 0x31ec69686670fc2 0x179476885b10c62 0x19ec3f589991b96)) (q (w 0x4e418a80498092 0x432024c0490626 0x4da024c04900a2 0xa601785b10052) (w 0xbc0c5829d037d 0x15f41098b02821b 0x6441da8121025e 0x127421f85b1180a))))))) (q (q (q (q (q (q (w 0x6c005811108da 0xa6086849d0052 0x33c34785e50131 0xa408686310082) (w 0x2f5431583968083 0x226c44c80f50636 0x25f43e0888305ce 0x3c433d87eb0fd2)) (q (w 0x228404cc8a9162a 0x10472a8e17019e 0x19ec3f589990276 0xe2014c0490052) (w 0x22a2020c63d1b1e 0x2aac602412f960a 0x4bc30e85b1026f 0x3622097c02912fe))) (q (q (w 0x181c0aa8103031a 0x10fc2d8849d06b6 0x4e653e809d0c62 0x3bc41168a151809) (w 0x4ee01780710b62 0x23240a3c2df02b5 0x15f4016851d0256 0x50424e85070556)) (q (w 0x51c675412b805e 0x30142be81730a3a 0x4ac4d6802f093a 0x4ec334863d0282) (w 0xa0a095c43f0b62 0x6c0058471181e 0x4e472a880b0256 0xbc0248029025e)))) (q (q (q (w 0x141c155802c8257 0x7e46754147805e 0x52e017814703ee 0x2c1ae81010159) (w 0x2dc0a5801b015e 0x12409781390256 0x552005c02f0052 0x8ac31885dd172e)) (q (w 0x12421f85b105ee 0x104034808a816f 0x29e4697811106e2 0x16c425582a90032) (w 0x262020c02f087e 0x33c045c00b0802 0x1fac45089991c2e 0x2dc72a81018cf6))) (q (q (w 0x2246b440b78016 0x21b439c826f0412 0x25fc33d8b050fd2 0x2f340688b37167a) (w 0x202c02486530b8a 0x22601780b70052 0x6d41d383eb0159 0x10fc25582a90032)) (q (w 0x224080412b805e 0x22600580b70bca 0x22844cc80990d1d 0x66a04cc67b0fd6) (w 0x262019c0370066 0x27420080379caa 0x26600580890092 0x2de4cc80cf1c2d))))) (q (q (q (q (w 0x27433d87eb0132 0x226044800b0092 0x147433d82290fd1 0x17940898b370366) (w 0x22401084ab006e 0x12421f80290016 0xde067868e8043 0x179400581130041)) (q (w 0x8bc13740218112 0x21b440585b1179a 0x19ec3f487390052 0x2dc04540218042) (w 0x266434780211142 0x2242f2867b0fd6 0x284c05e400b8016 0x7cc21183230246))) (q (q (w 0x41403389670e92 0x195c3c180850cda 0x2c0288639077a 0xbc2d88049087e) (w 0x8608b88c48017 0x22244268c2900f1 0x22444438d1f10d6 0x26644c28381112a)) (q (w 0xa6005867b0fd6 0x26642a589f701d9 0x1fa439c897d0fd6 0x90461240498f8e) (w 0x232c010888680cf 0x16e432181368043 0x21605588fc80f3 0x19e4044c7e90bea)))) (q (q (q (w 0x29f422585c50016 0x196409080de8117 0x11ca04cc61d17ee 0xdd41c783931846) (w 0x21404c85a70b5a 0x22c34882df1336 0x1fc43ea85c50896 0x30140c8849d0fd2)) (q (w 0x347426a8a7d023e 0x2c33c87eb1332 0x112c15a4085805e 0x1fa44be80851152) (w 0x2160058a7d0cf2 0x8a045c5f50189 0x228a04cc02f053a 0x2f62fa80ab8016))) (q (q (w 0x20ec44d80171131 0x159c1c0888305ce 0x2a4c34880f11b96 0x22a433c87eb1332) (w 0x100404c80bd0156 0x2c08e4017810a 0x22a200bc017010a 0x1fa44be88e118b6)) (q (w 0x5c4058a7d0cf2 0x10040248678810b 0x21400b800b06ee 0x228c00188a88093) (w 0x159c43680290472 0x1fac4cc80171b96 0x214024800b0cf2 0x266468e80cf017a)))))) (q (q (q (q (q (w 0x2c04286790fd6 0x26c1ba8c9a8007 0x190c602899b14b6 0xb7c6918113005e) (w 0x1fac4cc8691023e 0x190c03281810cf2 0x23400580030ab6 0x178c1f0803c802f)) (q (w 0x2e467981730bba 0x301446d869105be 0x1e433c87eb1332 0x5c00186430016) (w 0x194005811d005e 0x14d406640178006 0x20ec44d80a51266 0x41444182e7103e))) (q (q (w 0x152429380f11142 0x19454984e50216 0x1fa44f287f10faa 0x19e43f589991146) (w 0x2c00b8e550006 0x266c05b4029805e 0x149c3f582df0052 0xc032800b0cf2)) (q (w 0x2c3a014c02f002e 0x5c4555815d0c3a 0x228c4508c05030a 0x9546f387eb0f82) (w 0xa400b800b0b72 0x57c05c403d805e 0xb7c45089b7196e 0xf433c85270fd6)))) (q (q (q (w 0xbc01480170016 0x395408a80028017 0x287a001c00b002e 0x20dc40d830b0806) (w 0x1aa44dc8bd510de 0x25f43f88769000e 0x19f43f489e51bf6 0x7ec2d640078006)) (q (w 0x5e2d982068017 0xc2d98401040d 0xf603a8dca8053 0x18c42008003008d) (w 0x176c2ee8b5d0016 0x100401480030c62 0xe2414f881e8017 0x14c0af877b04c6))) (q (q (w 0xd445eb8bd9004a 0x225c44c883b06aa 0x220c01782df05ce 0x33cc4ae402581ba) (w 0x1b4083826102ce 0x11e01781450286 0x1c761851d0afd 0x11c45480af00fa)) (q (w 0x1a440a282df004a 0x100400585e5166e 0x1da453e803d0ace 0x1fc44db89851332) (w 0x194c01486790fd6 0xbc03285c50006 0x2e1aa8220800f 0x226a012c0bf005d))))) (q (q (q (q (w 0x1b5c078889900b6 0x236c4518691183e 0x266468e87e912fa 0x220c45486790fd6) (w 0x1c032840114fa 0xa627080ee800f 0x233c458808711dd 0x232c04388bc807b)) (q (w 0x20c43540479156 0x12633c8117011a 0x221a029c08d0145 0x226202dc885121a) (w 0x1fa44c286730022 0x1fac4cc844b00b6 0x4600380030cf2 0x1fa432985c5014d))) (q (q (w 0x22a400380110cf2 0x21c469406d80a2 0x940244075916a 0x842258075032e) (w 0x1c3f48d1d09c2 0x19e43f589990b8a 0x20e2024c06d0006 0x1d408b804900a6)) (q (w 0x8422587e90b8a 0x1fac4cc8d1d09c2 0xc03680070cf2 0xb7401740219152) (w 0x21b411c803a8093 0x12444188db183e 0x1fc43ea85c5032e 0x139427387e90e72)))) (q (q (q (w 0x228c35080071a3a 0x19e43f589990042 0x22e46c4403b80da 0xc01d80590b4e) (w 0x44010864300da 0x1fac4cc8d1d019e 0x1e003806d0cf2 0x226a008cef50fed)) (q (w 0xb9c44b88a901d2 0x266434888a11106 0x2a4c3f587e909ce 0x1c72a80030cf2) (w 0x862258a7d0ca6 0x225c01dc4931131 0x16672a89b71142 0xc010806d9326))) (q (q (w 0xd440054021800e 0x23472a851b0876 0x196425d8dc48017 0x117c77285fd1492) (w 0x228c44b861f14d2 0x25f445488a100b2 0x1fc43f489990faa 0x19e454980f10fd6)) (q (w 0x395400180210a4e 0xc60188021800e 0xc4003800300d9 0xd2403386be8063) (w 0x1b7465b87ef02c6 0x220c17388971076 0x26dc4cc86911142 0x2a4c3f584e709ca)))))))) (q (q (q (q (q (q (q (w 0x1940038e550cf2 0xc4001c0030042 0x3aac234816e8063 0xc0cb888305ce) (w 0x3c445087e909ca 0xc429386791526 0x1c72a802100ca 0x3e447e4003811a)) (q (w 0xe0018014800f 0x36ac00e8287012d 0xa740c5899111c6 0x1644fe4021805e) (w 0x227c0d888988063 0xcc57840678cee 0x50c21f827b0afa 0x55c016813514fa))) (q (q (w 0x1e6c06181f501ae 0x1c44cd85830942 0x19cc052402d805e 0x22f44558047013e) (w 0x1fa44cc80f311f2 0x194c02d86770fd6 0x11e0f3802e8067 0xc02381d50f75)) (q (w 0x344c6d24047805e 0xbc02dc5b30316 0x1e6c0c883fe80db 0x22a43dd806700e2) (w 0xa1403680151136 0x1d601780470006 0xaec30e80db13dd 0x1a426a83710b4a)))) (q (q (q (w 0x4c418280bb0afa 0x6dc0e58141011e 0x10fc25581030f42 0x1e601782850b62) (w 0x377c0998d8904f5 0x64412f806880fb 0x4f413f8055166e 0x72c10f8141011e)) (q (w 0x1fac02c863100fa 0x1e400f80330cee 0xb400a80a11152 0x11c03680750f76) (w 0x7e0178003050a 0x1bea016c9ff01ed 0x26646e58ed10bca 0x6d44b681cf101a))) (q (q (w 0x6445780e71a5e 0xfc142878304aa 0xc14785b3002a 0x9642204019805e) (w 0x8ac03180ac808f 0x16cc023866d0cca 0x11c0618df6808f 0x16cc1bd8aab00d2)) (q (w 0xa3c01f89f9005e 0x202c14080190006 0x4aa00cc01f1152 0x16cc59e8041166e) (w 0x187402e4041805e 0x43c02c880d160a 0x1042d9801500c6 0x11e001828f007e))))) (q (q (q (q (w 0x1041488033002d 0xa3c01f8015021e 0x7c4548019008e 0x3d416440178006) (w 0x20fc14c88228033 0x1fac0128058803f 0xd0c1bf40258cee 0x26446ef848d0b5a)) (q (w 0x238c037818b1b4a 0x1002019c02f002e 0x43c3f58999006e 0x5400b88a30bea) (w 0x6444c40478cee 0x25f41fb88831136 0x1fc43f489990faa 0x19dc4fd85f50fd6))) (q (q (w 0x22a440580171146 0x43c0198047002a 0xfc14282888033 0xce01780030032) (w 0x6401f82850045 0x2fec04a40238006 0x6b40128d4302be 0x844011801d0042)) (q (w 0x377c246812d0652 0xa140c58da51322 0xc00c803f002e 0x6da00cc02f0066) (w 0x129454d84730736 0x3f406b8071050a 0x266c2c181f50162 0xc00c828f0f76)))) (q (q (q (w 0xa143cd82a5005e 0x1eec1478071002e 0x7601780030032 0x279446f82c91105) (w 0x1fa43a1899912fa 0x5444d86770fd6 0x22a400e88991146 0xa3c3dd81d5002e)) (q (w 0x5e01780030032 0xbc5f48cdb14b9 0x5c08d80648033 0x7633b87eb1332) (w 0x5472a89ff0291 0x14408c801700ca 0x27fc01b4021802e 0x228c2fa810f0047))) (q (q (w 0x5400b80650042 0x14408780308043 0x860108015002e 0x54010810f0039) (w 0x54676899a8043 0x5c02880db051e 0x9601780030042 0x36c00a81d100c9)) (q (w 0x9444c801700a2 0x1944ff811e804b 0x259c7b44031802e 0x3b0c01884a1026a) (w 0x35c0588d93080a 0x266c3cd817319ae 0x5c14280710b06 0x94001828f002a)))))) (q (q (q (q (q (w 0x3b7a010c02f0042 0x94010889909c2 0x8600b8065002a 0x22842c382850031) (w 0x5c0288e550006 0xc010829a802f 0x5400b801d005e 0xbbc0f18a308007)) (q (w 0x26144cc8056802f 0xbc12a88988033 0x327c303826a803b 0x384010c1cd1a06) (w 0x96017800300be 0x19dc3f589990606 0x5c44a24031803a 0x32a019c0e1005e))) (q (q (w 0x266470b8e990076 0x395433b87eb136e 0xee72a8be8806f 0x86017805f0041) (w 0x9401b404781c2 0xbc154805a806f 0x106020803080ab 0x305a02bc0930121)) (q (w 0x11640f1886f0096 0x28c41aa834f08c2 0x13cc5f480f10442 0x266470b8057011a) (w 0x2fa433b87eb136e 0x395412a8567032e 0x1040178003008e 0xc600a803100aa)))) (q (q (q (w 0x106050802b1131 0xc4050802b0039 0x39444f401d802a 0x19dc44c84010057) (w 0xc5c159403194fa 0x35f4084404b8f42 0x1a3c07880030572 0xaaa02ac08d0b0e)) (q (w 0x266c16f8c9f0f46 0x12a02cc02f0006 0x164020404b8b62 0x19e4101889e80b3) (w 0xc402c828f0142 0xea018c8a9003a 0x266c3cd82df0042 0xbc0388003053e))) (q (q (w 0xc453e80368043 0x1e6c0ab83fe806f 0xbc038829f0b06 0x385c2f280268077) (w 0x266406c80278d1e 0xc400186770fd6 0x12c0174031806e 0x179404e8e54806f)) (q (w 0x11c70b404b9526 0xde01b800280b3 0x395402ac0551141 0x11c72a8b1500b7) (w 0x1fac4cc89b70006 0xdc02ec28f0cf6 0xbcc0a34037803a 0xbc2c1899b03ea))))) (q (q (q (q (w 0xc4001804100bf 0x33cc10d4063806e 0x1c41558c9f1bfe 0x356c3374069805e) (w 0x16c409d80690a0e 0x18c018843f0006 0x1a60178071003a 0x1a414780cf0095)) (q (w 0xc400e803700c6 0x266402c8002806f 0x5a025c6770fd6 0x13cc04680030572) (w 0x395434880f100ae 0x159c001804b008e 0x19dc3f58999136e 0xdc0188021002f))) (q (q (w 0x39540d54021803a 0xd1c19e83eb0bc2 0xb7c64f850708e6 0x266c0af8cf303ea) (w 0xc03884a10b06 0x840208047805e 0x8601b8031003a 0xcfc64187cd1cf5)) (q (w 0x11cc6028347067a 0xbc25080710006 0x356c0e384128097 0x13542838e1705e2) (w 0xc038804b005e 0x1fac4cc89b70062 0xdc010828f0cf2 0x172018c02f003a)))) (q (q (q (w 0xc400e80210082 0x33b4219401d802a 0x9244734021805e 0x33ac4cc815f1636) (w 0x2c5433d82df0fd6 0x40328021051e 0x740288e550006 0x19472a802d005e)) (q (w 0xb9400a801d00a2 0xba00ec01d0006 0xa7401740218552 0xde0b8802e8063) (w 0xba025c257005d 0x974017405985e2 0x18e038802e80bb 0xba034c073005d))) (q (q (w 0x327c017406d9942 0x1c667f802e80df 0xba039cda5005d 0x2e401740759322) (w 0x1f666e802e80f3 0xba042c08d05dd 0x2340b740878566 0x24607f802e811f)) (q (w 0xba049c583005d 0x266c017406b80d6 0x25e3ac802e812b 0xba04cc0c1005d) (w 0x234110409b99d6 0x3e007802e813b 0x1062017c08d0105 0xc643ef8c5d010e))))))) (q (q (q (q (q (q (w 0x238c0c881768107 0xea046c09300e2 0x25402c808d0106 0x1c201dc003021e) (w 0xc5c04340438086 0x179406483ee80b3 0x1a3c033871680e3 0x19dc3f5899900e2)) (q (w 0x10c00e80831152 0x16600180590076 0x1fa428082df167d 0x22a433b802d184e) (w 0xa400e80030106 0xa601d804300b2 0x26c6798d0b0655 0x10bc26d8c2705be))) (q (q (w 0x29f42f283ef0a02 0xc00e8029021e 0x19e43f589990292 0x29f4014810f051e) (w 0x1dc0158676805b 0x22c200802d003a 0x7403288a9005a 0x1fa445780c68057)) (q (w 0x3a1420087170cee 0x194454802d0052 0xee1478a928053 0xa601580291445) (w 0xa6014802d0081 0x7405085f50249 0x8a015c44b0802 0xae01584010896)))) (q (q (q (w 0xa4001805f008d 0x10e00e88da805b 0x26a023c01d1145 0x266434882df03de) (w 0x19e423987eb068e 0xee01d828f09aa 0xcc008800b0d4d 0x26644be868f01e2)) (q (w 0x1fa45f489b7130a 0xc5c33b80710fd6 0x740228073060a 0x65c0148a7d00ca) (w 0x226a005c0030042 0xd541e240118056 0x21404e8cc303be 0x159c00182b910da))) (q (q (w 0x2fc43a189b70052 0x26643a68be9130a 0x27944be88df0fd6 0x22a400886770fd2) (w 0x19402180470e16 0x2342005c00b032e 0x88c60884cd0c4e 0xae441d80850bf2)) (q (w 0x26dc01485670006 0x2fc43a187f10faa 0x26643a68be9130a 0x27944be88df0fd6) (w 0x2c00886770fd2 0x17d4454870b008e 0xb2005c065008e 0x33bc6024011821e))))) (q (q (q (q (w 0x14c41f401d8c86 0x2c00880408043 0x43c250803a8023 0x44021802900c6) (w 0x5400580430046 0x23c0a887da8017 0x139c2728599006a 0x7941eb80188023)) (q (w 0x19dc61389f30fd6 0x1a3c27080030572 0x19dc3f5899909c2 0x242011c8990033) (w 0x35f404240298c0e 0xb603080848057 0x3446f380a70fd1 0x1714329800b18f6))) (q (q (w 0xa2019ca7d0896 0x16c409f80b3015e 0x9a01ac0030016 0x194c01a803d09b6) (w 0x29f4001844b0b8a 0x3014088800c804f 0x296a006c631093a 0xd62258c050102)) (q (w 0x5dc03583b900d9 0xc2ed8cef0132 0x2bc014800b015e 0x2664013800d006a) (w 0x1eec33c87eb0fd2 0x2c53e80330036 0x360018631034e 0x3600680230049)))) (q (q (q (w 0x1fac4cc89b700b6 0x2fa400dc00b1bce 0x960068e55021a 0x39545f480970035) (w 0x226a00dc5b3001a 0x22a440f886d06de 0xb445040278016 0x29f427280299076)) (q (w 0x26dc4cc869101e2 0x1eec33c8a930fd6 0x2c00182b90036 0x9ca00dc00d1caa) (w 0x23c3b58005029e 0x161c0f18d7d146a 0x395406580d5196e 0x9400b400581e2))) (q (q (w 0x26dc3e08197000a 0x19dc3f589991c2e 0x3472a801b17d2 0x161c030802a802f) (w 0xc15c80cb000a 0x385c07889b70f82 0x2fa433b87eb1332 0x160068e550036)) (q (w 0x159c02b84f30051 0xc15c8017000a 0x266470b80f1136e 0x6c5f486770fd6) (w 0x385c067800d1caa 0x6c33b87eb1332 0x22433b4005801a 0x2794013400d800a)))))) (q (q (q (q (q (w 0x2c0248de70fd2 0x20da00bca7d0896 0x2c5af8053005e 0x19e43f489e5000e) (w 0x1e002800b16be 0xb84762804b0f71 0x30140e6819104ea 0x6e001844b0016)) (q (w 0x2140f182010bf9 0x27945f483610a6a 0x13944cc87d50e3e 0x1fac3f887e909ce) (w 0x213c41988d911fa 0x2d7c00386791526 0x29f400b800d0036 0xc15c85c50896))) (q (q (w 0x1e22f80050016 0x35040358ced00b9 0x1d40398129062e 0x3600580030062) (w 0xad447b85870021 0x1fa44db899912fa 0xfc6f38a930fd6 0x2c0cb844b001a)) (q (w 0x29f40038e55000a 0x13944db8028801b 0x2a4c29387eb09ce 0xc15c87bb0cf2) (w 0x1c72a80050016 0xb3a003c00d14fa 0xe41be8db70c3a 0x1cc68c80eb060a)))) (q (q (q (w 0x25f4001803100ea 0x21c2006c6770fd2 0x6446588c5005e 0x65c00280070802) (w 0x36006800b007e 0x1cc18b8d41009d 0xc005803100ea 0x61476240178316)) (q (w 0x9c00180e1006e 0x3400b87e913ca 0x1543f3400d8cee 0x1fac4cc89b71caa) (w 0x36002800d0cee 0x34c18b8e5901c1 0x1fa00bc00300e2 0xc00b8be905be))) (q (q (w 0x49c0378d02802f 0x34c2f2825101c2 0x6e002800300e2 0xb7c070833700b9) (w 0x5c057801b17d2 0x2c00380050006 0x844624017801a 0x6400dc01f1196)) (q (w 0x140058007002e 0x103405a4017801a 0x2c0c07d857f1b5a 0x1ec63581791d52) (w 0x2c07081910026 0x3c200800309aa 0x343f4897d0006 0x385c00287e705be))))) (q (q (q (w 0x19dc3f58999002e 0x6a007c00b000e 0x5c70b800f09c2 0x19dc3f58999001a) (w 0x160058005000e 0x161c05781970021 0x266426d88e700fa 0x1fac3f48a93136e)) (q (w 0x39540008de7007e 0x2c001805105ca 0x22003c00500ca 0x185440b8009863a) (w 0x743218c0501c6 0x3a4c008400d80ca 0x1fa43f58999136e 0xfc54980651bce))) (q (q (w 0x3472a80010016 0x3e0018005000e 0x1a416a80091809 0x1e402e8cf30152) (w 0xb7c0078197015e 0x194005803f0a4e 0x14003800d0002 0x8c03240018006)) (w 0x13400a8001000a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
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
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u51 := (R u115 Z2594 115)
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
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3876,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1120 7),(R u7 Z1976 7),(R u50 Z2771 50)⟩,⟨⟨Z490,Z4076,Z490,Z490⟩,(R Z1373 u123 123),(R (R Z2196 u41 41) u59 59),Z3098⟩,⟨⟨(R u70 Z676 70),Z4166,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1531 u96 96),Z2361,Z3430⟩,⟨(R (R Z924 u3 3) u51 51),Z1799,(R Z2485 u128 128),Z3710⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4020,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1170,Z2019,Z2809⟩,⟨⟨Z527,(R (R Z4097 u32 32) u96 96),Z527,Z527⟩,Z1405,Z2262,Z3211⟩,⟨(R u71 Z717 71),Z1579,Z2384,Z3517⟩,⟨Z980,Z1848,(R u115 Z2627 115),Z3754⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4038,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1235 57),(R Z2059 u72 72),Z2841⟩,⟨⟨Z579,Z4115,Z579,Z579⟩,Z1445,(R (R Z2299 u41 41) u61 61),Z3323⟩,⟨Z772,(R u65 Z1679 65),Z2410,Z3579⟩,⟨(R Z1027 u5 5),Z1895,Z2693,Z3803⟩⟩,⟨⟨⟨Z437,Z4058,Z437,Z437⟩,(R (R Z1320 u89 89) u122 122),Z2135,Z2888⟩,⟨⟨(R u6 Z638 6),Z4137,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1486,Z2335,Z3378⟩,⟨Z847,(R (R Z1743 u66 66) u114 114),Z2431,Z3645⟩,⟨(R u6 Z1073 6),(R u70 Z1941 70),(R (R Z2751 u113 113) u125 125),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1129 7),(R u71 Z1991 71),Z2783⟩,⟨⟨(R Z500 u3 3),Z4080,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1378,(R u105 Z2207 105),(R (R Z3102 u122 122) u123 123)⟩,⟨Z686,Z1549,Z2367,Z3441⟩,⟨(R u115 Z931 115),(R (R Z1823 u44 44) u52 52),(R u57 (R u50 Z2496 50) 57),Z3716⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4024,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1196,Z2028,Z2820⟩,⟨⟨(R Z553 u44 44),(R (R Z4101 u32 32) u96 96),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1415,Z2266,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z726 71),(R Z1584 u96 96),Z2388,Z3546⟩,⟨Z992,Z1852,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3759⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4044,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1275,(R Z2063 u72 72),Z2846⟩,⟨⟨Z599,Z4121,Z599,Z599⟩,(R Z1453 u61 61),(R u105 Z2309 105),Z3333⟩,⟨(R (R Z791 u72 72) u96 96),(R u50 Z1696 50),Z2414,Z3593⟩,⟨Z1041,(R u6 Z1909 6),Z2712,Z3823⟩⟩,⟨⟨⟨Z450,Z4062,Z450,Z450⟩,(R Z1344 u59 59),(R (R Z2142 u41 41) u58 58),Z2908⟩,⟨⟨(R u6 Z647 6),Z4143,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1491,Z2340,Z3385⟩,⟨(R u50 Z858 50),Z1751,Z2437,Z3656⟩,⟨(R u70 Z1089 70),(R u70 Z1949 70),Z2755,Z3858⟩⟩⟩,⟨⟨⟨⟨Z161,Z3884,Z161,Z161⟩,(R u71 Z1144 71),(R u71 Z1999 71),Z2794⟩,⟨⟨Z507,Z4086,Z507,Z507⟩,Z1385,Z2250,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u7 Z695 7),(R Z1555 u32 32),Z2372,Z3469⟩,⟨(R u115 Z939 115),Z1830,(R u50 Z2547 50),Z3722⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4030,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1220 57),Z2039,(R u115 Z2833 115)⟩,⟨⟨Z567,Z4105,Z567,Z567⟩,(R Z1422 u96 96),Z2270,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z732 71),(R u1 Z1650 1),Z2393,Z3566⟩,⟨Z1001,(R Z1874 u5 5),(R u115 Z2679 115),Z3763⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z4048,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R Z1292 u58 58),(R u121 (R u105 Z2100 105) 121),Z2856⟩,⟨⟨Z618,Z4127,Z618,Z618⟩,Z1462,(R u105 Z2320 105),Z3341⟩,⟨(R u1 Z800 1),Z1704,Z2419,Z3610⟩,⟨(R Z1053 u69 69),(R u6 Z1918 6),Z2723,Z3827⟩⟩,⟨⟨⟨Z463,Z4066,Z463,Z463⟩,(R Z1348 u59 59),(R u105 Z2152 105),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z653 6),Z4158,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1512,Z2345,Z3408⟩,⟨Z873,(R u115 Z1775 115),(R (R Z2460 u44 44) u64 64),Z3666⟩,⟨(R u70 Z1097 70),Z1958,Z2761,Z3862⟩⟩⟩,⟨⟨⟨⟨Z187,Z4016,Z187,Z187⟩,(R u71 Z1152 71),(R u71 Z2004 71),(R Z2804 u114 114)⟩,⟨⟨Z519,(R (R Z4091 u32 32) u96 96),Z519,Z519⟩,Z1395,Z2257,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z703 7),Z1573,Z2378,Z3500⟩,⟨(R Z973 u52 52),Z1837,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3737⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4034,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1229 57),Z2048,(R u115 Z2837 115)⟩,⟨⟨Z575,Z4111,Z575,Z575⟩,Z1428,Z2276,Z3318⟩,⟨(R (R Z760 u8 8) u32 32),(R Z1661 u41 41),Z2398,Z3572⟩,⟨Z1013,Z1884,(R u115 Z2683 115),Z3780⟩⟩,⟨⟨⟨Z427,Z4052,Z427,Z427⟩,Z1307,(R u121 (R u105 Z2107 105) 121),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4131,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1478 u125 125),Z2331,Z3372⟩,⟨(R u65 Z824 65),(R Z1715 u2 2),Z2425,Z3632⟩,⟨(R u6 Z1065 6),(R u6 Z1925 6),Z2730,Z3831⟩⟩,⟨⟨⟨Z474,Z4072,Z474,Z474⟩,Z1365,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z668 70),Z4162,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1517,Z2353,Z3422⟩,⟨(R (R Z896 u66 66) u114 114),(R u115 Z1784 115),Z2474,Z3691⟩,⟨(R u70 Z1103 70),(R u7 Z1968 7),(R u50 Z2766 50),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3877,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1124 7),(R u7 Z1977 7),Z2777⟩,⟨⟨Z493,(R (R Z4077 u32 32) u96 96),Z493,Z493⟩,(R (R Z1374 u89 89) u123 123),(R u105 Z2197 105),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u70 Z677 70),Z4167,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1533 u96 96),Z2363,Z3434⟩,⟨Z926,Z1800,(R Z2486 u128 128),Z3712⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4021,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1176,Z2022,Z2810⟩,⟨⟨Z528,(R (R Z4098 u32 32) u96 96),Z528,Z528⟩,Z1409,Z2263,Z3231⟩,⟨(R u71 Z720 71),(R Z1581 u96 96),Z2385,Z3519⟩,⟨Z982,Z1849,(R u115 Z2639 115),Z3756⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4039,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1269,(R Z2060 u72 72),(R u115 Z2843 115)⟩,⟨⟨Z580,Z4118,Z580,Z580⟩,Z1449,(R (R Z2301 u41 41) u61 61),Z3327⟩,⟨Z778,(R u105 (R u65 Z1681 65) 105),Z2411,Z3581⟩,⟨Z1035,(R Z1900 u69 69),(R Z2699 u114 114),Z3805⟩⟩,⟨⟨⟨Z440,Z4059,Z440,Z440⟩,(R Z1321 u122 122),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2889⟩,⟨⟨(R u6 Z641 6),Z4138,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1487,Z2336,Z3380⟩,⟨(R u50 Z849 50),(R (R Z1744 u66 66) u114 114),Z2433,Z3651⟩,⟨(R u6 Z1074 6),(R u70 Z1944 70),(R (R Z2752 u113 113) u125 125),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1130 7),(R u71 Z1993 71),Z2787⟩,⟨⟨Z501,Z4081,Z501,Z501⟩,Z1379,(R u105 Z2209 105),(R (R Z3103 u123 123) u128 128)⟩,⟨(R u7 Z688 7),Z1550,Z2368,Z3443⟩,⟨(R u115 Z933 115),(R (R Z1824 u44 44) u52 52),(R u57 (R u50 Z2497 50) 57),Z3718⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4027,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1202,(R Z2033 u8 8),Z2821⟩,⟨⟨Z555,Z4102,Z555,Z555⟩,Z1416,Z2267,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u71 Z727 71),(R Z1585 u96 96),Z2389,Z3550⟩,⟨Z993,Z1860,(R (R u115 Z2645 115) u123 123),Z3760⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z4045,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1277,(R u121 (R u105 Z2093 105) 121),Z2847⟩,⟨⟨(R Z601 u5 5),Z4122,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1454 u61 61),Z2311,Z3335⟩,⟨Z792,Z1698,Z2415,Z3596⟩,⟨Z1045,(R u6 Z1912 6),Z2713,Z3824⟩⟩,⟨⟨⟨Z457,Z4063,Z457,Z457⟩,(R Z1345 u59 59),(R (R Z2143 u44 44) u58 58),(R Z2909 u128 128)⟩,⟨⟨(R u6 Z648 6),Z4144,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1499,Z2341,Z3386⟩,⟨(R u50 Z860 50),(R (R Z1769 u3 3) u51 51),Z2450,Z3661⟩,⟨(R u70 Z1091 70),(R u70 Z1950 70),(R u50 Z2758 50),Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3885,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u71 Z1146 71),(R u71 Z2000 71),(R Z2800 u114 114)⟩,⟨⟨Z510,Z4088,Z510,Z510⟩,Z1389,Z2252,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u7 Z697 7),(R Z1558 u32 32),Z2374,Z3471⟩,⟨(R u115 Z942 115),Z1831,(R u50 Z2548 50),Z3724⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4031,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1223 57),Z2042,Z2834⟩,⟨⟨Z569,Z4108,Z569,Z569⟩,(R Z1423 u96 96),Z2271,(R (R Z3261 u125 125) u128 128)⟩,⟨Z735,(R u1 Z1653 1),Z2394,Z3568⟩,⟨Z1002,(R Z1875 u5 5),(R u115 Z2680 115),Z3775⟩⟩,⟨⟨⟨Z421,Z4049,Z421,Z421⟩,(R Z1293 u58 58),(R u121 (R u105 Z2102 105) 121),Z2859⟩,⟨⟨Z622,Z4128,Z622,Z622⟩,Z1468,(R Z2326 u125 125),Z3351⟩,⟨(R u1 Z808 1),(R u50 Z1705 50),Z2420,Z3613⟩,⟨(R Z1054 u69 69),(R u6 Z1920 6),(R Z2724 u61 61),Z3828⟩⟩,⟨⟨⟨Z466,Z4067,Z466,Z466⟩,Z1353,(R Z2169 u122 122),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z661 70),Z4159,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1513,Z2346,Z3412⟩,⟨Z876,Z1777,Z2466,Z3670⟩,⟨(R u70 Z1099 70),(R u7 Z1962 7),Z2762,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4017,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u71 Z1153 71),Z2005,(R Z2805 u114 114)⟩,⟨⟨(R Z522 u67 67),(R (R Z4092 u32 32) u96 96),(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1400 u32 32),Z2259,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z704 7),Z1575,Z2381,Z3501⟩,⟨(R Z974 u52 52),Z1841,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3739⟩⟩,⟨⟨⟨Z368,(R (R Z4035 u32 32) u96 96),Z368,Z368⟩,(R u57 Z1231 57),Z2049,(R u115 Z2838 115)⟩,⟨⟨Z576,Z4112,Z576,Z576⟩,Z1431,Z2278,Z3319⟩,⟨(R (R Z763 u8 8) u32 32),(R u65 Z1670 65),Z2399,Z3574⟩,⟨Z1019,Z1886,Z2690,Z3782⟩⟩,⟨⟨⟨Z431,Z4053,Z431,Z431⟩,(R (R Z1317 u89 89) u122 122),(R u121 (R u105 Z2109 105) 121),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z631 u69 69),Z4132,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1479 u89 89) u125 125),Z2332,Z3373⟩,⟨(R u65 Z830 65),Z1721,Z2427,Z3633⟩,⟨(R u6 Z1067 6),(R u70 Z1935 70),(R (R Z2747 u113 113) u125 125),Z3833⟩⟩,⟨⟨⟨Z478,Z4073,Z478,Z478⟩,(R (R Z1370 u89 89) u123 123),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4163,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1525,Z2357,Z3424⟩,⟨(R (R Z897 u66 66) u114 114),(R u115 Z1786 115),(R Z2482 u128 128),Z3696⟩,⟨Z1110,(R u7 Z1971 7),Z2767,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3878,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1126 7),(R u7 Z1978 7),Z2781⟩,⟨⟨(R Z495 u3 3),Z4078,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1375,(R u105 Z2198 105),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨(R u70 Z679 70),Z1534,Z2365,Z3437⟩,⟨(R u115 Z928 115),Z1812,(R Z2487 u128 128),Z3713⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4022,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R (R Z1184 u8 8) u32 32),Z2023,Z2814⟩,⟨⟨(R Z551 u44 44),(R (R Z4099 u32 32) u96 96),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1410,Z2264,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z721 71),(R Z1582 u96 96),Z2386,Z3524⟩,⟨Z985,Z1850,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3757⟩⟩,⟨⟨⟨(R Z391 u41 41),Z4040,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1271,(R Z2061 u72 72),(R u115 Z2844 115)⟩,⟨⟨Z590,Z4119,Z590,Z590⟩,(R Z1450 u61 61),(R (R Z2302 u41 41) u61 61),Z3328⟩,⟨(R (R Z786 u72 72) u96 96),(R u105 (R u65 Z1684 65) 105),Z2412,Z3589⟩,⟨Z1037,(R Z1901 u69 69),Z2700,Z3806⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4060,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1322,(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z2906 u128 128)⟩,⟨⟨(R u6 Z642 6),Z4139,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1488,Z2337,Z3382⟩,⟨(R u50 Z854 50),Z1746,Z2434,Z3653⟩,⟨(R u6 Z1077 6),(R u70 Z1946 70),Z2753,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1139 71),(R u71 Z1994 71),Z2788⟩,⟨⟨Z503,Z4082,Z503,Z503⟩,Z1383,(R u105 Z2211 105),Z3158⟩,⟨(R u7 Z691 7),Z1552,Z2369,Z3445⟩,⟨Z935,(R (R Z1825 u44 44) u52 52),(R u57 Z2505 57),Z3719⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4028,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1210 u72 72) u96 96),(R Z2034 u8 8),(R Z2829 u51 51)⟩,⟨⟨Z561,Z4103,Z561,Z561⟩,Z1417,Z2268,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z729 71),(R u1 Z1644 1),Z2390,Z3563⟩,⟨Z998,Z1866,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3761⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4046,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1286,(R u121 (R u105 Z2096 105) 121),(R u115 Z2849 115)⟩,⟨⟨(R Z602 u5 5),Z4123,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1456,(R u105 Z2313 105),Z3337⟩,⟨(R u1 Z795 1),(R u50 Z1699 50),Z2416,Z3602⟩,⟨Z1048,(R u6 Z1914 6),(R Z2721 u61 61),Z3825⟩⟩,⟨⟨⟨Z459,(R (R Z4064 u32 32) u96 96),Z459,Z459⟩,(R Z1346 u59 59),(R u105 Z2148 105),(R Z2910 u128 128)⟩,⟨⟨(R u6 Z650 6),Z4145,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1500,Z2342,Z3388⟩,⟨(R u50 Z863 50),(R (R Z1771 u3 3) u51 51),(R (R Z2456 u44 44) u64 64),Z3663⟩,⟨(R u70 Z1093 70),(R u70 Z1951 70),(R u50 Z2759 50),Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3886,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u71 Z1148 71),(R u71 Z2002 71),(R Z2801 u114 114)⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,Z1390,Z2254,(R (R Z3183 u58 58) u61 61)⟩,⟨(R u7 Z700 7),Z1571,Z2376,Z3472⟩,⟨(R Z945 u67 67),Z1833,(R u50 Z2551 50),Z3733⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4032,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1225 57),Z2043,Z2835⟩,⟨⟨Z570,Z4109,Z570,Z570⟩,(R Z1426 u96 96),Z2272,(R (R Z3263 u123 123) u125 125)⟩,⟨Z746,(R u1 Z1656 1),Z2395,Z3569⟩,⟨Z1003,Z1880,(R u115 Z2681 115),Z3776⟩⟩,⟨⟨⟨Z424,(R (R Z4050 u32 32) u96 96),Z424,Z424⟩,(R Z1294 u58 58),(R u121 (R u105 Z2104 105) 121),Z2862⟩,⟨⟨Z625,Z4129,Z625,Z625⟩,(R (R Z1476 u89 89) u125 125),Z2329,Z3352⟩,⟨(R u1 Z811 1),(R u50 Z1707 50),Z2422,Z3620⟩,⟨Z1057,(R u6 Z1923 6),(R Z2725 u61 61),Z3829⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4068,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1354,Z2170,Z3052⟩,⟨⟨(R u70 Z664 70),Z4160,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1514,Z2348,Z3413⟩,⟨Z882,(R u115 Z1778 115),Z2468,Z3689⟩,⟨(R u70 Z1100 70),(R u7 Z1965 7),(R u50 Z2764 50),Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4018,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1155 71),Z2011,Z2806⟩,⟨⟨(R Z524 u67 67),(R (R Z4093 u32 32) u96 96),(R Z524 u67 67),(R Z524 u67 67)⟩,Z1403,Z2260,(R (R Z3208 u125 125) u128 128)⟩,⟨(R u7 Z706 7),Z1576,Z2382,Z3510⟩,⟨(R Z975 u52 52),Z1846,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3743⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4036,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1232 57),Z2051,(R u115 Z2839 115)⟩,⟨⟨Z577,Z4113,Z577,Z577⟩,Z1439,Z2280,Z3320⟩,⟨Z766,(R u65 Z1673 65),Z2401,Z3575⟩,⟨Z1022,Z1890,Z2691,Z3783⟩⟩,⟨⟨⟨Z433,Z4054,Z433,Z433⟩,(R (R Z1318 u89 89) u122 122),(R u105 Z2112 105),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z633,Z4135,Z633,Z633⟩,(R (R Z1480 u89 89) u125 125),Z2333,Z3375⟩,⟨(R (R Z840 u89 89) u113 113),Z1730,Z2429,Z3635⟩,⟨(R u6 Z1069 6),(R u70 Z1938 70),(R (R Z2748 u113 113) u125 125),Z3835⟩⟩,⟨⟨⟨Z481,Z4074,Z481,Z481⟩,(R (R Z1371 u89 89) u123 123),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u70 Z673 70),Z4164,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1526,Z2358,Z3425⟩,⟨Z898,(R u115 Z1789 115),Z2483,Z3707⟩,⟨(R u7 Z1116 7),(R u7 Z1973 7),Z2768,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3879,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1127 7),(R u71 Z1988 71),Z2782⟩,⟨⟨(R Z496 u3 3),Z4079,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1377,Z2201,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨Z682,Z1547,Z2366,Z3439⟩,⟨Z929,(R (R Z1820 u44 44) u52 52),(R u57 (R u50 Z2493 50) 57),Z3715⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4023,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1189 u8 8) u32 32),Z2025,Z2815⟩,⟨⟨(R Z552 u44 44),(R (R Z4100 u32 32) u96 96),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1411,Z2265,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z723 71),(R Z1583 u96 96),Z2387,Z3545⟩,⟨Z991,Z1851,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3758⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4043,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1274,(R Z2062 u72 72),(R u115 Z2845 115)⟩,⟨⟨Z596,Z4120,Z596,Z596⟩,(R Z1451 u61 61),(R u105 Z2307 105),Z3331⟩,⟨(R (R Z789 u72 72) u96 96),Z1693,Z2413,Z3591⟩,⟨Z1039,Z1905,Z2707,Z3817⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4061,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1334,(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z2907 u128 128)⟩,⟨⟨(R u6 Z644 6),Z4142,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1490,Z2339,Z3384⟩,⟨Z856,Z1748,Z2435,Z3654⟩,⟨(R u70 Z1086 70),(R u70 Z1947 70),(R u50 Z2754 50),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3883,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1142 71),(R u71 Z1997 71),Z2793⟩,⟨⟨Z506,Z4085,Z506,Z506⟩,Z1384,(R Z2221 u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u7 Z694 7),Z1553,Z2371,Z3446⟩,⟨(R u115 Z937 115),Z1828,(R u57 Z2506 57),Z3721⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4029,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1213 u72 72) u96 96),(R Z2035 u8 8),(R Z2832 u51 51)⟩,⟨⟨Z565,Z4104,Z565,Z565⟩,Z1421,Z2269,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z730 71),(R u1 Z1647 1),Z2392,Z3564⟩,⟨Z1000,Z1869,(R u115 Z2678 115),Z3762⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z4047,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R Z1291 u58 58),(R u121 (R u105 Z2098 105) 121),(R u115 Z2850 115)⟩,⟨⟨Z616,Z4124,Z616,Z616⟩,Z1457,(R u105 Z2315 105),Z3339⟩,⟨(R u1 Z798 1),(R u50 Z1701 50),Z2418,Z3609⟩,⟨(R Z1051 u69 69),(R u6 Z1915 6),(R Z2722 u61 61),Z3826⟩⟩,⟨⟨⟨Z460,Z4065,Z460,Z460⟩,(R Z1347 u59 59),(R u105 Z2150 105),(R Z2911 u128 128)⟩,⟨⟨(R u6 Z651 6),Z4146,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1502 u32 32),Z2343,Z3390⟩,⟨(R Z866 u2 2),(R (R Z1772 u3 3) u51 51),(R (R Z2458 u44 44) u64 64),Z3665⟩,⟨(R u70 Z1095 70),Z1952,(R u50 Z2760 50),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4015,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u71 Z1150 71),(R u71 Z2003 71),(R Z2802 u114 114)⟩,⟨⟨Z516,(R (R Z4090 u32 32) u96 96),Z516,Z516⟩,Z1391,Z2255,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u7 Z701 7),Z1572,Z2377,Z3491⟩,⟨Z951,Z1834,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3735⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4033,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1226 57),Z2045,Z2836⟩,⟨⟨Z574,Z4110,Z574,Z574⟩,(R Z1427 u96 96),Z2273,Z3317⟩,⟨Z752,(R u1 Z1659 1),Z2396,Z3570⟩,⟨Z1004,Z1883,(R u115 Z2682 115),Z3778⟩⟩,⟨⟨⟨Z425,Z4051,Z425,Z425⟩,Z1306,(R u121 (R u105 Z2106 105) 121),Z2863⟩,⟨⟨(R Z627 u69 69),Z4130,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1477 u89 89) u125 125),Z2330,Z3353⟩,⟨(R u65 Z821 65),(R u50 Z1710 50),Z2424,Z3623⟩,⟨(R u6 Z1063 6),(R u6 Z1924 6),Z2729,Z3830⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4069,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1356,Z2188,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4161,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1516,Z2351,Z3417⟩,⟨(R (R Z894 u66 66) u114 114),(R u115 Z1780 115),Z2472,Z3690⟩,⟨(R u70 Z1102 70),(R u7 Z1967 7),(R u50 Z2765 50),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4019 u32 32) u96 96),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1156 71),Z2016,Z2808⟩,⟨⟨(R Z526 u67 67),(R (R Z4094 u32 32) u96 96),(R Z526 u67 67),(R Z526 u67 67)⟩,Z1404,Z2261,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z714 71),Z1578,Z2383,Z3512⟩,⟨(R Z977 u52 52),Z1847,(R u115 Z2626 115),Z3746⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4037,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1234 57),Z2054,Z2840⟩,⟨⟨Z578,Z4114,Z578,Z578⟩,Z1440,(R (R Z2297 u41 41) u61 61),Z3321⟩,⟨Z769,(R u105 (R u65 Z1675 65) 105),Z2404,Z3578⟩,⟨(R Z1025 u5 5),Z1892,Z2692,Z3801⟩⟩,⟨⟨⟨Z434,Z4055,Z434,Z434⟩,(R (R Z1319 u89 89) u122 122),Z2117,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4136,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1481,Z2334,Z3376⟩,⟨Z845,(R (R Z1742 u66 66) u114 114),Z2430,Z3642⟩,⟨(R u6 Z1071 6),(R u70 Z1940 70),(R Z2750 u125 125),Z3837⟩⟩,⟨⟨⟨Z484,Z4075,Z484,Z484⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2195 u44 44) u59 59),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4165,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1528 u96 96),Z2359,Z3427⟩,⟨(R (R Z921 u3 3) u51 51),(R Z1794 u67 67),(R Z2484 u128 128),Z3708⟩,⟨(R u7 Z1118 7),(R u7 Z1974 7),(R u50 Z2770 50),Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
