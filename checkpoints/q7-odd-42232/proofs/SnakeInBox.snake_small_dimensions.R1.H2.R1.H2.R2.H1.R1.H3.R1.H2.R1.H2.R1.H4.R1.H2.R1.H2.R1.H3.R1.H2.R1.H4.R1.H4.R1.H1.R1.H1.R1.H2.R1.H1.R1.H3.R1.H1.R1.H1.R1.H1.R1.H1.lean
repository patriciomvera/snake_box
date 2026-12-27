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
private def s2266840 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 8707709976289488486564) (lf 1035945575462789314) (lf 8389500973)) (node (node (lf 118208171532435) (lf 131953610063926) (lf 118208171532435) (lf 118208171532435)) (lf 11437233557518980268054) (lf 7449862223) (lf 9445818464107210014928)) (node (node (lf 2080595991) (lf 128658296356966) (lf 2080595991) (lf 2080595991)) (lf 4094124077) (lf 8120885321) (lf 1157563659344281792)) (node (lf 127005875298467) (lf 35738356260913) (lf 1144036915530023070) (lf 3424565))) (node (node (node (lf 1417373) (lf 3391869) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 128106595131529) (lf 69826572574827)) (node (node (lf 88520954912905) (lf 109964048269376) (lf 88520954912905) (lf 88520954912905)) (lf 35737953558569) (lf 132505178595533) (lf 140754200363192)) (node (lf 8191210140627843104918) (lf 139101174472877) (lf 122610379350219) (lf 3211529)) (node (lf 128105521160357) (lf 7121298999747529801888) (lf 196819964190758) (lf 3375425))) (node (node (node (lf 5570256915) (lf 116558433779736) (lf 5570256915) (lf 5570256915)) (lf 132503030849709) (lf 129207314784459) (lf 132507192090831)) (node (node (lf 120407060603027) (lf 128656283091016) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719529) (lf 1744981) (lf 1153060608667254972)) (node (lf 1351843) (lf 69823350956063) (lf 68725718556701) (lf 3178773)) (node (lf 96218878664867) (lf 1663171) (lf 136905372803273) (lf 3342675))) (node (node (node (lf 117108525703317) (lf 1376296) (lf 117108525703317) (lf 117108525703317)) (lf 417811) (lf 14832738507) (lf 9372026984762097385646)) (node (node (lf 6241361941) (lf 131955757547606) (lf 6241361941) (lf 6241361941)) (lf 34638710399019) (lf 120960574849172) (lf 1153061708313116862)) (node (lf 30239321546787) (lf 140200686117039) (lf 52232909938719) (lf 3375401)) (node (lf 3288703013) (lf 56629748359235) (lf 15906726059) (lf 3424615)))) (node (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (lf 7449485359) (lf 4899528773) (lf 132507057873069)) (node (node (lf 963857191877664914) (lf 105565599039546) (lf 963857191877664914) (lf 963857191877664914)) (lf 101717107859607) (lf 16040730831) (lf 9445818464106941382832)) (node (node (lf 6375596055) (lf 139653412798566) (lf 6375596055) (lf 6375596055)) (lf 4362575917) (lf 5704851481) (lf 3219847)) (node (lf 1035927981128999074) (lf 11806208974138999439392) (lf 1892515) (lf 3408183))) (node (node (node (lf 385055) (lf 3539325) (lf 385055) (lf 385055)) (lf 16040452263) (lf 1044945627757707400) (lf 62129856897071)) (node (node (lf 828750302635278484) (lf 1572928) (lf 828750302635278484) (lf 828750302635278484)) (lf 66524279136297) (lf 131955422773452) (lf 208915598770236)) (node (lf 106113677893785) (lf 1135012671898730652) (lf 122060556427466) (lf 3195149)) (node (lf 8560118009301034123428) (lf 9445602264933327044768) (lf 15638257831) (lf 3547567))) (node (node (node (lf 10403111059) (lf 126454038577176) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 981897982156300482) (lf 132507192058031)) (node (node (lf 120409073901723) (lf 117661971955796) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297257) (lf 46734814781461) (lf 210015244632158)) (node (lf 1351717) (lf 69823216705567) (lf 121510733455517) (lf 3162395)) (node (lf 129204227498147) (lf 5167980613) (lf 1117024664621465800) (lf 3440987))) (node (node (node (lf 1237015) (lf 136350717116456) (lf 1237015) (lf 1237015)) (lf 3825623077) (lf 15906513101) (lf 13577312605488510795824)) (node (node (lf 12684861595) (lf 1785946) (lf 12684861595) (lf 12684861595)) (lf 105016045559979) (lf 6376054807) (lf 141304359002305)) (node (lf 56628003266595) (lf 140200551866551) (lf 69825364418591) (lf 3522857)) (node (lf 7315234853) (lf 56630687948871) (lf 1071986469458493610) (lf 3391851)))) (node (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 114912455614661) (lf 139104396091565)) (node (node (lf 18143619768341) (lf 119859250413626) (lf 18143619768341) (lf 18143619768341)) (lf 101167352037526) (lf 14966972615) (lf 2039929)) (node (node (lf 12819112095) (lf 139653681234026) (lf 12819112095) (lf 12819112095)) (lf 8389107757) (lf 52233044189259) (lf 3326211)) (node (lf 10920724719606218145828) (lf 106115691389105) (lf 7315431461) (lf 3359035))) (node (node (node (lf 1695919) (lf 3441023) (lf 1695919) (lf 1695919)) (lf 62126769446959) (lf 58829979623499) (lf 61030076833871)) (node (node (lf 1269787) (lf 136352327729216) (lf 1269787) (lf 1269787)) (lf 8120705081) (lf 5704933443) (lf 1711436585126035516)) (node (lf 105563922071704) (lf 35738356244535) (lf 122060489179290) (lf 3326221)) (node (lf 8560118009301034107016) (lf 5033730115) (lf 131407143297191) (lf 3211591))) (node (node (node (lf 5704425491) (lf 139648178307096) (lf 5704425491) (lf 5704425491)) (lf 864788446912544936) (lf 5167996997) (lf 140203773485263)) (node (node (lf 981886983818403986) (lf 128657088397396) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184537) (lf 51132995510293) (lf 1720444884026638398)) (node (lf 3020234789) (lf 96114251527134608856825886) (lf 139103053717661) (lf 3178785)) (node (lf 129205167022243) (lf 117111478853827) (lf 1117024664621220008) (lf 3342687))) (node (node (node (lf 47832447049751) (lf 105565330604086) (lf 47832447049751) (lf 47832447049751)) (lf 1387141674337452068) (lf 8707854109071898132676) (lf 141303419363561)) (node (node (lf 14832378013) (lf 138553095848026) (lf 14832378013) (lf 14832378013)) (lf 104466222637226) (lf 14899929286) (lf 141304224751857)) (node (lf 10847144907794660253730) (lf 140200551833759) (lf 122610245099679) (lf 3309867)) (node (lf 12684992683) (lf 118211393167559) (lf 62129722712109) (lf 3309933)))) (node (node (node (node (lf 13423018121) (lf 3539321) (lf 13423018121) (lf 13423018121)) (lf 11879702699) (lf 114912455614601) (lf 1135037413930401964)) (node (node (lf 88520954929301) (lf 131953878499386) (lf 88520954929301) (lf 88520954929301)) (lf 4362543159) (lf 1712209) (lf 140754200363192)) (node (node (lf 14966579355) (lf 138555109113976) (lf 14966579355) (lf 14966579355)) (lf 106115557187741) (lf 52232909905947) (lf 3482023)) (node (lf 92919941079177) (lf 141300197744801) (lf 195720318058532) (lf 3178813))) (node (node (node (lf 5570207763) (lf 100065759117336) (lf 5570207763) (lf 5570207763)) (lf 11216124826914795126824) (lf 12175328513094859710530) (lf 69826438291535)) (node (node (lf 10404224882845128286226) (lf 117661166649416) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35737953443865) (lf 5839151123) (lf 139104127525053)) (node (lf 3422871587) (lf 35738356211759) (lf 51133398294557) (lf 3260687)) (node (lf 58827831861283) (lf 13624713411) (lf 132506789404841) (lf 3195211))) (node (node (node (lf 10182981046451145187346) (lf 109962437656616) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1080969475564863656) (lf 7315497029) (lf 9372026984762366017742)) (node (node (lf 6241361947) (lf 119861129461846) (lf 6241361947) (lf 6241361947)) (lf 1116998273120780440) (lf 120960574849172) (lf 140203773386943)) (node (lf 95119098552483) (lf 140200686117051) (lf 1135028616763637916) (lf 3522851)) (node (lf 1417261) (lf 116561655931074) (lf 1630362445917274154) (lf 3457381))) (node (node (node (lf 118207768879251) (lf 119858981978166) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674337337364) (lf 5302214727) (lf 141303419347153)) (node (node (lf 2214846491) (lf 1966192) (lf 2214846491) (lf 2214846491)) (lf 104466155389082) (lf 122060220711062) (lf 1157564759124410608)) (node (lf 100617059377319) (lf 9371810785588751483038) (lf 140202699579551) (lf 3260721)) (node (lf 15906250925) (lf 127008023044291) (lf 8389533805) (lf 3375473))))) (node (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (lf 3288719403) (lf 1035945575865442498) (lf 110016824881924623630434348)) (node (node (lf 118209782145171) (lf 136351656640566) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579666835849238) (lf 14027448523) (lf 9445818464107210014896)) (node (node (lf 4228112411) (lf 131956831289446) (lf 4228112411) (lf 4228112411)) (lf 4094124061) (lf 5839069209) (lf 3162371)) (node (lf 127005875364007) (lf 11806208975238779568176) (lf 1144036915261587614) (lf 3473717))) (node (node (node (lf 1679517) (lf 3416479) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 1044949476249747652) (lf 62129856929839)) (node (node (lf 101715631349909) (lf 116561118134336) (lf 101715631349909) (lf 101715631349909)) (lf 35737953558553) (lf 132505178595529) (lf 2072701)) (node (lf 35736342749209) (lf 139101174472861) (lf 122610379350171) (lf 3227913)) (node (lf 101716705222793) (lf 9445602264933595545776) (lf 196819494158374) (lf 3408193))) (node (node (node (lf 82814444134824463330082835) (lf 117657945423896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783081) (lf 120410416439491) (lf 132507192090799)) (node (node (lf 120409073885339) (lf 131954818023496) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719513) (lf 5704933445) (lf 139104060407996)) (node (lf 11476983971) (lf 34638576148511) (lf 12839352759550854397980) (lf 3227925)) (node (lf 102816082665643) (lf 1613893) (lf 136905372803241) (lf 3424597))) (node (node (node (lf 85772108734610) (lf 126455112319016) (lf 85772108734610) (lf 85772108734610)) (lf 3959873587) (lf 15906480331) (lf 1974385)) (node (node (lf 6241624093) (lf 136353804124246) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051498) (lf 1761367) (lf 140203706269886)) (node (lf 56627600613411) (lf 140200686117023) (lf 69825364451407) (lf 3408169)) (node (lf 4094042157) (lf 56630151028807) (lf 16040943819) (lf 3457383)))) (node (node (node (node (lf 1597603) (lf 3539315) (lf 1597603) (lf 1597603)) (lf 3154468903) (lf 40136939708425) (lf 139104127639757)) (node (node (lf 963870386419859607) (lf 109963645616186) (lf 963870386419859607) (lf 963870386419859607)) (lf 105015642742935) (lf 13893198023) (lf 9445818463007429755056)) (node (node (lf 6375858207) (lf 131957099724906) (lf 6375858207) (lf 6375858207)) (lf 4362575901) (lf 8120868889) (lf 3227907)) (node (lf 1035927981531652258) (lf 106115691421881) (lf 1925315) (lf 3424567))) (node (node (node (lf 148439304618014) (lf 3359103) (lf 148439304618014) (lf 148439304618014)) (lf 16040583343) (lf 1044949476249747592) (lf 69826572574799)) (node (node (lf 828746454143238280) (lf 126456722931776) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524279136281) (lf 131955422757064) (lf 208915598639164)) (node (lf 88521290514584) (lf 1135011022429847708) (lf 122060556427418) (lf 3244301)) (node (lf 8560081976655523119240) (lf 9445602263833815416992) (lf 131407277777095) (lf 3178821))) (node (node (node (lf 84672462880915) (lf 128653061865496) (lf 84672462880915) (lf 84672462880915)) (lf 132503030833321) (lf 1053955576194228418) (lf 140203907735759)) (node (node (lf 120409073868947) (lf 119860995244116) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297241) (lf 6241820741) (lf 210015244632126)) (node (lf 2751766563) (lf 69823216672815) (lf 139103053766861) (lf 3195163)) (node (lf 129205167038635) (lf 5704851525) (lf 1117024664621465768) (lf 3277149))) (node (node (node (lf 30238650343447) (lf 138549740404776) (lf 30238650343447) (lf 30238650343447)) (lf 4094058533) (lf 14832738501) (lf 13577312605488510795824)) (node (node (lf 14832345243) (lf 126458467762266) (lf 14832345243) (lf 14832345243)) (lf 105016045559963) (lf 52232641470535) (lf 141304358969585)) (node (lf 56628540137507) (lf 140200551866543) (lf 12913148743045081579550) (lf 3162411)) (node (lf 7315365933) (lf 12027664488512367419458) (lf 1941613) (lf 3441003)))) (node (node (node (node (lf 145140366901257) (lf 3424633) (lf 145140366901257) (lf 145140366901257)) (lf 7449468967) (lf 128106595147973) (lf 1135039063399416012)) (node (node (lf 13745439023113) (lf 1523770) (lf 13745439023113) (lf 13745439023113)) (lf 855785096552431766) (lf 16040714439) (lf 25233924152)) (node (node (lf 14966595743) (lf 136355548954736) (lf 14966595743) (lf 14966595743)) (lf 8389107741) (lf 52233044189211) (lf 3350935)) (node (lf 10920724715757726105608) (lf 141300197744825) (lf 23891640388) (lf 3391803))) (node (node (node (lf 13825851550) (lf 3473791) (lf 13825851550) (lf 13825851550)) (lf 62126769446957) (lf 58829979639883) (lf 61030076833839)) (node (node (lf 50031738724379) (lf 138551351017536) (lf 50031738724379) (lf 50031738724379)) (lf 3825541145) (lf 5704933395) (lf 141304224653533)) (node (lf 2617548835) (lf 35738356244527) (lf 1810525) (lf 3162383)) (node (lf 1400875) (lf 5570601027) (lf 1071984270166769830) (lf 3227975))) (node (node (node (lf 1946361877) (lf 100066832859176) (lf 1946361877) (lf 1946361877)) (lf 1080961229026328744) (lf 5436448837) (lf 140203773485231)) (node (node (lf 1286173) (lf 131955623329876) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 12544200348022960848916) (lf 141304358887647)) (node (lf 3020234789) (lf 106115691405495) (lf 1135028616763703500) (lf 3277089)) (node (lf 837765199746654370) (lf 117111747289283) (lf 1925227) (lf 3375461))) (node (node (node (lf 10256777031044749778962) (lf 109963377180726) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1387141674337452052) (lf 5436465223) (lf 141303419363537)) (node (node (lf 12684861589) (lf 139652607492186) (lf 12684861589) (lf 12684861589)) (lf 104466222637210) (lf 14899929238) (lf 141304224751809)) (node (lf 96218610196643) (lf 7084410014100092207262) (lf 140202699612367) (lf 3440943)) (node (lf 15906218155) (lf 127007486189767) (lf 8389501035) (lf 3342701)))) (node (node (node (node (lf 13423149193) (lf 3187075) (lf 13423149193) (lf 13423149193)) (lf 11879702695) (lf 128106595147913) (lf 1135039063399170220)) (node (node (lf 84122774184073) (lf 136351925076026) (lf 84122774184073) (lf 84122774184073)) (lf 3825655849) (lf 62127843418185) (lf 17181909176)) (node (node (lf 12819095703) (lf 139654620758136) (lf 12819095703) (lf 12819095703)) (lf 139101174472891) (lf 12765570287955625001034) (lf 3547567)) (node (lf 101716168335497) (lf 106115557171361) (lf 195720318058532) (lf 3309885))) (node (node (node (lf 1812127763) (lf 102264782405656) (lf 1812127763) (lf 1812127763)) (lf 11216124835161333678124) (lf 120410416455883) (lf 69826438291503)) (node (node (lf 10404368998033204142098) (lf 119860189937736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524816023593) (lf 6107586627) (lf 140754468831452)) (node (lf 10699336765825203077155) (lf 35738356211743) (lf 68725718605901) (lf 3293455)) (node (lf 10994520702001000833058) (lf 1614019) (lf 136904835915977) (lf 3244363))) (node (node (node (lf 86321931657363) (lf 116559507521576) (lf 86321931657363) (lf 86321931657363)) (lf 450611) (lf 7315628109) (lf 9372026984762366017710)) (node (node (lf 4093911069) (lf 1753174) (lf 4093911069) (lf 4093911069)) (lf 1116994424628641944) (lf 14765695124) (lf 140754603065566)) (node (lf 11275640994) (lf 106115691372719) (lf 1135028616360984732) (lf 3211559)) (node (lf 3288703019) (lf 116561924366530) (lf 1630363545428901930) (lf 3539301))) (node (node (node (lf 100615985504407) (lf 1490998) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 7449731147) (lf 141303419347121)) (node (node (lf 2214846487) (lf 2031736) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 5839167561) (lf 1157564759124410560)) (node (lf 127005338443943) (lf 9371810785588483047582) (lf 1144036915530088654) (lf 3309873)) (node (lf 12684992677) (lf 127008023109831) (lf 7584194637) (lf 3408241))))) (node (node (node (node (node (lf 141841429446674) (lf 3391859) (lf 141841429446674) (lf 141841429446674)) (lf 3288719399) (lf 1646665) (lf 139104396091627)) (node (node (lf 118209782210711) (lf 138550679928886) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091751) (lf 14027448519) (lf 8892402629997261095088)) (node (node (lf 6375596059) (lf 136354877866086) (lf 6375596059) (lf 6375596059)) (lf 8389107771) (lf 8120885273) (lf 3187075)) (node (lf 819750800968704162) (lf 11806208975238779568160) (lf 1925351) (lf 3522869))) (node (node (node (lf 1679533) (lf 3441021) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 936859236700815496) (lf 69826572574823)) (node (node (lf 101715094446217) (lf 117660629778496) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023607) (lf 132505178579145) (lf 68726792364093)) (node (lf 1297054836638056472) (lf 864795044787617948) (lf 121510733373595) (lf 3260681)) (node (lf 128104984289417) (lf 9445602264933595545760) (lf 16040927463) (lf 3440961))) (node (node (node (lf 10134659219) (lf 119856968712216) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 129207314800843) (lf 140203907735783)) (node (node (lf 102815008776339) (lf 138551887888456) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184567) (lf 5704933397) (lf 2089087)) (node (lf 1368227) (lf 69823216705591) (lf 121510733455565) (lf 3277077)) (node (lf 129204361732267) (lf 4899512387) (lf 132506789159081) (lf 3359067))) (node (node (node (lf 116558702747794) (lf 128654135607336) (lf 116558702747794) (lf 116558702747794)) (lf 3691405331) (lf 14027432133) (lf 1657386792662171728)) (node (node (lf 10805813403) (lf 138552827412566) (lf 10805813403) (lf 10805813403)) (lf 11584834534455804051482) (lf 5839151175) (lf 141304359002361)) (node (lf 56628003282983) (lf 105015911309487) (lf 69825364451359) (lf 3424553)) (node (lf 7315267629) (lf 56630687899719) (lf 16040943787) (lf 3539303)))) (node (node (node (node (lf 13020446866) (lf 3252619) (lf 13020446866) (lf 13020446866)) (lf 4228243499) (lf 5436416071) (lf 139104127639725)) (node (node (lf 963870386419851410) (lf 116560715481146) (lf 963870386419851410) (lf 963870386419851410)) (lf 104465954168998) (lf 14966972619) (lf 679987)) (node (node (lf 10805829787) (lf 136355146301546) (lf 10805829787) (lf 10805829787)) (lf 8389140541) (lf 8120770585) (lf 3260675)) (node (lf 1384489) (lf 106115691421873) (lf 1925283) (lf 3473719))) (node (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (lf 8781505959783715651750) (lf 1044949476249731208) (lf 69826572574767)) (node (node (lf 828750302635278472) (lf 128655746220096) (lf 828750302635278472) (lf 828750302635278472)) (lf 4362543145) (lf 5839167571) (lf 1711436585126035516)) (node (lf 105563922088092) (lf 1135012671898615964) (lf 999920078253801626) (lf 3260685)) (node (lf 8560118005452542083208) (lf 1597507) (lf 128108608413863) (lf 3195205))) (node (node (node (lf 1220629) (lf 131951596797976) (lf 1220629) (lf 1220629)) (lf 132504104607917) (lf 1679437) (lf 140203907735727)) (node (node (lf 837756402579759250) (lf 1736788) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288604825) (lf 6241820693) (lf 210015244501054)) (node (lf 2751766563) (lf 69823216672799) (lf 139103053766813) (lf 3244315)) (node (lf 102816082649251) (lf 5704884293) (lf 1080992019110232232) (lf 3277151))) (node (node (node (lf 47832447000599) (lf 139649252048936) (lf 47832447000599) (lf 47832447000599)) (lf 3422855189) (lf 15906480325) (lf 1657386792661942320)) (node (node (lf 10805813397) (lf 128657491050586) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 47834326425623) (lf 141304358969537)) (node (lf 56628540203047) (lf 140200551866527) (lf 122610245099727) (lf 3195179)) (node (lf 11879686315) (lf 118210990497987) (lf 7584194667) (lf 3457387)))) (node (node (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 110514274869385) (lf 1135039063399415980)) (node (node (lf 1677910037) (lf 126456320278586) (lf 1677910037) (lf 1677910037)) (lf 104465886920854) (lf 16040845519) (lf 141303956185273)) (node (node (lf 10671579287) (lf 138554572243056) (lf 10671579287) (lf 10671579287)) (lf 95509714830349899919622172) (lf 51133398278171) (lf 3416479)) (node (lf 10920724719606218129416) (lf 106115691323553) (lf 23891640356) (lf 3440955))) (node (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 58829979607107) (lf 69826438324303)) (node (node (lf 50031738740763) (lf 139650862661696) (lf 50031738740763) (lf 50031738740763)) (lf 8120639529) (lf 6107619411) (lf 141304224653501)) (node (lf 2885984291) (lf 35738356244511) (lf 51133398294605) (lf 3211535)) (node (lf 58827831877675) (lf 5570617411) (lf 136905372803303) (lf 3342663))) (node (node (node (lf 5704458261) (lf 102265856147496) (lf 5704458261) (lf 5704458261)) (lf 1080969475564880044) (lf 6241787981) (lf 140203773452495)) (node (node (lf 2214830107) (lf 138552693194836) (lf 2214830107) (lf 2214830107)) (lf 864792845495894168) (lf 121510330671253) (lf 141304358887615)) (node (lf 335909) (lf 106115691405487) (lf 995415378645057692) (lf 3359011)) (node (lf 1053937981860438178) (lf 117111747322053) (lf 1630363545496281162) (lf 3391845))) (node (node (node (lf 87421443301523) (lf 116560447045686) (lf 87421443301523) (lf 87421443301523)) (lf 1387139474911428628) (lf 6376005711) (lf 141303419347177)) (node (node (lf 14832345237) (lf 1884262) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 14430027926) (lf 141304224686273)) (node (lf 100616656707747) (lf 9371810785588751548590) (lf 140202699612319) (lf 3211569)) (node (lf 11879686309) (lf 127008023060679) (lf 7315742797) (lf 3285391)))) (node (node (node (node (lf 368669) (lf 3219847) (lf 368669) (lf 368669)) (lf 12819243183) (lf 128107132035269) (lf 1957999)) (node (node (lf 101715094462613) (lf 138550948364346) (lf 101715094462613) (lf 101715094462613)) (lf 3825655833) (lf 1513254010252525640) (lf 16712007864)) (node (node (lf 14966579351) (lf 139654889193596) (lf 14966579351) (lf 14966579351)) (lf 139100906021037) (lf 12765570287955625000986) (lf 3383707)) (node (lf 128104447402121) (lf 141300197728441) (lf 1892455) (lf 3277119))) (node (node (node (lf 5570224147) (lf 105563317338136) (lf 5570224147) (lf 5570224147)) (lf 97318524526761) (lf 129206509478091) (lf 110621361578709332567638062)) (node (node (lf 120407194837147) (lf 1638472) (lf 120407194837147) (lf 120407194837147)) (lf 66524816023577) (lf 6107586579) (lf 140754468831420)) (node (lf 11208532131) (lf 69823350956087) (lf 68725718605853) (lf 3326223)) (node (lf 10994736874783114616866) (lf 13624729795) (lf 136904835915945) (lf 3178833))) (node (node (node (lf 117108257235091) (lf 117659019165736) (lf 117108257235091) (lf 117108257235091)) (lf 483379) (lf 14027432139) (lf 8855513644349823500462)) (node (node (lf 6241394717) (lf 126458199326806) (lf 6241394717) (lf 6241394717)) (lf 1116998273120665752) (lf 14295793812) (lf 140754603065534)) (node (lf 11544076450) (lf 106115691372703) (lf 1826911) (lf 3227943)) (node (lf 3020251173) (lf 116561924391109) (lf 131407546245323) (lf 3359079))) (node (node (node (lf 118208171548823) (lf 126456051843126) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579666835947558) (lf 6375989319) (lf 141303419314385)) (node (node (lf 4228128799) (lf 2064508) (lf 4228128799) (lf 4228128799)) (lf 4362575931) (lf 8120885333) (lf 1157564759124345024)) (node (lf 127005875314855) (lf 9371806279240076607646) (lf 1004422578034032798) (lf 3375413)) (node (lf 15906218149) (lf 963883583378350274) (lf 7584194605) (lf 3441009))))) (node (node (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 44535120453701) (lf 132507057873101)) (node (node (lf 819742003801809042) (lf 139650191573046) (lf 819742003801809042) (lf 819742003801809042)) (lf 105015777091735) (lf 14966989007) (lf 9445818464107209818288)) (node (node (lf 4228112407) (lf 138553901154406) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 8120868937) (lf 3195139)) (node (lf 1035923583082487970) (lf 11806208975238511067168) (lf 1892547) (lf 3359031))) (node (node (node (lf 13691617436) (lf 3473789) (lf 13691617436) (lf 13691617436)) (lf 12819226791) (lf 8560226109437932765320) (lf 62129856897103)) (node (node (lf 720660063086346376) (lf 119859653066816) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772715033) (lf 114912791199944) (lf 208915598770268)) (node (lf 106113677910169) (lf 1135012671898730668) (lf 122610245001371) (lf 3178765)) (node (lf 6789194545579406164104) (lf 9445602264933595480224) (lf 15638257863) (lf 3522881))) (node (node (node (lf 10403094675) (lf 1245208) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 129207314768067) (lf 132507192058063)) (node (node (lf 120407194820755) (lf 139651399532616) (lf 120407194820755) (lf 120407194820755)) (lf 101717107875993) (lf 51132995624981) (lf 69826438225983)) (node (lf 1400995) (lf 69823216705583) (lf 139103053766869) (lf 3227927)) (node (lf 102815948431523) (lf 5704818755) (lf 136904835670185) (lf 3391835))) (node (node (node (lf 116558702772373) (lf 131952670539816) (lf 116558702772373) (lf 116558702772373)) (lf 4094107699) (lf 14832771277) (lf 1657386792662171696)) (node (node (lf 10537361557) (lf 139652339056726) (lf 10537361557) (lf 10537361557)) (lf 11584825526706189451290) (lf 6376054855) (lf 141304359002353)) (node (lf 56628540153895) (lf 105015911309471) (lf 69825364418639) (lf 3457321)) (node (lf 4094009381) (lf 56630687883331) (lf 15772246187) (lf 3359083)))) (node (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (lf 7449468971) (lf 5436416069) (lf 139104396091597)) (node (node (lf 1253401) (lf 117660227125306) (lf 1253401) (lf 1253401)) (lf 104465954168982) (lf 16040714443) (lf 24830951474)) (node (node (lf 10805829783) (lf 138554169589866) (lf 10805829783) (lf 10805829783)) (lf 68723839311901) (lf 1794139) (lf 3293443)) (node (lf 26940786663461) (lf 141300197744829) (lf 128658297077922) (lf 3522871))) (node (node (node (lf 1695903) (lf 3408255) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 1663051) (lf 69826438324327)) (node (node (lf 828750302635262088) (lf 131954281152576) (lf 828750302635262088) (lf 828750302635262088)) (lf 4362543129) (lf 6107603027) (lf 1711436585126035516)) (node (lf 105563922088088) (lf 1564735) (lf 120960977551514) (lf 3293453)) (node (lf 8560118009301034123400) (lf 4765294659) (lf 15503777959) (lf 3342661))) (node (node (node (lf 1677893651) (lf 138548666662936) (lf 1677893651) (lf 1677893651)) (lf 132504104607913) (lf 5436448843) (lf 140203773485287)) (node (node (lf 981871590655615122) (lf 126458065109076) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184553) (lf 5704818709) (lf 1720444884026638398)) (node (lf 303139) (lf 96111964126363120197550110) (lf 139103053717709) (lf 3277083)) (node (lf 129205167055019) (lf 11953868503918762827842) (lf 1117020816129196200) (lf 3318163))) (node (node (node (lf 47832446984211) (lf 102266795671606) (lf 47832446984211) (lf 47832446984211)) (lf 4093943829) (lf 15906611405) (lf 132507192107241)) (node (node (lf 12684894365) (lf 131956025983066) (lf 12684894365) (lf 12684894365)) (lf 105015911211163) (lf 122609976533143) (lf 141304358904001)) (node (lf 10846928735012546469922) (lf 140200551833775) (lf 140202699612375) (lf 3244331)) (node (lf 11611234469) (lf 127007083520195) (lf 68727060930667) (lf 3178861)))) (node (node (node (node (lf 11275534473) (lf 3473785) (lf 11275534473) (lf 11275534473)) (lf 91277957943850287122169894) (lf 128107132035271) (lf 1080994218401956012)) (node (node (lf 3825410069) (lf 128655343566906) (lf 3825410069) (lf 3825410069)) (lf 1515577) (lf 8781650092566125297862) (lf 17181909224)) (node (node (lf 12819095707) (lf 139654083887216) (lf 12819095707) (lf 12819095707)) (lf 106115557187757) (lf 52232909905995) (lf 3449251)) (node (lf 101716168335525) (lf 141300197744817) (lf 23891312676) (lf 3522875))) (node (node (node (lf 1812111379) (lf 92369177608216) (lf 1812111379) (lf 1812111379)) (lf 11215908654132681343016) (lf 12175256455500821782594) (lf 69826438324271)) (node (node (lf 50031738707987) (lf 116561655005256) (lf 50031738707987) (lf 50031738707987)) (lf 8120639513) (lf 5839151171) (lf 141304224522429)) (node (lf 2886000675) (lf 69823350956091) (lf 68725718605909) (lf 3244303)) (node (lf 58827831894059) (lf 13356277955) (lf 132506789404873) (lf 3162443))) (node (node (node (lf 5704491029) (lf 105564391079976) (lf 5704491029) (lf 5704491029)) (lf 1080969475564880040) (lf 6241755205) (lf 140203773452463)) (node (node (lf 1946378261) (lf 139652204838996) (lf 1946378261) (lf 1946378261)) (lf 1116998273120780456) (lf 14765695172) (lf 141304358756543)) (node (lf 368677) (lf 106115691405471) (lf 1135028616763703452) (lf 3457315)) (node (lf 1053944579064422562) (lf 112163609419970) (lf 1630363545496281130) (lf 3424613))) (node (node (node (lf 100615582834835) (lf 117659958689846) (lf 100615582834835) (lf 100615582834835)) (lf 1387141673934684180) (lf 7449747535) (lf 132507057856721)) (node (node (lf 14832607389) (lf 1917034) (lf 14832607389) (lf 14832607389)) (lf 103366643761306) (lf 122060220711062) (lf 141303956250817)) (node (lf 127004935774371) (lf 9371810785588751548574) (lf 140202699579599) (lf 3244337)) (node (lf 12685025453) (lf 118211393151171) (lf 7315742765) (lf 3309935)))) (node (node (node (node (lf 147339658756124) (lf 3375485) (lf 147339658756124) (lf 147339658756124)) (lf 16040468655) (lf 114912455598217) (lf 62129856929895)) (node (node (lf 101715094462601) (lf 139650460008506) (lf 101715094462601) (lf 101715094462601)) (lf 8120639543) (lf 114912858317001) (lf 140754200363192)) (node (lf 14966841503) (lf 139100906021021) (lf 12765570287405265141786) (lf 3178761)) (node (lf 101716168319113) (lf 141300197728417) (lf 196819964190790) (lf 3350935))) (node (node (node (lf 3422773267) (lf 109961363914776) (lf 3422773267) (lf 3422773267)) (lf 106114751783085) (lf 120410282221763) (lf 140203907735787)) (node (node (lf 102814874558611) (lf 126457259802696) (lf 102814874558611) (lf 102814874558611)) (lf 66524279021593) (lf 102157552558725185994768402) (lf 140754468700348)) (node (lf 11476967587) (lf 69823350956079) (lf 68725718556749) (lf 3391763)) (node (lf 10994736881380318609451) (lf 1630403) (lf 128108608430249) (lf 3342673))) (node (node (node (lf 117108525670547) (lf 119858042454056) (lf 117108525670547) (lf 117108525670547)) (lf 417827) (lf 13758980293) (lf 9372026984762365821102)) (node (node (lf 4093878293) (lf 128657222615126) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 120960574849172) (lf 140754602934462)) (node (lf 1368103) (lf 140200686117047) (lf 69825364451415) (lf 3309863)) (node (lf 7315234859) (lf 1630279) (lf 15906726091) (lf 3408231))) (node (node (node (lf 118209782161559) (lf 128655075131446) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579666835947542) (lf 7449731143) (lf 141303419314353)) (node (node (lf 6375612447) (lf 2080894) (lf 6375612447) (lf 6375612447)) (lf 68723839311931) (lf 5839167513) (lf 1157564758855909568)) (node (lf 100617059360931) (lf 1581121) (lf 1144036915530088606) (lf 3391797)) (node (lf 15906349229) (lf 1035941177416278210) (lf 8389501005) (lf 3457393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x233448fc4fd11b5 0xac4438492191f6 0x140445e4923853e 0x16bc14a450191b6) (w 0x249e03f84f4924b 0x1a4c401882d101d 0x24ae15289298d1e 0x1a9c496c7171049)) (q (w 0x24c639a802a925f 0xac383881d0e69 0x5ac0b68933800a 0x24de1e588bc926b) (w 0x1aa249cc3f509e1 0x24f62fc893b861a 0x14a249fc3450d95 0x250e22289418ae6))) (q (q (w 0x2516306860b004d 0x251e399881b0f79 0x1e1a4a4c1490b29 0x2536407894b905a) (w 0x206c393494f84fa 0x144a8c01f0e06 0x25562c6800c92a7 0x1c0c00249578b16)) (q (w 0x256630f85a08e07 0x7c384c7090e51 0x25124adc7350e53 0x152c013495d863e) (w 0x140ab895092bf 0x2586278892092a3 0x9f249bc9371199 0x1b413f496382ce)))) (q (q (q (w 0x1f6638c87d892cb 0x25a640b89678b26 0x14aa4b5c0cb0a55 0xbca4b6c2f3023e) (w 0x15e4371496f81ee 0x20043f1497186da 0x211a4bac78d12e7 0x208c408497780aa)) (q (w 0x1b6a4bdc7d512f3 0x25fe325897d8dce 0x26061b6836b0065 0x1d824c1c4630d75) (w 0x26163ee8761905a 0x1b6a4c3c61f11e9 0x8ac01949898dd6 0x263641687e69317))) (q (q (w 0x24ec2ea898f903e 0x17cc2ea49918be6 0x265632380329327 0x262a4cbc5ed0bad) (w 0x80c0dd49998926 0x260e23089828407 0x165a4cdc4af0d1d 0x20b43ee499d8796)) (q (w 0x9d42d1877d133f 0x268612d829b02ce 0x268e12e830504e1 0x1dfa4d2c3f509e9) (w 0x14cc28d497992f2 0x1ece40687b2934f 0x1a6a4d4c8151061 0x1ba435d49ab858a))))) (q (q (q (q (w 0x1e4638e8790935b 0xb1434c49af85c6 0x1d724d9c6f31363 0x1f542cb475d901a) (w 0x13e24dac8110e2a 0x20543fe49b78ade 0x267c40749b99026 0x26f6416882a9377)) (q (w 0x270636589bf901e 0x165c4e1c7d90f05 0x271e379869a938b 0x2044411877f04e9) (w 0x272e19080269393 0x1e124e6c64d0065 0x15c427c47858e36 0x274638a87de939f))) (q (q (w 0x20824e9c94b0ef9 0x275e40889d59046 0x1b724ecc54f0d75 0xb3c34c49db8c8a) (w 0x111429849dd8b7a 0x200a4f0c56d13bf 0x278e347877d105a 0x1aaa38cc7190ecd)) (q (w 0x25cc2d0476785fe 0x1fe433349e5902e 0x1b324f3c82b0e3a 0x1b324f4c71d1056) (w 0x27a43be49bf937e 0x27ae2fc859493d3 0x1d2a4f6c31b05e5 0x2ec39a874b903a)))) (q (q (q (w 0x120436547358056 0x204c34949ef8d9a 0x203c34949f18e2e 0x20ac4fac71d13e7) (w 0x1d224fcc6cb13ef 0x27dc36647499036 0x27f638b881293f7 0x27fe3c3882d0f41)) (q (w 0x1a5a500c3d509ad 0x26a43654a038b82 0x1a4c31289c0940b 0x281e167869c9383) (w 0x1f52504c611004d 0x27dc3644a0b9046 0x283e411877e941b 0xc524e4c9c90d25))) (q (q (w 0x11dc36447998f32 0x284650787a288ef 0x1a5a509c3df0b3d 0x89c0194a158b6a) (w 0x286632a86da942f 0x282c3b14a1b8aee 0x28761b482f28ec7 0x168250fc353051d)) (q (w 0x18942cf4a218c4a 0x289649687809447 0x165a504c60f1411 0x28943554a278fa6) (w 0x28ae18682791453 0x1d92516c9bd0fa5 0x18e43644765902a 0x1da638d8768945f)))))) (q (q (q (q (q (w 0x27cc38e87dd0b45 0x28c606582f893e7 0xffa519c5f90d4d 0x32c2984a35876e) (w 0x28e618282e4946f 0x1c4e01587130e79 0x90c1d0473d8fa2 0x11de23a84769477)) (q (w 0xbfc51ec5f90d51 0x29061f2859e947f 0x1e7639c87f50f39 0x1bf21a7c02b069e) (w 0x267c3e94a438b86 0x291e19e86cc948b 0x9e2524c82d0fa5 0x209449e4a4b9386))) (q (q (w 0x293e41286a6949b 0x207a528c63f1311 0x29563538a53937a 0x1a4a52bc2970d35) (w 0x296e38a8a599022 0x1dfa52ec33d0d95 0x205c349477f94b6 0x2656324899494b7)) (q (w 0x1a2252fc35f0dbd 0x1a3a530c64b0946 0x1f9c40185d50a2e 0x1f9e357881f0e3a) (w 0xc844afc54d12bd 0x1afa531c6bb0d7a 0x257c0138a658646 0x299e53186110c1e)))) (q (q (q (w 0x2662534c46b07b5 0x29ae36d86df06c6 0x272a536c9830891 0x5f40d749cb8646) (w 0x29c62a88a0894df 0x2762539c6bf0d7a 0x1bd453989cb0c1e 0xca401083268c1f)) (q (w 0xee422f83da864f 0x1ede40d87b68653 0x254a4ecc9c30b29 0x2cc05b84350862) (w 0x6d40dc851d0a36 0x29d649787d6836b 0x1541394a778b26 0x29ee18686aa94f3))) (q (q (w 0x1c0a53ec5f30d4d 0x1c1613087038e0a 0x204a53fc3cb0b25 0x1c9c00f4813925e) (w 0x97417e82708e4f 0x57c2d0492f8562 0x2a0e17e83849503 0x2972542c05304e5)) (q (w 0x17cc49d4a5d8c5e 0x2a2612d827e950f 0x1c1a4adc95b0055 0x17b42c94707903a) (w 0x2a362f986a89517 0x2a3e2fa83cd0b25 0x9fa548c1670b45 0x2a560368a938662))))) (q (q (q (q (w 0x164a54bc4b70e05 0x18bc2d04a998792 0x24b649687d69537 0x2a3254ec18f0ccd) (w 0x1f5c2ca4a9f925a 0x2a8e4128aa18e2e 0xf94552c62f0b3d 0x2aa63e98594954f)) (q (w 0x1aea38dc71b0f4d 0x1b9c35e47a78dce 0x2ab622585309557 0x1f5638a87d50b29) (w 0xb241484aaf9022 0x2ace30e86da9563 0x1b2255ac32f0d99 0xbec1384ab78c42))) (q (q (w 0x2aee11a86669573 0x109255ec15504e9 0x55413c4abf87be 0x1c004858e9583) (w 0x1c74401868e9587 0x2b1e17e82e4958b 0x2b2564c16b0b41 0xb0c0564acb80fe)) (q (w 0x133c2cb4acd80fe 0x20543f04acf84ea 0x1e2a569c83115a3 0x2744402478b902a) (w 0x59c34785a113a3 0x2b5e0b385a095ab 0x164a56cc05504e9 0x20c43644adb8bd6)))) (q (q (q (w 0x1c5e3f0871715bb 0xbe256fc6250d91 0x29243c34ae18bca 0x2b8e0aa85949493) (w 0x2b9602683c309b9 0x2b9e17d85eb0d79 0x167a574c25b04e1 0x5541384aeb8c3e)) (q (w 0x1fc16580ac95db 0x2bc64f8882495df 0x204c3494af38d56 0x2bde52986c895eb) (w 0x1fe257cca530d55 0x20ae4158afb905a 0x2bf6414878504e1 0x207a57fc6ab02aa))) (q (q (w 0x17e44094b01933e 0x1d844014b038d26 0x1a9a3b0c68f0326 0x1a9a38ac7151042) (w 0x1c763ee871d103e 0x1a4a401c5c30d2d 0xc143554b058562 0x28a65148270960f)) (q (w 0x9fa584c5f90b25 0x2bc453d4b0b80d2 0x2c3e4c785d6961b 0x2ab2588c5471241) (w 0x1a9a589c0090196 0x1ba452f4b158bde 0x20043f1859e962f 0x1cde39b802a8fc7))))))) (q (q (q (q (q (q (w 0x1b2a58cc5ed0b29 0x20043ff4b1b866e 0x2c7638b8a228fff 0x2c7e5118ad30d99) (w 0x1a3c36489a9100d 0x2c2e58584f29353 0x2c8637386450db5 0xbca591c3df09e1)) (q (w 0x17e453f4b258092 0x2c9e2f382f894ff 0x2ca600480491559 0x9fa3c7c7a90f1d) (w 0x1e1a595c8250f16 0x1c74511478793ea 0xa64595471d8bf2 0x14c24fac25b14f6))) (q (q (w 0x1bdc50a4b2d8bce 0x2cc619e89f4965f 0x1b8a599c6ed0d35 0x5544d04b3586e6) (w 0x1f8e3f188329343 0x1a9a3ebc8150fad 0x1c543fd4aa39546 0x20543e147158cca)) (q (w 0x2cde37286da8f87 0x248259cc25d04e1 0xd643804b3b89c6 0x2cfe37186db167b) (w 0x164a5a0c0f31411 0x112a522c59f148a 0x270c1384b438772 0x259e4b38808968b)))) (q (q (q (w 0x167a399c81b0e65 0x27461f2868f13a2 0x2d160aa8b4515c5 0xdc45a3c5790dbd) (w 0x26045a34b498066 0xd840194b4b8066 0x129c23386ba969b 0x259c4cd46778cee)) (q (w 0x217c42d89678796 0xa6c438499b90b2 0x266e4cd8b45055a 0x2d3e12e825b10dd) (w 0x1ae45a084db1336 0xdcc10e86870bd6 0xdbc0194b5185f6 0x170c33b8b5116a7))) (q (q (w 0x15e45a6856f0b82 0x1bac36e86db0aee 0x200a33bc6eb0d2e 0xe2c34d48038dd6) (w 0x2d462bc80328717 0x1b7c5aac11b09e5 0x192c32680330af2 0x22a233bc6eb0cee)) (q (w 0x2d3c4cd889305fa 0x29cc019836106de 0x1b742b785770af2 0x1a5c2e1866f0db6) (w 0x280c33b8aab0bd6 0x15dc4bf46778dd6 0x2d5e1b586dc9337 0x19dc5a58b598c9a))))) (q (q (q (q (w 0x285233bc99b0dd6 0x2014347499b8dd6 0x2d6e3758696900b 0x98c5aec33104f9) (w 0x129a5b0c2a116bf 0xbfc4564b6388d2 0x941924b65912e 0xe3c1464b678046)) (q (w 0x67c216439d873a 0x153c013419f8342 0x25e413841a18aa2 0x8d419b838296d3) (w 0x218447c88ff1126 0x1f8650287e096d7 0xdd61bb802d06e9 0xdde08d811f09e5))) (q (q (w 0x7fc0748983004d 0x1afc502c52b0a52 0x8430b4b6d8a8e 0x60414a4b6f8046) (w 0x2dc619b88708303 0xb925b9c93f0d96 0xa325bac263068a 0x9430a4b7782fa)) (q (w 0x27543fd46138c26 0x232a30ac6670d52 0x171c34f4b79896a 0x1f7657d87dc96f7) (w 0x109230ac5f90c29 0x4aa57dc3c30932 0x1a725bec10d01ca 0x15bc3714b7f8b8e)))) (q (q (q (w 0x2e0e2ae84f09703 0xbc25c2c3ed09e9 0x251c0154b8783a2 0x2e2631786c8928f) (w 0x18a4015879d06a1 0x7bc17843518c4e 0x208c41086a88f3b 0x2e2e52986a89043)) (q (w 0x2b25c6c0150859 0x50c1784b8f802a 0x2e4e09f815c9723 0x2e5602380e700c9) (w 0x1eb25cbc31b0d79 0x1c243ba47ad903a 0x1c1c0024709803e 0x2e6603482808e0f))) (q (q (w 0x1aa25cdc5c30d3d 0x1f3c3974b9d8bde 0x384139472f803e 0x14c1898272973f) (w 0x854109827c9743 0x2e9618986aa9747 0xaa5d3c1f303a9 0x72c17847338e66)) (q (w 0x181c30480269753 0x2eb608c82f29757 0x1fa25d7c0e50749 0x2ec640887e99046) (w 0x9c43c0c8150f01 0x2ed600a80ae9767 0x1fb20ccc199084d 0xa744b244279002)))))) (q (q (q (q (q (w 0x2ede22284968fdb 0x19925dcc5bd0d39 0x12243454bbb880e 0x4a41d54bbd8d06) (w 0x20ae41586ca977f 0xcb25e0c4450a51 0x3dc2ad8bc3804a 0x2f1e0f68254978b)) (q (w 0x80a5a1c45f1685 0x1bcc5cb41db83b6 0x2e4e0f78b928407 0x2dea5cbc2d3171d) (w 0x187c5204bc985a6 0x299e37a8a669797 0xd42551c5f91545 0x1c2c00243518c4a))) (q (q (w 0x1c3638680048e17 0x12387c70f0009 0x1cb400f40058e22 0x1cae395801e8e23) (w 0xaa00fc731003d 0x1cec015472d8e72 0x10e39f80428057 0x4ea398c7550275)) (q (w 0x1d5c09d47398eb2 0x85e3b982168277 0x1a3a25fc7c1097d 0x201c347473b9012) (w 0x1a3e405868e8e7f 0x1e5a09dc8010275 0x1ea439c47558f52 0x1d5e41687c48e73)))) (q (q (q (w 0x1e4a398c82d0e61 0x208c3e347599046 0x10e41180428ee7 0x1cfa3c9c8231009) (w 0x206c3b5473f902a 0x1db640e876c8ed7 0x1c8a3cbc81d0f71 0x20343a14723901a)) (q (w 0x1d1e40687468e87 0x1c92385c80d0e15 0x1fd43bc47258fea 0x1c363fa870c8ef3) (w 0x1cb2388c7f50e21 0x1f3c387472d8fea 0xae3e7802a8e1f 0x7a002c79f0009))) (q (q (w 0x8645e3401f8f3e 0x1e7e1a989ec8433 0xe0a3d4c1530b29 0x59c13e87b993fe) (w 0x1f0613183310542 0x1f1619882a10705 0x1f1e12e82ad15d9 0x135a3e7c5bb0d39)) (q (w 0x111c220852107ae 0x20060aa89a28feb 0x1e4c2d184ed0501 0x8c06644ed82ce) (w 0x201e51286a8900b 0x202618285f91002 0x135a405c083051d 0x135a406c4dd01ea))))) (q (q (q (q (w 0x211a40ac80d0ab2 0x20e2282c8db0a0a 0x20da40dc2b90542 0x206e40d88530546) (w 0x23240ec98711ed 0x141447d4823823a 0x261e1e88424905b 0x143645e850d108d)) (q (w 0x47404449ed91f6 0x15fc017857a93ff 0x15fe01685828af7 0x1b325e3c4950cc2) (w 0x17cc4854bcd868a 0x291c4374bcf8bf2 0x17cc2c94bd19112 0x2f5608c80cc97a7))) (q (q (w 0x24425ebc61f0ba9 0x2f6e2c98bd98be6 0x2dc63668bcd16e1 0x2f7619b834510e1) (w 0x100a5e8cb7117a1 0x4740454bdf8922 0x2f8e089812a97c3 0x175a5f2c5f310fd)) (q (w 0xefc27a4be78c3e 0x12442154be9801a 0x15dc5a84beb890e 0x13741db84f497db) (w 0x2fc60e285e897df 0x236a5f9c26304f9 0x2fd647f88e90abe 0x214a3e3c2fd0f8d)))) (q (q (q (w 0x1a4c5fbc2b5053e 0xac415a885697f3 0x2ff63a5893097f7 0x27a619b89e90f8d) (w 0x1eea55ec0551579 0x1e4c4174bff8e16 0x1a6a601cbcd1803 0x27a44548c0585a2)) (q (w 0x236c27f884711fe 0x1cda603c86117ea 0xc8c4a247478e8e 0x302e35d86bf1813) (w 0x2e2603cc071199 0x301c4494bfd97fa 0x1e4a603c9210dbe 0x1e244b14c0d84ba))) (q (q (w 0x16ec3c9887b11ea 0x1a6c34b82970596 0x22f4430884704ba 0x303e25684fb09fe) (w 0x236a3e0c2350f81 0x248419788cd181e 0x1af2603cc071126 0x153c607c9451396)) (q (w 0x23d2608cc0b0aa2 0x16ec34b4c138b6a 0x2de05b8952982b 0x6f260bc2cb0d35) (w 0x23d260cc70b0ede 0x2adc31788f9142a 0x23dc3c9882f0d92 0x21844f488a91822)))))))) (q (q (q (q (q (q (q (w 0x20f260dc25d11fe 0x307634d82c50596 0x306e47e84b51835 0x23ac60fc5b50d31) (w 0x21e431788ef058a 0x30865e686c9156e 0x1d12611c9ab114d 0xc0c386c0590e1a)) (q (w 0x2ce413a816100da 0xd1414d827d04fe 0x12dc25c8c2310f2 0x20c43c0878b0e7e) (w 0x229c60888ed1842 0x23c44f4815504ba 0x130460d88f310be 0xb1460f88dc91db))) (q (q (w 0x2adc43b862f11c2 0x2292478cbcd0d92 0x25402c4c1b9356 0x58418187030e82) (w 0x9f413f8b3904ea 0x306c43b83450536 0x1e2c39f84bd0976 0x237c47888310f02)) (q (w 0x55412e88a51822 0x239442e88d913d2 0x13045fa88ed11ce 0x12d415a8928812b) (w 0x97443088e911f6 0x23b615a869282c3 0x23c61a4834712b5 0x165449885f50e51)))) (q (q (q (w 0xc041a483470c6a 0x1b3436488df0606 0x283c4de8c1104e2 0x204440788a51416) (w 0x23b40aa89e904ba 0x238c473885d056a 0x25447e8bf502c2 0x2562bd82df180e)) (q (w 0x26a20b0c82f0d91 0xd1413f49a98c5e 0x1643a1874c980f 0xb4435047438176) (w 0x8d415683828d43 0x306e38d88348e9b 0x308646684fb1179 0x1e543e481b505c5))) (q (q (w 0x1ede3db87268f93 0x308e45082c510e5 0x9c2612c1671535 0xc06180815182a2) (w 0xe0a613c07f051d 0xbf41394c29846a 0x5940b189329857 0x6e40a5813a985b)) (q (w 0x168431987370e16 0x1e4c25e84bb185a 0x1e4a09dc97304ba 0x1fc2794c2f8976) (w 0x165c57282749863 0x554572ca0b141e 0x30d65fd86929867 0x1fce301801f0fe5))))) (q (q (q (q (w 0x27ee19b82bb13f5 0x304a61bc4bd0e15 0xbf43658b6b0c5e 0x30e647f82df066e) (w 0x157461dc06909e5 0x2f341a2827f187b 0x30e445482c510f6 0x2b943c487a3105e)) (q (w 0x974430815511fe 0x14645624c39852e 0x27a43be879105ca 0x22a419b87c705fa) (w 0x1a5c61c88f71822 0x97443088ff0d36 0x1a4c57288109873 0x97461c88fb056a))) (q (q (w 0x23f443088e902aa 0x12cc3814095812a 0x270c13a4c398962 0x31064e987c6987f) (w 0x132613a84c90b2d 0xad4180c25d0601 0x23d431288f89887 0x311e6028846988b)) (q (w 0x1f1c02a8c499152 0x55452b825d04ea 0x218412e89e31897 0x25446688e9095e) (w 0x12bc12e8928989b 0x313447d8c4f856a 0x254466886111d2 0x31362a384da812b)))) (q (q (q (w 0x14bc628c04717a9 0x313407980271306 0x1afc35d81ff16da 0x12345a14b6d8a8e) (w 0x31564a286bc98a7 0x302c2a5854d181d 0x1afc50286ba9817 0x303e1078734940b)) (q (w 0x11b42978c5109bd 0x260e19189cb1306 0x2ce2628c1550b35 0x64262bc1550efe) (w 0x15c1394c5982be 0x317612e830318b7 0x299262fc4ad0e7d 0x1d1c0394c618a9a))) (q (q (w 0x642039c27f1746 0x14aa109c2090426 0xfec01947478162 0x318e2b680329747) (w 0x2aa2632c07f1349 0xcc44434aa9958a 0x12b44734c67916a 0x9fc61e86cc98d3)) (q (w 0x74a635c789105e 0x12cc3834c6d8286 0x1fc49044b18962 0x8bc0c8815f0526) (w 0xd1443d82c30746 0x23da637c4c1065e 0x302c638c8f90c42 0x211c63786cb14ce)))))) (q (q (q (q (q (w 0x1c644de827500aa 0x204440b880f141e 0xad462b82fb0d26 0x31be0aa825d11f6) (w 0x16543ed87851895 0x5546378a630bd6 0x49427f856a9897 0x1ccc38987510fa2)) (q (w 0x414107848101aa 0xb8c36586cd070a 0x1e444de87a305ca 0xcdc12e877d141e) (w 0x23da06ac2ad05fa 0x207447c47518c5e 0x35606a87c68fa3 0x21842878c4b1152))) (q (q (w 0x2db44664c4b91fe 0x25416f88fd1896 0x1afc4c18a04812b 0x2b124c1c5470d76) (w 0x283c5838273098e 0xc14408880f13aa 0xad434982b504ba 0x2002625c86111f6)) (q (w 0x2c1c4128c6f8f02 0x31d64b9873a98e7 0x312c43d89ab1151 0x312e04a8345066e) (w 0x317413980510175 0xad462b4c7784ba 0x218418288fb18f3 0x1e4463b82e498f7)))) (q (q (q (w 0x974412881f0f02 0x77c4d7877c98fb 0x150439389af8602 0x31f458386a90a7e) (w 0xc1439687330e9e 0x1d243934c7d84ba 0x2c1c172853f18ee 0x27543ac8c5d0602)) (q (w 0x1d26418882f0f02 0x9741828c7d13de 0xab41598c4898ef 0x21842878c7718ff) (w 0x31bc3ca4c7798f6 0xc1410782e31903 0x1d243654c8384ba 0x31fc12e83051906))) (q (q (w 0x31ec430850f18ee 0x41464082e48e93 0x20c263bc25d060a 0x31fc63b86cd18de) (w 0x312c4308c7b0e92 0x2ea3a4c8ff012a 0x9cc38880370e9e 0x26ba625c25d0602)) (q (w 0xc1462b49af84ba 0x150c38887ca98af 0x315c4d588fa8a87 0xcdc454834510f6) (w 0xacc62388fa8f97 0xcdc45487cb056a 0x9cc3c08794988f 0x36407082e50f2b))))) (q (q (q (q (w 0x1aa422d89af0a86 0x26be12e8305160e 0xdc64181050e69 0x1b2c36689ef01ae) (w 0x1e444de827305ca 0x26bc412881f0f02 0x23ea39ac25d060a 0xad415682b31892)) (q (w 0x21846238735135f 0x23fc3a4850f012a 0x311e52986cc8e93 0xb943668513160d) (w 0x1e143c889bd1052 0x23a43e588010efa 0x1d2412e8095060a 0x2c1a04ac9af10c2))) (q (q (w 0x254430474994a6 0x1174253409591fe 0x59c4a786928f97 0x26be30086a8929f) (w 0x1ea2603c263180d 0x77c1714c498c02 0x2a120efc3070d52 0x19aa183c25d0606)) (q (w 0x52c13a466b846e 0x315e3b681bc950b 0x2e7a637c45b0e51 0x35443043038606) (w 0x189449c88f4973f 0x2e7c45486f511f2 0x22f4618887b127e 0x2e7e287891f0a0e)))) (q (q (q (w 0xb8c0288105181d 0x303e12e827305ca 0x211c2ae8b9f1199 0x31de618887a973f) (w 0x313c4744c7b868a 0x23344308095173e 0x247a5cfc8cd0a16 0x21ec42382c3184e)) (q (w 0x1a4c4088a0f157a 0x1b3419783371152 0x233415a8b9f179a 0x97447e886111f6) (w 0xc0e12e8302957b 0x112c5cfc9450d85 0x117c139802f05f6 0x39c02380cd0772))) (q (q (w 0x136c2958529009a 0x313e3bf854709ae 0x59c349894d17e5 0x97416f8c4e929b) (w 0x39c0238062989f 0x32160bf828c9903 0x14ba643c72d0ea5 0x32042974c898232)) (q (w 0x323608c804a9917 0x23d2647c93913d9 0x189447b8c918b0a 0x22a437a88f9156e) (w 0x25436686c9066e 0x325664084da9927 0x23c2a38c978a56 0x323e0478c8e9933))))))) (q (q (q (q (q (q (w 0xfb464dc08312a9 0x23dc28684f109e6 0x1a4c40888170276 0x23ec15a8c8f11ea) (w 0x23a42b28563011e 0x23d209dc55d1932 0x21ec1a28c8f129a 0xad464c8bf50276)) (q (w 0x23e209dc55d11f6 0x313c47e450d8c42 0x313e2ae8861056a 0x13cc034878704fd) (w 0x2fd4618887b18f6 0x157409d8847189e 0x218447d82b51926 0x4ee12e8abd11fa))) (q (q (w 0x16023c3c34512c9 0x23b447d4abd8922 0x4ec41889fd10c2 0xc1463c88608277) (w 0x4ee47d813b189f 0xf5a63ccc890a51 0x12a263dc3b70826 0xcdc3664c89890a)) (q (w 0x1d3617e874c991f 0x1ec41f54c93866e 0x32760af8a209933 0x1e4a64fc2d10f9d) (w 0xc1451e4ca1896a 0x328e4ea8c6a947b 0x18e41f187e3145d 0x329651282728fc7)))) (q (q (q (w 0x1a72653c2b314f1 0x28945834ca98b82 0x24c43108c569957 0x1b2c0a58105041e) (w 0xb9417186cd13de 0x1d644de83011672 0x1e943d187a10f02 0xcdc17e82ad16d6)) (q (w 0x1bcc37888a911f2 0x83e430825d05be 0x1e523d0c78104e5 0x144c26d82e5009a) (w 0x27aa3cac25d0a66 0x2dae41287d702aa 0x14dc63e4c57947a 0x20a41728b07020a))) (q (q (w 0x329c3be87850f22 0x31f6182825d0566 0x23f44308c5711f1 0x315e04a813b041e) (w 0x2094653c7810f8d 0x1cd43ca8cad960e 0xcdc18284c113d2 0x3e46254735855a)) (q (w 0xb941c285370a7e 0x1d6438d8c5d160e 0x20bc41a878113aa 0xab4182825d1062) (w 0x2c1c29b80d481f3 0x414643812481ab 0x1c6c62e82e5070a 0x207c41487810f22))))) (q (q (q (q (w 0x320c63e80d5104a 0x3e436689ef0d96 0xcdc1568735119a 0xc1462b86f71152) (w 0x4ec430820f11fa 0x23fc04ac25d012a 0x3e664084de81ab 0x4161dc845f07ad)) (q (w 0x58c2d0413b89ae 0x14fe0b38bf2841f 0x28842fc8a9d0b29 0x1e562da869c8e6b) (w 0x27a645589391149 0x228a54ec2fd1851 0x7c3df4c2989fa 0x81411d4c4b893a))) (q (q (w 0x4c62bc1950326 0x320e31086ca98fb 0x1b2a643c3cb1515 0x19921a3c3470c5a) (w 0x1f6439d4caf8ffe 0x32ce5168ab69963 0x18944804cb59516 0x2c6265bc6c9156e)) (q (w 0x1cf42b54b1982aa 0x1e0c3ec8b188e7b 0x32e60ff83248f07 0x20a253cc2af14f1) (w 0x1d5c28d4cbb8eaa 0x32bc4134cbd903e 0x4d40ee81bc995f 0x25e64bc827283bb)))) (q (q (q (w 0x18a65fc24d0d0d 0x12bc28e4cc1808a 0x33161e184d69987 0x331e27a84911469) (w 0x254a664c0150851 0x165c2ff8601078a 0x14c027825f0b2a 0x1e043eb827904e2)) (q (w 0x9ca665c30d055e 0x6b2666c04f04c2 0x24c2667c17d0592 0x32668c47d0216) (w 0x33562c38cd38b12 0x301266bc115010d 0x1f743334cd98dda 0x17e410882071442))) (q (q (w 0x14cc26b4cdb8c4a 0x337e3948cd099bb 0x79c1e480e319b6 0x164c35386a90d96) (w 0x1f5c4ea89bd0b2a 0x17e43fe87fb0ff2 0x103433243c98c4a 0xf2631285f90792)) (q (w 0x1f5c3ff8bbb0b25 0xf2436488311066 0x8da1e4c6250bf2 0x38c39487751276) (w 0x199c0f38457040a 0x288439a86a70d52 0x27543ff85950b26 0x20bc41987d715a2)))))) (q (q (q (q (q (w 0x103631285f91062 0x1cd623e84530939 0x209c35384550939 0x1ef439a85930fb2) (w 0x42c2fc86650e66 0x11f41e486cb19b6 0x1156312840d0d92 0x115c3d684cb079d)) (q (w 0x1ec427383ea8997 0x164c35383af0996 0x1ff43fd87d713aa 0x17e41e4847d08aa) (w 0xf26312840d0d92 0x11dc3df840f0939 0x199407181e7003e 0x27543fe85950d52))) (q (q (w 0x1f7c56884571416 0xf242cf8a450e3a 0xf262fc8625081a 0x26ba206c25f0f25) (w 0x53c4a8440f8622 0x11de12f873e88ab 0xf3a265ccb10b25 0xda4178471d88a2)) (q (w 0x1ef66588b188e6b 0x1efe55d8a0b0ff5 0x2a823fcccc50b25 0x4dc0dd495182aa) (w 0x26e434949af8416 0xbfc3e049b98cca 0x9f408383509777 0x267c4a585a10502)))) (q (q (q (w 0x2d140b387d3061a 0xbe21a8c25b15c6 0x1682658c2f303e2 0x1e4c3c44cdb8fbe) (w 0x338e25a873e99c3 0x339641287d70b25 0x9a673c3b70805 0xc7418f8ce988da)) (q (w 0x2db42a386bf0d76 0x9c23686ba99d7 0x33b618e831f0342 0x33be1f383e91265) (w 0x4b2678c1570b29 0x12342974cf38226 0x33de562881e99eb 0x33e61e683c712a5))) (q (q (w 0x33ee1ac86ed0dbd 0x32262148c890859 0x2bc055810f0259 0x2a843d2838299fb) (w 0x1f1267fc155046a 0x201c13947c5846a 0x3406169869a900f 0x1cb43e684fd0ad5)) (q (w 0x47c08c82f48ad7 0x1f3655786928e5b 0xcf413e4aaf82aa 0x55c18482709a07) (w 0x5e41ad82929a0b 0x34261668be29a0f 0x36e1c380db0705 0x2b52129c21f04a5))))) (q (q (q (q (w 0xc6c1784d0b8c3e 0x27964f286929a1b 0xa02687c5750a51 0xec421b4d118f1e) (w 0xd34035827e9a27 0x345622b86a680d7 0xd3413f81090d99 0x4c02a83ce869b)) (q (w 0x265a38fc7ab0e3e 0x170434f47ab8c42 0x59c66d4d178dee 0x2a8e0aa8aa29a33) (w 0x346e36689ef0e79 0x2a0e14c83311505 0x9fa62dc30b18b5 0x96c14c833b00e2))) (q (q (w 0xcee0ea82f680e3 0x29ea68ec30d0705 0x347e29b855f188e 0x9f40c7c18f1a39) (w 0x1e043c5871b04e2 0x96c14c8831106a 0xbe2690c30d067a 0xdea691c1cf06d6)) (q (w 0x11f42cf4d258456 0x34a627784249a4f 0xe0a695c1cf05f1 0x786184827103c2) (w 0x542696c36b05e1 0x14dc35541518612 0x99425987929a5f 0x34c610283828967)))) (q (q (q (w 0x34ce09c813304e1 0x1b72698c2111a61 0x1e4a69ac6ef06be 0x8a40c34d3784c2) (w 0x34ee11381869a73 0xb0c69ec07f143d 0x1b8c33886de9a7f 0x3f407f86cc9a83)) (q (w 0x19442b986e281fb 0x333e2de8cce81ff 0x1b7a6a1c6f30d31 0x157c3664d458dce) (w 0x35261a0895a9a8f 0x28ba6a5c62f0d95 0x14c13c45678ace 0x55c13c40538626))) (q (q (w 0x157c55b43098612 0x353e08a80889a9b 0x268a6a8c6e70db9 0xb245cd4cab9956) (w 0x53c12f82749aa7 0xb041a98b769aab 0x5360a689529aaf 0x84c2d0415382a6)) (q (w 0x794394421382ca 0x254e61689310322 0x5362ca87a90299 0x54c0a6821312a5) (w 0xf341e3845482a7 0x1ea618686b088ab 0x15a62b483410d9d 0xa7c12d8b690d25))))))))) (q (q (q (q (q (q (q (q (w 0x2da6078812a92a7 0x74a6acc0ed0741 0x3a40664d5b83de 0x357e22f84489abb) (w 0xf5a6b0c55f0d91 0xa6c1a84d6388da 0x3dc07582f486a3 0x359e119895a9acb)) (q (w 0x14fe46e853f111d 0x35a636f89ff0529 0x9f26b5c0f300c5 0x14aa6b6c25b0532) (w 0x25ec5454cf599ea 0x2d744424d6f8d26 0x24c25aec8b3113a 0x1b2c4f780fd0412))) (q (q (w 0x269408e80868413 0x1bb44ee4d719272 0x35d61b086dc9ae7 0x35e63748d778cae) (w 0x2a626bdc3630dbd 0x1f5c2cb4a998bfe 0x1aec18f8a089afb 0x3645fe4d7f8d7e)) (q (w 0x147e28f851b0206 0x30da5fec07919a5 0x3dc0134c378976 0x194c3714d8188de) (w 0x34ec1474d8386d6 0x309444b4d3b8522 0x17526c2c86f113e 0x27643e34d878bda)))) (q (q (q (w 0x93c34149d982aa 0x362e1df84029b13 0x36362158ce70859 0x2bc05680450119) (w 0x2a1612f8a849b1f 0x36460be82c7035d 0x364e3c9878912c9 0x2d126cac3bb1ac5)) (q (w 0xeec1eb4d978536 0x366e065852e9b33 0x24f26cec3bb07b5 0x9e26cfc7d9104e) (w 0x29d45e94da185f6 0x17e453b4a758be6 0x369618682729b47 0x16526d3c97b0ff1))) (q (q (w 0x32c17b4da98be6 0x36b62f68a449b57 0x7941c14daf8c3e 0x36ce1df83fe9b63) (w 0x14a24dfc337137d 0x12043324db5888e 0xbfc354447588ea 0xcfc31d86ca9b6f)) (q (w 0x36ee02a82789b73 0x24ec6dec9511049 0x359e1188d669b7f 0x291a6e0c2cb0d39) (w 0x15043554dc39a42 0x1ca26e2c30f0a83 0x9ca6e3c53d0a76 0xe126e4c30d04b6))))) (q (q (q (q (w 0xa944fc4dcb81ba 0x181435d49f9867a 0x373e1de83fe9b9b 0x20ae310882b1575) (w 0x59c6e8c7e10b41 0x17f43934dd3867a 0x375e15d86929bab 0x8e26ecc3410d99)) (q (w 0x1bdc5014ddb83c6 0x377e56986ce9bbb 0x1fb26f0c00900c5 0x8442d047ed84b6) (w 0x16526f1c63b0d96 0x252c5f941338266 0x96c1404de58efa 0x37a61e884d69bcf))) (q (q (w 0x1bbc6f5c3590db9 0x81c11c4ded8c7e 0xd42103c3850712 0x5d414642398bf2) (w 0xe263ec8a5a86a3 0x1a82509ca130849 0x1bb434b46a18dee 0x344668887e494b7)) (q (w 0x37be26d804509e5 0x1f126f8c3050d51 0xa7413947c585fe 0xc144034df380aa) (w 0x37de00380629beb 0x2ba26fcc3690519 0x98c3c94ae98532 0x37f618d86be9bf7)))) (q (q (q (w 0x353a6ffc05d0095 0xab44044d4f8092 0x10a4242842c9c03 0x335e0248cd69c07) (w 0x373a09fc13f1ab5 0x8846364d5b8916 0x1c761d8871c98db 0x542683c2c11a0d)) (q (w 0xad45574151855a 0x2563628094955f 0x35267fc2ad19fd 0x8c2ab4dcf831a) (w 0xc432d45538aa6 0x39c01345578cb2 0x17de2fb8cf08cb3 0x13ca32dc18d0129))) (q (q (w 0x8a40194e05810a 0x382600a81ae9c0f 0x2d12705c0150361 0x217418685f9055a) (w 0x2662706c8a511c2 0x11941ed4e0f8236 0x1f1a708c4290856 0x8ac32e4e1393c6)) (q (w 0x385e32986dc9c2b 0x38662bb86510db5 0x2a7270dc36f1c2d 0x381a54ec7c71422) (w 0x50c0c34e1d823a 0xcb20a1c2c905f2 0x540554e1f81e6 0x4be096812f01da)))))) (q (q (q (q (q (w 0x2baa710c1790519 0x1f42794c7598ea 0x3ac235855a9c47 0x389619485310a52) (w 0x389e241845d0951 0x14a407584670ab5 0x23a2714ce270a62 0x1b6a715c8cd0a6e)) (q (w 0x332707c6df1c1e 0x1546fa4e2d8092 0x38c62fc88989c5f 0x100a719c0210ab5) (w 0x33271ac423077a 0x38de298852901d6 0x214a71cc11b06e5 0x214a71dc299055a))) (q (q (w 0x55442a4e3d9002 0x225411c886e9c7f 0x1a9a720c89910aa 0xa645494e4399ee) (w 0x3916230844a9527 0x391e1e583e51489 0x2912724c62f1ba5 0x1dac0dd4e4b8c5e)) (q (w 0xf0c6d1476b8e4e 0x393e21789929c9b 0x1b42728caf714f9 0x2912729c793105e) (w 0xf7c5524e558796 0x204063804a9caf 0x396e0d985d69cb3 0x397606381810019)))) (q (q (q (w 0x1f2a03ac0750019 0x68c00b4e5f8906 0x398608d804a8347 0x1b6a731c0810019) (w 0xdc45a94e658c96 0x39a600a8d8e9ccf 0x13c2704c5c51c11 0x5241004e6b87e2)) (q (w 0x38b608a8e2c9cdb 0x222737c6570dc5 0x20c14a4e718012 0x122c1de84489ce7) (w 0x323608e8c8c9ceb 0x2e6e16786f71735 0x74a73bc6f31815 0x39ee2c68e798446))) (q (q (w 0x39f631f85e90dba 0x14ba73dce7b0bd1 0x377c5104e7f8a8a 0x1ccc3cc4ddf8c4a) (w 0x41c0f1838101be 0x644138827508fe 0x168c13e82810426 0x252c3b487850b42)) (q (w 0x165c3e987db133e 0x41e14d816702aa 0x21a0c8c11f1759 0x3ac71641e3808a) (w 0x14c44db85290703 0x16ec2114799891e 0x2bac4ba827e975b 0x21ec0b388f49d03))))) (q (q (q (q (w 0x245c19e88ae9d07 0x11b423784de9d0b 0x1b7470382949d0f 0x1ca412f81509d13) (w 0x15d40194e8b8e0e 0x572747c5731d1b 0xac44944e9183f6 0x3c426d4e9384ba)) (q (w 0x15242a280269d2b 0x3a6630285e89d2f 0x16ca565c2c71595 0x7ac1384e9b87e6) (w 0x136a74ec1570b2a 0x190c0194e9f80ba 0xbbc73c4ea18c82 0x3a960e382f09d47))) (q (q (w 0x33c0138117063a 0x7ae0f58db09d4f 0x2c3a6d8c3530519 0x35fa587ca8d0be6) (w 0x1342704ea98dce 0x29cc18e81a09d57 0x9a754c6e71d52 0x3abe18f8ead863a)) (q (w 0xc6618c8317004d 0x3042758c6570db9 0x1c5c54d4eb38de6 0x16ec6a147178c5e) (w 0x2c644e188009a87 0x3ade2e08b5a9d6b 0xaae15e82ab10e1 0xaac41e82a51071)))) (q (q (q (w 0xaf6164869c8557 0xc745d44eb98b8e 0xb2c16480169d77 0xe0c50882709d7b) (w 0x82406e8c6e9d7f 0xe1449d8a7b03ca 0x1e9441288311a3a 0x110401341e5861a)) (q (w 0x82629585290186 0x136c26b80f319d1 0x19fc33a82008f4b 0x95c309820098df) (w 0x9c067844518de 0xa42674c031005e 0x192c0194ec182fa 0xbca761cb590dba))) (q (q (w 0x11bc0fc802701d6 0x7cc5be82f49d8b 0xe8c07882d1004e 0x11bc3798ec5074e) (w 0x3b1e1b486e29d8b 0xca764c7010db5 0xa32765c6550cae 0x16ca766c18306de)) (q (w 0x161c0064ecf8b7e 0x6b40fa82549da3 0x14cc3a34ed3835e 0x13e23a3c76705ca) (w 0x3b560c187679746 0x13e272dce5b05e1 0x3b5e2bc80850b62 0xd7476cc35b0065))))))) (q (q (q (q (q (q (w 0x3b7604184f89db7 0x262e24a811f1315 0x335276fc21d0d0d 0xd4c1794ee18106) (w 0x3b961b380329dc7 0x39cc66a4ee786ca 0x3b2e0428eca9dd3 0x3a6a775c3f90019)) (q (w 0x3bb62df8e9b8caa 0x2fb4777c1790525 0x137440680629de3 0x3bd61b880329de7) (w 0x69a77bc1790529 0xc145ce4ef98032 0x3bf61dd84d69df7 0xa4a77fc64d1aa1))) (q (q (w 0xb92780c07f0586 0xc146f88cbb9976 0x1b8c2d88e729e07 0xdc45d145b19dba) (w 0x335476e85b106de 0x15dc32b8b508b63 0x2d4c36e4f058b62 0x16c42bb85791e0a)) (q (w 0xcc0c18e7296a7 0x2d440c18ee89e0b 0x2d4e2bb8b530dae 0x7c40ea45b18b62) (w 0x3ba608c82f90322 0x3c1e58c85ed0f7d 0x12a784c07705b9 0x2fb449c4f0b80f2)))) (q (q (q (w 0x3b3e1fa8ece9e1b 0xca05bc0b3016d 0xf0c66e4f0f80fa 0x3c4e32786e29e23) (w 0x3c5667a8b430a5d 0xe8c1d382c30255 0x1e7c1a980c91e2f 0x3c664af83210a9a)) (q (w 0x3c6e12785b9035d 0x3c76121835b0751 0x13d427984911b65 0x3c863f487de9e3f) (w 0x64a4ddc9bb0d25 0xcaa791c155055a 0x232195c023004a 0x9a792c1150092))) (q (q (w 0x187c30a4f27863e 0x244c48c88b1061a 0x35ba794c905121a 0x2454459890f0562) (w 0x3cb649d88a89e57 0x15cc294848f0db5 0x96c4a74b3d967a 0x14b417586c2929f)) (q (w 0x3cc675786c29e5f 0x211a797cf2f0876 0x236c4668f3389fe 0x1b6c2e38ce89e6b) (w 0x10ec24781411b32 0xbbc17580c30a52 0x2cf41ac800719ea 0x237a59ec5731e5e))))) (q (q (q (q (w 0x234a674c8e11516 0x3cbe46b88d1196a 0x245448e8cb5121d 0x3ce62b689209e6f) (w 0x23d279dc3290a52 0xc6c37f4f3d8792 0x172279fc6c30d76 0x28b42c94f418b12)) (q (w 0x245c7a2c6cd1e87 0x26f465b8bda9e8f 0x3d26408880f1416 0x23fc15883c91155) (w 0x3ca47a48f4b8d26 0x564100822f0492 0x2f3c7a385890b96 0x9c79b832f0aba))) (q (q (w 0x14a42ae8f4107aa 0xbbc59e83c30b1a 0x33d417586c30186 0x2abc4894f419e76) (w 0x2f3c6d34f4790ce 0x3ca479588f91e96 0x564100822f0492 0x1b0c1e185890b96)) (q (w 0x10ec0618027088a 0x33d417782eb1e82 0x125a6d3cb3d1e76 0x23fa794c58d0aae) (w 0x1bf460b4f419e8a 0x1940554f4986a6 0x3d241bd882305a2 0x1b0c79a8031005e)))) (q (q (q (w 0x15b429782eb000e 0x108420985bb1e52 0xca41ec802308ca 0x369c59e800b07b6) (w 0x231c28188509e53 0x240c1f288c29e93 0x3d267a488e69e97 0xe541a98d8f00c5)) (q (w 0xbc10082570722 0x8e444343958062 0x3cf47a6c86d1212 0x41a7a7c8f911fa) (w 0x21ac442810784b6 0x5041ca4f51920e 0x10842e384db072b 0x122c1eb802709e2))) (q (q (w 0x2c00385290876 0x33d417580c305de 0x392a7a9cda71e52 0x240c48588e11e96) (w 0x32da725cbcf122e 0x2f3c72588ff1e86 0x59c38b4cb791fa 0x136c1ca80269eab)) (q (w 0x32dc21085c707aa 0x3d4c2ae856d0b1a 0xbbc59e80070786 0x33d417586c30186) (w 0xe566d38f290b12 0x246c4368bd9155d 0x32de37d8686967b 0xf6259ecb3d1239)))))) (q (q (q (q (q (w 0xe540058f3b0b82 0xb5c6c78c809b4f 0x29c4164f2989b6 0xd640968f289e77) (w 0x10842e284f106d2 0x250421d848b07ae 0x30c017800b0ae6 0x26d43494f2999ea)) (q (w 0x25ee4bd8bda9ea7 0x24646a58a2d17a5 0x241a7abc90d120a 0x21aa7acc90f1a96) (w 0x165c0aa885703ca 0x1a4c40889fd1416 0x3d6e47f8f5717f6 0x3d6c12681410401))) (q (q (w 0xf0c7adc6c3065e 0x17cc5574f5d804e 0x3d5c5fd8f529ebf 0x17147ae4f61967a) (w 0x10ec22283d70b6e 0x30c177800b0a52 0x369c67a82eb1e52 0xe443434f5d872a)) (q (w 0x3d6c01343918726 0xf0c2c485cf07aa 0x2f4c48c4f5b8b1a 0xbbc7ad4f63921a) (w 0xbac1ca8f290186 0x3d5a7adcda719ea 0x3d6c2e285b90a02 0x3d742b6858d11fe)))) (q (q (q (w 0xe5419783c31e52 0x369c67a82eb0d86 0x2f4c0aa88649b4f 0x2a9c4834f298b2e) (w 0x3ca446288e5121e 0x1b3441887d715a2 0x170c2e0832f11fe 0x1f5c7944f5b8b6a)) (q (w 0x3d7441886cc9ebb 0xbac3618f5a9ecb 0x15b42ae858d19ea 0xf5c22f89410a52) (w 0x2c1e18da70b82 0x3ce42964395872a 0x3d6e2b9852c9b4f 0xf6c01180cd1b4d))) (q (q (w 0xbc19480070016 0x2f3c7a04da7872a 0x26ac3798f4191fa 0x14b42ae84951cf6) (w 0xdf41bc8da70b82 0x8c01280cd1eb6 0xf0c1ed832907b2 0xbc0058007065e)) (q (w 0x13c26d3c3950062 0x12b44464f5b8826 0x272c3614f67911e 0x3b261af8ec89ed3) (w 0x2382741ce8310c1 0x1927b5c8d3095a 0x3db605580ad01da 0x218c44a874d1155))))) (q (q (q (q (w 0x3dc6545890e9edf 0x3ca251cc25d1471 0x2f3c2c94f739416 0x3dc67b889149eeb) (w 0x3dde5058f759eea 0x3de606680e709b5 0xe54017800719ea 0x140447d43959b4e)) (q (w 0x3dee06a889c9b4f 0x22627bec0e70199 0x35444f88950792 0x3d7c44b4f7f9ef6) (w 0x3e0604a889d10aa 0x3e0e00380cd0a5d 0x3e1608f81170a59 0x1a4c48d4f839f06))) (q (q (w 0x1f644de88170d9a 0x3d5c48d4f878fa6 0x26f436688fe9eaf 0x3e262ae85970fa6) (w 0xf6c19480231f05 0x31143654f838016 0x21b46eb88b49f17 0x1f4c4cf89589f1b)) (q (w 0x245c4438bdb02ce 0x21b448e89091222 0x24744bd8f8c9f1f 0x20c44fe8bf892f7) (w 0x3d5c2ae897b0d9a 0x35ba4bdc32f0b1a 0x22d448b8887054a 0x5247c44f8d9222)))) (q (q (q (w 0x27f43498297034e 0x17147c686cd1062 0x15741978f5712f6 0xbac297497b8b1a) (w 0xaac3494f898d86 0x285c7c4897a9f1b 0xd9410e836b06aa 0x24524bdc11f0066)) (q (w 0x3e465e7890f0bda 0x3dd641887d71ee9 0x15747c7cf8f0d9a 0x25ec2e385c11f12) (w 0xcc1b583650b12 0x16342108529023e 0xcbc1e1832907b2 0x25ee7c183950016))) (q (q (w 0x3c527c1c36d0065 0xb44bd80071ef2 0xa7c6b74f798b1a 0x244448b88871f13) (w 0x3e5608b852a9f27 0x140c4274f97823e 0xca7ccc8c511ca 0x3de61ca8f971ef2)) (q (w 0x32de1eb8465196d 0x17140138e6d1ec1 0x27da736c3c307aa 0x39b465b4f61854a) (w 0x9c0ac8200996f 0x32dc7c785c907aa 0x2c19783c30b12 0xd5410e82230456)))))))) (q (q (q (q (q (q (q (w 0x3e5c019836506d6 0x2d0c294855d0186 0x3c5417586c3072a 0x2d124bdcf7912f6) (w 0x2f6412d829b061a 0x3d94443886d116a 0x367c5ed4bd99ea2 0x2f3c7a28917116a)) (q (w 0x1b342f68f42996f 0x32dc48e890f122a 0x25ec2c48bd90b86 0xd941aa832f0786) (w 0x2d0c294855d05be 0xdac78a82eb0d86 0x3de41ca8f970066 0xedc1ec43958b1a))) (q (q (w 0x11941ee497b8826 0x244024bd9883a 0x21aa1eec3d907ba 0x201644e88b30f8e) (w 0x244a65bcbdb1239 0x3544494d9f8792 0x3d165e786a89cdb 0x23f47b2cf3d11f1)) (q (w 0x3e3e7be80ae9ef3 0x335a7cdc6d70df5 0x160c27a80491f1e 0x3e6c1ad83910732) (w 0x25ec34386d70b82 0x874115803117b2 0x3e3e01683dd0842 0x1f647b388271b6d)))) (q (q (q (w 0x327cdc5930996 0x16ec5618f9d8776 0xb41ee856f1242 0x3d062ae8f409f3f) (w 0x246a7bec0471ef9 0xf0c7a04f939f26 0x12b43de4f41865e 0x3e3c7cf8f409f43)) (q (w 0xca41ca852f0a52 0x3e3e36b86ba9e83 0x13d471680e90d85 0x13f448d4f9f8b06) (w 0x2a2c4894fa391ce 0x1f5c67484fd121a 0x33a67d186cd1062 0x3e3c018897b1f3d))) (q (q (w 0xca42978f410a52 0x1bd4343497b805a 0x3e3e4a080329e83 0xca42974f9f8652) (w 0x16ec2e38f7e9f47 0xcc2948f390b82 0x3e147cf8fa307ba 0x3e147c743dd8652)) (q (w 0xe343604f8f8652 0x33a21c6c6f51e82 0x1aea674cf2f065e 0x12541c68ce90de6) (w 0xcc294855d0ada 0x25ec1ee8f8f06f2 0xca47c28bd90786 0x27f43498f62871b))))) (q (q (q (q (w 0x3e1c65b86cd1062 0x220c14c88b087bb 0x32c7ce497b9246 0xca41ca852f17b3) (w 0x25621c6c38d19d3 0x32c0064f2f82ce 0x8027b1c52f1e83 0xc9c1004f8f82b6)) (q (w 0x1714377815b1f3f 0x2bc4164fa38cfe 0x136a7d3c3991f4b 0x3c5408b8fa99efa) (w 0x1194253438d871a 0x35bc44c4fab883a 0x241a7d6c8971136 0x2227d7c90f0c5e))) (q (q (w 0x20c0064fb18092 0x104c1e884f51f67 0x3ede164869a9f6b 0xcc04183f70019) (w 0x26aa7dcc4f309e2 0xa7c4434fbb8dee 0x246477d89129f7b 0x3e2a77dc89b121a)) (q (w 0x318a7bac8ff1eea 0x28426d435b86b6 0x3efe1dc800c8143 0x3c527e0c3d11b4d) (w 0xe361c6839517b2 0x22aa5ecc03106e5 0x2ba7e1c8ad1a96 0x2b1a7e2c0a7050e)))) (q (q (q (w 0x2f2c4574ac784ba 0x3f1e45288a11156 0x3f2644b85ef1131 0x239a7e5cad31549) (w 0x9a7e6c8c709f6 0x3f3e02f83270402 0x3f4644d825d05c9 0x23dc43d8f2f10c1)) (q (w 0x2172797c8f911ea 0x235a29fc8770a7e 0x361442a4fcd9f9a 0x9747814d85912a) (w 0x246c7de86929e07 0xcc2468d9a9fa7 0x25ac7df85289fab 0x3f5e5698d4a9f7f))) (q (q (w 0x3f661158bf11cf5 0x12546ce80251cf5 0x3e147ec80330a52 0x171c4164f858652) (w 0x1b5c35d8fcf02b6 0x3a7c10e822306c2 0x3ef47c385969fb7 0x3e1e6be88310d9a)) (q (w 0x367e48c8d9f1209 0x3f6c2c1491b9236 0x3df4022852b09ea 0x1104006841309b6) (w 0xc47ec83bb020a 0xe541c68f851f2e 0x3f6e7d4852a9f7b 0x33d27eec3d10019)))))) (q (q (q (q (q (w 0x3e147cb80331f52 0xca7c2cfbd071a 0x15bc4904fbd9782 0x17a4177852e9fbf) (w 0x17042dd86609fc3 0x33a66748f849fc7 0x327f2c2a50d25 0x3e147f3c96b1b6a)) (q (w 0x327f4c395071a 0x3d3448b4feb92d6 0x78c27a85829e9b 0x4142098e9f09b6) (w 0xdac1b28f9d1fc2 0xe341ca80310456 0x3fa46748f971f0a 0x3fb62b980329f3b))) (q (q (w 0x262e082898b1fc1 0x262c1e88fd50019 0x3fa47ce838d072a 0xe366748f971f0a) (w 0xe5607581170199 0x282c4ea86a71ee1 0xe561ca85309317 0x3e165348ce98012)) (q (w 0x23da7cecf9114ed 0x3e7447e4a8b9516 0x3fa63798c049f3b 0x36727f7c6f31355) (w 0x3fce1c68ff188d6 0x2b0c2dd85b70e01 0x2d0c29880cd0db6 0xc4016822b06c2)))) (q (q (q (w 0xe347f985470a92 0x4b47e2882c9feb 0x3fe61b8835f1fef 0xbc08b8b430a61) (w 0xdca7fec0331ff7 0x192c65f4ff99ff2 0x3e444c54fff8dde 0x209c35388fc9317)) (q (w 0x3ffc7ce50018fb2 0x3fe627885331ff2 0x163c0a381411f3d 0x2b0c0664f9f84ae) (w 0x1bb436d848f0a62 0x17042e385bb1f3e 0x10747fa8ffd1ff2 0xf0c1eb84210826))) (q (q (w 0x151c26a854908d6 0x3fcc7fd838d1d2e 0x241dc83949f3f 0x3e727cfc38d1f3e) (w 0x1b5c747821d0d0e 0x29c16a4ff58db2 0x24543e0886a9ff3 0x227444288b3120e)) (q (w 0x15cc7d58ff49ffb 0x151c29983c31f3e 0x20b27cfc38d1fe6 0x13c46d34ff59b1e) (w 0x3ffe1c6846b18f6 0x3d5a79dc1111e75 0xcbc2db85c51f02 0xe341e1854711fe))))) (q (q (q (q (w 0x400e7f98fff1f3e 0x401644985bf01a9 0xf0c7ff90031eea 0x3fcc7cf8547065e) (w 0x29d444e4f75871a 0xf5a53ac0d5112e 0x33a6235810519d2 0x171c53a4fff871a)) (q (w 0xf0c7ba8fff14eb 0xe347f985470a66 0x8ac76f4f759f3e 0x3ffe1bc86fb1dbf) (w 0x3e1a801c5b71b31 0x32fc1c78c6f0292 0xcc1ad822b0446 0x3d5c7d58fff1d2e))) (q (q (w 0x11ac08f856d2006 0x3fcc2a38f750aba 0xf0c1978f9f071a 0x26f43668cb686b7) (w 0x1a9c412881f0fae 0x3f127c3cf911e6e 0xdf42108cbf0732 0x12544168da706f2)) (q (w 0xd6c2c18031090e 0x14cc19783c31f0e 0x3fcc2a38e9709aa 0x47c2ae8f9f071a) (w 0x17046cc435b9eea 0xf0c53a8d989eeb 0x3fcc2a3846b0a66 0xd6e1ad838d1f3e)))) (q (q (q (w 0x11ac53acc7b09e1 0x3f640194f87871a 0x47c290856d1f3f 0x3e1e1ad838d1f0e) (w 0x241c48c894d10d5 0x3e8a4a6c89d110a 0x88c10e86870b1a 0x38e479d4fab8c7e)) (q (w 0x399c7d58f3b86e6 0x32fa7d5c63f1312 0x3a5c5db8fab0dde 0xeec1ed84d50a8e) (w 0x3e1c2358c7b0c7e 0xd6c674841d0842 0xca47c24fab871a 0x3fce5db80329f0b))) (q (q (w 0x3fcc801c6510065 0x401e1b8836f1fe7 0x3cea804c04b0019 0x151c38086db0456) (w 0x22c292804a9e77 0xdcc0578fd9001a 0xbf47fe500b825a 0x46c08b90089ffb)) (q (w 0x1b6c34a900b201b 0x14c2805c5490b1a 0xdcc807c1170bc6 0x401c79d900b0456) (w 0xd8c1b08ff29e77 0x11ac63d8fab1e76 0x135420e84211f0e 0xd6c6748f8507a2))))))) (q (q (q (q (q (q (w 0x3b647ff4f3b871a 0x3b665db858d201a 0x3eae7ff858d2019 0x19047d5835d0065) (w 0x3e9a320ced90c86 0xdd474b8cbf0722 0x190c807837c8723 0x151c2e086410722)) (q (w 0x23fc3a48f8a8723 0x19046d188988c83 0x14cc197858511fa 0x163480446418a8e) (w 0x3cec1c886408e93 0x10747c284d507a2 0x31ec1e18ce90842 0x3e1c1ad838d08d6))) (q (q (w 0x32fc73383728723 0x47c36b86d90ae6 0x12c03b882c8c83 0x1704320837d001a) (w 0x3fb2320c11f0b1a 0x69c7bf4ce9823e 0x4fc0f682870516 0x161424a85e90096)) (q (w 0x33a42c1837d001a 0xf5c210841d0c82 0x13542918f8708d6 0x3fc474b858d0a8e) (w 0xe442908fd9023e 0xa2e1dd835b071a 0x1a9a1adc22b0db5 0x227a1becb071f92)))) (q (q (q (w 0x111c1ca439181aa 0x29a41c646418012 0x3b662b784f099d3 0x3e9279dcf731021) (w 0x1a4a7b9c5c505ae 0x3e1e7c88f8592d2 0x2eda7d2c0cb12ad 0xcc5dbc5730ca2)) (q (w 0xdac7b98f9d1f4f 0xda476c836d06b2 0x31ec1eb8421083a 0x135423585330786) (w 0x15241b6812d0a8e 0xe34674828b06b2 0x3b644cc86da9ee7 0x318c2784fab8ade))) (q (q (w 0x13da7f9c3671f93 0x3fcc1bd811b023e 0x3a8422285e889ef 0xd9c7fb4fff8066) (w 0x47c3a48ffaa00f 0x401c1bd811b0192 0xa2c37d8edf09ee 0x33a42a384d50a92)) (q (w 0x10742108c7b1ee6 0x401e1c6846b07ae 0x402e7ab8f3b17f1 0x3e3e0e5858d1f1d) (w 0x93416f8f512016 0x16dc8038353062e 0x11ac19783c307ae 0x151c7b98e970516))))) (q (q (q (q (w 0x3e72803c38d19d2 0x402e1e185cb0b0a 0x402a806cf4105ed 0x33a42998547200e) (w 0x47c7fd5007871a 0x402e2e283d69ff7 0xd9c1b28ff31fed 0x29dc7954ff38a92)) (q (w 0x13c27abcf911eae 0x13dc1158bf10a42 0x2c2448e44f79d2e 0x26f47c58ff7922e) (w 0x403e408880f1416 0x403c7e986931b3d 0x12c0458bb5052e 0x2fc4006812d0a4a))) (q (q (w 0x14cc7ab802d0456 0x3248044d9f865e 0x13dc6cf837b0236 0xcbc7f98f570b1a) (w 0x151c74b85490a66 0x29dc4178f5889ef 0x367e7c88f931316 0x367c0e5858d2019)) (q (w 0xd4c2a38533065e 0x16fc27b8e97062e 0xf0c63d83d70842 0x401c80584d50516) (w 0xe346748f7308d6 0x33a624b803289ef 0x1a4c6cfc29f10f5 0x3d661b58fec9eaf)))) (q (q (q (w 0x13da7b9ced91241 0xd9419d44f78776 0x88c10e82008677 0x3f4e2e083d69f27) (w 0x24727f9ca771ea1 0x262c4178f8b14ee 0x3fca4c5cf91065e 0x16ec7c8898b06d2)) (q (w 0xf6c1eb85470b8e 0xa2c16f85330786 0xe3423584f71fa6 0xdac1b68fa69317) (w 0x125451b800c94ef 0x28de2f4822b1fc6 0x3d447a68af91f15 0x3f8e1b280329e9b))) (q (q (w 0xbdc17d8ee71e99 0x163451b84450a4a 0x171c2dd81cb14ee 0xf5c2a38e97083a) (w 0xcbc1e18c7b07b6 0x3f4c14582df0a66 0x262c1c6846b09ee 0x18bc485428b8776)) (q (w 0x1884480438d9206 0x2d921c6c38d0c4a 0x369a27bc6ab14fa 0x262e2db86451702) (w 0x14a451bc56f1b4d 0x29de08283d708d6 0x193436e867f0459 0x163c0a38033028a)))))) (q (q (q (q (q (w 0x262c6a085750ae6 0xbc5a1498b8516 0x25325b2c5291fb6 0x221445982a90662) (w 0x253644e891910d6 0x29a27a6c2470d0d 0xcdc4594ff38a8e 0x352c47b5007913a)) (q (w 0x11ac294500f91ea 0x226a808c10507ae 0x164a7c0c0d51f02 0x2f4c44b4be597ca) (w 0x40567c088fea027 0x247465b892d14f9 0x2d942998f811222 0x40442e283c31c4a))) (q (q (w 0xd148094cb79316 0xd144424be597ca 0xffc27a5013913a 0x39b42dc8da70ada) (w 0xf640118e7f1c5a 0x322dcc10507ae 0x202c73fc033190a 0x405280bc56d0ae2)) (q (w 0x32dc4c585b90b8a 0x262e0c182948b73 0x404c4088a0b17c9 0x2f321eec3dd0d26) (w 0x246444185f31e86 0xa3a5f2c89b121a 0x2d9419440898112 0x16a414a4cb78a52)))) (q (q (q (w 0x404e0238c4c9e87 0xf64297802317aa 0x3fcc65b810507ae 0x13d449050158b72) (w 0x4647be50199c5a 0x407678a8c4d2037 0x406280fce2d09e9 0xca429780230826)) (q (w 0x405480cd01d07b6 0x16e62dc8ff3196e 0x18402f82dd1cfd 0x405601183db09b6) (w 0x14bc1108e2d0529 0x408619480330bd2 0x3df429785e71f45 0x40841ea84db004e))) (q (q (w 0x17144a1858d202a 0x18fc36e8d3514ee 0xa2c2dc8d410aea 0x405602f800c9f47) (w 0x408601183db09b6 0x408467982d71fe9 0x104c76c84210b1a 0x15d453b85c51f46)) (q (w 0x29de14585b91a82 0x3e8e295804712a9 0x9fc198880110ad 0x1bbc36e4e3d9c7a) (w 0x16e431f828b14ee 0x14845f8803294ef 0xa2c6a04ff58aea 0x18fc5348e971fea))))) (q (q (q (q (w 0x31ec1eb841d176e 0x29de2dc8a7708d6 0x14ba7fac5850b9d 0x13d2810c5292036) (w 0x405401350239936 0x409e5fd8a0ca04b 0x32814ca771cd9 0x3c2614a828d1e12)) (q (w 0x136a815c0c712a9 0x117c1ec902da042 0x40a6814900b0b8a 0x160a817c4450065) (w 0x16340e984f50062 0x40c62f48bd50092 0x13d4819c0450019 0x40de18282e6a06b))) (q (q (w 0x215471f82b51ea5 0x11ac80580d51136 0x29de1e18a772052 0x40c26a8c63f1aa1) (w 0x94294852f18f2 0x3fcc1ed83290046 0x222419e886e9ea7 0x40c602e882ca053)) (q (w 0x31342c69035001a 0x35446e686711ea6 0x104c1458a771fe6 0x31322dcc5b91fea) (w 0x171422f83d92042 0x29dc7f985b92016 0x17442098f728b73 0x136c2ba8f7c8ba3)))) (q (q (q (w 0x3e7253bcb651e2a 0x174453b8d518a66 0xf722e8c5b90786 0x3d0c47f8be517ee) (w 0x14a4297855d1c5a 0x29a41ed83290046 0x2d0a1eec5cb0786 0x406c26d4a77891e)) (q (w 0x2d965b28be59e2a 0x17441ee8f439aa2 0xf762dc828b0786 0x2f522e8cf6511fd) (w 0x16fc294852f1586 0xf6c1ec83290046 0xaac12183a89ea7 0xe8a155c29717c6))) (q (q (w 0xf244574f658486 0x3d4a7b9c8ab1166 0xf0c1ee8d5116ca 0x29dc29443dd8b72) (w 0xb1c7d84d518dc6 0x3d4e0bc828d052a 0x3fd62c9892d1be1 0x172a7a9cf530065)) (q (w 0x40e61ee85b90b0a 0x3281dcfa309b5 0x178c2988033018e 0x2edc37186530b1a) (w 0x2c245838898a07b 0x40f2584ca0b13aa 0x172420e84130516 0x40f62dc83dd0b0a)))))))))) (q (q (q (q (q (w 0x4b2330c02d0cc1 0x40fe05380ab059a 0xcc0d3817910f5 0x14c41d1844503f6) (w 0x3dcc716810f0492 0xa7c15880ab176a 0x2c244088693052e 0x23f437c88ff105a)) (q (w 0x135474b84f11236 0xf0c81d85330a92 0x389420984210516 0x40e42c2903d0b92) (w 0x2552087c5b907ba 0x40f64168f739d3e 0x17242098ed91242 0x41062dc83dd0b0a))) (q (q (w 0xcc821c65317e1 0x411e74b90458a42 0x3b6449085752082 0x43c209841d176e) (w 0x16e41ee85850b92 0x17a401881d2976f 0x13d45e385832083 0x31e47168bd5000e)) (q (w 0xca401180250a5e 0x40d2824ca6907b6 0x5640d3504b8b1a 0x20445058ff6a09b) (w 0x1e41558693141a 0x347da861d0096 0x1484291858d17e2 0x412c26d85491d2e)))) (q (q (q (w 0x41242ae828b0786 0x16142b680330826 0x22545e6887c8557 0x22045e688989f6b) (w 0xaaa7dacfb50c4a 0x43c5db891b0df2 0xf7481c85850b92 0x20bc5e642ab8b72)) (q (w 0x368c58488991102 0x12c47f882d00ee 0x157426d85330a46 0x135481046f991fa) (w 0x11142c6800d0df2 0x41241e182ab0b06 0x1724209810f176e 0xaae2dc83dd0b0a))) (q (q (w 0x20b237cd03109b5 0x4642c6800d1bfe 0x41241558571023a 0x1724209810f176e) (w 0x43e1ee85b90b0a 0xaae14f82b71071 0x2d0c8108c4d1241 0x3fcc65b85730ade)) (q (w 0x40141ec43dd821e 0x43c7f98b6507ba 0xf7480c85c887bb 0x43c7f98cb70b72) (w 0x228a584c58507bb 0x3f7c8244bb78662 0x3fde7f983290a52 0x3da437f856f2079))))) (q (q (q (q (w 0x3fdc1ea86bb1fb6 0x16e458485c90826 0xf761ee810f1fe6 0x1a4a584c58d2065) (w 0x15d47d1497992f2 0xca4626802f1686 0x43c7f983dd18f2 0x1b0c4e586bb0dfe)) (q (w 0xbc63c8b430882 0x43c7f985b907ba 0xf765db8874821f 0x2d0c53b85730dc1) (w 0x306060800c8b73 0x2ede47b895911e9 0x22225d7c0e9175d 0x8340de4f69861a))) (q (q (w 0x69a7d1c2e705ca 0x22f216cc01905b2 0x2d0a7fbc8f51482 0x4016295852f0ae6) (w 0x80280cce070525 0x18426d5031847e 0x412658d8892a073 0x3ed4364504b9152)) (q (w 0x31a663488d6a09f 0x22aa828c33d1111 0x227a829c895066e 0x1240064c6798ce) (w 0x415e04a8896a0ab 0x229282cc0951131 0x17bc3334c299852 0x417624883fea0b7)))) (q (q (q (w 0x27414a505f89e6 0x306c58d5061851a 0x1ee03d80329837 0x3b645c0849307fd) (w 0xc1453d8888a0c7 0x59c5b050658d56 0x419e27e88a496c3 0x41a644684fd111d)) (q (w 0x22ca72bce5709e1 0x308446d4ffd9ffa 0x218470088a89843 0x27143e3506b91fa) (w 0x21ac45989c582aa 0x41ae83588f8a0db 0x41be42d8e011145 0x4aa835d06b1125))) (q (q (w 0x94c1d183a705a2 0x1b7c36e832b0aea 0x17042e3906b0dda 0xf6c1ec8023004a) (w 0x20ea129c28b021e 0x41ae447832b8a06 0x16e4838c6530065 0x222a2dcc4db2042)) (w 0x140c423506ba0d6 0x273283ac8db20e7 0x350436e85750ae6 0x10778dd6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(15,224855228514332),(21,222656339492894),(33,126033542186047456325828627),(41,11363757330147246841881),(53,93696436745360302324047897),(56,1396163717603188767),(57,421968579764885573702909716409178833223698),(58,873787398823288983),(61,927842140230459543),(68,64684541940893617830953106),(74,11275329595),(80,990909026815647881),(91,27505866598602031528951835),(96,986394981894955163),(106,17047027771),(109,11806208975238511067165),(124,990909029164474520),(126,210015244001311),(127,1148547112294277310),(130,13624737989),(131,4575256438428876070953),(135,74962108728768922662748346),(151,60755606814114671471345814),(153,195720317820963),(157,120960574906568),(159,102266259726501),(161,5050889501158213557734320394002586),(166,107598382784731776127565842),(168,1387144422713827369),(169,3992318001811002084079546990054010034137038866),(176,228706942304350),(192,1040435979809480854),(199,792319406472862316645365112869),(200,122608164495519),(204,574467049787519346391219757221),(207,7674750865952830988453),(208,139103053717676),(209,101716705083529),(218,856686849419560108617013616683),(237,1342104578082299938),(238,1342130966160039973),(239,114859537981652103437107245),(240,96725429056287803458338861),(241,819742003801809045),(242,15495837047792538730552),(245,11806407135271785529389),(257,1139547610761666747),(259,6491123774564741343056225133461536),(260,8670969634721742938284),(263,1612349146650714147),(265,108209781791902498289950756),(267,126941269622481847776002086),(268,131954281685163),(284,4612194981814022365225),(297,5172638442046196316171448043978938),(325,1062977619862528191),(341,100065759666233),(350,136904768413865),(364,5030532815756483166320362922475672),(384,1387141124581597225),(385,1387159816480686109),(387,1387141124581466137),(388,1387144423116480532),(396,112163139592379),(403,138551351550138),(404,14228742341),(405,837753099413692474),(413,579413671530262612657850040474),(419,1720444884227678255),(422,115463853326510728799469599),(423,23576414949485369715179550),(424,855785096552456355),(429,1153061707239121071),(442,1144019871287689398),(443,14429970591),(446,14020606488585171869788),(448,121508518387863),(452,23958855736),(453,1153058406758080701),(454,1080992568865448047),(456,139650460352638),(458,67103537435891880705867922),(462,1157531219791372454),(484,69827377897575),(494,7822284278442500808763),(518,27985068067),(519,25502392365),(531,3481963),(554,382843903960907794),(570,1657386792527847503),(571,28253503523),(600,216059739791394),(601,229253879095315),(607,123313754401981196552126482),(612,107605761522903003450196004),(613,59379131383858),(630,8458651263486426340319734364782633),(635,14020579443897663463516),(640,14362935417),(642,14362542201),(646,131949919068267),(655,57491017589530227767376192838092308498),(671,6288116494234483464275679225823288),(672,1711436583582269469),(673,3431499767861028945948),(681,138553297944788),(683,1144046262788374758),(691,1720444883556819023),(692,14093884489945752018975),(693,36573511330087238292062238),(701,139652943790294),(703,1144036915261587631),(728,140203236450487),(732,348491517717447285866527070230711226548382),(744,139654084739197),(763,23891632173),(775,139104395894977),(777,138554573168874),(778,563012083210747952),(800,71032583252144118314819770),(812,112161730027669),(813,8523309097),(816,9372026984762097385631),(821,61150653938433338584776392245705539624),(827,1148557009912471767),(839,28991701042),(848,1121528813937238169),(892,1117013668229980307),(897,213859441066002),(898,213859441205282),(899,216058464321554),(900,167680623869980),(901,218257487577106),(902,25389877335262724433813522),(903,222655534088210),(904,220457182003228),(905,224855362748446),(906,4612194985665668808784),(907,572015983461122086),(908,3481897),(909,3547457),(910,1459212463790161989),(911,117268608732015344549535753),(913,3252489),(914,3285257),(915,213310356422684),(916,216059135492124),(917,217708402933788),(918,1004406083547381919),(919,222656205258780),(920,15237235807957752774691),(921,213860246470686),(922,1148521271623344298),(923,217708537167902),(924,15975105570906134839331),(925,28454830130),(926,3505286745255513014302),(927,28253503538),(929,222854595620511116751668420626),(931,63144699026110621330755484294800957490),(932,1058452575395954836),(933,3219739),(934,11806425149670295035945),(936,128651384184935),(938,3547451),(939,3383643),(940,3416379),(942,3252519),(944,24785045562638677458583560),(945,2924841),(946,3449129),(947,8523395679380267319446),(948,3547433),(949,22971730602180279628218396),(950,3219755),(953,3416411),(956,3285297),(959,20737630264),(960,3449141),(961,169882130669609),(962,3547445),(963,767561210961707746907247755289),(965,3449143),(967,3547447),(968,3383611),(969,27985068082),(970,136905372786872),(971,3219787),(972,631421661544606689548570247354),(974,855787295844180133),(975,1139516821147672730),(976,1896048432230318100),(978,1067474072261599404),(979,1148557009375559900),(980,1711436585126035521),(981,1630372891680661546),(982,3219781),(985,3252551),(987,181974275031068),(988,11474167581912007639088),(990,508965587268288553),(991,13171484235866900537385),(992,34155954726159423440871465),(993,3449173),(994,96718677764131257345040425),(995,169329153237033),(996,69786640229296210093364611846129541170),(997,114912791191752),(998,66527701696548),(999,136904701452472),(1000,131957100691567),(1002,27985281060),(1003,3449189),(1004,3481957),(1006,3023207),(1008,197370860912702),(1009,572013783833763913),(1011,2535573579910046747373194021666866),(1012,3416427),(1014,1396163717401862169),(1017,37480832969676653955743772),(1018,8670974137771211972808),(1020,195727835439212),(1023,3481969),(1024,1387177408666730537),(1025,140204444623017),(1026,11364329362076781052028),(1027,4612172440176251256852),(1028,563012079788163113),(1029,968378385838825619),(1030,14295793821),(1033,207266331328604),(1034,1135026967160651972),(1037,819747501359243321),(1038,128658296414319),(1040,229256563884092),(1041,1004420376862843026),(1045,38387564223372722646269993),(1046,16644751512),(1142,25233924137),(1144,38386272807148185243189276),(1165,9372081032906099441784),(1167,14362288213),(1168,16644751572),(1169,105565331071033),(1170,1040440928081731734),(1171,118210789040281),(1172,66525956866098),(1173,544980639251095602),(1174,3121509),(1175,1387175210046152740),(1176,215509513912350),(1177,2877989338365145890834),(1178,31132717844420014532444178),(1179,14228717637),(1180,127008492937417),(1181,208915598770241),(1182,208915598811201),(1183,1720444884026351671),(1184,1148538865957069002),(1185,1148547112361484495),(1186,139104127639708),(1187,185272944148510),(1188,23892107372),(1189,3383607),(1190,623996741687014832859635843196),(1191,4464575970687949660201),(1192,28253716521),(1193,66524480462884),(1194,15772172434),(1195,1925266),(1196,1612350796187099174),(1197,2878034374362090684444),(1198,1139541013624758459),(1199,139103053766828),(1200,136354341748934),(1201,93695551328666912121307177),(1202,93694961032856553415655449),(1203,486438793239928882),(1204,25300926532),(1205,999920078253678739),(1206,8117553784117240520858),(1207,995399983804162202),(1208,1148548761293119647),(1209,3481959),(1210,2941239),(1211,10201243669),(1212,544968544019169300),(1213,136352328237113),(1214,1148557009375576286),(1215,1148557009375445199),(1216,140201558532283),(1217,9445872496855834173626),(1218,2941225),(1219,7859249834636969795720),(1220,1148554810352320734),(1221,1040435979809579158),(1222,3383659),(1223,3121515),(1224,563010433742094401),(1225,1630371791967707210),(1226,132507192058014),(1227,1630365194897940522),(1228,131404995747998),(1229,140204444623079),(1230,195718774595620),(1231,3383655),(1232,463909248217456660),(1233,1387177408666730532),(1234,127008023060630),(1235,12766142246207812681802),(1236,4685954936513512489010),(1237,140754200043703),(1238,1148557009039884481),(1239,1342104577746755623),(1240,1153058409375342775),(1241,1139547610493231287),(1242,25300598820),(1243,1148538315932745878),(1244,4464621033075992297528),(1245,24093073464),(1246,3383679),(1247,1697926884815806523),(1248,4686017992406457630776),(1249,2924853),(1250,37387757903913),(1251,139104932602040),(1252,544966344593145876),(1253,139101912703165),(1254,1148550412171329694),(1255,986406529182982294),(1256,4058747614811979849778),(1257,2548021),(1258,3416445),(1259,3121529),(1260,59377990459433),(1261,1153061708514517182),(1262,1153058409308233897),(1263,1058467972921286810),(1264,1058466323385409690),(1265,20737310770),(1266,544996034964029478),(1267,1724940787072729136),(1268,8191259697812104462400),(1269,195721459277860),(1270,16644636824),(1271,210015244378174),(1272,28253823032),(1273,544992184458739750),(1274,4612100385331395092502),(1275,25703686200),(1276,572023680512041015),(1277,4686017981958547005481),(1278,3449209),(1279,1004420374849577106),(1280,120960574922953),(1281,140754200436937),(1282,1153060607727730907),(1283,136904768495785),(1284,139104396091548),(1285,3416421),(1286,572023680512278584),(1287,3416373),(1288,2629941),(1289,108206535606375260678373479),(1290,140754200436967),(1291,113262516822174),(1292,1153061707843354831),(1293,1153061707843297487),(1294,1148521271623344282),(1295,869297544769233046),(1296,1612358493171146790),(1297,1612358493171146822),(1298,3121461),(1299,27649409060),(1300,4612100382582213328932),(1301,4612100385330992283668),(1302,3137893),(1303,1720444883556876367),(1304,986392784549527699),(1305,208915598811228),(1306,1035941177416278213),(1307,1148554259388391624),(1308,1414199006632304666),(1309,58337681405931764070031520),(1310,208915598811195),(1311,1711436585461358651),(1312,1612349146651091017),(1313,77682855991273379860054185),(1314,495455339551440964),(1315,1720444882952658999),(1316,2924855),(1317,1607818056078491668),(1318,230905831366721),(1319,230905831325788),(1320,1148554810352296158),(1321,3137917),(1322,210564866211932),(1323,17181909049),(1324,27918278712),(1325,140204444549313),(1326,14093884488297558319159),(1327,1153061707239137463),(1328,77380661380308926490812592),(1329,1153060608667246785),(1330,1153060607593291933),(1331,139104395944129),(1332,121510263562434),(1333,1153061707239186625),(1334,9445872496305608679618),(1335,70126220762173494508462216),(1336,1139543212782493909),(1337,1153060609002741948),(1338,1049460773398085829),(1339,131407344656581),(1340,11363577191111565131801),(1341,208915598639169),(1342,208915598762076),(1343,1603350194404630601),(1344,196823789453415),(1345,1441187618846335008),(1346,1387139474307440660),(1347,208915598762049),(1348,1396149973103861782),(1349,195728774144068),(1350,208915598762044),(1351,195720251088973),(1352,1612345296145539113),(1353,11437274092114985500694),(1354,767549120891854861372280422425),(1355,1751948089373245458),(1356,195721458982985),(1357,1612358492768493606),(1358,4169256928722958090281),(1359,196271215042620),(1360,28253716516),(1361,68727060791337),(1362,1612358492768493638),(1363,13208440772759500021833),(1364,59379131236388),(1365,1148557009375559868),(1366,70730351788226115544826010),(1367,8121057321),(1368,1121496923871953046),(1369,140754602934383),(1370,210019539738718),(1371,1720444884228071518),(1372,1387212592837443620),(1373,13577312605488510672937),(1374,1144036915529965726),(1375,936859236566106183),(1376,1387141674337378324),(1377,15705358483),(1378,27716632626),(1379,1414166021283471386),(1380,1612349146650828835),(1381,7932924203346387214472),(1382,7932969247039242313864),(1383,13135468935899433549860),(1384,3449191),(1385,3137895),(1386,4058747612061388652585),(1387,1612349146650828841),(1388,11363577186163091603481),(1389,23892697156),(1390,230905965559902),(1391,1720444884228038750),(1392,1076489516310028442),(1393,23891640361),(1394,1878118146360360996),(1395,140754467790909),(1396,1387144423384997924),(1397,1612350796187099206),(1398,1387141674337452073),(1399,9187446923243293974664),(1400,25569468472),(1401,563016480049299512),(1402,563016481123303480),(1403,209465488818270),(1404,210564866080828),(1405,905332385880088645),(1406,1715904447135498276),(1407,4612100382582213328937),(1408,3121511),(1409,563016481458847800),(1410,25233924161),(1411,208915598639163),(1412,129205636620437),(1413,93699942342810496584310834),(1414,563016480049340472),(1415,563010433741979690),(1416,1139547059999432918),(1417,70730351788226115544768659),(1418,1711436585461702748),(1419,1148557008100139191),(1420,195720653922345),(1421,1720444884026400827),(1422,4685981961960171487302),(1423,4685981958111276613694),(1424,1148557009375518942),(1425,14899929159),(1426,855787295843999891),(1427,1058457525614502042),(1428,70730351788226115544473747),(1429,14056698238133592277014),(1430,1058467972920991898),(1431,136905372786881),(1432,4686035995257544826902),(1433,140204444229816),(1434,631421359313030172756741046430),(1435,1148557009912447198),(1436,1387141674538827812),(1437,16644735063),(1438,9372081032905696280702),(1439,77078319276470424458477755),(1440,1139543212782231701),(1441,128656686538949),(1442,486421748863352873),(1443,1153061706769350815),(1444,9445881501855595815086),(1445,9445881501855595847854),(1446,1148531167630712990),(1447,12483739699),(1448,1148540514956066990),(1449,1148544913539522743),(1450,122060220653727),(1451,1153061708312830127),(1452,1153061708514156719),(1453,140204444623080),(1454,6288170956947120013103123057229862),(1455,11437274092115052650534),(1456,11437445232199628939305),(1457,130306155331784),(1458,8634067138824910708922),(1459,112712828297402),(1460,121506840690840),(1461,209465354625065),(1462,1153060607526346938),(1463,131957302050973),(1464,14094177263506634293307),(1465,14094177263506634424379),(1466,11585127268431583174682),(1467,1040435979876753577),(1468,981901272838471763),(1469,1153058407294894249),(1470,10805797016),(1471,136902688047273),(1472,1148548761561784510),(1473,14430027871),(1474,118210990465174),(1475,1058450378654703779),(1476,1720444883825385566),(1477,210564866211900),(1478,8560226109437798326425),(1479,7416419872882147139734),(1480,855787295844130979),(1481,1400997),(1482,14228349077),(1483,9187383865151929393302),(1484,11437661400033671921702),(1485,136905372475561),(1486,1711436585461702716),(1487,1139539913106489500),(1488,11363757330148186365977),(1489,1040449724778659998),(1490,208915598639133),(1491,1067481766225600674),(1492,1058450378654703789),(1493,132507057873052),(1494,9187518994583979081924),(1495,9445602264933326889115),(1496,3088747),(1497,1896048432230318116),(1498,7416419872882147139732),(1499,1612417324895051814),(1500,136904701313193),(1501,37783101291024319775170601),(1502,9445818463007429746864),(1503,77378373745326615895974041),(1504,1058467972988494031),(1505,1135019818925662364),(1506,1135028616360886461),(1507,9372026984762097524950),(1508,1153058407294771353),(1509,13208377722364716834889),(1510,1720444882952609847),(1511,131957099831405),(1512,14094177265709348806750),(1513,195721459228740),(1514,1004404981955256466),(1515,13355951675504417628234),(1516,7637816842660053696670),(1517,13135225823437870047300),(1518,864791192536604731),(1519,1035950524204638402),(1520,1004420376862851223),(1521,122606352302232),(1522,70730388686225010020884666),(1523,13355951675504417628202),(1524,118208372850834),(1525,1044957722989633672),(1526,140202699579566),(1527,968391030960472212),(1528,8781713157803979694253),(1529,11437260581316170539046),(1530,139652608213087),(1531,100066833408057),(1532,206720401211513),(1533,105564391546937),(1534,1040449724442943639),(1535,181973603860498),(1536,25703366706),(1537,4685896378171135549490),(1538,140754200043673),(1539,11437553315291949621270),(1540,1139541013624791229),(1541,1153060608600137921),(1542,27985068091),(1543,3501636242490319922691048914559338661837996060),(1544,1153060608600088769),(1545,136905372803174),(1546,140754200355017),(1547,140754199961753),(1548,32038969397195177791340562),(1549,1445725306756800571),(1550,1153058406085951512),(1551,1153058409979633848),(1552,14363033800),(1553,9187379370342488735798),(1554,13208440772759499759657),(1555,968378385838825625),(1556,963886881375723584),(1557,11363487115820214403092),(1558,31132717844412317951049746),(1559,229254281846834),(1560,122060220588185),(1561,1878118146360361001),(1562,206721072300153),(1563,218259165700130),(1564,213860716535842),(1565,14899929111),(1566,14429184023),(1567,1607815856652582932),(1568,170978420678697),(1569,1387175209643384873),(1570,131956831412335),(1571,209465488687166),(1572,195721458720809),(1573,2988723862498156314652),(1574,139102919499924),(1575,92367366332475),(1576,195720318058537),(1577,128657827389637),(1578,1153060608599883932),(1579,6166585413865649138679527527186440),(1580,10921224623563372568612),(1581,11363577191111296696349),(1582,1387155418434175005),(1583,231453036814386),(1584,1153060607526183069),(1585,1004423127856693406),(1586,1040449724912951449),(1587,9371810782839703584831),(1588,1144031967324389459),(1589,125736217911864370571698226),(1590,102266125508775),(1591,77682376290325531360313508),(1592,131957099847791),(1593,563000534916071465),(1594,4169446102448839639090),(1595,122060220342326),(1596,120960977551519),(1597,128106796474565),(1598,413832544966538669154628069132443368849432),(1599,140754198929449),(1600,10403119253),(1601,1720444884228071486),(1602,855785096552505507),(1603,1603343596932210761),(1604,8855482102657811251336),(1605,990912328101986453),(1606,122606218018963),(1607,1720444882952659003),(1608,1925222),(1609,11806488226453558616105),(1610,120960574513304),(1611,999920078253891736),(1612,14462634706242028232770),(1613,1058464122952671383),(1614,1612380484343308391),(1615,1121523314298724505),(1616,229254282010674),(1617,115158116990236365293019186),(1618,1715904447135498260),(1619,231451560206377),(1620,136905372541112),(1621,563000534916071460),(1622,563000535318749225),(1623,1715933587817988176),(1624,104466155413658),(1625,1607854893543809118),(1626,572019282264440900),(1627,8634076146574323916986),(1628,1067458677488173212),(1629,14056698240332883968026),(1630,14056842373115293614154),(1631,77380144857966262831554733),(1632,85772108750997),(1633,12765570287955625025562),(1634,14765695045),(1635,8486506694834220736662),(1636,8560194582591139291289),(1637,15532721500153400557593),(1638,1387141674337247251),(1639,9187518980837935972488),(1640,1765463285496799278),(1641,15503736978),(1642,1892498),(1643,100065961246871),(1644,140204444229785),(1645,228705801396262),(1646,14295793757),(1647,28714792440736857998065692),(1648,20871528498),(1649,231453305266226),(1650,25569361988),(1651,1035945575865442501),(1652,71939277558298949392384158),(1653,1153060607526346949),(1654,9445872493556225515707),(1655,31133049908326391303356434),(1656,23891640365),(1657,122608432717980),(1658,120960977592474),(1659,25569148978),(1660,3136257265096450080786),(1661,1148554809076883643),(1662,7084378472408079827080),(1663,4169450585156403822633),(1664,140754199847065),(1665,93696436785893249061896230),(1666,1387144423116521517),(1667,869295345141883030),(1668,8228117153318710812828),(1669,34156102471260893316792361),(1670,1139516821349032106),(1671,1148538865957027999),(1672,13245014476742516326422),(1673,12175256455500821782597),(1674,1711436585125912645),(1675,1121528811856863416),(1676,1873557925038317609),(1677,115457101651563058035015710),(1678,11806479192865823457328),(1679,38388006868658304236134462),(1680,14130777986338031853609),(1681,1148547110146531482),(1682,9372022455321329320094),(1683,1612349146651156559),(1684,67405547480326508163293320),(1685,1058450378587496602),(1686,1148521271623278762),(1687,1711436583985127484),(1688,11806208974138999431207),(1689,1387141674337361955),(1690,1148550412104114359),(1691,27985068051),(1692,1076486766054400162),(1693,8486331036854419472534),(1694,7932969249239876427929),(1695,968380035307593881),(1696,1148550411768807614),(1697,9335174024611331842232),(1698,1148557009375445182),(1699,1720444882751512638),(1700,314460346836166942910618894364),(1701,1720444883825385534),(1702,14093884491596361850967),(1703,117658147291287),(1704,77077655076579184211435710),(1705,1153058409979240617),(1706,169328549060628),(1707,1040437629345521833),(1708,58337681405931764137042069),(1709,126457461932231),(1710,851282594758877330),(1711,981897982089142466),(1712,1720444884026613847),(1713,130305551278274),(1714,995399983804268701),(1715,34155032438498081972142108),(1716,633902377031177381451582865554),(1717,103914050592914),(1718,1396151622773956646),(1719,544997684500004920),(1720,8523364146486831153298),(1721,1148554809680863401),(1722,1153061708312879279),(1723,1153061707843117231),(1724,1148557008704118959),(1725,1153061707239137439),(1726,28253388836),(1727,1153060609002799291),(1728,130306960498860),(1729,1148547112495440047),(1730,886441843551989962457528729658),(1731,1630365194897940554),(1732,77380144857966264442167465),(1733,126458200178887),(1734,70126184003807081819349128),(1735,64684320570944889677881480),(1736,70126220757666046120501384),(1737,26297162121900239830269977),(1738,15906439365),(1739,486421748796244009),(1740,13691846853),(1741,990912328102273171),(1742,14228750533),(1743,12214804537),(1744,1387212592837328916),(1745,68727060791364),(1746,11363757335096391516180),(1747,16644751560),(1748,195721459228708),(1749,986391685037899923),(1750,4169459615448154292292),(1751,508965588677738564),(1752,869297544769233062),(1753,126457663258823),(1754,1058467972988494019),(1755,1711436585125814331),(1756,1720444883556638767),(1757,11363577188362517512217),(1758,25569361961),(1759,68726725025833),(1760,136904768413849),(1761,4686035996357056454697),(1762,1711436583582310429),(1763,1769983379275210796),(1764,11363757335096391557140),(1765,96717496956336108619628573),(1766,1153060609002922204),(1767,17046134825),(1768,572017632728301606),(1769,4685968447310448222249),(1770,1747458785142210588),(1771,206716306726953),(1772,1720444882952658975),(1773,11216124833512066236456),(1774,136905372541121),(1775,4685981958111276548134),(1776,107212853936277),(1777,1720571878760570927),(1778,11400367093168751435814),(1779,1396146674501730326),(1780,120960574890179),(1781,1153061708312879291),(1782,1148550411902787771),(1783,999920077985456275),(1784,208915598770235),(1785,11363577188362450518041),(1786,4612172439626495442964),(1787,89620667891861),(1788,1148520721666203814),(1789,229253677801527),(1790,1153060607593291963),(1791,959351393294139539),(1792,563012080190840873),(1793,1044948926493917320),(1794,122060220588191),(1795,131405465313438),(1796,72845197051658138817970329),(1797,70125113957525223174865049),(1798,72543445248124793991643186),(1799,1153061707239186583),(1800,8560244123836442230920),(1801,369330907532116009),(1802,8855513644349823500479),(1803,1153061708111528111),(1804,1153061708111732943),(1805,1153061708111470767),(1806,1076482920313839767),(1807,1135012671898615957),(1808,855785096552505513),(1809,122060220391577),(1810,1135029166586626245),(1811,16107839691),(1812,9298239999120672194769),(1813,119860995530845),(1814,102265051635863),(1815,37782916742515490650734617),(1816,1080966173539803194),(1817,1135028616360984749),(1818,574473699359187614264242806980),(1819,8191340768108593004690),(1820,7084410014100092207255),(1821,100066832949305),(1822,51513832294247402198560581687154458646),(1823,102265856147493),(1824,72544035516921254400467002),(1825,563009333223899186),(1826,1053963822665654466),(1827,4058770141606545367113),(1828,4685954936511566110761),(1829,5152326321277028183824546329919556),(1830,108310284869724),(1831,1630414673927848043),(1832,4686036005155968368732),(1833,4685968442363786805298),(1834,4058770141606411051078),(1835,13208868674099338895463),(1836,986406526565646483),(1837,109414797284651491606233195),(1838,571994493996662073095202496662),(1839,14027415752),(1840,860274950338150547),(1841,968380583385489559),(1842,1153061708514443471),(1843,140201558532279),(1844,529899092125799959949621837977),(1845,122060220784841),(1846,17047175336),(1847,1148544913472209071),(1848,963877533245440151),(1849,968378385771577491),(1850,119860459299015),(1851,1139547610694770881),(1852,860289794953273506),(1853,71939794188730202729169068),(1854,633902378027508755604476215468),(1855,62266837902639098355761298),(1856,2292177235513468507785855307759638),(1857,126456052383783),(1858,9372026958915654115383),(1859,130306423758996),(1860,77380661222659848177696918),(1861,973113960970621595033301909522),(1862,1148540515224502446),(1863,140202699612334),(1864,12684927138),(1865,66525956939835),(1866,117108794171540),(1867,121510733455532),(1868,9335137999664885350570),(1869,9408884439712907468966),(1870,1603450795893080109),(1871,120960574496915),(1872,132507192090782),(1873,860282098304696475),(1874,855787295844180131),(1875,626463553862685261213461602450),(1876,1148557009375371451),(1877,120960574849045),(1878,1139522868595875996),(1879,139101912670395),(1880,1153061707843092655),(1881,1139547610694721729),(1882,4612194984013112737833),(1883,140204444623049),(1884,136902688039081),(1885,1139539911093215405),(1886,136901614297225),(1887,19647332235249631397019684),(1888,1040432681274646678),(1889,9445881516148173267102),(1890,626472924255425522336682967227),(1891,1148548761762881719),(1892,631425591512845717163849801911),(1893,9408915964910835785879),(1894,1148544910922014895),(1895,8781690628810659405990),(1896,15503474834),(1897,594281343638898662748470952072),(1898,69823657405488098287272086),(1899,77077839584549566758051999),(1900,140202431144134),(1901,113262651236535),(1902,999917328065290387),(1903,9445818463005819003055),(1904,127008022913175),(1905,869298094726373530),(1906,927846539149631662),(1907,113262516986039),(1908,70730388551099426396192927),(1909,1040449724778561682),(1910,9408879922918737649830),(1911,7010591510958125162646),(1912,631416825582943192566702874774),(1913,117111142940818),(1914,1148531167496429742),(1915,855784546259771542),(1916,60453080175277038141472920),(1917,114857251139427585899315320),(1918,14765695171),(1919,1148557009375183023),(1920,7932969250889076621465),(1921,563009331210444826),(1922,69823399110542519071654035),(1923,508967238213574697),(1924,614076899472205434715196670114),(1925,968358592548864147),(1926,1148544913002537134),(1927,968387181260513431),(1928,14294949957),(1929,1148547113099706558),(1930,1053963273782206618),(1931,633883637795520631962732839068),(1932,633901772826652601057090658480),(1933,72846303896839356083912840),(1934,77378373727311667563667616),(1935,126458267238550),(1936,2974055),(1937,1333101226581344264),(1938,117659959255191),(1939,1139522868595876012),(1940,1603410121479659588),(1941,76171182126824892834717764),(1942,208920095203436),(1943,13208949749344904855720),(1944,1139540462862434491),(1945,10201260117),(1946,14363033752),(1947,76776087785534663959494724),(1948,1117015317832958159),(1949,1697985713654440004),(1950,126452361044081),(1951,76776124715054914449670331),(1952,986394983572717723),(1953,623994323983071168225315602500),(1954,1711499815500619836),(1955,1117024660258422892),(1956,1144031966519296126),(1957,8855473093253559672903),(1958,77380144857966262831554735),(1959,76776087785532468829159482),(1960,76170812957743043880452154),(1961,64685132263725575039074459),(1962,4685954936513512267817),(1963,25234423929),(1964,9408843900718117511326),(1965,1049460773398061253),(1966,1896144097258741828),(1967,68727597785129),(1968,210564597424183),(1969,8117553791814291906722),(1970,77378373754336014710988969),(1971,963886880972759098),(1972,864793391425626170),(1973,1080981572541087827),(1974,7822248233706993107080),(1975,792351145461658703314704711742),(1976,13135216819544397938756),(1977,1058466873006899353),(1978,1121528814004437189),(1979,1878139599186640964),(1980,138554573111423),(1981,1144052856300830844),(1982,102265185853589),(1983,9372081028507381481640),(1984,76776087821563465139814527),(1985,1148531167496462510),(1986,66527701794872),(1987,9298240005711164112952),(1988,544997684500004919),(1989,1720507014486941758),(1990,1693459025222631545),(1991,71335294173757310892351656),(1992,138554573144173),(1993,8707723493685574607012),(1994,999920078253711519),(1995,120960977461407),(1996,1135024767264555132),(1997,529902416745334137754650943538),(1998,1135039063196926020),(1999,71335294254830351528968350),(2000,4169446093652947779625),(2001,6369414459848786694579663816376346),(2002,129207314636955),(2003,77077691956549934269186206),(2004,990909028493410459),(2005,9445881504055223115934),(2006,74962256307206961366515768),(2007,9298212981914779746415),(2008,963857192078999703),(2009,968380584794800279),(2010,945858734049547451274579796062),(2011,140754199961769),(2012,8191322743263917785246),(2013,136905372475575),(2014,8670969634721742831774),(2015,8191345281054807646370),(2016,1117010369627857091),(2017,115461049885357058189426750),(2018,7047480482860056608904),(2019,886437612163975308768954900544),(2020,986406529183105182),(2021,1724948483452756038),(2022,1144031967324995710),(2023,343043842402840009338468825077048245657747),(2024,94909827262544455701856282),(2025,9187564044324349452482),(2026,67405731997299143102152851),(2027,1616862092395864126),(2028,8707921659766834151599),(2029,8191345281055881379998),(2030,959377234770280594),(2031,1148554259388391636),(2032,589330793994158900944882360507),(2033,927846539149631646),(2034,206716306726967),(2035,8670969634721742938274),(2036,139104932602009),(2037,8191345281054606319778),(2038,1148540515224240286),(2039,139104932602039),(2040,14832795845),(2041,1139532216458059970),(2042,68726725050427),(2043,1612415123858505815),(2044,475424894620114737699266658440),(2045,1053962722549948575),(2046,5111761500859396944701738441474107),(2047,72846488553450519318053022),(2048,196279737876572),(2049,1148549312391004318),(2050,9408893440865653530778),(2051,9298023806541174374463),(2052,873787398487720084),(2053,8892380094404589273257),(2054,8080547705979137245346),(2055,1720503715952058430),(2056,999919527222878402),(2057,1139531116543434899),(2058,959373384130732181),(2059,67405695085800446538219703),(2060,72240918636317558076326038),(2061,122608030015637),(2062,626468390267088644108977742010),(2063,968382784019333275),(2064,990912328102264981),(2065,1058464123221196983),(2066,7859231816388424515733),(2067,7084306398868975501406),(2068,7084387493899240202298),(2069,1058466321975730331),(2070,990912328840593594),(2071,1058466322579832990),(2072,71333744647248522018898084),(2073,106663500767381),(2074,968382784556253333),(2075,11585118260681968533530),(2076,120960574529689),(2077,8670969634721743151298),(2078,9150643527433011765442),(2079,51082945752491039426510984),(2080,589330793994100344802803810466),(2081,9408902456310104449197),(2082,5172598827662338803228567936540830),(2083,5172598827662338803228568406573214),(2084,1720477320760639553),(2085,1720480623255085166),(2086,55617081735402543207702664),(2087,115461271246282647860666462),(2088,7084387463658375430199),(2089,8486367067297953923135),(2090,106663500800151),(2091,1053944578661408874),(2092,1080966176425631856),(2093,13577366650333441122352),(2094,1035950523265114306),(2095,8486470657790797430934),(2096,855784545655660693),(2097,77077507489113045598748862),(2098,1711473424000327772),(2099,963875881494421568),(2100,963886880973070394),(2101,963880283903557690),(2102,9298023796645367939131),(2103,64080152745973115186217019),(2104,1148549312391266462),(2105,10201260105),(2106,14362542153),(2107,9408961006405875884222)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2266840,get4 s2266840 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2266840 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ba83cc5f91fe9 0x41e683c8867138a 0x27ac18682ad1495 0x215471f88991112) (w 0xf0c26d804d20f2 0x22aa525c5c720ee 0x22ba83cc8630f8e 0x1e046d188670f8e)) (q (w 0x1ea283dd065104a 0x38c444489eb125a 0x14cc83d8e3f1132 0x94c83b83c31496) (w 0x292e08785c70516 0x171c525906d1139 0x40b2525c10f0786 0x4141eb906d88d6))) (q (q (w 0x15d42dc86dca0f7 0x3ca22dcc6df0ae6 0x28cc41287d720e2 0x41f46398866a0fb) (w 0x16e429988fd1c82 0x1b7c36e85750ae6 0x2ccc3768297058a 0x41dc83d85c71496)) (q (w 0xa2c08783c304a6 0x2db453486ba84a7 0xf622dcc10f0dca 0x16ec08283d720da) (w 0x94e08785b904a6 0x21fc48087c110c9 0xbc7be45b9915a 0x408478a8b431497)))) (q (q (q (w 0x3d2e7a588e098e7 0x2204429874d10e1 0x41b67bc88fe8e9b 0x16ec2e0907784a6) (w 0x34ea83ec10f07b2 0x2b943c4507fa066 0x60c146496592ca 0x42063128dd28307)) (q (w 0x160c00390411585 0x14bc63c8bc717aa 0x3cf47254bc78a52 0xe825eac8ff11fa) (w 0x4148164e4b8132 0x3cf62e08fd308d6 0x41da2bfc0310afd 0x3cf6087907d1e7a))) (q (q (w 0x3c1a820c5bb20f5 0x416442a88890c42 0x3cf282bc0d520ae 0x3cf6087907d2082) (w 0x160c2c6811d1a75 0x41c4375017a02e 0x405c06a8855112a 0x16ec810903b091a)) (q (w 0xf5c6268b650b8e 0x1a543798b6707b6 0x1a8c7f986bb0d86 0xf0c08782531e7a) (w 0xaec506410f8516 0x405e31088809e7b 0x3cf24adcde312b5 0x21ac48388b30c5e))))) (q (q (q (q (w 0x2a7c5e94f3d9232 0x205c4b98aa4953f 0x40ee0e3800ca043 0x2e72820c1d105f1) (w 0xcf443e4b9d861a 0x3a1444050599156 0x41de557886a9d0b 0x3e1a83dc25b0f79)) (q (w 0x21aa83ec1a7052e 0x35f456e508382aa 0x342a56ec1550c5e 0x41c4434d0b84b6) (w 0x2c64429508590da 0x279a843c25b1102 0x334a4f3cab70c42 0x42260878f150196))) (q (q (w 0x219443f815512a5 0x15b46d3508b921a 0x42262c29088a11b 0x22b2847c31d0d85) (w 0x9a848c87f067a 0x14a4295845f0186 0x42566298f62a127 0x426608790979f7e)) (q (w 0x426e4868a9f1231 0x8f40d382971f0e 0x24841ea802702b2 0xbec0b980c30786) (w 0x15cc01981cd05e2 0x3e1e80280c91aa2 0xc7401383d51241 0xcc0e682f11f0e)))) (q (q (q (w 0x104c76c8d510ae6 0xa2c2e585c90842 0x30c06490992112 0x35427c3c10f200a) (w 0x1bbc7a64d518516 0x252c6f34f4d8c9a 0x3d4454f908aa13b 0xcb4120822d02fe)) (q (w 0x73417882fb1e9a 0xb7c1e18e8f0c9a 0xca84fd0050186 0x35442b9909f1dfe) (w 0x422414585cf083a 0x43c80280c92132 0x9141164d519f0e 0xcc32681cd02e6))) (q (q (w 0x35442e281051282 0xa2c80280c91f0e 0x41f26a8d099021e 0x172421083c3028a) (w 0x7dc48d85cb02b2 0x424c0e382f1063a 0x3bfe1c686c89237 0x207c3eb89bd17b6)) (q (w 0xf5479c4bdb904a 0x71c0e680270066 0x2f6c7a282fb05e2 0x3cfc2ae83c31e6e) (w 0x14bc06185c918f2 0x42646a8891b18a6 0x246e087828b2112 0x22c4482862f1321)))))) (q (q (q (q (q (w 0x165a4c8c90d1232 0x20445058f292106 0x2cf44c88bdb986a 0x71c178831d062e) (w 0x14a484985c5085e 0x426414583c32022 0x246c8448d51021e 0x283414b8e7e9323)) (q (w 0x1b2441889fd17f2 0x91c116861d11f6 0x514490856d0066 0x9c1ea855d000e) (w 0x2cf40618c79062e 0x91e629852f05da 0x91c59ecbdb2135 0xbc2123c3c305f6))) (q (q (w 0x173c1238bdb828e 0x246c84490990516 0x91e6a8810f1322 0x24764888a9f1239) (w 0x35f40a480a1034d 0x20c414b83a90256 0x187433886c9141a 0x15b40198173045a)) (q (w 0x93c48e909b1b4e 0xf0c17d82ed065a 0x31e42ae90990516 0x2644629852f0186) (w 0x17141ec8d51021e 0x246c123900b004a 0x35f684680328143 0x171405082f1039a)))) (q (q (q (w 0x246c84c828b048e 0x43c4c88c5318f2 0x218c31788648143 0x409c2cb8155048f) (w 0x39fe61a88111416 0x24344348add1209 0xf0c18d88ff1cfe 0x42246a886c30aba)) (q (w 0x2b76050810f1322 0x35f46a8c1730459 0x33b417686710cfe 0x2b742e283d90d86) (w 0x314c2978c790142 0x4264087828b1322 0x25ac4aa40a19236 0x246e050810f0cff))) (q (q (w 0x15d40658d231fa9 0x2b762938b269323 0xa2c48d858d1ec6 0x43a050c0a1021e) (w 0x16347b1828b15ba 0x19fe087867f021e 0x246e6298bdb1ec5 0x424a593c06309b5)) (q (w 0xa2c48d8fbf1d4a 0x2c9a48dc67f021e 0x9419686f7180a 0x366c2e08fd307b2) (w 0x246c629852f0186 0x2c9e33f810f0142 0x2f6e46f84ff1095 0x1f5c4ea8f451ee1))))) (q (q (q (q (w 0xe343648831105e 0x15741e18b27123a 0x19fc17d90950b12 0x2d6248ec10f1236) (w 0xb3c77c4b278dd6 0x941968cd90486 0x3d126bec3d70b9a 0x418473fcf5119ca)) (q (w 0x171c26d8d6b1d4b 0x3e4417d83c31afa 0x1bb44d58e7e9afb 0xf6401285c7065a) (w 0xb7c1e18d7d07b6 0x5145938f9105f6 0x24742b980330282 0x28414590950b12))) (q (q (w 0x14bc0618c791b36 0x43c48d867f18a6 0x164c2f68f4a923b 0x20c43eb8ad1154a) (w 0x36ba6bec38d0d92 0x231c473891707ca 0xf5447b88f51afa 0x2ac79a4d7d8786)) (q (w 0x35f41ec80650842 0xf6618e8027011a 0x3a1445782990705 0x17b44f34d7d9102) (w 0x1b2441a871b1afa 0x8bc47f88f7071a 0xf642b68033045a 0x16240a28557051a)))) (q (q (q (w 0x1b9434a86f1001a 0xbb448e82030d76 0x366c2978c790186 0x43c145855d18a6) (w 0x246c17d867f0142 0x35ac0a28ea487b3 0xca47c885c709b6 0x162418e8fd32022)) (q (w 0x14a47df909308be 0x246c17d83d912d6 0xb7c14583c30cfe 0x3542050c0a1021e) (w 0x291c43f43d98486 0x1254343467f915a 0x141c45e491b890e 0x5e4116491d919a))) (q (q (w 0x36be0e190309afb 0x1b3433f8ab71d09 0x3a9618b8dae9cff 0x3ab277cc21b0401) (w 0x216a756c6c307a6 0x18bc33f4f3782aa 0x36bc0134f398d92 0x171c6104daf8632)) (q (w 0x3dc67e388ac9e97 0xca7c3c4950cbd 0x2827e3c56d0ae2 0x71c17c40a18776) (w 0x148c6588e96a063 0x43c23583db20fb 0xf6e1dd80a10516 0xe8a77cc2211df1))))))) (q (q (q (q (q (q (w 0x9244e583a71a12 0x15d475880329a13 0x2d8445050898ae6 0x222c42c88bf10e6) (w 0x2842358f74a11b 0x298e3798a629eeb 0x94a82bd0570721 0x16ec6cc42538776)) (q (w 0x425618c82f4a127 0x21340aa82b31955 0x426643389151132 0x40ea84dc46b1b31) (w 0xc6417982f10196 0x3a5c235828b021e 0x32c281dcfc10142 0x427e74b858d1e82))) (q (q (w 0x71c17882fb1679 0x427c65880cb001a 0xa2c1e1810f2016 0x2842a38e9708d6) (w 0x11ac53a8fc12076 0x3e7253ac0a107b6 0x17241e8810f213e 0x14cc14583c314ea)) (q (w 0x23da53ac0a10a8e 0x3dd453a4b3d94fa 0x3e762c5909e9eeb 0xbc40bf81f70459) (w 0x125c0e380331e9e 0x32c29280c9001a 0x32c420e83d10b8e 0xb7c7ce855717aa)))) (q (q (q (w 0x151c74b828b0786 0x11ac63d84f11eea 0x2f5653a83db0142 0x2f565ea83bb021d) (w 0x360e0648d831f4d 0x3d443588f5d1049 0x71c17882fb051e 0x360c7d88f910b1e)) (q (w 0x32c4064812d015e 0x108420e83d10b8e 0x14cc1e182df1b32 0x151c74b84d50a92) (w 0x1b7c37686951a82 0x31ec2788bd50516 0x29d41ed80a108d6 0x29d64ea9064883b))) (q (q (w 0x94e5ea841d04a5 0x21d220eca7b1159 0x21da5eac85b02ce 0x360e42e88dd15ae) (w 0x61a5eecbdd18cd 0xc344584ef99df2 0x3d761ed8e249e9f 0x11ac1ed8c7b12c1)) (q (w 0x94c7f880a09eeb 0x32c1dd8cd284a7 0x3e7612983db0a62 0x3a5c7ce85251961) (w 0xa2e050828b1eba 0x3344e78fc11c49 0x14c40758e2d0012 0x43c2358c7b0772))))) (q (q (q (q (w 0x43e1ed80a10516 0x28408785471ee9 0xcc0648530821f 0xf6e06480328517) (w 0x11ac1299093021d 0x7ec19640a18142 0x221415d894e821f 0x241c43589191166)) (q (w 0x273e0f2890e929f 0x273c6a581e5120d 0x32fc01349cf9f86 0x27f44de89ce997f) (w 0x273e5fd8c35101e 0xca719c0251c65 0x110c0064f5d8886 0x97c0b187309eeb))) (q (q (w 0x3a5c26b414b8296 0x3e760d982f08e63 0x156a7d3c2fb1cb5 0x14c474b80f708c2) (w 0x32c4b58cb105e6 0x3f0621785289f63 0x2bac48a4fc38a66 0x10fc0134ff1921e)) (q (w 0x10fe29585290186 0x1b2a805d03309b9 0x8b41ed4a5594aa 0x26f4807503b85f2) (w 0x424e18e895ea01f 0x427e17985231a81 0x2502850c5731cc9 0x3f544b54f759eea)))) (q (q (q (w 0x428e061832c9fab 0x14aa852c44b1b35 0xe3436550a79d2e 0x3a143129058a153) (w 0x2212742c6cd0d92 0x97417150ab853e 0x3a5c07c50ad860a 0x30c44f650afa14e)) (q (w 0x12fe00284bea163 0x20ca859c0770019 0xec49a50b5884e 0x98c5638a930202) (w 0x42c68588da6a16f 0x42e604183ed0019 0x29f42998e4f0a51 0x2a1e54388aa9c9f))) (q (q (w 0xc340aa84d104f1 0x2194468841d1e52 0x17cc7d344d1915a 0x273c1978f81151a) (w 0x1344543862f0fd2 0x204450589d5141e 0x393a268cbfb186a 0x1574727c7e913aa)) (q (w 0x2a1c31790271f03 0x3e9e61a881113aa 0x14cc1e18eab04f1 0x1074794830d02aa) (w 0x13447d388ad10ca 0x283c4ea8a0b17f6 0x176a20ecc351022 0x1e5c1d789af086e)))))) (q (q (q (q (q (w 0x33442cb85f50eda 0x17dc557847d09a3 0x2a9484182df067e 0x21ac79e8faf1536) (w 0x241c48790071166 0x282c3f48973083a 0x273c61a8811102e 0x3e04506441d8a1e)) (q (w 0x2fe44088bf70c5e 0x26be0aa8da88beb 0x204450585f510c6 0xd4c7ce45f597f2) (w 0x17cc71f82fb0bae 0x1fa406a8da9151a 0x273e3178a0b13aa 0x2a9436483df1705))) (q (q (w 0x273c5c1c7df105e 0x17d62fa89210c5e 0x17d44e7cf5f10c5 0x373c1a745f591ee) (w 0xd3e6a5847d0216 0x115c79ec0e30a85 0x17dc7948a7d151a 0x2e0a7afca0b13aa)) (q (w 0x7c3d74b838c5e 0x115c0f380e30e3a 0x36a453e8a8d1326 0x282c4ea87e91e52) (w 0x139c557885c803f 0x20bc5c18aa50d92 0x18bc2f9801f0fbe 0x7e4e784c1080a)))) (q (q (q (w 0x33441d787ad079d 0x25cc506859f0d96 0x1a4c40789bd102e 0xf3e3d783ce89cf) (w 0x173c2fa801f11ed 0xd3c552401f883a 0x5940b38973137a 0x28344f28817101e)) (q (w 0x21ac7d782b50d26 0xdfc00f8907121e 0x554268401f883a 0x84423e8dcf155e) (w 0x35540b7434f8bee 0x2a3c393875f00ae 0x216c399802b067a 0x11f42fb834f10ae))) (q (q (w 0x2fec28782110216 0x20443f48a0f1416 0x352c3179027154a 0x25cc54d880f137a) (w 0x135a108cc35102e 0x107633a834f8142 0x15741088547140a 0x299c317801f204e)) (q (w 0xc2c13c4211803e 0x1b0c0268da089a3 0x23d22fac54709be 0x12c469b42118422) (w 0x11f40858cd1185a 0x26f44088a0d0d96 0x83c2cf85a1101e 0xad4349881712e6))))) (q (q (q (q (w 0x205c4b987190426 0x20445058597078e 0x12c60aa82b50d26 0x1cbc07e830b0709) (w 0x180c3f787f10e66 0x9840a941eb83d6 0x1fbc301801d1d3a 0x7aa00ec2b50e66)) (q (w 0x12c431c801d0682 0x1c6c40789bd141e 0x25cc38c82131032 0xf1c5578459102e) (w 0x1a4c4088a0b0b2e 0x9d200ec155056a 0x1cbc02b8a850e0a 0xad430187ef0fe2))) (q (q (w 0x225c18d86c082a7 0x54c0ec8c4312be 0xf1c00e88ad0dea 0x165c2fa845911a2) (w 0x2844088a0b141e 0x55415a85eb0d26 0x8444808865155e 0x7e331801f0d46)) (q (w 0x11f427583b507d5 0x7ae53388a882a7 0x79c22b80e319bd 0x2a345528de31a96) (w 0x26f46d48bd314fa 0x203c50589d512e6 0x1e4a108c811102e 0x1ecc0b781530272)))) (q (q (q (w 0x42c01587370ebe 0x352c52e847d067e 0x203c4b989bd154a 0x1a4c4f28811102e) (w 0x1edc68941538c5e 0x115c0f380e308f2 0x36a45e98a8d1326 0x275441887d71ca2)) (q (w 0x84e364882f0fd2 0x12c61e685ff0b25 0xc0b183eb0b45 0x58e6e28d488007) (w 0x94e1e18adb04a5 0x11c22a0c3130a81 0x11f42b545f58882 0x378c363810b0b3e))) (q (q (w 0x203c4de881712e6 0x30e469b870a8ad7 0x1cac1e387b10006 0x15042cb87290e4e) (w 0x205c4b989d502aa 0x204450584b11892 0x17fc68a85928007 0x1aaa258c9d51416)) (q (w 0x20444ea830f1b96 0x32301c8190e36 0x72c01347058b16 0x1ece22d85928f5b) (w 0x5960b2863b0b41 0x15ac4f784fd0005 0x203c4de84050a1e 0x211a2b5c8fd119a)))))))) (q (q (q (q (q (q (q (w 0x173a3dbc87b1862 0xafc3db456b8ad6 0x15ac34989210552 0x15ae47a88610aba) (w 0x7ac35185d30039 0x299c45141eb8cc6 0x21840f588cc8fdf 0x15ae00f856b11ea)) (q (w 0x744ea84b102c5 0x26f42e98a2f0d9a 0x25cc0b28811101e 0x30c3d64163902e) (w 0x723d6c2f305e2 0x282c2e981631892 0x2eac65f401d9022 0x375c331801c82c7))) (q (q (w 0x762b5801f119a 0x18e427e800311f9 0x10142b58693141a 0x15b476d40038b9e) (w 0x21ec42387b7184e 0xaa415f89211152 0x233400e8003052e 0x3aec793400390c2)) (q (w 0x1294238401d8f5a 0x152c23842a98882 0xafe3028441094a 0x26f4366832f0039) (w 0x375c4fd880f111a 0x1fc629282f6803b 0xafc0f5801d0fdd 0xc43086050142)))) (q (q (q (w 0x23d42b5801f0b9e 0x72c3f885e88007 0x25ac4ab401d9d2e 0xbec35588fc83d7) (w 0x18740f58533003a 0x7c001855d0d96 0x139c0aa859683d7 0x7ac36388fd0962)) (q (w 0x173c00184c1080a 0x5944088a0b13aa 0x7ae15d881712e6 0xaec4fe81e51ef5) (w 0x139c363904a89cf 0x720f5c8a903d6 0x9347c7401d8632 0xc642ae801d0412))) (q (q (w 0x1b2c19787ac803b 0x39b418c801d0c3a 0x23b400f800303d6 0x20c44fe88ec803b) (w 0x136a00ec861003a 0x182474b90a70cb2 0x7c001855d003a 0xf542a28470803b)) (q (w 0x7ae3038441094a 0xc0f5801d11e9 0x9e200ec5cf003e 0xc3c355815501c2) (w 0x282c2588c490e52 0x24c447e8a0f13aa 0x26f445486cd0682 0x204440786390c76))))) (q (q (q (q (w 0x218461a8bfb204e 0x224c18c87ac89cf 0x1b1e00981948ad7 0x26f4366832f0ad5) (w 0x3540f584e7101e 0x7c001801d11da 0x7647a88610b9e 0xd3a273caaf10a9)) (q (w 0xc00e85470c0a 0x3a5c1044003803e 0xd541ab8032803b 0x15ae0af828c803f) (w 0x23ea3f7ce2d09e5 0x73c01940038006 0xbe44e7c5710fe3 0x27ee0658fb113c2))) (q (q (w 0x1b2a542c54709ad 0x39840194adba0b2 0x171448e4c2d9f62 0xb62621c0031873) (w 0x30b41b3805d0316 0x129c3438edf1d42 0xc5c0fd84450df6 0x32c7d88dab0a62)) (q (w 0x72c012858b001a 0x16342ae801d0496 0xb6600185c51886 0xb64304801d1239) (w 0xb662ae80030b8a 0x7260ac81c90401 0x1bee34990b11b3d 0x2754616cb071125)))) (q (q (q (w 0x171429986fb1022 0x135c2ae82d90006 0xb6647e8c430142 0x137a624c3cb1145) (w 0x429c29480e7020a 0xc2e2891d1d2e 0xb645d586090aba 0x23d410888f685b3)) (q (w 0x32fe2e286fa8423 0xb6410880030aba 0x3c2a108c8fb11fa 0x310c47d42d980ba) (w 0x369c61389ec9887 0x337e6838c6299a3 0x16346d389fb0e09 0xc2e286cd065e))) (q (q (w 0x34f443d4d138422 0xa5c158829f1152 0x27f43498da713da 0xc2e28d131062) (w 0x21ec1668cd09a27 0x27b46478bcd1152 0xcbc00185c51126 0x334668982110d9a)) (q (w 0x136468ac05d12ad 0x23f41298c2d0a66 0x20bc3eb89d513da 0x17146898cd11062) (w 0x30b647d8c430006 0x3f2a668c7510d91 0x230431786c90426 0x37606e82068427)))))) (q (q (q (q (q (w 0x23dc5e984091549 0x334441887d715a2 0x17141088c2d0426 0x23f447a850f0006) (w 0x846542891c840f 0x842109c25d1125 0x84630280a10b8a 0x10261a8880b0019)) (q (w 0x23ec10382110005 0x30b60e582f68423 0x3abc3604cd1863a 0x34de09d85289a27) (w 0x10762a3841d1afd 0x151c00185c51a6d 0x135a001c2071886 0x151c001841d203a))) (q (q (w 0xe10382111886 0x282c50784c90f25 0x2eac3218bf0840f 0x184419086c08423) (w 0x3a478a84de883b 0x373435d8a091682 0xbc2264c54714e6 0x97456246438386)) (q (w 0x2d0611182f28d83 0xa6c61282070fbd 0x1daa612c25b02aa 0xc47f476b826a) (w 0x1a1c3e585e88007 0x310e01c80588f97 0x34de47083c911c9 0x34f646983c911a9)))) (q (q (q (w 0x3de26a4c3c911f1 0x32c16c4d558006 0x35566aa88fe85b3 0x361a0a9c1531419) (w 0x1bfc35f4da19f82 0x372e3f48d869b8b 0x31526e7cb731125 0x1bfc4af854d03f6)) (q (w 0x3152728c0031aaa 0xc6aa86ff0a9a 0x202c088812e9cc3 0x344908077015a) (w 0x544f2897b02ea 0x2c6c44a4e9d82be 0x3a766228e9d1156 0x288434982b11155))) (q (q (w 0x3a744188ad113fa 0x23e400a81a702be 0x26f46228dce9d3b 0xa5c1638693101e) (w 0xc740fb858b1d3a 0x151c4af8e511cc2 0x355400185c90b96 0x18941298a129ca3)) (q (w 0x398633284991427 0x205c50587ff12e6 0x30a274ec6251022 0xc6e24f0b960a) (w 0x3aba6e2ce511aaa 0xc47c4f278882 0x1b344f78c0e9ef3 0x283c3ac89bd1636))))) (q (q (q (q (w 0x25e4408880f00ae 0x2254158825d0d26 0x15e45588cf20a6 0x27be0fd81f7034d) (w 0x1bfc72886bb1aa9 0x5474e4f818006 0x3c2c565897a9f1f 0x172c00a8f8f0d26)) (q (w 0x136c02b80030b92 0x25144ae80ef01e6 0xbec7bc8f810bd6 0x35542878e511b8a) (w 0x2b443ff8e6080af 0x371641888330fae 0x1afa728c6bd1aa9 0x1bfc72889450a9a))) (q (q (w 0x1aea728c0031aaa 0x2ba2730ceaf0a96 0x1d7c3b8816f03ba 0x10409b820b0e1e) (w 0x288c1da8fd105c6 0x2b4439f87591442 0x2c6c418882f0f02 0x189444d833704ba)) (q (w 0x4dc4ae8e60826f 0x22c472882fb0dfe 0x174c02b89051226 0x355400185cb031a) (w 0x242c158815280af 0x4de1c68903115e 0x2c1474e85ed11ed 0x101409b80151152)))) (q (q (q (w 0x172402b88f5031a 0x15e47d80030b96 0xf7c254848709e1 0x282c4b98a231426) (w 0x337a09bc811102e 0x2b443d87b7024e 0x23c0068079053e 0x4dc34982cd002a)) (q (w 0x172402b80150b16 0x24847bc80030b96 0x257c30682490392 0x355402b85470a96) (w 0x355209bc0030b96 0x34a20a9c1370d86 0x12a4297852b0652 0x184073892113c2))) (q (q (w 0x251409480af015a 0x5409b81530c16 0x17246aa8057059a 0x14ba094c0030b96) (w 0x11c420b8bc7203e 0x30242a584410142 0xc6c4e583210646 0x17246aa80570252)) (q (w 0x15743db41298006 0x37143498b89053e 0x189447b85ed1d3a 0x355209bc015011e) (w 0x135c49041539622 0x4a409b80a102a6 0xc2e585c91ef2 0x267c64e81a68393))))))) (q (q (q (q (q (q (w 0x185c3e9824903fa 0x248426b83d504a6 0x4dc166801502a6 0x15c7bc81290392) (w 0x23d400185cb0b92 0x4a6606816080af 0x69a02bc05711f5 0x57c11787d71292)) (q (w 0x3bfc38b89e71062 0x9241d141378bda 0x35720a9c95f0d66 0x58629584f30092) (w 0x23340e4c50b108d 0x355420bc5470417 0x135c105460b80ae 0x182e02b80a10c16))) (q (q (w 0x55c22984731895 0x16542c986651446 0x205c50587ff12e6 0x408a3dbc6251022) (w 0x82c26b83d10826 0x1edc34985050556 0x17ac4a280d31ef2 0x355402b860b082e)) (q (w 0xe00185c9080a 0x136c26b8c811e29 0x15c20b80030416 0x164a001c8f51aaa) (w 0x1afa02bc59508aa 0x25142a680d392ba 0xe00188fa8557 0x10da07dc0fb0249)))) (q (q (q (w 0x814333412597fe 0x25cc3ff86290b42 0xe00188fe882f 0x10de36b8ea30a61) (w 0x363a22ac4411cf9 0x1e4006460b99e6 0x241607f8e8c8f6f 0x17d47f0867d0db9)) (q (w 0x28431f80270882 0x3047ef852a8beb 0x19f6815852a8183 0x1b82060c58d0181) (w 0x9a4a4c3630aea 0x15bc36d445588aa 0x260456e8d409427 0x18fc0e585e9088a))) (q (q (w 0x3e547de4b118006 0x31bc0e28e8f1a82 0x2c44193858d02b6 0xca5e3c0031c66) (w 0x1b6c36e85751f26 0x56c1938bc72142 0xc588863f0b1a 0x3e7c29087a6978f)) (q (w 0x428436d86dd0aea 0x18fc5888bc70dce 0x277c4c04bc78006 0x1eb24efc0031a82) (w 0x9c06189df0dae 0x10dc84f4bff8006 0x2ffc220858d0bd2 0x1b7221bc0030c7e))))) (q (q (q (q (w 0x10dc8508bff9302 0x10de001863f178a 0x15cc36b87f105f1 0x2ffc00189df0aea) (w 0x17d406189df0ae6 0x2f1c001863f086e 0xafc4af8d12886f 0x28400184370dce)) (q (w 0x253215fcbc70b9e 0x31b47848437a0ca 0x9c2208e7b0bd2 0xafc2c580030c7e) (w 0x30d440889d5178e 0xdbc21b45f58a66 0x39e4025811b1ffe 0x30d440889d5001a))) (q (q (w 0x22323f8c5330b16 0x25345a784fd1c7a 0x8840258f0900d2 0x148446d80330bd2) (w 0x3fc6a08b810aea 0x17d407580f50fe2 0x252c5fd863f001a 0x283c5e3858b101e)) (q (w 0xc15f8c351022 0x162c06040f58b1a 0x2f1c05082a9004e 0x30600185cf01ea) (w 0x2f1c060895f0f4d 0x37b400140c18006 0x42845a686dc81eb 0x30431f86ef1292)))) (q (q (q (w 0x2cb46d540c18006 0x30e406042a98196 0xafe31f86da8183 0x17d6011802508a9) (w 0x1fc615f8573094d 0x3a5c104899112ad 0x82606080031622 0x14c44efc04709b9)) (q (w 0x10da588c0a1088a 0x34588803306e2 0x30d440889d50c82 0x56c63781c50a66) (w 0x82419385c50b1a 0x30474b80030dce 0x137a21bc0031a82 0x14ac8158b119efa))) (q (q (w 0x28421b8b2d9b6a 0x411a21bc0c10412 0x31ba5e3c5750ae6 0x17c26c4bff838a) (w 0x345ff802700bf 0x2f1c2c5803303d6 0x15cc2ba858d02b6 0x30405085c5086e)) (q (w 0xc3738209064e 0x1bec53a881083d7 0x23f410481eb0a66 0x28459680030dce) (w 0x7ac51b82090182 0xc15f81eb8006 0x18fc7c986dc886f 0x17c22a46fb864e)))))) (q (q (q (q (q (w 0x56c2c5800d0df6 0x369c2e280330b1a 0x15cc31f8a130142 0x7ac21b8bc70aea) (w 0x369a02fc0030182 0x82402f44378b8a 0x17e06081eb0992 0x41144a48b4d0dc1)) (q (w 0x3a5c0b187f10946 0x17d431f89490a92 0x35d20b1c0030dde 0x250c01981eb8dde) (w 0x1bbc4a480c102c6 0x3d4001863f00be 0x1524490405f80be 0x17c33a8a131756))) (q (q (w 0xca060c0030c7e 0x139c6f8894d1c36 0x171461a881113aa 0x250c36d85751b4e) (w 0x19d450986050bd6 0x30402f80030c7e 0x264422389548183 0x18242a4801d0a5e)) (q (w 0x2eac06080c30006 0x18fc509892100be 0x306001805f0cea 0xcc1b086dd0005) (w 0xc4a486db0ae6 0x18fc02f86750182 0x32fc61a405f8006 0x3d62f988f68183)))) (q (q (q (w 0x275447e88931be2 0x1b9c02f80c11022 0x36dc45440c18006 0x58e44988f70be6) (w 0x2ce2104cf5f112d 0x8246f883050b22 0x20445078a0b1e52 0x369c2e28c3517f6)) (q (w 0x28466e84f68413 0x30d222ac05f0cea 0x23f2273cda70b8a 0x139c40889d508aa) (w 0xc060856f0dce 0xc060856f1242 0x11562b78b548183 0x16462b78d411f56))) (q (q (w 0x275410445f59b4e 0x130402f850f1022 0x139c00180c10b22 0x23f400180c10b22) (w 0x15bc70784f28413 0x1b72273c9211db2 0x82427346fb86de 0x1e9a104c0c10006)) (q (w 0x139a3f8c6db0cde 0xc06082090992 0x221412d8b0a8183 0x27544a588f714fa) (w 0x25ec3498811101e 0xc5c08ec7065e 0x30402f8da70a66 0x82633880030dce))))) (q (q (q (q (w 0x26462948d5b09e1 0x28410484d71239 0x39ac4c042098cea 0xc348454a759702) (w 0x2d364878b2d915a 0x2214435825b09d9 0x29f4276c90711ca 0x25cc4088bfb13aa)) (q (w 0x30d4407894b102e 0x79c319876a978f 0x393c22b80e30bb2 0x2a1c54685f31b52) (w 0x1fa44ea8a0b1e52 0x14a42178c351022 0x20445fd84ed0a66 0x203c4a5881712e6))) (q (q (w 0xb7c53a8bc7186a 0x3cb2276cec7169a 0x3504197894f0be6 0x2d3461a881113aa) (w 0x19c410485c51d8e 0xc02f80c10dce 0x28483e84d68413 0x248400186d70cea)) (q (w 0x30400182090ade 0x176600185f50413 0x13b432589811a81 0x82426480c100be) (w 0x13b62ec85c50006 0x8240608b590065 0xc27685750ae6 0x306001820909ce)))) (q (q (q (w 0x23da104c3691d85 0x2acc727405f80be 0x1bbc2c8843689db 0x35d221bc0030182) (w 0xc37785d98c9a 0x13b42b985750066 0xc06086ef00be 0x30437784c911fa)) (q (w 0x15d44e6405f8006 0x2fe452f8d352142 0x30402f88110dde 0x139a02fc4370006) (w 0x17c00180c10dde 0x193436e405f91f6 0x10de5c089208183 0x13b613183051b2d))) (q (q (w 0x14aa15fc6e7057d 0x45c7be45f59622 0x14c2319c52b09be 0x434019476b88c2) (w 0xdb47d8800c929f 0x2d844ba8a90939b 0x1b8253ac3e512eb 0x1372370c64d06c2)) (q (w 0x108426e4a878142 0x62c54381fd034e 0x9243718ec90726 0x3df40668701000e) (w 0x250c29885491d2e 0xc401785c90b96 0x2a1e22280030ca2 0x74c5a6ce331285))))))))) (q (q (q (q (q (q (q (q (w 0x194401885e90b1a 0x17c54384450006 0x2f1e237852883a7 0x74c5e38b4d0c35) (w 0x17c0018445150e 0x2a1e734850483a7 0x3b241c983991cd6 0x2d3601787010daa)) (q (w 0x2f1e21280150a09 0x39ac37184890926 0x17242e58003169a 0x17c0e986130142) (w 0x2afe00a8abe83a7 0x2d361b084550065 0x194c019808112a9 0x13cc2c58b4d1702))) (q (q (w 0xe4c1cc8a8692ab 0x1c041b186d51d92 0x10942c58402969b 0x5409380af09aa) (w 0x15142548505059a 0x2fee37186530066 0x2fec68785dd069d 0x255437186530066)) (q (w 0x74c3808955169a 0xc02f85cb0b92 0xd841b1803292ab 0x2fee08b86e2969b) (w 0xc01983610dc5 0x2ffe02f870103a6 0xc5ff83630dc5 0x2ab25ffc05f0e02)))) (q (q (q (w 0x13cc76c8e2d07da 0x141455f859e955b 0x20945688aad11ea 0x15242a286a70952) (w 0x184c0508f910a66 0x187432e802d0bea 0x17242e5800317fe 0x255430980a103a6)) (q (w 0x1524556450580be 0x141447e49558a8a 0x302632e86e28a0b 0x1c040018b4d0dc5) (w 0x3dac6fd88809873 0x248478784f29897 0xc5ff86530416 0x82a5ffc1d30a0a))) (q (q (w 0x31b6568859f157e 0x14cc47c8da111ed 0x31b43f588250d4e 0x23d430e8f911c52) (w 0x74c2e485cb1872 0x2ffc30980a10a0a 0x22ba0e9c8fd00be 0x1aac71885f905fe)) (q (w 0x20444ea85058d4e 0x44408d80ac97ff 0x13f627e88769873 0x11544cc87990065) (w 0x2845e34c6d8456 0x194424484930c26 0x2ffc7ab4bc798da 0x45c1b8852b0a66))))) (q (q (q (q (w 0x172c5e3803306c6 0x74c36f86db0456 0x74e001805f0b92 0x23f25e3c2fd12f1) (w 0x31b436f41d383a6 0x31b676486e297ff 0xe82637c3f11db1 0x11842954c9d93de)) (q (w 0x2ca60248b290a62 0x19723ccc4930f31 0x40aa65fc02f005a 0x151c2958fdb1b6a) (w 0x162c64d84f299bb 0x337e17e88ae9937 0x1a4197827f10f5 0x25ea687c4f31702))) (q (q (w 0x1a4c10589211862 0x326c4904d1399ba 0x343a64dc1d319ba 0xcc48334d0f969e) (w 0xf7683483dd09fa 0x326c4bd8d0f1241 0x344c407894b19ba 0x1eca27ec00303a6)) (q (w 0x1ba436d445788ae 0x13f60e9800309fa 0x1c143d9c0810065 0x151c2c6892109e6) (w 0x13f4329865103a6 0xf741724c9b8006 0x326c2f1852887bb 0x69421244fd89fa)))) (q (q (q (w 0x14c41008e270916 0x163c06681470282 0x15344af85c91586 0x1b6c35b802f0142) (w 0x13f42e581d30006 0x3342984c9b80be 0x337601780090886 0x326e0e9854d1936)) (q (w 0x15a687c3710dc5 0x11545c0405798b6 0x326c019892108ab 0x326e0e985470006) (w 0x2482689c36f0dc5 0xc64d8031155a 0x151c02f84fd0b92 0x326e0e9854d0a96))) (q (q (w 0x139a5ecc02f17b1 0xc2a38c9b0d66 0x2dbc36144e783a6 0x2b0c6ae80cd1937) (w 0x58464d4d0f9a1e 0x14ac27984551c5a 0x22242f6805682c3 0x15e44c888d112e)) (q (w 0x20443ac8b4f07b9 0xf764bd88930d26 0x1f34137806f0085 0x21bc4478f6700ae) (w 0x20445078a0b169e 0xbf461440438d26 0xbec36185eb0086 0x343c4bd816107ba)))))) (q (q (q (q (q (w 0x14ac37480b109ae 0xc2738cb7140a 0x10e02f84fd03a6 0x8c27883ed0895) (w 0x2ab202bc4f31c5a 0x152c2a689210f32 0x17240e980030a8e 0x1be02f84fd0086)) (q (w 0x123c02b8fdb1241 0x1724037852b0a52 0x17c27e8043197e 0x15e2a385f48087) (w 0x22b443f8b6110c9 0x2d84433406f9202 0x112a0b0c8af1102 0x18a430a41d3891e))) (q (q (w 0x10c47d426f8462 0x36dc1988cba8087 0x1b7a1eec26305fe 0xe0429844558dd2) (w 0x32fc4a443818a52 0x13f62a38a0489cf 0x30822e4ca412119 0x1bac2c887998b82)) (q (w 0x264c03747cd8086 0x1f7c3f287e90f1e 0x22cc53a888480df 0x225e44e88c510d6) (w 0x17263c58ad10b91 0x225c2e4882509ed 0x264c4c78db68b93 0x240448388ab0be6)))) (q (q (q (w 0x1bc6c14949912a 0x25242e4888f11ca 0xd8c08b8531085e 0x18cc299803306e2) (w 0x193433780a10f9a 0x164485086db0c3a 0x170c2e086eb0dbe 0x356c1c0406f8086)) (q (w 0x2404345c989e2 0x170c0378e6c8c67 0x1724279406f8086 0x19be66588248b93) (w 0x41d23e6c503106d 0x2b943ef4949980a 0x29442e18e6c9327 0x230a037c06f0086))) (q (q (w 0x34f41e48a0589f6 0x1bb452f4a759a6e 0x22046258d18955b 0x19445a64c2990ce) (w 0x312e37686df0db6 0x326e55d87dd15ad 0x32de46b83cb118d 0x172265dcd4911fd)) (q (w 0x2eec4544ccb8b8e 0x24425ddc86110f6 0x3cba687c38d0c3e 0x2f6470a4d1995a2) (w 0x3dfa694c6df0db6 0x3f6414a4d4180de 0x17e42764d499df2 0x23f453a8fcc9aab))))) (q (q (q (q (w 0x35d6237861a94eb 0x171c03785c914e9 0x1986017866094eb 0xe02113c2270315) (w 0x365e1f883ed0896 0x356c2c68edd0019 0x35026d0cdb50a52 0x223253ac04314ea)) (q (w 0x1cfa6a0c8d320de 0x37b62568dc58426 0x37b46fdc25d1c19 0x17e42e38df1104a) (w 0x350447c88931c1b 0x350661088fd0b8e 0x3434a836f1909 0xfc41f68e0f0066))) (q (q (w 0x13cc041808509e2 0x384a718c0430b92 0x219c4578e1384ba 0x350271ec8991ed6) (w 0x10c0378aad1c62 0x1bb45594e3194ea 0x30a644c8e3d1852 0x223442d84ed10e9)) (q (w 0x1f7c74185a09c7b 0x21da728c4ad0f26 0x3944730c85d09da 0x3832728c5f90b8e) (w 0x18747284e0d8dda 0x17e471e8e0d0db6 0x171c7208b4f1852 0x1ef44874c298086)))) (q (q (q (w 0x22cc6208b5c9c1b 0xa6c0b38e0d1896 0x21ac4728885095a 0x30a444e891511aa) (w 0x1bc0218c210b8e 0x2d767188b4f14ea 0x2b8c4298a9310ad 0x37c441287d70f16)) (q (w 0x2d3c72088f90bf2 0x38367fe889c9853 0x13c470786ed1852 0x17242e384f300d2) (w 0x10c53a8e3116ba 0x1bc65d4a7580de 0x1bc47c4b5d91fa 0x1cdc19a90ac9977))) (q (q (w 0xf9423f81bd1142 0x5bc2d185a112b2 0x1c2c383876f0eb6 0x55c39f84b70972) (w 0x1e444f5825d029e 0x207c3eb8ad1082e 0x6346f88825104e 0x9ec44981bd8bf2)) (q (w 0x1bc2e688db155a 0xcd665d804316ba 0xeac5688a8113dd 0x3a5c5198249104a) (w 0x18747ed8b690a66 0x1b7c36d801906c6 0x25663768cd9059e 0x42b40a781571831))))))) (q (q (q (q (q (q (w 0x187430f86e3065e 0x1f5c4f5881f0f22 0xcc485b4157904a 0x21cc45083e91503) (w 0x55c520859f0b42 0x105c3c884b70972 0x207c3c58ad10e7e 0x25646f88825104e)) (q (w 0x3f6a0abcb4f0bf2 0x55c4494c199f2e 0x1040a784be82af 0xf744f585930766) (w 0x209445287d70e7e 0x21dc18286a912b2 0xcd45a78157111e 0x1734260850f0bf2))) (q (q (w 0x10c53a8b5d00de 0x17ac1a741579976 0x100424b43358a66 0x55e0ab88fc897f) (w 0xab44ec83351955 0x259219ac155115e 0x22044268297065e 0x2ab466c8b330dbe)) (q (w 0x55412e83350dda 0xcd644c88e110ce 0x1d7c0b784e50b45 0x1cfc25b84b90e1e) (w 0x27ac12e8ae3029e 0x209c3eb8ad1082e 0x171c6f88dfb104a 0x10c556827b0bf2)))) (q (q (q (w 0x22244a88a4c89cb 0x17e455684e510aa 0x55c2e38f7f066a 0x1396021806f14ea) (w 0x20dc412878b0fd9 0xc145a286af10a6 0xa5c1978c190a66 0x1bb466c8b330dbe)) (q (w 0x25667308b4f0086 0x215c0268e3b100d 0x1f5c1298ae309ba 0x25646f88305104a) (w 0x17e42728b4f1c82 0x171c53a8f7f066a 0x23f4037804302ae 0x1374584895480df))) (q (q (w 0x3d6c73583ed09ae 0x13cc2788b5d0b92 0x400a037ca7500de 0x1b7c36d8e1b06e2) (w 0xcd63dc8d6c82af 0x139614d82b31071 0x23d23dcc2351d7d 0x4204454406f80de)) (q (w 0x255647f886110f6 0x2aea415c5ed1055 0x332c02149598bda 0x23da4b2c5c71842) (w 0x84c43088db1f42 0x22f427d88da949b 0x10c7a58e6c94eb 0xeac1ae812a968b))))) (q (q (q (q (w 0x298c4e5824902a6 0x257c2a6854b0592 0x171c2e48b4486bb 0x34ea5a2c0431cda) (w 0x74c2984b5d8106 0x3fe434d41d38012 0x44408b81d300ca 0x153473383731c72)) (q (w 0x25fc00d87f10a96 0x8ac2e082bf14ce 0x2d1459b86e50dbe 0x29a2032c06f0086) (w 0xb4400b842519ba 0x123c24485290d36 0x29ac6308c0b1c2a 0x10c37286df166e))) (q (q (w 0x1942e68b4500de 0x1fc63288e66857f 0x229442e8f0711bd 0x14a4561839494cf) (w 0x1b7c0ab8e15091e 0x10c59b86e500ca 0x5820abcb4500de 0x226448188af1882)) (q (w 0x261456b416190ce 0x215c0b381550326 0x55475f439590e2 0xe544308985846a) (w 0x3dbc5089078872b 0x5845a7839514d3 0x38fc3dc8888872b 0x1094007839510aa)))) (q (q (q (w 0x31542018ff305f6 0x152c2a686410952 0x34a45a7832f0c3a 0x2ffc0b086df17b2) (w 0xafc0ab8b370b9a 0x1b9434d829700ca 0x3e021806f168a 0x2cdc35d85dd0a59)) (q (w 0xdcc08b800f0dca 0x34a436f8b370456 0x19415f86e502ae 0x25940378043168a) (w 0x2514639400f8086 0x14ac26b80e70142 0x1bc007854709b6 0x1a7a021c697001f))) (q (q (w 0x309443d4065801e 0x233447f886111ee 0x23dc724887a80df 0x39e47f88611152) (w 0x1a720abc00f0d39 0x1bdc03242bf85a6 0x20041a28de480cb 0x23fc430887b1d06)) (q (w 0xb3c16288fd1126 0x792032c065052e 0xabc02a83958f42 0x177639f81e48a5b) (w 0x211a320ccd709e5 0x84c06a852d05a6 0x23fc454833705fe 0x55c47e88cd1126)))))) (q (q (q (q (q (w 0x317c418406580ca 0x196032906c8d3f 0x1e86032800f16b5 0x236c2568cf71279) (w 0x233447c88a90426 0x13cc0348c288f73 0x1e840ab8c3105a6 0x211c2fc8e2e92cb)) (q (w 0xa5c44988f90426 0x55c3dc8965119a 0x216a3d0c8fd0f42 0x1e823dcc8d31012) (w 0x196007806514b6 0x1e8614c829d1079 0x259644784ff1075 0x29ae13182a31529))) (q (q (w 0x1b8a54acd3d11ad 0xb4c34c4b4597b2 0x1fb63c487ec97ff 0x1d3254bc4b9152d) (w 0x20a43c5871b04fe 0xcd23a6cdf1104a 0x21541868167046a 0x1d34444889910de)) (q (w 0x302e3728696866b 0x223260cc065001e 0x1bc434b496592ca 0x30a6032800f184b) (w 0x2ef63458bbd094d 0x2ef2037c06f11e9 0x257c50486bd03ee 0x17225dec54b0a9a)))) (q (q (q (w 0x3cd427984f11b2e 0x415a620c0650a96 0x3c6208c5f857e 0x10c3798c291832) (w 0x1a7c46d4c4180ca 0x13c265dcb1b0d3f 0x10aa665c4f32172 0x118c30b4cdd8916)) (q (w 0x233434f8b729a53 0x1a7e47f8b4f12ca 0x34a436180e90649 0x2dce65d88a892cb) (w 0x38b40668117051d 0x14a456189650042 0xe3434f82c90a56 0x3104614905711fe))) (q (q (w 0x306403280430de6 0x259401087ee8d3f 0x30a434f852b0a52 0x310403280430de6) (w 0x1fbe1e0858e8d3f 0x10c3798c5f0d3d 0x30a460c8065001e 0x259612e8b728d3f)) (q (w 0x3c79a82bf1cd9 0x179c1004b739832 0x14ac4af86b70d66 0xb5466b81a3033e) (w 0xca42168ebd013e 0x1a7434b83811c4e 0x2dcc2e48e7709e6 0x3c0328c290d3e))))) (q (q (q (q (w 0x1934325807a80cb 0x419203dc6e3051e 0x189c498419f99ee 0x18a469885a08347) (w 0x18a40b485a08653 0x1a7e1668e0a82d3 0x357a5b9c1ff1b01 0x1bbc37043b98772)) (q (w 0x107637a841c8dc3 0x2f7260cc37f0f41 0xb0478e4bdd85be 0x1e960ff87a49853) (w 0x40da620c11f1eb1 0x16746874c5f84ba 0x84601082109977 0x2a4a687c5492071))) (q (q (w 0x9746fa4a9384b6 0x31ce26a8c729a7b 0x3ba235cc6b91d89 0x2dcc0a94d5f805a) (w 0x34675380d082a7 0xd72543ca870a01 0x2f3c672435d8de6 0x36063628e7e979f)) (q (w 0x26126cbcb6509ad 0x12046074de5855a 0x1e965b987a4981f 0x1d2265dc6631975) (w 0x1ae410147498b16 0x357e08f8d5e8d73 0x3425aec00716b9 0x5481f40d1800e)))) (q (q (q (w 0x379617e8de49beb 0x33c2296c30d0a59 0x1944904cf18bfa 0x382e25688da9bf7) (w 0x58c412873f119a 0x170c3414e1584ba 0x1f1c10e85eb10c2 0x1df445480331e5a)) (q (w 0x382c12e8ac5103e 0x2334375863f0dba 0x382e70a85730aea 0x38564548c8f11fd) (w 0x236c256873f1062 0x157412e8e0b119a 0x11a42544e0b9126 0x23e440f893c88d3))) (q (q (w 0x3e6a717c25d158a 0x38bc7b585f90986 0x382c466825d1152 0x170c5ff44c39126) (w 0x382e75b8c2097ff 0x354717c5c31849 0x38f60fb86869c63 0x130c7058e3111f9)) (q (w 0x1f1a705c8931bf6 0x53c3864a119422 0x1c3614c8ae904e6 0x2812718c2af1071) (w 0x29d2502c1611792 0x194c2dc4e3f9792 0x276419785ed0dba 0x97401988531bca)))))))) (q (q (q (q (q (q (w 0x1f0443045b985fa 0x1b945028e3f0b72 0x1a722dcc2fd11fa 0x305a502c2cb1a82) (w 0x16e45028d418dca 0x2f2461045b99152 0xbf437287c110ba 0x1f0460b88768f83)) (q (w 0x131c13947c18dca 0x23943e088a4940b 0x15d479a85b911c2 0x382c46684c30ae6) (w 0x18944b244c39bf6 0x2e5a2dcc8ff11f2 0x2fac2c1811d0226 0x1f0661080150b8e))) (q (q (w 0x382c46684c30b71 0x1f1c4e98b608987 0x130e26188928b73 0xd84060c6eb0181) (w 0x345e1688d1692cb 0x35726f2cf351842 0x385a6aec52f1586 0x336479a4e0b86c2)) (q (w 0x3cd43e080d49c2f 0x37ec26188931c2e 0x2d8c34144c391ea 0xb3c5bd47c18d12) (w 0x2dee1638eee96c7 0x1a72261c4c31241 0x225c4724dfb8f32 0x385e1b780c0912f)))) (q (q (q (w 0x38fe2b985750066 0x3372728cd171e69 0x98c6014e619c4e 0x2c9c7c186de9807) (w 0x393c4174e698dd6 0x39f612d8e429cf3 0x1bac8508e8d1cd1 0x39fe2618e69964e)) (q (w 0x96c19e82990bb9 0x211c1658dfa8bbb 0x22a42ee887b09fe 0x233473f88ff095a) (w 0x1c322eec8fd11b6 0xb240c3470d8f02 0xa526fdc28f052a 0x1af20a1c28f0286))) (q (q (w 0x152c2a68eaf1412 0x177473fc6f11afe 0x189c39b45dd8986 0x12e4677870b0b3e) (w 0x96c038873f096e 0x33da313cad10f16 0x21ec49e8e9d84b6 0x22da751c4ad11f2)) (q (w 0x57c2d183e51d72 0x189c43a82c91bf2 0x25444f5885b029e 0x9bc41287d715a2) (w 0x17e418688c9127a 0x35d417785e89d4f 0x19444a085311c66 0x25062b980ff088a))))) (q (q (q (q (w 0x233c4518ea711a5 0x111c1454d758986 0x3afe2e382be9d4f 0x22f44308eb91d45) (w 0x1f5c5718a7f11b6 0x273253fc8a90bf2 0x273601685751d4e 0x17e453f88251e59)) (q (w 0x29fe2ee8d7511f2 0x35d606490411399 0x348e4ab80cb1a45 0x23f2751c36d1ae9) (w 0x29fe2ee906d14fe 0x1af2753cbc91e69 0x492761c6bb2126 0x19a41f483e7089e))) (q (q (w 0x26343fd8aeb17ae 0x282c12f8261133e 0x8d458c87bd0fa6 0x12b453a8ea710c2) (w 0x236c47c881d11ee 0x22a446686e511ea 0xaac2f585dd0a1e 0x29fc26186e51d86)) (q (w 0xf9e3df8ae2824b 0x21ea227c5dd11f1 0x1cfc12d8669857a 0x19a23dfc5c7095a) (w 0x1efc4188f8b067a 0x1342334ca750b8e 0xf1c38187270e3e 0x11dc2cb819504c2)))) (q (q (q (w 0x1f5c3b287810e7e 0x251a0cac155055a 0x3e2c2b3849d067e 0x1ff4418866d0ad2) (w 0xf9c2fd85fd032a 0x13ec3348861046a 0x177409288ff0c4a 0x23d422788cd095a)) (q (w 0x1b7a092c8a911b6 0x26040cac0330aea 0x2f5412d8d02889f 0x11de42d82ad10ea) (w 0x12762ba836d0dbd 0x752268cbbd1afd 0x35d401945679962 0x2aea2b4cd2301fe))) (q (q (w 0x2a5446745dd8fba 0x19a675180328bfb 0x1b3a38fc5c30d39 0x255447c4765871a) (w 0x1fbc29747bf91ea 0xda41a842ed85da 0x21ac30f8c9a8fbb 0x1fbe459890f110a)) (q (w 0x14ba4a3c2c51bf1 0x39dc8364955888a 0x113a54ac12514ff 0x2a5437689411a46) (w 0x113e09284c31cee 0xeac1ab8bc90255 0x13ec1678153117a 0x7e478c88cd00de)))))) (q (q (q (q (q (w 0xc6c6fe8c6112be 0x49426186f314c6 0x37f227dd06d089e 0xd6437686b98d72) (w 0x22f47538860952b 0x23f443d8e470472 0x3e4446688f511f2 0x18747038947152a)) (q (w 0x1b7c27386dd0ae6 0x113c27d86ed06b2 0x113e09284c305be 0x4962278de50249) (w 0x2da2227cca50d55 0x236a261c3ab06ae 0x3bc0954125824a 0x15b46d984f489cf))) (q (q (w 0xa4227dcc3100fe 0x11046cd4947942e 0x3b0a5b4c6b71d5e 0x273c15442ab8556) (w 0x32c5b489e105ee 0x3b9a4e7c2ab12ae 0x30c41658c270ada 0x4944e7906c96d3)) (q (w 0x2f260ff832c939f 0x14c264dc5c70d2d 0x13c427983bd19ae 0x215c7aa88ac9bcb) (w 0x2e248484e479156 0x1d963b290590eca 0x12c17980f300cd 0x32c5b4808306ca)))) (q (q (q (w 0x1fa42ea88f69d47 0x3a9e1c68765105e 0x1adc018837b05e1 0x13cc4c883ff00fa) (w 0x17b444043ff89e2 0xa645444ec590fe 0xbe4762832f1513 0x1e2c21785271d4e)) (q (w 0x149e2ae87651062 0x35441978a8910f5 0x30c09680af034a 0x2e56454852f172a) (w 0x1adc3598f931961 0x149c5ca895f0a46 0x20c427a878b00d2 0x15c43b280331b66))) (q (q (w 0x51c1ff855d0ada 0x22a42ab858f0282 0x70c17b43ff91fe 0x149e4af85230d6e) (w 0x2e5643d833d1511 0x15743b288310f16 0xefc5f484f100d2 0x13ec68083ff0016)) (q (w 0x1a742e388ff1152 0xffe4e7812505a6 0x21c44408f0710a5 0x256443144fb90fe) (w 0x2da43df487f9206 0x2a921ffc12507fe 0x23dc47a89599fae 0xefc0068351065e))))) (q (q (q (q (w 0x3882552c4f107be 0x2a9447f4d5186ca 0x273c1648d511f8e 0xa1c1784aa5824a) (w 0x264434b869d0d6e 0x962753c4f30b9a 0x3b9c81d82f103ee 0x5140a38ea707e2)) (q (w 0x3a9e27883bf001a 0x1ad62f586b51cb5 0x964116814705d9 0x1fa435a86c3063a) (w 0xa2447b86c9105e 0x1a5c34e84f50a4e 0x15b42ae85cd1b66 0xe340928fc706ca))) (q (q (w 0x240c783886284b3 0xa261c688f70e2e 0xa2445587171159 0xa261b2828d02be) (w 0xbb621483bb1c21 0x1ad65f481450529 0x242e48583e710c9 0x11a4212846d1b39)) (q (w 0xa2417686951d86 0x15b42ae801704b2 0x3c1a12cc1251f8e 0x245c43689111976) (w 0x13bc12c8909116a 0x3a9c7e383650d6a 0x273c2ab8125154a 0xbc722425987fe)))) (q (q (w 0x335c04385310a56 0x23d2144c4f31bca 0x288c47c44698b3e 0x1d944188ad111ea) (w 0x21fc4804aa591fe 0x13d41ef8aa490ff 0xa242ae8571010e 0x273c09283ff04b2)) (w 0x21aa12cc9cf1586 0x243c45989151e0e 0x7ff 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1144050660432199899),(2,224854557343762),(7,1049465171914481850),(14,8670969634171584471212),(15,113262651236539),(21,222656339492894),(33,9445854488505242837178),(41,11363757330147246841881),(43,76472749431399451878441118),(47,1117025214377279707),(50,9187514498682141180090),(53,93696436745360302324047897),(55,9371999958215322681512),(56,1396163717603188767),(57,421968579764885573702909716409178833223698),(58,873787398823288983),(61,77077913330979721121816729),(68,64684541940893617830953106),(74,11275329595),(80,129758010237125),(91,27505866598602031528951835),(96,1148554810351927471),(104,9335034398176925941915),(105,9445872506752915439803),(106,17047027771),(109,11806208975238511067165),(110,53175285961242823747539360430483111965),(115,9371999937322588373095),(122,15704498285),(124,990909029164474520),(125,1297054836503805975),(126,210015244001311),(127,1148547112294277310),(130,13624737989),(131,4575256438428876070953),(135,1135012671898558620),(146,1121522765751042260),(148,572017632124485691),(151,60755606814114671471345814),(153,195720317820963),(155,326709956828387455570597242065455250464862),(157,120960574906568),(159,102266259726501),(161,616563659809352239834249511062),(165,1860043273771753507),(166,107598382784731776127565842),(168,1387144422713827369),(169,626469296887661860891198423209),(171,9187514498682140967096),(176,72544035543945052127821936),(177,1711496514147663997),(178,1612358492499599401),(180,1612350795918204963),(192,1040435979809480854),(193,1040435979876753583),(199,792319406472862316645365112869),(200,122608164495519),(202,9445881504054619127982),(204,574467049787519346391219757221),(207,7084387462560810156082),(208,139103053717676),(209,14462756321575989264414),(218,856686849419560108617013616683),(222,4056957340787147744514910120796214),(228,10201538645),(233,72241951798120116749811859),(237,1342104578082299938),(238,1342130966160039973),(239,114859537981652103437107245),(240,96725429056287803458338861),(241,819742003801809045),(242,15495837047792538730552),(245,1148550412104114351),(257,1139547610761666747),(259,1878047777616183332),(260,9445881516147971907742),(261,14228324473),(263,1612349146650714147),(264,1085496716369977517),(265,1523763),(267,126941269622481847776002086),(268,131954281685163),(275,1035932929870848162),(284,4612194981814022365225),(291,8634112146777865838632),(297,1603409575885365445),(300,5152358512251890434216072540848315),(311,4612194981814492168239),(324,70730351788231061870411922),(325,8191340770308690239662),(340,8670969634169906749587),(341,1153060608600137915),(350,136904768413865),(351,136904768299161),(364,8080642295315207233683),(374,1044951675273003144),(384,1387141124581597225),(385,1387159816480686109),(387,1387141124581466137),(388,1387144423116480532),(396,112163139592379),(403,138551351550138),(404,886461786363329514319882158127),(405,837753099413692474),(410,2676350791589712774257020830158337829272698902),(413,579413671530262612657850040474),(419,1720444884227678255),(422,115463853326510728799469599),(423,1062977619929817301),(424,855785096552456355),(429,1153061707239121071),(430,626472923665120704778252656792),(442,1144019871287689398),(443,14429970591),(446,14020606488585171869788),(448,999919527357005975),(452,23958855736),(453,1153058406758080701),(454,1080992568865448047),(456,139650460352638),(458,314474551308705532734333141012),(462,1157531219791372454),(476,119860593516741),(484,69827377897575),(487,15052921508301967499330),(492,71938207566063035659657379),(493,986401580642582683),(494,4612172442925231693850),(499,508967238280683561),(511,76171182126824895787532398),(516,7932973754488771240105),(518,27985068067),(519,25502392365),(523,1914091971288031279),(526,1139543211641413805),(531,3481963),(539,9408956501156041490622),(543,8191345281054673428652),(551,4612100382582213328916),(554,1148557008100139198),(555,23891517517),(564,196828017311814),(570,1657386792527847503),(571,767586904140746863177292742721),(590,1153061707037761695),(600,27985420365),(601,229253879095315),(607,4827783005190447967763901791666370),(609,5192844086369910066033563102740632),(612,1153060609002791125),(613,59379131383858),(616,77380587593332632457904315),(626,100065759141929),(627,103914654646424),(630,563009331009085481),(635,14020579443897663463516),(637,72544183117895441840980022),(638,1153060607727722709),(640,14362935417),(642,14020606465495427686492),(646,131949919068267),(655,57491017589530227767376192838092308498),(659,77682818967165449144852655),(662,38388006841624610300379161),(671,6288116494234483464275679225823288),(672,208915598581789),(673,3431499767861028945948),(681,138553297944788),(683,1144046262788374758),(691,70729171052472615656767642),(692,9408974513905283350715),(693,104465954168871),(701,139652943790294),(703,139652943757487),(712,9445881516151059210455),(728,140203236450487),(732,463906499706937385),(740,8486502193434623279290),(744,139654084739197),(748,1153061708514205871),(750,13245271212161738743849),(762,67103500542409780936261790),(763,23891632173),(766,9372081028507381694548),(769,13909408017268712341533),(773,4523507237986365210361223433101448),(775,139104395894977),(777,138554573168874),(778,563012083210747952),(787,1042379669033115432828816179234),(793,878301993499820183),(800,999917326991319192),(801,855787295844196525),(812,112161730027669),(813,8523309097),(816,1144046262788341919),(820,77078319217912082282799278),(821,61150653938433338584776392245705539624),(823,14056981974256636428313),(827,1148557009912471767),(830,8670969634721742995615),(831,115461049714214774791553118),(839,28991701042),(847,70125113998057619821199513),(848,1121528813937238169),(858,968378385771446418),(860,9445872513347166388411),(864,27716632635),(867,732940295017623062850151153688),(880,1148550411030372527),(892,1117013668229980307),(893,1153061708312797359),(897,213859441066002),(898,15771910290),(899,216058464321554),(900,167680623869980),(901,218257487577106),(902,69952327164015636995974406441456042002),(903,222655534088210),(904,220457182003228),(905,224855362748446),(906,4612194985665668808784),(907,572015983461122086),(908,3481897),(909,3547457),(910,1459212463790161989),(911,136905372401833),(913,3252489),(914,3285257),(915,213310356422684),(916,216059135492124),(917,217708402933788),(918,1004406083547381919),(919,222656205258780),(920,120410819035308),(921,213860246470686),(922,1148521271623344298),(923,217708537167902),(924,15975105570906134839331),(925,28454830130),(926,3505286745255513014302),(927,28253503538),(929,222854595620511116751668420626),(931,63144699026110621330755484294800957490),(932,129202952257684),(933,3219739),(934,326702977407814296406509858367409272274966),(936,128651384184935),(938,3547451),(939,3383643),(940,3416379),(942,3252519),(944,24785045562638677458583560),(945,2924841),(946,945858734197319567749109768286),(947,8523395679380267319446),(948,3547433),(949,999920628009640090),(950,3219755),(953,3416411),(956,3285297),(959,20737630264),(960,3449141),(961,169882130669609),(962,3547445),(963,767561210961707746907247755289),(965,3449143),(967,3547447),(968,3383611),(969,27985068082),(970,136905372786872),(971,3219787),(972,1121528814004519124),(974,855787295844180133),(975,1139516821147672730),(976,105563317280823),(978,15906545853),(979,1148557009375559900),(980,1711436585126035521),(981,1630372891680661546),(982,8670956115124821655739),(985,968387181260497043),(987,968380583385440407),(988,72543371353038465844863032),(990,508965587268288553),(991,9372026979811744727208),(992,77380144857964063674138800),(993,3449173),(994,96718677764131257345040425),(995,169329153237033),(996,69786640229296210093364611846129541170),(997,5192893617573557370555400063418538),(998,756688306121023528),(999,136904701452472),(1000,131957100691567),(1002,27985281060),(1003,3449189),(1004,3481957),(1006,9408681751889541669027),(1008,197370860912702),(1009,572013783833763913),(1011,2535573579910046747373194021666866),(1012,3416427),(1014,1873545277903134745),(1015,5111746634093761217821305480249447),(1016,1148549312391143607),(1017,37480832969676653955743772),(1018,8670974137771211972808),(1020,195727835439212),(1023,3481969),(1024,1387177408666730537),(1025,140204444623017),(1026,11364329362076781052028),(1027,4612172440176251256852),(1028,563012079788163113),(1029,968378385838825619),(1030,14295793821),(1033,207266331328604),(1034,1135026967160651972),(1037,819747501359243321),(1038,128658296414319),(1040,229256563884092),(1041,1004420376862843026),(1045,4685981960308353646633),(1046,16644751512),(1087,911196413097328906852962713665),(1099,5111697118910410457817724876718183),(1142,25233924137),(1144,38386272807148185243189276),(1154,9408897946114548285614),(1157,72544183009769464338923585),(1165,9445818463006825767088),(1166,14228717689),(1167,14362288213),(1168,16644751572),(1169,105565331071033),(1170,1040440928081731734),(1171,118210789040281),(1172,66525956866098),(1173,544980639251095602),(1174,3121509),(1175,1387175210046152740),(1176,215509513912350),(1177,2877989338365145890834),(1178,31132717844420014532444178),(1179,14228717637),(1180,127008492937417),(1181,208915598770241),(1182,208915598811201),(1183,1720444884026351671),(1184,631425591217675283540328702139),(1185,1148547112361484495),(1186,139104127639708),(1187,7600918847064515002518),(1188,1153058408167383113),(1189,3383607),(1190,623996741687014832859635843196),(1191,113261375922331),(1192,28253716521),(1193,66524480462884),(1194,1058466873409659034),(1195,1925266),(1196,572015983460925502),(1197,7748766872050261587590893558546460),(1198,1139541013624758459),(1199,139103053766828),(1200,136354341748934),(1201,93695551328666912121307177),(1202,1148554810351952047),(1203,486438793239928882),(1204,25300926532),(1205,999920078253678739),(1206,8117553784117240520858),(1207,995399983804162202),(1208,1148548761293119647),(1209,3481959),(1210,3800344566896171343913),(1211,10201243669),(1212,544968544019169300),(1213,136352328237113),(1214,1148557009375576286),(1215,1148557009375445199),(1216,140201558532283),(1217,9445872496855834173626),(1218,34154552760099022431469609),(1219,7859249834636969795720),(1220,1148554810352320734),(1221,1040435979809579158),(1222,3383659),(1223,3121515),(1224,8486502193984647651528),(1225,1616909367972872228),(1226,132507192058014),(1227,1630365194897940522),(1228,131404995747998),(1229,140204444623079),(1230,195718774595620),(1231,3383655),(1232,463909248217456660),(1233,1387177408666730532),(1234,127008023060630),(1235,12766142246207812681802),(1236,4685954936513512489010),(1237,140754200043703),(1238,1148557009039884481),(1239,195721459228713),(1240,1153058409375342775),(1241,1139547610493231287),(1242,25300598820),(1243,1148538315932745878),(1244,4464621033075992297528),(1245,24093073464),(1246,3383679),(1247,1697926884815806523),(1248,4686017992406457630776),(1249,2924853),(1250,37387757903913),(1251,139104932602040),(1252,544966344593145876),(1253,139101912703165),(1254,631425591033135778060691587231),(1256,4058747614811979849778),(1257,2548021),(1258,3416445),(1259,3121529),(1260,59377990459433),(1261,1153061708514517182),(1262,1153058409308233897),(1263,117111142965395),(1264,1058466323385409690),(1265,20737310770),(1266,544996034964029478),(1267,4685981960860928294960),(1268,8191259697812104462400),(1269,195721459277860),(1270,16644636824),(1271,6973698017312745242760),(1272,28253823032),(1273,544992184458739750),(1274,4612100385331395092502),(1275,25703686200),(1276,572023680512041015),(1277,76170997591842810142089363),(1278,3449209),(1279,1004420374849577106),(1280,120960574922953),(1281,140754200436937),(1282,93090719587575758515011634),(1283,136904768495785),(1284,139104396091548),(1285,3416421),(1286,572023680512278584),(1287,3416373),(1288,176475978817577),(1289,1153061708313092311),(1290,140754200436967),(1291,113262516822174),(1292,1153061707843354831),(1293,1153061707843297487),(1294,1148521271623344282),(1295,869297544769233046),(1296,1612358493171146790),(1297,1612358493171146822),(1298,3121461),(1299,27649409060),(1300,4612100382582213328932),(1301,4612100385330992283668),(1302,3137893),(1303,1720444883556876367),(1304,986392784549527699),(1305,208915598811228),(1306,1035941177416278213),(1307,1148554259388391624),(1308,1414199006632304666),(1309,58337681405931764070031520),(1310,208915598811195),(1311,1711436585461358651),(1312,1612349146651091017),(1313,77682855991273379860054185),(1314,495455339551440964),(1315,1720444882952658999),(1316,2924855),(1317,113811936993429),(1318,8634040099082184040533),(1319,230905831325788),(1320,1148554810352296158),(1321,3137917),(1322,4686036005156035461182),(1323,17181909049),(1324,27918278712),(1325,140204444549313),(1326,14093884488297558319159),(1327,1153061707239137463),(1328,77380661380308926490812592),(1329,1139547610761879745),(1330,1153060607593291933),(1331,70730056518702849424474198),(1332,569510453373561890940587065403),(1333,11437373174605591011353),(1334,9445872496305608679618),(1335,70126220762173494508462216),(1336,1139543212782493909),(1337,1153060609002741948),(1338,14362935381),(1339,131407344656581),(1340,11363577191111565131801),(1341,208915598639169),(1342,208915598762076),(1343,76775977105070778572562625),(1344,6369444169503699293315387793793063),(1345,1441187618846335008),(1346,139102919499972),(1347,64684320570949837614465145),(1348,1396151622773956630),(1349,195728774144068),(1350,208915598762044),(1351,195720251088973),(1352,1612345296145539113),(1353,1396151622572630038),(1354,1148557009912078523),(1355,213860850753570),(1356,195721458982985),(1357,1612358492768493606),(1358,4169256928722958090281),(1359,68726657941564),(1360,28253716516),(1361,68727060791337),(1363,13208440772759500021833),(1364,59379131236388),(1365,1148557009375559868),(1366,1148554809076883639),(1367,8121057321),(1368,1121496923871953046),(1369,140754602934383),(1370,210019539738718),(1371,1720444884228071518),(1372,1387212592837443620),(1373,13577312605488510672937),(1374,1144036915529965726),(1375,7674750865951757115463),(1376,1387141674337378324),(1377,15705358483),(1378,27716632626),(1379,1414166021283471386),(1380,1612349146650828835),(1381,7932924203346387214472),(1382,7932969247039242313864),(1383,13135468935899433549860),(1384,3449191),(1385,3137895),(1386,4058747612061388652585),(1387,1612349146650828841),(1388,11363577186163091603481),(1389,115460902140262185115172966),(1390,8670974137770540777659),(1391,1720444884228038750),(1392,1076489516310028442),(1393,23891640361),(1394,1878118146360360996),(1395,140754467790909),(1396,1387144423384997924),(1397,1612350796187099206),(1398,1387141674337452073),(1399,9187446923243293974664),(1400,25569468472),(1401,563016480049299512),(1402,563016481123303480),(1403,209465488818270),(1404,210564866080828),(1405,905332385880088645),(1406,1715904447135498276),(1407,4612100382582213328937),(1408,3121511),(1409,563016481458847800),(1410,25233924161),(1411,208915598639163),(1412,129205636620437),(1413,93699942342810496584310834),(1414,563016480049340472),(1415,563010433741979690),(1416,8117526766917455691931),(1417,70730351788226115544768659),(1418,1711436585461702748),(1419,1148557008100139191),(1420,195720653922345),(1421,1720444884026400827),(1422,4685981961960171487302),(1423,4685981958111276613694),(1424,1148557009375518942),(1425,14899929159),(1426,855787295843999891),(1427,1148554810351902895),(1428,8634076146023695310995),(1429,14056698238133592277014),(1430,74962034757124700190515306),(1431,136905372786881),(1432,4686035995257544826902),(1433,140204444229816),(1434,631421359313030172756741046430),(1435,1148557009912447198),(1436,1387141674538827812),(1437,16644735063),(1438,208922913775708),(1439,77078319276470424458477755),(1440,846779546028302490),(1441,128656686538949),(1442,77077802650524625250238646),(1443,1153061706769350815),(1444,9445881501855595815086),(1445,9445881501855595847854),(1446,140201558548671),(1447,12483739699),(1448,1148540514956066990),(1449,1148544913539522743),(1450,122060220653727),(1451,1153061708312830127),(1452,1153061708514156719),(1453,140204444623080),(1454,8486470648993630453907),(1455,11437274092115052650534),(1456,11437445232199628939305),(1457,1153058407294967977),(1458,8634067138824910708922),(1459,112712828297402),(1460,9187464955235801686169),(1461,209465354625065),(1462,1153060607526346938),(1463,131957302050973),(1464,14094177263506634293307),(1465,15906611389),(1466,11585127268431583174682),(1467,1040435979876753577),(1468,981901272838471763),(1469,7010587002960048496790),(1470,10805797016),(1471,136902688047273),(1472,1148548761561784510),(1473,1873615651009814631),(1474,118210990465174),(1475,1058450378654703779),(1476,1720444883825385566),(1477,210564866211900),(1478,8560226109437798326425),(1479,7416419872882147139734),(1480,855787295844130979),(1481,1400997),(1482,1396215948566339606),(1483,9187383865151929393302),(1484,11437661400033671921702),(1485,136905372475561),(1486,1711436585461702721),(1487,1139539913106489500),(1488,11363757330148186365977),(1489,1040449724778659998),(1490,208915598639133),(1491,1067481766225600674),(1492,1058450378654703789),(1493,132507057873052),(1494,9187518994583979081924),(1495,9445602264933326889115),(1496,3088747),(1497,1896048432230318116),(1498,7416419872882147139732),(1499,1612417324895051814),(1500,136904701313193),(1501,58035154713018495121809467),(1502,77380587593332632592277704),(1503,77378373745326615895974041),(1504,1058467972988494031),(1505,1135019818925662364),(1506,1135028616360886461),(1507,4464404832252842098708),(1508,1135037411111706780),(1509,13208377722364716834889),(1510,1720444882952609847),(1511,1716003415127990340),(1512,14094177265709348806750),(1513,195721459228740),(1514,7822239234750920949799),(1515,13355951675504417628234),(1516,932350688801276086),(1517,1053959970750283861),(1518,1144019870682701883),(1519,1035950524204638402),(1520,1004420376862851223),(1521,122606352302232),(1522,70730388686225010020884666),(1523,13355951675504417628202),(1525,1044957722989633672),(1526,140202699579566),(1527,968391030960472212),(1528,8781713157803979694253),(1529,11437260581316170539046),(1530,139652608213087),(1531,100066833408057),(1532,206720401211513),(1533,1148548761762652315),(1534,1040449724442943639),(1535,1153058409979125913),(1536,25703366706),(1537,572008835225968695),(1538,140754200043673),(1539,11437553315291949621270),(1540,631421964218832994419017760942),(1541,140204713124072),(1542,27985068091),(1543,427445830382119131187872109894350653554716),(1544,1153060608600088769),(1545,136905372803174),(1546,140754200355017),(1547,140754199961753),(1548,83567246254135),(1549,1445725306756800571),(1550,1153058406085951512),(1551,1153058409979633848),(1552,14363033800),(1553,9187379370342488735798),(1554,139104932995304),(1555,968378385838825625),(1556,9445602261084432310432),(1557,11363487115820214403092),(1558,1058449279075852442),(1559,229254281846834),(1560,122060220588185),(1561,1878118146360361001),(1562,206721072300153),(1563,218259165700130),(1564,860288694569083016),(1565,14899929111),(1566,14429184023),(1567,1607815856652582932),(1568,1148540515224379579),(1569,10182981076687983411221),(1570,131956831412335),(1571,209465488687166),(1572,954868679018324032),(1573,1148554809949536449),(1574,139102919499924),(1575,92367366332475),(1576,195720318058537),(1577,128657827389637),(1578,1153060608599883932),(1579,6166585413865649138679527527186440),(1580,10921224623563372568612),(1581,11363577191111296696349),(1582,1387155418434175005),(1583,1414199006430838810),(1584,1153060607526183069),(1585,1004423127856693406),(1586,1040449724912951449),(1587,9371810782839703584831),(1588,1144031967324389459),(1589,125736217911864370571698226),(1590,77078319276470424458477751),(1591,1148538315932819657),(1592,131957099847791),(1593,8634062631925674623125),(1594,4169446102448839639090),(1595,122060220342326),(1596,120960977551519),(1597,128106796474565),(1598,413832544966538669154628069132443368849432),(1599,140754198929449),(1600,10403119253),(1601,1720444884228071486),(1602,855785096552505507),(1603,1603343596932210761),(1604,8855482102657811251336),(1605,990912328101986453),(1606,122606218018963),(1607,1720444882952659003),(1608,1925222),(1609,11806488226453558616105),(1610,120960574513304),(1611,999920078253891736),(1612,14462634706242028232770),(1613,140754200109225),(1614,3914975526336782571728824373084296),(1615,1121523314298724505),(1616,229254282010674),(1617,115158116990236365293019186),(1618,1715904447135498260),(1619,231451560206377),(1620,136905372541112),(1621,563000534916071460),(1622,563000535318749225),(1623,1715933587817988176),(1624,104466155413658),(1625,1607854893543809118),(1626,572019282264440900),(1627,1144030867007455301),(1628,1067458677488173212),(1629,1144042955796766823),(1630,14056842373115293614154),(1631,1080995317913796767),(1632,85772108750997),(1633,12765570287955625025562),(1634,14765695045),(1635,8486506694834220736662),(1636,8560194582591139291289),(1637,999917328266616994),(1638,1387141674337247251),(1639,9187518980837935972488),(1640,1139539910891774106),(1641,15503736978),(1642,1892498),(1643,100065961246871),(1644,140204444229785),(1645,228705801396262),(1646,8560226112736803233928),(1647,1080969471201878075),(1648,20871528498),(1649,231453305266226),(1650,25569361988),(1651,1035945575865442501),(1652,71939277558298949392384158),(1653,1153060607526346949),(1654,9445872493556225515707),(1655,31133049908326391303356434),(1656,23891681325),(1657,122608432717980),(1658,120960977592474),(1659,25569148978),(1660,3136257265096450080786),(1661,1148554809076883643),(1662,7084378472408079827080),(1663,4169450585156403822633),(1664,140754199847065),(1665,93696436785893249061896230),(1666,1387144423116521517),(1667,869295345141883030),(1668,5192923323599847615346438571368604),(1669,4169446102448839516201),(1670,1139516821349032106),(1671,120410818715801),(1672,13245014476742516326422),(1673,1148548761762848943),(1674,129206911705237),(1675,1121528811856863385),(1676,15533239502632308359336),(1677,115457101651563058035015710),(1678,11806479192865823457328),(1679,38388006868658304236134462),(1680,14130777986338031853609),(1681,1148547112294113455),(1682,9372022455321329320094),(1683,1612349146651156559),(1684,1080994218401947820),(1685,1058450378587496602),(1686,1148521271623278762),(1687,1711436583985127484),(1688,11806208974138999431207),(1689,1387141674337361955),(1690,1148550412104114359),(1691,9298239994716450775126),(1692,1076486766054400162),(1693,8486331036854419472534),(1694,563009331009093652),(1695,968380035307593881),(1696,1148557009911996569),(1697,9335174024611331842232),(1698,1148557009375445182),(1699,1720444882751512638),(1700,21559769801284989779434011737499258862435111813270),(1701,1720444883825385534),(1702,14093884491596361850967),(1703,117658147291287),(1704,842274297670394025),(1705,1153058409979240617),(1706,563012079788154921),(1707,1040437629345521833),(1708,58337681405931764137042069),(1709,126457461932231),(1710,579425459737739601644292096158),(1711,1053964920901877919),(1712,1720444884026613847),(1713,130305551278274),(1714,995399983804268701),(1715,34155032438498081972142108),(1716,633902377031177381451582865554),(1717,103914050592914),(1718,1396151622773956646),(1719,544997684500004920),(1720,8523364146486831153298),(1721,1148554809680863401),(1722,631425591033135778060893118623),(1723,1153061707843117231),(1724,1148557008704118959),(1725,1153061707239137439),(1726,71938096854073946102120617),(1727,1153060609002799291),(1728,115461271264300344905031774),(1729,108207347321653604620550230),(1730,886441843551989962457528729658),(1731,1630365194897940554),(1732,77380144857966264442167465),(1733,126458200178887),(1734,70126184003807081819349128),(1735,64684320570944889677881480),(1736,70126220757666046120501384),(1737,26297162121900239830269977),(1738,15906439365),(1739,1053963273782337722),(1740,13691846853),(1741,990912328102273171),(1742,14228750533),(1743,12214804537),(1744,581901339890101851436149702839),(1745,68727060791364),(1746,11363757335096391516180),(1747,16644751560),(1748,195721459228708),(1749,986391685037899923),(1750,4169459615448154292292),(1751,71334150498142738969821340),(1752,869297544769233062),(1753,126457663258823),(1754,1058467972988494019),(1755,1711436585125814331),(1756,1720444883556638767),(1757,11363577188362517512217),(1758,25569361961),(1759,68726725025833),(1760,136904768413849),(1761,4686035996357056454697),(1762,28254355538),(1763,1769983379275210796),(1764,11363757335096391557140),(1765,1878063174403317834),(1766,1153060609002922204),(1767,14094177265709348806766),(1768,572017632728301606),(1769,4685968447310448222249),(1770,1747458785142210588),(1771,206716306726953),(1772,1720444882952658975),(1773,11216124833512066236456),(1774,136905372541121),(1775,4685981958111276548134),(1776,107212853936277),(1777,1720571878760570927),(1778,8191340775256022761624),(1779,1396146674501730326),(1780,120960574890179),(1781,1153061708312879291),(1782,231459680608341),(1783,999920077985456275),(1784,208915598770235),(1785,11363577188362450518041),(1786,60754758146786543157821588),(1787,89620667891861),(1788,1148520721666203814),(1789,75264118629069118711808150),(1790,1153060607593291963),(1791,959351393294139539),(1792,563012080190840873),(1793,1044948926493917320),(1794,122060220588191),(1795,131405465313438),(1796,72845197051658138817970329),(1797,1153061708111552687),(1798,623994323835375603601286430844),(1799,1153061707239186583),(1801,45084339298345),(1802,1720514708517929019),(1803,1148554810351870127),(1804,1153061708111732943),(1805,1153061708111470767),(1806,1076482920313839767),(1807,1135012671898615957),(1808,855785096552505513),(1809,122060220391577),(1810,1135029166586626245),(1811,16107839691),(1812,9298239999120672194769),(1813,119860995530845),(1814,102265051635863),(1815,139104932995241),(1816,819738699427684406),(1817,138553297895597),(1818,574473699359187614264242806980),(1819,8191340768108593004690),(1820,7084410014100092207255),(1821,100066832949305),(1822,77380144857966262831521965),(1823,9408961006405204795575),(1824,72544035516921254400467002),(1825,563009333223899186),(1826,1053963822665654466),(1827,579425458704492208697498927159),(1828,4685954936511566110761),(1829,477902286077393011810380210325),(1830,108310284869724),(1831,15385584476995955048555),(1832,9187564033879525892289),(1833,4685968442363786805298),(1834,4058770141606411051078),(1835,13208868674099338895463),(1836,986406526565646483),(1838,571994493996662073095202496662),(1839,14027415752),(1840,8855482104307212951688),(1841,968380583385489559),(1842,1153061708514443471),(1843,140201558532279),(1844,1148554810352165051),(1845,122060220784841),(1846,17047175336),(1847,1148544913472209071),(1848,963877533245440151),(1849,968378385771577491),(1850,119860459299015),(1851,1139547610694770881),(1852,14131205879983705538667),(1853,71939794188730202729169068),(1854,563009333223899191),(1855,1139547611097424059),(1856,2292177235513468507785855307759638),(1857,126456052383783),(1858,945862965659049147835735859294),(1859,130306423758996),(1860,77380661222659848177696918),(1861,973113960970621595033301909522),(1862,1148540515224502446),(1863,140202699612334),(1864,12684927138),(1865,66525956939835),(1866,117108794171540),(1867,121510733455532),(1868,9335137999664885350570),(1869,9408884439712907468966),(1870,25569148983),(1871,120960574496915),(1872,132507192090782),(1873,616560336185798095479808319635),(1874,8707732500335073534116),(1876,1148557009375371451),(1877,120960574849045),(1878,626468994619286449688080244892),(1879,139101912670395),(1880,1153061707843092655),(1881,1139547610694721729),(1882,4612194984013112737833),(1883,140204444623049),(1884,136902688039081),(1885,1139539911093215405),(1886,136901614297225),(1887,136902687924377),(1888,1040432681274646678),(1891,1148548761762881719),(1893,9408915964910835785879),(1894,1148544910922014895),(1895,8781690628810659405990),(1896,15503474834),(1897,594281343638898662748470952072),(1898,69823657405488098287272086),(1899,77077839584549566758051999),(1900,140202431144134),(1901,113262651236535),(1902,999917328065290387),(1903,9445818463005819003055),(1904,127008022913175),(1905,869298094726373530),(1906,927846539149631662),(1907,113262516986039),(1909,1040449724778561682),(1910,9408879922918737649830),(1912,631416825582943192566702874774),(1913,117111142940818),(1914,1148531167496429742),(1915,855784546259771542),(1916,584377218714082317750443999394),(1917,114857251139427585899315320),(1918,14765695171),(1919,14094393464882962882654),(1920,7932969250889076621465),(1921,563009331210444826),(1922,69823399110542519071654035),(1923,508967238213574697),(1926,1148544913002537134),(1928,14294949957),(1929,1148547113099706558),(1930,1053963273782206618),(1931,633883637795520631962732839068),(1933,72846303896839356083912840),(1935,126458267238550),(1936,2974055),(1937,1333101226581344264),(1938,117659959255191),(1939,9335110967619613073595),(1941,76171182126824892834717764),(1942,208920095203436),(1943,13208949749344904855720),(1944,1139540462862434491),(1945,10201260117),(1946,14363033752),(1947,116559507521573),(1948,115461049714214774791528542),(1949,1697985713654440004),(1950,3431499767861029085228),(1951,76776124715054914449670331),(1952,986394983572717723),(1953,623994323983071168225315602500),(1954,1711499815500619836),(1955,1117024660258422892),(1956,1144031966519296126),(1958,9408924974858399916207),(1959,1116998269093740605),(1960,76170812957743043880452154),(1961,64685132263725575039074459),(1963,25234423929),(1966,986399931912011934),(1968,210564597424183),(1969,8117553791814291906722),(1970,77378373754336014710988969),(1972,864793391425626170),(1974,7822248233706993107080),(1976,886437612311621326649788203072),(1977,1058466873006899353),(1978,9408830389920308936850),(1979,1878139599186640964),(1981,1144052856300830844),(1982,102265185853589),(1986,66527701794872),(1987,9372026984762365960366),(1988,544997684500004919),(1989,1720507014486941758),(1990,1693459025222631545),(1992,138554573144173),(1993,8707723493685574607012),(1995,120960977461407),(1996,1135024767264555132),(2001,6369414459848786694579663816376346),(2002,129207314636955),(2004,990909028493410459),(2005,9445881504055223115934),(2006,74962256307206961366515768),(2008,9298158932676165722259),(2009,968380584794800279),(2010,945858734049547451274579796062),(2011,140754199961769),(2012,8191322743263917785246),(2013,136905372475575),(2015,8191345281054807646370),(2017,122060488286283),(2018,7047480482860056608904),(2019,122610245099694),(2020,986406529183105182),(2023,343043842402840009338468825077048245657747),(2025,9187564044324349452482),(2026,8117553783566612283539),(2028,8707921659766834151599),(2030,959377234770280594),(2031,1148554259388391636),(2033,927846539149631646),(2034,206716306726967),(2035,8670969634721742938274),(2036,139104932602009),(2037,8191345281054606319778),(2038,1148540515224240286),(2039,139104932602039),(2040,108208159095515022501929030),(2042,68726725050427),(2043,1612415123858505815),(2045,1053962722549948575),(2048,196279737876572),(2049,1148549312391004318),(2050,9408893440865653530778),(2052,873787398487720084),(2053,959374485789884567),(2054,8080547705979137245346),(2055,1860115304400543806),(2056,999919527222878402),(2057,1139531116543434899),(2058,959373384130732181),(2059,8855256880339204530230),(2060,72240918636317558076326038),(2061,122608030015637),(2064,1697926885688533062),(2065,1058464123221196983),(2066,7859231816388424515733),(2068,7084387493899240202298),(2070,990912328840593594),(2071,1058466322579832990),(2072,855786745148760218),(2073,106663500767381),(2074,968382784556253333),(2076,120960574529689),(2077,589325654989379256912983703718),(2078,9150643527433011765442),(2080,1058450378587398298),(2081,9408902456310104449197),(2084,1720477320760639553),(2086,55617081735402543207702664),(2087,115461271246282647860666462),(2088,7084387463658375430199),(2090,106663500800151),(2091,9372026982010768015528),(2092,8486367065098930667583),(2093,13577366650333441122352),(2094,1035950523265114306),(2095,8486470657790797430934),(2096,855784545655660693),(2097,77077507489113045598748862),(2098,1711473424000327772),(2101,963880283903557690),(2102,139654890127590),(2104,1148549312391266462),(2105,10201260105),(2106,14362542153),(2107,1134999473396588652),(2108,11364230282883770400827),(2109,508965587268329513),(2110,8228243272802927886523),(2111,69520392793304724877361301),(2112,4685981958109330333737),(2113,138549740404773),(2114,628928552280439175772295954490),(2115,13135162744458602962995),(2116,9445881510652829982910),(2118,767592344971126034494074978376),(2119,1139540462862295213),(2120,8633941017688607113279),(2122,7527140881267734954138),(2123,70730278001244872233148578),(2124,76171181910638918460375132),(2125,14832697541),(2126,1860017436120891414),(2128,1153061708514418895),(2129,76170407174420967644823707),(2130,579422437386238531228627591315),(2131,999919528095088794),(2132,14094393464882962882622),(2133,1135007169977983033),(2134,1414199006632304682),(2135,8191340774156578160792),(2137,873798943896707223),(2138,3137899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2266840 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14aa12cc25920d9 0x335c4e7c5311c8a 0x2e765ce88f6954b 0x241c4358e491109) (w 0x162c8114be9921e 0x20c4568859f07be 0x23e447a86250d92 0x964032855d11fe)) (q (w 0x3544444e11824a 0x23e409b88f69c8b 0x1fc00c88ff11ea 0x2b442cf83df09ea) (w 0xe3447a8eff1062 0x494032855d11fe 0x3ae416482591c22 0x2d765ae8f6c826f))) (q (q (w 0x4de09b82591cd9 0xf843c587591501 0x2c7c418882f0fc6 0x22f45b883371bbe) (w 0x23d445488f910f6 0x23da3f1c8ff1126 0x233447c88bd190e 0x1f8a643c7d71503)) (q (w 0x96403281370aba 0x2dc481486ce8fc7 0xbf453c4b719f6a 0x224c46688a9108e) (w 0x9fc603905094f3 0x20c43c08a789bbf 0x3afc47f8b711c23 0x1942ae87e3169e)))) (q (q (q (w 0x21ba12cc13704b2 0x1f8e44488551ba6 0x10ac21484650951 0x4dc12c87be9ba7) (w 0xcf412d852c826f 0x22a447e887b108e 0xfc45524259919a 0x14b627884f31bca)) (q (w 0x1efe79c90590d99 0x4dc552c2c90e3d 0xb246a88fc69bcb 0x1342753c4f31cb7) (w 0x170c15f82590de2 0x1e4c50286aa89a3 0xa6463589d5141e 0x281612d830d067a))) (q (q (w 0x13466f284d1026d 0x23fa635c0f50d51 0x21c5c244d189a2 0x1bc412c4b85801a) (w 0x134415f8a031d72 0x134647f81370b86 0x3d426f2c6f10555 0x3b0e46a88c50796)) (q (w 0x3b1627980790e09 0x370c4304ec9824a 0x13d26e1c8a910f6 0x15746e14ee980f2) (w 0xb7c5b48ec31d92 0x3794092858d09a2 0xaa40064ec3826e 0x162c2c68da1178a))))) (q (q (q (q (w 0x3a8c00642a9824a 0x36862b8856d0066 0x4942c5858d0552 0x4dc7618de504b2) (w 0x2fa65f488b28553 0x2da45f48a0510f5 0x4dc73f82a9024a 0x2e642794be989a2)) (q (w 0x391c3f2855d0f1e 0x96c14d816715ae 0x21c442b88ad0c5e 0x392443a4b999156) (w 0x2fa446788d110b6 0x13440928b691732 0x142445e4b698552 0x5543374b99908e))) (q (q (w 0x22dc46a830d18d6 0x2e64451884110b6 0xaa409b8e7f09a2 0x211a154c8ff16d2) (w 0x2e64466466f8a12 0x162c6d08cca96d3 0x10b25f4c1250b1a 0x14a4712844b08ba)) (q (w 0xbc435a8bc509de 0xfb40068ee7028e 0x2fa41768ac307e2 0x170434e8e7f1d7a) (w 0x1ad609282a9026e 0x2b8c62d81510fe5 0x340c3c48a0b141e 0x3d4412d8167079a)))) (q (q (q (w 0x241c459886b110a 0x174c16f8dc311aa 0x21b44d0888682a3 0xf7c02681511212) (w 0x32c03c84f50096 0x3b142ae858b001a 0x39fc14b86630b1a 0x1a7435a84d105aa)) (q (w 0x49415481370b82 0xaa65a082f682a3 0x1ad4268815100dd 0x4dc5528e6d02a3) (w 0x1484108803289a3 0x4dc3788dcd12be 0x54403285710ada 0x96447f46b5824a))) (q (q (w 0x1fce2e182be84b3 0x21544378d2117a1 0x3dec1c880d51c8a 0x112a12cc2590fe6) (w 0x2824074852f0782 0x268635f86bb16ce 0xe4406a87e31129 0x1af40fb86870c3a)) (q (w 0x2ef42538a090b86 0x26842a5854d12be 0x96437886b51406 0x15b42ae813709a2) (w 0x4de092815100ca 0x22a443d8b6110c1 0x5e40d741519126 0x251c6134259848a)))))) (q (q (q (q (q (w 0x1a2a1c8c07f0596 0x155c37b824f0b86 0x119c23784970b16 0x14a4061835d0ab6) (w 0x3422183f70a62 0x396c6a883510066 0x2141a9880b184e 0x49409b82c5143e)) (q (w 0x110e37986b886bb 0xea4268c6f720d9 0x86c11082f916fa 0x309c1468145030e) (w 0xd7422182c5024a 0x130a10dc13706a6 0x30144af81530492 0x1bcc531831b1bfa))) (q (q (w 0x27840194153859e 0x27ec065835706aa 0x2e6c0a9906c86bb 0x318c1444153826e) (w 0x3014561835706aa 0x4943798e770886 0x255a144c21b026e 0xa2409b812506ba)) (q (w 0xa240a9806e8513 0x346441841538436 0x41b210dc8ff1dfe 0x8430d42899bba) (w 0x29fc09b435d8046 0x186e5cd8e6c8987 0x130e09b81530986 0x1afc1908d291ab9)))) (q (q (q (w 0xeac167806e8d17 0x1a2c4af8b7303f2 0x31846028be31fde 0x4dc83686f314c6) (w 0x4940a980650ae2 0x54c09b861b0986 0x12744cc84f080df 0x15bc3728b370dbe)) (q (w 0x35440428fb8826f 0xda41648ea706a2 0x494037856f00ca 0xd466d98ed882a7) (w 0xc3439a81b3161d 0x14a44548bc51216 0xd444a0848f1f22 0x3b1c30e815311fa))) (q (q (w 0x1bc2b78065026e 0x35d465f4153824a 0xeae017897106da 0xd46092835100dd) (w 0x228446082991d01 0x3952261c25b1186 0x2352261c4c30fa2 0x241a30dc8a313ea)) (q (w 0x186c26188ab13ea 0xfdc0349063065e 0x15bc76c84f307be 0x21ec7c889910a66) (w 0x4dc1a8894102a6 0x494037856f00ca 0x54e1ac86de826f 0x4dc37585910d2d))))) (q (q (q (q (w 0x1bc2b7806519f6 0x3eac36f4137824a 0x5c34a842c86a3 0x130e1c88eb91bf2) (w 0x23da2c8c7ef1229 0x167c3ef85911c9e 0x2aec72787fa8b23 0x240c43189071202)) (q (w 0x21c75f85911156 0x381c7128f910986 0x348c5c08fb10c3a 0x38a41d5803306d6) (w 0xfc470786e50dd6 0x4dc76c84f307be 0x1bc2b7806519f6 0xa642274065824a))) (q (q (w 0xf24426406f84b6 0x96c6f941259092 0x130e69b88dc826f 0x2ba22c8cf210ba9) (w 0x173434b461b8efa 0x1ad61678f648d17 0x7340e1843f0019 0x2f2417b41c392d6)) (q (w 0x30c08746b983e6 0x381c17c82f10356 0x43e0168031044a 0x1f8e14a8d4f05f1) (w 0x8b23f7cb8b0d99 0xf9c435490b8366 0x213a1f3c9151166 0x7dc8514125824a)))) (q (q (q (w 0x213e81d82f105f2 0x35424a0c48b0845 0x266601989478592 0x21924d0cc191c61) (w 0x1ff44128abb162a 0x27ee1648b7693c3 0x23fa286c50d11fd 0x25ac66a4a7f98e2)) (q (w 0x3d742944aa580ca 0x23e2574c031005e 0x32c44af4b0f8bda 0x340658fb112d6) (w 0x2d0603285870b12 0x37f25bec3fb09e1 0xb3c5dc4b8b8de6 0x2fa637989dc977b))) (q (q (w 0x6a260cc5bb1841 0x6a6167817b0486 0x2eb2630ccd500c9 0x405c27d4c6387e6) (w 0x197e115865e98e3 0x32c3b5c76b1625 0x1942c28c61154a 0x2c4e0e382f6954b)) (q (w 0x207c4de8a7f0d95 0x3e4447f88fd0d4e 0x348664f8f349a33 0x1a72694c5ed10cd) (w 0x306469bc5b3050a 0x2e9c101837b1dba 0xbc5a08eaf1b56 0x25ac23085850062))))))) (q (q (q (q (q (q (w 0x32c298848b091e 0x1942c48587001a 0x3dc6d54b41954a 0x156e719855b03aa) (w 0x25ac29884611682 0x16242c2800d0196 0x19455280310b0e 0x2d060118bc2954b)) (q (w 0x1dae065876b12d5 0x234c42685091185 0x354653388e09787 0x1b222b3c56705f1) (w 0xb42b34af995f2 0x35d6518800c9abb 0x28c26d0cf87044a 0xcc2d9800d0442))) (q (q (w 0x197c2d94da19b42 0xdea32fcda1142e 0x3406585671a6e 0x2a9432f8031092a) (w 0x1942c285890b0e 0x1fa42ed88f68cbf 0x34de47f8d81105e 0x1e04139908711ed)) (q (w 0x29fc69b4da18fae 0x36046d088309a6f 0x21b42f68cfe9b43 0x368448b88b51222) (w 0x34dc0d98a31065e 0x366c1c882d3085e 0x1bf4293829700ce 0x1a7417d804d01e6)))) (q (q (q (w 0x13bc154804b0d2e 0x3401985830196 0x2a942ae865f0922 0x1942c285890b0e) (w 0x197e1bd85668a4f 0x176a67fc95f1789 0x23dc19e86cb216a 0x23fc53f88a909f6)) (q (w 0x161467f8d9b085e 0x6cc0658cb10b7a 0x176e0328cd51462 0x1b3c418878b1511) (w 0x23fc53f88a909f6 0x176c19784f500d2 0x16f42c28aa50aba 0x15fc15480650b4e))) (q (q (w 0x16142c48aa50cbe 0x1942938cd50196 0x149c60c806489f7 0x15b47f18e728bb7) (w 0x16a466a84fb0bb6 0x13ee0328aa50a4e 0x298c18d8ba71b55 0x159c299832f1a32)) (q (w 0x15fc00680cb1faa 0x16142c48587154a 0x1b22293c06509f6 0x31ac40f89bd14fe) (w 0x110c17d88ff11fa 0x32c01983550552 0x1574293856d19aa 0x13ec0328585154a))))) (q (q (q (q (w 0x1a7404f801689f7 0x27e1fa82ed09ea 0x149e5a08bc52149 0x32c32f80310552) (w 0x16142c4858719aa 0x176e27d8e7f00ca 0x16d42ed86f70d2d 0x1a122edc06509f6)) (q (w 0x5f4128833b16e6 0x3f542d985671c66 0x124424384950196 0xcee2c1857f001a) (w 0x335401983651e09 0x161c552833b0ada 0x1942da85850b12 0xcee2ed84fb1cfe))) (q (q (w 0x176c19d86f71361 0xcee03284fb0b6a 0xcec064811f1ab9 0x19455285890b0a) (w 0x13ee23384a88677 0x156a2edc36b1cdd 0x1954222843b166e 0x32c4b580330a62)) (q (w 0x19419d85db000e 0x19221dc06519aa 0x1b94293455b9da2 0xaa41b58d231d62) (w 0x156c00480cb0066 0x10ec2b980650b12 0x3ac47f6443b8676 0x194376835919f6)))) (q (q (q (w 0x357221dc43b0676 0x1624064852786da 0x10ec2ba836d1e26 0x38da21dc0650676) (w 0x15d46bd455b888e 0x344454846cf8dda 0xf940b382a700da 0x42844b280329463)) (q (w 0x2b8a4b2c6cf0dda 0x21ec56b87df1416 0x298e7c8886111ea 0x1b7c1d480ef17c5) (w 0x1bb41b086b50486 0x27fc80c40ef859e 0xd7c162856f0dba 0xea636786ed155a))) (q (q (w 0x137435ac6130141 0x1b6c2478e36954b 0x1bb454a8982955b 0x1b7430e8a629307) (w 0xea4019836101de 0x25943678cd90dda 0x2ab2077c9571306 0x1bb4077857319f6)) (q (w 0x382c56140ef8d9e 0x3bc36786ed0066 0x15cc67d804281df 0xca077c6ed01de) (w 0x1bb40778d770d9e 0xea42b98a188753 0x137a077c6ed01de 0x24442343a9a00a)))))) (q (q (q (q (q (w 0x2a0c037833113ea 0x2b4438d8f7110f6 0xc1483288251052 0x137a4b2d06b1f32) (w 0x151c35f8ceb1ad6 0x109427d84d69307 0x1341d449f58142 0xa641ee8d3d0162)) (q (w 0x14cc5688f7110f6 0x3bc6f88965104a 0x3e442b7906b1f32 0x35ac05084de8753) (w 0xbc410f822b021e 0x298c00c83a920fa 0x3bc36f856f1ad2 0x89456189830c26))) (q (q (w 0xb430e822b1c0e 0x15bc6b48a631936 0x381c56189830dbe 0x43e016861d0456) (w 0x259634b8c4d1549 0x362c30989f50b99 0x1a6c05286971a02 0x33ac542498392ca)) (q (w 0x15bc087898313eb 0xb52087c22b0dbe 0xea434b869b0b8e 0xdac1b78b6d01de) (w 0xea61828f688457 0x383426b8533089e 0xa5c5a7804d18e6 0x8ac680869b12ca)))) (q (q (q (w 0x1b741b5836f16da 0x43e077810f0db6 0x2252115cd950141 0x225c4834983a0f2) (w 0x5460a888f4912f 0x14cc27b88250f16 0x215c518887094c7 0x22ac41e88a51142)) (q (w 0x13245318896954b 0x8743e085c31b2e 0x385c3268a130182 0x3bc0878eb716b2) (w 0x1b742ba83728183 0xf044e7410f9312 0xdcc36c81170a62 0x3bc08781950f83))) (q (q (w 0x65244bce690182 0x65606088971dea 0x65432e8e8d0db5 0x15cc02140c18182) (w 0x5040ad41958182 0x13f430982570402 0x340464089648283 0x65417582ef0282)) (q (w 0x123c29485311d2e 0x15cc85086df0db6 0x30607780c10062 0x3a5c0a0cd9509ad) (w 0x88c10e87cb0c12 0x1b7485080ef021e 0x38fc0608eb70c7e 0x43e73480c114a2))))) (q (q (q (q (w 0x6560828d950bd1 0x1b7407f857520e1 0x4043a142eb8dbe 0x34f419a80d7006e) (w 0x29a404785f91e06 0x39040b0829705aa 0x1304287832f0d36 0x43c5b68e0d169e)) (q (w 0x40606082eb01de 0x1b6a087c6511301 0xaac2b4810f1882 0x40606081010557) (w 0x1b6a175c3711fd9 0x386c1b882eb2006 0xbac48286de85d7 0x40606081011c36))) (q (q (w 0x2d3c41287811b49 0x34f444442eb8f52 0x23f4175c2eb066b 0x1374299804d0e87) (w 0x17a42f58d9509ae 0x2db434d87f5052e 0x3bc2ba83730446 0x40464d80c10db2)) (q (w 0x225c83886dc912f 0x10c06085730aea 0xaae15580c08087 0xb2434c8e8f001d) (w 0x40415580431c36 0x20843c440438182 0x224c4238a6b05fe 0x189a060c8db10f6)))) (q (q (q (w 0x23e2080caa1029e 0x23f406082ab8bf2 0x1bac37280ef1152 0x2086021856f0d33) (w 0xf7441280d70e19 0xa6417f8df1100e 0x225e02e84dc8e1b 0x1343eb825309b9)) (q (w 0x17e449e8d3d104a 0x2eec14c82d30d3a 0x23d447c887b1126 0x2416700885284a7) (w 0x1cfc38683b30b25 0x1d34412803b0fae 0xcc42fc893d07ba 0x2d3c0b08e41120a))) (q (q (w 0x8f4116403b9c76 0x94c454474d838a 0x1b94077882111fa 0x22f2129c0430dd6) (w 0x3a5c64a48218a06 0x29dc7794905a14e 0x259665f8ac31c6e 0x141234cc6990085)) (q (w 0x224c13183311656 0xa5c279806910f6 0x13417545058d3a 0x17e46d183c309ba) (w 0x1a7414b8505115e 0x335c295853311fa 0x1b94077869909e6 0x94c00780430dd6)))))))) (q (q (q (q (q (q (q (w 0x21c46aa885685d7 0x130472081610076 0x1bac3728e0d011e 0x1a74169804301de) (w 0xee1758253001e 0xc34412826f0201 0x236c43d893d0bf2 0x10c37588f911ea)) (q (w 0x58665287a88203 0x96c54881551325 0xbae01789cc84a7 0x3b609680ed1d29) (w 0x15cc2228fa50a61 0x1a6669180330a0b 0x22a2175c58d05d6 0x29f2080c0ef0202))) (q (q (w 0x27543fc89938a66 0xedc80847f99416 0x96c14c8ca4939b 0x298e43d830d0f52) (w 0x22a2037c30d00dd 0x13740268f9114c6 0x22024e6c4f1139a 0x14cc4e6488180de)) (q (w 0xeac34c80ef1322 0x15bc02186e50dd6 0x27a24e6c03b0202 0x2b443ff859f10fe) (w 0x14cc3588825104e 0xbec5a0844b0a52 0x7345c082f10c3a 0xcc7c8800d06d6)))) (q (q (q (w 0x39ac1f68ebf05b2 0xf7c34c89cd0a5a 0x138c2b784f10756 0x1bac37280ef0202) (w 0x1b9447e803b0086 0x2544430403b8086 0x4067c8893b104a 0x15d436b8e210065)) (q (w 0xb240ab82d98ae6 0x1b9437588a90202 0x55e021803b01de 0xda45618cbf0111) (w 0xb2416c81571d8e 0x22a401d86e50202 0x22607780430dd6 0x18740af85a111e9))) (q (q (w 0xb640078ec71bf2 0x14cc3d4882515a2 0x1a742e680a109ae 0x3e4430980890596) (w 0x1bac454803b0dca 0x20da044c0ef0086 0xda42b44101855a 0x5e43a68e9682af)) (q (w 0x1b4c3fa8033205a 0x3c2b985750dae 0x1bac165869d0b9a 0x10c372803b02ae) (w 0x173416c800e8ad3 0x1b940ab86eb0d3a 0xb66044803b0086 0x1b8c100836f04ad))))) (q (q (q (q (w 0x14c42f185df0bce 0xc9c37584dd1902 0x10c372803b02ae 0x404234cc90501de) (w 0x56c2b486990b16 0x15a601d858d0592 0x34f43d48dbd10a9 0x35242f583350e9b)) (q (w 0x1374019804d008a 0x15142c58d99001a 0x1fd481685331d2e 0xc9c2b485730aea) (w 0xb6414b82c902b6 0x10c372815701de 0x22601d80890b1a 0x22402186e511f9))) (q (q (w 0x37e40a28d388113 0xa3216cc00f1d8e 0x3a5c0ad83271df2 0x184c05084d7190a) (w 0x3bca19ac69d1d72 0x41f419a45699586 0x15cc2ba86d70066 0x1a7405084d705b2)) (q (w 0xec0448eb901de 0x10c37586e50c26 0x51c0a287e2866b 0x22723d4c3690b1e) (w 0x1f8e459886b13b2 0x136c29990991b46 0xf0c1e887a918e6 0x3e4419a82cb0ad2)))) (q (q (q (w 0x10c37586e501de 0xcd601d80891d72 0x1c1626e805d0e09 0x1084006805d015d) (w 0xa3a3d4c70507a2 0x1fd626e8ef3008a 0x14cc84c8e4d0fc5 0x2842f585df205a)) (q (w 0x1b5c07687a90fea 0x3bc34e82d90aea 0x3ae419a858d02ae 0x1b94375803b0112) (w 0x245ef42d98086 0x56c77986990852 0x22475c83350b1a 0x3af402186950596))) (q (q (w 0x374a2efc03b05b2 0x2a7444e469999ce 0x368c3d4c8b310d6 0x3fc299832f2132) (w 0x177c1e186991286 0xa5c16586951d7a 0x3ae419a815705b2 0x1bac37280ef0112)) (q (w 0x418a044c03b0086 0xec2e48369077e 0x3fe044856f09e2 0xf0c17d8ce50d61) (w 0x3bcc39a83e70a66 0x3e4430e8965192e 0xcc2c68b81044a 0x39ac6658eb91cce)))))) (q (q (q (q (q (w 0x13cc041808501fe 0xec044856f1862 0x3bc02186e50dd6 0x41f42d286e28077) (w 0x334a021c03b06d2 0xab43a640899eba 0x10c3f188a910c2 0x135c26e8533009a)) (q (w 0x1b947c886130142 0x305c3ca8bb90d3a 0x159a021c03b01de 0x16241478ecd1a9e) (w 0x16a414840ff86d2 0x1a7426e8ef3008a 0x2c6443041578076 0x22471b42d991ee))) (q (q (w 0x55e02181568113 0x1e5434e8c4d0d69 0x10c07f815718e6 0x41f47d840438076) (w 0xda454284d71de6 0x184c7e740ff8596 0xc44c481d704ae 0x2407789cf03a6)) (q (w 0xcc1b7898a82af 0x1140ab85730aea 0x137477985451902 0x16240ad8a8509ae) (w 0xb2416580ff0076 0x36642a28f6281ff 0x41401d85890b0e 0x36642a2902c82af)))) (q (q (q (w 0x3fc0828157066b 0x10e01d85850086 0xb6207fc0ed1b1d 0x16964f083e78fae) (w 0x16942d4caa310ad 0x177e44088ae8b4b 0x1b8c30e83ff0b4a 0x14cc02680ff1872)) (q (w 0x135c26e8f910036 0x3bc3ca8bb9150a 0x58207fc0430076 0x206c0b0c25b061a) (w 0xffe47e85a910f6 0x10c1ff85df1229 0x14cc54280ef1f22 0x2ee426e804d09ae))) (q (q (w 0x182a1ffc03b0f2a 0x2ee440685750036 0x10c01d80ef01fe 0x1696322898881ff) (w 0x22a207fc0ff07fd 0x3067c888fd0182 0xff21ffc6eb183d 0x19545a243fd8b0e)) (q (w 0x45c2c389ce8b53 0x1b9435a45df8dc6 0xec1ff869b0d3a 0x2d5c01940ff81fe) (w 0x182e36b907c87ff 0x135c3058c412111 0x58443d460b8076 0x20f43fc87ec8d6b))))) (q (q (q (q (w 0x1ad44528871115a 0x3bcc7d8832f11fa 0x3e4407f82970086 0x13429980ef150a) (w 0x3fe30584d709ba 0x137407f805d1da1 0xffa07fc03b0b12 0x1bac8508645093a)) (q (w 0x16ca07fc03b01fe 0x3bc06043ff82f6 0x10e54280ff0086 0x10c060c05d19a9) (w 0xec4cd803b09ba 0x28467586128087 0x55c02140ff8d2a 0x55c082833482af))) (q (q (w 0x161401d40438086 0xec2c2804282af 0x55c3b5800c8087 0x13c41fc83fb0b12) (w 0x38b219ac03b0ade 0xe0422589cf0046 0xfe419a85850c17 0x15bc27984f107f6)) (q (w 0x135a021c03b0086 0x32c83e83359e2a 0x16ec34b86d71da2 0x55c01d85890086) (w 0xfbe1f784228e9b 0x135c2a2800d0952 0x12a3f1c76b1fba 0x32c045842909aa)))) (q (q (q (w 0x3fac0068ebf0336 0x3a6c7638587030a 0x1f8c017865507e6 0x16240ab874d0bb6) (w 0xec2dd8eb70f9e 0x3af43a141578086 0x151402684a9085a 0xa5c26b84dd0a66)) (q (w 0x1d0e672837c830b 0x221444e83310f51 0x3afc3a189151166 0x1f3c14b804b17c2) (w 0x136c29983c31f22 0x1e0e3c187c68e9b 0x368c435890f113a 0x368c45947a9a132))) (q (q (w 0x3ae416590990f52 0x148c29983c30e9a 0x3e440c28c7309b6 0xf4466985bb0f9e) (w 0x1f3c0778573030a 0x1b9475b8f9102ae 0x10c01d85bb0d2e 0x6141e18f428e9b)) (q (w 0x3e440ab87cf01de 0x16ec34b86e51d6e 0x1b8a0c2c0430076 0x19542d48e9b050a) (w 0x16ec077874d030a 0x55c01d80430f9e 0x24e2077c03b0b0a 0xec02180ef0ade))))))) (q (q (q (q (q (q (w 0x23ec55788608077 0x3be01d8da68087 0x246414c8f4f100d 0x17cc48c41579106) (w 0x16247ba4185921a 0x1ea653e8b2c8e9b 0x41f23f1c96b0e99 0x37c444947ed86d6)) (q (w 0x21ec5af88a88feb 0xff61fe85b28ff3 0x215240dc6e70991 0x21ae6f888891b7e) (w 0x283c4ea84f71009 0x20163778d7689ef 0x21fe36d83610e01 0x17d2440c6571cde))) (q (q (w 0x14a4018802d1686 0xe840cb82008beb 0xbc2ef41978492 0x25462d584f0920b) (w 0x1f8a4b2cb7d0065 0x25c459f80330a8e 0x1f8e2b785db0076 0x1f8c32a876b19a9)) (q (w 0x17d23f1c0ef0ade 0xec01988810a8e 0x15bc5be856f120a 0x13ca2fac7e301de) (w 0x262e27883f90c16 0x3bc2fa856f0caa 0x31c4e745f58fc6 0x176c4b889648fc7)))) (q (q (q (w 0x17d407786450ade 0x16a476e808892cb 0x2262b7803107f6 0x191450986ef1316) (w 0x3bc2b789650bea 0x15bc2fa8645120a 0xca2d4c58501de 0x33b435f45f596aa)) (q (w 0x262e01d8a3692cb 0xbc24e6cb6f1971 0x278601981cd1302 0x92c0d881fd0d09) (w 0x28de491827293d3 0x16a44c5899101dd 0x13f637484fc9323 0x28da1cec39d0e69))) (q (q (w 0x253427b886b0d4a 0x1a9650789d5169e 0x2302435c6ef0dbd 0xf6a4a6c8df1482) (w 0x3b1c658864d0c96 0x7b40fb8daa87b7 0x74c29884830d0a 0x21aa51bc0cb0ed6)) (q (w 0xeac1a8486b86b2 0xf6a1a8c03b0e02 0x151c47e43db86d2 0x2bc453e4a639322) (w 0xf6c531892311ee 0x14cc4c585a906a2 0x26442a380ef1d2e 0x3bc4c585a90b92))))) (q (q (q (q (w 0x137404e8e4a86a3 0x124c1db8033047e 0x27b427884f320c6 0xc5c4358b810756) (w 0x3a5c4c585a906b2 0xec4c8854701de 0x262c2d485c906a2 0xd4601d88fb01de)) (q (w 0x2fea1d5c2fb13c1 0x25344804991997e 0x17bc2c88bca929b 0x7b434245918c3e) (w 0x1ba46084a638bd2 0x15c6da901094d3 0x2e041b087010a8e 0x194c016803b1426))) (q (q (w 0x369c4c583511a46 0x183484740578076 0x7459f8a138a8e 0x2a7601d83511316) (w 0x15c54e86510cd1 0xd444c5801d1426 0x284e54b879280af 0x14aa54bca4111b5)) (q (w 0x17240774a9d81f2 0x15e4c585a900ae 0x1722551c0c70a61 0x1b8a2d4c98b0b52) (w 0x172631f85051302 0x19f21a8c3511316 0x16a4077467d9b6a 0x2a1202bc05706a2)))) (q (q (q (w 0xf5454240ef87a2 0x366c4f0800c86a3 0xd442258eaf0b53 0x15d42b9805701de) (w 0xf5439840ef8c26 0x1b0c757831d0e63 0x16a2077c0ef00ae 0x161c500844b0632)) (q (w 0x15c01d86dd0e02 0x3bc1b585750ae6 0xdac38086dc8b53 0x15a077c03b01de) (w 0x32398c0250e62 0x15d418c89e11bd2 0x1cc456180570ae6 0x15cc01980ef0b52))) (q (q (w 0x172a077cd970aea 0x16a62118425002a 0x2fdc7a38b0320ed 0x1a9c7f845cb9f22) (w 0x204440b89d512e6 0x16fc47a8f570e63 0x54212842d07be 0x32724c5cf910b96)) (q (w 0x545bd81790132 0x1c04021823f0586 0x13744c5836f0dba 0x266299882d1f22) (w 0x547a38da320ed 0x8fe6c68179905a 0x2641e180a119aa 0x14cc2b780570076)))))) (q (q (q (q (q (w 0x15cc2a284a91d2e 0x3bc2a38f910c26 0x2662ba85730066 0x262c025c0770095) (w 0x3caa161c82d00ba 0xb340a48fad1956 0x540d781ab052e 0x172a11ec23d02f6)) (q (w 0xf0c416823d0096 0xf0c63980a1047e 0x26401987ed0586 0x15d42b780570076) (w 0x12a42918e970a66 0x3e4430985730a8a 0x185a025c0ef0a8e 0x1aec35f835103fe))) (q (q (w 0x3d4c49140998a8e 0x3ddc4088693186a 0x3481689e10632 0xf441ea8c531e2a) (w 0x15cc2b784d70786 0x1b4c04c86d90aea 0xec37c804b00ae 0x5484140ef8ade)) (q (w 0xf7c2ca837d084a 0x20443988a0b13aa 0x1a4c14b828c83ff 0x20b447a898b03fe) (w 0x14cc04c8f9120fa 0x2840bc869883ff 0x151425481ff0786 0x1b642b780ef0a66)))) (q (q (q (w 0x184c2ba85731c0e 0x15c36980991f22 0xcc01d804b0cae 0xec47d85750ae6) (w 0x1a4c2f589688097 0x13f475789230d86 0x29dc76383c31402 0x2cfc294805709ae)) (q (w 0x14a401d84d714ee 0x176c01940998096 0x17544c78f4481df 0x2940f683a082f3) (w 0x261c84a8319024e 0x14c44e78701077a 0x3bc1b680c9093a 0xec59f86550952))) (q (q (w 0x15c2a385451d2e 0x241c55f8ff0814b 0x36ba077cf9120ee 0xa7c4dd41ff8292) (w 0x1652077c88501de 0x27f4349892303fe 0x3bc52781ff8fae 0xc42548f910c26)) (q (w 0x14cc2a485450a8e 0x4182077c0570132 0xdac0778c6d0452 0x26405285470076) (w 0x197459f40ef8096 0x2642a3804b047b 0x12242d4423f8076 0x151c11f8b3f0926))))) (q (q (q (q (w 0xec02b804b0132 0x12c26e80a501de 0x24e441640a58132 0x15a402580570076) (w 0x195414540a5814a 0xec2ed8b3f14ee 0x24547c4888481df 0xeac35842c3921e)) (q (w 0x7fc3b58825001a 0x2fe20ffc031005a 0x3984298435192d2 0xd4400a8df51e4a) (w 0x7fc11f802f1cd6 0x15142a485330586 0x15c1e883c31f22 0x184c05080ef09aa))) (q (q (w 0x12c04c8547014a 0x1c040e3839c847f 0xda436f858f028a 0x8f601d823c838f) (w 0x8f41a8ce6b1059 0x71c161823f03fe 0x2941e183d101de 0x14cc02580570076)) (q (w 0x184c2a28e970a92 0x23ec04c85471f22 0x70c69640998076 0x3be1b58642814b) (w 0x33520e1c2cd171d 0x66410041c793be 0xe5c1c78eed0b7e 0x1b8c24587010b96)))) (q (q (q (w 0x74c22586db18da 0x16240eb8ed10012 0x184c2a28e970a66 0x135c2a388810132) (w 0x14c471380570076 0x38da0ccc04b038e 0x12c29881991322 0x37d402141c78132)) (q (w 0x31c02384f3105a 0xec2988381038e 0x152404c804b00ae 0x10e26b85471f22) (w 0x71e24583bd139d 0x10c71385250846 0x12c02b8199001e 0xec47d84d70132))) (q (q (w 0x6666398c4c8087 0x1fd20e9c0430132 0x29dc63682c3179e 0xf0c025803b0a52) (w 0x2640e980431f22 0xe4c1cc8a8683af 0x241437186db06e6 0x12c49c85cb1102)) (q (w 0x75c29981d30132 0x33520ffc03b00ae 0x195401989cf018e 0x220402183d103fe) (w 0x15c025803b03a6 0x182c7fd8e5c83ff 0x31b432a8033139e 0x12c01d888103fe))))))))) (q (q (q (q (q (q (q (q (w 0x15c02183d10132 0x1d0c16141ff83a6 0x29dc71b423d9f22 0x8f46368ac3197e) (w 0x74c0eb853303fe 0xf0c04c804b0076 0x339477d404b8086 0x243448985ed03a6)) (q (w 0xec02183c30096 0xdbc77b40438132 0x10c2c687048097 0xec2b7882c8133) (w 0x13cc20140998132 0x10b402e809b0ab6 0x3c02b84dd0846 0x74e43f86e28137))) (q (q (w 0x151c01d81d78ca6 0x141433441ff8086 0x362c211423d8086 0x38da11fc00f0952) (w 0x26a161c02f088a 0xb0c254823f1c46 0x151c2a28057047a 0x135c0ff80430b0a)) (q (w 0x20b204dcef30132 0xec04d823d912e 0x39ac3d984f2847f 0x7fc02b809b047e) (w 0x10a04cc09909ae 0x3fd448c409b92ae 0x161402141ff9136 0x75e0eb8032847f)))) (q (q (q (w 0x5548418a3310cd 0x17e40ff42c38b2e 0x1be20ffc9131232 0xec2b7809b0a8e) (w 0x22646d1889c86fb 0x209c6f890aa872f 0xe5c7c285930fb2 0x17ac6ff81ff00ee)) (q (w 0x14cc29185212086 0xf0c6878e9f004e 0x15d40198d2307aa 0xdf402185730136) (w 0x20b401d80570132 0x363203bc56f0076 0x404c295437d802a 0xe5e03b809b0a8e))) (q (q (w 0xe5c01d807703a5 0xe021cec0430ca6 0xe6401980a9088a 0x1b6c38083630726) (w 0xbac01d805d0dc6 0x1dc04d882d0086 0xe861ce83970076 0x204450589d50585)) (q (w 0x5441642c397f2 0x14ac29986990586 0xe843288033018e 0x26c17581ff001e) (w 0xf0c02b83970086 0xec04c8077047e 0x2a8c0194099873a 0x26463686510bc6))))) (q (q (q (q (w 0x26c021803b073a 0x75a04cc39700ee 0x26473584f30102 0x10c02b803b072e) (w 0x3e32021c0770136 0x55c458407792d2 0x26e1228d7c8133 0x55e35288111869)) (q (w 0x10a20ebc7ed09ad 0x1340ab80151b16 0xb5c054415789ba 0x5412c41ff9bea) (w 0x13dc408423f858e 0x55c41642c3986a 0x8fc4ff804a82af 0x335429982c302ae))) (q (q (w 0x974535870c8097 0x220c11f882c82af 0x2094434878b02ae 0x67c25b84b913b2) (w 0x6144588a7d04ba 0x243444d891911c6 0x15cc26081d70096 0x17c2b785331036)) (q (w 0x10c26b8cd50076 0x10c32681eb00ae 0x107c6c7404b9d1e 0x5fc0b9868505ae) (w 0x33cc42780a10482 0x30c0e68bc9065a 0x206c01d836b13c2 0x19342ba85730ade)))) (q (q (q (w 0xb5a0abc0570086 0x5ce05480a7002a 0x55c81641cd9046 0x15c1e8800d18a6) (w 0x15bc416804b1e2a 0x10c32681eb0076 0xdbc0bf822c82af 0x75e1b5903082ff)) (q (w 0x73667981cd1059 0xb5e5fc881320ed 0x246444184ed10d1 0x1a0c2f582d71136) (w 0x1bbc1b083d900be 0x5fc0eb81cd100a 0x148c26a82410382 0x55c29985491d2e))) (q (q (w 0x206c2b7864d001a 0x12c1e8803b0086 0xbc2025ce8f00ae 0x16dc2d941578442) (w 0x3d345a0417f8c8a 0xbcc22584a508c6 0x15c0658d9b06d6 0x70600480431036)) (q (w 0x12c2b7803b0479 0x7340e08be4839b 0x15cc2ba804b0066 0x17e2db805e8383) (w 0x75e0bd80150355 0x16cc0fe84110d09 0x75e120817b03ae 0x226c48c8cad1161)))))) (q (q (q (q (q (w 0x75c11ec2c310d2 0x193401d805f0b1e 0x3a5c0e6853300ae 0x15d401980090fda) (w 0x206c02580070ae6 0x15bc41681c10086 0xcc32681eb0076 0x12e02185730aea)) (q (w 0x2c420e0cd9b2059 0xb429586e306d6 0x73602580430c9a 0x22c4441897b02c1) (w 0x1b8a0b0c919030a 0x10c025864d06d6 0x21c4db882c83af 0x1b8440d823d1992))) (q (q (w 0x3340e38d130a66 0x12c0eb8e370a92 0x17c32681cd005a 0x33601d80570086) (w 0x15a0f5c12d03fd 0x7ac0ffc82d0a5a 0x2ca44e78f7d0587 0x75c68980cd0012)) (q (w 0x193437081cd0a92 0x12c02b8031005a 0x2502066c03b0086 0x32401981cd8946) (w 0x1b8a0ebc5290a56 0x275c3d442d786da 0x1340b088fd0d26 0x23400a81eb12f6)))) (q (q (q (w 0xcc2518e6b085a 0xf6c2a485331036 0x17c06681d71d2e 0x12c02180570076) (w 0x32c0e6853082c3 0x19cc21142eb8ed6 0xb5c29886df038e 0xbac0b080c906da)) (q (w 0xec02b804300be 0x75439a41618096 0x10c02f81d685d7 0x334025803b00ae) (w 0x3a5c1ed81fe83af 0xec021816103ae 0x12c021886b0096 0x19cc3228e3482c3))) (q (q (w 0x45c27986df0dc6 0x7340308f7d1c5a 0x14a429580f909b2 0x12c01d805700be) (w 0x1b8a07cc1610086 0x71c29841cd8096 0x33240e6811703af 0x17c40d8b35047a)) (q (w 0x334025803b0086 0x15c07c853302c2 0x19cc3e086de839b 0x192c11e8015085a) (w 0x10c02f881b039a 0x584066804b0076 0x73602b80f90a66 0x10b41cbc0150479))))) (q (q (q (q (w 0xdf411e439d8946 0x1b8c36f86450ce6 0x30c41ce803306e2 0x10c02f881b039a) (w 0x584066804b0076 0x3e602b80f90a66 0x58601d804b03fd 0xca0e6c17d1d35)) (q (w 0x15c1b881ff86a2 0x584066803b0096 0x3814416435181f2 0xd44371864b0066) (w 0x12c021803b02c2 0xca07cc0f9019a 0x1bbc36d43518fc6 0x35ec019437d8086))) (q (q (w 0x1bbc1be864b073b 0x12c02180cd01f2 0x248c79d8692819b 0x220c12d809881f3) (w 0x547a880f9030a 0x20b40f5842b009a 0x30c2518e6b1e4a 0x2d0c245874d0192)) (q (w 0x17c294852b12d6 0xf0c01d80431036 0x3b1c16f8057019a 0x2e0404640998096) (w 0x28da07ccec71f62 0x39ac792808d0d72 0x15c07c836b0066 0xb0c76380431036)))) (q (q (q (w 0x152474b84d505ae 0x12c02f8ec70132 0x3341ea803b0086 0x192c145408d80ae) (w 0x10c0468a770c9a 0x2d94046c0cd0096 0x182c0f54099819a 0xe5c7e240f997b2)) (q (w 0x1b8c7fd812d01f2 0x12c01d80431036 0x234639805707a2 0x33404c85490a66) (w 0x1b8c7fd81fe8133 0x12c04c81611a26 0x26602b80cd0076 0xa5207cc015014d))) (q (q (w 0x3407c816102ea 0xcc11e83511ff6 0x14c41c0894f0a66 0x29dc326864b0a52) (w 0xec0468c730132 0xf4402580431036 0x1862046c057019a 0x128c5308681049a)) (q (w 0x2663778a771686 0x29840198ffb0dbd 0x2642948e97049a 0xf5404686e10dde) (w 0x10c02f881b019a 0x12e025803b00ae 0x3a5c29082111d1d 0x236021804b09ae))))))) (q (q (q (q (q (q (w 0x15bc025803b2079 0x23602b808d07a2 0x23474b85210421 0x23602580431d1e) (w 0x3ea204cc24d0d05 0x14ac0258d23005a 0x2c1c43740cd811a 0x27544a5827f110a)) (q (w 0x3e65a78811101e 0x1a4c44d8cab1231 0x2ed4034829701f2 0x3e6416805d1bfe) (w 0x13c427984112015 0x52407c815a82c3 0xcbc0b083270402 0x1494342800d0dc6))) (q (q (w 0x8440e282410b1a 0x3a5c5d5812d0b16 0x344c06685330a92 0x206c0168d230dc2) (w 0x10c02f804b0c7e 0x336046803b00ae 0x334046867d0065 0x10a07cc04b1286)) (q (w 0x111453141618b92 0x15245d580330946 0x33407c863f1d2e 0xec02b804300be) (w 0x1740b941858096 0x4441b88e39105a 0x20427941738dc6 0x5840c2800d02e6)))) (q (q (q (w 0x334046803b00ae 0x12c31f858d0b16 0x1bbc04c408d8086 0x152474b8bab011a) (w 0x15c01d805f01f2 0xee021804b0c7e 0x10e35f89cd0d75 0x3f7a025c5bf07fd)) (q (w 0x1fe444940578076 0x23601d892080bf 0x293204cc03b1199 0x15bc6108f351d7e) (w 0x26401d80570876 0x266c032409991f2 0x26601d809900ae 0x192066c6e91c15))) (q (q (w 0x26402b80f98b0a 0x8d436340578076 0x294077895e8133 0x586326897c814b) (w 0x2cea0b9c36b08a9 0x2c8c2cf41858076 0x23d20e2c81712e6 0x1a4a0f5c0570bb6)) (q (w 0x236c47c881d038a 0x248c02b85db1a46 0x15c0b08173030a 0x10bc6e5417383d6) (w 0x23dc34985291022 0x37e435b829711f2 0x1b7c30e8e07014a 0xc40b081731d8e))))) (q (q (q (q (w 0xdac02b8d23005a 0x1f7c5918aea814b 0x23dc40e88fd1c9e 0x348c0c288db11f2) (w 0x7ac02b80a50bb6 0x2943268436814b 0x182a052c03b06d6 0x247476c84f307da)) (q (w 0xcc445441618076 0x2320b9c89310f6 0x294018805702c2 0xb42ad800c82c3) (w 0x203c4a58b0a830b 0x21d413182a51fca 0x71601d888d1146 0x142c2798079108d))) (q (q (w 0xcbc0e2858d030a 0x194c689808d1702 0x15c0528161019a 0x22a42f983dc819b) (w 0x61647e887b11ee 0x74a0e2c2ff0e8d 0x15c0b08653019a 0x98c1528b0a83a7)) (q (w 0x1b8468988851166 0x252c3298b81065e 0x98c0e241eb901e 0x1d640f5887b1152) (w 0x2e04197881113aa 0x15c68986e11242 0x5840e98653019a 0x29601d80a51126)))) (q (q (q (w 0x29443d8fe51151 0x194c68981d30dc2 0x13c2052c05702c2 0x23ea066c531038e) (w 0x61444940a5814a 0x6164e780b102c3 0x161c59b836f06c2 0x195c02b8e6f0876)) (q (w 0xc401d80a500ca 0xec05280650b0a 0x7160b685a0814b 0x71e11985f10ccd) (w 0x4f634f813d0315 0x7120c5c1cb0bd1 0x5cc13f41c58c52 0x39cc77541d390f6))) (q (q (w 0x3b2c76b89b70302 0x45c0eb89b683d7 0xec48e41d78236 0xec711820a83ff) (w 0x15c052808d0066 0x8ce69488648423 0x8440468c6f03fd 0x2260178088811b)) (q (w 0x23ea0ffc0c9139d 0xa74227408d811a 0x2cdc2d586968423 0x23402b86e500ca) (w 0x294019423d8076 0x19402b86e51432 0x3082120c03b011a 0x3fec2988e27175a)))))) (q (q (q (q (q (w 0x19459b864f1642 0x90408b823d0076 0x15c04686e50dbe 0x93601d8c20847b) (w 0x193c12081d70479 0x15c3728b370dbe 0x8f601d808d00ca 0xcc7128e2918c5)) (q (w 0x29402b86eb049a 0x8f4046803b00ca 0x15c50c80328483 0x23401d8065014a) (w 0x90404480328517 0x194052828b0dda 0x22601d808d0876 0xbc01d85df00c9))) (q (q (w 0x2340448057014b 0xa2e2dd83ee8483 0xbc21d8065030a 0x389412680890d9e) (w 0x15c01d823d1c52 0x273a0c2c08d0dd6 0xbc145860b1cba 0x15c7128e29030a)) (q (w 0x22401d843b00ca 0x93411e808d0dd6 0x9320c2c2410daa 0xec0328185182a) (w 0x2c40664185811a 0x8f4367843b02c2 0x23402b8089030a 0x75c05281eb0076)))) (q (q (q (w 0x19402b8089030a 0x223202bc03b011a 0x161402b40898f72 0xee01d808d00ca) (w 0x1bea02bcc151841 0xda436f408d8c9a 0x5863d0827c814b 0x361a0c2c03b11fd)) (q (w 0x1e2c0f241d78c42 0x9c40c78d0283d7 0x20a43c0878b0e36 0xc3419e8a7b03ca) (w 0x8f670784f0831f 0x9065e88a5320c9 0x150a126c4af11e5 0xc4c3c9872b186e))) (q (q (w 0x29f4546845704d6 0x36a40a785f713aa 0x13c13a428b9416 0x239a161c2b704c2) (w 0x90c0d742d78986 0x12b446c432782f6 0xec0014351895e 0xfc42bb84f08007)) (q (w 0x1af4237855486fb 0x15f401d85828703 0x5409e81ae872f 0x5dc0ae413d859a) (w 0x93c1668f1b0d3e 0x30e40cb4177802a 0x5dc0fe81ef03f6 0x3c6c34f8033024e))))) (q (q (q (q (w 0x541668327049e 0x65e08e839682ef 0x1c9a1cac30d0729 0x9e413087030616) (w 0xe865078793081a 0x3bc21d5c41b0035 0x38ac47e43d98dae 0x23d456f88fe87b7)) (q (w 0xebc1f543ef91f2 0x64c0498274875f 0x252c3b487851bce 0x24e12d87d30fb6) (w 0xf8e1f083e31265 0x30121ffc5fb1ba9 0x66c76744118dee 0x31342c08beb092a))) (q (q (w 0x269449c80450102 0x417427a44299ae2 0x3bcc022800909e6 0x153c1eb443789ba) (w 0x78c04384db0012 0x47451a84f088ab 0x124e22a8463805e 0x124c24eccc709e5)) (q (w 0x16f416484a5886e 0x326c34b869b1a02 0x31342a38c8a895b 0x18c0118d988987) (w 0xabc61540838106 0x136c2a78d9889b3 0x1274249808309ef 0x11a2041c5c70b7a)))) (q (q (q (w 0x2f44234c83115a2 0x20ec5ee8b1e8927 0x13f64288849109a 0x10da249c38d0925) (w 0x20e2de85c70106 0x21f2282c3bf0019 0x2b442cf90591512 0x142e82488310f16)) (q (w 0x1b2c454833d10f5 0x1412234c38d08d2 0x11a447f45058b1a 0xf7c63d88970a0a) (w 0x11a601286e50de6 0x1e2c282cb951151 0x1d94292c8310a47 0x1e42ae895711fe))) (q (q (w 0x11a427a84f100d2 0x2b6a234c6e50de6 0x157427883df0b3e 0x1e2c4b988310eca) (w 0x23fc282838d0f1a 0x9c1e9800d0b1a 0x1274030805d00d2 0x11a40d084d709b6)) (q (w 0xa4a234c6f30dca 0x16045778377033a 0x12444068a8519e6 0x1fc6188927093a) (w 0x1a542de808308d2 0x1bcc3728e2f0b8e 0x14945b84083895a 0x1adc1bd8b2511fe)))))))) (q (q (q (q (q (q (w 0x21c2c084db0062 0x1bcc2ae811d03c6 0x21c2234c0690dca 0x142e5a78ddf0a16) (w 0x142c3c588311b9d 0x163c5f8861d0a17 0xcc3598cb111fe 0x1bcc0038def0102)) (q (w 0xf7c73580690dca 0xe34285452589e2 0x1adc2c68b1311fe 0x1bcc006806309b6) (w 0x142e66b80690dca 0x149435b82a906e9 0x142c6f780810066 0xf4437986e5004e))) (q (q (w 0x39d41ef8e6b19ae 0x12941ea846909e2 0x1b0c2c68b6e8103 0x37bc6b590330aa2) (w 0x11a4040855109b6 0xf4414b84ad1c5e 0xafc34e82c9094a 0x4740f140818106)) (q (w 0x2046268547192e 0x20c34e82c9057e 0x11a6154837a8103 0x22ba285ceaf0f5a) (w 0x2f7447a84d9163e 0x2dc44188781169e 0x288c44a44fd89fa 0x20c456884fd1132)))) (q (q (q (w 0x142c27ec8ff16e2 0x15c40268c8118a6 0x1bcc3728c4d0986 0x142e2ae84a507aa) (w 0x157427a83df09f9 0x3abc179452589e6 0x1d2402685250a5b 0x4641bb83d50de6)) (q (w 0x13cc1ef850b0b02 0x129427a83f10dca 0x244465d8dac8a4b 0x124c1e189171212) (w 0xddc08c85250a5a 0xfc42ae850b0b02 0x20427a84f307be 0x1b943798e2f07aa))) (q (q (w 0x1a7416484a5095a 0x13f2040c083057e 0xf7c2ae858f19a2 0x24022903509e6) (w 0x6840268c81000e 0x20426b84dd1de6 0x12b437986e51c5e 0x20c34e82c9057e)) (q (w 0x124e23181e28103 0x94031800702b9 0x115227ecd990046 0x115627a84f1023a) (w 0xb412a85af0355 0x940318def0b02 0xedc1fd83d70046 0x41426184fd08aa))))) (q (q (q (q (w 0x1bcc71784d709b6 0xb2404084290032 0xafc25686e50d3a 0x136445442558106) (w 0x30ac41d44c39126 0x20c43c084c3107a 0x6445a788ff1b02 0x13cc1fd855d0b02)) (q (w 0x13740269033206a 0x16142c385891b32 0x9542a785470d6e 0xa5c16480810852) (w 0x1bcc041869d057e 0x20671784ad0dca 0x20e5a783a904e5 0x2f44418878111fa))) (q (q (w 0x9cc12d887a84ab 0x9cc18688fc84e7 0x20434e8297009a 0x9ce34e82cf1152) (w 0x22a41d4ca4710f5 0x23fc34e82cf0853 0x9ce139877d137a 0x18c1db802307ad)) (q (w 0x13c427980451de6 0x13c2011c2730aba 0xedc5f78087023a 0x137423583d70012) (w 0x8e011804589b6 0x13426d85330481 0x148c412406384aa 0x14144e9808284ab)))) (q (q (q (w 0x419429984db009a 0x1574279806904aa 0x387c179406380c6 0x3da440340839962) (w 0xbfc35642559a7a 0x12b65ee8bf284e7 0x229a261c35116f1 0x40a226cc879067a)) (q (w 0x232227ecc6717ba 0xec1a8c4c306a2 0x161447b44c398d2 0x211c53588928a17) (w 0x1562291c8a910f6 0x24b462845258042 0x18c42ea452d8d4e 0x11ac26d44338866))) (q (q (w 0x290c34e455589ba 0x12d43de455b8d36 0xe522b7c25b0ad3 0xe5619e829904b6) (w 0x368a149c35f0525 0x2bca2b9c71515f6 0xac40f245758a6e 0x53c61b87928afb)) (q (w 0xcc1b18b468b07 0x1bb41b1ce0b1c32 0x20f428488a28b53 0x2fac6e945ab9142) (w 0xfd42dd89390b6f 0x172e37288fe8b93 0x1b7a2edc03106f5 0x177e5ec86dd092a)))))) (q (q (q (q (w 0x178e45387c710bd 0x2522f8c4b513a1 0x854366460b8b7a 0x44c09742158d92) (w 0x54618807f1596 0xdc40e68032825f 0x3dc2ac41cd86de 0x137430cc46b06e3)) (q (w 0x2f3461e8c068c63 0xfd402580328c9f 0x26c2334c5770af2 0x2e4c0d546738dda) (w 0x2f605e852e8cfb 0x1a06236846f09ad 0x23ea341c35705e1 0x17b44dc46998416))) (q (q (w 0x7460e882f68d4b 0x221c4368b61113d 0x192356c909116a 0x30145cc45498a92) (w 0x1bcc1678b7f0d63 0x1ae621d88cd0aa6 0x2e62363c25b1589 0x2fb2367cc9b1a02)) (q (w 0x3ac45a846538ca6 0x260436aca1b0dbe 0x1b3c46646d99436 0x1be63128d608d9f) (w 0x3082380c2d31771 0x13ec6c6470d9d7e 0xbc408b837a89f7 0x1c3479a471585ee)))) (q (w 0x1cc655a82f28e1b 0x23341648b7f1731 0x96c6008a468e87 0x22a43a1887b0e8f) (w 0x1b3c37288ff0d72 0x10ec47484af0aa6 0x743919a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,136355080093915),(2,224854557343762),(7,1049465171914481850),(14,8670969634171584471212),(15,113262651236539),(17,5152348603592719004036372838555800),(21,222656339492894),(29,2089179),(33,77380587588830132409204922),(34,7933059328379114946708),(37,8781690621113876734121),(41,11363757330147246841881),(43,1153058409308405972),(47,11437846119095172792358),(49,5111699598719497942325816741306424),(50,136904634491092),(53,93696436745360302324047897),(55,563000535318716436),(56,1396163717603188767),(57,421968579764885573702909716409178833223698),(58,873787398823288983),(59,7084369463007654019140),(61,77077913330979721121816729),(64,1139547609352544425),(65,9298023808744224407701),(68,72543371434126901389197368),(70,1153061708514123951),(73,107898695683662431356485657),(74,11275329595),(76,6004246909176448154298186335551512),(77,72846562137745039782396073),(79,75264192600710593008705704),(80,129758010237125),(82,1153061707239088311),(91,27505866598602031528951835),(94,990912328102043805),(96,127007888449685),(102,1053964373293981850),(104,9335034398176925941915),(105,9445872506752915439803),(106,17047027771),(109,11806208975238511067165),(110,53175285961242823747539360430483111965),(115,9371999937322588373095),(118,117110874579102),(119,1148521271623278765),(122,15704498285),(124,136904970035412),(125,1297054836503805975),(126,210015244001311),(127,616566683747421940270312759481),(128,756688304644497432),(130,13624737989),(131,4575256438428876070953),(135,1148549312391143611),(146,9298240003514221715480),(148,572017632124485691),(151,64987179260196245187403929),(153,195720317820963),(155,1387155418501275673),(157,120960574906568),(158,4706088541220902511881684694409369),(159,102266259726501),(160,130306893586632),(161,616563659809352239834249511062),(165,1860043273771753507),(166,107598382784731776127565842),(168,11438017259179817222312),(169,1153061707239137467),(171,855787295844196519),(176,93698835254439297419722790),(177,1711496514147663997),(178,1612358492499599401),(180,1612350795918204963),(185,105565600006207),(187,596757225156414555084433989785),(188,594281945629611461525507751996),(191,9408924972109151125670),(192,1040435979809480854),(193,1040435979876753583),(194,1794174),(197,8781713157803979792557),(199,314474552304843221314440675369),(200,122608164495519),(202,1071985917353828522),(203,122609909481623),(204,9335106464020656857274),(207,7084387462560810156082),(208,139103053717676),(209,14462756321575989264414),(212,75264192600698495897510052),(218,856686849419560108617013616683),(222,4056957340787147744514910120796214),(224,990912328840593555),(225,7416460405278793474198),(226,1612350795918270511),(227,13577312605488443564077),(228,10201538645),(230,77077581330124838779936937),(232,1058449279075770522),(233,93698835407627655515095062),(235,1630372891680661578),(237,1342104578082299938),(238,1342130966160039973),(239,114859537981652103437107245),(240,96725429056287803458338861),(241,819742003801809045),(242,15495837047792538730552),(245,11474446839723856478264),(255,70730351788226114873680031),(257,1139547610761666747),(259,1878047777616183332),(260,9445881516147971907742),(261,14228324473),(263,1612349146650714147),(264,37782326334112941834706964),(265,1523763),(266,210015244501039),(267,126941269622481847776002086),(268,131954281685163),(269,76775645036653102035697758),(275,1035932929870848162),(277,128107803115717),(281,1080992564704550952),(284,4612194981814022365225),(286,1153061707239317655),(287,72846340826355751168843929),(288,58035302350022579898269788),(291,8634112146777865838632),(294,1144034160575946835),(297,7858776884648553668649),(298,58035302093306951146815508),(300,72846340749794557503545480),(311,4612194981814492168239),(313,14020088505352482988091),(324,9372081033455183929537),(325,229256563875924),(329,9408708773487305867414),(340,103366643802266),(341,16107151469),(350,136904768413865),(351,136904768299161),(353,1387175208099717139),(363,9372081028507381710934),(364,195728774594673),(373,631420149132809441467375648930),(374,1044951675273003144),(384,1387141124581597225),(385,1387159816480686109),(387,1387141124581466137),(388,1387144423116480532),(396,112163139592379),(403,70126220802706440843501704),(404,886461786363329514319882158127),(405,837753099413692474),(410,1053963273782337690),(413,1144051209248342203),(419,1720444884227678255),(422,115463853326510728799469599),(423,1062977619929817301),(424,119861130461267),(429,1153061707239121071),(430,138554573168797),(433,1153061708111732929),(440,1135028616763637949),(442,1144019871287689398),(443,14429970591),(446,140202162643145),(448,77380587503252942859239580),(452,23958855736),(453,1153058406758080701),(454,1080992568865448047),(456,9187446935889221238937),(458,572025876515315732),(459,122609909481630),(462,9445881505703886594222),(464,8457967849861215204811536280616980),(468,1720475121737252929),(469,128106460676233),(471,12027664488512367419461),(476,119860593516741),(484,69827377897575),(487,15052921508301967499330),(492,636378257441902125869734109334),(493,138553096568925),(494,4612172442925231693850),(497,31132533399492327435911186),(499,231462902497393),(503,1720514711740268638),(510,71939646596769812619788454),(511,213312839983132),(516,7932973754488771240105),(518,27985068067),(519,25502392365),(520,136905372475545),(523,1914091971288031279),(526,1139543211641413805),(531,3481963),(532,1720480622986649694),(537,13355929156956256428111),(539,8486470664937690136728),(541,136903896236219),(543,8191345281054673428652),(545,1139547607875961019),(551,4612100382582213328916),(554,626462647500420509607713489048),(555,23891517517),(561,8486470657790662926487),(564,628931575443817697552687677594),(570,1657386792527847503),(571,767586904140746863177292742721),(585,569517405213664151447910146197),(590,1035946125218586774),(594,76473044561290232990187672),(598,767599598230850711266051678246),(600,27985420365),(601,229253879095315),(607,4827783005190447967763901791666370),(609,117661972283475),(612,1153060609002791125),(613,59379131383858),(616,9482770506747238727873),(620,8043645207329901330495),(626,100065759141929),(627,103914654646424),(630,563009331009085481),(635,1139527817136480404),(637,594281345041017867529325453448),(638,1144019870952112191),(640,14362935417),(642,1396221449815973910),(645,1892458),(646,139654083764331),(655,57491017589530227767376192838092308498),(657,11437846119095173578839),(658,1135028616763637933),(659,9408893422719886155930),(662,563009333223784489),(671,6288116494234483464275679225823288),(672,208915598581789),(673,3431499767861028945948),(676,1121522765885300893),(681,138553297944788),(682,14295867540),(683,1144046262788374758),(685,9372081033452633653417),(691,8633932013241286017178),(692,4169446095852105252905),(693,104465954168871),(695,4169446095852105293865),(697,497711742638871194785805074524),(698,4612231004015783542840),(701,139652943790294),(702,15495837047796296851518),(703,139652943757487),(705,1878219303778926629),(712,37783101309059610884784201),(722,1148554810352263390),(724,1148554809949479105),(725,954873085051469888),(728,140203236450487),(731,8855482113103171731592),(732,463906499706937385),(740,9187559539625948684424),(741,141304224751742),(744,139654084739197),(748,1153061708514205871),(749,9371878340133253464222),(750,13245271212161738743849),(751,9445881497456609804470),(753,11364176239688241856571),(760,4058747617011338649650),(762,999917328602226862),(763,23891632173),(766,9372081028507381694548),(769,13909408017268712341533),(773,1121524415823077435),(775,139104395894977),(777,138554573168874),(778,563012083210747952),(780,1135028616763580605),(781,1855518784631529508),(787,1042379669033115432828816179234),(792,9298154428528326058132),(793,878301993499820183),(800,999917326991319192),(801,855787295844196525),(807,115463853722866528939343927),(809,1148549312391405783),(812,112161730027669),(813,8523309097),(815,5152311453301249089187822940962970),(816,1144046262788341919),(820,77077802691065819533222057),(821,61150653938433338584776392245705539624),(823,10201243721),(825,1148554809747972279),(827,1148557009912471767),(830,8560081977755236089992),(831,115461049714214774791553118),(832,15906545869),(833,869298094726267039),(837,9445854494003337691304),(839,28991701042),(844,16644735128),(847,70125113998057619821199513),(848,1121528813937238169),(850,4464621033075925188664),(854,767599599632848366691696312446),(856,1153058407227859029),(858,55010736964923396490461204),(860,9187473960786191671465),(864,27716632635),(867,27716632631),(871,140754200199337),(874,1153061707843297470),(876,1153061707843297467),(880,1148550411030372527),(892,14093884491596093415511),(893,1153061708312797359),(896,136904701190297),(897,213859441066002),(898,1058463023575089305),(899,216058464321554),(900,167680623869980),(901,218257487577106),(902,136903560691881),(903,222655534088210),(904,220457182003228),(905,224855362748446),(906,76773873942032803559751850),(907,572015983461122086),(908,3481897),(909,3547457),(910,1459212463790161989),(911,136905372401833),(913,3252489),(914,3285257),(915,213310356422684),(916,216059135492124),(917,217708402933788),(918,1004406083547381919),(919,222656205258780),(920,14094159251858716090462),(921,213860246470686),(922,1148521271623344298),(923,217708537167902),(924,15975105570906134839331),(925,28454830130),(926,3505286745255513014302),(927,28253503538),(929,75263786686757182429659230),(931,572008835226017847),(932,129202952257684),(933,3219739),(936,128651384184935),(938,3547451),(939,3383643),(940,3416379),(942,3252519),(944,24785045562638677458583560),(945,2924841),(947,8523395679380267319446),(949,8634076146023695605907),(950,3219755),(953,3416411),(956,3285297),(959,20737630264),(960,3449141),(961,508965586127511593),(962,3547445),(963,767561210961707746907247755289),(965,3449143),(967,3547447),(968,3383611),(969,27985068082),(970,136905372786872),(971,3219787),(972,1121528814004519124),(974,855787295844180133),(975,1139516821147672730),(976,105563317280823),(978,15906545853),(979,1148557009375559900),(981,1630372891680661546),(987,968380583385440407),(990,508965587268288553),(991,115461049885357061880930398),(993,3449173),(994,96718677764131257345040425),(995,169329153237033),(996,69786640229296210093364611846129541170),(997,5192893617573557370555400063418538),(998,756688306121023528),(999,136904701452472),(1000,131957100691567),(1002,27985281060),(1003,3449189),(1004,3481957),(1006,9408681751889541669027),(1008,197370860912702),(1009,70730351788226114873450643),(1011,2535573579910046747373194021666866),(1012,3416427),(1015,4686036004055584063548),(1016,1148549312391143607),(1017,136905372278937),(1018,208919692550252),(1023,3481969),(1024,1387177408666730537),(1025,140204444623017),(1027,4612172440176251256852),(1028,563012079788163113),(1029,968378385838825619),(1030,14295793821),(1034,1135026967160651972),(1038,128658296414319),(1040,13422485529),(1045,4685981960308353646633),(1046,16644751512),(1142,25233924137),(1144,38386272807148185243189276),(1157,8781505959783715618859),(1165,9445818463006825767088),(1166,14228717689),(1167,14362288213),(1168,16644751572),(1170,1040440928081731734),(1171,118210789040281),(1172,66525956866098),(1173,544980639251095602),(1175,1387175210046152740),(1176,215509513912350),(1178,31132717844420014532444178),(1179,14228717637),(1180,127008492937417),(1181,208915598770241),(1182,208915598811201),(1183,1720444884026351671),(1186,139104127639708),(1187,1121499123834806441),(1188,1153058408167383113),(1189,3383607),(1190,108207494967681382668419178),(1192,1076488419550150871),(1193,66524480462884),(1194,1058466873409659034),(1196,572015983460925502),(1197,7748766872050261587590893558546460),(1198,1139541013624758459),(1200,136354341748934),(1201,93695551328666912121307177),(1202,9445872497405590020283),(1203,486438793239928882),(1206,8117553784117240520858),(1207,995399983804162202),(1208,1148548761293119647),(1209,3481959),(1210,3800344566896171343913),(1211,10201243669),(1212,544968544019169300),(1213,136352328237113),(1215,1148557009375445199),(1216,140201558532283),(1217,11364230282884978901094),(1218,34154552760099022431469609),(1219,7859249834636969795720),(1220,1148554810352320734),(1222,3383659),(1225,208922041360491),(1226,132507192058014),(1227,1630365194897940522),(1228,9187406393047214530718),(1229,140204444623079),(1230,195718774595620),(1231,3383655),(1232,100065759207481),(1233,1387177408666730532),(1234,127008023060630),(1235,12766142246207812681802),(1236,4685954936513512489010),(1237,140754200043703),(1238,1148557009039884481),(1239,195721459228713),(1241,1139547610493231287),(1242,25300598820),(1244,4464621033075992297528),(1246,3383679),(1247,1697926884815806523),(1248,4686017992406457630776),(1249,2924853),(1250,37387757903913),(1251,139104932602040),(1252,544966344593145876),(1253,139101912703165),(1255,8634076146023695663258),(1256,4058747614811979849778),(1258,3416445),(1260,59377990459433),(1261,1153061708514517182),(1262,1153058409308233897),(1265,20737310770),(1266,544996034964029478),(1267,4685981960860928294960),(1268,596759038582046463027678879880),(1269,195721459277860),(1270,16644636824),(1271,6973698017312745242760),(1272,28253823032),(1273,544992184458739750),(1274,140754468692181),(1275,25703686200),(1276,572023680512041015),(1277,1121523313560445097),(1278,3449209),(1280,120960574922953),(1281,140754200436937),(1282,7932671977572964769847),(1283,136904768495785),(1284,139104396091548),(1285,3416421),(1286,572023680512278584),(1287,3416373),(1288,176475978817577),(1289,1878214905463980066),(1290,140754200436967),(1291,113262516822174),(1292,1153061707843354831),(1293,1153061707843297487),(1294,1148521271623344282),(1295,869297544769233046),(1296,1612358493171146790),(1297,1612358493171146822),(1298,3121461),(1299,27649409060),(1300,4612100382582213328932),(1301,4612100385330992283668),(1302,3137893),(1303,1720444883556876367),(1304,31133049917338539434254361),(1308,1414199006632304666),(1309,58337681405931764070031520),(1310,208915598811195),(1311,1711436585461358651),(1312,1612349146651091017),(1314,495455339551440964),(1315,1720444882952658999),(1316,2924855),(1317,113811936993429),(1320,1148554810352296158),(1322,4686036005156035461182),(1323,17181909049),(1324,27918278712),(1325,140204444549313),(1326,14093884488297558319159),(1327,1153061707239137463),(1330,1153060607593291933),(1331,70730056518702849424474198),(1332,1148557008972718273),(1334,9445872496305608679618),(1335,70126220762173494508462216),(1336,1139543212782493909),(1337,1153060609002741948),(1338,14362935381),(1340,11364149218091686101042),(1341,208915598639169),(1343,139654084771951),(1344,1603413424444440776),(1345,1441187618846335008),(1346,139102919499972),(1348,1396151622773956630),(1349,195728774144068),(1350,208915598762044),(1351,195720251088973),(1352,1612345296145539113),(1353,1396151622572630038),(1354,1148557009912078523),(1355,1612406321725628489),(1356,195721458982985),(1357,1612358492768493606),(1358,8191345281055881461912),(1359,68726657941564),(1360,28253716516),(1362,4665484107630073690468789183316018),(1363,13208440772759500021833),(1364,59379131236388),(1365,1148557009375559868),(1367,8121057321),(1368,1121496923871953046),(1369,140754602934383),(1371,1720444884228071518),(1372,1387212592837443620),(1373,13577312605488510672937),(1374,1144036915529965726),(1376,1387141674337378324),(1378,27716632626),(1379,1414166021283471386),(1380,1612349146650828835),(1382,7932969247039242313864),(1383,13135468935899433549860),(1384,3449191),(1385,3137895),(1386,4058747612061388652585),(1387,1612349146650828841),(1388,11363577186163091603481),(1390,8670974137770540777659),(1392,1076489516310028442),(1393,23891640361),(1394,1878118146360360996),(1395,140754467790909),(1396,999920078253842627),(1397,1612350796187099206),(1398,1387141674337452073),(1399,9187446923243293974664),(1401,563016480049299512),(1402,563016481123303480),(1403,209465488818270),(1404,4686036005155095937084),(1406,1715904447135498276),(1407,4612100382582213328937),(1408,3121511),(1409,563016481458847800),(1410,25233924161),(1411,208915598639163),(1412,129205636620437),(1414,563016480049340472),(1415,16107020395),(1417,846779545894019226),(1418,1711436585461702748),(1419,1148557008100139191),(1420,195720653922345),(1421,1720444884026400827),(1422,4685981961960171487302),(1427,1148554810351902895),(1428,8634076146023695310995),(1431,136905372786881),(1432,4686035995257544826902),(1433,140204444229816),(1435,1148557009912447198),(1436,1387141674538827812),(1438,208922913775708),(1440,138552223989949),(1441,128656686538949),(1444,9445881501855595815086),(1445,9445881501855595847854),(1446,140201558548671),(1447,12483739699),(1449,1148544913539522743),(1453,140204444623080),(1454,4665486587136634576671646848041096),(1456,11437445232199628939305),(1457,1153058407294967977),(1459,112712828297402),(1460,14228717720),(1461,209465354625065),(1463,131957302050973),(1465,15906611389),(1466,11585127268431583174682),(1467,1040435979876753577),(1469,7010587002960048496790),(1470,127008492937423),(1471,136902688047273),(1473,1873615651009814631),(1474,64987179215148152607932562),(1475,1058450378654703779),(1476,1720444883825385566),(1477,1139547609687924923),(1478,8560226109437798326425),(1480,855787295844130979),(1483,9187383865151929393302),(1484,13423018069),(1485,136905372475561),(1486,1711496509650772033),(1487,1139539913106489500),(1488,11363757330148186365977),(1489,1040449724778659998),(1490,208915598639133),(1492,1058450378654703789),(1493,132507057873052),(1495,9445602264933326889115),(1496,3088747),(1497,1896048432230318116),(1498,7416419872882147139732),(1499,1612417324895051814),(1500,136904701313193),(1502,136904701386921),(1503,77378373745326615895974041),(1504,1058467972988494031),(1505,1080980472224481392),(1507,4464404832252842098708),(1508,1135037411111706780),(1510,1720444882952609847),(1512,14094177265709348806750),(1513,195721459228740),(1514,7822239234750920949799),(1515,13355951675504417628234),(1516,932350688801276086),(1517,1053959970750283861),(1523,13355951675504417628202),(1524,1139547610426122409),(1525,1044957722989633672),(1526,140202699579566),(1528,8781713157803979694253),(1530,139652608213087),(1534,1040449724442943639),(1535,1153058409979125913),(1537,572008835225968695),(1538,140754200043673),(1539,11437553315291949621270),(1540,631421964218832994419017760942),(1541,140204713124072),(1542,27985068091),(1543,427445830382119131187872109894350653554716),(1544,1153060608600088769),(1545,136905372803174),(1546,140754200355017),(1547,140754199961753),(1548,1121524415823790292),(1549,1445725306756800571),(1550,1153058406085951512),(1551,1153058409979633848),(1552,14363033800),(1553,9187379370342488735798),(1554,139104932995304),(1555,968378385838825625),(1556,9445602261084432310432),(1558,1058449279075852442),(1559,229254281846834),(1560,122060220588185),(1561,1878118146360361001),(1562,206721072300153),(1563,218259165700130),(1564,860288694569083016),(1565,14899929111),(1566,14429184023),(1567,1607815856652582932),(1569,10182981076687983411221),(1570,131956831412335),(1571,209465488687166),(1572,954868679018324032),(1573,1148554809949536449),(1574,139102919499924),(1575,92367366332475),(1577,128657827389637),(1578,1153060608599883932),(1579,6166585413865649138679527527186440),(1580,10921224623563372568612),(1581,11363577191111296696349),(1582,1387155418434175005),(1583,1414199006430838810),(1584,136903896236178),(1586,1040449724912951449),(1592,594281948101799459562449625142),(1593,8634062631925674623125),(1594,4169446102448839639090),(1595,122060220342326),(1596,120960977551519),(1597,128106796474565),(1598,413832544966538669154628069132443368849432),(1599,140754198929449),(1600,10403119253),(1601,1720444884228071486),(1602,855785096552505507),(1603,1896147400223523016),(1604,8855482102657811251336),(1606,122606218018963),(1607,1720444882952659003),(1608,1925222),(1609,11806488226453558616105),(1612,14462634706242028232770),(1613,140754200109225),(1615,1121523314298724505),(1616,229254282010674),(1617,115158116990236365293019186),(1619,231451560206377),(1620,136905372541112),(1621,563000534916071460),(1623,1715933587817988176),(1624,104466155413658),(1625,1607854893543809118),(1626,572019282264440900),(1627,1144030867007455301),(1630,14056842373115293614154),(1631,1080995317913796767),(1632,85772108750997),(1633,12765570287955625025562),(1634,14765695045),(1636,8560194582591139291289),(1637,999917328266616994),(1638,1387141674337247251),(1639,9187518980837935972488),(1640,1139539910891774106),(1642,1892498),(1643,100065961246871),(1644,140204444229785),(1645,228705801396262),(1646,8560226112736803233928),(1647,1080969471201878075),(1648,20871528498),(1649,231453305266226),(1650,25569361988),(1652,71939277558298949392384158),(1655,31133049908326391303356434),(1656,23891681325),(1658,120960977592474),(1659,25569148978),(1660,3136257265096450080786),(1661,1148554809076883643),(1662,7084378472408079827080),(1664,140754199847065),(1665,93696436785893249061896230),(1666,1387144423116521517),(1667,869295345141883030),(1668,5192923323599847615346438571368604),(1669,4169446102448839516201),(1670,1139516821349032106),(1674,129206911705237),(1675,1121528811856863385),(1677,115457101651563058035015710),(1678,11806479192865823457328),(1679,38388006868658304236134462),(1680,9187518997883252187329),(1682,9372022455321329320094),(1683,1612349146651156559),(1685,1058450378587496602),(1687,1711436583985127484),(1688,11806208974138999431207),(1689,1387141674337361955),(1690,1148550412104114359),(1693,8486331036854419472534),(1694,563009331009093652),(1695,968380035307593881),(1696,1148557009911996569),(1697,9335174024611331842232),(1698,1148557009375445182),(1699,1720444882751512638),(1701,1720444883825385534),(1702,14093884491596361850967),(1703,117658147291287),(1704,72544183216980131201269846),(1705,1153058409979240617),(1707,1040437629345521833),(1708,58337681405931764137042069),(1709,126457461932231),(1710,8633932013240480686234),(1711,1053964920901877919),(1712,1720444884026613847),(1713,130305551278274),(1714,995399983804268701),(1715,34155032438498081972142108),(1718,1396151622773956646),(1719,544997684500004920),(1721,1148554809680863401),(1722,8080547707078648873122),(1724,1148557008704118959),(1725,1153061707239137439),(1727,1153060609002799291),(1729,108207347321653604620550230),(1730,886441843551989962457528729658),(1731,1630365194897940554),(1732,77380144857966264442167465),(1736,70126220757666046120501384),(1737,26297162121900239830269977),(1740,13691846853),(1742,14228750533),(1743,12214804537),(1745,68727060791364),(1747,16644751560),(1752,869297544769233062),(1753,126457663258823),(1755,1711436585125814331),(1756,1720444883556638767),(1757,11363577188362517512217),(1759,68726725025833),(1760,136904768413849),(1762,28254355538),(1763,1769983379275210796),(1764,11363757335096391557140),(1766,1153060609002922204),(1768,572017632728301606),(1771,206716306726953),(1772,1720444882952658975),(1773,11216124833512066236456),(1774,136905372541121),(1776,107212853936277),(1777,1720571878760570927),(1779,1396146674501730326),(1780,120960574890179),(1781,1153061708312879291),(1782,231459680608341),(1784,208915598770235),(1787,89620667891861),(1789,75264118629069118711808150),(1790,1153060607593291963),(1793,1044948926493917320),(1796,72845197051658138817970329),(1800,14131160829148118843442),(1801,45084339298345),(1802,1720514708517929019),(1803,1148554810351870127),(1804,1153061708111732943),(1805,1153061708111470767),(1806,1076482920313839767),(1809,122060220391577),(1813,119860995530845),(1821,100066832949305),(1822,77380144857966262831521965),(1825,563009333223899186),(1830,108310284869724),(1831,15385584476995955048555),(1832,9187564033879525892289),(1833,4685968442363786805298),(1835,13208868674099338895463),(1836,986406526565646483),(1839,14027415752),(1841,968380583385489559),(1842,1153061708514443471),(1843,140201558532279),(1845,122060220784841),(1846,17047175336),(1848,963877533245440151),(1849,968378385771577491),(1850,119860459299015),(1851,1139547610694770881),(1852,14131205879983705538667),(1853,71939794188730202729169068),(1854,563009333223899191),(1857,126456052383783),(1858,945862965659049147835735859294),(1859,130306423758996),(1860,77380661222659848177696918),(1861,973113960970621595033301909522),(1864,12684927138),(1865,66525956939835),(1867,121510733455532),(1868,9335137999664885350570),(1870,25569148983),(1872,132507192090782),(1874,8707732500335073534116),(1876,1148557009375371451),(1877,120960574849045),(1878,626468994619286449688080244892),(1879,139101912670395),(1881,1139547610694721729),(1882,4612194984013112737833),(1883,140204444623049),(1884,136902688039081),(1885,1139539911093215405),(1886,136901614297225),(1887,136902687924377),(1888,1040432681274646678),(1891,1148548761762881719),(1895,8781690628810659405990),(1897,594281343638898662748470952072),(1898,69823657405488098287272086),(1901,113262651236535),(1903,9445818463005819003055),(1904,127008022913175),(1905,869298094726373530),(1906,927846539149631662),(1907,113262516986039),(1908,118210788794515),(1909,1040449724778561682),(1915,855784546259771542),(1918,14765695171),(1919,14094393464882962882654),(1920,7932969250889076621465),(1923,508967238213574697),(1926,1148544913002537134),(1928,14294949957),(1929,1148547113099706558),(1930,1053963273782206618),(1931,633883637795520631962732839068),(1935,126458267238550),(1937,1333101226581344264),(1939,9335110967619613073595),(1942,208920095203436),(1943,13208949749344904855720),(1944,1139540462862434491),(1945,10201260117),(1946,14363033752),(1947,116559507521573),(1950,3431499767861029085228),(1951,76776124715054914449670331),(1952,986394983572717723),(1954,1711499815500619836),(1956,1144031966519296126),(1968,210564597424183),(1969,8117553791814291906722),(1977,1058466873006899353),(1982,102265185853589),(1986,66527701794872),(1987,9372026984762365960366),(1989,1720507014486941758),(1992,138554573144173),(1993,8707723493685574607012),(1995,120960977461407),(2001,6369414459848786694579663816376346),(2009,968380584794800279),(2011,140754199961769),(2013,136905372475575),(2015,8191345281054807646370),(2017,122060488286283),(2019,122610245099694),(2020,986406529183105182),(2025,9187564044324349452482),(2028,8707921659766834151599),(2034,206716306726967),(2035,8670969634721742938274),(2036,139104932602009),(2039,139104932602039),(2043,1612415123858505815),(2048,196279737876572),(2052,873787398487720084),(2054,8080547705979137245346),(2055,1860115304400543806),(2056,999919527222878402),(2058,959373384130732181),(2061,122608030015637),(2064,1697926885688533062),(2065,1058464123221196983),(2066,7859231816388424515733),(2071,1058466322579832990),(2073,106663500767381),(2074,968382784556253333),(2076,120960574529689),(2080,1058450378587398298),(2086,55617081735402543207702664),(2087,115461271246282647860666462),(2090,106663500800151),(2091,9372026982010768015528),(2092,8486367065098930667583),(2093,13577366650333441122352),(2094,1035950523265114306),(2095,8486470657790797430934),(2096,855784545655660693),(2102,139654890127590),(2104,1148549312391266462),(2105,10201260105),(2106,14362542153),(2107,1134999473396588652),(2109,508965587268329513),(2110,8228243272802927886523),(2111,69520392793304724877361301),(2112,4685981958109330333737),(2114,628928552280439175772295954490),(2118,767592344971126034494074978376),(2120,8633941017688607113279),(2123,70730278001244872233148578),(2125,14832697541),(2126,1860017436120891414),(2131,999919528095088794),(2132,14094393464882962882622),(2134,1414199006632304682),(2135,8191340774156578160792),(2137,873798943896707223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2266840 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cfc4ce826d09a5 0x20c4136c7d70f86 0x22f45dc893707de 0x14cc3a182d31d7e) (w 0x154c36786e50de2 0x233421d88e9095e 0x1b2c19e8c7687df 0x23d4312826d1062)) (q (w 0x3afc45e8bb9126e 0x23fc47c88a905a6 0x29fc3128c9084db 0x3ae443d833d0d96) (w 0x142447f88f9117a 0x157413688471152 0x1c3447484af07de 0x1ae436786f10dca))) (q (q (w 0x2334299843b0aa6 0x21ec12d873e89a7 0x134c4188b991d72 0x12bc1f7855d04da) (w 0x1ae429988cd11d2 0x154c36786e50de2 0x22fa136c70d0876 0xfbe46188c50792)) (q (w 0x96c134832902dd 0x1d742cb826b0272 0x14e4678872b19f2 0x76a269c1390a6a) (w 0x17b44f38997036a 0x1c2c3b787bb0872 0x330c28d803f08f2 0x4e441787730fd2)))) (q (q (q (w 0x1894511873f0d92 0xf3456884af1442 0xc41bc403f878e 0x153c6bf41b5805e) (w 0x34aa0edceaf0de2 0x11ac26e43cd86ca 0x14d61608a1e88f3 0x2e622a9c30d1b75)) (q (w 0x29244b146b99406 0x176a367c25b15c6 0x32f435345db805e 0xf1c34683a08e1b) (w 0x165c184827508b2 0x5545058a0f15c6 0x170437e4309855a 0xe5a1d0c69d0d36))) (q (q (w 0x1b7465f8743892a 0x944342474d8dbe 0x16de2db84f08ecb 0x1da670c8e1b1691) (w 0x1b721c0c3810d7d 0x1bb46f547a98e86 0x1ece57688528f5b 0x1ee646e855f11d5)) (q (w 0x2332126c24d11ad 0x1eee47488bd12ce 0x26223e0c11f0db9 0x193601983970c9a) (w 0x1f0e36e811f0db5 0x21723f6cc8d19a9 0x1fe64328859154e 0x2124131862f13a1))))) (q (q (q (q (w 0x20ec421884b107e 0x211428488ca900b 0x76c53945099176 0x132403241db8de2) (w 0x132661285b50de2 0x223442d8e131145 0x216470988a09027 0x384c42e481b9116)) (q (w 0x21b2411c88f114a 0x212e44f88b51c26 0x1cea3ccc7991849 0x2242426c973169e) (w 0x283c42684b50bc6 0x2a4443045e38fbe 0x1e640ed85e307ca 0x178e61285c30992))) (q (q (w 0x21bc43c84b51c25 0x170c2f1887110a6 0x1e640ed8c250992 0x260c25a89e28bc7) (w 0x13242e185e311d6 0x76c5a78c250b6a 0x16e446e45e38f32 0x223c452887710ba)) (q (w 0x30942da85c30bc6 0x33822dcc79903b6 0x22e445d908d096a 0x1e640ed8b4f0b72) (w 0x30942e085b50b86 0x2ae435e45b98992 0x1b3c3c485eb141e 0xa6c0b3833d1a06)))) (q (q (q (w 0x22fc463825b02aa 0x178e42c88a110e6 0x3c8c205c40b0b2d 0x282c0b38a9102aa) (w 0x1e344b987190f12 0x30942e188610d9f 0x1ecc5738ae2909b 0x178c71d884d10a6)) (q (w 0x16d42e085b90cee 0x282c3788c250b86 0x64a3d9c789141e 0x2a440aa829b0816) (w 0x282c42b887102ce 0x1e344b987190f12 0x76c4ce88748327 0x1ecc4298b4f02aa))) (q (q (w 0x19dc2f18193109a 0x170c2da85c10b72 0x1e2450586f1184a 0x12bc0ed885a8817) (w 0x217c06a874710aa 0x258c2648c250b86 0x1e3612d8677067a 0x2d840ed8cb72109)) (q (w 0x1a8c3c6886d0d5a 0x16d42dc86770b82 0x21ec61285c31c76 0x76c62446ad8816) (w 0xa6c2568889020e 0x1ab442b887102ce 0x19dc2f186a30816 0x170c2da85c10b72)))))) (q (q (q (q (q (w 0x3092205c6f1184a 0x102e20585b99826 0x19dc205860f0f31 0xd14036853e8d5b) (w 0xa5c7a48c07100a 0x30143c485c1138e 0x16d43c987df1b0a 0x170c0ed86f11822)) (q (w 0x96c2058799184a 0x140c422453f8d5a 0x23aa356c4b51176 0x217c42288791462) (w 0x1e3634684b51176 0x237444786cf16c1 0x229445c887710ba 0x4740f184dc8f67))) (q (q (w 0x115627884f508aa 0x13243c684a50f65 0x16d42e181db0c1e 0x31ea402cc250b82) (w 0x27426d84dd0a9e 0x102c2ae84f309e2 0x213661286f10d36 0x23ac275829b04a5)) (q (w 0x12d4205885f10f2 0x183c402884d0f66 0x30942e085c30b6a 0x236a129c1db0992) (w 0x132461285c10d5a 0x13ae3788253182e 0x1ab65398b671b31 0x170460b843703b6)))) (q (q (q (w 0x13ac3788c250b6a 0x1bc412989ab04a6 0x2104257884484a7 0x217c257885a89d7) (w 0x22ec25788b6900b 0x23ac25788ce909f 0x21be12988cc90d7 0x21bc4ce89c315b1)) (q (w 0x201434682b302aa 0x30942e0884f0b86 0x94c3788c1709d6 0x94c28444eb8992) (w 0x12bc61285c10992 0x1b3c681450990de 0x3fa4453887f8542 0x12bc43c81670a12))) (q (q (w 0x213c43584eb10de 0xd4433b824d100a 0x16d42e1868d04a6 0x9362648c250b82) (w 0x229c12d816710fd 0x217c43c88eb11e6 0x2d84681908484a7 0x96c14c81670d9e)) (q (w 0x170c1e586a310c2 0x41a275c87b184a 0x59c14d8193095a 0x13ac42b88710796) (w 0x16e461285c30d46 0x41c60b866e820f 0x305c2f141078de2 0x41c2da85c30de2))))) (q (q (q (q (w 0x1bc435c8c250b82 0x19dc2608798820f 0x27444c14107820e 0x187456288230efa) (w 0x102c5a7855d1312 0x93461285b50b86 0x301435c41938cee 0x1d82083c1070de2)) (q (w 0x13ae0b384ad8022 0x20ec709860f1549 0x170c0aa829b09d6 0x17042528b4f049a) (w 0xa02275cc250b6a 0x20fc036829b19c2 0x9340b384eb1172 0x16d42e084a5169e))) (q (q (w 0x1f3442e44eb984a 0x12942e184eb10b2 0x13ae61285b50b82 0x21cc43b85031071) (w 0x17042da84a509d6 0xacc25644eb984a 0x216c4208f3717aa 0x17042e184eb116e)) (q (w 0x2d3c083824d184a 0x24243078192895b 0x233c252853f0f72 0x16d425688bf10fa) (w 0x9342648c250b82 0x96c3b044a5820e 0x3cdc5ea82b30022 0x216c46788751082)))) (q (q (q (w 0x170c25281db116e 0x93461285c10b6a 0x1ee42054011820e 0x129661285b50992) (w 0x2422256c84d0021 0x22fc25684a50326 0x16d446781db0b82 0x1bc46028107184a)) (q (w 0x3fa400841938022 0x129608388cc8023 0x170c2da81db02a1 0x1e3c00884a5184a) (w 0x157c12944eb8fca 0x290430e8b371096 0x93426487b309d6 0x15742da81db0326))) (q (q (w 0x170c2e084ad0816 0x206c00884a5184a 0x170c00884a503b6 0x461268c250b82) (w 0x30942e085c31035 0x384c60e4193849a 0x4460b8503106e 0x9340c988230de2)) (q (w 0xcaa129cc250b86 0x64c129888f182e 0x30820c9c0110de2 0x30942e0819303b6) (w 0x41c0ed88cc8327 0x94e06a885483b7 0x170c40986ad086d 0x93461285c10b6a))))))) (q (q (q (q (q (q (w 0x440c98c17020e 0x444d581db0de2 0x2fb47c340118de2 0x64e37286d8820f) (w 0x320edc5cb1935 0x3b4c10e8c851ce6 0xb245bf8019035e 0x2e12126c2bf0022)) (q (w 0xb2427884f5023a 0x2c0048b7f07da 0x102e58788f68657 0x23e2252c65120e1) (w 0x21ec43088f71a16 0x13262bb8e64895b 0x13ae15982af10ad 0x40627581011079))) (q (q (w 0x14b2092c12510a1 0x2dac49e44eb8bf2 0x96c156818e8a13 0xf2e1e584ea831f) (w 0x33a275c01111f1 0x1cd417c831f0092 0x32fc32e8e89044a 0xda405286dd092a)) (q (w 0x14b64fa843a8093 0x135c78a80cb19a9 0x171c43040cb8a8e 0x320404e869d0456) (w 0x31342a384d71e2a 0x14fe0c286211e0e 0x1a7405684210455 0x28b485444218596)))) (q (q (q (w 0x17b4638833d0b26 0x14a42ae8cb48b73 0x10842dc8b97020a 0x320409680cb0a7e) (w 0xf0c78a80c30192 0x2e2c00884d7189a 0x4447c81850a8e 0x151c5c588a911ee)) (q (w 0x415a065ca850332 0x44065803b0676 0x1bcc4ee8e6c8333 0x32c032803b0676) (w 0x14fe1648bb88843 0x39b22dccc8311ed 0x19401d833b0e02 0x10840cc45cb8196))) (q (q (w 0x178e19b88a88333 0x23e42f18e110b71 0xec00880cb0676 0xcec44984210b96) (w 0x2ca22e5c03b0196 0x3b0412681b5032e 0x5f42c38cd516ee 0x6142e58b4f0592)) (q (w 0xec19d81990b7a 0x32e21080cb00ca 0x24ec18689a115f9 0x2401787e28333) (w 0x192126c571036b 0x15b4278442196fa 0x3cd412680331746 0x93663080650486))))) (q (q (q (q (w 0xca210c56d0841 0x2dfc00c83271cb2 0x16f40ae802100ce 0x172e167800700ca) (w 0x6401985711271 0x10842e581b10352 0x16f4167824d1e6a 0x20920d4cc6100ca)) (q (w 0x23f460a8163190e 0x19401d833b0dfa 0x236a0d4c1a90196 0x58c41288cd1bda) (w 0x32c01d833b11fa 0x29bc0fa815c849b 0x2dfc2c48019199e 0x572210c5bd0592))) (q (q (w 0x6a412580650b12 0x1e2c0b0887a82bb 0x57c47e8163104a 0x32c0ae81ad02c3) (w 0x108427e8b4f0b7a 0x57601d833b00ca 0x13f45a780cb02c1 0xec19d80650842)) (q (w 0x58c651887a82c3 0x2d3c06588ff11fa 0xa5c01d833b09fa 0x93421085bd035e) (w 0x172e00c816100ca 0x20a438d8d1d0b55 0x57414b88fd02c6 0x32c00c85cb045e)))) (q (q (q (w 0xcec032842109fa 0x15c44ca415d8076 0x5840ae89391d9e 0x2e6c0d48065049a) (w 0x1c04032415d8352 0x90447f415d82ba 0x159c63984d70a66 0x6d42ae811f0fda)) (q (w 0xb3c16488fd018e 0x1624065803b1772 0x17cc12a40c799aa 0x32040418b4f11ee) (w 0x7020b0c4dd009a 0x58408283d70a8a 0x161c66a80c706f6 0x32c380803b11fa))) (q (q (w 0x2ee416482cf052e 0xec011416382ba 0x2ee416487010b7a 0xc40bd83fc8353) (w 0x16f40ae81a902c6 0x8b420a867c82c7 0x9143b5837502c2 0x335447e86fd0afe)) (q (w 0xc40bd804b1d9e 0xa5c38080cb0076 0x1a5c5dc82c9059e 0x5860b1815d0b7a) (w 0x1bf2063c0c70065 0x16cc0cd842b0946 0x58c0b080c707e6 0x32c2de86970076)))))) (q (q (q (q (q (w 0x5860ae8bb9059e 0x1bf43248647018d 0x2ee434b82cf02c2 0x5742de80cb0076) (w 0x20e41578870818f 0x26542d941618f42 0x211c14e887a82c7 0x1a7416786fc8337)) (q (w 0x5466e41a98d2e 0x6d60828b430906 0x31c01d80cb20d9 0x3fdc14587de8383) (w 0x1d4447f424191b6 0xf5432c424d91ea 0x3a5c26b84db1e2a 0xcee0e085cc84ab))) (q (q (w 0x6021bac0810351 0xff64058eeb09de 0xfec1fe811f0721 0xe461658c31124e) (w 0x7960f2830d1765 0x1a7466a85a71dd1 0x1e466a43fd85a2 0x2bfa20ac9a500f3)) (q (w 0x2aa227ec30d04b6 0x186a2bfc25b02aa 0x16ae12d8155158a 0x15fa2e5c15503c9) (w 0x18409645e3896a 0xa3c05680ab1872 0x13a627486cc8be7 0x186e35f855118a9)))) (q (q (q (w 0xc744ae81a10d75 0x141e7461b8c36 0x1a7222cc459079f 0xb2c49385f30756) (w 0x96c2e543ab80fe 0x7ac6b645cb8542 0x13f615084fc83d7 0x17ce12d829b1865)) (q (w 0x1a2a324c2d10d39 0x6c5ae46598dca 0x34ea337c07f0596 0x9a148c291028a) (w 0xe941d180f103f2 0xcf445243a588de 0x26aa33bc55f10ee 0x2fb4278467d8dda))) (q (q (w 0x229c25788a28d17 0x21e00380868d5b 0x33a003c007019d 0xd400640098012) (w 0x11e023800c806b 0x3202ec05d0019 0x314006405b80b6 0x3605f800c818b)) (q (w 0x357205fce770195 0x15c49040cf818a 0xabe157855280af 0xa2a9c2630f0d) (w 0x84c53c433b8676 0x1b3e3628e848d73 0x122049c2a70125 0x174c0bc40498076))))) (q (q (q (q (w 0x7ae14c81ea82f3 0x303a337c3910cdd 0x1b9436e46d998ba 0x161c2c490328de3) (w 0x5c63af81708ea3 0x9d2103c68d040d 0x4ba028c26100a2 0xcfc365412f858e)) (q (w 0x12c44ad462d8c5a 0x1d8602690088ebf 0xe8e1af82c10745 0x81e0a782070819) (w 0x1fcc5cd816100c5 0xb242ad40638022 0x1dae7d9849c881b 0xfd42db8bbd002d))) (q (q (w 0x1e1e16587ce8b6f 0x1aa23ccc30d1a5d 0x27543c989eb04d6 0x15946ec426b9416) (w 0x1ece1e18eaa8f43 0xa7c3dcc25b0699 0xe2df80028f9b 0x18e651786391a4d)) (q (w 0x223f1c46b07ad 0x1a3f6d055022a 0x2ff23f6c7ed022a 0x1e427a480b87f2) (w 0x10ec0ae8e6c80f3 0x1bac06a415d8076 0x206e5ad80d49027 0x10aa15ec2bd00c5)))) (q (q (q (w 0x278c09b48238946 0x14f45d2482984b6 0x30c45f580329073 0x5411f8acd024e) (w 0x20ee02e80aa847f 0x8e2e187f30045 0x2d2a41ec2cb086d 0x212e3758b270992)) (q (w 0x218c43683ab0ff1 0x24ec4128ad11b7e 0x1bac2e188a901ea 0x3eec3ca869d1952) (w 0x214a3fcc2cb182e 0x104443887f31b7e 0x1a9a426c7f901ea 0x282c4ea85931e22))) (q (q (w 0x21467dd887a909f 0x20da42ac0951125 0x217e1f285031522 0x217c42c88011189) (w 0x1cec56289730efa 0x3d4276478d8f1a 0x13b63c6885d11ca 0x68a3c6c4b51b25)) (q (w 0x328c49d41a38c52 0x20ba314c25b067a 0xf5c26e4801909e 0x2fb2319c1e30c66) (w 0x217e36d86dd06d6 0x21b637c8ad31441 0x21be58a8b0115d5 0x29ba438cc810105)))))))) (q (q (q (q (q (q (q (w 0x3244b648738b7e 0x14bc246803290eb 0x21d643a82a90a56 0x21ec47f8a7f127d) (w 0xcc7cb8adc90ef 0x3d041e6852f19ea 0x172a43cc58d1fce 0x21f6455887d20b2)) (q (w 0x22a243cc58b10f1 0x2206430887f8a12 0x1f442de88f911fa 0x221e1598eb49107) (w 0x18743d6889311f2 0x222e66c88469113 0x2184441850d1112 0x23dc47e87d10b7a))) (q (q (w 0x229412e85688a1b 0x22ba2b4c783114e 0x1f222b4c56913b2 0x1f1c12e84b50f02) (w 0x23bc45788e119be 0x23dc43085690bda 0x157406580430a66 0x224c5f6835f065e)) (q (w 0x1b9437d86f106d2 0x3edc286861d166e 0x10e53f850d0dca 0x12d414e825b1b25) (w 0x23dc2b7887a8ad3 0x32c2b7c8e910c2 0x143402185bd11b6 0x1e0c454404391f2)))) (q (q (q (w 0x23e4449886111ee 0x35e4372885f0b7a 0x29fc59b804317da 0x10e3e8850d0c3a) (w 0x1424430450d8d3a 0x23f416988f90f07 0x302c53f47c99152 0x1f2602187c91107)) (q (w 0xf5a444c0431105 0x5ec23580170b92 0x40d45f684db09ba 0x5ee2c485af09e2) (w 0x16be26d909b09b9 0x224c47e8f911a79 0x40cc27986d70106 0xfd42d7804d008e))) (q (q (w 0x1a5c2c4817b0b66 0x1f44021861d0b0e 0x222453f87c9052e 0x16ce1ed900082f7) (w 0x16cc446c2d911f1 0x29fc01d817b1f22 0x19a449c45b39112 0x1f4430e85b316d2)) (q (w 0x143453f817b0f92 0x1a5c3768a7e82f7 0x5ee021817b0a1b 0x29fc46d803b0add) (w 0x1436021850c8b67 0x10c6e0817b20e9 0x15a44234669917a 0x1f2646d887b11d2))))) (q (q (q (q (w 0x16ca444d0731179 0x19a40bd88890e02 0x5ec46d88f90fa2 0x10c44188fc8b67) (w 0x19a428488f88cd3 0x1bb460a488390c2 0x1f444418a7f1152 0x3a745ce48838b66)) (q (w 0x22a443d88e9096a 0x27ea444c03b1ae6 0x29fc44481cd839a 0x16cc3e888f90086) (w 0x3052021c8830cd2 0x5ec46d45b38dfa 0x17cc3ef40438086 0x12b625688f482f7))) (q (q (w 0x1a2f9cee705e1 0x17426d4007822e 0x13d408e86328cd3 0x2cbc21b463389e2) (w 0x27604e849c8fa3 0x135c03089451d59 0x11c26e488389b6 0x72c2c582f70b1a)) (q (w 0x3b92444c1a1063a 0x32042518083079a 0x1362447c4dd085a 0xf1c21c44d98cee) (w 0x24c43cb8da308a2 0x1b3410a862b0206 0x1a9c40f89bd0d92 0x1f821e3c51d0bf2)))) (q (q (q (w 0x5960b2863b067e 0x10e636484d90d95 0x3d042978f2710e9 0x13662a386c288a3) (w 0x4022315c05d09b9 0x3dc07980bd088e 0x1c8c04c8314817b 0x266397872b0f36)) (q (w 0x85a069c0d30d75 0x34c41998623036e 0x206438d89fd0462 0x31e41cb8528836f) (w 0x269408e8086842f 0x378426e40879272 0x1904658423187a2 0x2bd218ace9720fa))) (q (q (w 0xecc3c943338a66 0x190628a87928c47 0x19de4ea893d11f1 0x130469780f911d1) (w 0x284a391c9d5060a 0xa5c4d18727026a 0x9740ef8a0f0d3a 0x36449d845b215a)) (q (w 0x29ec3ac83371472 0x19dc2e188db13aa 0x77c2e182bc83bf 0xb7c129867705be) (w 0x77e50787c70d8a 0x77c03286411195 0x28e407a87230b0a 0x97449d833714f6)))))) (q (q (q (q (q (w 0x2c1a0efc75913aa 0x94e4ea86a307b6 0xaf64ea8a3d11f1 0x19060aa8b9b10c1) (w 0x170c6a986a10335 0x190459c8c7f10c2 0xc1415e88a90dee 0x20da0cdc1df141e)) (q (w 0x77e2728853053a 0x94c0c2c19b0309 0x66e0cd88fe84a7 0x42b40d9819509ad) (w 0x3adc31f86dd065e 0x1aac29982ab0dd6 0x3d43ac8253060a 0x66e0cd89d51be2))) (q (q (w 0x34d443d858312a5 0x9742c1892e8557 0xaac45444e5941e 0x14f431f872b09ca) (w 0x103c07a845b11f6 0xc1412e8df10d56 0x23a415e819b13aa 0x4d462f42ab8076)) (q (w 0x42b215ec515186e 0xaf43c941dd83ba 0xc14355875904ba 0x103c38842bd93aa) (w 0x1aac6f8845b0e8a 0x162272c9d5060a 0x131c01c84e5012e 0x1aac0708b39181a)))) (q (q (q (w 0x974182827713aa 0xaf43954039941e 0xc14355845b0a7a 0xe44ea8df103d2) (w 0x9de0cd88fa812f 0x97415b8ba10a85 0x116c01c81e9141e 0x27546f883050d56)) (q (w 0x9dc2878847057b 0xaf442044c78982 0x143c13b84c70392 0x130415e88448393) (w 0xc1435186ab07b6 0x9dc0e4809713aa 0x12e425b870e8393 0x2a347d187930ee2))) (q (q (w 0xaf60f4875913aa 0x2ec014810303b9 0x9745468fa30082 0x1dc4388874f0eb2) (w 0xc14355845b0e5e 0xe44ea8df103d2 0xb9c1a480ba8053 0xa4000813505c6)) (q (w 0x1c443a78793012e 0xe40f4875904ba 0x37c418286ab08b6 0xaf446d400193aa) (w 0xcbc09a8d9f184e 0xc0c1728c5f052e 0x37c4355800101b2 0x283c4ea830504ba))))) (q (q (q (q (w 0x9dc0e480390eb2 0x2a7a000c2ab11fe 0x17fc39740298786 0xe635586a7061e) (w 0xe429e853b0e5d 0x1065d787ec8073 0x3b204bc6f7183d 0x2ee6188aef0226)) (q (w 0x36612481752099 0x3822076c4911db5 0x26e2081c24f059a 0xb3c4e341c98c3e) (w 0x49c03a81c283bb 0x7a62e28d8880eb 0x1c5213bcac5144d 0xaf6016802f0be6))) (q (q (w 0xbcc5c3858b0189 0x2345f642e386da 0xb9e64f85b6811b 0x319448e43038b76) (w 0x116e370803287b7 0x26f43ab8ab7078d 0x17e438686a7103e 0x1e4a1e3c537095e)) (q (w 0xd342408073007a 0x24fc5e68345180e 0x1fb427a403d84c6 0x132422d407385ea) (w 0x1624731445b8dde 0x171421144818b0e 0x1a1c76f82508847 0x218c43e8906896f)))) (q (q (q (w 0x1cac027870a898f 0x20c41a8873e809f 0x132647f8bf50d9e 0x110482080bd004d) (w 0x2f606482f31962 0x47c83e80c90669 0x31e20ffc02f03fe 0x47c08e907d017a)) (q (w 0x1bc45440bd83fe 0x402402688fd10f6 0xd9c08d85330b1a 0x429c658835703fe) (w 0x32405e852b0a8e 0x7fe1b38566817b 0x33219ac58b0179 0xf0429840cd9f8e))) (q (q (w 0x159a1abc0c9017a 0x3240168357023e 0x2e19a80bd0016 0x28ea05ec1ff0065) (w 0x47e01882c11db6 0x26b435e854f1395 0xcc1ad86de83ff 0x1b42824335872e)) (q (w 0x1b642388db10f6 0x25121abcf930c85 0xb521adc6b32072 0x9429244e58de6) (w 0xc432587648a2b 0x8f611e84f28a4b 0x25322a1c72d0b01 0x19841bc45838bda))))))) (q (q (q (q (q (q (w 0x11ac63d863286f3 0x118e231849c8b6f 0xde22f9cfb31a75 0x124c24e43798fe2) (w 0x1cdc3ae816e8927 0x1b6c1bc86de8c3f 0xde60528a511c36 0x474319c1190285)) (q (w 0x8261b48e170412 0x124e26b849309b5 0x136c24e83bb1611 0xd9c319464189ae) (w 0x332c7d98581005a 0x1614811858d07e2 0x10477146338b16 0x1061628a1f06a6))) (q (q (w 0xe0635e8b6f0701 0x2b2321ccf5072d 0x2fac0cb83970226 0xf5424f842c8227) (w 0x6b40fa81ae893f 0x5d4859883a835b 0x9c70183d1035a 0x5d600a82c7093e)) (q (w 0x2ac67e80d92165 0x17ec55740d9858e 0x33c413c830b0132 0x13428481550f8e) (w 0x20b40478501080a 0x283c50582bb0d22 0x375c40b87191022 0x43408a80ac8133)))) (q (q (q (w 0x4560aa89c8821b 0x2ed20d7c3f31045 0x23f20fac06101e2 0x14cc49081a1161a) (w 0x1a4445482b10617 0x19861588a2a893f 0x1dfc13a82f70425 0x198447e84d90fda)) (q (w 0x5240f781fd03f6 0x136634882b11242 0x19862e2824b0361 0x21ec4498eaf1439) (w 0x28846f38e9311fe 0x69c2df815f11ea 0xbda33bc2b10362 0x19dc10981f70432))) (q (q (w 0x12d44b9894b0f26 0x14544088817101e 0xc34988e90fda 0x136433088f91912) (w 0x22a4158853300d2 0x127c012804d11b6 0x24840fa8cfd09aa 0x1a444168501002a)) (q (w 0x207417188fe8433 0x167c511821313de 0x27cc4b9879302be 0xf7c4088817096a) (w 0x109434988f511d2 0x322425485bf0006 0xbc012869111f2 0x84c5e3889285c7))))) (q (q (q (q (w 0x19840f781fb05ea 0x4b4088810d05c6 0x135424f8219015a 0x22a41588cfd009a) (w 0x20b40fa801511b6 0x2b628086911242 0x282c2ca858b01e9 0xf7c20185a30fbe)) (q (w 0x23d400a8cc91c06 0x367c034909c821b 0x36405587d310f6 0xf0c1e884d50b2e) (w 0x7d430788fd021a 0x524081815f1242 0x20b42e280150cc2 0x36605685010d22))) (q (q (w 0x171406c81af02ed 0x1a444168501002a 0x17a454540d9815a 0x1e2424184891416) (w 0x1a41f982810856 0xa7c03a80ab0066 0xf0c1e884d504b6 0x7bc0ac81fd02be)) (q (w 0x1a7c0d68c8910f6 0x542df8873064e 0x1d647c8249004a 0x13ec01881750279) (w 0xa7c494410d802a 0x1ba41d1411184b6 0x69c1a9879c8293 0x21b4094815f1126)))) (q (q (q (w 0x52447f8bf50c4a 0x1a444168501002a 0x23a425a88f90492 0x21ea094c32111b6) (w 0x145425a81290222 0x23d4086800311d2 0x236c12480d900ea 0x1a44490882d03ea)) (q (w 0x2a8203ac0ad0a02 0x1a9c721882504d2 0x171447c8b030bf2 0xf5423384b5085a) (w 0x68401388e911fa 0x24840fa80751d2e 0x20b4280801511b6 0xc2a03ac5330d22))) (q (q (w 0x1d416688a9052e 0x13a2056c691105a 0x207c19e8b31137a 0x145401d8a7b11fe) (w 0x236c454853311fa 0x96c49588a881b3 0x3642a388e9096a 0xb34163887b015a)) (q (w 0x1a44490882d00ea 0x57c5db407591b6 0x7f434f81a70b7e 0x35344188ad10d86) (w 0x23dc35f86e911fe 0x92419088f9173e 0x140400a82cd083a 0x1a4403a8021105a)))))) (q (q (q (q (q (w 0x224a056c8db11d2 0x23fc5fa8eaf191e 0x9430887a70d86 0x23e46628d6e81b3) (w 0x24844f8883101b2 0x17206cc6910562 0x163426b84db07a2 0x43406c88f6821b)) (q (w 0x14044908075105a 0x2b634880ad1152 0x6d410b8beb0a51 0x31341e8805d0b1a) (w 0x540568003150a 0x1a444908075105a 0x6d429440ad8a02 0x36600a8e0317d6))) (q (q (w 0x112c5a183bd1991 0x3dca06cc0d9042e 0xc06c8217088e 0x24844168075004a) (w 0x2f02086c5010d22 0xc06c810d17d6 0x1a444168501002a 0x136a001c02500ea)) (q (w 0x1a4449080d980ea 0x20b4490858d00ba 0x248403a8de90d22 0x1dd2086c5010d22) (w 0x81411b85731b8e 0x168482d8b0507be 0x1f7c3fd881115d6 0x23e447a881d0516)))) (q (q (q (w 0x23dc43085c50b7e 0x35bc1338a9e8223 0x23e464483c30996 0x3b6c03d824c8253) (w 0x22a40af81750b42 0xac4704811310f6 0x20443498297053e 0x23dc00a828b0fbe)) (q (w 0x54094824b11ea 0x3d447b8021004a 0x96c6c8887a80f7 0xc3454688250e7e) (w 0x92c0d781771152 0x44403d8129002a 0x12d408688f701ea 0x5448f800311d2))) (q (q (w 0x14043488921105a 0x2b447e802503b2 0x2182001c8db10c2 0xf54013806101b2) (w 0x20b449080030a02 0x39480440038d22 0xc26b407b814e 0x1a44490886100ea)) (q (w 0x1d66b788f88007 0x29e34884db1241 0x352c056c58d11ed 0x57c54d80ac81b3) (w 0x23fc06c832f20c2 0x203c4de881712e6 0x20b42c488f50d26 0x2b63488003056a))))) (q (q (q (q (w 0x41845c882fb1581 0x2044507804d06d2 0xc15a882d0d26 0x1e4a06cc691015a) (w 0x23a425a80d90426 0x1a4c40880ad0076 0x2b600182b511b6 0x96c06cc2b50229)) (q (w 0x13400180ad10f6 0x20b449080a700ba 0x1d8c2ca40a78d22 0x1c4400985ff18ae) (w 0x1643a287790e4a 0x9c406f8311061a 0x4e0aa82b504ea 0xad404784050efe))) (q (q (w 0x23f42c680350cc6 0x1a44416891f0a02 0x55413b40358006 0x23a425a862b0786) (w 0x248401a85470b1a 0xc34888db105a 0x12d44944035814e 0x16615a854711d2)) (q (w 0x2b143c284b90025 0x23f44d787d30fb6 0x248401a88f700b2 0x23c2808405123e) (w 0xc34888db105a 0x2c4a009c0a70cc6 0x6842a38eaf01a2 0x154431580358a9e)))) (q (q (q (w 0x1dec3908c7c80b3 0x205c39787290e32 0xc4c188830d0bfe 0x23f45798af50d26) (w 0x20b40478501080a 0x1a440aa8663056a 0xf0c4da40ad8006 0x154401a862b0d26)) (q (w 0x4c1098155015a 0xc15a882d1242 0x4e05385330d22 0x282c55784590b2d) (w 0x364408825f04c2 0x29e0aa82b50d26 0x97c13083cf0b2d 0x137402680a6815b))) (q (q (w 0x248400983ad07a2 0xc2808405123e 0x26427040138d22 0xf0c53488a91112) (w 0x17e447e82130b2e 0xe2416c81550b2a 0x23e4001818d056a 0x26634889210026)) (q (w 0x2645fa89a71e7d 0x23a434988110ee6 0x23f40568a850762 0x17ac2fc85fb0786) (w 0x1a3410985950b2e 0x5542808405123e 0x1a4449082b50712 0x26600988f90006))))))))) (q (q (q (q (q (q (q (q (w 0x1346268ca111d1 0x204404c892101b2 0x1a4400182b50d26 0x14cc3d940a791b6) (w 0x17e458180d90b36 0xe2404c80a711fa 0x1a4415a892102aa 0xe00988f90006)) (q (w 0x2aa009ca6901a9 0x16342c5805d0f6e 0x4e00982cd002a 0x163402e84f70c55) (w 0x4c44940158b16 0xe641c980a88027 0x162c02e87b705e2 0xc6c0d0858d0396))) (q (q (w 0x29a475980131e7e 0x4e00a8c1106b6 0x3acc30789ed1b4e 0x22f454b88f4802b) (w 0x54416985228133 0x140c4268846814f 0xf944ba8a9f126e 0x170c47b88bd10c2)) (q (w 0x236c2ae8a510b82 0x2acc30a40ab85fe 0x16f447c8861046a 0x5ca056c55d0b6a) (w 0x1d541728b9d06f2 0x2b143478513103e 0x2ac10988f9033e 0x23a425a80ad11ea)))) (q (q (q (w 0xbfc46d855d0076 0x352055c8a91126 0x2ac5fa800f0b7a 0x1e0a055c55d1126) (w 0x177479740ad8b7a 0x21ba068c8f910c2 0x22f41f285910a22 0x23dc2f780d10b8e)) (q (w 0xdb430e83350ca2 0x23a436f86db014a 0x2b447a855d0076 0x2b483688db11f2) (w 0x38f2056c6a311f2 0x162c2f4900d1cbe 0x163475086090396 0x90206cc00b003a))) (q (q (w 0x130406c88f7049a 0x37e2ae8bf50876 0x1b6c1b6864b0669 0x16d42e080df0dbe) (w 0x22a42ae80ab015a 0x2b665782728157 0x5c2055c0ab0d2d 0x3d46df40df8e1e)) (q (w 0x1bc034876081cb 0xf343c5887b1512 0x29ec019832f104a 0x3d0429984451962) (w 0x72c2c58fe70bd2 0x74750858d0c12 0x352a037c00b0aba 0x4362ae862f1cf2))))) (q (q (q (q (w 0x1bf421d806f11ee 0x21ec19e80ab0d46 0x44601d88ff1152 0x22a4430833d0b95) (w 0x44447a80c711fe 0x1bf421d806f10f6 0x22a405586a30076 0x429c24189e88223)) (q (w 0x207c4c941138a62 0x3d048078ae9022b 0x3b041478145065e 0x640898d4f1562) (w 0xb2415f8eb91332 0xec47f855d0b86 0x44e21d88f70016 0x44c072c0e510c1))) (q (q (w 0x22a421d806f0222 0x2ac351803b0dfa 0x14c424789ce8227 0x10ec0058d4f1ce2) (w 0x10ec03780e48253 0x2ac351803b0dfa 0x403c08a40e59152 0xa3c247832f0a52)) (q (w 0x4a407282c91332 0x44c33889951b82 0x2c03788f70222 0x1bf4454855d0876) (w 0xec47f80ab0d46 0xec08688fe80df 0x39406388f481cb 0x397c2f440e591ee)))) (q (q (q (w 0x6c430e813f13d2 0x20bc304824b0d96 0xec47f819b215e 0x170c15f80191126) (w 0x964072858b2022 0x157415f8eb90032 0x23fc0378893066e 0xec37e85c31152)) (q (w 0x6616480ab0d46 0x3960328585018d 0x1bc42a40198032 0x64086c03b11fe) (w 0x66c3c4806c8033 0x1bc44988ff057e 0x1bf408685c30032 0x6605586a30076))) (q (q (w 0x23a4037c5110fcd 0x645fa86eb0086 0x96c6c388f70156 0xc345ce8827084e) (w 0x10c45488f90bde 0x21ec2c288f70dd6 0x2ac00c8bf50a7e 0x98467785a2821b)) (q (w 0x1584313873f0c3e 0x53c46d8ad1096a 0x1f5c3ff89eb08ea 0xc34412882704de) (w 0x22a447c85f9127a 0x23a40558bf50dd6 0x43447a818d0032 0x1bac43f88f8821b)))))) (q (q (q (q (q (w 0x218400c80ab17ea 0x1db44984019821a 0x75c7e186a68157 0x1f4c3ec898d104e) (w 0x23dc06388611632 0x17e43628bf50aba 0x43647c83c911ea 0x23e437b8ddd01b1)) (q (w 0x10ec2c288f50792 0x1b145fa80190aba 0x4465cd80d481b3 0x6447a83c911f2) (w 0x3642c288930d8a 0x642ae8c4b11fe 0x6404b810c81b3 0x3a5c21f411381b2))) (q (q (w 0xbe41788f41062e 0x51408981870442 0x157416283531b62 0x44e01d88ff0032) (w 0x18bc0b38e4f19b5 0x23fc47b855d11ea 0x224c089887b01b2 0x44e430803b01aa)) (q (w 0x2cf42998fbf1539 0x30144d787d9104e 0x44c2c4810d0dee 0x157443080d51126) (w 0x23fc06c88f70032 0x2e6c0e041138076 0x44e06c80190226 0x9ec47a81df09d9)))) (q (q (q (w 0x377442885a51736 0x97466c80d90d46 0x2fd437681531126 0x45608980190aba) (w 0x454559806f02f1 0x23a406c88f701ea 0x54c449825d060a 0x15740898bf50dda)) (q (w 0x364086406f8032 0x20943eb89ae821b 0x2e6c4308e2b167a 0xec00c80d911ee) (w 0x2fd2089c06f11fe 0x36408986c502ba 0x130c360411380de 0x1bc7158b15103e))) (q (q (w 0x36447b88f90076 0x23fc37681531126 0x642ae8113021a 0x36668a85ae80df) (w 0x195c34b8bed12a1 0x44e6cc8814821b 0x1904089846b086d 0x1732089cf910076)) (q (w 0x45634d8697059e 0x1724369804b002d 0xfd437584f11e1a 0x4a63838c988097) (w 0x2c7209fc4490bd1 0x30c4493855d07be 0x4ac08f8fc88293 0xf4c63d87a506ba))))) (q (q (q (q (w 0x10dc3b580a108c6 0x7041ba840d0b1a 0x47e0bd8ad68143 0x4ae0a28157030d) (w 0x40ba0a9c5bd0351 0x72c7a085e9079a 0x16dc34b41579756 0x24c20acc6f70fa2)) (q (w 0xc220aec7a1042a 0x21520b8c597099e 0x16ca072c43b01ca 0x145c0eb41758606) (w 0x4a20bcc98d158a 0x26342cf820f0866 0x12d425d84bd133e 0x17b458c87bd0fa6))) (q (q (w 0x55461f8b188253 0x5ee46f88e110ba 0x106296831b0081 0x21820cfcd670705) (w 0x2e6483683cb0e02 0x14dc33188bd0d46 0x17e467241a78d8a 0x22a42608937127a)) (q (w 0x6b650288a88353 0x6b443d840d0cdd 0x130435188ff14ea 0x5441298788835b) (w 0x2ffc337884b1126 0x6b453a86eb1336 0x2da426081a911f2 0xd1c68d41a98982)))) (q (q (q (w 0xa742a9834500d6 0x287c24a8e1c80d7 0x1bb416280a51b62 0x21dc44941ad8f5a) (w 0x23a41c8843b035f 0x1a8c36281a720da 0x1f4c4de88f91732 0x23fa0d8c4c11502)) (q (w 0x6a416881b11666 0x2e640d484111732 0x130407c41b194ea 0x16a461040f98362) (w 0x3e447481a711fe 0x13040d881a911f2 0x3e437b86b081f3 0x323c45440f98352))) (q (q (w 0x94c4178e51034f 0xec21d88ff1126 0x6a6260806f01f2 0x347c19e878710f5) (w 0x345c454899b11fe 0x3e40d488e91e66 0x130479a41a991b6 0x21ec0c788608363)) (q (w 0x345c6e08ebf1152 0x38ac07c85c10362 0x63e26081a900ca 0x63c47f8eb701f1) (w 0x3afc04f8e82831f 0x13041ca81eb12ee 0x3774454887b067a 0x17040c78b5b11fe))))))) (q (q (q (q (q (q (w 0x55415741a981f2 0x23a43cc88250f02 0x1a7416588471152 0x37740d4840d10c2) (w 0x3e42e08b5b0d46 0x1941fa82ec8363 0x1a740d48ebd0362 0x3e426085c1031e)) (q (w 0x23fc26080e4831f 0x25dc35a40e58076 0x2aec43081cd082a 0x10c14b88270ffe) (w 0x161434e86a71152 0x1a8c60a81750dda 0x63c47c85f901f2 0x17e473e887a8353))) (q (q (w 0x12bc0d8c18f11f2 0x13040728e2b11d2 0x142433988a8836b 0x3e40da81cd10c2) (w 0x23fa0dac18f11f2 0x6a403781b5078e 0x1304715818f11f2 0x224a072c0e511d2)) (q (w 0x3ae443041a9835a 0x6a20dac7d715c6 0x24f435788a9060a 0x17e407c81b5104a) (w 0x38ac0d4c18f11f2 0x38ac25781b10982 0x394032906d11d2 0x3960c784c10d46)))) (q (q (q (w 0x17e40d4857f10f5 0x41b42e3886111f2 0x12bc715818f0d46 0x3942dd806511d2) (w 0x281a072c4c101f2 0x2bdc59e40f98b8e 0x35c05c418f8086 0xe442104037806e)) (q (w 0x1bac10480a48353 0xfec77084f88363 0x1bac4ed41b59cce 0x75e67b8a7a839b) (w 0x1bac2ef87c10c99 0x1e00382f683bf 0x7ae1ca804d09b5 0x136c6188cc109e5))) (q (q (w 0x15240ab8e9683df 0x163475088790b16 0x20bc5e841578016 0xb7c06a819b081a) (w 0x25ba0cdc8ff0d46 0x7d6235855901d6 0x21c426d84dd062a 0x150c82a84f283f7)) (q (w 0x13720fed00d0552 0x1a1420c841f206a 0x171c74887a50356 0x3a8412281cf03fa) (w 0x89c2ed83770066 0x1bf4206858d03f6 0x6ae19585c70d2e 0x136c26e86190551))))) (q (q (q (q (w 0x160427981e319ae 0x18a443d41fb8066 0x22a403181ab01ea 0x10342ad829711fe) (w 0x1a8c2e386970dfa 0x8163c5806c83fb 0xcbc36682099062 0x83e35184db10e2)) (q (w 0x14cc53d82051049 0x1bc0cd8893041e 0x103447f88a903fa 0xea447f41fd8d46) (w 0x124c03642059152 0x1e2c4ea8a7b0a66 0x23341028831105e 0x81607288a911fe))) (q (q (w 0x10dc24983b70fc5 0x8142ae806f09e2 0x39420688cd03fa 0x98405c41fd8d46) (w 0x7d426e40b9889e 0x2e20fac87109b6 0x1d2c61b851d006e 0x854186815d0e6e)) (q (w 0x207c3ab86cd0682 0xb345df403794f6 0x213427e88628173 0x81607288cf1a02) (w 0x83e0b6833904f9 0x1af20bfc3f502fd 0x25fc24685e905d2 0xdac019864b0c0a)))) (q (q (q (w 0x246c4bf421586da 0x8663d48a5e842f 0x2be406b847b006d 0x1a3412f851d0a36) (w 0xc345148cab04f2 0x305201bca7b144a 0x124a06bc7cf09ca 0x162c228415982b2)) (q (w 0xf5481242278a8e 0x399a11bc4d709b6 0x1d7a120cd4512fe 0x1c443a942458c72) (w 0x92e4df86928493 0xb72129c88300b9 0x37a411b425980ba 0x3ee12480fa846f))) (q (q (w 0x1ba4149811d0431 0x464293411d86be 0xd62a880348233 0x116a0b1c3fb02c5) (w 0x2fb210cc6ef1af6 0x86637782190bb2 0x1ba41b142498006 0x6840f982f084bb)) (q (w 0x1ba41ac8dfd0d7a 0x28641ce42678636 0x2fb2134c6e91af2 0x984385426f9af2) (w 0x1b9c10a86dc84e3 0x53c38542158c7e 0x72c0d042778e56 0xa4e361827d85e2)))))) (q (q (q (q (q (w 0xa5214ec3f10065 0x161c0678fb31daa 0x2a6a067c5850b12 0xa7e0c682dd0ad6) (w 0x136a157c2b11a09 0x68411b425384a6 0x76c6808b68859b 0x37dc6f0858e85bb)) (q (w 0xf9c41842e389c2 0xbb421082e285db 0x3bfc2108a6685eb 0x1c0402188ff17ea) (w 0x23fc6b08eff14ce 0xc0e2878bf50086 0x32d421783c308e1 0x19945fa84990baa))) (q (q (w 0x1fa43ff808111ee 0x23fc417883305da 0x1b0c75780110086 0xbb40f7830285db) (w 0x2e2c0a086c3063e 0x4447c850f0022 0x26656880988283 0x1b9402441ef9062)) (q (w 0xbd427540498022 0x305c35d896516de 0x2fd400888ff1dfe 0x22176c0cb0092) (w 0x163c0f982f7057a 0x154401a831d0d7a 0x32c02082ed0342 0x265c46f42ed8092)))) (q (q (q (w 0xaf425a81b311c2 0x23a405880090a3a 0x12ac75c888c85eb 0xbd415480bd092e) (w 0xd42c783bf0782 0x14cc35b85510a9e 0x1bcc2bd85570086 0x1fa43b988310fae)) (q (w 0x23fc1768eff105e 0x32c0248bf50022 0x1e00382f085db 0x2182020c6f30081) (w 0x6a404f42f59e0e 0xbd447b409f8b76 0x134a0d4c8f91152 0x9843eb8ad10e36))) (q (q (w 0x26a44188835007e 0x23e45c48717196a 0xf8a01fc4af0022 0x98412f89bd0c5a) (w 0x22f43dd87d3148a 0x15945bf8a81126e 0x23dc46685ed007e 0x23fc47c88a911ea)) (q (w 0x104164818d11d2 0x233201fc0110086 0x122130c8fd01ca 0x408a17ac6e501a6) (w 0x16342c58fb320be 0xfc75c8c210607 0x9b429f82f50876 0x19bc5b4403f84c2))))) (q (q (q (q (w 0x3417b4305807e 0x386a184c58b0bc2 0xc2e01985810dca 0xb41b380c50285) (w 0x3ecc81183f10616 0x10ec2c6858b1996 0x6a204fc305013e 0xfc04f80c58086)) (q (w 0x3cd404fc0410022 0x3cd2182cc170287 0xc1434a82912166 0x27c01f858d0b16) (w 0x50a04fc09f1832 0x29204fc09f1b82 0xb405e40a58dca 0x27c062402d805e))) (q (q (w 0x98401f80110082 0xda40e681b0805f 0x23f407285fc807f 0x2f665989ae813f) (w 0x2e0a0a1c58501e9 0x161406241b1909e 0x1bf460b81cd8842 0x58c01943058d46)) (q (w 0x1a741b38365050a 0x16d46e081f50b6a 0xec47454163805e 0x14c0ae851f0a76) (w 0x18d431b80370b32 0x55466684b51a8e 0x211c46d88f7061a 0x6436488611152)))) (q (q (q (w 0x108408082df02c6 0x1f5c18285b51b82 0x1d5c4de88250f02 0x50c3518f2d103e) (w 0xde2c288e911fe 0x8bc0398d5909b5 0x236c0d9853305f6 0x1eac3538f450cce)) (q (w 0x263441387fb1ac2 0x1f4c3ec8a0b137a 0x16b447c88f705b2 0x25c2c2850d0d3a) (w 0x355c16283531b62 0x23fc0178143006e 0x178417c403791d2 0x1634366800d065e))) (q (q (w 0x14e2c588ff0032 0x14c3198d631029 0x2eac796881f137a 0x162c35185eb0c0e) (w 0x62c1284053805e 0x128c21586851cea 0xd9c1b28ea10066 0x3ae46e08ebd03ea)) (q (w 0x162c1eb8fd30742 0x14e01786a300a6 0x17041658ebd111d 0x2052039c02f0742) (w 0x14e01786a300a6 0x100404bcea119d1 0x11841b383650af6 0x135c0fa843708ce)))))))) (q (q (q (q (q (q (w 0x162c01b80730c56 0x14c01786a30b1a 0xd9c1b2809680e7 0x73c82a8dfa812f) (w 0x100404b82f105e6 0x414232876b0af6 0x14c5a0807307aa 0x1a8c017858b0b1a)) (q (w 0x9343644053806e 0x3cb200cc01911fe 0x3d400c882f13aa 0x23dc0d888f48033) (w 0x14c00c807381ea 0x41b447f8037005e 0x174200cc0370d46 0x6413d8851006e))) (q (q (w 0xde2c68efe8033 0x104008858d0189 0x502029c01911fa 0x4401780430b06) (w 0x20c4568858d11fa 0x2fd42bd803711f2 0x23fc02980811d72 0x23f401a801111d2)) (q (w 0xde2c4802f0032 0x72c100835704ad 0xbb2029c31d0c1a 0x163c77e82310756) (w 0x56c166802100a6 0xbc02080111d72 0x10dc17684d6812f 0x406017858f0776)))) (q (q (q (w 0x654418861d0131 0x37ec19782e91f16 0x40cc1e68099973e 0x136c26b8c81202a) (w 0x162c02983030342 0x56c2e68dc10202 0xbc020801111fe 0x6447e8037012e)) (q (w 0x4054819809880a7 0x25c00884db09ae 0xbc2c589470102 0x153c6cc88888133) (w 0xdc04b88ff0132 0xbc029801911fa 0x163c1768efc812f 0xdc0298081012e))) (q (q (w 0x14e00c88fd005e 0x13cc27a8d5f1579 0x73402940979f66 0x6447e80110082) (w 0x161c2c280968133 0x2a204bc03700a6 0x26416590b300ba 0x1474058802d025a)) (q (w 0x12d46b0882f0ee6 0x10447488ff1aa2 0x161402180370b0e 0x25c5fa801100a6) (w 0x23f401785510a66 0x19a404c40198032 0x14c2c3853f0032 0x357a00cc02f006e))))) (q (q (q (q (w 0x19543a181970302 0x29417a861b021a 0xda401786e50de2 0x10c0d681a8805b) (w 0x7d201bc019007e 0xb41b481ad0cd2 0xbc00c80370b16 0xcb2016c0370b1a)) (q (w 0x163401b403f81ee 0x61c2c281d4806f 0x3ac3f682950442 0xfc1b48735143a) (w 0xb400c81ad0a2a 0x3bc0194041806e 0x186c24a8119063a 0x1b9437880a50342))) (q (q (w 0xbc01680370082 0x122016c01906d2 0x27ec01786e50c36 0xde00c8369005a) (w 0x40cc50e863109b5 0xbc3ee858b20aa 0xda401682c9051e 0xbaa01bc0370032)) (q (w 0x159c3f6802101d2 0x251c3ee828f006e 0x641b4802d0592 0x170c2de833a8033) (w 0x6475c82c90d3a 0x164c7888b3c805b 0x23fc80787d3103e 0x23f401d80f5005e)))) (q (q (q (w 0xcea01bc0190196 0x163c7388dc10ff2 0xdc197828d028a 0x23f4017800b0522) (w 0xde01680190196 0x2cf2020c1830acd 0x33d42998049988e 0x10419783650066)) (q (w 0xdc2c485871e82 0xbc01d88ff0016 0x6406588fd00de 0x13c41b2907c806f) (w 0xbc00c800b1f92 0x17cc6188df68083 0xefc2d38db30922 0x135c26e880d0082))) (q (q (w 0xbc01b869d0456 0x4aa01bc02d0032 0xe841a98db10632 0xdc3e78255004a) (w 0x64065802f0076 0x1354701402d805a 0xa1c019900919ea 0x3d042dd8cb106ca)) (q (w 0x8c475e800b0b1e 0xbc00c82550042 0x1b3201bc02d0596 0xa1c5f584f300de) (w 0x3af447f832f1dce 0x14cc59e881f137a 0x8401b8df709b6 0xb401782cb04aa)))))) (q (q (q (w 0x6406588fd0076 0xa540398d4e8083 0x5142c488ff05f2 0xbc1658037028e) (w 0x32c47e803b005a 0x170407f40538032 0x37dc26e80530082 0x8401682cb006e)) (q (w 0xde017801904aa 0x33d4299806f0091 0x23f401d88ff019a 0x32042d740418196) (w 0xcbc1b280330082 0xdc165802f0016 0x16ba020c02d0032 0xb14165804110e2))) (q (q (w 0x32c0178037005a 0x55c836402d8032 0xb443c85850a8e 0x6601780190076) (w 0xb60d582d50741 0x13cc27887b71ab6 0x14844de86cd00de 0x2dcc3558bf1103e)) (w 0x162c154858505f6 0x23f400c85331d2e 0xec47f858d044e 0x5f))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,27985420347),(1,1753209),(2,224854557343762),(3,8043627195683057197212),(4,981891931754954907),(5,120410818961567),(6,873801142919995547),(7,1049465171914481850),(8,16980582641),(9,76473413586244800112763033),(10,1139539912636825793),(12,16711639223),(14,8670969634171584471212),(15,113262651236539),(17,628948804481543224874180722857),(20,108310284820540),(21,222656339492894),(22,2832537686216233749525977682208772751669772440),(23,338960786753042803408794486641486065778750),(26,1139532216055324835),(28,14943574136288721772588),(29,2089179),(30,8458710684609197477786517288443928),(31,1135028615018684588),(33,136905305702511),(34,7933059328379114946708),(35,106663500800149),(37,77682892871240831584510104),(39,22972025741072761161457685),(40,1387155418232684563),(43,140752992256212),(44,76472712510880360712069273),(45,873787398689071253),(46,959373384130699413),(47,11437846119095172792358),(49,5050916743395823443886682949017725),(50,136904634491092),(53,7748648029806859179999827851624473),(54,11437945201585510613119),(55,136903559979103),(56,1396163717603188767),(58,1080930438203605048),(59,7084369463007654019140),(60,127008023036057),(61,58638879703538661072208008),(64,1139547609352544425),(65,9298023808744224407701),(67,8523364146486831243416),(68,72543371434126901389197368),(70,9445881516150388089015),(73,13171222989150664032281),(74,11275329595),(77,72846562137745039782396073),(78,69521167628621112438628501),(79,9372081033455855255764),(80,2832537686216335161575204940221531005245530264),(83,767598088475573848405429370967),(85,164382223220766),(86,309519166034519317557727993915),(91,27505866598602031528951835),(92,77378373745322217379700889),(93,75263565330334647261012104),(94,4686036006805235810345),(95,139104932815041),(96,127007888449685),(98,1121528264315633832),(99,1121524965579645097),(101,139104932937947),(102,1053962723757768858),(103,8523395679381341298871),(104,594281949503752009163234705473),(105,1153060608600146107),(106,17047027771),(107,76473745609616029713236120),(108,129206912090265),(109,11806208975238511067165),(110,53175285961242823747539360430483111965),(111,30830043577578349324943378),(114,16711131221),(115,9371999937322588373095),(118,1004412131264159927),(119,1148521271623278765),(122,15704498285),(124,136902688121001),(125,2804103275731277250583),(126,210015244001311),(129,8892235973167320187033),(130,13624737989),(131,8855513644349353812142),(135,1148549312391143611),(136,1144051210724581435),(137,5172638443255011437307786408689773),(138,9445854494003337691329),(142,631425892821846298803792437414),(143,959327200682106921),(146,9372081028507381202968),(148,279807698286602496997581013033),(151,7933005280785607237785),(153,195720317820963),(155,1387155418501275673),(157,120960574906568),(158,4706088541220902511881684694409369),(159,589330793994149886598936281258),(164,64986515001737865396600935),(165,1860043273771753507),(166,107598382784731776127565842),(168,11438017259179817222312),(169,9372081033455855263913),(172,5050916747929369176024924347089048),(176,105565331324985),(178,572013781887344681),(180,1612350795918204963),(184,15386187885674716536868),(185,105565600006207),(186,76776087826070366322352329),(187,596757225156414555084433989785),(188,124826276857170772655562802),(189,594281948913393103326144774164),(191,9408924972110090674342),(194,1878137948509020219),(199,75264487762078186892673116),(200,122608164495519),(201,9408979025202297626811),(202,1071985917353828522),(203,122609909481623),(204,55011733165673366564519972),(205,9372067491313173119035),(207,53171411936823465672358175037437755420),(208,139103053717676),(209,1765473183786131486),(211,1720480619295391803),(212,1080992566315647086),(215,14094456518576549871798),(216,64987621689287597810868327),(218,9408879931166014562487),(219,933440945723476839287056957487),(222,4056957340787147744514910120796214),(224,1121528264315855017),(225,7416460405278793474198),(226,1612350795918270511),(227,13577312605488443564077),(228,36574175493950781434495032),(232,1058449279075770522),(233,93698835407627655515095062),(235,563000536459649074),(237,1139547608412659838),(238,139104932602025),(239,5172631015917302363864319898632374),(240,96725429056287803458338861),(241,819742003801809045),(242,38388006751550968082874404),(244,77380144857966262361792681),(245,8117526728980210130999),(247,1725005115483029614),(250,76170370375510061869392024),(253,42208100573198043936113614785443250328),(254,76775977060011138704670845),(255,9445881522748330254529),(257,1139547610761666747),(258,42540346781866446781049530478343454785),(259,229253879103523),(260,14131169836347105149055),(261,14228324473),(263,93695551342177711003418671),(264,37782326334112941834706964),(265,1523763),(266,1148557009375551675),(267,77380661434357071767789744),(268,140203907539137),(269,76775645036653102035697758),(275,9335110967620284145826),(280,959377234636013720),(281,1080992564704550952),(283,990909029500158114),(284,4612194981814022365225),(286,140754602934487),(287,596757224566096222328873885849),(288,1148557009375445175),(290,8458710699116307488826641302667292),(291,8634112146777865838632),(292,140203907358841),(293,4686017981958547005496),(294,139653682085999),(297,76473229051248967349977241),(300,614082641943644588797381066901),(302,1148557008972734657),(304,16913473748),(307,1148557007496159419),(308,1148557008704356545),(309,1878069771674419282),(310,1121517817478733993),(311,9408979015306156105921),(312,218257487716386),(313,14020088505352482988091),(315,2804202360970997366802),(318,76473229055752567178887355),(324,9372081033455183929537),(325,229256563875924),(329,76473266012291109381177531),(334,968384434159337630),(335,59487983324383096740921173260152660009),(340,103366643802266),(341,229265288175675),(343,1387175210046079021),(350,9371810783939551117471),(351,136904768299161),(353,1387175208099717139),(358,1139527817203384482),(363,9372081028507381710934),(364,195728774594673),(366,9445872513348441284734),(369,70730646940638742278537368),(371,75264487753128168283250881),(384,1387141124581597225),(387,1387141124581466137),(388,8744815140217403228317),(396,112163139592379),(404,886461786363329514319882158127),(405,9187446933141247565976),(409,995364245246672952),(419,1720444884227678255),(422,115463853326510728799469599),(423,1062977619929817301),(424,119861130461267),(433,1153061708111732929),(440,1135028616763637949),(442,76775977105069128298438825),(443,14429970591),(446,140202162643145),(448,77380587588830132275151036),(453,1153058406758080701),(454,1080992568865448047),(458,572025876515315732),(459,122609909481630),(464,9372081033453237698744),(465,77380661164111953510400169),(466,77379997207428838781845688),(471,12027664488512367419461),(476,119860593516741),(486,1058448729051619482),(492,636378257441902125869734109334),(493,8523364152534212223097),(494,4612172442925231693850),(503,9298240003517442941000),(510,1121523315238248601),(511,213312839983132),(516,7932973754488771240105),(517,16108044397),(519,25502392365),(522,127008023060633),(523,1914091971288031279),(529,8892267502764704694441),(531,3481963),(532,1720480622986649694),(537,13355929156956256428111),(539,8486470664937690136728),(540,115460459517489109137350766),(541,136903896236219),(545,1139547607875961019),(554,76472491149953675489099928),(555,23891517517),(564,628931575443817697552687677594),(570,1657386792527847503),(571,767586904140746863177292742721),(572,121510330736788),(576,127008022716567),(585,69521352163624641044594840),(590,1035946125218586774),(594,140203773485214),(598,8855491124149441855570),(600,27985420365),(601,229253879095315),(603,5192893617573557248950512939008168),(607,4827783005190447967763901791666370),(611,76170813002786739688824934),(612,5152326320067659642358749692608562),(613,59379131383858),(616,9482770506747238727873),(627,103914654646424),(642,1396221449815973910),(644,68727060570153),(645,1892458),(650,138553297944749),(657,11437846119095173578839),(658,5172611207365295094774907828273320),(666,869297544702009494),(671,136904701305001),(672,208915598581789),(682,14295867540),(685,9372081033452633653417),(692,409875399007723545),(695,8634058111281670266967),(698,4612231004015783542840),(701,139652943790294),(702,15495837047796296851518),(724,1148554809949479105),(725,369330907599265833),(727,14295826580),(728,140203236450487),(732,1720503709039730750),(749,1144028117692047542),(753,486438793373999145),(760,4058747617011338649650),(762,999917328602226862),(763,23891632173),(769,13909408017268712341533),(773,1121524415823077435),(775,139104395894977),(777,138554573168874),(781,1153060608600088763),(783,23576045938032805247467550),(785,229252805451826),(788,64984448840290371778314295),(789,959374485789884569),(796,1720571878760570959),(800,8671005663518493679816),(801,8228238769203367362714),(804,136904768495769),(807,115463853722866528939343927),(809,1148549312391405783),(812,77078356174462170967900328),(813,8523309097),(815,5152311453301249089187822940962970),(820,990909029030314137),(821,61150653938433338584776392245705539624),(830,140204444229815),(831,115461049714214774791553118),(832,15906545869),(833,869298094726267039),(837,140202162569390),(844,16644735128),(850,4464621033075925188664),(854,981901279884894272),(860,1387225246349082776),(867,27716632631),(871,115461271246285946395549790),(874,1153061707843297470),(876,52178446091567276756332044664837726264),(888,1148557009912447166),(892,14093884491596093415511),(893,1153061708312797359),(896,136904701190297),(897,213859441066002),(898,1058463023575089305),(899,216058464321554),(900,167680623869980),(905,224855362748446),(908,3481897),(909,3547457),(910,1459212463790161989),(911,136905372401833),(915,213310356422684),(916,216059135492124),(917,217708402933788),(919,222656205258780),(920,14094159251858716090462),(921,213860246470686),(923,217708537167902),(924,15975105570906134839331),(925,28454830130),(926,3505286745255513014302),(927,28253503538),(929,131406606549150),(931,572008835226017847),(932,129202952257684),(934,77380661375806427918680254),(936,15503384725),(940,3416379),(943,69293758047160790948467864244087668764),(947,8523395679380267319446),(948,1153061708111732919),(950,3219755),(953,3416411),(960,3449141),(962,3547445),(965,3449143),(966,27506272408955606100492313),(967,3547447),(968,3383611),(969,27985068082),(970,136905372786872),(975,1139516821147672730),(982,1148554810150625467),(987,968380583385440407),(988,14094708658021329199135),(990,508965587268288553),(991,115461049885357061880930398),(993,140754603065503),(994,96718677764131257345040425),(995,169329153237033),(996,981902378725998654),(997,5192893617573557370555400063418538),(998,14094708658025691275295),(999,136904701452472),(1002,27985281060),(1003,3449189),(1012,3416427),(1015,4686036004055584063548),(1017,136905372278937),(1018,208919692550252),(1023,3481969),(1024,210570771931244),(1025,140204444623017),(1026,981901278274281512),(1027,4612172440176251256852),(1028,563012079788163113),(1029,1040449724778487959),(1030,14295793821),(1033,1157562009606488123),(1034,1135026967160651972),(1037,1121528813937033275),(1038,128658296414319),(1040,13422485529),(1044,382851052330213401),(1045,4685981960308353646633),(1052,208915598630941),(1054,616563660731806546457364209847),(1061,1148554810352132283),(1063,229262469603436),(1066,12483625087),(1071,1153061708313059515),(1077,1035947775290556499),(1088,105564391579761),(1091,4612194984013112614937),(1093,140204444229656),(1142,25233924137),(1144,38386272807148185243189276),(1157,8781505959783715618859),(1166,14228717689),(1168,16644751572),(1170,1040440928081731734),(1171,118210789040281),(1172,66525956866098),(1173,544980639251095602),(1175,1387175210046152740),(1178,31132717844420014532444178),(1180,127008492937417),(1183,1720444884026351671),(1186,139104127639708),(1188,1153058408167383113),(1189,3383607),(1193,66524480462884),(1194,1058466873409659034),(1196,572015983460925502),(1198,1139541013624758459),(1200,136354341748934),(1208,1148548761293119647),(1209,3481959),(1212,544968544019169300),(1213,136352328237113),(1216,140201558532283),(1218,34154552760099022431469609),(1219,7859249834636969795720),(1220,1148554810352320734),(1222,3383659),(1227,1630365194897940522),(1229,140204444623079),(1231,3383655),(1234,127008023060630),(1241,1139547610493231287),(1246,3383679),(1248,4686017992406457630776),(1250,37387757903913),(1251,139104932602040),(1253,139101912703165),(1258,3416445),(1261,1153061708514517182),(1266,544996034964029478),(1269,195721459277860),(1270,16644636824),(1273,544992184458739750),(1275,25703686200),(1276,572023680512041015),(1278,3449209),(1280,120960574922953),(1281,140754200436937),(1284,139104396091548),(1285,3416421),(1286,572023680512278584),(1287,3416373),(1288,176475978817577),(1290,140754200436967),(1291,113262516822174),(1293,1153061707843297487),(1296,1612358493171146790),(1297,1612358493171146822),(1304,31133049917338539434254361),(1311,1711436585461358651),(1315,1720444882952658999),(1317,113811936993429),(1320,1148554810352296158),(1322,4686036005156035461182),(1323,17181909049),(1324,27918278712),(1325,140204444549313),(1326,14093884488297558319159),(1330,1153060607593291933),(1332,1148557008972718273),(1334,9445872496305608679618),(1336,1139543212782493909),(1337,1153060609002741948),(1343,139654084771951),(1344,1603413424444440776),(1345,1441187618846335008),(1351,195720251088973),(1353,1396151622572630038),(1354,1148557009912078523),(1356,195721458982985),(1358,8191345281055881461912),(1365,1148557009375559868),(1367,8121057321),(1371,1720444884228071518),(1373,13577312605488510672937),(1378,27716632626),(1379,1414166021283471386),(1380,1612349146650828835),(1383,13135468935899433549860),(1384,3449191),(1386,4058747612061388652585),(1387,1612349146650828841),(1392,1076489516310028442),(1394,1878118146360360996),(1397,1612350796187099206),(1398,1387141674337452073),(1401,563016480049299512),(1402,563016481123303480),(1409,563016481458847800),(1410,25233924161),(1419,1148557008100139191),(1420,195720653922345),(1421,1720444884026400827),(1431,136905372786881),(1433,140204444229816),(1435,1148557009912447198),(1438,208922913775708),(1440,138552223989949),(1441,128656686538949),(1446,140201558548671),(1447,12483739699),(1449,1148544913539522743),(1453,140204444623080),(1456,11437445232199628939305),(1457,1153058407294967977),(1459,112712828297402),(1460,14228717720),(1463,131957302050973),(1465,15906611389),(1466,11585127268431583174682),(1469,7010587002960048496790),(1471,136902688047273),(1475,1058450378654703779),(1476,1720444883825385566),(1477,1139547609687924923),(1478,8560226109437798326425),(1485,136905372475561),(1487,1139539913106489500),(1489,1040449724778659998),(1492,1058450378654703789),(1493,132507057873052),(1496,3088747),(1500,136904701313193),(1502,136904701386921),(1505,1080980472224481392),(1508,1135037411111706780),(1510,1720444882952609847),(1512,14094177265709348806750),(1513,195721459228740),(1515,13355951675504417628234),(1516,932350688801276086),(1517,1053959970750283861),(1523,13355951675504417628202),(1524,1139547610426122409),(1526,140202699579566),(1530,139652608213087),(1537,572008835225968695),(1538,140754200043673),(1540,631421964218832994419017760942),(1541,140204713124072),(1542,27985068091),(1546,140754200355017),(1547,140754199961753),(1549,1445725306756800571),(1553,9187379370342488735798),(1555,968378385838825625),(1556,9445602261084432310432),(1558,1058449279075852442),(1559,229254281846834),(1560,122060220588185),(1562,206721072300153),(1563,218259165700130),(1565,14899929111),(1566,14429184023),(1569,10182981076687983411221),(1570,131956831412335),(1575,92367366332475),(1577,128657827389637),(1580,10921224623563372568612),(1581,11363577191111296696349),(1582,1387155418434175005),(1594,4169446102448839639090),(1600,10403119253),(1601,1720444884228071486),(1608,1925222),(1609,11806488226453558616105),(1616,229254282010674),(1619,231451560206377),(1624,104466155413658),(1631,1080995317913796767),(1633,12765570287955625025562),(1638,1387141674337247251),(1640,1139539910891774106),(1643,100065961246871),(1644,140204444229785),(1649,231453305266226),(1656,23891681325),(1659,25569148978),(1660,3136257265096450080786),(1661,1148554809076883643),(1664,140754199847065),(1667,869295345141883030),(1668,5192923323599847615346438571368604),(1670,1139516821349032106),(1677,115457101651563058035015710),(1680,9187518997883252187329),(1682,9372022455321329320094),(1689,1387141674337361955),(1694,563009331009093652),(1695,968380035307593881),(1696,1148557009911996569),(1697,9335174024611331842232),(1701,1720444883825385534),(1704,72544183216980131201269846),(1714,995399983804268701),(1721,1148554809680863401),(1722,8080547707078648873122),(1729,108207347321653604620550230),(1731,1630365194897940554),(1740,13691846853),(1742,14228750533),(1743,12214804537),(1745,68727060791364),(1747,16644751560),(1753,126457663258823),(1755,1711436585125814331),(1756,1720444883556638767),(1759,68726725025833),(1760,136904768413849),(1762,28254355538),(1764,11363757335096391557140),(1766,1153060609002922204),(1768,572017632728301606),(1771,206716306726953),(1773,11216124833512066236456),(1774,136905372541121),(1777,1720571878760570927),(1787,89620667891861),(1801,45084339298345),(1802,1720514708517929019),(1804,1153061708111732943),(1809,122060220391577),(1830,108310284869724),(1833,4685968442363786805298),(1835,13208868674099338895463),(1841,968380583385489559),(1845,122060220784841),(1846,17047175336),(1850,119860459299015),(1853,71939794188730202729169068),(1857,126456052383783),(1859,130306423758996),(1865,66525956939835),(1867,121510733455532),(1868,9335137999664885350570),(1872,132507192090782),(1874,8707732500335073534116),(1876,1148557009375371451),(1879,139101912670395),(1881,1139547610694721729),(1883,140204444623049),(1884,136902688039081),(1885,1139539911093215405),(1887,136902687924377),(1888,1040432681274646678),(1891,1148548761762881719),(1901,113262651236535),(1903,9445818463005819003055),(1915,855784546259771542),(1920,7932969250889076621465),(1926,1148544913002537134),(1929,1148547113099706558),(1931,633883637795520631962732839068),(1935,126458267238550),(1942,208920095203436),(1944,1139540462862434491),(1946,14363033752),(1950,3431499767861029085228),(1952,986394983572717723),(1968,210564597424183),(1969,8117553791814291906722),(1982,102265185853589),(1986,66527701794872),(1989,1720507014486941758),(1992,138554573144173),(2001,6369414459848786694579663816376346),(2009,968380584794800279),(2013,136905372475575),(2019,122610245099694),(2028,8707921659766834151599),(2034,206716306726967),(2036,139104932602009),(2039,139104932602039),(2052,873787398487720084),(2058,959373384130732181),(2061,122608030015637),(2064,1697926885688533062),(2065,1058464123221196983),(2073,106663500767381),(2074,968382784556253333),(2087,115461271246282647860666462),(2090,106663500800151),(2092,8486367065098930667583),(2094,1035950523265114306),(2102,139654890127590),(2107,1134999473396588652),(2109,508965587268329513),(2111,69520392793304724877361301),(2112,4685981958109330333737),(2120,8633941017688607113279),(2123,70730278001244872233148578)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2266840 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x641cb802d0925 0x1634113800b0076 0x14bc22386690b0a 0xdec692802f0a56) (w 0xec19780190bb6 0x30b2016c58d0016 0x25542a28e970632 0x3492016c02d003e)) (q (w 0x128425f402f894a 0x15a416b40379bba 0x1062798037024a 0x12624890350af5) (w 0x40cc02e80270082 0x106474832f202a 0x179402082890b5d 0xbdc2c281cb0bce))) (q (q (w 0xd640168eb3003e 0xe2a00fc01910f6 0x7e2c5801f071e 0x1d24020c05d0f91) (w 0x6401783770236 0x14e00f802d065e 0x145408d803f08d1 0x6402e86692012)) (q (w 0x1f241bb81fa807f 0x176c016832f007e 0x17a201fc01f0032 0x1ce11182a912ba) (w 0x25145cf82e90bd1 0xcc08d8749202a 0xfc66881a100e6 0x14c00f80190bb6)))) (q (q (q (w 0x25e372861a80e7 0x4054334808b2011 0xba42f48bc916e6 0xdb4029801f0032) (w 0x1f2204cc073012e 0x368c47c40a58cd2 0x18ac68083c3096e 0x14cc02090090116)) (q (w 0xbdc0e585e1014a 0x217c36d84870132 0x14c00f832f0032 0x23f41b6836b0066) (w 0x1060168073012e 0x18aa029c37d0b5d 0x14c47c808b1c9a 0x1f22029c8fd2012))) (q (q (w 0x14c819805d09e6 0x1f241be864080a7 0x1b5c02985330cd2 0xcc04b80410dd6) (w 0x64039836d06d6 0x1062c2802d065e 0xdac5f68e7509e1 0x7c016803f1682)) (q (w 0x1ce02085e705ee 0x3abc35b845f09ad 0x179c17b80730c36 0x1adc05240738082) (w 0x292045c0190c36 0x123452880530a66 0xfc5a0836d0892 0x179c17b80730116))))) (q (q (q (q (w 0xb419780190082 0x7e2c6858b003e 0x3acc26d85550ab1 0x162c7a0800d008e) (w 0x2622016c01f0b1a 0x137a01fc5db091a 0xfc22483b908c2 0x41b201fcbab0bd2)) (q (w 0xbc01f85851302 0x3d04023800d022e 0x7c177858b0b1a 0x17a201fc02d0032) (w 0xfc2ac843d1d0e 0xbc26d800d1e82 0x11c00c8117005a 0x7c177858d0b16))) (q (q (w 0x153c2ed813e807f 0x136c01f8097128a 0x11c006802d005e 0x45c2c5858d1e82) (w 0x7e00c801f05de 0x9c75d855909b5 0x7c26d8d65003e 0x11bc23085e8805b)) (q (w 0xbe2016c4db005a 0xb4017c58b008e 0x35d2016c01f0b1a 0x1634016803f8b16) (w 0x162c7b1402d803e 0x7474b8033091a 0x760e781cb0016 0x16342c5804709b5)))) (q (q (q (w 0x34023802708f2 0xb42c6858b0396 0x49412d82108083 0x124279803700a7) (w 0x40cc02e80830f5a 0x6443d8555009a 0xbec2f385850b16 0xbcc07b80270a66)) (q (w 0x72c0d088fd0082 0x7c2c6802d003a 0xe6c1cf869a806f 0x10dc6ee80528093) (w 0x1eb402481210af6 0x134819805d0106 0x16142c5801910f6 0x9c235853305f6))) (q (q (w 0x23f402082f301ee 0x163400e81cb0342 0x73c01b8033003e 0x9c23584dd005a) (w 0xbcc01681cb01ee 0xca01bc01f0082 0x4c4029c4970242 0x73c3788eb30af6)) (q (w 0x119402085e7003a 0x40cc80a84d71b32 0x8dc249840109b6 0x162c334802d0396) (w 0x16342c28019006e 0x15ec0294073803e 0x1cc5a087ad0092 0x119481984930802)))))) (q (q (q (q (q (w 0x135c26d82371b32 0x10417980370cd2 0x642c585850bce 0xb400e81cf0396) (w 0x156200ec01f0b1a 0x72c012858d007e 0x9600f8ba9063a 0x72c012802f09b5)) (q (w 0x11a012c58d003e 0x9c2aa8ae10b16 0x163400e801f004a 0x162c0068ae0804b) (w 0x7400f858d004a 0x25741848944803b 0x16ac430401f8b1a 0x961a8887b1152))) (q (q (w 0x1b7a016c59d0991 0xbe59b86e5021e 0x7421d855d17ea 0x1af417d8024806f) (w 0x21ec12d802d0dca 0x7c10180190022 0x96648801d0876 0x6443d87471151)) (q (w 0x1b9447f843b06a2 0x80c012826d01a6 0x9601b801d003e 0xa640f080fb0709) (w 0x141409b853904b6 0x1e043c5871b119a 0x22a419e8831106a 0xde2c28c44805b)))) (q (q (q (w 0xcf4016803f8d96 0x3abc372844d11fe 0x22a436180d305f6 0x23a400c887b0a66) (w 0x80c008801d0876 0x4401b402d803e 0x1c6c62d819e806f 0x1b2c41888350f02)) (q (w 0xbec757844d006e 0x158c00888f9119a 0xcf414c825b0aca 0x7421d88e91152) (w 0x6443d801f0406 0x21848408c90806f 0x22a401b86c304da 0x7400c887b11f2))) (q (q (w 0xde00f82030022 0x157401b802f11fd 0x43c32986de805f 0x1d1a01bc6e510be) (w 0xa641c18235100a 0xa6c5764041867a 0x23e4020885704b6 0x20c441a87810e36)) (q (w 0x10621d801910f6 0x104023c5850d9d 0x6400f82030022 0x74012803711fe) (w 0x1412020c2fb005e 0x64033900900d2 0x3afc78f40498f16 0x2c466188cc80a7))))) (q (q (q (q (w 0x20c421d88e90092 0x14a024c82f0ee6 0x12436740538f6e 0x1042c5858500a6) (w 0x7c1018011063e 0x23fc00c802d0b1a 0xbc00e8025006e 0x1ab423b886a805b)) (q (w 0x161412d873f095e 0x11c418878b11d2 0xbc01686c304da 0x21ec00f82030022) (w 0x9401b88ff0032 0x74130801d0876 0x16ec37b82e6803b 0x1bb436a401f982a))) (q (q (w 0x5e43e9402586b2 0x1b9402b402d817a 0x2694036402f8326 0x2a042828ebf00d2) (w 0x1b2c41887d70f16 0x740088043067a 0x23f45f4801910f6 0x2fa445488cd01ca)) (q (w 0x23fc46680e511fa 0xdc00e82d8806f 0x23f400888f90fae 0x1b2c41888cd01ca) (w 0x23fc00e8043067a 0x23f4008801910f6 0x215a020c8cd01ca 0x10445688af20f6)))) (q (q (q (w 0x10ec47484af003a 0x233407288fd0022 0xde01b801910f6 0xdc379831b0701) (w 0x23f4008843b003a 0x236a01bc8cd01ca 0xbc01b40418ade 0xbe46680e511fa)) (q (w 0x10e201bc5bd0d2d 0x4402180cb0412 0x6437288ff003a 0xbc3808081006e) (w 0x96c67188da806f 0x23a407a8f2d104a 0x21ec01b88fd003a 0x11e00e80c70032))) (q (q (w 0x1140268dc91151 0x3d479688250f02 0x58400e887b0096 0xdc47e87010032) (w 0xbc2de80470d2e 0x6401186fc8093 0x8e01785bd0d2e 0x197c26d83710551)) (q (w 0x31c3a890550aaa 0x21c4d2832b0902 0xdc02380490046 0xbc380801d0032) (w 0x178c4334023977a 0x115201bc04111c2 0x3fa41bb83551746 0x6a401780190886))))))) (q (q (q (q (q (q (w 0x11e00e80430046 0x64023841501ad 0x96c01640478046 0x23dc47c886105b2) (w 0x21ec47f804711fa 0xb600e80230032 0x8c01680250351 0x135a012c01d0086)) (q (w 0x3a941fc8e97212e 0x32040f180cd09ea 0x2c00c83fd008a 0x56c00e80cb0c26) (w 0x6a4011802f0b12 0x23a401d80cb02ea 0x740218023004a 0xb61a78648804b))) (q (q (w 0x190a023c587212d 0x11c26f8a9d1902 0x740058589005a 0xdc474400b805e) (w 0x14cc0d4800b005b 0x6443d88ff031e 0x1bc00e86130086 0x2e011802511fa)) (q (w 0x21ec005803b0059 0x9400e80230032 0x64016887a8017 0x2c06580250046) (w 0x2cbc454400b803a 0x6443d825b0332 0x23f4011886102aa 0x792012c00b0022)))) (q (q (q (w 0x266c45488ff067a 0x55414d80250c92 0x6443d886104b6 0x4447e85b50046) (w 0x80c0d4400b8016 0x17ac00880430046 0x7400580f511fa 0x21ec31488a88017)) (q (w 0x22a2011c01911fe 0x96c3c9882f14ba 0x10ec47484af11fe 0x39447e826d1716) (w 0xb72012c01910f6 0x23f401286c50dca 0x23dc00588f501ca 0x7d2012c8cd003a))) (q (q (w 0x2041be8ebf1302 0x1b5c485402d804a 0x6740d285d70da6 0x2bc47b84f10d16) (w 0xafc68082d3076e 0x3c4016804507ae 0x155426e84db0ab2 0x8c4038427009a)) (q (w 0x3cb414c830d104e 0x21ec12d80f51152 0x9404088fd0032 0x8e00e81c10086) (w 0xb3c016cb3320d9 0x94040800b0046 0x1fcc42581fc8047 0x23f400580231736))))) (q (q (q (q (w 0xc62011c0250102 0xbe41788c810aaa 0x2fb41128cd906b2 0x2c83687ad19f6) (w 0x233c11c885a804b 0x23f4072802511a6 0x2c00c887b05be 0x1c2c740258046)) (q (w 0x2dbc08a81f30462 0x2e2c10183810342 0x32c7f4831b0de6 0x6a4005801d004a) (w 0x1e00e80430046 0x2c00c8c0502b1 0x982012c0071406 0x92017c0070022))) (q (q (w 0x9601780070dee 0x23fc82c88010d95 0x3d400580191096 0x23f4012802f003a) (w 0x7aa01bc0070022 0x21ec19e8a550a66 0x3d400c884b11fe 0x4447e802f003a)) (q (w 0x6c44564047800e 0x212c47f8037008e 0x1c00888fd01ea 0xde012802f003a) (w 0x20bc1418c3d0cfd 0x424442782a10f12 0x21ec3178167115a 0x4447e80f50032)))) (q (q (q (w 0xdc1238025005e 0x1c42588ff0016 0x131a017c023003a 0x64012802f0022) (w 0x1c42588ff0016 0x2fd43a340078046 0x1c00c887b0d8a 0x7406588e9096a)) (q (w 0x9600588f48047 0x74021801901a1 0x2b54119402f8016 0x23a46a884b504b6) (w 0x21ec0178f910196 0x941bf8019000e 0x2302017c01d0086 0x237c2f8802303b6))) (q (q (w 0x10c01280070bda 0x96c01781c111d2 0x747c8801910f6 0x2ac0dd402391f2) (w 0x71c0388ac9006f 0x1f7c20b83e90bae 0x31d43f587fd0f12 0x96c39f87930e76)) (q (w 0x6443d82df11ee 0x9447c80230086 0xbc0e088e9096a 0x8e00388db003a) (w 0x741bf801901cd 0x14f40a6402f804a 0x2cf44308265078a 0x27543c98bd31532)))))) (q (q (q (q (q (w 0x168a023c0f51416 0x23dc02387df1d06 0xbc01d88e9096a 0x2c00c887b07ca) (w 0x4447e801d004a 0x3adc45e402f8046 0x6401780e7008f 0x8c00e802506fe)) (q (w 0xcf418687ee805f 0x7407a801910f6 0x1c00888fd00de 0x11c47f40498046) (w 0x23da023c0230092 0x200c47f833d12b2 0x21ec017804707ca 0x7401180250032))) (q (q (w 0x1d32011c00711b6 0x2c00e86ed06b2 0x9600e821b000e 0xb2017c0231151) (w 0x1a8c45482cf1736 0x22a2016c0230016 0x8c01688fd03ba 0x360c25a8e528047)) (q (w 0xcbc368883115a2 0x10c47488ff17ea 0x440658a950886 0x96c0058007003a) (w 0xbc011801910f6 0x2c00c8024803b 0x23f4037802f0046 0x211a00ec007003a)))) (q (q (q (w 0x377460288bd1462 0x2c46d88f510c2 0x6443d825b000e 0xbc00e86f70046) (w 0x1a424e8436800f 0x16843f2878f0502 0x59c003889304c6 0x2c0ac80428017)) (q (w 0xa9c047827b1152 0x275407a86ae8017 0x2c5b082ff0f12 0x9ec04784930a66) (w 0x1e22005c0071126 0x760a880198002 0x236c005884719b2 0x63413d80071126))) (q (q (w 0x63400886588017 0x236a005c00b11fa 0x2eaa011c00b0b52 0x8740ca87cb101a) (w 0x386436e8bed0446 0x2944375863f03be 0x36416a4025800e 0x8c01285cd0d3a)) (q (w 0x2e0c6827b0016 0x8e5ad85c310c1 0x71c17283e1016d 0x1ffc3c88ac915d6) (w 0x2094413881f15a2 0x98c05682730936 0x962f782ff0662 0x94299802909ad))))) (q (q (q (q (w 0x22a417f88f711f2 0x23a4003889311fa 0x9601180430076 0x136c26b809d0925) (w 0x9404086588053 0x1bb408a40258046 0x236c45e8023004a 0x135421b400b8016)) (q (w 0x364011c493008a 0x9ec00588db004b 0xf0c4e288608017 0x1c44988a9107a) (w 0x1bac0128204805b 0x193c29988ff0016 0xb443d82d50052 0x1e2445484e3052e))) (q (q (w 0x4447e8001105e 0x1a6a012c0071126 0x1c44980251026 0x4447e80e5119a) (w 0x23f467b8a3e804b 0x1c10988a91126 0x236c01d88e9096a 0x224c3e388608053)) (q (w 0x283c68088a9000e 0x35040a8402d8dca 0x1b9401687891a02 0xb6423859d000e) (w 0x1c4498c170039 0x1c0008892803b 0x170444088f8805f 0x1bac01488f8808f)))) (q (q (q (w 0x6c05d806f0336 0x1e240a88dc1008e 0x1c449801d005e 0x23f407288cd0b3a) (w 0x1fc1ec401b908e 0x5cc0de88db1862 0x53c05b8ac707ba 0x23a468082d319e2)) (q (w 0x27ac40f87910076 0x1f5c2c983c51532 0x224c4548a3f104a 0x17e438088f5000e) (w 0x156c47c8ebf117a 0x211c47e82d30fe6 0x23e42da881a803b 0x218400388930f8a))) (q (q (w 0x1e5440488f88053 0xab4014887b0596 0xbc00d87a311ea 0x224c47e801d10c2) (w 0x6e42388a9000e 0x224c60b86e501a9 0x84c4c2401d800e 0xab4003889305fa)) (q (w 0x6c00888f91152 0x6c00e817310c2 0x189460d401d908e 0x20ac28540299926) (w 0x11e0038e6c805f 0x20c200ec0070039 0x12bc6228b1b1b8a 0x233437288e911fe)))))))) (q (q (q (q (q (q (q (w 0x1c040408d0100ca 0x211c45480071126 0x12600e801b0022 0xcdc62281ef1f15) (w 0x224c47a802d11fe 0x3afc00888a9000e 0x12400d8847003a 0x6e423801d0e02)) (q (w 0x20c43c5853f0a45 0x4447c85850b72 0x22a419b801b011e 0x236c47f80071126) (w 0xb6000882e803b 0x7447e806f034e 0x76003889311fe 0x148c3c489d50fe9))) (q (q (w 0x1c47c85ef0a7e 0x23dc46d801b011e 0x16f45ad88fd0b0a 0x16f400e8c0b003a) (w 0x5cc3c688da803b 0x6c43d82a304c6 0x224c01d88e91152 0x3e2c47f4049800e)) (q (w 0x148c3c588310092 0x6c047800702e6 0x22f2024c01d11b6 0x236c00d85031d72) (w 0x12e38f80498092 0x224c1648019014d 0x23f400e88db000e 0x6602580490022)))) (q (q (q (w 0x2a0c69e80911525 0x6c45488f90bf2 0x1e24164887b052e 0x1c44980010f46) (w 0x2d6c03188fe803b 0x394466801d0b86 0x761648019000e 0x1ac363851916e9)) (q (w 0xb2443d88ff179a 0x224c45482fd0426 0x252c4de801111f2 0x20435c877d0f22) (w 0x1c00c801d11fa 0x2da2024c01b011e 0x124362804b83b6 0x23c00e88fd0102))) (q (q (w 0x12a00ec0190036 0x126362808f0102 0x1f5c2c983c3086d 0x170c08986a9104a) (w 0x233434e8b7f1772 0x224c47e80e505fe 0x6c04788a9000e 0x6c024801d0032)) (q (w 0x2042ad40498032 0x12c5bf8b688097 0x12400d808f003a 0x142447e40198032) (w 0x1bac37288f9003b 0x22a400c88610d36 0x1e5401788f88093 0x23fc19b801910c2))))) (q (q (q (q (w 0x1c44988a90092 0x441d08024805f 0x11cc09187328097 0x19b41c380db07fe) (w 0x1ffc38d8a231576 0x20c4419883515a2 0x23e462282351636 0xbc47a81650096)) (q (w 0x6c00c88610572 0x22a402488ff066e 0x20c2017c0071126 0x21840038893194e) (w 0xfa025c0191152 0x218441588f70cc6 0x22a419b804b0032 0x12447f80071126))) (q (q (w 0x441d08820807f 0xbc46d803f11f2 0x2182017c01b0092 0x224c4548019194e) (w 0x3854449403f800e 0x3adc4104049800e 0x1bc01f88310092 0x4447e801b11b6)) (q (w 0x3adc4cd80248023 0x1c449801101aa 0x3c4c06240118032 0xb540088b53036a) (w 0xbc00c801b011e 0x23fc5088c92804b 0x23e40038893004a 0x6443088a90022)))) (q (q (q (w 0x1b943b480c4804b 0x224c47a802911fe 0x23e44548861000e 0x6c04782d50022) (w 0x74012802f0032 0x64430801111f2 0x384c44940119152 0xec47484b5000e)) (q (w 0x6400888db10c2 0x1c44980d51152 0x2b5441b40118032 0x6e01d88e88033) (w 0x7636d86fb17d9 0x4459989c720d9 0xa61678e6c804b 0x446ee8025000e))) (q (q (w 0x3acc4f588fc805f 0x211c25681550126 0x12d447c88611d06 0x21ec017803b11d2) (w 0x9416282cf05a2 0xa2012c0111bba 0x9460a87cf0dda 0x9645e8011000e)) (q (w 0x4434d82cf0129 0x308a014c0071126 0x22e41bf82970c9e 0x44178789004a) (w 0x4401486f311fa 0xfba017c0071126 0x1a7400388930c16 0xa437986f7005e)))))) (q (q (q (q (q (w 0x23f2014c8ff0022 0xbe0038893110e 0xbc11e826f0229 0x336441f86ed1186) (w 0xb3c42c85a91182 0x9445c80291666 0x2c45f402f8022 0x1bb443d802f142a)) (q (w 0x9400880290cfa 0x10c40dc804e8053 0xc0413a8307086a 0x26343c28d87132e) (w 0x55458c87d30fb6 0x240c42488631202 0xbe02180071126 0x137401fcdf70b1d))) (q (q (w 0x13d41f68413101a 0x1f943c7828100d2 0x10c34b8ad702ce 0x2ccc14b85a9005e) (w 0x2d3c3768b63182a 0xec4748cd9000e 0x4433e887b1bba 0x1374118803e8093)) (q (w 0x336460a85a9101a 0x24d201fc0110dda 0x9fc2d084330686 0x1a44cf898d1296) (w 0x13d43e984bd0976 0xf0c20985930996 0x12443285ed007e 0xbc02186971126)))) (q (q (q (w 0x305459982970b52 0x1c5a786ed16c6 0x377401d88e919b2 0xfe008867d10f6) (w 0xbc01f811f10cd 0x23a46ee85a90086 0x2d3c43d8cd90076 0x30545b180070cfa)) (q (w 0x443768b33052e 0x2c6475988de807f 0x554404809311fa 0x210c42e88dd02ce) (w 0x305414b803f11c2 0x3364599887b16c6 0x1c449867d0dda 0x4201fc0111bba))) (q (q (w 0xa401f804701f2 0x77406a4025804a 0x7c0038893013e 0x1c44981110022) (w 0x2fd4601401f8022 0xd4447f80071126 0x3cd2014c01f00ca 0xa443d403f9fd2)) (q (w 0x9469080108053 0x7e012801f0052 0x441628d4304c1 0x2e6c4d9809e8053) (w 0x11c01480110b8e 0x5ea00fc025003e 0x20da014c84300aa 0x2f6c01484ff0f7a))))) (q (q (q (q (w 0x12607280888053 0x23f2025ca5b0021 0x2342024c0070092 0x13e42d88d30252) (w 0x13c25788290031 0xbc024838105f6 0x98c01d88e9052e 0x1bb42e380071126)) (q (w 0x442d480430b76 0x9400f804b0b82 0x3364008801f1666 0x12200cc01f0022) (w 0x443768a57007e 0x6402585c10b8e 0x4200cc025003e 0x6443d80258cfa))) (q (q (w 0x2da200cc8bd003e 0x1bcc2608405180a 0x6407288fd0022 0x644a48010803f) (w 0x441786f8805f 0x23d446d88f911fe 0x1bcc37b86ed11fa 0xbc00880071126)) (q (w 0x1014011402f91d2 0x134460240238032 0xfe36280111fd2 0x8c7f78fbb20d9) (w 0x8e00886c5007e 0x23fc005867d10f5 0x138c46688f50046 0x642028011005e)))) (q (q (q (w 0xc1c13b400b803e 0x283c3ea85f7199a 0xdd442a401f9416 0x1574037800f0047) (w 0x2fc47e8065000e 0x2c01d88ff0022 0x1940038022805f 0x8e005803b11fe)) (q (w 0x31143648185105d 0x23f447f80071126 0x2c01d8011017e 0x4405f88fd00de) (w 0x1fc683403f8016 0x614417904f0142 0x642028893008e 0xbc00880bf11fa))) (q (q (w 0x194011800f1f8e 0x2c003803b11fe 0x2e6c023400f807e 0x44005803b001e) (w 0x224c0168bcc8017 0x54a007c06f000e 0x224c06a8011165e 0x8e351800b000e)) (q (w 0x1340038d3d1125 0x2ccc02280f5052e 0x8c66c85a90cfa 0x8e00c84050022) (w 0x354016c26f04d1 0x224c01188fd0102 0x8e0058011000e 0x1c449880911f9))))))) (q (q (q (q (q (q (w 0x3acc7f78040805f 0x8c008802f017e 0x222c023402f90c2 0xbc00888610566) (w 0x2cbc008402f91f2 0xbe005802f007f 0x23fc43d800f11f9 0xbc6b9853f17d2)) (q (w 0x3e011800b0022 0x2342011c03f0015 0x42017c85b0f7a 0x1614005403f9666) (w 0x104014802e8083 0xfc14b82d11786 0x64202802d06a2 0x35cc01d8023001e))) (q (q (w 0x945a7800b0022 0xa6c0244007800e 0x1c47e80e510b6 0x446b9802510f6) (w 0x1e011800f0016 0x11a007c00f04c1 0x3c005800717d2 0xd9404d40078022)) (q (w 0x1c490400b839e 0x4600388fa801f 0x39ea00cc2491151 0x3a62011c6dd08c2) (w 0x7c410b858b14da 0xec07b832503ee 0x373430282150c7e 0x8c4e540258dce)))) (q (q (q (w 0x373455580250642 0x18fc10a86e70c0a 0x1c00c88fa8047 0x9600180108033) (w 0x27b41fb858d0f6d 0x15dc73584f109e6 0x3417c4029800e 0xcc2c681cf0b16)) (q (w 0x944b880291302 0x2bd2014cbab0c7e 0x136c3db853302c2 0x162c2f590152012) (w 0x2e3434c402f8b1a 0xfe0038d9d123a 0x405401780eb09b5 0x16341168189007e))) (q (q (w 0x136a017c5e10b16 0x78c0b086990666 0xbc36b84f30f6e 0xcc2c5858d0bd6) (w 0x36dc449402f800e 0x23ec1bf802e807f 0x36fc434402f800e 0x26c14782970d26)) (q (w 0x27f4017836f1f66 0x6431f803f104a 0xa43038bab0bd6 0x19d42f0858b0b1a) (w 0x1c01986790cf6 0xdbc04d9076805f 0x137201fc0071232 0x12bc1e188d5202a))))) (q (q (q (q (w 0x204450587930b26 0xfc44282631fca 0xcc0178919113a 0x6431f803b11d2) (w 0xa45d585eb0046 0x1c2f0858b0b1a 0x398c2bc84f2805f 0x2f647d984f2807f)) (q (w 0xfc01785770dc6 0xdfc014858d0b16 0x1a22014c63f0032 0x1ec6d984190836) (w 0x2fb410e8e1909ea 0x18fc01486dd0db6 0xbe5d5858b0b1a 0x136c01fc0070d31))) (q (q (w 0x2eac80480eb005e 0x1da017c58b0b1a 0x1a641bf88150786 0xec01787b70022) (w 0x16342c586070bd6 0xa43b480230032 0x16c34c4029800e 0x16342c58029202a)) (q (w 0x161401280071756 0xbe15588928053 0x17a434281ed0a49 0xfc424584850b9e) (w 0xa400c837f0c7e 0x1a2c2fa80070b0a 0x10631f8bed0dc6 0x13cc26b87b70d31)))) (q (q (q (w 0x118422e8edf0dae 0x3f642c583b90892 0xa42c6803b06d6 0x10e00380410062) (w 0x23ec47e8c4f1125 0x1122022c023000e 0xbc42f4858b1682 0xc40218045039e)) (q (w 0xdfc31f803b0082 0xa601480230032 0x18fc763800b17d9 0x2044582400b8052) (w 0x2472014c8fd005e 0xbe0038699025e 0x8c00c80290021 0x27cc23f863c8053))) (q (q (w 0x83c61b816b1592 0x252c40b89730f26 0x1cac3fb8693101e 0x14ec300825b0072) (w 0x174c18686ab0a7a 0x23a44ea8f2d0d8a 0x21ec47a837f0076 0x2964003837f12f6)) (q (w 0xdfc331897b11fa 0x442c280230032 0x9400380290016 0x6600382da8017) (w 0x27b2011c0070dfd 0x1c6d34029800e 0xe600389608063 0xa7a01dc00704b1)))))) (q (q (q (q (q (w 0x1fc5bd4007800e 0x10e15888a88083 0x2802022c07f1d81 0xb1c02240478a9e) (w 0x1261148106808b 0x5da025cb730749 0x171411f404d8b7e 0x14e34182bc809f)) (q (w 0x23a2017c02f001d 0x15b447440558882 0x16e22288e880af 0x23a2031c57111d1) (w 0x151c47440658a96 0x1a606488e880cf 0x23a2035c0c311d1 0x3d04474406d8a9a))) (q (q (w 0x1c629588e880df 0x23a2039c52911d1 0x143c22440778a5e 0x26287800880f7) (w 0x7fa040c50f0b01 0x23412040838dd2 0x183414940878dce 0x16344c08eaf059a)) (q (w 0x1c4a044c37d008e 0x1ec43da870702d2 0x1fc492408b87d6 0x108c00b408d924e) (w 0x13d47d983bb130e 0x24e61b872a802f 0x1c204ac06709b5 0x25e6298b431496)))) (q (q (q (w 0x266039901b00ed 0x25404c809709ad 0x25e76d8f16812b 0x6e40a7816b0e71) (w 0x1aec03289ca8137 0x15c019409d8d7a 0x194013405780c6 0x83401b409f80da)) (q (w 0x249c82e8c30806f 0x740248f008143 0x763748b1706be 0x1c201dc03b20fd) (w 0xad4430404980de 0x1ae0358076814b 0x8a409e86470099 0x13608185c5049e))) (q (q (w 0x70a053c3230171 0x367c008407d80fa 0x282437a80a68153 0x202c27940a7849e) (w 0x1340f4407980f2 0x2ae0098002809b 0x2b62c5806f05ed 0x374203ec12700f9)) (q (w 0x2be1a5863b02da 0x1be2c5858d00dd 0x1ca058c05b00e5 0x3b449340738276) (w 0x1b0a05bcc31184e 0x9c0d084db01e6 0x2ee1e18f848173 0x23da05ec6170171))))) (q (q (q (q (w 0x2824011407580ea 0x30e7508e98817f 0x26045f68f0d1811 0x722062c37d01de) (w 0x23e447a8aeb080e 0x31e03a88f7117a 0x22a412689f910f5 0x2fc36140c991fe)) (q (w 0x314c03840bf8d7e 0x2f9c47c40cb80ee 0x224a066c8f711ea 0x265a068c8ff066e) (w 0x32040654037806e 0x74401082cc8197 0x37dc1664021973e 0x320401080f3063a))) (q (q (w 0x1bc03b402189b6 0x344454407780aa 0x2844fb87be81a3 0x3abc1e9805d0b12) (w 0x136c26b8061017e 0x19c039855d0052 0x3cc202ec0430062 0x8c061860500aa)) (q (w 0x156033861b039e 0x15c02a805d0021 0xc4033807300c6 0x304064405591fe) (w 0xc401484db1862 0x3ecc3b3405d8aba 0x33c2c3836506ce 0x32c4042800880c7)))) (q (q (q (w 0x1b2c1df832f09f2 0x26031824d0b1e 0xd40048c3b0a09 0x252c02e81a10aa2) (w 0x1574349880f137a 0x2602180550062 0x1b34214832f0119 0x2834407824d137a)) (q (w 0xc402180290d26 0x30da004c0110012 0x2b945628737029e 0x96c0578811101e) (w 0x1e443d88f50d26 0x15742b185651862 0xcbc35b827c806b 0x26f42c686cd04a6))) (q (q (w 0xd430d8693101e 0x15401880430052 0x18a004c0110012 0x2447f40318b12) (w 0xd612588928013 0x41404c40559152 0x2403384db09ae 0xb9428c8c0c80bb)) (q (w 0xbf434988110eb2 0x84c454889301a2 0x10c02a80638086 0x23fc008800900ba) (w 0x1b0c03b8eae8013 0x19c30d80230c0a 0x3abc03080be80ab 0x136a02eca0109b6))))))))) (q (q (q (q (q (q (q (w 0x15402e84d70196 0x23da02ac00900ce 0x1ea02ec8f51cae 0x11c74c858b1cd6) (w 0x14c75040618396 0x181405c81cb00c2 0x25cc02e861b0046 0x10c49c8693102e)) (q (w 0xc0238eaf00aa 0x5c53f40238012 0xfc424381cb124e 0x6440a38081059a) (w 0x1b24214832f05e2 0x15740238eaf0d9a 0x10c004802313ee 0x23fc008800300aa))) (q (q (w 0x3df47118c80802f 0x19c26d801700e2 0x3bdc01d40238006 0x408c2c2858d09de) (w 0x2543668bd1065e 0x19c26b83d109b6 0x5c4fb80570aba 0x8c00480030086)) (q (w 0x18c02180348013 0x4445480170012 0x161c02c400991fe 0x3aa403a83c309ae) (w 0x10c00485850052 0x8e20580c6802f 0x94c2a78d990e09 0x5c01480230b1a)))) (q (q (q (w 0x3aa4349881712e6 0x2f200bc0430012 0x11c7578ea9018a 0x2401280170112) (w 0x34cc06f40178022 0x23e43e382fd036e 0x22a444988f700be 0x2044507880f1296)) (q (w 0x2d3c0218928806b 0x12ec01a86928077 0x10c00d803b097a 0x29c476f40358b3a) (w 0x161c1eb84a709ae 0xdcc5b38a1702fe 0x19145398a1b0f86 0x242d886e713b6))) (q (q (w 0xc2d88035002e 0xd62c280170012 0x2cc3a080911885 0x12f438181d31506) (w 0x30bc4a5871b158e 0x203c40c87590f26 0x254c349814f1022 0x21ec0b982fd12f2)) (q (w 0x2400d84c11126 0x22a400b8b4f0086 0x101438e8bd68077 0x23e403a840b0f5e) (w 0x53c04380050046 0x25cc49784bd11b6 0x1fa461787931942 0x1a4c4088817141e))))) (q (q (q (q (w 0x84c44988f711ea 0x2792002c4c10036 0x3e8c0b780b50346 0x30dc383876f0eb6) (w 0xca4749814f097a 0xbf43e3892f185e 0x224c47a88f9055e 0x20443ac8a0f0426)) (q (w 0x206438d881712e6 0x142e9800b0d26 0x10c00b80090036 0x22a401d827b006a) (w 0x97c13840058022 0x11d408580368013 0x5e55b8c830c42 0x3162011cbb10d25))) (q (q (w 0x376c1c2403582aa 0x5540b84037870e 0x14e17e86d88077 0x2b3a003c07f000d) (w 0x247202ac7d30efa 0xc02cc03f082a 0x17e017886080bb 0x22a434982bb0192)) (q (w 0x375c02f887a80c3 0x30c401f405f9fca 0x424407894b0a0a 0x157431a86370e7a) (w 0xc443d406389c6 0x157403186cb067a 0xc640789bd1152 0x224c06880531635)))) (q (q (q (w 0x283c3ac89bd0062 0x10c3498811101e 0x1446688f71152 0xf7c01c40318006) (w 0x4084349403992b2 0xcfc39e804308fa 0xc447a80390682 0x22a447b800309c6)) (q (w 0x236a018c55d000a 0xf6c01f403980b2 0x142af803880a7 0x1c14a40398062) (w 0x57c09c832f0c3e 0x26f42d08d4b1b72 0x205c407879312e6 0x3244fc80611022))) (q (q (w 0x12bc01c88f5049a 0x22a447b88cd11b6 0xc42b1855f0aca 0x14c0014007800a) (w 0x26f4523800510f6 0x26f45c488f5101e 0x22a400388f7101e 0x1c002805e800f)) (q (w 0x1e00888ff1152 0x26f44a5834d1a35 0x3abc0e580ac8063 0x1240368065004e) (w 0x1b342ae858b0b1a 0x1c47f887b1ec2 0xe643d88ff067a 0x3f940578031101d)))))) (q (q (q (q (q (w 0xe4449826311ea 0x21ec45482a5067a 0x3c47f84e30b0a 0x1aa018c007000a) (w 0xcc013805b00da 0xbcc17b83670396 0x1da013c3cd1d5e 0x9e037802700ca)) (q (w 0x14449802f01a9 0x440038031004e 0x12bc12d892a800f 0x9e45488cd10f6) (w 0x1e00380050022 0x282c466803b10c1 0x22a461a80319022 0x440038005005e))) (q (q (w 0x6c0028026800f 0xc43494007800e 0x10c00388a9005e 0x152002c011000a) (w 0xcbc4e04007958a 0x161475d88f511f2 0x1cc2010c0210342 0x269449c8cd70aba)) (q (w 0x224c622893e804f 0x26f4054802110f6 0x2a42c28693101e 0x2b2400b40218052) (w 0x23d43f487ff12e6 0x23e443d88f70816 0xe343498811102e 0x76416f80a9004e)))) (q (q (q (w 0x1402389cb017a 0x1a4c40789bd035e 0xc01480a90042 0x1c403480328043) (w 0x8401f40278162 0x18e41da808a8043 0x23d451187930966 0x233448e8507082a)) (q (w 0x204400284e30026 0x1f3412d881712e6 0x1a4c407894b137a 0x12009c0210006) (w 0x15c01340298156 0x2a4009887a804f 0x165409a80168027 0x29fc20585f7132e))) (q (q (w 0x1ffc40789bd11ee 0x204450587e9102e 0x4c05482df0d26 0x138c01e401391f2) (w 0x252c43d88930006 0x1a4c408880f137a 0x4c010808f0152 0x541e8800c8027)) (q (w 0x3aec0d08b9f09be 0x1e7c1a9831b170e 0xadc011400d800a 0x23dc4238a7f132e) (w 0x1e7c640800d002b 0x141a98d0d0366 0x17ec099400d8026 0x18e447883490c3e))))) (q (q (q (q (w 0x282c67889c11442 0xd1c40b89731022 0x3244349880f137a 0x1a4c4088a0f060e) (w 0x211c44982b70cb6 0x5e006801304f6 0x26f400f82e11905 0x2044407862308a6)) (q (w 0xadc34980750d4a 0x102c44980150426 0x5c47b884714fe 0xa006c03f001a) (w 0x3200ac0051a7e 0x5444940178052 0xa7200ac013001a 0x1fc493807d1a0e))) (q (q (w 0x354007891d003f 0x4c0028017002a 0x52447a4015801a 0x2abc4308003008a) (w 0x340098a7f0816 0x3647f88f9002a 0x34002802d0005 0x1ddc203866a8027)) (q (w 0x17dc61b81c515d6 0x1ffc4b9809b0b26 0x205c40c8a0b0f26 0xdfc45e86931022) (w 0x562f5818d0036 0x2d3411e8d090c2d 0x207400a837d008e 0x23dc47a80031126)))) (q (q (q (w 0x2dbc05486e910f6 0x4c1338b4f0106 0x56006800514d2 0x1db43948c5d0375) (w 0x2bac56483af0f62 0x33c421980cd151e 0x23dc40e81c50b26 0x1f4c3be87eb0816)) (q (w 0x1cfc271825d0fbe 0xc2838793158a 0x233447a825b095e 0x34002801b10f6) (w 0xd8c00140178152 0x5a010c0050dd2 0x3200ac0150026 0x5447c40218042))) (q (q (w 0xb40be811c802b 0x8e00282c1162e 0x12543b48197051d 0xb041af8b170dba) (w 0xe8a014c0050dd2 0x1041218c2909ce 0xa465f865d0e86 0xd7c36e84950046)) (q (w 0x540028b170dd2 0x2ec26e4015801a 0x12c1d380190146 0x2fb435f81f906c2) (w 0x1a0411e89cb0c2e 0x8400a80a50dd2 0x4c00b80830bd6 0x23e4001800d000a))))))) (q (q (q (q (q (w 0x2dcc23682e2802b 0x20c5b780971396 0x7424a865d043e 0x1b7465f8b170e86) (w 0xfc00286e906be 0x32fc58b8743003a 0x4c00a835f0dba 0x84002800d0dd2)) (q (w 0x2992009c011001b 0x2743088a09013e 0x5e00f804c802b 0x29c00b891d0021) (w 0x1400986f5007e 0x5e00280130c1e 0x5600286f50029 0x5c002860f001d))) (q (q (w 0x21c73680178026 0xfa00cc013004a 0x9400c8d3f0c1e 0x1a009c0050026) (w 0x233412d84af02aa 0x2a400b886110f6 0x183c00680150026 0x16008800d000a)) (q (w 0x15040288cf90b2d 0x27545078207081e 0x55447688111416 0x3600288fc800f) (w 0xc4c57980e112f1 0x133426281d68027 0xfc20a800e802b 0x21ec3dc875e802f)))) (q (q (q (w 0x13c20785410c72 0x27544b989bd1296 0x204440b880f10c2 0xfc47f8693000e) (w 0x86400288fd001e 0x5e00b800f11ea 0x21ec12d80150729 0x22a40038861005e)) (q (w 0x6a003c00511fa 0xc3400388ff0aea 0x1400b88a911fa 0x13c0074007919a) (w 0x10c05480a5007e 0x224a003c91d000e 0x4200ac8471a7e 0x2c0c47c4007800e))) (q (q (w 0x6c83640178a6e 0x3a00bc005002e 0x29448e820b003e 0x3400b80430152) (w 0x44466800700ba 0x3840718278800f 0x1304145850a801f 0x1a4c0068811000e)) (q (w 0x1aa40f38594802f 0x37457940198c02 0x914015830f0ef6 0xda00dc6391bc6) (w 0x3f41a086030e12 0x6440c871b0036 0x20442588a0b13aa 0x26f440b89731bc6))))) (q (q (q (q (w 0x3cf200dc693101e 0x115c0a780e30126 0x2c0c13589eb0d52 0x27542078a0b0bf2) (w 0x23d200ec6931022 0xd4430401f802e 0x16347d98535052a 0x243bd83ad0476)) (q (w 0xdfc331872b0e5e 0x224c1a98de30962 0x2612d887b0002 0x1bc29983cd004d) (w 0x24189883915e6 0x25cc38c825b10f6 0x6440789bd102e 0x44498a0b13aa))) (q (q (w 0x1c0a004c6931022 0x52c2cb82c30766 0x162c204402182aa 0xd4c01088610582) (w 0x1dc443d81bf002a 0x91439787270f9a 0xc00480130f26 0x1304145889311ee)) (q (w 0x275400c894b141e 0x204425880011416 0x25cc40789bd1bc6 0x23fc0038693102e) (w 0x15f2000c00d003e 0x27f412288a90682 0x203c4de881712e6 0x20444ea8a0b0032)))) (q (q (q (w 0x55400740098d26 0xc4c4548af30036 0x243498811141e 0x23fc00288fd0cc6) (w 0x41b400b88f50002 0x23da000c005002e 0x1a4c40888fd0516 0x400580070982)) (q (w 0x7447c4001800a 0x23f400080070982 0x2da000c011000a 0x402180a9052e) (w 0x415b8846800b 0x440018011000a 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R (R (R Z4055 u48 48) u90 90) u112 112)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2266840 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1105,(R Z1796 u67 67),(R u50 Z2771 50)⟩,⟨⟨Z513,Z4073,Z513,Z513⟩,(R Z1346 u59 59),(R u7 Z1978 7),Z2906⟩,⟨⟨(R u7 Z697 7),Z4153,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u26 Z1486 26),(R u44 Z2231 44),(R Z3316 u112 112)⟩,⟨Z939,Z1589,(R Z2432 u112 112),Z3566⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3874,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),Z1841,Z2808⟩,⟨⟨Z564,Z4090,Z564,Z564⟩,Z1380,Z2040,(R (R Z3104 u108 108) u122 122)⟩,⟨Z735,Z1522,Z2304,Z3352⟩,⟨Z992,Z1634,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3614⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4021,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1193,Z1886,Z2835⟩,⟨⟨Z613,Z4108,Z613,Z613⟩,Z1406,Z2117,(R Z3208 u125 125)⟩,⟨(R u113 (R u65 Z828 65) 113),Z1544,Z2348,Z3412⟩,⟨Z1031,(R u113 (R u65 Z1685 65) 113),Z2690,Z3706⟩⟩,⟨⟨⟨Z460,(R (R Z4040 u48 48) u112 112),Z460,Z460⟩,(R u57 (R u26 Z1226 26) 57),(R u70 Z1940 70),Z2857⟩,⟨⟨(R u6 Z651 6),Z4128,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1430,(R (R Z2169 u108 108) u122 122),(R Z3262 u123 123)⟩,⟨Z900,Z1569,Z2395,Z3508⟩,⟨(R u6 Z1069 6),Z1749,(R u113 Z2733 113),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1120 7),(R u44 Z1801 44),Z2783⟩,⟨⟨(R Z522 u67 67),Z4077,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1356,(R u71 Z1994 71),Z2910⟩,⟨⟨(R u7 Z704 7),Z4157,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u26 Z1492 26),(R u44 Z2238 44),Z3320⟩,⟨(R Z948 u67 67),(R Z1613 u64 64),(R u121 (R u113 Z2529 113) 121),Z3574⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3879,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1155 71),(R Z1849 u108 108),Z2813⟩,⟨⟨(R Z576 u108 108),(R (R Z4094 u48 48) u112 112),(R Z576 u108 108),(R Z576 u108 108)⟩,Z1384,(R (R Z2061 u72 72) u112 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z777,(R Z1530 u90 90),(R (R Z2323 u105 105) u125 125),Z3373⟩,⟨Z999,Z1638,(R u113 Z2624 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4026,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1200,(R Z1900 u69 69),Z2839⟩,⟨⟨Z622,Z4113,Z622,Z622⟩,Z1410,Z2126,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z845,Z1550,Z2362,Z3441⟩,⟨Z1037,(R u50 Z1705 50),(R Z2694 u114 114),Z3737⟩⟩,⟨⟨⟨Z474,Z4045,Z474,Z474⟩,(R u26 Z1271 26),(R u70 Z1947 70),(R Z2882 u52 52)⟩,⟨⟨(R u70 Z667 70),(R (R Z4132 u48 48) u112 112),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1456,(R u44 Z2177 44),Z3294⟩,⟨Z911,Z1573,Z2401,Z3515⟩,⟨(R u6 Z1076 6),Z1763,(R Z2750 u125 125),Z3803⟩⟩⟩,⟨⟨⟨⟨Z161,Z3859,Z161,Z161⟩,(R u7 Z1127 7),Z1826,Z2794⟩,⟨⟨Z528,Z4081,Z528,Z528⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2002 71),Z3052⟩,⟨⟨(R u71 Z720 71),Z4161,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u26 Z1499 26),Z2278,Z3327⟩,⟨(R Z973 u52 52),Z1618,(R u50 Z2560 50),Z3589⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3883,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1172,Z1860,Z2818⟩,⟨⟨Z580,Z4099,Z580,Z580⟩,(R u26 Z1388 26),(R u57 Z2072 57),(R (R Z3184 u58 58) u64 64)⟩,⟨(R (R Z791 u72 72) u112 112),Z1535,(R (R Z2328 u105 105) u125 125),Z3380⟩,⟨Z1003,(R u1 Z1647 1),Z2639,Z3644⟩⟩,⟨⟨⟨(R u26 Z431 26),Z4031,(R u26 Z431 26),(R u26 Z431 26)⟩,(R Z1210 u72 72),(R u6 Z1912 6),Z2846⟩,⟨⟨(R Z631 u69 69),Z4118,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1420,Z2135,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u26 Z856 26),Z1558,Z2374,Z3469⟩,⟨Z1048,Z1721,(R Z2699 u114 114),Z3757⟩⟩,⟨⟨⟨Z493,Z4064,Z493,Z493⟩,(R (R u26 Z1291 26) u58 58),Z1952,Z2890⟩,⟨⟨(R u70 Z674 70),Z4138,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1476 u89 89) u125 125),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3301⟩,⟨(R Z921 u3 3),Z1579,Z2421,Z3524⟩,⟨(R u70 Z1091 70),Z1777,Z2757,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3864,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u71 Z1139 71),Z1832,(R Z2804 u114 114)⟩,⟨⟨Z554,Z4086,Z554,Z554⟩,(R u26 Z1376 26),Z2011,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z727 71),Z4165,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1510,Z2289,Z3335⟩,⟨Z980,Z1623,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3598⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4017,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1186 u8 8),(R Z1875 u5 5),Z2823⟩,⟨⟨(R Z601 u5 5),Z4103,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1392,(R u57 Z2080 57),Z3204⟩,⟨(R u1 Z806 1),Z1539,Z2336,Z3386⟩,⟨Z1022,(R u65 Z1673 65),Z2680,Z3663⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4036,(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1215 u72 72),(R u6 Z1924 6),Z2853⟩,⟨⟨(R u6 Z642 6),Z4123,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1424 u90 90),(R (R Z2165 u105 105) u108 108),Z3257⟩,⟨Z872,Z1564,(R Z2379 u112 112),Z3486⟩,⟨Z1057,(R (R Z1743 u66 66) u114 114),(R (R Z2725 u49 49) u61 61),Z3780⟩⟩,⟨⟨⟨Z504,Z4068,Z504,Z504⟩,(R (R u26 Z1295 26) u58 58),(R u7 Z1971 7),Z2899⟩,⟨⟨(R u7 Z688 7),(R (R Z4143 u48 48) u112 112),(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2222 u105 105) u123 123),(R Z3311 u112 112)⟩,⟨Z929,Z1584,Z2427,Z3548⟩,⟨(R u70 Z1099 70),Z1786,(R u50 Z2764 50),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1113 7),(R Z1798 u67 67),Z2777⟩,⟨⟨Z516,Z4074,Z516,Z516⟩,(R Z1347 u59 59),(R u71 Z1988 71),Z2907⟩,⟨⟨(R u7 Z700 7),Z4154,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1487 26),(R u44 Z2232 44),Z3317⟩,⟨Z942,(R Z1609 u64 64),(R Z2433 u112 112),Z3568⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3875,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),(R Z1846 u108 108),Z2810⟩,⟨⟨Z565,Z4091,Z565,Z565⟩,Z1381,Z2043,Z3158⟩,⟨Z745,Z1523,Z2306,Z3353⟩,⟨Z994,Z1635,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3615⟩⟩,⟨⟨⟨Z391,Z4022,Z391,Z391⟩,Z1194,Z1889,Z2836⟩,⟨⟨Z616,Z4109,Z616,Z616⟩,Z1407,(R u44 Z2119 44),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u65 Z830 65),Z1546,(R Z2351 u48 48),Z3415⟩,⟨Z1032,Z1693,Z2691,Z3710⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z4042,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R u57 Z1229 57),(R u70 Z1941 70),Z2859⟩,⟨⟨(R u6 Z653 6),Z4129,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1450 u61 61),Z2170,(R (R Z3263 u123 123) u125 125)⟩,⟨Z902,Z1570,Z2396,Z3509⟩,⟨(R u6 Z1071 6),Z1752,(R u113 Z2738 113),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3841,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1122 7),Z1803,Z2787⟩,⟨⟨(R Z525 u67 67),Z4078,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1365,(R u71 Z1997 71),Z2911⟩,⟨⟨(R u7 Z706 7),Z4158,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u26 Z1493 26),(R u44 Z2239 44),Z3321⟩,⟨(R Z950 u67 67),Z1614,(R u121 (R u113 Z2531 113) 121),Z3575⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3880,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1156 71),(R Z1850 u108 108),Z2814⟩,⟨⟨(R Z577 u108 108),Z4096,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1385,(R (R Z2063 u72 72) u112 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R (R Z787 u72 72) u112 112),(R Z1532 u90 90),(R (R Z2325 u105 105) u125 125),Z3375⟩,⟨Z1000,Z1639,Z2626,Z3632⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4027,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1202,(R Z1901 u69 69),Z2840⟩,⟨⟨Z625,Z4114,Z625,Z625⟩,Z1411,(R u44 Z2128 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u26 Z847 26),Z1552,Z2363,Z3443⟩,⟨Z1039,(R u50 Z1707 50),(R Z2695 u114 114),Z3746⟩⟩,⟨⟨⟨Z480,Z4046,Z480,Z480⟩,(R u26 Z1274 26),(R u70 Z1949 70),(R Z2883 u64 64)⟩,⟨⟨(R u70 Z668 70),Z4134,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1457,Z2181,Z3295⟩,⟨Z913,Z1575,(R Z2404 u48 48),Z3517⟩,⟨(R u6 Z1077 6),(R Z1768 u3 3),Z2753,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3860,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1129 7),Z1828,(R Z2800 u114 114)⟩,⟨⟨Z529,(R (R Z4082 u48 48) u112 112),Z529,Z529⟩,(R Z1373 u123 123),(R u71 Z2003 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4162,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u26 Z1500 26),Z2280,Z3328⟩,⟨(R Z975 u52 52),Z1620,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3591⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3884,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1178,Z1866,Z2819⟩,⟨⟨Z590,Z4100,Z590,Z590⟩,(R u26 Z1389 26),(R u57 Z2074 57),Z3198⟩,⟨(R u1 Z795 1),Z1536,Z2329,Z3382⟩,⟨Z1004,(R u1 Z1649 1),(R Z2645 u123 123),Z3645⟩⟩,⟨⟨⟨(R u26 Z433 26),Z4033,(R u26 Z433 26),(R u26 Z433 26)⟩,(R Z1212 u72 72),(R u6 Z1918 6),Z2847⟩,⟨⟨Z633,Z4119,Z633,Z633⟩,Z1421,(R Z2142 u58 58),Z3245⟩,⟨(R u50 Z858 50),Z1561,(R Z2376 u112 112),Z3472⟩,⟨(R Z1051 u69 69),Z1724,Z2700,Z3775⟩⟩,⟨⟨⟨(R Z496 u3 3),Z4065,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R u26 Z1292 26) u58 58),(R u7 Z1965 7),Z2893⟩,⟨⟨(R u70 Z676 70),Z4139,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1477 u89 89) u125 125),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3303⟩,⟨Z925,Z1581,Z2422,Z3539⟩,⟨(R u70 Z1093 70),Z1778,(R u50 Z2758 50),Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3866,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u71 Z1142 71),Z1835,(R Z2805 u114 114)⟩,⟨⟨Z555,Z4087,Z555,Z555⟩,(R u26 Z1377 26),Z2023,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z729 71),Z4166,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1511,(R Z2297 u61 61),Z3339⟩,⟨Z985,Z1625,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3603⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4018,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1187 u8 8),Z1880,Z2824⟩,⟨⟨(R Z602 u5 5),Z4104,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1393,(R u57 Z2081 57),(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z814 u49 49),Z1540,Z2337,Z3388⟩,⟨(R Z1025 u5 5),(R u113 (R u65 Z1676 65) 113),Z2681,Z3665⟩⟩,⟨⟨⟨Z448,Z4037,Z448,Z448⟩,(R u57 (R u26 Z1220 26) 57),(R u6 Z1925 6),Z2854⟩,⟨⟨(R u6 Z647 6),(R (R Z4124 u48 48) u112 112),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1425 u90 90),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z1565,(R Z2381 u112 112),Z3500⟩,⟨(R u6 Z1060 6),(R (R Z1744 u66 66) u114 114),(R (R Z2726 u49 49) u61 61),Z3783⟩⟩,⟨⟨⟨Z506,(R (R Z4069 u48 48) u112 112),Z506,Z506⟩,Z1322,(R u7 Z1974 7),Z2900⟩,⟨⟨(R u7 Z691 7),(R (R Z4144 u48 48) u112 112),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,(R u44 Z2225 44),(R Z3313 u112 112)⟩,⟨Z931,Z1585,(R Z2429 u112 112),Z3550⟩,⟨(R u70 Z1100 70),Z1789,(R u50 Z2765 50),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3835,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u7 Z1116 7),Z1799,Z2781⟩,⟨⟨Z519,Z4075,Z519,Z519⟩,Z1353,(R u71 Z1991 71),Z2908⟩,⟨⟨(R u7 Z701 7),Z4155,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1488 26),(R u44 Z2233 44),Z3318⟩,⟨(R Z945 u67 67),(R Z1610 u64 64),(R u121 (R u113 Z2525 113) 121),Z3570⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3876,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),(R Z1847 u108 108),Z2811⟩,⟨⟨Z567,Z4092,Z567,Z567⟩,Z1382,Z2049,Z3178⟩,⟨(R (R Z761 u8 8) u48 48),(R Z1528 u90 90),Z2311,Z3355⟩,⟨Z996,Z1636,(R u113 Z2621 113),Z3616⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4023,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1196,Z1892,Z2837⟩,⟨⟨Z618,Z4111,Z618,Z618⟩,Z1408,(R u44 Z2121 44),Z3211⟩,⟨(R u113 (R u65 Z834 65) 113),Z1547,Z2360,Z3417⟩,⟨Z1034,(R u50 Z1696 50),Z2692,Z3733⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z4043,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R u57 Z1232 57),(R u70 Z1944 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z661 70),Z4130,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1451 u61 61),(R u44 Z2172 44),Z3291⟩,⟨Z905,Z1571,Z2398,Z3510⟩,⟨(R u6 Z1073 6),Z1754,(R u113 Z2739 113),Z3792⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3854,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u7 Z1124 7),(R u44 Z1804 44),Z2788⟩,⟨⟨(R Z526 u67 67),Z4079,(R Z526 u67 67),(R Z526 u67 67)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1999 71),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z714 71),Z4159,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u26 Z1494 26),(R u44 Z2243 44),Z3323⟩,⟨Z951,Z1615,(R u121 (R u113 Z2532 113) 121),Z3577⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3881,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1158,(R Z1851 u108 108),Z2815⟩,⟨⟨(R Z578 u108 108),Z4097,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u26 Z1386 26),(R u57 Z2067 57),(R (R Z3182 u61 61) u64 64)⟩,⟨(R (R Z789 u72 72) u112 112),(R Z1533 u90 90),(R Z2326 u125 125),Z3376⟩,⟨Z1001,Z1640,Z2630,Z3633⟩⟩,⟨⟨⟨Z421,Z4028,Z421,Z421⟩,Z1204,Z1905,Z2841⟩,⟨⟨(R Z627 u69 69),(R (R Z4115 u48 48) u112 112),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1418,(R u44 Z2130 44),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u50 Z849 50),Z1553,Z2365,Z3445⟩,⟨Z1041,(R u50 Z1710 50),(R Z2696 u114 114),Z3754⟩⟩,⟨⟨⟨Z484,Z4047,Z484,Z484⟩,(R u26 Z1277 26),(R u70 Z1950 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z670 70),Z4135,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,Z2185,Z3297⟩,⟨Z916,Z1576,Z2419,Z3519⟩,⟨(R u70 Z1086 70),Z1774,(R u50 Z2754 50),Z3806⟩⟩⟩,⟨⟨⟨⟨Z187,Z3861,Z187,Z187⟩,(R u7 Z1130 7),Z1829,(R Z2801 u114 114)⟩,⟨⟨(R u44 Z531 44),Z4084,(R u44 Z531 44),(R u44 Z531 44)⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z2004 71),Z3096⟩,⟨⟨(R u71 Z723 71),Z4163,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1505,Z2283,Z3331⟩,⟨(R Z977 u52 52),Z1621,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3593⟩⟩,⟨⟨⟨Z368,Z3886,Z368,Z368⟩,Z1181,Z1869,Z2820⟩,⟨⟨Z596,Z4101,Z596,Z596⟩,(R u26 Z1390 26),(R u57 Z2076 57),Z3199⟩,⟨(R u1 Z798 1),Z1537,Z2334,Z3384⟩,⟨Z1013,(R u1 Z1655 1),Z2678,Z3651⟩⟩,⟨⟨⟨(R u26 Z437 26),Z4034,(R u26 Z437 26),(R u26 Z437 26)⟩,(R Z1213 u72 72),(R u6 Z1920 6),Z2849⟩,⟨⟨(R u6 Z635 6),Z4121,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1422 u90 90),Z2161,Z3246⟩,⟨(R u50 (R u26 Z860 26) 50),Z1562,(R Z2377 u112 112),Z3477⟩,⟨(R Z1053 u69 69),Z1730,(R (R Z2721 u49 49) u61 61),Z3776⟩⟩,⟨⟨⟨Z501,Z4066,Z501,Z501⟩,(R (R u26 Z1293 26) u58 58),(R u7 Z1967 7),Z2896⟩,⟨⟨(R u70 Z677 70),(R (R Z4141 u48 48) u112 112),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1478 u125 125),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3305⟩,⟨Z926,Z1582,Z2424,Z3546⟩,⟨(R u70 Z1095 70),Z1780,(R u50 Z2759 50),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3868,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1144 71),Z1837,Z2806⟩,⟨⟨Z556,Z4088,Z556,Z556⟩,(R u26 Z1378 26),(R (R Z2033 u8 8) u48 48),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z730 71),Z4167,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1516,(R Z2299 u61 61),Z3341⟩,⟨Z987,Z1626,Z2594,Z3610⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4019,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1190,Z1881,Z2830⟩,⟨⟨Z610,(R (R Z4105 u48 48) u112 112),Z610,Z610⟩,Z1394,(R u57 Z2083 57),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u65 Z821 65),Z1541,Z2339,Z3390⟩,⟨(R Z1027 u5 5),(R u65 Z1679 65),Z2682,Z3689⟩⟩,⟨⟨⟨Z451,Z4038,Z451,Z451⟩,(R u57 (R u26 Z1223 26) 57),(R u70 Z1935 70),Z2855⟩,⟨⟨(R u6 Z648 6),Z4126,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1427 u90 90),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z1566,Z2382,Z3501⟩,⟨(R u6 Z1063 6),(R (R Z1745 u66 66) u114 114),Z2729,Z3784⟩⟩,⟨⟨⟨Z507,Z4071,Z507,Z507⟩,(R Z1344 u59 59),(R u7 Z1976 7),Z2902⟩,⟨⟨(R u7 Z694 7),(R (R Z4145 u48 48) u112 112),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u26 Z1482 26),(R u44 Z2226 44),(R Z3314 u112 112)⟩,⟨Z933,Z1586,(R Z2430 u112 112),Z3563⟩,⟨(R u70 Z1102 70),(R Z1794 u67 67),(R u50 Z2766 50),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1118 7),Z1800,Z2782⟩,⟨⟨(R Z521 u67 67),Z4076,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1354,(R u71 Z1993 71),Z2909⟩,⟨⟨(R u7 Z703 7),Z4156,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1490,(R u44 Z2237 44),Z3319⟩,⟨(R Z947 u67 67),(R Z1612 u64 64),(R u121 (R u113 Z2528 113) 121),Z3572⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3877,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1153 71),Z1848,Z2812⟩,⟨⟨(R Z575 u108 108),Z4093,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1383,(R (R Z2059 u72 72) u112 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z771,(R Z1529 u90 90),Z2317,Z3372⟩,⟨Z998,Z1637,(R u113 Z2623 113),Z3619⟩⟩,⟨⟨⟨(R u65 Z399 65),(R (R Z4024 u48 48) u112 112),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1198,Z1895,Z2838⟩,⟨⟨Z619,Z4112,Z619,Z619⟩,Z1409,Z2124,Z3231⟩,⟨(R u113 (R u65 Z837 65) 113),Z1549,Z2361,Z3425⟩,⟨Z1035,(R u50 Z1701 50),Z2693,Z3735⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z4044,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R u26 Z1270 26),(R u70 Z1946 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4131,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1453 u61 61),(R u44 Z2175 44),Z3292⟩,⟨Z907,Z1572,Z2399,Z3512⟩,⟨(R u6 Z1074 6),Z1760,(R u113 Z2745 113),Z3801⟩⟩⟩,⟨⟨⟨⟨Z141,Z3858,Z141,Z141⟩,(R u7 Z1126 7),(R u44 Z1810 44),Z2793⟩,⟨⟨Z527,Z4080,Z527,Z527⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2000 71),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z717 71),Z4160,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1497,Z2276,Z3325⟩,⟨Z952,Z1617,(R (R u113 Z2537 113) u114 114),Z3579⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3882,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1163,Z1852,Z2817⟩,⟨⟨(R Z579 u108 108),Z4098,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u26 Z1387 26),(R u57 Z2070 57),(R (R Z3183 u58 58) u61 61)⟩,⟨(R (R Z790 u72 72) u112 112),Z1534,(R (R Z2327 u105 105) u125 125),Z3378⟩,⟨Z1002,(R u1 Z1644 1),(R u113 Z2636 113),Z3641⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4030,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1207,(R u6 Z1909 6),Z2843⟩,⟨⟨(R Z628 u69 69),Z4117,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1419,(R u44 Z2132 44),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u50 (R u26 Z854 26) 50),Z1555,Z2372,Z3446⟩,⟨Z1045,(R Z1715 u2 2),(R Z2697 u114 114),Z3756⟩⟩,⟨⟨⟨Z490,Z4063,Z490,Z490⟩,(R u26 Z1286 26),(R u70 Z1951 70),Z2886⟩,⟨⟨(R u70 Z673 70),Z4136,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1468,Z2214,Z3299⟩,⟨(R Z919 u3 3),Z1578,Z2420,Z3521⟩,⟨(R u70 Z1089 70),Z1775,Z2755,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3862,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1132,Z1831,(R Z2802 u114 114)⟩,⟨⟨(R u44 Z543 44),Z4085,(R u44 Z543 44),(R u44 Z543 44)⟩,Z1375,Z2005,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),Z4164,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1509,Z2287,Z3333⟩,⟨Z979,Z1622,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3596⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4015,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1184 u8 8),(R Z1874 u5 5),Z2821⟩,⟨⟨Z599,Z4102,Z599,Z599⟩,(R u26 Z1391 26),(R u57 Z2078 57),Z3200⟩,⟨(R u1 Z804 1),Z1538,Z2335,Z3385⟩,⟨Z1019,(R u65 Z1670 65),Z2679,Z3661⟩⟩,⟨⟨⟨(R u26 Z440 26),Z4035,(R u26 Z440 26),(R u26 Z440 26)⟩,(R Z1214 u72 72),(R u6 Z1923 6),Z2850⟩,⟨⟨(R u6 Z638 6),Z4122,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1423 u90 90),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3247⟩,⟨(R u50 (R u26 Z863 26) 50),Z1563,(R Z2378 u112 112),Z3483⟩,⟨(R Z1056 u69 69),(R (R Z1742 u66 66) u114 114),(R (R Z2722 u49 49) u61 61),Z3778⟩⟩,⟨⟨⟨Z503,Z4067,Z503,Z503⟩,(R (R u26 Z1294 26) u58 58),(R u7 Z1968 7),Z2897⟩,⟨⟨(R u70 Z679 70),(R (R Z4142 u48 48) u112 112),(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2221 u108 108) u123 123),Z3308⟩,⟨Z928,Z1583,Z2425,Z3547⟩,⟨(R u70 Z1097 70),Z1783,(R u50 Z2760 50),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3873,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1146 71),Z1838,Z2807⟩,⟨⟨Z561,Z4089,Z561,Z561⟩,(R u26 Z1379 26),Z2038,(R (R Z3103 u108 108) u123 123)⟩,⟨(R u71 Z732 71),Z1517,(R Z2302 u61 61),Z3351⟩,⟨Z991,Z1629,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3613⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4020,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1191,Z1883,Z2834⟩,⟨⟨Z612,Z4107,Z612,Z612⟩,Z1395,Z2086,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u65 Z824 65),Z1543,Z2346,Z3403⟩,⟨(R Z1028 u5 5),(R u113 (R u65 Z1682 65) 113),Z2683,Z3696⟩⟩,⟨⟨⟨Z454,Z4039,Z454,Z454⟩,(R u57 (R u26 Z1225 26) 57),(R u70 Z1938 70),Z2856⟩,⟨⟨(R u6 Z650 6),Z4127,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,(R (R Z2168 u105 105) u122 122),(R (R Z3260 u123 123) u125 125)⟩,⟨Z898,Z1567,Z2394,Z3505⟩,⟨(R u6 Z1067 6),Z1746,(R u113 Z2732 113),Z3786⟩⟩,⟨⟨⟨Z510,Z4072,Z510,Z510⟩,(R Z1345 u59 59),(R u7 Z1977 7),Z2903⟩,⟨⟨(R u7 Z695 7),(R (R Z4146 u48 48) u112 112),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1485,(R u44 Z2227 44),(R Z3315 u112 112)⟩,⟨Z935,Z1587,(R Z2431 u112 112),Z3564⟩,⟨(R u70 Z1103 70),(R Z1795 u67 67),(R u50 Z2770 50),Z3829⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
