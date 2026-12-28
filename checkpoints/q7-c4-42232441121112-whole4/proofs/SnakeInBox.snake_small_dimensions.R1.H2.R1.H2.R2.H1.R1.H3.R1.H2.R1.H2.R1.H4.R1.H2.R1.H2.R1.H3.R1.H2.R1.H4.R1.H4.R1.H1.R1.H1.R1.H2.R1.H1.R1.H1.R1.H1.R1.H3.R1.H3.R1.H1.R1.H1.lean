import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2438119 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (lf 12685025453) (lf 6912794691) (lf 1071985919098699946)) (node (node (lf 3691241495) (lf 126455112319016) (lf 3691241495) (lf 3691241495)) (lf 11363464596172608782372) (lf 14832738501) (lf 9372022478413690945710)) (node (node (lf 4228112411) (lf 139653681234026) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 188022797254678) (lf 1720444884026638398)) (node (lf 127004935774371) (lf 12819292319) (lf 6913024035) (lf 3457321))) (node (node (node (lf 147339658756124) (lf 3441009) (lf 147339658756124) (lf 147339658756124)) (lf 11879702695) (lf 119310502125765) (lf 132507057873101)) (node (node (lf 88520954929301) (lf 139650057355316) (lf 88520954929301) (lf 88520954929301)) (lf 34638307680279) (lf 14027448519) (lf 9445818464107210014896)) (node (lf 158331889238040) (lf 102816351084699) (lf 12765570287955625001034) (lf 17249050873)) (node (lf 10920724719606218145828) (lf 17248542905) (lf 1612349146651181094) (lf 3424567))) (node (node (node (lf 5570256915) (lf 3219847) (lf 5570256915) (lf 5570256915)) (lf 97318524526761) (lf 8560262142083443753096) (lf 62129856897071)) (node (node (lf 102815008792731) (lf 136351925076026) (lf 102815008792731) (lf 102815008792731)) (lf 1515577) (lf 132505178595529) (lf 25233924152)) (node (lf 15235080355) (lf 12685107381) (lf 1567320846287716428) (lf 3383707)) (node (lf 8560118005452542083208) (lf 1153024871049330848) (lf 132506789404873) (lf 3178821))) (node (node (node (lf 1243008891927830546) (lf 102264782405656) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 3959873587) (lf 1053962173398221003) (lf 132507192058063)) (node (node (lf 4093878293) (lf 138553095848026) (lf 4093878293) (lf 4093878293)) (lf 12416639145) (lf 14698569875) (lf 208915598639164)) (node (lf 99517413531813) (lf 9298010295745849426076) (lf 69825364451359) (lf 3227927)) (node (lf 1053937981860438178) (lf 8338874188302428700867) (lf 13355938164705535475754) (lf 3408215)))) (node (node (node (node (lf 1597603) (lf 3424615) (lf 1597603) (lf 1597603)) (lf 15906349229) (lf 127007083520195) (lf 62129722712141)) (node (node (lf 100615985504407) (lf 138549740404776) (lf 100615985504407) (lf 100615985504407)) (lf 11363464596172608667668) (lf 1695823) (lf 1657386792527724592)) (node (node (lf 6375858207) (lf 138555109113976) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051498) (lf 16711885001) (lf 140203773386943)) (node (lf 100617059360931) (lf 105015911309487) (lf 15504007331) (lf 3309867))) (node (node (node (lf 13691617436) (lf 3391859) (lf 13691617436) (lf 13691617436)) (lf 12819226795) (lf 114912455614601) (lf 139104396091597)) (node (node (lf 119309428007063) (lf 1490998) (lf 119309428007063) (lf 119309428007063)) (lf 11437233557518980268054) (lf 14966972619) (lf 9445818463007429755056)) (node (lf 88521290514584) (lf 846779546229620890) (lf 122610379350227) (lf 3162371)) (node (lf 97318121824421) (lf 12685090993) (lf 128108608643239) (lf 3309881))) (node (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 113813212455107) (lf 61030076833839)) (node (node (lf 120409073885339) (lf 1638472) (lf 120409073885339) (lf 120409073885339)) (lf 31339772715033) (lf 131955422773448) (lf 141303956185273)) (node (lf 1351717) (lf 103916399665325) (lf 16980353243) (lf 3195149)) (node (lf 10994520702001000833058) (lf 5570601027) (lf 128108608430249) (lf 3227975))) (node (node (node (lf 10537312403) (lf 126454038577176) (lf 10537312403) (lf 10537312403)) (lf 12550840499) (lf 7315497035) (lf 140203773485287)) (node (node (lf 10805813403) (lf 1966192) (lf 10805813403) (lf 10805813403)) (lf 136901614297257) (lf 14564237461) (lf 139104127525053)) (node (lf 98967590600869) (lf 69823216705591) (lf 140202699612319) (lf 3490073)) (node (lf 3020251173) (lf 1459208065542299714) (lf 131407546245291) (lf 3539287)))) (node (node (node (node (lf 145140366901257) (lf 3359083) (lf 145140366901257) (lf 145140366901257)) (lf 7449485359) (lf 126457260597442) (lf 8389533805)) (node (node (lf 100066162573463) (lf 109963242962996) (lf 100066162573463) (lf 100066162573463)) (lf 103916265447589) (lf 7449747535) (lf 141303419363561)) (node (lf 14966595743) (lf 105016045559987) (lf 136354006106264) (lf 1153061708313116862)) (node (lf 819750800968704162) (lf 140200551866527) (lf 7315677221) (lf 3326257))) (node (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 119310502109321) (lf 1080994218401956012)) (node (node (lf 7969714099905612644488) (lf 136351656640566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107859607) (lf 16040845519) (lf 203416228479026)) (node (lf 2886000675) (lf 33539064504349) (lf 122610245001371) (lf 3227907)) (node (lf 101716168335497) (lf 17248526497) (lf 131407143297191) (lf 3522875))) (node (node (node (lf 12013756563) (lf 3383707) (lf 12013756563) (lf 12013756563)) (lf 16174686381) (lf 129206375243971) (lf 69826438291503)) (node (node (lf 120409073868947) (lf 136352864600136) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119913) (lf 680003) (lf 140754200363192)) (node (lf 29140078370853) (lf 139100906021021) (lf 16980353229) (lf 3326221)) (node (lf 102815948431523) (lf 97322144410151951708749891) (lf 136904835670185) (lf 3457353))) (node (node (node (lf 12147957909) (lf 138548666662936) (lf 12147957909) (lf 12147957909)) (lf 12282388643) (lf 7315628109) (lf 140203773485231)) (node (node (lf 10805813397) (lf 128658296356966) (lf 10805813397) (lf 10805813397)) (lf 16711622837) (lf 120960776290452) (lf 1153060608667254972)) (node (lf 56628003282983) (lf 69823216672799) (lf 139652943691934) (lf 3391773)) (node (lf 4094009381) (lf 13758963909) (lf 131407411962059) (lf 3490139)))) (node (node (node (node (lf 13423018121) (lf 3309935) (lf 13423018121) (lf 13423018121)) (lf 4228243495) (lf 44535120437257) (lf 68727060930605)) (node (node (lf 31337759301653) (lf 128654940913716) (lf 31337759301653) (lf 31337759301653)) (lf 828761849185206420) (lf 6375989319) (lf 132507057660081)) (node (lf 12819095703) (lf 103916399583387) (lf 52233044189211) (lf 17249067261)) (node (lf 1384489) (lf 12819341497) (lf 1603340847549022244) (lf 3473717))) (node (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (lf 62125695672361) (lf 7969930299079227113608) (lf 62129856929895)) (node (node (lf 7969822190145161560200) (lf 1523770) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552530070) (lf 1513254010252525640) (lf 15168323762)) (node (lf 12013838499) (lf 68723570810925) (lf 999919527894007962) (lf 3416479)) (node (lf 128105521225897) (lf 1153025970829459632) (lf 1044962122311188646) (lf 3309887))) (node (node (node (lf 15944596496403) (lf 3506559) (lf 15944596496403) (lf 15944596496403)) (lf 3691421747) (lf 129207314800843) (lf 140203907735787)) (node (node (lf 1946378261) (lf 126458467762266) (lf 1946378261) (lf 1946378261)) (lf 12416639157) (lf 1794259) (lf 1153058409375531192)) (node (lf 10773132750418941878306) (lf 16980091053) (lf 6376087631) (lf 3260687)) (node (lf 129204361715875) (lf 15235326147) (lf 1117020816129196200) (lf 3178833))) (node (node (node (lf 1677910035) (lf 102265856147496) (lf 1677910035) (lf 1677910035)) (lf 6863008549520194945170) (lf 15906480331) (lf 9372026984762366017710)) (node (node (lf 14832345237) (lf 139653412798566) (lf 14832345237) (lf 14832345237)) (lf 12416524441) (lf 6376022087) (lf 210015244632158)) (node (lf 10846928735012546469922) (lf 12819325103) (lf 811075) (lf 3211559)) (node (lf 11611234469) (lf 56629748359235) (lf 1071986469458690250) (lf 3514795))))) (node (node (node (node (node (lf 141841429446674) (lf 3539301) (lf 141841429446674) (lf 141841429446674)) (lf 15906250925) (lf 6912860231) (lf 1941613)) (node (node (lf 10256632915856673923090) (lf 128654135607336) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 11363464596172608782356) (lf 15906480325) (lf 1974385)) (node (node (lf 6375596059) (lf 136355548954736) (lf 6375596059) (lf 6375596059)) (lf 34638710399027) (lf 188021991850006) (lf 141304358887647)) (node (lf 100617059377319) (lf 17114325175) (lf 7181459523) (lf 3522857))) (node (node (node (lf 1417373) (lf 3457393) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 128106595147973) (lf 132507057873069)) (node (node (lf 84122774184073) (lf 102266795671606) (lf 84122774184073) (lf 84122774184073)) (lf 34638307581975) (lf 14966989007) (lf 8892402629997261095088)) (node (lf 10805829789) (lf 855787295844221098) (lf 12765570287955625000986) (lf 17249050865)) (node (lf 10920724715757726105608) (lf 12819243169) (lf 1612345298024710182) (lf 3473719))) (node (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (lf 11879702701) (lf 1663051) (lf 69826572574799)) (node (node (lf 120407194837147) (lf 138550948364346) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813353) (lf 132505178579145) (lf 25233924152)) (node (lf 12013887651) (lf 12685107373) (lf 1567303803656044572) (lf 3178761)) (node (lf 8560118009301034123400) (lf 1597507) (lf 132506789404841) (lf 3195205))) (node (node (node (lf 99516071190675) (lf 109961363914776) (lf 99516071190675) (lf 99516071190675)) (lf 3691405347) (lf 1679437) (lf 132507192058031)) (node (node (lf 6241361941) (lf 139652607492186) (lf 6241361941) (lf 6241361941)) (lf 12416639129) (lf 14832787605) (lf 1711436585126035516)) (node (lf 94569275629730) (lf 1564735) (lf 8523604047) (lf 3277079)) (node (lf 1053944578930204834) (lf 1613893) (lf 13355929156955920744490) (lf 3424599)))) (node (node (node (node (lf 13020446866) (lf 3457383) (lf 13020446866) (lf 13020446866)) (lf 8707709976289488486564) (lf 127007486189767) (lf 8389501035)) (node (node (lf 100615985488019) (lf 139649252048936) (lf 100615985488019) (lf 100615985488019)) (lf 101716973740181) (lf 5436465227) (lf 132507192107241)) (node (node (lf 10805829787) (lf 139654620758136) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051482) (lf 14564270233) (lf 140754603065566)) (node (lf 127005338427555) (lf 105015911309471) (lf 15772442819) (lf 3178801))) (node (node (node (lf 385055) (lf 3424627) (lf 385055) (lf 385055)) (lf 16040452267) (lf 128107668906183) (lf 139104396091565)) (node (node (lf 119307817394325) (lf 126456051843126) (lf 119307817394325) (lf 119307817394325)) (lf 11437260579666835849238) (lf 16040714443) (lf 811091)) (node (lf 1335331) (lf 855786745484361882) (lf 122610379350219) (lf 3187075)) (node (lf 101716168335525) (lf 12685090977) (lf 131407277777063) (lf 3359035))) (node (node (node (lf 10403111059) (lf 3473789) (lf 10403111059) (lf 10403111059)) (lf 16174686383) (lf 120410416455883) (lf 69826438324303)) (node (node (lf 102815008776339) (lf 126457259802696) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136297) (lf 131955422757064) (lf 141303956054201)) (node (lf 29139809902627) (lf 103916399665309) (lf 14832853149) (lf 3244301)) (node (lf 10994736874783114616866) (lf 6644342851) (lf 136905372803273) (lf 3375433))) (node (node (node (lf 12147925139) (lf 128653061865496) (lf 12147925139) (lf 12147925139)) (lf 12148170915) (lf 5436448837) (lf 131407411994831)) (node (node (lf 10537361557) (lf 2031736) (lf 10537361557) (lf 10537361557)) (lf 136901614297241) (lf 14832672917) (lf 140754468831452)) (node (lf 1368103) (lf 69823216705583) (lf 139652943790286) (lf 3522841)) (node (lf 7315234859) (lf 112713432342723) (lf 130307900334283) (lf 3359067)))) (node (node (node (node (lf 145140367032329) (lf 3391851) (lf 145140367032329) (lf 145140367032329)) (lf 3154468903) (lf 126457663258823) (lf 7584194637)) (node (node (lf 100066162565266) (lf 119858847760436) (lf 100066162565266) (lf 100066162565266)) (lf 103915996881045) (lf 5302214727) (lf 132507192074417)) (node (lf 10671579287) (lf 105016045559963) (lf 1794139) (lf 1153061708313116862)) (node (lf 1035923583082487970) (lf 140200551833775) (lf 195720318304324) (lf 3375413))) (node (node (node (lf 1695919) (lf 3375481) (lf 1695919) (lf 1695919)) (lf 8781505959783715651750) (lf 128106595131529) (lf 1135037413930401964)) (node (node (lf 7969822190145161576596) (lf 138550679928886) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642841255) (lf 8781650092566125297862) (lf 1859795)) (node (lf 6644097059) (lf 68723570860085) (lf 999920078253867210) (lf 3260675)) (node (lf 128105521160359) (lf 17248493729) (lf 1071984270166999238) (lf 3178813))) (node (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (lf 16174686377) (lf 129207314784459) (lf 110620845065368920025317422)) (node (node (lf 837756402579759250) (lf 138551887888456) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 679955) (lf 140754200232120)) (node (lf 3020234789) (lf 12685058221) (lf 16980353181) (lf 3162383)) (node (lf 129204227498147) (lf 13356277955) (lf 1117024664621465800) (lf 3162443))) (node (node (node (lf 12147990677) (lf 139648178307096) (lf 12147990677) (lf 12147990677)) (lf 12282388627) (lf 14027432139) (lf 140203773452495)) (node (node (lf 12684894365) (lf 131956831289446) (lf 12684894365) (lf 12684894365)) (lf 101716973658265) (lf 118761350267028) (lf 139104060407996)) (node (lf 56628540153895) (lf 11732412989545260630046) (lf 1859683) (lf 3277089)) (node (lf 7315234853) (lf 112163609419970) (lf 131407411962027) (lf 3195229)))) (node (node (node (node (lf 13423149193) (lf 3342703) (lf 13423149193) (lf 13423149193)) (lf 7449468967) (lf 1477224663142154308) (lf 8389501005)) (node (node (lf 10330428900450345598996) (lf 131953475846196) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 846776247694688404) (lf 7449731143) (lf 141303419314385)) (node (lf 14966579351) (lf 105015911276715) (lf 51133398278219) (lf 141304358969585)) (node (lf 26940786663461) (lf 12819341489) (lf 195720318058532) (lf 3522869))) (node (node (node (lf 5570207763) (lf 3473785) (lf 5570207763) (lf 5570207763)) (lf 1369121227842879528) (lf 8560226109437932765320) (lf 69826572574827)) (node (node (lf 1269787) (lf 126456320278586) (lf 1269787) (lf 1269787)) (lf 828762948696850582) (lf 1513271052884099148) (lf 2039929)) (node (lf 15235063971) (lf 68723570810909) (lf 1810525) (lf 3449251)) (node (lf 6789194545579406164104) (lf 1153025970829459616) (lf 1071984270166769830) (lf 3350935))) (node (node (node (lf 29138736029715) (lf 92369177608216) (lf 29138736029715) (lf 29138736029715)) (lf 3959857203) (lf 129207314768067) (lf 132507192090831)) (node (node (lf 4093878299) (lf 128657491050586) (lf 4093878299) (lf 4093878299)) (lf 101717107974313) (lf 1728707) (lf 2072701)) (node (lf 95119098552483) (lf 16980091037) (lf 8523604059) (lf 3293455)) (node (lf 129205167055019) (lf 13624729795) (lf 1117024664621220008) (lf 3211601))) (node (node (node (lf 2080579607) (lf 109962437656616) (lf 2080579607) (lf 2080579607)) (lf 1482805) (lf 14027432133) (lf 8855513644349823500462)) (node (node (lf 14832607389) (lf 131957099724906) (lf 14832607389) (lf 14832607389)) (lf 16711622825) (lf 6376022039) (lf 210015244632126)) (node (lf 10847144907794660253730) (lf 12819325087) (lf 811043) (lf 3227943)) (node (lf 12684992683) (lf 5302198343) (lf 1071986469458690218) (lf 3375461))))) (node (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 12027736546106405347394) (lf 7584194667)) (node (node (lf 87421443301523) (lf 131952670539816) (lf 87421443301523) (lf 87421443301523)) (lf 11363446580124630417428) (lf 15906611405) (lf 1657386792662171728)) (node (node (lf 4228112407) (lf 138554572243056) (lf 4228112407) (lf 4228112407)) (lf 34638710399019) (lf 188022797156374) (lf 141304358887615)) (node (lf 127005338443943) (lf 17114325167) (lf 15772475619) (lf 3195179))) (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 110514274869385) (lf 139104127639757)) (node (node (lf 101715094462613) (lf 109963377180726) (lf 101715094462613) (lf 101715094462613)) (lf 11437260579666835947558) (lf 16040730831) (lf 9445818464107209818288)) (node (lf 10805829785) (lf 855787295844221082) (lf 12765570287955624935450) (lf 17249018097)) (node (lf 10920724719606218145800) (lf 17248542897) (lf 1612349146650951718) (lf 3506487))) (node (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (lf 132503030849709) (lf 12175256455500821782594) (lf 69826572574767)) (node (node (lf 102814874558611) (lf 139650460008506) (lf 102814874558611) (lf 102814874558611)) (lf 31339772813337) (lf 114912791199944) (lf 25233924152)) (node (lf 15235113123) (lf 12685107357) (lf 1567320846287601692) (lf 3227913)) (node (lf 8560118009301034107016) (lf 4765294659) (lf 136904835915977) (lf 3227973))) (node (node (node (lf 10268876947) (lf 119856968712216) (lf 10268876947) (lf 10268876947)) (lf 3959840787) (lf 5167996997) (lf 140203907735759)) (node (node (lf 6241624093) (lf 1884262) (lf 6241624093) (lf 6241624093)) (lf 16711622839) (lf 14832836805) (lf 141304224653533)) (node (lf 98967322140834) (lf 34638576148527) (lf 8523603999) (lf 3408153)) (node (lf 1053944579064422562) (lf 4899512387) (lf 13355938164155175485482) (lf 3473751)))) (node (node (node (node (lf 40134926082057) (lf 3506535) (lf 40134926082057) (lf 40134926082057)) (lf 3288719399) (lf 127007486173379) (lf 7315742797)) (node (node (lf 86871620378770) (lf 100067638165556) (lf 86871620378770) (lf 86871620378770)) (lf 103915996995733) (lf 5436465223) (lf 141303419363565)) (node (node (lf 10805829783) (lf 139654889193596) (lf 10805829783) (lf 10805829783)) (lf 11584825526706189451290) (lf 16711884953) (lf 140754603065534)) (node (lf 127005875298467) (lf 140200551866551) (lf 15772442787) (lf 3211569))) (node (node (node (lf 148439304618014) (lf 3473779) (lf 148439304618014) (lf 148439304618014)) (lf 12819226791) (lf 128107132035269) (lf 1135039063399416012)) (node (node (lf 101715094446217) (lf 128655075131446) (lf 101715094446217) (lf 101715094446217)) (lf 11437260579116744491030) (lf 14966972615) (lf 811059)) (node (lf 2617548835) (lf 1548349) (lf 122610379350171) (lf 3195139)) (node (lf 92919941079177) (lf 17248526521) (lf 128108608413863) (lf 3391803))) (node (node (node (lf 12013723795) (lf 3539325) (lf 12013723795) (lf 12013723795)) (lf 11879686313) (lf 129206509478091) (lf 69826438324271)) (node (node (lf 120407194820755) (lf 128656283091016) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136281) (lf 1728595) (lf 136904835801273)) (node (lf 2751766563) (lf 139100906021045) (lf 139103053766861) (lf 3260685)) (node (lf 102816082665643) (lf 5033746499) (lf 136905372803241) (lf 3408201))) (node (node (node (lf 99516339658901) (lf 131951596797976) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 6241787981) (lf 131407411994799)) (node (node (lf 12684861595) (lf 2064508) (lf 12684861595) (lf 12684861595)) (lf 12416622761) (lf 120960776290500) (lf 140754468831420)) (node (lf 30239321546787) (lf 69823216705567) (lf 122610177917086) (lf 3195163)) (node (lf 4094042157) (lf 13490495683) (lf 130307900334251) (lf 3391835)))) (node (node (node (node (lf 110512261243017) (lf 3441003) (lf 110512261243017) (lf 110512261243017)) (lf 4228243499) (lf 126457663250626) (lf 7584194605)) (node (node (lf 1253401) (lf 1474612) (lf 1253401) (lf 1253401)) (lf 846777897163571364) (lf 6375989323) (lf 141303419347177)) (node (lf 12819095707) (lf 103916399648939) (lf 52233044189267) (lf 140203706269886)) (node (lf 1035927981531660455) (lf 140200551833759) (lf 195720318304292) (lf 3391797))) (node (node (node (lf 13825851550) (lf 3408249) (lf 13825851550) (lf 13825851550)) (lf 1450033) (lf 128107668906121) (lf 1135039063399170220)) (node (node (lf 7969822186296669536392) (lf 139650191573046) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015642742935) (lf 1712209) (lf 1859763)) (node (lf 11208532131) (lf 68723570860077) (lf 999920078253867162) (lf 3293443)) (node (lf 128104984289445) (lf 17248428193) (lf 1071984270166999206) (lf 3277117))) (node (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1080961229026328744) (lf 120410416439491) (lf 110621361574202983892762670)) (node (node (lf 981871590655615122) (lf 139651399532616) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 6107586627) (lf 136904768684216)) (node (lf 3557105701) (lf 12685058205) (lf 1135028616763637916) (lf 3211535)) (node (lf 129205167038635) (lf 13624713411) (lf 1117024664621465768) (lf 3195211))) (node (node (node (lf 810733705035423890) (lf 98967321215016) (lf 810733705035423890) (lf 810733705035423890)) (lf 12550824099) (lf 13758980293) (lf 140203773452463)) (node (node (lf 14832378013) (lf 136354877866086) (lf 14832378013) (lf 14832378013)) (lf 136901614280873) (lf 120960373522580) (lf 2089087)) (node (lf 56628540137507) (lf 11732696719070832476190) (lf 843875) (lf 3178789)) (node (lf 7315365933) (lf 1630279) (lf 131407411765419) (lf 3277149)))) (node (node (node (node (lf 368669) (lf 3375473) (lf 368669) (lf 368669)) (lf 7449600047) (lf 1477220814650114056) (lf 8389500973)) (node (node (lf 10330428896601853558792) (lf 136351522422836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 846777897163456660) (lf 7449862223) (lf 141303419314353)) (node (lf 14966841503) (lf 105015911276699) (lf 51133398278171) (lf 17249067257)) (node (lf 31339370061861) (lf 17248542909) (lf 1892455) (lf 3359031))) (node (node (node (lf 1812127763) (lf 3506553) (lf 1812127763) (lf 1812127763)) (lf 1369155862660497452) (lf 8560262138234951729288) (lf 69826572574823)) (node (node (lf 50031738707987) (lf 128655343566906) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552431766) (lf 114912858317001) (lf 3080313)) (node (lf 11476983971) (lf 11658617006051033448476) (lf 68725718605901) (lf 3482023)) (node (lf 8560118009301034123428) (lf 1153025970829394080) (lf 1071983720075411622) (lf 3547567))) (node (node (node (lf 29139004465171) (lf 98966247473176) (lf 29139004465171) (lf 29139004465171)) (lf 3557187619) (lf 981897982156300482) (lf 132507192090799)) (node (node (lf 6241361947) (lf 131956025983066) (lf 6241361947) (lf 6241361947)) (lf 101717107974297) (lf 1728659) (lf 208915598770268)) (node (lf 99517145063587) (lf 139100905971885) (lf 6376087583) (lf 3326223)) (node (lf 129205167022243) (lf 15235342531) (lf 1925227) (lf 3342673))) (node (node (node (lf 3691192343) (lf 119858042454056) (lf 3691192343) (lf 3691192343)) (lf 33538661834789) (lf 14832771277) (lf 9372026984762365821102)) (node (node (lf 8117414157133615939732) (lf 136355146301546) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622809) (lf 5570617367) (lf 210015244501054)) (node (lf 96218610196643) (lf 17114325179) (lf 7181492323) (lf 3408169)) (node (lf 15906218155) (lf 56630151028807) (lf 1071986469458493610) (lf 3391845))))) (node (node (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 113812943986883) (lf 68727060930667)) (node (node (lf 100615582834835) (lf 136350717116456) (lf 100615582834835) (lf 100615582834835)) (lf 11363464594523139899412) (lf 8707854109071898132676) (lf 1657386792662171696)) (node (node (lf 6375596055) (lf 139654083887216) (lf 6375596055) (lf 6375596055)) (lf 34638576115755) (lf 1540282755110715414) (lf 141304358756543)) (node (lf 127005875314855) (lf 17114325151) (lf 15504007363) (lf 3244331))) (node (node (node (lf 1679533) (lf 3359091) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 119311039013063) (lf 139104127639725)) (node (node (lf 119307280507029) (lf 119858981978166) (lf 119307280507029) (lf 119307280507029)) (lf 11437260579666835947542) (lf 13893198023) (lf 9445818464106941382832)) (node (lf 10805813401) (lf 855787295844155546) (lf 12765570287405265141786) (lf 1157564759124410608)) (node (lf 10920724719606218129416) (lf 17248542881) (lf 131407277777123) (lf 3522871))) (node (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (lf 11879702697) (lf 12175328513094859710530) (lf 69826438324327)) (node (node (lf 120407060603027) (lf 119860189937736) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136309) (lf 131955422773452) (lf 141303956185305)) (node (lf 8338730055520019054755) (lf 16980091067) (lf 14832853197) (lf 3178765)) (node (lf 1400875) (lf 5033730115) (lf 136904835915945) (lf 3342661))) (node (node (node (lf 99516339626131) (lf 1245208) (lf 99516339626131) (lf 99516339626131)) (lf 12282405043) (lf 6241755211) (lf 140203907735727)) (node (node (lf 85837127663781805736280084) (lf 1917034) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107875993) (lf 14832836757) (lf 141304224522429)) (node (lf 98967590576290) (lf 34638576148511) (lf 140202699612367) (lf 3424537)) (node (lf 1417261) (lf 5167980613) (lf 131407546245323) (lf 3490135)))) (node (node (node (node (lf 145138219417609) (lf 3539303) (lf 145138219417609) (lf 145138219417609)) (lf 4228259887) (lf 113263121064130) (lf 7315742765)) (node (node (lf 100065759912082) (lf 102266661453876) (lf 100065759912082) (lf 100065759912082)) (lf 99517816152213) (lf 6376005711) (lf 132507192107185)) (node (lf 12819112095) (lf 11584834533905444192282) (lf 136903761928345) (lf 140754602934462)) (node (lf 127005875364007) (lf 140200551866543) (lf 1053968771877191842) (lf 3309873))) (node (node (node (lf 1433759) (lf 3506547) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 128107668906181) (lf 1135039063399415980)) (node (node (lf 119309428007061) (lf 131953610063926) (lf 119309428007061) (lf 119309428007061)) (lf 105015777091735) (lf 16040714439) (lf 679987)) (node (lf 2885984291) (lf 33539064504365) (lf 121510733373595) (lf 3219847)) (node (lf 128104447402149) (lf 17248526513) (lf 131407143526567) (lf 3440955))) (node (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (lf 132503030833321) (lf 120410282221763) (lf 69826438291535)) (node (node (lf 120409073901723) (lf 131954818023496) (lf 120409073901723) (lf 120409073901723)) (lf 31339638497305) (lf 745555) (lf 140754200363224)) (node (lf 3557072931) (lf 139100906021037) (lf 139103053766813) (lf 3293453)) (node (lf 129204361732267) (lf 6644359235) (lf 132506789159081) (lf 3424585))) (node (node (node (lf 10537345173) (lf 136349643374616) (lf 10537345173) (lf 10537345173)) (lf 12550856883) (lf 6241755205) (lf 140203773485263)) (node (node (lf 14832345243) (lf 2080894) (lf 14832345243) (lf 14832345243)) (lf 12416622745) (lf 990910679371776148) (lf 140754468700348)) (node (lf 56627600613411) (lf 69823216672815) (lf 139652943790238) (lf 3277083)) (node (lf 7315267629) (lf 13758931139) (lf 130307900137643) (lf 3440987)))) (node (node (node (node (lf 11275534473) (lf 3285391) (lf 11275534473) (lf 11275534473)) (lf 7449468971) (lf 1646665) (lf 68727060930637)) (node (node (lf 13745439023113) (lf 126455917625396) (lf 13745439023113) (lf 13745439023113)) (lf 846777897163571348) (lf 7449731147) (lf 132507057856689)) (node (lf 14966579355) (lf 103916399648923) (lf 52233044189259) (lf 141304359002361)) (node (lf 1035927981531652258) (lf 9371806279240076607646) (lf 195719646969892) (lf 3424565))) (node (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 8560262142083443769540) (lf 1957999)) (node (node (lf 7969822190145161576584) (lf 109963645616186) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855785096552530086) (lf 62127843418185) (lf 1728691)) (node (lf 11476967587) (lf 68723570860061) (lf 990912328639266970) (lf 3350935)) (node (lf 128105521160357) (lf 855787295642878112) (lf 8781695141208057757862) (lf 3277119))) (node (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 129206509461699) (lf 132507192090855)) (node (node (lf 1286173) (lf 1785946) (lf 1286173) (lf 1286173)) (lf 11511025036863824265240) (lf 6107586579) (lf 1153058409375531192)) (node (lf 3557138469) (lf 16980091061) (lf 1826911) (lf 3244303)) (node (lf 102816082649251) (lf 14161584323) (lf 1080992019110232232) (lf 3342667))) (node (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 14832738507) (lf 9372026984762366017742)) (node (node (lf 12684861589) (lf 138553901154406) (lf 12684861589) (lf 12684861589)) (lf 136901614280857) (lf 120960776175764) (lf 69826438225983)) (node (lf 56628540203047) (lf 12819325111) (lf 876643) (lf 3227941)) (node (lf 11879686315) (lf 4899528771) (lf 129207851638955) (lf 3318163)))) (node (node (node (node (lf 630813) (lf 3408241) (lf 630813) (lf 630813)) (lf 11879702699) (lf 1477224663142154248) (lf 139104396091627)) (node (node (lf 10330428900450345582600) (lf 138550545711156) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1499191) (lf 14027448523) (lf 9445818464107210014928)) (node (lf 8191210140627843104918) (lf 105015911211163) (lf 52232909905995) (lf 17249067249)) (node (lf 26940786647049) (lf 12819308721) (lf 1612349146651181126) (lf 3408183))) (node (node (node (lf 5570224147) (lf 3187075) (lf 5570224147) (lf 5570224147)) (lf 1369155862660481064) (lf 8560262142083443769480) (lf 62129856897103)) (node (node (lf 10404368998033204142098) (lf 131953878499386) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855784546461073558) (lf 132505178595533) (lf 25233924152)) (node (lf 12013854883) (lf 11658900734477227884572) (lf 68725718605853) (lf 3547567)) (node (lf 8560081976655523119240) (lf 1153025970560958624) (lf 136905372803303) (lf 3359043))) (node (node (node (lf 29139004497941) (lf 100065759117336) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 1053955576194228418) (lf 140203907735783)) (node (node (lf 6241394717) (lf 136354072559706) (lf 6241394717) (lf 6241394717)) (lf 136901614297269) (lf 14698569923) (lf 208915598770236)) (node (lf 99517413499043) (lf 139100905971869) (lf 69825364451407) (lf 3277077)) (node (lf 837765199746654370) (lf 15235375299) (lf 13355938164705535475786) (lf 3359063))) (node (node (node (lf 3691175955) (lf 1376296) (lf 3691175955) (lf 3691175955)) (lf 33538930286629) (lf 15906513101) (lf 9372026984762097385646)) (node (node (lf 1302559) (lf 138554169589866) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 188022797254726) (lf 1720444884026638398)) (node (lf 100616656707747) (lf 12819292335) (lf 6913024067) (lf 3424553)) (node (lf 11879686309) (lf 6912811079) (lf 1062978719843958954) (lf 3424613))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16e2487c07109e5 0xb9c05b4911830e 0xf641ea85f89227 0x209c4288832922b) (w 0x212248bc6b10d7e 0x246e36e89198e76 0x1d5248ec7550059 0xc016872d1082)) (q (w 0x5de0ba8177123f 0x101c490c45507c1 0x248e1b486fa880f 0xc92488c6b51221) (w 0x14ca492c2690682 0xa2493c4590ace 0x167a494c6270c4a 0x24ae3a083ff100a))) (q (q (w 0x24b63e9883f0fb1 0x24be3a088330d79 0x20cc498c8510f39 0x1ca441f87469267) (w 0x17fa49ac0030042 0xa49bc58b08b6 0x18e42d047298e52 0x1d2639787489273)) (q (w 0x24f63aa893b8042 0x180410484790051 0xd44494493f8bf6 0x250e2a680289283) (w 0xa924a2c5850d71 0x1f4153494782e6 0x200639e88009293 0x14d24a5c83b0b26)))) (q (q (q (w 0x47429a494d81a2 0x15c142494f864a 0x254e412880a92a3 0xa942d089558f46) (w 0x20403f817692af 0x256e423883492b3 0x734193495d8ffa 0x1adc18b853492bf)) (q (w 0x258e23c86ea92c3 0x23924b2c4790a6d 0x5ac0a349678c72 0x25ae2bb85e492d3) (w 0xd24b6c71b0e15 0x2144408496f8462 0x177a4b9c84312e3 0x18024bac5770c16))) (q (q (w 0x18142f049778cae 0x77430049798aee 0x19d4257803492f7 0x25fe257896e92fb) (w 0x1cbc39685790005 0x258e23b89628e5f 0x17fa4c0c3530051 0x3ec2aa8477090a)) (q (w 0x26162ba85949307 0xa024c3c8511009 0x1bb24c4c25b0666 0x263638c898b86ae) (w 0x263e13382df0575 0x256e361895b0f29 0x133c2ac840309fd 0x1f2641887c89323))))) (q (q (q (q (w 0x264e17887250da1 0x26563f1883910a9 0x1cf44cbc83b0d89 0xb9436949998f02) (w 0x267638c86ea9337 0x1d044cfc8330d89 0x1eae3a087aa9343 0xb9436849a38612)) (q (w 0x1dea4d3c721134b 0x15d42cb477b9062 0x1b0c41a87390ffa 0x20dc41c88209353) (w 0x26b64ae86c29357 0x20cc4d7c851109d 0x26ce36286fb1363 0x20043cc49b58c7a))) (q (q (w 0x26de39086d28f33 0x26e613382db0575 0xa24ddc9b10d81 0x1cfc3cd49bd86b2) (w 0x1d0442786fa8f37 0x270612983c0937f 0x68a4e1c9a10f39 0xb6415c49999332)) (q (w 0x1ce440349c584ce 0x27261be8924938f 0x1b424e5c71d0da1 0x211c42249cd85e2) (w 0x1b844e8c835139f 0x154437549d38d8a 0x275e32f870c93ab 0x171c4ecc2fb0da1)))) (q (q (q (w 0x27761f784ec93b7 0x1e024efc4590a71 0xb7c15c473d8e7a 0x9bc15c478184ce) (w 0x278e12983be93c3 0x1be24f2c6430df1 0xc924f3c4ff0936 0xeb419249e9868e)) (q (w 0x27b6308898493d7 0x1db24f4c26f13d1 0xb405f87551082 0x1db613483248eab) (w 0x27be37e849d0df5 0x27c639d88370d7d 0x1b3a4f9c73b106d 0x1fe43b449f58b96))) (q (q (w 0xa24fbc83d0ed3 0x211c3fe49f98c56 0x26ee4dd86f893f7 0x1b4a4fec8470f29) (w 0x1ecc19f49ff85e2 0x280624886f88f67 0x167a501c2df0da5 0x16fc3674a0587ea)) (q (w 0x28261168034940f 0x26e23b2c9fd0ec9 0x24bc42749b9830e 0x2836339870a9417) (w 0x2782507c1870b69 0x18f42d049e186ee 0x15d42d14a118aea 0x28562ba859e9427)))))) (q (q (q (q (q (w 0x24643cb4a178c7a 0x286e1c189c49433 0x1fea4fcc62913f1 0x20e43bf4a1d935e) (w 0x287e32786f88eff 0x284a39fc73f0f05 0x1e0e4cf8741100a 0x1b724cfc0d10655)) (q (w 0x34429c4a218c22 0x289635a85fa9447 0x289e40288510f95 0x1d72514c3330615) (w 0xeda39bc02d0e6e 0xa523aec2ed04a6 0x2702515c2690682 0xbb44f149c185da))) (q (q (w 0x28062478a0093c7 0x167a516c6110dbd 0x28c62be8a2f87fe 0x1ede3ac88170f6d) (w 0x1fea519c02d06e6 0x21443ef4a35930e 0x28e641c87e2946f 0x1fea51dc99509fd)) (q (w 0x211c3be4a3d90a2 0x290632c896c947f 0x1b74521c9af1085 0x1d043ef84fe948b) (w 0x29260b582ba948f 0x1b4a525c2f70da1 0x5ac2de4a4d85ee 0x1f4641287d0949f)))) (q (q (q (w 0x1af2528ca0b0df9 0x295639c8a53906a 0x1af252bc24d0389 0x28fc3ca4a5992ba) (w 0x28fe20585b28f2b 0x1c3a52dc357052d 0x199c3894a5d8706 0x147c3584713870a)) (q (w 0x1d0440888270bbe 0x250a28fc6e31086 0x4641de454f8a9e 0xd642a74811821a) (w 0x1bba4a1c6eb0dda 0x18a42a7802906b6 0xada315c9430c56 0x62c2da494385c2))) (q (q (w 0x26f2530c66314bf 0x61c0e149bd86b6 0x27e2532c2e114c7 0x27e637786ed0aa6) (w 0x27e44de862913a9 0x136429a46298e46 0x4d4158829893ab 0x1f4e41f87d28563)) (q (w 0x194c3ad87f71031 0x29544224653805a 0x1ffa52ac6dd13f3 0x29a62c98a679236) (w 0x13fa535c60b0db9 0x1cac3944a6d87fe 0x1cae52c85928e53 0x1b0241bc91b106d))))) (q (q (q (q (w 0x1d1c010491b85a6 0x29be2e485b28e8f 0xa6a538c16b0b41 0xe0c3864a7389ce) (w 0x24be497880494eb 0x20ca53bc05f0505 0x11a4222492b9256 0xa9a2f2c5e50bc2)) (q (w 0x1f42814a7984b2 0x24f649e802c94f7 0x164a396c8410e59 0x29fe2bb8a7d8c0a) (w 0x1b7a540c2610d61 0x5cc2d14a838c16 0x2a1e30186f2950b 0x1ca2544c5570a65))) (q (q (w 0xfdc20e4a8b89a2 0xf9c2c94a8d87ca 0x2a4616c83c0951f 0xa52549c6470b41) (w 0x1ffa54ac2df04ce 0x66c34349199232 0x2a5e48c8a828337 0x165254cc6470b3d)) (q (w 0x213c3a08a9b8ff6 0x2a7e2c786b8953b 0x1652550c45f0a71 0x1ff42ca4aa38aee) (w 0x1ff636088350e72 0x2a7631d8a9d0df1 0x1652552c18d0b79 0xbd43684aa794b2)))) (q (q (q (w 0x2aae31b870a9553 0x2a762bb86051539 0x1be2556c5490a65 0x18dc2cf4aaf8c76) (w 0x2ace09d86b89563 0x1f43a087df0a01 0x2ad603e85008fbf 0xa1255bca371065)) (q (w 0xcb43704ab982aa 0x1f8442388289577 0x14003858e957b 0x1d0441386b0957f) (w 0x1f9c3fc87a4904f 0x2b062c285f88f4b 0x2154561c8391011 0x1e8641c87a0958b))) (q (q (w 0x2b261528ac790aa 0x1ac42d089c71051 0x5cc2d049c782e6 0x2b3630185929597) (w 0x202439d88550df1 0x2b3e50586f88e77 0x1e72568c5f30655 0x5544c2479d947a)) (q (w 0x2b4e55f86b8947b 0xa6a56ac3e309e5 0x18dc3864ad780d6 0x2b5602b8ad495b3) (w 0x1c32558c3f51561 0x9bc1914adb86c6 0x25ee2c6897a95bb 0x2b7e31c857d0b3d))))))) (q (q (q (q (q (q (w 0x2122570c63d159d 0x20dc35f49f193e2 0x2b9652186f895c7 0x290c3704ae78dba) (w 0x2bae03880b895d3 0x213c3a088431441 0x2076428881c909f 0x20da576c5751509)) (q (w 0x2bc635f8aef8c22 0x1ce639c88450db9 0x20143a088430db9 0x1af430188368e83) (w 0x2bce19986e0906f 0x164a57ac4cf1569 0xc8429c4af78c22 0x2be635b845b126e))) (q (q (w 0x2a8600380d11541 0x297257dc6070db9 0x191c5674afd8e32 0x2094405859e95ff) (w 0xffc27f87e51603 0x2c1636683be9607 0x1af2583c3ff0a05 0x1d5c0164aef95de)) (q (w 0xa9c4ac82a48eaf 0xa8e15185a49613 0x18f41ff8a3b0df1 0x2c2e3028aa29477) (w 0x208a586c3ff1429 0x340d14823904a 0x2c4629d8aee961f 0x1ae2589c2fb0bad)))) (q (q (q (w 0x26c437c4b1584f2 0x26864d08804962f 0xeda3f2c9530fc9 0x19a43854b1985f2) (w 0x2c7602880d29637 0x1a1258fc5f70655 0x1c7c3854b218c22 0x1e9e3de87a69647)) (q (w 0x1f3a592c06b052d 0x1d0450b47cf9072 0x213c37d47418c22 0x2c9e39289fe909f) (w 0x281a594c71d0e15 0x1c743694b2b8e4a 0x2cbe38e870e965b 0x1d9a580cb0110ad))) (q (q (w 0x216437c47679072 0x1ffa598c7e70ff2 0x9bc35c47ff9072 0x1a1439c881e9667) (w 0x2cde1338296966b 0x1c2a59cc6030db9 0x96c1404b3b8e2e 0x2cfe1b18714967b)) (q (w 0x20c3ac88170ec5 0x197c5914763805a 0x2d0e1be87149683 0x2d163588abd09fd) (w 0x28d62cf8a350b25 0x2d1e46f8509118d 0xa025a4c3d508bd 0x20fc3a94b4b8f32))))) (q (q (q (q (w 0x2a0455e8ab48ea7 0x2a060768536907f 0x2af62ba857711e1 0x2d2e0aa8b4b1479) (w 0x228a5a6c3470ddd 0x27625a7c25b04b2 0xe1438649d98b9a 0x1c325a9c66716a3)) (q (w 0x255a5aac667071e 0x20a4358495782e6 0x2d5e2e68aa89053 0xae223fc47f0989) (w 0xada5acc3810112 0x13fa5adc3ad073a 0x15440144b5d891a 0x12bc3514b5f8aa6))) (q (q (w 0x1bf25b0c40f0942 0x14125b1c3710aca 0x2ade1ff86bd156e 0x82407689630051) (w 0x1bbc5b2c9d50a66 0x18c25b3c4d90a92 0xafa5b4c0250046 0xda41854b6b831a)) (q (w 0x20242d04b6d84c2 0x61c15b48099072 0x166c2bc83e896df 0x14c5694b718b2a) (w 0x18b4013862e95a7 0xc8c076893e8c5b 0x1dc15e462f8656 0x273c40f4b7382d6)))) (q (q (q (w 0x16825bac6870dbe 0x20944058b778aea 0x202e0b586bd1076 0x2012412c6ab0a05) (w 0x20942cf4805903a 0x42c0748128903b 0x2de61348322904b 0xc9a5bdc1dd0645)) (q (w 0x1edc1ba4b7d83aa 0xdd631f8641005a 0xc8a31fc6690e29 0x211436f47b783f2) (w 0x290c36f4b7f908e 0x2e0e4ca8ab49703 0x2e1609f813d0645 0x59a5c3c4910d11))) (q (q (w 0x1f8c2804b89826e 0xd1c37647e39072 0x1f0e42087c29717 0xc8a5c6c32d0645) (w 0x8341524b8f83b6 0x20c43e24b91841e 0x289651283228f8b 0x1d2601087490f19)) (q (w 0x1cb4001478d8476 0xaa43d285048e5b 0x1e9612c807d058a 0x1b7a5c9c3e30835) (w 0x21145164b958c0e 0x133c27f4845908e 0x1fdc3a74b978ab6 0x38c141474f8042)))))) (q (q (q (q (q (w 0x17c19d82829733 0x2e762c285bc9737 0x2e7e10e821b0549 0x20725d0c33b0dc1) (w 0x7f40f04ba387fe 0x2e9e22685f8974b 0xc8a3a9c7530059 0x188c0144ba983aa)) (q (w 0x45c1924bab8c42 0x2dfe5bf8834975b 0x204a5d7c0e90775 0x2ec641a8813908e) (w 0x14da3cbc8390f2d 0x26bc5574bb38bde 0x5405c4bb59066 0x2dfe5bf86c0976f))) (q (q (w 0x12ca5dcc2c51291 0x19ac2fc4bbb88b2 0x1aa25dec4590b0a 0x1bf25dfc6a1094a) (w 0x11642ff4bc18ab6 0x2f1622c85329787 0x2dba5e3c015016d 0x11d45a44bc984de)) (q (w 0x2f2e1788a2a9693 0x2e225c5c7211715 0x16144bb4b8983f2 0x29862c48a6092ef) (w 0x2d62389c71f0e25 0x9c45b54b5985c6 0x2f3631c8a3096d7 0x18aa158c2710561)))) (q (q (q (w 0x1384550462b8e46 0x2b4e0288ad29543 0xdd251ac5751469 0x1cc400143758c7a) (w 0x1cce39980028e63 0x82001c7350005 0x1d2c01047358e9a 0x863a880208e97)) (q (w 0xb23a6c7590059 0x1dc4073402d8eb6 0xf463df83d081cf 0x1ac23a8c82d0d61) (w 0x20bc35847599056 0x1d6e3fc87e68d63 0x1daa3b8c7f90fe1 0x1ef43d8476b8f7a))) (q (q (w 0x1ef642887ea8f63 0x1eb21e8c85107a1 0x211c3f647ad908e 0x39e42380e68f7f) (w 0x1d623f3c8471051 0x21043c247599072 0x1f5642087d48f0b 0x1d123f5c8410fe5)) (q (w 0x20c43b047459062 0x1dde41887768ec3 0x1cca398c8310e61 0x205c39a4733902e) (w 0x1d3640b874c8e6b 0xb2001c7f70005 0x1eec3c8402d8fee 0x863dd80208f23))))) (q (q (q (q (w 0x26123ddc37713d1 0x7f430047ed82a6 0x116c1f047f18bf2 0x1fde2e286d48fe7) (w 0x8140b147f98a12 0x1ac40bc299052e 0x152c3f880289053 0x13c4240882b8a56)) (q (w 0x2622416c4d909e6 0x1fc431a482f82aa 0x13f415448318bf2 0x20e63f385a309fb) (w 0x20bc420ca190dbd 0x176a423c3330c22 0x21462da85bd0856 0x20a6002826d1051))) (q (q (w 0x26261ea83ef1061 0x1ae2415c5471055 0x13b24f4c26d09ba 0x13b25e7c4f301f2) (w 0x2a5e8cbcf0aaa 0x22325e9c58b0b1a 0x9ac0b14bd5905e 0xa525ebc297053a)) (q (w 0x2f6613586b90276 0x16ca4b3c96711cd 0x46c0464bdb8b0e 0x136c2c586b897bb) (w 0x1a4434a85f897bf 0x15bc018856a97c3 0x163413586b88ad7 0x19fc01785708adf)))) (q (q (q (w 0x2bb445a4be38962 0x1bf2576c88b11f2 0x182c47d4be586d2 0x15dc2c94be78c22) (w 0x2fae305859297d3 0x2fa44804bed957a 0x2fc608b80d297df 0x22b25f9c6390bbd)) (q (w 0x2fd65f288af155e 0x2fbc5fbc60b1201 0x2a4e2be8a9297df 0x13225fcc4ad0829) (w 0x46c0484bfb8946 0x12b425483e097fb 0x30062e085b297ff 0x300e30087f103bd))) (q (q (w 0x17e2602c0330952 0x2eac2fd4c079756 0x62c2de4c0983ba 0x303608881289817) (w 0x216a607c60b1159 0x217a608c2cd0596 0x3046608887705aa 0xa5a609c07d0a09)) (q (w 0x2a0a60ac07306aa 0x77431749d193a2 0x305e0e785fc8c5f 0x235a60cc2610549) (w 0x21da60dc8ef0ab6 0x223260ec875058e 0x307660e82cb05a2 0x15d43f34c1f8d7e)))))))) (q (q (q (q (q (q (q (w 0x1f9c4294c21906a 0x309613881929847 0x1bbc613c35b1251 0xbf43694c298dd6) (w 0x30b612d87e69857 0x154449489bd0dd9 0x2392617cc290aa6 0x142446483ff0b7e)) (q (w 0x30c617286d30da2 0x23a46188be51151 0x1f9c5a28853155e 0x96c61788e70aee) (w 0x30ce47788ed112a 0x30d628485c50d9d 0x30aa01ec03d0a4d 0xbac3694c2b8a1a))) (q (q (w 0x133c6194c378a1a 0x30e62df86d09867 0x191c46e82e511b2 0x2f9437c8aaf114e) (w 0x8343a4823c9877 0x69c306860f0662 0x2a742ca8b3d0346 0x21945a382cf001a)) (q (w 0x1aec1728c2b0da6 0x1d7a35dc57702aa 0x1f419880610e66 0xa9c59e828502da) (w 0x229c1b482c3054a 0x1d6426884d30d76 0x1ffc3bf87970f42 0x236c2bb8c3b10aa)))) (q (q (q (w 0x23840aa825b185e 0x30cc471887d1126 0x15dc3f346bb9836 0x30bc41a88e70e67) (w 0x23ac26782d10d7e 0x1d2612d887f11ae 0xae23bfc2d10d7d 0xdac49e4a9d8d6a)) (q (w 0x1d2444a4b4786da 0x72a35dc6bb11da 0x12bc20747498b06 0x30ee1b482a69867) (w 0x1d1a36cc2fd0db1 0x5cc5494c3d8fa6 0xcbc0a88280987f 0x5c40b7891e9883))) (q (q (w 0x311626a87e69887 0x27f42cb8ad50509 0x31260aa8c4793f6 0x1bf2625c2510d49) (w 0x26c45f24c4d86da 0x135c39849b18d7e 0x310612d8c40989f 0x18f44744c5185a2)) (q (w 0x18ec4914c5391ca 0x315e32b85b298ab 0x2a0262cc581123d 0x120c1f9802907aa) (w 0x152427884f50a12 0x2fc2540c20909b2 0x258c29b8c5b808a 0x2d9c54080f70052))))) (q (q (q (q (w 0x1bbc375820909b2 0x12a45a44a818a92 0x317649486ec96cf 0x2d963778b650dd5) (w 0x120c29b8c5b09e9 0x2d941ad89bd12c6 0x1bac26c830118b7 0x166a62fc5490dde)) (q (w 0x256c59e4c6182aa 0x4441de4c6382aa 0x16340e985fa98cb 0xf2e1e587e698cf) (w 0x846108821b0341 0x23f2634c0bb0a69 0x18ec47e4c6b8aee 0x2a6e4138a9a98db))) (q (q (w 0x239a637c13d03bd 0x23aa638c8e90c76 0x317c4764c7398c6 0x15ec39746bb8d76) (w 0x317e24d84fe8e5f 0x316a63ac5771131 0x152437586ef09b2 0x31de3cb882e98b7)) (q (w 0x31ee5798c799092 0x1b5a4f3c56313cd 0x254c3a84c7d8b96 0x32061688c6298ff) (w 0x31040f589a30f25 0xc2463b87ae9347 0x85e12d8333042e 0xa1a628c95b18a1)))) (q (q (q (w 0x246436f4c7782a2 0x13fc01f80829907 0x96c4d140838a0a 0x321628686d29347) (w 0x69a643c33318c5 0x54462081ef0f2a 0x150c39a87f482a3 0x2e6c3b2809e83df)) (q (w 0x5440f780df01c6 0xccc57986df08e2 0x23240068c7904b6 0x1b4c615850910ce) (w 0x22a464388eb05ca 0x30ac433415186d2 0x150e16882cf11d6 0x1e5c3d7415182a2))) (q (q (w 0x374071830b0506 0x1b7c23889a303de 0x1d9612d833315e6 0xe410b81030ea9) (w 0x1bec37e89ef01b2 0x1eac4d782830616 0x1d9442488430f2e 0x5442a1825b0666)) (q (w 0x36628986bb10fe 0x23ba081c20f0349 0x290c37e40d981b2 0x6961998c7282a3) (w 0x23a43c98c31148d 0x306c2678847105e 0x235c1b488a9034a 0x1bf428c8af2834b)))))) (q (q (q (q (q (w 0x1eac4d7884d0616 0x69441787930f36 0x96c35d833311ae 0x21fc2a1887f01b2) (w 0x11cc26240d991de 0x85e30e86de834b 0x98461d4519866a 0x1aee30e87ec8a87)) (q (w 0x1d561b6836b1239 0xcd436f81eb0611 0x36606c889483d7 0x2ae23b2c2d118a1) (w 0x29da3cac83513fa 0x1f9a3d7c25b0662 0xcc45cc47f58e5e 0x1e563ca877e9347))) (q (q (w 0x1bca4d1c25b1345 0xcb422f8a439252 0xf5423a82830062 0x15c075804501a6) (w 0x13b427889d50a66 0x1bca523c4d90a92 0x3ac27a4a77937a 0x3ac02280749573)) (q (w 0x1f9c1e784fe9733 0x2e6e03c872d09a2 0x14da618c18f0b79 0x116c2b88c3b822e) (w 0x3420e4c41980a 0x63c428882c98a3 0x1fc429b81df1732 0x9c4005845b0c02)))) (q (q (q (w 0x13642a486b904e6 0x20b6391856b0b0a 0x9c4639c45b0015 0x152435c853304e6) (w 0x2a63cc58509b2 0x1ae413982711882 0x161426c854918f2 0x52c0998b0e9883)) (q (w 0x1f9c1e78b9b080a 0xb4426784ff0a02 0x20b463c88d711d6 0x239412d8301012a) (w 0x105c2ed413390fe 0xfd41e785b3080a 0x1d5c3e487610106 0x149a041c36d06d6))) (q (q (w 0x1f9a1e7c52308ce 0x310446b84cf0106 0x1f2439e8a370266 0x20d441d88330b0a) (w 0x239c3aa875711ca 0x2abc321863d0d7e 0xdac31b872311d2 0x1bf437c88a906da)) (q (w 0x96c06c830117ca 0x20e475887f05a2 0x318c630832d150d 0x246c41a89fb05a2) (w 0x14d45cc84f507c6 0x25447584d90a92 0x10162c686b88267 0x4cc60d476184e2))))) (q (q (q (q (w 0x182434241338aae 0xfdc1e84609896e 0x1cb41f184d10b06 0x15c02e814b09ea) (w 0x24ec19880e70502 0x31e447386090a82 0x1dcc391812111d2 0x1bdc3aa874d0fd6)) (q (w 0x144c168825b06d6 0x14d405d85330886 0x13642ab88ed0a92 0x1764fe85630aca) (w 0x1c8c073c63b11d1 0x17437d8c7911ce 0x208c523850b1192 0x20d441d883313fa))) (q (q (w 0x96c18087650efe 0x155c476886705a2 0x16941718b7280bb 0x4861b186f7103a) (w 0x4844da872311d1 0x254c02e88e507fe 0x23244198a371076 0x20d44fe8a470a16)) (q (w 0x155c47682d10efe 0x176433830104b6 0x1e1439687490fcd 0x247403f84fb02da) (w 0x2e7c15382a5061e 0x17445483691246 0x20d441987ad1262 0x15942b187650efe)))) (q (q (q (w 0x2ec43f82d104b6 0x155c47685490a6a 0x20c0998c1b09b2 0x364476887f11d6) (w 0x20e1b4894880bb 0x48627082730d71 0x27cc43f877f11d5 0x21fa02ec05d10aa)) (q (w 0x23ac02e83331902 0x4ce61d853280bb 0x52e1e9842307e5 0x5b612d832f18ed) (w 0x131a187cbf10a6d 0x143c3fb432f8942 0xf4626787e68663 0x211a2a0c3331459))) (q (q (w 0x5b40e54583859e 0x13fa0b6c0010072 0x2c0450f474989a2 0x306a1fec64f07fa) (w 0x2864141474d89b2 0x1dce42288528ecb 0x235a3bfc58310fd 0x111c29d84d90a42)) (q (w 0x1aac02b84f709e6 0xa1c1f183e507ce 0x1e5c3de8c610b2a 0x1b7c42488430ffe) (w 0x219c28681550c22 0x1f543fc88c90efe 0x190c31e875511ca 0x21fc12d86f9155e))))))) (q (q (q (q (q (q (w 0x23b419987730666 0xda445482e511d2 0x1dfe02e80d90e42 0x1e5c141819d050d) (w 0x184436f8b751092 0x219c28684f100ae 0xccc12d853b0b06 0xa1a3dec74d0dee)) (q (w 0x5543088c6115aa 0x1e5c2c188670a1a 0x1ef457988490ffe 0x21fc12d877f0e9a) (w 0x1c8447488ed0666 0x1bf22c1c0d900ba 0x16523b9c3330ee6 0x554308816d0e5e))) (q (q (w 0x191431d891d0f0a 0x26bc18583090df6 0x210c3ff87970f56 0x158c2b285411092) (w 0x160c199825b0ee6 0x1c84476887f11d2 0x17439280d900ba 0x1524278405d81b2)) (q (w 0x15d447c40d989b2 0x160e02e88ee82db 0x13d21fbc3f70e91 0x2dc23a4c5351732) (w 0x1dce3e1893b02a6 0xf543bfc47507e5 0x22523e1c4ed0f7b 0x5bc2d045838b06)))) (q (q (q (w 0x66c4c2416f8b02 0x1b7a0cdca110c22 0x1f2619a85818c32 0x1fde2cf86ab09fd) (w 0x207625c80210fb9 0x42416c57d0fcd 0x18ec37d40118e86 0x246e32286fa908b)) (q (w 0x208c342436b86d6 0x28b640087509433 0x2aba523c5770eb1 0x2b5653f8a87943a) (w 0x1be4557863d11e1 0x2c2e0aa8b0a9603 0x2c3e1ed84a7081d 0x2d1a5b9c7b11099))) (q (q (w 0x210a5cdc53d0a7e 0x184444249bf937e 0x4bc0f481ca9877 0x318e2af86f89883) (w 0x16d263bc3e309d9 0x1ad46014c798cae 0x24e62be89389807 0xa0a640cc151301)) (q (w 0x702643c05b04be 0xaa2644c18705d2 0x2472645c2a70432 0x2a646c4990212) (w 0x32462c38c8f8b12 0x2844402c8050d0d 0x18f43088219041e 0x325649d8c8c9927))))) (q (q (q (q (w 0x83464bc0e50f19 0x1b7c34381f108de 0x164c508819b0dba 0x2b0c4e78823130a) (w 0x215442988570ffe 0x66e31e85750c22 0x326624c846b0971 0x212c36e846d0971)) (q (w 0x1f6464c85931002 0x15d430886850ea6 0xffc37d8c930212 0x18f40cd86f90932) (w 0x326616f82b68fb3 0x11bc07281f11929 0x164c36e86df1937 0x207c3ff89cf130a))) (q (q (w 0x15d430887d91042 0x66c37d8c930df2 0x28043a947d98c7a 0x1a1407281f10e8e) (w 0x273c41089850dbe 0x201c561846f13f6 0x1f642cf8a350e82 0x1bec37c81091926)) (q (w 0x18442ba863d0336 0x15ec12e87e68337 0x85e19c821684bb 0xfa23a0c58518ad) (w 0x1ab414047d988ca 0x1dcc3ed48218b2a 0x28b458547738972 0x31dc2c94a2d8aee)))) (q (q (q (w 0x2e9262bc5730d66 0x2e963b683290452 0x84e10981310391 0x26ae34289ab0d7d) (w 0xaa4152810506e9 0x1fec4c389310b42 0x9642ba8a3d02e6 0xc940fd832a98ef)) (q (w 0x327640385a09927 0x164a64fc07d10e5 0x1052650c8490ffe 0x32429b4ca387a6) (w 0xd442418028994b 0x152437786eb069e 0xd7c0144ca79502 0x100c48f4ca986ba))) (q (q (w 0x289c20f4cab8802 0x1f963f285a2944f 0x8c3194cad8a06 0x1c414b4633804a) (w 0x2a8a658c2f7195f 0x12a429b4cb382ae 0x168c03d8c42996b 0x32e61be8b2e996f)) (q (w 0x110265dc6690e19 0x1b42197c43d065e 0x21041414cbd8e42 0x32fe17f86d29083) (w 0x33062bc857b0e51 0xc9a661c2530389 0x1ff2662c11d022e 0x15dc3fe4cc782aa)))))) (q (q (q (q (q (w 0x275a664c2d102aa 0x133c48b4ccb8706 0x333e0ed85fa999b 0x33461b78b9f0df5) (w 0xaf2669c9f90dbd 0x2dfa66ac18306fe 0x91c1194cd78666 0x336e18a81de99b3)) (q (w 0x1bfe32185630dfd 0x271e31c857d138d 0xc8a66ec3410645 0x33861be8cdf868e) (w 0x20ca671c32d16fd 0x15a42994ce5904e 0x33a62b986b899cf 0x33ae39a87b50679))) (q (q (w 0x1c3248bc577122d 0x1e9c1544ced8e3a 0x33c61e3844499df 0xe6414d4497892e) (w 0x4940494cf38532 0x15d45a24cf5816a 0xcfc39a87b499ef 0x33e626c84f4867f)) (q (w 0x11b420d4cfb8a92 0xce42c04cfd87ce 0x160623786dc8673 0x1bf267fc61b18c2) (w 0x41e1b882a7020e 0x16f21b8c64b0ea5 0x18ec4bc4d018322 0x31f63928c7c9a07)))) (q (q (q (w 0x13fa682c5c70da9 0xcaa1fdc56307f6 0x17ea683c1db071e 0x12642cf4d09844e) (w 0x34360ed832a9a17 0xa6a687c38f0645 0x1c7c53a4d11869a 0x344e116819294eb)) (q (w 0x1c52665c71f1995 0x1a443874d15871a 0x12c42fc4d178e2a 0x322268dc5331a33) (w 0x196c2fc4c898b8e 0xe343864d1d88b2 0x34863a1800e9a3f 0x2922691c55b0a01))) (q (q (w 0x15e42cb4a4980ee 0x191c37d4d2587ca 0xaec1c0808c9a4f 0x133c6914d29856e) (w 0xedc34e87269a47 0x8bc6844d2b8776 0x1bd42c14d098326 0xcec02f82889a5b)) (q (w 0xa262b086fc80bf 0x283a697c53f0dc1 0x44c0464d318b86 0x16143368cce9a67) (w 0x34de2e686d69a6b 0xe0c69cc2e10579 0xb841bb8bc89a77 0x34f60a689349793))))) (q (q (q (q (w 0x16820cfc19f0139 0x34f269fc1710422 0x16da3f6c9850fda 0x58a2dbc5850cae) (w 0x34f614b829b05ea 0x35062c286690b79 0x4a26a1c0ef01a9 0x3c41de4d4581ea)) (q (w 0x2c5e2ad8b169a8f 0x35261ab80f50ddd 0x34a6a5c1f903bd 0x7ec66d4d4d81da) (w 0x353e28580b099b7 0x1d2672cce50d79 0x15dc6724d518a16 0x35562ad86f89aa7))) (q (q (w 0x20ea6abc06f0a21 0x120c1f94a199432 0x356e4978bcc9ab3 0xc9a63bc2c318ed) (w 0x275a6aec0fb01de 0x2bc1db4d5f8e3e 0x358e38c86ee9ac3 0xa9c0b9807d10d1)) (q (w 0x18e444c4d65854a 0x35a607b80749acf 0x33da694c6b71a51 0x13c5ee4cf784b2) (w 0x136465a89d49ad7 0xa9431b8a4e996b 0x29fa527c3691246 0x18d26b6c6bf12ba)))) (q (q (q (w 0x16f40c88d6f8b86 0x300c23c83db0b66 0x9ac005826704d2 0x276a6b8c26d0b0a) (w 0x19d45a84d738e3a 0x1c3a6bbc7191aeb 0x9441dc4d79870e 0xa26bec7251af7)) (q (w 0x1c946be83bb0246 0x2a3e30d8a8e9afb 0x313a6bfc1850b69 0x3ec01444d589aa) (w 0x1dc442c4c4f890a 0x21662c887e68ee3 0x1fde4c38a370fed 0x1aac26884d3196d))) (q (q (w 0x1fdc27f85050c9e 0x1d1a27fc987146e 0x1b743708617066e 0x246e107891a996f) (w 0x9d46c0c2770015 0x206e39b881a9b07 0x36161a4834b0051 0x17fa6c3c269052a)) (q (w 0x344c15c4d8983ba 0x30fc45e4d8b8576 0x1dfa6c6c8a3118a 0x1abc27e477f922a) (w 0x363e30285de89fb 0x1b425bcc34d16f1 0x1a826c8c5cd05d2 0x6a41db4d9384a6))))))))) (q (q (q (q (q (q (q (q (w 0xc9409e80e902c6 0xb6414e82b70646 0x24926cac02306ee 0x36561bb8d9501d6) (w 0x365e21f8ca30881 0x1ae26ccc07109e1 0x10c0494d9b84d2 0x16e26cec0b9016e)) (q (w 0xbe405b4d9f82d6 0x13c02686b89b43 0x368e5c28190809f 0x9642678c231781) (w 0x1f9c3cf89489b4b 0x36a61ec8d589b4f 0x2d2a6d5c9fb0fc1 0xf641f94dad8586))) (q (q (w 0x36c61ff8a349b5f 0x167a6d9c0d10a6d 0x299c5f64db59586 0x18445344a678c16) (w 0x36e638f86a49b6f 0xae26ddc0650a21 0x16526dec6b505c2 0x3441944dbf8c16)) (q (w 0x1af44ae85969b83 0xafc0d982b89b87 0x371e1ee84149b8b 0x2a9a6e4c3ad0375) (w 0x116c2994dcb8c0a 0x123c24e86849b9b 0x2536270894c891f 0x279e51b89af13cd)))) (q (q (q (w 0x2dba62fc49d18bd 0x7b43434dcf85c2 0x1bea30cc6190dbe 0x1ae21b7c64506de) (w 0x13fc3e54dd189be 0x309415e44ff87fe 0x1ce43f047cb8572 0x374e2b2891c984b)) (q (w 0x375637e81050a01 0x375e29f853d1275 0x3766267855b14d9 0x59a6edc5170bbd) (w 0x37760e281c3026a 0x58a6efc3210d71 0x52414a4de1826a 0x2a0c2ca8de3865a))) (q (q (w 0x32626f2c60b0aee 0x1c03a4de784ce 0x30ac4ff80749bd3 0x2ee612c8bb89bd7) (w 0x20d42ba89fb0b25 0x37be0a48aa69bdb 0x194437d821916ed 0x37ce1a386f29be3)) (q (w 0x1f826e5c5771b95 0xe0c4a14df58fce 0x206e40d86549bef 0x4b62bd812d0b29) (w 0xaa26fcc3db081d 0x37f603e8dfb84b2 0x8ea6b1c3571ac5 0xdf438647918f22))))) (q (q (q (q (w 0x380632c871f1bff 0x208263bc61118ed 0x2eda410c9fb13fa 0x380e179850b00e2) (w 0x334a702c17f056d 0x7742fd4e07865a 0x382e28584f09c13 0x58a502ca050871)) (q (w 0xe0c15b4e0d826e 0x384638e8c2a9c1f 0x203a36cc7250db1 0x13f455a4e1399de) (w 0x385e09f81909c2b 0xa6270cc3330dbd 0x210270dc07105e6 0xe3415b48418666))) (q (q (w 0xda460c4e1d84de 0x20b6130882c9833 0x34ca707c2d91c1d 0x28fc01a4d338096) (w 0x10f42508440947f 0x352e09b8d4a9c3f 0x31ba66dc14319b5 0xf1c3ec4c6f844e)) (q (w 0x1f661708cd4878f 0x302a66ac58d1b11 0x15f454c4c0b8b12 0x30162588c049533) (w 0x26226c4c5771b1d 0xb44663498987b2 0x17637a805c998f 0x19e26c7c1990b05)))) (q (q (q (w 0xa233bc6770066 0x183c659467981d6 0x2fb62ee8bec9967 0x34b202ec27b00b9) (w 0x9ec6c74e218332 0x293e1308a4e9b1f 0x712711c22f0069 0x4644bf4e25802a)) (q (w 0x38a6118867a9c4f 0x19bc715c3870069 0x38b6387870b0462 0x1c2a717c6710e19) (w 0x19c45a84e318cde 0x38be1c98e2e96a3 0xada719c11b1c45 0x31fc56f4e358306))) (q (q (w 0x127c23984c695bf 0x226c6b3889698ff 0x38de2ba85929acf 0x22fa71cc04b01a5) (w 0x184444d4e3b8c22 0x14cc07780d29c7b 0x2f5443b4e3f8a72 0x39060aa887897ab)) (q (w 0x21e445d8c771145 0x11dc22f4e43917e 0x223c130888c9c8b 0x2fae2bb8bea9c8f) (w 0xffc51ac6471469 0x4d466c81689c93 0x393622189749c97 0x1c02727cae514d5)))))) (q (q (q (q (q (w 0x702728c7e710a6 0x60c4a14e538302 0x395e0cd889a9cab 0xab272cc0850015) (w 0x692156c36904c2 0x46402a41a5893e 0x39760e3820a9cb7 0x106a72fc6650e15)) (q (w 0x56225bc4b707ce 0x1af2730c17302ea 0x9846a94c219842 0x3996166888c9cc7) (w 0xca2733c6471131 0x44c71c4e698192 0x39ae33a87149c73 0x2a736c0070119))) (q (q (w 0x171c2da4e6f84ea 0x2422b81e09ce3 0xbec3928d369ce7 0x163411481de9a6f) (w 0x77a73ac5f90bfa 0x39de2ff85f90456 0x64273cc5470a6d 0x16e45ed822f845e)) (q (w 0x1d4c3d94e7b8d6a 0x126c08281ed01c2 0x34fc0d08281050a 0x2ddc2d182a50552) (w 0x261c498873f0f36 0x5542cb87fb1006 0x126e16181730aea 0x38e23d9c11d1759)))) (q (q (q (w 0x389c2da4bad81de 0x17ea69fc2bb0b72 0xbbc5eb4e279252 0x81c14e406d80da) (w 0x32046574e7d8412 0x22a40b988e49903 0x120c24284f49cff 0x159c2b480349d03)) (q (w 0x3a16103829a9d07 0x36fa743cca90dda 0xb746404dbf8aee 0x3a2e0ae800a9d13) (w 0x1adc26d84dd0532 0x152c2a380289d1b 0x3a4620585ba9d1f 0x350a749c5c10cc2))) (q (q (w 0x350e1948323022a 0x382a74ac1f519d5 0x197401a4e9780ca 0x7441914e998cb6) (w 0x214c3d68b6c9d37 0x1bec4f786529d3b 0x3a861ff8b449d3f 0x19cc38a84ad0b79)) (q (w 0xdf41914ea38d66 0x3a9e1a78b5e9d4b 0xd44754c34f0051 0xd141a1802886a3) (w 0xca408a80d49d57 0x3abe33a870c9d5b 0x1adc0af835d0535 0x7660ec803486bb))))) (q (q (q (q (w 0x1d4c48e8dd7196d 0x1f2437e89ef0ac2 0x26bc1b58835139e 0x1d4c65b4dd79066) (w 0x2e6e1b687c91736 0x375c5cd864318c5 0x20cc4e789af06d6 0x30cc2dc4b9b906a)) (q (w 0x57414a4c338b6a 0x32de3908c2e98c7 0x1cee323873b1525 0x2c2c3ccc799105d) (w 0x34a40bf800a9baf 0x142417486d49a53 0xd3c5d44eb18ba2 0x293428785d69d67))) (q (q (w 0x1fc46374a4b9496 0x3ad63598601149b 0x14cc06484530051 0x3ae626c8eb793aa) (w 0x82a4c0c3551301 0xaea34ac69d0d2a 0x199401a469d830e 0x3af61c3870c9d77)) (q (w 0xdc275fc2e313c1 0x3d401443718c9a 0xbec1dc83bb049a 0x95430f81e08c9b) (w 0x3574192821f04ea 0x1214101802901de 0x7f441283269d83 0xee407a82fd0052)))) (q (q (q (w 0x12143908ec1077a 0x3b0e135800a9d83 0x12842074ec584da 0x3b260ff82549d8f) (w 0x3b2e2da818f147d 0x266616a800d1331 0x3436289f70139 0xb6c71a49f785aa)) (q (w 0x199c75d4ecd84ce 0x3b3e1aa81289d77 0x2dba768c6651c45 0x1d2a769c26705b6) (w 0x198c01a47778eee 0x19ac01a4ed58cc2 0xdfc01a4ed78cda 0x25ba76dc3811db3))) (q (q (w 0x373a4b7c4b1023a 0x30341de4edd9a7e 0xc92770c2511dbf 0xb8434e4ee386ee) (w 0x3b9e04482bc9dcb 0x2442748c6731d21 0x13b2488c5c90812 0x1d2053c4f5014e)) (q (w 0x1ca2774c4f3179e 0x60c15f4eeb829e 0x3bbe00c81ba9ddb 0x2a5cac3331729) (w 0x2dcc1854ef184e2 0x7825b9c3331c32 0x9bc19587b303f6 0x9cc77847b3822e))))))) (q (q (q (q (q (q (w 0x3bce38f870c9de3 0x394a77ac1610539 0x256c1414e5382ba 0x3bde27a805712b7) (w 0x136465a8b490a6d 0x1f843cf8e149df3 0x34461348d109df7 0x3bf612985c30385)) (q (w 0x2b7a77fc611154d 0x19242d04adf8afa 0xd9c48e464982e2 0x137c6e6436586ca) (w 0x26864d08b7686cf 0x3736012802706c1 0x3c06089804b0125 0x3c0e08c81130655))) (q (q (w 0x7ba734cd851cd1 0x9a45cc4f0588da 0x3c2626c85329e0f 0x3c2e4738d6d11d5) (w 0x23fa786c6fd17dd 0x3c3e482890d15aa 0x240c788c5771b85 0x2f9c2cd4f1391f6)) (q (w 0x3c5e6e588fe9e2b 0x21144854f199212 0x26bc41d86bd11fa 0x3c5478dc7fb1002) (w 0x5247898f191e26 0x176c2c48181028e 0x28742c94f138ba6 0x23ec2bb86fd1e2b)))) (q (q (q (w 0x162435c4f19920e 0x1af463686869e3b 0x215442b89f31046 0x8d478d8bef0dfa) (w 0x3c6c2cd48578416 0x166a42bc8570292 0xd8c42b4c6d8ffe 0x2f9c78c8be70aae)) (q (w 0xa478783630aae 0x14cc2ab8f1307e2 0x9d41b183e319aa 0x32418f84d906fa) (w 0x215e65a83130de6 0x226a789c24d0415 0x23ec44289031992 0x17540ad8f129e33))) (q (q (w 0x32401482751e3a 0xc7c18988570896 0x23da42bc4d9196a 0x1cee48688ff0e76) (w 0x233a0cac195028d 0x1d2789c8f307fe 0xe8c1bb8bcb1b3a 0xe8e018820b073e)) (q (w 0x23e44508c771169 0x66c4724c779116 0x23a44768c771e37 0x227c12c849a9e3f) (w 0x126e47b88891166 0x13c41d1cab30745 0xfcc014842f0866 0x2400285330896))))) (q (q (q (q (w 0x32d418980c9063e 0x3c8613a885709b2 0x23cc47d8f131469 0x2c0251acbe7120e) (w 0x2f9c51a88ef1e2a 0xa2789c8ed157a 0x10cc1f884f10746 0x12a466a8f13085e)) (q (w 0x141f18f210aae 0x1bcc064831f06fa 0x136478e8cb50626 0x242a1d1c27510ae) (w 0x159c78448579b86 0x3c863ff85969e13 0x243435e895d17dd 0x28745f6495d9216))) (q (q (w 0x23f447a89091a4e 0x944559820a9e47 0x331a792c02904ea 0x112c7924f278c16) (w 0x32418f84d90a66 0x3c961d18cb50626 0x1a92794c2ef195d 0x2422795c3a1073e)) (q (w 0x1af4796c8fd17d6 0x1bcc1f18cd51e5f 0x1bf442a87ff13e6 0xdf44ae855706c6) (w 0x3c942548cd507c6 0x3c9665a83130de6 0x1412528ca511e45 0x23e41ff8bef1b56)))) (q (q (q (w 0x220a282c8d5121a 0x165c5f6889902aa 0x22d2798cabd1b57 0x3cc2282c505193e) (w 0x215437e4f338ffe 0x30ac2828f331e6b 0xddc5e587250936 0xc4c379830106c6)) (q (w 0x33542e685cb196a 0x136429985bf0aae 0x3cd455e8f208a0b 0x3c2455985049e43) (w 0x3c942e583f308ea 0xe8c13a800907c6 0x29444ae43a389b2 0x29461ce86ea8a0b))) (q (q (w 0x2604559c2d90529 0x39fe73f887e9e4b 0x3cde2de813f0d71 0x225c44c8bcd1121) (w 0x3cee53f88fe9e73 0x164a79ec9fb1e61 0x3cec4824f3f97ce 0x27ec79fcf3f1e77)) (q (w 0x3d0e21784f09e83 0x3c827a2c1491b85 0x160c44788c51c82 0x940698cb49e43) (w 0xe8c004800507e6 0x160c4614f478062 0x3d2e25586a49e93 0x22fa7a6c0eb01a5)))))) (q (q (q (q (q (w 0x160c46288bb0336 0x3c9c45e4f4f9e92 0x3d4602e88c310f2 0x1465a8f4d09e1) (w 0x3d1c217803109b2 0x1afc48543a38746 0x20044d7883b0dfa 0x3c8c4854f478ff6)) (q (w 0x8c411485fa9e47 0x3d5662986fa9ea7 0x3d5e2c18c1f1181 0x5cc3fd89871271) (w 0x240448388b517de 0x3d66445890d11f2 0x24127adc3790069 0x3d765f388ff0c0a))) (q (q (w 0x3cfe42a87ff1e7d 0xe3c7afc3910069 0x3d8e0eb81469ec3 0x947b2cf4307e5) (w 0x1477c80d31e9a 0x3d9e01784d90012 0x3d9e7b3858d1ea5 0x22d47b4c2c71ad9)) (q (w 0x27527b5c901120e 0x24127b6c11d022a 0x234c47f88f71ab6 0x3db47b380349edf) (w 0x11ec1f94f678746 0x82a7b8c5cb0d4a 0x3db47ad4f7382be 0x1a921d1cf670746)))) (q (q (q (w 0x2fbc4864f5b88f6 0x3dd65058f549ecf 0x1b7a7bbc19b1205 0x29f44824f7997ce) (w 0x3d0441a4a7d91fe 0x1147a64f418d7a 0x242c7b588a09ef7 0x3df601985709ed7)) (q (w 0x29fc4834f7f805e 0x242c52c8a7f9202 0x3e0e1c285709f03 0x2a7c2c2d9102d) (w 0x14cc7c3c4df09c2 0x99c52d4f898ace 0x3e3639086ea9f17 0x21544f986bf1e59))) (q (q (w 0x3cb67a38f670dfa 0x1ae249cc1731271 0x171c6804f47863a 0x3e46068800a9f1f) (w 0x3d927c9c1650415 0x1364299847507aa 0x3d9677c81151ef6 0x3e56216847b0989)) (q (w 0x22f44608d6d117d 0x159c1c280349f2f 0x3be408a8f651f33 0x23fc32388f69f37) (w 0x223c3058cc89f3b 0x22f446188c110f2 0xf4c2074f9f8b06 0x3de463688489f43))))) (q (q (q (q (w 0xa64196814917ce 0x2262636c2ed052e 0x2f9c66b889b1ada 0xcc5a4853299af) (w 0x3dec77c4fa389b2 0x108c7d04fa589e2 0x3ea63de85329f4f 0x21543ff89f31e5d)) (q (w 0x16fc797c95d0dfa 0x1c944cd4fab8aae 0x155c7d585051f5b 0xe6c5eb8f208a0b) (w 0x16fc39286a504a2 0x128c7958f2f0b9a 0x141427485710962 0xd8c1f18f650aae))) (q (q (w 0x3e8a282cf9b1eda 0x14141cb80330ae2 0x2282282cf9b1eda 0x39225ebc8b5058e) (w 0x392646888f50c16 0x225a790c8fd1212 0x2e5444e4e679cce 0x230447e89091206)) (q (w 0xb642c18f969ecb 0x20a42c14fab8582 0x1ef400585c91f56 0x22e429983e307aa) (w 0x17147d44faf89b2 0x3d527d4c4d91f5e 0x3cfe55e895d1e7e 0x2f9c4778f151ea9)))) (q (q (q (w 0xf8c7d48abd11da 0x39044474be786c6 0x3e927d4c5831e2b 0xa627d2cf6d09b2) (w 0x5247d48faf84ce 0x1bf442a87ff0b36 0x3c4a7d4cf5d11de 0x3cbc1728fa90b8e)) (q (w 0xf8c7d2842f09d2 0x2f9e5f3855706c6 0x3db45f38f7d072d 0x14145f383971f46) (w 0x14167b683a31f36 0x14162828a510de5 0x3cba528c3d50015 0x3cbe1b18be787c6))) (q (q (w 0x1ae25f3c55717cd 0x3e8e0058f9b87b2 0x141477c80d1063a 0x22fa282c3a309b2) (w 0x2a627d2c8bd0c0e 0xffc6284fa9958a 0x3ec64c0829a98a3 0x239c454893910fd)) (q (w 0x22827d9c8e911ca 0x2e564808907172a 0x23044858e21110d 0x22ec6c688789f6b) (w 0x23145ca890c9b1b 0x20cc4e789af0dfa 0x96c5b94b95906a 0x23dc61f888896e7)))))))) (q (q (q (q (q (q (q (w 0x21aa7dbc8ff1166 0x233444188f118a2 0x3c961338f2498a3 0x260456bc26d15ad) (w 0x242c5eb86be9f73 0x36ce2708db297af 0x14ca7ddc0350952 0x39d27dec94d14a2)) (q (w 0x39d27dfc231182e 0x3ddc47a4e75804e 0x27527bbc90b1212 0x10bc2788f7b1f06) (w 0xcc1188fbf0efe 0x3e0e2828f6d09b2 0x14d43de8f7b1e85 0xfca7e0c4d90a66))) (q (q (w 0x39da3bfc77f1cea 0x34c01280231b5e 0x2a73ac7bd0a6e 0x136473a8fc387da) (w 0x39d61d185051eda 0x12c47bd8f430efd 0x39d40038035196a 0x14147b684d91f82)) (q (w 0x138429a477f9f06 0xd273ac1150016 0x14da5e2c4e1178a 0x17e42fe86b3063e) (w 0x172c2e2867e9f07 0x3f1e4a6800a9f8b 0x14141d18fc986ce 0x31dc4834fcb8efe)))) (q (q (q (w 0x3f361bc877e98ef 0x3f0c3de896f1f05 0x3f347dd85050746 0xe8e7b6877f1f96) (w 0x34a282cd850535 0x29f23bfc0ef022a 0x3e0e4fd89cf0dba 0x240a534cabd14d1)) (q (w 0x14e27ddc9091b6e 0x3f0e01881151692 0xd27e5c77f0a71 0x19946254fcd9f86) (w 0x3cdc6804fcf8e3e 0x3e0e7ae8f829fa3 0x3f427e9cfbb14a6 0x15cc55e86730b92))) (q (q (w 0x14ec1c18fcf1fa6 0x14e456980d29f9f 0x171438e870b0956 0x10b41c28fcd1f9e) (w 0x12041f183f30846 0xe8c74785490a96 0x3f2a7e6c4d91f86 0xe8c7e6800707aa)) (q (w 0x16f455e4fcd89b2 0x29645f44fcf8ae6 0x3f3408e8f989fab 0x3f3601983969f33) (w 0x3c8c1ce8f450d29 0xd8c7e985c11896 0x8a411682311f9e 0x57c414800a8d2b))))) (q (q (q (q (w 0xe741d0820b1e9e 0x3d3a7a2c2230452 0x17442e28f4513fe 0xf8c1f986950b96) (w 0x3e6474785490a76 0x3e54240814b09ca 0x312a34ac3a30066 0x29a44764f458e4a)) (q (w 0x3f2a7eccf5d1faf 0x2d2434a8fdb800e 0x1a561d184d90066 0xfca7eec1870b79) (w 0x120426c87bd1fb6 0xa5a7efc3a31fb7 0x26047788fe185b2 0x3f0c1cb4fe38902))) (q (q (w 0x173c7cf8fe31fcb 0x13642a4869509d6 0x3f7c1f68f990746 0x3f947d58b369fc7) (w 0x22e42e485831302 0xf8c7ef8fe31e7e 0x3e642a484eb06c6 0x1a541d1848109b2)) (q (w 0x22f453388c28d2b 0x57c0054a678b06 0x26044148b37853a 0x17442e28a6705e2) (w 0xf8c34a8fdf07da 0x152427584810a76 0x1a567cc83a31d1e 0x3e641d185491e5d)))) (q (q (q (w 0xa5a797c6950aae 0x16f47894fab9302 0xf8c6d786b90566 0x3bc414b8a668567) (w 0xacc1f685d10b8a 0x3d14172899b073a 0xcc25184b1072e 0x155c08e8f2f0ae2)) (q (w 0x15247478f990d2a 0xf8c26c84eb09ca 0xe8c240814b0a76 0x1a565dd80348567) (w 0x2a4cdc0550015 0x3c4e4f48a678ade 0x24435a852f00a9 0x3cbe7a98fbf0016))) (q (q (w 0xe1434a866f0069 0x10b4240814b070e 0x3e661d182b31fb6 0x454005827300a9) (w 0x319c76c8fdf8232 0x1d847ef4fe39776 0x3f961338f849fbf 0x197432d83810069)) (q (w 0x3cbc1cb4fe39fc6 0x3f9e2c188b89e5f 0x319c795800b1052 0x3c4c7f34f2b9d1e) (w 0xe5c08a85390be2 0x173c7f18f2b0cba 0x3eea795ce8f09b2 0x6ec0a488571eea)))))) (q (q (q (q (q (w 0x14bc2ea8055055e 0x2c5ce85730d6a 0x28241118f531f7e 0xd8c5dd8c670d2a) (w 0x16345e146958a76 0x23e242bc1d3006a 0x254c4d785a10df6 0x3eea5cec83b1066)) (q (w 0x5ac2b98b9d0d7a 0x8140fd81bb0bfe 0x38e405a88250782 0x175429c824d05c2) (w 0x8c401a8bbd08b2 0x14ec1b186950c6e 0x2eec76c46958e4e 0x14e471c82ba973b))) (q (q (w 0x116477882e51a26 0x2e741188fc510ae 0x3f7c34a85d10b8a 0x5246e18fba8d2b) (w 0x3cbc2ea82f90376 0x3d4c63385730b0a 0xe5c118822d0446 0x152474784d90a76)) (q (w 0x17242b78fe6845b 0x241a5cecc670cfe 0x20d44e78f551442 0x2f0e4768833135e) (w 0x344e47a85751f75 0x3f9a5e1cbc30d7a 0x1541368bc30b92 0x46408a8b9d0016)))) (q (q (q (w 0xd8c1168031005e 0x152474784d90a76 0x30ac1d38d9c845b 0x8c46338f2f05fa) (w 0x2e7674784d9072e 0x2c02a826d1e9d 0x46408a8fc518ce 0x17145ce8031005e)) (q (w 0x3cac34a822d0ba2 0x152474783ed1f32 0x10b426c854b09d6 0xf8c7ed842f0866) (w 0xacc1d184810296 0x1c1c3848c4a845b 0x230478a8dc28d2b 0x3bc42b98f850b06))) (q (q (w 0x1a542b88397180a 0x47442b85cb0b9e 0x1c1e2b380348d2b 0x6ec7a74b9d823a) (w 0x7dc15782b51f72 0x3bc42fe80551a96 0xe5c0058bbd0962 0x10b434a8b9d0ae2)) (q (w 0x12041f183f30866 0x1524275852d0a52 0x3efc08e8e8f10ae 0xacc1d1822d0a56) (w 0xad62588034855f 0x14ac7df82af122a 0xe8c159822d023a 0xabe1368cf2845b))))) (q (q (q (q (w 0x2a159c2dd1f5d 0x2f344824695828e 0x2e7647f88d311ee 0x3f325e1cf391135) (w 0x2bec44c4d9d8062 0x1b7257dcaf31136 0x231276ccafb1f4a 0x116c7e54f2b8b06)) (q (w 0xd2797c4df000e 0x227279ccb1d13be 0x27fa7bac8c115e6 0xc4410549ff8e3a) (w 0x116433f43118636 0x3d4c0ea85fb0bfe 0x141613485049f33 0x1afa79ecf3d1069))) (q (q (w 0x3f4a4a5cf5d1296 0x19bc5dd4fa5957a 0xdf41164bbb8ace 0x22cc5dc88709f7f) (w 0x16344cd4fcb913e 0x9d40b24fcd8d6a 0x3c8c79e8c1e9fb7 0x75442b8f929e7b)) (q (w 0x215e180849b1e7a 0x57c79ecf910651 0x215c134850503f2 0xdec1bb834304a2) (w 0xf8c1f985c106f2 0x13ac116848106c6 0xe8c2a48fbf1d1e 0x3f0e08e8fc290af)))) (q (q (q (w 0x9a414b82c11e15 0x31ac60e8f0a9fbf 0x31ae7e988e91fbe 0x17546358bbd0069) (w 0x1524275853b07c6 0xd0c1bd837910ae 0x8b41bb83a31d1e 0x31ae2e783f290af)) (q (w 0x2bde4838af71219 0xf0478080b51a89 0x82c35a81b70652 0x93479f81d51f32) (w 0x17241bd83770686 0xd8c1f183f30866 0x3a3c27584e5045a 0x120442b8c6b0e4e))) (q (q (w 0x215e1d18fbf0a92 0x17fa785c4b30069 0x3d1c29c4f3f83aa 0x8b41b1837d17ce) (w 0x15241ec83d509be 0x3a3c79f88570746 0xf641ea822d0746 0xe3c383485790ae)) (q (w 0x241453588fa8e0f 0x27ec425881f0d0e 0x3eea5f3c5931002 0xad27a3c8fd0aee) (w 0x245418f8539023a 0xf5426f85ff1ea6 0x1b7447642b587b2 0x1af441a89cf1f77))))))) (q (q (q (q (q (q (w 0x3f7e7ae8f471f7f 0x3f8e11482230415 0x3f6a7f4c5cb07e5 0x29a424d4fdb84d2) (w 0x3d54534890c9fd7 0x3d741b18f8310a6 0x57c54f4a69957a 0x32827c1c2690a0a)) (q (w 0xe347f54fed957a 0x17147ae8f8314d2 0x13ac2a48e8f0ba2 0x14ec1f183f309b2) (w 0x215c7f4822d0602 0x14e2534c3a30902 0x288c0054f83863a 0x17f41188fc50962))) (q (q (w 0x31dc5748f549447 0xe2401a4c778936 0x361463b8f558716 0x11642978329065a) (w 0x3e6435a858d1446 0x17442e281d506fa 0xfcc26c85491d1e 0xc0429d836307c6)) (q (w 0x120442b8fe9045a 0xc42511ca690746 0xc447d14a699fb6 0x137c1288009000e) (w 0xe8c747822d1446 0x31de17882968623 0xd0c1888fdb02ca 0x3a3c27580090b9a)))) (q (q (q (w 0x8b442b8a230746 0x1ae42588f828623 0xd47eb8b331f1e 0x15241888f5d06f2) (w 0x215c1d1853b07c6 0xf641e983d50012 0x288c15a84df1f86 0x191c47d422d845a)) (q (w 0x18ec47842b591e6 0x36e215ac2b50c7a 0x339c01a86670492 0x176423d84811e12) (w 0x8b46af87bd07e6 0xe8e0188b488623 0x1a9242bc5331f82 0x3a0c3338a238496))) (q (q (w 0x10b4116871f1a2e 0x55444f43118622 0xc4626c83109b73 0x230445883691e45) (w 0xfcc24085329e47 0x303c5f44f838f7a 0x2fac45e4f99915a 0xcdc5cf893c9f47)) (q (w 0x248c08381eb13de 0x7ae130836916da 0x248a7e2cf991f46 0x23dc47f88b30c8e) (w 0x13ec3f34fd79186 0x3e641308be50a86 0x26bc4988d8d1f6e 0x20ec41989fb12a6))))) (q (q (q (q (w 0x363660886bd106a 0x21cc40082cd132d 0x265e48588b51ece 0x1eb44d789311f89) (w 0x304441a8833139e 0x2fac47e4fb78d7a 0x24cc4a44fb79f6e 0x9841b486bd1822)) (q (w 0x230c48488b310e2 0x21bc16481ea9f8b 0x1af446088871162 0x24c43d5883b1096) (w 0x3edc3fd8801135e 0xa5a0f5c9971f8a 0x260416c885709d6 0x3e0c1f88ef11f3e))) (q (q (w 0x3d9c48c8a6a9f6f 0x36327b3c901121a 0x33d26c6cf23157a 0xbbc67ac0b91052) (w 0x13ac7b38f9f1b1a 0xf8c7db88570a76 0x173c7c18433085e 0x36361888f830b82)) (q (w 0x3e8e7cc83691f45 0x3ede46183691165 0x20d479689fb1f46 0x3cb27f5c6bd1822) (w 0x22c443783690592 0x25747f588c1110e 0x3fbe5f688e69fd7 0x27ec4d786f91f3a)))) (q (q (q (w 0x3c8435e88351066 0x3f5c7d186fc9fe3 0x20d441989fb135e 0x3fce60886be9faf) (w 0x265e4cb8f231fae 0xafc2d489e91f3d 0xbbc4144ff58bb2 0x3fd47f58f9f1fef)) (q (w 0x3fac2e18ff09fd7 0x39e45f88e3900a2 0x1ef41f9895d004a 0x3e7a7f5c55707c6) (w 0xf8c4ae4ff585b2 0x1be416c8e669ff3 0xb0435f8833135e 0x1cc5f88ef89ccf))) (q (q (w 0xaf409a829909d6 0x3e7c414800b17ba 0x3d447334ffb9de2 0xb642c14e67957a) (w 0x3e7a733ce671182 0x399c7fd8ef11d12 0x399e2ab83f11ff2 0xb0464088291d85)) (q (w 0x3c8c7eb8f570d7e 0x399c4cb83f112ba 0xf8c7f585c10b9e 0x36342ab8311045a) (w 0x32060c782be8623 0x20d46c6c9fb1f45 0x399e79686bf1f6e 0x182c5f28a1d17d1)))))) (q (q (q (q (q (w 0x230447e89091162 0x1ae42d482be943b 0xc4631483108b53 0x364744c1171ef5) (w 0xc4206cc42f1df2 0x2d3c723431189b2 0x391e7bd829a969f 0x114791cc670015)) (q (w 0x3bca796c5350cf2 0x3d461888659045a 0x2b027abc22d1a2d 0x3e8e3de85d90cae) (w 0x3f5e2998e890a6d 0xa47f5c0690015 0x3fee79180289ff3 0x77a7fec0c3019a))) (q (q (w 0x7642fd4fff9efa 0x11642b850018b1a 0x3d447e084f11fae 0x400e1888fa3085e) (w 0x17f2802c3330619 0x2fc40028e991ffe 0x9c23a8f830a6e 0x400c63585cf004a)) (q (w 0x26a27ffcf510622 0x3c5444788bb05a2 0x26a62c188c110f2 0x26a4039806b1ff5) (w 0x31ac7a883e309e2 0x1ef42e0842f08a6 0x3fee1888fff0266 0x26040148f730015)))) (q (q (q (w 0x13c47b9c07300d6 0x3fec34985f51352 0x1ef4635842f0b82 0xf8c7ff813308a6) (w 0x3ec27fdcf510622 0x305c2fe8c031a96 0x400e0e780349fff 0x3e1479480911335)) (q (w 0x14bc80185fb0d6a 0x13ac6338fff08b2 0x3e1624089811d1e 0xef41dc82ef1a89) (w 0xc441168f850d22 0x2604747825118d6 0x370c4754f858902 0x5240fc85fb0ae6))) (q (q (w 0x26a4633800b1f72 0x42c7e68f129fff 0x3ffc34883bd1022 0x17044d489811f0a) (w 0x3a3c1f98c6b04a2 0x3d447fd848109d6 0x1364188822d07c6 0x13c42b48f7a8623)) (q (w 0x22ca408c8571df2 0x2bec438850100fa 0xec44e78a371a9e 0x3e5c10588351066) (w 0x13460e8165183e 0x2c113822104da 0x1c347e78fd10aae 0x3bc435587151e6e))))) (q (q (q (q (w 0x3d1c7e985730d72 0x24146b688fe98d7 0x9ac60e8f9719ae 0x2d2429c80510016) (w 0x31ac33a86731d06 0x3f4c2b986b91de2 0x14ec2758e8f1e8e 0x175411683e31022)) (q (w 0x176c2118433085e 0x7ec14d4c6b8622 0x353e2558b4899af 0x215c77c8e8909e1) (w 0x3d461358f1c9e8f 0x3f4c005857313d1 0x36da7c2c5d51ea2 0x3d2445e88bf0aee))) (q (q (w 0x3d1c29d8f850b06 0xf8c2ed842f18d6 0x78c66c4c6b8622 0x19d40c280271816) (w 0x103c74183f30ba6 0x215c4088567085e 0xfcc2e48fa49023 0x204466cc53b0902)) (q (w 0x386444a481187c6 0x20d46c68b949f0b 0x363612383b8972b 0x28746368b950d79) (w 0x66c4574b959e1e 0x3e5e0b0829498db 0x2c742d48b9512b9 0xfcc2e980251c72)))) (q (q (q (w 0x155c08b842f09d2 0xf8c42b8ef91e8e 0xf8c6358cd91022 0x14ca2d4c311045a) (w 0x16f2408c7151a9e 0x22625cac675030a 0x3862635c8bd1c32 0x13642d449199232)) (q (w 0x166c16889ac8b53 0x21e478a888f1c76 0x26b67a485831f6a 0x35042fd82270069) (w 0x2ef465d85690e06 0x16147894cd98b0a 0x18fa4d6c5d5135a 0x108c4d68cd999b2))) (q (q (w 0x8b41f185db0baa 0xd24d6c5a90622 0x17e473c866d022e 0x16143de83f31f06) (w 0x2e6271dc5c9177a 0x44c0858f131b42 0x3c4e30888f29b43 0x3f0479685f11b41)) (q (w 0x10bc1f8843309e2 0x26b471d83110ba6 0x36862d485350a66 0x22ec4798541112d) (w 0x4fc6e4820a9f9f 0x3726126814302b6 0x370c2cd85751e25 0x370c2ba88f69e27)))))))))) (q (q (q (q (q (w 0x1af441a89fb1e26 0x47c1d981bb0292 0x3bc40268051032e 0x1ae46e48f390016) (w 0x93438a86711a26 0x334005404d8e1e 0x17c429c80351e27 0x1c54338804d0b1a)) (q (w 0x73c2fd404d9776 0x2bcc44d4fd18ce2 0x3fee5778fd3917e 0x3fea7ffc1611f61) (w 0x3fee35e8835139e 0x14ec2a5804d1d1d 0x10cc11683e31b42 0x38ec2e9842d0846))) (q (q (w 0x13618885a9135a 0x3f04796802f0cfd 0x3686299845909e2 0x23b2796c15b028d) (w 0x401e7bb90039ff6 0x3a3c8038ec51ffd 0x10bc6d0853b09d6 0x38ec02685d307e2)) (q (w 0x13618885a9135a 0xa401a86711e45 0x401e278806b00e6 0x401c2758fff1d1d) (w 0x19c4800800a9fff 0xa0a804c069006a 0x22bc44d8283858e 0x315e3088c56a017)))) (q (q (q (w 0x315c4598283113d 0x82c5a7832d2016 0x3f4411981af0306 0xd43388241039e) (w 0x294c11689fb13fa 0xa0e02b90090052 0x15a41f88fff09e2 0x108c2168bbb009a)) (q (w 0x26b471d85d3085e 0x305a62bc3110b52 0x14ac01a8fff8ce2 0x2eec2b48c571d1e) (w 0x174c0268423085a 0xc442d489ad1c76 0x402670c889c98af 0x2c400806b1096))) (q (q (w 0x14ec800859309e2 0x344c33885750c22 0x3a0c48488f51206 0xa0a689c5691182) (w 0xfc42b484f1200e 0x108c2168bbb1a26 0x38ec2e9842f009a 0xf8c18885a9135a)) (q (w 0x3a3c7e880348507 0x344c62b86b50506 0x15a42168bbb07c6 0x174c2178423009a) (w 0x16a44d68e3b0622 0x17f401981de8507 0x5b60b68af698af 0x20cc4fd89af0df2))))) (q (q (q (q (w 0x49c5db4af7906a 0x22ec5f288aa976f 0x22bc5f288be9a27 0x5b4689cd130c7a) (w 0x20cc57b89fb135e 0x14ec7fd416d906a 0x3ddc47684f10536 0x2bdc2758fd695ef)) (q (w 0x16346a581df03f6 0x11642fc85fd0d6a 0xa0c5f185710066 0x38ec2e9842f009a) (w 0x2bde18885a9135a 0x50c15f816d0d79 0x163463385fb18de 0x50e7bb855707c6))) (q (q (w 0x77c0348fcd0bf5 0xef27e6c02f0052 0x1c9c2fd81fb03ee 0x1af46e2816c9fa3) (w 0x2c7e68fd10d6a 0x44408b867f0286 0x2bdc018802f0236 0x155c1418f7707e2)) (q (w 0x26b471d85d3009a 0x16a4188822d07c6 0xb1c169885e809b 0x5b611385bc8287) (w 0xa0e2fc822b0bfd 0x1322d4c2ed0531 0x15244ce404d89b2 0x2b5445749ad809a)))) (q (q (q (w 0x3a745fa4ad5915a 0x373c7b58ad51172 0x2ec58e85db06ae 0x3be419680ed085e) (w 0xf8c4d686f31e8e 0x215c2ab8311045a 0x174a4d6c04d0a92 0x215c18889ad01b2)) (q (w 0x15c206cc04d0a92 0x176c7e0842319b2 0xc441168bbd1c76 0x36606c804d0a92) (w 0x29da42bc0430015 0xc4406c85d307e2 0x29da06cc04d0a92 0xc40998b4908a6))) (w 0x136026854901b2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,222655534088210),(8,213310087823369),(16,224855228514332),(22,222656339492894),(30,104575551794423932041486355),(38,614089594706075021600261423290),(39,15167840403),(46,92367500042293),(47,93091900048575592447320089),(54,6936791017816621031577),(65,93696436758871651297673241),(83,990907379897016471),(115,131949919068267),(129,89462835193463266739535880),(131,115463853326510728799469599),(144,124259512279187),(150,195720317820963),(153,990912328639266975),(161,819738703185780789),(165,128106796474565),(168,209465488687166),(182,8781690634857772081323),(183,1612349146650714147),(187,31132717844420014532444178),(202,4665513812750333806467795175899299),(205,69827377897575),(207,693263348769253145902856716308),(210,14027415752),(236,1058459173606678686),(245,345768760504157697594550877792038726172698),(247,418884248469340188),(264,10920972421984172711972),(265,1342104577746755623),(267,208915598319661),(278,1062977619862528191),(279,1076460377775333538),(302,229253677752355),(321,1062978719843958959),(324,1720444882751307807),(337,108202919603114775992000535),(342,11437553315291882373142),(343,860287045637144723),(344,6752323574330410852500),(345,824258248618221716),(346,1080992568865448047),(391,552187756521978178479307587730),(407,72544109439017634902868104),(408,1121523314298650777),(412,1711436585461260333),(415,4575134837390646280220),(424,139101912670395),(430,9335002860335821774996),(434,1765453939111059511),(435,1058467972988494019),(437,1720444884227678255),(439,1720444884227645487),(440,1751970081485447198),(442,4169464116846073954334),(465,128656485163167),(483,178125917454405),(485,1878046129221296178),(487,12765570287405265166362),(488,229254751805490),(507,188022797180995),(509,1540300897052647497),(510,4685936919366223913033),(514,129206710583459),(515,68312389428000567846273219),(575,130306155331784),(583,1657386792527847503),(587,12175351037690066329669),(589,623991299749885082857206480954),(603,1477242805352472646),(618,218259165700130),(638,11437355163505415086118),(639,99438834600220415410642969),(642,918837140468826260),(652,208915598368813),(655,20771418766623103065175181218470658098),(672,1711436585461309493),(673,11437553315291949621270),(679,139103053766828),(693,17047478490),(695,129206710608035),(704,1711436585125912645),(705,139650057699387),(724,815249400431673492),(731,8892389116999288537254),(754,7343049350197241128486661276581930),(772,13577312605488443662409),(780,14021182889409192509485),(788,2072817),(789,16980517083),(790,138554573168874),(791,71939757254703061325463715),(793,138554371817629),(799,1148547113099706558),(804,13208350698567593484329),(806,77380439929292655125037225),(809,33854018603831621241389086),(827,1144046262788374758),(828,112161730027669),(842,68311466946661350978650258),(846,8523224525002509721750),(856,235302065684530),(861,1603350193733214249),(876,1121528813937426585),(895,1720444884227842110),(899,9408843900718117511326),(905,140203907596463),(916,213859441066002),(917,66527702040644),(918,216058464321554),(919,26374594578),(920,218257487577106),(921,229255355711538),(922,220457182003228),(923,224855362748446),(924,229256563884124),(925,76776087758510867172016166),(926,3481897),(927,3547433),(928,1085496718383702214),(930,3252489),(931,213310356422684),(932,67103500542408131668770968),(933,217708402933788),(934,17047380063),(935,222656205258780),(936,233103042428978),(937,213860246470686),(938,1765480878152605755),(939,217708537167902),(940,231453774987314),(941,3514711),(942,8892186430823445373088),(944,129206710624419),(945,23576045938027306682605586),(946,14056689230934203318292),(947,3449113),(948,3514649),(949,3547417),(950,855787295844245658),(952,3137883),(953,881445951957044213214049804316),(955,161083554103324),(957,3252519),(959,995400533492850834),(960,1121500773102297238),(961,544992184458739750),(962,3219755),(966,2804125800877313556508),(968,1841999188716781608),(970,4464364296557258154004),(971,3449141),(972,13171538251021392715817),(973,3547445),(974,2924855),(976,3449143),(978,3468303168071438483481),(979,3547447),(981,3383611),(982,3416379),(983,11363460092572981239833),(984,3547451),(985,579423343010606505986220114079),(987,7010609527555859259557),(989,139100771770522),(990,13624737989),(991,3416411),(993,990910679371833544),(994,3252549),(996,1711436585461309485),(997,69520245219352135603650710),(999,3449161),(1000,3481929),(1001,3187019),(1002,3219787),(1004,100617059377302),(1007,1860038328653897753),(1009,231453506551830),(1010,1544791303614152742),(1011,229254751731762),(1013,3219805),(1014,881445952768691939758376714258),(1016,1071985919098699949),(1017,71032730817084561135534275),(1018,1878217104151691282),(1019,1860047126156525638),(1020,136904701452472),(1022,544994935116857380),(1023,3449189),(1024,3481957),(1026,1616854396015837232),(1028,1896075923175522342),(1029,91817341993063),(1032,631420150387336677060953809086),(1033,3416427),(1035,6789217068525479542932),(1037,38085258972482823352860702),(1038,2988723862498156314652),(1040,15385070979222629425188),(1041,3481969),(1042,10805797016),(1043,227055728476210),(1044,101167217836179),(1045,8781708649257959661787),(1046,15385066499264246931511),(1047,11363757331797856657449),(1048,76171182144862937689981130),(1051,130300517490780),(1052,8458651263486426389859330265858086),(1055,3615985221895981555737),(1056,37782916625420250870333460),(1058,1720444884228071486),(1059,4612194957624632320041),(1063,4686036006805437120574),(1064,614090803816416128959495078054),(1067,106663500767381),(1068,1878060973500547109),(1159,972892981387763865),(1160,8523301092793580413097),(1161,65288746528717261354745992),(1162,1071986469458452675),(1163,544994384287301682),(1164,1607853793696243765),(1165,1720444884227596335),(1166,215509513912350),(1167,2877989338365145890834),(1168,68312389428000567644946627),(1169,1720444884026351671),(1170,104466155479194),(1171,9408897944465281007823),(1172,139104127639708),(1173,1697917539571220553),(1174,2761035),(1175,2941049),(1176,3383607),(1177,3088695),(1178,2804202360970796040210),(1179,1062978719374139562),(1180,13208377722364716572713),(1181,216059135492124),(1182,2878034374362090684444),(1183,8781708649255677542556),(1184,1139541013624758459),(1185,855784546461098150),(1186,129208120131762),(1187,93695551328666912121307177),(1188,11437260579666835947545),(1189,76171182126785858426667064),(1190,999920078253678739),(1191,544759813722670512407171031194),(1192,11363865416539444756516),(1193,3481959),(1194,2941239),(1195,272377942098479829593042075689),(1196,3800380596242677555223),(1197,4464382312605236477972),(1198,9372081032905695936580),(1199,7010609527555657932954),(1200,8191345281054270775475),(1201,140754468577483),(1202,8744747603266966757530),(1203,128658296414319),(1204,8338730055519884828711),(1205,1630363545428901930),(1206,1148554810352320734),(1207,16040845503),(1208,3383659),(1209,3121515),(1210,1630371791967707210),(1211,1085496718316355754),(1212,1630365194897940522),(1213,1071985917487964323),(1214,1148549312122773662),(1215,131404995747998),(1216,13691756725),(1217,76170997623371307947630762),(1218,195720318345252),(1219,3383655),(1220,9298240007917838835907),(1221,140754468831413),(1222,140204713017525),(1223,1121496924677259414),(1224,188023401308239),(1225,136905372795061),(1226,3137879),(1227,345768760504157710892882530564745301049412),(1228,4464440851153048338457),(1229,63475763668198435427893396),(1230,140204713017564),(1231,8080529691030267969683),(1232,544996034964029478),(1233,11363613216609780801565),(1234,140754200363191),(1235,139104932921527),(1236,76775940166519693489012804),(1237,4464621033075992297528),(1239,3383679),(1240,4686017981958144327735),(1241,572023680512016440),(1242,4686017992406457630776),(1243,139104932790456),(1244,1040432131384615062),(1245,572023680512278584),(1246,16980213949),(1247,209465488818238),(1248,9445818436615727816864),(1249,20871847992),(1250,104465887043734),(1251,34156102471260893316792361),(1252,140200283381914),(1253,140204444549304),(1254,140754200363189),(1255,3416445),(1256,207266331320380),(1257,563016480049299512),(1258,122060556427418),(1259,1153061708514517182),(1260,140754200436905),(1261,140754200354985),(1262,990910679371849923),(1263,8670969634171383308442),(1264,102816686727318),(1265,9445818437715239444640),(1266,1720444884227965007),(1267,227057674633295),(1268,15168086163),(1269,9482482240632663720090),(1270,1603350194404778020),(1271,210015244378174),(1272,25569468472),(1273,3449209),(1274,1153058409979510985),(1275,4464440851152175808532),(1276,3121273),(1277,3416421),(1278,3416373),(1279,140204444418229),(1280,210015244394575),(1281,1153058408301519029),(1282,7261637491075828389910521844654178),(1283,1153058409979633880),(1284,113262516822174),(1285,3137657),(1286,1153061707843354831),(1287,8781695141208057634985),(1288,1612358493171146790),(1289,196819494158374),(1290,196819964190790),(1291,1612358493171146822),(1292,1697919189308506192),(1293,140200014946454),(1294,5111781309108729951427243186831428),(1295,1720444883556876367),(1296,208915598811228),(1297,9445818464107209818287),(1298,71939794188723605458084010),(1299,1616836251590639624),(1300,94905288805022433649508378),(1301,102816686710948),(1302,4169446090902021226537),(1303,1612349146651181129),(1304,1612349146919657545),(1305,2877975834164675854366),(1306,628946084140262221769155149892),(1307,3383639),(1308,3449175),(1309,4685981958111276712009),(1310,1603340847884443689),(1311,71939646596776409353797790),(1312,1148554810352296158),(1313,1139539913106489500),(1314,210564866211932),(1315,231454378967090),(1316,828762948695810071),(1317,77380440014875341092094105),(1318,71939757254709658328064167),(1319,7748648061243099940566988172492855),(1320,111613651992722),(1321,3407993),(1322,68727597793372),(1323,8560118007651766665352),(1324,2924665),(1325,1139511872942653588),(1326,140754602934455),(1327,8781695141208057569443),(1328,1085495069048692899),(1329,70126220762173494508462216),(1330,8560329682332281020552),(1331,1058461374173585554),(1332,71333670855770826777927848),(1333,208915598762076),(1334,1540287703718445129),(1335,8781690634857973596329),(1336,1612380483202375778),(1337,8154438265065002385572),(1338,140203907727543),(1339,139104060408012),(1340,11437260579666835972118),(1341,1540276157235519513),(1342,107603696185707707914534980),(1343,13135225826743652696132),(1344,1153060609539662010),(1345,208915598762044),(1346,13208332681418425950249),(1347,1607854893543809118),(1348,990912328639266911),(1349,213860581916690),(1350,180324806451208),(1351,1603350193397932105),(1352,9445579743086698168480),(1353,1612358492768493606),(1354,1121499673590669476),(1355,196271215042620),(1356,1612358492768493638),(1357,486442641329111076),(1358,1022421581367271574),(1359,8634112169872106864802),(1360,70730351788226115544768659),(1361,195720318378020),(1362,8781690634857772146851),(1363,66527702040612),(1364,1153058409375244457),(1365,140754602934383),(1366,1139532766213980362),(1367,1720444884228071518),(1368,1612420071593664610),(1369,846777347407757476),(1370,1540282755110592537),(1371,544992186069491734),(1372,990907379897049243),(1373,208919893876828),(1374,15705358435),(1375,128658297348243),(1376,1071986469458731210),(1377,3449191),(1378,3137895),(1379,3137847),(1380,14130485214428430483494),(1381,13208364209366475661353),(1382,195728975347780),(1383,69827109437534),(1384,72241988714110318246510746),(1385,128658296758419),(1387,103366241058963),(1388,140754602672239),(1389,140754603065407),(1390,855787295844262058),(1391,4169446102448839639090),(1392,572023680713678942),(1393,563016481123303480),(1394,209465488818270),(1395,4686036005156035477596),(1396,210564866080828),(1397,7969822201690503454856),(1398,108208232837426736717086790),(1399,68727597834332),(1400,563016481458847800),(1401,1711436584052023349),(1402,1540282755714572313),(1404,71335294326897291684176051),(1405,114856808354486429422420027),(1406,140204712902839),(1407,572023680311025758),(1408,14094366441079263076446),(1409,4058747620860099182665),(1410,77380439983342997478965408),(1411,1540287702913064982),(1412,767553957074780194301421215794),(1413,1603343596931948585),(1414,196819964190793),(1415,13624737991),(1416,121504424468593),(1417,9187559540726466937017),(1418,68312057278507104712540306),(1419,207266465562715),(1420,7010609521507941220505),(1421,1153061708111864030),(1422,837767947586076827),(1423,71032767638504118662086810),(1424,1657393389933281360),(1425,140203907727582),(1426,846777897163571347),(1427,136905372663989),(1428,140204444598494),(1429,136905372786904),(1430,140204444418232),(1431,140204444467390),(1432,188574767890526),(1433,124258908332215),(1434,4612194985665668808784),(1435,58639839055843078614188178),(1436,208923115102300),(1437,1148557009912447198),(1438,11363464597822077575204),(1439,140203706269759),(1440,140203907670238),(1441,140203706269883),(1442,441404446032314418),(1443,38386272807148185243189276),(1444,128656686538949),(1445,32644797429120939409686569),(1446,140754468700347),(1447,102266796671027),(1448,140754603040943),(1449,140754603090095),(1450,1153061708514156719),(1451,1153058409979224233),(1452,100617260621977),(1453,1157529020365422758),(1454,1540282755110805583),(1455,16980353196),(1456,72846488539929276753395888),(1457,210015244181535),(1458,9445872498505571590354),(1459,128657827389637),(1460,131957302050973),(1461,1040435979809480854),(1462,11585127268431583174682),(1463,8523251547150365376681),(1464,13135541006139197554724),(1465,4612172441275964235802),(1466,4612194985665668546608),(1467,196819964190758),(1468,1139515171880214698),(1469,8670825501939333480611),(1470,8670825501939333439642),(1471,563016481123041336),(1472,210564866211900),(1473,1724930339832782873),(1474,855787295844130979),(1475,13577312606038266601520),(1476,12080996517),(1477,139104932954299),(1478,855786745484361789),(1479,8670825501939333480623),(1480,11437233557518980358191),(1481,1477288985042165830),(1482,9408879933363896836265),(1483,188025011920966),(1484,98966449619093),(1485,13909417057456738754619),(1486,108208159095515029616263292),(1487,11437481256048577101871),(1488,1711436584051974173),(1489,13209409048328652005398),(1490,586854307718535750471763902618),(1491,8781713157805590569165),(1492,8670825501939333480621),(1493,132507057873052),(1494,121508518387863),(1495,9445588753034933149851),(1496,3088747),(1497,71637525772793750729613466),(1498,1697926886091219038),(1499,65289410679062857379946644),(1500,1396149973036736537),(1501,9408897943914786971846),(1502,1062978720179642575),(1503,9445818463007429746864),(1504,210015244476478),(1505,108207716346633461786116148),(1506,71032583247640517277892755),(1507,65289410679062857581273238),(1508,127006143865001),(1509,136901748498596),(1510,1612350796187099209),(1511,118761350267037),(1512,9298140916629731115204),(1513,15772442770),(1514,762626076966171254961583095862),(1515,13873095594086592053374),(1516,945859288190328995),(1517,1071984270166769859),(1518,122605748281490),(1519,15772180658),(1520,9482711950605160300746),(1521,1144046262788341983),(1522,1720444882952609847),(1523,5111761502065297146961323725717552),(1524,195720318378052),(1525,195721459228740),(1526,1603407919570575428),(1527,13135225823437870047300),(1528,1004404981955256466),(1529,109411956125732189210689610),(1530,115461271264294843655635003),(1531,1144042956669296749),(1532,126458804101314),(1533,131956362322120),(1534,122607761555607),(1535,8338932739496235008195),(1536,8892402627248079315142),(1537,71939757146614470708412578),(1538,8670987650768714547362),(1539,8892402629447102578844),(1540,72846562340430663319314588),(1541,1071983718196175011),(1542,122606352302232),(1543,1053942376752324662),(1544,819747501359702073),(1545,1540282754305286169),(1546,101167217918109),(1547,8781713157803979694253),(1548,11437553315291949621286),(1549,17047437407),(1550,819754099503210553),(1551,1693453527530406009),(1552,66527366365234),(1553,210563054059570),(1554,188574633656412),(1555,139104127639741),(1556,140754468823260),(1557,17181909145),(1558,1878054926186668085),(1559,17181941995),(1560,8781690634857772146863),(1561,8560329705973391835302),(1562,140754200355017),(1563,140754199961753),(1564,1153058409979633848),(1565,1080956277935153192),(1566,181974275031068),(1567,13208440772759499759657),(1568,1342130966160039973),(1569,31132717844412317951049746),(1570,1878054926790713394),(1571,1032507282506340233752680480804),(1572,1032507282506340233752680480809),(1573,9445818464107209818285),(1574,1720444882952609823),(1575,130306960498860),(1576,812159396418060002341591793732),(1577,131956831412335),(1578,14093884491596361588791),(1579,589330793994100344802803810466),(1580,31133492661720353645772818),(1581,140754468692154),(1582,1153060608599883932),(1583,188023938105423),(1584,1603340845535633449),(1585,6936804533563976655011),(1586,9445737372922416595103),(1587,1071986469458256035),(1588,999920078253867035),(1589,114856586777384762794147946),(1590,8855256880340144021558),(1591,102266125508775),(1592,131957099847791),(1593,1058466322579734674),(1594,128654940856372),(1595,1121499673456427156),(1596,8892389116999288766630),(1597,4612100382032457539625),(1598,1121528812863561912),(1599,16107839691),(1600,8523251546600273993878),(1601,196271215050812),(1602,140754199969945),(1603,11363464596172608577555),(1604,9187518980837935972488),(1605,11437233557518980341782),(1606,1765463285496799278),(1607,127008828309650),(1608,15504007314),(1609,855786745484386458),(1610,28714792440736857998065692),(1611,28110329485885850555613224),(1612,9187334333254019203238),(1613,235236717609276733838900707365),(1614,1873557925038669862),(1615,1143997876691984407),(1616,209464213651524),(1617,126457663250629),(1618,8117553796212875288733),(1619,1153060609539662021),(1620,139101912670389),(1621,3800349060048760324114),(1622,3800470677032324612118),(1623,846777897163571353),(1624,1121499673456427161),(1625,195720250826797),(1626,120960977592474),(1627,16980582635),(1628,140204444467387),(1629,1153061708111863998),(1630,139104932921528),(1631,1153058408301404313),(1632,26106159122),(1633,8892375579807966331016),(1634,1004406083547381919),(1635,544994935116832809),(1636,544994935720812585),(1637,140203907670199),(1638,544989437088956466),(1639,8781713157805590405295),(1640,115463853326510728799469615),(1641,68727597793340),(1642,1062978718233223331),(1643,6678523090535762395284),(1645,103915862737067),(1646,855786745685754026),(1647,1139515171880190122),(1648,1148557005751206058),(1649,851249057170817080),(1650,66527030820914),(1651,9408830389920510591135),(1652,14094319715),(1653,2804179850670448672796),(1654,140204444598462),(1655,15975132599651529965590),(1656,12175256455500821782597),(1657,860287046576799892),(1658,534845714274416638430534598792),(1659,3800452662633815269429),(1660,120960977502356),(1661,139102919360660),(1662,1477231810236194886),(1663,14021128846211247677481),(1664,589329282504743889796995547298),(1665,1630372891680661546),(1666,1121523315305283753),(1667,9408897926320587399322),(1668,71335294362929935181734050),(1669,13208364209366475989071),(1670,8670825501388973662362),(1671,9408686257138100986026),(1672,1139513522209980564),(1673,945858734049547451274579796062),(1674,1148548761762881719),(1675,1148550411768807614),(1676,8707921672963121340618),(1677,584378731273521082861757259978),(1678,8892393622247847977167),(1679,1153061708312830135),(1680,213307940339721),(1681,188025011920918),(1682,195717969240100),(1683,1720444883825385534),(1684,63777995150135236364533906),(1685,628949711434243405026099134624),(1686,98967321829435),(1687,1711436583984922653),(1688,8892402627248079167657),(1689,10403119255),(1690,1062978720179380399),(1691,136905372663977),(1692,855784545857093782),(1693,1148518521636176022),(1694,75262569062031781549850772),(1695,574474002033287802400930152614),(1696,1148547113099509926),(1697,66801195160903945496641682),(1698,121506840690840),(1699,9445588753034396278933),(1700,1153060604975784093),(1701,102266259726501),(1702,851282594758877330),(1703,131407344656581),(1704,8006792250481563574418),(1705,66527634800690),(1706,210015244632155),(1707,1117012018022555797),(1708,130305551278274),(1709,544997684500291657),(1710,995399983804268701),(1711,140203907670206),(1712,65591236323615140064993429),(1713,140204712886453),(1714,767592343199653063989620260905),(1715,8855491124149307170868),(1716,851279295821291666),(1717,122609707712663),(1718,544997684500004920),(1719,76171071441878296795906217),(1720,5111756551216446610158013136617644),(1721,140204444541097),(1722,140754603008175),(1723,140204712976559),(1724,140754602934431),(1725,9445818437715709329581),(1726,75264524520492984335532191),(1727,8781695141208057569449),(1728,106665178718370),(1729,13020651699),(1730,112162871140533),(1731,918837140670292132),(1732,1630365194897940554),(1733,69520023853916902279889046),(1734,9445588753034933297321),(1735,139641936584745),(1736,1153058409979240617),(1737,9445818464107210014889),(1738,6936818045462571794589),(1739,70126184012814281074090120),(1740,990910679371653273),(1741,124258908332213),(1742,1144028117624897718),(1743,1044962122311188519),(1744,1557195080400708106815700618533596140702388217042808881338),(1745,57430913249739798144680103),(1746,4685914397517648683061),(1747,29621708125840470060711961),(1748,130307363242181),(1749,881484038617951225741583335492),(1750,32644797429120389653872681),(1751,124808261599429),(1752,495455339551465540),(1753,990912328102273171),(1754,1896075923175522374),(1755,563012082405703748),(1756,1135006070465699877),(1757,1117012018022490259),(1758,1022421581300048022),(1759,195721459228708),(1760,8080520683831013228691),(1761,66527030706212),(1763,126459072594119),(1764,77682191579682167781089416),(1765,66528037658660),(1766,1135019818724311220),(1767,1040435979809603753),(1768,124259512377522),(1769,1765480879293579310),(1770,14094852773211955413023),(1771,37783101309035419548426281),(1772,1540300898462031945),(1773,896301837887633380293108015195),(1774,70124486750212318741995656),(1775,1017928977057407131),(1776,94569275646117),(1777,828761849184362533),(1778,114861087773932101982724203),(1779,1121500773102297254),(1780,878300893853974677),(1781,9445854480804231684242),(1782,207265190436932),(1783,90717830348898),(1784,1720571878760570927),(1785,139104060407995),(1786,188572821504050),(1787,1148518522240180390),(1788,113263322398919),(1789,11437233557519181594646),(1790,11437233557519181594649),(1791,140754603065531),(1792,140203907702971),(1793,905323042246492313),(1794,7010591510958326489251),(1795,103912238424172),(1796,8781713157805590405283),(1797,990907380232560788),(1798,94569476980901),(1799,1148518522441580710),(1800,17114800281),(1801,13245014476742516326422),(1802,846844682090527914012996583449),(1803,819753550150434983),(1804,1711436585125765173),(1805,815249400431673497),(1806,1148520721666203814),(1807,8560262141533687939208),(1808,98964569808937),(1809,131405465313438),(1810,70125113957525223174865049),(1811,9335124487216131555484),(1812,8855513644349823500479),(1813,140201558532270),(1814,140754603040990),(1815,1153061708111470767),(1816,1153061708111790287),(1817,1076482920313839767),(1818,7010591510958326538409),(1819,195720318345284),(1820,102265051635863),(1822,1080962875004919860),(1823,67103463608383188885553298),(1824,837761893560393765),(1825,594280738954618916048625680437),(1826,1053963822665654466),(1827,56826376525932391260471451),(1828,614087780099446112891538595908),(1829,589316889317888796777419940003),(1830,1630414673927848043),(1831,4686036005155968368732),(1832,38387453497865138430525490),(1833,70126220762172394527023240),(1834,855784546461147305),(1835,8855247873140889280564),(1836,873787398823288983),(1837,63475652987732343903125651),(1838,8707709976289488437291),(1839,1153061708514443471),(1840,88255385108873683681992741),(1841,544994384287326263),(1842,6715425557287482589209),(1843,345768760504157697594550693127412781711416),(1844,66196215737755668879589533),(1845,1148544913472209071),(1846,107212988154007),(1847,106665178718354),(1848,9187550532427431878822),(1849,7637866384454172639403),(1850,67103500542399335240056991),(1851,71335294344902343740719266),(1852,986403780874027162),(1853,574474001000288147571924598946),(1854,1067454278904684692),(1855,126456052383783),(1856,130306222432404),(1857,140202699612334),(1858,8744603467186022228116),(1859,77380587426671405947003028),(1860,122608030015637),(1861,873797844854939794),(1862,950360688593019028),(1863,14832853164),(1864,9408884439712907468966),(1865,1085494517682479270),(1866,4021732515179359797276),(1867,990907380232560787),(1868,132507192090782),(1869,7010609527555859259555),(1871,945824577541351404649922805790),(1872,3800470683630199971890),(1873,9408879925118163730598),(1874,1148521271623303338),(1875,139103053521083),(1876,1139522868595875996),(1877,13691756731),(1878,539799590273130441112164728978),(1879,1153061707843092655),(1880,136902688039081),(1881,9335110951675620638893),(1882,8781708641010212880551),(1883,71032583247640519694049452),(1884,8670969634721742938284),(1885,140203907735710),(1886,140754603065503),(1887,102816619372694),(1888,626472924255425520687281299624),(1889,106664776065170),(1890,13020602547),(1891,114912388505794),(1892,1080961229026295973),(1893,71939646596776409353871518),(1894,855784546662473897),(1895,851279846181159064),(1896,1148550412171010206),(1897,1040435979809628329),(1898,132507192058014),(1899,131407411994782),(1900,114856808354489731648561244),(1901,13825990839),(1902,574474002033256276653447127206),(1903,77379480558980436747059352),(1904,633898146122850126325492187288),(1905,846779546565230746),(1906,1040432131183288470),(1907,7010591510957521100953),(1908,7969939303528494465170),(1909,1751936542487912466),(1910,7010587004609718722710),(1911,60453080175277038141472920),(1912,13020618931),(1913,140203907727550),(1914,6936804533563641110676),(1915,544757093122765734425450160178),(1916,1053963273782206618),(1917,125731753547593655125327897),(1918,8892371076208338976904),(1919,563016481458896932),(1920,12215083159),(1921,842270998262964375),(1922,418884248804884508),(1923,842271547012087957),(1924,1148538865957069002),(1925,71939277558298949392384158),(1926,945893793783976132502522200126),(1927,76776087785534663959494724),(1928,66527634685988),(1929,986394981894971547),(1930,837768498012176421),(1931,9298212923640260730916),(1932,74962256307203669542961260),(1933,126452361044081),(1934,127007687327907),(1935,628949711139081984649280684090),(1936,623996741834759929928042348612),(1937,8781713157803442806930),(1938,112162468438180),(1939,4612231012812748922921),(1940,103366241173657),(1941,1144016572014461054),(1942,68310876628332994337489059),(1943,71032583252144118314819770),(1944,107603032057855374236033092),(1945,127248076626593098325008452),(1946,230905965428798),(1947,8781690634858577576099),(1948,4766915968432022352649513250046108),(1949,13135216819544397938756),(1950,66195846807381092850811042),(1951,8707921672961711890605),(1952,9298240005711164358724),(1953,8597173645728883974292),(1954,9187564047075276095661),(1955,579426366432104320314163896506),(1956,9372080998817211940988),(1957,77380144848943670346997936),(1958,837756402512601234),(1959,76776087785532469097693352),(1960,127007687352483),(1961,1062978719843868847),(1962,113262516986039),(1963,77077913394053757955432645),(1964,5152356033651507408373378666446916),(1965,77380144857966262630260912),(1966,138554573144173),(1967,1148531167496462510),(1968,140201558532283),(1969,68311208692247067823997091),(1970,940910601334190783687191593080),(1971,9372081025201866506308),(1972,4464621031424040296501),(1974,120960977461407),(1975,76171182126845788655943801),(1976,5192913425520954092845508001808560),(1977,71334150502643040129466517),(1978,114857103286218826661691484),(1980,1711499815500619836),(1981,102265185853589),(1982,139652943437982),(1983,17047478447),(1984,9372063014109139943492),(1985,8191340772507579359426),(1986,1711466822836781115),(1987,14698569890),(1988,9408830389920309264546),(1989,1139511873076895892),(1990,139104932954332),(1991,5050909321196418182810300444950690),(1992,986394983572717723),(1993,584364524697841972512619298978),(1994,128107132076229),(1995,6936804533563976687785),(1996,13135135722857952739382),(1997,115461942960306),(1998,9298212981914779746415),(1999,76776087821563465139912872),(2000,113263121064133),(2001,614091105974102074567610114216),(2002,76171477301774766809251908),(2003,128106930692293),(2004,1724948483452756038),(2005,918835491201499284),(2006,136905372663991),(2007,828762948898160788),(2008,918833841732616340),(2009,13208949749344904855720),(2010,9372062984418702459000),(2011,9297996782744386895935),(2012,112162334081171),(2013,208924121595996),(2014,67103500542408131735937186),(2015,138546586157148),(2016,70428120337833204234272926),(2017,8634062630276407222431),(2018,623996740063656308479303344252),(2019,8191345281054606319778),(2020,8670969634721742938274),(2021,93701048998901009083236414),(2023,114856808336475333139079270),(2025,114856808138313647308800092),(2026,66527702114372),(2027,8117553796212875280533),(2028,9298240005718479175748),(2029,102816351060133),(2030,8781690634857772146857),(2031,9298276037814301458500),(2032,846777347407757460),(2033,8707723493685574607012),(2034,824258248886730900),(2035,139650460450984),(2036,9187564044324349452482),(2037,106663500816533),(2038,1716000116324532292),(2039,1603410125640409156),(2040,623996741834759929928042135620),(2041,1693453526724968569),(2042,628949711434247906426501914792),(2043,99517077856403),(2044,918840988155527317),(2046,589330793994154389098380648603),(2047,9408902456310104449197),(2048,8781713157804248031390),(2049,9298239979326844903516),(2050,94905288791508336031121434),(2052,114857103259166991992062011)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438119,get4 s2438119 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438119 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36601a8c0b0015 0x1320acc77702b1 0x159c388404d89b2 0x2092188cb491a9e) (w 0x1dde1dc83bd05f2 0x351a4d6c1270161 0x9845a24ad581ee 0x229453688aa95ef)) (q (w 0x351e38183bc99b3 0x22b25d7c0ed175d 0x229445788ab1ab6 0x37160618028914b) (w 0xc3418582150395 0x2ad655a88688397 0x14d429b85671691 0x3a7671182bc9c77))) (q (q (w 0x1a562fd8e230d29 0x34627b5c0ed1639 0x76434a4d1988b2 0x90e121820a8d2b) (w 0xef268dc4591a35 0x2c720dccd2b0372 0x2abc45f4f7781d2 0x344e68986f89f9b)) (q (w 0x2a7dac6bd1f69 0x17444c404b8096 0x17444d4fd1917a 0x3f3445e4ffb917e) (w 0xbb414a4bf597ea 0x181c3434fcd9302 0x402e70c8896a00f 0xafa495c6471255)))) (q (q (q (w 0x1ae2806c2b7014a 0x22401a500f9de2 0x14dc0998b1ca023 0x207c34350138d6e) (w 0x405e3388034a02b 0x13642788fd70622 0x1ae409d88168623 0x406613382df1f5e)) (q (w 0x15a42b386670069 0x407668b901b8e1a 0x1b1c386501f8e36 0x13c456986712043) (w 0x159c7eb8bf1006a 0x942408e790ad2 0x13643de83f31f06 0x15a4188870ca047))) (q (q (w 0x3cc2188c70f0ace 0x288442487ff202e 0x221463d889a9e63 0x311c77d4c7b9e62) (w 0x15d40aa81730f4a 0x390e721888e8f4b 0x1e944384c7b98f6 0x23dc444889f1166)) (q (w 0x159c188853b18f6 0x1c345a785570ad2 0xb0417882e50e1e 0x1744596871d1c22) (w 0x136480f9023085e 0xc46116804d07c6 0x1e9602687171501 0x1ae427885a72041))))) (q (q (q (q (w 0x120426c90131fae 0x17143de83f3004a 0x13411687a50622 0x1e960188f7a8623) (w 0x13647eb8ef91692 0x21d4565888c98f7 0xda456489229df7 0x22340b9863d0592)) (q (w 0x226c44b887510ba 0x311c3cf4ac980ba 0x63c15b4f319292 0x2c5f18c66a03f) (w 0xa403583111b42 0x10bc26c84f100e6 0x13642788c7b07e2 0x2cdc7474da1885e))) (q (q (w 0x26044148da109d6 0xfc402685d105e2 0xc4402685d11e9e 0x13647eb84f0966f) (w 0x40860ef85fc9b43 0x15c40028c5715a5 0x14dc0998be317e2 0x408e26c8c578a66)) (q (w 0x23bc4768f1b1469 0x9c2409022946b 0x2cdc3de83f3004a 0x196c8104b378622) (w 0x15c40028ad30066 0x14cc29b813317e2 0x1ef401280270902 0xc4459b85cb1fd2)))) (q (q (q (w 0x205a59bc04d09b2 0x368427486cd1e3a 0x120480985c709b2 0x17143de83f3004a) (w 0x9540178128a043 0x143436683b90776 0x40846e68da10d8e 0xfcc01280270902)) (q (w 0x17142df85c70f7a 0x2cde026822d166e 0x2cdc7c6c5491f19 0x2294458404d809a) (w 0x17e4141867e914b 0x2cde7b180348cff 0x2fb249ecdf11279 0x273c7bc4a97952e))) (q (q (w 0x1af42be892a9ec7 0x243447b88ff11a6 0x1f44fb492b9212 0x361474d8028a043) (w 0x174c1f890238016 0x744005502584d2 0x408e1349022a04f 0x176481283410eb9)) (q (w 0x11d473c882507e2 0x13c4039806b2046 0x13426c822d1b32 0x40961348f1ca047) (w 0x134811806b0016 0x220a811c4d909e2 0x2fac466886b2042 0x40844384beb9f32)))))) (q (q (q (q (q (w 0x2fac44488d31166 0x2fae35e883513f6 0x164c04e876b1005 0x342bb860b00fa) (w 0x234447e88b110de 0x1dae5f588871212 0x176474585a90bb1 0xd0479448d184d2)) (q (w 0x13648124beb84d2 0x1ef46d988d10016 0x134811842f09d2 0x220c27f8c5091a3) (w 0x13fe46688f110d6 0x13646cd813b1795 0x1ac00588d1009a 0x2a628c4d909e2))) (q (q (w 0xa6435c8db30276 0x10bc27486cd0f7a 0x13413488d118a2 0x1edc28248d189b2) (w 0x12042758e8f1b0a 0x134116826911a2 0x23460ee832a8f6f 0xa4628c3431d35)) (q (w 0x227c66488fea043 0x36e44444cc99112 0x408e0d782329b73 0x21da4e3c259138d) (w 0x409612c88af1616 0x162459b818b0069 0x12c42de502984ea 0x9d435c502b895a)))) (q (q (q (w 0x344005902d8b12 0x40be26c804d1df2 0x3c445f4860b1b71 0x40c613b86b89e23) (w 0x161426c90338016 0x2a81ad02f009a 0x170c7d150379b66 0x33c1954fa38b82)) (q (w 0x9d40ee9039806a 0x40bc5de8d35206a 0xa25dec04d045a 0x14cc29a84750192) (w 0x40d65b39036a05f 0x13481dc4d91f7a 0x23f454b8908a07b 0x6ec160894b207f))) (q (q (w 0xfc4014815b0482 0x5f40648abd07c6 0xd40eb8323065a 0x38ec06788110ace) (w 0xd40eb8ce104ea 0x174c21988110ace 0x9d45de822d0baa 0x136471d80cf207a)) (q (w 0x8b4408494b809a 0x1c7c5114ce189b2 0x338474190418cce 0x252c5de85d9085a) (w 0x5f4124823299c3 0x3c2401a866703ae 0x252c67085cf0f7a 0x1341168e3b019e))))) (q (q (q (q (w 0x40ba4a5d03d09b2 0x338613a8c5198a2 0x2fbc784c2b50df1 0x212442187ff135e) (w 0x41161f88028a087 0xcb4823c32303a2 0xf8c78790431ef2 0xd1c821c55704ea)) (q (w 0x2d9c29b80c90ba6 0x2ef481e894b19c2 0x1bcc02684d9045a 0x2d9c29b80c92086) (w 0x40f426c822d19c2 0x2ef42e9894b009a 0x13641168c5099c3 0x3146026903d04ea))) (q (q (w 0x14dc06483432089 0x8b42ec904716ce 0x3245de903d04ea 0x13646288b670a6e) (w 0x2a5c4864c51809a 0x18dc567503d9202 0x411630588e6a087 0x1af441a89fb1fdd)) (q (w 0x3fbc72488fc9fdf 0x173c724c95d1256 0x2ef44a583e318a2 0x1c8c378494b99c2) (w 0x252c0268ce1068e 0x1c8e0be82328de3 0x7541a18d830645 0x1364026822d1d6e)))) (q (q (q (w 0x9d4468494b8de2 0x14dc18c85fe91a3 0x14c46c08324977b 0x2dee13a8b7a98a3) (w 0xcac0ea83450051 0x11d45de85311b02 0x14c458f4bbd977a 0x2ef481b8b1f8d6a)) (q (w 0x335429888d0977b 0x1344a58c5119c3 0x338481b86f1045a 0x8b402686f11296) (w 0x8b44a58ce1177a 0x1bc637884d9009a 0x40da4a5cddf0bfd 0x8b40268b7b18a2))) (q (q (w 0x31466c18324977b 0x8b45bd8bbd1f8d 0x2c7c8194bbd809a 0x8b40268ce109b2) (w 0x8b40268ce1206e 0x2c2c6869499c3 0x2584067820508b2 0x253429985351d6e)) (q (w 0x13640268bbd19c2 0x2ef60a286b88d2b 0x2d9c81b82750646 0x40bc13a8e9a99c3) (w 0x1341168ce11f7a 0x652670c69509b2 0x182c27f41959666 0x126c79988490dbe))))))) (q (q (q (q (q (q (w 0x6540a08c2b056e 0xcc2588f710752 0x9c0b487250ae2 0x17342df8fe9207a) (w 0x155c18083e30b96 0x14dc18c83170266 0x3384196903516ce 0x1343db84d90de2)) (q (w 0x29f20b4c695045a 0x214c3ff89cf1ef2 0x40f415a86f910aa 0x155c1f18169157a) (w 0xc5c19690351e3a 0x338434a8b670a6e 0x2d520b4c04d09b2 0xbec77744ff8e36))) (q (q (w 0x29f62eb8e11048e 0x403424d8ca11ef1 0x10bc2e884f11ad2 0x3d7419683e314fa) (w 0x50427f8301157a 0x159c01a86b90276 0x8b481a8f1d02d2 0x4cc6d986f10f6e)) (q (w 0x1a545b38537062e 0x2e2c0268ce109b2 0x3de20b4c6f1009a 0x504806849b1fda) (w 0x174427881951ad2 0xcc7c18f5d085e 0x3c741a782051fd2 0x258423a8b490632)))) (q (q (q (w 0x14cc29a8fbd205e 0x33841968169129a 0x1edc11683e30d2a 0x1bc426c804d0602) (w 0x346c141803482d3 0xee20cac4df0266 0x3d6c01441b7836e 0x82a23ac1cd0456)) (q (w 0x12c4352449b9d56 0x6dc10544a38946 0x93c2518035039a 0x1a561f78028836f) (w 0x1764064822d036e 0xfbc1278028836f 0x410c35246f18946 0xd47ca82490f6f))) (q (q (w 0x6dc196903f0de2 0x155c1f185d912ba 0x4cc1ec81950192 0x5a41ea84df0a6e) (w 0x25862588c4a836f 0xd40e682450415 0x3aac004816512c2 0x10b41f585cf0052)) (q (w 0x14dc09980c9036e 0x6de0b483d509be 0x40fc81e847b0f6d 0x11d4191832d1b0a) (w 0x176437880350492 0x9a42ab822d07c6 0x7dc25180348de3 0xa46c28323039a))))) (q (q (q (q (w 0x6dc13486f107d6 0xf640ca80c9045a 0xf5426f85370266 0x385c81541b782d2) (w 0x128c0fb832304de 0x11d410543eb806a 0x9161ec83eb048a 0x1bc601a81912055)) (q (w 0x8842de47b78012 0x1edc33186a512c3 0x914014847b1666 0x240b283d907a6) (w 0x128c1008694848b 0x8b475582448d2b 0x4cc29b80c90b86 0x6dc0b484df07aa))) (q (q (w 0x1edc23d8a228f6f 0x91434a80350cc6 0x14dc09980c9045a 0x170c0b483d509be) (w 0xfac0f04245836e 0x87c23a43eb8012 0xd041ec832307d6 0x6dc2e1824504d2)) (q (w 0x14dc0648133045a 0xf541ec819509be 0xfb42ec41b782d2 0xfae1f18e48848b) (w 0x11d60e690230415 0x91612285cf07d5 0x20d44fd8f1111cd 0xf8c331c8eb0d7a)))) (q (q (q (w 0x15c038876a8d2b 0xa5459985050582 0x137c1f1802903f2 0x7823b5c26907b2) (w 0xc8c3b5802702da 0x24116869504d2 0x1a4406483d907a6 0x5b612285c30b82)) (q (w 0x137c29b83171f35 0x14dc0db816d07aa 0xf541ec819509be 0x734121416d82d2) (w 0x9343938776836f 0x240c5438be88487 0x8b4121424591fa 0xfbc01483ed0bb6))) (q (q (w 0x90e1f78eab0192 0x90a3b5cd850645 0xf5426f853702da 0x3e54820416d82d2) (w 0x4cc2b380350487 0x5a426f83d502da 0x288e5ca85da8f6f 0xd43db83ed0ba6)) (q (w 0x4cc1e9816d0ace 0x5a41ea83d909be 0x1bcc1f78ea882db 0x240c30282448f6f) (w 0x1edc0b6424591fa 0xf5426f85370192 0x8ac2de416d82d2 0x6cc1194a7d844e)))))) (q (q (q (q (q (w 0x3fca543c247076e 0x3c0442a89ad13e6 0x2ed47e849ad97ea 0x28725aacfb51ff6) (w 0xb04170895d1cce 0x2ed62ec8253076e 0x25741608ff51ccd 0x2fa43cc889c9897)) (q (w 0x221c50e860b05b2 0x312c460890911fa 0xb045da85c312ba 0xbbc4cb47999a56) (w 0x17042e789a905b2 0xf8c2ab8d2b0f32 0x2fc407481331a9a 0x65426f8537000e))) (q (q (w 0x5a40b683d507b2 0x1c9c0dc4997845a 0x26b416c829c8373 0x10cc7c0824516aa) (w 0x6e42ed8163085e 0x35342ab800907c6 0x1c5f880e90046 0x3f5c099822d132e)) (q (w 0x14dc0b683d9032a 0x6e60b483d509be 0xf5409990410069 0x159c7ca816909be) (w 0x91c6a349978372 0xfb42ed49a9950e 0x78c0748d4d1352 0x1c29b8bf10046)))) (q (q (q (w 0x4cc2b380350012 0x6e44cb84df07aa 0xf641ea822d032a 0x3fc20dcc16d02d2) (w 0x265e1f1895d0aae 0x14dc0998d4d0de5 0x137c003816d0372 0x391a0b6c16907aa)) (q (w 0x15dc47f41b99a9a 0x137c0b68532935b 0x37aa0b6c16907aa 0x1c946f54a1d95aa) (w 0x159c27f803496ab 0x1c5aa84f089ff 0x137c29b80c902da 0x128a5aac16907aa))) (q (q (w 0x2d54363857104a2 0x14dc06483ef0052 0x137c1ea813309fe 0x2fc227fc16902da) (w 0x36843668537175e 0x2a5e54b88bc96ab 0x2d52187c025061d 0xf540b684ff0e4a)) (q (w 0x8b40b4800709be 0x3aac0db802889ff 0x2fa46308882836f 0x82c112896096ab) (w 0x175c35c83171fb6 0x2fa444c4961839a 0x28d25aac7ff16aa 0x2af42c94bb59f1e))))) (q (q (q (q (w 0x3c2442a87ff1eba 0xf8c7c78f5907c6 0x312e1ec83d30012 0x312a5aacb551091) (w 0x28d2625c3d91666 0x12c462585d10b8e 0x155c26f83e3006a 0xf640ca816d1efa)) (q (w 0xf5426f813309fe 0x20944d44c4b82d2 0xfbc70885d71d56 0x1c74386822b07da) (w 0x159c38e80351d5e 0x13fc0b6822d1896 0xf5426f85370266 0x2ccc5da44ff82d2))) (q (q (w 0xf4c00483e307da 0x1b345d749a987b2 0x14dc7a38bf10d8e 0x312e258867c976b) (w 0x2ed2670c1611f99 0x8b41ea84df000e 0xf541ec819502da 0x35320b6c4ff02d2)) (q (w 0x14dc09986b9062e 0x1e047c744ff8de6 0x14ca5dac5d71fce 0xf541ec84ff02da) (w 0x5a60b4800709be 0x5b613a81d10655 0x13fe0b68d811925 0x8b4026852d1d1e)))) (q (q (q (w 0x1be44854d1b82d2 0x24244dd890c9a8f 0x8b45f083bc9b03 0x3a3c0fb81fb0222) (w 0xa0c68c8035126e 0x346c0b4852b07b2 0x377e39383bc9b43 0x15240fd81f71b42)) (q (w 0x44449b822d1d1e 0xa0c68c80350ad2 0x346c0b4852b07b2 0xfac2e186949b43) (w 0x9a468d83ed1b42 0x8b42968e8f1926 0x3a0a1f5c1690a92 0xfac121c5670486))) (q (q (w 0x1a56755832687d7 0x29541224deb839a 0x9167ae895d1e1e 0x914723cb951d05) (w 0x9162e985db0aae 0xf4c29d83e307d6 0x346c1f68da107b2 0x34021f5c1690a92)) (q (w 0x3ca401984b104ce 0x1e640888c0d0ae2 0x265c2e18f9f1302 0xf4c004855707c6) (w 0x8b412183ed07b2 0xfac68d854b0902 0x9146d081690a92 0x14ec1f183ed0a92)))))))) (q (q (q (q (q (q (q (w 0x346c1ec83d302d2 0xd3c4af42439b42 0x15a47578034848b 0x31942b8434f8ace) (w 0x34645f0869303f6 0x14ac1168915126e 0x172c7478daf1fd2 0xfae0b482430902)) (q (w 0x1c947558c2b1dc1 0x3d241968a968f33 0x5942c182510416 0xfac3cc81e5164e) (w 0x16fc11683e31efe 0x13947f480090b9a 0x12042a48e8f0a96 0x406a1f5c1690486))) (q (q (w 0x90c11683eb0e36 0x1e6627f804c87d7 0x24542fe81d50099 0x1e624afc1690a56) (w 0x1e660b4852d045a 0x23bc47382b51c9d 0x14ec5f1895f11da 0x5a474783eb0aae)) (q (w 0xef436483b692bf 0x7dc2b881110d93 0x8b449b8d1903f6 0x3a3c3cc824307b2) (w 0x40647f3499782d2 0x265c6258f8f1352 0x241ec895f0b8e 0x14a42758e8f0f32)))) (q (q (q (w 0x12040a583eb0486 0x90c7c68f7f02d2 0x257e6f580348f33 0x265e13c82e91659) (w 0x175c4cb82f51659 0x241ec83ed0d72 0x12044af8311000e 0x159c116852d0a52)) (q (w 0x3a3c27282430ad2 0xc461f5879902d2 0x90c188871d069d 0x126a188c799045a) (w 0x14bc27f434f84a2 0x2dec0b2834e87d7 0x409a0b2ceab03aa 0x360c192832301a2))) (q (q (w 0x1204116804d1d56 0x1dda24dc1691d1e 0x94449b8be103f6 0x14a682286dc89ff) (w 0x3c8435e8835139e 0x176427f8f671256 0xf541ec83ed0a72 0x14ec11683e30936)) (q (w 0x152474784d90622 0x9dc528449b82d2 0x5b629c816d1926 0x324a1f5c3eb1e7d) (w 0x13fe35a858d1f22 0x3cb21f5ce8f07d6 0xfac7d2417d82fa 0x126c2e983ed009a))))) (q (q (q (q (w 0x152429d822d07c6 0x14bc34a449b82d2 0x1e6674781d51e7e 0x126e24d83111ead) (w 0x3e9474784ff0f31 0x126c2e983ed009a 0x120429d822d07c6 0x1b2224dc1690a92)) (q (w 0x1a4c0fd80350216 0x245449b82830cb6 0x36bc7f48e8f045a 0xc4429c81690902) (w 0x126c2e587bd09b2 0xee417e882489ff 0x1c941288eab077a 0x9a40fc876a8d27))) (q (q (w 0x1a047a2476b8a0a 0x34c018802f1f2a 0x8b429c84ff0d26 0x1ef4747854b09b2) (w 0x12047f480070b96 0x13fe24d831102d2 0x3a3c1f581d5126d 0x624100823287d7)) (q (w 0x74401a8f1f0646 0x33c00584b304ea 0xfb42e880d10a5e 0x19dc51a816d085a) (w 0xf8c180876b07d6 0x3a3c27584d9045a 0x12040a584ff0a92 0xfae24d831102d2)))) (q (q (q (w 0x34c018867f1fb1 0x1c1ea83d90a72 0x14ec1f183eb009a 0x13fc2a4854b09b2) (w 0xa621f5c31102d2 0x2cbc1f5442d82c2 0xfae188822d0936 0xf8c7d185c30cc5)) (q (w 0x8b474784eb0ed6 0x126e1f581690902 0x323a27fcf3f1fbd 0x34424d84ff07b2) (w 0x3a3c29d83e30a72 0x13641f5831102d2 0x126c297816c8937 0xc4411684d91d1e))) (q (q (w 0x186c39c416d82d2 0x1afc0f58fc5106a 0x34ac16082d911d6 0x6c7cf80b11302) (w 0xfb44ae8fdf0b86 0x14ec1f184e509d6 0x1c069810b0176 0xf5429c80ef1c72)) (q (w 0x377a058c48109be 0x24dc7d181fb03ee 0x34c014810b0162 0x137c1ea853901de) (w 0x8b40b6804d000e 0xfac18881690902 0x14e2058c1690a92 0x137c0b6c035019e)))))) (q (q (q (q (q (w 0x126e067803483d7 0x82a0b6c4d902d9 0x34ec13c81611302 0xfb435c85db049a) (w 0x14e406181130052 0x2426f803503ca 0x12040b6804d000e 0x19cc68b8e6b02d2)) (q (w 0x1c546a785a70b56 0xfac18880b10c7e 0x15dc5f3404d845a 0x8d45aa86dd11fe) (w 0x3d747c7820b0c6e 0x1dac7ed83170642 0xf8c4a58b3312c2 0x171c2df853b045a))) (q (q (w 0x152474784eb0296 0xc4429c83f30012 0x17146d786b90f7a 0x1340b4848109b2) (w 0x19f45da40b187d6 0x5b62df85c70b8a 0x24dc0fd81f70d91 0x52c747822d02da)) (q (w 0xbc0188daf0012 0xfcc00380d30216 0xc4429c80b11c72 0x12042a584d90f7a) (w 0xfac02685c502d2 0x134188822d165e 0x23d454c88fc809b 0xca411481e08163)))) (q (q (q (w 0x115401a41698eda 0x7ee22a800a82db 0x8b63a9878b0479 0x144211ecc931d1d) (w 0xc4627684f500e2 0x333a27fcf53171d 0x101c00545a78cba 0x13d46a884ec880f)) (q (w 0x2532331c4d91d1e 0x14ca33bc0d1047a 0xa2349c53b0886 0x14d429980c9089e) (w 0x3a3c27a473989be 0x1e2e52286fa8ed7 0xf842fc84af0cfd 0x37023ccc4df08b6))) (q (q (w 0x349c473494b84ee 0x1a924aec9af11ca 0x159c72f495f897e 0x7ee0fd8f8892c3) (w 0x3b8a4cbce8f13a9 0x7f419149a984de 0x7740054a358686 0x14dc35b84df0652)) (q (w 0x252c7374a459b66 0x29142f7845b0652 0x3aac4d44a459d56 0x107c23584ba952f) (w 0x5c4081441d883a 0xccc12d83088207 0x1cdc3ee841c883f 0x1364039876a883b))))) (q (q (q (q (w 0xffc1518ba28ed7 0x243e26c890e8547 0x243a597c0870015 0x248c4574b558a16) (w 0x248c4544b8f917e 0x2ed60358cf89747 0x2f0a5f1cedb0571 0x39342994be79c32)) (q (w 0x204c4e78a6b0a76 0x34060aa8dbe999f 0x34664408f27112d 0x12640848d8f1465) (w 0x843e34d1b9a4e 0x11bc0f880e5078e 0x36fc5358a8312ea 0x27ec4e788131b56))) (q (q (w 0x2af420b864714a6 0x17644738abd1a32 0x26bc68d8a98878f 0x20cc0b8817312a6) (w 0x1afc4dd89a11076 0x22247ce889f05a2 0xf1e1e388f711fe 0x346667c850b1731)) (q (w 0xf1a68dc2651955 0xf344b543c78c52 0x99613283071886 0xc1e13382d9056d) (w 0xdcc27c82650fcd 0x5cc0b8802d0f72 0x191c08484991026 0x273c6f242659a4e)))) (q (q (q (w 0x99454c43cd93f6 0x20cc4a989af1526 0x294c55e86bd1076 0x326c693426595fe) (w 0x29ac5418a991be2 0x254c4d78dbf17da 0x20ec41989fb139e 0x1adc667496b906a)) (q (w 0x25ac35e4aff879a 0x33c264dc62b1112 0x7c40728493187a 0x2fb4541897508de) (w 0x21543ff8e4f1b7e 0x1be44298813139e 0x99464d8ace987b 0x125467842658c8e))) (q (q (w 0x25d42b28370892b 0x843a387d7092a 0x2a0c0f8846f01ca 0x204c6df8bed14d6) (w 0x23da24ac9fb139e 0x20d424a87d78c56 0xcf224ac5130d7a 0x1be437e864b168e)) (q (w 0x282c19ec7350f6a 0x2a0c0a9846f01ca 0x273c6df8bed14d6 0x294c3eb827b13f6) (w 0xf1c1328881092a 0x7e4706426591ce 0xf8c56683ea878f 0x1ed62298486892b))))))) (q (q (q (q (q (q (w 0x27ec30d85811c6d 0x7540144581939e 0x2b3623885928faf 0x5c60b8865116ed) (w 0x682328c58b0fe5 0x84437d820f0432 0xc8c06487d6841f 0x361413487d7864a)) (q (w 0x22e419b8b468fe7 0x326e65486f2959f 0x7542fe852f0651 0x3c8c75c4d2b9d1e) (w 0x9a46958367129a 0x3d3269dc5571b0a 0xd9c5da8cf91ffa 0x9445344d8f93aa))) (q (q (w 0x3aac7478d2b02ca 0x7546338f9282cb 0x34ec0b28eb904a2 0x360a534ceab0aae) (w 0xd8c3eb8af995f2 0x3aac53486370df6 0x24ec6e94a698aae 0x160437088b9066e)) (q (w 0x79c47689ef139e 0x155c6c7853b1d1e 0x20ec4a98171106a 0x27be7f386fb0c6e) (w 0xdcc27c8d1b104d 0x1264084802d0f72 0x1bdc0b7859f1596 0x254c0b88a6913de)))) (q (q (q (w 0x15d4132883b1066 0x21fc50586bd009a 0x15d424a8cf886e7 0x3a3c4cb867914b2) (w 0x9942ab83730c46 0xfc42a3848686e7 0x1ee631084530986 0x9943dc837311c9)) (q (w 0xcb451243738bb2 0x14ec74786e103aa 0x57c49b800a93df 0x3c94014882903f2) (w 0x2d1c45480d705b2 0xd8c3f988b917ca 0x20d44fd85810d76 0x20cc4d786fd143e))) (q (q (w 0x33e235dc6bd11da 0x1f5c0b2825712a2 0x22e40aa82d11d56 0x1bf431b8363112a) (w 0x20cc4fe89af0df2 0x1af42c187b9106a 0x1ee41b9804d0d76 0x239443f85d904ca)) (q (w 0x1dac0398f4282cb 0x29121b9ce8f09b2 0x331c43c46bb8192 0x180c2ba86bb111e) (w 0x17641b985831d1e 0x1fcc35d88ba8fe7 0x2eac74783730b06 0x9943dc81650c46))))) (q (q (q (q (w 0x3ae20b2c6290bb2 0x5ac18342659d1e 0x5960b288ea8bb3 0x18ba35dc2770ced) (w 0x265a317c58d04ea 0x2c23dcc0cf1926 0x191c61e86f9158a 0x82a058c8f511fa)) (q (w 0x93c0ea87f382c2 0x56c1a749518692 0x9a47348028869f 0x34742d381ea948b) (w 0xd22d3c58b08b6 0x19de13b86771cb6 0x169c00583431295 0xd3c2ab826503aa))) (q (q (w 0x155c13281d5004e 0x188c132434f82ca 0x1fc21a7c557069e 0x82a2d3c58b08b6) (w 0x2c4a5c15b03a6 0x1ddc29c4a599576 0x162c22d8f2f17c2 0x13641278abb14b2)) (q (w 0x273c55d8ad70a76 0x14ec0b086bd106a 0x22e4579889494b3 0x296435e8835139e) (w 0x155c1a781650a76 0x17d47b98cf894b3 0xd9c12780271b1e 0x33e2534c4d90a66)))) (q (q (q (w 0x1a441df82f91ad2 0x3ff408a810b1296 0x9c02680d30016 0x27541b3824f0046) (w 0x2aec0228cf89577 0x59452c89d514d2 0xd3e2ab834f009a 0x116c1f08ab1180d)) (q (w 0xd3c4764a598b16 0x29a610b8746869f 0x14cc229867919f1 0x155c26c8e8f132e) (w 0x33e21a7c34f009a 0x265c29980eb0f7a 0x5942e784d91d1e 0xd3c5d586230aae))) (q (q (w 0x23944b588e6869f 0x5841348fcc92d7 0x25ac35e4ab1804e 0x7a42ca496b869e) (w 0x5e41b482130c1e 0x1f543bd85e50262 0xfe408487570f0a 0x349c10c8499191a)) (q (w 0x254c4d78a931532 0x20ec41989fb1026 0x234c7ce86bd106a 0x144c4b588f711fe) (w 0x2af40b285cf0332 0x188c4a84131869e 0x4c609888ea83d3 0x374143814f0395)))))) (q (q (q (q (q (w 0x1d545a3878501c6 0x26bc57985190dfa 0x273c4fe87ad0b02 0x96c19988351066) (w 0x86626c84ec8427 0x9bc1bb8eab0fad 0x5942e788c8869f 0x1ef46528baa87f3)) (q (w 0x188c4f743eb87d6 0x1a6c3bb45e59d1e 0x39e424385fd0632 0x33e218cc62108a6) (w 0xbe475583b70156 0x94c18c82190a22 0xfac18cc4d90b9e 0x1af441a89cf0bca))) (q (q (w 0x1be437e863706c6 0x136409881650b9e 0x3242a5853687d7 0x179626c845b14b2) (w 0x9dc6498e8f0631 0xd8c317800b01a2 0x179437c86fd0c6e 0x20ec4fd8953092a)) (q (w 0x23dc2ba86bd106a 0x282c098816507d6 0x160456786e08633 0x3a3c0f3853b139e) (w 0x22e4109889487d7 0x1dc0b58d388427 0x3edc1ff8ab71426 0xd8c50f83eb0bcb)))) (q (q (q (w 0x84a1f5c8e50dfa 0x125418885e5143e 0x1bf41b184d90aea 0x20ec4a9883513f6) (w 0x20ec4a983eb11ca 0x5942e786bd106a 0xc641fc85dd0262 0x9c470242139416)) (q (w 0x84e10988ea8633 0x187455381f10dbd 0x1be461e8fa887d7 0x22b21fcc8cd0c8e) (w 0x25640b583631a72 0x2a6450986fd07ee 0x20cc4a989af146e 0x2adc35e80771076))) (q (q (w 0x2af41fc83fd07fe 0x1ca4269882687f3 0xcf43a3814f04fa 0x29ac54183f701ca) (w 0x26bc51b8a8f07d6 0x20d441989fb139e 0x23c430586bd154e 0x24ac55e83f91196)) (q (w 0x5942e781310426 0x2c448441658a26 0x144c098821302ca 0x22e412d88948163) (w 0x2c631580b08263 0x6ea0b2cabf2061 0xc8a109c2ed02c2 0x1e9c155433d839a))))) (q (q (q (q (w 0x13424343eb901e 0xff612d882687f3 0x3192114c2290649 0x9d419445e5823a) (w 0x2c605888ee8c57 0xa5a34dc50b1b31 0x51a3bbc0f101e6 0xb1c53c492b83ba)) (q (w 0x23a478d88ec92a3 0x39f4747496b8162 0x29663f8826493df 0x29124b5c96b11dd) (w 0x3f5a522c0c91766 0x189c522806718e6 0xd5c37986251252 0x29163018dee80cf))) (q (q (w 0xa5414e826b00cd 0x2614472406786ae 0x29e635e883513f6 0x52414a86b700cd) (w 0x1524379860314f2 0xd5c05885d505da 0x1c414e406792d6 0x110c2ef88e694f3)) (q (w 0xa5441a90131026 0x2da452286bd1456 0xad42a486f30c06 0xd5c1768067157a) (w 0x23ac4b580b10baa 0x18f424a8a0480cf 0x1a1425a8a058aea 0x20ec4fd882312a6)))) (q (q (q (w 0x1af4522c63d106a 0x2a662ba8aa69527 0x254255dc46b0f19 0x8040dd495192b2) (w 0x13647054ac5840a 0x2bce28584ec959f 0x17f25d9c0b111d1 0x131c0dd84a51712)) (q (w 0x2844502816b18fe 0x20d441d89fb12a6 0x153c313824d0d7a 0xbe400a80670a9a) (w 0x2c42ea85d312d6 0x1bcc4b5454f9766 0x180c549454f8a9e 0x17542e980150a9e))) (q (q (w 0x315a2a7cbb30162 0x121c25e867f0d66 0x309c2a68453009a 0xd1c4de835906b6) (w 0x2c42e9896b0a9e 0xd6605885d30a16 0x239c35e86051489 0x2c42ea85d3002a)) (q (w 0x174c28583591766 0x110c54443598162 0x204c4d78d89155e 0x23921adc8351066) (w 0x152410c435986b2 0xd661ac88ea8a9f 0x189e113813d032d 0x29dc502c54912d5))))))))) (q (q (q (q (q (q (q (q (w 0x37cc62b4a4592d6 0x1ed425e867f0d66 0x2914012802708a6 0x25ac05885d3140a) (w 0x71c4b447b5809a 0x13844bc8a110016 0x254c35986b709be 0x20d441d835b1026)) (q (w 0x181455386bd0292 0x2c021adc89b1132 0x1af42ab8833135e 0x23a467c8b9913aa) (w 0x2c402687b5140a 0x20721acc35900ce 0x285c0ab846b091a 0x254c4c28e370d0a))) (q (q (w 0x20d441d89fb1046 0x2ecc35e87b58c7a 0x180c49480d7112a 0x105c4b5806706b2) (w 0xd6a06bc0b10ba6 0x1e443ee435b8aea 0x2844106848d0972 0x7c3438685142e)) (q (w 0x1ed44118953003a 0xd6c47486bd1076 0x180c0cc80d7056a 0x25ac03383590a92) (w 0x2c42ea85d3082e 0x33e200ec8eb11ca 0x32a424184791fae 0x136437786eb069a)))) (q (q (q (w 0x834343401f8a92 0x254c411864116ee 0x2c60378ace80cf 0x194200ec01d11dd) (w 0x15a438840d789be 0xdcc014420d870e 0xd6e011876a86b3 0x6562c5845b0329)) (q (w 0xdce1c7862f0015 0x168a246c2f9077d 0x14b411e44df82ee 0x178424b85e2847b) (w 0xc8c3a381c70fa6 0x11bc19680e503e2 0x2fb4541860b1b7e 0x14c4243449794d6))) (q (q (w 0x22cc1b189508ca3 0x2d4a342ca5d0e22 0x98441c476b8e3e 0x254c41a82cb02e6) (w 0x1e4641989311076 0x1b823dac37d1a2d 0xd23d8c7b1109a 0x199c386481d92c2)) (q (w 0x9841998dac9073 0xe1c1c2881c909b 0x1c7c80e801d0e3e 0x116452c481d803a) (w 0x25a66da884892a3 0x27ec4e78813092d 0xd045f58ede892f 0x27547bd8cf892d7))))) (q (q (q (q (w 0x33e408a8f7a940b 0x11dc29c4a4593aa 0xe4435d800a94b3 0x2f3c6ab8cf88d77) (w 0x2e2421a81ba94ef 0x136402685fd09e6 0x10d421984f29513 0xa5c54482070376)) (q (w 0xe0c1d0839d032e 0x34c002824d0e2a 0x152c7478b1d1ef6 0x175426c89270a72) (w 0x19bc01980310ba6 0x3f4a544c459003a 0x20745444a939442 0x51409d820a9513))) (q (q (w 0x3a3c29c816d0b1e 0xe941ce8a450efe 0x38fa580cabf09b2 0x2c0438a8b538956) (w 0x13640198031157e 0x52472e85e09603 0x241447f8dcb0c72 0x18b429d8e8f0dba)) (q (w 0x204c4e78a451eba 0x29125d9c6bd106a 0x23cc47b8aef0a76 0x2af41d2839d1766) (w 0x152c58e86b89767 0x1c5425585330a72 0x7426c8b011766 0x2a24316804d0062)))) (q (q (q (w 0x3c5c4824a89903a 0x2ece1c28e2a9603 0x2a4a5f0cfc11409 0x14e408583b705da) (w 0x20d44e786e1065a 0x5244f68fd297db 0x17c4005820b13d2 0x252c5f6845b0bea)) (q (w 0x27ec747824d09b2 0x20d44e786e1065a 0x20d44e78b390a76 0x19c401a853b0d7a) (w 0x10d4276494b8e2a 0x82c1d6880b158a 0xa4026815b049a 0x114c2f385f50016))) (q (q (w 0x275467380cd0186 0x19c401a894b06ce 0x10d626c87150c6e 0x2094405c24d076d) (w 0x114c176869b06b2 0x2754299832d112e 0x273c29d86df1c32 0x184435e883515de)) (q (w 0x2ecc21a88f31176 0x17542e98a8909b2 0x1c5221ac01d103a 0x10d447645d39766) (w 0x252e08a8714886b 0x7252ac53b14a9 0x1c522e9ca890ba6 0x3d7452a4b39870e)))))) (q (q (q (q (q (w 0x174c33d802f17c2 0x23b440e84351512 0x174e1768faa886b 0x2a26176815d0539) (w 0x2de0878119016d 0x12ac7ae8a550a65 0x8c471584d90cde 0x207421a870f0e16)) (q (w 0x11644184231803a 0x8c611888ec886b 0x1fc252ac3830e29 0x15f45f94bed88b2) (w 0x22dc6ad88bc97e7 0x19ea603c8bb117e 0x225a33dc031005e 0x11bc5664c3d8aea))) (q (q (w 0x86668c8218959b 0x7462bc71918b5 0x34c29c42318462 0x3196018800708aa) (w 0x117a639cb690de5 0x12ac22f4c8d804a 0x8c611888ea99cf 0x2eb62998bad0a71)) (q (w 0xb341df812510e1 0x254c41d86c30582 0x199451780351766 0x15245b24d178c6e) (w 0x199c7154b6589b2 0x346638789610e16 0x2c3268dc2310e36 0x160c1788aff100e)))) (q (q (q (w 0x173468d88b90c8e 0x8c42e588c90462 0x2bfc4034d1d91ce 0x23ba517ca2f1a4f) (w 0x23944768d1b1a3a 0x362c2c588569a37 0x15bc13390190d72 0xb241f54d1d85be)) (q (w 0xda40b98a8500fa 0xffc2ba88671152 0x160c68e8c2b10fe 0x346c26c8a410b9a) (w 0x232445c82310e4a 0x33d21f5c2310b96 0x33d603882f70a1a 0x203c164807d19dd))) (q (q (w 0x2bb4130817310e6 0x222c68e88b519ea 0x231426c83ff1e56 0x173400d83eb11aa) (w 0x346c1188a410b96 0x1c7452e43eb91ca 0x2bb638e8e2c9483 0x167a68dc857102d)) (q (w 0x64c64c4a27944e 0x3266133802f0702 0xeda695c06b0015 0xa3429c8203104a) (w 0x3cbc22d87990516 0x15bc005858b17be 0x13cc03584ed1d1e 0x175c2848b5509b2))))) (q (q (q (q (w 0x299a3ccc3eb0462 0x18d4104820715ae 0x1e6402683f107da 0x1e661f585d709b2) (w 0x34e615a86391201 0x23a469c88050b3d 0x20943bf86c9046a 0x10e41fa83db0a72)) (q (w 0x2f640058c65098e 0xd6c7ae8abd1302 0x13b42a38b55002e 0x18b402684f300d6) (w 0xfac2eb85090f32 0x8c4178823109b2 0xfac2eb850913fe 0x319420944398462))) (q (q (w 0x10b4747477f81ae 0x10b65da826d00d6 0x13641ad877f14ce 0x1dfe11885d105ea) (w 0xfbc31a84eb1cf9 0x1ef47c1804d0a66 0x13641f5877f0f33 0x1dfe11882f50ba2)) (q (w 0x241c46a8d39145d 0xad451788c8900b 0x2af447388ed100a 0xbd42e883eb0efe) (w 0x1e6215ac2310872 0x139c14e477f89b2 0x3a3c0b08b2d1302 0xad411882f50a8e)))) (q (q (q (w 0x1b1c38747998872 0x1dfc3cc84ed148a 0x10e42e882f5056a 0xad626c823107d6) (w 0x211a21cc4850c69 0x2904118477f8586 0x23a40cd88ee8f33 0x28be47683eb100b)) (q (w 0x18dc5dc89551619 0x1c3c385886d06c6 0x22bc118871d1c22 0xfac46787991136) (w 0x28ba3ccca2f056a 0x2b1269cc2311482 0x21241e08ac314e2 0x14ec7478a21049a))) (q (q (w 0xe1c31b8be11a8a 0xbec387870b0032 0x29c62ba871d1c22 0x1e9c2c983e51611) (w 0x15d4403880f13f6 0x2c267b68be0958b 0x28bc1f58a710bad 0x13b23ccc7990462)) (q (w 0x10442594a71809a 0x12241628ac497c3 0x38a45ce887106c6 0x3844387870b1eba) (w 0x22cc469871d15da 0x230c44f825b1a72 0xfac1188a2f0f32 0xd8c7984799856a))))))) (q (q (q (q (q (q (w 0x1c3c457886d0582 0x1c745208e11165a 0x221444d815504b6 0x28be2ba84d9117e) (w 0x223477d89551ac9 0x2ee24aacb4f10ea 0x21dc42d88490f42 0x25541998b4b0dc6)) (q (w 0xd8c58486370a76 0x2cb4387870b0582 0x15d4118871d1c22 0x184469c8e43169e) (w 0x17447a78509145e 0xfac15a82310f32 0x23fc403893892ab 0x22cc1618aed188e))) (q (q (w 0x36e42ba825b1482 0x230c4828889113e 0x14242e88f4f12aa 0x136415a83eb0f32) (w 0xb3c42f42b58462 0x1ec451445d18586 0xad447247998666 0x13846738538856b)) (q (w 0x217e56987b1800e 0x3ac026892918f5 0x1b1c27889d509da 0xad426c8a810a92) (w 0x201447242318462 0x1b42402c8ed056b 0x3d408f46d185be 0xa0c6a585fe9273)))) (q (q (q (w 0x28a62698a8a92ab 0x1aa63548bbf0989 0x22aa517c4790c61 0x2af43f34a8b956a) (w 0x2b1601c81ca956b 0x313a584c2f91c49 0x42c7bb4bbf8412 0x313e18b8f6a988f)) (q (w 0x39ca232c46519e1 0x12b42074cf18066 0x34ee16c8f8a9a73 0x3522604c58d1811) (w 0x99c6ca4d49874e 0x356e26c8e789aaf 0x3a5a552c5891549 0x4743834d6589ba))) (q (q (w 0x363e79783668e0f 0x84a6cac25b2009 0x19c41b94213849a 0x2c62a580b086e7) (w 0x39ea420c25b1081 0x15f43244da18012 0x2cde13a8b368c93 0x31ea6d5c11d1ce9)) (q (w 0x3e1c2034c7b89d6 0x36b613d8e20880f 0x1b25d2c2691749 0x9c743406d8046) (w 0x1ba63748ec09b6b 0x3cda3d9c02f0f65 0x9a40b44dc18b12 0x8662a4821882d3))))) (q (q (q (q (w 0x19da5c4cb891c95 0x1adc79c467781a2 0x377e7a384ec9ba7 0x1b21a5c34b1aad) (w 0x1ba45c5406d86aa 0x1ece08e87b28dd3 0x377a5c4cb8902cd 0x55c4c24d5789b2)) (q (w 0x80435241578c2a 0xe1438d88388403 0xbf42878c7c8c2b 0x1a9c23f86a08a1f) (w 0x1a86308890688ff 0x3462352c2611d41 0x15d4352471b8e3e 0x20e663688b28d4b))) (q (q (w 0x18ba636c58b1ba1 0x1bf437c83630c6e 0x346622d860098fb 0x19c40ed83730b16) (w 0x1aec22d81ea86e7 0x23446e8c02f0ad2 0x3446834ddf819e 0x377a1b9c37304ee)) (q (w 0x2afc0904d078722 0x379651888fe9bbf 0xada702c07f1bf5 0x324c0f04e0b84de) (w 0xa406481689c1b 0x15a435d41699b0a 0x18d421c89648d77 0x3886683803492cb)))) (q (q (q (w 0x216031808500a9 0x2534712c7390015 0x38b61e688529c53 0x390e22c8f870a6d) (w 0x1534326c64d0dd1 0xdf438e8347169a 0x276639289d89c93 0x4a23b2c7650dc1)) (q (w 0x392e1df83b901e6 0x38d613783891c69 0x391629c8e450a69 0x10fc21e847b098d) (w 0x20264048848887b 0x2262202c2750809 0x8a41944e4d8c16 0x393e0c181c28453))) (q (q (w 0x1ba45a64e5b8492 0x5cc39d46e98e42 0x1cee47b88891166 0x397601280230c69) (w 0x392e125837f1c95 0x225c4508e57113d 0x397e1be870e9caf 0x20e645a88391155)) (q (w 0x399e434819b10d9 0x3632734c0190389 0x7347124d8d85f6 0x59a712c94d03ae) (w 0x2e0437e4e73840e 0x267e13b899e9ceb 0x308a73cc6370f15 0x113c2434c2384b2)))))) (q (q (q (q (q (w 0x3a1e2be85e09cf7 0x17f2733ce6710e1 0x38d274bce991756 0x12bc2dc4e9b85d2) (w 0x129c2d94ea18b6a 0x388c2d94ea98956 0x4f481c4eaf8b72 0x23ba0c5c5b50316)) (q (w 0x1c845a64eb798e2 0x3b0639089da9d73 0x16d2490c40d1241 0x25fe7578a0912fe) (w 0x2a9252cca591541 0xcc2550c4ab094e 0x29644a64aa585fa 0x116c4184a5981a2))) (q (q (w 0x188c2fd4edf8016 0x2ee44394ee183aa 0x16d25dcc8a1116a 0xcaa771c2250442) (w 0x113c34a4e0d9c1a 0x2ba437c4eef8a62 0x2986530803495d3 0xbc00582771c19)) (q (w 0x258e4b18db29e03 0x16ca784c7251349 0x39aa787c673081a 0x10245ed4f11871e) (w 0x62a78bc6750016 0x9d401a8f610cea 0xbdc198418b8b12 0x103c33a8c0a8663)))) (q (q (q (w 0x3192605c009006a 0x3be29c853301de 0x3aba78dc66d0c01 0x3b7278fcea907b6) (w 0x3aba790c18705d2 0x19b46bf4f23881e 0x1c742b48d789aff 0x185630a80349e4f)) (q (w 0xb2403e8e131509 0x1f2a709c3ff02e6 0x18523e5c38305ca 0x1856793871d12c2) (w 0xfb428489ff1dd1 0x27ec51e49619c22 0x22a45658895100e 0x2af47ae887f11ca))) (q (q (w 0x273413c8e491e57 0x1c3431b89610bae 0x1c7401a83850016 0x136435c86151e4e) (w 0xefc0798c0c92c3 0xe146c682470e1e 0xd46c6c2fb0e3a 0x25867938e1112c2)) (q (w 0xb943868bdd1d39 0x3c9c38e8a410706 0x25845a880349d3b 0x3c9c708871d1d3a) (w 0x115465c8e3e92c3 0x13644b085670016 0x159c4ef49619e4e 0x3cb65a8803513bf))))) (q (q (q (q (w 0x13d42798d451609 0x2c14316804c960b 0x18dc7954b0589b2 0x3cbe1c2870d1b1a) (w 0x27a430a8e11006a 0x3cb413b8a810242 0x3c9c4b086b900a2 0x1ec2798c4d90e3a)) (q (w 0x159c65a870b0a8e 0x25840288f2d1e62 0x136435c8f270e3a 0xd42b38e3092c3) (w 0x38447974e3196a2 0x2a0413582710c2a 0x38c426c86b904ea 0x38c638e8f2712c2))) (q (q (w 0x159c5a9cb530e15 0x1413a8e31006a 0x1c7426c86b912c2 0x2f4e5e989619e4e) (w 0x316e38e8e4918b5 0x38c62eb89cd1e55 0x142421e8a1d1609 0x18dc1128dc71c62)) (q (w 0xe146c6870d002e 0x384438e8e9d006a 0x258462d86151e4e 0x32e45a9461597a6) (w 0x1c7426c86150ace 0x2d4455f46159e4e 0x2584793871d006a 0x1e6445c4a1d8c2a)))) (q (q (q (w 0x21c23cccb4f112a 0x222446988b31c26 0x14ec05d879911ee 0x14e45a782fb0a12) (w 0x27344e586cf1f12 0x1c2c11883630956 0x159c65c8a5d0e1e 0x15cc30a8005143a)) (q (w 0x384438e84d912c2 0x3c9c01a461598b6 0x1e6638e86151aea 0x18543cc85671419) (w 0x38ec67c46158e3a 0x35a427a479989b2 0x152400f86ef194e 0x35a4193496189b2))) (q (q (w 0x153e653854e943b 0x323255fcda90099 0x13d47eb807507be 0x143465f4b0589b2) (w 0x1ef46d4860096a3 0x2f4e3de85fd16a7 0x139c35a858b1335 0x316e26c852d1056)) (q (w 0xbdc487804d0da9 0x1c417b89ef0a1a 0xbde28684d91b32 0x8ca487c06509e5) (w 0x2f7a4f7c1cf0482 0x3236003800904f2 0x277a653c3cd100d 0x1aec005803501a2)))))))) (q (q (q (q (q (q (w 0xc46e849df86e6 0x159c33789509973 0x13644ef80350b16 0x3e424efccb906e6) (w 0x11644a885390b16 0x32e626c85670cde 0x2a65fc6031c6d 0x13cc41580650b16)) (q (w 0x10f26b4c4d909da 0x9c478e443d9946 0x25b632f896c9947 0x2f6a6c6c5870d71) (w 0x391429c8d9987b6 0xca26e8c715022a 0x9a4282834903f2 0x18b40268eae9c63))) (q (q (w 0x38ee2a385491b5e 0x39262c38f0f03d5 0x3a762b385691e45 0x117c72280251c71) (w 0x55444e4e39975a 0x1ffc4f98595183e 0x1a540e68e829e1f 0xdf474785470a5a)) (q (w 0x14dc62783b69e3b 0x161c78f86b91dc6 0x2ac0328e830016 0x33e42768511015e) (w 0x313e30a84d90ad2 0xdf42b385690316 0x1c645a64f1d9e3a 0x227c6dc82849e47)))) (q (q (q (w 0x23f430589089e4f 0x2c660928b189e57 0x3cb658c85111dd1 0x324c0fb83db1b42) (w 0x33c34a8e450a72 0x3a3c2a38343006a 0x2d0c3398a591e22 0xdf426c8f1d0c2a)) (q (w 0x296424d853494b3 0x13645a186731e22 0x126c4924a599e3a 0x2d0c339837d14b2) (w 0x7ea52ccf1d1e22 0x2d920fdcea90b12 0x1ee401a4b658e32 0x34541c6826f0ce6))) (q (q (w 0x1ee678e8a591e22 0x15dc5358f0f1091 0x23f448488871e56 0x161c71d903694b3) (w 0x2d9c0c58fa11d5e 0x62e3dc85670ad2 0x3c447c187bd1c91 0x2c0688d5a9b43)) (q (w 0x197c7578bdb1b5e 0x15a40c58a611f42 0x1ee43de8da10ace 0x14b46f5418b89b2) (w 0xa23dcce8f0a8e 0x121c755824708ea 0x14dc0648d770c5a 0x2fec2c38b9507b6))))) (q (q (q (q (w 0x1ee40c585db0cea 0x11d630a84d9071e 0x1e64530cdbb09d9 0x1ee423a800b01a2) (w 0x159c60584d9071e 0x11d674186150ad2 0x11d47d38abf1c8d 0x159c0c586150bb6)) (q (w 0x3aac1268f2c88eb 0x33c706899704d2 0x7ac01a844f0722 0x1c00485871242) (w 0x11d4788861509b2 0x19cc24d8e448f33 0x3c4426c87991686 0x62c30a85db08ea))) (q (q (w 0x1ef4556862c8937 0x62c26c849b009a 0x1c1c6af447588ea 0x248401a449b88ea) (w 0x1ac71847998b0e 0x11d424d87b48f73 0x3d7c31f418b8316 0x19a41b98e8312a2)) (q (w 0x33ea0c5c18b0b0a 0x34e41e983db1fae 0xe14543447589b2 0x8c07481e30937) (w 0x1c29b80d31a9a 0x176c5ca840f07b6 0x159c2b48c0b09b2 0x78e0c586150cea)))) (q (q (q (w 0x355c0058dbb19f1 0x18540f18587157e 0x159c2b48c0b0316 0x181450c86bc83c7) (w 0x15a40f180348f6b 0x3efc47541e38ace 0x254629d85491eba 0x227a0f1c61503c6)) (q (w 0x286647f88891616 0x2864543cf851171 0x1af441a89fb139e 0x375c44e4a199eba) (w 0x23f448488871182 0x3c641db82c11432 0x35340c28f5d01d2 0xc442da8cfb01a6))) (q (q (w 0x25f47718fd70a6e 0x1c7418f1f07a6 0x136474e8eaf12fe 0x18542b485670316) (w 0x1dfc44e40d383c6 0x242444388c11162 0x3fdc78c8f410eff 0xf8c63d84f10a22)) (q (w 0x28240c2818f189e 0x2c6bb85bb1eba 0x161c2078e830cea 0x62c26c80d30ae6) (w 0x18542b385691816 0x34e30a895103c6 0x34c0f1c71f1ae9 0xe1473540d39d06)))))) (q (q (q (q (q (w 0x28660698b6492fb 0x204c47385770bbd 0x1af44754aad906a 0x1c52556cf5d155a) (w 0x28645568637148a 0x1ef422186150316 0x286626c80d30a66 0x2afe4828d8911fd)) (q (w 0x2d0430a89511431 0x6ac10540d381a6 0x37420d5c24d076e 0x3b644764a198062) (w 0x313e35e8835139e 0x3b7a511ca231d5d 0x11d4003845b061e 0x185426c8a23081e))) (q (q (w 0x19a44158e830316 0x15a460580d30b0a 0x62e74181e30ace 0x25f40f1c1150069) (w 0x18fc26c89270a6a 0x2fb44be8e2a861f 0x19a431f85851d1e 0x34c0c5830f08eb)) (q (w 0x62e0668e4481a7 0xc3e44f8cc71111 0x1a540e68a770051 0x13641f08531089e) (w 0x1ae40b28e6e9447 0x302e5bf830e94ef 0x288c53b4cfb983a 0x136406985670826)))) (q (q (q (w 0x1caa511ce830c2a 0x1edc30188eb157a 0x34c26c86b91cde 0x2d9c6d983e30c2a) (w 0x29de5118ef90192 0x34e67ae872b11d5 0x2af451183e314ee 0x288e383861501a6)) (q (w 0xcb40db86510649 0xb1c1428ef70292 0x27f44a98bc304b2 0x229435e88351076) (w 0xae4791862d11d6 0x144405380af00de 0xc4467c84ed00ae 0x18543838bfb09b2))) (q (q (w 0x34c5118e830d6a 0x2bc6d4899c815f 0x1cac81f41b79446 0xc8c19681b71eba) (w 0xf8c1ec858f03ae 0x288c35a8e83015e 0x18540698707157a 0x315c057c61512a2)) (q (w 0x254c5f38b9c836f 0x301c41a883b139e 0x6dc7ae88eb0d7a 0x185406984d90622) (w 0x31cc5f841b7815e 0x34e21eccad31a9a 0xf8c77c83d9157a 0x15a40698615036e))))) (q (q (q (w 0x2be30a8951015e 0xd40eb8f610645 0x81c35141b784ea 0x11fa0ebc24f038a) (w 0xd4333871f0496 0x34c30a83d9903a 0x2be05785690ace 0x2ab2328cded0d79)) (q (w 0x110c30a87150c6e 0xe1438984d90a66 0x4082333c0af16ca 0x2c13a80350896) (w 0x253406480cf02da 0x38645ce470786fa 0x20ec6b389cf12a6 0x3d7435e8aad106a))) (q (q (w 0x110c30a8311180e 0x14d43338b650e0e 0x34c05784d90a66 0x136405785330f7a) (w 0xdf475d87108ccf 0x2bc29a80cf0e3e 0x234a383c66709b2 0x1c7c3874711961a)) (q (w 0x207408a8a04903b 0x1ef426c80af0a6a 0x136405785330e0e 0x1b745ce46678cce) (w 0x20d441d89cf12a6 0x383cf5d0d7a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,222655534088210),(8,213310087823369),(14,1144050660432199899),(15,140754468692149),(16,224855228514332),(22,222656339492894),(30,104575551794423932041486355),(37,106663500800151),(38,129758010237125),(39,15167840403),(46,92367500042293),(47,93091900048575592447320089),(51,1914091971288031279),(54,99517077889177),(65,93696436758871651297673241),(66,63475284052850869712134291),(83,990907379897016471),(87,1148546562806997192),(88,120410013409433),(91,7969853728537095381128),(105,140203236483272),(107,1058466322244468931),(108,71939609590682877617750162),(115,131949919068267),(119,67103463608385938738667706),(129,89464310964519309100261384),(131,115463853326510728799469599),(144,124259512279187),(150,195720317820963),(152,12483723315),(153,990912328639266975),(161,819738703185780789),(165,128106796474565),(168,209465488687166),(171,1603343596663513133),(172,22971509232241996432949276),(178,1053968770736283795),(180,70730241040197231972810914),(182,986399931912011934),(183,1612349146650714147),(184,1612358492499599401),(187,31132717844420014532444178),(190,68310876637341842926805155),(197,579423041849166354041235824787),(202,1062978719441445059),(205,69827377897575),(207,693263348769253145902856716308),(210,14027415752),(213,584365129455886172558342807712),(219,9408767322481753350302),(220,56221729135165843711418514),(229,6369414459848786694579663816376346),(235,596759038582046463027678879880),(236,1058459173606678686),(241,113262516879515),(244,8892389092256921264297),(245,67103463590368790980288686),(247,418884248469340188),(253,631419546256468263072937107602),(256,77380144857966262831521965),(262,1153061708313092255),(263,115463336817676664395079716),(264,10920972421984172711972),(265,815246651652620424),(267,208915598319661),(268,9335038900129500659867),(276,846779546229661850),(278,4132421980222996709406),(279,1076460377775333538),(280,1049465171914481850),(286,8228243272801384358066),(289,9150648038180068745413),(290,9334908288042316177562),(302,229253677752355),(306,1058467972921122988),(321,1062978719843958959),(324,1720444882751307807),(337,108211478923908317228556343),(342,11437553315291882373142),(343,860287045637144723),(344,6752323574330410852500),(345,824258248618221716),(346,139654084739197),(379,136903895982233),(387,104465887043750),(391,76168968220261088685293666),(392,9150575967940103405749),(396,855785096552456355),(407,72544109439017634902868104),(408,1121523314298626201),(412,1711436585461260333),(414,7010609527555859275949),(415,4575134837390646280220),(421,102816619602077),(423,1058466322647048375),(424,139101912670395),(428,8597169138830721589420),(429,120409678061725),(430,9335002860335821774996),(434,1765453939111059511),(435,1058467972988494019),(437,1720444884227678255),(439,1720444884227645487),(440,1751970081485447198),(441,1148547112294113455),(442,4169464116846073954334),(465,128656485163167),(483,11476992165),(485,1878046129221296178),(486,15385413319322950934635),(487,12765570287405265166362),(488,229254751805490),(492,631424382328726639060033536158),(501,76171219015830337924849850),(507,188022797180995),(508,71335220530913798463791306),(509,1540300897052647497),(510,1860040527677186101),(514,129206710657187),(515,68312389414486470093455506),(526,812122518572179546708199587848),(527,11585118262331840045098),(534,8080556710978966069395),(538,623994324130717185557332091084),(540,1135039063399309484),(542,594281345040995345132806512776),(562,1486237360290619461),(570,9408897950512796377307),(575,77380144857964063674138800),(582,9445588746436856774809),(583,1657386792527847503),(586,13135131245652913725538),(587,8458334314571694157400370884395098),(589,631421359718840521931722399904),(593,9445818463006825767088),(603,1477242805352472646),(618,218259165700130),(623,7261357683376951388031920141221906),(638,11437355163505415086118),(639,71335294344894647226482863),(642,918837140468826260),(647,136905372541081),(652,208915598368813),(655,20771418766623103065175181218470658098),(660,208922913775708),(672,1711436585461309493),(673,11437553315291949621270),(679,1153060609539662040),(693,17047478490),(695,129206710608035),(704,229256563843149),(705,139650057699387),(723,1071985918628880557),(724,815249400431673492),(731,8892389116999288537254),(744,819738698890780713),(745,918833841732657300),(748,104465887043623),(754,1153044112771252383),(772,13577312605488443662409),(778,17114800347),(780,14021182889409192509485),(787,126456052408487),(788,2072817),(789,846779545692692634),(790,138554573168874),(791,1071985916682657955),(793,138554371817629),(799,1148547113099706558),(804,1612347497383321641),(806,633901773859679282431595610299),(808,66527702081604),(809,33854018603831621241389086),(817,66196105097823073110032530),(819,9408893440865653555321),(827,549711573879893098299791671443),(828,112161730027669),(829,1080995317913796767),(831,628946084214071732561583390922),(834,28319449065801545728946136316160705773399011926055),(841,999919527893114955),(842,918838790138970266),(845,990907380232790169),(846,8523224525002509721750),(848,1144046255204180077),(850,3800452662634016628791),(852,77380144848956864285180080),(856,235302065684530),(861,9408825872575444041887),(868,9187527991886756577440),(872,1153058409375260853),(876,1121528813937426585),(884,1139547607674609832),(888,571996610686721521227194974366),(895,1720444884227842110),(899,76171182126845788655919196),(904,13209003773841621500007),(905,140203907596463),(909,140203907596507),(913,71938096822548198619160739),(916,213859441066002),(917,66527702040644),(918,216058464321554),(919,26374594578),(920,218257487577106),(921,229255355711538),(922,220457182003228),(923,224855362748446),(924,8191345281054673428652),(925,628949710917721055763960397918),(926,3481897),(927,3547433),(928,1085496718383702214),(930,3252489),(931,213310356422684),(932,67103500542408131668770968),(933,217708402933788),(934,17047380063),(935,222656205258780),(936,233103042428978),(937,213860246470686),(938,1765480878152605755),(939,217708537167902),(940,231453774987314),(941,3514711),(942,8892186430823445373088),(944,129206710624419),(945,23576045938027306682605586),(946,37782326334113491792052244),(947,3449113),(948,3514649),(949,17114734767),(950,855787295844245658),(952,3137883),(953,881445951957044213214049804316),(955,828761849185181853),(957,3252519),(959,623996740063656315077446795377),(960,1121500773102297238),(961,544992184458739750),(962,3219755),(965,4686036005156035461182),(966,2804125800877313556508),(968,113945723074669279076343849),(970,4464364296557258154004),(971,3449141),(972,69823546702512806597869726),(973,3547445),(974,2924855),(976,3449143),(978,113811936993429),(979,3547447),(981,3383611),(982,3416379),(983,11363460092572981239833),(984,72241951798120116749811859),(985,8634080632029593223327),(986,544997684701651024),(987,76473265944728319213133980),(988,7527113854721228750995),(989,139100771770522),(990,13624737989),(991,3416411),(993,990910679371833544),(994,3252549),(996,1711436585461309485),(997,77078208514909848531697814),(999,3449161),(1000,3481929),(1001,3187019),(1002,3219787),(1003,71032472495102539003814066),(1004,100617059377302),(1007,1860038328653897753),(1009,231453506551830),(1010,1544791303614152742),(1011,229254751731762),(1013,3219805),(1014,881445952768691939758376714258),(1016,1071985919098699949),(1017,71333560148283137287602345),(1018,1878217104151691282),(1019,1860047126156525638),(1020,136904701452472),(1022,544994935116857380),(1023,3449189),(1024,3481957),(1026,139654890127590),(1028,1715931938080702502),(1029,7010609525906256240800),(1032,631420150387336677060953809086),(1033,3416427),(1035,6789217068525479542932),(1037,38085258972482823352860702),(1038,140203907596478),(1040,15385070979222629425188),(1041,3481969),(1042,10805797016),(1043,227055728476210),(1044,101167217836179),(1045,8781708649257959661787),(1046,15385066499264246931511),(1047,11363757331797856657449),(1048,76171182144862937689981130),(1051,130300517490780),(1052,9372081028507381448758),(1055,3615985221895981555737),(1056,4612172439626495467540),(1058,1720444884228071486),(1059,4612194957624632320041),(1062,37782916823580283876319273),(1063,4686036006805437120574),(1064,614090803816416128959495078054),(1067,106663500767381),(1068,1878060973500547109),(1071,72241951834150564043260051),(1128,1058450378587398298),(1159,972892981387534483),(1160,8523301092793580413097),(1161,65288746528717261354745992),(1162,1071986469458452675),(1163,544994384287301682),(1164,1607853793696243765),(1165,1720444884227596335),(1166,215509513912350),(1167,2877989338365145890834),(1168,69823804997469932564807875),(1169,1720444884026351671),(1170,104466155479194),(1171,9408897944465281007823),(1172,139104127639708),(1173,71032730672951778725888163),(1174,2761035),(1175,2941049),(1176,3383607),(1177,3088695),(1178,2804202360970796040210),(1179,1062978719374139562),(1180,67103537305263849730162838),(1181,216059135492124),(1182,7748766872050261587590893558546460),(1183,8781708649255677542556),(1184,1139541013624758459),(1185,855784546461098150),(1186,129208120131762),(1187,93695551328666912121307177),(1188,11437260579666835947545),(1189,1148548761762652315),(1190,999920078253678739),(1191,544759813722670512407171031194),(1193,3481959),(1194,8707921672961711882405),(1195,272377942098479829593042075689),(1196,3800380596242677555223),(1197,4464382312605236477972),(1198,1860115304400543806),(1199,77380144857966262764544176),(1200,9445872513348910907538),(1201,77380587498749892517912723),(1202,76171182140350540895584410),(1203,128658296414319),(1204,1715931938080702534),(1205,77379480558979887326953628),(1206,1148554810352263390),(1207,16040845503),(1208,3383659),(1209,3121515),(1210,1630371791967707210),(1211,1085496718316355754),(1212,1630365194897940522),(1213,1071985917487964323),(1214,140203236507823),(1215,8560329705973794463902),(1216,13691756725),(1217,76170997623371307947630762),(1218,195720318345252),(1219,3383655),(1220,9298240007917838835907),(1221,140754468831413),(1222,140204713017525),(1223,1121496924677259414),(1224,188023401308239),(1225,136905372795061),(1226,3137879),(1227,122060488933530),(1228,4464440851153048338457),(1229,63475763668198435427893396),(1230,140204713017564),(1231,986392784549527699),(1232,544996034964029478),(1233,11363613216609780801565),(1234,140754200363191),(1235,139104932921527),(1236,103366643867802),(1237,4464621033075992297528),(1238,138554169589859),(1239,3383679),(1240,4686017981958144327735),(1241,572023680512016440),(1242,4686017992406457630776),(1243,139104932790456),(1244,1040432131384615062),(1245,572023680512278584),(1246,16980213949),(1247,209465488818238),(1248,9445818436615727816864),(1249,20871847992),(1250,104465887043734),(1251,34156102471260893316816937),(1252,140200283381914),(1253,140204444549304),(1254,140754200363189),(1255,3416445),(1256,207266331320380),(1257,563016480049299512),(1258,122060556427418),(1259,1153061708514517182),(1260,16712081577),(1261,140754200354985),(1262,990910679371849923),(1263,1148547112294113442),(1264,102816686727318),(1265,9445818437715239444640),(1266,1720444884227965007),(1267,227057674633295),(1268,15168086163),(1269,9482482240632663720090),(1270,1603350194404778020),(1271,71939757092565227463319718),(1272,25569468472),(1273,3449209),(1274,1153058409979510985),(1275,4464440851152175808532),(1276,3121273),(1277,3416421),(1278,3416373),(1279,140204444418229),(1280,210015244394575),(1281,1153058408301519029),(1282,8191345281054740529310),(1283,1153058409979633880),(1284,113262516822174),(1285,3137657),(1286,1153061707843354831),(1287,8781695141208057634985),(1288,1612358493171146790),(1289,196819494158374),(1290,196819964190790),(1291,1612358493171146822),(1292,5172603779120596576276983425155231),(1293,140200014946454),(1294,470473738852105051520273391762),(1295,1720444883556876367),(1296,208915598811228),(1298,71939794188723605458084010),(1299,33249260510078235318992904),(1300,26106028066),(1301,102816686710948),(1302,4169446090902021226537),(1303,1080994218401947820),(1304,1612349146919657545),(1305,2877975834164675854366),(1306,1067457577842262189),(1307,3383639),(1308,3449175),(1309,4685981958111276712009),(1310,1603340847884443689),(1311,71939646596776409353797790),(1312,140204444467383),(1313,1139539913106489500),(1314,8191345281054740570298),(1315,231454378967090),(1316,828762948695810071),(1317,77380440014875341092094105),(1318,71939757254709658328064167),(1319,7748648061243099940566988172492855),(1320,111613651992722),(1321,3407993),(1322,140203706269879),(1323,8560118007651766665352),(1324,623996741834543746153563750492),(1325,1139511872942653588),(1326,140754602934455),(1327,8781695141208057569443),(1328,74961518329365327099633811),(1329,70126220762173494508462216),(1330,8560329682332281020552),(1331,1058461374173585554),(1332,14316384837781590286364),(1333,208915598762076),(1334,1540287703718445129),(1335,8781690634857973596329),(1336,8707912662465063354578),(1337,8154438265065002385572),(1338,140203907727543),(1340,846777897163456665),(1341,1540276157235519513),(1342,1040455772025512107),(1343,13135225826743652696132),(1344,1153060609539662010),(1345,208915598762044),(1346,13208332681418425950249),(1347,1711470125062791276),(1348,846776247090700436),(1349,103371643899063402742136914),(1350,180324806451208),(1351,1603350193397932105),(1352,9445579743086698168480),(1353,14020606462196490149980),(1354,1121499673590669476),(1355,112162736890010),(1356,66527702081572),(1357,486442641329111076),(1358,1022421581367271574),(1359,8634112169872106864802),(1360,1040445327000658083),(1361,195720318378020),(1362,136904701452441),(1363,66527702040612),(1364,1153058409375244457),(1365,140754602934383),(1367,1720444884228071518),(1368,102816485318825),(1369,846777347407757476),(1370,1878129702909657138),(1371,544992186069491734),(1372,990907379897049243),(1373,24483293718580086167633948),(1374,15705358435),(1375,109417084915129651676692554),(1376,1071986469458731210),(1377,3449191),(1378,52178243255081260601996605983754985491),(1379,3137847),(1380,4868347812307238553694265598763058),(1381,13208364209366475661353),(1382,195719647174733),(1383,990912328034885780),(1384,72241988714110318246510746),(1385,128658296758419),(1386,1153025970023932053),(1387,103366241058963),(1388,140754602672239),(1389,140754603065407),(1390,855787295844262058),(1391,4169446102448839639090),(1392,572023680713678942),(1393,563016481123303480),(1394,209465488818270),(1395,4686036005156035477596),(1396,4686036005155095937084),(1397,7969822201690503454856),(1398,140204444573918),(1399,68727597834332),(1400,563016481458847800),(1401,990907380232913049),(1402,1540282755714572313),(1403,3615985221896719786039),(1404,8707921670763829485747),(1405,114856808354486429422420027),(1406,140204712902839),(1407,1032509096227498427315477397611),(1408,9298240005711365873700),(1409,4058747620860099182665),(1410,38884523528448631786755180604133933202),(1411,1540287702913064982),(1412,8560194570494699405465),(1413,1603343596931948585),(1414,196819964190793),(1415,13624737991),(1416,121504424468593),(1417,9187559540726466937017),(1418,68312057278507104712540306),(1419,207266465562715),(1420,7010609521507941212313),(1421,1153061708111864030),(1422,837767947586076827),(1423,71032767728592055201939643),(1424,1657393389933281360),(1425,140203907727582),(1426,846777897163571347),(1427,136905372663989),(1428,140204444598494),(1429,136905372786904),(1430,140204444418232),(1431,873798943896707223),(1432,188574767890526),(1433,124258908332215),(1434,4612194985665668808784),(1435,68311909709049317496742046),(1436,140203706269855),(1437,1148557009912447198),(1438,11363464597822077575204),(1439,140203706269759),(1440,140203907670238),(1441,140203706269883),(1442,441404446032314418),(1443,38386272807148185243189276),(1444,128656686538949),(1445,32644797429120939409686569),(1446,140754468700347),(1447,102266796671027),(1448,140754199847065),(1449,8781717661403473027242),(1450,986398832467550361),(1451,1153058409979224233),(1452,100617260621977),(1453,1157529020365422758),(1454,1540282755110805583),(1455,16980353196),(1456,72846488539929276753395888),(1457,210015244181535),(1458,140204712902875),(1459,128657827389637),(1460,131957302050973),(1461,1040435979809480854),(1462,11585127268431583174682),(1463,8523251547150365376681),(1464,13135541006139197554724),(1465,4612172441275964235802),(1466,4612194985665668546608),(1467,196819964190758),(1468,1139515171880214698),(1469,1058450378654703779),(1470,8670825501939333439642),(1471,563016481123041336),(1472,210564866211900),(1473,1724930339832782873),(1474,855787295844130979),(1475,13577312606038266601520),(1476,8781505961982738923685),(1477,139104932954299),(1478,855786745484361789),(1479,115461271048122061541998702),(1480,11437233557518980358191),(1481,1477288985042165830),(1482,9408879933363896836265),(1483,188025011920966),(1484,98966449619093),(1485,13909417057456738754619),(1487,11437481256048577101871),(1488,1711436584051974173),(1489,1720475121737383995),(1490,71637488735172821102379162),(1491,8781713157805590569165),(1492,8670825501939333480621),(1493,132507057873052),(1494,8191340772507713486999),(1495,1153025970560802971),(1496,3088747),(1497,17114448063),(1498,990912327699570835),(1499,65289410679062857379946644),(1500,93701122785877303921459262),(1501,9408897943914786971846),(1502,115460667695267),(1503,15906611389),(1504,210015244476478),(1506,71032583247640517277892755),(1507,65289410679062857581273238),(1508,127006143865001),(1509,136901748498596),(1510,1612350796187099209),(1511,118761350267037),(1512,9298140916629731115204),(1513,1071985917353828522),(1514,762626076966171254961583095862),(1515,13873095594086592053374),(1516,945859288190328995),(1517,1071984270166769859),(1518,122605748281490),(1519,15772180658),(1520,589328980125760083292073820354),(1521,927842690590458006),(1522,1720444882952609847),(1524,195720318378052),(1525,12550840473),(1526,8781708649257691111597),(1527,13135225823437870047300),(1528,1004404981955256466),(1529,13355951675504417628234),(1530,115461271264297046370148446),(1531,1144042956669296749),(1532,126458804101314),(1534,122607761555607),(1535,8338932739496235008195),(1536,8892402627248079315142),(1537,71939757146614470708412578),(1538,8670987650768714547362),(1539,72544183289042124493758522),(1540,8892402629444485013660),(1541,623976187660365320563546619960),(1542,122606352302232),(1543,1053942376752324662),(1544,819747501359702073),(1545,1540282754305286169),(1546,101167217918109),(1547,8781713157803979694253),(1548,11437553315291949621286),(1549,17047437407),(1550,819754099503210553),(1551,1693453527530406009),(1552,66527366365234),(1553,1724932538856038453),(1554,188574633656412),(1555,139104127639741),(1556,140754468823260),(1557,17181909145),(1558,1878054926186668085),(1559,17181941995),(1560,8781690634857772146863),(1561,8560329705973391835302),(1562,140754200355017),(1563,140754199961753),(1564,1153058409979633848),(1565,1080956277935153192),(1566,126455917600820),(1567,13208440772759499759657),(1568,1342130966160039973),(1569,31132717844412317951049746),(1570,1878054926790713394),(1571,102266595188891),(1572,1032507282506340233752680480809),(1573,9372026984762365960366),(1574,1720444882952609823),(1575,76171182126821598057930844),(1576,873802793932513434),(1577,131956831412335),(1578,14093884491596361588791),(1579,140204712878266),(1580,31133492661720353645772818),(1581,589330491319986643119193211030),(1582,1153060608599883932),(1583,188023938105423),(1584,1603340845535633449),(1585,6936804533563976655011),(1586,67103463608385938268831900),(1587,1071986469458256035),(1588,999920078253867035),(1589,114856586777384762794147946),(1590,129207314702514),(1591,102266125508775),(1592,131957099847791),(1594,128654940856372),(1595,1121499673456427156),(1596,8892389116999288766630),(1597,1053962722549907605),(1598,14094370921041806483550),(1599,16107839691),(1600,8523251546600273993878),(1601,196271215050812),(1602,140754199969945),(1603,11363464596172608577555),(1604,9187518980837935972488),(1605,11437233557518980341782),(1606,1058453127299514548),(1607,127008828309650),(1608,15504007314),(1609,855786745484386458),(1610,28714792440736857998065692),(1611,28110329485885850555613224),(1612,75264118597542821405933727),(1613,1139540462862434485),(1614,1873557925038669862),(1615,1143997876691984407),(1616,209464213651524),(1617,127007687368867),(1618,8117553796212875288733),(1619,13245591006772642947179),(1620,139101912670389),(1621,3800349060048760324114),(1622,3800470677032324612118),(1623,846777897163571353),(1624,1121499673456427161),(1625,195720250826797),(1626,120960977592474),(1627,16980582635),(1628,9408897943914719699106),(1629,1153061708111863998),(1630,139104932921528),(1631,195728975388740),(1632,26106159122),(1633,8892375579807966331016),(1634,1004406083547381919),(1635,544994935116832809),(1636,76170960522688434302558316),(1637,140203907670199),(1638,544989437088956466),(1639,126038708035597594008600683),(1640,115463853326510728799469615),(1641,68727597793340),(1642,1062978718233223331),(1643,6678523090535762395284),(1644,103371643980144688172253238),(1645,103915862737067),(1646,855786745685754026),(1647,1139515171880190122),(1648,918833841732690089),(1649,851249057170817080),(1650,66527030820914),(1651,1076488967493869762),(1652,14094319715),(1653,2804179850670448672796),(1654,140204444598462),(1655,15975132599651529965590),(1656,932356736383549611),(1657,860287046576799892),(1658,9187298303356615991432),(1659,3800452662633815269429),(1660,120960977502356),(1661,623976792566208661977146605628),(1662,1477231810236194886),(1663,14021128846211247677481),(1664,1603350194001715241),(1665,1630372891680661546),(1666,1121523315305283753),(1667,9408897943914652590239),(1668,71335294362929935181734050),(1669,13208364209366475989071),(1670,8670825501388973662362),(1671,9408686257138100986026),(1672,1139513522209980564),(1673,115461271246282647860666462),(1674,1148548761762881719),(1675,23386869885351933043320197648719298398493191249975),(1676,8781708649257691013290),(1677,58639691468378040452792471),(1678,75264303276668684913254568),(1679,1153061708312830135),(1680,213307940339721),(1681,188025011920918),(1682,195717969240100),(1683,888908051670394315427178987627),(1684,63777995150135236364533906),(1685,106664775925909),(1686,98967321829435),(1687,1711436583984922653),(1688,8892402627248079167657),(1689,10403119255),(1690,1062978720179380399),(1691,136905372663977),(1693,139100503318676),(1694,75262569062031781549850772),(1695,574474002033287802400930152614),(1696,1148547113099509926),(1697,66801195160903945496641682),(1698,121506840690840),(1699,14094456522966945349726),(1700,1139515721233211549),(1701,102266259726501),(1702,851282594758877330),(1703,131407344656581),(1704,8006792250481563574418),(1705,66527634800690),(1706,210015244632155),(1708,130305551278274),(1709,120410282213530),(1710,995399983804268701),(1712,65591236323615140064993429),(1713,140204712886453),(1714,120959769190547),(1716,589330491319977634269261742233),(1717,122609707712663),(1718,544997684500004920),(1719,76171071441878296795906217),(1720,5111756551216446610158013136617644),(1721,140204444541097),(1723,140204712976559),(1724,140754602934431),(1725,9445818437715709329581),(1726,75264524520492984335532191),(1727,8671014676765800259753),(1728,76776087821502986899406904),(1729,13020651699),(1730,112162871140533),(1731,918837140670292132),(1732,1630365194897940554),(1733,69520023853916902279889046),(1734,127007687467186),(1735,8670969634170376544442),(1736,1153058409979240617),(1737,9445818464107210014889),(1738,11585118260682169860122),(1739,70126184012814281074090120),(1740,1071984270166810819),(1741,124258908332213),(1742,1144028117624897718),(1743,1044962122311188519),(1745,57430913249739798144680103),(1746,4685914397517648683061),(1747,29621708125840470060711961),(1749,8117553787416043864223),(1750,69822948220969),(1751,124808261599429),(1752,495455339551465540),(1753,990912328102273171),(1754,9445872475962764271764),(1755,563012082405703748),(1756,1135006073419169829),(1758,1022421581300048022),(1759,195721459228708),(1760,1071983719001669795),(1761,66527030706212),(1762,986400480124199067),(1763,126459072594119),(1764,77682191579682167781089416),(1765,66528037658660),(1766,1135019818724311220),(1767,1040435979809603753),(1769,581898921927629013355228020892),(1770,14094852773211955413023),(1771,37783101309035419548426281),(1772,1540300898462031945),(1773,896301837887633380293108015195),(1774,70124486750212318741995656),(1775,1053968771340230803),(1776,94569275646117),(1777,828761849184362533),(1778,108208159068432950658654281),(1779,1121500773102297254),(1780,878300893853974677),(1783,90717830348898),(1784,1720571878760570927),(1785,139104060407995),(1786,188572821504050),(1787,1148518522240180390),(1788,113263322398919),(1789,11437233557519181594646),(1790,11437233557519181594649),(1791,140754603065531),(1792,140203907702971),(1793,905323042246492313),(1794,11437233557519181594643),(1795,103912238424172),(1796,8781713157805590405283),(1797,855786745887121574),(1798,70729171052474814881349786),(1799,1148518522441580710),(1800,17114800281),(1801,31133455745708161044389913),(1802,846844682090527914012996583449),(1803,819753550150434983),(1804,1711436585125765173),(1805,815249400431673497),(1806,1148520721666203814),(1807,8560262141533687939208),(1808,9408897943914652590254),(1809,131405465313438),(1810,8191345281054136459435),(1811,9335124487216131555484),(1812,8191345281054136434850),(1814,14131034722310701424747),(1815,1153061708111470767),(1817,1076482920313839767),(1818,842274297670394025),(1819,195720318345284),(1820,579423041849166354041236045975),(1822,1080962875004919860),(1823,67103463608383188885553298),(1824,837761893560393765),(1825,8670960626971926872218),(1826,70730351788228314702299290),(1829,77380144614742743680532632),(1830,1053941277240696884),(1831,70124486763723117825433736),(1832,38387453497865138430525490),(1833,70126220762172394527023240),(1834,855784546461147305),(1835,9372081028507381432372),(1836,873787398823288983),(1837,72846340749794557503545480),(1838,138554573168797),(1839,140754602934459),(1840,88255385108873683681992741),(1841,544994384287326263),(1842,6715425557287482589209),(1843,9298240003514221715480),(1844,70125077064037075755761816),(1846,107212988154007),(1848,9187550532427431878822),(1849,130304208838818),(1850,4686036004055584063548),(1851,71335294344902343740719266),(1852,8818115693112566972478),(1853,71334740911058234872725699),(1854,1067454278904684692),(1855,126456052383783),(1856,130306222432404),(1857,140202699612334),(1858,8744603467186022228116),(1859,13355938164705535516714),(1860,122608030015637),(1861,873797844854939794),(1862,950360688593019028),(1863,14832853164),(1864,9408884439712907468966),(1865,1085494517682479270),(1866,4021732515179359797276),(1867,8892389100502520152220),(1868,132507192090782),(1869,1121499123834806441),(1871,945824577541351404649922805790),(1872,1044962122311262374),(1873,9408879925118163730598),(1874,1148521271623303338),(1875,139103053521083),(1876,1044962122311262411),(1877,13691756731),(1878,539799590273130441112164728978),(1880,136902688039081),(1881,9335110951675620638893),(1882,8781708641010212880551),(1883,139654084771951),(1884,139104932823227),(1886,140754603065503),(1887,102816619372694),(1888,139104932913321),(1889,106664776065170),(1890,13020602547),(1891,114912388505794),(1892,1080961229026295973),(1893,71939646596776409353871518),(1894,855784546662473897),(1895,851279846181159064),(1896,1148550412171010206),(1897,1040435979809628329),(1898,132507192058014),(1899,131407411994782),(1900,114856808354489731648561244),(1901,13825990839),(1902,574474002033256276653447127206),(1904,8892402629447102455981),(1906,1040432131183288470),(1907,7010591510957521100953),(1908,7969939303528494465170),(1909,1751936542487912466),(1910,7010587004609718722710),(1911,67405695031757800765612202),(1912,13020618931),(1913,140203907727550),(1914,6936804533563641110676),(1915,544757093122765734425450160178),(1916,1053963273782206618),(1917,886420080894709274208111444020),(1918,8892371076208338976904),(1919,563016481458896932),(1920,70729318639943150436868250),(1921,842270998262964375),(1922,418884248804884508),(1923,842271547012087957),(1924,136905372795063),(1925,71939277558298949392384158),(1926,945893793783976132502522200126),(1928,1148544913472184495),(1929,986394981894971547),(1930,837768498012176421),(1931,77077581330124837706023058),(1932,74962256307203669542961260),(1933,8671010170415783207082),(1935,8560329705973593170078),(1936,75264192600716638376313001),(1938,112162468438180),(1939,762647233168014510422183264276),(1940,103366241173657),(1941,1135043461243666541),(1946,230905965428798),(1949,13135216819544397938756),(1950,66195846807381092850811042),(1951,8707921672961711890605),(1952,9298240005711164358724),(1957,77380144848943670346997936),(1960,127007687352483),(1962,113262516986039),(1966,138554573144173),(1967,1148531167496462510),(1969,1878133001713328188),(1970,940910601334190783687191593080),(1972,4464621031424040296501),(1974,120960977461407),(1975,76171182126845788655943801),(1978,114857103286218826661691484),(1980,1711499815500619836),(1985,8191340772507579359426),(1987,14698569890),(1992,986394983572717723),(1993,584364524697841972512619298978),(1995,6936804533563976687785),(1996,13135135722857952739382),(2006,136905372663991),(2007,828762948898160788),(2008,918833841732616340),(2009,13208949749344904855720),(2011,9297996782744386895935),(2012,112162334081171),(2013,208924121595996),(2014,67103500542408131735937186),(2015,138546586157148),(2017,8634062630276407222431),(2020,8670969634721742938274),(2021,93701048998901009083236414),(2023,114856808336475333139079270),(2026,66527702114372),(2027,8117553796212875280533),(2030,8781690634857772146857),(2032,846777347407757460),(2033,8707723493685574607012),(2034,824258248886730900),(2035,139650460450984),(2037,106663500816533),(2044,918840988155527317),(2047,9408902456310104449197),(2048,8781713157804248031390),(2049,9298239979326844903516),(2051,13577366650333441122352),(2052,114857103259166991992062011),(2053,114856439176380337642848315),(2055,124258908389559),(2056,927842140230459543),(2058,1873559574775955504),(2059,1148549312391266462),(2060,9187424405246566531220),(2063,8523251547150365376687),(2066,107603253202604875472871475),(2068,8523323606392395554974),(2069,1040455773703495846),(2070,127007687401635),(2075,8117553791814291906722),(2077,70730278001244872233148578),(2082,15704498285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438119 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229647b8de511a5 0x1c1a40ec37d1039 0x199c40e85490a76 0x2bea40ec0d3015e) (w 0x14ec6038f6f13f2 0x199c2a480d3103a 0x134434285a292a3 0x1f9c4a989310912)) (q (w 0x20d441d883308fe 0x15f416386c51a2e 0x23fc459889f07fe 0x297438988f711a6) (w 0x20dc35446858e3e 0x94452e8b4f0d0a 0x3a3c29d89510e3e 0x34c05782310a8e))) (q (q (w 0x1a163338549103a 0x93e12781610389 0x11fc106849f1c7d 0x2292106c71f0d4e) (w 0x20ec4e789530dba 0xee416086c1106a 0x18dc3328035070e 0x180c1038fb9041a)) (q (w 0x1c4c38f82510d52 0x3a3c29d84d90e0e 0x207406980af0462 0x199c2a389810a92) (w 0x2be30a88eb0d0a 0x137a106c67b1295 0xfc04086ab0922 0xfdc536841b0fee)))) (q (q (q (w 0x254c3e883ff156e 0x1af44198a371076 0x13645308cf8807f 0x106e06988e48103) (w 0x159c248c3730069 0x204005449f8ad2 0x15a454386032002 0x23b441a89cf0ce2)) (q (w 0x185424f86bd18ae 0x34c2b3841301ae 0x3bc415f4081815e 0x1aac45485a302d6) (w 0x2adc536803f00ee 0x20cc51b895307fe 0xf8c4c486bd1076 0x20429d8a9289bf))) (q (q (w 0x273c1c2867109be 0x315c47686bd106a 0x155c20d80af093e 0x22442a088b68103) (w 0x23b404084df919e 0x315c35e8835139e 0x159c01a80af093e 0x286c45440818ad2)) (q (w 0xf8c55b803f00ee 0x73c30185fc807f 0x14ec747852b0dba 0x273c26c803f0622) (w 0x19c404086bd106a 0x2bc1b98c5711da 0x23242ab86150836 0xfe2b48567006a))))) (q (q (q (q (w 0xfa040c719185d 0x34c2b4856707b2 0xfe30a88eb0c2a 0xf6633883850e29) (w 0x23da333c03f015e 0x2dec4ef46858dba 0x2bc132837d0686 0xfc5b24707807e)) (q (w 0x10442658bba8e27 0x249c22c80ef0a8e 0xfc05780d309b2 0x207659c80348fef) (w 0x1c1c3fb803f0cce 0x1c464a987108ccf 0x1af441d89531619 0x273c38884df0c6e))) (q (q (w 0x106c35e88351076 0x1c1c38986670c6e 0x137e26c87488837 0x19bc22c897b1971) (w 0x9a41be87d68ccf 0xfc1328349004e 0xc42383c41b015e 0x1524388c3671f06)) (q (w 0xfc20d88ed09b2 0x1c42389c615015e 0x23cc26c8aef0a76 0x2bc01f841b0e26) (w 0x7ba069c61501a6 0x2bbc25b86df066e 0x12de3e483ff0c22 0x1c461f18b110621)))) (q (q (q (w 0x20d44e784b71171 0x23a435e883b0fa2 0x1d260668538896f 0x38da25bc513096d) (w 0x12dc46786110e22 0x1af441a89fb01a6 0x1854383871309b2 0x196459140d38836)) (q (w 0xfe057803f01a6 0x300c0358d4b19ad 0x1164077800b0bfa 0x2be63384d90066) (w 0xdcc069c6671c41 0x106e1ec803481df 0x23aa25bc61116e5 0x91201fc615007e))) (q (q (w 0x1c1f686630432 0x11e410c8536848b 0x2a10cc4d907e2 0xd44383cdb3036e) (w 0xfc122821908be 0x358c1c785690ace 0x6f2122c62d16d2 0x9144ce47118b92)) (q (w 0xf841138eee8e27 0xfb420485870b7a 0x1ab467d47d789b2 0x2144277805712b6) (w 0x13be60e82271eba 0x3d7427785731815 0x15dc67d44ef983a 0x2d6c38884ef1132)))))) (q (q (q (q (q (w 0x89c10f832d075a 0x9dc068899f0452 0xfc45c490290016 0x9de7ae84d9004e) (w 0x9dc22f8eab0e0d 0xfc30a870d0fae 0x1c4c1c785690ace 0x13b46a88cf884ef)) (q (w 0x59433144ef89b2 0xfc4013802509b2 0x239a331c277007e 0x110c0e388130bc6) (w 0x1af429b8695106a 0xe3c26c84ef0192 0xfb455e87131eba 0x15a475581b70016))) (q (q (w 0x198c0b2803f0ace 0x1ae20b2c27709b2 0x18e43da42779922 0x125e24b890511ee) (w 0x3bfc344807d033d 0x21ac45688ff1106 0xb04176849711f6 0x121c10f84b5076e)) (q (w 0x286c1a085310646 0x20f44118769124a 0x2af435e88351076 0x33e45ee805704ee) (w 0x941f88129176a 0x9141c785690a26 0x1a6c13487131eba 0x5a20cfc4d9007e)))) (q (q (q (w 0x36140db8323039a 0xe3c0b28269033e 0x159c01a85690ace 0xfc427741658ad2) (w 0x30c458a4169804a 0x175400b843a833f 0x1ae43ec8278839b 0xf6c004819f039a)) (q (w 0x3f5c5828bdd08be 0x13642768cf90a16 0x5a426381650c2a 0x3d020b4c567007e) (w 0x3704379819f957a 0x2fc46a6842116d2 0x31ec77c800b09e2 0x13640b483e307da))) (q (q (w 0x5a60b28569007e 0x2a1c5808eeb113d 0x1f9c1e483e90f82 0x1af47a08835139e) (w 0xe146408b4f1eba 0x2a7c20b86b90ae6 0x10c22f846318ae 0x136467c8fd7008e)) (q (w 0xdc00380050ace 0x33a47a0421f807e 0xf8c77c805118ae 0x59426c8169043e) (w 0x5a620483e080a3 0x16d210fcfcf11ed 0x17240c28f170b12 0x9de1ed8bf8848b))))) (q (q (q (q (w 0xd6213cc16518ad 0x2c78b820b089e 0xa341478221044e 0x324435c885104d6) (w 0xfc30a84d9048a 0x9047f183b68417 0xa4146828f0516 0x13641ef844f0d72)) (q (w 0x1c8c1358bbc8443 0x136411082470016 0x82c13b81cd070a 0xd6c7eb812918fe) (w 0x5942b484ed19f2 0x136401f80510d36 0x82e13c862d0c2a 0x9ac14d8ce91bdd))) (q (q (w 0x31ec77c800b1a9a 0x1442b4820b07da 0x9e47ae84d9007e 0x32a4742416582ca) (w 0xa47a0820b9936 0xf8c1f88ef9018e 0x9b45da806b19d2 0xfc26c805102ca)) (q (w 0x1462b48567006a 0x33220b2cf5d1f7d 0x3d7460e8f1915e2 0x9e664881688443) (w 0x297a1acc53b02c9 0x15241ac44979922 0x1ae2028c05106b3 0x324413c84b59d86)))) (q (q (q (w 0x273c36e8f3a84f3 0x3b347f245d593f6 0x3d742ea46398726 0x86410486308bab) (w 0x152400f86eb0dde 0x142c5cc8a1c803f 0x1c2426c84ed19f2 0x866028822b007e)) (q (w 0x3d742ef8c6b157d 0x1192331c813139e 0x1f043e986630926 0x87c2cf83c507d2) (w 0x20ec23789cf12a6 0x59435e8f41106a 0x144c10c8165957a 0x1c0c00f8637082e))) (q (q (w 0x8660288675007e 0x2c0b28eab036d 0x144c10c83ed07e2 0x18dc2b48567082e) (w 0x19d401f8703003e 0x267c0b2421980a2 0x18dc20b85130432 0xfc381801f0e12)) (q (w 0x866028822b0cea 0x59429685470d29 0x86400f84170a26 0xfc38187090c6e) (w 0x59602886750456 0x9dc0e682ed077d 0x33e44b58fd718fe 0x4a4112870909b2))))))) (q (q (q (q (q (q (w 0x19d42b4835b16aa 0x185401f80510e06 0x14ec7dd421982ca 0x1af441a89cf0432) (w 0xfc381801f1eba 0x36140db421980a2 0x9ac35c813b0372 0x294a09dcad30016)) (q (w 0x4ec29b853b0baa 0xf8c1f683f116ce 0x136433a81650432 0x1c0c00f85690ace) (w 0x159c01a803f00a2 0x1c6400f40518ad2 0x144475401f807e 0x2c7410540518c2a))) (q (q (w 0x4ee64d8b690c62 0x129c6e08b65033d 0xf8c7de8b491a9e 0x14cc4a6803f09de) (w 0x136402885350192 0x177c4b98f7882cb 0x5961ac81648373 0x241444f8f691165)) (q (w 0x33c649420b91fe 0x59447542198722 0x19cc01a41658c2a 0x16242c38b430d76) (w 0x9a426c8f110d72 0x38a41a081b6844b 0x14cc67c86790896 0x6de26c8535019e)))) (q (q (q (w 0x2d0a1acce251a1d 0xd640b683c599ce 0x33c0db80270692 0x9a426c85330a6a) (w 0xcf20b6c05102ca 0x33840e641b7871e 0x2c1ee8b43094a 0xfc5aa8035080e)) (q (w 0x151c30a8051044a 0x3a3c1a481b70432 0x6de0b2826902da 0x9a41a481d11d49) (w 0x6dc06887b883a3 0x5b4747854703a2 0xf1429940d182ca 0xfc1f883ed09b2))) (q (q (w 0x13ac6f7850482db 0xfc400f8f5d02da 0x33a4028803f01a2 0x23ac26c816504d2) (w 0x2bcc26f40d18c2a 0xbe45e3416589b2 0xfc028816482db 0x204c36e8abe836f)) (q (w 0x294c0e8cf5d139e 0x339c2538dc08433 0x313a112c00908be 0x6dc2a4853b01a2) (w 0x129c1ed8e44836f 0x18540db88ea867b 0xd262b98f40836f 0x18b402683e30b66))))) (q (q (q (q (w 0x2d24253801f1a9e 0x13640288533036e 0x7c0db83e3033e 0x28641a48a3e86b3) (w 0x18b402683e309b2 0x6dc00f805112fa 0x10942dc4349807e 0x2c35c81811b92)) (q (w 0x3f0c066870f1922 0xd2433980351c8a 0x1341f684d90442 0xd64747853b0c5a) (w 0x185400f897d036e 0x2a110c03f00a2 0x38e47e180cd16d6 0x295433980351c8a))) (q (q (w 0x14426c897d0442 0xfc0db83ed01a2 0x82c6508ed88443 0x353c71f420b9eba) (w 0x82c52a8ddf0cf6 0xd6429d8221157a 0x34402884d9003e 0x3d92105c1b707c6)) (q (w 0x15dc302801f1942 0xf8c10588fd1206 0x6de0688615036e 0x2afc3438aff11f5) (w 0x20d441d88131046 0xa341db82350d7a 0x1c5435c86370516 0x33e422188251922)))) (q (q (q (w 0x14cc29a8bb5148a 0xfc5aa805109b2 0x7c7ae80d1036e 0x2c21688288417) (w 0xe841ce879917b2 0x13643858715070e 0x33413c422192fa 0xed43f942798a72)) (q (w 0x23c360811f1822 0x7443d881e5106a 0x9e4221852f044a 0xd41a983870e1e) (w 0x151c11086370ce6 0x25f4105853b1d1e 0xfc5aa805109b2 0x7c31680d1036e))) (q (q (w 0x14d41068a0483a3 0x796068805109b2 0x3194005858f13d1 0xe141c38bd9006a) (w 0x1c2c38a83a1073a 0x110c10c420b89b2 0x18dc33d885f1c7e 0xd6c02884d90416)) (q (w 0x14ec00f80d1036e 0x7e0e881e50a8e 0x391471c81e3057d 0x25f433985870b5e) (w 0x339a0e8ca5509b2 0x19ec2a38e3f07be 0x1ae40e881e51bbe 0x136400f8a5504ce)))))) (q (q (q (q (q (w 0x7e0db80d100a2 0x14d429983a30275 0x4ee63d84d90a92 0x26041d0826d052d) (w 0x353c5a4870b03f6 0x6420f1c5331022 0x2c740028e910ba6 0x14e401f8e3f006a)) (q (w 0x324425a41e589b2 0x136429c81e5019a 0xabc0d6819083cb 0x1c547488a51087e) (w 0x353c5a48225067a 0x13940f28c7f0a5e 0xfb426c81e30a96 0x25f4316804d18f6))) (q (q (w 0x6b601f83f10276 0x6b413381d10d71 0xf8c0cf41ad89b2 0x6dc0d683f10276) (w 0xfc00f805101a2 0x20400fc61511d6 0x159c248801e80a3 0x4fc42840d18ad2)) (q (w 0x11c22d800b048a 0x13b467c89451fae 0x161401f861509b2 0x400209dc01f0cd2) (w 0x4ea09fc02312ca 0x2a09dce8301a2 0x33e45cc84ef027e 0x4fe26c84ed0a16)))) (q (q (q (w 0x3bdc42e8e151119 0x50c732885c833f 0x168c196819f035b 0xe14119816b0356) (w 0x3bb20cfc241169e 0x67c10f41b78726 0x273c4a98931146e 0x1af441a883b1066)) (q (w 0xb143088840833f 0x230448488b110de 0x6dc0cf8903113a 0x1ae40e785730bd6) (w 0x11c0218c0d0052 0x155c0e6813f00d2 0x185402885690ace 0x15c01f84ed0a16))) (q (q (w 0x9dc63f845308b6 0x34426c8cf91fae 0x3a0c00f86710276 0x1a60c18df68087) (w 0x73c2c6826b02f9 0x18540e680350016 0x15a42b3801f007e 0x114c63f82770052)) (q (w 0x2ed467c8fd708b6 0x4ec021869b06b6 0x34400f803f09b2 0x20ac2c68d688087) (w 0xfc2858e830ce2 0x163441540d1803e 0x10da09dc67118b6 0x1a45fe813b0936))))) (q (q (q (q (w 0x1ad42c28dc7039a 0x73c7ff882b177e 0xfc6a28e830ce2 0x14ac7478569003e) (w 0x159c0218547098e 0x10e02180d10c2a 0x299a068c03f02ca 0x13641b380d1176a)) (q (w 0x7a068c043003e 0x34c00f413b87b2 0x254c50a821e827f 0x59641a883b139e) (w 0x1dfc481417d8d7a 0xaf431b817d0307 0x116c6c781930fe2 0xfd420a8dc70012))) (q (q (w 0x10dc0518015015a 0x28e11884c71b2e 0x2b601884591c7d 0x142c279813f0146) (w 0x3a3c01f861509b2 0x7c23a85490a8e 0x28e02180d10276 0x7c021813b01a5)) (q (w 0x22cc1698dfc82fb 0x24c45498871113e 0x1af441a8833139e 0x6de3d08dfa833f) (w 0x136400f80ad1039 0x73e021813b02fa 0x23d47ba857512d1 0x5960b286bd1212)))) (q (q (q (w 0x2aea0e8ca9311d9 0x2dd403387970f5e 0x212c1628db7166a 0xccc2ba86111092) (w 0x23d44378f751162 0x240c44e88c11212 0x2c0cc87612006 0x5941fa80d7039a)) (q (w 0x79c29d81cf0c6e 0x185423a85491d1e 0xfc0be80ad098e 0x136400f80430146) (w 0x243a033c0d10a8e 0xb4c4a440a38a16 0x2a4c438889f1166 0x20d441989cf1262))) (q (q (w 0x24220becb4f0d7a 0x240c44e88c1096e 0x2ec38a836302fa 0x13640488dd300aa) (w 0x73e00f80d30c2a 0x5f652a8b3f02f9 0x4ec069853b11d6 0xfc03380a30a92)) (q (w 0x7c02180d109b2 0x5dc0db41e38c2a 0x100c42482c500fa 0x21bc7ba88b10802) (w 0x400c44e890911ea 0x33429c85f10242 0x19bc0b2803501fe 0x34c01b853b0c6e)))))))) (q (q (q (q (q (q (q (w 0x19c05185490276 0x34423a84d9007e 0x78c30a801f0086 0x7c1b9813e80cf) (w 0x10dc49f8a728147 0x1634135815f03a6 0x152c2d3800b082a 0x285447b40d39d1e)) (q (w 0x23cc3088684827f 0x51a09fc13f142a 0x9ac0e982990362 0x73400581610b1a) (w 0x4fa0afc0d70876 0x20d441d89cf12a6 0x25a436e413f8d7a 0x242447a86110aea))) (q (q (w 0x4fe1fa813f1206 0x4fc21b84e702bd 0x2b426380d30c6e 0x185426c80a30462) (w 0x15242a38e8f0a76 0x7c02180d108ea 0x28e01f806716aa 0x13641b986670ced)) (q (w 0x4fe5df8e8481a7 0x1ac0afc26d0ba5 0x131c20a81cc82cb 0x5dc33780ae82ef) (w 0x1ac069813f02ca 0x2d54051800704da 0x3a3c2a3847500ce 0xfc30a804301a2)))) (q (q (q (w 0x108c24b4043803e 0x19a406c8e830016 0x1942033c5690ace 0x194410f40a38c22) (w 0x34635e8835139e 0x242447a89191c6d 0x344069c89d1182 0x19c400590010c06)) (q (w 0x127c2b485671d06 0xfc1f6806700a2 0x185400f804307c6 0x25fc0a580d880cf) (w 0x161433489271eda 0x7c26c84750c7e 0x34601f83f107da 0x7a06cc06716c9))) (q (q (w 0x319a0bbc0670836 0xccc6dc41b1997e 0x3bec2cb895b1e2a 0x27ec60e8b4f0aea) (w 0x307c41d8953106a 0x36e45108884836f 0x15d477d859702aa 0x6dc02b8acf0a76)) (q (w 0x254c10f81b10c6e 0x20d441d89fb139e 0xa400a8183183e 0xf8c28580b1087a) (w 0x265a0c1c23107e2 0x9340df41b79b8a 0x10c4278415b82b6 0x39fc29d815b039b))))) (q (q (q (q (w 0x18dc5bb816b03a2 0x273c4a9821f0362 0x1af441a883b13f6 0x6dc11883e309b2) (w 0x1844069415b87e2 0x60a069c9031212 0x341c03380d10c2a 0x5dc005876101b2)) (q (w 0x7c01f804307da 0x1d40ad418389b2 0x6dc01180d30306 0x5dc683800b0ec2) (w 0xf8c00f84d901b2 0x19c06883f107da 0x1d630a803f0086 0x1d426c86670159))) (q (q (w 0x16ca033c01f00ce 0x34a03ac421085e 0x15cc2c286030e56 0xa4295882b1ffe) (w 0xfc41f180b11aca 0x15a401a867106e6 0x14400f856700ce 0x2b630a803f0086)) (q (w 0x20ac023807509e1 0xfc26c8585128a 0x159c2b480350ce2 0x22fc05188c2808f) (w 0x28e61d888880eb 0x27bc0df8ff90399 0x7ba058c3f107da 0x5ac0cf84711346)))) (q (q (q (w 0x55405182470162 0x20d403a89fd112a 0x370c0f981490d7a 0x1d61f186510aea) (w 0x50c44d8611113d 0x19442ba849500ea 0x87c4fd84d90a26 0xf8c35e8835139e)) (q (w 0x3a3c2958ffe80eb 0xe1432880750c06 0x273c10f8671000a 0x11c06986bd106a) (w 0xdcc0288615015a 0x159c0338569006a 0x10c1f1803f003e 0x36e40aa8e3c80eb))) (q (q (w 0x15cc3288dc30146 0x1d4139812100d2 0x1af441a89cf043e 0x1854028804701a6) (w 0xd41b9804307c6 0x7c2b380670ad2 0x25fc0a585bc808f 0x11c5b240519412)) (q (w 0x249c7b6805080d3 0x11d431f85850cd2 0xfc1f8801f09b2 0x1d6023813a80a3) (w 0xd405984591759 0x1c2c1c383a1074e 0x136428580650e2a 0x28e00f80ef007e)))))) (q (q (q (q (q (w 0x33429a853b02f9 0x19c07780d309b2 0xf8c0238051003e 0x73a056c6150086) (w 0x2f1429d854b09d6 0x19c00f80a3015a 0x1d40348043008e 0x14d429d90028147)) (q (w 0x28c3378035019a 0x19c07780d309b2 0x1441f18069003e 0x1d430a8043008e) (w 0x17c43a4803480d3 0x1a452a81210cde 0x19c00f84d900ea 0x13645334047808e))) (q (q (w 0xfc02183ed008e 0x4fc60b4067803e 0x2b5a034ce8f0a56 0x305c03ac209040e) (w 0x15429880c70052 0x18e40348d6517fa 0x9b403580350ce2 0x159c2b48067000a)) (q (w 0x10c1f8801f09b2 0x18d202ac047007e 0x1541ec406980ea 0x2bc7474075803e) (w 0x28e01a8bc50cde 0x139421e8165002d 0xc40668535010a 0x8c403480750146)))) (q (q (q (w 0x19c136808101de 0xfc4023805500a2 0x7c01f84d90086 0xfe741876b003f) (w 0xe4c0c48271057d 0x11e11383228087 0x3a42028c33d0a71 0x35e401a4055830e)) (q (w 0xfc38d801e80cf 0x2254585887e803f 0x15dc1fe403f91ce 0x1d62bb883e80d3) (w 0x260410480f306c1 0x2161dc83bf1d56 0x782051c40f0b79 0x162440b40ad83f2))) (q (q (w 0x2c609a8196815f 0x4f40c840b39612 0x3360678e44818f 0x1232068c2c50ec9) (w 0x3d8c41a40d3824a 0x19d438540d98d7e 0x3ce1c6870e81df 0xa2090c63b1b11)) (q (w 0x1c1408f413b88ee 0x1ad47ee413f8e06 0x1cc10380288287 0x56e13482971b0e) (w 0x5961ab87210dd9 0x1f9c3a584d503dd 0x2a0c566827d0676 0x32cc4e7857714d6))))) (q (q (q (q (w 0x5de4fd8dbf029e 0xb4c12f805b0509 0x60e3018aa682fb 0xa20c4c0070125) (w 0x70a0cfc9811dea 0x393a0d8c185048e 0x7c00e41b7848e 0x24c240815e803b)) (q (w 0x3a3409284f30d36 0x142c17c8e0300e2 0x174c240869a8127 0xbe40388e8d09e6) (w 0x24e04982670a16 0x57e2b6801f0ae1 0xbe400a80710169 0x2cc0e140938126))) (q (q (w 0x2a059c2f9002a 0x1adc1f0406380c6 0x142c04941bf8d6a 0x2c240c081668127) (w 0x24c12982f91dfa 0x142c05b41cd802a 0x81c0fc82050356 0x2c2401a8125039a)) (q (w 0xbe40d882531dfa 0x9340b340b7802a 0x57a0d5c1c30382 0x3aa422f41cd8236) (w 0x7462e38f20839f 0xa120f1c72513e9 0x1e6c6fd81a3012e 0x1fec40189310e7e)))) (q (q (q (w 0x143464f409784b2 0x7967cb80288347 0x3a520fdc35118a1 0x1b74370846901b6) (w 0x238430588da8413 0x8365fb890c8417 0x16ea10ccc0f1165 0x16fc4c9421f8322)) (q (w 0x89611785b88443 0x16942d1864118b1 0x712117c07f12b2 0x75471340b18162) (w 0xa843fa42338046 0x133c516424180fe 0x14240f1424584b2 0x91e1c182bc83c7))) (q (q (w 0x9ce267855b1475 0x9de691855b1661 0x8ba13cc5c30b6d 0x29b41ff8b070aba) (w 0x40a117c991099e 0x1fc65587290022 0x28dc39e82a300fa 0x4142bf85a502de)) (q (w 0x168435682a9054a 0x5cc165883b12a6 0x1692008c8331262 0x40e50f864f0932) (w 0x5be16581731831 0xa0407081f5067d 0x80c12a40e1850a 0xe1c1c28d450782))))))) (q (q (q (q (q (q (w 0x1c3c07a8c0c8503 0x292a140c2810776 0xd5c6b182810e2e 0xa0638b82f102ca) (w 0x9a41a68ead16f1 0x350c0fe8b5e850b 0xd3437686ef04d2 0x8c07c8d3c8517)) (q (w 0x2e940228db4851b 0x141468c5d0052 0x1bb4377848504d2 0x1524145428d869a) (w 0x1c841a686ef051a 0x13c424186788517 0x1cc494428d89da 0xa8e24184ec8543))) (q (q (w 0xabe5af84e306b9 0xcf637c821d0df9 0xd219fcc6f0c01 0x1561c9839500aa) (w 0x348a1a4ce8f0d35 0x6421accbc1132a 0x3c1c29b435b826a 0x161463c435d9fae)) (q (w 0xdce2058c0086c3 0x12a48158a4d12ed 0x198438f8b1b1c02 0x90448e43858b0a) (w 0x156c5e08d23067a 0x70a120cb63099e 0x14346c880190162 0x170c1b040b18b9a)))) (q (q (q (w 0xdec1de438f830e 0x30c29b43939d56 0x1a8c23985f8872b 0xe8e32b85850c42) (w 0x13da13cc16b04f1 0x10e424183a78a22 0x48c0928929033e 0x2a1dac2ed1cfa)) (q (w 0x5741dfc4dd09b6 0x120c2d484f5078b 0x39f421c86351ae2 0x300a1ecc5c305da) (w 0x1db4136800b08ae 0x352452d80e91512 0x19ac1ec8929184e 0x171c1da82ed006a))) (q (q (w 0x13d2074c5c30b92 0x296c35b85bd0296 0x39f42c2862516be 0x13d426d80a28297) (w 0x52c21c86350906 0x1614019866d030a 0x17242e182ed1cfa 0x136c74585a88147)) (q (w 0x13d44f486b70297 0x161421c86350906 0xed62e182ed1cfa 0x6d41db8115072d) (w 0x34ec14e80fd02b6 0x24a4613862516be 0x28c07483b50102 0xeda051c2ed1cfa))))) (q (q (q (q (w 0x388c09180fd022a 0x2d4c2dc866b0352 0x352c27a83ed07a6 0x56c35b826d0016) (w 0x2d7c52d829d1512 0x16144948c270c4a 0x3a605182ed1cfa 0x174c31a86571ae1)) (q (w 0x52a0adc2ed1cfa 0x13d20a5c6b709ba 0xa5c2e98bbf0906 0x3a040ad41b585da) (w 0x28c0a58d7f01d2 0x640e040a38b0a 0x35c41f081690b62 0x35fc35b802708f2))) (q (q (w 0x6452b40e98b0a 0x52e24183ed0052 0x10240b485e70b65 0xa412681c50032) (w 0xbb4005814b01d2 0x24a4038806b0b0a 0xa3c13586b700e6 0x2e0c5f240e98146)) (q (w 0x22c4460855b099e 0x56e485886f11be 0x2121cbc6b70621 0xe5a1dac3c1021e) (w 0x16b400580d70aaa 0x24a401480190426 0x9ac051807300e2 0x35e2e385c904da)))) (q (q (q (w 0x1c642308bff0e15 0xf6635b86b5003e 0xc46ce8129076d 0x11842a4831087b7) (w 0x16ac0df83d907b6 0x1c400c82130b5a 0x18c4005819f049a 0x260406b862d16d2)) (q (w 0x9a413586b705da 0x17242e1826d04ce 0x12141cb40d78b8e 0x35e2e385c901ae) (w 0x16ac03880190425 0x18b46b789890146 0x172424183f30b86 0x28e15080a28427))) (q (q (w 0x27ec4d78bf514fd 0x56c35e88351066 0x1c42758d631836 0x28c5b4819f18f6) (w 0x35c1f184830426 0x9a417685c30b8e 0x1c40a540a384ce 0x2da4318819f040e)) (q (w 0x118206bc2ed0906 0x16cc754867d003e 0x640c2840902d2 0x18c412681c5037a) (w 0x12140b48396830b 0x84e35b86b508f2 0x67c10380710309 0x35c5b482130c62)))))) (q (q (q (q (q (w 0x1adc1768629197a 0x9b413586b50016 0xed206bc0a301d2 0x5a42d98f1f0d1a) (w 0x1c412780190812 0xbb44c0819f0052 0x9ac35a800b0d6e 0x18b4129863304da)) (q (w 0x61606b80a301d2 0x13d4038828f1cd1 0x61423c848502d2 0x1adc176862d04a6) (w 0x9b413586b50016 0x61606b80a301d2 0x67c038828f0295 0x35c0c284830c66))) (q (q (w 0x9b4051800b01d2 0x792051c2ed04d6 0x35e1768c151302 0x2c05184db1b19) (w 0xa5c14a806b02ba 0x902074c0a305da 0x23844868fb70dfe 0x28dc36f89051166)) (q (w 0x20d441989cf135e 0x3b4a0a5c15b0d7a 0x2514316415b9db6 0x6142e18cc2830b) (w 0x6d403882930032 0x2c2c384db02d2 0x35c241847905da 0x13d20c2c0e90146)))) (q (q (q (w 0x6f20dac06b09ba 0x52a0f2c5c304a6 0x6ec1d7839b1976 0x34a42da85c90032) (w 0x17a473886b909b2 0x386c0a381e50c5a 0x240c0815d0b12 0x3a41968341030a)) (q (w 0x12140da82ed0c06 0x3a605180d70906 0xd5c65785c70a21 0x1c844e6414785da) (w 0x5a427681470622 0x574005858709b6 0x6d40748357052a 0x35c2418479090a))) (q (q (w 0x21b2051c2ed0146 0x19f2074c8af059a 0x237a0a3c5b51d42 0xd20a5c90b04ee) (w 0x6bc2de418586f6 0xdec19141af8b66 0x84e5c78906836b 0x1614334833f1a81)) (q (w 0x93e10381628483 0x21aa135c6051355 0x10da150c8730c76 0x311219fc40907da) (w 0x2f9445c43978afe 0x18aa1ecc8a9076b 0x1ddc09443db83ba 0x3aac390864c8253))))) (q (q (q (q (w 0x10065b486ec87bf 0x232a201c63d1aa9 0x101e46788d30336 0x13ca20ac3891a19) (w 0xb844f0441b8902 0x17ec25585fe8843 0x2f5a212c6b30847 0x210c4f989af0df6)) (q (w 0x1b7c476442d9092 0xcb41b18981085a 0x14240588fe6885f 0xd5475583990dae) (w 0x18dc3018381085e 0x2c6347868d0d16 0x10be45d86032015 0x10bc17889b311e9))) (q (q (w 0xdec1e082c1137e 0x1a3c346863706c6 0x1cc07e442f821e 0x1e2c08781150a76) (w 0x10c631b860306c6 0x218451e8173012d 0xbec17e8e4110f2 0x228c44789b31182)) (q (w 0x251c5ea44378582 0x201c40789fd0f4e 0x3bec1998b4a8873 0x21d221cc5750872) (w 0x180c21c86031c32 0xbec80444398c6e 0x18dc30189b30872 0x2d3c21b89bf0582)))) (q (q (q (w 0xd8c1bd83c10862 0x1a3c34686370c06 0x2c41c0842f021e 0x197432d80350c42) (w 0x196432b861f1756 0x197432d8184885f 0xbec2168e188863 0xd8c450884d1116)) (q (w 0x10b646288b511f2 0x10b44e089571115 0xb0421888c504c2 0x23e445a85750782) (w 0x18dc3018363085e 0xe04087868f0d1a 0x196c01a86210162 0x195c30f8bab0cba))) (q (q (w 0x9a4194442d8cb2 0x1e8c0b78908885f 0x2b2c4a983c105e2 0x10bc46189c11112) (w 0x10c62ba88b3121a 0x96451e879d128d 0xbe44e18fca886f 0x227c16084371112)) (q (w 0x10e61b188f71166 0x222421c82fb1211 0xd8c1e082c1086e 0x227c45988f7021e) (w 0xe0421688f70862 0xd408a810f0162 0x195c346868f0cb2 0x18dc32e85e90cb6))))))))) (q (q (q (q (q (q (q (q (w 0x18845d5861f0c06 0x15d42bd817a8163 0x242c48c32885b 0x10de1738ee68863) (w 0x1c442148e730d45 0x3a4c01a82491cb6 0x9260c385c30b76 0x640eb81670381)) (q (w 0x16ec04382491d8e 0x34fc76a8c910b12 0x170c5b7869d0232 0x88c12a41d7830e) (w 0x57a111c3bb0782 0x95633d82498962 0xd7c20044298e1a 0x89611285b286bf))) (q (q (w 0x1c32200ca471105 0x182c44144398492 0x1a8c1d7869e887b 0x11960178e4a88bf) (w 0xca402280eb0509 0xd36134834d1a22 0x2362234c71d1bfd 0x22c00544738ab6)) (q (w 0x11d63d08f348117 0x11e6018802f0d01 0x238a03ac4cf00e9 0x384c46c4483899e) (w 0x231c43e8865114e 0x123635786ab099e 0xadc5ee80050325 0x1f9453644918572)))) (q (q (q (w 0x96c358449387fe 0x239c30288e8892b 0x12663379016892f 0x21fc47389c711d1) (w 0x399c439449b9152 0x1adc35981d0893f 0xdf424283de83a3 0xf7e38b8b4d1716)) (q (w 0x1c3c50680ef1ebd 0xd444b1896081df 0x15242a786ef0a1a 0x12d62a48eb8894b) (w 0x12d625a87211501 0x339c0178c911e3d 0x73a25bc4ab0cfa 0x73e25b8d99191e))) (q (q (w 0x351225bc7990015 0x43e1e083b9021e 0x22e210fc033043d 0x73a1e0ceb71746) (w 0x62a0e7c01f089e 0x62e27080070062 0x322453181ff02cd 0x143417f8d04898f)) (q (w 0x14e45288ee885ff 0x34120c5c4d90316 0xba426344dd85f6 0x36fc48044c78b8e) (w 0x138e76a85ba89c3 0x40520d5c4310355 0x3adc47488e702ee 0x13ae00f84b51eba))))) (q (q (q (q (w 0x13be43382c51151 0x8d447684eb1129 0x325a275c4b513b2 0x1b748038609042a) (w 0x207c37d8d031ef2 0x27ec4d789711096 0x18ec6df87fb1002 0x142446488e911ce)) (q (w 0x14b625a8f5d11da 0xb146df879d1bf5 0x228448688b50346 0x79c296890110e6) (w 0x13ac0e2814902ce 0x27640cc84b5003e 0xbec0d5818102d6 0x137428482ff0032))) (q (q (w 0xbec0d581870b8e 0x137428480190b8e 0xe94769416785fe 0x2c9464841a394c6) (w 0x73c1ae41ab8d6a 0xa5456b829d1d8a 0x3a3c0d581470352 0x136400f824d075e)) (q (w 0x24842648e7a8353 0x136403984e90052 0x312c0d7424d9d1e 0x93467c83d30a66) (w 0x136400f800b039e 0x73e0d581611d1e 0x73e0e7826d1649 0xf8c4768c830b35)))) (q (q (q (w 0x73c196829319f2 0x7140a481611d1e 0x3d7431681b10352 0x88455482f51ca6) (w 0x1374284801902ce 0x58625a85c705fe 0x12d40b0801f1009 0x6a625a880482cf)) (q (w 0x13c477c83f10cf1 0x6c626c8e8f09da 0xeda0e7c1670bad 0x55454d424d86aa) (w 0x9b6267857704b2 0x317214ac0771a45 0x8b21d2c6ef0aa6 0x68408381710206))) (q (q (w 0x1df43cf880710a6 0xb0c624410382e6 0x17e20b8c2590aea 0x6863de89891ab2) (w 0xbf4116c50d0da9 0xace03882b2875f 0x12da264c01b19e9 0x2d7a043c089010e)) (q (w 0x358c177898b1cfa 0x133c6a944b780e2 0xaec0a08d8a89bb 0x1fc412044eb8d6a) (w 0x80c01442418b0a 0x12141dd83b901ea 0x1ac0fc82848a5b 0x1ae07c8b5f0a92)))))) (q (q (q (q (q (w 0x2a0fcca7d1e35 0x88a142c9e917be 0x218a111c2f10e3a 0x33642808a6d00fa) (w 0x13c047452f9516 0x14c600a8912809f 0x232126c2ed0499 0x1406a408d800a)) (q (w 0x23e003808e800b 0x2a003c00701a9 0x1140054037806e 0x126024800a808b) (w 0x2a029c0530015 0x32c005406580ca 0x2e062800a8197 0x2b02062c9111de1))) (q (q (w 0x9bc20a40d58cd2 0xd2626c8348882b 0x3c022a7cf871f79 0x1adc1ae45678196) (w 0x20e130808286bb 0x9020e7c1cf0039 0x3b1468d42418cd2 0xa0631482808ad3)) (q (w 0x25a043cf87010d 0x17740dc40978592 0x124e2ba84928373 0x1c322b6c3bf0d71) (w 0x145c36e45718e2e 0x162442b457f97e6 0x3b446fb45978b0e 0x24f22d2ca7516b2)))) (q (q (q (w 0xb841dc45a98b02 0x43476745ad8706 0xe0c50d85ad13c6 0x10722d7c2530e3e) (w 0x1f84281899100f6 0x16c61ff84cf0f9a 0x16c22dbc50d0db1 0x158c4f245b18c92)) (q (w 0x174e2868de88ac7 0x2322eac56f1a55 0xadc4c785e78232 0x1ae42c38d2a8bd7) (w 0x17aa2f8c2671946 0x17ae16f8267031a 0xadc4c781191cd9 0x2baa08cc2df04ce))) (q (q (w 0x30dc658801b0762 0x1fe413382ff0a1a 0xcc426442df85be 0x9f436f433185fe) (w 0x27ec4e787e713da 0x694351427d8aea 0x41a302c5c304a6 0xada30ac2c704b2)) (q (w 0x193c685461f9a7e 0x12041f9462b943e 0x12c08980068c63 0x12c08980048097) (w 0xddc4f089250097 0x37fa1a5c34b05b2 0x245a319c71f0cbe 0x2a5231cc2610596))))) (q (q (q (q (w 0x864320cde71bc2 0x21c416a82c91e56 0x182c43546499112 0x303c3208f2a8c9b) (w 0x10f432682c905aa 0xb2432646418c92 0xb244384649887a 0x82a324c6491112)) (q (w 0xffc1f58cad099e 0x11941a083eb8922 0x23dc13389ad0c82 0x172c46982c10442) (w 0x5ac7ae87250da2 0x227c3c080771bce 0x21c416a8f2b059e 0x194632482191112))) (q (q (w 0xb0432883531af5 0x3cac39282cf113e 0x21c44448f5d05aa 0x9440948a908ca3) (w 0x198e392826706a6 0x58c6f0808d131d 0x13a47a584868ccf 0x3c941cd84bf09ce)) (q (w 0x198c3338a9519e6 0x194476d83810cdb 0x3cac13387251406 0x21c416782d5113e) (w 0xb047ae86031112 0x19b2328c6490432 0xd43928fad04ce 0x198a336c37f0702)))) (q (q (q (w 0x19c601383531afa 0x182c47883eb1199 0x19c432084650682 0x379c3c0816b00ee) (w 0x30e42e58abd0cda 0x3d743018725134a 0x99c16a8f2b0582 0x193421e82cf1c9a)) (q (w 0xfae32482190ca2 0xa722e5c725186d 0x99c5f1460b9bc2 0x1c941608c848c83) (w 0x10f472682d11e56 0x192647683eb1eba 0x3d7428785cb0991 0x3752287c64907d6))) (q (q (w 0xf8c6e1464d8aca 0x273c370853b09ea 0x1c455e86bd106a 0xaec14a820a8ca3) (w 0xd4c3288de109b2 0xacc6578149065a 0x10f4165821904ce 0x28dc16083eb0c92)) (q (w 0x3cac10686bd1066 0x182a14ac8ed0a1e 0xeec1dc80a104a2 0x3bcc1248a5c8143) (w 0x3d7414a83830e3e 0x864324826716b2 0x10f42878f2b0596 0x32ba14ac3eb11da))))))) (q (q (q (q (q (q (w 0xfac13382c1073a 0x3cac16582190c92 0x182e476843d0a1e 0x257a328c267195d) (w 0x1942336c9810736 0x3b6c305866d0582 0x8641338b591daa 0x10f42878f2b0596)) (q (w 0x192414a83eb11da 0x82a305c6031eba 0x1b84691853b07f2 0x20d441989cf146e) (w 0x8321fcc6030d7a 0x12fc22483f913ae 0x1dc050832d1302 0x634597840d17b6))) (q (q (w 0xd476a89c5056e 0xa545ac82c1203e 0x19243058f5d04ce 0x3cac165821907d6) (w 0x286476843d0a1e 0x348c105804d010d 0x1af41068833146e 0x10345ed80a10e3e)) (q (w 0x1dc01a818d165e 0x182c4e2901f056e 0x99c14a8b591daa 0x143c79582cb0432) (w 0xfac476843d0c92 0x21e7ae86030582 0x792050ced50d45 0x7c2c141e582ba)))) (q (q (q (w 0x83658b86c48417 0x8662e181870b75 0xa5625684a70a65 0x94c10c858716c1) (w 0x24921f5c5c31a62 0x143450343f9819e 0x112629f8ba0887b 0x2ada05ac0650169)) (q (w 0x20cc4d786fd020a 0x13340b841058d7a 0x9640aa81030fce 0x16dc2e684c88207) (w 0x32ba0b8c725186e 0x86c2cf44a785ba 0x1ec280421b8b46 0x30aa264c4cf0aba))) (q (q (w 0x201c2d8450f8e4a 0x99c1e6459f801a 0x111449684ba8b63 0x289c2ef8dd90916) (w 0x203400688130eb6 0xf9c1f28867100e 0x191c1ff8db11462 0x239455e90451192)) (q (w 0x32b4118848287cf 0x64c09a80771796 0x379c3c0849102d6 0x120e13388f905ca) (w 0x122e1ff8ca71425 0x263c08c808d1a55 0x199c7d7848b02d6 0x99c24183810cc6))))) (q (q (q (q (w 0x23e446a83ff157a 0x1c94172846507ce 0x1a0c28781e313b2 0x2364548f090b7e) (w 0x22e408cc3771c15 0x1e6c2d1882f02d6 0xb3c3fd8803130e 0xffc04688a11a02)) (q (w 0xf9c47c887311aa 0xb9428781e30d06 0x22a478485bf157a 0xf9e25881cc811b) (w 0x11943e58a4114ea 0x11962df872505ca 0x2764232808d11cd 0x21fc28788a91e12))) (q (q (w 0x34b445c408d93b2 0x2174164888c8907 0x14c54f448b8ba2 0x2174709887480a7) (w 0x216a248c88d1122 0x168e1ff8a7b150a 0x168c43d882f11a5 0x209c3ad89530f26)) (q (w 0x15d424684950ea2 0x409412c88ac891b 0xc9a24ac7ff0eb2 0x3b1435c45a381ee) (w 0x27dc52489988ba3 0xfd46cf82ac8bbf 0x157c4dd42ad80fa 0x136435c455f8c86)))) (q (q (q (w 0x15642ae87568c17 0x1840008ac48c93 0x198e2678ce48ca3 0x253a333cbc1120d) (w 0x12a401a466d819e 0x19b411485350a6e 0x23bc75b89228cdb 0x36ac58f46719152)) (q (w 0x105429b8cb5006a 0x2ccc3b08fc91f22 0x19ce1378c6d09b2 0xd3e3398547069d) (w 0x3ada2f8c5f12031 0xe0c6764673803e 0x19de4b388e88ceb 0x15a2073c0e711dd))) (q (q (w 0x375a33cc11b1cda 0x17ac33c467d859e 0x133c41f88a91436 0x22541788557012a) (w 0x22e42e38b290cfa 0x18dc47488d708d2 0x19f670888668cf3 0x15dc07386770cf2)) (q (w 0x23b433b85c710fe 0x19e603e8d2281cf 0x39c4734681915a 0xe0c2b840e78ce6) (w 0x19ce31b8eb701ce 0xbc4087c203021d 0x303437786ed0446 0x88e38b835f06ae)))))) (q (q (q (q (q (w 0x43e5af8bbf021d 0x133c16282591b4d 0x1fec26787de86bf 0xfc46b88671152) (w 0x19cc2e384b50446 0x3adc31b8b3b0aae 0x91444a40e781ce 0x235c43f88e71152)) (q (w 0x3adc70880e68447 0x43a073c96711d2 0xbd46b1816516a2 0x23a20b2c7170502) (w 0x162469540e781ce 0xbc44e542458b0e 0xbd631884f28503 0x23a475b801f0445))) (q (q (w 0x19d475b463184f6 0x2252318c6370c62 0x34ac05746738502 0x19d635a85890b0e) (w 0x39c31886731d6d 0x18c6695829681cf 0x31c40738d7311dd 0xbac11640e78cee)) (q (w 0x22541af886685d7 0x3b4a339c8a911ae 0x57c788405580aa 0x247a33bc033005e) (w 0x239203dc07b00f2 0x3d54191449b8936 0x17fc255845c8d0b 0x24fc1ed44ab8bf6)))) (q (q (q (w 0x1a2e134828503ba 0x13c2346c1150009 0x24a43db468f80ca 0x136c27884ed00de) (w 0x1a7e6c186b889b7 0x11cc2ad819b11c1 0x242c684aa88e7 0x407c80882b88d63)) (q (w 0xe5422d899a8d77 0xe567c380fb01ee 0x1b4637589410ddd 0xe963688ea70749) (w 0x14ca368c1870379 0x2aca36bc13302be 0x31476e46d984ce 0x1bae2e480c5830e))) (q (q (w 0x1bb613384d91289 0x14da377c5c30039 0x1bfe7c3854f16ce 0x1c0e45a82cb1115) (w 0x34aa382c01f11dd 0x37a4279470797be 0x14fc4e9470987da 0xf261e483ca8e23)) (q (w 0x15021e5c5c31b25 0x14247344713939e 0x173417d82530a1a 0x1504474471b9a6e) (w 0x1c6c43f4541939e 0x22a238dc14902aa 0xb3c1618867186e 0x36442db84ee8587))))) (q (q (q (q (w 0x2cf4161887f0b9a 0xccc2a087250e36 0xb1442d42c393fa 0x122e13d848b10ee) (w 0x57c0e384a90bf9 0x1c341b1811d083e 0x184447444ef8e16 0x180c3d684ee8b6f)) (q (w 0x273c70c90450cb2 0x13be2a0871f0a82 0x147426a812f1b29 0x107e620841e8a83) (w 0x1eb412d854110b1 0x273c19986e11c32 0x1d7c3c486508a83 0x17742e6c7350e9e))) (q (q (w 0x11c40719045042e 0x240c70c86e105a6 0x1c4c16187ad139e 0x96c1998287167a) (w 0x85c2e6465193fa 0x386423887ad04b6 0x273c19986e101c6 0x17744fe8333050e)) (q (w 0x96c4e78e19208a 0x16c6608a688b9b 0x386423887e70b9a 0xa1c4e786e101c6) (w 0x16e4fe825b0666 0x11c43af82170e69 0x273c19986e11c32 0x1c4e65a815e8b9b)))) (q (q (q (w 0x2fc46f80ff0a6a 0x133429d80bb0a3a 0x52a07fc7350ede 0x2d1c32781ef0a26) (w 0xe3c47a80ff0616 0x242c4588887042e 0xb4c1628099059e 0x16c01d85cd00c2)) (q (w 0x13bc16187ad208a 0x38642388651167a 0xa1c4e786e101c6 0xee4fe825b0666) (w 0x11c429f85410e95 0x38640f983330dc2 0x1b4202dc03b139e 0x1344001406185c2))) (q (q (w 0x72c3f3878909a6 0x1eb44e78a830b22 0x40420f400383e6 0x72c02080bf0056) (w 0x1dbc3d6825b1506 0x11c43a787890e6a 0x38640f983330dc2 0x2fa015c03b139e)) (q (w 0x4bc184830d06da 0x1f9c02d802b0002 0x96c39a876f0b22 0x11c401d81f30f5a) (w 0x273c70c83330dc2 0x365409780028003 0x3864370800101ba 0x1eb44e7833304b6)))))))) (q (q (q (q (q (q (w 0x13bc47780018076 0xae22d8d828007 0x35a01dc2ed1455 0x99c7f040419d8a) (w 0x26609180fc80b7 0x16f205fc91b0475 0x13ca07fc5851dae 0x5ac1b0410187da)) (q (w 0x7ce5d7804a8297 0x13b2143c9d10d79 0x1c9461c42c587da 0xc363018b8a8613) (w 0x2aca1c7c2671c1d 0x386a20fc26706ae 0x19840ad43c5878a 0x1476005802889df))) (q (q (w 0x213a2a0c9d911d1 0x164645488ed06d2 0x16cc21a8df91061 0x114401444358b0a) (w 0x7740ea80cb0182 0x34fc2cb82968b9b 0x61c76982db1372 0x126c44a459784ce)) (q (w 0x2d6476a8eca8937 0x2de41e38d108c9f 0x255420088488ca3 0x14ec24284770dc2) (w 0x13cc27b84cf0d66 0x9841a483f110fa 0xcb410289811112 0x3ca452d829910f2)))) (q (q (q (w 0xbbc285807117d6 0x81604988770126 0x1adc080c0710201 0x156c5f243499d8a) (w 0x142c1a482048803 0x1adc2858100840b 0x36fc45641019d8a 0xb2e16588a88da3)) (q (w 0x4047944205840a 0x1c8e1a48f288e37 0xcb41a086e11185 0x1f9c37089ac8e57) (w 0x9843954735939e 0x1afc41a89cf0e6a 0x255429d84cd065a 0x1acc14c8beb08ee))) (q (q (w 0xfc427984f7177e 0xd2452d87231302 0x81403882ef0a16 0x184410942059152) (w 0x45c12442998dba 0xaec2f382b68693 0x21545618b0c8bcf 0x1f416482aa8e47)) (q (w 0x156c23988dc8557 0x21a403e827688e7 0x1ab4677472b91b2 0xb2453d8cad0fd2) (w 0x1cd61ff817300fa 0x148c2908be50411 0x8263f7884910aa 0x1486448873510b9))))) (q (q (q (q (w 0xa239fc4cf1125 0x143443341d383a6 0x19b626c866c8e93 0x4cc662844f1d55) (w 0xbc26c8e8f03c2 0xe5401447518012 0xc94649845311a2 0x2a0c4844395819e)) (q (w 0xcac5de85668eb7 0xc4066811d019e 0x2432066c4d91b06 0x2404450888b1a02) (w 0x20cc4fd89af0df2 0x4ca2b3c6c1106a 0x47408d823d072a 0x3360668d8309b2))) (q (q (w 0x3344cb837b1925 0x1a52066c0cf1b06 0x4cc6ad8e8f03aa 0x33406784d908b6) (w 0x40c443411d86f6 0x242c45888f5113a 0x5b439d904515c6 0x1a0c35184c50e12)) (q (w 0x7c26c8727003a 0x1c94402401d957a 0xc400f8479003a 0x1c940a3401d8582) (w 0x159c52c41038d92 0x18dc2798de905f2 0xb042dc85b507a6 0x27f42948f26828f)))) (q (q (q (w 0x15c3608835139e 0x90c37784f314b2 0x740818727028e 0x46c2ab802f09b2) (w 0x4441db82c1003e 0x36e430680e0803b 0x23fc44f89ad061e 0x20d44e789fd0a52)) (q (w 0x144417c8a590d82 0x11e435140e18582 0x3840b4842b084e 0x139436583e10e4e) (w 0x1b046a340e18a76 0x212442189f3135e 0x1a8c31b8d810a52 0x2c643938709098a))) (q (q (w 0x7470b81b305f6 0xe4c1db82c101c2 0xd0c34a81fd03ee 0x152c2a3852b03ce) (w 0xc0429d85491d1e 0x1ad41fc803109b2 0x33c0178e0d04ae 0x1ecc088855706f6)) (q (w 0x7c0668009023a 0x7dc6b08de8803b 0x1d4475586950046 0x1bfc22784f509da) (w 0x1364088801d0266 0xfe40668009019e 0x13ca00ec11d06f6 0xedc02780a9014a)))))) (q (q (q (q (w 0x383413786b5023e 0xd0c0668009005e 0xc426c85391692 0x1a544cb81f7023a) (w 0x33c00e89d50a8e 0x1b0447540a586f6 0x23b4294884913e6 0x38611288048153)) (q (w 0xbec28486cd0d52 0x40e16083b30152 0x1c94363816701c1 0x6b447540e1803e) (w 0x40c1dc80e10152 0x7dc05281250316 0x151c1a1869503fa 0x265c028853b0a92))) (q (q (w 0x1ad400e826f13aa 0xdec1fc811d1c1a 0x33c01784d9003e 0x300200ec0cd0012) (w 0x7ba028c6b50812 0x57401d40a581ca 0x33628584f68153 0x3861df81810861)) (q (w 0x5a2081c6b70789 0x3ac400c411d8b0e 0x385c7504147898e 0x18020b4c0330d72) (w 0x17ac1df416d8cd6 0x16140b6418b8be2 0x6ce69584f0835b 0x129a0f3c2f31de9)))) (q (q (q (w 0xabc1df41f784ce 0x2d7c37381e683fb 0x326473641e780e2 0x9c42f3423d9a56) (w 0x315209ac1350487 0x9c61648083158e 0x5e2157c2c9128d 0x9020bcc7570ef6)) (q (w 0x57a120c4a9095a 0x3372179c033005e 0x6fc6c1430f84d2 0xe565c8878c8727) (w 0x51e0e88ca3028d 0x24720e8ca290e8d 0x7cc4d443b38c86 0x7ce17289e106ee))) (q (w 0x9440ea86b11f25 0xd2423443c5804e 0xd2638e89c91cbe 0x32ec1c3824102bd) (w 0x27fc1a485090bae 0x906576871d0502 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1878070871990951989),(1,229256563482677),(2,981874339568910491),(3,981891931754954907),(5,873801142919995547),(8,13909390027611965939753),(14,14698373279),(15,2089179),(16,224855228514332),(21,1058466322579939507),(22,222656339492894),(27,13020446739),(29,102816485286052),(30,104575551794423932041486355),(31,1603410122285318257),(32,112163206635689),(33,1148518522038804630),(34,106663500800149),(35,7010609527555859275943),(36,116011497177237),(37,119857237680279),(38,129758010237125),(39,124257028997271),(40,8892402627246401544371),(41,8634112161074939969691),(42,77077581330124838243049641),(45,103366375415956),(46,92367500042293),(47,93091900048575592447320089),(48,8560329682332281020580),(49,873797844385079445),(50,106663500783765),(51,1153061707239243950),(52,1860045475479511093),(53,9335047899631167250581),(54,99517077889177),(58,3948026620170555809817),(61,2877989338365145849879),(64,17114833131),(65,11437553315291949621273),(66,77380550681814691420242096),(67,1135035760232996921),(69,873798943896756375),(70,1121528814070898742),(71,107214598766743),(73,110513066680473),(75,107898658781167084682641433),(76,8117414156583860125844),(80,72846488539946319787458718),(81,130307631521961),(82,418884248469479468),(83,990907379897016471),(84,102816485286051),(86,1053937981793280162),(87,69823841733316148160954516),(88,1085498917742534847),(89,574473698879455158262861996185),(90,65289152424641976887066760),(91,72846340961476386118508697),(95,115463631965613179963539496),(98,70126220951334574999658665),(99,819750801170038951),(101,873801142920011931),(102,990902432094691476),(104,309512817329053221160864653332),(105,9445588746436856766617),(106,1148547663124029642),(107,112162334195881),(108,8855491066420986871864),(112,1044962121304572073),(115,136905305702511),(116,8855256894083771007033),(119,1153061707843354811),(121,1153061707239088311),(127,1058472919313989790),(128,110513066762393),(129,116010624819353),(130,4686017986908295602207),(131,115463853326510728799469599),(135,9445872506751975620760),(140,102816686727334),(142,8523341629039725543619),(144,1630372891680661578),(148,6789217068525009748120),(150,195720317820963),(152,12483723315),(153,990912328639266975),(154,828762947824410776),(157,121509659377820),(159,77682892826165798889537686),(161,8781690619463602692265),(163,9187518980838674210968),(165,1085496718383702055),(168,209465488687166),(171,1603343596663513133),(172,22971509232241996432949276),(173,1040444775902650537),(175,14966964382),(176,1121524965579645097),(178,1148557009912381621),(179,1121528264315855017),(180,70126220951339524345479336),(182,8671010170416118972586),(183,93696437038120666986373161),(184,1121528811789656217),(187,229256563875893),(188,23576045938032805247467550),(190,11363739314099469885459),(193,130300248866852),(194,113262516986030),(196,107214598815895),(197,9187518980838741311640),(202,1062978719441445059),(205,69827377897575),(207,7527100343922078220436),(208,76171182144862937689948357),(209,636371306413447634792993857672),(210,14027415752),(212,1144051210657775835),(213,1040456321110311093),(214,1058472919918264490),(215,8781690634857772032165),(216,1053962723825098924),(217,8117540285413456257186),(218,846779546229620895),(219,8560118013149727498376),(220,594249001847615632919595925564),(223,909835989534924979),(229,6369414459848786694579663816376346),(230,14966964375),(231,8855491125801930940616),(232,373840553466675228),(233,1058458074095050908),(235,596756921559801500884354351273),(236,1058459173606678686),(241,16712081609),(242,72846303856305310170136739),(243,9482765986100617224345),(244,8892389092256921264297),(245,67103463590368790980288686),(247,418884248469340188),(249,9445854481905891106999),(251,103366375415961),(252,8671010170415783395503),(253,9334971342286396809370),(254,139103053701301),(256,77380144857966262831521965),(258,905323592807555193),(260,8518926508086080329871888023478324),(261,120408604213307),(262,572023680512254008),(263,115463336817676664395079716),(264,10920972421984172711972),(265,115461787800152708001693806),(267,208915598319661),(268,8892402627246200119465),(269,1612345298024710191),(271,589329584920706775384660967586),(272,136905372786869),(273,8634058111282476023921),(274,70126220951332925597876386),(276,846779546229661850),(278,136904768422041),(279,886468435455337409074866700343),(280,1049465171914481850),(281,9335124487216131694765),(286,5050889499042371935907094809731221),(288,9408961005856253976744),(289,828762947891519640),(290,127008828203157),(291,1148519072331514006),(292,16040845470),(294,7010577996310549627037),(295,130303403532450),(298,1080995317913796831),(302,229253677752355),(306,1058467972921122988),(309,4464621033075925188664),(310,3984978655112862277673),(312,38387564218842734068572185),(313,572019281995980873),(315,69826371084310),(316,8892389116447317893159),(318,126035128889809657284673589),(321,1062978719843958959),(322,1058470169394167970),(323,68727597785148),(324,1720444882751307807),(325,139104932552885),(326,8744747601617699045531),(330,990912328639307975),(332,7748821379800439811410701142835292),(336,9371999915327724838936),(337,1067474072463098061),(341,11437260579116140511257),(342,6288121451134050830933541947629593),(343,93695551328666362029875225),(344,6752323574330410852500),(345,100617461989529),(346,139654084739197),(353,1878137942200246325),(354,990910679371817155),(357,100063678767145),(367,1121523313090666649),(373,136904768413849),(377,1826991),(378,8154433773561278120084),(379,136903895982233),(383,136904701190297),(387,104465887043750),(388,136905372786872),(390,139104932552813),(391,104466155479210),(392,9150575967940103405749),(396,855785096552456355),(407,72544109439017634902868104),(408,1121523313023557785),(412,1711436585461260333),(414,210015244501039),(415,8560329700476370624707),(420,140204444180661),(421,119859318284469),(422,9335034388832285180068),(423,129207314636983),(424,139101912670395),(428,69825095778326),(429,819750800968704165),(430,8117553791813284987029),(431,3615971700101714714649),(432,1085496718383702182),(434,1765453939111059511),(435,1058467972988494019),(437,1720444884227678255),(439,1720444884227645487),(440,1751970081485447198),(441,8892402627248079364297),(442,4169464116846073954334),(450,1148550411903099087),(455,140200014946470),(457,909835989534859443),(458,6287735160944980050885271418634268),(459,1878057675569782834),(465,8892389116999288594608),(466,140754468823227),(467,9150575962442276470932),(471,16712007833),(473,14462819373070820950046),(474,1720477320760508471),(479,1728674),(480,115461787800179096549769343),(482,4888645093211030801216187688919208),(483,11476992165),(484,229252805451826),(485,9445818464107210006697),(486,15385413319322950934635),(487,12765570287405265166362),(488,229254751805490),(492,1720477324451766366),(493,1058449279075770522),(495,140204713124027),(499,16040845463),(501,72846562344937012598333609),(507,188022797180995),(509,1540300897052647497),(510,1860040527677186101),(512,1720444882751283255),(513,1720444884228038747),(514,129206710657187),(515,9298240003517442941000),(522,1058448729051619482),(525,995414278999220372),(526,812122518572179546708199587848),(527,139100503318692),(528,102816619503766),(529,1062978719843999914),(530,1062978718837366954),(532,77380661375806427918753982),(534,1324112719359836199),(535,846779546430947482),(538,5111761503278835211113860129456328),(539,7010586999661312336025),(540,1153061707306221726),(542,1153058409979633817),(548,1711436583984865309),(559,8892402629997261095101),(562,77078208564476932827447448),(564,140204444598459),(569,9298240003518650900575),(570,170982581715006),(575,77380144857964063674138800),(577,102266662355071),(581,819747501359177781),(582,23021215670419010330136817420553410287189692424242),(583,1657386792527847503),(584,4056932585312494636480367595782194),(585,463922444169191462),(586,1042418057261363043209350627381),(587,16108044397),(588,140203773485214),(589,72544183289032228486840402),(591,9372081028507381202968),(593,9445818463006825767088),(594,1153060609539662011),(597,71335294344911141041881258),(602,16980582619),(603,1153061709319413913),(611,75264155491030419136331912),(612,188022595510297),(618,218259165700130),(621,76473229051250617154494617),(622,66527634874418),(623,8191345281054740480152),(624,13135225823437870047268),(625,8892375605648435757214),(629,8486524692189158899862),(631,8892407130844820840617),(638,11437355163505415086118),(639,71335294344894647226482863),(642,918837140468826260),(647,16712081561),(652,208915598368813),(654,7527145383217088184475),(655,20771418766623103065175181218470658098),(656,495230422984308882525502472233),(660,208922913775708),(662,9445800440359764328632),(663,103371643980144692064665682),(664,65289410674559257953902742),(672,16711491696),(673,11437553315291949621270),(679,8191345281054807646370),(687,4686017992405652463672),(689,210015244656719),(692,7158165462447820128407),(693,17047478490),(694,15168061602),(695,129206710608035),(696,1148557009912447166),(703,7708211955759178689984393063948379),(704,229256563843149),(705,139650057699387),(712,76169041822583750749028411),(715,8560329685081529950377),(719,1029999966556452750901104680985),(721,7010605014608973611157),(722,9408924945719328317593),(723,1071985918628880557),(724,69293758047160790948467864244087668764),(726,9445881487010645278889),(727,9408924945719529644184),(728,15385413320422663889003),(731,16107151469),(741,136905372393625),(742,8670884048183659585691),(744,124258908389557),(745,9187455937040960684181),(746,1058461374173585557),(748,104465887043623),(751,3732416506927949220889058504548372),(754,1153044112771252383),(757,9187518980838741270680),(770,72846562344937012799799465),(772,13577312605488443662409),(773,15168397490),(778,115463853326546462927396895),(780,14021182889409192509485),(783,70126220951325229083672742),(787,126456052408487),(788,2072817),(789,14094924830806597451855),(790,138554573168874),(791,1071985916682657955),(792,7158183478496469598370),(793,140203907670203),(796,4464593996081776746537),(799,1148547113099706558),(800,927842690590482582),(804,217709678387246),(806,1720563082667376671),(807,596757225156504627076310384793),(808,9334908288042718789780),(809,33854018603831621241389086),(817,66527030894642),(819,14094456518568361812030),(822,8117553784117240676506),(824,14094456518576549838907),(825,8043600170235793784894),(826,1040456320841851048),(827,140203236221103),(828,1540300897656430617),(829,1080995317913796767),(830,17114800152),(831,628946084214071732561583390922),(832,103371791473002248791613465),(834,7600905337914900496554),(837,71939757254701411655188634),(838,981889733067243675),(839,8117540285413456101529),(841,999919527893114955),(842,918838790138970266),(845,990907380232790169),(846,8523224525002509721750),(847,124258908389563),(848,1144046255204180077),(850,3800452662634016628791),(861,69823066997088299727077529),(868,9187527991886756577440),(872,13135135722857952624676),(875,990912328639299786),(876,103366375415972),(884,1139547607674609832),(885,8523413686082866700457),(886,1058472920723415221),(888,571996610686721521227194974366),(897,9371765736944067092537),(898,1794174),(899,1058445430181085333),(900,65289742797031673011863704),(904,4612231004014105788445),(905,1004423677880811674),(909,110513536540825),(913,210563859537993),(916,213859441066002),(917,69521278092874284641599543),(918,216058464321554),(919,26374594578),(920,218257487577106),(921,229255355711538),(922,3800398614489477750809),(923,224855362748446),(924,8191345281054673428652),(926,3481897),(927,119858847703092),(928,1085496718383702214),(930,3252489),(931,213310356422684),(932,16711884824),(933,217708402933788),(934,17047380063),(935,222656205258780),(937,213860246470686),(938,1765480878152605755),(939,217708537167902),(940,231453774987314),(941,14020660539472852377660),(942,8892186430823445373088),(944,129206710624419),(945,23576045938027306682605586),(947,3449113),(948,3514649),(952,3137883),(953,881445951957044213214049804316),(957,3252519),(960,1121500773102297238),(961,544992184458739750),(962,3219755),(965,4686036005156035461182),(966,2804125800877313556508),(968,113945723074669279076343849),(970,4464364296557258154004),(976,3449143),(978,113811936993429),(979,3547447),(981,3383611),(982,3416379),(983,11363460092572981239833),(989,139100771770522),(990,13624737989),(991,3416411),(993,990910679371833544),(994,3252549),(996,1711436585461309485),(999,3449161),(1000,3481929),(1001,3187019),(1002,3219787),(1009,231453506551830),(1011,229254751731762),(1013,3219805),(1014,881445952768691939758376714258),(1020,136904701452472),(1022,544994935116857380),(1023,3449189),(1024,3481957),(1026,139654890127590),(1028,1715931938080702502),(1029,7010609525906256240800),(1033,3416427),(1035,6789217068525479542932),(1037,38085258972482823352860702),(1040,15385070979222629425188),(1041,3481969),(1042,10805797016),(1046,15385066499264246931511),(1048,76171182144862937689981130),(1052,9372081028507381448758),(1055,3615985221895981555737),(1058,1720444884228071486),(1059,4612194957624632320041),(1067,106663500767381),(1128,1058450378587398298),(1162,1071986469458452675),(1166,215509513912350),(1169,1720444884026351671),(1170,104466155479194),(1172,139104127639708),(1173,71032730672951778725888163),(1175,2941049),(1176,3383607),(1177,3088695),(1178,2804202360970796040210),(1179,1062978719374139562),(1180,67103537305263849730162838),(1181,216059135492124),(1183,8781708649255677542556),(1184,1139541013624758459),(1185,855784546461098150),(1186,129208120131762),(1188,11437260579666835947545),(1193,3481959),(1194,8707921672961711882405),(1197,4464382312605236477972),(1198,1860115304400543806),(1206,1148554810352263390),(1207,16040845503),(1208,3383659),(1210,1630371791967707210),(1211,1085496718316355754),(1212,1630365194897940522),(1213,1071985917487964323),(1216,13691756725),(1217,76170997623371307947630762),(1218,195720318345252),(1220,9298240007917838835907),(1222,140204713017525),(1225,136905372795061),(1229,63475763668198435427893396),(1232,544996034964029478),(1235,139104932921527),(1236,103366643867802),(1237,4464621033075992297528),(1238,138554169589859),(1239,3383679),(1240,4686017981958144327735),(1242,4686017992406457630776),(1243,139104932790456),(1244,1040432131384615062),(1246,16980213949),(1250,104465887043734),(1255,3416445),(1257,563016480049299512),(1260,16712081577),(1261,140754200354985),(1262,990910679371849923),(1264,102816686727318),(1267,227057674633295),(1269,9482482240632663720090),(1270,1603350194404778020),(1272,25569468472),(1275,4464440851152175808532),(1277,3416421),(1278,3416373),(1279,140204444418229),(1280,210015244394575),(1285,3137657),(1286,1153061707843354831),(1287,8781695141208057634985),(1288,1612358493171146790),(1289,196819494158374),(1291,1612358493171146822),(1293,140200014946454),(1298,71939794188723605458084010),(1300,26106028066),(1303,1080994218401947820),(1305,2877975834164675854366),(1306,1067457577842262189),(1307,3383639),(1308,3449175),(1309,4685981958111276712009),(1313,1139539913106489500),(1319,7748648061243099940566988172492855),(1325,1139511872942653588),(1326,140754602934455),(1330,8560329682332281020552),(1334,1540287703718445129),(1335,8781690634857973596329),(1336,8707912662465063354578),(1338,140203907727543),(1340,846777897163456665),(1347,1711470125062791276),(1349,103371643899063402742136914),(1350,180324806451208),(1351,1603350193397932105),(1354,1121499673590669476),(1355,112162736890010),(1356,66527702081572),(1358,1022421581367271574),(1360,1040445327000658083),(1361,195720318378020),(1362,136904701452441),(1363,66527702040612),(1365,140754602934383),(1367,1720444884228071518),(1368,102816485318825),(1370,1878129702909657138),(1372,990907379897049243),(1374,15705358435),(1377,3449191),(1380,4868347812307238553694265598763058),(1382,195719647174733),(1384,72241988714110318246510746),(1386,1153025970023932053),(1388,140754602672239),(1389,140754603065407),(1390,855787295844262058),(1391,4169446102448839639090),(1392,572023680713678942),(1393,563016481123303480),(1394,209465488818270),(1395,4686036005156035477596),(1396,4686036005155095937084),(1398,140204444573918),(1399,68727597834332),(1400,563016481458847800),(1402,1540282755714572313),(1403,3615985221896719786039),(1404,8707921670763829485747),(1406,140204712902839),(1407,1032509096227498427315477397611),(1408,9298240005711365873700),(1409,4058747620860099182665),(1413,1603343596931948585),(1414,196819964190793),(1415,13624737991),(1417,9187559540726466937017),(1420,7010609521507941212313),(1422,837767947586076827),(1424,1657393389933281360),(1427,136905372663989),(1429,136905372786904),(1430,140204444418232),(1431,873798943896707223),(1433,124258908332215),(1435,68311909709049317496742046),(1440,140203907670238),(1442,441404446032314418),(1443,38386272807148185243189276),(1444,128656686538949),(1447,102266796671027),(1451,1153058409979224233),(1452,100617260621977),(1454,1540282755110805583),(1455,16980353196),(1457,210015244181535),(1459,128657827389637),(1460,131957302050973),(1461,1040435979809480854),(1462,11585127268431583174682),(1464,13135541006139197554724),(1469,1058450378654703779),(1470,8670825501939333439642),(1471,563016481123041336),(1472,210564866211900),(1474,855787295844130979),(1475,13577312606038266601520),(1478,855786745484361789),(1481,1477288985042165830),(1482,9408879933363896836265),(1483,188025011920966),(1484,98966449619093),(1485,13909417057456738754619),(1487,11437481256048577101871),(1489,1720475121737383995),(1491,8781713157805590569165),(1492,8670825501939333480621),(1493,132507057873052),(1496,3088747),(1497,17114448063),(1499,65289410679062857379946644),(1500,93701122785877303921459262),(1503,15906611389),(1504,210015244476478),(1508,127006143865001),(1509,136901748498596),(1510,1612350796187099209),(1511,118761350267037),(1512,9298140916629731115204),(1513,1071985917353828522),(1519,15772180658),(1520,589328980125760083292073820354),(1522,1720444882952609847),(1524,195720318378052),(1525,12550840473),(1526,8781708649257691111597),(1527,13135225823437870047300),(1530,115461271264297046370148446),(1534,122607761555607),(1535,8338932739496235008195),(1538,8670987650768714547362),(1540,8892402629444485013660),(1544,819747501359702073),(1545,1540282754305286169),(1546,101167217918109),(1548,11437553315291949621286),(1549,17047437407),(1551,1693453527530406009),(1552,66527366365234),(1553,1724932538856038453),(1554,188574633656412),(1556,140754468823260),(1557,17181909145),(1558,1878054926186668085),(1559,17181941995),(1562,140754200355017),(1566,126455917600820),(1567,13208440772759499759657),(1569,31132717844412317951049746),(1571,102266595188891),(1574,1720444882952609823),(1577,131956831412335),(1583,188023938105423),(1584,1603340845535633449),(1585,6936804533563976655011),(1588,999920078253867035),(1590,129207314702514),(1594,128654940856372),(1595,1121499673456427156),(1598,14094370921041806483550),(1599,16107839691),(1602,140754199969945),(1603,11363464596172608577555),(1605,11437233557518980341782),(1606,1058453127299514548),(1610,28714792440736857998065692),(1614,1873557925038669862),(1618,8117553796212875288733),(1621,3800349060048760324114),(1625,195720250826797),(1626,120960977592474),(1627,16980582635),(1629,1153061708111863998),(1632,26106159122),(1635,544994935116832809),(1637,140203907670199),(1638,544989437088956466),(1639,126038708035597594008600683),(1640,115463853326510728799469615),(1641,68727597793340),(1642,1062978718233223331),(1645,103915862737067),(1647,1139515171880190122),(1649,851249057170817080),(1650,66527030820914),(1653,2804179850670448672796),(1656,932356736383549611),(1659,3800452662633815269429),(1660,120960977502356),(1662,1477231810236194886),(1663,14021128846211247677481),(1664,1603350194001715241),(1665,1630372891680661546),(1666,1121523315305283753),(1668,71335294362929935181734050),(1673,115461271246282647860666462),(1674,1148548761762881719),(1676,8781708649257691013290),(1678,75264303276668684913254568),(1679,1153061708312830135),(1680,213307940339721),(1681,188025011920918),(1682,195717969240100),(1683,888908051670394315427178987627),(1685,106664775925909),(1687,1711436583984922653),(1689,10403119255),(1690,1062978720179380399),(1693,139100503318676),(1701,102266259726501),(1705,66527634800690),(1706,210015244632155),(1708,130305551278274),(1710,995399983804268701),(1713,140204712886453),(1717,122609707712663),(1718,544997684500004920),(1721,140204444541097),(1723,140204712976559),(1729,13020651699),(1730,112162871140533),(1733,69520023853916902279889046),(1741,124258908332213),(1742,1144028117624897718),(1745,57430913249739798144680103),(1746,4685914397517648683061),(1750,69822948220969),(1751,124808261599429),(1758,1022421581300048022),(1759,195721459228708),(1761,66527030706212),(1765,66528037658660),(1766,1135019818724311220),(1767,1040435979809603753),(1772,1540300898462031945),(1773,896301837887633380293108015195),(1774,70124486750212318741995656),(1776,94569275646117),(1777,828761849184362533),(1779,1121500773102297254),(1780,878300893853974677),(1784,1720571878760570927),(1785,139104060407995),(1786,188572821504050),(1788,113263322398919),(1792,140203907702971),(1794,11437233557519181594643),(1795,103912238424172),(1796,8781713157805590405283),(1797,855786745887121574),(1798,70729171052474814881349786),(1800,17114800281),(1801,31133455745708161044389913),(1804,1711436585125765173),(1806,1148520721666203814),(1807,8560262141533687939208),(1814,14131034722310701424747),(1815,1153061708111470767),(1817,1076482920313839767),(1818,842274297670394025),(1825,8670960626971926872218),(1832,38387453497865138430525490),(1834,855784546461147305),(1835,9372081028507381432372),(1836,873787398823288983),(1838,138554573168797),(1839,140754602934459),(1840,88255385108873683681992741),(1841,544994384287326263),(1846,107212988154007),(1850,4686036004055584063548),(1851,71335294344902343740719266),(1852,8818115693112566972478),(1855,126456052383783),(1859,13355938164705535516714),(1860,122608030015637),(1863,14832853164),(1865,1085494517682479270),(1867,8892389100502520152220),(1868,132507192090782),(1869,1121499123834806441),(1871,945824577541351404649922805790),(1873,9408879925118163730598),(1876,1044962122311262411),(1877,13691756731),(1881,9335110951675620638893),(1882,8781708641010212880551),(1883,139654084771951),(1886,140754603065503),(1887,102816619372694),(1888,139104932913321),(1890,13020602547),(1892,1080961229026295973),(1897,1040435979809628329),(1898,132507192058014),(1901,13825990839),(1904,8892402629447102455981),(1906,1040432131183288470),(1912,13020618931),(1918,8892371076208338976904),(1921,842270998262964375),(1922,418884248804884508),(1924,136905372795063),(1925,71939277558298949392384158),(1926,945893793783976132502522200126),(1929,986394981894971547),(1932,74962256307203669542961260),(1933,8671010170415783207082),(1940,103366241173657),(1950,66195846807381092850811042),(1951,8707921672961711890605),(1960,127007687352483),(1966,138554573144173),(1980,1711499815500619836),(1987,14698569890),(1992,986394983572717723),(1996,13135135722857952739382),(2007,828762948898160788),(2008,918833841732616340),(2009,13208949749344904855720),(2020,8670969634721742938274),(2026,66527702114372),(2034,824258248886730900),(2035,139650460450984),(2037,106663500816533),(2044,918840988155527317),(2055,124258908389559),(2063,8523251547150365376687),(2068,8523323606392395554974),(2070,127007687401635),(2075,8117553791814291906722),(2077,70730278001244872233148578),(2082,15704498285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2438119 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa061f884bd0881 0x7060e081ff0385 0x7040bf8b2f0169 0xa040148e1f07da) (w 0x14c205ac01505ce 0x6dc01a40898112 0x2d600a82e7016a 0x6de20584c1087d)) (q (w 0x65c313865d0bf5 0x70617c8bb6832f 0x13c20e1cd6d11d1 0xb443ca42818d66) (w 0x31617080c485cf 0xf861ab80a30de5 0x23aa0e0c06f0381 0x18f465b8b0d125e))) (q (q (w 0x23a447788e51192 0x219a1fcc0810c52 0xac336442785a6 0x152452180c9194a) (w 0xe84328402b89b2 0x189460a807301ae 0x10ae1348c2f1252 0xd341d0806b14b5)) (q (w 0x37cc5af81d51d66 0x30bc134802b0856 0x2c34472402b86ae 0xbbc53c406b9192) (w 0x34e1c380d2869b 0x1c3c38586651765 0x3be0778c1a870f 0x17f479e81a50401)))) (q (q (q (w 0x188c0ea85a715f2 0x136413284051d32 0x95c4a241a5803a 0x306c2ab8c690616) (w 0x39b442b42018dea 0xe8626c8d1c8617 0x15fa215c0ed0095 0x10c630388151092)) (q (w 0x273c4098ddb0db9 0x247221fc577103e 0x145c4ba44418f0a 0x10fc34344798dba) (w 0x10fe46b85571556 0x39c3438aff103d 0x23a4178855711ce 0x111419681b8894f))) (q (q (w 0x23240868609076e 0x144c17b87f91cda 0x123c17886f51836 0x6342b483c311d2) (w 0xd8c3ea8de70f02 0x123c5d188450eaa 0x2bfc11a881f10a6 0x155c2c182f1094e)) (q (w 0x239c2bb80e70c22 0x239437a8c1b02c2 0x366a11ac8e90336 0x1b7217bc2f10cea) (w 0x25c442581210d26 0x225458587fb1002 0x8d445c84d905ee 0x155c473816110fe))))) (q (q (q (q (w 0x239430886f51836 0x7aa090c8e90336 0x1a7c22d816d1e36 0x78c0d241eb8b0a) (w 0x23940cd88e90e4a 0x99426c81d503d6 0x69637a8c1b0aae 0x23a44c989d90b05)) (q (w 0x155c47282310336 0x7ae45c86f51836 0x3c246468169081d 0x27640f185bf0e82) (w 0x10d2118c5850442 0x248c10086370a8e 0x1fe40a388a906d2 0x120c17d82ff0b8e))) (q (q (w 0x386442988430f56 0x1b6c44a80010666 0x8c447486111172 0x306c0d284d903d6) (w 0x39e441840018dea 0x22a429d854706d2 0x3b14133845b06ce 0x8c447486110002)) (q (w 0x13640f585850d72 0x1bd460d86db0aae 0x2bb447781a51172 0xc2409040018aae) (w 0x3a3c39c41a58002 0xcac1918f910686 0x5040d28193044e 0xddc599826f0232)))) (q (q (q (w 0x23bc26c855705ca 0x333c64e41a5803e 0x239432381730afa 0x136447788e70aae) (w 0x22e40d288a90002 0x69643f801f0b06 0x14a429d854f09bd 0x30ac68088011096)) (q (w 0x69481681210e4a 0x155c43f85831172 0x136444a800111ce 0x59a0d2c01f11de) (w 0x40d281eb93b2 0x2394245848c834b 0x2344b689d9053e 0x384400086db03c6))) (q (q (w 0x1c7472f88b904b6 0x69444a85571836 0x6e428b851e8403 0x41142bb82011556) (w 0xccc46b800111ce 0x1c7472f88b904b6 0x22542ab81a51836 0x2b0c5e688c8834b)) (q (w 0x239c47488e50862 0x2720dcc8d70002 0x1d1c03d873100b2 0x2a3c546814d033a) (w 0x1ffc3b387cf1b7e 0x11e2006c00d0aee 0x1d4c00688151092 0x156443388c90c92)))))) (q (q (q (q (q (w 0x10fc11c82370aba 0x14240dc8d7310fe 0x1c744ff8e1111ae 0x181c07381a5003e) (w 0x3600088e711d2 0x3447780010241 0x30fc6938c1a801b 0x1662ab86f50c8e)) (q (w 0x23402c838711dd 0x2d5c184887f11ca 0x694178800d0e4a 0x3600088e70aae) (w 0x64a02cc227018d 0xddc1a18141008e 0x68c26340478232 0xc9204ec2fb0b8e))) (q (q (w 0xd1c0f940c78196 0x37a46ac4121894a 0x27842588e32833b 0x1c7417280f30232) (w 0x2b9429441a388d2 0x10540c941a581ce 0xadc1a2804b11a2 0xb941bb81f30572)) (q (w 0x210c4d78d548373 0x2ba100c52903e7 0x18e2c4858700c6 0x28ca057cea91bf1) (w 0xb43c74231867a 0x21f400f888a846b 0xbde21c8a5c846f 0xd21c3c2671289)))) (q (q (q (w 0x33e460283d303f2 0x7e622d858506ce 0x25da1b3c3e50b25 0x1d042c281e3015e) (w 0xd862df836100b2 0x5e20fcc35d03f1 0x86e2ba8a130436 0x1021aecec50509)) (q (w 0x195c1d180d700a2 0x76c01a405184a6 0x360c7c8832b196a 0x6ca0cac01d032a) (w 0xfc47fc41b3877e 0xe8e1df84ed09e2 0x1e844d786fd1771 0x24aa1f2c8491086))) (q (q (w 0x2d744d5427584ea 0x20ec4118c5f091e 0xc8a207c833146e 0x98c15244158856) (w 0x9fc36f4263825a 0x494044427f8b2a 0x22628581c1016a 0x2d62ba862b0b51)) (q (w 0x7061df89dd0365 0x190209acfaf026a 0x3b6c1db8129021a 0x7ba086c2d904ce) (w 0x612218c1f1159a 0x33c428e418586f2 0x7542e68035089a 0x964668443583b6))))) (q (q (q (q (w 0xb8c13786ba8873 0x10ae215832a887f 0xe8a222c26f0d0a 0x1072162c3bf058a) (w 0xe8e1ff87531a42 0x1c64123811b05ed 0xbde0c382478706 0x45c23cc0ed0009)) (q (w 0x58a241cb7b11a2 0x9a414d829705da 0x10a472f448b8682 0x2834033442986fa) (w 0x18fa033c7191aee 0x53c398448d86fa 0x7545af44a58e96 0x12b637984a7944a))) (q (q (w 0x129e1d286e5094d 0x206a263c58d1c11 0x174c27a42118422 0x1c8409044f789da) (w 0x17b400583288243 0x2e9c014450b8b16 0x147e13789448a3b 0x340c7bc81c71719)) (q (w 0x1fec40089711096 0x147c47488e7007e 0x464184818d077e 0xd2c5e482e506ee) (w 0xad408cc8ef04de 0x23439281b8856b 0x9bc14f82b513b2 0x163413a41198232)))) (q (q (q (w 0x51e17f81468373 0x9d61df850d0d1d 0x46608c812111d9 0x48609e842b1709) (w 0x34ca08cc1a30231 0xae470681670a1e 0xba408c826f0632 0x19b20d1c3771d36)) (q (w 0x2a5427a80a71732 0x14a40a483e30a76 0x210c19685950b26 0x23bc4ae8e750ff6) (w 0x9bc26c86b90ae6 0x23b400f800d208a 0x73a053c119096a 0x163c73682eb0b96))) (q (q (w 0x29c1b18e0b0282 0x136435c801d09d6 0x29e0d1811904de 0x73e137901f1c19) (w 0x32d429d81510a51 0x73c1b18389006a 0x29c2c485871f22 0x1ae400f88ef003a)) (q (w 0x23b4006826f09b2 0x6c2053c119096a 0x29c28487f9008e 0x46413784d90d72) (w 0x4641a782e50346 0xca435a8bec808f 0x14e475581d512de 0x390c22c85471d1e))))))) (q (q (q (q (q (q (w 0x136420284d9030a 0xf6c02485d4814f 0x9a45ef834118ee 0x78c25f8be08093) (w 0x395c1af849e8233 0x194014856b0232 0x54646b83631fd6 0x244286841b04e9)) (q (w 0x10cc1f941a3877e 0x8b40938bd10172 0xa404882fd0a1a 0x17cc0a8899b0346) (w 0x15cc2c281d50bee 0x1246c1869f0652 0x32dc1bd8185077e 0x11c454837d014e))) (q (q (w 0x5b432d88048123 0x162c22b831b0c02 0xdf465b818517be 0xe64642867282a3) (w 0x1a7c0488573073a 0x29c1b1804702a2 0xe92024c3bf0092 0x2c472e40918e2e)) (q (w 0x2c63358804814f 0xdf41a2893f1756 0x7742c68941030a 0x6120a8c04907b6) (w 0x10140ee8151084a 0x214c63e40498092 0x110c60d85270f7e 0x235c26680bb12f6)))) (q (q (q (w 0xdf426c88ef0092 0x12ac65b80a7080a 0x163426c868d004a 0xc745ef831f080a) (w 0x133c61140a78092 0x196c2398e570e02 0x23bc46b83630c6e 0x369472b4151996e)) (q (w 0x4ec27a416d91de 0x2eac5e983c50bfa 0x5440b681e313b2 0x32dc0c2837d18ee) (w 0xc4c1b180471152 0xefc0058045063e 0x15cc5ef8f9111ae 0xc74053856d0b0a))) (q (q (w 0x14245e940498092 0x18bc1df84f109ea 0x32dc2aa40a78092 0x4ee02480a71aba) (w 0x54624284770bf9 0x2892053c0a70276 0x24a42aa413b9d56 0x1246ae81510276)) (q (w 0x37a45cc85a28277 0x18041ea84ed0a1a 0xefc35a82691b06 0x4ec05380490c5e) (w 0x2f7c022832a8277 0x12431780a70276 0x2f7c7c8832a814f 0x1ad468c8d828277))))) (q (q (q (q (w 0x12431780a70276 0x40dc1908c6c814f 0x3a3c01a84a9196a 0x76c0ea801d04ca) (w 0x12cc234856a8277 0x142423d81518822 0x17dc09d828109ea 0xa40ed80cb006a)) (q (w 0x11405381d50016 0x15b42c283bf17be 0x5420b6c0490c5e 0x120423e84f30a12) (w 0x32c014803502da 0x76c0ea800b008a 0x17dc1df8bdf0276 0x124317856d0b0a))) (q (q (w 0x68c4cd4151814e 0x964068416d877e 0x15ac08c8e57093e 0x15c2ea806508d2) (w 0x11c454803102da 0x17dc2c283bf17be 0xa429d832d0ada 0x23b40a8832501f6)) (q (w 0x29c09d81d516be 0x1b4a032c0490c5e 0x47a068c3ab0762 0x11a406880fb8ad6) (w 0xc945ef885709ce 0x124317813b02a2 0x29c0ed8065006a 0x133c6fa85008233)))) (q (q (q (w 0x8220d1c25902db 0x24940d1873f0fc6 0x11c46b80491152 0x1c5447788ed0002) (w 0x4644cd8077039a 0x75429d8b5f00ca 0xefc5ef80a70276 0x544317856d0ae6)) (q (w 0x68c44a40658092 0x22a403b89250233 0x15b402381510ae6 0x18bc053813b11ae) (w 0x68e47680010092 0x235c02381191151 0x1d2208cc8ed0002 0x175408c81cf80fa))) (q (q (w 0xefc45481a31336 0x11c5ef81510ae6 0x18bc053813b0ada 0xd208cccb70092) (w 0x3442b584b3023e 0x11ec42b841108d2 0x13b427882c51b5e 0x54419280650232)) (q (w 0x2f7c2b685850bee 0x4ec0ed81d5077e 0x196024862f014e 0x1c9456a86970d9d) (w 0xfbc4c489150052 0x11dc2fc40d1996e 0x4662768bd1090a 0x3d436786970d91)))))) (q (q (q (q (q (w 0x344014872509e2 0x4641f78989122a 0x39fc15440d1996e 0x14bc0e787e90f4e) (w 0x1a641dc82c1099e 0x48c2de80350966 0x276439280fd0322 0xf541e989150052)) (q (w 0x22a41f784e51312 0xc8412b88d703b6 0x32dc4768001008e 0x143428484690ad6) (w 0x1ad46c1831501a2 0x29c0ea813b00ca 0x466024862f077e 0x10342678c250a5d))) (q (q (w 0xa407a811f006a 0x180c2f784850726 0x419088d703b6 0x11a42b58cb711da) (w 0x344286804f0a12 0x75409d8d83062a 0x11c03286b5014e 0xefc08c84f50a76)) (q (w 0xd2091c0490c5e 0x114422b80291272 0x46427a81230bf2 0x11a42b5832103b6) (w 0xc54068850d009e 0x29c0ea813b1b06 0x1ad4024862f077e 0x239208cc04700ca)))) (q (q (q (w 0x133c5a28c3d19ee 0x115c1c983f5081a 0x37a4078811f006a 0x1434027811909d2) (w 0x23b4000856b01a2 0x11c4548cb708d2 0x235c0ed81d5077e 0x1ad4024862f0276)) (q (w 0xc546c1826904ae 0x19605380650642 0x3cfa053c4850545 0x34635a8d8307aa) (w 0x4666c18ad10d3d 0x1a4400d85c70cfd 0xbf436986d50172 0x23c018811b15da))) (q (q (w 0x162c03280470312 0x1b4c58986ce8037 0x35424c8659027e 0x3a6405880348173) (w 0x6c05c856b023e 0x13c41f68b5f01ea 0x4ec1418023179e 0x19408c858b0bfe)) (q (w 0x9da00dc4050092 0x23bc31b80b1839e 0x4ec46b80f59152 0x162c00d84050bfe) (w 0x11c02480650232 0x6fc27280988247 0x35424c866f0826 0xc5400d85090246))))) (q (q (q (q (w 0x4645ef858b0bfe 0x13d200dc04900ca 0x6c1ea85f51aba 0x6e02480650232) (w 0x104c01a866901f5 0xe4c5e784af0a12 0x124032811917be 0x1cac39184068133)) (q (w 0x3a6401a866b0df2 0x22a4477856b023e 0x2e447680010c6e 0x17d404c83ed09d2) (w 0x654379804f03b6 0x3e403780f1064e 0x1014023801b01ee 0x12403281190b16))) (q (q (w 0x1b9c5be8b5e8037 0x1be1d284db009f 0x13b204cc13b126d 0xc9c2ff898307aa) (w 0x36c49a40b98b16 0x141c291857b00fe 0x28e43ac87bf03ea 0x21544298ae715d2)) (q (w 0x22a426788ed0df2 0x38441fa863711de 0xfbc1c984ed0a76 0x7542fa802908c6) (w 0x1bc47680010172 0xf0c0238de90a1a 0x6c5ef826904ae 0x19408c809911ae)))) (q (q (q (w 0x2e5a037c4050092 0x23bc37c88551472 0xfd425784130cd2 0x13942aa84510726) (w 0x45ef80650c6e 0x142404c88d711da 0xfbc06880288173 0x2e402783a481a3)) (q (w 0x1bc06884f309ea 0x4645ef84050036 0x174a00dc04900ca 0x13e27a84ed01ee) (w 0x2efc02783ef0d29 0x9a400d85e9064e 0x194024811917be 0x3a6465b86348037))) (q (q (w 0x19400d80230182 0x1be36583b6809f 0xef205cc2491f91 0x124286882500de) (w 0x1be5ef801b062e 0x1b2408580b9000d 0x1bc2788de9075e 0xfbc02780290406)) (q (w 0x9a420280650092 0x13e00d8bdf062e 0x13d427680eb0ba5 0x2f7c134801b009e) (w 0x15545738704809f 0x24a4476853b0002 0x180c0278d5d090a 0xc8403286370092)))))))) (q (q (q (q (q (q (q (w 0x1be2027c01b17be 0x306c292806f8ee2 0x14ec2aa809111de 0x13dc46b80650c6e) (w 0x101404c82690176 0x17fc1ea84510886 0x2f7c190858b009e 0x357455c40918036)) (q (w 0x13c2ff83d50122 0x1245ef858b0642 0x11c07a404f8036 0x194065849911ae) (w 0x11434f82811f22 0x246202804f0036 0x23b204cc3510aa9 0x306c04c855115d2))) (q (q (w 0x24429d832d11de 0x32c2f984990646 0x360c34f800b1f22 0x124202801b009e) (w 0x149a00dc0650c6e 0x431b844300de 0x2e0463e404f91de 0x13c66a406f8c06)) (q (w 0x457688ef00de 0x235c266806511da 0x2dec05d832d0906 0x6c1df88d109b2) (w 0x142a000ccb70092 0x155c077401b8d6a 0x58405888d68093 0x27640738d051152)))) (q (q (q (w 0x11c6b988ef0002 0x2c4454404f85f6 0x407388d7008e 0x1be0068af480cb) (w 0x1be2048ce2d11d9 0x182c47380911836 0x23bc18481ab01ce 0x41a4834105e2)) (q (w 0x2212048c28b04d2 0x88c44d88fb04da 0x143453883ae8133 0x5a436b40b189b2) (w 0x40ec3de804d0b0e 0x137c5cc8712809b 0x40b4058804d09ea 0x402384d9003a))) (q (q (w 0x235a026c091009e 0x14ec02680998132 0x11c45488ef034a 0x34000862d0122) (w 0x262026c04f11da 0x11c454804d003e 0x1360488001009e 0x225426785770929)) (q (w 0x23bc37c88e710aa 0x13c02388d70e3a 0x34048800101ce 0x2c60268c3511da) (w 0xcbc384853b2075 0x9c01181a5002e 0x6c44778aa5205a 0x1714058801f09b2))))) (q (q (q (q (w 0x23b4006804d0a12 0x136048804f0002 0x13c02380991151 0x402684b50122) (w 0x1240e7816c809b 0x239c2bb87251656 0x11c45482590002 0x144c0268091112a)) (q (w 0x2254680887e8093 0x24631488ed11ce 0xd4747829509c5 0x9441cf83a91b46) (w 0x16fc02780470496 0x266184801d09b2 0x1a9c23f84a1043d 0x11c0f187250132))) (q (q (w 0x136481685bf009e 0x12446b801d1daa 0xc34476401d809a 0x76000801d208a) (w 0x11040e44049900a 0x438e8428809b 0x2ac094404f803a 0x2ae09b80ac8133)) (q (w 0x2252024c04f0091 0x262056c0490516 0xd8c1dd83270216 0xf1c2ca87fb12ba) (w 0x52463b8abd208a 0xd041788b2711de 0x413483491796 0x276431488ed003a)))) (q (q (q (w 0x1abc24840998e4a 0x15f40f18c2b0a42 0x26444c889710ea 0x445489d90e4a) (w 0x266056801d008e 0xbec4ec8b2d1009 0x26da056c01d0db6 0x2b605688ed05f6)) (q (w 0x13c477816700c9 0x13e00080ad13b2 0xd8c2678abd1ca1 0x39c46b88ef1836) (w 0x18a425a83df0dd2 0x26412c801d0002 0x12402780471152 0x232470988668093))) (q (q (w 0x21fc2be81e31856 0x7400088e511ce 0x11c454809904b2 0x60248725009e) (w 0x8f46c5401d9fce 0xcc2023c267102e 0x4cc0fc404985be 0x18a027c45b09b2)) (q (w 0xa3c38340638d6a 0x26600f88d680cb 0x2b659689b71009 0xbec45c8ac911dd) (w 0x41788b4f05fa 0x78c28480ad05ca 0x32dc4f688ec8163 0x219c24d8155012e)))))) (q (q (q (q (q (w 0x239443f8e7f112a 0x7c46b84cf11d2 0xbc417e88a90162 0x78c05682e505f6) (w 0xbc47f340978a12 0x30d43fc871d05f6 0x25e4648001012e 0x3400187e114d9)) (q (w 0x239465b84cf11da 0x25c00088b9112a 0x214c20140ad91ae 0x239447488ef0006) (w 0x1c9438e88ed112a 0x2c600088b90e42 0x21fc47680030b3d 0x22e447485410c52))) (q (q (w 0x219c56f80970002 0x239c61584cf07fe 0x444a88e50262 0x235c05880ad012e) (w 0x321c3d784a4815b 0x27ec4fe88211966 0x2e600688ec8163 0xb0c42940bb896a)) (q (w 0x22e462988950df2 0x12d447688ef0002 0x23b400680ad003e 0x72060c0ad096a) (w 0x2b406089d9003e 0x30603388ec815b 0xc42e82ad1825 0x215442987a11472)))) (q (q (q (w 0x2b400088b917ca 0x211c44a40cb801a 0x16ac12340d191da 0x269c1c180670ae2) (w 0x2b4111801d05ca 0x21fc0688cb7096a 0x72068c0011172 0x225443f82cf0cfa)) (q (w 0x24200ec8e901a2 0x22e470c88490ffe 0x3c241b090450002 0x18a447680ad0b7e) (w 0x31d441f4091803a 0x144c048873f10ba 0x1c9421e80011172 0x16fc78483611152))) (q (q (w 0x7431488ed001a 0x82c46b401d815a 0x7600088b9003a 0x1f9c0b083330e7d) (w 0x15cc2c28f7910a6 0x32c00683e50dfa 0x22a45a788ed06d2 0x51c4ec8ec111de)) (q (w 0x7417f85c71ae6 0x7605680011172 0x22e2037c06f10cd 0x22a400680010d4a) (w 0x264c3928b5708ca 0x25c20b801d02e2 0x2b6a048c62911da 0x2ad43d382a70cb2))))) (q (q (q (q (w 0x1f843f482c900fa 0x24454588691102 0x22a41308221001a 0x264c3928b5708ca) (w 0x25c20b801d02e2 0x18a447680011172 0xed2048c8d7099e 0x18a4476800d0002)) (q (w 0x5ac24940ad91de 0x2b445480470486 0x2d5c6ec8a3910aa 0x25c20b81710e4a) (w 0x23b400682f10442 0x23bc46b801d0c52 0x7411088e50122 0x232023c8d7099e))) (q (q (w 0x1c945ab88a90742 0x18a4476801d0442 0x11d4157408d808e 0xda431488ed001a) (w 0x23bc00088b9011a 0x219c3578047003e 0x25c20b801d02e2 0x743928b5710fe)) (q (w 0x7411088e4808f 0x11c39a80968123 0x219a023c08d0122 0x25c20b801d02e2) (w 0x234023887e811b 0x11e00e872516ae 0x9cc51d80bb11ad 0x23604b804711d2)))) (q (q (q (w 0x22a2048c1650039 0x2c0c57b8ad90706 0xffc00088b90aea 0x23b4006871d012e) (w 0x23ba048c59d0122 0x306a046c091011a 0x235a048c0b9096a 0x235a056c01f099e)) (q (w 0x2b402384cf0352 0x242046c08d0b3a 0x23400688e50182 0x234472400d8aae) (w 0xcb40a486d8811b 0x74376808c8123 0x3d440278ec4815b 0x23402485850d72))) (q (q (w 0x13e26c801d0002 0x3b142d386370b21 0x13c35c853b1d1e 0x136445c8585015a) (w 0x23402388e9096a 0x7c477801d0002 0x22a2056c1eb009f 0x2b443f82710b62)) (q (w 0x39c47386f910a6 0x23b44748867009e 0x22e400f84b511de 0x124006804705e2) (w 0x13e00e8001011a 0x7404680490315 0x403a88b8815b 0x1d602788d7001a))))))) (q (q (q (q (q (q (w 0x17ac056809d13b5 0x105c00c80751152 0x2340248867012e 0x15b203ac01d11ce) (w 0x7402482670bd6 0x25e03a808d0b0a 0x1bf442a8a3900dd 0x12400688b906d2)) (q (w 0x235c00e8001011a 0x1d465b88ed009e 0x902000c0971152 0x1d400088ef1ae6) (w 0x600e8047011a 0x362fd84350bf1 0xcaa00ecd83018d 0x3c0c023c32308f2))) (q (q (w 0x784011804a8093 0x2dac1df40239c1a 0x1684472404f871a 0x2af435f883b12a6) (w 0x23d4404875a80df 0x345431b806f11fa 0x11c195832d022e 0x64c55e813d170a)) (q (w 0xafc0b5801f009e 0x9bc1c682b90582 0x447540478002 0x20d44fd803e809f) (w 0x3c64027803f8d86 0x1143198f5d1fca 0x50470681930b0e 0xb0415f80470d72)))) (q (q (q (w 0x4137838d0572 0x8c20a40458842 0x4844a140239c1a 0x11e1c6826f003e) (w 0x17844418cc71131 0x2af435f88351026 0x18dc3328f5d009e 0x34541718d6a80df)) (q (w 0x3ac751850500de 0x44c0258b37004a 0x1ae402381c7026e 0x38741608049028a) (w 0xe3402280230242 0x38744f5826f003e 0xe3402280230242 0x3ca011c26f003e))) (q (q (w 0x1140118d1f07ce 0x8ac1798d148047 0x7c019838d088a 0x3b400340458046) (w 0x63c191832b00a6 0x11415f8043044e 0x9bc00f8023005e 0x2f43974023871a)) (q (w 0xe1475e815e8087 0x11638f86591682 0x22e42ba82610cc5 0x29d402288e51152) (w 0x380432c801f11ae 0x2bc2d9401f809e 0x34ac17a81b2808f 0x42ed4049877e))))) (q (q (q (q (w 0x14e00085108097 0xc42037c0011211 0x41d340758002 0xf7435a81d68003) (w 0x2362e18219141e 0x235a04bc53911ad 0x3b54046409d8a66 0x2b60ee8434811b)) (q (w 0x67a057c5851e35 0x19841b940b985da 0x2f638c84b68177 0x1902060cbbf0a59) (w 0x9bc34240c785b2 0x34638f8a5c8197 0x152062c5c90189 0x17040db40558b92))) (q (q (w 0x39e76d843e81b7 0x2da075c37f1ca9 0x2c0403740b78b92 0x3b677881d680df) (w 0x43a077c5c10c9d 0x173c02840f38dca 0x3d6163843880a3 0x64c3dd8cbb0045)) (q (w 0xafc195813d044e 0xeb41be842104de 0x235a07bc9e11352 0x3e1c46b40f989b2) (w 0x42e22988d681f7 0x235a087c45b11ad 0x116446b41138896 0x4862a688d68233)))) (q (q (q (w 0x235a091c44f11ad 0x33c46b41298a92 0x32606488d6819f 0x235a061c0c311ad) (w 0x151c46b41338a96 0x4ee22a88d6826f 0x235a09ecf9111ad 0x14d446b413f9e26)) (q (w 0x51629b88d68283 0x11720a3c5130ad5 0x144c23041518a26 0x1e289800682c3) (w 0x32002c5130009 0x2fc11f400d898e 0x16240c6861e817f 0x2cbc34e806282cb))) (q (q (w 0x16242c3826705ba 0x59e26a874a80c7 0x2d9c5a487a50281 0x274744814482d3) (w 0xbc05581b482db 0x10bc11480aa805f 0x13610a804c8157 0x230a0b8c1850649)) (q (w 0x21fa0c4c8b30046 0x3240a2418b85a2 0x130405080b2831f 0xce2e782530066) (w 0x502050c10b0139 0x4642fc40b38192 0x22a416388948327 0x67e0878144832b)))))) (q (q (q (q (q (w 0x68e4fd89cf04fd 0x8ea0cac195009d 0x76405741a58c8a 0x81c0e240af806a) (w 0x5600a85cf1bba 0x166c2bd81f102b1 0x42c01441598b26 0x2dc01880328353)) (q (w 0x161433581928067 0x64e32283b2816f 0x61401a8eab0039 0x17e408c810f0216) (w 0x7669a8585098e 0x6a20d8c1190309 0x30c08a809d1016 0x45c05741a9822e))) (q (q (w 0x42c73b8145013a 0x4f419440af816e 0x19fa0d9c6b50b16 0x162c2fc41b58216) (w 0x18142fc41b7821e 0x6dc604813c837f 0x3449241c98192 0x27408b8b1c801b)) (q (w 0x42c2ff41cf828a 0x1adc63183be83af 0x25540b6829c83b3 0x16342c5863083c3) (w 0x318c69541e38d6a 0x173c00c41eb9d8a 0x5420ddc1bb037a 0x24604897b004a)))) (q (q (q (w 0x54608c809c8013 0x12a4087818503f5 0x290c31280c9031e 0x63e09486f301f2) (w 0x2ba08ec3ed0239 0x290c4948585068e 0x239a012c027004a 0x63412141bd8386)) (q (w 0x7d60bf82428387 0x3320fcc3bf0206 0x175414d40cd87e2 0x19a402341fb97be) (w 0xf5c6ac420981aa 0x6029800109e2 0x18e2105c26309a9 0x5a42764215899e))) (q (q (w 0x5020b4c0f902da 0x6b210cc14516ce 0x98426e41ad9542 0x87e45a88c51202) (w 0x22e44548e6311cd 0x88e02689788443 0x89e2bb82591999 0x15120cecb690339)) (q (w 0x148c0c983cf0fd6 0x133c6aa855b0c9a 0x3e43e1809c8453 0x17a40ed8f0a8457) (w 0x7240678e98845b 0x42e08581450393 0x47211dc7bd02d9 0x53c6e1423d821e))))) (q (q (q (q (w 0x22fc03488fa847f 0x123c084822280d3 0x42655788450c76 0x3392111cbb10d7d) (w 0x67c77842418e5e 0x1614375419f8d6e 0x91e6688e9e8487 0x1652050c1210141)) (q (w 0x4862bb860f02a6 0x22a4472882d1171 0x156c5fa415391ce 0x92e35e8833135e) (w 0xd8c04e8a35145d 0x94655788450aae 0x902132c07f1a45 0x150c0c9807f09f6))) (q (q (w 0x24c408389b11246 0x1fe3608833135e 0xd8c5198dcf00b9 0x156c3268bc1067a) (w 0x944473405d853e 0x30546f980070483 0x2ac017848b1a56 0xec054826916be)) (q (w 0x26bc17683571562 0x19c445c40079066 0x20cc4d78007005f 0xbb40ec88e90d7a) (w 0x674278400786ae 0x832055cdf309da 0x946094819d9d6e 0x13c4055824b02d1)))) (q (q (q (w 0x2ae0ca825100a6 0xfdc19e807b0541 0x14041fd820d0256 0x133407c83bf0e9a) (w 0x26bc51b88c90156 0x65436088e91066 0x1bdc1ec4007800e 0x26bc03dcd551782)) (q (w 0x4a435e80ab9066 0x1c1fc802b07c2 0x4a40c7822a82d3 0x47c1164251868e) (w 0x3c426583d3011e 0x29c6ac83270f7a 0xa3427684f11486 0x8cc25384ad077e))) (q (q (w 0x51c31b83630c5e 0xd1c1288d551782 0x23e02983f90b0a 0x3e4276823b09e1) (w 0x23c03d80a78252 0x1b0441989af00a6 0x1cbc2c9407b832a 0x1c0b4807a811f)) (q (w 0x360c2048a6e800f 0x2b408e800a80f7 0xefc03d8cdf064a 0x18bc2538a430036) (w 0xd8c6298347095a 0x1c6aa8bc10c6e 0x6543608833135e 0x63c0598a428037))))))))) (q (q (q (q (q (q (q (q (w 0x6c094807b81f2 0x6540ce401b868e 0xfb46f484f48167 0x20cc4d7824081e3) (w 0x3c46c188e90d82 0x4a407c8df316d2 0x1c0ca801b0166 0x37cc55e81828037)) (q (w 0xec5af814907c2 0x6e00d802b1562 0x654055c0ab0d81 0x139c19f40b38036) (w 0x154463f80b90082 0x28c1f085f90aa6 0x18dc37b8d130b92 0xbb40f18d551782))) (q (q (w 0xfb427a40f186ae 0x290c039856f06ba 0xd5c17681e303b2 0x92c50580f0823f) (w 0x2ce00d80070166 0x266a078c0f90479 0x1fc45c414797fa 0x1fe5a788e91152)) (q (w 0x6c003811f032a 0xf02003c0b30252 0x6c00380b39416 0x6e1a3807a800f) (w 0x5440a080cf0069 0x47e087809680f7 0x5064548af510cd 0x1c60f8833146e)))) (q (q (q (w 0x4a400d41698056 0x6a0b4c1690037 0x4220b4c1690ab6 0x125c5518121029a) (w 0x5a4180887f11ce 0x208c41a881313f6 0x1afc41989af1076 0x5a647480071822)) (q (w 0x24c443380831171 0x304435f883302d2 0xf42003c8a9000e 0x28dc41a82650e5e) (w 0x158c48e801b1066 0x24c444a82590c2a 0x1afc41989af06de 0x65200dc8a90056))) (q (q (w 0x42200dc01b0056 0x32cc4bc8aa3025e 0x239c75b8497112a 0x27ec4098823135e) (w 0x1afc41a883b1066 0x2fac00d8301032a 0x1fc00dc8e9000e 0x79c1f0402b832a)) (q (w 0x17fa03fcc2f07f2 0xf1c1278225161e 0xfe403f81390096 0xd5c794834d03c6) (w 0x1c015820505de 0x1c00d80b2800f 0xfe41f6800a800f 0x2d7c28f8a4309ea))))) (q (q (q (q (w 0xd1c5bd8eb3077e 0x2e13787bb06ee 0x22544bc82d30445 0x6e47388671d6e) (w 0x71c3dd8b990016 0x1c1bb826f19be 0x132402181928017 0x1efc10683d10452)) (q (w 0x1ebc4198a37135e 0xb4c35f883513fa 0x1b6c1218053014e 0xae17088b910ce) (w 0xdb40bc86130259 0x26d4508862b168e 0x20d44fd81570aea 0x26bc1b5883b12a6))) (q (q (w 0x2392021c6bf1066 0x27f43d780430056 0xb4c6d686bf106a 0x22e444a81310b06) (w 0x2c003829f10ce 0x2c418288448057 0x20cc1e4846b135e 0x1afc0de826b106a)) (q (w 0x225400d813105a6 0x219c75b84971172 0x2e005802b11ce 0x162c2fc84b10141) (w 0x3ec01a89290052 0x2b406780c9027a 0x2dec7598cdf03b6 0xd1c1bb87bb04de)))) (q (q (q (w 0x279c02e88e48037 0x20cc57089af146e 0x6c35e855b099e 0xfd40a1401b84de) (w 0x35545cb805d0c6e 0x30140af402b899e 0x67c04e8c470352 0x25143b089bd021e)) (q (w 0x4a407c8025201e 0x30b2012c5850056 0x15d450b8ae109f2 0x28dc2b1802511ca) (w 0x20ec4198953135e 0x160c17186bd106a 0x1c44a801b1172 0x2ec4743400b8016))) (q (q (w 0x337c47281c70d7a 0x6e1bb826f1792 0x1cb42b187550df5 0x20cc26884d3135e) (w 0x372c35e8d53029e 0x21fc00d88b90262 0x125c44a8577198e 0x2c00388e71d6e)) (q (w 0x26e41c0830a8017 0x4a4379401b9da6 0x2a6457086030ab6 0x6c1ab814911ca) (w 0x2c69d841f02ba 0x6b4127401b800e 0x962c283c70846 0x3b6c086901f1d91)))))) (q (q (q (q (q (w 0x9616c8267004a 0x26d44d083630bb1 0x2394629887f05aa 0xd5c00d802510ce) (w 0x6e003800b083e 0x7da012cedb0d75 0x2c00d800706ae 0x5246e588e68037)) (q (w 0x1c005841f0036 0x93a003c8ef11d2 0x2e1a68f290272 0x264454822711cd) (w 0x1c0408195112a 0xb8417b8afc8037 0x17fc23b89bc8057 0xae46de83bb19b6))) (q (q (w 0x30a40e681110182 0x1c342588e2f0932 0x1c64170838315fa 0xe0c386802b04aa) (w 0x1c00d8afd0e32 0x10e04080068057 0x32ec44a818b007d 0x6c38c83830056)) (q (w 0x133c034403f800e 0x1b0c07b8833007e 0x32ec01a81cd022e 0xac0c580991aee) (w 0xe0c38684b1112a 0x1c00d8afd0e32 0x19ec1248afc8057 0xac00d83830e1a)))) (q (q (q (w 0x6e02180070e32 0x26346b180bd01e5 0x1c00d82ed0057 0x1ad4122829a807f) (w 0x19c7a885e50de2 0x7f41ab87191aee 0x358c5af82070406 0x10e01582d9131a)) (q (w 0x1b0c41d89531f65 0xac16082d90086 0xfc003801b0102 0x2992003c629009e) (w 0x72200dc2530b86 0x17a015c0c91756 0x86c3b1815505a2 0x97c65585a90a06))) (q (q (w 0x339412e864d04b2 0x273c10b8a3713fa 0x26bc6f8862b106a 0x1af441d89531066) (w 0x1ca41f4823e807f 0x8601087470f8e 0xcec4e980e312b5 0x134426980208087)) (q (w 0x1762b281048043 0x10c3a182d3001d 0x16a43a9841d1886 0x134c50986af00ba) (w 0x1f441ff803f09a2 0x18ac41a89cf042e 0x254c41989af1be2 0x52007c6bd1076))))) (q (q (q (q (w 0x3b200ac25305f2 0x21aa02ec0c50b0e 0xe0421b405f850e 0x6c00c8187011a) (w 0x176170805c80cf 0x5602e80150065 0x149a019c2e100cd 0xb9c22380390ac2)) (q (w 0x64c5008b208073 0x41c1b78067923a 0x874329406984b2 0x2f046aa864d07f6) (w 0x1fe51b89af099e 0x20607284310b29 0x3552019c05d0065 0x10643b9405d86e2))) (q (q (w 0x8e42cd8689034e 0x208c41a89fb03e2 0x33ac35f883b0e7a 0x3942af8b9b0a7a) (w 0x1afc41a89cf0dbe 0x91a046caf10c22 0x5ea050c369020e 0xda460c8cd104c6)) (q (w 0x24ec675877904c2 0x24c44d7883513f6 0xf2053c6bf1066 0x10b415282a90dee) (w 0x1f54397877b088e 0x15e408380670eae 0x1ff434386ab0d5a 0x18440f881ed1b7e)))) (q (q (q (w 0x208c41a87bf13f6 0x26bc1b789311076 0x2bc429e86bf1066 0x3942af853d014e) (w 0x1afc41a89cf0dbe 0x23b201ecaf10c22 0xcf43294067800e 0x156c6aa89e70c9a)) (q (w 0x29e51b89af099e 0x1674419883502ee 0x23bc35f8067112a 0x195c00e88b8815b) (w 0x29200ec603208a 0x318443f40b188de 0x1b7410b89fb0162 0x1b0441a89cf0dbe))) (q (q (w 0x2ce67f887e8163 0x2254033801d0161 0x2c64748583015a 0x24745198e05011d) (w 0x26bc32689e71d3e 0x27ec4198a371262 0x132047c6bf106a 0x16642f1864b029e)) (q (w 0x239a026c57712ea 0x1f402682a90296 0x170c00a88671292 0x5601988a904b2) (w 0x1aac1fa8279011d 0x5dc0408cfd11ce 0x119c23780151192 0x22a405280f50c2a))))))) (q (q (q (q (q (q (w 0x204c4fd80330b3a 0x24c44d7883b0fa2 0x1b7c36e82171066 0x20d44e78003003a) (w 0x225403388e90d82 0x5647780b1015a 0x2c8434481550349 0x1f6c3e284b916e2)) (q (w 0x1d3c49d874b0f1e 0x157c3088af10a7a 0x112441d882313f6 0x1afc41a89cf0672) (w 0x330401c8752803b 0x83c69286ab0d5a 0x1cf43df8155198e 0x27ec41989af1076))) (q (q (w 0xe63e986bf106a 0x13630b853d15c5 0x5dc3a3803910fd 0x112419c8611003a) (w 0x157c0268835139e 0x1a4454401d8d7e 0xce4543893b1792 0x273c41189af1262)) (q (w 0x14fc41a883b1066 0x184457886bf009a 0x5444a8067003a 0xe605286de803b) (w 0x743088af10166 0x20d44e7833913f6 0x225400a80670d7e 0x2fc30a823480d3)))) (q (q (q (w 0x1a2445486450c86 0x2a1c7828bc91642 0xcec19c86110332 0x208c4d789310dbe) (w 0x20d441d8833139e 0x1a43088af10d7e 0x225400a801d00ce 0x1e345c38654802b)) (q (w 0x763a78819173e 0x96400e83950d0d 0x5600a88ee803b 0xf2a034c6331185) (w 0xff2047c65f0e3e 0x20cc0348099099e 0x1a600389050d7e 0x1f9c1fe82590311))) (q (q (w 0x1a2056c8351066 0x2254482801f135a 0x2a1a034c007002a 0x23a400f90450c66) (w 0x5435f8835139e 0x1c056406980d2 0x19dc0c840ad899e 0x12c43385b501ce)) (q (w 0x105c0be803717fe 0x31845b88cc107c6 0xde43f8155198e 0x6645e4801d1151) (w 0x19a45bd83bf006e 0x239c246837d0b0a 0x1d1c19687c5150e 0x112436f81770e96))))) (q (q (q (q (w 0x19c308804d0672 0x273c4fe88231262 0x20d441d883313f6 0x167403486830d7e) (w 0x5444a80990dea 0x3c010803e802b 0x2d1c144400f8aea 0x15d431585810b52)) (q (w 0x1c4200ec9cf0a32 0x254c41a801d066e 0x1afc41989af1076 0x1b7c0f885948043) (w 0x85c00740378c3a 0x1afc41a8581139e 0x1abc01f400f8336 0x3e2ba800f0086))) (q (q (w 0x53c07281670149 0x9f44f686df159a 0x85c4fd861115e2 0x15d435f8835139e) (w 0x10e27e8782807f 0x42a034c01511c9 0x23ba052c1370c42 0x19c0348895001e)) (q (w 0x1a60bb88e6801f 0x20d403485750159 0x26444a801f0d7e 0xfc474400f801e) (w 0x1c476800f112a 0x2a5a007c01511ca 0x51200ac0a50056 0x360c014810f0266)))) (q (q (q (w 0x3aac34a832503aa 0x512014c0a50056 0x3e401580290362 0xfe00388c28053) (w 0x23da034c0070c59 0x1c43840ad800e 0x2ce00388b28163 0x262205ec0071061)) (q (w 0x1c6e640bf800e 0x32600388048183 0x1ba073c0071071 0x1c042406f800e) (w 0x3b6003849e810b 0x21a079c0070341 0x1c72e4087800e 0x1e003802281eb))) (q (q (w 0x2ffa00ac0f90029 0x3c0274023817e 0x3de1bb8adc817f 0x5c2082cee10a39) (w 0x25c08781191b06 0x27dc43540978056 0xcdc6974109919a 0x2262e780888217)) (q (w 0x22e400a8dd91191 0x44635e8833146e 0x22ec465807f0029 0x20d434180030222) (w 0x562ee86bd1066 0x548228abd0345 0x23bc35e883500ce 0x540448866802b)))))) (q (q (q (q (q (w 0x2fc0c582d3032a 0x57a00ac04f112a 0x1c7c06880d30946 0x17c058408984a6) (w 0xcb406080850112 0xb4c0c582530b5a 0x7c00388950582 0x2fc0ca83830e3e)) (q (w 0x225200ac04f002a 0x654019805f8316 0x5602780bf002a 0xc45c40338192) (w 0x3082001c6bd106a 0x2b401f825b099e 0xefc011403f8006 0x126401a87150b16))) (q (q (w 0x38d475f8b59165e 0xc6401f800704de 0xcc04c88950706 0x3a00ac2f9002a) (w 0x3a00ac015032a 0x3a00ac01500be 0x5644a8015084e 0xa011c5651899)) (q (w 0x65400a818b1792 0xe0338895001e 0x3e4368679115d 0x132433c89e70461) (w 0x21b433384cf0ab6 0xa2200aca37135e 0xd0c5d4403386da 0x17e1c18dce807f)))) (q (q (q (w 0x9ec001c003009d 0x7600e88ee810b 0xc044c3cd11cd 0x2f7c6958fe4815b) (w 0x2fe00182670ec2 0xc13382d9015a 0x25541a681ba815b 0x15bc7628197021e)) (q (w 0xbb40f182530d72 0x3745b640c18006 0x1b7c23888a903de 0x273c28c87ad13a6) (w 0x22a2068c6bf106a 0x20ec4a980b5020e 0x14644198931135e 0x239435f8835139e))) (q (q (w 0xcdc0f186b904ae 0x2d600180d1065a 0x34643f816f1151 0x1afc419893111ca) (w 0x2b8a069c8b911de 0x15d44e780370072 0xe635f883513f6 0x34243c1812b1955)) (q (w 0x155c0a8410782d6 0x4461b18edb0dfa 0xaf454e8199020d 0x27c03b80790026) (w 0x105c34d88670136 0xffc5c940138006 0x44400988c900ea 0x12ec29d80e301be))))) (q (q (q (q (w 0xcdc3a287dd13a6 0x8c2d487570e6e 0x37c42c0819b05b2 0x8407c85750c56) (w 0x20f43b487d10006 0x254c01c90450c06 0x15d44e780371076 0x842c08833135e)) (q (w 0x22e435f883513f6 0x8619686d88027 0x18444f680910dbd 0x239400988ee8073) (w 0x191c05a88e68027 0x20cc4d78ba301f2 0xbb445c88e50d82 0x1e6001801301a6))) (q (q (w 0x20e36289330105 0x1e600980ab00f1 0xcb437080dd0395 0x186c48380c10e8e) (w 0x36fc4f68603208a 0x1dd43c38e61130a 0x10c0ba8a290e62 0x133426984cf09a2)) (q (w 0x1f9c498888b006e 0x1e444fd89cf0f5a 0x98435f88351066 0x23e446288b50aea) (w 0x19c042801300f2 0x10e08488828027 0x78203ccb9b115d 0x20d2048c003021e)))) (q (q (q (w 0x99c16c86bf0112 0x33aa044c003003e 0x27e042809b806e 0x27ec0a9820b1151) (w 0x27c19a874b0157 0x1b7c19683b906c6 0x14fc4fd89cf1262 0x2b8c41a88330a7a)) (q (w 0x2af482280990d7e 0x4c044871f003e 0x2d6001825305da 0x146c2f187ed1105) (w 0xc143f3839709ae 0x2ac40989fb0606 0x1b7c04f83350e96 0x14fc4fd89cf1262))) (q (q (w 0x2b8c41a88330a7a 0x26404480b50d7e 0x4c00f8abd208a 0x2ae19b86e28113) (w 0x54a044c08911c9 0x22403340b5899e 0x1c41588fe48113 0x3061c78a1b0006)) (q (w 0xc472803911d1 0x15d413083d08073 0x27ec01c88e51152 0x1afc41a89cf1172) (w 0x19c00980990112 0xc16d81f48027 0x99c03180ee8113 0x7fc08640638006)))))))) (q (q (q (q (q (q (w 0x1b6405d80d382c6 0xb640b285970356 0xc03185c104ce 0x411432b845e80c7) (w 0x26045bf84c30c06 0xc2e08063065a 0x2ee00988a900c7 0x219c05d808311dd)) (q (w 0x4c03182051172 0x165c00140638006 0x4c66580628177 0x50428a873281bb) (w 0x1b7445c826111ce 0x20cc4e78a371152 0x81404c86c1106a 0x18c00f904501ba))) (q (q (w 0xd944a440638006 0x3fc06c40dd8ab2 0xacc19683531bc2 0x102c5ac80930e36) (w 0xc1778267004a 0xc0318013040a 0x2fe07c80be81bf 0x23bc45c8b9b11d1)) (q (w 0x18c35f80bf01c7 0x2fe0098585018a 0x3ec045811b023d 0x407c699818d006a) (w 0x2dc76d80c7060e 0xd600182d904ce 0x16140138137015d 0x20c454408b81f2)))) (q (q (q (w 0x20e47788b910ce 0x3e4057c0f10ba1 0x31600180130b0a 0x31e43086791145) (w 0x322c15387c91929 0x98457a85030a7e 0x133c578804d00fa 0x23144838873116a)) (q (w 0x28dc4988835139e 0x31a077c6bf1066 0x28dc077800f1736 0x31e03186bf1066) (w 0x31606280bf01be 0xfc425e8137090d 0x99c0ad80d70226 0x4ec06940f18006))) (q (q (w 0x34ac196811d0db2 0x70c0788fe501b2 0x4c06f806305b2 0x20c00180f9018a) (w 0x338c0d540d381be 0xb640e183bf0d72 0x3ba078c00304ce 0x411406980f10496)) (q (w 0x31406f80630026 0x34e2e480ba818b 0x3e40348585015d 0xc06280630026) (w 0x31405f8068815f 0x31c05740bf80c6 0x2be00180bf040a 0x36205fc0c10005))))) (q (q (q (q (w 0x5840138de10042 0x15a408e8e6d0062 0x286c04c83bf128a 0xe3c0c6826705b2) (w 0x860018055017e 0x219c49d826101b9 0x2b8c29f88a90282 0x23a43e4804d0c22)) (q (w 0x24c441a89cf1172 0xc635f8833146e 0x2bc01082050132 0x86001801300c6) (w 0x241a026c3870005 0x90a02ac611014e 0x92031c00305b6 0xb641338035016e))) (q (q (w 0x98405040358006 0x161405181be8143 0x34aa053c0030cae 0x3b147d8807303a6) (w 0x22c2fd81b7078e 0x2057c0030b0a 0x2eac039813300da 0xc32b80a7015e)) (q (w 0xa62000c0210026 0x6dc04886370a76 0x273c2c282ed0082 0x1afc41989af106a) (w 0x3e401a80990002 0xc009808b1302 0x33ac5d188ee8083 0x186436f846d01ca)))) (q (q (q (w 0x84c57886111642 0x273c02080af0c6e 0x26bc41d8823106a 0x26400086bf1066) (w 0x60428013006a 0x43c0488355039d 0x22ba01ac0031d8a 0x28c00940418142)) (q (w 0x20a036c0030002 0x4c07c800b009a 0x430186df065a 0x26435f8835139e) (w 0x23ba000c00300da 0x20cc005c8c900fe 0x42ee859d0d7e 0x8400980450d06))) (q (q (w 0x241c02088be808b 0x222020c0130b3a 0x17f46a581df0566 0x35c3358027089a) (w 0x28c133815b01d6 0x38c35f40278006 0x167401e88a2809b 0x1e2036c0850026)) (q (w 0x20cc4d7806d0802 0x177402088ef0d7e 0x20cc49889af0002 0x9c0cc80450d7e) (w 0x336c1a640418026 0x40c5ca81af128a 0x3542fd8031161e 0x28c01380410cd2)))))) (w 0x11401080010b0a 0x13c0030026 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8670807452901777817656),(1,180),(2,734173611150237787),(3,140203437547703),(4,72846562340419668203036763),(5,124830962721981411980263515),(6,71939794188743396801601717),(7,103372012833944878611038299),(8,13909390027611965939753),(9,126456320434232),(10,1022615248094391408369720844346),(13,1085494516071604360),(14,8458710699120992961821366683131932),(15,17114734827),(16,905325788072452152),(17,210015244214303),(18,8523323604744403304601),(19,8670807477091302318136),(20,1085496717578035290),(21,1085496715363180634),(22,222656339492894),(23,14094456518576549871798),(25,1720444882751283231),(26,4787230566592684670257923144179802),(27,1711563579859943469),(28,14021128909443434995837),(29,102816485286052),(30,21104030033901641366162719680990969896),(31,1058450378587521197),(33,579416390875329322548862304276),(34,8892389091703406927928),(35,8781695141208057798856),(36,972887483695407266),(37,131957033337000),(38,76775644820422591467184184),(39,120),(40,8892389116447519318185),(41,14564262040),(42,1022615248094269801283774627931),(44,100067035119783),(45,103366375415956),(46,14353287334229856444446),(47,1148544910854865065),(48,8560329682332281020580),(49,1058472919515455657),(50,1058445429308670101),(51,124),(52,16108069098),(53,196828018049134),(55,131957099823140),(58,990907380165804213),(61,71032583247635570348114010),(64,13134568223123268386877),(66,53),(67,128654135631929),(68,100616656674968),(69,8707921675710692278362),(70,314474553374970569613229064233),(71,1148550411970207913),(73,110513066680473),(75,72846451601410629880471642),(76,2089050),(77,7708197100478153718958403124363292),(78,999920077649821786),(79,940942028866962123896289443868),(80,7748648029806822358592914238930999),(81,130307631521961),(82,8892389104902915711066),(83,1085496718316339369),(84,102816485286051),(85,14020088505352482938909),(86,1878116505616711805),(88,10201563160),(89,12214829110),(90,15385638526242891677787),(92,918833841128571028),(93,1044962119760928937),(94,8855509141299683492042),(95,140200014839961),(97,87421711769690),(100,17047617766),(101,927844889882189994),(102,990904631453491348),(103,102815008776282),(104,93698466391651155824140347),(105,1040442027459141801),(107,112162334195881),(108,8855491066420986871864),(109,8892371093803075444872),(112,1044962121304572073),(113,13909989077836232630363),(115,1144046262183968822),(116,8855256894083771007033),(118,1144046262183723032),(121,8855509141299683459269),(122,16108069021),(123,103366643867818),(124,1728602),(128,110513066762393),(129,116010624819353),(130,596759038729742035899320328348),(133,1711436583984914461),(136,945857222523446142856537825370),(142,1040446976201138371),(144,195720250761257),(145,112713566543962),(153,14832345178),(154,544758906843820344100863017108),(155,14832738394),(158,873801142919979098),(159,873787398823305306),(160,1540331138320154715),(163,4523497335070440032137844368801940),(172,881445951772531728233001189404),(173,1040444775902650537),(178,8560329682882506670243),(182,8117513259417108389978),(194,13825990843),(213,1040456321110311093),(214,8671010159969147633827),(215,8781690634857772032165),(217,71032767570948473843105882),(218,5152326321881675633144491138457690),(220,1058448727910678691),(221,72844569826326987182211224),(222,1080992561550098488),(224,990910679036108962),(225,1040432681274597528),(231,66498668621144953944506458),(232,373840553466675228),(235,8707921672961913077850),(236,950362887817699497),(241,1058470719619793077),(242,72846303856305310170136739),(244,8892389092256921264297),(245,7158183478496469524629),(249,209465488818267),(251,103366375415961),(252,950360688727335081),(253,8670915573931478237348),(256,8633648252375605674075),(258,905323592807555193),(260,77077728922108872080769224),(264,49183991702506676426975589881530843166),(266,4464594001029579071529),(268,8634067133876034289754),(271,76775423459525043369746523),(272,1053944579600883794),(277,999920078052458586),(279,886468435455337409074866700343),(283,92367433187368),(285,66498668612143802473422938),(292,16040845470),(294,7010577996310549627037),(322,1058470169394167970),(336,9371999915327724838936),(341,11437260579116140511257),(345,100617461989529),(357,100063678767145),(391,104466155479210),(422,103366241058969),(428,69825095778326),(429,819750800968704165),(435,1603340847549063235),(437,1720444884227678255),(442,4169464116846073954334),(465,6652907679699265700176540014460952),(479,1728674),(483,11476992165),(486,15385413319322950934635),(492,1720477324451766366),(493,1058449279075770522),(501,72846562344937012598333609),(519,113945723119710774451888184),(581,842272647664648340),(587,16108044397),(611,1071986469458370723),(612,188022595510297),(618,218259165700130),(624,13135225823437870047268),(625,8892375605648435757214),(631,8892407130844820840617),(639,71335294344894647226482863),(660,208922913775708),(722,9408924945719328317593),(727,9408924945719529644184),(731,16107151469),(746,1058461374173585557),(751,3732416506927949220889058504548372),(780,14021182889409192509485),(791,1071985916682657955),(793,140203907670203),(796,4464593996081776746537),(828,1540300897656430617),(832,103371791473002248791613465),(837,71939757254701411655188634),(848,1144046255204180077),(872,13135135722857952624676),(876,103366375415972),(897,9371765736944067092537),(909,110513536540825),(926,3481897),(931,213310356422684),(933,217708402933788),(942,8892186430823445373088),(965,4686036005156035461182),(990,13624737989),(996,1711436585461309485),(1000,3481929),(1033,3416427),(1041,3481969),(1042,10805797016),(1170,104466155479194),(1176,3383607),(1193,3481959),(1216,13691756725),(1229,63475763668198435427893396),(1239,3383679),(1244,1040432131384615062),(1250,104465887043734),(1255,3416445),(1272,25569468472),(1277,3416421),(1307,3383639),(1319,7748648061243099940566988172492855),(1360,1040445327000658083),(1361,195720318378020),(1363,66527702040612),(1368,102816485318825),(1374,15705358435),(1382,195719647174733),(1393,563016481123303480),(1399,68727597834332),(1420,7010609521507941212313),(1431,873798943896707223),(1452,100617260621977),(1457,210015244181535),(1469,1058450378654703779),(1471,563016481123041336),(1472,210564866211900),(1493,132507057873052),(1519,15772180658),(1524,195720318378052),(1525,12550840473),(1527,13135225823437870047300),(1535,8338932739496235008195),(1544,819747501359702073),(1546,101167217918109),(1548,11437553315291949621286),(1641,68727597793340),(1650,66527030820914),(1653,2804179850670448672796),(1685,106664775925909),(1730,112162871140533),(1742,1144028117624897718),(1759,195721459228708),(1776,94569275646117),(1777,828761849184362533),(1784,1720571878760570927),(1795,103912238424172),(1836,873787398823288983),(1846,107212988154007),(1865,1085494517682479270),(1867,8892389100502520152220),(1882,8781708641010212880551),(1890,13020602547),(1897,1040435979809628329),(1898,132507192058014),(1904,8892402629447102455981),(1906,1040432131183288470),(1918,8892371076208338976904),(1926,945893793783976132502522200126),(1940,103366241173657),(1996,13135135722857952739382),(2026,66527702114372),(2034,824258248886730900),(2068,8523323606392395554974),(2082,15704498285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2438119 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x6022804d0001 0x3ad405e848500e9 0x8242da804701e6 0x4c2c280010cd2) (w 0x11401080270096 0x36fc45e40018006 0x9c60c86d0804f 0x27ec49884e10002)) (q (w 0x52436088351066 0x6c77e81c502d6 0x4c17685c304a6 0xc01080190002) (w 0x15dc566809e8033 0x14a436f80e5117a 0x177c441401ba08a 0xc13388cd10d6))) (q (q (w 0x16c0a480571b7e 0x9e00182d90db2 0x202018c0a11159 0x1afc41a89fb0aee) (w 0x26bc009859d0062 0x411435f88331262 0x293c5f740418002 0x3b141f183d31f32)) (q (w 0x6ac0388f2909ea 0x1b7c19680bb0032 0x273c4d789310036 0x20d4419853b13f6) (w 0x482286bf15c6 0xc00985c305da 0xc27783ea808b 0x6bc0618248808f)))) (q (q (q (w 0x8641e981cf013a 0xd3427a8ec50f7a 0x640d580711e52 0x14a436f853b065a) (w 0x482280210026 0x27c400182ed01f2 0xc0fb80268033 0x41140208ae2804f)) (q (w 0x5340e840418002 0x2fbc6df863908de 0x10448088b5046e 0xcb40728335004e) (w 0x273c5bf8ae30036 0x4114361883513f6 0x1a0c00c80210002 0x170c07080448033))) (q (q (w 0xc2020c0130042 0x1d1c10f803300ba 0x1b7c1968335004e 0x273c4d789310036) (w 0x20cc29f853d13f6 0x167435f8ae3106a 0x1a0c00090450026 0x6601080410032)) (q (w 0x2fa4018c3e300e9 0xce001853b01f2 0x10603a83e30379 0x48228ae30a76) (w 0xc07c80190042 0x6600c86bf01c6 0x11600180a3011d 0x21fc47382151151))))) (q (q (q (q (w 0x6c36f832d004e 0x1afc41a89fb139e 0x11404c8001208a 0x4e01080130032) (w 0x10200dc53f0155 0x2b8c196853b03b2 0xbb4001904501b2 0xc01080130002)) (q (w 0x53426a82208083 0x9c3e48aa30e96 0x23a445c887f11ce 0x20d429e89fb139e) (w 0x1afc571832d01ca 0x264000904501b2 0x10401080130032 0x3e00789068003))) (q (q (w 0x2392000c00100cd 0xb544334013803a 0xb34433401990fe 0xb2c43f401d9152) (w 0x44459789c48043 0x1b7c03a904507de 0x35c196815d026e 0x99c0fc81f70566)) (q (w 0x5b2013c0030126 0x13d40f580418246 0x99c06b813707e2 0x34aa026c00303f2) (w 0xa4c0dd817f0082 0x94c1f884f5009a 0x99c06b813703f2 0x8ec09a40418006)))) (q (q (q (w 0x4dc020805300ea 0xc13381f901ae 0x20cc4e789af004e 0xb0447786bd106a) (w 0x3e405640278002 0x9e01386bd106a 0x273c45c810b0025 0x20ec4198953135e)) (q (w 0x4e01386bd106a 0xe8a013c01d0001 0x1ac6f88b63093a 0x239445483d91192) (w 0x20ec4a987d1012a 0x81435e8833135e 0x66401388ef0006 0x22e2020c0130d06))) (q (q (w 0x20cc472893101a2 0x10400087030d7a 0xb3445540138026 0x4c033404190d2) (w 0xc05180468027 0xc0c3815b1d26 0x3a5c04386de808f 0x1af45508835139e)) (q (w 0xacc7f2832d078e 0x945ac807103ee 0x11c13382c1182a 0x19c02380190006) (w 0x792012c0130002 0x2c2023c0030302 0x1a8a026c0b3059a 0x7202dc661097e)))))) (q (q (q (q (q (w 0xc0128001040a 0x11f423d807480bb 0x3674126406b8006 0x1ac05c84c5024e) (w 0x1b6001810300e2 0x14ec099878b043d 0x2c641b1811501fa 0x49403889810172)) (q (w 0x1b7a03cc003208a 0x266c196813f03e6 0x1c47628e591e52 0x80409b407f8006) (w 0x1fc1f780750a76 0xc203fc003208a 0x240410f8fd5026e 0x40c822807900fe))) (q (q (w 0x1a8c31b8ed50006 0x170c05180a700da 0x4160804704a6 0x94009805d00ce) (w 0x4012801d0006 0xc601080008027 0x324009c013004a 0x1bec5c0806e804b)) (q (w 0x16ec03086370292 0x102c24b832d0736 0x61c03180d30b92 0xc769836302b6) (w 0xdac011802c808f 0x20cc45c88e9135e 0x25416b87a90d7a 0x122414f81990002)))) (q (q (q (w 0x4c01288ef02b6 0x122011c003010a 0x8c0e180531cda 0x3b4c7728381008e) (w 0x23bc00082c104ce 0x8e00180250026 0x35c05c81330069 0xc05185850116)) (q (w 0xbe009802e805b 0xc03881030059 0x9400082c101c6 0x1af441989af005e) (w 0x7401180670026 0xd6200ec0230002 0x4dc477807706c6 0x378406682bb056e))) (q (q (w 0x404159898106a6 0xc03882050e36 0x99c0b28fe48047 0x1c401280210006) (w 0x416080230096 0x640018013003a 0x1692009c01d0002 0x19a00ec00304ce)) (q (w 0x20d44fd89cf0072 0xc133805f0d7a 0xe200ec013003a 0x1af441a89fb139e) (w 0xc133805f0b5e 0x760338013003a 0x26435e80b51069 0x86009801f003a))))) (q (q (q (q (w 0xc6698de3154d 0x22a41b3822e8047 0x254c2db857511d2 0x20d446489fb1076) (w 0x239435e8833146e 0x4c04c809300ce 0x960018021003a 0x133c011825719c9)) (q (w 0x13400980990582 0x3a42ba86110002 0x840128041009a 0x562010c01d0002) (w 0x14ec29e807507c6 0x18445778cd30036 0x22e44748003010a 0x273c4fd80130132))) (q (q (w 0x40c03386bd106a 0x8402281990126 0x7401380030026 0x4c05f80308037) (w 0x400d80190036 0x2b34072809a8003 0x41142948abd16fe 0x27ec4e780010602)) (q (w 0x4e04286bf106a 0x660018beb0001 0x16346c2862103ad 0xc01581dd07b6) (w 0xc04566809a8037 0x15dc36e80e50002 0xb6c001401d810a 0x9617680028043)))) (q (q (q (w 0xa013c2910005 0x9a4001402d8682 0xc614b8002805f 0xa01ac29b0005) (w 0x1cc0014039924a 0x1163ae80028083 0xa023ced30005 0x1d400140499372)) (q (w 0x1360f480028097 0x33aa02ec3cd0005 0x2ac4001405f810a 0x18e06b800280c3) (w 0xa036c0a30005 0x34ac001406f8356 0x1ce345800280e3 0xa03ac6d90005))) (q (q (w 0xc3c001403b8076 0x1e6054800280ef 0xa03fc48b0005 0x14400140818baa) (w 0x20e0e0800280a3 0xa032c0650005 0x7ac0014087850a 0x23e0f180028117)) (q (w 0xa006c00d0005 0x764001409183f6 0xf6042803c8007 0x6ca042c0850119) (w 0x3e435c408d8b1a 0x131c0434093805e 0x25601785850cd2 0x401780a500c5))))))) (q (q (q (q (q (q (w 0xfbc5ff409b81f2 0x22c0da84ff00f6 0x18403f808f026e 0xb4012807900c6) (w 0x404d80f9005e 0x11203dd0450c06 0x19403f4045904a 0x402680790076)) (q (w 0x54419404da08a 0x1ec02686a10d7a 0x5600c80010602 0x23a2026c06100fd) (w 0x18448228015003e 0x40178022802b 0xec032804c803f 0x7a011c00100f2))) (q (q (w 0x8c0128015157a 0xde40ed8076802b 0x3dc1e38074803f 0x2040a34023805a) (w 0x3e4015801b012e 0xbc5ef802d0032 0x156c477401b8002 0x8c00d80190282)) (q (w 0x1afc4198a370002 0x5400080231822 0xf1c046401b8032 0xbc01680930122) (w 0xae000801501f2 0x440b983750555 0x19e4264888b11f2 0x20cc4988a37001e)))) (q (q (q (w 0x8c60880e70d7e 0x3b400080150602 0x4601580190036 0x4e0118c110025) (w 0x400880150032 0x6400980008023 0x58c0484013802a 0xdf45bd803f077e)) (q (w 0x4008802f005a 0x29a008c013002a 0x104082401380a2 0x34263818500fe) (w 0x3a4c005400d9dc2 0x1fc014835b0012 0x2b8c020853b006a 0x20cc00686031756))) (q (q (w 0x4c0118c110d7e 0x161432b801f1dc2 0x167400c802f0bba 0x401686830022) (w 0x61402283248013 0x18c129806d00b6 0xb400c802f0b86 0x48402f400b8002)) (q (w 0x3629e887f11ce 0x138c81484090279 0x4e06785c11d26 0x21ac456807d0085) (w 0x15c00980330032 0x1dc1e38059006a 0x27ec016802f0072 0x20d44e78529208a))))) (q (q (q (q (w 0x4400580230d7a 0x13a401a40138002 0x1304205835b0876 0x562e08e9301b6) (w 0x8ac1f185571e19 0xde400a80530096 0x8c0098363030a 0x4016802f01f2)) (q (w 0x20cc4d789fb002e 0x20d44e785290a76 0x4400580190d7a 0x14a4072800d0012) (w 0x334c41a89fb139e 0x411400083010d7a 0x2600880090016 0x4400085850125))) (q (q (w 0x1af402a88328017 0x3600480110b3a 0x16140178079010d 0x21da009c0010022) (w 0x646088085007a 0x1afc4198a37001e 0x442ce80191822 0x9c06540158012)) (q (w 0x6340e181ad0372 0x161400c808703ba 0x186200bc001005e 0x132402f81f10422) (w 0x1cf451b8cd3081e 0x14f426789cf1046 0x20d441d88330a7e 0x2b8c4458873120e)))) (q (q (q (w 0x5c60880150d7e 0x17740058013001a 0x167400c80010602 0x1aa005c0090022) (w 0x13a40918487023a 0x13409b80830116 0xb4012807900c6 0x1a400080f9005e)) (q (w 0x36008800b0012 0x239a009c0230001 0x20d44e789fb003a 0x304406c90450d7e) (w 0x2400c800d0026 0x381c018400d8016 0x2241c58e6d00e2 0xbc0108049008e))) (q (q (w 0x240200bc0190002 0x1864150805d0d02 0x14a4007853f00be 0x334c4e78823146e) (w 0x1af441a883b1066 0xc04012806308c6 0x2400c8001005e 0x2c8228017001a)) (q (w 0x273c01b400f8022 0x14f42bb805f13f6 0x36448088350a7e 0x304400a86bf15c6) (w 0x4114006800f0026 0x6400083010016 0x18cc00040098012 0x12005c0090022)))))) (q (q (w 0x3d431780730722 0x161404a8669010e 0x1ae2002c099005e 0xbc012800300de) (w 0x145c2f14003805a 0x28dc47381410aee 0x2b8c41a88331026 0x71c0018c110d7e)) (q (w 0x26400c837d00ee 0x2c0028007208a 0x19c00080090022 0x9e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z764 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h32 h42 h43 h44 h48 h50 h52 h58 h59 h61 h64 h96 h107 h112 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u106 := (R (R (R Z4115 u42 42) u48 48) u112 112)
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1097 70),(R u43 Z1760 43),(R Z2752 u125 125)⟩,⟨⟨(R u43 Z493 43),Z4042,(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1291 u58 58),(R u70 Z1949 70),Z2858⟩,⟨⟨(R u7 Z700 7),Z4161,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R Z3237 u59 59) u61 61)⟩,⟨Z928,(R u96 Z1566 96),(R u57 Z2503 57),Z3512⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3828,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1142 71),Z1827,Z2782⟩,⟨⟨Z554,Z4062,Z554,Z554⟩,Z1334,(R u71 Z1991 71),Z2907⟩,⟨(R (R (R Z764 u8 8) u32 32) u48 48),Z1471,(R Z2297 u61 61),(R u96 Z3303 96)⟩,⟨(R Z973 u52 52),(R u96 Z1620 96),(R (R Z2616 u52 52) u59 59),Z3575⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3868,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1190,Z1851,Z2813⟩,⟨⟨Z609,Z4087,Z609,Z609⟩,Z1375,Z2043,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u65 Z834 65),(R u96 Z1508 96),(R (R Z2350 u42 42) u48 48),Z3341⟩,⟨Z1001,(R u96 Z1639 96),Z2679,Z3632⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z4018,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u57 Z1229 57),(R Z1902 u69 69),Z2838⟩,⟨⟨(R u6 Z650 6),Z4138,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 Z1406 96),(R u121 Z2109 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z882,Z1532,Z2398,Z3425⟩,⟨(R Z1053 u69 69),Z1687,(R Z2722 u61 61),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3787,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1103 70),Z1775,Z2756⟩,⟨⟨Z506,Z4046,Z506,Z506⟩,(R Z1295 u58 58),Z1958,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4165,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1450 u61 61),(R u106 Z2263 106),Z3257⟩,⟨Z935,Z1571,(R u121 Z2529 121),Z3524⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3835,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1150 71),Z1832,Z2793⟩,⟨⟨Z563,(R (R Z4069 u48 48) u112 112),Z563,Z563⟩,(R Z1346 u59 59),(R u71 Z1999 71),Z2911⟩,⟨(R (R Z787 u72 72) u112 112),(R Z1479 u125 125),Z2303,Z3317⟩,⟨Z978,(R u96 Z1624 96),Z2624,Z3586⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3876,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1196,Z1879,Z2819⟩,⟨⟨Z616,(R (R Z4105 u48 48) u112 112),Z616,Z616⟩,Z1383,(R (R Z2062 u72 72) u112 112),Z3096⟩,⟨Z845,Z1512,(R u106 Z2361 106),Z3373⟩,⟨(R Z1025 u5 5),(R u1 Z1649 1),Z2683,Z3645⟩⟩,⟨⟨⟨(R u106 Z454 106),Z4026,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u121 Z1249 121),(R u6 Z1915 6),Z2843⟩,⟨⟨(R u70 Z661 70),(R (R Z4143 u48 48) u112 112),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1410,(R u106 Z2158 106),Z3204⟩,⟨(R (R Z897 u66 66) u114 114),Z1547,Z2424,Z3437⟩,⟨(R u6 Z1063 6),(R (R Z1715 u2 2) u42 42),Z2730,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3801,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1120 7),(R (R Z1796 u67 67) u107 107),(R u50 Z2764 50)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4051,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1306,(R u7 Z1968 7),Z2890⟩,⟨(R u71 Z721 71),Z1455,(R (R Z2274 u107 107) u112 112),(R Z3261 u125 125)⟩,⟨(R Z945 u67 67),Z1576,(R u50 Z2548 50),Z3551⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3854,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),Z1840,(R Z2802 u114 114)⟩,⟨⟨Z575,Z4074,Z575,Z575⟩,Z1356,(R u71 Z2004 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u1 Z804 1),Z1487,Z2317,Z3321⟩,⟨Z985,(R u96 Z1629 96),Z2639,Z3596⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3881,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u96 Z1204 96),Z1884,Z2824⟩,⟨⟨Z625,Z4110,Z625,Z625⟩,Z1390,(R u57 (R u43 Z2078 43) 57),(R (R Z3100 u122 122) u123 123)⟩,⟨Z856,Z1517,(R u106 Z2372 106),Z3380⟩,⟨Z1035,Z1661,Z2693,Z3656⟩⟩,⟨⟨⟨(R u106 Z463 106),Z4030,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u121 Z1257 121),(R u6 Z1925 6),Z2847⟩,⟨⟨(R u70 Z670 70),Z4153,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1414 96),(R (R u106 Z2166 106) u122 122),(R Z3208 u125 125)⟩,⟨Z905,Z1553,(R (R Z2433 u107 107) u112 112),Z3452⟩,⟨(R u6 Z1074 6),(R u106 Z1730 106),Z2738,Z3739⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3824,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),Z1812,Z2768⟩,⟨⟨Z530,Z4058,Z530,Z530⟩,(R Z1319 u122 122),(R u7 Z1976 7),Z2901⟩,⟨(R u71 Z729 71),Z1462,Z2280,(R u96 Z3294 96)⟩,⟨Z951,(R u96 Z1614 96),(R (R u50 Z2566 50) u58 58),Z3568⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3861,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1176,Z1847,Z2807⟩,⟨⟨Z579,(R (R Z4082 u48 48) u112 112),Z579,Z579⟩,(R Z1371 u123 123),(R (R Z2033 u8 8) u48 48),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u65 Z826 65),Z1499,(R Z2328 u125 125),Z3331⟩,⟨Z995,(R u96 Z1635 96),(R Z2644 u123 123),Z3611⟩⟩,⟨⟨⟨Z422,Z3885,Z422,Z422⟩,(R u57 Z1220 57),Z1892,Z2834⟩,⟨⟨(R u6 Z638 6),Z4134,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u96 Z1402 96),(R u121 (R u106 Z2096 106) 121),(R Z3104 u122 122)⟩,⟨(R Z866 u2 2),(R u96 Z1522 96),(R u43 Z2393 43),Z3386⟩,⟨Z1043,(R u65 Z1676 65),(R Z2697 u114 114),Z3689⟩⟩,⟨⟨⟨(R u43 Z478 43),Z4034,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1263,(R u70 Z1941 70),Z2854⟩,⟨⟨(R u70 Z677 70),Z4157,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1418 96),(R u43 Z2181 43),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R Z919 u3 3),(R u96 Z1562 96),(R u57 (R u50 Z2496 50) 57),Z3500⟩,⟨(R u70 Z1089 70),Z1749,(R Z2747 u125 125),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3783,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1099 70),(R u43 Z1763 43),Z2753⟩,⟨⟨(R Z495 u3 3),Z4043,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1292 u58 58),(R u70 Z1950 70),Z2859⟩,⟨⟨(R u7 Z701 7),Z4162,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1429,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3245⟩,⟨Z929,(R u96 Z1567 96),(R u57 Z2505 57),Z3515⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3829,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),Z1828,Z2783⟩,⟨⟨Z555,Z4063,Z555,Z555⟩,Z1339,(R u71 Z1993 71),Z2908⟩,⟨(R u96 Z768 96),(R Z1476 u125 125),(R Z2299 u61 61),(R u96 Z3305 96)⟩,⟨(R Z975 u52 52),(R u96 Z1621 96),(R (R Z2618 u52 52) u59 59),Z3577⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3873,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u96 Z1191 96),Z1852,Z2814⟩,⟨⟨Z610,Z4088,Z610,Z610⟩,Z1377,Z2049,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u65 Z835 65),(R u96 Z1509 96),(R (R Z2351 u42 42) u48 48),Z3351⟩,⟨Z1002,Z1640,Z2680,Z3633⟩⟩,⟨⟨⟨Z450,Z4020,Z450,Z450⟩,(R u57 Z1231 57),Z1905,Z2839⟩,⟨⟨(R u6 Z651 6),Z4139,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1407 96),(R u106 Z2150 106),(R (R Z3183 u58 58) u61 61)⟩,⟨(R (R Z894 u66 66) u114 114),Z1534,(R u43 Z2399 43),Z3427⟩,⟨(R Z1055 u69 69),Z1693,(R Z2725 u61 61),Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3789,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1105,Z1778,(R u50 Z2758 50)⟩,⟨⟨Z512,Z4047,Z512,Z512⟩,Z1298,(R u7 Z1962 7),Z2886⟩,⟨⟨(R u71 Z714 71),Z4166,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1451 u61 61),(R u106 Z2264 106),(R (R Z3258 u123 123) u125 125)⟩,⟨Z937,Z1572,(R u121 Z2531 121),Z3545⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3837,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1152 71),Z1833,Z2794⟩,⟨⟨Z566,Z4071,Z566,Z566⟩,(R Z1347 u59 59),(R u71 Z2000 71),(R u57 Z2926 57)⟩,⟨Z792,(R Z1480 u125 125),Z2304,Z3318⟩,⟨Z979,(R u96 Z1625 96),Z2627,Z3589⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3877,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u96 Z1198 96),Z1880,Z2820⟩,⟨⟨Z618,Z4107,Z618,Z618⟩,Z1384,(R (R Z2063 u72 72) u112 112),Z3097⟩,⟨Z847,Z1513,(R u106 Z2362 106),Z3375⟩,⟨(R Z1027 u5 5),(R u1 Z1650 1),Z2690,Z3652⟩⟩,⟨⟨⟨(R u106 Z457 106),Z4027,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u121 Z1251 121),(R u6 Z1918 6),Z2844⟩,⟨⟨(R u70 Z664 70),(R (R Z4144 u48 48) u112 112),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1411,(R u106 Z2161 106),(R (R Z3205 u122 122) u125 125)⟩,⟨Z898,Z1549,(R (R Z2429 u107 107) u112 112),Z3439⟩,⟨(R u6 Z1067 6),Z1720,Z2732,Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3803,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1122 7),(R (R Z1797 u67 67) u107 107),(R u50 Z2765 50)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4054,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1312,(R u7 Z1971 7),Z2892⟩,⟨(R u71 Z723 71),Z1457,Z2276,(R Z3262 u123 123)⟩,⟨(R Z947 u67 67),Z1578,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3563⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3858,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1158,Z1841,(R Z2804 u114 114)⟩,⟨⟨Z576,Z4075,Z576,Z576⟩,Z1359,Z2005,(R u121 Z2942 121)⟩,⟨(R u1 Z808 1),Z1488,(R Z2323 u125 125),Z3323⟩,⟨Z986,(R u96 Z1632 96),(R Z2641 u123 123),Z3598⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3882,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u96 Z1207 96),Z1886,Z2829⟩,⟨⟨(R Z627 u69 69),Z4111,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,(R u57 (R u43 Z2080 43) 57),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u50 Z858 50),(R u96 Z1518 96),(R u106 Z2374 106),Z3382⟩,⟨Z1037,(R u65 Z1670 65),(R Z2694 u114 114),Z3661⟩⟩,⟨⟨⟨(R u106 Z466 106),Z4031,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u121 Z1258 121),(R u70 Z1935 70),Z2849⟩,⟨⟨(R u70 Z673 70),Z4154,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1415,(R (R u106 Z2167 106) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨Z907,(R Z1555 u32 32),Z2488,Z3472⟩,⟨(R u6 Z1076 6),(R (R Z1742 u66 66) u114 114),Z2739,Z3743⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3825,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1129 7),(R (R Z1820 u44 44) u52 52),(R u50 Z2770 50)⟩,⟨⟨(R Z550 u44 44),Z4059,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1320 u122 122),(R u7 Z1977 7),Z2902⟩,⟨(R u71 Z730 71),Z1465,Z2281,Z3295⟩,⟨Z952,(R u96 Z1615 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3570⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3862,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1184 u8 8) u32 32),Z1848,Z2808⟩,⟨⟨Z580,Z4084,Z580,Z580⟩,(R Z1372 u123 123),(R (R Z2035 u8 8) u48 48),Z3052⟩,⟨(R u65 Z828 65),Z1500,Z2329,Z3333⟩,⟨Z998,(R u96 Z1636 96),(R Z2645 u123 123),Z3613⟩⟩,⟨⟨⟨Z424,Z4015,Z424,Z424⟩,(R u57 Z1223 57),Z1895,Z2835⟩,⟨⟨(R u6 Z641 6),Z4135,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1403,(R u121 (R u106 Z2098 106) 121),Z3158⟩,⟨Z872,(R u96 Z1523 96),(R u43 Z2394 43),Z3388⟩,⟨Z1045,(R u65 Z1679 65),(R Z2699 u114 114),Z3690⟩⟩,⟨⟨⟨(R u43 Z481 43),Z4036,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1269,(R u70 Z1944 70),Z2855⟩,⟨⟨(R u70 Z679 70),Z4158,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1419 96),(R u43 Z2183 43),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R Z921 u3 3),(R u96 Z1563 96),(R u57 (R u50 Z2497 50) 57),Z3501⟩,⟨(R u70 Z1091 70),(R u43 Z1751 43),(R Z2748 u125 125),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1100 70),(R Z1769 u3 3),(R u50 Z2754 50)⟩,⟨⟨Z501,Z4044,Z501,Z501⟩,(R Z1293 u58 58),(R u70 Z1951 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4163,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1430,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3246⟩,⟨Z931,(R u96 Z1569 96),(R u121 Z2525 121),Z3519⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3830,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),Z1829,Z2787⟩,⟨⟨Z556,Z4065,Z556,Z556⟩,(R Z1344 u59 59),(R u71 Z1994 71),Z2909⟩,⟨(R u96 Z771 96),(R Z1477 u125 125),(R Z2300 u61 61),(R u96 Z3308 96)⟩,⟨(R Z976 u52 52),(R u96 Z1622 96),(R (R Z2619 u52 52) u59 59),Z3578⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3874,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1193,(R Z1874 u5 5),Z2815⟩,⟨⟨Z612,Z4089,Z612,Z612⟩,Z1378,(R (R Z2059 u72 72) u112 112),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨(R u65 Z837 65),(R u96 Z1510 96),(R (R Z2355 u42 42) u48 48),Z3353⟩,⟨Z1003,(R u1 Z1644 1),Z2681,Z3635⟩⟩,⟨⟨⟨(R u106 Z451 106),Z4023,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u57 Z1235 57),(R u6 Z1912 6),Z2840⟩,⟨⟨(R u6 Z653 6),(R (R Z4141 u48 48) u112 112),(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1408 96),(R u106 Z2154 106),Z3198⟩,⟨(R (R Z895 u66 66) u114 114),Z1545,(R u43 Z2401 43),Z3433⟩,⟨(R Z1056 u69 69),(R u50 Z1696 50),(R Z2726 u61 61),Z3721⟩⟩⟩,⟨⟨⟨⟨Z161,Z3791,Z161,Z161⟩,(R u7 Z1116 7),Z1784,(R u50 Z2759 50)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4048,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1301,(R u7 Z1965 7),Z2887⟩,⟨⟨(R u71 Z717 71),Z4167,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1453 u61 61),(R u106 Z2265 106),(R (R Z3259 u123 123) u125 125)⟩,⟨Z939,Z1573,(R u121 Z2532 121),Z3546⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3839,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1153 71),Z1837,(R Z2800 u114 114)⟩,⟨⟨Z567,Z4072,Z567,Z567⟩,(R Z1348 u59 59),(R u71 Z2002 71),(R u57 Z2927 57)⟩,⟨(R u1 Z795 1),Z1481,Z2306,Z3319⟩,⟨Z980,(R u96 Z1626 96),Z2630,Z3591⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3879,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u96 Z1200 96),Z1881,Z2821⟩,⟨⟨Z619,Z4108,Z619,Z619⟩,Z1385,Z2064,Z3098⟩,⟨(R u50 Z849 50),Z1514,Z2363,Z3376⟩,⟨Z1032,(R u1 Z1653 1),Z2691,Z3653⟩⟩,⟨⟨⟨Z459,Z4028,Z459,Z459⟩,(R u121 Z1252 121),(R u6 Z1920 6),Z2845⟩,⟨⟨(R u70 Z667 70),(R (R Z4145 u48 48) u112 112),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 Z1412 96),(R (R u106 Z2164 106) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨Z900,Z1550,(R (R Z2430 u107 107) u112 112),Z3443⟩,⟨(R u6 Z1071 6),(R u106 Z1721 106),Z2733,Z3735⟩⟩⟩,⟨⟨⟨⟨Z187,Z3805,Z187,Z187⟩,(R u7 Z1124 7),(R (R Z1798 u67 67) u107 107),(R u50 Z2766 50)⟩,⟨⟨Z527,(R (R Z4055 u48 48) u112 112),Z527,Z527⟩,(R Z1317 u122 122),(R u7 Z1973 7),Z2896⟩,⟨(R u71 Z726 71),Z1459,Z2277,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z949 u67 67),Z1579,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3564⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3859,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1163,Z1845,(R Z2805 u114 114)⟩,⟨⟨Z577,Z4076,Z577,Z577⟩,Z1365,Z2011,(R u121 Z2943 121)⟩,⟨(R u65 Z821 65),Z1490,(R Z2325 u125 125),Z3325⟩,⟨Z990,(R u96 Z1633 96),(R Z2642 u123 123),Z3602⟩⟩,⟨⟨⟨Z417,Z3883,Z417,Z417⟩,(R Z1212 u72 72),Z1889,Z2832⟩,⟨⟨(R Z628 u69 69),Z4112,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,(R u57 Z2081 57),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u50 Z860 50),(R u96 Z1519 96),(R Z2379 u112 112),Z3384⟩,⟨Z1039,(R u65 Z1673 65),(R Z2695 u114 114),Z3663⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4032,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1260 121),(R u70 Z1938 70),Z2850⟩,⟨⟨(R u70 Z674 70),Z4155,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1416,(R (R u106 Z2168 106) u122 122),Z3211⟩,⟨Z913,(R Z1558 u32 32),(R u57 (R u50 Z2490 50) 57),Z3488⟩,⟨(R u6 Z1077 6),Z1746,Z2742,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3826,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1130 7),(R (R Z1823 u44 44) u52 52),(R u50 Z2771 50)⟩,⟨⟨(R Z551 u44 44),Z4060,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1321 u122 122),(R u7 Z1978 7),Z2903⟩,⟨(R u71 Z732 71),Z1466,Z2283,(R u96 Z3297 96)⟩,⟨Z962,(R u96 Z1617 96),Z2594,Z3572⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3863,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1187 u8 8) u32 32),Z1849,Z2811⟩,⟨⟨Z599,Z4085,Z599,Z599⟩,(R Z1373 u123 123),Z2038,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u65 Z830 65),(R Z1502 u32 32),Z2337,Z3335⟩,⟨Z999,(R u96 Z1637 96),(R Z2646 u123 123),Z3620⟩⟩,⟨⟨⟨Z427,Z4016,Z427,Z427⟩,(R u57 Z1225 57),(R Z1900 u69 69),Z2836⟩,⟨⟨(R u6 Z642 6),Z4136,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1404,(R u121 (R u106 Z2100 106) 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z873,Z1525,(R u43 Z2395 43),Z3390⟩,⟨Z1048,(R u65 Z1682 65),Z2700,Z3696⟩⟩,⟨⟨⟨(R u43 Z484 43),Z4039,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1274,(R u70 Z1946 70),Z2856⟩,⟨⟨Z682,Z4159,Z682,Z682⟩,(R u96 Z1420 96),(R u43 Z2185 43),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z925,(R u96 Z1564 96),(R u57 Z2499 57),Z3509⟩,⟨(R u70 Z1093 70),Z1752,(R Z2750 u125 125),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1102 70),Z1773,Z2755⟩,⟨⟨Z503,Z4045,Z503,Z503⟩,(R Z1294 u58 58),Z1952,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4164,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1439,(R (R u43 Z2196 43) u59 59),Z3247⟩,⟨Z933,(R u96 Z1570 96),(R u121 Z2528 121),Z3521⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3833,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),Z1830,Z2788⟩,⟨⟨Z557,Z4068,Z557,Z557⟩,(R Z1345 u59 59),(R u71 Z1997 71),Z2910⟩,⟨(R u96 Z777 96),(R Z1478 u125 125),(R Z2302 u61 61),(R Z3311 u112 112)⟩,⟨(R Z977 u52 52),(R u96 Z1623 96),Z2621,Z3579⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3875,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u96 Z1194 96),(R Z1875 u5 5),Z2817⟩,⟨⟨Z613,Z4104,Z613,Z613⟩,Z1379,(R (R Z2061 u72 72) u112 112),Z3095⟩,⟨Z840,(R u96 Z1511 96),(R u106 Z2360 106),Z3372⟩,⟨Z1004,(R u1 Z1647 1),Z2682,Z3641⟩⟩,⟨⟨⟨Z453,(R (R Z4024 u48 48) u112 112),Z453,Z453⟩,(R u121 Z1246 121),(R u6 Z1914 6),Z2841⟩,⟨⟨Z656,(R (R Z4142 u48 48) u112 112),Z656,Z656⟩,Z1409,(R u106 Z2156 106),Z3200⟩,⟨(R (R Z896 u66 66) u114 114),Z1546,Z2422,Z3434⟩,⟨Z1057,(R u50 Z1705 50),Z2729,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3792,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1118 7),(R (R Z1794 u67 67) u107 107),(R u50 Z2760 50)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4049,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1303,(R u7 Z1967 7),Z2889⟩,⟨(R u71 Z720 71),(R Z1454 u61 61),Z2269,(R (R Z3260 u123 123) u125 125)⟩,⟨Z942,Z1575,(R Z2537 u114 114),Z3550⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3840,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),Z1839,(R Z2801 u114 114)⟩,⟨⟨Z569,Z4073,Z569,Z569⟩,Z1354,(R u71 Z2003 71),(R u57 Z2928 57)⟩,⟨(R u1 Z798 1),Z1486,Z2311,Z3320⟩,⟨Z981,(R u96 Z1628 96),Z2633,Z3593⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3880,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1202,Z1883,Z2823⟩,⟨⟨Z622,Z4109,Z622,Z622⟩,Z1389,(R u57 (R u43 Z2076 43) 57),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u50 Z854 50),Z1516,Z2365,Z3378⟩,⟨Z1034,(R u1 Z1656 1),Z2692,Z3654⟩⟩,⟨⟨⟨(R u106 Z460 106),Z4029,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u121 Z1255 121),(R u6 Z1923 6),Z2846⟩,⟨⟨(R u70 Z668 70),(R (R Z4146 u48 48) u112 112),(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1413 96),(R u106 Z2165 106),(R (R Z3207 u122 122) u125 125)⟩,⟨Z902,Z1552,(R (R Z2431 u107 107) u112 112),Z3446⟩,⟨(R u6 Z1073 6),(R u106 Z1724 106),Z2736,Z3737⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3823,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1126 7),Z1799,Z2767⟩,⟨⟨Z529,Z4057,Z529,Z529⟩,(R Z1318 u122 122),(R u7 Z1974 7),Z2898⟩,⟨(R u71 Z727 71),Z1460,Z2278,Z3291⟩,⟨(R Z950 u67 67),Z1586,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3566⟩⟩,⟨⟨⟨Z368,Z3860,Z368,Z368⟩,Z1170,Z1846,Z2806⟩,⟨⟨Z578,Z4078,Z578,Z578⟩,(R Z1370 u123 123),Z2023,(R u121 Z2944 121)⟩,⟨(R u65 Z824 65),Z1491,(R Z2327 u125 125),Z3328⟩,⟨Z992,(R u96 Z1634 96),Z2643,Z3610⟩⟩,⟨⟨⟨Z421,Z3884,Z421,Z421⟩,Z1216,Z1890,Z2833⟩,⟨⟨Z633,(R (R Z4132 u48 48) u112 112),Z633,Z633⟩,(R Z1396 u32 32),(R u57 Z2083 57),(R Z3103 u123 123)⟩,⟨(R u50 Z863 50),(R u96 Z1520 96),Z2382,Z3385⟩,⟨Z1041,(R u65 Z1675 65),(R Z2696 u114 114),Z3670⟩⟩,⟨⟨⟨Z474,Z4033,Z474,Z474⟩,(R u121 Z1261 121),(R u70 Z1940 70),Z2853⟩,⟨⟨(R u70 Z676 70),Z4156,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1417,(R (R u106 Z2169 106) u122 122),Z3231⟩,⟨Z916,(R u96 Z1561 96),(R u57 (R u50 Z2493 50) 57),Z3491⟩,⟨(R u70 Z1086 70),(R u43 Z1748 43),Z2745,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3827,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1139 71),(R (R Z1824 u44 44) u52 52),Z2781⟩,⟨⟨(R Z553 u44 44),Z4061,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1322,(R u71 Z1988 71),Z2906⟩,⟨Z735,Z1468,Z2287,(R u96 Z3299 96)⟩,⟨Z963,(R u96 Z1618 96),(R (R Z2615 u52 52) u59 59),Z3574⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3866,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R Z1189 u8 8) u32 32),Z1850,Z2812⟩,⟨⟨(R Z602 u5 5),Z4086,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1374 u123 123),Z2040,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u65 Z832 65),(R Z1505 u32 32),Z2339,Z3339⟩,⟨Z1000,(R u96 Z1638 96),Z2678,Z3621⟩⟩,⟨⟨⟨Z433,Z4017,Z433,Z433⟩,(R u57 Z1226 57),(R Z1901 u69 69),Z2837⟩,⟨⟨(R u6 Z648 6),Z4137,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1405,(R u121 Z2107 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z876,Z1526,Z2396,Z3417⟩,⟨(R Z1051 u69 69),(R u65 Z1685 65),(R Z2721 u61 61),Z3716⟩⟩,⟨⟨⟨(R u43 Z490 43),(R (R Z4040 u48 48) u112 112),(R u43 Z490 43),(R u43 Z490 43)⟩,Z1280,(R u70 Z1947 70),Z2857⟩,⟨⟨Z686,Z4160,Z686,Z686⟩,Z1421,(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨Z926,(R u96 Z1565 96),(R u57 Z2502 57),Z3510⟩,⟨(R u70 Z1095 70),(R u43 Z1754 43),(R Z2751 u125 125),Z3778⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
