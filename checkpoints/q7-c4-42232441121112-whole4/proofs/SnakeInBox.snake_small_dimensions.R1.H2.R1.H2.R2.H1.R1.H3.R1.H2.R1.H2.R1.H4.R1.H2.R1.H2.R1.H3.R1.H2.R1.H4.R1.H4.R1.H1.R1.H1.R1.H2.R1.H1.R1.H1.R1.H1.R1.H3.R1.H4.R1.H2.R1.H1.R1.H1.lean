import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2474167 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 14630469637) (lf 548883) (lf 548883)) (lf 31339370061861) (lf 8560226109437932765320) (lf 69826438291503)) (node (node (lf 1433735) (lf 16644186232) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 62128917192781) (lf 210015244632126)) (node (node (lf 119307817394327) (lf 15033303136) (lf 119307817394327) (lf 119307817394327)) (lf 33539064487979) (lf 6510338127) (lf 3244331)) (node (lf 14966579351) (lf 12819341473) (lf 1612349146651181094) (lf 3506533))) (node (node (node (lf 565253) (lf 139271) (lf 565253) (lf 565253)) (lf 1044928033423917192) (lf 129207314784459) (lf 62129856946225)) (node (node (lf 1543675923) (lf 139648178307096) (lf 1543675923) (lf 1543675923)) (lf 797232803100295312) (lf 22817570836) (lf 3350935)) (node (node (lf 50031738740763) (lf 138555109113976) (lf 50031738740763) (lf 50031738740763)) (lf 855787295844155546) (lf 140202833862815) (lf 3277119)) (node (lf 3422855203) (lf 13356277955) (lf 136355080093864) (lf 3457393))) (node (node (node (lf 79790579942186610048679940) (lf 15436144742) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129205167055019) (lf 14027432133) (lf 134155586912434)) (node (node (lf 1220629) (lf 126456051843126) (lf 1220629) (lf 1220629)) (lf 12685041829) (lf 190221820583962) (lf 3244303)) (node (lf 2214830101) (lf 1548445) (lf 123710025179297) (lf 3195211)) (node (lf 10773096719422698307588) (lf 109964384813188) (lf 1071985919098699946) (lf 3539321))) (node (node (node (lf 1286277) (lf 12215001142) (lf 1286277) (lf 1286277)) (lf 12685025453) (lf 7449731143) (lf 2072701)) (node (node (lf 87421443301523) (lf 123158724870216) (lf 87421443301523) (lf 87421443301523)) (lf 11437260579666835947558) (lf 123709890977997) (lf 3211553)) (node (lf 4228128799) (lf 12819325103) (lf 15772475619) (lf 3473751)) (node (lf 100616656707747) (lf 1646665) (lf 138554371817676) (lf 1105925)))) (node (node (node (node (lf 1597573) (lf 15435874309) (lf 1597573) (lf 1597573)) (lf 10920724719606218145828) (lf 1663051) (lf 131407411994831)) (node (node (lf 1695919) (lf 17046839422) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 114912858317001) (lf 140203773386943)) (node (node (lf 720660063086346376) (lf 128658296356966) (lf 720660063086346376) (lf 720660063086346376)) (lf 11584834534455804051482) (lf 69825498701855) (lf 3309873)) (node (lf 53328528777241) (lf 12752224432) (lf 131407277777063) (lf 3457383))) (node (node (node (lf 1613957) (lf 10201653272) (lf 1613957) (lf 1613957)) (lf 58827831877675) (lf 129207314768067) (lf 13577312605488510795824)) (node (node (lf 3422740499) (lf 119858042454056) (lf 3422740499) (lf 3422740499)) (lf 3691405331) (lf 22952001558) (lf 3514795)) (node (lf 102815008792731) (lf 68723570860077) (lf 1008928926708908190) (lf 3457347)) (node (lf 11208532131) (lf 14161600707) (lf 61030076801067) (lf 3391859))) (node (node (node (lf 7379454313395251101828) (lf 1106032) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 15906480325) (lf 2039929)) (node (node (lf 10182728842672787832836) (lf 138550679928886) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 16443023509) (lf 122610379350171) (lf 3522835)) (node (lf 10805813403) (lf 16980091053) (lf 1013431976714698912) (lf 3178833)) (node (lf 11611218085) (lf 4899528771) (lf 8389501035) (lf 3391869))) (node (node (node (lf 1679533) (lf 13422960712) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 14966989007) (lf 208915598770236)) (node (node (lf 711652314142883974) (lf 136352864600136) (lf 711652314142883974) (lf 711652314142883974)) (lf 105015642742935) (lf 139103053766813) (lf 3227941)) (node (lf 4228112407) (lf 12819292319) (lf 15772442787) (lf 3440987)) (node (lf 127005875314855) (lf 1477224663142154248) (lf 138554371571884) (lf 1089553)))) (node (node (node (node (lf 1335443) (lf 917509) (lf 1335443) (lf 1335443)) (lf 10920724719606218129416) (lf 12175256455500821782594) (lf 140203773452495)) (node (node (lf 270353) (lf 109961363914776) (lf 270353) (lf 270353)) (lf 16040583343) (lf 1008921229322190992) (lf 140203706269886)) (node (node (lf 972865490711134344) (lf 139653412798566) (lf 972865490711134344) (lf 972865490711134344)) (lf 105016045559963) (lf 69825364451407) (lf 3506487)) (node (lf 123705863954585) (lf 12617908384) (lf 1044962122311188646) (lf 3441003))) (node (node (node (lf 319495) (lf 12482723847) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 7315497035) (lf 811059)) (node (node (lf 10403094675) (lf 11275206696) (lf 10403094675) (lf 10403094675)) (lf 1532083) (lf 123709622395033) (lf 3178765)) (node (lf 120409073901723) (lf 12685107373) (lf 53332689952801) (lf 3342663)) (node (lf 12013854883) (lf 8338874188302428700867) (lf 131407546245323) (lf 3539315))) (node (node (node (lf 237573) (lf 16912539772) (lf 237573) (lf 237573)) (lf 4094042157) (lf 5436465227) (lf 25233924152)) (node (node (lf 702645114753925252) (lf 123157785346106) (lf 702645114753925252) (lf 702645114753925252)) (lf 134152365310100) (lf 122610245066955) (lf 3424537)) (node (lf 10805813397) (lf 34638576148511) (lf 843875) (lf 3391829)) (node (lf 56628003282983) (lf 98531217785703672605851654) (lf 7584194637) (lf 3506557))) (node (node (node (lf 647185) (lf 15033573472) (lf 647185) (lf 647185)) (lf 3288719399) (lf 16040714443) (lf 139104597410012)) (node (node (lf 18143619768341) (lf 126458467762266) (lf 18143619768341) (lf 18143619768341)) (lf 104465886920854) (lf 1008927827197264028) (lf 3326247)) (node (lf 10805829787) (lf 105015911309487) (lf 7315431461) (lf 3440993)) (node (lf 127005875364007) (lf 128107668906183) (lf 62129856929871) (lf 11274616837)))) (node (node (node (node (lf 1089541) (lf 16912449541) (lf 1089541) (lf 1089541)) (lf 97318121808009) (lf 120410416455883) (lf 1076488969238724782)) (node (node (lf 1319057) (lf 128653061865496) (lf 1319057) (lf 1319057)) (lf 11215841098488869093392) (lf 119860928987282) (lf 3195139)) (node (node (lf 50029859676187) (lf 139653681234026) (lf 50029859676187) (lf 50029859676187)) (lf 105015911211163) (lf 123710025195727) (lf 3359035)) (node (lf 15100813465) (lf 5033746499) (lf 136904835915945) (lf 3342703))) (node (node (node (lf 1368199) (lf 14630469639) (lf 1368199) (lf 1368199)) (lf 129204227498147) (lf 14027432139) (lf 2007219)) (node (node (lf 14161207443) (lf 102266795671606) (lf 14161207443) (lf 14161207443)) (lf 12282388643) (lf 123159866572952) (lf 3293453)) (node (lf 981886983952629915) (lf 16980091067) (lf 1585320401457250336) (lf 3457353)) (node (lf 1351717) (lf 598085) (lf 1071986469458690250) (lf 3424633))) (node (node (node (lf 9887797121271134814212) (lf 10201735192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11611234469) (lf 5302214727) (lf 16712106216)) (node (node (lf 3691192343) (lf 136351925076026) (lf 3691192343) (lf 3691192343)) (lf 31339772796951) (lf 999920078253867162) (lf 3277083)) (node (lf 14832607389) (lf 69823216672815) (lf 7181492323) (lf 3539285)) (node (lf 56628540203047) (lf 127007486173379) (lf 8389501005) (lf 3441023))) (node (node (node (lf 1302673) (lf 15704662122) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 8781650092566125297862) (lf 1139544861982818492)) (node (node (lf 10330428900450345598984) (lf 138553095848026) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279136281) (lf 1826911) (lf 3457321)) (node (lf 10671579287) (lf 140200551833775) (lf 195720318058532) (lf 3375461)) (node (lf 1384489) (lf 128106595131529) (lf 69826572574799) (lf 12482723845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14630821978) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786647049) (lf 8560262138234951729288) (lf 110620845065368920025317422)) (node (node (lf 1695879) (lf 16912449553) (lf 1695879) (lf 1695879)) (lf 12819243183) (lf 62128917192777) (lf 210015244501054)) (node (node (lf 88520954912905) (lf 136354475212896) (lf 88520954912905) (lf 88520954912905)) (lf 33539064487963) (lf 8523620447) (lf 3309867)) (node (lf 14966841503) (lf 12819243169) (lf 1612345298024710182) (lf 3359079))) (node (node (node (lf 1122437) (lf 1187847) (lf 1122437) (lf 1122437)) (lf 1044931881915957384) (lf 120410416439491) (lf 62129856716849)) (node (node (lf 1812111379) (lf 100066832859176) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 22817570836) (lf 3416479)) (node (node (lf 50031738707987) (lf 139654620758136) (lf 50031738707987) (lf 50031738707987)) (lf 846779546229620890) (lf 140202699612367) (lf 3309887)) (node (lf 3422871587) (lf 13624713411) (lf 128108541313192) (lf 3482023))) (node (node (node (lf 79791760605864921497911300) (lf 15704342535) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167022243) (lf 14832771277) (lf 16980582645)) (node (node (lf 1677893651) (lf 128655075131446) (lf 1677893651) (lf 1677893651)) (lf 12685041813) (lf 190221619118106) (lf 3260687)) (node (lf 4093911069) (lf 2072765) (lf 123709890961569) (lf 3244363)) (node (lf 95119098552483) (lf 112163408068740) (lf 1941613) (lf 3187075))) (node (node (node (lf 1679493) (lf 12482723857) (lf 1679493) (lf 1679493)) (lf 15906250925) (lf 7449862223) (lf 25502392428)) (node (node (lf 100615582834835) (lf 126457259802696) (lf 100615582834835) (lf 100615582834835)) (lf 11437260579666835947542) (lf 139103322218715) (lf 3277089)) (node (lf 6375612447) (lf 12819325087) (lf 15504007363) (lf 3490135)) (node (lf 127004935774371) (lf 44535120453701) (lf 138554371817644) (lf 1089543)))) (node (node (node (node (lf 1204359) (lf 15436128358) (lf 1204359) (lf 1204359)) (lf 10920688686960707141640) (lf 58829979623499) (lf 131407411994799)) (node (node (lf 927837191354318982) (lf 92369177608216) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 123709085573325) (lf 17114710238)) (node (node (lf 7969714099905612644488) (lf 15435956326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834534455803985946) (lf 6376087631) (lf 3359031)) (node (lf 10625473221738958618640) (lf 12752224416) (lf 131407143297191) (lf 3506535))) (node (node (node (lf 1105927) (lf 11275395112) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 981897982156300482) (lf 13577312605488510795824)) (node (node (lf 3422773267) (lf 123156577386536) (lf 3422773267) (lf 3422773267)) (lf 3959840803) (lf 22951804950) (lf 3383707)) (node (lf 120407194837147) (lf 68723570860061) (lf 1144037465621479582) (lf 3162439)) (node (lf 11476967587) (lf 15235342531) (lf 13355938164705535475786) (lf 3424627))) (node (node (node (lf 237585) (lf 16643981319) (lf 237585) (lf 237585)) (lf 3288703019) (lf 15906611405) (lf 3080313)) (node (node (lf 10268876947) (lf 139650191573046) (lf 10268876947) (lf 10268876947)) (lf 103366039732372) (lf 121510733439179) (lf 3277077)) (node (lf 10537361557) (lf 16980091037) (lf 1013431976446263456) (lf 3244369)) (node (lf 774711505958748292) (lf 6912811079) (lf 7315742797) (lf 3416479))) (node (node (node (lf 918828892453732484) (lf 14630469649) (lf 918828892453732484) (lf 918828892453732484)) (lf 8707709976289488486564) (lf 16040730831) (lf 208915598770236)) (node (node (lf 819742003801809030) (lf 138551887888456) (lf 819742003801809030) (lf 819742003801809030)) (lf 104465887019174) (lf 139103322218701) (lf 3162407)) (node (lf 6375596055) (lf 17114325175) (lf 1053968771877191842) (lf 3318163)) (node (lf 100617059360931) (lf 1477224663142137864) (lf 1957999) (lf 1187973)))) (node (node (node (node (lf 1597587) (lf 1089648) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 12175328513094859710530) (lf 140203773452463)) (node (node (lf 401425) (lf 119856968712216) (lf 401425) (lf 401425)) (lf 1450033) (lf 1008921229322158224) (lf 140203706269886)) (node (node (lf 972865490711117960) (lf 15704391786) (lf 972865490711117960) (lf 972865490711117960)) (lf 103916399648939) (lf 69825364451359) (lf 3522871)) (node (lf 15100813471) (lf 1597507) (lf 1071984270166769830) (lf 3457387))) (node (node (node (lf 581639) (lf 12483354682) (lf 581639) (lf 581639)) (lf 102816082665643) (lf 5436448837) (lf 24831082546)) (node (node (lf 14161191059) (lf 136350717116456) (lf 14161191059) (lf 14161191059)) (lf 1466531) (lf 136904298930329) (lf 3195149)) (node (lf 120409073868947) (lf 16980091067) (lf 193520556818512) (lf 3375433)) (node (lf 12013887651) (lf 1613893) (lf 131407546245291) (lf 3252619))) (node (node (node (lf 368645) (lf 17046683655) (lf 368645) (lf 368645)) (lf 4094009381) (lf 5436465223) (lf 25233924152)) (node (node (lf 1237015) (lf 126456320278586) (lf 1237015) (lf 1237015)) (lf 1098981675118133396) (lf 122610245066907) (lf 3490073)) (node (lf 12684894365) (lf 69823216705591) (lf 876643) (lf 3424597)) (node (lf 56628540153895) (lf 113812943986883) (lf 7584194605) (lf 3359103))) (node (node (node (lf 385055) (lf 15435874321) (lf 385055) (lf 385055)) (lf 4228259887) (lf 14966972615) (lf 139104597409980)) (node (node (lf 13745439023113) (lf 128657491050586) (lf 13745439023113) (lf 13745439023113)) (lf 855784546461073558) (lf 1135030266232520860) (lf 3375401)) (node (lf 10805829783) (lf 140200551866551) (lf 195720318304324) (lf 3473761)) (node (lf 6715398561535624495238) (lf 119311039013061) (lf 62129856929839) (lf 11275378728)))) (node (node (node (node (lf 73733) (lf 16912523388) (lf 73733) (lf 73733)) (lf 128104984289445) (lf 129206509478091) (lf 1144045712696787118)) (node (node (lf 1450129) (lf 10201464856) (lf 1450129) (lf 1450129)) (lf 11879702701) (lf 2785348) (lf 3219847)) (node (node (lf 32437539397651) (lf 16643981424) (lf 32437539397651) (lf 32437539397651)) (lf 102816351084699) (lf 140202833862875) (lf 3391803)) (node (lf 8264866511433774596240) (lf 6644359235) (lf 128108608430249) (lf 3375473))) (node (node (node (lf 1630343) (lf 14630838362) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 13758980293) (lf 1859795)) (node (node (lf 12013756563) (lf 109963377180726) (lf 12013756563) (lf 12013756563)) (lf 12282388627) (lf 136354476007576) (lf 3326221)) (node (lf 981886983952621714) (lf 139100906021037) (lf 193520556703776) (lf 3490121)) (node (lf 2751766563) (lf 630853) (lf 1071986469458690218) (lf 3449251))) (node (node (node (lf 1286289) (lf 11274616849) (lf 1286289) (lf 1286289)) (lf 12684992683) (lf 6375989323) (lf 16712106200)) (node (node (lf 3691175955) (lf 138550948364346) (lf 3691175955) (lf 3691175955)) (lf 34638307680295) (lf 999920078253801626) (lf 3490077)) (node (lf 8117414157133615939732) (lf 69823216672799) (lf 6913024067) (lf 3359063)) (node (lf 88858040197222780681601030) (lf 927851487757353094) (lf 8389500973) (lf 3473791))) (node (node (node (lf 1433745) (lf 917521) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 1712209) (lf 2089087)) (node (node (lf 10330428900450345582600) (lf 139652607492186) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279021593) (lf 6510338139) (lf 3506473)) (node (lf 12819095707) (lf 140200551833759) (lf 1892455) (lf 3391845)) (node (lf 26940786663461) (lf 128107132035209) (lf 69826572574767) (lf 12483338298))))) (node (node (node (node (node (lf 1204357) (lf 15033171973) (lf 1204357) (lf 1204357)) (lf 31338833158153) (lf 8560262142083443769480) (lf 110621361574202983892762670)) (node (node (lf 1433759) (lf 16912621692) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 101553310987325458780586000) (lf 1720444884026638398)) (node (node (lf 119307817394325) (lf 138553498501216) (lf 119307817394325) (lf 119307817394325)) (lf 34638576115755) (lf 6510338079) (lf 3178801)) (node (lf 1318945) (lf 12685025441) (lf 1612349146650951718) (lf 3408231))) (node (node (node (lf 1220741) (lf 1105937) (lf 1220741) (lf 1220741)) (lf 1044931881915941000) (lf 129206509461699) (lf 1657386792662171728)) (node (node (lf 3422724115) (lf 102265856147496) (lf 3422724115) (lf 3422724115)) (lf 3959873587) (lf 6375923735) (lf 3449251)) (node (node (lf 10404224882845128286226) (lf 139654889193596) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855786745484361882) (lf 140202699612319) (lf 3350935)) (node (lf 6644097059) (lf 15235326147) (lf 136355079848104) (lf 3506545))) (node (node (node (lf 110512261243017) (lf 15704580202) (lf 110512261243017) (lf 110512261243017)) (lf 837765199746654370) (lf 15906513101) (lf 2040053)) (node (node (lf 1946329107) (lf 12214730806) (lf 1946329107) (lf 1946329107)) (lf 12013838485) (lf 122610379350227) (lf 3293455)) (node (lf 4093878293) (lf 16980091053) (lf 8302034753247350751392) (lf 3293515)) (node (lf 11342749859) (lf 112163609419908) (lf 7584194667) (lf 3219847))) (node (node (node (lf 1417373) (lf 12483436602) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 14027448523) (lf 208915598770236)) (node (node (lf 100615985504407) (lf 128656283091016) (lf 100615985504407) (lf 100615985504407)) (lf 11437233557518980268054) (lf 123709890977949) (lf 3326241)) (node (lf 2080595991) (lf 17114325179) (lf 15504007331) (lf 3359067)) (node (lf 100617059377319) (lf 1477224663142154308) (lf 130307833036972) (lf 139269)))) (node (node (node (node (lf 1335431) (lf 15704342533) (lf 1335431) (lf 1335431)) (lf 10920724715757726105608) (lf 58829979639883) (lf 140203773485263)) (node (node (lf 1187857) (lf 100065759117336) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 123709085573321) (lf 17114710206)) (node (node (lf 972865490711134356) (lf 136354877866086) (lf 972865490711134356) (lf 972865490711134356)) (lf 11584834533905444192282) (lf 8523604059) (lf 3408183)) (node (lf 10625756950164884652048) (lf 104466222547104) (lf 1071984270166999238) (lf 3359083))) (node (node (node (lf 73735) (lf 12214255623) (lf 73735) (lf 73735)) (lf 58827831861283) (lf 1053955576194228418) (lf 1657386792661942320)) (node (node (lf 10109040946669330530323) (lf 126455112319016) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3959840787) (lf 188022797156374) (lf 3178761)) (node (lf 120409073885339) (lf 1423171021246398492) (lf 1144037465621381278) (lf 3211591)) (node (lf 15235063971) (lf 14161633475) (lf 13355938164705535475754) (lf 3473779))) (node (node (node (lf 368657) (lf 16644104312) (lf 368657) (lf 368657)) (lf 3020251173) (lf 8707854109071898132676) (lf 25233924152)) (node (node (lf 10537312403) (lf 109963645616186) (lf 10537312403) (lf 10537312403)) (lf 134153036513444) (lf 121510733439131) (lf 3211543)) (node (lf 12684861595) (lf 1564735) (lf 1013430876934635680) (lf 3342673)) (node (lf 1368103) (lf 6912794691) (lf 7315742765) (lf 3441021))) (node (node (node (lf 253969) (lf 14630920282) (lf 253969) (lf 253969)) (lf 1433647) (lf 13893198023) (lf 139104664527069)) (node (node (lf 819742003734659206) (lf 139651399532616) (lf 819742003734659206) (lf 819742003734659206)) (lf 104465887019158) (lf 139103322218653) (lf 3227943)) (node (lf 6375858207) (lf 17114325167) (lf 7315677253) (lf 3375457)) (node (lf 127005338427555) (lf 128106595147973) (lf 62129856929895) (lf 10200743941)))) (node (node (node (node (lf 1597603) (lf 16643981317) (lf 1597603) (lf 1597603)) (lf 128104447402149) (lf 12175328519692063703115) (lf 1144045712696983758)) (node (node (lf 663569) (lf 123155503644696) (lf 663569) (lf 663569)) (lf 62125695688745) (lf 14698569923) (lf 3162371)) (node (node (lf 1269787) (lf 136355146301546) (lf 1269787) (lf 1269787)) (lf 105015911276715) (lf 8523604047) (lf 3178809)) (node (lf 10805813401) (lf 4765294659) (lf 1071983720075411622) (lf 3285391))) (node (node (node (lf 1122439) (lf 13422362631) (lf 1122439) (lf 1122439)) (lf 129204361732267) (lf 7315529805) (lf 2007267)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 1466515) (lf 136903761928345) (lf 3244301)) (node (lf 837756402579759250) (lf 12685107373) (lf 193520556818464) (lf 3408201)) (node (lf 15235113123) (lf 5167947843) (lf 130307900137643) (lf 3375481))) (node (node (node (lf 368669) (lf 17046757502) (lf 368669) (lf 368669)) (lf 7315365933) (lf 6376005711) (lf 136905641238745)) (node (node (lf 1677910035) (lf 128655343566906) (lf 1677910035) (lf 1677910035)) (lf 134153036398740) (lf 120410684874907) (lf 3522841)) (node (lf 14832378013) (lf 69823216705583) (lf 811075) (lf 3473749)) (node (lf 56628003266595) (lf 127007083520195) (lf 68727060930637) (lf 3383707))) (node (node (node (lf 647199) (lf 15436226662) (lf 647199) (lf 647199)) (lf 7449485359) (lf 16040714439) (lf 139104597278908)) (node (node (lf 31338296188949) (lf 14630649946) (lf 31338296188949) (lf 31338296188949)) (lf 31339772715033) (lf 1135028616763637916) (lf 3408169)) (node (lf 12819112095) (lf 140200551866543) (lf 195720318304292) (lf 3490145)) (node (lf 8486285992611741450374) (lf 128107132035269) (lf 69826572574823) (lf 12214255621)))) (node (node (node (node (lf 172037) (lf 17046683653) (lf 172037) (lf 172037)) (lf 792726454291169416) (lf 120410282221763) (lf 1144045712428351662)) (node (node (lf 1712273) (lf 136349643374616) (lf 1712273) (lf 1712273)) (lf 11879702697) (lf 2785300) (lf 3227907)) (node (node (lf 50031738724379) (lf 16912449648) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844221098) (lf 123710025195679) (lf 3440955)) (node (lf 2617548835) (lf 6644392003) (lf 136904835670185) (lf 3408241))) (node (node (node (lf 1122313) (lf 15033491552) (lf 1122313) (lf 1122313)) (lf 102816082649251) (lf 14832738507) (lf 1859763)) (node (node (lf 14161240211) (lf 119858981978166) (lf 14161240211) (lf 14161240211)) (lf 12550824099) (lf 1794139) (lf 3162383)) (node (lf 1946378261) (lf 139100906021021) (lf 123710025212121) (lf 3539273)) (node (lf 3020202019) (lf 112713432342723) (lf 1071986469458493610) (lf 3473785))) (node (node (node (lf 1417361) (lf 11275477032) (lf 1417361) (lf 1417361)) (lf 15906218155) (lf 7449731147) (lf 136905574121688)) (node (node (lf 3691241495) (lf 139650460008506) (lf 3691241495) (lf 3691241495)) (lf 34638307680279) (lf 990912328639266970) (lf 3359007)) (node (lf 1302559) (lf 11732412989545260630046) (lf 6913024035) (lf 3408215)) (node (lf 88859811084653856798556166) (lf 1035941177416278150) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 1695889) (lf 1187952) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 62128917192783) (lf 69826438225983)) (node (node (lf 88520954929301) (lf 126458870415456) (lf 88520954929301) (lf 88520954929301)) (lf 1405154423445192728) (lf 69825498701915) (lf 3162411)) (node (lf 14966579355) (lf 9371806279240076607646) (lf 56631493189671) (lf 3424613)) (node (lf 31338833174565) (lf 8560262142083443769540) (lf 69826438324327) (lf 13422362629))))) (node (node (node (node (node (lf 1335429) (lf 15033475168) (lf 1335429) (lf 1335429)) (lf 89462576903014139050622984) (lf 8560262142083443753096) (lf 140203773485287)) (node (node (lf 1695903) (lf 17046683665) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 101553901283135817486237712) (lf 1720444884026638398)) (node (node (lf 119307280490633) (lf 139653010145376) (lf 119307280490633) (lf 119307280490633)) (lf 11584834534455804051498) (lf 69825498701903) (lf 3211569)) (node (lf 53328528793625) (lf 104466222547104) (lf 131407277777095) (lf 3424615))) (node (node (node (lf 1351813) (lf 1187975) (lf 1351813) (lf 1351813)) (lf 1400875) (lf 129207314800843) (lf 1657386792662171696)) (node (node (lf 1812127763) (lf 109962437656616) (lf 1812127763) (lf 1812127763)) (lf 3691405347) (lf 22952001606) (lf 3482023)) (node (lf 10404368998033204142098) (lf 1548349) (lf 1144037465621479630) (lf 3547567)) (node (lf 3422904355) (lf 13624729795) (lf 1925227) (lf 3359091))) (node (node (node (lf 6198790635083801870468) (lf 917511) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053937981860438178) (lf 14832738501) (lf 2072821)) (node (node (lf 1946361877) (lf 136351656640566) (lf 1946361877) (lf 1946361877)) (lf 12684927125) (lf 122610379350219) (lf 3326223)) (node (lf 10478020867438799962132) (lf 16980091037) (lf 1013431976714764448) (lf 3342667)) (node (lf 11611185315) (lf 1630279) (lf 68727060930667) (lf 3375485))) (node (node (node (lf 1679517) (lf 13422362641) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 14027448519) (lf 25502392380)) (node (node (lf 100615985488019) (lf 13422690376) (lf 100615985488019) (lf 100615985488019)) (lf 11437260579116744491030) (lf 139103053766861) (lf 3195173)) (node (lf 4228112411) (lf 12819292335) (lf 15772442819) (lf 3391835)) (node (lf 127005338443943) (lf 1477220814650114056) (lf 1135037413930401964) (lf 1187845)))) (node (node (node (node (lf 1597575) (lf 15704563818) (lf 1597575) (lf 1597575)) (lf 10920724719606218145800) (lf 58829979607107) (lf 140203773485231)) (node (node (lf 139273) (lf 102264782405656) (lf 139273) (lf 139273)) (lf 16040452263) (lf 123709085556937) (lf 17114579134)) (node (node (lf 972861642219094152) (lf 138553901154406) (lf 972861642219094152) (lf 972861642219094152)) (lf 105016045559979) (lf 6376087583) (lf 3424567)) (node (lf 10805829785) (lf 12752126112) (lf 1071984270166999206) (lf 3391851))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (lf 10994520702001000833058) (lf 5167996997) (lf 1657386792527724592)) (node (node (lf 10134659219) (lf 128654135607336) (lf 10134659219) (lf 10134659219)) (lf 1499315) (lf 136904298930377) (lf 3293449)) (node (lf 102815008776339) (lf 1548475) (lf 1843297) (lf 3227975)) (node (lf 11476983971) (lf 15235375299) (lf 13355929156955920744490) (lf 3506547))) (node (node (node (lf 630801) (lf 16912449543) (lf 630801) (lf 630801)) (lf 3288703013) (lf 1695823) (lf 25233924152)) (node (node (lf 10537345173) (lf 119859250413626) (lf 10537345173) (lf 10537345173)) (lf 134153036513428) (lf 121510733373595) (lf 3277079)) (node (lf 14832345243) (lf 34638576148527) (lf 1859683) (lf 3375445)) (node (lf 56627600613411) (lf 6912860231) (lf 8389533805) (lf 3473789))) (node (node (node (lf 385041) (lf 15033171985) (lf 385041) (lf 385041)) (lf 3288719403) (lf 14966972619) (lf 139104127525053)) (node (node (lf 1253401) (lf 123159932829786) (lf 1253401) (lf 1253401)) (lf 100617260679318) (lf 1135030266232520908) (lf 3309863)) (node (lf 86441664369572614550798358) (lf 17114325151) (lf 6644342821) (lf 3408225)) (node (lf 127005875298467) (lf 128107132035271) (lf 69826572574827) (lf 10201636888)))) (node (node (node (node (lf 873787397950718084) (lf 16644087928) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289447) (lf 113813212455107) (lf 1144045712696983726)) (node (node (lf 1187977) (lf 126454038577176) (lf 1187977) (lf 1187977)) (lf 62125695672361) (lf 14698569875) (lf 3187075)) (node (node (lf 32437673631771) (lf 138554169589866) (lf 32437673631771) (lf 32437673631771)) (lf 105015911276699) (lf 8523603999) (lf 3309881)) (node (lf 15100813469) (lf 5033730115) (lf 136904835915977) (lf 3309935))) (node (node (node (lf 1237127) (lf 13422878792) (lf 1237127) (lf 1237127)) (lf 102815948431523) (lf 7315497029) (lf 2007251)) (node (node (lf 12013723795) (lf 139649252048936) (lf 12013723795) (lf 12013723795)) (lf 12550856883) (lf 136354476007624) (lf 3260685)) (node (lf 981871590655615122) (lf 12685107357) (lf 1585320401457250336) (lf 3424585)) (node (lf 8338730055520019054755) (lf 565315) (lf 131407411962059) (lf 3408249))) (node (node (node (lf 630829) (lf 10200743953) (lf 630829) (lf 630829)) (lf 11879686315) (lf 7449747535) (lf 136905574121688)) (node (node (lf 2080579607) (lf 12483166266) (lf 2080579607) (lf 2080579607)) (lf 1499191) (lf 999920078253867210) (lf 3162395)) (node (lf 14832345237) (lf 69823216705567) (lf 811043) (lf 3490133)) (node (lf 56628540137507) (lf 127007486189767) (lf 68727060930605) (lf 3408255))) (node (node (node (lf 9961593105864873607174) (lf 15704342545) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243499) (lf 16040845519) (lf 139104060407996)) (node (node (lf 10330428896601853558792) (lf 136354072559706) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524279136297) (lf 1135030266232406172) (lf 3424553)) (node (lf 14966595743) (lf 140200551866527) (lf 195719646969892) (lf 3514795)) (node (lf 8486322024707295297670) (lf 128107668906181) (lf 62129856897071) (lf 12214902838)))) (node (node (node (node (lf 303109) (lf 17046741118) (lf 303109) (lf 303109)) (lf 1044931881915957412) (lf 129206375243971) (lf 62129856946257)) (node (node (lf 1204243) (lf 138548666662936) (lf 1204243) (lf 1204243)) (lf 11879686313) (lf 22817570836) (lf 3326211)) (node (node (lf 32437673615379) (lf 17046683760) (lf 32437673615379) (lf 32437673615379)) (lf 855787295844221082) (lf 140202833862863) (lf 3277117)) (node (lf 2885984291) (lf 11880144576919061954627) (lf 136355080093896) (lf 3441009))) (node (node (node (lf 40134926082057) (lf 15435874311) (lf 40134926082057) (lf 40134926082057)) (lf 129204361715875) (lf 15906480331) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 123157516910646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 190221820584010) (lf 3211535)) (node (lf 4093878299) (lf 1548461) (lf 123710025212065) (lf 3162443)) (node (lf 3020234789) (lf 918844288368394372) (lf 1062978719843958954) (lf 3506553))) (node (node (node (lf 1679505) (lf 12214255633) (lf 1679505) (lf 1679505)) (lf 11879686309) (lf 6375989319) (lf 16712007896)) (node (node (lf 84022336846697872777953286) (lf 119860189937736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34638307581975) (lf 999919527894007962) (lf 3178785)) (node (lf 2214846487) (lf 12819325111) (lf 7181459523) (lf 3424599)) (node (lf 96218610196643) (lf 1035941177349128326) (lf 139104127639725) (lf 57349))) (node (node (node (lf 1302663) (lf 16643981329) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 53331750395977) (lf 210015244632158)) (node (node (lf 119307280507029) (lf 128657893703776) (lf 119307280507029) (lf 119307280507029)) (lf 1531963) (lf 53332690034719) (lf 3195179)) (node (lf 12819095703) (lf 12819341489) (lf 1612349146651181126) (lf 3457381)) (node (lf 31339370061863) (lf 7969930299079227113608) (lf 69826438291535) (lf 13422862408))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16e2493c1e90b21 0x1ed2494c3a50746 0x18cc32687a70faa 0x24b635287cc9257) (w 0x1afc03b492f8cc6 0x1a643e286be9263 0x764499c00300ee 0x108c1d8493583ae)) (q (w 0x24e61dc88e0926f 0x249a49dc3530d01 0xcbc18f49278c7a 0x1774035493d8562) (w 0x1ed4325493f8bbe 0x250e3ad89418d56 0x1ed4385c7d50e15 0x251e32882e1128b))) (q (q (w 0x16434a87c30d61 0x10a42df49498006 0x1a54001494b8ace 0x25362f685808d2b) (w 0x1ace02c869b0d65 0x10fc03546bf8d7e 0x253e2dd85c104d2 0x1aa4a8c33d127d)) (q (w 0x1aac3a7495389ce 0x255e2b0864092ab 0x1a2418f86390ce5 0x25543ad45b38b66) (w 0x2566254849d12ab 0xf2c44a84b511c1 0x257606c82e292b7 0x15cc4afc6a70efd)))) (q (q (q (w 0x258e1db857292c3 0x13624b2c363063d 0x30424e49678266 0x25ae3d1878892d3) (w 0x25b606e80db1269 0x25be3bd87cb0f6d 0x19c24b8c2330641 0x18e418e4973887e)) (q (w 0x17b447e49758cea 0x25e6148808a92ef 0x16aa3c6c7d50f19 0x19024bdc5530b92) (w 0x17142d6497d8c8a 0x90c2e0497f8aa6 0x25e623a89789303 0xa4c1c26f045d))) (q (q (w 0x1a6e34d86990aaa 0x196a4b9c43d12e5 0x15442ba49858966 0x26261dc8576930f) (w 0x1e0a4c5c44700d5 0xd0c339498d8faa 0xbba4c8c647131f 0xd0c1c84993855e)) (q (w 0x142c1e784a6932b 0x1cbe3d9872e8a17 0x1d7c4cbc7bb0fb1 0x15fa4cdc6871333) (w 0x26761e784a708c6 0x194a39dc6a90e75 0x18ca4cfc6ab0f6a 0x1aac38c49a18546))))) (q (q (q (q (w 0x268e32186588e33 0x1ef2376c7b30dd9 0x15442bb49a58f46 0x1ee43dd879e934f) (w 0x15fc4c687b49353 0x26b62e788109357 0x1ed44d7c7d50fa5 0x26ce322865c9363)) (q (w 0x1cd44dac7cb0ea1 0x1dfc3d18754936f 0x1d5a4ddc49f1373 0x26c432749bd8d52) (w 0x27061a2806a937f 0x1a8c4e1c7b70c9d 0x180403b49c58ea2 0x272621484de938f))) (q (q (w 0x1a0c3408463138d 0x193c3da86ab0fa6 0x1be24e3c7e50fbe 0xabc17649a5934a) (w 0x273627e86829397 0x24f24e7c6a30f09 0x1bcc10649d186ca 0x8400e849e8de7)) (q (w 0x1a8c3e4866693a7 0x275e3e587c893ab 0x1be24ecc5990cb1 0x25ac2c049db8d4e) (w 0x1e6c31349dd8f7a 0xbb24efc7d30d56 0xce418f49e1856e 0x81e10387f093c7)))) (q (q (q (w 0x19fa4f2c3430715 0x118433f49e78bf2 0x173c4c349e9894e 0x27b63a789d293d7) (w 0x1a024f7c2b1063d 0x26ca4f8c68308c6 0x1f0c36b49f38b3a 0x27d635287b88daf)) (q (w 0x1dea4fbc7770da5 0x120c40849f98f96 0x26fe4df867e93f7 0x27f635487bf0c9d) (w 0x19fa4ffc6450cb5 0x1aa43e8445788ae 0x1dc2500c7570cce 0xa340454a038d4a))) (q (q (w 0x19fc4d7876c940b 0x28260f48992940f 0x1a044a0c9410fa5 0x2836308868a9417) (w 0xc7a507c5030d05 0x163a508c2b706e6 0xd7c4f04a1383d2 0x15442fa858093c3)) (q (w 0xb441a080d0942b 0x15442bf4a17859a 0x1d4a50dc5f51433 0xdac4e54a1d925a) (w 0x8400f89a6943f 0x1edc351877b1443 0x26223bdc8090c96 0x1de42bb4a239376)))))) (q (q (q (q (q (w 0x1de2512c7d30d56 0x1eec37b4a27935e 0x28a62ff867e8def 0xfaa515c3430ce9) (w 0x173c3314a2d8906 0x1d443e5876e945f 0x28ce51088089463 0x129634184a507cd)) (q (w 0x207451ac34d141d 0x129251bc9cb06d6 0x274c3a886a30e6a 0x20741a680210036) (w 0x12bc3fe89cb06d6 0x27fc3e98a37100a 0x3643fa89ed0d56 0x1a8436344a581a6))) (q (q (w 0xcbc16646a180ee 0xd3417646c78562 0x115a4e3c2af138e 0x7a43bd445788aa) (w 0x27b62e786648ef7 0x28de2ac83cb0afd 0x202413a81e9040d 0x1a5c35e89c700ee)) (q (w 0x73428a818d0dbe 0xbbc3418681141e 0x1f7c15789cb069a 0x1443f2801f0036) (w 0x1be43da86ab0fa6 0x3ec32787bd0d4e 0x193c3df86a90da6 0x1132028c01d0036)))) (q (q (q (w 0x287c40e40fb8916 0x205406b80d300a2 0x14606c87f5094a 0xd7436187950e41) (w 0x1dec4c9420780ee 0x1fd402882fb0fe2 0x34c252881501b2 0x12964c6877880a3)) (q (w 0x129a354c7d50eb5 0x1eec3af46d392aa 0x1c864cc84a68df3 0x198a3bdc503141e) (w 0x26b42bc47df8f9a 0x1cd44fd83ea8fcb 0x1ff440287510d46 0x26b625a84b313a6))) (q (q (w 0x2064010801f0fc9 0x26bc3e347e58c86 0x19624fdc663138f 0x1d6c2534a398c8a) (w 0x6c4d64a3b8d56 0x1d544e949ad8042 0x196c3f2877f0d4e 0x1f9602887ed135a)) (q (w 0x17d435587d30d0d 0x1f9440a49ad8ef2 0x28f62b0858c8fcb 0x1d54353877f0aed) (w 0x29064da87b6947f 0x14d2521c353141d 0x7342ca4a4589f6 0x29260cc8110948f))))) (q (q (q (q (w 0x1a0a39cc7a30e71 0x1edc3254a4b9282 0x1d44527c6a3149b 0x274a529c49f14a3) (w 0x25bc3254a5194a2 0x295e1a182ce94ab 0x18ca52cc36b0d1d 0x1f1c52dc6ab0f4e)) (q (w 0x254a52fc66914bb 0x19cc1a2895389d2 0xd1c33a4a618ce2 0x299622383c294c7) (w 0x112c03584ed0bcd 0x1a3c1b789788bcf 0x25cc2154a678d16 0x27061a389c094d3))) (q (q (w 0x1f1c35587d31275 0x10ec1e14a6b8cce 0x1f0c39f4a6d8746 0x103c20589488e7f) (w 0x130425f811d0246 0x19c2537c229045a 0x19041d68a690996 0x1b143b5879694e3)) (q (w 0x126a3cbc0770c06 0xee42b989b99372 0x29d652787c894e7 0x29e62e38a778cc6) (w 0x15cc53dc92f0ef9 0xe3a53fc3b914fb 0x26f424e4a8186d6 0x1efa542c7d11507)))) (q (q (q (w 0x2a044304a839506 0x2a262e48662950f 0x1edc545c6a30f92 0xf2c2534a8d8c96) (w 0x21e45468884951f 0x1a5634b86949523 0x220234bc9bb0ae5 0x15ca548ca910c8a)) (q (w 0xbec42e4a938772 0x7a44304a958b36 0x24bc3dc4a978446 0x2a463238a909533) (w 0x16254dc7a90c65 0x296c3da46b18d62 0x2a7e2a9892a953b 0x2a4a550c5531539))) (q (q (w 0xdac3464aa38b8a 0x2a9e1dc8868954b 0x12aa554c0d90955 0x1afc03b4aab878e) (w 0x1a663e286988d7f 0x154c556c5c50ae5 0x2ac63388884955f 0x18ca559c3270599)) (q (w 0x31c4a44ab5854a 0x208c3f3808d0186 0x2ae62e48664956f 0x3041684abb910a) (w 0x172c1dd8572957b 0xad400b45cb8aa6 0x6e455e849c957f 0x221255ec5531342))))))) (q (q (q (q (q (q (w 0x2a4455e4ac18686 0x2af63d4875110f2 0x2aee1a18abb10f1 0x2af2561c5fd0b01) (w 0x120c3174a4f949e 0x2b1e2418624958b 0x1df2564c2af0599 0x253443a492d925a)) (q (w 0x8940e6859910fa 0x2b2e04d8097043a 0x1604566c1fb0c4d 0x172442e85530bda) (w 0x1e1443c887d10ea 0x2b3e55e86a30f3a 0xa9417082010c4d 0xdac340888895a3))) (q (q (w 0xd345668ad110c2 0x28b61dc8a2c959b 0xbd442c84b310e2 0x36442c4205840a) (w 0x7ec56288710966 0xa9410282e105c6 0x17bc444836b10c2 0x165c43e8869159a)) (q (w 0xd3444285c9159e 0x2641c8838f0686 0x1e7439a870d0136 0x217436388650fae) (w 0x1e1452788811596 0x6e42a98abd0d46 0x19fa102c8791522 0x2b2e2f78abd8a06)))) (q (q (q (w 0x293c44082050cb1 0x24b455c42059522 0x127450e8668959b 0x1a943be8574943b) (w 0x2b462fe857e959f 0x1aac569c7790ae9 0x15ac3204ad58fa6 0x2a4c1dc89ba95af)) (q (w 0x1a943e68aba95b3 0x21e42a985750efa 0x2b0255dc205064e 0x2aee43c8abb0b92) (w 0x21e42e486731109 0x2aee5488abb0b86 0x15d2560c42d09bd 0x2b5433f4adb8aa6))) (q (q (w 0x1dfc2ba4add8bde 0x30424e87550d4e 0x2b86271867495bf 0x154c1028abb15bd) (w 0x7bc2ca4abb90f2 0x2b8e52a857495bf 0xbe454b4ae58aa6 0x15d254bc09b012e)) (q (w 0x2a143314ae794f6 0x2ba6541864a950b 0x29544c44aeb8182 0x2bbe2f5868a95db) (w 0x2bc62a985c515b9 0x19fa579c4970269 0x6b43204af58bde 0x268416884c50396))))) (q (q (q (q (w 0x165c2ce86190d16 0x126c27883b910d2 0x17c02e805b0fd6 0x154c548807d00f6) (w 0x1aac3d38abb10f2 0x1dfc35387550ef2 0x2bde27d85329343 0x14bc4d04af98906)) (q (w 0x17402f85e50ce2 0xee424d49a19522 0x12bc57dc8691523 0x1a9c3aa89a110e2) (w 0x171443e49a18efe 0x21e42a989a10aea 0x1d5454849a1840a 0x2b9a57ec77f0d4e))) (q (q (w 0x154c4d088850b92 0x26224d0c20510f2 0x12bc43483b91372 0x2bfe10288790aa6) (w 0x21c42818af110f9 0x2684578c88915fe 0x21e24d0c20510f2 0x10aa578c20515e2)) (q (w 0x16f42dd84c7075e 0x16e21d7c07d00be 0x9140d981b514e2 0x19c41d7830f14e3) (w 0x190c346868b0ce6 0x2bfe03e807b00ba 0x1ec02e8a71075d 0x1d8a1d7c67100fa)))) (q (q (q (w 0x29c625489fd93fa 0x13d2580c0d90951 0x131402f805b0686 0x2c0e4e2849c898b) (w 0x2c1604d80990721 0x2562583c6a90f69 0x131458249598182 0x25660698958898b)) (q (w 0x1e4413811301d1 0x1942582c099012e 0x101c1ff83df152a 0x27404b807d104e) (w 0x4c0718859154e 0x3aa54ac3b3160a 0x1ed424d8a950226 0x12a43ad86ab0e9e))) (q (q (w 0x26404b8079104e 0x27fc44040eb81a6 0x3ae27c895901d6 0x1d6c355876d0a69) (w 0x1b4e369849c92b3 0x1ee254ac3270ccd 0x3045814a039406 0x26404b8110954f)) (q (w 0x26417c8a86960b 0x287c4304a878136 0x1aac3ad8b011613 0x2164543864f0f6a) (w 0x1f403c852d160a 0x27fc44080eb09f2 0xd0c333888481d7 0x1a8c3e48391064e)))))) (q (q (q (q (q (w 0x192c04d80990f6e 0x14f44ff875b9102 0xf7c1e18400960b 0x1f4413805f0fd6) (w 0x1002585c09d012e 0x2c2c586c3ab074a 0x126a585c09d012e 0xf2c1dc84a712aa)) (q (w 0x1742f2898e92ab 0x1f2c3d4498f80be 0x2c4655a8b0f8eba 0x15aa4abc957131d) (w 0x3b22b5c0110026 0x26403c88271502 0x2aec2b581090136 0xeba4c7c099012e))) (q (q (w 0xe4434483650cde 0x192425d898f071e 0x2c14075809b0132 0x1a243378afe875f) (w 0x22044d0838f0722 0x25544348b0b075e 0x3ac27c809b0132 0x19044ab8875160a)) (q (w 0x1ddc38843af898a 0xc5412249578ec6 0x1ec02e868d0b82 0xec455f43158c7a) (w 0x255443483f107ee 0x268418a860710ea 0x196431e88270fd6 0x75c2c043158566)))) (q (q (q (w 0xb0c1c8498f8aa2 0x26c04c80970212 0x12ec15782b501da 0x13e441383af062a) (w 0x14a426380eb098a 0x3ae03c807d160a 0x3aa18ac1410a69 0x146c27a40eb8c8e)) (q (w 0x17c02d80eb09ee 0x3ac582852c81d7 0x2652075c07d00f2 0x16e21d7c09b0132) (w 0x26f424d44c58ac2 0x1eec3c349958fba 0x1c3a55fc7d91343 0x2c163ec870f8f76))) (q (q (w 0x18cc2c089cf0f51 0x120c29947a983a6 0x2c2e0e98580939f 0x280e4e78a030c95) (w 0x2c4e35187511521 0x1e1c35287d90cfd 0x1e1e2fa867e8d4b 0xffa58ac9410cfd)) (q (w 0x1dcc2994b178766 0xc72353c7a10d4e 0x15a44c04b19856e 0x17b42ac857e9303) (w 0x2c762cc885c9637 0x199c58fc9d70edd 0x17d458a4b218a6a 0x2c9654c864c9647))))) (q (q (q (q (w 0x198c593c9c70cfd 0x2cae3ea879a9653 0x2cb631287d38fa6 0x193454cc5cf1531) (w 0x1a8c3e48662965f 0x2cc63e386628d47 0x1db2355c7830d56 0x34c254476d8d52)) (q (w 0x26c04c8a809667 0x2cde2e78572966b 0x10a44a5831b09bd 0x17142ba431b8c7e) (w 0x4c0998ac09673 0x2cee2e386629583 0x21723bac7770ee9 0x190254bc2fb152e))) (q (q (w 0x1b8c0c54b3d855e 0x2cfe03b86c30f2a 0x15fa543ca870ca5 0x129c3b087a30f12) (w 0x13d25a0c3cb0f13 0x2d0e02d805f075e 0x12aa4d5c9ab0c95 0x2a643254b458796)) (q (w 0x1b063608076968f 0x21e42e28a4f15b5 0x192c58987b6949f 0x4400a84989693) (w 0x255e4ab82e28933 0x17d41e587210cfd 0x8142e28ada9697 0x2b6e303887d10f2)))) (q (q (q (w 0x126a5a6c3cb1431 0x290424d49c5938a 0x1e825a7c64b1483 0xd341754b518f46) (w 0x286c55f868296a7 0x19fc4cb87aa96ab 0x15442fa89978c66 0x2d664d8867e96af)) (q (w 0x1d824cfc99f0f05 0xd343404b5b92d6 0x120c1dc83e496bb 0x2d861dc84a296bf) (w 0x2a4a5b1c5eb0b75 0x1a2a549c5510b9e 0x2ec09a4b658c0e 0x2d9e1a6838c8177))) (q (q (w 0x1c4a5b4c5cf0c49 0x50c29a47138e4e 0x1cde3dd87368287 0x1aae2e786ab1435) (w 0x19fa368c7bb0da1 0x2dae3b187770fba 0x2b6a3bec7bb0ef9 0x1a2c4428b3b125a)) (q (w 0x21e4075887d15e2 0x190c32b4af1875e 0x17c2a584f696db 0x3ac04e809900b6) (w 0x2dc615b864096df 0x2bc65788b6d16dd 0x21a42a985c514e5 0x21e4578859710fa)))))))) (q (q (q (q (q (q (q (w 0x2db628189ce95e3 0x1dbc5b2887d1112 0xee424d87510f96 0x2d0c07584e310e2) (w 0x1d462cb886915e2 0x1894351c6a30f39 0x126c497875295e3 0x2dbe2e783b9125f)) (q (w 0x21f44348751110a 0x1eec3a947518b2e 0x22145b7887c8ea7 0xf0a5b9cb4309c6) (w 0x12bc202840707aa 0x1fac02f8b7310d2 0x2dce3a8809d012e 0x13da3a8c7510cb1))) (q (q (w 0x17c5b987510c86 0xadc179475180b6 0x1dfc549887c96e7 0xee424d87550f46) (w 0x13dc2a584af10d2 0x27404c805b00be 0x22143a8887501d6 0x1d46078849c80b7)) (q (w 0x261a3bfc5d30ae9 0x26dc24d4b758372 0xf2c1dc89b787ca 0xebc02d4b778906) (w 0xbce1b982f280b7 0x1b3a51fca3f0935 0x1dc06f86c30f2a 0x2de62e7887c8d9f)))) (q (q (q (w 0x1edc3e587c90cc6 0x221402d88810c96 0xd943494b7b875e 0x18cc58784a696fb) (w 0x15fc252857296ff 0x2e061d1842c894b 0x1af24b0c9610f59 0x2c3c58046bd8f86)) (q (w 0x154c4844b0f956a 0xeb42164b838aa2 0x22a1d6c4d909b6 0xccc33a4b85909a) (w 0x25864b08632970f 0x2a444664b898772 0x2e361b6868c9717 0x1d5c31987770f5d))) (q (q (w 0x2e3e1dc87578936 0x2ad2502c0391409 0x14ca3d3c7d50f4e 0x1f2c54d43e387c6) (w 0x2ad62a88a729537 0x2e461b480e505d9 0x120c2f685c70c49 0x2e5622984a69727)) (q (w 0x2e5e27584ed00d5 0x1a0a5cccb2d1275 0x199a5cdc35b0a2e 0x50e3e687710286) (w 0x2e7603380650bc9 0xc2615283530611 0x15d25cfc1e905d5 0x1f0c3954ba183f6))))) (q (q (q (q (w 0x178403485e28e57 0xc740a6894e8bc3 0x275c3ce45e3864a 0x16024a7c6270cca) (w 0x2cac3c14ba38aa2 0xecc23d83fe8f07 0x2e9619383889657 0xc725d3c2b10639)) (q (w 0x13f458a4ba98486 0x2eae2fe867e962b 0x2c025d6c6070d25 0x12d408849999332) (w 0x19143634baf808a 0x6c40d7831c9763 0x2ece02281088363 0x2ed62ce84b50cbd))) (q (q (w 0x1d7e3dd875f0951 0xb825dbc3330ce5 0xa5dcc27304e2 0x1e8c3b946998d32) (w 0x2cb455e47738f42 0x171c33247a18906 0x1f2c3e489ec965b 0x2eee28684a68f93)) (q (w 0x1ae602c876b0d71 0xd6c5dec5090d05 0x9f413d82e0977f 0x2f0e28f86909783) (w 0x91a5e2c51b0d1d 0x1af403b4bc784ba 0x2f2632386728d7b 0x1e3a5e5c17d063d)))) (q (q (q (w 0x16d426e478f8f96 0x2f3e0228112979b 0x11e23c9c7a30f25 0x18242dc4bd1884e) (w 0x2eda5e9c4270ac2 0x14343414bb78c86 0x1ee43dd87d917ab 0x2b825ebc64d0f73)) (q (w 0x12241ff4bd98666 0x2f76022811097b7 0x91a5efc2b7173d 0x29b25f0c1c50392) (w 0x10ec5c04a6d8052 0x72e01381ca9703 0xefa1e2c0290789 0xa41e143bf8052))) (q (q (w 0x7d601c81f48787 0x3b20fbc03903ed 0xe40f940ed806e 0x3a601b80e883e7) (w 0x66a4bcc03b12f1 0x92c4c1419b8132 0x11e01a80468497 0x342150c09b0541)) (q (w 0x27424840d1804a 0x12601a80488923 0xf721e0c0290781 0xec1ed43dd8076) (w 0xf7e01d83de87b7 0x2992249c09d0925 0x7406440298052 0x10e00d80428193)))))) (q (q (q (q (q (w 0x102243c095090d 0x25424240418036 0xf4601983d0890b 0x7720edc03103b5) (w 0xbc06f41dd8062 0x70600f81c081bf 0x63214cc0930531 0x2440c5418d8122)) (q (w 0x260e15889e28317 0x28da4f1c6471455 0x190c3384a378bda 0x299e01d8a6694cb) (w 0x24d2560c4971581 0xbc4b649358062 0x12962a884a492db 0x2e22573c5cf15cd))) (q (q (w 0x1a740014be38aa6 0xe34f80028d3b 0x16234fc6b700b1 0x1aec02c46b58d6a) (w 0x1ade361807680b3 0x2b203bc6c500ed 0x1b6c0a340ad8d92 0x5be36e816e828f)) (q (w 0x18ca1cfc729073d 0x1eac31946bb8f5a 0x1b163d786328d87 0xe7a319c7b10c65) (w 0x1ddc3b1439f8f46 0x51e3bb81468d93 0x2b236ac7270da9 0x1f543b240ad8e4e)))) (q (q (q (w 0x5be3ea816e8db7 0x1d9a36ec7cb0e35 0x1eec361471b8f96 0x1bae3e186ea8d87) (w 0x1b9a37ec7c30df9 0x1f1437f46e78f8a 0x1c9e3e287408dff 0x1a72374c7b30dd1)) (q (w 0x1e5434f469d8f66 0x1ade3ca86b68d3f 0x1d12357c76b0d5d 0x1dac03b47298ed6) (w 0x1bc639286f080ef 0xa372c7250dc9 0x1c9402c40038e4a 0xde01b801680b3))) (q (q (w 0x5a041c083002d 0xac00b47258fc2 0xd601a80168057 0x5a01cc039002d) (w 0x1fc00b403b8076 0x206040801680ff 0x5a3a0c825002d 0x20ec00b4745904e)) (q (w 0x1d9641980168ec7 0x5a3b3c82b002d 0x20a400b476b9082 0x1e5641b80168eef) (w 0x5a3d1c845002d 0x213400b47ab90aa 0x1ebe41e80168f5b 0x5a3d8c851002d))))) (q (q (q (q (w 0x212400b47b3905e 0x2e005808a802f 0x22a006c00d0115 0xb4021400f801e) (w 0x10601680408087 0x102021c08f0085 0x8c0234041811e 0x1260118048808f)) (q (w 0xaa00cc0190e49 0x8c01a402b8fc6 0x22e3f48740806b 0x1d8a392c7eb0e89) (w 0x1fec3b247419006 0x1d8e3f987668e8b 0x1dda3b2c80b0ed5 0x1ffc3ca47678fde))) (q (q (w 0x1dde40787a28ed7 0x1eb23cac81f0f55 0x201c3d747a3902e 0x1eb640d87b08f57) (w 0x5a3d7c7f70f65 0x1dcc31740179026 0x6fc4c347738a6e 0x16e412e85c08f63)) (q (w 0x1eee21483b08f67 0x72a3e1c5970cb9 0x1f1616882cf04ca 0x231c3d181af05d5) (w 0x16e43d985e88f97 0x1f862a88a9a8fab 0x1f8e01d80390b29 0x1fa6013802505a9)))) (q (q (q (w 0x16ea3f5c0670269 0x200e150826304ae 0x72a024c0970091 0x201e16782d50566) (w 0x1632405c97711fd 0x604076480f8ac6 0x20c03f852c9027 0x14ac0438526902f)) (q (w 0x15a415986408a4f 0x9c01282d08a57 0x2096042852c9037 0x1a0a413c4770c3a) (w 0x1724489482986a6 0x154c2b9482b8b9e 0x15ca419c777105f 0x246241bcb830b92))) (q (q (w 0x5f409a483b905e 0x21062f685aa907b 0x20a44628af51185 0x21262e48918908b) (w 0x1564561483b9076 0x223c414888c909b 0x11cc23783b090a3 0x17043d9824490ab)) (q (w 0x2b0e044846f12ef 0x6da5f2c1ed0b29 0x66a5f3c28b051e 0xbdc4454be982ee) (w 0xbec446488b85f2 0x12b2445c88b1146 0x11f435f44ad81b2 0x90c2f14beb8902))))))) (q (q (q (q (q (q (w 0x11a423984048bc7 0x8d611a85bc97db 0x23ea5f7c2a505c1 0x23ba5f8c90709f6) (w 0x2fc65f885030a1a 0x1eda5f9c6df0315 0x1a743a147e18fc2 0x2fde1dd849a97eb)) (q (w 0x11641e880030e61 0x1a7c3714bf98066 0x112422386708dc7 0x1f5a5fdc9730762) (w 0x2ffe4148bfd9536 0x83a600c2b903e9 0xd1c49f4c03839a 0x2fe21a3c6710cea))) (q (q (w 0x16b25fcc5510aae 0x301636d878d14de 0x3c005800d0e81 0x2704339486d90da) (w 0x24429c4c07927e 0x48c4a44c09812a 0x2ff61528bfc9817 0x1afa606c5531535)) (q (w 0x2312607c35706aa 0x11d41ed4c119602 0x15642fe89969827 0x30561a982e2932f) (w 0x13c260bc5591681 0x281c4e74c1982b2 0x306e518849a940f 0x3076489848311c9)))) (q (q (q (w 0x14ca60fc1d31099 0x11ec299447f88fe 0x21cc41f86be9843 0x30961ab86829847) (w 0x309e32689b11051 0xee4614c7530935 0x30b62fa893a9857 0x24ca617c5ef1275)) (q (w 0x24fc3394c318aba 0x139c2748c069867 0x12043124c07868e 0x2c01c4c358ba2) (w 0x157c3614c37801e 0x189414a8bea8abf 0x12d43e14c398c4e 0x298e2748a628f87))) (q (q (w 0x196261dc3b90af1 0x115c2994c3d8b2e 0xed61da849a987f 0x842620c5531229) (w 0x192a108c08f0126 0x250c2544aa19542 0x2b4e52d8ad29887 0x912622c75d0951)) (q (w 0x140c3c34c47835e 0x24042f788fe8f0f 0x312e52d87789893 0x1a6a626c5030951) (w 0x3c4254469b8aae 0x314623084a6989f 0x30c35883b50d31 0x1af44988b03018e))))) (q (q (q (q (w 0x314e1dc83e6876b 0x28a261fc507187d 0x27a2390c5150e42 0x165c32f49e98a2a) (w 0x1aea62bc4b518ab 0x16a41184c5992d6 0x5b40b085348b53 0x317605084a898b7)) (q (w 0x7400d805101ed 0x261c49686648037 0x1dd429a40518b9e 0x318600687a298bf) (w 0x49a631c00d0ec5 0xa053c165014e 0x104c3a380591042 0x5964e38682824f))) (q (q (w 0x208635e814117e5 0x251a5f9cc4f0a69 0x176c332494783a6 0x10d435f4c4f8652) (w 0x198c2998c3f0652 0x1a0c1aa83570cce 0x30561528c1498cb 0x24c2633c5db0f61)) (q (w 0x1372634c35706aa 0x4742604c6b82fa 0x31be1a9895c98db 0x57c0c584810dc5) (w 0x135a371c5350a66 0xfb41df4c6b98d6 0x20f426e4c718742 0xe6e1cd83d098e7)))) (q (q (q (w 0x2faa63ac6a90e65 0x1f243eb4beb812a 0x154448847c98d06 0xf261e484a698ef) (w 0xefa63acc7507c9 0x160221dc3a30876 0x198a0e7c55d039e 0x2fcc24e4c79963e)) (q (w 0x2fce3a986f90eea 0x12a263dc7d90fba 0x1d4637c87530ea2 0x31f619485d70cc9) (w 0x175c63fc2970c5d 0x320619586668baf 0x1ac42eac5d50cc5 0x321663e8c839902))) (q (q (w 0x2a6a643c0590e99 0x17bc3404c898ab2 0xcc01784aa9917 0x26404e854a991b) (w 0x30cc1a28b96991f 0x3ac2a64345868e 0x3ae6478099013a 0x1a02647c3b9155d)) (q (w 0x18b2648c3550bf6 0x1b0a649c0950126 0x30424f4c958aa6 0x2abc5138af4992f) (w 0xd1c27683449933 0x2bd42fa8908868b 0x1a6c52d4c9b8cfe 0x1b6c25f4c9d9262)))))) (q (q (q (q (q (w 0x173c4584c9f8f8e 0x328e28688f89943 0x19fa652c1990225 0xfac4334ca78a22) (w 0x2d82654c095011e 0x14445144b61936a 0x3400780369957 0x25de31e8976995b)) (q (w 0xb924a6c5591299 0x24c2657c2e304f2 0x1dda658c45f02da 0x189a659c5630aca) (w 0x9e41398a150f06 0x32c2139c5f50b9e 0x173c4fd47838d66 0x10cc28184849963))) (q (q (w 0x1af43a48a7d08be 0x15442e78c930c4a 0xcc340827302da 0x32c433f845f0796) (w 0xcc3c142738bea 0x173c35182728f07 0x7345a942738d56 0x3400587aa8d47)) (q (w 0x27e43ce46ab90e2 0xc8c1448bc696a7 0x5c42a24cb193de 0x18944d4864c996b) (w 0xc7c12d8324996f 0x32ee0a783229973 0xf7a65ec5010959 0xd2c4c54cbf8742)))) (q (q (q (w 0x262e33986710692 0x33061e683cf1265 0x2d6e2558b5b0b05 0x156c17280db0d39) (w 0xd0c3f44cc383a6 0xe3a663c639198b 0x18244bb4cc9850a 0x33360c285349997)) (q (w 0x1fa2667c6391455 0x29743334cd18c72 0x142cb87650aa2 0x1f32669c009000e) (w 0x334c3ff86671856 0xa8c66883270cb2 0x1c0048ccf0f5a 0x5a615c639000a))) (q (q (w 0xedc4a44ccf8b9e 0x167432e4cd18776 0x31e44e74cd3896a 0x335e1b2868e99ab) (w 0x184031866109ed 0x74c3b140619856 0x30ae303868c80c7 0x1eb266cca310a69)) (q (w 0x1c0048061198e 0x312c5494061800a 0x1d92625c0170aa2 0x12cc6524cdb84e6) (w 0x27646258764994b 0x1d9c3ff82f50fe6 0x1fdc4ff84b3095e 0x1841518639055e))))) (q (q (q (q (w 0x1c0048cc70f5a 0x1a3c40f47f3800a 0x2c041a6835309f2 0xa8c38586a905c6) (w 0x1fdc06c82b10ff6 0x1d3c54847f7855e 0x196c25787ff0fee 0x1fce3f980610c72)) (q (w 0x8c3f98ca50fdd 0x5a011c061004a 0x155c34a406199b6 0x275452647ef8aaa) (w 0xc9c1a187ad0fe7 0x8c3d186390fd2 0x8e0048007000a 0x1fa606981850211))) (q (q (w 0xc823fbc17f0211 0x126a3fdc18302fa 0x198c4da8a9b0ada 0x9042dd456d93ae) (w 0xd645e086808fff 0x275653a8664903f 0x29d60f2836705e1 0x912625c3651789)) (q (w 0x141c33f43138626 0x51424e4ca58bf2 0x336e219849a998f 0x2ef25dccbb90c59) (w 0xa141504bbd86ae 0x17b42ac87a899bb 0x3386197831c99bf 0xc7240dc0231035)))) (q (q (q (w 0x27743264ce38666 0x1a3a4eec1d305ee 0xf2c5544ce58a42 0x33961b78ce499cf) (w 0xcb634f871f0659 0x1c7e3278b071601 0x12a2674c56d1499 0x191c6624ceb81ba)) (q (w 0x33b619387f2998b 0x1e8a677c3970821 0x1c002864519da 0x9c40d82cb0012) (w 0x198a011c023004a 0x33143d640258bb2 0x2400380050046 0xd3408a831e800b))) (q (q (w 0x1e27e86830982 0x1a0a004cb070955 0x8e1ad82e302d6 0x25fa013c1f30b29) (w 0x31c581481b8bde 0x1862cb8060998b 0x1a72676c4fb1601 0x13e43454cf1876e)) (q (w 0x33d6145868c99e7 0x15fa67bc2470645 0x26d424d4cf988be 0x2a6a67ec70d19f7) (w 0xa340fa4cff8552 0x5840b186829a03 0x58e23b85b882c3 0x13ec2544d0389ae))))))))) (q (q (q (q (q (q (q (q (w 0x341e2cb84009a0b 0x12a2684c4f91665 0x11ec2004d0b8a1a 0x343e2fe86809a1b) (w 0xbbc688c36901d1 0x4d426c4d1385d6 0x345e140838e9a2b 0x1f3468cc6f91899)) (q (w 0x9cc00b4d1b8cc6 0x347e147868c9a3b 0x12a2690c51b0d15 0x129a691c0d70a1e) (w 0x349e1e58d2589f6 0x1ffa694c17901d1 0xbc23ffc5610c16 0xd7c5ef4d2b86d6))) (q (q (w 0x34b60dd894897bf 0x1ec46964d2f837e 0x117c25447b1930e 0x140c2994d2d8956) (w 0xd1600283449a63 0xdf2699c9930f5d 0x55c1c582cf0562 0x2044c9867502aa)) (q (w 0x191c03f8039006e 0x1c9449f80050696 0x16740314d35800a 0x1dac3c284010b02) (w 0x1d942a88b891536 0xac44bb85eb0c0e 0x124453482cf0546 0x2e5c4a981570786)))) (q (q (q (w 0x264c3d78d350cea 0xec04080350106 0x191c2e18039006e 0x24fc1a585dd0bbe) (w 0x1d92031c0050e4a 0x2a6c3ca85510c0e 0x192c2f587b7162a 0x1eac3a08a6912ee)) (q (w 0x2040418b9712a6 0x1415187250bbe 0x17d43f1876492ef 0x25dc33a4a698bd6) (w 0x24fc1a586470562 0x1403187a30e4a 0x191c0ab82ce80c7 0x1c9449f89778696))) (q (q (w 0x1652031c00500c6 0x19d269ac5610c0e 0x24fc1a5864700c6 0x2a6a031c0050e4a) (w 0x53c09b4d37860a 0x34ee0aa819a9a73 0x19d269ec50d16b1 0xd0c1c44d3f82aa)) (q (w 0x191c1a18d3e9a83 0x2a7a69fc3430722 0xbdc5814d43854a 0x34408289ff0f46) (w 0x87416a87630182 0x19cc22585e504ce 0x30cc01c80350f5e 0xe4432387251a7e))))) (q (q (q (q (w 0xdc4c980050686 0xd0c33a80050072 0x112c2f247258c8e 0x19cc03182630ec7) (w 0x1c94323834313c6 0x1c960ab80d080c7 0x1ed469fc9af1485 0x145344d458c96)) (q (w 0x351e12c824494d3 0xc4a6a4c14d0269 0x2a74325431384b6 0x3536286867e9a97) (w 0x353e0ac814f0641 0x296a4fec9fd094d 0x144a84d518aa2 0x24fe002893e92a3))) (q (q (w 0x254a035c00500d5 0x144e04953800a 0x179e00285e69383 0x2e5a50bc005142d) (w 0x143f14b97800a 0xee002803a8fc7 0x20a01cc0050071 0x1401b4083800a)) (q (w 0x1fe002807e806f 0x20240bc005102d 0x142f14081800a 0xd1e00283468bc7) (w 0x298261bc005186d 0x146034a61800a 0x30ce0028c32980f 0x262a656c0051959)))) (q (q (q (w 0xe542534005800a 0x73410e885c9317 0xb440598a169aa7 0x344e31f8d129aab) (w 0x34007800b0ecd 0x17ac5234d5790b2 0xb861a9893b05c2 0x291e326896f155d)) (q (w 0x3566010801f0af1 0xb2e16a86390595 0x34005800f0f5d 0x184c5c642d590c2) (w 0x35761b7868e9ab7 0x1a6c09282ab1535 0x1b0449886d90d3a 0x28c09e827d0d6e))) (q (q (w 0x1304341845d02ce 0x4da6afc71b097e 0x5640354d618292 0x16644d94d638896) (w 0xaf415f87ae9367 0x129c23083d09acb 0x1e626b3c5030cfe 0xcdc0354d698d42)) (q (w 0x90c2df4335866a 0x35b600980d09ad7 0x34061778d0105d9 0x2e9a6b7c5c50b55) (w 0x84c1c34d718672 0xc7c0d781490396 0xd7c16582eb063a 0x52c49e4d7380ca)))))) (q (q (q (q (q (w 0x76a6b9c35f1ae6 0x101a377c0770dde 0x3b265fc405197e 0x44e0898111015e) (w 0x35d6341834d1395 0xd346bbc0d31395 0x279a6bdc6831af3 0x6c40f94d7d935e)) (q (w 0x2a6c386895c9aff 0x360e4fc875c9b03 0x12926c2c6350cb5 0x2d4c2b94d878796) (w 0x362624183b90c4a 0x2e4c3ce89d71675 0x363609984dc9b17 0x2aca6c7c3a50785))) (q (q (w 0x275c2ba866b0372 0x18f431a854f13f2 0x21e41028b388cd7 0x1f3c55c8ab09567) (w 0xb3c1938ab312be 0x158443c85e51576 0x18d42a7805d00be 0x2ac66c2805b0c7a)) (q (w 0x2aee5808b3510c1 0x16dc26b4b398eba 0x13ec345886d0c32 0x1f43358b3909f2) (w 0x16c31d807b00f2 0x12bc43884b510b2 0x153c53f45b79b0a 0x9cc44485b710d2)))) (q (q (q (w 0xebc44285cf10ea 0x2d022dbc87d1562 0x171c497466b89f2 0x2ac62e78a7c925f) (w 0x121a6c2cb471101 0x170c3314c87990e 0x364e31e82ec9b23 0xb440dc89eb10f9)) (q (w 0x27e431e863512d2 0x21d432587b7136a 0x36562db88810ac2 0x1df46cbc5c90ae9) (w 0x199c6ca87cd10f2 0xb3c16883270372 0x365631e86350a9e 0x3042db8ae91101))) (q (q (w 0x4cc19145b79b2a 0x192c4b785769b2b 0x366e1d788849b33 0xd0c33c45b78b6e) (w 0xeae1d583de9b3b 0x285a6cfc1870a69 0x2b8a6d0c2d1015e 0x138c5a14da38b8a)) (q (w 0x369632386709687 0x135a5a1cb4313c5 0x118c3124da78852 0x125c4b34da988aa) (w 0x1aa44d789e892cf 0x118e2318c5093d3 0x314606b85170951 0xd662fd83590d01))))) (q (q (q (q (w 0x19026d5c4850c5d 0xd343e44dad892a 0x13e41c8838f064e 0x26c04c805b0a92) (w 0x1f265a18885013a 0x264341834d071d 0x15226d7c9af0136 0x2646d784f916f6)) (q (w 0x220432587b5013a 0x287a3e4c87d0f92 0x2aec42c4b7b81a6 0x1ed435487c91112) (w 0x34c06c8b089577 0x2adc153856c9613 0x199c331843704aa 0x2c242558395093a))) (q (q (w 0x216424d87b50d52 0x13e452c8861136a 0x22243db89d71576 0xe565a188850f92) (w 0x21a427c8b131671 0x26402d84af0a92 0x22240758859013a 0x2a1c440405b8f92)) (q (w 0x222442c839500b6 0x3004178405b8f92 0x12c457d439585da 0x12a23e4c05b01d6) (w 0x1f22543c68302d2 0x220432587b7136a 0x16e02d80eb0966 0x2a3a075c0110269)))) (q (q (q (w 0x1d7c3ec47c98a1a 0x2ade2e986b08ebf 0x2d3a55dc2af05d5 0x31e429a4afb8776) (w 0x9f43a888209613 0x127429a8c3f18b6 0x1dd42818a0f157a 0x1f1c3e88753135e)) (q (w 0x22145bc86630f9a 0x21c4411808d075e 0x2afc342482180b6 0x2d0e0dc8ae29673) (w 0x180434082791745 0x316e2a98da29803 0x165427c83c70959 0x316c43c86070d26))) (q (q (w 0x21f432987b50d52 0x12b62db88211112 0x154c63cca9b0eb9 0x181c1e388790956) (w 0x22242cb858f0b22 0x7726d1c5b71042 0x1b041da86ed037e 0x1f9c2548d2d0a0a)) (q (w 0x16c4388823011a 0x1ed44da86a9033a 0x220425686530f6e 0x32bc171834d1b46) (w 0x27621dac1cd0af6 0x217444084ad8c8a 0x101a3f3c2f505f2 0x27e455985730766))))))) (q (q (q (q (q (q (w 0x21e425585c50eba 0x163c2c88607078e 0x21f404e80970b2e 0x2ace2db88211112) (w 0x2aac2ca8607149d 0x1edc3da89f90d52 0x18c455988810ca6 0x16dc0e6887d076a)) (q (w 0xed641088890fce 0x22042cb8aab0b21 0x1c4c36487c10c9e 0x1f9c06c83b50e22) (w 0x22221dac5b7039a 0xed44308821166a 0x1c4e1b582ea876b 0xabc0e688211112))) (q (q (w 0x154c3be8aa28f83 0x120c2e286250f3e 0x181c43e88791547 0x21a402d88710bd6) (w 0x2aae4108889076a 0x193c01f8b1d1101 0x1f9c39b89f507d2 0xf1c2c787c110c2)) (q (w 0x7342db8aab0b2a 0x21c41da88690906 0x2e843174ab380b6 0x27e443c85530b8a) (w 0x120c01f83e90e6a 0x2c7602d887110fa 0x120c31781fb1875 0x217402d887110d2)))) (q (q (q (w 0x7342db858f0b32 0x2de457f88849743 0x2e8441088890b86 0xfa439a89f9163a) (w 0x163c2cc885d007e 0x16dc5558595078e 0xed44348483039a 0x2acc3cf805b10e2)) (q (w 0x35a43024aff90fa 0x2aac67985388c0b 0x120c55987711112 0x21c41da886910fa) (w 0x181258ec82100b6 0x15d2046c823011a 0x232302c557033a 0x9ec58e8187197a))) (q (q (w 0x1ed4354857b196e 0x1f9c57f88810c9e 0x16541e387c110c2 0x120c0e685b71556) (w 0x21a402d887110fa 0x23641085a7076a 0x208e2dc83a707b5 0x165403e808d0b86)) (q (w 0xed40e685b71556 0x1bac3828298811b 0x1814127827b03ba 0x171462d8cb70c5e) (w 0x1edc4fc808d10f2 0x22042d2864f03f2 0x120c559879f15fe 0xed4434857b10fa))))) (q (q (q (q (w 0x21843f3805b10e2 0x16dc555858f0f82 0xdac615408d839a 0x2a24411887884f7) (w 0x2d4431285eb0b1a 0x194c3db87bd13ae 0xf842db807d152e 0x17a402d88710906)) (q (w 0x22142e7805d00be 0x1f9c592407d90fa 0x3a21dac87d0b9e 0xdac6958b9f016e) (w 0x218203cc07903d2 0x20844448079076a 0x1f42d2888501de 0x1e61d7864907c2))) (q (q (w 0x16541028c470b75 0x8341f483c713fe 0x2342db807b007e 0x16c438887d0906) (w 0x220459a88610fce 0x17a4410888900f2 0x2b6c1d7805d00be 0x1f343be86f70e6e)) (q (w 0x27fc1c883270cca 0x2641b283af110a 0x217441088890136 0x17603c8881095a) (w 0x1e604d8099071d 0x17403dcb791b35 0xee4558405d80f2 0x12ec1e1840680f3)))) (q (q (q (w 0x25c02f858d07aa 0x17e02d85b7013a 0x21a403ec6451879 0xabc3e2408d80ba) (w 0x1edc4fc8a4e813b 0x17c303887d0c9e 0x208444480ef152e 0x234440805d10d2)) (q (w 0xbec597887c80bf 0x21a402f859b10ba 0x366c046888100ba 0xb9c0fe8d5280bb) (w 0x3643e6870f05c6 0xd3415283270cca 0xe3c430839110ca 0x26404b8b351762))) (q (q (w 0x208444481b90136 0xebc44285cf13d6 0x22146c2805d10ea 0x1a3202ec87d075e) (w 0x29ec02e405f86ca 0x1761d7888516f2 0x16ea046c1e105d5 0x30416540978486)) (q (w 0x26e0dc80998946 0x191c05bc3390cf1 0x8360d581ca840b 0xfaa1d7c0d31a09) (w 0x2b142418c3b0406 0x1d5443e885d12be 0x126c2cc87350f3a 0x2ad41dc887519f6)))))) (q (q (q (q (q (w 0x28e44ff84b510d2 0x17442c805b10e2 0x29fa02dc07b0eb6 0x141c514405d8aa2) (w 0x1f345f987d080f7 0x36840088d00876b 0x14ca283c2af142e 0x30416745b789fa)) (q (w 0x2fba39bc3270dd7 0x1404253475b86a6 0x1d6636a87588f83 0x30da3f3cc4d1249) (w 0x16c5024821801a 0x3c00687e29047 0x34a242cc05b0016 0x2dbc45d485d816a))) (q (q (w 0x2c007876490c3 0x32ca432c05b001a 0x6ac6a348698ac2 0x6ce0d9831290e3) (w 0x35aa189c287188d 0x15945f248758ad2 0x21f62ac8ad090f3 0x2fe2440c4771585)) (q (w 0x154c6b7439d873a 0x22264048c22910b 0xb3a502c091167d 0x17b460b4a4f8c8a) (w 0x2a5e0198cc094ff 0x1b8a555c01f1a5d 0x19c27946e39812 0x22430b44ef89de)))) (q (q (q (w 0x169c41b44f38c2a 0xb8615282e08c2b 0xa3c30bc05b1041 0x20de02282229043) (w 0x25e2559c0450449 0x16e44154ac382fe 0x11041e14ac58b86 0xf7c568c403080a)) (q (w 0x3c00587ac95b7 0x152a57fc05b001a 0xa4430c4b1d8332 0x120c63a8a8e966b) (w 0x2bfa59fc3cb0772 0xa443068b7986de 0x1a325d0c68f0d16 0x18343454be58c1e))) (q (q (w 0x2e363078b8c97f3 0x2c6a5f2c37917c9 0x111c27b4b1b98b2 0x29b426f84d7029e) (w 0x119421c8490982f 0x308e22184f688cb 0x119426f84d7029e 0x311e2a88ab0986f)) (q (w 0x316602d800b1959 0x16c3478ac30d15 0x32b605a813498eb 0x13da659c5cf11ad) (w 0x53c09a4cbd80ca 0x18dc660c4df09ae 0x297652e866299e7 0x34be2a88d298b9e))))) (q (q (q (q (w 0x29726a3c43d0859 0xee46c34d53854a 0x9f422e87969ad3 0x1b6c341867f097e) (w 0x17f4252445d935e 0xcac2988146894b 0x104409180c518da 0x1bfc39386990496)) (q (w 0x11f41378beb1262 0x189c1db819f049a 0x2ac42e585750c4a 0x1df43e885c90aa6) (w 0x1f1c36d8b510f9a 0x1f3c3c9897f12f6 0x1f5c34341479512 0x1bfe1a985319536))) (q (q (w 0x29f20f1c1e30441 0x89c2d647978aa6 0x49e09e812692f7 0x2fae1dc8c1b139d) (w 0xbb26b5c1e505d5 0x35be31c81810306 0x36161a982a505cd 0x255e1a982a512ad)) (q (w 0x5141e785db190d 0x198c3338d310776 0x1dd424d849d094e 0x1f743a986f913ae) (w 0x140c4aa87d90fae 0x2fe0bf80be990f 0x2a72614cc290f99 0x11425d4a9d854a)))) (q (q (q (w 0x74c0eb81c09b0f 0x366e1528a9a83af 0x1f843254da3949a 0x36be1528aa08fc3) (w 0xc8a6d8c17b09b1 0x36d631c8db3825a 0x32b26d8c1831b61 0x184c3494cad82f2)) (q (w 0x36e600980e89b6f 0x1a64062811b0159 0x4ac26c40ad8d66 0x16c210806b09ca) (w 0x11b41d3842a8237 0x25ac3ed87868257 0xd1e02d83468857 0x16f42b482890489))) (q (q (w 0x3c3a247878b72 0x36ee02d800d0016 0x16fc2dc828b0489 0x17d459c8a149b7b) (w 0x1a1455f8ba29673 0x203c14781f28d0b 0x2f2a55fc63d0b22 0xa2c3494bcb8306)) (q (w 0x163a6dfc375063a 0x16c17785911586 0x16c0078c629587 0x254c21084da98c7) (w 0xcf419d831100d6 0x107426b4dc180b6 0x16c24a806b12a6 0x16c49f85ba9b87)))))))) (q (q (q (q (q (q (q (w 0xff425a80469b8b 0x371e02d85970802 0xb2a6e4c0cf100d 0xcd26e5c26904ce) (w 0x14945c2433580b6 0x31825c2c05b0a46 0xb4a630c05b001e 0x27043398dcd84ce)) (q (w 0x154c6cb4dcf80b6 0x3401d85929b2f 0x16c30b800b001e 0x23e45ea89249ba3) (w 0x37561eb85929ba7 0xc8c18e817b1a71 0x375e12a832c9a73 0x24fa4a8c05b12a1))) (q (q (w 0x16c035493f80b6 0x25e602d897880d7 0x254a023c05b008d 0x16c4e0495380b6) (w 0x299e02d8a669383 0x2e5a2f3c05b0bcd 0x16c0074b9780b6 0x2e02d800a801f)) (q (w 0x178a006c05b0019 0x16c53045e380b6 0x301e02d8c0694c3 0x12619c05b1865) (w 0x16c1a2400580b6 0x16e02d8d62868b 0x2d026b1c3cb16fd 0x102c35f4b418a1a)))) (q (q (q (w 0xcf419d806a9bb3 0xc8c0bd8136867b 0x3776309868c9bb7 0x326efc36d0019) (w 0x11c1ff423f847e 0x320e35e8c829bc3 0x31f434189f10a26 0x26bc64887b713ae)) (q (w 0x31f46414de38f6a 0x329a1abc3571907 0x32446f183570bf2 0x1edc3da89d7135e) (w 0x1b0c18085ac86af 0xc063ec87d70f1e 0x304e2c78c130b21 0x1a962fe86a51099))) (q (q (w 0x1d8a653c5971345 0x25223b1c9e304ce 0xaac156832b0652 0x1902185c30d0616) (w 0x306c57b4de38c86 0x78401c4c1b8772 0x12d42d14de59a26 0xc4a6f3ca3913fe)) (q (w 0x18ec6f4c5c10f66 0x4b4210806a9bd7 0x1aa6f6c4d909ae 0xbba6f7c341067e) (w 0x33c1674df183d2 0x26004864a9be7 0x9126fac36f0d19 0x6d62de85b9036a))))) (q (q (q (q (w 0xe2c14f815500d5 0x9fc1504df78712 0x112c131806b1a9e 0x147408d4d4f8712) (w 0x295e3238a568237 0x37e6308861318b1 0x72a12fc25f0541 0x285c0688dfb80ca)) (q (w 0x15942b180369bfb 0x38061578d6a9bff 0x105c23c84410761 0x185c3088bc29c07) (w 0xabc5cf4bc383e2 0x381e4bd831c9c0b 0x1ad2704c4291b79 0x182462c46e98dd2))) (q (q (w 0x31641774e0b8c16 0xda441182af06ce 0x2c00787949c1b 0x38465618b9e9c1f) (w 0xc7a709c9c10ced 0x20842c84e1586be 0xdec07282f09c2f 0x386e14e821c9c33)) (q (w 0x249e2cd83d5124d 0x1eba70ec2b900fd 0x10023d7c5650ac6 0xa340f94e1f94da) (w 0x47608e8c0a9c43 0xb2a605c1411409 0x18f41684e238392 0xab452d4e258c6a)))) (q (q (q (w 0x78e0e281e29c4f 0x37ce0358def1be5 0xef420084390761 0x2c6e2ac8b1a9c53) (w 0x3e2707c00d1c1d 0x5ae0c3853502d6 0x25826d3c4951b4d 0x3b2715c5c50aa6)) (q (w 0x36ca716c179016a 0x112c2dc4db3866a 0x38c612a86be9c5f 0x17d42f788690ec9) (w 0xfb423c4a6994d2 0x38ce1e183c10882 0x136c31b83110cf1 0x10641e14e3589ae))) (q (q (w 0x24bc48a4e359c6a 0xb2a71ccb4f1c6f 0x1a0c41d4e3b81a2 0x1d3c3aa89af12be) (w 0x38ec64b810e9c7b 0x326448b4c979c7a 0x325c71dc91d124a 0x6dc0f788130cee)) (q (w 0x13e415e8011069a 0x154c6cc4e3f8aca 0x1bae375849e9c83 0x159471f81a90b29) (w 0x240464386829c7f 0x247c43d890b1022 0x7844098c969c87 0xd341668635036e)))))) (q (q (q (q (q (w 0x71415e84f90022 0x19dc27c8e3b0b42 0x11dc18c83111c7e 0x325e43a84d709ba) (w 0x1bae3c089bd0dd5 0x1bae375882b0af1 0x248471fcc5b122d 0x6e43758e45923a)) (q (w 0xc442798589036e 0x38d426d8e330632 0x18dc31d8875057a 0xfdc1fc83ed192e) (w 0x541e083c300ce 0x1bae1d9836514da 0x16540d7832f0645 0x38e47214e33857a))) (q (q (w 0x2dc71d834d1c66 0x13e4269851908ee 0x325c31d86370dd6 0x21d41fb83f907da) (w 0xf0c53683c100ce 0x1bae1b280150766 0x192c48a8c8b1245 0x1de44af89af0f7a)) (q (w 0x1e862f787a0992f 0x240a719ca270ae5 0x13cc23c4e358a06 0x2d3c48d4e4390ea) (w 0x26c45654e479c72 0x248448b89050c96 0x391e723891d124a 0x126a71bce371235)))) (q (q (q (w 0x38f627c834d1c7a 0x17142b98a271595 0x24744928917120a 0x2e0c71e8bb71c93) (w 0xfb42cb8e430a32 0x29b41e0844110ea 0xd9400a83b30786 0xf2c47346eb8dd6)) (q (w 0x1a944894e3d9216 0x28da721c91f1216 0x245c482890f0856 0x1594320442b924a) (w 0x247c28189009c97 0x393e28188fc9c9b 0x140c4824e5184e6 0x38f42524e53924a))) (q (q (w 0x20ac48f890b1226 0x20ec5a98b92894b 0x241c47689191222 0x2d4c7198c9a96a7) (w 0x2e4e5c1882b094a 0x10ae475842b1239 0x248a64dc64b1219 0x26543414e33969e)) (q (w 0x192c4b7883a9cab 0x18524b7c923124a 0x24344908d0f144e 0x148c26d4a27922a) (w 0x1e1c3388e469caf 0x137428c84770c6e 0x395c03483b309b6 0x541e18067026a))))) (q (q (q (q (w 0x1bac0438a6d0022 0x137431b865a9c8f 0x19c1fb81351c8e 0x441e18a6d0782) (w 0x1bae3758087002a 0x1602723cdef0599 0x2abc48b4e598ab2 0x397641585729cb7)) (q (w 0x397472dce5b1239 0x366272fc9f91cbb 0x52c09a4e618372 0x399613988d69cc7) (w 0xa2426e863f036d 0x440068823026a 0x60c0bd84da9ccf 0xf02733ce671cd3))) (q (q (w 0x289c4914e6b802a 0x2e0c0dc8a279b32 0xd345c18a269b33 0x1a0a513c6710372) (w 0x27fc5134a25944a 0x377c26e863710f2 0x3409a82910b72 0x39a40338e670022)) (q (w 0x541d983c314da 0x1bac73583ed07ee 0xa4414485ba944f 0x39342fa8e4e9bbf) (w 0x135a733c6830d02 0xf0c536806718e6 0x540088a270c76 0x1de44c6894c944f)))) (q (q (q (w 0x247c465883b03a6 0x22dc49289111232 0x39ae1b0800c98e7 0x248a736c4db0262) (w 0x1372720c9191c82 0x171448e4e6f8622 0x3972738c82b122e 0x397634187d90efa)) (q (w 0x13e4739cb8318e6 0x39b40c18e6a9ceb 0x1bae51386eb14da 0x3902513cc991239) (w 0xd9c6394a25944a 0xfb41d083c09c83 0xfd422083c49cdb 0xf1400987ea9cef))) (q (q (w 0x20ec4924e798782 0x36666cc821c9cf7 0x17273ec2731235 0x23b449289111092) (w 0x39fe41586649093 0x2ab648b8aad1239 0x39765c18e5d1091 0x3a0624a84970101)) (q (w 0x337a71bce371241 0x2c43e24e83854a 0x18d431e85630102 0x398e0588e629d0b) (w 0xa447368e850b29 0x21473c859b051a 0x3a146cc85a09d0b 0xa0c146834d0766))))))) (q (q (q (q (q (q (w 0x36660428e7907f2 0x165c739c59d1ce5 0xdb41b38d991d0b 0x135c27c834d0766) (w 0x1bac74084dd1cf2 0x247a6ccc08514da 0x248c52a8919155e 0x19dc1c0854c94ab)) (q (w 0xfdc6cc836d0a5a 0x3a0426e84d71cf2 0x29b43758089010a 0x2a244904d999cee) (w 0x27d44eb864b122a 0x25bc34187d90fae 0x154c03c496f89f2 0x23b4492891f1d0f))) (q (q (w 0x154c7244e899232 0x1fac1e14e49922e 0x18523f5c00f0016 0x1a243bb85951372) (w 0x2c4118aff0c76 0x395c26e84db001e 0x125424b80829d17 0x3a3e29184d71d1b)) (q (w 0x3a3c1d987eb1d15 0xe41774e8b94da 0x125424b8e91806e 0x3a4e53684dd0c7e) (w 0x25bc2ce86450139 0x398c3f58e8d09ae 0x3a2c1be8e931cf2 0x39a4736834d0766)))) (q (q (q (w 0x18dc338409d94da 0x3a3c3f584dd1cf3 0x295a745ca6d1cd2 0x3a4c7318e95855e) (w 0x366404e8e8b06fa 0x2765368e690dd6 0x74c4a64d9986c2 0x5c63188651d17)) (q (w 0x192c63085970b3a 0x1de44af898d0f7a 0xf043bb85c91066 0xb54007800b15fe) (w 0x39a41d983731d1e 0x325c557437394da 0x135c24a8777002e 0xd341d9896f12ce))) (q (q (w 0x1e52419c37314da 0x12541e087ad00c2 0x186536896709ae 0xf0264bc00b002d) (w 0x3a1627c83b31d0a 0x3972013c599004d 0xe9423b80271ce6 0x13e41af8e85001e)) (q (w 0xecc1b9883300c2 0x39a473686eb069a 0x1866cc809d14da 0x19c433b86371cdd) (w 0x186536809d00c2 0xb4204ec1b91449 0x2d4c48f4373855e 0x2242964833924a))))) (q (q (q (q (w 0x2e041d18082944b 0x3666580888e96a7 0x22aa00dc01b0fd9 0x23f447f88bf1d16) (w 0x186c42c47ed9202 0x24446c589069cbb 0x246449288ed123e 0x243c60f88b49b17)) (q (w 0x363260fc9171192 0x2d4c26b4d8d892e 0x292c3ca4b5392ce 0x8d43c34e6f8f46) (w 0x1a46de42358522 0x3c26e83c30c76 0x1e1a3f5ca6d0fd6 0x220423b8d8f00d2))) (q (q (w 0x8d43f58e8d09ae 0x24323f5ca6d1cd2 0x39ce49189211cfa 0x1fae03086eb0fd5) (w 0x136c31d83190b7d 0x24a40404e7d89ae 0xc6426e4e858522 0x3a3e2dc85bd0c76)) (q (w 0x39bc749c5970c39 0x3c27c83c10106 0x3a14747868908ee 0x29b47348d8d1cfa) (w 0x1fac03086eb069a 0x53c0bd813480c3 0x148c1b6800e8dd7 0x1bac24a84df0306)))) (q (q (q (w 0x2d3c49047eb8026 0x29f65c18a7c9cdf 0x125426f4e7d9ce2 0x29b401480130dd6) (w 0x59452a4e8580c2 0x13e41a68e710cc6 0x25820b2c4f91c76 0x26b44874a55854a)) (q (w 0x2e0c73e891d155a 0x5942ce85971c82 0x39220b2c4f9069a 0x25bc28c85971cfa) (w 0x3a140c18165001e 0x29b41a683b30fd6 0x18422383c50052 0x9ac0dc8a3e82cb))) (q (q (w 0xa0c2ca8b831382 0x148c00788230512 0x1fae0c189530d12 0xd344e0809d04d5) (w 0x16545c182830512 0x254c27c8291051a 0xdf43238b3c813b 0x1fac0c18495013a)) (q (w 0x1fae321865a813b 0x1bac0b284df013a 0xf14009849507ee 0x29b473680291b1e) (w 0x27603084470766 0x5964908ab11235 0x21c0bd8b8109bd 0x1bae37584de92df)))))) (q (q (q (q (q (w 0x26b62a785951705 0x2b9251fc08906f9 0x37bc1654ae58b92 0x38ee6f782ce967b) (w 0x592720c5031651 0x39b648681658aa2 0x363c00a8881001d 0x8d40c184470052)) (q (w 0x2740308e85098e 0x8d623b800e813b 0x2472723c2af1c8d 0x245c475890f146e) (w 0x3a1606c888e9cfb 0xb4a51fc087147d 0x1aa747c15702b2 0x10a43754e9789ca))) (q (q (w 0xbdc4a346eb8026 0x1bae24a86ea928f 0xb2c74cc2b501a1 0x11dc30e4e9b859a) (w 0x187274ec4c70b72 0x8ec2dd85bf084e 0xa40304e9f9bbe 0x148c3068bd09d43)) (q (w 0x25be0c1896e97a3 0x2492751c50311fd 0x16fa59bc91f166e 0x2abc48d4ea58476) (w 0x26e64dc8b4f122a 0x60c11a4ea78766 0x377c494831909be 0xe941d184950b7e)))) (q (q (q (w 0x2747508ea7046b 0xdc415b8cf69d53 0xa24141826a99ef 0x137c67b8e749d57) (w 0x254c035812d02b2 0x1e1460f4cf7869a 0x39c45c18a7d1cbe 0x146423c4a7d98e6)) (q (w 0x2edc53e4c1f801e 0x397e24a836516e2 0x13dc60f837114f9 0x33dc0328e5f0c86) (w 0x16742cb836509e6 0x111c1d983c51cee 0xe8c00a8ea900c2 0x12544b783a50742))) (q (q (w 0x18604e8ea1046a 0x27648585fd1225 0x2742fa85ef1211 0x8d63258914813b) (w 0x135a1b8c00b0269 0xefe21d83bf088e 0x249473d892d1511 0xd4c464443b9232)) (q (w 0x208417845fd91b6 0x25be53684d6925b 0x190253ec17d1cc5 0x7ac62c4c1f8c8e) (w 0x7ae17682eb006e 0x137267bc63f05d5 0x16fa72fc4d714fa 0x91273ac5690472))))) (q (q (q (q (w 0x231273dc5bd144a 0x38e44894ea184e6 0x1edc4fc8e5b105e 0x39c41d98e370c96) (w 0x3aa6014896e9c73 0x136c2a281710269 0x31ac11f8dbc9d5b 0xf0c53680690b7e)) (q (w 0x3abe2b08bd30052 0xb4270ec2bb1c39 0x36f42a78e6d1cc2 0x397c41e80bb0022) (w 0x29b4033806909ba 0x14941d980290786 0x39867538eaf182e 0x13742dc860f06e1))) (q (q (w 0xa41e18a6d00ce 0x2f442928e610c6a 0x3abc2cf83f507da 0x39ea1b8cc171d4e) (w 0x31ac41e8011104e 0x29b4033806909ba 0x383a5e8c0290786 0x2bfc432800d1a3a)) (q (w 0x2cde63b8b369a3b 0x2cda63bc00b1a39 0x1ed44fc89af0cfe 0x6545e74d1d8f6e) (w 0x234c41488c09cc3 0x231441488d69cdb 0x2cdc73dce6d0bea 0x1ed468e89f9135e)))) (q (q (q (w 0x2f4259bc64b0f6e 0x3a9c7578c1706e2 0xa428d896e86e3 0x2f467578ea692df) (w 0x34762dc828b0b7d 0x2cda757cc7714da 0x18f427c83b31ad6 0x16847398c771d5e)) (q (w 0x184754851917a2 0x25be753837112de 0x13641fb83f51969 0xa44b7851d077e) (w 0x11dc26d437186e2 0x17f21dfc135047e 0x19fc3408e4d168e 0xfd632587b5135e))) (q (q (w 0x38d446383531ca9 0x33dc71983f511b2 0x3421fac5eb0c0e 0x5c40bc82d10222) (w 0xfd430e852509b6 0x21c424b863f0c6e 0x147475643f5810e 0x36f40d783bf07ea)) (q (w 0xfe42dc85bf1a3a 0x29b4033806907ee 0xa41e183c11cee 0x3a9c1b8863b092e) (w 0x307a1b8c0610766 0x137405d8d9d0c6a 0xa41e18a6d00ce 0x2bc01b43bf86e2)))))))))) (q (q (q (q (q (q (w 0xfe66cc88b887eb 0x31ac5c084210785 0xefe01483bf010e 0x21e642c88790fc5) (w 0x7024b7c2a5118d 0x39e41df46e98dd2 0x21ba1b8c3710052 0x2f9c74043bf9812)) (q (w 0x2a3c4604b378c7e 0xf2c4db4b819176 0x38f455449b78906 0x225a5e8c89b118a) (w 0x140c4684be79602 0x58e2138162983f 0x32d601b803905e1 0x2ea67bc4271a05))) (q (q (w 0x2bd446b4d038292 0x366673d867e9ad7 0x248a6cec17909b5 0x6046ce4e559c6a) (w 0x39e605a80369b3b 0x21164228d6b11a9 0xbc26b5c5c70c4d 0x3162178c61718b2)) (q (w 0x31ac05d4e7b81ca 0x235a05dc63f09ba 0x233446888d3136e 0xf041fb89fe936f) (w 0x6b43e2437186e2 0x6b615783730c82 0x27fa754c5970781 0x7c41754ead8966)))) (q (q (q (w 0x20c03f8c769d5f 0x39445c94eb18102 0x10ae419842b094a 0x294a412c0891049) (w 0x300435f48338182 0x185656686149727 0x1e8c00b8b470f59 0x21d45a78e36959b)) (q (w 0x363410283b3159a 0x1eb243ac37114da 0x39463b28017188e 0xac418e81ab0599) (w 0x165c728832f0c8a 0x8141d983c110ea 0xdc40308a6d1b1a 0x90c19248758052))) (q (q (w 0x20c03f8e5c9b1b 0x2745934e518102 0x3ace15e8e50964f 0x3ad623984770b29) (w 0x3ade57a85ef13bd 0x19fa75cc1310649 0x18544924ebb813a 0xaf46c646159232)) (q (w 0x2ea615e8ba89b1b 0x1df44eb8e7f1559 0x27433f87d90fae 0x3a30acb830c2a) (w 0x12546358cf71a3a 0x33de0f98eb4955b 0xe8c1d28aad1c71 0xccc33b8e3990ea))))) (q (q (q (q (w 0x35241c54e399c72 0x4c41e814918d6 0x5261d1849509ba 0x20f603088751c72) (w 0x135a71cc553122d 0x21d41d18495107a 0xc7412c81ca907b 0x54158832f0d8e)) (q (w 0xc7413f83889d6b 0x3ad63228eb49d7b 0x166414e8ba50c29 0x2f1427c83b31d6a) (w 0xe945568061107a 0xe8c6358519001e 0x3af230ac875092a 0x15ca5d2c2b1065e))) (q (q (w 0x1f643be8e711706 0x31cc1d98eb59d76 0xe8400a83b3004e 0x19145b843a1874a) (w 0x10aa639c3a50742 0x11dc639859d0b32 0x13e424a83b3001e 0x23ac3d089048857)) (q (w 0x289421547a1922e 0x31ac1d28aad107a 0x185443a83a3092a 0x18565d2800e8857) (w 0x31ac030842b0a46 0x10ae43a83a3092a 0x289628c851d001d 0xb341938c290cc9)))) (q (q (q (w 0x1a415786450396 0xecc7248e71078a 0x165c0fa8aba955b 0xe8600a83a1155a) (w 0x1e8673887a11239 0x10ac43a80610291 0xe3466e868c8293 0x52426b442b8b3a)) (q (w 0x12541d1883d14ca 0x265433f414990ea 0x20f629284f91c66 0x96c556c2570719) (w 0x17ac41e800e84b7 0xecc49481631a3a 0x21d41d28149098e 0x20f619a832082c7))) (q (q (w 0x25c211aca410469 0x58c753433b8676 0x16323800482c7 0x148c2928ddd001d) (w 0x165c75a843a90eb 0xe9451283c51a3a 0x13e422383b30052 0x10ee0b18149098e)) (q (w 0x165c4138e9d0741 0xf0c6c783c50b3a 0x111c030843b104a 0xe860b1814909f2) (w 0xe8421dc64314c1 0x10ac1e243a182c6 0x13dc032815502b2 0x58c5e28149088e)))))) (q (q (w 0x58c21d83a100c2 0xe862cb83c482c7 0x32e2215ca790eed 0xb32263c63f099a) (w 0x5c42a549299382 0x11e430a4971826a 0x4c40358ea509e6 0x18460b84df09ca)) (w 0x363c5368c7102c6 0x111c1e184951cee 0x4f38292 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(2,16980476101),(3,945890769034245238156711174235),(4,8120746006),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,106663500726384),(12,106663500726277),(13,153941828894725),(17,115463853326510728799469599),(18,25502392397),(19,5050909321196418182810300444950690),(20,14832672962),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,145140367032329),(35,11275534473),(36,13423149193),(40,563012082740985892),(44,15089778950057228369924),(45,130306960498860),(46,68726725337161),(47,17114710203),(48,1062977619862528191),(49,139101241360530),(53,13691617436),(59,14942214005766452543494),(60,68727060840521),(61,1720444883556900943),(62,16711999689),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,106663500726289),(70,855784546461098147),(75,8781713157805590405283),(76,186929594531908),(77,186929593745445),(78,128658296529007),(83,1270064574820999191),(86,4828646271991684370489627065632068869174640644),(91,1139544861982818491),(93,8117553791813754970268),(95,63475652987732343903125651),(100,1243008891927830546),(104,85772108734610),(111,10256632915856673923090),(116,86871620378770),(117,837759151493054619),(118,100066162565266),(125,71334925383002021839847620),(137,7969813182946242404488),(141,71032693923596414051778719),(142,15121510078609214046209153087049875460),(147,144292685089085652270550895188233391587332),(149,119860459299015),(161,1891580569482674205),(163,2535581008154745378435267364438020),(164,1062977619929817285),(176,210015244001311),(177,1062977620131143877),(178,1135043453593116740),(181,106395802739648596984143880),(183,124825059142337090847719446),(197,1297054836638056472),(198,1297089471455674396),(205,1008894837821505688),(214,1098993770081616020),(216,855787295844130979),(217,103915862737067),(218,71939794188730202393526444),(224,1315075283132653602),(229,94569275629730),(231,1612349146650714147),(235,10773362440047520178213),(237,10846928735012546469922),(238,10847144907794660253730),(241,1044962118485696648),(245,62266837902638548264403090),(249,819750800968704162),(250,1035923583082487970),(251,1035927981531652258),(258,139104060407995),(259,193137688850243785514731831302),(262,94569476980901),(264,1333096278779002897),(282,136355146186820),(287,1058459173606678686),(293,1342104578082299938),(301,104465215873184),(303,97318457376933),(313,69827377897575),(317,140203505017015),(332,1369121227842879528),(336,97318457409704),(357,12617810068),(362,927841590474686518),(368,7748648061243099940566988172492855),(376,927845989125308574),(377,9408681751339450286230),(384,115758705998244549784739899),(388,11585127268431583174682),(389,427415423581759406123752360328824545656836),(393,102266125508775),(394,1585320401456832533),(397,71335294326897291684176051),(406,22971841336687916407193604),(410,13691756731),(413,9334908288042316177562),(414,139101912670395),(418,139104597401825),(419,139104597401820),(427,7646782895129759473395760938139652),(428,1720444884227645487),(440,8707912661913830965434),(441,134152700854420),(458,8486358058452586397846),(461,12027736557651680100423),(462,3652793136153727483908),(463,15680173856103229587523),(464,1121524415823708357),(469,126459072594119),(470,70730351792736862132076698),(471,188026622582875),(474,209463475421209),(479,193529079644177),(480,13423386818),(481,13691822274),(482,13691846853),(484,188022797180995),(488,12027736546106405347394),(493,113263121064130),(494,126457663258823),(495,126457663250626),(497,12986944728737325310021),(506,106663500767381),(508,12618410716013783662650),(533,70729318513819818398785649),(541,139104932954331),(555,210015244394575),(558,68623971425746554798507029469933469702),(561,22952140879),(562,15034097867),(575,1585320401457225801),(578,12396644407632502292552),(579,12396716465226540220488),(584,123159329751244),(585,123159329751240),(588,14631461027),(594,76775423657693322511515716),(598,16711999657),(610,1071986469458731210),(611,8154447284909244899501),(631,138553499295962),(633,628949710991521569249382932667),(643,9003047036501145976984),(645,188023401308239),(659,139653010940122),(661,134156190892195),(664,4685968444563615367218),(687,231454378844210),(693,128658297348243),(694,27985420338),(724,90069069184355891866329122),(729,5172640918833043056620468260135066),(731,1585336894333083728),(741,23891632205),(746,208915598811213),(747,13577366650331427348521),(752,16913375466),(753,71939757254703061325463715),(755,1067481769648562348),(766,9297996782744386895935),(770,195720317820963),(779,113261375971486),(793,28991832114),(821,1004363196956164169),(834,4685968447312394436646),(842,14351864145614343290884),(843,59380205125652),(844,14499438098204019703812),(845,1769969080590188548),(846,14647012050793696116740),(847,14794631044877875544068),(848,15089787958356128956422),(849,100617259835431),(850,572015983461122086),(851,202866405654608),(852,3383639),(853,8265069193209423577184),(855,3318025),(856,14315015698961427202052),(857,14499483139698522718212),(858,14610163604140780027908),(859,14794640053176776130566),(860,14942204997467551956996),(861,28454961202),(862,14351918195407746891782),(863,1582216129875072045039775274549252),(864,14610172612439680614406),(865,28253634610),(866,28723396658),(867,16376094884),(868,3514711),(871,1582161660512826952449269436645382),(872,3449113),(873,6308806676),(874,3547417),(875,3186971),(877,3383643),(878,3416379),(881,7139687984254185796885952914972676),(882,3350817),(883,3219749),(884,188180185631299740482142339076),(885,71032583252144118314819770),(886,3252519),(887,1582161660513195954890786157494278),(888,3350823),(889,15200369340858342080520),(891,3449129),(892,3449175),(894,3186987),(895,38387453497865136886964274),(901,3383607),(903,3449143),(905,140200014921894),(908,3383611),(909,3416411),(911,544987235716882457),(912,69825901224006),(914,121506236637330),(915,3219787),(916,3318091),(917,3187015),(919,3252551),(923,134152364466197),(924,3481929),(925,3514697),(927,3187019),(928,981891382267494490),(930,873800593164091450),(936,231453506150425),(937,3449173),(939,6577225778),(940,2793753),(941,11437553315291949621286),(943,25703464982),(945,139104127631525),(946,1035934577795940454),(947,873787398353469464),(949,900826588974825544),(950,2892119),(953,34156139337734041719144480),(954,3514721),(955,1053948976305422442),(957,69825498497086),(958,3449189),(959,1603343596327903268),(961,1927017100693637863179502787624964),(963,71939794188730202729169068),(964,495452590437023814),(966,3383659),(967,3416427),(969,3481963),(970,1144020968852832382),(971,68726725369924),(976,9298212978621143834748),(977,1116999371088609400),(979,227055728287799),(980,4058747620857481674793),(981,1008912980031717472),(982,1135013769598091388),(983,1040456320707346486),(984,484580037162635844347011856612615077806084),(985,1071985919098699949),(988,207266465407038),(989,71032730817084561135534275),(992,188022998556742),(993,1121530463137636505),(994,1098976176888889492),(996,1540300898462031945),(997,614076899398364408626283479094),(1001,3137905),(1002,9298230999068712730826),(1007,28186746988),(1008,8121016370),(1009,8781690634857503539346),(1010,8053252101),(1011,12618716999269472804886),(1012,689132115975217175),(1013,16980582616),(1014,108207494967686879019073632),(1015,1751954682080706564),(1017,8389599292),(1019,7047376899518871273608),(1021,1004406083547381919),(1023,1062978720179380399),(1025,8781708649254872268968),(1027,1098981674715512980),(1029,8634112177563251892320),(1031,1071984270166769859),(1033,122607761547410),(1035,9371954918369550155922),(1037,1630372891680661546),(1039,115463853326510728799469615),(1040,131405465313438),(1041,113262516822174),(1042,139653010940079),(1043,1144045712428499167),(1044,1720444882952609847),(1045,15704498285),(1047,195720318378052),(1049,10000212036),(1051,8560194570494699421849),(1053,13135225823437870047300),(1054,918838790138970266),(1056,109411956125732189210689610),(1058,14094366416893698367582),(1060,9372081025208846712958),(1062,1612358492768493606),(1064,115459278781731209726378008),(1066,8338932739496235008195),(1068,8781690634858308944030),(1070,10403119255),(1072,900819989421760566),(1074,1035941175671111782),(1076,127008827916394),(1078,981897980142665818),(1080,102266259726501),(1082,9408879931716038844606),(1084,589329282504779927391449628818),(1086,1612358492768493638),(1088,8670987650768714547362),(1090,1630365194897940554),(1092,569483248557709473859642834972),(1093,819747501359702073),(1171,8523301092793580413097),(1172,1139544859834990756),(1173,66527030607922),(1174,8818471513222290849942),(1175,68727060914244),(1176,14462598659850004201478),(1177,1582191371073917402547305542893572),(1178,2089281327771555914135819929124868),(1179,68312389428000567644946627),(1180,123158724870213),(1181,1720444884026351671),(1182,12752216218),(1183,139104127639708),(1184,3137657),(1185,2809977),(1186,3088695),(1187,4464575970687882510377),(1188,1541626551262151142884897198227460),(1189,1062978719374139562),(1190,1612350796187099174),(1191,4612194985665668546608),(1192,1139541013624758459),(1193,139103053766828),(1194,6912983113),(1195,12655038424156780027926),(1196,188572754493472),(1197,75263897389693438435844120),(1198,11437260579666835947545),(1199,3481957),(1200,59380205125682),(1201,195720318304323),(1202,846779546229530778),(1203,999920078253678739),(1204,2785429),(1205,3481959),(1206,255039224581488759049312927748),(1207,1116992771199557683),(1208,557140121031340026453873090706),(1209,139104597156043),(1210,9335043397681277264042),(1211,139103053430941),(1212,131404995747998),(1213,13356212885382383886434),(1214,136904365981874),(1215,1630365194897940522),(1216,1071985917487964323),(1217,139100973129882),(1218,136905574064281),(1219,195720318345252),(1220,195719647010852),(1221,188022797148227),(1222,3383655),(1223,1612349146650828835),(1224,2072812),(1225,12282282134),(1226,3137604),(1227,572015983461122098),(1228,210562785402905),(1229,1544804498559189054),(1230,1612476690000003151),(1231,24093073464),(1232,3449191),(1233,16980582632),(1234,3088681),(1235,195719982514212),(1236,3088753),(1237,544996034964373574),(1238,1071985367463542883),(1239,3383679),(1240,3137913),(1241,136904701575337),(1242,3416405),(1243,8486511190186570317882),(1244,16644915268),(1245,23958421524),(1246,3514709),(1247,572023680512278584),(1248,16980213949),(1249,27918278712),(1250,8120729656),(1251,3137917),(1252,8670969634171383210138),(1253,12752183446),(1254,1720444883154198590),(1255,1585329197751713865),(1256,17114292378),(1257,2785285),(1258,68727597793340),(1259,3416445),(1260,136905574113449),(1261,3481897),(1262,4464607518428148195369),(1263,1724940787072729136),(1264,12550856854),(1265,2072796),(1266,16980099232),(1267,1720444884227965007),(1268,27717001295),(1269,1603350194404778020),(1270,208915598811196),(1271,104466222637210),(1272,210015244378174),(1273,136903694819497),(1274,3449209),(1275,3514649),(1276,3416421),(1277,25703719020),(1278,66526762287160),(1279,2040024),(1280,22885146684),(1281,544997683829129289),(1282,23575750731575332442406918),(1283,4685981961959768834121),(1284,127005875314838),(1285,69827109437502),(1286,140203236507855),(1287,210015244525630),(1288,1148521271623344282),(1289,8781695141208057634985),(1290,1612358493171146790),(1291,1098976176620372114),(1292,196819964190790),(1293,1612358493171146822),(1294,68726724984852),(1295,17114259606),(1296,23891599365),(1297,441392900220420116),(1299,9297731038479192408132),(1300,1720444883556876367),(1301,16980541660),(1302,1477242806694649864),(1303,25502392433),(1304,2892117),(1305,23892639749),(1306,210019539738721),(1307,1612350796187099209),(1308,2040040),(1309,27716730950),(1310,1071985919501590726),(1311,1144028117624897718),(1313,1720444883153936439),(1314,193520556793888),(1315,544997684500004920),(1316,1013428673683046536),(1317,69827109306430),(1318,3407993),(1319,136901815582868),(1320,991237),(1321,8120729620),(1322,486442640389660727),(1323,16980000916),(1324,17114579127),(1325,27716763698),(1326,68726725296178),(1327,563009333626372146),(1328,139104597410011),(1329,139104597270685),(1330,139104932954332),(1331,17114579143),(1332,7158066364011812626543),(1333,4686036005152813965367),(1334,1663173),(1335,7017978670444999372165796690182148),(1336,66526762172438),(1337,7248560201),(1338,100617059377302),(1339,8389599340),(1341,23958888556),(1342,122608030015637),(1343,508965588677935177),(1344,140200014905504),(1345,3088404),(1346,8389492756),(1347,1720563082667474975),(1348,25502392427),(1349,27985420395),(1350,8389599339),(1351,188023401332809),(1352,2785353),(1353,1603350194404778057),(1354,25502916733),(1355,255037108223340089959562477572),(1356,25301065841),(1357,27985199154),(1358,207264518987831),(1359,66527634587698),(1360,8121049138),(1361,508967238213836873),(1362,17114710199),(1363,10000212024),(1364,188021186420761),(1365,188186834760201105790816354310),(1366,855787294904639648),(1367,195720653922372),(1368,68727060840516),(1369,8560194570494699405465),(1370,7248601161),(1371,117269973957713831009583108),(1372,208915598762044),(1373,12752183462),(1374,210015244632161),(1375,574474001000288147571924598946),(1376,70730351788226115544768659),(1377,70126220951329077374369958),(1378,1071980969685131373),(1379,13577312605488510935113),(1380,134153036554404),(1381,1720444884228071521),(1382,1135043458559656082),(1383,231454446207012),(1384,8560262138234951712904),(1385,59380204978212),(1386,210563725279268),(1387,73753109108662251763941538),(1388,59380205166612),(1389,70126184012813181226860680),(1390,38387564223372724861124644),(1391,8781690634857772146851),(1392,1139544861244612796),(1393,66527702040612),(1394,68727597785124),(1395,68727060840484),(1396,991252),(1397,1220729),(1398,66527030747172),(1399,17114579055),(1400,563012083211141200),(1401,8080624266071344644251),(1402,1720444884228071518),(1403,193520556793936),(1404,1585329197751689289),(1405,991309),(1406,2924617),(1407,1135020367473262716),(1408,188022797033497),(1409,8120631316),(1410,3137847),(1411,3088727),(1412,563009333559541792),(1413,13208364209366475661353),(1414,8560311681679344820360),(1415,441404444488687641),(1416,188572821315639),(1417,3416137),(1418,572023680512303195),(1419,7969930299079226622021),(1420,855787295844262058),(1421,508965588677738546),(1422,1013431976446263449),(1423,3121505),(1424,563003286043983904),(1425,572023680713678942),(1426,68727597793336),(1427,1716000116324687966),(1428,572025879535648862),(1429,7969898772228406386757),(1430,1711436585461702716),(1431,68727597834296),(1432,27649876076),(1433,22952468574),(1434,1076488969238724799),(1435,8818561601159636050084),(1436,4685981958111276548134),(1437,208915598811243),(1438,13691551892),(1439,508963389252026441),(1440,4685968447312663109705),(1441,90717830348898),(1442,188023401160726),(1443,8389599345),(1444,991305),(1445,572019281996005449),(1446,196819964190793),(1447,991300),(1448,3481969),(1449,579423041886100376784526074018),(1450,4685981958111276613694),(1451,572019281996005426),(1452,207266465562718),(1453,463924642386853910),(1454,210019539738734),(1455,1477242806694649926),(1456,27984994324),(1457,1062978719843696751),(1458,140203505017054),(1459,103365905481791),(1460,1657393389933281360),(1461,188574767890526),(1462,1585336895406874697),(1463,8389533769),(1464,1099002567986733239),(1465,855786745819873430),(1466,195724143591527),(1467,62129319977033),(1468,9408974497960485568636),(1469,17114259479),(1470,140203706269883),(1471,53882378567730),(1472,12618608884295005880374),(1473,15705358435),(1474,9408956492909703970936),(1475,139104597278907),(1476,59380205166642),(1477,186930400018490),(1478,17114685615),(1479,6577266738),(1480,100617260621977),(1481,4259929638372363518329334689455885696635027460),(1482,188022797246543),(1483,139103322218668),(1484,38387564232380472663433271),(1485,210015244181535),(1486,15906717853),(1487,1040435979809603753),(1488,1148556459216978044),(1489,196819964190758),(1490,12752216239),(1491,104466222637226),(1492,1058450378654703779),(1493,1720444883825385566),(1494,1148547113099706558),(1495,9187383865151929393302),(1496,16711639204),(1497,7416352313939464470676),(1498,136902687924377),(1499,139104932954299),(1500,7464694291124384699911276423692335),(1501,188025011920966),(1502,1720444883153936415),(1503,1720444883153903647),(1504,11437481256048577101871),(1505,77077544409609045745655966),(1506,140202833830078),(1507,1067481766225600674),(1508,16980476092),(1509,1004406083547447455),(1510,71637525772793750729613466),(1511,7969898756287098986644),(1512,12618608884295006355568),(1513,1062978720179642575),(1514,210015244476478),(1515,572023679236948024),(1516,1139544861244612795),(1517,65289632134584929007206536),(1518,7969898756287098986646),(1519,127006143865001),(1520,1053937981793312933),(1521,59380809146418),(1522,140203504623791),(1523,12618608857901358104631),(1524,1008928922883293336),(1525,62128917299273),(1526,8560293671679284551816),(1527,11437260581316170539046),(1528,139653010899039),(1529,1932275693849919513),(1530,12212041833064035303428),(1531,2785357),(1532,140203504943311),(1533,76473561119662243826942147),(1534,210563053871159),(1535,4685914399166714798130),(1536,1720571878760570927),(1537,10921224623563372568584),(1538,562164749229097570219685734293766425067524),(1539,139104597401819),(1540,193520556818449),(1541,23575750731575332173946886),(1542,27985272882),(1543,21103076649220553042591711637287256068),(1544,1540331135635800089),(1545,8560329705973391835302),(1546,11437553315291949621270),(1547,9298167941526634250437),(1548,1008927827197264061),(1549,53332421509193),(1550,1053952271081807953),(1551,1008908579635978298),(1552,193528073035870),(1553,1135030266232447132),(1554,1720444882952609823),(1555,4686017981958144327735),(1557,140203505017022),(1558,14093884491596093153335),(1559,14093884491596361588791),(1560,17115818597420148480787023611411087364),(1561,1139544861915447452),(1562,1657386792662081613),(1563,9298167941526634250449),(1564,4103490942438558604681512558470662736918396932),(1565,195720318099492),(1566,136905574113481),(1567,1720568580225638479),(1568,136355146301539),(1569,8120942614),(1570,27918057494),(1571,68727060881476),(1572,1053965466630742112),(1573,140202833830075),(1574,188025011970070),(1575,208915598368813),(1576,188025011429401),(1577,180324806475784),(1578,136904701575369),(1579,136904701452441),(1580,113261375897751),(1581,66528037658660),(1582,188022796754963),(1583,235851754487840),(1584,9150512897751291936888),(1585,7600842277073078861864),(1586,4259959620605676836568078430114822400486981636),(1587,1603350193733214249),(1588,118479416146543790858043398),(1590,1558297154224087069),(1591,93696436758871651297673241),(1594,140202632339607),(1595,76776087740483279221276830),(1596,23019143218),(1597,210562987048985),(1598,1711436585461309485),(1599,13577312604387119833129),(1600,208915598368797),(1601,63140865380781985530635238940170305540),(1602,117279824591127128993562628),(1603,948300458099564533266037997572),(1604,229255355883570),(1605,1720444884228071486),(1606,2801671),(1607,195720653922377),(1608,1720444884227678255),(1609,202317723713553),(1610,28253708338),(1611,7600932352364429688944),(1612,572019282264440900),(1613,206724830904422),(1614,8376828300067538385168630506635268),(1615,209463274070090),(1616,92367366234152),(1617,1135026961388634207),(1618,1720444884227989583),(1619,139104932913353),(1620,180333329285137),(1621,1720444883556851791),(1622,102265051635863),(1623,11437233557518980341782),(1624,71637488735172820901052570),(1625,102262970884154),(1626,873802793596764306),(1627,4464621033075992297528),(1628,855786745484386458),(1629,8154307660125851435165),(1630,1135030266232406189),(1631,70126184012814281074090120),(1632,67103463608383188885553298),(1633,540419908344620263700805299741670827409412),(1634,66524211814425),(1635,22817513501),(1636,131404391637152),(1637,581901641568073349944506171554),(1638,193524851810398),(1639,873787397950644333),(1640,170849024859902946555495235588),(1641,1121530461124108441),(1642,4612194984565418999881),(1643,17114579131),(1644,187473242865696),(1645,22817677389),(1646,131403519197352),(1647,4169446102447027535913),(1648,104466155454634),(1649,1139515171880190122),(1650,17114603679),(1651,1540287702308937753),(1652,8389599282),(1653,188022797033503),(1654,1540284404982013977),(1655,12175256455500821782597),(1656,14647025561592578228228),(1657,74054897792164145543757970),(1658,140200484659371),(1659,571996610686834115616328450210),(1660,13208364209366475989071),(1661,3416132),(1662,2547780),(1663,229254751510547),(1664,8486326530506013032598),(1665,837767947787419803),(1666,188022998654998),(1667,75264155603631956639121544),(1668,22953058455),(1669,188025011920918),(1670,8560194582591139020881),(1671,1720444883825385534),(1672,860288144343490706),(1673,950360137830432914),(1674,549711876443407409131537268882),(1675,104465350058144),(1676,231455721267222),(1677,572025879401340950),(1678,1062978719843958959),(1679,140200484659367),(1680,140203706294491),(1681,188022595510297),(1682,188022998655046),(1683,1540287703919845449),(1684,68727060840498),(1685,140200014823574),(1686,22951878678),(1687,68727060881458),(1688,193522570109008),(1689,7158084387207958904886),(1690,1148547113099509926),(1691,1878054924911599659),(1692,66801195160903945496641682),(1693,1008927823371681944),(1694,207266465562715),(1695,1860056471602421815),(1696,16980099248),(1697,544994382743797815),(1698,572023679639576631),(1699,1053963822665654466),(1700,851282594758877330),(1701,8120975410),(1702,210015244632155),(1703,8744752090922198982824),(1704,27716804658),(1705,563009333626363959),(1706,1098994319501852824),(1707,927837191354384408),(1708,23891640325),(1709,17114652847),(1710,17114579103),(1711,567654461237064957555437865859968378388484),(1712,981873240057274514),(1713,463924643997753394),(1714,873801144262352950),(1715,945889565199456730110275158082),(1716,60480388128841),(1717,13577366650333441122352),(1718,107212853936277),(1719,134705141178527),(1720,139100973129898),(1721,846779546565230749),(1722,1720475673036841054),(1723,12752183319),(1724,12281438231),(1725,1720475671493066775),(1726,1860056472676450383),(1727,57430913249739798144680103),(1728,3615841092413986062361),(1729,2924887),(1730,11437553315291882373142),(1731,9150593986186970472585),(1732,4169459615997574783049),(1733,76776087758510873883771006),(1734,1058450378587398298),(1735,15235383493),(1736,25503309949),(1737,124807321936022),(1738,8080520683831013228691),(1739,195721459228708),(1740,14094348402495188885598),(1741,229254751543351),(1742,990912328102043799),(1743,1585320401456848921),(1744,1098976176620372119),(1745,66527030632503),(1746,16980476124),(1747,1058467972988494019),(1748,1657386792527847503),(1749,7464758664006353824778966415245360),(1750,1099002568590778546),(1751,66527634612279),(1752,990912328639176863),(1753,8080592741425051156637),(1754,9039890987802718191773),(1755,1148544913472209071),(1756,107212988154007),(1757,927843789497942074),(1758,71335294344902343740719266),(1759,9408839380075791401135),(1760,76473229060259465408258235),(1761,9335052420823920246940),(1762,9335124487216131555484),(1763,75264155603631956639121576),(1764,9002857879269482406041),(1765,15906218132),(1766,9003078564447987802260),(1767,9335151491768244347028),(1768,8781695141206715383966),(1769,14094456525172545388606),(1770,8781695141206782714022),(1771,32946032764349313848573956),(1772,145655974592827369775372087065332959723524),(1773,539799590273130441112164728978),(1774,140203236245679),(1775,1062978719843868847),(1776,65289669010057028514939032),(1777,1139547610090717362),(1778,7785399798049797243026),(1779,136904634073241),(1780,8781708649256550088871),(1781,8781708641010212880551),(1782,71032583247640519694049452),(1783,1671357),(1784,1040432131183288470),(1785,1098990471211221145),(1786,17114710175),(1787,995407680587137193),(1788,1148549312122437783),(1789,92370051023005),(1790,73751042794076428299313298),(1791,127008827957394),(1792,104465886994601),(1793,589327771199949475862355165379),(1794,127006345191593),(1795,7342702750563246543845719276347490),(1796,584378731273516566066379456674),(1797,1076489519061254295),(1798,13825990839),(1799,1144027566728003710),(1800,70126220951324678992240806),(1801,139104060408012),(1802,846779546565230746),(1803,72241878051680066983215262),(1804,1148518521434792089),(1805,788222854663798920),(1806,106664910282911),(1807,8560226110537645736072),(1808,860287595661549730),(1809,103365704229012),(1810,15235055764),(1811,227055728287763),(1812,574472490285780533497394913416),(1813,62129588174898),(1814,12215083159),(1815,8781708649257825312970),(1816,18112313658703887385969942125837598724),(1818,1117015861414002783),(1819,1135043461243666500),(1820,138554169589859),(1821,134154110255252),(1822,126457259884615),(1823,9298212923640260730916),(1824,572025879535648865),(1825,9371999958208611074086),(1826,1135043461243699236),(1827,134154110296228),(1829,1099005316765728931),(1830,139653010030687),(1831,1035951068121186399),(1832,76775423662211220420968594),(1833,1144052858850607199),(1834,1144050659827318879),(1835,9408830389920309264538),(1836,1612349146919657510),(1837,1603420021513486404),(1838,76775423662211221226373278),(1839,8117553796212875280533),(1840,7969898756286897660052),(1841,102265185853589),(1842,837739358068727866),(1843,14094456513078320160830),(1844,990912328102305951),(1845,927846539149467806),(1846,115460902113240587350884446),(1847,138555109113924),(1848,16913350765),(1849,1144052860462088312),(1850,1062978718233108643),(1851,15638077637),(1852,106663500800151),(1853,927842140230459543),(1854,13209003792540433449084),(1855,208922913775676),(1856,120410684645538),(1857,4169446102447296012329),(1858,837753097467387927),(1859,68727060914249),(1860,1144052859522318462),(1861,13208377722364716572713),(1862,120410684907682),(1863,1098999817059991709),(1864,873798944970522770),(1865,76775977100566077822804142),(1866,16980041876),(1867,1013431426891743404),(1868,98416760914069),(1869,1098981674178543768),(1871,5152316418058945409739649749311661),(1872,819724959559245878),(1873,1053965466630701151),(1874,8707921672961711890605),(1875,16644915397),(1876,1121524415823651010),(1877,8707723493685574607012),(1878,16711950489),(1879,1040435979809603759),(1880,9372081023007407227026),(1881,628944270640834317690252714130),(1883,4685981960860928294960),(1884,8080529691030267969695),(1885,1720503715952058462),(1886,855787295844221103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474167,get4 s2474167 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474167 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x305c26f84e512e1 0xfdc73b8a6d02c6 0xf141e184950026 0x13ce2798149088e) (w 0x1842798bc5182d 0x111c1e1849502c6 0x1e5a002c0050292 0x1ac75282351ce2)) (q (w 0x125460b8e6f09ca 0xecc5368d8f0786 0x8d60a4844702c6 0x5c4753825b1295) (w 0x137c0a7813500d6 0xdc400984950746 0x5242238061046a 0x3a944dc423582c6))) (q (q (w 0x111c1d98a6d1b1e 0x96e0a4823512a6 0x26e44a589c11559 0x5c44a980610766) (w 0xe8c26f8013026a 0xdc4274849502c6 0x52411a844704b6 0x3c09884de80c3)) (q (w 0x111c1d04163892a 0x1600280610292 0x27bc1918289048d 0x5260348cbc80c3) (w 0x3a5a11ac423001d 0xadc6b2425b89c2 0xe8e31f832486e3 0x2cb2279c00b18c1)))) (q (q (q (w 0x10f427b461593ae 0xc7c26f825b02b2 0x25c609989671972 0x135c096841d00d5) (w 0x1a02512c49509b2 0xafc6ca4a4193f6 0xc5c21184de94f3 0x2ab61e588ea8847)) (q (w 0xc72596c2b71c29 0x22e2614c33104ba 0x2d8a630c8a505ee 0x1f641838681044e) (w 0x15fa38ec5c30e3a 0x33c1654b638ab6 0x31c6071803698d7 0xeb2639c7930fb5))) (q (q (w 0x231265ec0870a3a 0x22fa6b2c8d71276 0x359449d88c31596 0x31ac4454d8f813a) (w 0x385670682ec9b2b 0xc063eb83010c29 0x15ca30ac45b19dd 0x199a719c3bb0bb2)) (q (w 0x24c43598e49998e 0x3a5e22f8e778a2e 0x2a5c39182ab06b9 0x129c16e835d80ee) (w 0x12a449581690152 0x83612c820c8e47 0x2e8c2bf80311d2d 0x28844eb89b50cfa))))) (q (q (q (q (w 0x26bc3de896b1802 0x1edc4fc8e330f6a 0xc42c1467d8aa2 0x275c0124a218066) (w 0x3a5e270844c804b 0x2e8a737c3bb1cdd 0x1eea0e8c1d10c02 0x320460747bb8ace)) (q (w 0x3a760058c62981f 0x38ce2ec8a7b1c65 0x29ee63385db14f5 0x3a9e2ff83cf0afd) (w 0x178a75ac2bf12e1 0x1e122f1c569057a 0x1a8c6874ebf9516 0x2a2c3c287d7109a))) (q (q (w 0x36cc03546a3855e 0x10842df4db38562 0x2fc0054ec19b66 0x1eca05fc2bf12e2) (w 0xe424b8c5670852 0x8e41354ec38332 0x159c70441c38386 0x26c4c44239802a)) (q (w 0x26265a488e08137 0xfa2607cc4f181d 0x382604a808f0796 0x1992046c2b90119) (w 0x3b162ed8ae304a6 0x3b1e04a80910a75 0xd1a764c50311c1 0xee46544ecb8c8e)))) (q (q (q (w 0x38d671a89549d9b 0x342767c1c90439 0xd841c64ed18022 0x3c355438d866a) (w 0x1e363c687788d57 0x2bce26b8af309b5 0xc8a769c289063d 0x389c34a4ed5857a)) (q (w 0x2e961b08ba49c4f 0x3b5e19983610711 0x54e0a88153059d 0x15442ff8ec51ced) (w 0x9cc423881110f6 0x1a04762867c9cef 0x26bc3db89d70aa2 0x26bc6008e770f6a))) (q (q (w 0x26d44eb802512d6 0x39cc3db87bd0f6a 0x39cc325827310f6 0x5a4054835c8cfb) (w 0x129c3918a9b05b2 0x204443d85510952 0x1a0c5148273108e 0x25ac4d786a91802)) (q (w 0x192c3db87bd0f6a 0x24d216cce730cfa 0x68c377435d99fe 0x19f63408a9b04f2) (w 0x1bbe24a84971bc9 0x145c1e6835d0cf9 0x26bc50d8a1508be 0x1edc3de87b512d6)))))) (q (q (q (q (q (w 0x20642a885a103f2 0x24742fa8883109e 0x77c70d435d85b2 0x39cc1ae864a83bf) (w 0x24742fa8b5886bb 0x39cc16c835d0c96 0x243c54c890a85b3 0xb66739864b05b2)) (q (w 0x243a1aec2731201 0x2a6448f467d9646 0x39cc32582d9124a 0x1c8e3238c0685b3) (w 0x3a6a427c49107fd 0x191c4a984e90392 0x2f346d94a998686 0x10a40314b59825a))) (q (q (w 0x177c5ac80cd1cbe 0x191c33c85dd127e 0x170c5a14de58686 0xb2c1598de49687) (w 0x18fc1a18647059a 0x1c8c16c4e1b859a 0x7dc14683889cbf 0x3b3c72382cd0566)) (q (w 0x139c4a981c9053e 0xe1a73bc3430c8e 0x3b3c08281f7051a 0xe9c2f283ff053e) (w 0x18c2328a6d087e 0xb2c15a80bb0566 0x2d0c3638ac9059a 0x11473b8679173a)))) (q (q (q (w 0x2e0c323834315c2 0x16ac75188449d37 0x2ec3c789af0812 0x2b2416687b70f6a) (w 0x2e745a1864b0d8e 0x3a6c54c86790b86 0x2b8472f8b83013a 0x191c2cf85a10686)) (q (w 0x7241664b4385b2 0x26bc72a8eba9d37 0x15440dc85750ef2 0x2212751c5c3121a) (w 0x363c20487d70f1e 0x2b2416688d90176 0x24545ce8ea30d8e 0x39dc57086791b1f))) (q (q (w 0x168402283430e46 0x17d416c86470b3e 0x3a8e5a1890d1236 0x3a5446c893b118d) (w 0x24fc2ee8de516b2 0x191c1a186790bbe 0x125424b806296b3 0x15d43bc89af16b2)) (q (w 0x19e42e181b9038a 0x191c70d86470686 0x2b8433c8d8f0686 0x17d475183431532) (w 0x2d0c486891b0aa2 0xb6616c85a10c8e 0x18dc0968bcd1b69 0x2d662a88ae29687))))) (q (q (q (q (w 0xa4c3be8b750439 0x1a9475b87d9039a 0xe22352c5c51d76 0x29e25bac953053e) (w 0x2d0c33a4bcd8476 0x254649f84e912a2 0x33bc384c7290e11 0x363e27189e29687)) (q (w 0x127a371c6e30951 0x9c43134db58ae2 0x25ac5a885f71746 0x1c1c37381c084e3) (w 0x93c14c819d0e0f 0x25ac1388627129a 0x192c3de8c5b16a2 0x24642f685c51246))) (q (q (w 0x16840fc8e5f123e 0x1eea16cc2d91222 0x149434847bb892a 0x65c2a44de586de) (w 0x2bfa70dc51b09ca 0xde43464e5f86f6 0x3a8e5778b4c86f3 0x38264398e0910cd)) (q (w 0x3b1646d8a9d1191 0x3ad276cc43d09bd 0x38fc48e4eb5892e 0x236c3d388c89c7f) (w 0x1bc637887468f4f 0xe1a76dccb30cc5 0xdb45bc4edd853e 0x387670e82ea96f3)))) (q (q (q (w 0x38ba53bce7114ed 0x366c4624e2f8842 0x3b86517890a9dbf 0x333a771c1c50595) (w 0x1e9a667c00b001a 0x1c2414c4ee58aa2 0x5d40bf81108e13 0x3ba607289ca9dcf)) (q (w 0xf344b64eeb85e2 0x3bbe21387d49ddb 0x397a778c68b05b1 0x33ba72fc68f0522) (w 0x16ac16b81db0de2 0x396c3d382710c0a 0x113c3068e71122e 0x17ac5d1891d097a))) (q (q (w 0x29da0edc55112d6 0xa946a846f18c1a 0xdbc6dd886505aa 0x29643478d518522) (w 0x3bc4378864b0f6a 0x397c3d346f185b2 0x27e43c78e6f03b6 0x192c3db87bd0f6a)) (q (w 0x1bc448785510d16 0x76e16c85a103f2 0x1eca378c36b0d25 0x15644204e6f884e) (w 0x3bce12c894a9083 0x46e12d811b09ad 0x3bd604380850c31 0x11d423883b10105))))))) (q (q (q (q (q (q (w 0x3be639181da9def 0x3bee31b85b10ce1 0x39da5a1cb430531 0x1a3a77eca99008a) (w 0x3bfe26b8471166a 0x76c16c8ef11dfa 0x3c062cf85a11df2 0x2bca781c47109b5)) (q (w 0x3bd477e8b3508e2 0x18dc531868b0d1e 0x3be40ed82d91e02 0x3bfa0edc59f0b42) (w 0x2cd22cfc68b09c6 0x2b843478d491e06 0x3bd42cf8637092e 0x10b22cfc4e30d16))) (q (q (w 0xdbc2794ef988e2 0x177c73a4efd86da 0x13ca265c9530996 0xb64306860f1aba) (w 0x2d0a73acef103b6 0x261c3138841049e 0x1e441e782710776 0x1aec4b087790f36)) (q (w 0xa9452d86c31636 0xb6425e8a59118e 0x24342a885a103f2 0x171446c8ef10bd6) (w 0x76c48d8e75122a 0x168677a8de483b7 0x24c252ac3b914a9 0xf3c0ec896d015a)))) (q (q (q (w 0xedc2bf8581131e 0x18cc4b0896b0776 0x2b615285510d76 0x2bca2bfc60d1df9) (w 0x21c03384e10832 0x1e5e1dc87968c67 0x1904680856707e9 0x191429582af035a)) (q (w 0xabc70681ea835b 0x2c6e643882883d7 0x288a5a1c1a90071 0xb3c16680c10372) (w 0x1d3c04d4a238772 0x288c1518a5b0ef2 0x5fc1c5409b8772 0x19146f7809a9a03))) (q (q (w 0x2584361871c9bcb 0x17ac6f582ea8e3b 0x321c7338abd069a 0x9cc408887b1202) (w 0x7ac21382af0cf6 0x125424b82af1722 0x141c0d48d129bd7 0x125c24a8eb11bd6)) (q (w 0x6b633d8645035a 0x24047268b1b1189 0x19ec139881110f6 0x244a0d6c1ad1637) (w 0x1a8e58d82730d46 0x9cc4738e4d12a9 0x6b43514deb8cf6 0x76c6f5859d1cca))))) (q (q (q (q (w 0x6e406083728d47 0x1df43a989eb093a 0x198c15287cd1196 0x191448f85cf14ba) (w 0x1a8c52c8e758aa2 0xa943d44ef183b6 0x183400582d518c6 0x1a2c1b6836f0bd6)) (q (w 0x154473a8ef10d1e 0x36ea3d4c6a303b6 0x1a2c1b6836f0c1a 0x1a8c3d488dd0d1e) (w 0x333c55a876a8f53 0x1834005800d001e 0x1a3c345836d06de 0x3bc615288ba98c7))) (q (q (w 0x26da631cc631ce9 0x167463188cd0772 0x1ea635181db0f52 0x5ba4dbcd531189) (w 0x1ec42828187022e 0x22343be814701ae 0x230c42f882d1146 0xedc1dd87cd0f8e)) (q (w 0x198c15282ad0042 0x1fb208bca5d1562 0x26da0b7c8ff1d7e 0xd342f5816f022e) (w 0x29643478de70d16 0x39d43d48e711706 0x297208bc1db0d46 0x29640b7c05d1de2)))) (q (q (q (w 0x39d43d48e711706 0x76c08b859d0d46 0x61e0af8534822f 0x1f4437c87750952) (w 0x51c33185050f9a 0x235441888d10bda 0x45c3fc886311ae 0x232208bc7a91ce2)) (q (w 0x2c2c06981cd1326 0x1be44d087e7142a 0x394c2fa867f0fb2 0x1544482891d124a) (w 0x45c45a8ba10d47 0x24745bb88ea8f53 0x3a0c464482d920a 0x1ea4351891714b2))) (q (q (w 0x2474416859d116a 0x45e0ed811711b6 0x2372351c4af13fd 0x1a8c2d147a99cca) (w 0x26de0ed81171063 0x1084270811b15e5 0x1aa08dc06700d2 0x391c71d81c9019a)) (q (w 0x19042b38eb10236 0xabc4c286ef0a56 0x18ec38e46ef8c8a 0xd4c152811b064e) (w 0x23141dc8de50136 0x1544322891f11ce 0x23b452a88ca8e3b 0x154438e85cf04e6)))))) (q (q (q (q (q (w 0x26dc2ce81170dde 0x264a38ec7a903b6 0x29561bd882118b2 0x1de400b8a930ed5) (w 0x3544007800d0016 0x35a44664a939aba 0x183452a8a929743 0x1c745e2868b0c1e)) (q (w 0x45c0ed89b70b3a 0x239c1dc84a48e3b 0x26dc2ce884904e6 0x3782252c71d03b6) (w 0x21262d18de7095e 0x2bcc14f85430721 0x196c6f78e1b00d6 0x18cc23584711092))) (q (q (w 0x1a2c77a8b3512f2 0x12940ed8645178a 0x45c38e85e1000a 0x2d3467d8784894b) (w 0x1a8c47546338772 0x24942fa871d8c66 0x1c72424c91d03b6 0x1294424868b0bd6)) (q (w 0x23b208bc1db022e 0x17447344a58772 0x325a02ecd8b04e6 0x7d4175471d801a) (w 0x2126157808506d2 0x26de04e85ed1231 0x213e01d8083109d 0x17a252acb6f11d9)))) (q (q (q (w 0x17d43194a938896 0x18ce48e88eb124a 0x2cd648e85f51249 0x1e82631c28d03ed) (w 0x1767388d8b00ba 0x24447338d791899 0x1f1c37c89af11fa 0x325e4878ee10f9a)) (q (w 0x325c377883103b5 0x399a377c11703b6 0x243c77087c7135e 0x244437788c106a6) (w 0x242a377c11711a6 0x20c42ce88e316de 0x45c0ed890f0dde 0x1f1c4d78aca8ddf))) (q (q (w 0x243c2e388fd0cc6 0x244437789091062 0x20c60ed81171216 0x20c42ce807911c5) (w 0x242c48786ef1706 0x354203cc1db022e 0x2964347868b0c1a 0x242c2e786630f8e)) (q (w 0x19141b946ef921e 0x20c46a988c09063 0x24245c18d970372 0x1d4c24e80c10dde) (w 0x234c33187cd0efa 0x243c48585cf03b6 0x23fa03cc11700f2 0x3a641664117989a))))) (q (q (q (q (w 0x379c377c2671b96 0x298c1a189e312a6 0x1e4418c6430876 0x140c59f4a6383b6) (w 0x27fc0838dca9aa3 0x278c54c8e7712a6 0x76c53181078876 0x190c603407980f2)) (q (w 0x2704133867283b7 0xb3a531c4e712a6 0x3426bcc2a312d2 0x28e20a5c0b10296) (w 0x2d0c50b4d8b80f2 0xabc24b84951a26 0x344e132806a942f 0x241a55ecc7b1579))) (q (q (w 0xd7648288fd06ba 0x345258dcb1b1ce9 0x33cc77c8067087a 0x345631b800b001e) (w 0x378648784b51059 0x37961e3847b07f9 0x16fa32fc4b30cbd 0x22fa68ecd1d10e2)) (q (w 0x30c34a4e1b9276 0x1274642855b0aba 0x39964da89d71536 0x24047268abd1135) (w 0x36262e28d88957b 0x1904167856b01a1 0x2302068c2af142e 0x3934608456b97ce)))) (q (q (q (w 0x3646264be79136 0x34361e38d0c9823 0x2eaa73bcb831535 0x7542c04e998a06) (w 0x1ac449886950bee 0x9a402d4ebf8d66 0x35860b88d6080b7 0x33ba681c1711a05)) (q (w 0x18ec59b4cef885e 0x18562178614966f 0x2b7a6b9c2af1ae5 0x1bac6d34adf8aca) (w 0x26de2bd89b68dd7 0x298a767c29f1d9d 0x5455f4a638c8e 0x38761b48e1c957f))) (q (q (w 0x32c2667c00f199d 0x1946e44cb18562 0x373e0348dce9b93 0x31da337c66f1a9d) (w 0x19143e24c77801e 0x18615880609a9f 0x3aca75ec3611d79 0x18dc50b4eb38c7a)) (q (w 0x1c861e78720942f 0x24a26bec5151af9 0xd442749298c8e 0x3b5e14e8ed6909f) (w 0x30e205fc133017d 0x35643d84c399926 0x357e00e8d5e8f63 0x4aa604cc0918c9)))))))) (q (q (q (q (q (q (q (w 0xa242e08ddf087e 0x60c411859510b2 0x146c2b0851f0d1a 0x35ca095c6070d16) (w 0xd046e44337866e 0x35ce3238dce98cb 0x3aca337c66f176d 0xabc4944dc9857e)) (q (w 0x38067008eea9b9f 0x330a733c67b1ccd 0x171c1804cc38aba 0x12c40c885468603) (w 0x3ace3c986ba8323 0x1962775c4450921 0x343b54ef98b3a 0x362277fc00b001e))) (q (q (w 0x5dc5d74f018bda 0x16745f6852d0302 0x20a25d7c4b5008a 0x171c5844f03938e) (w 0x3c1646a88d111b6 0x2e0a783c7a911b5 0x3c261b6868d0c1e 0x3c2e46a8b8d1b75)) (q (w 0x2192786c1db1705 0x3c2629185251e12 0x3c3e44285cb0821 0xbac788c2bb01d1) (w 0x2a6c54a8d789e27 0x253254ac9b513ae 0x34643ec4f1592da 0x2ce60e68b389e2f)))) (q (q (q (w 0x3c661e6896d0b01 0x226a6b1c2a51ac5 0x255458788e7096a 0x2fcc4464f1b918a) (w 0xa9425a87cd0fa2 0x173c52e816f0cc6 0x2c3c44f416f9e36 0x5be0b788c91bc2)) (q (w 0xdac55d8d1f05e1 0x2c3c4ad8b7e97e7 0x27fc0b788bf054a 0x41c418416f97e6) (w 0x1a340c28cc8820f 0x235c2d3836d1e0a 0x14940b78f0b1b76 0x41c6c584f90a46))) (q (q (w 0x20c6587889482df 0x129a4adc16f1635 0x1be44d087e71e32 0x232433f87210fb2) (w 0x20644418925166a 0x362c27c895b120a 0x16f24adc10702de 0x38ec26e88710896)) (q (w 0xfd442e8da108de 0x272c2b3818118b2 0x399c295834d0c82 0x21ec55e8c87013a) (w 0x209450b82731022 0x39d41578d8b104e 0x27ea413c10706ba 0x2ebc0d68ebb1ce2))))) (q (q (q (q (w 0x13e473a8deb104e 0x2ce20d6c1071b16 0x34c4e58993069a 0x19fc3ec86f90fce) (w 0x2414492891d166a 0x362c27c895b035a 0x5bc783810702de 0x24220b7c645020e)) (q (w 0xa943078a5d0b8e 0xdb4460890b0d1a 0x148c292886517e6 0x23045fe8e6c835b) (w 0x6b44888c9711a6 0x5bc4698107121e 0x15440b7cd8b09f2 0x31346bd8e6c835b))) (q (q (w 0x24442b6875d0fae 0x6b447e890f1e12 0x13e40b786311e1a 0xa040fb416f9b16) (w 0x246a0d6c2250442 0x1544112c9211a52 0x3746224827854a 0x17b40568a9b0a0a)) (q (w 0x254c48a85c30492 0x278c6038a611236 0x205415288270c8e 0x1544481884b10fe) (w 0x141454b4827921a 0x1f3c37c82710952 0x198c15682ab0f9a 0x205449085cf044a)))) (q (q (q (w 0x246c2a8890310fe 0xd0c53182cc844b 0x894323887193c6 0xbac06981cd16b6) (w 0x231c1b582af143e 0x8964868551104e 0x15fe347857f0d15 0x364732870d05c9)) (q (w 0x2362413c1d305ea 0x2ffa112c16f044a 0x2fdc607495b854a 0x121a50bc9b513ae) (w 0x285c3b78d311c66 0x1a0c30086bd0e92 0x38d4643867f177a 0x212c43f881504e6))) (q (q (w 0x127250bc7211206 0x19fc3ec8a618ea6 0x246c06085f5157b 0x231c50b89211d2a) (w 0x236472a890d12b6 0x15440b782251246 0x44a0b7c16f121a 0x15446b142258966)) (q (w 0xe4250bc8ed1196 0x345c1784b1b9bde 0xabc70682eb0a82 0x1a8c50b4b398cb6) (w 0x2dfe2a8895a942f 0x2dfc5d7cea11191 0xe2a50bc107142e 0xc9c0cc83910506)))))) (q (q (q (q (q (w 0x275c5808665112e 0x39b43ec87d70df2 0x243c460890b0b9e 0x13e463b8a171222) (w 0x146459c81070a36 0x36b250bcd8b0a3a 0x34643b84bf38ace 0x2ffe0a48a9297fb)) (q (w 0x2d7a607c42902c5 0x62429a4c458796 0x14941bb868e8313 0x2d8e1e68b62990f) (w 0x91a15bc2b705d5 0xdc41794c979972 0x185c0078c5905aa 0xdc64c583d085e7))) (q (q (w 0x182190c4cf0641 0x99453c4cb98296 0x1a72132c20d0396 0x287448e4d198552) (w 0xaa41538cf0943b 0x33c63a986c30936 0x19ba3afc75f1755 0xccc5c384e71bee)) (q (w 0xfd25d5c3650c86 0xd7c4e58bf31752 0x1914158832f059e 0x2c041a6899a97e7) (w 0x266e0a5889f127a 0xc740e9834d0d09 0x266c669820d116a 0x394c4648b35105a)))) (q (q (q (w 0xcbc1678bb1124a 0x1914324816f0562 0x50c6eb4685820e 0x198c25483bf0fca) (w 0x176472687cd0cce 0x1dbc3e689eb0cc6 0x26d43a986a912be 0x1a1424e874f0eaa)) (q (w 0x3045d881b905fe 0x5bc158832f059e 0x41c1ae86450c92 0x1a162e78a848bb3) (w 0x8323f2c90b121e 0x34418e805d19a6 0x176419b835f17e6 0x3040838bb10fca))) (q (q (w 0x5bc158832f059e 0x97a02ec6450c92 0x19645d283890436 0x2ec4197805d06ca) (w 0x176324816f0c8a 0x1962068cbe10419 0xc8475245d98c6e 0x23b478089188643)) (q (w 0x2e0c4888907123e 0x230c2e288c48fcb 0x100c1d28ad0905b 0x137c6a384d8874b) (w 0x264c41189ca9337 0x238464788fe950b 0x3b844874be19202 0x100c220849097e7))))) (q (q (q (q (w 0x3b4c1914d1f880a 0x351e0f282229a53 0x19be321866f170d 0x203442188770d7d) (w 0x2c9e59386629ac7 0x17a603380650bd1 0x303a6bdccd71b15 0x1fa607c085010e)) (q (w 0x303c0988eb51b1a 0x18ce319890e981f 0x2ebe4658baf1181 0x362e4888d6911d9) (w 0x1f543dd8ef707b9 0x10a46d384e1078a 0x226a1eeceb10ace 0x2ea26c6c89704e6))) (q (q (w 0x259c6d38eb1065e 0x37860a582ce9b5b 0xc4423585490332 0x31dc21384db1302) (w 0xaf46d6836306c2 0x2f644b38da71d62 0x131c1ee454980ba 0x131e12d8bcd1752)) (q (w 0x170c2f58a411b15 0x362e1a68e9f1dde 0x362c31d856907b9 0x131c1b1836118ee) (w 0x138412d8335179a 0x1745ec85490c66 0xb3c0e28cb887bb 0xac45d8832f0392)))) (q (q (q (w 0xf7602e898507ba 0xf761ee85a31471 0xe3c15b828105e1 0xa0632d835f0a82) (w 0x31da112c1990449 0x146428e8b87174a 0xe32263c05d07ba 0x138c12d8c770536)) (q (w 0x1474263853f09c2 0xe3602e83dd0a32 0x41c1eecf0711a5 0x1741c68107942e) (w 0x8cc5128080871b 0x1362119c967047a 0x303a11ec2330746 0x15642d643a38a3a))) (q (q (w 0x14fe6c6889e898f 0x8340cc814b0645 0x2e9412f8391059e 0xac42a4cbb1065e) (w 0x1741c684af13e6 0x37b2083c05d020e 0x20da1c6c06909c2 0x191408346338b3a)) (q (w 0x17428d8d7a820f 0x11d42c84107820e 0x11b42c648378b1e 0x20842c64a1788e2) (w 0x24fc18d4bcd8b22 0x1dac2f78d888637 0x21a43ca80170f56 0x1eae2b285630a9e))))))) (q (q (q (q (q (q (w 0x13a449f823b0641 0xc86273833d12a6 0xec01a84650801 0x31de4b384d716a6) (w 0x165443c81af1d71 0x6bc75c8dd09973 0x241a0f6c58f03da 0x186c0134c499892)) (q (w 0x2afe1ea8abe9af7 0x1eac01d84651b8d 0x18ec4b384d716a6 0x41c2b085650ac6) (w 0x2bfc5b7801696a7 0x21e4305800d1dfe 0x385c43c4d8987b6 0x178c305800c9b17))) (q (q (w 0xc742268d129b5b 0x8cc59b812d09aa 0x190465c861b047a 0x41c6e48e510782) (w 0x1634147861a847b 0x3c6c44b378b22 0x3401d8d8a9a27 0x3ad460787ff001e)) (q (w 0xec01a8d069bd7 0x15943d58c17186e 0x20a61bc63b0ac6 0x259c3048da70bc6) (w 0x125411a84d68bc7 0x239211ac089010e 0xc845ff4d079876 0x190c5c3432197a6)))) (q (q (q (w 0x385e7498d889bef 0xec3f180810b22 0x37b41988ba90072 0x37dc4b381071b4e) (w 0x2e9a71ac4d90262 0x8ce1198a250662 0x39741198dc912f9 0x41c26c81311c6a)) (q (w 0x1f8c70b8d8a8467 0x12540838e810076 0x41c6078dad0663 0x1f8e1198df712ce) (w 0x259c24983db0479 0x178411984950c6e 0x338211ecdf70fc6 0x7b60f6861b0516))) (q (q (w 0x1f8c728823d0b2e 0x41c119863f092a 0x166463b423392ce 0x15942b08b530f56) (w 0x259c083863b0ac6 0xcd46bf8594847b 0x10642368adf0b32 0x124e0448471142e)) (q (w 0x23844738acb11c9 0x11ac23385948fc7 0x8dc0358467889a 0xf0419781b1063a) (w 0xf066fb85e11b92 0x289647f8e41122d 0x165c41b8b431761 0x124c26d812d0782))))) (q (q (q (q (w 0x8cc2f182351ca2 0x8ce0838967047a 0x8d632189d90cdd 0x37ac3ff85971a25) (w 0x8d475a8c0f17fe 0x25f21e0c233020e 0x394424a84938562 0xf0408382351d6a)) (q (w 0xaf40f681068bc7 0xc74145861a83db 0x165c1ed832f1972 0x178c00a82bd03da) (w 0x41c11a8eb50782 0xf0661b810683db 0x305c2f1c3d9126d 0xf040838e8d1ca2))) (q (q (w 0x2d4e19781b0926f 0x1664150832f0711 0xc8449b8b53106e 0x8cc0a481ed0112) (w 0x41c11a8eb50782 0x2f341d3803a83db 0x8ce26b84d90262 0x8d601c803b0b21)) (q (w 0x137c18d83a7166d 0x378c119831709d2 0x378a119c235092a 0x165218dc497057e) (w 0xe9c6bd8291051a 0xc5c26f81db1ca2 0x8cc3218de316e2 0x76c72842338636)))) (q (q (q (w 0x8ce18d8233092a 0x19e4191812d127d 0xaf46e084cb0486 0x16ac6398680862f) (w 0xc862f785c50aa6 0x208a265c2910c35 0xc5c265858f06c6 0x41c11982bd1c96)) (q (w 0x21e25a9c1ed0c86 0x2d4c2cb83db06c6 0xaf472583170996 0x41c18d8233002a) (w 0x1eaa119c64303da 0x2b0401a803b0802 0x8f427380290922 0x8cc2b085650ac6))) (q (q (w 0x139c5604317820e 0x8cc2b0823d0f56 0x8ce08383170b2e 0x2f3441189790b1d) (w 0x125424b8234862f 0x2fc03f8d888997 0x2ffc27b8ddf02ae 0x137c26c843d0852)) (q (w 0x41c2cb823303da 0x369c5ff894a817f 0x4c409983191b12 0x165c11981ed017e) (w 0x1fc19840bf820e 0x8cc05f8495092e 0x125424b8e50817f 0xc5c05f8e5c8633)))))) (q (q (q (q (q (w 0x7b4083836306c2 0x2fc1b18e6a817f 0x3b6456040bf83da 0xf0411e81330663) (w 0x8cc05f863b0ac2 0x108c04140bf820e 0x8ce746831b1bc6 0x2f4c2138bff09ad)) (q (w 0x4cc49b423d820e 0x3a34119823d09be 0x9a119c1ed017e 0x11c450b823d88da) (w 0x7b4083835f0466 0xc8a0f6c0bf0112 0x254c19e8233846e 0x2b7a18dc2bd09ce))) (q (q (w 0x1a5a1e0c47108da 0xc6a211c3b90aa6 0xaf46f18df7099a 0x18244c0431b83da) (w 0x1a0c2818c4888db 0x198c3e389af0d02 0x163e7388e890f42 0x2ec2236c42708d9)) (q (w 0x1eae08388370352 0x36cc26a84cd08cd 0x71c0d481ab0646 0x3aa42f0832f1762) (w 0xc6c249846d0f56 0x41c0f68015057a 0x2f1c5db41ed817e 0x1584044833d14f2)))) (q (q (q (w 0x4cc26f8967087a 0x41c2b285630106 0xc6e05f81ed0c76 0x13dc123815914f1) (w 0x137c21e831b0292 0x1584041813312ce 0x7b431d85630aca 0x2fe08380bf0112)) (q (w 0x259a0acc363062d 0x2f620f6c1330662 0x182c3ea431b8c86 0x3ad411a8429001e) (w 0xd8c1d14331862e 0x41c265838d0662 0x1daa198c0bf0636 0x125c00b87ad16de))) (q (q (w 0xcc42cb8493092a 0xcc605f831b020e 0x56419ecc0f1b59 0x41c05f831b0662) (w 0xc6c1b1833c82b3 0xcf608380bf0662 0xcf4006860b10f1 0x540ac859707b6)) (q (w 0x56608383310022 0xcc647385ef11c9 0x56408383190925 0xcf66cb8d068633) (w 0x2cdc32b84af07b5 0xd8c30d8cb8871b 0xaf400a8011010a 0xe8c5d2800c8747))))) (q (q (q (q (w 0x18dc1c6859707b6 0x56418c80150926 0x135a0acc0bf020e 0x18247378e8d04b6) (w 0x11a18cc46d084e 0x197c257840513e6 0xec42c6846b078a 0x1384099808307b2)) (q (w 0x41c50b84d709be 0x11c411e438d9d1a 0x4cc75a84df06be 0x178400285e31ca2) (w 0x22418d8e8d071a 0x41c05f81590632 0xaf43228e4a847b 0x3ea1c6c107047a))) (q (q (w 0xcd411940fb8832 0xaf4270825b099a 0x6ac0e38db28747 0x17841d180fb1762) (w 0x541c685d91d52 0x56418c831b047a 0x2ec207dc107017e 0x8f6041815984ca)) (q (w 0x37442cb8b6f1dfd 0x1fc00b87ad0c36 0x276411e81ed0102 0x15942b1863b0c6a) (w 0xc6c08380fb0ac2 0x323c47640bf817e 0x7b664b832481f7 0xe8211ec41d09b9)))) (q (q (q (w 0x11dc2c642658892 0x120c578431988e6 0xcbc10683228637 0x18dc08389d91762) (w 0x2fc24984d30c7e 0x91e12b8246871b 0x21403f82bf03d9 0x2c046c18c8e8743)) (q (w 0x1ebc00b876b0ece 0x5642b2856310d2 0x28e42cb8049044a 0x13e428c828113b2) (w 0xe342b28635017e 0x27640f94159820e 0x209423984770b26 0x159431a80bf0a5a))) (q (q (w 0x8960ac8107071a 0x10ec1998bc714f1 0x4cc0f6834d0b1e 0x18f405f8825102e) (w 0xe342b085650ac6 0x41c112859702b2 0x3a4409981ec82b3 0x18f40ac835f1d5e)) (q (w 0xe342b085650ac6 0x60c1d04159820e 0x15942b081590262 0x41c05f838d0ac6) (w 0x5661ba8ddc817f 0x1dac0c284b50215 0x273c29a80c11aae 0x1be43ba849d1602))))))))) (q (q (q (q (q (q (q (q (w 0x2cec3e687d10ea6 0x5c01a877715fe 0xbcc355800d0016 0x30ac27c85231bf2) (w 0x1a346ee8bc510ea 0x41c1b28bab19ae 0x42e05f8c87017e 0x8d42c985610c35)) (q (w 0x7b601d80390102 0x1f12112c60b0b81 0x99400242359bfa 0xe9c5e64005820e) (w 0x2dbc4724265942e 0x7a470842818bde 0xdd62928d5c85e7 0x28321c6c36b0729))) (q (q (w 0x149400743958a46 0x172449043a18a46 0xc6c49043a3922a 0xf1647489031236) (w 0x19e21edc18f070d 0xdb46db443f887e 0x241456388ea88cf 0x275c5a88663123a)) (q (w 0xf12236c7b70f7a 0xf16738846d0c96 0x1a42236c36f10b1 0x75a249c36d0c1e) (w 0x17b44a68627049e 0x132e1ea83b083af 0x4d2219c4330a65 0x19e033841d00fe)))) (q (q (q (w 0x243a09ac1e50e25 0x16c6e6441d9432 0x134e65088b4899b 0xcee4a984c90675) (w 0x7344b68b73118d 0x1e14254894d01a6 0xf3c43f88150eba 0x17b42ac8789079a)) (q (w 0x22e44ce8f148993 0x6f457144f791a6 0x36c75f8a970ba6 0x25320dec3cd01ba) (w 0x2e222c7c99d1dda 0x2c3c44e45d98b8a 0x182e762864a8bc7 0x186e0af80f11409))) (q (q (w 0xccc19d8cf512e9 0xf3427b433b86da 0xd0c5ba44f791a6 0x2a5a32bc36d13c6) (w 0xa9415588c1030e 0x1fb427b8a9b055a 0x24b41bc41878d52 0x13de1b685250a46)) (q (w 0x9b427c8657030d 0x34c27b833b1706 0xc5424e41879ab6 0x230c4ce8bf7037a) (w 0x2e0c0c388ff1212 0x26d44e987bd12d6 0xefc2538c8d0f6e 0x34c27b87bf0eea))))) (q (q (q (q (w 0x192c3da86a90952 0x61e6ad84f904da 0x61c18acedf11ad 0x12a4069833b09ee) (w 0x192c3db87b50d52 0x61e27c8d5b1706 0x13de487858f1191 0x253427b81cd16e5)) (q (w 0x275c59d890f0ab2 0x13de06989b513a6 0x275c50f8b3b0f4d 0x2cec487458f81a6) (w 0xefc27b858f0ab2 0x1aa43ba84a9094e 0x1ed43df89d712d6 0xefe32587b70f7a))) (q (q (w 0x3c41e7815f1815 0x127425484a70a6a 0x1efc4da86a90eea 0x242432587b70f6a) (w 0xefe1df884311fe 0x2674254861b0a69 0x1aa43ba8143093a 0x1efc4fa89b512d6)) (q (w 0x192c3db87bd0f6a 0x244c48e890b0ab2 0x61c1df88471202 0x356c1b6826d09f2) (w 0x2cec4eb84c8830f 0xcec48a89211236 0x356c0c3890d02de 0x41a0c3c36d09f2)))) (q (q (q (w 0x61e5c681871ab6 0x186a136c2a50ad9 0x3234299853508a6 0x50c24e84a70952) (w 0x27d44da86a90eea 0xcee3db87b50f7e 0x18a1dfc02f0d9d 0xe84264c00b001a)) (q (w 0x10aa27bc5250a46 0x10ae00b800b001a 0x185c69a84f715fe 0x341d0800b0076) (w 0x61c5c285230a4a 0x6f42fb8ba28b1f 0x1edc4da855117ee 0x24d432587bd12d6))) (q (q (w 0x36c1e783cd01ba 0x13de0c384f6837b 0x129c29a81410379 0x1aa43ba849d0952) (w 0x1edc3da87bf136a 0x308420041bd8c96 0xac0de80168c37 0x34005808b0032)) (q (w 0x7ac16a41bd90ca 0x13e45c2858f037a 0x61c1d0800b0d56 0x186a0dec5250a46) (w 0x3bfc1d987750b2e 0x2cec5b7892f0fa2 0x5c3bb84f715fe 0xec0de81071a6a)))))) (q (q (q (q (q (w 0x2c355800d006a 0x14940c383a10c2e 0x387a0c3c4f90a46 0x1c1c14c41bd88ca) (w 0x67431381fb049e 0x1ef45a88c5b0b8a 0xdb4347419d8c96 0x354a1d0c18703d7)) (q (w 0x141467544f78aa6 0x275c7728bf28a47 0x149632587b50f6e 0x163e48b85590c15) (w 0x148c3608a970f81 0xaa415386f919e2 0xe8c5448a5d0f9a 0x156443f884b102a))) (q (q (w 0x2332305c921122a 0x361c1fe461b991e 0xff65368465037a 0x3bfc3bb8aa3002d) (w 0x195e355800f001a 0x294a383c3b911d1 0x2c32b47678772 0x186e30d88d48caf)) (q (w 0x1dae019802f0011 0x1e9e4688d9b117d 0x1af434a80db1a59 0xdbc00784c88f57) (w 0xe840c3868f141a 0x1ebe0ec8ba28993 0x1e9e47e85590f4d 0x1b9c2e281d718b5)))) (q (q (q (w 0x253429181d91262 0x1ed4354896b133a 0x2d442f68c930ab2 0x1f020ebc64b0f7a) (w 0x141436047c1879e 0xf4478784a70be6 0xc34e872d0e8e 0xab415583b70d32)) (q (w 0x202473b8aaf191e 0x27e4484883f10e6 0x75c3bb40038f1e 0x34005800f1442) (w 0x1cb616a88650d56 0xe47e800311a5 0x75c41682710339 0x1edc2f6894d0f4e))) (q (q (w 0x1ef44b58b831442 0x18fc438419d8c96 0x24d404f8cf31982 0xff42f58b630b02) (w 0x21dc4068a670d16 0x22bc52c88c319ae 0x2394347834d128e 0x235462282a50a46)) (q (w 0xc0ce88ff1186 0x1ce43db8079097a 0x1cb422787b50d52 0x5bc32587bd12d6) (w 0x29645c185a119ae 0xe1d084c9030e 0x27e5c183151499 0x296466b816f0006))))) (q (q (q (q (w 0xc7a001c1870992 0x1f120cec13106ee 0x2bfa0ebc6350aca 0xcbc1588611033a) (w 0xc560c383a116fa 0x32ba1fece391a95 0x1ac434e87ab01b6 0xa941fe44c98d6a)) (q (w 0x232418a83fd91b6 0xc560c38a590006 0x674007800d0855 0x3ad4308832f0562) (w 0xc1d0836516fa 0xc520cec315030e 0x154c52e442b968e 0x235c15289131ce2))) (q (q (w 0xc0ce842b118a 0x347c1e2419d862a 0x12ec02385890b16 0xabc7028ee905d6) (w 0x1bc430885eb06d6 0x61c52c819c808f 0xc560c3868e833b 0x163c48743c586ca)) (q (w 0x230c15288d48857 0x192c3db8a9b1516 0x6a40fb458b9706 0x162c215458f9566) (w 0x6760ce83c50006 0x6722c5ce59122d 0x1f3a0cec18714b2 0x13dc46345a184e2)))) (q (q (q (w 0x248448a891b0b8e 0x184402384f289ef 0x5bc46c84f70de2 0x61c001819d078a) (w 0xecc5a740038742 0x1c8c00140478f76 0x15841bd8858833b 0x11b21bdcbad0c0e)) (q (w 0x61c5d686070ac2 0x1f82236c0030742 0x2d1c46b44f7854a 0x1eba396c8db0e47) (w 0x67429247a78bee 0x2d1c76f4525878a 0x2fcc39685250aa2 0xf1432587b713ae))) (q (q (w 0x2402236c46d033a 0x3872292c905168e 0x2e8c1e381cd008e 0x1ef44b58aff083a) (w 0x75471340478c96 0x57449885511746 0x333c21b86b30d62 0x3b1c33386630652)) (q (w 0x1f04023849b1902 0x2d8c4e9872d0a4a 0x1dd43da86a9136a 0x25ac5f9876b0f7e) (w 0x192c3db89d70f7a 0xdec1b586930bd6 0xc1d0818708da 0xb9a023c19d078a))))))) (q (q (q (q (q (q (w 0x1a540ec834f01b6 0xa944c78b630f56 0x11c0c38bf8833b 0x2d940b740478006) (w 0x61c00183c5008e 0x52454982388007 0x5be36484aa808f 0x330400580670859)) (q (w 0xc5a033c00b1336 0x19c32b863b0b2e 0x1a2c007800d0bd6 0x41c1d08187141a) (w 0xdd418a80030216 0xc0c3810716ca 0xc28d81ea8007 0x7561fe88c8830f))) (q (q (w 0x32f20eccc4b0005 0x5ec734863712e6 0x146c34784e31b62 0x25cc1d6417b8006) (w 0x34545708d4909b6 0x146c1ca81d90016 0xc2718d21030e 0xc44570417b82f6)) (q (w 0x11c426b8e570c6e 0x146c34784e31a42 0x7642cf43118006 0x5ee001851b02f6) (w 0x2bfc72f837703a9 0x146c1ca868b0d1e 0x296421541d58006 0x754001851b03b2)))) (q (q (q (w 0x1dda0bdc18702f6 0x756007800b001a 0xc56001851b14b1 0x146c007800d00cd) (w 0x198453b40678006 0xa9464a417b82f6 0x61c1ba84f2862f 0x89c263437b82f6)) (q (w 0x146c188859e8743 0x2362188c3950006 0x24342ac81d91aa6 0x245418889210b8e) (w 0x231c0bd837b072a 0xc28d8a5902f6 0x1c720bdc17b1236 0x370433b4311801e))) (q (q (w 0x3bec734437b92a2 0xc2718d211b62 0x46c2d88e12875b 0x2c1a2863719e6) (w 0x61c347837b075a 0xc28d8d2109c6 0x46c5bc868e8237 0xc2a08dc0030a36)) (q (w 0x1a54039811f0462 0x32142ea86fd033a 0x1aa42ad855d18fa 0x275c36e896b0e16) (w 0x1edc3de87b514b6 0x22c00c802b054a 0x3443282d50c96 0xd343758dbb0016))))) (q (q (q (q (w 0x1a3c5c68ce50bd6 0xc5408d85a70d16 0xc28d8b6503b2 0x3394188402b82f6) (w 0xac001851b0926 0xc28d8bf902f6 0x173c056402b82f6 0x246c43f884b102a)) (q (w 0x15fc0bd4073921a 0xae01580030a36 0x18fc4ec89850469 0x19c005800d1a2a) (w 0x119c095810b06ea 0x146c3458107072a 0x248a001c02b0006 0xae62d855315ba))) (q (q (w 0x245432589b11089 0x36bc46e40679232 0x316c0dc86470d8e 0x295a08dc8cb1232) (w 0x21140bdc2b112d2 0x1ed44da89af0236 0xc27c864b0f6e 0x33bc13787088237)) (q (w 0x1894100824f08a2 0x2d442ba888512fe 0x1f6c75b877d0f1e 0x17144df87d90fae) (w 0x17bc57a8c990aa6 0x12a416e8a5a830f 0x1ed44d786830d52 0x247c46284f90c96)))) (q (q (q (w 0x46c48985530006 0x245c0c3891c8237 0xc25e811b124a 0x67c5fa411b89f2) (w 0x15d423e83b719de 0x17142a986251932 0x1f6c5a887d90efa 0x1f5c3c7897f110a)) (q (w 0x240c67f85ef15ea 0x231c4258815097a 0x13e457a87d70aa6 0x245400189231236) (w 0x46e08d89211b1e 0x8e20c3c5ef1109 0x320c467419d9de6 0x27020ecc83910d6))) (q (q (w 0x19cc532823989d6 0x5144a4426f8c8e 0x11dc2a5430b814a 0x1fa429a431188d6) (w 0x1efc35487751a0a 0x241c491864b0f6a 0x14cc1d98d0c862b 0x1aa43ba849b1a4a)) (q (w 0x1edc3da87bf136a 0xdee252869686eb 0x3841cac18f1765 0x2494028891e875b) (w 0x383c2f58dd4878b 0xa4c14e85cf129e 0x24942cd8223123e 0xecc500849a87fb)))))) (q (q (q (q (q (w 0x383c24483d70802 0x249419383fd03ce 0xeb452b82cf1c76 0xff62cd8045056a) (w 0x23ec2478bf10629 0x19041de84950802 0xf542b187c31c76 0x166c0f183fd0f2a)) (q (w 0x5fc1be4315808a 0x1ac0ca8109070e 0x37bc16581c90426 0x11431f82b11c52) (w 0x164414781e9062a 0x1e542b183d50b1a 0x1142cd81e307fa 0xc565a3891e8213))) (q (q (w 0x248c323837d924a 0x240a084c1090c8a 0xff6463890d0c16 0xf7c215c01301d9) (w 0xc2948690885b 0x7140f0822088a3 0x124e01b846d81da 0x295c28dc0091ce5)) (q (w 0x5fc0c7838a8aff 0xacc0d680ed0582 0x28e42bf82b5055e 0x27a160c0d3008a) (w 0xf1c160409f98b6 0x224042842c8583 0x388c035442d83ee 0x654220857f9bde)))) (q (q (q (w 0x1145e784050806 0x88c41183868b3f 0x16c60448085053a 0x88c1c382e903ed) (w 0x18dc1d842e98b62 0x38c1578e911c76 0x295c26f84ee8c17 0x3b40ad82b50172)) (q (w 0x21c234860b1c5a 0x40425883f30922 0x4c68080ec87e7 0x6f41f984010786) (w 0x12c40228def00d6 0x7140e480ff0202 0x39344f589108787 0x1aa425487e7189a))) (q (q (w 0x192c3db87b513f2 0x295c1f9c35d1ce6 0x12c425a80d3056a 0x38a2248c1b901fe) (w 0x5fc1ed821b0582 0x295c74a863f01da 0xdc07f80450686 0x34c1f981c50922)) (q (w 0x12460dc84b1096a 0x389452b81b907e5 0xb041e1460b8c7a 0x3b40bf83db0436) (w 0x37bc52b8e95056a 0x182c0dc849107e6 0x34c25a84b101fe 0x1aa433387e68583))))) (q (q (q (q (w 0x192c3db87b513ae 0xc9c1a1835d1ce6 0x12d406982c10596 0x1a3a160c0ff0962) (w 0xf0e0fb80111026 0xdcc1e986371c51 0xabc0f082f11d22 0xdfc1e180e501c6)) (q (w 0x1145598221053a 0x3fc7128def0582 0x215477b8e0283c3 0x23470080370c6e) (w 0x38941b580e306e6 0xa942a88a5c8443 0x246c2e789208787 0x241468288f88923))) (q (q (w 0x1ed44eb86a90cce 0x12441e1460b8f6e 0x326c49088d9118e 0xfc4110860b0c96) (w 0x12c406981e107ee 0xb0400184b501fe 0x37bc1978343064e 0x246c028892083c3)) (q (w 0x6e4305864b1936 0x34c193834303c2 0xb0400184b1096a 0x106c63a847880a3) (w 0x24320f0c8810c1a 0xff4331891b0b42 0x7847228e7114ee 0x18d40ad806b0912)))) (q (q (q (w 0xad452b82cf09de 0xdac0768c591c5a 0xe2c14e836506de 0x6e477180030722) (w 0xdd20adc2cb0392 0x241447c864b09f6 0x360c68241e19242 0x23dc486890313d6)) (q (w 0x1440ad42219236 0x12d425880ff0202 0x84c1c840518582 0x23d4682890082b7) (w 0x23dc68289028583 0x1f3437c82c1168e 0x192c49043758cce 0x13741e1c60b06ea))) (q (q (w 0xff6536832701a6 0x316431a815b106d 0xff416585b1059e 0xeb405c80b514ae) (w 0xef42238037056a 0x78c08084b1096a 0x3fc028859b008a 0xff62448400816b)) (q (w 0x84c2c8441b87ae 0x1fc6ff838707aa 0x16c462c80e102fe 0x1140f181010596) (w 0x124607f80510b36 0xf5471484950785 0x34c070807f1bfe 0x79c14e82228b43)))))))) (q (q (q (q (q (q (w 0x11405a841a83cf 0x38ea05ac0510b36 0x84c2c886350c7a 0x2d46f78b1b0596) (w 0x3fc0808c5907ae 0x114028859b03ce 0xd0c2d08dee816b 0x2d40438491064e)) (q (w 0x12c4028859b03c6 0x1aa028c045096a 0x110405acdef1dba 0xf5406784050806) (w 0x5fc0c7807f179e 0x1140f1805101c2 0x284c07641018b36 0x1014065846b074a))) (q (q (w 0x40462c83d70b3e 0x144022859b03ce 0x1ac14f82e88203 0xba61fa83bd1bde) (w 0x3164076829d1a8d 0xfd4174840307a6 0x32c06780fd08da 0x11060808051008a)) (q (w 0x88c0e281e50859 0x404022829d1566 0xfca0f2c0510b3e 0x6e411183830d22) (w 0x38c52b81ad03ee 0x11d42498011056a 0x79462c8bed07a6 0x2f3c2cf819913e6)))) (q (q (q (w 0x14406980450882 0x29dc11041e58202 0x347433c865903c2 0x110c2228d9d063e) (w 0xeac1d3806b091e 0xb140e482c9058e 0xba40d684030372 0x5e40bf80d307ea)) (q (w 0x3940228087197e 0x63c5e780cf0202 0x2b6a110c05103ca 0x7940438221002a) (w 0x7960808051008a 0xe2c32583270c15 0x191c16642219ce6 0x71415982e98686))) (q (q (w 0xffc01485448707 0x149448143f3891e 0xdd419480728807 0x294c49088d90f96) (w 0x1a4c18f81b70bd6 0xb341c38635042e 0x714159801502ba 0xf0a039c3830442)) (q (w 0xa46ce8073064e 0x38b406983b314da 0xe0c00a818102fe 0x34143b68af680e7) (w 0x5762018ae911ee 0x11ec23284431b3a 0xe0c1f9807307fe 0x6042ce80d3002a))))) (q (q (q (q (w 0x572039c17f016a 0x111421c8d9d1b4a 0xffc23d848f0886 0x34c03983f5077a) (w 0x5fc05a80c10b3a 0x1f34331841c80e7 0x12743a78753131a 0x24f412285c10bd6)) (q (w 0x11342e189e30bc2 0x2d403480851c5a 0x192c49141b782fe 0x1e44f284ee842f) (w 0x58c4c184ee80f3 0x540db8b1d00f2 0xfbc1d583df074e 0x33c03983c707da))) (q (q (w 0x63c0c08bcf0182 0x21c04280e102fe 0x38b40808051008a 0xc16c407383ca) (w 0x39cc5f88c4280f3 0x126c595853a81c3 0x1edc4da8009078e 0x58e32587bf0eea)) (q (w 0x23dc27d89591a09 0x295c0b1c40302c6 0x6140cc80fd056a 0x114039811301da) (w 0x167403c805101a6 0x58a039c10103ca 0x2f3c74a81850332 0x1e402880d3008a)))) (q (q (q (w 0x1cc08081e50b3a 0xef41e983fe81db 0x23465a8e01016a 0x3840ae836b08f6) (w 0x1e402880d3008a 0x38c08081e50b3a 0x3f406780c100e6 0xf4c5ed408d81da)) (q (w 0x1ac1c383bd1c1a 0x2b241fa81c90436 0x3861a186470706 0x2c741b5851f1c01) (w 0xffc1e3851b01c7 0x2342ce810101a6 0x3b406780fd01c2 0x11402881e500e6))) (q (q (w 0x31641b380b482bb 0x39ca0b1c48d091e 0xecc07181b794a6 0x384046816302ba) (w 0x3b406080cf01fa 0x144022807301ca 0x14608081e50b3a 0x246c486894d1229)) (q (w 0x2360678e6080e7 0x1aa070c44b09e1 0x7dc1ff8ecf077a 0x19e2071c08908d2) (w 0xffc2448eeb0886 0x16744dc40ed877a 0x37147758b171566 0x7dc14782870112)))))) (q (q (q (q (q (w 0x7dc143826b008a 0xa7c7238ab30b36 0x72476782cd0c7a 0xd0c52480ed00d6) (w 0x2341c180630c8e 0x114028810f0196 0x3c14e8d408203 0x18c5ee818f07a6)) (q (w 0x14408780cb0706 0x2d54486415d808a 0x19c04f89231236 0x18cc10e8c330372) (w 0xdb4411836117e2 0xd0c524815d069a 0xa741ea83c70c8e 0x63c1e9800f14ea))) (q (q (w 0x2341c1806317ba 0x144022810f0196 0xb640e481ac82bb 0x58e001805d1b86) (w 0xf4c0078a7502ba 0x63c524810107aa 0x2341c1806317ba 0x114028810f0196)) (q (w 0x14a4001852c8203 0x5720f2c3d302bb 0x2acc6e7859b01c6 0x3b403581c9053e) (w 0xe0c031810103ca 0x23452483430c8e 0x63c022810f0196 0x32071c05117ba)))) (q (q (q (w 0x572076c1c503be 0x2f740c780451492 0x59464d410180a2 0xffc1d98a830c96) (w 0x11cc234859b0b3a 0x43c060810117da 0x4060718051008a 0x23dc24e84fb19b1)) (q (w 0x29240b2c40315d2 0x614022810f0182 0x2ed4071805117ba 0x72414f8ab283bf) (w 0x1014244806b03cb 0x234022859b07ae 0xe94714806a8443 0xe40e48e8d07a6))) (q (q (w 0x2341118ab30352 0x43c02e80790196 0x88402880451492 0x101c1d981b6848b) (w 0x91414f806b0912 0x77c001805d00f2 0x43c060808d1492 0x884071804500a2)) (q (w 0x135c6118cbe836f 0x5920efc05d00f2 0x3040d682c90cb2 0x77c0078a75030a) (w 0xec1ea83a9074e 0x4040db818f01da 0x32c524808d01c6 0x1445ee8045021e))))) (q (w 0x5962ce81648443 0xea41d381df0442 0x234524803b07aa 0x3b407181850182) (w 0x4045ee818f036e 0x144022810f0196 0x11b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2089179),(2,136904835817669),(3,945890769034245238156711174235),(4,8120746006),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,106663500726384),(12,106663500726277),(13,153941828894725),(17,115463853326510728799469599),(18,27985420365),(19,5050909321196418182810300444950690),(20,14832672962),(21,76775939639555651233628196),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,145140367032329),(35,76170997614364108760047802),(36,13423149193),(40,110512261243031),(44,15089778950057228369924),(45,15906611389),(46,136904634532059),(47,17114710203),(48,8633923006041897058458),(49,139101241360530),(51,76775940184534092132204638),(53,13691617436),(57,13208985778141923311654),(59,14942214005766452543494),(60,136355080093915),(61,1720444883556900943),(62,16711999689),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,106663500726289),(70,972888033786667161),(75,8781713157805590405283),(76,186929594531908),(77,134153035857993),(78,128658296529007),(79,70730646787499307484143652),(83,1270064574820999191),(86,18279075697313269410800808776943321092),(90,918838788930928796),(91,1139544861982818491),(93,8117553791813754970268),(95,139654688628923),(100,1243008891927830546),(104,128654538793125),(111,10256632915856673923090),(112,1067476271821963420),(113,1139529466470801561),(116,86871620378770),(117,837759151493054619),(125,13135225804746172276843),(131,16711991515),(132,76775312846607450509574270),(133,16711901371),(137,7969813182946242404488),(139,12618626911883964006422),(141,9150639025482987126908),(142,15121510078609214046209153087049875460),(147,144292685089085652270550895188233391587332),(149,140203505017057),(154,1148518522240229545),(161,1891580569482674205),(163,2535581008154745378435267364438020),(164,138553499295917),(165,10403119253),(169,134152365285533),(172,140203236221103),(173,846769649886732448),(174,123160269275294),(176,210015244001311),(177,344403975172678004147581644817917816307848),(178,623992207993947450951491387412),(181,106395802739648596984143880),(183,28790276118),(189,22819086523),(195,1630372891680661578),(196,1585320401456832537),(197,1297054836638056472),(198,1297089471455674396),(200,8302034753246343717017),(205,1008894837821505688),(206,8707921669112951423141),(214,70126183859670450447859848),(216,855787295844130979),(217,103915862737067),(218,71939794188730202393526444),(219,972891332455768217),(222,8560298168131683664008),(224,1315075283132653602),(225,71335294173751263377039523),(229,94569275629730),(231,1612349146650714147),(232,1612358492499599401),(234,1053955574180593770),(235,1040456320439091348),(236,63142751825628577742477202797143244804),(237,139104932946139),(238,10847144907794660253730),(240,623996741760945941936010756220),(241,1044962118485696648),(242,1044945626079764633),(243,1044962118888398984),(245,17114579119),(246,76775349875223930466484370),(249,819750800968704162),(250,1035923583082487970),(251,1035927981531652258),(258,139104060407995),(259,193137688850243785514731831302),(262,11476992165),(264,1333096278779002897),(267,206725233705086),(274,8671010170415783207082),(281,6936818042713255731354),(282,9002812841073782751378),(284,139103322218685),(286,8117553796213076680858),(287,1058459173606678686),(291,1053939631262097570),(293,1342104578082299938),(301,123709890977964),(303,97318457376933),(306,8560329705973593170078),(310,229256563482679),(311,139104932954337),(312,1914091971288031279),(313,69827377897575),(317,140203505017015),(320,8633977016248922153071),(332,1369121227842879528),(336,97318457409704),(347,104466155495590),(352,1540354232493670422),(357,12617810068),(362,927841590474686518),(368,7748648061243099940566988172492855),(372,16980000932),(376,927845989125308574),(377,8560329705972250853545),(384,115759259423086409079865403),(388,11585127268431583174682),(389,12629004750034642023317240070635831300),(392,1076484020496883872),(393,102266125508775),(394,139646433468537),(395,231454378778679),(396,1044962122311393487),(397,4612194985665668849737),(400,572019282264277054),(406,22971841336687916407193604),(408,1053952272491208776),(410,13691756731),(411,12550856861),(413,1697925785505742894),(414,13135135732753557717028),(418,139104597401825),(419,139104597401820),(427,7646782895129759473395760938139652),(428,1720444884227645487),(430,1144052859254079584),(440,846849518089057872596246782021),(441,134152700854420),(444,140203705950383),(445,9371846778646407430164),(446,139654889193593),(449,16979927203),(454,9408875406123158798486),(458,7416352313389708656788),(461,12027736557651680100423),(462,3652793136153727483908),(463,15680173856103229587523),(464,13356212885382383886439),(465,1135043461243666541),(470,7416352313389708640403),(471,188026622582875),(474,209463475421209),(479,193134968324319696343904960528),(480,1040445327000658083),(482,9372080965826694840356),(484,188022797180995),(488,12027736546106405347394),(493,855787295105867929),(494,1144052859253768250),(497,12986944728737325310021),(506,106663500767381),(508,12618410716013783662650),(510,70125335413043445706031240),(513,138555109933152),(525,70126220865768382243831944),(526,13209003790334295916614),(529,59380809146388),(533,107214598815895),(537,1585320401457225797),(541,139104932954331),(543,9335151500566149554364),(552,9408911457462313795742),(555,210015244394575),(558,68623971425746554798507029469933469702),(561,22952140879),(563,140203236507823),(575,1585320401457225801),(578,12396644407632502292552),(579,12396716465226540220488),(588,14631461027),(594,139651399532613),(598,16711999657),(610,1071986469458731210),(611,13355938164705535516714),(612,255943100144931872227920659304212844381813296657907716),(613,69823804956933137469309123),(614,9003078582589929660564),(617,138549740281896),(631,138553499295962),(633,1117005968963780728),(635,66527366176823),(643,9003047036501145976984),(645,188023401308239),(657,188022998360095),(659,139653010940122),(661,134156190892195),(664,4685968444563615367218),(671,1135033560136146968),(676,9187577550724044046504),(687,231454378844210),(693,12618608874397388030046),(694,27985420338),(703,112161528709268),(709,108208159068432950658654246),(711,4706088541220496656489365472862361),(724,90069069184355891866329122),(728,8560136023149787742344),(729,5172640918833043056620468260135066),(731,1585336894333083728),(741,23891632205),(746,208915598811213),(747,13577366650331427348521),(748,508965588342218802),(752,16913375466),(753,74959009166791254198411319),(755,1067481769648562348),(756,16913375389),(766,9297996782744386895935),(770,195720317820963),(778,1486240109874995269),(779,113261375971486),(781,13135135732757651398714),(815,136904768757913),(821,1004363196956164169),(823,1139547607674609832),(830,76170812710020874918305886),(834,8389533716),(842,14351864145614343290884),(844,14499438098204019703812),(845,1769969080590188548),(846,14647012050793696116740),(847,14794631044877875544068),(848,15089787958356128956422),(849,16711950537),(850,4746653350754696119255524291960926),(851,202866405654608),(852,3383639),(853,1008919577906888800),(855,3318025),(856,14315015698961427202052),(857,14499483139698522718212),(858,14610163604140780027908),(859,14794640053176776130566),(860,14942204997467551956996),(861,28454961202),(862,14351918195407746891782),(863,1582216129875072045039775274549252),(864,14610172612439680614406),(865,28253634610),(866,28723396658),(867,16376094884),(868,3514711),(871,1582161660512826952449269436645382),(872,3449113),(873,6308806676),(874,3547417),(875,3186971),(877,3383643),(878,3416379),(881,7140254965627992685163593399992324),(882,3350817),(883,3219749),(884,188180185631299740482142339076),(885,8670969634170376544442),(886,3252519),(887,9003078564447652118680),(888,140203706269879),(889,15200369340858342080520),(891,3449129),(892,3449175),(894,3186987),(895,38387453497865136886964274),(899,136352864600133),(901,3383607),(903,3449143),(905,140200014921894),(908,3383611),(909,3416411),(911,544987235716882457),(912,8523669583),(913,102262970982458),(914,121506236637330),(915,3219787),(916,3318091),(917,3187015),(918,138550948339770),(919,3252551),(923,134152364466197),(924,3481929),(925,3514697),(927,3187019),(928,981891382267494490),(930,873800593164091450),(936,231453506150425),(937,3449173),(939,6577225778),(940,2793753),(941,11437553315291949621286),(943,572015983461122070),(945,139104127631525),(946,1035934577795940454),(947,8120770580),(949,991239),(950,2892119),(953,34156139337734041719144480),(954,3514721),(957,69825498497086),(958,3449189),(959,1603343596327903268),(961,1927017100693637863179502787624964),(963,71939794188730202729169068),(964,495452590437023814),(966,2974053),(967,3416427),(969,3481963),(971,68726725369929),(976,9298212978621143834748),(977,1116999371088609400),(979,1612350795918270511),(980,1144016568322940986),(982,1135013769598091388),(984,59152836567704570843141095777907113990),(985,1071985919098699949),(988,207266465407038),(992,188023401357391),(993,1121530463137636505),(994,1098976176888889492),(996,1540300898462031945),(1001,3137905),(1007,28186746988),(1008,8121016370),(1009,14094366437785627254856),(1010,9371999958216128135294),(1013,16980582616),(1015,1751954682080706564),(1017,8389599292),(1019,7047376899518871273608),(1021,1004406083547381919),(1023,1062978720179380399),(1025,8781708649254872268968),(1027,1098981674715512980),(1029,8634112177563251892320),(1031,1071984270166769859),(1037,1630372891680661546),(1039,115463853326510728799469615),(1040,131405465313438),(1041,113262516822174),(1042,139653010940079),(1043,170159960895143976393724677299467343413252),(1044,1720444882952609847),(1045,15704498285),(1046,128655075156022),(1047,195720318378052),(1048,67705454150023187836395575),(1049,10000212036),(1051,1044962122311262374),(1053,13135225823437870047300),(1054,918838790138970266),(1056,13355951675504417628234),(1058,14094366416893698367582),(1060,1035928530884771999),(1062,1612358492768493606),(1063,554662427121286466494000283794),(1064,115459278781731209726378008),(1070,10403119255),(1072,900819989421760566),(1074,1035941175671111782),(1078,981897980142665818),(1086,1612358492768493638),(1088,8670987650768714547362),(1090,1630365194897940554),(1092,569483248557709473859642834972),(1093,819747501359702073),(1171,8523301092793580413097),(1172,139101912580260),(1173,66527030607922),(1176,14462598659850004201478),(1177,1582191371073917402547305542893572),(1178,2089281327771555914135819929124868),(1180,123158724870213),(1181,1720444884026351671),(1182,12752216218),(1183,139104127639708),(1184,3137657),(1185,2809977),(1186,3088695),(1189,1062978719374139562),(1190,1612350796187099174),(1193,139103053766828),(1194,6912983113),(1195,12655038424156780027926),(1196,188572754493472),(1197,572011035054530615),(1198,11437260579666835947545),(1199,3481957),(1200,59380205125682),(1201,195720318304323),(1202,846779546229530778),(1204,2785429),(1205,3481959),(1206,255039224581488759049312927748),(1207,1116992771199557683),(1208,1071985918628880557),(1209,139104597156043),(1211,139103053430941),(1213,13356212885382383886434),(1214,136904365981874),(1215,1630365194897940522),(1218,136905574064281),(1219,195720318345252),(1220,123158725075040),(1221,188022797148227),(1222,3383655),(1224,2072812),(1225,12282282134),(1226,3137604),(1227,572015983461122098),(1228,210562785402905),(1230,1612476690000003151),(1231,24093073464),(1232,3449191),(1233,16980582632),(1234,3088681),(1235,195719982514212),(1236,3088753),(1237,544996034964373574),(1238,1071985367463542883),(1239,3383679),(1241,136904701575337),(1242,3416405),(1243,1144042955796766823),(1245,23958421524),(1246,3514709),(1248,16980213949),(1249,27918278712),(1250,8120729656),(1251,3137917),(1252,8670969634171383210138),(1253,12752183446),(1254,1720444883154198590),(1255,1585329197751713865),(1256,17114292378),(1257,2785285),(1258,68727597793340),(1259,3416445),(1260,136905574113449),(1261,3481897),(1262,4464607518428148195369),(1263,1724940787072729136),(1264,12550856854),(1265,2072796),(1266,16980099232),(1267,1720444884227965007),(1268,27717001295),(1269,1603350194404778020),(1270,208915598811196),(1271,104466222637210),(1272,210015244378174),(1273,136903694819497),(1274,3449209),(1275,3514649),(1276,3416421),(1277,25703719020),(1278,66526762287160),(1279,2040024),(1281,544997683829129289),(1282,23575750731575332442406918),(1283,4685981961959768834121),(1284,127005875314838),(1285,69827109437502),(1286,140203236507855),(1287,210015244525630),(1288,1148521271623344282),(1290,1612358493171146790),(1293,1612358493171146822),(1294,1134968685996769300),(1295,17114259606),(1296,196819494387719),(1297,1098981675117592649),(1298,76170960720824276978860138),(1299,9297731038479192408132),(1300,1720444883556876367),(1301,16980541660),(1302,1477242806694649864),(1303,25502392433),(1304,2892117),(1305,23892639749),(1306,210019539738721),(1307,1612350796187099209),(1308,2040040),(1309,27716730950),(1310,1071985919501590726),(1311,1144028117624897718),(1312,572025879535648830),(1313,1720444883153936439),(1314,193520556793888),(1315,544997684500004920),(1316,1013428673683046536),(1317,69827109306430),(1318,3407993),(1319,136901815582868),(1320,991237),(1322,1144024264971624561),(1323,16980000916),(1324,17114579127),(1325,27716763698),(1326,68726725296178),(1327,563009333626372146),(1328,3448852),(1329,139103053766821),(1330,139104932954332),(1332,7158066364011812626543),(1333,4686036005152813965367),(1335,7017978670444999372165796690182148),(1336,66526762172438),(1337,7248560201),(1338,100617059377302),(1341,68726389317673),(1342,122608030015637),(1343,508965588677935177),(1344,140200014905504),(1346,113261979877526),(1347,1720563082667474975),(1348,25502392427),(1350,8389599339),(1351,188023401332809),(1352,2785353),(1353,138554371711148),(1354,229264549978210),(1355,255037108223340089959562477572),(1356,1139532216457830552),(1357,27985199154),(1358,207264518987831),(1359,66527634587698),(1360,8121049138),(1361,508967238213836873),(1362,17114710199),(1363,10000212024),(1364,188021186420761),(1365,188186834760201105790816354310),(1366,1135017065582485575),(1368,68727060840516),(1369,8560194570494699405465),(1370,7248601161),(1371,117269973957713831009583108),(1372,208915598762044),(1373,12752183462),(1374,69826371108884),(1375,70126220838741285646262440),(1377,70126220951329077374369958),(1378,1071980969685131373),(1379,13577312605488510935113),(1380,134153036554404),(1381,1720444884228071521),(1382,1135043458559656082),(1383,231454446207012),(1384,8560262138234951712904),(1385,59380204978212),(1386,210563725279268),(1387,73753109108662251763941538),(1388,59380205166612),(1392,1139544861244612796),(1393,66527702040612),(1394,68727597785124),(1395,68727060840484),(1396,991252),(1397,1220729),(1398,66527030747172),(1399,17114579055),(1400,563012083211141200),(1401,67103500542403732950991004),(1402,1720444884228071518),(1403,193520556793936),(1404,1585329197751689289),(1405,991309),(1406,2924617),(1407,1135020367473262716),(1408,188022797033497),(1409,8120631316),(1410,3137847),(1411,3088727),(1412,563009333559541792),(1413,13208364209366475661353),(1414,8560311681679344820360),(1415,441404444488687641),(1416,188572821315639),(1417,3416137),(1418,572023680512303195),(1420,855787295844262058),(1422,1013431976446263449),(1423,3121505),(1424,563003286043983904),(1425,572023680713678942),(1426,68727597793336),(1427,8634112124237743226974),(1428,572025879535648862),(1429,7969898772228406386757),(1430,103366643867802),(1431,68727597834296),(1432,27649876076),(1433,22952468574),(1434,1144052852139614311),(1436,75264635295551161917431966),(1437,208915598811243),(1438,13691551892),(1439,508963389252026441),(1440,4685968447312663109705),(1441,106663836426386),(1442,188023401160726),(1443,8389599345),(1444,991305),(1445,572019281996005449),(1446,196819964190793),(1447,991300),(1448,3481969),(1451,572019281996005426),(1452,66527702081572),(1453,463924642386853910),(1454,210019539738734),(1455,1477242806694649926),(1456,27984994324),(1457,196819964190787),(1458,140203505017054),(1459,103365905481791),(1460,1657393389933281360),(1461,188574767890526),(1462,1585336895406874697),(1463,8389533769),(1467,62129319977033),(1468,1148556457270567036),(1469,17114259479),(1471,572013783833600055),(1472,12618608884295005880374),(1473,15705358435),(1475,139104597278907),(1476,59380205166642),(1477,186930400018490),(1478,17114685615),(1479,6577266738),(1480,100617260621977),(1481,4259929638372363518329334689455885696635027460),(1482,188022797246543),(1483,139103322218668),(1484,38387564232380472663433271),(1485,210015244181535),(1486,15906717853),(1487,1040435979809603753),(1488,7379535359494899687482),(1489,196819964190758),(1491,104466222637226),(1492,1058450378654703779),(1494,1148547113099706558),(1495,1144052859253735478),(1496,16711639204),(1497,7416352313939464470676),(1498,136902687924377),(1500,7464694291124384699911276423692335),(1501,188025011920966),(1502,1720444883153936415),(1503,1720444883153903647),(1504,11437481256048577101871),(1505,77077544409609045745655966),(1507,1067481766225600674),(1508,16980476092),(1509,1004406083547447455),(1512,12618608884295006355568),(1513,1062978720179642575),(1514,210015244476478),(1515,572023679236948024),(1518,7969898756287098986646),(1519,127006143865001),(1520,1603410125238370400),(1521,59380809146418),(1522,140203504623791),(1523,12618716983880202780784),(1524,1008928922883293336),(1525,62128917299273),(1527,11437260581316170539046),(1528,139653010899039),(1529,208924122595430),(1531,2785357),(1532,140203504943311),(1533,76473561119662243826942147),(1534,194072325922838),(1535,138554371735773),(1536,1720571878760570927),(1537,10921224623563372568584),(1538,562164749229097570219685734293766425067524),(1539,139104597401819),(1540,520014602124716410713876761488625781227524),(1542,27985272882),(1544,1540300898059083801),(1545,8560329705973391835302),(1546,11437553315291949621270),(1548,1008927827197264061),(1549,53332421509193),(1550,1053952271081807953),(1551,1008908579635978298),(1554,1720444882952609823),(1555,4686017981958144327735),(1556,1067457577842262189),(1557,140203505017022),(1558,14093884491596093153335),(1559,14093884491596361588791),(1560,17115818597420148480787023611411087364),(1561,1139544861915447452),(1562,1657386792662081613),(1564,500914421684394360923036200985188322295812),(1565,195720318099492),(1566,136905574113481),(1567,1720568580225638479),(1568,136355146301539),(1571,68727060881476),(1572,1144042963245850720),(1574,188025011970070),(1575,208915598368813),(1576,188025011429401),(1577,180324806475784),(1578,136904701575369),(1579,136904701452441),(1580,113261375897751),(1581,66528037658660),(1582,188022796754963),(1583,235851754487840),(1584,6863008542919232012345),(1585,1035932929870848162),(1586,134151694164121),(1587,1603350193733214249),(1588,118479416146543790858043398),(1589,103365100150937),(1590,1558297154224087069),(1591,93696436758871651297673241),(1592,873798943896707223),(1596,23019143218),(1597,210562987048985),(1598,1711436585461309485),(1599,13577312604387119833129),(1600,208915598368797),(1602,117279824591127128993562628),(1604,229255355883570),(1605,1720444884228071486),(1606,2801671),(1607,195720653922377),(1608,1720444884227678255),(1609,202317723713553),(1612,572019282264440900),(1614,8376828300067538385168630506635268),(1615,209463274070090),(1617,1135026961388634207),(1618,1720444884227989583),(1619,139104932913353),(1620,180333329285137),(1621,1720444883556851791),(1622,102265051635863),(1623,11437233557518980341782),(1624,8744810636617775857818),(1625,102262970884154),(1627,4464621033075992297528),(1629,8154307660125851435165),(1633,65969227092849153283789709441121697796),(1634,66524211814425),(1635,22817513501),(1636,131404391637152),(1637,581901641568073349944506171554),(1638,193524851810398),(1639,927837191354163309),(1640,170849024859902946555495235588),(1641,1121530461124108441),(1642,4612194984565418999881),(1643,17114579131),(1645,22817677389),(1646,131403519197352),(1647,4169446102447027535913),(1648,104466155454634),(1649,1139515171880190122),(1650,17114603679),(1651,1540287702308937753),(1652,8389599282),(1654,1540284404982013977),(1659,571996610686834115616328450210),(1660,13208364209366475989071),(1661,3416132),(1662,2547780),(1663,229254751510547),(1665,102266595188891),(1666,188022998654998),(1668,22953058455),(1669,188025011920918),(1671,1720444883825385534),(1672,860288144343490706),(1675,104465350058144),(1676,119988322814695694584037380),(1677,572025879401340950),(1678,8707921672961711882405),(1679,70125962651884296712274056),(1681,188022595510297),(1682,188022998655046),(1683,1540287703919845449),(1684,846779546229661850),(1685,140200014823574),(1686,22951878678),(1687,68727060881458),(1688,193522570109008),(1689,7158084387207958904886),(1690,1148547113099509926),(1691,1878054924911599659),(1692,66801195160903945496641682),(1693,1008927823371681944),(1694,207266465562715),(1695,1860056471602421815),(1697,544994382743797815),(1698,572023679639576631),(1701,8120975410),(1702,210015244632155),(1703,1121494175025741972),(1704,572019281996030025),(1706,1098994319501852824),(1707,927837191354384408),(1708,23891640325),(1709,17114652847),(1711,69293757475227655951591536359859421190),(1712,119857573224594),(1713,579387977797812130688010534940),(1714,14094150241908870217838),(1715,945889565199456730110275158082),(1716,60480388128841),(1717,13577366650333441122352),(1718,107212853936277),(1719,134705141178527),(1720,139100973129898),(1721,139100167708820),(1722,1720475673036841054),(1723,12752183319),(1724,186933352824883),(1726,227057674887247),(1728,3615841092413986062361),(1730,11437553315291882373142),(1734,1035911485702774808),(1736,25503309949),(1737,124807321936022),(1738,56826228893425309376782393),(1739,195721459228708),(1740,14094348402495188885598),(1741,229254751543351),(1742,990912328102043799),(1743,1585320401456848921),(1744,1098976176620372119),(1745,66527030632503),(1746,16980476124),(1747,1058467972988494019),(1748,1657386792527847503),(1749,7464758664006353824778966415245360),(1754,186924291891220),(1756,107212988154007),(1757,927843789497942074),(1758,71335294344902343740719266),(1759,9408839380075791401135),(1762,9335124487216131555484),(1763,75264155603631956639121576),(1765,15906218132),(1769,14094456525172545388606),(1771,32946032764349313848573956),(1772,145655974592827369775372087065332959723524),(1773,539799590273130441112164728978),(1774,140203236245679),(1776,1098981675118059672),(1778,8560262138234816569415),(1779,136904634073241),(1780,8781708649256550088871),(1782,71032583247640519694049452),(1783,1671357),(1784,1040432131183288470),(1785,1098990471211221145),(1786,17114710175),(1789,92370051023005),(1794,127006345191593),(1795,7342702750563246543845719276347490),(1796,180335343632401),(1797,1076489519061254295),(1798,13825990839),(1799,1144027566728003710),(1800,70126220951324678992240806),(1801,139104060408012),(1802,113261980041366),(1804,1148518521434792089),(1805,115460680734267066616119355),(1808,860287595661549730),(1813,62129588174898),(1814,12215083159),(1815,8781708649257825427661),(1816,18112313658703887385969942125837598724),(1817,8389410893),(1819,1135043461243666500),(1820,138554169589859),(1822,126457259884615),(1823,1135035757280305188),(1825,9371999958208611074086),(1828,208930027315229),(1830,139653010030687),(1831,1035951068121186399),(1833,1144052858850607199),(1834,1144050659827318879),(1837,1603420021513486404),(1841,102265185853589),(1843,1720501516526149694),(1844,990912328102305951),(1847,8781708649257691111597),(1848,16913350765),(1849,1144052860462088312),(1851,229263879749682),(1852,106663500800151),(1853,927842140230459543),(1854,13209003792540433449084),(1855,208922913775676),(1857,4169446102447296012329),(1858,837753097467387927),(1859,68727060914249),(1860,1144052859522318462),(1861,13208377722364716572713),(1863,1098999817059991709),(1866,16980041876),(1867,71334925378498971968291012),(1868,1720444883825385569),(1869,1098981675118207145),(1870,927837192025522216),(1873,1612428869230190665),(1874,8707921672961711890605),(1875,1612358492500017231),(1877,8707723493685574607012),(1878,16711950489),(1879,1040435979809603759),(1881,24361320498),(1883,4685981960860928294960),(1886,103366643826863),(1887,267897727120140612170597113742653769388235147372969988),(1888,71335294344911689656664234),(1889,123707676033177),(1891,23623114769),(1892,1008916276217372744),(1893,16980467932),(1894,180333329326097),(1895,95119098560648),(1896,89620667891861),(1898,846779545692692634),(1899,139100771705001),(1901,208919692550202),(1905,103365435744404),(1907,972882533544042632),(1912,900819985864548403),(1914,131407344877727),(1916,136905573867689),(1918,1148554258247311480),(1919,927851486079336520),(1921,1715941283325239351),(1925,9408767321380295098426),(1928,824257148703932567),(1929,7010586998011507966103),(1931,210565000339478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474167 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b42076c1651a3d 0x1142cd81e7001e 0x6dc0288bdd031e 0x1e468f4101811a) (w 0x23408080ed00ba 0x3040c280e3036e 0x1140878a4917ba 0x163c111408d80a2)) (q (w 0xda41ed40e3808a 0x33c0ca8bb281db 0x3b40fb410180a2 0x1a1448d40ed8426) (w 0x2ba4490410f95d2 0x43e04684b5021e 0x2ecc16583851565 0x290c1e2416580a2))) (q (q (w 0x275c4d78bf30e5a 0x2ebc32587b70f6a 0x5743488e7306ba 0x272c0718089051e) (w 0x12c4193832f0702 0x2ecc0c7808d096a 0x59410981b900a2 0x11420dbc10f0182)) (q (w 0x38c044828f051a 0x2342588051143e 0x84c0db838883bf 0x6de08780c102ca) (w 0x208c0fbc3d307f9 0x11401c83bd036e 0x2ecc0c781010afe 0xe6028810f0182)))) (q (q (q (w 0x6de1de81f7001d 0x1d940418ccf16b1 0xa740db87ad0f46 0x6e40e280390446) (w 0x11404684b502ca 0x2ecc0c781010afe 0xe6028810f0182 0x2c220fbcb47002d)) (q (w 0x23dc49085cf09f6 0x762110c4031236 0x23d428287a713a2 0x287c27d88bd11e2) (w 0x14d429d8bf108aa 0x91652288f883b3 0x275c4b5877503b2 0x192c3db87bd0f7e))) (q (q (w 0x1e46b084030442 0x23425a84b10072 0x3045d98185003a 0x34201cc051021e) (w 0x1a4c6df800b0c1a 0xd94197831d0596 0x14d409c84f917e2 0x25ac3ba824503b2)) (q (w 0x1edc3de87bf13ae 0x1e420182210c96 0x335c5f8426b856a 0x76429a813909f2) (w 0x1efc4eb896b0eea 0x88432587b70f7a 0x2ecc0c2818f0806 0x12c40288101003a))))) (q (q (q (q (w 0x43c060808d096a 0x14d42e78e4c8273 0x1efc4eb87750cc6 0x39cc1ae864b0f6e) (w 0x2ecc0c281390006 0x23425a84b100a2 0x317a09cc10f0182 0x192c00187bf1ca6)) (q (w 0x4e4490890503c2 0x6140c7803904d6 0x40400e80451766 0x14404684b50962) (w 0x18a01cc10f0182 0x111433c410f8196 0x4e632383430886 0x2d0c2d880ed036d))) (q (q (w 0xd0c04680cb020a 0x71402282230072 0x40455981c900d6 0x19c2e2802a81db) (w 0x19e421e85c11c86 0x19a0eccbf10c8e 0x7642e18e430056 0x20946e2816317e2)) (q (w 0x77c040828f050e 0x18f415a82b1031e 0x3a5452b8bb301c6 0x7240e2806b01da) (w 0x88c55981cd0372 0x12c425a8051008a 0xe41a18101011a 0x63c0db80628057)))) (q (q (q (w 0x295c5d98ee3056a 0x38e1a18051008a 0x3b615782c50359 0x19020b1c36f0715) (w 0x2c3420083a901da 0xe0c0318139077a 0xa7403580e30196 0x404022802b053e)) (q (w 0x264a015c0390c8e 0xe42076cac9042a 0x7661a181ad8436 0x77e31e863f0761) (w 0x105c0ef81d90599 0x4143238343001e 0x766065838300c6 0x246c48686a51245))) (q (q (w 0x6d2033c067013e 0xd8c033893f083e 0x1a40dc821b070e 0x58c5f880870c3a) (w 0x18fc5fd409f80f2 0x76404f82cd0c7a 0x414323834301da 0x27e065838300c6)) (q (w 0x6e403385671b89 0xd841b6821d17e2 0xe1c14682910512 0x18c04f829d14ea) (w 0xd0c06581050706 0x10f421f406780f2 0x3b8c15a806303be 0x191c1a1806714ae)))))) (q (q (q (q (q (w 0x2d45648c6280cf 0x4140e48ecf0706 0xfc4033857f00d6 0xd0c323802b07ee) (w 0x12d402880450072 0xae080808d0962 0xe6015859b03c9 0x18c1ea83bd0801)) (q (w 0x79c09c80e30196 0xac022859b03c6 0x19e080803900d6 0x28743158a610f3d) (w 0xa4c6de83271ce2 0x78c55986c7059a 0xe401580450b36 0xb1c0ad407980ce))) (q (q (w 0x203c2c885eb00f2 0x158c26581df0c6e 0x111423d84b1037a 0x114015859b0802) (w 0x304080803900d6 0x6dc1ca808d020a 0x23425a8051159a 0x1142cd81e303ce)) (q (w 0x40401c806b0056 0xef4566407980ce 0x1e41ea8acc813f 0x78c04684b5013e) (w 0x1ac01580450b36 0x1e603381010072 0x84c1678635106d 0x2ca471f409f870a)))) (q (q (q (w 0x8840848bf11ce2 0x135c2f586110c12 0x18d431b83190b1a 0xad425a8067059e) (w 0x23425883d7037a 0x6e40288bb3030a 0x2c20d844702ca 0x79c03c80cb075a)) (q (w 0x1ac022802b0b36 0x359205ac1010072 0x39fc3e38c5b135e 0x39c471b8a251c7e) (w 0x17ac30886090212 0x12d403380511412 0x5940dc808d0962 0xeb4005841b0766))) (q (q (w 0x166c0f380790196 0xac080803900d6 0x2d41978327008a 0x39fc4e3884481c7) (w 0x13e43468e3f0212 0x38c2de84791c6e 0xc9c19783810626 0x112404f8223016a)) (q (w 0x106c0de81b90766 0x2ecc0b2848907ae 0xad406583ad0016 0x166c0f384b100f2) (w 0x1440158a09008a 0x19c080803900d6 0xf42015c08d096a 0x12a425386cf0002))))) (q (q (q (q (w 0x57201cc6a10e62 0x2a4447340518302 0x272a03cc4b500cf 0x13ec341834d1666) (w 0x3412046c7d70eba 0x23448f809f96f6 0x1e44ff408d8eba 0xbca046c08d136a)) (q (w 0x1ba205ac5610b32 0x189c302824f03f6 0x1aa469340e3930e 0x190c1a240ed8e66) (w 0x4262e88ab68203 0x22f209cc2bd0465 0x375a0adc8bf09fa 0x198c3338431027e))) (q (q (w 0x249459a867e82cb 0x23cc21188de836b 0x6f61dc88ea836f 0x1420ecc9390935) (w 0x2bc11a41df88de 0x13f447c41e18f8a 0xc45e41e3924a 0x79628184fb1196)) (q (w 0x130c260845b0825 0x15b2000c0010146 0x1a7c36580c9014a 0x126c12a8145086e) (w 0x275c4da86670cc6 0x21ac00188868193 0x7ee25789f283cf 0x782109cd5f0cfd)))) (q (q (q (w 0x191455d89cb03de 0x31c24e421d855e 0x26445ce80e08443 0x6f424d422393c6) (w 0x160c2fb8c308467 0x9ae06d896d0b0a 0x273a143c4fb12a9 0x281a144c7dd0eea)) (q (w 0xc707850314d2 0x5c2418c1b0e82 0xa36006800b001e 0x15442c0896d1a65) (w 0x1c843ec86f90952 0x6462c86170cfe 0x34005800f0116 0x1f644d08b630a06))) (q (q (w 0x6670785030cfe 0x2192045c59703d9 0xa3477f808b0032 0x17d4005800d001e) (w 0x5c707808b10ca 0x3bfc006800b001e 0x5745774019851a 0x2ac2045c0190a5e)) (q (w 0xd46678af11656 0x3400580170076 0x110c53241ed801e 0xd442783ff0bba) (w 0xa41a340358076 0x19143458619006a 0x14bc0ae81ed0f5a 0x1544045857b0032))))))) (q (q (q (q (q (q (w 0x34005828d1dfe 0x2c3c16a4029801e 0x355c66b8745071a 0x16742a88029096a) (w 0x3164007800d0016 0xa3477f852f02ba 0x64001886d09f6 0x219200cca390af6)) (q (w 0xa3477f801900fa 0xa62868b4a8033 0x5c432810710da 0x6435584af1dfe) (w 0xd6006800f0016 0x171411a82a317c5 0x185c69a859903aa 0x3c00580170076))) (q (q (w 0x1d7200bceff001a 0x21941e58aa91626 0x185c69582d5002e 0x3bfc2598d5718b2) (w 0x195400c86ab095e 0x33f460a40179472 0xac406c82f50e8a 0xee4542823505aa)) (q (w 0x383c01a85991d3a 0x3bfc51c8655002e 0x316425984af1aae 0x1aac006800f0016) (w 0x14345b540178032 0x5c4ff40199a16 0x3400581f6802f 0x2bfc00b84f3001e)))) (q (q (q (w 0x34005800f00c6 0x2d14287826a8017 0x3e2858a8f0796 0x30fc01aca050a69) (w 0x18e49f86788077 0x142c54e8cc30d81 0xd3c1a882a50d52 0x1ed438581d317de)) (q (w 0x8e4339408b85ee 0x10cc24d41d58ce2 0x7de1a48bc883db 0x34ec1c882630541) (w 0x2fa211ac36f06da 0x8d41c5868f02aa 0x8d425785a2846b 0xd0c4ff89e31bce))) (q (q (w 0x323c46142359322 0x304c1d4859084d7 0xb165188a90851b 0x1e4d786db000d) (w 0x22ea163cddb1ae1 0xce416342c9939e 0x112c33a42c78562 0xb1c12c806b1792)) (q (w 0xb3c08580cf0196 0xac419c8643059a 0xb1e0ab8a4e84b3 0xac469c825d00d6) (w 0x2f2432186750896 0x2c46b942d98672 0xb1c619806b1962 0x19d422582b10022))))) (q (q (q (q (w 0xb1e19c8bc90c86 0xb1e163810b05b1 0x1a412e84f10409 0xce4191806100ca) (w 0xee444840618562 0x19d42768c32840b 0x21fc5da886685b3 0x28e218cc85710b6)) (q (w 0xd943374235846a 0xd3e28f8bf88693 0xd466728b8d0016 0xd9e33f827d0d05) (w 0xa82189c3130b81 0x129424d425784ae 0xe063db89b506eb 0x1edc4eb86631249))) (q (q (w 0xe162868f028707 0x14341cac9991051 0x227447b88c711b2 0x20400543a59246) (w 0x381203fc07f0106 0x17bc48d40819c1a 0x2e7437785e48107 0x232c17c871e874f)) (q (w 0x332a1d4ca4b1142 0x9962b0800b04ca 0x23141d5c2f91135 0x125c24a807e875b) (w 0x2be0578d108763 0xef645082f91195 0x99c035844b13c5 0xad452b82cd019a)))) (q (q (q (w 0xf0e39289e2819b 0x58c5f883a90749 0xa7410d834d04ca 0x5541c8838b173a) (w 0x112c54c8b970afe 0x3a5415889e300fe 0x372c16582cf1dc6 0x12b432383430786)) (q (w 0x3363238343019a 0x158c2b2810f14ad 0x1d8c166410f8c7a 0x3b3a0b1c6470686) (w 0x40c0c78a3f1046 0x1ac14f83910712 0xac44f1844b0afe 0x3341a18b9d02c6))) (q (q (w 0x13c414f8ec28207 0x112c5ce816380d6 0xe961a1800313c6 0x2b2407e81ad1585) (w 0x7a45048e051d2a 0xd0c1d28103055e 0x3f6066810f0c8e 0x86c10c87f704c9)) (q (w 0x1fc1c8838b053a 0xb2c77182b1056a 0x177c0ca80cf1be6 0x33407e85dd127e) (w 0x2a066c3430c8e 0xd8c18e40fd86c6 0x43e0c081128207 0x158430383131a69)))))) (q (q (q (q (q (w 0x18dc31f8d548433 0x72e13381ca84cb 0x2a6a14eccf70015 0x20a446843138ab6) (w 0x327c33143a5917e 0x18041aa86808753 0xf0e1218ed486ab 0x66a1e2c4951391)) (q (w 0x6d4487415382a6 0x30a40a7806a8337 0x2e7433941b5863e 0xf6e2d987fa87a7) (w 0x238a1efc5f51a99 0x238a1f6c90b17d6 0xfbe47388eb04e6 0x275c24e87370ccd))) (q (q (w 0xfc63b8876f0ea6 0xd441a184eb074d 0x1434476826f13c6 0xb1c4668643161e) (w 0x2bc4c943a79122 0xb3410d82150712 0xabc32183431d2a 0x24642e2837a815f)) (q (w 0x12cc057421b923e 0x237c1d388ba815f 0xe9e1a1809a86f7 0x12cc321837b1706) (w 0x2bc1a28b83020e 0x38a057c5990c86 0x29bc12540e38ba6 0x104c2e28eb712fe)))) (q (q (q (w 0x116434e87010e86 0x130425f8c930156 0x1f6c38d878f16a2 0x288433f81a30fae) (w 0x28542fa8a1b0d86 0xedc1dd80211342 0x154458741a38aa2 0xdee2ce89a28497)) (q (w 0xfce2dd84710b7d 0x7721fbc2b10645 0x26120eec5510aae 0x2c7c57c43fd8c86) (w 0x5bc36243ff8cc6 0xafe15f807e82df 0x201a200c5210015 0xa82201c1571df2))) (q (q (w 0x10161c583910506 0x11dc0ae415182a2 0x1a3420bcef5080f 0x147c200441b8d1e) (w 0xacc15a807e8803 0x299460c8672856b 0x108e78b8aca883f 0x36417a89571601)) (q (w 0x30cc2ef8402885b 0x100e1a183471322 0x19ca1a5c34b07a5 0x2e62070c67501c2) (w 0x12c42a643d38bde 0xa1400544318332 0x2964672868d0a3e 0x2962219c36b050b))))) (q (q (q (q (w 0x101c34644398802 0x112c02d81b4887f 0x27940b98152836b 0x110632382af05da) (w 0x1852221cacf0f3d 0x1c0c39480770a26 0x2b22223c45b045e 0x39c01b44498c8a)) (q (w 0x234c55a88cc806f 0x1146200868e81cf 0x2354457842d1131 0x12e44ff44559186) (w 0x11a62068dd888cb 0x2a235cb510d75 0x2282236c60d0c1e 0xff448044718a7e))) (q (q (w 0x247c52a892488eb 0x14e43b68b008913 0x119c1bb800a8923 0x22ea233c68f141a) (w 0x1294715426b84d6 0x247c46e88cb054a 0x4146e544939232 0x1fac4e082630722)) (q (w 0x278c27389530876 0xe240ba8d3a820b 0x10ec4e082630722 0x278c27384e312a6) (w 0x386c4684105820a 0x41a0bac5031892 0xc0449d443b895a 0x7960f288be892b)))) (q (q (q (w 0x127224bc5531225 0x132e4da80c98192 0x13ae48e887b1022 0xecc1f18dc711cd) (w 0xd941c543e3878e 0x15dc3f786de89e7 0x257c0a18aab0316 0x1d543a983c908fe)) (q (w 0x22c41f1807911ce 0x19144ec865b0f86 0x14d429980db08f6 0x1dbc68284a70a46) (w 0x204446284eb0eba 0x1984077887b108e 0x240400188f509f6 0x1e462a806687c7))) (q (q (w 0x244c54487cd0ea6 0xf8e1f1836b1856 0x339402484390225 0x6642cb85991ab6) (w 0xf8c024c4b30cbe 0x16340d7802687c7 0x181c5c68d350b82 0x386417840278ac2)) (q (w 0xdac34685890c22 0x1d5c0138496835f 0x231425382a5078e 0x1b6c25f8409035e) (w 0x13ec03c874f0d52 0x1fac46b89010772 0x356c1a480491346 0x190c4ec87c311ce)))))))) (q (q (q (q (q (q (q (w 0xc47a83e3123a 0x244c2a987568093 0x10246f4859480f3 0x129c25f85eb078e) (w 0x26bc35486db0d0e 0x76c47a80670e9e 0xa941a980790ac2 0x96447383b911ae)) (q (w 0x12cc7268ca7123e 0xd203cc0490fd6 0x1dbc0a18b9b06ce 0x26d43a989af13d2) (w 0x240424d85030e9e 0xee4756891d108e 0x3bc03c8c5711ce 0xd64628049123e))) (q (q (w 0x11d4046810511e9 0x302446b4079806a 0x1dbc3e68143017e 0x26d43a988f5135e) (w 0x393424d808d0e9e 0x20444ff84b31202 0x239c1dc891f108e 0x1e448e803518ae)) (q (w 0x12d44ff40358092 0x1e600188f48093 0x3bc43d88110191 0x247a046c9b5123a) (w 0x2a3c3e484f91d46 0x242c046875d0f0a 0x41c47a804911ce 0x2402046c7eb006a)))) (q (q (q (w 0x23d404684b3050e 0x242c02488e7020e 0x192c48d4035806a 0xd429784b68093) (w 0xcec4d78366811b 0xac45840bf8f6a 0x32601a891b05ee 0x192a0d7c28304bd)) (q (w 0x246c48f8e4d017e 0x76e297891d006a 0x34c0648a1f1189 0x1d743db84a90c9e) (w 0xc47a84eb09f6 0xd448d80ef03b6 0xd402441db811a 0x9660678e948093))) (q (q (w 0xdac48f8e4d1ae9 0xa1e29782af05da 0x31341608003123d 0x26bc14342c18a5e) (w 0x1ed435482c101a6 0x2a9c52b42878092 0xd448d82b10583 0x1b7c39583d085e3)) (q (w 0x14cc4c5818b08a6 0xcee253849b0a6a 0x393441482f111ad 0x26bc0ed852f123e) (w 0x1ed414388c50192 0x1d32064c08d0092 0x121c0a0818b0dca 0x127429a8cdb08a6))))) (q (q (q (q (w 0x23d427d8af71a4a 0x231429180c90006 0x26d43548775050e 0x1243db87b50f7e) (w 0x12604683e101de 0x2364f1844b1791 0x3261a180cd1791 0x76e2b087b30431)) (q (w 0x14bc27d80791c99 0x554131806a80f3 0x866225838b0712 0x24fc22585e709e1) (w 0x2f240ab8a6304ce 0x19ca143c34313c6 0xbc61998b870432 0x89215ec2bd057d))) (q (q (w 0x277a006c00d047e 0x282a112cc91052a 0xe2a14ac925166a 0x227a0d7c391035e) (w 0x236c46488b5085a 0x183c20042bf924a 0x22421a4c68f0d1a 0x2e042548a8f01b2)) (q (w 0xdbc00b43d18ad6 0x2e34345868f0c1a 0xf8e01a889a802f 0x24120cdc1e30335) (w 0x10e2229c8f909f6 0x44074447597ca 0x11fe008813a81d3 0x4ea008c011026d)))) (q (q (q (w 0x4c09b413b8026 0x2e605c807e8027 0x1fa09bc2bb00fd 0x2cc03f40b18162) (w 0x2f605e807e8167 0x1fa099c13300fd 0x4bc03f40cb8196 0x249c15c813680ff)) (q (w 0x4de30384c4825f 0x76a15dc2a518dd 0x7418541db8c0e 0x38e02b80e2803b) (w 0x131a185ca211d7d 0x15941fa44878bda 0x191c46d43f58ac6 0xd3e1a78f0a892f))) (q (q (w 0x125a25bccc71bad 0x14246cf44c58e46 0x14240b085348a17 0x5860b0818a8a13) (w 0x62e262864511b1 0x198a012c0251725 0x1edc4eb89c5086e 0x1d420944c58c9e)) (q (w 0x130425f8001024a 0x1b5c25f83970b92 0x218c12a86b10e7e 0x51424d8663086e) (w 0x1d63fc849d0cce 0x18bc6d482750d79 0x2e6a092c483158e 0x191c1a2451b935e)))))) (q (q (q (q (q (w 0x169c672834e8a3f 0x14866728dba869f 0x2332292c401141a 0x24d2294cd690d46) (w 0x25345b18b010a1e 0x39dc4b586a90552 0x19443db87bd0f6a 0x17b43fc886305f2)) (q (w 0x14b646788d311aa 0x14e658e848d01cd 0x223c29c84b11741 0x113c2e280030a5a) (w 0x235446988d70bda 0x14842f6852911b2 0x100445c852511a6 0x235446b85c50872))) (q (q (w 0x14960cc89e48a43 0x14b43288b071a59 0x14944478e8505f2 0x235c1b68a591172) (w 0x14a62908d5b0006 0x154c29683cf0f11 0x14b646988d50bda 0xdb42968525111d)) (q (w 0x14846ad800311ae 0xe3a292c52909f2 0x3c4c69545298332 0x10cc1bc88210a52) (w 0x21404485251172 0x8d2292c52106da 0x13e453f88cd03f6 0x234c29288d90d1e)))) (q (q (q (w 0x235c2908d5b06da 0x15f4172452191aa 0x1d446d42e58c62 0x1496286895480eb) (w 0x14b63d487eb11b5 0x2342292c5251199 0x32cc073453996ee 0x170c137853881cf)) (q (w 0x235c07388db156a 0x1482073c8d3119a 0x100c073426f869e 0x14e625a87ea869f) (w 0x41c137834f0445 0xd3e1da8a2e84df 0x236c46b83b589f6 0x12bc468453b911e))) (q (q (w 0x9bc4ff84b50a76 0x19140738107119e 0x9be29288dc81cf 0x234c13784af0a59) (w 0x9be0738107119e 0x1f643a981a30935 0x235c1efc4fd07be 0x9bc46888d311ba)) (q (w 0x39e08388cf01ce 0x349a08cc1190d41 0x279a137c4fb12b2 0x1d6407b45158a2a) (w 0x35406180f7893e 0x149609780b481ab 0xbac4c9817f01d1 0x14b615781ef01d3))))) (q (q (q (q (w 0x13e400b850311b9 0x26d43b788cd139e 0x165c3aa895f0c36 0x14ee0738a3911ae) (w 0x2dbc46d84970689 0x257c30d853b11a2 0xee446b849b0eaa 0x39c51c8597119a)) (q (w 0x18e431a82f281cf 0x125e07784ca85e7 0x33e229dc7b90c95 0x4a29fca290bfe) (w 0x422b5ce7902f2 0x278449e856b02f2 0x38520bcc33706be 0x145c5434337855e))) (q (q (w 0x1a342038a588ad7 0x15f669e86528aef 0x342a141c2830015 0x33b22c0c34d1aee) (w 0x42c07345858df2 0xb6e16d8a9a8b1b 0xada2c7c40119ad 0x1f4c6a642b786be)) (q (w 0x119c0ac84008b23 0x167e6ee845082b3 0x1a3434785eb0cd5 0x239c1a489130ab2) (w 0x167c48545a1895e 0x2e0c58745a18b42 0x16c455d88c08b63 0x1a3c27c8401051e)))) (q (q (q (w 0xd2425988970d1a 0x278a2d8c59f01ce 0x232229ec68f0a7a 0x1b2415284ab1aee) (w 0x1e143c58c890796 0x14f473e891711d6 0xd24257859f0b62 0x2ce4348453d81ce)) (q (w 0x21240fa8089051e 0x272c6d082150352 0x12cc55d8a39055e 0x2392044c57b0c8a) (w 0x7d63ae89b51522 0x7d451b8ef11911 0x7d63ae876112d6 0xa9410aca911175))) (q (q (w 0x230a147c9b51912 0x16ce472889919ce 0xa9452f83290159 0x237c44888bb1a46) (w 0x1e1451b87fd10ce 0x16cc2ac85c7051e 0xf4427c86910bd6 0x15ec04481f5191a)) (q (w 0xd2425784b30006 0x22629e85a101ce 0xe2c1c7833f0541 0x16c20c9c19303eb) (w 0x2f456b40898112 0xc740a680130022 0xa2c32282b1064a 0x1a343478ef50802))))))) (q (q (q (q (q (q (w 0xc1a4808902b2 0x2c4205ec3650113 0x242c4628bd10aa2 0x2f46cd80e6829b) (w 0x187c2b941598eba 0xee41e58b4d07ca 0x25ac0ac88bb0517 0x1d743b089f90e72)) (q (w 0x2b620acc551095e 0xf9c5a680f30c3e 0x2c4c39a878507ca 0x22341dc83cb0956) (w 0x1272079c5511176 0x26f41e689350186 0x364362816f05ce 0x1ff446f88910a1e))) (q (q (w 0x1e14704899d1d46 0x2241a6870d0e6a 0xa941e884f90aa2 0x12bc0a6815901e6) (w 0x2f407380030966 0x56407982a51536 0x2f4073814d0aa2 0x2582079c4b3095e)) (q (w 0x5c0578b831ce2 0xbd427c8a39115a 0x1c343ae82e307a2 0xee406c82a519f6) (w 0x3cc47188971182 0x2241a684af0966 0x2241b580bd01ce 0x3ce506800a817b)))) (q (q (q (w 0x9940598dfb1ad9 0x2ce322897d0f8a 0xdb4200836f01e5 0x1002044c0bd0112) (w 0x2f6346868b06da 0x311a044c08913fd 0x3ce4928911094a 0x53648e881b122d)) (q (w 0x17ac3118c030b29 0x5be15782ce82b3 0x273c38285050249 0x18bc12782750532) (w 0x1f445a887750c4a 0xb32092c4830f9e 0x9d63238343035e 0x9841508cdd06f1))) (q (q (w 0xdac0cc85290716 0x304193816e851f 0xa8659a890e8533 0x26dc48885971d11) (w 0x17b448b42e7923e 0x225a192c90f123a 0x27fc25a8349876a 0xc04488f11016)) (q (w 0xc9404e85ed1222 0xa9441343798b2e 0x17c25a80e71132 0x21dc406884313fe) (w 0x24242ce88af1186 0x12d46d043d18b2e 0xf44157865b143e 0x1df42ba81b90c8a))))) (q (q (q (q (w 0xde448c8a2f0f9a 0xc945c1809d0bd6 0x2a921bcce710b2e 0x27448f83d18bd6) (w 0x2c3a1f2c3790b2e 0x231402f80e709f6 0x22447a890107ca 0xde41f1891f0006)) (q (w 0x17ac2cb809d1706 0xa947388b8886f3 0x15642f5805f01ce 0x239c04e891f1226) (w 0xf44462890b06f2 0x23921e8c09d123e 0x2b9a1f2c8e30bda 0x2244058a2f024a))) (q (q (w 0x2444439883f024b 0x492282cb8307ca 0x17b44db884310ee 0x2e0c2d181f90a0a) (w 0xf94192809d1ce2 0x2442092c37907a2 0x323c48f43d1936e 0x1e044de837487cb)) (q (w 0xf961bc88ed07ca 0xf942f7879711cd 0x29ca1f2ce7106f2 0x47426045059ce2) (w 0x20d41dd83b709f6 0x22447088670ffa 0x1b6c6cb81bb037e 0x2ac43e687c70efa)))) (q (q (q (w 0x141447388df145e 0xf9402f80e706f2 0x229a1f2c5530bd6 0xde41f288b11d0e) (w 0x23aa092c1250b32 0xde40928e3914e6 0xffc47f41259ce2 0x24621f2c8f30112)) (q (w 0x23941f282818502 0x36468543e59226 0x4941f2891687ff 0x245a092ce7106f2) (w 0xc1bc89130502 0x2bf44174281824a 0xde44738e710772 0xc17382810bde))) (q (q (w 0x29cc4764125824a 0xf442a985c50b2e 0x124a140c919123e 0xda40a942e7858e) (w 0x9d6157844104ea 0xa0404481050445 0x307460d4281824a 0x23cc33d8ead1892)) (q (w 0x17bc4728125020a 0xa0404e8597006a 0x154c5c788e686f3 0xa0404e85970bde) (w 0x6e41a1844887a3 0x73417a820b1186 0x2e242a789ad02b2 0xf9c311861f078e)))))) (q (q (q (q (q (w 0x17ac37a873507d6 0xfc1dc81251226 0x165c47283791132 0xa0404e8599115e) (w 0xf4447283b919f6 0x566140809d0b2e 0x165c1988643074d 0x5640928631013a)) (q (w 0x1f7a04eca390502 0x34c429a861f0ea2 0x16143e641258a06 0x82e60d88fa82b3) (w 0xa0648c8b3b123d 0x12bc10d80c11d29 0x24642a986430cb6 0x86c35182e68437))) (q (q (w 0x9d210dc281124a 0x171453988ed0a72 0x9d63218553123e 0xa062cc859d0fc9) (w 0x244474182c701cd 0x29cc46588ed0b2e 0x249414088b704ea 0x154c48f85c50cc6)) (q (w 0x86e51c89190436 0x249445083b5120d 0x27cc1bd8cd3095e 0x19144888a3711da) (w 0x19143e689a113b2 0x23ec48c821b123e 0x2b1c48342758876 0x2fc42604281923e)))) (q (q (q (w 0x8b408e87c70db6 0x103c429840b110e 0x8a408288fb110a 0x1f3c3c9891f12fe) (w 0x39c04e89190436 0x3ec351881d058e 0x247c10d87cd0efa 0x12bc25240fb9232)) (q (w 0x5ac45042e793fe 0x13fc6024331896a 0x19742cb810711f6 0x207442981470662) (w 0x24942a985c5110e 0x23b41018201120e 0x39c17382811ad6 0x365c41d81b91762))) (q (q (w 0x22dc2e280fb124a 0x247c04e864504ea 0x1f34368877d1232 0x1dd43e387cf16a2) (w 0x18b207dc21b0fa2 0x1a8c52a421b8b22 0xabc29680b284eb 0x9d408089248167)) (q (w 0x5ba13ac91f01f6 0x41410542818182 0x241c48f84830912 0x2cc2105c27511da) (w 0x4643a342e78b9e 0x2ac3be84130f62 0x130455887cd085e 0x23ec5f88a2f0752))))) (q (q (q (q (w 0xf3c1e685f7020e 0x221c42985831746 0x1b6c4c685a7116e 0x247c2e782e714ba) (w 0x191407d8403124a 0x9d410589110aa2 0x264c1d788fa8157 0x7340e988cb020e)) (q (w 0x249417386a90156 0x22dc48f80fb0806 0x19141058275120e 0x2afc15a40ab9222) (w 0x1f405540fb855e 0xed447d40ab8416 0x9d61d8897c8233 0x22c444d842d1189))) (q (q (w 0x14cc6f284a685cf 0x2402198c49b0766 0x243a1bcc8f509fa 0x2c9c48e88f907be) (w 0xe9e5f88e7106ba 0x1f5a1d7ce0d0439 0xd2c07043cf8ada 0xf4632283430806)) (q (w 0x13f40f1827311e1 0xe9a1bcc35d06f2 0x28e42cb810707a2 0x29409343a78156) (w 0x30d40df839908b2 0x73c25084c1097e 0x1c6c5a889a7083a 0x1d4c4d086c30346)))) (q (q (q (w 0x1f643eb87db0efa 0x243c150819b0aa2 0x206445a891d11f2 0x1284051869a814b) (w 0xedc20940a39562 0x24c439380a3085e 0x1a0c1b385f902ce 0x26bc3e687530cfe)) (q (w 0x13042e786630f8e 0xea43e386db0147 0x2024439883f0cc6 0x41c13985cf11e2) (w 0x74403d86be824f 0x1e143eb850b0312 0x15447198a950ede 0x22c41f1890b14f6))) (q (q (w 0x49c423881110f6 0xde41d385a7014a 0x165c08383d106ba 0x1a8c32280ab1472) (w 0x3abc73d82ec80f7 0x49e3338924814b 0x22142d785f3045d 0x1ad4381869d072e)) (q (w 0x87a0b3c5530d72 0xaac52d419b83d2 0x26a431741a38aae 0xe0c10b41cf8c96) (w 0x74648f89250b9e 0x6e454d82a30599 0x27e432383430aea 0x744491864b0f6e))))))))) (q (q (q (q (q (q (q (q (w 0x7a40978e10842f 0x4c44b2421f8b36 0x232c17b88b6845f 0x12fc1ce84a686f3) (w 0x1a403284f48707 0x221c40e84ca8733 0x173c0e7439d924a 0x1421f2c87b074f)) (q (w 0xe36346838d0c1a 0xfae42588151265 0x3bf2201cce50015 0x10762cf80bd0c22) (w 0x462220c5c31321 0x241c48f84ad020e 0x2ac1bd89251142 0x3ca08cc20b096a))) (q (q (w 0x2ac4d989f30fd6 0x2ad2079c91f0232 0x7ec10541198b9e 0x744055c0ab01e6) (w 0x23e20e8c66101e7 0x10942dc420b9776 0x7bc0f880cb0016 0xbba0f8c5610b12)) (q (w 0xdee2b085951c16 0x24c04a81cf10f5 0x19443db89b51b6a 0x220a224c0c10422) (w 0x24c04a8343074e 0x34d4170888688b3 0xac415a886307aa 0x116416942e18ac2)))) (q (q (q (w 0x1c2c43d85a505c2 0x112432887b5135e 0x83c10881cd0372 0x19240fc8093011e) (w 0x21ec22c82cc85c3 0xb840dc885f055e 0x19343de89db0422 0x215c07f865a85c3)) (q (w 0xfa439e86d501f2 0xb44069837b078e 0xabc55d899302fe 0x3fe0478091012a) (w 0x3b340608b610e69 0x27b4441417f90ce 0xc9c39a89d70686 0x165c433887b1d9a))) (q (q (w 0x2ac2f58b9885a3 0x15c41e385951a6a 0x23c04a8ca907d2 0xac443188670ac2) (w 0x112458987348893 0x11262cb886710f6 0x11240dc817f05a5 0x6e407f885f05a2)) (q (w 0x21fc2cb88670422 0x17ac64940ff85c2 0x1e7c1f483c70b2a 0x3fc37d86f70e76) (w 0x21ec2b0808f012a 0xb8443f859710ce 0x1bec39d8ecc81ff 0x23c07f81cd041e))))) (q (q (q (q (w 0x21fc2cb88670126 0x18bc43d40ff85c2 0x25433187cf16a2 0x173c43d417f8126) (w 0xb46441817f82fe 0x1efc169c7751d8d 0x21aa170c86f0c96 0xb4404a81051836)) (q (w 0xfa62cb886710de 0x7c41bd85871b89 0xb3449f8b91041a 0xd0c74a8c65055e) (w 0xbec17b885710be 0xb4407f856103f2 0x21fc08083e881ff 0x220a07fc2d101fe))) (q (q (w 0x21fc049809507ca 0x3fc32380ff0c8a 0x191c1a18c3281ff 0xbdc42b885f04b2) (w 0x1104317410185f6 0x40432687bd16a2 0x40643d8093012a 0x3fc0808a3910fd)) (q (w 0x19344d282108203 0x24c04a83a683e3 0x28e443f887b0423 0x3fe080888301fe) (w 0x358a080c3430599 0x3fc1748883151a 0x1b403780710096 0x18aa12cc04d009e)))) (q (q (q (w 0xb4604980950b8a 0xc9c1a18ab91105 0x358c3ce89d7059a 0x1bc025806d01fe) (w 0x19140268071009e 0xb421d3c25910fe 0x12c0368d63013a 0x134038804f00de)) (q (w 0x21fc07f83a710f6 0x1914080425984b2 0xb4616f820e8203 0x2742e284430c51) (w 0x6e4049809510f6 0x3fc6b1855304b2 0x13c037804b00da 0x358a16fc04d00e2))) (q (q (w 0x9640dc80ff15ca 0x1c402582df10fe 0x134027806d00de 0xf965758e94874f) (w 0x6e40f882f710be 0x220c16f887f04b2 0xabc42f41f1874e 0x154c2ec425985ee)) (q (w 0x1b46b187c310ce 0x1c4027806f0096 0x3fc1518639009a 0x7c412c887f10f6) (w 0x96417a885684b3 0x9660f882af10be 0x12c0368a9f1ac5 0x134038804f00de)))))) (q (q (q (q (q (w 0x3fc0f882590546 0x18a42a9846a84b3 0x21fc43d809d0b8a 0x358c049809504b2) (w 0x1bc025806d01fe 0xa8c0268071009e 0x41c43540ff83e2 0x24c04a821a83e3)) (q (w 0x12bc3f5421b8bea 0xb7e0bf888304b3 0x73442f8b5d1575 0x26842a88a151616) (w 0x324c3cd89af0f3e 0x3fc444887b0bea 0x134038804b009e 0x1e921d3c06d00de))) (q (q (w 0x21bc43d8c9305a6 0xc3c3c342d385be 0x107c03489730b7a 0x13e43b985c30ce6) (w 0x17ac04e868d0d16 0x24c048809505a6 0xb7c437887b0c86 0x220c1d388870006)) (q (w 0x3b4704406982fe 0x12c02780ff1112 0x1b4037804d00e2 0x79a034c06910ce) (w 0x221a034c069074e 0x1a44378089074e 0x3b6157871280d3 0x83c0e681d310be)))) (q (q (q (w 0x3fc4448093011e 0x134038804b009e 0x276c443806d00de 0x342452c408f8f7a) (w 0xbdc42f817f943e 0x21fc3da86a9011e 0x21fc325888700d2 0xabc174408f80d2)) (q (w 0x2542fa862c841f 0x13c07f88890126 0x1bc02680710096 0x2d4443d808f00da) (w 0x1a443f864b0f7a 0x171428f887680d3 0x25410881cf1106 0x23e170887b0126))) (q (q (w 0x24e27d850303cd 0xa3207fc5c30ce5 0x12b442d41e78c76 0x846047887f00d2) (w 0x219a146c27310f5 0x2240fd88870052 0x23c43f806910b6 0x12c02782111112)) (q (w 0x1b4037804d00e2 0x2ddc77c88668053 0x1a442d802910de 0x1c4025804f1112) (w 0x190c036806f009a 0x844083886b10f6 0x2222014c08f10fe 0x12c02782110436))))) (q (q (q (q (w 0x1b4037804d00e2 0x9bc18c421b90f6 0x2224048808910de 0x134038804b009e) (w 0x21ac034806d00de 0x23c43f8211020e 0x1a4146888680d3 0x12c02782111112)) (q (w 0x1b4037804d00e2 0x221a025c0291106 0x23c43f80890436 0xc9c3228280809b) (w 0x1d4c4eb8667093a 0x14dc42f87710ede 0x13443780930922 0x23c43f8091012a))) (q (q (w 0x7c402580291106 0xa6047887f0422 0x19fa025c8611191 0x236a026c93b03ca) (w 0xfd4167404f8cce 0x7a47028a091586 0xb7464e4069855e 0x26bc4f4868306ce)) (q (w 0xa435484a901b6 0x245474188d880db 0x1be48d890d1166 0xe5c39385c90825) (w 0x23e1538d1880e3 0xbc019855116b5 0x1aa4646402f8062 0xcc1dc83e70e66)))) (q (q (q (w 0x1f441a402d805a 0xb6017883f005a 0xb6016876b1095 0xbe07784cb1499) (w 0x22d4014802b0fe2 0xc60158aeb14ae 0xce01487f10995 0x33941c882830715)) (q (w 0x60c1cc819080fb 0xa6c131800b1792 0x12340cc83910716 0xac632806b1bde) (w 0x22ba048c48f0c72 0x2e641e985eb12e2 0x22dc0488ae109a6 0x22c4632806b00fa))) (q (q (w 0x11ec247848d1bde 0xac445282b50c72 0x22d203ec1990056 0x18e40158ae119d2) (w 0xe6420240918546 0x24e01581990862 0x2561c882630809 0x24404981918ce6)) (q (w 0x228c03e81990c72 0x3394215407d8056 0x22941c286668123 0x138411e40938562) (w 0x24445b80931152 0xb0c45a810d195a 0xc9c6f783410686 0x228c0cc84b100fa))))))) (q (q (q (q (q (q (w 0xad4158863f0056 0xac452188a480fb 0x6ba048c02b1282 0xd0c0708d95032a) (w 0x1eda049c0030c72 0x24c45a864b0066 0x228c0778091116e 0xac018807d1156)) (q (w 0xa8c3f088c08063 0xe4c1f08d668067 0x324435087311196 0x15ec462807d994a) (w 0x26bc3548bbd0066 0x24c465864b0f6a 0xac1588c61056a 0x14bc01882f71192))) (q (q (w 0x642048c029005a 0x24445f80938332 0x18e401588c90686 0x152a048c03105ee) (w 0x64c0c18ee707f6 0x12c40cc802b05aa 0x6441488cc88323 0x64625881990622)) (q (w 0x16540f98e211a2d 0x664159863d0322 0xad41ea802b01f6 0xbdc3fa802e81f7) (w 0xbe01480910062 0x26bc36d8af50145 0x173c1d486630f8e 0x1512048c029005a)))) (q (q (q (w 0x295a051c48f09c2 0x132c24e88c90182 0x3bc32587b7136a 0xc417b802f0fea) (w 0x71c065402f8052 0x18c49f894b12a6 0x6e41068c5b1186 0x191c52b82cd019e)) (q (w 0x1f2018c343118a 0x1ed44d786a9177a 0x22e4019864d0af6 0x231401882b1056a) (w 0xc57088cb117e 0xd0c323802b005e 0x252018c029005a 0xce0708673032a))) (q (q (w 0x1f61a186470a5e 0xa8c28f80fb1ced 0x3ec03e88be81f7 0xac017864d0f6e) (w 0xc601782c10062 0xd0c323802b0125 0x1edc3fa849680fb 0x232401780290c9e)) (q (w 0x175c35940318062 0x2e9c13f83868127 0xb4453840fb86c2 0x3ec1c388a50526) (w 0xd3432687bd13b6 0xcbc659866481f7 0x20a434180fb064e 0x1edc3da89d7135e))))) (q (q (q (q (w 0xbc01581d10c9a 0x44c01e84f90062 0x147400584b10332 0x9045d3403d8a32) (w 0x236c07dc32f06c2 0x46c28f8925184e 0x146428e800b007a 0xc4017864909f2)) (q (w 0xc3409f80a6807b 0x69412485a9060e 0x1b643818a5b00d6 0x43435b8077019e) (w 0x2b8203bc0d313e2 0x1dc49d40a78c8e 0x305440f83530eb6 0x1b7425e82a501e6))) (q (q (w 0xa4016870b135e 0x1214724809280ef 0x131435089310e9a 0x229446b835913d2) (w 0x1dc46d88dd0ff2 0x2d443db89d7136a 0x19343da89af0f7a 0xc8a03bc02d0052)) (q (w 0xb2c086820d1c5a 0x1edc4da89690562 0xbc0518def0c9a 0x66401e84b10056) (w 0x1dc5cd80f28127 0x19343da89af0126 0xc4017802b07c2 0x28c6f780a70a5e)))) (q (q (q (w 0xf62588199007a 0x1de4928b2f123d 0x26bc5cd850d00d9 0x31fa049c02d13a6) (w 0x1af43a486b1090a 0x131472483590b9e 0x24c45488f911ea 0x26d45cd89d313d2)) (q (w 0x1ef45a887b713ae 0xa432687b5135e 0xac1f08077005a 0xf42978031005e) (w 0x274c25b403d80fa 0x22c19d40778052 0x374a045cc6d0a46 0x26bc33381270bfa))) (q (q (w 0x193c3db87b513ae 0x24e193832f0686 0xea03ac075119d 0xee01683670286) (w 0xa401d88050995 0x91409e8a048077 0x241426089e91606 0xd9c1ad803b11f2)) (q (w 0x1c6c4d787750d06 0x1edc3da87bf13ea 0xee0168bf10c9e 0xbc44f28ccd11a1) (w 0x26bc3ba8683069a 0x193c61387b50f7e 0x191c01940a38c8e 0x3bc051803a8067)))))) (q (q (q (q (q (w 0xac019403b97e2 0x28c1ce89c28147 0xbc07780930076 0x2a7a01dc03d0062) (w 0x24e1a186471af2 0xacc15a81cb0339 0x25a452b82cb0562 0x24c48c40a38686)) (q (w 0x19343db89b50146 0x3032049c02b06fa 0x2c0c0608a570546 0x28e017864d0f6e) (w 0x374053c50300d9 0x28c406811711fe 0x1ed435480310126 0xbc01d803d0c9a))) (q (q (w 0x319403140a3805a 0x28a086c3430c8e 0x28e01d8647180e 0x1edc4da89d3014d) (w 0x1ed44d7870b0046 0x38c2053c02d0c9e 0x131433386631c92 0x29c482880513d2)) (q (w 0x275c4da8023103e 0x1ed438589af0f6e 0x29e01680290c9e 0x193c3db89b51af2) (w 0x45e0a0833a8227 0xb2c1068bff1d81 0xa94581818b0182 0x5240898635014e)))) (q (q (q (w 0x17ac7378dec8237 0x1a0c340800b09f2 0x8345d3834d06c2 0x62c060822f0596) (w 0x18e405382a51606 0x26bc08986350c6e 0x46e08d864f0f6a 0x199c05382a511b5)) (q (w 0x275c08d8327065e 0x13a08dc64f0f6e 0x198a093c327065e 0x1a0c729813d9056) (w 0x62c1068ba7069a 0x30409381130596 0x275c05382a51606 0x193c3da89af0f6e))) (q (q (w 0xac04980a30236 0xec01e8031005e 0xf619784f28077 0xe6475584010a8d) (w 0x10140d780950716 0x48c1c140938006 0x199c47c88190982 0x2c7415284f91536)) (q (w 0x1c6c354848f009e 0x1ed41938def13ae 0xf432680930f6e 0xac1f081990962) (w 0x22c482403d8006 0x26d447c88b51032 0x1ed435487b70e36 0xa401687bf0eea))))) (q (q (q (q (w 0x13e15287b70ada 0xa94027856d08a5 0x175403b404f8f6e 0x275c4da86670cc6) (w 0xc229864f0f6e 0x22e13f825680ef 0x61429a84c111dd 0x45418e808b070e)) (q (w 0xcbc15889d106ca 0x13ac027807700ea 0x1c6c4eb89b50006 0x193c3df87750f6e) (w 0xac07783e1007a 0xbe01780310076 0xbc1a1807d0065 0xbe015803b0006))) (q (q (w 0xd0c202809503ed 0x56c49d88ce8063 0x2342019c67f162a 0x19fc019815b1276) (w 0xc11140339282 0x24442a882168077 0x24345bf88c6807b 0x2362027c92311b2)) (q (w 0x32ec070407592de 0x101a03bc6470672 0xcbc081407d82fa 0x2561e586d28127) (w 0x28e45682731161 0x1aca053c0290d61 0xa435a41138052 0x16601480588237)))) (q (q (q (w 0x1a82093c0290d71 0x1af209fc02d0052 0x1b020a4c029005a 0x24c20adc02d0052) (w 0x1a520c2c02d0052 0xb434e418b805a 0x67601686988323 0x31a20d2c02d1811)) (q (w 0x30e20e8c02d0052 0xb434d41f1805a 0x7de014878283e7 0x2aaa108c029152d) (w 0x117210bc02d0052 0x375a10dc02d0052 0xb40a342238052 0xb41ab41478052))) (q (q (w 0xb43f7422f8052 0xb4014811c847b 0xa401680ac823b 0x906014832c815b) (w 0xefa122c0290615 0xa464242578052 0xb401484c884c7 0xa0601486e884ff)) (q (w 0x33420b2c02902c9 0xe2141c02d0052 0x84a01cc02d0052 0x72109c02d0052) (w 0x3a00ec02d0052 0x422007c029005a 0xa407141098052 0xb4014844681c7)))))))) (q (q (q (q (q (q (w 0xa40168024851b 0xb40148206804b 0xa40168468840f 0xa4e01484ca8523) (w 0x59e014802d02cd 0x1b2014c02907d5 0xb4047406d805a 0x23e0a480a6805b)) (q (w 0x1ea14dc18b014d 0x20a40b242a783f6 0x1f343ec84c1097e 0x6440ad41658ed2) (w 0xb063ba83308567 0xb0e15289d111b5 0x23da168c6ed02b5 0x240c72a84fb0006))) (q (q (w 0xb5603a8a5a85a7 0x20e04e80831229 0x2a16ec7270309 0x2b1a0aec15d03d6) (w 0x17020f5c4830d4e 0x104a16fc5610c12 0xae407442e185ba 0xae61a980e681d3)) (q (w 0xa4611582290521 0xbd415d8b05185d 0xbc6194811285d3 0xc1e4c381b90595) (w 0xc2e2a882d50ef2 0x37d414e84990a55 0x324303829d96ca 0x2e34185890d0ac2)))) (q (q (q (w 0x19cc2e1816f13a2 0x19d4619814f02ae 0x348c056416f8006 0x58c3ae889d102a) (w 0x13b4124806f1912 0x17b400188f7172e 0x236448689151236 0xd941b58075118e)) (q (w 0xc5ce80e080df 0x5bc10c806f015b 0x19d433985c30896 0x5bc056867280df) (w 0x3382037c06f083a 0xdac1c640ad8562 0x23d20b1cb8d0112 0x3be446f416f96de))) (q (q (w 0xc3e322816f0617 0xdcc12281b90efd 0x30c06388bd01ae 0x2fdc4ce83b70182) (w 0x126c24e8b010952 0x1d4c3be85511002 0xc2a061c9a10df2 0x23c447a864516ee)) (q (w 0x2bc32d40d7895a 0x35c47789a31df2 0x35e322830f11f2 0x108a122cb6f11bd) (w 0x1be4160430b81a6 0xa6433342c18ea6 0x23d403d82448533 0x237a122c8f901ae))))) (q (q (q (q (w 0x23cc04e8aa307a2 0x382187c8f50a5e 0xd0c0188ecb02aa 0x35c18783118c86) (w 0x612122c2450a5e 0x19142a4430f8bf2 0x23bc06b83198562 0x17ec1124329848a)) (q (w 0xa9c0b788de844b 0x914477834311f2 0x30474a88bc82df 0xb6447981b705d2) (w 0x35c4548b6f11f2 0x39c12288ef0156 0x237c322816f0652 0x6dc06b807a836f))) (q (q (w 0x6dc7568892836f 0x23ca0dbc24511de 0x173c2e288f905b2 0x6dc0b7824511de) (w 0x17a0b7c8f50c8a 0x2244e88cd700fa 0x4ec15a8d4e80fb 0x7d209dce6308fe)) (q (w 0x4ec042836f02e2 0x80c0b5413b80fa 0x365c6b588930402 0x1b445a88775096a) (w 0x1f3c3e888df0efa 0x198c55181470f9a 0x35c454880113fe 0x173c0b7808911de)))) (q (q (q (w 0x51e04e88f311ea 0x23c20b8c46f03b5 0x12d42cb88930186 0x198c5b787cd11be) (w 0x13e43228a3913fe 0x5bc2e78147002e 0xc4401d40c391ea 0x30c47c80d70112)) (q (w 0x192c47b40c382de 0x171424340d78186 0x2464523891e828f 0xd0c0668678836f) (w 0x7d62a889dc83b7 0x13ec05580030185 0x2402101c8ff0a06 0x340c1c5424580f2))) (q (q (w 0xa9e15a86eb078a 0x79a023c0471b4d 0x9d40e281a900f6 0x11c15a82cd12fa) (w 0xc08586450ac2 0x26c76441a980ba 0x80c21d855300f6 0x71600180ab0c8a)) (q (w 0x6e41dc89bb1875 0xb3476481e78182 0x6a415a8597059e 0x13e408581c5008e) (w 0x9cc72786450cc2 0x6a600180ab048a 0x80c04e85530929 0x2b6476441c5848a)))))) (q (q (q (q (w 0x7bc3e280c100f6 0x322c157834d1576 0x714180864503ca 0x80c2a9809d0b9e) (w 0x393c33d8bf10876 0x2fc42c6824504e6 0x42c02341c58cf6 0x29ac5c881e4808f)) (q (w 0x16fc2f58265047e 0x2ffc7178bd31a3a 0x9d4320810b01ce 0x1084193805d0ac2) (w 0x2ac2e781a91bde 0x191402382b5048a 0x13e400b8bf10cc2 0xcdc18481e4808f))) (q (q (w 0x136c0438d9d022a 0x1f1c38c804715e6 0xd046f786650842 0x2ac2e781a9064e) (w 0x5c5f8810b01ce 0x714023c24509f2 0x6e42268b3c80bb 0x15d41d980c108f6)) (q (w 0x102424d849d15e2 0x1df43a987930b56 0x2cec2a987cd0f9e 0x174055800309de) (w 0x171c04e86610bc2 0x11e0238203048a 0x2244828b771239 0x5c45bc405d91d6)))) (q (w 0x5c3038c2b00be 0x323c5af8917078e 0x8cc3aa895f0e72 0x224482805d121e) (w 0x106a02ec91d11d6 0x5a0b8c36b0112 0x16740b1c17102c6 0xb8c05d0b2e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,104584258725185665296932883),(1,2089179),(2,136904835817669),(3,124828527693253172456595547),(4,8120746006),(5,13825851550),(6,71032915316048296867553438),(7,7261949423250124055141308009209860),(8,981874339568910491),(9,981891931754954907),(11,140204444573918),(12,69826371084310),(13,153941828894725),(14,22972025817643301749407765),(17,115463853326510728799469599),(18,567654465922341199449848743887566182514692),(19,77078208537454236826910902),(20,614054530138126393590352691218),(21,13490266265),(22,1787965339641208836),(23,110513133658233),(24,16979919008),(25,67707889516604965920907374),(26,16711360624),(27,873798943896756375),(28,6936836652629520279874186728685592),(29,140204713001184),(30,1144050660230021228),(32,145138219417609),(33,145140367032329),(35,136904231067743),(36,119307280187489),(37,1135017069474881590),(38,14094321378694710280251),(39,76775940166519693622837342),(40,123160269275287),(44,1842014031989407748),(45,15906611389),(46,1148556460156321916),(47,17114710203),(48,76473192175777967219425434),(49,9335151508813493272732),(51,22818652272),(52,9003056070090022117545),(53,13691617436),(54,15237582613717503426564),(55,9408979024653414006904),(56,118781573954090989240541253),(57,13208985778141923311654),(58,1116994974384062515),(59,76472823227385694146412714),(60,7516987487),(61,139654688481448),(62,17114800315),(63,873801142920011931),(64,127007418933417),(65,128651384258671),(68,17114800353),(69,11879669928),(70,16980222140),(71,23576857594774246886965252),(72,4686036006804363370500),(73,102816283967647),(74,56631157661716),(75,8781713157805590405283),(76,186929594531908),(77,134153035857993),(78,16712024175),(79,1540371272574967899),(81,1035920281795797032),(82,8523323608042938187929),(83,1747438439814627332),(85,17047691390),(86,12752216234),(87,76473745618636425456582825),(88,106663500800149),(89,9187519004478375526552),(90,9187537021625664159913),(91,1139544861982818491),(92,116011497177239),(93,8117553791813754970268),(94,17114710241),(95,1697926886896443486),(97,16711893082),(100,16980435113),(101,106663500783765),(102,139104127606953),(104,128654538793125),(106,306275562664648712),(107,25234718810),(111,10256632915856673923090),(112,9335151502766045102236),(113,7464808181607999058473310184767492),(115,16711630906),(116,100616455348376),(117,837759151493054619),(118,17114259622),(121,17047715966),(123,2509009409349003673608),(125,15772115119),(126,113262516986030),(127,139104597016685),(128,139104932479140),(129,846779546229620895),(130,16980582619),(131,16711991515),(132,1747458785141817348),(133,16711901371),(134,1139539913106325657),(135,67405584256698522396713096),(137,1769956437951479812),(139,479174404017772996039499684551833493372949),(140,68727060881481),(141,1783467236833591300),(142,225328059175747842285173432324),(146,106390158162094172878413849),(147,1823999633479925764),(149,140203505017057),(151,1040442027123564713),(153,986394983572717723),(154,1148518522240229545),(155,1148547663124029642),(156,846779545894019226),(157,1148554808808243355),(158,25503285373),(159,224855362748446),(161,1891580569482674205),(163,1630365194696581162),(164,213860246470686),(165,10403119253),(166,13356577745123197026346),(168,846771299221217429),(169,9003020012154132873368),(172,1715924790449463321),(173,217708537167902),(174,140202766614686),(176,14094609578827983323160),(177,1148554809613672616),(178,126941897095532422145433604),(179,4036588706510639401915147547395314026906009604),(181,106395802739648596984143880),(183,139654688620634),(184,9408974521602804211836),(186,945862965437661194054922133599),(188,14631264439),(189,22819086523),(191,22953320631),(194,215509513912350),(195,1630372891680661578),(196,1585320401456832537),(197,1751936541212688388),(198,1297089471455674396),(200,1787965338231652356),(201,1013414381441319071),(205,8560329682332281020580),(206,1769950939722170372),(209,27716444195),(210,63478344985927296229721284361404514308),(214,1049442078613086368),(215,103365368651936),(216,855787295844130979),(217,103915862737067),(218,1067474620473893042),(219,9371999901034610196536),(222,138551887888453),(224,1315075283132653602),(225,71335294173751263377039523),(229,130303403532450),(231,544997684567212080),(232,1765480878152605755),(234,139104597410017),(235,1040456320439091348),(236,186932010745952),(237,1139544861647274153),(238,1324112719359836199),(239,123160269250711),(240,9002812841073782751383),(241,9372081016405639307359),(242,123157516902454),(243,90719709397065),(245,4169459615997507649609),(246,1585453992321466445),(248,61146779990770796011112817503074746372),(249,216060678782980),(250,544996034964021289),(251,235231579674516340720154148868),(253,136904298799273),(258,109961363890200),(259,2877975834164675854366),(261,12618707973378721939526),(262,11476992165),(263,16980041892),(264,31132459499919444575141892),(265,126044610579306241390559253),(266,186930399985718),(267,2804202359321729925138),(268,130306960507068),(269,1022576859977044981695816359966),(270,9187518984687166226584),(271,1040455772226904233),(272,22817251353),(273,4021732515179359600644),(274,4685981960857706684457),(279,113945944534685603877838852),(282,1148557009912381608),(284,139103322218685),(286,213861655527428),(288,2804179850669911670788),(290,15033303135),(291,1053939631262097570),(293,463922442625540121),(299,23576045938027306682605586),(300,139104932864201),(301,123709890977964),(303,97318457376933),(305,14316384837784073363460),(309,13135135732757382963254),(310,229256563482679),(311,463924094040612896),(312,1914091971288031279),(314,1121520566727491746),(317,140203505017015),(319,3813849391712723258553753186825109189477761028),(320,22971214066320769101824004),(321,2545848859249099292676),(322,1148541612789784753),(323,16979894421),(324,1724940786200199241),(325,108211996414532599434461257),(326,2576101250941131395784070798860322),(327,1148541612319899801),(328,264946674236744958718098243588),(329,229256563195908),(330,9372080964728391524414),(332,1711502011101323285),(333,22972025741072761161400324),(334,42374091862917976071549358920328134824),(336,1144052859253260399),(339,8670969634169906741427),(345,23576488659887275137712132),(346,1589427),(347,12550856870),(348,1121498570319978551),(349,11437553315291949621273),(350,13020651699),(351,628949709146617444208074522718),(352,129672827357132916725129310),(353,9408974469368685977651),(354,2891849),(355,16980582587),(356,106392851643434112293519414),(357,12617810068),(360,162183199965214),(361,136354475212895),(362,15238127599858473697378),(365,1878054924911566887),(366,181974409265182),(367,1058472919918264490),(368,32039412254177979615526942),(370,93695551495308344738373654),(371,55012323583091363724116027),(376,118781573805462854547243012),(377,1103509467558240425),(384,115759259423086409079865403),(387,1603384831369904231),(389,680113370305486945),(391,14462819373070820950046),(393,229255087153202),(394,139646433468537),(395,231454378778679),(396,136904298684584),(397,4612194985665668849737),(400,572019282264277054),(402,1135035764393869423),(408,871613163359315688320211361886),(410,13691756731),(411,13825925270),(414,13135135732753557717028),(418,139104597401825),(419,139104597401820),(420,69518843001051667923476571),(421,139104597393565),(423,563012082338611225),(424,17114685665),(426,1720444883556589615),(428,1720444884227645487),(430,1144052859254079584),(435,210015244501039),(440,846849518089057872596246782021),(442,186934024011902),(444,9371765736944067092537),(445,71032915189934861306871966),(448,207274989125758),(449,856757873995938916016706437124),(458,572008833682432025),(461,12027736557651680100423),(463,15680173856103229587523),(464,13356212885382383886439),(465,1135043461243666541),(466,115460680752311702836215902),(469,684613671330455607),(470,819738703186231353),(471,9187518993483259248792),(472,14698569890),(474,563012082338586649),(478,9371765728147974070329),(480,1040445327000658083),(481,1058449279075770522),(484,188022797180995),(487,25703718962),(489,38387564223372723652878391),(493,5172640918833043056620468260036762),(494,1144052859253768250),(495,572019281996030043),(497,16711024664),(498,16980041849),(502,1035937872303890526),(503,1135033563357372488),(504,194080178323581),(505,1062978719843999914),(507,103366643761306),(508,12618410716013783662650),(510,139104932864153),(511,1540300897656430617),(513,140202833723566),(514,103365637111968),(515,131406673731742),(523,1076488969238872287),(534,4685896365526483279897),(536,1013430876397707417),(537,140202833535153),(540,140202833535150),(541,16711901353),(543,1148541065248620702),(544,2072685),(552,140202833592494),(553,1135030266030424159),(554,579412160151541580048496410718),(555,210015244394575),(561,22952140879),(562,136904231682200),(563,140203236507835),(566,140203773485214),(568,1144052859253489688),(570,140203504967863),(578,12396644407632502292552),(585,9371999941720903434366),(586,314474553079809162433905778743),(594,139651399532613),(598,16711999657),(610,68727597539384),(611,13355938164705535516714),(614,9003078582589929660564),(635,66527366176823),(643,9003047036501145976984),(644,1720568580225638431),(650,210015244656719),(653,227057674412063),(655,16980467937),(656,9408979016955557527610),(657,188022998360095),(658,9187537021626872160425),(659,139653010940122),(660,123707810250905),(662,127005875265688),(664,4685968444563615367218),(669,69827109281854),(671,14094924830806597451855),(687,231454378844210),(693,210029673177119),(699,1148541063033970846),(702,572023680512254008),(703,112161528709268),(704,1540331686398222399),(709,108208159068432950658654246),(711,140202833567918),(719,140203236532414),(731,1585336894333083728),(741,23891632205),(746,208915598811213),(752,16913375466),(753,74959009166791254198411319),(755,1067481769648562348),(756,16913375389),(766,9297996782744386895935),(778,1486240109874995269),(830,76170812710020874918305886),(849,16711950537),(852,3383639),(855,3318025),(861,28454961202),(865,28253634610),(867,16376094884),(877,3383643),(878,3416379),(881,7140254965627992685163593399992324),(883,3219749),(887,9003078564447652118680),(888,140203706269879),(889,15200369340858342080520),(892,3449175),(894,3186987),(895,38387453497865136886964274),(899,136352864600133),(901,3383607),(903,3449143),(909,3416411),(912,8523669583),(915,3219787),(917,3187015),(918,138550948339770),(919,3252551),(924,3481929),(927,3187019),(937,3449173),(943,572015983461122070),(947,8120770580),(954,3514721),(957,69825498497086),(958,3449189),(959,1603343596327903268),(964,495452590437023814),(966,2974053),(967,3416427),(969,3481963),(976,9298212978621143834748),(985,1071985919098699949),(992,188023401357391),(993,1121530463137636505),(994,1098976176888889492),(1009,14094366437785627254856),(1013,16980582616),(1017,8389599292),(1023,1062978720179380399),(1025,8781708649254872268968),(1044,1720444882952609847),(1045,15704498285),(1046,128655075156022),(1048,67705454150023187836395575),(1049,10000212036),(1054,918838790138970266),(1056,13355951675504417628234),(1058,14094366416893698367582),(1062,1612358492768493606),(1064,115459278781731209726378008),(1070,10403119255),(1086,1612358492768493638),(1088,8670987650768714547362),(1093,819747501359702073),(1172,139101912580260),(1173,66527030607922),(1181,1720444884026351671),(1182,12752216218),(1183,139104127639708),(1184,3137657),(1185,2809977),(1186,3088695),(1194,6912983113),(1197,572011035054530615),(1198,11437260579666835947545),(1199,3481957),(1200,59380205125682),(1201,195720318304323),(1205,3481959),(1211,139103053430941),(1213,13356212885382383886434),(1215,1630365194897940522),(1220,123158725075040),(1222,3383655),(1224,2072812),(1225,12282282134),(1226,3137604),(1227,572015983461122098),(1230,1612476690000003151),(1231,24093073464),(1232,3449191),(1237,544996034964373574),(1239,3383679),(1242,3416405),(1246,3514709),(1248,16980213949),(1250,8120729656),(1253,12752183446),(1254,1720444883154198590),(1255,1585329197751713865),(1256,17114292378),(1257,2785285),(1258,68727597793340),(1259,3416445),(1260,136905574113449),(1261,3481897),(1262,4464607518428148195369),(1265,2072796),(1268,27717001295),(1269,1603350194404778020),(1271,104466222637210),(1272,210015244378174),(1274,3449209),(1275,3514649),(1276,3416421),(1277,25703719020),(1278,66526762287160),(1279,2040024),(1281,544997683829129289),(1287,210015244525630),(1288,1148521271623344282),(1290,1612358493171146790),(1295,17114259606),(1297,1098981675117592649),(1299,9297731038479192408132),(1301,16980541660),(1302,1477242806694649864),(1303,25502392433),(1305,23892639749),(1306,210019539738721),(1308,2040040),(1309,27716730950),(1310,1071985919501590726),(1312,572025879535648830),(1313,1720444883153936439),(1317,69827109306430),(1320,991237),(1323,16980000916),(1324,17114579127),(1325,27716763698),(1326,68726725296178),(1328,3448852),(1336,66526762172438),(1338,100617059377302),(1342,122608030015637),(1344,140200014905504),(1348,25502392427),(1352,2785353),(1353,138554371711148),(1357,27985199154),(1360,8121049138),(1366,1135017065582485575),(1368,68727060840516),(1373,12752183462),(1374,69826371108884),(1378,1071980969685131373),(1381,1720444884228071521),(1385,59380204978212),(1386,210563725279268),(1393,66527702040612),(1398,66527030747172),(1399,17114579055),(1401,67103500542403732950991004),(1402,1720444884228071518),(1404,1585329197751689289),(1405,991309),(1408,188022797033497),(1409,8120631316),(1413,13208364209366475661353),(1417,3416137),(1420,855787295844262058),(1424,563003286043983904),(1425,572023680713678942),(1426,68727597793336),(1430,103366643867802),(1431,68727597834296),(1434,1144052852139614311),(1439,508963389252026441),(1440,4685968447312663109705),(1443,8389599345),(1444,991305),(1447,991300),(1448,3481969),(1451,572019281996005426),(1454,210019539738734),(1459,103365905481791),(1460,1657393389933281360),(1462,1585336895406874697),(1463,8389533769),(1473,15705358435),(1475,139104597278907),(1477,186930400018490),(1482,188022797246543),(1483,139103322218668),(1485,210015244181535),(1486,15906717853),(1487,1040435979809603753),(1489,196819964190758),(1492,1058450378654703779),(1494,1148547113099706558),(1500,7464694291124384699911276423692335),(1501,188025011920966),(1502,1720444883153936415),(1503,1720444883153903647),(1504,11437481256048577101871),(1505,77077544409609045745655966),(1507,1067481766225600674),(1508,16980476092),(1509,1004406083547447455),(1514,210015244476478),(1515,572023679236948024),(1519,127006143865001),(1520,1603410125238370400),(1522,140203504623791),(1523,12618716983880202780784),(1524,1008928922883293336),(1528,139653010899039),(1529,208924122595430),(1531,2785357),(1534,194072325922838),(1535,138554371735773),(1536,1720571878760570927),(1544,1540300898059083801),(1546,11437553315291949621270),(1551,1008908579635978298),(1554,1720444882952609823),(1555,4686017981958144327735),(1558,14093884491596093153335),(1559,14093884491596361588791),(1561,1139544861915447452),(1565,195720318099492),(1566,136905574113481),(1567,1720568580225638479),(1568,136355146301539),(1574,188025011970070),(1575,208915598368813),(1576,188025011429401),(1577,180324806475784),(1581,66528037658660),(1582,188022796754963),(1584,6863008542919232012345),(1586,134151694164121),(1587,1603350193733214249),(1589,103365100150937),(1590,1558297154224087069),(1592,873798943896707223),(1596,23019143218),(1597,210562987048985),(1598,1711436585461309485),(1600,208915598368797),(1604,229255355883570),(1605,1720444884228071486),(1607,195720653922377),(1608,1720444884227678255),(1612,572019282264440900),(1617,1135026961388634207),(1618,1720444884227989583),(1621,1720444883556851791),(1623,11437233557518980341782),(1624,8744810636617775857818),(1625,102262970884154),(1627,4464621033075992297528),(1634,66524211814425),(1635,22817513501),(1641,1121530461124108441),(1642,4612194984565418999881),(1643,17114579131),(1645,22817677389),(1646,131403519197352),(1647,4169446102447027535913),(1649,1139515171880190122),(1650,17114603679),(1654,1540284404982013977),(1661,3416132),(1663,229254751510547),(1666,188022998654998),(1671,1720444883825385534),(1677,572025879401340950),(1681,188022595510297),(1684,846779546229661850),(1685,140200014823574),(1686,22951878678),(1687,68727060881458),(1691,1878054924911599659),(1695,1860056471602421815),(1697,544994382743797815),(1698,572023679639576631),(1701,8120975410),(1702,210015244632155),(1704,572019281996030025),(1708,23891640325),(1709,17114652847),(1714,14094150241908870217838),(1715,945889565199456730110275158082),(1716,60480388128841),(1718,107212853936277),(1719,134705141178527),(1720,139100973129898),(1726,227057674887247),(1728,3615841092413986062361),(1730,11437553315291882373142),(1734,1035911485702774808),(1736,25503309949),(1737,124807321936022),(1740,14094348402495188885598),(1745,66527030632503),(1746,16980476124),(1748,1657386792527847503),(1749,7464758664006353824778966415245360),(1756,107212988154007),(1776,1098981675118059672),(1779,136904634073241),(1783,1671357),(1784,1040432131183288470),(1794,127006345191593),(1795,7342702750563246543845719276347490),(1798,13825990839),(1801,139104060408012),(1804,1148518521434792089),(1820,138554169589859),(1822,126457259884615),(1823,1135035757280305188),(1828,208930027315229),(1831,1035951068121186399),(1833,1144052858850607199),(1837,1603420021513486404),(1843,1720501516526149694),(1844,990912328102305951),(1848,16913350765),(1849,1144052860462088312),(1855,208922913775676),(1858,837753097467387927),(1861,13208377722364716572713),(1863,1098999817059991709),(1866,16980041876),(1867,71334925378498971968291012),(1868,1720444883825385569),(1869,1098981675118207145),(1874,8707921672961711890605),(1875,1612358492500017231),(1878,16711950489),(1879,1040435979809603759),(1881,24361320498),(1883,4685981960860928294960),(1886,103366643826863),(1889,123707676033177),(1893,16980467932),(1896,89620667891861),(1899,139100771705001),(1901,208919692550202),(1905,103365435744404),(1916,136905573867689),(1928,824257148703932567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474167 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7409d82c31535 0x154425a889f1602 0x165c48781711192 0x27fc001805d0b3a) (w 0x28e4044800308a6 0x24140f189ce80bb 0x121402c874c8277 0x4ee162813a80b3)) (q (w 0x241472982891485 0x1e220b8c91d124a 0x15445568ca3166a 0x174492890f020e) (w 0x24720e2c4ad0353 0x63407c413b8276 0x1c440f989f70dc2 0xa9460a8d810a2e))) (q (q (w 0x42c07385fd057e 0x249406a852f1032 0x36407b80c700ba 0x11940de88eb007e) (w 0x23240e288b505ea 0xc6415f40d5913e 0x249423280d51946 0x23aa06ac1c500ba)) (q (w 0x354259805d0276 0x5c407340f793fe 0x35425980f70216 0x23ac02e88c913fe) (w 0x1dec1e3837a81ab 0xbac4c9834d01ca 0x158413a80b303de 0x249448287a1016a)))) (q (q (q (w 0x354157810700ba 0x158413a40e59d5a 0x1d544af8c8f122e 0x14b43e280c1093e) (w 0x19140de88eb01ca 0x41c06a891d055e 0x328c51340e58876 0x3940de805d124a)) (q (w 0x158405940f7922e 0xabc07b81a9016a 0x3ab409d40b381aa 0x17447580e50166) (w 0x17ac51e809c8167 0x1fe03f831e816b 0x3563ec82c10fb9 0x39602e807b0165))) (q (q (w 0x4bc6f8830b122d 0x2cc02e89250a4a 0x12741db821281ef 0x1be44da87d90936) (w 0x35433f40f98eba 0xf1c44f80b5096a 0x232407c820b1602 0x24141ef890f01ee)) (q (w 0x328c072859d03f6 0x249448e80b302de 0x10ec03d40b580ba 0x17605a805d0166) (w 0x8a414d40b384b2 0x61205ac40f0816 0xc140ce86870a26 0x144c29840d5855a))))) (q (q (q (q (w 0x44a072c1d1030a 0x296c3a780e50442 0x8ac116822901aa 0x16b4206840f0816) (w 0xd4c41640d58b56 0x812072c9610a62 0x1f5c3c9802101aa 0x171454d86bb01ca)) (q (w 0x2bc22a82e70aa6 0x2ac07383fd0a1a 0x369206ac089013a 0xc429685430396) (w 0xff410780af0b46 0x79a057ca3913fe 0x40452b88bb105a 0x2bc06a82a3054a))) (q (q (w 0xd1407389ff1472 0x224082816f0c86 0x174163805d0166 0x1474268800c815f) (w 0x361d885610a32 0x2ce6b6806502a1 0x3564808b6f11c1 0x379c07380471061)) (q (w 0x19841ae859d00fa 0x28e42cb88fd0aa2 0x58c45f40e581aa 0x16742cb835d01ca) (w 0x35606a86611472 0x1be44eb8a2f17cd 0x3782072c7d90fae 0x3de49e832f0562)))) (q (q (q (w 0x214441483b51189 0x3dc05584fd01ce 0x13f40728683069a 0x334c06a80ab0186) (w 0xd3c46240e58c8a 0xa941e74101872a 0x11c080888d10a2 0x334c072810b01ce)) (q (w 0x1ec05580d50c8a 0x173c01a8be681cb 0x1f5c37c89d70cc6 0x2dbc46241018fb2) (w 0x2ac02388291176 0x40408580e701ca 0x275c51780668203 0x4be3ec87d70ea6))) (q (q (w 0x2044462875302c9 0xae209dc4fd00ce 0x273c08a88bb127a 0x1f4436d87750982) (w 0xd3409d8a2f0f8e 0x2ac27e812f0d06 0x35408080c301ca 0xfbc4aa83ec81cb)) (q (w 0x3e462641018cc2 0x399c1a689cb01a6 0x30c02380e50156 0x11c463d80d5020e) (w 0x354330810119a6 0x273a080c0ab008e 0x272c47180d317fa 0x399c33f834d0bea)))))) (q (q (q (q (q (w 0x29844eb8298825f 0x39409dc7d90fae 0x3d40dc86f282a3 0x141c01f8a3b039a) (w 0x38f455d826f012a 0x242c01a83e31162 0x399c097834d11ce 0x30c080807b02a2)) (q (w 0x11c06a80ab020e 0x7844e5403f81ca 0xabc341852d069a 0x11ec1f885b6812b) (w 0x149c21283d908f2 0x7bc13a8c710186 0x272c55d80a50ac2 0x19fc1a685eb013a))) (q (q (w 0x35405580950d06 0xfc07282af008e 0xfc25680e50276 0x35bc21f403f8c8a) (w 0xdac32d80958d1e 0x58a07ac03f01cb 0x28bc01a41019df2 0x4be54887530f9a)) (q (w 0x95c366807104e1 0x12fc217815f01be 0x126c25487c118ba 0x1d4c37c8a610db6) (w 0x2c843e687cf0f8e 0x30c06a80350cce 0x11c16b803f0006 0x12d409788e301de)))) (q (q (q (w 0xbc4073407181ea 0x45406f8a110d9a 0x130429a842f02be 0x331c2548c5d097e) (w 0x298436d87750936 0x1f1c3e887530df2 0xc06180d50f9a 0x3bc02382d7007e)) (q (w 0x3d425a812f0ffa 0x1245178071064e 0x402024c0f501aa 0x12425c836b012a) (w 0x12e2024c03f01ea 0xdac0728095187a 0xfa038c03f0092 0x162470c40df94b2))) (q (q (w 0x1a2420380950cb2 0x12403880df0d1a 0x12601f836b007e 0x297418d855311c9) (w 0xa94013882b013a 0x39c025847308de 0x198401a805f02ba 0x60c3e1804901aa)) (q (w 0x2392013c03f0d12 0x7ac02587cd062e 0x5c023813d1056 0x119c073803515de) (w 0x35433087c3004e 0x5e3228049007e 0xe3c1c5826119b9 0x2764347840702ee))))) (q (q (q (q (w 0x191400b803f0d1a 0x27fc2cb84b8802f 0xfa00bc0171472 0x92c44d402780fa) (w 0x39c48588c5006a 0x17e1528d2e806b 0xd22038c3b51119 0xd4073807100be)) (q (w 0x12400b8047004e 0xfc06a80030186 0xfb402f804a807f 0x39c4ff803f096a) (w 0x5c0238027006a 0x5e33080d50092 0x5a013c50d0121 0x26bc6a640358d46))) (q (q (w 0x27ec5ea403f8f8e 0x198454883ee808f 0x12e5ae821c8093 0x230c45d85530135) (w 0x39fc49d83270096 0x22405587cd0fb2 0x41c4ec80351d5a 0x42c0738645002e)) (q (w 0x24ec1358d648097 0xb3405982b480bf 0x122c74b40718596 0x26bc02f83af0832) (w 0xc9c6f786650f8e 0x1df419e81b900e2 0x198441585e10096 0x3ab401a80890156)))) (q (q (q (w 0x41c4ec8a39000a 0x42c0738645002e 0x2147348192800b 0x2ec320800d15e6) (w 0x37bc1a0825b0842 0x3b4413a400d867e 0x65c2a082a7059e 0x3ab40068071035e)) (q (w 0x41c4ec810b13fe 0x274002400d8c8a 0x3600b800d000b 0x239c1dc89951a99) (w 0xfe01f86630b9e 0x3e43a78d230435 0x26c286849b0aa2 0x173c44d88e70772))) (q (q (w 0x12e3338663064e 0x126c1dc802711cd 0x12c3e6875313a6 0x30c01f809d0b4e) (w 0x191404480ab001a 0x3600b80351d5a 0x1263e687530091 0x191433383271445)) (q (w 0xfbc006863d0a9e 0x22405580350cc2 0x2ac01a8049002e 0xfa024c0170112) (w 0x1242b0809d006a 0x5c04480ab001a 0x30c2b08004802f 0x160068049002e))))))) (q (q (q (q (q (q (w 0x15942b180cb03ad 0x5e0c88742801b 0x1dd43da89af0a11 0xd7c1c540358f7e) (w 0x18201fc199065e 0x1dc747814f0356 0x191c19c82b101c2 0x69421a82228093)) (q (w 0x50c29986630cce 0x12e3b887cd0fb2 0x100a02fc005015d 0x18605e86110c26) (w 0x23a038c00500b9 0x193c3da89e9098a 0xb8c0b68a7080ef 0x2e5465b407d81ba))) (q (q (w 0x1ef45a884631b52 0x296a044c7b50d52 0xb61db856f005a 0x902047c55d0321) (w 0x14fc0124091828a 0xac44940258aa2 0x26e06188f705f2 0x2760618b4711ed)) (q (w 0x2ce648814904c5 0xe1c0a98173066d 0x179a05dc2af1c1a 0x191c4c88a2b04ce) (w 0x35647c80bd8a3e 0x30c47b802f0ddd 0x1e044de809881bf 0x37c46f8c8f0772)))) (q (q (q (w 0x278c4c8834b172e 0x23cc06a820f11ea 0x23e4323851f0686 0x35628a80b28133) (w 0x2c9204cc09d0131 0x26447a40df8b86 0x3961b080fc8133 0xdac69581810aed)) (q (w 0x1245c340f583d2 0x368c46740498c8e 0x2642a985a70092 0x12645e80c311ee) (w 0x83c0dc80ff15c5 0x154c1a186470092 0x23e2024c0c311ee 0x1edc4eb8049027a))) (q (q (w 0x30c47b85a70c96 0x356c064829c8093 0x3e632385610c0e 0x27e407c830711e1) (w 0x55c2e187b71d2a 0x278c07089910c96 0x23cc32380c311ee 0x12604c83430092)) (q (w 0x23dc16782b10065 0x2641a186470186 0x12447d88f10bea 0x26c58140f991ea) (w 0x1b1c0dc8aed11be 0x30c47b85510066 0x17d445e80990c8e 0x23d402488fb11e2))))) (q (q (q (q (w 0x672019c0f90182 0x7d445440a18142 0x23dc47885f50066 0x12447d88f50186) (w 0x45c29a4033917a 0x2c0c28d8b011406 0x23ec04c88ef17e2 0x1ed435487b7136a)) (q (w 0x23dc32987bf0eea 0xbdc2bd80f98186 0x12445e80331152 0x3f606188f711ea) (w 0x280c46f809b01f1 0xcc2bd80fd17e2 0x23bc06188f7117a 0xce02488f50132))) (q (q (w 0x12a40698a351395 0x35c3da89af0d52 0x23ec04c88ef17e2 0x23d2019c0330092) (w 0xce01988f9013a 0x1a34203817d07b5 0x126199836519ae 0x12aa04cc3651759)) (q (w 0x5c208409b85ca 0x2761418b4e802f 0x61204bc569012d 0x2ac491407d80fa) (w 0x30e07388d88157 0x6ba06bcc790951 0x18f400640e7835a 0x16b414885aa801b)))) (q (q (q (w 0x3f6001803281f3 0x1ee03d859d1471 0x16742cb823500e1 0x12e203dc07b1472) (w 0x1402e87eb015e 0x39c635400580f6 0x17c32280e1032a 0xd0c51c8105000a)) (q (w 0x31c141400580e2 0x1e6202ec49b093a 0xaf403f405f827e 0xc260803280e3) (w 0xe001817880f7 0x236203fcd051209 0x2be00288c70bc6 0x31e48784f71191))) (q (q (w 0x2272070c0051219 0x1447440e7800a 0x406002892081ff 0x231a082c0051235) (w 0x1448a4107800a 0x45e00284ba8217 0x240a097c0051029 0x14459413b800a)) (q (w 0x5160028e728287 0x1c1a0a8c0050745 0x140394153800a 0x5760028c4080e7) (w 0x13a01ec0050079 0x14014404f800a 0x1d600280748053 0x1ba0afc00505a9)))))) (q (q (q (q (q (w 0x14169406f800a 0x247433e8100800b 0x59626f803282c7 0xca0b7c4db0065) (w 0x3184061417189ae 0x5e6528812e82e7 0x23202dc05b0431 0xac4049408d8686)) (q (w 0x5f632581008127 0x76a00fc01f0501 0x38fc08041838c8e 0x65639680c2831b) (w 0xd2a0cbc2690ddd 0xbfc6cc41a58c8e 0x64e04281928353 0x402063c0c70201))) (q (q (w 0x14c07141ab852a 0x38e1d8803280a7 0xca0d6c4210065 0x109c01941af8852) (w 0x75e2708032838b 0xca0edc4e30065 0x146401941e189ca 0x79e28e803283c7)) (q (w 0xca0f5c4e70065 0x4c401941f589aa 0x4b609680328263 0xca0fdc4cf0065) (w 0x4cc019420389d2 0x81626c80328267 0x4a019c4dd0065 0x12f40084013897a)))) (q (q (q (w 0x82e25e84f08023 0x2fa0cbc065032d 0x15402940bf8a06 0x15662e838280a7) (w 0x156c354898d001d 0x77c50f400f8f6a 0x18430381370de2 0x171c08241378b86)) (q (w 0x37c400641df8216 0x15942b182af18e2 0x3a405c82ee8427 0x3a609b8e708173) (w 0x167c07481370075 0x191c0ea403b86d6 0x1304155811c81d3 0x12fa08ec71b1536))) (q (q (w 0x47638d811d081e 0xca09bc44102a1 0x1bfa0a8c17114fa 0x4c418f41d580ea) (w 0x87600289968433 0x3461fb8d2901a1 0x88e00980110195 0x71c119c1eb00d5)) (q (w 0x91a0a7c14f0022 0xadc75e83890362 0x12a0d8c35f063a 0x52c06841c789fa) (w 0x8ce101823281a3 0x2c211ac2270159 0x78403540b18026 0x454191423f83ae))))) (q (q (q (q (w 0x1c6c08e84c10186 0xdc45a7411d825e 0x906253815b0e5e 0x1532019c12d0065) (w 0x43c2a34247972e 0x6b40b8410f8222 0x7140f181708223 0x95e11f80e30497)) (q (w 0x3b0a12cc1c50b71 0x2ca12dc29f04d2 0x111412342618a2e 0x6642f0825b0bca) (w 0xd14336810e848f 0xd4409d410f8332 0x4ec0028cd484c7 0x99608080ff020a))) (q (q (w 0x99e06e80db0051 0x26bc4f48b9b0309 0x9ae0d6806a84d3 0x3b0c33b829f172d) (w 0x9ae13585b884df 0x9662b0860904b1 0x1c2138c5fb061d 0x6b4072800b066a)) (q (w 0x25c2dc81c5035e 0x2a038c7ff0ac2 0x18e430480e50432 0xccc05b80710ffe) (w 0x3940fd883c80e3 0x270204bc23b1d4a 0x9bc11c8431091e 0x159c0998322816f)))) (q (q (q (w 0xfcc04b41338c7a 0x159c2dc41ad8266 0x4c44f741fb835e 0x9643ff80e50016) (w 0x7140b84219865e 0x41c0ea80c282e3 0x16ac05a85ac83ab 0x2d62d38137025e)) (q (w 0x4c0428bc70205 0x42009c0151962 0x5611b81390206 0x3602042c3c105bd) (w 0x226c46282a50aa6 0x32c2081c8d71226 0x39a09cced10296 0x7cc6a5423798a2))) (q (q (w 0x17e02f86028473 0x9aa096c12d0785 0x374538426b927e 0x79c00540dd8a2e) (w 0x1d9c0d180a084df 0x28635483c90952 0x4e2139c5510515 0x133400a80130196)) (q (w 0xac43238b9703b6 0xedc15940138672 0x32e2b0821e802b 0x81202cccdb00b1) (w 0x2f2209cc13103ce 0xe6c4b141e78672 0x7ac4e08c32843f 0x9d63238ecb0406)))))))) (q (q (q (q (q (q (q (w 0x15d2088c1eb0221 0xa062a985cd037e 0x16ac1e681a7002d 0x1e3c5fb84a7098e) (w 0x1f643eb87530df2 0x1d7c74c87210152 0x4ec0978005043a 0x32ac1cb82e08153)) (q (w 0x7b424d84bf06ce 0x1c6c4d7821b0eea 0x1ed43df8035136a 0x2c201ac4fd0f6e) (w 0x35c41fb83770022 0x19d45cb825d099a 0x191c07e83390562 0x2a6a008c1a501d2))) (q (q (w 0x16b2047c313011e 0xd4c08140b19d66 0x3a648f88c511ae 0x22e474285ef0031) (w 0x3a200cc8dd11aa 0x79a074c8c50756 0x4e276851f0026 0x1ed44d7850d1089)) (q (w 0x4c24981038c96 0x69628f89e303b6 0x6940d3c0bd041d 0x232c1de8d42834b) (w 0x3a400c81031232 0xbc4f181db0026 0x660d381a50a3e 0x19dc18f8129127d)))) (q (q (q (w 0x8e2074c33306c6 0x24ec60a827101b6 0x1ed44d7870b0046 0xedc4e240238c9e) (w 0x17a081c2ad033a 0x29c413e846102d2 0x14342be8bd713fa 0x191c0ed8a2a80bf)) (q (w 0x191c0098b868253 0x5a63b388e48027 0x91a018c1990061 0x11602280b7021e) (w 0x23141228c2711ad 0x43e0f98572816f 0x250400c81751089 0xaf40728ce282eb))) (q (q (w 0xcc0d781c50b6a 0x696199867900c6 0x8ec14f81c30359 0x80c0f5893f00d6) (w 0x4b407141ad8666 0x18e19981a500c6 0x3a401981c50015 0x18e431b893f1dae)) (q (w 0x6b433b81ad00c6 0x307c1fc40338666 0x1b1c1438a5681d3 0xb22096c6470562) (w 0x13f401a83a51052 0x1dd43da89af03b2 0x1edc4da8b8b0f7e 0x4b42d380190c96))))) (q (q (q (q (w 0xad474d826a806b 0x3340c181fb0406 0x3361a186470ac2 0x17d40668e4f0351) (w 0x2f9c074804d0bd6 0x1aa44d7812d006a 0xd600c864b0f6a 0x26bc5f38b6d0fc5)) (q (w 0x1efc3ba87b50d52 0x192c3db89f917c2 0x295a01ac019006a 0x191c15886c701a2) (w 0x4c400540d18686 0x592096c171040a 0x6b40314131835e 0x52c49e834d0a76))) (q (q (w 0x191c15880d114ae 0x45c2cd833082e3 0x1aa43ba83a51b32 0x1ed43df89b5135e) (w 0xd40b8864b0f6e 0x33472740358032 0x7940268c2d0bd6 0x26bc354850d01d2)) (q (w 0x5c400c864b0f6a 0x6401a8245006a 0xd40b88174806b 0x226c6768900806b) (w 0x191c07b404d918a 0x1ed44d78683069a 0x143413a40cd8c96 0x8d44bf40cd819a)))) (q (q (q (w 0x3de64585ef069a 0x3dc47f8c111131 0x1ed43c789af0d52 0x222c00c864d0f6e) (w 0x3da08bc0cd006a 0x19343db89410f1e 0xd444581171186 0x1e458040cd819a)) (q (w 0x192c48087b50d52 0x334462889b0032 0x225415d88d080f3 0x307c58040cd8e16) (w 0x3345078353111e 0x1ed435489af00f2 0xd444580190c9a 0x359c084821e819b))) (q (q (w 0x27f40c48b230142 0x56c0c2872f03ca 0x32445de8ca50292 0x1fd445c88bf111a) (w 0x26bc3548775019a 0x1edc3da87bf13f2 0xd403c888b0c9a 0x222c00c80b70032)) (q (w 0x262201ac079006a 0xac432587b5000e 0xd400c8033005e 0xbc0ec40798666) (w 0x25c03540b7936a 0x1584038825903d6 0x4cc1f94071927e 0xd34072814f139a)))))) (q (q (q (q (q (w 0x834056809307ee 0x319408686c7127e 0x2dc4d783330c8e 0x1e432587b70f6a) (w 0x5a203cc0350032 0x295c0dc80c118b6 0x191c01782b10d8e 0x20ca03cc079006a)) (q (w 0xac44738a570772 0x1e603c8035005e 0xd401780191311 0x25e51688cc8127) (w 0x1edc4da8a431715 0x19343da89af005e 0x2dc58988ba816f 0xbc03c864d0f6e))) (q (q (w 0x25a05bc093006a 0x52435680411486 0x3bc17b8bbf06b2 0x32943de8739016e) (w 0xbc32587b5135e 0x8540498079006a 0xbc32587b7136a 0x351446b4035806a)) (q (w 0x1e401a88c51202 0x72a01ac3e50032 0x158410683f3010a 0x2ec757825e80f3) (w 0x21615780791c1a 0x1e4049ce0d0149 0x25e05081d080f3 0x80c03840a193d2)))) (q (q (q (w 0x33b4450406380c6 0x1ed425286a9005e 0x64483864b169e 0xf2038c0351196) (w 0x2960c186790b86 0x128c6b6802f0949 0x15fc16680c1056a 0x8cc10181eb0392)) (q (w 0x26d405283430c8e 0x191c038864b0f6e 0x1932052c0350686 0x29445b82f70702) (w 0x1dfa05bc0351196 0x7dc39781bf0736 0x14040048caf02b6 0x3644ae8bf70442))) (q (q (w 0x237429182a51602 0x191c483881d00c6 0x1edc4da89f9123e 0x19343da86a90e16) (w 0x232c05288b705ee 0xf842bd80710032 0xd405b802f1142 0x9fc154821680c7)) (q (w 0x6ec40e85230442 0x316c2e58281076e 0x22840318919036e 0x247c48380b7005e) (w 0x1c2c3db89b513f2 0xbdc32687b50d52 0xd446580a5116e 0x6e449440198032))))) (q (q (q (q (w 0x7ac0fd8209056a 0x246433c85eb0c42 0x3a2c0e985c313ba 0x64488803d0aa2) (w 0x1ef44ed896b00e2 0x29445b82f70c9a 0x247c1a186471196 0x1e40424019806a)) (q (w 0xf9400c4035855e 0xf607a8a588033 0x6cc2df843d1381 0x16c1768d930716) (w 0x11b41a3805102ee 0x2964346847717ca 0xf420b836b012a 0xf652c836b0d1a))) (q (q (w 0x4d453a85291e21 0xf421c843319ca 0x11b4345403d86d6 0x18f47718b9d1102) (w 0xd941a1897702ae 0x16c1b6836f0016 0x14600c89e31322 0x82c035825b032d)) (q (w 0x191c4f180fd00a2 0x14600c808d1322 0x5541a180650809 0x278c04680fd0416) (w 0x223202dc0510032 0xa9415682ab00ba 0x27e44da8a9b1ab2 0xc444586510f6e)))) (q (q (q (w 0x2e0c10785210492 0x2f428f8011172e 0x170c028805b00c2 0x4600c89e31322) (w 0x11200cc50d01ad 0xac07340318962 0x384c31b8110808b 0x170c27c81db068a)) (q (w 0x35a43c48b410276 0xf2c2a885f51aa2 0x4ec0028b3e80a3 0x3fc02880ab06a2) (w 0x14600880e1020a 0x141ef8033009d 0x384082851f0276 0x13e33d80110192))) (q (q (w 0x124002802b015d 0x14402780ab06a2 0x4406480e10aa2 0x34403a80188093) (w 0x41c07380d90252 0x35a407f85510062 0x324070810b0bda 0x440248137020a)) (q (w 0x4ec1ef80a88033 0x4dc2a880190063 0x384024810b0bda 0x6600881050192) (w 0x44323834300dd 0x4400c80ab0093 0x14c0c4811a8033 0x6440738bf71746))))))) (q (q (q (q (q (q (w 0x1d4c4d08b510eea 0xab4155802b0efa 0x2d5c3ec87db0fba 0xcc1e680c30cfe) (w 0x4ec00283df0f12 0x154409780510a3e 0x41406480e10bea 0x69c00c40338022)) (q (w 0xcc09b810b0062 0x32407085f50aa2 0x2aa018c011020a 0x4400c8031007a) (w 0x4ec2818abc8033 0xd407085f50182 0x3a541a18647020a 0x440558019041e))) (q (q (w 0x57456a8aca8063 0x6e401881370216 0x4ec08280ab041e 0x472018c0490022) (w 0xa5c1dd878f12f6 0x3adc64c82b10fae 0xc427e81d515ea 0x4ec00c81430686)) (q (w 0x3da019c011020a 0xd656a85750f1a 0x191c01a81b90d8d 0x33fc0dd8016806b) (w 0x1f643eb8ad50abe 0x30bc190847d0902 0x1d4061835307a6 0x4140418033006a)))) (q (q (q (w 0xc4083812f0156 0x4dc09d80190286 0x124008815d0216 0x1c3a7817a802f) (w 0xd0c03780ab0276 0x9d415880110c8e 0xa5c0f84033802e 0x8f413881090c4e)) (q (w 0x1304091812103e6 0x1f6c38d8b5118da 0x13f44ad88290fae 0x41c21680e6806b) (w 0x504371403d8286 0x8cc24e85350492 0x1dd401e80ef021a 0x1f643ee87530df2))) (q (q (w 0x41405580351052 0x41c00c81430276 0x1bc01980c3025e 0x4400b86470686) (w 0x5e00880050062 0x31424e4019834e 0x8b411580f90052 0x14443a78791076e)) (q (w 0x1b0c4b080b10a26 0x6403a81d514b6 0x4dc09780130186 0x20c094810b02ba) (w 0x5c28f80490156 0xa4c3db40118022 0x26bc2b580768027 0x5e32787b50d52))))) (q (q (q (q (w 0x5e4009c0130c95 0x343c13c82108033 0x2322014c87d109a 0xc600888db17be) (w 0x2efc40c8e5300d9 0x444828925135e 0x9443a48daa8067 0x3744f480170292)) (q (w 0x275c33287bd16a2 0x1ed44d783590f6e 0x9c431340358c9a 0x9c422b8b68807b) (w 0x5b416e4049830a 0x322c13b845b0c2a 0x396c0a6818715ea 0xe7a027c011122e))) (q (q (w 0x2eec3a3819d082a 0x15ac108813f030a 0x94c2ba4051855a 0x236a029c5db0cca) (w 0x4445a405b8022 0x18e00888ea80bb 0x2412032c0111249 0x44487406b8022)) (q (w 0x1be008891c80db 0x402038c011113d 0x4446440778022 0x2360088916810b) (w 0x17f204ac0111031 0x4473840a58022 0x2be0088e5a8153 0x5f205bc0110289)))) (q (q (q (w 0x4472940bb8022 0x3060088bf2817b 0x2a4a062c01106b9 0x440c640c98022) (w 0x3460088bfe819b 0x38e206bc0110329 0x442c540dd8022 0x3de00881bc81eb)) (q (w 0xc9207cc0110355 0x4415041018022 0x436008814c8213 0x17a2079c01101e5) (w 0x4403f41118022 0x31e00880c680ff 0x58a08bc01107b9 0x44132411d8022))) (q (q (w 0x4861af8b188023 0x2a091c5171849 0x1942094c1390496 0x2ee2007c92b001e) (w 0x392400b412f9782 0x4ce1b58b9e802f 0x4d664881230291 0x24633380910939)) (q (w 0x26bc0298c01002d 0x27e44da89d712d6 0x19343db87bd0f6a 0x234c3fc88dd0aa2) (w 0x3204156809c802f 0x28cc02981a314b6 0x1edc3da89f913ae 0x27600b85510c9a)))))) (q (q (q (q (q (w 0x27a409180b31215 0x1edc3da89d7135e 0x27440489110c9e 0x251415d4017802e) (w 0x54028409d8ca6 0x15ac57d83550052 0x15444b58ea7055a 0x26bc35480158346)) (q (w 0x1edc3de87b51536 0x19402d80950ca2 0x5e00b806d0aa2 0x21c0f180eb02dd) (w 0x14619586688053 0x239a043c82b1649 0x28cc00940eb945e 0x3bc32687b713f2))) (q (q (w 0x3f404f80c68027 0x5c05d87b50d52 0x4e009806b00b6 0x7418183970985) (w 0x1cfc000808f0556 0x2d3c21b80a70236 0x32043338255093a 0x304331882b0b4e)) (q (w 0x27e4519871b136a 0x763db89d71db6 0x23e00b80fd0c9a 0x212060c09f01f9) (w 0x1ac07e80c119da 0x30632987b50d52 0x31e0e6810101e9 0x4c04780c100e1)))) (q (q (q (w 0xa940074013802e 0xbc015828e801f 0xdac1428a808183 0x1aa404d411b8332) (w 0x274c149409b8e16 0x3c0424137936a 0x3f4060811b00c6 0x1b402d806f012a)) (q (w 0x3e0098017011e 0x734080899f01e9 0x30603680ed08ea 0x1edc3da809b1535) (w 0x21406c82a50ca2 0x26e038806d0182 0x1b40768475018d 0x16c04d80128183))) (q (q (w 0x3e047800f002e 0x2232009c0e911b9 0x5e45088951486 0x22fa034c2f300d1) (w 0x26e04e808f817e 0x1edc04d826d1195 0x23c465409b8c9e 0x4c04d8016811f)) (q (w 0x193c3da89af0d52 0x4dc3db4013805e 0x4c200bc0ef0c9a 0x2c07180370302) (w 0x2aec757885d03de 0xabc12c8e0d066e 0x2cbc02f891e8137 0x26c2d3800f0af6))))) (q (q (q (q (w 0xd202fc00f002e 0x32cc45c84c51c92 0x26d41f088dd11ae 0xd632787b713ae) (w 0x35444d809d1189 0x1f204ec9af0246 0x1641528113025e 0x2fdc63e8089198a)) (q (w 0x247c45088cb0b9e 0x4c2978035013a 0x275c4da805f07c2 0x1c2c3de8b510f6e) (w 0x1efc4fb801b0f6a 0x2402009c0170c9e 0x3cc0e388d1045e 0x166c034401793ea))) (q (q (w 0x4e00980868037 0xb2c0e2863702a1 0xabc03c8093059a 0x4e06f8012806b) (w 0x13201dc03b1649 0x19343da86a9165e 0xec01780fd00c2 0x24a009c00f0026)) (q (w 0xee157809b04b2 0x8a026c14b0afd 0x2d240754023854a 0x4c32687b713ae) (w 0x3b40c98bc28027 0x274c00b405f86d6 0x21200bc7b7136a 0x28450740698066)))) (q (q (q (w 0x26bc0328095017a 0x2f4525407980d6 0x40c1cd892a80fb 0x2f2004c0950012) (w 0x71434187b304ae 0xcdc0f7834d0c12 0x2406982ef1396 0x68c09f81850e62)) (q (w 0xf842bd85150246 0x13c15785611922 0x1943da89af13f2 0x1bc32687b70f1e) (w 0x26009805b001e 0x25400480230109 0x4c037806500b6 0x1942c08bd48013))) (q (q (w 0x19343da86a9135e 0x322a011c0090026 0x23406e810d1a6e 0x2f52027c78f00de) (w 0x26bc0048023014a 0x4c032864d0f6a 0x8e07b8cfa8013 0x4c004864d0f6e)) (q (w 0x17c069807e8013 0xabc09980fd143e 0x17e32687b50d52 0x4ac0388ced00d5) (w 0x37404280fd005e 0x17c04282a51536 0x1edc02d800f0012 0x4c32687b50d52))))))))) (q (q (q (q (q (q (q (w 0x4ac57c806a810f 0x1bc32687bf0eea 0x3f4031892b01ba 0x17c04282a5010e) (w 0x24009805b001e 0x22ac17b88be8013 0x4e6278024801f 0xb2a012c1e304dd)) (q (w 0x3bc00c405f841a 0x5600a8d4a8033 0x21e02e82fb00e1 0x275c09e8d910075) (w 0x292c04b87b48113 0xbe403840978c96 0xbdc042409b810a 0x29403e405d80ba))) (q (q (w 0x34fc047407d80ca 0x3c1bc805d0f6a 0x140c05f811c801f 0x3cc062864b013b) (w 0x2f45a382448143 0x3cc702834d1496 0x98412240a18142 0x274c1a9882913e2)) (q (w 0x1f407980d7011e 0x26bc3db89d7136a 0x1f6050864b0f6a 0x7840eb804d02c9) (w 0x242a026c24b038a 0x27a409180b30026 0x27e451989af13ae 0x14c0d1801e8027)))) (q (q (q (w 0x247c4f5855117ee 0x1ed472480131222 0x1edc4eb89b513f2 0x14e32587bd12d6) (w 0x19400ac5510029 0x1aa4519805300da 0x1ef43da89f9135e 0x7e408b864b0f6e)) (q (w 0x4d462988e680a7 0x1a042f58595078e 0x1ed44d787bd0e72 0x3b6c1ba808f8c96) (w 0x192c3db89b513ae 0x16c04780648143 0x1c5c35780410142 0xac10982fd0e2a))) (q (q (w 0xb5c0fc800901de 0x113c702834d03d2 0xc52020c0530102 0x17ac0dc80cd1482) (w 0x2a41bf85930336 0x32c00d859b07ae 0x38141a6808103d2 0x8bc026813c8037)) (q (w 0x20452584f900ce 0x274c4eb8edb069a 0x36e40f480b9136a 0x38141b482af1be2) (w 0x1f400d864b0f6e 0x26d41ba804100a6 0x14c00d864b0f6e 0x6c32587b70046))))) (q (q (q (q (w 0x9a417e401b80a6 0x320409381130e2e 0x19c63e8c910baa 0x274c3da89af13ae) (w 0x8e32587b7136a 0x26d44eb8edb06ea 0x106004864b0f6e 0x104026cb4900c5)) (q (w 0x1060fc80ef0056 0x14e1d68b470135 0x6e004801b0082 0x21c6c682fb0145) (w 0x3cc04e80c48083 0x2754193803480c7 0xec3048ac501a2 0x275c00b813d038a))) (q (q (w 0x18c049800d0f6e 0x6c325800f055e 0xe201ac00901ae 0x2f403c8bbd1922) (w 0x113c01a806b00de 0xabc031857b0126 0x3c4d786a905ae 0x24077864b0f6a)) (q (w 0x3e06b80f30036 0x192c3db80170111 0x3c043888b0082 0x3e00d800901e6) (w 0x4e4eb8c810025 0x1edc009801500d9 0x1aa44d787bd12d6 0x73a009c64b0f6a)))) (q (q (q (w 0x173c100899d00b2 0x9cc4f5855118ce 0x244445b891f1902 0x25ac354801300ca) (w 0x27e44da89d70e72 0x5e43db87bd0f6a 0x6c00481170c96 0x1eca009c00f0a5e)) (q (w 0x2ca00ac609038a 0xa412b40178246 0x71400a81110192 0x25c12040298076) (w 0x324409180290a1a 0x1ed44d786a9009e 0x16c03780bb0f6e 0x342bd8019012a))) (q (q (w 0x24c227800f0036 0x192006c013055e 0x5a006c00d062a 0x1ed46be89d7135e) (w 0x192c3fa88c50f6e 0x174017802305ee 0x3bc006817306f2 0x22c2006c01b0012)) (q (w 0x21c5a3889b05f6 0x6c004800d001f 0x4e4a1807e801b 0x4cc07e801d0c95) (w 0x1fa00bc00d055e 0x1ed44b586a90182 0x287c06980fd0f7a 0x4cc00b864b0037)))))) (q (q (q (q (q (w 0x13200bc00d055e 0x14a00ec02b0032 0x5e004801d002e 0x287c14780d30025) (w 0x3f4004801900ba 0x5c0078017001a 0x275c04840098012 0x22c090400d936a)) (q (w 0x3e197835f0712 0xe1c067818f0445 0x2b4106808b0596 0xcbc07e89d106ca) (w 0x1ed400780688027 0x7400980190176 0xbc026400f8012 0x2400c800f007e))) (q (q (w 0x144c1ad8682801f 0x8421b800c802f 0x1fcc5a787b704aa 0x198c00482ff0c96) (w 0x3632587b713ae 0x2fa4525880316cd 0x44427c8bcb080e 0xac407d8219025a)) (q (w 0x662b08009001e 0x2ea40fa82df01c9 0xcbc07182430786 0x4840a5805e803b) (w 0x860078009165a 0x81a011c3ff0109 0x26bc50a8c0105b6 0x1ef43da845f12d6)))) (q (q (q (w 0x192c4d5816d0f6e 0x1bc08e810901f2 0x1544032800905fe 0xc2017c00d00da) (w 0x86406880190066 0xbfc0358007003a 0xbc19780650562 0x3432587b50012)) (q (w 0x8fc00a80e4800f 0x7410c8129036a 0x562b080fb0562 0x241978bdf0041) (w 0x1aa400380150046 0x3c038864b0f6a 0xbc004800d00ca 0x9340cf828c800f))) (q (q (w 0x61c57a8c8b04ee 0x1e3c4d780af021a 0x192c3db87b513f2 0x1c046806f019a) (w 0x34032800905fe 0x1ac27d807a800f 0x3ec228871b01fa 0x274408a8365011a)) (q (w 0xc7411381470012 0x24158832f06ca 0x1bc003806d0f1e 0x66006864b0f6e) (w 0x26408a84f900f5 0x64004871b13a2 0x66003864b0f6e 0x17cc242816b02b5))))) (q (q (q (q (w 0x10c313862f0be2 0x85c3a5824f0d5a 0xb415481670316 0x2a8404281a1076e) (w 0x2a406680af191e 0x331400c808d0006 0x1bc04a800905fe 0x2d443c789f90f6a)) (q (w 0x1efc3ba89f70f7a 0x192c3db89b517ee 0x1c006800f00e2 0x26c5ef801a8033) (w 0x243258019010e 0x1e003800f001a 0x313c053400980ee 0x3600481791902))) (q (q (w 0x3e19782b10361 0x1f3c1a687931c0d 0x2415886631482 0x1d41e78a428033) (w 0x1c00481070186 0x7600381048037 0x27a010c007016d 0x4ec51787cd0df2)) (q (w 0x1c01080fd08ea 0x28ba011c01d0012 0xb600e800902b2 0x3f401580e704c6) (w 0x3fa017c007020e 0x8c010802f0232 0x74004800701c2 0x39c0098074805f)))) (q (q (q (w 0x3f409d802d14ba 0x2400385cf020e 0x15441a88013803a 0x384011802f0042) (w 0xaac05a4023800e 0x1e3c6448051055a 0x734039878513ae 0x77c00180ed0186)) (q (w 0x8c08585ed0ab2 0x1c01080fd01c2 0x112001c01d0012 0x4ec0088013005a) (w 0x4e003810701fa 0x144420840b003d 0x1f1c3c8822d0452 0x57c36180b115a6))) (q (q (w 0x15640ef80c300ea 0x384011810b0bda 0x74001802101fa 0x163a00fc0070012) (w 0x7c158832f1d7a 0x1564001801303f2 0x8c0ef80e10216 0x7e00480070042)) (q (w 0xd94056878f0741 0x337c58580750f0a 0x1c08385ed0ab2 0x7c0a1402d803a) (w 0x77c0108003005a 0x1c07080230216 0x54c55840038012 0x7e0038009003a))))))) (q (q (q (q (q (w 0x22010c57b0005 0x2ca011c01d0b9e 0x5e43e687d91736 0x772016c01d0012) (w 0x1b0c6c2823705a2 0x17e4016870f0df2 0x1c07380d90bf6 0x2fdc006402f803a)) (q (w 0x34b4255839b0e56 0x1d4c37c86c313ae 0xbc49d87d90fae 0xf840fc80c300ea) (w 0x41c01580e701b2 0x1c00180210196 0x5468d813a805f 0xac07380d9005e))) (q (q (w 0x2406581070046 0x1c0558003000e 0xc65b780fe805f 0x740048007005e) (w 0x38141a68046805f 0xce00180090046 0x41c01583ff01cd 0x198c3e686f90066)) (q (w 0xbc00480070046 0x201ac0070156 0x1c9c08781c100ae 0x12425085570dce) (w 0x3fc0a98c3b003e 0x1b6c1ac8017006a 0x1df43a98b51135e 0x198c3e687cf0f8e)))) (q (q (q (w 0x169c0178033020e 0x24055802303f2 0x6003801d02f2 0xac09d83b501cd) (w 0x2400080fd06a2 0x1c0188007003a 0xe2000c009003a 0x31342b5853501e2)) (q (w 0x26bc4f48775093a 0x1f1c3e887530df2 0x4ec00286630096 0x240bc80210b9e) (w 0xda00bc01d000e 0x2c0718165035e 0x3abc296885d004a 0xa47068093066e))) (q (q (w 0x158416b82af002e 0x42e78143044a 0x7400380030186 0x6c09d400b8012) (w 0xeec2424017800e 0x7fc0fe862f0af2 0x15541338d8505c6 0x1c3c3618b510346)) (q (w 0x1d243e787c70efa 0x14540a480b3005a 0x173c0a182251736 0x1c00e83530002) (w 0xf200dc00902f2 0x3614171811f03fe 0x44c11880db061a 0x320462786fd0316))))) (q (q (q (q (w 0x15542ab85d5001a 0x1b0c4eb86dd16a2 0x1f643eb87db0e1e 0xd4c00b852f0036) (w 0x894005810700ea 0x173c00081430b4e 0x741f080c30156 0x9c003800902f2)) (q (w 0x740bc80090156 0x1c0048031000e 0x1b7c0b04001803a 0x14d40a481250282) (w 0xd9c33f849d187e 0x1be44d787750ad6 0x1f1c3e880050ea6 0x5409d86630f9a))) (q (q (w 0x2400080ab0b9e 0x60018007003a 0x1c00080270155 0x600e81790012) (w 0x1272005c27b0005 0x2c002801300aa 0x1f1c3a986f90db6 0x3f42e78a2f0f9a)) (q (w 0x240bc83e10002 0x4095801d000e 0x173c00840058006 0x4ac00e8009000e) (w 0x60018001000a 0x1600080070215 0x1b0c3c983050b59 0x322c05987cd0f9e)))) (q (q (w 0x20c18085150246 0x5e400280230156 0x4003801d0012 0x400380c302ba) (w 0x1252005c001001e 0x2c08380ab0106 0x74003800502ba 0x62005c0010012)) (q (w 0xcbc055808302ba 0x1c002800b0186 0x22005c0010046 0x2a002c0051512) (w 0x184009400982fe 0xc37c815d0012 0x400380230016 0x50f9a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  intro h32 h42 h43 h44 h46 h50 h52 h58 h59 h61 h64 h90 h92 h96 h107 h114 h120 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2474167 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3921,(R u1 Z16 1),(R u1 Z16 1)⟩,Z962,Z1848,Z2824⟩,⟨⟨(R u71 Z309 71),Z4010,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1142 71),Z2025,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z560,(R Z4143 u120 120),Z560,Z560⟩,Z1433,(R u43 Z2387 43),Z3521⟩,⟨(R u71 Z730 71),(R u96 Z1616 96),(R (R Z2616 u52 52) u59 59),Z3782⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3939,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1001 u92 92),Z1886,Z2863⟩,⟨⟨(R u1 Z370 1),Z4031,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1212 u120 120),(R (R (R u42 (R Z2142 u41 41) 42) u46 46) u58 58),Z3328⟩,⟨⟨Z596,Z4165,Z596,Z596⟩,(R Z1478 u125 125),Z2418,Z3610⟩,⟨(R u1 Z800 1),(R u65 Z1670 65),(R (R Z2695 u114 114) u120 120),Z3829⟩⟩,⟨⟨⟨Z162,Z3968,Z162,Z162⟩,Z1045,(R u70 Z1944 70),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨Z421,Z4071,Z421,Z421⟩,(R u90 Z1300 90),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3385⟩,⟨(R u6 Z644 6),(R u96 (R u90 Z1519 90) 96),Z2468,Z3663⟩,⟨(R Z866 u26 26),(R (R Z1743 u106 106) u114 114),(R Z2752 u125 125),Z3864⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3986,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1097 70),(R u7 Z1977 7),Z3158⟩,⟨⟨Z501,Z4105,Z501,Z501⟩,(R Z1344 u59 59),Z2357,Z3470⟩,⟨(R u7 Z694 7),(R u96 Z1562 96),(R u121 Z2525 121),Z3721⟩,⟨Z926,Z1799,(R (R Z2800 u114 114) u120 120),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3927,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z973 u52 52),Z1852,Z2844⟩,⟨⟨(R u71 Z313 71),Z4014,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),Z2038,Z3257⟩,⟨⟨(R Z574 u92 92),Z4153,(R Z574 u92 92),(R Z574 u92 92)⟩,(R Z1451 u61 61),Z2392,Z3550⟩,⟨Z752,(R (R u96 (R Z1635 u92 92) 96) u128 128),Z2627,Z3789⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3944,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1013,Z1895,(R Z2882 u52 52)⟩,⟨⟨(R u1 Z382 1),Z4039,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1232 57),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3337⟩,⟨Z609,Z1490,(R Z2430 u107 107),Z3627⟩,⟨(R u65 Z821 65),(R u65 Z1681 65),Z2713,Z3835⟩⟩,⟨⟨⟨Z190,(R Z3972 u120 120),Z190,Z190⟩,Z1057,(R u70 Z1950 70),Z3052⟩,⟨⟨(R Z442 u26 26),Z4075,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u90 Z1315 90),Z2306,Z3410⟩,⟨(R u70 Z661 70),(R u90 Z1525 90),(R Z2485 u128 128),Z3689⟩,⟨(R u90 Z882 90),(R u43 Z1748 43),(R u50 Z2758 50),Z3874⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3992,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),(R u71 Z1993 71),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R Z522 u107 107),Z4110,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1365,Z2365,Z3491⟩,⟨(R u7 Z703 7),(R u96 Z1566 96),(R u121 Z2532 121),Z3737⟩,⟨Z933,(R (R Z1824 u44 44) u52 52),(R (R Z2805 u114 114) u120 120),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3931 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z977 u52 52),(R Z1874 u5 5),Z2849⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4020,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1156 71),(R Z2061 u120 120),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z578 u92 92),Z4157,(R Z578 u92 92),(R Z578 u92 92)⟩,Z1457,Z2396,Z3578⟩,⟨Z772,(R (R u96 (R Z1639 u92 92) 96) u128 128),(R Z2644 u123 123),Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3951,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1027 u5 5),(R u6 Z1915 6),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z399 65),(R Z4044 u120 120),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 (R u90 Z1249 90) 121),Z2267,Z3372⟩,⟨Z622,(R u96 Z1509 96),Z2444,Z3651⟩,⟨(R u65 Z832 65),Z1687,Z2729,Z3841⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3976,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1071 6),(R u7 Z1962 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z469 u106 106),Z4082,(R Z469 u106 106),(R Z469 u106 106)⟩,(R (R u90 Z1319 90) u92 92),Z2313,Z3434⟩,⟨(R u70 Z670 70),Z1546,(R u57 (R u50 Z2490 50) 57),Z3708⟩,⟨Z905,Z1769,(R u50 Z2765 50),Z3878⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4000,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1116 7),(R u71 Z2000 71),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z528,Z4134,Z528,Z528⟩,(R (R Z1373 u92 92) u123 123),(R Z2377 u106 106),Z3506⟩,⟨(R u71 Z714 71),Z1571,(R u50 Z2560 50),Z3760⟩,⟨Z942,Z1833,Z2809,Z3905⟩⟩⟩,⟨⟨⟨⟨Z35,Z3935,Z35,Z35⟩,Z989,Z1880,(R Z2855 u120 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4027,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1184 u32 32),(R (R Z2112 u106 106) u107 107),Z3319⟩,⟨⟨Z584,Z4161,Z584,Z584⟩,Z1468,Z2410,Z3589⟩,⟨(R u96 Z784 96),(R u1 Z1653 1),Z2682,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3961,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1037,(R u70 Z1935 70),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z409 65),Z4063,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1257 121),(R (R Z2271 u106 106) u107 107),Z3378⟩,⟨(R Z630 u69 69),(R u90 Z1514 90),(R (R Z2460 u44 44) u64 64),Z3656⟩,⟨Z845,(R u50 (R u42 Z1707 42) 50),(R Z2747 u125 125),Z3860⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3980,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1089 70),(R u7 Z1971 7),(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨(R u43 Z484 43),Z4087,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1325,(R Z2325 u125 125),Z3446⟩,⟨(R u70 Z679 70),Z1552,(R u57 Z2499 57),Z3715⟩,⟨Z916,Z1784,(R u50 Z2770 50),Z3883⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4006,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1127 7),Z2005,(R Z3209 u125 125)⟩,⟨⟨(R Z552 u44 44),Z4138,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1385,Z2382,Z3512⟩,⟨(R u71 Z723 71),Z1578,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3775⟩,⟨Z951,Z1841,Z2814,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3922,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z963,Z1849,Z2829⟩,⟨⟨(R u71 Z310 71),Z4011,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1144 71),Z2028,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z564,Z4144,Z564,Z564⟩,Z1434,(R u43 Z2388 43),Z3524⟩,⟨(R u71 Z732 71),(R u96 Z1621 96),(R (R Z2618 u52 52) u59 59),Z3784⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3940,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1002 u92 92),Z1889,Z2869⟩,⟨⟨(R u1 Z373 1),Z4033,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1216,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3331⟩,⟨⟨Z599,Z4166,Z599,Z599⟩,(R Z1479 u125 125),Z2422,Z3611⟩,⟨(R u1 Z806 1),(R u65 Z1673 65),(R (R Z2696 u114 114) u120 120),Z3830⟩⟩,⟨⟨⟨Z164,Z3969,Z164,Z164⟩,Z1048,(R u70 Z1946 70),(R u121 Z2973 121)⟩,⟨⟨(R u42 Z425 42),Z4072,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u90 Z1301 90),(R (R (R Z2301 u41 41) u46 46) u61 61),Z3386⟩,⟨(R u6 Z647 6),(R u96 (R u90 Z1520 90) 96),Z2474,Z3665⟩,⟨Z872,(R (R Z1744 u106 106) u114 114),Z2753,Z3866⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3987,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1099 70),(R u7 Z1978 7),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z503,Z4107,Z503,Z503⟩,(R Z1345 u59 59),Z2358,Z3472⟩,⟨(R u7 Z695 7),(R u96 Z1563 96),(R u121 Z2528 121),Z3722⟩,⟨Z928,Z1800,(R (R Z2801 u114 114) u120 120),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3928,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z974 u52 52),Z1860,Z2845⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4015,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),Z2039,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z575,(R Z4154 u120 120),Z575,Z575⟩,(R Z1452 u61 61),(R u43 Z2393 43),Z3572⟩,⟨(R Z760 u32 32),(R (R u96 (R Z1636 u92 92) 96) u128 128),Z2639,Z3791⟩⟩,⟨⟨⟨Z88,Z3946,Z88,Z88⟩,Z1019,(R Z1900 u69 69),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z385 1),Z4040,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1234 57),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3341⟩,⟨Z610,Z1491,(R Z2431 u107 107),Z3642⟩,⟨(R u65 Z824 65),(R u65 Z1682 65),(R Z2721 u61 61),Z3837⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3973,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1060 6),(R u70 Z1951 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u90 Z450 90),Z4076,(R u90 Z450 90),(R u90 Z450 90)⟩,(R (R u90 Z1316 90) u92 92),Z2307,Z3417⟩,⟨(R u70 Z664 70),(R u90 Z1526 90),(R Z2486 u128 128),Z3691⟩,⟨(R Z894 u114 114),(R u43 Z1754 43),(R u50 Z2759 50),Z3875⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3997,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1105,(R u71 Z1994 71),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z525 u107 107),Z4111,(R Z525 u107 107),(R Z525 u107 107)⟩,(R (R Z1370 u92 92) u123 123),Z2369,Z3498⟩,⟨(R u7 Z704 7),(R u96 Z1567 96),(R Z2537 u114 114),Z3756⟩,⟨Z935,(R (R Z1825 u44 44) u52 52),Z2806,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3932 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,Z978,(R Z1875 u5 5),Z2850⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4023,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1163,(R Z2062 u120 120),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z579 u92 92),(R Z4158 u120 120),(R Z579 u92 92),(R Z579 u92 92)⟩,Z1459,Z2398,Z3579⟩,⟨(R u96 Z775 96),Z1640,(R Z2645 u123 123),Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3952,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1032,(R u6 Z1918 6),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z403 65),Z4045,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 (R u90 Z1251 90) 121),Z2268,Z3373⟩,⟨Z625,(R u96 Z1511 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3652⟩,⟨(R u65 Z835 65),Z1693,Z2730,Z3854⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3977,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1074 6),(R u7 Z1965 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z474,Z4084,Z474,Z474⟩,(R u90 Z1320 90),Z2315,Z3437⟩,⟨(R u70 Z673 70),Z1547,(R u57 (R u50 Z2493 50) 57),Z3710⟩,⟨Z907,Z1773,(R u50 Z2766 50),Z3880⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4003,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1118 7),(R u71 Z2002 71),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z529,Z4135,Z529,Z529⟩,(R Z1374 u123 123),(R Z2378 u106 106),Z3508⟩,⟨(R u71 Z717 71),Z1573,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3761⟩,⟨Z945,Z1836,Z2810,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3936,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z990,Z1881,(R Z2856 u120 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4028 u120 120),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1191 96),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u46 46) u58 58),Z3320⟩,⟨⟨Z586,(R Z4162 u120 120),Z586,Z586⟩,Z1471,Z2411,Z3591⟩,⟨Z787,(R u1 Z1656 1),Z2683,Z3826⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3962,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1039,(R u70 Z1938 70),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z411 65),Z4065,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1258 121),(R (R Z2272 u106 106) u107 107),Z3380⟩,⟨(R Z632 u69 69),Z1516,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3658⟩,⟨(R u50 Z849 50),(R u50 (R u42 Z1710 42) 50),(R Z2748 u125 125),Z3861⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3981,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1091 70),(R u7 Z1973 7),(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨⟨(R u43 Z490 43),Z4088,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1333,(R Z2326 u125 125),Z3456⟩,⟨Z682,Z1553,(R u57 Z2502 57),Z3716⟩,⟨Z919,(R Z1794 u107 107),(R u50 Z2771 50),Z3884⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4007 u120 120),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1129 7),Z2011,Z3211⟩,⟨⟨(R Z553 u44 44),Z4139,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1395,(R u43 Z2383 43),Z3514⟩,⟨(R u71 Z726 71),Z1579,Z2594,Z3776⟩,⟨Z952,Z1844,Z2815,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,Z965,Z1850,Z2832⟩,⟨⟨(R u71 Z311 71),Z4012,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),Z2033,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z566,Z4145,Z566,Z566⟩,Z1439,(R u43 Z2389 43),Z3545⟩,⟨Z739,(R u96 Z1627 96),(R (R Z2619 u52 52) u59 59),Z3786⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3941,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1003 u92 92),Z1890,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z376 1),Z4034,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1229 57),(R u43 Z2188 43),Z3333⟩,⟨⟨(R Z601 u5 5),Z4167,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1480 u125 125),Z2424,Z3613⟩,⟨(R u1 Z808 1),(R u65 Z1676 65),(R (R Z2699 u114 114) u120 120),Z3831⟩⟩,⟨⟨⟨Z187,Z3970,Z187,Z187⟩,(R Z1051 u69 69),(R u70 Z1947 70),(R u121 (R u90 Z2976 90) 121)⟩,⟨⟨(R u42 Z428 42),(R Z4073 u120 120),(R u42 Z428 42),(R u42 Z428 42)⟩,(R u90 Z1303 90),Z2303,Z3388⟩,⟨(R u6 Z650 6),(R u96 Z1522 96),Z2483,Z3668⟩,⟨(R u90 Z873 90),(R (R Z1745 u106 106) u114 114),(R u50 Z2754 50),Z3868⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3988,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),(R u71 Z1988 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z506,Z4108,Z506,Z506⟩,(R Z1346 u59 59),Z2359,Z3475⟩,⟨(R u7 Z697 7),(R u96 Z1564 96),(R u121 Z2529 121),Z3733⟩,⟨Z929,(R (R Z1820 u44 44) u52 52),(R (R Z2802 u114 114) u120 120),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3929,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z975 u52 52),Z1866,Z2846⟩,⟨⟨Z315,Z4017,Z315,Z315⟩,(R u71 Z1153 71),Z2042,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z576 u92 92),Z4155,(R Z576 u92 92),(R Z576 u92 92)⟩,(R Z1454 u61 61),(R u43 Z2394 43),Z3574⟩,⟨(R Z763 u32 32),(R (R u96 Z1637 96) u128 128),(R Z2641 u123 123),Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3949,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1022,(R Z1901 u69 69),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z391 u41 41),Z4042,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u57 Z1235 57),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3351⟩,⟨Z616,(R (R Z1502 u26 26) u32 32),(R Z2433 u107 107),Z3644⟩,⟨(R u65 Z828 65),(R u65 Z1684 65),(R Z2722 u61 61),Z3839⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3974,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1063 6),Z1952,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u90 Z453 90),Z4078,(R u90 Z453 90),(R u90 Z453 90)⟩,(R (R u90 Z1317 90) u92 92),Z2309,Z3424⟩,⟨(R u70 Z667 70),Z1534,(R Z2487 u128 128),Z3696⟩,⟨Z898,(R u43 Z1760 43),(R u50 Z2760 50),Z3876⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3998,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1110,(R u71 Z1997 71),Z3201⟩,⟨⟨(R Z526 u107 107),Z4112,(R Z526 u107 107),(R Z526 u107 107)⟩,(R (R Z1371 u92 92) u123 123),Z2371,Z3501⟩,⟨(R u7 Z706 7),(R u96 Z1569 96),(R u50 Z2547 50),Z3758⟩,⟨Z937,Z1828,Z2807,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3933,(R u65 Z33 65),(R u65 Z33 65)⟩,Z981,(R Z1876 u5 5),(R Z2853 u120 120)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4024,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1170,(R u121 Z2107 121),Z3317⟩,⟨⟨Z580,Z4159,Z580,Z580⟩,Z1465,(R u43 Z2399 43),Z3581⟩,⟨(R u96 Z777 96),(R u1 Z1644 1),(R Z2646 u123 123),Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3955,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1034,(R u6 Z1921 6),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z405 65),Z4046,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 (R u90 Z1252 90) 121),Z2269,Z3375⟩,⟨(R Z627 u69 69),(R u90 Z1512 90),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3653⟩,⟨(R u65 Z837 65),(R u42 Z1698 42),Z2736,Z3858⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3978,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1077 6),(R u7 Z1967 7),Z3092⟩,⟨⟨(R u43 Z478 43),Z4085,(R u43 Z478 43),(R u43 Z478 43)⟩,(R (R u90 Z1321 90) u92 92),Z2320,Z3439⟩,⟨(R u70 Z674 70),Z1549,(R u57 (R u50 Z2496 50) 57),Z3712⟩,⟨Z911,Z1775,Z2767,Z3881⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4004,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1120 7),(R u71 Z2003 71),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z539,(R Z4136 u120 120),Z539,Z539⟩,Z1383,(R Z2380 u106 106),Z3509⟩,⟨(R u71 Z720 71),Z1575,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3762⟩,⟨Z947,Z1837,Z2811,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3937,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z998 u92 92),Z1883,(R Z2857 u120 120)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4029,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 Z1194 96),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u46 46) u58 58),Z3321⟩,⟨⟨Z590,(R Z4163 u120 120),Z590,Z590⟩,(R Z1476 u125 125),Z2412,Z3593⟩,⟨(R u1 Z795 1),(R u1 Z1659 1),Z2693,Z3827⟩⟩,⟨⟨⟨Z141,Z3964,Z141,Z141⟩,Z1041,(R u70 Z1940 70),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z412 65),Z4068,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1260 121),Z2276,Z3382⟩,⟨(R u6 Z638 6),Z1517,Z2462,Z3660⟩,⟨(R u50 Z852 50),Z1720,(R Z2750 u125 125),Z3862⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3982,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1093 70),(R u7 Z1974 7),(R (R Z3102 u92 92) u123 123)⟩,⟨⟨(R u43 Z493 43),Z4089,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1334,(R Z2327 u125 125),Z3460⟩,⟨Z686,(R Z1555 u32 32),(R u57 Z2503 57),Z3718⟩,⟨Z921,(R Z1797 u107 107),Z2787,Z3885⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4008 u120 120),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1130 7),Z2019,Z3231⟩,⟨⟨Z554,Z4141,Z554,Z554⟩,(R (R Z1396 u26 26) u32 32),Z2385,Z3517⟩,⟨(R u71 Z727 71),Z1586,Z2610,Z3778⟩,⟨Z953,Z1846,Z2817,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3924,(R u65 Z22 65),(R u65 Z22 65)⟩,Z972,Z1851,Z2843⟩,⟨⟨(R u71 Z312 71),Z4013,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),Z2034,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z568,Z4146,Z568,Z568⟩,(R Z1450 u61 61),Z2390,Z3546⟩,⟨Z746,(R u96 (R Z1634 u92 92) 96),Z2626,Z3787⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3942,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1004,Z1892,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4036,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1231 57),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3335⟩,⟨(R Z602 u5 5),Z1481,(R Z2429 u107 107),Z3620⟩,⟨(R u1 Z809 1),(R u65 Z1679 65),Z2700,Z3833⟩⟩,⟨⟨⟨Z188,(R Z3971 u120 120),Z188,Z188⟩,(R Z1053 u69 69),(R u70 Z1949 70),(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨(R u42 Z434 42),Z4074,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u90 Z1312 90),Z2304,Z3390⟩,⟨(R Z656 u46 46),(R u96 Z1523 96),(R Z2484 u128 128),Z3670⟩,⟨(R u90 Z876 90),Z1746,Z2755,Z3873⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3991,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),(R u71 Z1991 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z512,(R Z4109 u120 120),Z512,Z512⟩,(R Z1348 u59 59),Z2363,Z3489⟩,⟨(R u7 Z700 7),(R u96 Z1565 96),(R u121 Z2531 121),Z3735⟩,⟨Z931,(R (R Z1823 u44 44) u52 52),(R Z2804 u114 114),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3930,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z976 u52 52),Z1869,Z2847⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4018,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1155 71),Z2048,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z577 u92 92),Z4156,(R Z577 u92 92),(R Z577 u92 92)⟩,Z1456,(R u43 Z2395 43),Z3575⟩,⟨(R u96 Z771 96),(R (R u96 (R Z1638 u92 92) 96) u128 128),(R Z2642 u123 123),Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3950,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1025 u5 5),(R u6 Z1912 6),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4043,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 (R u90 Z1246 90) 121),Z2266,Z3357⟩,⟨Z618,(R u96 (R u90 Z1508 90) 96),Z2435,Z3645⟩,⟨(R u65 Z830 65),(R u65 Z1685 65),(R Z2725 u61 61),Z3840⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3975,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1069 6),Z1958,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u90 Z459 90),Z4081,(R u90 Z459 90),(R u90 Z459 90)⟩,(R (R u90 Z1318 90) u92 92),Z2311,Z3427⟩,⟨(R u70 Z668 70),Z1545,Z2488,Z3707⟩,⟨Z902,(R u43 Z1763 43),(R u50 Z2764 50),Z3877⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3999,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1113 7),(R u71 Z1999 71),Z3204⟩,⟨⟨Z527,Z4132,Z527,Z527⟩,(R (R Z1372 u92 92) u123 123),(R Z2376 u106 106),Z3505⟩,⟨Z709,(R u96 Z1570 96),(R u50 Z2551 50),Z3759⟩,⟨Z939,Z1831,Z2808,Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3934,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z984,Z1879,(R Z2854 u120 120)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4026,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1176,(R u121 Z2109 121),Z3318⟩,⟨⟨Z583,Z4160,Z583,Z583⟩,Z1466,(R u43 Z2401 43),Z3586⟩,⟨(R u96 Z781 96),(R u1 Z1647 1),Z2681,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3956,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1035,(R u6 Z1924 6),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z408 65),Z4047,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1255 121),(R (R Z2270 u106 106) u107 107),Z3376⟩,⟨(R Z628 u69 69),(R u90 Z1513 90),(R (R Z2459 u46 46) u64 64),Z3654⟩,⟨Z840,(R u50 (R u42 Z1701 42) 50),Z2738,Z3859⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3979,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1086 70),(R u7 Z1968 7),(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u43 Z481 43),(R Z4086 u120 120),(R u43 Z481 43),(R u43 Z481 43)⟩,Z1322,(R Z2323 u125 125),Z3441⟩,⟨(R u70 Z677 70),Z1550,(R u57 (R u50 Z2497 50) 57),Z3713⟩,⟨Z913,Z1778,Z2768,Z3882⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4005,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1124 7),(R u71 Z2004 71),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z551 u44 44),Z4137,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1384,(R Z2381 u106 106),Z3510⟩,⟨(R u71 Z721 71),Z1576,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3763⟩,⟨Z950,Z1839,Z2813,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3938,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z999 u92 92),Z1884,Z2862⟩,⟨⟨Z368,Z4030,Z368,Z368⟩,(R u96 Z1200 96),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3327⟩,⟨⟨Z592,(R Z4164 u120 120),Z592,Z592⟩,(R Z1477 u125 125),Z2416,Z3602⟩,⟨(R u1 Z798 1),(R Z1661 u41 41),(R (R Z2694 u114 114) u120 120),Z3828⟩⟩,⟨⟨⟨Z161,Z3967,Z161,Z161⟩,Z1043,(R u70 Z1941 70),(R u121 Z2944 121)⟩,⟨⟨Z417,Z4069,Z417,Z417⟩,(R u121 Z1261 121),(R (R (R Z2297 u41 41) u46 46) u61 61),Z3384⟩,⟨(R u6 Z641 6),(R u96 (R u90 Z1518 90) 96),Z2465,Z3661⟩,⟨(R u50 Z858 50),(R Z1742 u114 114),(R Z2751 u125 125),Z3863⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3985,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1095 70),(R u7 Z1976 7),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z495,Z4104,Z495,Z495⟩,Z1339,(R Z2328 u125 125),Z3469⟩,⟨(R u7 Z691 7),(R u96 Z1561 96),(R u57 Z2505 57),Z3719⟩,⟨Z925,(R Z1798 u107 107),Z2788,Z3895⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4009,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1139 71),Z2022,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z557,Z4142,Z557,Z557⟩,Z1428,Z2386,Z3519⟩,⟨(R u71 Z729 71),(R u96 Z1615 96),(R (R Z2615 u52 52) u59 59),Z3780⟩,⟨Z956,Z1847,Z2823,Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
