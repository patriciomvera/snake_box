import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2472821 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16912539772) (lf 155653) (lf 155653)) (lf 8560081976655523119240) (lf 132505178595529) (lf 132506789224625)) (node (node (lf 1695903) (lf 13423263816) (lf 1695903) (lf 1695903)) (lf 103916265447573) (lf 12765570287405265141786) (lf 3260687)) (node (lf 1253401) (lf 15235342531) (lf 140752388227232) (lf 3375445)) (node (lf 2617548835) (lf 58829979607107) (lf 1062978719843958954) (lf 3506559))) (node (node (node (lf 73733) (lf 14362484822) (lf 73733) (lf 73733)) (lf 1053937981860438178) (lf 6107586579) (lf 17181909176)) (node (node (lf 10134659219) (lf 2031802) (lf 10134659219) (lf 10134659219)) (lf 101717107875993) (lf 68725718605909) (lf 3309861)) (node (lf 828750302635278472) (lf 117111747289283) (lf 6644342821) (lf 3318163)) (node (lf 29140078370853) (lf 5167996997) (lf 8389501005) (lf 1523845))) (node (node (node (lf 1630343) (lf 109961363914776) (lf 1630343) (lf 1630343)) (lf 12684992677) (lf 1531274456545771540) (lf 25636487262)) (node (node (lf 83417800140907063963435012) (lf 138552693194836) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1548349) (lf 139103053766813) (lf 3391797)) (node (lf 981886983952629915) (lf 118210990497987) (lf 1071984270166999238) (lf 3391851)) (node (lf 1324114368157466630) (lf 15906480325) (lf 7584211051) (lf 2031749))) (node (node (node (lf 1679505) (lf 128654135607336) (lf 1679505) (lf 1679505)) (lf 132503030833321) (lf 1540278906820018198) (lf 3482023)) (node (node (lf 1252013892092182534) (lf 131957099724906) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 1135011022429847708) (lf 14967070879) (lf 3227975)) (node (lf 14832607389) (lf 1477224663142154308) (lf 1117024664621465768) (lf 3252619)) (node (lf 10920688686960707141640) (lf 16040730831) (lf 1080995317913796782) (lf 13422878792)))) (node (node (node (node (lf 9518817198302440767492) (lf 11275477032) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 163830185680930) (lf 16174948557) (lf 9445818464107209818288)) (node (node (lf 270353) (lf 15436529766) (lf 270353) (lf 270353)) (lf 101167217803412) (lf 121510733439131) (lf 3227927)) (node (lf 1261025489527668744) (lf 1613893) (lf 876643) (lf 3490133)) (node (lf 3422904355) (lf 120410416455883) (lf 68727060930667) (lf 1089543))) (node (node (node (lf 1122437) (lf 15704342545) (lf 1122437) (lf 1122437)) (lf 3288703013) (lf 14295916691) (lf 208915598770268)) (node (node (lf 14161207443) (lf 119860189937736) (lf 14161207443) (lf 14161207443)) (lf 136901614280873) (lf 68725718556749) (lf 3375401)) (node (lf 155033018785810) (lf 954875284410613892) (lf 1603340847549022244) (lf 3391845)) (node (lf 88253503491431971867082756) (lf 6241787981) (lf 132507057873069) (lf 14228168788))) (node (node (node (lf 79791760605864921497911300) (lf 128653061865496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702699) (lf 121510330671253) (lf 17249018097)) (node (node (lf 117108525670547) (lf 131955757547606) (lf 117108525670547) (lf 117108525670547)) (lf 8389107757) (lf 16980353229) (lf 3522869)) (node (lf 6241361941) (lf 127008023060679) (lf 1071983720075411622) (lf 3309935)) (node (lf 100617059377319) (lf 5436465227) (lf 61030076833871) (lf 1187975))) (node (node (node (lf 1679517) (lf 12215287860) (lf 1679517) (lf 1679517)) (lf 3557187619) (lf 122609976631447) (lf 3178761)) (node (node (lf 118207768879251) (lf 138554572243056) (lf 118207768879251) (lf 118207768879251)) (lf 4094042145) (lf 122610245099679) (lf 3424585)) (node (lf 14966595743) (lf 114912455614661) (lf 1925227) (lf 3375485)) (node (lf 1333091880732508168) (lf 14966972615) (lf 1974385) (lf 14362402902)))) (node (node (node (node (lf 1204359) (lf 1491089) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 5839167571) (lf 811059)) (node (node (lf 1319057) (lf 16912924796) (lf 1319057) (lf 1319057)) (lf 12349530278) (lf 120410684874907) (lf 3473689)) (node (lf 88520954929289) (lf 5704818755) (lf 6913024067) (lf 3424599)) (node (lf 11476983971) (lf 129207314784459) (lf 7315742765) (lf 10201636888))) (node (node (node (lf 1105927) (lf 2031633) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 14698569923) (lf 141304224653533)) (node (node (lf 15944596496403) (lf 16644636744) (lf 15944596496403) (lf 15944596496403)) (lf 1116994424628740248) (lf 14832853205) (lf 3506473)) (node (lf 102814874558611) (lf 56629748359235) (lf 1612349146651181094) (lf 3539301)) (node (lf 99517413531813) (lf 7315628109) (lf 139104396091565) (lf 14630821978))) (node (node (node (lf 7379454313395251101828) (lf 98967321215016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452267) (lf 117112082825364) (lf 3195139)) (node (node (lf 117110136316053) (lf 128657491050586) (lf 117110136316053) (lf 117110136316053)) (lf 103916399665325) (lf 9298154428528259072156) (lf 3473729)) (node (lf 10537361557) (lf 127008023109831) (lf 136904835915977) (lf 3441009)) (node (lf 127005338427555) (lf 5302214727) (lf 132507192090855) (lf 11275395112))) (node (node (node (lf 148439304372230) (lf 117659824472116) (lf 148439304372230) (lf 148439304372230)) (lf 33538661834789) (lf 122060220809366) (lf 3195149)) (node (lf 100615985488019) (lf 5033746499) (lf 17248805073) (lf 3162443)) (node (lf 999887088878043286) (lf 1044949476249747652) (lf 131407546245323) (lf 3473789)) (node (lf 128104447402121) (lf 1712209) (lf 1657386792661942320) (lf 15436144742)))) (node (node (node (node (lf 1597587) (lf 13422960712) (lf 1597587) (lf 1597587)) (lf 129204361715875) (lf 6107619411) (lf 1851602)) (node (node (lf 1812111379) (lf 14631256154) (lf 1812111379) (lf 1812111379)) (lf 12282282134) (lf 990912328639266970) (lf 3195163)) (node (lf 101715631349909) (lf 5704884293) (lf 15504007331) (lf 3391835)) (node (lf 1351717) (lf 981897982156300482) (lf 7584194637) (lf 12080685108))) (node (node (node (lf 581639) (lf 92369177608216) (lf 581639) (lf 581639)) (lf 15906218155) (lf 51132995625029) (lf 140754468831420)) (node (node (lf 29139004497941) (lf 126458065109076) (lf 29139004497941) (lf 29139004497941)) (lf 12617998490) (lf 121510733455565) (lf 3244331)) (node (lf 120409073901723) (lf 56630687883331) (lf 128108608643239) (lf 3457383)) (node (lf 810742502202318980) (lf 14027432133) (lf 1135037413930401964) (lf 15704563818))) (node (node (node (lf 630829) (lf 116559507521576) (lf 630829) (lf 630829)) (lf 7583703085) (lf 52232641470535) (lf 3293443)) (node (node (lf 7822230220957683957892) (lf 128658296356966) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139100906021021) (lf 6376054863) (lf 3178821)) (node (lf 12684894365) (lf 8486466157489772093574) (lf 136905372803241) (lf 3391859)) (node (lf 8486285992611741450374) (lf 7449731143) (lf 132507192058031) (lf 1491079))) (node (node (node (lf 1302663) (lf 131953475846196) (lf 1302663) (lf 1302663)) (lf 1387141674136125460) (lf 1794139) (lf 3326221)) (node (lf 6715326495144419672198) (lf 14161584323) (lf 140752388325584) (lf 3178833)) (node (lf 10805829785) (lf 1044949476249731208) (lf 129207851638955) (lf 3383707)) (node (lf 128104447385737) (lf 12396716465226540220432) (lf 132507192074449) (lf 16107233392))))) (node (node (node (node (node (lf 286725) (lf 10200743953) (lf 286725) (lf 286725)) (lf 8560118005452542083208) (lf 16174948559) (lf 9445818464107210014928)) (node (node (lf 1695919) (lf 14228570196) (lf 1695919) (lf 1695919)) (lf 103915996881045) (lf 122610379350219) (lf 3293455)) (node (lf 10330320810210796666888) (lf 14161633475) (lf 140752254009504) (lf 3391829)) (node (lf 3422855203) (lf 12175256455500821782594) (lf 1071985919098699946) (lf 3539327))) (node (node (node (lf 172037) (lf 14630920282) (lf 172037) (lf 172037)) (lf 1417261) (lf 14430150867) (lf 16712007864)) (node (node (lf 10403094675) (lf 16912957564) (lf 10403094675) (lf 10403094675)) (lf 136901614297257) (lf 51133398294557) (lf 3211559)) (node (lf 828750302635262088) (lf 117111747322053) (lf 195720318304324) (lf 3342687)) (node (lf 3020234789) (lf 6241755211) (lf 8389500973) (lf 13422362629))) (node (node (node (lf 1122313) (lf 116558433779736) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 1531270608053633044) (lf 141304224751857)) (node (node (lf 83418980732527781374738436) (lf 119861129461846) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 4094074925) (lf 14832804045) (lf 3424565)) (node (lf 1286173) (lf 127007083520195) (lf 1071984270166999206) (lf 3441003)) (node (lf 96218610196643) (lf 15906611405) (lf 7584211047) (lf 16912449541))) (node (node (node (lf 1286277) (lf 131952670539816) (lf 1286277) (lf 1286277)) (lf 797232803100295312) (lf 1540282755446259734) (lf 3514795)) (node (node (lf 1252047976952643590) (lf 16644915306) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1135011022027194524) (lf 14967038159) (lf 3342663)) (node (lf 8117414157133615939732) (lf 1477220814650114056) (lf 1080992019110232232) (lf 3449251)) (node (lf 1333091880732508196) (lf 13893198023) (lf 1080995317913600174) (lf 14227767303)))) (node (node (node (node (lf 1204357) (lf 12080021521) (lf 1204357) (lf 1204357)) (lf 96218878664867) (lf 16174948553) (lf 9445818464106941382832)) (node (node (lf 401425) (lf 15704965226) (lf 401425) (lf 401425)) (lf 103366241058964) (lf 122610245066955) (lf 3277079)) (node (lf 88520954929301) (lf 46734143692867) (lf 811075) (lf 3539285)) (node (lf 11208532131) (lf 129206509478091) (lf 62129722712109) (lf 139269))) (node (node (node (lf 1220741) (lf 15704662122) (lf 1220741) (lf 1220741)) (lf 4094042157) (lf 14698602707) (lf 208915598770236)) (node (node (lf 14161240211) (lf 126457259802696) (lf 14161240211) (lf 14161240211)) (lf 136901614280857) (lf 68725718556701) (lf 3408169)) (node (lf 87421711769747) (lf 954875284611965060) (lf 195720318058532) (lf 3424613)) (node (lf 95119098552483) (lf 7315529805) (lf 139104127639757) (lf 14362001413))) (node (node (node (lf 110512261243017) (lf 131951596797976) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 120960574963908) (lf 141304157634800)) (node (node (lf 117110136283283) (lf 16644751446) (lf 117110136283283) (lf 117110136283283)) (lf 8389107741) (lf 16980353181) (lf 3350935)) (node (lf 6241624093) (lf 118211393151171) (lf 136905372803303) (lf 3342703)) (node (lf 127005338443943) (lf 5436465223) (lf 7449960527) (lf 10200743943))) (node (node (node (lf 1679533) (lf 12483723316) (lf 1679533) (lf 1679533)) (lf 3557187603) (lf 118211661586583) (lf 3227913)) (node (node (lf 100615985504407) (lf 16913465468) (lf 100615985504407) (lf 100615985504407)) (lf 175925887369248) (lf 1004422578034032798) (lf 3457353)) (node (lf 10671579287) (lf 128106595147973) (lf 13355938164705535475786) (lf 3391869)) (node (lf 1333091880732491784) (lf 16040714439) (lf 1657386792662171728) (lf 14630469639)))) (node (node (node (node (lf 1335431) (lf 1523729) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 6107603027) (lf 679987)) (node (node (lf 1450129) (lf 13423296584) (lf 1450129) (lf 1450129)) (lf 12349530262) (lf 999920078253867210) (lf 3490073)) (node (lf 101715631349911) (lf 46734412161093) (lf 6913024035) (lf 3473751)) (node (lf 15235080355) (lf 129206509461699) (lf 68726792478797) (lf 11274616837))) (node (node (node (lf 73735) (lf 2031761) (lf 73735) (lf 73735)) (lf 11879686315) (lf 14698569875) (lf 141304224653501)) (node (node (lf 29138736029715) (lf 138551887888456) (lf 29138736029715) (lf 29138736029715)) (lf 1116994424494424216) (lf 14832853197) (lf 3522857)) (node (lf 120409073885339) (lf 47834058006599) (lf 1612345298024710182) (lf 3359079)) (node (lf 6641602578041397330052) (lf 13758980293) (lf 1135039063399416012) (lf 15435874309))) (node (node (node (lf 237585) (lf 12215189544) (lf 237585) (lf 237585)) (lf 16040452263) (lf 990909030104334484) (lf 3219847)) (node (node (lf 117110136348821) (lf 131956025983066) (lf 117110136348821) (lf 117110136348821)) (lf 103916399665309) (lf 1826911) (lf 3522881)) (node (lf 12684861595) (lf 7896134315035445444742) (lf 136904835915945) (lf 3457393)) (node (lf 127005875298467) (lf 6375989323) (lf 132507192090831) (lf 12080021511))) (node (node (node (lf 1302673) (lf 119858847760436) (lf 1302673) (lf 1302673)) (lf 33538661834773) (lf 118211594469526) (lf 3244301)) (node (lf 118208171532435) (lf 97322144410151951708749891) (lf 17248788689) (lf 3195211)) (node (lf 1318945) (lf 936859236700815496) (lf 131407546245291) (lf 3506557)) (node (lf 128104984289445) (lf 62127843434569) (lf 1657386792527724592) (lf 15704342535)))) (node (node (node (node (lf 1597603) (lf 14227767313) (lf 1597603) (lf 1597603)) (lf 129205167055019) (lf 5839151171) (lf 141303956185273)) (node (node (lf 3422724115) (lf 15436562534) (lf 3422724115) (lf 3422724115)) (lf 101717107974313) (lf 999919527894007962) (lf 3490077)) (node (lf 101715631349897) (lf 97926090784102505085681668) (lf 15772442819) (lf 3490139)) (node (lf 29139809902627) (lf 1053955576194228418) (lf 7584194605) (lf 1490949))) (node (node (node (lf 1122439) (lf 98966247473176) (lf 1122439) (lf 1122439)) (lf 11879686309) (lf 46734814781461) (lf 140754468700348)) (node (node (lf 46731190542357) (lf 128657088397396) (lf 46731190542357) (lf 46731190542357)) (lf 103366643761306) (lf 139103053766869) (lf 3309867)) (node (lf 120409073868947) (lf 56630687948871) (lf 131407277777063) (lf 3506535)) (node (lf 1368103) (lf 14832771277) (lf 1135039063399170220) (lf 16107044869))) (node (node (node (lf 9887797121271134814212) (lf 117659019165736) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7583703081) (lf 52232641372183) (lf 3350935)) (node (node (lf 7822230220957885309060) (lf 131956831289446) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 139100905971885) (lf 1576312102422495310) (lf 3195205)) (node (lf 14832378013) (lf 8486466157489704943750) (lf 132506789159081) (lf 3424627)) (node (lf 8486322021408760414342) (lf 7449862223) (lf 131407411994831) (lf 1523719))) (node (node (node (lf 1433735) (lf 16644472884) (lf 1433735) (lf 1433735)) (lf 1387137825643986964) (lf 12765570287955625001034) (lf 3162383)) (node (lf 7895918115861830975622) (lf 15235326147) (lf 122060556337312) (lf 3211601)) (node (lf 10805813401) (lf 1663051) (lf 1071986469458690250) (lf 3408255)) (node (lf 101716705222793) (lf 114912858317001) (lf 141303419347177) (lf 2031623))))) (node (node (node (node (node (lf 548883) (lf 10201735192) (lf 548883) (lf 548883)) (lf 8560118009301034123400) (lf 14027432137) (lf 9445818464107210014896)) (node (node (lf 927837191354318982) (lf 14362787926) (lf 927837191354318982) (lf 927837191354318982)) (lf 103366442524836) (lf 122610379350171) (lf 3326223)) (node (lf 1261025489527685140) (lf 15235375299) (lf 1859683) (lf 3424597)) (node (lf 2886000675) (lf 12175328513094859710530) (lf 1941613) (lf 57349))) (node (node (node (lf 303109) (lf 15435874321) (lf 303109) (lf 303109)) (lf 3288703019) (lf 14698586323) (lf 140754200363192)) (node (node (lf 14161191059) (lf 116561655005256) (lf 14161191059) (lf 14161191059)) (lf 136901614297241) (lf 68725718605901) (lf 3227943)) (node (lf 1269787) (lf 918844288368394372) (lf 195720318304292) (lf 3514795)) (node (lf 3557105701) (lf 7315497035) (lf 139104396091627) (lf 13422862408))) (node (node (node (lf 40134926082057) (lf 119856968712216) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 12544200348022960848916) (lf 17249050873)) (node (node (lf 99516071190675) (lf 126458199326806) (lf 99516071190675) (lf 99516071190675)) (lf 4094074909) (lf 16980353237) (lf 3473717)) (node (lf 1946378261) (lf 118211393167559) (lf 1044962122311188646) (lf 3457387)) (node (lf 100616656707747) (lf 8707854109071898132676) (lf 7584211023) (lf 16912523388))) (node (node (node (lf 1417349) (lf 16644374568) (lf 1417349) (lf 1417349)) (lf 1080961229026328720) (lf 12617996332616565440534) (lf 3547567)) (node (node (lf 87421443301523) (lf 138554169589866) (lf 87421443301523) (lf 87421443301523)) (lf 499761) (lf 14967038111) (lf 3375433)) (node (lf 10805829787) (lf 1477224663142154248) (lf 1117020816129196200) (lf 3187075)) (node (lf 10920688686960707141640) (lf 14966972619) (lf 1080995317645164718) (lf 14228185172)))) (node (node (node (node (lf 1335429) (lf 12080783412) (lf 1335429) (lf 1335429)) (lf 102816082665643) (lf 8855378520966094717072) (lf 9445818463007429755056)) (node (node (lf 663569) (lf 16107618416) (lf 663569) (lf 663569)) (lf 846777897163456660) (lf 122610245066907) (lf 3408153)) (node (lf 84122774184073) (lf 4899512387) (lf 811043) (lf 3359063)) (node (lf 11476967587) (lf 120410282221763) (lf 8389501035) (lf 1089553))) (node (node (node (lf 1351813) (lf 16107044881) (lf 1351813) (lf 1351813)) (lf 4094009381) (lf 14430134467) (lf 208915598639164)) (node (node (lf 945840594210685075) (lf 128656283091016) (lf 945840594210685075) (lf 945840594210685075)) (lf 136901614182553) (lf 12839352759550854397980) (lf 3424553)) (node (lf 102815008792731) (lf 1630279) (lf 1892455) (lf 3457381)) (node (lf 99517145063587) (lf 6241755205) (lf 139104127639725) (lf 14362386518))) (node (node (node (lf 6198790635083801870468) (lf 16644243480) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040468655) (lf 990909030104334484) (lf 3162371)) (node (node (lf 99516339658901) (lf 138552827412566) (lf 99516339658901) (lf 99516339658901)) (lf 68723570810925) (lf 139103053717709) (lf 3408193)) (node (lf 85837127663781805736280084) (lf 127007486173379) (lf 132506789404873) (lf 3375473)) (node (lf 127005875314855) (lf 6376005711) (lf 7449927759) (lf 10201653272))) (node (node (node (lf 918828892453732484) (lf 109963242962996) (lf 918828892453732484) (lf 918828892453732484)) (lf 1378130076700524562) (lf 122609976533143) (lf 3293449)) (node (lf 118208171548823) (lf 4765294659) (lf 14967087313) (lf 3490121)) (node (lf 14966579355) (lf 110514274869385) (lf 13355938164705535475754) (lf 3416479)) (node (lf 128104447402149) (lf 16040845519) (lf 1657386792662171696) (lf 14630838362)))) (node (node (node (node (lf 1597575) (lf 1523857) (lf 1597575) (lf 1597575)) (lf 129205167038635) (lf 5704933443) (lf 203416228479026)) (node (node (lf 1712273) (lf 14228602964) (lf 1712273) (lf 1712273)) (lf 101167352037526) (lf 999920078253867162) (lf 3522841)) (node (lf 101715094462601) (lf 5167980613) (lf 15772475619) (lf 3490135)) (node (lf 15235113123) (lf 129207314800843) (lf 68726792478765) (lf 11275378728))) (node (node (node (lf 188423) (lf 16912449553) (lf 188423) (lf 188423)) (lf 11611234469) (lf 8043744303020015894674) (lf 141304224522429)) (node (node (lf 46730922074131) (lf 117661971955796) (lf 46730922074131) (lf 46730922074131)) (lf 103916399583387) (lf 16980353243) (lf 3162411)) (node (lf 102815008776339) (lf 56630151028807) (lf 1612349146650951718) (lf 3408231)) (node (lf 774711505958748292) (lf 14832738507) (lf 1135039063399415980) (lf 15436128358))) (node (node (node (lf 368657) (lf 12483625000) (lf 368657) (lf 368657)) (lf 1071953480082866342) (lf 120960574849172) (lf 3227907)) (node (node (lf 6641530511650192507012) (lf 16644784218) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 139100906021045) (lf 6376087639) (lf 3547567)) (node (lf 14832345243) (lf 8486430125394151096454) (lf 128108608430249) (lf 3482023)) (node (lf 127005875364007) (lf 7449731147) (lf 132507192090799) (lf 12080701492))) (node (node (node (lf 1433745) (lf 126455917625396) (lf 1433745) (lf 1433745)) (lf 29140480991253) (lf 122060220711062) (lf 3260685)) (node (lf 118209782145171) (lf 13356277955) (lf 17248788641) (lf 3244363)) (node (lf 2214830105) (lf 1044945627757707400) (lf 130307900137643) (lf 3539325)) (node (lf 101716168319113) (lf 62127843418185) (lf 132507192107241) (lf 15704580202)))) (node (node (node (node (lf 873787397950718084) (lf 14228267092) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167022243) (lf 5839151123) (lf 17181909224)) (node (node (lf 1812127763) (lf 15704997994) (lf 1812127763) (lf 1812127763)) (lf 101717107974297) (lf 1810525) (lf 3522845)) (node (lf 720660063086346376) (lf 112713432342723) (lf 15772442787) (lf 3277149)) (node (lf 2751766563) (lf 1053962173398221003) (lf 68727060930637) (lf 1491077))) (node (node (node (lf 1237127) (lf 12215058456) (lf 1237127) (lf 1237127)) (lf 12685025453) (lf 51132995510293) (lf 139104060407996)) (node (node (lf 46732801155093) (lf 131955623329876) (lf 46732801155093) (lf 46732801155093)) (lf 103366643761306) (lf 121510733455517) (lf 3227955)) (node (lf 837756402579759250) (lf 98530627489893313900199942) (lf 128108608413863) (lf 3539303)) (node (lf 56627600613411) (lf 15906513101) (lf 1957999) (lf 16107217008))) (node (node (node (lf 1286289) (lf 119858042454056) (lf 1286289) (lf 1286289)) (lf 132503030849709) (lf 1540282755446358086) (lf 3416479)) (node (node (lf 1237015) (lf 16644882534) (lf 1237015) (lf 1237015)) (lf 139100905971869) (lf 14967070935) (lf 3162439)) (node (lf 12684861589) (lf 1646665) (lf 136904835670185) (lf 3473779)) (node (lf 1384489) (lf 14027448519) (lf 131407411994799) (lf 1523847))) (node (node (node (lf 1695879) (lf 138550545711156) (lf 1695879) (lf 1695879)) (lf 1387141674136010772) (lf 12765570287955625000986) (lf 3211535)) (node (lf 7896026202252887867526) (lf 13624729795) (lf 140752388325536) (lf 3244369)) (node (lf 725166411895472272) (lf 58829979623499) (lf 1071986469458690218) (lf 3441023)) (node (lf 6789194545579406164104) (lf 14027448525) (lf 132507057856721) (lf 2031751))))) (node (node (node (node (node (lf 548899) (lf 11274616849) (lf 548899) (lf 548899)) (lf 1400875) (lf 132505178579145) (lf 8892402629997261095088)) (node (node (lf 139273) (lf 14631223386) (lf 139273) (lf 139273)) (lf 103366442524820) (lf 121510733439179) (lf 3277077)) (node (lf 1261021641035644936) (lf 8338874188302428700867) (lf 843875) (lf 3473749)) (node (lf 3422871587) (lf 12175328519692063703115) (lf 7584194667) (lf 1105925))) (node (node (node (lf 565253) (lf 15436226662) (lf 565253) (lf 565253)) (lf 3020251173) (lf 14295916739) (lf 2072701)) (node (node (lf 10403111059) (lf 117661166649416) (lf 10403111059) (lf 10403111059)) (lf 101716973658265) (lf 68725718605853) (lf 3309863)) (node (lf 50029725442067) (lf 954873085387358340) (lf 195719646969892) (lf 3375461)) (node (lf 3557138469) (lf 5436448837) (lf 132507057873101) (lf 14227767301))) (node (node (node (lf 79791760533807327459983364) (lf 126454038577176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8707709976289488486564) (lf 1531274456545656852) (lf 17249050865)) (node (node (lf 117108257235091) (lf 128657222615126) (lf 117108257235091) (lf 117108257235091)) (lf 8389107765) (lf 14832803997) (lf 3506485)) (node (lf 6241361947) (lf 127007486189767) (lf 1071984270166769830) (lf 3285391)) (node (lf 127004935774371) (lf 1695823) (lf 7449960551) (lf 1105937))) (node (node (node (lf 1417373) (lf 138549740404776) (lf 1417373) (lf 1417373)) (lf 1080961228892078224) (lf 122609976631495) (lf 3383707)) (node (node (lf 100615582834835) (lf 16644964464) (lf 100615582834835) (lf 100615582834835)) (lf 401441) (lf 122610245099727) (lf 3408201)) (node (lf 10805829783) (lf 1477224663142137864) (lf 1117024664621220008) (lf 3219847)) (node (lf 1333088032240467976) (lf 16040714443) (lf 1076488969238724782) (lf 14362001415)))) (node (node (node (node (lf 1597573) (lf 1490961) (lf 1597573) (lf 1597573)) (lf 129204361732267) (lf 1728595) (lf 811091)) (node (node (lf 1187977) (lf 2031798) (lf 1187977) (lf 1187977)) (lf 101717107859607) (lf 122610245001371) (lf 3424537)) (node (lf 101715094462613) (lf 5167947843) (lf 7181492323) (lf 3408215)) (node (lf 15235063971) (lf 129206375243971) (lf 7315742797) (lf 1187973))) (node (node (node (lf 1613957) (lf 16107315312) (lf 1613957) (lf 1613957)) (lf 7315234853) (lf 14430134419) (lf 1711436585126035516)) (node (node (lf 1220629) (lf 131954818023496) (lf 1220629) (lf 1220629)) (lf 833265998702641304) (lf 12839492372788972978204) (lf 3457321)) (node (lf 120407194837147) (lf 47833655337027) (lf 1612349146651181126) (lf 3506533)) (node (lf 99517413499043) (lf 7315497029) (lf 139104396091597) (lf 14630469637))) (node (node (node (lf 7379382255801213173892) (lf 138548666662936) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11745452199) (lf 120960574963860) (lf 3187075)) (node (node (lf 117108525703317) (lf 126458467762266) (lf 117108525703317) (lf 117108525703317)) (lf 68723570810909) (lf 139103053717661) (lf 3440961)) (node (lf 10805813403) (lf 127008023044291) (lf 132506789404841) (lf 3408241)) (node (lf 100617059360931) (lf 7449747535) (lf 13503521126143666995278) (lf 11274616839))) (node (node (node (lf 647185) (lf 116560312827956) (lf 647185) (lf 647185)) (lf 1482805) (lf 122060220809414) (lf 3178765)) (node (lf 118209782161559) (lf 5033730115) (lf 17248805085) (lf 3539273)) (node (lf 14966579351) (lf 128107132035269) (lf 13355938164155175485482) (lf 3441021)) (node (lf 128105521160359) (lf 8781650092566125297862) (lf 13577312605488510795824) (lf 15435874311)))) (node (node (node (node (lf 1335443) (lf 13422362641) (lf 1335443) (lf 1335443)) (lf 102816082649251) (lf 5704933395) (lf 1859795)) (node (node (lf 1204243) (lf 14362820694) (lf 1204243) (lf 1204243)) (lf 101167352037526) (lf 999920078253801626) (lf 3162395)) (node (lf 88520954912905) (lf 5704851525) (lf 15504007363) (lf 3359067)) (node (lf 1017906985415508131) (lf 129207314768067) (lf 8389533805) (lf 12080021509))) (node (node (node (lf 319495) (lf 16912621692) (lf 319495) (lf 319495)) (lf 12684992683) (lf 1744981) (lf 140754468831452)) (node (node (lf 46732801122323) (lf 119860995244116) (lf 46732801122323) (lf 46732801122323)) (lf 12617998506) (lf 14832853149) (lf 3195179)) (node (lf 120407194820755) (lf 56630687899719) (lf 128108608643271) (lf 3424615)) (node (lf 810742502000967812) (lf 15906480331) (lf 1080994218401956012) (lf 15704342533))) (node (node (node (lf 630801) (lf 109962437656616) (lf 630801) (lf 630801)) (lf 1450033) (lf 1761367) (lf 3252619)) (node (node (lf 7822122132367603810436) (lf 138553095848026) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 139100906021037) (lf 6376087631) (lf 3391811)) (node (lf 10805813397) (lf 8486466154191170060422) (lf 136905372803273) (lf 3359091)) (node (lf 6715398561535624495238) (lf 6375989319) (lf 132507192058063) (lf 1490951))) (node (node (node (lf 1695889) (lf 128654940913716) (lf 1695889) (lf 1695889)) (lf 1387141674136125476) (lf 999917328870719638) (lf 3293453)) (node (lf 118209782210711) (lf 13624713411) (lf 17248690337) (lf 3342667)) (node (lf 10805829789) (lf 1044949476249747592) (lf 131407411765419) (lf 3359103)) (node (lf 128105521160357) (lf 12396576851988690042896) (lf 141303419363561) (lf 16107044871)))) (node (node (node (node (lf 1089541) (lf 14362001425) (lf 1089541) (lf 1089541)) (lf 837765199746654370) (lf 6107586627) (lf 140754200363192)) (node (node (lf 3422773267) (lf 16107651184) (lf 3422773267) (lf 3422773267)) (lf 136901614297269) (lf 51133398294605) (lf 3227941)) (node (lf 828746454143238280) (lf 117111478853827) (lf 1053968771877191842) (lf 3342685)) (node (lf 3557072931) (lf 5436448843) (lf 68727060930605) (lf 1523717))) (node (node (node (lf 1368199) (lf 12483493912) (lf 1368199) (lf 1368199)) (lf 15906250925) (lf 1531274456545771588) (lf 909407)) (node (node (lf 46732801187861) (lf 16644735060) (lf 46732801187861) (lf 46732801187861)) (lf 12550750362) (lf 139103053766861) (lf 3375413)) (node (lf 981871590655615122) (lf 98531217785703672605851654) (lf 127008828350631) (lf 3359083)) (node (lf 1324080283297005574) (lf 14832738501) (lf 62129856929895) (lf 2031621))) (node (node (node (lf 1417361) (lf 126455112319016) (lf 1417361) (lf 1417361)) (lf 132503030849705) (lf 1540282755446358038) (lf 3449251)) (node (node (lf 47830433718291) (lf 138553901154406) (lf 47830433718291) (lf 47830433718291)) (lf 851282596235411612) (lf 14967070927) (lf 3211591)) (node (lf 14832345237) (lf 44535120453701) (lf 1117024664621465800) (lf 3506547)) (node (lf 26940786663461) (lf 14966989007) (lf 1080995317913796814) (lf 13422362631))) (node (node (node (lf 1433759) (lf 1523894) (lf 1433759) (lf 1433759)) (lf 103916265447589) (lf 12765561280206010400794) (lf 3244303)) (node (lf 7896026205551422750854) (lf 14161600707) (lf 1153043565163184288) (lf 3342673)) (node (lf 1335331) (lf 58829979639883) (lf 1071986469458493610) (lf 3473791)) (node (lf 8560118009301034123428) (lf 14027448521) (lf 141303419314385) (lf 16912449543))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa22476c0d108a1 0x3bc23948ef835a 0x23ce0e3854491e3 0x23d6216842f0039) (w 0x18a447bc65f0edd 0x23ee33e807091f3 0x1c432887670cf9 0xd2423748fd8012)) (q (w 0x2406163862a91ff 0x16ac03649038b2e 0x1ccc29749058b5a 0x24260cc8524920f) (w 0x16c32687650cdd 0x243605f890b8012 0x243e28d851d0039 0x14c2326c64d0011))) (q (q (w 0x194c33849118b7e 0x19f633e867180b6 0x160c12283b700d9 0xb6448249138afa) (w 0x245e25f806c922b 0x1c02483c667120d 0x1c0c22049198cce 0x145430c491b8cba)) (q (w 0x247e48c870c923b 0x148c490c6610e59 0x249609d84949247 0x1ce2493c0af0881) (w 0xedc31b49298eaa 0xedc11c806c9257 0x24be28c801c925b 0x1da439fc7790e7d)))) (q (q (q (w 0x1634480856b1263 0x16342b549338a12 0x161c2b649358a12 0x8742c149378a12) (w 0x24ee21184709273 0x194c328850b0011 0x24ae1da892a8ca7 0x149249ec4130c29)) (q (w 0xc5c293493f8a0e 0x250e3bc87329283 0xcec28785c90a5d 0xd8c1e583668b93) (w 0x251e324861c928b 0xa7c14a49498a96 0x9c01089449297 0x25362118472928b))) (q (q (w 0x1512370c7610dc1 0x1d8c3be494f8692 0x1bb24a9c71112a3 0x1ca429349558cc6) (w 0x25664aa86b092af 0x1a924a6c3491299 0x70433f86a58ec2 0x1e2c001878500e2)) (q (w 0x256e28385268007 0x1d424aec3350a5d 0x1de43bb495f8ec6 0x258e49086c492c3) (w 0x2596283827b0a4e 0x1c0a4b3c2a90c45 0x1c9436349698eda 0x1c1a4b6c70912d7))))) (q (q (q (q (w 0x110c4b7c72d0eaa 0x25ce322862092e3 0x1c224abc65d12ad 0x199436449758cc6) (w 0x109425884948d93 0x25e62de854292ef 0x1aaa4bdc4e908ed 0x1db43b5497d92ae)) (q (w 0x2606190844a92ff 0x260e27383950935 0xa4a4c2c6610d5d 0x10442214987853e) (w 0x262e20186089313 0x263601380231311 0x1ddc333874d0bd9 0x26461518292931f))) (q (q (w 0x1e4a4c9c2d50571 0x1714320499583c2 0x11741ec8640932f 0x1a663b386989333) (w 0x1a5a4cdc55d12cd 0xc8c22546978eca 0x267e1a48474933b 0x1a4a4d0c5570c39)) (q (w 0x16c403646938e4a 0x1ca63b687289347 0x137423849a58dce 0x26a63b686c0934f) (w 0x18824d5c3cf0c81 0xcb429749ad853e 0x26c62a5861c935f 0x42413e89a90d19)))) (q (q (q (w 0x26ce01280230042 0x7aa4dac3490a81 0x1ecc12d850712fa 0x155c2a887930f76) (w 0x84310861d0546 0x150a4bec027004a 0x170c29849b7839a 0x141c29949b98a0e)) (q (w 0x26f6283852e9377 0x23dc38249bf8b86 0x270e47b86c29383 0x256a4d1c5af1345) (w 0x1eba4e2c027004a 0x25c44a049c78856 0x272e4e1862c9393 0x1afc0f082e504f9))) (q (q (w 0x9401180210d52 0x135c4e3847083c3 0x258439349c789a6 0x1ab63b186ac939b) (w 0x1aca4e7c5cd0c81 0x4ec15f46b38cca 0x274e14f862293a3 0x18624eac5970c51)) (q (w 0x74c47a84730a7e 0x271c3bb89cf0f66 0x19fc0f080710cce 0xa8c32b81bb0f26) (w 0xa4c34482990f2e 0x1e143cd80e3130e 0x1e1c3c5801f0002 0xd52000c7ab01ba)))))) (q (q (q (q (q (w 0xb0415c40e385ea 0x195e4e287b283c3 0x26ca344c42b134d 0x261c3cb4785858e) (w 0x19143e187850f17 0xa8c0dd89948f0b 0x197435582930532 0xb1c13e86c105ce)) (q (w 0x1e2c01280230042 0x1e6c32287c30f0a 0x79c19b800285cf 0x1e8c3c9894506c6) (w 0x94310897d0546 0x1bac357879b004e 0x8c08486910cc2 0x1cb44e240038042))) (q (q (w 0x1b142a586610f66 0xba412d827d0f76 0x1e9a174c0250046 0x140c24e84c5088e) (w 0xd9c16383f10f86 0x1b0438186ed04fa 0x1aac358865d0cc6 0x1e8c3c982e903d6)) (q (w 0x188430e897d0546 0x9c01280230042 0xc0b989ad0f2e 0x406e82e70f36) (w 0x1ccc3bc86e48003 0x1c432d86848007 0x26aa173c72302e7 0x43df42e9879a)))) (q (q (q (w 0x196e19b852e8003 0xff41e246638a1e 0x195e2a586568d0b 0x7aa348c9430e4d) (w 0xaac31046af84b6 0x1bb63bc870c8d83 0x1c42391c91f08b9 0x254c22e47858ec6)) (q (w 0x1e4e4b1827c8f17 0x15023d5c9610ed1 0x1cb429349458a2a 0x187a4cac7070cc2) (w 0x170c32d49a78556 0x26ce2c687b69357 0x11d24e3c1d30529 0x1baa4ebc4e3068a))) (q (q (w 0x71414a46eb8eaa 0x1834126860293b3 0x2776307894093b7 0x245a4efc3470a81) (w 0x25428049178982 0x176430549e18122 0x27961df832893c7 0x150a4f3c92b0731)) (q (w 0x8124f4c5d903a2 0x133c4d149eb839a 0x12524f6c63b0c72 0xecc19449ef884a) (w 0x1d9437849f185ee 0x279c24386368de3 0x1d22243c6190606 0x1c42e786830e42))))) (q (q (q (q (w 0x260e21589828e93 0x148c4f3c96f087d 0x23e439549f3862e 0x18b24fbc52313eb) (w 0x25d422049f9858e 0x163431449fb8ee6 0x27fe19b845c93fb 0x148a326c64f0c99)) (q (w 0xc5c291464f92e2 0x104405e84409403 0x19be337805a9407 0x24fa502c1cd0531) (w 0x2042503c1990b0a 0x2f44c44a098546 0x282e2e385309313 0x15bc2b683a50705))) (q (q (w 0x17ac483874c8adf 0x19f633e8070920f 0x1a8c328c7670ca1 0x2e40824a0d8012) (w 0x161c291410582ea 0x1a3a508c509141f 0x1634315495f92be 0x163c18c85229427)) (q (w 0x105c485458f8a12 0xcbc1b14a15882a 0xc542914a17861a 0x286e14f82849433) (w 0x17b247bc8f70e55 0x24643ab4a1d83be 0x2466209893d0886 0x284a504ca091011)))) (q (q (q (w 0x19243044a1f91ee 0x288e2e3852e9443 0x1862332c6650da5 0xc5c4b846d38a3e) (w 0xe6c24d4a259402 0x28a62848524944f 0x1512515c4b50c75 0x74c2a44a2d83a6)) (q (w 0x28c62088440945f 0xa52519c2a90c3d 0x10cc09e4a358546 0x28e62e08640946f) (w 0x24c04782a313d5 0x28ee0c7861893d7 0x181a51ec411087d 0xc5c21f4a3f8b7a))) (q (q (w 0x290e12d85ec9483 0x2a407d4a459012 0xdca523c0730f92 0x7a2524c309065a) (w 0x26b44084a4b84b6 0xc240d2895a949b 0x23c19b881906e6 0x1aba527c32d012a)) (q (w 0x20644178045034a 0x293c41385510a96 0x29460d2827c949f 0x202430e8a4f08b9) (w 0x1aac39688110546 0x199c32e86610e1a 0x28c438087030e0e 0x29344068411017a))))))) (q (q (q (q (q (q (w 0x1c0e3918a308cbb 0x2014386c2a51021 0x1274277865d0e47 0x1976410881d09a6) (w 0x1882518c2c10c59 0x197641984ef0cba 0x1f243c78517125d 0x117448f843e925f)) (q (w 0x247e2088337062e 0x293e387876d0eb1 0x294e00b80190a3d 0x1d5e33387570c29) (w 0x18402e84dd09a1 0x3d406b4a558cba 0x295e02e878f01de 0x20ac52cc5150af5))) (q (q (w 0x279c2954a5b904e 0x293440649e7862e 0x25024f3c9e7034a 0x29760d2827712c6) (w 0x23d42c0821d1029 0x20ac28a8619090e 0x20244f385850b0e 0x152c2a98819105e)) (q (w 0x1dc3e4878f0aa2 0x1cda243c61d0826 0x279e3be88f58ec6 0x1cdc2228a490a5d) (w 0x1df4333865f0e02 0x201405e86410eee 0x170c04a808f054a 0x141c2f485631022)))) (q (q (q (w 0x1c8a524c1dd104e 0x19843838445017a 0x206418b89410e5a 0x694524882f0aae) (w 0x203450488270a0e 0x188430e8487149a 0x137441184131066 0x2074269849d09de)) (q (w 0x9ea243ca550cba 0x15441bb465d817a 0x25404786618692 0x1cb62c285228e47) (w 0x1cdc32f877d0c81 0x29260d2893e9413 0x24e2526ca530c31 0x131424349398a3a))) (q (q (w 0x3bc152812094ab 0x209a52fc091011e 0x28e42e1882b123a 0x209c2c28a4894c3) (w 0x24c30e854b0c12 0x29844178649012a 0x1ddc39586410b7a 0x1da43b786670cbe)) (q (w 0x203440482c70c5a 0x134c24e829f0546 0x121c52a88370846 0x197c27786208cbf) (w 0x29563d586408cbf 0x20ca530c7ab0c59 0x344091465f8cbe 0x29962cb882e94c7))))) (q (q (q (q (w 0x1d363bb87790e99 0x1b2413b4a678bd6 0x197c4084a698eea 0x1cc25884ea8cbf) (w 0x121e32f848700ee 0x1ccc33387690c51 0x199e06e845e8cbf 0x15b2399c9cb04ed)) (q (w 0x4ec51349319262 0x162431449cb8032 0x29ae21188fe944f 0x29b618481990a4d) (w 0x1ce63aa87390a5d 0xcdc537c45d0e26 0x29ce0a2812894e3 0x10d233fc67f00e1))) (q (q (w 0x190221ac0170036 0x170c19b8a758f16 0x29e62c38a2894ef 0x9e253dc3371379) (w 0x11ba384c70912d6 0x1914280496b8846 0x29fe3aa875294fb 0x1144050892f0c31)) (q (w 0x184391834f064a 0x14ba540c4230f1e 0x71c2a14a838b86 0x26fc5408826950b) (w 0x18a43b787630e6e 0x20bc2378597065a 0x127441986491276 0x2540488501106e)))) (q (q (q (w 0x296a540c423090e 0x28e41bd85bd0b86 0x1c5c3bb847b0c82 0x135431487690ef2) (w 0x192441785bb0b2e 0x106441b805f00c2 0x127454088211066 0x25404885011046)) (q (w 0x15741bb4777890e 0x25443ad4a5b9012 0x170c4a8c6150c82 0x24a43894a818a0e) (w 0x1dde2628776950f 0x1ddc2688a7d1065 0x254048805d00c2 0x29f625a8777890e))) (q (q (w 0x14144978a83104d 0x2a2618b84469507 0x2a2e28385971401 0x170441385151055) (w 0x15e415f4a8d8b86 0x2a3e2cb85ea8af3 0x1ba2548c4b10eed 0x197c4df46e98ec6)) (q (w 0x2a0c30c465f8b2e 0x27e43b787630e6e 0xc040c7851e8e6f 0xa2430c892f121e) (w 0x1f2439b880d053e 0x20bc19688370f1e 0x11bc32480f514ae 0x127425889e108e2)))))) (q (q (q (q (q (w 0x20cc3bb842b090e 0x1dfa39bc8111042 0x1d8c34747398e72 0x1ddc25a87368d1f) (w 0x1c943c086408e6f 0x1d8c39547818e2a 0x20444f58a44921f 0x1dc43aa85c10ea6)) (q (w 0x20bc2c4849d0c52 0x1d4e4158a7d106e 0x1d4a522c4b11039 0x29123a9c61d0c92) (w 0x1d8c3958523062e 0x1ddc24e86290ede 0x29162c38509106e 0x12ec40e841113e5))) (q (q (w 0x20642848587148a 0x1d4c2a58551105e 0x1cdc3bb849d1056 0x23e647c87048ea7) (w 0x1044522c317087e 0x20dc2cb84b1103a 0x1544417881914fa 0x1ddc39b849d0a96)) (q (w 0x16ec324860a94af 0x15041a983970af6 0x1d8c3824a938a2a 0x29162cb8a448e0b) (w 0xd7454985d1105e 0x1f2403b8061093a 0x115c04a809300be 0x12c440e841114ae)))) (q (q (q (w 0x1d4c3bb84b5106e 0xd0c19447538e6e 0x1d4c40c837706f2 0x23c3c780610962) (w 0x1d4e52b8777012a 0x1cdc24e83370cbd 0x1dde3a98827105e 0x1d8c184872b0a45)) (q (w 0x18a4196876f06e6 0x206428385970cbe 0x1274324882f0eee 0x1d4c4138095011e) (w 0x121c04a80910a02 0x96c2f9465f906e 0x197e53e865e8e57 0x1a2a3a9c995087d))) (q (q (w 0x1c407086810e8e 0xac017845281c3 0x1854527845c8d03 0xac0ae89a28d17) (w 0x14bc34885228eef 0x293e17b839a8d23 0x19ea491c9230eb9 0x142446c467b8eca)) (q (w 0xc0c1cd4a578a0e 0x24f253ec495092e 0x113a491c3171246 0xc5c3a9493d8846) (w 0x2a562098a409527 0x2a5e015802f08a1 0xd8a54cc4131525 0x1d6430a49a5934a))))) (q (q (q (q (w 0x2a6e2ac8a328eb3 0x35a4f9c50713e5 0x2a76144828502ba 0x2a7e034806b05bd) (w 0x2a8626484cb00d9 0x2a8e26784cd00d9 0xd4c1ee83eb0c0d 0x28b628c8a2c954b)) (q (w 0x9140a9892b00d9 0x18ec4f78aa78926 0x16da554c4250976 0xa62555c06900ce) (w 0x7341484aad83a6 0x1b763b286dc955f 0x16d2055c0ab1499 0x244a2d9c5b300d6))) (q (q (w 0x16d615f82b702a6 0x17b4315897f0e9d 0x2ace28385309563 0x2ac255ac419116d) (w 0xfc41b94ab78b2e 0x2aee10389369573 0x186255cc32d1571 0x87415b4abd8856)) (q (w 0x2b062e38640957f 0xafa561c55d0c49 0x8d415b4ac5849e 0x1db43b5862a958f) (w 0x64415b476b8582 0x2b2e0c681b69593 0x2b36051815101b1 0x1c463b1871108bd)))) (q (q (q (w 0x2236dc7670db5 0x1eac51346518ca2 0x106422e47ab9472 0x1c8433b4a2789aa) (w 0x8e4110467780b6 0x2b461c5857a959f 0xada33dc67b00e1 0x16a40364ad3842a)) (q (w 0x83412a4ad58b4e 0x1d063b6874095af 0x1b0a56cc4d5116d 0xd241b846c38ec6) (w 0x1d163aa874495b7 0xdda3aac42b08dd 0x176c2bd4add8096 0x17aa56fc3950a2a))) (q (q (w 0x1ac1714ae186be 0x2b96119826495c7 0x293a4f8c02f13e1 0xac5664a4f8766) (w 0x6ce01681b2959b 0x6da0dac02d0369 0xbc19541b7805a 0xc9601783248657)) (q (w 0x762194c02f0651 0xfc0ed41d9807e 0x6e601681b883b7 0x36a132c09304c9) (w 0xf407f40db8056 0x75e01f81d681ff 0x3ea07ec03d01f9 0xf407c40fb807a)))))))) (q (q (q (q (q (q (q (w 0x896112820881f3 0x132027c03b009d 0x2440be404d8076 0x99e049826682fb) (w 0x362131c09304c5 0xac06b40d98056 0x35601580d481af 0x142206c0950819)) (q (w 0xbc19340518076 0xd560208354864f 0xd5a1acc04106b1 0x1041a943578082) (w 0xd6e020835a86a7 0x27aa4f2c02f13c9 0x10407149eb8aa6 0x2b960498ae481c7))) (q (q (w 0x302565c2351595 0x8402440c18046 0xfe604683f88093 0xfda023c021008d) (w 0x9c18d43f7811a 0xcfe01c833e8637 0x70219ec0390679 0xdc0df41c1806e)) (q (w 0x6a601281a8837f 0x27a2061c0230185 0xab456149e98a32 0x2b9e2df86629587) (w 0x2a924e5c4331395 0x141c3484aa58082 0x195632a80088d23 0x16a004c6590011)))) (q (q (q (w 0x19cc02d46598cea 0x16e33c805a8ce7 0x532038c68300e1 0x1a740a646758d36) (w 0x9b635e826c829b 0x1852179c6d705e5 0x1d6c30a46798eba 0x18563af86148d07)) (q (w 0x1c6a34dc7250e29 0x1c9433a469d8e4a 0x1a5636a86948ceb 0x1c5a0a6c6d50299) (w 0x1db438c46bd8ef2 0xbce3b682f28dab 0x1a0a36bc76d0eb1 0x1d9435a46838ec6))) (q (q (w 0x1ade3b386b68d6b 0x19aa379c7670de5 0x1d8434f466b8ec2 0x19563b086548d3f) (w 0x1962136c76104d9 0x1c8433646598e8e 0x2639080088cdb 0x16a038c72100e1)) (q (w 0xf400e405b8d96 0x1f603e801c807b 0x72365c7870039 0xec00e40318062) (w 0xfe01f801c8077 0x72020c0410039 0x1ec00e407980f2 0x1c563e3801c80f7))))) (q (q (q (q (w 0x7238bc7c90039 0x1f7400e47198fda 0x1c863e8801c8e37 0x72392c7f10039) (w 0x1f5400e47478f9a 0x1d6e3f0801c8eb3 0x723aec7f50039 0x200400e475f8ffa)) (q (w 0x1d8e3ec801c8ec3 0x723b2c7e50039 0x1fe400e47678fd2 0x460088084803b) (w 0x212009c0130109 0xcc0244015802a 0x11e01980468093 0x11a024c0870091))) (q (q (w 0xa40274047810e 0x136014804c809f 0x2b92028c02900a1 0xb456540858492) (w 0x1b2e00f86ca8edb 0xea018c7890061 0x1e3438a403b8052 0x1c5e3c787168e2b)) (q (w 0x1c6a38cc7b10e31 0x1e54390471b8f42 0x1c963da87248e43 0x1d623a3c7910e8d) (w 0x1e943ad47598f32 0x1d763dc875c8eb7 0x1d823afc7c10ebd 0x1e743b147618f8a)))) (q (q (q (w 0x1d963d487648ec7 0x723b3c7ad0ecd 0x68c49f401d8f7a 0x6ce11a81b28ef3) (w 0x1e1e2bd82390b05 0x188a3c7c397060d 0xc9422547b18aa2 0x10941cb83910906)) (q (w 0xa1c12081b48f73 0x1f1e06587c58512 0x1f2641d82a510d1 0x16ea0d9c18d0365) (w 0x15223e6c57b0f0e 0x18aa3e8c041007e 0x5c3e347d59386 0x1f6607a82928f8f))) (q (q (w 0x112a3eec4290c31 0x723f0c45102be 0x1423f2c51b0a3a 0x145c2a04051811e) (w 0x1fb618f83728fd3 0x18623f8c16f01f5 0x18623fac4270a36 0xac14447f98a3a)) (q (w 0x163447047fd805a 0x142429148018b2e 0x148a572c75d1597 0x4f2574ca570b1a) (w 0x16fc2b54aeb82da 0x282e2878a0a95db 0x11ca577c3e906b5 0x1502578c041007a)))))) (q (q (q (q (q (w 0x2b542bd4af38a9a 0x87456a857c95eb 0x2be60e8854895ef 0x2bee1288253032d) (w 0x222a57ec04503d5 0x8742da4aff8b1a 0xf7c1f483769603 0x83e107857e9607)) (q (w 0x10fa582c69911f5 0x2c140944b078632 0x440098718960b 0x1882411c823002a) (w 0x154430e4b09854a 0x2c3606e82929617 0x2542587c3eb06a5 0x19ba4a8c50f0b8e))) (q (q (w 0x96c2f84b118de2 0x7a40c081c09627 0x68413b4b1583d6 0x2c5e07782928343) (w 0x23f258cc3f10c11 0x3bc2384b1b837a 0x2c7e2df8a42963b 0x2c8641287ef0cf9)) (q (w 0x1932210c4210ca9 0x9ea591c415082e 0x10ec2934b2592c6 0x150221dc27b0c1e) (w 0x127c5834b278ba2 0x109425d844e960f 0x12640518aea9653 0x2ca40ae806d1256)))) (q (q (q (w 0x91421286811552 0x1a0625d863b0c6e 0x18e2554c3e5149d 0x2a9c24a4aeb920a) (w 0x14aa553c63b0c6e 0x1141b34b29834a 0x54008803e9657 0x2cbe05f8278965b)) (q (w 0x117a598c4110d05 0x84c2be4b338822 0xc5c29542138a3a 0xc5c4ee843e966b) (w 0x2cde28488e293bb 0x2ce6043808b03d5 0x2cb259dc3170885 0x87a59ec1d306a2))) (q (q (w 0x105c328421f8322 0x14343294b3f882a 0x2d0628389408ca7 0xd8a5a1c54d1369) (w 0x2ec0844b45862e 0x21dc2e08878968f 0x2d2e18c867c9693 0x1e2e26c878b139d)) (q (w 0x11024ccc4d91331 0x2c725a6c417016e 0x14542a14b4f8856 0x2d4e2e388dc96a3) (w 0x1d7a5aac8f70c55 0x4c3904b578026 0x12b432c871c96b3 0x540098758895b))))) (q (q (q (q (w 0x18aa38ec80d0022 0x168c3bc480d8b46 0x54405180d496b7 0x2d7e0e7829096bb) (w 0x15220f3c1a503cd 0x5b424c4b6183aa 0x2d96022836296c7 0xe8e23e83a30901)) (q (w 0x124a5b3c4330c31 0xdac1924b6396c6 0x104422e4b6985ea 0x2db620d845c96d7) (w 0x173419a8739139d 0x2dbe211844a8e73 0x10fa5b6c32f16d9 0xcdc1b04b718826))) (q (q (w 0x2dd65ae845296e7 0x2dde17b83b30649 0x6f42984b798896 0x287449f45138a26) (w 0x18aa50ec9b90b2e 0x152c3114b7b8b3e 0x14bc307845c96fb 0xc642cc8b2896ff)) (q (w 0xfdc02d86fe9703 0x2e1628786d69707 0x24f25c3c4c50c75 0x121c2814b89898a) (w 0x1152243c091012a 0xac01787a9098a 0x121e24389e09717 0x28424f0c1a51671)))) (q (q (q (w 0x22c2f84b8d862e 0x248433c4b8f811a 0x2e4605784428cf3 0x273650889cd1471) (w 0x138c5964b9390c2 0x1be41fb4b9589ca 0x28e42e188d8972f 0x25b42214b998c82)) (q (w 0x29e60d28a789737 0x2e7617e83e306a5 0x2cea173c2e709b5 0x243c53c44db817a) (w 0x113a5d0c77d173f 0xc925d1c4250962 0x130c5b44ba585ea 0x2d125d3c93d08a2))) (q (q (w 0x91416f4b45808a 0x18741b7840c9753 0x140c27e83df0772 0xf7e32284c508aa) (w 0x110c5d5c9750c29 0x1da435e847a975b 0x2ec62cb85f2975f 0x29d25d9c08d0116)) (q (w 0x29d62e283338666 0x2ed63b787051675 0x11f25dbc0a101a9 0x135c3204bb98826) (w 0x21c1b388169777 0x25d459d4bbd811a 0xfa40714b3b8d8e 0x11525e0c473177f))))))) (q (q (q (q (q (q (w 0x150a015c02b005e 0x135c4e74bc38ba2 0x4c00a803c978b 0x24462878910978f) (w 0x16842d1830d1215 0x184413485250a4e 0x9f413b80b90166 0x2f2616386c3121e)) (q (w 0x2ce059826b04f1 0x2f2e0e682a30405 0xcbe20d832f08c1 0x1d725e6c3d711f5) (w 0x3e25e7c5170a32 0x25b42204bd182d6 0x19c25e9c27912db 0x18ac5e6814b0456))) (q (q (w 0x148c49087710c52 0x17ac2f683f506be 0xe42e185070b2e 0x2f5e24e8b6e97ab) (w 0x2a2c31483091036 0x1d3c487897f0a46 0x165c5c7881f0ea2 0x19c45e64a8b8a0e)) (q (w 0x8b418a814b179b 0x148c4e286290c56 0x1d3c487897f127e 0xe428385970ea2) (w 0x1dc4172862a97b3 0x17b45ea89c51242 0x2a2c2e1859717b2 0x148a545c3370b86)))) (q (q (q (w 0x1dfc4878a7f15c2 0x165c54586410efa 0x6a2545c5c30a0e 0x52c33b86a11202) (w 0x2e3c1168181075a 0x26e450e86290c56 0x29fc49f8523138a 0x1dfc48788f512fe)) (q (w 0x141c2cb877d0ef6 0xe9c1fb46a18b86 0xea41fb4a1d87ae 0x148c49087710c52) (w 0x17ac33d86f9143a 0xe42838597171e 0x1a8432083d71516 0xe45e64a1d8b86))) (q (q (w 0x2f3614f829095c3 0x20c4138880f1016 0xc6c20b8bd58d06 0x6ec0c086db0ca2) (w 0x11645ea4bd9875a 0x2b845ec86df067a 0x6ec1d6814b045a 0x26e4314862b05da)) (q (w 0x25fc49f8523138a 0x1d443a7890f11ea 0xe454583d7143a 0x1a8432085070b2e) (w 0xb942f644598b86 0x23d44bf87510c56 0x170c22c852f0e6a 0x1b5a172c5970a0e))))) (q (q (q (q (w 0x203222cc50d04d2 0x145459346a1859a 0x14341348682901b 0x19e633c8522938b) (w 0xf7a50ec3a10635 0x5f21efc15902ba 0x5a627c850302d2 0x9141ef806d077a)) (q (w 0xf7e26286370c76 0x2d7424a87b90931 0x1ee62128ba30962 0x1494545c61104ed) (w 0x2e0a570c90f0d86 0x18a416582c90752 0x2742324b278c56 0x1e1436a84810252))) (q (q (w 0x106434b87510e9e 0xf34256866f1486 0xea41e483cb079e 0xb241658629164e) (w 0xbaa1e4c5970c56 0x1d3a1e7c2cb02ea 0x2e0e52186978e52 0x2f5628485c10a46)) (q (w 0x25fc53f83c90be5 0x165c12d877b0efe 0xb1c0d28ae08793 0x2f6e0c2820897b3) (w 0xafa5eec16509f5 0xaf211bc2b9046e 0x243c2914bdf8472 0x102c2814be18ede)))) (q (q (q (w 0x2f9617a835a97c7 0x1b25f3c1330931 0x18dc16b82d90782 0x2fa634084bb0c76) (w 0x2a8c03683c10c6d 0x1b25f5c2d705b2 0x23f25f6c2db05ba 0xde25f7c3390676)) (q (w 0xc1b24bf18aae 0x2fd6543853297e7 0x19c2dc4bf788c2 0x34414345b980d2) (w 0x28a25fdc2ab17f3 0xf9424c4a29834e 0x2ffe2878a6e97fb 0x300618c83111215))) (q (q (w 0x2c6c2994c03817e 0x30162a883529637 0x18aa603c5430a92 0x1f5413c4c098ede) (w 0x142c286890a8fab 0x30362e18ab09817 0x78a607cbd90e41 0xab43104c1184b6)) (q (w 0x1c2638484469827 0x250413d860f1735 0x19325cdc1a5062e 0x9ea60ac50b0a1a) (w 0x86c2be443d887a 0x29d626c8a74982f 0xea61d383a91479 0x18a21c1c2ef0705)))))) (q (q (q (q (q (w 0x108c54b4c198952 0x306e2128452952f 0xbc014840b06f1 0x2dee1668b7a983b) (w 0x307260fc5cb0cf5 0x191431d4c1d8aae 0x308e2ac82ae9843 0x1b0c612c76f13f1)) (q (w 0x154c311427984f2 0x30a60b380fe984f 0x15f2597c2c5165d 0xf5c2974c2b849e) (w 0x30be10d82be985b 0x682618c1cb0a8d 0x128422041a18586 0x12843164c338826))) (q (q (w 0x30de16a828a986b 0xfe261cc30b1215 0xd9c61dc3630796 0xa6407782b2987b) (w 0xa6261fc79d0522 0x25fc3664c4183b2 0xb1c55846cd8c56 0x1dac39a4c4384b6)) (q (w 0x1dae2828531056e 0x1402622c07f01f5 0x3bc3444c4782fa 0x312e20884609893) (w 0xa401685531795 0x191431b402d8f3a 0x15ea626c49d1797 0x117a627c3950ba6)))) (q (q (q (w 0xb46074c5189aa 0x240c3da876f005b 0x3400582e50b2e 0x1884324801d001e) (w 0x2c00787fd0eb2 0x25cc3b047fd801a 0x3c006800b0ffa 0x3c006800b0ebe)) (q (w 0x1e9418b8b728ffb 0x19325b9c3f10816 0x1e2400f826b04d2 0xc342858526981f) (w 0x2e6c308894098a7 0x10646284c55834a 0x7641298c2a98a3 0x315e172801c9857))) (q (q (w 0x9f262cc4d9139d 0x310205cc2cf0172 0x1e74006807f01ee 0x30fc56281d898b7) (w 0x19ba562c52d001a 0xebc61fc311181e 0x9f262ec78d003e 0x1d1c3d480bd03c2)) (q (w 0x69456282a5152e 0x1c843fe879d04de 0x786007800d0016 0x1e74562c29f0ebd) (w 0x2c007800d0ffa 0x1104626876098bf 0x1ea405e84131866 0x1f041528a970e8e))))) (q (q (q (q (w 0x1d640f086c712ea 0x1ff43ce858518be 0x4fc007800d0e32 0x2c031852d18b6) (w 0x7844b18a488e33 0x3c006800b0e42 0x1e66562879883c3 0x316c09f871903c2)) (q (w 0x14b43fe879d00c6 0x1e84005800f001a 0x8c41628c5c83c3 0x29244ad827d04f6) (w 0x1c660d287291352 0x1143de8c1d0eb5 0x1a3439a8107137e 0x2f406e832d0e32))) (q (q (w 0x2a5c3d4847108de 0x1d1c39087590566 0x2b14007800b001a 0x78421584dd1892) (w 0x3400587fd0f3a 0x2dcc5f841e1801e 0x311a3d0c02f0052 0x186c1ad8aef0102)) (q (w 0xa4007837906e6 0x17c2031c063005e 0x96c03183f10b86 0x1eb429687a1003a) (w 0x1b9c3fe82b303c2 0x1d1c05e87190e9e 0x3400587210eb2 0xcdc5a247a1801e)))) (q (q (q (w 0x1ea43d0875a8f53 0x1d6405e87190dce 0x1d1c0f087ad0e42 0x2b14007800b001a) (w 0x3400587fd0f3a 0xa943af4719801e 0x34005875e8f43 0xa9438c47a9801e)) (q (w 0x1c663ce87fd0f52 0x18c3d6c40b0f79 0x2f245ec875b0b2e 0x1d8424e89f90ede) (w 0x1c643b28b8b0056 0xa943ac8747034a 0x1c840f087a9053e 0x3c006801f0016))) (q (q (w 0x1ff43ce878d0f12 0x13544ff402b8a5a 0x69c13e40638832 0xa8c3af41e18586) (w 0x34005802b0587 0xae3fe879d001e 0x1ff238cc34906e9 0x34005879d0586)) (q (w 0x1d663ca82c3801e 0x110c3c4c319187d 0x9ec13e8613058a 0x1e3400f89691352) (w 0x1ea6322861c8f2b 0x110433784ab0ec2 0x7c0058613181e 0x2b163c6800f001a))))))))) (q (q (q (q (q (q (q (q (w 0x154401780290e31 0x16f40dd8b508e33 0x29e42f881e30eba 0x3c006800b04b6) (w 0x78e0d2802b0f6a 0xa41bc83f10f5a 0x1e543a786ab005e 0x2b1413d86c51242)) (q (w 0x3418b875b0aa2 0xc64188800f0016 0x9bc08081dd0566 0x69401587b50ffa) (w 0x1e923cac0bd0eb2 0x1b1438c89211736 0x184c208827b0ece 0x694007800d0016))) (q (q (w 0xc5c4b88c548e33 0x1c643ca84428f4b 0x9bc08081dd0566 0x1ed405e87590ffa) (w 0x1e2429347958056 0x9ec13e8611058a 0x1c1c38589210d92 0x7c3ac81a50f2a)) (q (w 0x7200fc0bd0f1a 0xde41f8840b03c6 0x1c643d2875b0aa2 0x261416187210566) (w 0x784362892114fe 0x3c006800b003e 0x1ed43fe802f0052 0x2f413781010056)))) (q (q (q (w 0x181c2058aa4803f 0x20342a181d504c6 0x3c1598a970a96 0x14542e8879d00ca) (w 0xbe2a789b68053 0x1d742e885150052 0x16142cb858d0f7a 0x1e74007800d0016)) (q (w 0x2c01687c08053 0x9bc014800f001a 0xb63fe802b0f6a 0xa4016876f1201) (w 0x9bc01587b50ffa 0xa45c587608053 0x3400f87650202 0x28e200fc00b001e))) (q (q (w 0x5ac09f402989aa 0xb60b580fa8057 0x1962d182c90c55 0x1ff43ce801f0f31) (w 0x7e007800d0016 0x78e0228c3b1655 0x177460b42c38df6 0x1e843c846c58a2a)) (q (w 0x3400587fd003e 0x2972005c79d001e 0x1564312400d8c26 0x2f43d2400f8546) (w 0x9ea38cc411003f 0x242a3acc19f04d2 0x1e360d18789833a 0x1de649f87790f11))))) (q (q (q (q (w 0x6d2317c2c70c5d 0x1e26143828b0552 0x15223c8c5151579 0x54c09e47958b7a) (w 0x1e7626a86408f33 0x24523d0c3c10649 0x2c48247ad8016 0x1ef600589128f6b)) (q (w 0x24b2036c00b00d9 0x2c48b47c18016 0x203600589a28ffb 0x2a72482c00b13d9) (w 0x2c56a49138016 0x16d600585b4922b 0x2a8a48bc00b1541 0x2c3e8492d8016))) (q (q (w 0x10600580408fa3 0xfa4d1c00b15e1 0x2c03e403f8016 0xf6005803c80fb) (w 0x2bd203cc00b00f1 0x2c03d49ed8016 0x29760058b0080f7 0x2cb254bc00b15ed)) (q (w 0x2c59e4a9d8016 0x2a8e0058aa69543 0x2baa1efc00b07bd 0x2c5e34aa58016) (w 0x2b160058b94954f 0x2faa56ac00b17d9 0x2c5f44aeb8016 0x2bbe12c867c8017)))) (q (q (q (w 0x2bc614480a51225 0x1d1a57ac15d01a9 0x201400980150022 0x201605487f08e8f) (w 0x2bde2128bfd13dd 0x2c0601380250a55 0x4c00880150ec5 0x168450c4b2d9022)) (q (w 0x2cf60e585429433 0x102c27c4b458a9e 0x1b0c545852696a3 0xb7431d4a8b921e) (w 0xb6440642dd8f6a 0x2c125b9c63b0c6e 0x51e240847b028e 0x245c40682d70c71))) (q (q (w 0x2c125c5cb730996 0x2ee41ea8099028a 0x4fa582c6d508f6 0x107c2104b95829e) (w 0xf0c0b0806c883f 0x10cc21887628843 0xaa4155804c9737 0x250c3768b7e978f)) (q (w 0x106c20e8b1a96ff 0x2dfc22e85cd0c1e 0x259a58dc9430dda 0x9140364b7f8aa6) (w 0xb44169806c97d3 0x2fa25f6c28517d7 0x2fa6144828502ba 0x35a5f8c21d0b01)))))) (q (q (q (q (q (w 0x161c2b54bfd8032 0x307616a82b6981f 0xde261dc2e5105d 0x9ea5f2c37717ca) (w 0x113a61fc5270c22 0x134c27d4c4781a2 0x1862626c0950122 0x265a62ac32505f6)) (q (w 0x2a430c4c5b92c2 0xb0415b88148153 0x146428a80750442 0xbec3d04c5d80be) (w 0x24843b889008f43 0x318617d832498bf 0x20da631c13b0931 0x319624385970c8a))) (q (q (w 0x209a546ca8d0c81 0xdcc29b832d137e 0x319e04a808f06f2 0x2a32634c2fb0651) (w 0x313463389290efe 0x18421b8c690cbe 0x1914172883698cf 0x13ec2698a8c98d7)) (q (w 0x258432f80950122 0x141418b85230e4e 0x31966328c671032 0x121c6328649105d) (w 0x319e324848698cb 0x290c52dc32d14b5 0x1dfc47a8a7f1506 0x23c6268a390efa)))) (q (q (q (w 0x112c17d8325012a 0x185c32f8c65103a 0x20bc2df858700c2 0x209c4158a5318ce) (w 0x26fc0d28a5a8b7f 0x243c36188f5187e 0x1c746268a8d0efa 0x16fc28e87170196)) (q (w 0x1d40398077104e 0x2bc1848095011e 0xc94633882f089e 0x319440e844b05f6) (w 0x16fe03086170cbe 0x202453c81a50f25 0x6dc29f8c5d0402 0x20ac06583770e3a))) (q (q (w 0x145428c892f0aa2 0x319c41783250b7e 0x112c22782fb015e 0x1dc0308c65103a) (w 0x23c03a807300be 0x197c30b80950126 0x1862088a7080bf 0x27da049c4a10c51)) (q (w 0x1294314453f8b2e 0x1e4e2c685248b7f 0xa4a02fc05f1065 0xd52415c29903de) (w 0x27de237892f8602 0x296e14480a11225 0x15242a081ef0acd 0x2a0e05e8a2483df))))) (q (q (q (q (w 0x20ca546c3970925 0x17aa61fc4870c8a 0x2dc21edc3cd07b6 0x291440c4c4d8942) (w 0x20bc63588270e46 0x30fc41b84870c92 0x137441184a10826 0x208439b883309f6)) (q (w 0x24403a807300ee 0x1c8e61f8837012a 0x2492357c0450d5d 0x25844cc47378866) (w 0x2f413e48198dda 0x208e52382929043 0x20dc41986491875 0x208c30c482f987e))) (q (q (w 0x1c8c22b805f053e 0x2f643b747239066 0x192453248239202 0x1c744118c3f106e) (w 0x209c4f588090e46 0x1dc61f8837105e 0x1d6419807300ea 0x2042391c4310c31)) (q (w 0x64415f407580ea 0xcdc58d86e49013 0x1d603a8486904f 0x362243c2a50c45) (w 0x17409181210142 0x1763868091011e 0x10c415f81910e2d 0xa442758619091a)))) (q (q (q (w 0x314408881514be 0x13ec02e82ab0246 0x23c03980770cbe 0x10dc02f80950122) (w 0x10fa02ec83300ea 0x18b203ac4a90626 0xc4e165808f8956 0x197e02e8a911039)) (q (w 0x2074211805f0c31 0x109430c470d80ba 0x1dc38684eb0e2f 0x207427d805f00e6) (w 0x24432f809500ba 0x17e2d2863680bb 0x19ba039c2fd06a9 0x62c0da40778b36))) (q (q (w 0xb040cc82848123 0x16342848a130a4a 0x197e15280fa812b 0x6fa386c01901a9) (w 0x6042924811941a 0x62c48941818a1a 0x7141484815802e 0x20be10e857c903b)) (q (w 0x18f2419c9af06e5 0x6340da483785aa 0x26662088a44924b 0x18bc0d28ae10edd) (w 0x25e60dd89788c5f 0x27ae06882a70511 0x352506ca5b0525 0xa7414a4a47802e))))))) (q (q (q (q (q (q (w 0x9ac0614a5f81de 0x28f2061c27704fa 0x108c30c4a6592d2 0x1a5634a870a9523) (w 0x1f42385c0131539 0x17400880150026 0xb6053802c953b 0x22024efc9df1539)) (q (w 0x543924c3b948a 0x1c9602e80130022 0x30fe1ba83dd06f1 0x2f425e7c515179d) (w 0xf8c0394bd1814e 0x87e127821e80e7 0x2fc250ec2ef1439 0x146457c4bf18a3a))) (q (q (w 0x2d162ec8b4495f3 0x303a511c50f1445 0x1ecc5904c0f8a12 0x2fbe01c8bee9643) (w 0x17823c6c0250f19 0x1b22efc5df0106 0x28a22f0c05d02a2 0x15a457445918b22)) (q (w 0x2ba62c38bd49453 0xa625eacbd910bd 0x1c2a62ec03f007a 0x3dc238470b80ba) (w 0x319e129870a98cb 0x31ae2c2857b1001 0xdd41bb83b90651 0x54008876098db)))) (q (q (q (w 0x762637c05d0026 0x31c615182bf0322 0xa42639c15d05c5 0x67c4864c758392) (w 0x141c2914c77882a 0x1740088aa698f3 0x31f6053813c98f7 0x215263fc597113d)) (q (w 0x10444f94c81834a 0x321619b86909907 0xcdc5114c87862e 0x11ec1ea87489913) (w 0x1d264b086bd0c82 0x1a42645c37b0b05 0xdec49a4c8d8b8e 0x324652a89fc991f))) (q (q (w 0x1a42649c1d50a85 0xcb45114c95862e 0x32663828b70992f 0x21e264dc23304c5) (w 0x103427c4c9d85ca 0x3960728078993f 0x132650c3f10bd5 0x1e20fdc05d03f6)) (q (w 0x102c27d40f381e6 0x32961a2846e9947 0x28640a5822d0cf9 0x284c2c689fd0a4a) (w 0x55c0be4ca78a12 0x31f60b58c7c9953 0x150a4a7c555129d 0xe4c1104cab8aa6))))) (q (q (q (q (w 0xbf41cc43938036 0x2a1c2314cad87c6 0x17416e8636950f 0x4400a871a85bb) (w 0x1f1238dc05d0026 0x5c4a5829f0142 0x130c263806c995f 0x28407c4cb180ba)) (q (w 0x108c21780d69967 0x31f265accb308e2 0x545ac4cb782aa 0x1ed42be4b5980ba) (w 0x14643904cb980ba 0x90c1464cbb8a2e 0x1745f54cbd848a 0x32fe32489a097d7))) (q (q (w 0x13f428083bb0819 0x19c413481a08777 0x545ab41a18ca2 0x90c1454b5780ba) (w 0x17456a86391983 0x33161508b169987 0x2fe23c9c5090f25 0x108c2284cc782b2)) (q (w 0x12f425c806c9993 0x1042a34ccb80ba 0x1c2c00880150026 0xd1c2a34ccd80ba) (w 0x1eb2667c54d0bae 0x1743da47ad80ba 0x1ef602e87bc8f6b 0x13a036c05d00d9)))) (q (q (q (w 0x174026404f80ba 0x1f0602e87c0809b 0x20323fec05d0ff9 0x174482480d80ba) (w 0x1dde02e8776920b 0x16d248ac05d1229 0x17448b45b580ba 0x24b602e892c922f)) (q (w 0x4200ac05d0029 0x174009401180ba 0x27b602e89ec8027 0x2a5a52ec05d14b9) (w 0x1745504a9780ba 0x1a0602e86809543 0xf7a551c05d1545 0x17455243df80ba))) (q (q (w 0x2a9e02e8aa6954b 0x2b52562c05d1589 0x1745754ad580ba 0x2e02e800a95d7) (w 0x2e2a5b9c05d16e5 0x1745f64b8b80ba 0x2fa602e8be897db 0x10825e3c05d178d)) (q (w 0x84415b405d80ba 0x334626a8a708843 0x1424509858d1261 0x2e2e3238b8a9263) (w 0x19f2669c30908a9 0xb5c0364cd586fa 0xa2a66cc2d919af 0x17fc27e4cdb81a6)))))) (q (q (q (q (q (w 0x86610c80128bff 0x151266ec4a70cf9 0x2b52587c543161e 0x18ec31b85af8b5e) (w 0x33860d6828499bf 0x28262e38a091415 0x18e431b84cd15a9 0x16be48285af19c7)) (q (w 0x1574672c2a30c45 0x33a616b8ad299cf 0x185c2c18787043d 0x4cc1c8806c843f) (w 0x10944f78ceb8926 0x33ae675849499db 0xa52677c4a108fd 0x10443454cf1839a))) (q (q (w 0x33d6658844e99e7 0x33de2a181d513bd 0x35c67cc0670369 0x145c01e49139226) (w 0x103427d4cfb8a32 0x31d267ec15902c2 0x2a8423b4cff8536 0x4c3b34d0183aa)) (q (w 0x1023b3c0150022 0x340e1a783510022 0x19ca682c29b155d 0x176c63d469f8d3e) (w 0x5d45a34d078bba 0x161c5c18524968f 0x253407a8cfa9a13 0x140c271840c9a17)))) (q (q (q (w 0x343e1a780409a1b 0x112a688c3970af5 0x1f8406a4d1389de 0x72414c47e188a2) (w 0x29e42c38b829a2b 0x34662c48c429a2f 0x1d8a68dc0e70565 0x332268ec5190a2e)) (q (w 0x6c41464cc981a2 0x347e4b58884851b 0x28f421f84131185 0x174c2ea8c7a9a43) (w 0x2bdc52784989a47 0x16c431c4af7884a 0x31dc21f42db85b6 0x2d364a08b4d088e))) (q (q (w 0x31de1dc83bf0a05 0x233a546c4311519 0xafa692c8df0942 0x8ac2564d2782d6) (w 0x18ac31483f50296 0x1b2115c5ed0bd6 0xdbc27c4d2985b2 0x34b629e81969a57)) (q (w 0x124a697ccd90c79 0x192c27c4d3189be 0x34d628c86189a67 0x34de5f885df07dd) (w 0x22ba69ccae911b1 0x2ffa69dc8db066e 0x236c4708d3b0b8e 0x34ec6464bff9192))))) (q (q (q (q (w 0x200446d88e11192 0x34f61548284991b 0x238a69fc2a919c1 0x6944304b5396a6) (w 0x295c2938a2910ee 0x225c20888949a83 0x22f420888c89a87 0x351e28785309a8b)) (q (w 0x47c090815701b1 0x21dc573886c81b3 0x4f2090c87510e2 0xb9444f4ae782a2) (w 0x217c69c88da9a93 0x23942c388e89a73 0x85c0cb4d4b9002 0xdac17a83269a9b))) (q (q (w 0x1a403582e086d7 0xdbc1dc832a9a9f 0x354e17288e69aa3 0x23a26aac8010c55) (w 0x1ea507c8e5141e 0x2b9a6abc4310866 0x10cc03e4ae78146 0x273400e4d598862)) (q (w 0x171c46f4d5b8eba 0x29c07d4d5d91ca 0x3d41a580409abf 0xd2e238896b18f6) (w 0x139c00a80111345 0x3206640886a9ac3 0x358e52782f700f9 0x2d926b2ca5b0529)))) (q (q (q (w 0x34ec2324d67866e 0x178c54e4d699192 0x231c6b388489ad7 0x359e456886111b2) (w 0xf94631c43318c5 0x358c2494d6d8022 0x354c46e4d638e6e 0x10ac6b04d5391d6)) (q (w 0x155c2a885e49ac3 0x35c65f5828a9adf 0x1ca44bf8629141d 0x22fc51e88ca9ae7) (w 0x239a6bac72f12ea 0x35ca6bbc8eb0a7e 0xa741444d739a96 0x35ee14e82849af3))) (q (q (w 0x21e26bec19700f5 0xa6c14441218242 0x57c0b0828a9aff 0xa1414e80d682c3) (w 0x10444664d818516 0x12dc0364d839182 0x222c2c4888c9b0b 0x16041ca85e49b0f)) (q (w 0x156c1924d898afa 0x36361f780149b17 0x23826c7c2150b01 0x1d3c2f688e913fa) (w 0x148c49087290ee2 0x238c2848d769b23 0x238c50888e69aef 0x155c1924a119aea)))))))) (q (q (q (q (q (q (q (w 0x2f8652b8be09aeb 0x364e1df84b10651 0x23826cac4df07dd 0x23626cbc8db0b8e) (w 0x365e6cb85c30b82 0x27926ccc9fd1139 0x69443e4d9b8976 0xc941df84929b3b)) (q (w 0x2bfc5654d9f96ee 0x30a408f4da19116 0xa62614c1230f8e 0x2a9e0088aa70e16) (w 0x368e30c85390531 0x4f26d2c16d15cd 0x31ea5eec49717ba 0xa4c148803d039e))) (q (q (w 0xa4414e88049b4f 0x84c03c4da98532 0x15942e88a588427 0x369424c4a5996ee) (w 0x147401e4da58926 0x11cc6d5c61901ea 0xa4468d803c9b5b 0x84c0364d1b8532)) (q (w 0x27ba097c12f026e 0x2d8c1c8812f09c2 0x84e6d2844e826f 0x14746d7c2190af9) (w 0x11cc05089a29b63 0x36ce172888c9347 0x357a6dac1b10509 0x72414882990542)))) (q (q (q (w 0x17940974d5f954e 0x6ac0cb412f80fe 0x1c940098c569b6f 0x160262bc01118de) (w 0x2f726dcc57b04a2 0x27344464bdd89c2 0x28401e4dbb9116 0x2a7457c87d09b7b)) (q (w 0x2be614d8da6953b 0x355a0d4c69f0351 0x73c14c469f95f6 0x37060d088fa9b7f) (w 0xa643858dbf007d 0x319c6be85e49b7f 0xe546984d7d8afa 0x138409784949a63))) (q (q (w 0xa6c142412f9a62 0x35f610c8d7c9b87 0x13fa6e2c0cf089d 0x371e270849702ca) (w 0x37260b7816b092d 0x1c2a4bdc42b12f5 0x29c01e4dcb839e 0x37362198dbe814f)) (q (w 0x226a6e7c3e906a9 0x31ec14b4dd18b8e 0x374444e4dd38e16 0xa4408782989ba3) (w 0x10ac26e84929bab 0x37660758c7a9baf 0x21aa6edc2c710d5 0xd5423a4ddd93f2))))) (q (q (q (q (w 0x325e64b846e9bbf 0xa2c14282ab01ad 0x378e12d8ab69bc3 0xa2430c818f0f89) (w 0xa940b4418f853e 0x2045734de58c36 0x10946d28af7149e 0x1dbc4878da09bcf)) (q (w 0x137c2198da69b43 0x372463e84970932 0x279443f8de50526 0xca403489f11aa2) (w 0x36f41494de99142 0x315c43f8de516be 0x364c212812f1a62 0x37a4191836f1746))) (q (q (w 0x2e8c6c98de71142 0x2d7c43f412f9bd2 0x137c2708c5700f6 0x55c28184fb0c36) (w 0x2e8c6c9812f0192 0x4be450836f1bd2 0x4bc0abcb771b49 0x37a45d18d93084a)) (q (w 0x4bc2ab8156825f 0x37a45d18d93084a 0x754148412f9142 0x34c64878aca86df) (w 0x2e8c097855102ad 0x22846f484251b26 0x1f403c8c56825f 0x10941094de780f6)))) (q (q (q (w 0x37266e480fa8427 0x22840978d9b1795 0x15ec6dc85e4825f 0x37a65f8807d1b37) (w 0x37ae54e869f1ad5 0x8826a6cd4d0025 0x70c62b4ded9aae 0x138424b4def9a9a)) (q (w 0x134c6dd4df18272 0x37bc30b8af90926 0x2fc40d685df1b2a 0x318c18485611bce) (w 0x37c441b836b1aa2 0x1d7a57cc12f13e2 0x36546e54dbb97e2 0x13e415a85f7032e))) (q (q (w 0x36a26e5cdf1092e 0x375c6e5848d1012 0x318c4478d8118ba 0x35340e7888e98bb) (w 0x124c26f875f0026 0xdac6f88c6318ba 0xca457c8d5100d2 0x223a62ec12f13e2)) (q (w 0x63415b827f0522 0x37226c0c1b50122 0x36a66d38299053a 0x124c0c984df111e) (w 0x360462e86170a3e 0x37c457c855b1b76 0xc9c4f88c631bae 0x2be6194806b025e)))))) (q (q (q (q (q (w 0x317600981cf1a99 0x1d8a50fca1f1451 0x2b7c5f8803f1b52 0x27c46f88dd718c6) (w 0x123430c4adf825e 0x14640098217057e 0x36a6574801c9b03 0x137c6c087210eba)) (q (w 0x1534184864b1a56 0x318c6f88adf0aaa 0x2be4097883713e2 0x6442a44adf864e) (w 0x4e42f182bf15f3 0x34ae28c808100fe 0x224439a897f1aa9 0x9540dd81cf0a62))) (q (q (w 0xb041338d971a72 0x365462b8217056e 0x379c5f88a570bbe 0x154463188371be2) (w 0x1ac56f85570aba 0xca41938d5106d6 0x99e09789f10612 0x2b7e00981c31a99)) (q (w 0x379a133c9e504cd 0x2fac03682b70422 0x34c2af832313cb 0x8443af4dcb8196) (w 0xc8c5f5806d056e 0x109422780cb01a6 0xadc14081fc9bdf 0x4c10b81c304be)))) (q (q (q (w 0xa6c6e94df3835a 0x137c6f9807b0ec6 0x15940278d9f16c6 0x311c6e58def16ee) (w 0x372e212844f0196 0x358c00e84d31399 0x8541088dd38eba 0xc8c5f5806d056e)) (q (w 0x113c06580d30612 0x71c6a64def884a 0x137c3af8519035a 0x2ddc2b38d9f16c6) (w 0x109422780cb1bde 0x4bc13388371b96 0x1d8c26f8d809bdf 0x2d8c6eb8dc91b46))) (q (q (w 0x37bc2a68b771b3e 0x311c09788371b96 0x99c212844f0196 0xc8c2ab89e49b03) (w 0x95c6cb8ab093cb 0x352c0c981fd191a 0x192430c85631122 0xb04141828102d2)) (q (w 0x2fc40098217056e 0x5a2646c04f106e 0x261c6468de70c92 0x375c1dc84df1b92) (w 0x2ddc1928d9f16c6 0x4bc41b830913ca 0x32c0698425188e 0x27961338d811746))))) (q (q (q (q (w 0x34d43908da9179d 0x27942a585530c32 0x36041848ba30196 0x359a4f2c267084a) (w 0x23643db8861104e 0x209e41487f3115a 0x332c5f58ac71ae1 0x99c4f283bf0892)) (q (w 0x87415f4267825e 0x2b1e30b8ade93cb 0x365256fc7410ad9 0x12346a684f90bee) (w 0x37c430b82b91592 0x65c15a8496991b 0x14ee30b853b07da 0x125c1f782b51a59))) (q (q (w 0x23a229dc53b0c2e 0x1e46b54d2d8b82 0x34ca6b3c07b00fa 0x359c6958deb09be) (w 0x4bc6dd84330c2e 0xdac4f88d510866 0xc9c2aa81b90a9a 0x1094194806b04ce)) (q (w 0x37ac26f853a9a57 0x37c421986171ace 0xfc68d8b9a8a77 0x34ac31e853b17e2) (w 0x99c2a685550372 0x35441938433025e 0xca4035836b13e2 0x7cc12a453b884a)))) (q (q (q (w 0x315c56382170386 0x37a42ef8df11b2a 0x185c09785611bce 0xdac4f88d510866) (w 0x1d7a5cdc53b084a 0xb8c6464d1b8866 0x34ae6ce8866991b 0x27c46a88c8d1a35)) (q (w 0x156c0dc806906d6 0xca40358267064e 0x2e6e0978b9b084a 0x1db40f981ed04a9) (w 0x37c46ca8ac70026 0x10cc133875f0bbe 0x10941b589f11aa2 0x37a429d8561025e))) (q (q (w 0x10944f884330c2e 0x2e6c5c5812f0a76 0x154419341f3825e 0x123469b8d4c8a77) (w 0x4e430b82b91592 0x4bc6f382e30572 0xdac4f88d510866 0x15740dc855700d2)) (q (w 0xca40358267064e 0x2f2c21281f30a76 0x8440cb41f383e6 0x35340e8801286d7) (w 0x356c26f8b9b8a32 0x2d8c24981b909a6 0x27c4035855518c6 0x99c1848329064e))))))) (q (q (q (q (q (q (w 0x374a646c1f3025e 0xfb42a44d1b8612 0x17044c74d3387d2 0x34d468d498f9472) (w 0x4bc6468af70276 0x34d43af4c8d83e6 0x32342a68b7718c6 0x1862646c1f3025e)) (q (w 0x3236646851503e6 0x4bc67582d70c79 0x153c52c4d1b83e6 0x4e415f4a598a9a) (w 0xecc099806c9a6f 0x1d7a6adc493092a 0x358c5548d6b98c6 0x23aa6c0c1f3025e))) (q (q (w 0x354a6cec8e3143e 0x356c10882b705ae 0x368e6cb86409b3f 0xadc10b84df0025) (w 0x13746af888e9b53 0x7dc0cb4dbb89be 0x15826e5c1c50522 0x2aa424c8b631b76)) (q (w 0x7cc6468d811b3e 0x171c4994d9f825e 0x21ec47188eb11ba 0xdec10882b705ae) (w 0x7cc13384931ab6 0x36ee646812f1b02 0x374e18482c11b39 0x6cc0ca84df1a99)))) (q (q (q (w 0x36046e982b71592 0x36ec5548b63191a 0x6ce133812f03e6 0x1264646c13305c5) (w 0x4bc0f98dbb1552 0x6cc6c5806b04ce 0x2d8c6c08da91b3e 0x7cc0978dbb1552)) (q (w 0x6ce6cf812f1716 0x147452e8afb0025 0xadc39b82410ebe 0x125409c8493072a) (w 0x4bc0f98ceb042a 0xad42c04d4d8366 0x123c15c4d818932 0x35340978d6b1b17))) (q (q (w 0x1d8e14c87629ad7 0x318c6cfc03f007a 0x4bc55f8d6a9b77 0x4dc6b64d6b8366) (w 0xafc10d85770ebe 0x36044f88d81091e 0x15de2478578826f 0x279209bc1371b76)) (q (w 0x4da247cbf1091e 0x6cc6a6848f03e6 0x2cb209bcd6b025e 0xfc0f98b630532) (w 0x318c03e807b007a 0x4dc097855716ee 0x15e60978abf0367 0x362c631891d1bcd))))) (q (q (q (q (w 0x15e40978abf03e6 0x35366b78b768af3 0x18f42bc8ad319d5 0x18622bcc1f3025e) (w 0x2b4e09781f30aee 0x36046b5c5151bcd 0x123c0f98ad318c6 0x123c0d98579025e)) (q (w 0x6ce09b8bcb025e 0x1ec6a68d6b0af9 0x123e1d98d75072a 0x123c28e8b9b1af9) (w 0xecc6ba8395025e 0x346c09c82b50482 0x1cdc249849519d6 0x7cc09785790366))) (q (q (w 0x152c36941b3826e 0xadc0ca8618891f 0x1d3c1154579891e 0x1ca43ad84370ee2) (w 0x2b942a8853b1242 0x742e085891bce 0x1d7436587150ec2 0x2aa4631830908f2)) (q (w 0x2d8c2bc8da90457 0x10846ad45799552 0x4bc31e85791ac6 0x15e60d9813703e6) (w 0x35d2115c48f0455 0x2aa424c813315c6 0x99c0f981370af2 0x283a247c1b3025e)))) (q (q (q (w 0x1dec487897f1aaa 0x295c6cb86410efa 0x34d42698309091e 0x15e40d982c10456) (w 0x8ae09781f3026e 0x8aa247c587131d 0x3552115c1371796 0x64c6ea889117c2)) (q (w 0x352c227861915ea 0x34d416b8d7513e2 0x124c6b18d5b0766 0x15e4160822b0e6e) (w 0x4bc13383090366 0x222a09bc13703e6 0x10444ff41b38b8e 0x8ae0e4825483e7))) (q (q (w 0x4de09b82fb0e45 0x99e4458a391119 0x92c123457992c2 0x18f41908cd68497) (w 0x21bc0d288588ebb 0x17fe2ff84fa941f 0x6ce44481b30c81 0x1c644244ad38efa)) (q (w 0x218446388771176 0x2ca44304ae5915a 0x36cc4484af59596 0x2bd456588769653) (w 0x2bd66a5877d121e 0x2d8e26f84e10029 0x37225f0c3ed0bc5 0x364c09b4cd7854a)))))) (q (q (q (q (q (w 0x120c6dc8b6299d7 0x346e67582fb026e 0x8da6a6c4b1026d 0xefc25b806d090a) (w 0x25fc6cc4d63826e 0x134c47586410ef6 0x97430485bd1ac6 0x33ac5b18d1b093a)) (q (w 0x12dc03684ed09de 0xc246bb8137077e 0x12d468d8137093a 0x93c12544ed826e) (w 0x155c258832a8497 0x33ae2768137077e 0x295c6d18d730ef5 0x2d8c1958db90aa2))) (q (q (w 0xc246c984b105f6 0x120c26983bf093a 0x12d467584ed026e 0xcdc54344ed826e) (w 0x345c4374a878cc6 0xcaa675c8591176 0x15441954d1b8aae 0x10401e84749ac7)) (q (w 0x180412e8d8c9ad7 0x35be2018d949adb 0x351c29a83371159 0x35bc56b80148a6b) (w 0x10c424d81391ada 0x351e4fc887695af 0x8da6b6cbeb1bc1 0x18b44754d758912)))) (q (q (q (w 0x92e12581d89aef 0x35f604081670775 0x36746c0c2c710f5 0xa741484d8b91d6) (w 0x17dc280817d111e 0xadc11a824b15ae 0x2da41848d8b17d6 0x126c09c801b1aa2)) (q (w 0x13b425b806d1b1e 0x31a44f883290862 0x4dc1df832b0ab6 0x92e4508d531a9a) (w 0x6ec12a82571b21 0x365c69c87350a62 0x177c6a58a571ae6 0x177c1f78015041a))) (q (q (w 0x12dc09c806d1b1e 0x13b424e83090936 0x354463489f116d2 0x157468d83290862) (w 0x4dc1df832b0496 0x36846cc43ef9a9a 0x140430d82971122 0x1fc0b28d9b03b2)) (q (w 0x12dc63e813d0102 0x13b424e83090936 0x646a88c6913e2 0x346c19484310036) (w 0xefc195824b0aba 0x12d41f78d4d026e 0x34c43b7424b826e 0x363c4718d4b0c52))))) (q (q (q (q (w 0x153447584b700da 0xc244f88c690656 0x4dc1df824b093a 0x153450842979a9a) (w 0x127425883090656 0x31f400c813d12f6 0x10c417b849b02aa 0x1402194c3bf16d2)) (q (w 0x29642588d510c96 0x55409e81650652 0x6421882f70936 0x13b409b8297025e) (w 0x4be09b84b50496 0x10c400a81390935 0xefc2588d62827b 0x4be125812f026e))) (q (q (w 0x4de46e8a2311c5 0x29ba14bc24105c5 0x12c422542f78b8e 0xcae2598d848653) (w 0x2d5a1f7c5d5182d 0xcac27e44ed8022 0x17de11b832a8a63 0x1b2325c13b0e6e)) (q (w 0x12542498133071a 0x4a52cc43112f7 0x2b5e15f82550272 0x2d5e45983371199) (w 0x22224f7cccb13dd 0x305e320888d0b86 0x15d624b85750579 0x31f621284b1188d)))) (q (q (q (w 0xd8c1b283a707f1 0x34c60c88c2a874f 0xe9e0b986ff074d 0x30ac69881cf1b11) (w 0x1d4447a8a229857 0x23b2698c3db07ae 0x144429748ed884a 0x34e6073803c8a23)) (q (w 0x29f26a6c7450efd 0x238253ec08109c2 0x1026b1c8db1416 0x124a6b9c0f50682) (w 0x323e4fe849d191e 0x5f41b981170899 0x17ec0b2814f025e 0x102c2588b510bfe))) (q (q (w 0x323a08bc42512ee 0x1e4a226c74112fe 0xf5c1734b51834a 0x361619584f8991f) (w 0x36260b2814f02f9 0x2526c5cb8b1135 0x21526c6c72912fe 0x2c441c14d8f9716)) (q (w 0xeb4116814b07a2 0x1e4c5148a13126a 0x25fc3be890f1922 0x52e320877b0e82) (w 0x1252116c3d30705 0x168429149358266 0xc4c33e4a298632 0x249611a89249623)))))))))) (q (q (q (q (q (w 0x1cb6184872d0495 0x23a194c4250651 0xe441e2408f859e 0xe401b85329b23) (w 0x366625983c49b27 0x1b26cdc5a70722 0xec42914d9d842a 0x3d46d88d6a8763)) (q (w 0x1d5423883450682 0x146c3c74d6b8856 0x16a42fd8d848f1f 0x1a2407b8d231ad6) (w 0x28a43384d238816 0x169c0978d9a9ad7 0xadc0998d9c9b43 0x36e65f58da98572))) (q (q (w 0x34a26ddcad50c79 0x2d62694cda919d2 0x101c6d04b598022 0xc8c25c83c49b43) (w 0x101e2d38391080e 0x113a6d4c12f0651 0x374e665842501a6 0x192676cccb19d9)) (q (w 0x22826f5cb5b11ee 0x348a6d0cda11b72 0x36842b24d2389ba 0x173419d852e9b43) (w 0x37d63b78b109bdf 0xc4413580bf1b81 0x1b0c545868304fa 0x37ac0d285071bea)))) (q (q (q (w 0x28a447b8d769b83 0x10446e08d778952 0x223c69188cb09b2 0x20c43fd87bf1b02) (w 0x22fc43d88eb0a0e 0x9ac4864dc190ca 0x2714341827d0622 0x37d2486c6c31516)) (q (w 0x141c486877d139e 0x1efc46584111aee 0x23ac28388310ff6 0x223c691890d917e) (w 0x23742b28d811bd6 0x219443d81a511d6 0x297628e8a5c9a47 0xafc274821b0021))) (q (q (w 0x260e09d864b1306 0x23742b28dc11a45 0x146c6884d239b42 0x27ba688ca5d0ebe) (w 0x17542768139046e 0x35de3258d110ba6 0x4da691cda91a45 0x1d5439a8da1865a)) (q (w 0x238c2e3842b089a 0x243c6b54dc191ba 0x15b449887430596 0x2e1439a4d6b8b1a) (w 0x35ac10485130312 0x136420888fb0d6e 0x141c41887fb0f7e 0x238c2e388eb1bd6))))) (q (q (q (q (w 0x37044654d6b91ba 0x35ae47584d31ad6 0x21926e0cc5f1491 0x4da6b5c8bf1ad6) (w 0x1efc0a5864113ce 0x237447185c71062 0x4dc19681168297 0x23742e3844d0e6a)) (q (w 0x11e40a584d311c6 0x45e0a58d6b084a 0x159423c88eb1a46 0x15d2691c8a11716) (w 0x4cc195853102b2 0xae26b5c4d30a63 0x36044864df797d6 0x21ec0d288eb1bd6))) (q (q (w 0x4cc29884dd1bee 0x14c646e88651ad6 0x14c46e98dc110f5 0x23742d489150b4e) (w 0x348c2fd858510ca 0x159423c811711d6 0x228208bc8a111d6 0x16c43fe85fb16e6)) (q (w 0x91a08bc1171a46 0xb4413082150362 0x14c62048d9a848f 0x4f22b2c12f1b72) (w 0x146c1cb8c4f07de 0x15d40ac84fe87df 0x36c22d8c1330656 0x147462780130baa)))) (q (w 0x1fbc65388aa921b 0x2c042e385cb104a 0x1094269858d089a 0x36d2627c97f0e52) (w 0x16a41234ca785a2 0x17f42d88914848f 0x134c12385650bf6 0x565822e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(1,2941257),(4,14942159955973048942596),(5,1153060607526346949),(6,29621818900889850677207081),(7,1153058409979240617),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(15,3136315827835799674905),(20,1720437187243892823),(21,981870491076845714),(22,117658147291287),(23,8892402627248079167657),(24,106663500726279),(29,106663500726409),(30,106663500767378),(31,106663836401810),(32,109414427410578),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(45,15089778950057228369924),(46,130306960498860),(47,1153060609002922204),(48,33249260510085932840034377),(49,1540287703517159497),(50,25502392365),(54,13691617436),(56,222656339247110),(57,126457461932231),(58,12544348966810664149065),(59,117269973957713831009583108),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,16107577515),(71,1711436583582212125),(72,94569275646117),(73,1711436585126027349),(74,14021128878653820608619),(83,106663500800151),(84,15167840403),(85,128658296758419),(89,1387141674135920659),(92,11363757328497979400217),(96,10182836931263069331474),(97,762654483180670908251236433944),(106,810733705035423890),(107,954848893111279762),(108,64079857652126527008161928),(109,954862087519273109),(112,2877800174535338754054),(113,1035941177416278213),(114,873787398823288983),(121,968380583385489559),(124,819742003801809042),(125,963857191877664914),(126,963870386017198226),(127,963870386419851410),(130,1261037034668236822),(139,9150670556178675359912),(144,886437612311621326649788104756),(151,129758010237125),(155,1612425021745840198),(158,67103463590368790980288686),(163,7017946483096951631759786144563206),(165,9150639029324968869978),(166,130869614444426742494085140),(171,66499000698574775524999317),(176,121508182917277),(180,1153042464845824152),(185,224855362502662),(190,88521290514584),(192,195720317820963),(199,9187424405246566531220),(208,534975057619179537808024170889405196713988),(212,1541591888941272553707278082113540),(217,1720503715952509022),(218,94569275629730),(219,98967590576290),(220,98967590600869),(223,161630893957154),(224,161635054706722),(235,819750800968704162),(236,1035923583082487970),(237,1035927981128999074),(240,169328347815956),(241,831994842449396930543895257113),(243,1333094629511577608),(247,614090803816416128958354473145),(249,12618036868861838139465),(253,101716705083529),(263,8781713157803979694253),(265,990912328840593594),(268,1058459173606678686),(271,8781708641010212880551),(274,163830521225250),(277,8781474434586324058281),(278,12175278980096028401733),(283,12550774938),(291,8892389092256921264297),(293,1062977620600905925),(305,97318457409704),(306,131953275027628),(307,1720507014755827806),(310,1787957642791239698),(316,4612100382582012002324),(326,6936804533563641110676),(331,1135011022027137180),(353,970644126849359521332597170201),(365,1153060609002479789),(366,1153060608600146101),(370,8389533799),(371,3505286745255512768518),(372,25636249679),(377,126034132625999394608021571),(379,32342566145374960958980166),(393,208915598581789),(397,11953868503918762827842),(402,112163609419970),(403,116561655931074),(404,14698586308),(405,14832853164),(407,1540278906216013846),(409,4058707082415333564489),(414,12027664488512367419458),(415,12027736546106405347394),(421,549710365064771960312360616094),(425,963883583378350274),(426,1035941177416278210),(427,1035945575462789314),(428,1035945575865450695),(429,1035945575865442498),(437,8338770589565932830883),(439,127005942538415),(449,12175256455500821782597),(457,7637866384454172639403),(465,12765570287405265166362),(467,812122518572179546706186141702),(468,1531271707766693965),(472,1603335349655412804),(477,9445813951709476094112),(484,7768472397363775633364575540346884),(487,1441220603456757785),(493,1657386792527847503),(495,9445872513350320693400),(503,72846488553452171605598395),(507,1513254010252525640),(508,1513271052884099148),(515,8892389109851255054537),(518,1080978823360118984),(527,14647124667723489001476),(528,103366643785891),(538,981902380739748003),(541,107605761522903003248869412),(542,93090719587568061463805988),(550,126038708035597594008600683),(556,229253677752355),(579,136904768413849),(583,62129588387888),(598,230284051237417362433687814148),(621,12544168821175697711129),(630,136353267695774),(648,1612349146650951747),(649,1612349146650714147),(664,1085496717511073988),(666,108207494832516212732911654),(669,9187528014428355731650),(671,563012082405703748),(690,5030634339837538939477555731144799),(695,7343049350197241128486661276581930),(698,586854611204517890820402536602),(699,8670992154369147363515),(700,1860118603204313182),(711,195720251088973),(712,195720250826797),(727,1153060609002741941),(728,5192883713146032141911669723201693),(729,138554573168874),(730,1071985919098577066),(732,138554371817629),(735,1711436585126027341),(740,1612347497383649359),(751,131957436268774),(752,112161730027669),(763,121510733242522),(767,1085495618200895648),(778,235302065684530),(791,4612172457768705761321),(805,122060489056403),(806,14351864145614343290884),(807,3984938119419493122068),(808,14499438098204019703812),(809,1769969080590188548),(810,14647012050793696116740),(811,1603418372716699653),(812,14794631044877875544068),(813,13208364209366475923529),(814,11363577184513824161817),(815,75263528310740760795472018),(816,9187518998432739565704),(817,13208364211565834723401),(818,3547457),(819,1540314091997552722),(821,3252489),(822,3318025),(823,14315015698961427202052),(824,14499483139698522718212),(825,14610163604140780027908),(826,129660688624812113319378964),(827,14942204997467551956996),(828,486442641329258546),(829,213860246224902),(830,23576857585758250599497732),(831,217708536922118),(832,1153060607526346938),(833,231453774987314),(834,8707854108522142318788),(836,14698602646),(837,3615985224646304251954),(839,3449113),(840,495455339551440964),(841,3514649),(842,2793753),(843,3023205),(844,3219739),(845,3514711),(846,3514715),(847,8818561601159636050084),(848,208915598319661),(850,3252519),(854,3449129),(855,10920981438528873594905),(857,3547433),(858,3186987),(859,3219755),(862,3383643),(864,140754199945369),(865,3449141),(866,1062978720179380399),(868,3547445),(869,106663500726277),(870,176480005750844),(873,1053968770736341154),(874,3416411),(875,229254751731762),(877,3219781),(878,3187015),(880,3252551),(884,3449161),(885,3481929),(886,3383639),(888,3187019),(889,3219787),(897,28413151353713250492006420),(898,3449173),(900,27808430103906765209223188),(901,113261375971486),(902,878300893853974677),(904,1896067126008627222),(906,106663500726289),(907,15168397525),(908,3210116314929519992857),(909,113262181335198),(910,927840490963058740),(912,873790697559441448),(913,15168397507),(914,1035941175671111782),(916,3416421),(917,1657386792527724585),(918,13135131245652913725538),(921,4612100382582012002340),(923,999920078253678739),(924,463924643997802569),(927,3383659),(928,3416427),(930,3481963),(931,927837191354384408),(932,68623667174746010331049579958082076678),(934,3137905),(937,3615976216347537866788),(938,122060489285830),(939,227055728476210),(940,169328347734036),(941,900826588974825544),(942,626468994619286449688080244892),(943,136352462291090),(944,1135013769598091388),(945,873789598047846546),(946,954869784503271508),(947,963883581633183830),(949,562081301390085624213176901670),(950,12080996517),(955,1139543212782231701),(956,484580037162635844347011856612615077806084),(960,23019241566),(962,3449175),(963,1071985919098699949),(964,9187325324954648723604),(965,463918595878543430),(966,188186834760201105790816354310),(967,8670956118423893475523),(968,129208120205527),(969,195721459228708),(970,1040455772025438319),(972,851282594758877330),(974,210014103625815),(976,130307363242181),(978,3136315827835799674900),(980,16980582632),(981,563012083009699932),(982,1139541013624758459),(984,136904701452472),(986,139104127639708),(988,8670956120073295003800),(990,8781708649255677542556),(992,130305752391836),(994,828761848514101396),(995,959367887847751827),(996,1121498024120844312),(998,76171182144862937689981130),(1000,8781690634857503539346),(1002,4612172440176049930260),(1004,118209849516179),(1006,15168348307),(1008,7859258839086237155474),(1010,1080993118420090992),(1012,1071984270166769859),(1014,7859249834636969795720),(1016,1004420374849577106),(1018,15772328131),(1020,15772303523),(1022,139103053766828),(1024,131957099831405),(1026,1004420378809008279),(1028,102815545712794),(1030,139104396091548),(1032,19948751938826356519911428),(1034,7822248249101296885912),(1036,227054990278735),(1038,101167352062115),(1040,11363577188362316185625),(1041,68726724927529),(1043,38884584360816418470547967686751215684),(1045,128105386942614),(1047,8781713157805590405283),(1049,886427939687426135477235540066),(1051,1139540462862295221),(1142,986405429537317017),(1143,828761848581218452),(1144,968389381894627481),(1145,8560329705973257412771),(1146,3449191),(1147,3121509),(1148,187475122028636),(1149,215509513666566),(1150,23576488605835282576621572),(1151,1040453574143393993),(1152,208915598770229),(1153,208915598811189),(1154,1153060609002741948),(1155,34156213174254881468973126),(1156,195724143591522),(1157,1541626551262151142884897198227460),(1158,8892393622247377756318),(1159,3449189),(1160,1612350796187099174),(1161,524942193923181557990164701330),(1162,132507057873052),(1163,16980353196),(1164,3615971712746970824724),(1165,1878051627853299732),(1166,15772475602),(1167,3800452668132514504777),(1168,3481957),(1169,3984938122718229372978),(1170,11476992165),(1171,1531305793096949842),(1172,3481959),(1173,140754468577483),(1174,139103053717676),(1175,1035952722691031239),(1176,563010433741979690),(1177,563010433742094389),(1178,8191345281055680061597),(1179,1630365194897940522),(1180,1071985917487964323),(1181,122060220833942),(1182,120960709206164),(1183,195720318345252),(1184,1603335349118509092),(1185,3383655),(1186,1071985919501590726),(1187,16712081640),(1188,16712081639),(1189,1121496924677259414),(1190,1040449725718405270),(1191,8523413693780588830886),(1192,481941791286378546),(1193,3137879),(1194,3514697),(1195,229254751617060),(1196,2695465),(1197,195719982514212),(1198,13208364209366475857993),(1199,3023129),(1200,3383679),(1201,2924853),(1202,3800335553099242700820),(1203,136904768397481),(1204,3416405),(1205,122060220833990),(1206,1391662868097286164),(1207,2924885),(1208,1607831801718931476),(1209,16980582584),(1210,3514709),(1211,122060489269402),(1212,1044962122310475815),(1213,67103500542408131601719468),(1214,1153058407294885893),(1215,3416445),(1216,990909030104408259),(1217,1058466323385245843),(1218,3481897),(1219,136901480063126),(1220,12544177830023884349465),(1221,9445818464107209810096),(1222,186922815889413),(1223,508966138702184496),(1224,136901479964822),(1225,139100771754138),(1226,187473309761572),(1227,210014304976975),(1228,4612194975768654815305),(1229,136902688022697),(1230,990909030104408265),(1231,1040453574143320214),(1232,140754200436937),(1233,7933045816481526595733),(1234,1607825203843858440),(1235,1153058409375244441),(1236,3416373),(1237,13208377720165358035017),(1238,140754199961781),(1239,1612398075388420194),(1240,140754200436967),(1241,128651249950725),(1242,8781695141208057897161),(1243,8781695141208057634985),(1244,196820165517350),(1245,196819494158374),(1246,196819964190790),(1247,196820165517382),(1248,3121493),(1249,3121461),(1250,231452701007907),(1251,1040432681274597526),(1252,29621818896386251586568212),(1253,70730351788226115544768659),(1254,62129588387908),(1255,210013633888335),(1256,120409073991827),(1257,136904768413877),(1258,208915598811228),(1259,118211393167510),(1260,828762948092846230),(1261,9445818463007429755055),(1262,13135613054937746448420),(1263,71939646596776409353797790),(1264,162731278016529),(1265,77380144830941916288123055),(1266,129205166956698),(1267,3137895),(1268,1085495069048692899),(1269,959366237774971033),(1270,8892402629447102578844),(1271,999919528095088794),(1272,14228742341),(1273,3984960641266122113097),(1274,196271215050844),(1275,69521610449567970552824008),(1276,208915598639157),(1277,1715922041267961876),(1278,208915598762076),(1279,12618036868861838114889),(1280,1603340847549161545),(1281,12544200349122673680409),(1282,127005875314838),(1283,195728975896679),(1284,58830785069094),(1285,196819762864166),(1286,7822248250201748045976),(1287,954862088324022309),(1288,74962256307222364193259588),(1289,208915598762044),(1290,1724210337328127398455371941068804),(1291,1477228511432826888),(1292,1603350193397932105),(1293,1121499673590669476),(1294,1459212463790161989),(1295,1035896640953155644),(1296,9187564047075276095664),(1297,196819762864198),(1298,3984938119419493163028),(1299,188022595969094),(1300,1603350193397997645),(1301,140754468692156),(1302,1044962120432017571),(1303,8781690634857772146851),(1304,208919893876828),(1305,1153058409375244457),(1306,1121496923871953046),(1307,8080624266071344644251),(1308,210014305083486),(1309,14094213283),(1310,1531274456680013892),(1311,8892393620597372223599),(1312,1531274456545771593),(1313,1657386792662171689),(1314,4612194975768520573001),(1315,810737553594581141),(1316,1603340847884443689),(1317,1333127614860410888),(1318,128658297208979),(1319,128656686538949),(1320,1387141674136051732),(1321,128658297348243),(1322,25569378398),(1323,15705358435),(1324,8191345281054673428652),(1325,7822248249101095469207),(1326,130857655820451),(1327,968374537346662553),(1328,210564866080828),(1329,7859141737248246145160),(1330,1878051627987542084),(1331,1724940787072729168),(1332,1715904446934171684),(1333,1040453574143418569),(1334,195726291542114),(1335,33249260510085932840009798),(1336,33249260510085932840009801),(1337,155032951627794),(1338,508954592152248393),(1339,4169428083102863474761),(1340,1603343596931948585),(1341,1612349146651091017),(1342,8634067138824306417818),(1343,3481969),(1344,508963389050601522),(1345,32644613074284487991795737),(1346,8781695141208057520291),(1347,33249408106556520653201430),(1348,1531274456545697812),(1349,1896052830545289252),(1350,1058467972988494019),(1351,1657393389933281360),(1352,15168364757),(1353,3615976216347537907748),(1354,1531274456948449353),(1355,72846562340430663319314588),(1356,3615976219646274117668),(1357,1153058409979224233),(1358,589329282504779927391449628818),(1359,112712626946228),(1360,69823399079013472785457310),(1361,9445872498505571590354),(1362,1153060608599883932),(1363,113261980008606),(1364,128657827389637),(1365,131957302050973),(1366,127005875265686),(1367,127005942538409),(1368,4612194985665668546608),(1369,196819964190758),(1370,981901272838471763),(1371,563012083210747952),(1372,905331286368460871),(1373,1630397080936497259),(1374,15168397527),(1375,129205234262179),(1376,210013902397534),(1377,1153058407294771353),(1378,1004420926081917090),(1379,63778437885496107359035550),(1380,103366643736739),(1381,195720318378052),(1382,116560313409685),(1383,1067481766225600674),(1384,8781713157805590569165),(1385,1891640501792587870),(1386,139101912670389),(1387,589325654989365740066384953507),(1388,981901273375367252),(1389,8560329699926614810820),(1390,8560226109437932544153),(1391,15385080012813586153514),(1392,1896074820777844772),(1393,1135019818724262044),(1394,579420623739227657459282935914),(1395,102265185853589),(1396,62129588174889),(1397,9445872493556225515707),(1398,109411956125732189210689610),(1399,279798025736104218375938424836),(1400,7822369847941442863256),(1401,8892402627248079315142),(1402,115763945468106458602471492),(1403,8634067138824910708890),(1404,8781690634857772048547),(1405,1076484567500882083),(1406,10920801280799883427865),(1407,128655075287149),(1408,23891640325),(1409,1044957722989633672),(1410,69288260860515281247720901778910347270),(1411,1531273906789957709),(1412,140754199961753),(1413,140754200355017),(1414,12349530135),(1415,70126220951341722899071142),(1416,7707625160090007807352810932060164),(1417,1657386792661942313),(1418,10921796606004816060424),(1419,118209849516185),(1420,9445818464107209556049),(1421,8376890210369199483113970046386180),(1422,999917328870596761),(1423,13577312604388932247593),(1424,8485961683954439651356),(1425,14351949740946371952644),(1426,1607814207385141268),(1427,940872212773613520461909590020),(1428,138554572718183),(1429,12101424440460393652249),(1430,113261912899742),(1431,1387155418031472669),(1432,1896069325031907378),(1433,1540282755446382614),(1434,1603340846676647972),(1435,16644915299),(1436,162730472669201),(1437,1391659019605188628),(1438,8781695141208057569449),(1439,14499523693536048365572),(1440,1603338097897578532),(1441,8892402627248079429833),(1442,1085494518957334697),(1443,1261054626854281224),(1444,1080992565509873716),(1445,210473383277845987951516893188),(1446,32522202690702315815118458071993455016525422444548),(1447,999919528229396633),(1448,1603350194001715241),(1449,136355147202671),(1450,196271215050812),(1451,9298122893429356421191),(1452,927837192025522216),(1453,1603350193733214249),(1454,98966449619093),(1455,101167352111267),(1456,8781690634857772146863),(1457,122610244935854),(1458,12101392913613734617113),(1459,15168397459),(1460,128106796474565),(1461,1540282755446382662),(1462,1540282755446284355),(1463,120960709206212),(1464,1531274456948449348),(1465,1153060609002799291),(1466,66498779337643690846019736),(1467,13624737989),(1468,990909030104391880),(1469,1711436585461260333),(1470,136905372786872),(1471,136904701288617),(1472,13134590733973505613865),(1473,1607847196761096233),(1474,1878059875398467634),(1475,140754468643004),(1476,139102651064468),(1477,16980517051),(1478,1603343596932210761),(1479,202317723713553),(1480,1531305792627163204),(1481,8633832893362184159272),(1482,981873240057274514),(1483,1747441190875791432),(1484,1720503715951943774),(1485,8523323606392395554974),(1486,117661368910023),(1487,1896077572711030825),(1488,1724940786870951977),(1489,14698586260),(1490,112163609436357),(1491,8597151129380618559636),(1492,1067457028019355804),(1493,187473309876274),(1494,3615944689499939160084),(1495,14056842373115293614154),(1496,1657393389933035568),(1497,202318529044497),(1498,1715918192775864340),(1499,810733705035440277),(1500,12765570287955625025562),(1501,210014103625807),(1502,180333329285137),(1503,1035950523265114309),(1504,69521462844087434034585750),(1505,8892389116999288766630),(1506,210013633863759),(1507,136901614280841),(1508,8539203950212026318532644777803780),(1509,139104932954332),(1510,136901480063142),(1511,127008827916394),(1512,100065961246871),(1513,27808430166957159992410132),(1514,127247928773387091155140661),(1515,118211795779677),(1516,1896084169847906345),(1517,163830185680935),(1518,544759813648946585956085104786),(1519,1067456478330593434),(1520,1080995317913739438),(1521,1153054010523590816),(1522,70126184003807081819349128),(1523,8117553796212875288733),(1524,1067465274222354596),(1525,112162871140533),(1526,918837140670292132),(1527,31133049908319793159733252),(1528,1062978718233223331),(1529,1616836251590639624),(1530,1544791303614152742),(1531,31133455808773400576704534),(1532,959370087072440473),(1533,1121513417821560985),(1534,954870333856481429),(1535,594281949503896141943630708818),(1536,1724175665335251888982071854546948),(1537,14124447072712326717601454937149063172),(1538,75264229494198190269325506),(1539,616566079173800140566827647142),(1540,230905831325756),(1541,245135098992517561557031370756),(1542,4612194984565821374512),(1543,1630365194897940554),(1544,1333127614860410916),(1545,140754199847065),(1546,1751954682080706564),(1547,1720507014487392350),(1548,1711436585125978189),(1549,990912328840544404),(1550,139100771754154),(1551,1751961285123244038),(1552,139104932823228),(1553,75264524651094624347521176),(1554,230905831194677),(1555,136904701313193),(1556,4340963073255496175081492915060872),(1557,4868362683607822023804387694280871),(1558,13208364209366475989071),(1559,129205167055002),(1560,8781695141206178521257),(1561,1531292598890307604),(1562,1711436583985127484),(1563,1139513522209980564),(1564,115708633899865784369771796588578694283268),(1565,60453006158586371015090258),(1566,101561870416186148748034056),(1567,1044948926493917320),(1568,8486326528306989777046),(1569,4612194985665668489257),(1570,963866537726501010),(1571,990909030104211609),(1572,120410953146521),(1573,1540278907021344790),(1574,1531292598890307652),(1575,1032511514079268271408380993631),(1576,188022595969046),(1577,195717969240100),(1578,115462412763333),(1579,76171182108818195604684958),(1580,210013633830991),(1581,227056735207503),(1582,68311909709058663345578142),(1583,196271215050805),(1584,124808261599429),(1585,990912328102273171),(1586,999917328870596767),(1587,131405465313438),(1588,124808798503109),(1589,8855509136350269907053),(1590,8560244123836442230920),(1591,1135020367473262716),(1592,616563659698662768192737566874),(1593,1135011022027194517),(1594,101167352111273),(1595,140751247286432),(1596,195720318345284),(1597,113261375897751),(1598,120410818912409),(1599,131953878605933),(1600,102266662354981),(1601,3984960641266256355401),(1602,4058770141606545268804),(1603,4058770141606545367113),(1604,1612347497383649353),(1605,1071985919098437707),(1606,76170407160909068781322395),(1607,3505286745255043006470),(1608,563010433742258268),(1609,8781695141208057634991),(1610,4058770141606411051078),(1611,13208868674104908931175),(1612,1896066026765459524),(1613,97318457401512),(1614,1080962875004870708),(1615,77380107892411725147373768),(1616,1657439569421647980),(1617,1085489570752569504),(1618,999917328870793417),(1619,842274297536159913),(1620,88521290481813),(1621,9187550532427431878822),(1622,119860459299015),(1623,9187302806956243468435),(1624,14832804012),(1625,819742003801809045),(1626,67103315908305618373640341),(1627,121508518387863),(1628,9335124487216131555484),(1629,1040456319767822376),(1630,1067454278904684692),(1631,16712081609),(1632,1067456477927940244),(1633,9445872488607349317780),(1634,118209782292633),(1635,7859141737248313286809),(1636,968391031027835033),(1637,121510733455532),(1638,8781695141206715383966),(1639,1085494517682479270),(1640,33249260510084283572568137),(1641,120960574455877),(1642,2170443156254699366842490708606980),(1643,5050864751123136243077158024700050),(1644,139101912670395),(1645,959370086870974621),(1646,2535531484809706314330612072235012),(1647,1153060609002799285),(1648,846777897163497635),(1649,1153060608667197621),(1650,136904768413865),(1651,136902688039081),(1652,139103993028781),(1653,70729982677683359057821780),(1654,8670969634171584471212),(1655,104576695492558151838416922),(1656,1040432681274646678),(1657,3615985224646505578546),(1658,117112082628756),(1659,71939646596776409353871518),(1660,92370051023005),(1661,127008827957394),(1662,72543740459100164370964637),(1663,100617462079657),(1664,571995401465880107155968999574),(1665,8523364145386782736542),(1666,127005875413161),(1667,1076489519061254295),(1668,4169459615447818510372),(1669,8523418197381021769911),(1670,633897843891530345502507335840),(1671,1040449724778561682),(1672,74962182529264813952426130),(1673,1157547714076623044),(1674,100617059377302),(1675,508967238213476393),(1676,4612194985665601380393),(1677,9187564044324886380741),(1678,127008828211346),(1679,999916228553654358),(1680,12544767872495180750916),(1682,9298194960917522522197),(1683,102815747006615),(1684,1139539913039511739),(1685,1135006073419169829),(1686,1135039055815106667),(1687,1139540462862434491),(1688,4169450608248899756111),(1689,1040455773703495846),(1690,15503868067),(1691,120409073991839),(1692,873798943896707223),(1693,8855473093253559672903),(1694,1121499673456353444),(1695,1121499673456353443),(1696,107603032057855374236033092),(1697,117661972774995),(1698,1080981572541087827),(1699,14020579437296499900508),(1700,131953878605927),(1701,138554573144173),(1702,3137899),(1703,138552223965370),(1704,128107333427397),(1705,138555110064358),(1706,1711499815500619836),(1707,120410684645538),(1708,120410684907682),(1709,67103500542408131735937196),(1710,1135035764393869423),(1711,7896134305687583047835),(1712,8228234263402032414878),(1713,13208949749344904282150),(1714,64079857665652720126951576),(1715,72544183293560018309496978),(1716,6937178365188859002608141187301398),(1718,616558220159672806966648078482),(1719,8892402620649734488262),(1720,918837140468826260),(1721,7933005284633897877655),(1722,995415928333623469),(1723,614091105974102068521571360955),(1724,824258248618221716),(1725,846777347407642777),(1726,9445813951709073105047),(1727,824258248953856148),(1728,136351522463805),(1729,1135024768069632083),(1730,1153043565096075436),(1731,1080992565644206189),(1732,10805797016),(1733,139104396034150),(1734,1878102211830980715),(1735,139104395526184),(1736,71335294317890093301997764),(1737,196819494387719),(1738,8781636581767243186374),(1739,131957100691567),(1740,8707849605472270762180),(1742,1058458075168858268),(1743,13020446866),(1744,1612425021745840327),(1745,1720507014756221022),(1746,8117553796212875280533),(1747,7600932357863397114002),(1748,129758010237141),(1749,8670938104025115451543),(1750,8670938104025383977143),(1751,71939794188743397875146910),(1753,131953610170471),(1754,846777897163530409),(1755,8338707537522083545251),(1756,1058466322647048373),(1757,1139540462862434485),(1758,106663500767381),(1759,7600932357311963512978),(1761,846777347407683748),(1762,990909030104015001),(1763,9445723878067795476639),(1764,66499000716590270525923474),(1765,8597200652481160618147),(1766,66196474077748240894378134),(1767,1035950523265114306),(1768,128658297012335),(1770,100616455266453),(1771,120960977658058),(1772,927842140230459543),(1773,102266662002749),(1774,1711470125062791260),(1775,69521425950597087592202390),(1776,75263454537274165730443410),(1777,563012083210747945),(1778,75264229444655294423949468),(1779,9298240003517040574610),(1780,4868362683607822023795042583797906),(1781,68726389317673),(1782,8634062630824485150882),(1783,1612345298024849487),(1784,990912328102273183),(1785,4888570802300198698381100602007688),(1786,8518921544236074624310700983500804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472821,get4 s2472821 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472821 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7c4868139046d 0x24361f7849d0e6e 0x111c21f80bf1429 0x1c1450c8b4c942b) (w 0x24344fc876f121e 0x20c43fd87bf0446 0x22c418b88dd0a0e 0x88e43d81170ab6)) (q (w 0x1cdc09989e50ebd 0x4bc298832b00da 0x3612111c22307de 0xfbe2fd85fd0b52) (w 0x23ac26985650446 0x35da111c8a1117e 0x22842698ced0b52 0x321464742238446))) (q (q (w 0x20c43fd8317192a 0x238c2e388eb0b1a 0x370c447456591ba 0x243616885fb8362) (w 0x178402783891be5 0x306c09c875f1992 0x27bc4bd8d5b0926 0x232c325890d1996)) (q (w 0x134c62787350cc6 0x23742e388eb1162 0x28622f0c8a1084a 0xb3c3a1866f121e) (w 0x16345ed89310ada 0x164447b86a08cc7 0x19ec35d866291ef 0x4dc50583d700e2)))) (q (q (q (w 0x1fec3df8c4f0e6a 0x171c28388b11062 0x21ec47188f711ba 0x238c2b288bf0bc2) (w 0x11e445888eb0446 0x14c2111c1170ab6 0x110a298c5a7025e 0x1efc588456584ea)) (q (w 0x148c11788310ff6 0x1ca44bf89411452 0x22c42838739062e 0x260c465422f8ab6) (w 0x36e42d38d1103e6 0x1c3c3bd86410b7a 0x23ac2ad88b1045e 0xbca117c8bf1142))) (q (q (w 0x1b5c13586550662 0x19cc3788b23070e 0x1a84047819f0cde 0x1ca44bf89411452) (w 0x34422f0c3170a0e 0x232c4c184dd07de 0x228445f88b103e6 0x1c3c3bd86410b7a)) (q (w 0x1ce4117887b0bc2 0x22c447588bf0a0e 0x1efc3fd883111ba 0x88c08b855b08f2) (w 0x1094225422f8ad2 0x2ddc5f3891487df 0xcdc1b245e18496 0x198e0468087103e))))) (q (q (q (q (w 0x109425885e107dd 0x228411781170ab6 0x45c0a588ea822f 0x45e5c584790446) (w 0x52e044808b05d5 0x35a08bc1171141 0x10ec36b4223802e 0x83a117c7291352)) (q (w 0x1cb2107c9150baa 0x2bdc60d42eb8e52 0x18dc406877702a6 0x10ee25d890500be) (w 0x17862498a37092d 0x2332125ccbd0495 0x2302378c8c905ca 0x13e23bbc8bd05ca))) (q (q (w 0x354a406c4b3080a 0x14740cb481f822e 0x16c38f84ae91ef 0x23b41258cca895f) (w 0x92e2128c4701a2 0x364238fccbd1995 0x2b54319890d880a 0x4bc31e84b505ba)) (q (w 0xd6a4bdc4b50f6a 0x34a21adc389071a 0x36841b9498380d2 0x1c9c20283c11286) (w 0x6640d8852500da 0x22824f7c8dd0a0e 0x260c4504a3785aa 0x45c40f855f12f6)))) (q (q (q (w 0x1ff456a85fa92f7 0x7e44f745fb897e 0x238c2c3855f0ac2 0x207c31e8aab11ce) (w 0x45c2b08dc3022e 0x223c40f85fb146e 0x7e608b856112f6 0x20ca2fdc7b50c79)) (q (w 0xfc428385c30e5a 0x33c5d1472d8bd6 0x90411e81fc9067 0x207c25a863c92f7) (w 0x13b410d82bc9307 0x4cc2ba84df09c2 0x23d453f872c89db 0x15d63be877f121e))) (q (q (w 0x260c3da84ed1141 0x2282276c81f096a 0x12d4097890d19b2 0x1cb43d688a08e5b) (w 0x207c08b855f09da 0x6ec47a8a0a89db 0x1db449b81fd0e86 0xdca396c207010a)) (q (w 0x18cc09783c506b6 0xadc66c8405101a 0x223c62482a10e5a 0x15d456088a109a6) (w 0x12c0fc881f096a 0x23746cb855f0ac2 0x239c27688e30b0e 0x336431c435b822e)))))) (q (q (q (q (q (w 0x2d7457b44bf897e 0x1cb65d183290aeb 0xf2c1fb867b0df1 0x280c0f084ae901b) (w 0x243605e89691352 0x9643378def0cf5 0x243439a874f0bda 0x104432783190b86)) (q (w 0x18ea486c0bd0a0e 0x13063da84c10f5a 0x5f43a78ca109f5 0x125460781390e82) (w 0x10ac6eb84dd06f6 0x2fbc09b49838b0e 0x1b0c47a89c50166 0x124c1bd8c0f0e86))) (q (q (w 0x170c41887bf09a6 0xb1420888e311ba 0x9a4135881093df 0x20462088a0912a2) (w 0x23d4082845b026d 0xdec60787430d1e 0x18f466c8405078a 0x243432783111022)) (q (w 0x189c23c88cb0822 0x141c41887fb0f7e 0x238c2c388dd0b86 0xca445f80bd096a) (w 0x24d44c14105909a 0x170c082842b09ba 0x228425a88e311ba 0x7e443d84ed025e)))) (q (q (q (w 0x77440f835b11ce 0x41608b855f0ac2 0x372209bc9831141 0x1d7c4158dcb0f82) (w 0x116e30b84310866 0x223c22d89ef1021 0x1044486864f0622 0x77423c81371196)) (q (w 0x1fec3df86270ac2 0x23742e185071062 0x2aac47388e30b0e 0x12d408b84ed020a) (w 0x21ec45f80bd103e 0x1cb41ad884d03f2 0xd6c0fc881f096a 0x10c43c7410589da))) (q (q (w 0x22d453d88a4822f 0x198c40b41379172 0xd6e1da849a83f3 0x178222dc16515cd) (w 0x18a2276c0690786 0xe543c3455f98fe 0x17862878aec8ac3 0x21d2331c17b09f5)) (q (w 0xeb41d8472d8a0e 0xec659888ca875b 0x1d7e2498cb70935 0x22ea257c149095d) (w 0x171c45647878b8e 0x11bc039875e8b8f 0x110a3afc42b0d12 0x116c22744af895e))))) (q (q (q (q (w 0x109425889770bfe 0x1e3e00c80f888b7 0x28f2408c3171a81 0x36f2257c969095e) (w 0x63c30c82930a36 0xfa40fc29f0ff2 0x2722486c2910316 0xa1c14280af0332)) (q (w 0x24345064935862e 0x2e42486c4330862 0x26b443f495192d2 0x37d24bbc1050c92) (w 0x1d4c3c58a8b0952 0xcdc18b8deb058e 0x1f6c449886b1902 0x225c42a88951a86))) (q (q (w 0x141c4bb879f1026 0x4142ab875f0ab2 0x3441558c288ea7 0x228c22d87528ebf) (w 0x2bc144445b9136 0x116c6a447538332 0x166c2cc84ae88b7 0xc5c53d8c850e6a)) (q (w 0x116c45144af8822 0x8ec11e828a88b7 0x260e5f9852e92ef 0x23a24e4c5b31b51) (w 0x233425789ef8b86 0x1f0c41a88e91166 0x22f464188ae895f 0x34ec64a4a379192)))) (q (q (q (w 0x1bc41728777115e 0x22bc6cb8c9495cf 0x226a576c2e5117a 0x310c42f445b88b6) (w 0x96c2474af790ea 0x2cc62c38a42891f 0x13b25a6c6451359 0x2b541db83bd1b8e)) (q (w 0x191425a8a2b0c6e 0x10fa276c45b020a 0x56427e4b919756 0x28ac31b824505be) (w 0x116c2768645096a 0x290c4284105820a 0x216c68b88c688b7 0x345c44e44ed90e2))) (q (q (w 0x236a5d5c85510d6 0xc5c5c84a37946e 0x249c1434b918a0e 0xab431149278c26) (w 0x28c0a880d697cf 0x546120806c81af 0x2fce32481050c39 0x22aa60dc16702f9)) (q (w 0x21d442f88470e32 0x7c4494c29918a 0x313e42a883f1893 0x187a641c7771171) (w 0x352444d4c8f853e 0x32de15586229943 0x2fce4518bf31941 0x11ba650c2ad0c3d))))))) (q (q (q (q (q (q (w 0x16da65ec4711ae6 0x1ea45f94ced876e 0x91402e4105820a 0x11a6234880480bb) (w 0xe0a0b2c1651729 0x20c1c943838742 0x1a7e30b869e8727 0xfba116c3a10459)) (q (w 0x147454b43ef8976 0x2a5e0ea8aa0900b 0x28ba550c4231949 0x19c1074a2f8a32) (w 0x2e562188dcc841f 0x315a5f9c06b1985 0x108c1a54c57802a 0x1e2e19d878a8697))) (q (q (w 0x16c262dc4d918b5 0x37c45ee45b180ce 0x2c9e0468b2697bb 0x337a3bccb010ef1) (w 0xb6e32382db122e 0x3582652c41319dd 0x19141ef4cc389d2 0x2c162098b0487bf)) (q (w 0x337e2cd81a7127d 0x2b72677c1051141 0x15646504add8816 0x2c6612b8b189943) (w 0x1d6a3b2c0130ec9 0x1d6e00880150026 0x5600880150ec9 0x2ae24c80ab0f31)))) (q (q (q (w 0x276a3b2ca4910c5 0x1e6632485570816 0xa8c42a8bef1635 0x1a0c134887f04d6) (w 0x1894480876f0ed2 0x19243cc85570b0a 0x228c409879f0fb6 0xbca4edc8a31a92)) (q (w 0x1bdc32883870616 0x1d4560817311f6 0x9a413589690efa 0x33cc3c5870f0f0a) (w 0x276c449833703e6 0x204c3cf87db1146 0x337c6f78b4a8617 0x1d4448788f50a46))) (q (q (w 0x227c1f885c30bd6 0x1e7c3ed8be30a06 0x276e2c286451026 0x22542d28dd1190d) (w 0x26ac44f4b4b8b0a 0x7cc38989291696 0x50c0ac89db1126 0x18dc31d824505be)) (q (w 0x11e418584b50c8a 0x350c38d889504de 0x137c27084d3112e 0x226a16fc89b19de) (w 0x2f3216fc2df0a0e 0x28c4493430b8376 0x1c3c4b4897f0dae 0x249e38284408e37))))) (q (q (q (q (w 0x26ae2f8859907ed 0xa7c584890d0155 0x24ac16e810509c2 0x191425a863b15aa) (w 0x18945e38be48157 0x276e2ab86490816 0x1ce44bf80651621 0x7cc48f870f0952)) (q (w 0x228c6a489db1126 0x204c3cf88970fb6 0x21fa4edc89b0a0e 0x137c26989db0156) (w 0x2ae4358105112a 0x276e1cb821d00f1 0xa94518c5570c45 0x1c8e28d87229697))) (q (q (w 0x19045f1c5bd14b9 0xa4c638829899df 0x4f61cb813c98e3 0x18da679c55d17cd) (w 0x294c5b344bf897e 0x2e0e5c18a4894a7 0xbb418d867b0db1 0x23d429389bf1bde)) (q (w 0x2e0c2cc8507121e 0xce428842ed8b86 0x144611b82208637 0x1c0a36cc25b131d) (w 0xa0c15e47038822 0x348e6c6877a9a23 0xada694c5071269 0x24bc2394d3b924a)))) (q (q (q (w 0x2d3c0778abd09ce 0xfc14a4b4f8856 0x130425f4295807a 0x35061528b168983) (w 0xb8a4ecc0ef13b1 0x298460b4d5b848a 0x11bc0398492982f 0x9040dc4d618856)) (q (w 0x35ce5e8849a9ad7 0x222c44686d910a5 0x223468b88528db3 0x365c6bbc8691116) (w 0x236c598885e9b23 0x13a40098cc29b37 0xbec6364cc389ce 0x366c46c4da186ea))) (q (q (w 0x366e47a8a7f137a 0x63c6d8c0d70571 0x36e645e8ceb05aa 0x21f44748d1710cd) (w 0x1cc6b94dc191ca 0x35ce215846f08e2 0x351e314858d1a8d 0x371e3b489610365)) (q (w 0x21da6e5c0f718f5 0x3a42394dcd8b1a 0x249406b8d109ba7 0x350414f8a0d031e) (w 0x15645f34d118856 0x2d065a088de9baf 0x1edc3f988290cf9 0x37de3c388b89be7)))))) (q (q (q (q (q (w 0x16ee03480670b75 0x327643a8c9d10f9 0x12fc66c83bd09f1 0x12fe32284b51456) (w 0x29f45e6806905c5 0x372403c89db0322 0xae4075832b14b2 0x31c415f82370c96)) (q (w 0x4f26fcc13900fe 0x1e209ec07f0102 0x4f409c864b13ca 0x12be25788de827b) (w 0x37e46fdcb291111 0xf46df4dfd897e 0xa940164dff93ca 0x380e6d38dbf1c03))) (q (q (w 0x379a090c9010241 0x381639187f90c96 0x2434703c563090d 0x356c5e6829f038a) (w 0x2afc09984911bd2 0x10cc6f3861713ca 0x243625f87231c0a 0x365401684f31611)) (q (w 0x13ce1518d5f0526 0x13cc5218ae710bd 0x28dc314877114fe 0xc1424d8493093a) (w 0x13ce6cb8d4b0602 0xafc14c8e010521 0x13cc6f381950326 0x11e464184af1bfa)))) (q (q (q (w 0x243452684bf0bbe 0x17ac6b144f38c32 0x1dc40dd88f514fe 0x9046aa836b0ede) (w 0x1b410882b70582 0x380c6ca83f107fa 0x185c6cb84970266 0xdae21883570866)) (q (w 0x644638865f0521 0xdaa1fec2bf042e 0x10cc1fe84910912 0x13cc21884331bce) (w 0x37f448685df1a96 0x11e425f8c83095e 0x13ce6d9888886d7 0xdae25f836b1bf5))) (q (q (w 0x197e42382e51095 0x37fa486c6f11189 0x18645b38723091a 0x28de1b584e109be) (w 0x482573c4691729 0x1df43bd88f512fe 0x7cc45641219b46 0x13026aac8bb11b2)) (q (w 0x318c6f34d958c8a 0x365451b85770a3a 0x30a251bc36b0e46 0x6ec6dc8ae51412) (w 0x2b9c24c82991abe 0x134c6cb84e109be 0xedc63187f105aa 0x18ec31b8b0919b2))))) (q (q (q (q (w 0x357e51b836b0c8a 0x1e144bf80951aa9 0x1df43bd829f121e 0x24342578da30242) (w 0x28dc6af8c831a96 0x4861b584d308f2 0x12be0908d951bf5 0x28de60985630c39)) (q (w 0x222c4468b8d1101 0x4845698883121e 0x4861b584d3095e 0xdac09084850bed) (w 0xdae3c28d548243 0x2aa242c589131d 0x48609080ab85be 0x1cec1e68955074d))) (q (q (w 0x114511898314de 0x213c20883370a1e 0x22cc4728d5d10ce 0x230446f88350ffe) (w 0x296403d42df919a 0xf3639b8217041a 0x36240be81590571 0x156430e44af89fe)) (q (w 0x260e09084ff8c92 0xadc1008133052d 0x20c1288c67057e 0xf3415f4a5980fe) (w 0x20409e85e694df 0x8cc11e82b695a7 0x251c0904d5584c6 0x5438c871c9abf)))) (q (q (q (w 0x1d1c5ac87670eb6 0x219c38c884e8e8f 0x233446088b310fa 0x1c3c4bf8b108e33) (w 0x247c0f987390952 0x1b2c01887150a0e 0x1d6c00a87251bd6 0x31bc5ac80130ece)) (q (w 0x137c2708b630022 0x174564401589a6 0xa64257860903b2 0x35543a380fb0806) (w 0x192c3248b091bf2 0x17dc2ff40319716 0x18820f9c13902f2 0x357c32481f3055e))) (q (q (w 0x4845c580150062 0x16c448a41f39306 0x4c1ab8d6e895f 0xadc56787c10036) (w 0x182425785b91ab6 0x2cb21abc0150c92 0x7cc6aa83570806 0x2e2c4c180150062)) (q (w 0x64c0ec40318242 0x2c2430c80fb0532 0x25d451e888483e7 0x220c18b88110e5e) (w 0x224459685d31102 0x12741958d7503e6 0xc42fc8ad309f2 0x546af86490c96)))))))) (q (q (q (q (q (q (q (w 0xc60908b8b1306 0x12544ed86170af9 0x4e439b8df114fa 0xcac1218d6c83e7) (w 0x13e430484b3096e 0xd5e324864b1aaa 0x249410a89cb1bc1 0x7cc15e84b70656)) (q (w 0x17f45968beb0272 0x357c1ab84090806 0xc44d68b8b002a 0x7ce09086491306) (w 0x12dc5f58d3b1ad9 0x17e432584f90966 0x546af803103e6 0x260c0908b8b0c92))) (q (q (w 0x182c12e8d84802b 0x45c03d40318c92 0x17415b411794ba 0xcac106825d0c12) (w 0x1cd20f9c64909f2 0x171c4568535089a 0x2042106c8ab114e 0x1e1c09b4357921e)) (q (w 0x1dbc47a83571172 0xb0424e820d0c5a 0x147c18282b70926 0x18640dd824f039e) (w 0x1c6407d8b950532 0x20c4c186491612 0x2e2c325801500fe 0x2bfc31541378242)))) (q (q (q (w 0x9540ed8ac90582 0x12746a341db879a 0x220c1ab876f03b6 0x45c09b88911102) (w 0x192c0f986011aa2 0xd644c181211716 0x4de6af80150106 0xa640edc02d057d)) (q (w 0x4cc15f420d9612 0x4ec08b4255922a 0x86c2988d1b057e 0x6cc1ab877c822f) (w 0xd5e44888811106 0x2b945048c291171 0x29343f882990376 0x4843248b0915ce))) (q (q (w 0x5403f80831306 0x187408b835709a6 0x260c0908b8b0c92 0x134c00a808306b2) (w 0x2bfc6434137826e 0x220444188851112 0x944129820d1122 0x192409b85bd0baa)) (q (w 0x4de00a81211716 0xc5c4428a1f104d 0xb0416f88811106 0x134c1248255056e) (w 0x17a4018860b0c06 0x24946f040318c92 0xae415b81330276 0x19244d38030841b))))) (q (q (q (q (w 0xc61068beb0812 0x237c4598d5d00c1 0x1df2030c8cd1182 0x22140d98a1f06d6) (w 0x1844408883062e 0xc408b8a5700c3 0x2fac20481f309a6 0x20c1ac820d0582)) (q (w 0x4dc4d680151716 0xc609086491306 0x12cc27c84d300c1 0xadc1608beb0812) (w 0xc42ea825114ae 0x192400a8137135a 0x1d1a00ac1211716 0x1262018c4df09c2))) (q (q (w 0x18610b82b51bda 0x18200ac0150155 0x37e2030c32b0736 0x366c3b8411789c2) (w 0xcb46e0862b0ede 0x4446a583731b2e 0x356c27d8c2b025e 0xb0430c81330912)) (q (w 0xff40c984df07fe 0x7643858ac901ce 0x19141488293022e 0x339c5848487054a) (w 0x2b9c00986d28223 0x130426f84e116c6 0x1862090c645097e 0xb8c27d81931aea)))) (q (q (q (w 0x4cc6c481d91592 0x192c07d8c710532 0x45c62b84df07fe 0x44667381110242) (w 0x37043b58af711b5 0x18646a58d970243 0x39c6f38d570e46 0xa4c5af81bb049e)) (q (w 0x2c2415286450522 0x33642028168826f 0x191425a863b05b2 0xafc09d8e028367) (w 0x1fc041821b0e46 0x6ec127812083e7 0x339c5ca82990c32 0x7cc6a5807f0106))) (q (q (w 0x48452980fa8243 0x4dc0d981f31b2e 0x54673811100fe 0x4860d98dfa8223) (w 0x19142608ac31b21 0x4446fd8111002a 0x44608880150242 0x23a443e8b8310cd)) (q (w 0x266c00a412191be 0x16cc6cc41378222 0x369c0f9831d071a 0x42c27d84df18ae) (w 0x24452d828901ce 0x2fac16884b3080a 0x2d341488293041a 0x2d3408b8015053e)))))) (q (q (q (q (q (w 0x37ea048c1370222 0x4dc088820d05aa 0x5600a8cbf0122 0x2aa048c65f109d) (w 0x325446f4015802a 0x12fc70240ab9166 0x5426e81050856 0x207418082948217)) (q (w 0x2aa088cabd0546 0x352c64184f31aba 0x1dbc5768bd48157 0x4446cb81210c52) (w 0x1cc24d813b193a 0x127408580ab1a96 0x10ac237832d1ac2 0x5426e8105097e))) (q (q (w 0x42e2158e048157 0xadc15f823d1919 0x18640ca819315ae 0x42c2ef8a4d0082) (w 0x11bc05583450682 0x137408284bf0856 0x24542bf40ab802a 0x362420185008217)) (q (w 0x192455e8b4f125e 0x11bc65f80730936 0x1862088c4dd0856 0x44c2808403125e) (w 0x32fc31081111ae6 0x10ac238846f0c92 0x6bc020411189ba 0x126c5f5813b1bc2)))) (q (q (q (w 0x1cc25984b70656 0x414215846f1ac2 0x34446fd411389ba 0x186418081131336) (w 0x11bc25f81110156 0x5426e81050856 0x2ae1518c74802b 0x2ae0558c7b1321)) (q (w 0x4162a183eb0a89 0x4461f383e30a81 0x44e2a28c670a81 0x311208bc5ad0c79) (w 0x2ab414885e3054a 0x34da09bc1d3145e 0x6562a48a9d0322 0x7440c88d371999))) (q (q (w 0x170445d41b38a86 0x29742ee801283e7 0xadc1e2815084ab 0xf3434f81330922) (w 0x18640ca85e314de 0x54600a8d67064e 0x15142a082530bc5 0xa441f38cd685bf)) (q (w 0xc060e98a2f155a 0x10cc01f80410a89 0xd6c4e5431d8862 0xf9c1f18a2e8683) (w 0xe542ed893886af 0xd6e0348ae286b3 0xd0609d83410e6d 0xdae00a831d0c31))))) (q (q (q (q (w 0x1c7455b82c10419 0x355c2cb8c4304b6 0x10c421980790e42 0x743b080798b7a) (w 0x186421884330fa2 0x12fc00a836b0aa6 0xe3669a801486d7 0x541b5813d04a9)) (q (w 0x95631f8266827b 0x29621e2c38d06d5 0x178c1268afb03ea 0x6ca0fac1c71956) (w 0x35ac5cd807f0bc6 0x293c1bc41f583ea 0x12cc2028b9b17ba 0x2fac169827f178e))) (q (q (w 0x188c00b84bf03ea 0x6c09e82df06a6 0xf1400a842b06d6 0x9360c682b683eb) (w 0x178c15e81910a85 0x9345cd807f0272 0xdac09e801503ea 0x29fc2f5888c83eb)) (q (w 0xfc4448862b0ee2 0xcac2de8151026e 0x5c0c582410a92 0x12fc09e85b31a96) (w 0x540fa855106a6 0xf14215836b0036 0x178c0ca41378582 0x5c09b8b9b00fe)))) (q (q (q (w 0x7d42a88353027a 0x10ac1b5801b002a 0x2be415e4137878a 0x2e6c03f81390bc6) (w 0x15441a98137049a 0x6c09e801503ea 0x4de1e2842b06d6 0x4f610a85a90af9)) (q (w 0x4de00a8949026d 0x15846ac832b0925 0x5461ac83950bb6 0x7d609b8d590c31) (w 0x7d2126c35108dd 0x7cc45e427f871a 0x218c00f88ae83e7 0x22f46a283599096))) (q (q (w 0x13ec08d804c86d7 0xd1c1ff862318da 0x258412a8d768237 0x352c448862b0ed2) (w 0x1a145f542558582 0x16cc08d832704aa 0x64415f8ac90912 0x41408881c703a6)) (q (w 0x5409b8151097e 0x46e13f81f50036 0x2b22193cd750655 0x1a14036425584aa) (w 0xae410881330922 0xf9c2a44211856e 0x65c15a849707c6 0x154c12a82111ad6))))))) (q (q (q (q (q (q (w 0x46c2d9801b0a76 0x9fc19384bf02a2 0x84600a813703ea 0xa4418083dd1bc9) (w 0x125c09981d3002e 0x46c215821106ae 0x4dc0fa827f064e 0xe243424211802a)) (q (w 0x9545f5820c84ab 0x14ec2d983270422 0x54425f811b0aa6 0x7d400d8015026e) (w 0xdac43c411b84fe 0x180c11f8d8482a3 0x19242eb84030c16 0x5409b811b0a96))) (q (q (w 0x1f6325807c8237 0xd0467d803f0ec5 0x146428b861700fa 0xfe00a811b0a2a) (w 0x18646ac848d1011 0x1f601f80151a66 0x150a08dc4ef0c39 0x1da209bc24f04a2)) (q (w 0x13c430e41f58af2 0x84628882be841b 0x7d644881f50c55 0x1d8400e855300f1) (w 0x1f400a831d0fa2 0x1e630c84330862 0x85e0098217057d 0x27940c885e3180d)))) (q (q (q (w 0x1e410b807f057e 0x1864218842b091a 0x1e603e803f002a 0x18642188d951acd) (w 0x1e600a807916ce 0x178c0d98c050329 0x123410b807f13ca 0x1e400d8d35157a)) (q (w 0xfc00a807d16ce 0xfa41f6854080f3 0x544a4807880fb 0x646530864080f3) (w 0x842009c9e90025 0x27c4631419580fe 0xee1bb83710076 0xe6c1bc8bc706b5))) (q (q (w 0x4ec63182b91552 0x188c322803b0082 0x145428c85170c3a 0x1e4106811b09be) (w 0x1ea01dc015007e 0x1065f0825113a2 0x151c03d824f13a1 0xec1a98041199a)) (q (w 0x145c01f84dd09be 0x5403c85150a32 0x32ec247801c8083 0x1ee28c8517179e) (w 0x12d466c892b18c5 0x352c0fa41b38c8a 0x145426982c10366 0xae401f801500f2))))) (q (q (q (q (w 0x1e4269807b0276 0xfc00a80410aa6 0x274411b806083eb 0x4465781b306b6) (w 0x1ec09d82b90276 0xfc26984df03ea 0x14e42a985150a2e 0x10600a80790082)) (q (w 0x18600a8d1d00f1 0x444e8824913c5 0x83432484df00c2 0x5401f80410a96) (w 0x188c08a804c8023 0x185c1a48da108e6 0x17640ea854680c3 0x323c01d803106a6))) (q (q (w 0x137c32484870156 0x1e428b803f09ba 0x4400a80410a96 0x4409c81948023) (w 0x5403c85190a2a 0xc634b8b8c8023 0x160a01dc2ab0f61 0x244c3e2403f8bba)) (q (w 0x1e62a98ce48083 0x22744518d1910d5 0x2cf203dc89f10aa 0x2c1f741b38bba) (w 0x7d63d0812e8017 0x188a108c2a9194d 0x1c7c15588ed025e 0x109462380d10556)))) (q (q (q (w 0x8fe0638450842f 0xaf212ac5170c31 0x9fe6b882d1046a 0xad6471858d11d5) (w 0x2ea2180caeb0c75 0xa74149431d9556 0x36ec56a8cc0864f 0xd064de88de8657)) (q (w 0x2f921b5c05d1981 0x97c11543898096 0x202c4f088068457 0x72c0258200871b) (w 0xf160e282988737 0xf366658483041d 0xc7631d831d0c6d 0x6ca1f7c5551861))) (q (q (w 0x3820d9c5150aa6 0xc5c45843fd806a 0xd462587e6889b 0x3ac19344838072) (w 0x17ac1d48aee864f 0xea65c7898d0bda 0x122612c858b0bd9 0x1f12110c2350441)) (q (w 0x1a6c23042358a32 0xbf617e8352891b 0x28ca0b0c1611bc1 0x2c9c395448f8aa6) (w 0x12fe2ce8c18895f 0x22fa260c3f70bd5 0x17046074511889a 0x14d61378ddc8a63)))))) (q (q (q (q (q (w 0xada264c4c915a9 0x48a124c2630492 0x14ee06982ab198e 0x15261f083ed0a01) (w 0xef631b83bd0a05 0x1b5c339841f0959 0x284c1d68271059e 0x16444bf850913fa)) (q (w 0x9c63948793033e 0xeb60d681c50405 0x158620984111185 0x239c46e891111c5) (w 0x384002833e8af3 0x1b8c2088b3308ba 0x1d4c221400582e6 0x162e333898681c3))) (q (q (w 0x2b542c8c32308a9 0x16765fd80d10c6a 0x338a2d8c5530c3d 0xb14337405d80ba) (w 0x116413e826b0c9a 0x245a162c9a90dae 0x16e631c863705ae 0x77c0d445c78c8a)) (q (w 0x24fc2f681810452 0xcc419a88fc8303 0x6942cb8ae083bf 0x36607780d88453) (w 0x177e31d85ad122d 0x8fa03bc59900ed 0x373c239423f8852 0x1f8405080191276)))) (q (q (q (w 0xc922fbc42308a2 0x3e42278019099a 0x38c4b546019966 0x108c300808102de) (w 0x108c5e0893a8c03 0x18062fb86010c17 0x1ac06a8017036d 0x131418040d580d2)) (q (w 0x8dc63982b8836f 0x187e4f786408603 0x182c07180811965 0x192e272847081c7) (w 0x22ca333c5611569 0x30cc2218685862e 0x235c2c688d08d2f 0x1a7e57f88908d37))) (q (q (w 0x158633385611169 0x21fa333c2b710fd 0x28402046cb8022 0x299438740a18f8a) (w 0x1fd43ee87d08da7 0x222c2de851514ba 0x3022371c64110fe 0xefc227470b95c2)) (q (w 0xfae1f583768e2b 0x140438cc15b02f9 0x2c14320471d89f2 0x11b40b781128e3f) (w 0x1c964e089f88e43 0x151447f82531589 0x368400d82f90fd2 0x7f2129c34918da))))) (q (q (q (q (w 0x79a3a3c76d010a 0x85465c475b808a 0x1314227476180ce 0x33c0bd811c8ec7) (w 0x17e262805e8ecf 0x29da3b5caa71659 0x1e023b6c41909aa 0x177a3c0cc5109aa)) (q (w 0x156c1bb45df8f5a 0x8cc10047878816 0x117417883848467 0x1e8620c84d5028e) (w 0x23f22dcc5df0b71 0xe9a2efc26904d6 0x164c31443a7808a 0x2e3444547c18952))) (q (q (w 0x2c3c17f85448fa3 0x57c0c6878885ff 0x8e4496806d02c2 0x18e431d83c3056e) (w 0x57c3c4416185aa 0x28c5f9415f80ce 0x5c0af806d0572 0xb5431c863b0786)) (q (w 0x10b4238415f82c2 0x57e322815e82c3 0x21021e1c29f050d 0x100c1cc4639862e) (w 0x15fc3de8609060a 0x18ec2658aa4860b 0x2184151888a8997 0x135401486e28f13)))) (q (q (q (w 0x1f863ce88848dc7 0x334217bc4d505ed 0xc244b247e98826 0x13143b1844b015e) (w 0x1af43b447f1834a 0x1c6638c84f89013 0x2c5a3c3c04b0f0d 0x6444754811853a)) (q (w 0x230e28a8bc2904f 0x11da476c4d511ad 0x175c3b54477958a 0x153c46145d98bb2) (w 0x17044734911839a 0x10cc2188d9e9227 0x150c08285e292cb 0x176c2ee876a820b))) (q (q (w 0x1f603e81129307 0x44e06984c7089d 0x11ba4c6c16709f5 0x138c4c8c4730e42) (w 0x269e28b834f08de 0x14640e88afb0a85 0xd0c18f83709397 0x6ac1198db693a3)) (q (w 0x276e10e82bc8467 0x1d405d80b51871 0x1d62098c33087e 0x24c4f0c9c11865) (w 0x1f140d782e093d3 0xc020d7cd79050e 0x39c14942e1959a 0x1fd4677829513fb))))))))) (q (q (q (q (q (q (q (q (w 0xd6c0b282b8852b 0x237a0b2c2e10246 0x1c443b742e18c3e 0x378416082e10c56) (w 0x24343e6806902ca 0x7642c281f103da 0x16d4181824f0af6 0x15846cf851b0c32)) (q (w 0xa4c58b80dd01ce 0x190467785bd0522 0x121c3248295002a 0xae2073c6491b46) (w 0xae034835b0056 0x59654687371b3d 0x52064c0c91b3d 0xed465641f1897a))) (q (q (w 0xb862e1879c852b 0x1a0c4a082750889 0x22aa1dac90f0e0a 0x187e45788b305ca) (w 0x132616e84c90995 0x602388c187037d 0x1c420c0ccdf0b36 0x128c0c086730d4a)) (q (w 0x89449b4711893e 0x1bd41c28587131e 0x27c1e886550d72 0x1b543a08bb908f6) (w 0x364c32081870ef6 0x26e42e189bf0d06 0xc6401388f50826 0x47a37ac5070622)))) (q (q (q (w 0x2dca39bc2ab01a2 0x133666c8643099a 0xa0422783bf08a1 0x263e30b828197d6) (w 0x367a410c2c71041 0xae250fc42f085a 0x186428d8d9f0146 0x249410e828b143e)) (q (w 0x34ec1424a33856e 0x160c1db8398949b 0x10b42158a4f8afa 0x2afc50f4a538c2e) (w 0x15f41f3858094b3 0xc3c3384a618c2e 0x1554672430f8ca2 0x29be5d7862894cb))) (q (q (w 0xb1253bc6451611 0x9ec1d783110c26 0x26a4524852703c2 0xb160d285070e52) (w 0x174e2e985d50ed5 0x185253ec649001d 0x5bc3b5448d891a 0x154c5f343e987d2)) (q (w 0x33414e82868c2b 0x2a762de87bc951b 0x217a31cc6391085 0x16344304aa785ca) (w 0x1a40ad8c9e956b 0x14246844ac38776 0x82403886ba9593 0xca400843d387a6))))) (q (q (q (q (w 0x68c0ce8208959b 0xdfc47d86b71592 0x1d3c3a08937181e 0x1f4c40585871486) (w 0xc245744ac99a2e 0x21ac5648873159a 0x2642564cd1710f6 0x15441a488ff07da)) (q (w 0x231426a88ce87db 0xf6078803c9323 0x216a056c0ad1b3d 0x3c643088571912) (w 0x2152566c6430c39 0x2b4e43588951892 0x2b56439841310dd 0x133632184cd1209))) (q (q (w 0x220c41e801f1101 0x5256bc86910a6 0x2b342a586430876 0x127454c88828877) (w 0x141c3218b73099a 0x214c0d2843b110e 0x220443f8acd0ab2 0x362c4348acd0aae)) (q (w 0x221a54ccacd0a96 0x2b8e4428ae18832 0x2b8444285af0c01 0x2b342ab854b0876) (w 0x1b0454c46018c86 0x21c2300c6010c86 0x103c42d88c50fe2 0x1fc44674ae18c26)))) (q (q (q (w 0x2b8420c885d10e6 0x10ec566854b0ab2 0x190c2d78613081e 0x186454f8c608fe3) (w 0x17dc2668905920a 0x152c2ab8b09135a 0x1fc42078643159a 0x104c42244cd8c02)) (q (w 0x104c42c46019086 0x104c45247f190ba 0x104c45c4ae19152 0x2e2c44a4ae7919e) (w 0x258c32e4aed899a 0x183c0d28aed1282 0x2b842ac87f10c26 0x2c243008acd0aae))) (q (q (w 0x180621d84cd0c86 0x28343ec8a3b0081 0x2c243008ad5053e 0x15642b0840f0c86) (w 0x106566843b099a 0x1045768413110d 0x127454a40418876 0x20fc3978b7312ea)) (q (w 0xc5c00f81a512b6 0x13345c5886a899b 0x1043218a991612 0x133656685591b1e) (w 0x21d442f801f108d 0x21cc00f88448c03 0x156430084cd10ba 0x10421d8acd0a96)))))) (q (q (q (q (q (w 0xb6c3218a991612 0x13345c58892899b 0x224a266cacd0aae 0x22aa32ecacd0aae) (w 0x136c41c46018c02 0x16bc266888289b7 0x221a4b1ca990c86 0x27fa51dc88509aa)) (q (w 0x22524ffc33717ea 0x16be32184cd0b5e 0x169457e8b1906c9 0x22742de86a90dca) (w 0x135417b8a711636 0xcdc3cf87db1026 0x20fc2d78c81008a 0x226c44b85071612))) (q (q (w 0x190c32e88551132 0x10ec566854b0ab2 0x1065c589630082 0x225421189050bed) (w 0x133456685570a96 0x190c4b180411612 0x258c32189ad1716 0x335217bc3df0083)) (q (w 0x71c4a743df86fe 0x56468684fc8877 0x10432289170c76 0x16962a9861c899b) (w 0x16be1a880f908e9 0x190e50f821914a5 0x197630e8c230c41 0xd541ee80810e39)))) (q (q (q (w 0x253e2018562920b 0x56e0ad89638a02 0x18740ad817d12c5 0x56c4a784f882b7) (w 0x2b0c0be415b8c3a 0x102426844f98776 0x17fe0be85ff0a02 0x253e43e801f10cd)) (q (w 0x6e462e8ad3107d 0x287c30b85ff00ce 0x3dc0ad84f90856 0x1874216890508ea) (w 0x103c21186210546 0x3dc0ad84f90082 0x1884151890508ea 0x3524300415b885a))) (q (q (w 0x30322ffc8951146 0x2c422cfc59f0592 0x25843b78bc5097e 0x167c03a87010e0a) (w 0x21b442884a104b6 0x21d443c887310de 0x1d640587d30f2e 0x167e05e89fb13f1)) (q (w 0x1cc1cc802b08e9 0xae10e8bf114c2 0x310c2c2858911a2 0x3494469885d0b86) (w 0x10b4207859f0942 0x287c0bf8075085e 0x22ea2cfc42b0846 0x310c2c285890056))))) (q (q (q (q (w 0x22f445c88590b86 0x10bc21680750b3e 0x10ac50f817f0846 0x10b40158a1e80eb) (w 0x1a32015c42b085e 0x5fe5a384a31236 0x167e460894f1165 0x103c21185ff00ea)) (q (w 0x1624015884880eb 0x170c12d8ab10b0a 0x211c4278839058e 0x17fc03a884b1076) (w 0x9f203ac423081e 0x2f430f82c71676 0x17fe64e8c830122 0x22cc34289711681))) (q (q (w 0x66404880bd0bfe 0x1d1c0cb8c83193a 0x191403a82a3038a 0x103c30b815b0c92) (w 0x1d60278423143e 0x287c516846b1559 0xf8438c409180ea 0x186c51784f90a92)) (q (w 0x2ab4148846b01ee 0x2442a58a1f03a6 0x2042d7407580ea 0x103c2118ad68123) (w 0xf8603a855302b7 0x199c1ad8cfd052d 0x994100818d052f 0x251c21780910366)))) (q (q (q (w 0x185c02782330f52 0xf8431182af038e 0x272a0d9ca1f00ea 0x6cc2f18137052e) (w 0x188c15781c71956 0x2441f089470f52 0x1d42178a1f0c2e 0x251c3d48dfa8123)) (q (w 0x3e20d9c0750122 0x191448284751afa 0x10bc21685591bf6 0x8ce0d9809100ea) (w 0x1884132c6490ac5 0x2440d98233055e 0x36fc157407580ea 0x287c556815a8123))) (q (q (w 0x56e2b1807508d2 0x56c3248dbf0cb9 0x1394234842f085a 0xc720adc07509c6) (w 0x2b1c10c820b122e 0x191431081f7032e 0x15640e18a351bf6 0x287c30b815b0aa6)) (q (w 0x138c272876b08d2 0xa8c6fd415b80ea 0x1ea403e86230122 0x1394271815b128e) (w 0x185c03a846708d2 0x213a03ac42f085a 0x202423e40918b3e 0x6ce627889482b7))))))) (q (q (q (q (q (q (w 0x27e20e1c0bd13c1 0x8a43b7420b93c2 0x362119c903058e 0x366211842f054a) (w 0x224214bc9491111 0x36414b888d0466 0x364429807500a2 0x364434807500a2)) (q (w 0x21fa14bc07500a2 0xc5c574888b0b72 0x108c441888110a6 0x1d4322805101b2) (w 0x36414b8041111a 0x222214bc07500a2 0xa5c30a82ad13b2 0x28da14bc075143e))) (q (q (w 0x19146fd43e18c8a 0x287c60982ad13b2 0x361c269802a885f 0x21fc6068c170b0a) (w 0x21a416385e90a5a 0x10ac44388910942 0xf8412d84231106 0x10bc02880d910a6)) (q (w 0xa5c29680750bd2 0xa5e53b888c8057 0x276402843e18082 0x1d450f82a501b2) (w 0x6945458c2481b3 0x224425082c7062e 0x108c441842b110e 0x21a44468dd710a6)))) (q (q (q (w 0x36403a83e11102 0x2c008402b8056 0x1a02233c645085f 0x3082234c4670c8a) (w 0x1041db85b7048a 0xaa4477446b9796 0x37244c3887e89f3 0x11ac0088519157a)) (q (w 0x952235c469002a 0x542358d9f0862 0x2aac6dd425588d2 0x14646cf443180d2) (w 0x191418e446b8a2e 0x104234801104aa 0x134c2c286d884ab 0x33b46d2818f1546))) (q (q (w 0x10cc31b863b048a 0x954008831d091e 0x19140208469002a 0x1914360831c831f) (w 0x1042348011031e 0x1e400a418f896a 0x29a218ec6cb04ab 0x26d2219c901058e)) (q (w 0x12c42ba43ed87da 0x151a234cba30652 0x2d54295448f8bb2 0x134c196896a8a93) (w 0xab415484688aeb 0x167e18e862308d3 0x15d656085751445 0x63c2d98da90b3d))))) (q (q (q (q (w 0x11a418e459f863a 0x167c2ac86490c4a 0x28b450f83ec863b 0x1544234c34900c2) (w 0x343c2368aac8b3f 0xa9458e88f10fb2 0x16bc4e38a1e8b5f 0x22342d7c2a501de)) (q (w 0x11ac29b8dd28bc7 0x311c27a8a628bff 0x3a467d46018556 0x199e584888c81d3) (w 0x1a064698011113d 0x23a2346c4370942 0x10fc34686d98c8a 0x178c46484110cce))) (q (q (w 0x1e1440c80048d1b 0x135461a876f0ed2 0x23a434082c70822 0x10dc3468317052e) (w 0x14b4080882d0fee 0xa42002c5e31192 0x10a46cf868d83a6 0x200428a87f50c32)) (q (w 0xb1c44682a50e16 0x1c6630a8863034a 0x199c00288bd0db2 0x1b6606e8c50800b) (w 0x6bc07f80170f89 0x47c008817b02f2 0x128405788d30246 0x351418b8a3d0886)))) (q (q (q (w 0x22bc2f188c9117a 0x144333864511d2 0x21e401d82ab184e 0x31ac2a440ff800a) (w 0xb042de830916ee 0x2fec0cc878108aa 0x11ac6bc80dd09ea 0x1d7c39b8a6311a6)) (q (w 0x3fc10b80d10f8e 0x191461388e900a2 0x1443c803b0556 0x1633385e31192) (w 0x14446986d9023d 0xec155821701a2 0x1c0437685e31192 0x21e207fc615000a))) (q (q (w 0x191447480ff0e32 0x30d434040ff8cce 0x22f43b78879058e 0x135425087488247) (w 0x227c00888d3012a 0x22f46a281230556 0x1fdc32288e901fe 0x178c464852d105a)) (q (w 0x1c1c49087010cce 0x1600287050ede 0x25631d84cf1549 0xb5c3d6892d0c6d) (w 0x2d7c2f240ff812a 0x186410e8a610afa 0x23a2091c7e51b3e 0x92c00a41af852e)))))) (q (q (q (q (q (w 0x11ae15282928497 0x8740918a07032d 0x243c6c688e10fca 0x6c46d877d0ef6) (w 0x6ec5f18ab2899f 0x1df447a88db099e 0x133e3bd8d8d11c2 0xdcc61783ff18ad)) (q (w 0x33408682f9027e 0x207c26787c5003a 0x363423288e1065a 0x39c3be877b0f0a) (w 0x3ac06e89fd09aa 0x234c20c86c108d6 0x232415289d30496 0x6bc313889f1022))) (q (q (w 0xbbc48540cd800a 0x43623e847b028a 0xca409785850e15 0x48a125c2c7002a) (w 0x48e15280050fea 0x9ac17ccc0304f9 0x1ccc36189c51516 0x104c61a84a10ede)) (q (w 0x161440081230eee 0x1fdc3dd8deb0e16 0x1446d8627105a 0x92c46981a5058e) (w 0x21e424381a5000a 0x6bc15289fd019a 0x33cc446889f10c6 0x108c6898b1c819b)))) (q (q (q (w 0x109c40e801c8247 0x8fc3f28619003b 0x142438563054a 0x10a400e41af819a) (w 0x31c38a401d854a 0x182a11fc7e518c2 0x8fc30c424b81de 0xa943118563003a)) (q (w 0x321200ec0cd000a 0x236c00e8d4b1b2e 0x92c4648309115e 0x761f08005019a) (w 0x227a11fc0d11af1 0x29dc152800501ce 0x288c0d788e08497 0x1354125877d11ea))) (q (q (w 0x74584832911a6 0x22bc00288db066e 0x48c46441af819a 0x7600e8b09035e) (w 0x1d7c21186010d81 0x74446412380a2 0x232426a8d68803b 0xa941498b1701ba)) (q (w 0x27e43b78785111a 0x23a42508413019a 0x7400a88d3117a 0x254c07341af800a) (w 0x232419b84d508ca 0x227c4d680dd01de 0x22bc46d888d130e 0x544698413019a))))) (q (q (q (q (w 0xaac00e88bd000a 0x7614b81af10f2 0x183c31484390a45 0x12041d18384819b) (w 0x1dac2ed89de81cf 0x2164049885c835f 0xa5e521824b90ce 0xe8e3ee87f51b3d)) (q (w 0x47a054c0a901f9 0x212a07ec0af01ba 0x53c4ed43e1803a 0x1db4466414f82b2) (w 0x23a446f88d71166 0x219c35788b282b3 0x5c07d43ff91d2 0x3e600b80f881f7))) (q (q (w 0x4fa00bc017027d 0x25c6cf40198032 0x28e0518d9e812f 0x367a09fc4291b3d) (w 0x4ec6cf40a5814a 0x3160628d9e8277 0x367a063c0c71b3d 0x4d46cf40f581ea)) (q (w 0x4ae0958d9e826b 0x367a098c1311b3d 0x109c09f40cb8196 0x109e50f8cbc827f) (w 0x268a214c42d134d 0x4d40ca4439943e 0x11ae50f8476832b 0x6020bfc0bb02fd)))) (q (q (q (w 0x8c086418180b2 0x11de09f8618821b 0x25aa240c53903a6 0xf7620683dd09c6) (w 0xf601e812b0159 0x36f2095c537125d 0xc3a267c5170a32 0x194c2928523033e)) (q (w 0x183c309822e89eb 0x9ac05b827a845f 0x11b43ca864084f7 0x1c94501453989a6) (w 0x1394076899e8bc7 0x94c278896a8bcb 0x19842a8834906ea 0x94e4cd804d1616))) (q (q (w 0x297c58e81c91589 0x68c59a4375943e 0x25d451e46018b36 0x8bc22c46678e5e) (w 0x29dc43f422f833e 0x2c2236cc8a30d03 0x228c6a487158c92 0x1c6644d887f14ee)) (q (w 0x18dc13e849d12d9 0x132c05e85850582 0x32045d5886b1706 0x339c3228b4d10aa) (w 0x227c6a485c31146 0x70c4354637907e 0x228c4d684a11bba 0x104c31b80410c92)))))))) (q (q (q (q (q (q (w 0xed43b741c3907e 0x26b42508ddd10d6 0x104c02086491146 0xa8c2b14637862e) (w 0x228c32287a90c42 0x70c44986371a92 0x226c44c88950a0e 0x70e43f8719002a)) (q (w 0x228c0e1868105ed 0x1b231bc89b1a92 0xda4064860704ba 0xf342ab8b6f127a) (w 0x174c41184070b0a 0x139c2748cc306aa 0x228c6d680f51276 0x1fe442a86370082))) (q (q (w 0x70c211881f10d6 0x330c07b893a84bb 0x332c4f6820f0ba6 0x146c1cb821303e2) (w 0x7c60e1863704ba 0x134c47a89af12d5 0x12743148c910ede 0x2b02107c58d0a0e)) (q (w 0x2584196875509a6 0xc2429186910e4e 0x37442c6820f16de 0x226c28381f1113a) (w 0x70c31b80411146 0x7c643f863714fa 0x16844fc8bc519b9 0x208c6f5876f0efa)))) (q (q (q (w 0x320441f88551792 0x2c24007889310d6 0x21fc3248cbf135a 0x204c3ed81f11132) (w 0x104451889b0f3e 0x1ee444c41f18c6e 0x316447d8671094e 0x22743b7877d13f2)) (q (w 0x224c2d0858d1792 0x21542ab88231bd6 0x18744358c81107e 0x1f6c4d68b09001e) (w 0x104451879f1026 0x18dc44d81c30c92 0x70e43f81f1112e 0x2d6c05c80b31215))) (q (q (w 0x286462987291352 0xb720f8c5070e52 0x1aba02ec09500ba 0x137423740958332) (w 0x2082107c3490856 0x84e43586c31902 0x2c4412ec4d9132d 0x84c3b7877d16f6)) (q (w 0x2c2c6738649113e 0x1f6c43f8487107e 0x12a4435879f1026 0x128444c820f112e) (w 0xda60e187a91146 0x1dbc53a8b7b1621 0xa8c3248213113e 0x20fc43f86230c3a))))) (q (q (q (q (w 0x21ac3cf88130fb6 0xf363d488a30822 0x12a41e6848710fd 0xda444987a91146) (w 0x16f4683807a879b 0x74c00980790a86 0x70c07a80f70a32 0x1374344824d10fe)) (q (w 0xac45184a11132 0xf3444b87a90852 0x1ed203dc1c306d2 0x2a7c5e58245099a) (w 0x1914574889d0996 0x215443582331146 0x152c44f8553093a 0x1ec2a88893062e))) (q (q (w 0x8cc36c42458386 0x21541228d430366 0x152c2a98551113e 0x10dc0e1886b00f6) (w 0x110c34a810680f7 0x91606f80b5020f 0x285c59583f50f19 0x1144c286eb0d5e)) (q (w 0x226416e818e86d3 0x1274254849f1146 0x1f6c197878c879b 0x149a197c8971026) (w 0x1aac39486011816 0xda4389832f0d5e 0x204c3ed81070292 0x9144a4889f0f3e)))) (q (q (q (w 0x70c360883f008a 0x225c21b8d43062e 0x1aaa083c07b079a 0x74c0f487c512a2) (w 0x21fc14f894b0376 0x20fc022810701ba 0x96c21b8d430d82 0x1ec4a4889f10aa)) (q (w 0x19f2083c3170386 0x19f2122c77100ca 0x29d412289210c02 0x191445184ab0952) (w 0x1e7c40987db020e 0x350c0e18949113e 0x224c42a8897086e 0x41e0e1807b16fe))) (q (q (w 0x128444e87911131 0x227c3d488a315d2 0x1ec5bf88551292 0x2ba444e42458386) (w 0x252444f864505ba 0xb760e18b7f10aa 0x934237812b1579 0x128444c842b09ba)) (q (w 0xc5c12282dd1146 0x1ec0838893093a 0x274c43f41078386 0x70c03d81070aa2) (w 0x41e1dc83dc80f7 0x108c5b7811302d2 0xb763fc80ca848b 0x2154197c2331145)))))) (q (q (q (q (q (w 0x252444f861514ee 0x22521b4c87f0386 0x21ac1b4807b05ee 0xf3654b829886d3) (w 0x227c4358369065d 0x21fc03c88551292 0x108c48e43698386 0xa7c2408290880f)) (q (w 0x21fc1b4848193a6 0x1ee0e1807b112a 0x34d430c85170195 0x120624081c286d3) (w 0x353a266c29f0d19 0x90429d806d0c8a 0x2c2411f8bfb00a2 0x139e14f87b10c2a))) (q (q (w 0x48a240c48110fd 0x191458544e98076 0x2154322832e8c6f 0x2df4340c86b113e) (w 0x185443f82a51612 0x224a344c4810386 0x10444f86af0c6e 0x1acc344883f0386)) (q (w 0x22742c6862e8d1b 0x376c44f854b1186 0x70c34688a3065e 0xcbe240886b00f6) (w 0x21ac03d85351145 0x1dd417b85358902 0x2272197c689065e 0x10444f8a79123a)))) (q (q (q (w 0x21ac39887750a6a 0x74c09f848110aa 0x192444f462f8386 0x1b665e488928d2b) (w 0x14d43b786951616 0x1acc3468c111146 0x1f6c19781bb0c5e 0x20fc0e1879f1026)) (q (w 0x3204344885510d6 0x1f6c36c432f8902 0x14d43b7879f1026 0x20fc240886b1146) (w 0xabc3d889730d12 0x12040e18c81065e 0x1e443f432f8d12 0x70a197c1c3065e))) (q (q (w 0x1a0458444819292 0x1204197886b0366 0x191426441b390fe 0x1dbc2af88a30993) (w 0x1ec0d9843f0e0a 0x227403c860f0902 0xc5c0e1887f0a12 0x14d619788951126)) (q (w 0x274c451823310d5 0x215429a85510f52 0x120444f81c300f2 0x340d9453590fe) (w 0x132c4d682c110d6 0x14fc44e88a30c8a 0x215429a807b15d2 0xc5c0e1887f00f2))))) (q (q (q (q (w 0x120444f832f112a 0xa943d8400d9126 0x70c31b800c8367 0x339c4e982128997) (w 0x6cc41f8551112a 0x1dbc0e1887f001a 0x1ec2408c7f0c52 0x3619784cb1146)) (q (w 0x30d203dc5210879 0x17344ae41c3858e 0x17e323805e8427 0xcbe4e785cd1859) (w 0x14aa21ec3bf0649 0x12063378077034e 0x132e053816b0031 0x5e265816b002d))) (q (q (w 0x1b02265c58d1091 0x163445645218c92 0x18be2c688ba8a6b 0x287a323c58d118d) (w 0x1f2340c61711e6 0x11cc23780ed01d2 0x1a04239407d8d02 0x3b6261893c81d3)) (q (w 0xad2344c58d11b1 0x1a3631388011292 0x151a34acaad143d 0x1daa2a3c54f039a) (w 0x1a2236cc4e309ca 0x31c08f46898d1a 0x1d2632488008e33 0x14cc39e86b30eb5)))) (q (q (q (w 0x2ad4344833714ae 0x2c2426545338d1a 0x2002299c7490a66 0x16f451047498e2a) (w 0xd9432d825707e2 0x1aac373873503d6 0x16340d2882903e2 0x295c4d988010b0a)) (q (w 0xb1c34483370d1a 0x31641d341f1808a 0x1cec49489550efe 0x132a12bc3371446) (w 0xdc0de874903e2 0x7c63448ab50a66 0x7c60f88a7d1001 0x2004299c6491359))) (q (w 0x1a7c0f88dcd0d13 0x36a44a341f18c4e 0x1a344008585002a 0x2f4250820a8e77) (w 0x1a3426585f70c5e 0x1a6c0f8864706ba 0x1a246e686270e76 0x105c8010e2a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(1,2941257),(2,1121528264113987696),(4,14942159955973048942596),(5,140754468692181),(6,2039994),(7,1153058409979240617),(8,136903896236219),(9,8892375605648972603550),(10,136904634491092),(11,119857237680279),(12,981891931754954907),(14,136905305038960),(15,3136315827835799674905),(20,1720437187243892823),(21,1121514518876848308),(22,117658147291287),(23,8892402627248079167657),(24,1661890392088027209),(29,1121523314298626201),(30,63475763690716433900347540),(31,8671010170415783207082),(32,16980582641),(35,145140366901257),(36,145140367032329),(38,11275534473),(39,13423018121),(40,13423149193),(45,15089778950057228369924),(46,1153060608600088757),(47,139104396075221),(48,616564265785075222772851482792),(49,1540287703517159497),(50,25502392365),(54,13691617436),(56,222656339247110),(57,126457461932231),(58,9187446938639141339288),(59,14315182367881767813124),(60,136904701305001),(61,93090940984534540164177970),(62,8560329699925943459993),(66,16107577515),(71,1711436583582212125),(72,623985860247779603681343668306),(73,1711436585126027349),(74,10921215647701876940825),(75,13020446739),(80,64079857656638373778096279),(81,106663500800149),(82,116011497177237),(83,106663500800151),(84,1017931175744962711),(85,1121509569195221150),(86,7748506298356499398804),(89,1387141674135920659),(92,11363757328497979400217),(96,10182836931263069331474),(97,762654483180670908251236433944),(98,873797844385079445),(99,959373384130699413),(100,959373384130732181),(101,959373385405841557),(102,14021128846213328314451),(106,923336890731659413),(107,116558635663509),(108,9187446938639141363892),(109,954862087519273109),(112,102765483884260872266743845),(113,4665486587439456399459201750073493),(114,873787398823288983),(115,7018530795329408935213364194852890),(116,8560329699925943459990),(118,118211795853460),(120,108207494895616089901555752),(121,968380583385489559),(122,968380584794800279),(124,819744752983539863),(125,963859941059395735),(126,828746453202690069),(127,1153060608600088763),(130,72544183298066368863518886),(131,8855405546412485181637),(133,8892402629445491703964),(134,31606021167544139204145519899826778643484100395014),(136,1044962122311262411),(137,117112082702493),(139,1139539913106489517),(141,136904768741597),(144,623994323835321550506260545644),(145,75263491484806059574755481),(149,1049463521573142727),(151,129758010237125),(152,873801142919995547),(154,873801142920011931),(155,1044962122311000235),(157,986394983572717723),(158,8892402629447102455981),(159,14295916706),(163,7017946483096951631759786144563206),(165,21475328017),(166,130869614444426742494085140),(167,1058448727709327517),(168,594275904210652220758072426608),(171,66499000698574775524999317),(172,76171182108824794016841852),(173,14056842373115293614106),(175,139104932552885),(176,122060220686486),(178,8670969634721742938274),(180,1153042464845824152),(185,224855362502662),(190,88521290514584),(191,3357690272465387986952),(192,61151708623732728287013357033615392772),(199,139104932937947),(200,563010432869826620),(202,1053948977983275167),(208,534975057619179537808024170889405196713988),(212,1541591888941272553707278082113540),(215,71032952232065437472768158),(217,1121523314298642585),(218,94569275629730),(219,1153060607123562683),(220,98967590600869),(223,161630893957154),(224,161635054706722),(225,1711436583985127477),(235,819750800968704162),(236,1035923583082487970),(237,963873136004235415),(239,255037713608587094362423345156),(240,169328347815956),(241,831994842449396930543895257113),(243,1333094629511577608),(247,614090803816416128958354473145),(248,9187532459746953715785),(249,1080992567657357396),(250,1049463522445557957),(252,1477298338944311313),(253,101716705083529),(261,75264266230043302863675465),(262,136904768741585),(263,127008291610825),(264,1121499123700572329),(265,1612345298024783945),(267,1121516718034165913),(268,1058459173606678686),(271,8781708641010212880551),(272,1053937981793280162),(273,954852741670437013),(274,163830521225250),(276,15532721522143297708073),(277,8892402600856377442473),(278,1486240109874995269),(279,229253879078947),(281,68727060471849),(282,8523418180336443785364),(283,12550774938),(287,959367338091905177),(290,633897843780827361962332954776),(291,8892389092256921264297),(292,846779546162528424),(293,114857251004304199485587496),(294,1040453574143393999),(297,9187518998432269639832),(298,1121516717967073449),(299,2271894825910444076191761731551238),(302,210014304919631),(305,97318457409704),(306,9482747978302466097320),(307,1720507014755827806),(310,1787957642791239698),(312,1032479775643851669708254265348),(316,4612100382582012002324),(317,1387155418031357971),(319,7527113854721228750996),(320,7859258835238416490677),(326,6936804533563641110676),(330,121510666264775),(331,7708226849426919171975544178589804),(346,138555110015085),(353,970644126849359521332597170201),(354,8458019846062468561463897093095428),(365,16980517045),(366,8670929096825860694165),(367,72544183298066368863781062),(368,1720437186975457367),(370,8389533799),(371,3505286745255512768518),(372,25636249679),(373,15385634022645479022690),(374,573054283329604450542084096791372957351942),(377,126034132625999394608021571),(379,139104932765848),(380,3434430468044277622330140341959922854433701892),(382,963883583579685063),(383,70126220951341723637317798),(384,1135009922515419285),(386,348489191548211871577242687200860810068124),(389,136901480063015),(391,7971157823259966379557825250639876),(393,208915598581789),(397,1612349146651091011),(398,136904902926505),(402,112163609419970),(403,100617461948569),(404,14698586308),(405,9335043405377388781716),(407,1720571877149917263),(409,4058707082415333564489),(414,12027664488512367419458),(415,12027736546106405347394),(416,13209003790334295916614),(421,67103316047930951925514398),(425,963883583378350274),(426,1035941177416278210),(427,1040445327000658083),(428,594271671346753880898440675381),(429,138552223965364),(436,1040448626005287061),(437,1067474619869798548),(439,127005942538415),(442,7932924209944061034649),(449,1486237360290619461),(452,574473699359187614264108327065),(454,162739801882641),(457,932356736383549611),(461,574474001110883039772300050585),(465,129207784612002),(467,6652907672143294846630821909102598),(468,61151384105179070044943191091162873862),(470,70124486763725866201800840),(472,15533275520425351880754),(474,1042375135155454510495603130421),(477,9445813951709476094112),(478,1153060607593390240),(481,1121499673590669460),(482,100616656674966),(484,7768472397363775633364575540346884),(486,8523364145387386683542),(487,1441220603456757785),(489,28714755425640524718145542),(493,1657386792527847503),(494,8855405546412485214408),(495,264946674236677396476410773508),(496,136905304703000),(500,122608902586519),(501,8818588616709818097800),(502,75264192600716640524058825),(503,8781690621113876734121),(507,1513254010252525640),(508,1513271052884099148),(510,351293966618083344),(511,732936674438918812051645431833),(515,129208120172757),(518,1080978823360118984),(527,14647124667723489001476),(528,103366643785891),(531,999917328266616994),(532,127558852731075),(535,1153060609539662011),(536,9335133493865227919517),(537,563009330606391332),(538,981902380739748003),(540,968382784556253333),(541,8523413693780588830883),(542,121509458256066),(550,136352864313413),(556,229253677752355),(557,111227816989079286699622452),(563,139104932815035),(564,616564265785021177927317250216),(565,7932991760090046677142),(571,15168348322),(576,7870456373679777930733653311225860),(577,188030850342919),(578,563012083009699888),(579,136904768413849),(580,1657386792662163501),(582,3615953696699328118806),(583,8892375605648435757214),(598,230284051237417362433687814148),(599,7708226811039650114531746854019076),(607,1711436585461522509),(608,911225422852347127172663181384),(612,139104932946101),(613,1053925884077907992),(614,1121523313090666659),(615,127008827957397),(621,841850007206675450817648435240),(627,75264155626141707432009881),(628,75264155626139508274430105),(630,70730056464659653896028246),(633,131956831862909),(634,65305546098163960627262069445190795268),(636,1121495824360300692),(639,16712081577),(648,136353670561861),(649,1612349146650714147),(656,136905372377241),(664,199019188805706),(665,136905372393653),(666,1053952272356974664),(668,115460939186895265759281303),(669,9187437914944326279304),(671,563012082405703748),(675,8892402627246200119465),(676,563009331613106212),(687,1711499812279394396),(688,119861130461267),(690,102761830983068566870712357),(695,7343049350197241128486661276581930),(698,14094924879192491122791),(699,8670992154369147363515),(700,13208985781440727531558),(709,103372344879857745714143314),(711,195720251088973),(712,990909029768831124),(718,77682819084254640201965721),(719,75264155635163201545887912),(722,140754200354985),(727,1121523315238166681),(728,1153058409308160169),(729,138554573168874),(730,1071985919098577066),(732,140754468823227),(733,138554573168797),(735,1711436585126027341),(739,139104932954299),(740,1612347497383649359),(745,132507192090782),(748,132507192058014),(751,23576488691421817438519300),(752,13355951675504417628234),(753,4612100397427566485529),(754,1040449724912754841),(763,69521167687169557600305304),(765,1139539913106489500),(767,8597223194671573516441),(768,13134590733973237112873),(773,8486470664937690144918),(778,136904701190297),(783,1135039062929375304),(795,139104932913353),(796,954873082366435352),(801,8781708643209840279710),(803,1053959968938369110),(805,118211594150038),(806,14351864145614343290884),(807,3984938119419493122068),(808,14499438098204019703812),(809,1769969080590188548),(810,14647012050793696116740),(811,1603418372716699653),(812,14794631044877875544068),(813,13208364209366475923529),(814,9445854494549872115864),(815,1080990364607684632),(816,9187518998432739565704),(817,999920077515235481),(818,3547457),(819,1607835650345312324),(821,3252489),(822,3318025),(823,14315015698961427202052),(824,14499483139698522718212),(825,14610163604140780027908),(826,129660688624812113319378964),(827,14942204997467551956996),(828,486442641329258546),(829,213860246224902),(830,23576857585758250599497732),(831,217708536922118),(832,8560329699926816112809),(833,231453774987314),(834,1135017065582338117),(836,9187532491637623070829),(837,3615985224646304251954),(838,128658363621485),(839,3449113),(840,495455339551440964),(841,3514649),(842,1040449725584040086),(843,102767992727026588422127636),(844,3219739),(845,1135035763588440154),(846,3514715),(847,138554170065005),(848,208915598319661),(850,3252519),(854,3449129),(855,10920981438528873594905),(857,3547433),(858,3186987),(859,3219755),(862,3383643),(864,140754199945369),(865,3449141),(866,1062978720179380399),(868,3547445),(869,136903896236214),(870,176480005750844),(873,1544785255562125380),(874,3416411),(875,229254751731762),(876,14967038126),(877,3219781),(878,3187015),(880,3252551),(881,115460939128325923769376855),(884,3449161),(885,3481929),(886,3383639),(888,1135039061854838870),(889,3219787),(890,1042379669033146972872030986309),(897,3468402264857574424596),(898,3449173),(900,27808430103906765209223188),(901,563009331076177956),(902,878300893853974677),(904,33618507345082014392128646118652497595288913051652),(906,136905372393625),(907,15168397525),(908,64382458059931005006037128),(909,849282484215757500041359171666),(910,1153043564357468312),(911,8458710619325911969043671624581126),(912,70126220951346671708127383),(913,15772377283),(914,187475121897525),(916,3416421),(917,1657386792527724585),(918,126455917600820),(921,4612100382582012002340),(923,9187437914944057819272),(924,463924643997802569),(927,3383659),(928,3416427),(930,3481963),(931,72542338389438828110987400),(934,3137905),(937,101167216762901),(939,227055728476210),(940,169328347734036),(942,626468994619286449688080244892),(944,9335124487216131694765),(945,139102516822164),(946,107603253139523694431625269),(947,959353042561581192),(949,13825851550),(950,508963388849315913),(956,59152836567704570843141095777907113990),(960,60479247147030),(962,3449175),(963,1085478024403820697),(964,1121524962491711528),(965,56630687973455),(966,188186834760201105790816354310),(967,878301993499820183),(969,195721459228708),(972,1121528814205739183),(974,210014103625815),(976,471007627008856278586529315982458499497990),(978,3136315827835799674900),(980,16980582632),(981,563012083009699932),(982,1139541013624758459),(984,136904701452472),(986,139104127639708),(988,8670956120073295003800),(990,8781708649255677542556),(992,1711436585058869325),(994,828761848514101396),(996,1121498024120844312),(998,76171182144862937689981130),(1000,13135135722857147572297),(1002,4612172440176049930260),(1008,1720492717614415963),(1012,33249260510084283572592713),(1014,7859249834636969795720),(1016,981901278274281512),(1018,15772328131),(1020,15772303523),(1022,139103053766828),(1024,131957099831405),(1026,8892402629444485013660),(1030,2988714853099810979846),(1032,118209782390937),(1034,7822248249101296885912),(1036,227054990278735),(1038,101167352062115),(1039,9187537010080792092840),(1040,11363757346091306352665),(1041,68726724927529),(1043,9298275966336650412092),(1045,128105386942614),(1047,8781713157805590405283),(1049,120410818715801),(1051,1139540462862295221),(1121,1085496718383702182),(1142,1135026961187070039),(1144,968389381894627481),(1146,3449191),(1147,1058439382061842595),(1148,187475122028636),(1149,215509513666566),(1150,23576488605835282576621572),(1151,1040453574143393993),(1152,208915598770229),(1153,208915598811189),(1154,77379738957519255370219672),(1155,34156213174254881468973126),(1156,195724143591522),(1158,1135039062929490006),(1159,3449189),(1160,1085496718316200105),(1161,136355548881003),(1162,132507057873052),(1163,16980353196),(1164,3615971712746970824724),(1166,15772475602),(1167,3800452668132514504777),(1168,3481957),(1169,3984938122718229372978),(1170,11476992165),(1171,1896066026362781716),(1172,3481959),(1173,140754468577483),(1174,139103053717676),(1175,1035952722691031239),(1176,563010433741979690),(1177,563010433742094389),(1178,56826302738912110654931017),(1179,1630365194897940522),(1180,1071985917487964323),(1181,122060220833942),(1182,120960709206164),(1183,195720318345252),(1184,1603335349118509092),(1185,3383655),(1186,1071985919501590726),(1187,16712081640),(1188,16712081639),(1189,1121496924677259414),(1190,1040449725718405270),(1194,3514697),(1195,229254751617060),(1196,2695465),(1197,195719982514212),(1199,3023129),(1200,3383679),(1202,14698569890),(1203,136904768397481),(1204,3416405),(1205,122060220833990),(1207,2924885),(1210,3514709),(1211,99517682000020),(1212,1044962122310475815),(1213,6973698017312745242760),(1214,1153058407294885893),(1215,3416445),(1216,990909030104408259),(1217,131407411994782),(1218,3481897),(1219,136901480063126),(1220,12544177830023884349465),(1221,9445818464107209810096),(1222,999920077515251863),(1223,8375781180101166047413),(1224,1035947775424774239),(1225,139100771754138),(1226,187473309761572),(1228,4612194975768654815305),(1229,136902688022697),(1230,990909030104408265),(1231,1040453574143320214),(1232,140754200436937),(1234,1607825203843858440),(1236,3416373),(1237,911225422852347127722418962480),(1238,140754199961781),(1240,140754200436967),(1242,8781695141208057897161),(1243,8781695141208057634985),(1244,196820165517350),(1245,196819494158374),(1246,196819964190790),(1247,196820165517382),(1248,3121493),(1249,3121461),(1250,231452701007907),(1252,9298240005718681542869),(1254,62129588387908),(1256,8560329698827103183043),(1257,136904768413877),(1258,208915598811228),(1259,118211393167510),(1260,7932928714643200041113),(1261,1058449279075770522),(1262,13135613054937746448420),(1263,71939646596776409353797790),(1265,77380144830941916288123055),(1266,129205166956698),(1267,3137895),(1268,563009333156814868),(1269,959366237774971033),(1270,8892402629447102578844),(1271,1135039055815106663),(1272,14228742341),(1273,3984960641266122113097),(1274,196271215050844),(1275,69521610449567970552824008),(1276,208915598639157),(1277,1715922041267961876),(1279,31133455840301347552960550),(1280,1603340847549161545),(1281,12544200349122673680409),(1282,127005875314838),(1284,58830785069094),(1285,196819762864166),(1286,7822248250201748045976),(1287,954862088324022309),(1288,74962256307222364193259588),(1289,208915598762044),(1290,462799306858620840592785710223284575977476),(1292,1603350193397932105),(1293,1121499673590669476),(1294,1459212463790161989),(1295,14430134434),(1298,3984938119419493163028),(1299,188022595969094),(1300,1603350193397997645),(1301,140754468692156),(1302,1044962120432017571),(1303,1071983718196240547),(1304,136905372541112),(1305,8670938091930017767592),(1307,9445854494003337691289),(1308,210014305083486),(1309,119861130215519),(1310,1531274456680013892),(1311,8892393620597372223599),(1312,1531274456545771593),(1313,1657386792662171689),(1314,4612194975768520573001),(1315,810737553594581141),(1316,1603340847884443689),(1317,1333127614860410888),(1318,846779546632364200),(1319,71939757254718455763452074),(1320,1387141674136051732),(1322,25569378398),(1323,15705358435),(1324,1058464124093563067),(1325,7822248249101095469207),(1326,130857655820451),(1327,968374537346662553),(1330,1121523314298642601),(1331,1724940787072729168),(1333,1040453574143418569),(1334,195726291542114),(1335,37782916783066031587999818),(1336,33249260510085932840009801),(1337,155032951627794),(1338,508954592152248393),(1339,139104932520089),(1341,1612349146651091017),(1342,136905372393641),(1343,3481969),(1344,508963389050601522),(1345,32644613074284487991795737),(1346,8781695141208057520291),(1347,33249408106556520653201430),(1348,1531274456545697812),(1349,1896052830545289252),(1350,846777347407585433),(1351,1657393389933281360),(1352,15168364757),(1353,3615976216347537907748),(1354,1531274456948449353),(1357,1153058409979224233),(1358,8670987632074533601391),(1359,112712626946228),(1360,999917329072120009),(1363,1035920281661481000),(1364,128657827389637),(1365,131957302050973),(1366,127005875265686),(1367,127005942538409),(1368,4612194985665668546608),(1369,196819964190758),(1371,563012083210747952),(1372,905331286368460871),(1373,1630397080936497259),(1375,129205234262179),(1376,210013902397534),(1380,810710062716510249),(1381,195720318378052),(1383,1067481766225600674),(1384,8781713157805590569165),(1388,981901273375367252),(1389,8560329699926614810820),(1390,8892375589155761365145),(1391,15385080012813586153514),(1393,119861130215507),(1394,579420623739227657459282935914),(1395,1035947775290556499),(1396,62129588174889),(1397,9445872493556225515707),(1399,279798025736104218375938424836),(1400,7822369847941442863256),(1401,8892402627248079315142),(1402,115763945468106458602471492),(1408,23891640325),(1409,1044957722989633672),(1411,1531273906789957709),(1412,140754199961753),(1413,140754200355017),(1414,12349530135),(1416,7707625160090007807352810932060164),(1417,1657386792661942313),(1418,10921796606004816060424),(1419,118209849516185),(1421,8376890210369199483113970046386180),(1422,999917328870596761),(1423,13577312604388932247593),(1424,8485961683954439651356),(1425,14351949740946371952644),(1426,1607814207385141268),(1428,138554572718183),(1429,12101424440460393652249),(1431,1387155418031472669),(1432,1657386792662163497),(1434,1603340846676647972),(1435,16644915299),(1436,162730472669201),(1439,14499523693536048365572),(1440,107603696140611235883851812),(1441,8892402627248079429833),(1442,1085494518957334697),(1443,1261054626854281224),(1444,1080992565509873716),(1445,1121528811856781465),(1446,139104932520117),(1448,1603350194001715241),(1449,136355147202671),(1450,196271215050812),(1451,9298122893429356421191),(1454,98966449619093),(1456,8781690634857772146863),(1458,12101392913613734617113),(1460,128106796474565),(1461,1540282755446382662),(1462,1540282755446284355),(1463,120960709206212),(1464,1531274456948449348),(1466,66498779337643690846019736),(1467,13624737989),(1468,990909030104391880),(1471,136904701288617),(1472,13134590733973505613865),(1473,4169459615997909966889),(1474,1878059875398467634),(1475,140754468643004),(1476,139102651064468),(1477,16980517051),(1478,1603343596932210761),(1479,202317723713553),(1480,3800443657084633423922),(1481,8633832893362184159272),(1483,1747441190875791432),(1484,1720503715951943774),(1485,8523323606392395554974),(1486,117661368910023),(1487,1896077572711030825),(1488,1724940786870951977),(1489,14698586260),(1490,112163609436357),(1491,8597151129380618559636),(1494,3615944689499939160084),(1496,1657393389933035568),(1497,202318529044497),(1498,1715918192775864340),(1499,810733705035440277),(1500,12765570287955625025562),(1501,210014103625807),(1502,180333329285137),(1503,1035950523265114309),(1506,210013633863759),(1508,8539203950212026318532644777803780),(1509,139104932954332),(1510,136901480063142),(1512,100065961246871),(1513,27808430166957159992410132),(1514,127247928773387091155140661),(1515,118211795779677),(1516,1896084169847906345),(1517,163830185680935),(1519,1067456478330593434),(1523,136904768299161),(1524,1067465274222354596),(1525,112162871140533),(1526,918837140670292132),(1527,31133049908319793159733252),(1528,1062978718233223331),(1531,31133455808773400576704534),(1532,959370087072440473),(1534,954870333856481429),(1535,594281949503896141943630708818),(1536,1724175665335251888982071854546948),(1543,1630365194897940554),(1544,1333127614860410916),(1545,140754199847065),(1546,1751954682080706564),(1547,72544035498875514843267132),(1549,88521156264087),(1550,139100771754154),(1551,1751961285123244038),(1555,136904701313193),(1559,129205167055002),(1561,1531292598890307604),(1562,1711436583985127484),(1563,1139513522209980564),(1565,60453006158586371015090258),(1566,101561870416186148748034056),(1567,1044948926493917320),(1568,8486326528306989777046),(1569,4612194985665668489257),(1571,990909030104211609),(1574,1531292598890307652),(1576,188022595969046),(1577,195717969240100),(1578,115462412763333),(1581,227056735150159),(1583,196271215050805),(1584,124808261599429),(1586,999917328870596767),(1587,131405465313438),(1588,124808798503109),(1590,8560244123836442230920),(1594,101167352111273),(1595,140751247286432),(1596,195720318345284),(1598,120410818912409),(1601,1135039062929473620),(1602,4058770141606545268804),(1605,1071985919098437707),(1608,563010433742258268),(1609,8781695141208057634991),(1611,13208868674104908931175),(1612,1896066026765459524),(1613,97318457401512),(1614,1135039062929211444),(1616,1153058409979125913),(1617,1085489570752569504),(1618,12765709898993914953754),(1619,842274297536159913),(1620,88521290481813),(1622,119860459299015),(1624,14832804012),(1625,819742003801809045),(1626,67103315908305618373640341),(1627,136904768397465),(1631,16712081609),(1634,118209782292633),(1636,968391031027835033),(1639,1085494517682479270),(1641,120960574455877),(1644,139101912670395),(1645,959370086870974621),(1647,1603343596663513133),(1648,846777897163497635),(1651,136902688039081),(1652,139103993028781),(1653,70729982677683359057821780),(1654,1080994218401947820),(1655,1720504262822486110),(1656,1040432681274646678),(1657,136902687924377),(1658,117112082628756),(1659,71939646596776409353871518),(1660,92370051023005),(1663,100617462079657),(1664,571995401465880107155968999574),(1665,8523364145386782736542),(1666,127005875413161),(1667,1076489519061254295),(1669,8523418197381021769911),(1673,1157547714076623044),(1674,100617059377302),(1675,508967238213476393),(1679,999916228553654358),(1680,12544767872495180750916),(1681,1724979824500383851),(1682,9298194960917522522197),(1683,102815747006615),(1684,56826302738914859434000457),(1685,1135006073419169829),(1686,1135039055815106667),(1687,1139540462862434491),(1688,4169450608248899756111),(1690,15503868067),(1692,873798943896707223),(1694,1121499673456353444),(1695,1121499673456353443),(1696,136903627563161),(1701,138554573144173),(1702,3137899),(1705,138555110064358),(1706,102816216891560),(1709,1135037410910306460),(1713,13208949749344904282150),(1714,64079857665652720126951576),(1717,103915929796773),(1725,846777347407642777),(1727,824258248953856148),(1728,136351522463805),(1729,1135024768069632083),(1732,10805797016),(1734,1878102211830980715),(1737,196819494387719),(1739,131957100691567),(1742,1058458075168858268),(1745,1720507014756221022),(1748,129758010237141),(1749,8670938104025115451543),(1750,8670938104025383977143),(1751,71939794188743397875146910),(1752,954866487646158997),(1754,846777897163530409),(1758,106663500767381),(1760,76171182126818298717765742),(1761,846777347407683748),(1762,990909030104015001),(1763,1716000116325138526),(1765,968387181864665239),(1770,100616455266453),(1771,136905372278937),(1772,927842140230459543),(1775,69521425950597087592202390),(1777,563012083210747945),(1781,68726389317673),(1783,1612345298024849487),(1785,8633553650942625546268),(1786,8518921544236074624310700983500804),(1787,1053968770869878868),(1789,138554573111478),(1795,75264487744103924450525337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472821 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a420483bf02d1 0x1924317cc55077f 0xd7406c820b1002 0x1cee34481f10c8e) (w 0x1cec58e8bbf11e1 0x1a34344820b01b2 0x1a7c0f8864706ba 0xa745fc40d98c4e)) (q (w 0x189c06c82b483e3 0x82e2728c6481b3 0x47a323c4e31541 0xde417a80c51a72) (w 0x12c1d6840b15ba 0x7ec1f585e6823f 0x1e64312860d0c06 0x1a342c286490816))) (q (q (w 0x200431382b50aae 0x7ee08080d90a6a 0x7ec2658b4b0d3d 0x200406c8535056a) (w 0x208c43440d98c4e 0x364650812310a6 0x1f220fdc6490e2a 0xab415588531046)) (q (w 0x7ec51883ad8202 0x22120fdc0d90e2a 0x1f5c40785e904ae 0xc245eb42579112) (w 0x1ca44bf85230c52 0x1cd43bd857487d7 0x155c440825707d6 0x2224284883d128e)))) (q (q (q (w 0x36427f88531292 0x282a0fdc88b03f6 0x95e6c687350616 0x132e521874d0f39) (w 0xd5c3b58d271559 0x1b1409f8bf1043a 0x2b2a29ac5150c32 0xc5c2c68d2112de)) (q (w 0x29467c8bfc8bcf 0x29630c87c515e2 0x336422a81190779 0xef637d83f88233) (w 0x741d685971121 0x22443d48623090e 0x21a21d6c7a9090e 0x7444888530466))) (q (q (w 0x180e1d685630b5e 0x82c58e84e30155 0x180c2a9802b1bf6 0x17fc30c40ab875a) (w 0xeb40558645146e 0x27641ba402b8056 0x191415585631bf6 0x2ae0158cb70d82)) (q (w 0x145430c8a5d143d 0x214c3e88a430b7a 0x1dc44878a7f1102 0xdd62cb86290ede) (w 0x441ba84a1110d 0x154c006801d1106 0x2ac2d7802b196e 0x191405585af1122))))) (q (q (q (q (w 0x25aa055c02b0d82 0x332427784c316d2 0x32dc0558423188e 0x13ea015c02b0d82) (w 0x108c089893b1836 0x138c09586188157 0x2da426183b90156 0x2a42055c4230056)) (q (w 0x44c65a80810256 0x7141a5412b8846 0xdd66da897b0392 0x82c1ba83690ac5) (w 0x11442258cb10256 0x13c30d80ab1a26 0x32a055c4230056 0xc94228812b9a6a))) (q (q (w 0xdd621484230986 0x10a41ba812b1279 0x28ca095c0ab0846 0x4ac6fd437597d6) (w 0x2ae32280ab13a6 0x274c67f836f0ac5 0x1dac49e8cb3053e 0x11cc27184e509de)) (q (w 0x108c01580ab08de 0x1e3c19284508157 0x11bc23984e51966 0x14dc30c412b8846) (w 0x130c2b1812b075b 0x188412289ad0552 0x108c01580ab0c3a 0xac1d685f68157)))) (q (q (q (w 0x91630e80ab0846 0xac12283ad01c5 0x2e9a071c61d0846 0x11b414c42458846) (w 0x32a41a8853d0776 0x38c151820b0ac6 0x1874211802b048a 0x31dc1ee40e38c42)) (q (w 0x2dbc49e8ca90a06 0x291c21c42a98056 0x2bd429c43518e1a 0xc246308b610bba) (w 0x131c262835108a2 0xa3c2b182a90986 0x1884055802b0546 0x138c3b584730c3a))) (q (q (w 0x108c071846f09ca 0x4ac65980ec851f 0x11bc23984e5051e 0x38e211802b01c6) (w 0x217a076c2bb0019 0x3152095c2e50466 0x2dbc211835100d2 0xa3e01580ab127a)) (q (w 0xabc31185371521 0x182c211864b079a 0xc940348a471b7a 0xbd449e802b0156) (w 0x3b2154cb6f051e 0x154c0e58201010a 0x182c3258d030552 0x3541ad8a471b7a)))))) (q (q (q (q (q (w 0xa3c17a832500d2 0x13c5b7893d16ba 0x38c32284230056 0x2e9422840858156) (w 0x131c49d896b176e 0x38c04284ef0986 0x216211802b0156 0x181a06ac4a11489)) (q (w 0x99a071c1371936 0x3b626a887f19de 0x26da09bc7170021 0x279c4dc42678aaa) (w 0x2d74180428f85c2 0x189c15dcba30553 0xeb6008826f003a 0x9bc313801d0551))) (q (q (w 0x51c1c086508773 0x13543ce85cb11f6 0x103c21189c51192 0x258441687bb0fee) (w 0xee400643bb8d7a 0x148c18483bb08a2 0x1da448786c30166 0xf8406c8a130ede)) (q (w 0xbda1dcc8e10a12 0xeb444f43bb803a 0xeec47483b911a6 0x19ec60f8bba875b) (w 0xeee18885268773 0xf7605782c10785 0x1e3a21cc3171595 0x10b4237847309ca)))) (q (q (q (w 0x11b632285b8885b 0x59409d85770931 0x59621286190ff2 0x237a29bc0cf08a9) (w 0x1c8c0b2453993de 0x95e14f825682cb 0x365a29ecda90c45 0x21446345778aa2)) (q (w 0xd7c45d8a270b73 0x11fa1afc8ad062e 0x1bdc3298385024e 0x1fcc6f9817311f6) (w 0x142c30788290f6e 0x11fc2538df288ff 0xd7c291852b0346 0x29fc35e872b07ea))) (q (q (w 0x1dc43b4890f0f0a 0xd7e47088ad0ede 0x19425384a51be5 0x23442e2835f0c52) (w 0x352c47088e510c2 0x15dc2a985c106bf 0x129433e43f59b2e 0x1fdc3148065094e)) (q (w 0x19d223fc82d0f76 0x129c0ba81270162 0x19fc33786550596 0xee40ce81a3061a) (w 0x25843c98acb1432 0x1dbc3b48773121e 0x218c46985cb08fe 0x1eec41683e1115e))))) (q (q (q (q (w 0x14246a583f50fee 0x365c2bb855306be 0x154c2bb835f1a5a 0x4400640b19b2e) (w 0x2c42d98da9024f 0x2b9453b888a8163 0x15442a980b10b82 0x5420cec26f1b2e)) (q (w 0x15442a9819d003a 0xd620a8c26f1b2e 0xac0a8419d803a 0x2184456801f1092) (w 0x15440f9819d0b82 0x320a8cd970aa6 0xd7e5a4819d82be 0x1ca44b480e10a4d))) (q (q (w 0x2c40a8835e81c3 0x234c2e088d082a3 0x170404288c886bf 0x7cc20c8d970aa2) (w 0x2c40c7835f0826 0x104c20c81f30b72 0x63c1af8d970aa2 0x46417b43b98162)) (q (w 0x188426281b7170e 0x2c400681198c8a 0x11ca058c3b902a2 0x2c430e415181ea) (w 0xbde14f888a836f 0x289a0dbc645036d 0x146406543b9865a 0xbdc31143f58a2e)))) (q (q (q (w 0x2d2217bc0b10b82 0x6dc47282f70466 0x2c431187890b82 0xb1c1d642f78b82) (w 0x274c44643ad85ee 0xeb45a480b18162 0x1c6c62843ad85ee 0xbdc058447f8942)) (q (w 0x12844fd8c348163 0x227c008835f0826 0x2c45a480bd058e 0xeb40f982f707c2) (w 0x2c40db88e88163 0x256452541b785ee 0xd7e21e845085ef 0x146428b80cb0469))) (q (q (w 0xeb614f84cd08ee 0x23f221ec6d316d5 0x1fc275452b81be 0x2c00a44eb8106) (w 0x15de26a81908017 0xd6c15b45b98942 0x16041f383988bff 0x2a7455b43e78afa)) (q (w 0x276a301c2c105a6 0x18361d1821d0f7a 0x29614f84cd0149 0x4fc10e85ff07cd) (w 0x256a266c6190fea 0xf7461945ff934a 0x43c30543dd986a 0x15f2087cb6f127a))))))) (q (q (q (q (q (q (w 0xa0451940e381c6 0x108c1f642818846 0xbe454543ed8aa2 0x168c13582690d86) (w 0x27e441187330ede 0x186217cc1a5058e 0x2b6445a460b92ca 0x22f43d588ba8c1f)) (q (w 0x273437a877c8c97 0x111404c86528ceb 0xc441c246898a7e 0x23ec37986890742) (w 0x1dbc38286410b8a 0x165c314876912c2 0x1da435e83a188fa 0x3494314468d94de))) (q (q (w 0x235a34fc2e50b2e 0x24344c884d505ca 0x204440a8bcc8da7 0x224437ac29f084e) (w 0x329457386888e1b 0x1be41fb8319073e 0x1af4395867b11f6 0x1dc43b4870514fe)) (q (w 0x135c2cb869f0ede 0x233c3d988250fde 0x1c341728d2510be 0x320c00a835d0da6) (w 0x27d4514468989a6 0x1bd4446470d8b42 0x234c46d84d50de2 0x1a2600a84d30d12)))) (q (q (q (w 0x37ec47a830b1565 0xc2e46d86410efa 0x223414f8b0d08fd 0x236c28388e9121a) (w 0x320c00a88d30826 0x249430b87bc88ff 0x305c14f8a0d103e 0x11fc51982c105a6)) (q (w 0x3418585bd036e 0x7446988e90942 0x1a7a185cc83002a 0x20943f785970d1a) (w 0x2b9c69288cf0f66 0x320c2e085390b86 0x17c42cc880c88ff 0x219c1a0825b1486))) (q (q (w 0x29fc34f87ff106a 0x1dec3bf88f512fe 0xc2c23f86410efa 0xd7400a8c830d12) (w 0x29fc2cb82968617 0xa5e3bd877f12fe 0xa5c1a0ca3b0c81 0x15444e98891024e)) (q (w 0xa5e185803b04a6 0x75c1bd821b007d 0x1284076887f14de 0x221c2cb851509aa) (w 0x12ba076c5150a86 0x165c049824b0f5e 0x1dec3bf897f14fe 0x220c2b0888501da))))) (q (q (q (q (w 0x15444e9835d1122 0x16f4185803b04a6 0x3b614b85c5036e 0x122c1bc84f702e1) (w 0x87c0d789f10922 0x182c30c80a903a2 0x14542a180ed0022 0x2c2c14b85bd036e)) (q (w 0x94c026855113a6 0x274c446830b0076 0xf9a01dc30b0aa2 0x82a054c01b0a3a) (w 0x376414940ed943e 0x3b43b5417186de 0x3bc14c8aad03aa 0xf441eb847a81db))) (q (q (w 0x1ac03384d0835f 0x1fec3df88fc83a3 0x92e07a80ac83af 0x18ac0cc82c11a79) (w 0x94e39387690a4a 0xa5e0368cb11339 0x18a416585a10ced 0x129433b430b8c5a)) (q (w 0xcf2185c30b094e 0x144c0de89bb07b2 0x235c51388cc837b 0xf9e07b8d0687af) (w 0x203a23fc95f0211 0x172245c831179a 0x2ec441a44918c8a 0x2ef418b881b0922)))) (q (q (q (w 0x1ac435689550ea2 0x23424581bb03d2 0x152c416808b010e 0x122e4188551102e) (w 0x2ecc41a846d1025 0x122c1c686ad0ea2 0x20c42a5882d03ba 0x124602088308917)) (q (w 0x12be5c7897903d1 0x15042bd87fd0529 0x16142de87610c7a 0x17cc5c788130582) (w 0x1ab436887510296 0x22c046838d130a 0x1244416851503ba 0x29fc25742958916))) (q (q (w 0x21c36786d10d5a 0x124624585150116 0xa5641884c90529 0x694045808703c9) (w 0x2614368814a83cb 0x230c0dd81e5058e 0x202c14a88350916 0x165c5ec875083cb)) (q (w 0x20d440581e5105a 0x20b42cb85f3052a 0x20d4045808d03ca 0x121c6d841e5852a) (w 0x2afc40783a30786 0x12440a582c11026 0x2524416848b0a2a 0x17c20f2c83103ca)))))) (q (q (q (q (q (w 0x206c41681b70062 0x1ec40688949102e 0x37cc045808d0556 0x154037805700a6) (w 0x17ba018c1e51062 0x22c04682958b0e 0x21c044847e8787 0xc60188803015e)) (q (w 0x37cc2f481b70785 0x154037805700a6 0xf0c4a4882c8787 0x20c40f2803108ff) (w 0x1b4453f847e8063 0xc414582c10296 0x52a018c1e51062 0x1d4223fc2c70d9a))) (q (q (w 0x163423f448b973e 0x1bc02b80531be6 0x794018880b00aa 0x37cc24583c288ff) (w 0x154037805700a6 0x20b40f280311016 0x20c423f88350082 0x20b40db82948063)) (q (w 0x1d443c988350082 0x2ce435586ad0e52 0x14c6f9808b011a 0x66402a806f00ae) (w 0xc641881e50062 0xe32046c31f0895 0xb1c0a586cf0d5a 0x7e20f2c1dd04de)))) (q (q (q (w 0x40c4018a3114be 0x252c14480dd015e 0x6640dd880f053e 0x21c0448b3903d2) (w 0x15c0188b210116 0x202c02a806f00a6 0x1b3c37486ad0d1e 0x93c15b408783ca)) (q (w 0x286c5e6818b03b2 0x52c1608813101e 0x202c01881dd010e 0xb94590408783ca) (w 0x1bc02980570062 0x21e043882d00aa 0x6ec4078bcd0719 0x23d435681dd1372))) (q (q (w 0x20b42e18b8f0ea2 0x2c8404388350082 0x1bc02980570062 0x33d2018c83100aa) (w 0x21e06889eb0362 0x21c4f581ad027d 0x11bc0d68a1e810f 0x1b2044c34514b6)) (q (w 0x185c17f408b8262 0x52e151880e8207 0x201c4188079101d 0xb9441a41e58062) (w 0x188441841e9905a 0x191432481e883f3 0x14c02b81e51642 0x7e4418805500de))))) (q (q (q (q (w 0x20c401888070296 0x84019867c8063 0x1b2c1a040218062 0x15661d889080a7) (w 0x1f3202bc8ed1199 0x10446a406f995a 0xe3c036414b91a6 0x87410a8135025a)) (q (w 0x7a6050829283cb 0xbbc379858d0709 0x79e0f387ce83f3 0x2a144c4570905) (w 0x19143ff400b8c8a 0x1fec32487f705ca 0xbbe15089d8852b 0x1f5a17fc4e31639))) (q (q (w 0x1fec3e98295135a 0x1fec14a86208683 0xa5415187d6852b 0x1acc1a081e70ff6) (w 0xdc0198d930e7a 0x274c3eb41e78a0e 0x1f5a14ac2330fa6 0xd060f387ef00f2)) (q (w 0x1f8c18b82f706c5 0x1f4c2a880ab0fbe 0xd043e78233052a 0x192432287f70ffe) (w 0x1fbc01b80330072 0x1fbc2d280ab83ce 0x26c404242f783ce 0x79c3f780ab1616)))) (q (q (q (w 0xf0e4a487f6871b 0xd8c37786b31496 0x1f3c1c687e3062e 0x2ac58587df05ee) (w 0x1fbc01b80330072 0x1bb414440ab83ce 0xe418b83630dca 0x2ac3f387e30066)) (q (w 0x79c1e187ee8513 0xe3652587ce85ef 0xdc01987d700f2 0x261417b81e70fde) (w 0x1f9c01a84630e26 0xe321e1c0390156 0x1fbc01b803316fe 0x125201bc2f703ce))) (q (q (w 0x1bbc359803716ba 0x10945d1830906c6 0x13543f583290962 0xe408083c309a6) (w 0xa2405587e70066 0x5c683860c8067 0x14ec39b84e701d6 0x14543e982170246)) (q (w 0x17a43ff85b30466 0x185402887cf05ee 0xd7414481e70fde 0x29dc08c887e806f) (w 0xe601987cb0512 0x139c3c08535036d 0x1f4c10b81230fd6 0x1f9c01a80370466)))))))) (q (q (q (q (q (q (q (w 0x1f3c2f4835d0156 0xa240f387ef0c2a 0x1ffc17b80330f96 0xa543e740338072) (w 0x1ffc4a487f70682 0xcc3ef85510f52 0x1f2019c1e70fde 0x23fa01ac5550692)) (q (w 0xde1a485550d02 0x1fea01cc5d919ed 0x28e41d040338066 0x18a43b489610d7a) (w 0x1284209859714de 0x293a03ec0310066 0xc92055c58307ca 0x31f419481e7877e))) (q (q (w 0x79c2254289802a 0x1a743b98b1083cf 0xe14537847b0b46 0x135425083390e1a) (w 0xa5601880330a0e 0x1c0c5b5871f0e1d 0x2b040b986f7052a 0xcc3c584d50942)) (q (w 0xc433742958062 0xc96018867085ef 0x16a1a0c0310ce5 0xc432c405b8062) (w 0xcc018807086c7 0xcc018817280e3 0xc4019867a82e7 0xcc018867e871b)))) (q (q (q (w 0xcc01888fa8743 0x118e019864c8787 0x194223fc0330ca9 0xcc00444838066) (w 0x122e01884ac8013 0x2c8a248c0330ca5 0xcc59f44ad8066 0xf2601883c8895f)) (q (w 0x2f22264c03117dd 0x1de2268c0330062 0x1e3227bc0310066 0x2c6a2a1c0330062) (w 0x107a2d2c0310066 0xc40a3441f8066 0xcc0d041478066 0xc460f41a18062))) (q (q (w 0xcc60a460b8066 0xc40198a148c1b 0xcc0188b108c9b 0xc401982e68ca3) (w 0xcc0188df485cf 0xcc0188aee8ca7 0xc401982ec8cab 0xff601883fc85db)) (q (w 0x6a21d4c0330751 0xc41d341a98062 0xcc13843a78066 0xc460042718062) (w 0xcc3d046598066 0xcc2ef466f8062 0xc438f45df8062 0xc40ef46718066))))) (q (q (q (q (w 0xc416241df8066 0xcc18742c58066 0xc403b430f8062 0x19ce018871080ef) (w 0xf4a0c0c0310301 0x4321e9c0330062 0x13d2086c0330062 0xf7a27ac0310066)) (q (w 0xbe21efc0310066 0x120217cc0310066 0xc429544818062 0xc40eb40338066) (w 0xc6018830a83af 0x243426a86d311a5 0x21cc031886c8617 0xe3417b452b90e2))) (q (q (w 0x19ee23182f68cef 0xbda33ec6a50741 0x23da2c9c5950b26 0x244c4714595843a) (w 0x1a2606c86288cff 0x178233fc1b70cfd 0x23d43a0852f07a2 0x34c4320877d0ef6)) (q (w 0x2e5a287c50f0b86 0xc5b2468d871a 0x22cc4668b570cb6 0x108c0e981028007) (w 0x196e30c8103827e 0x18c63188dc50f69 0x1a7628a85db0b05 0x113a34fc0cb089d)))) (q (q (q (w 0xa9c14644cf899e 0x1ac60d68d7e851b 0x1a32359c5c30995 0x29fc2e185eb073e) (w 0x1dfc47a89bf07a2 0xe7e2e1879d0efa 0x34449686350519 0xf462ce86c0851b)) (q (w 0x261a2cec21d08ed 0xffc42741db83b6 0x17ae33e8b1487ff 0x25342a685d70e41) (w 0x4722ebcb4314d6 0x6fa072c17901ca 0xe3208ec3a10d4a 0x5e62c9860b0666))) (q (q (w 0x162a199c46d0019 0xb2c192458b8f0a 0x182e17288d28b27 0x182c4678079110d) (w 0x182c32288d68c17 0xa8c443460b8c92 0x194a305c60b0c42 0x6dc56446358e0a)) (q (w 0x17a4305885d11a2 0x1a962e283c28cfb 0x221a273c4e70245 0x11b433e425784ae) (w 0x2d420a5c14b02be 0x235c305885d18be 0x19f60a5869b11a2 0x3634365c29f110d)))))) (q (q (q (q (q (w 0x234c0db8a430e9e 0x217412b88cf1292 0x52c34d88d70c16 0x95e33e887311a2) (w 0x22a42b08bb50c55 0x234c01d802b0b2e 0x235c30586c10c92 0x2834443467d916e)) (q (w 0x52c05782830cfa 0x2be3058a4d0582 0x18843248de311a5 0x147410e87bd0b7a) (w 0xb0416980af0f8a 0x52c46b885d149a 0x2ac2057c60b04ae 0xadc16082d3153a))) (q (q (w 0x96c46785150b3a 0x1924469859705ca 0x235c42e80af0c42 0x1b2c30582570296) (w 0x217411988d2815f 0x21cc0a588d70c16 0x17443024283815e 0x262c3b546058a96)) (q (w 0x76414c816b0ba6 0x85410d82490c0a 0x192455f82b70572 0x52c46b88230b0a) (w 0x2174057887304ae 0x5ae44382830c16 0x35541718153185d 0xc5c2ff423d847a)))) (q (q (q (w 0x27e41e1848b066a 0x211402284d10ede 0x30bc0ec8291054a 0x50c0a9832513ca) (w 0x32fc45481a50f5e 0x181446785a10b46 0x16140b58887047a 0x8cc46986491046)) (q (w 0x182c42e80af10e6 0x7660a588d704ae 0x2a400b85d51881 0x1b410a8237060a) (w 0x95c11e860503b2 0x1924443816b06b6 0x8cc46988230b0a 0x2bc439860b10ba))) (q (q (w 0x2a6006814b11ae 0xde2057c55b023d 0x81208fc32307f6 0x1c620a5c2030476) (w 0xc7c0a581c51a72 0xa8408f806d187e 0x10041bb411f8096 0x185c227414b868e)) (q (w 0x6ec06e8bf682d7 0x7d41fa845083b3 0x15440088137084a 0x2dc05f867a8407) (w 0x8f60a980168477 0x3702124c6b70785 0x83c00a4257836e 0x356c55f8476841f))))) (q (q (q (q (w 0xa0e29a85150b76 0xafa12bc00d04ae 0x1cdc29d8925002e 0x95c10b84e7047e) (w 0x121c2a8854b00a2 0x62c5e640179122 0xa94068823f0f8a 0xbb43be418b9122)) (q (w 0xd742ab88e905c2 0x237c43388cd04ca 0x121c21b8b170152 0x5c4488b09054a) (w 0x85e0c58d2b10fa 0x14f2132c7151121 0x99429c81210b0a 0xa9400b818b042e))) (q (q (w 0xbac39a40179122 0x23340ac8a7b0652 0x14e467988b30056 0x237c2838be70ab2) (w 0x1ee200bc0170c2a 0x16146a5812f12ce 0xc43386910652 0x2141948b570612)) (q (w 0x14e400b884f06ba 0x2242001c8df0a0e 0x594451412199ce 0xa7c6e0412f8962) (w 0x4bc2d9853d1122 0xc30f85390242 0x4be04281588007 0x1bfa0acc1210006)))) (q (q (q (w 0x1fb46d6418b80b6 0x290c2f88d4b07e2 0x134c320877f14fe 0x13429c832d12d6) (w 0x219c474825b1122 0x108c30f801702b2 0xe342cc8b96842f 0x1d445e28a430be2)) (q (w 0x14e449488f50efe 0x99646f88e904b6 0x37bc18d80330f01 0x26f42898217119a) (w 0x5c42787c304ca 0xc05485070a72 0x5660ac886711be 0xc0ac835d025d))) (q (q (w 0x4be03c88908007 0xeb412b41598006 0xe0ac80031122 0x29ac33085510419) (w 0x8364a4800282b3 0x5c211862f0bed 0x192410689a10a66 0x120c1de42178006)) (q (w 0x9a413585cd06ca 0x16943458a710dca 0xca405480570832 0x17fc184830d062a) (w 0x11410b88cd16ae 0x21f469588b310ce 0x192429989a1001e 0x17a400b884f0f86))))))) (q (q (q (q (q (q (w 0x83446f85070006 0x246405440039122 0x230446f80150a0e 0xc09340178006) (w 0x314407e8442841b 0xffa07ec6ed12ea 0x28340cc89ad0c92 0x104c28380e10d56)) (q (w 0x237c448829f0d0a 0x83405480031182 0x274c0f68290842f 0x7b610b8891053e) (w 0x7244dd832d08d5 0x296c0ae82230376 0x85c0f68d7f1aca 0x1c3c39a8063119a))) (q (q (w 0x237c2838d2901c2 0x83405484130d0a 0xa7c45980031182 0x296c4c341c99122) (w 0x7b64488003053e 0x143403b80b508c5 0x38459a8c530886 0x5fc355872912d2)) (q (w 0x1140f6819907fe 0x252403c88e910ce 0x1a143e1829f0392 0x83405484131122) (w 0x22cc00188c1109e 0x7260e2859481c3 0x26ea0f6c2a30521 0x9ac0f681bb03be)))) (q (q (q (w 0x1e446f801704d2 0x2f422187011286 0x213c070887d0122 0x224434288b30f86) (w 0x230410680a90826 0x2466eb80178006 0x14e43f4802b1199 0x1e446f85070122)) (q (w 0x2a445980031182 0x2464488017041a 0x38600b8e071121 0x104c39380fd0e5d) (w 0x143411d87a481fb 0x2e042938c530c02 0x3842d788cd01fa 0x104c34287c311d2))) (q (q (w 0xc460820d0152 0x1444488017054a 0x2d02070c8b310ce 0x192407e86250a96) (w 0xa9410680a90d0a 0xc4608891002e 0x38458b88cd1166 0xa9404880511a56)) (q (w 0x38643e8891002e 0x3860708521002d 0x314423e809d07f9 0x28f438086ed0d7a) (w 0x128c33b409d8826 0x3f4300809d093e 0xac466805714ea 0x219c02880e111d2))))) (q (q (q (q (w 0x5c08082a50122 0x224410680a90826 0x23043e188b30d0a 0x51423e40178006) (w 0x1df438284a30882 0x28f2028c77b0daa 0xa3a048c319093e 0x23a43e189ef0302)) (q (w 0xc442858522813b 0x38648780031182 0x3f62de8945036d 0x1be407e83f70bdd) (w 0x1544070833f0dba 0x166c12c809d11be 0xd743e183c3064a 0x29fc48788e9002e))) (q (q (w 0x1e141eb832d0efe 0x2446c1805700a2 0x2334054877d0e0a 0x219a048c0031182) (w 0xf2c46f812f1626 0xf5c04885c50676 0x1df43bf878514fe 0xae2048c8cd11d2)) (q (w 0x1bc4ef835b026a 0xec07e8c930686 0x299467785510a2a 0x228c2de8539036e) (w 0x5c001879d1122 0x15c46680910152 0x1df4338844080af 0x1be387878512d2)))) (q (q (q (w 0xc02b80111145 0x96c37c89aa80af 0x1dec197838d1486 0x24628387350e9e) (w 0x2e04188823b0589 0x1ca422c895b19be 0x1f0c46f85390122 0x83c054841306ba)) (q (w 0x23a443388c100ae 0x5c01d887d1a56 0x5c001859f0006 0x472001c89100ae) (w 0x1afc19789b90eb2 0x1b5c3ab87350ef6 0x48400140578a0e 0x32fc00b4003802e))) (q (q (w 0x67415740038006 0x191431087a90aba 0x2762e08ac8802f 0x16142e340e1969a) (w 0x236443b889d1706 0x5c5a6863701c2 0x3860208333036e 0x2f6c1c0847f0d71)) (q (w 0x15ac2b6826b03c2 0x1d5c3648d630a26 0x1c9c39889430e7e 0x22f45248413017a) (w 0x2a42e381190b0a 0x295c322897d0016 0xf8419988e1036e 0x38443c863711b6)))))) (q (q (q (q (q (w 0x340208017169a 0xfdc48340e18006 0x120c36f86fb067a 0x143c1c0837d073e) (w 0x47450540fd8b0e 0x3f4298874311ea 0x2f402b826904d6 0x3408c88590fe2)) (q (w 0x217c41c85870a1e 0x384431885110c2 0x25f41998a57036e 0xd740208017169a) (w 0x157431b800b0152 0x2e00186450f52 0x6dc44485851705 0x104006846d0b8e))) (q (q (w 0x29dc00e886910a6 0x1ea42ae800b0d82 0xc32280410c6e 0xc5c26a8b928017) (w 0x161467584ed0996 0x171c08c81b71102 0x1b04054800d08da 0x191453b802b1826)) (q (w 0x103200bc041003a 0x5ec27e850309be 0x28ac5e58a9f0f6a 0x10425a818f08ce) (w 0x5e00b86450d82 0x220c28484131505 0x222c434883d1102 0x21843c485b081c3)))) (q (q (q (w 0x7c541850914ae 0x3f61518620803f 0x21244258ae91072 0x11b40208317003e) (w 0x2a420985c70b0a 0x2c00b8645085e 0x3f442b401f8006 0x6dc45788ad1592)) (q (w 0x3f467541218082 0x6dc08c815f117a 0x4be322804108da 0x21dc04e80fd10a1) (w 0x484097801f10f2 0x11b40af800b0082 0x2a407080030c8a 0x171c21781190b0a))) (q (q (w 0x5c322815f08da 0x2e00680030016 0x35200bc4db10ad 0x694410401f8826) (w 0x3566e386888083 0x3860db8a550d11 0x210204cc09914e5 0x20e207ec86d017a)) (q (w 0x8c22241198452 0x32fc01d4121804e 0x104431412f9336 0x1b0c095801d1096) (w 0x128464e89f90ede 0x10dc09780110152 0x179463340418c4e 0x26d42a282af0bb6))))) (q (q (q (q (w 0xd2428a84690c46 0x10dc09780410aa2 0x4544eb40418c4e 0x10a416f82af18da) (w 0xd2423480610c46 0x208c43140618aa2 0x189c64e80d90256 0x10dc097804100c2)) (q (w 0xd6c15c40418c4e 0x13c430c8adb18d2 0xdc03c868117a2 0x2c2c1a4803501d2) (w 0x37ea01ac55d025e 0x10401a806199ce 0xd665f8627086e 0x216a020c11907c1))) (q (q (w 0x1045018821034a 0xb1c3b787050d86 0x266c01d404193f2 0x1f626a807c8077) (w 0x1dbc3828121110a 0x456250841313aa 0x45208cc23310b5 0x44054801d0366)) (q (w 0x45621b8035197e 0x356a08cc11910e1 0x4942bd82b90b76 0x11f42de851506f6) (w 0x13543ce80e108f6 0x1da44b086bd0232 0x1284209862713aa 0x38621b80110152)))) (q (q (q (w 0x384020c04110f1 0x4405484a1022a 0x10dc01a8cbf0076 0x7402041158c4e) (w 0x128408a8c9d0256 0x32fc01d80110152 0x1063138437006a 0x21e400e85e31095)) (q (w 0x1e441e41159192 0x4862508a030cbe 0x48448680791109 0x1e443441218c4e) (w 0x2a20afc627193a 0x1c140af8cf30242 0x10408a89d50ede 0xec00880a90942))) (q (q (w 0x189c21b8035197e 0x192432e4035801a 0x10609380a88077 0x104c02ac4a100a9) (w 0x49c01a86270152 0xed208ac437111a 0x18b4440876f062e 0x141c20984a1058e)) (q (w 0x252400a88890152 0x4544348035086e 0x158c070800c822b 0x1924015801d090e) (w 0x38601a81151612 0x187c48684a11331 0x38412a80790152 0x2c24324801d0056))))))))) (q (q (q (q (q (q (q (q (w 0x45401a8627086e 0x2f4392869681c3 0x197c64e84130942 0x189c12a80790152) (w 0xd40708115086e 0x57e52283588243 0x12842098a4510f1 0x484070803502be)) (q (w 0x48605484a10826 0x22bc07e859713d1 0xd407080a90242 0x49a07ec437024e) (w 0x164c37d4121886e 0x30d41d585a3187a 0x1bac3b78b2b0126 0x11421f87070e0a))) (q (q (w 0x21b441d8851062e 0x17a407080350f2e 0x3f408a8649001e 0x48405484a10826) (w 0x57e0e180a8824f 0x21020c0c1a513b9 0x5c0d281811042 0x1dbc48787050d86)) (q (w 0x3c070803502be 0x104c07e81150c92 0x49c09080a90942 0x15f464d8608802f) (w 0x27cc2f388d881c3 0x22aa07ec0d91102 0x2d405d885709ee 0x18e41888319062e)))) (q (q (q (w 0x1dbc4878705087e 0x104c21b809313d2 0xc5c44040b58942 0x104c01a8705087e) (w 0x229a08ac0a90942 0x104c3d188ab052a 0xc4c1ec8020824f 0x1c1c375836106ce)) (q (w 0x168409383171a42 0x1df461a80530462 0x2a425081150ede 0x252401a8437002a) (w 0x841f8871c8043 0x1fc0548a9b016a 0x10dc4a4801509d6 0xd400b86490d82))) (q (q (w 0x261c07d80a0824f 0x2a6c21b8127053e 0x1fc00b86490d82 0x190c26980d48143) (w 0x3e41aa847308ea 0x20e03f80830036 0x26b40418a1f0c31 0x192436080350142)) (q (w 0x252400a80a90942 0x1c72041c437002e 0x190426989470bf2 0x174c344876912c2) (w 0x1b0403f80830b7a 0x10dc00a80a90942 0x20e00b86491292 0x2863b584e30e39))))) (q (q (q (q (w 0x14040b381611bbd 0x286050808109ca 0x28402981150ef9 0x1b0401a85bd0bf2) (w 0x26b430e8437002a 0x14e00b89490c92 0x3f405a858501c1 0x1b0454d80350142)) (q (w 0x5405484a10826 0x252432489ad086e 0x20e0418053002e 0x2a6c01a80210169) (w 0x5405486490d82 0x8600b8949086e 0x1a241608a330019 0x192454d876f186a))) (q (q (w 0x10dc00a80a90942 0x3206ac0171292 0x192454d80d906ea 0x280444040e1802e) (w 0x384006837514ae 0x102401080d5121e 0x25244d6808307e2 0xd400b86491536)) (q (w 0x147429980fc8107 0x5405484a10826 0x35601a84371292 0x98c03381d102d1) (w 0x49c1f880530c12 0x189c05a85850042 0x252400a80a91536 0x5c32486c1086e)))) (q (q (q (w 0xa7c0f44021806a 0x10dc06a802100a7 0x5c32486c11536 0x10b407940218106) (w 0x284201892f0ed6 0x30bc43f40a18c92 0x28403f878f0a3e 0x20c360803517a2)) (q (w 0x25243248021135a 0x138c49740a1802e 0x2d630b847308e2 0x3e404084e513ed) (w 0x844d680b50142 0x252401a80830c2e 0x8600b86490d82 0x5c4b4897f07b9))) (q (q (w 0x286010888c8107 0x484054856100a9 0x28401a8627086e 0x3144041870e80ab) (w 0x28609080a88107 0xa7c14980dd0106 0x1112041c01700aa 0x243c3828b350ea6)) (q (w 0x158404984a10ede 0x4842cb83170152 0xa7c04188c9114e 0x5c01a843700aa) (w 0x34fc50f40558042 0x157c16086191466 0x8402a8c350d12 0x187a02ac4a1002e)))))) (q (q (q (q (q (w 0x2a52041c6271482 0xc6434640d58942 0x290c39585c5189a 0x35445788570b2e) (w 0x104c250808316fe 0x29fc01a8021002e 0x3563b787710e0a 0x10621b804100aa)) (q (w 0x20a02ac02109e5 0x24d2041c76f0e0a 0x1042828c350582 0x8401a86270c3e) (w 0x2a400b829f0826 0x104c0418437002a 0x5405480550942 0x5e0108035086e))) (q (q (w 0x145406c80d50125 0x5e0508041002e 0x146428b80c50469 0xd608882fc8043) (w 0x177a020c0171105 0x3c507873318a6 0x192465f88a50082 0x243c4b08bc51906)) (q (w 0x189c4fc876f0ed2 0x22dc16387a704de 0x10600b88b9002a 0x314c13b832f0bbd) (w 0x243c36188f512c2 0x156283876f0ed2 0x30a041cbc50719 0x20c3be86c309a2)))) (q (q (q (w 0x22941b182f70d0e 0x21645078cbf1bd6 0x22e416387a704de 0x22dc02084a5094e) (w 0x5c3138c83002a 0x5453e8882802b 0x5600b86271906 0x1066fd8ce70109)) (q (w 0x189c058879d121a 0x364480876912c2 0xea041c31d0152 0x20c3248dd7001e) (w 0x1dbc5ea801504de 0x3c2007c0d91202 0x20e52488610aea 0x20c65f82e50ec9))) (q (q (w 0x1dbc47a890f002a 0x364480876912c2 0x104185400f801e 0x3c27f831d1b46) (w 0x364480876912c2 0x55a007c0150c4e 0xca45d1842502ca 0x141c0ec40418962)) (q (w 0x2a420c882b0522 0x37ec15186230082 0x187c042890d066e 0x5427f800f0c4e) (w 0x18631384ff00c2 0x2d7449e82450235 0x1dac6a08dad185e 0x13cc10584270fea))))) (q (q (q (q (w 0x21421186470ff2 0x27e2041c00d04de 0x5ac20c849d02b6 0x49409d80a30152) (w 0x28e11b8cb08143 0x189c0518301089d 0xc2c05040a384de 0x28c313890d0276)) (q (w 0x20c3fa87f90c32 0x20e00a800d001e 0x8742dd8d5b056d 0x185c212813f099a) (w 0x5413786270106 0x2452041c00f001a 0x192430e8da91066 0x27e425386768143))) (q (q (w 0x135439c85a100aa 0x141c6f58823034a 0x214c3cd8881110a 0x2a40308cbf058e) (w 0x20c137803b0142 0x152050c015001e 0x243c32b8853034a 0xb1c4fc88810ede)) (q (w 0x15424e810e80ab 0x1874137803b0142 0x32fc00a86490c42 0xafa02ac0610106) (w 0x318410a845116ba 0x18640f384c31962 0x1863fa86491612 0x2ac263814f09f5)))) (q (q (q (w 0x87448a85f50bfa 0x18430b813f099a 0x154020800d0fea 0x20c3248cbf0c3a) (w 0x3c00a826f0c4e 0x18430b84cc80ab 0x4ac41188db0b0a 0x154137862710be)) (q (w 0x18600a800f0082 0xf0c23282f10905 0x25c2e280dd028e 0x1af467786410526) (w 0x10643c289c512c2 0x1b4c486876f0ed2 0xa8c46d80851206 0x189c3fa806109fe))) (q (q (w 0x10405480550f66 0x3e0068015001e 0x339c0958cbf11b5 0x1544448055001e) (w 0x9e41358128801f 0x1a6420f847d0132 0x1af416383c30742 0x287a00ac9f90ed2)) (q (w 0x3c005404185de 0x10a450f815080ab 0x1861a4854d145a 0x2e12041c4a90649) (w 0x9f204cc8bf0826 0x1b0c54586bd021a 0x52050c26904d6 0x11ec0c8814507aa))))))) (q (q (q (q (q (q (w 0x9f4309826908fa 0x27e44e182c70e66 0x28e119888c802b 0x214c1558869128e) (w 0x2ae3d48891055a 0x8ea051c6490145 0xc4439482c519be 0x5c00540b18632)) (q (w 0x8cc00240c39106 0x187400580550a96 0x1b044348c1310a6 0xc240218ab8800b) (w 0x149c0f589bf0be2 0x243c35688f514fe 0x141c2e1877d0efe 0x35632280048087))) (q (q (w 0x2242055c0ab0c45 0x214c00280d50146 0x28c61380548147 0x28e00280ab0c36) (w 0xa34184853f1121 0x141c6238451093a 0x13e44468889027e 0x2ac30d8559184e)) (q (w 0x1606180d1000a 0x48c2ab83d11bf5 0x2ac061800509d2 0x140518868800b) (w 0x2c27f84f2800b 0x124418685228147 0x67c62d83c30906 0x2204042888509a2)))) (q (q (q (w 0x165c00b88830f36 0x1b0c0598769121e 0x20f444689030ede 0x2ae00582c7000a) (w 0x9d4084817509e9 0x67c241841b0d06 0x1a3c4878597034e 0x2cc3cd8491110a)) (q (w 0x2234481876f0d86 0xb1c002883d1292 0x2c0518b7f10d2 0x14c4337888681ab) (w 0xc3c50e832900b2 0x2e429482690612 0x19ac02480d50866 0x243c2cb81dd0742))) (q (q (w 0x1af43b887450f0a 0x1da444280ab06ba 0x1e6c24886f30db6 0x240c3b786c30166) (w 0x1441e8949111a 0x220c5bf8869058e 0x97400580a3002e 0x240c3b48961110a)) (q (w 0x25244468b7f10d2 0x9741e1800b0146 0x240c3b48961110a 0x2dfc4348949111a) (w 0x133a024c0a30016 0xfb4535894d09de 0x21a405580490846 0x220c4a48b7f0c3a))))) (q (q (q (q (w 0x28c2a9800b002e 0x10941b48ba28093 0xabc1e486e30152 0xd740ac87b1110a) (w 0x12402688530f36 0x5c441888d000a 0x4dc43f40a38016 0x188c1578ba307ea)) (q (w 0x12400580171106 0x165c2df40ab800a 0x2db41e780df0a86 0x25fc33286af18a2) (w 0x1dec3c186ad0f0a 0x221c37184d50efa 0x124429825b0156 0x221400580171106))) (q (q (w 0x17aa055c005107a 0x1b8c53a877d0d5a 0x96c296888715c6 0x22140248853008a) (w 0x55a05cc005107a 0xca42588ba30406 0x8cc43480b9084a 0x223402488530156)) (q (w 0x220400580171106 0x220c05180850146 0x28e4a4800b002e 0xcdc2d286e5074d) (w 0x1ce40068281110a 0xb94283883d0f36 0x2684440862103f6 0x14061803b0c92)))) (q (q (q (w 0x28c44486271652 0x347a024c04910a6 0x12426984d5120a 0x19244d08289110e) (w 0x2ca400280c30076 0x1fd405188890c4e 0x189c59480c303f6 0x1600580a31112)) (q (w 0x39201dc11d1375 0xe6c0e3876b018e 0x1a7a024c04b0402 0x32403640a3827e) (w 0x4fc225844f0646 0x2e60b7898c8157 0x28a061c5d10c0d 0xc92064c13f1302))) (q (q (w 0xe4c04540d58b42 0x8540f2876b0716 0xcbc173408b8436 0x3c620e86d681c3) (w 0x3ce15b823d057d 0x3e609f808d0145 0x23609f808d0155 0x2c72055c2690239)) (q (w 0x85448b40418082 0x42652c891c81fb 0x336a054c0a911a9 0x11fa086c7b50c66) (w 0x1a5458e410f84d6 0x340414c411181de 0x146428b819501ea 0x15ba08ac619123a)))))) (q (q (q (q (q (w 0x46e0df8185000e 0x3c6264826b01e1 0x232090c51d105d 0x344504123925a) (w 0x154403c8468824f 0x5c03c8c828253 0x2f141e1412b8006 0x4ae53e812a826f)) (q (w 0x4ac0a2c6270015 0x53e568806c8257 0x2a1a0a8c4350ff1 0xa4c45c8df701ba) (w 0x229445d8949053e 0xca0abc6491342 0x2db422f80150336 0x1da43c286bd1032))) (q (q (w 0x55c43789f90ede 0x268458488a51086 0x21643d3864b0c92 0xf0a00ac017116a) (w 0x1e1440c8b6d0342 0x24043b787690d86 0x21643d380df02f2 0x129c252812b002e)) (q (w 0x56e00880a90006 0x1c3c4bf81791201 0x2294421815b18a2 0x1e9c32489a11612) (w 0x51400184a7002e 0xa20adc0110152 0x21640ad88bd1742 0x183c00a88b51176)))) (q (q (q (w 0x5140018561002e 0x5600880a90256 0x55c45e825b0909 0x22ec42c801510de) (w 0xc00b88b50c1e 0x56008812b028a 0x1ab414f80950509 0x2ac43a8886f0582)) (q (w 0x96c4218a431886 0x22f40f9802b0b12 0xa600b88a51176 0x25244d6800f10dd) (w 0x320a04ac0170c92 0x5404a80290252 0x514001801710b2 0x8cc43740158256))) (q (q (w 0x4a403a891c8053 0x1d643780550b5e 0x42457889250c05 0xa7c12d891d0a2a) (w 0xac45e812b10b2 0x5c00a8075025e 0x320c0a28003012a 0x5140018017012a)) (q (w 0xc00b8c828057 0x208c5f4886e80eb 0x15ec0da85850b4e 0xc0c03a85d3027a) (w 0x3ac69c851b0c32 0x5c09588590526 0x4400a802b02a2 0x1d615281450006))))) (q (q (q (q (w 0xa600b802910b1 0xb04315858b0edd 0x22f40148a4d0b2e 0x4ac15280751292) (w 0x5c45a860f0ac2 0x51400180110056 0x22f4052802880eb 0x14544a48003002e)) (q (w 0x1d40a280150256 0x3e00780028053 0xac0a8812b00a5 0x4603a8011002a) (w 0xa4008800f10dd 0xe0a28003002e 0x290c64e881f0cfd 0x1340ac8aa700aa))) (q (q (w 0xfac673874f1a82 0x189c2f48597010a 0x93c079400f8846 0x15464e8bcd130e) (w 0x191c026876b02b2 0x82c00e808519ce 0x3182008c0030846 0x32fc58485f7077e)) (q (w 0x5629989490c92 0x141400a800f0021 0xc31384230c32 0x29fc480845a801f) (w 0x1e743bd877f12fe 0x44141867e8023 0x189c05480030232 0x165c00183ad0bd2)))) (q (q (q (w 0xd741e48cee8023 0x274c40f8563027e 0x1ecc2658c9d0cfe 0x231455380551322) (w 0x189c05484370022 0xb942f4800f0006 0x6b40e440118b2e 0x5e3fa80a3002b)) (q (w 0x295c5cc896104a5 0x32741088cb1002e 0x4403c80551322 0x189c2f482e50b2e) (w 0x5a008c00f0006 0x10641088bff1962 0x154185890d193a 0x2a4673807909fe))) (q (q (w 0x16740ed40178006 0xa6001881f0c2e 0xa44708d231b45 0xa7c299801d0616) (w 0x3c3138011002e 0x1c4c37583a6803b 0x20ec29583370e72 0x32fc26a8b0910da)) (q (w 0x2144438872d0c92 0x15400e8c9d10ea 0x3c00880170152 0x14d406c401d8c4e) (w 0x21e441180030b0a 0x744a48863075a 0x189c0078011002e 0x1fd46d5400f8006)))))))) (q (q (q (q (q (q (w 0x45c0dc40118846 0x2a00bc5951ad6 0x7d4311400b801e 0x2c21286190652) (w 0x155c4e4400f8006 0x63c001800f0c46 0xa7c15d400f8016 0x63c001800f054a)) (q (w 0x12c40b2400f8016 0x14001800b001e 0x1612482088007 0x32005c18d0441) (w 0x64c14c40038006 0xc4c782b2801b 0xa6468a824f056e 0x2b409a876b0526))) (q (q (w 0x362118619001a 0x1d2a007c21b0455 0x22c2bd401d82e6 0x24c447140298afa) (w 0x15e2015c00311d6 0xe22029c00311ea 0xd42a040558ab6 0x32c1af80a2806b)) (q (w 0xc2b34075827e 0x21600188dc80f3 0x21ea045c0031099 0xc45f40958006) (w 0x29600188ca8147 0x23aa079c0031161 0xc47341098006 0x466001888e822f)))) (q (q (q (w 0x238a094c0030561 0xc3df412b8006 0x5160018864825f 0x7ba0a8c0030565) (w 0xc6a941578006 0x56e0018a1082b3 0xec20afc0031b01 0xc15a41618006)) (q (w 0x59e001844c82cb 0x15e20b4c0030a21 0xc413416f8006 0x6060018b3682f3) (w 0x2620c2c00303ad 0xc5a940998006 0x145c07a82988007 0x2a20c6c51903aa))) (q (q (w 0x125c054418f8936 0x64e24980a88323 0x10ea0cac0ef19e1 0xa840ca419b8a32) (w 0xfe28a803e832b 0x52a0cec4230499 0x1ac13f414b8a9a 0x9601281a88343)) (q (w 0x2ba0d4c0270cb1 0x401940af853a 0xce1d781f88003 0x142011c0230475) (w 0x2c0427a40518826 0x5fe209817e8367 0x1ba0dbc0070379 0x1094054406f8832))))) (q (q (q (q (w 0x70e21580a8837b 0x2a20e3c9650151 0xe5c05441d18722 0x7661ca80a883af) (w 0x2a20edc4b10151 0x12d405441e58966 0x7a625b80a883cf 0x2a20f6c4dd0151)) (q (w 0x138405441ef89be 0x7d625d80a883e7 0x2a209cc1390151 0x12f405441338266) (w 0x7ee25c80a883f3 0x2a209dc13b0151 0x12640544201892a 0x50623c81408153))) (q (q (w 0xe72101c4790731 0x11e400c420988f2 0x676271819c8033 0xcaa014c1210051) (w 0x104c34b406b80d6 0x1ee308807a841b 0x1ba013c0270161 0x336415b406f89aa)) (q (w 0x12c1b984050e8e 0x26fc4f382e08163 0x5ec0f484fa841f 0x1b64044876a82f7) (w 0x31c07285d88113 0x12412181ab0c0e 0x12c20589d104c2 0x1da024c787068e)))) (q (q (q (w 0x33c401040e5871a 0x146428b829d1a72 0x4ac2c381168043 0xce4188843c8357) (w 0x146428b80c68423 0x5060b68140842f 0x24920b6c1510521 0x35c143828b0536)) (q (w 0x35e16a8c1d1326 0x2e03f800b056d 0x2a2110c37b0325 0x73408242238276) (w 0x7360e38192820b 0xae2114c1e7106d 0x7a4036422b8272 0x287c18341e983ca))) (q (q (w 0x8c600d8517069e 0x59411acb8b024d 0x1dac2ec8b6082cb 0x8ee09d8200846f) (w 0x8f61b78dcb0525 0x2ab20e6c1e70399 0x5940d5424581f6 0x6ae09980a882cb)) (q (w 0x9260ec81ef0325 0x972126c1d90af5 0x93e1f985c514ce 0xfe3b58219007d) (w 0x86628a85db0499 0x15ea126c5191509 0x4ea129c1d70a36 0x9560998253100a)))))) (q (q (q (q (w 0x32a12bc1d10b01 0x156c027425999c2 0x832027c1fd03fe 0x10e20fec4a111f2) (w 0x3cc05181690cce 0x3b20ffc1650256 0x27cc079420d85fe 0x57431e42638146)) (q (w 0x16dc036892d089e 0x9f60de844e84cb 0x2a410083b31a25 0x9fe0de827d16ba) (w 0xa060018a7b0109 0x64a004c0090d4d 0x1b41db83211a26 0x329c114863b04b2))) (q (q (w 0x34c0de81f505aa 0xa0e40e813e83eb 0xa263fa82dd0515 0x7d2064c0c900d9) (w 0x96415c800b0032 0x2e14d8dc3050e 0x1d040facabb1839 0x51459882598e9e)) (q (w 0x4ac08b84310016 0x49a005c1270cfe 0xb6c005828d85aa 0x212005c4c50232) (w 0x196c4b081bd05c2 0x1abc28e86a9089e 0xa6c0a28079036a 0xa2c14380a50332)))) (q (q (w 0x17ec2d680d31712 0x17c08b84c50c7a 0x7c4045800b01e6 0x50423841b58232) (w 0x3d41a2800d015a 0x363fa82dd1b5a 0x2142c183570405 0x29426586b30b7a)) (q (w 0x108c0868145124a 0x6c28e86b1037a 0x44c2c285ab01a6 0x18f42fd811701f2) (w 0x4640da84c500be 0x5c00b00ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3210084785882562502679),(1,15705358447),(2,42883906625570),(4,1328598176239861764),(5,139102516641973),(6,319901152228742116419236840023526500139099),(7,72846562340409222574235817),(8,1058464124227739799),(9,8892375605648972603550),(10,8670811988391269572771),(11,626468692387714443092813988003),(12,878288799226093659),(14,3006542),(15,563012081935884361),(16,1040456320774742169),(17,25692477869176789232009237),(18,22971509232241996432949276),(19,1032476148718823385629257441314),(20,8781713157805590405275),(21,1135035756340281386),(22,117658147291287),(23,8892402627248079167657),(24,14943574136288721600516),(25,14499703851817747701829),(26,71939646596776410226450632),(27,1040453574143320233),(28,72846340961487381234901150),(29,13208332670423309549602),(30,63475763690716433900347540),(31,8671010159420666831006),(32,999917327058542745),(33,115762063328181760681123876),(35,145140366901257),(36,596757225156446080280483405977),(38,11275534473),(39,72844569826326987182211224),(40,1724930340437008413),(41,1896147400223670310),(42,596756620066324459212292563097),(43,34155954802716768211370004),(45,1842014031989407748),(48,1085494518219350199),(49,1540287703517159497),(50,25502392365),(53,1139531664151912596),(54,13691617436),(55,1544785255830577237),(56,3317838),(57,126457461932231),(58,959376684813295778),(59,1747458785141817348),(60,131957033337000),(61,11363640256901188984885),(62,4612194975218899001348),(65,118781573882037241345441796),(66,1884262),(67,117110136447129),(68,35727302755263101297349908951148462231),(69,1245208),(70,990909029500158114),(71,1711436583582212125),(72,15348200036564292141097),(73,1711436585126027349),(74,1474612),(75,13020446739),(76,15385539379425553637426),(78,98963630678057),(80,4694869026381144719121080584959347735203774500),(81,1736788),(82,1753174),(83,106663500800151),(84,990907380299677786),(85,351309911415914535),(86,7748506298356499398804),(87,8892235967670567379097),(88,344405636241117886334930054896711160348825),(89,1387141674135920659),(90,1035952723295010966),(92,120960239001751),(96,10182836931263069331474),(97,72846488553457669969150128),(98,873797844385079445),(99,959373384130699413),(100,8117526758670178992284),(101,959373385405841557),(102,14021128846213328314451),(106,14499703851815465615364),(107,9335007367234655264920),(108,15704498285),(109,954862087519273109),(112,115465624105878506288398422),(113,4888650045274046785122026651254952),(114,508966686511300612),(115,7018530795329408935213364194852890),(116,8560329699925943459990),(118,1040449725248495769),(120,1032473126219815916617991471108),(121,1638472),(124,990909029500231842),(125,963859941059395735),(126,1139539913173590187),(127,1153060608600088763),(129,8560329698827304501431),(130,594281949577759693730550759593),(131,8855405546412485181637),(132,2064508),(133,8892402629445491703964),(135,14647012061241271402500),(136,1040453574143172761),(137,117112082702493),(138,8523395679382683476151),(139,1966192),(140,182),(141,60154260732378640808024810034183864359),(142,42883638157346),(143,574468561166168297214259200153),(144,1071986469458370723),(145,1139527817203384482),(147,186),(148,101717040857240),(149,1917034),(151,5),(152,873801142919995547),(153,102814874558554),(154,873801142920011931),(155,215529915474011),(156,102815008776282),(157,873801142919979098),(158,8892402629447102455981),(159,14295916706),(162,1376296),(163,104575551794423932310339602),(165,1085494517682479240),(166,130869614444426742494085140),(167,71939794188743397942329500),(168,101716906541208),(171,72544330867512608388858041),(172,16913400038),(173,8855491115355361476676),(175,12080619581),(176,1896133097444515890),(178,1917037),(179,13422469189),(180,14228717637),(181,124809335447700),(182,824257699130949784),(183,1612420623699329062),(184,1040444775969775769),(185,3350606),(188,1134967585545879612),(189,999913477022883930),(190,88521290514584),(191,409874297281257480),(192,1917027),(194,42885382946834),(197,1517754858818732036),(198,1040456322922242223),(199,999914579554418778),(200,999920077112557658),(201,999920077649821786),(202,1040449723704877209),(205,1040449724912836771),(206,127008023158991),(208,842272647731691668),(212,3136257265096450080786),(213,8117513259417175564378),(215,12765561280206010441799),(217,118790096345335697382801426),(219,108210888596563415215185955),(220,98967590600869),(222,14295916634),(223,161630893957154),(224,161635054706722),(225,14430134362),(227,14161297498),(228,8670811988390464225443),(230,1139532765072736346),(232,129206375243866),(235,129206240960602),(236,129206509461594),(237,14832803930),(239,3800358080991910313988),(240,169328347815956),(241,831994842449396930543895257113),(242,14832738394),(243,16980353114),(244,14832468058),(246,14967038042),(247,14966972506),(248,959370087005331609),(249,14966579290),(250,109417121569897881048825963),(252,121510330343514),(253,121510330736730),(254,76169705896360454983950356),(255,1053958874459766871),(256,999920077649428570),(257,927853687049044059),(260,1053955576194228315),(261,118211594346655),(262,1040449725516931225),(263,508963388849315910),(264,3800452668132514504771),(265,1612345298024783945),(267,1040456322787778709),(268,1062978720179544154),(271,8781708641010212880551),(272,999920077648904267),(273,66498668621149352527937626),(274,163830521225250),(276,1139540460647653466),(277,103366643671130),(278,1486240109874995269),(279,229253879078947),(280,1040449724980166851),(281,68727060471849),(282,2072817),(283,72846304045470240361341086),(285,67103500501866938325287002),(286,1040449725248503991),(287,959367338091905177),(290,8523359632990324113560),(291,8892389092256921264297),(292,1058466872805679194),(293,64987511310596220048851092),(294,1071984270166532259),(295,508966137359884361),(297,1071986469458436186),(298,72846562344939210748944474),(299,8707921672961913077850),(300,111532741754223482104561771),(302,210014304919631),(305,7822320266558864851026),(306,76473413581740100772528300),(307,8781690634857973473449),(310,1787957642791239698),(312,15385147566256697024516),(316,4612100382582012002324),(317,1387155418031357971),(318,120960574455898),(319,77681601437011789330186330),(320,1612417324894838857),(321,959382731456176297),(324,8670929096825458040996),(326,16980091061),(327,508963388849315878),(331,959382182841122972),(340,1135009922515402901),(353,970644126849359521332597170201),(371,52232842821710),(372,25636249679),(377,126034132625999394608021571),(379,1747438439814627332),(380,4612100396325907275780),(383,968389382498607257),(384,1135009922515419285),(393,208915598581789),(397,1612349146651091011),(402,1769956437951479812),(403,100617461948569),(407,1720571877149917263),(415,12027736546106405347394),(416,1783467236833591300),(421,67103316047930951925514398),(424,7932991763387843281045),(425,963883583378350274),(427,1040445327000658083),(429,138552223965364),(433,1805985234970443780),(436,1040448626005287061),(437,1067474619869798548),(449,1486237360290619461),(454,3186766),(463,34156139364753990685909064),(464,3244110),(465,129207784612002),(468,7464768567526741948845604381245468),(476,188029843759191),(477,1603335349118459940),(481,3211342),(482,100616656674966),(484,948299853193820267744699162628),(486,8523364145387386683542),(489,427883199239381026),(493,1657386792527847503),(495,3948013100574573821956),(499,8818602140153620652183),(500,122608902586519),(503,8781690621113876734121),(506,1040456322788008085),(507,1513254010252525640),(508,1513271052884099148),(510,42882564284434),(515,129208120172757),(527,1787979085415464964),(528,103366643785891),(532,127558852731075),(540,1603340848153141321),(556,229253677752355),(561,1751936541212688388),(575,1787965338231652356),(576,960749069052707266935260413956),(577,1769950939722170372),(578,563012083009699888),(580,1657386792662163501),(582,3615953696699328118806),(583,8892375605648435757214),(584,216060678782980),(598,1751946989861617668),(599,1769961388371099652),(607,1711436585461522509),(608,911225422852347127172663181384),(612,3800421131386693500932),(647,508966138702258255),(649,1612349146650714147),(664,199019188805706),(667,990909029164490905),(675,8892402627246200119465),(676,563009331613106212),(690,102761830983068566870712357),(699,4612181464970041155644),(711,195720251088973),(712,990909029768831124),(714,1058448727910678691),(730,1071985919098577066),(732,4612181464420016889916),(740,1612347497383649359),(745,132507192090782),(747,8892371099301170553033),(748,132507192058014),(752,13355951675504417628234),(765,1139539913106489500),(774,213861655527428),(792,77682819030223540106969241),(794,103065538191014418912215044),(803,118211795869897),(806,6896247071901274332296635362852868),(807,3984938119419493122068),(808,114852564932257053365600260),(809,126941823128403345112662020),(810,4169315483214023983108),(817,999920077515235481),(822,3318025),(825,4103821697397706834976641371905822460362416132),(826,948296226195072558065599078485),(827,351322555329773572),(828,486442641329258546),(831,16108044399),(833,231453774987314),(836,208922913775708),(837,3615985224646304251954),(840,495455339551440964),(841,3514649),(846,1058472919918264490),(848,208915598319661),(850,26307600495),(854,3449129),(858,3186987),(862,3383643),(865,3449141),(866,1062978720179380399),(874,3416411),(875,229254751731762),(876,14967038126),(880,3252551),(885,3481929),(889,3219787),(898,3449173),(900,27808430103906765209223188),(901,563009331076177956),(902,563003835665784909),(916,3416421),(921,4612100382582012002340),(924,463924643997802569),(927,3383659),(928,3416427),(930,3481963),(939,227055728476210),(942,626468994619286449688080244892),(944,9335124487216131694765),(945,139102516822164),(947,959353042561581192),(949,13825851550),(950,508963388849315913),(960,60479247147030),(962,3449175),(963,1085478024403820697),(965,56630687973455),(974,210014103625815),(982,1139541013624758459),(986,139104127639708),(992,1711436585058869325),(1002,4612172440176049930260),(1008,1720492717614415963),(1018,15772328131),(1020,15772303523),(1032,118209782390937),(1036,227054990278735),(1041,68726724927529),(1051,1139540462862295221),(1121,1085496718383702182),(1144,968389381894627481),(1146,3449191),(1151,1040453574143393993),(1152,208915598770229),(1153,208915598811189),(1156,195724143591522),(1159,3449189),(1160,1085496718316200105),(1162,132507057873052),(1163,16980353196),(1166,15772475602),(1167,3800452668132514504777),(1168,3481957),(1169,3984938122718229372978),(1170,11476992165),(1171,1896066026362781716),(1172,3481959),(1173,140754468577483),(1177,563010433742094389),(1179,1630365194897940522),(1180,1071985917487964323),(1182,120960709206164),(1183,195720318345252),(1184,1603335349118509092),(1194,3514697),(1195,229254751617060),(1200,3383679),(1204,3416405),(1205,122060220833990),(1207,2924885),(1210,3514709),(1211,99517682000020),(1215,3416445),(1217,131407411994782),(1220,12544177830023884349465),(1226,187473309761572),(1230,990909030104408265),(1231,1040453574143320214),(1236,3416373),(1244,196820165517350),(1246,196819964190790),(1247,196820165517382),(1248,3121493),(1250,231452701007907),(1254,62129588387908),(1256,8560329698827103183043),(1259,118211393167510),(1261,1058449279075770522),(1265,77380144830941916288123055),(1270,8892402629447102578844),(1276,208915598639157),(1279,31133455840301347552960550),(1281,12544200349122673680409),(1282,127005875314838),(1284,58830785069094),(1292,1603350193397932105),(1295,14430134434),(1298,3984938119419493163028),(1300,1603350193397997645),(1303,1071983718196240547),(1308,210014305083486),(1310,1531274456680013892),(1311,8892393620597372223599),(1313,1657386792662171689),(1315,810737553594581141),(1320,1387141674136051732),(1323,15705358435),(1326,130857655820451),(1334,195726291542114),(1335,37782916783066031587999818),(1338,508954592152248393),(1341,1612349146651091017),(1343,3481969),(1344,508963389050601522),(1348,1531274456545697812),(1349,1896052830545289252),(1350,846777347407585433),(1351,1657393389933281360),(1353,3615976216347537907748),(1364,128657827389637),(1365,131957302050973),(1366,127005875265686),(1367,127005942538409),(1371,563012083210747952),(1375,129205234262179),(1376,210013902397534),(1381,195720318378052),(1383,1067481766225600674),(1391,15385080012813586153514),(1397,9445872493556225515707),(1401,8892402627248079315142),(1409,1044957722989633672),(1411,1531273906789957709),(1418,10921796606004816060424),(1422,999917328870596761),(1423,13577312604388932247593),(1426,1607814207385141268),(1431,1387155418031472669),(1432,1657386792662163497),(1442,1085494518957334697),(1443,1261054626854281224),(1450,196271215050812),(1454,98966449619093),(1456,8781690634857772146863),(1464,1531274456948449348),(1466,66498779337643690846019736),(1467,13624737989),(1468,990909030104391880),(1476,139102651064468),(1477,16980517051),(1478,1603343596932210761),(1480,3800443657084633423922),(1485,8523323606392395554974),(1486,117661368910023),(1494,3615944689499939160084),(1499,810733705035440277),(1500,12765570287955625025562),(1506,210013633863759),(1513,27808430166957159992410132),(1517,163830185680935),(1519,1067456478330593434),(1525,112162871140533),(1526,918837140670292132),(1528,1062978718233223331),(1543,1630365194897940554),(1544,1333127614860410916),(1550,139100771754154),(1559,129205167055002),(1561,1531292598890307604),(1563,1139513522209980564),(1566,101561870416186148748034056),(1571,990909030104211609),(1576,188022595969046),(1584,124808261599429),(1594,101167352111273),(1596,195720318345284),(1602,4058770141606545268804),(1605,1071985919098437707),(1608,563010433742258268),(1611,13208868674104908931175),(1612,1896066026765459524),(1617,1085489570752569504),(1619,842274297536159913),(1620,88521290481813),(1624,14832804012),(1634,118209782292633),(1639,1085494517682479270),(1641,120960574455877),(1644,139101912670395),(1652,139103993028781),(1654,1080994218401947820),(1655,1720504262822486110),(1666,127005875413161),(1669,8523418197381021769911),(1673,1157547714076623044),(1675,508967238213476393),(1687,1139540462862434491),(1690,15503868067),(1702,3137899),(1725,846777347407642777),(1732,10805797016),(1734,1878102211830980715),(1742,1058458075168858268),(1745,1720507014756221022),(1751,71939794188743397875146910),(1752,954866487646158997),(1770,100616455266453),(1781,68726389317673),(1783,1612345298024849487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472821 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2a02ec0d10b21 0x2b3c15b400b851a 0x6c15c801900fe 0x8241f2896a8033) (w 0x80202fc231069e 0x1a72069c0a91552 0xb455640f586ae 0x80c01f817702c6)) (q (w 0x1449b402d81ea 0x2bac5ba80a8807f 0x131466c827f1256 0x34c22940f5837a) (w 0x2ddc6898200821b 0x5060de81ab0266 0x48a0b1cb5d0571 0x19e2fd89db00ce))) (q (q (w 0x57416b8a470245 0x18f2033cb5d00ce 0x48e66c826517be 0x74413e8bf1018d) (w 0x6f45bc819282bb 0x8e415b417783da 0x6d6132863d0357 0x3fc4ce86311a5d)) (q (w 0x6ae0d5806c8413 0x6ac1e0816308a5 0x3d40a085fa82c7 0x375207fc0ff098a) (w 0x18620a0c0c7039e 0x2aac0b141ab842e 0x131407a80ff0c7a 0xc344e2818481eb)))) (q (q (q (w 0x28e44e680970efa 0x186409585190a2e 0x10640428a75123a 0x3cc07a876d09aa) (w 0x25e0528095022e 0x18f43ae815d19b1 0xcdc2c28165041e 0xc2404285c3190a)) (q (w 0x1d8c22580cf0356 0x45c07984c5012e 0x25e0058127014a 0x81c2b68d4d1471) (w 0x59409581810cfe 0xa440fb81c9032e 0x21408181d300f2 0x185c08b80f30eda))) (q (q (w 0x4fc05281bd09aa 0x1e74677867e81eb 0x3d408c40ff89aa 0x48a04bc097024e) (w 0x112c191806716ba 0x3d410481b481eb 0x112c191876319b2 0x2c09380f5898a)) (q (w 0x1fc1224123812e 0xa440a88555020a 0x2aba03fc61703a6 0x74c00b81058542) (w 0xe7c042415d8016 0x594095807f0a62 0x1dec3a0811706ba 0x21203fc0a501fe))))) (q (q (q (q (w 0x17ec2c2802d18f2 0xc241918cd90c7a 0x1fc033821d08aa 0x25c07f877d121e) (w 0x6c0de84c50232 0x2940058123027e 0x24240cb402d824e 0x24dc0a28207038a)) (q (w 0x4ac0c0867f1a2e 0x1df4487811702ca 0x2c2033c77b0e82 0x5c2ca82a114da) (w 0xa3c283832d0376 0x19c0ae8085041e 0x46407f877d121e 0x2c04a8117098a))) (q (q (w 0x25c052802d024e 0x48c09f81bd0c2e 0x30bc1e6851e802f 0x1b645238bb706a2) (w 0xbec63084fb00d2 0x82c07a8619020e 0x2d7426284230896 0x82c65481271712)) (q (w 0x46400b8b890846 0x5045c4400b8016 0xbd410582ff0ed6 0x1314211844b11e2) (w 0x8d408c80170016 0x5e069844a8017 0xb612a81390ba5 0x15ea033c1d10152)))) (q (q (q (w 0xae2034c51b071e 0x172c2b5407f8266 0x2e7449c4097828e 0x2c6134810e8153) (w 0xea2069c1c70475 0x28940a489750e9e 0x10440ad872f0e52 0x5a45c6867f049e)) (q (w 0x60405281170146 0x3d60b2812b01e6 0x28e42e083db007d 0x3d600580f4807f) (w 0x7d207fc81101ad 0x59c56587270e7e 0x19fc0b2800b0146 0x64a083c12b022e))) (q (q (w 0x43e0f681e70386 0x258433c8269007d 0x1ca43a787270e7e 0x25408784131596) (w 0x14c4244837b020e 0x1c9c394873f0e9e 0x3d40b381811596 0x28c08b812b02ca)) (q (w 0x3d6093867f0016 0x43a083c4d30399 0x1d0404c85e106f6 0x7600e85ce8133) (w 0x7440998cd90bf5 0x79c0e1810f0402 0x24e40e6412383da 0x34c09989da8283)))))) (q (q (q (q (q (w 0x7440eb8cd900da 0x16d2069c1e70282 0x7cc0f7876b0436 0x17ca069c76101a6) (w 0x2c1a0a0c3f70caa 0x1dc0a041498826 0x7442b88d2e8283 0x176c3b581390322)) (q (w 0x7cc3b5415b8bba 0x58e03b83a882bb 0x56a0c8cc2f0ed5 0x56e2ee85db02ba) (w 0xb5406b8a8d0bf5 0x54407b8a0482bb 0x176c11e876b01da 0x4cc03640ed8bba))) (q (q (w 0x70c087820103a2 0x34a087c91703da 0x34e28a81e702b6 0x55e0ab8aaf00f1) (w 0x86c3b5834d0a82 0xadc09681310ae6 0x1ed43d68abf0572 0x524240412d8a2a)) (q (w 0x1df4028890f0e0a 0x2e740ab80348263 0x4c43ce85bd0af6 0x135453a838d025a) (w 0xd6208851501a6 0x1b5c098c5651281 0x1cd40a4c72912d2 0x2142e1850714f6)))) (q (q (q (w 0x245c0ae8095006a 0x104408c812719d2 0x3cc09780f5014a 0x2c0518167022e) (w 0x36c034824a806b 0xae40888cd905b2 0x48401486d9143e 0x2c09680ed0d8a)) (q (w 0x9ac0c240698a2a 0x248c19a833104d2 0x4c206dc5070d22 0x26f439a872912d2) (w 0x141c134826b03be 0x135c25180e481db 0x104c0768a811722 0x2142e180db0b86))) (q (q (w 0x43c0ae809500d2 0x4640938ce9122e 0x4bc07a8167006a 0x2c051811701e6) (w 0x20dc07e82b6806b 0x1be40a0406985aa 0x640628db081b7 0x245c0f3836b0842)) (q (w 0x24946bd401985aa 0x46460e8d0501ae 0x36c2062c2d50016 0x30dc06bc285054e) (w 0x90c06b806a81cb 0xb54072406b85aa 0x368c3ce810681af 0x6b449f872712c2))))) (q (q (q (q (w 0x1ac67680d70332 0x35e12c8b1e80d7 0x66555801900d5 0x127426a86750f39) (w 0x51400c88370452 0x19fc052808501ae 0x59409581170146 0x123200cc00b018a)) (q (w 0x1b8405880dd067e 0xd7412e83a1140a 0x1ae4112406b8a5a 0x29fc05889370bda) (w 0x1dfc34189c50e82 0xc44035877d0ef6 0x41404580bd0c9e 0x104408b812f0232))) (q (q (w 0x2740a280a50146 0x45c33f8181012a 0xc44058406b8256 0x31639486d71596) (w 0x47408d89c50e85 0x1a9c062873502de 0xf0c03883a10de6 0x214287812f0f3a)) (q (w 0x4ac20881170cfe 0x163c37e84c081af 0x1dfc48780c514fe 0x104406b877d0ef6) (w 0x21404a809d0a1e 0x45c051867f014a 0x1ac52b812f0256 0x2c01a816506ba)))) (q (q (q (w 0x3fc08c40198032 0xafa035c0190016 0x3a41f780a704a2 0x66c2aa86d90852) (w 0x51201bc349006e 0x27608b812b013a 0x2ac0b74037806e 0x31405e873500ae)) (q (w 0xe8402084130116 0x28e408c84d305ce 0x143c09781dd08ae 0x22020c12b010a) (w 0x148c13581bf0622 0x243c0298099045e 0x774020877d0ef6 0x21400580a3025e))) (q (q (w 0x27408b80950256 0x64035803714ae 0x23fa004c165006a 0x2409340198386) (w 0x79c03f85fa8013 0x245c0ae403785aa 0x10601b8ce90fc2 0x9ec24883bb0309)) (q (w 0x4bc39489a908b2 0x6ec080816c80a7 0x1aac58a8c11008e 0x51412d81a500a6) (w 0x19a40ae8267012a 0x1c41c681190d4e 0x104408b835d0786 0x21428a800b0146))))))) (q (q (q (q (q (q (w 0x21428a8761122e 0x16f408b85c30b8a 0x14e01a8009014a 0x290c0a28d050231) (w 0x15e08b80690b0a 0xf0c04f86f301cd 0x4bc2b480698992 0x141c6f7831b137a)) (q (w 0x13542088a81030e 0x15c04289b9014a 0x1dfc47a86d514fe 0xdc020877d0ef6) (w 0x2c05181170012 0xe941c3403780a6 0x2c418882f30a46 0x1ca422c86d701e2))) (q (q (w 0x1bcc1d085070822 0x2cbc0b140418786 0x2c43ab87010d7e 0x10439a874f0636) (w 0x104412e838d0742 0x31e2020c5070f3a 0xe3419280770632 0x15a402040578786)) (q (w 0x1e740698085025e 0x2c05181170012 0x7840d44041812a 0x14405e898901be) (w 0x1c14051808b18a2 0x13543be87850d86 0x19b43534051814a 0x30440f581c1008e)))) (q (q (q (w 0x4140a2825b034a 0x1ab408b835d0232 0x144080852d0efa 0x294208877b08b2) (w 0x2401a80d30146 0xdc02080950016 0x10a023c0a500a6 0x1a8c0df825b034a)) (q (w 0x11640b0826b0906 0x21428389b90636 0x1df43bd88f5008e 0x14c01b80950082) (w 0x45c05180a50822 0x49c01a800b025e 0x15c02c80da806f 0x1b6447f4041871a))) (q (q (w 0xd245178b61143e 0x11e18884448087 0x267a021c5150085 0x1b62028c04307ce) (w 0x10e02180510bba 0x1460e181ed08dd 0x472029cbc50239 0x29fc4df8673035e)) (q (w 0x1dfc48788f50daa 0x170c029877d0ef6 0x11a029c2690826 0x2f1402081850946) (w 0x1ca44b4877f0ea2 0x26e439a892911ea 0x331404580bd00a6 0x9a4209812f028a))))) (q (q (q (q (w 0x6944ab404784d6 0x9a40238091004e 0x102013c5070b86 0x135c39386bf165e) (w 0x1a0c54087570ea2 0x104c07f8095004e 0x45c097835d0246 0x10c04285070146)) (q (w 0x2401b8119024e 0x612004c00b006a 0x2e2c004400b8702 0x4e40f982008013) (w 0xd66c48200804f 0x9ac0d485650a4d 0x260048126806f 0x110c24080b70c19))) (q (q (w 0x11e21183688083 0x6a2029c1c31639 0x280c4c481e10956 0x9a413587050d86) (w 0xb1c48087d50ede 0x25d46194057817a 0x48452881c70d8e 0x24442e8891d028a)) (q (w 0x49c02b858502ca 0x22c05282c7017a 0x2408480950146 0x74c2ca40578232) (w 0x247409e8a1f0372 0x1662e885151222 0x45200cc1ed0031 0x1ae09381ed0386)))) (q (q (q (w 0x2f4004810903fa 0x28c02b8061012a 0x1de0b281190116 0x1dc08c8059024d) (w 0x70c238405780ae 0x71c48e405983da 0x153446181d300ef 0xd4c517807680ff)) (q (w 0x2bca03bc21904a6 0x174428a807f0772 0x9ec18881848123 0x1b0c4e288190a52) (w 0x24043b78769121e 0x240d284110212 0x46204cc0a5028a 0x25402b8099020a))) (q (q (w 0x2660c081650146 0x1fc04884a100dd 0x29405181090232 0x1da037c0090132) (w 0x208c17c85850942 0x5140048109025e 0x1bc08c85d11222 0x1be05180950132)) (q (w 0x51402c84a105f1 0x424097819501de 0x2c944a040778012 0x1bc03b811880ff) (w 0x15e051809500ae 0x102c01ac03509f5 0xb2037c1c303da 0xd82016c133122a)))))) (q (q (q (q (q (w 0x118c1fc830d0662 0x16e02d82f70dfe 0x1b5c350808f006d 0x1ca44b4897f045e) (w 0x6944ca8988806f 0x118401d831107fa 0x9a413584c9030a 0xee2088507025e)) (q (w 0x1a840478a2905ed 0x5843ab876f0e4e 0x1c3c39a838d0076 0x424097878b006e) (w 0x29420880850a0e 0x2fc5e9403b8012 0x1ba03bc2cf0956 0x127425081ed00a6))) (q (q (w 0x27e44e0864c80a7 0x42409780530e1a 0x214283811904d2 0x249a029c009012a) (w 0x6a401186530956 0x4bc02983110632 0xcbc13582690076 0x184c01b877b0e6a)) (q (w 0x2142838109012a 0x69c38540238012 0x14e2d1803b859a 0x2404a81090046) (w 0x12ac05f82788047 0x28a43284091859e 0x1dec3938769065e 0x141c36b87570e6a)))) (q (q (q (w 0x276254870c8133 0x9dc19786c30ca5 0x8bc0cf87350ef6 0x105c20a834108fe) (w 0x244097815f0132 0x424283809d012a 0x25408480530012 0x25bc51440538012)) (q (w 0x12b40d482f7088e 0x8c0294099882e 0x8e02b80a3010a 0x12a43b786a100b5) (w 0x9d41398a931516 0x28c084812f017e 0x9ac13486130a0e 0x168431a40538012))) (q (q (w 0x14c51284430b46 0x1b9c084812f0bd2 0x184c0a487350426 0x14e00485070146) (w 0x84c4a0819f00b5 0x12a439385a3016e 0x19e45d686e70e6a 0x5245c880770eae)) (q (w 0x2c7408c405b8a0e 0x7b420780bd0116 0x16c2098411014a 0x242f4812f0212) (w 0xb3c255870880ef 0x2642548340814f 0x67c23f80a7034e 0x105c20a807700fe))))) (q (q (q (q (w 0x42409785e900b6 0x14c00480850a0e 0x25401180f302d2 0x8e02b80850146) (w 0x240848b550a51 0xdc03d804080a7 0x1ca406689a912d2 0x12fc2cb8629011e)) (q (w 0x28c04a812f12fe 0x240848023022e 0x1a941748a8e806f 0x2dc22240418786) (w 0x20c19281b30632 0x9ac188848280af 0x12ac05f8091088a 0x1c1402084af00ae))) (q (q (w 0x1dbc0cf81a7121e 0x1dec0af89030e16 0x25409780370e9e 0x8c08b85970146) (w 0x38a011c0090212 0x174428a840b0a9a 0x15e0de891c806f 0x33c1f4816b1689)) (q (w 0xc8c036817b0ece 0x12c024878706f2 0x12620581db0a9e 0x10643ce88190039) (w 0x2e74111401d92c2 0xbc2a3824d0a2e 0x4ec00b402f8a9e 0x76c01385d9049a)))) (q (q (q (w 0x153c20589d1037a 0x6f401a40179222 0xdb4689403583b6 0x278c00b8129040a) (w 0x1dac0e5825f07de 0x124205803503de 0x76c01385d90a9e 0xba00bc023037a)) (q (w 0x76c01385d902ee 0x80c085402f837a 0x1fd41ad815300b2 0x30bc10d82b70022) (w 0x82c32385d30ed6 0x174c00740358012 0x7ec2d38066801f 0x166063816a8093))) (q (q (w 0x2b7a02dc5a301a9 0x2b04504877b17b6 0x1de004810880cf 0xc0203dc00902b1) (w 0x240bc407f8012 0x23e00482a88107 0x1a0a004c0090055 0x67c186841f0162)) (q (w 0x286429285230682 0xf4c560402b921e 0x64c03780728123 0x76c0f68051163a) (w 0xf8c49c40518846 0x1b641a5876b12d6 0x108c10585d3001e 0x67c1bf800480df)))))))) (q (q (q (q (q (q (q (w 0xec38589330012 0x1bc0b2812b0006 0x1603b812700a2 0xd430c80110169) (w 0x140a2882302ca 0x49c01184230232 0x1603b809502be 0x9c01682490321)) (q (w 0x67c3bd80908023 0x1c2c13889330012 0x59409580030076 0x2540978023086e) (w 0xd6042807702be 0x1460de81db0021 0x1ce44ff80ab0d15 0x1da2037c0f3066e))) (q (q (w 0x18b4399876f0142 0x47c581866280e7 0x102c2ad804b00aa 0x15609e814e8097) (w 0x14da02cc51b00b1 0x1642bd805516ee 0x174c00781210ed6 0x3c0758292801f)) (q (w 0x1dba007c2a10046 0x240401d81430056 0x3cc0078585122a 0x14404285070096) (w 0x1dc04a8127006a 0x232007c023025e 0x174c090860704c2 0xae2ad840b0b0a)))) (q (q (q (w 0x2fc409f81350159 0x115418f83230406 0xac04080b9011e 0xae20580510b0a) (w 0x243c0478cd30a45 0x1ba025c9010ede 0x141c007804b0056 0x14420c84d5010a)) (q (w 0x1dc04a8127006a 0x3e0ee80a50046 0x1af41bd826b028d 0x16f42e6857f0d06) (w 0x16a410a876f0ed2 0x1274658862d0106 0xf0a015c12700ee 0x4dc3be88f51bde))) (q (q (w 0x168403984a700b6 0x5140d288231bd6 0x135420c802b001e 0x141c093802300a2) (w 0xd400280a5010a 0x4bc03b809502be 0x2d140a840058232 0x82c11e876b031a)) (q (w 0x3e211819d041a 0x5e0118017005d 0x1e742e5800b012d 0x2cc00b84d50832) (w 0x1d1435e81050116 0x1da40cf877b0d86 0x1c2c138876f0ee2 0x59409581811202))))) (q (q (q (q (w 0x3c05284371222 0x2540af8127000a 0x2e011812f00ee 0x2ddc658807f08a9) (w 0x15ec09e8029006e 0x16140b285150ba2 0x8c00581451046 0x1403b8095024e)) (q (w 0x124402540058232 0x4bc082808b0166 0x8cc0a2876f0d86 0x1dc453f8041024e) (w 0x57c481876912c2 0x1dc04a81170b2e 0x16f4645400b8046 0x135420c8a6f042a))) (q (q (w 0x12740ed8cb10aee 0x49c0058407014a 0x1d1401f812b0a2a 0x25843b88a7f0076) (w 0x1c2c0cf89030ed2 0x1dc0af81170b2e 0x1ec08c8023012a 0x12741104005800a)) (q (w 0x25fc3a086290ad6 0x3dc1e28a1e8017 0x9243b5400f8416 0x7b458e4017804e) (w 0x71c00b40238386 0x9e1378004802f 0x322014c8110009 0x140d881ad1962)))) (q (q (q (w 0xbe07c80048057 0x30a01acd0b0bad 0xf4658891512ee 0x74c017813f0196) (w 0x274428a88c30072 0xee002840b0a9a 0x2ab201ecd050009 0x153401780130172)) (q (w 0x17403640138816 0x1d201fc0051962 0x245411b834f1b5e 0x14540ce81130416) (w 0x10600284230ba2 0x112c03a84c300bd 0x12e00284231a6a 0x63c0c9815513d9))) (q (q (w 0x1404489d680a3 0xa5c130804e80ab 0x3e408981c5035a 0x13e0028283010e) (w 0x764148821f00a1 0x169c12b405183de 0x8744ed851d17d6 0x5600a800480b3)) (q (w 0x166002802d00b1 0xe202ec40909f5 0xe62a68021064e 0x4602c81c70021) (w 0x36201cc0390009 0xfa01bc585006e 0x8fc0f8824105a6 0x6f4623403f800a)))))) (q (q (q (q (q (w 0x1202cc00503b6 0xa6c002405f853a 0x1ce168800480df 0x1203fc0270181) (w 0x9c136408381a2 0x2265f68004810f 0x12046cbeb0009 0x91c002408f994e)) (q (w 0x2566c680048123 0x1204bc1a10009 0x25dc002409986d6 0x29e19380048143) (w 0x12012c0270049 0x8fc00240278226 0x2b605780048157 0x12057c1f10009))) (q (q (w 0x1d400240b187ea 0x86010800480eb 0x12059c2890009 0x11c002400d801a) (w 0x11e0de8618800b 0x2d610a8073056d 0x1fe400687f500e9 0xaf449280b2801b)) (q (w 0x6f4024802d011a 0x1cc10a82bc8093 0x46016801103d2 0x123c5cd83430275) (w 0xb609c854d199e 0x14541d180a9145d 0x4ec0864073880e 0x186469a80b10a2e)))) (q (q (q (w 0xe0c2b540a9837a 0x16002893c8167 0xae415b81331b39 0x1543b540b7811a) (w 0x4ac0018c9080ab 0x2e4407940b980ee 0xa408c40bd8146 0x8e0118118817f)) (q (w 0x1cd43bd80e11581 0x4ac0b280030016 0x141c0f681c30022 0x1dc22b8127010a) (w 0x1dbc18980248183 0x168c2d087050306 0x98c05e8b711526 0x104c28380f302d2))) (q (q (w 0x9603b80a30942 0x1bc0078c7500a9 0x960ee80250232 0x5f465886d900b9) (w 0x3c0478c750112 0x108c013802b00de 0x49c04280250232 0x32007c0c1017e)) (q (w 0x135c033400d8846 0xc9417b83c30d6a 0x1dc09784a7094a 0x134c47a8c96804b) (w 0x21434480b90ede 0xc01280770256 0x141c006812b02ca 0x9c08c8423010a))))) (q (q (q (q (w 0x37ac06080bf0846 0x1dc042800f028a 0x1114019847a801b 0x16c38286bd0176) (w 0x19441e1876f0ed2 0x4bc03b84a10826 0x1b540d7852e804b 0x17343be877b11ea)) (q (w 0x6dc0434027978a 0x2ec0a68a89013e 0x23d434182cb02ea 0x1dd419286e10e0a) (w 0x19441e183a10ede 0x4bc03b8deb0a0e 0x104c2508027013a 0x3405180770a0e))) (q (q (w 0x22c060800f028a 0x360428457017e 0x3cc53d80950e69 0x46403b806f009e) (w 0x440ed812b0006 0x340528127010a 0x23d42e48070801f 0x2b04033877d0d76)) (q (w 0xa0465180f28057 0x2c10087351b12 0x4ac0de80850a0e 0x1dc0ed800302ca) (w 0x2c269802a8017 0x37ac09581650006 0x16400781450092 0x3405280850a0e)))) (q (q (q (w 0x462005c077024e 0x14a007c0f3015a 0x89c2b58ac1045a 0x1da4004874512c2) (w 0x141c03282c90ee2 0x2603b81650256 0x4bc25484ab0649 0x2cc51e402b80ee)) (q (w 0x1dbc3b887050e8a 0x1bcc004802b0d12 0x1e2c0b2812b0a0e 0xf0c03b80a30822) (w 0x29405184110f16 0x2c09380110006 0xf0a004c085001a 0x1dc097800b80b6))) (q (q (w 0xbc03180f28067 0x1da43c2896119de 0x12605284d50ede 0x4bc25384a50ced) (w 0xb2c019404f80ee 0x173402786290c5a 0xce03b804900ca 0x3cc01780150231)) (q (w 0x1e743be88f514f6 0x2940488cb10066 0xcc05a8cb0802b 0x14bc6f78068805f) (w 0x1a0c36a85130636 0x1e743be877b11ea 0x15a400a8145005e 0x29426a84190a0e))))))) (q (q (q (q (q (q (w 0x1aec0334015825e 0x1dec4bf80650062 0x4ac0b280031582 0x49c0428507002a) (w 0x34052800909aa 0x3a001c077025e 0xc05184a1123e 0x29400484d5010a)) (q (w 0x92007c077001a 0x2741c28a6f0b46 0x22c10881730dee 0x21428385cd001e) (w 0x128405c85690832 0x2426a80030146 0x3e03b800d014a 0x1b545dc81250571))) (q (q (w 0x16e43ce82c10ef6 0x28c2508127001e 0x34052800909aa 0x21a007c0770006) (w 0x11ec04f8385000e 0x1da40b086bd1772 0xe8432886f30ede 0x135420c8085026e)) (q (w 0x1dc09784a1014a 0x24c189800a800f 0x9c003877b12fe 0x3c0a28deb013a) (w 0x28c25080b90ad2 0x2420c84d50006 0x214283800d014a 0x1522001c077025e)))) (q (q (q (w 0x1cc22a81650612 0x2340cc85d90986 0x2bc05580a70582 0x1dc0418003007e) (w 0xa003c1270232 0x25c0364009807a 0x145c0fd81f90276 0x11c69a80a90162)) (q (w 0x3182005c1bd00ae 0x12c00286190986 0x2c00140058846 0x26451f400d824e) (w 0x32c42248c910142 0x4ac26a8013093a 0x134052814b06f2 0xf401a840b0076))) (q (q (w 0x3400380030a9a 0x104002400f80ee 0x160078003001a 0xc007851700e9) (w 0x28ba009c13f0c32 0x1e0404085bd06a6 0x6c55680dd01f6 0x3c00280a50026)) (q (w 0x46400680070006 0x46401c8002800b 0x440288170800f 0xc010805f0ba2) (w 0x1a1c0328362801b 0x248404d807f0ee2 0x19e404e8a250956 0x5940c081ff0872))))) (q (q (q (q (w 0x1044080800d0256 0x28c00380f302d2 0x4bc01180a5000a 0xa003c11900ee) (w 0x1940c5400d923a 0x25543b88b4703c6 0x27439789210d26 0x240a280450872)) (q (w 0x3409581650302 0x1c04580a30bd2 0x640b480f30386 0x1dc09780050006) (w 0x44093400d8232 0xb40ea876a801f 0xadc15c822b124a 0x1f0432882c1078e))) (q (q (w 0x59409580650c56 0x28c004800f024e 0x1dc09780050006 0xf0c0d1802a8023) (w 0x1c1440c8529147a 0x443b78769121e 0x1405180a50822 0x5940068009028a)) (q (w 0x15b2009c00f0302 0x118431f80010312 0x1a0c3a2881908ba 0x1dbc3b887690f0a) (w 0x294208808b0022 0x3c0c081650256 0xcb400280a30622 0x1534009830906e2)))) (q (q (q (w 0x1c006840b0006 0x19401586fa8003 0x24844aa8771187a 0x11421c84a90e5e) (w 0x4079816903fe 0x514007812b02ca 0x22c05185e90012 0x340528005000e)) (q (w 0x1c02000c11900ee 0x1e0528a3d003a 0x1c1c02d86eb0585 0x22c0228b7102fe) (w 0x28c00084a10bd2 0x1dc09780050b42 0x2401480068013 0x51401b80f302d2))) (q (q (w 0x17a40b2858d1222 0x425080030a5a 0x1e03b80050146 0xdc2004c0610005) (w 0x28f4184840b0772 0x18a43b787050f0a 0x153400280a30942 0x2403b80a50006)) (q (w 0x1dba001c0070002 0x28c25086291932 0x4003800302d2 0x608c8077000a) (w 0x403d4003822e 0x464003c03d000b 0x3603e80a48013 0x16d452e821b002d)))))) (q (q (q (w 0x1405b81e50a2a 0x2adc160822a801f 0x96c00785bd1306 0xc03b8009028a) (w 0xe8a007c127000a 0x29426a83c919de 0x51428a8437080e 0x3c1ae81270012)) (q (w 0x4bc0018077000a 0x28c006800e8023 0xc09780770022 0x340218118801b) (w 0x40c48e400d800a 0x7c0514011800a 0x3403c80f30022 0x1dc000800f0012))) (q (q (w 0x4ac004c1190006 0x3e0358004801b 0xb2416584d90ced 0x96c04e8ab7090a) (w 0x3c0528007028a 0x49c33f800b0146 0xc03b812f0302 0x240028001001a)) (q (w 0x1d041ef8c0e800f 0x2adc3a782c90596 0x19fc0a2825b1662 0x1dc097800d0006) (w 0x1c01e80090002 0x119000a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h89 h108 h112 h114 h122 h123 h125 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u95 := (R u31 Z1534 31)
  have u29 := (R u63 (R u32 (R u31 Z1538 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1541 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1543 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1544 31) 32) 63)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472821 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3976,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1000,Z2043,Z2904⟩,⟨⟨(R u71 Z312 71),(R Z4065 u27 27),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1307,(R Z2302 u61 61),Z3386⟩,⟨Z527,(R u65 Z1682 65),(R u112 (R Z2486 u108 108) 112),Z3707⟩,⟨(R u1 Z795 1),Z1869,(R Z2751 u125 125),Z3885⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3996,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1053 u69 69),(R u57 Z2083 57),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z396 65),(R (R Z4087 u29 29) u60 60),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1409,Z2335,Z3495⟩,⟨(R Z578 u108 108),Z1724,(R u50 Z2551 50),Z3756⟩,⟨Z856,(R u6 Z1912 6),(R u50 Z2770 50),(R Z3912 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4020,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1100 70),(R (R Z2140 u44 44) u58 58),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z442,Z4121,Z442,Z442⟩,Z1481,Z2365,Z3564⟩,⟨(R Z630 u69 69),Z1774,(R Z2641 u123 123),Z3803⟩,⟨(R (R Z924 u23 23) u27 27),(R u70 Z1950 70),(R u63 Z2808 63),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4043,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1202,(R (R Z2194 u44 44) u59 59),Z3335⟩,⟨⟨(R (R Z495 u15 15) u27 27),Z4158,(R (R Z495 u15 15) u27 27),(R (R Z495 u15 15) u27 27)⟩,(R Z1531 u96 96),(R u112 Z2412 112),Z3645⟩,⟨(R u70 Z679 70),(R (R Z1820 u44 44) u52 52),(R Z2695 u114 114),Z3854⟩,⟨(R Z972 u28 28),(R u71 Z1994 71),(R Z2854 u127 127),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R Z1025 u5 5) u23 23) u29 29),(R u112 Z2051 112),Z2909⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4071 u27 27),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1319 u89 89) u122 122),Z2309,Z3425⟩,⟨(R (R Z553 u28 28) u44 44),Z1693,(R u57 (R u50 Z2493 50) 57),Z3713⟩,⟨(R u1 Z809 1),Z1880,Z2755,Z3897⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4005,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1069 6),(R u121 Z2100 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z409 65),Z4104,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1416,Z2346,Z3508⟩,⟨(R (R (R Z601 u5 5) u15 15) u29 29),(R Z1744 u114 114),(R (R u50 Z2566 50) u58 58),Z3776⟩,⟨Z866,(R u6 Z1920 6),Z2783,Z3918⟩⟩,⟨⟨⟨Z164,Z4027,Z164,Z164⟩,(R u71 Z1139 71),Z2161,(R u112 Z3307 112)⟩,⟨⟨Z454,Z4128,Z454,Z454⟩,(R u32 Z1496 32),(R u112 Z2369 112),Z3570⟩,⟨(R u6 Z651 6),Z1780,(R Z2646 u123 123),Z3824⟩,⟨Z929,(R u7 Z1962 7),Z2818,Z3942⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4048 u27 27),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1225 57),Z2209,Z3351⟩,⟨⟨Z504,Z4163,Z504,Z504⟩,(R u32 Z1601 32),Z2421,Z3654⟩,⟨(R u71 Z721 71),Z1826,Z2700,Z3873⟩,⟨(R (R Z976 u28 28) u52 52),(R u71 Z2002 71),Z2859,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3986 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1035,(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4075 u27 27),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R (R Z1370 u89 89) u95 95) u123 123),Z2320,Z3436⟩,⟨Z558,(R u50 Z1701 50),(R u57 Z2502 57),Z3719⟩,⟨(R u65 Z830 65),Z1886,(R u50 Z2760 50),Z3904⟩⟩,⟨⟨⟨Z88,(R Z4009 u60 60),Z88,Z88⟩,(R u6 Z1077 6),(R u121 Z2107 121),Z3198⟩,⟨⟨Z422,(R Z4110 u60 60),Z422,Z422⟩,(R Z1424 u96 96),(R u112 Z2356 112),Z3514⟩,⟨Z612,Z1749,(R (R Z2616 u52 52) u59 59),Z3783⟩,⟨Z882,(R u6 Z1925 6),Z2794,Z3922⟩⟩,⟨⟨⟨Z190,Z4032,Z190,Z190⟩,(R u71 Z1152 71),(R (R Z2167 u108 108) u122 122),Z3319⟩,⟨⟨Z463,Z4135,Z463,Z463⟩,Z1512,Z2380,Z3617⟩,⟨(R u70 Z664 70),Z1789,Z2681,Z3828⟩,⟨Z937,(R u7 Z1971 7),Z2833,Z3946⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),Z4053,(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23)⟩,Z1274,(R (R Z2219 u108 108) u123 123),Z3373⟩,⟨Z512,(R u1 Z1653 1),(R u112 Z2469 112),Z3661⟩,⟨(R Z735 u95 95),(R Z1846 u108 108),Z2729,Z3877⟩,⟨Z987,Z2011,(R (R Z2884 u52 52) u64 64),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1043,(R u57 Z2076 57),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z373 1),(R Z4081 u29 29),(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R (R Z1374 u89 89) u95 95) u123 123),(R Z2327 u125 125),Z3443⟩,⟨Z565,(R u50 Z1710 50),(R u121 Z2529 121),Z3735⟩,⟨Z845,(R Z1900 u69 69),(R u50 Z2765 50),Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4015,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1093 70),Z2122,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z433,Z4117,Z433,Z433⟩,(R (R (R Z1477 u89 89) u95 95) u125 125),Z2360,Z3521⟩,⟨Z622,Z1760,Z2624,Z3789⟩,⟨(R Z897 u114 114),(R u70 Z1944 70),(R Z2804 u114 114),Z3930⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4037,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u32 Z1178 32),Z2181,Z3325⟩,⟨⟨Z472,Z4153,Z472,Z472⟩,Z1517,(R u63 Z2399 63),Z3632⟩,⟨(R u70 Z673 70),Z1797,Z2691,Z3835⟩,⟨Z947,(R u7 Z1977 7),Z2839,(R Z3950 u27 27)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4059,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1292 u28 28) u58 58),Z2276,Z3380⟩,⟨Z521,(R u65 Z1675 65),(R u112 (R Z2482 u108 108) 112),Z3689⟩,⟨(R u112 Z772 112),(R Z1851 u108 108),Z2745,Z3881⟩,⟨Z993,(R Z2035 u48 48),Z2891,Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3979,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1001,(R u112 Z2045 112),Z2906⟩,⟨⟨(R u71 Z313 71),(R Z4066 u27 27),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1312,Z2304,Z3388⟩,⟨(R Z548 u28 28),(R u65 Z1684 65),(R u112 (R Z2487 u108 108) 112),Z3708⟩,⟨(R u1 Z800 1),(R Z1874 u5 5),(R Z2752 u125 125),Z3886⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3998,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1057,(R u121 Z2093 121),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u65 Z399 65),(R Z4088 u29 29),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1410,Z2336,Z3500⟩,⟨(R Z579 u108 108),Z1730,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3757⟩,⟨(R u50 Z858 50),(R u6 Z1914 6),(R u50 Z2771 50),Z3915⟩⟩,⟨⟨⟨Z141,Z4021,Z141,Z141⟩,(R u70 Z1102 70),(R (R Z2141 u44 44) u58 58),Z3301⟩,⟨⟨Z443,Z4123,Z443,Z443⟩,(R u32 Z1492 32),(R u112 Z2366 112),Z3566⟩,⟨Z633,Z1775,(R Z2642 u123 123),Z3805⟩,⟨Z925,(R u70 Z1951 70),(R u63 Z2811 63),Z3935⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4044,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1210 u96 96),(R (R Z2195 u44 44) u59 59),Z3337⟩,⟨⟨(R (R Z500 u15 15) u27 27),(R Z4159 u60 60),(R (R Z500 u15 15) u27 27),(R (R Z500 u15 15) u27 27)⟩,(R Z1533 u96 96),(R u112 Z2413 112),Z3651⟩,⟨Z682,(R (R Z1823 u44 44) u52 52),(R Z2696 u114 114),Z3861⟩,⟨(R (R Z973 u28 28) u52 52),(R u71 Z1997 71),(R Z2856 u127 127),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3983,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1031,(R u112 Z2054 112),Z2910⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4072 u27 27),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1320 u89 89) u122 122),Z2313,Z3427⟩,⟨Z554,Z1695,(R u57 (R u50 Z2496 50) 57),Z3715⟩,⟨(R u65 Z821 65),Z1881,Z2757,Z3899⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4006,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1071 6),(R u121 Z2102 121),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z412 65),Z4107,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1417,Z2348,Z3509⟩,⟨Z607,(R Z1745 u114 114),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3778⟩,⟨Z872,(R u6 Z1921 6),Z2787,Z3919⟩⟩,⟨⟨⟨Z187,Z4028,Z187,Z187⟩,(R u71 Z1142 71),(R (R Z2164 u108 108) u122 122),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z457,(R Z4129 u60 60),Z457,Z457⟩,(R u32 Z1497 32),(R u112 Z2371 112),Z3613⟩,⟨(R u6 Z653 6),Z1783,Z2678,Z3825⟩,⟨Z931,(R u7 Z1965 7),(R u63 Z2820 63),Z3943⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4049 u29 29),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1226 57),Z2211,Z3353⟩,⟨⟨Z506,(R Z4165 u60 60),Z506,Z506⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2434 u127 127),Z3656⟩,⟨(R u71 Z723 71),Z1828,(R Z2721 u61 61),Z3874⟩,⟨(R (R Z977 u28 28) u52 52),(R u71 Z2003 71),(R (R Z2880 u52 52) u64 64),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3987 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1037,(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4078 u29 29),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R (R Z1371 u89 89) u95 95) u123 123),(R Z2323 u125 125),Z3437⟩,⟨Z559,Z1704,(R u57 Z2503 57),Z3721⟩,⟨(R u65 Z834 65),Z1890,Z2761,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4010 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1086 70),(R u121 Z2109 121),Z3199⟩,⟨⟨Z424,Z4111,Z424,Z424⟩,(R Z1427 u96 96),(R u112 Z2357 112),Z3515⟩,⟨Z616,Z1751,(R (R Z2618 u52 52) u59 59),Z3784⟩,⟨Z892,(R u70 Z1938 70),(R Z2800 u114 114),Z3927⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4033 u27 27),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1155 71),(R Z2168 u122 122),Z3320⟩,⟨⟨Z466,Z4136,Z466,Z466⟩,Z1513,Z2382,Z3619⟩,⟨(R u70 Z667 70),Z1794,Z2682,Z3829⟩,⟨Z939,(R u7 Z1973 7),Z2835,Z3947⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4054,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1275,(R (R Z2220 u108 108) u123 123),Z3375⟩,⟨Z513,Z1661,(R u112 Z2475 112),Z3663⟩,⟨Z739,(R Z1847 u108 108),Z2730,Z3878⟩,⟨Z990,Z2017,(R (R Z2885 u52 52) u64 64),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3993,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1045,(R u57 Z2078 57),Z3096⟩,⟨⟨(R u1 Z376 1),(R Z4084 u29 29),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1403,(R Z2328 u125 125),Z3456⟩,⟨Z570,Z1715,(R u121 Z2531 121),Z3739⟩,⟨Z847,(R Z1901 u69 69),(R u50 Z2766 50),(R Z3909 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4016,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1095 70),Z2126,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z434,Z4118,Z434,Z434⟩,(R (R Z1478 u95 95) u125 125),Z2361,Z3524⟩,⟨Z625,Z1763,Z2627,Z3791⟩,⟨Z898,(R u70 Z1946 70),(R Z2805 u114 114),Z3931⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4038,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1181 32),Z2188,Z3328⟩,⟨⟨Z473,Z4154,Z473,Z473⟩,Z1525,(R (R Z2404 u15 15) u48 48),Z3633⟩,⟨(R u70 Z674 70),Z1798,Z2692,Z3837⟩,⟨Z948,(R u7 Z1978 7),Z2844,(R Z3951 u29 29)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4060 u60 60),(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1293 u28 28) u58 58),(R Z2297 u61 61),Z3382⟩,⟨Z522,(R u65 Z1676 65),(R u112 (R Z2483 u108 108) 112),Z3690⟩,⟨(R u112 Z778 112),Z1852,(R Z2747 u125 125),Z3882⟩,⟨Z994,Z2038,Z2896,(R Z3973 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3980,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1002,(R u112 Z2048 112),Z2907⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4067 u27 27),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1317 u89 89) u122 122),Z2306,Z3390⟩,⟨(R (R Z550 u28 28) u44 44),(R u65 Z1685 65),Z2488,Z3710⟩,⟨(R u1 Z804 1),(R Z1875 u5 5),Z2753,Z3895⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4003,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1060 6),(R u121 Z2096 121),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u65 Z403 65),Z4102,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1411,Z2337,Z3501⟩,⟨Z580,(R Z1742 u114 114),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3763⟩,⟨(R u50 Z860 50),(R u6 Z1915 6),Z2781,Z3916⟩⟩,⟨⟨⟨Z161,Z4023,Z161,Z161⟩,(R u70 Z1103 70),(R Z2142 u58 58),(R u112 Z3302 112)⟩,⟨⟨Z450,Z4126,Z450,Z450⟩,(R u32 Z1493 32),(R u112 Z2367 112),Z3568⟩,⟨(R u6 Z638 6),Z1777,(R Z2644 u123 123),Z3806⟩,⟨Z926,Z1952,(R u63 Z2814 63),Z3936⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4045 u60 60),(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1213 u96 96),(R Z2196 u59 59),Z3339⟩,⟨⟨Z501,Z4160,Z501,Z501⟩,(R u32 (R u31 Z1589 31) 32),(R u112 Z2415 112),Z3652⟩,⟨(R u71 Z714 71),(R (R Z1824 u44 44) u52 52),(R Z2697 u114 114),Z3866⟩,⟨(R Z974 u52 52),(R u71 Z1999 71),(R Z2857 u127 127),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3984,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1032,Z2060,Z2911⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4073 u27 27),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1321 u122 122),Z2315,Z3433⟩,⟨Z555,(R u50 Z1696 50),(R u57 (R u50 Z2497 50) 57),Z3716⟩,⟨(R u65 Z824 65),Z1883,(R u50 Z2758 50),Z3901⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4007,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1074 6),(R u121 Z2104 121),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z417 u89 89),Z4108,(R Z417 u89 89),(R Z417 u89 89)⟩,Z1421,(R Z2351 u48 48),Z3510⟩,⟨Z609,Z1746,Z2594,Z3780⟩,⟨Z873,(R u6 Z1923 6),Z2788,Z3920⟩⟩,⟨⟨⟨Z188,(R Z4029 u60 60),Z188,Z188⟩,(R u71 Z1146 71),(R Z2165 u108 108),Z3317⟩,⟨⟨Z459,Z4130,Z459,Z459⟩,Z1499,Z2372,Z3615⟩,⟨Z656,Z1784,Z2679,Z3826⟩,⟨Z933,(R u7 Z1967 7),(R u63 Z2823 63),Z3944⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4051,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1237 u27 27) u29 29),Z2214,Z3357⟩,⟨Z507,(R u1 Z1644 1),(R u112 Z2463 112),Z3658⟩,⟨(R u71 Z727 71),Z1829,(R Z2722 u61 61),Z3875⟩,⟨Z981,(R u71 Z2004 71),(R (R Z2881 u52 52) u64 64),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3988 u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,(R u57 Z2072 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4079 u29 29),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1372 u89 89) u123 123),(R Z2325 u125 125),Z3439⟩,⟨Z561,(R u50 Z1705 50),(R u121 Z2525 121),Z3722⟩,⟨(R u65 Z837 65),Z1892,Z2762,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4011,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1089 70),Z2112,Z3200⟩,⟨⟨Z425,Z4113,Z425,Z425⟩,Z1462,(R u112 Z2358 112),Z3517⟩,⟨Z618,Z1752,(R (R Z2619 u52 52) u59 59),Z3786⟩,⟨(R Z894 u114 114),(R u70 Z1940 70),(R Z2801 u114 114),Z3928⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4034 u29 29),(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1158 u95 95),(R (R Z2169 u108 108) u122 122),Z3321⟩,⟨⟨Z468,(R Z4137 u60 60),Z468,Z468⟩,Z1514,(R u63 Z2394 63),Z3620⟩,⟨(R u70 Z668 70),Z1795,Z2683,Z3830⟩,⟨Z942,(R u7 Z1974 7),Z2836,Z3948⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4057,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1277,(R (R Z2221 u108 108) u123 123),Z3376⟩,⟨Z516,(R u65 Z1670 65),(R u112 Z2477 112),Z3665⟩,⟨(R u32 Z751 32),(R Z1849 u108 108),Z2736,Z3879⟩,⟨Z991,Z2023,Z2886,Z3970⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3994,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1048,(R u57 Z2080 57),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u1 Z379 1),(R Z4085 u29 29),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1404,Z2329,Z3458⟩,⟨(R Z575 u108 108),Z1720,(R u121 Z2532 121),Z3746⟩,⟨(R u50 Z849 50),(R Z1902 u69 69),Z2767,(R Z3910 u27 27)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4017 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1097 70),Z2135,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z437,Z4119,Z437,Z437⟩,(R (R Z1479 u89 89) u125 125),Z2362,Z3557⟩,⟨(R Z627 u69 69),Z1768,Z2630,Z3792⟩,⟨Z902,(R u70 Z1947 70),Z2806,Z3932⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4039,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1193,(R (R Z2191 u44 44) u59 59),Z3331⟩,⟨⟨Z474,(R Z4155 u60 60),Z474,Z474⟩,Z1526,(R u112 Z2409 112),Z3642⟩,⟨(R u70 Z676 70),Z1799,Z2693,Z3839⟩,⟨Z951,(R u71 Z1991 71),Z2845,(R Z3952 u29 29)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4061,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1295 u28 28) u58 58),(R Z2299 u61 61),Z3384⟩,⟨Z524,(R u65 Z1679 65),(R u112 (R Z2484 u108 108) 112),Z3691⟩,⟨(R Z786 u96 96),Z1860,(R Z2748 u125 125),Z3883⟩,⟨Z998,(R u112 Z2039 112),Z2897,(R Z3974 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3981,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1004,Z2049,Z2908⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4068 u27 27),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1318 u89 89) u122 122),Z2307,Z3417⟩,⟨(R (R Z551 u28 28) u44 44),Z1687,(R u57 (R u50 Z2490 50) 57),Z3712⟩,⟨(R u1 Z806 1),(R Z1876 u5 5),(R u50 Z2754 50),Z3896⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4004,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1063 6),(R u121 Z2098 121),Z3158⟩,⟨⟨(R u65 Z405 65),Z4103,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1415,Z2339,Z3505⟩,⟨Z587,(R Z1743 u114 114),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3775⟩,⟨(R u50 Z863 50),(R u6 Z1918 6),Z2782,Z3917⟩⟩,⟨⟨⟨Z163,Z4026,Z163,Z163⟩,Z1105,(R (R Z2143 u44 44) u58 58),(R u112 Z3304 112)⟩,⟨⟨Z451,Z4127,Z451,Z451⟩,(R u32 Z1494 32),(R u112 Z2368 112),Z3569⟩,⟨(R u6 Z642 6),Z1778,(R Z2645 u123 123),Z3823⟩,⟨Z928,Z1958,(R u63 Z2817 63),Z3941⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4046,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1215 u96 96),Z2207,Z3341⟩,⟨⟨Z503,(R Z4162 u60 60),Z503,Z503⟩,(R u32 (R u31 Z1595 31) 32),Z2419,Z3653⟩,⟨(R u71 Z717 71),(R (R Z1825 u44 44) u52 52),(R Z2699 u114 114),Z3868⟩,⟨(R (R Z975 u28 28) u52 52),(R u71 Z2000 71),(R Z2858 u127 127),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3985 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1034,Z2064,(R u57 Z2926 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z4074 u27 27) u60 60),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1356,Z2317,Z3434⟩,⟨Z556,(R u50 Z1699 50),(R u57 Z2499 57),Z3718⟩,⟨(R u65 Z828 65),Z1884,(R u50 Z2759 50),Z3902⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4008,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1076 6),(R u121 Z2106 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z421,Z4109,Z421,Z421⟩,(R Z1422 u96 96),(R Z2353 u48 48),Z3512⟩,⟨Z610,Z1748,(R (R Z2615 u52 52) u59 59),Z3782⟩,⟨Z876,(R u6 Z1924 6),Z2793,Z3921⟩⟩,⟨⟨⟨Z189,Z4030,Z189,Z189⟩,(R u71 Z1148 71),(R (R Z2166 u108 108) u122 122),Z3318⟩,⟨⟨Z460,Z4134,Z460,Z460⟩,Z1500,Z2374,Z3616⟩,⟨(R u70 Z661 70),Z1786,Z2680,Z3827⟩,⟨Z935,(R u7 Z1968 7),(R Z2829 u23 23),Z3945⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4052,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1269,(R (R Z2217 u108 108) u123 123),Z3372⟩,⟨Z510,(R u1 Z1647 1),(R u112 Z2464 112),Z3660⟩,⟨(R u71 Z730 71),Z1837,(R Z2726 u61 61),Z3876⟩,⟨Z986,Z2005,(R Z2883 u64 64),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1041,(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨⟨Z368,(R Z4080 u29 29),Z368,Z368⟩,(R (R Z1373 u95 95) u123 123),(R Z2326 u125 125),Z3441⟩,⟨Z564,(R u50 Z1707 50),(R u121 Z2528 121),Z3733⟩,⟨(R Z840 u89 89),Z1895,(R u50 Z2764 50),Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4012,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1091 70),Z2117,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z431,Z4114,Z431,Z431⟩,(R (R (R Z1476 u89 89) u95 95) u125 125),(R u112 Z2359 112),Z3519⟩,⟨Z619,Z1754,Z2623,Z3787⟩,⟨(R Z896 u114 114),(R u70 Z1941 70),(R Z2802 u114 114),Z3929⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4036,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1163,Z2170,Z3322⟩,⟨⟨Z469,Z4138,Z469,Z469⟩,Z1516,(R u63 Z2396 63),Z3623⟩,⟨(R u70 Z670 70),Z1796,Z2690,Z3833⟩,⟨Z945,(R u7 Z1976 7),Z2838,(R Z3949 u27 27)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4058,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1291 u28 28) u58 58),(R Z2222 u123 123),Z3378⟩,⟨Z519,(R u65 Z1673 65),(R u112 Z2481 112),Z3670⟩,⟨(R u112 Z769 112),(R Z1850 u108 108),Z2742,Z3880⟩,⟨Z992,(R Z2033 u48 48),Z2890,Z3971⟩⟩⟩,⟨⟨⟨⟨Z35,Z3995,Z35,Z35⟩,(R Z1051 u69 69),(R u57 Z2081 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u1 Z385 1),(R Z4086 u29 29),(R u1 Z385 1),(R u1 Z385 1)⟩,Z1405,Z2334,Z3491⟩,⟨(R Z577 u108 108),Z1721,(R Z2537 u114 114),Z3749⟩,⟨(R u50 Z854 50),(R u6 Z1909 6),Z2768,(R Z3911 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4018 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1099 70),(R (R Z2138 u44 44) u58 58),(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨Z440,(R Z4120 u60 60),Z440,Z440⟩,(R (R (R Z1480 u89 89) u95 95) u125 125),Z2363,Z3563⟩,⟨(R Z628 u69 69),Z1769,Z2636,Z3801⟩,⟨(R (R Z919 u23 23) u27 27),(R u70 Z1949 70),Z2807,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4042,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1196,(R (R Z2193 u44 44) u59 59),Z3333⟩,⟨⟨Z478,Z4156,Z478,Z478⟩,(R Z1528 u96 96),(R u112 Z2410 112),Z3644⟩,⟨(R u70 Z677 70),Z1800,(R Z2694 u114 114),Z3840⟩,⟨Z952,(R u71 Z1993 71),(R Z2853 u127 127),Z3955⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4063 u27 27) u29 29),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1306,(R Z2301 u61 61),Z3385⟩,⟨Z526,(R u65 Z1681 65),(R u112 Z2485 112),Z3696⟩,⟨Z792,Z1866,(R Z2750 u125 125),Z3884⟩,⟨Z999,(R u112 Z2042 112),Z2902,Z3975⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
