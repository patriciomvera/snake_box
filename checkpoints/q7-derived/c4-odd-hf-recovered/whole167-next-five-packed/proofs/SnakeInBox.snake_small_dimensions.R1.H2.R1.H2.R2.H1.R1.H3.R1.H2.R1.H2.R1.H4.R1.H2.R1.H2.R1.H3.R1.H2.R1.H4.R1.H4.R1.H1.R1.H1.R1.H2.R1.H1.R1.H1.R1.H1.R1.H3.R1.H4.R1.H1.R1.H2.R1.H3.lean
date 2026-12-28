import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2195390 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3506559) (lf 548899) (lf 548899)) (lf 0x7482c41520a5) (lf 6241755205) (lf 61030076833839)) (node (node (lf 139273) (lf 12215001142) (lf 139273) (lf 139273)) (lf 0x26003101700b0050010) (lf 16711950553) (lf 0xf907a03a01b00b8)) (node (node (lf 0x1b00b804c8258128088) (lf 0x7303800cc060) (lf 0x1b00b804c8258128088) (lf 0x1b00b804c8258128088)) (lf 0x7c82e416e099) (lf 8523604047) (lf 3408153)) (node (lf 10805829785) (lf 13356277955) (lf 16712016103) (lf 3359063))) (node (node (node (lf 565253) (lf 14630469637) (lf 565253) (lf 565253)) (lf 0x5d82b41560a3) (lf 5436465223) (lf 0x7783ac1ce0cf)) (node (node (lf 14161191059) (lf 16912621692) (lf 14161191059) (lf 14161191059)) (lf 417811) (lf 0x6f836c1a609b) (lf 2089087)) (node (node (lf 0x5d827c136093) (lf 0x7e03c00f8070) (lf 0x5d827c136093) (lf 0x5d827c136093)) (lf 0x5e82ec16609b) (lf 0x16003081780b8050) (lf 3457321)) (node (lf 15235113123) (lf 6912860231) (lf 0x7783b41d60cb) (lf 3490145))) (node (node (node (lf 11342651529) (lf 1187847) (lf 11342651529) (lf 11342651529)) (lf 4094009381) (lf 16040714439) (lf 0x17003881b80d8050)) (node (node (lf 85771907383428) (lf 0x6d02a00b4028) (lf 85771907383428) (lf 85771907383428)) (lf 4094107669) (lf 8389402717) (lf 3219847)) (node (lf 10805813403) (lf 12685107373) (lf 0xe106f03701b00a0) (lf 3408183)) (node (lf 30239724216359) (lf 15638143185) (lf 8389533805) (lf 3457387))) (node (node (node (lf 253969) (lf 15436144742) (lf 253969) (lf 253969)) (lf 4228259887) (lf 0x1e00e00688338198090) (lf 3031090)) (node (node (lf 0xb604c025c124086) (lf 0x7f02d80fc036) (lf 0xb604c025c124086) (lf 0xb604c025c124086)) (lf 0x5c02dc1640a6) (lf 0xfc07003741b409c) (lf 3244301)) (node (lf 6375596059) (lf 0x27c07e01f80e805c01e) (lf 0xb301b80ce046) (lf 3547567)) (node (lf 0x7382dc14e0a3) (lf 0x7583341960c3) (lf 0xfc07803b41d40ac) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 1106053) (lf 1597573) (lf 1597573)) (lf 0x1d00b805802a414c0a4) (lf 13758980293) (lf 69826438291503)) (node (node (lf 1187977) (lf 14630920282) (lf 1187977) (lf 1187977)) (lf 0x7882c415e0ad) (lf 0x7c03801b2098) (lf 0xbe01f40d803c)) (node (node (lf 32437539397651) (lf 0x7e03800f8060) (lf 32437539397651) (lf 32437539397651)) (lf 0x7c82e4152099) (lf 0x7f83841be0db) (lf 3162395)) (node (lf 15100813469) (lf 13624729795) (lf 0x7c83c41d20a9) (lf 3490135))) (node (node (node (lf 1613957) (lf 15435874309) (lf 1613957) (lf 1613957)) (lf 0x7582bc1560a3) (lf 7449731147) (lf 0x7f83bc1ce0cf)) (node (node (lf 12013756563) (lf 0x5b026006c018) (lf 12013756563) (lf 12013756563)) (lf 3959840803) (lf 0xde06e036c1a409a) (lf 0xbf01fc0bc03e)) (node (node (lf 0xba04f0270136092) (lf 0x7f03f00fc07c) (lf 0xba04f0270136092) (lf 0xba04f0270136092)) (lf 0x5e02ec16409a) (lf 0x16003081780a0020) (lf 3244331)) (node (lf 303139) (lf 15503843527) (lf 0xee07603ac1c40ca) (lf 3424613))) (node (node (node (lf 630801) (lf 10201653272) (lf 630801) (lf 630801)) (lf 11611234469) (lf 62128917192783) (lf 0x17003881b00a0030)) (node (node (lf 1677910035) (lf 0x7802a00e0028) (lf 1677910035) (lf 1677910035)) (lf 0x13401c00c8048014) (lf 8389369933) (lf 3350935)) (node (lf 12684894365) (lf 0x7e82f417609d) (lf 15772475619) (lf 3522871)) (node (lf 56628540137507) (lf 0xe806c0318188088) (lf 68727060930605) (lf 3375473))) (node (node (node (lf 0x21c04e0170078020006) (lf 16107233392) (lf 0x21c04e0170078020006) (lf 0x21c04e0170078020006)) (lf 4228243495) (lf 22817767492) (lf 1859795)) (node (node (lf 18143619768341) (lf 0x7502e80d403a) (lf 18143619768341) (lf 18143619768341)) (lf 0x5b82c814c096) (lf 6510338139) (lf 3211535)) (node (lf 10805829787) (lf 12685025441) (lf 0x7783a41ce0e3) (lf 3244363)) (node (lf 0x1cc0b6057029c144086) (lf 0x75836c19e0cb) (lf 1957999) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 10200743941) (lf 1335443) (lf 1335443)) (lf 0x1d00b805802a4148088) (lf 14832771277) (lf 0x7883bc1d60cf)) (node (node (lf 1204243) (lf 15436226662) (lf 1204243) (lf 1204243)) (lf 0x7882c415a0a9) (lf 0x15a02f01700b601a) (lf 0x7e83d41da0dd)) (node (node (lf 0x23403a00f0070036012) (lf 16644882534) (lf 0x23403a00f0070036012) (lf 0x23403a00f0070036012)) (lf 34638710399003) (lf 0x7f837c1b60cf) (lf 3178785)) (node (lf 2617548835) (lf 5167947843) (lf 1925227) (lf 3440987))) (node (node (node (lf 319495) (lf 16107044869) (lf 319495) (lf 319495)) (lf 0xea05702b01560a2) (lf 14027448523) (lf 0x1e00ef075039819c0ae)) (node (node (lf 1677893651) (lf 0x7302600cc018) (lf 1677893651) (lf 1677893651)) (lf 12282388627) (lf 1810525) (lf 2089198)) (node (lf 2214830107) (lf 1548349) (lf 0x70837c1ba0a1) (lf 3309873)) (node (lf 368677) (lf 13356277897) (lf 0xee07583881940aa) (lf 3359079))) (node (node (node (lf 1679505) (lf 12214919222) (lf 1679505) (lf 1679505)) (lf 15906250925) (lf 14027448525) (lf 0x7883b41a20b1)) (node (node (lf 2080563219) (lf 0x5d02d8074036) (lf 2080563219) (lf 2080563219)) (lf 34638441930775) (lf 0x7e83841ba0db) (lf 3514795)) (node (lf 14832607389) (lf 34638576148527) (lf 15772442787) (lf 3440955)) (node (lf 96218610196643) (lf 58829979623499) (lf 0x7e83c41da0eb) (lf 3482023))) (node (node (node (lf 1302663) (lf 16912539772) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 0xaa0170088014) (lf 16980582645)) (node (node (lf 0x23003800c8058028008) (lf 0x7f02e80fc03a) (lf 0x23003800c8058028008) (lf 0x23003800c8058028008)) (lf 31339772715033) (lf 8523620447) (lf 3326223)) (node (lf 14966579355) (lf 12617973920) (lf 0xee074039c1c40c6) (lf 3244369)) (node (lf 0x25003801800a404c024) (lf 1679437) (lf 62129856929839) (lf 3473789)))) (node (node (node (node (lf 1089541) (lf 12214255621) (lf 1089541) (lf 1089541)) (lf 58827831861283) (lf 15906611405) (lf 0x7883bc1ce0af)) (node (node (lf 3422740499) (lf 16107315312) (lf 3422740499) (lf 3422740499)) (lf 1466419) (lf 0x6f83741b60cb) (lf 0x7e83d01d80bc)) (node (node (lf 0x5d827c13a09b) (lf 16644915306) (lf 0x5d827c13a09b) (lf 0x5d827c13a09b)) (lf 0x27403e01e00ec06401a) (lf 0xfe070037c1b409e) (lf 3227943)) (node (lf 11476967587) (lf 0x660314184084) (lf 0x16a03701b00d604a) (lf 3342687))) (node (node (node (lf 1368199) (lf 16912449541) (lf 1368199) (lf 1368199)) (lf 4094009387) (lf 13893198023) (lf 1974385)) (node (node (lf 204821) (lf 0x7e02600f8018) (lf 204821) (lf 204821)) (lf 3825623077) (lf 6241869901) (lf 17114710238)) (node (lf 2214830101) (lf 68723570860077) (lf 0x7083741b20a1) (lf 3473717)) (node (lf 94569074278532) (lf 14564253833) (lf 8389501035) (lf 3539303))) (node (node (node (lf 1417373) (lf 14630838362) (lf 1417373) (lf 1417373)) (lf 0x1d80bc05802b41540a4) (lf 15101206733) (lf 0x1e20ee07603a01a00b0)) (node (node (lf 0x5b826412e093) (lf 0x7502d80d4036) (lf 0x5b826412e093) (lf 0x5b826412e093)) (lf 0x26c03e01c00dc064026) (lf 0x7e83841ba0cd) (lf 3211529)) (node (lf 4228128799) (lf 69823216705567) (lf 23891640356) (lf 3162431)) (node (lf 0x7382bc1520a7) (lf 0x29406a0270130096042) (lf 0x7e83b41d60ad) (lf 3424627))) (node (node (node (lf 1695903) (lf 10201735192) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 22952001558) (lf 0x7c83a41b20b9)) (node (node (lf 0x6c82e4132095) (lf 0x7803680e005a) (lf 0x6c82e4132095) (lf 0x6c82e4132095)) (lf 12416639129) (lf 6376087631) (lf 3162391)) (node (lf 53328528793625) (lf 1597507) (lf 0xee073838818c0a6) (lf 3424597)) (node (lf 0x7482a414e0a5) (lf 7315497035) (lf 69826572574799) (lf 3383707))))) (node (node (node (node (node (lf 0x204042011004800c004) (lf 57349) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 0x7482e41520a5) (lf 7315497029) (lf 69826438324303)) (node (node (lf 270353) (lf 12482723857) (lf 270353) (lf 270353)) (lf 0x26007001880b8058010) (lf 15101272217) (lf 0x7c83a01b00b8)) (node (node (lf 0x1b00b8050026412c088) (lf 0x7503800d4060) (lf 0x1b00b8050026412c088) (lf 0x1b00b8050026412c088)) (lf 12416524441) (lf 8523603999) (lf 3424537)) (node (lf 0x70828413e099) (lf 13624713411) (lf 0x7c83a41ce0a9) (lf 3408215))) (node (node (node (lf 1122437) (lf 14630821978) (lf 1122437) (lf 1122437)) (lf 0x7582b41560a3) (lf 6376005711) (lf 0x7783ac1ce0af)) (node (node (lf 10403111059) (lf 17046683665) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 0x6f836c19609b) (lf 69826438225983)) (node (node (lf 0x6d827c136093) (lf 0x7f03c00fc070) (lf 0x6d827c136093) (lf 0x6d827c136093)) (lf 0x5e82ec15609b) (lf 0x2c006102f01700a0020) (lf 3522857)) (node (lf 0x1c40b205502981480a3) (lf 0x28c066027011c084006) (lf 0x7783b41d60ab) (lf 3514795))) (node (node (node (lf 0x150098048022410c084) (lf 1105937) (lf 0x150098048022410c084) (lf 0x150098048022410c084)) (lf 7315365933) (lf 16040845519) (lf 0x17003881b80d8030)) (node (node (lf 85772108734596) (lf 0x7002a00c0028) (lf 85772108734596) (lf 85772108734596)) (lf 3825508373) (lf 6510321693) (lf 3227907)) (node (lf 12684861595) (lf 12685107357) (lf 0xe106f03701a00a0) (lf 3424567)) (node (lf 56628003282983) (lf 0xe806c034018c0c4) (lf 7584194637) (lf 3342701))) (node (node (node (lf 385041) (lf 15704342535) (lf 385041) (lf 385041)) (lf 7449485359) (lf 14698569923) (lf 2007267)) (node (node (lf 0xb604f026012e086) (lf 0x6d02e80b403a) (lf 0xb604f026012e086) (lf 0xb604f026012e086)) (lf 0x5c02dc164096) (lf 0xfc06e836819809c) (lf 3260685)) (node (lf 4228112407) (lf 0x27c07e01f80d805c01e) (lf 0xb301b80ce026) (lf 3342663)) (node (lf 0x7382dc15e0a7) (lf 0x75836c19a0cb) (lf 0xf007683a81980ac) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 1187845) (lf 1204359) (lf 1204359)) (lf 0x1d00b00548298148088) (lf 14832738507) (lf 0x5b80e006f035019809c02e)) (node (node (lf 1319057) (lf 15033171985) (lf 1319057) (lf 1319057)) (lf 11879702697) (lf 1794139) (lf 0xbe01f40b803c)) (node (node (lf 50031738724379) (lf 0x7f03800fc060) (lf 50031738724379) (lf 50031738724379)) (lf 0xf805c82d8150098) (lf 0x70837c1b609f) (lf 3195163)) (node (lf 15100813465) (lf 15235342531) (lf 16175145129) (lf 3539287))) (node (node (node (lf 1105927) (lf 15436128358) (lf 1105927) (lf 1105927)) (lf 0x7582ec15e0ab) (lf 6375989319) (lf 0x7f83bc1ce0af)) (node (node (lf 14161240211) (lf 0x5d0260074018) (lf 14161240211) (lf 14161240211)) (lf 3959840787) (lf 0xde06e036c19409a) (lf 0x17e03f81b80bc03e)) (node (lf 0xda04f0270136092) (lf 0x5e02ec15409a) (lf 0x16003081700a0020) (lf 3375405)) (node (lf 3020234789) (lf 0x73833c18e0c3) (lf 0xee07603ac1c40aa) (lf 3457381))) (node (node (node (lf 0x21804c0160070020004) (lf 11274616839) (lf 0x21804c0160070020004) (lf 0x21804c0160070020004)) (lf 12684992683) (lf 62128917192781) (lf 0x7883bc1da0e9)) (node (node (lf 30238650343447) (lf 16644374568) (lf 30238650343447) (lf 30238650343447)) (lf 0x13401e00c8048014) (lf 8389369885) (lf 3416479)) (node (lf 14832378013) (lf 16980091053) (lf 15504007363) (lf 3178809)) (node (lf 56628540203047) (lf 0xe806c034018c088) (lf 8389501005) (lf 3408241))) (node (node (node (lf 1302673) (lf 2031623) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 22817767444) (lf 1859763)) (node (node (lf 0xc805c02a009) (lf 0x7802e80e003a) (lf 0xc805c02a009) (lf 0xc805c02a009)) (lf 1515577) (lf 53332690034767) (lf 3244303)) (node (lf 10805829783) (lf 12416589985) (lf 0x74839c1c60a7) (lf 3293515)) (node (lf 1384489) (lf 0x75836c1960c3) (lf 62129856929895) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 10201636888) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 15906513101) (lf 0x7883bc1d60af)) (node (node (lf 1812111379) (lf 15704342545) (lf 1812111379) (lf 1812111379)) (lf 16174686381) (lf 0x15a02e016c09401a) (lf 0x7e83d41da0bd)) (node (node (lf 0x23405a00f0070036012) (lf 0x7e03980f8066) (lf 0x23405a00f0070036012) (lf 0x23405a00f0070036012)) (lf 34638576115755) (lf 0x7f837c1b609f) (lf 3211553)) (node (lf 3422871587) (lf 565315) (lf 61030211084363) (lf 3490139))) (node (node (node (lf 581639) (lf 16107217008) (lf 581639) (lf 581639)) (lf 0xea05d02b81580ab) (lf 14027448519) (lf 0x1fc0f007783a819c0ae)) (node (node (lf 1946329107) (lf 0x7502600d4018) (lf 1946329107) (lf 1946329107)) (lf 12550824099) (lf 6510321755) (lf 2089182)) (node (lf 1946378261) (lf 4094124077) (lf 0x70837c1b20a1) (lf 3375413)) (node (lf 95119098552483) (lf 14564335815) (lf 1941613) (lf 3408231))) (node (node (node (lf 1286277) (lf 12482723847) (lf 1286277) (lf 1286277)) (lf 12684992677) (lf 15101206735) (lf 0x7883a41a20b1)) (node (node (lf 3691175955) (lf 0x6d02d80b4036) (lf 3691175955) (lf 3691175955)) (lf 31339772698647) (lf 0x7083741b609d) (lf 3547567)) (node (lf 0x1b80bc0500274134094) (lf 34638576148511) (lf 0xea073038c1840a2) (lf 3522875)) (node (lf 0x5b82a414e0a3) (lf 58829979639883) (lf 0x7883b41d60cd) (lf 3506545))) (node (node (node (lf 1433735) (lf 17046683655) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 6375923735) (lf 16913465589)) (node (node (lf 0x2300380100064028008) (lf 0x7003680c005a) (lf 0x2300380100064028008) (lf 0x2300380100064028008)) (lf 3825541145) (lf 6510338079) (lf 3391763)) (node (lf 14966579351) (lf 12617908384) (lf 0xee074039c1c40a6) (lf 3342673)) (node (lf 0x2500300148098048008) (lf 5436448843) (lf 69826572574823) (lf 3506557)))) (node (node (node (node (lf 73733) (lf 12214902838) (lf 73733) (lf 73733)) (lf 0x25403a01700b0056022) (lf 0x1d80dc06803341940c4) (lf 0x7f83c41de0cf)) (node (node (lf 3422773267) (lf 2031633) (lf 3422773267) (lf 3422773267)) (lf 450611) (lf 0x6f83741b609b) (lf 0x7e83d01b80bc)) (node (node (lf 0x6d827c13a09b) (lf 0x7e03a80f806a) (lf 0x6d827c13a09b) (lf 0x6d827c13a09b)) (lf 0x27403c01d80c805401a) (lf 0xfe070037c19c09e) (lf 3375401)) (node (lf 11476983971) (lf 1630279) (lf 0x16a03701b00d602a) (lf 3375457))) (node (node (node (lf 1630343) (lf 16912523388) (lf 1630343) (lf 1630343)) (lf 7315234859) (lf 14966972619) (lf 62129856946257)) (node (node (lf 237589) (lf 0x7f02600fc018) (lf 237589) (lf 237589)) (lf 4094058533) (lf 8389369947) (lf 3162371)) (node (lf 4093911069) (lf 8389107757) (lf 0x7083741a20a1) (lf 3506485)) (node (lf 94569275629700) (lf 15638077637) (lf 7315742797) (lf 3359083))) (node (node (node (lf 1679517) (lf 15033171975) (lf 1679517) (lf 1679517)) (lf 1433647) (lf 16174948557) (lf 0xf107703b01a00b0)) (node (node (lf 0x5b827c132097) (lf 0x7802d80e0036) (lf 0x5b827c132097) (lf 0x5b827c132097)) (lf 0x26c03e01c00dc064016) (lf 0x7e83841ba09d) (lf 3227913)) (node (lf 6375612447) (lf 69823216672815) (lf 23891312676) (lf 3277119)) (node (lf 0x7382dc1520a7) (lf 0x6d833c19a0cb) (lf 0x7e83c41da0cd) (lf 3473779))) (node (node (node (lf 1695919) (lf 11274616849) (lf 1695919) (lf 1695919)) (lf 0xee05802bc1540a6) (lf 22951804950) (lf 0x7c83d01d00d8)) (node (node (lf 0x1700a004c8258128088) (lf 16644784218) (lf 0x1700a004c8258128088) (lf 0x1700a004c8258128088)) (lf 16711622839) (lf 8523604059) (lf 3227927)) (node (lf 0x24002100f0070030010) (lf 4765294659) (lf 0x7c83c41d20e7) (lf 3473749)) (node (lf 97318121824393) (lf 5436448837) (lf 69826572574767) (lf 3408255))))) (node (node (node (node (node (lf 1204357) (lf 1105925) (lf 1204357) (lf 1204357)) (lf 0x7482e41620a9) (lf 7315628109) (lf 69826438324271)) (node (node (lf 401425) (lf 12483436602) (lf 401425) (lf 401425)) (lf 97318524526761) (lf 0x7c83841b2099) (lf 2072701)) (node (node (lf 0x1b00b80500264128088) (lf 0x7803800e0060) (lf 0x1b00b80500264128088) (lf 0x1b00b80500264128088)) (lf 16711622825) (lf 0x5780fc06002f816809c01e) (lf 3490073)) (node (lf 15100813471) (lf 14161584323) (lf 15638257833) (lf 3424599))) (node (node (node (lf 1220741) (lf 15033171973) (lf 1220741) (lf 1220741)) (lf 0x7582ec15a0ab) (lf 7449747535) (lf 0x7f83bc1d60cf)) (node (node (lf 12013723795) (lf 17046839422) (lf 12013723795) (lf 12013723795)) (lf 3691405347) (lf 0x6d834c19609b) (lf 0xbf01fc0dc05e)) (node (node (lf 0x6d82ec13e09b) (lf 16913465468) (lf 0x6d82ec13e09b) (lf 0x6d82ec13e09b)) (lf 0x5d82cc15609b) (lf 0x16003081780b8020) (lf 3162411)) (node (lf 1351717) (lf 13893165251) (lf 0x7683ac1960ab) (lf 3375461))) (node (node (node (lf 237585) (lf 1187975) (lf 237585) (lf 237585)) (lf 0x4b00d803c01800b4054024) (lf 0x1dc0de068033c1940c6) (lf 0x2e007103701b00a0030)) (node (node (lf 1237015) (lf 0x7302a00cc028) (lf 1237015) (lf 1237015)) (lf 0x13401e00e0064024) (lf 68725987057741) (lf 3260675)) (node (lf 14832345243) (lf 16980091067) (lf 0xe106f03601a00a0) (lf 3473719)) (node (lf 56628540153895) (lf 0xd80680318188088) (lf 7584194605) (lf 3285391))) (node (node (node (lf 647185) (lf 15704580202) (lf 647185) (lf 647185)) (lf 4228243499) (lf 14698569875) (lf 2007251)) (node (node (lf 0xb604f025c124086) (lf 0x7002e80c003a) (lf 0xb604f025c124086) (lf 0xb604f025c124086)) (lf 0xb805b82c814c096) (lf 0xfc070037419809c) (lf 3326221)) (node (lf 6375596055) (lf 12685090993) (lf 0xb3019c08c026) (lf 3162443)) (node (lf 0x16c0ae054029c144086) (lf 0x6d833c1960c3) (lf 0xfc07683a81980ac) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 1089553) (lf 1335431) (lf 1335431)) (lf 0x1d00b80548298148088) (lf 15906480331) (lf 0x7883bc1d60e7)) (node (node (lf 1450129) (lf 15033573472) (lf 1450129) (lf 1450129)) (lf 16174686383) (lf 52233044189211) (lf 0x17c03e81b00b803c)) (node (node (lf 50031738740763) (lf 0x7503980d4066) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 0x7f83841be0cf) (lf 3244315)) (node (lf 0x1c00a104f0270130090) (lf 0x1c40d206503181880c3) (lf 16712016041) (lf 3359067))) (node (node (node (lf 73735) (lf 15704342533) (lf 73735) (lf 73735)) (lf 0x7582ec1560a3) (lf 7449731143) (lf 0x1fc0f007783a81cc0ce)) (node (node (lf 0x1a40b204d0258128093) (lf 0x6d02600b4018) (lf 0x1a40b204d0258128093) (lf 0x1a40b204d0258128093)) (lf 12550856883) (lf 0xdc06d834819409a) (lf 0x17e03f81b80bc03e)) (node (lf 0xda05d0270136092) (lf 0xbc05d82c815409a) (lf 0x70837c1ba0d9) (lf 3178801)) (node (lf 3020234789) (lf 0xe6067031c184086) (lf 0xee07603ac1940aa) (lf 3506533))) (node (node (node (lf 1286289) (lf 11275395112) (lf 1286289) (lf 1286289)) (lf 15906218155) (lf 0x2a00600288138098010) (lf 0x7883bc1da0b1)) (node (node (lf 2080579607) (lf 0x7e02a00f8028) (lf 2080579607) (lf 2080579607)) (lf 0x13401e00e0048014) (lf 0x5700f806002e816809801c) (lf 3449251)) (node (lf 12684861589) (lf 16980091037) (lf 15504007331) (lf 3359035)) (node (lf 0x49806c02e014009c044006) (lf 0xe806c0340188088) (lf 8389500973) (lf 3441009))) (node (node (node (lf 1433745) (lf 2031751) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 22817570836) (lf 1728691)) (node (node (lf 0x23002000c8058028008) (lf 16644522042) (lf 0x23002000c8058028008) (lf 0x23002000c8058028008)) (lf 3825655849) (lf 69825498701915) (lf 3260687)) (node (lf 14966595743) (lf 0x5e02e01600a0) (lf 0x7783a41ce0a7) (lf 3178833)) (node (lf 26940786663461) (lf 0xda06703301960c2) (lf 69826572574827) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 11274616837) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 14832738501) (lf 0x7f83c41de0e7)) (node (node (lf 3422724115) (lf 15704662122) (lf 3422724115) (lf 3422724115)) (lf 16174686377) (lf 0x15a02f016c09401a) (lf 0x7e83b41ba0bd)) (node (node (lf 0x23405a01d007803801b) (lf 0x7f03980fc066) (lf 0x23405a01d007803801b) (lf 0x23405a01d007803801b)) (lf 34638576050203) (lf 0xfe070037c1b40ce) (lf 3244321)) (node (lf 3422904355) (lf 630853) (lf 61030211084331) (lf 3342685))) (node (node (node (lf 1122439) (lf 2031621) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 14966989007) (lf 0x1fc0f0077839819c0ae)) (node (node (lf 172051) (lf 0x7802600e0018) (lf 172051) (lf 172051)) (lf 12550824083) (lf 68725987057755) (lf 17114710238)) (node (lf 4093878299) (lf 4094124061) (lf 0x70837c1a20a1) (lf 3391797)) (node (lf 0xac0540294144084) (lf 14027382921) (lf 7584194667) (lf 3424615))) (node (node (node (lf 1417349) (lf 12483354682) (lf 1417349) (lf 1417349)) (lf 15906218149) (lf 16174948559) (lf 0xf107703b01d00d0)) (node (node (lf 3691241495) (lf 0x7002d80c0036) (lf 3691241495) (lf 3691241495)) (lf 34638307680279) (lf 0x7e83741b60cd) (lf 3383707)) (node (lf 1302559) (lf 69823216705591) (lf 7315431461) (lf 3178813)) (node (lf 0x7382a414e0a3) (lf 58829979607107) (lf 0x7883b41d60ad) (lf 3359091))) (node (node (node (lf 1695879) (lf 17046757502) (lf 1695879) (lf 1695879)) (lf 11745452199) (lf 22952001606) (lf 0x7c83d41d20b9)) (node (node (lf 0x6c8284132097) (lf 0x7303680cc05a) (lf 0x6c8284132097) (lf 0x6c8284132097)) (lf 0x13801c80d8050018) (lf 69825498701903) (lf 3490067)) (node (lf 0xde050027c134096) (lf 12349472928) (lf 0xe8073838818c0a6) (lf 3375445)) (node (lf 0x2500380148098048008) (lf 5167996997) (lf 62129856897103) (lf 3539325)))) (node (node (node (node (lf 172037) (lf 12482723845) (lf 172037) (lf 172037)) (lf 0x5d82bc15a0ab) (lf 1695823) (lf 0x7f83c41de0af)) (node (node (lf 0x22403200d0058028013) (lf 2031761) (lf 0x22403200d0058028013) (lf 0x22403200d0058028013)) (lf 483379) (lf 0x6e836c1a60cb) (lf 0x7e83b01b80bc)) (node (node (lf 0x5d8274136093) (lf 0x7f03a80fc06a) (lf 0x5d8274136093) (lf 0x5d8274136093)) (lf 0x27403e01d80c805401a) (lf 1843297) (lf 3408169)) (node (lf 12013854883) (lf 5302181955) (lf 0x16a03701ac09402a) (lf 3408225))) (node (node (node (lf 1122313) (lf 17046683653) (lf 1122313) (lf 1122313)) (lf 4094042157) (lf 16040714443) (lf 62129856946225)) (node (node (lf 86321931657363) (lf 0x5b02a006c028) (lf 86321931657363) (lf 86321931657363)) (lf 4094058517) (lf 6241869853) (lf 3187075)) (node (lf 4093878293) (lf 8389107741) (lf 0xe106f03701b00d0) (lf 3522869)) (node (lf 1368103) (lf 15638143173) (lf 7315742765) (lf 3391851))) (node (node (node (lf 1679533) (lf 15033491552) (lf 1679533) (lf 1679533)) (lf 3288719403) (lf 0x7883841a20cd) (lf 0xf107703a01a00b0)) (node (node (lf 0x5b827c12e093) (lf 16644489270) (lf 0x5b827c12e093) (lf 0x5b827c12e093)) (lf 0x26c03801b80c804c016) (lf 0xfc07003741b40cc) (lf 3178765)) (node (lf 2080595991) (lf 69823216672799) (lf 0xb201b0088024) (lf 3309887)) (node (lf 0x5b82bc14e0a3) (lf 0x75833c19a0cb) (lf 0x7e83c41da0ad) (lf 3506547))) (node (node (node (lf 0xce0570278120086) (lf 11275477032) (lf 0xce0570278120086) (lf 0xce0570278120086)) (lf 1450033) (lf 0xab017808c016) (lf 0x7c83d01d00b8)) (node (node (lf 0x1b00a004c8258128088) (lf 0x7e03680f805a) (lf 0x1b00a004c8258128088) (lf 0x1b00a004c8258128088)) (lf 0x5c82dc152099) (lf 69825364451407) (lf 3277079)) (node (lf 0x2400600108078038010) (lf 5033730115) (lf 16175145191) (lf 3490133)) (node (lf 0x5c82a414e089) (lf 6241787981) (lf 69826438324327) (lf 3441023))))) (node (node (node (node (node (lf 1335429) (lf 1089543) (lf 1335429) (lf 1335429)) (lf 0x1700b00548298148088) (lf 14027432139) (lf 69826438291535)) (node (node (lf 663569) (lf 14630469649) (lf 663569) (lf 663569)) (lf 11879702701) (lf 16711884953) (lf 0xbe01f40d805c)) (node (node (lf 1269787) (lf 16644833376) (lf 1269787) (lf 1269787)) (lf 16711622809) (lf 0x70837c1b60cf) (lf 3522841)) (node (lf 10805813401) (lf 15235326147) (lf 16712081641) (lf 3473751))) (node (node (node (lf 1351813) (lf 15033475168) (lf 1351813) (lf 1351813)) (lf 0x5d82bc1560a3) (lf 5302214727) (lf 0x7f83bc1d60af)) (node (node (lf 14161207443) (lf 92369177608216) (lf 14161207443) (lf 14161207443)) (lf 3691405331) (lf 0xde06e036c1a40ca) (lf 0xbf01fc0dc03e)) (node (node (lf 0x6d82ec136093) (lf 17047683198) (lf 0x6d82ec136093) (lf 0x6d82ec136093)) (lf 0x5e02ec1640aa) (lf 0x2c006102f01700a0020) (lf 3195179)) (node (lf 2751766563) (lf 15503777987) (lf 0x7783ac1960ab) (lf 3391845))) (node (node (node (lf 368657) (lf 10200743943) (lf 368657) (lf 368657)) (lf 11879686315) (lf 1712209) (lf 0x17003881b80a0030)) (node (node (lf 30238247673875) (lf 0x7502a00d4028) (lf 30238247673875) (lf 30238247673875)) (lf 0x13401e00e0064014) (lf 68725987057693) (lf 3326211)) (node (lf 10805813397) (lf 0x7e82f41760ad) (lf 0xe106e03601a00a0) (lf 3506487)) (node (lf 56628003266595) (lf 0xe80680318188088) (lf 68727060930637) (lf 3309935))) (node (node (node (lf 253959) (lf 16107044871) (lf 253959) (lf 253959)) (lf 7449468971) (lf 6241689621) (lf 2007219)) (node (node (lf 1253401) (lf 0x7302e80cc03a) (lf 1253401) (lf 1253401)) (lf 0x5c02dc14c096) (lf 1826911) (lf 3162383)) (node (lf 6375858207) (lf 12685090977) (lf 0x166037019c08c026) (lf 3195211)) (node (lf 0x1cc0ae054029c144086) (lf 0x75833c1960c3) (lf 0xfc07803b41980ac) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 1187973) (lf 1597575) (lf 1597575)) (lf 0x1d00b805802a414c088) (lf 14027432133) (lf 0x7f83c41de0eb)) (node (node (lf 1712273) (lf 15435874321) (lf 1712273) (lf 1712273)) (lf 11879686313) (lf 0x15a02f01700b604a) (lf 0x17c03e81b00b803c)) (node (node (lf 50031738707987) (lf 0x7803980e0066) (lf 50031738707987) (lf 50031738707987)) (lf 34638710399019) (lf 0x7f83841be09f) (lf 3277083)) (node (lf 1335331) (lf 1613893) (lf 0xf807803a41cc0a8) (lf 3391835))) (node (node (node (lf 188423) (lf 15704563818) (lf 188423) (lf 188423)) (lf 0xba05702b01560a2) (lf 7449862223) (lf 0x1fc0f007783a81cc0ae)) (node (node (lf 1220629) (lf 0x7002600c0018) (lf 1220629) (lf 1220629)) (lf 12282388643) (lf 0xde06d834819409a) (lf 17114710238)) (node (lf 1286173) (lf 0x5d82c815409a) (lf 0x70837c1ba0d1) (lf 3211569)) (node (lf 335909) (lf 15637995717) (lf 0xec07583881940aa) (lf 3539301))) (node (node (node (lf 1417361) (lf 12214255623) (lf 1417361) (lf 1417361)) (lf 12685025453) (lf 0x2a00700288138098010) (lf 0x7883b41d20b1)) (node (node (lf 3691192343) (lf 0x7f02a00fc028) (lf 3691192343) (lf 3691192343)) (lf 1499191) (lf 0x7083741b60cd) (lf 3482023)) (node (lf 14832345237) (lf 0xfc05e82e815809c) (lf 15772442819) (lf 3391803)) (node (lf 0x4980cc02e014009c044006) (lf 1663051) (lf 0x5b00f807003681a809802c) (lf 3457393))) (node (node (node (lf 1695889) (lf 16912449543) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 0xaa0170088014) (lf 0x7a03881a40b2)) (node (node (lf 0x230038010006402c014) (lf 0x7e02e80f803a) (lf 0x230038010006402c014) (lf 0x230038010006402c014)) (lf 3825655833) (lf 6510338127) (lf 3293455)) (node (lf 10671579287) (lf 12617973936) (lf 0x77839c18e0a7) (lf 3211601)) (node (lf 22542605918217) (lf 0xea06703301960c2) (lf 62129856929871) (lf 3441021)))) (node (node (node (node (lf 0xc2051024810c084) (lf 11275378728) (lf 0xc2051024810c084) (lf 0xc2051024810c084)) (lf 58827831894059) (lf 15906480325) (lf 0x7883bc1ce0cf)) (node (node (lf 1812127763) (lf 16107044881) (lf 1812127763) (lf 1812127763)) (lf 0x1e00b105702b0150090) (lf 0x6f83741b60d3) (lf 0x7e83d01d80dc)) (node (node (lf 87421711769747) (lf 0x7803a80e006a) (lf 87421711769747) (lf 87421711769747)) (lf 0x27403e01e00ec06402a) (lf 0xe006f836819c09e) (lf 3277089)) (node (lf 11208532131) (lf 13758931139) (lf 59930564976683) (lf 3318163))) (node (node (node (lf 1237127) (lf 2031749) (lf 1237127) (lf 1237127)) (lf 3288703019) (lf 16040730831) (lf 0x1fc0ef075039819c0ae)) (node (node (lf 1946361877) (lf 16644243480) (lf 1946361877) (lf 1946361877)) (lf 0xba05b02cc144092) (lf 53332555816989) (lf 17114710238)) (node (lf 6241361947) (lf 8389107771) (lf 0x7083741b20d1) (lf 3424565)) (node (lf 92370051022980) (lf 15638143175) (lf 68727060930667) (lf 3457383))) (node (node (node (lf 1679493) (lf 14630469639) (lf 1679493) (lf 1679493)) (lf 15906349229) (lf 0x7883841a20cf) (lf 0xf107703b01d00b0)) (node (node (lf 0x45806c01e00c005c024006) (lf 0x7302d80cc036) (lf 0x45806c01e00c005c024006) (lf 0x45806c01e00c005c024006)) (lf 34638307581975) (lf 0x7e83741b609d) (lf 3178761)) (node (lf 2214846487) (lf 69823216705583) (lf 23891640388) (lf 3277117)) (node (lf 0x5b82bc1520a7) (lf 0x29405a0270130096042) (lf 0x7e83b41d60cd) (lf 3391859))) (node (node (node (lf 1433759) (lf 10200743953) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 0xab017808c016) (lf 0x7c83d41b20b9)) (node (node (lf 0x6c82e4132097) (lf 0x7503680d405a) (lf 0x6c82e4132097) (lf 0x6c82e4132097)) (lf 12416639145) (lf 69825498701855) (lf 3522835)) (node (lf 1318945) (lf 0x5e02e01600a0) (lf 0xee074039c18c0a6) (lf 3391829)) (node (lf 0x25003801800a4048008) (lf 6241755211) (lf 62129856897071) (lf 3359103)))) (node (node (node (node (lf 303109) (lf 12483338298) (lf 303109) (lf 303109)) (lf 0x7582bc15a0ab) (lf 5436465227) (lf 0x7f83bc1d60e7)) (node (node (lf 10134659219) (lf 16912449553) (lf 10134659219) (lf 10134659219)) (lf 417827) (lf 0x6e836c19609b) (lf 0xfd07a03b01b80bc)) (node (node (lf 0x6d82ec13a09b) (lf 16644964464) (lf 0x6d82ec13a09b) (lf 0x6d82ec13a09b)) (lf 0x5e82ec1660ab) (lf 53332690051153) (lf 3424553)) (node (lf 12013887651) (lf 6912794691) (lf 0x7783b41d60e3) (lf 3440993))) (node (node (node (lf 0x210018008002400c004) (lf 17046741118) (lf 0x210018008002400c004) (lf 0x210018008002400c004)) (lf 7315267629) (lf 14966972615) (lf 62129856716849)) (node (node (lf 83572884127876) (lf 0x5d02a0074028) (lf 83572884127876) (lf 83572884127876)) (lf 3422855189) (lf 6510321741) (lf 3195139)) (node (lf 6241624093) (lf 0x27807c01e80e805801c) (lf 0x1c20de06e03601a00a0) (lf 3359031)) (node (lf 56627600613411) (lf 15637979273) (lf 68726792478765) (lf 3441003))) (node (node (node (lf 0xcc0560270120084) (lf 15435874311) (lf 0xcc0560270120084) (lf 0xcc0560270120084)) (lf 3288719399) (lf 16175079633) (lf 0xf107603a01a00b0)) (node (node (lf 0x9e04c025c124086) (lf 0x7e02d80f8036) (lf 0x9e04c025c124086) (lf 0x9e04c025c124086)) (lf 0x5c82dc14e097) (lf 0xe006e836819809c) (lf 3195149)) (node (lf 4228112411) (lf 0x27c03f01d00d805c01e) (lf 1892455) (lf 3350935)) (node (lf 0x7382bc14e0a3) (lf 0x6d83341960c3) (lf 0xfc07803b41d40cc) (lf 3539315))) (node (node (node (lf 1187857) (lf 12214255633) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 0xab017808c016) (lf 0x7c83d01b00b8)) (node (node (lf 0x1b00b8050026412c094) (lf 0x7f03680fc05a) (lf 0x1b00b8050026412c094) (lf 0x1b00b8050026412c094)) (lf 0x7c82e416e0a9) (lf 69825364451359) (lf 3375385)) (node (lf 10805829789) (lf 5033746499) (lf 0x7883a41ce0a9) (lf 3539285)) (node (lf 0x7482e41520a7) (lf 7315529805) (lf 61030076833871) (lf 3473791))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a2495c1db0ae9 0x1fba496c3870706 0x24c6343892f8d9a 0x1ba2499c6e900d1) (w 0xc03486bf0fce 0x24de0e481cb126b 0x1a9a49cc3e50719 0x19ac495493b86aa)) (q (w 0x17642eb805e9257 0x1cfe3fc873e927b 0x12c35d87e50db9 0x16ba4a0c003127f) (w 0xa4a1c54f07d6 0x17ac2b146bb8d76 0x1b7e36086de928b 0x1ba637489478096))) (q (q (w 0x16c412b840d00bd 0xd2449e49498b56 0x253626a805e9297 0x24fe00181b1127d) (w 0xa4a7c6d50ee9 0x152433749518d7e 0x1b2c39a82c692a7 0xca4333869892ab)) (q (w 0x253c3c049578b46 0x2e423c846b12b3 0x257606782da92b7 0x155c4afc6cf0f55) (w 0x258e09384a892c3 0x1d144b2c7d10f6d 0x259e05c88ae8e8b 0x25a606a80d3126d)))) (q (q (q (w 0xcaa4b5c61b0d5d 0x103434b496d843a 0x1a6c333832692df 0x25ce2a6801692e3) (w 0x1fa43ddc7f90f75 0x25de2dc859892eb 0x15d24bcc60d0b61 0x166a4bdc1d50b06)) (q (w 0x8b42d8497d8b6a 0x18ac220807c92ff 0x260e12e821a9303 0x19fa4b7c40b12dd) (w 0x1fe43d84985890a 0x15944c4c733130f 0xa6c17681c50592 0xa7419b82c49317))) (q (q (w 0x263e2bd867a931b 0x19824c8c6150cb9 0x1ccc4c9c6d50faa 0x13e41d08474932b) (w 0x265e3f187fc89f3 0x10bc2b049998f0a 0xb9a4cdc3a108ea 0xbec33f499d85f6)) (q (w 0x7c00e82c8933f 0x268e14c86609343 0x1d324d2c2ad05d1 0x269e18b874d8daa) (w 0x19c44d4c2fb0cf9 0x1c663f087189357 0x1ce24d6c7f90fed 0x1fb43bb49af92be))))) (q (q (q (q (w 0x26c63d1873a8eef 0x26ce23682c90efa 0x26d63d587d10ef5 0x1b443be49b788da) (w 0x26ee1a5805e9373 0x26f61828295041d 0x19f239ec6d30e79 0xe9c49549bf8b1a)) (q (w 0x270e1f584ae9383 0x158c4e2c6cb0f65 0x7423649c78f4e 0x1fb43f549c98042) (w 0x273630a86b09397 0x1ccc36a87f70d49 0x27462608470939f 0x160c4e9c3050cf9))) (q (q (w 0x1c86367872093ab 0x1fdc36a87c90c85 0x276615682e293af 0x1a924edc29506e9) (w 0xca24eec475085a 0x17042ac49df868a 0x277e15689de93c3 0x1a6a385c7e70e15)) (q (w 0x1a9a4f1c4b10662 0x1c224f2c6a9085e 0x161c33d47098fca 0x27a64cb86a693cf) (w 0x17a382c7a30e09 0x1fb43d349eb8bba 0x1cd63f6873493db 0x1a923aac755067d)))) (q (q (q (w 0x253c3fb49ef884a 0x27c627886a8929f 0x15ca4f9c2ad0651 0x17cc2b149f583b6) (w 0x27e62f9856093ef 0x1b543ea829d0cc1 0x27f6497877893f7 0x27aa4ffc92f0e6d)) (q (w 0x176c32f49eb8bb6 0x8400f855a9403 0x28164ff868a9407 0x1c7a503c9ad0f49) (w 0x181c352471f8fc6 0x1b4e36987229413 0x1a1a391c127065d 0x19ac2d54a0b8b82))) (q (q (w 0x283e3d58a02941b 0x26ca508c4e90921 0x2074010801f053a 0x33c40c82fb13b2) (w 0x1a924d9c01d018a 0xcdc18c4a13940e 0x285e33382e2942b 0xbac1798815137e)) (q (w 0x33c40c80c51366 0x1a436486f09367 0x8400e89d08d93 0x274621189ee8de3) (w 0x1be637c87e50e21 0x1d6a4f7c5c10d11 0xd7c3adc6ed0f8a 0x26cc41a4a1980d2)))))) (q (q (q (q (q (w 0x286e4c387a49367 0x11d250ec7f90f01 0x1b3c5074a1f92b2 0x1e12507c9c90ef6) (w 0x266423a4a218fc6 0x289627889f11447 0x289e36a87f713e1 0x1fa2514c4c11261)) (q (w 0x15242b84a2b935a 0x1b3c3d5855a945b 0x1b443d64a2f8ef6 0x28ce1aa89f09463) (w 0x195251ac18b0205 0xdba51bc65f04e6 0x17a43524a39852a 0x28f62be85729477))) (q (q (w 0x151251fc3a90ae1 0xc0c51a4a418906 0x186c22a865c946b 0x1ade30e86b69487) (w 0x2532522c9930fd1 0x5ac1b9494d89ae 0x1a641a5894c948f 0xd3434d4a498d2e)) (q (w 0x176c4a6805f1497 0x197a526ca490bba 0x13c028808f0bca 0x294630c865c949f) (w 0x1792529c4150731 0x295620c805f09b6 0x15ca52bc2f705c1 0x26ea52cc61903be)))) (q (q (q (w 0x76c10749bb869a 0xbac198837694b7 0xe6252ec2c90596 0x1d9252fc3830812) (w 0xf444a047658fca 0x123c085810f07aa 0x298610a82190922 0x182c37787970f8d)) (q (w 0x26d4234460b80d2 0x155c49887a88f8f 0x299605c82c694c7 0x1fcc533c9b908d5) (w 0x29ae32f889894d3 0x1aea536c5b90d0d 0xe3c1e346bb8d7a 0x1af623a846d0736))) (q (q (w 0x22724dbc9b70aad 0x2e42354a6f8902 0x29ce243887914e3 0x1fbc53ac6cd0ef2) (w 0x22542dc889d0d0e 0x29bc44688a10982 0x234045837294ef 0x29ee273854294f3)) (q (w 0xa7453ec7d70cc1 0x1b740254a7f8d96 0x2a06338889c8dbb 0x2344c84a7794ee) (w 0x541d64991811e 0x2274541c2ff03d2 0x162c10583c70422 0x224037806d108a))))) (q (q (q (q (w 0xe3c2af808f011a 0x2a163d381a50aae 0xdd2543c0b908d9 0x197a544c08d0116) (w 0x2a142d98a8b8b16 0xf1a542c08f011a 0x163410582111506 0x224037806d108a)) (q (w 0xe3c2af808f011a 0x1e9c0d28557113a 0x225454288990b6a 0x2a0e06782dc8f4f) (w 0x1ae2542c39b08f5 0xa6c16e4a8d8ada 0x1ba63748068951f 0x1b06360839312a1))) (q (q (w 0x155a35fc7e70d7d 0x27a43a149518b6a 0xc1410849e985b2 0x1e9c448889d0b06) (w 0x1e9e0d2808d0112 0x1982548c6971141 0x16e43444a938546 0x16cc2da8a6a952b)) (q (w 0x21f2535c08f011a 0x1e9e3d38a97835e 0x2a662dd83950aad 0x223454dc4c10d0d) (w 0x2a7e2fe8562953b 0xd541b983451109 0x24be49787a89543 0x25144484aa38d1a)))) (q (q (q (w 0x6f42c485831132 0x23404482070422 0x7b60f68642954b 0x2a5a553c0cf10f1) (w 0x1b2c3d9889d154a 0x1e9e44a81a50f4e 0x17b4552c4f10d49 0x1e9c1828a969553)) (q (w 0x24bc54a47a7913a 0x2ab64fe868c9557 0x2abe36687a90ab1 0x17f42b04ab18fde) (w 0x13440780c29567 0x2ade3d28558956b 0x2ad255cc7f70daa 0xfbc2564ab581ce))) (q (q (w 0x2af62a9866e9577 0x1a9255fc3ef095d 0x1a6a560c5ed1572 0x13426f4ac389a2) (w 0x7842ba4ac580a2 0x2b260f08578958f 0x14a251dca3b0cb9 0x1fbc54d417982f2)) (q (w 0x28a651487a89597 0x1a1a566c4f11149 0x121c44e4a6994d2 0x220255acab510f2) (w 0xb8c4404acf85f6 0x2b062da8ac095a3 0x1b343ba87850d79 0x2243fb87fd0daa))))))) (q (q (q (q (q (q (w 0x119409446bd811e 0x23c0468a3a95a7 0x120444684f10d7a 0x17b43524a3b914a) (w 0x1af451d889915ab 0x223444a88a509e2 0x287439946bd8902 0x22417f8a5a9477)) (q (w 0x17a42b04a5b811a 0x178c4c8865d1122 0x22841e3839b0d2e 0x11b425884c1071e) (w 0x1b3c3d8877b08d6 0x15643d287ab0daa 0x224028804f14d6 0x225453b808f011a))) (q (q (w 0x1af4240888d0f4e 0x12c42608a908d7b 0x1eac367877b08d6 0x22642f185b50ab2) (w 0x120444686bd0b0e 0x225453b8051009e 0x1dec53946bd8f4e 0x1b3e25887ab0d9e)) (q (w 0x1a5a3d5c4e90a41 0x13c02885e30d9e 0x2262367c58714ee 0x15642da8ad78b0e) (w 0x1b3e3d388950d9e 0x1b343f784811539 0x22842dc85590f52 0x1b3e3d388950d9e)))) (q (q (q (w 0x197454ec5e91549 0x15643d286d50fee 0x13c4560889914d6 0x1b3c3d3808f011a) (w 0x21e2560c8a5112a 0x2b0444684850172 0x268c3374ac18d7a 0xf1c1cc8385070e)) (q (w 0x22442f485610736 0x14440789910cba 0x29dc047808d0112 0x1b543ea87b11582) (w 0x1b3c53585590f4a 0x196a367c8950f4e 0x23c046860f0ba2 0x28ee51d82c69347))) (q (q (w 0x33c36a878108f1 0x2840604a6b8eea 0x2272050c04d101e 0x29c06f4a778602) (w 0x11e256cc06b108a 0x1dd45384adb819e 0xe6256ec7810daa 0x11d41cd83c5070a)) (q (w 0x23c0448051101e 0x1dd436a878109ce 0x2b7e2d98558870b 0x3f21c2c38514e1) (w 0x2241c288790142 0x29dc08243858116 0x2b6404580890142 0x14b41c280a701ca))))) (q (q (q (q (w 0x144026849709be 0x286258806b108a 0x412053c95908f1 0x2114072809f060e) (w 0xe16045808900d6 0x36418080c10209 0x224026880f070a 0x256c43c43858116)) (q (w 0x12c427380c5070a 0x33c5674385913a 0x1dd436a878108f2 0x256e05c846b092f) (w 0x1cec53bc1af0591 0x11ac14d877d0da2 0xc24057888110fa 0x256c43c80fd0602))) (q (q (w 0x12c4175808b0112 0x156a07ec38509ce 0xf141c786d1835e 0x256e1cd808f0112) (w 0x1cea50fca1f08d5 0x2b42533c2c914ce 0x1dd436a878115b6 0x19fc33380b908d6)) (q (w 0x40c43c84e70962 0x2241c2808b01fa 0xe1629680fd913a 0x2114407854b12e5) (w 0xeb41cc83c68a5b 0x1bc4228051101e 0xf1a3c0c08f0112 0x2243c0838b070e)))) (q (q (q (w 0x25642344973811e 0xc1c43c495988ea 0x2b4635e867d0172 0x2b4424480f71511) (w 0x1e0c3f687d681ef 0x3dc2b486b08913 0x254c2968ab5015a 0x4c2a940f78cde)) (q (w 0xa6c4c9452d8022 0x2ad618183748aa7 0x25cc44e867906e9 0x3dc07e808d0116) (w 0xe1428b849b01fa 0x284337806b00de 0x1e243d1874681ef 0x2b465358a7292e7))) (q (q (w 0x29ca56cc2b11102 0x125e2438879092e 0xe3443c8ad9002d 0x203c1db8487077a) (w 0x19f433584b1108a 0x3ec5688878876f 0xabc060888101ca 0x203c24b83b70022)) (q (w 0x2240358845009a 0x158a1dbc4b10116 0x1f5454941c98392 0xedc44e47d58daa) (w 0x3f405084e701ee 0x1bc1c285170932 0x138a050ca8100d6 0x13405084e50a12)))))) (q (q (q (q (q (w 0xe1428d40a180a2 0x1ae037806b0142 0x18da050c5490b51 0x26e423440f78ba2) (w 0x1f8c3da40fd9002 0x1d0a1dbc7fd070b 0x29ce3fe87438fc6 0x27143eb4a8185b2)) (q (w 0x1f5e0e286610ac6 0x7142b149c58536 0x2b6605c82c895a3 0x1a92570c5b30aad) (w 0x1ed43668ae38ffa 0x1ed62f986a48d9b 0x2b96047808d0cb9 0x19ba573c1af0ab1))) (q (q (w 0x15444bf452d8a5a 0x2ba62f5856092ff 0x1a2c575c9cb0f39 0x28ac3524aed8a4a) (w 0x1a2a578c68715df 0x18d42d44af39456 0x1f263fc87c895eb 0x2bde32087f78fee)) (q (w 0x1b2e36587eb0d0d 0x196a3f5c19b0461 0x1a1a57cc8950c1e 0x1b563d886d50fd2) (w 0x293a57dca1d0f35 0x31423c4a4f811a 0x2bfe19b868a95fb 0x23404582fb06e9)))) (q (q (q (w 0xc1c55382da9603 0x28141624aa785d6 0x250c19284ae940b 0x166a192c66d07d6) (w 0x16d42ac497592ea 0x4c0938abe9607 0x2c162db8686957f 0x5ea3d0c7a30f41)) (q (w 0x1a437687c50e2e 0x1f443db8560960f 0x1a23dbc4750f0e 0x25a416c46eb8dd6) (w 0x1acc4524b0985b6 0x2c364b982da9617 0x2c0a587ca230d49 0x2b123d3c8950f4e))) (q (q (w 0x26c41634a6f94de 0x1f443e749b18efa 0x2b163ff86470f9f 0x2252588c1d50ae5) (w 0x16cc2dc86590c1a 0x1f6244ac08f011a 0x265e33086a5132e 0x2a86046808b1541)) (q (w 0x22c5508acf06e9 0x3dc32f4aa1811a 0x234036806f15ca 0x25943c340f7811e) (w 0x29bc2a284de959f 0x23c045804d00a2 0x28c1944a6f80d6 0x2c4e181836c95cb))))) (q (q (q (q (w 0x1aca58ac0a90251 0x17043204b1780d6 0x1d263b087489633 0x27e209dc13b0a49) (w 0x1c0a36ac5c10daa 0x200435247038fc6 0x2b0258dc7890f46 0x1f8c3d449919322)) (q (w 0x2b0655886868f53 0x19ba58ec6710cf5 0x26d42ab4b1f855a 0x24c64988778936b) (w 0xe623bcc7e30ef1 0x12041e583cd074e 0x23c044880f00a2 0x2b3424b4b218b02))) (q (q (w 0x12c458b867b0cfa 0x125e590888d0b02 0x2c8424b867109c9 0x151224bc04d00a2) (w 0x13402884e50902 0x2b36035808f0116 0x23c044839b0789 0xcdc3f7868c962f)) (q (w 0x2b342c38b1c9643 0x125c2c380f69647 0x1b3c59140f7959a 0x3de56680f71346) (w 0x1ff2591c0e908d5 0x22642f986a514ea 0x223407b88a509e2 0x2b3453784b109a2)))) (q (q (q (w 0x156253ac4971122 0x1d1416c4b25834a 0x1ac3598a748e8b 0x2c9e567847494eb) (w 0x21f43be8a3112b5 0xf2c1c7858d08d2 0x17cc3db839b162e 0x2c2c047808909e2)) (q (w 0x1344446806b0962 0x224453a8a6f159a 0x3de07b8899092e 0xb1224bca2f08d1) (w 0x1f1437e495b853a 0x1bf603480d70dda 0x11d2517c0f71139 0x155a518c6610912))) (q (q (w 0xfba537c5611436 0x26bc1624a758706 0x25864b087da959b 0x2b6a373c7e50dcd) (w 0x1f2244ca930912 0x2b345734a9390da 0xd1434d4acd835e 0x25864b086609617)) (q (w 0x2c5e14e829b11a1 0x1ac24e9c58913a5 0x1e8c3ee4b298c3a 0x11a43bec77d0cc2) (w 0x29f63f68a7c9657 0xb8a596c2990cdd 0x136c02f4b2f81b6 0x15345634b3189b2)))))))) (q (q (q (q (q (q (q (w 0x2bde57b893a958f 0x2cce1ae85030d51 0x1e7c263813b0d15 0x25bc02f413b8fde) (w 0x2cd625382570286 0x2cde02d80590bc5 0xc6259cc1e105d1 0xb8259dc2a306aa)) (q (w 0x2ac2964b3d83b6 0x177c02e85e08a5b 0xc9c0a189488bbf 0x31417345e1865e) (w 0x19725a0c1bd167f 0x16343414b4388be 0x1ec63e487b0968b 0x5d23e4c4470789))) (q (q (w 0x6325a3c185024a 0x1f225a4c1690282 0xad457247c98736 0x2d2e116832695cb) (w 0xd825a6c5fd0d49 0x17d42fb80690eb6 0x17d64cc8ada86c3 0x40a3adc4b50d0d)) (q (w 0xc9a4ccc041090e 0x3ea0cec19d0336 0x6640dc4b4f8082 0x2d4e243868296a3) (w 0x1e1423c4b558b1a 0xd1434c47858fc6 0x2836506832696af 0x1b7e02586df0e5d)))) (q (q (q (w 0x1afc0014b598502 0x2d6e0c483728d7f 0x11f216bc2d701dd 0x33c17782dd12e6) (w 0x5b41ba447d8536 0x195c209865c96bb 0x2d862db868896bf 0xb1a5b1c4fb08e9)) (q (w 0x1aa205bc0b7067a 0x2d9e1ae8b6589ee 0x2da6136826b05b1 0x131e263833d0d15) (w 0x8c25b5c5090d65 0x1b9c0344b6d849a 0x2dbe11283268dcf 0x2dc62e985d500bd))) (q (q (w 0x11f25b9c1710651 0x5041b8447d89e2 0x1ef63f687bc96eb 0x12b239bc7e30e6d) (w 0x1040824b778b4a 0x2dee0a584de96f3 0x25723e0c7d10f81 0x18842d447d185de)) (q (w 0x2d5a5bec3e90a92 0x10dc32f4b7f8ce2 0x10d432e4b818cae 0x61c1bb4b838886) (w 0x2e1e2e88698970b 0x2b0a5c4c4fb0d51 0x1040814b8b868a 0x2e3e1568b3c971b))))) (q (q (q (q (w 0x29d252fc02914bd 0x22c5a44a758812 0x6d601381b49693 0x6e20dbc027036d) (w 0xa41cc41b9804e 0x79e01c81e68733 0x6ea0f4c03903d1 0x9406141bb804e)) (q (w 0x39601b80e48187 0x3820f2c03903c9 0xdc07140e1806e 0x37e01b80de81c7) (w 0x260a0c6c08b0319 0xd40214237846e 0xa5e04682968087 0x2fa060c0250181))) (q (q (w 0x23c23040bf804a 0xeb601d83ac88c3 0x296a4c1c02914a5 0x9245a84a538b06) (w 0x113e043844e94b7 0x25ea01fc01b007d 0x21c226497b8a9a 0xe8e01983a2889b)) (q (w 0x73a0e6c0310399 0xbc06b41cf8062 0xa06042828081af 0x5ea0bec08302f9) (w 0x15244bc417b8106 0xa0e042828292f3 0x29624c0c03b1301 0xbe45974a598a9a)))) (q (q (q (w 0x26661848998965f 0x2d5259cc2af1671 0x19c434b4b518612 0x2afe2328abe96ab) (w 0x24da296c0a90a59 0xbc4b449378062 0x2b062e08ac092d3 0xa1b0c5f306c1)) (q (w 0x1b1400146c38d86 0xe36380028d8b 0x12a363c6e30095 0x1b9402546e18dc2) (w 0x1b8e37680688097 0x272034c6ef00d1 0x1bdc04e46e58dea 0x276379809c8ddb))) (q (q (w 0x1982122c72b0489 0x1f6433046ef8fb6 0x1bd63ee86608de7 0x1e22330c7df0cc1) (w 0x1e8c3c946f78f46 0x1b963d186e48e57 0x1d4a383c7610e0d 0x1d8437647538ec2)) (q (w 0x1d863fc878c8ddb 0x1e3a3a7c7ed0e9d 0x1fb404e47898fda 0x1bce3f186f2813b) (w 0x1d62392c7e50e49 0x1f9c39347598fca 0x1d9e3f387668e4f 0x1bea36dc7e10db5)))))) (q (q (q (q (q (w 0x1f8436146fb8fc2 0x1b163e286c48d87 0x1b8a363c7c50d8d 0x1e5c3b546e38f8a) (w 0x1a63cb80688ed7 0x12a001c75f0005 0xdc00b404b8ebe 0x1d603a8016806f)) (q (w 0x5a3afc805002d 0xd400b402b8056 0xe601c8016806b 0x5a01dc03b002d) (w 0x1cc00b407180e2 0x1e36421801680e7 0x5a3c7c845002d 0x215400b479390b2))) (q (q (w 0x1e8e42680168f2f 0x5a3e2c861002d 0x219400b47d99092 0x1f7643a80168fb7) (w 0x5a3efc86d002d 0x21c400b47e190ba 0x1f9642880168fc7 0x1f200bc869002d)) (q (w 0x3403e400b8016 0x3e007807c801b 0xfa03ec80900f9 0x10a01fc081005a) (w 0x9c52d40438046 0x1d7e00c875e8fcf 0xd2015c8070055 0x20343c640358046)))) (q (q (q (w 0x1e3e407878e8f1b 0x1e4a03ec80f00f9 0x207c3cb47939046 0x1e8e40b87a28f2f) (w 0x1f623e2c82b0f89 0x20bc3ed47d99026 0x1f7641f87dc8fb7 0x1f823efc8370fbd)) (q (w 0x20ec3f147e1904e 0x1f9640d87e48fc7 0x156200bc833002d 0x9240da41ad835a) (w 0x16a412685b0836b 0x1fe60d7898c8fdb 0x179a0dac1990369 0x15e2402c5a90fda))) (q (q (w 0x4a2404c03b0072 0xe4173480f80b6 0x1a22421c2b7006e 0x17043fc884593fe) (w 0x91c2d54849866e 0x214614b8251109b 0x39242ac54b0ae1 0x25cc16e485982e6)) (q (w 0x21860b980de90bb 0x145628c80790a29 0x1aa228cc0770a35 0x16e448b486586aa) (w 0x16e42ab48698b82 0x21c60b8812890db 0x236243ac5eb0b31 0x296e43288db15aa))))) (q (q (q (q (w 0x155c5c8c5b91239 0x2e5621f83ac9727 0x2e5e21f843b0719 0x16a25ccc57d0ae1) (w 0x2a5448c4b9b96e2 0x23b44328926973b 0x77c2bc4b9f91ba 0x9dc13c81a29743)) (q (w 0x2e960b6818c9747 0x17825d3c5b911b1 0x10fc1e54ba9845a 0x12d447d4435886a) (w 0xa8c16c4bab920e 0x242c27488fe975b 0x13c427d88f2975f 0xc442484baf975e))) (q (q (w 0x6f457e82e68623 0x24ca5d8c27d03e2 0x26544ad4bb38e16 0x5dc1b88bb58662) (w 0x256a5dbc29d0a4a 0x1e7439b87890622 0xc463548bb70f3e 0x124423587790f21)) (q (w 0x1c5c0bd81310272 0x148429289d10dc6 0x1bcc3cf4bb78966 0xc441798bb71773) (w 0x6bc354835906ae 0x5ea188c29d0966 0x1bcc3fe4bb78e22 0x2ef6259846a9777)))) (q (q (q (w 0x299a53bc0b914ed 0xbe445b8a678172 0x21ac5cf831105d6 0xa7425981af1136) (w 0x23b414e8bbb11da 0x249c48388cb11f6 0x11a2188c6b3175e 0x2f0625f8bbf872a)) (q (w 0x14a41f8863f089d 0xdd41b781771376 0x1dcc0de81f104fa 0x10b417d86c905ce) (w 0x314469835906ae 0x11e443286a90d4a 0x1e0c3ce87fb08ea 0x221c42b8a7f0e3a))) (q (q (w 0x18fe0d788891046 0x22b45e1c4870cfd 0x19c431f82eb05e6 0x23fc47988c111fa) (w 0xc3b1463f975e 0xe01984270746 0x5ec5e2c6c70e2d 0xfcc05c8333178f)) (q (w 0x123c235895b0216 0x1e444dc873d0922 0xa7437986f50cc2 0x35a1f9c087035e) (w 0x42c087817b0df2 0x1bcc3c846f982ae 0xbcc37c8bc98922 0x283c0ab83f305da))))))) (q (q (q (q (q (q (w 0x1e7423c85210a4a 0xa742598a7f0f06 0x105c20a869687e7 0xdc237cc96f071a) (w 0x1be44dd869b16f6 0x19b415782b11086 0x235417d82e30cd6 0x11e4432839b018a)) (q (w 0x29fc3c187fb08ea 0x2424413888d0ce2 0xfce5d783f31216 0x79a37ccbbb10c9) (w 0x9c42c08843855e 0xdd433e82e705c6 0x3140bb88bd05f6 0x1fec23c852510ca))) (q (q (w 0x230c25987830f3a 0x233c466867114fa 0xa745d7863f07e6 0x18fe1ab86fc87e7) (w 0x1a5c34d834d1279 0x11a41c983a296f7 0xe8e47188e50966 0x55c04b81310221)) (q (w 0xe542f9844e8263 0x1e443bc84690746 0x1dcc38781310922 0x9b436486e30ec6) (w 0x1aa4352842102ae 0x11d423c85210a4a 0x214c3c1879d0ff6 0x239447184b31106)))) (q (q (q (w 0xa7c361870c8263 0x11e40ae8a7d0222 0x9b45d981108747 0x1a9429281590852) (w 0x2874400879b0d52 0x2ec05a83a30dee 0x11ac248848f0726 0x4c43bb878908d2)) (q (w 0x214c44188e30966 0xfcc47288f1103a 0x29842cd4131975e 0x4c21d1c7610f76) (w 0x2eea098c3110d66 0xfce3548311853a 0x3c005800d0f25 0xc045e144219112))) (q (q (w 0x1d8e175867e8e1b 0x222649e89bb0d31 0x2ece04380830a51 0x25025e5c5810cf5) (w 0x3141714bcd821e 0x2f4617d82e2979f 0x2f4e1ac83570dd1 0x4c628a830d0261)) (q (w 0x265a5eacadb11b5 0xd5416d4bd78bfa 0x7145398bac97b3 0x29ce432835505da) (w 0x1b725dec0b91779 0x71454f4bdb8eca 0xccc0d582c497bb 0x2f7e22385208667))))) (q (q (q (q (w 0x2f860e181bf1269 0x1ba25f1c2930cb5 0x1f0a5f2c88f10be 0x299a5f3c5cf0096) (w 0xa741994be985e6 0x130c25f89468667 0x2fb6306857097d7 0x29d25f7c4b9177d)) (q (w 0x24f434c4bf18876 0x135426b888897e7 0x2cd4254488996f6 0x2b259ac69b0d2e) (w 0x88c404800b148e 0xfa41f58247043e 0x25342d485ab093e 0x199c33286630d22))) (q (q (w 0x2fde2dd859a97eb 0xe25fcc0930225 0xdca5fdc00f0016 0x2ec1634bfd82da) (w 0x1a925ffc29d066a 0x22244634c018622 0x301605d846a9807 0x17b46014c078986)) (q (w 0x205c43e8a4d1192 0x16aa601c6711802 0x300a604c5510446 0x121c5e54c0389e2) (w 0x303626b8a4a9817 0x303e18382fb1151 0xdd2608c5490b55 0xbec29281771762)))) (q (q (q (w 0x26b43d088651036 0x1ccc39d8721143a 0x3dc4ad894d0e72 0x1a5c198834b0962) (w 0x2ae25d8c6710d32 0x29fc3ce4ab98b66 0x303c1b881770a4a 0xa74258869517d2)) (q (w 0x300c5d88ab910ca 0x1ce44af85589573 0x2ae434d833112b6 0x300c5d885b30ce2) (w 0x2ae660181af09e2 0x2ec640d870d1025 0x25325f4c5811351 0x1a6434b834b1762))) (q (q (w 0x264c3d24c138ce2 0x304c56fcadf182b 0x300c17982ed035e 0x1c3443c4c13853a) (w 0xbb43388c131102 0x2ae655c8c0305e6 0x11a2601c9d10a41 0x174448f43918722)) (q (w 0x1a7430285fb1232 0x256c5f583311266 0x226c43588350666 0x9ac0f84c138962) (w 0x41c254426384c6 0x306618889f0982f 0xe5406b80a708d1 0x304c36e80b50172)))))) (q (q (q (q (q (w 0xa745ff83330592 0x1bec4ca889b106a 0x21ac14e86e70dd6 0xc4427886a51136) (w 0xbe41b740a7835e 0x25345fa82930186 0xf8c4dd869d09ae 0x29342e885490b52)) (q (w 0x180c488891f1232 0x17a40538a090bf2 0x20dc18884f10d4a 0xd541ab88dd113a) (w 0x7da053cc1906b2 0x232a06bc081010a 0x2462053cab9014e 0x292448f893d0bda))) (q (q (w 0x227441b8c0d149a 0x11e453e878283ef 0x199c17180c50df7 0x13c45dd86a503ee) (w 0x2ae417688dd053a 0x2ae446580a705d6 0x6bc4c98ab6814f 0x20fc52485b303ef)) (q (w 0x2ae633888cf114a 0x2ae25fac9b108d5 0xb2255cc927053a 0x29c55c4c13932a) (w 0x1c740f840a78262 0x3d417381bd14fe 0xdc446f827d133e 0xfcc183835506de)))) (q (q (q (w 0x11e21f9c33109e2 0x13c40628a7f0f06 0xd5446f8ab985c6 0xc1c1f98c190cce) (w 0x1cca1f9c8cd124a 0xfcc4ad4c1993f6 0xfce46681af1832 0x18fa60dcbbb13e1)) (q (w 0x199c55c463f86b2 0xbb446f89251786 0xfce46683f305d6 0x3ba55cc19b045d) (w 0x9f40bb81f11682 0x237c17d836f06e2 0x1c8419889f106aa 0x1c1439989ad0e72))) (q (q (w 0x2e414e82c90e76 0x1ed25a0c1af05e6 0x161c489892109e2 0x7c260ec9a90b02) (w 0x3bc0bb837504fa 0xb8417181bd018a 0x237c17d8c1d0cce 0x1c844f882f306aa)) (q (w 0x1c1439989ad0e72 0x24945a082c70e76 0x2d0605c829d05e6 0x2d0260ecbeb14e1) (w 0x24a41f988b9035e 0x240a053c0a7119a 0x29221f9c9050bda 0x6bc483867115be))))) (q (q (q (q (w 0x230c4468827053a 0x29e09880a71212 0x314098c4f108f1 0x156c15486c095bf) (w 0x3a423c46c19326 0x1b741c886be81d3 0x300a1c8c6e71266 0xe461c88b4189ea)) (q (w 0x69c05a886b1136 0x2ffc19989a1058e 0xd6414e833712b6 0x1fbc39b877906ae) (w 0x1fcc3d087e9135a 0x5ea4d0c4c115fe 0x93c388834f025e 0x10941b883750dce))) (q (q (w 0x1494352852102ee 0xbcc435889b09e2 0x26b43d089a105d6 0x130457f87e90fe6) (w 0xd5c1ac8685061a 0x1fe2212c8cb120e 0x2bfc3f787118e6e 0xbc31f49a18982)) (q (w 0x2d427884791766 0xd5414e81af0596 0x2d043f78a210e6e 0x1fa44d687f30f42) (w 0xbcc2608aff066e 0x6c41c8463f9342 0xb1c05a89ad0352 0xd6414e895b17fe)))) (q (q (q (w 0x212c40a887b06ae 0x1d2c53882f48723 0x212c43d8b410dce 0x26b43d0863f0722) (w 0x1fa43f987790e6e 0xcdc2608aff0fde 0xbd61ab835506b2 0xe462808a231411)) (q (w 0x1b9c31fc50113b9 0x132426585cd0dba 0x26b43fa8aff0d12 0x1fe4399873d143a) (w 0x222c412885b066e 0x161c341474b9186 0x256e2c08682902b 0x291457f49a1890e))) (q (q (w 0x22ba511c29d13bb 0x7740064c038e1a 0x146c25383eb006e 0xb8c1708b2f01b2) (w 0x107460186650cce 0x173448186dd0dce 0x209442d8689152a 0xbec44688271116)) (q (w 0x13242658a45115e 0xa7419b8a230962 0x25943774c0391aa 0x300a610c9f7183f) (w 0xbd4461874b05e6 0xd641aa8357084a 0x2d423542f5814e 0x2ffc5fc82c6884b))))))))) (q (q (q (q (q (q (q (q (w 0x2ec165474b853a 0x2bfc51387e897f3 0x269c3994a278982 0x1b724d3c3330476) (w 0xc64264874b0e12 0x1d3c5ff833315fe 0x1ff43fd87371396 0x300e14e8a448e97)) (q (w 0x132426585cd0db9 0x1b9c6018aff0d12 0x2094445833713ca 0x308e14e8bbb10b6) (w 0x99c18b87110ea1 0x1a9a388c29d066e 0xa7419b87110e96 0x1952388c88b104a))) (q (q (w 0x2cbc2d98bfb0866 0x7843fa86670d12 0x15c42b987530cfa 0x240418b85490af6) (w 0x182413389051206 0xcdc2f485fb0c0a 0x96c4468827053a 0x1d2c5dd86a68e97)) (q (w 0xbb417988d5115e 0xa74611871105d6 0x1c4648388c30916 0x140c3a5cbbb0d51) (w 0x29c17a8a270e22 0x56429242f5853a 0x13044ee471182ce 0xa7405382f51216)))) (q (q (q (w 0x308e04b847885eb 0x3c20d3c1a71281 0x6e00e801b1366 0x27442628bc70a51) (w 0x8ba262c4f51682 0x16ac138829303c2 0x15f42a486570ae6 0x1a9450485e91222)) (q (w 0x30962fe89109367 0x24ca613c2930cbd 0x1a22262c947098a 0x1e842924c29925e) (w 0xa744d34c2b8fe6 0x30b600687de934f 0x44a617c00d0f45 0x2eda04bc15d012e))) (q (q (w 0x1492089c6e70272 0x130451140e981d2 0x2772618c0a7176f 0x29c61888f30976) (w 0x1a22053c2f5053a 0xffc37442f58b9a 0x1a1c2908b410672 0x1aa41ab83590d16)) (q (w 0x2f661518bd893bb 0x24ca618c5cd0359 0xc5a619c35906ae 0x30d619c86890476) (w 0x12b261bc1af03e9 0x42c2484c3982e2 0xabc2a8866e9877 0x30fe1aa895c987b))))) (q (q (q (q (w 0x55c0bd844b1789 0x30ea225c5250a42 0xac433744b7896e 0x30e42534bc588ca) (w 0x30ee21984609873 0x27ba620cafd05c5 0x130457f49ef866e 0x27fe4ff82c69887)) (q (w 0x2bfa532c2f314c9 0x6fc2b14c2b9856 0x2b1656286a6837f 0xa0c11f83390d11) (w 0x2bae57586868673 0x3a42354c458a42 0x3a63bc8a210f42 0x27dc2e081ed0ab1))) (q (q (w 0x1de4591847883db 0x17243444b239442 0x17ec13f8ac48b93 0x6bc2e18558958b) (w 0x11e406486c0988f 0x1ce4399895f143a 0x30cc05c81af0592 0x20d4179829d0bf2)) (q (w 0xa744cb889b10d6 0x2fe2360c29d0e96 0x1dca19ac29d066a 0x9bc428474b8096) (w 0x15241ba834d1292 0x246417c83711222 0x2b545cf85e90be6 0xc4444e88370d4a)))) (q (q (q (w 0xc3436088b70316 0x1b0648f8925014e 0x265e019802f08f5 0x2e7e045808f0a89) (w 0x2dec5f9834b1661 0xbcc05c8c1297f3 0x15040c58c49916e 0x120c6244c4b835e)) (q (w 0x23ec26881af1896 0x1b0449284e709f6 0x151a360c29d014e 0x2e7c045808f00d6) (w 0x62c17c837080d7 0x31260d780d6973f 0x312e1ab85fb0d4d 0x313604380850c8d))) (q (q (w 0x313e4a38c15188d 0x314614e833317fe 0x151231ec63d03e1 0x281c56a4c53888e) (w 0x2fe262bc95118ab 0x232a5fccb7b09b6 0x267c46d46c18d82 0x12045e5890f14e6)) (q (w 0x243262cc9210ce2 0x316e3528ad50be6 0x31764158a731035 0x16d44868a7311b1) (w 0x316c3fe87a90ab2 0x267c0d78c5d17f2 0x19c42408bcb00d6 0x2c0e0d78b0294e7)))))) (q (q (q (q (q (w 0x19fc18380cf1171 0x21943fe874305b6 0x267c46f835505da 0x92c4a44c5d853a) (w 0xdd41b78189069e 0x244c17081e310a2 0x17a42f9891b05f6 0x21943528ad511be)) (q (w 0x198c450883b061a 0xa7462e8bbb0cce 0x3164539848118b2 0x2b62539c6c1014e) (w 0xc1c45a8995053a 0x6bc338829d0cfe 0x19c44cf88db05da 0x104c4dd4c598902))) (q (q (w 0x1344524869b0a7a 0x3176035881b11a6 0x2fe434d84d11045 0x208c56188f69047) (w 0x24ec2f681af176a 0x31745dd84fb053a 0x1ac273829d09f6 0x2ed660a8b029047)) (q (w 0x1ac40d8bf911b2 0x19c44cf882298bb 0xa744cf8c5d05da 0x1eec4be48238ce2) (w 0x2c0a62ec7a5061e 0x12044114c5f8f52 0x314c562482398b2 0x24cc61988b90316)))) (q (q (q (w 0xa741648c510172 0x6bc41c889f10de 0x314e258846a98a3 0x314614e899518a1) (w 0x2b164998c331589 0x2b1462789950669 0x133c223805f046a 0x62c2a0854509a6)) (q (w 0x23f462882f31172 0xa74281850109f6 0x20ec44f886f09ce 0x12040d788a11072) (w 0x29c53988231242 0x1d8c16d48238d82 0x29ce5dd8ad49077 0x21f414e8bf9118e))) (q (q (w 0x2b164648671102e 0x229c268818b0a81 0x139c27d80cf1182 0x20ec338899f117a) (w 0xd5435387fd0e86 0x267c46388bd0bda 0x205c43e829d17f2 0x232456284810ce2)) (q (w 0x29c3608823119a 0x1fa43b0848e8d83 0x25e04b84788e87 0x208e18b85950d4d) (w 0x247c41dcc0313dd 0x132436f4ac58d82 0x1a2411f83390996 0x1c843fa81f115fe))))) (q (q (q (q (w 0xcdc3fc87390e7a 0x93c14b4339835e 0x62c1ba837104e2 0x6f419c82f3116a) (w 0xbec4cf866705c2 0x20c41aa835711b6 0x12ec04b4339912e 0x4dc20286c70e1e)) (q (w 0x2bfc3448c350632 0x1fec51089cb0e9e 0x225c19c86a90ffa 0x25e19b829d1062) (w 0x1ea409bc1af13c1 0x1ce64f787ef0dbf 0x26545324097812e 0x2656383878a8e9f))) (q (q (w 0xce204bc481012d 0x1ff441143398902 0x99c49948238ea2 0xc6435389e502c2) (w 0x1ccc3a689ad062e 0x132c4d389470ff2 0xa7457f86890992 0x99e14e8a45066e)) (q (w 0x62c2a084b11445 0x139c13382f3116a 0x269e44b883110ce 0x121445a82f304cd) (w 0x20c444b8339134e 0x234a04bc09710ce 0x2e40784267933e 0x269e55886888673)))) (q (q (q (w 0x1ce404b4a238b82 0x25e36080a7158a 0x1b0404b883b1191 0x1ce627d88fc8d83) (w 0x151a41dc45d0a8d 0xd3c0a88ab188be 0x62c17c8375049e 0x300e0d78c12958b)) (q (w 0x2e7c45b80b905e6 0x273c5324c3591ba 0x62c32d88b70bd2 0x14f42a384e706d2) (w 0x26ec26c845d0bb6 0x22744928c350662 0x1b0414e80a7106e 0xa7461a49cf86aa))) (q (q (w 0x120c45b4c3586aa 0x264c3998a65189f 0x273c61a8331053a 0xc5424949cf814e) (w 0x251c25c83d117ee 0x30cc3b1833317fe 0x13f439987910f7e 0x17f45eb89930de6)) (q (w 0x29345fc826711b2 0x213c40c887f11ae 0xd5414e899f1036 0x1204338898f00d6) (w 0x120417d881484cf 0x99c1aa88df0ec7 0x2fde60a855a84cf 0x1b040538267139d))))))) (q (q (q (q (q (q (w 0x23745cf88b684cf 0x2e7e3068572939f 0x14f45e984e71365 0x132426585b30b9a) (w 0x2bfc3448b9d0962 0x1cf44d687f508be 0x21ac44d88dd0e66 0xa741868a65106a)) (q (w 0x273a3fac33706aa 0xa74053874f06aa 0xd3a4d9c267066e 0x62c08249cf82a2) (w 0x2b1656288b6973b 0x99c36087f5014d 0x26cc1aa88dd158a 0x29c18682670d0a))) (q (q (w 0x3c01b47f58d82 0xa743a749b3801a 0x29c3fa8c4f066e 0xa84163426784ce) (w 0xbfc106474f8162 0x9a416e47f583b6 0x59c4994ac585b6 0x1f6a627c42b186b)) (q (w 0x190a628c54b0a9a 0x9a413089f70f62 0x313a130c5f30b82 0x4fc5ac47b1928e) (w 0x190c120840104be 0x7b43438689189a 0x15642ab8a0313ee 0x1ea41c289cb0f9e)))) (q (q (q (w 0x17043fe87fb0ffe 0x13c422641ed8be6 0x1132501c42b07f6 0x1fc434383fd0a3e) (w 0x1db4501855712be 0x170462686410dce 0xcc353826102ce 0x17cc0f686a50856)) (q (w 0x1ec601987b084c3 0x156434482bb0de5 0x1f343e587a91396 0x1132130c5c104c2) (w 0x12c4e8851f0ee6 0x3134320813f0482 0x272c3e685590d12 0xe14010840113da))) (q (q (w 0x158453786d50f66 0x17cc0f686a504c2 0xa7c53e41ed8b82 0xbd619d82f484c3) (w 0x24fa226c54917d9 0xa7c37946d58352 0x544205805e927f 0x280e33284a9095e)) (q (w 0x2234006800b0fc1 0x2d5e3338b5694df 0xd824e3c1c5138d 0x158c16e82d902c6) (w 0x7143d289870e7e 0xcba1b0c29b15ce 0x1d025acc3290496 0x2fb616d895592aa))))) (q (q (q (q (w 0x313e3f787a90aad 0xf2a62cc3810759 0xe8449a4c6188be 0x161c1e64c63873e) (w 0x11ec567856498cb 0x319e0d88558959f 0xb6c3a386f715b5 0xd1415b4c69819e)) (q (w 0x31ae34d8007000a 0x9e414b4c6d8cce 0x2e9417383750b1a 0x154029800510c2) (w 0x60403e405385f6 0x8c17380fb04f2 0x9cc1ba4c6f804a 0x31bc06d80f500fa))) (q (q (w 0x1ac4325844300a6 0x1acc17d89a9133e 0x14e333869718da 0x8c0c080db01f5) (w 0x1634053464b804a 0xab440f80531352 0x5dc29240538cce 0x14c6354c6d8966)) (q (w 0xc1c5e140538cce 0x2b6a638c66718df 0x31c44094c7395ba 0x206c2608c7198e6) (w 0x9cc03e4c7589e2 0xc1c07d836f0302 0x21642218c731026 0x20fc35986b109ce)))) (q (q (q (w 0x94011800518ea 0x2aea63ac81b0982 0x60403e85170c4e 0x110c639881301f6) (w 0x1acc35884e710b2 0x8c0048057000a 0x216640d866d004a 0x2aee26084f118e1)) (q (w 0x139c1838c730fb1 0x2aec41f86b310b2 0x206c26082b70642 0x2402987e318ea) (w 0x21664138005000e 0x250255dca450d15 0x31d61ca8c718726 0x31de243858d0d01))) (q (q (w 0x31e617d86670cf9 0xcdc26082991575 0x1f8c42c82ad103e 0x24003800500a6) (w 0x1acc41f4053904e 0x1ac242cc4e709e2 0x31cc40d4abb8c3e 0x26e45384c7b855a)) (q (w 0xa6463fc6f518fb 0xbfc0d787a29903 0x1f6463d82b714ce 0x240038005060e) (w 0xbac42c84b10532 0x30ec1e642b7904e 0xa401180570792 0xade15b805280af)))))) (q (q (q (q (q (w 0x1f6242cc5870cf9 0x142438c3b9902 0x19f263dc009000e 0x12c463d4c818b02) (w 0x199c15b867f00a6 0xade240867e80a7 0x20fa63dc0530cce 0x206c0e286b31842)) (q (w 0xc0461d4c218532 0x2400380051842 0x30ee5ca83c49843 0xa401180090a5e) (w 0x1f1400b87a31842 0x19ec5e585870b1a 0x142588c7b0902 0x14c3338009000e))) (q (q (w 0xa617d866718d6 0x14be05c8a3b15b5 0x14c3338029056d 0x28ee2c689a88053) (w 0xbbc17987e5102e 0x1400380090cce 0x31ae0f687c49843 0x12145ce4c7b8b06)) (q (w 0x8c61088131907 0x30861758053004a 0x1b02642c5811055 0x199c33f4c7b98f6) (w 0x163456687a2990f 0x32260048007000a 0x14341b7828b00f9 0x205c35983050a1e)))) (q (q (q (w 0x201c0f68361107e 0xcc42e08c21101a 0x1e5c156881b00a6 0x1c01487e3066e) (w 0x322464280050012 0x1f8c2e08c210532 0x1400380090052 0x3086240867a8053)) (q (w 0xa601480530cce 0x3082422c845058d 0x14c01488330b0e 0x31ac00b40298cce) (w 0x31ae14a821080a7 0x322650e84e708f1 0x1f7a645c1710655 0x2400380050052))) (q (q (w 0x8c0138c6a8053 0x11c62aa847098d7 0xb9a2aac22b0b55 0x18ac03e4c8d83ae) (w 0x324619b8688991f 0x324e0c584830a81 0x3ba64ac28b04f5 0xc7c1174c97819e)) (q (w 0x4fc09e846a863f 0xfec1fe84689933 0x2d961ac8b6487fb 0x1f5a64dc273052d) (w 0x16341064c9d8bd6 0x327464fc817060a 0x1aca650c023004e 0xc9a651c07d0886))))) (q (q (q (q (w 0x328441b4ca5868a 0x1c3e280171036 0x20bc14d8009000a 0x187431582790c4e) (w 0x3ea650c81b1946 0x9401180fb860e 0x5c5da882e9947 0x71441586150c3e)) (q (w 0x1c00280090536 0xbbc16e81bd193e 0x33c01180270536 0x1f6456d878b0e92) (w 0x139c0b9816d1946 0x2400380050d66 0x2400380050fbe 0x327e28786b2905f))) (q (q (w 0x32822d3c5a7065d 0x12ba417c81b105e 0x11e22d3c1250b4e 0xc1c4c24ca181aa) (w 0x20be41786b0930b 0xf5a651c74905b9 0x289c4134ca786fa 0x20fc40f881b06aa)) (q (w 0x320c41b4a27905e 0x8c17582ef1026 0x8c5ce4c83804a 0x31ec00b4b9d804a) (w 0x20fc0048007000a 0x1fe263dc6830b0e 0xb6c654c7410e6a 0x1e8c64182a3019e)))) (q (q (q (w 0x1f640048007000a 0x1c0028305060e 0x20fc1aa8c7b0012 0x33c05c8bec98f7) (w 0x1463d84850fb2 0xd541518009000e 0x1f7c6418337107e 0x2fb60048007000a)) (q (w 0x289a63dc4c90d0d 0x207c417881b17da 0x2e761838b9c944f 0x12143ec84fb18d1) (w 0xa8c0048007000a 0x1a6a5f6c81f06aa 0x1ccc163833118a6 0x2e437a89931372))) (q (q (w 0x19c46418b9d0fb2 0x32ae00380050012 0x2b0c16d833112a9 0x1f643c980cf0172) (w 0x320c655848517da 0x19c440f83550546 0x2fb600380050012 0x414080818101c9)) (q (w 0x940118005060e 0xd541518c1a804b 0x20fc5f68827103e 0x289c3f1881b105e) (w 0x207e00280070012 0x1400380090fbd 0x25a423c481f903e 0xcfc3638756944f)))))))) (q (q (q (q (q (q (q (w 0x12440838328867f 0x1cfc541475789da 0xd7406582da9507 0x172619d85c88197) (w 0x4425f6c29b14f9 0x5943544c1b8126 0x1b9a0b2c35d05b6 0x7942bc4c838c06)) (q (w 0x32b60f285729957 0x25f2657c22b0c1a 0xa6c6014cb18bda 0x31aa601c0b905de) (w 0x205c1828cb38b12 0x300e0f688331806 0x1a0a541ca830e65 0x13044138cb58902))) (q (q (w 0x31ac00b85c114d2 0x1c00283050b06 0x2792534c0b90012 0x1c5c499817d05ae) (w 0x130426486c7128e 0x211434381c1067a 0x201c00c8a8305ea 0x1cec38289ad101a)) (q (w 0x1cfc06587370fde 0x2e40d782c90e66 0x16aa00cc29b05de 0x1f6c3068549195e) (w 0x16cc2e085b91066 0x29a43d185810032 0x20bc41f8c031056 0x14004881f106e)))) (q (q (q (w 0x321200cc81b000e 0x205400b805703da 0x1c0028487173a 0x2e7202bc3070012) (w 0x15c40940cb890a 0x20dc417883f0032 0x70626084688033 0x14a16bc4f118e5)) (q (w 0x142c388078b02 0x204a406c009000e 0x1a6c25882d7090e 0x20ce41383450ce2) (w 0x20cc01282d70fb1 0x20bc41f881b104e 0x20dc338869b0962 0x2400c87e3068a))) (q (q (w 0x9640f8005000e 0xb5e53884fb14d5 0x2b0c06587930fb2 0x19c434d84b1004a) (w 0x20dc00c87e3068a 0x14417883f103e 0x6640d8009000e 0x9605c89b114e1)) (q (w 0x1b0a065c4e915b5 0x139c35747938726 0x207e13b86b09037 0xcba0d5c1ab034d) (w 0x1c640e7482f8456 0x20ce13a85aa839f 0x1bb24d8c629191d 0x12ec23549e5816a))))) (q (q (q (q (w 0x2a0e25d868a94d3 0x113a53dc17714f5 0x29f25cec52b0846 0x59c50c4c03854e) (w 0x323e0f382e8990b 0xdb2657c1bd05d1 0x9e40f34cb78316 0x3d607a80de9973)) (q (w 0x1aa265dc07701bd 0x1ae20acc15902b6 0x16a265ec6250a22 0x33062538cbf8886) (w 0x8c01385830fe9 0x18442d440238032 0xbac635402787d2 0x31ae338867c8feb))) (q (q (w 0x1fd400b81ed0fc6 0x1459e858d0f8a 0xbac0148009000e 0x2ec23fac019106e) (w 0x204c02b87e30ce2 0xb3c3fa87a305e6 0x1400488370032 0x110c03e47f5800e)) (q (w 0x75c35986b100fb 0x64175802905c2 0x1c4d88cb89027 0xb8432588130d62) (w 0x192e00c82eb0052 0x205c40981730d65 0xb8c32587d905e6 0x6401487f5107e)))) (q (q (q (w 0x1c002800905d6 0x1fd627484788c97 0x11e2409c581078d 0x17f4353481789f6) (w 0xdd40b580f49363 0x78c14b80050d06 0x257c36840f585c2 0x2ec605c846d0ef6)) (q (w 0x32e600c802905c1 0x79c1ba857b052d 0x1406f807702d6 0x20ca661c055000e) (w 0x9e403e483384f2 0xa435982e10d62 0x5cc171407d8032 0x1f6359807d198b))) (q (q (w 0x2762663c0190052 0x25c65c87971986 0x19c43d1867f090e 0x6441b85870b1a) (w 0x20fc00380050012 0x31ac3ef4cb9998e 0x1c00287e31972 0x13040124cb98012)) (q (w 0x120414e8337104e 0x32e43258837102a 0x130456e81309987 0x1f7c40a8481104e) (w 0x330c3cb89d9018a 0x2400380050fb2 0x1f7a413ccb90032 0x1c002882700ae)))))) (q (q (q (q (q (w 0x79a02bccb90012 0x3d44ec48279066 0x20dc40688490f2e 0x15c00b81ed1056) (w 0x2400380050f46 0x192c00c802900aa 0x7b400b40559972 0x8c659805280af)) (q (w 0x1f7c0048007000a 0x24003800500aa 0x1f441f40239972 0x8e00c80290046) (w 0x1ac2014c5011411 0xa7456640538c1e 0x1f6657856280ab 0x1f7a07ac4e908e9))) (q (q (w 0x24003800505f6 0x37a002c0230032 0x188c2aa400782de 0x162434140098a92) (w 0x8e24088148033 0xb9a280c4811795 0xa7c164464b85ee 0xbdc5c7480d8352)) (q (w 0x1b0c12186e09057 0xb341508c990ab2 0x6bc40683930592 0x29ec077483388da) (w 0x56c077483788f2 0x158a0adc0cd08f2 0x251a131c1c304c6 0x2f8449981f1047e)))) (q (q (q (w 0x15640d681a6907f 0x11ec2158478834f 0x117c2be83c6835b 0x69c131883e94f7) (w 0xe4c36a483f8356 0x13c429046d5872a 0x2e3e0028bf895bb 0x17a42f988090f89)) (q (w 0x152430f857897f3 0x30d62118c349933 0x8ba5fcc00517f1 0x50c09442498492) (w 0xc7e125831e995f 0xd82659c4fb0d49 0x514195436185da 0x144a54cb982a2))) (q (q (w 0x24f6002893c9297 0x17a4a4c0051291 0x144a6405f800a 0x29360028a4c929b) (w 0x27aa4ddc0051375 0x1452a49eb800a 0x2dc60028b7094ab 0x2cc22f0c0050bc1)) (q (w 0x144044b31800a 0xee002803a9013 0x1d201cc0050071 0x1401b4075800a) (w 0x1c60028070806f 0x1ca5cdc0051735 0x145d44073800a 0x2dee0028b7a9753))))) (q (q (q (q (w 0x29225fdc00517f5 0x144444a49800a 0x2cd60028b349113 0x26ca5f9c00517e5) (w 0x1450149b3800a 0xdee1bd8474800b 0x1f62501c29b1461 0x21e4006800f0016)) (q (w 0xe9c0f0803a8fb3 0x197a661c5730ae2 0x3c3f24cc7852a 0x3326440800d0016) (w 0x1b72665c62b0d61 0xcdc19d835f0eb2 0x1d66149836e86bf 0x1d641b8817f00bd))) (q (q (w 0x1d660ec857282ff 0x1a6c34b834913d5 0x27ac1a38698999b 0x333e66684db1662) (w 0x1b0c08882a914f9 0x9b437186eb0e1e 0x10a40af80930266 0x1e2424784910d52)) (q (w 0x334e0a0812a99a3 0x335620c815100bd 0xf1a66bca71181d 0x47c0a94cd98086) (w 0xad43f24cdb8686 0x8b42d74cdd8566 0x33862da859899bf 0x195a671c34d1279)))) (q (q (q (w 0x31641e64ce5852a 0xe041cc4c598796 0x392673c3cb079a 0x3960828103013e) (w 0x2b6a674c19d03c9 0x16241074ceb8f06 0x6f40e2887d060a 0x2572676c08d0112)) (q (w 0x2b32677ca7d0e82 0x2b32678c29d05e6 0x167c3584cf385da 0x13c31c80510bc6) (w 0x167e33180f70d2e 0xc34440836110f9 0x17041a78b01060a 0x13435885691122))) (q (q (w 0x19ec420807f009e 0x167c45086630cfe 0x16e457c456994f2 0x167e047808d0b66) (w 0x198c33d856915ad 0x29e633189e68ad3 0x198c0f68bcb1121 0x15a44528a791132)) (q (w 0x2b9c50d89f895af 0x16341e2887d0736 0x153c04780890732 0x1442f185491122) (w 0x16cc2b488a5009e 0x3dc56b88a10d2e 0x198c33d8a791132 0x15a609384ac809f))))))) (q (q (q (q (q (q (w 0x2c1250dc3870731 0xcc41664a798982 0x1b5443e869b05e6 0x1e3c3c080910b1a) (w 0x22842a485510a9e 0x130c260846d0d7a 0x21e44468a710172 0x26e439e84870902)) (q (w 0x1fc40587ad0f5e 0x13c07b86631082 0x16cc2e08a908123 0x1e042c6887d15ce) (w 0x1a5a07bc0f70cc6 0x153c07b478f8cc6 0x2443d385490122 0x3de58088808123))) (q (q (w 0x1e063c0838b078d 0x13c2a4857b1321 0x1e02027c0911132 0x2240288a1b0b0e) (w 0x13c0488899011e 0x24625d8686809f 0x298a3c0c5b714c5 0x1d2c227480b8b82)) (q (w 0x19ac17b82e28e97 0x3e607c80c29323 0xcb2531c5b90ab1 0xe2c1d64a91824e) (w 0x13e027889c8717 0x29f2035c48100d5 0x1ac44e4ad78576 0x2be61f584a680d7)))) (q (q (q (w 0x108e211842f0c81 0x18fa217c46512c5 0x2cf231fca1d135a 0x140c23c496385ee) (w 0x1e642824b3d819a 0xd6c35345058d92 0x118c33746c98bf6 0xb8c42182e68f33)) (q (w 0x40c04f80c09087 0x22c044804d020a 0x27e265868a809b 0x11e2365c6cb0f05) (w 0x24ca67ac6a902c6 0x65c0dc4cf784d6 0x1ff267cc211041e 0x15ec44a47858f0a))) (q (q (w 0x11d244ac5c11132 0x1b2e27884c10d96 0x197267dcaeb0a49 0x17a42f988990b0e) (w 0x158a67ec08f011a 0x33b44c4cad91312 0x21f443c829b035e 0xbec18283071102)) (q (w 0x7b444c8a8905d6 0x1d142b14a8999fa 0xbec4408ced0536 0x19c467e885905d6) (w 0x33b654488a11542 0x221433e858d0d81 0x2340458377068a 0x1a8454488a10ce2))))) (q (q (q (q (w 0x6bc4c44a8999da 0x21f443c81c50536 0xbec18283071102 0x262667e8a8905d6) (w 0x2b64399873f154d 0xc1c44088790536 0x2a260d782eb05f6 0xddc1a286c11109)) (q (w 0x1a84046808b1512 0x22444ea887d1542 0x19f2045c6711312 0x21f4045857b1512) (w 0x22443388aa113aa 0x2c8c089408b9312 0x14945a0871104da 0x13c44f88aa508d6))) (q (q (w 0x1fcc3bc89ad0f42 0x130434387ef0fd2 0x224404588a1112a 0x2234420807f1312) (w 0xedc355407f80d6 0x44e14d87d08117 0x158a03fc07f1139 0x9a630486a704d2)) (q (w 0x1e9a3e8c6151479 0xe6c23d878313da 0x16042b985750c3e 0x1fc45287d11132) (w 0x33c0de889d009e 0x2204580889c8f4f 0x1cfc5d647a78f4e 0x130440547d18e66)))) (q (q (q (w 0x160435e8ce69083 0x2274047808900a2 0x206c23a40518172 0x2e41648733143a) (w 0x1af414d80f68d7b 0x15c41cd82f3035e 0x187c027889d0b02 0x3de03f88a500a2)) (q (w 0xa6c16e89731509 0x294c44082ef019e 0x16042b880f710fa 0x13c028861f113a) (w 0x13e3d3807f114a 0x14658082ef1101 0x7fc00a83ad078d 0x224036806f03d2))) (q (q (w 0x13e1c7804f011e 0x234044858d0415 0x1b417f804e80db 0x21f40d2804f937e) (w 0x16cc57385590aae 0x28bc44e86710d2e 0x2b9c027887c80db 0x17042ab89e1034a)) (q (w 0x13e44e806d1142 0x2a5a037c58d0799 0xf3444e80f78b1a 0xe3c4f0808f0112) (w 0x1b445085c10aae 0x844573887c83ff 0x7fc44e867701ee 0x6942e0808d0112)))))) (q (q (q (q (q (w 0x13c03688a113c2 0x19743078a4e809f 0x1fc452808f011a 0x13c44c889d0b0e) (w 0x19c436789e680db 0x227403f88a51346 0x13e027889900da 0x21f4036c305137d)) (q (w 0xd145808b17159a 0x1a6c02883310b66 0x227451786710d2e 0x2262e0836080a3) (w 0x22942e0859f1131 0x28a4027407f80fe 0x228403f806b111a 0x44060404f80a2))) (q (q (w 0x1ae0e982e080a3 0x1fd203fc22d0b55 0x121c026408d818a 0x22740278879060e) (w 0x13e18489be809b 0xa6c047cca30f71 0x2e417782c681ef 0xd8619b884483ff)) (q (w 0x3a63f780e90fe5 0x14822cfc2ad05c1 0x2eb235ec4ed096a 0x13bc23a46cf86aa) (w 0x1ee6383877e8f4f 0x2fea40dc1311251 0x19c446e4845801a 0x34404487991be)))) (q (q (q (w 0x21f6026800b001e 0x21f2003c0a3000d 0x3c3e24881947e 0x2216026800d0016) (w 0x3142446c38f0785 0x66412448918a92 0x67e0cf831e8493 0xc9a18fc2751571)) (q (w 0xbdc6464895855a 0x22762a88cde9133 0x30d2450c54d1741 0xdfc00148a5810e) (w 0x26264148be48007 0x14ba4d1c083160d 0xc45f0452f85de 0x28be35080a6937f))) (q (q (w 0x1b5251ec03318c5 0x7c0d546d5803e 0x25e3508096803f 0xd7a0d5c1eb04cd) (w 0x2ecc2254267867a 0x137402d84e086bf 0x18b403d862e8897 0x13862de8c6689bb)) (q (w 0x1b02297c29b0a5d 0x7ac04b462d8d42 0x18be0268844812f 0x10410746c184f2) (w 0x28fe0208210908b 0xe62527c1af14cd 0xf261e483cb081e 0x10c4308013075a))))) (q (q (q (q (w 0xbfc33b86750602 0x13433382e105d2 0x3c00587e2881f 0x289a33bc04d001a) (w 0x1e0c2b085630742 0x1bbc53e839312ca 0x248448d85b512c2 0xa6c33b861d0c4e)) (q (w 0x143c360840f10f2 0x1acc2f484e70a1a 0x244c44f88390d62 0x25544ae48618ce2) (w 0x11ac258883692ab 0x1d1c3bb87050dee 0x2e4177895d0e82 0x1512382c29b019e))) (q (q (w 0x33cc46647478316 0xa6c29788b916a2 0x22e4183836e906f 0xcc419388ef0912) (w 0x21e441b86710cce 0x9dc13c8273081e 0x1acc27384430c62 0x248448d85b50d62)) (q (w 0x12cc21248378ce2 0x554289893711fa 0x189c31285630cee 0x1e0c3bb86b10bd2) (w 0x2b9a513c89f1072 0x233417681af0c7a 0x22e44b48b510ac6 0x25945138adb08f2)))) (q (q (w 0x227c41c895f0e42 0xe841cf86ef09ce 0x1acc14d84e71406 0x289e31386b08c7b) (w 0x18f2357c6250d5d 0x5cc5e8463d8ce2 0x1ac435986250cee 0x18f446f8a270cce)) (q (w 0x21844848921106e 0x2c2231ec6711226 0x19841d0839f0e92 0x2b6c45c48379462) (w 0x1e0c4dc830719ae 0xa7453e86f506e2 0x294e198832911de 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,0xcc04b0238088024004),(2,0x3d41bc0db05e82b0134090),(3,10403119255),(4,0xec075839c1760af),(5,0xce0570278126090),(6,0xce057028c13c090),(7,0xce06182b813c090),(11,0xf00610288124070),(12,0xf907883601700a9),(13,0x8c00e0032005),(15,0x26010805202500e0048020006),(17,0x7c83c41c20b8),(18,0x5c01e00e0064019),(19,0x1e20ec07583881b60cf),(20,0xbf01fc0ce04f),(21,0x610288124007),(26,0x610288124089),(27,0x61028812e092),(28,0x61029c144092),(29,0x638308144092),(31,17716936713),(33,92369178460297),(37,0x33204c0160070020004),(38,145),(39,0x7c83d0152099),(40,10940022933),(41,17114734827),(42,0x6c01e00ec070029),(43,0x3c01840a204901fc0fa067),(47,0x6602b0138090),(52,0x32a04e0170078020006),(53,0xb805b82c81520a3),(54,16712106153),(55,0x1f20d80680310152088),(56,0x61028813e092),(57,0x6102bc144092),(58,0x678308144092),(62,0x2cc0b705902580dc067),(63,0x1dc0ec07583881760a3),(68,0x3e81c40ce03a01b80a4020006),(69,0x16703f81b80bc03e),(70,0xab025c0c205b),(71,0x2ce03801b80c804c016),(72,0xbe01f40d805b),(75,0x7801fc076029),(78,0x34203200d0058028013),(79,0xbe01f407801d),(80,0xee07603ac1ce0ca),(83,0x7f038015003b),(91,0x26807d01c00c803a019),(95,10201768082),(96,10470203538),(97,10470228117),(101,0x156030816c06e019),(107,0x12801c00a4048011),(111,86871620378770),(112,0x5b026012e092),(113,0x5b0278130097),(114,0x3601700b60500278132088),(116,0x17d03081780b8019),(122,0xab01840b6046),(123,0x16701c00dc04c016),(124,0x6c82e4138095),(125,0x1f20a004c8258128088),(126,25703448644),(137,0x9b00f806e019),(152,0xab01fc0c2016),(155,0xb201f40e2029),(157,0x1a403e81840bc01d),(172,0xbf01fc04201f),(173,0x2ac11801c007c032014),(178,0x5f826c07f01c00dc06401f),(188,0x2c006102f014003e019),(189,0x1200108078038018),(190,0x120030008403c01c),(191,0x1e20cc05e02e013e090),(198,0xe00508278138098),(206,0x5e02ec14e0a3),(207,0x5e82cc15c0ab),(211,0x2c806c026010805201c009004000c004),(213,0x1fc0f803f80fc076029),(214,22951878678),(218,11476992165),(219,11275640994),(220,11544076450),(221,11544101029),(223,0x166037019c052023),(224,0xaa01f40c2044),(228,0x166037019c06e023),(230,0x24c03601700a004e022),(231,0x31a06601700a004e022),(242,0xb605702a014e0a2),(243,0xe605702a014e0a2),(244,0xe605b02b814e0a2),(246,69827377897575),(251,7248166953),(255,0x13401e00dc064019),(283,0x12a01d00c4056022),(290,0x6700d803c01800b4054024),(292,0x5d02b81560a5),(304,3416099),(305,0x59825006701c00bc052024),(307,0x7d02600fc07a0360170078020004),(308,0x17e0b301fc0ce02f),(320,0x13001880b8058028),(321,0x13003800c405c02c),(331,0xf005882b81580a8),(347,0x7c83d01c20b8),(363,0x7f02e016c06e019),(378,25502392365),(392,3137595),(399,0x5d02b01560a7),(402,0x3b01d60de06d830c1760b3),(409,0x13401d80e005a029),(410,0x9a00ec04801d),(412,0x11801c006402c008),(415,0x3e013007a03a0160070020004),(431,0x2c007103081780b802c00e006002e004),(432,0xfa06c01d80e0064014),(445,0xab017808a043),(450,3449191),(453,0x73038c19c0c7),(456,69825901224006),(460,13691822274),(465,0x6740dc06c03581780b805b01d804000c004),(470,0x73033818e0c2),(475,3137895),(484,0xe806c0318184088),(505,0x1e00ea07001fc0de060),(510,22817677389),(519,0x3e41ea0e606f833816e0a6),(528,0xda06702b813c05a),(529,0x17003881b00be04f),(530,22817767443),(535,0xde06e036c176093),(538,0xe806f836019e088),(549,0x7e03801ba0da),(550,0xf107583a01ce0c6),(551,0x150038014409c04c),(560,0xf0070034419c0cc),(568,0x154036817004a014),(574,0xfe06102300dc04c019),(580,51681006379033),(587,6174572580),(603,0x2b406102f016c07601d),(610,0x2fc16003f81f40c204c01700b003c01c00c004000c004),(611,0xbe01f40c201d),(622,0xfe07803bc1d40e6),(624,23891632173),(636,0xab019c0b604f),(640,0x7c83d01ce0e1),(642,0x7e030017c0b404e0170078020006),(650,0x7f03801be0da),(652,0xfe070037c19c0af),(662,0xf40750398136093),(663,51681073487897),(681,3383351),(682,0x1dc0ec07583881760af),(692,0x1b80db0690328176093),(719,0x5d82e016e0a6),(723,0x7783ac1bc0db06902ec16409f),(740,0xbe01f40e202d),(751,0x7e03c01da0ea),(752,0x3b81d60e205d82c8154090),(762,0xbf817806e019),(773,0x7003781a80cc04e0170078020006),(790,0x7802a00fe03b),(791,0x6702b814e09e),(798,0x1fe0f907a83c01cc07c),(799,27717001295),(805,0x5b82a414c096),(816,3538994),(827,0xfc06702b813c07c),(855,0x7f83ac1bc0cf),(859,0x7f83c41bc0af),(861,0x30a042011004800c004),(862,0x2c007f03e81840b6050),(863,0x312042011004800c004),(864,0x77833814e09e),(865,0x31a042011004800c004),(866,0x322042011004800c004),(867,0x32204c0160070020004),(868,0x17e03f81c406e02f),(869,0x7f03e81b00c2046),(870,0xb381fc0dc05e),(871,0x26c07f01d80e006e026),(872,23891312681),(873,3547433),(874,0x8a02500e0048020006),(877,3252489),(878,0x30804c0160070020004),(879,0xd281f40e2029),(880,0x31804c0160070020004),(881,0x32204e0170078020006),(882,0x35a03200d0058028013),(883,0x30a04e0170078020006),(884,0x4e02600b805801e00e004000c004),(885,0x31804e0170078020006),(886,0x36203200d0058028013),(887,3473458),(888,0xaa01f40c2005),(889,3448882),(890,3506226),(891,3514711),(892,0x7f02f00ec06e032),(893,6308642838),(894,0x4e01b00b803c01800b8048020006),(897,3449113),(898,0xe106800f806e019),(899,3547417),(900,3186971),(901,3219739),(902,0x7c83d016e099),(904,0x160030817007e01f),(908,3252519),(911,3449129),(912,3481897),(913,0xdb05d82c8154093),(914,3186987),(915,3219755),(917,3514715),(922,3416373),(923,3449141),(924,0xfc06d01fc0f805f),(926,3547445),(927,3383607),(929,0x17d02f01700b604a),(930,0x2ce03e01c00dc064026),(931,0xe106f03601a0099),(932,3547447),(933,0x38014409c04c0160070020004),(934,3383611),(935,0x13401e00e0032013),(937,3547451),(938,0x30807c01e80e805801c),(939,0xad02f01760b203f81840b805b),(940,0x1dc0e8073838815e0a9),(941,0x17c03e81b00c205b),(943,0x610288124005),(944,3383643),(945,0x7c83c41c20b7),(946,3187019),(947,3219787),(949,3318091),(955,3416405),(956,3449173),(958,2793522),(960,0x7d03881ac0b8044),(962,25703464982),(964,3416411),(966,0x610288124011),(967,0x7e83b01c60dc),(969,0x31a045011004800c004),(971,0xc205d028812403a),(972,0xf4071036c1860b2),(976,3514721),(977,0xc20540288124028),(979,0xab018409e046),(980,3449189),(981,0x16003081700b6050),(984,0x5f026011c07e02e0160070020004),(986,0x17e03f81c40ce05e),(987,60480052510790),(988,2793753),(989,3383659),(990,3416427),(992,3481963),(994,0xe60610288124066),(995,23958618180),(996,0xd806202200a2047),(999,3481969),(1000,0x26a03e01d80e006e026),(1002,27716444215),(1003,0x6e03380dc064029),(1004,0xce0570278130018),(1005,0xea061028812406a),(1006,0xfe061028812407e),(1007,0x7c0308144092),(1008,0xe00610288124060),(1009,0xfc061028812407c),(1010,0xc205b0288124036),(1011,1400997),(1013,0xea05702b01560a7),(1014,0xee07583881940ad),(1018,0xab01840b6016),(1019,3137905),(1020,0x13403e80ec070029),(1026,0x3f01e00ee07583881980ca),(1027,0x7c83c01d20c205102480fe07d),(1028,0x1dc0e70710308144092),(1029,68727060791364),(1030,0x9a00e0046014),(1031,0xcd05d0278136092),(1033,0x1f20e70680318188088),(1034,0x7c83c41b00b8),(1035,0xab01fc0b6016),(1037,0x2ac0fe07e01f00c2016),(1039,17114194091),(1041,0xd201fc0da06b01f00f0076032),(1043,0x3b01d60e607102a014e0a2),(1045,0x7382ec16e0a9),(1047,0xeb05d82c815e09a),(1049,0x2c815409a013007002900a004000c004),(1051,0x6702f00f8070037019004000c004),(1053,0x1e20e106e036019a0a0),(1055,0x5982c8128033813809804201c00a403c01c009004000c004),(1056,68727060832324),(1057,0x1cc0b805b82b8150096),(1058,0x1d00b805802a414c099),(1060,0x7d03880ec070029),(1062,0x1dc0ec07583881620ad),(1064,0x3c01dc0eb07102c415c0a8),(1066,0xee074039c18c0c3),(1068,0x7c83d01e20b8),(1070,0x2ae03801b80c804c016),(1072,0x1fe0f907a83981c207c),(1074,0x17e03f8178076037),(1076,0x7803a80fa06d),(1078,0xb201f40d6044),(1080,0xdf05d0270136092),(1082,0x2d407103601ac0ce04a),(1084,0x7a82d80f8036),(1086,0x1dc0e7071033815c09e),(1088,0x1dc0e8073838815c09e),(1090,0xe606702b813c066),(1092,0xfd07a03ac1b6090),(1094,0xe806c034018c045),(1096,0x73838c12406a),(1098,0x5e02ec16e0aa),(1100,0x5b82bc152096),(1102,0xec07583281760a3),(1104,0xee073831815e0a3),(1106,0x31005f02880fc05c006),(1173,0x1d00e706302dc1660a9),(1174,0xee07603ac18a0c3),(1175,3121509),(1176,0xaa81f40d805c),(1177,0x31004e0170078020006),(1178,0x4e02100b804401e009004000c004),(1179,0x67027010806e02700f0048020004),(1180,0x3881b60d206783181880c3),(1181,0x17e03f81b8076037),(1182,0xfd07683ac138090),(1183,3448867),(1184,0x4c02100b004401c009004000c004),(1185,0xec075836c1860aa),(1186,0x16603881ac0ce026),(1187,0x31204c0160070020004),(1188,0x3b81d60e205e82a8138090),(1189,0x1fa0ed07582f4176090),(1190,0xfd06e836c158090),(1191,3137877),(1192,0xb201c40d6044),(1193,0xf4075839c1a40b2),(1194,0xf807803801b80c8032014),(1195,0x3f41de0eb05e02ec15609a),(1196,51683221094468),(1197,0x7c839c1b00b8),(1198,0x26c03e01c00dc064019),(1199,3481957),(1200,7248314418),(1201,0x7382dc1640a9),(1202,3481959),(1203,0x7002600c0015),(1204,0x338138084037013805c020004),(1205,0x7f83c41bc0cf),(1206,0xbc05d82bc15a09a),(1207,0x7e83d019a0cb),(1208,0xfd06e02f01760aa),(1209,2810167),(1210,0x17d03701b00d602a),(1211,0x16a03e81b80d604a),(1212,0xf1075839c1940aa),(1213,0xf907383181520a3),(1214,0x16a03881b80d602a),(1215,0xee07583281760a3),(1216,0x1fe0ef073831c13c090),(1217,14832672962),(1218,0x7c83d01c2099),(1219,3383655),(1220,0x73019809c04c01700b003c01c),(1221,0xce04601b80a4048014),(1222,0x13403e80ec070024),(1223,0xf907a03c41ce0d8),(1224,0x7182dc152096),(1225,3383346),(1226,2810137),(1227,2801671),(1228,0xf90548280132096),(1229,0xb305580ce04f),(1230,0x7c82dc14c096),(1231,0x7c83d01b00b7),(1232,0x7c839c170099),(1233,0x13805c02100f0070030006),(1234,0x5d82dc14c096),(1235,68726724984868),(1236,0x7c83d01d00b7),(1237,0x7e83e41d00b7),(1238,3383679),(1239,2924853),(1240,0x17e03f81ac0ce03e),(1241,0x19c0ae04f025c124090),(1242,22885007428),(1243,7248314388),(1244,3514709),(1245,0x7e833017a090),(1246,0x1f20f107402a414c088),(1247,0x67027010805202700f0048020004),(1248,0x1d00e706182dc1660a9),(1249,0x1d60de06d834818609a),(1250,60480052191273),(1251,0x165037019c06e029),(1252,2785285),(1253,3416445),(1254,17114734823),(1255,0xfc06e82f41740ac),(1256,0xbf01fc0a204f),(1257,0x7c83d01e20a9),(1258,0x7c83d01ce0a9),(1259,0x17f03881b80d8030),(1260,0x5d82e016e096),(1261,0x7882e01520a0),(1262,0x17e0be05800fe07d03081780b803b00e004000c004),(1263,0x7e82ec16e09a),(1264,0xb201f40e2024),(1265,0x7e83d00ba03d),(1266,0x1b1019006802c013),(1267,0x7c83d01e20d8),(1268,0x1fc0dc03e01c00dc064026),(1269,0xfd07883b4138090),(1270,3416421),(1271,0xbe01f40e203b),(1272,0xbf01fc0c203e),(1273,0x5e02ec16e09a),(1274,0x1dc0e8073838816e0a9),(1275,0x16603f81c40ce026),(1276,0x16603f81c40ce046),(1277,3383355),(1278,3121493),(1279,0x17d01e00e0064014),(1280,0x1fa0f1074034019a0b0),(1281,6308806711),(1282,0xfa05c01e00e0064024),(1283,3137893),(1284,0x17e03f819c0bc04f),(1285,0xbe01f40e205c),(1286,0x1dc0ec07582f01760aa),(1287,5),(1288,0x15a03081700b601a),(1289,0xb281fc0dc05e),(1290,0x27407d01f00ec06401a),(1291,0x7a82e016e096),(1292,0x2700fc0740360170078020006),(1293,15235383493),(1294,3383639),(1295,51683221094420),(1296,3449175),(1297,68727060529188),(1298,69825498497086),(1299,17114685615),(1300,0xb281f40d8061),(1301,3137917),(1302,0xee07583a01ce0c6),(1303,0x7002a00fe03b),(1304,6308806706),(1305,0x17e03f8184076037),(1306,0x1c20d8054826412c088),(1307,0xf107603a01a00af),(1308,0x7882f01700a9),(1309,0x7c83d016e0a9),(1310,0x33811c05c02200f0048020004),(1311,0x1d00b805802a4148099),(1312,0xe106f0340140099),(1313,0xff07883a019e0b0),(1314,3121202),(1315,0x5e02c013e097),(1316,0xfd07a03b01b6090),(1317,0x7e83d01b809d),(1318,0xfd07a03c41b6090),(1319,0x5c01c00c8052019),(1320,0x1e20e807383401600af),(1321,0xfc07c82c814009a03e01780b803d),(1322,0x1da0ea0708374158090),(1323,0x5b82c81520a6),(1324,0xf1074039c15e0a3),(1325,0x5f81e00ea05b01fc0bc03b),(1326,0x2680b005000c8048014),(1327,1663173),(1328,0x2b406b02f01700b603b015804000c004),(1329,0xb201f40d6024),(1330,0x13401e00c8052019),(1331,0x5c01c00c8048019),(1332,0xaa01f40b6014),(1333,0xaa817806e019),(1334,0xbe01f40d605c),(1335,0x1c00ce06102b813c060),(1336,22817767449),(1337,0x7f03881ac0bc032),(1338,0x7503381960c5),(1339,0x13401c00c8052019),(1340,0x17c03e81c40d6061),(1341,0x1e20e70708318188088),(1342,3416114),(1343,3416123),(1344,0x2fe03e01c00dc064026),(1345,0xbe01f40b603c),(1347,22817570841),(1349,0xf107603401600a9),(1350,0xff074839c1bc0a7),(1351,0x13601c00dc04c016),(1352,0x1b60bc05d82c8154093),(1353,0xf806702b813c090),(1354,0xbe01f40d603c),(1356,23891632205),(1357,0xbe01f40d8061),(1358,0xbf03bc0fe061),(1359,0x16603f81ac0ce026),(1361,0x16503e81b00b803c),(1362,0xbf01fc0dc061),(1364,0x17e03f81c40d6061),(1365,0xb281f40d603c),(1366,0x15503e81b00b803c),(1367,28253716516),(1368,0xf107083701b00a0),(1369,0x16603f81ac0ce046),(1370,96768365953177),(1371,27649736740),(1373,17114685671),(1374,0x3d01d40e606903081640a2),(1375,0x3a81bc0db0670330176093),(1376,68727060791332),(1377,0xfd07a03841b60bc),(1378,0x26c03801b80c805e016),(1379,0xe8073831816e0a3),(1380,0x1dc0e7071031816e0a3),(1381,0xd201f40d8061),(1382,0x6c01e00e0064029),(1383,56629546762262),(1384,0x166037019c06e029),(1385,0x1b60d305d027813809b),(1386,0x17e03f81c40d605e),(1387,27984896037),(1388,0x13401c00c8048019),(1389,0xab017806e019),(1390,0x16003f81840b8050),(1391,0xab025c0fe061),(1392,23892697156),(1393,0xd201fc0dc05e),(1394,0x5e02ec12e093),(1395,23891640361),(1396,0x16603881ac0ce046),(1397,0xb081f40d805c),(1398,0xfa06102f0170078020),(1399,0xbe81fc0dc05e),(1400,0xfe07d03701b00bc05c),(1401,0xbf81f40b803c),(1402,0xfe07803b01d60e607103381940ae),(1403,0x1fc0e206e0360140076037),(1404,0x1d60de06e036c1a40c3),(1405,2892119),(1406,22952468574),(1407,0xbe01f40b803b),(1409,0xb201c40d6029),(1410,0x17c03e81c40d605c),(1413,0x7e83d01b80bb),(1414,0x2ae03e01c00dc064016),(1415,69826371108934),(1416,0x1dc0e807383881520a3),(1417,0xbc05802a4140099),(1418,0xba059827813809b),(1419,12483739699),(1420,0x17003e81c40dc050),(1421,0xab81fc0dc05e),(1422,0x7e83e41d00d8),(1423,0xf407103481760b7),(1424,0x1a403e81b00b803b),(1425,0x1a502f0170042019),(1426,23892107372),(1427,24092852294),(1428,17114734767),(1429,6174572594),(1430,0x7a03881a4033),(1431,0x5b82c813e099),(1432,0xfd0708374158090),(1433,0xbf01fc06e01f),(1434,0x3f41e80de06e036c1a4090),(1435,0x7803b41d409d),(1436,0x7382dc146096),(1437,0x27407f01e00ec06e01a),(1438,0xab01fc03e019),(1439,0x5c02dc14c017),(1440,0x2fc16003f81840b804f),(1441,0xf107703a01c20b0),(1442,0x7c83601700a9),(1443,0x1c20de06d82ec13e096),(1444,0x700284136098),(1445,0xeb05e02ec1640a3),(1446,0x17e03f81ac0ce05e),(1447,0x1700a9050026412c094),(1448,16711491737),(1449,0x7c83a0170099),(1450,0x7e83e41d80dc),(1451,0x7e83b01760b3),(1452,0x5d82c815a09a),(1453,0x7082f016009d),(1454,0x6f82e016009f),(1455,0xf107703a019a0b0),(1456,0x17c03e81c40d603c),(1457,0xab01fc0b6046),(1458,0x17e03f818407601f),(1459,0x17e03f818406e01f),(1460,0x26c06f01c00dc06402f),(1461,17114603739),(1462,0xed07502b81560a2),(1463,0xeb05e02ec1640ad),(1464,0xf107683ac138090),(1465,0xdf05e02ec16409f),(1466,0x5e02e013a09b),(1467,0x3b41d60dc06d834815609a),(1468,0x1b00b80548280132094),(1469,0xfd07a03ac1b8090),(1470,0xec075839c1b60cf),(1471,0x7e83e41d80bb),(1472,0xf107603a019e0b0),(1473,0xf1074037c19e0b0),(1474,0xbc05c02c013a099),(1475,0xfd07a03c41d60bc),(1476,0xbf01fc0b603e),(1477,0xfd07a03841b60bb),(1478,0x1b00b80548280132096),(1479,0xfd07a03ac1c2090),(1480,0xfe07501f80fa06d),(1481,0x2c80fe07501f80fa044),(1482,0x73037c18e0c2),(1483,0x1c40df069033c1880c3),(1484,0xf1077039c1c40c6),(1485,0x3c41dc0eb0710328138090),(1486,0xb005400e006102f8170098020),(1487,0x1e20eb074039c1c40a6),(1489,0x1de0e205902bc1480a3),(1490,0xe006f8284138098),(1491,0xea05b01f40da036),(1492,0x3b81d60e205d82c8146090),(1493,0xf807003680fa05d),(1494,0x26c03e01d80e006e026),(1495,0x7f03801b405f),(1496,4563738649),(1497,0xb001840bc011),(1498,62129588027433),(1499,8389402683),(1500,2891826),(1501,3137586),(1502,0xaa01840b6019),(1503,22817767501),(1504,22817808461),(1505,0x7c83d0170099),(1506,0xf4071036c16e093),(1507,0x2600b004201e00e0060020004),(1508,0x5e02e016c06401a),(1509,0x7c83d01ce0d8),(1510,0x16c09804201d80b004401c00d804000c004),(1511,0x5c02dc164017),(1513,0xfe04e02600fc07602c00e004000c004),(1514,0x2ac0f005b01c00bc019),(1515,0x7f035819c0bc032),(1516,0x26c07f01d80e006e016),(1517,0x29604c0160070020004),(1518,0x2cc07f035819c06e029),(1519,0x16006881840bc05c),(1521,0xf107703b01a00ad),(1523,0x7c03801b40d404c0160070020004),(1524,0x7c83d01ce0b7),(1525,0x31206102e80b0020004),(1526,3416119),(1527,22817759309),(1528,0x75037c1960c5),(1529,0x1fa0f407582f0138090),(1530,0x5c01e00e0064014),(1531,4563812388),(1532,0x3881840a204901fc0e206f),(1534,0x6f82f016009f),(1535,0x9a00ec07001d),(1536,69826371108923),(1537,27984846867),(1538,22817767453),(1539,22817808413),(1540,0xee07603ac15a0a3),(1541,0x7c83d01ce099),(1542,0x7e83d01b609d),(1543,0x7c82e406c018),(1544,0xee07603ac1ce0aa),(1545,30789681315860),(1546,2924594),(1547,0xde06e036c1a401b),(1548,2531387),(1549,0x23403a00f0070036015),(1550,0x6242a80610160064020004),(1551,2940978),(1552,0x7c83d01d00e1),(1553,0xab0178036013),(1554,0xf807301fc0de06b),(1555,0xf107603a01a00ad),(1556,0xb281f40d803c),(1557,0xfa06102f0170076020),(1558,0x3e019c0c20570278124090),(1559,0x67030815c0a804f0248120028),(1560,0xb201f405a029),(1561,0x6200fe04e01f80ec020006),(1563,0x12801c00a404c008),(1564,0xdc06d834819409f),(1565,0x3981be0d80680310184088),(1566,0xf4075834816e0a3),(1567,0x4d80fe03b01c00dc064019),(1568,0x15605c02dc16405e),(1569,0xbe01f40c203b),(1570,0xfa06c03081780b8050),(1571,0xb201c409a029),(1572,0x9400e0052011),(1573,0x17e03f81c407602f),(1574,0xb801c40dc011),(1575,25569361988),(1577,22818824212),(1578,0x16503f81c40d605e),(1579,0x7f03881ac0bc044),(1580,0x1d00e606c034019c088),(1581,0x2fc0ea07301fc0e205e),(1582,0x5940e206e03580fc07a03b),(1583,0xd281c40d6029),(1584,0x1e20e8070836018c088),(1586,0x1f20f106c0340188088),(1587,23891640365),(1588,0xbc03e01c00dc064019),(1589,0x7e83e41d00b8),(1590,0x16005081840bc05b),(1591,16712106137),(1592,0x4c02280b004401c009004000c004),(1593,51683220971545),(1594,0x2280b004401c009004000c004),(1595,0xf907a02e0152099),(1596,0x7c83a016e0b3),(1597,0xbe01f40d804d),(1598,28790456345),(1599,6174425113),(1600,0x7c83d01ce0b8),(1601,0xc281fc0de06b0170078020006),(1602,0x2f813807e03a01b00b8020006),(1603,0x7c83601700b3),(1604,27717787670),(1605,0xdf05e02ec15409f),(1607,0x39816e0b205702a0144096),(1608,0xbe01f40d803b),(1609,0x7083781b8099),(1610,0xee05782a81520a6),(1611,0x23003801b8080032014),(1612,0xff075839c18c0a6),(1613,0xf007782c41580a8),(1614,0xe206b03380dc064029),(1615,17114603679),(1616,0xab017806e01f),(1618,0x7e82ec1640aa),(1619,0x29405a0270130096045),(1620,0x13703e80ec070029),(1621,0x77039c1c40c605b02b81500a2),(1622,0x7703a01ce0e205b02b81500a2),(1623,0xbd05d0278136092),(1624,0x16a03f81c40d602a),(1625,0xbf01fc0dc05b),(1626,0x7c83a01c20b8),(1627,0xe105e02e0160099),(1628,0x6e82ec15409d),(1629,96217469214866),(1630,0x7f83ac1b60cf),(1631,0x1d80eb071037c19e0ca),(1632,0x7603ac1c40dc06d834819e0ca),(1633,0x1dc0e8073838816e092),(1634,0xdf05c02dc16409f),(1635,0xf107603a01a00a9),(1636,0xce05b02b813c036),(1637,17114652847),(1638,0x1fa0f40788370176090),(1639,0x1fa0f40788384176090),(1640,0xd085f80fe06f02f01700b604200a804000c004),(1641,0xda0508278136092),(1642,0xed06e82f4158090),(1643,0x15407c82e40b8036),(1644,0x3a01a00c606202a0130090),(1645,0x1b80db05d828013a094),(1646,0xc205d82d8166036),(1648,0x16a03881b80d604a),(1649,0xfd07683ac17a090),(1650,0xf107703b01d00a9),(1652,0x1780bb05b02b81500a7),(1653,0xd0017806e019),(1655,0x3e01c00dc064019),(1656,0x6c01e00ec052019),(1657,0x6c01e00dc064029),(1658,0x17e0ab01fc0bc01f),(1659,0x6200de04e0138078020006),(1660,0x1d00b805802b0152088),(1661,0xfa06c03081780b8020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2195390,get4 s2195390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2195390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbfc197819b03cd 0x23bc20782e3150b 0x199c14d829d11be 0x19c433b817102e6) (w 0xb1417580fe881f 0x2bc05d86d5090e 0x11ac23484251172 0x1bd439e89b914e2)) (q (w 0x12cc529840f0cc2 0x5b4289817111fa 0x1874273867702e6 0x18f435886b30886) (w 0x242444f886f0cce 0x178207fc67110c2 0x13433386630456 0x178660f8ae8881f))) (q (q (w 0x129c0a2841509c9 0x118231eca5f095e 0x1392218c431080e 0x12bc25381450822) (w 0x89c19348618862 0xec41da841a94a7 0x130425d88f28763 0x13400589b2876b)) (q (w 0x2a5e05181289513 0x1392550c5c111d5 0x5140944aa780b2 0x2ae633284af094e) (w 0x222574c1af117d 0x239c44188d110a6 0x1a1a580c8eb117e 0x102c1f74a45948a)))) (q (q (q (w 0xf2c1c08982960f 0xc1c182804318ca 0x117c24088150a7a 0xb82584c04d0b0e) (w 0x32540dd4ba185f6 0x2bbc5364bd1832e 0x29f43fd86ac95df 0x2bba5f2c35517c3)) (q (w 0x78c2b94bfb8bd2 0x30d60eb8a56983f 0xbec628c6671989 0x199c33285a698c7) (w 0x31960b485428b4f 0x2c361aa82a31619 0x195c22385b31889 0x17343a54c458cba))) (q (q (w 0x2b741ca813d0742 0x11ac23a86870d16 0x28844e587a108d2 0x1ff43fd88010ef2) (w 0x1a723a5c4c109e2 0xa4c22e8b311376 0x323602686570caa 0xdca64ac29306ed)) (q (w 0x306a651c6b30a62 0x586249848f02c2 0x2112249c2951705 0x47c1964c1b8b16) (w 0x5bc54b4cc58cce 0x2cc08486ec952f 0x12a2059c9470d7e 0xf8c02f84d30236))))) (q (q (q (q (w 0xf9c1184109809a 0xe241f643e7802a 0xc1400c46ed8872 0xff412189468033) (w 0x4ec34586871266 0x2d9c01486090a42 0x1e7c2788aa50982 0x3c3cb43fd8ffa)) (q (w 0x337e026800d0016 0x8ba673c0e102e9 0x33b62d785a904ee 0x22e2f9808b13ed) (w 0x441cc805d0371 0x9e40f24cfd8026 0x4f4373875499ff 0xb242168163047a))) (q (q (w 0xb7413181f1058a 0x1cf42b1856505b2 0x1ebc4c3873f0da6 0x7140d7855b0f4a) (w 0x3c617423d85da 0x24f42d54263809a 0x121c021442d809a 0x1342c083c70786)) (q (w 0x30be2608a6c8eab 0x340646a81c51201 0x340e35886c105d1 0x13428885131525) (w 0x1340078c2c9527 0x3401d8576985b 0x134317800b001e 0x185c1d485769a0b)))) (q (q (q (w 0x47c02f4d078afa 0x199c1938329044a 0x121c00c4d09809a 0x19c449088b9119a) (w 0x252e026894a9a17 0x252249ec04d1279 0x13402f4949809a 0x10e026804280bf)) (q (w 0x25324c0c04d1301 0x134526494d809a 0x26ee02689ba949b 0x29524f5c04d13d5) (w 0x1345b84a55809a 0x2cc60268b3096e3 0x2a007c04d001d 0x134006400b809a))) (q (q (w 0x2e6e0268b9a801b 0x2dea5d4c04d1751 0x1345244b7b809a 0x222602688889493) (w 0x2fca59ac04d1669 0x1344d94bf3809a 0x1602680049367 0x33325c7c04d171d)) (q (w 0x1346674ccd809a 0x33660268cd8999f 0x5fa66ac04d19a9 0x134671417f809a) (w 0x338e1108326809b 0x18a435c843f0af1 0x16e44ba4d0d8cd2 0xf443744975952a)))))) (q (q (q (q (q (w 0xd241a3805e9a1f 0xd0c1a0805e9a23 0x8a6114800c9a27 0x2a7a68ac0430789) (w 0x1fe2366c5fd0d9a 0x27d24d7cb03135e 0x36c335892b1302 0x24ae0ed864b14ae)) (q (w 0x1f124c0c34716dd 0x17a4fac46308ca 0x12a4253811f07c6 0x345e0ed82e496df) (w 0x2ca4358861b1511 0x320e3028c829a33 0xdc4147814b00bd 0x8c268dc30506de))) (q (q (w 0x9bc15982970ba2 0x17c0a28cb90652 0x4aa68ec41904a2 0x2d240b482b509a2) (w 0x17c126832b064e 0xdcc1b7814b060e 0xa5a126c4191a3a 0x6c419f4d1d84e2)) (q (w 0x14bc26084c3097e 0x42219fcc7315b2 0x18ac54441098a16 0x78c44044bf8c52) (w 0x272c3ad4d1f8ae6 0x348e1f58cec9a43 0x3496005800f0fb9 0x345a693c9bb0d39)))) (q (q (q (w 0x1b042ba4d2985ee 0x34b606d82e69a57 0x2d824e0c5851381 0x297c1e34d2f866e) (w 0x2f360858bcc9a63 0x1a6034875d06c5 0x2a221b1c45f1481 0x6323aec6110c26)) (q (w 0x4941b7837305f2 0xd2c26b84d113be 0x15fc1074a41929a 0xa2c1ba4d33852a) (w 0x34960068d249a6b 0x18060e186010ac5 0xd3a57cc46315f1 0x2e6a1a7c05b00ba))) (q (q (w 0xb625cdc05f07c6 0x22443e24d37926e 0x1f165fc85f30bda 0x1e025fcc34900bd) (w 0x1e0448c4d398982 0x315c48d4d3b8982 0x19ba69ec9211252 0xd1434f4d3f8ce6)) (q (w 0x350e50385569a83 0x11126a2c4f1120d 0x241a6a3c89d09ba 0x242a6a4c9191a72) (w 0x352448f4d4b8382 0x316e62d8d4a9a93 0x155c6a6ca071551 0x246c4848d4f8b6a))))) (q (q (q (q (w 0x19ba6a8c9211252 0x13c44824d538a9a 0x2244704d559246 0x228c43988cf122a) (w 0x356627889009aaf 0x356e49484f11211 0x237c11ec29b0479 0x21bc44f8913119a)) (q (w 0x357e43689189abb 0x21b2612cc251231 0x244449289b1140e 0x6bc4634a079232) (w 0x12aa6b0c55b10da 0x34044614d638a22 0x40c0a380c09a03 0x254448d40c18202))) (q (q (w 0x51e14e8a148203 0x248250ac8690aad 0x285650a81018202 0x23aa6b2c0a711dd) (w 0x23c44738d6783da 0x35966b28d69814e 0x6ea503ca07124d 0x261c4a24d6b8b1a)) (q (w 0x23845c981c50f4a 0x24a448a891d1246 0x16d44904d6d919e 0x28526b7c8691236) (w 0x68a50ac7fd0f52 0x2e4c4944d71844e 0x35d60f6891e9ae7 0x1ca6bbc8690d11)))) (q (q (q (w 0x24926bcc46308ca 0xa8c64e4d499a92 0x24644a8891e9af7 0x1aa43fe87a912a3) (w 0x203c1cc4d7d924e 0x1d2407c00f0016 0x1a5a6bfc46308ca 0x201c3ee4d818cca)) (q (w 0x160c65548078fc6 0x360e05388ec9957 0x23aa6c2c0a301bd 0x353c4754d8786c2) (w 0x146a6a7c8e911ca 0xe0c03a4d8980f6 0x2eec4d84d8b94ea 0x23b448c8911053a))) (q (q (w 0x363656d88aa9777 0x363e48e85b71245 0x248a00dc01b1021 0x2332697c91d1a5e) (w 0x36464778929012e 0x23b449380971195 0x3656319887c9b27 0x34be4788d2f1251)) (q (w 0x239c45f8c9d11d5 0x2c5c31688e911a2 0x24546bd88e0993b 0x23c448e8923119e) (w 0x15a623285689af7 0x129a6cbc00b0876 0x33b26c5c42f1b16 0x12b41cc866900ba))))))) (q (q (q (q (q (q (w 0x366652f880f001e 0x249c4928d751221 0x366e0058c2c9aeb 0x36762c385810c69) (w 0x4026abcd571245 0x367e4f689cb0d0e 0x247a6d0c2a312c1 0x367a6d1c9251016)) (q (w 0x13c45784d9f9ade 0x3696505892295e3 0x1c1646e8705116d 0x249a6d3c0cf1155) (w 0x36a63f489ad0d4e 0x36a66d4868b1249 0x11a46d5c29d0ef9 0x1cc6cd4dad91da))) (q (q (w 0x36c6269805e9b5f 0x18d26d9c0a711e1 0x36d624c85a90886 0x16ac2d783e90c69) (w 0x36e615981b69b6f 0x25426ddc2250b5d 0x12c41c789518f8e 0x36fe28384449b7b)) (q (w 0x370648785fd122d 0x37042f985ed1219 0x370e00581289b83 0x18746e2c28d0cb5) (w 0x1acc5948a929b8f 0x23741aa8a069b93 0x2e9c2ab4a0791da 0xef41dd853c9b97)))) (q (q (q (w 0x35cc4978a6c9b9b 0x37326b9c91d1252 0x237a6e7c63d1306 0x23726e8c8ef06aa) (w 0x162c6c14dd386aa 0x26cc31782e89bab 0x350c43249b38016 0x246449288dd0b72)) (q (w 0x17f45094dd791da 0x2464492891110da 0x284e1c7892709ce 0x24a45c88da111c1) (w 0x15f45094dd991e2 0x129a509cdc91b9e 0x15ac1744dcf94be 0x14b4438456b8cde))) (q (q (w 0x1ec6474ddb895a 0x440b88a970a36 0xe6402d88710152 0x323e4c18a5f095a) (w 0x2c5c1768355106d 0x23b446588dd1222 0x249c41a886b1136 0x37242c584e7191e)) (q (w 0x323e4c18dcf0afa 0x23b446e83550e09 0x62c1b382e3124e 0x2a464785470d3a) (w 0x16c2568871152e 0xef41dd839914be 0x372450989831b9e 0x5a429f8d828153))))) (q (q (q (q (w 0x2a22382c4ab0252 0xb8c170803703ba 0x77406f82e89427 0x284c3ef8c2d05f2) (w 0x30b66c1850b0a0e 0x1c146168a071bb1 0x15f42c58a4d00b6 0xe641dd8a5f077a)) (q (w 0x199433684651306 0x2a61c78dc90152 0x48c02f8c0900e1 0x371411747058236) (w 0x1742d485ad0aa2 0x2a41dd839914be 0x18440068d98940f 0x281e0548a070c26))) (q (q (w 0x30e2604c1851561 0x281e4c18a0714be 0x8a46c1850b1b99 0x16bc676860f0c22) (w 0x297c02e858b0b52 0x281c33489830732 0x332c54940a98152 0x163c4c18a5f094e)) (q (w 0x29c6a7460f8152 0x15ac6eb8926940f 0x30e42738a97162a 0x297c02d84a7095a) (w 0x163c1c789830732 0x30b621e8a748ad7 0x15ae054860f0ad5 0x1a92307c4b11b45)))) (q (q (q (w 0x323e4938dc11a86 0x16c2c28ddb094d 0x236a6a1c39914be 0x183c6a14d8383da) (w 0x15ae054838f0ad6 0x297c25385091a91 0x30b4253460f871e 0x19cc2b54d438d72)) (q (w 0xba417e8d848ad7 0x32420ebc1d705c2 0x75c4d942fd925e 0x5a429f8d489367) (w 0x2e8a6c2c4ab0252 0x36546bc88a10376 0x3524284850b0a0e 0x19b4334858f1b0a))) (q (q (w 0x5a40944d8588ca 0x323a29fc4ab0a7e 0x352429f84e70a12 0x1741de8d850b0a) (w 0xeec52f83af00b6 0x15ac23289830732 0x15ae054838f1ade 0x16bc61c822919d9)) (q (w 0x260c1cc8a5f00ba 0x23aa647c54916fa 0x18d43824d8595fe 0x6cc0d1470580ee) (w 0x241c2608da29b33 0x2a1c45c4da3924a 0x2a41c78da29b8b 0x3402b8d249baf)))))) (q (q (q (q (q (w 0x15e0058677110a 0x3766473886511ad 0x17cc46d886511d5 0x14246e74dd99bb2) (w 0x323c2b54ddb9306 0x16a413b85ae991f 0x376c6478d749bbb 0x12aa647c0a91bae)) (q (w 0x8a609482290886 0x24026ebc5851b25 0x142c29f4ddb8982 0x16bc67682291b46) (w 0x16c02e83bd0b52 0x260c1cc83bb14be 0x15ac647866908ca 0x203a114c0a9071e))) (q (q (w 0x144453a84ad1996 0x249a29fc9831b9e 0x2a41c78585140e 0x315c46d453f8a7e) (w 0x14bc45b456b91b2 0x9e4103830310f2 0xa2c34e86b10662 0x14b44d98cfd0d0a)) (q (w 0x2c5427385111b86 0x1f4488480f8252 0x1ff41aa83850ad6 0x35f46e086a51a9e) (w 0x2c5454b880f124e 0xe6452f805b095a 0xe3c29f858f077e 0x260c6e784e70152)))) (q (q (q (w 0x315c475407d8452 0x35f42b5835511d2 0x163c58a89b3124e 0x12b41cc8dd700b6) (w 0x1f4284850714ea 0x2a41c78dcf09ce 0x1e3c676407d9306 0x17425681290022)) (q (w 0x260c1cc8a5f00b6 0x234203ec07d0452 0x2b6c45d40a99b1a 0xf8c1cc43bf91c2) (w 0x1f403c8c3914ea 0x2284404407d9306 0xa8c46e453f90fa 0x260c6c0807c8f1f))) (q (q (w 0xc0c5a4407d8452 0x36ba114c36f06e6 0x2ecc445480f8a22 0x19b45d18d789143) (w 0x281e1518a309367 0x22ba5bac14316e9 0x30b42554c8f950e 0x2b6c4584c2d8d72)) (q (w 0x12b42888a7499fb 0x141c2534a758952 0x1c142544d4f87d2 0x32fa382cd4f0a16) (w 0xe43254cbf87d2 0xa1c12c4d4f806e 0x33061f48cc09afb 0x8161b8820506e5))))) (q (q (q (q (w 0x1a926c0cad511d5 0x31942554d8d9bb2 0x5bc2554c658a16 0x36be6a289269b47) (w 0x23926d1c1731b45 0xda6ecc8ef0982 0x18b44744ddf8146 0x378e31688ea9bc3)) (q (w 0x296e52d8d8111d1 0xb9a6c0c5b70c85 0x240a6f2c62f1512 0x14f26f3c91b0382) (w 0x36c5444de98a0e 0xbe45d286b29bd7 0x12b461c8b149bdb 0x376c4894b158cda))) (q (q (w 0x248426089049bb7 0xdcc183818c9bdf 0xd3c2898c9b06de 0x161c2c686b30d62) (w 0x2dac1cc805b00ba 0x260c34b434f80fa 0xd3c03e8df18ce2 0x37746608af4869f)) (q (w 0x24ec1768a8095eb 0x237c6e881c50be6 0x23bc4898921119a 0x17046d04a81962e) (w 0x23c4494892311c2 0x141c2328a129b43 0x368c54b84ab095a 0x37ce17d8b1505c6)))) (q (q (q (w 0x2a06540862d1601 0xd3c1c78df31b42 0xe6402d8a5f1306 0x1f42c0858d0b0e) (w 0x161c2c685811aca 0xb821a7c34f00fa 0x1c402b4da183c6 0x14626f9c07300ea)) (q (w 0x368c06f4df580f6 0x1f46f8834e9b47 0x16a46ee863480fb 0x18d644e8075069f) (w 0x326f8c5090a79 0x26cc6ca4df78a26 0x35c40064df98a7e 0x30b46b18df69ae3))) (q (q (w 0x12aa6b1c323044e 0x241a6fbc1250a16 0x156c3e389250982 0x2e8c138865a9bf7) (w 0x21b26fec00d1ae2 0x66c2bc4aab9556 0x1dc0928633065e 0x1f826ffc54d00f2)) (q (w 0x210600b87e31082 0x30b609285131859 0x380600681d11ae1 0x338a701c22d065d) (w 0x19a47004e058682 0x12845464e018cda 0x19a46b1832f0346 0x34346b84a8d8cda)))))))) (q (q (q (q (q (q (q (w 0x19a46168a8d033a 0x34ec00b4a8d8cda 0x2dac54687e10fc6 0x119403e838f1576) (w 0x16140dd857d14be 0x3652546c39900ba 0x3436039807500e2 0x352269dc29b1769)) (q (w 0x34346ff8df91bd2 0x358e232866d0cd2 0x358c6fcc89d0fbd 0x119403e838f151a) (w 0xef41d78a5f0776 0x1742c281bb0afa 0x199403e8d410732 0x358e23287de951b))) (q (q (w 0x37c60d28df11bf5 0x37c470085110d65 0x37e41c78c2d1ac6 0x9ea616ca5f08ca) (w 0x380411381d10402 0x35246fb8dbf00ae 0x30b46f9863509ba 0x19a403e838f0b1e)) (q (w 0xebc52f83bb08ca 0x37f20e8ca8d077a 0x80633686691bd2 0x2aaa31ac1af1199) (w 0x264c4dc8de70576 0x18d46b087a50f5a 0x37dc1004a8d9bf6 0xeec1c78d63151a)))) (q (q (q (w 0x162c0dd83bd14be 0x1f40e8839900ba 0x297c232807d1bf2 0x7e60fc827a83a3) (w 0x199403e8d4103a1 0x14445d1863083a3 0x35c2100c6b30d62 0xca40ce84a11a8e)) (q (w 0x210213dc66d0cd2 0x119433686690402 0xe3c34b8b6b0376 0xe6402e85810cca) (w 0x30b60e8858d0b0e 0x89c19784a11b99 0x1f46fb8dbf00ae 0xebc52f83bb0cda))) (q (q (w 0x16042c38df309ba 0x1286616846503a2 0x1ea4379829b1b95 0xcc4344899f0fde) (w 0xca4092827a9a8f 0x37cc2508d511a8e 0x199403e838f1ade 0x297c1dd84650cda)) (q (w 0x6ec2c383bd075e 0x30b41cc805d0b1a 0x22f213dc1d10b02 0x128614d88db1606) (w 0x74403e8b7f04f5 0x3324044823c84f7 0x27d400b87a305d2 0xac3c6807500e2))))) (q (q (q (q (w 0x22746ee8039006e 0x297c2c3858d04f6 0x19b423281d10b02 0x1f4186838f0cd2) (w 0x19bc159880e8057 0x8f61598d0c83a3 0x14fa110c2210345 0x1f7c2a68d710ada)) (q (w 0x19ac33381d084f7 0x1f720e8c51104f6 0x9ee00b87db18ae 0x15346b881df0019) (w 0x15e41a2819c8f47 0x153428384431a92 0x1e8e15987a2901f 0x139c0e8827b101e))) (q (q (w 0x15a461c84a70376 0x297c1d7805d0b0a 0xac03e838f0732 0x2b542f689d683a3) (w 0x7462be81d084f7 0x203e3ef8a5f0ad1 0xac25384090731 0x27d6407807c93af)) (q (w 0x34616c125065d 0x244fa82b3045a 0x74603e81d116fa 0x12a4204811f00bd) (w 0xd1434e49f5894e 0x2fc42b487de98af 0x351e015807d1b16 0x341138ca50c1d)))) (q (q (q (w 0x351c1598d430a22 0x1f40158a75024a 0x350e0158d429ac7 0x35746e5caab1231) (w 0x1444594800c9b9b 0x29d40928d471a86 0x350e6b1807d0056 0xacc6b1ce0513e9)) (q (w 0x37a66e086a49bcf 0x1fa43d489ad1726 0x141c6a44df18fde 0xc9c113800d1a93) (w 0x34f46f88d770662 0xd1427382b3071e 0x350c6f38bf11872 0x1f401581d11a8e))) (q (q (w 0x246414d8bd69a7b 0x249c52b856b1222 0x379c2738d3d033a 0x351c159802b071e) (w 0x7442c78d4300fa 0xacc0158d628ad7 0x373269ec07d1a8e 0x141c41d83671426)) (q (w 0x372c31a483b8662 0xcc4008883b1bf6 0xc341c7834100be 0x12b408f8c390566) (w 0x141c546483b97e2 0x6740da81a11ae2 0xe3c1de883b064e 0x15ac0e88d470566)))))) (q (q (q (q (q (w 0xac69e8bf11872 0x2aac49441b580fa 0x162c0da41d1923a 0x315c03e41b58ad6) (w 0x20bc6cb41b5836a 0x15ae28982b5024e 0x16ba41dc2b31c05 0x1f7a191c4ad0646)) (q (w 0xacc5a54a13856a 0x2274251883a951b 0x6d44eb880f1557 0x203e2c381b580fa) (w 0xca42c082b51be5 0x15a44034b4b8946 0x2a340da8b4b100f 0x21025a5c80f00fa))) (q (q (w 0xe3c5a58b6b0ad6 0x2106407807d151a 0x36725a5c6710d3d 0x1d41128a0d0d66) (w 0x21042178b6f00e6 0xac03e8a8d1696 0x15246f94841836a 0xac52f85690646)) (q (w 0x155a69ec07d1556 0x5c3f185c11852 0xcc41c78d3d0ad6 0x1f4555880f1082) (w 0x15ae4eb81b516aa 0x316a403cbf1100d 0x1e943d689ad1372 0x37c43438def1ac2)))) (q (q (q (w 0x15e46b7858d1aa2 0x3421f84430a0e 0x67419382270342 0xe3c2c388070566) (w 0x6865f88c3909ce 0x1f842c38d39002d 0x32403c7db0fc6 0x144440382b314a6)) (q (w 0x15a461c81a116d6 0x338a0d0c38f17e2 0x6846c589f50566 0x6d4015807d1696) (w 0x16dc62741a18ad6 0x1f8c2c380171aee 0x2fc42b4838f0fb6 0x236429788b2900f))) (q (q (w 0x272c6bb81009083 0x1a943fe87fb0f52 0xe3c40781d11b82 0x15ac198858109ce) (w 0x35aa080c1b50342 0x7462c0820104a6 0x267c6ae8c4f1aed 0xc341c783bd0b1a)) (q (w 0x198c5948d6f0662 0x14440068b2903a2 0x6d440385810202 0x12b41908c390662) (w 0x684015856b17e2 0x6d403e8b7f00fa 0x22d2015c02b1b9e 0x1f66f788db18e6))))) (q (q (q (q (w 0x30e46608ddd001d 0x80c1b7410188c6 0x6d668982588343 0x9620e8c44317c5) (w 0x744007821d0512 0x17c6898015036e 0x47c1dd83970b16 0xe0c23184ad1872)) (q (w 0x7e412c41d18056 0x8746be41f9843a 0x802101c3410403 0x8a4283800f0342) (w 0x31542ab41a1851e 0xc9a2b5c919123e 0x874403c2011b72 0xe5c02f41a18342))) (q (q (w 0x47c6a4800f0342 0xc8469f41a1871e 0x7441c384630342 0x40423184ad1872) (w 0x6860158383070e 0x6860d083450d3a 0x246448f85b50ad5 0xdcc146800e83a3)) (q (w 0x30e46578dd50a0e 0x12b400988710282 0xac0d0838308c6 0x32bc1028d928ad7) (w 0x15ac00988710282 0x118c25681a11872 0x3a102c02b0706 0x118c1c18c391b8e)))) (q (q (q (w 0x81428883bb0056 0x203e56d88ae8ad7 0x8142b584630c1d 0xac1c383830202) (w 0x2eec0d588ca840b 0x32bc34e456b91da 0x68410284ad1872 0xac1c184630026)) (q (w 0xac1c18463094e 0x21c2102c5870343 0xa341b9460f96ea 0x344c100805e93af) (w 0xa641c789608403 0x27d61c38d6f0cde 0x294e193826f06dd 0x35dc48d8ad51241))) (q (q (w 0x1e944af89ad0fe2 0x19d452983310aae 0x139c1c789f50cce 0x2cb437749f59ade) (w 0x2cb64948b9312be 0x2cb4333867514a5 0x257c3f88d770662 0xe3c4fa89291726)) (q (w 0x6845b58205070e 0x141c00783870202 0xac23183831872 0x236c29788b493eb) (w 0xe3c50a8de8965b 0x541c78cab1ada 0x79a1c0c3870702 0xab417d82e10b02))))))) (q (q (q (q (q (q (w 0x110c2c680150702 0x240a1c0c4e7001e 0x130446a4a158982 0x6846c483809697) (w 0x30e410283870202 0x27d4015838308c6 0x6dc1cb82008703 0x3c2c689f5802a)) (q (w 0x30e40d083810a22 0xe0c23184ad023e 0x142c00743818056 0x110c3194b938a0e) (w 0x35442c08d689777 0x2e4c2c68bf1871e 0x50433c85469853 0xeec25688710c1e))) (q (q (w 0x146c1c184630026 0x684614807b00ee 0xac1c183870202 0x1ac2307c381040a) (w 0x19e62c683731936 0x21c465780590282 0xe043078a750a26 0x4040d084630026)) (q (w 0x8140158383070e 0x8161808da28283 0x6845aa8141094d 0xae01584630706) (w 0x3f435241419306 0x144c27384b1124e 0x32fc6ee85e9001e 0xac24c838f125a)))) (q (q (q (w 0xcaa07ec141070e 0x1f1c6af41419a26 0x686258838f124a 0x29321c0c02b01fa) (w 0xe3c6d68b590cce 0xe044a6849b0962 0xd1c4b643818056 0xe0407e8dbc8707)) (q (w 0x332c00740fd8056 0x3f21c0c5110a26 0x367c3fd460f8b0e 0x37742c08d731bd2) (w 0xe3c4c183871726 0xac24c84e70962 0x2fc21c3c60f01fa 0x1646da82311972))) (q (q (w 0x139400a858d0b02 0xe1c6fa83991436 0x183c07e802b082a 0x12663388a48870f) (w 0x19e21c3c0fd070e 0x139402c814b02a2 0x2dac307802b082a 0x3f424c838701fa)) (q (w 0x6dc14981b481fb 0x6d66898225151a 0x6820dbc53b06e5 0x18f4269805f1b76) (w 0x297c1cc846301fa 0x68601584151436 0x4a609481690a89 0x4c1de83bb0342))))) (q (q (q (q (w 0x18f42698a5f095e 0x10541cc846301fa 0x27d400743878056 0x17c6dd84dd088a) (w 0x18f425784d3024a 0x286c52f83af01fa 0x161c1cc84630776 0xac20a83870b1a)) (q (w 0x12bc2698128870f 0xeec52f80fd0c7a 0xe642318013077a 0x4a61c3802b082a) (w 0x3f40948b6b0c79 0xac20a839908c6 0xe1e36888ca8253 0x12c41c7858b0f8e))) (q (q (w 0xa140fc460f8056 0x163c26e8445001e 0xd1c6dd81250c1e 0x25341dd8a1b075e) (w 0x118c07e8129095e 0x297c01584150732 0x12c41c78dac83f3 0x3f4359802b03f2)) (q (w 0x2542094c1290932 0x15f46eb41f98afa 0x7e20d0c1290342 0xe3c52f8a1b1b76) (w 0x253409484150962 0x15f46c9802b0342 0x12ba015c1290b0a 0x686231800f024a)))) (q (q (q (w 0x160407e86b30055 0x2acc48c402b8252 0x17455340fd9222 0xa161f2800e83f3) (w 0xa0e373872d0505 0x15521ccc4cf1b61 0xab466e43af8c26 0xf96336832e8777)) (q (w 0x1116231846500e1 0x15562a183c10a81 0x1633380050651 0x8861a0819d0441) (w 0x12307c3990aa9 0x1392002c66716b2 0x12bc1cc81510816 0x49c2178b590652))) (q (q (w 0x1b4617582e08cf3 0x129c08f83df00bd 0xd3a396c4630952 0xfac1c685a90882) (w 0x2a423e3c463069f 0x14444b54871856a 0x19b42d2832c925b 0xca24a8cb6f0956)) (q (w 0x5024b5c4ad0cda 0x25ae689896b0b4a 0xc5a4b6cd1313e5 0x209a4fac337053a) (w 0x7746db4a1b8336 0x2aca0eec8271436 0x108c21587cd070a 0x286e0d78a628847)))))) (q (q (q (q (q (w 0x272c5318ad71529 0xa8441f4a4993da 0xd8e0c5836294bf 0x4fc2138bdb194d) (w 0x2a544bb84010482 0x1ea45778a6310da 0x1fec3de89cb0ffa 0x172c2ab413f8d4a)) (q (w 0x2b840944241872a 0xcf404f4129871e 0x10061f1841a813f 0x29d601980310ac9) (w 0x174c1f184cf0835 0x2a56112805e9523 0x2a9e02f81890c1d 0x117c55385d517c5))) (q (q (w 0x2b86304856295af 0xac54841c38386 0x47c54a4a918ba6 0x1aa254ac329064e) (w 0x2fe25edca0917a6 0x155a5f8ca951302 0x1db4227839507fe 0x149429081590dce)) (q (w 0x116c26a841a87ff 0x98a3b6c5d107c6 0x47c4b542638016 0x172c514824092d7) (w 0x30c42e68a2897f3 0x24cc22781789853 0x181c1d0856082f3 0x251c3b9817898ab)))) (q (q (q (w 0x12c46d441798096 0x61419b81ab0aaa 0x184c0da8d9b11da 0x2b5c55385e90c22) (w 0x2494465845f1522 0xad433c4c5b89ce 0x2a341f18d128cf3 0x316c6d74cab913a)) (q (w 0xa345c98a1298b7 0x196c56b8aab152a 0x2a4468986a50bd2 0x27c6384a1388be) (w 0x1bcc4e583870542 0x1ff43fd87a9127e 0x2a4644d886b106a 0x1aa450981ab11d9))) (q (q (w 0x30c41208a908357 0x232c0d587fd0f52 0x149a0d5cc5b124a 0x113e499844f02b2) (w 0x12c4a386090ee6 0x1ff42638a090d4a 0x2ea2263c79f0fde 0x28f23b9c5510566)) (q (w 0x109449f86a902c6 0x70c3a5813108ea 0x131c3bc8a21070a 0x241c2608bf91852) (w 0x20d431c8c5b0356 0x2444465889b10d6 0x132c0d341ab924a 0x21b41208a6d0726))))) (q (q (q (q (w 0x1ecc4f689cb1806 0x32120d3c5b917ba 0x3f430089b10856 0x226c43587b30ff6) (w 0xc3452489191222 0x24444658919034e 0x69e41a886b1136 0x69c47682fd15cd)) (q (w 0x249448c85b91196 0x1a941db80fc834f 0x17f444d8835027e 0x4fe0d389111232) (w 0x69e24589250356 0x134451781b511d9 0x1db44dd869d129a 0x36ba0d5c1a70056))) (q (q (w 0x69c1a2869d09a2 0x25341498a40836b 0x71446e83450d3a 0x69c46581b50d9a) (w 0x15ac48881ab1232 0x5244a841a78356 0x52608f83990c1e 0x251c1c281c31265)) (q (w 0x2a6c5fc8c290fde 0x52448384f509ee 0x226c435883509ce 0x25aa0a4c12f0b66) (w 0x282422741ab8732 0x26b43d0876f0386 0x1fa43f98947070a 0x13045fc8c290fde)))) (q (q (q (w 0x20d40d589071536 0x4bc2d9889b10d6 0x244446589250292 0x18e42ea8b710ba6) (w 0x2494245813f034e 0x6ae19b8cf08293 0x6245588483116e 0x29c47688cb0732)) (q (w 0x69c2d985d516e2 0x4fc0a488ed124a 0x12a209fc48b124a 0x15ac666811f0cca) (w 0x25344f585d109ce 0x52609f81a70bba 0x1a943fe87a915cd 0x174448c85fd0292))) (q (q (w 0x232c0d385b3027e 0x12746dd413f9222 0x47c25741498cd2 0x6d626087e0834f) (w 0x32da17ec3e31139 0x88c12c444f8606 0x2bfc47242238366 0x542a78d22893b)) (q (w 0x21c411187de898f 0x24bc17a44f5844a 0x162c09f44f789c2 0x15ae15f846c827f) (w 0x1aa300cd131529 0x20c295406b855e 0xa74472460f810e 0xf8c2e88d268edb))))))))) (q (q (q (q (q (q (q (q (w 0x21b668983728edf 0x1a72438c00f14dd 0x3452497c5dd0696 0x370a49fc5330316) (w 0x30e41918ddd069a 0x9c3b7869d095a 0x293433286630ba2 0x1dbe3a082d88647)) (q (w 0x12ae2538ad30955 0x249a4b5c2b30659 0x8a4194413f827e 0x116429e4229868a) (w 0x1f9c10349b1899e 0x12c3ca84cc9427 0x1e560f68904899b 0x1002520c13f1ae9))) (q (q (w 0x1f243204a4988b2 0x27b44c387cb0ac2 0x1f262f985590f4a 0x199408f8b771989) (w 0x142c69a8a8894db 0x120c51a85550a0e 0xc0c02084d10316 0x1a7c2008d08946b)) (q (w 0x29fc11288ec8803 0x2b7421b879d0b5a 0xf14223843108c2 0x13544a687b70736) (w 0x247c2f989070962 0x1f1c3ef44619a8a 0x35042b4889d0cc6 0x16b660088ec8ad3)))) (q (q (q (w 0xe6c1e284310ad2 0x247c2f984610f6e 0xd3a230cd451222 0xa3c0a484f50a9e) (w 0x10040a4c345129a 0xf0460088ed068a 0x17cc020802b08c2 0x28d46a28911123e)) (q (w 0x100609f858f1482 0x28840af87fd0d55 0x2743878131022a 0x6c436a86c701a6) (w 0xa6c60089ed0ab2 0x25a44fb409d872a 0x2743c187b308f2 0x25b405788dd136e))) (q (q (w 0xe84476811f19b6 0x61c3db8c01073e 0x175c49e812f09ae 0x122c6a284010b66) (w 0x163c5208a35120e 0x17cc44d886b106a 0x456488813f123e 0x100613a819b03d1)) (q (w 0x9f43d48b25040d 0x1b3413d87fd037a 0xdba230c5b51bd2 0x118227ac94d051e) (w 0x247c08a89191b5e 0x1041818a351222 0x456520813f0b1e 0x2292230c3e31a4d))))) (q (q (q (q (w 0x75c46e46ab8ece 0x1fec273893b0952 0x2fc44768a7f1802 0x1f1c66087051b36) (w 0x2e3c33186650cce 0x17cc2c7802b1492 0x1344488813f123e 0x139c2d641d79482)) (q (w 0x2e3c1a68aa714da 0x17642eb84d10be6 0x247c52081d7127a 0x30020ebc911027e) (w 0x5242d6c8ed1a8a 0x247c2f98a410b1e 0x75c0158911027e 0x118623085688293))) (q (q (w 0x15a62ac86d50aad 0x29040a484610b59 0x244409f891f0be6 0x1e0a0a4c02b03ae) (w 0x23744db8adb013a 0x47c4a889f309ce 0x226c43588350916 0x27605c812f0b66)) (q (w 0x1dd4320851f14e1 0x300453f89930f96 0x17cc04e88ed053a 0x176426b804d0b66) (w 0x75c4838149127a 0x247c08a88b71482 0x29c2026c911027e 0x3074397409d8ef2)))) (q (q (q (w 0x1ea43bc84e10502 0x2d3413d87fd04be 0x226c41a8daf0d9a 0x3ba0a4c9070b6a) (w 0x156407e82b908e6 0x1ea438183850de6 0x329c12e86aa81df 0x25f432186410d4e)) (q (w 0x1efc3e687fd19c2 0x5dc4db839501de 0x122c27384230aaa 0x16d448885f310d6) (w 0x4fc48f804d1232 0x45445b80b909a2 0x1dac39840ef9482 0x1904140841f194e))) (q (q (w 0x1ef43e784e119c2 0x1fec3ff825f0f52 0x2d3413d83950ffa 0x122c07781d10d9a) (w 0x24442f9858f03d6 0x247c02689190b6a 0x13448c8149027e 0x454488891f116e)) (q (w 0x13609f858f03d6 0x2d436a40ef924e 0x4561af847881fb 0x41209fc1c70ac5) (w 0x97c32141058782 0x25943e785f70ac6 0x71e28986b48293 0x4062a783eb0201)))))) (q (q (q (q (q (w 0x150a0e8c77300e5 0x285448d41d78312 0xab468c8d0284bb 0x9e5b8802684bf) (w 0xa06151833719e5 0x19e215cc40b095d 0xf06038835f88ca 0x108e02d84190955)) (q (w 0x118647787d511bd 0xdb2239caa10d0d 0x1acc077451f851e 0x15561f487ec81df) (w 0x4261cc8109094d 0x163e03c80770c61 0xfba2d6ca711151 0x13045224641887a))) (q (q (w 0x3f605d80fc8c87 0xb7233cc29d0bc1 0x71a16ec0cf05e2 0x161c07741c78b1e) (w 0x1aae6b388f08d4f 0xf8c26781090955 0x2472084c05b00ba 0x3592366cdc10bd6)) (q (w 0x3bc15b87038d4e 0x6141258376856f 0x367442880570b56 0x1c1414383748e0b) (w 0x24a431a87c88e0b 0x3bc17d82b68e5f 0x9601288ba856f 0x262a140c5c10501)))) (q (q (q (w 0x179a398c1af0172 0x29c445c476b8832 0x24842f989288f93 0x1f7e240899e8fab) (w 0x23823f6cc9d1af5 0x214654088cf0502 0x1f1c2a284530e09 0x1a3445a85b30316)) (q (w 0x1bcc39e87ef14ca 0x26c455388c90cc2 0x7dc46745458902 0x1c1614e81ed0b82) (w 0x1f1e4fd87e90d19 0x4a42a2489d9ade 0x1c14377889d12be 0x1c0c3558337053a))) (q (q (w 0xadc33186a705f6 0x140c373412981de 0x311c5e986dd0d5a 0x1e940e18c55066a) (w 0x264c3d987fb0e7a 0x1f5414e8a7f0cc2 0x248446689290c6a 0x23bc41c886f113e)) (q (w 0x12a454b82e28a8b 0x12044d88aa700b2 0x2276333866505f6 0x2a9c11a81290a89) (w 0x227425884811362 0x3bc3538703056e 0xade53f876e8253 0x236c17681c506aa))))) (q (q (q (q (w 0x1aac38289231192 0x26c455382350a8a 0x1c0c07786a70902 0x1aaa094c129162e) (w 0x1634094470390a2 0x2c82094c6b301de 0xbcc45447058de6 0x1634316476f85da)) (q (w 0x4a447386a701de 0x4a63598129122a 0x1e9457385b30931 0x23ac464829d1326) (w 0x1a9e09480ef0b0e 0x2394428cd4d1605 0x18e40538de1117e 0x229614e8bb4913b))) (q (q (w 0x227447888cf123a 0x2226338888892a3 0x29c473495192a2 0x3bc4a886a6942b) (w 0x1a9e077858d0252 0x25bc2098c650955 0x2b0c2688c0d1376 0x1a9c2688b5512a3)) (q (w 0x3be07781290ce2 0x632094c6711499 0x1acc07746a7890e 0x13444a8869681df) (w 0x356c176883692a3 0x21bc44f88df119a 0x24a46e88b171072 0x2ba453388aa946b)))) (q (q (q (w 0x197a520cb17014e 0x52c1bb4a498822 0x3bc33e415182a2 0x292620c8a4894db) (w 0x546524815109c9 0xc14272c3071481 0x3bc4d48a6d05d6 0x1e740bc4a6d8962)) (q (w 0x29c45cd8777025e 0x22ac47485e90c12 0x2fe45a68aa50052 0x13c4614874b090e) (w 0x23bc42988e5117e 0x29c40e888311e2 0x198c0fc84b10c72 0x1a0c0a88295142a))) (q (q (w 0xc1417d84e48053 0x12c4077802905d6 0x276c053402994da 0x2dd41498b9a82f3) (w 0x1a9447485e906ea 0x220c278874b169a 0x198c31c8179103a 0x139614e8c7e82f3)) (q (w 0x2d240bc88f11176 0x23bc6d587c882f3 0x19f4341848702f2 0xbcc14a88cc82f3) (w 0x32436a8ad914ba 0x1dd4399881b150e 0x2e453f89930f06 0x21bc44f88b90986))))))) (q (q (q (q (q (q (w 0xa742438b490982 0x199425481791bb2 0x3bc34180290cfa 0x5e617788368053) (w 0x29f462287fb1539 0x28546ac829d052a 0x239c48989151bb6 0x3b2014c0ef0052)) (q (w 0x32401e871302fa 0x1b5414a8211128e 0xb2c46181a50362 0x323c05c8b3d14ca) (w 0x132c2648487115e 0x1fbc3ba8733093a 0x1bcc4c987010f06 0x242c3b6833714fe))) (q (q (w 0x209442d888b11ca 0x3bc34180291212 0x28d42608a408053 0x1fe41aa87d082fb) (w 0x242c46188d51a02 0x28540be890911ca 0xbac18282fb060e 0x21841e640298052)) (q (w 0x1a040bec6650c7a 0x1fba24ec4870082 0x22d46c28c2b1646 0x130435581ed09e2) (w 0xa743214713893a 0x1c4c49185c10fa3 0xa46b280ef0d56 0x24a46ad8c008e27)))) (q (q (q (w 0x23bc50ac7d513b7 0x239a389c0290e26 0x244c48785c10fa2 0x3592389c7130052) (w 0x1e5448547d1860a 0x1c4c3cac9091202 0x1acc01487d10052 0xf0a389cb090053)) (q (w 0x23223e8c39b088e 0x1984381873d0ff2 0xbac1828b1716d6 0x1c4c07784810d06) (w 0xbec65a47038052 0xa40778703146b 0xbec1828a808e07 0x12045b58683122a))) (q (q (w 0xc1c3414a4181de 0x2902536c48514bb 0x1c0e01487130e06 0x1c0c4738b6b0d55) (w 0xcca381c0290e26 0x11842a288cd0e66 0x1a0c17582fb060a 0x2dac4778b090902)) (q (w 0x1c0c489802901de 0x377412485ae8053 0xcce2788bd68493 0x23a2230c93b11a9) (w 0xbbc4aa43338666 0x27f453847038172 0x22324aacaff0e27 0x3064163488d8736))))) (q (q (q (q (w 0x29be09480289483 0x13544dd830509e9 0x1acc53780290fda 0xc1c1828cd889eb) (w 0x104c2558079075a 0x2cdc2f1896f082e 0x1a6c12b846314de 0x3bc59a867d16aa)) (q (w 0x26a427a80290ce2 0xeb6014867101de 0xcce473833311c9 0x2aa2255ccfd11ad) (w 0x234447484f10bea 0x13d647288eb1156 0x17d645a8d5517a9 0xa601488890759))) (q (q (w 0x158a1d6c4f11699 0x16d42b441cb8396 0x1fb648f889b10d6 0x28fa09fc5f7027d) (w 0x33467b4a3f8606 0x22dc2b2856108f6 0xa5435d8a3f073e 0x6c446589470dba)) (q (w 0x20d40d281a9035e 0x3364cd889b10d6 0x13844a683231231 0x130c5e941a9846a) (w 0x27c4352860907fe 0x6a435989271b5e 0x266c4dc895f1782 0x1ecc3fd86f50dde)))) (q (q (q (w 0x247c53f87830f3a 0xa7444d886b106a 0x130e4838bb7124a 0x2d94537c6b3124d) (w 0x4fc35d4a818ff6 0x4fe4a386dd1266 0x334a548c25719a9 0x1ec1f3416982d2)) (q (w 0x26ce33489b287cf 0x2f8a54ac54d1591 0x157c3664a978bba 0x74631381d08d9b) (w 0x1eaa1b0c29d06c1 0x1a5412647ab8966 0x15e0078056849b 0x8f2110c2b30441))) (q (q (w 0x214141423d8cd6 0x1a5629a893e8507 0x2f421c8c3a10721 0xa2c114493f8fce) (w 0xff637883fc8453 0x20ca19fc2ef067d 0x7466848339392 0x27765d989dc953b)) (q (w 0xb6c06a80d31a6d 0x1b3631c86cc85b7 0x2dfa4f2c2a113c9 0xad411e424d849a) (w 0x1c0e14d8702847b 0x29ba49fc93f0371 0x17146334a6f9896 0x266c53789328b8b)))))) (q (q (q (q (q (w 0x226c3c187fb1502 0x2fac602499b90d6 0x29be5e085c5128e 0x36bc540c5f31801) (w 0x29bc4cd4aab924e 0x1dd42618a7f0f66 0x226c41a89fb0f4a 0x15a2261c9071222)) (q (w 0x18242e7893301a2 0x12c35687c30bfa 0x20d40d48bd3128e 0x1a1448f886b1136) (w 0x6a622d8a008097 0x130e01484c311d9 0x60e24181830a81 0x8440bb803d01d9))) (q (q (w 0x33414a85430192 0x12c426582eb034a 0xb1c16588cb072a 0x2e45328a8714e2) (w 0x1dd41b1845f116e 0x25944c986ff0e66 0xf653e87830dde 0xcdc01e86b31ae9)) (q (w 0xf614e8911124a 0x16cc34e83690cbd 0xf3c22f85990a86 0x246425387bf0bfa) (w 0xc8c33286f3124e 0x3362688a4d0d66 0x3384076c7c10ddd 0x244435989190d9a)))) (q (q (q (w 0xe5426645cf923e 0x24f45438a71025e 0x26ec649869d116e 0x129c1e785cf0212) (w 0x247c2e289510cca 0x27ec3d28775019a 0x122c01e868509a2 0x244444d883501de)) (q (w 0x147401488ed053a 0xdac32f40298986 0x3361cf8a30807b 0x31ca077c4870cf5) (w 0x2662084c52f13c6 0x10d428d817302da 0x4be24380410b1a 0x3792261c6710e19))) (q (q (w 0x1f642448cc905f6 0x139c28885131652 0x37440bc88de899b 0x227c43789291172) (w 0x5e614e8bb71072 0x242446a83370a5d 0x22ea0bcc179115e 0x124c46645cf94e2)) (q (w 0x2b6463182f30a36 0x161c06486d51352 0x1dd440d8dc5180e 0x19844c987830e7a) (w 0x227c43788b914fe 0x1b52249c29d176e 0x2a1c53880c90996 0x1cf43ba84790596))))) (q (q (q (q (w 0xcdc33089930f06 0x22bc48480b914fe 0x139c249885b1116 0x139c2668179053a) (w 0x121c40a41798252 0x5e60bc8493860e 0xbec23c8299179d 0x1dd44688a1d1326)) (q (w 0x22aa266ca7118e6 0x5e46ec84cd0926 0x230a0bcc12909ce 0x2b6c53288d51132) (w 0x3145db88af10e2 0x19843c1873d08f2 0x182614e833714fa 0x237c23c82fb167d))) (q (q (w 0x1b0453e84890f06 0xa7430488b90d62 0x12b42968cae8c13 0x2a440dd840d1366) (w 0xdcc18289bb0696 0x19c4358827306ea 0x1ac2296c4991112 0x30345d2852d0c62)) (q (w 0x139c30486711112 0x2f0a304c5130a22 0x1c361838bb701fe 0x1fa43138b611205) (w 0x21c419b89930d62 0xa7438689051212 0x1f0e4fd8ab68e1b 0x1c344a8c6711785)))) (q (q (q (w 0x14442898609060e 0x24c4538470d82f2 0x23bc6ec85b71263 0x30340c6499991d2) (w 0x22ac4cc86710a5a 0x33ea296c6b10c4e 0x23944778dd90b6e 0xdd40bb895111d2)) (q (w 0x9cc313852d060e 0x1c344758cdf0d62 0x144c288817909ce 0x2414540890a8a5b) (w 0x210a386ca15176e 0xefa4a8c2fb1476 0x25442fa86cd1802 0x19c44448a7d0f06))) (q (q (w 0x29a386c29d0e1a 0x3143864951825e 0xa7453e878308f2 0x37d40bc84e712a2) (w 0x3764266470d8a5a 0x13d451d889c899b 0x22ac26686711112 0x23ba266c8eb11e2)) (q (w 0x2c5c19944f58d56 0x133427a88890986 0x5e4273870d11e2 0x23120bcc0290a5a) (w 0x182414e8bb516a2 0x2434594890f11ce 0x144c44286b10c4e 0x2aa448743338a22)))))))) (q (q (q (q (q (q (q (w 0x130e4448129121a 0x130c6ed89dd1225 0x1fec3f789b9180e 0x29fc37986f50f3a) (w 0x239c14e8333122a 0x5e442f89011052 0x337a0bcc02909ce 0x146a199c8e9144e)) (q (w 0xc1414a8b8316ba 0x161c22f8a368987 0x2ac401e8814899b 0x12c42d9848108be) (w 0x264c3f48aff1922 0x316201ec587053a 0x117c00c852d8086 0x2f6c49146098902))) (q (q (w 0x17044338831112e 0x27c64882f50992 0x29f43f487fb15fe 0x139c01e829d1326) (w 0x161c304403d8a12 0x17142a2470d8926 0x374417d86830b1a 0x1c3449087d50d5a)) (q (w 0x29f43d287fb0902 0x139c01e89291326 0xa40bc85090a0e 0x1204558403d853a) (w 0x151c1b3867e8a8b 0x1a6c4dd84130902 0x227633884d116aa 0x359a01ec179007a)))) (q (q (q (w 0x23c444e88ef0e1a 0x5e42848507007a 0x17e45e9403d8052 0x27c2e486a9080a) (w 0x243c6488c010d16 0x1fec447882910be 0xa744c987e914fe 0x1c344738337122a)) (q (w 0x101444e8912880b 0x142428384e7007a 0x2d1201ec02902f2 0x2edc4924179860a) (w 0x1fb45138918880b 0x11e4537893301a2 0x1bdc3d283a1180e 0x1bd44c98a311372))) (q (q (w 0x2444435889b106a 0x2a4c594891f04b6 0x241a2e4c29d09ce 0x2f040254405880a) (w 0x12e60383a10c72 0x10140258aab123d 0x1fec4dc87a50262 0x1bd44c98a310f06)) (q (w 0x139c2e4892714fe 0x23b414e89110052 0x2f4a025c03d120e 0x1324265821518aa) (w 0x1ab448c868d0b36 0x197c2f486130b66 0x20d4146845f1686 0x1fec3d9886b1136))))) (q (q (q (q (w 0x247a202c33714fe 0x139c49284051502 0x249c28585071b36 0x1a4c5ad44058a12) (w 0xa3422f865f13d6 0x142c2838d9b149a 0x338454c83d68b93 0xe540df80b28d27)) (q (w 0xba41c388cb018a 0x24645c7866714ae 0xd543b388dd0d26 0x1ab40de839f1866) (w 0x27dc4fc85c518aa 0x10142e4891f0be6 0x1fec3df87ef0f4a 0x1bcc4c986610f66))) (q (q (w 0x20d4273848b14fe 0xa74488886b1136 0x12c2848927009a 0xa6014803d11da) (w 0x27da025c2b101bd 0x2c5a026c78712ca 0x2342059c2991742 0x33c42e43879352)) (q (w 0x22ec1df81c505e2 0x148a1dfc8e1119e 0x10161e38177088e 0x392284c2a30df1) (w 0x360c46f4485890a 0x172614d8a448a47 0x69c01346938982 0xafc2ac41a787d2)))) (q (q (q (w 0x1e1e2a787988df3 0xd6c3cf87a507fd 0xe4414d86f31326 0x1dca1ffc9f109e2) (w 0xba23f6c6a50bd2 0x20a615682e3150a 0x135c68889eb0d31 0x1daa42ecccd09aa)) (q (w 0xfac2d8489d83f2 0x189c11581d10a9e 0x25461f581a083a3 0x20ec03b85130782) (w 0x49c41743c1824a 0x19da0e8c1d1056a 0x266665e81d10782 0x266e4f6877714dd))) (q (q (w 0x1b8449980d10d85 0x301c09881c3037e 0xe142e28c4714de 0xe843d487791442) (w 0x2b8c27887b7073e 0x277628986b281a3 0x22d4594892d0fb2 0x280614d88e093c7)) (q (w 0x8c250ac39f0ac1 0xeec1744a3796b2 0x3c5448cc90777 0x127c1954a4d8c5e) (w 0x37746da863c94df 0x118c1f58af5069e 0x30e45cb851a869f 0x179c3b5841715f2)))))) (q (q (q (q (q (w 0xd3e1f58463069e 0xf060e883c10019 0x11a415382a50f25 0x2d323c9c7790de6) (w 0x31cc46c47858f0a 0xbec2cf4a819166 0x2aae2db8692950b 0x37a24a7c94f08d5)) (q (w 0x1fbc3438d8f09e2 0x11ac3ba8779135a 0x13440d4ab78982 0x27642cf80c5037a) (w 0xcfa026c92905f6 0xa6c56d87830e6a 0x1634097849c867f 0xc1c06888cd1587))) (q (q (w 0x134291833f1172 0x227c43789210faa 0x244c41c89291ab6 0x1363ca8029061a) (w 0x27c40ac826d04cd 0x1a2c4508525154a 0x272c3cf87fd1392 0x4c43c18a210eee)) (q (w 0x29c2068c4c109e2 0x2b9445d8331155a 0x27640358d4f01b2 0x13cc19d813e81b3) (w 0x11e460384250d1e 0x261c50e89b90fe2 0x2b9c3d287ad12be 0xe7c1d080d9119e)))) (q (q (q (w 0x228c49185c1159e 0x34448a883d10e6 0x180406281bd07e2 0xbec4ec859f0f0e) (w 0x1e5426082cf055a 0x1d2c1ff42679112 0x7b444b88671062 0x190a1ffc4c11b06)) (q (w 0x243c46b829b0b82 0x52437443ff87fe 0x1dec1ca833d0676 0x26dc5fa84ef09e6) (w 0x2e41778c7314e2 0xc1463b81499176 0x248c470829b0b82 0x355c41e88731146))) (q (q (w 0xc3413383ff122a 0x1e5402684c10052 0xfc406842679112 0xbec4ec8601018a) (w 0x22243ca83ff059e 0x1e9464484a687ff 0x233c0ee8ae70ed6 0x1741f1834f01b2)) (q (w 0x27642cf8601018a 0x1e54260802905f6 0x36649185c11112 0xc1414d8ac30291) (w 0x170406c8d5711c2 0x20f443988a31246 0x199433383ff122a 0x13426082670cc6))))) (q (q (q (q (w 0x2224014830d0f2a 0xc1c24380c081b3 0x2c63980350fb2 0x21c45448a4d0982) (w 0x277427383c1001e 0x1acc65e81d11332 0x306014888901b2 0x93206cc34506dd)) (q (w 0x19c458580d9060a 0x233c52788ba81b3 0x253412880d88293 0xa406ccb0b0932) (w 0x1ea437c41d18ce2 0x2adc26086870fde 0x35bc3ca804d0c86 0x932026c0c103a2))) (q (q (w 0x19c406c41d19a36 0xdd41a186a681b3 0x22e20eec67f06de 0x99e44f88df067e) (w 0x236466b89fd185d 0x31cc459434f8982 0x99c260834f1556 0xc1c03e8307141e)) (q (w 0x235a0eec30d03ba 0x268a1a7c9130d26 0x11d429281570742 0x301c538899708f2) (w 0x1fcc3bc8a210f42 0xcc4260868f0fde 0x77433380ff064e 0x35bc35984e7069e)))) (q (q (q (w 0x2d443c1880e83bb 0x22414d88c314fa 0x222c482890911aa 0x3640ee890110b6) (w 0x2a1412d827304ee 0x139c28886c10c62 0x13435981c70d62 0x136014830d0182)) (q (w 0x170423589fd1535 0x1e5448789131bb6 0x71e2c389a88183 0x1d742c484c30b4d) (w 0x71c3318b9b104e 0x16c02e85d305fa 0xbec2cf82e30c02 0x99a0eec029055a))) (q (q (w 0x99e41c8d5b0926 0x1de4379829b0b59 0xefa17ecaa50ffa 0xe7c52f434f9402) (w 0x1e7409d8bf90e22 0x261c4c9895f0e42 0x1ddc3bc89f1143e 0x1d2c05c87750ef6)) (q (w 0x20646078cd7117a 0xe44260887f109e 0x1fa41fe43bf85d6 0x1bcc43b88470eea) (w 0xefc14d8c731326 0x124c2c3834f0cfa 0xd3e26089d30c72 0xa6c53384931175))))))) (q (q (w 0x233c47081af05da 0x274c1a784f1077f 0xa418682670982 0xd3e02681dd0252) (w 0xb6462a835d0505 0xb660e18c3103e2 0x230c68081af05da 0x1d043d987a513a6)) (w 0xa6c53e89930e3a 0x216c485890911aa 0x7740948639069e 0x34f809a)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,0xcc04b0238088024004),(2,0xf506f036c17609a),(3,10403119255),(4,0xec075839c1760af),(5,0x6702b813c093),(6,0x6702b814609e),(7,0x67030c15c09e),(11,0xf00610288124070),(12,0x7c83c41b00a9),(13,0x8c0260070005),(15,0x26010805202500e0048020006),(17,0x7c83c41c20b8),(18,0x3f813007e02e00f0070032),(19,0x1e20eb071036c19e09c),(20,15436832954),(21,0x7603a41b60c5),(26,0x610288124089),(27,0x61028812e092),(28,0x61029c144092),(29,0x638308144092),(30,0x7c83981b60ba),(31,17716936713),(33,11275534473),(37,0xb70598278130097),(38,0xf907803981c00db),(39,0x7c83d0152099),(40,10940022933),(41,17114734827),(42,0x6c01e00ec070029),(43,0x3f81f80f0073033815c09e),(47,13691617436),(52,0x3f013807e0360170078020006),(53,0x5c02dc1520a3),(54,16712106153),(55,0x1f20d80680310152088),(56,0x61028813e092),(57,0x6102bc144092),(58,0x678308144092),(62,0x3f01e00e005b02600e005e),(63,0x1dc0ec07583881760a3),(68,0x3e81c40ce03a01b80a4020006),(69,0xfe071033817807c026),(70,0xab025c0c205b),(71,0x2ce03801b80c804c016),(72,0xbe01f40d805b),(75,0x7801fc076029),(78,28253585433),(79,25502392349),(80,0xee07603ac1ce0ca),(83,0x7f038015003b),(84,0x2ac0ba05b02600bc03a),(89,0x7c82e814c033),(91,0x26807d01c00c803a019),(95,10201768082),(96,0x3f81f80f007303800cc014),(97,10470228117),(101,0x156030816c06e019),(102,56631157612594),(104,0x3800fe07d030813006c016),(107,0x12801c00a4048011),(108,0x7e83e41b60bb),(111,86871620378770),(112,0x5b026012e092),(113,0x5b0278130097),(114,0x3601700b60500278132088),(116,0x17d03081780b8019),(118,2973746),(119,0x7c83d01d0099),(122,0xab01840b6046),(123,0x16701c00dc04c016),(124,0x6c82e4138095),(125,0x1f20a004c8258128088),(126,0x450128054020006),(127,0xff07c83d41cc07c),(128,0xec07583701b60c3),(130,0x3a41a20b80500264128088),(132,0xfd07a017806e019),(137,0x9b00f806e019),(138,0x2c015603881840bc05c0160070030004),(148,0x7e83e41e20db),(151,0x1fc0f9070037c152099),(152,0xab01fc0c2016),(155,0xb201f40e2029),(157,0x1a403e81840bc01d),(159,0x166038819c09c04c02100b003c01c009004000c004),(160,0x6602ec15409a),(163,0x13a03e80f807601a),(164,0x3f815009803f0170070032),(168,0x3f01e20e807003741700b0),(172,0xbf01fc04201f),(173,0x2ac11801c007c032014),(176,0xad04680b805b02500e8038015),(178,0x5f826c07f01c00dc06401f),(180,0x6d0284136092),(188,16711876777),(189,0x1200108078038018),(190,0xfc07a83c01d00e006f036c1b0088),(191,0xf106602f017009f),(193,0xe106f037013e099),(198,0xe00508278138098),(206,0x5e02ec14e0a3),(207,0x5e82cc15c0ab),(208,0x3781b60ce065030c1760ae),(211,0x7883ac1c40de06d834819e0bb),(212,0xfd07883a019a0b0),(213,0x7d03600ec052019),(214,22951878678),(218,0x1c00c205102480fa05d),(219,0xe106e83441780b0),(220,11544076450),(221,11544101029),(223,0x166037019c052023),(224,0xaa01f40c2044),(225,0x16603f819c05e029),(227,0x7c83d01e20b7),(228,0x166037019c06e023),(229,0x166037019c06e02f),(230,0x24c03601700a004e022),(231,0x31a06601700a004e022),(232,0x1fa0f906e83301780bb),(235,0xe106f03701a009d),(238,0x7f03e41e20eb07303801b60b7),(242,0xb605702a014e0a2),(243,0xe605702a014e0a2),(244,0xe605b02b814e0a2),(246,69827377897575),(251,7248166953),(252,0x7e03801ba0ad),(255,0x13401e00dc064019),(256,0x1d80cc05d82bc14809c),(257,0xec05d82bc15a0a4),(258,0x7c83701b60ca05c82dc12e092),(272,0xe205d82b41480a3),(273,0x3b01d60bc05802b41520a3),(276,0x1fa0e005d82c815e0a9),(283,0x12a01d00c4056022),(286,0x3f81e00ea07383081760b3),(288,23891779661),(290,0x6700d803c01800b4054024),(292,0x1d80eb07103281740a5),(294,0xfd07c83741760a8),(302,0xfc07503800d405d),(303,0x1fe0f106702ec16e09e),(304,3416099),(305,0xce05702a013c028),(307,0xfe07e03e41e20e005b01f00c203a),(308,0x17e0b301fc0ce02f),(317,0xfe07103601ac0bc030),(320,0x7d03880ec06e029),(321,0x1c009c03101700b003c006),(322,0xdb065830c15c09e),(331,0xf005882b81580a8),(347,0x7c03b01c00dc064026),(348,0x1bc0dd06d834819a09a),(363,0x7f02e016c06e019),(364,0x5982c813609401fc0fa07003380e006e0320148098048006),(365,0x26c067027010807c03801b80c8020004),(366,0x26c03701900a404c019),(378,25502392365),(382,0x16c09803f81b80c205c),(392,3137595),(399,0x5d02b01560a7),(401,0xfd07883ac1b80db),(402,0x3b01d60de06d830c1760b3),(409,0x1fe0ce05d02780d403a),(410,0x9a00ec04801d),(412,0x11801c006402c008),(415,0x1840bc03a01b8064020004),(423,0x7f03e41e80eb07303801b6067),(431,0xfc06f036c176093),(432,0x7d03600ec070014),(433,0x7883841bc099),(445,0xab017808a043),(448,0xff073837c1b60c3),(449,0xfd05d82bc15a09a),(450,3449191),(451,0x1f20f407402e8074036),(453,0x73038c19c0c7),(456,8523669583),(460,0x7083741b60ac),(465,0x6740dc06c03581780b805b01d804000c004),(470,0x17e03f81ac0ce061),(471,0x1e20ec07583881760af),(472,0x1d80dc066832818e089),(474,0x7003680fa05d),(475,3137895),(477,0x1840bb05b829812c036),(479,0x3f81f20f105b02a00fc05c),(484,0xe806c0318184088),(498,0x6982ec15409a),(499,0xcf065830c1580ab),(505,0x1e00ea07001fc0de060),(512,0x7302d81560a7),(514,0x16007403181880a104401840bc05c),(519,0xf507703ac1760af),(528,0xda06702b813c05a),(529,0x3b41bc0db066832817409e),(530,22817767443),(534,0x1fa0ee075838815409c),(535,0xde06e036c176093),(536,0x7803801a20cb),(538,0xe806f836019e088),(546,0x6d834c14409f),(549,0x7e03801ba0da),(550,0xf107583a01ce0c6),(551,0xe105e02c0152099),(560,0x5f81c00b603f81b80c003b),(568,0x154036817004a014),(569,0x2f80f005d01f40b803a),(574,0xfe06102300dc04c019),(578,0x7c83841700b60500278132088),(580,51681006379033),(585,16712081561),(587,6174572580),(588,0x7e83e41d80db),(590,0x1f80f907803a01c00de06d82e0152099),(592,0x2c80f005b02a00d6033),(597,0x2ac0e605b02600cc05e),(603,0x2b406102f016c07601d),(607,0xff077839c13c097),(609,0x3f81f20f107403801be0a9),(610,0x2fc16003f81f40c204c01700b003c01c00c004000c004),(611,0x1d80eb06d830c1740ac),(614,0xf907883b01c20af),(622,0xfe07803bc1d40e6),(624,23891632173),(626,6174498841),(634,0x1fc0fc07802e80ce03a),(635,8389484589),(636,0xab019c0b604f),(640,0x7c83d01ce0e1),(642,0x7e030017c0b404e0170078020006),(644,69825297080375),(650,0x7f03801be0da),(652,0xfe070037c19c0af),(655,0xbc05c02b41520a0),(657,0x1f80f005b01fc0ce036),(662,0x3a01cc0d80680338150098),(663,51681073487897),(671,0x77039c1c40ce063030813c092),(674,0xf907883841b80a0),(681,3383351),(682,0x1dc0eb071036c19e0ad),(692,0x2c806c00e0048020006),(693,0xaa0110066025),(711,0xf007783a81cc09f),(719,0x5d82e016e0a6),(726,0x15405b02600b8036),(738,23891681325),(740,68726725247031),(743,0x15407f02600fc05c),(751,0x7e03c01da0ea),(752,0x71035819c08c032),(762,0x5581fc0f007002d8130070),(768,0xeb06d83301760b2),(772,0x3e41e20e8073038419c098),(773,0x7003781a80cc04e0170078020006),(775,0xb001840b8011),(790,0x7802a00fe03b),(791,0x6702b814e09e),(794,0x7e02a00f8025),(798,0x1f80e006f036c1a40c5),(799,27717001295),(800,0xef07503301960c2),(801,68726725287986),(805,0x5b82a414c096),(816,3538994),(827,0xfc06702b813c07c),(828,0x71035819c08c03b),(841,68726725287991),(842,0x1c20df06303101500a1),(853,0x1fc0f005d01f40ce03a),(855,0x7f83ac1bc0cf),(859,0x7f83c41bc0af),(861,0x30a042011004800c004),(862,0x2c007f03e81840b6050),(863,0x312042011004800c004),(864,0x77833814e09e),(865,0x31a042011004800c004),(866,0x322042011004800c004),(867,0x32204c0160070020004),(868,0x17e03f81c406e02f),(869,0x7f03e81b00c2046),(870,0xfe07501c40de067),(871,0x26c07f01d80e006e026),(872,0x5b82c814c039),(873,3547433),(874,0x8a02500e0048020006),(877,3252489),(878,0x30804c0160070020004),(879,0xd281f40e2029),(880,0x31804c0160070020004),(881,0x32204e0170078020006),(882,0x35a03200d0058028013),(883,0x30a04e0170078020006),(884,0x4e02600b805801e00e004000c004),(885,0x31804e0170078020006),(886,0x6d03301960c7),(887,3473458),(888,0xaa01f40c2005),(889,3448882),(890,3506226),(891,3514711),(893,6308642838),(894,0x4e01b00b803c01800b8048020006),(897,34088887443481),(898,0x7d0360170076032),(899,3547417),(900,3186971),(901,3219739),(902,0xf907883981c20ce),(904,0x160030817007e01f),(905,25569230873),(908,3252519),(911,3449129),(912,3481897),(913,0xdb05d82c8154093),(914,3186987),(915,3219755),(917,3514715),(918,0x1bc0dc06d830c1760ac),(919,0x1fc0fc06c031015008803e01c40d8067),(920,0x6702300dc052019),(922,3416373),(923,3449141),(924,0xfc06d01fc0f805f),(926,3547445),(927,3383607),(929,0x17d02f01700b604a),(930,0x2ce03e01c00dc064026),(931,0xe106f03601a0099),(932,3547447),(933,0xbf81fc0fa0700338184020004),(934,3383611),(935,0x13401e00e0032013),(937,3547451),(938,0x1f20e706803181880a8),(939,0xad02f01760b203f81840b805b),(940,0x1dc0e8073838815e0a9),(941,0x17c03e81b00c205b),(943,0x610288124005),(944,3383643),(945,0x7c83c41c20b7),(946,3187019),(947,3219787),(949,0xfc07803b41ba0ac),(950,0x7002e80c0033),(951,0x5b0260072029),(953,0x7703ac1760a3),(955,3416405),(956,3449173),(958,2793522),(960,0x7d03881ac0b8044),(962,0x7f035819c0bc016),(963,0xf4075836c1860b2),(964,3416411),(966,0x610288124011),(967,0x7c02d8076033),(969,0x34a18d02e00dc00c004),(970,0x1fc0fc07803981c0060),(971,0xc205d028812403a),(972,0xf4071036c1860b2),(976,3514721),(977,0x1ce0ce05d829014609e),(979,0xab018409e046),(980,3449189),(981,0xb001840b6050),(984,0x5f026011c07e02e0160070020004),(986,0x17e03f81c40ce05e),(987,60480052510790),(988,2793753),(989,3383659),(990,3416427),(992,3481963),(993,7248240676),(994,0x1840a204901fc0e206f),(995,0x7d036017007803b),(996,0x15407e02600f805c),(999,3481969),(1000,0xe806c03100a2047),(1002,0x1fc0fc07801f00de067),(1003,0x6e03380dc064029),(1004,0xce0570278130018),(1005,0xea061028812406a),(1006,0xfe061028812407e),(1007,0x7c83d01c20b7),(1008,0xe00610288124060),(1009,0xfc061028812407c),(1010,0xc205b0288124036),(1011,1400997),(1013,0xea05702b01560a7),(1014,0x2fc0eb05d828c0fe05e),(1018,0xab01840b6016),(1019,3137905),(1020,0x13403e80ec070029),(1026,0x3f01e00ee07583881980ca),(1027,0x3b01780bb05782b41540a8),(1028,0x1dc0e70710308144092),(1029,68727060791364),(1030,0x9a00e0046014),(1033,0x1f20e70680318188088),(1034,0x7c83c41b00b8),(1035,0xab01fc0b6016),(1037,0x2ac0fe07e01f00c2016),(1039,17114194091),(1041,0xd201fc0da06b01f00f0076032),(1044,0x3e41cc0bb05b82b8134096),(1045,0x7382ec16e0a9),(1047,0xeb05d82c815e09a),(1049,0x1640aa04d00980380148050020006),(1051,0x6702f00f8070037019004000c004),(1053,0x7582ec14609a),(1055,0x5982c8128033813809804201c00a403c01c009004000c004),(1056,0x1d40b604c01a80bc03c),(1057,0x1cc0b805b82b8150096),(1058,0x1d00b805802a414c099),(1060,0x7d03880ec070029),(1062,0x1dc0ec07583881620ad),(1064,0x7f03881ac0c2029),(1066,0xee074039c18c0c3),(1068,0x7c83d01e20b8),(1070,0xfd07a03c41b60bb),(1072,0x3f01e00e006f036c1a40d1),(1074,0x17e03f8178076037),(1076,0x7803a80fa06d),(1078,0x6602ec1600a0),(1080,0xe006702b813c060),(1082,0x2d407103601ac0ce04a),(1084,0x7a82d80f8036),(1086,0x1dc0e7071033815c09e),(1088,0x1dc0e8073838815c09e),(1090,0xe606702b813c066),(1092,0x7e83e41d60db),(1094,0xe806c034008e045),(1096,0x73838c12406a),(1098,0x5e02ec16e0aa),(1100,0x5b82bc152096),(1102,0xfc07803b41c00dd),(1106,62129588101161),(1173,0x1fe0e807382dc152099),(1174,0x7f83c41b60cf),(1175,0x7e83c41b80ad),(1176,68726725247001),(1177,0x31004e0170078020006),(1178,0x4e02100b804401e009004000c004),(1179,0x67027010806e02700f0048020004),(1180,0x3881b60d206783181880c3),(1181,0x17e03f81b8076037),(1182,0x7e83b41d609c),(1183,0x7702bc1580a5),(1184,0x4c02100b004401c009004000c004),(1185,0xec075836c1860aa),(1186,0x16603881ac0ce026),(1187,0x31204c0160070020004),(1188,0x1dc0eb07102f415409c),(1189,0xfd07683ac17a0bb),(1190,0x7e83741b60ac),(1191,25703448596),(1192,0x3ac1bc0db067030c1760ae),(1193,0xf4075839c1a40b2),(1194,68725651234841),(1195,0x3f41de0eb05e02ec15609a),(1196,51683221094468),(1197,0x7c839c1b00b8),(1198,0x26c03e01c00dc064019),(1199,3481957),(1200,7248314418),(1201,0x7382dc1640a9),(1202,3481959),(1203,0x7002600c0015),(1204,0x338138084037013805c020004),(1205,0xbc05d82a814609a),(1206,0x6602ec16e09a),(1207,0x7e83d019a0cb),(1208,0xfd06e02f01760aa),(1209,2810167),(1210,0x7d03701ac07802a),(1211,0x16a03e81b80d604a),(1212,0xf1075839c1940aa),(1213,0xf907383181520a3),(1214,0x16a03881b80d602a),(1215,0xee07583281760a3),(1216,0xfd07582ec1640ad),(1217,14832672962),(1218,0x7c83d01c2099),(1219,3383655),(1220,0x73019809c04c01700b003c01c),(1221,0xce04601b80a4048014),(1222,0x13403e80ec070024),(1223,0xf907a03c41ce0d8),(1224,0x7182dc152096),(1225,3383346),(1226,2810137),(1227,2801671),(1229,0x3421890388184020004),(1230,0x7c82dc14c096),(1231,0x7c83d01b00b7),(1232,0x7c839c170099),(1233,0x13805c02100f0070030006),(1234,0x5d82dc14c096),(1235,68726724984868),(1236,0x7c83d01d00b7),(1237,0x7e83e41d00b7),(1238,3383679),(1239,0xfa07103580ec070029),(1240,0xe106f036c1b00cd),(1241,0xef06d834c15e0a4),(1242,22885007428),(1244,3514709),(1245,16980213949),(1246,0x1f20f107402a414c088),(1247,0x67027010805202700f0048020004),(1248,0xe706182dc1660a9),(1249,0x1d60de06d834818609a),(1250,60480052191273),(1251,0x165037019c06e029),(1252,2785285),(1253,3416445),(1254,17114734823),(1255,0xfc06e82f41740ac),(1256,0xbf01fc0a204f),(1257,0x7c83d01e20a9),(1258,0x7c83d01ce0a9),(1259,0x7882f015e0a0),(1260,0x5d82e016e096),(1261,0x1fc0fc07001f00dc03b),(1262,17114554527),(1263,0x7e82ec16e09a),(1264,0xb201f40e2024),(1265,0xff06d82600e0018),(1266,0xd8806802c013),(1267,0x7c83d01e20d8),(1268,0x1fc0dc03e01c00dc064026),(1269,0x7e83c41da09c),(1270,3416421),(1271,0xbe01f40e203b),(1272,0xbf01fc0c203e),(1273,0x5e02ec16e09a),(1274,0x13a03e80f807602a),(1275,0x16603f81c40ce026),(1276,0x16603f81c40ce046),(1277,3383355),(1278,3121493),(1279,0x17d01e00e0064014),(1281,6308806711),(1282,0xfa05c01e00e0064024),(1283,51681744609335),(1284,0x17e03f819c0bc04f),(1285,0xbe01f40e205c),(1286,0x1dc0ec07582f01760aa),(1287,5),(1288,0x15a03081700b601a),(1289,0x1700b005582a414c088),(1290,0xb301b80ce043),(1291,0x7a82e016e096),(1292,0x2700fc0740360170078020006),(1293,0xb201f40d6029),(1294,3383639),(1295,51683221094420),(1296,3449175),(1297,68727060529188),(1298,69825498497086),(1299,17114685615),(1300,0xb281f40d8061),(1301,3137917),(1302,0xee07583a01ce0c6),(1303,0x7002a00fe03b),(1304,6308806706),(1305,0x17e03f8184076037),(1306,0x7c83a01c20b7),(1307,0x3a81760b205702ac14409a),(1308,0x7882f01700a9),(1309,0x7c83d016e0a9),(1310,0x33811c05c02200f0048020004),(1311,0xe805802a4148099),(1312,0x3c01d80e0064014),(1313,0xff07883a019e0b0),(1314,68726725247026),(1315,0x5e02c013e097),(1316,0xf1074037419a0b0),(1317,0x7e83d01b809d),(1318,0xce05d82b813c036),(1320,0x1e20e807383401600af),(1321,0xbc05d82e01640af),(1322,0xed07503841ba0ac),(1323,0x5b82c81520a6),(1324,0xf1074039c15e0a3),(1325,0x5f81e00ea05d02d80fe05e),(1326,0x7c83a01b0099),(1328,0x2b406b02f01700b603b015804000c004),(1329,0xb201f40d6024),(1330,0x13401e00c8052019),(1331,0x5c01c00c8048019),(1332,0xaa01f40b6014),(1333,0xaa817806e019),(1334,0x7c83a01c2099),(1335,0x1ba0db06582f01760aa),(1336,22817767449),(1337,0x7f03881ac0bc032),(1338,24025817095),(1339,0x13401c00c8052019),(1340,0x17c03e81c40d6061),(1341,0x1e20e70708318188088),(1342,3416114),(1343,3416123),(1344,0x1d40b604c01a80bc05c),(1345,0xbe01f40b603c),(1346,0x7c82ec16e0a6),(1347,22817570841),(1348,0x6702b813c097),(1349,0xf107603401600a9),(1350,0x7582f01760a3),(1351,0x13601c00dc04c016),(1352,15906611389),(1353,0xff07c037c1b60ae),(1354,0xee073831816e0a3),(1355,0xfd07883b81a00ad),(1356,23891632205),(1357,0xbe01f40d8061),(1358,0x6842fc07f03781780b805b0210054020006),(1359,0x16603f81ac0ce026),(1360,0xf005d01f40da03a),(1361,0x16503e81b00b803c),(1362,0xbf01fc0dc061),(1363,0x1d20e106f036c1980ac),(1364,0x17e03f81c40d6061),(1366,0x15503e81b00b803c),(1367,28253716516),(1368,0xf107083701b00a0),(1369,0x16603f81ac0ce046),(1370,96768365953177),(1372,0x3d41bc0db06502e813c092),(1373,17114685671),(1374,0x3d01d40e606903081640a2),(1375,0x3a81bc0db0670330176093),(1376,68727060791332),(1378,0x26c03801b80c805e016),(1379,0xe8073831816e0a3),(1381,0xd201f40d8061),(1382,0x6c01e00e0064029),(1383,56629546762262),(1384,0x166037019c06e029),(1386,0x17e03f81c40d605e),(1388,0x13401c00c8048019),(1389,0xab017806e019),(1390,0x16003f81840b8050),(1391,0xab025c0fe061),(1392,0x16603f819c05e026),(1395,23891640361),(1396,0x5d02a0074025),(1397,0xb081f40d805c),(1398,0xfa06102f0170078020),(1399,0xfe07d03701ac0bc05c),(1400,0xfe07d03701b00c205c),(1401,0xbf81f40b803c),(1402,0x1fc0f007603ac1cc0e206e036c1a40ca),(1403,0x1fc0e206e0360140076037),(1404,0xeb06f03701b60c3),(1405,2892119),(1406,22952468574),(1408,0x3c01cc0ba05b02a00fa03a),(1409,0xb201c40d6029),(1410,0x17c03e81c40d605c),(1411,0xea06e83381960c2),(1412,0x7c83c41c20de),(1413,0x7e83d01b80bb),(1414,0x2ae07f01d80e006e016),(1415,69826371108934),(1416,0x1dc0e807383881520a3),(1417,0xbc05802a4140099),(1418,0x1b80db06502e816609c),(1419,12483739699),(1420,0x17003e81c40dc050),(1421,0xab81fc0dc05e),(1422,0x7e83e41d00d8),(1423,0xf407103481760b7),(1425,0x1a502f0170042019),(1427,24092852294),(1428,17114734767),(1429,6174572594),(1430,0x1e00b604c01c00bc03c),(1431,0x5b82c813e099),(1432,0x7e83841ba0ac),(1433,0xbf01fc06e01f),(1434,0x1fa0f406f03701b60d2),(1435,0x7803b41d409d),(1436,0x7382dc146096),(1437,0x27407f01e00ec06e01a),(1438,0xab01fc03e019),(1440,0x2fc16003f81840b804f),(1441,0xf107703a01c20b0),(1443,0x1c20de06d82ec13e096),(1444,0x700284136098),(1445,0xe005b01f40ba036),(1447,0x1700a9050026412c094),(1448,16711491737),(1449,0x7c83a0170099),(1451,0x7e83b01760b3),(1452,0x5d82c815a09a),(1453,0x7082f016009d),(1454,0x6f82e016009f),(1455,0xf107703a019a0b0),(1456,0x17c03e81c40d603c),(1457,0xab01fc0b6046),(1459,0x17e03f818406e01f),(1460,0x26c06f01c00dc06402f),(1461,17114603739),(1462,0xed07502b81560a2),(1463,0x3ac1bc0dc06d83481760ac),(1464,0x7883b41d609c),(1465,0xdf05e02ec16409f),(1466,12349317275),(1468,0x1b00b80548280132094),(1469,0x7e83d01d60dc),(1470,0xec075839c1b60cf),(1471,0x7e83e41d80bb),(1472,0xf107603a019e0b0),(1474,0xbc05c02c013a099),(1475,0xfd07a03c41d60bc),(1476,0xbf01fc0b603e),(1477,0xfd07a03841b60bb),(1478,0x1b00b80548280132096),(1479,0x7e83d01d60e1),(1480,0xfe07501f80fa06d),(1481,0xe106f836c1860ae),(1482,0x73037c18e0c2),(1484,0xf1077039c1c40c6),(1485,0x3c41dc0eb071036c15809c),(1486,0xb005400e006102f8170098020),(1487,0x1e20eb074039c1c40a6),(1489,0x1de0e205902bc1480a3),(1491,0xea05b01f40da036),(1493,0xf807003680fa05d),(1494,0x26c03e01d80e006e026),(1495,0x7f03801b405f),(1496,4563738649),(1498,62129588027433),(1499,8389402683),(1500,2891826),(1501,0x1fc0f007783a81be0ae),(1502,0xaa01840b6019),(1503,22817767501),(1504,22817808461),(1506,0xf4071036c16e093),(1507,0x2600b004201e00e0060020004),(1508,0x5e02e016c06401a),(1509,0x7c83d01ce0d8),(1510,0xb604c02100ec05802200d804000c004),(1511,0x5c02dc164017),(1513,0xfe04e02600fc07602c00e004000c004),(1515,0x7f035819c0bc032),(1516,0x26c07f01d80e006e016),(1518,0x2cc07f035819c06e029),(1519,0x16006881840bc05c),(1520,0x7f037017807c032),(1522,0xfe06e02f00ec06e032),(1523,0x7c03801b40d404c0160070020004),(1524,0x7c83d01ce0b7),(1526,3416119),(1527,22817759309),(1529,0xfd07a03ac17809c),(1530,0x5c01e00e0064014),(1531,4563812388),(1533,0x1de07f03e81ac0bc05c),(1534,0x6f82f016009f),(1535,0x9a00ec07001d),(1536,69826371108923),(1538,22817767453),(1539,22817808413),(1540,0xf107083701b009f),(1541,0x7c83d01ce099),(1544,0xee07603ac1ce0aa),(1545,30789681315860),(1546,2924594),(1547,0xde06e036c1a401b),(1549,0x1e20b805802a414c099),(1551,0x1dc0e8073838816e0af),(1552,0x7c83d01d00e1),(1553,0xab0178036013),(1554,0xf807503980fe06f),(1555,0xf107603a01a00ad),(1558,0xdb05d82c815409f),(1560,0xb201f405a029),(1562,0x5b82c815e0a9),(1563,0x12801c00a404c008),(1564,0xdc06d834819409f),(1565,0x3981be0d80680310184088),(1566,0xf4075834816e0a3),(1567,0x4d80fe03b01c00dc064019),(1568,0x15605c02dc16405e),(1569,0xbe01f40c203b),(1570,0x7883b81d00b003e81840bc05c),(1571,0xb201c409a029),(1572,0x9400e0052011),(1574,0xb801c40dc011),(1575,25569361988),(1576,0xf506f82e016e09f),(1577,22818824212),(1578,0xb301fc0ce04f),(1579,0x7e83b01b80bb),(1582,0x5940e206e03580fc07a03b),(1583,0xd281c40d6029),(1584,0x1e20e8070836018c088),(1585,0xf907a837c16e09f),(1586,0x1c20dc06d834019409f),(1588,0xbc03e01c00dc064019),(1589,0x7e83e41d00b8),(1590,0x16005081840bc05b),(1591,16712106137),(1593,51683220971545),(1594,0x2280b004401c009004000c004),(1596,0x7c83a016e0b3),(1597,0xbe01f40d804d),(1598,28790456345),(1599,6174425113),(1600,0x7c83d01ce0b8),(1601,0x6140fe06f0358078020006),(1603,0x7c83601700b3),(1605,0xdf05e02ec15409f),(1606,0x1fa0f107703b01d00e1),(1607,0x15407002600c0044),(1608,0xbe01f40d803b),(1609,0x7083781b8099),(1610,0xf105e02e015a0a0),(1611,0x23003801b8080032014),(1612,0xff075839c18c0a6),(1613,0xf007782c41580a8),(1615,17114603679),(1616,0xab017806e01f),(1617,0xff07083741780b0),(1618,0x7e82ec1640aa),(1620,0x13703e80ec070029),(1621,0xec075836c1760a3),(1622,0x7703a01ce0e205b02b81500a2),(1624,0x16a03f81c40d602a),(1625,0xbf01fc0dc05b),(1628,0x6e82ec15409d),(1629,96217469214866),(1633,0x1dc0e8073838816e092),(1635,0xf107603a01a00a9),(1636,0xce05b02b813c036),(1637,17114652847),(1639,0xfd07a03c41c20bb),(1643,0x15407c82e40b8036),(1644,0x1d00d00630310150098),(1645,0x1b80db05d828013a094),(1647,0xce05d02b813c03a),(1648,0x16a03881b80d604a),(1650,0xf107703b01d00a9),(1651,0x37816c0a004f8268130092),(1652,0x1780bb05b02b81500a7),(1653,0xd0017806e019),(1654,0x3b01d60e206502e81580a2),(1655,0x3e01c00dc064019),(1658,0x17e0ab01fc0bc01f),(1660,0x1d00b805802b0152088),(1663,0xef05b02a014e0a2),(1664,0x1cc0e005b02a00c0027),(1665,0x1fe0ce05b82c813c096),(1666,0x1dc0e8073833815c09e),(1667,0x78839c19e0a6),(1668,0x1ea0eb06d83301780bb),(1669,0x1f20f503e01c0050018),(1670,0x7f03c01d40e70710308144092),(1671,0x1ac0b604e02580b805801e00e004000c004),(1672,0x7e833017a0bb),(1673,13691756731),(1675,0x1ce0b805b82c8152096),(1677,0xf906e83301780a9),(1678,0xf005882b01500a7),(1679,0x1dc0e8073838816e09e),(1680,0x1a103e81b00c205b),(1682,0xfe06702b813c07e),(1683,0x7e83b01b80cc),(1684,0xe705b82c8152096),(1685,0x3bc1d00e7071033818c09e),(1686,0xb805b829813e099),(1687,0x5f01fc0fc07803a817407e),(1688,0xe8068032c18c088),(1689,0x1e20e705c02a414c088),(1692,0x7d03881ac0c2044),(1693,62129588068393),(1696,0xfd07a03b01b80bb),(1701,0x2a80fe07001f80fa044),(1705,0xf407383481640a3),(1706,0xfe07803800e005f),(1707,0x7f03c01cc0b605401f80fa03a),(1709,0xfe07e03800f805f),(1710,0x3f01cc0b605401f008803a),(1716,0x3f81e00e607002e815007d),(1719,0x7e03c01d406d),(1722,0xfe07e03e01e00e6),(1723,0x17c07803a80fa03c),(1724,0x6d834c15e0a2),(1727,0x6d834c19e0a2),(1728,0x2e007d03881b80d6030),(1731,0x7802e80fa07003600e0064014),(1733,0x7503781b80db06903141760a2),(1734,0x5f81e00e605d02d80fe05e),(1735,0x1fc0f007501f80fa06d),(1736,0x1fc0fc07802e815007c),(1737,0xfe07c03c01740a8),(1738,0x7f03c01d40e7071033815c09e),(1740,0x3881640ad05502a414c0a3),(1741,0x7c033815c09e),(1742,0x1fc0f907783a419c0ae),(1744,0xe705c02dc1640af),(1746,0x2f80fe07801f80fa05c),(1747,0xba04c00e806e017),(1749,2793531),(1751,0x7f03e01c005f),(1753,0xfe07002e815007e),(1756,0x5d82cc1500a5),(1757,0x1d80eb07103281760ad),(1759,0x3b81c20db068033c1940c6),(1760,0xf007503980fe06f),(1763,0xff07883b01a00af),(1764,0x7f83e01e20db),(1769,0xf805b01fc07e03b),(1772,0xfc07002e80ba03a),(1773,0xfc07303800cc05d),(1774,0xec07583881940af),(1775,0x610288136097),(1776,0x1e00ea05d02a00fe06a),(1777,0xf005d02a00fe070),(1778,0xce05c02dc15c09e),(1781,0xce05b82b8132097),(1782,0x1fe0e005c82dc14209c),(1785,0x3f81f80f00730308144092),(1786,0x7f03801be0af)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2195390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c41688b690c15 0x4c45a08aa516ce 0x1d043c1879d0ff6 0x376c46b829b14fa) (w 0x217c4478901122a 0x18bc60d818c8783 0xd0409283af06ee 0x2dbc25480590baa)) (q (w 0xc142618151034e 0x69e09482950b12 0x2e6c02d83431a11 0xbf42f48c450526) (w 0x198c27884930b0e 0x99c26083bf0982 0x198c33281a7061a 0x16440ee83c1069e))) (q (q (w 0xa402686390252 0x1ecc4af82d8875f 0x29f4377871d0e82 0x340414d81af05da) (w 0x242c48488d51186 0x19940d383af10b6 0x7741e0834f0cc6 0x13431c81290b22)) (q (w 0x1ddc5e041a78052 0x34609880d10f06 0xcbc5ac8df50fd5 0x161c00389a9000a) (w 0xbec171859f0926 0xa402681a7055a 0xbf42fe8a8083bb 0xb6626084f10926)))) (q (q (q (w 0x264c3ba84930b9d 0x130416c88e10536 0xcec3d8426784ce 0x257405b8ac508f6) (w 0xbbc0678adb03fe 0x25dc64788af07ea 0x1f0439e87750926 0x19844c987410f06)) (q (w 0x17f414d8a7d0dde 0x242c481890911aa 0x77413388251116 0x1340948029061a) (w 0x335c5e740b7834e 0xa6c3bc88d701a2 0x1a1c32187ef0532 0x24344898ddb0b72))) (q (q (w 0x69c05b8901122a 0x278a05bc04d0252 0x21c42608c730926 0x277433b84e7149a) (w 0x2dc594892d0d66 0x13409486390052 0x2de4ff868a809b 0x36ea068c6650cf9)) (q (w 0xe4172412994de 0x94c0dd41a7806e 0x23642da88da83bb 0x12bc58384a884cf) (w 0x1a242dc825c85b3 0x47c19442e58d16 0xd3e51582e485fb 0x936338824d1615))))) (q (q (q (q (w 0x684118840b0281 0x1e403b812500e2 0xebe1778ad88343 0x237c14d88df1172) (w 0x218c44986e8877f 0x53407c43c1905a 0xad409380ad0652 0xd3e1a786a481f3)) (q (w 0x25421fec0b90595 0x1c21ffc07700f2 0xffc092835f1076 0x238429188d687ff) (w 0x148e1cc8b6e89df 0x169e45881ed1169 0x37920ffc29b03fd 0x14cc1ba859f04e2))) (q (q (w 0x1212299c99f05f6 0x21b2242c3070316 0x1cb40394287850e 0x182e2178227043a) (w 0x190e470852f1175 0xf9630583e50951 0x6e2347c3990e59 0xdac33e46a784aa)) (q (w 0x1be614983990a86 0xffa391c2b50e45 0xa146df475d8a16 0x27a21d2c453074a) (w 0x106a3d8c29b038a 0x1cba407c45907be 0x244c4908d5d071e 0x355c49885a68e5f)))) (q (q (q (w 0x16cc397c0430e5e 0x2be419283070962 0x18045468df30cfe 0xc341af89b11a26) (w 0x12044cf8179049a 0x250c6f94325809a 0x30ea40cc7231956 0x18043c38459082e)) (q (w 0x18d4233898a8f0f 0x20964898d5d119a 0x2e423f8995192d 0x20946ab85a7019e) (w 0x29ac543447f89de 0xe3c6ae8d570b4e 0x5dc23f839b0d2a 0x16c4190827306e6))) (q (q (w 0xacc6f983eb095a 0x12c43c3866b0cda 0xbac18380430e5e 0x267c277830d0cfe) (w 0x20642d9872309ce 0xc9428380570456 0x12040bc824d0eba 0x169c45c4321809a)) (q (w 0x11fe321852f064b 0x114c02b860b100d 0x3842588b470a7a 0x19fc55383070e5e) (w 0x35bc4cf830d0cf6 0x9341af83210bbe 0x12044d88d1302f2 0xe9402b4787809a)))))) (q (q (q (q (q (w 0x17c11082031be6 0x9bc19342218fce 0x1164689886d074b 0x1e6234ac695078a) (w 0x141c34a8b950716 0x8040c48cda8717 0x36e405f8df3101e 0x12c41c582b3056a)) (q (w 0xac183872f0086 0x267c186867b0cfe 0x15c19085df1ade 0x12040bc824d0a0e) (w 0x2fe02687870a16 0x344c14382fd00bd 0x14b2143c4590a6a 0xbf6240817914da))) (q (q (w 0x161c30485071611 0xf402680bf0926 0x1742678b6e817f 0x1400382e28643) (w 0x62c003438b8cce 0x9d4138832f06ea 0x344c1b8452d8cce 0xe2c0c584831362)) (q (w 0x37921c5c2fb009a 0x14b41c585070a16 0x13417d89d90b3e 0x199419086008717) (w 0x177c110452d8cce 0xc9c092811f09ba 0x198c002835f0a5a 0x2c244d88d130cce)))) (q (q (q (w 0x2fc02686710902 0x151c0c5847e8443 0x294c1988d13099e 0x15c14382fd0cea) (w 0x142c240870d09de 0xe2c11084e70a0e 0x2fc3388667009a 0x16341848844817f)) (q (w 0xf605f803c8443 0xf601e8b6b0099 0x2fe2b984410ae9 0xa1e21e84390ae1) (w 0xc262ba86c10ae1 0xe2e34083b9041d 0x4a223fcd551659 0x253426b893d044a))) (q (q (w 0xf1a094c4d51a22 0x362c01d80350862 0x32ea26ec42f094e 0x2ce417086330602) (w 0x14b62c08cc303c2 0x77c0cd8c2d1a09 0xfcc48546098ae6 0xec218875487e7)) (q (w 0x19a421784a71b16 0xf42a4854d0a96 0x14fe695853e8d2b 0x1c363b986230019) (w 0x1cbe2c181d90ae9 0x15d42b882790c65 0x3401d853e8f0f 0xd7c1ff8009001e))))) (q (q (q (q (w 0xec01a88128f33 0x152c2a6863d10c2 0x1dcc03a48078cd2 0x203e217862115f2) (w 0x2ce4170843d0409 0x129a102c1e1152a 0x1ec03c8463050a 0x2df4094889c850b)) (q (w 0x247469c89289027 0x2c2a40cc90b1246 0x36742ba48258ce2 0xe401d880900e6) (w 0x2be45b78341151a 0x80a413c42f007a 0x1cbc1938db90bbe 0x209439683890682))) (q (q (w 0x1b2c48d42038c16 0x35dc1df472d9206 0x1efc3e087370fe2 0x35bc670872c877f) (w 0x20b4670891c905b 0x12741cd847f077e 0x295c2c1897b0bd2 0x6940dd893f060a)) (q (w 0x1e8c0ef805d0662 0x8f468683ef064e 0x209c6ca860b0406 0x129c25483cf024a) (w 0x80e412842f007a 0xec4048d9d0a7d 0x1c34231803d1af2 0x2094217803d07fe)))) (q (q (q (w 0x14bc45c43bf8406 0x16b224ecd5b11be 0x7fc457460b9696 0x26b456a860b09e2) (w 0x1fbc3f487790e6e 0x182e396849d16c2 0xec40dd8305041d 0xc9c2528d130682)) (q (w 0x9cc4d9827707ca 0x1e1c304856f0c66 0xefc68685df0b02 0xf4101866d08c6) (w 0x1372101c825085e 0x15342a486950b06 0xefe01e86690a96 0x160c6898ce90af1))) (q (q (w 0xa1c1ed8439152a 0x15c21edc07b087a 0x344c20d84370866 0x2bc21f2c0bf033a) (w 0x10e6481891b04ba 0x248446f8d3b1199 0x129462782e4894b 0xcc440c8d6f0872)) (q (w 0x25ec2f4819d071e 0x220405f83e5040a 0x177c1ed85810752 0x203c1428d0d047a) (w 0xefc101807900f6 0x80e01e842f104a 0x81633889d50499 0x81444e85810f31))))))) (q (q (q (q (q (q (w 0x1e1a142c203007a 0x34342c082e5874e 0xefe01e820506be 0x2e445d43db850a) (w 0x1fbc3bc846b0c16 0x88423f849d0d0e 0x14b419383310376 0x18cc1398ba304ee)) (q (w 0x1e1c304839b0ade 0x8140fc8d6f0962 0xf6c2c082b3007a 0xf4102835f050a) (w 0x201c01e42218406 0xf6e1d58938850b 0xf46bf8d0d0c7a 0xea43aa43e5850a))) (q (q (w 0x754689841108ff 0x137600a8983033a 0xf9426e8581017d 0xa1410182211026) (w 0x80e01e820506be 0x270a110c67110b9 0x21f4404811f1af2 0xffc3cc860d16e2)) (q (w 0xe2401d428586be 0x129c25481250612 0xe401d857487cb 0x6841d3830889bb) (w 0x137423183e503f2 0xd7c01e857b050a 0xd9c67341a18442 0xca44d4867d060e)))) (q (q (q (w 0x29640068125000a 0xf42bd81a10566 0x15da002c22106be 0x1f8c26084f117f6) (w 0x1f743f080390076 0x6862a5854d1122 0x10641b280d1094d 0x67468986550cba)) (q (w 0x15c41d5843300ea 0x1430b80bf050e 0xd7c01e857b0342 0x1372002c2030442) (w 0x2afa068c46308ca 0x18844bf41a18572 0x684217420387d2 0x19c45c541a1824e))) (q (q (w 0x3c3118804850b 0x1d741af84dd07d6 0xa1401e80d10642 0xae601e8581000a) (w 0xa1415c83ff0e19 0xefc15cc03d000a 0x83c1dc86828643 0xc9c12981bb060a)) (q (w 0xacc3c3860904e6 0x340ef82270f46 0x89e00a82d9024a 0x19d40dd825314a5) (w 0x343d182270b06 0xf46a982d9024a 0xc8415980150572 0x89e33285008377))))) (q (q (q (q (w 0x6ee002803d0376 0xae611285d50b55 0x148c190c6651841 0xae62bd860d0572) (w 0x19ea1dfc29b0ef9 0x87429b83270cce 0xa262bd828914a2 0xa240078a47168d)) (q (w 0x1a3c2678d130526 0x3440d084dd07ca 0x140dd82b90af6 0xc8416c4289807a) (w 0x5452c800d024a 0x6ec2bd82b90512 0x129a0ddc005007a 0x18842aa8d7f0732))) (q (q (w 0x1bca101c20307d2 0xa263d4855d057e 0x12041e581fd0d01 0xf2c0bc804283fb) (w 0x10dc15cca6d0902 0x49c03a83ab0ae2 0x35fc01e8287095e 0xf6c1af8d0c857f)) (q (w 0x35fc15f85df0056 0x140dd8203050a 0x114c23f402b807a 0x75425382039306) (w 0xac00a80bf050e 0x1604002803d0376 0xf40028227007a 0x129c33286f88057)))) (q (q (q (w 0x197432a82510732 0x15ec30b8457050e 0x1401e81bb0056 0x1d4101842e8057) (w 0x160468241bb807a 0x68403980710c66 0x19a433189d50376 0xac2a4854d0a96)) (q (w 0x30820d0c005007a 0xac33181a10af6 0x15ca002c03d000a 0x15ca015c27504ee) (w 0x13720d0c27304e2 0x6ee2858b930016 0x16c439183eb0075 0xcba101c6230456))) (q (q (w 0x110c2b84227946e 0xe9c01d4271887e 0x365401587230612 0xa1601e800504e2) (w 0x77418283b1041d 0x126c2518d130bbe 0x1e8c0ef832f064e 0x68418482850566)) (q (w 0x141388d950056 0x81401e8581007a 0x80c0dd4285807a 0x141c184870d0a0e) (w 0x146a101c03d0b02 0xa14101858104e2 0xb92101c03d000a 0x494113823d00f2)))))) (q (q (q (q (q (w 0x8f6101803d00ee 0x8f2142c2470461 0x182211ec03d0b02 0x1e431982b30b02) (w 0x80c01e823d00ee 0x272c50587c8847b 0x1a943fe87fb0ef2 0x238463988ba857f)) (q (w 0x302c03e82bf05cb 0x1054689896d1a12 0x49427383a7071a 0x1dac2d485e90962) (w 0xf41028c3903f2 0xfac00282030a16 0x314458f42bf847a 0x2bcc352432185f6))) (q (q (w 0x1d541cd8a1e86bf 0x4bc25889830822 0x5341f180c31872 0x2b45b98601015e) (w 0x139c15f8071056a 0x20ec01e850b02e6 0x141018125047a 0x49411e883b088a)) (q (w 0x14d443640ad8406 0x18641468a5116be 0x30c00681ba8187 0x15ec138851b04e2) (w 0x30e01e8005015a 0x540f283a70ae9 0xad4113414d8af6 0x12720ddc07700e2)))) (q (q (q (w 0xcc42498643069e 0xacc3048b730bd2 0x9c411084e70376 0x15ec2618321029a) (w 0x1dc002850b024a 0x53601e80ad0186 0x534306883b1959 0x130c09280770642)) (q (w 0x142c01e80ad0af6 0x1cb20a6c0050186 0xe6c32f85b312ea 0x190c24e857508b6) (w 0x344c109819b0bd2 0x182418383650662 0x19f45b9832f1076 0x199433680d11352))) (q (q (w 0x30c2858125029a 0x2b42bd822104e2 0x2b600284e7007a 0x2eec13b872300e5) (w 0x1cc13a87228187 0x30e0618d050aee 0x19ec07180f90075 0x19a453680c30cfa)) (q (w 0xf42a4854d0a96 0x198c00285070a66 0x30e01e8581015a 0x110c2bb89d503c9) (w 0x1428d8df5087e 0xf4056854d0cc6 0x30e01e85810186 0x36840d38127044d))))) (q (q (q (q (w 0x152c33580c305f6 0xf405685490a9a 0x2b43318c208187 0x38e01e80c30af6) (w 0x146c6fa81e51a0d 0x198c00280e313a6 0xf406180ad0a9a 0x38e0f18576800b)) (q (w 0x30c2bd89a90009 0x160568663007a 0x152400281250375 0xf4056854b0a9a) (w 0x1f640bb80fa800b 0x11ac56d8525015e 0x1fcc3bc8a210f42 0x19dc2608b050fde))) (q (q (w 0x2c00b80350fb6 0x12fc5268871001a 0xe0455d84e70a22 0x1acc3588ccb16d6) (w 0x2b6002803d01b2 0x24b4061c6151a09 0xf4056857b1652 0x2b600289dd000a)) (q (w 0x13742bb85490c65 0xe601d803900e6 0x36614383890611 0x2fc1d4845303f9) (w 0x3ee311875881f3 0x210a061c57b0185 0x1ea44f0414d85f6 0x1444289800e83fb)))) (q (q (q (w 0x8861c488548407 0x8f648c85b91249 0x239215fc1811625 0x153403843099922) (w 0x48c16c43218a96 0xd3e2c786b88247 0xe062a5854d00e5 0xe66490833711d5)) (q (w 0x244a1d5c3031719 0x312443d43b18ac2 0x253424d838287b7 0x25a44d288dc8707) (w 0x11e44a280c5037a 0x226c41a87830f66 0x17ac3db839f0742 0xffe24488b687cb))) (q (q (w 0x7e1c9801f14c5 0xd141c1881f12e1 0x10be54883728707 0x247c53c89cb07c9) (w 0x372448c8925120e 0x332c48880290706 0x332c01e438389ce 0x3ea1c1ca270706)) (q (w 0x1bf21f2c5490b06 0x2f7c1e34433805e 0x11161c18a92886f 0x19c44ea88a504c5) (w 0x32643ed80c3002e 0xf40568cdf0c5e 0x80c005803b088a 0x144c2888383001a)))))))) (q (q (q (q (q (q (q (w 0x1e842c084368937 0x2c143c087f3071e 0x1f6c24d8677036a 0xf40618c99002e) (w 0x3401a803b088a 0x80c317800b10e2 0x139c28885130706 0x6d62188d308187)) (q (w 0x3282061c0c30d65 0x75405f420389e6 0x2c4406843838a9a 0x10de4fd8cde81a3) (w 0x24da222c3a10f4d 0x65c0f4449b942a 0x17dc0e54197947e 0x7a60578b4e8397))) (q (q (w 0x128e0fc876b098d 0x2ad2257c2a31489 0x2dac06144bf8302 0x131e2e38c7a8187) (w 0x3c005800d0fb5 0x2a6400f855689bb 0x84c2cd401f8b6e 0x94412b83728a23)) (q (w 0x175442686568a27 0x14b62f68ce08a47 0x1a0a299c6d508d9 0x145c35a4535860a) (w 0x12cc47e45378186 0x11441e34555876a 0xa2c10745798752 0x155423541d983b2)))) (q (q (q (w 0x24444a289188aab 0x106426f45c7923e 0x145c061851a8bab 0x1040cb820e8a2f) (w 0x19b41c641978606 0x7540dc45f78cd6 0xa541818d33147e 0x94c1bb46018082)) (q (w 0x28fc31781810c02 0xc0c0ec82951a66 0xa3c0dc42538082 0x145a107c20f041a) (w 0xa1c1f7437782e6 0x239423e88aa850f 0x1a2a1f7c8f111a2 0x199c4b1447d857a))) (q (q (w 0x18262c1867c8c03 0x1a6434b83471661 0x23f42598908868f 0x3ac164460b876a) (w 0x1b4c39e8a8f03ea 0xa6c3d287af0e7e 0x1a6c2ec8b3081d7 0x188e3388b8e83eb)) (q (w 0x2942334c7b901e5 0x16e447b41a18342 0x2e44494468f91fa 0x1b4e5d388de8d2b) (w 0x12a4256843b06ed 0x1d4682443b9a2e 0xc862a683210702 0x1be649484ed11f9))))) (q (q (q (q (w 0x234a37ec33106bd 0x13c427488e10186 0x2a0c15e8a7c8e1b 0x30c45147239396) (w 0x14c47b472d910e 0x5e23acc0c311f2 0x17fc2cc475d8902 0x19c433f45ff87a6)) (q (w 0x1e8e67f85748f33 0x24a23d3ca9d0d49 0x89421647b78982 0x161c630442d80b2) (w 0x199c0e347b98902 0x3400582fb034e 0x71415b41a7801e 0x98c176829b110a))) (q (q (w 0x69c6648d2506aa 0x2b6421b8732856f 0x19f40d783070fb2 0xbb414d82b70af6) (w 0x1e5c0d38cc904c6 0xade006800f0016 0x714442857b0a7d 0x2634399873f175a)) (q (w 0x198c3388677035e 0x98c176803b056e 0x2c006879706aa 0x69c6648d25001e) (w 0x10de4b98a8e856f 0x21c43ec84b305ad 0xec01a87b90926 0x3c00581a71992)))) (q (q (q (w 0x34940028421001a 0x16244de42b7856e 0x340058035056e 0x31ca15bc62f001e) (w 0x21c43ec84b309d2 0xec01a87b90926 0x3324006800f0016 0xadc0618421034e)) (q (w 0xe458e8df2834f 0x10863bc8bbc856f 0x18bc64c8bb509b9 0x2c01d81a7002e) (w 0x14fe14d800f001a 0x1f9453e829905d1 0x288423c856312d2 0x1a941c887fd0ff6))) (q (q (w 0x1e343af8a890c5e 0x13c4006800b001e 0x1a943fe8385142a 0xe233bcd2509e2) (w 0x19dc44240398b02 0x3400781a70072 0xe444285f30016 0x3c0d380171a4a)) (q (w 0x1aca01cc00d0016 0xe601c851d0a2e 0x19de01c848110e1 0x69c3cc858100ad) (w 0x71407b856280af 0x2c6a07bcbcb110a 0x3da3afc81709f6 0x98c66487d9019e)))))) (q (q (q (q (q (w 0x19d418282fb060e 0x5c3e2805705d6 0x34005800f034e 0x69c15b8d250cee) (w 0x19dc006800b001e 0xec01a83c880af 0xee006800f0016 0x1f8c07f8b8f09b9)) (q (w 0x1f6407589e11606 0x332424282ed038a 0x1d74131814d035e 0x69c00b80351512) (w 0x2214006800b001e 0x14fc4ce87e4802f 0xec00b858304c6 0x18bc005867700ae))) (q (q (w 0x21c4544800f001a 0x2c9c2b3400b8072 0x1d3c372873a801b 0xa7408780c90162) (w 0x5e4a581f4801f 0xd614a858b1685 0x299a005c00b1b35 0x268c29240398966)) (q (w 0x15e49e869e8077 0xc8c34f866315e9 0x2c61f185d709aa 0xd1a075c2470415) (w 0x2b843754017802e 0xa7c15086c3137e 0x181c215856681ef 0x17043ad41a79412)))) (q (q (q (w 0x82e3b0875683eb 0x226a037c04100dd 0x98e43b887b16a2 0xade45a8b511191) (w 0x2c191c50d0d5d 0x1aa21a3cc9f144e 0x213a1e4c6a504da 0x10ae0178031151e)) (q (w 0x2e7a242c247052d 0x26ec1b844dd8a92 0x159e22f85428a7f 0x181e30c86170015) (w 0xeae0c584830755 0x18be2e9845d0ca9 0x15c233ac6871251 0x1cc00546778b42))) (q (q (w 0x247a038c07100ea 0x12cc46a40738bda 0x118c038407591a6 0x5cc07246af88ca) (w 0x29a425d8aac8e9f 0x19da3c6c92111f2 0x19de2a4840d0dda 0x1bb645d85ed1165)) (q (w 0x15340ef8ba30ae5 0x6cc0758d9883bf 0x235443288e481d7 0x12d43a1875a8367) (w 0x1f16116896a8f2f 0x1f6604889fd14d1 0x346a1d7c29b075d 0x20945bf824d0bae))))) (q (q (q (q (w 0x344c0e847db868a 0x1f7663988ac83a3 0xd145bf84191a35 0x22ba225c0ad0896) (w 0x255c64547e198e6 0x1f962f98cb28fc7 0x9ec4be8a61046d 0x1ca43b483d90b6a)) (q (w 0x313404d84270d86 0x1ef43e78491091e 0x64c3fd87ff0f12 0x27e43798a750d4a) (w 0x841c289f70be6 0x31aa0c9c393072a 0x23fa11bc3050b1a 0xc1c3cc427b8966))) (q (q (w 0x1f3e17b89d8870b 0x16ac2d8840d07d9 0x16ac21e85ae87db 0x1d0e3a186868fff) (w 0x184630886130015 0x2a15ac2b500e1 0x110c28b48058a1e 0x1ac4404c58f100f)) (q (w 0x1434402480f8d66 0x204e5988696900b 0x33c1788b0d15b5 0x1a6c2ea869885e3) (w 0x20664ef88dc8bab 0x151a3d1c7a30ae1 0x2a40fc18b0906 0x327c358850d04e6)))) (q (q (q (w 0x2014359450d8d66 0x20b61a58c94904f 0x2116241818b1561 0x233a416c82d1661) (w 0xe9414b484d8d62 0x91c19343a5855a 0xe96156836d074a 0x231a427c8070d61)) (q (w 0x2ca4413485d8b72 0x19f41b28a4890c7 0x1a5c34c89bb0ce2 0x52c21748718ce2) (w 0xda217c87113d6 0xa74478403781ba 0x2c28b86b681bb 0xa641948b168d6f))) (q (q (w 0x2b9c24388a690fb 0x26e4377895f14e2 0x12c443e867b0dea 0x2a442d986711356) (w 0xa5443889eb028a 0x6bc01c442f885e 0x1e403b863690fb 0x27ac2178a4a910b)) (q (w 0x22ca217c67110e2 0x236447488c705e2 0x223e308865a90e3 0x17402c84df125d) (w 0x2c06d88429123 0x228626c89ba9127 0x1bd2217c587085d 0xf4c68748a5853a))))))) (q (q (q (q (q (q (w 0x238c5de88aa87a7 0xe614d80389203 0x24b631286270015 0x258a192c3251175) (w 0xe4470466d8cda 0xe648588ff1176 0xcbc1a480a30255 0x18c46818277112a)) (q (w 0x1acc35884430b1e 0x10640e84349855a 0x18c65858b7f03a3 0x14a62948afb15b5) (w 0x190403b838101b1 0xa1a06cc43d0c66 0x36606c82210642 0x10342f182570d35))) (q (q (w 0x88624c842f0ce2 0xa1e2a5854d00e1 0xc8603c82710845 0x24744918bb5119d) (w 0x319405383ee8703 0xc843c3800b0736 0x77c11981a3037a 0xd2c4ea81dd1352)) (q (w 0x1c434d89bb0826 0x2cdc58a866f08c6 0x88406180050932 0x10bc01e8671050e) (w 0x146a0d1c03d0b02 0x30e44ea847f0a02 0x26ec4b784170826 0x19c424c869b166a)))) (q (q (q (w 0x68c232803d0186 0xf43388c0a8347 0x22fa0d1c1a303bb 0xe040538de1176a) (w 0x88663f88b483bf 0x2c5c1108b1703bd 0x9444ea836f05f6 0x1433884991376)) (q (w 0x12c4217803d0186 0x68c26a84d1129a 0x118447241a383ba 0x1fa44d684f107e6) (w 0x237a0eecd5b0d12 0x2a46bb88b90912 0x1ff43fd8a211396 0x2a66b781dd14b6))) (q (q (w 0x238449487b7095d 0x35bc054890b11e2 0x7766ad84888153 0x36606183df01b1) (w 0x7542b985190c65 0xf42c183830186 0xf403882870eba 0x2d2433282d883bf)) (q (w 0xcc4182836d0716 0x1d7406f8b390152 0x18cc139807703be 0xe0c0ea897b0ae6) (w 0x160c061800500e2 0x77e01e82870346 0x8864558dd918fd 0x276c4774233866e))))) (q (q (q (q (w 0x17a458b80a90466 0xb662ba885503b6 0x8ce58b82330151 0x160c00283a705b1) (w 0x30c0ef803d050e 0x2ae407c42d98346 0x145c9863300f2 0x160c06c82870186)) (q (w 0xe9c39740d9807a 0x77c16c828701b2 0xe9c42a40d9807a 0xf42c181df01b2) (w 0x146c0b6837081b3 0x1e409140f984e2 0xf1a091c4650026 0x2c1d480bf03f6))) (q (q (w 0x3e431e88610246 0x18043ae80a90662 0x140d189d50cc6 0x119401e85830186) (w 0x2a6145830501b2 0x23bc45c81dd11bd 0x7e421d40bf8466 0x34a410480070372)) (q (w 0x68c05f81db0562 0xf42c180c3000a 0xc1406c84650022 0xdd2002c75d0152) (w 0x130c0a884a91692 0xc1414a86650eba 0x68c061800513a6 0x5f2002c03d0b06)))) (q (q (q (w 0x302c0208487025e 0x29b40d180c30926 0x1601e8583000a 0x233a003c70d11a9) (w 0x2a62c68923026e 0x24143bb87230aa9 0x268205fc8f91242 0x160453640d9860e)) (q (w 0x48e14d81f681f3 0x15b43148d2d1bc9 0xf2401d412f8d62 0x18fc3ce813b1666) (w 0x1dd43bb8779135a 0xc044d0403b89e2 0x4cc1be8940826f 0x1ba20a8c491091e))) (q (q (w 0xcd46188241021a 0x1e940e18c550922 0x264c3d9872b0e7a 0xa7453f88a50cc2) (w 0x5f625d84fb035e 0xb841ba83411a39 0x321c0be86ab074a 0x225c43388310316)) (q (w 0xc1c3cc8921121e 0x121c5a889231192 0x2fc3c1417d81b2 0x276406289050262) (w 0x122c491817d1ad2 0x121c18387991242 0x1b0205fc0d916a2 0x1acc3588b2f0886)))))) (q (q (q (q (q (w 0xc1c33f866705c2 0x2fe24380bf02fb 0x6e60e282ed186d 0x1b8436d803f056e) (w 0x1fbc2e585cd013e 0x29f43798a450e3a 0x20c433889210976 0xa0a0eec29b112e)) (q (w 0x7c40b281c3034e 0x1c743a087b30ff6 0x77433f41a7838a 0x243c07380bf11b6) (w 0x2fe183848701b2 0x36405f803d11f1 0x77606188f8817f 0x2f1a0efc72308d5))) (q (q (w 0x332c09741fb8486 0x13a40ee8d54825f 0x94402f41dd8a3a 0x10641b8836f0296) (w 0xd1458586990413 0x175c09481008467 0x28c038823102d2 0x8cc33189d900d6)) (q (w 0x2dd4242824700be 0xd14529836f06e2 0x2202035cca513be 0xad2051c00b0c42) (w 0x3ec05141018566 0x272c34387c881f7 0x1a943fe87fb0ef2 0x22ec0d588ce8253)))) (q (q (q (w 0x1304538416991e2 0x2f1461e80708357 0x90e3db890a8467 0x22d2138c4bb05ad) (w 0x13a44844283817e 0x12ec460428791fa 0x37e00880de8517 0x4b215ac0110255)) (q (w 0x4c07040118022 0x4e009812a81c3 0x1c2095c2b100e1 0x2ac03840a5814a) (w 0x49e09380708157 0x1c205ec0bd00e1 0x45c03841218242 0x1c608e8070822f))) (q (q (w 0x68a08ec2af0255 0x270408e412b9112 0x28630f80a0825b 0x6ea157c2ad105d) (w 0xb3c1dd41bb8242 0xade1518c3e8563 0x2c216cc171069d 0x7b43a540b18186)) (q (w 0xd2606183488643 0x4fa0a8c01d02a1 0x19a4235413f94ea 0xc8e1918332869f) (w 0xcce15080b50591 0x23bc1b6c67111d9 0x77e3bb81de86fb 0x31020acc15902f5))))) (q (q (q (q (w 0x29c43ba82fb143a 0x31d21c1c4f10cce 0x10940e082f50276 0x28843bb89cb04c2) (w 0xb8c06281310f06 0x13c41c188ab0602 0x199c40e888310a6 0x376447288d111e2)) (q (w 0xdf61be868511da 0x1acc3588c63100d 0xdf647688d106fa 0x124c35589a111cd) (w 0x19c447788d10602 0x1fbc3b184728603 0xc044558a710ef2 0x19c4477837d11a2))) (q (q (w 0x6840b68cde8603 0x117c2a283a90a7a 0x198c02187b90902 0x12044ad43838af6) (w 0x12ec471803d05f6 0x23bc1be88d10602 0x9e417043018ce2 0x199c17d88270d62)) (q (w 0xdf446883010717 0xe960f080368603 0x162c32f8b5b13d5 0xc8a1ddc29508be) (w 0xdd2191c591193e 0x23421bac18b05f2 0x120445f899f0246 0x23ac2da88ed0eba)))) (q (q (q (w 0xdb61b688e910c6 0x121c355879911dd 0xdb21efc3070926 0x31442143238646) (w 0x287417d8a3b0fea 0x29c4084877511a2 0xdb601e88e30966 0x22ac1c2c4870709)) (q (w 0x1acc51384e706da 0x22fa1b6c32311ca 0x1dec4af8b0300da 0x10bc47583851202) (w 0xc8c1b688e911ca 0x279c580406d807a 0x7d2191c99f02f2 0x3a627484bb01d2))) (q (q (w 0x161c4d48b170441 0x23bc28e80e911d6 0x120447242219156 0x23bc19184870442) (w 0x1b601e88e300da 0x88618083bf14e1 0xc04044849311d5 0x8844558b51117e)) (q (w 0x214c03680ff0976 0xf447188e71106 0x1b41ef88e680db 0xc8e58b8c7e8443) (w 0x27921b6cae9075d 0x14cc6c680c7091a 0x1ccc47783af085e 0x12ec25e87fd0eea))))))))) (q (q (q (q (q (q (q (q (w 0x2e437989930cc2 0x220c4298b170646 0x23c411088ab059e 0x31e01e88e300da) (w 0xbec338802309e9 0x1b44738481133e 0x11a2110c0c711a2 0x1f943fe87790326)) (q (w 0x23aa0c9c4ed0966 0xbec478819310b2 0x31c1be88d111ce 0x238c036822111ca) (w 0x4ac471406d807a 0xc045508122818f 0x1d7428088bf0706 0x120458e88ef14da))) (q (q (w 0x160447284b100da 0x4b44b1422180da 0x12cc0638dd8825b 0x8ca063c2210a3a) (w 0xdb446842218a92 0x1dfc39e89a913a6 0x22ac036857b14e2 0x23c2119c0c7090e)) (q (w 0xcfc27384f10d66 0x239445582330602 0x20744418481090e 0xebc63e873a8467) (w 0xc1c17d88ab11a2 0x31c00c868315d2 0x8ce119806d0af6 0xc8e18389a100d9)))) (q (q (q (w 0x64437581ef039d 0x6b4078815b075e 0x1c1c39e8a8f158a 0x1dd43bf873f143a) (w 0x2c5c05c82ef14e2 0x1b42af888310a6 0x22ac6d382cf018e 0xbec34140c78646)) (q (w 0x1604063838681e3 0x1b6063830100da 0x117c0d086071101 0x1b447640c78cc6) (w 0xa4c289865e8323 0x73e2bf8ce48343 0x198c26e8523063d 0xa4454541ef8c1a))) (q (q (w 0x1d1c6e388048523 0x377c0b780128603 0xc8c0b782b48647 0x15f422a865482df) (w 0xdb62dc88b28647 0xdf646682f31171 0xdf41b682f310b9 0x35bc249823c86fb)) (q (w 0x140c67a437d86fa 0x1ac440386b28707 0xefe2dc8902870f 0x195a1efc6070cb1) (w 0xfbe303800b051a 0x1b2211c2fb13b1 0x30c0568005014e 0x10f625d81de8877))))) (q (q (q (q (w 0x18da1a7c0b9069d 0x2a230c6571702 0x181c2bb81e30646 0x118e434857d0b66) (w 0x197c1278d13139d 0x29ec1cb83710ace 0x8f2127c57d08be 0x93c3af868f0876)) (q (w 0x17a430a82df0d2a 0x10c2a588550aea 0x36c0b58173006e 0x15f42d98ac708c6) (w 0x314342812d10d2 0xfbc1d282e081b7 0x16cc11e811d05f6 0xea434288690afa))) (q (q (w 0xba206dc0db074e 0x16cc32a80db0ade 0x21a422f811d0afa 0x2d8c4e6869482d7) (w 0x6ac3478775143a 0x1b44348685015a 0x5ac11e83bf176e 0x5ae1cd868506da)) (q (w 0xbe408e80db05c5 0x6ea0b5c16b049f 0x6ee434857d158e 0x1ee41198bb7077d) (w 0x1a140dd823d10d2 0x6ee096824f0086 0x6ec30380e30015 0x38e434857d02d6)))) (q (q (q (w 0x10a0b5c6850479 0x1b209bc7b9026e 0x5ac09b80a70846 0x38c1d388550c2a) (w 0x36c09688690afa 0x38e30b832281b7 0x36e43485b301b6 0x4de17f86010c11)) (q (w 0x1a3a0b5c4bb143d 0x1c0c36941bb89f6 0x8ce342833701b6 0xefc1198a6d06d9) (w 0x1ac434a8355176e 0x8f42bd80db0da6 0x29b2119c8690d0a 0x1a1411e88690af6))) (q (q (w 0xb7e3be8a68849f 0xa6c127836d0172 0x36c36980ad0d1e 0x1a1411e823300da) (w 0x1e7c51080ca849f 0x1a1406d86d30d7a 0xc8c056868e8647 0xdb41df8685047a)) (q (w 0x8f2191c6850d2a 0xc8c52e8685090e 0x111c119806d049e 0x8f42bd85b30caa) (w 0x8ce34286b110d2 0x17a453e87fb1965 0xa6c11986150d2a 0x36c36988690d1e)))))) (q (q (q (q (q (w 0x2b4036424f8d0a 0x17a411e893b0647 0x21a411986150d2a 0x93c34280db0da6) (w 0xdf453b885c8467 0x1ff439b824f000a 0x1b4c11e829b0466 0x10ea06dc68501b6)) (q (w 0x93c06d836d14da 0x1a14434823d0af6 0xa5422f8a8a81b7 0x30c274868e8467) (w 0x2c241df424f8d0a 0x1a1411e84e7049e 0xf40dd424f90d2 0x8f406d824f0d2a))) (q (q (w 0x10d431b41bb8d0a 0x13342408b090caa 0x16cc021858708be 0x1a1411e80db10d2) (w 0x8f42498868849f 0x1d74127437d8d0a 0x93e342823d06fa 0x1de437982bd14d1)) (q (w 0x12ec352835f0ffa 0x1af40ef879c857b 0x17a432a84470976 0x6ec43485b3057a) (w 0x8f406d803d0d1e 0x93c1df85870d0a 0x1a1411e88690d42 0x31cc249836c83bf)))) (q (q (q (w 0xddc0b888290da6 0x2ca4359861b0d6e 0x14745db806d0d62 0x1a3c25d81bb10d2) (w 0x77c34a80db007a 0xefa06dc685047a 0x77c34a80db10c6 0x158206dc68510d2)) (q (w 0x29120ddc56504d6 0x1fdc65941df896a 0x9ae316806c849f 0xaf6240858d0cf5) (w 0x22b21b6cccb104d 0x2ac55e437d8172 0xc9c0a18013056a 0x23c56840ab865e))) (q (q (w 0x26bc47b408f838a 0xefe46088fd11f2 0x17fc00783530935 0xcdc67785eb128a) (w 0x229c45e88c9118e 0xf6c0d78635118a 0x1efc4b280210ab2 0x1bbc4b087a50e36)) (q (w 0xefc6b789930de6 0xbac03680c3130a 0x120433d85870cfe 0x1a341d8400f857a) (w 0x1bbc4c989650fd2 0x151c1e284b10736 0x11641cb833106ce 0x80600982010656))))) (q (q (q (q (w 0x80402d818910d9 0x2ac14c81011b72 0x2cc00740ab8086 0x30c6b785df0156) (w 0x9e430e850f0bd2 0x5e4313827704e6 0x12044cf867f130a 0x1ac435988050c56)) (q (w 0x43c06486e4801f 0x6bc36a88c1114e 0x1bd44b0855901fa 0x204a055c6ef12be) (w 0x2ac2d986990696 0x1ccc1ed8bff0856 0x29f44c987210e82 0x18c403680b30dde))) (q (q (w 0x26144cf82eb001e 0x201413c80c30cfe 0x12040bc86b10d66 0xcdc193806c801f) (w 0xa6c46c40ab8662 0x2ce3d486f30942 0xa2c09184bb11a5 0x2ac05987ef0d1a)) (q (w 0x19c41c580ff1ade 0x30c0bc800f0cce 0x18ac13b861d0902 0x1ac435988050c4e) (w 0x2ce2608a66801f 0x3263f283b713ed 0x7fa087c9cb03e9 0x19c44cf4179866e)))) (q (q (q (w 0x5e338801683ff 0x2452100c7d51225 0x9ce49186cd0b02 0x7d43f787a91435) (w 0xaf62f486b08517 0x1b3448a432b9246 0xd4e3b084908697 0x238448e8d3b1245)) (q (w 0x17a4358827286cf 0x9cc2c08dc084e7 0x23e42f688f684e7 0x21c425888248717) (w 0x1bb446c84fb05ae 0x31ac4d489d5060e 0x17b46e086a104e6 0xe5e0d1838b0ce2))) (q (q (w 0x2b2a1d8c39b16c5 0x2b74292863b1646 0x35bc54d43b789e2 0x9741db879d1396) (w 0x14742f683971236 0x231a12ec6a10dda 0x17b412e89030eba 0x9742408902876f)) (q (w 0x1cdc1d7425d8bda 0x236434381af0fde 0x97434182fb1ade 0x1bb41cb891b04e6) (w 0x97635083b70bda 0x141b082f3118d 0x23dc056806d1ade 0x246c05c825d0976))))))) (q (q (q (q (q (q (w 0x17b435086ed072e 0x9721dbc48704bb 0x29b448143bf860e 0x35bc2b8839b0d96) (w 0xedc1df86810cc6 0x246c6e082730bd2 0x97612e85ed072e 0x29a43ba8a1d102d)) (q (w 0x2b44ec838b018a 0xbec12e82830172 0x35bc002878c872f 0x1a141cb8de30732) (w 0xe5e12e82830172 0x5e41aa87371045 0x1a1403683991b0e 0xa0c177829b0172))) (q (q (w 0x2b416f838a82f3 0xe5c46d829b02f2 0x97414180b9122e 0x248413989aa82f3) (w 0x23aa1cbc25d02f2 0x31ac1758bd9040a 0x13ec23c878b0e92 0xe2c1cb88db019e)) (q (w 0xa0c0bc89210346 0x5e61398dc104ba 0xaf41a542058656 0x238212ec20502f2) (w 0xc23a42dd85ba 0x1fbc15382a51442 0x13a43ad81df0f2e 0x30c1438a30854b)))) (q (q (q (w 0x15c4494829b0736 0xa9e331867110f2 0x31cc252804f1171 0x974153860b11be) (w 0xa1c0bc85e904e6 0x34ec467404f9236 0x5e448e88e1046e 0x17a402786b1040a)) (q (w 0x30c0d18928809f 0x9cc4d589288347 0x1ac40bc81a3009e 0x17a4426404f8bd2) (w 0xcae14d81de854f 0x23821a5c6b111fd 0x17a41a5832b0d62 0x36ca195c04f02f2))) (q (q (w 0x5e419580c3015a 0x24c099801e8657 0x17a41a58baf0922 0x2f3a00fc8a310e6) (w 0xe6c1d38477023a 0xbec29084470eaa 0xb8c1d2800a8697 0xe9c08e8da105c2)) (q (w 0xe2e17d875508fe 0x4e40bd80e702d1 0x1c5c1c584470a56 0x2b41a584f30dc6) (w 0x1e841c7846b003e 0x1ea43bc8a210ec2 0x1fbc3f487f30f02 0x21cc45182430cea))))) (q (q (q (q (w 0x17a42f885ef0d62 0x1ac448e401f8d0a 0xa9c2f4832b003e 0x5e4102825d009e) (w 0x7c35883f2803f 0x7e02785e910d2 0x23fa09cc2bd07e5 0x4e42af82a5000a)) (q (w 0x4b44708d8f107a 0x5e412e804f003e 0x19c4280401f857a 0x7c007825d1252) (w 0x28d4470404f82f2 0x7c007817904e6 0xa6c3ae83808273 0x5e400f800f0272))) (q (q (w 0x23fc0568d2e803f 0x16dc34286870976 0x238209cc91d1246 0x233c34182fb0246) (w 0x1f7a0b4c75d0902 0x163446783670ce2 0x5ec2da816882f7 0x4e4494891d1246)) (q (w 0x5a61c288ba8273 0x5ee3d689b914e2 0x24744918a790345 0x24a20d1c1391216) (w 0x816485892314f2 0x8dc467817b1605 0x242c13d891d1246 0x247409c81a3040a)))) (q (q (q (w 0x4e462f87ee8273 0x1ba0bdc91d1246 0x352c3d5838f088e 0x23fc5de88bb090e) (w 0x1e843f78779000a 0x242c49481390fe6 0x233a037c17b119e 0x233a0bdcb030eba)) (q (w 0x5ec49141a39606 0x4e43f787a9123a 0x8dc0d1406f80de 0x4e43f787a900de) (w 0x191a037c923123a 0x32a416e4139849e 0xbb40e280dd00da 0x1ba0bdc8cf11c2))) (q (q (w 0x24a42178671171e 0x5c037417b82f6 0x355c4944017885e 0x1ee41cd87308347) (w 0x5ec18680170346 0x10c47088cf0abe 0x260c60440179176 0x10c06383a7079a)) (q (w 0x117c249898f0572 0x173a063c5810902 0xebc25d873b1372 0x29b40d788ff1176) (w 0x2c7449488cf015a 0x5ee47084810b02 0xd4450e81ad0a09 0x1ccc06784bb02ce)))))) (q (q (q (q (q (w 0x22ec01286430e06 0x1b45368337131a 0x23840bd829b05da 0x24a428e88a310e6) (w 0x6bc2408581163a 0x12042c080f1119e 0x29b40788016804b 0x5e01289150902)) (q (w 0x233c49482810345 0x5ee4708923004a 0x6244ec816f13e5 0xcc419b837100da) (w 0xf447f84bb0d1a 0x17044af82fb0fe2 0x188c49480a902f6 0x161c0378923004a))) (q (q (w 0x6144364017802e 0x2a62a988e0804b 0x2de0368337016d 0x23fa0bdc1fd0fdd) (w 0x212403680ad01d2 0xbcc00b890b1252 0xe2074c923119e 0x5c074812b1356)) (q (w 0x22ec1798581035e 0x2344ec4039919e 0x287447f82fb011b 0xa6c3ba80ad11c2) (w 0x24a405981ab01ba 0x22ec1798039085e 0x233c0d780171216 0x24a41218ac08073)))) (q (q (q (w 0xe424983851246 0xe646781af002e 0x1c84383815b107d 0xe844c38a1d12be) (w 0x1de41ca83930276 0x287c3ba877b0efe 0x2ef424b8baf0542 0x22ec17980b30172)) (q (w 0x9ec47f81af0926 0x228c48a890b007a 0x7d2059c873107a 0x2cc49140e982f6) (w 0xf447f81af01d2 0xe140a440b39216 0x2cc494890b04f6 0x233c01c803d002e))) (q (q (w 0x3a43ed80dc81d3 0x2cc494842f00de 0x1be46780170072 0x24a403782f302d1) (w 0xe400b88cf0166 0x14843e88474802f 0x236a01cc469071e 0x1be14188f904e2)) (q (w 0x1ed4059c60b129d 0xf62060cbaf0182 0x1d9c40583f50726 0xf242fc815f1266) (w 0x1fa44d686a50d52 0x3a624885c10d0e 0x5e46b78aef0871 0x56e24380388293))))) (q (q (q (q (w 0x184c2d5821f1735 0x230404b88e282d3 0x36846f582e2812f 0x1a5c4a5869a82f3) (w 0x1124275852082f7 0x7f609283288347 0x22ec05c82ef016d 0x10bc49480ad01ba)) (q (w 0x58423740b78186 0x1c244a383f90806 0x228a06ec6d70db2 0xbbc453416183da) (w 0x14da102c76f117a 0xa5c64d807b00ee 0x18941bb421f86e6 0x19520a6c6b1029a))) (q (q (w 0x20d449a424f88be 0x234478425d90d6 0xf445288ff0152 0x23650e8017060a) (w 0x238417280b7175d 0x369400b89d50c02 0x1de44dc87ef011a 0x22ec48581ab0eea)) (q (w 0x8dc1218929090e 0x163400b408d802e 0x23429a80168153 0x5e00b875d0152) (w 0x223a046c28f00bd 0x1492054c1850a76 0x2d8c47e40b7973a 0x9c62c0889a8487)))) (q (q (q (w 0x514333832903dd 0x26ec02f8b870d3a 0x16a432a8523080e 0x152430685d10b56) (w 0x9ce0de84dc83df 0x21fc43b829b10f9 0xbac183888b110e 0x31ac311812b1356)) (q (w 0x137213dc2711136 0x2040f9428184e2 0x19da141c1af010a 0x25e42d58b71023e) (w 0x1c7453f8883065a 0x152414081bd0506 0x1c72140c2710c1a 0x404141888314fe))) (q (q (w 0x13744bc8389037a 0x2522152c271089a 0x1c7453f88830686 0xa9c1398282854f) (w 0x9c42a482a50502 0x2a0c44342738c1a 0x1c744e5889b015a 0xcc426e81bd0506)) (q (w 0xc7c138827b113e 0x9cc125827109ba 0xa065ba816e8497 0x226c05682fb13b2) (w 0x1c7453f888313e6 0x9c426e81bd0506 0x1374015819b03ca 0x9cc138854903d6)))))))) (q (q (q (q (q (q (w 0x167c43f424b8496 0x220c17582ed037a 0x1c7c53f8c4903e6 0x21404087cd0f96) (w 0x225c2e08649035e 0x227c04280870496 0x16d432241f384f6 0x7c04280870497)) (q (w 0x11403083c10c72 0x11c032804900c6 0x220c056888684e3 0x1c043bb8a7f14d2) (w 0x29b443b80b901e6 0x3ce2bd80810106 0x9ce2608aeb0c1d 0x21dc13980f91115))) (q (q (w 0x317c3e640f985e6 0x225c00f864504f7 0x3e4042808701e6 0x1840f983c10b72) (w 0x1940248063008a 0x9cc44540f3808e 0x1841e085b901e6 0x1940248063008a)) (q (w 0x9c2079c1f3008e 0x11403083c104f6 0x11c032804900c6 0x227c217889703e6) (w 0x92a079c89b01e6 0x227c2178897003e 0x1c7c4f687cd14c6 0x21404380d70e3a)))) (q (q (q (w 0x18c02280610782 0x35e02380650092 0x124c43b82f3069d 0x20c01e88870976) (w 0x1f2a07cc0f30102 0x21c2e08649021e 0x222c350872d010a 0x26240b080f9112e)) (q (w 0x194022804901e6 0x225c0308063008e 0x3c0b0410f81f2 0x1240798989021e) (w 0x18c0238065008a 0x3e607c889700c2 0x4e2087c03d110d 0x2162f98085010e))) (q (q (w 0xbac0d78b8f01ad 0x3e444f86710cfe 0x16cc5bf40d78902 0x7ac3168ae71106) (w 0x17cc62687cd0f52 0x3e444f842f112e 0x11402480f31312 0x184031804700ca)) (q (w 0x21c259852a81e7 0x31343e987a10106 0x35c445842f112e 0x3e444f80f30e5a) (w 0x35e07988a3057a 0x20404184b3069d 0x35e06b889a8103 0x139c35984f11145))))) (q (q (q (q (w 0x1c6038805e81e7 0x26ea07cc3031835 0x4e611983bb0bb6 0x20207cc29501f1) (w 0x4dc131887f05de 0x228c007888b0e5a 0x20644d80d710f6 0x35c43d83051135)) (q (w 0x21ec44d858318d6 0x2ee43d5416181ae 0xb5c43b8a6d1116 0x226c2c180870976) (w 0x227c04080d710f6 0x222a0f9c29b02c2 0x1c0c519887714da 0x29fc19b83550ff6))) (q (q (w 0x7cc44380ad1106 0x35c43d889b0b06 0x2060b0889f0102 0x226c040813710fd) (w 0x21fa040c0d710f6 0x1d7443d41379476 0x4da0b0c89b01ae 0x58444580f30a52)) (q (w 0x35c43d8083010e 0x35c131889b0ce2 0x2040428988826f 0x11c03280450092) (w 0x11644b806100c6 0x228a023c0d704c5 0x11c44d800f05ae 0x21fc17f86828093)))) (q (q (q (w 0x226c06b887b0092 0x21ec2c480448093 0x228c024889b01ae 0x227c25d889b001e) (w 0x11644d8481026e 0x12d429384210f3d 0x21c022888b01e6 0x11c09b889f0106)) (q (w 0x11644d8081021e 0x16aa023c4c9177d 0x5aa024c7e70d4e 0x234c05c806189f6) (w 0xcec08a40639152 0x1c35240658d16 0x20603683111276 0xecc32e4083815a))) (q (q (w 0x183440a844d052a 0xdf2042c3050b06 0x1d842aa8087891e 0x1fbc3f487e10ef2) (w 0xcc424e868b00c6 0x4845d7860b0652 0x16ac1e7831f015a 0x180433380170b52)) (q (w 0x19c455d83e50146 0x7541d3839b0eba 0x35e2c185490ae6 0x127403186cb0fc1) (w 0x182c09083290662 0x16c461c831f175e 0x16cc3b585e7081a 0x124108828f01ae)))))) (q (q (q (q (w 0x199400b857303aa 0x28c30083050cce 0x2142c183e50a92 0xe6c3ae86711576) (w 0x182c0944049874e 0x16843b58c39175e 0x21a031c5e90b66 0x1a943fd80b30f12)) (q (w 0xf3c0418baf0c16 0x3ac0cc80630b5e 0x17a42b7820f041a 0x199400b83b90092) (w 0x152405186010cce 0x1d7455d808507ca 0xc143418b510ce2 0x7d43e440498b06))) (q (q (w 0x1de44e5837d12ce 0x1a943fe87fb0166 0x2b45d7860b00fa 0x1242b885e90102) (w 0x5c2a4858316a2 0x1d7455d80850c02 0x2fb42d640498ce2 0x10bc47d40638c16)) (q (w 0x15f40f7408191f2 0x21e2c58ce48107 0x8fc09e846701b9 0x1b3c16282c9007e) (w 0x1ccc56d81b903e2 0x1bdc395871d0e82 0x1bd453e89931372 0xa6c17681af0246)))) (q (q (w 0xfe02281c509f6 0x11e418b81630865 0x31545f380b50476 0xcd453282cb0386) (w 0x1ecc27d803f0ab2 0x2043d287330f06 0xa44c98a7f0ea2 0x20d431c86850de6)) (q (w 0x23b40d7855f053a 0xcc42c88045085e 0x2fdc4dd834507e2 0xd14476829d035e) (w 0xfe2178053124e 0xfc465858b198d 0x10bc22d80831222 0x1fc9bb0ba2)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,0xcc04b0238088024004),(2,0x7c83a81b60a9),(3,0x7002d80be036),(4,0xec075839c1760af),(5,13825851550),(6,0x6e033817808c026),(7,17114800353),(8,0xda05d028c13809b),(9,0xda061827813809b),(11,17047691390),(12,0x7c83c41b00a9),(13,0x8c0260070005),(15,0x7c83c01d406f),(17,0x7c83c41c20b8),(18,0xe106602ec16009f),(19,0x1e20eb071036c19e09c),(20,15436832954),(21,0xe8073838815e0ab),(26,0x7883b81c20a9),(27,0xc205b828813e097),(28,0xb005582a80e806c01840bc05c),(29,0xaa81fc0fa06102e00dc030006),(30,16711991515),(31,0x7e83c41d60bd),(33,11275534473),(34,17),(35,22818037837),(36,0xf907a83ac1ce0a9),(37,0xb70598278130097),(38,0x7c83981c00db),(39,0xf907803a80f806f),(40,10940022933),(41,17114734827),(42,0x6c01e00ec070029),(43,0x1fa0f4075837017809c),(47,13691617436),(48,0x7f03e816c08c014),(49,0x6842a80fc070036816c098),(50,0x5f02c015603e81c40c205e02e0070030004),(52,0x3f013807e0360170078020006),(53,0x1fa0f005d82e016e0b2),(54,16711630906),(55,0x3e41e00da05b01fc0fa070),(56,0x1980c205d82b014409b),(57,0xf807801fc0de06b),(58,0xe006d02d80ba036),(62,0x3f01e00e005b02600e005e),(63,0x1dc0ec07583881760a3),(64,0x7e83680e005a),(65,0x7e83c41d60e7),(66,0xf907883ac1ce0a9),(67,0x7883b81d80a9),(68,0x3e81c40ce03a01b80a4020006),(69,0xfe071033817807c026),(70,0x6602c415209c),(71,0x1b80ce03801b80c8052016),(72,0xbe01f40d805b),(75,0x1e00da05d02a00fe05a),(78,28253585433),(79,25502392349),(80,0xff07603ac1ce0ca),(81,0x1d60e8073838815c09e),(82,0x6102cc144097),(83,0x7f038015003b),(84,0x3c41d80eb07083741600a1),(85,0xf905902a80fa03d),(86,16711901371),(88,0x3f41d60e606d834819a0bc),(89,0x17f07e03801b4014),(91,0x5802a00700308170098020),(94,0xc20510274132095),(95,0x7c83c0132070),(96,0xfe07e03c01cc0e006d01fc0e2014),(97,2089179),(99,0xf9078839c1c20a8),(100,0x7f038819c0b6026),(101,0x156030816c06e019),(102,56631157612594),(104,0x3b81d00e7071036c1a60a9),(108,16711999641),(109,15704498285),(111,89620802109591),(112,0x6182d8130097),(113,0x7883b01ce0cf),(114,0x3601700b60500278132088),(116,0x5680fe07d03881a80bc05c02d812c020006),(118,2973746),(119,0x7c83d01d0099),(120,0x7c83a01b00b7),(122,0xab01840b6046),(123,0x5980fe067027010806602900f004000c004),(124,0x7882a414c099),(125,0x1d60e8073838815209e),(126,0x450128054020006),(127,0xff07c83d41cc07c),(128,13020651699),(130,0x3a41a20b80500264128088),(132,0xfd07a017806e019),(137,0x9b00f806e019),(139,0xc2051027c13a09b),(142,13020618931),(144,0xc205d828813e09b),(145,7248207913),(147,0xdb06102ec14409b),(149,16980582619),(150,15503646889),(151,0x1fe0e907382e016e099),(152,0xab01fc0c2016),(156,0x7e83c41c20a9),(157,0x1a403e81840bc01d),(159,0xb301c40ce04e026010805801e00e0048020004),(160,0x6602ec15409a),(163,0x13a03e80f807601a),(164,0xfc07c83c01d40e003f81f40bc05c),(166,0xff07c83ac1cc0e006f82dc15c0a8),(168,0xad01780b805b026011405802200a8048020006),(172,0x2fc12003f8084038018),(173,0x1600ab05501f20e804c81840bc05c),(178,0x5f826c07f01c00dc06401f),(180,0x3c41d80eb071036c15e09c),(181,0x7d02f016c08c014),(183,0x6d0270136097),(188,0x1ce0ce05c02dc164099),(189,0xfd07a03ac1b80bb),(190,0xff07c836016e099),(191,0xf106602f017009f),(193,0xe106f037013e099),(198,0xe00508278138098),(200,1523770),(201,0x7f038819c0c205b),(203,0x3a01cc0b605802b8152099),(206,0x5e02ec14e0a3),(207,0x5e82cc15c0ab),(208,0xf1074034015a0a0),(209,0x2c007103081700b604f),(211,0x6800fe07003380e006e03201600a4048006),(212,0xfd07883a019a0b0),(213,0xaa01f40c2019),(214,22951878678),(217,0x5f81c00ba05b01fc0c005e),(218,0x1e00e8070032c18c088),(219,0xe106e83441780b0),(221,0xb3019c08c02f),(223,0x166037019c052023),(224,0xaa01f40c2044),(225,0x16603f819c05e029),(227,0x7c83d01e20b7),(228,0x166037019c06e023),(229,0x166038819c06e02f),(230,0x24c03601700a004e022),(231,0xf107703b01ce0a9),(232,0xfd07c83b41ba0bb),(235,0xe106f03701a009d),(236,0x1d00e705c02bc152088),(238,0x7801c00c205f),(239,0x7d03601840b6032),(242,0xb605702a014e0a2),(243,0xe605702a014e0a2),(244,0x1700a9050026412c015),(246,69827377897575),(250,0x17c03e81c40c205b),(251,7248166953),(252,0x7e03801ba0ad),(253,0x6d02600f404201e00e0060020004),(254,0xdb05e02ec16409f),(255,0x7e83e41b00b7),(256,0x1fc0fc07803980f806f),(257,0xab018406e01f),(258,0x5b02a0130039),(260,0x7683741780b8),(261,0xce82f01760b203f81840b805b),(271,0x3fc1e00e005e02b01500a0),(272,0x3d01d60e706d83481840b7),(273,0x3b01d60bc05802b41520a3),(275,0x1d40bb05902b814409a),(276,0x1fa0e005d82c815e0a9),(281,0x7883b01c20a9),(283,16980582569),(286,0x7e03e01d406d),(288,23891779661),(289,0x2ac0fc06d01fc0f8046),(290,0x6700d803c01800b4054024),(292,0x1d80eb07103281740a5),(294,0x7e83e41760a8),(295,0xf107703b01d00e1),(297,0x1e20e80738338152099),(302,0x7c013808402e0110078024010),(303,0x1fe0f106702ec16e09e),(304,3416099),(307,0xf007502d80da036),(308,0x17e0b301fc0ce02f),(309,0xf907802e815007f),(320,0x6d02e0136097),(322,0xea05882b81560a2),(323,0xfc07003680f805f),(324,0xd281b0088015),(325,0xfa07103581840b6029),(328,0xf1076034015a0a9),(331,0xf005882b81580a8),(343,0xeb05d82dc15e09a),(344,0xc205d82dc14c096),(346,0xda051827813809b),(347,0x26c07f01d80e006e019),(348,0xf907403841a00c6),(351,0xbc05802a413e099),(363,0x7f02e016c06e019),(364,0x1fe0f0075039813e09b),(365,0x26c067027010807c03801b80c8020004),(367,68725584052244),(376,0xfe05e01d80dc052019),(378,25502392365),(382,0x1f20e807303841a00ce),(384,0x3fc1e20ec07083601a0099),(388,0x2f80e005d01f40d8060),(399,0x5d02b01560a7),(400,0x5fc0fe07d0338184020004),(401,16711901242),(402,0x1fc0fc0780398130018),(409,0x9a00e0048013),(412,0x11801c006402c008),(415,0x1840bc03a01b8064020004),(419,17114685665),(420,0x3fc1fa0f007503981760b7),(425,0x19d02f01700b601a),(431,0xfe07d03701780b803c),(432,0x7d03600ec070014),(433,0x7883841bc099),(438,17114652897),(442,0x7082dc160099),(443,0x70037c19c097),(445,0xab017808a043),(449,0xbf05580fe01f),(450,16980582553),(451,17114595486),(456,8523669583),(465,0x6740dc06c03581780b805b01d804000c004),(469,0x7082a4132096),(470,0x17e03f81ac0ce061),(471,0x9a00dc048019),(472,0xab031c0fe05b),(474,0x7003680fa05d),(484,0xbf01fc0bc02f),(489,0xd605b02580b805801e00e004000c004),(495,0x3c41d80e8073834016009e),(499,0xcf065830c1580ab),(502,0x3b81d60e206d03381840aa),(510,0x13401e00c8048019),(511,0xf804c0178076037),(512,0x7302d81560a7),(514,0x16007403181880a104401840bc05c),(519,0xf507703ac1760af),(528,0xd281840b6019),(529,0x7c82ec16e096),(530,22817767443),(533,0x9b02d8070007),(534,0x1fa0ee07583881760ad),(535,16980582641),(536,0x7803801a20cb),(537,0x2700d805c01e00c005c024010),(539,0x15701c00dc04c016),(542,27985420379),(546,0xab019c0c204f),(549,0xf907003741760a9),(550,0xf107583a01ce0c6),(551,0xe105e02c0152099),(560,0x7f03c41d80ea07403981600ae),(568,0x154036817004a014),(574,0x17c03e8170066015),(578,0xf005882b81560a8),(580,51681006379033),(585,16712081561),(587,6174572580),(593,0x7e03c01d60e006e836c1860ba),(597,0x2ac0e605b02600cc05e),(603,0x2b406102f016c07601d),(607,96768365944985),(610,0x2fc16003f81f40c204c01700b003c01c00c004000c004),(611,0xbe01f40e204d),(622,0xf107583a01ce0a6),(624,23891632173),(626,6174498841),(631,0x1fc0fc078039816c036),(635,8389484589),(636,0xab019c0b604f),(640,0x7c83d01ce0e1),(644,69825297080375),(646,17114603697),(648,0x16a05581b80d806b),(649,15906218144),(650,0x7f03801be0da),(651,0x70037c19c09e),(655,0xbc05c02b41520a0),(657,0x1e20ee07583a01c40ad),(662,0x16a03f81c40d604a),(663,51681073487897),(671,0x7e83301700a0),(682,0x2a80fc07003680c2014),(691,0xf107083781b80a0),(692,0x2c806c00e0048020006),(693,0xaa0110066025),(700,0x1d00e70678334188088),(711,0xf007783a81cc09f),(719,0x5d82e016e0a6),(723,0x1e00e604c01fc0fa018),(726,0x15405b02600b8036),(738,23891681325),(739,0x2cc0f807803a81cc026),(740,68726725247031),(746,0x1fa0f4070036817809c),(751,0x7e03c01da0ea),(752,0x71035819c08c032),(762,0x5581fc0f007002d8130070),(763,0xca06303101860b3),(767,0x2d406c035819c0b604f),(768,0x7a839c16e0a9),(771,0x7883bc1ce09e),(773,0x7e03801b405d),(776,0x7883bc1d609e),(790,0x7802a00fe03b),(791,0x1e20ee07583a01c20cd),(792,0x7e83e41e80bb),(794,0x7e02a00f8025),(805,0x5b82a414c096),(816,3538994),(822,0x73834c16e0a9),(828,0x71035819c08c03b),(841,68726725287991),(855,14698569890),(861,0x30a042011004800c004),(863,0x312042011004800c004),(865,0x31a042011004800c004),(866,0x322042011004800c004),(867,0x32204c0160070020004),(868,0x17e03f81c406e02f),(869,0x7f03e81b00c2046),(872,0x5b82c814c039),(878,0x30804c0160070020004),(879,0xd281f40e2029),(883,0x30a04e0170078020006),(885,0x31804e0170078020006),(887,3473458),(888,0xaa01f40c2005),(889,3448882),(890,3506226),(891,3514711),(892,0x1fc0fc06d01f00c205f),(893,6308642838),(894,0x17a07f03e81b80bc05c),(898,0x7d0360170076032),(899,3547417),(901,3219739),(904,0x160030817007e01f),(905,25569230873),(908,3252519),(914,3186987),(915,3219755),(917,3514715),(922,3416373),(923,3449141),(924,0xfc06d01fc0f805f),(926,3547445),(929,0xfa06c02f01700b604a),(930,0x2ce03e01c00dc064026),(931,0xe106f03601a0099),(932,3547447),(934,3383611),(935,0x6f83601700b6050026412e088),(937,3547451),(938,0x1f20e706803181880a8),(939,0xad02f01760b203f81840b805b),(940,0x7f81c00d405a),(941,0x17c03e81b00c205b),(942,16711950505),(943,69826371084310),(944,3383643),(945,0x7c83c41c20b7),(946,3187019),(947,3219787),(949,0xfc07803b41ba0ac),(950,0x7002e80c0033),(951,0x5b0260072029),(953,0x7703ac1760a3),(955,3416405),(956,3449173),(958,2793522),(962,0x7f035819c0bc016),(964,3416411),(967,0x7c02d8076033),(969,0x34a18d02e00dc00c004),(970,0x1fc0fc07803981c0060),(976,3514721),(977,0x3a01ce0e206302d81500a2),(979,0x34217e03f81780b805b0210054020006),(980,3449189),(981,0xb001840b6050),(984,0x1fc0dc06701f00e006e029),(989,3383659),(990,3416427),(992,3481963),(993,7248240676),(994,0xeb05e02ec14609a),(995,0x7d036017007803b),(996,0x15407e02600f805c),(999,0x5d82dc152096),(1003,0x6e03380dc064029),(1004,68726725238804),(1006,0x1b409802f01700b4037),(1008,0x1c009803001780b8037),(1009,0x7e83bc1d60df05e02ec13e09a),(1013,0xea05702b01560a7),(1014,0x2fc0eb05d828c0fe05e),(1018,0xab01840b6016),(1020,0x13403e80ec070029),(1023,0xec075838819e0aa),(1026,0x7f83841be0ae),(1027,0x7783801be09e),(1028,0x1e00ef07503981c00df),(1029,68727060791364),(1030,0x9a00e0046014),(1031,0xff07803a81cc0e0),(1035,0xab01fc0b6016),(1036,0xfd07c02ec134036),(1037,0x2ac0fe07e01f00c2016),(1039,0x7083701a0099),(1042,0x7e83e41b80bb),(1043,17114603694),(1044,0x3e41cc0bb05b82b8134096),(1045,0x7382ec16e0a9),(1046,0x1fa0f107083741700a0),(1049,0x1640aa04d00980380148050020006),(1051,0x6702f00f8070037019004000c004),(1053,0x7582ec14609a),(1055,0x5982c8128033813809804201c00a403c01c009004000c004),(1056,0x1d40b604c01a80bc03c),(1058,0x7883841b8099),(1060,0x7d03880ec070029),(1063,0x7f83801be09e),(1064,0x7f03881ac0c2029),(1073,17114734817),(1074,0x17e03f8178076037),(1082,0x2d407103601ac0ce04a),(1084,0x7a82d80f8036),(1090,0xfe07783a81cc09f),(1094,0xe806c034008e045),(1096,0xfd07883801b40ad),(1097,0x39819c0b805b82b8150099),(1100,0x5b82bc152096),(1102,0xfc07803b41c00dd),(1104,0x7e83841ba0bd),(1106,3506235),(1173,0x1fe0e807382dc152099),(1174,0x7f83bc1d609e),(1176,68726725247001),(1177,0x31004e0170078020006),(1181,0x17e03f81b8076037),(1182,0x7e83b41d609c),(1186,0x16603881ac0ce026),(1187,0x31204c0160070020004),(1193,0xf4075839c1a40b2),(1194,68725651234841),(1196,51683221094468),(1199,3481957),(1200,7248314418),(1201,0x7382dc1640a9),(1203,0x7002600c0015),(1204,0x338138084037013805c020004),(1207,0x7e83d019a0cb),(1208,0xfd06e02f01760aa),(1211,0x16a03e81b80d604a),(1214,0x16a03881b80d602a),(1216,0xfd07582ec1640ad),(1217,14832672962),(1219,3383655),(1221,0xce04601b80a4048014),(1222,0x13403e80ec070024),(1224,0x7182dc152096),(1225,3383346),(1227,2801671),(1229,0x3421890388184020004),(1231,0x7c83d01b00b7),(1232,0x7c839c170099),(1233,0x13805c02100f0070030006),(1235,68726724984868),(1236,0x7c83d01d00b7),(1237,0x7e83e41d00b7),(1238,3383679),(1242,22885007428),(1244,3514709),(1245,16980213949),(1247,0x67027010805202700f0048020004),(1250,60480052191273),(1251,0x165037019c06e029),(1252,2785285),(1253,3416445),(1254,17114734823),(1256,0xbf01fc0a204f),(1257,0x7c83d01e20a9),(1258,0x7c83d01ce0a9),(1259,0x7882f015e0a0),(1260,0x5d82e016e096),(1263,0x7e82ec16e09a),(1264,0xb201f40e2024),(1269,0x7e83c41da09c),(1270,3416421),(1271,0xbe01f40e203b),(1272,0xbf01fc0c203e),(1273,0x5e02ec16e09a),(1274,0x13a03e80f807602a),(1275,0x16603f81c40ce026),(1277,3383355),(1281,6308806711),(1282,0xfa05c01e00e0064024),(1283,51681744609335),(1285,0xbe01f40e205c),(1286,0x1dc0ec07582f01760aa),(1287,5),(1288,0x15a03081700b601a),(1289,0x1700b005582a414c088),(1291,0x7a82e016e096),(1292,0x2700fc0740360170078020006),(1293,0xb201f40d6029),(1294,3383639),(1295,51683221094420),(1296,3449175),(1297,68727060529188),(1298,69825498497086),(1299,17114685615),(1300,0xb281f40d8061),(1301,3137917),(1302,0xee07583a01ce0c6),(1303,0x7002a00fe03b),(1304,6308806706),(1305,0x17e03f8184076037),(1308,0x7882f01700a9),(1309,0x7c83d016e0a9),(1310,0x33811c05c02200f0048020004),(1312,0x3c01d80e0064014),(1313,0xff07883a019e0b0),(1314,68726725247026),(1317,0x7e83d01b809d),(1321,0xbc05d82e01640af),(1322,0xed07503841ba0ac),(1323,0x5b82c81520a6),(1328,0x2b406b02f01700b603b015804000c004),(1329,0xb201f40d6024),(1330,0x13401e00c8052019),(1331,0x5c01c00c8048019),(1332,0xaa01f40b6014),(1334,0x7c83a01c2099),(1336,22817767449),(1337,0x7f03881ac0bc032),(1342,3416114),(1343,3416123),(1345,0xbe01f40b603c),(1346,0x7c82ec16e0a6),(1350,0x7582f01760a3),(1352,15906611389),(1355,0xfd07883b81a00ad),(1357,0xbe01f40d8061),(1359,0x16603f81ac0ce026),(1361,0x16503e81b00b803c),(1364,0x17e03f81c40d6061),(1367,28253716516),(1369,0x16603f81ac0ce046),(1373,17114685671),(1382,0x6c01e00e0064029),(1383,56629546762262),(1384,0x166037019c06e029),(1386,0x17e03f81c40d605e),(1388,0x13401c00c8048019),(1389,0xab017806e019),(1390,0x16003f81840b8050),(1391,0xab025c0fe061),(1395,23891640361),(1398,0xfa06102f0170078020),(1403,0x1fc0e206e0360140076037),(1404,0xeb06f03701b60c3),(1405,2892119),(1406,22952468574),(1409,0xb201c40d6029),(1410,0x17c03e81c40d605c),(1412,0x7c83c41c20de),(1415,69826371108934),(1419,12483739699),(1420,0x17003e81c40dc050),(1422,0x7e83e41d00d8),(1428,17114734767),(1429,6174572594),(1430,0x1e00b604c01c00bc03c),(1431,0x5b82c813e099),(1432,0x7e83841ba0ac),(1435,0x7803b41d409d),(1436,0x7382dc146096),(1437,0x27407f01e00ec06e01a),(1438,0xab01fc03e019),(1440,0x2fc16003f81840b804f),(1441,0xf107703a01c20b0),(1444,0x700284136098),(1447,0x1700a9050026412c094),(1448,16711491737),(1449,0x7c83a0170099),(1451,0x7e83b01760b3),(1452,0x5d82c815a09a),(1453,0x7082f016009d),(1454,0x6f82e016009f),(1456,0x17c03e81c40d603c),(1459,0x17e03f818406e01f),(1462,0xed07502b81560a2),(1464,0x7883b41d609c),(1465,0xdf05e02ec16409f),(1468,0x1b00b80548280132094),(1469,0x7e83d01d60dc),(1471,0x7e83e41d80bb),(1472,0xf107603a019e0b0),(1474,0xbc05c02c013a099),(1476,0xbf01fc0b603e),(1479,0x7e83d01d60e1),(1484,0xf1077039c1c40c6),(1493,0xf807003680fa05d),(1495,0x7f03801b405f),(1496,4563738649),(1498,62129588027433),(1499,8389402683),(1502,0xaa01840b6019),(1504,22817808461),(1508,0x5e02e016c06401a),(1510,0xb604c02100ec05802200d804000c004),(1513,0xfe04e02600fc07602c00e004000c004),(1515,0x7f035819c0bc032),(1518,0x2cc07f035819c06e029),(1520,0x7f037017807c032),(1522,0xfe06e02f00ec06e032),(1524,0x7c83d01ce0b7),(1526,3416119),(1527,22817759309),(1529,0xfd07a03ac17809c),(1530,0x5c01e00e0064014),(1534,0x6f82f016009f),(1536,69826371108923),(1538,22817767453),(1539,22817808413),(1541,0x7c83d01ce099),(1544,0xee07603ac1ce0aa),(1545,30789681315860),(1546,2924594),(1547,0xde06e036c1a401b),(1551,0x1dc0e8073838816e0af),(1553,0xab0178036013),(1554,0xf807503980fe06f),(1555,0xf107603a01a00ad),(1562,0x5b82c815e0a9),(1569,0xbe01f40c203b),(1570,0x7883b81d00b003e81840bc05c),(1571,0xb201c409a029),(1576,0xf506f82e016e09f),(1577,22818824212),(1579,0x7e83b01b80bb),(1582,0x5940e206e03580fc07a03b),(1588,0xbc03e01c00dc064019),(1589,0x7e83e41d00b8),(1590,0x16005081840bc05b),(1591,16712106137),(1593,51683220971545),(1594,0x2280b004401c009004000c004),(1596,0x7c83a016e0b3),(1599,6174425113),(1600,0x7c83d01ce0b8),(1601,0x6140fe06f0358078020006),(1603,0x7c83601700b3),(1606,0x1fa0f107703b01d00e1),(1609,0x7083781b8099),(1615,17114603679),(1617,0xff07083741780b0),(1618,0x7e82ec1640aa),(1624,0x16a03f81c40d602a),(1625,0xbf01fc0dc05b),(1628,0x6e82ec15409d),(1639,0xfd07a03c41c20bb),(1644,0x1d00d00630310150098),(1650,0xf107703b01d00a9),(1652,0x1780bb05b02b81500a7),(1653,0xd0017806e019),(1654,0x3b01d60e206502e81580a2),(1655,0x3e01c00dc064019),(1660,0x1d00b805802b0152088),(1665,0x1fe0ce05b82c813c096),(1669,0x1f20f503e01c0050018),(1673,13691756731),(1679,0x1dc0e8073838816e09e),(1680,0x1a103e81b00c205b),(1683,0x7e83b01b80cc),(1693,62129588068393),(1696,0xfd07a03b01b80bb),(1709,0xfe07e03800f805f),(1722,0xfe07e03e01e00e6),(1728,0x2e007d03881b80d6030),(1736,0x1fc0fc07802e815007c),(1737,0xfe07c03c01740a8),(1749,2793531),(1751,0x7f03e01c005f),(1757,0x1d80eb07103281760ad),(1769,0xf805b01fc07e03b),(1774,0xec07583881940af),(1775,0x610288136097),(1782,0x1fe0e005c82dc14209c)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2195390 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c014c1fd0051 0x1a7426b802702d2 0xfc34c86670cc6 0xdca013c5d10106) (w 0x2a614988910152 0x35e2e8803f0d3a 0x229414d881911d9 0x123c3c8872b0de6)) (q (w 0x17c483814509da 0x9c04080d71662 0x1a742588639079e 0x174401f8053124e) (w 0x139445b4027885e 0x35e4ef8b2f11da 0x2f841aa832911d9 0x13b406b88dd0536))) (q (q (w 0x2cc402f8907028a 0x18e404080a90962 0x14c49386670d3a 0x9c2d486110bd2) (w 0x10bc01f86990cc6 0x16a430880290ba2 0x1a643338663004e 0x9e2e88083007e)) (q (w 0x445f080d71ba5 0x46476822f053a 0x1e441cd8a2101e9 0x41c0908491071a) (w 0x13b4008822d0652 0x377448385e90c22 0x105404085a90b5e 0x174058840b09b2)))) (q (q (q (w 0x12c4493802700b6 0x198c332866700a6 0x20c01f86990d3a 0x462e8842f0c72) (w 0x48408c83e100bd 0x20ca013c22d044a 0x12e44f687770e6a 0x11423a8a1f0f06)) (q (w 0xbc0198ace8053 0x28744cb40318062 0x14941fd81fa807f 0x1b2c0d58add0d16) (w 0xcc43784c10382 0x1e6c3f480671006 0x1dd4603887309e2 0xbac2154067808a))) (q (q (w 0x1d240338c6b1356 0x160401984750f16 0x21cc278803110be 0x364423403390b6) (w 0xcc0618857177a 0x1dd4018885f10b6 0x211c3b783388067 0x1204536884b01e2)) (q (w 0xbc37f80330eba 0xc442f8581005a 0x347a016c86b007e 0x3a2017cb2f0c0e) (w 0x1fa44d6876115aa 0x12ec2e087430d0e 0x11e2018c045005a 0xce27889f105aa))))) (q (q (q (q (w 0x3ea01fc26f0909 0x2372033c5850a92 0x20e49388ed0a12 0x298a054c78f11d9) (w 0x249448c823d1546 0x35e2418cd88163 0x3761c18afb0e21 0x2982074c04512d1)) (q (w 0x26fa075c02d008a 0x11436e40f3808a 0x3ee022894681eb 0x1b9a087c0450d8d) (w 0x1baa08ac045005a 0x24ca094c02d008a 0x1aea09bc02d008a 0xb4361413d805a))) (q (q (w 0x5a601686be82c3 0x268a0ccc02d0d89 0x11426241ab805a 0xb45e941b9805a) (w 0x11404441d5808a 0x11451e4089805a 0x114016883e83df 0xb4022883283e7)) (q (w 0xb402283a283f7 0x83e022832083fb 0x8be022802d106d 0x8ee01680451905) (w 0x8fe01680451799 0x1a6022802d00d1 0x92e022802d0ad1 0x3f6022802d01f9)))) (q (q (q (w 0x4fa131c02d0f25 0x114219413f808a 0x9c602282da84df 0x266a139c045067d) (w 0x11463a427b808a 0xb407b4283805a 0x1143d340f7808a 0xb401d42a5805a)) (q (w 0xb402281508077 0xb40228a1882a3 0x69e01681a6854f 0xaf6022802d07a5) (w 0xa2022c04504b9 0x4f407a4029805a 0x4f60cc870e805b 0x23720ccc7a10071))) (q (q (w 0xaf212ec8cb05da 0x30c47d42c9896e 0xb564838daf09d2 0x2462054c0a91325) (w 0x36c343407380e6 0x1ce00f807285b7 0x4da16ec5e91822 0x10dc06542e58ece)) (q (w 0xb941ec40cb819e 0x85c10a82bc85cb 0x4a438c81cc8623 0x232c18188b6839b) (w 0xc8646e812318fe 0xc8451382f7052d 0x23b414e837106e6 0x32e42d186b0852f)))))) (q (q (q (q (q (w 0x2fcc2ec814b052e 0x1a6c25886990b66 0x163c5fe86b4852f 0x232c4e38ae68643) (w 0x2374190818d0606 0x178c12885131bda 0x24442f585b3166e 0x82420c8919123e)) (q (w 0x144c29886b284a3 0x1752128c2511662 0xcae0618321966e 0x1a6c34c829704a1) (w 0x4342f882bc84a3 0x12dc07584910b36 0x1bbc39587c1091e 0x1a6215ec835114a))) (q (q (w 0x9441b682970656 0x82417b821e84a3 0xa5e2fb8100843f 0x23ec5bf81d11049) (w 0x3c217880e83a3 0x289c007814c8657 0x5cc0b88828829b 0x1ac42218b2904be)) (q (w 0x274c50588f884bf 0xcd653887790fde 0xcd447e830518d5 0x1c4c34543358b1a) (w 0xce619a867111fa 0x1a1c2e08a3911f1 0x2743f7830511fa 0xcd433883390662)))) (q (q (q (w 0x2745a888ac813b 0x2743ae860a813b 0x74404b409d846e 0x23e219ac09d085e) (w 0xcd447e81ed038e 0x71e00b8be911ea 0x6663bc8a210331 0x272c53e847d0aa9)) (q (w 0x31409887830eee 0x29c03682fb13b2 0x71c33888fd0c16 0x71e00b851d013a) (w 0x234c63984931159 0x14745d7860b038e 0x23e42e081228673 0x27446088fd0672))) (q (q (w 0x5c19a81c711a6 0xcd62fc8136838f 0x1d9410d800107ad 0x9fc20f80f50e4a) (w 0x360458c83f7067a 0x25f42968b0516c2 0x27b43dd87f10f96 0x2c0c27b87a512be)) (q (w 0x27446088210bda 0x74447e830d002e 0x9fe04e80c68003 0x2a7c46981bd1509) (w 0x5c13f88f517ba 0x23e450d87a5130e 0x23040e388f30002 0x23dc0e888fd013a))))) (q (q (q (q (w 0xac090800a8003 0x2ac19483a9074e 0x14042c086670f46 0x17040d789a7151a) (w 0x5c0f688f50a92 0x74447e88f90002 0x71c479809d1182 0x276414089f28057)) (q (w 0xae01580ab85f6 0x115c22e80250015 0x29f438e40258cb6 0xa6c0d781c503e2) (w 0x230405588d305da 0x15ec12741ed813a 0x9413e81ed11ea 0x9601581c711e6))) (q (q (w 0x23d41b9827d03d9 0x4308860d030a 0x7c60e388f30056 0x7c4012822b1419) (w 0x137447a40258002 0xdcc13e864f03da 0x6244eb809d19d2 0x23cc000802516e2)) (q (w 0x96055802b038e 0x174c22e85870cbd 0x1cd42e681a68057 0xa6c17682c5159a) (w 0xd9401141a7835e 0x71c47980010056 0x23e2000c0251a26 0x74447e80011446)))) (q (q (q (w 0xcc404e88c1035e 0x27404b4001804a 0x8e31c8001002e 0x5c0d3876311a5) (w 0x230447c81c711e6 0x20447e8337013a 0x6000806d0046 0x23cc000827f11e9)) (q (w 0x601188f9038e 0x23d42f48ad111a5 0x1acc4e686b104be 0x261c39e898d00da) (w 0x450d87a50f5e 0xbcc0d7842f11fa 0x2744608493115a 0x8e00086390eb2))) (q (q (w 0x2744608a291605 0x1704000800f11e6 0x9601188f711f2 0x23d40a6808911a5) (w 0x230418686b10c3e 0x1acc01188f9013a 0x5f2012c0250002 0x22b4469802b890e)) (q (w 0x1b4424895505da 0x23e404e88c1004a 0x3c342860b0046 0x4bc19540258002) (w 0xbb44568c6b11a6 0x6bc16283fd05d6 0x1cf40e8806d053a 0x230447b8b030f5e))))))) (q (q (q (q (q (q (w 0x274000802511fa 0x1a62040c02311f2 0x20419880898642 0x23f43388023001e) (w 0x1f72040c001004a 0x87c1b888d3060e 0x1a642ea85d90296 0x2dec2588023001e)) (q (w 0x139c01288fd0ce2 0x8e00080810d66 0x234c63983851159 0x26ec4b780a1029a) (w 0x12c427380231522 0x2740408b7b0d66 0x401288fd0ce2 0xea422a83ca8047))) (q (q (w 0x7e418f82dc804b 0x305c0a34081913a 0x25e3508baf09ce 0x27605a80bb0059) (w 0x2412050c14302dd 0x1c9c09b412f83ba 0x52e2518af8828f 0x1a845d78005014d)) (q (w 0x5f63508baf0646 0x3420d3ca2f00d9 0xd5449d80970bd2 0x1b453f87fb0a92) (w 0x1342c18017015a 0x25e27386b3175e 0x346024866d0441 0x25c2f480810ae5)))) (q (q (q (w 0x1d3406880071276 0x69c4f785830fd2 0x1342a486850296 0x1b453f87fb025e) (w 0x1acc00b8baf015a 0x214053408189ce 0x134056806d0102 0x13627386b3175e)) (q (w 0x5c040c4e70d65 0x89a026c04d02fa 0x3c407409780ee 0x3440a686b281a3) (w 0x16042c3858d01a3 0x182c63988b8825f 0x4bc46f800f090e 0x32c45c414b8186))) (q (q (w 0x52c33f82ed060e 0x24240618023050e 0x237c0e280ff001e 0x23342c08913025e) (w 0xddc17140cb8b1a 0x1ac433386290d66 0x31cc46f89a905f6 0x182c14380d91172)) (q (w 0x4be065800f0186 0x4bc07f80cb01dd 0x31cc4d488de81df 0x3bc45c82870c16) (w 0x3fc065800f0186 0x80404740cb825e 0x4b401e408f9226 0x17a4516804e81df))))) (q (q (q (q (w 0x486090832881ff 0x244c0e282e111bd 0xc1c46689a1190e 0x2c3a097c1bd090e) (w 0x15d42b9839b0bd2 0x24a42c08c0b0cc6 0x324489414b8196 0x1ce4000814b0193)) (q (w 0x4bc06589211252 0x32c06489288297 0x66440040c99242 0x5e40f2414d8ffa) (w 0x3fc3b9840f0752 0x53465985e9009e 0x199c484860b034e 0x3242c08c0b14da))) (q (q (w 0xc1c243812f0296 0x32c49487390002 0x120407888de809f 0x1a943af80b3019e) (w 0x32c49487390002 0xa41cd858101fe 0x4494873905e6 0x13c45c80b9119a)) (q (w 0xa6c04740b38196 0x7ea047c2f3019e 0x27b43bb8735188e 0xb8c06288170f06) (w 0x23c46f82fb190e 0xbcc05980c10902 0x233402788b90172 0x32c49480011242)))) (q (q (q (w 0x11ac1c982a4809f 0x28843bb87fd08d2 0x534352408f8f06 0xe6c45c80ff090e) (w 0x237c047824315b6 0x182c0c98913025a 0x13c2c6875d1212 0x24a449080010e72)) (q (w 0x3bc135404f8196 0x142446f40b3815a 0x32c4948d5b0166 0x30602780ad00da) (w 0x2b4065875d1b21 0x2aa027c0c1009e 0x29fc16688ef0662 0x31e417140c18e6a))) (q (q (w 0x326027858705fe 0x237c56d8d0b13a5 0x23c40d80c50192 0x402786391252) (w 0x32c48486f90c16 0x3da064c1eb007a 0x261c50e83a1167a 0x2e463f8775143e)) (q (w 0x124c41c88b90f92 0x233431a84970726 0x244c02789290192 0x32c48486f90c16) (w 0xe6c4c540c9807a 0xae4466863511be 0x22e405c801901e2 0x324249845f0902)))))) (q (q (q (q (q (w 0x6602785871226 0x31ca063c75d018d 0x180400288df0c16 0x124c45c89d3010a) (w 0x13c06580c71ab6 0xbc413940058032 0x3143c1881a810b 0x23bc05689d90182)) (q (w 0x237c17d8c13053a 0x233431a82f3010a 0x31c4848d5b000a 0x20e424988b90172) (w 0x32c02780191252 0x243c69d890c800b 0x1ab200cc8d7118a 0x2c0c3d289ad09f6))) (q (q (w 0x2e3c00f8001002e 0x19c4280803d001e 0x13ec00b404f885e 0x140401e800f0002) (w 0x22f414d8be10ce2 0x2e3c00f8017009e 0x12040078b1d0b1a 0x2362000c42f0ce2)) (q (w 0x5c00088c70f62 0xbac5c78019003e 0x3c58e858d0cfe 0x10bc33885010902) (w 0x71414d87448003 0x245c46488db17ba 0x2e3c00c80170002 0x2c742c6867f05d6)))) (q (q (q (w 0x19c42808481001e 0x31745664001885e 0x236413388bd15ce 0x1b458b835511b6) (w 0x2e3c00f8001049a 0x16340078017085e 0x120433f82eb163a 0x58439440018ce2)) (q (w 0x12040ff80008033 0x13fc09b401f800a 0xaac18981690d5a 0x26a417d8a16809f) (w 0x124c4578adb11aa 0x11e4060c0c50b0e 0x2b40368a7f0f06 0x30440b40c9809a))) (q (q (w 0x1dd44e68a1d002e 0x134249896714d2 0x108a060c0c90046 0x264c23c876d018a) (w 0x29c446a8775143a 0x124c02688af0fc2 0x306060803d076a 0x6cc3fd89cb0611)) (q (w 0x24142e0804d0166 0x3040618017015a 0x17042e488d48167 0x2cc1da80c1120a) (w 0x24c445740c981e2 0x2cc1da80c9090e 0x2ce06089050b82 0x1fbc4f082bb0d19))))) (q (q (q (q (w 0x1dec3bc899312be 0x22ba064c5c10eea 0x24140648a710056 0x48c46a402b8182) (w 0x230c48285c10056 0x30434287950b1a 0x2cc2c0803d076a 0x272c0fa85f48057)) (q (w 0x2ce3fe87fb1442 0x134432815b0b59 0x1e743c1858d0982 0x1fbc3bc8a7f0ff6) (w 0x1b401580171886 0x1fec3bc80628183 0x31142f486a50ffa 0x1a1426082950926))) (q (q (w 0x2b401184ed0b1a 0x18e01580170182 0x23c53e879d0071 0xb5c01d85a7090e) (w 0x130403184ef0536 0x8c276858d0d0a 0xac00b80c1015a 0x130434281488073)) (q (w 0x12433e40cb8056 0x163418280630196 0x304056802309da 0xe601c802b002e) (w 0x7942a4819b07d9 0x36c00484dd0c1a 0xea41d386cb0b66 0xcc0ef40498736)))) (q (q (q (w 0x1de451089ad0b5a 0x36c16d87ef0fd2 0x2b40118049089a 0x130424980a700da) (w 0x160401c802b002e 0x17a437e83268067 0x15c42ba82b30336 0x2fa024c5490f46)) (q (w 0x1fec05989cb03ea 0xcc0d380ad0046 0x18e01580170072 0x15cc1f6822b03c9) (w 0x18c35287ed0bd2 0x2b402483a9074e 0xcc0658549034e 0xac00b84c1009a))) (q (q (w 0xc92019c5810072 0x13bc14d84c118fe 0xc405f40498d0a 0xf401184ed0092) (w 0x10f43fd4049802e 0xca407080a480c7 0x17c005811902ea 0x2a3432a845b08aa)) (q (w 0x29634382db0b66 0x2d045b382630251 0x1de43d085ad1392 0x13b41e487ef0fe6) (w 0xdac0bf800a8167 0x1954052845b08aa 0x1a1c54185b30662 0x3114149828d0166)))))))) (q (q (q (q (q (q (q (w 0x1b403186a50bd2 0x13b42608493014e 0x1242c380170046 0xf428a802b0072) (w 0x4cc08840338066 0x2edc01540398126 0x57c21482a68093 0x1aa41e4848f0922)) (q (w 0xd7c3f489ad0ec2 0xb3c05583311506 0x13b403680ad0046 0x12403680ad0046) (w 0xcc01580170982 0x1acc628884e8067 0x28ec2c380d08093 0xbec02482fb0cfa))) (q (q (w 0x1d52052c03300c7 0x12464040b38736 0x29601980a505f6 0x1fbc3bc86930b59) (w 0x29401584c11536 0xcc55d80db01b2 0xccc60381f28183 0x1cf43ba83950406)) (q (w 0x1c743c187b312be 0x19844c98b2b0742 0x280c0d78a7d0dde 0x814065c29b019a) (w 0x22c440880d1914e 0x130406840d99152 0x294454804d0056 0x34640880c11162)))) (q (q (q (w 0x290c3598b5d0a2d 0x7d403e8295060a 0x3442c686f30fde 0xac34288a90536) (w 0x13401980c30046 0x2d7440340d1814a 0x1f414a86b30d62 0x130418286850192)) (q (w 0xac5de804d014a 0xcc061802301a2 0xe7c079856280fb 0x111461188bd0193) (w 0x201c0aa8adb143e 0x6c35886b30bd2 0x12ac248807d040a 0x261c50e87610e0e))) (q (q (w 0x2e45de87750efe 0x30c011802b0982 0x294060804d0066 0x4ec032401b81a2) (w 0xbb406540658fde 0x6c24980be80fb 0xe414f813c8037 0xdec0ab86f3176e)) (q (w 0x10943fa84910a4a 0x1e84378846b0382 0x1fcc3bc8a210ec2 0x13040fa87ef0fd2) (w 0x8c015804d0036 0x1faa00dc0330186 0xd0c0b7832f04ea 0x2ac17182e10682))))) (q (q (q (q (w 0x79a015c66705f6 0xd0c0b7883b055e 0xbec05582e305c2 0xae421f82fc8067) (w 0x161c22f80c71612 0xc627d8030809b 0x3c011801700de 0x1604019406f8036)) (q (w 0x267c15680f10056 0x134037875d0902 0x18b2015c01b015a 0x6c00780170eba) (w 0x6c026802b00da 0xae1aa8cee8037 0x113a019c1610ed1 0x2a5c598404d852a))) (q (q (w 0x2961818b8480df 0x2ae00d887918dd 0x237a05fc01b10f1 0x7a060c01b046e) (w 0xe3c05940c78036 0x2e40d7855b0052 0x257c3ce87ab088e 0x1dbc538877b0eee)) (q (w 0x1d446980c1117a 0x22a446a88df0256 0x6c00f80070156 0x16b46d588d0800f) (w 0xf403a80bf0c62 0x6c46f801f0156 0x6ec0e64007800e 0x8ac00540298aca)))) (q (q (q (w 0x2ae00d800480eb 0x232059c0a1064d 0x26ec29f836f0312 0x1c2046c2f708b2) (w 0x9c00583dd07ce 0x27aa013c22b044a 0x1c6037869d03ae 0x32346938653036d)) (q (w 0x19445ad40bf88ba 0x2fe03880bf13d6 0x176c2a183690cb5 0x2fc4dd84d908ba) (w 0x27ac4dd8b5a817f 0x5e2060c64d0bb6 0xcba065c2f9055a 0xab419380a18142))) (q (q (w 0x58c0b3847881a3 0xb9c0b9838681c3 0x50c15a40ef83b6 0x3ce11d893a81e3) (w 0x1ac440381710fc5 0x2d5a07bc3450d66 0x201c5b98bfd0c9a 0x3fe1a286b30d62)) (q (w 0x582011c02311f5 0xcc1eb41298542 0x1fe2a8807e8067 0xb61ea83d10059) (w 0x254a095c017124d 0x2840ce412f855a 0x112c12640a18336 0x31c055867102f6)))))) (q (q (q (q (q (w 0x31c1a28088818f 0x10bc338801f015a 0x86a056c01b000a 0xc442cc40c7828e) (w 0x30c011413d8b36 0x51e28480068287 0x1b200fc01f014d 0x2ebc00b80ad028e)) (q (w 0x60558001007a 0x19c428089d5014d 0x405580ad00da 0x16344d580aa8003) (w 0x2ac342801e802f 0x400b80ad00da 0xb3c08480d88003 0x12c43f080178ce2))) (q (q (w 0xc143388abb16f6 0x3c00d800518d6 0x14bc5da88a6803f 0xcc459682cf1082) (w 0x31ac182801f0112 0x6c0028671085e 0xa8c167800f0186 0x2d4a002c0ad00da)) (q (w 0x204002401b860e 0x12cc00b40058036 0x30c0118109115e 0xe1400780810ce2) (w 0x142c0858d0156 0x160403140058002 0x12417d800f0cfa 0x3c002800705f6)))) (q (q (q (w 0xb9424740018002 0x1cac1ca81cb128a 0x2cac06a82d30f66 0x1bec53e86f5045e) (w 0x2a002c0cd0966 0x449240078c3a 0x5e0808120801f 0x6e19380f1065d)) (q (w 0x29f409d809b0059 0x3484248848f0b7e 0x11e43c18a210f12 0x24645d582d5120e) (w 0x40618023106a 0x5ba00fc18f018a 0xb6113823100b2 0x241a01ec459078d))) (q (q (w 0x249448c88cb0516 0xb405940598002 0x9dc068402d844e 0xab406186b11a06) (w 0x79a031c07700f6 0x18c15682e90f9e 0x232c0d780b080db 0xb64431800f1756)) (q (w 0x74c197801b0662 0x30c036819b033a 0x6e00082ad05d2 0x1d6c27383530fd1) (w 0x18544838bab0d72 0x4061802310c6 0x8c402805880db 0x1b448f81db0186))))) (q (q (q (q (w 0x89c0838925047a 0xab417481e31672 0x6e35980010036 0x3c031801f0059) (w 0x6c43182ad0186 0x295c4138058803f 0x28400f8023123e 0xab400d8063005a)) (q (w 0x123a00dc0010186 0x8c16a89251756 0x23b200fc0010186 0xb600088dd07fe) (w 0xf3c37a872b091d 0x2646118bc880b3 0x4488406388f2 0x1de00088b680db))) (q (q (w 0x247a040c0010ce5 0x446e40898002 0x286000830a8137 0x241a053c0011231) (w 0x446540ab8002 0x2c60008d92815b 0x8f2059c0011ae9 0x42e340c38002)) (q (w 0x20e0008082819b 0xaf2022c0010089 0x405440d18002 0x36600082508153) (w 0x972078c00105a9 0x461241098002 0x48625380228003 0x9a09dc0530035)))) (q (q (q (w 0x2a441044027845a 0x962be8024828f 0xa0a07fc86301fd 0x161412940218042) (w 0x28e2a480a28293 0xf0a035c2ad00d5 0x7404e40d781ae 0x27617c8892803b)) (q (w 0x212017c57d005d 0x2aec00d408589e2 0x66c13a81e713be 0x1f3c15682e9065e) (w 0x53635780228297 0x8a0abc3e30045 0xfa4011415b87d6 0x58e267802282c3))) (q (q (w 0x8a0b3c4d10045 0x141c011416989a6 0x5e6285802282df 0x8a0bdc4d50045) (w 0x47c0114125824a 0x46e08d8022823f 0x8a0bec49f0045 0x49c011417f89ae)) (q (w 0x6662548022824f 0x4a011c4ad0045 0x122c15a40138916 0x69e24584de8337) (w 0x23a0d9c48b09c5 0xa74520408f89f6 0x29c2da8088836f 0x1244154823e8377))))))) (q (q (q (q (q (q (w 0x25620e0c78914fa 0x123a0e3c39f0726 0x7063c481c107aa 0x6f4074864b0135) (w 0x1ecc2f48a0f0ac6 0xe7c23c80c509f2 0x50c078878308ea 0x3a60dd861500da)) (q (w 0x544083818f012d 0x124414c8191012a 0x29f40e0846b08d2 0x29c50787770f12) (w 0x32405640958286 0x3a423a806309f2 0x55404a87830f66 0x185430d806d0016))) (q (q (w 0x3c450785e90c3a 0x29c0dd85bd0b76 0x1ac405581430966 0x25658b8be480c7) (w 0x25e18d85970929 0xc6c18b810b03a9 0xd64164848e8193 0x1bcc5f0879106ae)) (q (w 0x301c0ea40e98966 0x1bdc0558a0f088a 0x1b44528be11372 0x4ac2dd829d0002) (w 0x605385bd00c6 0x54609585090135 0x5562ca8be10255 0x1a6434b817b1375)))) (q (q (q (w 0x7541ce801c8383 0x26e439e8c070596 0x28c40d788a50cc2 0x7043338963015a) (w 0x8640aa830f01d2 0x2ac50785b30b2a 0x54409585bd0b76 0x301c21381d481d3)) (q (w 0x2f843df89b90b3a 0x283c51886f3114a 0x16f42dd812b0156 0x57418e415581d2) (w 0x11e407d81d5026e 0x1d444dc86f7180e 0x180c30286f3114a 0x2ac50780e902aa))) (q (q (w 0x409585bd0b76 0x29c0618063053a 0x494194400181e2 0x18640a481e481d3) (w 0x38c0c7802f0aea 0x8403b857d1732 0x301c2348a71084a 0x315c0e084b10cc6)) (q (w 0x264c1cd877516ae 0x2ac2d980f11462 0x29c0dd80c30b7a 0x1ab2017c0010322) (w 0x164c049811102be 0x1e443fe848f0922 0x4cc087870f0de6 0x11ac37987910922))))) (q (q (q (q (w 0x13b42de85bb141e 0x2ac3be84b30256 0x40538063005e 0x24e0788bd6805f) (w 0xbc09580a700da 0x8a4230402f80c6 0x17a087cb57052a 0x674142411182f6)) (q (w 0xc9c2cf8a5306de 0x5ec27684908267 0x1dd4123876100be 0x1dc5a48a7106e6) (w 0x514193813305f2 0xa6c04d89df020e 0xa641a28c570962 0x4ac0008191005e))) (q (q (w 0x2ac2d980c300c6 0x64400d809a8003 0x5fc088402f8536 0x31e13280c680c7) (w 0x3d435684fd0229 0x4340858595042e 0x1d443fe8319062e 0x1ff42ca893a8217)) (q (w 0x120c18041118de6 0x4ac089807708be 0x19843a485b30222 0x2cc41498ca28223) (w 0x3cc09541138d3a 0x43419880f50226 0x44418e8317026a 0x16f42dd8a0f0b66)))) (q (q (q (w 0x1bcc3fe86610ea6 0xd54431812a81e7 0x662079c0f30223 0x16540838be109ce) (w 0x19843a983171676 0x4ac332869d0662 0x3cc0a181c102ce 0x26c05385b30222)) (q (w 0x40dd8b170322 0x446177807681e7 0xeba079c0f30185 0x62c03b80b908e2) (w 0x264c3ba873306e6 0x12c4598829b0526 0x16cc1a2869d0376 0x36c007809b0002))) (q (q (w 0x5bc2a140db81e6 0x6142b340f388ae 0x9e432d411382f2 0x76c3254135851a) (w 0x199c36881b6828b 0x117426c81350d2e 0xcc41a289bb0322 0xa341ba80770172)) (q (w 0x14c41498372826b 0x25a0aac69d1662 0x5bc064810b062a 0x6da04bc4e7083a) (w 0x314403b82eb0172 0x4d404b800b165e 0x1bcc39586670ea6 0xa7445286970cc2)))))) (q (q (q (q (q (w 0xd144dd819109b2 0x16f409581550662 0x16cc06188630b76 0x406d80a7141e) (w 0x1dc53280ac812f 0x13642a1818b0466 0x30c19889bb08ba 0x16cc14e89fb0e66)) (q (w 0x30a064c0970002 0x3260648191068a 0x42e0b1816900bd 0x2cc414980c906e5) (w 0xac209ac0010186 0x4c10e81e71bbe 0x6444ef8ca50336 0x6bc6098299053a))) (q (q (w 0xbac17b80ad0172 0x1dc038860706de 0x4d40c2818b0a76 0x59c59884db0526) (w 0x25c00080db0186 0x1a7406140018192 0x606485b30002 0x47c01140718376)) (q (w 0x27ac4dd80a4812f 0x2cc42a340a58bb6 0x11541ef81968187 0x1ee2c5829500f6) (w 0x9e40cb86170291 0x32607c858b052a 0x36e081874f0a81 0x48207cc1570241)))) (q (q (q (w 0x16a2081c16102de 0x2e04003412182c2 0x113a003c29519ca 0x8a09ac28f04ae) (w 0x54c0a680bd02b6 0x30a011c11f0f8a 0x2f609a85e30826 0x1504548851f0ed5)) (q (w 0x120c1d580e502e6 0x4c209ac0410316 0x1e0c3fd89f105a2 0x61c0bf80228263) (w 0xa6c53e81308047 0x4c604d812b0156 0x2f60c580bd0bbd 0x62c5c7869101b5))) (q (q (w 0x120c05e813502a7 0x1041758131026b 0x10409a41318212 0x11ac06281e8826b) (w 0x50c0aac4b308f2 0x1e7c3ba878318da 0x3c4379899314fa 0x4d4055809b0536)) (q (w 0x4c40a182eb0212 0x4d6522800e8263 0x842088c1110135 0x1042c58cf904aa) (w 0x29614a80a482bb 0x444098829502b9 0x1572098c2eb0212 0xd740dc415f8586))))) (q (q (q (q (w 0x324043416386b6 0x960128148810f 0x113c34e828f1661 0x52403c807a8193) (w 0x1524310812080f7 0x1a942fc81aa8243 0x1a920a4c6c916ce 0x5a63648b67066a)) (q (w 0x5a0b7c5fb0669 0x56c0ab800b1a26 0x152403f85a902c2 0x3a400540178012) (w 0x5c00486670c42 0x502004c3451a82 0x1fe1128dbb02fa 0x26ea074c07112c1))) (q (q (w 0x324450881f08b2 0x50607881508193 0x264c10a81b10489 0x12fc259827d01a2) (w 0x29c03881410286 0x2ac044809b0536 0x1a741a281910662 0x42409880c901e2)) (q (w 0xc7c10640d18222 0x5062a482490b5e 0x16140ec800b01a2 0x1a741a2804105d6) (w 0x44409880c90862 0x41410640d18212 0x16bc676840100a2 0x1045bd86630492)))) (q (q (q (w 0x1a741a2805d00b6 0x1ac42c78516820b 0x64457b812b0d66 0x17ac038869d068a) (w 0x546053806d0112 0x26c17580d1020a 0x324218844700ba 0x114408481110262)) (q (w 0x3240a8809a820b 0x54609881090222 0x5445bd86631bb9 0x34408281810016) (w 0x324223843108a2 0x17408481110262 0x1cac078848e81a3 0x2ac0ab84b3114a))) (q (q (w 0x3b443a4105879e 0x1b408280a700e2 0x324044809b0536 0xd140c881090222) (w 0x34420d83cf0d3a 0x280c04d41058262 0xf1c078839b02a3 0x32402081050b0a)) (q (w 0x34409881090222 0x1e940af846c81a3 0x1c445289931372 0xa6c17585850282) (w 0x44409880410136 0x3a2082c1910212 0x2de2074c09b0536 0x83410383bd06d2))))))))) (q (q (q (q (q (q (q (q (w 0x16bc676840100a2 0x3a45bd86630492 0x3441c78409020a 0x424088804105d6) (w 0x1a741a2805d00b6 0xe8400240518262 0x3c437d8a0305a2 0x26c14d8a0f00da)) (q (w 0x4c406480ab0112 0x1440bd81090222 0x6441aa8a24800b 0xdc435983450256) (w 0x6040578b4f06ee 0x3c41cd800b143e 0x16140ec83c70af2 0x12c42088415000a))) (q (q (w 0x10404d82eb00a2 0x44409880c90156 0x100450940058212 0xa6c53980a680a3) (w 0x23c3fa405b8136 0x61c0a78b4f018a 0x17625880ab034e 0x76409082bf0015)) (q (w 0xcb2057c0410b0a 0x1fc335854f024e 0x2bc041805101a3 0xbac078805b0446) (w 0x4c406480410112 0xa3c35089bb0222 0x424002817f00be 0x4c406482eb00ba)))) (q (q (q (w 0x14600281090222 0x2d3c06280f10df5 0x50c0d38187029e 0x144095405b8192) (w 0x26c14d82eb00b6 0x1408481110262 0x4c400289bb0d3a 0x1a2c5158148800b)) (q (w 0x11ac60382c115da 0x39c04d84c10076 0x1400780890222 0xa6c09a40518156) (w 0x2242e080050136 0x60a02dc005001e 0x3940b9805b0962 0x1440c584830756))) (q (q (w 0x444084804105d6 0x44464980f080a3 0x16c258805109ce 0x143c22c874680a3) (w 0x36c072814f0366 0x1040c5848316f2 0x1e74032405b8286 0x1dd43bb8779143a)) (q (w 0x5dc3c1815480bb 0xb043458aed1396 0x39c078805d14d2 0x3c25d8089141e) (w 0x4ac02d80ab0286 0xbac084811100a2 0x162c0034005800a 0x442003c295097e))))) (q (q (q (q (w 0x4240028131010e 0x17cc00b806c800b 0x5e2f4808900e6 0xb8417482f901bd) (w 0x5600a810103c2 0xa6c056882b0135 0x6443d486f31606 0x1cc5548c010ffa)) (q (w 0x1462c880890256 0x16e22e84d9103d 0x20b417c89c50135 0x13405688450316) (w 0x1362fe805b1376 0x26c02789df0321 0x70c5ee81bf0b36 0x1e944d689870f76))) (q (q (w 0x155c4b083790026 0x11041e2838f1306 0x16440388a0f083a 0x32940c840138bfa) (w 0xa641bf804f00b7 0x6fc2cc859b0bfe 0x261c3dd89931566 0x6942ac87a5135a)) (q (w 0x18dc12d827704b2 0x22141b985390026 0x1bc26d82930bba 0x283c0b38b311142) (w 0x17f4350859100e2 0x4e402180ad08be 0x642009c06d009a 0x315c179833100aa)))) (q (q (q (w 0x13e09c80ad0d3a 0x144202ac29d0321 0x2b9c3d289710f76 0x4e405685fd00aa) (w 0x1dc02789eb069a 0x2f5c2c88071009a 0x13c4f581d709ce 0x1644038845f0026)) (q (w 0x4e036804d00ee 0x2b42c8807103ed 0x2cc42ee845f0522 0x86c1bf8018809b) (w 0x70c55985990b36 0x2b9c3d289870f76 0x283c186829f0542 0x1542fe859100e2))) (q (q (w 0x117c14880ad009a 0x6659885dd046a 0x117c59885dd184d 0x6600c806d0afa) (w 0x13604d80950321 0x166c09e84bd01d5 0x2f843e0879106b2 0x1c450786ef0de6)) (q (w 0xa7c094404f8b22 0x17659e807680ab 0x2a032c11f0f89 0x12f4602406f82f2) (w 0x842b5855a812b 0x5ec07c40218542 0x11ac01c8490815f 0x65401940398f12)))))) (q (q (q (q (q (w 0x11d42cd8599073e 0x1de451087bd1782 0xe4404c87fd0ff6 0x3c40498785075a) (w 0xe2019c0ab141e 0xe6c06b40398eee 0xe544da8bee8127 0x2fb404d40998b86)) (q (w 0x35e076859a818b 0x664693811b1279 0x24f206dc179015e 0xd1434e83290232) (w 0x2e3c33280da81bf 0x3964b1862c81b7 0xa9a073cb5b1279 0xe0c5c483c901ca))) (q (q (w 0x40a072c2cf09f6 0x3a65c7866502ce 0x39a03ac0df00e9 0x329434e82f7007e) (w 0x2e3c333834500d6 0x32945988074807f 0x1d65c786671302 0x1884229842d0185)) (q (w 0x2f2061c54900ea 0xc0c02080c902a6 0x16940808ca4817b 0x1a7c02b809702b6) (w 0x88c06840c9868a 0x24f402f8225051e 0x3461a2817f02f6 0x32402b80650299)))) (q (q (q (w 0x5840054057868a 0x24f411480df012e 0x34402b86670cca 0x15e1a280d10d3a) (w 0xe2032c4b30415 0x12cc5b381690e16 0x8e1a280228073 0x240bd807f00bd)) (q (w 0x2ba004c93d0a92 0x17c2a785a90886 0x49c0a6800b127a 0x8ac0138125023e) (w 0xab45468981194a 0x512013c34513be 0x3bc359407f95fa 0x102c4dd409785ee))) (q (q (w 0x26441b8819f0b5e 0xddc0b6814705c6 0x110c513892d16f6 0xbdc02486b30d62) (w 0x1acc35880971012 0x22641ba804a8093 0x209c2868c9f186a 0x18c52540498092)) (q (w 0x12e0e085dd13d6 0x4ca009c013014d 0x13ec37d4097868a 0x13ec62980da815f) (w 0xd543a08c690eee 0x1e403a8191056e 0xdb409580b900ce 0x1dc04d829b000a))))) (q (q (q (q (w 0xb1c11c80c680cf 0x3841aa81ad101a 0x33bc06b87830e7a 0xa6c05c8a7d0cc2) (w 0x1cc03cc077019e 0x4ac0338071014e 0x19e04d800506da 0x19c05ec4830179)) (q (w 0x14240c84067825a 0xe402b40c780ae 0x28843fe8a330322 0x3c405580890f06) (w 0xa5c1a287568073 0x14241c787910322 0xe6c2598b2b0de6 0x6d414d80c70193))) (q (q (w 0x11d403b839b0082 0x3c4055803915b6 0x2aec09585850136 0x1a84028403980ce) (w 0x10140aa40518156 0x26e41c783030082 0xe6c03b87830f3a 0x31fc53e86f51656)) (q (w 0x50c259829b02a2 0x3c405580510256 0xe405385850136 0x1e0c03f403980ce) (w 0x20ac0c880f114fe 0x64201cc0670072 0x2bc07480750056 0x2f414d8077019e)))) (q (q (q (w 0x20a015c09b000a 0x2ac078819300ae 0xe403680890056 0x25409f402b8d42) (w 0x1ecc06a80d30b8a 0x1bec1d087a50eea 0x281c0e380a914fa 0x64458b80990966)) (q (w 0xd1c07b80ab01e2 0x224015812b0286 0x26c01c806d141e 0x26c00280788057) (w 0x2f4053807100a3 0xe403680a70bd6 0xca033c02b0112 0x19c019c0ab0326))) (q (q (w 0xac05385eb00e2 0x19e044803900da 0x3640c886671949 0x741638331061e) (w 0xe540e4827109c2 0xe7c4af873d0426 0x25843a087b30742 0x1784377866101ae)) (q (w 0x1b42f58a0f018a 0x26c14d80050112 0x29c033812b003b 0xae01c802b00e2) (w 0x1ecc2b181bd14ad 0x1ac333819114fe 0x17cc01582f7171e 0x19e044803900da))))))) (q (q (q (q (q (q (w 0x64c02b8c010321 0x17cc03380ab01e2 0x15e044803900da 0x13e27d829d009d) (w 0x85c02e81cd0199 0x1e0c3d983a10432 0xa7453f867901ae 0x6440278167103e)) (q (w 0xb3c0f5808d00d6 0x1c4053802b05ee 0xe403685f300ae 0x1c405380330112) (w 0xe403685f300ae 0x12409540338112 0x28e2015c02b0066 0xa542c581a91376))) (q (q (w 0x142019c2f70056 0x162c026810f014a 0x157c2fe801301e2 0x4405380010d42) (w 0x29403d40398056 0x44053800100a2 0x12601c806d0056 0x29403b848904e5)) (q (w 0x3c402485e9039e 0x26c0158a0f0156 0xcc09c803900da 0x29400340398056) (w 0x4ac07880ff005a 0x4e401580390066 0x64c01340078056 0x68c3fd80e48057)))) (q (q (q (w 0x23c508879b0f12 0xac03684b300ca 0xab41a280ab0112 0x9c09589df020e) (w 0x29a013c0070162 0x2b4044802710a2 0x9e09580ab000e 0x644179829d14cd)) (q (w 0x27407b80770966 0x1c0568a271576 0x1ac422181430156 0x52c0c8402b8d66) (w 0xe1c1bb89fb02e2 0x15643d286b10886 0x1acc0d7802b00e2 0x9e00380ad004e))) (q (q (w 0x6bc00880010f85 0x60138007015a 0x315c1b9829300c5 0x49417c89eb031a) (w 0xd144ef8097023e 0x642015c04b0cce 0x9c008802b0002 0x1dc21087908057)) (q (w 0x25c25982f91422 0x6444ef82ad020e 0x9c00880ab0002 0x1c409140018056) (w 0x404d8007015a 0x11d402c80c8804f 0xae14d84b3011e 0x1ecc1d0827b026d))))) (q (q (q (q (w 0x27dc006835b06ba 0x5c03681c50116 0xac011893d0012 0x3c4058808500ee) (w 0x4ac01380110112 0x2b4000809b141e 0x1f2004c0ab000e 0x9c55d806d01e2)) (q (w 0x283c00481430966 0x1c05680010136 0x17cc3eb40018156 0x3642280768013) (w 0xa744fd873315b2 0x545b64017835e 0x277c65280bf02e2 0x275c0608ccf0cce))) (q (q (w 0x561a289eb0312 0x315c00a81230135 0x4c00c80170322 0x1c400380ad0002) (w 0x218c0004013814e 0x4c179800c802b 0x400a812b0032 0x440538007015a)) (q (w 0x27ec14c805a801b 0x2b458187a5176a 0x1cc4be8213000e 0x29c58187a50f76) (w 0x460448007015a 0x744fd83490321 0x1e94008812b06da 0x403880a71606)))) (q (q (q (w 0x3400380ad0112 0x4ac003862c8023 0x340008011068e 0x28424180c28027) (w 0x240c4837100da 0x1a7404d893d0536 0x1c0568089007e 0x1e1a283470256)) (q (w 0x2cc434882250ffd 0x4c0c88075000e 0x445c78663001a 0x2d6408540018002) (w 0x25da003c1250226 0x1eec14f82a10006 0x12ec3ba8a67143e 0xbcc0d784fb14d2))) (q (q (w 0x68408540038172 0x61400181790ace 0xe2af85e90c0e 0xab40058061000d) (w 0xf40c885790736 0x29542f28017082e 0x197432a8293051a 0xbcc2be845f0006)) (q (w 0x3c5078043015a 0x405380770172 0x139c0b581788007 0xdc08b818502ea) (w 0x19540f080a316e2 0xe6c1d384dd183e 0x18345cc857d08be 0x2e409680030a92)))))) (q (q (q (q (q (w 0x400780770256 0x75c079806e8007 0xa3402f810b0312 0x117c5a1862f0a46) (w 0x1e30685490afa 0x29f467786a319d5 0x1dc03880a700f2 0x12ec00340098536)) (q (w 0xa6c00781af14ce 0xd405640078002 0x26c004860d000e 0xc00280770256) (w 0x5344a94003939a 0x13741d381e1023a 0x18342a4857d1732 0x1c1d88b98800f))) (q (q (w 0x1fe2004c60d0a92 0x38a005c9fb0e66 0x211417c80cb028e 0x2b40058191001b) (w 0x28c2005c001001e 0x1574273838f0126 0xa6c377895f06c6 0x2b40d7800b0136)) (q (w 0x92005c45f0afa 0xc241800b0082 0xcdc3e3400b80e2 0x211400684b10322) (w 0x2c0028001001e 0x23a005c00300e2 0x3600380090976 0x139c518888d1655)))) (q (q (q (w 0x15f442283630962 0x26c14d845f0906 0x3c0018081001a 0x2734000800b0256) (w 0xbd404f80208007 0x1ddc4e5826114fa 0x2ec4137400b93da 0x11423d80290726)) (q (w 0xa6c14f82a103de 0x90407a400d941e 0x1fbc3d282f5013e 0x45400686f31326) (w 0x1ecc3fd838304d2 0x283c1c8800b0f06 0x4095806d001e 0x132c05d8bf4801b))) (q (q (w 0xc0064011867a 0xa54181815c8007 0x414e802e8027 0x2d460a824a802b) (w 0x50c16f800e802f 0x5c0008053002a 0x54038800f0022 0x64200bc00100a6)) (q (w 0x1400d80198e0a 0x12ec0388015002e 0x3c001814300a6 0x23c00440038002) (w 0x56405b4007800e 0x29c460387150ee2 0xe542608a4500aa 0x26b43d0855d0726))))) (q (q (q (q (w 0x1fa43f987a90ef2 0x1c03882db0fde 0x2ac2608a0f0c72 0x26000812b001e) (w 0x1e743fd81630d51 0x21401d8a7d1782 0x2ac2608a0f01e2 0x414d812b001e)) (q (w 0xa6c0088a050676 0x13040d780090136 0x26000800f0156 0x5e096801300f5) (w 0x2ac26080f118e5 0x5c03b8001001e 0x24056812d0136 0x62004c00d139a))) (q (q (w 0x54038800f0276 0x21a006c00100a6 0x1e9457380ad0026 0x3463f899300ee) (w 0x240298071002a 0x400780ab0982 0x2600080030102 0x1fbc4ec8a2115bd)) (q (w 0x1c51782db0322 0x2ac2608081025a 0xc09582eb001e 0x1e0008009000a) (w 0x1aa41e480dd054d 0x3c41078391176e 0x3c05584c1141e 0x2400282cf0002)))) (q (q (q (w 0x1c03680030256 0x4341368068800f 0x7f4248842913ea 0x1d84078801f01d6) (w 0xcdc34687e90e9a 0x4ec03880a70322 0x1c350814300a6 0xc05584c1141e)) (q (w 0x2400282cf001e 0x2a340a640038002 0x286c0534007825e 0x3c4158007015a) (w 0x2c00740098002 0x3f4557400b8002 0x1f643f7877908d2 0x32c2006c4bb0122))) (q (q (w 0x1e9405382130f76 0xab40048007064e 0x27bc34481910662 0x1e000800f0b82) (w 0x26341b080fd0511 0x2b2004c7370b82 0x4007882b0dbe 0x4c00481908027)) (q (w 0x170400680070fde 0x2c62004c001001e 0x3609b816f13a2 0x4e17a84c701f5) (w 0x3ea00bc1b1155d 0x1fbc3bc8017008e 0x1b24008800d0026 0x2404d829b02ca)))))))) (q (q (q (q (w 0x4ac00785c1141e 0x1d043e587fb0002 0x20400180890016 0x27ec0c840098002) (w 0x544c9400b9056 0x12ec34387e91576 0x2242e080090286 0x26000800f0006)) (q (w 0x3c2e08091000d 0xc400740078002 0xc000812b0112 0x254c0f0814c801b) (w 0x286c2cf82ad014e 0xbac00780ad0162 0x340058001000a 0x1c3f787e90f52))) (q (q (w 0x1400180890102 0xdb4003c0010256 0x1614495400b8012 0x1e0038008801b) (w 0x1dc0068ae70159 0x140038143177a 0x1fbc3d487790012 0x2c05584c10d0e)) (q (w 0x3c00180890b82 0x29a40a140058002 0x278407e8001001e 0x1a1c3f787a90ef2) (w 0x50c25d85c11016 0x2cc0448001001e 0x8003000a 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def yy_s2193799 : Store4 := (node (node (node (node (node (lf 0x81010800c004) (lf 12416524441) (lf 7584194637) (lf 0x7f03980fc066)) (node (lf 10403094675) (lf 0x75833c19a0cb) (lf 1859795) (lf 10403094675)) (node (lf 4228112407) (lf 15101272217) (lf 3162443) (lf 4228112407)) (node (lf 0x7582ec15e0ab) (lf 0xfe070037c1b409e) (lf 1491089) (lf 0x7582ec15e0ab))) (node (node (lf 1122437) (lf 16980091053) (lf 69826572574827) (lf 1122437)) (node (lf 0x5b827c12e093) (lf 13758980293) (lf 0xfd07a03b01b80bc) (lf 0x5b827c12e093)) (node (lf 15100813465) (lf 0xde06d834819409a) (lf 1106053) (lf 15100813465)) (node (lf 12684992677) (lf 15772475619) (lf 92369177608216) (lf 12684992677))) (node (node (lf 0x150098048022410c084) (lf 13624713411) (lf 0x7883bc1ce0cf) (lf 0x150098048022410c084)) (node (lf 0x5d827c13a09b) (lf 14966989007) (lf 3178761) (lf 0x5d827c13a09b)) (node (lf 94569275629700) (lf 0x7083741b60cd) (lf 15704563818) (lf 94569275629700)) (node (lf 16040452267) (lf 6912786470) (lf 0x7802a00e0028) (lf 16040452267))) (node (node (lf 1433735) (lf 15503843527) (lf 62129789599792) (lf 1433735)) (node (lf 4093878293) (lf 15101206733) (lf 3195163) (lf 4093878293)) (node (lf 0x380148098048008) (lf 69825498701903) (lf 15033491552) (lf 0x380148098048008)) (node (lf 303125) (lf 60480320782378) (lf 16912957564) (lf 303125)))) (node (node (node (lf 1204359) (lf 0x5e02ec15409a) (lf 8389500973) (lf 0x7e03c00f8070)) (node (lf 0xd204d0258128093) (lf 0x75833c1960c3) (lf 68726792364093) (lf 0xd204d0258128093)) (node (lf 10671579287) (lf 51683221266458) (lf 3178833) (lf 10671579287)) (node (lf 1417261) (lf 53332622934048) (lf 15033171985) (lf 1417261))) (node (node (lf 73735) (lf 0x13e03f00fc05c01e) (lf 69826572574799) (lf 73735)) (node (lf 18143619768341) (lf 14832738501) (lf 8523726910) (lf 18143619768341)) (node (lf 11476983971) (lf 6241869901) (lf 10201636888) (lf 11476983971)) (node (lf 3288719399) (lf 15772442787) (lf 0x7002600c0018) (lf 3288719399))) (node (node (lf 1286289) (lf 0x1c40d206503181880c3) (lf 0x7f83bc1d60e7) (lf 1286289)) (node (lf 0x6d827c136093) (lf 14966972615) (lf 3244301) (lf 0x6d827c136093)) (node (lf 96218610196643) (lf 0x7e83741b609d) (lf 16912523388) (lf 96218610196643)) (node (lf 0x26007001880b8058010) (lf 0xe8073838818c0a6) (lf 14631223386) (lf 0x26007001880b8058010))) (node (node (lf 1695919) (lf 15637995657) (lf 0x7883bc1d20b1) (lf 1695919)) (node (lf 10537361557) (lf 0x1e00e00688338198090) (lf 3309863) (lf 10537361557)) (node (lf 0x1d00b00548298148088) (lf 69825364451359) (lf 15704580202) (lf 0x1d00b00548298148088)) (node (lf 12349530278) (lf 0xee07603ac1c40ca) (lf 0x7503680d405a) (lf 12349530278)))) (node (node (node (lf 1597587) (lf 8389107757) (lf 0x7883b41d60ad) (lf 1597587)) (node (lf 237589) (lf 0xea06703301960c2) (lf 68726725247036) (lf 237589)) (node (lf 1318945) (lf 0x6f83741b609b) (lf 3318163) (lf 1318945)) (node (lf 4094009381) (lf 0x70837c1a20a1) (lf 15704342545) (lf 4094009381))) (node (node (lf 1122439) (lf 0x5e02e01600a0) (lf 69826438291535) (lf 1122439)) (node (lf 0x1b00a004c8258128088) (lf 6376005711) (lf 2089182) (lf 0x1b00a004c8258128088)) (node (lf 3020234789) (lf 6510321741) (lf 1523717) (lf 3020234789)) (node (lf 4228243499) (lf 884772) (lf 0x7e02600f8018) (lf 4228243499))) (node (node (lf 1679517) (lf 13758931139) (lf 0x7f83bc1d60af) (lf 1679517)) (node (lf 0xda04f0270136092) (lf 62128917192781) (lf 3162383) (lf 0xda04f0270136092)) (node (lf 0x7382dc1520a7) (lf 0xfc06e836819809c) (lf 1187975) (lf 0x7382dc1520a7)) (node (lf 11879686313) (lf 0x7883a41ce0a9) (lf 16107618416) (lf 11879686313))) (node (node (lf 270353) (lf 0xe806c034018c0c4) (lf 0xf107703b01d00d0) (lf 270353)) (node (lf 12684861589) (lf 753732) (lf 3211569) (lf 12684861589)) (node (lf 1400875) (lf 0x7f83841be0db) (lf 16912539772) (lf 1400875)) (node (lf 12282282134) (lf 0xee07583881940aa) (lf 0x7303800cc060) (lf 12282282134)))) (node (node (node (lf 73733) (lf 12685107357) (lf 0x7e83c41da0ad) (lf 73733)) (node (lf 2080579607) (lf 6241755205) (lf 0x7e83d01d80dc) (lf 2080579607)) (node (lf 10805829785) (lf 0xde06e036c1a40ca) (lf 3252619) (lf 10805829785)) (node (lf 12684992683) (lf 0xe106f03701b00a0) (lf 16912449553) (lf 12684992683))) (node (node (lf 1122313) (lf 12349472928) (lf 0x7f83c41de0eb) (lf 1122313)) (node (lf 0x1b00b80500264128088) (lf 6375989319) (lf 3187075) (lf 0x1b00b80500264128088)) (node (lf 95119098552483) (lf 68725987057693) (lf 15033475168) (lf 95119098552483)) (node (lf 11879702699) (lf 61029808136231) (lf 0x6d02a00b4028) (lf 11879702699))) (node (node (lf 1302673) (lf 6912860231) (lf 0x1fc0ef075039819c0ae) (lf 1302673)) (node (lf 6241361947) (lf 0x70834419e0cd) (lf 3293455) (lf 6241361947)) (node (lf 0x7382dc15e0a7) (lf 69825498701915) (lf 1491079) (lf 0x7382dc15e0a7)) (node (lf 466981) (lf 1925227) (lf 15033909344) (lf 466981))) (node (node (lf 1319057) (lf 0xe806c0340188088) (lf 0xf107703a01a00b0) (lf 1319057)) (node (lf 2214846487) (lf 770118) (lf 3277119) (lf 2214846487)) (node (lf 0x7582b41560a3) (lf 0x7f837c1b60cf) (lf 10201735192) (lf 0x7582b41560a3)) (node (lf 3825541145) (lf 8389501035) (lf 0x7f03800fc060) (lf 3825541145))))) (node (node (node (node (lf 1204357) (lf 0x5e82ec15609b) (lf 7584194605) (lf 0x7803a80e006a)) (node (lf 14161191059) (lf 0x7583341960c3) (lf 16376414418) (lf 14161191059)) (node (lf 6375858207) (lf 15034163352) (lf 3195211) (lf 6375858207)) (node (lf 0x7582ec1560a3) (lf 0xfe070037c19c09e) (lf 1523729) (lf 0x7582ec1560a3))) (node (node (lf 1220741) (lf 16980091037) (lf 69826572574823) (lf 1220741)) (node (lf 0x9e04c025c124086) (lf 15906480331) (lf 2089087) (lf 0x9e04c025c124086)) (node (lf 0x1c00a104f0270130090) (lf 1810525) (lf 1187845) (lf 0x1c00a104f0270130090)) (node (lf 15906349229) (lf 15504007363) (lf 12215058456) (lf 15906349229))) (node (node (lf 368669) (lf 15235326147) (lf 0x7883bc1ce0af) (lf 368669)) (node (lf 0x5d8274136093) (lf 16040730831) (lf 3211529) (lf 0x5d8274136093)) (node (lf 1368103) (lf 0x7e83841ba0db) (lf 16107044869) (lf 1368103)) (node (lf 16040452263) (lf 0x77839c18e0a7) (lf 0x7e02a00f8028) (lf 16040452263))) (node (node (lf 1695879) (lf 0x73833c18e0c3) (lf 62129655382064) (lf 1695879)) (node (lf 6241361941) (lf 16174948557) (lf 3244321) (lf 6241361941)) (node (lf 0x3801800a404c008) (lf 69825498701855) (lf 15435874311) (lf 0x3801800a404c008)) (node (lf 4094107669) (lf 0x7783b41d60cb) (lf 17047175294) (lf 4094107669)))) (node (node (node (lf 1335431) (lf 0x5e02ec15409a) (lf 0x5b00f807003681a809802c) (lf 0x7f03c00fc070)) (node (lf 1220629) (lf 0x75836c19e0cb) (lf 8389492828) (lf 1220629)) (node (lf 14966579355) (lf 51683154018330) (lf 3211601) (lf 14966579355)) (node (lf 3288703013) (lf 53332622835744) (lf 15033573472) (lf 3288703013))) (node (node (lf 188423) (lf 12685090977) (lf 69826572574767) (lf 188423)) (node (lf 0x38010006402c014) (lf 15906611405) (lf 8523595838) (lf 0x38010006402c014)) (node (lf 15235113123) (lf 8389369947) (lf 11274616837) (lf 15235113123)) (node (lf 4228259887) (lf 0xea073038c1840a2) (lf 0x7302600cc018) (lf 4228259887))) (node (node (lf 1417361) (lf 1613893) (lf 0x7783ac1ce0cf) (lf 1417361)) (node (lf 0x6d82ec13e09b) (lf 16040845519) (lf 3260685) (lf 0x6d82ec13e09b)) (node (lf 0x5b82a414e0a3) (lf 0x7e83841ba0cd) (lf 17046683653) (lf 0x5b82a414e0a3)) (node (lf 0x7882c415e0ad) (lf 0xee074039c18c0a6) (lf 15033876576) (lf 0x7882c415e0ad))) (node (node (lf 0xce0570278120086) (lf 15638077637) (lf 0x7883b41d20b1) (lf 0xce0570278120086)) (node (lf 12684861595) (lf 14698569923) (lf 3195179) (lf 12684861595)) (node (lf 0x1d00b80548298148088) (lf 8523604047) (lf 16107044871) (lf 0x1d00b80548298148088)) (node (lf 12349530262) (lf 0xee07603ac1c40aa) (lf 0x7803680e005a) (lf 12349530262)))) (node (node (node (lf 1597603) (lf 8389107741) (lf 0x7e83b41d60cd) (lf 1597603)) (node (lf 86321931657363) (lf 5167996997) (lf 0x7e83d41da0dd) (lf 86321931657363)) (node (lf 53328528777241) (lf 0x6e836c19609b) (lf 3178861) (lf 53328528777241)) (node (lf 7315365933) (lf 0x7083741a20a1) (lf 15704662122) (lf 7315365933))) (node (node (lf 1237127) (lf 12617973936) (lf 69826438291503) (lf 1237127)) (node (lf 0x1b00b8050026412c094) (lf 7449747535) (lf 17114710238) (lf 0x1b00b8050026412c094)) (node (lf 3020234789) (lf 8389402717) (lf 1523845) (lf 3020234789)) (node (lf 4228243495) (lf 557092) (lf 0x7f02600fc018) (lf 4228243495))) (node (node (lf 1679533) (lf 0x660314184084) (lf 0x7f83bc1ce0af) (lf 1679533)) (node (lf 1286173) (lf 0x2a00600288138098010) (lf 3211535) (lf 1286173)) (node (lf 0x5b82bc14e0a3) (lf 0xfc070037419809c) (lf 10201653272) (lf 0x5b82bc14e0a3)) (node (lf 16174686381) (lf 15638257833) (lf 16912924796) (lf 16174686381))) (node (node (lf 401425) (lf 0xd80680318188088) (lf 0xf107703b01d00b0) (lf 401425)) (node (lf 14832607389) (lf 753684) (lf 3309873) (lf 14832607389)) (node (lf 0x9500b805802b) (lf 0x70837c1b609f) (lf 17046683655) (lf 0x9500b805802b)) (node (lf 1515577) (lf 1941613) (lf 0x7503800d4060) (lf 1515577)))) (node (node (node (lf 172037) (lf 16980091067) (lf 0xfc07683a81980ac) (lf 172037)) (node (lf 0x11600f006002e006) (lf 7315497029) (lf 0x7e83d01d80bc) (lf 0x11600f006002e006)) (node (lf 15100813471) (lf 0xde06e036c1a409a) (lf 3187075) (lf 15100813471)) (node (lf 15906218155) (lf 0xe106f03701a00a0) (lf 16912621692) (lf 15906218155))) (node (node (lf 0x210018008002400c004) (lf 0x5e02e01600a0) (lf 0x7883bc1d60cf) (lf 0x210018008002400c004)) (node (lf 1269787) (lf 7449731143) (lf 3195139) (lf 1269787)) (node (lf 0xac0540294144084) (lf 8389369933) (lf 15435874309) (lf 0xac0540294144084)) (node (lf 11879702695) (lf 7382818886) (lf 0x7002a00c0028) (lf 11879702695))) (node (node (lf 1433745) (lf 0x28c066027011c084006) (lf 1974385) (lf 1433745)) (node (lf 2214830101) (lf 15101206735) (lf 3277079) (lf 2214830101)) (node (lf 0x1cc0ae054029c144086) (lf 6510338127) (lf 1523719) (lf 0x1cc0ae054029c144086)) (node (lf 466965) (lf 60480388161610) (lf 15436562534) (lf 466965))) (node (node (lf 1450129) (lf 1663051) (lf 0xf107603a01a00b0) (lf 1450129)) (node (lf 4228128799) (lf 770070) (lf 3350935) (lf 4228128799)) (node (lf 0x7582ec15a0ab) (lf 0x7f837c1b609f) (lf 11274616849) (lf 0x7582ec15a0ab)) (node (lf 12416639145) (lf 7315742797) (lf 0x7503980d4066) (lf 12416639145))))) (node (node (node (node (lf 1335429) (lf 12617998506) (lf 68727060930605) (lf 0x7e03a80f806a)) (node (lf 10403111059) (lf 0x75836c19a0cb) (lf 2064629) (lf 10403111059)) (node (lf 10805829787) (lf 1794139) (lf 3244363) (lf 10805829787)) (node (lf 0xba05702b01560a2) (lf 1843297) (lf 1523857) (lf 0xba05702b01560a2))) (node (node (lf 1351813) (lf 0xfc05e82e815809c) (lf 62129856897103) (lf 1351813)) (node (lf 0xb604f025c124086) (lf 14832771277) (lf 69826438225983) (lf 0xb604f025c124086)) (node (lf 11208532131) (lf 6510321755) (lf 1089553) (lf 11208532131)) (node (lf 0x1d80bc05802b41540a4) (lf 15504007331) (lf 12483493912) (lf 0x1d80bc05802b41540a4))) (node (node (lf 630813) (lf 13624729795) (lf 0x7f83c41de0cf) (lf 630813)) (node (lf 0x6d82ec13a09b) (lf 14966972619) (lf 3178765) (lf 0x6d82ec13a09b)) (node (lf 56628003282983) (lf 0x7083741b609d) (lf 16107217008) (lf 56628003282983)) (node (lf 1450033) (lf 0xee074039c1c40c6) (lf 0x7f02a00fc028) (lf 1450033))) (node (node (lf 1433759) (lf 0xe6067031c184086) (lf 0x7883bc1da0e9) (lf 1433759)) (node (lf 6241624093) (lf 0x7883841a20cd) (lf 3277089) (lf 6241624093)) (node (lf 0x3801800a4048008) (lf 8523604059) (lf 15436144742) (lf 0x3801800a4048008)) (node (lf 32989107224596) (lf 0x7683ac1960ab) (lf 0x7003680c005a) (lf 32989107224596)))) (node (node (node (lf 1597575) (lf 12550750362) (lf 0x7e83c41da0eb) (lf 0x7f03f00fc07c)) (node (lf 1946361877) (lf 0x75836c1960c3) (lf 8389492796) (lf 1946361877)) (node (lf 14966579351) (lf 0x6f83741b60d3) (lf 3342673) (lf 14966579351)) (node (lf 4094042157) (lf 53332488618016) (lf 15435874321) (lf 4094042157))) (node (node (lf 319495) (lf 12685025441) (lf 69826438324327) (lf 319495)) (node (lf 0x380100064028008) (lf 0x1d80dc06803341940c4) (lf 17114710238) (lf 0x380100064028008)) (node (lf 0xe205502981480a3) (lf 6241869853) (lf 11275378728) (lf 0xe205502981480a3)) (node (lf 7449485359) (lf 7315431461) (lf 0x7502600d4018) (lf 7449485359))) (node (node (lf 1679505) (lf 565315) (lf 0x7783ac1ce0af) (lf 1679505)) (node (lf 0x6d82ec136093) (lf 0x1dc0de068033c1940c6) (lf 3293453) (lf 0x6d82ec136093)) (node (lf 0x5b82bc1520a7) (lf 0x7e83841ba09d) (lf 17046741118) (lf 0x5b82bc1520a7)) (node (lf 11879702697) (lf 0xee073838818c0a6) (lf 15436529766) (lf 11879702697))) (node (node (lf 1187857) (lf 15638143173) (lf 0x7883b41a20b1) (lf 1187857)) (node (lf 14832345243) (lf 14698569875) (lf 3309867) (lf 14832345243)) (node (lf 0x1d00b805802a414c088) (lf 8523603999) (lf 16107233392) (lf 0x1d00b805802a414c088)) (node (lf 0x5c02dc14c096) (lf 0xee07603ac1940aa) (lf 0x7e03680f805a) (lf 0x5c02dc14c096)))) (node (node (node (lf 0xc2051024810c084) (lf 0x13c03e00f405801c) (lf 0x7e83b41d60ad) (lf 0xc2051024810c084)) (node (lf 85771907383428) (lf 5436448837) (lf 0x7e83d41da0bd) (lf 85771907383428)) (node (lf 0x24002100f0070030010) (lf 0x6f836c1a609b) (lf 3285391) (lf 0x24002100f0070030010)) (node (lf 11879686315) (lf 0xe106f03701b00d0) (lf 16107044881) (lf 11879686315))) (node (node (lf 1368199) (lf 12617973920) (lf 0x5b80e006f035019809c02e) (lf 1368199)) (node (lf 0x1b00b804c8258128088) (lf 6375989323) (lf 17114710238) (lf 0x1b00b804c8258128088)) (node (lf 335909) (lf 6510321693) (lf 14630469637) (lf 335909)) (node (lf 7449468967) (lf 7248314404) (lf 12215189544) (lf 7449468967))) (node (node (lf 0xcc0560270120084) (lf 1630279) (lf 0x1e00ef075039819c0ae) (lf 0xcc0560270120084)) (node (lf 1946378261) (lf 0x2a00700288138098010) (lf 3244303) (lf 1946378261)) (node (lf 0x7382bc14e0a3) (lf 1826911) (lf 11274616839) (lf 0x7382bc14e0a3)) (node (lf 16174686377) (lf 16175145129) (lf 17047142526) (lf 16174686377))) (node (node (lf 663569) (lf 0xe80680318188088) (lf 0x1e20ee07603a01a00b0) (lf 663569)) (node (lf 0x1b80bc0500274134094) (lf 557076) (lf 3326257) (lf 0x1b80bc0500274134094)) (node (lf 0x5d82bc15a0ab) (lf 0x7f83841be0cf) (lf 17046757502) (lf 0x5d82bc15a0ab)) (node (lf 466985) (lf 7584194667) (lf 0x7803800e0060) (lf 466985)))) (node (node (node (lf 303109) (lf 0x7e82f41760ad) (lf 1957999) (lf 303109)) (node (lf 0x5b826412e093) (lf 7315628109) (lf 0x7e83d01b80bc) (lf 0x5b826412e093)) (node (lf 10805813401) (lf 0xde06e036c19409a) (lf 3219847) (lf 10805813401)) (node (lf 12685025453) (lf 0xe106f03601a00a0) (lf 17046683665) (lf 12685025453))) (node (node (lf 0x210028008002400c004) (lf 4765294659) (lf 0x7883bc1d60af) (lf 0x210028008002400c004)) (node (lf 0x8d007803801b) (lf 7449862223) (lf 3219847) (lf 0x8d007803801b)) (node (lf 92370051022980) (lf 8389369885) (lf 15436128358) (lf 92370051022980)) (node (lf 16040468655) (lf 7382818854) (lf 0x7302a00cc028) (lf 16040468655))) (node (node (lf 1695889) (lf 13893165251) (lf 62129789829200) (lf 1695889)) (node (lf 4093911069) (lf 16174948559) (lf 3326231) (lf 4093911069)) (node (lf 1384489) (lf 8523620447) (lf 1523847) (lf 1384489)) (node (lf 499749) (lf 60480388161578) (lf 15704997994) (lf 499749))) (node (node (lf 1712273) (lf 0x29405a0270130096042) (lf 2007267) (lf 1712273)) (node (lf 6375612447) (lf 573462) (lf 3227975) (lf 6375612447)) (node (lf 0x5d82bc1560a3) (lf 0xfe070037c1b40ce) (lf 11275477032) (lf 0x5d82bc1560a3)) (node (lf 12416639129) (lf 7315742765) (lf 0x7803980e0066) (lf 12416639129))))) (node (node (node (node (lf 1597573) (lf 12617998490) (lf 8389501005) (lf 0x7f03a80fc06a)) (node (lf 14161240211) (lf 0x6d833c1960c3) (lf 2072701) (lf 14161240211)) (node (lf 10805829783) (lf 51683221266506) (lf 3293515) (lf 10805829783)) (node (lf 0xea05702b01560a2) (lf 53332622934096) (lf 14630920282) (lf 0xea05702b01560a2))) (node (node (lf 1613957) (lf 0x9f00fc05c01e) (lf 62129856897071) (lf 1613957)) (node (lf 1253401) (lf 15906513101) (lf 8523726942) (lf 1253401)) (node (lf 11476967587) (lf 68725987057755) (lf 1187973) (lf 11476967587)) (node (lf 1433647) (lf 15772442819) (lf 0x6d02600b4018) (lf 1433647))) (node (node (lf 0x21804c0160070020004) (lf 15235342531) (lf 0x7f83c41de0af) (lf 0x21804c0160070020004)) (node (lf 0x5d827c136093) (lf 16040714443) (lf 3195149) (lf 0x5d827c136093)) (node (lf 0x12601700a004e006) (lf 0x7e83741b60cd) (lf 16912449541) (lf 0x12601700a004e006)) (node (lf 0x26003101700b0050010) (lf 0xee074039c1c40a6) (lf 1523894) (lf 0x26003101700b0050010))) (node (node (lf 1695903) (lf 15637995717) (lf 0x7883bc1da0b1) (lf 1695903)) (node (lf 10805813403) (lf 16175079633) (lf 3227943) (lf 10805813403)) (node (lf 0x1700b00548298148088) (lf 69825364451407) (lf 15704342535) (lf 0x1700b00548298148088)) (node (lf 0x5c82dc14e097) (lf 0x75838c1960ab) (lf 0x7303680cc05a) (lf 0x5c82dc14e097)))) (node (node (node (lf 1335443) (lf 1548349) (lf 0x7883b41d60cd) (lf 1335443)) (node (lf 204821) (lf 0xda06703301960c2) (lf 8389361724) (lf 204821)) (node (lf 0xde050027c134096) (lf 0x6f83741b60cb) (lf 3342685) (lf 0xde050027c134096)) (node (lf 7315267629) (lf 0x70837c1ba0d9) (lf 15436226662) (lf 7315267629))) (node (node (lf 581639) (lf 12416589985) (lf 69826438324303) (lf 581639)) (node (lf 0x1700a004c8258128088) (lf 5436465223) (lf 2089198) (lf 0x1700a004c8258128088)) (node (lf 1351717) (lf 68725718605853) (lf 1491077) (lf 1351717)) (node (lf 3154468903) (lf 884804) (lf 0x7802600e0018) (lf 3154468903))) (node (node (lf 1417373) (lf 630853) (lf 0x7f83bc1d60cf) (lf 1417373)) (node (lf 0xba04f0270136092) (lf 1712209) (lf 3326221) (lf 0xba04f0270136092)) (node (lf 0x7382bc1520a7) (lf 0xe006e836819809c) (lf 1187847) (lf 0x7382bc1520a7)) (node (lf 16174686383) (lf 16175145191) (lf 15704965226) (lf 16174686383))) (node (node (lf 139273) (lf 15638143185) (lf 0x7883a41a20b1) (lf 139273)) (node (lf 14832378013) (lf 6241689621) (lf 3178801) (lf 14832378013)) (node (lf 0x1d00b805802a4148088) (lf 0x70837c1b60cf) (lf 16912449543) (lf 0x1d00b805802a4148088)) (node (lf 0x5c02dc14c096) (lf 0xec07583881940aa) (lf 0x7f03680fc05a) (lf 0x5c02dc14c096)))) (node (node (node (lf 1089541) (lf 12685107373) (lf 0x7e83c41da0cd) (lf 1089541)) (node (lf 1237015) (lf 6241787981) (lf 0x7e83d41ba0bd) (lf 1237015)) (node (lf 0x2400600108078038010) (lf 0x6f836c19609b) (lf 3309935) (lf 0x2400600108078038010)) (node (lf 11611234469) (lf 0x1c20de06e03601a00a0) (lf 16107315312) (lf 11611234469))) (node (node (lf 1630343) (lf 12617908384) (lf 0x7883bc1d60e7) (lf 1630343)) (node (lf 0x1b00b8050026412c088) (lf 7449731147) (lf 3162371) (lf 0x1b00b8050026412c088)) (node (lf 368677) (lf 68725987057741) (lf 14630821978) (lf 368677)) (node (lf 7449600047) (lf 1892455) (lf 12483625000) (lf 7449600047))) (node (node (lf 0x21c04e0170078020006) (lf 6912794691) (lf 0x1fc0f0077839819c0ae) (lf 0x21c04e0170078020006)) (node (lf 4093878299) (lf 14027448525) (lf 3260687) (lf 4093878299)) (node (lf 0x7382dc14e0a3) (lf 6510338139) (lf 11275395112) (lf 0x7382dc14e0a3)) (node (lf 0x1e00b105702b0150090) (lf 0x7803a41cc0a8) (lf 14631256154) (lf 0x1e00b105702b0150090))) (node (node (lf 1187977) (lf 0xe806c034018c088) (lf 0xf107703b01a00b0) (lf 1187977)) (node (lf 1302559) (lf 6174572564) (lf 3277117) (lf 1302559)) (node (lf 0x5d82b41560a3) (lf 0x7f83841be09f) (lf 10200743953) (lf 0x5d82b41560a3)) (node (lf 466969) (lf 68727060930667) (lf 0x7e03800f8060) (lf 466969)))) (node (node (node (lf 565253) (lf 0x7e82f417609d) (lf 62129856929895) (lf 565253)) (node (lf 0x5b827c132097) (lf 14027432139) (lf 0x7e83b01b80bc) (lf 0x5b827c132097)) (node (lf 15100813469) (lf 0xdc06d834819409a) (lf 1089543) (lf 15100813469)) (node (lf 15906250925) (lf 0xe106e03601a00a0) (lf 17046839422) (lf 15906250925))) (node (node (lf 11342651529) (lf 5033730115) (lf 0x7f83c41de0e7) (lf 11342651529)) (node (lf 87421711769747) (lf 14027448523) (lf 3227907) (lf 87421711769747)) (node (lf 94569074278532) (lf 0x5700f806002e816809801c) (lf 15704342533) (lf 94569074278532)) (node (lf 11745452199) (lf 60480052314150) (lf 0x7502a00d4028) (lf 11745452199))) (node (node (lf 1302663) (lf 15503777987) (lf 62129789829168) (lf 1302663)) (node (lf 6241394717) (lf 0x7883841a20cf) (lf 3162395) (lf 6241394717)) (node (lf 0x3801800a404c024) (lf 6510338079) (lf 14630838362) (lf 0x3801800a404c024)) (node (lf 499733) (lf 59380809154602) (lf 16107651184) (lf 499733))) (node (node (lf 10134659219) (lf 0x29406a0270130096042) (lf 2007251) (lf 10134659219)) (node (lf 4228112411) (lf 6308806678) (lf 3342663) (lf 4228112411)) (node (lf 0x7582bc1560a3) (lf 0xe006f836819c09e) (lf 1490961) (lf 0x7582bc1560a3)) (node (lf 0x5c82dc152099) (lf 8389533805) (lf 0x7e03980f8066) (lf 0x5c82dc152099))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134a307c4d300ad 0x402b84bb0a3a 0x184e14382488c23 0x97623f847d04ba) (w 0x185620a841300a9 0x185e268851b0a11 0x11c25b851b0989 0xfba30dc0010c33)) (q (w 0x230ec3a7051a 0x107c1de44b7896e 0x11c25e84c68c3f 0x152269c4d3098f) (w 0xfac1f881a30546 0x188610f86148547 0x1862311c34700a9 0x120a30cc001026e))) (q (q (w 0x33418d46258742 0x18a60be820c8c4f 0x13f2315c3f507b9 0xeea316c4d50a32) (w 0x18be12c82f9057a 0x139a318c14303e1 0x741d944e78a32 0x108c2544633803e)) (q (w 0x18de11080548c6b 0x12ba31cc3590955 0x75411c463b887e 0xbe415d84a68c7b) (w 0x190610d82068c7f 0x1382321c3ff0761 0xaf425444e18a3a 0x146c26f46458956)))) (q (q (q (w 0x191e20c805489bf 0x129a324c355094d 0x9541dd42b38566 0x19361ae84aa8c97) (w 0xef2327c151078d 0x108c1dd46518846 0x191e20b86468ca7 0x129a32ac41708f5)) (q (w 0x73411846578862 0xace15882b28cb3 0x13e232dc3ff0919 0x89c27cc4d70a2a) (w 0xfe429f422780ae 0x197e0a183cc8cbb 0x8ca330c121016d 0x1074253466383aa))) (q (q (w 0x199e13083c48ccb 0x1982334c3010739 0xd2431146618402 0x126424d82210c47) (w 0x19b6111849c8cd7 0x106420b862300aa 0x110c23c466f8cd6 0x19ce15482528ce3)) (q (w 0x18da33ac1fb03d1 0xa8412946378446 0x146c28046778482 0x136428885168a03) (w 0x186a21ac057086a 0x2341d884910322 0xbc4179824f049a 0xd4c180857907f2))))) (q (q (q (q (w 0x1b402680490646 0x164c2cd854f0a46 0x145e1fc848a8923 0x10842cb841b08ed) (w 0xdc42cf84a7083a 0x12c28b832b0b0e 0x164c2cd807b009a 0x1f403c839b06aa)) (q (w 0x83c11b441b8922 0x12de25c84b68923 0x162c25cc3330915 0x166c2c983f90836) (w 0x19e604782f28837 0x19ee03d8079046d 0x1612262c4c5008d 0x106c2c2c67b0436))) (q (q (w 0x50c12a83be8837 0x11e40b48275083a 0x1f403d807707aa 0x5a609783af0496) (w 0x11ea1dfc08f05e9 0x5a41f9867d87aa 0x71a0b4c07d00f6 0x13c60d4806d09e2)) (q (w 0x12ee25e84bb0001 0xeec22f823d09e2 0x5742a78523077a 0x107c1d7845f0316) (w 0x164c0b4859707ea 0x12f6269805682d3 0x16040a881fb02cd 0x163c097807b00ee)))) (q (q (q (w 0xfd41d7416982d2 0x13c61fc848c89a7 0x5a60b481350af9 0xef233fc3550631) (w 0xd742534681885a 0xeea342c4210d07 0x1241a74687885a 0x55c1e44689809a)) (q (w 0x1a3621084a68d17 0xe6a347c357070d 0x103423b469186e2 0x1a4e03e807b0872) (w 0x12429380830129 0x1a5e1f983b08d2b 0x19e42bc86950161 0xbea34ac07900ee))) (q (q (w 0xe3c34a8699812e 0x134024830d069e 0xbea186c3550646 0x1a6e04b869586aa) (w 0xbca34ec13503c9 0x1e403b80b10116 0x1e40f982388163 0x19e42bc469f80f6)) (q (w 0x1a6c19180b10d43 0x9d21c7c38f0163 0x134293826504a6 0x1f403b805d0aa2) (w 0x91c12182748aa3 0x1a6e03e80770aa2 0xeaa351c6250835 0x16021d5c00f0022)))))) (q (q (q (q (q (w 0x8e2352c0af03fa 0x1a4c353c3d70402 0x1ec03c83030836 0x1a8c1c7869b0162) (w 0xc3618684830162 0xf5c0b381ff0b01 0x4c09381290aa2 0xfbc2248207030a)) (q (w 0x125c349830307d2 0x12c23e841b0926 0x2c403d807700b6 0xe3c1bf8311061e) (w 0x12e186805900ba 0x12c1a9837106a1 0xe0a025c04d0092 0x17402c804b071e))) (q (q (w 0x2c631680568097 0xec2186c3f3075d 0xeac241430f826a 0xd4620f83ba8623) (w 0xfa21c7c423094d 0xffc24543ab88ae 0x164c21c84768907 0x15461ff83ae892f)) (q (w 0x122a316c3f50761 0x10b4253469b87ee 0x145427281148d47 0x1a82354c05709ae) (w 0x1a2634483230602 0x15e226ac4d500ad 0x12c42cf46a18602 0xfd40b483b08d57)))) (q (q (q (w 0x4d41da41698b26 0x11d421b85928d5b 0x1f403d83f307f2 0x1abe21f84ac8b27) (w 0x134344839d069d 0x12c03e80790092 0x13622484ac8093 0xe221a7c3e70419)) (q (w 0x954139468981ba 0xec2358c07d00ee 0x7c42c046b38806 0xf0417e8143012e) (w 0x1ac6178824b0d62 0x9d2349c6930835 0x1a4c178824b0d4e 0x1f403d807900ee))) (q (q (w 0x22c3524693876e 0xd7417d809705e6 0x1e403b86930b3e 0xc8c2c586b10606) (w 0x1a4e12a80490686 0x26c26b851509b5 0x6d41af84d780ae 0x18bc1e082fd05f2)) (q (w 0xc0c05386930776 0x153c03683230d62 0xd7e02483430b16 0x1abc2cb804d02d1) (w 0x138c08a404d8096 0x36c12d84fd0a32 0xe1c1c482af01f2 0x153c03682f905f6))))) (q (q (q (q (w 0x1342cf4169814e 0x934179816906ba 0xd0c2c5832305e2 0x1aaa026c58f0092) (w 0x9cc12a82f906ba 0xbc4026824b0606 0x162c03e80770646 0xd7c02580490686)) (q (w 0x165c1e78592809b 0x166c191848b07fe 0x904148404d809a 0xa4628d84d082d3) (w 0x12ba181c21b0939 0x27c0f5435f888e 0x136e1fb845c89a3 0x13f61a5834d00a9))) (q (q (w 0x123a28dc3a50d15 0x7a22c9c3390d12 0x21c188468982a2 0x81407582a2810f) (w 0xb9c23c42a3841a 0x4bc0e281668623 0x39c091468b88be 0x60c1024693820a)) (q (w 0xb5430b80568d4b 0x15c27c82288c2f 0x9e2114c425084e 0xc9c2454279807e) (w 0x1a9e094820489f3 0x4fa355c03f015d 0x3a404a46b1824e 0x47c11b40818102)))) (q (q (q (w 0x1ad61fb848c81d3 0x133235bc36505f1 0x123a266c0470a22 0x1aee19c86b98426) (w 0x12c235ec2cf0715 0xa4402b46bf86e2 0x38e071848e8523 0x152360c17b0409)) (q (w 0x81a361c40f0822 0x39c11a46c58216 0xb3614582cc8d8f 0xa2c1d0844b07d1) (w 0x1b2e14b845c8d93 0x1b3623982c308f5 0x12aa367c40d0935 0x9c33b46d186ca))) (q (q (w 0x5a615081688cef 0x1a4a040c0230101 0x9409d469380f2 0x4f6012813c8277) (w 0x94a09fc025027d 0xd40ad4253804e 0x506012814082b7 0x28a052c0330149)) (q (w 0x1e409140a38066 0xc601880408247 0x252020c07b03ad 0x1f417440958046) (w 0x99601b826483af 0x1ac2013c0270ce5 0x6401e42e9832e 0xb5603a82d4807b))))))) (q (q (q (q (q (q (w 0xb4a00cc0190075 0xbc12d403b80ea 0x51e016814684b7 0x71a04dc02b0135) (w 0x1c408b41c780e6 0x4560388114822f 0x13420e4c0730391 0x108c11442d383fa)) (q (w 0x625f80008453 0x11a25fc4cb008d 0x133c02344c98992 0x15e26c8056808f) (w 0x140a265c51d09d5 0x146400044cf8a3a 0x12fe28a84be8003 0x15a26cc5110a0d))) (q (q (w 0x13ec26e40578a22 0x13ae27d84f489bb 0x52023c4fb008d 0x18c00a40338066) (w 0xd601a801480c7 0x5201bc0370029 0x18400a405f80be 0x13d62af801480c3)) (q (w 0x5227dc55d0029 0x159400a45038aae 0x14462a980148a0f 0x5228ac5690029) (w 0x158400a45198aea 0x154e2b880148a3b 0x522abc5590029 0x2403540158ada)))) (q (q (q (w 0x2e005806a8013 0x1aa006c00d00d5 0xa401e406b8a42 0x660148018807b) (w 0x62014c06f0079 0x84018401980de 0xf601282e88063 0x13d2035c52700d5)) (q (w 0x14cc27d42e98a6e 0x13ee296850289eb 0x1442281c53d0a0d 0x150428a45078a52) (w 0x14562a685188a23 0x154a28cc5390a39 0x14bc2ab451d8a92 0x562a280148a43))) (q (q (w 0x4ea099c1330761 0x66c1f8413b832e 0x49c09d419787d2 0xdc01a83cc824f) (w 0x4ee0ca83ea806f 0xf120cdc041033e 0x19c1be43f18746 0x1941c1437d8702)) (q (w 0x180a1c0c2cb08ae 0xeba293c3ff07f2 0x42c067453787f2 0x15061fc86068a7b) (w 0xfa22a2c3cf0789 0x1b0c1f545498d86 0xfe42e745538306 0x17e41ab85ee8aaf))))) (q (q (q (q (w 0xd741b285e48ab3 0x7d42da45598ab2 0x157e270860e8abb 0x14122b0c32505e5) (w 0x93c17845658002 0x13922b6c3310ad3 0x15c608a84e5897e 0x126424e82230c29)) (q (w 0x157e2af80bc8aeb 0x34004800b05d1 0x1c41c542e98b0e 0x23c2b0458780ea) (w 0x1ac60a286108ce7 0x12f2369c1d308ed 0x131a36ac58d0ac6 0x17d236bc3350662))) (q (q (w 0x15a236cc5f10846 0xb140b443298652 0x1b7630a849a8db7 0xd20b0c65f02c1) (w 0xbca32fc00d0012 0x1b8619a86df8122 0x1b8e1d4817907d5 0xbda372c2b3070d)) (q (w 0x183c26286d7049e 0x6d40af46e78522 0x1cc0b246e9835a 0x71411c46eb80de) (w 0x17d421085f28ddb 0x1bc61ae82fa8ddf 0x1bd60f586f3812e 0x1b9237bc0a905f5)))) (q (q (q (w 0xdac32b46e586c2 0x18fe1b5863e8df3 0xacc19b85710715 0x131c30783610dca) (w 0x1bee00584fa8ae3 0x123237bc6f70711 0x102409946fd8812 0x1c06085831e8dff)) (q (w 0x3e408a82d109c9 0xc6208ac389070e 0xa6c22e44e58e02 0xee417c42d185a2) (w 0x1016202848c8773 0x100609a84010761 0xec380c0470a19 0x1c1621084a88e07))) (q (q (w 0xae017802b05f9 0xbf603c807d0739 0x15d436e822109f9 0x1f4025839e8dbb) (w 0x1baa025c2fd00f2 0x10ac25442fd826a 0x1d403984608dd7 0x15d41a686dc8e0f)) (q (w 0x1b7609a862c8aeb 0x45a34cc699016d 0xc8c17940df81be 0x1c262438484822f) (w 0x1c2e09081fd0171 0xe7a386c2e5073d 0x10dc1e3470f85ce 0x1c4e1b386568e23)))))) (q (q (q (q (q (w 0x2e2079c0f30449 0x3401947158242 0x40c30747178016 0x144238dc2b90e33) (w 0x194238ec3a3074a 0xd7401d471f8366 0x14241d782b9052a 0xffc383845d0522)) (q (w 0xbc254871f0206 0xeec21184a70572 0x84437e471f8846 0x2c00485188dfb) (w 0x6bc0b947218b16 0xe5e08283968e47 0x1c9610381990419 0x184612b82590c21))) (q (q (w 0x2ba393c1370761 0x8c0108119013e 0x1cae199848e8e53 0x1cb6127824d0c35) (w 0x1cc609b872f8122 0xfa2224c449095d 0x1c7c2814733881a 0x7540b74735802a)) (q (w 0x8e239bc021004a 0x44c1c647398242 0x6041f5473b85aa 0x1a5634a84b08e7b) (w 0x1cfe2148361094d 0x38607280e105e5 0x8123a0c08f022d 0xddc25847438436)))) (q (q (q (w 0x1d1e19984828e8b 0x9f23a4c20f091d 0x1d3615b874b847e 0x8e01180210e29) (w 0xa6410a84bf09ed 0x5c33c82f501ca 0x81a38ac08f0a4a 0x2ee1ac83090176)) (q (w 0x122a202c2110809 0x1d3e20386ad0532 0x1d461078323091d 0xbc2046c08d05e5) (w 0x12ec38d47538666 0x1d5e0e084ae8eab 0x8323acc1310c35 0x6fc1f5475b8302))) (q (q (w 0x1d7e19582f28ebb 0x8c23b0c32b091d 0x12aa3b1c1fd0242 0xfa207dc0fb01fa) (w 0x8a3b2c3190596 0x7dc28340238602 0x1c00280030046 0x83c395476783e6)) (q (w 0x14ce10d85328ed3 0x1400187690a3a 0x100c00a4769800e 0xcd400084c90cc6) (w 0xecc179829d049a 0x5c0ec81db0762 0x7d429685250a3e 0x7cc0028003000e))))) (q (q (q (q (w 0x7663b385390ed2 0x147e145843b07d1 0xbea035c2cb00d5 0xb7c238452d86ae) (w 0x1da61b282fa8ecf 0x1d723b5c42d0951 0x1bd42a6475d8386 0x1dbe29c876d8a5e)) (q (w 0x7a425781c300d5 0x1dba035c52f0962 0x14bc394806b0046 0x14bc05181ea8e53) (w 0x14cc11a476f8006 0x14ce394876f0236 0x1ac394c10d03d5 0x1db4297806b8962))) (q (q (w 0x140a299c5330a72 0x5440a180150ca2 0xc012816b0e6e 0x14bc0108007000a) (w 0xc299851c8043 0x12a2012c007000a 0x13cc0e481ad0356 0x1bf435d815f099a)) (q (w 0x149400b81350e9e 0x28c08d8238802f 0x5c0af8539038a 0x7ac0f48143026a) (w 0x940ec852f0006 0x8c29c416b88b6 0x5ac0f48143002e 0x116c01281d90a5e)))) (q (q (q (w 0x8e3ae815a802f 0x14001801709f5 0xffc1874017800e 0x13ec00b8015004a) (w 0x5e00380050006 0x1cd20b5c71f0029 0x5c01083d507a6 0x9400380050006)) (q (w 0x5c035854c802f 0x10e425740178a5e 0x9635e82728043 0x1c52035c35705f1) (w 0xec417981930912 0x7ec27d813503ca 0x1c0028003011e 0xe00b81d90a5e))) (q (q (w 0x1cf2002c1090145 0x14a2003c3a1089a 0x14bc00b800303fa 0x5e0fd81ee8007) (w 0xd401981f10a41 0x7ec34441ad8006 0x40c984c88393 0x9340f280e10762)) (q (w 0x2aa070c2f5026a 0x2ae04c82fb01fa 0x3f60a286e90779 0x183c0af818f098d) (w 0x4cc30d41d98d62 0xb9c1e782748267 0x4cc07e81d88913 0x6cc3aa41338eb2)))))))) (q (q (q (q (q (q (q (w 0x12a41dd83bd047a 0x93430c41d9894e 0xd741c344cd849e 0x14a600185748a4b) (w 0x107421180370a05 0x14ce15887188a5f 0x14ba29cc365094d 0x3ac067452f8006)) (q (w 0x15d639882f28a9b 0x1b429184cd03c9 0x13341d846198a9e 0x1864107849f07e6) (w 0x148c33c832d05ea 0x23c34f854f00da 0x1f403c86908c33 0x1a2430c82e88d13))) (q (q (w 0xc042bc86790646 0x12c02d805900ba 0x188600186208c33 0x15230ac0030c29) (w 0xc31140558006 0x19be001866e8c47 0x191a31bc0030c6d 0xc36146478006)) (q (w 0xa8e00182a28d13 0xda27ec00309f9 0xc01a40378006 0x18e0018062806b) (w 0x17a019c0030065 0xc2a4405f8006 0x18600180608a93 0x197a2a9c0030aa5)))) (q (q (q (w 0xc335465f8006 0xe00187168cd7 0x141a348c23d05f1 0x15e4005800d0012) (w 0x2400685208a0f 0x12ba2c0c5810016 0x53c1e3469f88a6 0x126410f8646829f)) (q (w 0x3642af449d893a 0x366185830701fe 0x13f4323821d0935 0x342185c49d069a) (w 0x6ac37540e781ce 0xbe415d825a869b 0xfba15dc35d094e 0xfd41ed449d8306))) (q (q (w 0x1af611186148abf 0x1b0e02b84e9028d 0x994123824507d1 0x91e16a838a848b) (w 0x2e405b807f0149 0xfcc1fc849680ff 0xc7a132c07d00f6 0xccc34d4497819a)) (q (w 0x1bae23e84988dd3 0xba238ac32b0915 0xccc2c583710656 0x16602d805900ba) (w 0x36c02dc70105a9 0x84c07181e480bb 0xba6203848a81c7 0x82a380c3f90761))))) (q (q (q (q (w 0x103424c4717819a 0x1261a180488e33 0x163a350c3bf0d41 0x15f425383d30846) (w 0x15e40fb808f01c2 0x92c127830104ea 0x1b429185970d42 0xbe412a854f00ee)) (q (w 0x1e4024839b06aa 0x11da03bc04b00fa 0xd5403d80770cca 0x12403e80790736) (w 0x1da024c6190b3e 0x124025841b081a 0xc62024c6190b3e 0xaf422e4077851a))) (q (q (w 0xbb431342bd8562 0x2641b682fa8837 0x18660c684628133 0x129a313c1290419) (w 0xe6c30783550856 0xc8c19e833b098e 0x1b42918679080a 0x18fc2a7807d00f2)) (q (w 0x15e4024859b0132 0x11dc20e81d88d43 0x122c02683f30b1e 0x1ec036852305e2) (w 0x166c191854f00fa 0x13635085970092 0xfcc1ea830f0af9 0x129c20e847708f2)))) (q (q (q (w 0x165c026839b06aa 0x1f403d80790d42 0x166c02c8678809b 0x1342cf85790092) (w 0x1243a0839a8093 0x1262bc807d00f2 0x12602483010095 0x12e255810105f5)) (q (w 0x1362a7806d044d 0x5bc0b68125027d 0x4040db804c80b3 0xbec32684a70c7e) (w 0x126024858b06ba 0x10cc25481b30779 0x1b627581c6809b 0x165a03cc20f0cf5))) (q (q (w 0x1242cf83ff04ca 0x1ee00780948093 0x123203ec14b03d1 0x16142cd804900f2) (w 0x1e60c183ea8093 0x195a0a5c64b04e5 0x131c29941d986c2 0xd6e1ad82f884cb)) (q (w 0xda275c00b0cbd 0x124004800d0016 0x160428004806f 0x140a01bc667006d) (w 0x1240058009001a 0x153e1d0871c8a47 0x1c6a24ec3a90939 0x1d42994579805e)))))) (q (q (q (q (q (w 0x15f629d86d48a67 0x1ac22c2c0710d51 0xbc308458b805a 0x7600e84cc8b1f) (w 0x1c9a08ac5870229 0x12427544cd87fa 0x5b20e1c1c309d7 0x2428e416d807e)) (q (w 0x165e024800b001a 0x12ba2cdc1210739 0x113c256459f88a2 0x11f40c082a2895b) (w 0xaa41a942a38092 0x19dc190831901da 0xafc14f81d68553 0xccc19585e4853f))) (q (q (w 0x124004800286a7 0x192e1ff85de8c23 0x10d232fc1350b6d 0x129c18381b7056e) (w 0x5641e344358956 0x19ee0a686748ccf 0xe4408f868908ed 0xb3c22e46a18092)) (q (w 0x13f431b849e8d53 0x11cc23881d305ca 0x1b4c27e46b18092 0x8ea249c0490926) (w 0xf540b6423b83a6 0x1b560bd83ea82db 0xa260098289030d 0x2c004800d09e9)))) (q (q (q (w 0x7040c244f58092 0x1bea38dc3ef07d2 0xfaa37dc049001a 0x161238ec0490c2a) (w 0x1b9425580fb036e 0x1a0c35d83890cf2 0x7c2398c35d0666 0x4fa39ac4af0386)) (q (w 0x31402a413f8342 0x124102820702f6 0x188602486208e6f 0x15230ac0490c29) (w 0x12401840558092 0x188e02486228063 0x18da337c0490cdd 0x12432346378092))) (q (q (w 0x1a2602486888c8f 0x3227ec04909f9 0x124004400d8092 0x2e024800a8013) (w 0x154a2a4c0490a91 0x12433545538092 0xe02480028cd7 0xc2a294c0490a51)) (q (w 0x12435e430b8092 0x70421d86fa8093 0x13ea35ec3e907de 0x1af635e83a70752) (w 0x15237dc1770409 0x1523a7c21f043a 0x2a3aec219042e 0x874360417f82fe))))) (q (q (q (q (w 0x3141428054843b 0x7b2360c31b0632 0x7f40f541ed82a2 0x1dbe0dd80408edb) (w 0x18423b8c4c10051 0x14523b9c44d0896 0x127a3bac009001a 0x7ec0f647778c6e)) (q (w 0x137e26f80bc83db 0x8343628199030d 0x36c2c241998216 0x19a617386688ef3) (w 0x8cc11b81fd0245 0xd241a186410196 0x8e23bdc6230442 0x2c3ba477d839a))) (q (q (w 0x1de17580768eeb 0x29608480850149 0x1dfe02a82850a91 0x108c210854f0a05) (w 0x87c02a452f8a5e 0x182426986048a9f 0x1e0e10d84a08f03 0x17d23c2c30f0b81)) (q (w 0x17c23c3c60b06ba 0xd742fb478986ba 0x1504187478b8c1a 0x4d41d9478d8b8a) (w 0x18323c8c5c50f1f 0x4d42df478d8f1a 0xeba3c9c3b30a6e 0x1e223c0c7810a4e)))) (q (q (q (w 0x12ac25487870846 0x18141fa86088f2b 0x5f409647978a4e 0x181c269860a8f33) (w 0xbac17680628f37 0x1e7e23f84988f3b 0x177a3d0c5370a21 0x17fa3d1c5dd09a6)) (q (w 0xc3a3d2c605085a 0x21405147a787f2 0x1ea603483828147 0x1eae0b4824100c5) (w 0xb1424bc2ed092d 0x1eac18c42c58012 0x1b4c02a47ab8836 0x2c00487a08f5b))) (q (q (w 0x1523d0c597001a 0x113c16647af868a 0x154430642cd86f2 0x5ec1f7444f8c16) (w 0xc8c12582f08f63 0x17f421686028f67 0x108c21085fa8f6b 0x9c1ca47b58f6a)) (q (w 0xdec3d047b786e2 0x73c23b47a186f2 0xeca223c4470f73 0x155c1d747bb8cbe) (w 0xc27581f08f7b 0x5640f840038012 0x1f0622187b88f7f 0x1eea3e1c6770631))))))) (q (q (q (q (q (q (w 0x18423ddc3d50496 0x7ac0f4803302a6 0x7c4094805e8f8b 0x612064c1090192) (w 0x1c3a3d4c3ed0f52 0xb1c0b447c78236 0x1f263da84a6858f 0x1f2e3cb824b075d)) (q (w 0x1f3625a82c70631 0x7a40f881ff0145 0x9c3e140a3829a 0xe0518002829b) (w 0x1c6a0ffc7bb0f95 0x14c1f784e502fe 0x1b2401382530cee 0x192c1da47cf8742))) (q (q (w 0xf5a1dac5e10cbe 0x192e0ff87bb0f9e 0x171a3e8c3bf0b61 0x9c33b831f0006) (w 0x154400a400386f6 0x154600485970016 0xaa413582cd0005 0xe0ff864b04ce)) (q (w 0x6161f680690309 0x14f400783810f51 0x144029831f09ca 0x192e01382530cee) (w 0x148c005816b0ee9 0x113a0b5c0090b2e 0x108c2e847a9894e 0x113e3d4844f0bb6)))) (q (q (q (w 0x1f3c15480030c95 0x1f0a001c1ff0f76 0x168a154c02706e2 0x1f3c0ff437183ee) (w 0xfa40e083ee8c97 0xc7c051844e8f53 0x5ac1aa824b0cee 0x5341b7864b07ae)) (q (w 0x1eec00182a9004e 0x9b413583968147 0x9c05183730636 0xb2c18e40038006) (w 0xed2051c0cf02fe 0xccc2f8414d87a6 0xc7406485c682d7 0x19c0a6845706f6))) (q (q (w 0xfbc3d4871b0146 0x19dc028805307d2 0x1204176802704a6 0x1eec12581ff0006) (w 0x1eec12587a28007 0x173c26985d08147 0x3c375871a8193 0x144029831f019e)) (q (w 0xc01382530cee 0xa1412940a38146 0x28c03384e502d2 0xc013879f004e) (w 0x8dc10086928007 0x161c2c440278466 0x17cc30f85f08147 0x5360a981f0819f))))) (q (q (q (q (w 0x54e39087530b2d 0xc720bfc0eb0d8d 0xd20ffc4b5058e 0x5360f884eb029a) (w 0xc6c18f837902d1 0xaa61ae85d882d3 0xb1e0198035002d 0xca1cbc28b0ec9)) (q (w 0x1d4c2f943b5810a 0x1d4c2f8444f8c0a 0x129c227842d0bfe 0x5ae0b585fe889f) (w 0x165e30483330be9 0xeae3d483970755 0x21a325c15903d1 0x14f41c1800f030a))) (q (q (w 0xc6418f84e50702 0xfa43d48456810f 0xe0624e8063030b 0x2a21cc4390efd) (w 0x22c17a44578f32 0x1b1e02684bc8a7b 0x18c38dc05f0aa1 0x17c0a9472180c2)) (q (w 0x7fa02fc06100c6 0x115a0a9c0cb06f6 0x8320a4c00b0292 0x85c37d41ff8306) (w 0x52624081488df7 0x1ab23a9c30f0b85 0x147400a84fb07fe 0xc1258781093a)))) (q (q (q (w 0xf4c1e7867705da 0x13ee23f80030f06 0xeca28ec2ed0359 0xde4258412f825e) (w 0x54c28e812f0292 0xb3438d412f8496 0x92c097849d0f52 0x4be33b82ed0902)) (q (w 0xf5c09783810f01 0xbb424080030496 0x13ec133867704d6 0xc5431487a0825f) (w 0x1edc258843900be 0x9ac17684810496 0x9b4129805300a2 0x54e09a85c28293))) (q (q (w 0xf5412583b30f26 0x19241ca42cd825e 0xfa402f8515083a 0x4bc0a482cd093a) (w 0xbb424080030496 0x17e136867704d6 0x4be00a84d30a21 0x11fc001878300bd)) (q (w 0x115c0aa800a80bf 0x86c3534149874a 0xe941658781079a 0xc640a0812f0292) (w 0x14c1e9849709ca 0x92c129867704ce 0x4be1e7805f0006 0x5428a852f094d)))))) (q (q (q (q (q (w 0x52433b84968293 0x55615082528293 0x522129c05f0632 0x1124001825306aa) (w 0x32c1064149825e 0xf3c0a481830016 0xc09786c9000e 0x7cc0f78520825f)) (q (w 0x15201ac033006a 0xc6418d82a1018a 0x7be10d849e8293 0x125c030824b0f42) (w 0xc02f87ab0db6 0x99c351851484cf 0x1b6c24b85030a22 0x17c00187ab06aa))) (q (q (w 0x1d0c3e54267825e 0x1f341bc800b02fa 0x17c0b480cb04ce 0x17c3e6417d8006) (w 0xc563de85d2859b 0xb341bc835f0015 0x17c0b480cb04ce 0x5220b4c17d0006)) (q (w 0x86c3e541498df6 0x19d4064417d8006 0x99c125817d0d4e 0x32609783d70006) (w 0xc133805f0291 0x8ac3e283148293 0x3c227836f0e1a 0x92c10b805506aa)))) (q (q (q (w 0xc7c3c680c509ca 0xdbc227417d8db6 0x1a9c093812b08ae 0x1e34136817d040a) (w 0x32409782670496 0x52436d84e506aa 0xf540b4800300be 0x7bc00140c98192)) (q (w 0x1d6c16240c98192 0x222093c37b019a 0x80c1f74089821a 0x199428a412b863e) (w 0x14520a4c49707d2 0x562818015071e 0x3c400a80890589 0x8340bd818100aa))) (q (q (w 0x4ac18b81ff06aa 0x52418b8206802b 0x324001802106aa 0x1e3c35e408984a6) (w 0x81c36283e7019a 0xc1258089040a 0x1a941ea82530192 0x152044c0c90006)) (q (w 0xc5c106817b0432 0x52609582a10256 0x6b20b4c317069d 0x5260a48169092e) (w 0x5f624e831703fd 0x94c0be805f0291 0x22604480030192 0x55424b849f0e41))))) (q (q (q (q (w 0x324129817d0496 0x1c820a4c0890006 0x1d3c0be8015024e 0x56125812b0542) (w 0x18403184990aa1 0x11f40b4849709ca 0x5f40448149002a 0x17c001824b04a6)) (q (w 0x32001c0c9025e 0xbac27283970f52 0x17e16586d2802b 0x340ba81cb0349) (w 0x1d74009813d00be 0x9ac12883d500aa 0xbac18f84e5018a 0x543e580030482))) (q (q (w 0x4e00182410486 0x4e009821b093e 0x90400a87cb0f76 0x127a02fc0030486) (w 0x17c18f84e50a9a 0x90417580110026 0x90417583190006 0x73c11b40038006)) (q (w 0x8140dc82328027 0x18619985f280bf 0xa044c75d0411 0xe4c11b40038f66) (w 0x3406583208193 0xa1c006412785d6 0x4be1a087ae8257 0x18a09ec43d0e79)))) (q (q (q (w 0x9bc1cc406384ba 0x55609781498736 0xf820b4c09d0065 0x133c11e872304fa) (w 0x15e41d983fb0996 0x1c040ee84f082fb 0x7fe35d861a8397 0x1e4c12680e30c35)) (q (w 0xc3c09a8409080e 0x159c29f85bf03ea 0x72e0e580e38b22 0x1dac15c8103044d) (w 0x129c1de81450d0e 0x17fc30285c30f4a 0x72e0e5856f0b32 0xbf4187813502f9))) (q (q (w 0x1dac26681b30572 0x7d425383bd0d0e 0x6cc113417d885a 0xae4340876b0206) (w 0x10b4101c4a70d0e 0xc140be857b0aaa 0x5dc031852282fb 0x32c066862302ea)) (q (w 0x86c24f8207040a 0xfcc001866f0bb6 0x72c0be85bd061e 0xae4081858a80c7) (w 0xeec1de84a70952 0x5d609a83b3049a 0x144c20580430265 0x144a099c1f50522))))))))) (q (q (q (q (q (q (q (q (w 0x17720bec40b096e 0x5f40c4862303de 0xfcc1d9829b049a 0x14fc2df830f026a) (w 0x72c24380630ace 0x484334406388b6 0x72e15a874a82fb 0x85e1278407075d)) (q (w 0x131c10cc33d0d71 0xae4115c36d0c1e 0x4042c782f88483 0xc34001424385f6) (w 0x3ec1c542538496 0x131c286860f05aa 0xcdc174425d808e 0x9ae14282ac84cf))) (q (q (w 0x18da13ec3010b35 0x127c23f8319050a 0xa8620683430e32 0xbf2162c6230d81) (w 0xb412042cd83ea 0x18cc25283bd0776 0x8aa120c217009a 0x191410b804d0c66)) (q (w 0xf02174c6ff0482 0xba4016c02f005a 0x9341b68132805f 0x3f41d984310536) (w 0x54c0fa8175061e 0xf6422d82cd005e 0xab2017c02d0c66 0x4ce20782850682)))) (q (q (q (w 0x55602a811f02a9 0xb9c0aa84110da5 0xeba17ec41d05d3 0x10cc1de429d853a) (w 0x18a0a2c145061b 0xb541c6402f805e 0x123c28480dd05ab 0xd8c19982910ae2)) (q (w 0x904254431586c2 0xba40aa841d0312 0x15ec1aa82530266 0x142439d415585ce) (w 0x183c1488315098e 0x85c25c804d0812 0x16ec1b083630666 0x15542bd85c302aa))) (q (q (w 0x18c22d802f0a56 0x103c0018132805f 0x8dc3a8839a8267 0x10ec21e85230236) (w 0xb9c09982e908d2 0x17fc3c4835502ab 0x1b52017c063005e 0x17640ba82c5083a)) (q (w 0xd74337847d08fe 0x18cc1aa82a1081a 0xd742dd4175859a 0x1e241aa82a102ea) (w 0x18c1aa802f0542 0x58c1dc84a6805f 0x12aa039c06f00e6 0x5d631981638486))))) (q (q (q (q (w 0x1a243d64145828a 0xbc03981448543 0x4cc17e84a680e7 0x73c283414585ce) (w 0x47c38782390602 0x129c20e82a1068a 0x5141b9836f05ce 0x4cc03981f303f2)) (q (w 0x1ce017806305ce 0xbc253843302e9 0x1ce01780730146 0x14ac253843302c5) (w 0x102412e40a38af6 0x85c25c804d0cae 0x1cc05141338b26 0x8742a74073805e))) (q (q (w 0xd1c15640a38e6e 0x516206828505c6 0xe241c3818900b9 0x176191862305e6) (w 0x10c40b1c2af0775 0xbc41c3829500ba 0x10743dc405d8646 0xdcc1b784a70a46)) (q (w 0x12420bac2e702aa 0x11ac232848d0d42 0x5560aa817507e6 0x101c20481b704b9) (w 0x12e425384ab0dca 0x5542f8816b0b26 0x14ec2b1858d08b6 0x28c2ed41558bfe)))) (q (q (q (w 0x103400181450147 0x18c017807302aa 0x18e18785b6805f 0x1ce31181d30ef5) (w 0xa3428f813d024d 0xa1424e4127874e 0x4e40bc81a4827b 0xbe1ea802e8273)) (q (w 0x173a0a2c1e105e9 0x1c41c64017802e 0x1c5c28a407580ea 0x49e0bd81270dc6) (w 0x10f43ba80cb0415 0x1a24093817b0876 0x122a093c345025e 0x1a9428a41558a82))) (q (q (w 0xef20bac41b00ee 0x49c0aa41798286 0x7fa093c3230c1a 0x1bf41ea8791049a) (w 0x85c2b9854b0b3a 0x183409385f902ab 0xbc3068749005e 0xf543c641278646)) (q (w 0x1454207813c834b 0x106c0ba80770eba 0x178c0178127034a 0x6543bd4077805e) (w 0x86c24f82050c46 0xc3c1f985d50bc6 0xbc03b81278b8a 0x10f423b407787aa)))))) (q (q (q (q (q (w 0x4f60e783f30a82 0x1dd409e830f0b89 0x1dc1b7837305ce 0x55203bc02f0c1a) (w 0x183403b85f9005e 0x49a03bc3d5005e 0x81a017c077005e 0xba013c21b004e)) (q (w 0x5ac241402f87aa 0x4b203bc5fd0bfe 0x1bf411541278306 0x15ac2a185950862) (w 0x1bf4120412d8e3e 0x85c026812d0952 0x4b6017871f0b2a 0x1c7c2a185950485))) (q (q (w 0xbc096804d0956 0x12a40d986c2825b 0x143c19f413d86da 0xae409e4047808e) (w 0xf5c0ae86530ca2 0x182421185990ade 0x182209ec02f025a 0xbc096813d071e)) (q (w 0xd3414b8264825b 0x117c22e84a9031a 0xec30c413d81ca 0xa4428482170456) (w 0x122c246813d0856 0x158c1b6853b07fe 0x17f41c2836b0b1a 0x1bf42be413d8bfe)))) (q (q (q (w 0x10a410b82fb0202 0x129c25580e50856 0x17f41ff848b091a 0xbc096813d0bfe) (w 0x4f638f85f4825b 0x17f42fa87870265 0x16542a1856b0c12 0x1de38f80768267)) (q (w 0x1dc2ff878b071d 0x1de017812d0266 0xffc32181dd0919 0xbc03b860b0c1a) (w 0x4b6170826a80ef 0x52a058c42b0161 0xb3c099c42304a6 0x18420a5c42308ba))) (q (q (w 0x5241b783730efa 0xd0c09083010cc2 0x185a0a4c201007e 0xe241c6824f06c6) (w 0x2dc045811105ee 0x165419186f3016a 0x91413941558ad6 0x11fc1d58397053e)) (q (w 0x5ae00184a108fa 0xebc1b1824f04b9 0x22c1d881370dce 0x1854069811d0172) (w 0xfc0aa816b07e6 0x15ac2a185950402 0x10c420e81490bea 0x9ac39b41558866))))) (q (q (q (q (w 0x5d6069801c82d7 0xfcc30a83b1075e 0x1742ef816b031b 0x554137826d0f0e) (w 0x17d42b585430b2a 0x1e1c253405d8292 0x1760a4805d02ab 0xab416b86eb0309)) (q (w 0x1241a382850006 0x1a8a02ec05d0c6e 0x17430181490f0e 0x17601783d700ee) (w 0x59c161803d07d9 0x4cc0a1829f03ae 0x188c20a81d10ca2 0x524100803f068e))) (q (q (w 0x17401783d700ee 0x9cc12a86528267 0x11f423f83ab053e 0x52401f80030942) (w 0x17401783d700ee 0xfcc0a541338266 0xbc1eb803f0266 0x1204043413380ba)) (q (w 0xab416b818508fa 0x1241a382850006 0x86c31b82210446 0xf5c03b81490266) (w 0x1c5c2ec4049805e 0x36c08a41338a32 0xd7437882f30712 0xf430e813301b7)))) (q (q (q (w 0x10540e8813902ce 0x29c19186230312 0x1a2c1d8403d8402 0xf424f41338846) (w 0xf632881430c66 0xf431b834704d5 0x19440a1813307e6 0xfc024826f04da)) (q (w 0xf5c03b81490402 0x5a01ec05d005e 0xfd42f986f1012e 0xfc32881430266) (w 0xf5c03b81490402 0x5e01e805d005e 0xc8c311818901b5 0x444012403d8a76))) (q (q (w 0x25c17c80b704aa 0x47434c402585f6 0x1e2401280030c2a 0x5242f88201007e) (w 0x12613580a2804b 0x129c15d81010161 0xbd4126873f0f2a 0x185408e86ab0116)) (q (w 0xbec01e80970092 0x94137826d0f12 0x158c2c68201014e 0x960a485f10bfa) (w 0x157c346827b0cfd 0x1263c487c8807b 0x1dc0a48017004a 0x16ba00bc02f07ae))))))) (q (q (q (q (q (q (w 0x7dc2d240258cf2 0x19e41ae85a880bb 0xd0c0128423094e 0x5c03b802f0646) (w 0x2de03b87770163 0x11f42408783010d 0x21e13582d7030a 0x1440298285025a)) (q (w 0x1dc01780b1016e 0x1d042d540b18006 0x6141428776816f 0x4b405140db872e) (w 0x14c14280868267 0x2dc09980a300a2 0x5c03b802f0162 0x80c30140878006))) (q (q (w 0x1d52051c5950ad6 0x1a8c3b5824d035e 0x19e42d684d30c56 0x1c1c01686530ca2) (w 0x2c63da80a30c66 0x1dc19183430092 0x1260178087002e 0x1772051c7b50145)) (q (w 0x86c335847f007a 0xf63da80a3093e 0x159205bc7b502a9 0xac42af874b047e) (w 0x134c22e84a7052a 0x14ec2fe85fb07ea 0x1ed4024803d0ac6 0x1dc0178305010e)))) (q (q (q (w 0xa541578702807b 0x1c1c22e8653026e 0x108c31983b1075e 0x16540ba86148093) (w 0xebc1f983b10ad6 0xbc03b803d07e6 0x132411e8000810f 0xb440168653026e)) (q (w 0x18cc1d883af0e0e 0x21c099c4230092 0xf41f9861501a6 0x1b4286408780ee) (w 0x19440d482af0076 0x11422f845d0ca6 0x28c01dc0490086 0x1ed41f9815d070a))) (q (q (w 0xbc1eb803d010e 0xec19a80b08087 0x2dc3da815d0266 0xf41f980870086) (w 0x5e01783d7002e 0xee1d8801d075d 0x176c31080c5040d 0x1dc00b803d0c2a)) (q (w 0x1d2c26785328087 0x12a414a82b3069a 0x117422f855f0d1a 0x10c3da85fb075e) (w 0xfcc00b85630bfa 0x5e0178305007a 0x1dda01ec4d909e5 0x10e1a18003025a))))) (q (q (q (q (w 0x1e0c23e847f01b5 0x10e0c68042808b 0x187c22f81a90b1d 0x181c1fa841f06a2) (w 0x7dc04780ab0086 0x1dc1eb81490b66 0x182c2b9854b0b3a 0x10e00b8601005e)) (q (w 0x186a024c11505f5 0xbcc12680910ada 0x152c2ce806d85e2 0x6242fc83230ae6) (w 0x1142f140878c46 0x5c03b802f010e 0x6a422f40438086 0x10a022c427077a))) (q (q (w 0x15cc2ce8077031a 0x12dc2774043802e 0x117c126818b038e 0x152c31680450f36) (w 0x181c20f83f50ae6 0xf5c0ae80430c16 0x5e01780170c02 0x52017c4b70ee1)) (q (w 0xe6a00ac3a7051a 0x1843024043823e 0xf743a683de80c3 0x81426281710a02) (w 0xa6410780e50322 0x13c41fc8701003e 0x8c203bc5170a6e 0xf40e3408783a2)))) (q (q (q (w 0x19c0328454807b 0x2ae14c829c8147 0x72058c62d0bbd 0x108c30640b78122) (w 0x1bc42f940db8c12 0x4b604080ae822b 0x17dc2f8813d0bf1 0x4f61ae86a28267)) (q (w 0x1d2a073c10501cd 0x1a414441498526 0x55614981ca8297 0x1df20b3c3a90aa5) (w 0x1064369416b83f6 0x616192868e82eb 0x9a0c5c0650331 0x7c2ba4027839a))) (q (q (w 0x38631980e0831b 0x1b7a0c8c4030e4d 0x15b40c884c70dae 0x69617186548333) (w 0x6a62ee859f09e9 0x44e19a81130711 0x131400c813102c9 0x95c1dd40198982)) (q (w 0x59639281868263 0x13ac30881f10b01 0x1ec41898208835f 0x5060d081408397) (w 0x6862e783f50ba1 0x14fc2b385910979 0x1e74019814c83f3 0x6e4102414d85d6)))))) (q (q (q (q (q (w 0xf240e183c483ff 0x18540bd81ca8387 0xd1c3a786230692 0x80e37785f88397) (w 0x19c175812b0631 0x98c309412b80d2 0x6f40dd83c68447 0x5960b2820c8377)) (q (w 0x5920dec195030d 0x5641e5416580ca 0x53e226814e8457 0x3211ec00503e1) (w 0x12d2111c3a30446 0xa541c342418146 0xeec2ff42438532 0x17cc36e85ba848b))) (q (q (w 0x50c0f885ca84a7 0x1612067c097019e 0x81212ec0f90152 0x1cd2132c21b0eae) (w 0x171a135c37b06f2 0xbec04b826b04ca 0x18c42e9426586aa 0x33c37485ff0c3e)) (q (w 0x1de2067c2fb012e 0xe24054825901f2 0x18417982fb05f2 0x33c2b385f30bf6) (w 0xbec12e838880c3 0x17f42c982f30c5e 0x15ac2fa85970c12 0x69c1aa826500c2)))) (q (q (q (w 0x1862cf835f0d3e 0xe1c1c482af04b9 0xbcc17c82fb0056 0x6ba054c3330b26) (w 0x12c4030837b06f2 0x33e12c835a80c3 0x9e2030c6bf00c1 0x68c11b41a785b6)) (q (w 0x4ec23941a3833e 0x7417a413b8822 0xb0c165839c84bb 0x5e030801684cb) (w 0x9ae1bf80610705 0x9aa136c4d705f5 0xc942fb4273821a 0x19c213cc3530bda))) (q (q (w 0xfe42f441bb8376 0x1504306427b8bda 0x175403085c88513 0x1d82149c35d06ae) (w 0x842f441df83be 0x4aa14ac0610bd6 0xccc306412b8582 0x13c0bd871c852f)) (q (w 0x241638580809f 0xc42004c00b001a 0x9da005c1d507aa 0x1282006c2e707aa) (w 0xc3426a42778c2a 0xbc214ec0010b16 0x14e42ea42438486 0xab61ba84ac8543))))) (q (q (q (q (w 0xac63a2859f035e 0x12aa159c2010c79 0x3215dc4a7036e 0x102006c301007e) (w 0xe842a442c3832a 0xb1e1d08710858b 0xe6a168c6370469 0x11040d742d785ce)) (q (w 0xf4416342e38886 0xb9423842e982a2 0x122c30642f7881e 0x6b214bc5f9052e) (w 0x1fa175c2ed05d6 0x60c105407f821a 0x27604e81ea85db 0x7aa17ec4230a71))) (q (q (w 0x58c22e430d83f6 0x3943964163884a 0x23c0fb83ad03ca 0xc56047840305ea) (w 0xc5e21d843d035d 0x9aa190c377035d 0x12bc05183338596 0xdd419043378962)) (q (w 0x484180839e8643 0xd3e19084b0867f 0x1c3a11dc2210475 0x13f21a8c3010242) (w 0x83c3b0423b8476 0x170c09785b9046a 0x74c11c43538476 0x1684090835106a6)))) (q (q (q (w 0x6743b781e886a7 0x4841a98239046a 0x7fc02043538b42 0x7fc0ca820483ff) (w 0x7dc1a941ff8462 0x16da118c1f30aba 0x123c088820f03fe 0x39a1a9c3270712)) (q (w 0xd6e32081ff013a 0xd6a1b5c333095d 0xd4c2e185b70436 0xd4e2dd85b906ae) (w 0x8c42dd87470b81 0x1a9400a803486b7 0x16fa1bbc61506eb 0x1842e285c10d0a))) (q (q (w 0x874311837686f3 0x190406280cd06f2 0x16dc1ad85c30436 0x16842ae81f306a6) (w 0xd4e11885bb03ee 0x17142dd85550e61 0x15741a980730b86 0x1ce11880610b6e)) (q (w 0x83c10d872b0b85 0xd6e11885bb0b6e 0x192c0f48157030d 0x170c03b85be86ef) (w 0x1de2bd86470d12 0x1842e286a30b79 0xc095847486f3 0xb8c01a814d0446)))))))) (q (q (q (q (q (q (q (w 0xddc0e98177035e 0xdd42df83790c96 0x81406280cb00ee 0xd4c039835b040e) (w 0x16dc0f9835d060a 0x16ec03085c50aba 0x15740f9809d0462 0x14b2001c1f70b42)) (q (w 0xc2dc876d012e 0x16ec2ae81f70b42 0xd7c1a740038462 0x15c1b48154806b) (w 0xad40b984ed09b2 0x160c2ad805680e7 0xce050803280ef 0x17d204ec4d1035d))) (q (q (w 0x342050c5f307ea 0x814106821f010a 0x28c22a87350382 0x28e25884af0596) (w 0xbca095c2930b95 0x3941c4414d83be 0xaec054415581ba 0x3bc0cf80548153)) (q (w 0x126c15582350466 0x52077c21b0606 0x61c07384130396 0x7ac03e8085035a) (w 0x65402a80ef08fa 0x8cc11a817f0586 0x1d0c320821b00be 0x2162ef85d1002b)))) (q (q (q (w 0x39e0d7844b006d 0x3c06840ef829e 0x34600880d0801f 0x6b2008c0110129) (w 0x3340d640838106 0x24e04981ac812b 0x6b2063c0c70359 0x30c0d640bf817e)) (q (w 0x33621b82c48187 0x9020a7c0c702c9 0x18405141658216 0x5de15681a88147) (w 0x67e33c8315061d 0xec41d984030e59 0x6a629885830ab6 0x6a42ad81e104b9))) (q (q (w 0x6a62ec85830dc2 0x6b62ec81fb0de9 0x11140f5810d035d 0xd7c25781fb0962) (w 0x6b62ef81ad0bc6 0x7943968193061d 0x12dc00c41cb83ea 0x160c2ad872d031e)) (q (w 0xec400cc24d0a62 0x156c1d981cb011e 0x1b840fa85310b06 0x6b42db865f0ada) (w 0x63e2ec85c70352 0x6a61b180fb0711 0x1b1a0d6c035031d 0x51c1e041cb842e))))) (q (q (q (q (w 0x160c03b858f09d2 0xa6407040778a62 0x78619e808c83bf 0xf5423d80e90c8d) (w 0x15a20f5c1d505ce 0x1d140bb40ab8156 0xc042d2417787b2 0x4840fe8238842f)) (q (w 0x171c33d80628447 0xd42ef83f5069e 0x5de0bb80638bba 0x23c17981df077d) (w 0x160c2ad805d03bf 0x171c0e485b70b4a 0x6ec17180368463 0x63a01bc47d05ce))) (q (q (w 0x192c073417782ee 0x11f411882d303fa 0xdc05841bb8b8e 0x6ec32f82d30bba) (w 0x63c2e381c90462 0xbcc39782f0806f 0x6ee09082b28163 0x22118c67b069d)) (q (w 0xbd40b5824b034e 0xc0416981210b6e 0x171c02e81f503b6 0xe3c2ef4009831e) (w 0x9941ce800b06aa 0xb84168405d85b6 0x17427a8729073a 0xba02ec1fb02d6)))) (q (q (q (w 0x23c1df80ad049a 0x156c08881210b4a 0x26410b402f8a62 0x16dc017807700ba) (w 0x1342e386f9031e 0x178c38485e10012 0xbe01b85db02ee 0x93c07080910031)) (q (w 0x77c18781350766 0x160c2ad8009005e 0x5741db83d68013 0x9fc06c40198012) (w 0x14141b486a30956 0x156c1268001053a 0x1c4c07e85310b06 0x5c2eb81ad0bc6))) (q (q (w 0x197c1d9829b076e 0x7d400c830f02ba 0xbf42eb40198012 0xf542ef83b7002e) (w 0x5dc2f1402f8012 0x6600c85b7005e 0xe4134877302c1 0xc04090870b0166)) (q (w 0x171c0c781fd05a6 0x3842ee85a50116 0x7d436e8401033e 0x14c42c1855b0cbe) (w 0x177c1e985b708fa 0x2400c85db079e 0x166c22383208013 0xed408480d08033)))))) (q (q (q (q (q (w 0xbc084800e805f 0xf3c16e8470805f 0xe619084b2806f 0x12a02ec3f90b59) (w 0x72c2fd404b86da 0x1de1fc84090b22 0x2ce25783330961 0xd7406cc3f90be5)) (q (w 0xfe420481f881c3 0x6bc0e7847281fb 0x586171876705c6 0x17ea0a6c32b0299) (w 0x1b3422c417787f2 0xdc0d7418f88e6 0xfcc17183cb02b2 0x3ca0cfc527079e))) (q (q (w 0xb5c23d819d0eba 0xb9c2448251046a 0x38425340f3879e 0x10fc0f3828901e6) (w 0xe8c1f883c9083a 0x41c08680330062 0xfcc28d819f013e 0x121c0e48527079e)) (q (w 0xa2407082fe813f 0x149c24382730d5e 0x1da413d40f3812e 0x1abc0e98289025e) (w 0x46c086839b08f6 0xfcc079816105ce 0x25c2438527079e 0x27e04f826104aa)))) (q (q (q (w 0x11c404f83c303e1 0x149c17383cf07e6 0xa2407082f8813f 0x364035827b00c2) (w 0x27e12a8487013e 0x149c1e7851b029d 0x3841fc85dc81c3 0xb8c11581ae81c3)) (q (w 0x149c1e7809f01c2 0x122412583be813f 0x29c018868301b2 0x10fc144841d0392) (w 0x149c12f83cf07e2 0xc8c3e340e1890e 0xc04138824b05e2 0x149c12f83cf05ce))) (q (q (w 0x38402e868301b2 0xa2420e83a30386 0x97c1e783f1087e 0x27e04f84870a4e) (w 0x27c070c441006d 0xc2204fc52707e6 0x35e197848f01ae 0x149a04fc09f0aad)) (q (w 0x199423940f382fa 0xdbc14481af039e 0x121c030801706e6 0xd54293809f07e6) (w 0xadc06b80fc820f 0xaec184830701fe 0xcac20384a70956 0xc0400c828901af))))) (q (q (q (q (w 0x121c083827b05ce 0x3cc1aa852707e6 0x3f604f817681e7 0x1da07fc2e70cf9) (w 0x27c07e802d0cba 0x107400b847080ef 0xda4254801784f6 0x5a083c3f30206)) (q (w 0x1dc08384a701ae 0x3cc02e83f303c2 0x121c14480fd0df2 0x5e29382e7013e) (w 0x19e203bc1d501fd 0x9ec079805d0656 0x5e243801700c2 0xc2407c84df0989))) (q (q (w 0xbec0aa838900ea 0xd5c193848f0326 0x101c243806104f6 0x17600b80d90cba) (w 0x16e2c9805b0715 0xa4419c850905a9 0x76402d83630396 0x374247405b809a)) (q (w 0x16c07d81cb0672 0x116c1fc84090b22 0x76432e84070a4e 0x121c02e828901fa) (w 0x3f4016801701b2 0xf040da83ba802f 0x16e34f834e805b 0x1bda02ec08f0b4d)))) (q (q (q (w 0xd9c253407586ae 0x9341d9409f8852 0x36606d85fe81af 0x36e2f584210bd1) (w 0x17ba06ec2550d6d 0x1c7c2f640f3895e 0x3f6325809c81f3 0x182c30683ff052d)) (q (w 0x16742b9801c81ff 0x17e2083c3af0762 0x6ba083c1070dc2 0x754111412f800e) (w 0x5560e88054829f 0x15ea0b0c34d038d 0x193a0bbc2cd0376 0x16442c683a107a6))) (q (q (w 0xb342bd84210846 0x5ac01c4193883a 0x1c1c20e81930b3a 0x15ec09081770b2a) (w 0x7dc2bb4039859a 0x167201cc57f0072 0x161c1aa84b106ba 0xe601c858902d7)) (q (w 0x15ea0bbc1930e0d 0x5ac2c482cd0462 0x15dc04780ac8327 0x15ec0378071029e) (w 0x5dc2ca406f859a 0x5ac2c4803900de 0x15201cc1930b3a 0x8040b6406f8186))))))) (q (q (q (q (q (q (w 0x7ac20b863680e3 0x75403840c380ee 0x5ae10d86ce80e3 0xbe201cc0390afd) (w 0xa0c02a416d8256 0x60c0bd80c70182 0x64e00b84f882ef 0x3ba0cec1b90585)) (q (w 0x8a2077c3d30742 0x162a0cfc02b0072 0xe426241a78072 0x6d601c84c6835b) (w 0x15a0dcc039097d 0x135202bc02b0072 0x183a0ddc02b0072 0x12da0e1c02b0072))) (q (q (w 0xac00041c78056 0x76e01584ba8003 0x6320efc02b0a65 0x720c6c0390056) (w 0x10d200ec02b0072 0xea0f3c02b0072 0x11a01dc0390056 0xac05b40478072)) (q (w 0xe40cc40b78072 0xac01c872c8333 0xac01c826c83d7 0xe4015829c83f3) (w 0xe401587588403 0xac01c8314842f 0xac01c80728447 0xe401581ca80e7)))) (q (q (q (w 0xac01c82268397 0xe401580b0844f 0xac01c806c8163 0xe60e381ac8057) (w 0x1962036c0170915 0xd3422f422983f6 0x9fc26781c28457 0x6ec27381468473)) (q (w 0x6ee21481c2828f 0xe2120c3ff0be9 0x3ac017424f8122 0x94626581c2805f) (w 0x2f2063c0c7040d 0x1ca41b540bd81aa 0x23c2d640d58962 0x5d60ba84fc84bb))) (q (q (w 0x13ca130c3f3061d 0x8440d6405780ae 0x7dc04781e5038e 0xcec2028038835b) (w 0x93404782f3067a 0xe6047853505ea 0x62e0c5862703e1 0xb61e0802d028d)) (q (w 0x89a0e3c181035d 0x62a132c1a90dca 0x111419982730216 0x9a625c85e48317) (w 0x9e424781e305e5 0x83c11a41e3890e 0x53c2f5865b0242 0x16e42e481f70b4e))))) (q (q (q (q (w 0x53e0f181f303ea 0x13f20f1c11f0d11 0x127c1d083eb032a 0x108c06d85ed0bce) (w 0x118c23083f307fe 0x127a0cac1c50bd6 0x1852136c34b054e 0x9c624f839b023e)) (q (w 0x9c427e804f0bad 0x12ac2f483550742 0x9c631a85e70e0a 0xb44119811f02a9) (w 0x7ec17081558c6e 0x47c10e805484f7 0x65436e82370bd2 0x17bc2eb821b04da))) (q (q (w 0x116c13d85b9095e 0x3e4136c5c9059e 0x8da07cc4af0bde 0x17bc167845b032a) (w 0x17b4257848d041e 0x344104419584da 0x65c0bd82bf051e 0xa9c097419780aa)) (q (w 0x47c08d819705b2 0xffc246820f032a 0x9b42f685d70742 0x136a07cc0f90bce) (w 0x116c07c85e901b6 0x12bc2f785ed059e 0x77c22e40f984da 0x6c4365812f836a)))) (q (q (q (w 0x1c14346821307ba 0x36c20286b50d36 0x14d42f483f701e6 0x8ac09740f388b6) (w 0x14d425384a90d96 0x1d8c01c85a6825f 0x17240e48205033a 0x108c2f3820f08b6)) (q (w 0xe6246848b025e 0x6bc140814b00dd 0x1be0c0817b02ee 0xe62eb83ff0071) (w 0x196a079c2b101e5 0x101401c414b8426 0x3cc2f780398296 0x52e0fd85c881e7))) (q (q (w 0x47c0bf82370336 0x81c27e849f0c2a 0x116c10d82a3009e 0x3cc2f6852908fa) (w 0x6c403941778bae 0x4dc138855f0c56 0x36c1d884d3094e 0x86c25785ef07ea)) (q (w 0x17b40bb85e90bae 0x1ce22d80f901e6 0x5d424f80430c8d 0x1ddc23780c881b7) (w 0x3a2064c2e50d62 0x36c064864708da 0xe6c116847681b7 0x18dc1a582e5082e)))))) (q (q (q (q (q (w 0x86c2eb40db81b6 0x75418785b881e7 0xfcc323811f046e 0x1cc2f58175093e) (w 0x11b411b40f981e6 0x3cc07c80c90722 0x32603985eb01b6 0x4d40f282ef0765)) (q (w 0x11dc0ea85b9091e 0x17ac06485ed029e 0x17b207cc20f00e6 0x3e41f980c9091a) (w 0x1d742eb40f9841e 0x1cc2f580f905ca 0x4c0f1847681f3 0x7a42e44175839e))) (q (q (w 0x11dc01b822f02b6 0x47c08d8689035e 0x1cc2f5800b05ce 0xe9c1da81f0806f) (w 0x1724103806f07d2 0x1a5c0a186a5040a 0xdc11b81c502be 0x175c2f486a502ea)) (q (w 0x2c2dc81350f4e 0x3242f6814f05ce 0x2e07c80730bd6 0x19e42d387630b91) (w 0xc8c27e822103a6 0x1ce079849e806f 0x19241cd4037806e 0x10fc17185ef0236)))) (q (q (q (w 0x326173800b083a 0xcec19e82170359 0x107429a813105e6 0x16e42d3805d0016) (w 0xcfc01b85ed00ee 0xde06485e705ce 0x17ba02ec6790b4d 0xc0400c8355094e)) (q (w 0xb9c005841d02fa 0x6601b832300ba 0x105c323863701d1 0x7741d8403788ce) (w 0xfcc01b85ed091a 0x4ba00cc00b0032 0x122c202848d0426 0x642f5800b083a))) (q (q (w 0x3260d184fc80ef 0x107406486a90735 0x17b400c85eb0016 0x582064c3f300ee) (w 0xaf408181ab00ae 0x1a3438284cd08be 0x47c30a85e90dba 0x17ac005841d0192)) (q (w 0xfcc03b85ed0032 0x52c376846080af 0x2c20e839b059e 0x8da03bc0190bd6) (w 0x1dc27e822103a2 0x1b7410e85e880ef 0x175c10d849f09fa 0x642f580770b72))))) (q (q (q (w 0xc8c02e407780ae 0x15c03980770242 0x1760fe80fc80af 0x17ac02b80390bd9) (w 0xf40a440398032 0xf6c22f8163008a 0x64436e83f509a6 0xe425885ee807b)) (q (w 0x179c01e85e88073 0x1074190845308a2 0xe400c85eb0016 0xe41aa86648033) (w 0x2e00c85ef0016 0x66102802f0419 0xbe080810305f5 0x2cc08586410bad))) (q (q (w 0x17b201cc4b10016 0x18ec2f580390906 0xe6005803904f2 0x3a01ec5590955) (w 0xffc134400f81d6 0xf640c540458016 0x172414a84af0962 0x15e02285eb0016)) (q (w 0xd8c07d850b048d 0x99c37e81cb036a 0x15c2f786bb03b2 0x2c2f28535008a) (w 0x458bae 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(0,26642759684),(1,11274756136),(2,10403119255),(3,0xec075839c1760af),(4,2007226),(5,15101280346),(6,0xf10708318152099),(7,0xda05e828c13c09b),(8,13087506581),(9,0x7882f015e0a0),(10,0xfd07802ec1700b7),(11,15704498285),(12,0x6d02ec154097),(14,4630814748),(16,17114734827),(17,0x3b01d60e607102a014e0a2),(18,0x7802600e005c),(19,0xfd07002ec15e0a9),(20,17717067785),(21,53332488323076),(22,0x67027011805001e),(23,516127),(24,11275534473),(25,0xc205b828813e097),(26,17114734817),(27,0xfd07883bc1da0e1),(28,0x7f839c1b405a),(29,884764),(30,0xfe07003680fe03e),(32,0xf005882b81580a8),(33,0xe106f03701a009d),(34,0x6d01f40ce05a),(35,0x3e01800ba05a02600b0038004),(36,0x3881840bc05c0160070030004),(37,1040415),(38,8523669551),(39,0x1fa0ee07583881760ad),(42,13691617436),(44,0x1d00b805802b0152088),(45,17114652897),(46,0x73833816e099),(47,0x5e02ec1700af),(48,2089179),(49,0x7f83a81c20ba),(53,6510305350),(54,15704498268),(55,0x1d60cb05d82ac14409b),(56,0x7882a414c099),(58,0x6102e016c032015),(60,0x1dc0ec07583881760a3),(61,10940022933),(62,0x5c02dc1520a3),(63,0x6f83601700b6050026412e088),(64,1269909),(65,0x698308144095),(66,0x7e83c0170070),(67,0xbc05c02b41520a0),(68,0x6602ec15409a),(70,6174253081),(73,0xc20510274132095),(74,0xdb06102ec14409b),(76,8523079705),(77,0x8b0078030017),(78,0xce05c02dc15c099),(79,69826572410959),(80,0xf007503800da060),(81,0x3fc1fa0f007503981760b7),(82,12215083159),(84,69827377766494),(85,77),(88,6174375940),(89,17114595486),(91,4630814741),(93,0x1780bb03f81840b805b),(94,0x8d0078036015),(95,0xc2051027c13a09b),(97,0x7e83c41c20a9),(99,0xc205e02ec14409f),(102,0xf1075839c19409c),(103,6913007695),(104,0xda061827813809b),(106,0x7f83801700b7),(107,548900),(108,0x1fc0fc07803980f806f),(109,0xfd07883b81c20de),(110,13355704411),(111,0x120030017404201e),(112,0x7883b01ce0cf),(113,0x7502a00fa06a),(115,0x1d60e8073838815c09e),(116,0x7082f016009d),(119,0x75839c15209e),(127,0xfe07e03c01c007e),(131,0x7f03800fc06c),(137,53332622417945),(138,0xea07001fc0d4016),(139,1810452),(145,0xe00508278138098),(147,0x1d60e205d82981480a3),(149,15033876575),(150,0x1700a004d826412c088),(152,7382818883),(153,0x1fc0fc07803981c0060),(156,0x3b01d60bc05802b41520a3),(157,0x1e20ee07583a01c40ad),(158,69826169856097),(159,12684927138),(160,12684951717),(162,557093),(163,0x4e01700a004e01e),(166,1024091),(169,0x7e02a00f8025),(170,0xfd07083301700a9),(173,0xe605702a014e0a2),(178,0x1fe0f0075039813e09b),(179,0x1e20ee07582ec14609c),(180,0xc205b8288132097),(181,0xfd07a03c41d60bb),(182,15033876550),(188,11208081511),(194,6510305360),(198,6174580773),(199,0x7f03c41d80ea07403981600ae),(200,925741),(201,0x7501f40c205b),(204,0xc481c40c2004),(207,0x71037819c07e01e),(208,0x7803a816c06d),(210,0xfd07883a019a0b0),(211,0x19c09c042014809c03c004),(212,69825498677279),(215,13825851550),(220,0x19102600b0038004),(221,0x31007f03881bc05c01e),(222,0xea05882b81560a2),(225,0xc4013805c01e),(227,0xeb06702ec15609e),(228,15503646889),(235,0xf0070034419c0cc),(237,26374324228),(240,8388845593),(243,0x3f81c00d406602f01700b601e),(245,37936104177668),(246,0x7382dc152096),(247,0x7e83b01b80bb),(252,0x5e02700b803c018),(255,0x1e00bc05d82e01500a0),(256,0x1fc0ce04e02100a403c004),(257,0x1fc0f007503800de060),(268,1024029),(270,0x7e83ac1760ad),(273,0x710368174032004),(275,42885181718558),(276,0xbc05b82bc1520a0),(280,0x7f838416e0a9),(284,0x1a809c04c025810805c01e),(285,0x1fa0f107083741700a0),(286,0x5b8298136098),(288,0xf007001f40da060),(289,53332622934093),(290,0xfc07301f00dc046),(295,0x4c02100b002a004),(296,0x95813805c01e),(297,0xea07002a00e2060),(301,0x146033013808e042),(302,0x7502600d4015),(304,1941545),(306,0x7f030817007e02e),(309,0x70037c19c09e),(313,0x70037c19c097),(315,0x1fa0f4075837017809c),(318,0x7083781a0099),(335,0x7803801a20cb),(336,0x7f02d80dc05b),(340,0x7002e80fe05f),(344,17114685665),(349,8523595823),(350,62129655504975),(355,0xf107583a01ce0a6),(361,12282224793),(363,0xf107083781b80a0),(372,0xf1075839c16e0a9),(373,14698569890),(374,0xeb05e02ec14609a),(379,0x1e20ee07583a01c20cd),(382,69826572509275),(389,0xfd07a03c41c20bb),(390,12282306710),(391,884777),(392,0xf107703a01c20b0),(395,0x7883bc1d609e),(400,0x7f83841be0ae),(404,745549),(409,0x7783801be09e),(411,0xff07803a81cc0e0),(424,0x7883841b8099),(431,17114734767),(440,12215058489),(446,0x7f03801be0da),(455,69826572509278),(548,17114685671),(585,0x3f41ea0f107703841ba0d0),(590,0xec07583281760a3),(614,876589),(617,7584178244),(622,3350807),(624,3219739),(636,68726725288027),(638,0x7e83841ba0ac),(658,69825498677328),(660,0x7e83d01d60e1),(662,6510305302),(668,8523726939),(670,1220676),(674,0xf1077039c1c40c6),(684,0x7f03801b405f),(686,12215189561),(688,6510305300),(719,17114685615),(778,0x7e83b41d609c),(786,0x7a03ac1ce0d2),(789,62129789820970),(790,7584178212),(791,843855),(793,5),(794,69826572509246),(795,16980213949),(796,69825498669118),(797,17114734823),(799,1040463),(800,16980074650),(803,0x7e83c41da09c),(806,8523620414),(808,69826572509222),(815,12483624997),(816,0x1c20d8054826412c088),(817,0x7882f01700a9),(818,16040058974),(819,0x1dc0e8073838816e0af),(822,0x7e83d01b809d),(825,6510305305),(828,753689),(833,8523726945),(834,69826572542049),(836,0x7883b41d609c),(838,69826572542046),(840,6308798531),(841,0x700284136098),(842,2088982),(843,1941540),(846,32989107265556),(847,17114652847),(850,0x7582f01760a3),(851,0x5e02ec14e0a3),(853,0x1700a9050026412c094),(857,7583670308),(866,0x6f82f017609f),(872,8523571262),(876,0x1e00e607001fc0de060),(878,7584178217),(879,753693),(880,794653),(888,8523620374),(892,8523669583),(894,1024045),(898,69826572542014),(905,69825901322319),(906,8389492827),(921,0x1fa0f107703ac1c40ca),(922,0xff06702dc13c096),(924,0x7082e0160099),(927,69826572460111),(929,16980074666),(935,0x7e833017a0bb),(937,0x7e02a00f806c),(942,13691756731),(943,8389353492),(948,8523571222),(950,12282175638),(962,0x7802a00e006c),(965,0xfe07e03800f805f),(971,0x7e03c01d406d),(984,0x1d80eb07103281760ad),(986,0xf007503980fe06f),(991,0x7382dc15e096),(992,0xf1076039c1a00af),(996,0xf007503980fe05e),(1000,0x7e02600f8044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 5 (evenMask 217) (yy_s2193799,get4 yy_s2193799 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 5 yy_s2193799 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (w 0xef40cc81b30385 0x33c29a802f033e 0xcca02bc00b0bca 0x86c25884af0d8a) (w 0x1cc01e85ee80e7 0x175c02285ed00ae 0x80201ec00b0bd6 0x16e417c825704b2)) (q (w 0x14d4082823703aa 0x1cc2f785590436 0x1142f685d7007a 0x86c10380f70016) (w 0x15e02285ed0bae 0x17942f7813d0bd1 0x1bc39940778016 0x5ac352831708fa))) (q (q (w 0x15c103820500ee 0x175c01e80730436 0xf600580450bda 0x2c1aa84b10ab1) (w 0x12c31f8226808b 0x179432680578576 0x12c42f780450016 0x11401c837c808b)) (q (w 0x2e005803d0bce 0x49a01cc3a900f1 0x9440b9403d8752 0x1de030800a808b) (w 0x83203cc17903e1 0x17c2007c205001e 0x3261de85ff0326 0x12bc39a81c10031)))) (q (q (q (w 0x66032806900c2 0x640f8830d02b5 0xd420e80c88033 0x3c0858165096a) (w 0x2c00c8129041a 0x3e0f8814300c2 0x1e1412984f90ea5 0x1e5c030800b0642)) (q (w 0x3c0f8815902a2 0x3e007863b0962 0x3e00780970d29 0x2a00cc31d0015) (w 0x60c03740618632 0x1a601a807280cb 0x39a00fc01f03d5 0x6c127406f8742))) (q (q (w 0x2760fe809c8037 0x3a064c1fd03fd 0x6fc0ad86410892 0xc340f8820d0252) (w 0x33e175800a801f 0x2a073c2850015 0xa2c00540eb851a 0x3e61a0800a81e7)) (q (w 0x2a07dc3430015 0xdbc00540fd868a 0x49e1b9800a820b 0x2a097c3470015) (w 0x31400540cb8196 0x4f6189800a818b 0x2a0a4c3490015 0x254005414b850e))))) (q (q (q (q (w 0x53e18d800a812b 0x342005c31f0015 0xd7405440d1860a 0x7cc39c83708153) (w 0x13fc26e809a82a3 0x23204dc2af04b6 0x4bc31b408d866a 0x81a0acc49b0932)) (q (w 0x9c0c741618196 0x4bc02a416383aa 0x8cc35381bc82cb 0x17e10281e900be) (w 0x5920b9c74f0941 0x6c402241658292 0xb7c082839a808b 0x3e407e8054820b))) (q (q (w 0x3f608481f081f3 0xbea001c1f50005 0x4261c280970256 0x2d404081850031) (w 0xfc0e6805904de 0x6bc1358053054a 0x15741b881f303ae 0xb3c1c2829f0212)) (q (w 0x444096801880a7 0xd74292838b0646 0x7cc0c280770baa 0x15741b8803f00b3) (w 0xb3c1c2829f0212 0x62029c0530582 0x16404b80a50a5a 0x614005405986e2)))) (q (q (q (w 0x2bc03d80110106 0xfc02c810d0216 0x4640eb8051054a 0xb3c14f805300ce) (w 0x15741b8838503e6 0x146062800a8023 0x1aaa029c0ef0b99 0xe2404580970222)) (q (w 0x15740f982f305f6 0x1fc13e405986e2 0xfc18086610242 0x19e1b8855d03e6) (w 0x744078875d0449 0xb840aa8151046a 0x48418080670172 0x19e2ae803f03e6))) (q (q (w 0x172c095832500b1 0x1661b8807700ce 0x5bc092813f0cc5 0xf54038803f03aa) (w 0x1c62ae837103e6 0x1aaa03dc12b094d 0x9d404b824b0a7a 0xfc0f980110de2)) (q (w 0x1c42e585d507a6 0x1641b880670aba 0x4412a816c8023 0x1ea008c37100ce) (w 0x175400885cd0846 0x17441b8806700b2 0xe3c029401180e2 0x17542ae86850b9e)))))) (q (q (q (q (q (w 0x1c42e885cb00b2 0x19c09580110232 0x39c030401186e2 0x24c075800a807f) (w 0x31417680f5019e 0x127a029c11d0292 0x39c02a405981f6 0x10ac0dd406187d2)) (q (w 0x6bc3ae80c680cf 0xfa407980eb01ce 0xe600383a10072 0xcc410a81b909ed) (w 0x5840d74071866a 0x86c01c80070896 0x1ec409e8088800f 0x254105403982f6))) (q (q (w 0xfa201cc039074e 0x25203dc0eb074e 0x1ee062807b02ce 0x6dc03fc04b044d) (w 0x18aa040c4ab085e 0x32c18b4045808a 0x39c005807b80f6 0xb612a802c8017)) (q (w 0x108415e81030089 0xbb2022c68d0e0a 0x18540304083818a 0xf8c23f817280c3) (w 0x32c00c814f01ce 0x66226844b035e 0x64044c127035d 0x81a00cc44d0896)))) (q (q (q (w 0x18410f808b818a 0xe8407d8019009e 0x186023818c8033 0x22a049c4cd0089) (w 0x22e1858647092a 0xec41d780d30039 0x6a00ec3f30c8e 0x45c1788189049a)) (q (w 0x1b7a00dc32309fa 0xecc00f80a5865a 0xeca057c135099a 0x6a05ac01f028a) (w 0x35c100401b8652 0x11602285f28173 0xd8425481b3044d 0xfa063c65106c6))) (q (q (w 0xaec03f403f825e 0xbcc05e830880ff 0x35e26680b4817b 0x81a075c3310485) (w 0x127406740ef8e9e 0x3bc09780e70016 0x8e2005c40d00f6 0xc1c15d8713047e)) (q (w 0x6a40f380eb05e2 0x39e192807b86b2 0x61403a86910135 0xbcc1ab806b0a5a) (w 0xea035c32505e2 0x35a01dc0a50342 0x197c3164075814a 0x642e3409b8bba))))) (q (q (q (q (w 0x81c060861481d7 0x24a077c21b093e 0x1754078c5cf0342 0x10ac11340f58ba2) (w 0x27c150804b0da2 0x175407a85d101d6 0x246048801e81d7 0x86c09a8697093d)) (q (w 0x2140fd85df0b82 0x24a084c0fb01eb 0x9842df409387ea 0x177410d81c9093e) (w 0x3ec086c0eb0126 0x2207dc0eb0212 0x6607d85290032 0x9207dc1c90005))) (q (q (w 0x3d4191808503fa 0xbc40c48090804b 0x43419184fd05e6 0x1852048c0eb004a) (w 0x127c3df804101d2 0x1060f6821b043a 0x6c3b480970bbe 0xd9403f86d08037)) (q (w 0x24400d809f00ff 0x171200cc01901d6 0x182c30386dd0392 0x1040fe80048037) (w 0x87427e8641002a 0x3ac00c801b0bc6 0x6e07885d08033 0x540a181fd0479)))) (q (q (q (w 0x17ec2ee86510c82 0x6400d80250126 0x17140fd80148037 0x175430586dd0bc6) (w 0x18200dc01b0c0e 0xebc1d880d3026e 0x86c02c83f30c2a 0xe1424380ab0012)) (q (w 0xbf42e640258a52 0x962e88633004a 0x7ec0c0815b0479 0x543a186a503fa) (w 0x2400ac21b0c82 0x6c00c80250a52 0x175400a85e2804b 0x5600c801b004a))) (q (q (w 0x1d0c27e80ef038d 0xf943a14019843a 0x86c250827700a2 0x74409c80388037) (w 0x4bc30a805502f6 0x33a012c21b0292 0x86c00d82770106 0x14407981ae8037)) (q (w 0x11fc30a802701de 0x9424f80250036 0x19a012c21b0037 0x1ec05e84a709c2) (w 0x172c19283590352 0xf6400a821b0036 0x176c21180c68037 0x6c2e340278bbe))))))) (q (q (q (q (q (q (w 0x28426680448037 0x1062fa80398be6 0xd742e8868d0b9d 0x6e00d80150082) (w 0x44c1d986b3003d 0x172c2d185b5026a 0x6e2e880150036 0x6c00a835d0b95)) (q (w 0x106111830e8037 0x14b2022c3250175 0x18e415d82270202 0x86c029405186b2) (w 0x1e30a800680a7 0xe3a028c09f00a1 0x1c2e68423018e 0x542e5805100a6))) (q (q (w 0x24c2e740078036 0x1e2e385d1000e 0xe3c0d98363044d 0x1cfc0e485db0ca2) (w 0x6cc08181468037 0x18d41de838f0df2 0x5740e485f10db2 0x86c022802480a7)) (q (w 0x9c00d84aa80c3 0x1c02980610392 0x10433c401b802a 0x18cc2d485bb0083) (w 0x16dc02085a480a7 0xfa4165803e8083 0x6bc30a8055074e 0x32c0628095019e)))) (q (q (q (w 0x6040328045007f 0x1904352821d0e86 0x18cc02980410436 0x61a00dc0150036) (w 0x1d0c114808700fa 0x7ec10d86410d26 0x10401387c88083 0x6c00380390392)) (q (w 0x1acc0384027802a 0x16fc34e813505e6 0x18cc243809304ba 0x6c01c80270006) (w 0x19401f401b802a 0x1a9410e87430302 0x1fa013c21b0c82 0x542ec80270c7e))) (q (q (w 0xfe02880268073 0x12ac15d802f03f1 0xfc39f80a70552 0xbe00a801b0072) (w 0x17643a1817107b9 0x542f982030142 0x1ed43418039805e 0xfe00381c9005e)) (q (w 0x92412584d30229 0x344131814b019e 0x25c0ab81690746 0x1db40f482d3023a) (w 0x86c32080c900ba 0x1a0a020c1fd002a 0xfc04d80410f6a 0xe4017801b000e))))) (q (q (q (q (w 0xbe33980268037 0xbc301808d01ad 0x6c2d785f50bbe 0x7f4042402f802a) (w 0x1e00d8007005e 0x178a00dc6e101ad 0x16cc3398027804e 0xbe00a80070bf2)) (q (w 0xe630383f5020d 0x1c00a860b005e 0xd5c0c88048805f 0x29c2a580a5064a) (w 0x542fc802f004e 0x182c01c80070c16 0x171a003c007002a 0x1da00ac00700e6))) (q (q (w 0x1c00a82b10076 0x8c40fd80d4802b 0x94a013c007002a 0x11241db807700d6) (w 0xb2c34f81af01ee 0x9c02d84b1095e 0x42c00785df000e 0x16c34f81af04e6)) (q (w 0x5425884af0596 0x19cc2d5400f800e 0x27403c80278be2 0x1dc158859f04e6) (w 0x12c425782cb083a 0xbe0078007002a 0xbc003800f066d 0x3c01780a300c6)))) (q (q (q (w 0x19b2003c007002a 0x56420c864702ca 0x5610d805e801f 0xbe2e3801d02c5) (w 0x198a01cc0e70b95 0x7541ea81a50c6e 0x171c01dc1fb000e 0xec22d8039004a)) (q (w 0x124a012c00707b2 0x640f782df0876 0x103401285290b8e 0xba012c03b000e) (w 0xec251800707aa 0xf12012c025076e 0xd7417c82550cca 0xe601d85ca805f))) (q (q (w 0x17341e8847d005e 0x1c01d8025001e 0x1b4415d8264804b 0xe4017c365064a) (w 0x22c02c4025804a 0x30c01240398436 0x9601d85d5000e 0x9401fc0690b8d)) (q (w 0x592012c0070076 0x48c0f7823703a6 0x31406581fd0c8e 0xee10d8641002a) (w 0x1c0058009001d 0x178c01785d88083 0xc5c01180fc808b 0x11f40768733019a)))))) (q (q (q (q (q (w 0x5ac0f786a500ca 0x11410d86410e86 0x94010840d0082 0xec0044023800e) (w 0xee0118007001e 0xd5c2ee80810a71 0x69a020c5d90bc6 0x16dc09883bd0c5e)) (q (w 0x3dc04e80270c66 0x2cc31d841d088a 0x94020835f095e 0x9e01d8023000e) (w 0x8dc09481d3030d 0x1434981f10026 0x19043a1801503fa 0x1c01180270436))) (q (q (w 0x175401785cb000b 0x1c002803f000a 0x172c00d85ce802b 0x2c0044005800a) (w 0x1c00a800f000a 0x11ac1648274800b 0x92c0098237035e 0xbd406d811f0182)) (q (w 0xc8c0f780370c8e 0xb9c047821b0cf2 0x2bc2d686410017 0x1772009c0250062) (w 0x4e0028013015e 0x942d080310015 0x9400985b70c82 0x8ec1a8400b800a)))) (q (q (q (w 0x48405785cf03fa 0x7ba009c0050016 0x7f411d85b7003a 0x2c09080130b6a) (w 0x22005c005004a 0x14005800f0072 0x13f421d804e8017 0x11f420681ef0032)) (q (w 0x1429480090a52 0xb5a002c0070016 0x2bc093811b01f2 0x11ec2e181af03a6) (w 0xfcc00b80e10f82 0x1e00282e7079e 0x1684004c1e1003d 0x170c2468211075e))) (q (q (w 0x7240038005061e 0x1c0718604800f 0x57a003c0050392 0x1c5400285c3026a) (w 0xcc08d810f024e 0x7141f98689017e 0x97c0a1815700de 0xb1c333847908e2)) (q (w 0xe841e782e70a8a 0x1c1748003086e 0x1e00285d28007 0x168c047800905e9) (w 0x1c00b848d0422 0x10c08280888013 0x73c02a80f9023e 0xb9c18882f70276))))) (q (q (q (q (w 0x2e21b83a1079e 0x1c2d1808f0ebe 0xd42001c0030012 0x39434e40098646) (w 0x2c41d9804705de 0x2bc18783fb07fa 0x142a385c302a6 0x140e485d2801f)) (q (w 0x42007c385001e 0x14302800f01f6 0xc004806c801f 0x33c3124003801e) (w 0x261e782c702ae 0xe8400480dd0a89 0xc30685d3086e 0x2a004c005090a))) (q (q (w 0x18ec0048003029a 0xa406f80ac8007 0x40ed84e30986 0x1be404c824d0402) (w 0x7dc04782f30fa2 0x142a385b10bfe 0x1bf410c80b48003 0x1832000c0010013)) (q (w 0xe1400280010012 0x54c05c40018006 0x2e00285470b86 0x2c0ae802d0019) (w 0x183400086f90096 0x2400280030bfe 0xe03a80768003 0x12aa000c0350001)))) (q (q (q (w 0x24306878b00ae 0x7c178400b800a 0x181419284cd014a 0x8400480050bee) (w 0x6000800b00ee 0x55c35281410079 0x1784312807f019e 0x24c31f86050392)) (q (w 0x424286090c1a 0x1a005c009000a 0x89a003c00b0012 0x129c02681030572) (w 0x18342ff84a9048a 0x24005c00501b2 0x1812006c001000e 0x2415880050006))) (q (q (w 0x2dc3594003801a 0xc942b082f10056 0x3403b8006801b 0xc2fb86090a8e) (w 0x1e00480050002 0x151c00680770015 0x1c00285f70c12 0x3fa004c0010006)) (q (w 0x1600281330152 0x1bf4245802b0481 0x1403b832b0c66 0x400380030012) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : (runProg 5 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  intro h26 h32 h42 h43 h44 h49 h50 h52 h58 h59 h61 h64 h90 h95 h96 h100 h107 h114 h123 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h60 : occ 60
  · have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
    have u124 := (R u60 Z3052 60)
    have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
    have u211 := (R u212 Z3335 212)
    have u213 := (R u214 Z3337 214)
    have u140 := (R Z3437 u213 213)
    have u148 := (R Z3512 u211 211)
    have u154 := (R Z3564 u207 207)
    have u170 := (R Z3708 u207 207)
    have u171 := (R Z3716 u205 205)
    have u173 := (R Z3733 u205 205)
    have u176 := (R Z3760 u210 210)
    have u178 := (R Z3776 u207 207)
    have u179 := (R Z3784 u205 205)
    have u181 := (R Z3801 u205 205)
    have u184 := (R Z3828 u210 210)
    have u185 := (R Z3833 u205 205)
    have u25 := (R (R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u61 61) u185 185)
    have u89 := (R u25 Z1216 25)
    have u27 := (R u57 (R u26 (R u25 Z1220 25) 26) 57)
    have u29 := (R u57 (R u26 (R u25 Z1223 25) 26) 57)
    have u17 := (R u57 (R u26 (R u25 Z1225 25) 26) 57)
    have u9 := (R u57 (R u26 (R u25 Z1226 25) 26) 57)
    have good : Claims4 f yy_s2193799 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),(R u96 Z1418 96),(R u50 Z2765 50),Z4157⟩,⟨(R u65 Z399 65),Z1881,(R u121 Z2942 121),(R u65 Z399 65)⟩,⟨(R u7 Z703 7),(R u100 Z2267 100),Z3661,(R u7 Z703 7)⟩,⟨Z1045,(R Z2431 u107 107),(R Z3986 u27 27),Z1045⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u96 Z1522 96),Z2808,(R u70 (R u65 Z62 65) 70)⟩,⟨Z512,(R u70 Z1938 70),(R Z3209 u125 125),Z512⟩,⟨(R u96 Z784 96),(R Z2328 u125 125),Z3898,(R u96 Z784 96)⟩,⟨(R u70 Z1100 70),(R u121 Z2525 121),Z4015,(R u70 Z1100 70)⟩⟩,⟨⟨Z188,(R u65 Z1673 65),Z2838,Z188⟩,⟨Z609,(R u71 Z1993 71),Z3351,Z609⟩,⟨(R (R Z897 u90 90) u114 114),Z2357,Z3930,(R (R Z897 u90 90) u114 114)⟩,⟨(R u71 Z1152 71),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4044,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z309 71),(R u100 Z1778 100),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u71 Z309 71)⟩,⟨(R u6 Z650 6),(R u100 Z2048 100),Z3443,(R u6 Z650 6)⟩,⟨(R (R Z975 u52 52) u148 148),Z2390,Z3964,(R (R Z975 u52 52) u148 148)⟩,⟨(R u26 (R u25 Z1277 25) 26),(R (R (R Z2726 u49 49) u61 61) u181 181),(R Z4088 u29 29),(R u26 (R u25 Z1277 25) 26)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1478 u95 95) u125 125),(R u50 Z2771 50),Z4163⟩,⟨(R Z417 u89 89),Z1890,Z3178,(R Z417 u89 89)⟩,⟨(R u71 Z723 71),(R (R (R Z2299 u41 41) u61 61) u173 173),Z3689,(R u71 Z723 71)⟩,⟨Z1057,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3999,Z1057⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1558 u29 29) u32 32),Z2814,(R u7 (R u1 Z89 1) 7)⟩,⟨Z528,(R u70 Z1949 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z528⟩,⟨(R u65 Z830 65),(R u42 Z2334 42),Z3904,(R u65 Z830 65)⟩,⟨(R u7 Z1116 7),(R u121 Z2532 121),Z4024,(R u7 Z1116 7)⟩⟩,⟨⟨(R u70 Z271 70),Z1687,Z2843,(R u70 Z271 70)⟩,⟨Z619,(R u71 Z2002 71),Z3375,Z619⟩,⟨Z925,Z2365,Z3936,Z925⟩,⟨(R Z1187 u32 32),(R Z2644 u123 123),(R Z4068 u27 27),(R Z1187 u32 32)⟩⟩,⟨⟨(R u71 Z313 71),(R u100 Z1835 100),Z2892,(R u71 Z313 71)⟩,⟨(R u70 Z664 70),Z2061,Z3505,(R u70 Z664 70)⟩,⟨Z1000,Z2398,Z3970,Z1000⟩,⟨(R (R (R Z1370 u89 89) u95 95) u123 123),(R Z2747 u125 125),Z4135,(R (R (R Z1370 u89 89) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u26 Z1499 26),Z2783,(R u65 Z32 65)⟩,⟨(R u42 (R u26 Z440 26) 42),(R Z1901 u69 69),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u42 (R u26 Z440 26) 42)⟩,⟨Z739,Z2306,Z3756,Z739⟩,⟨(R u6 Z1074 6),Z2470,Z4005,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 (R Z1634 u95 95) 96),Z2823,(R u71 (R u65 Z115 65) 71)⟩,⟨Z575,(R u7 Z1967 7),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),Z575⟩,⟨(R u26 Z856 26),(R u42 Z2340 42),(R Z3911 u29 29),(R u26 Z856 26)⟩,⟨(R u7 Z1124 7),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z4030,(R u7 Z1124 7)⟩⟩,⟨⟨(R u70 Z278 70),(R u100 Z1720 100),Z2847,(R u70 Z278 70)⟩,⟨(R Z628 u69 69),Z2025,Z3382,(R Z628 u69 69)⟩,⟨Z933,(R Z2380 u106 106),Z3942,Z933⟩,⟨(R u96 Z1200 96),Z2680,(R Z4073 u27 27),(R u96 Z1200 96)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u100 Z1846 100),(R Z2906 u128 128),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z676 70),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z3546,(R u70 Z676 70)⟩,⟨Z1004,Z2411,Z3976,Z1004⟩,⟨(R (R (R Z1374 u89 89) u95 95) u123 123),(R Z2752 u125 125),Z4141,(R (R (R Z1374 u89 89) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u96 Z1510 96),Z2794,(R u6 (R u1 Z36 1) 6)⟩,⟨(R u43 Z481 43),(R u6 Z1923 6),(R (R Z3205 u125 125) u128 128),(R u43 Z481 43)⟩,⟨(R u96 Z771 96),(R Z2323 u125 125),Z3854,(R u96 Z771 96)⟩,⟨(R u70 Z1091 70),(R Z2484 u128 128),Z4011,(R u70 Z1091 70)⟩⟩,⟨⟨Z141,(R (R u96 (R Z1638 u95 95) 96) u128 128),Z2834,Z141⟩,⟨Z579,(R u7 Z1976 7),Z3318,Z579⟩,⟨Z872,Z2345,Z3924,Z872⟩,⟨(R u71 Z1139 71),Z2613,Z4039,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 Z301 71),(R u43 Z1763 43),Z2858,(R u71 Z301 71)⟩,⟨(R u6 Z642 6),Z2039,Z3388,(R u6 Z642 6)⟩,⟨Z942,Z2385,(R Z3950 u27 27),Z942⟩,⟨(R u26 (R u25 Z1271 25) 26),Z2700,(R Z4082 u29 29),(R u26 (R u25 Z1271 25) 26)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u100 Z1851 100),(R Z2910 u128 128),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z691 7),(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z3610,(R u7 Z691 7)⟩,⟨Z1037,Z2422,Z3980,Z1037⟩,⟨(R u60 Z1395 60),(R u50 Z2758 50),Z4146,(R u60 Z1395 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1462,(R u50 Z2766 50),Z4158⟩,⟨(R u65 Z403 65),Z1884,(R (R (R u121 (R Z2945 u89 89) 121) u123 123) u125 125),(R u65 Z403 65)⟩,⟨(R u7 Z706 7),(R (R (R Z2272 u106 106) u107 107) u124 124),Z3663,(R u7 Z706 7)⟩,⟨Z1048,(R Z2433 u107 107),(R Z3987 u29 29),Z1048⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u96 Z1523 96),Z2811,(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z522 u107 107),(R u70 Z1941 70),Z3211,(R Z522 u107 107)⟩,⟨Z787,Z2329,Z3900,Z787⟩,⟨(R u70 Z1103 70),(R u121 Z2528 121),(R Z4017 u27 27),(R u70 Z1103 70)⟩⟩,⟨⟨(R u6 Z261 6),(R u65 Z1676 65),Z2839,(R u6 Z261 6)⟩,⟨Z612,(R u71 Z1994 71),Z3352,Z612⟩,⟨Z898,Z2358,Z3931,Z898⟩,⟨(R u71 Z1155 71),Z2639,Z4046,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z310 71),Z1784,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u71 Z310 71)⟩,⟨(R u6 Z651 6),(R u100 Z2049 100),Z3471,(R u6 Z651 6)⟩,⟨(R (R Z976 u52 52) u148 148),Z2392,Z3967,(R (R Z976 u52 52) u148 148)⟩,⟨(R u26 Z1281 26),Z2729,(R Z4089 u29 29),(R u26 Z1281 26)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1479 u89 89) u125 125),Z2777,Z4164⟩,⟨Z421,Z1892,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z421⟩,⟨(R u71 Z727 71),(R (R (R Z2302 u41 41) u61 61) u173 173),Z3690,(R u71 Z727 71)⟩,⟨(R u6 Z1069 6),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4000,(R u6 Z1069 6)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1625 96),Z2815,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z550 u44 44) u140 140),(R u70 Z1951 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R Z550 u44 44) u140 140)⟩,⟨(R u65 Z837 65),(R u42 Z2335 42),Z3905,(R u65 Z837 65)⟩,⟨(R u7 Z1118 7),(R Z2537 u114 114),Z4026,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z272 70),Z1693,Z2844,(R u70 Z272 70)⟩,⟨Z622,(R u71 Z2004 71),Z3376,Z622⟩,⟨Z926,Z2369,Z3937,Z926⟩,⟨Z1193,(R Z2645 u123 123),(R Z4069 u27 27),Z1193⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u100 Z1837 100),Z2898,(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z667 70),(R u121 Z2107 121),Z3519,(R u70 Z667 70)⟩,⟨Z1001,(R u43 Z2399 43),Z3971,Z1001⟩,⟨(R (R (R Z1371 u89 89) u95 95) u123 123),(R Z2748 u125 125),Z4136,(R (R (R Z1371 u89 89) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u26 Z1500 26),Z2787,(R u65 Z33 65)⟩,⟨Z448,(R u6 Z1912 6),Z3201,Z448⟩,⟨Z752,Z2311,Z3810,Z752⟩,⟨(R u6 Z1077 6),Z2476,Z4006,(R u6 Z1077 6)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u96 (R Z1635 u95 95) 96) u128 128),Z2824,(R u71 (R u65 Z125 65) 71)⟩,⟨Z576,(R u7 Z1968 7),(R (R (R Z3261 u95 95) u125 125) u128 128),Z576⟩,⟨(R u50 Z858 50),(R u42 Z2341 42),(R Z3912 u29 29),(R u50 Z858 50)⟩,⟨(R u7 Z1127 7),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z4031,(R u7 Z1127 7)⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1744 u106 106) u114 114),Z2850,(R u70 Z279 70)⟩,⟨Z633,(R Z2033 u36 36),Z3384,Z633⟩,⟨Z935,(R Z2381 u106 106),Z3944,Z935⟩,⟨(R u96 Z1204 96),(R u100 Z2683 100),(R Z4075 u27 27),(R u96 Z1204 96)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u100 Z1847 100),(R Z2907 u128 128),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z679 70),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z3550,(R u70 Z679 70)⟩,⟨(R (R (R Z1025 u5 5) u17 17) u29 29),Z2412,Z3977,(R (R (R Z1025 u5 5) u17 17) u29 29)⟩,⟨Z1375,Z2753,Z4142,Z1375⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u96 Z1511 96),(R Z2804 u114 114),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z495 u9 9) u27 27),(R u6 Z1924 6),(R (R Z3206 u125 125) u128 128),(R (R Z495 u9 9) u27 27)⟩,⟨(R u96 Z775 96),(R Z2325 u125 125),Z3866,(R u96 Z775 96)⟩,⟨(R u70 Z1093 70),(R Z2485 u128 128),Z4012,(R u70 Z1093 70)⟩⟩,⟨⟨(R Z163 u36 36),(R (R u96 Z1639 96) u128 128),Z2835,(R Z163 u36 36)⟩,⟨Z580,(R u7 Z1977 7),Z3319,Z580⟩,⟨(R Z892 u90 90),(R u42 Z2346 42),Z3927,(R Z892 u90 90)⟩,⟨(R u71 Z1142 71),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z4040,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z302 71),(R Z1769 u36 36),Z2859,(R u71 Z302 71)⟩,⟨(R u6 Z644 6),(R u100 Z2042 100),Z3427,(R u6 Z644 6)⟩,⟨Z947,(R u43 Z2387 43),(R Z3951 u29 29),Z947⟩,⟨(R u26 (R u25 Z1272 25) 26),(R (R (R Z2721 u49 49) u61 61) u181 181),(R Z4084 u29 29),(R u26 (R u25 Z1272 25) 26)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1852,(R Z2911 u128 128),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z694 7),(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),Z3613,(R u7 Z694 7)⟩,⟨Z1039,Z2424,Z3981,Z1039⟩,⟨(R u96 Z1406 96),(R u50 Z2759 50),Z4153,(R u96 Z1406 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z1476 u89 89) u95 95) u125 125),Z2768,Z4160⟩,⟨(R u65 Z405 65),Z1886,(R (R (R (R Z2998 u90 90) u106 106) u114 114) u124 124),(R u65 Z405 65)⟩,⟨(R u71 Z714 71),Z2276,Z3665,(R u71 Z714 71)⟩,⟨(R Z1051 u69 69),Z2435,(R Z3988 u29 29),(R Z1051 u69 69)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1532 u90 90),Z2812,(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z526 u107 107),(R u70 Z1946 70),Z3231,(R Z526 u107 107)⟩,⟨(R u65 Z821 65),(R u42 Z2330 42),Z3901,(R u65 Z821 65)⟩,⟨Z1105,(R u121 Z2529 121),(R Z4018 u29 29),Z1105⟩⟩,⟨⟨(R u6 Z262 6),(R u65 Z1679 65),Z2840,(R u6 Z262 6)⟩,⟨Z616,(R u71 Z1999 71),Z3372,Z616⟩,⟨Z905,Z2359,Z3932,Z905⟩,⟨Z1163,(R Z2641 u123 123),Z4047,Z1163⟩⟩,⟨⟨(R u71 Z311 71),(R Z1798 u107 107),Z2886,(R u71 Z311 71)⟩,⟨(R u6 Z653 6),Z2051,Z3472,(R u6 Z653 6)⟩,⟨(R (R Z977 u52 52) u148 148),(R u43 Z2394 43),Z3968,(R (R Z977 u52 52) u148 148)⟩,⟨(R (R (R u26 Z1295 26) u58 58) u154 154),Z2736,Z4132,(R (R (R u26 Z1295 26) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1480 u89 89) u95 95) u125 125),Z2781,Z4167⟩,⟨(R u42 Z434 42),Z1895,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u42 Z434 42)⟩,⟨(R u71 Z730 71),Z2303,Z3696,(R u71 Z730 71)⟩,⟨(R u6 Z1071 6),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4003,(R u6 Z1071 6)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u96 Z1627 96),Z2817,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z553 u44 44) u140 140),Z1952,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z553 u44 44) u140 140)⟩,⟨(R Z840 u89 89),(R u42 Z2336 42),Z3906,(R Z840 u89 89)⟩,⟨(R u7 Z1120 7),(R u50 Z2560 50),Z4027,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 Z273 70),(R u50 (R u42 Z1701 42) 50),Z2845,(R u70 Z273 70)⟩,⟨Z625,Z2005,Z3378,Z625⟩,⟨Z929,Z2371,Z3938,Z929⟩,⟨(R u96 Z1194 96),(R Z2646 u123 123),(R Z4071 u27 27),(R u96 Z1194 96)⟩⟩,⟨⟨Z315,(R u100 Z1839 100),Z2901,Z315⟩,⟨(R u70 Z668 70),(R u121 Z2109 121),Z3524,(R u70 Z668 70)⟩,⟨Z1002,(R u43 Z2401 43),Z3972,Z1002⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z2750 u125 125),Z4138,(R (R Z1372 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1505 u29 29) u32 32),Z2788,(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z472 u90 90) u106 106),(R u6 Z1918 6),Z3202,(R (R Z472 u90 90) u106 106)⟩,⟨(R Z760 u32 32),Z2315,Z3823,(R Z760 u32 32)⟩,⟨(R u70 Z1086 70),(R Z2482 u128 128),Z4007,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u96 (R Z1636 u95 95) 96) u128 128),Z2829,(R u71 (R u65 Z126 65) 71)⟩,⟨Z577,(R u7 Z1973 7),(R (R (R Z3263 u95 95) u123 123) u125 125),Z577⟩,⟨(R u50 (R u26 Z860 26) 50),(R u42 Z2342 42),Z3921,(R u50 (R u26 Z860 26) 50)⟩,⟨(R u7 Z1129 7),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R Z4033 u27 27),(R u7 Z1129 7)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1746,Z2855,(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z638 6),(R Z2034 u36 36),Z3385,(R u6 Z638 6)⟩,⟨Z937,Z2382,Z3945,Z937⟩,⟨(R u96 Z1207 96),(R u100 Z2692 100),(R Z4076 u27 27),(R u96 Z1207 96)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u100 Z1848 100),Z2908,(R u7 (R u6 Z319 6) 7)⟩,⟨Z682,(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z3551,Z682⟩,⟨Z1032,Z2416,Z3978,Z1032⟩,⟨(R u60 (R u26 Z1390 26) 60),(R u50 Z2754 50),Z4143,(R u60 (R u26 Z1390 26) 60)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1516,Z2806,(R u6 (R u1 Z41 1) 6)⟩,⟨Z503,(R u6 Z1925 6),(R (R Z3207 u125 125) u128 128),Z503⟩,⟨(R u96 Z777 96),(R Z2326 u125 125),Z3868,(R u96 Z777 96)⟩,⟨(R u70 Z1097 70),(R Z2486 u128 128),Z4013,(R u70 Z1097 70)⟩⟩,⟨⟨(R Z164 u36 36),(R u1 Z1644 1),Z2836,(R Z164 u36 36)⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),(R u7 Z1978 7),Z3320,(R (R (R Z601 u5 5) u9 9) u29 29)⟩,⟨(R (R Z895 u90 90) u114 114),(R u42 Z2348 42),Z3928,(R (R Z895 u90 90) u114 114)⟩,⟨(R u71 Z1146 71),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z4042,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 Z303 71),(R u100 Z1773 100),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u71 Z303 71)⟩,⟨(R u6 Z647 6),(R u100 Z2043 100),Z3430,(R u6 Z647 6)⟩,⟨Z951,(R u43 Z2388 43),(R Z3952 u29 29),Z951⟩,⟨(R u26 (R u25 Z1274 25) 26),(R (R (R Z2722 u49 49) u61 61) u181 181),(R Z4085 u29 29),(R u26 (R u25 Z1274 25) 26)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1874 u5 5),(R u121 Z2932 121),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z695 7),(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),Z3645,(R u7 Z695 7)⟩,⟨Z1041,(R Z2429 u107 107),Z3982,Z1041⟩,⟨(R u96 Z1407 96),(R u50 Z2760 50),Z4154,(R u96 Z1407 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z1477 u89 89) u95 95) u125 125),(R u50 Z2770 50),Z4161⟩,⟨(R u65 Z412 65),Z1889,Z3158,(R u65 Z412 65)⟩,⟨(R u71 Z717 71),(R (R (R Z2297 u41 41) u61 61) u173 173),Z3668,(R u71 Z717 71)⟩,⟨(R Z1053 u69 69),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3998,(R Z1053 u69 69)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z1555 u27 27) u29 29) u32 32),Z2813,(R u70 (R u65 Z68 65) 70)⟩,⟨Z527,(R u70 Z1947 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z527⟩,⟨(R u65 Z824 65),Z2332,Z3902,(R u65 Z824 65)⟩,⟨Z1110,(R u121 Z2531 121),Z4023,Z1110⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u65 Z1682 65),Z2841,(R u6 (R Z264 u5 5) 6)⟩,⟨Z618,(R u71 Z2000 71),Z3373,Z618⟩,⟨(R (R Z919 u17 17) u27 27),Z2363,Z3935,(R (R Z919 u17 17) u27 27)⟩,⟨(R Z1184 u32 32),(R Z2642 u123 123),(R (R Z4063 u27 27) u29 29),(R Z1184 u32 32)⟩⟩,⟨⟨(R u71 Z312 71),(R u100 Z1828 100),Z2889,(R u71 Z312 71)⟩,⟨(R u70 Z661 70),(R u100 Z2054 100),Z3501,(R u70 Z661 70)⟩,⟨Z998,Z2396,Z3969,Z998⟩,⟨Z1356,Z2745,Z4134,Z1356⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1481,Z2782,(R u65 Z31 65)⟩,⟨(R u42 (R u26 Z437 26) 42),(R Z1900 u69 69),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u42 (R u26 Z437 26) 42)⟩,⟨(R Z735 u95 95),Z2304,Z3749,(R Z735 u95 95)⟩,⟨(R u6 Z1073 6),Z2462,Z4004,(R u6 Z1073 6)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u96 Z1630 96),Z2820,(R u7 (R u1 Z101 1) 7)⟩,⟨Z574,(R u7 Z1965 7),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),Z574⟩,⟨Z845,Z2339,(R Z3910 u27 27),Z845⟩,⟨(R u7 Z1122 7),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z4028,(R u7 Z1122 7)⟩⟩,⟨⟨(R u70 Z277 70),(R u50 (R u42 Z1710 42) 50),Z2846,(R u70 Z277 70)⟩,⟨(R Z627 u69 69),Z2011,Z3380,(R Z627 u69 69)⟩,⟨Z931,(R Z2377 u106 106),Z3940,Z931⟩,⟨(R u96 Z1198 96),(R u100 Z2679 100),(R Z4072 u27 27),(R u96 Z1198 96)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u100 Z1842 100),Z2904,(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z674 70),(R u42 Z2135 42),Z3545,(R u70 Z674 70)⟩,⟨Z1003,Z2410,Z3975,Z1003⟩,⟨(R (R Z1373 u95 95) u123 123),(R Z2751 u125 125),Z4139,(R (R Z1373 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1509 96),Z2793,Z35⟩,⟨Z474,(R u6 Z1920 6),Z3203,Z474⟩,⟨(R Z763 u32 32),Z2317,Z3824,(R Z763 u32 32)⟩,⟨(R u70 Z1089 70),Z2483,Z4008,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u96 (R Z1637 u95 95) 96) u128 128),Z2833,(R u71 (R u65 Z127 65) 71)⟩,⟨Z578,(R u7 Z1974 7),Z3317,Z578⟩,⟨(R u50 (R u26 Z863 26) 50),Z2343,Z3922,(R u50 (R u26 Z863 26) 50)⟩,⟨(R u7 Z1130 7),Z2594,(R Z4034 u29 29),(R u7 Z1130 7)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u43 Z1760 43),Z2857,(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z641 6),(R u100 Z2038 100),Z3386,(R u6 Z641 6)⟩,⟨Z939,(R u43 Z2383 43),Z3946,Z939⟩,⟨Z1212,(R (R Z2695 u114 114) u124 124),(R Z4081 u29 29),Z1212⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u100 Z1850 100),(R Z2909 u128 128),(R u71 (R u70 Z342 70) 71)⟩,⟨Z686,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3602,Z686⟩,⟨Z1035,Z2418,Z3979,Z1035⟩,⟨(R u60 (R u26 Z1391 26) 60),Z2755,Z4145,(R u60 (R u26 Z1391 26) 60)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1517,Z2807,(R u6 (R u1 Z42 1) 6)⟩,⟨Z506,(R u70 Z1935 70),(R (R Z3208 u125 125) u128 128),Z506⟩,⟨(R u96 Z781 96),(R Z2327 u125 125),Z3897,(R u96 Z781 96)⟩,⟨(R u70 Z1099 70),(R Z2487 u128 128),Z4014,(R u70 Z1099 70)⟩⟩,⟨⟨(R u100 Z187 100),(R u1 Z1647 1),Z2837,(R u100 Z187 100)⟩,⟨Z607,(R u71 Z1988 71),Z3321,Z607⟩,⟨(R (R Z896 u90 90) u114 114),Z2353,Z3929,(R (R Z896 u90 90) u114 114)⟩,⟨(R u71 Z1148 71),(R (R (R Z2617 u49 49) u52 52) u179 179),Z4043,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z308 71),(R u100 Z1775 100),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u71 Z308 71)⟩,⟨(R u6 Z648 6),Z2045,Z3441,(R u6 Z648 6)⟩,⟨(R (R Z973 u52 52) u148 148),(R u43 Z2389 43),Z3962,(R (R Z973 u52 52) u148 148)⟩,⟨(R u26 (R u25 Z1275 25) 26),(R (R (R Z2725 u49 49) u61 61) u181 181),(R Z4086 u29 29),(R u26 (R u25 Z1275 25) 26)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1875 u5 5),(R u121 Z2933 121),(R u65 Z396 65)⟩,⟨(R u7 Z700 7),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3651,(R u7 Z700 7)⟩,⟨Z1043,(R Z2430 u107 107),(R Z3985 u27 27),Z1043⟩,⟨Z1409,(R u50 Z2764 50),Z4156,Z1409⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=5) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    exact refute (finish_target 5 217 checked0 yy_prog1 yy_ready1)
  · have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
    have good : Claims4 f s2195390 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R u1 Z17 1),(R u1 Z17 1)⟩,Z990,(R u6 Z1923 6),Z2819⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3986,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1184 u32 32),(R u100 Z2266 100),(R Z3102 u123 123)⟩,⟨⟨Z577,Z4141,Z577,Z577⟩,Z1411,(R u43 Z2399 43),Z3433⟩,⟨(R u96 Z771 96),(R u65 Z1670 65),(R u100 Z2681 100),Z3716⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3921,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1035,(R u7 Z1965 7),Z2844⟩,⟨⟨(R u65 Z403 65),Z4012,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 (R u26 Z1226 26) 57),Z2315,Z3211⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,Z1460,(R (R Z2456 u44 44) u64 64),Z3512⟩,⟨(R u65 Z837 65),(R u43 Z1763 43),Z2729,Z3762⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3940,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u6 Z1074 6),(R u71 Z2003 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z4039,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u26 Z1281 26),(R u42 Z2341 42),Z3320⟩,⟨(R u70 Z661 70),(R u96 Z1509 96),(R Z2484 u128 128),Z3574⟩,⟨Z903,(R u100 Z1842 100),(R u50 Z2764 50),Z3806⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3968,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1118 7),Z2061,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z524 u107 107),Z4076,(R Z524 u107 107),(R Z524 u107 107)⟩,(R (R Z1370 u95 95) u123 123),(R Z2378 u106 106),Z3375⟩,⟨(R u7 Z701 7),(R Z1558 u32 32),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3620⟩,⟨Z939,Z1884,(R Z2801 u114 114),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3898,(R u65 Z23 65),(R u65 Z23 65)⟩,Z999,(R u70 Z1938 70),Z2824⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3998,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1193,(R (R Z2272 u106 106) u107 107),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z586,Z4145,Z586,Z586⟩,Z1421,Z2411,Z3441⟩,⟨(R u96 Z781 96),(R u65 Z1679 65),Z2691,Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3927,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1043,(R u7 Z1974 7),Z2849⟩,⟨⟨(R u65 Z411 65),Z4017,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1234 57),(R Z2325 u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4167,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1477 u95 95) u125 125),(R (R Z2460 u44 44) u64 64),Z3521⟩,⟨(R u50 (R u26 Z854 26) 50),(R u100 Z1778 100),(R Z2747 u125 125),Z3778⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3944,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1089 70),Z2019,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u43 Z478 43),Z4044,(R u43 Z478 43),(R u43 Z478 43)⟩,(R (R u26 Z1293 26) u58 58),(R u42 Z2346 42),Z3328⟩,⟨(R u70 Z673 70),Z1517,(R u121 Z2525 121),Z3579⟩,⟨Z913,(R u100 Z1849 100),Z2768,Z3826⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3972,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨Z528,Z4085,Z528,Z528⟩,(R (R Z1374 u95 95) u123 123),(R u43 Z2383 43),Z3384⟩,⟨(R u71 Z714 71),(R u96 Z1627 96),Z2621,Z3665⟩,⟨Z950,Z1892,Z2806,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3903,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,(R u70 Z1946 70),Z2835⟩,⟨⟨Z368,Z4004,Z368,Z368⟩,Z1202,(R (R Z2299 u41 41) u61 61),Z3201⟩,⟨⟨(R Z601 u5 5),(R Z4155 u60 60),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1431,Z2422,Z3469⟩,⟨(R u1 Z795 1),(R u42 Z1698 42),Z2700,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3931,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1053 u69 69),(R u71 Z1988 71),Z2855⟩,⟨⟨(R u26 Z424 26),Z4026,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u121 Z1258 121),Z2329,(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128)⟩,⟨(R u6 Z635 6),Z1481,Z2465,Z3550⟩,⟨(R u50 (R u26 Z863 26) 50),(R u100 Z1829 100),(R Z2752 u125 125),Z3784⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3950,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1099 70),(R u100 Z2038 100),Z2901⟩,⟨⟨(R u43 Z487 43),Z4063,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1328,Z2358,Z3337⟩,⟨(R u70 Z679 70),Z1545,(R u121 Z2532 121),Z3593⟩,⟨Z925,Z1860,Z2781,Z3830⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3976,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),(R (R (R u42 Z2143 42) u44 44) u58 58),(R u121 Z2973 121)⟩,⟨⟨(R Z551 u44 44),Z4089,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1383,(R u43 Z2388 43),Z3390⟩,⟨(R u71 Z727 71),(R (R u96 (R Z1636 u95 95) 96) u128 128),(R Z2641 u123 123),Z3691⟩,⟨(R Z973 u52 52),Z1905,Z2810,Z3877⟩⟩⟩,⟨⟨⟨⟨Z35,Z3909,Z35,Z35⟩,Z1022,(R u70 Z1951 70),Z2839⟩,⟨⟨(R u1 Z382 1),Z4008,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1216,Z2304,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z609,(R Z4159 u60 60),Z609,Z609⟩,(R Z1451 u61 61),(R Z2431 u107 107),Z3501⟩,⟨(R u65 Z824 65),(R (R Z1744 u106 106) u114 114),(R (R Z2721 u49 49) u61 61),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3935,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1065 6),(R u71 Z1997 71),Z2859⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z4030,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u26 Z1271 26),(R u42 Z2334 42),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨(R u6 Z644 6),Z1490,Z2474,Z3568⟩,⟨(R (R Z896 u90 90) u114 114),(R u100 Z1834 100),(R u50 Z2758 50),Z3792⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3962,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1105,(R u100 Z2048 100),Z2908⟩,⟨⟨Z503,Z4072,Z503,Z503⟩,(R Z1344 u59 59),Z2369,Z3352⟩,⟨(R u7 Z694 7),Z1550,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3606⟩,⟨Z931,(R Z1875 u5 5),Z2788,Z3837⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3980,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3098⟩,⟨⟨Z569,Z4136,Z569,Z569⟩,(R u96 Z1407 96),(R u43 Z2393 43),Z3422⟩,⟨Z746,Z1640,(R Z2646 u123 123),Z3710⟩,⟨Z981,(R u6 Z1915 6),Z2814,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,(R u6 Z1924 6),Z2820⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3987,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1187 u32 32),(R u100 Z2267 100),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z578,Z4142,Z578,Z578⟩,(R u96 Z1418 96),(R u43 Z2401 43),Z3434⟩,⟨Z772,(R u65 Z1673 65),Z2682,Z3718⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3922,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1037,(R u7 Z1967 7),Z2845⟩,⟨⟨(R u65 Z405 65),Z4013,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1229 57),Z2317,Z3231⟩,⟨⟨Z619,Z4164,Z619,Z619⟩,Z1462,(R Z2457 u44 44),Z3515⟩,⟨Z840,(R Z1769 u36 36),Z2730,Z3763⟩⟩,⟨⟨⟨Z188,Z3941,Z188,Z188⟩,(R u6 Z1077 6),(R u71 Z2004 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z4040,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R u26 Z1283 26),(R u42 Z2342 42),Z3321⟩,⟨(R u70 Z667 70),(R u96 Z1510 96),(R Z2485 u128 128),Z3575⟩,⟨Z905,(R u100 Z1846 100),(R u50 Z2765 50),Z3817⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3969,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1120 7),(R u121 Z2107 121),(R u121 Z2932 121)⟩,⟨⟨(R Z525 u107 107),Z4081,(R Z525 u107 107),(R Z525 u107 107)⟩,(R (R Z1371 u95 95) u123 123),(R Z2380 u106 106),Z3376⟩,⟨(R u7 Z703 7),(R Z1559 u32 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3651⟩,⟨Z942,Z1886,(R Z2802 u114 114),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1000,(R u70 Z1940 70),Z2829⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3999,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 Z1194 96),Z2276,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z590,Z4146,Z590,Z590⟩,(R Z1425 u90 90),Z2412,Z3443⟩,⟨(R u96 Z784 96),(R u65 Z1682 65),(R u100 Z2692 100),Z3724⟩⟩,⟨⟨⟨Z88,Z3928,Z88,Z88⟩,Z1045,(R u7 Z1976 7),Z2850⟩,⟨⟨(R u65 Z412 65),Z4018,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1235 57),(R Z2326 u125 125),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z628 u69 69),(R (R Z1478 u95 95) u125 125),(R (R Z2461 u44 44) u64 64),Z3527⟩,⟨(R u26 Z856 26),Z1784,(R Z2748 u125 125),Z3780⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3945,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1091 70),Z2025,Z2886⟩,⟨⟨Z480,(R Z4045 u60 60),Z480,Z480⟩,(R (R u26 Z1294 26) u58 58),(R u42 Z2348 42),Z3331⟩,⟨(R u70 Z674 70),(R u96 Z1522 96),(R u121 Z2528 121),Z3581⟩,⟨Z916,(R u100 Z1850 100),(R u50 Z2770 50),Z3827⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3973 u60 60),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨Z529,Z4086,Z529,Z529⟩,Z1375,Z2384,Z3385⟩,⟨(R u71 Z717 71),(R u96 Z1630 96),Z2624,Z3668⟩,⟨Z951,Z1895,Z2807,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3904,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,(R u70 Z1947 70),Z2836⟩,⟨⟨(R u1 Z373 1),Z4005,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u96 Z1204 96),(R (R Z2301 u41 41) u61 61),Z3202⟩,⟨⟨(R Z602 u5 5),Z4156,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1439,Z2424,Z3470⟩,⟨(R u1 Z806 1),(R u50 (R u42 Z1701 42) 50),Z2703,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3932,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1054 u69 69),(R u71 Z1991 71),Z2856⟩,⟨⟨(R u42 Z428 42),Z4027,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u121 Z1260 121),(R u42 Z2330 42),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128)⟩,⟨(R u6 Z638 6),(R u26 Z1486 26),Z2468,Z3563⟩,⟨Z872,(R u100 Z1830 100),Z2753,Z3786⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3951,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1100 70),(R u100 Z2042 100),Z2904⟩,⟨⟨(R u43 Z490 43),Z4068,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1330,Z2359,Z3339⟩,⟨Z682,Z1546,(R Z2537 u114 114),Z3596⟩,⟨Z926,Z1866,Z2782,Z3831⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3977,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1146 71),(R u43 Z2188 43),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩,⟨⟨(R Z553 u44 44),Z4132,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u26 Z1389 26),(R u43 Z2389 43),Z3403⟩,⟨(R u71 Z730 71),(R (R u96 (R Z1637 u95 95) 96) u128 128),(R Z2642 u123 123),Z3696⟩,⟨(R Z974 u52 52),(R u6 Z1909 6),Z2811,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3910,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1025 u5 5),Z1952,Z2840⟩,⟨⟨(R u1 Z385 1),(R Z4009 u60 60),(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 (R u26 Z1220 26) 57),Z2306,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z610,Z4160,Z610,Z610⟩,(R Z1453 u61 61),(R Z2433 u107 107),Z3508⟩,⟨(R u65 Z830 65),Z1746,(R (R Z2722 u49 49) u61 61),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3936,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1067 6),(R u71 Z1999 71),Z2862⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z4031,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u26 Z1274 26),(R u42 Z2335 42),Z3317⟩,⟨(R u6 Z647 6),(R u26 Z1499 26),Z2476,Z3569⟩,⟨(R (R Z897 u90 90) u114 114),(R u100 Z1837 100),(R u50 Z2759 50),Z3801⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3963,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1110,(R u100 Z2049 100),(R Z2909 u128 128)⟩,⟨⟨Z506,Z4073,Z506,Z506⟩,(R Z1345 u59 59),Z2371,Z3353⟩,⟨(R u7 Z695 7),Z1552,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3610⟩,⟨Z933,Z1880,Z2793,Z3839⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3981,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1158 u95 95),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R (R Z3099 u123 123) u128 128)⟩,⟨⟨Z574,(R Z4137 u60 60),Z574,Z574⟩,(R u96 Z1408 96),(R u43 Z2394 43),Z3425⟩,⟨(R Z760 u32 32),(R u1 Z1644 1),Z2678,Z3712⟩,⟨Z983,(R u6 Z1918 6),Z2815,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3896,(R u65 Z21 65),(R u65 Z21 65)⟩,Z995,(R u6 Z1925 6),Z2821⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3988,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1190,Z2268,Z3158⟩,⟨⟨Z579,Z4143,Z579,Z579⟩,(R u96 Z1419 96),Z2406,Z3437⟩,⟨(R u96 Z775 96),(R u65 Z1675 65),(R u100 Z2683 100),Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3923,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1039,(R u7 Z1968 7),Z2846⟩,⟨⟨(R u65 Z408 65),Z4014,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1231 57),Z2320,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z622,(R Z4165 u60 60),Z622,Z622⟩,Z1471,(R (R Z2458 u44 44) u64 64),Z3517⟩,⟨Z845,(R u100 Z1773 100),Z2736,Z3775⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3942,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1079,Z2005,(R Z2883 u64 64)⟩,⟨⟨Z474,Z4042,Z474,Z474⟩,(R (R u26 Z1291 26) u58 58),Z2343,Z3323⟩,⟨(R u70 Z668 70),(R u96 Z1511 96),(R Z2486 u128 128),Z3577⟩,⟨Z907,(R u100 Z1847 100),(R u50 Z2766 50),Z3823⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3970,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1124 7),(R u121 Z2109 121),(R u121 Z2933 121)⟩,⟨⟨(R Z526 u107 107),Z4082,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1372 u123 123),(R Z2381 u106 106),Z3380⟩,⟨(R u7 Z704 7),(R u96 Z1624 96),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3661⟩,⟨Z945,Z1889,(R Z2804 u114 114),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,(R u70 Z1941 70),Z2833⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4000,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u96 Z1198 96),Z2280,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z596,Z4153,Z596,Z596⟩,Z1428,Z2416,Z3445⟩,⟨Z787,Z1687,(R u100 Z2693 100),Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3929,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1048,(R u7 Z1977 7),Z2853⟩,⟨⟨Z417,Z4023,Z417,Z417⟩,(R u121 Z1255 121),(R Z2327 u125 125),(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z631 u69 69),(R Z1479 u125 125),Z2462,Z3545⟩,⟨(R u50 Z858 50),(R Z1798 u107 107),(R Z2750 u125 125),Z3782⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3946,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1093 70),(R Z2033 u36 36),Z2889⟩,⟨⟨(R u43 Z481 43),Z4046,(R u43 Z481 43),(R u43 Z481 43)⟩,(R (R u26 Z1295 26) u58 58),Z2353,Z3333⟩,⟨(R u70 Z676 70),(R u96 Z1523 96),(R u121 Z2529 121),Z3589⟩,⟨Z919,(R u100 Z1851 100),(R u50 Z2771 50),Z3828⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3974 u60 60),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1130 7),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨(R Z549 u44 44),(R Z4087 u60 60),(R Z549 u44 44),(R Z549 u44 44)⟩,(R u26 Z1377 26),Z2385,Z3386⟩,⟨(R u71 Z721 71),(R u96 (R Z1634 u95 95) 96),Z2627,Z3689⟩,⟨Z952,(R Z1900 u69 69),Z2808,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3905,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1013,(R u70 Z1949 70),Z2837⟩,⟨⟨(R u1 Z376 1),Z4006,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u96 Z1207 96),(R (R Z2302 u41 41) u61 61),Z3204⟩,⟨⟨(R Z604 u5 5),Z4157,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1442,(R Z2429 u107 107),Z3471⟩,⟨(R u1 Z809 1),(R u50 (R u42 Z1710 42) 50),Z2704,Z3749⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3933 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1057,(R u71 Z1993 71),Z2857⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z4028,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R u121 Z1261 121),Z2332,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩,⟨(R u6 Z641 6),(R u26 Z1487 26),Z2470,Z3564⟩,⟨(R Z892 u90 90),(R u100 Z1832 100),(R u50 Z2754 50),Z3787⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3952,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1102 70),(R u100 Z2043 100),(R Z2906 u128 128)⟩,⟨⟨(R u43 Z493 43),Z4069,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1334,Z2363,Z3341⟩,⟨Z686,Z1547,(R u50 Z2560 50),Z3598⟩,⟨Z928,Z1869,Z2783,Z3833⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3978,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1148 71),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3093⟩,⟨⟨Z560,Z4134,Z560,Z560⟩,(R (R Z1400 u32 32) u60 60),Z2390,Z3408⟩,⟨(R Z735 u95 95),(R (R u96 (R Z1638 u95 95) 96) u128 128),(R Z2644 u123 123),Z3707⟩,⟨(R Z975 u52 52),(R u6 Z1912 6),Z2812,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3911,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1032,Z1958,Z2841⟩,⟨⟨(R Z391 u41 41),(R Z4010 u60 60),(R Z391 u41 41),(R Z391 u41 41)⟩,(R u57 (R u26 Z1223 26) 57),Z2307,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z612,Z4161,Z612,Z612⟩,(R Z1454 u61 61),Z2435,Z3509⟩,⟨(R u65 Z832 65),(R u43 Z1757 43),(R (R Z2726 u49 49) u61 61),Z3759⟩⟩,⟨⟨⟨Z141,Z3937,Z141,Z141⟩,(R u6 Z1071 6),(R u71 Z2000 71),Z2863⟩,⟨⟨Z448,Z4033,Z448,Z448⟩,(R u26 Z1275 26),(R u42 Z2336 42),Z3318⟩,⟨(R u6 Z650 6),(R u26 Z1500 26),(R Z2482 u128 128),Z3570⟩,⟨Z898,(R u100 Z1839 100),(R u50 Z2760 50),Z3803⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3964,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1113 7),Z2051,(R Z2910 u128 128)⟩,⟨⟨Z512,(R Z4074 u60 60),Z512,Z512⟩,(R Z1346 u59 59),(R Z2376 u106 106),Z3372⟩,⟨(R u7 Z697 7),Z1553,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3611⟩,⟨Z935,Z1881,Z2794,Z3840⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3982,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1163,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z575,Z4138,Z575,Z575⟩,Z1409,Z2396,Z3427⟩,⟨(R Z763 u32 32),(R u1 Z1647 1),(R u100 Z2679 100),Z3713⟩,⟨Z985,(R u6 Z1920 6),Z2817,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3897,(R u65 Z22 65),(R u65 Z22 65)⟩,Z998,(R u70 Z1935 70),Z2823⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3997,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1191 96),(R u100 Z2269 100),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z580,(R Z4144 u60 60),Z580,Z580⟩,(R u96 Z1420 96),Z2410,Z3439⟩,⟨(R u96 Z777 96),(R u65 Z1676 65),(R u100 Z2690 100),Z3721⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3924,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1041,(R u7 Z1971 7),Z2847⟩,⟨⟨(R u65 Z409 65),Z4015,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1232 57),(R Z2323 u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z625,(R Z4166 u60 60),Z625,Z625⟩,(R (R Z1476 u95 95) u125 125),(R Z2459 u64 64),Z3519⟩,⟨(R u26 Z847 26),(R u100 Z1775 100),Z2742,Z3776⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3943,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1086 70),Z2011,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z477,Z4043,Z477,Z477⟩,(R (R u26 Z1292 26) u58 58),Z2345,Z3327⟩,⟨(R u70 Z670 70),Z1516,(R Z2487 u128 128),Z3578⟩,⟨Z911,(R u100 Z1848 100),Z2767,Z3824⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3971,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1126 7),(R u42 Z2135 42),(R u121 Z2934 121)⟩,⟨⟨Z527,Z4084,Z527,Z527⟩,(R (R Z1373 u95 95) u123 123),Z2382,Z3382⟩,⟨(R u7 Z706 7),(R u96 Z1625 96),(R (R Z2619 u52 52) u59 59),Z3663⟩,⟨Z947,Z1890,(R Z2805 u114 114),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3902,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1002,(R u70 Z1944 70),Z2834⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4003,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u96 Z1200 96),(R (R Z2297 u41 41) u61 61),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z599,Z4154,Z599,Z599⟩,Z1430,Z2418,Z3446⟩,⟨Z792,Z1693,(R Z2695 u114 114),Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3930,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1051 u69 69),(R u7 Z1978 7),Z2854⟩,⟨⟨Z421,Z4024,Z421,Z421⟩,(R u121 Z1257 121),(R Z2328 u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z633,(R (R Z1480 u95 95) u125 125),Z2463,Z3546⟩,⟨(R u50 (R u26 Z860 26) 50),(R u100 Z1828 100),(R Z2751 u125 125),Z3783⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3949,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1097 70),(R Z2034 u36 36),Z2898⟩,⟨⟨(R u43 Z484 43),Z4047,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1322,Z2357,Z3335⟩,⟨(R u70 Z677 70),(R Z1532 u90 90),(R u121 Z2531 121),Z3591⟩,⟨Z921,Z1852,Z2777,Z3829⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3975,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1139 71),(R (R u42 (R Z2142 u41 41) 42) u58 58),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R Z550 u44 44),Z4088,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u26 Z1378 26),(R u43 Z2387 43),Z3388⟩,⟨(R u71 Z723 71),(R (R u96 (R Z1635 u95 95) 96) u128 128),Z2639,Z3690⟩,⟨Z954,(R Z1901 u69 69),Z2809,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3906,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1019,(R u70 Z1950 70),Z2838⟩,⟨⟨(R u1 Z379 1),Z4007,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1212,Z2303,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z607,Z4158,Z607,Z607⟩,(R Z1450 u61 61),(R Z2430 u107 107),Z3472⟩,⟨(R u65 Z821 65),(R u100 Z1720 100),Z2710,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3934 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1060 6),(R u71 Z1994 71),Z2858⟩,⟨⟨(R u26 Z433 26),(R Z4029 u60 60),(R u26 Z433 26),(R u26 Z433 26)⟩,(R Z1263 u90 90),Z2333,(R (R (R Z3262 u95 95) u123 123) u128 128)⟩,⟨(R u6 Z642 6),(R u26 Z1488 26),Z2472,Z3566⟩,⟨(R (R Z895 u90 90) u114 114),(R u100 Z1833 100),Z2755,Z3789⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3961,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1103 70),Z2045,(R Z2907 u128 128)⟩,⟨⟨Z495,Z4071,Z495,Z495⟩,Z1339,Z2365,Z3351⟩,⟨(R u7 Z691 7),Z1549,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3602⟩,⟨Z929,(R Z1874 u5 5),Z2787,Z3835⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3979,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1152 71),(R (R u43 (R Z2192 u41 41) 43) u44 44),Z3094⟩,⟨⟨Z563,Z4135,Z563,Z563⟩,(R u96 Z1406 96),Z2392,Z3410⟩,⟨Z739,(R (R u96 Z1639 96) u128 128),(R Z2645 u123 123),Z3708⟩,⟨(R Z977 u52 52),(R u6 Z1914 6),Z2813,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3912,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1034,(R u7 Z1962 7),Z2843⟩,⟨⟨(R u65 Z396 65),Z4011,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 (R u26 Z1225 26) 57),Z2311,(R Z3209 u125 125)⟩,⟨⟨Z616,(R Z4162 u60 60),Z616,Z616⟩,Z1459,Z2437,Z3510⟩,⟨(R u65 Z835 65),(R u43 Z1760 43),Z2727,Z3760⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3938,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u6 Z1073 6),(R u71 Z2002 71),Z2869⟩,⟨⟨(R (R Z471 u90 90) u106 106),Z4034,(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,(R u26 Z1277 26),(R u42 Z2340 42),Z3319⟩,⟨(R u6 Z653 6),(R Z1505 u32 32),Z2483,Z3572⟩,⟨Z902,(R u100 Z1841 100),Z2762,Z3805⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3967,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1116 7),(R u100 Z2054 100),(R Z2911 u128 128)⟩,⟨⟨(R Z522 u107 107),Z4075,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1356,(R Z2377 u106 106),Z3373⟩,⟨(R u7 Z700 7),(R Z1555 u32 32),Z2594,Z3613⟩,⟨Z937,Z1883,(R Z2800 u114 114),Z3841⟩⟩,⟨⟨⟨Z315,Z3985,Z315,Z315⟩,Z1170,(R (R u43 (R Z2196 u41 41) 43) u59 59),(R (R Z3101 u123 123) u128 128)⟩,⟨⟨Z576,Z4139,Z576,Z576⟩,Z1410,Z2398,Z3432⟩,⟨(R u96 Z768 96),(R u1 Z1653 1),Z2680,Z3715⟩,⟨Z986,(R u6 Z1921 6),Z2818,Z3884⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
    have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
    exact refute (finish_target 6 217 checked2 prog3 ready3)
