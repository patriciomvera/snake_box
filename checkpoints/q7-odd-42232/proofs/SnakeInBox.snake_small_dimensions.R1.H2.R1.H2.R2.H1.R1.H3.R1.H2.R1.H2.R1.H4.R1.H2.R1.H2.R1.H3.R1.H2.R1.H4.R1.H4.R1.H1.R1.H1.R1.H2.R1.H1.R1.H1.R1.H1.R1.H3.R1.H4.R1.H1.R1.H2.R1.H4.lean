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
private def s2194786 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 12214902838) (lf 548883) (lf 548883)) (lf 58827831877675) (lf 1695823) (lf 1974385)) (node (node (lf 1695879) (lf 16643981329) (lf 1695879) (lf 1695879)) (lf 483379) (lf 999920078253801626) (lf 17114710238)) (node (node (lf 6789122479188201341064) (lf 138554169589866) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824107) (lf 1585320401323032608) (lf 3326257)) (node (lf 15100813465) (lf 5167947843) (lf 1071985919098699946) (lf 3457381))) (node (node (node (lf 303109) (lf 16912523388) (lf 303109) (lf 303109)) (lf 3288703019) (lf 14966972615) (lf 1085497268139327664)) (node (node (lf 1812111379) (lf 139648178307096) (lf 1812111379) (lf 1812111379)) (lf 3825623061) (lf 105181121531399715726917660) (lf 3211529)) (node (lf 120409073885339) (lf 16980091067) (lf 1053968771877191842) (lf 3522875)) (node (lf 2751766563) (lf 15638143175) (lf 132507057873101) (lf 3309935))) (node (node (node (lf 9739988966106397196292) (lf 15033171975) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8707709976289488486564) (lf 132506252353741) (lf 25233924152)) (node (node (lf 1946329107) (lf 131953610063926) (lf 1946329107) (lf 1946329107)) (lf 828762948696850582) (lf 69825498701915) (lf 3227927)) (node (lf 10805813403) (lf 17114292407) (lf 131407143297191) (lf 3342667)) (node (lf 56628003266595) (lf 12175256455500821782594) (lf 69826572574823) (lf 3424633))) (node (node (node (lf 1679493) (lf 11274616849) (lf 1679493) (lf 1679493)) (lf 16040452263) (lf 15101272217) (lf 139104664527069)) (node (node (lf 3691175955) (lf 136354072559706) (lf 3691175955) (lf 3691175955)) (lf 136901614297257) (lf 123710025195679) (lf 3522851)) (node (lf 14966595743) (lf 103366442483872) (lf 16712016041) (lf 3539287)) (node (lf 26940786663461) (lf 5436448837) (lf 132507192058031) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 14630821978) (lf 1335429) (lf 1335429)) (lf 10994736881380318609451) (lf 7449747535) (lf 1657386792662171696)) (node (node (lf 927837191354318982) (lf 17046683665) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405347) (lf 6510321755) (lf 3219847)) (node (node (lf 7969822190145161576584) (lf 139654083887216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846779546229620890) (lf 123709890896033) (lf 3473717)) (node (lf 3422855203) (lf 1630279) (lf 8389501035) (lf 3408231))) (node (node (node (lf 1351813) (lf 1105937) (lf 1351813) (lf 1351813)) (lf 7315267629) (lf 1712209) (lf 2007219)) (node (node (lf 10109040946669330530323) (lf 123156577386536) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 1387141674337452068) (lf 139103053766861) (lf 3244301)) (node (lf 837756402579759250) (lf 16980091037) (lf 23891312676) (lf 3350935)) (node (lf 335909) (lf 15638143173) (lf 139104396091597) (lf 3457393))) (node (node (node (lf 237585) (lf 15704342535) (lf 237585) (lf 237585)) (lf 7449485359) (lf 14698569875) (lf 136904835801273)) (node (node (lf 204821) (lf 119859250413626) (lf 204821) (lf 204821)) (lf 8120639543) (lf 6510338079) (lf 3424537)) (node (lf 14832378013) (lf 17114259615) (lf 1044962122311188646) (lf 3342673)) (node (lf 127004935774371) (lf 120410282221763) (lf 69826438324327) (lf 3539321))) (node (node (node (lf 918828892453732484) (lf 12482723857) (lf 918828892453732484) (lf 918828892453732484)) (lf 62125695688745) (lf 1794139) (lf 139104597410012)) (node (node (lf 100615985504407) (lf 128657893703776) (lf 100615985504407) (lf 100615985504407)) (lf 16711622809) (lf 140202699612319) (lf 3375401)) (node (lf 1302679) (lf 1450199766641705027) (lf 61030211084331) (lf 3490139)) (node (lf 10920724715757726105608) (lf 7315628109) (lf 131407411994831) (lf 57349)))) (node (node (node (node (lf 1597575) (lf 15436128358) (lf 1597575) (lf 1597575)) (lf 129205167038635) (lf 7449862223) (lf 132507192074417)) (node (node (lf 401425) (lf 102264782405656) (lf 401425) (lf 401425)) (lf 12550856883) (lf 6241869853) (lf 3350935)) (node (lf 50031738724379) (lf 8389107771) (lf 1013431976714698912) (lf 3408183)) (node (lf 11208532131) (lf 15503777987) (lf 7584194637) (lf 3359083))) (node (node (node (lf 188423) (lf 11274616839) (lf 188423) (lf 188423)) (lf 11879686315) (lf 12396716465226540220432) (lf 134155586912434)) (node (node (lf 10403111059) (lf 136350717116456) (lf 10403111059) (lf 10403111059)) (lf 1387141674337337364) (lf 1135030266232520908) (lf 3162383)) (node (lf 4093878299) (lf 1532063) (lf 196819964190758) (lf 3211591)) (node (lf 94569074278532) (lf 972891882010476680) (lf 1080994218401956012) (lf 3391859))) (node (node (node (lf 630813) (lf 16643981319) (lf 630813) (lf 630813)) (lf 11879702699) (lf 22817570836) (lf 1121530463204868280)) (node (node (lf 85772108734596) (lf 131953878499386) (lf 85772108734596) (lf 85772108734596)) (lf 3825541145) (lf 8523604059) (lf 3195163)) (node (lf 1302559) (lf 1548449) (lf 16175145191) (lf 3473749)) (node (lf 127005338427555) (lf 129207314800843) (lf 69826438291503) (lf 3391869))) (node (node (node (lf 253959) (lf 15033171985) (lf 253959) (lf 253959)) (lf 132503030849705) (lf 1558296054712582170) (lf 1139544861982818492)) (node (node (lf 1253401) (lf 139653010145376) (lf 1253401) (lf 1253401)) (lf 33539064487963) (lf 1144037465621381278) (lf 3522857)) (node (lf 53328528793625) (lf 15235326147) (lf 131407546245323) (lf 3408225)) (node (lf 128105521160359) (lf 15906480331) (lf 140203773452495) (lf 1187845)))) (node (node (node (node (lf 873787397950718084) (lf 16107217008) (lf 873787397950718084) (lf 873787397950718084)) (lf 837765199746654370) (lf 16040730831) (lf 1085498367919587504)) (node (node (lf 1450129) (lf 128653061865496) (lf 1450129) (lf 1450129)) (lf 12550824083) (lf 68725987057741) (lf 3514795)) (node (lf 10404224882845128286226) (lf 8389107741) (lf 15504007363) (lf 3522871)) (node (lf 12013887651) (lf 15637995717) (lf 8389501005) (lf 3178861))) (node (node (node (lf 1237127) (lf 12482723847) (lf 1237127) (lf 1237127)) (lf 15906250925) (lf 16174948559) (lf 3080313)) (node (node (lf 7748434236364146507923) (lf 119858981978166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501828630) (lf 1135030266232406172) (lf 3293455)) (node (lf 6241394717) (lf 2089143) (lf 128108608643271) (lf 3195211)) (node (lf 56627600613411) (lf 1044953874766004360) (lf 62129856929895) (lf 3539315))) (node (node (node (lf 1417361) (lf 17046683655) (lf 1417361) (lf 1417361)) (lf 11745452199) (lf 22952001558) (lf 208915598770268)) (node (node (lf 30238650343447) (lf 123159932829786) (lf 30238650343447) (lf 30238650343447)) (lf 12416639145) (lf 8523604047) (lf 3211553)) (node (lf 6375596059) (lf 12685090993) (lf 15638257833) (lf 3408215)) (node (lf 8486285992611741450374) (lf 1679437) (lf 132507192090831) (lf 3506557))) (node (node (node (lf 1433745) (lf 15704342545) (lf 1433745) (lf 1433745)) (lf 16174686377) (lf 121510733439179) (lf 25636626526)) (node (node (lf 10330428900450345598996) (lf 138553901154406) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1414162721943142426) (lf 12986944728738600452128) (lf 3408175)) (node (lf 10805829785) (lf 14161633475) (lf 1071986469458690250) (lf 3514795)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 8855513644349823500462) (lf 10201636888))))) (node (node (node (node (node (lf 548899) (lf 12482723845) (lf 548899) (lf 548899)) (lf 58827831894059) (lf 5436465227) (lf 62129856946257)) (node (node (lf 1433759) (lf 16644186232) (lf 1433759) (lf 1433759)) (lf 417827) (lf 990912328639266970) (lf 3162371)) (node (node (lf 7969714099905612644488) (lf 139653681234026) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824091) (lf 123710025212121) (lf 3375413)) (node (lf 8264866511433774596240) (lf 565315) (lf 1941613) (lf 3506533))) (node (node (node (lf 565253) (lf 17046683653) (lf 565253) (lf 565253)) (lf 7315234859) (lf 16040714439) (lf 3031090)) (node (node (lf 1812127763) (lf 100066832859176) (lf 1812127763) (lf 1812127763)) (lf 4094058533) (lf 123709890977997) (lf 3227913)) (node (lf 120407194820755) (lf 139100906021037) (lf 7315431461) (lf 3178813)) (node (lf 303139) (lf 14564253833) (lf 132507057873069) (lf 3375473))) (node (node (node (lf 9740061023700435124228) (lf 15033491552) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1433647) (lf 16175079633) (lf 136905641238745)) (node (node (lf 172051) (lf 136351656640566) (lf 172051) (lf 172051)) (lf 1515577) (lf 53332690034719) (lf 3277079)) (node (lf 10537361557) (lf 17114292399) (lf 1071984270166999238) (lf 3178833)) (node (lf 56628540137507) (lf 12175328513094859710530) (lf 62129856897071) (lf 3449251))) (node (node (node (lf 1417373) (lf 11275477032) (lf 1417373) (lf 1417373)) (lf 1958063) (lf 136904298930329) (lf 139104664527037)) (node (node (lf 3691241495) (lf 138553095848026) (lf 3691241495) (lf 3691241495)) (lf 136901614297241) (lf 140202833862863) (lf 3227943)) (node (lf 10671579287) (lf 4765294659) (lf 1117024664621465768) (lf 3359067)) (node (lf 31338833174565) (lf 6241787981) (lf 140203907735759) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 15033171973) (lf 1597573) (lf 1597573)) (lf 129204361732267) (lf 5302214727) (lf 13577312605488510795824)) (node (node (lf 1187857) (lf 17046839422) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 68725987057755) (lf 3227907)) (node (node (lf 7969822190145161560200) (lf 138555109113976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 1013431976714764496) (lf 3506485)) (node (lf 3422871587) (lf 6912794691) (lf 7315742797) (lf 3424615))) (node (node (node (lf 1613957) (lf 1187975) (lf 1613957) (lf 1613957)) (lf 4094009381) (lf 62128917192783) (lf 1859795)) (node (node (lf 10134659219) (lf 126455112319016) (lf 10134659219) (lf 10134659219)) (lf 1387141674337452052) (lf 139103053766813) (lf 3260685)) (node (lf 1286173) (lf 1135011022429847708) (lf 195720318058532) (lf 3547567)) (node (lf 368677) (lf 15637979273) (lf 139104396091565) (lf 3482023))) (node (node (node (lf 368657) (lf 15704580202) (lf 368657) (lf 368657)) (lf 7449468971) (lf 6241689621) (lf 136905574121688)) (node (node (lf 237589) (lf 123157785346106) (lf 237589) (lf 237589)) (lf 31339772715033) (lf 69825498701903) (lf 3490073)) (node (lf 12684861589) (lf 1144016572148727966) (lf 1071984270166769830) (lf 3375445)) (node (lf 100617059377319) (lf 129207314784459) (lf 69826438324303) (lf 3187075))) (node (node (node (lf 253969) (lf 12483436602) (lf 253969) (lf 253969)) (lf 11215841098488869093392) (lf 52233044189211) (lf 139104597409980)) (node (node (lf 711652314142883974) (lf 131956428636256) (lf 711652314142883974) (lf 711652314142883974)) (lf 136901614182553) (lf 1144037465621479630) (lf 3408169)) (node (lf 14966579351) (lf 13356277955) (lf 1630363545496281162) (lf 3342685)) (node (lf 10920724719606218129416) (lf 14027432139) (lf 131407411994799) (lf 1105925)))) (node (node (node (node (lf 1335443) (lf 15704342533) (lf 1335443) (lf 1335443)) (lf 129204361715875) (lf 14027448523) (lf 132507057660081)) (node (node (lf 663569) (lf 119856968712216) (lf 663569) (lf 663569)) (lf 12282388643) (lf 6510321741) (lf 3416479)) (node (lf 32437673615379) (lf 68723570860077) (lf 1013431976446263456) (lf 3424567)) (node (lf 11476967587) (lf 15503843527) (lf 7584194605) (lf 3391851))) (node (node (node (lf 319495) (lf 11275395112) (lf 319495) (lf 319495)) (lf 11611234469) (lf 14027448525) (lf 16980582645)) (node (node (lf 14161207443) (lf 138549740404776) (lf 14161207443) (lf 14161207443)) (lf 1499191) (lf 1008927827197264028) (lf 3211535)) (node (lf 6241361947) (lf 2089147) (lf 1612349146650951718) (lf 3227975)) (node (lf 94569275629700) (lf 1044949476048404616) (lf 1135037413930401964) (lf 3424627))) (node (node (node (lf 630829) (lf 16644104312) (lf 630829) (lf 630829)) (lf 11879702695) (lf 186923151294484) (lf 136904768684216)) (node (node (lf 1237015) (lf 136351925076026) (lf 1237015) (lf 1237015)) (lf 8120639529) (lf 6376087583) (lf 3244315)) (node (lf 2214846487) (lf 1515697) (lf 132506789404841) (lf 3490133)) (node (lf 127005875298467) (lf 129207314768067) (lf 110620845065368920025317422) (lf 3416479))) (node (node (node (lf 647199) (lf 15033573472) (lf 647199) (lf 647199)) (lf 16174686383) (lf 122610379350227) (lf 2089087)) (node (node (lf 18143619768341) (lf 128658296356966) (lf 18143619768341) (lf 18143619768341)) (lf 32439015923739) (lf 1843297) (lf 3162411)) (node (lf 53328528777241) (lf 13624729795) (lf 131407546245291) (lf 3440993)) (node (lf 6789194545579406164104) (lf 14027432133) (lf 140203773452463) (lf 1089553)))) (node (node (node (node (lf 1089541) (lf 16643981317) (lf 1089541) (lf 1089541)) (lf 1053937981860438178) (lf 13893198023) (lf 8892402629997261095088)) (node (node (lf 1712273) (lf 131951596797976) (lf 1712273) (lf 1712273)) (lf 837769598262853778) (lf 68725987057693) (lf 3547567)) (node (lf 10404368998033204142098) (lf 11658900734477227884572) (lf 15504007331) (lf 3359035)) (node (lf 15235113123) (lf 14564335815) (lf 8389500973) (lf 3309933))) (node (node (node (lf 1368199) (lf 12483354682) (lf 1368199) (lf 1368199)) (lf 12684992677) (lf 132506252353743) (lf 25233924152)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (lf 11437233557518980268054) (lf 1826911) (lf 3326223)) (node (lf 4093878293) (lf 2089135) (lf 128108608643239) (lf 3244363)) (node (lf 30239724216359) (lf 1663051) (lf 69826572574827) (lf 3252619))) (node (node (node (lf 1679505) (lf 17046757502) (lf 1679505) (lf 1679505)) (lf 1433771) (lf 22951804950) (lf 208915598770236)) (node (node (lf 2080579607) (lf 126458467762266) (lf 2080579607) (lf 2080579607)) (lf 12416639129) (lf 8523603999) (lf 3244321)) (node (lf 6375596055) (lf 12685090977) (lf 16712081641) (lf 3424599)) (node (lf 8486322024707362447494) (lf 5436448843) (lf 132507192090799) (lf 3539325))) (node (node (node (lf 1695889) (lf 15704662122) (lf 1695889) (lf 1695889)) (lf 8855234388183685070992) (lf 121510733439131) (lf 210015244632158)) (node (node (lf 10330428896601853558792) (lf 139653412798566) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12685107371) (lf 1585320401457348640) (lf 3178801)) (node (lf 15100813471) (lf 15235375299) (lf 1071986469458690218) (lf 3375461)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 9372026984762365821102) (lf 11274616837))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12483338298) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831861283) (lf 5436465223) (lf 62129856946225)) (node (node (lf 1695903) (lf 16912449553) (lf 1695903) (lf 1695903)) (lf 417811) (lf 999919527894007962) (lf 3187075)) (node (node (lf 7969822190145161576596) (lf 136355548954736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550758555) (lf 123710025212113) (lf 3391797)) (node (lf 1335331) (lf 630853) (lf 7584194667) (lf 3539301))) (node (node (node (lf 1122437) (lf 17046741118) (lf 1122437) (lf 1122437)) (lf 3288703013) (lf 16040845519) (lf 2007267)) (node (node (lf 3422740499) (lf 102265856147496) (lf 3422740499) (lf 3422740499)) (lf 4094058517) (lf 139103322218715) (lf 3178765)) (node (lf 120409073901723) (lf 139100906021021) (lf 23891640388) (lf 3277117)) (node (lf 3020234789) (lf 15637995657) (lf 139104127639757) (lf 3408241))) (node (node (node (lf 11342651529) (lf 15435874311) (lf 11342651529) (lf 11342651529)) (lf 3288719403) (lf 8855446076609906966672) (lf 136905641238713)) (node (node (lf 1946361877) (lf 138550679928886) (lf 1946361877) (lf 1946361877)) (lf 3825655849) (lf 6510338127) (lf 3375385)) (node (lf 12684861595) (lf 17114292383) (lf 1071984270166999206) (lf 3244369)) (node (lf 56628540203047) (lf 12175328519692063703115) (lf 69826572574799) (lf 3473785))) (node (node (node (lf 1679517) (lf 12214255633) (lf 1679517) (lf 1679517)) (lf 1450033) (lf 16711884953) (lf 139104664395965)) (node (node (lf 84022336846697872777953286) (lf 139652607492186) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12416524441) (lf 140202833862815) (lf 3309863)) (node (lf 1302683) (lf 5033730115) (lf 1925227) (lf 3391835)) (node (lf 10920724719606218145828) (lf 6241755205) (lf 140203907735727) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 15033475168) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 6375989319) (lf 1657386792661942320)) (node (node (lf 139273) (lf 92369177608216) (lf 139273) (lf 139273)) (lf 3959840803) (lf 6241869901) (lf 3260675)) (node (node (lf 1269787) (lf 139654620758136) (lf 1269787) (lf 1269787)) (lf 4094124077) (lf 8302034753247350751392) (lf 3522869)) (node (lf 3422904355) (lf 6912860231) (lf 7315742765) (lf 3457383))) (node (node (node (lf 1105927) (lf 10200743943) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 62128917192781) (lf 1859763)) (node (node (lf 10403094675) (lf 128654135607336) (lf 10403094675) (lf 10403094675)) (lf 1387139474911428628) (lf 139103322218701) (lf 3293453)) (node (lf 2214830107) (lf 1532087) (lf 1892455) (lf 3490115)) (node (lf 95119098552483) (lf 15638143185) (lf 1135039063399416012) (lf 3506545))) (node (node (node (lf 630801) (lf 16107044871) (lf 630801) (lf 630801)) (lf 7449468967) (lf 22817767492) (lf 136905574121656)) (node (node (lf 86321931657363) (lf 126456320278586) (lf 86321931657363) (lf 86321931657363)) (lf 66524279136297) (lf 69825498701855) (lf 3522841)) (node (lf 14832607389) (lf 1548473) (lf 1071983720075411622) (lf 3391829)) (node (lf 127005338443943) (lf 120410416439491) (lf 69826438324271) (lf 3219847))) (node (node (node (lf 385041) (lf 14630469649) (lf 385041) (lf 385041)) (lf 11216124826914795126800) (lf 1558297154291458122) (lf 139104597278908)) (node (node (lf 819742003801809030) (lf 136354475212896) (lf 819742003801809030) (lf 819742003801809030)) (lf 1116994424628641944) (lf 1008928926708908190) (lf 3424553)) (node (lf 1826975) (lf 13624713411) (lf 1630363545496281130) (lf 3318163)) (node (lf 97318121824393) (lf 13758980293) (lf 140203773485263) (lf 1089543)))) (node (node (node (node (lf 1597587) (lf 15704563818) (lf 1597587) (lf 1597587)) (lf 129205167055019) (lf 14027448519) (lf 132506789224625)) (node (node (lf 1187977) (lf 123155503644696) (lf 1187977) (lf 1187977)) (lf 12282388627) (lf 8389402717) (lf 3449251)) (node (lf 50031738740763) (lf 68723570860061) (lf 1013430876934635680) (lf 3473719)) (node (lf 11476983971) (lf 127007486173379) (lf 68727060930637) (lf 3441003))) (node (node (node (lf 581639) (lf 12214255623) (lf 581639) (lf 581639)) (lf 12684992683) (lf 123709085573325) (lf 16913465589)) (node (node (lf 12013756563) (lf 139649252048936) (lf 12013756563) (lf 12013756563)) (lf 30239992635415) (lf 1135030266232520860) (lf 3244303)) (node (lf 2214830101) (lf 1499311) (lf 196819494158374) (lf 3342663)) (node (lf 1368103) (lf 1044953874094915720) (lf 1135039063399170220) (lf 3473779))) (node (node (node (lf 9887797121271134814212) (lf 16912449543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1450159) (lf 6375923735) (lf 2072701)) (node (node (lf 30238247673875) (lf 138550948364346) (lf 30238247673875) (lf 30238247673875)) (lf 8120639513) (lf 69825364451407) (lf 3277083)) (node (lf 6375612447) (lf 1515681) (lf 16712016103) (lf 3539285)) (node (lf 127005875364007) (lf 981897982156300482) (lf 132507192090855) (lf 3441021))) (node (node (node (lf 9961593105864873607174) (lf 15435874321) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686313) (lf 122610379350219) (lf 210015244632158)) (node (node (lf 13745439023113) (lf 131956831289446) (lf 13745439023113) (lf 13745439023113)) (lf 1414163272303001642) (lf 53332690051153) (lf 3244331)) (node (lf 10625473221738958618640) (lf 14161600707) (lf 130307900334251) (lf 3473761)) (node (lf 8560118009301034123428) (lf 14832771277) (lf 9372026984762366017742) (lf 1187973)))) (node (node (node (node (lf 73733) (lf 16644087928) (lf 73733) (lf 73733)) (lf 1053944579064430763) (lf 14966972619) (lf 1085498367919390896)) (node (node (lf 1204243) (lf 136349643374616) (lf 1204243) (lf 1204243)) (lf 4094107699) (lf 8389369933) (lf 3383707)) (node (lf 120407194837147) (lf 12685107373) (lf 15772442819) (lf 3391803)) (node (lf 8338730055520019054755) (lf 15638077639) (lf 110016824881924623630434348) (lf 3342701))) (node (node (node (lf 1630343) (lf 14630469639) (lf 1630343) (lf 1630343)) (lf 15906218149) (lf 15101206733) (lf 25233924152)) (node (node (lf 1677893651) (lf 126456051843126) (lf 1677893651) (lf 1677893651)) (lf 1396146674501730326) (lf 6510338139) (lf 3522835)) (node (lf 6241361941) (lf 2089119) (lf 131407277777063) (lf 3260747)) (node (lf 56628003282983) (lf 58829979623499) (lf 62129856929871) (lf 3375481))) (node (node (node (lf 1286277) (lf 10200743953) (lf 1286277) (lf 1286277)) (lf 16040452267) (lf 188022797156374) (lf 208915598639164)) (node (node (lf 3691192343) (lf 128657491050586) (lf 3691192343) (lf 3691192343)) (lf 16711622839) (lf 123710025195727) (lf 3277089)) (node (lf 10805829787) (lf 12685025441) (lf 136905372803241) (lf 3473751)) (node (lf 8486322024707295297670) (lf 5167996997) (lf 140203907735783) (lf 3359103))) (node (node (node (lf 1302663) (lf 16107044881) (lf 1302663) (lf 1302663)) (lf 1466419) (lf 999920078253867210) (lf 210015244632158)) (node (node (lf 10330428900450345582600) (lf 131957099724906) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12685107355) (lf 12986944728738600452128) (lf 3211569)) (node (lf 10805813401) (lf 8338874188302428700867) (lf 1071986469458493610) (lf 3391845)) (node (lf 8560118009301034107016) (lf 15906611405) (lf 9372026984762097385646) (lf 11275378728))))) (node (node (node (node (node (lf 1204357) (lf 14630469637) (lf 1204357) (lf 1204357)) (lf 10994520702001000833058) (lf 6376005711) (lf 1657386792662171728)) (node (node (lf 1695919) (lf 16912621692) (lf 1695919) (lf 1695919)) (lf 3959873587) (lf 1810525) (lf 3195139)) (node (node (lf 7969822186296669536392) (lf 138554572243056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 102816351084699) (lf 123709890961569) (lf 3424565)) (node (lf 2617548835) (lf 112163408068740) (lf 68727060930667) (lf 3359079))) (node (node (node (lf 1220741) (lf 1187847) (lf 1220741) (lf 1220741)) (lf 4094042157) (lf 8781650092566125297862) (lf 2007251)) (node (node (lf 3422773267) (lf 119858042454056) (lf 3422773267) (lf 3422773267)) (lf 3422855189) (lf 123709890977949) (lf 3195149)) (node (lf 120409073868947) (lf 16980091053) (lf 23891640356) (lf 3309885)) (node (lf 3020234789) (lf 15638077637) (lf 139104127639725) (lf 3441009))) (node (node (node (lf 6198790635083801870468) (lf 15436144742) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 14698569923) (lf 136905641107641)) (node (node (lf 1946361877) (lf 139650191573046) (lf 1946361877) (lf 1946361877)) (lf 3825655833) (lf 8523620447) (lf 3408153)) (node (lf 14832345243) (lf 17114259631) (lf 8781695141208057757862) (lf 3260753)) (node (lf 88858040197222780681601030) (lf 120410416455883) (lf 69826572574767) (lf 3506553))) (node (node (node (lf 1679533) (lf 12215001142) (lf 1679533) (lf 1679533)) (lf 62125695688749) (lf 136354476007576) (lf 139104127525053)) (node (node (lf 100615582834835) (lf 126458870415456) (lf 100615582834835) (lf 100615582834835)) (lf 16711622825) (lf 140202699612367) (lf 3326247)) (node (lf 14966579355) (lf 5033746499) (lf 61030211084363) (lf 3440987)) (node (lf 10920688686960707141640) (lf 7315497029) (lf 140203773485287) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 15435874309) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 7449731143) (lf 1657386792527724592)) (node (node (lf 270353) (lf 100065759117336) (lf 270353) (lf 270353)) (lf 3959840787) (lf 8389369947) (lf 3326211)) (node (node (lf 32437539397651) (lf 139654889193596) (lf 32437539397651) (lf 32437539397651)) (lf 4094124061) (lf 1013431976714764448) (lf 3359031)) (node (lf 10699336765825203077155) (lf 12027736546106338197510) (lf 8389533805) (lf 3539303))) (node (node (node (lf 73735) (lf 10201653272) (lf 73735) (lf 73735)) (lf 7315365933) (lf 12396644407632502292496) (lf 1728691)) (node (node (lf 14161191059) (lf 131952670539816) (lf 14161191059) (lf 14161191059)) (lf 1387141673934684180) (lf 139103322218653) (lf 3326221)) (node (lf 1946378261) (lf 1532079) (lf 196819964190790) (lf 3162439)) (node (lf 92370051022980) (lf 1044953874766020804) (lf 1135039063399415980) (lf 3359091))) (node (node (node (lf 368669) (lf 16107233392) (lf 368669) (lf 368669)) (lf 11142328842871013457958) (lf 22817767444) (lf 136905573990584)) (node (node (lf 85771907383428) (lf 128655343566906) (lf 85771907383428) (lf 85771907383428)) (lf 66524279136281) (lf 6376087631) (lf 3162395)) (node (lf 8117414157133615939732) (lf 1548465) (lf 136905372803303) (lf 3424597)) (node (lf 127005875314855) (lf 129206509461699) (lf 69826438291535) (lf 3375485))) (node (node (node (lf 647185) (lf 14630920282) (lf 647185) (lf 647185)) (lf 11879702697) (lf 1558297154291458074) (lf 139104060407996)) (node (node (lf 819742003734659206) (lf 138553498501216) (lf 819742003734659206) (lf 819742003734659206)) (lf 1531963) (lf 1144037465621479582) (lf 3457321)) (node (lf 1318945) (lf 14161584323) (lf 1630362445917274154) (lf 3375457)) (node (lf 101716168335497) (lf 14832738507) (lf 140203773485231) (lf 1106053)))) (node (node (node (node (lf 1597603) (lf 16107044869) (lf 1597603) (lf 1597603)) (lf 129205167022243) (lf 14966989007) (lf 1085498367919587536)) (node (node (lf 1319057) (lf 126454038577176) (lf 1319057) (lf 1319057)) (lf 12550824099) (lf 6510321693) (lf 3482023)) (node (lf 50031738707987) (lf 8389107757) (lf 15772475619) (lf 3506487)) (node (lf 15235080355) (lf 1035941177349128326) (lf 68727060930605) (lf 3457387))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (lf 15906218155) (lf 15101206735) (lf 2039929)) (node (node (lf 14161240211) (lf 102266795671606) (lf 14161240211) (lf 14161240211)) (lf 1396146674501828646) (lf 1135028616763637916) (lf 3260687)) (node (lf 4093911069) (lf 1499295) (lf 1612349146650951718) (lf 3162443)) (node (lf 30239321546787) (lf 1044953874766020744) (lf 1957999) (lf 3506547))) (node (node (node (lf 1286289) (lf 16912539772) (lf 1286289) (lf 1286289)) (lf 16040468655) (lf 22952001606) (lf 68726792364093)) (node (node (lf 1677910035) (lf 139650460008506) (lf 1677910035) (lf 1677910035)) (lf 66524279021593) (lf 69825364451359) (lf 3178785)) (node (lf 2080595991) (lf 1450145) (lf 136904835915945) (lf 3359063)) (node (lf 6715398561535624495238) (lf 1053955576194228418) (lf 140203907735787) (lf 3473789))) (node (node (node (lf 1302673) (lf 15436226662) (lf 1302673) (lf 1302673)) (lf 16174686381) (lf 122610379350171) (lf 25636626542)) (node (node (lf 10330320810210796666888) (lf 136354877866086) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1414163272303001626) (lf 1585320401457348688) (lf 3309867)) (node (lf 10625756950164884652048) (lf 15235342531) (lf 130307900137643) (lf 3490145)) (node (lf 8560081976655523119240) (lf 15906513101) (lf 9372026984762366017710) (lf 10200743941)))) (node (node (node (node (lf 172037) (lf 16912449541) (lf 172037) (lf 172037)) (lf 1417261) (lf 16040714443) (lf 1085498367650955440)) (node (node (lf 1543675923) (lf 138548666662936) (lf 1543675923) (lf 1543675923)) (lf 3825623077) (lf 8389369885) (lf 3178761)) (node (lf 102814874558611) (lf 12685107357) (lf 15772442787) (lf 3440955)) (node (lf 1351717) (lf 14027382921) (lf 139104396091627) (lf 3285391))) (node (node (node (lf 1122313) (lf 14630838362) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 16174948557) (lf 25233924152)) (node (node (lf 1677893651) (lf 128655075131446) (lf 1677893651) (lf 1677893651)) (lf 1396146124410372118) (lf 53332690034767) (lf 3162391)) (node (lf 6241624093) (lf 12550856879) (lf 131407143526599) (lf 3293515)) (node (lf 56628540153895) (lf 58829979607107) (lf 62129856929839) (lf 3408249))) (node (node (node (lf 1417349) (lf 10201735192) (lf 1417349) (lf 1417349)) (lf 1433767) (lf 16711950553) (lf 1711436585126035516)) (node (node (lf 2080563219) (lf 131956025983066) (lf 2080563219) (lf 2080563219)) (lf 101717107875993) (lf 140202833862875) (lf 3359011)) (node (lf 1319071) (lf 12416589985) (lf 16175145129) (lf 3490135)) (node (lf 1384489) (lf 6241755211) (lf 132507192058063) (lf 3383707))) (node (node (node (lf 1433735) (lf 16107315312) (lf 1433735) (lf 1433735)) (lf 450611) (lf 999920078253867162) (lf 17114718431)) (node (node (lf 119309428007061) (lf 136355146301546) (lf 119309428007061) (lf 119309428007061)) (lf 103916399583387) (lf 1585320401457250336) (lf 3309873)) (node (lf 15100813469) (lf 1613893) (lf 1062978719843958954) (lf 3424613)) (node (lf 58827026571307) (lf 8707854109071898132676) (lf 9372022478413690945710) (lf 12214255621))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x422488c1cf0a91 0xdb42bc491385be 0x1f7c3de491586e2 0x188c31d87af122f) (w 0x246e34a87d49233 0x1acc03a491d8cb2 0x1a1c3e686b2923f 0x714490c00500ea)) (q (w 0xf341be49238386 0x24463168910924b 0x249e2d385a500d1 0x18e2494c7cb0e85) (w 0x24b634e892b8f7a 0x24a4358492f8eae 0x24c63ef870e9253 0x24ce31f82b70f7a))) (q (q (w 0x15434187cb0d49 0x15fa49bc005126b 0x1249cc51d07a6 0x1a14061893b8d06) (w 0x24fe2dc8530927b 0x1544a0c6890d4d 0x1a24a2c6b31287 0x15ec2c0823f07e2)) (q (w 0xa5c14c8018928f 0x252e19289269293 0x624a6c4a900d1 0x24d24a7c449088e) (w 0x1d2a49ac0050356 0x145c31849518d3a 0x1a4c38282aa92a7 0x255e4a8875692ab)))) (q (q (q (w 0x3244acc459089e 0x25760df82b692b7 0x1e024afc0dd0571 0x258e29289618d2e) (w 0x1e324b2c12708fd 0x1c5638a89678f56 0x248a4b4c0c91129 0x1efa4b5c0e301c2)) (q (w 0x25be3be896d8fa6 0xdf24b8c5e30d01 0x25ce226838906fe 0x239a4bac3f10cd1) (w 0x146c00c49778b72 0x25ee131808892f3 0x16023c8c7df0f21 0x16142b6497d8baa))) (q (q (w 0x260610b858092ff 0x81a4bdc42312f5 0xfbc4ba4245848a 0x260e231864e92eb) (w 0x1c0c4c2c7df0f0d 0x6fc1568535130f 0xaa24c4c27f058a 0x192a4c5c2810622)) (q (w 0x25b4382498d8a9e 0x187a4c7c63f12db 0x1ebc31149918bba 0x265638189938d3a) (w 0x133e267838d08ad 0x1f8a4cbc7bb0e65 0x266e3ad89998f86 0xe3422b84110a5d))))) (q (q (q (q (w 0x267e16e864e933b 0x1a744d0c7bd0c81 0x269613e86229347 0xbd438dc69d0e35) (w 0x26a616e864c934f 0x1eec37149ab8c66 0xa5414980188dc7 0x1a4c3be8528935b)) (q (w 0x122c32e49af8f7e 0x1f043e187a69363 0x26d64b7863e9367 0x1ef44dbc7df0fb9) (w 0x19044ddc6771373 0x1c224dfc5c1137b 0x1f4c3a6470992c2 0x270e3bc870a9383))) (q (q (w 0x27163c087ab0ea1 0x272629489c788a2 0x18f24e5c6990ea5 0xc9c03449cd9372) (w 0x27463df863c939f 0x7ea4e9c74d0d26 0x1c324eac2e704f2 0x1584326470d8d36)) (q (w 0x24461c8891093af 0xd824ecc98f0551 0x130433c49db84f2 0x277e349878893bb) (w 0x11424f0c4bb0cf1 0x1f424f1c023003e 0x279e3df89e58fa6 0x114a4f4c6410cba)))) (q (q (q (w 0xb9c32649eb892a 0x1bba4f7c55713db 0x1e8c30446ef8d2e 0x12024f8c7dd0d3a) (w 0x19d24f9c4dd07a2 0x19e2207c457081e 0x27de31e89f59372 0x163c29349f9898e)) (q (w 0x1acc3e686d093f7 0x19b2359c0750236 0x19da368c4870616 0x1b3a208c6790822) (w 0x12ec4fb46cf8f96 0x27fe34a87c093fb 0x19da500c55b0c95 0x1de43654a039332))) (q (q (w 0x28162d580688d97 0x19d2503c7d30ef9 0x1f4c3824a09939a 0x1a643e3863c9417) (w 0x283e2048674941b 0x1f72508c3890a5d 0x1a643ec495192a2 0x1dca509c7530cba)) (q (w 0x97c0444a158d2a 0x28664db876e942f 0x19dc50dc92d0fb9 0x287e2f88680943b) (w 0x1512510c4c70cf1 0x17042984a23839e 0x289e2e0852e944b 0x1ebc514c2810c45)))))) (q (q (q (q (q (w 0x246c3a74a2b8d3a 0x28be48d8706945b 0x1882518c5a91409 0x842944a338b52) (w 0x1dec2944a358046 0x19dc51bc7dd0d3a 0x28ee4db877a9473 0x19d2376c7c30dd9)) (q (w 0x1a6c3784a3d8b9e 0x1a743c385348d37 0x163c32c46f19342 0x29063c08a34947f) (w 0x1aea521c31105ed 0x27aa348c0750d22 0x283a35dc023003e 0x1f2c36b49eb880e))) (q (q (w 0x163c32d4a0f8d7e 0x291e4c2877a948b 0x115a524c7df0ead 0x1a5c5204a4b92ae) (w 0x1d6a520c9e30ea2 0x266c22b4a4d8f86 0x1a743ee8a20949f 0x294e24a891c94a3)) (q (w 0x1f3a52ac5d70d01 0x1d5c22b4a57936e 0x1a743ee867c94b3 0x150a52dc77b0b82) (w 0x1e042944a5d8a2e 0x1efa52fc7510d2e 0x16244094a619382 0x299625e84fa94c7)))) (q (q (q (w 0x422533c1b50a99 0x27fc31c4a698302 0x29b650d867894d7 0x1a4c537c7bf0c71) (w 0x1144539c74d14e3 0x188412b861694eb 0x29e64b7863894ef 0x28160a483fd1409)) (q (w 0x151253dc5b70ce9 0xe4c2a14a7d8aa2 0x2a06230851294ff 0x187a534c2e514d1) (w 0x1f3a541c5e30872 0x2a1e32f8a859326 0x2a2620f84130c3d 0xc9c4a6c4ab1299))) (q (q (w 0x19b2545c6690cd6 0x25340348a8d8652 0x2a3e54585ab0b52 0x16c04d85b30c41) (w 0x178430f4a9180b2 0x2a561fc83869527 0xff403484af0b65 0x1a0419e897a952f)) (q (w 0x2a6e4ba83d49533 0x2a762f081d10a89 0x7ea4e7c329139d 0xc2c1b04a9f839e) (w 0xab41578aa18586 0xdb41f683869547 0x1cde3e58736954b 0x45c1df83bd126d))))) (q (q (q (q (w 0x814237846d0222 0x11e433442018402 0x2a6e31883791536 0x174c35c876d0f41) (w 0x271422645d380ea 0x18cc22f84b88f43 0x2aa653887d0954f 0x24743bf4aab8cb2)) (q (w 0x3241554aad8a4a 0x16c02b8aa6955f 0x2ac64e5844e954f 0x188443f4ab38fb2) (w 0x2ade19c8866956b 0x197c0c4822b126d 0x1df43e886230a4e 0x1efc34e86930f5e))) (q (q (w 0x31c05f86390f7a 0x113422783850706 0x118442f858914e6 0x121c25c8aa71106) (w 0x1fc4045805b00ae 0x62643d8887104e 0x1f44553c5890cb1 0x2ae631c87bf0d26)) (q (w 0x16ec43f85b30c39 0x1a743ee86750b6e 0x137c44586390f7a 0x16455c848f10de) (w 0x21ec443809900b6 0x26c04b85110976 0x1a1449d41898312 0xe241bf83b28b67)))) (q (q (q (w 0x149249dc45708a2 0x117c44149c7938e 0x16ca0c4c1891577 0x12545554abd850a) (w 0x16240c48abf90e6 0x113a560c88710f6 0x119442f8ac38192 0x2b1e34a874f158b)) (q (w 0x2b0444186590faa 0x221c24a887b0b12 0x1f020c4c18910e6 0xb5431e4ac1923a) (w 0x2b2e31c88829593 0x28a61998a2910d5 0x1f743d786771116 0x21fc2a8861e959b))) (q (q (w 0x222c2e485bb10ee 0x16dc04d80991452 0x18e448b87af159a 0x144248bc6331106) (w 0x245c0c44a298976 0x1ec4311418990f6 0x2b363498281122f 0x2b4631c8acf8f7e)) (q (w 0x1ef2352c6a500a9 0x2644c84ad39326 0x6d429849918136 0xe5a56ac1f70b6e) (w 0x2b5e17081dd002e 0x1a743de863f1106 0xe2416185330f0e 0xecc0fe85b7036a))))))) (q (q (q (q (q (q (w 0x20ac2af861f03ee 0x26404a807b00f2 0x1e1a299c52d0136 0xdfc299492d925a) (w 0x14ce3be819f0a4a 0xaaa56cc0c908a1 0xb2455b4adb818a 0x2b7e2af862095bb)) (q (w 0x26c04c85330b06 0x2b8613f82b88a67 0x91c04586fd04d5 0xaac09f844e95c7) (w 0x1402a82850182 0x2b8c34486870d4e 0xd8c1f081f30586 0x14bc3038609036a))) (q (q (w 0x1a543c387a70a62 0x18e43de87c10d3a 0x1fc404c80950116 0x77c3a68705104e) (w 0x7f456b83b28d13 0x1e4415856103ee 0x26c04c809500f6 0x1a22353c37f0a5a)) (q (w 0x14c43048187044a 0x1a7434a87870f4e 0x220c31c87bd0f82 0x1df40cf85250d4e) (w 0x14cc43f85850b72 0x37415d453390f6 0xe2406e845a8d13 0x25423083b310be)))) (q (q (q (w 0x21dc2ac837f0136 0x18e43de869d0eae 0x2b5e1c4845a8d4f 0x253c318827d057d) (w 0x7cc0fe81c90a76 0x26404a882b0fea 0x253e13f82ba8a77 0x12f4437853b0586)) (q (w 0x7f229dc87308b2 0x2b8e04c80950ab2 0x2b8a4a2c94500e9 0x14ec06e885f05ca) (w 0x1ef434e870f0eae 0x7da29dc19f0c72 0x25429d81b50ab2 0x1a9c43b819f0132))) (q (q (w 0x1a1e3e686868a77 0x219c0e782d903e5 0x62404c80950a76 0x14ee2998877033e) (w 0x154c292858510fd 0x2b8e2c285248d4f 0x26c04c85830c41 0x2b8c43f86a70a4a)) (q (w 0x21dc29d887b0efa 0x280c389453b8a66 0xb9c0fe46a7856e 0x21dc29d88830aae) (w 0x67c04c80950a66 0x14ee33488868a67 0x196a501c2870c45 0x161455a4ae58b12))))) (q (q (q (q (w 0x2ad604d80990b06 0x14cc573c1a910c5 0x162c1c285248a67 0x2bae161864095d3) (w 0x21cc576c4950cb1 0x2bc62e4853095df 0x1dfa538ca710a65 0x24fc43b491b9236)) (q (w 0x6d42ae855710fe 0x26404a81f303fa 0x2bd60f0860895e7 0x2b9a57bc0dd10bd) (w 0x1e24538888315e6 0x21ec0cf85330d26 0x2bce26386748a67 0xb9c5734af98b76))) (q (q (w 0x14ce53888830a66 0x149a57dca2d0cbd 0x1f5457ec6950efe 0x2c062e4852e95ff) (w 0x2c0e02b87f501a1 0x1a74582c77b0a4d 0x3c45814b078fba 0x2c261eb84849607)) (q (w 0x149a585c5330a4d 0x1efc586c6930efa 0x2c1c33a4b0f8c7a 0x12943364b078b76) (w 0x16c02b84b29623 0x2c560e9854c9627 0x149a58bca7b0c3d 0x5c427f4b1994f2)))) (q (q (q (w 0x2c6e3ea8aec82e3 0x1962529ca530efd 0x2c7624a8ab39566 0x162458e846110e5) (w 0x2c7e2c18668963b 0x1df42278527090e 0x18e43df86930e9a 0x217c05d8b1d110e)) (q (w 0x21ec0c485331606 0x2c0c42f84651106 0x2c7616e88669607 0x2c1a590c5b70d01) (w 0x1d6c49d4b078b0a 0x1f8c34e86950e96 0x24ee04d80950fba 0x2c5a591c4490251))) (q (q (w 0x131c49d809b0132 0x2c5e445845f10e6 0x21fc592c5bb0ce9 0x222c263893b162e) (w 0x24ee22f887310f6 0x2a7a58bca490e05 0x2a7e04c809505c2 0x21dc593c5b70a5d)) (q (w 0x19a42d889910c3e 0xdfc44383b30712 0x113c2288487092a 0x1a7434b87870ea2) (w 0x2ad4293877b0f02 0x26404a805b00b2 0x14cc43d81890136 0x24ee49d845f10e6)))))) (q (q (q (q (q (w 0x113c24384950a75 0x149c3c086970ea2 0x156c43f85b10b0a 0x16422f88731276) (w 0x14cc43d818900b6 0x1a5c3a88ac49277 0x13da34bc4870f02 0x1a5c3344781897a)) (q (w 0x62402c805b0b62 0x156c43f46978ab6 0x1a5c29385851653 0x144234bc53310f6) (w 0x117c5774b2b89be 0x149c3bf86950faa 0x21ec34b88870b12 0x16dc30d46978a66))) (q (q (w 0x2cb62db8af295df 0x1dec34e87dd0c3e 0x2c1c43f8ab50a4e 0x14cc04d8099098e) (w 0x2c1e445887b0d2e 0x21cc23180c910bd 0x18c2583c93b160e 0xe1c1b78371134a)) (q (w 0x16dc29783890766 0x1fd44c8861f10ee 0x26c04c809500b6 0x1ebc3c38b070312) (w 0x2ad4293877b0d3a 0x269643d85330d2e 0x2642eb859f0c39 0xd343274ab58136)))) (q (q (q (w 0x11d41bd83d4965f 0x1ec02d857d0af6 0x66c54d857886f7 0xbec0ccc2190332) (w 0x1a04335866906f6 0x1ec03c80590c66 0x1640cc837a9537 0x666334807b00f2)) (q (w 0x11621bdcb170555 0x1d2c06e869d0eae 0x1fd405780ce962f 0x28343af4b3180ae) (w 0xb8c4418459141b 0x2cc0754b338586 0x116259ac0771056 0x1d2c5614b3781ba))) (q (q (w 0x113a59cc7570d3a 0xdbc1c34b3b93a6 0x1fd422b83890762 0x12ec04d809500b6) (w 0x2cf63a5869d0eae 0x2b0a59fc5830a4d 0x2cc40814b3d967a 0x25c04a8b3d10be)) (q (w 0x2d0652487bc967b 0x2545988b330215 0x2cc0778b35012e 0x12cc2818b3d01a6) (w 0x20ac02d805708e6 0x2ce25d848700ee 0x42a239caeb0215 0x20ac07780ab05d2))))) (q (q (q (q (w 0x2bae04b809500ee 0x39c17180cf0215 0x25402b87f515d6 0x256c42f4aeb812e) (w 0x121c25d80d315d6 0x217c3de847292b7 0x1d5c05d80c90d3a 0x256c441845912b2)) (q (w 0x12ec2438097012a 0x37458e447381a6 0x1d2c34e875708b2 0x256e064844f12b3) (w 0x1c2c575c1a90559 0x113c13f87530d32 0xbac05d886710c6 0x256c42f810305c6))) (q (q (w 0x121c1618097012a 0x14a234cc4730976 0x6a4158495b8352 0x292e525844e963b) (w 0x2ac61568ab10e15 0x2cc634e87dd0cf1 0x137c227888b0e96 0x18cc25c84b70192)) (q (w 0x121c02d80570c9e 0x1a64084885f0976 0x1a6604a8473012e 0x2cea50aca150f81) (w 0x42408182c30176 0x2ada599c097012a 0x1d345614b35859e 0x18f459ec7bf0d26)))) (q (q (q (w 0x2ccc42f8b351687 0x121c03d807709e2 0x2d1634c888308e6 0x217c5a3cb3d0c71) (w 0x11cc2438b331693 0x11ce28186991106 0x20ac3fa851912f1 0xe5c1c383b28a07)) (q (w 0x1ec415805b0fea 0xeca34cc09b012a 0x25434c837706e2 0x255c22649798136) (w 0x1f4c3d8495788ae 0x11645018b338eb2 0xce4199886710d6 0x140c58180b901a6))) (q (q (w 0x1482281c63112a6 0x3ba290c013002a 0x2d2e03b882b0672 0x1ef45a6c27f1325) (w 0xb0c16d863d10ce 0x2c0c2908b4b0202 0x662581c097012a 0xd8433f83330cce)) (q (w 0x2c0c55a856305ca 0x26404b863708ce 0x6662398979168a 0xd8433f86671535) (w 0x66444186970c92 0x2d1404c809712f2 0x2d1425d850308e6 0x1ec23984ed08ee)))))))) (q (q (q (q (q (q (q (w 0x666059863100ee 0x11de3af87790e2d 0x219c281cb171589 0x25645624697852a) (w 0x624acc46510be 0xea41be885f0d2e 0x20ac3fa83a108ca 0xe86326862d090e)) (q (w 0x3bc080850310bd 0x4c14980cf10ce 0x15c3fa89590742 0x25c04a80771056) (w 0x5d427d43a1890e 0x1434186850dae 0x27c07183630196 0x116422b844d089e))) (q (q (w 0x1a543ab874d0ee6 0x1efc3e0869d0d26 0x209c3f8808b0f7a 0x219c164863d10ce) (w 0x12ec24381850526 0x119c078888310e6 0x14c2281c473168a 0x1ebc50146838386)) (q (w 0x1a5e3de86858d3a 0xb2443586d78c7a 0x25cc22b47af9106 0x1a7434987570e9a) (w 0x1eba34ec7bd0f7e 0xb2431e869d1292 0x12ec243882b0fea 0x18f23d7c8830c5a)))) (q (q (q (w 0xa5400c869d15ba 0x20ac3fa87af10ce 0x220c31684bb090e 0x12ec0cc83a10a06) (w 0x13b423a8b450166 0x2ce03b807b08e6 0x624330867f0af1 0x13b423a8b450c4a)) (q (w 0x2cc03b807b08e6 0x12e426f84b68167 0x2ce02d80570166 0x1dc059847309e1) (w 0x167c2ff40b380f6 0xe86164863a8333 0x1f8c239c7c30f15 0x1a763e187128a07))) (q (q (w 0x1ec2389c2b70fc6 0x6fc311853113be 0x218a3d8c27f0f5f 0x6fc298494985ce) (w 0x25ce06482ac92b3 0x14924bcca150c71 0x1f8c33a49df8b06 0x1a563c58695142b)) (q (w 0x187a3c5c5c10ce9 0x19d254dc09b0132 0xdfc1d84a1b9436 0x2d160d485269607) (w 0x2c9a290c5210c61 0x147c4c04b278712 0x2d2e2dc852e9303 0x21aa5a7c9e50ee1))))) (q (q (q (q (w 0x170450d4b51865a 0x2d56560863a96a7 0x19645abca570ce9 0x2d6e52b865c96b3) (w 0x1e8a5aec5fd0af1 0x2b023eec7dd0fbe 0x2d7e31d8ac18b1e 0x1a4e34987d10cb1)) (q (w 0x2d8643d85d70c39 0x2a425b1ca490edd 0x2ae443d4a918132 0xc4432e4ab98bae) (w 0xba457b82b896cb 0xc1c2424af78586 0xc1e31783d31272 0x2c225b3c5850a4d))) (q (q (w 0x1962584c015024e 0x1de43bb4b698b0e 0x286650c84fa8eef 0x1adc3cf86dd02e9) (w 0x2cd43204b6b80ea 0x1eac3c6852e966b 0x217a5b6c4570eba 0x121c31e8461167a)) (q (w 0x19e259ecadd1626 0x29b44454b6f8fc6 0x2b0431c4b3d967a 0x1ad635a80749583) (w 0x2dc615c896b056d 0x3745b9c46110bd 0x1ef43ef870f15c2 0x13444458add0c7a)))) (q (q (q (w 0x29c42934b7590de 0x2ada538c87b0b0a 0x2cf4268888b16ea 0x1d2a59ec86f1626) (w 0x113c5bac2b91262 0xb1c06e80c904fe 0x2de623b82b896ef 0x2dee43d853316cd)) (q (w 0x2aee5898b3d1575 0xaaa4e9c9d30899 0x11324e1c7531386 0x1ea2589c63914c2) (w 0x1f943068b3d8f56 0x2dfe0e4854496fb 0x162430d85d510f5 0x2e0604d80990b06))) (q (q (w 0x2e0e069810310bd 0x2e1651385030cf1 0x188c33a89990f65 0x2a6c0cc86209333) (w 0x26c04c807900f6 0x18742cf887a8333 0x26c04c85b70b92 0xa6e14d86309537)) (q (w 0x1e1a5c3c9b90ce9 0x259c3ae47879346 0x2e262ee86809347 0x16c55d85130965) (w 0x2cc04d809700ae 0x2e2e2f386809577 0x26b63fa882b1359 0x4a25c6c3391115)))))) (q (q (q (q (q (w 0x1dc02b8b8f816a 0x2e4e2c786069723 0x1c625cac7e30ced 0x2a6c50e47198e56) (w 0x13ea54dc8771116 0x1f0c3644b97826e 0x2e66232885e8d93 0x19d25cdc93b0192)) (q (w 0x2e763af87790fce 0x1dfa583c991160d 0x2bfc32c477f8f86 0x2e7e319864a95ff) (w 0x15c02d85130971 0x2e86059809b012e 0x2e825d1c2910c61 0x14925cdcb9b173e))) (q (q (w 0x15545cd4ba1938a 0x181c34987a49737 0x247648e874e974b 0xe1a3a7c7c30e9d) (w 0x117c1db83b90722 0x26c04a87f500b6 0x1d5c22d4ba78aaa 0x217c3a580dd0fbe)) (q (w 0xecc2328ac50712 0x219c04d80950772 0x1fd402d8387135a 0x12141818b90935b) (w 0x121c31889ad07a6 0x15545cd85170166 0xe241d949ad9576 0x1f8c3e1875b08ae)))) (q (q (q (w 0x131c33c809b012a 0x2e9c43985551116 0x1fd402d8447070e 0x2cc5c58abb135a) (w 0x18cc25c49ad9736 0x15c02d8ba7135a 0x2b1622f8512935b 0x18cc25c809b012e)) (q (w 0x2e46059805700b6 0x16dc2e086811115 0x16c56284b89737 0x2cc04d809700ae) (w 0x2541c483b0958b 0x1f5432f4ba78136 0x156c5cf4ba98622 0x156c0cc4bab958a))) (q (q (w 0x2eaa0cccac5135a 0x2b140cc8ab5134a 0x2696079844e8333 0x170433a8ac70fc5) (w 0x66444584c710fe 0x2aec24384a510e6 0x2b164d68877158a 0x149a563c5930a4d)) (q (w 0x1c5415b4bab833e 0x219c5bb8b988e2b 0x2b162438ac50672 0x121431883030251) (w 0x2a9400a8371088e 0x3245c14b99870e 0x1d74227845b0176 0x1e343e987ab0e9a))))) (q (q (q (q (w 0x2e645d3852f0f12 0x15c3fa805b1736 0x121c04b809500ee 0x2b1455d8b910166) (w 0x66443f89ad10ee 0x1f7c5d38a588333 0x18e458987bd06fe 0xd04094475d898e)) (q (w 0x111c1b98867090a 0x116c1cb896b002a 0x1d5c1d8899d0a6a 0x1eac3ef8ba70f1a) (w 0x1f143de837f0706 0x1fc403d86391626 0x22c03b80571056 0x14b4413809b012a))) (q (q (w 0x2966069845a935b 0x1d763ae89ad1115 0xaa24d6ca5f0899 0xc844358a5f8502) (w 0x160c335830b158b 0x2ad40c485330a4e 0x34c5708866956b 0x158c17281010672)) (q (w 0x113405d837f0766 0x1c14387844f156a 0x1f4c3ef877d0e9a 0x2b7431f87bf0f7a) (w 0x14b404d8097012a 0x2a6c2b147059106 0x113c05d810105ca 0x34c3e983b30e9a)))) (q (q (q (w 0x2c4c22c87bf06fe 0x1c1444584c70c72 0x14b404d8097012a 0x220c439875d08ce) (w 0x66425284870166 0x220c49783891576 0x1e7c36147058332 0x1b0e03a80e50d6e)) (q (w 0x9344b5809f0992 0x267429a845b08ae 0x1e343ab844f0a5e 0x1f4c3d587df0e9a) (w 0x1efc3e287bd0706 0x3c438286391626 0x1fc4243875d08ce 0x220c05988270116))) (q (q (w 0x2aec0cc84a510e6 0x21fc5c58a708e0b 0x66444180b31712 0x1eec36d81748e1f) (w 0x54c09a838f0e66 0x116427b84fb080a 0x3c4413808b08ae 0x40c1c48a588e67)) (q (w 0x131c445870f0762 0x1d5c22780bb0e66 0x1f7c3be874d0ee6 0xdfc1c187d30f86) (w 0x2c4c3df87c10f7a 0x25c04a84870c72 0x129443988830136 0x1c3e43b8abb0332))))))) (q (q (q (q (q (q (w 0x3742638b8d10cd 0x1d5c1c4845b08ae 0x217c23387df0762 0x2c4c38787bd06fe) (w 0x26c04a84870c72 0x220c55d84a510e6 0x2e02382c7050332 0x19642c7887f0aa2)) (q (w 0x18e43df87d30fa2 0x221c0cc8883090e 0x2ccc22b470f8e0a 0xdb41eb47338c46) (w 0x1c2638482a88e9b 0x1ac23abc9630f69 0x2ccc59b46b18f96 0xde41eb475d9406))) (q (q (w 0x2221bcc47f0902 0x1c245a2477d90a6 0xc8433647098352 0x1d5e3ab86228f1b) (w 0x24be140827f116d 0x187a4b1c55d13d9 0x1eda4f6c2710bca 0x1d4e3a986230ef2)) (q (w 0xec50b4a03889a 0x245e3e98916942f 0x296625684af00d1 0x197254dc4db0cf1) (w 0x1f543b9849b172e 0x5144ba8068956b 0x16c2599c47d047e 0xbda5c1c06500c6)))) (q (q (q (w 0x1f2c3974b91850e 0x2de05b85208e5f 0x14862d680670b5d 0x194a2d6c4430c3d) (w 0x9940f945af8ac2 0xec25cbc609033e 0x2e6e1bf8b998852 0x2eb60ae81410305)) (q (w 0x286a5ccc3891731 0x24a403a4baf8982 0x19d25d8c4311253 0x1f4432d4bb38b92) (w 0x1141dc47d18fa6 0x266e4cd8b36976b 0x4225dbc48b0cb1 0x4025dcc04508ca))) (q (q (w 0x64c0d84bbb808a 0x2b40a180ce977b 0x50e2328652815b 0x1d6c22c4bbf8ac2) (w 0xc84335475b8f86 0x1544a086fc9783 0x1a1c002494184d6 0xaec23b845c8d0f)) (q (w 0x117613f80dd058e 0x1dd63d487ab0ee9 0x115a3d4c5870cb5 0x1db43564bc389a2) (w 0x4f415546ad80aa 0x2f1e2668678978b 0x19725e4c24d056d 0x86a5e5c49b0632))))) (q (q (q (q (w 0x1ac403a4bcd846e 0x4f609e865c8d63 0x2f3e2d085a300d1 0x28163358a050cd9) (w 0x11723e8c7d10f7d 0x1f4c3c9445d898e 0x1c1e3e187068f27 0x42a5e8c5770905)) (q (w 0x1f4431e4bd3808a 0x1e5e3d587968fa3 0x15e23d5c2c712bd 0x2f561e885170bd2) (w 0x18825e0c6331781 0x187a5ebc6190832 0xd825ecc425082e 0x167c3354bdb82fa))) (q (q (w 0x2f7e268867897bb 0x1f063e087c30fc6 0xc845884be18c76 0x2f96022810897c7) (w 0x1d32552c02b1549 0x9c05643ed87da 0x1d3604b8bac815b 0x6c20d7c029035d)) (q (w 0xac1c341b18052 0x76601d81d8870f 0x6ca0eec03b03b9 0x9c06841b38052) (w 0x3be01c80ee81a3 0x76a0ebc03b03ad 0xe407641db8076 0x3ae01c80ea81db)))) (q (q (q (w 0x60a4bdc03d12f5 0x8841224183812e 0x11e01b80468443 0x33a122c09904f5) (w 0x26c22240cf804e 0xe5e01e839684f7 0x2a7a222c02b1529 0x8cc5de4a958aae)) (q (w 0x10e00e80428467 0x102218c0930861 0x24c2174041803a 0xe3e01a838e885f) (w 0x3920e3c033038d 0x24413540e58062 0x5de047817684d7 0x25f20bac08f02e9))) (q (q (w 0x244136497d8a2e 0x2a7628d8a9c84db 0x2efa54fc2eb1771 0x18cc3344bad85d6) (w 0x2a6601e8a989773 0x2da584c4491611 0x25c50240b5816a 0x248e0198922816f)) (q (w 0x2bfa4b5c03112d5 0x1a2c0024a058b1e 0x1a3634680048d17 0x152002c68f0009) (w 0x1aa402a468f8d56 0x15635780548d53 0x1d2355c6b700e9 0x1af405440758d72)))))) (q (q (q (q (q (w 0x1abe36f818e8153 0x93a0c7c6e1031d 0x1cb41b4424f8df2 0x1ade3da862286d3) (w 0x188a35cc7b30c45 0x1ee431146bd8f6e 0x1b7e3bc875e8c47 0xda2370c7790ed1)) (q (w 0x1cac36643698ef2 0x1be639587208d9b 0x63a054c72b0151 0x1f7c3b1418f8e56) (w 0x1abe3ef86ae8e43 0x1d9238ec7d30e39 0x1f0c35c472b8fa6 0x1afe3e586be8d73))) (q (q (w 0x1ce2379c7cb0de5 0x1eec351472d8f9a 0x1b063dd86c08d47 0x1cf2345c7bb0d15) (w 0x1e7c3a347398f3e 0x1a363cf868c8e7b 0x1aaa347c79f0d1d 0x1db439f46ab8f3e)) (q (w 0x1d63b680748e7f 0x1c02373c7290dcd 0x1ca400247018e52 0x1563948054800b) (w 0x6201cc0390031 0x1fac00c40818102 0xb601680188e53 0x6201bc0370031)))) (q (q (q (w 0xf400c403b8076 0x1f603e8018807b 0x6203fc07f0031 0x20ac00c47479052) (w 0x1d8e41f80188ebf 0x623b2c83b0031 0x211c00c47699066 0x1de641780188edb)) (q (w 0x623cfc84b0031 0x214c00c47b390b6 0x1ede42180188f6b 0x623dcc8570031) (w 0x213c00c47bb906e 0x3600680888033 0x222007c00f0111 0x1fbc04440118022))) (q (q (w 0x10e01780428113 0x10a020c02f0081 0x2340204043811a 0x11e01280468083) (w 0x1ca2119c0290465 0x1fb401647298036 0xde0128036805b 0x1d7a3a3c7f30e8d)) (q (w 0x1fd4044475f8fea 0x1d8e40487628113 0x1da23b2c8050ec9 0x20443b647698ffa) (w 0x1de63fc87788edb 0x1eca3cfc8150f3d 0x20743da47b3904a 0x1ede40687b68f6b))))) (q (q (q (q (w 0x1eea3dcc8210f71 0x206400c47bb9002 0x13f43ba860e8033 0x69e0d385268eeb) (w 0x8de2bc82370b01 0x16d23e1c1a91315 0x15323e5c579046e 0x4a23e6c03d0076)) (q (w 0x28bc32d47d380ca 0xc442c787c30fbf 0x1d8c24587b68fd7 0x1fd6118857a8fdf) (w 0x22e2414c2450472 0x23a2415c89301ba 0x14642a1482f92ee 0x20de0b580ee9067))) (q (q (w 0x13c241dc4770575 0x13aa41fc08100fa 0x13c2275c4ef010a 0x10942fe84ef8106) (w 0x163c2c488fc9087 0x212e2c48524908f 0x15aa427c1670251 0x162448148538b72)) (q (w 0x237242dc52510af 0x150a4bbc8e90916 0x8dc10c4aff8aa2 0x2ef6043841d0b02) (w 0x15ea5dfcbcf0af1 0x15325f3c217179e 0x9840ce4be983a2 0x162445f4beb84ba)))) (q (q (q (w 0x10b4215894497db 0x105c21083b697df 0x23b424588e097e3 0x2fd6105857c97e7) (w 0x23925fbc287056d 0x23625fcc8f1097a 0x2fe65fc84c709a2 0x2fee16982c91145)) (q (w 0x18e25fecacf0c79 0x265452f4bff95a6 0x1ae43b94c018616 0x301635c87e29807) (w 0x113a603cad111ad 0x3245754c098912 0x2ac60648ab09817 0xa04606c2d31231))) (q (q (w 0x30461438916981f 0x124c609c3850899 0x305e232864e982b 0x102c1c780050e69) (w 0x1a3c36e4c19806a 0xc3460ec1751837 0x297c08883db0192 0x1c34237846d089e)) (q (w 0x1af431187671396 0x24c0d482810d72 0x5d450780e487b7 0x283e0a98111022e) (w 0x283c23786b90ecd 0x54c1ed82c505a2 0x116427b84fb1482 0x122456687590ee2))))))))) (q (q (q (q (q (q (q (q (w 0x121c60943db8502 0xc34345866d0d52 0x297c06580c30616 0x19e2520c281055a) (w 0xca44934c1f980a 0xe3a610c6690cda 0x232c244844d0706 0x4b408c4c239192)) (q (w 0x19e2096c1530146 0x1a2c3694c258fc2 0x55c48b81190506 0xa046024c2788b2) (w 0x23c41ed88b49853 0x19e2615cc290cf2 0x30ac4728c2d9852 0x30c6134c2b97f2))) (q (q (w 0x113c23783830196 0x27043958a4d089a 0x122433c8c250fc6 0x235c40188391192) (w 0x18ea612cbf91196 0x30ac6124c2f85a6 0x14ac22582ae984b 0x19a433685830616)) (q (w 0x6dc5204c31890e 0x30ce45d82c5056e 0x30c4236833906ce 0x272c37089610e1a) (w 0x115c35e86b70c46 0xa0456687110eb2 0x21c445486330352 0x30d642088ef1016)))) (q (q (q (w 0x15544518b711155 0x193c32582c305c6 0x3241c1888d08ca 0x1fec430844f089a) (w 0x272c27b84051062 0x1af439987110ee2 0xf6c4598633122e 0x30d661a84890502)) (q (w 0x29040db8719056d 0xce41c188b9058a 0x1d2c3818c31089a 0x18cc4c986230ef6) (w 0x238c0d48281036f 0x201c41e886d114e 0x303c4764a41986a 0x283a61bc8a9186b))) (q (q (w 0x2b2422c846f0592 0x1b7c37084fb0c76 0x264c35e876f0f7a 0xa0424483db1162) (w 0x229c60788e087b7 0x290461b83db141f 0x34007876287b7 0x30ca437c86f0022)) (q (w 0x30c422683390706 0x264c3bd874b0e06 0x2b3431981a90e22 0x23bc40588711152) (w 0x6da520c2811082 0x21b445388e30352 0x290425e8807107a 0x12f461b41b78502))))) (q (q (q (q (w 0x6de1ed81b7141e 0x10c40ff8267049d 0x39461181c30786 0x1ce439e868f0d56) (w 0x1b5436089970d16 0x324061812d0da6 0x11b41c283830196 0x1b84226844f08de)) (q (w 0x200c4c986bd0e96 0x232c24488691072 0x4b60a984051192 0x13ec0968339125d) (w 0x1dc422b845909ee 0x232c25e84890eb2 0x4b634085b71192 0x22440e1c2e3182d))) (q (q (w 0x245c227892f0192 0x2324244812d1382 0x193a096c6331196 0x309c23741ff8586) (w 0x32c061824f8e56 0xe0c4e08a49089e 0x18f458987bf0f7a 0x12f409688d305a6)) (q (w 0x229446488d50912 0x6dc46588031072 0x273c335412d984a 0x23c27f41b7924e) (w 0x155432542678126 0x45e08b893687b7 0x250a360c54f0c99 0x1b4e293891f0b16)))) (q (q (q (w 0x4b627582ef0259 0x266239ccb371181 0x324604473d8b92 0x283e0a684b2932f) (w 0x1c7c3b3820105e9 0x308e0df8af09483 0x309618681a50551 0x2482613c42909ed)) (q (w 0x1872618c1bd0372 0x21144a24c3384ee 0x1543ce4c3790ea 0xa04612479d8b3a) (w 0x250a61cc2d3184b 0x150a61dc4970926 0x12346094c3d8baa 0x3106493866a987f))) (q (q (w 0x308425484ab036d 0x19a4599847e836f 0x92c3594b338cda 0x6a44c78a5e8d67) (w 0x1b4e2e686d2931f 0x7a2621c0a10235 0x3401d4c4594ce 0x32c1554c478022)) (q (w 0x19d2624c281061e 0x32c2274c4b9852 0x15ea627c497189b 0xf6a628c51f041e) (w 0x12ac5464c5388ca 0xba416e888e98ab 0x316628b857a98af 0x2cfc62dc9930ef5)))))) (q (q (q (q (q (w 0x317e4f584f698bb 0x2cea1c0c3810899 0xe043458c618186 0x1ad448f86a51876) (w 0xe142294c638d62 0x1ac448f86a51876 0x1efc4e08c6298cb 0x9340f24c638c7a)) (q (w 0x43423f42498492 0x31a66148a2098cf 0x31ae046809103d5 0x1164636c9170eb1) (w 0x31c656888b098df 0x31ce0d489931609 0x222c4128a8b0b06 0x113a63ac633116a))) (q (q (w 0xa0463a4c779386 0x31d645a8c0f121a 0x31d263cc9950559 0x1040f44c7598d2) (w 0x16cc63dc6a30372 0x32c06186a50d52 0x31d663a812c98fb 0x86263fcc051441)) (q (w 0x2b3c5644c81832a 0x320e61d8ac2959f 0x31a663a8c69121d 0x31d647585bb11d1) (w 0x30d43198c5d1515 0x21cc40682810352 0x4b463488ef1152 0x30d62638458825b)))) (q (q (q (w 0x3cc22c4c5d81a6 0x1a941c0868681e7 0x30ec59d80c7017e 0x1a1a05fc6b1123e) (w 0xe141c186a50182 0x247c61d8b3b089a 0x132c62f43818d62 0x31a65548b6498bf)) (q (w 0x28f2642c7070f85 0x103a527c4d9149e 0x156c329440f89b2 0x32262aa8652990f) (w 0x2a145b24c8b88ca 0x1ada647c281191b 0x30c2274c9192ce 0x312462182aa9927))) (q (q (w 0x32c1574c438502 0x325e52887ce992b 0x263a64cc49516ca 0xc444768c9b85a6) (w 0x269c3814c9d9152 0x1a924d3cc250446 0xbdc24e8c430d9e 0x1c746248c2516ca)) (q (w 0x1f8c3f0870713ca 0x327e1408a849887 0x127424f859b0d49 0x1ac464f8b650cb6) (w 0x202c43883110822 0x32861408c051082 0x92c17a8c850e3d 0x19da642c2810622))))) (q (q (q (q (w 0xa041888c851886 0x185a621c8711016 0xcdc2c18c47082a 0x1be40e987db0cb6) (w 0x145c2a785430a8a 0x23ac47488e705ea 0x171c2e685d10496 0x203414083110b6e)) (q (w 0x19da121c24310e6 0xb1445d8243180a 0x11a41408ca11886 0x307a121cc9d1152) (w 0x4b464c824309b6 0x125464642438502 0xa04096824311e2 0x90e0d08936825b))) (q (q (w 0x13fa04fc09f08b1 0x317c4f58499183a 0x9dc31044998996 0x250c24c891e8fb7) (w 0x1f643bb84fa8933 0x269e14089a69887 0x1da262fc00f0f69 0xc444c74c85801e)) (q (w 0x55c051811a931f 0x46e52b86788147 0x26dc17b846b0cf1 0x295e3df87bd0e3a) (w 0x323a079c0f309f5 0x4b46154c8d892a 0x24ce0df8932825b 0x69a615c59b0cb5)))) (q (q (q (w 0x88c17a4c9d8b36 0x3286189865b0447 0x328e3df8a0b15d5 0x2b6e140830f15b5) (w 0x2f12652c1a10559 0x5643594ca7861e 0xaac17b82f50186 0x328c61746b38502)) (q (w 0x329e1408ca69947 0x120a654c1a903d1 0x10b460d4cab82ce 0x13ec27b815302ea) (w 0x32ae655847c9837 0x9ea656c84f0905 0xa045754415882a 0x2892575c0c905a2))) (q (q (w 0xe245c24caf836a 0x29161888a44970b 0xaaa5f7c09317dd 0xb445574a2f945e) (w 0x10b41f386069963 0x13dc0aa8500885b 0x326e1888c9a9967 0x14c2621cc4316c9)) (q (w 0x2df433b4cb58372 0x2d3e5a7865896fb 0x3cc2274cb789ee 0x3ce3a78a4d0eee) (w 0x28942c78af50a4d 0x1d3c4d2845895eb 0x165c32d49a5949a 0x126c18a865c8b2f))))))) (q (q (q (q (q (q (w 0x171c1348b7c9973 0x6a42c8852696fb 0x1efc5058aea9977 0xb4c4fb4aeb8c76) (w 0xab449e86a4997b 0x24f61408c251892 0xc3e140830f1929 0x10bc64ac0550e91)) (q (w 0x33062dd8676997f 0x330e01a803108b5 0x331604b809b0a25 0x3084620832714b1) (w 0xb440648c78998f 0x143c0c08cc9913a 0x11846644ccb8352 0x238425281a91996))) (q (q (w 0x303c48584bb09a2 0x3326140812d185a 0x25c04d80b30a29 0x6a463540b3998a) (w 0x332e2e38676998b 0x333604980910c19 0x333e4a18c5b1975 0x33461408c251892)) (q (w 0x144a669c60503c9 0x28ec5924cd58852 0x331a66ccae319af 0x31c2663cc21095e) (w 0x6a45b34c719992 0x2654140897296cf 0xa0432782e91136 0x230416281a90c66)))) (q (q (q (w 0x332622f8633133e 0x331c33684a51011 0x202458888dc9013 0x19dc2dd81a91802) (w 0xa0460284d10502 0x316c5b348098166 0x200466388bf1803 0x18cc4044cdb8166)) (q (w 0xa044cf8cdb058a 0x1dfc5b348098c66 0x332422f880899b7 0x332609c81769013) (w 0x227c0c08cd516f9 0xab466880c9123e 0x207c44288550502 0x121c2274cd18352))) (q (q (w 0xa044ca8cd099ab 0x2df65be891e99a3 0x2df46678995061d 0x128c2148069043e) (w 0x6042878513094e 0x238c66882d1113e 0xa0426d84d909a2 0x208444288550976)) (q (w 0x117c0d48887103e 0x4b46168809120e 0x7fc15c480998e2 0x22b46028b2483ff) (w 0x1ff44318281198e 0x143a410c8af0c66 0x229c44684a50302 0x228c25d84d101ba))))) (q (q (q (q (w 0x1a740ff8633133e 0x228c2dd86770fc6 0xa04663899f115a 0x117c31987fd10c6) (w 0x202445988af1042 0x24120ffc12d18e2 0x1c8423648099936 0x195431a48218f9e)) (q (w 0x28e0518458932b 0xbd45bec5690ced 0x333e64f8a4498e3 0x28a404c1ff1012) (w 0xfa434786d5091e 0x196c65082f70266 0x29344f2871d16ca 0x21f433c87e30fc2))) (q (q (w 0x28e1888281102e 0x1dfc099c1a913f5 0x28c650ca450faa 0x1c7c3f18c708147) (w 0x564125891e98e3 0xbd417b86770822 0x1f0c381871b136e 0x127424f89a71286)) (q (w 0xc441408b650cb6 0x323a0acc281150a 0x226c0c0850f090e 0x213425d815905a2) (w 0x562125c87d102e 0x92c231889b05a2 0x28c426881710fa 0x56606480fa8147)))) (q (q (q (w 0x4b44048ca10145 0x25b415540a383fe 0x20260648ac90497 0x7fc0518ccf115d) (w 0x25b626888e283ff 0x269e0c082db0215 0x31e2650c4430a29 0xb746434ccf8352)) (q (w 0x17542a24cd188be 0x337e0c0810a99bb 0x338600780110071 0x338e05e82850555) (w 0x33960e782e103f1 0x339e28c851b0f3d 0x33a6188848f18ed 0xf94123813f1281))) (q (q (w 0x196c66686090456 0x28d45128af50cb2 0x279459e85270a4a 0x1f843f2877f08e6) (w 0x19dc2e0858f0fc6 0xa0c48b4af58b82 0x30ae18b8c2a99d7 0x24d261ec5171879)) (q (w 0xa0c35c49358346 0x3c00687b699db 0x26cc31d4cef90e6 0x24c415b49b38c0e) (w 0x2d140df8cf18ef6 0x25543884cf384fe 0x14c267ac2b912ab 0xdac1cb4cf78f12)))))) (q (q (q (q (q (w 0x33ee22183b699f3 0x33f61c5838d1241 0x14d267fc55b0771 0x149a4d1c45b1346) (w 0x1b7c59b4d018356 0x340e06e82b90e2e 0x3416244816f09f5 0x2cda683c2e9182d)) (q (w 0x163c00c4b399672 0x342e1c189369a13 0x343e0658d0d870a 0x344664981ab0346) (w 0x1af4689c9cb1585 0xed420a83b89a2b 0xae015802500c2 0x193a20ac55b0c99))) (q (q (w 0xdec59b4d1788be 0x15844d4437b8192 0x346e57a876c9a33 0x118c66f4d1d8aae) (w 0x34862aa88109a3f 0x193a68ecd1d03fd 0x117c3254d238c52 0x1f7e3ef82aa9a4b)) (q (w 0x62693c55b1a49 0x9e40fe4d1b9a36 0x34ae27189709a53 0x34a2696c1a9161d) (w 0x34b2694c0250052 0x5cc2804d2f85a6 0x8542bd41738862 0x2f265e486769a63)))) (q (q (q (w 0x143a699c3110cb5 0x1ed269ac18108c2 0x132c33a4d378592 0x4ec2274d398b8a) (w 0xf8c2264d3b827e 0x298466a4d3d87c2 0x298616a80c90c82 0x1eba404c2d51011)) (q (w 0xb0c0f947af8b72 0x1ff4304863b04ca 0x264c3d787a70f7a 0x161401280290d72) (w 0x16dc400827f1a7f 0x642f8876d03ba 0x2c00480070bc6 0x350604485ed102a))) (q (q (w 0x1ff4173856103f1 0x350e01280290f5e 0x20741998805050e 0x178c00c88011a82) (w 0x77400580070eda 0x17b440a80090be2 0x350c40e4d418112 0x1db400c88011a7e)) (q (w 0x16dc00580070012 0x9842f7881504fe 0x20046a085e50be6 0x33a60648ce8902b) (w 0x9c01282e90201 0x205619e88149a7f 0x11626a0c4951581 0xba44c14d4381c6))))) (q (q (q (q (w 0x35161aa850e9307 0x24626a3c8150d01 0x352e4008d4984fe 0x34fc25983510cd9) (w 0x139c2718d030ff2 0x18419d833d0112 0x18613f84bb00ba 0x240308d4b0f69)) (q (w 0x351c00388370016 0x35243da40619002 0x2400380610c66 0x34da030c8010016) (w 0x2c00480070c66 0x7741ab81f29a6f 0xb0c01280290676 0x34fc16287fd13de))) (q (q (w 0x207400482c70ff2 0x20040308d370592 0x1866a38007106e 0x197241bc7190575) (w 0xf02554c30b1552 0x1ae4520436586ca 0xa1c3f987ed0036 0x15f42c18a869483)) (q (w 0x12ec1888a410f3e 0x1fbc20e8805050e 0x24273876309c6 0x86404480070016) (w 0x1ee4199833b067a 0x1c40a8d4700c2 0x200402f800b0012 0x201464c880c80bf)))) (q (q (q (w 0x2072030c05f104a 0xb1c16487f91a3e 0x205601380250586 0x2906013802519bd) (w 0x240038d1d0031 0x194c2ad88250016 0x1c4450587c2950f 0xa1c06e82b91933)) (q (w 0x240038769102a 0xb9c17487790016 0x2a1c0058009000e 0x3740648cf4950f) (w 0x1c54384630ef2 0xc44143800b0012 0x329c3594a87902a 0x19dc33c841114ae))) (q (q (w 0x282c38e89b716ca 0x18f43df87bd13ca 0xc4414387f30fda 0x1c40a8a870f6a) (w 0x1ace412800b0012 0x166438ec49d0cb1 0x2004359806094af 0x2902030c80500be)) (q (w 0x134468146b385d2 0x2400384630ef2 0x2a1e40282870016 0xaac1858cd50cd9) (w 0x1af44c989cb0e06 0x205435987790192 0x24003800b0c66 0xae41858954994f)))))))) (q (q (q (q (q (q (q (w 0x1d8c06e80c91622 0x329c2318a870ef2 0x18cc4028287102a 0x205600480070016) (w 0x42c083817901dd 0x9c012800705d2 0x20141438c7e804f 0x17c4128815101a)) (q (w 0x2c03087b91002 0x1b5a030c0070012 0x2c3da86d78592 0x201403080070012) (w 0x1a3c39240619002 0x4fc1f2868f8636 0x1fcc00d8b4708a2 0xb246a447258192))) (q (q (w 0x1a22543c801102b 0x2d0422d46899262 0xae2653c63d1683 0xc5c2cb40d981b2) (w 0x335613f89168b2f 0x19e266fc3e50cb1 0x1ac267ac2b902b6 0x75c2a64d038b96)) (q (w 0x17540eb85449a3b 0x31c59d4215842a 0xb1c13f8cce9a3f 0x15746944ccf8192) (w 0x333c3fe82e71a6f 0x1c0a667caf51032 0x117c32946898d12 0x2acc24a880d1a7f)))) (q (q (q (w 0x155c69480190b1e 0x2c004800705ce 0x104448f4ab38192 0x6ec18c849d1286) (w 0x1a2461587df0cb2 0x26dc3f987ed0036 0x24c406c87070faa 0x3240d482ad0e06)) (q (w 0x15ea00dc27f058e 0x1e7c2ea8517042a 0x160c2c785891032 0x2acc3b485550036) (w 0x17c4128ccf1022 0x2c0308a87103a 0x6e4008009000e 0x640158af51a41))) (q (q (w 0x1c23286b3190e 0xae174800b0012 0x1fe20ddc4630d65 0x17c412801b0056) (w 0x113200dca87103a 0x131c59c4215892a 0x1ace0df8cf68d13 0x1fe23f6c5551a35)) (q (w 0x19b4243868908ca 0x1fce40683210c66 0x1fcc01386890ef1 0x17c4128801101a) (w 0x2074319866d090e 0x6c3dc8321150e 0x18400380090016 0x2b0c2688b16804f))))) (q (q (q (q (w 0x6ec3b187790d13 0x19b424380271622 0x6c3dc83210c66 0x20940308a87103a) (w 0x2c004800700be 0x270c561401b9002 0x12f459b40278192 0x18625d868080bf)) (q (w 0xc223f9c1a50485 0x103429748018436 0x206606180a89023 0x19724e1c48f089d) (w 0x5bc5144a87891e 0x140420384309453 0x2ace1428916880f 0x19e20ecc25f03b1))) (q (q (w 0x10942bc4b1782aa 0x11845204ccf88fa 0x290416a87789483 0xb0c0058009000e) (w 0x3486566880499ef 0x6c19c8a211049 0x20343de89b71a8f 0x339267bc63919ee)) (q (w 0x6c01280290aae 0xf442ec857899cb 0x3536319864c9a97 0xb443fc81bb0259) (w 0x18cc32685610ed2 0x24003800b0586 0x27cc3b14d4f8ce6 0x1254247879f101a)))) (q (q (q (w 0xc445b28ae5090e 0x4a40448d4f0f72 0xcb419a8337100a 0x33dc40e801b00ba) (w 0x17600480070016 0x174044c3391049 0xce400d405d8036 0x33de6a3880c93e7)) (q (w 0x6441285c10ced 0x339469b89f30eda 0x26dc3bc82d10ffa 0x27fc31c881d0f9e) (w 0x2c161805d0faa 0x33da3fec009000e 0x18e440e87fd0376 0x1f543e789ff136e))) (q (q (w 0x12f422c405d80ba 0x1ff62aa83b28377 0x11626a3c43b0c2d 0xa0c2d94d4f89a2) (w 0x354e2e486769aa3 0x11443a8896112b5 0x4a423f4d558192 0x29065208cf69aaf)) (q (w 0x1efc00d832d1a41 0x1d9267bc05d0c82 0x1da40518d21865a 0x33dc40e855b0ac2) (w 0x24003800b0036 0x1db267bc9f3104a 0xcb400d4d59944a 0x6d46ac80189ab7)))))) (q (q (q (q (q (w 0xa40fc8d29039e 0x940058009000e 0x302c3b440258036 0x356c4028281004a) (w 0x259c4db8a410ef2 0x1efc3e287bd1416 0x33dc6a687b50c7a 0x1c3dc89f3104a)) (q (w 0xa602e800b0012 0x2016014805d131d 0xc444068495004d 0x2074643845f0502) (w 0x3484014805d100a 0x2c00480070ef2 0x2014690480d8036 0x1c406802b0f6a))) (q (q (w 0xa400d800b0012 0x2c00480070ed2 0x20165268c348057 0xac00c87eb1a41) (w 0x2c00480070ed2 0xae014805d0036 0x346a406caf50031 0x240038ce51a6e)) (q (w 0x156468d481d8016 0x1f144b380250abe 0xac40e87b50c7a 0x1740058009000e) (w 0x9600d80890052 0xac2014c4d91479 0x1c22015c319018a 0x137c34040898502)))) (q (q (q (w 0x8bc32b8724818b 0xac41408527089e 0x281c4e08a0b055a 0x1da40d486410f7e) (w 0x32416e82d90f6a 0x6c0058009000e 0x3aa003c02500ba 0x17ac698400982c6)) (q (w 0xb6c3fc400b8a2e 0x1e00d8025000e 0x321a00dc55d0ca5 0x117c1ed402588be) (w 0x68c14182ac80bb 0x1eec1a0876481d7 0x1aa232bc27f0502 0x34ec293868b045e))) (q (q (w 0xe0c15682b1050a 0x1c9622881a901d6 0x1da622c8a2901f1 0x36c22c815501f1) (w 0x6f4124853082ab 0x79411489428493 0x90a3fccc31123e 0xeca0d3c527034e)) (q (w 0x1fe2121c4430aa2 0x1fe63f981a70492 0x26741c583c506d1 0x145c2ea854686d3) (w 0xe141c18934878b 0x207626384f68a8f 0x1db2412c007198d 0x24d62db85c10f9a))))) (q (q (q (q (w 0x263e28b85e70a99 0x2766164827f13b1 0x2e1a4f9c1490305 0x1c49a4a2989a2) (w 0x5160a28128926b 0x19d2520c5590a91 0x34442274cc789a2 0x33ce1628cf299cb)) (q (w 0xac2506ca0d08ad 0x209c04587f10a8e 0x160c2a3852699ef 0x114467b830b0cde) (w 0x124450389c11416 0x1fc431f8b470f7e 0x32456e88270116 0x25c5954cf781ae))) (q (q (w 0x33dc4374b2b8136 0x2b0c2438b2b0ed2 0x1ec230885f0192 0x2b7404d807900ee) (w 0x1ef452487bf1382 0x2cae05987c70d96 0x249a4a5c0071295 0x1c4a34927800e)) (q (w 0x1a60038068928f 0x2a3a4a6c0071299 0x1c4e74a8f800e 0x28c60038a30939f) (w 0x2f3a54bc007152d 0x1c52c4bcf800e 0x2de00380b694b3 0xf23e6c0070f99)))) (q (q (q (w 0x1c01d403d800e 0x20600380808077 0x1f201cc0070071 0x1c5df407d800e) (w 0x20fe003883e977f 0x2f9a03fc00700fd 0x1c6104be7800e 0x311e0038c469843)) (q (w 0x6da545c0071515 0x1c59941b7800e 0x31060038c409667 0x115a003c00719c1) (w 0x7cc4314ce186c6 0xadc0cf81a9036a 0x21ac433892f14be 0x254190834d0672))) (q (q (w 0x225a52fc30b0132 0xadc15c81bf01ba 0x344613f873299ef 0x3c008800d0ef1) (w 0x16dc533477990be 0x2b8a533c677056e 0x188268dc63b12de 0x443dd4d2984f2)) (q (w 0x34de433800f001a 0x154c6acc1cd0a89 0x19a41928a309ab7 0xc8c3354d5d8cda) (w 0x35742578a591462 0x35862608a6c9abf 0x1a26b1c28d122d 0x315a6b2c3fd029a))))))) (q (q (q (q (q (q (w 0x11c1d94d679586 0x35ae15389169ad3 0x35b618f8121029d 0x15aa6b7c2170afd) (w 0xca44934d718b0a 0x35d613c86189ae7 0x15e25d3c37f174d 0x35de1cb837706e6)) (q (w 0x33e61db8cf90771 0x35e631c8a510f79 0xe1a6bdc47d10dd 0x35f61db83b906d6) (w 0x42c08480ab01dd 0x36062e3867a9aff 0x219a652c2831949 0x2d4613f828116a2))) (q (q (w 0x218c173855d03f5 0x26404a81b5037e 0xcae199832a9b07 0x361648b871112bd) (w 0x361e14082d10e11 0x19b26c4c2c50e11 0x2cbe3128199165e 0x1fac6c5c33310d5)) (q (w 0x189432782c31292 0x2d824a4cb2f110e 0x26c04c85830b12 0x192c4a48b28965f) (w 0x189450049498c4a 0x2bd41ed88769653 0x222c594887f0c4a 0x291c5134b619292)))) (q (q (q (w 0xec44318389168a 0x26c04a83870ac2 0x16c428b88770a3a 0x2524445805900b6) (w 0x2d8444386690b06 0x192c594887f0332 0x49c24149498c4a 0x2ca61b88386948f)) (q (w 0xac25b0c49516d1 0x218c33682d10616 0x1a6404e85610a8e 0x145c28f851d0ebe) (w 0x1254228893b110e 0x21cc56180c9092e 0x1c34232845f10be 0x1fc43c187851396))) (q (q (w 0x66431288270116 0x163c29d4d8d9292 0x15844318b450b06 0x14ee0cc86250d32) (w 0x14ea6c7c6250cd1 0x2dec28b8d8d0a3a 0xeca29dc9491b1a 0x2c1a34cc69906ee)) (q (w 0x21fc4a485170a9e 0x156c34c49498a76 0x26c04a805b1652 0x14ee4a4853b10fe) (w 0x1a6625d84bd1af5 0x2ab24a4c5871559 0x123c4374b078b1e 0x35ee24a887309be))))) (q (q (q (q (w 0x18e43df89e50cb2 0x1e403b807b0b1e 0x220a6c6c53b1106 0x1ec6bd4d919582) (w 0x10c26bdc07900ee 0x364e09a8c95992a 0x26c04c8ab90c39 0x21fc6bd853b1106)) (q (w 0x35ec32c4ab99b1a 0x160c31c87bf13ca 0x2ae655c853b1106 0x2ae444584bb14d9) (w 0x2c6255cc53b1106 0x220c43d85330b12 0x127c3524d8d8a76 0x6d429a83630b66))) (q (q (w 0x68c1f2886303e6 0x2c642928b450356 0x25404587f10cb2 0x1d7c04e88270132) (w 0x2794503851d0a3e 0x18e43e289670f7e 0x14ec441851710ee 0x2542af81fc86c7)) (q (w 0x8240c74d958132 0x1a9434586f30506 0x209c04587f10d52 0xc6409e82b0831f) (w 0x1a2a09eca0b13ca 0x1aa4413818f0372 0x4f41c187f10116 0x1f0c0d485290492)))) (q (q (q (w 0x21fc6ca886305a6 0xd8c2c785990b36 0x2742b280590362 0x1f2428e851f0ebe) (w 0x1bbc3df8a0b140e 0x21dc31c87c512ce 0xd8e29d88830a2e 0x157c1d98b270c35)) (q (w 0x27ec58c887f0b06 0x281c04d8099012a 0x18e43e289670f7e 0x186a593c53b1106) (w 0x6a443f886315aa 0x14a41d485830b1e 0x26404a837f0a4a 0x259c3df8a070136))) (q (q (w 0x145c43b86390f8a 0x2b5629d88831b1a 0x342a068c0ff01a1 0x113c228849f093a) (w 0x209c04587f101d6 0x281c6b5852881ff 0x2c9c63e88629b2b 0x1fc46ca83830a8e)) (q (w 0x1f1437788270116 0x279461580ff0196 0x18e43df89c11416 0x3fc064853b1106) (w 0x27946158a0b1382 0x14ec44186390f7e 0xb0c0d88ad514ae 0x2743df89e506c6)))))) (q (q (q (q (q (w 0x147443b875f0c72 0x1646c685170a3e 0x113207fc53b1106 0x1efc4e08ca7174e) (w 0x34c29d88830c7a 0x25408581030586 0x3fc2868873092a 0x40e55c80970136)) (q (w 0x125429d8b431105 0x26c07f850d10e6 0x40c42f8ab9012e 0x295e2c4852686c7) (w 0x40c42f82d506c5 0x113a081c53b1106 0x2ec29d888314e6 0x143443984950206))) (q (q (w 0x2ae404b809b01fe 0x40e093830881ff 0xe5c1d884611691 0x2794553887b0a3a) (w 0x25403d86390f7e 0x195425c8b290136 0x1c3c243805b00ae 0x3fe29d888301fe)) (q (w 0xaaa1b1c9af0c71 0x151c225813f16a2 0x209c04587f119ca 0x1c3e2cf86688a1b) (w 0x14743af809d0a19 0x149429385330a3e 0x1efc50589c1140e 0x27629d88830c72)))) (q (q (q (w 0x1cdc439848906d1 0x1aa435284610d16 0x32406580c310be 0x1594226845107d2) (w 0x14cc291822d0346 0x1f1c413808b0fe2 0x1f144b387bf1382 0x220c31c87bd1492)) (q (w 0x1efc5058ac50a76 0xc2c29d88830c72 0x1c1431285830ce2 0x27604e80ff110e) (w 0x14ec44182c910cd 0x21fc5128b8c845b 0x6d40cb81d90abe 0x274161822d0582))) (q (q (w 0x1f144b3852d0c5a 0x27629d88830c72 0x2c2a0cbc377072d 0x189433485830b3e) (w 0x281c07f88870e0a 0x14ec44186390f7e 0x12f4288887283b3 0x221c382809b012e)) (q (w 0x8b622c84bb01fe 0x21bc1bbc0b108fd 0x147c116851d0ebe 0x12ec0ec887f14e2) (w 0xec404e80d308b2 0x25403c80770766 0x221c382862b0136 0x281c02d8b2901fe))))) (q (q (q (w 0x18e43de8a490f7e 0x14b40cb853b1106 0x161458c409d80f6 0x1c143128b1e832f) (w 0x220c58c80ff110e 0x21dc28b85330a76 0x14e41d840ff813a 0x2ca404d80950772)) (q (w 0x3fc04e887700b6 0x3fe2528aba813b 0x1efc4e08ad916e5 0x170443b41d98c72) (w 0x1c9443186750ab2 0xecc42f82d50192 0x7641bf838508c2 0x25404587f110fe))) (q (q (w 0x282c4e08a07104e 0x115c1c489b70f7e 0x12ec31c87bd1492 0x26c04b80ff0a22) (w 0x29ec30e41d98166 0x18e43de89b703b2 0x25c28884bb0132 0x8b644580ff0136)) (w 0x2b74286cb2b0c7d 0x2ee4441422d845a 0x116c0ff045a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,7600842271575050961040),(4,85222352937106),(5,1062978720179380399),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,1080970574069645424),(13,1121528812863422633),(18,136905372737720),(19,414364154825424921),(20,210015244574799),(21,11363757330147246841881),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,17716936713),(33,17717067785),(35,92369178460297),(42,15089778950057228369924),(46,136905574113505),(47,1540284404982013977),(48,17114710111),(52,112161730035856),(58,14942214005766452543494),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,486421749064728617),(78,1859729),(79,188022796754963),(81,9372026945722521182249),(84,15975105562108967944211),(86,1269909),(89,15101264017),(90,1099006967375159443),(91,1139544862318100641),(95,31058259120408717588740233947272997401927230734340),(98,140203706294491),(103,10470203538),(104,119309428031637),(108,11437233557518980210713),(114,10256632915856673923090),(117,169328549060628),(118,100066162573463),(119,100066162565266),(121,15829202484018541199385),(127,139103322218641),(129,8080520683831013228691),(139,123875410563966681466545386598760192196612),(141,25569517662),(150,139653010489403),(153,195721459277865),(158,1878069767848624157),(161,136904768422041),(162,851282594758877330),(170,12618833985101403201556),(172,1261038683667218440),(184,12986944728737794744345),(185,7140240110045289796708132981022745),(186,1297054836638056472),(187,1297089471455674396),(193,1008894837821505688),(196,134705879654545),(199,4828308716868506625156920913581586699157471250),(203,66528037658660),(204,16711917713),(211,59152836500852785484785768382091804676),(215,11275640994),(216,11544076450),(217,11544101029),(219,1139544861915701392),(221,188022998654998),(225,136905573720217),(227,10846928735012546469922),(235,819750800968704162),(236,9335133488912391987321),(237,1035927981531660455),(238,1035927981531652258),(255,1144046258022768699),(256,57491281268285738268900803298793144324),(266,186925366124612),(272,1342104578082299938),(273,11585046203638290464813),(278,139104060448913),(281,1400997),(283,1071985919098699949),(289,8892371098750273749128),(290,1080961229026328744),(292,108209781791902498289950756),(293,1697890048626016276),(295,567647814427719473426458640444355564847108),(307,193520556818449),(309,1369121227842879528),(310,1369155862660497452),(317,1080987069898670284),(333,73752813870671884918734994),(387,71335294326897291684176051),(391,169328750395421),(405,1148556456129560732),(433,8120729636),(434,12175256455500821782597),(436,71287113223454948144970405532576284739),(443,8191345281055679766675),(444,70730351792736862132076698),(445,3468258132625054908441),(448,3791291396534267283781766839266723315060883460),(451,13691822274),(455,1468229558850871362),(459,126457663250626),(464,25233924151),(482,8892389116999288537254),(493,136905574113496),(502,128656686538949),(515,871611341558262916287430230048),(519,210029673177167),(520,25636626511),(522,136905574195384),(534,13577312605487772573765),(535,1513262256791076940),(536,1513271052884099148),(546,14832672962),(558,4685909882372679319577),(569,3449191),(571,2810167),(588,285878490688016073626736040033316445072090396727754756),(615,188023401308239),(629,139653010940122),(631,1144037465621381295),(641,3137895),(646,9408979012002385961016),(656,138554573168874),(675,20855335573524494015315972),(715,208915598811181),(726,1085498367651094704),(727,136903694680233),(729,14351864145614343290884),(745,2271904730338006148787891343589382),(785,3538994),(811,1148524568480202803),(833,1612349146650828835),(834,27716444215),(835,14499438098204019703812),(836,572007736318287897),(837,14647012050793696116740),(838,14794586003383372529668),(839,307032101584110996091390001156),(840,15089787958356128956422),(841,229256563884124),(842,197370860912734),(843,25300525111),(844,544757093492065470148466450527),(845,3547433),(846,3449143),(849,3252489),(850,14315015698961427202052),(851,4685968421471253839910),(852,14610163604140780027908),(853,14794640053176776130566),(854,14942204997467551956996),(855,15237235807957752774691),(856,14351918195407746891782),(857,1873557925038317609),(858,14610172612439680614406),(859,3473458),(860,3448882),(861,186925366124549),(862,3506226),(863,3186967),(864,1121530463808970936),(865,1582161660512826952449269436645382),(868,3449113),(869,3514649),(870,3547417),(871,3186971),(872,139104596238397),(873,3969705527226055608408041352943449498923876356),(875,8120655927),(879,3514711),(880,3514715),(881,3252519),(883,3350823),(886,3449129),(887,3481897),(888,544992184458739750),(889,3186987),(892,3547451),(896,3350833),(898,16980353169),(899,3449141),(900,486421748863352873),(902,3547445),(903,1139544862318485724),(905,1724909447299874854),(906,1616823056242982950),(908,3547447),(909,3383611),(910,208915598770253),(912,3383643),(914,59157542594288033768750478376474558468),(916,106663500726277),(917,3416411),(918,3219787),(919,3187015),(921,6308806706),(923,3187019),(924,12618653910390977314841),(926,572015983461122098),(927,3318091),(931,106663500726289),(934,123156108107928),(935,3449173),(937,2793522),(939,7248314418),(941,28253601814),(942,51681006379033),(945,981891382267494490),(946,873800593164091450),(948,6937277398881065955438737225859092),(950,1035934577795940454),(954,279807093454717276362448961568),(955,3514721),(956,927837191354384408),(958,9150512897751291920504),(959,3449189),(960,1585320401323122768),(963,24093073464),(965,1720444884228038750),(966,139104597278907),(968,3383659),(969,3416427),(971,3481963),(974,2515296122368746694291070814126084),(975,1053948976305422442),(976,23958618180),(980,1711436585461702716),(981,170427993702425),(983,4169446102447027535913),(984,60480052191273),(985,1144020968852832382),(986,1116999371088609400),(987,1008912980031717472),(988,1135013769598091388),(989,873798394140835894),(992,25301082203),(993,1387177408666730537),(997,76171182144862937689981130),(998,8781690634857503539346),(1000,563016481123041336),(1001,923340188796805266),(1005,1085497268139327661),(1006,3137905),(1007,4612172440176251256852),(1013,563012079788163113),(1014,616566683710352780396847947901),(1015,67707889552622769098694749),(1017,1541626550355567458638367574507524),(1018,8781713157805590323373),(1020,2194800032385321308686015562851482927395126465505192361988),(1022,9187518994583777738888),(1024,579412764798963876194101248154),(1026,231455721267222),(1028,66524480421913),(1030,72542707243241762295095399),(1032,1612349146651156559),(1034,991287),(1036,1950086128187129875),(1038,1585336894333091920),(1040,1715923141249425482),(1042,1139544861915750544),(1044,72544330885527005354639528),(1045,981884784526180375),(1047,8634112177563251892320),(1049,1071984270166769859),(1051,15975132599651529965590),(1053,12654718666383810674710),(1055,9371954918369550155922),(1057,9372026984762097533151),(1059,131957099831405),(1061,195721459228740),(1063,1004404981955256466),(1065,13355951675504417628234),(1067,1144042956669296749),(1069,13135225823437870047300),(1079,981897980142665818),(1160,8560329688929820631209),(1161,65288746528717261354745992),(1162,1071986469458452675),(1163,3416114),(1164,8120631346),(1165,3121509),(1166,187475122028636),(1167,14462598659850004201478),(1168,1582191371073917402547305542893572),(1169,2089281327771555914135819929124868),(1170,68312389428000567644946627),(1171,1139541013624488080),(1172,12433456811741953523718),(1173,3375225),(1174,2941049),(1175,12483739699),(1176,3383607),(1177,4464575967389347627049),(1178,68311466874590560183525487),(1179,1541626551262151142884897198227460),(1180,1062978719374139562),(1181,1121524964639514644),(1182,419240505051341271379790295143099767242756),(1183,1612350796187099174),(1184,188181697009966716149051817988),(1185,14499483139698522718212),(1186,1582216129875072045039775274549252),(1187,71939757254702510428618896),(1188,563012083009683524),(1189,9335119983614021296272),(1190,1139532216457855120),(1191,1396146674501730326),(1192,3137877),(1193,1099007517198532786),(1194,1400652473219563540),(1195,51683221094468),(1196,1612349146650828841),(1197,23891312681),(1198,11437445227251558137897),(1199,1396146674501828633),(1200,3481957),(1201,136905574195369),(1202,8191345281055680061587),(1203,3481959),(1204,123155503644693),(1205,255039224581488759049312927748),(1206,1135026961388634207),(1207,3088741),(1208,140203907596495),(1209,1387139474911428633),(1210,139104597156043),(1211,8634085152667758051421),(1212,2891897),(1213,131404995477648),(1214,1085496718316355754),(1215,1630365194897940522),(1216,1071985917487964323),(1217,136905574064281),(1218,3383655),(1219,2941237),(1220,3800344561397405089812),(1221,1387177408666730532),(1222,1121530463808970968),(1223,1148547113099509926),(1224,1148550411701772433),(1225,3383346),(1226,16645005437),(1227,186923487027225),(1228,69826371108914),(1229,210562785402905),(1230,196835533447247),(1231,136905573990583),(1232,27649843256),(1233,56629546762262),(1234,1896067126343770137),(1235,8302007711304393064584),(1236,136905574121655),(1237,139104932921527),(1238,6174572580),(1240,1711436584387829820),(1241,4464621033075992297528),(1242,23958855736),(1243,3383679),(1244,3137913),(1245,25301082222),(1246,69827109437496),(1247,572023680713678904),(1248,3416405),(1249,186925366075412),(1250,2924885),(1251,7248314388),(1252,4563697684),(1253,3514709),(1254,25703686200),(1255,139101912670352),(1256,27918278712),(1257,66526628053048),(1258,9187564043772244574344),(1259,136905573728425),(1260,66524480462884),(1261,1085470876638716064),(1262,210015244525659),(1263,23892697156),(1264,25637412991),(1265,2785285),(1266,3416445),(1267,3121529),(1268,563016480049299512),(1269,210015244394575),(1270,9408924972659376513193),(1271,136905574113449),(1272,1724940787072729136),(1273,1008927823371681944),(1274,25301082206),(1275,69827109306424),(1276,69827109331000),(1277,195721459277860),(1278,122604070314040),(1279,3449209),(1280,136905574195416),(1281,6174572594),(1282,68727060791332),(1283,3416421),(1284,572023680512278584),(1285,3416373),(1286,66526762287160),(1287,1008927827197264061),(1288,196825936937063),(1289,187475121897532),(1290,230905965559902),(1291,113260906135696),(1292,1724931989905834016),(1293,69827109437534),(1294,8523817070),(1295,140203236507855),(1296,25636626529),(1297,8781695141208057634985),(1298,1612358493171146790),(1299,1612358493171146822),(1300,207266465562715),(1301,3383355),(1302,3121493),(1303,1715904447135498260),(1304,1139543212781961360),(1305,9335137996364538552496),(1306,2916357),(1307,25703252004),(1308,69826370895908),(1309,3137893),(1310,1720444883556876367),(1311,208915598811228),(1312,1040455772025462950),(1313,1414199006430904346),(1314,208915598811195),(1315,8117553796212875288723),(1316,3383639),(1317,51683221094420),(1318,3449175),(1319,69825901224006),(1320,27717001313),(1321,196271215050849),(1322,140203907703006),(1323,195721459228708),(1324,1139534415615328400),(1325,1607854893543776350),(1326,1071985919501590726),(1327,93703115363040172008677432),(1328,14832050201),(1329,128651249950725),(1330,1585320401323122720),(1331,7748648061243099940566987971158066),(1332,8302007703607811686536),(1333,3448953),(1334,8523817054),(1335,3407993),(1336,13135135742100748836977),(1338,8120729620),(1339,1085497268139327663),(1340,2924665),(1341,210022760964190),(1342,1085498367583994022),(1343,1071984270166999247),(1344,1013431975908999321),(1345,1148550411701575856),(1346,3121202),(1347,208915598630972),(1348,1085495067438309552),(1349,1139544861982810256),(1350,139104597278877),(1351,1139544862318354576),(1352,1135039612953886865),(1353,8892375605649106927791),(1354,1121523313090568337),(1355,8744810656961022754960),(1356,140202632339600),(1357,25636626463),(1358,1085495069048692899),(1359,1121489226686472342),(1360,96767761162297),(1361,11363987070903786962964),(1362,1663173),(1363,208915598762076),(1364,103912238424156),(1365,68727597793372),(1366,68726725247044),(1367,1387141674337452057),(1368,414361955399401497),(1369,3416083),(1370,1891580569482674205),(1371,17113948214),(1374,14351864154961265868804),(1375,1008886039513604204),(1376,68727597834332),(1377,22817767449),(1379,195720653414436),(1380,25233924121),(1381,25234964625),(1382,3416123),(1383,8120655897),(1384,991291),(1385,3088434),(1387,22952861718),(1388,22817570841),(1389,1387141124581466137),(1390,140197464318009),(1391,1085497266528452777),(1392,170428060852246),(1393,195720653922372),(1394,208915598762044),(1395,11275477029),(1396,23891632205),(1397,544967994263281689),(1398,208915598770273),(1399,8892393620597372223599),(1400,1612358492768493606),(1401,210015244632161),(1402,69827377897575),(1403,11438102823721694060594),(1404,1720444884228071521),(1405,1535796199658586172),(1406,28253716516),(1407,1085498367583994054),(1408,1612358492768493638),(1409,972891882009985093),(1410,27649736740),(1411,68727060791364),(1412,70730351788226115544768659),(1414,27985281060),(1415,66527701696548),(1416,1139544861244612796),(1417,8120926276),(1418,8781690634857772146851),(1419,210015244001311),(1420,8121057316),(1421,230905831325793),(1422,1387141674337378324),(1424,17114579055),(1425,8080624266071344644251),(1426,1720444884228071518),(1428,15235383493),(1430,210022760964193),(1431,1148550405862432877),(1432,27717001310),(1433,76473561101653343815221392),(1434,1693493657355624473),(1435,188022797033497),(1436,51683220971545),(1437,66526627954708),(1438,3481969),(1439,23892697124),(1440,25300615190),(1442,23891640361),(1443,8120926233),(1445,1612350796187099206),(1446,3383351),(1447,194072191795292),(1449,572023680713678942),(1450,563016481123303480),(1451,209465488818270),(1452,4686036005156035477596),(1453,210564866080828),(1454,5152326321881675633144491138433198),(1455,563016481458847800),(1456,1711436585461702753),(1457,2892119),(1458,208915598639163),(1459,195720653922345),(1460,1711436585461702748),(1461,193132549993065123368197554182),(1462,60480052510790),(1463,28186763358),(1464,51509674117993261667902216142231486468),(1465,123709621936152),(1466,1535758262950314006),(1467,6174466073),(1468,1544765462205054998),(1469,1603410124768157809),(1470,1720444883959636011),(1471,8781695141208057520291),(1472,8892375605644878651501),(1473,131957302050973),(1474,896286152419237982),(1475,207266465562718),(1476,140203907670238),(1477,140203505017054),(1478,12282110078),(1479,837767947586076827),(1480,1414163272303042586),(1481,1657393389933281360),(1482,28186763374),(1483,7464382347161512546255984665657381),(1484,972885280779018311),(1485,972886380290646085),(1486,188574767890526),(1487,139104932921560),(1488,22885007428),(1489,1099002567986733239),(1490,4612194985665668808784),(1492,1891580570220855355),(1493,23892107372),(1494,16711491737),(1495,572023680512303195),(1496,277323052425806752179342671878),(1497,1720444883825385566),(1498,8560262142083107987609),(1499,1711436585126076507),(1500,139104932954332),(1501,6789163015433339715732),(1502,71939757254721204609564834),(1503,72846562340430664325890192),(1504,139104932954299),(1505,188025011920966),(1506,11363613217159536590877),(1507,210015244525599),(1508,115463853326510728799469615),(1509,208915598680093),(1510,1067481766225600674),(1511,1085497818096042128),(1512,71637525772793750729613466),(1513,7969822195093433688212),(1514,1062978720179642575),(1515,1085497268139319472),(1516,1085495068512084144),(1517,846777896827855001),(1518,1139544862318485692),(1519,25636626523),(1520,69827109281848),(1521,1139544861244612795),(1522,7969822195093433688214),(1523,596759038692807993911825105040),(1524,8781690634857772081315),(1525,8818561578617231671459),(1526,1053942376752324662),(1527,2292152470062705267505270049783812),(1528,1044957723593662600),(1529,9150593986731625611357),(1530,8781713157803979694253),(1531,1396148323836420134),(1532,139653010899039),(1533,100066833408057),(1534,8120655928),(1535,991282),(1536,62129588027433),(1537,2891826),(1538,3137586),(1539,139650460008569),(1540,186923487027220),(1541,1387139474911469593),(1542,8120582185),(1543,8120655913),(1544,27984879671),(1545,22817767501),(1546,22817808461),(1547,136905573728409),(1548,30830375731575960096620548),(1549,479136349937748310581651186882163220021252),(1550,188180185373013794954013704196),(1551,8523595826),(1552,1139544861915709584),(1553,13208440772759499759657),(1554,1387141124581597225),(1555,1585381974309847132),(1556,3137595),(1557,25502392365),(1558,8523595835),(1559,25233924137),(1560,17115392637100354808231985657279463428),(1561,1085498367919390893),(1562,188025011970070),(1563,4665206772184756009858194104090628),(1564,1387175209643384873),(1565,14499577742229806120964),(1566,1085496718383702214),(1567,22817759309),(1568,9335151508811345526928),(1569,4612122919274463846432),(1570,6004182571963399189308905217097736),(1571,7600842276523591581840),(1572,169328750559261),(1573,69826371108923),(1574,22817767453),(1575,22817808413),(1576,1071986469458256035),(1577,136905574113433),(1578,139104597270685),(1579,136901613240344),(1580,1071986469458731178),(1581,2924594),(1582,188026622828641),(1583,614080526323379183558149144696),(1584,66526627954707),(1585,1349327127030576911931252051983235887931637764),(1586,462800137484067055282883919338116237803524),(1587,999920078253867035),(1588,68727597662267),(1589,1333096278779002897),(1590,2809906),(1591,6308642838),(1592,126941897023481972852744242),(1593,7248166953),(1594,8855491120847215517792),(1595,414364154825424916),(1596,30789681315860),(1597,983013855503524924134537846808),(1599,8523620402),(1600,837765199746654375),(1601,118789505999980793698582532),(1602,510089935508051612032952303656),(1603,136905372663992),(1604,136904701575352),(1605,136904701313177),(1606,8389402683),(1607,8389361723),(1608,2940978),(1609,22817767443),(1610,277323052425806751079696826372),(1611,25569517665),(1612,1400688207548842025),(1613,68727597391913),(1614,195721458720809),(1615,3121211),(1616,1085491220020134048),(1617,544966344593186836),(1618,1387139474307440660),(1620,1333096278779019272),(1621,990912328639266975),(1622,552187756521978178479307587730),(1623,1612380484343308391),(1624,1387141673934725145),(1625,1585320401323032607),(1626,1612349146650714147),(1627,4612172460519766851664),(1628,1711436584387567645),(1629,195720653676585),(1630,69827109306409),(1631,237708971168674582282924851204),(1632,210015244656747),(1633,2801671),(1634,162731479343121),(1635,210015244632155),(1636,1297089475482230814),(1637,210015244656687),(1638,202317723713553),(1639,584378731273521082861757259978),(1640,136905372737719),(1641,732894659507017343526448185380),(1642,3416119),(1643,1607854893543809118),(1644,572019282264440900),(1645,231454781825065),(1646,8892389116999288766630),(1647,1711436585125912645),(1648,188022797148227),(1649,1387141674337247251),(1650,102762089178921758734991364),(1651,1053969321632612458),(1652,4612095878432830144537),(1653,3416099),(1654,3448867),(1655,8265069193209423577184),(1656,1607815856988241958),(1657,59380540563497),(1658,115463853326510728799469599),(1659,93700237206985600810762281),(1660,8560325196876743295112),(1661,8892375602351109095560),(1662,2089263990565602016948735816286212),(1663,9187564034978769043592),(1664,23891640365),(1665,963155738054457713162245505030),(1666,1585355586030780507),(1667,16712106137),(1668,8855310942778535420013),(1669,1541633978902386855166546592972804),(1670,170849024859902946555495235588),(1671,170849024859871421358103642116),(1672,6308806711),(1673,28790456345),(1674,6174425113),(1675,136905574064312),(1676,136905573720233),(1677,544997684500004920),(1678,589329282504743889796995547298),(1679,544986136205041689),(1680,873798943896649786),(1681,136903694680243),(1682,136905574121697),(1683,136905574195425),(1684,1085497268139327657),(1685,140203907621071),(1686,66527701696553),(1687,8121057321),(1688,8781713157805590405295),(1689,208915598770235),(1690,123709958095001),(1691,927841590474686518),(1692,1720444884227989583),(1693,22817513501),(1694,22817677389),(1695,136904768757944),(1696,68727597834337),(1697,188022797033503),(1698,1013431976714764473),(1699,8892402629997261234383),(1700,8120631351),(1701,8892393622247847977167),(1702,139104932921528),(1703,188025011920918),(1704,14351864154960192126980),(1705,210015244607591),(1706,4563738649),(1707,549711876443407409131537268882),(1708,8781695141208057569449),(1709,8892402627248079102121),(1710,9335151512112028147856),(1711,9335151512112363692176),(1712,69827109331035),(1713,27984879651),(1714,1067474620406661264),(1715,1531360774919520310),(1716,70125372275003644940845200),(1717,27984699413),(1718,8117553783565672751252),(1719,8707921672961711890595),(1720,1630365194897940554),(1721,1139541013624758416),(1722,1085498367919587497),(1723,8781713157805858996423),(1724,8523817057),(1725,1148540510257782877),(1726,1044953874766069896),(1727,65288783480752204265234568),(1728,1720444884227964975),(1729,9187563995939058671655),(1730,30790016974873),(1731,486421749064605721),(1732,486421748796244009),(1733,17113948218),(1735,139104060465372),(1736,1116972430570430556),(1737,2271830445472208904847625516351492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2194786,get4 s2194786 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2194786 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ca299c9b714f5 0xb54286453988be 0x118429c888310be 0xa8c48b450d8166) (w 0x6242cf81d88547 0x14e4441822d0166 0x3f20c4c50d1116 0x1a1c09c86a10086)) (q (w 0x3ac1c185470352 0x32456184510562 0x1fc4230885f01ae 0x282c4e088270116) (w 0xc2c3e386cb0f7e 0x292422c81890cda 0x3fc28884bb0166 0x220c31e809b012e))) (q (q (w 0x14e444189a10a72 0x3fc16a8b7281ff 0x3fe05985391106 0x259209cc3d308f9) (w 0x26dc20741898892 0x136c22c41d99492 0x89c307422d81b6 0x247c25d8d80881f)) (q (w 0x127c24e89430a22 0x1fc45618597090e 0x209c04d80970116 0x26dc3df89e51382) (w 0x1ef4524822d03b2 0x221c29c88830c72 0x19da045c85f01fe 0x160c30e81d98b6e)))) (q (q (q (w 0x2643df89e50cb2 0x221c56584870136 0x664045887f01fe 0x18f4550865c8a1b) (w 0x1f8c3f089ff13ca 0x121c0cc88830a1a 0x3fc4438099012e 0x27fc22f8aca8333)) (q (w 0x2d12286c0b30fc6 0x157c3df8863140e 0x187c2c1845f1596 0x143433a85b70c3a) (w 0x21fc0cc85110976 0x26c04c80970116 0x35ec561408b8166 0x222c42f80ff110e))) (q (q (w 0x2b0a07fc9c10116 0x25c07f8511090e 0x1efc4e0885f0136 0x14e459a888281ff) (w 0x22c445885f01fe 0x22c23080b28117 0x42405580ce8117 0x25c04a80570216)) (q (w 0x2ce24f865c8157 0x247a07fc6930eb1 0x6440d84199849a 0x1f8a286c1fd03f6) (w 0x1f9433b45398eb6 0x1a4e2c986a48a77 0x163c43f854f1701 0x1d7e0d9819c8eb7))))) (q (q (q (q (w 0x115a3f8c3851625 0x3fe263849501fe 0x170443f855b0c3d 0x209e04d80990b6e) (w 0xc2c4b2cb5b0ced 0x26be04c809706c2 0x261e4b989870a61 0x217c13f81a91b06)) (q (w 0xb9c174886710c6 0x26bc539c2c305ba 0x21cc57a849510fe 0x10524d7c8270116) (w 0x221c319882714e6 0x15840ff4a73935e 0xd84190886b0c9a 0x221c3198099012e))) (q (q (w 0x26be5398673135e 0x6fc13f81a9130d 0xba4433886310be 0x26bc16182dd05ce) (w 0x24c457b4827904e 0x217c13f89730e06 0xb0c16e82e910ce 0x7fc43549878352)) (q (w 0x25c4c383610642 0x27bc43186730132 0x21ae319882710ee 0x21ac2a789870c99) (w 0x21dc31989ef10c6 0x325c32c486b904e 0x21ac443875b092a 0x22c439882710ee)))) (q (q (q (w 0x209e13f87aa8eb7 0x2b2a435ca070a49 0x2884439475b8eb6 0x1d6c3de89b70116) (w 0x10ac2e289b28eb7 0x261e2e8867690ef 0xee24d7c5dd14f9 0x2dec2928a7386fe)) (q (w 0x116c2c28759140e 0x15242f3838910f6 0x26c04a85550a8a 0x1d6c44589af10fe) (w 0x2c0c68d4a7d813a 0x15342f3887b14e2 0x1ef45038a4915ae 0x29f444186410f7e))) (q (q (w 0x26bc43f809b012a 0x222c163809d036a 0x2e324d7c0dd0eb6 0x26bc4338a7d8eb6) (w 0x2a860c38526935f 0x2ae6381893117ed 0x160c2ee85510c35 0x2645b3852710fe)) (q (w 0x6a43ad888b0136 0x35f24dac2d1136a 0x25402d85551276 0x29c4539493b8136) (w 0x16143df8a070a4a 0x15644c8887f0c7a 0x220c16a89b510c6 0x26c04a887b1276)))))) (q (q (q (q (q (w 0x21ee064875b1116 0xe4423383870771 0x26c04a805b0a86 0x63a02dc08b013a) (w 0xa14134844f092e 0x7941c182270502 0x32ec29482b112e6 0x281c4e08a0b0dde)) (q (w 0x18f43df87c50f92 0x1544431887f0352 0x18dc16a805b0ab2 0x22c43989af01e2) (w 0x21ec2f385650192 0x115a02dc75b1116 0xab43818a4900c2 0x9fc55b40618192))) (q (q (w 0xe2416881a900c2 0x16c44185550a86 0x222c43d85e7013a 0x11dc56b40618eb6) (w 0xb1c06e827f0576 0x1844318a9510ce 0x16c44185550a86 0x222c04e887b0bce)) (q (w 0x1a6202dc9af0eb6 0xe5c22b837506e6 0x21cc03c807700f6 0x292438283890116) (w 0x18602d86390f7a 0x1c142c18a5f0cdd 0x1efc505875b1116 0x27631c87bd1262)))) (q (q (q (w 0x14941bf84670761 0x3c404d8095013a 0x18604580610c6e 0x18204ec70104d5) (w 0x1863ad888b15ba 0x63e19c82c710cd 0x7c400b83970765 0x25403c807b03ba)) (q (w 0x16e1bf805b0136 0x26404a856103ed 0x7c4170805a83e3 0x218c0cf805b93ae) (w 0x160c5a285270a4a 0x18444186330cd2 0x16c43140618e0a 0x14944fd819f168a))) (q (q (w 0x16e03088870b1e 0x16c0f8cd411105 0x184443808b10e6 0xdd62b083b880b7) (w 0x364434cc56115cd 0x27ec04d80950772 0x163c24a852506fe 0x22c4398061110e)) (q (w 0x22c0f888728e03 0x218a0f8c061110e 0x191c34c81fd168a 0x26404a870103e2) (w 0x221c4fd819f0b1e 0x2afa02dc05b00c2 0x222c4418b2f0116 0x7c602d887f0eb6))))) (q (q (q (q (w 0x26430f85d71521 0x156c3ad888b0136 0x16c43f888703e2 0xb9c4eb405b80c2) (w 0x24bc384886300c3 0xc2c2c183210672 0x18cc334866d031e 0x220c3ad888b0e0a)) (q (w 0x16c4b087c50c72 0x63e2c78cf28137 0x222c2c78b2f10fd 0x294c02d41f18eb6) (w 0x221c0f8808b10e6 0x11241bb405b8136 0x12ec4378a7d01de 0x1ef452484590376))) (q (q (w 0x25c5dd80d30c82 0x21cc382805b10be 0x1e403b8add0116 0x1de3ad888b00f6) (w 0x77403dc013019d 0x67c0fe81f30ab2 0x18ec3df8a0b055a 0x25402b886704fe)) (q (w 0x29f405d80790132 0x1d6c4458add00ee 0x1de02d885f05ca 0x27641858b3f0cdd) (w 0x1efc5038a7d10ce 0x1dc43181a90c82 0x1d6c445870515ba 0x1f0c6c540779106)))) (q (q (q (w 0x1e6505875b1116 0x16402b832b06c1 0x274202bc099012e 0x15c172886300f2) (w 0x2b74443805b10be 0x220c03b875b1116 0x16650883b080af 0x217c17484650155)) (q (w 0x275a02bc05700b6 0x20dc3c7405b85d6 0x28f203cc27f00ef 0xb1c155408b8996) (w 0xc443ef40958192 0x1f5407987d8812f 0x130424584f68133 0x2ae26284568137))) (q (q (w 0x243a079c6cd0ea9 0x3c62341f1986a 0xcae02b8a1685d7 0xdde46286331185) (w 0x34008800f0f99 0x2c4004464780ae 0x1a6653f86468013 0x3c00680110ed9)) (q (w 0xdfc1d7470180ae 0x1d6e28b8ce68e0b 0x35ba3c7c2591901 0x146c5f447c98a3e) (w 0x20de2f08d5a8fbf 0x306242fc4251779 0x203c61b436786ce 0x219e0478b6a90c7))))))) (q (q (q (q (q (q (w 0x33a21bdc2c706f5 0xcc61848738502 0x21fe339812c90f7 0x151a441c03519f9) (w 0x843f945478042 0x28e33980a28fe7 0x12d2133c2671835 0x17da258c4b100ca)) (q (w 0x340225ac5f5010e 0x9fc1bd45f58b1a 0x7fe33981fe86f7 0x299a051c1df0145) (w 0x15c17545f7850e 0x7ea443c26105d7 0x1140fe488b808a 0x26460d48ab09277))) (q (q (w 0xe1a4d7c16912f5 0x26d61da83b707e6 0x3c008800d0f71 0x25544af49d180ae) (w 0x113c243876892ab 0x1c5c4e086cb0dbe 0x324163895f0e22 0x22ca3b4c27f01ba)) (q (w 0x144a4ebcb67175a 0xce44624a118302 0x297e5d6889e942f 0x258441389d7113d) (w 0x9fc31186b70e32 0x299e13185f893af 0x18dc19c89d706ed 0x275e31989071202)))) (q (q (q (w 0x209c1628a5f1165 0x221442a881f16e2 0x1d8438c8a5f84fe 0x6a46698b4494e3) (w 0x2eb429888b3058a 0x2cdc22c889f12d6 0x2584377896714e2 0x1adc25d8885103e)) (q (w 0x12ec688838d0716 0xcf44e84a7184fe 0x1a0413185ed14e7 0x1a02538ca7114fb) (w 0x18cc5384a7f8bda 0x23e448389d7142e 0x1c645b849d78c66 0x1ccc311838d0716))) (q (q (w 0x1c641c58a5e94e3 0x274420086231a22 0x9fc25d816d0676 0x98c2f18a7294bf) (w 0xce41bb8a5f0d02 0x23e44eb86330c6e 0x32445a549d78c66 0x51c1fc84b894bf)) (q (w 0x2a46552848508fa 0x2a5620983eb04f5 0x11f40a383f50971 0x236255bca95090a) (w 0x1a55dc495091e 0x2342003c057001a 0x18c25c4abf8b1e 0x11f40a38128958b))))) (q (q (q (q (w 0x2b563138acb890a 0x229256bc7c31145 0x63c45b4add8352 0x2b9e46888a5119a) (w 0xf5a57bca850cb1 0xd542894b0387de 0xedc1b584449617 0xba4173804719fe)) (q (w 0x110c22f8c870a16 0xcaa58fc0570ab6 0x18942a285430842 0x2d5c5534b2782da) (w 0x142a597c5b71657 0x57428846438c86 0x2cfe1438b78966b 0x18642148583196d))) (q (q (w 0x166c64a4b438c3e 0x20741c2813b071a 0x113c22b86590cba 0x29344f28777089a) (w 0x1f8c3f087e70e9e 0x19ba5a4c495098e 0x9dc2208a59139e 0x2d4602b86190c2e)) (q (w 0x15c3308c3314b1 0x2dae13b836096af 0x11fa5b8c27917b1 0x157c4454b7382ca) (w 0x2de6108857a9117 0x2dee31481210611 0x2a25b9c16d16e5 0x250c34380c1021e)))) (q (q (q (w 0x129c08e847e8153 0x30602b83cb00d2 0x43e20d837307a9 0x250a00dc2e70035) (w 0x196448f8d3d045e 0x174427b8ab50cba 0x2bcc24a8bc70052 0x2e063f18773098e)) (q (w 0x147c5c6c25b0431 0x1d925d3c5790afa 0x15c007800d0022 0x15e412e8218977b) (w 0x1a545124be98afe 0x140c2984c198b82 0x33c4294467b8cf6 0x306e16281bf0352))) (q (q (w 0xb042a489af0a89 0x4464249af80ae 0xf2c2404c3180ae 0xc8c17e8069129a) (w 0x15ea61bc057064a 0x11a623c057124e 0x15541d983af08ca 0x12545534c7d80ae)) (q (w 0x22ec0df88e69903 0x139c274877c990b 0x4462f477d80ae 0x8ec0d84c5f80ae) (w 0x3c01e854a994f 0x15c175800d0022 0x334e1c9854a996f 0xaa2673c5510bbe)))))) (q (q (q (q (q (w 0x33a60d58527045e 0x249a4a5c0571295 0x15c4a3492780ae 0x1a602b8068928f) (w 0x11a4bdc05712f5 0x15c4a6404780ae 0x2a3e02b8a8e929b 0x2a624e7c057139d)) (q (w 0x15c5184a9980ae 0x2a5e02b8a969463 0x29625e7c057179d 0x15c0084a5980ae) (w 0x3602b800c8023 0x2efa007c057001d 0x15c5f34bbf80ae 0x308602b8c2097cf))) (q (q (w 0x6da545c0571515 0x15c59941b780ae 0x310602b8c409667 0x3572412c0571049) (w 0x15c6af4cf180ae 0x33fe02b8d6899fb 0x35ca69ec0571ac9 0x10442e9405780ae)) (q (w 0xc8c03445d38cee 0xc740344325864a 0xcec0074d5b863e 0x84e109800e9abb) (w 0x1a562e4869515e1 0x1a2578c6330c61 0x11fc23e81210796 0x35962448b3a9abf)))) (q (q (q (w 0x18e26b4c1cf0581 0x17346814b419682 0x15e40cd82189a07 0x6ac347419b8afa) (w 0xdec24a84970926 0x302249cb3912e6 0x75434c40c189c2 0x1a7c02141d58a8a)) (q (w 0x177c2f080069adf 0x17ac2f480069ae7 0x3400887b29af7 0x360e12a861c9afb) (w 0x26ba6c5c9cf0cdd 0x36360e782d90aa6 0x15226c8c2d91ad1 0x17c46694d95910e))) (q (q (w 0x24462ac891099a7 0x365e1a383490021 0x4626ccc3110f51 0x97c0eb46cf8d9e) (w 0x45e08881169b37 0x2a026cec28f1325 0x154c0fd4a818886 0x3c6be4d9f84f2)) (q (w 0x4e622381389afb 0x3ba3c3c7870a61 0x2efa058c1630162 0xada0b1c0690796) (w 0xb0469b4bbf9246 0x1db26d0c2c30592 0x24d42e085bb0eb6 0xfcc1cc84268edb))))) (q (q (q (q (w 0xbf43384935870e 0x368e23e84810c4e 0x368e6d183c7070d 0x23b26d2c4951291) (w 0x216a68dc8e91a36 0x1d444db89610cf2 0x33644804da78e96 0x18d26d4c907121e)) (q (w 0x146c14b86310cde 0x36b65a486789b57 0x23dc4868b8111d9 0x18e440d88511102) (w 0x25843bf87c50fae 0x36be4238da70a4a 0x19bc25d8da90976 0x120c26e82fd1b56))) (q (q (w 0x1d7a6d5c7c908fa 0xc1425a85590a7a 0x1f2414b8481126a 0xe1c0338dab0c56) (w 0xdfc1998aa5002e 0x22ec1628d1a8a7b 0x113424a88a911d6 0x15642a681d31b4e)) (q (w 0x19c268dcda91b5e 0x109468d8daf8642 0x189c29e84bb09ba 0x1f241cc8dab0c56) (w 0x14f6199837f154a 0x18e447f8cc11219 0x1dec4b089b70f8a 0x19e451d85249a37)))) (q (q (q (w 0x36c626388ec9b57 0x36ce3e484b5084d 0x23ac6dac4951625 0x36944764db7920a) (w 0x8544784db991fe 0x19dc510882e9b77 0x1ef44e089b71b76 0x36dc6dc86390f7e)) (q (w 0x18e44dc8af89b6f 0x243c485890111de 0x76a4dccdb7120e 0x36de0ce81db865a) (w 0x211c6d38dab1b75 0x28ec57c4da78976 0x23bc2c285251b73 0x36f6483890f1202))) (q (q (w 0x36cc26e8da71782 0xfcc3e483990aaa 0x5c1bf8387154a 0x18c229ec53d0666) (w 0x131c4754da78a36 0x63c4634db39212 0x239a6dfc8b511f6 0x131c4774dc1898e)) (q (w 0x9fc60d4dc3921e 0x306e47c88b3118a 0x243445a88571a5d 0x239c6bc88f69b8b) (w 0x18e442588fe9b8f 0x19e43f1877f13fe 0x19c41968c1b1b8a 0x22d40d483629b93)))))))) (q (q (q (q (q (q (q (w 0xd8c4864dcb921a 0x18940ed875e9b9b 0xbf425d84e71b92 0x21c241847d060a) (w 0x24d20edc7c9052e 0x243a3afc4e70bc6 0x14c46e34dc59b8a 0x6d46e2853b12ce)) (q (w 0x373229dc297033a 0x142c29d819f1472 0x120449a83050b6e 0x18ac3e483a91b46) (w 0xfcc2a8855f03b6 0x1d7c1bf838700ce 0xfce00b853d154a 0x372414b82fb1b6d))) (q (q (w 0xfcc0d984bb010e 0x76c31586270ebe 0x19c3e485510abe 0x5c1bf8387154a) (w 0x36d447841db8a7a 0x76a1f9c90d121e 0x216a0edc53d0ab6 0x2434487863912de)) (q (w 0x354c51d884a8a77 0x14f647f88f71216 0x24d647f884b1215 0x22b251cca6d0a79) (w 0x28ee294884b0352 0x58c5478a3907e5 0x1374212862b0c4e 0x1d7c24084830976)))) (q (q (q (w 0x194552837f0aa2 0x12021f9c38700ce 0x19a44dc475f89ce 0x18ac3138ba7162a) (w 0x120424184dd084a 0xe64033837f07e6 0x194094875f0696 0x2a940098017070e)) (q (w 0xfce0ed8087010a 0xfcc2418627133d 0xea4094875f0696 0x4c1c38aa500ca) (w 0x76c0438085002e 0xfce64288a883b7 0x290a4dccae31201 0x211c2924a398502))) (q (q (w 0x26e64dc89069487 0x4b446a4a439486 0x321657a88d0962b 0x368e09688d7119a) (w 0x18bc0ce4b15962a 0xcac094825b0906 0x12026dac013001e 0x36d46dbc16d02ca)) (q (w 0x19e431d890c9b6b 0x1dec4b089b70f8a 0xd8c29e890c9b8f 0x3726334853d833e) (w 0x6ca51bca370cf1 0x189c3ef8dc90ac2 0x98c2bc8d5d0906 0x19c009800f0252))))) (q (q (q (q (w 0x2a946db80651b6a 0xe6400b837f070e 0x96c2bd439983b6 0x32b423e4d5d84c6) (w 0x18ac1c38aa500ca 0xe6600b80130732 0x6fc3bd8985127d 0x240c48488c710b6)) (q (w 0x32b645a890f11f6 0x4946dac32f001d 0xbf42414dc98902 0x24042c289069b9f) (w 0x1dfc5214dd1908e 0x290e65686790fc6 0x5b46da4dd38976 0xe640ed8aa51b92))) (q (q (w 0xe6651b8dcc83b7 0x243a51bc3351959 0x14f40f9485b90b6 0x372657a89049b6b) (w 0x14526e6c8470cb5 0x112403f4dd586aa 0xe9c30e4dd7888e 0x1eba6ecc25504c6)) (q (w 0x36ac6e24ddb850e 0xdfc6d4884706fe 0x36d42b14dab8ab2 0xdfc2788dd51b56) (w 0x95412f8087074e 0x20c1d583a90976 0x15542b08a428757 0xcec19a83ab1487)))) (q (q (q (w 0x11f425d837f1bb2 0xeae55281db1bae 0x36ae4818ae31211 0x241253cc90d14f2) (w 0x18e46dac8ff15c6 0x19e43f1877f13fe 0xd4428a4dd994f2 0xeac19d84f10cde)) (q (w 0x20c6eb847d0752 0xe9c55281db010e 0x242c64088ec8757 0x27fc4f2863911fe) (w 0x14ec33c87e30fc2 0xe1a29dc4bb09ba 0x1f4e008800d0fa6 0x1e7c24a87a11095))) (q (q (w 0x344e884df19de 0x375e3af84810022 0x377622384490101 0x375a6efc4e708fa) (w 0x2a946ef837f0fa6 0xea46ea82c09baf 0x112401c883f0076 0x120c240862f088e)) (q (w 0x36f241fc3a7154a 0x156c2aa85611b46 0x377423e84dd0a76 0x375c1a5883f0fa6) (w 0x368e5528db706fe 0x1f4c24186270cd1 0x37565528db71bbe 0x375e30e834f0cdd)))))) (q (q (q (q (q (w 0x10946eb8bb91bb1 0x1f4c6ee847d0976 0x368c6ea834b107e 0xe9c0ed837f0756) (w 0x24d241fcaa51b6e 0x19e43f189ff0c76 0x24fa42dcdc710b6 0x30c43808935837e)) (q (w 0x156c2aa85610032 0x26143e2863918be 0x1624292877b12c2 0x4400689d10f3e) (w 0xdfc1a08ddf1a6e 0x212a6d1caa51b6e 0x1ed43cf863912de 0x62423e84470f72))) (q (q (w 0x624b7caa506fe 0x44006879f19b2 0x336625d853b1afa 0x216c2af82cd1861) (w 0x14ec0068c5f1a6e 0x25be1bf896f0976 0x1e7c00c8d1b15c5 0x33640c4847d088e)) (q (w 0x36dc1bf832d12de 0x156c4b7cda3154a 0x33660ed883f0756 0x111c3dc87ed0f65) (w 0x1fb6552818908fa 0x290a68dc00d0031 0x3472521c4bb06fe 0xcb45214d1d8aae)))) (q (q (q (w 0x368c4b78cd90fda 0xeae1d5883f03b6 0x19a433786271b9d 0xeae552883f0756) (w 0xe623f6c09711a1 0xb244634399833e 0xfb41b68080907f 0xa046028d5292df)) (q (w 0x290e46988ff11ee 0x2422602cb371121 0x234266cc9030b0e 0x24226d1c8cf0b0e) (w 0x22ca6ccc9031b32 0x23544878dc78146 0x371e6e388d49b9f 0x234c48680a31161))) (q (q (w 0x375e2fd86469bab 0x366646b8d99121d 0x233445287af11a1 0x24bc0ff88cf116e) (w 0x23ec6ed88c69bbf 0x235c4818909116a 0x23e461188b29bb7 0x291a6f0c901118a)) (q (w 0x25bc23e4a478892 0x29b43d9496f8312 0x2fd45d34de38f6a 0x19c5f44de584c6) (w 0x4424183870c56 0x2e9a3e9caa50fa6 0x217c2128b2900ce 0x37943e98ddd08fa))))) (q (q (q (q (w 0x23da3e9caa51b6e 0x2fa6486890b1b92 0x235c31d82810495 0xeac0ed87d28497) (w 0x18ac182857e8fa7 0x1fa6e4c47d0902 0x120a6f3c263122a 0x15e42be862b060a)) (q (w 0x156c2aa85fc9bd3 0x12ec0408de31bd7 0x37a433f84250022 0x36dc5238dc91bce) (w 0x1f4c1d581db154a 0xeae6df890883b7 0x1f4e0a381650251 0x281c4f286591371))) (q (q (w 0x139c19d80109b7f 0x1f4c223848502da 0x2c4c4854dc9802a 0x144c1aa864e9bc7) (w 0x379e6e88aac86ab 0x1f4c6f4c4470909 0x76c5528445002a 0x196408d8a789bdb)) (q (w 0x12ec243861d1ba2 0xd8a53cc25504c6 0x22cc34a885b03c6 0x36a42a8855f11f2) (w 0x29e4480890f1216 0x296c47c41e38976 0x28dc6f389071372 0x78c2ad85610aaa)))) (q (q (q (w 0x36f242dc4bb090e 0x14ec26e855b1bce 0x37b40b6885b0022 0x2a94243837f1b92) (w 0x216e0ed8445074e 0x26b214dc6650535 0x95414d8241033e 0x139c0088d9704b6)) (q (w 0x111c00b8015090e 0x90214dc16d129a 0x95412d89cf0732 0x37621ccc94d0976) (w 0xe6400884251866 0xa6c0b684bb129a 0x21c4cf834a8733 0xa6c1cc863309e2))) (q (q (w 0x216c252848502da 0x5422383a90fa6 0x2a941d384451652 0xa6e0ed83f906fe) (w 0x2140b283ed0909 0xfb63e984848733 0xd2a332cdd11b7d 0x98c6c1485b810e)) (q (w 0x296e2638b58946f 0x2ca400b885f0021 0x37940b683f9088a 0xa6c0ed8ded08ea) (w 0x11d621280108537 0x217e46187691139 0x216a53cc0dd1121 0x19dc486485b810a))))))) (q (q (q (q (q (q (w 0x1f3c4ff89b70c72 0xa044044aa58faa 0x197446a890b113e 0xa043a94aa5954a) (w 0x2d946d1865896b3 0x368e25380689b2f 0xfb26d4c12d11ad 0x24ca1f6c01507a6)) (q (w 0x111c1f64933859a 0x15fc1e885fc87db 0x36f66ae82110af6 0xe626dfc44503b5) (w 0x178c213439982da 0xd0c1a2801109ce 0x14ec0f180109b93 0x176400841e382da))) (q (q (w 0x5b40f18d5d122a 0x37240ed837106fe 0x36fc1b6836b074e 0x109c00841e38536) (w 0x14ee1208a370c22 0xbf403489390a7a 0x12142538125060a 0x111c1bf81e31522)) (q (w 0xdb41b583a71b92 0xfe42a8829b1b7e 0xc1429d41e383b6 0x4421281af090a) (w 0x5c1cc832f1866 0x36fc1b5836d088e 0x2534191855f074e 0x6be0f1829b03b6)))) (q (q (q (w 0x6bc29dc2110afd 0xa6c0ed81e3129a 0x6be6df837106da 0x78e3d08b131b69) (w 0x76c0d7848706fe 0x12140b68474835f 0x15fc6ae8915060a 0xc161b8836d088e)) (q (w 0x6be14d8dbf035e 0x374c19f82911001 0x1a4090814d090a 0x1e246f04291929a) (w 0x32b46e88aad0cca 0x4426e842688eb 0x2e8c5e084748a7b 0x18462238333090e))) (q (q (w 0x12e429e833f08e9 0xa4403186110c66 0x15842aa8333096a 0x121c1bf83a70ab6) (w 0x5c0d781db07f2 0xe641b8836b06da 0xa6c6df8305088e 0x23d42e488fc835f)) (q (w 0x17042dd88f283b7 0x18e446941db83b6 0xa6e00681288523 0x360a182c5e51b05) (w 0xb3448c433f8bc2 0x314403e436b850e 0x47608e812300d2 0xdb628f820f0afd))))) (q (q (q (q (w 0x84e28f82130af5 0x23021b8c17b1941 0x2d94468439995ea 0x20c2fe811c874f) (w 0x11d60d6819c823b 0x86225acad9113d 0x35f210cc57d010e 0x2744380800f101a)) (q (w 0xb54447453d801a 0x9742bf46118592 0x125447346658af2 0x200660288b68f43) (w 0x20364638b371141 0x1f3632387df0f99 0x29d23efc2871185 0xa1c39949158192))) (q (q (w 0x2ab656c8894946f 0x225a602cb371131 0x137423e4cad966e 0x47423f4d8387a2) (w 0x333a08ecd8309c2 0x2cd42404ccf87a2 0x36c44864b3589c2 0x235424a88ca9b07)) (q (w 0x36fe0ff88ce9b6b 0x18226e4c1ff11a1 0x32446114dd38b0e 0x120c6558b8e9923) (w 0x1e8447c4b8f8c5e 0x241c24a88ea8f43 0x19946678b5c9bb3 0x19dc162871296bb)))) (q (q (q (w 0x2314389c1bf0b82 0x24bc47c89071166 0x37840ff8ae69bc3 0x20403e853c9bc3) (w 0x86405a4de580fe 0x210c42784f10026 0x86623e84831956 0x17f2277c08709dd)) (q (w 0x29d2421c5790cca 0x261c4a2484f8176 0x20403e8dd69bcf 0x9fc6004dd780fe) (w 0x37be0d488b29bdb 0x37c621084250a99 0x27c659285bb13e1 0x19d2592c3210cdd))) (q (q (w 0xbfc2bf4df383b6 0xdec44c42ff8906 0x2ce444d4df5917e 0x14926fbcdd91182) (w 0x161447f890519ae 0x226a66bc8ff120a 0x23a26fcc8c106f6 0x125445d4dfb892a)) (q (w 0x137427080109bfb 0x38064e9890c9bff 0x22c2545c6331515 0x494242495b92b6) (w 0x23fa701c4470022 0x2b12580c8f71602 0x6e43574ac580ce 0x6860d081b98506)))))) (q (q (q (q (q (w 0x9b635886fb04d9 0x34c2357c4a31b45 0x3462f4d318bb6 0x14441d6850e98bf) (w 0x17f2702c6af1b47 0x6741e8857b04c2 0x210a2fec7c9042e 0xf4c1be85790846)) (q (w 0x40a703c44706fb 0x178c30e41038532 0xc0c1e684849c13 0x383627389709c17) (w 0xc22707c1db0ced 0x357c240862f0aee 0xc4414082f48c5f 0x39e07380389c23))) (q (q (w 0x384e04284e106f1 0x385646685c9119d 0x2b9270bc1a914ad 0x281c4f28a570546) (w 0x354a70cca6f15cb 0x8240dc4e1b8fc2 0x1ab435486f70d16 0xb4c24a8bcb18c2)) (q (w 0xa1409e89368373 0x28ec1c189190506 0x166c2cc87bf140e 0xb4c69781a90c76) (w 0x21e44248813115a 0x26dc6a9413d9c32 0xb4c104c63b0f7a 0x4f447c89011166)))) (q (q (q (w 0x1bde2e48a1c827b 0x329249bc2d31379 0x133436983810196 0x282c4e08a070352) (w 0x1734169863b0f7e 0xd7428843818b96 0x1294221861d0cde 0x21d425d838111ce)) (q (w 0x19e42db880f108a 0x18ec3de89b7126e 0x34bc16985830b1a 0xe0609e86f71156) (w 0x13c67482850ff1 0xb4c35887990b3a 0x329455e82ac8da7 0x1e643cd86ad0196))) (q (q (w 0x233a2cec2d30b3a 0x87c61c894d164a 0x14a41f383830b3a 0x18ec3df8a071416) (w 0x34bc0d482d30b06 0x21e44248813115a 0x180409e86550702 0xe060c08a80827b)) (q (w 0x1bde1c285990a49 0x250c24f8d3b0cb9 0x6ba3ccc4db123e 0x13fa3cdc37f13be) (w 0x1d2448f8431162e 0x2ca4efc0551286 0xf2c1ff40b38632 0x11f41e589ce9477))))) (q (q (q (q (w 0x1294387866f0c4e 0x25346af4abd8b3e 0x30e61698cc49797 0x28d44f289c10f31) (w 0x327420886f7130e 0x1ef44db87bf140e 0xd401985349c33 0x1f144b38e191c3b)) (q (w 0xe0c26d86d29c33 0x92429485cf07ce 0x37bc16989371a5e 0x15943008c391c32) (w 0x281c51a86ef1416 0x1f144b38e1d0f7e 0x166466f85248da7 0xffa61cc9e5140e))) (q (q (w 0x337e2d083cb0946 0x381270cc21100d1 0x30ca702c06902fe 0x387e2218e050b46) (w 0x378c1f4c3e90a49 0x17442984de3870a 0x4f20dec1bd1c43 0x1402369c6390da6)) (q (w 0x1d0c09b8e238862 0x125435884990cba 0x387a24cc4cb099a 0x26dc3cd8cdf03b2) (w 0x12ec3df87bd140e 0x389e31c8e258886 0x12644a1874302e5 0x261c2cd891f0d62)))) (q (q (q (w 0x30e44db877715da 0x1efc3de87c713ca 0x132c2668639092a 0x21844598e271152) (w 0x180436987fb1062 0x12745894173827a 0x6bc66f4499870a 0x148c58944cb8b42)) (q (w 0x18e47128dc08da7 0x2de20b9c13d02e6 0x232c49b8bcb0b6e 0x2a3c3128627025a) (w 0x12ec55e859f098e 0x24dc26388a8926f 0x4f40b984bb157a 0x166c4ef413d94da))) (q (q (w 0x1ddc5768987147a 0x2ad44f28c39136e 0x1efc3de87c713fe 0x12a41ff41738c72) (w 0x24de2cf83cb087e 0x13ec27b821f1b25 0x2af6243894d089e 0x2de62e784050a5d)) (q (w 0x2af25e5c00d1861 0x2c4c27b83e116f2 0x259c3df89c1090e 0x18e43e387770f8a) (w 0x166452986f6957b 0xcbc1988c5e96f3 0x32742cd8a5299bf 0x247c218817094a7))))))))) (q (q (q (q (q (q (q (q (w 0x173c1c6852e82e3 0x250c3a481708863 0x121c552417180aa 0x5ec1888da31502) (w 0x176c66f8c5f11a6 0x132c70f85b70bb2 0x360c25d890b0886 0xa140598d0a8997)) (q (w 0x33b435c89e512b6 0x206c3f187e10efe 0x327437b888110a2 0x22c433c87e30efe) (w 0x132e09e84cb1216 0x2b9447f8e1b11ed 0x4f4265890b11fe 0x21fc66f88d28997))) (q (q (w 0x18943378d4b094a 0x24dc09e8a8f139e 0x360a49bc4cb035e 0x132c190866f094a) (w 0xcb4461495b827a 0x256c34a81bf154b 0x23dc49b88ff1162 0x4f449b8a43027a)) (q (w 0x256e1888d86926f 0x33c4090862708fd 0x167c09e84bb1486 0x24dc2d5894d1462) (w 0x1dfc5a24a438996 0x290c33a87e315cb 0x132c2cf88ff0b92 0x23dc45889370b06)))) (q (q (q (w 0x11e429d413d827a 0x48424244cb8c56 0x352c6988e028a77 0x1eda49bc51d07a6) (w 0xf2c3e44a43892a 0x342e0c0836099db 0x83c1204d8785ca 0x2d94465420f835a)) (q (w 0x3c2ed82128483 0x1ed2109c51f1a96 0x364e1088103041e 0x246e2fa891b1855) (w 0x114209ec55f0279 0x8ac32d4e03854e 0x140270dc59b1632 0x232a70fc093011e))) (q (q (w 0x167c6c54e258502 0xa9c53a4e278796 0x2f3c2ed8bf49c53 0x38ae0088cee97eb) (w 0x38b62d583270cdd 0xbfc33283290535 0x389c33784831956 0x189c312859f1a96)) (q (w 0x1c4415b42ff951e 0x389e4e28b448ccb 0x2c8e23e8b230901 0x1eca648c27f1921) (w 0x84449b8c510206 0x38be14b830898a3 0x40c6be87b3024a 0x84449b85d90bb6))))) (q (q (q (q (w 0x129c3578bcf18a2 0x314642b8aaa926f 0x5940908bcf0425 0x1ecc10b82970612) (w 0x16ca109c1890272 0xe0c48b828f051a 0x243c49b8c509c63 0x9240dc4937890e)) (q (w 0x22d46e581a90706 0x208c4448c2b0abe 0x259c37787bd10b2 0x2a9c50386f70f8a) (w 0x243431c87bf13ca 0x6e4196883e8373 0x23ec486893711e2 0x121c09e82ef121e))) (q (q (w 0x4f4487890d1552 0x157c6e24249890e 0x1ecc2d08cec926f 0x62410981391ab6) (w 0x84e09e8249126e 0x358c124cd9d0b65 0x216436983630706 0xc4c35286590f7a)) (q (w 0x281c37b88231112 0x18e43df89e51972 0x279432e88f1121a 0x31a2189c6390f7e) (w 0x235c487890d090e 0xda2369c13d0426 0x1cdc71885b31096 0x281c37b849f0d4a)))) (q (q (q (w 0xda648b828d051e 0xe0c06382490d49 0xa341b48e01089e 0x259c52486f7193a) (w 0x1f1c50389c1122e 0x18fc3df87c50f7a 0x368c0c088a105ae 0x21644118889116a)) (q (w 0x11a42af88fb121a 0x4f410988d7121e 0x125418940c78da6 0x243406388f10493) (w 0x4f410988d7121e 0x1efc66a88c6818f 0x167410281a08427 0xcb446b8c25127a))) (q (q (w 0x14a41c283830426 0x1ef45038a0b168a 0x6a4169863f0f7e 0x208c4448601116a) (w 0x195447d81a190b2 0x157c09e890d018e 0x215c2ed861c818f 0x22d2109c2730b06)) (q (w 0x110c6be82131a5e 0x31c48684dd09c2 0x6e216bc13d121e 0x23ec486849505a6) (w 0xb5c47882ef027a 0x6e609e88b5121e 0xe0c32f8315034d 0x1bdc292828f06d2)))))) (q (q (q (q (q (w 0x245c4b38a49193a 0x1ef43e38a0713ca 0x231a0d3c7bf0f8a 0x18fa16bc2cd066a) (w 0x208c4448469034e 0x84c16b88fb10b2 0x137427084431afa 0x235c124890c834f)) (q (w 0x6e446b81a711e2 0x243c063890d116a 0x2432063c55f027a 0x195409e88fb0342) (w 0x142a063c55f018e 0x2b0209ec4a3087a 0x68647a88f90f42 0x21f42e78e1b0f31))) (q (q (w 0x69e57a884d102e 0x26ea0dcc2c915c1 0x30e44db8987034e 0x1efc3de89c113ca) (w 0x2fa431c80c717d2 0x31c5f48a6d018e 0x84e3b584a0834f 0x17044dd424980aa)) (q (w 0x31c0d3890705af 0x69e0638be90c72 0x103a189c5c1170d 0x270424c8799085e) (w 0x19dc2e386b10e86 0x26dc3df89e50cb6 0x163c3e28b3d0f7a 0x21d442284db101e)))) (q (q (q (w 0x23d4279863909b2 0x2fa40d38a6d11f2 0x2bd447541a7818e 0x23ac6d98172862b) (w 0x205c426890711ea 0x2bd40d0417390fa 0x23e46e183128343 0x2fa40d381730342)) (q (w 0x31c5f48639018e 0x2794151865a82e7 0x163c3df8a0713f6 0x31c0b98909121e) (w 0x5ce0638be90c72 0x28ea0d0c27b0761 0x2e6430341a7887a 0x281c4c287a50a5e))) (q (q (w 0xa8e2e085270ef6 0x1662e0879b00b1 0x2cf44b386070852 0x17043df87c5140e) (w 0x2f445bd43138c72 0x1a1b4c6270242 0x13742708d7f066a 0x6042308a691b46)) (q (w 0x103e1728045094a 0x14041c284cd1761 0x2ec0b7845309f6 0x1ddc62e81070212) (w 0x1ef43e389c11492 0x21f424386390f7e 0x35dc1d84453909a 0x189c5ae8ccf152a))))) (q (q (q (q (w 0x12660d786710c4a 0x1494266838513bd 0x27044db877718ca 0x1ef43e381ab140e) (w 0x2ec31c8b190f7e 0x249c095817d0216 0x11422984990b06 0x213440b887d05ca)) (q (w 0x173c2db840f11d6 0xcc468d410b8ba2 0x18a43128d5d0bfa 0x381c2bd8ccf0466) (w 0x114e33886250c4e 0x151c4a180df123d 0x2c64292812b0356 0x23442298583124e))) (q (q (w 0x292460a8c35159a 0x1ef455e8a071382 0xea431c8db30f7e 0x16dc2e785d10216) (w 0x23ac426881710fa 0x36cc50d410b881e 0x210a085c40f0216 0x6bc1ff84331b1e)) (q (w 0x273c02b84a90796 0x36cc5d9410b8216 0x103c31c87bd136e 0x158c0b9810b11fa) (w 0x49c040410b818e 0x1064119857c88a7 0x6d454a827b03e6 0x281c4b38a2500b2)))) (q (q (q (w 0x9d431c87bf0f8a 0x114254894d0b4e 0x158c0b9840f05ca 0x289a02cc10b018e) (w 0x2a541d88389125a 0x19c4312862716ba 0x5cc2078045035e 0x16408580c70ac6)) (q (w 0x1642c1831280b3 0x42c0638563008a 0x1894315821880b3 0x6bc1ff84331086) (w 0xca402b84a90796 0x16419089cf064e 0x31c2b18173081e 0x40c56688ca80b3))) (q (q (w 0x4d413343138f6e 0x131c61a844f09f6 0x8cc49c89c10626 0x169c13a820f03e6) (w 0x3c4243894d043e 0x2e5c58c431385ca 0xc4c33743ff8b82 0x28d43e387771492)) (q (w 0x28940da87bf140e 0x18e43de87c512ce 0x273c2548a3a8627 0x6d41ff85830626) (w 0x1f1459e8967144a 0x1641d683a90c72 0x5cc20782e5008a 0x16608580c70ac6))))))) (q (q (q (q (q (q (w 0xffc2c28af311d1 0x259c4db8a25036a 0x18e43e287bd167a 0x5cc20782e5008a) (w 0x42c2e080c70ac6 0x37044fa405980b2 0x5cc02c840f0c72 0x1ed202cc0c70ac6)) (q (w 0x291c3e486251c0e 0x312c469410b9b5e 0x364c28e837c8627 0xc844a682750996) (w 0x42c1e88cde86fb 0x312c469837d0217 0x23dc48285c1035e 0x158c0b9840f1b62))) (q (q (w 0x2e7461a43a9818e 0x281c293854701c2 0x11644b58a2487ff 0x271c1ff87590f12) (w 0x35b419680bb1186 0x312c1c5838d11a6 0x4ac255817d16da 0x36c41d48583124e)) (q (w 0x158c0b9840f11da 0x170444088511036 0x16447b80c7120a 0x1dfc5d581f28753) (w 0x27c43f181b504ca 0x360c2c28df30d2a 0x23dc48283a911fe 0x114172840f00b2)))) (q (q (q (w 0x1660b980c70ac6 0x22420f9cb471135 0x131c44a43a985aa 0x170433a89c11586) (w 0x1efc3de89b703e6 0x31c24384a50c72 0x23420f9c05902e6 0x362a24cc89b159e)) (q (w 0x862250c17303e6 0x210c312862b1b5e 0x69c10cca3b0866 0x128403280670796) (w 0x6bc0b980c703e6 0x10ce530889683e7 0x20244b9822b18c5 0x2f1c6658adb1a72))) (q (q (w 0x362a250c2d50502 0x132e66788430796 0x35745b98ccf0e01 0xc9433886250c4e) (w 0x167456688cc8b3b 0x2ff446645fd834e 0x8622cec2d50b3a 0x167403280670796)) (q (w 0x18ec3df84330bfa 0x31c0f9889705aa 0x7ce0d7805902e6 0x226c47e82d50411) (w 0x2d1c6a988988413 0x86631c87bd136e 0x226c16a8db31411 0x26dc707459d83b6))))) (q (q (q (q (w 0x31c0f986390f7a 0x169c10c843283e7 0x32fa219c487129a 0x84c64945fd880a) (w 0x6ac1c2854700aa 0x6ac1f085fc80ab 0x14946668607144e 0x2cf44b38a350a4e)) (q (w 0x17043df87c5140e 0x338c393831a8427 0xe142a382ef0d5a 0x249c09586550932) (w 0xb54426881710fa 0x6ac56487bf1416 0x14942c1889b1632 0x226c56487bf140e))) (q (q (w 0x5cc02c81f30b06 0xffc0e34499818e 0x1ab45f786e5099a 0x28940d181ab048e) (w 0x1824303842d1c3a 0x28d42938525199a 0x84c5038b3d12ce 0x10b62e087bf0f8a)) (q (w 0x249c09584990c72 0x5cc0f9858303be 0x1d2224cc0c70ac6 0x91c202842f013a) (w 0x18243038a27144a 0x2cf44b3804f00a2 0x18e4027c7c50426 0x160c0ef84f30412)))) (q (q (q (w 0x158c0f9849903b6 0x862028c0c700b2 0x77c216804f092e 0x1442ce863903b6) (w 0x1640f985830932 0x1492027c0c70ac6 0x27045038b0f00aa 0x14616a863b0f7e)) (q (w 0x160c32a846909e6 0x225c407884510ea 0x2fa02ac9270256 0x36440489730456) (w 0xcb445e827f1b02 0x252c090862f0976 0x32407584a1119a 0x23d4407884510ea))) (q (q (w 0x239c2d3892705aa 0x1542c188e710ee 0x1ef44db893111ea 0x18ec3df89c11416) (w 0x164219889705aa 0x5cc02780c703e6 0x18ec3de89b71c1e 0x31c027889705aa)) (q (w 0x357462f404f80b2 0x189c7038ccf023a 0x6bc0d388250c4a 0x5cc252804f018e) (w 0xda425d831280ab 0x170441283291c0a 0x249c2d385a5094a 0x31c482817300aa)))))) (q (q (q (q (q (w 0x312a02ac04f11ee 0xdf404ec8d31b62 0x24142e081730ac6 0x1540d788f7018e) (w 0x151c29240bf809e 0x42c04e40d98a4e 0x24142e08173017e 0x15402788f7018e)) (q (w 0xffc3ac409d835e 0x12ec46189c7166e 0x2144090862f065a 0x32409585831102) (w 0x181c27a8ac2817f 0x2b344c987a50e96 0x2fc46982811896 0x12ac02b85830b82))) (q (q (w 0x23b404e89270b4e 0x16444e817300aa 0x13c47b80c7120a 0x15e3a78ac280ab) (w 0x17d41358c830df9 0x1f8c123877f0e9e 0x360c34a8bb313e2 0x23b42c288811036)) (q (w 0xa7c22a80f8813b 0x11cc35c85271602 0x5bc5ca877f0d92 0x23dc2e084bb1b46) (w 0x241402a88ff0b0a 0x227406484a5018e 0x2fe0b98059009e 0x3e61b2873f0dfd)))) (q (q (q (w 0x35c4303826b0806 0x1dfc3c98b3d0bea 0x1f8c3f087e5048e 0x1a545d989f1070a) (w 0x77c23480bf19ae 0x161447b85c10ac6 0x13c482805511fe 0x15447f809d018e)) (q (w 0x13c47b8905113a 0x31c2b181df00b2 0x6bc0d38d8a809f 0x189c2654055894a) (w 0x36202ccdaf0c4a 0x4ac028409d9566 0x11a402a8583124e 0x220a02ac4f30caa))) (q (q (w 0x182409f824719c6 0x16e45a5893f00a2 0x3ac02a89030b0a 0x1b2c0648ac302aa) (w 0x282c59e89671492 0x1f143de87c71382 0x228416a863b0f7e 0x158c23484f3081e)) (q (w 0x208c44481730caa 0x31c484890d10b2 0x151a028c04f11f6 0x32cc48f40558186) (w 0x116205fc5c30c06 0x704298410b84ce 0x2fc2d9891f023b 0x3644a186a50992))))) (q (q (q (q (w 0x32c4ce810b182a 0x2224226844f0706 0x259c50388591046 0x1ddc3de8a490f8a) (w 0x121c64980f10f8e 0x23c431c87bf1382 0x242447d894d043e 0xab42918450817f)) (q (w 0x2fc02c8c06834f 0x13c4868173018e 0x298445040bf80a2 0x69c06b80d88383) (w 0x320c350804301f6 0x92c1408adb061a 0xb540e0805911ae 0x1b2c05f88a10192))) (q (q (w 0x1f1c50389c11416 0x158c0ef86390f7e 0x2164411888902e6 0x14447880c7121a) (w 0x91c3044059809e 0x259c59e85c30a62 0x1efc503809c817f 0x160c493812b0c72)) (q (w 0x2164444817300b2 0x324a02cc04f121a 0x1bec37e85b31876 0xe0c112826b030e) (w 0x2fc6d58609127e 0x281c4e08b3d12ce 0x18e43df87c5032e 0x243442c88231112)))) (q (q (q (w 0x242448185b90b0a 0x77c02888f100b2 0x31c02788fb0ac6 0x1662d98d6e80a3) (w 0x274204ec17f0a21 0x37ec48040c78692 0x14d415a899281f7 0x2ef46088d3682e7)) (q (w 0x1efc19c833b067a 0xccc02886391c1a 0x1a5c462418780a2 0x383462f41a791aa) (w 0x7ce5e78d4a8383 0x82614383111b11 0x70619e833b0381 0x12120c3c051030e))) (q (q (w 0x50414d421387de 0xff4591415d82ba 0x1a14462421980ca 0x1b9c3a0422b91aa) (w 0x92e55f8658848f 0x2aaa133c33b14e5 0x230214dcdd1090e 0x3c68442b59822)) (q (w 0x290c32c4313801a 0xca6006800f0626 0xda60af81690211 0xce46da8c111bf9) (w 0xdf64f28dd10cb2 0x17b419e80110651 0x18e43df89e506fa 0x61c028868104c6)))))))) (q (q (q (q (q (q (w 0xdf634080508653 0x8aa063c263018d 0xffe31c87bd0672 0xacc0e3824706c9) (w 0x8ac05f8aa10ad6 0x17b46e889011372 0x14c448384690802 0xffa123c9670b6e)) (q (w 0x2c8a194c0510652 0x368c3af81418282 0x1efc4f28659090e 0x17b420f8dd10c72) (w 0x1a1469b4405810a 0x103e131833d177a 0x101431c87bd0672 0x1440c3832906fa))) (q (q (w 0x91c063822a8653 0x1ef450387931bc6 0x1a0431c87bf0f8a 0x158c0ef832911f2) (w 0x8da063c18700a2 0x30423e424787a2 0x20c2fc40c18d5e 0xf941f44329810a)) (q (w 0x1016561888e87d3 0x3124071899d18c5 0x1a0c0e281b919d2 0x1d1c01687290f0e) (w 0x33bc5de8d371b42 0x3c00880070e02 0x24c45248887001a 0xcf45038a0b12ce)))) (q (q (q (w 0x18e43df87c50f7a 0x6dc19c8629125e 0xdf42db85ed0bde 0x19a2003c0c700a2) (w 0x11fc24086270ae2 0x1a042f685ef02ba 0x14400384a51b46 0x4a42424007818e)) (q (w 0xf360428015079a 0x21a44678ce5032d 0x10b6011883911a2 0x9aa219c19711a1) (w 0x2b4421640f981f2 0x78c31c87bf1382 0x107c53341e3890e 0xdf40f1826b88fa))) (q (q (w 0x1202216c187000e 0x107c5914455883e 0x1a0419481e314ce 0x144216862718aa) (w 0x1e0c38007018e 0x31e34084a504d5 0x2c440a2845514cd 0xca406386270892)) (q (w 0x2262063c4a50d02 0x107c1eb41e392be 0x10b624a8af684d7 0xcec22ac33d18bd) (w 0x1286143842c8933 0xdb202ac0cb00a9 0xdb64a684790b4e 0x11562f685ef08a9))))) (q (q (q (q (w 0x11e61be800700a2 0x1824429822501f1 0xe3405f83850a4e 0x1d5c3bd87a30f2a) (w 0x264c35c8a5f0d6e 0x11a419c88c3050e 0x23dc2b181df00a2 0x1614469837d0b6e)) (q (w 0x61c482847911fe 0xa0452f4007800e 0x37416582ba81f3 0x25ac054891e830f) (w 0x14c4341838d038a 0x259c1c283830a5e 0xa1c35b86230eae 0xaee2ad80068153))) (q (q (w 0x22bc46082b50d65 0x11e664288d686fb 0xf2c25180c11645 0x346a060c06500ce) (w 0x16e448143cb801e 0x2040d044cb83b6 0xaec58a41a1807a 0x16760038d1709eb)) (q (w 0x15ec0bd823506c1 0x35746f588290a7a 0x243c6f782a2846b 0x1c16e859c8547) (w 0x17be2c782088b3b 0x17f60d480c91311 0x227a317c3fd0b69 0x170448746839586)))) (q (q (q (w 0x97c0ee4685920e 0x1a5e22f899e8d2b 0x231a356cddf1bb5 0x17be6f088b50bde) (w 0x381c28984370469 0x197c44d85830302 0x1ae438687d51962 0x4f470288af0c46)) (q (w 0x31cc45a423588be 0x1ace1408af50b1e 0x1b2651587cf0cbd 0x1e6c11a46d39ba2) (w 0x1acc35b86d312c2 0x13d423c83110502 0x167431282bb05ba 0x136c3584235800e))) (q (q (w 0xc3c65d86a50cfa 0x1c343bd81bd0862 0x188c4c987890fc2 0x37bc3428281159a) (w 0x221448388b3121e 0x1b4e46a881f10aa 0x11fc21b833502b9 0x189c22f86430a1e)) (q (w 0x87c11a86d282bb 0x121c22f813d1c0a 0xaec27a859d02ba 0x2b34332415d800e) (w 0x23041628235837e 0x1b4c23c86b3115e 0x117c09e8e05043e 0x24bc27a80070576)))))) (q (q (q (q (q (w 0x17bc23c415d82ba 0x1c2b0815c89eb 0x2ea22cec33902bb 0x2c841be45ef8d72) (w 0x10b41f9437d91a2 0x190e48b87890a62 0x127c05481130a8d 0x2d1432f88611146)) (q (w 0x387410f83111472 0x1dec3c48e0513f6 0x4f4011871f0faa 0x1ae44c9891708be) (w 0x163c2b086430eae 0x24bc1be86810b6e 0x2a6003856115ce 0x22cc53e8c011201))) (q (q (w 0x1c2b080a9120e 0x1674497815d0576 0xb14168888e8153 0x1c2b081fe827b) (w 0x23ec05488cd0576 0xb1445e415d8152 0xdf645587eb0672 0xaec47a80070ac2)) (q (w 0x2a40ae88f9119a 0x5766db8b228153 0x1dec5a285831515 0x234445782811326) (w 0x167605480070ab6 0x22944658db916cd 0x190e300812d1b7e 0x240c359c2811801)))) (q (q (q (w 0x1b9e32188d7116a 0x1b9c37dc633036d 0x1bf609688cc8dcf 0x2a400386e70b39) (w 0xcaa2cec0070ac2 0x1bfe1b0885b02be 0x25d41fb8b351645 0x2c442528c55139e)) (q (w 0x16742528bb90e4f 0x167600380a90c66 0x5765dc8b8302b9 0x54224826b0909) (w 0x1d263198a8e8e7f 0x193c1b084650305 0x111422383cc8eaf 0x192417480470762))) (q (q (w 0x253433382390eae 0x299c20f841902ba 0x2a6462a81b7067a 0x1c34086331516) (w 0x57615d859d0152 0x57205ac0b50e7d 0x19a20aec0070ac2 0x5740dbc4a50e4e)) (q (w 0x1e00380a90c66 0x29c2054c0ad0201 0x23144598dc3058a 0x24bc40f8855110a) (w 0x2b74558889082bb 0x188215dc92f025a 0x5241b043cd87ea 0x1c326459d829a))))) (q (q (q (q (w 0xf361fe83cc8c93 0x16761e6859d0971 0x22a44748c911175 0xba415d466791e2) (w 0x192416182e70e4f 0x192624380071352 0x2704095877102e1 0x16dc2e88ac302c6)) (q (w 0x2bcc0148891119e 0x2d242328b791766 0x232c45284c714a6 0x21a446b88d51072) (w 0x121c300812d1006 0x9e437e8625158a 0x1c9a014c6530b3a 0xa416182e705ba))) (q (q (w 0xa63248487000e 0x2d943e7871b05ed 0x36b20b8c2810622 0x200c4348649898e) (w 0x5c6086860102e2 0x2284393c2811a29 0x1a0a0b8c17111ae 0x11940b888d516b2)) (q (w 0x9e445941718ca6 0x151c4b98aa305a2 0x1c0c0f88ad901ae 0x2b344c987590e96) (w 0x221444f84970192 0x11943a6849510aa 0x11fc0b88db50502 0x194c014864d0c4e)))) (w 0x29800e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725355524),(3,1049465171914481850),(4,10403119255),(5,1062978720179380399),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,136905372663977),(18,136905372737720),(19,414364154825424921),(20,2832537686216355443986320007447904172148318305),(21,11363757330147246841881),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,17716936713),(33,17717067785),(35,11275534473),(39,9372063010260581572735),(40,1144050660432199899),(42,310768716663095302),(43,28253585433),(44,19948751916299561686056964),(45,136905573605529),(46,136905574113505),(47,1540284404982013977),(48,16712106153),(52,13691617436),(58,14942214005766452543494),(59,13245014476742516326422),(60,1616823056242884630),(61,10940022933),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,486421749064728617),(69,1720444883556900943),(74,1387141674270343193),(75,4612172439626495442964),(76,1715924790651093017),(77,12987079853770187432016),(78,1013431976714698909),(79,188022796754963),(81,131949918642217),(84,6789122480287914311816),(85,188022998556742),(86,1269909),(88,12215083159),(89,25502392349),(90,604186981123099724714815881363),(91,1139544862318100641),(95,1914091971288031279),(96,71032693937112161206247610),(98,140203706294491),(99,5172640919135237649581518840619194),(103,10470203538),(104,119309428031637),(108,13134568184635327643654),(114,10256632915856673923090),(115,873798943896707223),(117,169328549060628),(118,100066162573463),(119,100066162565266),(121,2793753),(124,508965588677738555),(125,1135035763991068765),(127,572025879401340998),(129,986391685037899923),(133,58492968678424516077076338711212523524),(135,119860459299015),(139,15121510078609214046209153087049875460),(141,25569517662),(142,1612349146650763299),(150,139653010489403),(153,195721459277865),(156,1058467972988494019),(158,100065759141929),(160,549711876443371380334719647899),(161,136904768422041),(162,851282594758877330),(170,12618833985101403201556),(172,1261038683667218440),(174,628949710548588015906165063783),(177,72846562340430665466871964),(185,15238622950180235173911),(186,1297054836638056472),(187,1297089471455674396),(193,1008894837821505688),(195,11437229051169969848345),(196,999920078253678739),(199,563012082740944937),(203,66528037658660),(204,118478825850720236066701318),(205,71939794188730202393526444),(208,4868332967303522165694734512832648),(211,1697995610467516540),(215,129758010237125),(216,11544076450),(217,11544101029),(219,9335151503316069605562),(220,170432422928406),(221,188022998654998),(222,1612358492499599401),(224,1148554260596351096),(225,136905573720217),(227,10846928735012546469922),(234,8781695141208057634974),(235,819750800968704162),(236,25637544063),(237,1080992568865448047),(238,1035927981531652258),(241,93700384780965678345019442),(248,12618716999269472804886),(249,8892389113699948421276),(255,131952670662715),(256,57491281268285738268900803298793144324),(260,563009331009085481),(263,71335294173751263377039523),(265,8191349784655307579546),(266,186925366124612),(268,71637046152936537535758494),(272,1342104578082299938),(273,11585046203638290464813),(277,1860125197052854396),(278,188025011429401),(281,1400997),(282,3800295022352199467049),(283,1071985919098699949),(288,14020534404598760996956),(289,8892371098750273749128),(290,1080961229026328744),(291,8781708649257691111597),(292,2515256503451195987853398637674500),(293,14020606462192798892090),(295,567647814427719473426458640444355564847108),(307,140204645662844),(309,1076488967493869762),(310,277322144661395775843974905862),(317,1080987069898670284),(328,206724830543930),(333,9298240005717875466361),(337,42208100568240539720806670950244122727),(346,1878132998223560763),(349,628941246665880141803851317304),(363,207266465587303),(373,113261375971486),(383,1139543212648267995),(386,1148550411970019503),(387,71335294326897291684176051),(391,169328750395421),(393,72543150109230114643353709),(394,8855446031524493582432),(402,139101912670395),(404,1080995317913796767),(405,13825794206),(415,1085497268072218799),(426,9187577550726393168080),(433,8120729636),(434,12175256455500821782597),(435,3763473600043745951748),(436,972878685253345416),(437,66524413354025),(438,9335110968720198623395),(440,1085491220020134047),(442,9187451440589232742536),(443,1103481972586381366),(444,70730351792736862132076698),(445,51681073487897),(446,77077507259379980740378683),(448,132506252460185),(451,13691822274),(455,1468229558850871362),(459,126457663250626),(460,8855256880340144021558),(464,25233924151),(467,14020606462192799055964),(468,837753101695270969),(469,76775645018612314307281021),(482,8892389116999288537254),(485,8855365003568129228912),(486,1085495068377850032),(493,136905574113496),(500,23891517517),(502,8670969635271498817722),(505,8486511180289757937703),(511,1148556455927840889),(514,1531323939065397302),(515,871611341558262916287430230048),(519,15238159154194534580406),(520,25636626511),(522,136905574195384),(534,68726725287986),(535,1513262256791076940),(536,196821105041487),(537,8855274891438910292004),(546,14832672962),(553,8080606256072827879579),(554,1148554260462264440),(558,4685909882372679319577),(569,3449191),(570,68310876628332994337489059),(571,2810167),(572,9372026955617991974970),(585,51177245464201074195146660232680308740),(588,140204377227384),(592,563009333559255095),(600,138553499295962),(602,1531362421972631620),(613,76775645036653097404719207),(615,188023401308239),(629,139653010940122),(631,139653010940079),(634,42208100627671938140261624919851147367),(641,3137895),(646,8560118009301235474568),(656,138554573168874),(665,227065191194718),(668,25703464982),(669,8191340772507713495197),(670,628949711139081997844359790750),(675,2545817330752501710854),(715,208915598811181),(718,76171219011323439695200432),(726,1085498367651094704),(727,136903694680233),(729,14351864145614343290884),(745,7748194939218750706883370458152966),(759,563009333223710770),(762,23891632173),(763,7748648061243099940566988172492855),(766,463909248217456665),(776,100065759666233),(785,3538994),(791,1135039063399309484),(801,76775423630664031051702385),(803,8781690634858308944030),(804,38388006963242693308841988),(811,1148524568480202803),(818,1873528235003101222),(819,76775423630661832028250208),(829,572017632728563750),(833,1531362421972631644),(834,9372081028500267327591),(835,14499438098204019703812),(836,572007736318287897),(837,14647012050793696116740),(838,14794586003383372529668),(839,307032101584110996091390001156),(840,15089787958356128956422),(841,117269973957713831009583108),(842,126456052375714),(843,136905574064311),(844,8781695141208057561246),(845,3547433),(846,3449143),(849,3252489),(850,14315015698961427202052),(851,4685968421471253839910),(852,14610163604140780027908),(853,14794640053176776130566),(854,76775645036653102304247976),(855,123709890977964),(856,14351918195407746891782),(857,62129588101161),(858,14610172612439680614406),(859,3473458),(860,3448882),(861,186925366124549),(862,3506226),(863,3186967),(864,1121530463808970936),(865,1582161660512826952449269436645382),(868,563009333223718971),(869,3514649),(870,3547417),(871,14351828114618972332050),(872,139104596238397),(873,628949711138883818565336358956),(875,8120655927),(879,3514711),(880,3514715),(881,3252519),(883,628950013702551280376949833841),(886,3449129),(887,3481897),(888,544992184458739750),(889,3186987),(891,23891779661),(892,3547451),(893,139104932946139),(894,9371981940516533370982),(895,76773726359071365361172647),(896,1035941175671111782),(898,1044953874766020677),(899,3449141),(900,486421748863352873),(902,3547445),(903,1139544862318485724),(905,4685981958108659204137),(906,1616823056242982950),(908,3547447),(909,3383611),(910,208915598770253),(912,3383643),(914,59157542594288033768750478376474558468),(915,6174498841),(916,106663500726277),(917,3416411),(918,3219787),(919,3187015),(921,6308806706),(923,3187019),(924,12618653910390977314841),(926,572015983461122098),(931,106663500726289),(932,139104932995291),(934,123156108107928),(935,3449173),(937,2793522),(939,616567892304103992198127927452),(941,127008827916394),(942,51681006379033),(943,9408830389920309264538),(945,981891382267494490),(946,873800593164091450),(948,123709017219097),(950,7158066364011812626543),(954,279807093454717276362448961568),(955,3514721),(956,927837191354384408),(958,9408956492909703970936),(959,3449189),(960,1585320401323122768),(965,1720444884228038750),(966,139104597278907),(967,102266125508775),(968,3383659),(969,3416427),(971,3481963),(974,2515296122368746694291070814126084),(975,1053948976305422442),(976,1135033564967780445),(980,1711436585461702716),(981,170427993702425),(983,4169446102447027535913),(984,60480052191273),(985,1144020968852832382),(987,1008912980031717472),(988,1135013769598091388),(989,873798394140835894),(992,25301082203),(993,1387177408666730537),(997,76171182144862937689981130),(998,589329282504779927391449628818),(1000,563016481123041336),(1001,121508518387858),(1005,1085497268139327661),(1006,3137905),(1007,1116992771199557683),(1013,563012079788163113),(1014,594267438519785093171243270164),(1015,67707889552622769098694749),(1016,8120926285),(1017,188186834760201105790816354310),(1018,8781713157805590323373),(1020,2194800032385321308686015562851482927395126465505192361988),(1022,9187518994583777738888),(1024,12618410716013783662650),(1026,231455721267222),(1028,66524480421913),(1030,12618716960788445118558),(1032,1612349146651156559),(1034,991287),(1036,1950086128187129875),(1038,1585336894333091920),(1040,1715923141249425482),(1042,139104597401825),(1043,20804198425),(1044,72544330885527005354639528),(1045,981884784526180375),(1047,8634112177563251892320),(1049,1071984270166769859),(1051,1085494518957334697),(1053,12654718666383810674710),(1055,1144014369366941753),(1059,131957099831405),(1063,10000212036),(1067,1144042956669296749),(1071,9150598484837520310392),(1073,569483248557709473859642834972),(1075,23575750731575332442406918),(1077,27985281092),(1079,981897980142665818),(1081,562999985160257561),(1085,2089281327771039405301756061679620),(1087,123156577640507),(1089,255037108223340089959562477572),(1091,131405465313438),(1093,8892159402627806052505),(1160,1040438728588681385),(1161,65288746528717261354745992),(1162,8120729625),(1163,3416114),(1164,8120631346),(1165,8389484589),(1166,187475122028636),(1167,14462598659850004201478),(1168,1582191371073917402547305542893572),(1169,2089281327771555914135819929124868),(1170,68312389428000567644946627),(1171,139104127639708),(1172,12433456811741953523718),(1173,3375225),(1175,12483739699),(1176,3383607),(1177,544992183452057641),(1178,13208377722364716572713),(1181,8560118009301034107033),(1183,1612350796187099174),(1184,188181697009966716149051817988),(1185,14499483139698522718212),(1186,1582216129875072045039775274549252),(1187,8781708649255677542556),(1188,563012083009683524),(1189,1139541013624758459),(1190,139103053766828),(1191,1396146674501730326),(1192,3137877),(1193,1099007517198532786),(1194,2213861520664204353556),(1195,51683221094468),(1196,1612349146650828841),(1197,563009331008970777),(1198,11437445227251558137897),(1200,3481957),(1201,136905574195369),(1202,572025879535517756),(1203,3481959),(1204,123155503644693),(1205,255039224581488759049312927748),(1206,1135026961388634207),(1207,579423041886100376784526074018),(1208,140203907596495),(1209,1387139474911428633),(1210,139104597156043),(1211,8634085152667758051421),(1212,2891897),(1213,16040648862),(1214,1085496718316355754),(1215,1630365194897940522),(1216,1071985917487964323),(1217,136905574064281),(1218,3383655),(1219,210015244574767),(1220,3800344561397405089812),(1221,1387177408666730532),(1222,1121530463808970968),(1223,1148547113099509926),(1224,414361955399442457),(1225,3383346),(1226,16645005437),(1227,186923487027225),(1228,69826371108914),(1229,210562785402905),(1230,196835533447247),(1231,136905573990583),(1232,27649843256),(1233,56629546762262),(1234,1896067126343770137),(1235,8302007711304393064584),(1236,136905574121655),(1237,139104932921527),(1238,6174572580),(1239,70126220951325229083672742),(1240,1711436584387829820),(1241,4464621033075992297528),(1242,1044953874094899336),(1243,3383679),(1245,25301082222),(1246,69827109437496),(1247,572023680713678904),(1248,3416405),(1249,186925366075412),(1250,2924885),(1251,7248314388),(1252,4563697684),(1253,3514709),(1254,25703686200),(1255,16980213949),(1256,1135020367473262716),(1257,66526628053048),(1258,9187564043772244574344),(1259,1148554810620690556),(1260,66524480462884),(1261,1085470876638716064),(1262,210015244525659),(1264,25637412991),(1265,2785285),(1266,3416445),(1267,3121529),(1268,563016480049299512),(1269,210015244394575),(1270,9408924972659376513193),(1271,136905574113449),(1272,4685981960860928294960),(1273,1008927823371681944),(1275,69827109306424),(1276,69827109331000),(1277,195721459277860),(1278,122604070314040),(1279,3449209),(1280,136905574195416),(1281,6174572594),(1282,68727060791332),(1283,3416421),(1285,3416373),(1286,66526762287160),(1287,1008927827197264061),(1288,1013431976446263449),(1289,187475121897532),(1290,230905965559902),(1291,140204644991030),(1292,1724931989905834016),(1293,69827109437534),(1294,8523817070),(1295,140203236507855),(1296,25636626529),(1297,8781695141208057634985),(1298,1612358493171146790),(1299,1612358493171146822),(1300,207266465562715),(1301,3383355),(1302,3121493),(1303,1715904447135498260),(1304,139104396091548),(1305,9335137996364538552496),(1306,2916357),(1307,51681744609335),(1308,172631714652186),(1310,1720444883556876367),(1311,208915598811228),(1312,1040455772025462950),(1313,8265015132419829768285),(1314,208915598811195),(1316,3383639),(1317,51683221094420),(1318,3449175),(1319,69825901224006),(1320,27717001313),(1322,140203907703006),(1323,195721459228708),(1324,139103322218668),(1325,4686036005156035502172),(1326,1071985919501590726),(1327,508965588677738546),(1329,128651249950725),(1330,1585320401323122720),(1331,1080995317913796814),(1332,8302007703607811686536),(1333,3448953),(1334,8523817054),(1335,3407993),(1338,8120729620),(1339,1085497268139327663),(1340,837753097467387927),(1341,210022760964190),(1343,140203504943311),(1344,1085491220153893017),(1345,1148550411701575856),(1346,3121202),(1347,208915598630972),(1348,1085495067438309552),(1349,139104932954331),(1350,139104597278877),(1351,139104597450971),(1352,9298167941526634250437),(1353,8892375605649106927791),(1354,131956429430987),(1355,1067481769648562348),(1356,17114579143),(1357,25636626463),(1358,1085495069048692899),(1359,1121489226686472342),(1362,136351992184886),(1366,1531347028809613380),(1367,1387141674337452057),(1368,414361955399401497),(1369,3416083),(1370,1891580569482674205),(1371,76171182081805395611500753),(1372,1391644724209049638),(1373,123159933067357),(1375,1080966173539803194),(1376,68727597834332),(1377,22817767449),(1378,138553499295917),(1379,195720653414436),(1380,25233924121),(1381,67103463608383188885553298),(1382,3416123),(1384,991291),(1385,3088434),(1386,74054897792164145543757970),(1387,93094003481842737564024886),(1388,22817570841),(1390,102265856147493),(1391,1085497266528452777),(1393,195720653922372),(1394,28253716521),(1395,72544035516921254400467002),(1396,23891632205),(1397,544967994263281689),(1398,208915598770273),(1399,8892393620597372223599),(1400,1139547610090717362),(1401,210015244632161),(1402,69827377897575),(1403,68726725247026),(1404,1720444884228071521),(1405,1535796199658586172),(1406,28253716516),(1407,1085498367583994054),(1409,1053963822665654466),(1410,27649736740),(1411,68727060791364),(1412,70730351788226115544768659),(1413,1013431976446263481),(1414,27985281060),(1415,66527701696548),(1416,1139544861244612796),(1417,8120926276),(1418,76776087785532471647879336),(1419,210015244001311),(1420,8121057316),(1421,230905831325793),(1422,1387141674337378324),(1423,136905372737758),(1424,17114579055),(1425,67103500542403732950991004),(1426,139104060407995),(1427,1103512766160625887),(1428,15235383493),(1429,4686036005155968368732),(1430,210022760964193),(1431,8818115693112499880028),(1432,27717001310),(1433,9335151501666667946194),(1434,8302025745497803276447),(1435,188022797033497),(1436,51683220971545),(1437,66526627954708),(1438,3481969),(1439,1544767111539646486),(1440,8120746006),(1441,596759038581902315398909116508),(1442,23891640361),(1443,8120926233),(1444,948300458099564533266037997572),(1446,3383351),(1447,194072191795292),(1448,9335137999664952705249),(1449,572023680713678942),(1450,563016481123303480),(1451,76473598080719780161757392),(1452,2793531),(1453,210564866080828),(1455,563016481458847800),(1456,1711436585461702753),(1457,2892119),(1458,208915598639163),(1459,195720653922345),(1460,1711436585461702748),(1461,1085470876638748832),(1462,60480052510790),(1463,28186763358),(1464,1085495068512084137),(1465,120960977617055),(1466,1535758262950314006),(1467,6174466073),(1470,1720444883959636011),(1471,8781695141208057520291),(1472,69792177936195085683192264544302972932),(1473,131957302050973),(1474,896286152419237982),(1475,207266465562718),(1476,140203907670238),(1477,140203505017054),(1478,102266125508770),(1479,8117553791813754970268),(1480,1414163272303042586),(1481,1657393389933281360),(1485,972886380290646085),(1486,188574767890526),(1487,139104932921560),(1488,22885007428),(1489,1099002567986733239),(1490,4612194985665668808784),(1491,8781713157803979784364),(1494,16711491737),(1495,572023680512303195),(1497,1720444883825385566),(1498,8560262142083107987609),(1499,1711436585126076507),(1500,139104932954332),(1501,6789163015433339715732),(1502,927843789497942074),(1503,421967250374600799583454954644857723944964),(1504,139104932954299),(1505,188025011920966),(1506,11363613217159536590877),(1507,210015244525599),(1508,115463853326510728799469615),(1509,927837192025522216),(1510,1067481766225600674),(1511,132507057873052),(1513,7969822195093433688212),(1514,1062978720179642575),(1515,1085497268139319472),(1516,1085495068512084144),(1517,846777896827855001),(1518,1139544862318485692),(1519,25636626523),(1520,69827109281848),(1521,1139544861244612795),(1522,7969822195093433688214),(1523,72846562340430663319314588),(1524,9372081032906099441784),(1525,8818561578617231671459),(1526,1053942376752324662),(1528,1044957723593662600),(1529,9150593986731625611357),(1530,8892389100502855819420),(1531,1396148323836420134),(1532,139653010899039),(1533,100066833408057),(1534,8120655928),(1535,991282),(1536,62129588027433),(1537,2891826),(1538,12618626872300136022071),(1539,139650460008569),(1540,186923487027220),(1541,1387139474911469593),(1542,8120582185),(1543,8120655913),(1544,27984879671),(1545,22817767501),(1546,22817808461),(1547,136905573728409),(1548,572019281996005414),(1549,9298194941130742661188),(1550,188180185373013794954013704196),(1551,8523595826),(1552,139104597401820),(1553,13208440772759499759657),(1554,1387141124581597225),(1555,1585381974309847132),(1556,3137595),(1557,25502392365),(1558,8523595835),(1559,25233924137),(1560,7600842277073078861864),(1561,1085498367919390893),(1562,188025011970070),(1563,9335110969269954257083),(1564,27985420365),(1565,14499577742229806120964),(1566,1085496718383702214),(1567,22817759309),(1568,1139544861915447452),(1569,4612122919274463846432),(1570,6004182571963399189308905217097736),(1571,9335124487216131555484),(1572,169328750559261),(1573,69826371108923),(1574,22817767453),(1575,22817808413),(1577,136905574113433),(1578,139104597270685),(1579,136901613240344),(1580,1071986469458731178),(1581,2924594),(1582,188026622828641),(1583,1117005968963780728),(1584,66526627954707),(1586,462800137484067055282883919338116237803524),(1587,999920078253867035),(1589,1333096278779002897),(1590,2809906),(1591,6308642838),(1592,126941897023481972852744242),(1593,7248166953),(1594,8855491120847215517792),(1595,414364154825424916),(1596,30789681315860),(1597,983013855503524924134537846808),(1598,9187518994583777738920),(1599,8523620402),(1600,208915598762081),(1602,8855274894738653503546),(1603,136905372663992),(1604,136904701575352),(1605,136904701313177),(1606,8389402683),(1607,8389361723),(1609,22817767443),(1610,277323052425806751079696826372),(1611,25569517665),(1612,1400688207548842025),(1613,68727597391913),(1614,195721458720809),(1615,3121211),(1616,1085491220020134048),(1617,544966344593186836),(1618,1387139474307440660),(1619,12684927138),(1620,1333096278779019272),(1621,990912328639266975),(1622,12618608857901358104631),(1623,1612380484343308391),(1624,1387141673934725145),(1626,1612349146650714147),(1627,8781695141206715383966),(1629,195720653676585),(1630,69827109306409),(1632,210015244656747),(1633,2801671),(1634,162731479343121),(1635,210015244632155),(1636,1297089475482230814),(1637,210015244656687),(1638,202317723713553),(1640,136905372737719),(1641,1148545463832141990),(1642,3416119),(1644,9372026982006338330733),(1645,231454781825065),(1646,8892389116999288766630),(1648,188022797148227),(1650,102762089178921758734991364),(1651,132506654990502),(1653,3416099),(1656,1139544862318362811),(1657,59380540563497),(1658,115463853326510728799469599),(1659,93700237206985600810762281),(1660,8560325196876743295112),(1661,8892375602351109095560),(1662,1139544862318403771),(1663,8560226107788530876568),(1664,23891640365),(1665,117572721930475793989894150),(1666,1585355586030780507),(1667,16712106137),(1669,1013413282600845465),(1670,170849024859902946555495235588),(1671,170849024859871421358103642116),(1672,6308806711),(1673,28790456345),(1674,6174425113),(1676,136905573720233),(1678,5050909321196418182810300444950690),(1679,544986136205041689),(1680,873798943896649786),(1681,136903694680243),(1682,136905574121697),(1683,136905574195425),(1684,1085497268139327657),(1685,140203907621071),(1686,66527701696553),(1687,8121057321),(1688,8892393622247847714991),(1689,208915598770235),(1690,123709958095001),(1691,927841590474686518),(1692,1720444884227989583),(1693,22817513501),(1694,130306960498860),(1695,136904768757944),(1696,68727597834337),(1697,188022797033503),(1698,1013431976714764473),(1699,8892402629997261234383),(1700,8120631351),(1701,8892393622247847977167),(1702,139104932921528),(1703,188025011920918),(1704,14351864154960192126980),(1706,4563738649),(1707,549711876443407409131537268882),(1708,8781695141208057569449),(1710,129758144512175),(1711,71032583247640519694049452),(1712,69827109331035),(1714,544988887333142548),(1715,1531360774919520310),(1716,8523224525002509721750),(1717,27984699413),(1720,1630365194897940554),(1721,1085498917339250839),(1722,1085498367919587497),(1724,8523817057),(1725,1076489519061254295),(1726,1144027566728003710),(1727,65288783480752204265234568),(1729,1144050659827318879),(1730,30790016974873),(1731,1013413282063917209),(1734,8892371099299022782633),(1736,1040432131183288470),(1738,72241878051680066983215262),(1739,14020606488585171869788),(1740,114857324944418279247003774),(1741,100066833784994),(1743,8892371076208338976904),(1746,563012083009724484),(1747,1099005316765728931),(1748,1144037463138041982),(1753,1144046261780742239),(1754,1135030263882686522),(1755,120960977551519),(1757,12544930007581606256708),(1758,5152326321881675633144492010725549),(1759,8855491099959246184554),(1760,1035951068121186399),(1761,1144052858850607199),(1763,9298239979326039646332),(1764,1080966176425631856),(1766,1711499815500619836),(1767,9372081028504428544124),(1768,138554573144173),(1769,13577366650333441122352),(1770,9372063014105919062136),(1771,628946084140266739667064602770),(1772,1135039062526001245),(1774,120410684907682),(1776,76171182108807199683051647),(1778,76776087785532469634416786),(1779,519972560238908388504983342362098741067780),(1780,999919527357079706),(1782,62129588068393),(1783,138549740404773),(1784,1040455773703495846),(1785,14094393464882962882654),(1786,8633895965198249607228),(1787,76171182081783400881848414),(1788,8855256894083166879804),(1790,1008906380478488630),(1791,1013432526403297454),(1793,186921540542501),(1796,9408924974858400030896),(1797,67103463608385938268840115),(1798,140203907571919),(1800,172631714652202),(1801,70730462473201304254800026),(1802,8634112156673470488634),(1803,195721459228713),(1804,1058458075168858268),(1806,24025817095),(1807,193520556802065),(1808,1612358492499599398),(1809,871611341558262914637223264288),(1810,123157785346099),(1811,22885007401),(1812,66525017301029),(1813,1008919577906888800),(1814,139104395952301),(1815,846779545692692634)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2194786 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245c5a187e11659 0x1bf46e0828104f2 0x233447c88fb0f42 0x3da014c0070052) (w 0x35c01f86d902ee 0x151c13c81fd1286 0xabc454819f0356 0x2ab4064822d1962)) (q (w 0x127c24e8465112a 0x1f543a587030482 0x1ae44c986c70eb2 0x23c47128311159a) (w 0x202c42088711196 0x1c329802911de 0x57424a82ba8053 0xfcc55c87c282bb))) (q (q (w 0x23bc46588a91176 0xb7417486fd02ba 0xa601482c305ce 0x189c5488ab70771) (w 0x1194022865102bb 0x310c4d287d482e3 0x2bd4263889b074e 0x5de0b8849508f2)) (q (w 0x163c120c2810859 0x5de23c81771212 0xc4416380c9145d 0x24bc460889b074e) (w 0x2c5400381768577 0x370c62541778052 0x125e34283a7921e 0x5de014817711aa)))) (q (q (q (w 0x23d42c782411199 0x5de0bb802911f2 0x23c2120c2e71629 0xc5647788e7062a) (w 0xa4120802902ee 0x1941f78d568053 0x340088ad504d6 0x383419e81778c4e)) (q (w 0x1a042f28a550483 0x1f0c61846d98052 0x103c0068bbd0e06 0xce41738267067a) (w 0x179436c864d0586 0xa400386811c1a 0x121420f840e8db3 0xce438d8a39021a))) (q (q (w 0x1c32686270d02 0x196c2c78dd8881f 0xc4420787cf0cba 0x232a207c0290db2) (w 0x1b642078abf085a 0x103e0148339125e 0x6fc4468311155d 0x1a741be8ad717ee)) (q (w 0xaec51f87d50e0e 0x22a215dcae7125e 0x12546fe858f0412 0xba457382bb1bb2) (w 0x1b6420782c305ce 0x25ca104c0290672 0x227c1158def0e06 0x119414382c305ce))))) (q (q (q (q (w 0x275c462864d0c96 0xa419c820911aa 0x168c2ff4029800e 0xa2104c6210c3e) (w 0x10a41d742bb963e 0x44222437d8712 0x351458583b5086e 0x11c54c833d0676)) (q (w 0x117c32982e905ce 0x1c343e188ae876b 0x24bc1da862309ea 0x117c32982c305ce) (w 0x103e01482bb000e 0x103c27ac2dd1a7d 0x3782207c029000e 0x194c47d82dd05ce))) (q (q (w 0x1b66003845f076a 0x118c37ec2e90ca5 0xaec20786d88e7f 0xed423c440f8052) (w 0xaec003840f119a 0x1c0c61242bb8052 0xb9c11586d31166 0x117c32982c305ba)) (q (w 0x1c1da88d5163e 0xa615d88f90052 0x209a115c2151559 0x131c39e42bb8e22) (w 0x1f8433b43b5919e 0x3241638954881f 0x1b665168ac28da7 0xe24382476b96ca)))) (q (q (q (w 0x1e1e3a480288e0b 0x2d43e98de90889 0x864023866d0766 0x2a641a68419083e) (w 0xca454582e705d2 0x1e1c326868114ce 0x1bec0148633000e 0x199c47340b58052)) (q (w 0xb9c37f81f48653 0x8e411e84a9139e 0x1c356894d1516 0x2d605a87870052) (w 0xe5c17482e719fd 0xfec1fb8b23010a 0x1e1c5c185b112ea 0x2ee4336823f088e))) (q (q (w 0x18cc0038b330c9a 0x1c4d480b50052 0x232a05ac0290c66 0x22f21a6c8cd076a) (w 0x266c57c4397995a 0x224445b88cf098e 0x1ce21dac8cb11a2 0x2d2333c89b1b66)) (q (w 0x2eca014c0290df6 0x71429840b5898e 0x4762e1811c8d5b 0x66237fc2e51275) (w 0x14d4297845b01b6 0x16cc37f838b113a 0x22c44a186a504f2 0x67c0d181a90356)))))) (q (q (q (q (q (w 0x267444088511036 0x704510890c81b7 0x23b44828acd0fc2 0x38c19c88c28333) (w 0x13245e38459121a 0x16ca0d1c7e10eb2 0x250c352891f023a 0x1ce611f8d3c823b)) (q (w 0x2f9a1b2c3dd06c9 0xb4c65243dd8a3e 0x4e61f681388a3f 0x132a1f6c5ab1865) (w 0x18c5fa44cb8a5a 0x25e14080968f0f 0xc4a3c0c4890f01 0x4429e43138022))) (q (q (w 0x9b6048826c8a7b 0x6823ccc38d149d 0x8c67241a1806e 0x1e8e35d8b808f37) (w 0x1c92249c2c70925 0x3845df472593c6 0x43a3dac2b901c6 0x96c2c08d5d07e2)) (q (w 0x5b4195854d0c8e 0x1a0426f851709c6 0x180426546478bce 0x1f2614288188997) (w 0x230a369c27f0da5 0x24342988339038a 0x34023e9cccb0b86 0x1f4c48f48198b26)))) (q (q (q (w 0x1d643f081a3133a 0x31320d1c8511102 0x305440c89431876 0x210e2e08c4a8fa7) (w 0x2b343c487d30345 0x28ac3bd874b0332 0x23b447b88811036 0x68e21f8a328333)) (q (w 0xa40ccc19911a5 0x5bc01f80f69097 0x9e428880d703fa 0x127c161819f01b6) (w 0xabc4588385090e 0x32c456c8ac30556 0xe04221889d0192 0x264c36287030e96))) (q (q (w 0x245c3ac86b712ce 0x28e4089891e81b7 0x267407082bf038a 0x127c461894301b2) (w 0x1bdc40c865f0672 0x36c4828be90b1e 0x1c6437c89670eb2 0x1adc48b877b0f9e)) (q (w 0x242c18889930c46 0x23dc42888811036 0xd7431040db8502 0x15ac28885830cde) (w 0x1e542e483bb0886 0x1ae448688ff08fa 0x2a3c0e082ff0c4e 0x1e5c35b40f7894a))))) (q (q (q (q (w 0x23fc2658d710227 0x67e48288f7018e 0x2b0c09583850491 0x19bc44e892715b2) (w 0x67c06089cf1a6a 0x6dc313847d0776 0x1d2c07b89051032 0x19542528a2b0ef6)) (q (w 0x206c003846901b6 0x234c14088f71102 0x1e42584f30052 0x1cca060c35f0c41) (w 0x324c06c40db8716 0x67e232864a81ef 0x6de1bd86d11671 0x13c40b58161153d))) (q (q (w 0x1194022856117e2 0x70e31981c28383 0xaae3ae83391a6d 0x139c274833b0ef2) (w 0x2b0c45042bf8976 0x13c45b888b285ff 0x151c4b9816d05a2 0x12d4627855b01ae)) (q (w 0x1d64386874b03e2 0x227c56686231326 0xa04646888510aa 0x35c24f854683e3) (w 0x11641578ad91586 0x264c3ac870d0e96 0x32456683110c46 0x2104438889511de)))) (q (q (q (w 0xafc14084bb03e2 0x119464340d78e92 0x35e06b81f185d2 0x13a4157c33b1779) (w 0x29443a542bf89ce 0x2242368cac306bb 0xafc46b86d103e2 0x1d2406b88cb1b6a)) (q (w 0x2cdc19a88ba81af 0x1d6464688951c56 0x99e1338281122e 0xce43bc81b71a6d) (w 0x12ec13386330676 0x305a133c4e909ce 0xafe1748c8d13ae 0xafe15f833b1c55))) (q (q (w 0x99a3caca2b1609 0x99e27384e9057e 0xaba15fc91d1585 0x99e27484e704ce) (w 0x3234475884311e1 0x2d144574497892e 0x25841a58d190dce 0x18cc54585830d6e)) (q (w 0x12ec0b68281092e 0xd2e13384ef01ae 0x125e4658db50da1 0x1bec1da8d190c85) (w 0x235c44884970c66 0x11e446a43b591a2 0x70c497834c892f 0x235c1da84970df6))))))) (q (q (q (q (q (q (w 0x1c13380d70696 0x13a419d870081af 0x30b447d41c389ce 0x35c46681c304cf) (w 0x13c206bc0070976 0x9e45ec81c382da 0xd3623b88268697 0xed62ad844314ed)) (q (w 0x110c65080c1190d 0x34cc243858308be 0xa044c987cf16ca 0x11c67c40c18ab6) (w 0x117c221801b0c87 0x163c33c89088da3 0x245c3e787e11a66 0x12ec06082811326))) (q (q (w 0x156c36840c189be 0x1a1433e46e783e2 0x243c48b87e10dce 0x137c26e84bb0182) (w 0x306140800701ae 0x193a3cbc45f1941 0xfdc22f851506b6 0x12945dc866d139e)) (q (w 0x35c060835b8c66 0x23543738c848183 0x137406088d706b6 0x30600380d709be) (w 0x12ec06082671199 0x30600380d709be 0x66206bc2e70b5d 0x29ec2d641998182)))) (q (q (q (w 0x99e56687e104e6 0x12ec13388431209 0x243427084dd18be 0x2ba41e0426789be) (w 0x99c47b435b9ae2 0x66426f890d009e 0x1e00380c111a6 0x22da027c8050fc5)) (q (w 0x37441d41999352 0x228440681bf0596 0x13e2133c8c7116a 0x13e61d9816f0852) (w 0x307a22ac4550d01 0x118c6bf45af850e 0xe661cc88c4900b 0x1254406c27f15ed))) (q (q (w 0xf4429d81f29077 0x210e15385268a77 0x19aa425c0550551 0x12a425583251462) (w 0x2b14317485399e2 0x281c4e087d290b7 0x247c06f868a90ef 0x30d40de8cb50d52)) (q (w 0x206465d87d3189e 0x1dfc3a78a4d08e6 0x131c5b6838b071a 0x9fc46340df942a) (w 0x1040d281ea8fa7 0x14ba0d2c69f0d4a 0x24d4446469f8716 0x131c6f9491d980a))))) (q (q (q (q (w 0x14e629c8bb2925b 0x24d644c8b39117d 0x19e449bc951089d 0x336249cc495098e) (w 0x26dc3ea8659125a 0x1254227874b0e9e 0x1d6450584929277 0x5c2249c27f166e)) (q (w 0x22cc0b8c5610382 0x124c44f82e901be 0x241c342832d0732 0x243c6e1888510aa) (w 0x1c17788f9103e 0x192206fc3150c6e 0x24f657a887d102e 0x22f413f858f0859))) (q (q (w 0x251249ec93d11ea 0xe1418c8317017e 0x31dc26284c90ea2 0xb1c59c8ac3138e) (w 0x24f2262c8a10192 0x24f637d8315065a 0x254631b832d000d 0xb9c13f81710989)) (q (w 0x163c4a883ab118e 0x208c42c88891212 0x37c24a893d11f6 0x1bec31b8007062a) (w 0x5c631b80070666 0x13162638a191259 0x121c190836102de 0x199a49ec6330f1a)))) (q (q (q (w 0x11cc4d28d67123a 0x13143f1874f149a 0xba417384c7125a 0x1f8c5268396898b) (w 0x24f4174892d098a 0x18cc3c68487098e 0x31541988756898b 0x2a2c4a682390642)) (q (w 0x22823abc6330f1a 0xba448ec8b51322 0x9fc3ab82c305ce 0x121c0b884c5118e) (w 0x2a2c4a68239065a 0x18cc31b80070f1a 0xcc45d68182898b 0x131419482e706c2))) (q (q (w 0x31544a68239065a 0x18cc54583210f1a 0xca60b88637000e 0x19643ea877f1085) (w 0x37c216893b092a 0x5c41948dd1062a 0x2314249889e81bf 0xccc06f4171910a)) (q (w 0x2bb206fc637000e 0x1e842c7844f145a 0xca618a88f511f2 0x5c2262c55b1351) (w 0x5c640f8dc303e2 0x1d3c35c827f0809 0x99a3abcaf30fc6 0x21745a442678fa6)))))) (q (q (q (q (q (w 0x24e4510801f0192 0x21943ff8648803f 0x1d2c3e787a28c93 0x264c35c885d105a) (w 0x99c324827f1672 0x12544b1860103e2 0x2ac40f888a084cf 0x231c0d482c504fe)) (q (w 0x99c2638649916a 0xbbc0b8849512c6 0x25443a48637000e 0xb1415b426781be) (w 0x1c444b188a907e6 0x99c45d827f122e 0x31fa133c0df12a2 0x23ec45e87a184fe))) (q (q (w 0x222c0c147a391ce 0x494698836105d6 0x11fc03185a3063a 0xd2c2ce853b1abe) (w 0x1d2413c855d05ce 0x18040f8801e8307 0xbbc0b884950c92 0x99c31286270306)) (q (w 0x37c3a489510f46 0x199200fc637000e 0xfcc13f82c5122e 0x60c00f88bb1152) (w 0x1e8c13386250c4e 0x18dc00380df12a2 0x1d5c2e48934803f 0x60e24a84c703e2)))) (q (q (q (w 0x264c3a581f105fd 0x12540c188c704fe 0x1eac44a417182e2 0x9fc48b871103e2) (w 0xbbc4a881711176 0x37c3a48637000e 0xcb445e4171803e 0x23e42c4842d04fe)) (q (w 0x7c0b888e711e6 0x37c3a48637000e 0x7e31b80070666 0xe601c803b0581) (w 0x230206fc23b0365 0x11fa0b8c8bf0b0a 0xc220c1c4851606 0x72c0fd41b384b6))) (q (q (w 0xb1c4b941cb84e2 0x212443c894484cf 0x52c068431d9026 0x49c00680b90366) (w 0xccc01440b98532 0x231c1cc88bc8053 0x225c57a889a81a3 0x25613f80948297)) (q (w 0xe6617481811009 0x19321f9c23d0361 0x9dc357851106be 0x9fc0df86a686bf) (w 0x306c1bf82a2885b 0x52a151c8f9120e 0x11c15183ab057e 0x14ee0a5889e8547))))) (q (q (q (q (w 0x117c06b873f0c85 0x160c6de8dd08c87 0x10dc1aa42a38546 0xcc4197853d09ba) (w 0xd5600f8be308be 0x156c36884dd163d 0x30400f835503e2 0x16dc4b243558c6e)) (q (w 0x1abc0c082a28c93 0x10dc2858513090e 0x2c7c198832f0a7a 0x18cc312845f01ae) (w 0xa8e1aa832d003e 0x1384373832f0a79 0x18cc00f82a309ba 0x30631b80c106aa))) (q (q (w 0x30400f84df0051 0x151421185488053 0x107c20d85428183 0x152444385428547) (w 0xc1e493830686ab 0xf401b8a950765 0x19960c4847d12de 0x3472353cc7511e1)) (q (w 0x2a5463e46d18bf6 0x62423e896f007a 0x145c28d85190c56 0x36543e646e78052) (w 0x155c0e685488e93 0x150c13085fa8eaf 0xdc3fe47a38a92 0x146c5488ab7007a)))) (q (q (q (w 0x243a3d5c62b0a32 0x23c448489031b4a 0x1e36319878c8fa7 0x145c37385570cc9) (w 0xa431585190a36 0x240407d8a5a8ccb 0x37b445946e791d2 0xa23fec907118a)) (q (w 0xe5449247ab8f56 0x37746eb8a910fff 0x31f2402c7ab0052 0x18cc42948438726) (w 0xd541b9803c90a7 0x249623e847f024a 0x24b601d803d0a91 0x12542638b2f0a95))) (q (q (w 0x1edc01d803d0f72 0x146428d875b0f66 0xc1c1b987a28eb7 0x249418184ab090a) (w 0xc1e496844715e2 0x1ece224829915e1 0x1b44131825f0a99 0x121437d8dd706e6)) (q (w 0x18cc5788ba30606 0x375a12fc7b3060e 0x1ecc12f84470df6 0xc24090892684bf) (w 0x30dc1b682170ce2 0x98c2fd4303852e 0x1514198832a860f 0xa5c6d38303060e)))))))) (q (q (q (q (q (q (q (w 0x1554319802904be 0xf41d9425f8052 0x111413d8b09006e 0x146c28c86650952) (w 0x1554014825f0a2e 0x25ec2a2425f8052 0x24b2181c3550656 0xa21b6c4470892)) (q (w 0xa419883030aaa 0x84e1098b088da3 0x145c3d58665024e 0xa412f86d10c56) (w 0x2bc4705808084bf 0x11f2332cddd0f66 0xa45ea83d110b6 0x121409388048f57))) (q (q (w 0x97c6ee86650f56 0x106e20d8d1c8ccb 0xcb4332841f0546 0x199612f80870052) (w 0x2534192820d0611 0x1e3423d82970952 0x836332829715e2 0x210a23dc5e91301)) (q (w 0x2adc01480c10392 0x97c01485551522 0x11ea3d5c20d0cca 0x8ac25a447b87a2) (w 0x1f4c33b87e30e9e 0x106463e837f18a6 0x7241c986990b6e 0x189c04380850182)))) (q (q (q (w 0x1eac2aa802908f6 0x97c0148665041a 0x40c5e68bc0841b 0xfbc28b8087064a) (w 0x20409384850312 0x18ac014851b0a32 0x40a115c25f041a 0x40e25c821b029a)) (q (w 0x12141f7822b158a 0x145c04081270312 0x83431585190a36 0x536014825f010e) (w 0x150c242839508a5 0xdb436885df0546 0x836014814d0a9e 0x1b4404285df0d31))) (q (q (w 0x5342a7820d153a 0x84c0c4420d8052 0xf1c0814213824e 0x84c2428ac5010e) (w 0x145c3ad81270312 0x214c106862b0a36 0x40e014814d0a9e 0x1720a6c63317c5)) (q (w 0x1abc23e420d8c4e 0xf442f482471bba 0xa9c35c421b88f6 0x1942115c77f0a56) (w 0x7be22f83b703de 0x117c1db80d7008d 0x150c20c82478e7e 0x12140938081072a))))) (q (q (q (q (w 0x97e6ee80290546 0x1214196841f0835 0x6bc3ff8dd7024e 0x5346ee825f0a42) (w 0x40c368821b010e 0x10dc421414d8052 0x72423e81af888a 0x53400b80c10546)) (q (w 0x155408180290da2 0xa4081820d0052 0x11f4313835e829b 0x187c30b82390d5e) (w 0x153c2ef843b0546 0x40c01486d1029a 0x2040d78188829b 0x155465b41898052))) (q (q (w 0x84c03f807d0bf6 0x18ac31289ef0312 0x53428b851b0a32 0x34920c4c1030052) (w 0x53431281890a9e 0x1512081c0290206 0x15120a6c25904ba 0xc0a0c4c25704a6)) (q (w 0x10942a141af8aaa 0x40c181820d8842 0x84e01485550052 0x86e4638b391141) (w 0x84a129cb5b0ce9 0x152a109c10302da 0xf212bc32b060e 0x193432580ed0172)))) (q (q (q (w 0x1464315873f04ae 0xcb401485170a36 0x84c312810309ba 0x75a05cc0290aaa) (w 0x10942a580ed93de 0x40c27884ef0842 0xa4109851b0c4a 0xcb401485550172)) (q (w 0x84c3128d248173 0x95e01480b90a9e 0x13c427781d719cd 0x1894081825712c6) (w 0xa405c82130a36 0xa405c854f1352 0x40c0b682130c4a 0x32da081c3330173))) (q (q (w 0x145c2fd42138bba 0xec03f892d0a96 0xdcc1aa403b807a 0x10dc0f742578546) (w 0x26ba0f7c0c10726 0x356212ec1cf05c2 0x153c109425f8bd6 0xc962738a1e8427)) (q (w 0x42195c77f13f5 0x20ca1aac4e709d2 0x1624485435f86e6 0x34cc465439591fe) (w 0x146428d807c878f 0x48e09181828837 0x7d2229c42915dd 0x146c03f447b8ab2)))))) (q (q (q (q (q (w 0xc4446844b98a32 0x1f409444ef920e 0x2f92094c0650792 0x331443045eb85ca) (w 0x1b460e78cd28ccb 0x18e23adc75d1139 0x1fcc52b41a7834e 0xad446847ab8706)) (q (w 0x145c2ab825e856b 0x1ede01886c28f67 0x2ef23e9c2c91231 0x34dc19987f38dae) (w 0x1df627484e70efa 0x1df23ffcc0f1795 0xeca3bec33b0672 0x1acc5e54805984e))) (q (q (w 0x84c00c863313de 0x2ef4175898f0f3e 0xf43be80290206 0xcec0078355001a) (w 0x2012359c4e909ce 0x1f641bf87770aaa 0x27445218b691292 0x263c00c879f0d66)) (q (w 0xf43be80290426 0x34715800f006e 0x13a419d835505d6 0x2502109c4bb09ce) (w 0x18240f08225189e 0x281c0cb858515d2 0x2cf466687bf1382 0x350a0cbc6390f8a)))) (q (q (q (w 0x72406041e18992 0x2dfc1b642258a36 0xdb65158bbc86ab 0x139e01a80311681) (w 0x13a64658c111175 0x1ace60a89c515d1 0x12643bec7f31a6d 0xce450f8333067a)) (q (w 0x247a3f9c33b0426 0x278c0f081c510ee 0x267449f87bf1382 0x33343de8a4912ce) (w 0x18e43e28b3d0b72 0x2ae1c680aa838b 0x115c2df84c90d69 0x1cc43a0838f06b6))) (q (q (w 0xe0c34380050d16 0x245c571828f051a 0x23cc4228875101e 0x1e7a002c793140e) (w 0x340088e1d038a 0x34dc3808e2b001e 0x239c00288cc86b7 0x5c405f8196800b)) (q (w 0x24fc27489e3038a 0x1efc4e086010b72 0x18e43e289671c3a 0x1a7c16487b4817f) (w 0x21e440986810b6e 0x22fc19988cf050e 0x11a400280bf0672 0x1ef452489310f7e))))) (q (q (q (q (w 0x1f144b3835b0802 0xcf419980070c72 0xcec3f982130672 0x2fe15a8a6e800b) (w 0x2fc54782410d01 0xce41998007000a 0x1619d82130fe6 0x230205fc8151175)) (q (w 0x38945ff41978592 0x279464084e8838b 0x22fc14388ce8483 0x18e43df89170482) (w 0x1bfc0c881dc8483 0x1412081a683bb 0x230a0d3c3390666 0x23fc48285870942))) (q (q (w 0x234c5c483391216 0x69c4768333000e 0x1a02002c213000a 0x1a7c4b541a78426) (w 0x6e45fb87470156 0x3c71587010592 0x4e469b8bbd001a 0x24c452489e3067a)) (q (w 0x1f143de89c112ce 0xccc19d86390f7e 0x69c2f385b70426 0x1453f8339000a) (w 0x6540eb41398426 0x23546a088d0834f 0xad62e186ac8483 0x2eea120c2411195)))) (q (q (q (w 0x212c226435b8176 0x1a250c9c11416 0x1419981391716 0x4a41eb40058426) (w 0x340c18acb001a 0x4a431581ae8253 0x84c50f8011001e 0x1408180290676)) (q (w 0x60e1438af68273 0xa45c5833d0271 0x384a002c0050426 0x5946db862712ea) (w 0x4e600284a516e6 0x514240897506f1 0xccc00681771622 0x31419d84df064a))) (q (q (w 0x51609c8005094a 0x1d7c31382fd1621 0x1294062841f08fa 0x24aa062c00509be) (w 0xccc0638d2b06da 0xcec00284df028a 0xccc1ff41398272 0x1c7209cc139028b)) (q (w 0x3c3cf41778b2a 0x1df20d7c011001a 0xce419d8333067a 0x4400781288427) (w 0x1442094c00509be 0x1426f875f0282 0x50620c841f010a 0x19543408e0d0536))))))) (q (q (q (q (q (q (w 0x1426f82130272 0x50434041398666 0xa6e09c84988283 0x161c57487ab0a49) (w 0x137c06280c685fb 0x502062c325000a 0x234c1438af7090e 0x161c00284df0666)) (q (w 0x23fc30080c51216 0x4e446181390536 0x383448240c58672 0x31614d8139018a) (w 0x2ed2063c0110795 0x1fd430c4139886e 0x29fc10941418b46 0x84e062800509be))) (q (q (w 0x1426f84550189 0x15542a440c58426 0x2a6409488870c56 0xcec3238103067a) (w 0x137c3408029064a 0x2302002c0c5000a 0x54c15c40c5902a 0x84e2dd8d708253)) (q (w 0x114214dcd331191 0xb9c32942b98a8e 0x10642128512864b 0xa1405e82ac86f3) (w 0x2d045f440bd85aa 0x73413781fa8797 0x6ec5b1878087ff 0x137e31c890c88ab)))) (q (q (q (w 0x23fa028c00500a1 0x13a648288f7127e 0x13c22cac3fd0965 0x7ea276c4ed000a) (w 0x776172804503ba 0x367c37f81c90361 0x168e022827905ca 0x5e42d1823b06c1)) (q (w 0x9e46cf86ff05d6 0x8ee02282e507fe 0x7ec0fc82750361 0x1b0c000838e83f7) (w 0x1a4439a845908ae 0xffe0b584ec8003 0x2242151c2a307ad 0x235c45b88cb08ba))) (q (q (w 0x9762ab825c87af 0x189412e445d8a2e 0x155c326425d8c52 0x19a41918a588b47) (w 0x122447743238cd6 0xab22e1cabb11c6 0x1c344a781e901ea 0x1dec3c289310d36)) (q (w 0x169c52c40f584fe 0x18cc41241e98cda 0x191e2c886928c57 0x2a4a079c0f301f9) (w 0x162446e46918312 0x215c487469391c6 0x1ab65f688c48d37 0x11fc241841d07fd))))) (q (q (q (q (w 0x20465b43ff9ad2 0x106e28d841b0972 0x1b0e48784c111c5 0x12f446380051171) (w 0xa9448b46ff898e 0x222238ec9e5150e 0x22e2398c86d000a 0x1d0600287358672)) (q (w 0x193a3afc45f01ad 0x1254487477d8c66 0x18c1088c468f3f 0x117c2ad8cfa8f57) (w 0xe431484c48fe7 0x44007800d05ba 0x9fc11a87008073 0xe469b8bcb058a))) (q (q (w 0x25cc1b68702846b 0x19340d482e90ef2 0xb1413f82350a9e 0x1d9401c8d371796) (w 0x8d60078011001a 0x6fc380854f0e91 0x262c381893117ee 0x189431989d10352)) (q (w 0x2f2c162803d046a 0x44006800f0eca 0x253a11ac0391a6e 0x122434444c588ee) (w 0x1fcc0f88e2b0ef2 0xe469b803d006e 0x21bc0078011001a 0x8d611a8d7d0172)))) (q (q (q (w 0xdc11a855d13a9 0xbac008800f001a 0x122425e8b38846b 0x7c471587790e93) (w 0x3401e80370fe6 0xe469b800f0022 0xe611a800510de 0x379211ac657122d)) (q (w 0x265a3fac03b173e 0x30040d748058e9e 0xe400c82eb131e 0x44007800d007a) (w 0x2b34690480f84fe 0x1164298896b0f76 0x1e643f187e1149a 0x443a387290cea))) (q (q (w 0x1a7c263800f001a 0x131c33a87e308e6 0x155401d48139afa 0xec40987008077) (w 0x3400780110072 0x35f401d87010b82 0x3400880390032 0x13b4590403b801e)) (q (w 0x2c1a409c03b09e6 0x1fbc1898ba51736 0x3400c803d006e 0x2ee23f7c011001e) (w 0x6841d885a507ea 0x30820d0c03d006e 0x1a042fc81a1088a 0xe43f787b913ae)))))) (q (q (q (q (q (w 0xec00284f309da 0x3c00688130a5a 0xaac3b241a18022 0x68423287790666) (w 0x12f4008800f001a 0x68601d800510de 0x2f2a155c3390f75 0xce44f78d37101e)) (q (w 0x1c042aa85490c4a 0xf4175803b0342 0xee0078011001a 0x68601d845f1c55) (w 0xe43be85550a79 0x6fc03c85308a7b 0x2e7203cc3db0e02 0x1e22fccd4f09a2))) (q (q (w 0x2f2c69b877901ba 0x191417382dd05d2 0x643b6853d0586 0x3c00680110072) (w 0xe43fa8d7d0342 0x684007800d0022 0xf401b89b480f3 0x14f60078011001a)) (q (w 0x1ee44eb8825035d 0x1de407a89fb16ce 0x34dc1cc82c5037e 0x1d7c5e583390352) (w 0x4401c8019006e 0xe6380800f001a 0x155c5e5880f0555 0x68403c853d0072)))) (q (q (q (w 0x38ac008800f001a 0x252c0f440398076 0x1e64db8bde8077 0xe462f87c10c71) (w 0x6865f1836c81eb 0x6c20f4c5530789 0x110c2af81f70412 0x82601b8de504f2)) (q (w 0xf8c2178ccb1251 0x641898ac10c0e 0x1d1c01682eb03d2 0x26dc3e28b3d007a) (w 0xe462f86390f7a 0xb6008800f001a 0x7a631083fb070d 0x17ec13c84430486))) (q (q (w 0x19d426d84d9005a 0x8242ac854b0b6e 0x195431c87bd136e 0x3401e803705d6) (w 0xe462f800f0022 0x17ea016c67309e6 0x15642a58763151e 0x19cc01e82eb01ea)) (q (w 0x3401687b9104a 0x16b207ac00f0022 0x1d8a104c2790abe 0x2d4c3de84d10342) (w 0x17fc10480190c72 0x1ee441280f50e02 0x44007800d005a 0xb6339803918be))))) (q (q (q (q (w 0x317c07ac2d70c71 0x3c00680190072 0xeca00cc7010022 0x9e4221855f03d2) (w 0x68452080188343 0x3401e803705d6 0xb4312800f0022 0x34dc32b87d28033)) (q (w 0x3400c8d7d0672 0xe462f8011001e 0x110c2af83b6805b 0x3411a87be806f) (w 0x317c31c800f0022 0x122455841a18072 0x8d64db89dc83d3 0xaae31e82438f7a))) (q (q (w 0x35f216bc9270ce1 0xb471581a11442 0x317c31c87bd136e 0x287462f402d8072) (w 0x8c40fb43138072 0xf428b87cc83ef 0xdb6008800f001a 0x1ad201dc03b0645)) (q (w 0xa14345887b1c42 0x103429b43878506 0x1eea1ccca3d0b9e 0x44007800d065a) (w 0x5cc0ad8882878b 0x24cc15e828b0512 0x17441e282cd037e 0x1d1c39483130cf2)))) (q (q (q (w 0x24c44db87c512ce 0x6846be86390f7a 0xe462f802d1796 0x317c01687fe82b7) (w 0x56c3b241738072 0x3c008800d02e6 0x56c1b6870082b7 0x154406341738b6e)) (q (w 0x152c0b981af0b76 0x1c0401e82eb0b6e 0x34008800f02b6 0x8bc34740c78626) (w 0x5ce15682a90276 0x3401e85d50f99 0x56c380800f0022 0x31c0d08d7c801b))) (q (q (w 0x462c78bb6801f 0x310201ec04506e9 0x3a063c66d095e 0x2eb444041a18692) (w 0x22ba0d7c85d10c2 0x29fa15ec89b175a 0xcec00782cd89c6 0x253c41a42eb867a)) (q (w 0x3a189c0310066 0xdb61a383490da2 0xde2308045006d 0x115c0728073071d) (w 0x145c66e407388b2 0xdd6221851081cb 0xe3e2f085df001d 0x17aa1e2c4631319))))))))) (q (q (q (q (q (q (q (q (w 0x185a206c18108c2 0x243a217c5a10882 0x27943cf84638cb2 0x150a257c8f10f7e) (w 0x1fc00744d98ae2 0x241203ec07d0102 0x122445d407f8b76 0x111c03e40819172)) (q (w 0x5a46bf44db8892 0x14f6198800e8a6f 0x35fa12dcb8d04b6 0x123c57d45a182d6) (w 0x174648388df1386 0x145c1f8810f09b1 0x17ae2c289b289b3 0x181e45085bb1131))) (q (q (w 0x146c0e88beb0a89 0x6b40fb847483a3 0xcf419d815a835b 0x122c4108bb682b7) (w 0x85e10b8e2e83ef 0x225a133c27f04cd 0x1f8c3a78997175a 0x236c47d84c10cf2)) (q (w 0x13044cc447591ce 0x223c45085c104fe 0x9e423a8bad1136 0xb9c259814906c2) (w 0xff41908333065a 0x12c431989ef1782 0x2cdc20246458206 0x195e078874f149a)))) (q (q (q (w 0x195c3f186790435 0x3c42438333065a 0x40c1998bf90c8a 0x9fc5fc89988c8b) (w 0x23c447588bb0b82 0xd8413c84750c8a 0xcb417384b30292 0x2f041fe83210666)) (q (w 0x40c258863313de 0x2eb459c889287fb 0xccc1fe88b917f2 0xff60818487065a) (w 0x3da23acb391129 0x331a07bca071382 0x80411044b18b82 0xf0c2c289f112fe))) (q (q (w 0x102c34586f50e76 0x11bc2368ccd014e 0x1f943958793167a 0x387433a818b0fc2) (w 0x28942e08a270d72 0xe0c1c2802308e6 0xb9c2b08d4c814f 0x88624488e48317)) (q (w 0x20aa1e1c2e90ef9 0x102e22b845b097a 0xd0c239c16d001d 0xfc41ea46458d02) (w 0x15fa32bc57b0b02 0x14f2338c57b083e 0x3432347c5db0bb2 0x148c05e82b1027e))))) (q (q (q (q (w 0x29d406482d501d6 0x1efc50580c90b26 0x31ec68640bd9592 0x176c00740eb8d52) (w 0xfcc30d45238bb2 0x9c40e5847b073e 0x154c2a58ce7001e 0x26bc6b9851b039e)) (q (w 0x73c2a98d6902d2 0x72e14c807c82d3 0x912138c4e5001d 0x17a122c36104aa) (w 0x138c138429988ee 0x2ee4507866a84e3 0x11de0b684ec873f 0x2cda027c04f15f1))) (q (q (w 0xb2e06e82cb167e 0x11ee33685950cd5 0x138e0c084610a29 0x3282272c32716d5) (w 0x18722cac4610302 0xce41a788b50c92 0x1654243830b0e72 0xcd419b800f0876)) (q (w 0x1f3a324c8b3111a 0x1abc5b288a700f2 0xcb413b88b5114a 0x22cc32483610672) (w 0x22340c08595090e 0x13962728a5880f3 0x22340c0859500f2 0x22d40ff88a480f3)))) (q (q (q (w 0xb5403c8339065a 0x22b203cc2c317f6 0xcb45fd46498b12 0x229419c812c8d5f) (w 0x1e603c8bfb0d5e 0x1d2357c33d001d 0xf3203ac8691072 0x273c319864d06b2)) (q (w 0xd6631986690cd6 0xe5c6028bb30435 0x272c36f81f1080a 0x24bc35c86bd0fc6) (w 0x24bc4cc821a872f 0x17741c78bf90662 0x146c6cd421b8b6e 0x187c1cd8aff0a96))) (q (q (w 0x2a5c2438c530436 0xd642d5894d0b3e 0x235a10dc6330c96 0x26a410d46d18502) (w 0x389c17f421b8c66 0xdbc57846f5916a 0xecc13e8b29088a 0x187c2db84231332)) (q (w 0xcbc198800f0872 0x2fe437a8047072e 0x121c2d4858308ca 0x192c2d5894d152e) (w 0x86c4d5859f0c66 0xcec007421b86b2 0x258c10d8a83067a 0xd4c326421b8c66)))))) (q (q (q (q (q (w 0x229210dc21b0c66 0x6a40f4436f8502 0x28c410d8a8c872f 0x226210dc63306b2) (w 0x22fc46788ad0596 0x108e291861c86b3 0x19c03184b31c59 0x2de05b836080c7)) (q (w 0x1392259c4ad139d 0x156c10d45078a0e 0x1bd614086bc8437 0x1c0646489971121) (w 0x225c46d899711cd 0x7a613f81e88e53 0x231a29dc53b1141 0x23c447288a103d2))) (q (q (w 0x13fc5b18b3683d3 0xcec1a2800e8e8f 0xa640f14763943e 0x12e412b41e39132) (w 0x107c2fd826b0106 0xd7c20d82a284af 0x8fc336425784ae 0x86c31983f10b62)) (q (w 0x146c03e426b9516 0x83410c42a38a32 0x300445a4219810a 0xf5a1afc9031212) (w 0x3c1c48b35025a 0x6740da82190f46 0x37c4d481d1043a 0x273c1fb832713de)))) (q (q (q (w 0x18c4223807d0cda 0x2e45458b83171e 0x18cc151826b000a 0xa42aa821b0052) (w 0x210c02e84f081bf 0xfec1fb8cab13de 0x19b459989cf12ea 0xa400286331516)) (q (w 0x314a06fc0df0892 0x37c0cec0290c66 0xd840af89f281bf 0x36fc60088a482bf) (w 0x226a0e8c35f025a 0x24bc0e842199a2a 0x57c16e892f0432 0x2a2c4e7823913de))) (q (q (w 0xa400280b90c66 0x12944a684870436 0x37e0ce80df0952 0x19da0afc9a5113d) (w 0x26dc0cec4c70d4e 0x7466e1865b0f9e 0x373444f875d1189 0x1f8452689e51002)) (q (w 0x37440e886790fc6 0x243c3cf818283a3 0x74447888d7118e 0x370c3ae41839ba2) (w 0x141e4825683a3 0x72418385448433 0x155c002807d044a 0x345210ec0290546))))) (q (q (q (q (w 0xc44112c8911b6a 0x95c1d388d484af 0x73c2db892f0306 0x60a135c5491066) (w 0x9aa0c1c92f04ae 0xa8c2ab80b90722 0x37c002821d0052 0x21456a81ee84af)) (q (w 0x1405c8dff0bf6 0xa42ab82190546 0x7bc1c8875683df 0xa410e82570546) (w 0x7bc1c8883283df 0x7be0148557043a 0x48a0e1c20d0385 0x48e2248015010a))) (q (q (w 0xe4c06081ed0765 0x2a4455b8123001e 0x27bc312875f0386 0xa42ab800501be) (w 0x48e13781ef0892 0x235444f81d11189 0x2b141ff41838306 0x36440fa80090362)) (q (w 0x37c0c181cf052a 0xa42ab80050172 0xb9c0f784490026 0x3a004c75f0246) (w 0x11fc23e8a8902ca 0x20dc3af834b0b3a 0xb9c13c86250c4e 0x37c002800912c6)))) (q (q (q (w 0x572004c0290aae 0x314c02284650382 0x1cfc06f800503e2 0x2601485570012) (w 0x152a05cc6ff1175 0x4cc45a4123871e 0xc0a099c5611212 0xba4645415d82da)) (q (w 0x60e2aa873e82cb 0x25120d8c27f18e5 0xc3c64e86f7022a 0x1dec0de843108de) (w 0x264c3c486e10e1a 0xa0456686f50c46 0x70624784d10352 0x205c0e0832d08f1))) (q (q (w 0x241c47a887d109a 0x242445782e90efa 0xce40b28465175a 0x6fc1628ca88383) (w 0x1aa43518041057a 0x1f542cc859b0166 0x245c35c8af70dd6 0x205c3198907091e)) (q (w 0x9b2020c27f10fa 0x79467a81bd0732 0x1bac38887890fc2 0x10432741bd837e) (w 0x23d407881c11182 0x106174846502ca 0x594020802911bd 0x70600288de8083))))))) (q (q (q (q (q (q (w 0x13ea0e1c71d089d 0x30720e8c137027e 0x7046d941ed845e 0x23020e0c4f3097a) (w 0xa0413f88d1065a 0x3c2f4869883df 0x72e14b81ca83eb 0x1a0a10cc25f03e9)) (q (w 0x1f843a789e50cb2 0x22d210ec6750fc6 0x95e46b88a112b6 0x23c212fc4951585) (w 0xcf401c426b8f3e 0x9b619d86810bda 0x226a14bc48f0d11 0x12f447742a38082))) (q (q (w 0x11448942bd91c6 0x4e00980ee8607 0x1f200ac015019d 0x2bc03e40cf852a) (w 0x3be093807c815f 0x1f2066c0cd00f9 0xa4c067407d823e 0x47e37d80de819f)) (q (w 0x2d22093c911019d 0x387408e429395ea 0x3ce079844e823b 0x32ec401886902e5) (w 0x18ec3df8a0b140e 0x18cc46982d304fe 0x149c46a81df15ba 0x2b7431d87bf140e)))) (q (q (q (w 0x18cc46982d303be 0xb34157429591aa 0xb3619c88b6855f 0xc1e5a380bd1a5d) (w 0x3ac35f872f00e5 0x14a42c986470706 0x32ec16981a91a5e 0xc1c39284c70186)) (q (w 0x32ec16688d7189e 0x200c434883905a6 0x1efc50589c1140e 0x1ef452487c50dde) (w 0x1ce31988d30c72 0x3ae14280c30559 0xe0c0758ceb0b65 0x20e458785290c8e))) (q (q (w 0x18cc469880310d2 0xab65058a0711aa 0xab441c8d6b0571 0x18e43df89c1189e) (w 0x21a446a863311a6 0x234c31c87bf1566 0x2332156c8d50c66 0x18a46c882c1195e)) (q (w 0x29243e2896718ba 0x234c16186390f7a 0xce446b434b8c66 0x229445b834b0733) (w 0x232c15688cb00e6 0x352c006407391aa 0x233c19a859f066e 0x23346b088c9016a))))) (q (q (q (q (w 0x234c31486251b1a 0x18e43de89b70c66 0x2354465863311a6 0x34ba006c39911a2) (w 0x147c1588d0d045e 0x35440d242ad85a6 0x8a611782290552 0x20e41148ceb1a19)) (q (w 0x282c075880310d2 0x32458c82298706 0x21a441c8529055a 0x1f143778a071006) (w 0x18fc3df8a0b01d6 0x270460a8c4f05a6 0x2b74169863f0f7e 0x234c039800d114a))) (q (q (w 0x232c45b88d50c66 0x1ce4e081c2801b 0x70e00686371329 0xab62668b1709f5) (w 0x235a158cb1702e9 0x22dc19c88cb1442 0x7c455f8aec8697 0x1d3c4f28ac31122)) (q (w 0x36d41a587e30fc2 0x3432a81c311a6 0x322c466400d9196 0x22dc17181f108f2) (w 0x92a0e1c63311aa 0x2b0c3a787d519a2 0x3445b81c31122 0x2ef20e1c63311aa)))) (q (q (q (w 0xe4c285869102c2 0x1fcc22f84430f2e 0x5862a78625008e 0xa416e845f1911) (w 0x22dc0e1848f1192 0x70e31988d5001a 0x92e1a485e31779 0x70e45b83390385)) (q (w 0xd1c138824b0d01 0x379a125c00d116e 0x71c37842e39872 0x21a403a88830dca) (w 0xf9c32c40759006 0x1efc4f2849d13a6 0xf9439243498c7a 0xe6624f8d1e8697))) (q (q (w 0xe9e49787d3116d 0x98c01643c98672 0x2a5c04e842502da 0x18842cf85ab1462) (w 0x9e4221855f0412 0xf5e1f487f0805b 0x2ffa157c33d055d 0xcf45de43e5925e)) (q (w 0xfa61388a1f07cf 0x86c1e4c3c911a5 0x224420c876887f7 0x248a1ffc9830d02) (w 0x24fc34f8b3709a6 0x245c4b38a490516 0x18fc3df87c50f7a 0x16e44018869059e)))))) (q (q (q (q (q (w 0x106646488cd119e 0x284220dc4611121 0x10644488461086e 0xfec4688401000a) (w 0xfa41f383ff11a6 0xcec19c8271116e 0xf9c31983c887cf 0x11e43be88d48793)) (q (w 0xf9e17481f108ca 0xb32157c2af0791 0x11941e143c9836e 0x12ec1e488910787) (w 0x18445243c984da 0x1c043a8896116ce 0x232c10d88d10786 0xa415783c9119e))) (q (q (w 0x35c5008ae680c3 0x26400842af933e 0x89204cc4bd091e 0x23442ad89a9125e) (w 0x224446a84f30132 0x89422f88ca844b 0x18446a82af08ca 0x70a030c0291192)) (q (w 0x7c4468422596ee 0x2eb445281c3031e 0x275c24782251122 0xa446488cd00c2) (w 0x1841f388cc80c3 0x8964978d14831f 0x1f22157cadd04cd 0xae433c80d508d6)))) (q (q (q (w 0x1f8c3a5870304ce 0x1ae44c986230922 0x20e449782250192 0x63c44882b310d2) (w 0xa4464806111ae 0x18cc012849681ab 0x233422f899f05ba 0x9606a88b700c2)) (q (w 0x1f8c3a780a70899 0x29e26084890962 0x235c053841511a1 0x3445b88cd05ba) (w 0x18401288cb01aa 0x2322012c0291192 0x2afc0d84061823e 0x17445281610386))) (q (q (w 0x2e7c46a873f0ebe 0x232c243802508be 0x117206ac0250aaa 0x1846da4161824e) (w 0x18606a84f30912 0x22da06ac5550a89 0x1c344d48963055e 0x942a78ac30eaa)) (q (w 0x63e03084651122 0x24c40c788270385 0x11944488ac30e96 0x344c385418f80c2) (w 0xb7444888b704ce 0x6c3298add05d2 0x63c012854f00c2 0xba46458024831f))))) (q (q (q (q (w 0xb1c5ba8ac2844b 0x29e41598061125e 0x11da030c2251122 0xb743294225883a) (w 0x15540308198855f 0x9603081c3004a 0x18940e782d9135d 0xd2c56c40618c52)) (q (w 0x1efc50389c11416 0x666064863d1676 0x110c348838f0d31 0xcd40fa41c38c4a) (w 0xae645b8625066e 0xcdc46781c30865 0x234c03082b915ba 0xae600688b7004a))) (q (q (w 0x9446982b307c9 0xa4215cc2b90697 0x24bc48c4291804a 0x11346498d0e8793) (w 0xd2c00643e7889e 0xb361a582cc87d3 0xcd41bf81390031 0x118419b88a508a2)) (q (w 0x235c1d482d30542 0xd2c45b8bff059a 0x18e43df89c107d2 0x234200cc02511a6) (w 0x144c10484bb16a6 0x94469843706f2 0x4e419b8bbc8273 0xe0c02c4139866a)))) (q (q (q (w 0x2244064891501fa 0x200c41c816f0302 0x106a02cc02511a6 0x16403a8139045a) (w 0x22dc3cc83e9114a 0x2ffc14282830696 0x261c3e386cb1492 0x18e43de89b70032)) (q (w 0xae446682cd11ae 0x8a202cc02511a6 0x14a41c287250196 0x1640cc8b450352) (w 0x270450586ef0032 0x18e43df87c5140e 0x9446988691072 0x22dc497895c8033))) (q (q (w 0xb4c31d87bd1262 0x158a02cc02511a6 0x6401281df0a5a 0x92c5ef88d680eb) (w 0x1ef44db80590566 0x1d429680511192 0x234c00c82d30c76 0x12c44644059804a)) (q (w 0x2344012852d00a2 0x1ef44db80190abe 0x1d416688d680eb 0x234c31c8059114a) (w 0x35ec6224059804a 0x269c082803f074a 0xb6c19b84610302 0x195414a88b7001a)))))))) (q (q (q (q (q (q (w 0x18d446788910176 0x2d9c65d83070e4a 0x21a441c8add05a6 0x189401288d31006) (w 0x15444688559114a 0x281c00c8059119a 0x1bbc3df8a0b1382 0x1e3a006c2910f8a)) (q (w 0x175431280e50282 0x15e420e815a8033 0xfe31285d70d02 0xb2418c8bc513d1) (w 0x9fc67a405984fe 0x279c05940758592 0x173c40841058c72 0xc141384139947a))) (q (q (w 0x10e430b41999422 0x105c5c442298aa2 0x2262125c5dd0c2e 0xb4444f42918b12) (w 0xb4432442959166 0x3a14ac2950522 0xe5215cc335066e 0x22cc166c2d303e2)) (q (w 0x1922182c2951ba2 0xc1414a8dd1059a 0x21e417188f2852b 0x23a2166c5890b36) (w 0xc1e26383058b12 0x18621a5c38f0c35 0xe961c7800f04e6 0x921f4c38f1a8e)))) (q (q (q (w 0x140818009025a 0xffe247807287f7 0x23ca079c0c901e5 0x2f5c2ff44018b12) (w 0x8a400744158c32 0x106e1c982b88833 0x8a2219ca290c81 0x160c15c82298bbe)) (q (w 0x9742d14447908e 0x1544423444985c2 0x11ae4978ad288bb 0x1a4a23bc27f1791) (w 0xc1c4fb447989a2 0x195435682c90d36 0x211c22e83e9088e 0xe92183c0050b06))) (q (q (w 0x222c148424b8496 0xb0c14a82cf039a 0x26c3b989ff0c7a 0x1ab4139861b0852) (w 0x1a6c1838693088e 0xfa418286550496 0x211c1c7858308ba 0x211c2c1838f0832)) (q (w 0x1a6c23b85d2839b 0x1ef44db8931067a 0x162442488790c76 0x18042c18d75052a) (w 0x111c356852d108e 0x7340a8845d0caa 0xe842db89ba82a3 0x177434d84470d5a))))) (q (q (q (q (w 0x54632a884702a2 0xd0c0e6c2710d01 0x18940c481cc8497 0xa4416180268313) (w 0xc440c483c50d82 0x92c497818f091e 0x18640028693088e 0x5441ca854f0b06)) (q (w 0x1912013c8470caa 0x63a0c4c763082e 0x9c1828189191a 0xe542a785830c2e) (w 0x9e423865502a2 0xc4422386d30d59 0x1cfc14841898caa 0x153c64683050312))) (q (q (w 0x211c32a8151072a 0x211c2a7873e8313 0x92e32a8151072a 0x324167c7531385) (w 0x1a4c13f824b0522 0x9422386ad0206 0x19540a883950312 0x1dcc526805e8497)) (q (w 0x195422386ad0136 0xc1c0818692860f 0xc1432a8151072a 0xc1e32a869b0522) (w 0x19540a884650729 0x9412583070dfa 0x160c30b84290312 0x211c0a883950a9e)))) (q (q (q (w 0x331a013c655004e 0x16dc0c4c9170fc2 0x9c2ee869b0497 0x1ab4423869304fe) (w 0x92183c655088e 0x76434d43a18206 0x195442380270bba 0xa546058648804f)) (q (w 0x1f8c38383070012 0x5441ca827f004e 0x9e32a84470d5a 0x9c148873f07f5) (w 0x5441ca854f060e 0x3822013c655108e 0xe0442341518876 0x186429987bc83b3))) (q (q (w 0x1a6c00782730c72 0x1402884e109ba 0x18dc01385830caa 0xa52183c4bb108e) (w 0x18ec18582c313b6 0x2cc43e787bd150e 0x110c23081990d36 0x160c32a83070d26)) (q (w 0x76425d8181108e 0x144219869283b3 0x160c30e86210b6e 0x195434d8637004e) (w 0x1002183c84704f2 0x110c18343a5804e 0x76414882d5108e 0xf162218ade860f)))))) (q (q (q (q (q (w 0xe9470e8a630599 0x14430b42cd804e 0x135c33b86930b6e 0xb3459886370b06) (w 0x1efc0ec82910732 0xe943de89b70272 0x18ec3e289670d36 0x110c0138655052a)) (q (w 0xf12028c847060e 0x123c5a3429584f2 0x1434981d90522 0x1b3a028c65500a2) (w 0x54c05286a505e2 0x13ec70f891708de 0x8bc395845903a2 0x279452487770cba))) (q (q (w 0x122c3df87bd0f8e 0x143498639097a 0xc1453185990caa 0x325427f41d180a2) (w 0x1d0c71141d9956a 0x133417186b10936 0x7664c3808b03b2 0xb8c24d81370cb9)) (q (w 0x166c43c81d9162e 0x166442386010b12 0xe9404589e514c6 0xc1432a81d10d36) (w 0x26dc3bb8e1d00a2 0x1ef43e389ff12ce 0x18e41d287bf0f8a 0x1425e869280a3)))) (q (q (q (w 0x2c7c18241378caa 0x1441ca84bb026e 0x11e209bc8470caa 0x9c09b869b0052) (w 0x4de32a8051072a 0x2c7c30b8bf10bfd 0x156c22183b508be 0x9c4238583008e)) (q (w 0x74632a8051072a 0x1441ca81f1108d 0x1d7c0e841d98caa 0x1954028839503b2) (w 0x1ae415289c283a3 0x19d412987e30e9e 0x1cc3b841d9891e 0x185c214848f0136))) (q (q (w 0x211c2c181d90b6e 0x9c0148693026e 0x156c32a8051072a 0x211c33981d1060a) (w 0x1ce32a8051072a 0x1a6c1998c8f031d 0x1a4c247884700e6 0x1441ca80270052)) (q (w 0x93429740278caa 0x122c57b40518a6a 0x26e3ee8cc680e7 0x224a09bc1ff0049) (w 0x1dc4ac418f8192 0xd1c1384077837e 0xcec13841d18d02 0xfe41d841d98d02))))) (q (q (q (w 0x28440bf8047096e 0x3c21b83790a16 0x18cc19e8a9904c6 0x35e22f80d7000a) (w 0xf6c585843714cd 0x9b406b864f1a4e 0x76433f81d908be 0x8be24a8ab081af)) (q (w 0x93625885031449 0x42129c3830a51 0xc4404a426393ca 0xa46319899e812b) (w 0x23e201dc6330075 0x155447d42a58d0a 0x2402166c9090996 0xc1647c89070b72))) (w 0x443ea877f1c2d 0x1406b88db105e 0x15842dc88fb1156 0xc1e2aa830503b6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,56826565858341029468610513434333806598),(2,2089179),(3,126458535559288),(4,136904902926505),(5,1062978720179380399),(6,16443195450),(7,13825851550),(8,1711436585461620827),(9,100066498166935),(10,13087506581),(12,74055598840513036239192235),(13,136905372663977),(15,136904634532059),(18,16711630906),(19,15704498285),(20,16711991515),(21,11363757330147246841881),(22,139104395993257),(27,1085491218543354009),(28,136903023509662),(29,1139547610694820027),(30,9187451440589232742553),(31,9408942992007567859815),(32,136905305038960),(33,17717067785),(35,11275534473),(39,572019282264465430),(40,196819494158383),(42,310768716663095302),(43,28253585433),(44,1387177412827471901),(45,136905573605529),(46,136905574113505),(47,1540284404982013977),(48,1103509467558240425),(49,1139543211910054061),(52,13691617436),(57,563009333559517234),(58,14094708658025691275295),(59,33249260320913305530343446),(60,92367097372712),(61,10940022933),(62,873801142919995547),(63,9150665994297548857451),(64,1008926175512993846),(68,486421749064728617),(69,1720444883556900943),(74,1387177408666722329),(75,563009331009093652),(76,563012082338586649),(77,202868419051611),(78,1013431976714698909),(79,188022796754963),(81,131949918642217),(83,572019281996030043),(84,6789122480287914311816),(85,188023401357391),(86,1269909),(87,116011497177237),(88,12215083159),(89,25502392349),(90,1720444883825385569),(91,9335151512109880639664),(92,123157516902454),(94,299615645683275196378770358276),(95,123157517115488),(96,1044962122311262374),(98,131953610137712),(99,1139544861915750588),(102,873787398689071253),(103,13020618931),(104,9372081028507381448758),(106,1121527164602957990),(107,17114800353),(108,13134568184635327643654),(109,56631157612594),(111,139104932937947),(114,1085496718383702182),(115,873798943896707223),(117,169328549068819),(118,75264635322550217545670818),(119,986394983572717723),(121,414361954191351816),(122,69827109462119),(123,15385070996812936118278),(124,508965588677738555),(125,1135035763991068765),(127,572025879401340998),(129,16711901371),(130,8389599261),(133,58492968678424516077076338711212523524),(135,119860459299015),(137,2973746),(139,15121510078609214046209153087049875460),(141,25569517662),(142,3991987215282222468387090580906244691193888772),(143,16980582619),(145,8892375605648435757214),(147,127005875396777),(148,11437233557518980227103),(150,139653010489403),(153,107603770013219705249054845),(155,1121528261094211711),(156,1720571878760570959),(158,100065759141929),(160,8892402629447505428653),(161,136904768422041),(162,140204644991097),(165,8855473066866287550488),(166,1044962122311000235),(168,9408924974859540881584),(170,12618833985101403201556),(172,1261038683667218440),(173,17114447975),(174,1044962122311393486),(175,127248740358068189642063905),(176,1121525515335164073),(177,72846562340430665466871964),(178,16711999641),(180,8892371076209278599337),(184,1080992565644075062),(185,51177793126404014208789260781928710148),(186,1297054836638056472),(187,208915598811213),(193,136904701649049),(195,11437229051169969848345),(196,69826371084338),(197,16980582569),(199,119856968712213),(203,1080963974248136761),(204,77077913394049359506178201),(205,71939794188730202393526444),(206,115461787800179099099455583),(207,136905574121625),(208,140201558466734),(209,1139543212446818480),(210,64473561576994913434204631458702819332),(211,819750801170038951),(214,574472489105044779997573963912),(215,65973382217745),(216,7248207913),(217,846779546229661850),(219,1139544852452007961),(220,170432422928406),(221,188022998654998),(222,566250962322759596926608412179355490615302),(224,131948912320607),(225,9039990091186729394334),(226,123157785550944),(227,10846928735012546469922),(229,13020651699),(230,140203706294446),(232,140203706294455),(234,8781695141208057634974),(235,819750800968704162),(236,17114710241),(237,1080992568865448047),(238,70126183859674299409703065),(240,188022998360095),(241,579401881477849967383246463026),(244,628941247846471753723424473124),(246,2210970832121339823367378396381188),(247,16107044915),(248,16712081561),(249,8892389113699948421276),(250,8671014676765800251550),(251,4612172460519766843466),(253,8560118005452542066824),(255,131952670662715),(256,57491281268285738268900803298793144324),(260,132507124900009),(262,1044962122311393487),(263,71335294173751263377039523),(265,1630372891680661578),(266,186925366124612),(267,1058449279075770522),(268,8671014676765800210590),(269,16980582641),(270,76167935017937678774288476),(272,1144034160576045149),(273,11585046203638290464813),(274,15034212555),(276,132506990731471),(277,231454445961237),(278,188025011429401),(279,4612122898380924157977),(281,1400997),(282,227057674756187),(283,1071985919098699949),(285,8892375605648972652697),(288,9298240000217968484410),(289,207266465456219),(290,8855283933277144285344),(291,1121523865665274054),(292,2515256503451195987853398637674500),(293,131400163090482),(294,572019281995980838),(295,567647814427719473426458640444355564847108),(297,23891304484),(299,76773652491012681285738604),(301,113261241786530),(302,1121531012893302953),(303,186925366124569),(305,1878069771674329179),(307,169328481959961),(309,1144052858850623581),(310,140204444573918),(312,140202833862830),(317,1080987069898670284),(328,139104932790455),(329,115759333264102050484060164),(330,132506990682281),(331,572025878260146201),(332,1400672816533528601),(333,14020507383000996872282),(337,136905304703000),(338,9372081028507380973679),(341,572023679639838776),(342,14094897809208430526495),(343,136904768684215),(344,14094609578827983323160),(346,1612350795918270511),(348,1687735),(349,27917738009),(350,1135030266030424159),(351,68726725247001),(357,423370804257169433),(358,76775977105070229017313391),(359,68725584052244),(363,9335151508813493272732),(369,4650225346454320108307589007117693371809841156),(373,17114685665),(382,7220847338065918208001973361442822),(383,1531363521484275804),(385,7969817691493806317718),(386,9298240005718479437935),(387,623997044287593795009362387051),(391,169328750395421),(393,170436516577287),(394,9372081028507381792864),(398,579387977797812130688010534940),(401,1139544861982859451),(402,136904768684201),(404,76776087785532471647191060),(405,231455587180580),(415,1085497268072218799),(420,68727597539384),(421,72846488539946319787458718),(422,23018790937),(426,71939646596776410562060457),(428,70729023455998728033091678),(429,6789163015433339715605),(430,22885163105),(431,9372026982009156911154),(433,8120729636),(434,1486237360290619461),(435,3763473600043745951748),(436,972878685253345416),(437,66524413354025),(438,1148545463831945385),(439,102265856090152),(440,1085491220020134047),(442,1085491220154384544),(443,1103481972586381366),(445,51681073487897),(446,1044953873959755847),(448,132506252460185),(451,487305453014498292990443134969803402428420),(455,132507192058014),(458,1135043461243666541),(459,3579078208655425085465),(460,563016477633126425),(463,76473745668182069141520588),(464,16711901242),(467,102266796187706),(468,837753101695270969),(469,76775645018612314307281021),(481,16980582553),(483,14020534404598761095264),(484,102266796187704),(485,76776087821566766626684950),(486,1085495068377850032),(491,23891746893),(494,8892402629444485013660),(498,12483739769),(499,102762089066330118783287300),(502,1139543212849496237),(505,15906152610),(510,1121519467350155433),(511,27985420379),(514,1531323939065397302),(515,871611341558262916287430230048),(517,12618554831201859543110),(518,123706400776342),(519,27918327918),(520,25636626511),(522,628946386445522133719029514414),(525,15503777975),(529,8892393622246639665310),(534,4685968447309844242473),(535,8892402629447505420493),(536,196821105041487),(546,14832672962),(548,136904701305001),(553,8892393620595224207441),(554,53332421509142),(561,14020669548871533035612),(565,25301565622),(569,14966964398),(570,8264825944948106559543),(573,9335151502766045102236),(585,29319919374779631517433860),(588,140204377227384),(592,1032469800271719803650366898182),(599,13909989084435852542060),(601,139103322218685),(602,1531362421972631620),(610,1544765462204956694),(613,1144042955796766823),(615,188023401308239),(620,8744815164409612288203),(621,14698569890),(623,206725233705086),(625,123709823778969),(626,9335137992517120098464),(627,991239),(628,108208011521562439939194918),(629,139653010940122),(630,123160269275294),(631,1135039059975864381),(634,136904768757943),(636,7139982644512676325432337246175324),(643,9335137992517120368824),(646,8560118009301235474568),(656,138554573168874),(657,132507192090782),(665,227065191194718),(667,65288783480752203929673864),(668,572015983461122070),(669,9372081028507381202968),(670,13825958062),(675,2545817330752501710854),(714,132506252443801),(715,208915598811181),(720,552186546304760354808939077768),(726,1085498367651094704),(727,69825297080375),(729,14351864145614343290884),(737,138553499271261),(744,76171182054723317257437204),(757,4464621033075925188664),(759,563009333223710770),(762,23891632173),(763,7748648061243099940566988172492855),(764,69826371084310),(766,463909248217456665),(771,9371999915327724838936),(776,100065759666233),(785,3538994),(789,139104932946145),(791,1135039063399309484),(801,9187523510279845052622),(811,71939757254718455763452074),(818,162738995658769),(819,103372529604027306975887472),(824,1062978719843999914),(829,572017632728563750),(833,1531362421972631644),(835,14499438098204019703812),(836,572007736318287897),(837,14647012050793696116740),(838,14794586003383372529668),(839,132507192090811),(842,126456052375714),(843,136905574064311),(844,8781695141208057561246),(846,3449143),(850,14315015698961427202052),(851,9372026982012914884704),(853,14794640053176776130566),(855,17114448046),(856,14351918195407746891782),(857,7181443149),(858,14610172612439680614406),(859,3473458),(860,3448882),(861,186925366124549),(862,3506226),(865,9372081016405639307359),(868,563009333223718971),(869,3514649),(870,3547417),(872,139650460008499),(873,4026982425),(875,8120655927),(876,25569230873),(879,3514711),(880,3514715),(881,3252519),(883,76170960720824276978860138),(886,3449129),(887,3481897),(889,3186987),(890,3506235),(891,23891779661),(892,3547451),(898,1044953874764980293),(899,3449141),(900,486421748863352873),(902,3547445),(903,1139544862318485724),(905,4685981958108659204137),(906,1616823056242982950),(908,3547447),(909,3383611),(912,3383643),(914,7221379711216800997161923629940742),(915,6174498841),(916,12544821921196723601510),(917,3416411),(918,3219787),(920,8456454161),(921,6308806706),(922,140202363011126),(923,3187019),(924,15906611389),(926,572015983461122098),(927,136904768757913),(928,17113497654),(931,3579091732648782200857),(932,53332421304345),(934,123156108107928),(935,3449173),(941,9150269673680304300087),(942,51681006379033),(943,16711950505),(949,68725651234841),(954,279807093454717276362448961568),(955,3514721),(959,3449189),(960,193520556793936),(963,1085496716369977517),(965,1720444884228038750),(966,139104932823227),(967,102266125508775),(968,3383659),(969,3416427),(970,7248240676),(972,8523669583),(973,12544200339223847501830),(974,2515296122368746694291070814126084),(976,8523620407),(980,1711436585461702716),(981,9335124487216131694765),(983,4169446102447027535913),(984,60480052191273),(985,1121525515335098537),(986,6287802016356599324695094743924740),(987,193134968324319696343904960528),(993,1387177408666730537),(997,76171182144862937689981130),(1000,563016481123041336),(1005,1085497268139327661),(1007,1116992771199557683),(1013,563012079788163113),(1014,594267438519785093171243270164),(1017,1121528813467517064),(1020,2194800032385321308686015562851482927395126465505192361988),(1022,9298239977127016366187),(1026,231453707952153),(1028,66524480421913),(1030,68726725247031),(1034,991287),(1036,23891681325),(1038,1585336894333091920),(1042,139104597401825),(1043,20804198425),(1044,72544330885527005354639528),(1045,981884784526180375),(1047,8634112177563251892320),(1053,68726725287991),(1055,1144014369366941753),(1057,9187518994584381718696),(1059,131957099831405),(1063,10000212036),(1069,1135039063399334109),(1071,9150598484837520310392),(1073,569483248557709473859642834972),(1075,23575750731575332442406918),(1077,27985281092),(1081,562999985160257561),(1087,123156577640507),(1089,255037108223340089959562477572),(1093,8892159402627806052505),(1163,3416114),(1164,8120631346),(1165,8389484589),(1166,76772988336154137770524722),(1167,14462598659850004201478),(1168,1582191371073917402547305542893572),(1171,139104127639708),(1175,12483739699),(1176,3383607),(1179,25703448596),(1185,14499483139698522718212),(1187,8781708649255677542556),(1188,563012083009683524),(1189,1139541013624758459),(1193,1099007517198532786),(1195,51683221094468),(1196,1612349146650828841),(1200,3481957),(1201,136905574195369),(1203,3481959),(1204,123155503644693),(1205,255039224581488759049312927748),(1206,1135026961388634207),(1208,140203907596495),(1209,1387139474911428633),(1210,139104597156043),(1211,8634085152667758051421),(1212,2891897),(1214,1085496718316355754),(1215,1630365194897940522),(1218,3383655),(1219,210015244574767),(1220,3800344561397405089812),(1221,1387177408666730532),(1222,1121530463808970968),(1225,3383346),(1227,186923487027225),(1228,69826371108914),(1232,27649843256),(1233,56629546762262),(1234,1896067126343770137),(1236,136905574121655),(1237,139104932921527),(1238,6174572580),(1239,70126220951325229083672742),(1240,1711436584387829820),(1241,4464621033075992297528),(1243,3383679),(1246,69827109437496),(1247,572023680713678904),(1248,3416405),(1249,186925366075412),(1252,4563697684),(1253,3514709),(1254,25703686200),(1255,16980213949),(1257,66526628053048),(1259,1148554810620690556),(1260,66524480462884),(1262,210015244525659),(1264,25637412991),(1266,3416445),(1269,210015244394575),(1270,9408924972659376513193),(1271,136905574113449),(1276,69827109331000),(1278,122604070314040),(1281,6174572594),(1282,68727060791332),(1283,3416421),(1285,3416373),(1286,66526762287160),(1289,187475121897532),(1291,140204644991030),(1293,69827109437534),(1295,140203236507855),(1296,25636626529),(1297,8781695141208057634985),(1301,3383355),(1304,139104396091548),(1306,2916357),(1307,51681744609335),(1308,172631714652186),(1311,208915598811228),(1314,208915598811195),(1316,3383639),(1317,51683221094420),(1318,3449175),(1322,140203907703006),(1323,195721459228708),(1324,139103322218668),(1326,1071985919501590726),(1327,508965588677738546),(1330,1585320401323122720),(1332,8302007703607811686536),(1333,3448953),(1334,8523817054),(1335,3407993),(1338,8120729620),(1344,1085491220153893017),(1345,1148550411701575856),(1346,3121202),(1348,1085495067438309552),(1350,139104597278877),(1353,8892375605649106927791),(1354,131956429430987),(1355,1067481769648562348),(1357,25636626463),(1362,136351992184886),(1370,1891580569482674205),(1373,123159933067357),(1377,22817767449),(1378,138553499295917),(1379,195720653414436),(1382,3416123),(1384,991291),(1393,195720653922372),(1394,28253716521),(1397,544967994263281689),(1398,208915598770273),(1402,69827377897575),(1403,68726725247026),(1404,1720444884228071521),(1406,28253716516),(1407,1085498367583994054),(1414,27985281060),(1417,8120926276),(1421,230905831325793),(1422,1387141674337378324),(1423,136905372737758),(1426,139104060407995),(1427,1103512766160625887),(1429,4686036005155968368732),(1435,188022797033497),(1436,51683220971545),(1437,66526627954708),(1438,3481969),(1441,596759038581902315398909116508),(1442,23891640361),(1443,8120926233),(1446,3383351),(1447,194072191795292),(1448,9335137999664952705249),(1449,572023680713678942),(1450,563016481123303480),(1451,76473598080719780161757392),(1452,2793531),(1455,563016481458847800),(1456,1711436585461702753),(1459,195720653922345),(1460,1711436585461702748),(1463,28186763358),(1470,1720444883959636011),(1473,131957302050973),(1474,896286152419237982),(1475,207266465562718),(1476,140203907670238),(1477,140203505017054),(1480,1414163272303042586),(1481,1657393389933281360),(1486,188574767890526),(1487,139104932921560),(1488,22885007428),(1491,8781713157803979784364),(1494,16711491737),(1495,572023680512303195),(1497,1720444883825385566),(1499,1711436585126076507),(1501,6789163015433339715732),(1504,139104932954299),(1505,188025011920966),(1507,210015244525599),(1508,115463853326510728799469615),(1511,132507057873052),(1513,7969822195093433688212),(1515,1085497268139319472),(1516,1085495068512084144),(1517,846777896827855001),(1518,1139544862318485692),(1520,69827109281848),(1529,9150593986731625611357),(1532,139653010899039),(1533,100066833408057),(1534,8120655928),(1535,991282),(1536,62129588027433),(1537,2891826),(1539,139650460008569),(1540,186923487027220),(1542,8120582185),(1545,22817767501),(1546,22817808461),(1548,572019281996005414),(1550,188180185373013794954013704196),(1551,8523595826),(1552,139104597401820),(1553,13208440772759499759657),(1556,3137595),(1557,25502392365),(1558,8523595835),(1559,25233924137),(1561,1085498367919390893),(1562,188025011970070),(1566,1085496718383702214),(1567,22817759309),(1568,1139544861915447452),(1572,169328750559261),(1573,69826371108923),(1574,22817767453),(1575,22817808413),(1577,136905574113433),(1579,136901613240344),(1580,1071986469458731178),(1581,2924594),(1584,66526627954707),(1586,462800137484067055282883919338116237803524),(1587,999920078253867035),(1589,1333096278779002897),(1590,2809906),(1591,6308642838),(1592,126941897023481972852744242),(1595,414364154825424916),(1596,30789681315860),(1598,9187518994583777738920),(1603,136905372663992),(1605,136904701313177),(1606,8389402683),(1609,22817767443),(1611,25569517665),(1612,1400688207548842025),(1613,68727597391913),(1615,3121211),(1617,544966344593186836),(1619,12684927138),(1621,990912328639266975),(1624,1387141673934725145),(1629,195720653676585),(1630,69827109306409),(1632,210015244656747),(1633,2801671),(1634,162731479343121),(1635,210015244632155),(1636,1297089475482230814),(1637,210015244656687),(1638,202317723713553),(1640,136905372737719),(1641,1148545463832141990),(1642,3416119),(1644,9372026982006338330733),(1645,231454781825065),(1648,188022797148227),(1653,3416099),(1657,59380540563497),(1658,115463853326510728799469599),(1659,93700237206985600810762281),(1662,1139544862318403771),(1663,8560226107788530876568),(1665,117572721930475793989894150),(1666,1585355586030780507),(1667,16712106137),(1669,1013413282600845465),(1670,170849024859902946555495235588),(1672,6308806711),(1674,6174425113),(1676,136905573720233),(1681,136903694680243),(1684,1085497268139327657),(1686,66527701696553),(1687,8121057321),(1692,1720444884227989583),(1693,22817513501),(1700,8120631351),(1702,139104932921528),(1703,188025011920918),(1706,4563738649),(1712,69827109331035),(1714,544988887333142548),(1716,8523224525002509721750),(1722,1085498367919587497),(1724,8523817057),(1727,65288783480752204265234568),(1729,1144050659827318879),(1730,30790016974873),(1731,1013413282063917209),(1739,14020606488585171869788),(1740,114857324944418279247003774),(1748,1144037463138041982),(1757,12544930007581606256708),(1760,1035951068121186399),(1761,1144052858850607199),(1763,9298239979326039646332),(1764,1080966176425631856),(1767,9372081028504428544124),(1768,138554573144173),(1769,13577366650333441122352),(1770,9372063014105919062136),(1782,62129588068393),(1783,138549740404773),(1784,1040455773703495846),(1786,8633895965198249607228),(1787,76171182081783400881848414),(1788,8855256894083166879804),(1793,186921540542501),(1800,172631714652202),(1802,8634112156673470488634),(1803,195721459228713),(1804,1058458075168858268),(1807,193520556802065),(1810,123157785346099),(1812,66525017301029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2194786 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20bc0088ae50fa9 0x22b400280d711ba 0x76c2b083071206 0xc1e6e88555060a) (w 0x15540ed83391211 0x12f43ae4379860e 0xde44608333004a 0x1406b88df11d6)) (q (w 0x76c18382a31212 0x132c47d43078aaa 0x240c6f6890886f3 0xce416643a5918e) (w 0xb1413f81e2876b 0x78e45688dd117e 0x237c47587491181 0xf0c44c43c58546))) (q (q (w 0x16e445f882707b7 0xf6a1f4c307076a 0x1b7c06f88dd00be 0x20bc2dc8717117e) (w 0x35c06f83c507d2 0x15541da8307059a 0x17c1e1889687b7 0x24bc63680df11b6)) (q (w 0xb3406b88e70666 0xf6c18383b5117a 0x15540ed42cd8aaa 0x16ec46e42cd859a) (w 0x121c3c6430791be 0x22fc268868906b2 0x26a44f782e90c0e 0x76c33982cd1a9a)))) (q (q (q (w 0x37c18386330b76 0xed61c48bc286b3 0x13ec30189a51635 0x2bb21edc4c7103a) (w 0xf6c3b889e51ba2 0x16ec1ac890101f6 0x3ee339860709e6 0x3ec474875f1159)) (q (w 0x117c47443db8b76 0x99a07dc5bb01f6 0x19640d487d50e0e 0x194c16e8dd1117e) (w 0xd6448082cd01f6 0x19cc1ed85bb0c0e 0x25c16888ac81f7 0x40c0128dd10012))) (q (q (w 0x32407d848f11ba 0x19cc30383591202 0xf6e23280fb8b76 0x23a21f4c2e901f5) (w 0x150c1c480ff0e7e 0xfa432886251ba2 0x76c16685b707b6 0x3ec2dd83591202)) (q (w 0x374400485d081f7 0x19541968dc909de 0x76e07d82a30192 0x1fb404a870718e1) (w 0x32432a802509de 0x25615182c704fe 0x25408182cf060d 0x23f40ed88c104fe))))) (q (q (q (q (w 0x25607d82a30192 0x25448382cd1355 0xd3422c41db81f6 0x76c46080dd09a2) (w 0x25448380df060e 0xf1204ac0fb0546 0x242406b80050672 0x16e446d40fb812a)) (q (w 0x76e41789770916 0x3ec04a833306f1 0x365c4978a84869b 0x140ed834d0672) (w 0x3ec04a837901ae 0x22ac14c8cf683b7 0x26ac17388bd125e 0x1446d82c30666))) (q (q (w 0x193406b882f112e 0x76c4eb82cd060a 0x119404a80fb06f2 0x76c4eb82cd0c96) (w 0xa6604a80fb06f2 0x76c4eb82cd033d 0xd3604a80fb06f2 0x144d582e703c5)) (q (w 0xb3432680d7105e 0xde40ed830513ae 0x3ec14c85b9012a 0x61c46341db869a) (w 0x78e5938680830f 0xa24526836708ad 0x1cc0fb87d50516 0x1cca0fbc4bd176e)))) (q (q (q (w 0x9fc1c48005057a 0x18cc1bb8543121e 0x227a144c6370c4a 0x231459c87fd00b6) (w 0xb340ed82890b86 0x240415e80950b6e 0x62c6f688b480b7 0x3ec04a8903118e)) (q (w 0x334c28d80ec8517 0x5b42768087041a 0xa2402d828b0d02 0x16dc166809503b6) (w 0x1406f890e80b7 0xb344d5890e81bf 0xce404a80df00b6 0x16e04a80df00b6))) (q (q (w 0xce445381f71145 0x22b445a8587000a 0x1ca076c52d0ff6 0x1dac449407384fe) (w 0x940f18c531576 0x315a144c8e50666 0x940f1864d0ed6 0x122c03988c70666)) (q (w 0x25416685b70512 0x36a2039c05b03b6 0x25403980050206 0x28409782fc80e7) (w 0x16dc1448bf908de 0xae2144c88910b2 0x13dc214828b9086 0x5d407882568533)))))) (q (q (q (q (q (w 0xa2c2148501026a 0xa6426486ab0dba 0xdfc22782890206 0x1dfc3a787210eee) (w 0x1f543e787d91292 0x2164444826b08c6 0x19542df85bd0672 0x4d419c8902826b)) (q (w 0x76c02d80ed00e6 0x1ce166809501f6 0x314c09e88731129 0xce446c802503c6) (w 0x1a9c45480050666 0xb342db884700e6 0x27ba039c05b03b6 0x3ee2db80ed83c6))) (q (q (w 0x1cc0ed82cd0d4e 0x76c07d8072826b 0x106c2a540fb859a 0x244724175839e) (w 0x208c09a852d03ee 0x1cc0ba88c719b2 0x16dc16681db00b6 0x17202dc0fb012a)) (q (w 0x35c0ed890f0c66 0x231a039c09500b6 0x35c04a82cd09ea 0x1d7c1af40fb80b6) (w 0x16c06b80fb04fe 0x40c6cc405b812a 0x195432c848f11ca 0x3ee48189090b0e)))) (q (q (q (w 0x194c16e81b1118d 0x4d63af845f116a 0x22d41d286330d2d 0x161409a41758ac2) (w 0x243c481890902ea 0xf0c45040fb81f6 0x1e0c4e58ac3026b 0x24245b080de82eb)) (q (w 0x37e07d88f11206 0x23c44848b61121d 0x22d40ba8b6683b7 0x88448189090316) (w 0x3ec06f81db11e2 0x336c3ea40df9206 0x3ee481890901be 0x1e041bf84290079))) (q (q (w 0x265c45084651b76 0x1f543a7800911ca 0x243c06f87d90eee 0xf607d88b511e2) (w 0x3ee5b3875f1169 0x24220bacb671169 0x1f543bf890301f6 0x5d201ec03d01be)) (q (w 0x1f543bf803d0316 0xf6484890301be 0x61a04dc09b0c19 0x6fc36880251932) (w 0x37e45a88c7058a 0x86c31988250079 0xf206fc0df121e 0x243a07dc21b0076))))) (q (q (q (q (w 0xe242fe41758756 0x37c07d81750fe6 0x11c46388b50a5a 0x11141b840df9142) (w 0x11c0e183910772 0x110c0f8898d048e 0xbfa023c55508be 0x99c247870b1396)) (q (w 0x1cfc0d488e51142 0x2e7c48788b50206 0x3ee463845f0aaa 0x1cfc18886d31141) (w 0x243c46380fb004a 0xabc22f8555173e 0x37a07dc45f0aaa 0x23ec22f873f055e))) (q (q (w 0x3ec0ba40df81f6 0x61e196802482eb 0x2394247865f0622 0x163c4b087d70052) (w 0x18ac487813302ea 0x156c01e890901f6 0x2d34463403d81be 0x3ee19587d481bf)) (q (w 0x94081809911c9 0xf4478890f0fd6 0x26648488b505a2 0x26408f89ab03d1) (w 0xb442aa81a9007a 0x231a04cc8b51142 0x8bc368827f065a 0xb4404c821b121e)))) (q (q (q (w 0x6a401e88f11142 0x9ac5024099916a 0x7c41e18909121e 0x22d40d4803d0132) (w 0x1b340aa87f88133 0x261452489610dde 0xe141c18ab5071a 0x1d2c3a887550e9e)) (q (w 0x26b45fc82851496 0xb4411780c9132e 0x23940d481f11142 0x23ec47880290442) (w 0x4ce42c88231112 0x242207dc0fb0021 0x23940d480fb0266 0x256207dc8f10052))) (q (q (w 0x1ba40f287890c0a 0x9fc0df89170362 0x23ec0d488c701be 0x8841e1891c8267) (w 0xf407d890f11e2 0x55645a80990052 0x4cc0aa832d0da1 0x3ec487821b1212)) (q (w 0x4ce45a803d0132 0x243c09982d10269 0x26401e88b501f6 0x13dc1be8456807b) (w 0x230204cc44d06fe 0x3ee15188df052e 0x1e2c099c5c3126d 0x196209acbf90652))))))) (q (q (q (q (q (q (w 0x1b9a08dc58f0236 0x25604a8dd11656 0x176c2bd820b02c5 0x229c05188c882ab) (w 0x19a44a5866c8147 0xa0c686844c82c7 0x163c25784de82eb 0x34320e1c909121e)) (q (w 0x205446341db989e 0x73c09389ae83c7 0x13da0fbc55903d3 0x245a105c42b097e) (w 0xb4c6308c2b02ea 0x30bc3df89e51382 0x22d4169890c82eb 0x76c5894221807a))) (q (q (w 0x18e43df89c11926 0xcf429181d883b7 0x95e57a8888845f 0x2232135c9e51489) (w 0xa2609e88a3058e 0x185a0aec20d02b9 0x206c490420d8886 0xcb446b428b90a2)) (q (w 0x272c37a80df052f 0x2284478825f0e96 0xf40c5890f08ca 0xa662b0803c81bf) (w 0xa6406f83250079 0x108a01ec03d0ebe 0x13ea06fc17b0a12 0x2f0c4714299880e)))) (q (q (q (w 0x1f1437786648547 0x2202166c1df0c76 0x220217ec2cd0aaa 0xbf617e855505a6) (w 0x2204166c2d30599 0x2f74198801885ff 0x104c1f5800f139e 0x15e430c861704a2)) (q (w 0x145c2ea859f0af6 0x9460da80e48033 0x219442e827f072d 0xb0c174887110da) (w 0x3534315811f1356 0xb3617e82cd1102 0x79a182c2fd01c9 0xc960d48091011a))) (q (q (w 0x15ec5e7812109b1 0x2b34434830912fa 0xc140da83250dd6 0xc1617e85d50a2e) (w 0xc944348acd0dd5 0x25f41b981b50396 0xca617e8c3d01ca 0x2b34434831f128d)) (q (w 0x944192431f8dd6 0x145c1948305063e 0x21a2128c5d505fa 0xc943758acd065a) (w 0x75c17e80e5036a 0x77c072814d032a 0x53612882fd0a2e 0x6d443280c10571))))) (q (q (q (q (w 0x1bb466281e7058a 0x145c048808d0f4e 0x163c30781a905fa 0x244049814d10fa) (w 0x182a060c2cd110a 0x244049814d8b0a 0x1ac18e860100b6 0x1bc026806d0092)) (q (w 0x40c43641e78096 0x270456689c310d2 0x217406480fd0d8e 0x153c046808f0e7e) (w 0x12545a78e1e84a3 0xb340c18870859b 0x1e9a17ec2d110ba 0x16c305830599b6))) (q (q (w 0x244049825110fa 0x30418e858905fa 0x134036804900d6 0x21c2128c04b00de) (w 0xc742c48251059a 0x134036804900d6 0x946060804b00de 0x1ac18e830503cd)) (q (w 0x1bc026806d0092 0x86c43e80c10096 0x30617f8251110a 0x86c43e805b0299) (w 0x281c3d38a57110a 0x24c63586eb0dda 0x124035831d0122 0x12c037804d00da)))) (q (q (q (w 0x217416880f2829b 0xa4436848f03e2 0x79e060808d011e 0x163c30782630f49) (w 0x19cc39880910126 0x95c0f3887d10e2 0x12402680c110c6 0x1ac036804b00de)) (q (w 0x95a128c1e710fa 0x304431825101ae 0x12c0378049009a 0x79c43e806b00da) (w 0x946014886c83cf 0x170404880930135 0x6a4412814c8137 0x2214319864f0586))) (q (q (w 0x2f020a6c45f03ce 0x7fc5a288690b06 0x33343d3877f03be 0x221410d887d0b82) (w 0x134060886303ce 0x1b4025806f0092 0x122428040c180d6 0x1eb43bb808f0126)) (q (w 0x21c410d887d199a 0x22140608731029a 0xbec5d3425783ce 0xe7c03389750afa) (w 0x12243ba85830cd6 0x16dc02d86810976 0x244047809304ae 0x21c410d887d0c66)))))) (q (q (q (q (q (w 0x22240028731029a 0x2460f388850182 0x234047848901e5 0x24604882fe811b) (w 0x3061968ad110d1 0x3ce25e84c70e61 0x53613c82e51115 0x27b410485e30d5d)) (q (w 0x21920f3c55f0886 0x232060c0c1102a 0xdb40d78865058e 0x222406b88710e62) (w 0x220404888610aae 0xb9c440408d8182 0x353404888610182 0x218406088810aae))) (q (q (w 0x300c3c042578122 0x1a2442e873f10e2 0x22042ab8093091e 0x23404888610182) (w 0x98e13f8257110a 0x288442e873f10e1 0x2b3418887e10da6 0x98c436810310d2)) (q (w 0x218406088810aae 0x95c442808d0122 0x2342248864811b 0x24443080c11102) (w 0x95e68c8864811b 0x2204048875f10c1 0x1d1c12b42638182 0x24c131887101e6)))) (q (q (q (w 0x18cc0488861011e 0x2440d780c11102 0x26c43142578182 0x1bc024804d011a) (w 0x21f4035806d0096 0x30404881ae8093 0x35c34488888097 0x13602580c11102)) (q (w 0x13443282e10ca5 0x304440809110c2 0x21842ae8048809b 0x13406088810122) (w 0x30444080d71112 0x117c12b8885091e 0x1dca024c0c11102 0x3cc24584fd100a))) (q (q (w 0x23c049804910e2 0x9440258257110a 0x1260608881011a 0x15ea025c49d1825) (w 0x3b2026c23307e6 0x115a035c5570bce 0x30a433b406d8172 0x236081806f804a)) (q (w 0x30f413c839b0c3d 0xb9c2ab85d5190e 0x246236818e811f 0x7d4042825b0af5) (w 0x145c2a281c90f66 0x96c2c040938aae 0x9d404985b507e2 0x15140e4804d03fa))))) (q (q (q (q (w 0x145c0fa808505ce 0x18cc04785570f66 0x2fe42e1821c809b 0x160c2b8862f1956) (w 0x1cac04840938b6e 0x170c33a87e10266 0x15fc1dd808d17f2 0x7e40d681930126)) (q (w 0x1342db854103f6 0x18a4313803d0746 0x23c3d9851703ea 0x2eb4319875f00d6) (w 0x1362ab82e70ca6 0x63c4b480110d05 0x1f84099874f13ca 0x170c6fb86750fc6))) (q (q (w 0x16dc037810317f2 0x155c5d6804d0a86 0x23c12e803d0a2e 0x136319875f00d6) (w 0x1be2e18cd50809 0x23646f821b11c1 0x35d200cc5510031 0x88c3ce40918abe)) (q (w 0x1dec3818527061e 0x195435c89930e3e 0x6a4140881b0c02 0x1594024821b11a6) (w 0x273c19083d90616 0x22c42af8d288127 0x167c10d843f0126 0xcc40034093939e)))) (q (q (q (w 0x7cc0aa800f000f 0x19ac312866f0956 0x26e2cf80190126 0x5b419b8a8110bd) (w 0x37c221861d0a46 0x24c337827700c6 0x234a060c59f0436 0x1ae437a827f154a)) (q (w 0x130423687670dc2 0x2340608a5911da 0x121c30083bb0136 0x19ac01f890d0cde) (w 0x86c47b859f0126 0x9fc4cc409b8032 0x23b426083371186 0xcdc17640c194b2))) (q (q (w 0x37c1b082951502 0x30413b806302da 0x24343378601011a 0x148c2db88f7007e) (w 0x19ac312809b0af2 0x167c10d80190126 0x26c2bc8523000e 0x64049866b0c4a)) (q (w 0x282c39240078b3e 0x1d642468a071382 0x6602484571496 0xfe2a882551525) (w 0xcc01880351345 0x18e5248cc28067 0x197427d83e103d9 0x85407f825f103a)))))))) (q (q (q (q (q (q (q (w 0x1fa401a8855092a 0x131c3b787cf00e2 0x1243a58c4f10b2 0x26ac161831280e3) (w 0x1d8438c80711a9a 0x21142aa803508ae 0x210442c84c70066 0x265c0b2882c806b)) (q (w 0x210401a8005107a 0xd63a58033108a 0xabc416813d02b1 0x1d7c22f873f1062) (w 0xbc01886c5006a 0x18c01988450aaa 0xbc2738850805f 0xcdc1c781d4805f))) (q (q (w 0xd8411c82448063 0xd6247811a8067 0x18e2ac85170431 0x243446985af1185) (w 0x24e3ef88d280e3 0x25aa04dc46119fd 0x12410040c18092 0xbc12740df805e)) (q (w 0x3ce02486a481db 0x1ac208dc0491285 0x1ad20aac049005e 0x247a0acc02f0092) (w 0x16ca0c7c02f0092 0xbc3454193805e 0x6be0178686835b 0x219a0e4c02f0d19)))) (q (q (q (w 0xbc63241d5805e 0x12444141ed8092 0x12401787f883e7 0x124017879a83eb) (w 0xbc024854683f3 0xbc024872483f7 0x86602482928403 0x87601780491a05)) (q (w 0x45e0178049022d 0x366024802f01b1 0x152111c0490491 0x69202ac049005e) (w 0x12408e41a58092 0x8ce02487b6823b 0x124a124c0490f69 0xbc250424f8092))) (q (q (w 0x1240b942518092 0xbc0248d0c82e7 0xbc024800084af 0x12401783868003) (w 0xbc02480f684b7 0xbc02480bc81ef 0x12401782e2817b 0x6f601781bc84bf)) (q (w 0x98e024802f07cd 0x5d2149c0491839 0x76a0bac02f0092 0xa2a0edc02f0092) (w 0xbc00c40498092 0xbe0aa80f28033 0xca0c9c19301e5 0xce17481811b0e))))) (q (q (q (q (w 0x2620e4c1c90da9 0xb14461428b8eee 0x2382166cbfb1162 0x23b46c184bd000a) (w 0xb8e049899285c3 0xbf616081b50cf5 0x196203fc07f11fd 0xb2445f42ff804e)) (q (w 0x21c15c430591fe 0x1fe02d807e861f 0x682189c5b718b2 0x131402f41a1868e) (w 0x1b8c0e3405f81ba 0x2e0c23d415982b2 0x21c04184ec838f 0x145c2f480d48107))) (q (q (w 0x85c67981d711b6 0x31041fe8147114e 0x22e42c183210c66 0xcbc198800f065a) (w 0x224a06ac78d1782 0x1a7447083c3104e 0x35446e8cc10fc6 0xccc01e832d1172)) (q (w 0x15e206ac8e1011a 0x5745c54225844a 0x258c51f88de82bb 0xc76561874f0faa) (w 0xc7447182e71a99 0x1b6432e431d8ac2 0xc7e18e863311c6 0x237c2ae868f1ae9)))) (q (q (q (w 0x196417f85830b1e 0x9402b87d511c6 0x18cc471831f0622 0x2eb44494057863a) (w 0x1d7c2e1405780ae 0x13a02bc18b00ae 0x354051404f81a6 0x13cc02b86370436)) (q (w 0x1d3c526828a863b 0x15c09681868517 0x7c4449431f89e6 0x170c18f88b91672) (w 0x6c2192c4f317f2 0x238c19288df0b1e 0xc7c45c8057114e 0x35631b80d4863f))) (q (q (w 0xc7601e831d063d 0x224a18fc5c5031d 0x8e445c803304ce 0x1e341908a59065a) (w 0x6a45b387850e1a 0x86c191803b11ba 0x229c31b808d0c66 0xce18e88d900ae)) (q (w 0x1cdc10380030781 0x9a420180f30de6 0x374c5c983df0632 0x25fc1098b690f52) (w 0x281c3c887d70f4a 0x2d9c48d877b12c2 0x15c45388070b76 0xcc47182ef007a)))))) (q (q (q (q (q (w 0xee02b80468007 0x236c611832d1171 0x1dec4c2803d0076 0x236400188df1c2e) (w 0x238c02b88a7063a 0x1c42001c8dd0066 0x81e0d48827161a 0x236c10381831125)) (q (w 0x22e418e88d915ea 0x229c01e88df0b1e 0xcb401988e300ae 0x187421d853c8067) (w 0x79448b86ea8307 0xb1413f81a9037e 0x15c453832d1172 0x236c2a7820c83cb))) (q (q (w 0x23640c1826503ca 0xa0f2c033063a 0x792001c0330d1e 0x236a001c003065e) (w 0xc2c18cf3008e 0x229c019832d1172 0xe18e88d900ae 0x1c24505859b0379)) (q (w 0x6a413f82c50552 0xf402b80a28067 0x22e20dec6010006 0x236401e803319a2) (w 0x15c45388df063a 0x6f404688e30622 0xe00180250c6e 0x2364001803b11b5)))) (q (q (q (w 0xe0de88df063a 0xccc0128acd0575 0xc0f888930e82 0xee19980028067) (w 0x1fac046c2c50e69 0x15c453803b004a 0xee001803311be 0xa040d4808d0551)) (q (w 0x1c3406b80d5004a 0x229c46e8b670f0a 0x15c001803b11c6 0x19aa02bc03311be) (w 0x15c185808d838e 0x238c319803301ae 0x224a019c0030076 0xce445c8b390786))) (q (q (w 0x308413684870976 0xec47186330066 0x18e447040338006 0xb7c5e9403b8066) (w 0x356074830280af 0x3a61c98439076d 0x39e16f80e70581 0x7a20dec2d31945)) (q (w 0x155434c41c785b2 0x1a042f1815a83cb 0xf4002803283d3 0x23aa103c4c7097a) (w 0x81c474420d8b1e 0x2b143c7831284d3 0x319c51c42a990b6 0xaee3398bf90976))))) (q (q (q (q (w 0x239a160c2071151 0x7044754207840e 0x2fe4004812c8383 0x19cc5fc83a10ce6) (w 0xc0e43f802485bf 0x19dc15d85b706a9 0x9456687e10a2e 0x7c2ab803d0206)) (q (w 0xaee25d826d17f2 0xaec2db82a90a89 0x155c3e7871b0cee 0x18dc32a8303148a) (w 0x1f840e0801f0a2e 0x2fe40818025159a 0xaa625d826d007a 0x94154808f0259))) (q (q (w 0x9b45fc801f0206 0xaa616f801f8976 0x12ec5c481e9040d 0x7a600f82df007a) (w 0x1455d8c9f16d1 0x9400f82690382 0x7a4154803d0666 0x170c59c889e803f)) (q (w 0xce446280d708ca 0x17c44f41e9800a 0x7a432782c505d2 0x23bc0028033057a) (w 0x23140df89d701ae 0x22cc2aa88f90672 0x2ce450b405f8ac2 0x170c15e8165113e)))) (q (q (q (w 0x69a0f4c0d7000a 0xe4432b81a784b2 0x179c2a285430726 0x67a12cc0050a2e) (w 0x67e0f489d700be 0x170c59c89a91189 0x140cf889f057a 0x7a44eb805f01ae)) (q (w 0x23e4152807680bf 0xa40b0800880ef 0x113c097846e833f 0x1cac3f1874f0922) (w 0x297403941e98fc2 0x312c01240738b6e 0xa940df88c5065a 0x243c4b68c8b11f2))) (q (q (w 0xaa6174805f1166 0x17c487824d11f1 0xa2c3f3424d920e 0x170c33c828b8fc6) (w 0x9342aa873f11de 0x25b400184650552 0x2312126c05f121e 0x4cc06e845f055e)) (q (w 0x25b400186750bf2 0x1554039805f121e 0x25b416880190712 0x3244598003121e) (w 0x4ce02f824d113e 0xb4406e827f00ed 0x282c65d820080ef 0x353c3ac8a071382))))))) (q (q (q (q (q (q (w 0xb7469182fd01a6 0x4d422f8077118a 0xb4409988f9054a 0x22cc126889f0192) (w 0x243c4b68003120e 0x13c480407780be 0x243c0b081271ad2 0x29345b7404f80be)) (q (w 0x1194145867481bb 0x2cdc1c4889f00e6 0x13c46280dd0546 0x23bc2e180a711f2) (w 0x1dc2b0875f05ce 0x243c483800312da 0x11940af404f80be 0x1ddc3f1828b09f6))) (q (q (w 0x67c09b40738fce 0x16bc46240778206 0x17c4878dc300ee 0x1de0278103004a) (w 0x40c02f875f1b9d 0x2352027c077009e 0x1cc5104077865a 0x170c027855b121e)) (q (w 0xa402f88ef0d86 0x23141c4898880e7 0xabc12388b31bde 0x117c44f80c90036) (w 0x23e403981f10886 0x11a00dc04f0ab6 0x170c59c40478ebe 0x23c12e8009118a)))) (q (q (q (w 0x370c0f8889f12c6 0x6c027805f008e 0x1ce165824e8013 0x231463c828100ed) (w 0x22cc6f782d100e6 0x11c4778dc30012 0x207c0f8889f0192 0x2602f804f0036)) (q (w 0x22ac47a8ded11e5 0x26dc663401b917a 0xc01e8b670ef6 0xa406b882500b6) (w 0x13e10d863300ba 0x35c00184d10079 0x2664319805d0052 0xf402788a304fe))) (q (q (w 0x2e7c2b0882500b6 0x86c319845f01ae 0x22b421688be8007 0x6c02d803d0006) (w 0x158432782c3104a 0x17422f80d7173e 0x1c52001c21b0c66 0x230461181bf04fe)) (q (w 0xf400188fd115e 0x193c16188250036 0x117c06b8b9f0ac2 0xe10d863300ba) (w 0x6e004845f0522 0x2bfc027c337071d 0x2cdc45d89a90c4a 0xe242ad81f1112a))))) (q (q (q (q (w 0x2b343ac845700b7 0x17e00f8103004a 0x292401e805b1785 0x270c45d874b0672) (w 0x7c0f8896908ea 0x16e02f8abb0066 0x1d2c4c9832d1c49 0x225423a8ac31176)) (q (w 0xa455d81f1003e 0x27941e3405b80b6 0x163c00f86790fc2 0x1401e810311d6) (w 0x1ac12c405f80b6 0x163c40688ba80ef 0x17c55d805b11d6 0xafc44a408f855e))) (q (q (w 0x17c55d808f08ca 0x17e02d88eb0b1e 0x163c19c81b11175 0xc542b088a911d6) (w 0x17c2aa805b0caa 0x2794008866680b7 0x17e3f187e1149a 0x2b343f0801f0cf1)) (q (w 0x1ba047c025007a 0x19d43f187e10e9e 0x9e40f88b430b6e 0x13042b08655092a) (w 0xf404781030066 0x1dc404c406f80b6 0x52c23280dd122e 0x34413f868906ba)))) (q (q (q (w 0x158432a849500de 0x23c08180330982 0x25204cc05b007a 0x25602d84950caa) (w 0x1bc04a804d0c99 0xcc260856105ce 0x16c01e808f0206 0x65432b404d8132)) (q (w 0x3942ea81d70a2e 0x3fc2c180270016 0x2e1c483930722 0x2c61e8c9705fd) (w 0x125409680250206 0x1554026805b007a 0x279400880408017 0x40c01987e100be))) (q (q (w 0xf4026800b0606 0xf400f867900b6 0x19e41ff87e08017 0x16c01e80330982) (w 0x462005c00b0052 0x16a026c0a1025e 0x2c02fc187191a 0x1be1c48c7c8017)) (q (w 0x1f543a7883b0809 0x17c02d849515da 0x2c035802702ca 0x31f41c4840a80d7) (w 0x113427b837f0852 0x1f643a78a4d0eee 0x16c24a8aed0faa 0x1ac0b2801f000a)))))) (q (q (q (q (q (w 0x17c0058077004e 0x313c0fa406b8aaa 0x1d2c1c281e101d6 0x1d643c489610e1a) (w 0x264c501838d0dd6 0x6a448b86b70c46 0x1de13f80db1a22 0x1fdc047c88d0512)) (q (w 0x23a04ac88f112e 0x223c00f805b092a 0x1fdc035889700be 0x9e4541815a811f) (w 0x1ae43ea80111bee 0x225c13f808f0ac2 0xcc02d8655111e 0x1ac00f800b000a))) (q (q (w 0xccc497406b80be 0x16c02f84951a2a 0x1da02fc00b00d6 0x7c4020406b858a) (w 0xa0c0e4404180be 0x54c35c8c8d009a 0x6ec23784fb19c2 0x1aec22782151926)) (q (w 0x1d3c52687210eee 0x443ea87cf0fb2 0x16c00f8041092a 0x2e00580050066) (w 0x2c7c12384210c85 0x462ad8443008e 0x99a00fc4d10069 0x7c07d40358352)))) (q (q (q (w 0x2c06b8033007a 0x2c0818011065a 0xf43af81fe803f 0x7c012800b01ae) (w 0x1cea005c00b0022 0x2b4470a4011835a 0x10613c8d86803f 0xab2023c3ed14b1)) (q (w 0x1f1c3bb87bd136e 0x16e1728bda809b 0x7aa02fc26b0f7d 0x1a0200ec01d0042) (w 0x167c2eb8021844a 0x15f417d866a80ef 0x25c403b841d0c4a 0xd0c00785e30b3e))) (q (q (w 0xddc6834077868a 0x2312047c6370016 0x6a04cc00b0316 0xdfc03740a18016) (w 0x3240d485290032 0x25843b887810852 0x4f456187511382 0x20445c80991146)) (q (w 0x223c45d88c5023e 0x2c00d80b9011e 0x10145ac88b68033 0x29c46380810666) (w 0x22ec04780291172 0x231410d88c10036 0x6600c88bd0016 0x562037c51702b9))))) (q (q (q (q (w 0x1aba028c53500a2 0x2060ec85f10be6 0xba047c00b0011 0x9e468540998692) (w 0x2b3419688c881a3 0xcc47082c91172 0x36e01988e114de 0x232456687bf0075)) (q (w 0x3560bc80d48077 0x3ae019863b11c1 0x1efc4f280b302e9 0x141c24388e3185e) (w 0x238440385130a22 0x229c1ab83530066 0x32f447040fb84f2 0x9c447280ff8066))) (q (q (w 0x9e445380fb0976 0x33d404c40fb84aa 0x279449885970166 0x332c31e87bf0f7a) (w 0x9fc01988e1100e 0x29644f085108133 0x31c312882904ea 0x1ef44db8cc111ba)) (q (w 0x237c01988e10c76 0x31c0ec88e4818f 0x2f241f1802e818f 0x165c03a827f00b2) (w 0x102445c88e516be 0x1824307832d0666 0x2cf44db89310536 0x1f143de89e51416)))) (q (q (q (w 0x238c2c7863b0f7e 0x201c07d88df018e 0x954132803311c2 0x2962017c357069e) (w 0x19bc28b857b0462 0x170418388e311b6 0x183c30685830b1e 0x237c31d87c5167a)) (q (w 0x166132803311c2 0xcc44718c9b1191 0x184c453800f16a2 0x16413c843b0c2a) (w 0xd3c12a803311c2 0x734472802f0852 0xe742a6402f84aa 0x24c415b81b50a8a))) (q (q (w 0x237428b863b0f7a 0x16613f803311c2 0x10a402c85bb0bd5 0x14f202cc03311c2) (w 0x16446d40c7865e 0x16601988e1137e 0x22e402c844311bd 0x76447284370572)) (q (w 0x12b44fe851080b3 0x330207dc9cf06a2 0x19bc49388dd139a 0xcc4708065095a) (w 0x14440bf89268233 0x73c45c411f8cde 0x28c087854d0bee 0x29643d582371192))))))))) (q (q (q (q (q (q (q (q (w 0x237425d8517023e 0x26dc4988cc10cf2 0x26fc46d81190c02 0x23844d0803311c2) (w 0xcc47080fb0066 0x28e02c81d911ca 0x154c4db8bb311b5 0x3fc31f88a70f7a)) (q (w 0x28c446e809d0976 0x187430f80470b3e 0x238402c80a311be 0x764472802f0066) (w 0x6e40c0882a80b3 0xcb425d88b90a22 0x26dc498829b0cf2 0x121c3df87bd13ca))) (q (q (w 0x18742c18b550c76 0x239402c88e3005e 0xbe01988e103b2 0x104419680991171) (w 0x1ef402f89b71192 0xbc46f80eb11c6 0xbe0ec805911ca 0x104c21a85170f95)) (q (w 0x232433b80c7060e 0x3ac3de805f136e 0x238c30089bf11b6 0x23840ec88e500b2) (w 0x232202cc02f0066 0x237c21d80c717fa 0xcc470802f00b2 0x26dc660402f81b6)))) (q (q (q (w 0x26f447040598f7a 0xbc2db80db0066 0xce466a88b8805f 0xbc472863b0f7e) (w 0x1cd202fc03311c2 0xbc472805f0592 0x19e2017c03311c2 0x87433b405f97f2)) (q (w 0xccc02f88e48133 0x18e43de89b70076 0xbe017803311c2 0xce19d8a1f0d5d) (w 0xf0201dc2850359 0xef40c940118022 0xf4486405f877e 0x36e01288d28147))) (q (q (w 0x14742ba807d0611 0xd141a1803880fb 0x85c0a3878c8073 0x3ae5e0894b124e) (w 0x160203ec62d00f9 0x72c18080c7079e 0x249c075894b00fa 0xe62f6803881f7)) (q (w 0x2fe401e85b71331 0x3ec01c827d0206 0x1ca45c284268073 0x1ddc27b81e50852) (w 0x19e43f187e70e9e 0x21412282e908ea 0x2fe427583c50032 0x40c19680c7007a))))) (q (q (q (q (w 0xc242b985770666 0x5240a380390366 0x169c493807d090e 0xff410d80eb1296) (w 0x23c5e0863302c6 0xc8404640398142 0x18cc00d81030072 0xe600580090436)) (q (w 0x6203ec005005d 0x6c09640a18b5e 0xe405080248037 0xc0148bf9007a) (w 0x27bc0964003811e 0xe4012863300ba 0x23a001c003011e 0x6a014c5611356))) (q (q (w 0xe4012808f0caa 0x81a001c0030052 0xb0413480330f5e 0x86c06b84bb0382) (w 0xacc0db80948037 0x121c23a80298c66 0xb9c319806f1842 0x35c00580091a9a)) (q (w 0xdec600888c807b 0xc2c6fc82b31bea 0x3534173803d011a 0x2c00486330436) (w 0xa1c15980d7000a 0x50a01ec039004a 0xb9c00d405d85d2 0x2425d8d4d04da)))) (q (q (q (w 0x94143800b007a 0x6a004c05d0072 0x9414384bb04da 0x1224014400b8072) (w 0x1401781b7112a 0xf0c06b800b0c66 0x242aa8561011e 0xce400c40098006)) (q (w 0x742001c0030012 0x179400740098bba 0x242c5f9846c8017 0xc002802f05c2) (w 0x230c3ad88d28033 0xbc448b401b8006 0x1cac23789e51362 0x9466a88c4804b))) (q (q (w 0x1401786390f7e 0xce4002802f0916 0xa636b88c4804b 0xbc01484bd0049) (w 0xce41d38339000a 0x22ec36b88ca804b 0xccc1178339004a 0xa61f78ba6804b)) (q (w 0x8bc2eb86250041 0xa44e740218b3e 0x84387866b064e 0x8bc2eb80770b3e) (w 0x2954041819a8043 0x1af437080190776 0x175c19c822f0126 0xa60018021004a)))))) (q (q (q (q (q (w 0x10e43c3847314a9 0x30cc37080190776 0xccc04980290d7a 0x9411785d70672) (w 0x2bda00cc0030042 0xccc0018bf30126 0x242c19c80190b06 0x841178005004a)) (q (w 0x8c58940058006 0x8600188f68033 0x242a012c0031139 0xc31a40298006) (w 0xf600189048073 0xbb202ec0031185 0xc47f40778006 0x23e0018466811b))) (q (q (w 0x23b204ac0031035 0xc45840a18006 0x3ae0018dd481af 0x126207dc00310bd) (w 0xc1ca40ff8006 0x43e00183ca8207 0x1c208cc00309d1 0xc02440718006)) (q (w 0x24e00180928093 0xb8a08fc0030385 0xc17041278006 0x4ce00182cc825f) (w 0x5a2001c0030609 0x4d62a98a230c5a 0xba09bc485005d 0x11f4017413d8902)))) (q (q (q (w 0x4d61c781348287 0x28a03cc07901ad 0xea406d4147907e 0x52e2ac81c68293) (w 0xa2074c55101d1 0x8c12b41538c72 0x56e2ac823a8047 0x39a04dc09b075d)) (q (w 0x6404a40e7819e 0x57612080da8033 0x31da018c5510061 0x740d2415f84a2) (w 0x1ce2638072803b 0xba0b0c4db005d 0xf44017416387a6 0x5a6251802e82cb))) (q (q (w 0xba0bac4a5005d 0x13740174187894e 0x64e270802e8317 0xba0cac4a9005d) (w 0x4840174125824a 0x66e255802e8243 0xba077c0ef005d 0x120c017419f88fe)) (q (w 0x69623483d4805f 0x52206ec4d101b9 0xbcc2384149959a 0x6b63c9872b0ade) (w 0x5c2d2841d0349 0x69c0eb857b0b02 0x2342c2803c802f 0x11bc1468116834b))))) (q (q (q (q (w 0x255a08bc72b122e 0x11b20d3c38b0706 0x45e3958117077e 0x20c0b68229001d) (w 0xce402e416d9712 0x284244809500d6 0x1720dac07d025e 0x25429880c10342)) (q (w 0x133c3c485e30b6e 0x1d6422b838b08b2 0x1774010807d025e 0xd1406d40c1834a) (w 0x1f40468095022e 0x17942f1800f0182 0x6942c6858b025e 0x28403e8489011a))) (q (q (w 0x157c0da80d68183 0x105c30b816d0042 0x1a0419e8083001e 0x20e0d280c10b06) (w 0x28a060c0931331 0x5b62b481179332 0x19ac3348195139d 0x63c0ab82f88343)) (q (w 0x1b7c62784590236 0x1ae437a871f1396 0x5b408b85cb0b9a 0x16342c580a1012a) (w 0x23404182810146 0x56c0eb4117825e 0x61401885490bc2 0x942a88aff0452)))) (q (q (q (w 0x11345618c930046 0x6842438625189e 0x264c1c4874b164a 0x2842c1812f0e66) (w 0x2340d281030b1a 0x19f20abc11701b6 0x1d9c3f1846d0ace 0x122405184c10d72)) (q (w 0x23404181570142 0x5b6097873c82af 0x55c051808d0042 0xcbc20a40838106) (w 0x654034415784f2 0x9fc196805c830b 0x45c06d8083036b 0x36c1a0805c8107))) (q (q (w 0x66c0c2411784fe 0x6de0b08142830b 0x3cc33e84d502a9 0x45408885690406) (w 0x1c7c3f182f705ea 0x1ae43f18b7c8223 0x110c23081988373 0x6e40518827004a)) (q (w 0x66631187190b06 0x296413b815101fd 0x26405140ff8cde 0x45418580f301fe) (w 0x66417c82f50262 0x16342c580950b06 0x1ae43f186230df2 0x266425d819e8133))))))) (q (q (q (q (q (q (w 0xbd45c88569021a 0x19bc18586230df2 0x6840ba80a30c4e 0x2342c1809900fa) (w 0x69404980db00ba 0xb1c01240998106 0x26604c810281ff 0x9fc197824b0305)) (q (w 0x296419982770146 0x160c190866f034a 0x9c014805d0106 0x5d4592410d8132) (w 0x26404185830206 0x62c2884099821a 0x109415c410d8876 0x11e3378505008e))) (q (q (w 0xcd423981110315 0xc8406d82810d72 0x163405180470616 0x160c08183390b16) (w 0x20c04c808d012a 0x9465880d6808f 0x12b42888181052a 0x40c18589cf0882)) (q (w 0x160c1408a2b0e06 0x40a023c0470106 0x11e02380db0642 0x4460b4818700d1) (w 0xb6c06d87270049 0x121c0238361065a 0x40c52c82770132 0x1c9c06d41158106)))) (q (q (q (w 0x4540c08025065a 0x20e0418099090e 0x160c041866f0205 0x5d40db4047808e) (w 0x26602381a48107 0xba081c2d300f1 0x1e0427b8161090e 0x2e422c8a4d0ee6)) (q (w 0x13cc06980b10592 0x1e0409e40138026 0x41c3e380ad0eee 0x9bc28683ad0c72) (w 0x13b403383f5008a 0x1844161827b001e 0x13cc54a80130266 0x2a409e40678852))) (q (q (w 0x207427f848702de 0x1e0403e8147098e 0x1144bc80a98586 0x2a5400981330c22) (w 0x19c20b842909e6 0x4f43a78c088027 0x2a405d80ad0ee6 0x4f2033c2c30202)) (q (w 0x19c06980b108aa 0x1e0401740678c22 0x540578a6b0ee6 0x5ac0b3810100f6) (w 0x1941fa804500ce 0x4c042817904f6 0x13cc1618429152a 0xba009c1330c22))))) (q (q (q (q (w 0x18c45e40158242 0x28c44e7805a80c7 0x5bc5dd405b8b52 0x116427d80bb01a6) (w 0x27045248777089e 0x18e43df87bd0f8e 0x17430881330586 0x60429b8a6880cb)) (q (w 0x11841618133008a 0x1ee52c851480cf 0x22ec05c848900c9 0x174308807d00ce) (w 0x1a540bc838e80cb 0x7f40c883610122 0x53402282790abe 0x10e41a581dc8153))) (q (q (w 0x21e2af8279010e 0x9840ee85df02b5 0x2b60a6855f04f2 0x64465383f30151) (w 0x534022827903fa 0x17430882c30abe 0x2e450d40a98266 0xdfc4278bba815f)) (q (w 0x4c61a83b301a6 0x29242ac80450586 0x22ec0a386390f7a 0x184403381330152) (w 0x1b2009c06500ba 0x1ef452480130712 0x17430880670c72 0x22f42e080ae8027)))) (q (q (q (w 0x19c03281470026 0x17405481970c22 0x18c5a9805c8027 0x1ef44db8af90006) (w 0x1940a381330c72 0x5e405481971176 0x184403380b90026 0x1684287400380ba)) (q (w 0x62c0a140138212 0x2f5c005406382ca 0x361a005c2791aea 0xba032c275047e) (w 0x53c0b080cd02c6 0x1ea017c121042e 0x19603285b107ee 0x60423083691afd))) (q (q (w 0xb240014067808a 0x5f40cd802e80db 0x51c3d080a0805f 0x1482054c00300da) (w 0x4a032c18100ca 0x4e0c088250cc2 0x4cc16180670151 0x113c069835a8153)) (q (w 0x1f4057c48908b2 0x1dcc3a587591a0a 0x4bc35c8993122e 0x19c050800304fe) (w 0x1f403682c30266 0x184407f40678152 0x8f40fe40038006 0x1b6022855f0a1a)))))) (q (q (q (q (q (w 0xa02dc27900b5 0x114c27b400380ce 0x5d433740678cea 0x24605680908153) (w 0x2962056c0e902b5 0x2c66c3866f04ea 0x2160ad8085010d 0x31a043c5c7063d)) (q (w 0x145c2bc80b982ca 0x3342f480c6819b 0x138c21e89ce819b 0xc22058c0b10966) (w 0x3a6316851d01de 0x3a60748671018d 0x3fe0b1851d0af1 0x2e19e855f0015))) (q (q (w 0x48407f83dd01dd 0x110c19680fa81df 0x36c0da86b881f7 0x1fc57c8c4b0fc6) (w 0x3fe2b2803d0146 0x40622084ad09c5 0x139416d87b100b9 0x10406b85950302)) (q (w 0x1062e48101139e 0x1f840f4805f0359 0x19f44cc828f051a 0x25407d84d101b6) (w 0x36a02fc5650132 0x87c02f4101865a 0x1724243817514b2 0x41e010805f8082)))) (q (q (q (w 0xb44185808901b5 0xb406b866f164a 0x3ec14080da8113 0x27425d873d0082) (w 0x110c08380891462 0x10401285650132 0x16ac3ed40418042 0x842a8844314b2)) (q (w 0xdbc48c405f80be 0x3bc09285228113 0x3ee1c4805081df 0xea083cd1100b9) (w 0x8b4012403b8506 0x45609082168213 0x7e2098c193001d 0x62c00741338446))) (q (q (w 0x50e28b81f6827b 0x5d40928193033d 0x6cc09e819e824b 0x5d451886630242) (w 0x48667e8627024a 0x149c292812b03f5 0x3132092c5831462 0x17d4079413d8922)) (q (w 0x353a0a3c13d187e 0xb0c17e80d3173a 0x17242688b870c82 0x14a409e8022829b) (w 0xa1450389c10bea 0x18fc48c87bf0506 0x380c294414f8352 0x96a0a8c2850046))))) (q (q (q (q (w 0x3304474415b84a6 0x84a0b1c7bd136e 0x1e4c5038ae306ca 0x1144153836282cb) (w 0x33ac48b82850046 0x59e50385f51382 0x15ac1c5818d0021 0x1e4c60a84570ada)) (q (w 0x1f8c3f0874f149a 0x14e405a8799014a 0x28404a812f02da 0x66c0ca8e188023) (w 0x26e1c4809a814b 0x9fc142817101b1 0x59a05ac13d122e 0x30fa0b4c9c1027a))) (q (q (w 0x5ae2c883851742 0x13ea0b6ccd500b9 0x15b2094c4c30252 0x1b4448c41138226) (w 0x5c666a88c082df 0x22fa0bcc0031a91 0xc31e817900b2 0x5f66a488c682f3)) (q (w 0x233a0c1c1ef1231 0x2ffc1408059065a 0x28ac14b41878c72 0x5e40b8418b8f7a) (w 0x5c6001863f0f7e 0x63623080650161 0x60c08182d51136 0x22820b8c171030e)))) (q (q (q (w 0x190411082d5031a 0x5c60b881e30316 0x149c09581ab0265 0x2a42c189270a4a) (w 0x2b341eb800d0642 0x281c41284f30caa 0x281c51a8be11382 0x4ae001863f0f7e)) (q (w 0x2094313817500c5 0x4ce568800c80c7 0x5c40958825065a 0x10dc33084e28257) (w 0x228419b800f0162 0x246411082d5066a 0x4ac0f1832d0da2 0x1ea095c171104a))) (q (q (w 0x31c2f484370f56 0x10dc15c407b8a2e 0x2c4009806482e3 0x19e2009c2e5008a) (w 0x2e400a4065833a 0x2c619082d7002b 0x84413a820f01d1 0x66c0ca892700d2)) (q (w 0x4540b040b98642 0x2c619080b105ae 0x2c43138015124d 0x5605c866f0172) (w 0x90c05f40b18642 0x5405cc0030c7a 0x233200ac12b0642 0xf92074c8d101ea)))))))) (q (q (q (q (q (q (w 0x1ef44db8065002a 0x19609580030c7a 0x22ec44a80351151 0x18e43df8a0b098e) (w 0xd6536812b00ca 0x19622780bd1a5d 0xc6c11380530039 0x5544ec813b0e46)) (q (w 0x9fc03a81a9037a 0x24c43e286ef0caa 0x18ec3de89b71996 0x26cc2c88172803b) (w 0x6a400e85c513d6 0x22ec40588a904fe 0x282c17780f10caa 0x18ec3de89b70f7e))) (q (q (w 0xbe190802e803b 0x22f2029c9270199 0xaac017805301ea 0xd4095801d102a) (w 0x560bc8003002a 0x31200ec169117d 0x239a00ac3e5002a 0x225416a8143137e)) (q (w 0x1d616c8142806b 0x7b205ec2350161 0x31240648809061a 0x2b4407440cd8502) (w 0x18e43de80bd00ea 0x4ac00a82d9006a 0x22440648064806b 0x4b451a832d114a)))) (q (q (q (w 0x27045038015006a 0xd609586390f7e 0x233a032c1630c71 0x59c44c405980b2) (w 0x281c51a8c49019a 0x332c3df8a0b1382 0x1ef44db8bc71a72 0x51c0b240758c72)) (q (w 0x1d416a87f71132 0x2f1c0c781550e5a 0xcb469c80591996 0x26dc3df89c1140e) (w 0x19400a86390f7a 0x71201ac12b006a 0x16600a812b065a 0x34e42638b530001))) (q (q (w 0x26dc5248ccb178e 0x3c415986390f7a 0x601a801500b2 0x2ffa00acbaf11d1) (w 0x78c000c00103de 0xe0c264811c806b 0x259c6498b130216 0x313c3e387770f8a)) (q (w 0x281c40c89c1182a 0x1ef452480ab0f7e 0xcb460340598c72 0x1ba000c001006a) (w 0x205400e40358ab2 0x1f401a863d0f7e 0x233200ec0030002 0x75414982b5061a))))) (q (q (q (q (w 0x265c627812914ca 0x22f2032c4890416 0x30fc0af806500b2 0x24bc4e089970912) (w 0x28d4001807d0666 0x24c43e38777140e 0x1efc3e289670f7a 0x405f80030c76)) (q (w 0x281c4e080b480b3 0xc03e863f0f7e 0x74000805905d6 0x760008339018a) (w 0xcf400b8df1001d 0xcec03e85e70a2e 0xccc1e440178066 0x400e81030067))) (q (q (w 0x2a32000c0010672 0x6842d58a31030a 0x106020808c803b 0x24bc0ab82850249) (w 0x18fc3df8a07122e 0x9fc6c240598006 0x1740018065804a 0x4a03ac00100df)) (q (w 0x20a009c07508c2 0x152c20f84250312 0x146c03f82b90726 0xa042ac814b0286) (w 0xb6419681cf01b6 0x404080a30026 0x2c42d780da80eb 0x1ae43f189dc80ff)))) (q (q (q (w 0x28413f807f0103 0x4051805d025e 0x3fa01ac075006a 0x2ba03fc0a10ce6) (w 0xdfc172804509f2 0x943ac87711396 0x245c35e8a030712 0x122413f81071a2a)) (q (w 0x28403f80a300fa 0x1564000805d025e 0x403a8035011a 0x36c0978c2c806b) (w 0x419c80a3065a 0x1c201ac075006a 0x28409780a70162 0xd4010803d0026))) (q (q (w 0x472009c6730002 0x38c0708819027a 0xe343bd874b0f12 0x69c093891718de) (w 0x24c0b58489146e 0xccc050812f01b6 0x4c051807d05d6 0xd40108095007a)) (q (w 0x42009c00100ba 0x922008c0a1014e 0x297c388838d0716 0xf4010809502da) (w 0x402e827f0006 0x401a8013011a 0x19f426880628027 0x36c56687e10572)))))) (q (q (q (w 0x842e08013065a 0x18e000803d006a 0x2c4038cc4b01b5 0x18c050812f014e) (w 0xf401a80210b82 0x134462540638002 0x4240ac811880eb 0x1e241c682050406)) (q (w 0x2b3407c81130eb2 0x1d40ba84e30502 0x77c0b8832d01b6 0x26404680130566) (w 0xd401085c100c6 0x2340088001007a 0x842e080630132 0x46000803d006a))) (q (q (w 0x4c00883390145 0xcb403840118002 0x14b42e48041025e 0x4e0088007011a) (w 0x8401ac3370269 0x4e00882d90026 0x3040ab805b00dd 0x1724020812f0abe)) (q (w 0x1c04686730a5a 0x16c04240418022 0x104010801100de 0x53400a40138026) (w 0x2f5c15c4015803e 0x7e2cf82790abe 0x418022 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980508793),(1,1491001),(2,17114734827),(3,139104396075128),(4,1148550411634614455),(5,140203907711145),(6,16443195450),(7,13825851550),(8,16980508841),(9,139099563352184),(10,38884584385570988569406349330904571995),(11,9408979017505715962024),(12,753669),(13,837769596450570334),(14,139104597450842),(15,1139543212647964841),(16,15436021862),(17,310772565826306066),(18,10201530392),(19,15704498285),(20,16912449656),(21,11363757330147246841881),(22,139104395993257),(23,9335110950024339726426),(24,132506655146167),(25,140199947345976),(26,1085494516138827945),(27,1085491218543354009),(28,2064629),(29,218257487716356),(30,16107110512),(31,132506654998703),(32,139103992996009),(33,17717067785),(35,132506855604333),(36,36270652577777240387076114),(37,22818037837),(38,1697926885017354271),(39,132507192058039),(40,886396200846194710691126198302),(41,9335110974215608827994),(42,4630814741),(43,7969817691493806317716),(44,5152358509833817443071174232055929),(45,1139543212782067865),(46,12214796342),(47,76473450434700244021084267),(48,1103509467558240425),(50,83570937233463),(51,63477776803668652438138525744672522332),(52,13691617436),(53,31133418946815947100725252),(54,8892398097806572986521),(57,4685909874125402480644),(59,101717040758936),(60,11274756136),(61,76473229100795162267181216),(62,2089050),(64,69825498669106),(66,8892393620045871521945),(67,1765480880501809182),(68,837761897788276776),(69,1720444883556900943),(70,15704457322),(71,15034163352),(72,1085497264783564953),(74,983045),(75,563009331009093652),(76,15704457325),(77,8560302674479754313799),(78,1013431976714698909),(79,188022796754963),(80,15033368672),(81,17046683768),(82,9335110968718050811994),(84,1139540463197847642),(86,8892371093800524914824),(88,1139539910891741274),(89,25502392349),(91,9335151512109880639664),(92,1008906380612935771),(95,123157517115488),(99,1687739),(103,13020618931),(104,8892344056810604667033),(106,972878136168669337),(107,11275272232),(108,195720317730834),(109,12483231802),(110,23019380827),(111,856686849419560108615469981700),(114,1085496718383702182),(115,7158160952250988773529),(117,1144046259231064184),(118,69292946097133724783503252007367622660),(119,8892393622245230207066),(121,1747438439814627332),(123,229255422902300),(125,886425215988238694273815691294),(128,12281905210),(129,11275280441),(130,8389599261),(134,8892344074404334141530),(135,9372081028507380531222),(136,123709890592858),(139,140195786080307),(141,1769956437951479812),(143,1144052859925168254),(144,76473450488745642599792730),(145,8892375605648435757214),(146,1603420571739987986),(150,139653010489403),(151,15033368671),(152,1013432525530710106),(153,16443195513),(155,999914579554418778),(156,1720571878760570959),(158,22817759261),(160,8892402629447505428653),(161,1058472918374604969),(162,140204644991097),(164,229260657885241),(165,127008761110697),(167,544994384891281449),(168,13135613032395006296092),(169,25234997372),(170,213860246470686),(173,59490173663661788003379739316719960068),(174,1135039062526607418),(175,1878051626175365170),(176,14161297498),(183,1144016568390197304),(185,6247289200000490015721345310294020),(187,208915598811213),(190,1144014369366941752),(199,215509513912350),(201,123710024704090),(209,1139543212446818480),(215,1769950939722170372),(216,7248207913),(222,66523809259540),(237,4464548965582054375428),(243,140203907621033),(249,31132459499919444575141892),(255,131952670662715),(260,132507124900009),(262,1080987064260730976),(268,14130777986340582334468),(272,139649252048953),(273,307038147393944822736010575876),(276,132506990731471),(277,231454445961237),(278,188025011429401),(281,23576045938027306682605586),(290,8855283933277144285344),(301,7261417106009994342780755981352964),(303,69293757475231887523943021999563177988),(305,1531274453793914884),(312,140202833862830),(325,14131250914328832622684),(330,132506990682281),(332,106397868842561390946910240),(338,9372081028507380973679),(344,14094609578827983323160),(348,1687735),(359,68725584052244),(373,17114685665),(383,208922913775708),(391,1499311),(394,9372081028507381792864),(415,1085497268072218799),(433,8120729636),(437,66524413354025),(439,102265856090152),(442,1085491220154384544),(448,132506252460185),(460,563016477633126425),(474,188029844054107),(486,1085495068377850032),(498,12483739769),(511,27985420379),(518,123706400776342),(519,27918327918),(522,628946386445522133719029514414),(535,8892402629447505420493),(536,196821105041487),(565,25301565622),(602,1531362421972631620),(626,9335137992517120098464),(665,227065191194718),(669,9372081028507381202968),(714,132506252443801),(726,1085498367651094704),(759,563009333223710770),(762,23891632173),(771,9371999915327724838936),(824,1062978719843999914),(857,7181443149),(859,3473458),(860,3448882),(868,563009333223718971),(869,3514649),(872,139650460008499),(891,23891779661),(898,1044953874764980293),(899,3449141),(905,4685981958108659204137),(909,3383611),(912,3383643),(921,6308806706),(924,15906611389),(934,123156108107928),(935,3449173),(955,3514721),(959,3449189),(970,7248240676),(972,8523669583),(981,9335124487216131694765),(993,1387177408666730537),(1000,563016481123041336),(1034,991287),(1036,23891681325),(1042,139104597401825),(1077,27985281092),(1081,562999985160257561),(1087,123156577640507),(1163,3416114),(1164,8120631346),(1171,139104127639708),(1193,1099007517198532786),(1200,3481957),(1203,3481959),(1209,1387139474911428633),(1219,210015244574767),(1221,1387177408666730532),(1225,3383346),(1243,3383679),(1248,3416405),(1249,186925366075412),(1252,4563697684),(1255,16980213949),(1257,66526628053048),(1262,210015244525659),(1266,3416445),(1269,210015244394575),(1276,69827109331000),(1281,6174572594),(1283,3416421),(1285,3416373),(1286,66526762287160),(1289,187475121897532),(1301,3383355),(1306,2916357),(1314,208915598811195),(1316,3383639),(1324,139103322218668),(1334,8523817054),(1335,3407993),(1338,8120729620),(1348,1085495067438309552),(1355,1067481769648562348),(1357,25636626463),(1377,22817767449),(1379,195720653414436),(1382,3416123),(1384,991291),(1397,544967994263281689),(1403,68726725247026),(1406,28253716516),(1407,1085498367583994054),(1417,8120926276),(1422,1387141674337378324),(1426,139104060407995),(1436,51683220971545),(1437,66526627954708),(1442,23891640361),(1443,8120926233),(1451,76473598080719780161757392),(1459,195720653922345),(1481,1657393389933281360),(1516,1085495068512084144),(1520,69827109281848),(1534,8120655928),(1535,991282),(1542,8120582185),(1548,572019281996005414),(1551,8523595826),(1557,25502392365),(1575,22817808413),(1581,2924594),(1595,414364154825424916),(1609,22817767443),(1632,210015244656747),(1636,1297089475482230814),(1637,210015244656687),(1648,188022797148227),(1653,3416099),(1658,115463853326510728799469599),(1662,1139544862318403771),(1674,6174425113),(1686,66527701696553),(1693,22817513501),(1700,8120631351),(1706,4563738649),(1712,69827109331035),(1714,544988887333142548),(1724,8523817057),(1760,1035951068121186399),(1761,1144052858850607199),(1763,9298239979326039646332),(1783,138549740404773),(1800,172631714652202),(1810,123157785346099),(1812,66525017301029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2194786 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1d345ec8a89026d 0x273c02d83610572 0x9e42af81a3082a 0x7419a862705b2) (w 0x19a2031c52d0ce6 0x2dc4e785a9079a 0x1bc314801480df 0xb6400982790a5a)) (q (w 0x157c0208011065a 0x56020801100c6 0x18e19681330039 0x9e42a9806100dd) (w 0x23c145406185b2 0xcd420a805b13ba 0x239c6e084890abe 0x19cc13c8063002a))) (q (q (w 0x4403080410026 0x4a00ac011005a 0x2e4058801507ca 0x2d5a020c0150026) (w 0x31c592843b0bb2 0x104412863f08d6 0x44001859f0026 0x205445e4041802a)) (q (w 0x442af805880c7 0x14b400980150ce6 0x14cc2a140418082 0x283431e83890f7a) (w 0x24640094059898e 0x5445d827f0006 0x154c312800300b2 0x54020801d00c6)))) (q (q (q (w 0xc5f080110026 0x2a2009c0150026 0x33f431483210242 0x440168012802b) (w 0x228402d84148027 0x18fc19a82d50abe 0x9e436889170f7e 0x4419680610146)) (q (w 0x4c0088339003e 0x6c02d800a803f 0x7c051812f0666 0x5f2005c0110026) (w 0x2c00f80030026 0x7c001800b0066 0x3aa005c011005a 0xce4000800b065a))) (q (q (w 0x1c02387948023 0x4400580d70352 0x32009c32d01b6 0x40c5f0401b825a) (w 0x8840b7401f8016 0x106005801f005b 0x1f400e832d0035 0x3032008c0110016)) (q (w 0xb2023c8a91c4a 0xce400580471ac2 0x4619680110026 0xbbc0764013817e) (w 0x29246708d3b013e 0x57c59d80411382 0x12243df87bd13a6 0x208c463864104fe))))) (q (q (q (q (w 0x4400184bd003e 0x4400180330026 0x7e0b985268027 0x4405f800313f1) (w 0x281c505801e805b 0x6a41b586b30f7e 0x22d4481827f0c7e 0x2fc0168823118e)) (q (w 0x44001800b0caa 0xc2200fc01300fa 0xc840778b25014a 0x6c2cf801d0c52) (w 0x4c03e801d003e 0x6c2009c0010016 0x17400580d70132 0x8a00dc0130022))) (q (q (w 0x9fc040401f9926 0x840df8c18805b 0x94016802f00a6 0xf409780eb00e6) (w 0x254051801b000e 0x2c06b801100ba 0x1aa016c0130142 0x6c00b8021025e)) (q (w 0x254016807d0912 0x2c06b801100ba 0x53a008c0130142 0x22fa009c00b0206) (w 0x226200bc013065a 0x5c00988cf15d6 0xdba00bc00b0206 0x5c4518919065a)))) (q (q (q (w 0x165200bc00b0206 0x4c45f82db09ca 0x4e00880170302 0xa145928a070249) (w 0x18f448c80890f7e 0x228c03c82db09ca 0x2c00b81810026 0x40a009c8150022)) (q (w 0x5409940178016 0x4e0088013003a 0x25cc00ac5950049 0x6a41408a2b0e06) (w 0x760d8805c8037 0x17c00d80db065a 0x26400580d70022 0xce400e402d811a))) (q (q (w 0x5200ec00b01ae 0x28c02f802d05a2 0x2c06b8011003a 0x4e009808d0132) (w 0x1eaa00acbfd000d 0x2c940638a590bb2 0x7641286250b3e 0x209400e80150019)) (q (w 0x1c00b80130022 0x40402e40078026 0x2d9c3bd81b11456 0x23404c800b01ae) (w 0x360038001007a 0xbac051800b03fd 0x1c0008011001a 0x1dc230807a8027)))))) (q (q (q (q (q (w 0x1c4c0bf82450042 0x17449385a704fe 0x35c01e832d0cde 0x417580a30016) (w 0x844338400b8642 0x31c0058a590cc2 0x1c000801301b6 0x4400688250c4a)) (q (w 0xcdc29f81228003 0x15440e7814b0412 0x5ec0888374800f 0x3c13b814f0326) (w 0x8a419f86211166 0x110c2a88583004e 0xa14011400b8002 0x3648c83990506))) (q (q (w 0x1efc18b886b111a 0x34b4459863d0fa2 0x2e003800b0002 0x240445680271a59) (w 0x400381030016 0x4628b80308017 0x6c080400b8016 0x187c30b8277152e)) (q (w 0xb442a88443009e 0x1c008802501ae 0x3524462400b8016 0x1142009c0010023) (w 0x1efc4e080c9001a 0x2054447400d8c7a 0x1f4418b800d002b 0xc00980270006)))) (q (q (q (w 0x6f410488b2801b 0x227c064827f0002 0x5e00088c50002 0x5fc04e810d0261) (w 0x50413980690222 0x154422185ad085e 0x270c00dc5d50a2e 0xc31e87bf1382)) (q (w 0x175400b80150192 0x172006c00b001a 0x2c001800d00ca 0xccc00483e48017) (w 0x3624385948013 0x88c225813f1639 0x270450582630a52 0x162c2c68283140e))) (q (q (w 0x53c69689190f7e 0x207c4598def0c7e 0x1c46240158002 0x13cc00a8001102a) (w 0xc0038102802b 0x44808015000f 0x279400682fe802b 0x54005863d0f7e)) (q (w 0x18f41ff87be801b 0x36003800c802b 0x74c067816112a5 0x154457f80e50722) (w 0x2bfa00bc5d50a2e 0x175428b8017076a 0x18fc3de8a49003b 0x34003890f0022))))) (q (q (q (q (w 0x6a008c0010072 0x440068007002a 0x8e454b850a800f 0xfc30f861704e2) (w 0x142a884610886 0x24003400d8bba 0x28ac38187c2800f 0x401480d70202)) (q (w 0xdfc04d87328013 0x25841c0852b0976 0x2402e827f0d6e 0x110c2a880d70352) (w 0x2402280ac8013 0x1c04c800b08c2 0x36c18886c88013 0xa42ca832d090e))) (q (q (w 0x26400480030002 0x72004c0070016 0x280a008c01701ba 0x121c25d87330e0a) (w 0x11842a885950702 0x4402e827f0886 0x1c051800b0072 0x2c00680010012)) (q (w 0x10c66480fc800f 0xec0d786db0d42 0x10c4116838304b6 0x259c52486cb096a) (w 0x1f1c14182851382 0x2cec3df87c50f7a 0xb5406486411232 0x440f889f11f2)))) (q (q (q (w 0x8c71483628013 0x30ac0828bff050a 0x33ac31c87bf13ca 0x3631c800b8f7e) (w 0x3448740098012 0x1c27980010012 0x22cc6f7815a8013 0xda006c001103e)) (q (w 0x9fc00681df01f6 0x259c4db84311536 0x1ef45038ceb122e 0x2432087bf0f8a) (w 0x400388f9121e 0x165439c8294801b 0x56161810301a2 0x18ea006c009001a))) (q (q (w 0x54006800b8016 0x79c08140098012 0x23541a088c4801b 0x1ef448b8a2b04fe) (w 0x24006863f0f7e 0x53c446400d8002 0x1f444c81e70206 0x4f407b4017800a)) (q (w 0x5431f87bf1382 0x1f42478b47002e 0x24002800d004e 0x6a4169802a8013) (w 0x97c22d80510466 0x2a6c13f828503e6 0x29245058bff19d6 0x4e43df89e51856))))))) (q (q (q (q (q (q (w 0x259c3de89b7130e 0x542006c6390f8a 0x33ac48b8c2b0166 0x5650389c113ca) (w 0x1441c18d550465 0xa140f9804908b6 0x5e04a827f0506 0x30ac05986f701e5)) (q (w 0x1ae44c987d50ef6 0x2a6c4c38155002e 0x543ac87890fc2 0x8401480950f32) (w 0x31da00bc0010146 0x6e18c849f0196 0x1e0048007002d 0x7613c82e500d9))) (q (q (w 0x362013c281022d 0xa2015c0c318b6 0x4013807d059e 0x264014801b0056) (w 0xae0008005004e 0xb61a085ef01b5 0x264013802b0006 0x1c03e8005091e)) (q (w 0x1e00080090052 0x2614f82a11391 0xae4878dc314d9 0x431e87bf002a) (w 0x235419688c4805f 0x7c22640318002 0x270467585f5027a 0x190424487bf140e)))) (q (q (q (w 0x2c00088ef1202 0x1c017807d000a 0xae000802a803f 0x36405800d11cd) (w 0xa8414e8a13089d 0x1f84033402f892a 0x370400e89170ee2 0x125413c855f112e)) (q (w 0x166c045825e8067 0x1ef402680f7136e 0xcc31c81050f7e 0x3401784950032) (w 0x40c16a82c3006a 0x3600f80070006 0x34478802f17fd 0xce4003801f0056))) (q (q (w 0xa62006c01f0006 0x313c36d87450562 0x125457b803b1586 0x1ddc2958383070a) (w 0x1f643bf874f136e 0x26417f87d50f9e 0x125404a86010022 0x405180290142)) (q (w 0x28c0978c1e8023 0x6a4008805d04fe 0x6616c80348023 0x7e00c801d0109) (w 0x28424a812f1671 0x7c01280010052 0x4406b801900ba 0x1c1c3e180d68023))))) (q (q (q (q (w 0x197c01287d5003e 0x26406d831110e6 0x4403e80050666 0x401480a1092a) (w 0xb40144011802e 0x400280270132 0x35c00e8090802f 0x264c012877b168a)) (q (w 0x26401380171a2a 0x28424a8011000a 0x1c01c80010052 0x402008c001001a) (w 0x34051801910fe 0x5e0088003000e 0x25409782190cf1 0x28c00080290142))) (q (q (w 0x5c0068021000e 0x4bc06f8e10802f 0x197c3e7871b0e42 0x26404680db0622) (w 0x5c03e80050682 0x1c0508495012a 0x44001800d0052 0xcb46e340058002)) (q (w 0x330448085170296 0x26dc0028907121e 0x18f43de800b0002 0x1c0058012800f) (w 0x226c303840e800f 0x146407388a10292 0x52c0e781430a36 0xc08182d5065a)))) (q (q (q (w 0x1e00280070586 0x26dc1528677121d 0x36000863b0f7a 0xc3c00740118016) (w 0xe241bf83b1086e 0x34c05d810f14ea 0x354206804500ae 0xb5429d84610302)) (q (w 0x1400380030206 0x1400380110002 0x2c0008144801f 0xce40014011801e) (w 0x2b1a007c00f0022 0x359458981db00aa 0x466758a070912 0x207c008807d000d))) (q (q (w 0x54c3df88ef120e 0x1e0008005001e 0x1c1648acd0061 0x2c00081530f7e) (w 0xcb4568815c800f 0x1400780070006 0x1f400640078002 0x23bc483881f0022)) (q (w 0x8c004400b8002 0x313c6758917050a 0x281c4e088190016 0x23bc48381530f7e) (w 0x4002800f000e 0xc546bc811e8013 0x76c106400b8002 0x33ac51a8c2b0cb2)))))) (q (q (q (w 0x123c5378a0713ca 0x3c004800b00fa 0xa2003c005000e 0x260008007002a) (w 0x40148a450201 0x25c02a822a8017 0x36c383858f1316 0xa400587d5065a)) (q (w 0x27ac5c9400d8002 0x46a007c18f010e 0x2bf2008cc2b02ee 0x12c08d40138356) (w 0x443ea874f0026 0x33d4665801b001e 0x254006805d04fe 0x405180290b1e))) (q (q (w 0x2438887a50fc2 0x260038005007a 0x361968a2b01b5 0x19643e780271325) (w 0x163c004807d091e 0x1c0148005007a 0x343e740018002 0xc002803d0016)) (w 0x1000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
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
  have u31 := (R u95 Z1534 95)
  have u36 := (R u100 Z1799 100)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2194786 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3910,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1013,Z1958,Z2859⟩,⟨⟨(R u71 Z310 71),Z4009,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 (R u26 Z1223 26) 57),(R Z2326 u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z574,Z4160,Z574,Z574⟩,(R u95 Z1465 95),(R (R Z2461 u44 44) u64 64),Z3551⟩,⟨(R u96 Z784 96),(R u42 Z1698 42),(R Z2752 u125 125),Z3780⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3936,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1060 6),(R u71 Z2002 71),(R Z2911 u128 128)⟩,⟨⟨(R u1 Z373 1),Z4031,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u26 Z1272 26),Z2353,Z3352⟩,⟨Z616,(R u96 Z1511 96),(R Z2537 u114 114),Z3596⟩,⟨(R u26 Z847 26),(R u100 Z1833 100),Z2782,Z3824⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3963,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1105,Z2051,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u42 Z428 42),Z4073,(R u42 Z428 42),(R u42 Z428 42)⟩,(R Z1372 u123 123),Z2385,Z3425⟩,⟨(R u70 Z661 70),(R u95 Z1573 95),Z2639,Z3670⟩,⟨Z911,(R Z1874 u5 5),Z2811,Z3860⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3981,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1155 71),(R u100 Z2267 100),Z3201⟩,⟨⟨(R u43 Z490 43),Z4137,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1410,Z2412,Z3486⟩,⟨(R u71 Z721 71),(R (R u96 Z1639 96) u128 128),(R u100 Z2693 100),Z3724⟩,⟨Z952,(R u6 Z1918 6),Z2839,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1028 u5 5),(R u7 Z1968 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4013,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1231 57),(R u42 Z2330 42),Z3320⟩,⟨⟨Z578,Z4164,Z578,Z578⟩,(R Z1479 u125 125),Z2476,Z3568⟩,⟨(R u1 Z800 1),Z1746,(R u50 Z2758 50),Z3786⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3941,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1073 6),Z2011,(R u121 Z2934 121)⟩,⟨⟨(R Z391 u41 41),Z4040,(R Z391 u41 41),(R Z391 u41 41)⟩,(R (R u26 Z1291 26) u58 58),Z2363,Z3375⟩,⟨(R Z627 u69 69),(R u96 Z1523 96),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3613⟩,⟨(R u50 (R u26 Z860 26) 50),(R u100 Z1839 100),Z2793,Z3829⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3969,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1120 7),(R u121 Z2109 121),Z3098⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z4081,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u26 Z1379 26),(R u43 Z2389 43),Z3434⟩,⟨(R u70 Z674 70),(R u95 Z1579 95),(R Z2644 u123 123),Z3696⟩,⟨Z928,Z1883,Z2817,Z3864⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3987,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1170,Z2276,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z506,Z4142,Z506,Z506⟩,(R u96 Z1420 96),Z2424,Z3508⟩,⟨(R u95 (R u71 Z729 71) 95),(R (R Z1661 u41 41) u49 49),Z2704,Z3739⟩,⟨(R Z975 u52 52),(R u6 Z1925 6),Z2844,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3928,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,(R u7 Z1978 7),Z2892⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4018,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1255 121),(R u42 Z2336 42),Z3328⟩,⟨Z590,(R u26 Z1488 26),(R Z2485 u128 128),Z3574⟩,⟨(R u65 Z821 65),(R u100 Z1775 100),(R u50 Z2765 50),Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3945,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1086 70),(R Z2034 u36 36),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R u65 Z405 65),Z4045,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R u26 Z1295 26) u58 58),(R Z2376 u106 106),Z3382⟩,⟨(R u6 Z641 6),(R u96 (R u95 Z1563 95) 96),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3644⟩,⟨(R (R Z896 u90 90) u114 114),(R u100 Z1847 100),(R Z2802 u114 114),Z3835⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3973,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1139 71),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),(R Z3102 u123 123)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z4086,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R u26 Z1389 26),(R u43 Z2394 43),Z3443⟩,⟨Z686,(R u96 (R u95 Z1616 95) 96),(R u100 Z2679 100),Z3712⟩,⟨Z937,Z1892,Z2824,Z3874⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3999,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1196,(R (R Z2301 u41 41) u61 61),(R Z3209 u125 125)⟩,⟨⟨Z527,Z4146,Z527,Z527⟩,Z1434,(R Z2433 u107 107),Z3515⟩,⟨Z746,(R u65 Z1676 65),Z2729,Z3759⟩,⟨Z986,(R u70 Z1941 70),Z2849,Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3932,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1051 u69 69),(R u71 Z1994 71),(R Z2907 u128 128)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4027,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1261 121),Z2343,Z3337⟩,⟨(R Z601 u5 5),(R u26 Z1500 26),(R u121 Z2528 121),Z3579⟩,⟨(R u65 Z835 65),(R u100 Z1828 100),(R u50 Z2770 50),Z3810⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3951,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1099 70),(R u100 Z2043 100),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z417,Z4068,Z417,Z417⟩,(R (R Z1345 u31 31) u59 59),(R Z2381 u106 106),Z3388⟩,⟨(R u6 Z648 6),(R u96 (R u95 Z1567 95) 96),Z2623,Z3663⟩,⟨Z902,(R u100 Z1851 100),Z2807,Z3841⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3977,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1148 71),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z480,Z4132,Z480,Z480⟩,(R u96 Z1406 96),(R u43 Z2399 43),Z3470⟩,⟨(R u7 Z701 7),(R u96 Z1624 96),(R u100 Z2683 100),Z3718⟩,⟨Z947,Z1905,Z2835,Z3878⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4005,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u96 Z1207 96),Z2307,(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R Z550 u44 44),Z4156,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1454 u31 31) u61 61),(R Z2457 u44 44),Z3538⟩,⟨(R u96 Z771 96),(R u65 Z1684 65),(R Z2747 u125 125),Z3763⟩,⟨Z1001,(R u70 Z1949 70),Z2855,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3911,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1019,(R u7 Z1962 7),Z2862⟩,⟨⟨(R u71 Z311 71),Z4010,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 (R u26 Z1225 26) 57),(R Z2327 u125 125),Z3317⟩,⟨⟨Z575,Z4161,Z575,Z575⟩,(R u95 Z1466 95),Z2462,Z3563⟩,⟨Z787,(R u50 (R u42 Z1701 42) 50),Z2753,Z3782⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3937,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1067 6),(R u71 Z2003 71),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z379 1),Z4033,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u26 Z1274 26),Z2357,Z3353⟩,⟨Z619,Z1516,(R u50 Z2560 50),Z3598⟩,⟨(R u50 (R u26 Z854 26) 50),(R u100 Z1834 100),Z2783,Z3826⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3964,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1110,(R u100 Z2054 100),Z3092⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z4074,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,Z1375,Z2386,Z3427⟩,⟨(R u70 Z664 70),(R u95 Z1575 95),(R Z2641 u123 123),Z3689⟩,⟨Z913,(R Z1875 u5 5),Z2813,Z3861⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3982,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u95 (R u71 Z1156 71) 95),Z2268,Z3202⟩,⟨⟨(R u43 Z493 43),Z4138,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1411,Z2416,Z3501⟩,⟨(R u71 Z723 71),(R u1 Z1644 1),(R Z2695 u114 114),Z3733⟩,⟨Z953,(R u6 Z1920 6),Z2840,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1034,(R u7 Z1971 7),(R Z2883 u64 64)⟩,⟨⟨Z315,Z4014,Z315,Z315⟩,(R u57 Z1232 57),Z2332,Z3321⟩,⟨⟨Z579,Z4165,Z579,Z579⟩,Z1481,(R Z2482 u128 128),Z3569⟩,⟨(R u1 Z806 1),(R u43 Z1760 43),(R u50 Z2759 50),Z3787⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3942,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1074 6),Z2019,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z396 65),Z4042,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u26 Z1292 26) u58 58),Z2365,Z3376⟩,⟨Z633,(R Z1532 u90 90),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3620⟩,⟨(R u50 (R u26 Z863 26) 50),(R u100 Z1841 100),Z2794,Z3830⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3970,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1126 7),(R u42 Z2135 42),(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z4082,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,Z1383,Z2390,Z3437⟩,⟨(R u70 Z676 70),(R u95 Z1586 95),(R Z2645 u123 123),Z3707⟩,⟨Z929,Z1886,Z2820,Z3866⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3988,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1184 u32 32),Z2280,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R Z522 u107 107),Z4143,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1421,(R Z2429 u107 107),Z3509⟩,⟨(R u71 Z730 71),(R u65 Z1670 65),(R (R Z2721 u49 49) u61 61),Z3749⟩,⟨(R Z977 u52 52),(R u70 Z1935 70),Z2845,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3929,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1043,(R u71 Z1988 71),Z2901⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4023,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1257 121),(R u42 Z2340 42),Z3331⟩,⟨Z592,Z1490,(R Z2486 u128 128),Z3575⟩,⟨(R u65 Z824 65),(R u100 Z1778 100),(R u50 Z2766 50),Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3946,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1089 70),(R u100 Z2038 100),(R u121 Z2973 121)⟩,⟨⟨(R u65 Z409 65),Z4046,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1322,(R Z2377 u106 106),Z3384⟩,⟨(R u6 Z642 6),(R u96 (R u95 Z1564 95) 96),(R (R Z2617 u49 49) u52 52),Z3645⟩,⟨(R (R Z897 u90 90) u114 114),(R u100 Z1848 100),(R Z2804 u114 114),Z3837⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3974,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1142 71),(R (R (R u42 Z2143 42) u44 44) u58 58),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z474,Z4087,Z474,Z474⟩,(R u26 Z1390 26),(R u43 Z2395 43),Z3445⟩,⟨(R u7 Z691 7),(R u96 (R u95 Z1618 95) 96),Z2680,Z3713⟩,⟨Z939,Z1895,Z2829,Z3875⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4000,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u96 Z1198 96),Z2303,Z3211⟩,⟨⟨Z528,Z4153,Z528,Z528⟩,Z1445,Z2435,Z3517⟩,⟨Z752,(R u65 Z1679 65),Z2730,Z3760⟩,⟨Z998,(R u70 Z1944 70),Z2850,Z3901⟩⟩⟩,⟨⟨⟨⟨Z35,Z3933,Z35,Z35⟩,(R Z1053 u69 69),(R u71 Z1997 71),Z2908⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4028,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1263 u90 90),Z2345,Z3339⟩,⟨(R Z602 u5 5),(R Z1505 u32 32),(R u121 Z2529 121),Z3589⟩,⟨(R u65 Z837 65),(R u100 Z1830 100),(R u50 Z2771 50),Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3952,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1100 70),Z2045,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z421,Z4069,Z421,Z421⟩,(R Z1346 u59 59),Z2382,Z3390⟩,⟨(R u6 Z650 6),(R u96 (R u95 Z1569 95) 96),Z2624,Z3665⟩,⟨Z903,Z1852,Z2808,Z3854⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3978,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u95 (R u71 Z1150 71) 95),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u43 Z481 43),Z4134,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u96 Z1407 96),(R u43 Z2401 43),Z3471⟩,⟨(R u7 Z704 7),(R u96 Z1625 96),(R u100 Z2690 100),Z3719⟩,⟨Z949,(R u6 Z1909 6),Z2836,Z3879⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4006,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1212,Z2309,(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨(R Z551 u44 44),Z4157,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u95 Z1456 95),(R (R Z2458 u44 44) u64 64),Z3545⟩,⟨(R u96 Z775 96),(R u65 Z1685 65),(R Z2748 u125 125),Z3775⟩,⟨Z1002,(R u70 Z1950 70),Z2856,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3912,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1022,(R u7 Z1965 7),Z2863⟩,⟨⟨(R u71 Z312 71),Z4011,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 (R u26 Z1226 26) 57),(R Z2328 u125 125),Z3318⟩,⟨⟨Z576,Z4162,Z576,Z576⟩,(R u95 Z1468 95),Z2463,Z3564⟩,⟨Z792,(R u50 (R u42 Z1710 42) 50),(R u50 Z2754 50),Z3783⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3938,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1069 6),(R u71 Z2004 71),(R u121 Z2932 121)⟩,⟨⟨(R u1 Z382 1),Z4034,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u26 Z1275 26),Z2358,Z3372⟩,⟨Z622,Z1517,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3602⟩,⟨(R u26 Z856 26),(R u100 Z1835 100),Z2787,Z3827⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3967,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1113 7),Z2061,Z3093⟩,⟨⟨(R u26 Z433 26),Z4075,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u26 Z1377 26),(R u43 Z2387 43),Z3432⟩,⟨(R u70 Z667 70),(R u95 Z1576 95),(R Z2642 u123 123),Z3691⟩,⟨Z916,(R Z1876 u5 5),Z2814,Z3862⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3985,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1163,(R u100 Z2269 100),Z3203⟩,⟨⟨Z495,Z4139,Z495,Z495⟩,(R u96 Z1418 96),Z2418,Z3505⟩,⟨(R u95 (R u71 Z726 71) 95),(R u1 Z1647 1),Z2700,Z3735⟩,⟨(R Z973 u52 52),(R u6 Z1923 6),Z2841,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1035,(R u7 Z1976 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4015,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1234 57),(R u42 Z2334 42),Z3323⟩,⟨⟨Z580,Z4166,Z580,Z580⟩,(R u26 Z1486 26),Z2483,Z3570⟩,⟨(R u1 Z809 1),(R u43 Z1763 43),(R u50 Z2760 50),Z3789⟩⟩,⟨⟨⟨Z88,Z3943,Z88,Z88⟩,(R u6 Z1076 6),Z2025,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z399 65),Z4043,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u26 Z1293 26) u58 58),Z2369,Z3378⟩,⟨(R u6 Z635 6),(R u96 (R u95 Z1561 95) 96),Z2594,Z3629⟩,⟨Z872,(R u100 Z1842 100),(R Z2800 u114 114),Z3831⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3971,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1129 7),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),(R (R Z3100 u123 123) u128 128)⟩,⟨⟨Z448,Z4084,Z448,Z448⟩,Z1384,Z2392,Z3439⟩,⟨(R u70 Z679 70),(R u96 (R u95 Z1614 95) 96),(R Z2646 u123 123),Z3708⟩,⟨Z931,Z1889,Z2821,Z3868⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3997,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1187 u32 32),(R (R Z2297 u41 41) u61 61),(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R Z525 u107 107),Z4144,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1425 u90 90),(R Z2430 u107 107),Z3510⟩,⟨(R u95 (R u71 Z732 71) 95),(R u65 Z1673 65),(R (R Z2722 u49 49) u61 61),Z3756⟩,⟨Z983,(R u70 Z1938 70),Z2846,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3930,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1045,(R u71 Z1991 71),Z2904⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4024,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1258 121),(R u42 Z2341 42),Z3333⟩,⟨Z596,Z1491,(R Z2487 u128 128),Z3577⟩,⟨(R u65 Z830 65),Z1784,Z2767,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3949,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1091 70),Z2039,(R (R (R Z2998 u90 90) u106 106) u114 114)⟩,⟨⟨(R u65 Z411 65),Z4047,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1336,(R Z2378 u106 106),Z3385⟩,⟨(R u6 Z644 6),(R u96 (R u95 Z1565 95) 96),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3651⟩,⟨Z898,(R u100 Z1849 100),(R Z2805 u114 114),Z3839⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3975,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u95 (R u71 Z1144 71) 95),(R u43 Z2188 43),Z3158⟩,⟨⟨Z477,Z4088,Z477,Z477⟩,(R u26 Z1391 26),Z2396,Z3446⟩,⟨(R u7 Z695 7),(R u96 (R u95 Z1619 95) 96),(R u100 Z2681 100),Z3715⟩,⟨Z942,(R Z1900 u69 69),Z2833,Z3876⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4003,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u96 Z1200 96),Z2304,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z529,Z4154,Z529,Z529⟩,(R (R Z1450 u31 31) u61 61),Z2437,Z3521⟩,⟨(R Z760 u32 32),(R u65 Z1681 65),Z2733,Z3761⟩,⟨Z999,(R u70 Z1946 70),Z2853,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3934,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1054 u69 69),(R u71 Z1999 71),(R Z2909 u128 128)⟩,⟨⟨Z368,Z4029,Z368,Z368⟩,(R u26 Z1270 26),(R u42 Z2346 42),Z3341⟩,⟨Z610,(R u96 Z1509 96),(R u121 Z2531 121),Z3591⟩,⟨Z840,(R u100 Z1831 100),Z2777,Z3817⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3961,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1102 70),(R u100 Z2048 100),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u26 Z424 26),Z4071,(R u26 Z424 26),(R u26 Z424 26)⟩,(R (R Z1347 u31 31) u59 59),(R u43 Z2383 43),Z3410⟩,⟨(R u6 Z651 6),(R u96 (R u95 Z1570 95) 96),Z2627,Z3666⟩,⟨Z905,Z1860,Z2809,Z3858⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3979,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1152 71),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u43 Z484 43),Z4135,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u96 Z1408 96),Z2410,Z3472⟩,⟨(R u71 Z714 71),(R u96 Z1627 96),Z2691,Z3721⟩,⟨Z950,(R u6 Z1912 6),Z2837,Z3880⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4007,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1216,(R Z2323 u125 125),(R (R (R Z3237 u31 31) u59 59) u61 61)⟩,⟨⟨(R Z553 u44 44),Z4158,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u95 Z1457 95),(R Z2459 u64 64),Z3546⟩,⟨(R u96 Z777 96),Z1687,(R Z2750 u125 125),Z3776⟩,⟨Z1003,(R u70 Z1951 70),Z2857,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3921,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1025 u5 5),(R u7 Z1967 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z313 71),Z4012,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1229 57),Z2329,Z3319⟩,⟨⟨Z577,Z4163,Z577,Z577⟩,Z1471,Z2474,Z3566⟩,⟨(R u1 Z795 1),(R (R Z1744 u106 106) u114 114),Z2755,Z3784⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3940,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1071 6),Z2005,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z385 1),Z4039,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u26 Z1277 26),Z2359,Z3373⟩,⟨Z625,(R u96 Z1522 96),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3603⟩,⟨(R u50 Z858 50),(R u100 Z1837 100),Z2788,Z3828⟩⟩,⟨⟨⟨Z188,Z3968,Z188,Z188⟩,(R u7 Z1116 7),(R u121 Z2107 121),Z3094⟩,⟨⟨(R u42 Z434 42),Z4076,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u26 Z1378 26),(R u43 Z2388 43),Z3433⟩,⟨(R u70 Z668 70),(R u95 Z1578 95),Z2643,Z3692⟩,⟨Z919,Z1880,Z2815,Z3863⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3986,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1167,(R (R Z2272 u106 106) u107 107),Z3204⟩,⟨⟨Z503,Z4141,Z503,Z503⟩,(R u96 Z1419 96),Z2422,Z3506⟩,⟨(R u71 Z727 71),(R u1 Z1653 1),Z2703,Z3737⟩,⟨(R Z974 u52 52),(R u6 Z1924 6),Z2843,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1037,(R u7 Z1977 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4017,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1235 57),(R u42 Z2335 42),Z3327⟩,⟨⟨Z586,Z4167,Z586,Z586⟩,(R u26 Z1487 26),(R Z2484 u128 128),Z3572⟩,⟨(R Z814 u49 49),(R Z1769 u36 36),(R u50 Z2764 50),Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3944,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1077 6),(R Z2033 u36 36),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z403 65),Z4044,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R u26 Z1294 26) u58 58),Z2371,Z3380⟩,⟨(R u6 Z638 6),(R u96 (R u95 Z1562 95) 96),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3642⟩,⟨(R (R Z895 u90 90) u114 114),(R u100 Z1846 100),(R Z2801 u114 114),Z3833⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3972,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1132 u31 31),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z4085,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1385,(R u43 Z2393 43),Z3441⟩,⟨Z682,(R u96 (R u95 Z1615 95) 96),Z2678,Z3710⟩,⟨Z933,Z1890,Z2823,Z3873⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3998,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u96 Z1194 96),(R (R Z2299 u41 41) u61 61),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z526 u107 107),Z4145,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1428,(R Z2431 u107 107),Z3512⟩,⟨Z739,(R u65 Z1675 65),(R (R Z2725 u49 49) u61 61),Z3758⟩,⟨Z985,(R u70 Z1940 70),Z2847,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3931,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1048,(R u71 Z1993 71),(R Z2906 u128 128)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4026,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1260 121),(R u42 Z2342 42),Z3335⟩,⟨Z599,(R u26 Z1499 26),(R u121 Z2525 121),Z3578⟩,⟨(R u65 Z834 65),(R Z1798 u107 107),Z2768,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3950,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1093 70),(R u100 Z2042 100),Z3052⟩,⟨⟨(R u65 Z412 65),Z4063,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1344 u31 31) u59 59),(R Z2380 u106 106),Z3386⟩,⟨(R u6 Z647 6),(R u96 (R u95 Z1566 95) 96),(R (R Z2619 u52 52) u59 59),Z3661⟩,⟨Z900,(R u100 Z1850 100),Z2806,Z3840⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3976,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1146 71),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3178⟩,⟨⟨(R u43 Z478 43),Z4089,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1395,Z2398,Z3469⟩,⟨(R u7 Z697 7),(R u96 (R u95 Z1621 95) 96),Z2682,Z3716⟩,⟨Z945,(R Z1901 u69 69),Z2834,Z3877⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4004,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u96 Z1204 96),Z2306,(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R Z549 u44 44),Z4155,(R Z549 u44 44),(R Z549 u44 44)⟩,(R (R Z1451 u31 31) u61 61),(R (R Z2456 u44 44) u64 64),Z3524⟩,⟨(R Z763 u32 32),(R u65 Z1682 65),Z2736,Z3762⟩,⟨Z1000,(R u70 Z1947 70),Z2854,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3935,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1057,(R u71 Z2000 71),(R Z2910 u128 128)⟩,⟨⟨(R u1 Z370 1),Z4030,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u26 Z1271 26),(R u42 Z2348 42),Z3351⟩,⟨Z612,(R u96 Z1510 96),(R u121 Z2532 121),Z3593⟩,⟨Z845,(R u100 Z1832 100),Z2781,Z3823⟩⟩,⟨⟨⟨Z141,Z3962,Z141,Z141⟩,(R u70 Z1103 70),(R u100 Z2049 100),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u42 Z425 42),Z4072,(R u42 Z425 42),(R u42 Z425 42)⟩,(R (R Z1348 u31 31) u59 59),Z2384,Z3422⟩,⟨(R u6 Z653 6),(R u95 Z1571 95),Z2632,Z3668⟩,⟨Z907,Z1869,Z2810,Z3859⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3980,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u95 (R u71 Z1153 71) 95),(R u100 Z2266 100),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u43 Z487 43),Z4136,(R u43 Z487 43),(R u43 Z487 43)⟩,Z1409,Z2411,Z3477⟩,⟨(R u95 (R u71 Z720 71) 95),(R u96 Z1630 96),(R u100 Z2692 100),Z3722⟩,⟨Z951,(R u6 Z1914 6),Z2838,Z3881⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4008,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 (R u26 Z1220 26) 57),(R Z2325 u125 125),(R u95 Z3257 95)⟩,⟨⟨Z569,Z4159,Z569,Z569⟩,Z1462,(R (R Z2460 u44 44) u64 64),Z3550⟩,⟨(R u96 Z781 96),Z1693,(R Z2751 u125 125),Z3778⟩,⟨Z1008,Z1952,Z2858,Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
