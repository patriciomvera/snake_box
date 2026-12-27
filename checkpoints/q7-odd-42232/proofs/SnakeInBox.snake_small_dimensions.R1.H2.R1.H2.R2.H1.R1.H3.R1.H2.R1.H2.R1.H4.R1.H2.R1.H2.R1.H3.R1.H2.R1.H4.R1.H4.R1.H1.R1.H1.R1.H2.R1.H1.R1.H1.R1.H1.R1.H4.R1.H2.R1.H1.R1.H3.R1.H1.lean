import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2170241 : Store4 := (node (node (node (node (node (lf 155653) (lf 31338833158153) (lf 6376005711) (lf 1187845)) (node (lf 1695903) (lf 797232803100295312) (lf 14698496154) (lf 12215001142)) (node (lf 18143619768329) (lf 12416639129) (lf 15638249672) (lf 126456320278586)) (node (lf 53328528777241) (lf 5167947843) (lf 3293453) (lf 53328528777241))) (node (node (lf 172037) (lf 10994520702001000833058) (lf 8781650092566125297862) (lf 14228168788)) (node (lf 5570224147) (lf 12282388643) (lf 69825498701855) (lf 1032209)) (node (lf 7969822190145161576584) (lf 104466155454634) (lf 1957999) (lf 14228111444)) (node (lf 12013838499) (lf 13490512067) (lf 3211553) (lf 12013838499))) (node (node (lf 40134926082057) (lf 11611234469) (lf 6107586579) (lf 10201653272)) (node (lf 46731190542357) (lf 101167217918100) (lf 843875) (lf 102265856147496)) (node (lf 1946378261) (lf 11732412989545260630046) (lf 131407344681134) (lf 1946378261)) (node (lf 99517413531813) (lf 43985364615176) (lf 3309885) (lf 99517413531813))) (node (node (lf 1417361) (lf 11879702699) (lf 14899937478) (lf 1106016)) (node (lf 7822230220957683957892) (lf 855785096552431766) (lf 6577225764) (lf 128654940913716)) (node (lf 2080595991) (lf 5033730115) (lf 8523595838) (lf 2080595991)) (node (lf 100616656707747) (lf 129206509461699) (lf 3342673) (lf 100616656707747)))) (node (node (node (lf 1204357) (lf 97318121824421) (lf 6375989319) (lf 10201636888)) (node (lf 139273) (lf 3557187619) (lf 53332555816989) (lf 14227767313)) (node (lf 252219172996694024) (lf 101716973658265) (lf 61030076801067) (lf 116561655005256)) (node (lf 10805829785) (lf 5704884293) (lf 3244303) (lf 10805829785))) (node (node (lf 1220741) (lf 129205167038635) (lf 53331750395977) (lf 1089632)) (node (lf 12013707411) (lf 6863008549520194945170) (lf 12913288357382577569822) (lf 100065759117336)) (node (lf 10404224882845128286226) (lf 33539064504365) (lf 7449960495) (lf 14630715482)) (node (lf 1351717) (lf 15503794375) (lf 3162407) (lf 1351717))) (node (node (lf 110512261243017) (lf 1417381) (lf 51132995510293) (lf 12080701492)) (node (lf 86321931657363) (lf 34638441930791) (lf 7181492323) (lf 11275075624)) (node (lf 6241394717) (lf 12819292335) (lf 7382630448) (lf 6241394717)) (node (lf 30239321546787) (lf 8560262142083443769540) (lf 3195205) (lf 30239321546787))) (node (node (lf 1679493) (lf 12819226795) (lf 14899789974) (lf 15704580202)) (node (lf 10256524826167014998022) (lf 31339772813337) (lf 60480052543526) (lf 109963377180726)) (node (lf 10805829787) (lf 3615931174303144902723) (lf 3195139) (lf 10805829787)) (node (lf 127005875314855) (lf 1053955576194228418) (lf 3211615) (lf 127005875314855)))) (node (node (node (lf 1335431) (lf 128104984289445) (lf 14966989007) (lf 12080685108)) (node (lf 1187977) (lf 3691405331) (lf 53332555767837) (lf 786449)) (node (lf 88520954929289) (lf 34638710399019) (lf 16040943787) (lf 128656283091016)) (node (lf 2617548835) (lf 117111747322053) (lf 3195157) (lf 2617548835))) (node (node (lf 188423) (lf 837765199746654370) (lf 101553310987325458780586000) (lf 15704563818)) (node (lf 801725406134829203) (lf 33538661720085) (lf 53332690051153) (lf 119856968712216)) (node (lf 102815008776339) (lf 1564735) (lf 8523735119) (lf 983136)) (node (lf 3557072931) (lf 15503843527) (lf 3309867) (lf 3557072931))) (node (node (lf 630801) (lf 7449485359) (lf 50583239688212) (lf 12483354682)) (node (lf 117108525670547) (lf 252231819058266134) (lf 15772475619) (lf 11275321384)) (node (lf 3394471143134332141588) (lf 1564849) (lf 811059) (lf 3394471143134332141588)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 3211591) (lf 56628540153895))) (node (node (lf 9961593105864873607174) (lf 16040583343) (lf 119311307448473) (lf 1106046)) (node (lf 100615985504407) (lf 31339638497305) (lf 128108608413863) (lf 126456051843126)) (node (lf 12819095707) (lf 13624729795) (lf 3178761) (lf 12819095707)) (node (lf 127005875364007) (lf 6241755205) (lf 3342703) (lf 127005875364007)))) (node (node (node (lf 1597603) (lf 8560118005452542083208) (lf 16040714443) (lf 12483338298)) (node (lf 1204243) (lf 12550840499) (lf 53332690034767) (lf 15704342545)) (node (lf 119307817394325) (lf 270248416591036442) (lf 1071985919098699946) (lf 14227865684)) (node (lf 3422871587) (lf 1630279) (lf 3277079) (lf 3422871587))) (node (node (lf 1237127) (lf 3288703013) (lf 6107603027) (lf 1089662)) (node (lf 29139004465171) (lf 101716973740197) (lf 53332622934048) (lf 10201530392)) (node (lf 981871590655615122) (lf 69823216705583) (lf 69826438291503) (lf 15436071014)) (node (lf 3557138469) (lf 43985364631620) (lf 3326257) (lf 3557138469))) (node (node (lf 630813) (lf 4228243495) (lf 118761551593620) (lf 14228185172)) (node (lf 117110136316053) (lf 105015642742935) (lf 15772442787) (lf 116560312827956)) (node (lf 87971467575444) (lf 1450145) (lf 1851570) (lf 87971467575444)) (node (lf 88858040197222780681601030) (lf 120410416455883) (lf 3195211) (lf 88858040197222780681601030))) (node (node (lf 1302663) (lf 3288703017) (lf 423388948615282762) (lf 11275477032)) (node (lf 12282159251) (lf 12416639157) (lf 1044962122311188646) (lf 109963645616186)) (node (lf 14966841503) (lf 1613893) (lf 3178765) (lf 14966841503)) (node (lf 8486322024707295297670) (lf 14027432133) (lf 57349) (lf 8486322024707295297670))))) (node (node (node (node (lf 286739) (lf 252227970163589156) (lf 7449747535) (lf 1089553)) (node (lf 1695919) (lf 1466419) (lf 122060489179290) (lf 12483436602)) (node (lf 18143619751945) (lf 101717107875993) (lf 15638249640) (lf 128655343566906)) (node (lf 10625473221738958618640) (lf 5704818755) (lf 3326221) (lf 10625473221738958618640))) (node (node (lf 303109) (lf 10994736874783114616866) (lf 1712209) (lf 14630469637)) (node (lf 3025491222364862709779) (lf 12282388627) (lf 69825364451407) (lf 1187966)) (node (lf 7969822190145161560200) (lf 104466155454618) (lf 7449960551) (lf 14630518874)) (node (lf 15235063971) (lf 127007083520195) (lf 3277089) (lf 15235063971))) (node (node (lf 79790579942186610048679940) (lf 1417387) (lf 12470404363979179180050) (lf 11274616839)) (node (lf 46732801155093) (lf 99517749035156) (lf 876643) (lf 109962437656616)) (node (lf 4093878299) (lf 12819325111) (lf 131407076245678) (lf 4093878299)) (node (lf 774711505958748292) (lf 128106595147973) (lf 3277119) (lf 774711505958748292))) (node (node (lf 1679505) (lf 11879702695) (lf 14899937430) (lf 15435874311)) (node (lf 1237015) (lf 855784546461073558) (lf 557092) (lf 12080578612)) (node (lf 6375596059) (lf 5570601027) (lf 69826371108926) (lf 6375596059)) (node (lf 127004935774371) (lf 129207314800843) (lf 3195219) (lf 127004935774371)))) (node (node (node (lf 1335429) (lf 128104984289447) (lf 7449731143) (lf 11274616837)) (node (lf 270353) (lf 3557187603) (lf 51133398294605) (lf 14228267092)) (node (lf 252219172996677640) (lf 12416524441) (lf 60480320979018) (lf 119860189937736)) (node (lf 10805813401) (lf 97926090784102505085681668) (lf 3260687) (lf 10805813401))) (node (node (lf 1351813) (lf 102816082649251) (lf 5436448841) (lf 15435874309)) (node (lf 10403111059) (lf 1482805) (lf 14967070927) (lf 102264782405656)) (node (lf 10404368998033204142098) (lf 33539064504349) (lf 8523735143) (lf 14630764634)) (node (lf 29139809902627) (lf 13893165251) (lf 3227943) (lf 29139809902627))) (node (node (lf 6198790635083801870468) (lf 1433647) (lf 50583239802948) (lf 12214255623)) (node (lf 99516071190675) (lf 34638307680295) (lf 6913024067) (lf 126455112319016)) (node (lf 4093878293) (lf 12819292319) (lf 7382630448) (lf 4093878293)) (node (lf 56627600613411) (lf 7969930299079227113608) (lf 3227973) (lf 56627600613411))) (node (node (lf 1417373) (lf 16040452267) (lf 14564368585) (lf 983047)) (node (lf 10256632915856606773254) (lf 66524279136309) (lf 56631426072614) (lf 116560447045686)) (node (lf 10805829783) (lf 13356277955) (lf 3219847) (lf 10805829783)) (node (lf 100617059360931) (lf 1053962173398221003) (lf 3277151) (lf 100617059360931)))) (node (node (node (lf 1597575) (lf 6789194545579406164104) (lf 16040730831) (lf 12214255621)) (node (lf 1319057) (lf 3959840803) (lf 12839366271999406604316) (lf 1187936)) (node (lf 119307817394327) (lf 34638576115739) (lf 15772442827) (lf 13422755912)) (node (lf 2885984291) (lf 918844288368394372) (lf 3162391) (lf 2885984291))) (node (node (lf 319495) (lf 1053937981860438178) (lf 114912858317001) (lf 983045)) (node (lf 1220629) (lf 270246767524986916) (lf 53332690051105) (lf 10201333784)) (node (lf 120409073901723) (lf 34638576148527) (lf 8523735087) (lf 1032288)) (node (lf 29140078370853) (lf 8486430125394151096454) (lf 3178801) (lf 29140078370853))) (node (node (lf 237573) (lf 3154468903) (lf 119311307415701) (lf 13422362631)) (node (lf 117110136283283) (lf 279253966913847318) (lf 15504007363) (lf 100067638165556)) (node (lf 10805813403) (lf 1564833) (lf 679987) (lf 10805813403)) (node (lf 56628003266595) (lf 8560262142083443753096) (lf 3227975) (lf 56628003266595))) (node (node (lf 1302673) (lf 8781505959783715651750) (lf 119311240331416) (lf 10200743953)) (node (lf 10671562903) (lf 66524279119913) (lf 131407143297191) (lf 128655075131446)) (node (lf 14966579355) (lf 15235342531) (lf 3211529) (lf 14966579355)) (node (lf 6715398561535624495238) (lf 14027432139) (lf 3252619) (lf 6715398561535624495238)))) (node (node (node (lf 873787397950718084) (lf 8560118009301034123400) (lf 14966972615) (lf 13422362629)) (node (lf 1543675923) (lf 12148170915) (lf 69825498701915) (lf 15704662122)) (node (lf 6789122479188201341064) (lf 279255615845777434) (lf 1925325) (lf 126458065109076)) (node (lf 6644129827) (lf 12027628456416746422278) (lf 3195163) (lf 6644129827))) (node (node (lf 1368199) (lf 4094042157) (lf 5704933443) (lf 1187847)) (node (lf 46731190509587) (lf 101716973740181) (lf 53332622835744) (lf 10201579544)) (node (lf 981886983952621714) (lf 69823216705567) (lf 110621361574202983892762670) (lf 15704457322)) (node (lf 88253503491431971867082756) (lf 360328107062231048) (lf 3178813) (lf 88253503491431971867082756))) (node (node (lf 630829) (lf 7449468967) (lf 14295793812) (lf 14630469639)) (node (lf 117110136348821) (lf 855785096552530086) (lf 6644342821) (lf 119858847760436)) (node (lf 2214846487) (lf 104465954111648) (lf 69826438225983) (lf 2214846487)) (node (lf 88859811084653856798556166) (lf 120410282221763) (lf 3244363) (lf 88859811084653856798556166))) (node (node (lf 1433735) (lf 11215841098488869093392) (lf 423388948615282714) (lf 12080021521)) (node (lf 12282224791) (lf 101717107974313) (lf 1071984270166769830) (lf 116560715481146)) (node (lf 1318945) (lf 42336097181763) (lf 3195149) (lf 1318945)) (node (lf 1384489) (lf 1712333) (lf 1089543) (lf 1384489))))) (node (node (node (node (lf 548899) (lf 252224121671548936) (lf 6375989323) (lf 1187973)) (node (lf 927837191354318982) (lf 3691421747) (lf 53332555817045) (lf 13422362641)) (node (lf 252219172996694036) (lf 12416622761) (lf 15638003880) (lf 12483231802)) (node (lf 10625756950164884652048) (lf 5167980613) (lf 3162383) (lf 10625756950164884652048))) (node (node (lf 565253) (lf 102816082665643) (lf 53331750412365) (lf 14630821978)) (node (lf 10134659219) (lf 12550824099) (lf 69825364451359) (lf 92369177608216)) (node (lf 1269787) (lf 104466155389082) (lf 8523735147) (lf 126458467762266)) (node (lf 11476983971) (lf 13893181639) (lf 3195173) (lf 11476983971))) (node (node (lf 79791760533807327459983364) (lf 11879686309) (lf 1744981) (lf 11275395112)) (node (lf 46732801187861) (lf 101167217803412) (lf 811075) (lf 116559507521576)) (node (lf 2214830101) (lf 12819325103) (lf 901200) (lf 2214830101)) (node (lf 810742502000967812) (lf 128107668906183) (lf 3350935) (lf 810742502000967812))) (node (node (lf 1286277) (lf 16040468655) (lf 14497136790) (lf 15436144742)) (node (lf 30238247673875) (lf 1515577) (lf 1892455) (lf 12080627764)) (node (lf 6375596055) (lf 6644342851) (lf 3162371) (lf 6375596055)) (node (lf 100617059377319) (lf 129207314768067) (lf 3178845) (lf 100617059377319)))) (node (node (node (lf 1597573) (lf 128105521160359) (lf 7449862223) (lf 11275378728)) (node (lf 401425) (lf 3959873587) (lf 51133398294557) (lf 14630469649)) (node (lf 88520954929301) (lf 833265998702641304) (lf 60480320978986) (lf 13422559304)) (node (lf 725166411895472272) (lf 112713432342723) (lf 3293455) (lf 725166411895472272))) (node (node (lf 1613957) (lf 129205167055019) (lf 6510223437) (lf 15436128358)) (node (lf 12013723795) (lf 29140480991253) (lf 14967070879) (lf 109961363914776)) (node (lf 102814874558611) (lf 1423171021246398492) (lf 7449927759) (lf 15435874400)) (node (lf 2751766563) (lf 127007486173379) (lf 3309863) (lf 2751766563))) (node (node (lf 7379382255801213173892) (lf 3288719399) (lf 50583239802900) (lf 12214919222)) (node (lf 117108257235091) (lf 279253966913945638) (lf 6913024035) (lf 128654135607336)) (node (lf 6241361941) (lf 860289795624386718) (lf 655408) (lf 6241361941)) (node (lf 30239724216359) (lf 8560226109437932765320) (lf 3342661) (lf 30239724216359))) (node (node (lf 1679517) (lf 12819226791) (lf 14564368537) (lf 1106040)) (node (lf 87421443301523) (lf 66524279136297) (lf 60480052314150) (lf 119858981978166)) (node (lf 14966595743) (lf 13624713411) (lf 3227907) (lf 14966595743)) (node (lf 127005338427555) (lf 5167996997) (lf 3318163) (lf 127005338427555)))) (node (node (node (lf 1335443) (lf 8560118009301034123428) (lf 13893198023) (lf 12214902838)) (node (lf 1450129) (lf 3959840787) (lf 12839352759550854397980) (lf 15435874321)) (node (lf 101715094462601) (lf 279256166205636650) (lf 15772442795) (lf 13422805064)) (node (lf 3422855203) (lf 954875284410613892) (lf 3211543) (lf 3422855203))) (node (node (lf 581639) (lf 3020251173) (lf 114912791199888) (lf 1089656)) (node (lf 29138736029715) (lf 270246767524986900) (lf 53332689952801) (lf 126454038577176)) (node (lf 120409073868947) (lf 34638576148511) (lf 69826438324327) (lf 128658296356966)) (node (lf 3020234789) (lf 1646665) (lf 3211569) (lf 3020234789))) (node (node (lf 368645) (lf 4228243499) (lf 14497259716) (lf 13422878792)) (node (lf 99516339658901) (lf 279253416822489110) (lf 15504007331) (lf 102266661453876)) (node (lf 10537361557) (lf 1515697) (lf 6577340466) (lf 10537361557)) (node (lf 56628540137507) (lf 1663051) (lf 3342663) (lf 56628540137507))) (node (node (lf 1433745) (lf 1450033) (lf 1794139) (lf 10201735192)) (node (lf 12282175639) (lf 66524279119897) (lf 1071984270166999238) (lf 12214796342)) (node (lf 12819095703) (lf 15235375299) (lf 3227913) (lf 12819095703)) (node (lf 8486285992611741450374) (lf 13758980293) (lf 3187075) (lf 8486285992611741450374)))) (node (node (node (lf 1089541) (lf 8560118009301034107016) (lf 16040714439) (lf 13422862408)) (node (lf 1812111379) (lf 12148170899) (lf 53332690034719) (lf 983057)) (node (lf 7969714099905612644488) (lf 105015911211163) (lf 1925293) (lf 128657088397396)) (node (lf 11208532131) (lf 12027736546106405347334) (lf 3277083) (lf 11208532131))) (node (node (lf 1630343) (lf 4094009381) (lf 5704933395) (lf 1187975)) (node (lf 46732801122323) (lf 99517816152213) (lf 53332488618016) (lf 98967321215016)) (node (lf 1286173) (lf 69823216672815) (lf 131407411994831) (lf 15704506474)) (node (lf 99517145063587) (lf 40136872591368) (lf 3195197) (lf 99517145063587))) (node (node (lf 9887797121271134814212) (lf 7449600047) (lf 14967054535) (lf 14630838362)) (node (lf 6641530511650192507012) (lf 855785096552530070) (lf 802884) (lf 12080382004)) (node (lf 4228128799) (lf 1597507) (lf 8523726942) (lf 4228128799)) (node (lf 88859811120685952352403462) (lf 129207314784459) (lf 3293515) (lf 88859811120685952352403462))) (node (node (lf 1695879) (lf 11879702697) (lf 14899962058) (lf 12080783412)) (node (lf 6715326495144419672198) (lf 101717107974297) (lf 1071983720075411622) (lf 119859250413626)) (node (lf 53328528793629) (lf 4899512387) (lf 3244301) (lf 53328528793629)) (node (lf 26940786663461) (lf 1679557) (lf 1106053) (lf 26940786663461))))) (node (node (node (node (lf 9518817198302440767492) (lf 252227970163572744) (lf 7449731147) (lf 10200743941)) (node (lf 1187857) (lf 3959857203) (lf 53332555817037) (lf 13422960712)) (node (lf 252215324504653832) (lf 12416622745) (lf 1925227) (lf 12483280954)) (node (lf 10805829789) (lf 5704851525) (lf 3211535) (lf 10805829789))) (node (node (lf 1122437) (lf 102815948431523) (lf 6510223439) (lf 786437)) (node (lf 10403094675) (lf 12550824083) (lf 12913153249393756454942) (lf 98966247473176)) (node (lf 50031738740763) (lf 102816283967642) (lf 7449960527) (lf 128657491050586)) (node (lf 12013854883) (lf 127007486189767) (lf 3227941) (lf 12013854883))) (node (node (lf 79791760605864921497911300) (lf 1450157) (lf 46734814781461) (lf 12080021511)) (node (lf 83418980732527781374738436) (lf 1499191) (lf 811043) (lf 119858042454056)) (node (lf 4093911069) (lf 12819325087) (lf 901168) (lf 4093911069)) (node (lf 1368103) (lf 128107668906181) (lf 3178821) (lf 1368103))) (node (node (lf 1417349) (lf 11745452199) (lf 122060287819926) (lf 15704342535)) (node (lf 30238650343447) (lf 31339772813353) (lf 60480052543558) (lf 102266795671606)) (node (lf 6375858207) (lf 5570617411) (lf 3187075) (lf 6375858207)) (node (lf 127005338443943) (lf 981897982156300482) (lf 3195229) (lf 127005338443943)))) (node (node (node (lf 1204359) (lf 97318121808009) (lf 14027448523) (lf 12080021509)) (node (lf 663569) (lf 3691405347) (lf 53332555767885) (lf 14630920282)) (node (lf 84122774184073) (lf 1531963) (lf 16040943819) (lf 126457259802696)) (node (lf 1335331) (lf 117111478853827) (lf 3326223) (lf 1335331))) (node (node (lf 73735) (lf 129205167022243) (lf 6510223433) (lf 15704342533)) (node (lf 12013756563) (lf 31339638464533) (lf 122610177917086) (lf 116558433779736)) (node (lf 120409073885339) (lf 1423171020843745308) (lf 7449927727) (lf 15704342624)) (node (lf 3020202019) (lf 15503777987) (lf 3195179) (lf 3020202019))) (node (node (lf 7379454313395251101828) (lf 4228259887) (lf 46734747664404) (lf 12482723847)) (node (lf 99516339626131) (lf 279253966913945622) (lf 7181459523) (lf 11275272232)) (node (lf 6241624093) (lf 1564857) (lf 811091) (lf 6241624093)) (node (lf 56628003282983) (lf 8560262138234951729288) (lf 3162439) (lf 56628003282983))) (node (node (lf 918828892453732484) (lf 16040452263) (lf 14564270233) (lf 1032199)) (node (lf 10268893331) (lf 66524279136281) (lf 128108608643271) (lf 12214599734)) (node (lf 10671579287) (lf 15235326147) (lf 3350935) (lf 10671579287)) (node (lf 127005875298467) (lf 5436448837) (lf 3285391) (lf 127005875298467)))) (node (node (node (lf 1597587) (lf 8560081976655523119240) (lf 14966972619) (lf 12482723845)) (node (lf 1712273) (lf 12282405043) (lf 1826911) (lf 15436226662)) (node (lf 88520954912905) (lf 279256166205636634) (lf 15772246187) (lf 119860995244116)) (node (lf 2886000675) (lf 954875284611965060) (lf 3227927) (lf 2886000675))) (node (node (lf 1122439) (lf 4094009387) (lf 114912656949392) (lf 1032197)) (node (lf 46730922074131) (lf 252230719546621972) (lf 53332622934096) (lf 128653061865496)) (node (lf 837756402579759250) (lf 69823216705591) (lf 69826438291535) (lf 15436021862)) (node (lf 3557105701) (lf 44535120437257) (lf 3309873) (lf 3557105701))) (node (node (lf 368669) (lf 7449468971) (lf 14497259668) (lf 14227767303)) (node (lf 117108525703317) (lf 100617327796375) (lf 15772442819) (lf 109963242962996)) (node (lf 10805813397) (lf 1515681) (lf 1859763) (lf 10805813397)) (node (lf 56628540203047) (lf 12175256455500821782594) (lf 3162443) (lf 56628540203047))) (node (node (lf 1695889) (lf 3288719401) (lf 52233044189259) (lf 11274616849)) (node (lf 10671546515) (lf 66524279021593) (lf 1071984270166999206) (lf 12214845494)) (node (lf 14966579351) (lf 1017924579749298371) (lf 3326217) (lf 14966579351)) (node (lf 8486322021408760414342) (lf 1679563) (lf 3219847) (lf 8486322021408760414342)))) (node (node (node (lf 73733) (lf 1400875) (lf 16040845519) (lf 14227767301)) (node (lf 1812127763) (lf 12550856883) (lf 69825498701903) (lf 1187960)) (node (lf 7969822186296669536392) (lf 102816351084699) (lf 15705145516) (lf 14228062292)) (node (lf 11476967587) (lf 12027736546106338197510) (lf 3178785) (lf 11476967587))) (node (node (lf 1122313) (lf 11879686315) (lf 6107586627) (lf 10200743943)) (node (lf 29139004497941) (lf 101167217918116) (lf 1859683) (lf 100066832859176)) (node (lf 2214830107) (lf 69823216672799) (lf 131407411994799) (lf 1032312)) (node (lf 99517413499043) (lf 43985364631560) (lf 3277117) (lf 99517413499043))) (node (node (lf 1286289) (lf 4058562945784431853606) (lf 14966907031) (lf 786439)) (node (lf 7822122132367603810436) (lf 828762948696850582) (lf 802852) (lf 126455917625396)) (node (lf 6375612447) (lf 4765294659) (lf 8523726910) (lf 6375612447)) (node (lf 96218610196643) (lf 120410416439491) (lf 3342667) (lf 96218610196643))) (node (node (lf 1433759) (lf 11879686313) (lf 14899962010) (lf 12214255633)) (node (lf 1253401) (lf 12416639145) (lf 128108608430249) (lf 12483035194)) (node (lf 53328528793625) (lf 46734412128323) (lf 3260685) (lf 53328528793625)) (node (lf 26940786647049) (lf 5436465223) (lf 139269) (lf 26940786647049))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d0609b800900dd 0x11923a1c1e909f1 0x161c038474581ea 0x15a42fb85868e8f) (w 0x75c3a4c00700e2 0xe1c386474b83aa 0x1d3e1d484608e9b 0x1d0a3a8c3370abd)) (q (w 0xa6419147438aae 0x147428d806e8ea7 0x15942fa85788eab 0x1d66003875780ba) (w 0x1d6e26b84d90035 0x13a22b2c565000d 0x15ac2bd475d8a46 0x161c3afc05d0af7))) (q (q (w 0xa94153801a8ec3 0x1c0dc87568ec7 0x1d962b480068eaf 0x1c623b3c4d10ab1) (w 0x5e423f474d8e9a 0x30c36e47698646 0x90c037476b8d66 0x894042476d87ee)) (q (w 0x4cc1ed83df00de 0xf640424225825e 0x6c113822b00de 0x4bc09a8133044a) (w 0xdd426a801a844b 0x8ae1388084844f 0x8aa1bac4c30a19 0x17d42e3422b883a)))) (q (q (q (w 0x131400343db8bae 0x137a20ec56b0ad2 0xe1c27045d78982 0xa1417382b68edf) (w 0x1dce23584648ee3 0x174a3bac439089d 0x7c10345d38be6 0xea427c47778046)) (q (w 0x1dee1d487728ef3 0x1df60118021056d 0x17cc2d5477f850e 0x8c26084e08f03) (w 0x1e163158783804a 0xf023c3c52b0abd 0xbec16f4789885e 0x12b4234478b852e))) (q (q (w 0x8c00f82048f1b 0xa5c17c82dc8f1f 0x1e4e24b84628f23 0xada3cac49b0ac1) (w 0x1e5e0118021050a 0x1dd601280210ee9 0x120a3ccc287056d 0xb723cdc4ab07c6)) (q (w 0xa7c191479d853e 0x166e2fb859a8f3f 0x161e038812b0b0e 0x1e862b0840d0abd) (w 0x15723d1c4970ab9 0x127c25d84038806 0x1e9e13680848f4b 0x157a3c5c1e90f15))))) (q (q (q (q (w 0xea427a47a98a72 0xeee1dd861a8f57 0x13a230dc3430f39 0x13aa3cec4c10a56) (w 0x130427347ad8982 0x127c2b147af8a56 0x1ece0e382048f63 0x15723dac5370ab9)) (q (w 0x125c25d47b78a56 0x12ea3ddc42f0f73 0x15bc2c747bd885e 0xe641dd456f80e2) (w 0x187c231846908d6 0x125c25a84b308a2 0xeee0128021003e 0xd6a2c7c299057d))) (q (q (w 0xa643b347bf84fa 0x149430b862b0c5e 0x15842ae83370a56 0x8400f810b0776) (w 0x38c31b862705de 0x100a3e0c6330c1e 0x17d42cf44038802 0xeec07581850b26)) (q (w 0x17e42b0810b02ca 0x17fc010801f0002 0x1e4431b833100a6 0x1f0430980e30c1e) (w 0x182c0f487848003 0xbe416f800105ee 0x184c071860f052e 0x1e5a000c6330f82)))) (q (q (q (w 0x1e3a029c63305ea 0xbfc171860b038e 0x185c141861b0686 0x8c010877f056e) (w 0x4029861305ea 0x16f2000c0e30c66 0x71c27640538bee 0x162c2f785c28777)) (q (w 0x13d21a0c0710682 0x7bc16f45bd89a2 0x17e60e384fc8b87 0x13f42ffc5210abd) (w 0x78416f43ad875a 0x77e0ef82188f1f 0x1e5a3e0c27f0439 0xea4232479785d6))) (q (q (w 0x1f1623684648f87 0x1dba3e3c29705bd 0xe9c27a47c98a9e 0x1f3617f82da8f97) (w 0x1f3e17f81e90435 0xe52056c0ad01f9 0x13723e8c36d07ea 0x30c15a47d3870e)) (q (w 0x15962b385648fab 0x11322b3c3310641 0x15e402e47d78186 0x1f6624b847e8af3) (w 0x21c07280e70e95 0xad23edc63b0c02 0x1d8403847dd817e 0x15ac1c187648ec3)))))) (q (q (q (q (q (w 0x15a62fb85688ad7 0x13723b2c4c309b9 0x6a3efc4c30712 0x147a3f0c29b053a) (w 0x13aa3f1c06300c2 0xde426e47e583a2 0x1fa61bc87648fcf 0x84a3f5c49708f9)) (q (w 0x1fb604a809103d2 0x15123f7c42f0a99 0xa3416747f1885e 0x1e261c387888fe7) (w 0x15723fac4c309bd 0x7bc27c47f78a4a 0x1fee0f784fc8ff3 0x112a3fec1650975))) (q (q (w 0x6dc15b47ff870e 0x200e14285549003 0xbd433a80f50241 0x2016049809105ca) (w 0x201e07a83010241 0x138a404c0930122 0x10bc25b480b836e 0x203e0e884e8901b)) (q (w 0x30c15b48118982 0x20560db85d69027 0x205e059837908b1 0x140a40cc2850565) (w 0xd0c341481b8752 0x11b406c8122903b 0xbac177867d0cea 0x207e049809105ca)))) (q (q (q (w 0x1f92410c33106b5 0x38c16747e58982 0x209619b85609047 0x60a413c5350ab9) (w 0x1c42c585ef0b46 0x20ae2c480709053 0x1a02416c29d0ab1 0x812402c81f100a)) (q (w 0x13042aa481f8082 0x20c64118462905f 0x1562419c39908c1 0x2ac191475b8eb6) (w 0x20de07e80ad106b 0xee241cc3310abd 0x11421dcc42f070e 0x14842a2483b870e))) (q (q (w 0xebc07e8468907b 0x2bc09b483f802e 0x210e41082ce9083 0x149434b84d10d35) (w 0xcc441148458a56 0x1d3e235874e9047 0x1dc606181b70ee1 0x1f82423c29f0ab1)) (q (w 0xaca3f0c6050c7a 0xb422d4849850e 0xdb41f4484b8052 0x16162fa8584909b) (w 0x213e26084c30e69 0x1b9a428c17508d1 0x1e9a429c287050a 0x3c416e47a78076))))) (q (q (q (q (w 0x13543fc48558696 0x1b4035851e8ff3 0x215e0f782e280db 0x21661468337062d) (w 0xb6a3adc75b0e39 0x13141c5485b83d2 0x173a42ec4df09c6 0xe6c2e7c5b30bea)) (q (w 0x1c42c285b290bf 0x1304274486184f6 0x1c6c29a875a90c7 0xb6c30d80f903d2) (w 0x196431082ff053e 0x7a438d872110c6 0xbfc14f82db038e 0x219610f83748eb7))) (q (q (w 0x5a60b481530319 0x125c23083990f5d 0x84a433c52b0aba 0x13a40d48275038e) (w 0x21a626084df0a8e 0x1182433c46f10cd 0x219c390486b8742 0x21a6295886890cf)) (q (w 0x20d2436c49708c1 0x11fc38b4835854e 0x5bc0bb855d0936 0x1d6c32c883501fa) (w 0x21be390852b0e32 0x21ba41bc16b106d 0xa64190486790ce 0xc8c0b4835a90df)))) (q (q (q (w 0x21ce117832090e3 0x11a243ac49b0ab9 0x14ac3d783990f46 0x126c41348778e42) (w 0x219e433887690f3 0x118407984110109 0x86c1e881e708ca 0x13fc1d4846f0092)) (q (w 0x1d6c41b835a90ef 0x1964433871b10ee 0x14843d148378d16 0x21c42ab84f508d2) (w 0x1c8443b88370d16 0x13fc1d486590d16 0x118241bc8670e36 0x3cc1e880850822))) (q (q (w 0x1964345846f0092 0x13e40e382d090e3 0x5bc19185570506 0x1abc177883501fa) (w 0x1964071871f10e2 0x13fc1d4875b0dd6 0x20dc13e88670e36 0x14842de871c906f)) (q (w 0x125c39087a30fee 0xea427f883708d2 0x1c8241bc8670e36 0xb4407184690f46) (w 0x21de1cc84f490e3 0x21ee0d381a50641 0x38243ec17b06b5 0x172243fc0a702aa))))))) (q (q (q (q (q (q (w 0x2cc15a45c98bee 0x9ec213885e9103 0x151c2a281b906be 0x217e26085d709ba) (w 0x219e27f88670e35 0x220e127824d0599 0x1c74442c3a90b79 0x148429585250e36)) (q (w 0x75c42f87ae910f 0x5bc241485f8f3a 0x20d427c80fd044e 0xea44388469038e) (w 0x1c5c3d1885f0e36 0x1c84443871910ea 0x196434486570c42 0xa1418583b503f6))) (q (q (w 0x1d6c37583050db2 0x89e433883705ca 0xe6a2e5c5f30b95 0x1304273855506ce) (w 0x1742bd85b4906f 0x125c234457b84f6 0x15a62b4800690bf 0x1602433c54f09b9)) (q (w 0xc822c0c05d0bda 0x11fc1f282250ec6 0x125c24d871708fa 0x196434586210976) (w 0xd6c13a854c844b 0x10bc112876382f6 0x149438e82270e12 0x1c8438c842f0a8a)))) (q (q (q (w 0x151a438c2270e12 0x53415a488784ea 0x222e13a887c9113 0xb4415b81b103b5) (w 0xe641df81010206 0x7ec32b820d09fa 0x223638d828505ca 0xe641688101077d)) (q (w 0x223427b84f5038e 0x1c42c485f30b56 0x1c74268822502fe 0x14ac29885250e36) (w 0x1a2432b85210a66 0x1514217828505ca 0xc1436c8719085e 0xc2c357875b0dd6))) (q (q (w 0x1c84113870910e2 0x89e26884fc844b 0xcfc2c4c4a10ac1 0x97412d82cc8b57) (w 0x21c612182328eb7 0xc822c2c58500e1 0x8e415942298452 0x5cc191488d8476)) (q (w 0x224628b8480911f 0x20e2449c0490245 0x1c6c11287210a56 0xf8c18e8518912b) (w 0x158424d87170f36 0x149438e85210662 0x1a2c1a28347010a 0x149438e84d10cb2))))) (q (q (q (q (w 0x157c44a82250e42 0x1c6411287210662 0x22560e382cc844b 0x48244bc3b109f9) (w 0xa7c42d48998092 0x1f4601687d09137 0x21fa426c3f51099 0x24c0b4487f8052)) (q (w 0x70e01581c282d3 0xe5a0e2c02b0389 0xb41c94397805a 0xe5601683948727) (w 0x7e20fac03b03e9 0xec0fb41f98076 0x7ce01d81f283ef 0x8aa07ec03901f9))) (q (q (w 0x24c0c6422b807a 0x13601b804c831b 0xa02025c0370095 0xa40704281812a) (w 0x37e01480de81c3 0x10d206ec02901b9 0x25c21b4435812e 0x13e01b804e886f)) (q (w 0x2b21d9c03d0765 0x7c02340ad8072 0x10e00f8042808f 0x10c2022c01f0089) (w 0x941c54431811e 0xe7601a839c8717 0xe6a1cfc035073d 0xcc0ee439b806a)))) (q (q (q (w 0x76601981d883bb 0x3aa0edc03303b5 0x8c0dd40eb8062 0x9ee046827a8377) (w 0x612063c021018d 0x22c0c141858116 0x3a601880e88307 0x215a42ac30110a9)) (q (w 0x4c41f48578542 0x1d2e019874a907f 0x172003c56d000d 0x15f402e456d8afe) (w 0x1762c1805c8afb 0x1c22bfc58b00e1 0x178c22140718b1a 0x160e2fa85928887))) (q (q (w 0x16422c5c5f50b51 0x17dc2d2458d8bee 0x164e2fb85ae8b23 0x179a2d2c5f70bb1) (w 0x17dc22145a98bee 0x15d62f985748887 0x169a2cbc5f30b2d 0x17cc00345a78be6)) (q (w 0x15b62f7856c800f 0x17722bfc5ef0afd 0x17b403845af8bda 0x15de2e2857680e3) (w 0x1722dcc5c50b71 0xe400d405d8b8a 0x1f603e801a8073 0x6a01bc0370035)))))) (q (q (q (q (q (w 0xf400d403b8076 0x1e603c801a807b 0x6a03dc07b0035 0x197400d45c58c7a) (w 0x1776328801a8bb3 0x6a2f1c6450035 0x190400d45e78cca 0x17be324801a8bdb)) (q (w 0x6a2f9c6550035 0x19c400d45f58cd2 0x18f6336801a8bef 0x6a320c6610035) (w 0x196400d46458c9a 0x3e00780848037 0x212008c0110109 0x17f404240138026))) (q (q (w 0x11e0178046810b 0x112021c02f0085 0x2240234045805e 0x10e0448042808f) (w 0x132022c0890089 0x9c025404d804e 0x13e013804e8097 0x171201bc027006d)) (q (w 0x181404245c58c0a 0x17f61a1879e810b 0x17722ecc6250bb1 0x18342f145dd8c32) (w 0x179e31685e68bc7 0x17ba2f6c6090bd9 0x18742f945ef8c22 0x17d631885f48be7)))) (q (q (q (w 0x18f22fbc6390bed 0x18a432046258c6a 0x190630a86448c7b 0x146200dc6210035) (w 0xec27e46458486 0xa41624649807a 0xec170464d8056 0x1412328c2a90072)) (q (w 0x195627b84fd078a 0x13a32cc0f905b9 0xa6c0e1404f8122 0xafa32ec2c1058a) (w 0x198614d85590346 0x1562332c4d309e9 0xa6c2ac466989ae 0x1bda338c4d90cdb))) (q (q (w 0x1e7e36887390fca 0x4da3f2c07f095d 0x1fdc379489d82e6 0x1192450c825113f) (w 0xdda451c03d0072 0x8c2452c41b082e 0x105c453c5190c8a 0x209439f48a98106)) (q (w 0x13f2455c6f50e0a 0x1cc25741ed83da 0x10410348ad80ee 0xbb435248af85ee) (w 0xbdc35448b185de 0xb02458c8b10d7e 0x109c3b048b381b6 0x6040bf88b5885a))))) (q (q (q (q (w 0x1a7435c84b9096e 0x22de31987310cd6 0x22e6208841b07a1 0x1afa45dc28d0599) (w 0x1b4a45ec6bd05d6 0x22f645e82ed05e6 0x12e43d2848f0ec1 0x60c09f847a917f)) (q (w 0x12e4201857f0b46 0x230621c8485096e 0x2002461c59f0305 0x130438d48c58186) (w 0x23261c4844a918f 0x15942bc88cb891e 0x131c06280bd0652 0x155415b8849098a))) (q (q (w 0x165c41548cd850e 0x23461438554919f 0x4c00780110bb1 0x22c25d468f8d1e) (w 0x10bc1df48d3811e 0x235e261855491ab 0xcec46cc3390ec1 0x237613b854a91b7)) (q (w 0xb3a46fc52510e9 0x121422648e1866e 0x23963fb871c91c7 0xaca473c42f0e21) (w 0xb72474c3290366 0x5dc25748eb81ea 0x1d3c3bd87ab083e 0x23be21484b691db)))) (q (q (q (w 0x72c3a448f1890e 0x60c25e48f3839e 0x23de21f855491eb 0x3d423148f9899e) (w 0xada47ec46d11f7 0x205e0db84e1102e 0x1a47fc35f073d 0x12143ff49018882)) (q (w 0x123c47749038872 0x10ec21e856491df 0x121421c87d6920b 0x12bc03f81f4920f) (w 0x119423183af0756 0x242e48388c09213 0x1d7a486c52b0ea1 0x111c270490f890e))) (q (q (w 0x244615b84478a9e 0xbcc474c28711d1 0x1244247875e9227 0x245e295872c922b) (w 0x232248cc5250ea1 0x15942bc88c98916 0x131426380c5017a 0x6dc2aa8913056e)) (q (w 0x1a44313865f050e 0x236248dc2f30872 0x157409383ed080e 0x112c23d84790ac2) (w 0xc4c23d41278872 0x101e20b884c8627 0x138a2c3c2570b0d 0x125c3fb48d986f2)))))))) (q (q (q (q (q (q (q (w 0x247e2168544923b 0xf02490c3af09f9 0x247c3af49238082 0x110e2218554924b) (w 0x249e009800f0075 0xa1c19580c50569 0x151413b88b49253 0xe1c27142778a8e)) (q (w 0x24b620184b69257 0x167c2d08585122a 0xc5c2c38314925f 0x1d6c46780e89263) (w 0x19ac34e88cf859e 0x24ce14382b5017a 0xdfe21d837f0895 0x24d621e80bd0899))) (q (q (w 0xa1c0db89111199 0xdfc49a8006919b 0x20ac3a38579122a 0xe2422849378b0a) (w 0x16143a38579122a 0x24141c485789273 0x24c249dc44d08a2 0xa1c49a893b0562)) (q (w 0x1552498c1b11252 0x96c101436586ca 0x1f24225493b84a2 0x130c39d47c9870e) (w 0x77413c8202927b 0x24fe2aa84c70982 0x2506044808d040d 0x250e0c1842d0979)))) (q (q (q (w 0x1d1c2cf8579122a 0x128424f893b0b0a 0x24a43be855f0ac2 0xa1c15b80c311d2) (w 0x24bc0c188be8efb 0x24be1c3844e917f 0x249a4a2c5250e75 0x1f0a4a3c1ef0762)) (q (w 0x12ac49347c388de 0x251e4a381ef08d2 0x1e4a4a4c0f50f85 0x1e4e167856101c6) (w 0x1e624a5c1a50461 0x1e660db82f10186 0x253621d843d0ad1 0xb3a4a7c5250e5d))) (q (q (w 0x131c0ee495182ca 0x80c26f85d703bb 0x23aa4a9c32f0476 0x131c20e49558602) (w 0x1384149856a883b 0x13f22b5c41d0aaa 0x153c26f49578752 0x256e1d4846892b3)) (q (w 0x1b5c41b80e30dbe 0x12cc1c38295020a 0x2564226844f0ad6 0x156c3a3856f0baa) (w 0x191c3078497093e 0x12ce19c833b0cf6 0x15ac2d68295127d 0x20de3a380711272))))) (q (q (q (q (w 0x2dc2bc837f0ad1 0x2534226437f8182 0x16143a3891506fe 0x6b449fc1b506ff) (w 0xb3c4a9831692bb 0xa5404d809d0176 0x1c42dd856b0b5a 0x2ee22385850e8e)) (q (w 0x38c07a87f30da5 0x20da14ac46f08c6 0x10344ac844d0922 0x1b7a2d6c93b0942) (w 0xb340e881c712ae 0x24ac36b85ad051a 0x191c307893b0176 0x157c20685210cf6))) (q (q (w 0xef205dc5610942 0x14942af45ad870e 0x20de29286e08fe7 0x1b8249dc52b0dbd) (w 0x22d425b49538986 0x24b624f892c92af 0x4aa4acc1b11299 0xa1c49482b5017a)) (q (w 0x1426284822292bf 0x1d1c20181830975 0x1d7c3a3849f0b42 0x258619c833b11d2) (w 0x41a4b1c0f5023d 0x6010801f0002 0xea00fc49711f9 0xa84151845506d6)))) (q (q (q (w 0x3d416e87c505c2 0x1e5c30947c588da 0x1bd400f86b88f2f 0x259e008862492cb) (w 0x22f417a801f0d49 0x58404f812a92d3 0x25ae295871a82c3 0x12e42c281451185)) (q (w 0x1942461c8d3125a 0xb7415082a31212 0x17ba484c0f505c2 0x19f400780130022) (w 0xa3419b883092db 0x11b447e86d3117a 0xc043e2496f892e 0x25c61a4896c8f8b))) (q (q (w 0x1d1a470c28d11c1 0x12f24b9c33b0672 0x167c4bac183116a 0x127c25089778b0a) (w 0x13b433149798672 0xa841518651075e 0x18fc07a82dd08d2 0x25e401a85fb0066)) (q (w 0x156c1988497061e 0x23d62cf88f489db 0x13b4180863f12ed 0x13b619c849f0942) (w 0x13b4012802108a1 0xbcc217871288a3 0x167c0c184bd11d2 0xce424f84a10b0a)))))) (q (q (q (q (q (w 0x1ae407a846308de 0x114424b89130cd6 0xdc421785f288a3 0x12f40a881250906) (w 0xa8c070811b02f6 0x11a409e82dd0542 0xc0407a846308de 0x3d4231846f009e)) (q (w 0x3141958331092e 0x13b6179892882a3 0x114427681510d71 0xbcc0db877c82a3) (w 0xbc46a865288a3 0x23d24bcc4510efb 0x1c4c299842f0b0a 0x11bc1cc89790cd6))) (q (q (w 0x125c07a846308d2 0x114247ac49f0942 0x23d647a86b90c7e 0xcac18b812508fd) (w 0x23d624b828711ea 0x25ee047808b0979 0x25ec47a415182a2 0x20020a8c1510abe)) (q (w 0x5ec08d88f58166 0x1c24180842f097a 0x3d4231846f009e 0x54438f86af05e6) (w 0x1d7a0a8c287092e 0x12dc0c185a1085a 0x244c276877f0972 0x1c262b0833b05e6)))) (q (q (q (w 0x12e40c1813d0ea9 0x251c1d7878c92fb 0x215c15181f10ca2 0x194607a82dd05c2) (w 0x1ae4180852b0e6e 0xc3c38486350d3e 0x234c2ae85610662 0x16142cf897c8f1b)) (q (w 0x1a2432b88e50a62 0xce43c6868b0c42 0x5442b0855d0676 0xb841dd86ca82a3) (w 0xcc42ad83010ca2 0xe643068679061e 0x1e3624b80f508d2 0x16142b88043077d))) (q (q (w 0x1e342af842f0a66 0x11a423783990d86 0x128424f80f508c6 0x1a943218677092e) (w 0x14ac32886ca90af 0x15842ae83310602 0x19e430686a510ae 0x41a0a8c30f02a2)) (q (w 0x6ac1bf8031005e 0xa1c489877f056e 0x15e242bc0c305e2 0x2396344861f123e) (w 0x1f76143832b0fb9 0xce42ad858511c9 0x195c344849f0942 0x88c0cb820491cb))))) (q (q (q (q (w 0x4ac18b831b0562 0xbc414380b50206 0x166c2c984bd1002 0x14942998747116a) (w 0x244c3ee88e50abe 0x187c34486570e3e 0x11d414382f10f32 0x1522081c49f0942)) (q (w 0x161445a85b304f6 0x127c25083390ab6 0x1524498855e8a93 0x24a415a82b70652) (w 0x1b3c36282f50186 0x40c33b860b0c86 0x11d414384a1093e 0x25ec49688568207))) (q (q (w 0x23a407f88b68a93 0x158419c833b0a92 0x1f744ab454985e2 0x1a2432b871f1226) (w 0xcec17885490c3e 0x22d22a4c5610672 0x24a415a84b70652 0x1b3c36282f50186)) (q (w 0x152433b860b0c86 0x40c2b0833b0672 0x250a081c28702a2 0x192c2c289610b3e) (w 0x127c25083370672 0x192a0a8c2f30efe 0x1144018803305aa 0xa1c276815110af)))) (q (q (q (w 0xca4299897682a3 0xb9c3a889330656 0x18cc33586f5066e 0x25ec24f84a102a2) (w 0xb3c04d880082a3 0x22de19b8751119e 0x195c38f86eb05e6 0x128414381510d12)) (q (w 0x88c18d4151893e 0x166c2c985250256 0x1d6c07281c90e8e 0x1d443ee82cf1176) (w 0x1c7c3758913066e 0xbc43cc86890cae 0x128423a828702a2 0x6444a6412b893e))) (q (q (w 0x30c3eb8747056e 0x24d446788bb0eb6 0x1afc45e83370ea2 0x182c32186cf0d8a) (w 0x128424f812b0cee 0x1524384412b850e 0x22ac35f86eb0cfe 0xc3c081812b104a)) (q (w 0xa8c1b8803c8207 0x11f416e84690542 0x17ec31f830101ea 0x25e2095c33112e6) (w 0x18fc07a846308de 0x24540958451006a 0x125c17989130efe 0xc04328412b893e))))))) (q (q (q (q (q (q (w 0x18d4187833102a3 0xd4c32845498d3e 0xecc07a83010236 0x11bc1b88415009e) (w 0x118c234887f009f 0x1ae407a847d08fe 0x239618786350d3e 0x1a161cc83bf0d09)) (q (w 0x3d4231846908de 0x239409580890ce6 0x25ca095c4b1092e 0x245442b83370c96) (w 0xa1c17989130efe 0x14cc3a34857893e 0x1d444998329122a 0x19ac37a833705ce))) (q (q (w 0x127c25088570c66 0x1f0c342846890af 0x22ec07181d10d2a 0x19cc1798337059e) (w 0x215c044869d0cfe 0x12c424b82870256 0x118c02784688257 0x164c111404f81ea)) (q (w 0xc6c29281c90e8e 0xcdc3a888bb0eb6 0x49443f804f0dd6 0xbcc489847d08fe) (w 0x1a2432b871f0d5e 0xc3c095868b0c42 0x127c2508497050e 0x19fe2ad85448257)))) (q (q (q (w 0xfc40d5819b09c1 0x1d1c2c9875f0446 0x157c18d85250a66 0x11fc09287dd0cfe) (w 0x1a2432b871f1226 0x4ac17887990c3e 0x127c2508497050e 0x1e3435f412b8962)) (q (w 0x24543a34685866e 0xc6c18b823704ae 0x1a1442bc55f0f1b 0x182c33b849f0942) (w 0x25cc42b46858c86 0x30c15a8329122a 0x49434286a505ea 0x190c36786c508fe))) (q (q (w 0x127c09586770c16 0x4ae14384970942 0xc04328852b0cc5 0x17ec31d864b0c7e) (w 0x244c3bf88d3117e 0x1574412830f05e6 0x158419c833b0662 0x14ac2a487368d0b)) (q (w 0x124434286f50d72 0x15262ae8561104a 0x1a160c188b50975 0x1a1442bc32b1111) (w 0x14c42bf85a31226 0x1a2432b871f05e6 0x157414385490c3e 0x15262b083390676))))) (q (q (q (q (w 0x22263af83f11015 0x244c29887dd0e8e 0x187c34486570e3e 0x15742a482f10f32) (w 0x15262b083390676 0x21244af82350631 0x1a9245fc329050e 0x19e4198830f02a2)) (q (w 0x209435f85610c1a 0x5462ae852b0d96 0x24540a882f5117d 0x1b1429887470b36) (w 0x19dc30586430d9e 0x157419d83390a92 0x11d4081812b0ac2 0x4ae2d189748207))) (q (q (w 0xce44b9857f122a 0x1e6448984ed08a2 0x1a3436387170e52 0x128424f86230cb6) (w 0x234c38441518936 0x19ac34e88c088a3 0xce419d84510e52 0xbcc4b044518ac2)) (q (w 0x188c32d868d0e52 0x11442428491091e 0xcac15a44518ac2 0x168c14386851186) (w 0xcec2ae85310afe 0x187c276c5610672 0x243a2a4c6570d12 0x25cc48985490912)))) (q (q (q (w 0x1c7c38b82f30a62 0x114430f86890cae 0x12da228c5610aba 0x25cc3af88b5090e) (w 0x1c5c48985310fba 0x187c34486570e3e 0x157422882f10f32 0x11462b083390676)) (q (w 0x190c363890b0d89 0xcec19c84510cee 0x40e08181510ac2 0x5462bf85eb094d) (w 0x1cb2228c3390676 0x3d432882e10776 0x1bbc18084510812 0xc3c19883370ab6))) (q (q (w 0x1a4c31486910cbe 0x11fa228c4750d66 0x1bbc28c804f10fe 0x59418d82cf043e) (w 0x1cbc268815102c6 0x148429285330e5a 0x11442af87a10f0e 0x1a4432f8287061e)) (q (w 0x1b2417986930c52 0x13e23a86b3092e 0xc5405e81630b0d 0x58e14382b5062e) (w 0x114619b88fb0ddd 0x1b24027891b0e45 0x1c6414388c50e32 0x49a027c6c905e6)))))) (q (q (q (q (q (w 0xc0432887230916 0x18a432f830f0d66 0x1d7c377872d0d26 0x1b2448982f31252) (w 0x25cc46286910c4e 0x157419885310a56 0xbcc02788250ac2 0x1a4436487310e32)) (q (w 0x13e14381030cbe 0x88c2b484cf0a15 0xad418c81ab0172 0xa1c4ba832b1092) (w 0x15fc2d1859307aa 0x128419c855b12e6 0x6dc3fa40b9893e 0xcac12b89768207))) (q (q (w 0x2e42af83170636 0x244c24f84a1050e 0x192a05cc2f30efe 0xcc31f82d111fa) (w 0xbcc05c81278062 0x4aa05cc497050e 0x21642bf832b0652 0x23f435f87510eb6)) (q (w 0x182c32189690d4a 0x128424b82870172 0x11fc23e8125093e 0x1bb205cc97b092e) (w 0x1ac447e82f3116e 0x25ec05c865b0d8e 0x128424d8497050e 0xa1c42b40b9893e)))) (q (q (q (w 0x6ac06382b68257 0x164c29282230006 0xc6c12b87470b1a 0x1114143867f0abe) (w 0x494258849f0942 0x4ac489849708fe 0xa1c179812705e6 0x1d541f440c7892e)) (q (w 0x33409b8081024f 0x115c1b683f501ae 0x19e4352846d08aa 0x11fc23e884b061e) (w 0x23d422b41ab892e 0x31c339846d0633 0x31e14381ab05e6 0x1ac423682f30631))) (q (q (w 0x126c14380c70d8e 0x49a05cc04f0172 0xdb41fa808100e6 0x11f40aa80a7026e) (w 0x212c22a845708fe 0x49e0e888ba818f 0x6ae2ad84a104ed 0x6ac195c0350ef9)) (q (w 0x160c07541ab88d6 0x42424a80b50bca 0x144044897b0216 0x31a028c2f50116) (w 0x1dfc24b830f0356 0x25ca084c2f50fba 0x144084865b124a 0x126c22283370ab6))))) (q (q (q (q (w 0x1f743bf849f0942 0x110a028c91305ea 0x88c00180050336 0x149419587470b26) (w 0x128424d844508d6 0x2502084c257093e 0x22c044810b0562 0x49418d83170212)) (q (w 0xa1c18780c708fe 0xf02044c2f5092e 0x42602083bf11fe 0x20ac3a785d30e16) (w 0x14ac29988b50e4a 0x157c044865b0d1a 0x125c027891300a2 0x1dfc24f84a10936))) (q (q (w 0x14605c82f50fba 0x1532044c55b0fe1 0x1d7c2db842904f6 0x8dc12b874700e2) (w 0x2242af831b062e 0x11fc23581250d86 0x19dc32186c7018e 0x13c143830f00a2)) (q (w 0x127c250849b092e 0x2e417a87dd0efe 0x18cc3ee827680a3 0x23a4178869d0cd6) (w 0xcdc2ad896505e2 0x55422d40898942 0xf943a787550726 0x14ac39d873707ba)))) (q (q (q (w 0x11fc044855f0a4a 0x1ca431a869f08fa 0x125c24d80510d9e 0x168c3424051809e) (w 0xcec276857f0256 0x157429885610672 0x55405380dc8113 0x25cc44484b68173)) (q (w 0x234c19c833b116a 0x2264698088818f 0xcc095c1b70409 0x14c4063819b805e) (w 0x1dfc489855d0ac2 0x2132063c2f30fba 0xa84240855909b2 0x1f1432541ab913a))) (q (q (w 0x209442580890c7e 0x244c3bf85610662 0x11b4484408985e6 0x144063808884af) (w 0x7c432a4089809e 0x191405c823108ae 0x31e1f284810a32 0x156415182a10bc6)) (q (w 0x1dcc282427789a2 0xebc25784f502ee 0xa842f182b19152 0x134413b85590546) (w 0x11a416b84fc84ef 0xa842f182f1875e 0x1afc29085590546 0x14ac36584d1104a))))))))) (q (q (q (q (q (q (q (q (w 0x9dc3fb86cd0aba 0x1afc290830f01fe 0x157429586cb104a 0x120213bc7f70d9a) (w 0x19e4328442982e6 0xc0430682570c1a 0x14ac36582770d4a 0x13c18780890d7e)) (q (w 0x15742b08331104a 0x31c324408980a2 0x13442ac82a30542 0xa841588648818f) (w 0x134406385590546 0xa841f28648818f 0x13442ac847d0546 0xa84178864884ef))) (q (q (w 0x3fc06385590546 0x1cec26886350a42 0x157429587370fee 0x95a158c30f1156) (w 0xbc618082578ca2 0x14ac39b82b10d72 0x22431a869f1156 0x1442b0855d0662)) (q (w 0x248a028c04f061e 0x10421583bf11fe 0x31c3af874f0e1a 0x189c18780ff0fba) (w 0x1cb417986290d22 0x22639886c91226 0x174c04482f10d65 0x1cbc4b9882b0e5a)))) (q (q (q (w 0x14843fb85310a56 0x1bbc198833b0672 0xc3c41285610aba 0x1a4c31486910cbe) (w 0x116c1bc880a8113 0x11fc178c0b90563 0x14fc009444381fe 0x3ec16b84fd0a7a)) (q (w 0xa8431e83af08d2 0x1a4c26885590546 0x129c081872e894f 0xa8426c8558894f) (w 0x129c40a872c899f 0xdec1de44a7892e 0x1d7c23485690732 0x1d1c07180e50392))) (q (q (w 0x1f743ad82cf059a 0x1d3c38680411226 0x1a44313865f050e 0x1cb21bdc73105e6) (w 0xcdc3a8837b024e 0x128c25284a70dde 0x1cc417984430e46 0x143c13b4127892e)) (q (w 0x1144418427788fa 0x1acc47e846d0dde 0xbcc0448497024e 0x13c02886c90e62) (w 0x6ac01e404f850e 0x12ac07a846506d6 0x35c22a884b11fa 0x1462368457019a))))) (q (q (q (q (w 0x11f2044c4bf09d1 0xf0c1c941278852 0x9e42a341ab86d6 0xef64a6855486f7) (w 0x10a646988290975 0x1152221c08f1169 0x2cc158445188d6 0xbcc14381b7056e)) (q (w 0xac602786d10e7e 0xbcc15888cd0e41 0x19bc31b87330e7e 0xac602786d10d42) (w 0xce429881490851 0x15842ae84bb0676 0xac44b786e48853 0x11fc05c845a894f))) (q (q (w 0x20a22a4c6db09db 0x1d443ad8859028e 0x11fc3698125051a 0x126c25086db00a2) (w 0x10a22c1c4bd092e 0x191c36e86e5094e 0x2032214c2b10d4e 0x7e2178429003e)) (q (w 0x129e3af81b510b9 0x9dc36d8489090e 0x1d1c36f85c9018e 0x148429585310dc2) (w 0x1fdc369833b0672 0xc3c41285610aba 0x191c30786110dba 0x1af422286e50cf6)))) (q (q (q (w 0x2e422b40c78562 0x1b6c13bc47f08d6 0x31c2c3c4970936 0xac436b86dd0dca) (w 0x6042e484a6818f 0x12dc25c8973085a 0x31c2c3892d0ac2 0x183c36e86e501fe)) (q (w 0x1b5c222867b0c8e 0x1b7a063c2b10d7a 0xcc4295830104ae 0x20942b0855d0da6) (w 0x1b9433e8611061e 0x243436942578d4e 0x1b6c3a780510dbe 0x1a9c12b84970936))) (q (q (w 0x1b74372830f018e 0xe4a028c2b10dae 0x1154063c36d07ea 0x1b842de86de84af) (w 0x15743fb85210a56 0x125c24d854887eb 0xefc1bc839907ea 0x1b9407f80411246)) (q (w 0x160a1fac6dd085e 0x1a9c214880d125a 0xc3c282842f07ea 0xed4372867b0c8e) (w 0x1b8c35e86dd00a2 0x7c35343f58562 0x1441fa88bd05ee 0xac437186dd0d7a)))))) (q (q (q (q (q (w 0x80c0ee84de803f 0x137a028c279036a 0x1441bf81ad098e 0x14ac298882b0f02) (w 0x15842ae833b0672 0x19ec323860f104a 0x72c27440518d7a 0x257405d41dd899a)) (q (w 0x14ac37086df09a2 0x183c2ad85330a4a 0x127c250867b0c8e 0x6b406084b28177) (w 0x1284307837f0ebe 0x19ec32389730672 0x247c2af837b093e 0x1b9435e80510176))) (q (q (w 0xac436e801f0db2 0x158424b829480a3 0x1b6c32886de8177 0x1574101c8c10a56) (w 0x191c33e8611061e 0xce419d83310cf6 0x1a9c19b86d30602 0x125c23788fa852b)) (q (w 0xcdc369829507eb 0x1b9402886a70176 0x1b5c36e801f0db2 0xce410140518562) (w 0x15842ae83310676 0x191c33e8611061e 0x1a9c1fa86a70cf6 0x14417288bd05ee)))) (q (q (q (w 0x1b6435e86e50dae 0xac437186dd003e 0x236c13c854c80a3 0x15842ae84910a62) (w 0x2ee21788ef101a 0x1042398833077d 0x1b7421783b501fe 0x1b7c1cc83ba8407)) (q (w 0x3d4328846905c2 0xcdc2ad86d30602 0x19f4308830f0662 0xd2c4b84279892e) (w 0x19f430883010ca2 0x27c3c6844c852b 0xb3c467843d0136 0xa54369809b851a))) (q (q (w 0x1e1c36f847d07c6 0x19ec323860f061e 0xeee29286e10d4e 0x3d414a83b108d1) (w 0xeec29588bd0dbe 0x80c35382790abe 0x126c250849f0db6 0x183c18780bb092e)) (q (w 0x1b6435e867b0c8e 0x7c02886e30dba 0x157a00fc2b10dca 0xe2440540518a66) (w 0x10c402e85e08177 0x9e61c387648407 0x152a14ac33900a1 0xad21ddc08f011a))))) (q (q (q (q (w 0x14ac39a44298652 0x1bca253c55d0fee 0x3942b544b38206 0x64c11a82228a93) (w 0x160e05280dc8ad7 0x113a2c3c43908f5 0x236c4b983f1129a 0x16f6251855c8b1b)) (q (w 0x17ae00880130071 0x229a305c39108a1 0x13243ae46458aae 0x2d414582b48ca3) (w 0xb3c12c82d08ce7 0x19f60b387468cef 0x13542fa46858812 0x5bc07e468d89a6))) (q (q (w 0x1b0e183858e8d23 0x1c2626382890aa9 0xe2a3abc1b10ead 0x1544159475d87da) (w 0x21c23bfc4df0efb 0x1e363a9832704d2 0x12023ccc243064d 0x36416047c5825e)) (q (w 0x20ce0dc87f49063 0x46a42bc2990bb9 0xa4013818901e2 0x222620b848090bb) (w 0x1d6244ec53d0c89 0x113a453c3890706 0x9c4b148ab8a9e 0x131c2b248b78052)))) (q (q (q (w 0x5cc19248bf898a 0x6dc26f48c182f2 0x23160c084bc9187 0x23362aa84db089d) (w 0x234e19e875b0abd 0x11bc08e8357023d 0x9c07180e50c12 0x145c192411d8052)) (q (w 0xcdc24085dd11cb 0x28c16781250662 0xe1c22485f3023a 0x3400580090506) (w 0x1a4033851f087a 0x1824183864c8147 0x2f405b811d8c22 0x121405185d88893))) (q (q (w 0x10f4224844f089a 0x28e006800b0012 0x28c224c45b0035 0x2c004802d0052) (w 0x193430840a3801a 0x28c474c2e505d6 0x3400580090c4a 0x1822051c6390c52)) (q (w 0xa5c2f782f5116e 0x28c32082e50c4a 0x23d6004800d0016 0x23fe0f2834905c1) (w 0x1764444c88908fd 0x21743a08935090a 0xa5c2f782f50c12 0x190414f82e50c4a))))))) (q (q (q (q (q (q (w 0x24006800b0146 0x1814032806700d2 0x187421784bc9213 0x21448484489217) (w 0xb4014811311fe 0x182442e82f30c1a 0x189414b85ef05ea 0x3400480a30c82)) (q (w 0x44e47a82e50016 0x9c08980f50235 0x17bc17a86090052 0x19041728625052e) (w 0x24006800b0146 0x11263ec85d88227 0x1872089c1130c51 0x13fc13a87d98fde))) (q (q (w 0xac0f482190426 0x190417f8629004e 0x24006800b0146 0x24a4214858c91eb) (w 0x212c31080bd126a 0x1e1c295855d093e 0x18e402788f50bce 0xa0c30185fb003a)) (q (w 0x17bc14f86190006 0x19043148113052e 0x24006800b0146 0x79c13e82728147) (w 0x10a629082728227 0x2c00488e90c49 0x158431c458d801a 0x256426f48e9892e)))) (q (q (q (w 0x1d1c47ac41d0aaa 0xa642f7855d0a62 0xcf419b833f0bba 0x74425862111d2) (w 0x28c14186030bf6 0x3400484970c72 0x7447a48e98016 0x23d605182830bf6)) (q (w 0x2426298849f0ab9 0x188431488f50e8e 0x243e30185fb1096 0x17ba47ac8f50e8d) (w 0xcfc2ee8299121e 0x2c004833d066e 0x17ec47a490f801a 0x243c31c48f58c06))) (q (q (w 0x215a489c55f121f 0xa0c15a8611062e 0x4fc006800b0012 0x4fe2c6890f028a) (w 0x47606280c10239 0x42c1d480410c39 0x17b40e8862d08d2 0x193418283070bc6)) (q (w 0x188408e82b50c22 0xb34474813f1096 0x163448782cf01c6 0x2c00680090506) (w 0x18b41d485f2823b 0x2c00481d10082 0x754482413f801a 0xea402385e70ae2))))) (q (q (q (q (w 0x2c00e8009076a 0x4fc23985fb001a 0x42c226846908c6 0x1884071858d0bda) (w 0x4fe006800b0012 0x118c237890b0c51 0x52c425813f01c6 0xb3408e8147029e)) (q (w 0x23a4141890f059e 0xc2c306411d8b1a 0x5ec414811b039a 0x180c2fd8029004e) (w 0x220c2a5413f8c12 0x18a430e857f085e 0x3a4467846f0b32 0x28c30185fb0c12))) (q (q (w 0x243c16780e308c6 0x28e47482830b1a 0x18b41d4884b08e5 0x118c23489130a56) (w 0x163448782cf01c6 0x51607f88e90506 0x28a0e6c5310f61 0x18740e6842f0ffa)) (q (w 0x514304846f0c52 0x243c16780e308c6 0x28e47482830b1a 0x18b41d488d50c39) (w 0x4fc08089130a56 0x4741668629039a 0x18e4051815b0732 0xb3c47480e308d2)))) (q (q (q (w 0x28e141858d121e 0x23d2080c2f50fa9 0x110c2a2811d8a62 0xa5c2f785fb003a) (w 0xa7c30c8629052a 0x3400580a30c82 0xcec2c4413f8012 0x8f431c813f028b)) (q (w 0x30c3ee82b7056a 0xa7c30c828305ea 0x28c32082970bde 0x3400580090c4a) (w 0x4fe42586210c52 0xa5414b811d0bdd 0xa7c30c8629028a 0x3400580a30c82))) (q (q (w 0x11242ae411d8012 0x21743a0811d10ea 0x194034801f0606 0xa7c30c860500ce) (w 0x240518641052e 0x1884314800d0016 0x18e409f86091096 0x47627f85f28147)) (q (w 0xb0a09fc2650501 0x75605180290056 0xc5e234846b0765 0xef21ebc36107ad) (w 0x1d6c0728747083a 0xb3c166819102ca 0xadc412855f0f42 0xa3430185fb003a)))))) (q (q (q (q (q (w 0x18e406182ef066e 0x2c00486250bde 0x6a1dec1d5001a 0x241de84499096) (w 0x47a1dec00d0016 0xc2c16780e308da 0xa4013801b009e 0xbac31c8337051a)) (q (w 0x2400681d50bde 0x1e8404d454b8016 0x17ec00e81450abe 0x152c31483370c06) (w 0x17bc1de82eb0c12 0x2430c862503aa 0x185431c800d0016 0x12ac1f1847c8137))) (q (q (w 0x98409c8233010a 0xc8c190821302de 0xb3c1688331038e 0x2c004802b01c6) (w 0x28c0338065004e 0x26c30a82eb050a 0x1eec21043bd8616 0x14f4278861d086e)) (q (w 0x2140fc83e309fe 0xc8409c82670466 0x71c16683310646 0x1a40158213043a) (w 0x28c0338065004e 0x24314809b0c2a 0xe9c1e640698016 0x1534211842f0be6)))) (q (q (q (w 0x2c004820b03f2 0x9d40168027001a 0x108627f87d8805b 0x864210846f0a01) (w 0x9d413e8085005a 0x47c0bd818900d2 0x9c01583bd0236 0x185417582850052)) (q (w 0x16fa016c30b0c52 0xfc4034c32d0ada 0x743eb844f029e 0x97a13ac0c30c06) (w 0x64c19e88830eb6 0x7448285850322 0x11a12fc6030bf6 0xef625e810b085e))) (q (q (w 0x16ec1de81810659 0x8f4496825f0ae2 0x123c034425f8b56 0x8f413a825f0922) (w 0x7406187d5056e 0x97e17582850c06 0x11ec19881250645 0x112213ac49b0ac2)) (q (w 0x34187862904be 0xb42f680090016 0x18e4006800b0012 0xb60fd86150136) (w 0x39e19f80e7059d 0xcfc16781650ac1 0x159405e844884bf 0xadc46184c7098a))))) (q (q (q (q (w 0xbac14285fb003a 0x24005800d036e 0x114061838a803b 0x125219fc5c70ae2) (w 0x60c25e84bb0936 0xcfc4578387076e 0x202c262825f0c52 0x16c11d82071186)) (q (w 0xadc159814b065a 0x167c0db82eb050a 0xc3c00e85e50b76 0x2c004802d0bc6) (w 0x26c30a8639001a 0x741618610803b 0x18d405180290056 0xa62b48684803b))) (q (q (w 0xb62b087a102a1 0x139a04dc4c10bcd 0x117c1e541518812 0x10860f384fa867f) (w 0x1f4a21bc3830895 0x1552224c3871156 0x13ee148847b887a 0x7d22a5c28b0aa9)) (q (w 0x3d430d458984da 0x57c2b0458d8602 0x14d42f3459982ba 0x1e6c16f863103d2) (w 0x157c24d85d901ea 0x18e409b80850ac2 0x2419883430692 0x28c032800d0016)))) (q (q (q (w 0x17bc158801d10ba 0x18a40058009001a 0x21600e83430c32 0xac61be84c509c1) (w 0x18a2262c5350abd 0x11fc2ec459f8936 0x18e42b084970b3e 0xcc41a1834b026e)) (q (w 0x2c004801d00ca 0x3d4239459f801a 0x74051859f05ba 0x30c224459f9096) (w 0x240ea85ef0bb3 0x22dc2f6800d0016 0x2c004801d0b3e 0x18744258621001a))) (q (q (w 0x28c04288ea8b3f 0xb72042c1d5003a 0x74051834b01f6 0x17b6105835a8bcb) (w 0x82c14045fb803e 0x19c190835b04ce 0x17ec30c46038146 0x7405182db0c06)) (q (w 0x196032818d03aa 0x7c27f87870bcd 0x19419883430c32 0x167c00e80850bca) (w 0x2c004800d03aa 0x1e742f340658c72 0xd6c14081e90b3f 0xb6c13381c702d2)))))))) (q (q (q (q (q (q (q (w 0x19c1a185fd0642 0x18e4042801d0146 0x19e006800b0012 0x8640f481c70b3d) (w 0x3400580090056 0x186400f801d004e 0x75431c806500ce 0xbfc40a85e2804f)) (q (w 0x9c00e82f90bde 0xae006800b0012 0x28c08187670be9 0xbfc2f1802b0c5a) (w 0x2c0048027003a 0xbe43084009801a 0x2600e80270012 0xada005c2ff05c1))) (q (q (w 0x226a006c1b10512 0x1d6200ec2ff0686 0x1d5a013c1b5035a 0x76a015c3890706) (w 0x19e18d8065832e 0x1ec43885670abd 0x47410d40858012 0x175c1a883870bce)) (q (w 0x70c00d875309c6 0x163c45981550352 0xa6401d80370582 0xd3c3a9401b8012) (w 0x70c16181550147 0x6e14c801b060a 0x148429582270bcd 0xf400d85dd0ea2)))) (q (q (q (w 0xb7a00dc0090076 0x6c320829705f2 0x6e004803b0072 0x17da08ec2990699) (w 0x19242f3401b8036 0x6a0cbc5210a56 0x242e287550a3a 0x756200867c8037)) (q (w 0x17d2144c2eb1031 0x148429285e7044e 0xf419b87510f0e 0x167e00485678076) (w 0xa64190801b10e1 0xd3c320859f0bba 0x242fb807b05f2 0x21429285f48b3f))) (q (q (w 0x2162fb82990036 0x17dc04285670bb9 0x65a042c0090c82 0x90411841978012) (w 0x167c3e380848acf 0x216004803b0072 0x26a2cfc52109f9 0xde41e384dd09f2)) (q (w 0x242ab803b007a 0xfa61fb83e88137 0x2401c803d08d1 0x1796217863c8bbb) (w 0x17ee004807d0869 0x13042f184ff0bcd 0x17ec1e884dd1016 0xf401b80db0bde))))) (q (q (q (q (w 0xff41c9837908ae 0x17d2301c00908aa 0xde430187550eca 0x180e00485c508aa) (w 0x1404217883d09f9 0xf431e87730be6 0x242ab803b0072 0x18261fe83928c0b)) (q (w 0x17d429185e50a89 0x179c2f985c50eaa 0xf42ab860509f2 0x8622f2c0090076) (w 0x20542f1821706aa 0x6a42f280db0bde 0x13e42f380370bae 0xec01e85570c0a))) (q (q (w 0xd56004860908b6 0x26c1e683fb0bf5 0x18143018355006e 0x11a01bc009007a) (w 0x243aa409b8ae6 0x1be004806e86ab 0x19222f1c0090ed9 0x2401e45e58012)) (q (w 0x17be00488a2807b 0x1f201dc0090075 0x2401c407d8012 0x1e600480788073) (w 0x251a03dc00900f5 0x2449345f38012 0x2600485ea8bf7 0x1d4416685210bf1)))) (q (q (q (w 0xa3c00345eb866e 0x8c27145f989f6 0x5dc07e4603804a 0x13da302c74f0ef6) (w 0xa4c2aa460d83ce 0x184614c88308527 0x150221fc43f1201 0x1856138834d0102)) (q (w 0x17c2028c24f00a1 0x162416e424f8ade 0x154415b458985be 0x71c27c45f189c2) (w 0xcf429985628c33 0x188643d81f28c3b 0xa14143881d0d01 0x18a61b786088c4b))) (q (q (w 0x1572316c36f0725 0xbfc16e4631908a 0x11ac31646358aae 0x135c26883168c73) (w 0x29c2898480862f 0x1f8c26c84d70b8a 0x22b418b463d88b6 0x135c2e28077014a)) (q (w 0x116c22a87e309b2 0x18c31c83178c7a 0x1a6c3f483168c73 0x1eb40e382168c7b) (w 0x25404883990786 0x1840e280630c5a 0xde427081b70cf2 0x25b425f84d10d2e)))))) (q (q (q (q (q (w 0x18f426c85c501a6 0x18e422b831706de 0x1dcc03b807500e6 0x18f426c85c5014a) (w 0xdbc316863908ae 0x1a8a18bc063062e 0x19e21e1c1c70f3a 0x6a40c88217127e)) (q (w 0x25404880870c02 0x71c18b868b0c76 0x1f8c26c85c4842f 0xe0c3ed80eb0132) (w 0x20ac2cb821709c2 0x103412d86750d26 0xf1427384eb08de 0x11a41cc83730766))) (q (q (w 0x1dc071816508c6 0x139425f863b010e 0x3ae18b868b092e 0x17120b2c4bf09bd) (w 0x15a426c84d70132 0xe6c0c885d10fc6 0x180427384e90812 0x11f210bc4bf0c76)) (q (w 0x20ac24e868f0a26 0x17441cd84eb04b6 0x171404c8569000e 0x1f8c34984d909ae) (w 0x1d4039860100ee 0x125c25f863b010e 0x85e1da8217081a 0x84c34082e505a1)))) (q (q (q (w 0xe6423483c301f2 0x6542e2867909d6 0x136426b81ad0322 0x13741c187e3042e) (w 0x25404881650352 0xc5c3458497097e 0x1f4c34340eb81d6 0xc5c34584bf01d6)) (q (w 0x65621c88e281d7 0x3ae35180eb0c61 0x3ac34b84d10fc5 0x13d4106850481d7) (w 0x1f842ac421789fa 0x1004206854484b7 0xdce17f885a862f 0xf0e299833d0abd))) (q (q (w 0xeca200c0eb0ab1 0x6740e143b386e2 0x165e433844a8a27 0x2b2316c01701b9) (w 0x1cc2008465052e 0x1154031839306d6 0x18e626084dc8c63 0x1154318838f04b5)) (q (w 0xdac2f5425b81d6 0xa643f086810d06 0xb1416182e505f2 0xd6a318c0eb08a6) (w 0xa5c14c82bb069a 0x1d4039866908b6 0x171215dc0950126 0xaee41682bb0ce2))))) (q (q (q (q (w 0x6a434b863101d6 0x137427185510982 0x184031851f04b6 0x96c1bc82ba84b7) (w 0x3ac03080630a3e 0xd6c14b834c80c7 0x18c18388310c22 0x254049807500e6)) (q (w 0x1cc14b811c80c7 0xea41e5411d80ea 0x1a1c1bc869708de 0x24422484e30bae) (w 0xb040d480b3012e 0xc1c1ad811d057e 0x18c34580950126 0x96e0d484de812f))) (q (q (w 0x476075811d0ab1 0x14c416785490e8d 0x1a0c3a88337052a 0x153c2a883210b56) (w 0xae40e184df033e 0x21c03086010352 0xc1404b86750c76 0xd6c17282f90d02)) (q (w 0x1a2c0498095023a 0x17aa15cc69300c6 0xa643f086830746 0x154434386970802) (w 0x3ac26f892b0bae 0xd6c17282f90d02 0x1a2c0498095023a 0x14c41bf40eb80c6)))) (q (q (q (w 0x1a0c3a882bb852a 0x1804141829901ce 0x1006349863b010e 0x1a0c3a881450575) (w 0xb0c06f80a70646 0x3ac0da81ad0802 0x21c02f86010572 0x19e404b86750c76)) (q (w 0xb9417c8681060a 0x24c04a811d06b6 0x18e34980630d16 0x24409080e31085) (w 0x19e204bc0950126 0xa1404b830b0632 0x24440388050d02 0x18c4b6869f0126))) (q (q (w 0x25e03b807500e6 0x2cc1ad88230235 0x2540498091056e 0x11b404b40eb850a) (w 0xa144aa8680812f 0x87208ec2830c4a 0x7c0e287ed0a02 0x186c0708683002a)) (q (w 0x202407a811b08de 0x244030805f0602 0xae603180950126 0x84c0e388210599) (w 0x3ac0d481b70cf2 0x47404a80930122 0x1cc031896d05d6 0x3ae34f807700ea))))))) (q (q (q (w 0x60c33b87a50e8d 0x10742ca85a101d2 0x31405e84470aaa 0xc2c33c81b7056e) (w 0x1a0417585ab01d6 0x18ec04386010572 0x1a2c07f869f0d26 0x18c4b68097023a)) (q (w 0x25e03b807500e6 0x24c17f834306b5 0x220c4304093812a 0xef2075c63b010e) (w 0x20ac0a3814f0aea 0x151c2a6875b116a 0xad40dc890901d6 0x18ec0438601056e))) (w 0x19d417a80e70d26 0x25b4142869f012e 0x1dc03a807300c6 0x23b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3758301189),(3,14647012050793696116740),(4,7600842271575050961040),(5,855784545857093782),(6,30789882634260),(7,927837191354343568),(8,927837191689978000),(9,927848737300267152),(13,1058452577207992466),(14,127006143865001),(15,12080971835),(19,1541626550355567458638367574507524),(20,15786022664454862723915522857144205316),(21,1724175668055445663579429754945540),(22,314465787518850522659967598598),(27,959373385271623826),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,145138219417609),(34,145140366901257),(35,145140367032329),(37,92369178460297),(38,109961364504713),(39,810740300426731573),(40,8523227183),(41,3219773),(46,15089778950057228369924),(49,12147892351),(50,10847144907794861588519),(51,5963280981982132467249294055104538),(52,22971841336687916407193604),(54,1917085),(55,112161730035856),(56,14942214005766452543494),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,106664775925906),(68,124801952571430),(73,102816619503761),(75,10268844159),(77,215509111209993),(81,102816753819802),(86,819753549076562071),(92,98966449619093),(93,46734411997225),(99,13624737989),(110,810733705035423890),(111,954848893111279762),(112,954862087519248530),(115,4685725226541284319257),(116,1252017190694215698),(117,2941142528102611572455074552938526),(126,819742003801809042),(128,4464494904794943995929),(129,7181082665),(132,98531217794714170529488921),(137,8781690615065019236521),(142,653091768648400916),(147,14698496159),(149,252230718942658568),(159,131403519197352),(162,69825498406943),(168,495452590437032015),(176,1270064574820999191),(177,10140227016895845920811819837317568344313110331398),(178,1859620),(180,10805797016),(194,1297089471455674396),(198,88521290514584),(202,53332421550100),(203,8338802108714667991151),(205,30789882683399),(213,128106796474565),(221,10773132750418941878306),(225,94569275629730),(226,98967590576290),(230,69825498570814),(234,118478235568433871456436230),(236,10846928735012546469922),(237,10847144907794660253730),(238,60480052076579),(239,70124486727690471777525896),(246,8781690634857772081315),(249,819750800968704162),(250,1035923583082487970),(251,1035927981128999074),(252,1035927981531652258),(257,1947311891813782304171306845863940),(267,8781690634857906487481),(274,116560783286356),(275,1071985919434211494),(276,1058450378587521197),(277,1076469725167599760),(295,13540261456164526620678),(299,118761551651016),(301,1351778),(303,571987942693027871),(314,56523849679884639682650194),(315,8191340774156913770648),(316,7181344841),(317,1369121227842879528),(320,97318457409704),(324,544968543952085028),(329,53881573171235),(330,8523309103),(344,4899495972),(376,7859123708555547811881),(393,28413151371725998458888243),(395,778319),(405,13422567431),(415,67405584373814655582396552),(416,193137688850243785514731831302),(426,15771861136),(434,45084607799346),(441,1040435979809603753),(442,7382851626),(445,7382343721),(447,132043682994921191422822028166384825974788),(453,11953868503918762827842),(457,112163609419970),(458,116561924366530),(459,116561924391109),(461,1468216364308684866),(462,1468229558850879559),(463,1468229558850871362),(470,69823804943418487947124798),(473,1035941177617612999),(476,53332018798662),(477,901137),(481,8523276335),(491,12175256455500821782597),(493,2711877),(500,128656686538946),(506,110513200767071),(513,8523489359),(515,128657827389637),(526,1769969080590188548),(528,8781695141206178521257),(532,7010555477762724118639),(536,12396644407632502292552),(538,14027440332),(539,50583239802947),(543,14647124667723489001476),(545,240184850066509599230654464004),(548,5704851476),(552,14295834820),(573,53881774424083),(595,128658296528990),(601,1053942371987136553),(610,69826169856062),(615,15772082339),(630,8191340774156578226328),(637,53881774465043),(644,90069069184355891866329122),(649,94569275646117),(677,53881573122067),(690,14351864145614343290884),(691,837765199679496354),(692,14499438098204019703812),(693,1342130966160039973),(694,14794631044877875544068),(695,15089787958356128956422),(698,3252489),(699,3350793),(700,14315015698961427202052),(701,188181697009966716149051817988),(702,14610163604140780027908),(703,14794640053176776130566),(704,14942204997467551956996),(705,810733705035440277),(706,14351918195407746891782),(707,423388948615307290),(708,69520023853916902279889046),(709,3186983),(710,12550856857),(711,102816686710948),(712,3219749),(713,3219755),(715,6174711876),(716,8523096095),(717,3219739),(719,1040455772025438319),(722,3219787),(723,3252517),(724,3219805),(725,69825498374175),(726,46734143701000),(727,3318091),(732,3350833),(734,69826371084367),(737,8523224525002509672598),(740,3219781),(741,3252549),(743,2679089),(745,3252551),(747,843812),(748,46734143561753),(750,122058811130002),(753,111611907113104),(754,8781690634857503539346),(755,1035934577795940454),(757,571996609764136556332776349746),(758,8597038523444263968928),(759,118760276246674),(760,306275564543836180),(761,571994493590761637083394261136),(762,1053948976305422442),(763,106663500726398),(764,982954013011416257030707527684),(765,7600842276523591581840),(766,12550856858),(767,16040058942),(769,5),(770,8523355139287576412306),(772,13423386818),(773,14295867593),(774,8781695141208057569449),(778,1076488966621315254),(780,1044962122311188519),(781,102816686727318),(782,69825297047599),(784,7010605021207184343207),(788,15235350725),(790,878300893853974677),(794,1022421581300048022),(796,843844),(802,71939757146614470708412578),(808,7181492262),(810,8781690634859047092390),(812,855785096552530067),(814,828761848782586004),(816,12349513891),(818,1071984270166769859),(820,15772180658),(822,15168086179),(824,15772065955),(825,270246767524782099),(827,252231819058339862),(831,69825364361279),(834,118478235523397875182731270),(838,1053969321632612458),(839,981897980142665818),(840,819740354534367378),(865,102816485245081),(900,5503361059),(929,8560329690579088072873),(930,118760544854169),(931,14462598659850004201478),(932,1582191371073917402547305542893572),(933,2089281327771555914135819929124868),(934,116561655103557),(935,127008492921033),(936,69826370822199),(937,104466155479194),(941,499930348655099951),(942,11953868503369007013954),(943,14499483139698522718212),(944,1582216129875072045039775274549252),(945,104465953325089),(946,876612),(947,15772475570),(948,986391134678016154),(949,810731502253547541),(951,53881774612516),(952,382836208453361689),(953,117111478861974),(954,6107602949),(955,30789547139077),(956,1044962122311213222),(957,127007888842902),(958,445889352217042980),(959,32989107363876),(960,3252519),(961,843781),(962,1884165),(963,8523669566),(964,53332018798600),(965,1040432131384615062),(966,8633918499144137457818),(967,6789226075724801400982),(968,104465887043734),(969,7969565431083821359154),(970,69825498669118),(971,100063678734341),(972,102816283992218),(973,129207314800794),(974,8523669542),(975,1035927981128663110),(976,8523472958),(977,14966317166),(979,927846537807249552),(980,69825901084719),(981,1071984270166999241),(982,6912786470),(983,8523669574),(985,752131926848208904),(986,69825901346895),(987,8523669598),(988,122602056712224),(990,53332622778400),(991,855785096015585440),(992,8560118007651766665352),(993,127007083143318),(994,120410080764061),(996,50583239729188),(997,8781695141208057831625),(998,855784546461098150),(999,8560329682332281020552),(1000,14228742341),(1001,6577365065),(1003,414377900465627161),(1005,359033744110604699735278428183),(1006,265743167897444377),(1007,7181344845),(1010,122610177917103),(1011,1613922),(1012,1613931),(1013,14698496095),(1014,8523224525001905701009),(1015,6510157872),(1016,7382769737),(1017,8523702334),(1018,876580),(1019,8523702366),(1020,1044962120432017571),(1021,8781690634857772146851),(1023,50583239802953),(1024,252230719546662932),(1025,53881573138485),(1029,4563836969),(1030,53332622934089),(1031,495452590436704297),(1032,60480052191273),(1033,3136198723250170396697),(1034,6912647209),(1035,65289853013548929068187689),(1037,128106595147944),(1039,2693476858883266084889),(1042,69825297080375),(1043,69826169856094),(1044,193132549993065123368197554182),(1045,14610172612439680614406),(1046,15168086163),(1047,6912884786),(1048,959367887847833753),(1049,7181082669),(1050,104466155233427),(1051,1053941277374930996),(1052,12818833518),(1053,50583239729172),(1055,8523395668385687912600),(1056,837767947586076827),(1059,15168135351),(1060,270248416993779748),(1062,128656686538949),(1063,15705358435),(1064,122059079803039),(1065,102266795630643),(1066,100617260621977),(1068,571990141984759834),(1069,8523251547150365376681),(1071,13288783967),(1073,7382818854),(1074,11476516971),(1075,680004),(1076,828755249296564327),(1077,122060287844547),(1078,14497136735),(1079,104466155479210),(1081,1058450378587521187),(1082,69826371133531),(1083,1071984270166999111),(1084,572015983461146715),(1086,104465954111521),(1087,116560313409685),(1088,671069333585567794),(1090,1071985919501590729),(1091,1450094),(1092,14698537114),(1093,104465953071137),(1094,252230719546728493),(1095,1004407183059075231),(1096,129207314505882),(1097,65289410679062857581273236),(1098,752135226389880882),(1099,1071983720075485350),(1100,65289410679062857581273238),(1102,581901641568073349944506171554),(1103,1053942376886419510),(1104,1053942376886419515),(1106,1017936125225369795),(1107,1724175665335251888982071854546948),(1108,71939757254721204609564834),(1112,819747501359702073),(1113,959367887847833757),(1116,8560293671679284551816),(1117,279255616248537126),(1118,819754099503210553),(1119,1751954682080706564),(1120,122608097247391),(1121,6577102889),(1122,436899746758762521),(1123,126458065084500),(1124,50033483989069),(1125,53332018872397),(1126,382851051658977300),(1127,151098332143503642042877495923767377002502),(1128,53881573171253),(1129,571987942693027887),(1131,7181320242),(1132,1613860),(1133,21103076649220553042591711637287256068),(1134,60478508621865),(1135,69826169806939),(1136,571989592027619350),(1138,1058457525614502042),(1139,1053952271081807953),(1141,855785096552530073),(1142,8560329705974599950537),(1143,436900846606327881),(1144,436900847008981065),(1145,17115392637100354808231985657279463428),(1147,53882177216562),(1148,58829979541554),(1149,122060287697049),(1150,122060086370457),(1151,828762948495548566),(1153,53332421550153),(1154,14351949740946371952644),(1155,436899197338689561),(1156,8523620431),(1158,69825901060151),(1160,3136320322089578283044),(1162,118780540864369113610452996),(1163,126452360929376),(1164,69826169495607),(1166,14966317163),(1167,7382769741),(1168,1071983720075387046),(1169,360328106927792153),(1172,382838407678042141),(1173,5704851492),(1174,69825498677327),(1175,46734747705364),(1178,50583239565331),(1179,1081701851094536381957766235719026983231864836),(1180,132043682994921191422674445203847115751428),(1181,1035926878865449012),(1182,15704457315),(1186,128651384258671),(1188,127007083389081),(1189,837765199746654375),(1190,14499523693536048365572),(1191,128651384184928),(1192,3505160627971728752671),(1193,128654940856372),(1197,127008492822678),(1203,62266837830567208183529592),(1205,1035944471051493460),(1206,927840490963058740),(1209,118479416146543790858043398)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2170241,get4 s2170241 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2170241 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1c22d841d0fcd 0x18ec04386010eb6 0x25c33a82f501ce 0x18c4b682850d3e) (w 0x60e03b807500e6 0x60c2a3888d01d5 0x30c05a868b1212 0xa14073811d0166)) (q (w 0xbd434980930d02 0x25b434f80970cea 0x1dc03a807300c6 0x1a4a049c68303f6) (w 0x2d43a440eb9212 0xadc158818f052a 0x13fc0d481c50d0e 0x180417f87cf0fda))) (q (q (w 0x254048808700c2 0x25c33a82f50c76 0x1cc031896d050e 0x3ac0a2807700ea) (w 0x476349869f0126 0x166c3c0816100cd 0x126c3ad87471056 0x20943a882cf1176)) (q (w 0x1a5c08e8681066e 0xa1c0fd863b010e 0x25b417a87dd028a 0x1dc03a807300c6) (w 0x24c07580970cea 0xc6a033c6930d3e 0x164c27081610ad6 0x1f6c3a383630b36)))) (q (q (q (w 0x22ec24d875b0a6a 0xcdc4128751059e 0x1f740a2863b010e 0x3ac04b867505ea) (w 0x19c26085550d26 0x1cc031896d050e 0x1a7c049807700ea 0x8741e283b2810f)) (q (w 0x3e40e2846308d2 0x11fc23e8137002a 0x1dc24b849b0d1e 0x1d4039806100be) (w 0x1edc34980950122 0x21c34082ff09ca 0x18c049830f00ce 0x1862a888c280bf))) (q (q (w 0x18c4b6805f0cf2 0x19e03b807500e6 0x1a2c043c8d908b5 0x19c15b88130166) (w 0x6dc04b867505ea 0x18c4b6805f0cf2 0x1a7c03b807500e6 0x93c29d405f8d46)) (q (w 0x131c0c884de80c7 0x162c2d9827a80cf 0xa14168407383b6 0x1de0ce82be80eb) (w 0x382048c5b904f5 0x78416d4093802a 0x25e0cf81c2812b 0x7ca075c3710c89))))) (q (q (q (q (w 0xc1415f411d834e 0x69e24f87b48307 0x71606182e90569 0xb7a0f0c01501b9) (w 0x93e14b80f505fa 0xb42158c3371175 0x442fd42b9851a 0xb3602f87a68577)) (q (w 0x3c00980110bc9 0xef63e5831980be 0x4400780130bcd 0x134434643c580be) (w 0x111e05586908803 0xeca29ac19f0acd 0x99c4a543b3882a 0xd861b0875c8a77))) (q (q (w 0x7b22a4c2ff11fd 0xd434241ed89aa 0x75604781d48acf 0x142a2b5c41f1151) (w 0x22c414458b8986 0x168601988f28117 0xaa2dcc2ab003d 0x8c013402b8046)) (q (w 0x17162a885f8804f 0x179602f815500dd 0x13a2fcc2a30cb1 0x7ec00f404f8556) (w 0x17ae14685ea8bf7 0xaee137805f0575 0x8aa300c0490439 0xfe41ca422b82ea)))) (q (q (q (w 0x10d2308c3cf07a2 0x221f9c40f07e6 0x1c3a004c05f001e 0x2ac09b440f8772) (w 0x18c60db86c08c4b 0x18ee36a828d0da5 0x1f3210cc1e30431 0xa3416a41e583ca)) (q (w 0x3dc03c42d5866e 0x18f614688d681ef 0x1182320c2ef0da5 0x4bc1934649874a) (w 0x18960b786248c9b 0x1de232cc52b10e9 0x9a4118467589fe 0x19e613781f28463))) (q (q (w 0x3f233ec179111d 0x8ac27b4681814a 0x8ae02f82df09f2 0x1184234846f01f9) (w 0x354183865c89ef 0x1a0e12482c48cbb 0x1a1602f801312cd 0x1162343c30311d5)) (q (w 0x6e42eb468b88da 0x10ec21e874a8d1b 0xd5602f83548d23 0x132037c05f00dd) (w 0x17c025404d80be 0x178e02f85e28097 0x3a009c05f0025 0x17c008400f80be)))))) (q (q (q (q (q (w 0x17e02f85f28023 0x16f2118c31d0461 0xf74037431d8a62 0xf7623f847d025e) (w 0xb022dec1e905bd 0xc0430d45f381aa 0xa7414d85f68c37 0x1c6c00e86c48d27)) (q (w 0xa0234bc6fb0dd6 0xbdc40f469b848a 0xbdc02081068d3f 0x37c03581c28d47) (w 0x134c01c4741857e 0x3c01e474b89aa 0x216a3aac3af0762 0x11a23abc29705f6))) (q (q (w 0x169c2be44f389e6 0x14fc29e80088b4f 0x1d7600887548eb3 0xbe41a4800905bd) (w 0x1db61a582cd052e 0x17de00780130bed 0x16f23bcc22b06e5 0xd243ae47a585fe)) (q (w 0xb8a3aec3b10696 0xf2171c0fb0696 0xe8c3a147a7875e 0x11ac32447b189fe) (w 0x3d418082e08c93 0x1f1e3d384688f77 0x1f2e15182a1006d 0xf32058c0ef0161)))) (q (q (q (w 0x9b40f947cd8fa2 0x1a2e06c868a8f9f 0x115a3eac1c10589 0x8623ecc46d01b2) (w 0x17cc0374219837a 0x1f6e440845a8be7 0x1202349c6930585 0xb0a3f0c889109a)) (q (w 0x442fb47e38532 0xccc19a87468bef 0x179a3f6c5690667 0x65c29585250802) (w 0x1ff608186c4832f 0x37a402c4c309c1 0x201e15f82c30612 0x20c2404c4d50ab1))) (q (q (w 0xbe415f4819860e 0x207e264880e903b 0x55409b48218a46 0x36c0df806e826f) (w 0x1cf20dfc2a1103a 0x4dc09148238eca 0x4da055c0ab088e 0xa5c1604137814e)) (q (w 0xc2618482c09053 0x20c637b82eb0dc9 0x119241ec6310da9 0xdb403e48438f4e) (w 0x43034845909a 0x20de41b86e48003 0x212e38285fb0d9d 0x213a18cc5410631))))) (q (q (q (q (w 0xd3242bc4bf09fa 0xa5c40e485b8106 0x216e040885a903b 0xb0c15f82fd01bd) (w 0x1bec2dc86d890bb 0xa6c14e85ee90c3 0x21ee00f870690e3 0xafc162829d01bd)) (q (w 0x150e20f85429103 0x17ba441c44708cd 0x223e2ac82a7054a 0x226e29585250e69) (w 0x1baa451c173026d 0x7ac00448a9866e 0x7ae16e82db0072 0x120231dc8530c75))) (q (q (w 0xe2429c47d1146 0x11942ac80f909b2 0x119405285ee9157 0x202614d88088bdf) (w 0x224a456c1c1057d 0x209437848af8316 0x22de29588b58e02 0x235617582f50d51)) (q (w 0x112a471c0a50071 0x6ea0a6c44f029a 0x30c22745a78b4e 0xa5c17d82be91d3) (w 0xe401d800a91e7 0x23fe06b845691eb 0x1b8245bc8b70ab9 0x412480c7030b72)))) (q (q (q (w 0x1fdc381490b8166 0x168427548a19142 0x1f2e3e585588b43 0x2102078c0f10011) (w 0x4da093c481024e 0x68c0e148418102 0x244e0f882da921f 0xc6248dc2991031)) (q (w 0xc6603d807d00f2 0x249620d841f09f9 0x1b12439c2a510e5 0x13f2493c6d9036e) (w 0x9ca135c26704d6 0x24c613e835b041a 0x24ce3b2880b0d99 0x24cc49fc7650dc1))) (q (q (w 0x250624b84a69267 0x17ca342c00f0d09 0xf5423e45f3860e 0x251e1d083769287) (w 0x157a121c2430641 0xbb4373494b9136 0xbdc35349558d82 0x20b42f3495785e6)) (q (w 0x1b6417586ea8bcf 0x1b5c17586e892b3 0x1cbc473854492bb 0x2586069845a92bf) (w 0xb6a4b1c76d05b9 0xe6a4b2c29705f2 0xf5a1b3c40906ce 0x90404b4967880a))))))) (q (q (q (q (q (q (w 0xd401984ea812f 0x73c29c886289d7 0x1db42fc81ea839f 0xbe414b83a50742) (w 0x25a60a384bc83d7 0x15524b6c3ff09cd 0xf944a3496f8596 0xd1c342494789ae)) (q (w 0x19340374685868a 0x31c22d464d8532 0x60a4bac15512e3 0x25de0e081838532) (w 0x252058c0cd0161 0xa1c36e40958542 0x17e447a40cd8dfe 0x189423445f9812a))) (q (q (w 0xc140e0821291eb 0x25e600a80de8427 0xc8a488c9110aa9 0xa94193426984d2) (w 0x1eb4205839a92f7 0x11620e5c1cb03ba 0x1f9c22841dd88d6 0x1f9e43588708817)) (q (w 0x21c2435c1570581 0x11bc3458819071e 0x21c61b385548d17 0x2c609a82a70161) (w 0xc2618480d506a9 0x19324a1c9430b15 0x212326c12f1122 0x1934067885307ca)))) (q (q (q (w 0xa6c28d83550a3a 0x251a326c2bf058a 0x12fc26085e711b2 0x19340d481bd04b6) (w 0x179e2818501060a 0x4640fc826d06b5 0x147c1e5827f0426 0xfcc3e883f706e2)) (q (w 0x49c14d80d9010a 0x23cc15f82c5053a 0x124036825b0d86 0x96a326c84f060a) (w 0x21142284853909e 0xa74093829b01be 0x214c2c782bf058a 0x179c326806d060a))) (q (q (w 0x1152093c5010a06 0x1f4419f464d88e2 0xcfe21a848108fe 0xc2c280804910d1) (w 0x1e6c19f48458a06 0x48c09080d702aa 0x12428d83550316 0x1faa090c46f0616)) (q (w 0xcfe2c587f707aa 0xcfa3f5c3311295 0x211409087351136 0x250a090c5030a02) (w 0x21162958827092e 0x21a636a82f50d55 0x404409823d126d 0x51414a87dd1212))))) (q (q (q (q (w 0xd9a448c2f5050e 0x344a684a70ba2 0x1f5e17a80c30fae 0x19c1c182530051) (w 0xdd441384c5126a 0x1e743eb86b70eca 0x1e0c1dd84eb0f5e 0x94e19f86e08053)) (q (w 0xf5c02885a50acd 0x1ebc25384c51212 0x165c3ef858b0a8e 0x19ec36e86e10db2) (w 0x1f743af44c59136 0x24243c38973123e 0x187c11282f50df6 0x1c6435786570d12))) (q (q (w 0xa644d84c50052 0x169a101c3ff0405 0x247c3ce823900ce 0x183c36e84df0a8e) (w 0x1316260893b0cf6 0x1ebc0dc83ef0405 0x175c31c83bb0a8a 0xe6a101c52b0f06)) (q (w 0x109c02e835f0baa 0x151448f87af0372 0x1e0c2eb86390776 0x131402ec52b0406) (w 0x49c0fd8355027a 0xeee2818501076a 0xffc21880910bc1 0x15143d7879d049a)))) (q (q (q (w 0x80c02b80590a8e 0x12c4413871c8123 0x15c2a280290922 0x13040fd805d0122) (w 0x15dc2e640299136 0xd7c085838b008e 0x1ebc17a8181017e 0xcfc02c86b70c72)) (q (w 0xa4222805d0122 0x11d41dd889b04a6 0xed4093812103f6 0xdfa014c5030a02) (w 0x39c0808813047a 0x17f437882850c3a 0x1c0409783dd092e 0x1a54061800d1122))) (q (q (w 0xd5417a862b0cc6 0x24c202cc72d0a3a 0x145c2b083c50662 0x22242408497095a) (w 0x115c05c815708fe 0x1c6c1aa852108d6 0x1ad4396890900b2 0x140409381210dbe)) (q (w 0x9da02ec0290a06 0x174048c55d092e 0x1cb448480590e36 0x1b7c09086b50a02) (w 0x75202cc1270052 0x100c02883d70b4a 0x162c3fb855f07de 0x1cd426e85450a8e)))))) (q (q (q (q (q (w 0x198c02c884f1136 0x1372014c4750052 0x239202cc5d70056 0x4bc3cd84810d0a) (w 0x166260805880bb 0x17438288d1087a 0x4f4260869d0cd6 0x1c7c295809080bb)) (q (w 0x1b8c280835500ba 0xa439b8121024e 0x2462d785b680bb 0x1cdc02e88450e75) (w 0x8e442440298052 0xa2c23d405d8652 0x2f4015405980b2 0x218c1268546817f))) (q (q (w 0x130402c41218a5e 0x164205872080b3 0x179c3728355027a 0x130433786a10a02) (w 0x6ea02cc0290e72 0x15942c88915126a 0x9ec0c885b30b6a 0x151c32883830472)) (q (w 0x1a843fa81211046 0x1cf4291866f0c6e 0x11541bc88228377 0x5c1f4420388e2) (w 0x2e406e88890902 0x80c3b2837908b6 0x6ec390812700da 0x140439980590e7a)))) (q (q (q (w 0xa439c850303f6 0x16607780388053 0xb0206ec27f06b5 0x6f41624127860a) (w 0x24413d41bb860a 0x80e0e088f28123 0x2fa129c4c10dbd 0xb9c37140bf818a)) (q (w 0xcfe45486fa84ef 0xdfe39083870e29 0x1cf21ddc16906b5 0x7e21e2c89b0a46) (w 0x55406f43dd84da 0xfdc28f40df814e 0x14bc0e984e887ff 0x100e185860083a7))) (q (q (w 0x20a21ebc3ed07ad 0xfb44b3440b85f2 0x10c626a87fa87db 0x84a1e2c4e50789) (w 0x7c402f421384fe 0x74e26681d280bf 0x1e320f8c2ab0bf5 0x1ac32e447b8532)) (q (w 0x2ae0b780aa8963 0x21720b1c40d02c5 0x31422644c5852e 0x1a343af8915099b) (w 0x124422644eb9196 0xfec21a4567818a 0x5c00c82a8886b 0x164629187f08aef))))) (q (q (q (q (w 0x16d62b0833110e5 0x12442e6c1810971 0x1140d982068bc3 0x1a0d9c5710af2) (w 0xe0c2e245e78522 0xe5e1fe83968bf7 0x1cf2300c0f50f1d 0x1ce439987150b22)) (q (w 0xf3c1b786108c3f 0x1c3413c872e86df 0x9a613483268c57 0x712328c26f0a31) (w 0x105427a41c5850a 0xaec27a465d8832 0xee4388467b89f2 0x1a264a787328d0b))) (q (q (w 0x150234ac5250e39 0x9be27c84f504de 0x1a7626984d50bb9 0x1e0e00980110bb9) (w 0x13e2342c6850e5d 0x150201dc03b007a 0x1054218403d84e2 0x107c27a44158832)) (q (w 0x14fc28c44198836 0x1d063a082c08837 0xdc632e83710cf5 0x1462306c53f0c19) (w 0x19a23c6c0c70c52 0xaa600b80190552 0x1e3e397880d0e21 0xb123cdc2a5006d)))) (q (q (q (w 0x13fc10a47d781b2 0x134c26a807a8ff7 0xf32422c5591053 0xdda1e6c5030096) (w 0xfbc25b485d8746 0xf6c1eb488987e2 0x5fc22143db86c2 0x226618588989123)) (q (w 0x190646a86410d4d 0x1b22315c62b0e31 0x22a639786dd0206 0x2112210c4ff0841) (w 0x1fea422c753026a 0x1fee182827d03ce 0x1be23e6c3f30f99 0xee437c48d984f2))) (q (q (w 0x1b5a472c6fb0dfe 0xe1c38949318772 0x6a405987e29287 0x253e1c3876f089e) (w 0x1c0a4b3c5270a89 0x14a446e48d991b2 0x75e0eb88628a53 0x7ca120c2410465)) (q (w 0x14bc0eb41a5834a 0x14be007878283af 0x17ee3b285fb11ad 0x4c00780110be9) (w 0x1e0e4a1871e8beb 0x1d8246ec8a10e79 0x6040bf85270472 0x1aec25d85450a9a)))))))) (q (q (q (q (q (q (q (w 0x1c54236842f070a 0x137c1bc845108aa 0x1a8433786370eca 0x12ac2fb824b0986) (w 0x125c39e8733095a 0x1adc48d86e08a4f 0xbbc17588a10fee 0x9f40f384288ec3)) (q (w 0xe3c499831f12be 0x223c2ac83790fc2 0x2c4236840108aa 0x16c24a40b1868a) (w 0x1534084818104f6 0x1c44473878f0976 0x20d430241098e5e 0x174c2db81090ef6))) (q (q (w 0x1d1c41580710b52 0xa1405886b701ce 0x111427284750dc2 0x2c61a286990cce) (w 0x2c4084c2991089 0x1cbc2fa83451212 0x1d8445087f70c3a 0x125c29384ab095a)) (q (w 0x2c624b8527113e 0x1aec2a385e10af5 0x9f421084030a42 0x20cc08186d109fe) (w 0x1f7c12586a10c6e 0xf2c08782c4863f 0xea423787c3060e 0x15f448285fa8843)))) (q (q (q (w 0x108435d85e10af2 0x1a843378637086a 0x6b40d487210e66 0x1b4439e87f5036a) (w 0xea418f86e50ff6 0x208c3ef837906fe 0x1c842fb87f50352 0x125c37b873d0e66)) (q (w 0x15ea18fc4ab095a 0x138c2a6880b0472 0x1e3c1c388ef0922 0x1a64317871111ce) (w 0x215a210c24b0e5e 0xd6c0e388c304ca 0x13fc08a80750d9a 0xf241e580e30222))) (q (q (w 0xea4175846f0f86 0x6e42f089388223 0xa1440980c301ce 0x24cc0e38674822b) (w 0x20d41bc80751052 0x1adc3e1811101c6 0x18bc21a8909022a 0x92c1a286990cce)) (q (w 0x108439786e105d6 0x1bcc46e85f50dc2 0x12b424b87f70e3a 0x422088c31f0956) (w 0x1fdc46e85f5068a 0x12ac25684970222 0x149a058c0b1063e 0x173c1cd41099282))))) (q (q (q (q (w 0x151c1c1823904f6 0x151421381211046 0x203c1da84e70fea 0x1ccc30f8721078a) (w 0x213c39c86f70e7a 0x2c40848497094e 0x1cec48e873e8163 0x56c16740b18162)) (q (w 0x14942c5410982ba 0x45633687c68223 0x11b434e84ed088e 0x10bc2a283c50e72) (w 0x29c22a87330e2a 0xde4228847f08b6 0x4420adc0b11046 0x2c423e815d87aa))) (q (q (w 0x100408a424b82b6 0x13b4223895f1136 0x115422d846d014e 0x29e23e847f018e) (w 0x1d3c1bc884f09b9 0x56c12580a708a2 0x207c36040a78162 0x45644d87510e02)) (q (w 0x1ce426483c5101d 0x1ca08ac1150da2 0x1ce0c8824d0472 0x163c06d824900dd) (w 0x1caa0adc2990582 0x2d415b41918872 0x1ba125c2f50516 0x62c1fc824d8faa)))) (q (q (q (w 0x12444983d1079e 0xb341ad42658616 0x20c03f827d0436 0xd6c16c81f8859f) (w 0x86a18fc2cf0436 0x1ba200c1e704fa 0xf3c1fc842181ba 0x224c1d180d507a2)) (q (w 0x3b40ba818900f2 0xc2c024821908de 0xdbc3d540ed89fe 0x9941e880d90826) (w 0x10040768009074e 0x11bc185804909fe 0x1bc13f831e81db 0x184210cc8e3071a))) (q (q (w 0x6f40ef8011074a 0xe841e741df8032 0x4340ef88e30432 0xc2c02480d901aa) (w 0x17720efc0ed08de 0x6f407783a108be 0x11bc132827d0806 0x8641d280088433)) (q (w 0x3cc23781df04ca 0x6f414d88068013 0x354086842083bf 0x35445742198616) (w 0xe3403742658616 0x10440fc83cb0426 0x124257831f8106 0xe41d080f301ea)))))) (q (q (q (q (q (w 0x1a2c13280ef03be 0x11bc07680090052 0x77c01c83a109ee 0x3bc07a80f304ca) (w 0x10d2004c46f0d16 0xe61c683cb0866 0x212076c00908cd 0x36413281df0742)) (q (w 0x124185811f0196 0x12ba076c0ed0012 0x131427f831f0052 0x1bc0e0827f0806) (w 0x21407683a10072 0x32c06c826503be 0x624024830b023e 0x212004c0091132))) (q (q (w 0x155c1bb40398196 0x262378008810b 0x169a076c53b0ca1 0x151c033823903fa) (w 0x12242e6411f8bae 0x996153879a8383 0x115a18fc1e90ce9 0x22b4037436f8d02)) (q (w 0xf3e3d78700874f 0xdba132c2650645 0xdbe232846102ee 0x1bb21e8c17708c1) (w 0x1d021fcc6ef0936 0x1bda052c2c1014a 0x1c82200c6f10cb2 0x100e05980d9089a)))) (q (q (q (w 0xf42208c67909f1 0xa5c14d80ad0f4e 0x104e060844c87a3 0x2262214c7a30a5d) (w 0x4c0cb443388de 0x3e2fb8011001e 0x3e00784290bed 0x1792008c4851019)) (q (w 0x4e22a845707fa 0x15820cbc0db06a9 0x192a12ec55d04ba 0x10a6018803300ea) (w 0x23aa21ac19d03e5 0x8fc14042fd85fa 0xa060c38354847f 0xa7401b83e10c89))) (q (q (w 0xb040a981bb0ea6 0x3c29e835506a6 0x116a0a9c281060a 0x134428d84fd0356) (w 0xd32140c53f03ce 0x56c108835b02e2 0x146c20582c502b2 0xc14140815306aa)) (q (w 0x5640b8835a82a7 0x82415d81870503 0xdac3c684f90a7a 0xdc29a845b071e) (w 0xb140dd815b053a 0x13441aa851b0582 0x54c3068153060a 0x1343e0415389a2))))) (q (q (q (q (w 0xaee1fe838f00de 0xd6a0a9c19702a5 0xf86040885b031a 0xfac05888f508fd) (w 0x84c278808507c2 0x93413f80d9009a 0x54c036851f006e 0xa5c14c829b060a)) (q (w 0xdda109c4ff053a 0x155c01b83e18f4e 0x3a01bc29d0536 0xda03dc07d00f6) (w 0x1f6109803787ee 0x93406c845306dd 0xff40d5815300da 0x1f614b830500fa))) (q (q (w 0x93412480d90575 0xc141fe806d0a3e 0x13d432e85408357 0x1340f383a310ba) (w 0x147c13f821d042a 0x147c126824901b2 0xc140d5806d006e 0xa7414d85570076)) (q (w 0xe9a01bc07d02a6 0x1ea01dc3051166 0x1db43ab407980f2 0x1f63fa872680f7) (w 0x6f403c84d307c1 0xff41fb8961057e 0xde18280370076 0x155c14d829d0631)))) (q (q (q (w 0x3c1b8889c82a7 0x82414041ab89a2 0x1e9c0d584f9030e 0x6ec14c829d0036) (w 0xd5418282c50582 0x21420c3c4d10c1a 0x221c1ad41e782f2 0x6ac27a852103ce)) (q (w 0xa6c14c801b0f4e 0x33c268860d060a 0x15641aa818702ae 0xea4239401b89a2) (w 0x592067c46908c6 0xc1415f85590352 0x20420c883e82cb 0xa740a987a704de))) (q (q (w 0x19840b28557052e 0x156200dc3050036 0xa5c3c580f90e96 0x8441e882be82cb) (w 0x3f40ba816b06b6 0xa6c4214175860a 0xafc0de8842830f 0x5d61828175030e)) (q (w 0xb042ac84ef0bdd 0x5d400a8017053a 0x6c27f847302ca 0xb0200dc037060a) (w 0x155c26984d50072 0x5d607a878a82cb 0xb320c3c2bd0ab1 0x216c3d384fd03ce))))))) (q (q (q (q (q (q (w 0xc140c3858f0c2a 0x11920bac0cb02ea 0xfdc21082190232 0x5940ba87a706ee) (w 0x32c0ef8079060a 0x6c00480d5072e 0x1e9c04240cb806e 0xffc1cb829d02a6)) (q (w 0x32c34182c10376 0xc1400d8009006e 0x6ac0b7811a810b 0x32e13e8211041e) (w 0xd3409d83e50835 0x32c1ad823102e2 0xa6414e807902b2 0x17cc16281bb0816))) (q (q (w 0xd5428e818b01aa 0x6c0b280850a36 0xd1c007401b860a 0x32e29f800e810b) (w 0xd1c19041198a7a 0x1c3424d87148237 0x54e1d783768277 0x3c1a381310ea5)) (q (w 0x19ea0bac7a70762 0x9240e141878832 0x1aec29286b68357 0x77e0b581588377) (w 0x1bfa0f3c4cb11ed 0x157a104c6ef104a 0x25ea107c5390672 0x21ac0c64211845e)))) (q (q (q (w 0x3460688078831b 0x1a9c3548285105d 0x856406870e8427 0x16f208fc68d023d) (w 0x2e419142198e86 0x14641fb83e6843b 0x8c629e8896845f 0x1d7a126c299064d)) (q (w 0x1512137c5690702 0x1e213ec52d12da 0xa7403c427f854e 0x224425b42818536) (w 0x104427a42a78972 0xabe157844e8577 0x1b02166c46f0e89 0x22f407a861b003e))) (q (q (w 0xc6635e82f50d4a 0x93c07a885500bd 0x12941f6405f852e 0x8842d885af00e2) (w 0x6443904339880a 0xcfe19f87208323 0xd360bb868108b1 0xa5c14e87a70575)) (q (w 0x78e0f18674853b 0xdbe36687710d6d 0x1992008c49b0021 0x9e438a4371875e) (w 0xa721bbc7210e7a 0xe5e2ab829d8536 0x7da077c0ef0e95 0xb9c40b41f7833a))))) (q (q (q (q (w 0x102a173c2850982 0x35420543a781b2 0xcf43ad856287a3 0xf9e058846087c3) (w 0xfae1d4846f1292 0xef6007853d0779 0xef213fc2a504fd 0x126c35842a58c1a)) (q (w 0x126c36343bd8d66 0x126c39243ed8d92 0x20b4334807887ef 0x104629587f0880b) (w 0x106639287230e16 0x106e1d2846f08cd 0x4e200ac01501f9 0x5c07040fd802e))) (q (q (w 0x26604c8078802f 0x1e2070c2a300f1 0x2bc03c40a98152 0x4d609a8078815f) (w 0x1e2064c0c900f1 0x4c403c40f981f2 0x4b609680788263 0x38203cc0d300f1)) (q (w 0x3863d880d38542 0x180209cc29705f9 0x34c45542a38542 0x9f6260827c85fb) (w 0x58a08fc05b023d 0x135447141639252 0x6c4137442189a6 0x9be20e84df09ba)))) (q (q (q (w 0x114e2a785531221 0x125614580bd056d 0x131625085990971 0x125c22f859f0ab9) (w 0x132e0da892a8993 0x153418b82510b09 0x1c22278c42f0fe2 0x156227ac1b108a6)) (q (w 0x40c36044f78502 0xbac142825e8a4f 0x14d62a787d28a5f 0x54229cc22b05b5) (w 0x138a0a8c7b50a6e 0x258a29bc5790372 0xd2c007453b852e 0xebc069434b8692))) (q (q (w 0x150607a82190b7a 0x118407980ef030d 0xc0c2a040ef88ca 0xb6426984fc8a83) (w 0x209216cc43101f2 0x134c07c44318936 0x1ac406187168ac7 0x166613c86ea8b17)) (q (w 0x13da2cfc4d1111d 0x12da277c4ef075e 0x109624c8487084a 0x13de26886710809) (w 0x153411c82510af5 0x4cc3b445a78a8a 0x120420b800e8b5f 0x16be2d7826908fe)))))) (q (q (q (q (q (w 0x1bbc39986890ea1 0x1e7c3a883ce8b9b 0xf161e28738879f 0x1e22e7c5250e4d) (w 0xb022ebc4d309aa 0x1fa422a45dd80f2 0x17be31c87388bcb 0x1bf22fac27f0ab1)) (q (w 0x17de36386db03e2 0x51e0a3814b0215 0x3c648980f105b9 0x137c11d88bf0365) (w 0x1a60db82f300d2 0xa4a16ec42712cd 0xbe437b4293898e 0x19bc14185c5057e))) (q (q (w 0xccc18a44c78c6e 0x109c2c786f70e0e 0x1b442d3830511e6 0x10f448280270326) (w 0x170419784c70aaa 0x15e42be85810ebe 0x1ccc35086370cde 0xe0c37284df0352)) (q (w 0xc52197c4dd0e42 0x1c1c14184fb0fda 0x23cc2c782bf0dee 0x15343688427060a) (w 0x8f411c81af036a 0x1c841c1832f046a 0x1ccc35086370cde 0x1b9426f81a909ba)))) (q (q (q (w 0xf140cb82c4835f 0x151c3688037060a 0xde0d48239036a 0x169c01380e50d45) (w 0x15f42e5838b085e 0x2cc06c80370d76 0x1a8431b866f058a 0x6a440e86f7088a)) (q (w 0xe2c0fe87ee806f 0xa4407285cb05a2 0x1aec0da80270afa 0xb9418283070da2) (w 0x1a8431b866f006e 0x6a440e86f7088a 0x1dec0bb8014806f 0xc143cf80158e9e))) (q (q (w 0x1c5440c82bf00f2 0xdf41af82810d26 0x6bc40e803706ba 0x6a426e87330dca) (w 0x1ce201bc73f09be 0x5fc22181210ef6 0x19bc083810b01c6 0xbd421787150c6e)) (q (w 0x6bc32686ba835f 0x1c541bc81dd0166 0xea401441af885e 0xa623783cb07a6) (w 0x152a085c2f50215 0x6bc390802b120a 0x15f42178575008e 0x6c40dc85a70af2))))) (q (q (q (q (w 0x18dc3378037036e 0x137426f87330d42 0x394168402b8e7e 0x1c40e86f70522) (w 0x6b417b81fd0dca 0x1c42db827b1186 0x57c128808b1056 0x222425e854d062e)) (q (w 0xfc41c083ef123e 0x18dc337802b00b6 0x6a426e87330d42 0x1c82015c73f09be) (w 0xb1406c8403129a 0x230c0d686e5060e 0x1c43a385b704f6 0x6040be83170d76))) (q (q (w 0x18dc33784bd096e 0x15c26f81a90d42 0xde2a2854d04a2 0x22e40e8355014d) (w 0x1154045846d09d9 0x12ec3958721092e 0xdc0a484890922 0x13741bc84df0352)) (q (w 0x11443904037827a 0x1c541bc84910117 0xde404540a7885e 0x604085408b8e2a) (w 0x1aec02480288217 0x6442b980470216 0x2fc22689350ad2 0x1b4404584450706)))) (q (q (q (w 0x18dc33781b70362 0xde439f87330d42 0x11bc1f340298e2a 0xa040c889470742) (w 0xafc06c8403052e 0xf4a023c307058a 0xc1402583cb1036 0x1e7a025c7e7057e)) (q (w 0xa0415f830505f2 0x22e1cc83a10752 0x4141e680e3019d 0x22c44082e5060a) (w 0x125c09e87210182 0x11c35d81810972 0x11ac025408b8e66 0x60425c84970116))) (q (q (w 0xa437280470d76 0x108c2178715014e 0x6a41bc802b006e 0xa639984df09ba) (w 0x13fc0f480e10ef1 0x109c24c84b68057 0x11e3348078806f 0x12e1c7862d08b1)) (q (w 0x22fc0a3823b0af1 0x138c26f83850efa 0x29e1b183648117 0x2fe33586330e91) (w 0x9ea060c3e504fd 0x1d6416f40e180a2 0x1162085c4d109fa 0xa5c3b34149871e))))))))) (q (q (q (q (q (q (q (q (w 0x5f61c383c082bf 0x236046808f0a99 0x129a047c38f08a9 0x3ac06941818936) (w 0x5d60ba846881d7 0x1e2c11584210581 0xa5c0f4875705f6 0x6be14785e68323)) (q (w 0x77601980350f59 0x8ae05981070c7d 0xcaa11ac3030545 0x11bc0774239876a) (w 0xcaa077c4ff0752 0xa3e0ee866309fe 0x8ae16186c30455 0xd601780350b59))) (q (q (w 0x193c01780310455 0xb4432382830352 0x19bc01882d500ea 0x8ae0178033040a) (w 0xcc10281a91039 0x816115864b005e 0x66e102819b0c8d 0x196c19887950cbd)) (q (w 0x18fc323805f0272 0xbb417b82f30c96 0x19ac0ee86630336 0xd4329405f8cde) (w 0x195c0ee866301de 0x158a0cdc05f0c86 0xbfc18f82190ff2 0x49a102c3a909fe)))) (q (q (q (w 0x41c32382830166 0x192c177842905a2 0xc401a8653040a 0x7743318033005e) (w 0x66c31f805f0c86 0x1f8a01ac6570cd6 0x192a02fc86f012e 0x2064205828305a2)) (q (w 0xd4019803101b2 0xc841828096824f 0xcc416082c30c9e 0xb441698283051a) (w 0xcc018840b0c96 0x66c05981068337 0xbc01881270c7e 0x8e410286528063))) (q (q (w 0x190a093c1dd0cc6 0xcc01781270256 0xbe01886470852 0xbd432581910c8d) (w 0x19ac0ee866305de 0xce3ec80348063 0x191c17585410c95 0xa3c018863f0066)) (q (w 0xc633581dd0cc6 0x18fc32383a70c95 0x190c17b82f305da 0xd4335802f0062) (w 0x1fd4366402f8cbe 0xafc25881a906aa 0x1f9a018c009060e 0xa643608825092e))))) (q (q (q (q (w 0xd606c81488067 0x1afc36880090065 0xc623780090062 0x155421e839b0b41) (w 0x15bc2ea84c1011a 0xed4378820f034e 0xa041ae82830c26 0xce046802f028a)) (q (w 0x130c06cc3550de5 0x1bb41aa83ea824f 0x12c409385550872 0x255414186f70066) (w 0xc417680090532 0xa0423880348257 0x1bac09586ee806b 0x4ae01882ed006a))) (q (q (w 0x3540d487f501b1 0x35618382c1057e 0xc601882ed0256 0x11940d687b30991) (w 0x15544a6846f0fce 0x1d1c2ba8127008a 0x51414a89091056 0x1bac01983a30962)) (q (w 0xa6414080350dce 0x1bbc06a85570506 0xc407f83b50dee 0xbc00486bf0c26) (w 0x50c0b04033811a 0xd52022c3150636 0x98411f40d58962 0x249408a88dc81b3)))) (q (q (q (w 0xb4425781c70ad6 0x125c23280e301e6 0xa6c14087e70742 0x11bc2ab82830532) (w 0x140c0d184fc822b 0x43c20d841f0386 0xe9421a83c90796 0xd6a087c46f0106)) (q (w 0xea427e813f007a 0xff41fd810f10a6 0x9242f9890f0a26 0xc1c06a82c1057e) (w 0x91c28f403d8012 0x229442d83fd06b6 0xe8423280f3095e 0x155c14c82810fce))) (q (q (w 0x2423780d5007a 0x14841e7403d860e 0xe40cf886f04e6 0xe841a9835903ee) (w 0x3c23383990752 0x242378033095e 0xb0408682bf0312 0x13f201cc03d060e)) (q (w 0x22e420f850302ca 0x20c1d2841b086a 0xafc08b810d0072 0x11bc00483070582) (w 0xcc0188115007a 0x35405840318012 0x11f412483fe8067 0xcc3f382bf01aa)))))) (q (q (q (q (q (w 0xc42378009060e 0xc6c11b85088063 0x27c2d8855510b2 0x103446780710142) (w 0xcdc47088d304be 0xbc1468751104a 0x10e44174033811a 0xfe43a886fc8073)) (q (w 0x1bfa01ec55d10ea 0x157401e83f90ea2 0x27e11880ca807b 0x28627f84d10549) (w 0x8bc03f801903e5 0x2c628c8417095e 0x2c6058826b0349 0x2042065c8b70bdd))) (q (q (w 0x1304014410d8a56 0x22d439c40298e72 0x4560468578821f 0x15f208bc08d0ebd) (w 0x2342b64127811a 0xbc04680708257 0xbc046857e80e3 0xbc046856e827f)) (q (w 0x23401785848287 0xbc046882a8293 0xbc046874682c3 0x646017856482cb) (w 0x15a2003c02f000d 0x234467419b805e 0xbc46d41a3805e 0x2344b941dd811a)))) (q (q (q (w 0xbc49c41f3805e 0x23449b41f7811a 0xbc0b14219805e 0xbc20e4163811a) (w 0x8be04689148457 0x253211bc02f1209 0xbc0ea4239805e 0xbc046802683ab)) (q (w 0x8fe017843e804f 0x22fa123c08d0d21 0xbc1994249805e 0x2340d94261811a) (w 0x9ce046857a8367 0x229a147c08d09d5 0x18a148c02f011a 0xa9a031c08d005e))) (q (q (w 0x23408f429b805e 0xbc0468338823f 0xbc04683408547 0x234017826e854b) (w 0xbc04684f084df 0xbc046802c854f 0xb4e0468536805b 0x1a216ac08d0b4d)) (q (w 0x22a034c08d005e 0x2fa045c08d005e 0xbc0d7408d811a 0x1b3c13b86f4805f) (w 0x235415940bf917a 0x1b8417586f2835f 0x6f40c142778e76 0xbfc1a587be85ef))))) (q (q (q (q (w 0x1442a342fb8106 0xc5c2ae40518a56 0x1bf218fc52b062b 0x2b2195c6db10de) (w 0x11f4394432f82ee 0xcce39884970936 0xd5219cc4d310b9 0x14f428c434191fe)) (q (w 0x3e42c4436389a2 0x174c0b040f981a6 0xdf62e4816486cb 0xe060b0878103b1) (w 0x5921d1c57502c1 0xc2c45743c58a62 0xf3617988008793 0x1d3c1d484ad030d))) (q (q (w 0x35e06b83c8879f 0xfda1a0c46d0681 0xfb21e4c9170a56 0xf4e23a87b7102a) (w 0x1042a6824b0115 0x1c3c365842f036e 0xbd430183d30e5a 0x8ec14482a48117)) (q (w 0x23c4139817f05aa 0x1e542a685330f7a 0x1c3c21787f10936 0x45216ac31d0e5a) (w 0x4ec21581490d1a 0x1443db8545094a 0x22c0fd82d50a56 0x1ad2028c603063a)))) (q (q (q (w 0x4ee23a83bd0f6e 0x1b7436b893b0fe1 0x754346811685ab 0x15742af872d0856) (w 0xef630188750a8a 0x1ef419882ff1115 0x126c3ca88b50a9a 0xef448b852b085e)) (q (w 0x1c3432c870e877b 0xc3c14a83bc87a7 0x1461e9808b00a2 0x4ec028813d06a9) (w 0x14601482d50682 0x1c3a02ec05d01c1 0x151c2a6852b085e 0x24240a485b300ba))) (q (q (w 0x9ca02ec295028a 0x15142a3868d0856 0x17448b870d0e5a 0x17614a81f10c06) (w 0x1acc35684110d69 0x1c0202ec05d05ea 0x22e37c86ff0822 0x176045805d05a9)) (q (w 0x22e38984110e6d 0xd5409e805d0e62 0x1ca202ec0290682 0x38639887370cb2) (w 0x14607080510831 0x4bc3e280c10b5d 0xa402e805106aa 0xec1a7805e80a3))))))) (q (q (q (q (q (q (w 0xd5428d88b301b6 0xc1c3eb405d8532 0x32c223885e80bf 0xd5c1bc836b02b2) (w 0xb0c162845b0502 0x150c23440c181b6 0x56416784470c8a 0x86c07681f88197)) (q (w 0xc1401d80cb06b2 0xdac1b680190356 0x30422d86290726 0x1f6406d8501009a) (w 0x146c28e80db0816 0x306028805d06aa 0x7d2065c59302c9 0x99c0d240e1833a))) (q (q (w 0x4ee05a822a81db 0xc8a0d2c80900f1 0x50409441f58262 0x5c02c409d813a) (w 0x50600385da8253 0x7e637080c30d6d 0x127413d80710b6d 0x121c2a684b704a2)) (q (w 0x16c212891f085a 0x99e142867684a3 0x9ee36984b30d7d 0x1012162c5d70ab1) (w 0x24b415242cf8502 0x34403742d5898a 0x34622a84570722 0xe0c26d802f0aa9)))) (q (q (q (w 0xd6603381da86af 0x14ea043c1a9010d 0xd2c1ad818d02d6 0x19220b5c2f9052e) (w 0xcc41a58561092e 0x2161a2808486d7 0x9c40bc841f001d 0x48404883d682f3)) (q (w 0x1d94285854704fa 0x1f8a048c68d0206 0x23c068412181be 0x3460d4807c811f) (w 0x1c9c1e483b10215 0xb8c3f9855f0ac2 0x25941a58331052e 0x632085c2f90e56))) (q (q (w 0x4e43c8835b01f6 0x20720c6c29705f2 0x34628386ed01a2 0x246419888650655) (w 0xaac39585cf0fe6 0x163a068c0d10a0e 0x14ac260803d04b6 0xf6182872b0e4a)) (q (w 0x14ac01e88110d8d 0xf6376872b0e4a 0xa7427785eb0df9 0x1ca436382ed0532) (w 0xf4268872b0ab2 0x6c06887270dda 0x1e74392403d807a 0xf408581c702be))))) (q (q (q (q (w 0xf606887270e56 0xb0c16083050385 0xcf43d440d18532 0x57e1b283668217) (w 0x96e26085230121 0x5140d3815f0f5d 0x1cac46887b7041e 0x130437e803d0db6)) (q (w 0xe1c31c415f8e46 0x9c629a88e8841f 0x1c9a13ec20f02bd 0x9f438b80510b22) (w 0xf4391815f076a 0x96c393405189ca 0x2220afc03d0db6 0x1bb4152884704b2))) (q (q (w 0x21c42734089861e 0xcf40b085d30982 0x59c24f8089050a 0x1b6c39187870aba) (w 0x144395852b007a 0x13940af80c1076a 0x41425a854480a3 0x38c358858b05ea)) (q (w 0xe64230846908de 0x1ca410787af0e16 0x125c29587170e46 0x1b6c39587b70e56) (w 0x8c2028c051007a 0x13441988085112a 0x4c4116868e8113 0x21cc13f83230642)))) (q (q (q (w 0x5bc2888324820b 0x1d40e384fd013e 0xbac268846901c6 0xec41d7810480eb) (w 0xa14175808900ea 0x1c94394803d0db6 0xa7c3b3407580a2 0x125c03a86ed013f)) (q (w 0x2482098c0510e4a 0x2c06980fb0eb2 0x7a4118834b06e6 0xee4385400b89a2) (w 0x1bf42f583990752 0x125c391872b00ea 0x57e028872509a2 0x1bb437e800b009d))) (q (q (w 0x1b6c395815f0262 0x57e0288725007a 0x13d441985670521 0x6dc22984e1092a) (w 0x14d4468416f8986 0x7410286fd0e16 0x188c261816f0d8e 0x1b6c02887250e46)) (q (w 0x3bc385422d807a 0x6c4006876f0b16 0x234c2aa81650472 0x8b436386ed050a) (w 0x1c8c31184c302de 0xf436d80510e4a 0x1c5c0af87270e2e 0x1c8c395849f0942)))))) (q (q (q (q (q (w 0x57e2e787f0801b 0x1c2c395872300ea 0x1c9424b800d0e9e 0x194022416f80a2) (w 0x5842cd8781008b 0x238446981fb02ca 0x1bf402783370562 0x127c250828502de)) (q (w 0x1b6c02887230e56 0x2c0af404f807a 0x19602887250e46 0x6dc37e813100f9) (w 0x1bb403286c7003e 0x343a7870b009e 0x125c395803d0db6 0x11a2006c0510e4a))) (q (q (w 0x7a407a87bb0eba 0xbd437686c70d62 0x1b6c39482eb05e6 0x340288725007a) (w 0x194385400d892e 0x13e0288725040a 0x1c9a032c0d906b5 0x7c37e87f7013e)) (q (w 0xf4006872b009e 0x1c9a027c0510e4a 0x209437e80750fee 0x1cac006804f0dda) (w 0xdc410685ec809f 0x157203ac3af09fa 0x1ef203ec72b001a 0x1c2c10b820b10fa)))) (q (q (q (w 0x1d540508187124a 0x1c942688723095e 0x1d408240d980a2 0x21cc06c808102da) (w 0xbac41286fd0112 0x134400586ed050a 0x1b6c03e85210b9e 0x1cac0068729007a)) (q (w 0x360288725009e 0x13e418687c30a09 0x17f408e8065075e 0x5dc33e88c1020a) (w 0x2041a3817302da 0x1c9c268804f0bee 0x1b6c00686c70206 0x1960288725007a))) (q (q (w 0x107c49288470161 0x134403284af0762 0x1b1c2fb81030e4e 0x13c01e86db001a) (w 0x1f92006c0510e4a 0x36027800d0106 0xf609381b1000d 0x68a027c3a5001d)) (q (w 0x1e8414680330006 0xb7c03b85888007 0x4b41934033852e 0x1462ab84d70a2a) (w 0x19607687cf0649 0x90203bc0cb0441 0xcbc232407d833e 0xaf4023408188c2))))) (q (q (q (q (w 0xe841978772808f 0xf2041c2810fce 0x1dfc41986730fba 0x1ce0fe8072807b) (w 0x7d2058c4850429 0x230c37040cb84fe 0x366427850d0d9a 0x115c22d846b0c11)) (q (w 0x47613f8322820b 0x7a07dc0fb0b85 0x4c616d82f905fe 0x4120afc2ef0d69) (w 0x209c39d416d81b6 0x120c006416f8e6e 0x24840bc846882e7 0xb842ab80d3075e))) (q (q (w 0x320bbc1e90b7a 0x3d40bb417988fa 0x68e18c86ce833f 0x1c7a0fac8310e7d) (w 0x257438941fd92b2 0x83643487048417 0x18ca0f1c4d503c5 0xc0c0cf42158f2e)) (q (w 0x8862688230833f 0x35a116c4d31241 0xa8407d40d788e2 0x7961a481e481f7) (w 0x22da118c0250521 0xf3c4764241861e 0xd601a808284b7 0x1d2041c60304dd)))) (q (q (q (w 0x140e5407589a6 0x6ce3bb81b2800b 0xaea02ac055023d 0x662698019075e) (w 0x3208fc3e50019 0x12ac00641cb87b2 0x9f61f1800c84df 0x32148c4ad0019)) (q (w 0x4bc00641338266 0xa761ef800c825f 0x3209ac1350019 0x120400642a188fe) (w 0x3f623a80fc801b 0x15201ac46b0069 0x9b409c405580ae 0x7bc29c4057849e))) (q (q (w 0x74c0a1413989aa 0x66e2e885d50336 0x2dc11841d38736 0xaee26a888e84db) (w 0x101c42688410541 0x5e4451800c857b 0x2e41d781a485b7 0x104a0d2c46d08d2)) (q (w 0x209437a42e18922 0xa44137800e85c7 0x1fc03e811a801f 0x934134807c80ff) (w 0x46e1ea817880fb 0x1da126c0df00f9 0x87c437407784aa 0xbbe24b82a084df)))))))) (q (q (q (q (q (q (q (w 0x54a174c2e90d71 0x4d4150415389a6 0xd8412a837c85e7 0x13740888375062e) (w 0x157c3fb81670986 0x95622283b50a4a 0x11ac3bd834d0e9d 0xde40d4868b103a)) (q (w 0x95437288230fea 0x4bc00642558a0e 0xc660e987ae8607 0x343e883f30795) (w 0xc8e237812310fe 0x1bc420087af0732 0x35c0fa804905ca 0x1bd432086ef017e))) (q (q (w 0x1bd432080bf01de 0xe340498058864f 0x5c1ca432b8722 0xd043f98276802f) (w 0x1bc06e8331002e 0x226419381f50656 0x2fc024846f0246 0x5e17286f50c82)) (q (w 0x5c22880930251 0xb9423788990246 0x1bd432080bf0092 0x1ee42304017864e) (w 0x1be320846f0846 0x2fc07786390de1 0xf2a049c6f50c82 0xde4273839900de)))) (q (q (q (w 0x1bc429584c10126 0x5c0bd80ef08de 0x1bbc0fa80bf0092 0x74a00bc6f50c82) (w 0x10ec21e84090942 0x14ac27385550f6e 0x19fc3b187bc80df 0x14cc1d14093885e)) (q (w 0xe1c1e0855f0086 0x1584250834103fa 0x7ec3f981cd04ee 0x7d417a8641017e) (w 0x82c36986ef085e 0x24a091c6f5002e 0x1bbc09180938662 0x7d400b820b05ca))) (q (q (w 0x48e09782a0802f 0x5f2094c0f30865 0xd042b881fd0086 0x10bc2d58561054e) (w 0x82c3f888370126 0xbac07f86e50dba 0xb9405f81fb002e 0x32408f800c82fb)) (q (w 0x326097821102b2 0x1b9432c80ef0dbd 0x1d44077893a839b 0x74e05f86e5002e) (w 0x7340e980c90da9 0xbac1aa818b0dba 0x7360be80bf002e 0xb24077879d0dbd))))) (q (q (q (q (w 0x5c17586e50fe6 0x5f40e68277017e 0x7360c580c882fb 0xc8c055845f0541) (w 0x124064846f0866 0x1cda024c0d70316 0xa1421c882f01de 0xd5406b81fd0092)) (q (w 0x5c0be86e305ca 0x5041eb4049817e 0x18e426f81110362 0x10ec0778737063e) (w 0x1792055c633087a 0x237c055871f08e2 0x12413b893d1006 0x1b8c00b80bf0e62))) (q (q (w 0x24aa024c1f502fa 0xd040fe8783055e 0x1b8c1428555127a 0x5f40248713002e) (w 0x7d44a287f08157 0x5f402487130e62 0xd043c184dc817f 0x5f4055854f017e)) (q (w 0xba437140498092 0x5e02480170c82 0xf0c2d583c50ab9 0x2ae29983c48093) (w 0xf0c2ae81d50abd 0x3264868704817f 0x123c196812b0b7d 0x62409440d78922)))) (q (q (q (w 0x4ae0dc84de8253 0x155c26c84d70bb9 0x1ae448386e28283 0xbcc0f0810482fb) (w 0x72c14e812f02b6 0xd3c00781790542 0x25c20adc085068a 0x5e41508171026e)) (q (w 0xcc40ad8561092e 0x56e3a7894a826f 0xd5408f81550209 0x556150817902b6) (w 0x252a0adc97506a9 0x2e44378625034a 0x115422d846d026e 0x5e403680c70bc6))) (q (q (w 0xa840aa815b0542 0x5563ca849702f2 0x105c08f808504c9 0x56e1aa812f0606) (w 0x5c600685e30649 0x15820c4c38f0671 0x154c189415582aa 0x6963b2872e8317)) (q (w 0x72e31485d708b5 0x2b622381df0159 0x11520e9c6390e59 0xd8a0eac2db057a) (w 0x75422b41df882a 0x1de03b837483ab 0x8440f0c06b011d 0x115c0fac0b906aa)))))) (q (q (q (q (q (w 0x9fc3cc851e83fb 0x95e12b81788417 0xe440fa80b90415 0x25c20fac455071e) (w 0xa840bc846d0172 0xaec02c420b84ae 0x95e2308463075e 0x1562063c0c705b5)) (q (w 0x622075c4cf01d6 0x12244624189823e 0xcd41b2839e84cb 0x1cc0ff88bb077e) (w 0x25e406f847a80e7 0x1ba42cc86f283ff 0xc5c0b3807684ef 0x1de3fb87f30a4a))) (q (q (w 0x124a14ec22b0aa9 0x1ffc1e0814d0856 0x10e446442a7870e 0xaee27a8076855f) (w 0x18e20ccc19903b1 0x7660b281170712 0x89a015c4d10055 0x16e436f42278752)) (q (w 0x123426642bd8e02 0x20cc08a42c98872 0xb9616482af05b7 0x1cba08ac2370229) (w 0x237c36e42e98576 0xf5c08842eb8dc2 0xc4e2d282f38eca 0x183a10ac2150c1d)))) (q (q (q (w 0x9401080230be2 0x8e4b588748043 0xb2c12c82870549 0x128424f855f00de) (w 0x96107879d0982 0xc07180ff019d 0x1f7c16d42cb91c2 0xc5e123896e85b7)) (q (w 0x161a0dac1b509bd 0x6d204ec44d013a 0xab440241b58986 0x15541458231089e) (w 0x20cc26184f5046e 0x10e404e423185b6 0x154c21b802e813b 0x140d6876e846f))) (q (q (w 0x155411c8164800b 0xa2e26081a709ea 0xab626883970ab1 0x48610881bd0241) (w 0x8c2031c75b00c5 0x99a108c2c90eea 0x3a62ca816501d2 0x42624e81090971)) (q (w 0x99e2dc85271201 0x160c31680d30f49 0x5e412183fe81a7 0x1fdc3f984970662) (w 0x97c19b802c85b7 0x125c08d402d852a 0x1fca08dc7f70222 0x1252191c71d067e))))) (q (q (q (q (w 0x58411582d306ae 0xc962aa81650292 0x1c7436c82250ff9 0xad411e832c864f) (w 0x92215ac0bd092a 0x24bc124c2d3017a 0x59c18b432b870e 0x24ec27487870f6e)) (q (w 0xc5e36f86d304a6 0x1b52124c249089d 0xcbe37086d31232 0xce638d833f0f0d) (w 0xcf619f87930dd5 0x1bcc366880f0e69 0x84e10986b48693 0x257a0d1c9570345))) (q (q (w 0x6c07e889b05b6 0x1fc06880791166 0x60c17b829900fa 0x1bfa03cc30512ee) (w 0x46c473407d8b9a 0x1f40aa849b0cfe 0x47203cc0791142 0xde422d80b90c5a)) (q (w 0x1fcc198806d0eca 0x41413f821c80ff 0x226c198817b00ea 0x55433f84bb0a42) (w 0x1fc39788e712be 0x125c24d820a80ff 0x1fc450807d01fb 0x6c060407980f2)))) (q (q (q (w 0x115a08ec07900ff 0x82a063c455018e 0x242c056417b82b6 0x11a4359818501c6) (w 0x2b609e84970936 0x1ab20c2c22b09b9 0x61407286b30126 0x55c168845b06f2)) (q (w 0x8b403a8217038e 0x2b42b0855d0a42 0x97c09f81650b46 0xebc14183c30112) (w 0x1d618e84d10bea 0x1ef412e817f0549 0x1aa437481550936 0x5ec18e80750dde))) (q (q (w 0x156400b821506aa 0x304268811d061e 0x8ec0d7407580f2 0x10bc08b854d0372) (w 0x1aac37c82510382 0x85410488250daa 0x1bfc1ac82b0815b 0x5943c080ad0936)) (q (w 0xc741e1825f02c2 0xca40d740ad802e 0x1f740aa81dd0372 0x1b4c37786a904a2) (w 0x85418e80ad0dce 0x9ac08940ad802e 0xa4422e800f0232 0x304268820b018e))))))) (q (q (q (q (q (w 0xa0c03a80ad026e 0x1394268811d0ab2 0x1d60fd80790182 0xd5203cc46b03f9) (w 0x115a056c15b0246 0x47603a846b03ea 0x6a400d884f09bd 0x47608e805d0306)) (q (w 0x5445b849b03a5 0x11440358379011e 0x96a00ac46b06aa 0x1d2091c4ff09a2) (w 0x1f200ac11d002a 0x47400a88a10936 0x182c01a803a802b 0xb3c1c7845a8077))) (q (q (w 0x5041aa80db0ce2 0x2e41774137860a 0x11ac0918457116e 0x5408e8075026e) (w 0x50623581d4826f 0x1d408e8015026e 0x15641d78080802b 0x23a203ac4d10b3e)) (q (w 0x47621c89070e9a 0x4de36e80110dad 0x47435980110d59 0xcfc3ca411d826e) (w 0x47608e8719044a 0x4de386876b0891 0x145c13f80850641 0xd54181811f04fa)))) (q (q (q (w 0x143c1a9811282af 0x340ac800f0a2e 0x2a605780a90542 0xca415881010d51) (w 0x5843c0821903b6 0x5c14a89311212 0x4dc054818f028a 0xe6409e88e5067a)) (q (w 0x15642bb808106aa 0x11cc0fd84e509a2 0x55c31d8215002e 0x220a057c015023a) (w 0x44e0bc82a10766 0x43c37d820f0df1 0x11cc08984970482 0xcdc24b82ca821f))) (q (q (w 0x43a0acc8250ea2 0x5408e8157015e 0x1bbc01686fe815f 0x14041ee821a805b) (w 0x37c3a9835100ea 0x13414c81210582 0x2bc182801508e6 0x126c3a681d2809b)) (q (w 0x2bc00a801b116e 0x125c45b410f809a 0x54239801b0226 0x136087804d015e) (w 0x46c38881f90891 0x5408e804d044a 0x5641cc88e4815f 0x1d4446c410f88c2))))) (q (q (q (q (w 0x9dc087889b0672 0x2bc45084970942 0x1343158473002e 0x93416040af802a) (w 0x44a087c2990b1e 0x228424b849b0036 0x18ac0578305021e 0x13600a8473009a)) (q (w 0x204a057c4ff1109 0x1dac1428113919a 0x5c37786b30dba 0x15742cd80aa823b) (w 0x121424d84c5013a 0x55c090c439023a 0x56e00a830f044a 0x1574057c521015d))) (q (q (w 0x10e408e417b916e 0x126c0bd411d8e32 0x5ec026417f823a 0x56438d418382b6) (w 0x61637586fb121a 0x3dc0c7c11f02e5 0x78c4ad80a1088e 0x1c0429580248143)) (q (w 0x13d411140f78daa 0x156c0b1831b0652 0x943a886f082c7 0xc5c03885b102c6) (w 0x3dc24f84a1052a 0x5c10a863b005a 0x1c409282a080e3 0x125c25081850142)))) (q (q (q (w 0x5fc01685070306 0x5c0ad863b009a 0x20cc174402d802a 0xa6a038c72f0dba) (w 0x204c2f0823d01ae 0x1b8414283e10202 0x5c3fb86f30d6e 0x7e408340d7842a)) (q (w 0x1f3401f81110d6e 0x38c223817307aa 0x5c27f83a9019e 0x38e0128734807f) (w 0x38c083c8330575 0x48410a803f1136 0x1c406b8497009a 0x5c016830f044a))) (w 0x125802a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,10201006085),(1,314470319957642904091991719960),(2,12027741060702021165091),(3,1787965338231652356),(4,110513066680473),(5,129208119910569),(6,13557252186),(7,14966702170),(8,572010485097603145),(9,118761551397019),(10,7859132723451384553593),(11,12215287865),(12,1044962120230682792),(13,15503630505),(14,127006143865001),(15,12080971835),(16,12080054277),(17,8486457106852894957652),(18,314470019238992172707211550724),(19,2804202359321729925138),(20,1884286),(21,8671010156670679965865),(22,71031107327943146151600249),(23,1787965339641208836),(24,905323592807555193),(25,8486331036855291936918),(26,959377233763803315),(27,53332488708175),(28,56630956433458),(29,959377233763803305),(30,2170406014426190011837534980743172),(31,2609501646025495106274217382352042570847830101),(33,145138219417609),(34,400218920854903678837517294263458528026647),(35,8670929080880995778709),(36,1765480879427928119),(37,65289853477496115269173400),(38,7379517377534936211577),(39,110514274680990),(40,1058470719552503965),(41,3219773),(42,60480052109351),(43,100617462079641),(44,106663500783767),(46,129206911983797),(47,117110136406169),(48,3557187625),(49,2555858464789129534728652097732638),(50,6899902031069738975386),(51,319523),(52,164709294716178710696158907028704004816900),(54,1917085),(55,314467903434340400870629720068),(56,70728801847332277097807928),(57,1137446908443930218756545152325084832818602021),(58,8671010164917218492568),(59,572015980440813602),(60,8670929091877588598936),(61,1040444775902650537),(62,128655344189536),(63,1058463023843680425),(64,972886383378456728),(65,1769943793567760402),(66,13825990843),(67,14295539860),(68,71032915158411854750343218),(69,1035937873981800545),(70,36270652577777240387076114),(71,972894630990676130),(72,4058765638007656235061),(73,828732156934692927),(74,855785096552456355),(75,11476992165),(76,13020446739),(77,215509111209993),(78,85232738685098413414367262),(79,129208119943351),(80,581901642121471166356470825050),(81,102816753819802),(82,524942193923226597285644402839),(83,4631060530),(84,581901641088354411889638482010),(85,215512802779166),(86,129206911983706),(87,1058472919515340911),(88,69520613784891155980968021),(92,98966449619093),(93,46734411997225),(95,1765480880300236855),(96,129208053047496),(99,972894630923681882),(100,837739357733183543),(101,873802793865199775),(102,102266661765171),(103,1040453573941592214),(104,842272647664648340),(105,69822218401816664664637589),(106,129204764344473),(107,38883610720961011896353753395018506298),(108,8634112153377687060522),(110,855785095881367712),(111,116558635663509),(112,1035923583082487973),(113,38884584145387648516306501530464722948),(115,4685725226541284319257),(116,970568566919503684163866918930),(117,71939757254708009060720814),(118,100067035119783),(119,127007083274393),(120,69823066997088299727077529),(123,4665414776940846151524561719869444),(124,8486376073401455673506),(125,1040432681274597535),(126,7859213794290313207903),(128,4464494904794943995929),(129,7181082665),(130,14295777428),(131,4685954926615491706933),(132,29319845736422676151812127),(133,69825901027375),(134,69825901027369),(135,8634031092433759412376),(136,8523702346),(137,25692699185069677875503124),(138,25692736168624868965974020),(139,1769956437951479812),(140,131407411994782),(141,8523702362),(142,7822239241351279149147),(143,129206240960602),(144,55012766304949131343994938),(145,1058472920320909481),(146,463044587459113746883593314357),(147,1783467236833591300),(148,110512261292185),(149,6577102893),(150,873801142919995547),(151,102814874558554),(152,855784546461073467),(153,102815008776282),(154,873801142919979098),(155,900818891721932885),(156,8560329682882506670243),(157,14499586727437553278980),(159,220457316237342),(160,1053959424283459674),(161,224855362748446),(162,69825498406943),(163,274750365541539848),(164,213860246470686),(166,46734747664413),(168,69825901379663),(169,127007150604483),(170,117106511978558),(171,15772115034),(172,69823288074221679716786206),(174,13624139883),(175,8486186887577053110327),(176,217708537167902),(178,215509513912350),(180,10805797016),(181,927842140700410008),(182,117111008960669),(183,1053968765165699166),(184,855786744007835738),(185,122059347935322),(186,69823657279386209679065238),(187,1040432681274646678),(188,14899822682),(189,71031808331246692845215838),(190,6641512479656006869077),(192,1053968765165510747),(194,64079931448095723020025886),(195,8560329705974935371934),(196,8671010163268890681434),(197,3468402267055121195059),(198,104465887043760),(199,1058467971310239834),(200,1751936541212688388),(202,53332421550100),(203,129206911934613),(204,10846928737761728200743),(205,98833486134092176031891460),(207,127005875314841),(209,810740302104961081),(210,15704260676),(211,69825901371471),(213,11275640994),(217,7869763114865550529410070061744152),(218,7181017129),(221,128653061906456),(223,7859231810341714550933),(225,94569275629730),(226,382838957366747161),(229,1040456322788163765),(230,1058448727306608730),(231,69825900961833),(234,1053961074356207706),(235,6912663599),(236,255041340644354412772000497668),(238,314460346836157933512206548996),(239,8671010159969147633827),(240,972894630990594205),(242,100617260753065),(243,56630956286002),(245,905332938790838430),(246,1071983718196175011),(248,3959857193),(249,1765480878152605755),(250,65289853477491717222629525),(251,1967604204936641326884544569311236),(252,8633886957998994792469),(255,70729982709215706161021077),(257,100617462063273),(258,127007083389097),(261,999916228687855706),(262,837768496938434617),(263,6912909385),(264,481935193612419125),(265,8486322028004822892568),(266,12215287813),(268,16118613646843081443872544701680943108),(272,129208120107174),(274,116560783286356),(275,1071985919434236070),(276,1058450378587521197),(277,216060678782980),(278,130857387450534),(279,14499577742232557813764),(280,3947986068532053114884),(282,100616656674969),(283,14647129172424037654532),(284,1769961388371099652),(287,1787979085415464964),(288,1035927978376937531),(289,104466155454637),(291,255041340828965974745089818628),(292,245137820477780444346988068868),(293,544964694386090003),(295,100617462005913),(296,53332421484584),(297,126455917600820),(298,1040448625400700980),(299,1040453574210314393),(302,8523595823),(303,571987942693027871),(304,1765453939111059511),(306,436899197002948633),(307,1053944579467051061),(308,102816284008602),(310,25692219515670119061856277),(311,104466155479083),(312,382846105064742937),(313,22971398560786952654913540),(314,56523849679884639682650194),(315,1053958874460504118),(316,7181344841),(317,1053942380443795510),(319,13020651699),(320,13020602547),(324,544968543952085028),(325,21103583761460774965706242375823900676),(327,118780762243312399184994308),(328,14966579290),(329,5503410211),(330,8523309103),(334,1769959736888934404),(336,14899429466),(337,2576101250941131395784070798860322),(338,2877975834164675854366),(339,105180088486705591644397576),(340,1058453127299514548),(342,1058473471284519080),(343,6107603021),(344,571989592027619366),(346,782403796642101687876063559699),(348,265743168031735830),(350,1035930180957569126),(354,1040448624059105429),(356,50033483751453),(358,110514207645849),(359,1058470170266607778),(361,14315015712157244555268),(362,38386973855480580177051694),(364,8781690619464139595927),(365,8633918497491447013466),(366,7181443151),(368,436895898602283033),(369,819724959223627835),(370,14315155336392224448516),(371,7969952763191696465961),(373,1053941277374767156),(376,7859123708555547811881),(377,1486257703202013262),(381,100617059377312),(382,1058464672977010871),(388,1058445430181142681),(393,1769984479726354510),(394,8523726927),(395,569507430837467262503640006660),(396,314467902696358037483384094724),(398,8523571279),(399,8523669583),(401,8634031091883868938324),(402,947893296515416112030000386785500838024675332),(403,1053958873588072532),(405,245137820477780447095767138308),(407,8633913996094399832116),(409,111059198214239),(412,8486457139294192525396),(415,954865387798429759),(416,15772328089),(420,70730646769477211655061602),(421,13825990839),(426,1925276),(437,959377234367799423),(439,70728359238069996310945845),(441,1040435979809603753),(442,7382851626),(443,128657089167486),(445,7382343721),(447,116561655349317),(448,23576045938032805247467550),(453,11953868503918762827842),(459,1044962119291134120),(461,1468216364308684866),(462,1468229558850879559),(463,1468229558850871362),(467,117110270763161),(470,69823804943418487947124798),(477,855785096082579608),(481,8523276335),(486,544964695325745172),(488,100617461932185),(493,3320792278522405650501),(500,128656686538946),(506,110513200767071),(511,15705137324),(512,1035927976363647030),(517,12282405012),(519,8486403049913471115334),(528,127008827957397),(536,572010485097390135),(538,819750800968704165),(547,100065961246871),(552,14295834820),(553,382851601817575460),(586,382836758209134611),(595,128658296528990),(612,8523413698176286384255),(613,46734143496233),(615,15772082339),(633,1076487319434092694),(634,46733002711075),(635,129208119894194),(637,53881774465043),(660,58829241180201),(663,572023676820955167),(666,5704933449),(676,100617059377302),(691,436895898602479645),(710,12550856857),(711,102816686710948),(715,6174711876),(717,3219739),(722,3219787),(724,3219805),(725,69825498374175),(730,1058448727709048926),(745,3252551),(748,46734143561753),(752,436900846605934617),(753,13624500380),(760,306275564543836180),(762,15168192699),(764,873802793664045225),(766,12550856858),(767,16040058942),(773,14295867593),(780,1044962122311188519),(784,7010605021207184343207),(789,128657089167456),(790,878300893853974677),(792,837761893560393765),(794,1022421581300048022),(796,843844),(797,102266796671027),(798,58829375496247),(802,71939757146614470708412578),(810,8781690634859047092390),(812,69825901371483),(824,15772065955),(825,270246767524782099),(832,819742003801809045),(834,1053952271081709638),(835,855784546461098137),(836,15704383584),(837,117111478722713),(841,873797844519256190),(842,1053958869560975444),(843,7821878900598222798888),(845,97318457376933),(847,4464440851153048338457),(865,102816485245081),(934,116561655103557),(935,127008492921033),(936,69826370822199),(937,104466155479194),(939,1040435979809628329),(941,499930348655099951),(946,876612),(947,15772475570),(952,382836208453361689),(957,127007888842902),(960,3252519),(962,1884165),(963,8523669566),(964,53332018798600),(965,1040432131384615062),(970,69825498669118),(974,8523669542),(975,1035927981128663110),(983,8523669574),(987,8523669598),(989,104465886920857),(996,50583239729188),(997,124259109716151),(1005,7859195713916340969522),(1007,7181344845),(1009,102816485245076),(1013,128658297053311),(1016,7382769737),(1017,8523702334),(1018,876580),(1019,8523702366),(1023,50583239802953),(1025,53881573138485),(1028,15503630499),(1029,4563836969),(1031,495452590436704297),(1033,3136198723250170396697),(1036,117110136520857),(1038,12282405028),(1040,58830784749609),(1041,15704506436),(1042,69825297080375),(1047,6912884786),(1049,7181082669),(1051,128654940954676),(1052,12818833518),(1053,50583239729172),(1054,837768498012176421),(1059,15168135351),(1060,270248416993779748),(1061,102266662355064),(1063,15705358435),(1065,15705358501),(1072,954865387664900180),(1073,7382818854),(1075,680004),(1078,14497136735),(1079,104466155479210),(1081,129205368479907),(1082,69826371133531),(1083,1071984270166999111),(1084,572015983461146715),(1085,102266662355070),(1091,1450094),(1094,252230719546728493),(1101,128658296529007),(1104,1053944579600932958),(1108,128654941421664),(1112,819747501359702073),(1115,1035930181091450974),(1117,279255616248537126),(1121,6577102889),(1123,126458065084500),(1125,53332018872397),(1131,7181320242),(1132,1053952276450418746),(1135,69826169806939),(1136,571989592027619350),(1137,106663500767381),(1138,954873084648144954),(1148,58829979541554),(1149,122060287697049),(1150,122060086370457),(1152,1053944579467051114),(1153,53332421550153),(1155,436899197338689561),(1156,8523620431),(1158,69825901060151),(1161,8523251547150365376687),(1163,126452360929376),(1164,69826169495607),(1165,117110539198617),(1166,14966317163),(1167,7382769741),(1169,360328106927792153),(1171,954862088324022309),(1172,382838407678042141),(1175,46734747705364),(1181,1035926878865449012),(1182,15704457315),(1183,128654940602420),(1184,128658297315455),(1185,109959216537669),(1186,128651384258671),(1188,127007083389081),(1189,128658296528958),(1191,6899897488981701050441),(1192,3505160627971728752671),(1193,128654940856372),(1202,104465887043750),(1204,436899746759024669),(1205,1035944471051493460)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2170241 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x151417985a5017d 0x49441b86e10da6 0x1c406b849f0242 0x54016830f044a) (w 0x2443784071802e 0x213c07b875101c6 0xfc450849b1136 0xcbc24b849b0646)) (q (w 0xb403888a100fa 0xb60268015042a 0x125c0ba87870e59 0x1a040ab85610936) (w 0x1d4c1348331068e 0x43c16081bd01be 0xc1400a82990b1e 0xcfc2b0403f805a))) (q (q (w 0x13401f817a80e3 0x1d44057872c8123 0x126c37786ff121a 0x1c642508184815f) (w 0x1bfc486872c817f 0xb840ec40e38dde 0x75c4318055048e 0x1b9c35587010a56)) (q (w 0xcdc02241258f0a 0x243415888e1051a 0x218c0cc806e808b 0x1bc429584c102b7) (w 0x1e042ce804502c7 0x49414a8161027e 0x127c2508785017e 0x24340af40bf81c6)))) (q (q (q (w 0xa540b0878102c6 0x127c05f8339024a 0x6c3c280e30942 0x2bc01683b503f6) (w 0x13401f8091002a 0x7cc18986f2809b 0x226c4a581250ea2 0x228424f84a10936)) (q (w 0x1f401683230036 0x56026803f002a 0x141406080190be9 0xb602e801500f2) (w 0xfe2da835500a2 0x92c026c22b1185 0x1b1435789270092 0x48408e86eb0db2))) (q (q (w 0x342028c8b10002 0xa643a9822901be 0x1584198805100f3 0x5401f830f0b6a) (w 0x1b743b886c8807f 0x14637787190d66 0x188413183bb00c9 0x4cc0c780ca80cb)) (q (w 0x195429f8119001e 0x22403a887300ca 0x55a032c8b109a2 0x154426f403f807e) (w 0x30c048c1b7079a 0x1b4c35486bf015f 0x12fc46140bf8dd6 0x126c36e86c9005a))))) (q (q (q (q (w 0xfc00a805d015a 0x1c6c463880e805b 0x1b14142806512d6 0x14424d830d0db2) (w 0x32e01f8015005a 0xa1414580650d95 0xc3445880010d7a 0xb402884a10936)) (q (w 0xa82068c03f002a 0x1dc418b80cf088e 0x424b83c301a2 0x14424d849f1162) (w 0x32c01f8015005a 0x194229821281a3 0x1a9c3528285036e 0x126c18688b101a2))) (q (q (w 0xfc00a802d00a2 0x5401680bf0196 0x196439807880a3 0x11dc1c1839d06d1) (w 0x154411b802f129e 0xcc43c3872d0112 0x10e40b085d300ca 0x128c37787190786)) (q (w 0x1440ab849b094a 0x22c401f802d0002 0x4ec461402d802a 0xa140dd86cd079a) (w 0xbac43a87f70092 0xbc4370402f8936 0x46c03681710d9a 0x5541988021005e)))) (q (q (q (w 0x5401688b11152 0xfe083836e805f 0x14340da81ad0545 0x254c1e1850b09be) (w 0x20dc370893f0d7a 0xbc19380d7007e 0xb4454830f1162 0x54016827b002a)) (q (w 0x126c3f883da805f 0x149408887651212 0xfe36486cd0fee 0x1fd40da81ad00ed) (w 0x213c1a440518e5e 0x1fdc16280799136 0x126c2f181788113 0xb0c06d8089092e))) (q (q (w 0x554198886f012e 0xc3c222803f00a2 0x540178299005a 0xcc4137837480a3) (w 0x9d2044c7f30a4a 0xb0a05fc439090a 0x1b440481ff0356 0x22403c80cb8532)) (q (w 0xbc016801500a2 0xf0c0268164805b 0x18c4073824b1212 0x1b5437386c10d56) (w 0x18ec00f86ff0c2e 0x8b4167402f9162 0x13440e385211012 0x1bfc07182b10ea2)))))) (q (q (q (q (q (w 0x156401a8504809b 0x14645b84d1055a 0xd540bc811f02d9 0x14602884970936) (w 0x22c4016802f009a 0x1414156404d802a 0x71c29082270113 0x1bfc07182b10ea2)) (q (w 0x1242cd809c81a3 0x20204ec4850b56 0xebc2828153078e 0x15641408397023e) (w 0x27445b808189a2 0xa72038c071104a 0x1b2c0e480e50472 0xcdc3a8800302ca))) (q (q (w 0x243415888e1051a 0x2040c28125052a 0x1c424d84a1093e 0x13445880d10002) (w 0x600a802d005e 0x540168051005d 0x1a026c0010dde 0x62c22580b7014e)) (q (w 0x10e424281950526 0x1e2b082410102 0x15411c82e103b9 0x1e1c3ce8005123e) (w 0x204378852b0982 0x1afc30980070936 0x5842e981650d52 0x1bac4848145052a)))) (q (q (q (w 0x437386ef009a 0x600a802d005e 0x1e419b815502b1 0x50c2ef82f30e06) (w 0x128424d89090786 0x54458807d1142 0x7ca002c02d0002 0x1b9c3f982f30b4a)) (q (w 0x242424d80050de6 0xb400088a100fa 0xb4c24582a68003 0x1d3402187ff029a) (w 0x16a411c85710e1a 0x245c055814901de 0x189c0fd80ff0a62 0xb2421c8324800b))) (q (q (w 0xa141e184a3055e 0x142ae81570a5e 0x13d429783c30c4e 0x436e8341044a) (w 0x1e14c8308800b 0x272002c001000a 0xd0411240158936 0xc3c0008005002a)) (q (w 0x3bc374400582ae 0x1bbc20087950126 0x55c000830b000a 0x140038016800b) (w 0xedc0d940058002 0x16c103854d1016 0x52c2dd832d0476 0x6dc1e681490512))))) (q (q (q (q (w 0x1e1e182850a5e 0x1b7400385310629 0x3fc37786c901aa 0x1c36c402d861e) (w 0xc7400a83410d8a 0x8aa017c30f01fe 0x8e42b38555056a 0xd52026c28509ea)) (q (w 0xb40178055839a 0xb52017c001000a 0x9741a086eb090a 0x1eda038c49b0f2a) (w 0x152012c52b004a 0xb406a802f00e2 0xb6002830f0002 0x1401680d5002d))) (q (q (w 0x64c03b40058002 0x1b7441983750fea 0x1c42016c72f0d12 0x1e543fb809301de) (w 0xb418581810936 0xe3c13f8242805f 0x1c4423884550026 0xcc4049806d02e2)) (q (w 0x4e18581550236 0x177c02682f30dc1 0x5240a181650b76 0x8448483c30b56) (w 0xbc009822500ab 0x1b4a038c30f005a 0x89403886f3020e 0x5c016802f0026)))) (q (q (q (w 0x4e002830f0002 0xbe26f854f125d 0x89405987f50e22 0x1b0c48d82c10352) (w 0xc2c00980310532 0x1bca009c0050002 0xbac18e8103000e 0x24240034071802e)) (q (w 0x1c408d86f30dc2 0x5c1878445007e 0x5410886f2800f 0x9ea038c01705d6) (w 0x1c193807100aa 0x1e18780171152 0x1fd4388802f0e39 0xb040d480b3005f))) (q (q (w 0xc1c14c86c31236 0x3fc00980070062 0x95a002c0050002 0xd04000400788da) (w 0xcdc00187508027 0xe37786ff04be 0x1e544128015067d 0x13437d40158936)) (q (w 0x166c3c080450daa 0x5240b281610b76 0x8448483c304be 0x4c00a81fb009b) (w 0x407f863b0006 0x1a202ac005002e 0x159c038c5550656 0xa2422984951196))))))) (q (q (q (q (q (q (w 0x20f443086c10daa 0x840018055003e 0x3fc00280170c76 0x212202ac0130002) (w 0x13d410c83290372 0x24a414a81451212 0x15437386d30dd6 0x18ec01080030026)) (q (w 0x407f8005002e 0x15623681d48027 0x1b9c03bc9290461 0x99c0fd804d0de6) (w 0x126c02a8323065e 0x8400180131142 0x407f80170c76 0xa340014013800a))) (q (q (w 0x38a001c6ef0dfe 0xc17686c90036 0x4c00280ff0dde 0x1fc02840038002) (w 0x1bec3c486f8809b 0x1e04022804300a3 0x5240b0859b0ae2 0x24242d583c302ca)) (q (w 0x1140fd80d4808b 0x5601880ff002a 0x10c265822f0b2d 0x5940a483c10ae2) (w 0xa540a28387085e 0x184c37386eb0dd2 0x3fc0268909002a 0x40098031000a)))) (q (q (q (w 0x14141cb40158006 0x2064060807f008b 0xce43c4870e809b 0x1e400d808880f3) (w 0x15c40218051121a 0xbb42d583c30292 0x134484801501fe 0x1400980010062)) (q (w 0x8bc3e440518006 0x15c402184cb0402 0x10bc0b281490782 0x1ba414a8145070e) (w 0x14430986e70dd6 0xc00a804d1212 0x4c018800501fe 0x126c02a40038002))) (q (q (w 0x4002807d1142 0xd7402c40158006 0xe641cf880908d2 0x24342e986850e6a) (w 0x125c46c81611232 0x228419185ab0786 0x5431582771212 0x400980310006)) (q (w 0xe3c0964001800a 0x27c1aa845b0182 0xe2fe834310e6 0x16397868906e9) (w 0x741ad889b110d 0xbaa009c34305fe 0x135426981351186 0xfc2fe8847097e))))) (q (q (q (q (w 0x226c06c4015888a 0xa7c190821f002a 0x5a400980010686 0x42fe80b90006) (w 0xcec03383808027 0x13043c3879d02a2 0x2c3964015852a 0x1b7400f81f1002a)) (q (w 0x4c00082c70dfe 0x10e25082a4807f 0x1c043ce87b704b2 0x13648482c70016) (w 0x17e404a81e10095 0x304028c2ff08d6 0x55419880010016 0x186434f4055807e))) (q (q (w 0x16636086f90a0a 0x1d3c3bd82d70991 0x1d9c3e583af00b2 0x1eda02cc00109a2) (w 0x16415e81cf0086 0x7c41e86c10d56 0xb1c0aa890900aa 0xfe01f80130002)) (q (w 0xe94035804b05f9 0x11ac267834b011e 0x1fca021c0c100a2 0x29c1f7803d0622) (w 0x33417a81a50a8a 0x1a2437f86dd000a 0x16313872f0d66 0x8b429088750415)))) (q (q (q (w 0xdcc2fc85570992 0x8140bb81550662 0x1400081e905fe 0x82a01ec013007e) (w 0x12e44d88751282 0x4025836b00a1 0xf4009803f000a 0xf641e87f4800b)) (q (w 0xfc0028901003e 0x2e400140058026 0x59c1c040038bfa 0x218c3db815104b2) (w 0x1cb448b84c10f0e 0xbd427a81370056 0xb1c35986dd0e32 0x2fc112401383f6))) (q (q (w 0x1c3a01fc29f02ae 0x24ec4b586b50bb2 0x12e005855d0f6e 0x1563d7840f0e35) (w 0xe64239886d0095 0xbfc009800b00aa 0x13d411c81128097 0x7cc35a82870186)) (q (w 0x1edc49d896b009a 0x2424005855d0ac2 0x16607b86fa809b 0x7da00ac0150e35) (w 0x24a406181010652 0x94c0ad4067850e 0x1ad2035c93b0dbe 0x1ac143828b00ce)))))) (q (q (q (q (q (w 0xa540b08781002a 0xb1c02684a100b2 0xed4005878503f6 0x4c484803f0096) (w 0x56000800505fe 0x13635782f50db1 0xa1c35a84c100dd 0x1e04026806b05ea)) (q (w 0x83414a814502c2 0x7ec1638909002a 0x12c1da800b0f0a 0x1417f8013007e) (w 0x2bc36440138002 0x5635986dd0e32 0x1aac36a80611025 0x68c41e88610d82))) (q (q (w 0x12e0978354807f 0x27c02580bf0045 0x5401f85fd053e 0x140008013003e) (w 0xb417a80768027 0x1cbc35986dd0e32 0x41c36a40158c4e 0x8e10687030d2e)) (q (w 0x1c7434a887505e5 0x1b8417582f2805b 0x19c11886b680c3 0x1694010802d1252) (w 0x514484829502ca 0x1adc17282f28043 0x8402682f50c0e 0x5940a485a500c2)))) (q (q (q (w 0x24240118295028a 0x7ec16384e5003a 0x37404a8232803b 0xa7c0b4832105f6) (w 0x8e17f83430bfa 0x7cc01085a500c1 0x252c484878500b2 0x5400e8023094e)) (q (w 0x8600280130002 0x18417982f50d6d 0x8410681f30b4a 0x60401189091296) (w 0x4c00a8001003a 0x2443664015800a 0x760d1810703f2 0x7441b83750dc1))) (q (q (w 0xa7c1938321043e 0x5400f803f0686 0x1600280010026 0x1eea009c04b0bf9) (w 0x1e742af81c70662 0x7c0cf872d122e 0x14000858d0dfe 0x761a08004802b)) (q (w 0x185c0cf80250e01 0x21dc47240218df6 0x1eea012c9490a0a 0x21d41a5829109e6) (w 0x94290853d0232 0x1eda012c4d101ea 0x84012870101ee 0x163430b86d50df6))))) (q (q (q (q (w 0x740008005002a 0x47c16680b08043 0x17e431a864501d6 0x157419885210d0e) (w 0x8d418087b70ac2 0x152012c0f50a92 0x23ec234846f0732 0x9438d402d81ea)) (q (w 0x67c01684970f6e 0x4a42a4804e804b 0x7a01fc0f5059a 0x163400e8021004a) (w 0x760028001002a 0x86002858d0001 0x1fc437c83f50ab9 0x140cf889b0042))) (q (q (w 0x8600a801d0002 0x842c6803d1201 0x8600e80050002 0x21d400788fd0059) (w 0x67c44d80f50a92 0x140008021003e 0xc82002c015003a 0x20e42fc40158686)) (q (w 0x7614b855909ae 0x8600582f9122e 0x654012c00f0541 0x794023896b01be) (w 0x2cc17c8297003a 0x102c40e81bd0016 0x7600080050042 0x8604b81df0355)))) (q (q (q (w 0xd2c0b589130d35 0xb617c82970042 0x30430581bf008d 0x29201ec81d0816) (w 0xf4019c0330ce2 0x7401682f9052e 0x760008005103a 0x86010834b01e1)) (q (w 0x11e02b80e1049d 0x7400083d106a9 0xeb4471401d800a 0x1ec0f483310842) (w 0x1c0a025c7570f16 0x214c40e404d8fea 0x102c40e81bd0096 0x12e00e8001000a))) (q (q (w 0x125c23481550149 0xbe43fa85610e5e 0xcc400e82970352 0x12c0e18245031a) (w 0x13e0008005103a 0x70c122816b0762 0x40258005103a 0xcc42ff82d880ab)) (q (w 0x259416f850503d6 0x1540f7813901f6 0x1414b804b05f2 0xeac02740558002) (w 0x70c07c824502d6 0x15400282f9103a 0x4c2027c0010096 0x1fac026804f033a)))))))) (q (q (q (q (q (q (q (w 0xa5c04b801500aa 0x20740d4801d0096 0x1a6a00ac001000a 0x2524023404b84c6) (w 0x102c059802f0012 0xe9c00e881d0352 0x60028001002a 0x9ca002c00b0085)) (q (w 0x1fc42a6875b111a 0x99400ac42f050a 0x94431b8715085e 0xbe0918028803b) (w 0x439981fb003a 0x6426885f4803b 0x1ce2021c5050182 0x10c235807505ce))) (q (q (w 0x1c8400e86d110f6 0x5c37b8733120e 0x7600086bb0dca 0xaa4054853f03d9) (w 0xd54007845d0ab2 0x30406384d10416 0x74017800f82ae 0x9c438a402f8002)) (q (w 0x61a026c72106fe 0x28427f83a90522 0x134014804f89a2 0x435d86e5005e) (w 0x2b4390402f803a 0xbc368887b0ee2 0x1b9437b86bb003a 0xa3c39c401d8002)))) (q (q (q (w 0x3fc31b80ef01d2 0x1c5405e8109006e 0x240c21c8195090a 0x5c39983410e42) (w 0x437286f7050a 0xabc24a8068805f 0x52c1a087211206 0x7c0db83cd0566)) (q (w 0x1ccc31b802f0da2 0x1b9437b8285002e 0xcaa017c0ff0002 0x15629a85551196) (w 0x1c5402bc0ef0051 0x55c383892900aa 0xa1400b87330c6e 0x1c8401786e50dee))) (q (q (w 0xbe000801d0682 0x125422980c500e1 0x6dc1e680bb0566 0x1c8401786d1003e) (w 0x18dc00e80ff0682 0x1b9437b8285002e 0x10bc1c5401d8002 0x64409385c704ca)) (q (w 0x94446b8441047e 0x105c1f4401f91f2 0x2e431682a1001a 0x111400f845b00da) (w 0x1bdc14287330c6e 0x208c1bc88330206 0x7439e87f50362 0x3600086bb0dca))))) (q (q (q (q (w 0x159c0a382390135 0x1c8413c81c50462 0x1ccc31b86bb001a 0x6c408180170dee) (w 0x1b9400e873d0fea 0x53c4b4400d8002 0x1c542178385002a 0x18dc22a87db08e2)) (q (w 0x1ccc1bc8103050a 0x15c1bb40158e7a 0x40c368800d002a 0x5c00e873d1046) (w 0x3600086e50dee 0x34001800510f5 0x1b406940158002 0xde401486d108b6))) (q (q (w 0x5439e88230206 0x5600086e5001a 0xbfc026802b0051 0x241c006801310f6) (w 0x1b9435d80150e42 0x1b4200ec0010e66 0xddc0818029040a 0x1b9400a801d0e7a)) (q (w 0xd0400ac00d0002 0x1b440cf8028803b 0x7439e84c31186 0x5400680010dca) (w 0x7e01f8714803b 0x7c107800b0e71 0x74390800d002a 0x163443d401f8002)))) (q (q (q (w 0x400a800d003e 0xdfc01f86d0803f 0x7c39e88230206 0x1b940068015003a) (w 0xec060400d8002 0x7600d8028802b 0x1fd200fc001001a 0x202439e8099004e)) (q (w 0x1cc2a6402b80ba 0x1cf43fa82dd0a52 0xe14015870709ee 0x9941df892306be) (w 0x10bc02083970032 0x139400687150a0a 0x1ccc00f86d105da 0x1cf200cc0010dee))) (q (q (w 0x6412a803509ee 0x66000800d0556 0x1aec34580451031 0x400f800d0032) (w 0xcd4072819a8033 0x22ec15c81e70736 0xc438386bb051a 0x14b4060805d076a)) (q (w 0x20840e8880f0e7a 0x6439c879f0982 0x1b44176800d0c6e 0x6600086f7003e) (w 0xae0208877077d 0x17c40c81a10355 0x1fc4290802a805f 0x1c5428281cb085e)))))) (q (q (q (q (q (w 0xae01486d10e66 0x65c0c480870d25 0x1aec01582550e7a 0xaac00c8029005e) (w 0x66000801f001a 0x2141a284350441 0xdea015c0650fc6 0xa4c084826d00c6)) (q (w 0x13940158707051a 0x2cc24280370da2 0x1aec390843905c2 0x1fd4014873d0dee) (w 0x1aec17080b7004e 0x1c5422580310706 0x10e42428195055e 0xbb400687331206))) (q (q (w 0x1c8437b801f0da2 0x1aea015c0010032 0xddc217892301aa 0x34399837f0e2a) (w 0x400c801f0da2 0xac00f8080805f 0xd6006802f0062 0x9842f089510951)) (q (w 0x13ec11c80270bd2 0x32c383828d0c7a 0xb743ef8383035a 0x1cf441184c30fea) (w 0xbc01886bb006a 0xbb400687330c6e 0x1c8437b801f0da2 0xa401580010032)))) (q (q (q (w 0x8401640198002 0xa400fc2f9052e 0x6a43fa873d003a 0x340008019103a) (w 0x2d40dc82b68003 0xcb2006c22b022e 0x8ac006867300b6 0xd5409e804900a6)) (q (w 0x1cfc3988633061e 0x1c12006c2850002 0xa142aa800d104a 0x439f87310936) (w 0x1240958082801b 0x1cfc3988355027a 0x342a784410002 0x439f87310936))) (q (q (w 0x1ae43718123001e 0xd0400286f5002e 0xde431c40058002 0x1cdc060800d88a2) (w 0x452002c001000a 0x113c49481b9091e 0x1c1427a85f11076 0x13c0ab87131286)) (q (w 0x18cc35c80c3120e 0x3e000871f0e62 0x155446585670491 0x3c077894310ce) (w 0xa1438f87310c66 0x437180010dea 0x322007c017000a 0x1cdc142803902ae))))) (q (q (q (q (w 0x1bd400780010e7e 0x4002871f0dc6 0x663f88712801f 0x2c045401d8a56) (w 0x4398873f001e 0x69c0a283188043 0x9e417843d0876 0xa1c3198021076a)) (q (w 0x1cdc32c80130e0a 0x1cfc002871f0016 0x4371800f0e62 0x2e0868736800b) (w 0xd04021846b00ea 0x3e00086f50d9e 0x3b428c83d508f1 0x1192010c4d1044e))) (q (q (w 0xea4010811901e6 0x12140be871308de 0x55c24d80110872 0x212c007871f0e62) (w 0x2c000873f000a 0x14367873f0dea 0xc425400b8002 0x2c00280010682)) (q (w 0xa7c05f80128007 0x1c7c000873f1096 0x4398800b0006 0x237c3984003800a) (w 0x2e00080058e7e 0x752007c91d0415 0x3c235845703ea 0xc39f873b0016)))) (q (q (q (w 0x1c382400b8002 0x2c3fb8919092e 0x1bd4001873b0e7e 0x21e400740078002) (w 0x1cdc00680010e62 0xc39f873b000e 0x3f43fb40078002 0x142005c0010e62)) (q (w 0x2c102803f0fd6 0x1cfc001873b000e 0x5740b940078002 0x241c48e80cf088e) (w 0x1cfc39880ef0d72 0x232005c0010e3e 0x10ec3fb84f50942 0x42c18f8803087a))) (q (q (w 0x5c37a800b0e6e 0x1fc4389893d0dc6 0x1cec39880070e3e 0x439f8003128a) (w 0x1c1414380268017 0x81401f87370046 0x1c4c37186330016 0x1cc4003871f0fe2)) (q (w 0x439f8003128a 0x1cfa005c01b000f 0x360008737003a 0x1cdc29587510de9) (w 0x92007c73f0e0a 0xa5c20581e501be 0x2432c8157001e 0x1cfc0058737001a))))))) (q (q (q (q (w 0x2e00080070e62 0x2c00d803d0029 0x246437a400b800e 0x43c382873b040a) (w 0x25143f887130012 0xc1400587310e7e 0x5ca006c001000e 0x102c10180df07fe)) (q (w 0x5bc32c8497001e 0x24087800d0e6e 0x1cc418287f10e26 0x2c003873f128a) (w 0x6439840098002 0x6fc047400d8002 0x11ac305840b0406 0x2514004800d0076))) (q (q (w 0x1c000873f0016 0xc081873a800f 0x400386cf0dc6 0xf402380328007) (w 0x1c40e82f9003e 0x2592004c003052e 0x157c198818d0096 0xc40e8009128a)) (q (w 0x2600080070e7e 0xafc16180df0145 0xa6426f81a90d86 0x2c48c87048017) (w 0x2437a80030e7e 0x2e000893d0e76 0x1cfc38f80bf0e61 0x55c00182990002)))) (q (q (q (w 0x354040400f8016 0x243439b4007800e 0x10c439f86f5000e 0x2c39f800f0e0a) (w 0x1cc400486f50006 0x1439d40078002 0xa6416d40058002 0x1cfc292800d0282)) (q (w 0x1c00280010e76 0x2417140058006 0x439f805d0e0a 0x260018007000a) (w 0xccc0cb811f0209 0x1cc439f80090936 0xc00380050002 0x0))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h50 h52 h56 h58 h59 h61 h64 h94 h96 h105 h107 h110 h114 h120 h122 h123 h125 h126 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u128 := (R u126 (R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125) 126)
  have u118 := (R u126 (R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125) 126)
  have u127 := (R u128 (R u126 (R u96 Z3294 96) 126) 128)
  have u124 := (R u128 (R u126 (R u96 Z3303 96) 126) 128)
  have u112 := (R u128 (R u126 (R u96 Z3306 96) 126) 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u54 := (R u118 Z2753 118)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2170241 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z965,(R u7 Z1967 7),Z3900⟩,⟨(R u71 Z312 71),(R Z1212 u120 120),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3986⟩,⟨Z532,(R u96 Z1407 96),(R (R (R Z2694 u114 114) u120 120) u124 124),Z4084⟩,⟨Z752,(R u50 Z1699 50),Z3378,Z752⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1025 u5 5),Z2005,Z3918⟩,⟨(R u1 Z383 1),(R u121 Z1257 121),Z2392,(R Z4013 u127 127)⟩,⟨Z578,(R (R Z1476 u94 94) u125 125),Z2806,(R Z4122 u127 127)⟩,⟨(R u65 Z826 65),(R u107 Z1774 107),Z3470,(R u65 Z826 65)⟩⟩,⟨⟨Z161,(R u70 Z1089 70),(R u57 Z2083 57),Z3944⟩,⟨Z434,(R (R Z1318 u94 94) u122 122),(R u57 (R u50 Z2490 50) 57),Z4034⟩,⟨(R u6 Z638 6),(R Z1555 u32 32),(R (R Z2856 u120 120) u127 127),(R u6 Z638 6)⟩,⟨Z882,(R (R (R Z1825 u44 44) u52 52) u164 164),Z3603,Z882⟩⟩,⟨⟨(R u70 Z272 70),(R u71 Z1139 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R Z3964 u112 112)⟩,⟨Z472,(R Z1373 u123 123),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z4058⟩,⟨(R u7 Z697 7),(R u1 Z1647 1),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z697 7)⟩,⟨Z926,Z1890,Z3696,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z978,(R u7 Z1976 7),Z3904⟩,⟨(R u7 (R u6 Z316 6) 7),(R u57 Z1225 57),Z2333,Z3993⟩,⟨(R (R Z552 u44 44) u140 140),Z1415,Z2713,Z4102⟩,⟨(R u96 Z771 96),(R u50 Z1710 50),Z3385,(R u96 Z771 96)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1039,Z2022,(R Z3924 u112 112)⟩,⟨(R u65 Z402 65),Z1263,(R Z2408 u43 43),Z4017⟩,⟨(R Z601 u5 5),Z1486,(R u56 Z2810 56),(R Z4137 u124 124)⟩,⟨Z845,(R u107 Z1780 107),Z3498,Z845⟩⟩,⟨⟨Z187,(R u118 (R u70 Z1102 70) 118),Z2135,Z3948⟩,⟨Z448,Z1327,(R u57 Z2499 57),(R Z4040 u112 112)⟩,⟨(R u6 Z648 6),(R u96 Z1565 96),(R (R (R u56 (R Z2883 u54 54) 56) u64 64) u184 184),(R u6 Z648 6)⟩,⟨Z900,Z1846,Z3633,Z900⟩⟩,⟨⟨(R u70 Z276 70),(R u71 Z1150 71),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3970⟩,⟨(R Z496 u43 43),Z1378,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4065⟩,⟨(R u71 Z714 71),(R Z1661 u161 161),Z3319,(R u71 Z714 71)⟩,⟨Z933,(R Z1901 u69 69),Z3752,Z933⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z990,(R u71 Z1993 71),Z3908⟩,⟨(R u71 (R u70 Z342 70) 71),(R u57 Z1232 57),Z2342,(R Z3999 u112 112)⟩,⟨Z558,Z1430,(R u118 Z2730 118),Z4108⟩,⟨(R u1 Z795 1),Z1730,Z3413,(R u1 Z795 1)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1051 u69 69),Z2033,Z3930⟩,⟨(R Z417 u105 105),Z1286,Z2437,Z4023⟩,⟨Z618,Z1534,(R u56 Z2814 56),(R (R Z4144 u112 112) u124 124)⟩,⟨(R u50 Z854 50),(R u107 Z1789 107),Z3524,(R u50 Z854 50)⟩⟩,⟨⟨(R u6 Z257 6),(R u7 Z1120 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3952⟩,⟨Z454,(R (R Z1346 u59 59) u155 155),(R u121 Z2525 121),(R Z4047 u127 127)⟩,⟨(R Z656 u142 142),(R u128 (R u96 Z1622 96) 128),(R u57 Z2927 57),(R Z656 u142 142)⟩,⟨Z907,Z1850,Z3644,Z907⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u71 Z1156 71),Z2264,(R Z3978 u127 127)⟩,⟨Z506,Z1389,Z2630,Z4071⟩,⟨(R u71 Z726 71),(R u65 Z1679 65),Z3351,(R u71 Z726 71)⟩,⟨Z942,(R u6 Z1923 6),Z3825,Z942⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1001,(R u71 Z2000 71),Z3912⟩,⟨Z368,(R u121 Z1249 121),Z2384,Z4005⟩,⟨Z566,(R (R Z1453 u61 61) u157 157),(R Z2752 u125 125),(R Z4115 u112 112)⟩,⟨(R u1 Z806 1),Z1746,Z3427,(R u1 Z806 1)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u6 Z1069 6),(R u57 Z2070 57),(R Z3938 u127 127)⟩,⟨Z427,Z1297,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z4029 u124 124)⟩,⟨(R Z628 u69 69),Z1549,Z2824,(R Z4157 u127 127)⟩,⟨(R u50 Z863 50),(R (R (R Z1820 u44 44) u52 52) u164 164),Z3551,(R u50 Z863 50)⟩⟩,⟨⟨(R u6 Z262 6),(R u7 Z1127 7),(R (R Z2167 u105 105) u122 122),Z3958⟩,⟨Z463,Z1365,(R u121 Z2532 121),Z4052⟩,⟨(R (R Z682 u94 94) u110 110),(R u128 (R u96 Z1633 96) 128),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R (R Z682 u94 94) u110 110)⟩,⟨Z919,Z1880,Z3663,Z919⟩⟩,⟨⟨(R u71 Z308 71),(R u56 Z1176 56),(R (R Z2297 u61 61) u173 173),Z3982⟩,⟨(R u107 Z516 107),(R u96 Z1402 96),(R Z2644 u123 123),Z4078⟩,⟨(R u71 Z732 71),Z1693,Z3372,(R u71 Z732 71)⟩,⟨Z950,(R u70 Z1944 70),Z3895,Z950⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z973 u52 52) u148 148),(R u7 Z1968 7),Z3901⟩,⟨(R u71 Z313 71),Z1216,(R (R Z2328 u105 105) u125 125),Z3988⟩,⟨Z538,Z1409,(R (R (R Z2695 u114 114) u120 120) u124 124),Z4085⟩,⟨(R Z760 u32 32),(R u50 Z1701 50),Z3380,(R Z760 u32 32)⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1027 u5 5),Z2011,Z3921⟩,⟨(R Z391 u137 137),(R u121 Z1258 121),Z2396,(R Z4014 u127 127)⟩,⟨Z579,(R (R Z1477 u94 94) u125 125),(R u56 Z2807 56),(R Z4132 u112 112)⟩,⟨(R u65 Z828 65),Z1775,Z3472,(R u65 Z828 65)⟩⟩,⟨⟨Z162,(R u118 (R u70 Z1093 70) 118),(R Z2086 u43 43),Z3945⟩,⟨Z437,(R (R Z1320 u94 94) u122 122),(R u57 (R u50 Z2493 50) 57),Z4036⟩,⟨(R u6 Z641 6),(R u96 Z1561 96),(R (R Z2857 u120 120) u127 127),(R u6 Z641 6)⟩,⟨(R Z894 u114 114),Z1828,Z3610,(R Z894 u114 114)⟩⟩,⟨⟨(R u70 Z273 70),(R u71 Z1142 71),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3967⟩,⟨Z474,(R Z1374 u123 123),(R (R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58) u178 178),(R Z4060 u124 124)⟩,⟨(R u7 Z701 7),(R u1 Z1649 1),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z701 7)⟩,⟨Z928,Z1892,Z3699,Z928⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z984,(R u7 Z1977 7),Z3905⟩,⟨(R u7 (R u6 Z317 6) 7),(R u57 Z1226 57),Z2334,Z3994⟩,⟨(R (R Z553 u44 44) u140 140),(R u96 Z1418 96),(R (R (R Z2721 u54 54) u61 61) u181 181),Z4104⟩,⟨(R u96 Z777 96),Z1715,Z3386,(R u96 Z777 96)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1041,(R u56 Z2023 56),Z3927⟩,⟨(R u65 Z405 65),Z1269,(R u107 Z2419 107),Z4018⟩,⟨(R Z602 u5 5),Z1487,(R u56 Z2811 56),(R Z4139 u127 127)⟩,⟨Z847,(R u107 Z1783 107),Z3501,Z847⟩⟩,⟨⟨Z188,Z1110,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3949⟩,⟨Z450,Z1333,(R u57 Z2502 57),Z4042⟩,⟨(R u6 Z650 6),(R u96 Z1566 96),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R u6 Z650 6)⟩,⟨Z902,Z1847,Z3635,Z902⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1152 71),(R u107 Z2251 107),(R Z3973 u124 124)⟩,⟨(R Z500 u43 43),Z1379,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4066⟩,⟨(R u71 Z717 71),(R u65 Z1670 65),Z3320,(R u71 Z717 71)⟩,⟨Z935,(R Z1902 u69 69),Z3754,Z935⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z998,(R u71 Z1994 71),Z3909⟩,⟨(R u71 (R u70 Z343 70) 71),(R u57 Z1234 57),(R Z2353 u62 62),(R Z4000 u112 112)⟩,⟨Z560,Z1440,(R u118 Z2732 118),(R Z4110 u124 124)⟩,⟨(R u1 Z798 1),(R Z1742 u114 114),Z3422,(R u1 Z798 1)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1053 u69 69),Z2038,(R Z3933 u124 124)⟩,⟨Z421,(R (R Z1291 u58 58) u154 154),Z2439,(R Z4024 u112 112)⟩,⟨Z622,Z1545,(R u56 Z2815 56),(R (R Z4146 u112 112) u127 127)⟩,⟨Z856,Z1795,Z3545,Z856⟩⟩,⟨⟨(R u6 Z258 6),(R u7 Z1122 7),Z2158,Z3955⟩,⟨Z457,(R (R Z1347 u59 59) u155 155),(R u121 Z2528 121),Z4048⟩,⟨(R u70 Z661 70),(R u128 (R u96 Z1623 96) 128),(R u57 Z2928 57),(R u70 Z661 70)⟩,⟨Z911,Z1851,Z3645,Z911⟩⟩,⟨⟨(R u71 Z301 71),Z1158,(R (R Z2275 u112 112) u124 124),Z3979⟩,⟨(R u107 Z507 107),Z1390,Z2639,Z4072⟩,⟨(R u71 Z727 71),(R u65 Z1682 65),Z3352,(R u71 Z727 71)⟩,⟨Z945,(R u70 Z1935 70),Z3854,Z945⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1002,(R u71 Z2002 71),Z3915⟩,⟨(R u1 Z370 1),(R u121 Z1251 121),Z2385,Z4006⟩,⟨Z574,(R (R Z1454 u61 61) u157 157),(R u126 (R u118 Z2787 118) 126),Z4117⟩,⟨(R u1 Z811 1),(R Z1768 u43 43),Z3443,(R u1 Z811 1)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u6 Z1071 6),(R u57 Z2072 57),Z3940⟩,⟨Z428,Z1298,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4031 u127 127)⟩,⟨(R Z632 u69 69),Z1550,Z2832,(R Z4159 u124 124)⟩,⟨Z866,(R (R Z1821 u44 44) u164 164),Z3598,Z866⟩⟩,⟨⟨(R u6 Z263 6),(R u7 Z1129 7),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3961⟩,⟨Z466,(R Z1370 u123 123),(R u50 Z2551 50),Z4054⟩,⟨(R u7 Z691 7),(R u96 (R Z1634 u94 94) 96),Z3231,(R u7 Z691 7)⟩,⟨Z921,Z1883,Z3665,Z921⟩⟩,⟨⟨(R u71 Z309 71),(R Z1184 u32 32),(R (R Z2299 u61 61) u173 173),Z3983⟩,⟨(R u107 Z519 107),Z1403,(R Z2645 u123 123),Z4079⟩,⟨Z739,Z1694,Z3373,Z739⟩,⟨Z951,(R u118 (R u70 Z1947 70) 118),Z3897,Z951⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z975 u52 52) u148 148),(R u7 Z1973 7),Z3902⟩,⟨(R u71 (R Z314 u69 69) 71),(R u57 Z1220 57),Z2330,Z3991⟩,⟨(R (R Z550 u44 44) u140 140),(R u96 Z1412 96),(R (R (R Z2699 u114 114) u120 120) u124 124),(R Z4087 u124 124)⟩,⟨(R Z763 u32 32),(R u50 Z1705 50),Z3382,(R Z763 u32 32)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1032,Z2013,Z3922⟩,⟨(R u65 Z396 65),(R u121 Z1260 121),Z2398,Z4015⟩,⟨Z580,(R (R Z1478 u94 94) u125 125),(R u56 Z2808 56),Z4134⟩,⟨(R u65 Z830 65),(R u107 Z1777 107),Z3489,(R u65 Z830 65)⟩⟩,⟨⟨Z163,(R u70 Z1095 70),Z2117,Z3946⟩,⟨Z440,(R (R Z1321 u94 94) u122 122),(R u57 (R u50 Z2496 50) 57),Z4037⟩,⟨(R u6 Z644 6),(R u96 Z1562 96),(R (R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64) u184 184),(R u6 Z644 6)⟩,⟨(R Z896 u114 114),Z1833,Z3613,(R Z896 u114 114)⟩⟩,⟨⟨(R u70 Z274 70),(R u71 Z1146 71),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3968⟩,⟨Z477,Z1375,Z2594,(R Z4062 u127 127)⟩,⟨(R u7 Z704 7),(R u1 Z1650 1),Z3317,(R u7 Z704 7)⟩,⟨Z929,Z1895,Z3742,Z929⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z986,(R u7 Z1978 7),Z3906⟩,⟨(R u7 (R u6 Z318 6) 7),(R u57 Z1229 57),Z2336,Z3997⟩,⟨Z554,(R Z1425 u124 124),(R (R (R Z2722 u54 54) u61 61) u181 181),(R Z4105 u112 112)⟩,⟨(R Z787 u112 112),Z1720,Z3388,(R Z787 u112 112)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1045,(R u56 Z2025 56),Z3928⟩,⟨(R u65 Z408 65),Z1277,(R u107 Z2421 107),Z4020⟩,⟨Z612,(R (R Z1505 u32 32) u62 62),(R u56 Z2812 56),(R Z4141 u112 112)⟩,⟨(R u50 Z849 50),Z1784,Z3505,(R u50 Z849 50)⟩⟩,⟨⟨Z189,(R u7 Z1116 7),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3950⟩,⟨Z451,(R (R Z1344 u59 59) u155 155),(R u57 Z2503 57),Z4043⟩,⟨(R u6 Z651 6),(R Z1586 u127 127),(R (R (R u56 (R (R Z2885 u52 52) u54 54) 56) u64 64) u184 184),(R u6 Z651 6)⟩,⟨Z903,Z1848,Z3641,Z903⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1153 71),(R u107 Z2253 107),(R Z3974 u124 124)⟩,⟨Z501,Z1384,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4068⟩,⟨(R u71 Z721 71),(R u65 Z1673 65),Z3321,(R u71 Z721 71)⟩,⟨Z937,(R u6 Z1912 6),Z3756,Z937⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z999,(R u71 Z1997 71),Z3910⟩,⟨(R u71 (R u70 Z344 70) 71),(R u57 Z1235 57),(R Z2354 u62 62),Z4003⟩,⟨Z561,(R (R Z1450 u61 61) u157 157),(R u118 Z2733 118),(R Z4112 u127 127)⟩,⟨(R u1 Z800 1),(R Z1744 u114 114),Z3424,(R u1 Z800 1)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u6 Z1063 6),(R (R Z2061 u112 112) u120 120),(R Z3934 u124 124)⟩,⟨Z424,(R (R Z1292 u58 58) u154 154),Z2444,Z4026⟩,⟨Z625,Z1546,Z2817,Z4153⟩,⟨(R u50 Z858 50),Z1799,Z3546,(R u50 Z858 50)⟩⟩,⟨⟨(R u6 Z259 6),(R u7 Z1124 7),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3956⟩,⟨Z459,(R (R Z1348 u59 59) u155 155),(R u121 Z2529 121),Z4049⟩,⟨(R u70 Z664 70),(R u128 (R u96 Z1631 96) 128),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 Z664 70)⟩,⟨Z913,Z1852,Z3651,Z913⟩⟩,⟨⟨(R u71 Z302 71),Z1163,Z2276,Z3980⟩,⟨(R u107 Z510 107),Z1391,(R Z2641 u123 123),(R Z4074 u124 124)⟩,⟨(R u71 Z729 71),(R u65 Z1685 65),Z3353,(R u71 Z729 71)⟩,⟨Z947,(R u70 Z1938 70),Z3866,Z947⟩⟩⟩,⟨⟨⟨Z35,Z1003,(R u71 Z2003 71),Z3916⟩,⟨(R u1 Z373 1),(R u121 Z1252 121),Z2386,(R Z4009 u124 124)⟩,⟨Z575,Z1468,(R u126 (R u118 Z2788 118) 126),Z4118⟩,⟨(R u65 Z821 65),(R Z1771 u43 43),Z3446,(R u65 Z821 65)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u6 Z1074 6),(R u57 Z2074 57),Z3942⟩,⟨Z431,Z1303,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4032⟩,⟨Z633,Z1552,Z2844,(R Z4161 u127 127)⟩,⟨Z873,(R (R (R Z1823 u44 44) u52 52) u164 164),Z3599,Z873⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u7 Z1130 7),(R u107 Z2201 107),Z3962⟩,⟨Z468,(R Z1371 u123 123),(R (R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58) u178 178),(R Z4055 u112 112)⟩,⟨(R u7 Z694 7),Z1640,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 Z694 7)⟩,⟨Z924,Z1886,Z3668,Z924⟩⟩,⟨⟨(R u71 Z310 71),(R u96 Z1194 96),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3984⟩,⟨Z521,Z1404,(R Z2646 u123 123),Z4081⟩,⟨Z743,(R u50 Z1696 50),Z3375,Z743⟩,⟨Z952,(R u118 (R u70 Z1950 70) 118),Z3898,Z952⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z977 u52 52) u148 148),(R u7 Z1974 7),Z3903⟩,⟨Z315,(R u57 Z1223 57),Z2331,Z3992⟩,⟨(R (R Z551 u44 44) u140 140),(R u96 Z1413 96),Z2700,(R Z4089 u127 127)⟩,⟨(R u96 Z768 96),(R u50 Z1707 50),Z3384,(R u96 Z768 96)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1035,(R u56 Z2019 56),(R Z3923 u112 112)⟩,⟨(R u65 Z399 65),(R u121 Z1261 121),(R Z2404 u43 43),Z4016⟩,⟨Z596,(R (R Z1479 u94 94) u125 125),(R u56 Z2809 56),Z4135⟩,⟨(R u65 Z832 65),Z1778,Z3491,(R u65 Z832 65)⟩⟩,⟨⟨Z164,(R u118 (R u70 Z1099 70) 118),Z2126,Z3947⟩,⟨Z443,Z1322,(R u57 (R u50 Z2497 50) 57),Z4039⟩,⟨(R u6 Z647 6),(R u96 Z1563 96),(R (R (R u56 (R (R Z2881 u52 52) u54 54) 56) u64 64) u184 184),(R u6 Z647 6)⟩,⟨Z898,Z1839,Z3632,Z898⟩⟩,⟨⟨(R u70 Z275 70),(R u71 Z1148 71),(R (R u107 Z2221 107) u123 123),Z3969⟩,⟨Z480,Z1377,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4063⟩,⟨(R u7 Z706 7),(R u1 Z1655 1),Z3318,(R u7 Z706 7)⟩,⟨Z931,(R Z1900 u69 69),Z3743,Z931⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z989,(R u71 Z1988 71),Z3907⟩,⟨(R u7 (R u6 Z319 6) 7),(R u57 Z1231 57),Z2340,Z3998⟩,⟨Z555,Z1428,(R u118 Z2729 118),Z4107⟩,⟨Z792,Z1721,Z3390,Z792⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1048,(R u56 Z2028 56),Z3929⟩,⟨(R u65 Z411 65),Z1283,(R (R Z2432 u112 112) u127 127),Z4021⟩,⟨Z616,(R (R Z1507 u32 32) u62 62),(R u56 Z2813 56),(R Z4142 u112 112)⟩,⟨(R u50 Z852 50),(R u107 Z1786 107),Z3519,(R u50 Z852 50)⟩⟩,⟨⟨Z190,(R u7 Z1118 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3951⟩,⟨Z453,(R (R Z1345 u59 59) u155 155),(R u57 Z2505 57),(R Z4045 u124 124)⟩,⟨(R u6 Z653 6),(R u128 (R u96 Z1620 96) 128),(R u57 Z2926 57),(R u6 Z653 6)⟩,⟨Z905,Z1849,Z3642,Z905⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u71 Z1155 71),(R u107 Z2258 107),(R Z3977 u127 127)⟩,⟨(R u107 Z504 107),Z1385,Z2623,(R Z4069 u112 112)⟩,⟨(R u71 Z723 71),(R u65 Z1676 65),Z3328,(R u71 Z723 71)⟩,⟨Z939,(R u6 Z1918 6),Z3823,Z939⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1000,(R u71 Z1999 71),Z3911⟩,⟨(R u71 (R u70 Z345 70) 71),(R u121 Z1246 121),Z2382,Z4004⟩,⟨Z564,(R (R Z1451 u61 61) u157 157),(R u118 Z2736 118),Z4114⟩,⟨(R u1 Z804 1),(R Z1745 u114 114),Z3425,(R u1 Z804 1)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u6 Z1065 6),(R (R Z2063 u112 112) u120 120),(R Z3937 u127 127)⟩,⟨Z425,(R (R Z1293 u58 58) u154 154),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4027⟩,⟨(R Z627 u69 69),Z1547,Z2823,(R Z4155 u124 124)⟩,⟨(R u50 Z860 50),Z1812,Z3550,(R u50 Z860 50)⟩⟩,⟨⟨(R u6 Z261 6),(R u7 Z1126 7),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3957⟩,⟨Z460,Z1362,(R u121 Z2531 121),Z4051⟩,⟨(R u70 Z670 70),(R u128 (R u96 Z1632 96) 128),(R u121 Z2943 121),(R u70 Z670 70)⟩,⟨Z916,(R Z1874 u5 5),Z3661,Z916⟩⟩,⟨⟨(R u71 Z303 71),(R u56 Z1170 56),Z2278,Z3981⟩,⟨(R u107 Z513 107),Z1395,(R Z2642 u123 123),(R Z4076 u127 127)⟩,⟨(R u71 Z730 71),(R Z1687 u105 105),Z3359,(R u71 Z730 71)⟩,⟨Z948,(R u118 (R u70 Z1941 70) 118),Z3868,Z948⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1004,(R u71 Z2004 71),Z3917⟩,⟨(R u1 Z379 1),(R u121 Z1255 121),Z2390,(R Z4010 u124 124)⟩,⟨Z577,Z1471,(R (R u118 (R Z2802 u114 114) 118) u120 120),(R Z4120 u124 124)⟩,⟨(R u65 Z824 65),(R Z1772 u43 43),Z3469,(R u65 Z824 65)⟩⟩,⟨⟨Z141,(R u70 Z1086 70),(R u57 Z2081 57),Z3943⟩,⟨Z433,(R (R Z1317 u94 94) u122 122),Z2488,Z4033⟩,⟨(R u6 Z635 6),Z1553,Z2845,(R (R Z4166 u124 124) u127 127)⟩,⟨Z876,(R (R (R Z1824 u44 44) u52 52) u164 164),Z3602,Z876⟩⟩,⟨⟨(R u70 Z271 70),(R Z1132 u151 151),(R u107 Z2214 107),(R Z3963 u112 112)⟩,⟨Z469,(R Z1372 u123 123),(R (R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58) u178 178),Z4057⟩,⟨(R u7 Z695 7),(R u1 Z1644 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z695 7)⟩,⟨Z925,Z1889,Z3670,Z925⟩⟩,⟨⟨(R u71 Z311 71),(R u96 Z1200 96),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3985⟩,⟨Z527,(R u96 Z1406 96),Z2683,(R Z4082 u112 112)⟩,⟨Z746,Z1698,Z3376,Z746⟩,⟨Z963,(R u7 Z1965 7),Z3899,Z963⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
