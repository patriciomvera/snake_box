import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2474264 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1105925) (lf 286739) (lf 286739)) (lf 10920724719606218129416) (lf 44535120437257) (lf 1144045712428351662)) (node (node (lf 1433759) (lf 12215001142) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 5704933395) (lf 3350935)) (node (node (lf 10330428900450345598996) (lf 14362001480) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12416639129) (lf 696349) (lf 3326251)) (node (lf 14966579355) (lf 105015911309471) (lf 16644907238) (lf 3318163))) (node (node (node (lf 303109) (lf 14362386518) (lf 303109) (lf 303109)) (lf 58827831877675) (lf 129207314800843) (lf 25233924152)) (node (node (lf 1812127763) (lf 16644186232) (lf 1812127763) (lf 1812127763)) (lf 97318323159184) (lf 1761367) (lf 3326221)) (node (node (lf 32437673615379) (lf 128657222615126) (lf 32437673615379) (lf 32437673615379)) (lf 11584834534455804051498) (lf 52232909938767) (lf 3277117)) (node (lf 3422855203) (lf 3825606689) (lf 16040943787) (lf 3424615))) (node (node (node (lf 40134926082057) (lf 1187975) (lf 40134926082057) (lf 40134926082057)) (lf 7315234859) (lf 15906480325) (lf 140754468831420)) (node (node (lf 10537312403) (lf 139648178307096) (lf 10537312403) (lf 10537312403)) (lf 34638441930775) (lf 118761685827734) (lf 3277079)) (node (node (lf 1286173) (lf 138555109113976) (lf 1286173) (lf 1286173)) (lf 4094124061) (lf 778273) (lf 3211591)) (node (lf 11611218085) (lf 1630403) (lf 139104127639757) (lf 3506545))) (node (node (node (lf 1417373) (lf 14630838362) (lf 1417373) (lf 1417373)) (lf 15906218149) (lf 16040714443) (lf 140754603065534)) (node (node (lf 84023517438318590189256710) (lf 119858981978166) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101167352037526) (lf 52232909840411) (lf 3309861)) (node (lf 2214846491) (lf 4228341807) (lf 1892455) (lf 3342675)) (node (lf 127004935774371) (lf 47834058006599) (lf 69826438324327) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 1187973) (lf 1335429) (lf 1335429)) (lf 128104984289445) (lf 1477224663142137864) (lf 202317522370640)) (node (node (lf 1187857) (lf 1187912) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 6107586627) (lf 3514795)) (node (node (lf 84122774184073) (lf 16643981384) (lf 84122774184073) (lf 84122774184073)) (lf 136901614297241) (lf 8389304349) (lf 3359031)) (node (lf 1318945) (lf 140200551833775) (lf 1925227) (lf 3473761))) (node (node (node (lf 1351813) (lf 15436128358) (lf 1351813) (lf 1351813)) (lf 10994736874783114616866) (lf 1679437) (lf 141303956185273)) (node (node (lf 10134659219) (lf 17046839422) (lf 10134659219) (lf 10134659219)) (lf 3959840803) (lf 52232641372183) (lf 3260687)) (node (node (lf 10404368998033204142098) (lf 126458467762266) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834533905444192282) (lf 69825364418591) (lf 3440961)) (node (lf 11208532131) (lf 1441185969645944864) (lf 893035) (lf 3359083))) (node (node (node (lf 684626317392527492) (lf 11275395112) (lf 684626317392527492) (lf 684626317392527492)) (lf 4094009381) (lf 5436465223) (lf 69826438225983)) (node (node (lf 14295474325) (lf 116559507521576) (lf 14295474325) (lf 14295474325)) (lf 30239992635415) (lf 136903762043033) (lf 3473689)) (node (lf 270365) (lf 8389107741) (lf 1925351) (lf 3375433)) (node (lf 56627600613411) (lf 5704818755) (lf 130307833036972) (lf 3424627))) (node (node (node (lf 253969) (lf 15704580202) (lf 253969) (lf 253969)) (lf 3288719399) (lf 8781650092566125297862) (lf 17249059068)) (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 3825655849) (lf 14899962010) (lf 3227943)) (node (lf 2080595991) (lf 4228309023) (lf 196819494158374) (lf 3473749)) (node (lf 100617059360931) (lf 56630687883331) (lf 69826438291535) (lf 3416479)))) (node (node (node (node (lf 1597575) (lf 12214902838) (lf 1597575) (lf 1597575)) (lf 8560118009301034123428) (lf 58829979607107) (lf 202317522141232)) (node (node (lf 663569) (lf 14362484822) (lf 663569) (lf 663569)) (lf 1450033) (lf 5704933445) (lf 3211529)) (node (node (lf 6789122479188201341064) (lf 119860995244116) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 6376087631) (lf 3506487)) (node (lf 2214830105) (lf 1144019321196298398) (lf 13355938164705535279146) (lf 3375461))) (node (node (node (lf 188423) (lf 16644087928) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 663629) (lf 140754200363192)) (node (node (lf 1220629) (lf 10201137176) (lf 1220629) (lf 1220629)) (lf 12416491669) (lf 1540278906820018198) (lf 3522835)) (node (node (lf 120409073885339) (lf 139652607492186) (lf 120409073885339) (lf 120409073885339)) (lf 105015911211163) (lf 140202699612367) (lf 3547567)) (node (lf 1368227) (lf 4765294659) (lf 8389501035) (lf 3539307))) (node (node (node (lf 630801) (lf 12483354682) (lf 630801) (lf 630801)) (lf 11879686315) (lf 6375989323) (lf 1720444884026638398)) (node (node (lf 47830433718291) (lf 128654135607336) (lf 47830433718291) (lf 47830433718291)) (lf 11437260579666835849238) (lf 1117012018962530456) (lf 3195163)) (node (lf 10805813403) (lf 16980091067) (lf 1925283) (lf 3490121)) (node (lf 30239724199971) (lf 97926090784102505085681668) (lf 8523735147) (lf 3252619))) (node (node (node (lf 647215) (lf 16912539772) (lf 647215) (lf 647215)) (lf 4228243499) (lf 663631) (lf 3187075)) (node (node (lf 118209782210711) (lf 117660227125306) (lf 118209782210711) (lf 118209782210711)) (lf 66524279136297) (lf 745557) (lf 3424553)) (node (lf 6375858207) (lf 34638576148527) (lf 15638257831) (lf 3424599)) (node (lf 8486322024707295297670) (lf 98531217821735768159698950) (lf 140203773485263) (lf 3539325)))) (node (node (node (node (lf 873787397950718084) (lf 1089608) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034107016) (lf 120410416455883) (lf 2039929)) (node (node (lf 1712273) (lf 15436226662) (lf 1712273) (lf 1712273)) (lf 3288703017) (lf 14497259716) (lf 3195149)) (node (node (lf 1269787) (lf 138552693194836) (lf 1269787) (lf 1269787)) (lf 34638710399019) (lf 8523604055) (lf 3440955)) (node (lf 88521290481808) (lf 4228325425) (lf 15906726091) (lf 3506533))) (node (node (node (lf 1237127) (lf 17046741118) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 13758980293) (lf 8389500989)) (node (node (lf 10182728842672787832836) (lf 126454038577176) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12349374612) (lf 119311441649815) (lf 3326229)) (node (node (lf 120409073868947) (lf 139653412798566) (lf 120409073868947) (lf 120409073868947)) (lf 103366643761306) (lf 1004422578034032798) (lf 3195205)) (node (lf 3020202019) (lf 13356277955) (lf 893005) (lf 3408241))) (node (node (node (lf 9887797121271134814212) (lf 14228185172) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686309) (lf 14966989007) (lf 141304358887615)) (node (node (lf 47830836371475) (lf 102266795671606) (lf 47830836371475) (lf 47830836371475)) (lf 101717107859607) (lf 6376087635) (lf 3457315)) (node (lf 12684894365) (lf 16980091037) (lf 23891640356) (lf 3244363)) (node (lf 88858040197222780681601030) (lf 954875284410613892) (lf 7449927759) (lf 3449251))) (node (node (node (lf 1695889) (lf 10201735192) (lf 1695889) (lf 1695889)) (lf 7449600047) (lf 14027440272) (lf 3260675)) (node (node (lf 7896026205551422750854) (lf 136351925076026) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8120639513) (lf 6107603021) (lf 3162411)) (node (lf 12819112095) (lf 69823216705567) (lf 15503777959) (lf 3391835)) (node (lf 26940786647049) (lf 963883583311200390) (lf 1144045712696983758) (lf 3441023))))) (node (node (node (node (node (lf 548899) (lf 1089543) (lf 548899) (lf 548899)) (lf 92919941079177) (lf 1477224663142154308) (lf 7449976881)) (node (node (lf 1695903) (lf 12482723857) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 6107619411) (lf 3416479)) (node (node (lf 10330428896601853558792) (lf 14630469704) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 16711622839) (lf 1024077) (lf 3457325)) (node (lf 12819095703) (lf 140200551866551) (lf 15638249640) (lf 3375457))) (node (node (node (lf 565253) (lf 14630469637) (lf 565253) (lf 565253)) (lf 58827831894059) (lf 129207314768067) (lf 25233924152)) (node (node (lf 3422740499) (lf 16912449553) (lf 3422740499) (lf 3422740499)) (lf 3959873587) (lf 52232641470535) (lf 3162383)) (node (node (lf 50031738740763) (lf 136353804124246) (lf 50031738740763) (lf 50031738740763)) (lf 11584834534455804051482) (lf 69825364451415) (lf 3350935)) (node (lf 2886000675) (lf 11806195463340117327904) (lf 15772246187) (lf 3457383))) (node (node (node (lf 79790579942186610048679940) (lf 10200743943) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703013) (lf 1062963875027697860) (lf 17181941948)) (node (node (lf 14295408787) (lf 100066832859176) (lf 14295408787) (lf 14295408787)) (lf 31339772698647) (lf 122060220711062) (lf 3375385)) (node (node (lf 4093878299) (lf 139654620758136) (lf 4093878299) (lf 4093878299)) (lf 8389107771) (lf 6376005665) (lf 3227975)) (node (lf 774711505958748292) (lf 1663171) (lf 139104127639725) (lf 3539313))) (node (node (node (lf 1679517) (lf 15435874311) (lf 1679517) (lf 1679517)) (lf 15906349229) (lf 14966972615) (lf 140754602934462)) (node (node (lf 84023517546408279781031942) (lf 126456051843126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 855785096552431766) (lf 12765570287405265141786) (lf 3326245)) (node (lf 2214846487) (lf 4228341791) (lf 61029808136231) (lf 3375445)) (node (lf 100617059377319) (lf 56630151028807) (lf 61030076833839) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 10201636888) (lf 1597573) (lf 1597573)) (lf 128105521160357) (lf 1663051) (lf 202317522370608)) (node (node (lf 139273) (lf 14227767313) (lf 139273) (lf 139273)) (lf 16040452263) (lf 6107586579) (lf 3547567)) (node (node (lf 119307280507029) (lf 16912449608) (lf 119307280507029) (lf 119307280507029)) (lf 12416524441) (lf 12839492371139302883356) (lf 3408183)) (node (lf 2214846489) (lf 140200551833759) (lf 61030211084331) (lf 3490145))) (node (node (node (lf 1613957) (lf 15704342533) (lf 1613957) (lf 1613957)) (lf 102816082665643) (lf 5167996997) (lf 141303956054201)) (node (node (lf 10403094675) (lf 92369177608216) (lf 10403094675) (lf 10403094675)) (lf 3959840787) (lf 1540282755446358086) (lf 3293455)) (node (node (lf 120407194837147) (lf 128657491050586) (lf 120407194837147) (lf 120407194837147)) (lf 105016045559979) (lf 122610245099727) (lf 3473729)) (node (lf 11476967587) (lf 1441185969377509408) (lf 8389501035) (lf 3391851))) (node (node (node (lf 756683911430455428) (lf 12214255623) (lf 756683911430455428) (lf 756683911430455428)) (lf 7315234853) (lf 6376005711) (lf 210015244632158)) (node (node (lf 7822122132367603810436) (lf 117659019165736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11437260579666835947558) (lf 136903762026649) (lf 3490073)) (node (lf 4093878293) (lf 11658900734477227884572) (lf 1892547) (lf 3408201)) (node (lf 30239724216359) (lf 5167980613) (lf 138554371571884) (lf 3473779))) (node (node (node (lf 385041) (lf 16643981319) (lf 385041) (lf 385041)) (lf 4228259887) (lf 1712209) (lf 17249059064)) (node (node (lf 118209782161559) (lf 139650191573046) (lf 118209782161559) (lf 118209782161559)) (lf 3825655833) (lf 122060489179290) (lf 3309863)) (node (lf 4228112411) (lf 8523341879) (lf 1612349146650951718) (lf 3490133)) (node (lf 127005875298467) (lf 56630687948871) (lf 69826438291503) (lf 3441021)))) (node (node (node (node (lf 1335443) (lf 12482723845) (lf 1335443) (lf 1335443)) (lf 8560081976655523119240) (lf 12175256455500821782594) (lf 202317387923504)) (node (node (lf 1187977) (lf 14630469649) (lf 1187977) (lf 1187977)) (lf 3288719401) (lf 5704818709) (lf 3227913)) (node (node (lf 7969822186296669536392) (lf 126458065109076) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1116994424628641944) (lf 8523604059) (lf 3522871)) (node (lf 270365) (lf 1144019321196232862) (lf 1630362445917274154) (lf 3391845))) (node (node (node (lf 319495) (lf 16912449541) (lf 319495) (lf 319495)) (lf 129205167055019) (lf 630853) (lf 140754200232120)) (node (node (lf 46730922074131) (lf 116558433779736) (lf 46730922074131) (lf 46730922074131)) (lf 12684927125) (lf 1540282755446259734) (lf 3178773)) (node (node (lf 102815008776339) (lf 128658296356966) (lf 102815008776339) (lf 102815008776339)) (lf 104466222637226) (lf 140202699612319) (lf 3391811)) (node (lf 1400995) (lf 5033730115) (lf 7315742797) (lf 3285391))) (node (node (node (lf 368645) (lf 589831) (lf 368645) (lf 368645)) (lf 11611234469) (lf 6375989319) (lf 1720444884026638398)) (node (node (lf 30238650343447) (lf 136350717116456) (lf 30238650343447) (lf 30238650343447)) (lf 11437260579116744491030) (lf 136354006220952) (lf 3244315)) (node (lf 10537361557) (lf 139100906021037) (lf 128658297077922) (lf 3539273)) (node (lf 56628003266595) (lf 117111747289283) (lf 7449960527) (lf 3375481))) (node (node (node (lf 9961593105864873607174) (lf 17046683655) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468971) (lf 5436448841) (lf 3195139)) (node (node (lf 6715326495144419672198) (lf 119859250413626) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279136281) (lf 745549) (lf 3457321)) (node (lf 86441664369572614550798358) (lf 34638576148511) (lf 128108608413863) (lf 3473751)) (node (lf 1384489) (lf 118211393151171) (lf 140203773485231) (lf 3359103)))) (node (node (node (node (lf 1089541) (lf 14227767301) (lf 1089541) (lf 1089541)) (lf 1400875) (lf 120410282221763) (lf 3080313)) (node (node (lf 1204243) (lf 15704342545) (lf 1204243) (lf 1204243)) (lf 401453) (lf 14497259668) (lf 3244301)) (node (node (lf 32437673631771) (lf 139652204838996) (lf 32437673631771) (lf 32437673631771)) (lf 33539064487979) (lf 6376054815) (lf 3506491)) (node (lf 1335331) (lf 4228259873) (lf 15906726059) (lf 3539301))) (node (node (node (lf 1368199) (lf 139271) (lf 1368199) (lf 1368199)) (lf 1053944578930204834) (lf 15906480331) (lf 208915598770236)) (node (node (lf 10182981046450943836164) (lf 128653061865496) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12617810068) (lf 122609976533143) (lf 3162391)) (node (node (lf 837756402579759250) (lf 136355146301546) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466155389082) (lf 1144036915530023070) (lf 3293509)) (node (lf 3020234789) (lf 13624713411) (lf 892973) (lf 3441009))) (node (node (node (lf 1286289) (lf 14362001415) (lf 1286289) (lf 1286289)) (lf 12685025453) (lf 16040730831) (lf 141304358756543)) (node (node (lf 47832446984211) (lf 12214403126) (lf 47832446984211) (lf 47832446984211)) (lf 105015642742935) (lf 6376087627) (lf 3178789)) (node (lf 12684861589) (lf 1135011022429847708) (lf 23891312676) (lf 3342667)) (node (lf 88859811084653856798556166) (lf 1630279) (lf 7449927727) (lf 3473785))) (node (node (node (lf 1302663) (lf 11274616849) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 5839167571) (lf 3293443)) (node (node (lf 1253401) (lf 138550948364346) (lf 1253401) (lf 1253401)) (lf 66524279021593) (lf 6107602973) (lf 3195179)) (node (lf 14966595743) (lf 69823216672815) (lf 131407143297191) (lf 3178845)) (node (lf 10920724719606218145828) (lf 1035941177349128326) (lf 1144045712696983726) (lf 3473791))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1187845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402149) (lf 1477220814650114056) (lf 7449747505)) (node (node (lf 1695919) (lf 12483436602) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 5839151171) (lf 3449251)) (node (node (lf 10330428900450345598984) (lf 15435874376) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101717107875993) (lf 1024029) (lf 3522861)) (node (lf 14966579351) (lf 140200551866543) (lf 136355080093864) (lf 3408225))) (node (node (node (lf 1122437) (lf 14630821978) (lf 1122437) (lf 1122437)) (lf 58827831861283) (lf 981897982156300482) (lf 25233924152)) (node (node (lf 5570224147) (lf 16912621692) (lf 5570224147) (lf 5570224147)) (lf 3691405347) (lf 52232641470487) (lf 3211535)) (node (node (lf 50031738707987) (lf 138552827412566) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455803985946) (lf 52232909938719) (lf 3375425)) (node (lf 3422904355) (lf 1441185969646010416) (lf 1071986469458493610) (lf 3506535))) (node (node (node (lf 79791760533807327459983364) (lf 10201653272) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094042157) (lf 1695823) (lf 16980476092)) (node (node (lf 10537345173) (lf 102265856147496) (lf 10537345173) (lf 10537345173)) (lf 34638307680295) (lf 136903762043093) (lf 3408153)) (node (node (lf 237595) (lf 139654889193596) (lf 237595) (lf 237595)) (lf 68723570860077) (lf 663585) (lf 3293511)) (node (lf 1368103) (lf 1613893) (lf 138554371817676) (lf 3359091))) (node (node (node (lf 1679533) (lf 15436144742) (lf 1679533) (lf 1679533)) (lf 1433647) (lf 16040714439) (lf 140203706269886)) (node (node (lf 100615582834835) (lf 128655075131446) (lf 100615582834835) (lf 100615582834835)) (lf 104465886920854) (lf 122610245001371) (lf 3162407)) (node (lf 4228128799) (lf 8523341883) (lf 196819964190790) (lf 3391829)) (node (lf 127005338443943) (lf 56630687899719) (lf 69826438324303) (lf 3375485)))) (node (node (node (node (lf 1204359) (lf 11275378728) (lf 1204359) (lf 1204359)) (lf 128104447385737) (lf 58829979623499) (lf 1657385143260282928)) (node (node (lf 270353) (lf 14228267092) (lf 270353) (lf 270353)) (lf 16040583343) (lf 102157552558725185994768402) (lf 3383707)) (node (node (lf 119309428007063) (lf 17046683720) (lf 119309428007063) (lf 119309428007063)) (lf 16711622825) (lf 1826911) (lf 3424567)) (node (lf 2214846489) (lf 860289795624386718) (lf 1630363545496281162) (lf 3514795))) (node (node (node (lf 1105927) (lf 15704563818) (lf 1105927) (lf 1105927)) (lf 129204361732267) (lf 7315497035) (lf 136904835801273)) (node (node (lf 10403111059) (lf 100065759117336) (lf 10403111059) (lf 10403111059)) (lf 11289668611578869858322) (lf 12617996332616565440534) (lf 3326223)) (node (node (lf 102814874558611) (lf 136354072559706) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 140202699612375) (lf 3506497)) (node (lf 1351843) (lf 1441184869865881632) (lf 7315742797) (lf 3441003))) (node (node (node (lf 237585) (lf 12214919222) (lf 237585) (lf 237585)) (lf 7315365933) (lf 7449747535) (lf 210015244632126)) (node (node (lf 1237015) (lf 119858042454056) (lf 1237015) (lf 1237015)) (lf 11437260579666835947542) (lf 136354006221012) (lf 3522841)) (node (lf 237589) (lf 12685107373) (lf 1892515) (lf 3424585)) (node (lf 56628003282983) (lf 5704851525) (lf 1957999) (lf 3506547))) (node (node (node (lf 647185) (lf 16644104312) (lf 647185) (lf 647185)) (lf 7449485359) (lf 5436465225) (lf 17249042680)) (node (node (lf 100615985488019) (lf 12482838586) (lf 100615985488019) (lf 100615985488019)) (lf 8120639543) (lf 14698496154) (lf 3375401)) (node (lf 4228112407) (lf 8523341871) (lf 16040927463) (lf 3359063)) (node (lf 127005875364007) (lf 98530627489893313900199942) (lf 110621361574202983892762670) (lf 3473789)))) (node (node (node (node (lf 1597587) (lf 12483338298) (lf 1597587) (lf 1597587)) (lf 8560118005452542083208) (lf 12175328513094859710530) (lf 679987)) (node (node (lf 1319057) (lf 14630920282) (lf 1319057) (lf 1319057)) (lf 401455) (lf 1531270608053633044) (lf 3293449)) (node (node (lf 7969822190145161576584) (lf 128657088397396) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 6376087583) (lf 3178809)) (node (lf 270361) (lf 1144019320927797406) (lf 1630363545428901930) (lf 3424613))) (node (node (node (lf 581639) (lf 16912523388) (lf 581639) (lf 581639)) (lf 129205167022243) (lf 7315497029) (lf 136904768684216)) (node (node (lf 46731190509587) (lf 117657945423896) (lf 46731190509587) (lf 46731190509587)) (lf 12617973924) (lf 122610110881991) (lf 3195157)) (node (node (lf 120407194820755) (lf 136354877866086) (lf 120407194820755) (lf 120407194820755)) (lf 104466222637210) (lf 140202699579599) (lf 3490115)) (node (lf 1351717) (lf 5570601027) (lf 7315742765) (lf 3342703))) (node (node (node (lf 368669) (lf 1105992) (lf 368669) (lf 368669)) (lf 12684992683) (lf 7449731143) (lf 1720444884026638398)) (node (node (lf 47830836387863) (lf 138549740404776) (lf 47830836387863) (lf 47830836387863)) (lf 105015777091751) (lf 136354006204568) (lf 3277083)) (node (lf 12684861595) (lf 139100906021021) (lf 7315431461) (lf 3162443)) (node (lf 56628540137507) (lf 112163408068740) (lf 7449960495) (lf 3408249))) (node (node (node (lf 1302673) (lf 17046757502) (lf 1302673) (lf 1302673)) (lf 4228243495) (lf 663629) (lf 3219847)) (node (node (lf 7895918115861830975622) (lf 126456320278586) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3825541145) (lf 1024091) (lf 3506473)) (node (lf 10805829787) (lf 69823216705591) (lf 16040911047) (lf 3490135)) (node (lf 26940786663461) (lf 127008023044291) (lf 140203773452495) (lf 3383707)))) (node (node (node (node (lf 73733) (lf 14228168788) (lf 73733) (lf 73733)) (lf 32438747504683) (lf 129207314784459) (lf 25233924152)) (node (node (lf 1543675923) (lf 15704662122) (lf 1543675923) (lf 1543675923)) (lf 401449) (lf 118761551593620) (lf 3260685)) (node (node (lf 32437539397651) (lf 119861129461846) (lf 32437539397651) (lf 32437539397651)) (lf 34638576115755) (lf 8523604047) (lf 3522875)) (node (lf 2617548835) (lf 4094107697) (lf 130307900137643) (lf 3359079))) (node (node (node (lf 1630343) (lf 1187847) (lf 1630343) (lf 1630343)) (lf 3288703019) (lf 14027432133) (lf 141304224653501)) (node (node (lf 10268876947) (lf 136349643374616) (lf 10268876947) (lf 10268876947)) (lf 103366442385556) (lf 122060287959238) (lf 3211543)) (node (node (lf 981871590655615122) (lf 138554169589866) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548349) (lf 1144036915261587614) (lf 3342661)) (node (lf 10773096719422698307588) (lf 1614019) (lf 8389501005) (lf 3457393))) (node (node (node (lf 1417361) (lf 14362402902) (lf 1417361) (lf 1417361)) (lf 15906250925) (lf 13893198023) (lf 140203773386943)) (node (node (lf 47832447049751) (lf 116560447045686) (lf 47832447049751) (lf 47832447049751)) (lf 104465954168998) (lf 6376087579) (lf 3195173)) (node (lf 846764701413228692) (lf 1564735) (lf 195720318058532) (lf 3195219)) (node (lf 88859811120685952352403462) (lf 47833655337027) (lf 8523735119) (lf 3506553))) (node (node (node (lf 1433735) (lf 11275477032) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 6107603027) (lf 3318163)) (node (node (lf 13745439023113) (lf 139650460008506) (lf 13745439023113) (lf 13745439023113)) (lf 11511308765289750265880) (lf 696397) (lf 3260715)) (node (lf 10671579287) (lf 69823216672799) (lf 1071984270166769830) (lf 3277149)) (node (lf 10920724715757726105608) (lf 44535120453701) (lf 1076488969238724782) (lf 3506559))))) (node (node (node (node (node (lf 1204357) (lf 1089553) (lf 1204357) (lf 1204357)) (lf 128105521160359) (lf 1477224663142154248) (lf 7315529777)) (node (node (lf 927837191354318982) (lf 589841) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 5839151123) (lf 3482023)) (node (node (lf 10330428900450345582600) (lf 15704342600) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 136901614297257) (lf 8389304397) (lf 3162419)) (node (lf 14966841503) (lf 140200551866527) (lf 16644907176) (lf 3440993))) (node (node (node (lf 1220741) (lf 15435874309) (lf 1220741) (lf 1220741)) (lf 10994520702001000833058) (lf 1053955576194228418) (lf 141303956185305)) (node (node (lf 82814444134824463330082835) (lf 17046683665) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691405331) (lf 47834326425623) (lf 3244303)) (node (node (lf 10404224882845128286226) (lf 139652339056726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584825526706189451290) (lf 69825364418639) (lf 3408193)) (node (lf 10699336765825203077155) (lf 1441185969646010400) (lf 1941613) (lf 3539303))) (node (node (node (lf 79791760605864921497911300) (lf 11274616839) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315267629) (lf 5436465227) (lf 2089087)) (node (node (lf 14295441557) (lf 11274879016) (lf 14295441557) (lf 14295441557)) (lf 34638307680279) (lf 119311441764505) (lf 3424537)) (node (lf 4093911069) (lf 8389107757) (lf 193520355377184) (lf 3342663)) (node (lf 30239321546787) (lf 4899512387) (lf 138554371817644) (lf 3391859))) (node (node (node (lf 918828892453732484) (lf 15704342535) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719403) (lf 16040845519) (lf 141304359002361)) (node (node (lf 118207768879251) (lf 136351656640566) (lf 118207768879251) (lf 118207768879251)) (lf 1515577) (lf 14899962058) (lf 3211559)) (node (lf 6375612447) (lf 4228309039) (lf 196819964190758) (lf 3424597)) (node (lf 127005875314855) (lf 47834057990211) (lf 69826438324271) (lf 3391869)))) (node (node (node (node (lf 1335431) (lf 12214255621) (lf 1335431) (lf 1335431)) (lf 6789194545579406164104) (lf 58829979639883) (lf 1657385143260282928)) (node (node (lf 401425) (lf 14362001425) (lf 401425) (lf 401425)) (lf 8781505959783715651750) (lf 1744981) (lf 3178761)) (node (node (lf 119309428007061) (lf 117661971955796) (lf 119309428007061) (lf 119309428007061)) (lf 16711622809) (lf 6376087639) (lf 3473719)) (node (lf 270367) (lf 1144019321196298414) (lf 1630363545496281130) (lf 3539297))) (node (node (node (lf 73735) (lf 16643981317) (lf 73735) (lf 73735)) (lf 129205167038635) (lf 5436448837) (lf 140754200363224)) (node (node (lf 84672462880915) (lf 102264782405656) (lf 84672462880915) (lf 84672462880915)) (lf 12685090965) (lf 1540282755446358038) (lf 3424531)) (node (node (lf 120407060603027) (lf 138553095848026) (lf 120407060603027) (lf 120407060603027)) (lf 103916399583387) (lf 122610245099679) (lf 3522881)) (node (lf 11476983971) (lf 1597507) (lf 7315742765) (lf 3457387))) (node (node (node (lf 368657) (lf 12482723847) (lf 368657) (lf 368657)) (lf 90673421238059478307651620) (lf 5302214727) (lf 210015244501054)) (node (node (lf 30238247673875) (lf 126455112319016) (lf 30238247673875) (lf 30238247673875)) (lf 11437233557518980268054) (lf 119311374647448) (lf 3162395)) (node (lf 499741) (lf 12685107357) (lf 1925315) (lf 3457353)) (node (lf 56628540153895) (lf 5704884293) (lf 7449960551) (lf 3539315))) (node (node (node (lf 385055) (lf 16912449543) (lf 385055) (lf 385055)) (lf 3154468903) (lf 5436465225) (lf 3162371)) (node (node (lf 118209782145171) (lf 116560715481146) (lf 118209782145171) (lf 118209782145171)) (lf 31339772715033) (lf 122060489179290) (lf 3408169)) (node (lf 6375596055) (lf 8523341855) (lf 15638257863) (lf 3408215)) (node (lf 8486285992611741450374) (lf 98531217785703672605851654) (lf 140203773485287) (lf 3506557)))) (node (node (node (node (lf 1597603) (lf 589829) (lf 1597603) (lf 1597603)) (lf 8560118009301034123400) (lf 12175328519692063703115) (lf 24830951474)) (node (node (lf 1450129) (lf 15435874321) (lf 1450129) (lf 1450129)) (lf 3288703017) (lf 119311307415701) (lf 3178765)) (node (node (lf 7969822190145161560200) (lf 136353669906516) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638710399027) (lf 6376054863) (lf 3391803)) (node (lf 88521290514576) (lf 4228358193) (lf 16040960235) (lf 3457381))) (node (node (node (lf 1122439) (lf 17046683653) (lf 1122439) (lf 1122439)) (lf 837765199746654370) (lf 893005) (lf 2072701)) (node (node (lf 46731190542357) (lf 119856968712216) (lf 46731190542357) (lf 46731190542357)) (lf 12617973908) (lf 122610110881943) (lf 3227925)) (node (node (lf 120409073901723) (lf 138553901154406) (lf 120409073901723) (lf 120409073901723)) (lf 855787295844155546) (lf 140202699579551) (lf 3178821)) (node (lf 2751766563) (lf 11880072519325024026691) (lf 1024109) (lf 3375473))) (node (node (node (lf 630829) (lf 14227767303) (lf 630829) (lf 630829)) (lf 15906218155) (lf 7449862223) (lf 141304358887647)) (node (node (lf 47832447000599) (lf 139649252048936) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091735) (lf 1794139) (lf 3522847)) (node (lf 10805813397) (lf 16980091053) (lf 23891640388) (lf 3195211)) (node (lf 56628540203047) (lf 116561454579844) (lf 8523735143) (lf 3424633))) (node (node (node (lf 1433745) (lf 10200743953) (lf 1433745) (lf 1433745)) (lf 7449468967) (lf 663625) (lf 3227907)) (node (node (lf 7896026205551489900678) (lf 128655343566906) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 8120639529) (lf 745501) (lf 3522857)) (node (lf 10805829783) (lf 69823216705583) (lf 16040911015) (lf 3539287)) (node (lf 31338833174537) (lf 127008023109831) (lf 140203773452463) (lf 3408255)))) (node (node (node (node (lf 172037) (lf 14362001413) (lf 172037) (lf 172037)) (lf 32438613270563) (lf 120410416439491) (lf 25233924152)) (node (node (lf 3422724115) (lf 16643981329) (lf 3422724115) (lf 3422724115)) (lf 97318457409680) (lf 14295793812) (lf 3293453)) (node (node (lf 50031738724379) (lf 126458199326806) (lf 50031738724379) (lf 50031738724379)) (lf 94902964506261946789871642) (lf 8523603999) (lf 3178813)) (node (lf 2885984291) (lf 4094042145) (lf 16040943819) (lf 3408231))) (node (node (node (lf 1122313) (lf 1105937) (lf 1122313) (lf 1122313)) (lf 3020251173) (lf 15906513101) (lf 17181941996)) (node (node (lf 117108257235091) (lf 138548666662936) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 122060287959190) (lf 3227927)) (node (node (lf 981886983952629915) (lf 139653681234026) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094124077) (lf 778321) (lf 3162439)) (node (lf 11342749859) (lf 13624729795) (lf 8389500973) (lf 3482023))) (node (node (node (lf 1679505) (lf 14630469639) (lf 1679505) (lf 1679505)) (lf 12684992677) (lf 14966972619) (lf 140754603065566)) (node (node (lf 84022336846697872777953286) (lf 117659958689846) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 104465954168982) (lf 6107586635) (lf 3227941)) (node (lf 1302559) (lf 4228341815) (lf 195720318058532) (lf 3277139)) (node (lf 100616656707747) (lf 56629748359235) (lf 8523735087) (lf 3539321))) (node (node (node (lf 1695879) (lf 12214255633) (lf 1695879) (lf 1695879)) (lf 12819243183) (lf 5704933443) (lf 3326211)) (node (node (lf 18143619768329) (lf 14227767368) (lf 18143619768329) (lf 18143619768329)) (lf 12416639145) (lf 1024085) (lf 3309867)) (node (lf 12819095707) (lf 105015911309487) (lf 136904835915945) (lf 3342685)) (node (lf 10920724719606218145800) (lf 40136939708425) (lf 1144045712696787118) (lf 3539327))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x230a4a3c2e70569 0xbb4311494985ee 0x252e07584c08c47 0x18743e287f50fa5) (w 0x1a143f5494d8c2e 0x25463528072929f 0x1cc33987e30d49 0x7540eb8953800a)) (q (w 0x255e1ba864c92ab 0x10844acc53109cd 0x170c2e0806692b7 0x257e3ce856492bb) (w 0x258634687d30c35 0x6d42ac49638eda 0x259e3fa870892cb 0x25a631082cb0fa6))) (q (q (w 0x19bc4b5c7e10d2d 0x124b6c00500b2 0x173c2b3496f8cde 0x16433a869892e3) (w 0x2572352c6a50d33 0x1a344af497386aa 0x25d60e782ca92bf 0x1e5a4bbc0d70599)) (q (w 0x4e427449798d0e 0x25f63df87a292f7 0xb2c2b3897f8e1e 0x37406d89549303) (w 0x1e4c3f487d49307 0x261e1e2855a930b 0x1bb24c4c43b0c7d 0x10ec276498b8fea)))) (q (q (q (w 0x10ec12b8066931b 0x1ea63fa87a8931f 0x16c42c649918fca 0x26560da82ba9327) (w 0x89a4cbc5a90b1d 0x131425f499984ce 0x2676061849a9337 0x1e724cfc3cd0ab5)) (q (w 0x1ecc37e49a18fea 0xc0c17046fd8daa 0x26961f584aa9347 0x1012290c4830a42) (w 0x1f443a149a787ca 0x26a63ec87f88e87 0x115c2b249ab8ee2 0x18924d6c3eb0956))) (q (q (w 0x26be3a786870fb6 0x18923a8c6890ea1 0x26ce34689b18fa6 0x1f6a374c7d10dd1) (w 0x26de3a789b58f7e 0x130a4dcc3e30ac9 0x1f643dd49bb8a5a 0x1f4a4dfc7d7137b)) (q (w 0x1fd43f949c19342 0x19344e2c7d31387 0x18d24e3c5d70c4a 0x1fa43b249c9861a) (w 0x1e5c3df87689397 0x1a243b549cd892a 0x273e17f82e08ed7 0x1c224e8c9c50c3d))))) (q (q (q (q (w 0x14bc26149b39366 0x26d64da86f293a7 0x193a4eac50d097d 0x143432749d78a26) (w 0x276e0f382e093b3 0x18ca4c5c98b0fe5 0x131431a49dd898a 0x27863f487e693bf)) (q (w 0xfd426149e38faa 0x279e1e9849893cb 0x27a6295842109dd 0xb7a379c6870de5) (w 0x11ec24a49eb8606 0x1f6c4be856693db 0x8c00f89ec93df 0x1a343db860a93db))) (q (q (w 0xd4419a49f18fe6 0x1a343f9864e93e7 0x27de2ee864a93eb 0x27e625584550c95) (w 0x187c4fdc9c50c9d 0x15624ffc51913fb 0x1f8c3684a018b6e 0x193c22b864c8da3)) (q (w 0x1a143eb861c9407 0x1f643944a058e52 0x1f843674a078fae 0x282634287d68d9f) (w 0x282e38487f50e49 0x1b2a4d4c9a90c99 0x1fa43c94a0d8f1a 0x1022508c74b141f)))) (q (q (q (w 0x284e011801d08ee 0x187a50ac9d10c95 0x1b2c50bc6890fba 0x151c226864a9433) (w 0xc0c3194a1b8a3a 0x287e1448086943b 0x273a510c9c30f05 0x25843f94a2383ce)) (q (w 0x197a513c64d144b 0x28ae29a8a298bea 0xcd2516c5190c9d 0x175c2b34a2f8706) (w 0x28ce1f285689463 0x156a51ac5d70ac9 0x267a51bc0230042 0xa241c94a39939a))) (q (q (w 0x1e4251ec1871477 0x1f643784a3f9386 0x29062f4864a8de3 0xcea37bc68b0ded) (w 0x6540834a438272 0x291e1818634948b 0x11dc524c50d0a8d 0x29361dc83fa9497)) (q (w 0x1022527c74b1425 0x11dc51b8a119422 0x294640b8023003a 0x294e3ce87f50e91) (w 0x1ab252ac4770a8d 0x18ea340c0730d02 0x295e1a186ad8b6e 0x126a52cc3e50ac9)))))) (q (q (q (q (q (w 0x26843c84a5b818e 0x297e14e820094bb 0x27b43b28683149d 0x1db2527c81b102e) (w 0x1f643b8476d8fea 0x29864d584aa8ee3 0x298e1f28519145a 0x1464532c36b0c9d)) (q (w 0x29a62d3860e94cf 0x1f92535c4c90c69 0xc3c3184a6d9386 0x29c6187863294df) (w 0x269a539c36b0c99 0x1d3a4d3c023003a 0x2894327474f8f7e 0x1a0c3ea861a94eb))) (q (q (w 0x29e624a876514ef 0x130253dc9850c35 0x17d40434a7d898e 0x29fe40288010bee) (w 0x2a0649384c51235 0xf62541c1e7042d 0x1d521ecc3bb0872 0xd9432847558fc2)) (q (w 0x2a1653b87e68ca3 0x25ba543c3e50955 0x27342ab496f8ce2 0x9ce13982269513) (w 0xf34545ca7b0aad 0x2a3e1e68556951b 0x1a5c02c4a919112 0x2a562d48a8e9527)))) (q (q (q (w 0x86254bc1950201 0x34c4aa4a99861a 0x20f44028089019e 0x2a761a886429537) (w 0x68415380d312a5 0x201404482cb05a2 0x6542a34a9f907a 0x1e72550c65f0a1a)) (q (w 0x1b6c0de496192c2 0x18fc4524aa38ce2 0x63c1b483aa954b 0x163c2168412954f) (w 0x257c3db442d8b2a 0xf9423b85958c12 0x223426288911553 0x40a555c889079a))) (q (q (w 0x1402383d10166 0x2a6c33786910e76 0x220433886750cfa 0x1b6c36e86e110f2) (w 0xb9c0de830b05fe 0xff42248243041e 0x7140ce83b1085e 0x159c2b286090c16)) (q (w 0x1a243ce87bb0d96 0x1f5c3ee868d0d0a 0x2aac450861b0fa6 0x25c04980890aae) (w 0x1e4c0da883d100a 0x22742d485cf03e6 0x92412183ac8ceb 0x163413985928cfb))))) (q (q (q (q (w 0x19bc37c80050766 0xa9c0de86db0ce2 0x12c2139c1a10546 0x25ac372473b81ae) (w 0xf6c258496b80b2 0x186407d84d29537 0x2ab631d88a49557 0x24c10785710431)) (q (w 0x2aac43c830b012e 0x92412183a49557 0x1a963528072955f 0x29243324ab18326) (w 0x18162e686051567 0x2aae44c81b51555 0x9b40ed8aa30dc9 0x11dc30986090486))) (q (q (w 0x20f4402819d1112 0xb3a551c55503e6 0x90c43c82f304e6 0x11dc4468613098e) (w 0x20145518889151e 0x7cc3d58793107a 0x1f4c34687090aaa 0x186c3eb86850f76)) (q (w 0x9b42e986a484e7 0x18240b181490486 0xf2c23b85470c26 0x15cc26188890a1a) (w 0x24c044820f0432 0x6d441e8805012e 0x18122b9c0cd0aaa 0x19c434b80590322)))) (q (q (q (w 0x34c1ae80730d46 0x175443c88a9153e 0x182426385d30ba2 0xf2c1e38477111a) (w 0x20f44028089151e 0x1f4c34687090aaa 0x1f5c34287bb0f0e 0x19ca302c2430c36)) (q (w 0x1437386738fc6 0x21e40ce81db019e 0x182426386050baa 0xf1c23b888d0c26) (w 0x15cc1738889151e 0x1e1c3dd8aab04e6 0x201430d87d70d0a 0x22640f98793107a))) (q (q (w 0xd7417242738aaa 0x79c17f820e8ae7 0x25c04982731102 0x19d444c81b5113a) (w 0x18162d4855684e7 0x9ce139889d0f26 0x2a7e16589a90e19 0x131444483cd1119)) (q (w 0x22842bf8a989547 0x24c33a889904e6 0x1b1a139c1b5012e 0x4143098675937a) (w 0xc0c44080d7053a 0x7d430949bd85ce 0x1a1438487bb059e 0x41436186c70d1a))))))) (q (q (q (q (q (q (w 0xe4a54cc2ef01ae 0x27ac452866706a2 0x30c19e80f50c76 0x2a6444082b9056a) (w 0x6d403b80751082 0x2a9254cc8791122 0x2a6415a833d0c76 0x1a5c02c8191137a)) (q (w 0x121c002866f0ce2 0x20f440280890c2a 0x132c43c8891036a 0x2a66333863e8323) (w 0x1dc03a83510726 0x3d44f58aad154b 0xae415a80c3067a 0x132c03a88410606))) (q (q (w 0x2ab619e82b49557 0x6544de4ab58c76 0x2ade1518616937b 0x229455cc351110a) (w 0x22044de8ab5056a 0x11dc2e481911556 0x1f1c0da805f00ba 0x15540db81bb0fce)) (q (w 0xf1c1e58aa31122 0x223426588790082 0x2224139887d079a 0x26f62d8863a8323) (w 0x2c415c4aab914a 0x2af623d84951577 0x2afe38487f50d85 0x1e4c44e81910c09)))) (q (q (q (w 0xeb40fc81068323 0x1a1434487290d96 0x65431287d70fba 0xf3c2ab42fb85f6) (w 0xcf417d45b38b66 0x1742e486449583 0x2aec5604ac380be 0x22840da8ac3158b)) (q (w 0x2b1e139887d0322 0x2b2623f848112d9 0xae405884950a02 0x222444683cd0b66) (w 0x2245638879098e 0x6d444e883d100a 0x6dc0dd87930eca 0x2232563c27310fa))) (q (q (w 0x2b2e2638889151e 0x2ad2566c4ff1119 0x227456388a50b62 0x15a255ac7e7036a) (w 0xb9c3124ac7839e 0x1acc0a680ba959f 0x5b407186bb0ce2 0x27415d833d074e)) (q (w 0x65408381050162 0xb9c41e8805057e 0xf1424f4ad18082 0x1b2c568831295a7) (w 0x1f7434286890e52 0x123c4448acf0fae 0x2b4643c887d1142 0x19c408286bb01c5))))) (q (q (q (q (w 0xeb434b836303f2 0x65415f8059074e 0xc4c05980b7110a 0xaec19e8ac106a2) (w 0x1a1434487290d96 0x22456787d70fba 0x21e4173883d100a 0x2ad4568888d0b66)) (q (w 0x21f40da81bb1122 0x1e4c0c888a104e6 0x169c3224ac1913a 0x16256ac557159f) (w 0x19bc33886970a02 0x22456a83c9000a 0x26c2d9883d100a 0x202456082af0196))) (q (q (w 0x2b44446889d00b6 0x6dc0c88891156a 0x1e4c139887d0376 0x13fc4524ac1836a) (w 0x2b444468ac115ab 0x2ad40c88273036a 0x16a45654ab59122 0x1e4c44e8891156a)) (q (w 0xaec55c8880956b 0x185a087c10f0602 0xd4400288850556 0x43c55e82b50792) (w 0x16434b86710cde 0x22427f8501114a 0x134423d883d100a 0x134644684a1036a)))) (q (q (q (w 0x1342337c4ed1129 0x1d9444e888d0b66 0x6dc0dd87c70f26 0x64455a827310fa) (w 0x1d9606382b889a3 0x21e40c88ac51141 0x9cc43e84d10eca 0xd7c1664765836a)) (q (w 0x1d9415a4ab981ae 0xb9c54b4765836a 0x155c2198058957b 0xd2a560c5b10692) (w 0x1c7c5608ac5829e 0xab438386710d2e 0x22744028089062e 0x1c1e242896e855b))) (q (q (w 0x229456086170d2e 0xbec1d582ad1586 0x201404481f901fe 0x6ec3e38793107a) (w 0x1f5c3428729036e 0x2c455e80d701a2 0x18843ee86890d96 0x22740c888a105ce)) (q (w 0x9cc43e8765156a 0xf1c1ee840481ff 0xbee1e58556855b 0x1b2c05880ff1489) (w 0xb9c31087dd0d12 0xaec0c888a10eca 0x31c15d40ff836a 0x6d407f88790d13)))))) (q (q (q (q (q (w 0x7d41d240ff89a2 0x1854442835f0596 0xb9c0da810f06a2 0x2aac1808881067a) (w 0x1ca43e9868d0e12 0xb9c31087d70d0a 0xa741d6410f867a 0x1a14394819509a3)) (q (w 0xcf417386210fae 0x1d9407f810f10f2 0x9cc43e81911142 0x3fe44e87c70fce) (w 0x159a087c5cd0acd 0x29dc07f41918bc2 0x1b2e23b861284e7 0xad2384c4770c11))) (q (q (w 0x253c3ca47658606 0x15fc4b888988faf 0x24c1078219038a 0x7d4305494f812e) (w 0x2aae15182cc94ef 0x222255ac7d71379 0x16a43dc829d0d96 0x3fc341830d10fa)) (q (w 0x2af613988a1113a 0x41a560c1b50571 0x6540208acb85ea 0x2b46264888910f2) (w 0xbd408381f90745 0x7e616f835d032a 0x35c15a8881067a 0x6d417a8a97019a)))) (q (q (q (w 0x2b040588ad11122 0x2a941ad43a390fa 0x220415a85a705be 0x1f143cb8ab70aae) (w 0x1d8c3b4868d0d0e 0x222423d83cd092a 0x21e4265810b111a 0x2c456888910746)) (q (w 0x17402d88851582 0xe8e0da894f10fa 0x22023b1c4cb1599 0x2a5c06680d703f2) (w 0x22443b1887905ea 0xcf41a88ad1114a 0xe8c15c82b50162 0x228455e894f10fa))) (q (q (w 0x1b14393879f04e6 0x22740da80ff0d06 0x7e628c864a81ff 0x1fac34287950ab1) (w 0x227445285b1137a 0x17440fc43a381fe 0x253e33388a90ec7 0x18fa552c5e10ac9)) (q (w 0xe8c02f805d0b92 0x1e442ac4abd867a 0x2b663f9868d15af 0x3fc44e8abd129e) (w 0x1cba1d1c33d0746 0x1ffc1d3868b8d16 0x4c00a85528e5f 0x22742d483a2929f))))) (q (q (q (q (w 0x2af62d4889c8747 0x1da424a847d0cdd 0x2af42ae87970d0e 0x32c00a80ab084e) (w 0x22442628aa3111a 0x17c02d88090746 0x3ec05880ff00f2 0x2a3c1e689cc80b7)) (q (w 0x19be17c86208747 0x15643c986830faa 0x16e02d88a101fe 0xd94343c195074d) (w 0x22742d4805a8ed3 0x1e5e1b289d680b7 0x169c2d886451149 0x2b0a4e6c05b113a))) (q (q (w 0x1e4c2ac405b80b6 0x2af630f87d50d06 0x192a561c19514a9 0x190a56dc5d115b2) (w 0x11ec4a64add8cce 0x2b8653d855895bf 0x16420987550d2d 0x4040b7854695c7)) (q (w 0x1a8c0ca839d00e6 0x174c02c86970ce2 0x1b2c304826d048a 0x20f4402808908ee) (w 0x26f40a785031112 0x1b143c287b90fd6 0x1e4c3ca86830d0a 0x227407f88a50ab2)))) (q (q (q (w 0x1a0e18686308ce3 0x2c44e6805b0ce1 0x19c619e864480b7 0x222434bca7b133d) (w 0x16c43c80c7111a 0x28e23c9c8a101fe 0x2244444847b079a 0x31c44687930992)) (q (w 0x3fc058805b10f2 0x1e4e18382e080b7 0x192a4e6c5a915b5 0x14644e64adb8ba2) (w 0x2736454889d01fe 0x2222572c29d0c15 0x285c3ba4ae787ca 0x35c2574a17895e))) (q (q (w 0x2bae3b687d295d3 0x1f1a576c29d03fd 0x185a577c76f0fd2 0x1c42346c68d0f8a) (w 0x159a578c7750f1a 0x1f643d04af383aa 0x1c3257bc7f915eb 0x2be63fc870d8fb2)) (q (w 0x192a57dc1cf0acd 0x1a163d086850ff2 0x192a57ec5d70c95 0x13245384aff944a) (w 0x16862d0833a9603 0x29f2581c0c70625 0x173c2b24a7d81d6 0x2c1e1848114960b)))))))) (q (q (q (q (q (q (q (w 0x1e12584c6690c5d 0x1fd43db4b0b93c2 0x18243f9c7f3161b 0x2c463b68782961f) (w 0x1d962ac81b50ec9 0x155a589c0cd0965 0x16a42ac4b158b6e 0x2c661e28556962f)) (q (w 0xb323c5c78d0f15 0x159258dc35f05da 0x1dcc3d1c7bf0f46 0x2c7e1f28b1d8956) (w 0xb2a353c6a700e5 0x1562590c2cd1306 0x9ce44e85a904e6 0x175c1f28a610c95))) (q (q (w 0x2c961b2864c9647 0x2c9e1f284770805 0x2b6a594c7bf0f79 0x193a595c5d1161e) (w 0x1caa596ca3515ee 0xd441c64b2f9652 0x2cce4be87729663 0x100a59ac35d0c99)) (q (w 0x2a3a59bc477079a 0x17bc32f4b398b6e 0x22642a4889c9677 0xcea59ec5d70ba2) (w 0x1cc43894b3f8b46 0x2d0606182b68e27 0x1d324d9c9b305a1 0x168c277474d8fb2)))) (q (q (q (w 0x1e8e3d187fa9687 0x1fe4363c7d90d8d 0x1e343fe864a968b 0x1f643ca4b478eea) (w 0x1d9e3ec87669693 0x1f641e287950aad 0x2d2e14e86128f2b 0xb925a6c6670cbd)) (q (w 0xd743324b4f8706 0x1aa43d986c096a3 0x197a360c07301be 0xac24f4b538cda) (w 0x2bbc2554b55804e 0x29742ab4aef8c2e 0xeec2134a5d8aca 0x1a8e3f086a296af))) (q (q (w 0x21a5acc15509d9 0x14dc3314b5b90da 0x131424d4b5d8716 0x9c015849c96bf) (w 0x2d8e1c2866096c3 0x13a250fc03b143d 0x1f1455b4b6582fe 0xf3448147c58fea)) (q (w 0xd6432147f58aae 0x1f1e3e38616956f 0xa8c5b3c35f0595 0x23da5b5c2e916d3) (w 0x56c0654b6d8686 0x18225b7c2b9056a 0x2dc623b85cf0b56 0x12aa5b9c1870725))))) (q (q (q (q (w 0x2dd628b85470892 0x255a3d0c9a90f41 0x2bac25949a9961e 0xe3a5bbc3e50c36) (w 0x19a1c7c3910102 0x139c13181551312 0x2de6321839189d2 0x2dee03180610b91)) (q (w 0xc8a5bec1eb05c9 0xb725bfc2a306ea 0x1f8439f4b8183ce 0x171403285c68e7f) (w 0x1cc351868e8b8b 0x2e0e4f087b88b8f 0x24425c2c60b0c76 0x2c343ce4b878906))) (q (q (w 0x18ea586c6090f3b 0x7141074b89867a 0x14b43324b8b8522 0x2e3e2d58914971b) (w 0x2bfa5c8c2350665 0x17843254aff8a26 0x19925cac5131727 0x17bc3324b978b9a)) (q (w 0x1fa43f3863a9733 0x2e76536863a9737 0x8425cfc9ab15d1 0x8e41994211838a) (w 0x2e8e0d783329743 0x24525c4c5b71711 0x1f8c39c4ba58b52 0x2e9e30a8ae88e73)))) (q (q (q (w 0xb2a5d4c2330665 0x125d5c26b04d2 0x1d3c20346738ce6 0x1ef43df8788975b) (w 0x11dc58781f88f7b 0x2ebe27a8910961f 0x1f9e3f487e70d59 0x1e0434f4bb18faa)) (q (w 0x147c327469f80b2 0x9e413b82ca9767 0x11ae2358546976b 0x1ca5dbc2570471) (w 0x8bc19946a38d46 0x2eee0c083349773 0x1eaa5cdcb9b0fa9 0x167427647ab8fd2))) (q (q (w 0x2e6e5cd861e8b3b 0x151a3d7c7bf0f5d 0xff43044a219442 0x2efe3f9864c977b) (w 0xa7a5e0c42109cd 0x70411c425184a2 0x2a6c2be4bc3837e 0xb4416681c50c2a)) (q (w 0xf6601583d89537 0x70a5abc43916ad 0xac1ea41c38052 0x7be01d81ee87ab) (w 0x65a0f8c03b03e1 0x25c14f4197812a 0x3e601c80f8853f 0x3d207bc03901ed)))))) (q (q (q (q (q (w 0xe407940f58072 0x266611e899881e7 0x662024c0370091 0x25c1504199812a) (w 0x32e01380ca8543 0xf5a025c0370095 0xf41fd402b8056 0xfe601e83f887af)) (q (w 0x293204cc09908f1 0x25c12843fb807a 0x2e600f80b884a3 0x10a023c01d008d) (w 0x740224043803a 0xf4601183d0808b 0xfc21f7c03507dd 0xd41f643f1806a))) (q (q (w 0x77601981dc87db 0x76a0ecc03303b1 0xc406f41db8066 0x38e01880e281bf) (w 0x2ea0dec0210379 0xc4070401f803e 0x3862e78a588177 0x260a23cc03312a9)) (q (w 0x19dc00249558062 0x19e633c80048cef 0x1233dc67b0009 0x1a7402c40058cfe) (w 0x1a6e34d80588cff 0x1ca02cc6a100b1 0x1aac039469d8d52 0x1a8635880a680e7)))) (q (q (q (w 0x5ca053c6af014d 0x1b640d341738dae 0x1aa6381824e834f 0xeda127c705049d) (w 0x1ccc1db46ab8e6a 0x1abe3b0848c876f 0x1232358c75d0919 0x1f2c30b448d8ebe)) (q (w 0x1b663e486168daf 0x185a381c7cd0c2d 0x1efc0d346178f9e 0x1aa63df86a8834f) (w 0x1aaa382c78d0ee9 0x1cc436646ab8f1a 0x1c76398871c8d9b 0x5ca350c7310d41))) (q (q (w 0x1cc412741738e62 0x1c5e3f48716849f 0xeda398c7e90ef1 0x1fa43e343b78fd2) (w 0x29e3ec80a68e67 0x1aea36cc7d90db1 0x1f8437246bb8fc2 0x1be63f086f88dcb)) (q (w 0x1b7235ac7e30d69 0x1f8c37d46dd8fc6 0x1cd63f187568df7 0x1a4a358c7e30d61) (w 0x1f4435b46938fa2 0x1afe3e886be8d6f 0x19da36fc7d10dbd 0x1ecc33c46778fa2))))) (q (q (q (q (w 0x19fe3d9867e8cf3 0x1a5234ec7b30d39 0x1e043a246958f02 0x19ee3c0867a8e8b) (w 0x1ae2039c78100e5 0x1c8c37146b98e46 0x1c0639187008dc7 0x162002c7230009)) (q (w 0xe400c40598e46 0x1fe03f80188073 0x62391c8010031 0xdc00c402d805a) (w 0xee01d8018806f 0x6201ec03d0031 0x1f400c407b80f6 0x1d5e41f801880fb))) (q (q (w 0x623aec8410031 0x214400c475f90c2 0x1dd642480188ec3 0x623bcc8650031) (w 0x215400c4781908a 0x1ece43480188f1b 0x623dfc8750031 0x21c400c47c790da)) (q (w 0x1f2e42680188f93 0x623e6c8590031 0x34043401990ba 0x3e0078086801b) (w 0x11a008c011010d 0xbc0214047805e 0x11601780448087 0x10a023c08b008d)))) (q (q (q (w 0x22c02240438116 0x1260128048808b 0x942025c0250095 0x6c391408784f6) (w 0xb6401802c8037 0x1d5a01bc025006d 0x20243ae4251900e 0x1c8e412875e84f7)) (q (w 0x1dd23abc8150ec1 0x20a43bc475d901a 0x1d8640587808ebf 0x1eca3bac8190f19) (w 0x20e43df4779905a 0x1e3641887c68f03 0x1f2a3d9c8350f91 0x20743e647bf9022))) (q (q (w 0x6641080188f8f 0x1123e4c1bb0ab1 0xba40e781ff15d2 0x1f3650583a48f97) (w 0xd7c17481cf0596 0xbd41d647cf8546 0xba41d247d1832a 0x97c0e147d986be)) (q (w 0x30c3f0c2b9056e 0x15a425382ce8fc7 0x1f8a3f4c1cf0e66 0x13d439147e38026) (w 0x200e07782de9003 0x201e45b80d711c1 0x202617a82e91159 0x202446182eb1155))))))) (q (q (q (q (q (q (w 0x12e049804a9013 0x3d240ac1ad0569 0x1ec29e4821830a 0x9c15c482580fe) (w 0x20429e48298052 0x20c62338601105b 0x20d623b8041080d 0x236241cc3750c9d)) (q (w 0xd0c4de483f94ca 0x21162d885569083 0x1632424c1810275 0x16c449f484d8b9e) (w 0x193a42ac55710a3 0x20fe41f885986ca 0x22aa42ec4f51255 0x116404c48619696))) (q (q (w 0x21960c280f688b3 0x21a645c8b711161 0x21b601e80390981 0x2392438c4f51261) (w 0x35c25948758b62 0x188c4f189bc9307 0x29363c687bf0ef2 0x23dc5e2c35f0645)) (q (w 0x11d423886a4978f 0x21b41e084c09793 0x14d429b80109797 0x8b611685a4979b) (w 0x24c25e7c2a30595 0x24725e8c9270a1e 0x2f445e9c5130a32 0x2f5624184ae97a3)))) (q (q (q (w 0x243a5ebc6d112a1 0x1d1a5ecc9110a1e 0x1ccc3fb4bdb800a 0x1a9a5efc83917bb) (w 0x16d43544be18d7e 0x49e5eb81268d53 0x1c8a3e7c29d0f9d 0x2254008800d001e)) (q (w 0x2440468546912b 0x2f8e1af88ea97af 0x1a6a5f2c477080d 0x4944b64be78d6e) (w 0x132c184863297d3 0xa5c11086a897d7 0x2f72354c1bb067e 0xa743654bed8546))) (q (q (w 0x2fc61ba82cc97df 0x2a4a5f9c68b0ffd 0x11dc48347558eaa 0x2fde14e861097eb) (w 0x122c244812312a5 0x2fee14e87d097f3 0x7725fec73f0e6d 0x77610081ff033a)) (q (w 0xe925ffc0eb05bd 0x1a8c39b4c01853a 0x7340e489529807 0x301e2448732980b) (w 0x131c604c0eb097d 0x30362e78ae49817 0x303e44b88630d49 0x1822608c4c50c5d))))) (q (q (q (q (w 0x2caa609c4770ba2 0xfc2595c5a908ee 0x122c33b43f18762 0x1434066899a982b) (w 0x11fc240896e982f 0x140427e86989833 0x179e2f3864c9837 0xf5403383bb16b1)) (q (w 0x98c5aa849f0882 0x13b4055884896b3 0x2d640ad80671312 0x18fc1318b5516f2) (w 0x117c5ab4b598c86 0x190c1c8863e96f3 0x1643bf850a8723 0x16e423a8608983b))) (q (q (w 0x30860208408983f 0x308e008800d0075 0x22aa612c47b0db1 0x63c1d34c2781ae) (w 0x30ae23d84ae9853 0x1bf609486fd0451 0x2ea616c3cd0abd 0x2f861668bb517c2)) (q (w 0xc8a617cc1b12a1 0x7ea618c33d0232 0x802619c26d04ee 0x308a61ac08b011e) (w 0x249a61bc1eb07ee 0x3344ea4c3988f6 0x1c2c3fb82cd0c9e 0x30ee28c8afc93ab)))) (q (q (q (w 0x254261ec5191855 0xf342024c3f8e6a 0x310e1ed84029883 0x27e222ac4550955) (w 0x25f436b49f98a4e 0x311e2648c08988b 0x123600080030919 0x312624380a1095d)) (q (w 0x312e26284cb1169 0x24d2236c46d0a8d 0x29406f4c4d8bc2 0x1e32627c4b30956) (w 0x3c3ae4c51801e 0x3156265863298a7 0x25423bec67f0ef9 0x4a262bc1710a2e))) (q (q (w 0x12050c1690142 0x10543ad80591076 0x20ee27f8bae82d3 0x25a25d7c3430d0d) (w 0x16fc31d4969839e 0xaac0944c59868a 0x2eba62dc321064a 0xa8c5f84c5d86ca)) (q (w 0x18ec120832097e3 0x10c2034241868a 0xbc5f28852868b 0xfc42044be5806a) (w 0x1c9a1f8c041080e 0x7a416e4c5f8e2e 0x318e1e28c2098c3 0x13b2632c4310a8d)))))) (q (q (q (q (q (w 0x16b43044c678302 0x5242a34c6988e6 0x8a2636c47718d7 0x319c2734c6f8df2) (w 0x31c61dc83d498cf 0x1a92639c5bb0c15 0x1324583418d831a 0x11ec2554b0781d6)) (q (w 0x31de0e28a3098eb 0x31e63b9874f17c9 0x1db43a44c7b8966 0x2f260488bc898fb) (w 0x12aa63fcc0b111d 0x1e8c5204c81890a 0x231a3d1c5e907c6 0x10dc3044c8388ee))) (q (q (w 0x321e263849a990b 0x3202644c09d0175 0x10d43044c8b87ba 0x31f4201443588ea) (w 0xd841b1895288eb 0x323e349869a991b 0xf52648c3e50805 0x159a649c3bb0872)) (q (w 0x73c5e741c98392 0x325e0ca83aa992b 0x29dc2ac4c9985ea 0x184a53bca310b6e) (w 0x14140c642998532 0x63623b85030a8e 0x12c264dc5d10c99 0x182264ec0350062)))) (q (q (q (w 0x177c3264c9f8f72 0x23c3084ca186ee 0x2ca43044ca38122 0x329e4bc86d6994b) (w 0x32a63028a3f15b5 0x192c56d85d71265 0x32b61f288fe9957 0x3102657caf514b1)) (q (w 0x11ec4644cb18082 0x1c7638e87f09967 0x285a65ac6cd0eed 0x8fc1144a1788f6) (w 0x10244434229833e 0x126211fc0910116 0x118c1fd4cb7878a 0x4401c4cb98982))) (q (q (w 0xc1c10a4cbb801e 0xf742584cbd83ce 0x9d416743dd890a 0x5c44a84cbf859a) (w 0x15343bc4cc188a6 0x5f40794cc38a96 0x14d42fa8664998b 0x28c43ce860a998f)) (q (w 0x175c2db827504d6 0x53c12286989993 0x193431d8cc91982 0x1e444bc89c30fda) (w 0x182c23983fd0aae 0xd42eb85b70c12 0x11ce34c8cc087fb 0x9241e5814f1992))))) (q (q (q (q (w 0x155c51b863b0c9a 0x2d244f089c30ab2 0x16dc3dd87b90f6e 0x18ea665c0350bae) (w 0x270c3f6864d072e 0xff451b879112f2 0x175c2db8ccb0c16 0x332e26284bc87fb)) (q (w 0x2ce4445861b113e 0x223c3dd8b491412 0x175c28683fd1946 0x155a1fec3e507b6) (w 0x1fec5a48b29177a 0x16dc1fe864b0ff2 0x1b840de43fd8bae 0x10cc0a7869f8d3e))) (q (q (w 0x18ec6518249033a 0x155c51b8a3114ee 0x2bd44f08b290ab2 0x1fe43fb87fb1692) (w 0x182253bc5d70b6e 0x29dc32585b70a7e 0xd42394bbd8bae 0x333618182dc88e7)) (q (w 0x1b6444f82c510fe 0xf442408ccf8c36 0x28241ae87390ce6 0x1ce621981c5033a) (w 0x1d041f684a3199d 0x53c12484730e72 0x18ec1d881c50866 0x15642ab8a371462)))) (q (q (q (w 0x2d2457a8a0913c2 0x114c5de87bb0f72 0x192c2db803507fa 0x29dc3268cc906ba) (w 0xe5c30543fd8bae 0x2bd44f087bb0c76 0x19341fe85650f3e 0xe5e2db85d714ee)) (q (w 0x155a1fec38b01e9 0x10ac1e844a3994e 0x29de1c183328e73 0xb74054838101e9) (w 0x1ee25dec3031346 0x32dc2ab4ca7941e 0xce41428bb6996f 0x68c1134cc9866a))) (q (q (w 0x26fc30e4ccf84de 0x1f3a669c60919a3 0x95419d4cd58686 0x35c4604cd7866a) (w 0x336e399870a99b3 0xd4c1aa844100cd 0x33765ac86430c7e 0x337e1ab835900cd)) (q (w 0x33861f483eb12a5 0x7fc082839b05a1 0x1ddc37986cd0e26 0xf94020873b0ee6) (w 0x101a671c1cf01ae 0x2ccc2b44a5394a6 0xaea673c4b119cb 0x31c15b4ce9867a))))))))) (q (q (q (q (q (q (q (q (w 0x20fa676c30f19d7 0x5ec0cb4cef8a32 0x2d862628b6082f7 0x13a2678c45f09d9) (w 0x33ce0cb817502f6 0x33d61e783c912d9 0x1b2a3ecc29d0fb1 0xc443194cf79652)) (q (w 0x1f9e3f3872699f3 0x6f267dc7510e59 0x33fe60c8cfd8db6 0x2bd436c855b15e6) (w 0x26a43fc85bb1692 0x34061e6847712ae 0x19ba681c3d70985 0x6541d387291412))) (q (q (w 0x3340c481109a0b 0x61c0c083369a0f 0x2536241894c866f 0x1f1a684c36b0595) (w 0x2400384ff16aa 0x1a925aac7b30016 0x2542685c2770496 0x18ea686c69902de)) (q (w 0xd0c31d4d0f950a 0xa545da860a9a23 0x34560dc86769a27 0x345e2ee851d0c95) (w 0xe9a68cc4770ee9 0x346e0a781498292 0x34761d581470749 0x18721bcc3791765)))) (q (q (q (w 0x1a343e949ef93de 0x347e06e84ae9767 0x104a690c713059d 0x19fc3904d238766) (w 0x349657584b08e43 0x349e1e584310805 0xdf4694c0d30599 0xb340b7864e9a57)) (q (w 0x17444cb437d86fa 0x11b628b846c9a5b 0x18d2697c50f15d1 0x5dc07c4d318afe) (w 0x34ce5758a8682ef 0x34d630f8a07074d 0x34de11983850675 0x159269cc28d0729))) (q (q (w 0x323c0214d3b88a6 0x34fe119833a9a7b 0x18426a0c1e50af9 0x351614e8d4388ee) (w 0xaea6a3c2e71051 0x9c0148d4986a2 0x2d563ab8b551a97 0x2a6e38687711535)) (q (w 0x352c3d987e70749 0x351c40882a30eae 0x1d7414e82bb067a 0x9c01482b9061a) (w 0x1f9e0058009000e 0x35c3f387cd0599 0xaec19e8d471022 0x1d7414e830f0ec2))))) (q (q (q (q (w 0x9c01482b9061a 0x1f360058009000e 0x1d3408384930811 0x11dc1d387290d8e) (w 0x207440c81950082 0x351c3e6801916c2 0xc343ae82bb067a 0xa415c830f0ec2)) (q (w 0x2c0048007004e 0x1f9e1af8b548f9b 0x2c00480070f9a 0x181c1d647cd9022) (w 0x243f388108c0f 0xaea3f3c0070016 0xb4240cc0270052 0x44410780cd038a))) (q (q (w 0x654406880b0616 0xe9c148829d0312 0x1a2c40c833d074a 0x188c3e987df12ce) (w 0x351c01380250052 0x1f343c687e71022 0x960058009000e 0x9e013802919d1)) (q (w 0xa615384810e65 0x7623e6c2690749 0x9d43e647e792d6 0x20364f087268f9b) (w 0x7ba408c3a50c76 0xe0c33248198512 0x25ae13f829e903b 0x193a5aac2db0985)))) (q (q (q (w 0x19925b0c16502ce 0x12c2674c5f10a62 0x15fc65e4d4b88f6 0x35361f28ce6997b) (w 0x353e241850f095d 0x193a6a8c35d05bd 0x3346a84d538a46 0x355614a8bc89aa3)) (q (w 0x156a6abc523095d 0x17843264d59878e 0x355e2418d569ab7 0x275a6aec0f105c9) (w 0x267a6afc7d31386 0xf946584d61941e 0x48c1b181729963 0x71406682e482e7))) (q (q (w 0x120c28784aa9ac7 0x2b6a6b3c3e51acb 0x5f407a4d698a46 0x16fc1a3863a9ad7) (w 0x1f7c34584d09adb 0x1e3417f875d0c4a 0x2c00480070606 0x20a401280271a8e)) (q (w 0xc044054007832a 0x1e0128829000e 0x25b2004c0d70201 0x960dd800b836e) (w 0x9e0e68c330acd 0x25440fd82470d31 0x1f24005480b980a 0x114c257400b8ab2)))))) (q (q (q (q (q (w 0x9c40548298962 0x194a005c0250016 0x1caa013c52906de 0xa7464c877519ee) (w 0xc3c18687610eba 0x175c23b89a89017 0x1d5c2bf875f0eea 0x54c0e189f3042e)) (q (w 0xdac40582b7056a 0xdc3c08395053e 0x170c2d3807b00fa 0x1efc13d895d06b2) (w 0x1c01c803b1346 0xaec18681c29017 0x2b744054cf7856e 0x1c13d895d06b2))) (q (q (w 0xbb468c8cd29017 0x4040698c2e99a7 0x1f1c0ca867d0bb6 0x2c406280c90ec2) (w 0x15642ec81b50576 0x94400d85490ebe 0x1f545078359005a 0x1f7c34587dd141a)) (q (w 0x25742d382ed0c3a 0x1c405878d04f6 0xadc06287609a33 0x1d826a3c2e705f2) (w 0xd74180829d1932 0x273c17282e10eba 0x35be003803b0072 0x35bc3df8d1919a5)))) (q (q (q (w 0x1a2c405878d0b4e 0xd646a386250fbe 0x202c3c6827b12ba 0x55409d480b800e) (w 0x341617c8d0499a7 0xa7a68cc4c510d9 0x1c68c4d4784b6 0x35be5d9861a9a33)) (q (w 0x127a6b8c5230c95 0x32424d4d7387aa 0x29ee53d86049aeb 0x1f6a6bbc44107a9) (w 0x25840704d79994a 0x25ce003897292c3 0x19a4aec00712b9 0x1c4c74067800e))) (q (q (w 0x2dbe0038b6e931f 0xf25e5c0071795 0x1c436403d800e 0xee003803a90db) (w 0xe203fc00700fd 0x1c03d4039800e 0x2096003882480f7 0x308a03ec00700f9)) (q (w 0x1c61b4c23800e 0xe460038390986f 0x337a65dc0071975 0x1c66e4cdf800e) (w 0x32061d88c80800f 0xe9a66ec29b0d49 0x325447846718ce2 0x35c45c4c95923e))))) (q (q (q (q (w 0x325416582cd039e 0x198c41082e49af7 0x35fe0c180f49afb 0x3c008800d0ec1) (w 0x33c42744d8190f2 0x30c064813c99e3 0x18744c286049b07 0xa415286769b0b)) (q (w 0x8c010855e9b0f 0x23ec5b388e88047 0x2d8413689509b13 0x34d26c5c64d1406) (w 0x443df4d358a82 0x3636440800f001a 0x25726c7c5bd05f5 0x5140934ab7956e))) (q (q (w 0x3052093c4e302d6 0x131424c416b8912 0x14bc09a84e8982b 0x18744df860a9b23) (w 0x15fc4e44d93853a 0x365e2f986649b2b 0x19a6ccc6810f69 0xd3c0334d9b84c6)) (q (w 0x367e15a8d9d869a 0xae415a815b1b35 0xb8440c82de9b37 0x368e2d4858c9b43) (w 0x18c26d2c3510665 0x139c44a4da7860e 0x2a407c4da989e2 0x27da6d5c117022a)))) (q (q (q (w 0xef46bb49f79386 0x19841818b309b5b 0x190c31f85c90b2e 0x1dc03a805d00be) (w 0x126c5664b318c66 0x2b364528633055e 0x2b326d7c30d0b05 0xef41ea4acd9662)) (q (w 0x1b1c05881069b63 0x1b2c2a687bb19ee 0x17444485830082 0xa740ca887d0b6e) (w 0xc34187887d10f2 0x229431982e70c5e 0x2a52566cacd1662 0x22343048b31994e))) (q (q (w 0xf54444849908ee 0x22642a4854b113a 0x2cf402f85b7072e 0x155a566cacd1152) (w 0x11dc1e68609194e 0x17242a48dae9b67 0x17c56688a50c7e 0x2b36319862f00ba)) (q (w 0x194a6dac13909d9 0xdac17581950e5e 0x3bc073888110f2 0x224425e84c10a1a) (w 0x2252397c3db15ce 0x192c286851312f6 0x25f43fd8b25110a 0x9ec59e872f146a))))))) (q (q (q (q (q (q (w 0x153c454833d1132 0x199c32285490aa2 0x16dc2d488a5113a 0x1dc03a80790b4e) (w 0x2cf4325472f959a 0x36e60da8aac9b6f 0x36ee454866715a9 0x22942eb86671151)) (q (w 0x36ea6dec4ff1b66 0x1cbc4448db3167a 0x36c424c472f959a 0x17c397888d159b) (w 0x36ee6d8849e8e5f 0x2c5e44e80ff162d 0x2cf45928b4515a1 0x22a444280b110fa))) (q (q (w 0x199c1a882b90432 0x18fc322862b0c4e 0x2ce42d381b5114a 0x25c04985570ab6) (w 0x131444688891546 0x2cf459240978e5e 0x199c1a888a9110a 0x16dc452863f0c8a)) (q (w 0x2a84454487d8b4e 0x36f46d985cd0bae 0x1e644e1878b10fa 0x132443c80970f22) (w 0x222423b84c5111a 0x2a6445240978e5e 0x2cf44de88a910fb 0x25e46d9833d0fda)))) (q (q (q (w 0x16c58b85a919ee 0x15242a6889d0b92 0x222444680971132 0x1cbc02e805f098a) (w 0x1fb44de887c812f 0xcf44e68b1712f2 0x22742e4805b19ee 0x17402f85490a9a)) (q (w 0x21f604b88910e5e 0x1fe457a8a591111 0x22a459e85191b6e 0x224443e88990cce) (w 0x2b9c51a49cd812e 0x2cf459287f915ea 0x25c448887d1132 0x27343218351110a))) (q (q (w 0x4446dd84ce90fb 0x14e427680ad0156 0x2d34330838d0606 0x153c405887d1152) (w 0x16642cb83510aa2 0x273431f86430b92 0x1d402e807900be 0x1cbc04a809300ee)) (q (w 0x9ea02ecad5012e 0x16c06185510a9e 0x174446805b893e 0x176397805f1b62) (w 0xf52049c47b163d 0x127a04ac3bd00be 0x13d444a40978186 0x16e02d84988b2f))))) (q (q (q (q (w 0x25604a84ff111a 0x186a397c0c709a5 0x39c681487d9a66 0x2a862d88558939b) (w 0x16a551c1390671 0x156a02dc05f1b62 0xb7a568c61b130a 0xe92103c2e5040e)) (q (w 0x169c3018645067a 0x2b9e12383a495ab 0x343258bc0ad09d1 0x12c4693814d04ee) (w 0x92c24a85650ad2 0x2a3c1e683e5150e 0x1db44d68889133e 0x283c4e5874f12fa))) (q (q (w 0x186c3ea87db0fa6 0x224402889108f6 0x228402d888d107a 0xbe4343408980ba) (w 0x20f62cc84e6900b 0x15442a789cd04f5 0x17403c80ff09aa 0x3fe044856100b6)) (q (w 0x12f2448c3c107ad 0x22244cf889101fe 0x1e430d87d5141e 0x22842b0805b111a) (w 0x3fe286808900ba 0x13a459ec4f11129 0x1dc03a8079015a 0x36a25a2c05b111a)))) (q (q (q (w 0x17c13d8551084e 0x223403b807500f2 0x12fc1e08b4500b6 0x2cf202fc089097a) (w 0x34364548b458a5a 0x349e15c80a916dd 0x221417387691a19 0x1e443c83511a4e)) (q (w 0x254452807700ea 0x186c3ef868b0112 0x174450805b111a 0xa8c58d4d0d867a) (w 0x1744508351110a 0x3ac4408095114a 0x169c06686451a1a 0x267c54784c1036a))) (q (q (w 0x283c4b388891122 0x1e430d87d50fa6 0x16c4468095114a 0x22402e88a10ac2) (w 0x3fc6db405f80be 0x228430d87d31386 0x283c548488180ba 0x16c446861b0faa)) (q (w 0x151a442c05d1142 0x2d144e646078c0e 0x158403b807500f2 0x15442a7827b0112) (w 0x283c44088a904e6 0x16c446861b0faa 0x17e02f805d1142 0x21e40ca82f90c0d)))))) (q (q (q (q (q (w 0x169c322833d00be 0x1f7c3c5868b110a 0x228407f861b0fba 0x17e04a88a500ba) (w 0x1b2a03ac5a915c1 0x16a454640778742 0x17c44c8549113a 0x228402d888d1112)) (q (w 0xd44567405b80ba 0x17e21184e680bb 0x2c9203cc36b12ed 0x115c30440898ba2) (w 0xbd452f40958896 0x17ac32640ff8082 0x270c4fc427386da 0x115c22a427b8eda))) (q (q (w 0x35429484ae8897 0x181e4d1839488ab 0xb4243cc29519b9 0x5b4257488185da) (w 0x148c54348858c9e 0x1e0c2a348898906 0x22661df83d6911b 0x2b9244ec51314c9)) (q (w 0x15141d548a1977e 0x22862e888a0914b 0x73c3d0c7a10acd 0x16ec54948a986d6) (w 0x27e617b861c939b 0xad252fc1a90385 0x36e42ac4a8d836a 0x193a548c5b1137a)))) (q (q (q (w 0xb7a58dc51f06de 0x9341d64b458602 0xdbc5164bbf848e 0x30842aa86ca99bb) (w 0x1bc43a68b290402 0x11dc2a387870f12 0x10417a8195053a 0x343657b86528aab)) (q (w 0x34ce3ea8a0f0aad 0x16a46d4c1b515c1 0x193413a85669b6f 0x1ccc3b74dbb8bd6) (w 0x36666cc85ec9b7b 0x18c26dfc19d0ab1 0xd7c5554dc18b06 0x370e0ef82dc9557))) (q (q (w 0x343a6e2c0cd1375 0x171c0214dc7867a 0xd2e390834a9b93 0x70a390c3510c89) (w 0x20343ec4dcb8356 0x30526e6c3431a22 0x1e9a631c74d18c6 0xc2c15c4d219a42)) (q (w 0x29026e8c0c71b9f 0xd0c3ec4dd38a3a 0x349c0098da09bab 0x176c6174dd796de) (w 0x3ac18082e09bb3 0x37761c182dc9bb7 0x151a558c18f1561 0xdd45e743a18742))))) (q (q (q (q (w 0x251461e89249bbf 0x3c6114de19232 0x287e02d8a1e9847 0x378e46981e71269) (w 0x1d7a6b5c0ad1ad5 0x16c007800d0022 0x330e2a48cc29bcb 0x2262662c0ad1989)) (q (w 0xecc39c489988ba 0x330601a8cc08e73 0x2c7a607c827181d 0xcc6024de78b9e) (w 0x338601a8ce0980b 0x92671c2e919c5 0x2142fd40258042 0x54c03345f98bf2))) (q (q (w 0xbac03c45fb80b6 0x308e02d8c2280f3 0x6d45004de98516 0x37b613f82169bd7) (w 0x3c008800d0f65 0x25542574def80b6 0x37ce14685fc9be3 0xf3423b8475150d)) (q (w 0x19826fac47b07ca 0x17c432f4df78be6 0xe246fb4df98a6a 0x37ee0f182dc9bef) (w 0x32ea622cc451609 0x2eba65dc05b001a 0x4ea6fec2eb06be 0xf9452e4dff815a)))) (q (q (q (w 0x17844544e01879a 0x381620589929c07 0x2c94536ca6d1a21 0x382610d858e9c0f) (w 0x2eca705c18f1791 0x2ece310847b0546 0x2a4c3e681a318dd 0xc8421b81450b56)) (q (w 0x344462c8bcf0646 0x1c5c4f083430546 0x1a2c3e989670faa 0x7540de41458fbe) (w 0x278452b4c6f839e 0x76437286da9c1b 0x4c419c46e5837a 0x38460c38b649c1f))) (q (q (w 0x19926ffc17d1bfd 0x5407a4e138bee 0x385e07782e49c2b 0x19cc05a811d0d41) (w 0x2ccc25940b58d32 0x2c8a08ec3e501c2 0x1fec61d46a18a32 0x2adc31f4b2392fa)) (q (w 0xa1411b4ab780b6 0x1af261dc5511667 0xbb459046b58d6a 0x169270cc35f1643) (w 0x443ab4c3b9876 0x386e02d800f001a 0x202a639c29b18e5 0x387602d800d0022)))))))) (q (q (q (q (q (q (q (w 0x28c270fc36b0ca5 0x38862eb8d0d9a1a 0x268c18180a90fc1 0x361c34d4e238026) (w 0xb2c2dc85bb0762 0x259c2ac855b0ad2 0x1bbc3768a0f1342 0xad448c81b503f6)) (q (w 0x21bc41981cf19d6 0xe9419e8d1d1146 0xa7464c88bf061e 0x11d623a84b08ddb) (w 0x1992377c1871775 0x2eee1c28333050e 0x239a712c0a901e5 0x11842734e278c36))) (q (q (w 0x16c0088c529c53 0x19c20e84ea98a7 0x16c1aa8353065a 0x19c20d84e69c57) (w 0x15343ae4e2d80b6 0x20346884e2f8a96 0x16c6ce480d98ba 0xbb40a2861c98bb)) (q (w 0x3676220849e828b 0x2d6a718cde905c9 0x2d6e02d85310a66 0x314602d801118a1) (w 0x1904719c2610575 0x1e32320c05b19be 0x1a9a71ac54d0a96 0x127208dc69b0236)))) (q (q (q (w 0xf42be4e37898e 0x308c0068011001e 0x120423c4e3980b6 0x16c4b94e3b88fe) (w 0x257602d895c92e7 0x122033c05b00cd 0x16c4c7404980b6 0x2f3602d8bcc931f)) (q (w 0x32008c05b0021 0x16c007400d80b6 0x30de02d8c36801f 0xe425acc05b16b1) (w 0x16c66f439180b6 0x1e02d800699bf 0x366a6cfc05b1b3d 0x1c5c5bf405b80b6))) (q (q (w 0x71c6844d9b8fee 0x2b9a71ec2e9054a 0xbdc4654ae7849a 0x39066c182ba9c7f) (w 0x2c0e15a8b030575 0x19a721c40d0d49 0x391e1aa8e4586a6 0xccc19c83870279)) (q (w 0xce40bf813c9c93 0x39362fb86609c97 0xad20a2c35f0289 0xa7464c4e4f837e) (w 0x394e2d489209ca3 0x1a162f086850321 0x344272ac3891c25 0x22ea5c1c6cb1706))))) (q (q (q (q (w 0xbb44564e5785f2 0xbfc02d4e5985f2 0x2ee61a98bb89cb7 0x19a72ec58314dd) (w 0x13a42738131083a 0x56c22080669cbf 0x186a730cb5f182a 0x8da692c47b1a4a)) (q (w 0x65a731c5a50366 0x130a0a8c11102a2 0xe2416e4e65979a 0x70a734c1ed1ccf) (w 0x39ae5b780cb00c2 0x39b62a6854b0071 0xa7a737c2ff1bf5 0x39c610b821504b2))) (q (q (w 0x198a739ca051ca1 0xd045e44e758cda 0x7b461b84c29cef 0x38e42b784c2986f) (w 0x3400780189cf3 0x3401e4e7b8022 0x2e1273ec3f507ee 0xbfc5c04e7f853a)) (q (w 0x382670483329d03 0x14dc078857b0985 0x3a0e07784c28af7 0x119c0c3828d001d) (w 0x3400887809d0b 0x61c233828d1d0f 0x31940a68c1c9d13 0x2ebc26b848f020e)))) (q (q (q (w 0x1a2c29d84d5032a 0x1f7c3548a0d0f16 0x10431287db0fba 0x20dc4608619121a) (w 0x307646b850d114e 0x1a6a745c0ef1cd9 0x3a1474447438e86 0x35761c58d5c9d0b)) (q (w 0x385e1728e171cd9 0x3a2674185350019 0xb92746c3f50079 0x3992747c38b01da) (w 0x3a22732c01107e6 0x2eda744ce830a6e 0xe2c0084e918366 0x78c1724e938712))) (q (q (w 0x1c7638e83229d2b 0x22fa70bc1ed1c2d 0x2fda74bc8d5106a 0x240423b8625137e) (w 0x3a6e73689ba9d33 0x3a762a6854b0f7d 0x300274fc155027d 0x47c5f44c0185ee)) (q (w 0x3a862c3857c97d3 0xeaa668ccd10d95 0x31c71b4ea39c16 0x64c0ca8d3c9c6f) (w 0x3a960e082bc9a7b 0x3342753c4c714b5 0x1a32668c2f7053a 0x4dc2744ea98556)))))) (q (q (q (q (q (w 0x33c45ab84ec9d57 0x3a1e0078e869d5b 0xdc61b8837312a1 0x3e21b9c5a90945) (w 0xcea07cc17d015a 0x383a757c18302fa 0x11e41654e0f98ba 0x1744661875e9d63)) (q (w 0xd540334eb38bae 0x139c230865e86ab 0x2dc44714eb58a62 0x160275bc8db11ca) (w 0x10646d84eb98a9a 0x248275dc53109ce 0xc2c0654ebd8c0a 0x24f275fc2b50576))) (q (q (w 0x19ac31f4ec180ea 0x3b1600b802a9d87 0x155a763c5d1161d 0x14644914ec9947e) (w 0x3b3620c83d49d97 0x246a767c4ff122d 0x27143b14ed189fe 0x379c49c4ed38c36)) (q (w 0x22ea76ac90d127e 0x2c8c070486990d2 0x249449e89371daf 0x2fcc7284ed9928a) (w 0x233c49988b90ec6 0x249a76dc939123e 0x146448f4ed59daa 0x251428c89249dbb)))) (q (q (q (w 0x5c76684e69dbf 0x21546538b709dc3 0x3b8e486893f1272 0x32aa772c30d0569) (w 0x16dc7718ec99d92 0x3b6676c890a9dcf 0x3b62774c30d1c9d 0x143429585511dce)) (q (w 0x191475d83c51dc2 0x3aee2a68cf1065a 0x3b3600b8ecd12b1 0x2152626cc4d1275) (w 0x250c4a2861b130a 0x356c51f88449dc3 0x28fe49d89351282 0x186c49d88451281))) (q (q (w 0x23c423d88ee9dcf 0x3843ce8b709dd7 0x3bbe302893c9ddb 0x249c49c8a331219) (w 0x3bc60a9813a9467 0x3bce04180850725 0x3a75dcebb1d9a 0x13aa766c38b0712)) (q (w 0x394277ac18702fe 0x18744a14ef78d16 0x25e44e187db0c9e 0x28fc4a14ef98f22) (w 0x19342eb8edc947f 0x380c4644efb8c9e 0x3bf648a88dd1226 0x24f277fce590c39))))) (q (q (q (q (w 0x3a780c5b70b52 0xf52781c385070e 0x3ab4782c13b00c6 0x154404080170026) (w 0x28460208a109e0f 0xfe2784c6690c65 0x35c08e4f0b896a 0x249445f88e91e1b)) (q (w 0x3c3e485893d126e 0x3aec7088f07001d 0x27ee4fd8efe9e0f 0x3be43e989f510a9) (w 0x251242ace591dfe 0x161242ac85513f6 0x28fc42a8ceb0616 0xe141ae83c50a9a))) (q (q (w 0x1434708800f06fe 0x191475d8b5709ce 0x3c1c7628ead065a 0x1534774858290ab) (w 0x3c1c756832d10aa 0x1941ad48558aa2 0x13fc4a249fb80c6 0x344275dc91b147f)) (q (w 0x3b3c4a047d78fae 0x3be63f68d109d8b 0x24fa778c0ab1de1 0xef403e4f078c0a) (w 0x3c4e0e789709e23 0xaa78ac0110055 0x324c2734f17877a 0x3c6e18582b69e33)))) (q (q (q (w 0x3c7647b8d8511f1 0x3a841ea89fb1e35 0x126c4a7856f09a6 0x18b42bf87e09e3f) (w 0x1f478f849b129e 0x3c7e0bf8ef1077a 0x3c7c008800d1e09 0x14c432e852d143e)) (q (w 0x2154756817f1e32 0x178449b4f059e2e 0x324449a4f1f927a 0x1f6c31089091246) (w 0x3c863cc89790ea2 0x139a791c3b907f1 0x126a792c08516ae 0x3a82793cead1de2))) (q (q (w 0x3c9c25a84b71446 0x3a842628a1c9d43 0xc1c3194ea18cd2 0x3a842c08583098a) (w 0x3c9404286690a7a 0xe4c1c7828d0512 0x3a867828f171c22 0x3b9a1f9c3f30079)) (q (w 0x193c3fc8b491412 0x344364ee19dc2 0x2512773c52b0022 0x30744a14ee39dc6) (w 0x22f260ec8fd127e 0x282434586250d0e 0x307432787f90ffe 0x131c4e782e105ce))))))) (q (q (q (q (q (q (w 0xe3c04282890a7a 0x139c286865b0726 0x126c6ff86271926 0x18fc19e8ef102aa) (w 0xd7475086451d5a 0x1fa1c7cf171c22 0x3b821ddcb570776 0x1a1e286835d078a)) (q (w 0x1a1c1de8d191049 0x394462946878706 0x2d6c676857f1b02 0x1a2c3ed85530c36) (w 0x16c42ab879b12f2 0x25640088def0ef2 0x1e6e273835d070a 0x1a1c3cd8f110729))) (q (q (w 0xcb43228e11078a 0x3ab409c83bb09ce 0xe3e78b838f10aa 0x242a343c0850719) (w 0x2bdc552479b9d2e 0x307669382e0954b 0xf9423d85cf1639 0x24fc48689271272)) (q (w 0x237c64a88ca99db 0x3a5e2eb88f4992b 0x130c25e84c91989 0x13fc4de89149d43) (w 0x3422f8db49dc3 0x25ec1dd84e69e0b 0x2bde57b8d5a8777 0x1e042868a750f19)))) (q (q (q (w 0xa341168c3a9e4b 0x3c9e0328c3a845b 0x250c4a083971269 0xe3c649822c9e53) (w 0x324c79383d49e57 0x256c0088f190cba 0xe4c1c78e111e56 0x3c92793cf2b1c22)) (q (w 0xcc42764f25801a 0x119c78a4f2b8b4a 0x36d42738f111e56 0xe3c42a83d91dea) (w 0x324c79543d99e4e 0x3c9c1c7828d1deb 0xe3c32e8ef49e23 0x39ea77acf271e32))) (q (q (w 0x1fe457a8a591a32 0x3c942a48de50caa 0x119c74280110eea 0xd746498f2b0b9a) (w 0x21547088f050a1a 0x3c9c78c8f11071e 0xaea1c7cef507b2 0x16c454543d998ba)) (q (w 0x44007800d0ef2 0x21566f78b5b0cab 0x1ea742c6691439 0x2bc03d4ef58aa2) (w 0xae2788c18302fe 0xbe47394f158602 0x3c96146865e9ce7 0x3c9e47880d7115d))))) (q (q (q (q (w 0x244a795c2ff0571 0xc040654f2d9ab6 0x83a797c2bb056a 0x3cb448d4f3184fe) (w 0x11ec4924f2d922a 0xbc44b44f339232 0x7e60fc88f085e3 0x3b9a4b4c52d0979)) (q (w 0x14ac65d4ee7801e 0x3cde28c89209e6b 0x3ce61c285310021 0x3cd66658f350981) (w 0x3cee2eb85d11265 0x4ea79ec4ff1229 0x14cc42a4f3f801a 0xd9447b48558a62))) (q (q (w 0x3d0e1b288fa9e83 0x44a7a2c4a50e65 0x44e08b87e302ee 0x5de47d837511d1) (w 0xb927a3c1ed05c9 0x8141714f498ae2 0x3d242c282ff1e56 0x3d260c08ef08b0b)) (q (w 0x23727a5cead0936 0x7a465d4f4d86ea 0x3d3e16f82dd0072 0x3d464908f411459) (w 0x242a7a9c35f11d1 0x3d564928937150e 0x3d5e2738f4909d9 0x19827acc36b11b1)))) (q (q (q (w 0x3d2c78c4f5b8cda 0xadc10582ba9ebb 0x70415a4f5f93f6 0x125c7af83d49ec3) (w 0x3d762c3802b1eba 0x18027afc13500f5 0x2c546f746018102 0x3d962db8cb69ec7)) (q (w 0x3d9e2d28085046d 0x37bc6f283971d0d 0x23d441c88e29ed3 0x16027b6c5d71ed7) (w 0xae27aecf5d0a92 0x8ec185828f0412 0x161c75c81e500ca 0x134c32b8f3f07aa))) (q (q (w 0x191424d863f02aa 0x2d5c2768f570056 0x3c641c785310a5a 0x3b0c7ae42099eba) (w 0x8262a485810412 0x160211dc0a90071 0x154411d42098412 0x3b0e66f86449d73)) (q (w 0x20c5ab8f6f883a 0x8267ae820918ce 0x239a7aec2a30e65 0x53453c4f718546) (w 0x3dd61af88dc9ee7 0x2b442ab85bb0d3d 0x3de627f890e9eef 0x244c4878a8711fd)))))) (q (q (q (q (q (w 0x236c64888e29ef7 0x236c54388e29923 0x237c1af8c949efb 0x11dc6484c9591e2) (w 0x233a648c8db11be 0x2fec4644f7f89a2 0x91c3044f819166 0x2ba445c42478c22)) (q (w 0x14c45ab4f83923e 0xad27c2c4e909da 0x14644784f8785fe 0x7e659281f89f13) (w 0x246a7b6cf6d0c95 0x5f42754c399872 0x25144288d1089d7 0x3b2c4a14f8b91fa))) (q (q (w 0x13ae0c284ea9d97 0x23ba7c6c36511e9 0x23f27c7c8fb09fe 0x1d443e04be397c6) (w 0x3e4e05680389f23 0x3e327cacdff09d1 0x32ec1714f978bc2 0x3e5c7a04f999846)) (q (w 0x3cf449e4f978c9e 0x3e761b288ec9f37 0x24dc4928b271215 0x2e3423283d69f3f) (w 0x73c5b5496992d2 0x3e862eb8b2496d7 0xaec15a830f0195 0x3e9627f89369f47)))) (q (q (q (w 0x244a7d3cf791249 0xd7c4714fa99f4a 0x236478688f69f57 0x23b447a88f1115e) (w 0x3eb60d687e09e1b 0x37327d7c3030572 0x3d5c15b4dcd8b6e 0xf542c189fb061a)) (q (w 0x19827d8c2091926 0x2a641044fb38c4e 0x126c2b68fb29f6b 0x3ec4649802b1eae) (w 0x3ec6104838f1f6a 0x239449987cf11a1 0x2d5c0418ef09f67 0x246a7dacf571d5a))) (q (q (w 0x7b416e4ced99da 0x23a42eb88a89f6f 0x3da27dcc93711aa 0x3eee03e807f00f6) (w 0x16927decf570935 0x3d9c4a74237846e 0x20c4424853d0026 0x131427384ed18ce)) (q (w 0xf5403180651f7a 0x8240158fb11926 0x20b6042882c9ecf 0x18b47d8c54d0fc1) (w 0x324c2bf8fbd092e 0x826104802b1ece 0x27ac18184eb1e9d 0x11dc1f2847489d7))))) (q (q (q (q (w 0x248470188de9e9f 0x1a92701c91f1196 0x2ad44224f679b76 0x157e0da855e956b) (w 0x1ecc03f85490ca9 0xf142a6878d00fa 0x16040618c9318ce 0xac24d82090e42)) (q (w 0xccc19e8a4c8cab 0x1f43d982390b0a 0x16042a4854d0072 0x324c1ea8db500ca) (w 0xac1c78655092e 0x1ab22c2c2090e42 0xcf465b89790fda 0x6cc1998f0f1e02))) (q (q (w 0x3d9232ac7210aa2 0xf944c1876f141e 0x1d7c3b080190f7e 0x13ac32a87750f66) (w 0x296c39089690a62 0x1956286849b0186 0x15447718f011d91 0x3c642868c930caa)) (q (w 0x8240158721071e 0x13023afc585078a 0x14ac1eb84eb198a 0x13ac3af882489d7) (w 0x324c78c84ed0caa 0x296c1048585071e 0x13ae015849b0186 0x16dc23b8a110aad)))) (q (q (q (w 0x1d743ba87b30ec2 0x30c275857f0a9a 0x1c841e2849b14b6 0x13ae104802b0b0a) (w 0xf942e685b714b9 0x20942bf8de50cc2 0x1f43d9807f0032 0x1940d681c30eea)) (q (w 0x3c6415c8db518ce 0x189c3168c9307aa 0x16142758497098a 0x8241c783c50e42) (w 0x8d419d42098056 0xe3e26888d0846b 0x238a268cf7d11bd 0x17444a244eb86d6))) (q (q (w 0x195635089068b0b 0x1a8649c84eb1db5 0x1d7e56d85d113e1 0x23923c6c3530c89) (w 0x2ad44a0496986d6 0x139459f49799276 0x29365918a5893e3 0x24fc48389211e76)) (q (w 0x1fcc70f4a5d9266 0x23945fa8f3b0c22 0x29944724b3f927e 0x252617689489d93) (w 0x2484771c47b150d 0x3b227b2c9151266 0x3d944834ec995b6 0x19141e98e449ecb)))))))))) (q (q (q (q (q (q (w 0x3efe2e88db29c8b 0x3e5c3254fc18b52 0x242c7df89189f2f 0x13fc46e4fbf927a) (w 0x3f1623385fe9f87 0x4279ac4c51e69 0x33327e3c52b0a5e 0x3c047df4fc983de)) (q (w 0x3f2e57288d49f7f 0x33da7e6c4cb14b5 0x4ec7788cd300c2 0x8261de82089f9f) (w 0x236a7e8c18f12a1 0x23b4463890516d6 0x3f562aa88be9fa7 0x23f4789897f16d5))) (q (q (w 0x24e446b893f11d6 0x3d4e7a988fa92ff 0x3f5e46481cf11b9 0x23fa7eccc5d1f45) (w 0x2bec46f4fdb88ee 0x2f8a7eec8cb123e 0x2d243c34fdf86ca 0x3f8e6a1890c9fc3)) (q (w 0x447f2c13709dd 0x3fa67c88c209fcf 0xcd419c82850471 0x3fb620f80109fd7) (w 0x127a20fc41f00fd 0x340a397c4990e5e 0x130a681c0111976 0x346284fef9132)))) (q (q (q (w 0x4c420d806698a3 0x3cda7f8c4e909ce 0x270c4fa8edd1ab6 0xe041bf800e9e6f) (w 0x242c1f289249fe7 0x107e20f89589feb 0x23fa782cf0512f5 0x19327fbc90b09fe)) (q (w 0x175c2754ff99e76 0x32927fdc64f0c96 0x59c0824ca588ee 0x1a4c1a2416782de) (w 0x3ff60728038868b 0x2a4a73fc3431cfd 0x1fea283c5090a0e 0x3f6c30445098f5e))) (q (q (w 0x40065fa86089fff 0x22aa801cb2511dd 0x139a802c2f705f2 0x2a42702c7ab1c0a) (w 0x348a803ca0f13c2 0x9240a7844f0eaa 0x21144de89930866 0x27843fc8b491542)) (q (w 0x211632587f70f56 0x30ba4c9c4511a45 0x94c6e550098a3e 0xd2c61489509b97) (w 0x10742214c298d32 0xd40198568a017 0x403e2198556a01b 0x5222deca0f0b7a))))) (q (q (q (q (w 0x40463ef868b0692 0x155a809c22f00cd 0x17ac2b35015886e 0x147480441cd839a) (w 0xccc0989012a013 0x2ee41aa5013866a 0x11242b24355a026 0x314e0068c528893)) (q (w 0xeaa80bc2090885 0x216280cc08d011e 0x8cc006501b97e6 0x25ec4f4833b0a5e) (w 0x383c033501d8272 0x407e27f87c69c1f 0x109a810cc93093d 0xd347b0502380fe))) (q (q (w 0x409e0f18c22a04b 0x22c44783e5080d 0x211455250298122 0x221c48385e10c96) (w 0x14644804845902e 0x40ae00980ca954b 0xcd2816c47b11b9 0xd8c094502f850a)) (q (w 0xaa40cf8321064e 0x107462e40018002 0x40c61ed8568864f 0x3aa660c8ea912dd) (w 0x300c1e850339526 0x40d61cb89249807 0x22ba81bc3971231 0x56415b4fa19f42)))) (q (q (q (w 0xa423c415782ae 0x154c0d68b6ea073 0xbfc25e894f0782 0x40ee1ae8da496df) (w 0x191478d80c512b9 0x3e265928f88a07b 0x1676098859d1c1d 0x383e5928a7311b1)) (q (w 0x96e12f825b041d 0x83a81fc13900fd 0x7141488b4912ca 0x32ac342875f0ff2) (w 0x8bc551475f8b52 0x25ce4b98642a083 0x110421d8f57093d 0x190c31f835119be))) (q (q (w 0x159c134860aa087 0x41164be8b290bb6 0x3c0c008800d0f8d 0x115c6175047870e) (w 0x412e296865ea093 0xaf2826cd111f1d 0x413e1858117041a 0x2d0e09c8b431545)) (q (w 0x1f2828cef1093d 0x65400450538aa2 0x415e45d88e520ab 0x21067c788411e79) (w 0x60c0bf8fef09dd 0xe2c6f750598a5a 0x41761c48660a0b7 0x244c4878a5911fd)))))) (q (q (q (q (q (w 0x415e82b8920a0bf 0xb262b482c90d19 0x1cba830c4790ad1 0x40a444350639e32) (w 0xaa48195029912e 0x419e04b807ca0cb 0x13b2834c3c50e5d 0x2dac473506b8786)) (q (w 0x41be28d8478a0db 0x13a2838c41909cd 0x5fc7785051a0a2 0xd6a839c4e9093e) (w 0x13fc489507582aa 0x41e64bd807aa0ef 0x1f12836d06d1269 0x246449288e908f6))) (q (q (w 0x3c6482847c591f6 0x41f60bf8664a0f7 0x4560bc81830229 0x81e7cc80e9040d) (w 0x255270cc2a31c31 0x42061f5907f87d2 0x416e331828d20b5 0x23b4478896111ed)) (q (w 0x2042fe508391ea 0x2db47d950858106 0x421e18080f49f67 0x3e1a844cbf711a1) (w 0xf24832508b8382 0x23bc56f88f0a0cb 0x423e1af8d8ca11b 0x1bf280ac4332029)))) (q (q (q (w 0xe941d3826702c2 0x99e20e84e682c3 0x368a37ec15500cd 0xe2c33250918b9e) (w 0x42561c48664a127 0x1912343c0830d0d 0x4244489509796f6 0x23c482a88aea123)) (q (w 0x173c48f505591b2 0x239284dcda32133 0xd5c845509d85da 0x427e6f98662a117) (w 0x2312850c1951175 0x309449150a395ca 0x34441af871c984b 0xc8a38ec2a30686))) (q (q (w 0x1b8c0de50a58e32 0x429e3d487b68dc7 0x3d7e02f8f5f09d1 0x198c854ce291be5) (w 0x2d44a850ab8cbe 0x2bcc1f581d712aa 0xf3c1e485650ace 0x1b5c30b84a312fa)) (q (w 0x3f4a05ac2a308f6 0x3480f50ad94b2 0x1c3457a90aca15f 0x24542f0891aa15b) (w 0x249c2f08920a163 0x42ce44c84e68bc3 0x3d3447750b5897a 0x35866b0874a9e9b))))) (q (w 0x305285bcc471bad 0x2a9442250b9878a 0x42ee8598cca908b 0x296485ece050f3d) (w 0x36842a7823aa17f 0x860c5511f5e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,777511577262185825676904652828),(2,15089733908562725355524),(3,1153060607526346949),(4,84628017358724685541613588),(5,2194800032385321308686015562851482927395126465505192361988),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,963876983758012502),(13,106663500726277),(15,1243039678521843730),(17,23891640325),(18,188186834760201105790816354310),(19,1720444884026581023),(20,229253879095315),(21,14228693186),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,145138219417609),(34,145140366901257),(35,145140367032329),(36,1245321),(37,1376393),(44,15089778950057228369924),(45,130305819607204),(46,16980074605),(47,129207516225731),(51,13691617436),(57,14942214005766452543494),(58,8121049124),(59,1657384041399656481),(60,11437553330685045260313),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,1450155),(68,210015244607547),(73,4058747618660606189641),(74,202317388046415),(75,14295793811),(76,1712334),(80,1270064574820999191),(83,127242468005662085500534803),(90,1226688005017269344034630605483455217248813060),(92,1243008891927830546),(93,10256777031044749778962),(101,954848893111279762),(111,10256632915856673923090),(112,1612347497383649353),(113,10256777044239291965458),(121,819742003801809042),(122,963857191877664914),(123,963870386419859607),(124,117659959255191),(127,1333105624627839001),(135,196828621234214),(137,4381530377107664070375893198078088),(138,7969853728537095381128),(141,65798368007487139863547262943834980356),(142,3948067154218348781590),(147,3858156880637391879129872562009310750438457350),(162,4612230986421583872004),(164,1441185969646010397),(168,55616417571542299204288648),(171,12349350045),(176,3568263526443546791099684667418792828747341842),(179,10330604554030355259400),(180,17613853160288775911932482322849480708),(181,14647124667723489001476),(185,130869688371029469389119510),(187,9297996782744386895935),(189,14966595740),(198,479138343718855139320924615017064696954884),(200,1612358492768493606),(203,10805821596),(204,10805821592),(211,15679957665726782013475),(222,1315075283132653602),(225,94569275629730),(228,1612349146650714147),(230,1612358492499599401),(236,10846928735012546469922),(237,10847144907794660253730),(238,6004321182253668927820097734909960),(247,1035923583082487970),(248,1035927981531652258),(252,1720492717882990702),(259,576942324997288872463547310233),(260,129758010237125),(264,8560118009301034106919),(276,1342130966160039973),(278,8707921659766834151599),(282,1058450378587398298),(283,589330793994077818007768629410),(285,106663500767381),(287,22012264465),(288,114859537981652103437107245),(291,202317522141229),(295,130870204740245898366631972),(296,106663500726289),(301,6973698017312745242760),(307,129207516225741),(313,210015244574767),(317,1860056470931521615),(332,1657384041869320233),(335,11879694508),(336,11879678120),(342,1477228511432826888),(356,124834799207883084621340695),(376,4464575970687882510377),(381,195720318132297),(403,1058466322579955899),(411,1004406083547381919),(418,119997989021192406117449752),(421,307032101584110996091390001156),(426,9335110967619680190651),(440,118477608298068373619736582),(441,58829375569970),(444,210015244214303),(446,115463853326510728799469599),(455,96722699402059845588156448),(456,140754468716763),(459,8523849831),(464,1585318751250096177),(465,486435494503718932),(475,15384953893329838833731),(477,8634076146023091626146),(488,11953868503918762827842),(490,13691822274),(491,126457663250626),(492,112162736734356),(494,1540278906216013846),(502,12027664488512367419458),(503,12027736546106405347394),(504,6653437517734143567478510691098649),(505,968387732694122642),(508,117661570228418),(509,126457663250629),(510,77076917067184301919101074),(527,1148538315395580050),(534,896368328881499156793367478314),(538,202317522116677),(548,1612349146651041871),(549,1540292101295194191),(554,12618144951404268347417),(556,1827025),(565,193528073011232),(566,1585314902892421152),(569,1927017100693637863179502787624964),(570,26297162202974379978555414),(572,2089281327771555914135819929124868),(582,14757800630218742456355),(593,59379131383858),(616,103371644043195082955440182),(629,1035927978377003071),(643,14315236397884230467588),(644,3137899),(656,1540287703517159503),(682,51681945788441),(687,195724143591492),(697,100616455241791),(701,77077839584549566758051999),(706,1144052852139614315),(714,495455339551522886),(715,981897980142665853),(718,71637525768281903221538973),(720,1076489516310028442),(729,195720251088973),(734,27985420365),(738,16913375466),(739,9777125665127778091014),(752,9371999949412451016790),(755,1720444883825049647),(764,139654017663206),(765,112161730027669),(768,1144045712428351647),(770,23891632196),(771,76775976884360857431294102),(779,28991701042),(785,25233924151),(800,1153060606519386260),(808,1720444884026638395),(810,8633648241929775407186),(823,25233924121),(824,11807055747626371055648),(825,14499438098204019703812),(826,3023129),(827,14647012050793696116740),(828,14794586003383372529668),(829,14942159955973048942596),(830,1441182670104338464),(831,14794631044877875544068),(832,15089787958356128956422),(833,140754200363177),(834,572015983461122086),(835,113812272791734),(836,117110606168217),(837,3547457),(838,27716632626),(841,3252489),(842,3318025),(843,66526158331940),(844,14499483139698522718212),(845,14610163604140780027908),(846,14794640053176776130566),(847,188180185631299740482142339076),(848,628944270603886779748960108646),(849,14351918195407746891782),(850,1582216129875072045039775274549252),(851,14610172612439680614406),(852,1914088669464338473),(853,15827675751098868072515),(854,25502392380),(855,123313754401981196552126482),(856,118780282578426337146978322),(858,2285845),(859,3252501),(860,3350805),(861,3186967),(863,3252503),(864,1582161660512826952449269436645382),(867,3449113),(869,202317387866160),(870,3547417),(871,3186971),(872,3219739),(875,28454830130),(876,28253503538),(878,3219749),(879,3252517),(881,1841996439535001634),(882,16322195863432651591688226),(884,3252519),(886,6490995070208541894767465902563369),(887,122608164495519),(888,3449129),(889,3481897),(891,3547433),(892,3186987),(893,3219755),(894,112162871017627),(896,3350827),(897,28723265586),(898,3514711),(899,117571246064808974679588868),(900,202317522370633),(902,3449143),(905,3547447),(907,3416379),(910,563009331009085466),(912,16980476091),(913,981891382267494490),(919,136353804886212),(920,3416411),(921,27985068082),(922,3219787),(924,1459212463790161989),(925,12617964804669589348377),(927,3187015),(929,12064512921968861904900),(930,3318087),(934,3449161),(935,3481929),(936,3514697),(938,12212086874558538317828),(939,873800593164091450),(942,873790697559441448),(943,4746653355289385468459341755244638),(944,873787398353469464),(945,210015244607575),(946,1603418369159520364),(947,3449173),(948,11806488197316097802265),(949,3514709),(950,3383639),(952,3449175),(954,106663500726344),(956,1053948976305422442),(958,12876169661212082176004),(960,1144020968852832382),(965,3514721),(966,139104060137645),(969,1121496923871953046),(970,28254445676),(971,210015244476475),(973,12102199111828741521478),(974,3023207),(976,572017632728301606),(977,572013783833763913),(980,3383659),(981,3416427),(983,3481963),(985,1135013769598091388),(990,3023201),(991,873798394140835894),(994,124830888998110492875997308),(995,954869784503271508),(996,195720317870121),(997,465555464738499039330294547833959467057193),(998,1441184869865873447),(999,463903750927867945),(1000,1441184869328953369),(1003,196271215050811),(1004,1441184870067265577),(1008,101166345371796),(1009,117110337765523),(1011,12628761323979081256974991411682344964),(1012,8458651263486426340319734364782633),(1017,3137905),(1018,1603401321359818837),(1024,981891382267494525),(1025,968378385838825619),(1026,1441218405373280281),(1027,8043600154838470156311),(1028,100066833662009),(1029,9335119983614356635794),(1030,4686036004053235204121),(1032,4612172441276031369264),(1034,12617973923),(1036,1035932928931324066),(1038,1148548761762881719),(1040,1004420374849577106),(1042,9371950409822120460434),(1044,1540278906820091926),(1046,139652943757487),(1048,1144045712428490966),(1050,1477220814649892889),(1052,1720444882952609847),(1053,14631469181),(1054,130307900293339),(1055,1720477324451766366),(1056,14020660531782445645949),(1058,70730056225945233474142280),(1060,1004404981955256466),(1062,1630362445917511754),(1064,1144042956669296749),(1066,631425591512818687319546904644),(1068,210015244501051),(1070,128657491206250),(1072,13577560326557760356376),(1074,1004420376862851223),(1076,13577857607017073451032),(1078,972895730032459922),(1080,139652607492221),(1082,1053942376752324662),(1084,193141617527008043445176549380),(1086,4464575988282216300617),(1088,11437526295343385591830),(1090,115465033918152339079446559),(1092,12618144960200965808201),(1094,226505704210464),(1096,15436726471),(1098,981897980142665818),(1100,15436701895),(1102,210015244476471),(1104,572016533485109289),(1106,1441196415140692016),(1108,572017632728244265),(1187,12617809977),(1188,100066833408057),(1189,972895730301067417),(1190,544985588529823794),(1191,15705358483),(1192,14462598659850004201478),(1193,1582191371073917402547305542893572),(1194,2089303614319446410256819423412228),(1195,1720444884026351671),(1196,140202431078602),(1197,140203504918735),(1198,139104127639708),(1199,227056533954630),(1200,544994385696841801),(1201,2809977),(1202,23892107372),(1203,3383607),(1204,1053942376886517823),(1205,12819243180),(1206,1541626551262151142884897198227460),(1207,14351864145614343290884),(1208,196819762864166),(1209,1153060608734486715),(1210,93695551328666912121307177),(1211,93694961032856553415655449),(1212,9298276034508115968060),(1213,122060489056403),(1214,3481959),(1215,76775423657685629755785342),(1216,33249260347935453385998374),(1217,12617996332615760011289),(1218,3088741),(1219,23892369444),(1220,140754468577483),(1221,3137833),(1222,130306826412186),(1223,130305752391836),(1224,3121515),(1225,12175278980096028401733),(1226,12617678885),(1227,199018987479082),(1228,1342104578082299938),(1229,1121518367436087446),(1230,14497259667),(1231,195718774595620),(1232,3383655),(1233,136901479940246),(1234,12618036868861838114895),(1235,1477237308465422341),(1236,4685968450060233957431),(1237,3137879),(1238,13209409044479287640143),(1239,22079807544),(1240,27649843256),(1241,4464391319804625338390),(1242,3088681),(1243,3088713),(1244,1612349146651025481),(1245,1148538315932745878),(1246,208915598762044),(1247,3088753),(1248,3088743),(1249,3383679),(1250,3137913),(1251,572023680042254392),(1252,136904768684201),(1253,3416405),(1254,14315164335341316472836),(1255,100616656699542),(1256,25703686200),(1257,986406529182982294),(1258,1030031402612367521627907743794),(1259,210015244476478),(1260,210021687222334),(1261,1040432681274646678),(1262,1153058408234655928),(1263,1121523864994226360),(1264,3416445),(1265,3121529),(1266,1040453574143271062),(1267,118761551667395),(1268,1058466323385409690),(1269,136901949841558),(1270,186922815889413),(1271,544996034964029478),(1272,8670974137770540777659),(1273,139100973129882),(1274,227057674731582),(1275,227057674731599),(1276,25233924137),(1277,138552223965370),(1278,572023679438274616),(1279,572023678968512568),(1280,23891779620),(1281,210015244378174),(1282,21542936632),(1283,3088705),(1284,3449209),(1285,2629943),(1286,3514649),(1287,3416421),(1288,13171335596735547645977),(1289,22012305413),(1290,572023680512278584),(1291,4464535452037144838166),(1292,18858582072),(1293,1720568580225490976),(1294,140754200232119),(1295,113262516822174),(1296,210562785607712),(1297,127005875314838),(1298,3137657),(1299,69827109437502),(1300,1153061707843354831),(1301,1153061707843297487),(1302,210015244443710),(1303,1148521271623344282),(1304,196821105041446),(1305,13209012797539590586406),(1306,196821105041478),(1307,2916357),(1308,3136315827836806266900),(1309,1144019321196175518),(1310,1144036913717919911),(1311,139654889193557),(1312,1720444883556876367),(1313,986392784549527699),(1314,1261038683667202056),(1315,136904768684215),(1316,193529012420640),(1317,193529012363296),(1318,572017632728506441),(1319,14227791877),(1320,5),(1321,1616836251590639624),(1322,193520355319840),(1323,25502392379),(1324,1612349146651091017),(1325,14497259673),(1326,1144042963649347690),(1327,94569275646117),(1328,1724930340168548422),(1329,4685936913318104604734),(1330,210015244501047),(1331,210015244443703),(1332,1657454962382864432),(1333,1121523864993988761),(1334,210564866211899),(1335,140754200363161),(1336,140754200232089),(1337,210015244632119),(1338,69827109306430),(1339,1148521271623344298),(1340,544982289659494420),(1341,8121049156),(1342,968391031162069145),(1343,1148549312122437637),(1344,9372067505057135509588),(1345,70126220762173494508462216),(1346,3121273),(1347,12618036868861838114889),(1348,486435494503677972),(1349,8121057348),(1350,12617973797),(1351,195720318197833),(1352,1711563583819587691),(1353,14315015698961427202052),(1354,195720251088969),(1355,1261038683667218452),(1356,140204713124076),(1357,8539483772722273414750446920589334),(1358,17181941947),(1359,38387453335714659312222246),(1360,195721459228708),(1361,986391685037899923),(1362,117656267776072),(1363,1441182670775517215),(1364,495455339551580233),(1365,1396148323836420118),(1366,12349374525),(1367,1441185969377484837),(1368,193141617416390632146481496068),(1369,12987656376651138859040),(1370,68726657941564),(1371,17181941995),(1372,93694961019345754533543961),(1373,12349374485),(1374,66527701696548),(1375,2547993),(1376,12349243429),(1377,193520355319833),(1378,1423205656064114732),(1379,1612345296145539113),(1380,1724210337328127398455371941068804),(1381,10330361346455935025160),(1382,14497259724),(1383,16980082797),(1384,8120729636),(1385,14295400517),(1386,11807055678910048485432),(1387,27649736740),(1388,25703579684),(1389,210015244607582),(1390,140204713124028),(1391,544983389372350514),(1392,8121057316),(1393,1825610005947136739028914172723204),(1394,202317522370601),(1395,1441211808303480877),(1396,12617996332616565317657),(1397,3088727),(1398,1333096278779019272),(1399,423386199232135218),(1400,2810167),(1401,1612349146650828835),(1402,3449191),(1403,1616862092395864126),(1404,3137847),(1405,1612349146650828841),(1406,210015244574814),(1407,69827109437531),(1408,140754200223897),(1409,9150544430646875717796),(1410,196819762864198),(1411,9187446923243293974664),(1412,1144052860529213656),(1413,3121505),(1414,197369720045648),(1415,572017633064050761),(1416,2892119),(1417,1540314091997552710),(1418,23891779652),(1419,122060488761491),(1420,23892369516),(1421,25636626463),(1422,4058747618660606165062),(1423,4058747618660606165065),(1424,3456780219553411529659257856720847195212922884),(1425,197370860855383),(1426,210015244632123),(1427,1477237308465422404),(1428,3481969),(1429,69826169782345),(1430,572013783833690174),(1431,3023169),(1432,202867076669513),(1433,860289794953273506),(1434,210019539738734),(1435,180325611806790),(1436,195721459048521),(1437,1153061708111864030),(1438,981897980142665813),(1439,76775423657683425631649840),(1440,117110606332051),(1441,8670969634169906749587),(1442,104465886814358),(1443,188574767890526),(1444,3449189),(1445,202317387923497),(1446,1148557009912447198),(1447,1148520721598955670),(1448,140203706269759),(1449,1148556460089524446),(1450,8191322751511396016295),(1451,128656686538949),(1452,1153060607526346938),(1453,9408956492909703970936),(1454,1153061706769293471),(1455,136903627808916),(1456,210015244001311),(1457,1153061708312830127),(1458,122060489089183),(1459,11437247068867953836070),(1460,1396148323836420134),(1461,1396172513293557801),(1462,1053944575775555645),(1463,4746653366775915104572352520069272),(1464,1657393389530570825),(1465,1144036913717919918),(1466,12988048106798344429600),(1467,4464575988282216226838),(1468,128657827389637),(1469,15906717853),(1470,1040435979809480854),(1471,11585127268431583174682),(1472,1040435979876753577),(1473,563009331948642352),(1474,563010433809088560),(1475,981901272838471763),(1476,25502916733),(1477,6789163017631221293095),(1478,1148548761561784510),(1479,1053958869426741332),(1480,1058450378654703779),(1481,1720444883825385566),(1482,1720444883825385563),(1483,140202632265839),(1484,1148547113099706558),(1485,563016481123041336),(1486,210564866211900),(1487,14130629346660748550169),(1488,70729171056983362311127202),(1489,855787295844130979),(1490,128657088421972),(1491,12617996332614753345561),(1492,1058450378654703791),(1493,11437233557518980358191),(1494,1914073826997092360),(1495,11806479191216354689049),(1496,25301065788),(1497,4464503925738496786487),(1498,11437481256048577101871),(1499,1067481766225600674),(1500,1139539911093215405),(1501,1148539963388158127),(1502,75263528319747960587092117),(1503,1441211807900737568),(1504,129207516225743),(1505,1053937981793312933),(1506,11584825526706525061146),(1507,777497073694332478412865028122),(1508,24482445145825900224364548),(1509,972895727884877970),(1510,1148540514955976878),(1511,11437260581316170539046),(1512,139652608213087),(1513,119861129764959),(1514,1540282755714834454),(1515,23623090193),(1516,981902380738797652),(1517,12064467880474358890500),(1518,25703366706),(1519,4685896378171135549490),(1520,28317832031714857941190544562782150670487830790150),(1521,1144016572148334655),(1522,2686983),(1523,10219838514597906743300),(1524,15121510078609214046209153087049875460),(1525,1153058408100192409),(1526,210561980129335),(1527,202317387866153),(1528,11437553315291949621270),(1529,3137857),(1530,15704342609),(1531,202317522141225),(1532,15121652085187000624538223610226065412),(1533,175925887311897),(1534,2679109),(1535,968378385838825625),(1536,1441218405373280297),(1537,13958476171879350677861852166460932102),(1538,2089281327771039405301756061679620),(1539,229254281846834),(1540,999917878961954969),(1541,999917329071923353),(1542,1657384043681734697),(1543,569483248557709473859642834972),(1544,1153058409375523029),(1545,1657394489109340233),(1546,136903627808964),(1547,1121514519010205719),(1548,14351949740946371952644),(1549,1769961385753706500),(1550,7822248250200741413016),(1551,24696963149),(1552,12101424440460393652249),(1553,113261375971486),(1554,15533275520426828275762),(1555,6198790603742216781847),(1556,29231415499001094665654242567843471907301810552836),(1557,1540282755446382614),(1558,1603340846676647972),(1559,210473382429295761660389146628),(1560,11585406543835483824178),(1561,10920972421984172711972),(1562,1333096278779002897),(1563,69823657405488098287272086),(1564,1144031967324389459),(1565,71939794188730202729169068),(1566,1540300897388240918),(1567,12212095882857438904326),(1568,1477227411921223688),(1569,1477290084553793604),(1570,481941790480973874),(1571,1121518367435841689),(1572,1540282755445907475),(1573,1121515618521759768),(1574,9150639029325103300719),(1575,846835010684043062270151082008),(1576,1117005968963780728),(1577,927837192025522216),(1578,1153058408100200601),(1579,118478235595455469220659206),(1580,208915598368813),(1581,6369374840931900075437192479227932),(1582,13691756731),(1583,2629947),(1584,855785096552505507),(1585,1042420776643620464532289560601),(1586,193520355352608),(1587,14698496159),(1588,1657385143193149513),(1589,193520355377181),(1590,193520355319837),(1591,10773362440047520178213),(1592,13691838661),(1593,24696963117),(1594,1540282755446382662),(1595,196823789592679),(1596,2809863),(1597,423386198426435591),(1598,2810185),(1599,8191313736063253135377),(1600,1540282755446251587),(1601,11274952744),(1602,202317522141261),(1603,118211795427476),(1604,10256777031044749778965),(1605,1540282755446284355),(1606,1582191376212774491127563522457604),(1607,9777116656828877504516),(1608,12102100057927719616566),(1609,1663173),(1610,767592345487607844760214749240),(1611,1441185969377509401),(1612,1441185968840581145),(1613,210015244607550),(1614,188022327492615),(1615,228705801437264),(1616,210015244214319),(1617,24696963089),(1618,233653603762249),(1619,3023205),(1620,69826169782340),(1621,1720503715952058462),(1622,954819751690534983),(1623,1896075923175432265),(1624,99135717629538678218235929),(1625,954855485818429480),(1626,2810137),(1627,195727567003756),(1628,8486506695384983183510),(1629,113261375897751),(1630,9187518980837935972488),(1631,11437233557518980341782),(1632,14462675234789779685392),(1633,15503343722),(1634,100065961246871),(1635,1148544913002586302),(1636,8744810636617775857818),(1637,1121518367436087494),(1638,136901949841574),(1639,1342104577746755623),(1640,66527701835817),(1641,851282594758877330),(1642,563006582230016041),(1643,104466155413658),(1644,9371630605862884007959),(1645,20871528498),(1646,210015244443679),(1647,16980213949),(1648,2089303612203088261587729672962052),(1649,31133049957880832020783129),(1650,188573156950054),(1651,3800421137436423536662),(1652,1148547112294277310),(1653,117110606332057),(1654,76775423657701024931496030),(1655,1720477324451766359),(1656,14698537114),(1657,14698160284),(1658,1724175665335251888982071854546948),(1659,1121499672852316308),(1660,1153058408301404313),(1661,2695489),(1662,1747420847360221218),(1663,210474893512765293103008497668),(1664,172881721370077443080520467728866985689092),(1665,8486502191234995830942),(1666,66524614721561),(1667,6789090951241090211863),(1668,11437553313642615029798),(1669,151103483226555375015700246368043690672132),(1670,4685968447312394436646),(1671,68727597793340),(1672,208915598770235),(1673,111232612872291133767958575),(1674,119988322769652000655196164),(1675,25636626511),(1676,9187446939738250166418),(1677,175926021652509),(1678,1441185969377509405),(1679,12617996332616565317663),(1680,13245014476742516326422),(1681,12175256455500821782597),(1682,544983389372465174),(1683,954864287079399575),(1684,93694038668630720082337817),(1685,93696436745360302324047897),(1686,199020128329770),(1687,12617982821817683206169),(1688,1121523315305283753),(1689,25300926532),(1690,544987785875390520),(1691,1148547110146531482),(1692,1144045709810909342),(1693,1612349146651156559),(1694,22971214066318568870453252),(1695,1058450378587496602),(1696,8781695141206178521257),(1697,202317522083888),(1698,202317522083881),(1699,12685025454),(1700,139100771614868),(1701,1540278907021344790),(1702,3800421137436624863254),(1703,188022595969046),(1704,101167351193623),(1705,1720444882751512638),(1706,24482555826290342481674244),(1707,1540300897656692758),(1708,195717969240100),(1709,1720444883825385534),(1710,1148536114761744543),(1711,207266465407038),(1712,180875367620644),(1713,104465885880343),(1714,188022595969094),(1715,1540287703517159497),(1716,1720444883825287255),(1717,117658147291287),(1718,25502392365),(1719,8120844338),(1720,1720444884026613847),(1721,117111680155796),(1722,14497259677),(1723,15906414786),(1724,207265324695632),(1725,51512250320768887432064321741725777961),(1726,633902377031177381451582865554),(1727,963875333819523218),(1728,927837191354384408),(1729,981901827359596693),(1730,66527634686008),(1731,1032561981787847661557481783300),(1732,767598993546580010801077567526),(1733,970660447901263577446470516742),(1734,927841590474686518),(1735,195721458982985),(1736,120410952949907),(1737,544996035299573801),(1738,136904701575337),(1739,1148547112495464623),(1740,2555858464789129534723152861593606),(1741,14130777950603501297690),(1742,130306423758996),(1743,112162736898212),(1744,8486331036854419472534),(1745,199018987479114),(1746,139100973129898),(1747,1153058409375260841),(1748,11073953900),(1749,534854781291855223646099546248),(1750,1941701),(1751,136904835907769),(1752,1671365),(1753,60480387981385),(1754,120410080764051),(1755,11073953899),(1756,12348530725),(1757,1720571878760570927),(1758,23019012146),(1759,195720317820963),(1760,1153058409241051304),(1761,855785096552456355),(1762,1148538315932745751),(1763,103912238424172),(1764,193132550251319538200571092998),(1765,11476992165),(1766,68723436609577),(1767,92919739654292),(1768,117109331099801),(1769,210015244574799),(1770,1441220604195168297),(1771,69521056876091378421235864),(1772,2251602507345979762456020117405700),(1773,118209782268057),(1774,1148520721666203814),(1775,11437553315291949621286),(1776,103372529658065006959230998),(1777,9150409311109021220904),(1778,1035941175671111782),(1779,3948067154218348855369),(1780,131405465313438),(1781,23892107389),(1782,70124745022643199228035208),(1783,1135020367473262716),(1784,465523393665051477905710066944645456330756),(1785,1076488969238724799),(1786,463922444504834121),(1787,1153061708111470767),(1788,1153061708111732943),(1789,855785096552505513),(1790,1441220604195168281),(1791,102265051635863),(1792,4058770141606545367113),(1793,70730646913600100204798038),(1794,15385584476995955048555),(1795,572025879535648827),(1796,109414797284651491606233195),(1797,24482445145827549491806212),(1798,27985420347),(1799,1720477324451766382),(1800,14698406047),(1801,1148544913472209071),(1802,963877533245440151),(1803,1040449724174753967),(1804,421970241644703555866608611577192878489604),(1805,927843789497942074),(1806,76473302905775407435628702),(1807,1720444884026638391),(1808,572013783833624614),(1809,1121496923804844179),(1810,819742003801809045),(1811,206724830511158),(1812,131406539481295),(1813,76473229060259465408258235),(1814,999919526887129244),(1815,127004868493352),(1816,8818471513222290849942),(1817,130304745775252),(1818,136354945187960),(1819,118211795779737),(1820,8781695141206715383966),(1821,2089298664070889265111775794298884),(1822,1396185707164540963),(1823,963862687354896441),(1824,8043739786223094579355),(1825,145655974592827369775372087065332959723524),(1826,76473265913203121821540508),(1827,139101912670395),(1828,77077064627628292944658578),(1829,65893504672012992762839186),(1830,1153061707843092655),(1831,103366442426531),(1832,175926021529625),(1833,128657222639702),(1834,1148544913472151727),(1835,1053925883809447993),(1836,100065759666233),(1837,1067465274155147428),(1838,1153058409240920217),(1839,1058467972921122988),(1840,9187546020030839234732),(1841,71939794188730202393526444),(1842,9408807858725817925782),(1843,1148519072331587750),(1844,1148544910922014895),(1845,64079857598088279416283282),(1846,15503384722),(1847,104465886994601),(1848,8560118008201522495624),(1849,66524614565913),(1850,1148556460089393342),(1851,200564724659903718100427653124),(1852,589329282357246511595123884182),(1853,963883581633183830),(1854,8523364145386782736542),(1855,563010433809080361),(1856,127006345191593),(1857,999917328065290387),(1858,1144052860529082551),(1859,1144027566728003710),(1860,9408807860375689478291),(1861,127008022913175),(1862,1040449724778561682),(1863,1148518521434792083),(1864,130307832791211),(1865,1148531167764930743),(1866,855784546259771542),(1867,1035930177400332346),(1868,7895751459581511270441),(1869,9408879929516747178130),(1870,127005808017462),(1871,981888635099136155),(1872,9187478466035421986971),(1873,53170762860096022305413001884616146948),(1874,846777896626626708),(1875,14430150809),(1876,1022656043621925392297821782020),(1877,122060489056415),(1878,128657558904986),(1879,102815747006615),(1880,3456755715068729765043245875887660757487321092),(1881,873787397950660719),(1882,140754602909903),(1883,13577857607019086716982),(1884,129205636620437),(1885,139654889898110),(1886,1603410124566347844),(1887,7822266256902535217298),(1888,1135035757280305188),(1889,16980476108),(1890,138555109834872),(1891,572016533485314121),(1892,1720503712730832990),(1893,1144050659156230239),(1894,1148531167496429731),(1895,136353669947512),(1896,139652204839037),(1897,69827109412951),(1898,76775423657701019159871570),(1899,572015983461064777),(1900,9372081025208846827644),(1901,628944270603886772051304562750),(1902,1035945570563047519),(1903,1144052858179518559),(1904,1711496515489341500),(1905,12618036868861838139465),(1906,136901815509156),(1907,67405695090315592111341726),(1908,136901815509155),(1909,963886880972759098),(1910,563008784206323785),(1911,1603420021513486404),(1912,102265185853589),(1913,139651869827258),(1914,129205636685970),(1915,238048428498969),(1916,233104854581307),(1917,1720501515855061054),(1918,70730646904592900950057044),(1919,206720401080441),(1920,16913350765),(1921,1148531167496462499),(1922,986391134409572499),(1923,1603421121025130564),(1924,1144052860529082552),(1925,1004422027741290690),(1926,579425459516230042974474190906),(1927,623992510446745258648289640542),(1928,873803341943267476),(1929,1612347497383387177),(1930,100616321048724),(1931,1736901),(1932,14899962053),(1933,103365435662484),(1934,9150639005131887558712),(1935,9298212981914779746415),(1936,107905780021611781188780088),(1937,117661570228421),(1938,1153061707239121071),(1939,7896044216645155479575),(1940,1144052860462088312),(1941,100616656683156),(1942,115461787773155301506318398),(1943,7822266264599116611730),(1944,57732997076640522871013512),(1945,1135024768069632083),(1946,75263712913305982071062686),(1947,15238064573655093862462),(1948,77077249234685017944711326),(1949,128658296529007),(1950,128657088553066),(1951,7600896323567142273179),(1952,1053944575909773375),(1953,1135009369202589759),(1954,1878053277254696983),(1955,1040435979809579158),(1956,122608030015637),(1957,70730388681719761126072506),(1958,7822257256847622438975),(1959,3800421137436625109014),(1960,14094366432287129591914),(1961,1135009372893577279),(1962,103372455772009514413047890),(1963,120410080755861),(1964,837769594772381754),(1965,1148556460089524414),(1966,229253677801527),(1967,1058467972920918175),(1968,103366442459305),(1969,13135216800848674013252),(1970,103371791689222866774868062),(1971,4259929638372363518329334689455885696635027460),(1972,9372081023008212631710),(1973,115460902113240587350884446),(1974,14094348402495188885598),(1975,1139540463869190347),(1976,1116992771199557683),(1977,544982289659494429),(1978,954863182198333499),(1979,7220837423361601242986404535992324),(1980,117661972275286),(1981,103371644043211575629873234),(1982,103371643899031515898200118),(1983,96722551828105056888487968),(1984,11806871062664293548092),(1985,846820508001719015980996902967),(1986,1148546562538381466),(1987,103366375317668),(1988,14094276344897459830879),(1989,14020669548878781431934),(1990,1035930177400258623),(1991,138552693702714),(1992,3023177),(1993,106663500800151),(1994,999919526283018391),(1995,14094366441083222614110),(1996,7600914343464887763102),(1997,138554170310762),(1998,102263104798783),(1999,12102199145917762732100),(2000,14094150225416195727384),(2001,9187433415193459392658),(2002,138553900974165),(2003,138552828133462),(2004,138553901875302),(2005,1035927976698961979),(2006,101166345396372),(2007,136901479956628),(2008,127005942415508),(2009,579425458483194352749836582971),(2010,1053962722549907605),(2011,1040435979876753583),(2012,9298194941130742685820),(2013,9372081023007407227026),(2014,986407079945781434),(2015,1135035763185934460),(2016,69826169708617),(2017,116560447381558),(2018,1144045712696926382),(2019,1004423127856865454),(2020,75264118629069118711857314),(2021,13577938637723626487916),(2022,16711852185),(2023,9187316307309093937298),(2024,14462598659850205528070),(2025,11438017255881013788744),(2026,9297843628469004083241),(2027,7822239234750920949799),(2028,75263454609335058303254674),(2029,14227767377),(2030,108207347321653604620550230),(2031,1144016572147818555),(2032,2924897),(2033,1657464309305688112),(2034,999919527357014175),(2035,67103463590368790980288686),(2036,13614057454504576884761),(2037,8633923006041897058458),(2038,986399931912011934),(2039,1035949974515966102),(2040,999919526887252140),(2041,927846539149631651),(2042,1135024762163880007),(2043,16913170504),(2044,1720503715952058430),(2045,1720501513707577438),(2046,873798943896707223),(2047,1657441218487746644),(2048,1657453313115652202),(2049,14094267337698205089876),(2050,92369178271801),(2051,229260523446379),(2052,314465485102856119571089244164),(2053,8707921669113823994052),(2054,24025817095),(2055,23891640397),(2056,1697925783156621341),(2057,8670956115124821655739),(2058,2916429),(2059,8707912661914569253066),(2060,175926021652497),(2061,176480139853883),(2062,8670956121172135600275),(2063,954869784503271549),(2064,14295851156),(2065,8633995072433504403602),(2066,102816686645417),(2067,927842139895029918),(2068,180335343747089),(2069,954852741670437013),(2070,954863182399823926),(2071,846779546028302490),(2072,196825936879654),(2073,562160594742472112168636382775622680756228),(2074,1135024762365206614),(2075,1135023662853578836),(2076,69288098578951299164379678737409638404),(2077,139100771663935),(2078,1139539910958850201),(2079,8080606256072827879579),(2080,8670956106328527184019),(2081,140754468692181),(2082,233653469503535),(2083,77076843347766401886961748),(2084,2251582700304170604750904320114692),(2085,1153061708313092311),(2086,14020660519686072410220),(2087,70427898832761641369804948),(2088,8191340774156578275486),(2089,129205636817042),(2090,693311106394170870723267461140),(2091,693317152056286612000097107988),(2092,9408875425917119750303),(2093,633902378433350628878411292796),(2094,1153061708312797359),(2095,13208904702352306323540),(2096,59485042092703966200079543612297314308),(2097,1117014768077160661),(2098,562160594742479539809130394510300282929156),(2099,959374485789991074),(2100,136353804886085),(2101,14698438810),(2102,93700901641122298884218921),(2103,17115737490068282096683381142187016196),(2104,122060489220301),(2105,8191340774156578316474),(2106,1135011022429847707),(2107,126458065297510),(2108,8191340763710613635231),(2109,999919528095203486),(2110,1148548761762652315),(2111,2089303614319630877697556518928388),(2112,255041944849050332702051532804),(2113,8634112172070592782394),(2114,131407344877727),(2115,7896039730094670012562),(2116,13577857572929394262096),(2117,139100503253161),(2118,64685353606605968733831218),(2119,7600878309168632029243),(2120,13356478653835424464970),(2121,1148548761762848927),(2122,1148548761762848943),(2123,139103925928093),(2124,1035945569489346646),(2125,13356478654934936109130),(2126,1053942376483864633),(2127,77380661371302828291375310),(2128,128653061865505),(2129,13577641400147280494650),(2130,15495544278082228994074),(2131,3023211),(2132,8818597636004707524799),(2133,9445881512302567211227),(2134,1042415033175926575561102385239),(2135,64080669371927710689116285),(2136,9371999948312939389012),(2137,126458737156295),(2138,1035949974784508119),(2139,5050889510830653253917221825347748),(2140,136903627808837),(2141,9187514498682141204693),(2142,13245762164445647061099),(2143,549711570743514216219709988937),(2144,9187537021075975495848)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474264,get4 s2474264 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474264 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4302861cea109d1 0x42cc86150c18606 0x32ce65988caa167 0xad405881b51471) (w 0x44a51cc3cd056e 0x44e063830f0996 0x2aea861ca0b16d5 0x335446e4abb836a)) (q (w 0xfc5c550c59192 0x101c2b486cb036a 0x1d3457a8b291402 0x34443f587ed1692) (w 0x23fc23b85b707ca 0x1f5e3eb8b389403 0xc347bc84ff1401 0x2ce62c085831f1e))) (q (q (w 0x155c52c824b1bb1 0x1d2450789a1133e 0x3e7c28b851b0e96 0x20cc48583cd1bea) (w 0x2e2e49288a310de 0x23f259ccb391232 0x39fc4644dd9872e 0x2b943ce8afa9cff)) (q (w 0x246c3eb890c9f3f 0x268a3ebc5b7072e 0x431e1c58de91976 0x20c1028ef11e55) (w 0x22641eb89a309de 0x153c7dd8e8301de 0x2432864c5810aa2 0x3aea865c91b079a)))) (q (q (q (w 0x8ec3f050cd872e 0x37e41468d02a19f 0x198c855865f20b2 0x41662c090b50c4e) (w 0x42da868cb39219a 0xa8c68050b78606 0x20cc47d90c911d2 0x41644a285d710de)) (q (w 0x160c7df890b03e6 0x416486889451232 0x29644874b399672 0x2bdc4b84d0195ea) (w 0x268c4f581c506ba 0x294e529856495ef 0x416646e8fdb1351 0x23ba776ceed121d))) (q (q (w 0x3bb447f50c9a18a 0xf0c2734eed922a 0x434e2a88fbaa1a3 0x435679d85cf127d) (w 0x198c32f86871be5 0x153c04b90d2a1af 0x435485f50d39e32 0x40d286cc90d124e)) (q (w 0x436479d8845217e 0x42ec26b8a5d1db2 0x21162c08b3921a6 0x25c2a7807b20a1) (w 0x189c3314ed98aa2 0x211478c849920e6 0x3f72422cb390b02 0x180259ccaf5215a))))) (q (q (q (q (w 0x175c4a246018106 0x3aec8668fbea15b 0x130c7418038a17f 0x17c27388990aa2) (w 0x128e1e684a2a19b 0x28d2500ca0111dd 0x249486cc3e51646 0x101a86dc90b128a)) (q (w 0x2e3c73f4f919f22 0x39fe4228fa8971f 0x3cec23b8e05193d 0x39fc86989051266) (w 0x211449b85b71272 0x327e78c8ed8908b 0x189c24c4ed99cfe 0x21142c08f192156))) (q (q (w 0x2c92422ced91cfe 0x32cc46185d717da 0x329c2ac4cb391ae 0x24fc2d48ae51cff) (w 0x42ae2d488a09db3 0x3e52869c5a915c9 0xe427cac42700c6 0x211485a90dd8c4e)) (q (w 0x402c76150df8b02 0x17044b28e5aa017 0x21404c900b0b4e 0x268c66681830726) (w 0x2d2457a8567038a 0x43862eb8b250ff2 0x28e4133c26719bd 0x28e64868c391236)))) (q (q (q (w 0x23bc47685191be9 0x28e487090e391e2 0xac4228581061a 0x28e62c190df00be) (w 0x43864868db31235 0x2a944808cff095d 0x2a546df82210ab2 0x403482f8567132e)) (q (w 0x1dc457a87ab0046 0x2c943fc87f71692 0x2bdc06690e30b52 0x435452e85a921c2) (w 0x7cc86f8a3914bb 0x160251cc5810b06 0x33fc36c4af7a166 0x155c125819d0546))) (q (q (w 0x2d241e6899f1922 0x420461550e18e9a 0x4384552890111b6 0x417c2b28567146e) (w 0x1dc457a9029201a 0x2c943fc8b490e9a 0x293447650818bae 0x29362eb908111e2)) (q (w 0x28cc2b282c315a9 0x283c4d0868b0aae 0x11d43a587490ea6 0xf341f28477166e) (w 0x30e448d88eb17c6 0xb0e5268927121a 0x3f40c481111171 0x151c058803f019a)))))) (q (q (q (q (q (w 0x1e2c24a8409187a 0x1ff43b3874d0ee2 0xf3423b847b0ff2 0x241448f8edd1df6) (w 0x244c49c836521be 0x16041818a3911ea 0x11d60f982c281fb 0x151c058803f1a0d)) (q (w 0x10247c18a39987a 0x1d343b8878b092a 0x28b43fc87fd0ece 0xdd41e6847708f6) (w 0x238c482891f1dba 0x11d447a89131272 0x3f42c1830d15ee 0x417a07ec8450b02))) (q (q (w 0x1022526c90f1646 0x1dc43c584951472 0x3b223b3c7670e9a 0x3cec59c87f91f12) (w 0x2bde1818dd69473 0x198c5a68ab72151 0x3f442285810cce 0x8244ae8fb481fb)) (q (w 0x126c274849902a6 0x211407e8b590c4e 0xbac5d740fd8b02 0x13241888634908b) (w 0x2ac0a980ca9647 0x3ebc0e090749a0f 0x13a468382b9056e 0x18d426490b31f13)))) (q (q (q (w 0x211446e505f81fa 0x1fc43458f891eea 0x22cc1a185b70c76 0x4322422c4ff11de) (w 0x243c7768a012182 0x3f431a84c91226 0x244a422c84509fe 0xc0c18684ff2192)) (q (w 0x1a2c6fe4845908a 0x13245c54f898fe2 0xcfc6475075926e 0x2e2c49b50a9808e) (w 0x2e2e422891920be 0xd7c82fd0c31ca1 0xc3c47488d5117e 0x24dc5c58303061a))) (q (q (w 0x2ae2422c84511f6 0x18c255cc2a305d6 0x40dc48d4b8b8606 0x430e1878634a06f) (w 0x2ebc864ca0b1571 0xbac48788dd1166 0x2ebe7ba88dd1166 0x199286fc35f1159)) (q (w 0xa6c69e50e18d0e 0x169c30450e59696 0x34062eb8d00a1cf 0x4a2383c4870e0d) (w 0xc0c86b50e98d9e 0x3f43338631156e 0x16a46d950d7908a 0x3bf677e891aa1d7))))) (q (q (q (q (w 0x244c48d90b11499 0x22b483f8566949b 0x11d451c507f9172 0x43be21d85c8a1db) (w 0x23ac1518cdb1571 0x249c47e88c11872 0x191487784e699b7 0x2ae446e50ef908a)) (q (w 0x2542878c90f1166 0x19cc22a85a9208a 0xaa415588ad11ca 0xfac1f486d90546) (w 0x2d2451b877108f6 0x43ce57a8a35006a 0x237c45a82eb0ed1 0x2ca465190f2a1eb))) (q (q (w 0x43de7c188e2a1e7 0x43ce23d90f31dba 0x43bc19e90f121ea 0x1ffc38687710d16) (w 0x3cec59287f90ff6 0x1d8a877d0d719b6 0x236447b8519173e 0x2e7e4788eeb115e)) (q (w 0x842879c77121e5 0x247c7018a31061a 0x1fe457a87fb21e6 0x43c4130825d164a) (w 0x1fe4032870d1d86 0x3cec5cf8b2521de 0x211486b80fd19b6 0x2e7e0d682b88423)))) (q (q (q (w 0x139c68383c30aa6 0x846108830309d2 0x6fc66dc3c30aa5 0x42cc1818faf0572) (w 0x84427484e71a0e 0x43be68384e88423 0x43ce49c847512fd 0x43b642290d721da)) (q (w 0x238c592847b17d9 0x43b447a8913123e 0x435c42290f31e76 0xa7414a8dc897db) (w 0x145c28d87bb1fc6 0x11dc6768a5315ea 0x24342e783e501c2 0x24e443988a7127e))) (q (q (w 0x3b5c4764ced924e 0x29726e4c8f111ee 0x11ec32a85a91142 0x240232aca4d06ca) (w 0x195449088a1a1d6 0x19566e48f3b149a 0x293649990eb1209 0x3cec32a8a5d9226)) (q (w 0x3ec86b8bed19da 0xc3c53546558422 0x3f4108865517db 0xe9c72890a88423) (w 0x1ca427e81051a36 0x35c388870d141a 0x2f8c4758ab905d6 0x654453883711fa))))))) (q (q (q (q (q (q (w 0x28cc6858a588cab 0x283c4d0899f0aae 0x145c28d874b0e92 0xf946fa83cd166e) (w 0x229c486850109fa 0x246c49c883710e6 0xea2685d0d7124e 0xa54822869b049a)) (q (w 0x1b641548ce10cee 0x41fc0ca845501a2 0x12ac52883eb07d2 0x30f427e850117ae) (w 0x327457a85d70a32 0x1fe43fd877108f6 0x1ffc34587fd0f16 0x1b62126c5d7164a))) (q (q (w 0x307c19f83411592 0x237c87a82a315e6 0x93440f888f10b6 0x2bd4594868b21e2) (w 0x1fe43fd87ff0e1a 0x9362eb8b251fbe 0x341c20e8cdf056d 0x84418184e909ce)) (q (w 0x1dc47c14455908a 0x3b7447187f908f6 0x93477d8913123e 0x435c68584551fbe) (w 0x236c454908088ab 0x2bec6484ac98bae 0x2b2468082c3079a 0x2c943fc874d15ea)))) (q (q (q (w 0x40f2161d0e30bae 0x115416190c104ce 0x84486b8d0b21c6 0x1d9c3fe42c3908a) (w 0x3bec1e6830f0ff2 0x241422a847708f6 0x244c48f8f8d1dba 0xb0e68582c311ea)) (q (w 0x84416190cd2165 0xb0e28c8b928423 0x178c22ac1d70acd 0xdb42f586528bc7) (w 0x12ac28b84168ecf 0x159a355c7050d56 0x39c20e9c5db03a6 0x21166e181df0712))) (q (q (w 0x2b26046808f0759 0x342e6178d150d4d 0x92c33e85430c25 0x150c1d54d158486) (w 0x25440e9896e8a87 0x348a0e9c6991526 0x118c7854d238856 0x10ae21589929b93)) (q (w 0x39824c9c3151fbd 0x61c79c4e6184c6 0x3c2e2b090d49daf 0x139a677c31519dd) (w 0x3c70e4f398a5a 0x3e0e14690c69c3b 0x39e2320c0650c81 0x7469e4e799976))))) (q (q (q (q (w 0x3d2e7a584989a7b 0x27da67fc02119fd 0xc2c10345278a4e 0x27de0478d8a840f) (w 0x19a6c5c2f71d31 0x3bc40a8459d8b3a 0x2f1630a8bc482a3 0x43923e5ca870f95)) (q (w 0x40646144e99803a 0x37406d8eb09853 0xe2470b4eb1859a 0x34f60468d3c9c2f) (w 0x81a6c9c2f71b25 0xba437642079cde 0x12141f48aee8ddb 0x151c5858d1095df))) (q (q (w 0xc1c26786329617 0x3f8e2e789149fbf 0x16562e785a90b29 0x236a83fc00f0f8d) (w 0x3c3ba50819bea 0x231a854c00d0022 0x43aa863c8db0f9e 0x4483f50cd8b9e)) (q (w 0x37d4854507f801a 0x435e6ec88faa1ab 0x1fdc77188591219 0x11ec38187330e0a) (w 0x368c2d984129dc7 0x439673790c0a1c7 0x2ebc862830b1401 0xe248724a01921e)))) (q (q (q (w 0x14c483f8eed1402 0x1652500c2110a66 0x243c47f8fdb07ca 0x24643338ab7122a) (w 0x340447f45959402 0x246c28688590ff2 0x268a2cac2110b2a 0x3f0a500ccbb1846)) (q (w 0x2ebe7bc8ee30546 0x2514485847b14c5 0x14344c98baf124a 0x2ebe66a88ca94c7) (w 0x26b43e58aa70b8d 0x1bcc4be87050e52 0xba438787110e1a 0x171a3e5c29d16d6))) (q (q (w 0x2ae42ec8043031e 0x1e1c58e84070a8e 0xf9423b874f0e26 0x242c3b987770ee2) (w 0x11ec13287cb1eaa 0x228c4378def11d2 0x24f22e3c4ff124a 0x1dcc4be89712182)) (q (w 0x27ac0e280cd095e 0x11ec1c48e6f199a 0x171c27f89251bde 0x84429985310a1a) (w 0x2ba45788ab88b8f 0x2bc64aa89708f97 0xfac3b7879f1856 0xa8c622873315de)))))) (q (q (q (q (q (w 0x42044438817120e 0x92577c47b1bea 0x16cc2ac82ab0a02 0xfa43dd8b490db2) (w 0x173c23d8b1d15ca 0x2adc5774c458b52 0x2484866890095df 0x4352577caef156e)) (q (w 0x2e2c7ef82070712 0x56c06542078cce 0x39747d78643129e 0x2bbc1038d01956e) (w 0x143429885330cce 0x34041c48e6e840f 0x2bbc10386671cf6 0x14c429985c70cce))) (q (q (w 0x842103c2110a1a 0x23022e3c20714c6 0x171a126c24d0caa 0x19562ca820708ea) (w 0x3c2c85588a911c9 0x2f44124a6392fe 0xc3c2a8854f0fc2 0x37d46598a63049a)) (q (w 0x165410389930a1a 0x232a126c6550422 0x1fe43868b6b08ea 0x93449388df1ff6) (w 0x81c108850d0b8e 0x714710424d8b2a 0x1fe442c8a3288eb 0x12bc3b9877112fa)))) (q (q (q (w 0x714066847b0a1a 0x20b45b98ccd13d6 0x11d22e3c2070422 0x171c4938ccd06ca) (w 0x81c4168b73049a 0x81e108850d0b2a 0x23c44778df511d9 0x81e10382110a1a)) (q (w 0x24cc2d484a31209 0x13fc49b8667156e 0x247c23d88e30546 0x19843338fa4849b) (w 0x9341c48ccd0516 0x84429885331bca 0x238a126c91311ea 0x3344f584759eba))) (q (q (w 0x1fe43fb8771187a 0x20b449c8b7310b2 0x247c47a847b049a 0x84428682071226) (w 0x9363338ab6840f 0xada2cac2071d9d 0xe2c6e145c784ce 0x3bc427446559ebe)) (q (w 0x70a32ac5c70caa 0xad42e188258aa2 0x99e32a82670c8a 0xb7c630854f219d) (w 0x37d448446559cde 0x81c48b89351246 0x265c11080b49467 0x242205ac5cf0b52))))) (q (q (q (q (w 0x2c424a8a63879a 0xc2c05a893b0b8e 0x41b455c88d3117a 0x1b5c3b587130f5e) (w 0x239c15187030c2e 0x24d4435889f105e 0x146c286847b11f2 0xf241378d0a816b)) (q (w 0x15644b882ab132e 0x2bd461287ab0aae 0x18243dd87b91692 0x21ac44f882f0a7e) (w 0x173c491851b0a2e 0x245c49d85a9126a 0x143405a88f904ce 0x99e10389171246))) (q (q (w 0x2b52137c45d09cd 0x155c34585cd16a2 0x104790875314a6 0x24241f283cd1962) (w 0xbfc45e88d30a7e 0x2d413382e70602 0x24d44918a330a1a 0x81c48b85951282)) (q (w 0x2ae455f8008816b 0x7c2133c19505d6 0x9f610c821504fa 0x8741d4818f19c1) (w 0xcfc0508325047a 0x25bc33b8a930da6 0x13f439982ab0552 0x11ec435889f105e)))) (q (q (q (w 0x135c1f48717122e 0x30f428087ff0d16 0x1fdc3fc87710956 0x245c23d836510b2) (w 0x248c4a18ecb126a 0x2d610388f9016a 0x23a2103c2a317bd 0x13fc83f421d872e)) (q (w 0x31cc54945959bde 0x13f43b380270d46 0x2c741f587bb0ff2 0xfa41e8402788f6) (w 0x171e52c8565183e 0x414a369c385208d 0x108c7f347038a9e 0x20429990790ecf))) (q (q (w 0x28ce09b82350ed7 0x1c0e38181391a6d 0x37bc529c3871465 0x182a55fc95b0e06) (w 0x2cc8374aef852a 0x2ba441485670792 0x1dc457a85570012 0x35c23d8b490d8e)) (q (w 0x11dc58680e08167 0xf9459b4bdf8b9e 0x1a647e88546984b 0x1e1c5eb8026987b) (w 0x194c1cd8610804f 0xa6c2dd86ca8737 0x31ce0c7854698c3 0x1eec3c3839b0a8d)))))))) (q (q (q (q (q (q (q (w 0xa54804839b8ff2 0x19da658c7bb0c22 0x2cbc1d64cb381b2 0x140c43c4d018c16) (w 0x146c2a34d0b8a0a 0x14cc1c386629a6f 0x20d61f288349beb 0x1842767c3e90ac9)) (q (w 0xeaa771c47710f2 0x8e2790c367052a 0xd143534f5599ae 0x2d3c6c643458e9e) (w 0x19125a7cc231976 0xeac19e854514d2 0x28cc6f24a69874a 0x16327aec70319d2))) (q (q (w 0x146c340875b1a46 0x282c1684f798a2e 0x19c0988fea9417 0x3bb448c4fd198ba) (w 0x2f7c49e4eed9226 0x14cc83c4fdf9216 0x1c842e0859c9fcf 0x172e4c685ca8b3b)) (q (w 0x244a4c6cfb91289 0xe43034fb9a06e 0x2ee401d807d00f6 0x16761a8859d2082) (w 0x18cc26784ff20e9 0x2a8a303cfb9061a 0x2ee66e581c304be 0x43044c6c4ff1319)))) (q (q (q (w 0x16743348fb90c0e 0x186405a854f0aa2 0x3c7818a32a013 0x1dac8574a338e06) (w 0x93455f895b1466 0x2d480487030a9e 0x654460476b8c32 0x235445488e8a06f)) (q (w 0x13ba823c937128a 0xc9e09c8b43064e 0x3f625a1d01f1bdd 0xce403280611b96) (w 0x3cec3294fd99fd6 0xd7479b8ad6a03f 0x3ec5e18ced1b4a 0x3fc468385a7105a))) (q (q (w 0x6d40e08feb0e42 0xd441868ee5056e 0x1dac2a98619016a 0x33b64e18ff895af) (w 0x246c48a90ab1191 0x41b628c901ea0a7 0x41be0e182610e41 0x2b5c7ec81311f46)) (q (w 0x186405a8351129e 0x19a43034ad78ed6 0x3f6615983388c0f 0x39746938d6b1b96) (w 0x26341818da10fc2 0x2b5c3348fb90c0e 0x20524c6c619016a 0x186405a83510606))))) (q (q (q (q (w 0x2b648364ad7931a 0x6d40d58da506ba 0x1c842d38b7b1f46 0x2d41a8876b0026) (w 0x3e7a836c98d0c32 0x24e447588d71e16 0x2b5c390906d0b4e 0x186405a83511dd2)) (q (w 0x3f2a4c6c98d0ed6 0x192c3fd8b2909fe 0x28fc7808f3b0a32 0x1dac4c68fb90c0e) (w 0x26361a88adc8c0f 0x3e6c2e78e011fed 0x336c2764a3f9f4a 0x3fc43bc4ad7865e))) (q (q (w 0x3c0451f4add92f6 0x2d43b58607131a 0x26347764a3f8c32 0x1dac30c80b50c0e) (w 0x42841c74607947e 0x104c21589a48ed7 0x251478f9046934b 0xd7410d8da4947f)) (q (w 0x1e443d48ced132e 0xc0c15a81b50ab2 0x2b6266dc5a906a2 0xdac7728d5b036a) (w 0x16a466d88df1c06 0x249c30c80b506a2 0x247c80489210bc2 0x17863038fa70c0e)))) (q (q (q (w 0x181c2f0898d1f4d 0x34322f0c619016a 0x2f0c6e5460786ba 0x14ac44884c0931b) (w 0x336e2648c4701d6 0x33b601c803b05c1 0x36d2700ca1f05c1 0x18fa701ce47083a)) (q (w 0x3fcc6d0497392e6 0x3ac1848bff0a56 0xa0410b4e47988e 0xdfc1c08f689ddb) (w 0x10742e585a49ed3 0x8cc5518c5d069a 0x14bc7b4800d1a72 0x407409c832713d2))) (q (q (w 0x15442a7859d1f76 0x331427745cb8bc2 0x407c5c9896893d3 0x4002551d01f09d6) (w 0x1fec3d58b290b1a 0x2e4e79d8aa30fee 0x24e448690cd127d 0x3eee2d488e49ed3)) (q (w 0x402647190cd11b5 0x333c4cc81a505a5 0x111c209875b0e02 0xdac30586090536) (w 0x2ca4800858f2012 0x1fdc3fd870d0f56 0x169c5518b930ff2 0x38b439084290a1a)))))) (q (q (q (q (q (w 0x7041d780cd1fa2 0x3b944368bcb018a 0x3cec1a888151e36 0x135c1888cdb1ed2) (w 0x6962e583150bc2 0x2052169d00911c9 0x41bc15a441386a2 0x69418783510826)) (q (w 0x1fec5948ffe834b 0x336c46e836b1e5a 0x246c48a90b10b52 0x172c2f081a51226) (w 0x104e1bf8dfa834b 0x1c06295852f1dcd 0x172c183841316de 0x23424ccc5e1034a))) (q (q (w 0x2dbe48388bb0aaa 0x2e4e2d3863d1c11 0xa8414781b315ad 0x1eac5c9864506a6) (w 0xb645b7864b0fee 0x224431786350982 0xdfc295850d0b06 0xb6679d85e10e02)) (q (w 0x2bda1a9c1b105c9 0x235c7858ed9036a 0x266485a82d91272 0x6942e585f90bc2) (w 0x17e666284e885b3 0x159452e4999897e 0x2a8c3fc8af515af 0x3da448d4af79e76)))) (q (q (q (w 0xf6c57bcaf71727 0x143429780f30982 0x17840d282d91332 0x437473841a58b96) (w 0x139c1e1807f03be 0x12426180f11976 0xb6618384130992 0xf043c981df00fd)) (q (w 0x1e4a25cc4b91122 0x14ac29784b71846 0x104c25c82d91797 0xb4c46e42d9860e) (w 0x12e685985e085a7 0x336e8508bf50a8d 0x12466d830d0ebd 0x433457288c68ebf))) (q (q (w 0x3fa46a24e098b52 0x22ec4688bf5079a 0x6d485b4e2d920e 0x38243dd8b490ab2) (w 0x3cec2f08e2d0b52 0x3ebc68383349c13 0x3b66829835d06a2 0x382679d8e0914b9)) (q (w 0x3fcc1bf8fc70aa5 0x2dbc34281c505ca 0x3824286852b096e 0x297426482d91db2) (w 0x253c0d28b931e76 0x1d7a16cc5cb0bc2 0x2a8c3fe875f8f16 0x297426484b90a1a))))) (q (q (q (q (w 0x231a25cc5e11e76 0x3bf44548e2d219a 0x297416c82d30972 0x6942648b931e76) (w 0x6962e585e1129e 0x3aec85f8f3b1499 0x6962e581a51f72 0x273c2a780ef19d9)) (q (w 0x84438081e30aa2 0xb6618385e1034a 0xb6425b902705c1 0x844297852b060e) (w 0xb6686085e1034a 0x154c25ccfcf20d5 0x3bc0758c1d037e 0x2bd42b283db0982))) (q (q (w 0x3cec52e8cab0ff2 0x143438081e31726 0xb642f082110a5e 0x39c216cc307034a) (w 0x287c4f545cb9846 0x12dc60ec9cf149b 0x844297852b05b2 0x231216cc5e1034a)) (q (w 0x18d2704c8ed1a8a 0xb6616c83030b06 0x12dc526ca4d1345 0x844297852b05b2) (w 0x2f2216cc5e1034a 0x34f42a34e2d86de 0x16e42dd878b0812 0xe6c6d987fd0e9a)))) (q (q (q (w 0x23641e684771c3e 0xe21cdc5d711da 0xf6c26080e70a9e 0x3b661cd8365165a) (w 0x13042a780e70f8d 0x3b647a68b2d07b6 0x13f46308d3c9db3 0x2ca43c585470812)) (q (w 0x1ff41e684770e9a 0x3dac48287f90ff6 0x156a630ced91226 0x16ec1038b4919fe) (w 0x34344d487f903aa 0x402a686c3cd08ee 0x3148274ed98412 0x62476c895d0c7a))) (q (q (w 0x1e02773c4770a8e 0xf6c260854f01ce 0x3b9c3c3874d166e 0x1544630891b121a) (w 0xe8459f4c6183e6 0x33fc39943a197ea 0x16a44cb85590442 0x2fc41d08b3f8f56)) (q (w 0x2d243fb839b0546 0x40343fe878b0e1a 0x2a8c3fc8af515e6 0x16a482c43a19e76) (w 0x3341d0891511de 0x2bd456b83db0982 0xb4c79d87f914ba 0x33e46308b931546))))))) (q (q (q (q (q (q (w 0x1784264831114d6 0x11640f982d90a1a 0x3432169c1a50422 0x210c45688b121be) (w 0xe862eb88af1f42 0x29ae0ca84771441 0x331427685991db1 0xd9459683db0982)) (q (w 0x29ac45c4aa38736 0x2a8e5518f6b120a 0x23bc0ca8a211071 0x2a8c45988dd1fb6) (w 0xf8c1a088789547 0xe9c1d585b901a6 0x1a2c2ab82cd166e 0x1e3c5a4870d0e9a))) (q (q (w 0xf3423b85470f0e 0x24340ca82eb0546 0x21cc45388eb1182 0x2f8c49c891b106e) (w 0x14344e48aa311fa 0x11640f982d90bc2 0x2a8e0d282d30422 0xf6c260894f01e5)) (q (w 0x14bc2868aa315ee 0xb642f081a50422 0xe8445c4aa385a6 0x169c1e2900a8743) (w 0xe6a56bc5590ab6 0x2b5c3c889c310b2 0x3dac53589048737 0x28821cdc3a10736)))) (q (q (q (w 0x3f6c2eb8653032a 0xe6c4898f4d1166 0x267c7f085468737 0x2304486819508ee) (w 0x9f40da839b1236 0x154455b830d0c4e 0x2a8c024845903e6 0x84428682d905a6)) (q (w 0x1d7c52e439b834a 0x2e4c41f8f3b0ffa 0x84428682d30736 0x2512169c2d9034a) (w 0xe6e47e89390fae 0x96a1d0c6691601 0x27ec0ad806718ee 0x267c0da82b50572))) (q (q (w 0x2bd47fb830d1f52 0x3ee47fd87f91692 0x143416c83a10092 0xb4c2f081a50422) (w 0x96e0d282d30736 0x2fb2169c36b0599 0x96c2f0839b8b06 0x231445488d88743)) (q (w 0x3d347eb8e208ebf 0x233c72888b88faf 0x7d469e48a99f1a 0x267c12384090a8e) (w 0x307c23b8d43079a 0x1d7c1b28e211fa6 0x1a2c45485d70fae 0x1c343a68b290f16))))) (q (q (q (q (w 0x1fec3fe87ff1692 0x8442868f6d0ff2 0x96c16c83a1034a 0x235c82f88c09153) (w 0x23f45f1893911d6 0xb6412d83a11152 0x22644f441a5834a 0x2f2a12dc4bd097e)) (q (w 0x104c38083070826 0x4e41f942d9860e 0x77c2778381143e 0x1e4c2618fef05be) (w 0x3f6216cc2d9060e 0x375c7d78dcb1a0e 0xce21d0ce470606 0x2be441f43f3a05e))) (q (q (w 0xc247008bfe8e03 0xe426148a981d6 0x226c35249e9807a 0x32ea52ec82b10ce) (w 0x370c20980f1083e 0xe0c4bd830705b2 0x17840d2852d0422 0x69429682110742)) (q (w 0x69429690b30bc2 0x20c3b341a58bc2 0x8d403d42118102 0xb66108813712f6) (w 0x876475821d11c5 0x22e21d0cf3b14e5 0x40d448f45e1872e 0x29ae81688de8ecf)))) (q (q (q (w 0x23d2539c5830c5d 0x3fc403e4aa3a1ae 0x8ae4bd82310456 0x24f257bcb9d0c9d) (w 0x2cb64a288d52156 0x22fa5c9d0070f71 0xc1c20945e18bc2 0x104c65d8c1c8827)) (q (w 0x314c2db8f9e973b 0x2d3c6f28bcb9bde 0x241a60ec387070a 0x36cc46d4c61966e) (w 0x3f043ba4c7791ba 0x152c66187810f8e 0xc1c5c04d0d8a9a 0x8ae1158da49c03))) (q (q (w 0x3432723c5d11229 0x139a76cc1a512f6 0x3b9e04280831fda 0x27a277ec97b00fd) (w 0x27a2796c54b0a9a 0x19327b4c011001e 0x17442d4858d0a12 0x3dae14685fe8a13)) (q (w 0x15fc711c5711c45 0x23a41b58b2c9edb 0x2a544864b2d928a 0x3b2448d893f1f43) (w 0x1fac3f28b491386 0x3d567aa833a9f8f 0x2cb65968fc70c75 0x12aa7e3cc611229)))))) (q (q (q (q (q (w 0x23a2535c8df14d6 0x2047aa4fcf86d6 0xa1c521807c9fa3 0xa0c5214fc59f8a) (w 0x3f1471c857d00fa 0x287c7b5857c9f8b 0x3c1403f4f6b9f8a 0x152c76c8f6b010a)) (q (w 0x3c160d285490a9a 0xfcc05782af0c69 0x14f409c84bb096a 0x15d4231803d1c72) (w 0x15342a58ed91e0a 0x3c045964f05834a 0x3dae1ca8f54965b 0x3b6428683511659))) (q (q (w 0xcf40d2857f0a92 0x15242a68f6b07e6 0x6947828d0d0272 0x22c47e088ba965b) (w 0x6947b68d0c9ed7 0x3f42596cf05165a 0x15245968137030e 0x2cb60d28ed90a9a)) (q (w 0x15f42e690eb0ee9 0x330c01e803b0f8e 0x692686c1a50a96 0x34366868ed98a9a) (w 0x1de2782c3851c25 0x2d345a14f6da1d6 0x3c142a5856d00fe 0x15b60d2897b165a)))) (q (q (q (w 0x15b20abc157032d 0x6944bd8d0d0a9a 0x17348758cc28adb 0x343683f8e392152) (w 0x34347e2c54b00f9 0x2cb42b68531034a 0x164c2058db49faf 0x3f664de87ed0f5e)) (q (w 0xa0c7f0c3f90af9 0x342fb83851486 0x6942a68fd7002a 0x2cb42b685310a5a) (w 0x329e6538b4a9faf 0x1de47f4c5a9152a 0x42a462984770a92 0x22ca7f7c01120fe))) (q (q (w 0x232447f8ff38aaa 0x14c47e28fee9fef 0x15b40d28fd70afe 0x3f544854fc5965a) (w 0x2dba7f7c8d51fab 0x2f47808fef1fb2 0x199c314821b0572 0x1c0c726833d1486)) (q (w 0x345dc83f3070a 0x15fc2a68fc50272 0x15b428685311fae 0x3f422b6cb2d034a) (w 0x2e642a68137070e 0x2cb42b68533070e 0x15242ff456d834a 0xf401d807d0afa))))) (q (q (q (q (w 0x290e73587e08bff 0x2b1a5dcc00f0aa5 0x73c17780d71a42 0x2c3452c4ac787ca) (w 0x34862e28208961b 0x431a735c5311451 0x3ecc59c87bb16e2 0xa740ca8d009673)) (q (w 0x16ac59c88b9119e 0x3c3c1a188091f66 0x3e1424f4b399e1a 0xf1455a8b6e9f0b) (w 0xcf462e84e50886 0x3c3c199833b0b8a 0x26455ac50d1672 0x6b425c807c9f8b))) (q (q (w 0x124040830d041e 0x1a0c80b8c5c8973 0x12e4199833b09ca 0x14b46be8fc50132) (w 0x253c82185c50cc6 0xa346f48281050e 0x29c204cc0810b9a 0x26604c82818996)) (q (w 0x22e446785551209 0x12e459c8fb30b9e 0x2d642868f0f1e1a 0xe141c4827f129e) (w 0x19848258a1f0502 0x26604080990cbe 0x338a146cdad0411 0xe3225ccac70c2a)))) (q (q (q (w 0x2b1e65d8a1f1346 0x360406b811d0ee9 0x3794008800d001e 0x1de45638281169e) (w 0x44006800f1cf6 0x1984825850d0a66 0x26604c85fd0cbe 0x231a08ec79d1a89)) (q (w 0x2482140c8db1f3e 0xa023cecfdd217a 0x40923cec79d1552 0x132c67c4ac7861a) (w 0x26675a80989673 0x231447684b9115d 0x3602671c8f111b2 0x33e662981130972))) (q (q (w 0x16926bec54f20cd 0x35f475acc931b5a 0x14cc32e838d050a 0x3c64839465d8aa2) (w 0x36327d9c0990cba 0x37946298e1b19aa 0x33a429985f31bde 0x42ea66ac6630cc2)) (q (w 0x3ecc66a4fc58a5a 0xeaa66acb590132 0x35c14e81cf1416 0x37946298809032a) (w 0x14c45a78d811cf6 0x3072505c35d0a5a 0x197a60ec5cd0be2 0x1c0c6fa8c1d1416))))))))) (q (q (q (q (q (q (q (q (w 0x17345e58b4e9417 0x282c3308ce91eba 0x1c0c4b98df51cba 0x264860809919aa) (w 0x42a42db8aa892e7 0x17cc6f78de51cf6 0x14cc32e86610b9a 0x26434180fd0a62)) (q (w 0x19767e28b5912e6 0x23a445f82671249 0x2c442a34a0b91f6 0xf9423b89831797) (w 0x39ec8548c1d832a 0x14c45a78de51b02 0x397a66ac50d0a5a 0x25cc59c8cd5158e))) (q (q (w 0x335604c87031bea 0x3f429885331401 0x19746fb83070c62 0x26604c897319aa) (w 0x375232ecf891a21 0x247c47a88e32192 0x37f24b9c8b9119e 0x37f44344cd5a192)) (q (w 0x1fc4594868b1d6e 0x3c3c7868d110fda 0x199c286852d1e02 0x2ae446147f18132) (w 0x11dc64a8b4b10c2 0x1fb4863870d1652 0x338c68883430fd6 0x1fb640489730b6e)))) (q (q (q (w 0x65446d84771615 0x324c276465d8cba 0x360438e81191afa 0x22ba32ec65d115a) (w 0x23d446c88ed183a 0x19762a8865d11e2 0x1972434cb49196d 0x1ae43bf465d8b6e)) (q (w 0x31940a6850b003e 0x99c38884870f16 0x24940ca8ab90f96 0x197447d88e9117e) (w 0x199c3f8848f09ae 0x14cc298852d0a1a 0x2f7c472465d8132 0x324c7de46b990ea))) (q (q (w 0x19767e6865c8fe3 0x1a1c1c68a1f1bd9 0x3f41868b6510eb 0x172c6f48eec92e7) (w 0x199407e8e291617 0x39c42a881f0983b 0xc3460e8081210a 0x25ce4b9866501fa)) (q (w 0x1fb6024865d0fda 0x235260ed08f1c35 0x414376803f12e6 0x1c443868a0d0e52) (w 0x6541758ab901ae 0x23a445f892506be 0x199c3f688fb126e 0x266a376c65d0132))))) (q (q (q (q (w 0x3f3432e86ed0bf2 0x2dc4853858e8bf3 0x173c55a82810436 0x143432d845916de) (w 0x12e446842819e02 0x22ec4728921120e 0x173c140879c8973 0x412140cf010972)) (q (w 0x10406b86cb0cea 0x24144718195053a 0xa0445c88cf123e 0x26440486671e02) (w 0x39ec67c90a88503 0xc9c03f44b9969e 0x12e46f243278a62 0x15442a78fe7064e))) (q (q (w 0x1242fc82810e06 0xc9e1ae8b968503 0x12e646d86b911bd 0x197666d8b111305) (w 0x13a4332832d1dd1 0x173432e850d15ba 0x2b1c1f28bdf1552 0x24845c98b708cbb)) (q (w 0x2f7c32e88ba8d73 0xc343338f010d72 0x126c31382168cbb 0x182c05881c50522) (w 0x1e7c3dc810112e2 0x35c2e790070d8a 0x2404483819505d6 0x3c04024865d1162)))) (q (q (q (w 0xa042fc830d0cce 0x342a25cc0990972 0x11b42a386cb0a36 0x197623b87850f72) (w 0x65432e830d200d 0x22e4499891f120a 0x12e44138863112e 0xa0404c86671e02)) (q (w 0x1ae614684988973 0x7c41868e710c4e 0xa0425c87030aa2 0x3f342fc80990092) (w 0x13bc2a7903e8503 0x2662210c5310842 0xa0429684c51f9a 0x24947808fde8503))) (q (q (w 0x2643338281126e 0x199c2fc8281157e 0x3c0430444b98132 0x11dc5828af50f76) (w 0x24dc49e85cf1216 0x12e42968ccb07b6 0x199c2fc8281157e 0xff416e42818132)) (q (w 0x19921fec3031346 0xa2c40c8da11042 0x14cc00844b983de 0x78c86885f98a62) (w 0xff40d8803b0972 0xff61408303129e 0x14cc32d8dfb1f31 0x65432e44b98a62)))))) (q (q (q (q (q (w 0xff67e683fc8ddb 0x154404b854f19d9 0x1e761fe82811e32 0x2643ce84b92181) (w 0xa0418183fd0502 0x153481140999f8a 0x35ac7aa42819fda 0xe0c2a682df1cd2)) (q (w 0x2a42b882e087fb 0x43442a68cec8973 0x26431a849d0972 0x198c7c1865e8ae3) (w 0x1e7604c86271cd6 0x139a3f6c1e71ce1 0x208452642818502 0x15c425c85310a66))) (q (q (w 0x12e604c8635093a 0x1fb43f190d119d9 0x2642a68e550f3a 0x1e761c48e4c8ae3) (w 0x360462985552151 0x15fc313879d12e7 0x1e7629985310a1a 0x18c432d8fb71f31)) (q (w 0x15c429885330f3a 0x2647e680490972 0x18c432d82de8973 0x3ab42738d6b0f3a) (w 0x12e46498fb50936 0xff604c8fcd07fa 0xff225cc3891e8d 0xff604c85490606)))) (q (q (q (w 0x7844bd854b0075 0x264782857f1ce2 0x184c33a810283c3 0x11dc02080d70b52) (w 0x1d8414e82e90162 0x3a7424f87750032 0x1f8c2a58cc31c5e 0x1240f080990a9a)) (q (w 0x37220f0c3fd1f9a 0x7942b8c57d0a96 0x34c431886570b96 0x14344b946758afe) (w 0x1f43b0c5330a62 0x19d42a687e30a96 0x1dd602485310a66 0x7867e681e10132))) (q (q (w 0x1dd604c8fcd0ee9 0x43823cec54b07f1 0x2b9464147e38bea 0x429c6d149738c12) (w 0x1ebc77c90549307 0x1ebe7028da30d8a 0x248447b82671175 0x282c40487af11ca)) (q (w 0x199433385cd1e02 0x41cc058840b0cc6 0x7841fe849f09ce 0x19923d7c7751f9a) (w 0x39c42bb899996ca 0x1ebc2bf90510102 0x2647e680490eea 0x199c69041e183c2))))) (q (q (q (q (w 0x3ec23bac6330c6a 0x139c29880490cea 0x1dd4265849718ce 0x7860f080991926) (w 0x1d8233acb631c71 0x19d633a85f7061a 0x264265862b0c5a 0x78424c85330a62)) (q (w 0x654702865c8ec3 0x29fc6618251005a 0x36047808def0b9a 0x25ec0088e7b2152) (w 0x39ac6fa83910cbe 0x15340f084cb0c56 0x1d8424c80991e0a 0xe3414485708ec3))) (q (q (w 0x15c632f86610a66 0x39ec6c082671c35 0x41cc33147759b1a 0x127c05887750a66) (w 0x18b473585710bee 0xff404c84cb0c56 0x1d8624c876103c2 0x39ac6fa86750775)) (q (w 0x784265862b0c5a 0xeee04c854d0ec2 0x195c2a5803b0af9 0x1c2e2403b8c5e) (w 0xea003c6290412 0x324c2988f231b6a 0x1c1dd80990a9a 0x1d8478c81e10ec2)))) (q (q (q (w 0x3cfc2fb85708077 0x3ab47de80630c56 0x26429885331b62 0x1c01d8c9307fa) (w 0x1d8478c81e10ec2 0x21b2003c0990a92 0xfd4262854d12f6 0xee04c852d1996)) (q (w 0x15240f0cf9509cd 0x332c1fb83f50076 0x264003852d1336 0xee86f88ae800f) (w 0x1cba04cccd111a1 0x18fc42a43bb800e 0x36d403e8e390cae 0x2de42a6854b1b5a))) (q (q (w 0xf1400385310a66 0xff61dd8f190776 0xff41ddc28d0775 0x35e430d43fd8a92) (w 0x2d6c2e685718b52 0x1f644634675800e 0x3a64309476191b6 0x87c12581a68f5f)) (q (w 0x1ebc4b780590552 0x151c285877b0efe 0x10245098c8b18da 0x2ca45f2876108ee) (w 0x1a2c75e874f047e 0x1f7c507876d0f16 0x1f543ed87d30fba 0x1f620d3cf1d0c4a))))))) (q (q (q (q (q (q (w 0x11dc2d48b4b165e 0x242449d88d311ce 0x4441738f1d034e 0x10a4322817b067a) (w 0xf141ea8d77025e 0x127c7c2804b01f2 0x2fc0e281e503da 0x17dc03e857d0136)) (q (w 0x1534286848f09ae 0x14c42a583f90776 0xff47a584d30c6e 0x11dc33a417b800e) (w 0x42a471c800d0ef2 0x3d6a0d3c5330a62 0x17dc0bd857d143e 0x15342a583f9034e))) (q (q (w 0xeec00385310a66 0x7943ce857c82f7 0x5ec83141a78bee 0x368c49e417b800e) (w 0x87e2fb8b5283cb 0xeee32f80070cd9 0xfe61c687e3034d 0x79c71c845d0af9)) (q (w 0xfe633283f90712 0xe343f182891fc1 0x5ea1fec54b0cca 0x25ec796417b8a92) (w 0x3cb233ac17b0a5a 0x139c64990511b22 0x5ee33a817b0a5a 0xfdc3f18e830501)))) (q (q (q (w 0x1822140c52d010a 0x2f7c49a4675a14e 0x2a2c48489231276 0x25843bc47619e02) (w 0x39ec3bdc00d2152 0xe147818b5b1bca 0x14cc298852d1dae 0x1c296872e8f3b)) (q (w 0x14c42fc8bb88f5f 0x8c46d248558a66 0x21543d783bd0aa6 0x2586003817b0f3a) (w 0x25847808a8b12f1 0x154c1188333067a 0x21543d783c5077a 0x1e76003817b0f3a))) (q (q (w 0x253c66990971091 0xf1475687611093 0x14b40bd80070f5e 0x10223b0c79d0a66) (w 0x51449b479d936e 0xcca0a2c827112e 0x1ebe00782311e06 0x174c42ac18f10f1)) (q (w 0x15c43098547202a 0x24cc23b85a918da 0x283c4138863120a 0x1f743c58b290faa) (w 0x186c3ed874f2052 0x41441c2822a92c3 0x1d842738b570102 0x427c32f422b810a))))) (q (q (q (q (w 0x5ec003822b0cda 0x1912115c0850ec2 0x418a4bcc32f131e 0x41424c7c0070ec2) (w 0x3314230881d1926 0x130c263817d1976 0x2264274898f216a 0x8ac0bd876109ce)) (q (w 0x1d8683484028457 0x25dc44cc36908f1 0x185424385d90ad2 0x35c39d83dd14b2) (w 0x421483e43dd87ca 0x13b419786448e77 0xd544f885c10b4a 0x418232bc6570cb6))) (q (q (w 0x257c05280dd089a 0x2ddc6458a870806 0x1f6c4be874f07ca 0x25de30d87d30eda) (w 0x1ed428585ed1909 0xf840c786810efe 0x1e2c2018c6d0a8e 0x1f6c3ee8b290e9e)) (q (w 0x379413284770c36 0x218c44b8905123e 0x3345a28c908bdb 0x40a44d38b7712ee) (w 0x1dfe30d87db0e9e 0x151c12583e31561 0x155c56b90150806 0x216c73d826508ee)))) (q (q (q (w 0x1f54507877f103e 0x1d3c81487dd0f16 0x3f4a3bfc61b0fb6 0x2b5c0da8f151b9e) (w 0x1f4c50789670efe 0x3ef4269861b0faa 0xf1464985ed1eae 0x135c32d86570e5e)) (q (w 0x8ac2c4848f0c8e 0x5ec29985310a1a 0x18dc22c80070a5a 0x56c81084ec8bdb) (w 0x18fc321895d02aa 0x238a2f6c22b0bda 0x23d46f281451bee 0x324c6bb85a4828b))) (q (q (w 0x17cc1de8661050a 0x1c3368f630456 0x283c1e285310a66 0x1cbc2f6861b0faa) (w 0x1b022f6c52d000e 0x58c0ca856912aa 0x12cc2ec8547090e 0x257c3c48a871916)) (q (w 0x1d243a789a10eda 0x1d8432bc47707ca 0x248c13283e508ee 0x227c4848b5b126a) (w 0x14342f6882f10d6 0x17b6003852d02f6 0x8ac381808120f5 0x170c3c647618bda)))))) (q (q (q (q (q (w 0x17b472f83bb0eff 0x294c6f243bb8456 0x8ac0bd83bb0be2 0x1e3652c88f08777) (w 0x9a454983e30d45 0x350c4f78c1f0aca 0x26ea134c477048e 0x17c27483d702fa)) (q (w 0x10862a884208f6b 0x36040638deb0575 0x1db48148e7b07ba 0x283c3a7897d12ce) (w 0x186c3ea87db0fa6 0x28cc00d8def02f6 0x42a482080110efe 0xe1c2108b4f05da))) (q (q (w 0x397c1a680652026 0x1084681822b0bda 0xd3480983870776 0x8ac0bd8e5f00ca) (w 0x13ba1a6c7610bda 0x17b464f4135826a 0x41ea1a6c34d0456 0x1e3447643bb8bda)) (q (w 0x10845298c508ec3 0x8ac00387030843 0x418a1a6c3bb069a 0x20c2f6822b0f6a) (w 0x1e0bd8007069a 0x25c4305824318dd 0x153403e417b8b9e 0x38ca1a6c54b0457)))) (q (q (q (w 0x221ddcec319be 0x1ab2004c19505d6 0x4ea2f6c58d1322 0x4ee031841b00f6) (w 0x2d4a3bfc3891d29 0x7a4172478d8be6 0x7a414747b58712 0xe1c332428f8712)) (q (w 0x71417389ee92ef 0x24024c7c2130432 0x3844894991952a 0xd32070c90f11fe) (w 0x198433689f30272 0x1df24d3c5f7070a 0x31b4365850b0536 0xb2c6df80048a17))) (q (q (w 0xbb4151835f01b6 0x1df47a388dc8efb 0x26de42b881b019a 0x8942e9844f0b21) (w 0x12bc259870707de 0x1f4c3b687d50f56 0xe2446e42258e7e 0x1cf4112877d136e)) (q (w 0x320428583d10e6e 0x16a43028d110866 0x1f544f08a0f0ac2 0x1db44b387db1652) (w 0x186c3ee878b0fa6 0x243c47788571036 0x1f743c58bd709ae 0x1c286852d0c36))))) (q (q (q (q (w 0x113e54a88ec844b 0x1ccc04d82a30d81 0x151c1a6818f032a 0x1cfe132847707c2) (w 0x236c46381ed139d 0xf2404d82a3004a 0x18142d9834d0e66 0x186c3ea8a0f00ea)) (q (w 0x283c280844f0e7e 0x32743ea87dd0f16 0x30ac0668c7508f6 0x1cfe30d87d30eda) (w 0xf8436588550a8d 0x2f5c39f485588ee 0x186c28687dd0f16 0x33fa4dbc9a7044a))) (q (q (w 0xb2c55780251b7e 0xa8c1af80290e66 0x92505ca0f05da 0x3a04465834d0136) (w 0xf2450588df0712 0x3af42d480750b66 0x1f4c4b387d5141e 0x216c30d87df0d16)) (q (w 0x8944db88f10a02 0x186c3ee878b17ae 0x8964d3852d0a1a 0x267c1f08aaf14b9) (w 0xd7c06e84fd120e 0x33425c909d11ca 0x23dc2808c751856 0x1a2c11289151242)))) (q (q (q (w 0x1f4c3ef8a0f0eda 0x994286861b0faa 0x8964d380070a5a 0x1e2c3dc88550955) (w 0x283c27e85010eda 0x20bc54a87910f32 0x248c23d889f10d6 0x242449d85a9122e)) (q (w 0x894296850d069b 0xa6c3f34225800e 0x2b943058dbf12aa 0xfa42d485cf12e2) (w 0x30ac28085b3135a 0x28dc070847b18ea 0x1f5450789611eca 0x1db43ed897d1652))) (q (q (w 0x1f743c58bd70fa6 0xa6c37140e18c36 0x2b943058dbf0e7a 0x18142e789710b8e) (w 0x245448985a900ea 0x25f459487d5141e 0x2bc225cc61b0fb6 0x171e47a88d9135a)) (q (w 0x238c3ad89a51099 0xaac15182a9000a 0x32743d585c70e66 0x16ec0dc8ae08b8f) (w 0x37406d81d319c2 0x99407041b987d2 0x1c28682250a5a 0xfb414d874281c3)))))))) (q (q (q (q (q (q (w 0x16a41e484710c16 0x14045828571183e 0x248484c8ebd219a 0x38448f881f121e) (w 0x2ca44be878b17ae 0x1f543ed87dd141e 0x894003850d0c36 0x226475840e18a5a)) (q (w 0x1b8e243861505da 0x2dd47bf8249181d 0x35414e81fb09fa 0x22e44678501032a) (w 0xb9c18081c512e2 0xe2416f82e50efe 0x1f6c4be86f304ca 0x1f7c34587dd0f16))) (q (q (w 0x1f4c3b684af019a 0x24223a1c47b0c36 0x245c49d85cf0126 0x24d4003852d1246) (w 0x24e11280e10a1a 0x92070c57f034d 0x15642ab84870866 0x322c6368b490db2)) (q (w 0x1eec3e087710f16 0x11dc07088c91696 0xa8c48788571116 0x39a20d3c8dd11fe) (w 0x16a40d342258606 0x143448a88ef044a 0x15b40d285310a5a 0x3fa20d3c0070126)))) (q (q (q (w 0x1f9e462877f88ee 0x128e23d85a90945 0x2d2a3f3c7e711d9 0xba455385011792) (w 0x1a2c3dd86a9053a 0x1b5c40b8853118e 0xa8c25186170db2 0x329a251c5a908f6)) (q (w 0x236c4618a9508ee 0x254a251c5a90946 0x2a9c06d81c707c2 0xb341658c8b18ea) (w 0x1f0c38687710d16 0x232a0e3c2e90f76 0x1f9c25189010efe 0x69c112826501c2))) (q (q (w 0x69429685310ada 0x3c02251c093000e 0x71c36585a71532 0x894472835f0546) (w 0x241c07088d1053a 0x69413285310a1a 0x23dc44d88671056 0x14b449080070ada)) (q (w 0x24e0d380930946 0x21020d3c9e31081 0x31d47d341c7950a 0xf42112c7d30eda) (w 0x1df4219873d0a16 0x2ca43ea8a0f0aae 0x1f743c589670fb6 0x1db425584850966))))) (q (q (q (q (w 0x152404944a38fa6 0x17642428e188a17 0x374670895f0956 0x2f3c16681d501b6) (w 0x18943e989670eda 0x23747ba82ed0546 0x185e42b888b1036 0x32b42598d630ad1)) (q (w 0x1f6c3e9897d0eda 0x23bc30b83890c36 0x994286890f1226 0x14b4003850b016a) (w 0x2b7a3bec0930e06 0x36c06e8ce1054a 0x236425584af05da 0x3bac40988f511e2))) (q (q (w 0x2abc219869e8fcf 0x2b5444cc5590aae 0x2d9c2b2850103aa 0xbb41af82a316d6) (w 0x31d4535891f103e 0x1f6c4be87d5141e 0x1f9c3ef868b12ce 0x1db43ee878b17ae)) (q (w 0x1c0c05a861b0fa6 0x143429682650126 0x86c18f4961800e 0x257432285a5067a) (w 0x2bc08c84e5025e 0x43dc1af82a3017a 0x3df210dc50d11c6 0x13961f583e91c32)))) (q (q (q (w 0x27b461580cd0436 0x2f5c3f385f308f6 0x9940498703016a 0xd4003850d0a5a) (w 0xec42dd896c8437 0x158c60f8f771132 0xa8c5b58b6703aa 0x237c28082ed06be)) (q (w 0xd410d891f103e 0x272c507809b12c2 0x1f6c59487d50e2e 0x1f9c3ef868b12ce) (w 0x1db43ee878b17ae 0x1c0c05a861b0fa6 0x143429682650126 0x3040ae421b800e))) (q (q (w 0x402c4ae863d025e 0xc040cc84591e2e 0x14cc61580cd05be 0x86c1c48df70a1a) (w 0x2d430d87d30eda 0x15442a7807d0e06 0x1c296850b0efa 0x1554480412f8126)) (q (w 0x19544658301116a 0xe24286812f1cde 0x15442a7807d0436 0x24c296850b0efa) (w 0x243c30b88ee825f 0x6667e188e882bb 0x27b45eb8f8f1c32 0xd47d383eb07d2)))))) (q (q (q (w 0x8944e589670f16 0x186c3ea87d30fba 0x19b46fb814502ba 0x31240b0414584ca) (w 0xc841918bcf0346 0x259c3b6868b0482 0x1f4c3ef89e10e2e 0x188c15190110faa)) (q (w 0x23741a18f7505da 0x586487891911de 0x4bc29885330289 0x24c381850b016a) (w 0x24e003850d0a5a 0x25f44d681b91855 0x1db463a847b0fb6 0x692097c61b0fa6))) (q (w 0x142c0d241458a92 0x1b02049c0070126 0x2a54854421b8062 0x3400785490ef2) (w 0x187c3ea8a0f0bf2 0x3634003907f05da 0x8965ad85330a62 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,777511577262185825676904652828),(2,15089733908562725355524),(3,17114554581),(4,1261055728110739476),(5,2194800032385321308686015562851482927395126465505192361988),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,963876983758012502),(13,106663500726277),(15,1243039678521843730),(17,23891640325),(18,188186834760201105790816354310),(19,69787045917105689040612194900787642372),(20,229253879095315),(21,14228693186),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,837769596450103320),(30,109414427410578),(33,145138219417609),(34,145140366901257),(35,145140367032329),(36,1245321),(37,1376393),(44,15089778950057228369924),(45,130305819607204),(46,16980074605),(47,129207516225731),(51,13691617436),(57,14942214005766452543494),(58,8121049124),(59,1657384041399656481),(60,11437553330685045260313),(61,106663500832914),(62,106664373272722),(63,113812473921682),(67,1450155),(68,210015244607547),(73,140202699612335),(74,202317388046415),(75,14295793811),(76,8633832897761170505801),(80,1270064574820999191),(83,127242468005662085500534803),(89,4694456606478808630929991563080842486938206212),(90,8486488679886760657016),(92,1243008891927830546),(93,10256777031044749778962),(101,954848893111279762),(111,10256632915856673923090),(112,77078208519430492736839849),(113,10256777044239291965458),(121,819742003801809042),(122,963857191877664914),(123,963870386419859607),(124,117659959255191),(126,1049465171914481850),(127,1333105624627839001),(135,196828621234214),(137,75263528436841001277137032),(138,7969853728537095381128),(141,65798368007487139863547262943834980356),(142,197369719758889),(147,3858156880637391879129872562009310750438457350),(151,1349335296466467857290915366216457901087703044),(154,999919527356784787),(157,66196252703304158041825426),(162,136904970035412),(164,1441185969646010397),(168,56221839725553345283408008),(171,12349350046),(174,4340960597979880243876541974085678),(176,41875022827822829876713800590072430676),(179,10330604554030355259400),(180,17613853160288775911932482322849480708),(181,14647124667723489001476),(185,130869688371029469389119510),(187,9297996782744386895935),(189,911232078548280378273810538533),(198,479138343718855139320924615017064696954884),(200,1612358492768493606),(203,10805821596),(204,138552693669942),(210,136904634491092),(211,13909980067340188336253),(220,267898457870944305197911706675403268200574064244342788),(222,1315075283132653602),(225,94569275629730),(227,9298212972023134527609),(228,1612349146650714147),(230,1612358492499599401),(233,3991973599833667554436032245523369743328788484),(236,10846928735012546469922),(237,10847144907794660253730),(238,6004321182253668927820097734909960),(240,70730351788226114873671831),(242,13356577745122995585098),(247,1035923583082487970),(248,1035927981531652258),(252,1720492717882990702),(259,572008835225968695),(260,129758010237125),(264,8670969634170376511647),(269,193134968324319696343904960528),(270,1144052859253735478),(271,9408974521052914499759),(274,77078171625947293992534190),(276,1342130966160039973),(277,127006613561490),(278,8707921659766834151599),(282,1058450378587398298),(283,589330793994077818007768629410),(285,106663500767381),(287,22012264465),(291,202317522141229),(294,140204713124075),(295,130870204740245898366631972),(296,106663500726289),(301,69521425968616984666357912),(307,391845606865444884),(308,4103824420985870198263219031188620043746328580),(311,122060489220295),(313,210015244574767),(317,1860056470931521615),(318,574473698252265855907775398024),(320,5172593874693108241112054520823966),(326,15638159557),(327,77077802474867196211576995),(332,1657384041869320233),(335,11879694508),(336,11879678120),(342,1477228511432826888),(353,1720444883825385559),(356,124834799207883084621340695),(361,11437553313642615029782),(364,8670969634170040967327),(376,4464575970687882510377),(381,195720318132297),(403,140202631618623),(411,1004406083547381919),(418,578493317627761946534930953163900851453958),(421,307032101584110996091390001156),(422,9150639020534714531934),(425,104465886896278),(426,9335110967619680190651),(440,118477608298068373619736582),(441,58829375569970),(444,210015244214303),(446,115463853326510728799469599),(455,96722699402059845588156448),(456,140754468716763),(459,8523849831),(461,1121522765482229913),(464,1720503715952058423),(465,486435494503718932),(475,15384953893329838833731),(477,139101912539284),(488,11953868503918762827842),(490,13691822274),(491,126457663250626),(492,112162736734356),(494,487341180215405703910059748839159706550276),(502,12027664488512367419458),(503,12027736546106405347394),(504,6653437517734143567478510691098649),(505,103366643802266),(508,42373970153603864432187192540487032990),(509,126457663250629),(510,5172603778516096732444724511031454),(521,1121499123834806441),(527,1148538315395580050),(528,77078171643959491331211384),(533,1486240109874995269),(534,896368328881499156793367478314),(538,202317522116677),(548,1612349146651041871),(549,1540292101295194191),(551,1603383729106624570),(554,1612349146650828847),(556,1827025),(565,193528073011232),(566,1585314902892421152),(569,1927017100693637863179502787624964),(570,15385620485450465165371),(572,2089281327771555914135819929124868),(582,14757800630218742456355),(593,282116220031191621494831267950855515740981642653646852),(604,8634112170966718799956),(616,103371644043195082955440182),(626,255943101862247154333981087014648085463784463928442884),(629,1035927978377003071),(643,14315236397884230467588),(644,69826169618494),(656,1540287703517159503),(659,227057674674255),(673,11806344093673095364656),(682,51681945788441),(687,195724143591492),(694,136903896236219),(696,66527836332112),(697,100616455241791),(701,77077839584549566758051999),(706,1144052852139614315),(714,1135023668155760798),(715,981897980142665853),(718,628950013702600819973387935906),(720,1076489516310028442),(729,195720251088973),(734,27985420365),(738,16913375466),(739,171561829816731900677697257148953726713635641754155688711455637508),(741,70125298424964860758704264),(752,1135033560136146968),(753,1612347497383387183),(755,1720444883825049647),(758,4612181473767207813180),(764,1148540515224412334),(765,112161730027669),(767,76775349875223930466484370),(768,139654017630367),(770,23891632196),(771,7047228253789777281062),(779,4300321482722260504304796622610478),(785,25233924151),(800,140754468315284),(808,1720444884026638395),(811,6673167803662459181015948599541764),(814,8437791912773123433274960552968196),(823,25233924121),(824,11807055747626371055648),(825,14499438098204019703812),(826,199568743301200),(827,14647012050793696116740),(828,14794586003383372529668),(829,14942159955973048942596),(830,1441182670104338464),(831,14794631044877875544068),(832,15089787958356128956422),(833,140754200363177),(834,572015983461122086),(835,113812272791734),(836,117110606168217),(837,3547457),(838,27716632626),(841,3252489),(842,3318025),(843,66526158331940),(844,14499483139698522718212),(845,14610163604140780027908),(846,14794640053176776130566),(847,188180185631299740482142339076),(848,628944270603886779748960108646),(849,14351918195407746891782),(850,1582216129875072045039775274549252),(851,14610172612439680614406),(852,1914088669464338473),(853,71286544731605811105251309416549482563),(854,25502392380),(855,123313754401981196552126482),(856,118780282578426337146978322),(858,2285845),(859,3252501),(860,128107803246805),(861,3186967),(863,3252503),(867,3449113),(869,202317387866160),(870,3547417),(871,3186971),(872,3219739),(873,9408794353975390855252),(875,28454830130),(876,28253503538),(878,3219749),(879,3252517),(881,421970241644703557378208639478447311290372),(882,16322195863432651591688226),(884,3252519),(886,8437791912773123433271112262270980),(887,122608164495519),(888,3449129),(889,3481897),(891,3547433),(892,3186987),(893,3219755),(894,112162871017627),(896,1400721750908461150),(897,1148547112294113455),(898,3514711),(899,14351958748145626693636),(900,202317522370633),(902,3449143),(905,3547447),(907,3416379),(910,563009331009085466),(912,16980476091),(913,981891382267494490),(919,136353804886212),(920,3416411),(921,27985068082),(922,3219787),(924,1459212463790161989),(925,9408893446363412684955),(927,4685697185033119231536784640483344),(929,5172583956664060385822470853812309),(930,3318087),(934,3449161),(935,3481929),(936,3514697),(938,12212086874558538317828),(939,873800593164091450),(942,873790697559441448),(943,56221765983597650670051386),(944,13208832629358260445242),(945,210015244607575),(946,1603418369159520364),(947,1135033564296896598),(948,11806488197316097802265),(949,96722699402085137442635832),(950,3383639),(952,3449175),(954,529900603356861457279573229588),(956,1053948976305422442),(957,4746593937189998903794090310950999),(959,58829576937513),(960,1144020968852832382),(965,3514721),(966,9408974521053182935215),(969,1121496923871953046),(970,28254445676),(971,210015244476475),(973,12102199111828741521478),(974,1697901044883292168),(976,572017632728301606),(977,572013783833763913),(980,3383659),(981,3416427),(983,9408767322481753350302),(985,1135013769598091388),(986,1148518522038804630),(990,3023201),(991,873798394140835894),(994,124830888998110492875997308),(995,954869784503271508),(996,195720317870121),(997,3468379744108913549337),(998,1441184869865873447),(999,463903750927867945),(1000,1441184869328953369),(1003,524942798422984834207428886612),(1004,1441184870067265577),(1008,101166345371796),(1009,9408879931165477650614),(1011,3813740524287453039240173087057801549793574928),(1012,8458651263486426340319734364782633),(1014,70126220762173494374244488),(1016,986407079945740474),(1017,3137905),(1018,1603401321359818837),(1024,981891382267494525),(1025,968378385838825619),(1026,1441218405373280281),(1027,8043600154838470156311),(1028,100066833662009),(1029,9335119983614356635794),(1030,4686036004053235204121),(1032,4612172441276031369264),(1034,12617973923),(1036,1035932928931324066),(1038,1148548761762881719),(1040,1004420374849577106),(1042,129204160364709),(1044,1540278906820091926),(1046,139652943757487),(1048,1144045712428490966),(1050,12101528030948740112409),(1052,1720444882952609847),(1053,14631469181),(1054,130307900293339),(1055,1720477324451766366),(1056,14020660531782445645949),(1058,77077581118445759212314760),(1060,76473192202802313695576219),(1062,1630362445917511754),(1064,1144042956669296749),(1066,4103816252048744044422775254609060318289117188),(1068,210015244501051),(1070,128657491206250),(1072,13577560326557760356376),(1074,1004420376862851223),(1076,231461694906476),(1078,972895730032459922),(1080,139652607492221),(1082,574461911299320603914576052360),(1084,193141617527008043445176549380),(1086,4464575988282216300617),(1088,11437526295343385591830),(1090,115465033918152339079446559),(1092,12618144960200965808201),(1094,226505704210464),(1096,15436726471),(1098,981897980142665818),(1102,210015244476471),(1104,963830800578166869),(1106,1441196415140692016),(1108,9187446935889221238937),(1187,12617809977),(1188,100066833408057),(1189,972895730301067417),(1190,544985588529823794),(1191,15705358483),(1192,14462598659850004201478),(1193,1582191371073917402547305542893572),(1194,2089303614319446410256819423412228),(1195,1720444884026351671),(1196,140202431078602),(1197,140203504918735),(1198,139104127639708),(1199,227056533954630),(1201,2809977),(1202,23892107372),(1203,3383607),(1204,1053942376886517823),(1205,12819243180),(1206,1541626551262151142884897198227460),(1207,14351864145614343290884),(1208,196819762864166),(1209,202321414701164),(1210,93695551328666912121307177),(1211,1148548761762881695),(1212,9334966834837203419291),(1213,122060489056403),(1214,3481959),(1215,76775423657685629755785342),(1216,33249260347935453385998374),(1217,202867278176330),(1218,3088741),(1219,23892369444),(1220,140754468577483),(1221,3137833),(1222,128654538793125),(1223,574457377200217653264509681767),(1224,1603399122269421653),(1225,139650191056955),(1226,12617678885),(1227,199018987479082),(1228,1148548761763143839),(1229,1121518367436087446),(1230,14497259667),(1231,195718774595620),(1232,3383655),(1233,136901479940246),(1236,4685968450060233957431),(1237,3137879),(1238,13209409044479287640143),(1239,22079807544),(1240,27649843256),(1241,4464391319804625338390),(1242,3088681),(1244,1612349146651025481),(1245,1148538315932745878),(1246,208915598762044),(1247,3088753),(1248,3088743),(1249,3383679),(1250,3137913),(1251,572023680042254392),(1252,136904768684201),(1253,3416405),(1254,14315164335341316472836),(1255,100616656699542),(1256,25703686200),(1257,986406529182982294),(1258,1030031402612367521627907743794),(1259,210015244476478),(1260,210021687222334),(1261,1040432681274646678),(1262,1153058408234655928),(1263,1121523864994226360),(1264,3416445),(1266,1040453574143271062),(1267,118761551667395),(1268,999917327796682898),(1269,136901949841558),(1270,186922815889413),(1271,544996034964029478),(1272,8670974137770540777659),(1273,139100973129882),(1274,227057674731582),(1275,118488824206697214043758598),(1276,25233924137),(1277,138552223965370),(1278,572023679438274616),(1279,572023678968512568),(1280,1121509569195262110),(1281,210015244378174),(1282,21542936632),(1283,3088705),(1284,3449209),(1285,312065679066223935090662057474774321611899365817974790),(1286,3514649),(1287,3416421),(1288,13171335596735547645977),(1289,22012305413),(1290,572023680512278584),(1291,4464535452037144838166),(1292,18858582072),(1293,1720568580225490976),(1294,140754200232119),(1295,113262516822174),(1296,210562785607712),(1297,127005875314838),(1298,3137657),(1299,69827109437502),(1300,1153061707843354831),(1301,1153061707843297487),(1302,210015244443710),(1303,1148521271623344282),(1304,196821105041446),(1306,196821105041478),(1307,2916357),(1308,579425459516230042975548203111),(1309,1144019321196175518),(1310,1144036913717919911),(1311,76776087758510871064936572),(1312,1720444883556876367),(1313,7822248241954135670930),(1314,1261038683667202056),(1315,136904768684215),(1316,193529012420640),(1317,193529012363296),(1319,14227791877),(1320,5),(1322,193520355319840),(1323,25502392379),(1324,1612349146651091017),(1325,14497259673),(1326,579387977797812130688010534940),(1327,94569275646117),(1328,1724930340168548422),(1329,136347495604293),(1330,210015244501047),(1331,210015244443703),(1332,111232982460224241211473968),(1334,210564866211899),(1335,140754200363161),(1336,140754200232089),(1337,1153058409241313448),(1338,69827109306430),(1339,1148521271623344298),(1340,544982289659494420),(1341,8121049156),(1342,968391031162069145),(1344,9372067505057135509588),(1345,70126220762173494508462216),(1347,12618036868861838114889),(1348,486435494503677972),(1349,8121057348),(1350,12617973797),(1351,195720318197833),(1352,1711563583819587691),(1353,14315015698961427202052),(1354,195720251088969),(1355,1261038683667218452),(1356,140204713124076),(1357,8539483772722273414750446920589334),(1358,17181941947),(1359,38387453335714659312222246),(1360,195721459228708),(1361,1144052859253768250),(1362,117656267776072),(1363,1441182670775517215),(1364,495455339551580233),(1365,1396148323836420118),(1366,12349374525),(1367,1441185969377484837),(1369,12987656376651138859040),(1371,17181941995),(1372,1396163717200535577),(1373,12348334101),(1374,66527701696548),(1376,12349243429),(1377,193520355319833),(1378,1423205656064114732),(1379,136901748433065),(1380,175925887434769),(1381,10330361346455935025160),(1382,14497259724),(1383,16980082797),(1384,8120729636),(1385,14295400517),(1386,11807055678910048485432),(1388,25703579684),(1389,210015244607582),(1391,544983389372350514),(1392,8121057316),(1393,1825610005947136739028914172723204),(1394,202317522370601),(1395,1441211808303480877),(1396,12617996332616565317657),(1397,3088727),(1398,1333096278779019272),(1399,202317522370607),(1401,1612349146650828835),(1402,3449191),(1403,4686036004055584063548),(1404,3137847),(1405,1612349146650828841),(1406,210015244574814),(1407,69827109437531),(1408,140754200223897),(1409,9150544430646875717796),(1410,196819762864198),(1411,9187446923243293974664),(1412,1144052860529213656),(1413,72241877939066984071413896),(1414,4058770141606545326153),(1415,572017633064050761),(1416,2892119),(1417,1540314091997552710),(1418,23891779652),(1419,122060488761491),(1420,23892369516),(1421,25636626463),(1422,4058747618660606165062),(1423,4058747618660606165065),(1424,3456780219553411529659257856720847195212922884),(1425,1121523864993865881),(1426,210015244632123),(1427,1477237308465422404),(1428,3481969),(1429,69826169782345),(1430,1144051209248342203),(1431,3023169),(1432,202867076669513),(1433,860289794953273506),(1434,210019539738734),(1435,180325611806790),(1436,1153058408100077721),(1437,1153061708111864030),(1438,981897980142665813),(1439,69293230090486790414452452445915463686),(1440,117110606332051),(1441,623985860469203586259847725202),(1442,104465886814358),(1443,188574767890526),(1444,3449189),(1445,202317387923497),(1446,1148557009912447198),(1447,9408767321931125080118),(1448,140203706269759),(1449,1148556460089524446),(1450,8191322751511396016295),(1452,1153060607526346938),(1453,9408956492909703970936),(1454,1153061706769293471),(1455,136903627808916),(1456,210015244001311),(1458,122060489089183),(1459,11437247068867953836070),(1460,1396148323836420134),(1461,1396172513293557801),(1462,1053944575775555645),(1463,1053934681982845022),(1465,1144036913717919918),(1466,12988048106798344429600),(1467,4464575988282216226838),(1468,128657827389637),(1469,15906717853),(1470,1040435979809480854),(1471,11585127268431583174682),(1472,1040435979876753577),(1473,563009331948642352),(1474,563010433809088560),(1475,981901272838471763),(1476,25502916733),(1477,140754200363191),(1478,1148548761561784510),(1479,70729982623616523827839035),(1480,1058450378654703779),(1482,1720444883825385563),(1483,140202632265839),(1484,1148547113099706558),(1485,563016481123041336),(1486,9187406393047214530718),(1487,12349366420),(1488,70729171056983362311127202),(1489,855787295844130979),(1490,128657088421972),(1491,12617996332614753345561),(1492,1058450378654703791),(1493,11437233557518980358191),(1494,1914073826997092360),(1495,64683730018398011298111543),(1496,25301065788),(1497,4464503925738496786487),(1498,11437481256048577101871),(1499,1067481766225600674),(1501,1148539963388158127),(1502,75263528319747960587092117),(1503,1441211807900737568),(1504,129207516225743),(1505,1053937981793312933),(1506,11584929110047978872858),(1507,777497073694332478412865028122),(1508,24482445145825900224364548),(1509,188572553052192),(1510,1148540514955976878),(1511,11437260581316170539046),(1512,139652608213087),(1513,119861129764959),(1514,1540282755714834454),(1515,23623090193),(1516,981902380738797652),(1517,12064467880474358890500),(1518,25703366706),(1519,486447590541025353),(1520,28317832031714857941190544562782150670487830790150),(1521,1144016572148334655),(1522,2686983),(1523,10219838514597906743300),(1524,15121510078609214046209153087049875460),(1525,1153058408100192409),(1526,136904768675993),(1527,202317387866153),(1528,11437553315291949621270),(1529,3137857),(1530,15704342609),(1531,202317522141225),(1532,15121652085187000624538223610226065412),(1533,175925887311897),(1534,2679109),(1535,968378385838825625),(1536,1441218405373280297),(1537,13958476171879350677861852166460932102),(1538,2089281327771039405301756061679620),(1539,229254281846834),(1540,999917878961954969),(1541,999917329071923353),(1542,1657384043681734697),(1543,569483248557709473859642834972),(1544,1153058409375523029),(1545,1657394489109340233),(1546,136903627808964),(1547,1121514519010205719),(1548,14351949740946371952644),(1549,1769961385753706500),(1550,7600896327966262542399),(1551,24696963149),(1552,12101424440460393652249),(1553,113261375971486),(1554,1477237308465520713),(1555,6198790603742216781847),(1556,3568288024780407063678496407207455066809221124),(1557,1540282755446382614),(1558,1603340846676647972),(1559,210473382429295761660389146628),(1560,11585406543835483824178),(1561,10920972421984172711972),(1562,1333096278779002897),(1563,69823657405488098287272086),(1564,1144031967324389459),(1565,71939794188730202729169068),(1566,479133192676417739227488091542065741086724),(1567,12212095882857438904326),(1568,1477227411921223688),(1569,1477290084553793604),(1570,2170472871651788400950002845876230),(1571,1121518367435841689),(1573,1121515618521759768),(1574,9150639029325103300719),(1575,846835010684043062270151082008),(1576,1117005968963780728),(1577,927837192025522216),(1578,1153058408100200601),(1579,118478235595455469220659206),(1580,208915598368813),(1581,6369374840931900075437192479227932),(1582,13691756731),(1583,2629947),(1584,1477309327752208454),(1585,1042420776643620464532289560601),(1586,193520355352608),(1587,14698496159),(1588,1657385143193149513),(1589,193520355377181),(1590,193520355319837),(1592,13691838661),(1593,193520355377183),(1594,1540282755446382662),(1595,954863183943532598),(1596,2809863),(1597,423386198426435591),(1598,2810185),(1599,8191313736063253135377),(1603,118211795427476),(1604,10256777031044749778965),(1605,1540282755446284355),(1606,1582191376212774491127563522457604),(1607,9777116656828877504516),(1609,1663173),(1610,767592345487607844760214749240),(1611,1441185969377509401),(1612,1441185968840581145),(1613,210015244607550),(1614,188022327492615),(1616,210015244214319),(1617,24696963089),(1618,233653603762249),(1620,69826169782340),(1621,1720503715952058462),(1623,1896075923175432265),(1624,8518926503552276410854663365115908),(1625,982950687764291913615419686916),(1626,2810137),(1628,8486506695384983183510),(1629,113261375897751),(1630,9187518980837935972488),(1631,11437233557518980341782),(1632,14462675234789779685392),(1633,15503343722),(1635,1148544913002586302),(1636,8744810636617775857818),(1637,1121518367436087494),(1638,136901949841574),(1639,1342104577746755623),(1640,66527701835817),(1642,562997786136993817),(1643,104466155413658),(1644,9371630605862884007959),(1645,1585395721896280158),(1646,210015244443679),(1647,16980213949),(1648,2089303612203088261587729672962052),(1650,188573156950054),(1651,3800421137436423536662),(1652,1148547112294277310),(1653,117110606332057),(1654,873799495061880978),(1655,1720475121737195579),(1656,14698537114),(1657,14698160284),(1658,1724175665335251888982071854546948),(1659,1121499672852316308),(1661,2695489),(1662,1747420847360221218),(1663,25692736024507482068238342),(1664,4058770117964964692000),(1666,66524614721561),(1667,116558635663509),(1668,11437553313642615029798),(1670,70126220888286928324247698),(1671,68727597793340),(1672,208915598770235),(1673,111232612872291133767958575),(1674,13578244842361549332517),(1675,25636626511),(1676,9187446939738250166418),(1677,175926021652509),(1678,1441185969377509405),(1679,12617996332616565317663),(1681,1486237360290619461),(1682,544983389372465174),(1683,954864287079399575),(1684,93694038668630720082337817),(1685,93696436745360302324047897),(1686,199020128329770),(1687,12617982821817683206169),(1688,1121523315305283753),(1689,25300926532),(1690,544987785875390520),(1691,1585314902959194143),(1692,1144045709810909342),(1693,1612349146651156559),(1694,342297763620593673),(1695,1058450378587496602),(1696,8781695141206178521257),(1698,202317522083881),(1699,12685025454),(1700,139100771614868),(1701,1540278907021344790),(1702,3800421137436624863254),(1703,188022595969046),(1704,101167351193623),(1705,1720444882751512638),(1706,24482555826290342481674244),(1707,1540300897656692758),(1708,195717969240100),(1709,1720444883825385534),(1710,1148536114761744543),(1711,207266465407038),(1712,180875367620644),(1714,188022595969094),(1715,1540287703517159497),(1716,1720444883825287255),(1717,117658147291287),(1718,25502392365),(1719,8120844338),(1720,1720444884026613847),(1721,117111680155796),(1722,14497259677),(1723,15906414786),(1725,51512250320768887432064321741725777961),(1727,963875333819523218),(1728,927837191354384408),(1729,981901827359596693),(1730,66527634686008),(1731,1032561981787847661557481783300),(1732,767598993546580010801077567526),(1733,963836848093446185),(1734,927841590474686518),(1735,195721458982985),(1737,66527836340265),(1738,136904701575337),(1739,1148547112495464623),(1740,2555858464789129534723152861593606),(1741,14130777950603501297690),(1742,130306423758996),(1743,112162736898212),(1744,8486331036854419472534),(1745,199018987479114),(1746,139100973129898),(1747,1153058409375260841),(1748,11073953900),(1749,534854781291855223646099546248),(1750,1941701),(1751,136904835907769),(1752,1671365),(1753,60480387981385),(1754,120410080764051),(1755,11073953899),(1756,12348530725),(1757,1720571878760570927),(1758,23019012146),(1759,195720317820963),(1760,1153058409241051304),(1761,855785096552456355),(1762,1148538315932745751),(1763,103912238424172),(1765,11476992165),(1766,68723436609577),(1767,92919739654292),(1768,117109331099801),(1769,210015244574799),(1771,69521056876091378421235864),(1772,1144016568322940986),(1773,118209782268057),(1774,1148520721666203814),(1775,11437553315291949621286),(1776,103372529658065006959230998),(1777,9150409311109021220904),(1778,1035941175671111782),(1779,3948067154218348855369),(1780,131405465313438),(1783,1135020367473262716),(1784,465523393665051477905710066944645456330756),(1785,1076488969238724799),(1786,1153061707037761695),(1787,1153061708111470767),(1788,1153061708111732943),(1790,1441220604195168281),(1791,102265051635863),(1792,1121523313560445097),(1793,9335110967618673533075),(1795,572025879535648827),(1796,1657426928728916026),(1797,24482445145827549491806212),(1798,27985420347),(1799,1720477324451766382),(1800,14698406047),(1801,1148544913472209071),(1802,963877533245440151),(1803,1148544913002389679),(1804,421970241644703555866608611577192878489604),(1805,927843789497942074),(1806,9335119983615162040478),(1807,1720444884026638391),(1808,572013783833624614),(1809,9187528014426409336979),(1810,819742003801809045),(1811,206724830511158),(1812,131406539481295),(1813,76473229060259465408258235),(1814,314461253050830729126562807812),(1816,8818471513222290849942),(1818,136354945187960),(1819,118211795779737),(1820,8781695141206715383966),(1821,2089298664070889265111775794298884),(1822,1396185707164540963),(1823,963862687354896441),(1824,8043739786223094579355),(1825,145655974592827369775372087065332959723524),(1826,76473265913203121821540508),(1827,1053958869560975444),(1828,77077064627628292944658578),(1829,65893504672012992762839186),(1830,1153061707843092655),(1831,103366442426531),(1832,175926021529625),(1833,128657222639702),(1835,1053925883809447993),(1836,100065759666233),(1837,1067465274155147428),(1839,1058467972921122988),(1840,1121526613773295805),(1841,71939794188730202393526444),(1842,9408807858725817925782),(1843,1148519072331587750),(1846,15503384722),(1847,104465886994601),(1848,8560118008201522495624),(1849,66524614565913),(1850,1148556460089393342),(1851,200564724659903718100427653124),(1852,71939609662749818309951646),(1853,963883581633183830),(1854,8523364145386782736542),(1855,24764055588),(1856,127006345191593),(1858,1144052860529082551),(1859,1144027566728003710),(1860,9408807860375689478291),(1861,127008022913175),(1862,1040449724778561682),(1863,1148518521434792083),(1864,130307832791211),(1865,1148531167764930743),(1867,1035930177400332346),(1869,9408879929516747178130),(1871,981888635099136155),(1872,9187478466035421986971),(1873,53170762860096022305413001884616146948),(1874,846777896626626708),(1875,14430150809),(1876,1022656043621925392297821782020),(1877,122060489056415),(1878,128657558904986),(1879,102815747006615),(1880,421967250557172199599835668075929242042372),(1881,873787397950660719),(1882,130857655902378),(1884,129205636620437),(1885,139654889898110),(1886,1603410124566347844),(1887,7822266256902535217298),(1888,1135035757280305188),(1889,16980476108),(1890,138555109834872),(1891,572016533485314121),(1892,1720503712730832990),(1893,1144050659156230239),(1894,1148531167496429731),(1895,1612349146651091011),(1896,139652204839037),(1897,69827109412951),(1898,76775423657701019159871570),(1900,136903896236195),(1901,628944270603886772051304562750),(1902,1035945570563047519),(1903,1144052858179518559),(1904,1711496515489341500),(1905,61146719064304150249773517953772339204),(1906,136901815509156),(1907,122060489220291),(1909,963886880972759098),(1911,1603420021513486404),(1912,102265185853589),(1913,139651869827258),(1914,129205636685970),(1915,238048428498969),(1917,1720501515855061054),(1918,8191340770857909182626),(1919,206720401080441),(1920,16913350765),(1922,1148544913472184495),(1923,1603421121025130564),(1924,1144052860529082552),(1925,139653681111143),(1928,873803341943267476),(1929,1612347497383387177),(1930,100616321048724),(1932,14899962053),(1933,103365435662484),(1934,9150639005131887558712),(1935,9298212981914779746415),(1936,1441182670775509024),(1938,1153061707239121071),(1939,7896044216645155479575),(1940,1144052860462088312),(1941,100616656683156),(1943,7822266264599116611730),(1944,57732997076640522871013512),(1945,1135024768069632083),(1946,75263712913305982071062686),(1947,15238064573655093862462),(1948,140202431144138),(1949,128658296529007),(1950,128657088553066),(1952,1053944575909773375),(1953,1135009369202589759),(1954,1878053277254696983),(1956,122608030015637),(1958,7822257256847622438975),(1959,3800421137436625109014),(1960,14094366432287129591914),(1961,1135009372893577279),(1962,8633932013241286017178),(1963,120410080755861),(1964,837769594772381754),(1965,1148556460089524414),(1967,1058467972920918175),(1968,103366442459305),(1971,4259929638372363518329334689455885696635027460),(1972,8191322755908301471890),(1973,1053925884211929112),(1974,70729318513819817391857737),(1975,1139540463869190347),(1976,1116992771199557683),(1977,544982289659494429),(1978,954863182198333499),(1980,492747146377226122766315357705225214492678),(1981,103371644043211575629873234),(1982,103371643899031515898200118),(1984,11806871062664293548092),(1987,103366375317668),(1989,14020669548878781431934),(1990,1035930177400258623),(1991,138552693702714),(1992,1661872247864344584),(1993,106663500800151),(1995,14094366441083222614110),(1996,7600914343464887763102),(1997,138554170310762),(1998,102263104798783),(1999,495455339551318057),(2000,1603421113777217621),(2001,9187433415193459392658),(2002,138553900974165),(2003,138552828133462),(2004,138553901875302),(2005,1035927976698961979),(2006,101166345396372),(2007,136901479956628),(2008,127005942415508),(2010,1053962722549907605),(2011,1040435979876753583),(2012,1144052859253981268),(2013,128655075156022),(2014,986407079945781434),(2015,1135035763185934460),(2016,69826169708617),(2017,116560447381558),(2019,1477309334865920070),(2020,75264118629069118711857314),(2021,13577938637723626487916),(2022,16711852185),(2023,1135007170179334207),(2024,8633932013240480686234),(2026,1134990677303345193),(2029,14227767377),(2033,1053958868487168084),(2034,999919527357014175),(2037,8633923006041897058458),(2039,1134999475275661406),(2040,999919526887252140),(2041,7822104086078894448681),(2042,1135024762163880007),(2043,954855490180595796),(2044,1720503715952058430),(2045,1720501513707577438),(2046,873798943896707223),(2049,14094267337698205089876),(2050,92369178271801),(2051,229260523446379),(2053,9335115480016407363780),(2054,24025817095),(2055,23891640397),(2058,2916429),(2060,175926021652497),(2061,176480139853883),(2063,14094366441079262920766),(2066,102816686645417),(2068,180335343747089),(2069,954852741670437013),(2072,196825936879654),(2073,562160594742472112168636382775622680756228),(2075,139648178307105),(2076,69288098578951299164379678737409638404),(2077,139100771663935),(2078,1139539910958850201),(2080,8670956106328527184019),(2081,140754468692181),(2082,233653469503535),(2084,2251582700304170604750904320114692),(2086,14020660519686072410220),(2089,9371999948316764438590),(2091,693317152056286612000097107988),(2093,633902378433350628878411292796),(2094,1153061708312797359),(2095,3800308534800348946457),(2098,562160594742479539809130394510300282929156),(2104,122060489220301),(2107,126458065297510),(2111,954876382378442836),(2113,8634112172070592782394),(2114,131407344877727),(2115,7896039730094670012562),(2116,13577857572929394262096),(2117,139100503253161),(2118,64685353606605968733831218),(2120,13356478653835424464970),(2121,1148548761762848927),(2122,1148548761762848943),(2124,1035945569489346646),(2125,13356478654934936109130),(2126,1053942376483864633),(2128,128653061865505),(2129,13577641400147280494650),(2130,15495544278082228994074),(2131,3023211),(2132,113261375897672),(2133,69826169520169),(2134,1144052852139614311),(2138,1035949974784508119),(2140,136903627808837),(2144,1121525515268055208),(2145,136904768684185),(2149,139652204838981),(2150,58830784995401),(2151,873799494055248023),(2153,202317522362409),(2156,69825901289545),(2157,1144052858179518567),(2161,7343113789570314768062400013385794),(2163,202326045212752),(2164,14351972229807048187922),(2165,60480320872521),(2167,999919528027816085),(2171,846820508001854151458145681490)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474264 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa42808aaf12d9 0xf3c1e4868b0556 0x1d46c287df15be 0xb8430d835d05ce) (w 0x6c0168cbb05ca 0x41fc2968e7b04a2 0xafc5a78e1b000e 0x3c61185490ef2)) (q (w 0x17e42998531001a 0x8960498b5b044a 0x6e4120c5db0acd 0x186c3ed897d09fa) (w 0xfac1f480dd08f2 0x31d4016850101b6 0x14343e9876d1856 0x94400d852d1cf6))) (q (q (w 0x3c003907f0c36 0x17e42998531001a 0x6e629885331b1a 0x3114285c9cf18a5) (w 0xb9232accbb1846 0x19543bc8ab70cb6 0x308c2968e7b0a1a 0x34128802d1976)) (q (w 0x2d3c70d800f0bf2 0x14cc83f81b9057e 0x14cc6f280070a62 0x24c5ad82250a62) (w 0x17e400680071686 0x14cc2988093001e 0x173487590a88373 0x15b483f838d0cc2)))) (q (q (q (w 0x1c0d285490ef2 0x14cc298800d001e 0x6e433380930bf2 0x24c6118cbb1346) (w 0x2d0c0dc85310a66 0x24c2fc800d001e 0x24e00385310a66 0x6e62d485491229)) (q (w 0x6e425184a70e65 0x1f543e98967059a 0x215c445881b0c3a 0xb320dcc2ed0546) (w 0x1f543e989671e8a 0xa8c176861f0372 0x135c48b88ef11ba 0xd747828637000e))) (q (q (w 0x6e60498e130712 0x23da112c3bf09cd 0x283c5d983bf889e 0x1524176861f0faa) (w 0x152439f88e48a5b 0xd32296c52d10fe 0x3c14003852d0a92 0x12840498e130712)) (q (w 0xcfc34c434d8372 0x16ec570452d829e 0x2ca427e86991a2a 0x187c3ef868b0fb6) (w 0x1a6419f83a48a63 0xc7a299d01910f2 0xc7e19f83a5047a 0x346c80c853112a1))))) (q (q (q (q (w 0x1db434589ed193a 0x1f543e987df1396 0x146c23d82ed0c3e 0x346c29945318a2e) (w 0x19566db88e48bf3 0x396405e85490572 0x1a2c27e85f905ce 0x21fc4a8861b0fbe)) (q (w 0x14c446c884b101e 0xe241ae82650456 0x17e2115c5170a36 0x1b063ef868b09fa) (w 0x1a343c88a951211 0x239c15185491276 0xe241a6822b11f2 0x3c142a581b908f6))) (q (q (w 0x245a0dcc0931c26 0x1b8c6f8422b8972 0x8aa1a6c3e907d6 0x1b8e0dc80070e06) (w 0x57484a85f30971 0x24c48984a104ca 0x1b8c0dc8007122e 0x10c15688fe82bb)) (q (w 0x23745b58ab91c32 0x17cc3a78967212a 0x186c11587db0fa6 0x1a9c34989131036) (w 0x222c13288570a36 0x23bc049815d0a2e 0x1c48b81b90dc6 0x259c7678e1882bb)))) (q (q (q (w 0x18943ed87d312fa 0x24c33242ad85da 0x6f2381c3850dc7 0x1f6c59480751a2a) (w 0x1cfe30d87df0d16 0xe1438182871b49 0x1df66348ee28e07 0x42543a185cd1ef1)) (q (w 0x16a439982a311c6 0x225c49988f50c0a 0x1f543d58a0f04ca 0x186c3e9876d193a) (w 0x16cc2e3489988f6 0x1d0c1a68fbb0aae 0x259c507847b095e 0x272c4f687d30eda))) (q (q (w 0x2c141f489710faa 0x2ca42e78ca312fa 0x7622e3c61b0fb6 0x16a46df8d9302f6) (w 0x1cc37086eb00ea 0x25c465185c70a36 0x2ca450782650b9e 0x22644d68c9d0faa)) (q (w 0x1f4c3b684d70126 0x2d430d87db12fa 0x1c25081b90e06 0x38c2375c15d08f6) (w 0x33447290950712 0x2142578501025e 0x272c4f682650102 0x1f4c3b68c9d0faa)))))) (q (q (q (q (q (w 0x1b02097c89b08f6 0x27b484e88e506be 0xb92360c7d51396 0xe243a1c2dd210e) (w 0x1b0484a894f1bd2 0x13f4097851b12a2 0x26b4375889b11ee 0x21404984d71132)) (q (w 0x1f6c4be82650102 0x186c3e9876d193a 0x57423d8703016a 0x4be0dc80070942) (w 0x17e64f685f912a1 0x12ac2fc83e11209 0xa8c16680dd0a62 0x238c27e82ed06be))) (q (q (w 0x1f544e5889711ea 0x32743ef868b12ce 0x11ec30d87d30eda 0x12ac27287e68d83) (w 0x1f544e589ed12ce 0x186c3e9876d193a 0x24c2f9909508f6 0x12840dc815d016a)) (q (w 0x1aaa255c265000e 0xa946c38ce10792 0xbb4846802909cb 0x11ec25088d909fa) (w 0x14c2355c9cb13da 0x309446d453186be 0x1a9c3ad86ab0a62 0x12ac28d85170d02)))) (q (q (q (w 0x1f543ed874f0fba 0x186c3e9876d193a 0x42542c486c108f6 0x24c05a812f0be6) (w 0x12840dc815d0e06 0x57626b8265000e 0x184c176835f15a9 0x23c651887f1106)) (q (w 0x1f6c594815d0122 0x425430d87df0d16 0x2d4049812f0be6 0x1c25081b90e06) (w 0x1d0c58b82e4825f 0x278442087c482bb 0x87a0dcc7d50fa6 0x2b8a10fc12f0126))) (q (q (w 0x140c2828245088e 0x213430586091d9e 0x1eac594897d1dc2 0x173c3ea87db13c2) (w 0x222c40d861b0b56 0x347a255c9151226 0xe1473a46eb8a36 0x226609787e78126)) (q (w 0x24c26b878d0955 0x1c10f812f1232 0x1e361768d348957 0x3bbc2e78f790b8d) (w 0x283c132893d1146 0x1f4c3b68c9d0f56 0x11ec30d87d51e02 0x173c18d899684cb))))) (q (q (q (q (w 0x9943568f9b1f1e 0x3ea43d5847b0e66 0x99630d87d513c2 0x128430d87c50fa5) (w 0x9942f9909509fe 0x2264003812f09ae 0x87e255821f0126 0xc7a0dcc1b90c35)) (q (w 0x87c76242658142 0x1f9a097c007025e 0xd04549421f8e06 0x36fc08c8ea90646) (w 0xf3c1e48bcf09d2 0x1c5c4b3868b155e 0x16a403a8d85141e 0x187c3ea87d30fbe))) (q (q (w 0xe2446f82ed0546 0x223c40f8e1306ba 0x2484003890f10b6 0x111c87144ab91e2) (w 0x1d6484c909b0ae2 0xa4399847f0cee 0x135c46f82a315e6 0x283c84c885b103e)) (q (w 0x1f6c4be87d50f56 0x2484003890f0c36 0xe240ae4447923e 0x25f44b881c5088e) (w 0x12ac48f861b0fb6 0x204049892111e2 0x2d2a0aec21f025e 0xc2c4648bf70b16)))) (q (q (q (w 0xca4203803f02a2 0x1f6c38b8b290e9e 0xbb415186250faa 0x245446e88ff1fb6) (w 0x282a0a8c11911de 0x221c1768d850792 0x1d42d983230682 0x283c46d82a30b52)) (q (w 0x4645f28a950e2e 0x1f4c4b387db0e9e 0x283c22787df0d16 0x1d3c7e3861b0faa) (w 0x13540a8861b0fb6 0x13a44dd84bf07b6 0xd741c4854b03c2 0x21404980071c26))) (q (q (w 0x5460ae821f0102 0x2c1416683db1b89 0x1f6c3e9897d12ce 0x237415182ed0c4a) (w 0x1c48988ef1eea 0x1f54507844e888f 0x139c2058da2889f 0x1f543d585cd0957)) (q (w 0x361424887328b8f 0x1f5447182a305da 0x1ab42e784aa8d5b 0x1eac0498447089e) (w 0x87c0ae81510faa 0x8941eb44478c36 0x259c16680cd1376 0xa8c30d835f0fa6))))))) (q (q (q (q (q (q (w 0x111c47b909d11ca 0x5740498151010a 0x171c84a4225843e 0x13521ebc093044a) (w 0x111e4dd84bd01d6 0x1734003856507b6 0xf5c4be8933212a 0x8940a8861b0fb6)) (q (w 0x15240a8c09302ba 0xfc0da898e82bb 0xf3420486970ac6 0x9fc4808477166e) (w 0xbc4465874f1b2e 0xa8c3e989670596 0x186c3ed82ed06be 0x23c484a88df123e))) (q (q (w 0x1c0ae80fd121e 0x87c0a8812f0be6 0x3dbc116415d8126 0x17cc0ae8b8d107a) (w 0x2d4c049821f02a2 0x54604981510be6 0x26ec3a883db166d 0x152c54a81e10f32)) (q (w 0x1c48b80851212 0x4334484415d9276 0x1c48b815d126a 0x24c09789231276) (w 0x16920aec1510e06 0x2e34142883d1ede 0x4bc491815d0be6 0x1c762809302a2)))) (q (q (q (w 0x18a43f0412f82a2 0xe242a680e107fa 0x2142fb8e130cbe 0x15b427480811de2) (w 0x1c09781a50126 0x153443a87e081c3 0x189c264862b0092 0x78427484bf1de2)) (q (w 0x152c32f8389010a 0x2042fb856d1c26 0x24c0708007034a 0x4bc0d28549025e) (w 0x3db485440e1800e 0x4be83f8011001e 0x27ca0a8cfbb18ed 0x1c097815d826e))) (q (q (w 0x1734049897b01c2 0x87e04986650bea 0x2cdc77183e11d79 0x8966518a13079a) (w 0x3b9c116c54d00fd 0xc2c00488b2850b 0x28346a482b50162 0x186c03a87dd036a)) (q (w 0x245c487891511ba 0x36ac68343d786a2 0x3afc105820d056e 0x82e0988139032e) (w 0x240446d80091161 0x283c5069057152a 0x2a221fec7d50fba 0x24ec531847b0b52))))) (q (q (q (q (w 0xff61fe861b1246 0xff2227c3cd14f1 0xad405882e70616 0x82c19c898d1a92) (w 0x3842c3835107ae 0x1c266821f070e 0x25ec2a5822c8417 0x38410f83871c72)) (q (w 0x4ba105c0930416 0x17342fa812f801a 0x384003820b045b 0x2d3a105c21f070e) (w 0x20741c185f502ba 0x24c070820b057e 0x82e2e9857082bb 0xd40188d2510b5))) (q (q (w 0x23dc1af88e4843f 0x15c46aa860a87af 0x129c25143fd8b52 0x1a344b382cd094a) (w 0xbb430e85a90fa6 0x24547ba88dd0546 0x222c42b890f11de 0xbb456f44a39036)) (q (w 0x363473d8e1b0546 0x17542258950894f 0x11ec68d83fd0d32 0x1f4c3b687db1652) (w 0x16a401185b32032 0x1d455787d5141e 0xff630f87df0d16 0x24c3f18999094d)))) (q (q (q (w 0x67c2c844ab81c2 0x1b7c3ad81bd1a46 0x90c14a86a70d02 0x87c3058ae508e2) (w 0x1d46c285711946 0x2ca43ea87ab0b52 0x12ac2e6861f0fb6 0x1f8c253815f09ae)) (q (w 0x236a0cfc0e10126 0x186c3ea8a0f151e 0x67e0cf82ed1f76 0x11ec5da844b0bf1) (w 0x241a225c2a306be 0x13f468d844b044a 0x1d3c4b3876d0d16 0x1f7c50789cb1652))) (q (q (w 0x187c3ea87db0fa6 0x23dc472909d06be 0x67c433889b1242 0x135c25184a702be) (w 0x24c3f1863701c2 0x31d20cfc00702ba 0x102c63342258a2e 0x1eb44cc85cd0b1a)) (q (w 0x11ec15185a90db2 0x248c49d88e711f2 0x3840cf8c51122e 0x1c0ae80930fc6) (w 0x25bc06d8828833f 0x347481944a38d46 0x6dc1e4835d094f 0x1d0c27e829d0d52)))))) (q (q (q (q (q (w 0x1de43ae80751b0a 0x27b464e89cf04a2 0x440078e1b08f6 0x39ec611800d1976) (w 0x1f544e587db20fe 0x1f7c34587d30eda 0xfbc63a44ab8c3e 0x2abc02c851b0e8e)) (q (w 0x346c1fe8a950792 0x23dc78e807509fa 0x23bc409884f11e2 0x1f4c3b687d5141e) (w 0x187c3ef868b2032 0x4246a3820e899b 0x3cac7c382ff1a4e 0x382a084ca2303ce))) (q (q (w 0x2d2c1d58d1d0baa 0x424464829d1b26 0x16a403a81b5155e 0x2ca440d8857122a) (w 0x187c3ef868b0fb6 0x6fc58b807e8b0f 0x1c51181091dce 0x2b7c55790648b23)) (q (w 0x1f4c03a8d850b66 0x346c4f69019141e 0x1f544e587df0d16 0x6dc25345c78c3e) (w 0x16cc1e4829d0d52 0x207c75e88cb00ea 0x283c3e987db0b8e 0x1f7c34590190faa)))) (q (q (q (w 0x112253c21f0c3e 0x6d41008c331dc6 0xc0434986a3056a 0x22ec34d8a93031e) (w 0x13f41d5833d067e 0xa746008e731a36 0x87c25388d11056 0x406426685870b22)) (q (w 0x11142fa866506ba 0x574049856101c2 0x1f6c3798b29033e 0x1c30f87df0d16) (w 0x16a474090a28403 0x11dc60144a791ee 0x15c460f83b308e2 0x161c6c283611b46))) (q (q (w 0x1eac4458857122a 0x187c3ed8b290faa 0x265c18e8ade8767 0xc7630f87d50f56) (w 0xd40188d4b10b5 0xc7486988ca899b 0x17343ed8b291d02 0xe3a18ec61f0cca)) (q (w 0x16ec5e48193029e 0x3a0446890891b26 0x2ca41b0831d1056 0x57c3ef868b0fb6) (w 0x13341c586650b9a 0xc7630f87d30eda 0x11c46918223187d 0x36142b88da3132e))))) (q (q (q (q (w 0x13340af87d50f56 0x1a2c80c87d30eda 0x2d121c7c61f0fbe 0x39cc45d857181d2) (w 0xc741c78e8111a2 0x19942e684a70766 0x804255815f0716 0x135c30f87db1652)) (q (w 0x67c0ae809301c2 0x6d40844201800e 0x22aa084c8c900ea 0x3e6474082df01d2) (w 0x3a617386650bea 0xc7651185911975 0x1f545078a95118d 0x1c084831d0c36))) (q (q (w 0x42418e88d08213 0xbe417b80e90716 0x67c07080930402 0x3a041c5831c81d3) (w 0x48406c80a68213 0xf2424980250556 0x16cc2ab85590a02 0x63c1d587291692)) (q (w 0xc643e840a788f6 0x265c2b888bd1ca2 0x1ee43e187ab0d16 0xe2c33285cd15ca) (w 0x14ca090c29d0b52 0x1aa460d42019a3a 0x13f44a882010e56 0x29e2d4829d014e)))) (q (q (q (w 0x88c57290a7132d 0x38d2100c5a90baa 0x337a18cc2b7017a 0xbd445e831920e2) (w 0x2d4410080a705ce 0x48462884450bea 0x24c070810911a6 0x23e444f886b105e)) (q (w 0x248c49d8007122e 0x29e0cf815d01d2 0xff4557806f1851 0x283c18a80750b66) (w 0x1f7c34587d51a36 0x10c443c40e98c3e 0x328c4f6860b0c12 0x17f44bb8de48213))) (q (q (w 0x57636e873e8243 0x2bcc0eb80e918ae 0x328c1a682ed15f6 0x2c144b889ad1b1a) (w 0x17f409089770b9e 0x11ec31b80e10126 0x259c3ed897d1652 0x272c4f687d30eda)) (q (w 0x233a090c61b0faa 0x4e475f8c1b0376 0x35244f9895102a6 0x3a40da835d06ce) (w 0x225c47186eb00ea 0x1db423d83510c6e 0x1f544e589ed0fa6 0x5744a840e98c36)))))))) (q (q (q (q (q (q (q (w 0x3c4c57981d7069a 0x25c4582847b0dd6 0x1b920aec5cf1946 0x2b943058dbf0536) (w 0x5747dd8abd208a 0x283c07485cf12e2 0x259c3ed897d1652 0x272c4f687d30eda)) (q (w 0x251a074c61b0faa 0x111407482ed0caa 0x1c25c83510242 0x29c00384b9043e) (w 0xeac14d8c2881d3 0x16bc305412198ca 0x25dc73d415d8536 0x1d14370419f8bfa))) (q (q (w 0x2a541e4817b07da 0x2c1475e85a900ea 0x2ca44be819f088a 0x186c3ea87db141e) (w 0x3a448788df123e 0x29c00380e10126 0x1c428b861681d3 0x23bc46e85cf055a)) (q (w 0x206c44588571226 0x11ec23a88f4833f 0x1d2100c61b0faa 0x254436e85a902f6) (w 0x26b44b886eb03ae 0x11ec3e9876d12fa 0x1f6c59485cf1946 0x1d64871417b8c36)))) (q (q (q (w 0x1ccc15582a90cee 0x3b3c4d6817b11b2 0x1db44f682010b9e 0x283c4e587ab12fa) (w 0x87c3ea87db0fa6 0x67e0cf847b0c36 0x283c4be8af3167d 0x186c17887d50fb6)) (q (w 0x426448f82a306be 0x216c48788f111be 0x1c26b80e9033e 0x13f427240e9814e) (w 0x219c41587330052 0x1cd423d89331136 0x176c0cfc9510d4e 0x24cc44d886709ae))) (q (q (w 0x1db437587d50fba 0x245423d861f0fa6 0x219c0cf4201800e 0x1bac3ee87d51136) (w 0x115423d87d30eda 0x25f449984d70402 0x1c48a861f0fb6 0x8061f58224833f)) (q (w 0x187c3e9876d033e 0x2484472909d1266 0x29c00380e9122a 0x17f44bb8c5081d3) (w 0x2cc3dd8108833f 0xc2c45e8501032a 0x156446981b5056a 0x21ac41785a91f3e))))) (q (q (q (q (w 0x245c1a885cf113e 0x24d437580b3800e 0x896003891708f6 0x63c1b485010241) (w 0x18dc05985e30a36 0x1c48b886b105e 0x25f43458787062a 0x8943b987770ee2)) (q (w 0x24d44918a0f1396 0x2ce2228007016a 0x254430485ad0d31 0x173c0ae85e31792) (w 0x3ac45e1903a8243 0x50404d82a71d7e 0x2bcc767812119c2 0xd442e78b050bc6))) (q (q (w 0x1ee43758f1311a6 0x2cc385876f0f3e 0x24ec44f886b105e 0x245c23d893511ce) (w 0x2d40cf84451246 0x38405380e9000e 0x6fc20f40b38126 0xd4478d80bd056a)) (q (w 0xbac17488bd11a6 0x24c0cf80b305ce 0x3a405a88e701c2 0x8e2059c0a7000e) (w 0x1d0c79781af04a6 0x36944f981310272 0x20741c1908506a2 0x384049800701d3)))) (q (q (q (w 0x3792090c0b3014e 0x1a9a0a0c5fd2126 0x438c63a85d50a36 0x19dc3a0875b07de) (w 0xaa41e48673000a 0x1ccc3028a950556 0x11ec4318897104e 0x1db43d58a0f1266)) (q (w 0x135c30d87d50fa6 0x1114003891311ea 0x50604980e10282 0xe2c7668e930ef5) (w 0x7620cfc5fd0cca 0x10b4111831b1802 0x19cc00286e70eb6 0x12e20d7c2ab0552))) (q (q (w 0x6ba112c007014e 0x1a3415582a9191a 0x328c7679083035f 0x87c23d85cf12e2) (w 0x25f459487ab0fa6 0x27b43ef868b0fb6 0x111430d87d51396 0x241a18cc4d7057e)) (q (w 0x186c3ed874f184a 0x3840cf82250632 0x24c05381210282 0x424c73d41418166) (w 0x33fc0d7419f8bfa 0x1d41e48ae51b7e 0x223c40f8ebd0b52 0x896490815d10b6)))))) (q (q (q (q (q (w 0x89218ccd1d1d45 0x1a2c4b8819f088a 0x283c3d58b2912fa 0x1f543ed87d30fbe) (w 0x426448f88f10c36 0x4840a0890f1242 0x1c070809309ae 0x48605982bf014e)) (q (w 0x29c05a809301d1 0x48400380e10166 0x3846fa812e814f 0x197c2e68a29000e) (w 0x6e4053866d0126 0x23a2059c0a7000e 0x87c7cd84ff02f6 0x29c059822b1f4a))) (q (q (w 0x1c0538fa7000e 0x3a61e6890a8167 0x24c090c3831ce9 0x2462097c0b3014e) (w 0x29c0978007038e 0x2d4c514905a8283 0xfe44ac417b8cda 0x5ea0cfc6650716)) (q (w 0x5ee05380b30126 0x4bc0bd8007038d 0x3b3c0d7417b814e 0x1eac4be868b0ace) (w 0x1f543ed87d30fbe 0x17f430d85cf088a 0x20cc45182bf16a6 0x24f449b847b10de)))) (q (q (q (w 0x5ec492812f11f6 0x135c07080a70282 0x69a059c0b30126 0x2cc09780a7000e) (w 0x1c0538ec50c36 0x128c06d8cbe814f 0x2ce34d8a930cee 0x23da097d0eb1215)) (q (w 0x41fa0a0c8e50546 0x384003897712b6 0xb6483f417b8126 0x1c0bd85f10da6) (w 0x19120bdc0e10126 0x24c71580e11c3a 0x25dc053866512b6 0x380c82041a78126))) (q (q (w 0x4dc11a807b1cbe 0x6e66f281af8422 0x1bac12890390acd 0x34008800f0402) (w 0x272c4f6847b1b1a 0x6e40d781c79d9e 0x6be04980e10a92 0x6bc1c381c71bc9)) (q (w 0x1f6c3e9897d0eda 0x3842a4861b0faa 0x69c2f885cd02f6 0x10747f2417b814e) (w 0xe0c6748355169e 0xb6473d41a7857e 0x5ec73d838719d2 0x38404981a712b6))))) (q (q (q (q (w 0x1c2ca417b814e 0x29c16c80e119d2 0x16520d3c17b0126 0xe1c003817b01c2) (w 0x1084053895b034e 0xc7a0bdc0a701c2 0x19e405986d50252 0x2ce15182cd01b6)) (q (w 0xedc53483e710f1 0x13f422580b30792 0x272c68d871708f6 0x23d44718fab05da) (w 0x2ce4e589ed112e 0x254435387350d55 0x31d206dc35f06ce 0xab40eb85630a62))) (q (q (w 0x259c3ee80db179e 0x8043ea89cb13da 0xbb430d87d30eda 0x384708838c8253) (w 0xab20d3c6e302f6 0x2374489856507d6 0x206c445885711de 0x1f6c4be85ef0b9a)) (q (w 0x2c820d7c0070c36 0x159c06d8479054e 0x220c47a82011d9e 0x1f6c4be87dd0faa) (w 0x1f4c3b686eb12ce 0x1d5206dc47b0c36 0x27b408484170b76 0x1b0403881d10166)))) (q (q (q (w 0x406468d812909fa 0x2ca4176835f16ce 0x1f7c34589670fb6 0x11ec3e9876d0dd6) (w 0x272c4f680db0546 0x236a038c61b0faa 0x135c03888e314b2 0x1f6c4be85cd0b12)) (q (w 0x5ec0d7821f0c36 0x29c0d385ef000e 0x41fc61290a880e3 0x379430d87db0e9e) (w 0x152400386650716 0x3d7a059c09301c2 0x3842a48de50aa2 0x308c17240db8126))) (q (q (w 0x3bd2084c0e11976 0x17342b381c51d1e 0x2cc06d805f0212 0x1c430d87db12fa) (w 0x2ada06dc0a70126 0x1c405980db0cb2 0x3dcc1344071814e 0xf341f185631c76)) (q (w 0xbb45b38901166e 0x243c42d888f103e 0x1d3c47882a302be 0x259c2a4891f12fa) (w 0x186c3ed8b290fa6 0x38473d88df000e 0x2ce03880a702f6 0xb746c582ff1195))))))) (q (q (q (q (q (q (w 0x19942e68567038a 0x1f6c4be8e7b0716 0x2cc2a4891f0c36 0x1c4053809301c2) (w 0x2d4a038c0a712b6 0x1c405380930bde 0x3dd41a1878c8167 0x24640b088ef11ba)) (q (w 0x1b441328c2e81b7 0x346c16681d712a2 0xa8c1af8b672032 0x66426682010dd6) (w 0x259c3b6868b13da 0x1f4c3ef89cb0e2e 0x42623d861f0faa 0x3e3c08482ed0331))) (q (q (w 0x36e7d38fa901b6 0x36a084c5db08a9 0x29c2c484d70166 0x2ce003807102f6) (w 0x1c473a838b0b29 0x24c07080b3000e 0x2ce62c850680e3 0x29c0498bc100e1)) (q (w 0x1c42a480b480e3 0x1c6053817b000e 0x24c4bd8eab1ed1 0x3da2053c07101c2) (w 0x5f427440b5801a 0x17f405a83f513a6 0x3840388b8d0126 0x7842ba89ba81b7)))) (q (q (q (w 0x24c2fe80a701b6 0x2d940708071171a 0x24c03880e1016a 0x167c09a89e8814f) (w 0x2d479c84230aa2 0x24c0388b8d01c2 0x38405a8e11014e 0x42d2053c0710126)) (q (w 0xa1205ac00709aa 0x36e1fb89bb01ce 0x1f8c06d897b01e5 0x29c1fb89bb0106) (w 0x3a6a06dc0710126 0x3841fb80db1d12 0x9ba06dc0a700e2 0xd4415b41298126))) (q (q (w 0x26ec25e810d0216 0x24c05380710252 0x1c26a825a826b 0x36c0388093026a) (w 0x38a41c68b8c81b7 0x24c04180e101b6 0x111a06dc0a700e2 0x24c06d84e708ba)) (q (w 0x36e00380a700e2 0x4d64828d45119d 0x58671486871719 0x152c2a680931df9) (w 0x4a4053417b814e 0x4345cf841e8253 0x5ec4a780f30216 0x12f44dd80a70106))))) (q (q (q (q (w 0x256c03880930252 0x36c0498121014e 0x1c4053816101b7 0x106479c40f38126) (w 0x2d2085c0830502 0x42c13789bb01d6 0x1c405380f31782 0x2bea038c0db0126)) (q (w 0x15ec6ae40a7823a 0x3f6c33a8da2816b 0x199c1c840db922a 0x1992079c09300e2) (w 0x6940708093045a 0x109a086c071000e 0x67a08ec00d0276 0x1c2b681a50afe))) (q (q (w 0x139c778811d1f5e 0x486003856d09d2 0x476274811d09cd 0xe3432c854d0241) (w 0x24c2a5856d021a 0x1c03881a501c2 0x44007811c8243 0x69407080931452)) (q (w 0x47603880070ada 0x1964090810b1cf1 0x384049810d023a 0x1c038856d034a) (w 0x384049899881c3 0x1c74097893c8217 0x102c06d8f0102a2 0x3e3c2748c670232)))) (q (q (q (w 0x384003856d0126 0x173407980711e02 0x5f44f540f38216 0x24c03880e109d2) (w 0x3ce085865901e6 0x1a0a085cb8f1231 0x2d94331410d8afe 0x1524070809301e6)) (q (w 0x1e0038071034a 0x1de2038cbb10c39 0x24e008800d001e 0x142a070c3830cc5) (w 0x22f2079ccbb1846 0xfc204411d85d6 0x5940b182cc807f 0x4a62e88da28243))) (q (q (w 0x3052097c4831a5d 0x1e0209dc4c50fe2 0x2cb4061854d0a96 0x32d46a741519262) (w 0x54605881510202 0x110415a862b0931 0x95c41685c9131a 0x25e432284e712ba)) (q (w 0xd4459681312086 0xd745f18da513e6 0x14340a88ed482c3 0x11042e084e7093e) (w 0x191446084a10876 0x19a0a8cb2d06a2 0xadc6cf80c904c2 0x1ca4363810082cb)))))) (q (q (q (q (q (w 0x235c24d8e510162 0x5440b2830d0c56 0xd4459690430c8a 0x157a0a8c8c1032a) (w 0x11c15e843707fe 0x52c349830d0a66 0x1a9c4a888d7067a 0x12c47908e51074e)) (q (w 0x28343828729020a 0x2c428b851b141e 0x1f2c38587110e1a 0x54447e8ab904ce) (w 0x229c439883702c2 0xbac0ca80d70942 0x39b20a8c8eb1182 0x6d42ad40e781ce))) (q (q (w 0x5ee278893082c3 0x67e14983611931 0x69e0df81df0429 0x24ba0d7c767124d) (w 0x71e41d81b989e2 0x74623e847b1239 0x78629c80070a79 0x80630d89c10ad1)) (q (w 0x12520dcc1b91231 0x782108c91b1872 0x3d34829421f830a 0x1fcc59242259236) (w 0x8b655d84948457 0xf3450789cb185a 0x45c08a815684b7 0x18d4102820d05ba)))) (q (q (q (w 0xc2406384cb1ba2 0x8362bf8630822b 0x6e2132c4f11231 0x7d434f41b99076) (w 0x15643058dbf0486 0x132c66c8a8084d3 0x1f2c475426f891e 0x1d243b68d668503)) (q (w 0x1dc438683dc850b 0x16e44e642ad95ea 0xb66712849a857b 0x20c0c283fb1995) (w 0xc7626282d90637 0x18ca18fccb91335 0xc7a1a6c4c5061a 0x1c841c9431f898a))) (q (q (w 0xf422080851b86 0xd5663883b907f6 0x14ec6e1808516e5 0xf4c104872119da) (w 0x3d84033438d8882 0x2d7c064838d19be 0x3bc0788355097a 0x199c314857f063e)) (q (w 0xc7c18e84c5069a 0x332a18ecc150afe 0x3a9c18e43559886 0xe3651a88f4863b) (w 0xb6218dc31b1c49 0xb6626084bd030a 0x1c3441f8c1705a5 0xb4e39289c30e52))))) (q (q (q (q (w 0xc76262831d1391 0x5660ac8175032d 0x2f3a0bac4971e21 0x7445c341979326) (w 0xe461b588e0871f 0xece46087cb11f9 0x24aa1dbc8071239 0x3d621eec92f0b62)) (q (w 0x243a1f3cbe31326 0x1c0e8c38f03a2 0x13c4470438f9872 0x23bc27888f287d7) (w 0x1e65d3807887db 0xfc406783b117b5 0x41471e84071842 0x654363870d0e9a))) (q (q (w 0x1dc403c43f18082 0x2ae203cc7f90e1a 0x299a1faca6715f2 0xfe628c807980f2) (w 0x3b7c03c43fb91e2 0x25ec00c4079928a 0x249427a891d1fe2 0xff62b681b88033)) (q (w 0x13b425b845f043d 0x20821ffc9db09d2 0x27ac0f590cf002a 0xc0c4168b73199a) (w 0x1f840548a42882f 0x107e27a891c8833 0x21c44a24421924a 0x1e603c88e88863)))) (q (q (q (w 0x22fa223cabb020d 0xa1441a407980f2 0x23ac00388e0850b 0x229a225c5190a1e) (w 0x2a8222ac893000e 0x249a23ac621130a 0x3a421d9c8eb0766 0x17ec19c83f30b36)) (q (w 0x288a249cc5d07b2 0x19246a244a39d16 0x1d3434587bb1ca2 0x11dc2aa8c210ea6) (w 0x2ffc0bc8156894f 0x2a52255c30f160e 0x12e61e684771422 0x23a214cc5af0531))) (q (q (w 0x13366c488fb0546 0x2492272c9550ad1 0x26743d9407980f2 0x28fc2a784c50aa2) (w 0xc34784450780f2 0x11dc28e83f08a17 0x3944394890b1fde 0x25141b5886f1066)) (q (w 0x235425088bf05d6 0x23a428585070ac2 0x3a425343f180f2 0x24644a288d51216) (w 0x6946ca83f1117e 0x39ea1f8c3f10372 0x28b4286850793d2 0x44007800d0c9e))))))))) (q (q (q (q (q (q (q (q (w 0x280401b81128a17 0x1dc43fc889c8227 0x1c59e45179aae 0x4443645319d0e) (w 0x2cf229cc00d001e 0x3468c87c7034a 0x343229ec00f0022 0x3400780111a32)) (q (w 0x14e4316855f8a7a 0x14f42bf8a428ac7 0x14e426485630abe 0x3c00680111a32) (w 0x1fec5948d448a73 0x146429eceb30c96 0x13c439180071d0e 0x3400885391cf6))) (q (q (w 0x3429e455f801e 0x44a29ec00f0022 0x14e4008800f001a 0x39ec28c853c8227) (w 0x7cc089453d8a72 0x342af87c71b02 0x1552089c00f0022 0x3a1c00388950a1e)) (q (w 0x14e473d81130a7a 0x36340978d808227 0x1eec18383110ee2 0x16a444a86090b96) (w 0x15f466180070b9a 0x44c3ae857f0bfe 0x39ec01e80371846 0x3400884770a72)))) (q (q (q (w 0x1734873403d801e 0x1ecc3338b4d0c7e 0x359c3b98b291002 0x78473d8007112a) (w 0xf46f284770a72 0x44e007800d0022 0x379408990d91d0d 0x42a429c8e7b007a)) (q (w 0x355c2918b46807b 0xf430d8c508227 0x14f64ae86448a73 0x141e28685190a0d) (w 0x299432785730f7d 0x3c0068cbb1846 0x141c3e989c30022 0x14e4008800f001a))) (q (q (w 0x1841a78ba08a0f 0x3c0068f55027a 0x3ce0798c1c869f 0x341a7880b0e41) (w 0x3ca29cc011001e 0x1c29c40f383e6 0x141c74380f306ba 0x14e6003859681e7)) (q (w 0x3cc6f785071d0e 0x14c6283853081e7 0x1dd44f48a4b2151 0x38746c08cc9032a) (w 0x4f46e88f870162 0x7041ab83bb1d86 0x1f1c003806500c2 0x186c3ee878b0a62))))) (q (q (q (q (w 0x3400885071d0e 0xd5e01e8c51001e 0xe9c6df83410d3d 0x36340ca8aaf179e) (w 0x83c7c38d8105ce 0x10a40da87571ba2 0x2dec2e480751c92 0x169c70e8093176e)) (q (w 0xdc00d8c230c8a 0x3cc00381f304a2 0x1f5450785310f8e 0x1f7c34587d312ce) (w 0x442838e870c36 0xf4628800f001a 0x20121abc357053e 0x3ce01e8c5101e6))) (q (q (w 0xc2c06381570221 0xd5c19e80f31b02 0x14c43e380371976 0x4430d87df0d16) (w 0xf4628800f001a 0x3ce12e829e806f 0x225401b84f51bdd 0xde2838e87000e)) (q (w 0xd741808e731b01 0x3c61182e51b42 0x314c01e8c511976 0x1c843ab4157806e) (w 0x440078d8d16d6 0x55c01b8c53001a 0x27e43e989670ac2 0xdc629803d18a2)))) (q (q (q (w 0x3874606809282af 0x1f6c59481570b4e 0x314401b8c5313f2 0x14e46f74157807a) (w 0xbdc628415782ae 0x97601b8c53007a 0x185457d864905e1 0x17a4229856a86af)) (q (w 0xf7c85444539482 0x5bc2f589510ce6 0x2994229864d0ad2 0x38f41688d09054e) (w 0x6c01681cf06d6 0x3c008800d04a2 0x259c4e187db12fa 0x55c74386250fa6))) (q (q (w 0x314401b8c5305ee 0x270c2854251807a 0x55c74386250fa6 0x314401b8c5305ee) (w 0x9443df8573007a 0x3c0068cbb1846 0xd3c60e41578022 0x1c65d835d05ca)) (q (w 0x308c2838e870a92 0x175418c81571bca 0xb414e8ae51696 0x1a2c3ed8b290036) (w 0x283c2ac81bb0fbe 0x314412e86210faa 0x152404985a9007a 0x4400681571bca)))))) (q (q (q (q (q (w 0x3601b8c53001e 0x2392007c5a9120d 0x392c6d24011952a 0xce41c0813c8037) (w 0x8e2016c3511b4a 0x6ac6e58413207a 0x15b405e802d04a6 0xadc06282b519d6)) (q (w 0x246a016c351061e 0x2574390403782f6 0x6e1a8801a8127 0x4f41f983950669) (w 0x204049823882af 0x94c333802d02ae 0x2f400d82b50356 0xadc0628ceb0ada))) (q (q (w 0xd443218351061e 0x5943158acc8037 0x1c8454e835100ca 0x126c22085fa805b) (w 0xce431581578932 0x22e4561890484a3 0x1e0c57a856704a7 0x3cec80f8f370ff2)) (q (w 0x249c5ef890c84bb 0x71412e893f1272 0x20546768bbd0a96 0x3054286882d072a) (w 0x170421d844109ce 0x94415b81651b06 0x369419c835d02fe 0x169c333801b06a2)))) (q (q (q (w 0x94654e802d0e42 0x170411c8283042d 0x59402481ab1b96 0xd443158627056a) (w 0x21e54e80870036 0x12620d5cd7512b9 0x1c840d585c90882 0xb43908251010e)) (q (w 0x9840d681c2805b 0x18c0308492810f 0xd4418680871f46 0xce2043c02d0e42) (w 0x32c6838b7b0b36 0x1c840168087056e 0x7ea016c01b06a2 0x2de2043c29d05ea))) (q (q (w 0x25ec6da80970b3a 0x4c54e8667165a 0xada065c02d002a 0x27d43c141ab8606) (w 0x97603283ba84a3 0xb4009835119ee 0x3fac12b8720869f 0x30404983510672)) (q (w 0x4c00d834f1a0e 0x2141ca401b805a 0x1941ea849c8127 0x30c15b8cf70c56) (w 0xb400980150036 0x198a00dc351153a 0xb6343866108ce 0x23921a7c38b0019))))) (q (q (q (q (w 0x193a1ddc8d1060e 0x354a1efc64b04f2 0x355a229c52314c2 0x35ba249cd531356) (w 0x1044093450788fa 0x49e15282a70cee 0x2eac1b88d2912a1 0xa8c304860b08de)) (q (w 0x142e1808bfe88df 0x148e47882a311bd 0x22e2298cc3b0cc9 0x14e647a88e31572) (w 0x23aa095c12b09d9 0x1f4006455f85da 0x24aa03dc07b00fe 0x120c229407d80ea))) (q (q (w 0x114e13081c280ff 0x158e46085d11175 0xdde2f583770c99 0x368404081831f91) (w 0x25ec03d456b8606 0x14dc006405f80be 0x28ac3318e4d0a6f 0xe1c1c2800c8ae7)) (q (w 0x15ee51585730aeb 0xce4199817f0729 0x242c1cb8904872b 0x9a62dd82688b0f) (w 0x6c1d9815117a1 0x43ba0a8c38f124e 0xece00d8faf082e 0xecc2bf84cf1391)))) (q (q (q (w 0x3504006415182a2 0x14ac29784b51616 0x432c6b084028767 0xae40da890d091e) (w 0x13a47508d0707b6 0x243402484770766 0x15fc18689c90946 0x13c4498848f02a2)) (q (w 0x105e1bf8d3e82a3 0x24a2c8c1c515d9 0x112430440938106 0x19a431844498bb2) (w 0x376c51e8c468b2b 0x7a2cbc30917fe 0x7e0828107013a 0x35122cec57f1645))) (q (q (w 0x136c2a3422b8456 0x119c0f0459f832a 0x198c33090850b63 0x394445945b38cce) (w 0x15ce2b98b0106ba 0x243c28784f71879 0x222c42b84770ae6 0x23fc00389111036)) (q (w 0x306060807a8ae7 0x171e0628301056d 0x322e5c18703c1 0x178e6fc8df716ba) (w 0x32622f7cad51a89 0x17e61b2879717e6 0xd841b1833f1ced 0x241c7ce8c9a8bf7))))))) (q (q (q (q (q (q (w 0x231404488d08bff 0x33346bf89a28c2f 0x192618682b68c53 0x1956472889d1255) (w 0x197a01cc0ed0071 0x1ea076c661030e 0xd9447940af815e 0x23f414088c08ceb)) (q (w 0x232c54388ce8503 0x120c4984679918e 0x120c47046a9924e 0x11f445b46ab91be) (w 0x11f446446ad9166 0x11f447f46c1919a 0x11f448946d39206 0x133c50e46dd9252))) (q (q (w 0x208400981ee8dbf 0xb62371c2df05ba 0x2c0448746e5898a 0xf946728a868e07) (w 0x103e2078e428e0b 0x1c462f885f30019 0x2ba22f0c5e11181 0x832391c5471622)) (q (w 0x16a42ae473f8622 0x157676487f91692 0xbac06b8a9b0e31 0xa0446088eb178a) (w 0xf9c2ae88fd1502 0xfd4472455d800e 0x24fc47b89211176 0xcf415c81b50aba)))) (q (q (q (w 0x123c6d682df0c8a 0x18ac3138119078a 0x143475684cb1ad6 0x78423380071de6) (w 0x139c5ac8b5f18ce 0x32c7da849b1926 0x324c63384e71092 0x1a82233c0cb1d5a)) (q (w 0x854314897f1472 0x106c03d81b10a9a 0x18f415980971d86 0x18ac3138c15000e) (w 0x32c24f8f5716b2 0x119c24c84cb0092 0x984315805a812f 0x127c7ab843b0b92))) (q (q (w 0x32c5ac80970c8a 0x24e202dc4670932 0x1ea04bc90d17be 0x116427340cb8a9a) (w 0x116602d8ed884c3 0x69422c854b00f5 0x2dec761445980b6 0x152c065446780c6)) (q (w 0x231425c88ec8197 0x157647b88ef115e 0x3f6c46e8e471351 0x12e446b45c99236) (w 0x12e649f88c1121a 0x268c314ce111475 0x2722315c00713d6 0x1064056857f07fe))))) (q (q (q (q (w 0x1c59683030c56 0x12e448d43ff8026 0x4600888da8833 0x1c343458bf11f02) (w 0x3b243fc87ff1692 0x15747d882e70832 0x19467b833d1b2a 0x219422f84b7084e)) (q (w 0x2a427684e90a1a 0x4c59680cd015a 0x1164003801507fe 0x231a054c05b034a) (w 0x129a056c9072156 0x3f0446844a7879a 0x155225ccf6b094e 0x12e4112455d8a1a))) (q (q (w 0x2cb420c83e7015a 0x11641ff800700b6 0x42112c05b034a 0x2d2438b83bf16fe) (w 0x3182008c7f90fee 0xea225cc74d1936 0x3dac25c8729032a 0x391c06d40118022)) (q (w 0x246a008c011174a 0x461f3801102a2 0x4206dcc5f0751 0x192410b833d0522) (w 0x46405583db0af2 0x139c27484c30816 0xffc02484cf0766 0x2a40038b2d08b2)))) (q (q (q (w 0x8946ca830d0afe 0x3d42008c05b034a 0x432c1b940a99936 0x23f41c788eb0546) (w 0x3f0446d4225927e 0x3f04476437391ba 0x5041b982a311de 0xf9c5ee80a88283)) (q (w 0x1c59682250282 0x11ec4c8437380b6 0xece5d285c88753 0xecc23d83a91241) (w 0x3bac05487f91692 0x2cb41f3822506e6 0x2f1a054c05b000e 0x191433b833d0236))) (q (q (w 0x169c2dd85b9036e 0x11fc24085570ab6 0x23dc415889b10ce 0x2c467981168237) (w 0xc3c233811b092a 0x177c50789cb0e2e 0x8ac1e689d50bba 0x2454483814105d2)) (q (w 0x24fc47b88e511a2 0x1c59683e70992 0x694054859d0096 0x2b208bc01100b6) (w 0x2b61f38fa1152a 0x46e46b8bef1219 0x270c3dc85a91936 0x5061f38791141e)))))) (q (q (q (q (q (w 0x2b45d285c911dd 0x6942ce81170282 0x16c59680110152 0x18a417040a9800e) (w 0x1c06580e505be 0x6940038b2d0612 0x46054801100b6 0x16e4808fc11241)) (q (w 0xc0c2a68e231485 0x2b633486828153 0x1c0d280e58afe 0xc4469841178022) (w 0x112c46f41418996 0x32e5a080ca844b 0x396008800701c9 0x30421b9c4c51e11))) (q (q (w 0x25c49f43a98cd2 0x440038594812f 0x2c3c2c343b3861a 0x25e78080971e76) (w 0x4404b8c15035d 0x17141d98209000e 0x25e07281170022 0x13dc02c40e58b06)) (q (w 0xc741d440598e7a 0xea62a48096822f 0x12ec5be43b3834a 0x22a21ffc8031d1a) (w 0x252c1fb83ff030e 0xffe18484c91812 0x18d2225c6670c5d 0x3ac18f44598996)))) (q (q (q (w 0x12ee0638f148973 0x36822bcc66714e5 0x9ea2c3c2e10362 0x370c03d459588f6) (w 0x42b451346299006 0xa742fc462b928a 0x23d449488cf1172 0x247c5d788f08bf3)) (q (w 0x22c2324c8df124a 0x3df42578a8701ae 0x13d448146a1a1ee 0x1cf60ca88be8e33) (w 0x25123a0cbcd0979 0x216474b47439f9e 0x436448e47458c96 0x1d1e49889291206))) (q (q (w 0x11dc2a384f50e79 0x143c49247498a1e 0x1fcc3844755925e 0x23bc7f1810a8eaf) (w 0x3fc482410b9226 0x3d23acc8cf1172 0x4c09e40f58026 0x5600a813c8027)) (q (w 0x1ea04dc09b00f5 0x4e403d40ab8156 0x2f605e807a8273 0x1ea05fc0bf00f5) (w 0x4cc03d40ef81de 0x4b6096807a8267 0x3f4203dc0c300f5 0x3942c040c38266))))) (q (q (q (q (w 0x4f60c0873a81cb 0x1a820cbc2bf032d 0x18dc42046a18942 0xab617582ac8e77) (w 0x41320e3c48f038d 0xafc169475d8c6e 0x15e02b826885a7 0x19820e9d00d03a5)) (q (w 0x1ec24f42698cce 0x152c2a6823a8ecf 0x1a8c15e8b4a8477 0xa745538d1d0632) (w 0x2a9c68e86a48633 0x1dbe2dd85b90c06 0x1dd62ef836d0c99 0x38b22dec5bd1ecd))) (q (q (w 0x184427b8e510b76 0x2ca434581cd2146 0x1fe43fd87ff15ea 0xa74409884f0c96) (w 0x423bcc5d7118a 0x6ec616477ba182 0x107413047818b76 0x23b2130cec32016)) (q (w 0xac130478d951e 0x1e34015c5a70a9e 0x23cc1df88fb091e 0xefe13686a284c3) (w 0x11dc3848613012a 0xefe22b83be8f67 0x6923dfc5130e89 0x1d8447a47c59f9a)))) (q (q (q (w 0x1f2e27888ee8f8f 0x2bd42eb87c7063a 0x1f1447987bf0ff2 0x23ea3dfc8f511fa) (w 0x1f1447987c789ea 0x199c62a87ca8fc7 0x23cc18887e30f7e 0x6941f643118f8a)) (q (w 0x353c7678cb287db 0x18444788bc90d36 0x7340e48a7d0b76 0x23143af90a3053a) (w 0x204c441884f0f7e 0xf6c60f877107da 0x1fec59484f7071a 0x175c32587f915ea))) (q (q (w 0x376447d88fd0a26 0xc743b041c991ea 0xfb40e488af0ef2 0x1fe457a8dd911f6) (w 0x144c47a85d70c96 0xfec45741c991fa 0x23643af87c5063a 0x23b20e6c3ed11ea)) (q (w 0x1dea1c6c8f521b2 0x7341c688f1063a 0x175c47d81c911e6 0x23f41f688f51bb2) (w 0x7361838f088393 0xe364168b730dc5 0x1f1a1fdcab70f8d 0xa1445746e38cce)))))))) (q (q (q (q (q (w 0x18bc60884cb11e2 0x23d447685830dc6 0x72400388f307da 0xb42e5475f918a) (w 0x1d842e6865f0cc2 0xf94258877312fa 0x23cc4788f270906 0x236418888f5000e)) (q (w 0xd340e4875f11da 0x23cc371875f07da 0x23da188c1c9000e 0x120c2878de707f6) (w 0x23cc31984c511e2 0x1b8c4768307000e 0x1c479875f0622 0x72647a83ed0392))) (q (q (w 0xaf2188c0ef063d 0x3b8c30985df0d46 0x31ca1a6c47710f2 0xecc70443ed8a3e) (w 0x1ee41f6834d0bba 0x9843cc8a0f0f16 0x1c47e88ed08ee 0x13f428084ff11e6)) (q (w 0x220c427848f09e2 0x149c44642619026 0x45c45788f1032a 0x191c0e4857f0282) (w 0x23c21d9c51d08ee 0x387c46c83ff0a4e 0x15543db88af1386 0x177428e81c91c12)))) (q (q (q (w 0x23ba1d9c3b3118a 0x310a1fdc2611f9a 0x23c460a8ccb078a 0x6542a3850d0a32) (w 0x1d343c583fb115e 0x23bc23b87bb0f82 0x18e41a5452784c2 0x65434587d1177e)) (q (w 0xd322e5c2f5053a 0x2d2c2e5878f07da 0x204c441884f118a 0x152447b43ed88ee) (w 0x151c3c189c30ec6 0x15fc08b88f10a32 0x724457819507da 0x23bc1d984770c8e))) (q (q (w 0x23b41fd852704c2 0xfb62d58ec68767 0x23142aa8a71115d 0x23c4287862f0afe) (w 0x23b431f86431cc2 0x23cc27a88fb0cce 0x72413088ef000e 0x2314183820c87f7)) (q (w 0x1e2446c8b291696 0x7240ca85470e46 0xfec26588af08ee 0x23c4241850f11da) (w 0x18fc32185a71cc2 0x23cc27a88fb0cce 0x83613088ef000e 0x23cc130c5490021))))) (q (q (q (q (w 0x141427b83fb91f6 0x13cc1fd45278392 0x23f429383b30a06 0x1ea0e4c1c9041a) (w 0x60c07a420d8aa2 0x15342a5807a8767 0x268c0c18e1487f7 0x34ea293c30305ba)) (q (w 0x522e5ca410bd2 0x4a2eecf9302fa 0x22122eec5dd02fa 0x287c2be45df8a52) (w 0x1b8e18784588c73 0x14da3afc139015d 0x131452345358a6a 0x1d861808cea8a6f))) (q (q (w 0x120c29280d5095d 0x283c85c85568a4b 0x1c27a88e08ef3 0x1efe2c18b8a8ef7) (w 0x235a3e3c5a90745 0x1f2e4a288eb1b9a 0x1f8e1d087790fed 0x6fc03383d301dd)) (q (w 0x39bc13f820f0382 0x34b449e47e783c6 0x200623b87228fe3 0x197c33083850a69) (w 0x2a43348b8a870b 0x20ec0d284c90946 0x1722054c637098a 0x6942a48f3d0b56)))) (q (q (q (w 0x13fc41d856d0392 0x27c2054c4c50152 0x13b4678800d1c22 0x154402f8139082e) (w 0x17268568936882f 0x8da20bc54f082d 0xc440328831105a 0x1c64983d51e32)) (q (w 0x1d9a11bc5490aa2 0x200e11b86618aa2 0x3d5c24f8d9d07a9 0x105c2a788030b32) (w 0x16661fd8fae87ab 0x442b687cb0391 0xb423e5c007012e 0x6340a781f508e6))) (q (q (w 0x18ec3658299080e 0x259c3c38d8f0ab2 0x283c4f08b290e9e 0x1b1436486c30d8e) (w 0x230402082ef0206 0x2c413784cb08ee 0x23ac3e5849f0932 0x21cc2e282091e02)) (w 0x444a288a7106e 0x17542e9809711ae 0x40e003890d127e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,777511577262185825676904652828),(2,15089733908562725355524),(3,2089179),(4,1261055728110739476),(5,2194800032385321308686015562851482927395126465505192361988),(6,13825851550),(7,15704367176),(8,139104932937947),(9,981874339568910491),(10,981891931754954907),(12,76170517953963501185941590),(13,16980582587),(15,693329840980671586912967008264),(17,23891640325),(18,188186834760201105790816354310),(19,69787045917105689040612194900787642372),(20,229253879095315),(21,1139539913039577197),(22,1153061706232447158),(27,139652608196734),(28,873798943896756375),(29,837769596450103320),(30,136903023509662),(31,1477255999693332548),(33,145138219417609),(34,145140366901257),(35,145140367032329),(36,1245321),(37,1376393),(43,911231467370471963963993227268),(44,11990793517261694042116),(45,1053959969072398421),(46,16980074605),(47,1058467972921122978),(51,13691617436),(56,68727597400120),(57,14942214005766452543494),(58,8121049124),(59,1657384041399656481),(60,9372081014210508816508),(61,117111008805013),(62,1053962167693033508),(63,572007186294161470),(67,1333088032240467993),(68,210015244607547),(73,139651869827254),(74,202317388046415),(75,136904902926505),(76,8633832897761170505801),(77,13020446739),(80,1270064574820999191),(83,495452588758982697),(84,1144051209114148989),(85,106663500800149),(86,1144052860529213609),(87,873787398487720084),(89,117279824591111735830773764),(90,9408915964910835785887),(92,1243008891927830546),(93,10256777031044749778962),(94,106663500783765),(95,959373384130699413),(96,106663500816533),(97,8633950029289935356063),(101,127007888736440),(109,1418667971509092384),(111,10256632915856673923090),(112,1153061707239088311),(113,10256777044239291965458),(114,128658498699483),(115,127008022667415),(116,138546787295301),(118,140754603065503),(119,968380584794800279),(121,15906250926),(122,963859941059395735),(123,963870386419859607),(124,117659959255191),(126,1049465171914481850),(127,1333105624627839001),(129,75264266396696284111028335),(132,196819494035503),(133,76170960747892609088028756),(134,140754200354985),(135,196828621234214),(137,572017631923200022),(138,1121513417485918361),(139,9372067513309446447273),(141,1657464312124391532),(142,1116976278525124663),(144,11437233557518980227103),(147,2433861836607928409737972631427313985704641059885557006340),(148,199020128329802),(149,120410080534685),(150,873801142919995547),(151,1540281106178695193),(153,873801142920011931),(154,1657451117984727142),(156,986394983572717723),(157,1121516718168645818),(158,1148546563276267675),(160,1121523315103834265),(162,136904970035412),(164,1441185969646010397),(168,628950013702582778084268687445),(171,1067471873238204571),(172,12684894363),(174,202317522362413),(176,23892107332),(178,8744716069821761413304),(179,10330604554030355259400),(180,17613853160288775911932482322849480708),(181,14647124667723489001476),(185,130869688371029469389119510),(186,65592084914384825035800735),(187,9297996782744386895935),(189,139652607492181),(198,479138343718855139320924615017064696954884),(200,1612358492768493606),(203,11438125272444625674278),(204,138552693669942),(207,1441184319506030617),(210,136904634491092),(211,8560118013149324796040),(213,136901815623828),(215,1144052859253997654),(220,16913219796),(222,1315075283132653602),(225,94569275629730),(227,16913219669),(228,16711630906),(230,9372081033454244257961),(232,119861130461267),(233,487301464823445746391117217471114470621188),(236,10846928735012546469922),(237,10847144907794660253730),(238,6004321182253668927820097734909960),(240,122609909481630),(242,13356577745122995585098),(247,1035923583082487970),(248,1035927981531652258),(252,1720492717882990702),(256,66527366266918),(259,572008835225968695),(260,129758010237125),(261,66527634784335),(262,129206912041109),(264,102768066577119801248350228),(269,193134968324319696343904960528),(270,1144052859253735478),(271,122609909481623),(274,117659958763574),(276,1342130966160039973),(277,572017630715011113),(278,12544614679188678934565),(282,1058450378587398298),(283,5050904370040281170691402300342455),(285,15503384725),(287,22012264465),(288,196819493969958),(291,202317522141229),(294,140204713124075),(295,130870204740245898366631972),(296,194072325898302),(297,1585393522872991838),(301,15385413279184535044169),(302,16979959956),(304,139104932913371),(306,138552693194843),(307,391845606865444884),(308,1148557009912447166),(313,210015244574767),(317,1860056470931521615),(318,574473698252265855907775398024),(320,628929761722884719154557542482),(322,3800439154583913439257),(326,15638159557),(327,77077802474867196211576995),(335,11879694508),(336,11879678120),(342,1042376646128207530002818924548),(350,1747456580682645508),(353,1720444883825385559),(356,124834799207883084621340695),(361,6511270041899372280465039273943090),(364,7969961830873688359064),(376,4464575970687882510377),(381,195720318132297),(392,616563660731806544807962534050),(396,4103772690920524066240070273324142393523486724),(397,5050889508714959215060229928706197),(398,1139547609352544425),(399,9187514494833447706774),(403,140202631618623),(411,1004406083547381919),(418,578493317627761946534930953163900851453958),(421,307032101584110996091390001156),(422,61147063865267412328170725057044201476),(423,1148531167496429742),(425,104465886896278),(426,812163929594803230750234189892),(427,886403455987681030135773323305),(440,118477608298068373619736582),(441,9372081033454177394872),(443,1720444883556589615),(444,210015244214303),(446,115463853326510728799469599),(450,1153061708313059515),(454,5152301559151106050358877644718232),(455,117661972283475),(456,981884782848458815),(458,9371792768990950310058),(459,8523849831),(461,1121522765482229913),(464,1720503715952058423),(465,486435494503718932),(468,136904701599913),(473,963875334557728919),(475,8043744286523381202967),(477,9187532492732100952104),(479,117572131562575955409108998),(488,11953868503918762827842),(490,1121525514530103479),(491,1053944579600760895),(492,112162736734356),(494,1135035763588440154),(495,210015244501039),(499,139650460467263),(501,119858981937206),(502,572025879334150217),(503,12027736546106405347394),(504,76776087826057168893968508),(505,103366643802266),(506,572004985391734809),(508,69824827285529),(509,15503892629),(510,138555176943803),(511,1121523315238166681),(519,17780270328602092265278209970992627716),(521,1121499123834806441),(523,129207314636983),(524,9371999948316764995710),(527,119861129748566),(528,138553096585302),(533,1486240109874995269),(534,896368328881499156793367478314),(536,139654889947262),(538,202317522116677),(547,84631596027065089589977096),(548,1657521482702315599),(549,1148557009912398040),(551,544982289659535380),(553,130303403532450),(554,8456454161),(556,1121523864859771033),(563,16980459677),(565,193528073011232),(566,1585314902892421152),(567,4371447006065925926298224186448515077240913926),(569,1927017100693637863179502787624964),(570,563016481055899684),(572,2089281327771555914135819929124868),(582,14757800630218742456355),(585,572007186294095894),(593,127008022913193),(595,572003886819516441),(597,1121514516997415048),(604,75264118741675603614163097),(605,117110270623897),(614,93701049016916505224740902),(616,103371644043195082955440182),(626,59485042114989304906479123748639342596),(629,1035927978377003071),(643,66526561083442),(644,69826169618494),(645,118210252169369),(651,572007186294038550),(656,1540287703517159503),(657,963872587053187123),(658,1540281106178498585),(659,9187442426242279981208),(662,14499483149046451929092),(664,631421359829732681397136998572),(665,534977051501762795910669878080344730681348),(666,140202699579566),(667,1121523864994226359),(668,93700237360177263883894871),(670,139103993036956),(673,11806344093673095364656),(682,51681945788441),(686,122600445779993),(687,1144014369366941753),(689,1144042958414012440),(693,9187514477238241476767),(694,136903896236219),(696,104465886863513),(697,32156604489003147020482326498209882182602451157033),(698,140201558532283),(700,9408979025202230526120),(701,1153061707843297467),(706,1144052852139614315),(707,1035929081647267990),(712,1333157302681018376),(714,1860056470931546191),(715,9372067503961651208345),(716,1121523315103948968),(718,1121523315238051993),(719,1585317101982801945),(720,1076489516310028442),(728,131406606549150),(729,77078356174458872433131710),(734,38094646352575030115476774174121510233378448785412),(738,16913375466),(739,103366375219353),(740,1144052859253260399),(741,1720571878760570959),(750,119857237680279),(751,14094852773211485650975),(752,1144052859253489688),(753,1153061708111732919),(755,1720444883825049647),(758,4612181473767207813180),(759,911220592314152486452484046889),(764,69521278246019214779342950),(765,2988656300256535822340),(767,1720503712999268424),(768,139654017630367),(770,23891632196),(771,7047228253789777281062),(779,14094366416892758843432),(785,25233924151),(788,7932973754488771240105),(789,9372080964728391524414),(796,71939646596765414036332702),(800,140754468315284),(804,76170813101868131454091350),(808,1720444884026638395),(810,14094366434485884412010),(811,6673167803662459181015948599541764),(814,8437791912773123433274960552968196),(816,129206912057538),(823,25233924121),(824,11807055747626371055648),(825,14499438098204019703812),(826,981886981871714367),(827,14647012050793696116740),(828,103371644043187386374045736),(829,14942159955973048942596),(830,1441182670104338464),(831,14794631044877875544068),(832,15089787958356128956422),(833,140754200363177),(834,572015983461122086),(835,113812272791734),(836,117110606168217),(837,3547457),(838,27716632626),(841,3252489),(842,3318025),(843,66526158331940),(844,14499483139698522718212),(845,14610163604140780027908),(846,14794640053176776130566),(847,188180185631299740482142339076),(848,103371643899063402205208658),(849,14351918195407746891782),(850,1582216129875072045039775274549252),(851,14610172612439680614406),(852,1144034166481862739),(853,981902378725433398),(854,981901277200539672),(855,123313754401981196552126482),(856,118780282578426337146978322),(858,2285845),(859,3252501),(860,128107803246805),(861,3186967),(863,3252503),(864,981901278274281512),(867,3449113),(869,202317387866160),(870,3547417),(871,3186971),(872,3219739),(873,119860995186760),(875,28454830130),(876,28253503538),(878,1035947775290556499),(879,9445854479708478431384),(881,136904768659609),(882,9187446939738518765720),(884,3252519),(885,1540278906819895327),(886,8437791912773123433271112262270980),(887,122608164495519),(888,3449129),(889,3481897),(891,3547433),(892,3186987),(893,3219755),(894,112162871017627),(896,1400721750908461150),(897,9445854478605006585940),(898,3800452665383399792678),(899,14351958748145626693636),(900,202317522370633),(902,3449143),(904,140203773485214),(905,3547447),(907,3416379),(908,14630756424),(910,563009331009085466),(912,16980476091),(913,28412966863751764668317721),(919,136353804886212),(920,3416411),(921,27985068082),(922,3219787),(924,1459212463790161989),(925,1711496515489841277),(926,138548666662945),(927,1153058409308037273),(928,9408812373322172489902),(929,1144052856032034879),(930,1720501513976012894),(931,1144040763820785754),(932,12987642818566613033033),(934,3449161),(935,3481929),(936,3514697),(938,1135026967227105375),(939,210563859578953),(940,10921508411919527886884),(942,1711484419116605548),(943,8080547705427703546004),(944,117110606323865),(945,210015244607575),(946,1603418369159520364),(947,117111143284898),(948,11806488197316097802265),(949,96722699402085137442635832),(950,3383639),(951,435579874908218533125433120455036378333188),(952,3449175),(954,25636626479),(956,1878137948241305708),(957,140199947378742),(958,61146719136105276991235381212508897284),(959,58829576937513),(960,1603328201487392809),(965,3514721),(966,1603383729173733434),(969,1121496923871953046),(970,28254445676),(971,210015244476475),(973,12102199111828741521478),(974,1697901044883292168),(976,572017632728301606),(977,572013783833763913),(980,3383659),(981,3416427),(983,9408767322481753350302),(985,963228575724355001775642771462),(986,1148518522038804630),(990,3023201),(991,1153058409241043112),(994,136904634491033),(995,481931894876348436),(996,195720317870121),(998,1441184869865873447),(999,463903750927867945),(1000,1441184869328953369),(1003,524942798422984834207428886612),(1004,1441184870067265577),(1008,101166345371796),(1009,616564870211037497639274643511),(1011,35727323027769184708528770593538105480),(1012,8458651263486426340319734364782633),(1014,70126220762173494374244488),(1016,13356577745123197026346),(1017,3137905),(1018,1603401321359818837),(1024,28412966863747916377620505),(1028,100066833662009),(1030,4686036004053235204121),(1032,4612172441276031369264),(1034,12617973923),(1036,1035932928931324066),(1038,1148548761762881719),(1042,129204160364709),(1052,1720444882952609847),(1053,14631469181),(1055,1720477324451766366),(1058,77077581118445759212314760),(1062,1630362445917511754),(1064,1144042956669296749),(1066,4103816252048744044422775254609060318289117188),(1068,210015244501051),(1070,128657491206250),(1072,13577560326557760356376),(1076,231461694906476),(1084,193141617527008043445176549380),(1086,4464575988282216300617),(1088,11437526295343385591830),(1092,12618144960200965808201),(1096,15436726471),(1102,210015244476471),(1104,963830800578166869),(1106,1441196415140692016),(1188,100066833408057),(1190,544985588529823794),(1192,14462598659850004201478),(1193,1582191371073917402547305542893572),(1195,1720444884026351671),(1198,139104127639708),(1199,227056533954630),(1201,2809977),(1202,23892107372),(1203,3383607),(1204,1053942376886517823),(1205,12819243180),(1207,14351864145614343290884),(1208,196819762864166),(1209,202321414701164),(1210,93695551328666912121307177),(1214,3481959),(1215,76775423657685629755785342),(1216,33249260347935453385998374),(1217,202867278176330),(1218,3088741),(1219,23892369444),(1220,140754468577483),(1221,3137833),(1222,128654538793125),(1226,12617678885),(1227,199018987479082),(1231,195718774595620),(1232,3383655),(1233,136901479940246),(1238,13209409044479287640143),(1239,22079807544),(1240,27649843256),(1241,4464391319804625338390),(1242,3088681),(1244,1612349146651025481),(1246,208915598762044),(1247,3088753),(1249,3383679),(1250,3137913),(1251,572023680042254392),(1253,3416405),(1256,25703686200),(1259,210015244476478),(1260,210021687222334),(1261,1040432681274646678),(1262,1153058408234655928),(1263,1121523864994226360),(1264,3416445),(1266,1040453574143271062),(1267,118761551667395),(1269,136901949841558),(1271,544996034964029478),(1273,139100973129882),(1275,118488824206697214043758598),(1276,25233924137),(1277,138552223965370),(1278,572023679438274616),(1279,572023678968512568),(1281,210015244378174),(1282,21542936632),(1283,3088705),(1284,3449209),(1286,3514649),(1287,3416421),(1290,572023680512278584),(1291,4464535452037144838166),(1292,18858582072),(1293,1720568580225490976),(1294,140754200232119),(1296,210562785607712),(1297,127005875314838),(1298,3137657),(1300,1153061707843354831),(1301,1153061707843297487),(1302,210015244443710),(1303,1148521271623344282),(1304,196821105041446),(1306,196821105041478),(1307,2916357),(1312,1720444883556876367),(1314,1261038683667202056),(1316,193529012420640),(1317,193529012363296),(1319,14227791877),(1320,5),(1322,193520355319840),(1323,25502392379),(1325,14497259673),(1326,579387977797812130688010534940),(1327,94569275646117),(1330,210015244501047),(1331,210015244443703),(1334,210564866211899),(1335,140754200363161),(1338,69827109306430),(1339,1148521271623344298),(1341,8121049156),(1344,9372067505057135509588),(1345,70126220762173494508462216),(1347,12618036868861838114889),(1349,8121057348),(1350,12617973797),(1352,1711563583819587691),(1353,14315015698961427202052),(1354,195720251088969),(1355,1261038683667218452),(1356,140204713124076),(1357,8539483772722273414750446920589334),(1359,38387453335714659312222246),(1360,195721459228708),(1361,1144052859253768250),(1362,117656267776072),(1363,1441182670775517215),(1364,495455339551580233),(1365,1396148323836420118),(1366,12349374525),(1367,1441185969377484837),(1369,12987656376651138859040),(1371,17181941995),(1372,1396163717200535577),(1374,66527701696548),(1376,12349243429),(1377,193520355319833),(1378,1423205656064114732),(1379,136901748433065),(1380,175925887434769),(1381,10330361346455935025160),(1383,16980082797),(1384,8120729636),(1385,14295400517),(1386,11807055678910048485432),(1388,25703579684),(1389,210015244607582),(1392,8121057316),(1394,202317522370601),(1395,1441211808303480877),(1396,12617996332616565317657),(1397,3088727),(1398,1333096278779019272),(1399,202317522370607),(1401,1612349146650828835),(1402,3449191),(1403,4686036004055584063548),(1405,1612349146650828841),(1406,210015244574814),(1407,69827109437531),(1408,140754200223897),(1409,9150544430646875717796),(1410,196819762864198),(1412,1144052860529213656),(1413,72241877939066984071413896),(1414,4058770141606545326153),(1416,2892119),(1417,1540314091997552710),(1418,23891779652),(1420,23892369516),(1421,25636626463),(1422,4058747618660606165062),(1423,4058747618660606165065),(1425,1121523864993865881),(1426,210015244632123),(1427,1477237308465422404),(1428,3481969),(1429,69826169782345),(1431,3023169),(1432,202867076669513),(1433,860289794953273506),(1434,210019539738734),(1435,180325611806790),(1436,1153058408100077721),(1437,1153061708111864030),(1444,3449189),(1445,202317387923497),(1446,1148557009912447198),(1450,8191322751511396016295),(1455,136903627808916),(1456,210015244001311),(1460,1396148323836420134),(1462,1053944575775555645),(1463,1053934681982845022),(1465,1144036913717919918),(1466,12988048106798344429600),(1467,4464575988282216226838),(1469,15906717853),(1471,11585127268431583174682),(1472,1040435979876753577),(1473,563009331948642352),(1474,563010433809088560),(1476,25502916733),(1477,140754200363191),(1480,1058450378654703779),(1482,1720444883825385563),(1483,140202632265839),(1484,1148547113099706558),(1485,563016481123041336),(1486,9187406393047214530718),(1489,855787295844130979),(1490,128657088421972),(1492,1058450378654703791),(1493,11437233557518980358191),(1494,1914073826997092360),(1501,1148539963388158127),(1503,1441211807900737568),(1508,24482445145825900224364548),(1509,188572553052192),(1511,11437260581316170539046),(1512,139652608213087),(1513,119861129764959),(1514,1540282755714834454),(1515,23623090193),(1516,981902380738797652),(1519,486447590541025353),(1520,28317832031714857941190544562782150670487830790150),(1523,10219838514597906743300),(1524,15121510078609214046209153087049875460),(1525,1153058408100192409),(1526,136904768675993),(1528,11437553315291949621270),(1529,3137857),(1530,15704342609),(1531,202317522141225),(1532,15121652085187000624538223610226065412),(1533,175925887311897),(1534,2679109),(1535,968378385838825625),(1536,1441218405373280297),(1538,2089281327771039405301756061679620),(1539,229254281846834),(1541,999917329071923353),(1543,569483248557709473859642834972),(1544,1153058409375523029),(1545,1657394489109340233),(1546,136903627808964),(1548,14351949740946371952644),(1549,1769961385753706500),(1551,24696963149),(1552,12101424440460393652249),(1555,6198790603742216781847),(1557,1540282755446382614),(1558,1603340846676647972),(1559,210473382429295761660389146628),(1560,11585406543835483824178),(1562,1333096278779002897),(1563,69823657405488098287272086),(1565,71939794188730202729169068),(1568,1477227411921223688),(1573,1121515618521759768),(1574,9150639029325103300719),(1575,846835010684043062270151082008),(1581,6369374840931900075437192479227932),(1582,13691756731),(1585,1042420776643620464532289560601),(1586,193520355352608),(1587,14698496159),(1589,193520355377181),(1590,193520355319837),(1596,2809863),(1597,423386198426435591),(1598,2810185),(1599,8191313736063253135377),(1603,118211795427476),(1604,10256777031044749778965),(1605,1540282755446284355),(1607,9777116656828877504516),(1609,1663173),(1610,767592345487607844760214749240),(1611,1441185969377509401),(1612,1441185968840581145),(1613,210015244607550),(1614,188022327492615),(1616,210015244214319),(1617,24696963089),(1618,233653603762249),(1620,69826169782340),(1621,1720503715952058462),(1623,1896075923175432265),(1624,8518926503552276410854663365115908),(1630,9187518980837935972488),(1632,14462675234789779685392),(1635,1148544913002586302),(1636,8744810636617775857818),(1637,1121518367436087494),(1638,136901949841574),(1639,1342104577746755623),(1640,66527701835817),(1642,562997786136993817),(1643,104466155413658),(1645,1585395721896280158),(1646,210015244443679),(1647,16980213949),(1648,2089303612203088261587729672962052),(1651,3800421137436423536662),(1653,117110606332057),(1655,1720475121737195579),(1656,14698537114),(1658,1724175665335251888982071854546948),(1659,1121499672852316308),(1661,2695489),(1662,1747420847360221218),(1664,4058770117964964692000),(1666,66524614721561),(1667,116558635663509),(1671,68727597793340),(1672,208915598770235),(1673,111232612872291133767958575),(1674,13578244842361549332517),(1675,25636626511),(1677,175926021652509),(1678,1441185969377509405),(1681,1486237360290619461),(1685,93696436745360302324047897),(1689,25300926532),(1690,544987785875390520),(1691,1585314902959194143),(1692,1144045709810909342),(1694,342297763620593673),(1698,202317522083881),(1699,12685025454),(1700,139100771614868),(1702,3800421137436624863254),(1703,188022595969046),(1704,101167351193623),(1705,1720444882751512638),(1708,195717969240100),(1709,1720444883825385534),(1710,1148536114761744543),(1711,207266465407038),(1714,188022595969094),(1715,1540287703517159497),(1716,1720444883825287255),(1717,117658147291287),(1718,25502392365),(1719,8120844338),(1720,1720444884026613847),(1721,117111680155796),(1723,15906414786),(1725,51512250320768887432064321741725777961),(1729,981901827359596693),(1730,66527634686008),(1738,136904701575337),(1740,2555858464789129534723152861593606),(1741,14130777950603501297690),(1742,130306423758996),(1744,8486331036854419472534),(1745,199018987479114),(1746,139100973129898),(1747,1153058409375260841),(1748,11073953900),(1750,1941701),(1751,136904835907769),(1752,1671365),(1753,60480387981385),(1756,12348530725),(1757,1720571878760570927),(1758,23019012146),(1759,195720317820963),(1760,1153058409241051304),(1761,855785096552456355),(1763,103912238424172),(1765,11476992165),(1767,92919739654292),(1768,117109331099801),(1769,210015244574799),(1771,69521056876091378421235864),(1773,118209782268057),(1774,1148520721666203814),(1775,11437553315291949621286),(1776,103372529658065006959230998),(1777,9150409311109021220904),(1785,1076488969238724799),(1787,1153061708111470767),(1788,1153061708111732943),(1790,1441220604195168281),(1791,102265051635863),(1792,1121523313560445097),(1795,572025879535648827),(1798,27985420347),(1799,1720477324451766382),(1801,1148544913472209071),(1802,963877533245440151),(1803,1148544913002389679),(1808,572013783833624614),(1810,819742003801809045),(1811,206724830511158),(1819,118211795779737),(1823,963862687354896441),(1824,8043739786223094579355),(1826,76473265913203121821540508),(1827,1053958869560975444),(1831,103366442426531),(1832,175926021529625),(1833,128657222639702),(1835,1053925883809447993),(1836,100065759666233),(1837,1067465274155147428),(1839,1058467972921122988),(1841,71939794188730202393526444),(1842,9408807858725817925782),(1843,1148519072331587750),(1847,104465886994601),(1848,8560118008201522495624),(1849,66524614565913),(1850,1148556460089393342),(1854,8523364145386782736542),(1855,24764055588),(1856,127006345191593),(1858,1144052860529082551),(1861,127008022913175),(1871,981888635099136155),(1874,846777896626626708),(1875,14430150809),(1876,1022656043621925392297821782020),(1877,122060489056415),(1879,102815747006615),(1882,130857655902378),(1884,129205636620437),(1885,139654889898110),(1888,1135035757280305188),(1889,16980476108),(1890,138555109834872),(1892,1720503712730832990),(1893,1144050659156230239),(1896,139652204839037),(1897,69827109412951),(1901,628944270603886772051304562750),(1902,1035945570563047519),(1903,1144052858179518559),(1905,61146719064304150249773517953772339204),(1906,136901815509156),(1911,1603420021513486404),(1913,139651869827258),(1915,238048428498969),(1917,1720501515855061054),(1919,206720401080441),(1920,16913350765),(1922,1148544913472184495),(1923,1603421121025130564),(1924,1144052860529082552),(1925,139653681111143),(1932,14899962053),(1933,103365435662484),(1934,9150639005131887558712),(1935,9298212981914779746415),(1936,1441182670775509024),(1938,1153061707239121071),(1940,1144052860462088312),(1941,100616656683156),(1944,57732997076640522871013512),(1945,1135024768069632083),(1946,75263712913305982071062686),(1947,15238064573655093862462),(1949,128658296529007),(1950,128657088553066),(1952,1053944575909773375),(1953,1135009369202589759),(1956,122608030015637),(1959,3800421137436625109014),(1960,14094366432287129591914),(1961,1135009372893577279),(1962,8633932013241286017178),(1965,1148556460089524414),(1975,1139540463869190347),(1976,1116992771199557683),(1977,544982289659494429),(1981,103371644043211575629873234),(1987,103366375317668),(1989,14020669548878781431934),(1990,1035930177400258623),(1991,138552693702714),(1992,1661872247864344584),(1995,14094366441083222614110),(1997,138554170310762),(1998,102263104798783),(1999,495455339551318057),(2004,138553901875302),(2005,1035927976698961979),(2006,101166345396372),(2008,127005942415508),(2011,1040435979876753583),(2012,1144052859253981268),(2013,128655075156022),(2014,986407079945781434),(2015,1135035763185934460),(2017,116560447381558),(2021,13577938637723626487916),(2022,16711852185),(2026,1134990677303345193),(2029,14227767377),(2033,1053958868487168084),(2039,1134999475275661406),(2041,7822104086078894448681),(2042,1135024762163880007),(2043,954855490180595796),(2044,1720503715952058430),(2045,1720501513707577438),(2046,873798943896707223),(2049,14094267337698205089876),(2050,92369178271801),(2051,229260523446379),(2054,24025817095),(2055,23891640397),(2058,2916429),(2060,175926021652497),(2061,176480139853883),(2066,102816686645417),(2068,180335343747089),(2069,954852741670437013),(2072,196825936879654),(2075,139648178307105),(2081,140754468692181),(2082,233653469503535),(2084,2251582700304170604750904320114692),(2094,1153061708312797359),(2095,3800308534800348946457),(2107,126458065297510),(2117,139100503253161),(2120,13356478653835424464970),(2126,1053942376483864633),(2128,128653061865505),(2130,15495544278082228994074),(2131,3023211),(2133,69826169520169),(2134,1144052852139614311),(2144,1121525515268055208),(2145,136904768684185),(2149,139652204838981),(2150,58830784995401),(2153,202317522362409),(2156,69825901289545),(2157,1144052858179518567),(2164,14351972229807048187922),(2165,60480320872521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474264 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24e42bf85991d75 0x173c49e41f59e16 0x13d4494426f926e 0x1b0e24187048533) (w 0x1b1648285cf120d 0xa643e5c5cf10b9 0x1f2c14c826e9007 0x24e214cc0e504de)) (q (w 0x2f9c00f47cb9e16 0x1ee436389e11ada 0xbd40ca80410f76 0x240c45b84771696) (w 0x13fc7e688931046 0x20ec27a85050a06 0x13cc239879a900b 0x3fc72881bb09ee))) (q (q (w 0x1d343458fef117e 0x1eec3e18fcd0de2 0x13c423b8b4b1232 0x20cc451892f1216) (w 0x233207fcf01100a 0x3fc46a879b89ea 0xa642bf80ff8baa 0x201e42e893c900b)) (q (w 0x1c0c4594805900a 0x14642658b6e8e07 0x3cf460a89210932 0x24f42bf85c50412) (w 0x2014003893f0532 0x7d408142098ba2 0x40e40280070412 0x101c3a687bb0235)))) (q (q (q (w 0x230416c804107b6 0x243423b88d71f9a 0x235a0fac5a9098a 0x1eea104c50f0aaa) (w 0x824493811b18c6 0x13c448d8fcd1182 0x40c008893108ee 0x16a4486857f11ae)) (q (w 0x1b7a14cc93f0f96 0x14d42c185990cce 0x17345a6866720ba 0x3d42a945c58206) (w 0x2482293c7930a4e 0x1b0e2e7892b0d86 0x1b2c43c80d502e5 0x1e243c78b2909ee))) (q (q (w 0x247c45c819504a6 0x209c44b88631252 0x396c21486c50d86 0x169c29381c5040a) (w 0x442e2857f0c7e 0x7245a685350a1a 0x3422282690706 0x40c33380ed20ba)) (q (w 0x13c448941738b9a 0x13c449542059252 0x17162e78fe30a4f 0x8160818011040a) (w 0x156427981bb0ae5 0x1f0c5a4878b0d16 0x2d2c2ea87bb0f82 0x13c45d289151192))))) (q (q (q (q (w 0x15fc081866708ee 0x13c447f4573840a 0x24422b9c5730d87 0x24ac48188cd0efe) (w 0x8142bf85730dbf 0x34222817317d6 0x199c076801120ba 0x5ce2e682990206)) (q (w 0x784333801b0059 0xb633380ed169a 0x5cc08185cd0532 0x38942b784c0840b) (w 0x162c36545738c5a 0x2ca43c5832119b6 0x1c9c395872d0e2e 0xe8c464458b874a))) (q (q (w 0x162c14e86030d82 0xb643208cf7067a 0x1434008862d0ae6 0x2c0440481c906ba) (w 0x3b42b7854d0afe 0x814333838502e6 0x173414c8269169a 0x1f1c5b743a38206)) (q (w 0x23222b9c6671602 0x199c58085731fe6 0x1b042aa86ac8ae7 0xe8c7d8807b0ae6) (w 0x15fc580850d0022 0x814333854b0a9a 0x40c2e68299169a 0x23342aa88b68747)))) (q (q (q (w 0x155427887028ae7 0x180e27888c88b17 0x18b416c84a10b16 0x15cc1d180b10fc2) (w 0x442bf8b010a1a 0x199c0b9856f0a9a 0x173414c8b4d040a 0x13c446e43a38206)) (q (w 0x1b942b983a30546 0x14340088b010ade 0xe140e4857f02e6 0xa645a682050cce) (w 0x1b0a1d1c1030b9a 0x240c580856f0dca 0x199c00882050746 0x8160b981030532))) (q (q (w 0x1e2c12985cf19b5 0xe8e362899f0f32 0x6d41d18fe31225 0x160c18e830d041e) (w 0xa24102850d0092 0x9a45a6853504fe 0x81608185cd0532 0x234445d905f11c9)) (q (w 0x2c0410243a38b9e 0x81614c81030cce 0x1a1a1d1cb010745 0x7840b982690036) (w 0x199c0768b4d040a 0x5ce14c85cd0206 0x5cc00885d10a4d 0x144c5b742058206)))))) (q (q (q (q (q (w 0x81472342999256 0x8b42ad420582e6 0x24aa116ca0f1396 0x3f3414c45278ba2) (w 0x15fc10281030022 0x5cc2e881731e76 0x149c2788e468207 0x40c37181738022)) (q (w 0x394408b88d0840b 0x1ffc1fc868b1242 0x191c32a88e512d2 0x144c2e88b6e8533) (w 0x149e00882050a4e 0x85c16e81c112d5 0xc1c0f38049042a 0x8142b182990a4e))) (q (q (w 0x191c081801102e6 0x24820b9c5d11e76 0x2e2c47283f90152 0x191c08186690c5e) (w 0x158c2e88173127a 0x5cc7cd40a98c8e 0x430a0b9c48f0ba2 0x5cc72384cb0206)) (q (w 0x1c40140a98152 0x94a0b9c0a90f96 0x233c728872d0f16 0x143431888b9061a) (w 0x1734134835d169a 0x5cc081826f0cce 0x199c53780a90f96 0x1f2c0b9826f0206)))) (q (q (q (w 0x132c2e242058152 0x9bc333862f000e 0x2a43e581730206 0x1c8c1dd4217840a) (w 0x18c43628bf5050a 0x2d3428681030cce 0x22ec2e6817304de 0x4284003892b0906)) (q (w 0x1f2c10285cf042e 0x8142e789210152 0x417418683a2842f 0x85c1c285350392) (w 0x9a4318835d040a 0x5cc1378667169a 0x2a408185cd0f96 0x2d342868cda82e7))) (q (q (w 0x816054893f0b9a 0x1e2c10284f51279 0x24fc003892b0e5a 0x9a440342058152) (w 0xa741028c9906ba 0x1c2e6830d11a2 0xc3c45d80a9127e 0x28ac25a8638840b)) (q (w 0x199c5a6826901da 0x7d420c42178896 0x1734181830d042e 0x8140b980a90206) (w 0x304475d41f5861e 0x7d408180a90cd2 0x7d407f8204842f 0x3fe1868217000e))))) (q (q (q (q (w 0x246c75d81510831 0x5cc07f89df0152 0x40c31a84c90206 0x199c0dc415181fe) (w 0x277c3188151000e 0x3ec207fc10301fe 0x5462a6854b00f6 0x3aea0fac07b056d)) (q (w 0x440bd42058152 0x816054891b040a 0x2a0c16e825912d5 0x85e65e81e7060e) (w 0x249c3548bd10e45 0x85c475809704b3 0x50402488c1032a 0x3fc23b81730206))) (q (q (w 0xa6610280a9121a 0x251459488510d95 0x96408280110d92 0x11dc0ca804101ae) (w 0xa7407f80a9124e 0x3f34460425985d2 0x235c10288eb04b2 0x966054890d0532)) (q (w 0x24c21d1c30908b1 0x2e2c33480110412 0xa6412c83a31182 0x40c4868927040a) (w 0x2b4a102c0ff0152 0x1d440838c210162 0x1040ca8477141a 0xd74134420985ea)))) (q (q (q (w 0x1cb45a58c991e02 0x173414e82090f82 0x85c2cc425988ee 0x40c0b983a30092) (w 0xb54231857c8533 0xe240c38631001a 0x9a65a682690cce 0x8141ddc0070371)) (q (w 0x40c2e682690532 0x22da134c20502e6 0x22d214cc9031586 0x32a20cc9011586) (w 0x112e4de833d061a 0x2a6c3c5835d1565 0x233422587eb0fde 0xedc1758259032a))) (q (q (w 0x24ac23b8fcd116e 0x10842418903125e 0x1c054838f0d56 0x3fc1028269005a) (w 0x40e2e6810302e6 0x24ac45b85ab0dd9 0x278422a882310be 0x1c3f7878b0e92)) (q (w 0x96422588cc876f 0xedc27a892b116e 0xb400380a90e32 0x5cc07f820504d2) (w 0x1cf440040a98b9a 0x242c4748755117e 0x5cc05481b882e7 0x9a407f85cd005a))))))) (q (q (q (q (q (q (w 0x2a60818205000e 0xb40548fcd0371 0x814003826901fe 0xb400384210b9a) (w 0x173407f820504d2 0x1c0088944805b 0x235c003879a8153 0x40e003841e81ff)) (q (w 0x2a60bd84ff0151 0x2f4400d8fcd0501 0x8243964173924e 0x2304728890d02f7) (w 0x5cc00d8bed07ce 0x8243e0417391ae 0x9664868d45040b 0x5cc1d182699182))) (q (q (w 0x85c475417391ae 0x230423b81950e46 0x2434024892717a2 0x5ce0b981170282) (w 0x45c46b8bed04d1 0x4401681730d52 0xb47e6826882e7 0x5ce0b9857f11ae)) (q (w 0x9a606a80d112a5 0x2c7a0b9c1731235 0x243449386a917a2 0x1d921dbc31d0503) (w 0x34043dd833d1692 0xbd40ca85a90c16 0x24fc016801b12fe 0xedc46b829d11ae)))) (q (q (q (w 0x24e401680111182 0x1262225c91b02e6 0x243405388eb0972 0xb414089390996) (w 0x235a053c9390022 0x24e422580a7076e 0x246c016801102e6 0x5ce7e6891a814f)) (q (w 0x96446b42818152 0xb427a8931012e 0x2a405389451236 0x32053c2811182) (w 0x2a6199838106fe 0x126a12ac2550b49 0x1b3452240bf817e 0x10145af87530162))) (q (q (w 0xf6c48688c1078a 0xbbc4868041182a 0x96646b88c111d6 0x13040c28e2516bd) (w 0x96626282591996 0x96612c85830a6d 0x964140c549014d 0x65417a810484b3)) (q (w 0x10143a986cd076f 0x351413a9048880b 0x1e040b38aed1ca2 0x1b3437b868b0f76) (w 0x1d2c3a9874d141e 0x11dc86585551842 0x104453883710e6 0x230417a891b121a))))) (q (q (q (q (w 0xda0b3c25911ae 0x9660538145828a 0x59e0b38173091e 0x246c5a5825b0f71) (w 0x3b444a280370056 0x59c1c7830911ae 0x24347e68477014e 0x72c1f0876e8057)) (q (w 0x65c59b811b1a8a 0x1c2c393874b0f72 0xba4453883710e6 0x46a01bc90d11ae) (w 0x1c3459487290bde 0x2e404e8aab0e1e 0x1e04108869b0d6e 0x140401b8a0f1396))) (q (q (w 0x15b40e483e709fa 0x3aec86584f11262 0x235c453883705d2 0x23ac07d890d124e) (w 0xae48d81670056 0xaa01bc95d1c89 0x81408d402b9f9a 0x3dba0b9c90d11ae)) (q (w 0x14340b984e70b4e 0x51448688d70aaa 0x235c053855517a2 0xac460890d02ce) (w 0x3aec2db8172828b 0x5144a2802b1182 0x51c0a581068057 0x4ac21180ae828b)))) (q (q (q (w 0x11c4105412b82b6 0x59e154868c828f 0x5ce1f78bfd07a1 0x13dc28a87b31525) (w 0x20dc439819514aa 0x2434365829b114e 0x65c6e888c0832f 0x1d41e5811b036a)) (q (w 0x24c449f8f070b52 0x1f545079043156e 0x1f743c587db1652 0x250c486866b0c36) (w 0x432c55b8f068237 0x186c3ea8a0f0236 0x2a2a08dc66b1286 0x40446041978b6e))) (q (q (w 0x1ecc71b80b102de 0x2a4c52a872f093e 0x18ec1ce814f073e 0x2834453883710e6) (w 0xf2c1e287dd0f16 0x1b2c14d81972196 0x25143ed8b290b6e 0x46c30d87d513c2)) (q (w 0x74a08dc90d1286 0x1ea068c4f701a2 0x5be0e082b90a9e 0x65e6ed881917fd) (w 0x217a0e5c3b50e65 0xe5c45341d3800e 0x1ec146849e840b 0x82e5c585510a9e)))))) (q (q (q (q (q (w 0x1e1c5638a4b1cbd 0x23ac66a82ad11fa 0x24c405386690416 0x20dc453894509ea) (w 0x24342478a810056 0x132c46081951272 0x283c4c3420b84b2 0x6d4058870b093e)) (q (w 0x23ac13e82671572 0x23f4015830d1182 0x18f411b42118036 0x153c03d81ab093e) (w 0x123c54085510422 0x189c00d84cb0092 0x96410580a7156e 0x359c5888a548357))) (q (q (w 0x6ac105c93117a2 0x24342478a81098a 0x132c46081951272 0x10c20d5c28104b2) (w 0x1ae40158259063a 0x9640d5802b022e 0x1d44593890c8423 0x12641e285570f32)) (q (w 0x84449382590356 0x8de4a285b71272 0x1dcc2ed85d90689 0x359c58e818f032a) (w 0x24c43548bd10416 0xf9423b8873114e 0xdc09c420b924e 0x13b47de81310aa2)))) (q (q (q (w 0x243410584991926 0x6ac01581f3046e 0x84449c8259014e 0xae01581ab1b2a) (w 0x18ec0da833d1dc9 0xde3c887e50ab2 0x29e30e8a071591 0x30d2098c2bb067a)) (q (w 0x21da0d5c61d136a 0xbdc098420b820e 0x84619e8ac88263 0xb141b5850708a9) (w 0xad4180887f2032 0x21dc063888b0422 0x283434581ff020e 0x1f6c3ee87df0de6))) (q (q (w 0x23c045808d0c36 0x4c617b81310162 0x222c0168b310c21 0x23c04880c7110e) (w 0x1ac026806914ba 0x227c027806d00a2 0x183a11bc5490262 0x96604780910b52)) (q (w 0x2343dd86c71595 0x8dc43b80b10116 0x29740168258846f 0x144035804d00d2) (w 0x8dc12cc04f00da 0x8de098889f0a92 0x2b243958b2904b1 0xae415d82e7067a))))) (q (q (q (q (w 0x1524098889f046e 0x16a473f860c8263 0x6d40478091005a 0x1a42a48a5d0262) (w 0x1b4028806b009a 0xbdc0d54237809e 0x8dc44f8131036a 0x6ae59783aa8263)) (q (w 0x191c11bc4f508a9 0x96e0e7887e84b3 0x4c460782590409 0x13c036804d00a2) (w 0x3332102c06900d6 0x2bec0e2887f166a 0x270c3dd8af51462 0x303c2eb8ca30f6e))) (q (q (w 0x1b402680510262 0x99e034806b009e 0x844064853d0059 0x1f043968b5f0c22) (w 0xa1417a888f0412 0x23c0488fcd10ee 0x4c460782051146 0x13c036804d00a2)) (q (w 0x816443806900d6 0x816102826708a9 0x222c0d284f11125 0x81609882050423) (w 0xad405883010415 0x1f7419e8a0d0576 0x22c046861d014e 0x6d4102889f05ee)))) (q (q (q (w 0x81444f82f7186a 0x1bcc3ed89f8814f 0x96a105c205113e 0xbdc10581ff014e) (w 0x4c4607808f0116 0x13c036804d00a2 0x81444f806900d6 0x14663f888a809f)) (q (w 0x175c44d8549112d 0x1f6c5948ca30ba2 0x13c4287805080d7 0x151c286806b08aa) (w 0x23404887dd0f16 0xbb443f82f910ee 0x26bc81440518c36 0x2864082406b80a2))) (q (q (w 0x1ac51180cd00db 0x13c43d808b011a 0x1882035c87700a2 0x22c04883cd0f3a) (w 0x14430f40a780a2 0x7fe28c84548263 0x1ad407142058a1e 0x41c082801f013a)) (q (w 0x128431087dd141a 0x134443806b014e 0x1440458069011a 0x7fa026c877057e) (w 0x142c445888f09e2 0xeac19e835d0ec2 0x1e2c34585471592 0x23404887dd0fbe)))))))) (q (q (q (q (q (q (q (w 0x1340288131011e 0x1445029018809b 0x19942868bd680d3 0x2ca43c586110b9a) (w 0xdac3ed87dd114e 0x244034861d06ba 0x13443f8051011e 0x228c3338682809b)) (q (w 0x227c2bf88a7046e 0x146027887b009a 0x1241fc821710fd 0x50408b8877111e) (w 0x21ec026889f0afe 0x1a60288647009e 0x2441028a211459 0x33ec1d5406b811a))) (q (q (w 0x21dc1e682eb047e 0x128c2ce888710fe 0x220c1b2806b111e 0x234034888b0036) (w 0x21ec026889f011e 0x15fc0568051009e 0x13c43d804d113e 0x227a028c0510c8e)) (q (w 0x1a6028804d0422 0x131445182591e11 0x13c43d8069063a 0x21ec186804d113e) (w 0x136026889f009e 0x2f5c3c3874d2051 0x144026888f040a 0x7401786a4809b)))) (q (q (q (w 0x323c023404f809a 0x105200ec04d003a 0x2a41ca40518eb6 0x4ca034c0810106) (w 0xe1c19a8b910a9e 0x18845758c9c80d7 0xc401a8ce68117 0x23642f84830066)) (q (w 0x146401880350965 0x2bf2047c00710e6 0x146404787710ff2 0x802047c00710e6) (w 0x2464358033006a 0x21ba046c08f0119 0x1c333885f09ea 0x1fec592884e811f))) (q (q (w 0x28c4437897d0036 0x21cc01983970bae 0x186c435408f811e 0x23e0478090814f) (w 0xbc018819500d9 0xc0c4ee8dd680db 0xbbc57640ad9602 0x210c37b8033005e)) (q (w 0x23442d80911602 0x267c42940e3811e 0x2b44ee81b510ae 0x211c071884b0606) (w 0x23c046885b0ac2 0x40343cf8a0f0f4e 0x310442b40ad8122 0x2b4186885313ba))))) (q (q (q (q (w 0x244047802f006a 0x1e943a8808d10b6 0x13d442f408da01a 0x23e4378669000e) (w 0x13c4423831d10ad 0x199c43985130aaa 0x262c5764091811e 0x212c42382e9113a)) (q (w 0x24442183ff0b3a 0x2344318033005e 0x214c047866710e6 0x244130885e8123) (w 0x23e0468863011e 0x23c08640919602 0x1bd2047c08d10c6 0xcc0178aed0412))) (q (q (w 0x23c42382f510a6 0x1012056c0911086 0x211c0568857079a 0x214c0488843011e) (w 0x23e0178031006a 0x12b2048c1d310e5 0x217c241850f18f2 0x216c0188035000e)) (q (w 0x146463d40ad811e 0x2b44398031006a 0x242047c08f10b6 0xd42598d4f0a32) (w 0xd462040918062 0x23c0534035805e 0x1d3c01a8852814f 0xd605388570fb6)))) (q (q (q (w 0x29e42182f900d9 0x242036c06d1085 0x216c30d87d30eda 0x29c047886b01d6) (w 0x218c511808f10d6 0x6d425d408d811a 0x18743ed86f303fa 0x23c4358033005e)) (q (w 0x23442382f7006a 0xbdc036808f10d6 0x23c435808d108e 0x23c045886a805f) (w 0x1f7c311408b8906 0xc41b588810e26 0x21ac017884b0066 0x3a9c42d4031811e))) (q (q (w 0x1c42f80350116 0x212c176803110e6 0x1b4047886b005e 0x21ac017884b05da) (w 0x372c6a4402f811e 0xca40a180a08063 0x29439940338642 0x2fc41be845717c2)) (q (w 0xa8c4ab883906ea 0x23e201ac04d005e 0xe2c07a406d9ee2 0xb72045c9a3199a) (w 0x22c2046c2e10766 0x32bc3fc408f87f2 0x2861cb88ce8123 0x29e0d783f90bc1)))))) (q (q (q (q (q (w 0x3012056c04d08f1 0x13454940e3809a 0x45e0268698820b 0x19fa098c04d0d35) (w 0x1340394143809a 0x13434e4073805e 0x13434041d3805e 0xbc35141fd805e)) (q (w 0x13435341ff809a 0x1344a84201805e 0xbc4b74205805e 0x84601786768417) (w 0x8de017804d17f1 0x1211fc02f0ce5 0xbc33d4005805e 0xbc0268be084b3))) (q (q (w 0x99e0178bc884b7 0x306213ac04d1835 0x1340c6427d805e 0x134239418d805e) (w 0xa160268ce08503 0x2a162c04d1981 0x92005c04d005e 0x27da012c02f009a)) (q (w 0xbc0b542ef805e 0xc26026834a82d7 0xd16017804d17d1 0xd2e026802f06e1) (w 0x21e21b8c02f1d51 0x9a1bec02f009a 0xbc6584027805e 0x1347714387809a)))) (q (q (q (w 0xbc383439d805e 0x86e026821a8767 0xed6026802f0cb9 0xf2e017804d0cad) (w 0xfbe017804d0ef9 0x2152059c04d0165 0x30ba1fcc04d005e 0x14ca202c02f009a)) (q (w 0x13434f4415805e 0xab602682ac8863 0x112e017804d19e9 0x366222ac04d09c9) (w 0x11ba22bc04d005e 0xaf222cc04d005e 0xbc2fd42bd809a 0x11be026852c88c7))) (q (q (w 0x49e026802f024d 0x16f202bc04d00ad 0xc62239c04d005e 0xefa18cc04d005e) (w 0xd321dfc04d005e 0x103a1a6c02f009a 0x162207c04d005e 0x1341344059809a)) (q (w 0x134068402f805e 0x3460ff8104809b 0x267c2ab824b0861 0x82c082424b879a) (w 0x11e60f88e7084d3 0x862047c08f1201 0x247a256c2b3055e 0x2a1c48144b58a72))))) (q (q (q (q (w 0xb2425844b99252 0x1f4c3b687db12fa 0x63c87481048983 0x13dc09844c98326) (w 0x24b20b5c4e302d6 0x248c765850f000e 0x139609c84ec89c7 0xb8416f81c50c0d)) (q (w 0x8d409580668a0f 0x4dc19a8cd7083a 0x8d62e8893a8257 0x4dc19d81b30185) (w 0x319a293ceab030e 0x149c0c381850256 0x319a095c13709d2 0x13ba211c12b0846))) (q (q (w 0x108c7aa81870786 0x20409b812b002e 0x4de01682348257 0x7ba0c3cda511e5) (w 0x199417282ff0aee 0x364105423585be 0x63c1be40d983fe 0x13be23183ac8847)) (q (w 0x149e1d582450611 0x1e1c52a84230d95 0x4014312452d8f76 0xd3e1c4834e8a67) (w 0x24b229bc7350409 0x14e6286851309ce 0x198a2b1c46f0409 0x15be0f0800d1e4a)))) (q (q (q (w 0x230c112855511b5 0x1ec24d4573915a 0x162e1858ea48afb 0x167a2dec1bf1e55) (w 0x1d5c5ca459f88ee 0x64c0c783ee8b8b 0x15bc6f980ec8bdf 0x14ea076c5b30cce)) (q (w 0x1ef43844337866e 0x167a2fdc2530adf 0x312c48087090f7a 0x18041c94607923a) (w 0x95612a8c3a8c03 0xd3c32c865b08d1 0x1ec2b58e1488d3 0x18360778da08ad7))) (q (q (w 0x17c630085f1069d 0x103a18dc31b063d 0x782207c2230442 0x2a1a0f0c0850102) (w 0x17c433146019796 0x1c222f8cdf70cbe 0x16ae495802d0b56 0x240a2f8c0e10be1)) (q (w 0x1524016460fa1b2 0x65480383b48c6b 0x208c2db85491256 0xfd401543b5861a) (w 0x24bc00d86670392 0x15fc4ef891d076a 0xed6470830d1206 0xfd6333860f0055))))))) (q (q (q (q (q (q (w 0x11b43658d3706f9 0x11dc2db87870f76 0x140c2828195055a 0x238441183f5125e) (w 0xab648183b51252 0xc6e60a831b16bd 0x3ec1da82ad123a 0x14d43a88354855b)) (q (w 0x155c3f3802b0f32 0x32423b85b7072e 0x2d7c18f892f078a 0x240c494831d182a) (w 0x77c0454355861a 0x2c34016854f00f6 0x24bc3a384770b6e 0xab41aa891d07ea))) (q (q (w 0x24a407d80491206 0x14fc58989a28117 0x1d442b48403038a 0x1e443cc89a10eda) (w 0x6d424f83c50ab6 0x24741f2808b1e56 0x3ec024892906aa 0x1fb2045c2ad1206)) (q (w 0x15fc7408a8304fe 0xc3402482ad0116 0xab6086808b81f6 0x169c2db863f125d) (w 0x63412186ca86ab 0x283c3c587bb0ab2 0x6363cf87a515ea 0x12146df802f0965)))) (q (q (q (w 0x1e1c3008b490ee2 0x6342b48299032a 0x2adc497865f0a1a 0x173401685db0bb2) (w 0x183c01583551552 0x277448e847707ca 0x240c1568929061a 0xbe41180fb0116)) (q (w 0x22e2db88690f0d 0x63c02186930401 0xf942a383cb080e 0xef475c418d88ee) (w 0xa6660a8b5f063e 0x1a3c36580431f21 0x63428d81ff06fa 0x22c14c891d07ca))) (q (q (w 0x208c01685db0bb2 0x50449484cb03e6 0x1414281890308ee 0x2ce4333892f0b6e) (w 0x3052021c02f116e 0x22e48e87bb0f2a 0x16dc0218aa90e12 0x240c59c8667125e)) (q (w 0xbc45b81411252 0x247418e892e8087 0x10c01590d9072e 0x22dc0a089291206) (w 0x10e0dc802f805e 0x24448668ab71255 0x92a0a0c043005e 0x2bd44cf8a31033a))))) (q (q (q (q (w 0x36cc2dd83871692 0x504333802b0bae 0x240c23b850109fa 0xbc48881f31046) (w 0x7220a0c0431252 0x1524495424b8036 0x2f4418fcca9055b 0xbc48883cd0282)) (q (w 0xf3418f43878056 0xac0a0802f1222 0xdf40d5834c863f 0xbac18f851d0a3e) (w 0x140441188e10722 0xac017891109fa 0xe1c59188b7032a 0xe1c25181410afe))) (q (q (w 0xb46d941ab8282 0x6ac333854906aa 0x10c0a0802f1222 0x1524494402f9206) (w 0x32a4495891d21b2 0xac5e88903079a 0x233425389028087 0x6c2cb88b7005e)) (q (w 0x123c0dc80430056 0x2334855892a8087 0x2fcc5534141805e 0xaf45a541ab9636) (w 0x280c29f831f83fe 0x2ca44e188390eea 0x6ac1ba872b0e4a 0xada0d5c2e9053a)))) (q (q (q (w 0xcf4187853d018a 0x6ac72887d9116e 0x6c0e483750282 0x10c47081c70a02) (w 0xac01788cd1046 0x39447e688b68087 0x39440bd89028283 0xbc4668fcd116e)) (q (w 0xac33a80431222 0xfb4045417b8036 0x15242db892b0b56 0x24bc1cb89291206) (w 0x10c488802b02f6 0x140c28280d08087 0x2f2045c51d0a3e 0x341c0a98013002a))) (q (q (w 0xad46e5833900d2 0xa74408417b856e 0x2c400441ab8b6e 0x22dc47082bb123a) (w 0xc3c18181b50ef2 0x1b1c8038aa11076 0x1eec3dc833d1692 0xb414e8ae5170a)) (q (w 0x16dc01788cd1256 0x1ec1178cf6838f 0xd742a883330a9e 0x18ec64c81c9067a) (w 0x1f0c4f0868b14ae 0xd3614e85b70f72 0x22dc1a686cb1205 0x233414e81c70b6e)))))) (q (q (q (q (q (w 0x18dc0dc8fcd005e 0x71c54c892e838f 0x170466f434d8086 0x190c0e3892f069a) (w 0x10c0e3892f0cce 0x2e2c2cc8582869b 0x23841af814086ab 0x1f0c345866706aa)) (q (w 0x7242d4829d0c16 0x2334021802d0036 0x24bc1a6892b005e 0xbc1a686df038e) (w 0xbc30d892c805f 0xd1c5df8b9a8283 0x22dc60588e0838f 0x144c2868bd31222))) (q (q (w 0x307c02c8738869b 0x80202cc5cf109a 0x40c0d743758d7e 0x3ff41704103924a) (w 0x1cda1dac305070f 0x411421983d101b2 0x36630d87db1516 0xfec0a8862d0939)) (q (w 0xf2e2bf856d051a 0x1c1e6c4f5005d 0x18dc1e581ae87db 0xfd65e8802b0a32) (w 0x232c480829d1705 0xfd40e480fd0afe 0xac28c8bd10a1a 0xba1f6c3ed0b6e)))) (q (q (q (w 0x1464287802b000e 0x232a236c92107eb 0x19343fe86830412 0xfd462585d106d6) (w 0x2e2c112449d8c5e 0xac2b68aa5093a 0x17a24ec3cd000e 0xf3424e846d0aa2)) (q (w 0x192202fc3ed0a1a 0x18dc28685f10d06 0x11b41fa805f07da 0xf361fa8637035e) (w 0x6ac45a873f1195 0xd0c31882e7101a 0xfb4003802b06ca 0xfd402f81c90b6e))) (q (q (w 0x2cec5e841ab879a 0x143423683cd0356 0x1c7427085ec8357 0xd3c1e6c2250686) (w 0x16dc28686631452 0x1624016805f0392 0x11b6003802f0356 0x17c0e485b71c0d)) (q (w 0xac0d58589005a 0x129e1fa88ca893b 0x892270c3f5123d 0xd0c1f68b8b0f9e) (w 0x11b4270805f0392 0x16dc1e6446d893a 0x1624016805f0392 0x6ac24e8007005e))))) (q (q (q (q (w 0xfb423684a71b4e 0x18dc003866880bf 0x143c20f805f80be 0x177202fc05f005e) (w 0x1bec10241ab82aa 0xfb67e683ba879b 0x368a20fc549126d 0x1f043d5878b0b3e)) (q (w 0xb478086090f72 0x1c017841f127a 0x242c1f688bf08ee 0x1d543008924883f) (w 0x127614c802c88db 0xc4214cc2991e01 0x305466585510772 0x167c28681e50636))) (q (q (w 0x1f043d5878b0a8e 0x127414c86090f72 0x242c45f8477005e 0x6e439e841f0ac2) (w 0x11b20f2c00707da 0x1cf40f289250906 0xfb423b8007005e 0xeda0f2c41f1216)) (q (w 0x6a40f742998082 0xc4604e821a8353 0x24dc86d8fcd0635 0x13140e643b783ca) (w 0x7342c18b08839b 0x79486d84c5076e 0x3f347ea41cd926e 0x1e21dbc1e51dbe)))) (q (q (q (w 0x3f340f286691b4e 0x7341db88d50afe 0x13140f28e8480f3 0x13147e681e507e2) (w 0x994021407980f2 0x10e0f28079034a 0x3efa0e6c4d70371 0x1e40f289450a92)) (q (w 0x88413440438086 0x163c1548411081a 0x1e63d4868d0b1a 0x130a0f2c4f11165) (w 0xd3c132c3f71d16 0x2d605a800c84d3 0x19921dbc5f50bee 0x14d2134c3b704d2))) (q (q (w 0x27416643b79c2e 0x152c05e8fb0813b 0x2abc57043ed8a9a 0x17cc29a43f195ce) (w 0x274469a8a6487ef 0x26ca206c2ed06d6 0x2ea208c2f7039e 0xa9c35f82c90952)) (q (w 0x104417883570402 0x29943ed897d04e6 0x1f4c4e1836b1406 0xda409083a684e7) (w 0x1f7c34587d312ce 0x13fc7e688dc8243 0x8243e08b4a8593 0x434461420988ee))))))))) (q (q (q (q (q (q (q (q (w 0x19a416488ad0412 0x18dc27a802f000e 0x236c2db84ff11ba 0xb243bd821c8593) (w 0x6941f542c98c6e 0x23a21abc8dd05e3 0xfac46e84ff04c2 0xbc646e82f111ba)) (q (w 0x1aac30044119f9a 0xc6a20fc22511be 0x3fea1abc3570822 0x1c3c188eb1386) (w 0x236c23b841f0a8e 0xd5c112819511c6 0xfaa1abc411115a 0xfae27f88e904c2))) (q (q (w 0x239418e90eb11b9 0xd5c2a4802d11b6 0x107c16488e8883f 0x23ac677824a883f) (w 0x151c3c189c30cce 0x11dc16488e9032a 0x89420888ad11be 0x236c1ab810d083e)) (q (w 0x8242a48fba8497 0x230c20888ad11b6 0x8261f588dd0496 0xc6c12584110ae5) (w 0x82617882090822 0x99c2a3424b9c4e 0xb2619383aa84cf 0x144428a837d073a)))) (q (q (q (w 0x2b0c27984f70a1a 0x238440782f9032a 0x1e2c3ed8b29000e 0x186c3ef868b0fba) (w 0x22b446d820911ce 0x1aac2a484d085e3 0x8944b18327800e 0x82447382f1098e)) (q (w 0x1754123811685e3 0x86e06f821b0d7a 0x58c10d80a31add 0x203c23b8c6d14aa) (w 0xf84279820911ce 0x1db43c58d4f1aca 0x1f6c3e987dd1652 0x237c46d88e10496))) (q (q (w 0x3ec11280070d56 0x58e17888e5098e 0x14541f7837d0591 0x13dc279850d0a22) (w 0x2ca43c5868b14aa 0x18943ed87dd0fbe 0x58c45682f9032a 0x238410488e7101e)) (q (w 0x236c17888e5000e 0x86e2ea820482c7 0x92e39982ab00f1 0xb2624a8f730171) (w 0xbc649c80071251 0x536411814d04cd 0xb2a133c1ab0665 0x8121abcdbf054a))))) (q (q (q (q (w 0x172c23943eb86d2 0x107e17c88b68823 0x107c1738b8919d5 0x24b430d87d513c2) (w 0x2ca20fc83b005e 0x15f2059cca103fe 0x1874496446d93ce 0x13043104473805e)) (q (w 0x127620f8472892b 0x2fc469580cf0159 0x2a40d5833a815b 0x12cc2ec84548153) (w 0x1db464583e512be 0xb8c17f88cc819f 0x3342b481c501c6 0x2ddc1f28a41090e))) (q (q (w 0x322c41189290972 0x6ae481802f125a 0x5940da85c100f9 0xbc49682ff1f0e) (w 0x5c461542e386a2 0x34c080445582da 0x2ca486940d38316 0xb7c17386250fb6)) (q (w 0x7ac4668f5502fa 0x2e6449585cd03ce 0x3c142fa800d0706 0x62e017892d103a) (w 0x5f451783510cd9 0x17d4006818b05ca 0x3c141c180e1103a 0x118c5fd40e1805e)))) (q (q (q (w 0x233445b8bf71ce6 0xd3c0068e810ae2 0x208c2e685f50bee 0x1f6c594802f125a) (w 0x1f20c5c7df0d16 0x233419e8f87036a 0x24b40ca8e51074e 0x15347fe4487805e)) (q (w 0x121c45b830105c2 0x1a2c0c5866506ba 0x152407088f30fbe 0xed2254c4730a96) (w 0x12e645b854b0a9a 0x12a417b82f9119a 0xf72254c02f125a 0x27844978d110a92))) (q (q (w 0x6d45568c008983 0x19940fd835d05aa 0x1f7c0c586f30d16 0x24b414e84730fb6) (w 0x71407088f3005e 0xbdc25481e7119a 0x24b425481e7119a 0xbdc49640e1805e)) (q (w 0xbe425c418b805e 0x24b40c588cd03ce 0x152c1c3418b805e 0xcf454681fa85ab) (w 0x79c4668c01053a 0x22dc18082d5038a 0x1f7c379868b090e 0x15242a684730fb6)))))) (q (q (q (q (q (w 0xbc496818b06ba 0x285c0a8891083f7 0x247428682df019a 0x24b40c580e1076e) (w 0xe1e0f381fb005e 0xeb433e814f0611 0x1e2c345808718ca 0x1f6c3ee87df0de6)) (q (w 0x14344118473053a 0x7140c5863701c2 0x22dc0ca81e7119a 0x151a043c3870602) (w 0x1f7c3c5868b09de 0x11cc14e8e730fba 0xc0445b8195010e 0x208c0f388cd070e))) (q (q (w 0x24b40c580e10a1a 0x12140b94087805e 0xa642228d85202a 0x22dc50b84af0966) (w 0x24ac507876d141a 0x1f7418080cd043e 0x23342a487d50fa6 0x3a0423982dd05ca)) (q (w 0xedc48e850d0ac2 0xbc496818b01c2 0x1f52043c08703f6 0x24b420f861f0982) (w 0x62e043892f005e 0x6d43778e41145d 0x27844de8475067a 0x24bc20f861f0faa)))) (q (q (q (w 0xbc49680e1010e 0x6e4156818b11e6 0x5540094087810e 0x24b44ff891c8027) (w 0x6e2070c41f005e 0x1124494418b8932 0x29435883fb040a 0x65406980090202)) (q (w 0x352405880c7116e 0x1f6c4be8b29091e 0x24b430e87dd141a 0x10cc1e84009805e) (w 0x1b6c39b81bd19a2 0x2abc1ab80a50416 0x24479835f1556 0x2af42ab81b50396))) (q (q (w 0x283c24788231a26 0x1f4c4b387db1652 0x1f5439987df0d16 0x26017892d0c3a) (w 0xaf4102847118d5 0xecc06e84a5047e 0x1aba069c0a5090a 0x30c405740dd800a)) (q (w 0x3c820fdc07b0576 0x37415e80d30326 0x6740fd83af0416 0x1f5438b848f036a) (w 0x1f7c34587dd0f16 0x2940668b6906be 0x18743e989671556 0xca40d1820a81a7))))) (q (q (q (q (w 0x16ec0c984c9057a 0x156c0e586710b72 0x2da455580a501a6 0x259c38b8a0f06be) (w 0x1ccc3ef868b0fa6 0x2962d3861d0faa 0x1544052872111e5 0x242d385a91256)) (q (w 0x26017892d1046 0x82c34a83c7008d 0x65408386db0dc2 0x31c0f988b7037a) (w 0x2abc6a48b030162 0x17455e8557036a 0x28343ea8a0f1046 0x18743ef868b0fba))) (q (q (w 0xd4415f802f125a 0x31c54b88b6808f 0x17455e40a58162 0xb1c0528d49036a) (w 0xa8c15388f3008e 0x1f745068009054a 0x26017892d0c3a 0x4f2023c2e30e41)) (q (w 0x372c6a48d8300d6 0xd4453b8a2f008e 0xc5c5fd4047810e 0x2b3c309405d9ce6) (w 0x39cc5fd833d08c6 0xc047d640d3853a 0x34c45b84bb018e 0xbc4968823119a)))) (q (q (q (w 0x6d4569855a81bb 0x7ee25d80c7027b 0x1f41e2854f0ecd 0x24b40da81ad0ab6) (w 0x35441d3407d805e 0xad4795833d014a 0x7ec45b819500fa 0x11c47980dd05fe)) (q (w 0x2834345800911c2 0x1f743ef8a0f1652 0x24c430e87d50fb6 0x502004c02f125a) (w 0x238445b81fb130a 0x24b400482ed05f2 0xe0c1a94009805e 0x2940f980cd0626))) (q (q (w 0x23cc24f8431018e 0x344431d83c50492 0x401c50685571542 0x1f742828a0f13c2) (w 0x208c24e85030faa 0x24bc20f802f1262 0x15441ee892b0336 0x100452440478012)) (q (w 0xf040ca81070986 0x29403d88b7019a 0x127c39780b1018e 0x2c5203ec02f078a) (w 0x29624e87d5141e 0x65408381c70039 0x127c05880c7116e 0x140c05283c500fa))))))) (q (q (q (q (q (q (w 0x7cc023841f0a0a 0x1a2c3ee878b141a 0xbc496849d0fbe 0x3c6a00ec009125e) (w 0x1044814047818e 0x140c09886b7003e 0x22dc0ca81c70a0a 0x1f74506848f1046)) (q (w 0x233430e87df0d16 0x24497841f003a 0x1c200ec02f125a 0x24b4004892f083e) (w 0x4f415d401f805e 0x74063801f067a 0x107c30e87d5141e 0xbc4968009125e))) (q (q (w 0x761e483708013 0x283c32285a70fe9 0x24b4488861f0faa 0x20ec497833d005e) (w 0x2b3c570401f8012 0x23844668f87036a 0x24bc00f82ed05ee 0x24b4004833d1076)) (q (w 0x59c00e401f805e 0x42ad401d845a 0x1b3c00e849104fa 0x140439088f3057a) (w 0x283c3e985a71046 0x244430d87d50e2e 0x107c49782e70012 0x600f802f125a)))) (q (q (q (w 0x760c78455074d 0x7fc3e6826d13dd 0xe945738d1b020a 0x27bc2868b9680fb) (w 0xb7406681c51856 0x7403e835d05be 0x24b427e8823135a 0x760438929005e)) (q (w 0x63c0c9826d01a1 0xe9c1d28ae7088a 0x7141ae834f13de 0x7448e8ddb0a16) (w 0x208c04383011252 0x76017892d09fa 0x4c422586b70591 0xa942dd850100fb))) (q (q (w 0x1ccc00e88e10052 0x3ec498882309fa 0x25f43ea89cb003e 0x1a2c3e9876d0fb6) (w 0x24b4488861b0fbe 0x760008009005e 0xb3c0ce86971205 0x4c435f82110176)) (q (w 0x142c47081210b76 0xbc496882306ba 0x2963e9896701f6 0xb3447083830a15) (w 0xc8c35f88f30176 0x2b9c0c784c90262 0x3ec41180a5074e 0x18543e989670e2e))))) (q (q (q (q (w 0x140423f847b0902 0x1a2c000801d03a2 0x24b430d87d50fbe 0x24488801f005e) (w 0x1fd2000c5b91262 0x430d87d5141e 0x24488802f125a 0x28bc2ee82de8003)) (q (w 0x7618083830b8e 0x1f545078c2d1205 0x24b400088b70cde 0x7e0048911005e) (w 0x28c28080250861 0xf2424887330342 0x2c40808557079e 0x7c0da867d0576))) (q (q (w 0x283c0ca82f91046 0x1a2c3ee8a0d0faa 0x445b866f0fbe 0x24488802f125a) (w 0x2dc140401f959e 0x7140808569029a 0xbfc16f82dd019a 0x24a45fd829b119a)) (q (w 0xd8c1af88e1010e 0x23cc214826b06ba 0xd4466f83ad074e 0x24c4411801f067a) (w 0x1f6c4be819505f2 0x1a2c3ee878b141a 0x445b866f0fbe 0x24488802f125a)))) (q (q (q (w 0x400481b88003 0x274469a88588003 0x4054082400986ca 0x1a2c59283ab077e) (w 0x1f4c3ef8a0f1386 0x147c2a0861f0faa 0xd0419f83651046 0x27f4017892d0012)) (q (w 0xbc496800106ca 0x1f844f280bc8013 0x8f462d401f83d6 0xbbc1cf86d1022e) (w 0x15a4494408786ca 0x130c51181c507b6 0x14345e880eb1bb6 0x1f4c4be89c310b2))) (q (q (w 0x22dc0a086470fb6 0xbdc17c88e1119a 0xbc496800905da 0x19ac32140098002) (w 0x4323802f06a2 0x2472052c00911e6 0xd742858b810356 0x6e4247834d0c9e)) (q (w 0x25f44e1876d1636 0x107c30f87db0fa6 0xbc49680a5125e 0xc0415f80fb0002) (w 0x1f842a8892a814b 0x24bc0dc80c71522 0x1f544f08a0f0602 0x2334017892d13f2)))))) (q (q (q (q (q (w 0x1d840bd40b7814a 0x432380b706a2 0x294180800911e6 0x24bc75380e0814b) (w 0x6e400080a50722 0x1854240825a816f 0x322413b82d081bb 0x272070c6bb03fe)) (q (w 0x52c0a4409d813e 0x384359809d0172 0x13f4293840c813b 0x1a2c53285010a82) (w 0x188c3e987df1386 0x2400088231222 0x27e017892d05da 0x24a426380e7097d))) (q (q (w 0x2c6c532827317a2 0x1f4c04989c3066e 0x372c46689f9030e 0xd4404f80471606) (w 0x23841c880b70c6e 0xbc49680fb014a 0x2447980010c8e 0x91438f8ac48127)) (q (w 0x1a2c1d583a7077e 0xbe431b861f0fbe 0x27e0ca802f125a 0x1a2c1d5826d0115) (w 0x187c69a87df068e 0x24b417c80011046 0x24ba052c195005e 0x193c32680a5013e)))) (q (q (q (w 0x2c6c04988b70012 0x5f46c1409f8002 0x29615b82df1a0e 0x3c426183fb1121) (w 0x341c6c180830dde 0x29417f803106a2 0xd4400083910126 0x2447989f3030e)) (q (w 0x341a05bc09f06ba 0xa0c0f7803107f6 0x29417282ff1746 0xd4400083910126) (w 0x2447989f3030e 0x27cc05b8d6b06ba 0xd74049800911e6 0x412004c9c3013e))) (q (q (w 0x7fc045850518ca 0x1a2c50d81c70063 0x187c3ee87df0f16 0x27c1b68009125e) (w 0x441189c31636 0x654017892d05f2 0xbe44d88093116e 0xbc4968093116e)) (q (w 0x3bc61b82e48003 0x15242a6854b0186 0x68c001842c8013 0x1754577400383b2) (w 0x2eac64b80ba805f 0x1af437381db00de 0x122c1658aab047e 0x1ccc4b3868b0906))))) (q (q (q (q (w 0x1f543e987df180e 0x36c192406f8546 0x22e1b082230526 0xa5c12787b10b25) (w 0x45c2da82210376 0x250a045c08b040a 0x72447c40938056 0x63c1b783a6813f)) (q (w 0x2de36c90a4814b 0x13fc05cc01b0085 0x30e00d83fc8177 0x153c2cd812d0671) (w 0x38627a800081b7 0x592073c32d015d 0x1544077410198ba 0x351448041078a9e))) (q (q (w 0x132c05f41219196 0x4b607080b8817f 0xf0479a87c51ad5 0x370c16f8f550272) (w 0x4b4061812b1c02 0x392098c413060e 0x35ac67840e58afe 0x16dc4b28f868283)) (q (w 0x440218cf1065a 0x5044ed8f370f22 0xac0958b9d0746 0x4b407289df000e) (w 0x4c41ae80c3060e 0x1e4419e876481cb 0x16dc0158f3715ee 0x44021800700be)))) (q (q (q (w 0x3f3470a4131825a 0xd7416e81b10aa6 0x30c09585870262 0x3d52072c0e5025a) (w 0x33c401e41319f6e 0x152c09c813106fe 0x4b409580e50a9a 0x277c1468c14807b)) (q (w 0xc0c09680c3007a 0x127a01ec12d082e 0x168c19c8c5d0872 0x4b63888d3881cb) (w 0xce42d28d9d18b9 0x8bc1958cf68263 0x60c072812d0262 0xf42a8820d015e))) (q (q (w 0x3ad424f40e58a9e 0x1544055812d0263 0x394198817f0a9e 0x2ac19d40e5807a) (w 0x3942a881310a9e 0x117c2a784e4825b 0x8bc0958e5f001a 0xcbc67b41418466)) (q (w 0x15442a7822f0156 0x36f42574149825a 0x145c00c414b8906 0x1994015803d0412) (w 0x8bc06680f7030a 0x401e854f017e 0x3942a8812d0282 0x8340574019898a)))))))) (q (q (q (q (q (w 0x15442a781490032 0x15442a7857d0036 0x16842a780aa8033 0x154400c80e516be) (w 0x6407285a08157 0x2fc00d80a681cb 0x1524055803d0412 0x153c09987110056)) (q (w 0xff400c855101ca 0x329436b40198036 0xb445d88b10b52 0x10642d4856e8157) (w 0x10a05fc9211202 0x4b600080e589ea 0x50600d8133800e 0x3920a4c00701c1))) (q (q (w 0x3dc3af414d8036 0x153460883fb0a96 0x534000812b0796 0x30c7e681410cd2) (w 0x4b207bc01b007a 0x30c18e8019012e 0x23245d28f9e8257 0xf410480bb1226)) (q (w 0x64016812b01ee 0x8243f1802a8177 0x16dc05d80f7007a 0x2e605c81490032) (w 0x1fec59487091209 0x24cc2d4802d1956 0x3dc05c84e10032 0x2ec0a682f08177)))) (q (q (q (w 0xe5c07f40bb81ee 0x8247cf801b0086 0x6401680bb007a 0x3fe00d8f008177) (w 0x3fa05dc0190176 0xf3411340ff8032 0x1db47e686a08257 0x6c021805f006e)) (q (w 0x3dc01e80b90906 0x2ec04b80ff0002 0x3dc08140198032 0x30c00d80b90032) (w 0x16cc34380ec8033 0x2d7c2a7820c8037 0x6e00c801a806f 0xf600382bf0842))) (q (q (w 0x1314099831d0af1 0x2ee18e80e48173 0x10a01ec0b90079 0xf400380e1049a) (w 0x354c70687f6807b 0xf9403f40b986ca 0x2fc46138c9480ff 0x72410482a31af6)) (q (w 0x227400040c38032 0x1c9416989c3034a 0x3b600c81c90546 0x3b464c839b1171) (w 0x640e48fab053a 0x3b6467820905d2 0xa7464c8bed1171 0x22e42ae8b4c81ef))))) (q (q (q (q (w 0x4d45f680430b9a 0x1cac4f08b2914ae 0x24c2c180f70e4e 0x72430c8fab01da) (w 0x3b648288cf0032 0xbd40ca8041088d 0x12ac18188b90eb2 0x3b448288cf0096)) (q (w 0x1ca407bc6f10d8e 0xbc42888c0e81ff 0x2efc21b8253029e 0x67c5a5836306ca) (w 0xbd472881950fa2 0x3dc45c87870f76 0xa7407680ff0956 0x724467890508ee))) (q (q (w 0x3702076c04b0032 0x8aa07bc3030cce 0xc741b940ff8bae 0x1f842b58da08207) (w 0x8244048aaa825b 0x1ddc38980190392 0x4d62cc80011a9e 0x35c4049866701c9)) (q (w 0x1fe409a810d005a 0x430c8d4f0ee2 0x82415180aa826b 0x82406b80190392) (w 0x2ae09a80010906 0x3340558a230b31 0x2ae2a48fcd026a 0xb40218a6d03f1)))) (q (q (w 0x640e480111e02 0x12842a480070056 0x2f2055c0ab01af 0x12c0bc81110a96) (w 0x288c0f581ed0726 0x44c06689a313d6 0x6406b8001005a 0x199c2a4802b061e)) (q (w 0x151c2788fda8097 0x12c1038208826b 0x640e486670056 0x128406b81d107ea) (w 0x4b8156 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1785946),(1,492783703919645825499044041838465598685223),(2,1842008533760098308),(3,2089179),(4,8523395679381341298871),(5,32705069070835729072779648942522450199650622390276),(6,13825851550),(7,15704367176),(8,139104932937947),(9,981888633555632283),(10,981891931754954907),(12,2039995),(13,77078356174458872433131702),(14,9408821365677281960089),(15,4685786328807530607130415507644566),(17,23891640325),(18,2804202359321729925138),(19,8518926503552940556715355822850052),(20,229253879095315),(21,17047691390),(22,16712024175),(23,202317388144687),(24,7139722655037176238041691492433924),(25,777511577262194832877031866391),(26,8458710684609197477786517288443928),(27,136904970002645),(28,873798943896756375),(29,837769596450103320),(30,9408961000357218664503),(31,1477255999693332548),(33,16913473660),(34,145140366901257),(35,117110606209177),(36,1245321),(37,9482766001497135325271),(38,3991973601993886183812394385010400765824655364),(39,23576857594774246886965257),(40,15053020588593549762626),(43,111234309981747065913573380),(44,500955793865195873157321337414244180000772),(45,1053959969072398421),(46,11806461175168040771609),(47,136903559979103),(51,13691617436),(52,1144017671995867295),(53,1148547110213738655),(54,1116994974384062515),(55,62641938332467560658086419635305201668),(56,68727597400120),(57,222656339492894),(58,8121049124),(59,1657384041399656481),(60,68623626614880074231399253415303462916),(61,117111008805013),(62,462804125310120418610815963883814187581444),(63,4685936915517463404606),(67,520003631430117401962648896046818329329668),(68,210015244607547),(69,1193196048849034677710770399523839716544954372),(70,7896035226495579611288),(71,963853891664412727),(72,1724939137335353417),(73,17046683768),(74,202317388046415),(75,136904902926505),(76,8633832897761170505801),(77,13020446739),(78,435612939495198313991628153483903323275285),(79,12483231802),(80,1035920281795797032),(82,1441221703773913119),(83,76776087740487674448830519),(84,65894058083342404176658583),(85,136904701550679),(86,3456788386330035060783271328283228950782746628),(87,873787398487720084),(89,7748821341412801832588530250137604),(90,77077839584549568301686958),(91,3025545284254572101658),(92,572025878260408379),(93,1121514519010811995),(94,106663500783765),(95,8634040080386593898582),(96,106663500816533),(97,51512635726173901658953926704959569976),(101,127007888736440),(103,1022646675111032281760608477188),(104,23576857594774246886965252),(105,911220592314206521950021558276),(107,136904701599831),(108,164714612256980928813835449504859624235012),(109,8744815140217403228317),(110,421968579764902911211131952977571412688920),(111,10256632915856673923090),(112,1785981),(113,255039224581425708654999519236),(114,16913473627),(115,58639949758828816805052564),(116,138546787295301),(118,1121522765482229862),(119,968380584794800279),(121,15906250926),(122,963859941059395735),(123,9408979025202230255784),(124,117659959255191),(126,1049465171914481850),(127,572013782424313897),(128,1067470223366906040),(129,9372067503963463155881),(130,1747438439814627332),(131,129207046168727),(132,196819494035503),(133,76170960747892609088028756),(134,140754200354985),(135,196828621234214),(137,572017631923200022),(138,1121513417485918361),(139,1769956437951479812),(141,17047683198),(142,1116976278525124663),(144,1657442321891704918),(147,36267367550848847772746870389987736727366463242244),(148,199020128329802),(149,23576193511987594215571486),(150,5050889508412727701610328308859032),(151,1540281106178695193),(152,1071985918226022548),(153,17114824953),(154,1585383623375937568),(155,128651384258671),(156,986394983572717723),(157,1121516718168645818),(158,195727365283988),(161,1805985234970443780),(162,10330451431642890444808),(163,8121049167),(164,2089085),(165,423388398590771222),(168,127007888703656),(171,1067471873238204571),(172,12684894363),(174,202317522362413),(176,23892107332),(177,1148537216286769206),(179,227054654545955),(180,17613853160288775911932482322849480708),(181,7017946483096730252800011519868932),(183,8670929082530800148642),(185,252565158334463871949644275778),(186,65592084914384825035800735),(187,9297996782744386895935),(197,138553096601796),(198,58488121135484498930070150647742922756),(200,1612358492768493606),(203,69521167556555820678529177),(204,138552693669942),(210,136904634491092),(211,8560118013149324796040),(212,1035923583082487973),(215,1144052859253997654),(220,16913219796),(222,1315075283132653602),(225,94569275629730),(227,11806479223651746291744),(228,16711630906),(229,229252805451826),(230,16913170523),(232,119861130461267),(233,220457316237342),(236,10846928735012546469922),(238,6004321182253668927820097734909960),(240,14967029935),(242,116558433837080),(247,1035923583082487970),(248,1035927981531652258),(250,959373385875783842),(254,224855362748446),(255,213860246470686),(256,217708537167902),(258,215509513912350),(259,572008835225968695),(260,16711598134),(261,1751936541212688388),(262,129206912041109),(267,9187523510826781974664),(269,1765472084005863454),(270,1144052859253735478),(274,117659958763574),(276,1342130966160039973),(277,572017630715011113),(282,77077212210585883121041558),(283,225330175238654026754770034692),(285,15503384725),(287,1769950939722170372),(288,196819493969958),(291,202317522141229),(293,69294386187834501602922393121289633796),(294,140204713124075),(296,194072325898302),(297,1585393522872991838),(298,71939794188730202729193658),(300,1823994135250616324),(302,16979959956),(304,139104932913371),(306,1040453574143369399),(307,8043636202882311872663),(308,1148544913472413879),(311,1135035764393869423),(314,216059739471876),(317,1860056470931521615),(322,255041944849009797557095907332),(327,77077802474867196211576995),(335,11879694508),(336,11879678120),(350,213312570884100),(353,1720444883825385559),(354,1765463285496799278),(361,6511270041899372280465039273943090),(362,8523224525001704358041),(364,7969961830873688359064),(381,195720318132297),(388,37479504587904174327562244),(392,23576045938027306682605589),(396,61150978370316685233117197056474423300),(397,9187514494833447583896),(399,911148050308331438532800512004),(403,103372566474991958699524150),(418,225328059175747842285173432324),(421,1765453939111059511),(423,140201558532279),(426,1153058408100192424),(427,107605835413450544845873187),(442,153387106943006),(443,1720444883556589615),(444,210015244214303),(446,2878034376010418585604),(450,1153061708313059515),(454,5152301559151106050358877644718232),(455,117661972283475),(458,9371792768990950310058),(462,911157117252113673832617967620),(464,1720503715952058423),(468,136904701599913),(474,7158160952250988773529),(475,1148544913539522743),(477,17114824916),(490,1121525514530103479),(491,1053944579600760895),(492,112162736734356),(495,210015244501039),(499,139650460467263),(501,1765453939111026734),(502,127005942415513),(503,911157118322033837307026702340),(504,1441218405373247533),(505,103366643802266),(506,16710885463),(507,1148549312391405783),(508,61151627481710076994043219903246467076),(509,15503892629),(511,1121523315238166681),(514,3136297798593279148036),(519,264946674236744958718098243588),(520,69293758047160790948467845551450456068),(522,65304815857148778797689194101604581380),(524,1585384726779904086),(529,2878034376010619912196),(533,1486240109874995269),(536,22971214066320769101824004),(538,202317522116677),(548,1657521482702315599),(551,544982289659535380),(553,130303403532450),(555,38085258972482823352860702),(556,65139636487751095388803246415384338457),(561,364826208527409156),(563,16980459677),(564,77682892686577302802784439),(565,193528073011232),(566,118761551667362),(567,1769956439092584452),(572,574473698252265858656890011784),(582,14757800630218742456355),(585,572007186294095894),(586,36573806464479968958545975),(593,127008022913193),(595,1121513966234492968),(598,8560140527299170836616),(602,93700237486280254487199846),(605,117110270623897),(614,93701049016916505224740902),(624,1121522765414580319),(625,136353804124255),(629,1035927978377003071),(643,55617339886213690209132638),(644,69826169618494),(645,118210252169369),(656,1540287703517159503),(657,963872587053187123),(658,1540281106178498585),(662,1039902277465188234317653049348),(664,631421359829732681397136998572),(665,206719461556345),(666,140202699579566),(667,181974409265182),(668,1117003766786097247),(670,139103993036956),(673,11806344093673095364656),(682,51681945788441),(687,1144014369366941753),(689,23576857662336488708489220),(696,104465886863513),(698,140201558532283),(701,1153061707843297467),(702,118761551577250),(706,1144052852139614315),(707,1035929081647267990),(709,846771849044107412),(712,1333157302681018376),(714,1860056470931546191),(715,9372067503961651208345),(718,1121523315238051993),(719,1585317101647241241),(728,131406606549150),(734,100616656674964),(738,38387453542908282939334729),(739,103366375219353),(740,1144052859253260399),(741,1720571878760570959),(750,119857237680279),(751,14094852773211485650975),(752,1144052859253489688),(753,1153061708111732919),(755,1720444883825049647),(759,111225234170170146155667460),(764,69521278246019214779342950),(765,69518842933494924733825097),(767,1720503712999268424),(768,31133308234820811571666976),(769,116559507578920),(770,23891632196),(771,5050859798758516241247103022186571),(774,69521167601592367714730146),(779,14094366416892758843432),(788,7932973754488771240105),(789,9372080964728391524414),(794,16711999599),(808,1720444884026638395),(816,129206912057538),(823,25233924121),(828,103371644043187386374045736),(830,1441182670104338464),(834,572015983461122086),(836,117110606168217),(837,3547457),(838,27716632626),(841,3252489),(861,3186967),(866,128658296397896),(869,202317387866160),(873,119860995186760),(876,28253503538),(878,1035947775290556499),(884,3252519),(885,1540278906819895327),(889,3481897),(892,3186987),(893,3219755),(894,112162871017627),(896,1400721750908461150),(898,3800452665383399792678),(900,202317522370633),(902,3449143),(904,140203773485214),(907,3416379),(912,16980476091),(919,136353804886212),(920,3416411),(921,27985068082),(922,3219787),(925,1711496515489841277),(926,138548666662945),(927,1153058409308037273),(928,9408812373322172489902),(929,1144052856032034879),(930,1720501513976012894),(935,3481929),(936,3514697),(942,1711484419116605548),(944,117110606323865),(945,210015244607575),(948,11806488197316097802265),(949,96722699402085137442635832),(950,3383639),(952,3449175),(954,25636626479),(965,3514721),(966,1603383729173733434),(971,210015244476475),(976,572017632728301606),(977,572013783833763913),(981,3416427),(983,9408767322481753350302),(986,1148518522038804630),(991,1153058409241043112),(994,136904634491033),(996,195720317870121),(1003,524942798422984834207428886612),(1008,101166345371796),(1012,8458651263486426340319734364782633),(1016,13356577745123197026346),(1017,3137905),(1028,100066833662009),(1034,12617973923),(1038,1148548761762881719),(1042,129204160364709),(1052,1720444882952609847),(1055,1720477324451766366),(1058,77077581118445759212314760),(1062,1630362445917511754),(1068,210015244501051),(1072,13577560326557760356376),(1086,4464575988282216300617),(1092,12618144960200965808201),(1096,15436726471),(1102,210015244476471),(1104,963830800578166869),(1106,1441196415140692016),(1188,100066833408057),(1190,544985588529823794),(1195,1720444884026351671),(1198,139104127639708),(1199,227056533954630),(1201,2809977),(1203,3383607),(1204,1053942376886517823),(1205,12819243180),(1208,196819762864166),(1209,202321414701164),(1210,93695551328666912121307177),(1214,3481959),(1216,33249260347935453385998374),(1217,202867278176330),(1220,140754468577483),(1222,128654538793125),(1226,12617678885),(1227,199018987479082),(1233,136901479940246),(1238,13209409044479287640143),(1244,1612349146651025481),(1247,3088753),(1249,3383679),(1250,3137913),(1251,572023680042254392),(1253,3416405),(1259,210015244476478),(1260,210021687222334),(1261,1040432681274646678),(1262,1153058408234655928),(1264,3416445),(1273,139100973129882),(1277,138552223965370),(1281,210015244378174),(1284,3449209),(1286,3514649),(1287,3416421),(1290,572023680512278584),(1293,1720568580225490976),(1294,140754200232119),(1297,127005875314838),(1298,3137657),(1302,210015244443710),(1304,196821105041446),(1306,196821105041478),(1307,2916357),(1319,14227791877),(1320,5),(1322,193520355319840),(1323,25502392379),(1325,14497259673),(1327,94569275646117),(1330,210015244501047),(1331,210015244443703),(1338,69827109306430),(1341,8121049156),(1354,195720251088969),(1355,1261038683667218452),(1359,38387453335714659312222246),(1360,195721459228708),(1361,1144052859253768250),(1362,117656267776072),(1367,1441185969377484837),(1371,17181941995),(1376,12349243429),(1384,8120729636),(1386,11807055678910048485432),(1388,25703579684),(1389,210015244607582),(1392,8121057316),(1396,12617996332616565317657),(1401,1612349146650828835),(1402,3449191),(1407,69827109437531),(1408,140754200223897),(1409,9150544430646875717796),(1410,196819762864198),(1413,72241877939066984071413896),(1420,23892369516),(1421,25636626463),(1422,4058747618660606165062),(1423,4058747618660606165065),(1426,210015244632123),(1427,1477237308465422404),(1428,3481969),(1429,69826169782345),(1431,3023169),(1433,860289794953273506),(1444,3449189),(1445,202317387923497),(1450,8191322751511396016295),(1455,136903627808916),(1456,210015244001311),(1462,1053944575775555645),(1463,1053934681982845022),(1465,1144036913717919918),(1466,12988048106798344429600),(1467,4464575988282216226838),(1469,15906717853),(1471,11585127268431583174682),(1477,140754200363191),(1482,1720444883825385563),(1490,128657088421972),(1492,1058450378654703791),(1493,11437233557518980358191),(1494,1914073826997092360),(1501,1148539963388158127),(1503,1441211807900737568),(1511,11437260581316170539046),(1512,139652608213087),(1513,119861129764959),(1514,1540282755714834454),(1516,981902380738797652),(1519,486447590541025353),(1528,11437553315291949621270),(1531,202317522141225),(1533,175925887311897),(1535,968378385838825625),(1536,1441218405373280297),(1539,229254281846834),(1541,999917329071923353),(1544,1153058409375523029),(1545,1657394489109340233),(1551,24696963149),(1574,9150639029325103300719),(1575,846835010684043062270151082008),(1582,13691756731),(1586,193520355352608),(1589,193520355377181),(1598,2810185),(1603,118211795427476),(1609,1663173),(1613,210015244607550),(1623,1896075923175432265),(1635,1148544913002586302),(1636,8744810636617775857818),(1637,1121518367436087494),(1638,136901949841574),(1639,1342104577746755623),(1640,66527701835817),(1645,1585395721896280158),(1646,210015244443679),(1647,16980213949),(1651,3800421137436423536662),(1653,117110606332057),(1655,1720475121737195579),(1662,1747420847360221218),(1666,66524614721561),(1667,116558635663509),(1671,68727597793340),(1672,208915598770235),(1674,13578244842361549332517),(1675,25636626511),(1678,1441185969377509405),(1681,1486237360290619461),(1689,25300926532),(1694,342297763620593673),(1698,202317522083881),(1699,12685025454),(1700,139100771614868),(1702,3800421137436624863254),(1703,188022595969046),(1705,1720444882751512638),(1708,195717969240100),(1709,1720444883825385534),(1710,1148536114761744543),(1711,207266465407038),(1714,188022595969094),(1715,1540287703517159497),(1716,1720444883825287255),(1717,117658147291287),(1719,8120844338),(1721,117111680155796),(1723,15906414786),(1730,66527634686008),(1738,136904701575337),(1741,14130777950603501297690),(1742,130306423758996),(1746,139100973129898),(1748,11073953900),(1750,1941701),(1751,136904835907769),(1752,1671365),(1756,12348530725),(1757,1720571878760570927),(1759,195720317820963),(1761,855785096552456355),(1763,103912238424172),(1765,11476992165),(1767,92919739654292),(1768,117109331099801),(1769,210015244574799),(1773,118209782268057),(1774,1148520721666203814),(1775,11437553315291949621286),(1776,103372529658065006959230998),(1777,9150409311109021220904),(1788,1153061708111732943),(1790,1441220604195168281),(1791,102265051635863),(1795,572025879535648827),(1798,27985420347),(1799,1720477324451766382),(1801,1148544913472209071),(1802,963877533245440151),(1808,572013783833624614),(1810,819742003801809045),(1819,118211795779737),(1823,963862687354896441),(1827,1053958869560975444),(1831,103366442426531),(1832,175926021529625),(1833,128657222639702),(1835,1053925883809447993),(1836,100065759666233),(1841,71939794188730202393526444),(1842,9408807858725817925782),(1843,1148519072331587750),(1847,104465886994601),(1848,8560118008201522495624),(1849,66524614565913),(1850,1148556460089393342),(1854,8523364145386782736542),(1856,127006345191593),(1871,981888635099136155),(1875,14430150809),(1879,102815747006615),(1885,139654889898110),(1888,1135035757280305188),(1889,16980476108),(1890,138555109834872),(1892,1720503712730832990),(1897,69827109412951),(1901,628944270603886772051304562750),(1902,1035945570563047519),(1903,1144052858179518559),(1911,1603420021513486404),(1913,139651869827258),(1915,238048428498969),(1917,1720501515855061054),(1919,206720401080441),(1920,16913350765),(1932,14899962053),(1933,103365435662484),(1934,9150639005131887558712),(1935,9298212981914779746415),(1936,1441182670775509024),(1940,1144052860462088312),(1944,57732997076640522871013512),(1945,1135024768069632083),(1949,128658296529007),(1950,128657088553066),(1952,1053944575909773375),(1953,1135009369202589759),(1956,122608030015637),(1959,3800421137436625109014),(1960,14094366432287129591914),(1961,1135009372893577279),(1962,8633932013241286017178),(1965,1148556460089524414),(1977,544982289659494429),(1981,103371644043211575629873234),(1987,103366375317668),(1989,14020669548878781431934),(1990,1035930177400258623),(1991,138552693702714),(1995,14094366441083222614110),(1997,138554170310762),(1998,102263104798783),(2004,138553901875302),(2006,101166345396372),(2012,1144052859253981268),(2013,128655075156022),(2017,116560447381558),(2021,13577938637723626487916),(2022,16711852185),(2029,14227767377),(2042,1135024762163880007),(2043,954855490180595796),(2044,1720503715952058430),(2045,1720501513707577438),(2046,873798943896707223),(2049,14094267337698205089876),(2050,92369178271801),(2051,229260523446379),(2055,23891640397),(2058,2916429),(2061,176480139853883),(2066,102816686645417),(2069,954852741670437013),(2072,196825936879654),(2075,139648178307105),(2107,126458065297510),(2117,139100503253161),(2120,13356478653835424464970),(2126,1053942376483864633),(2128,128653061865505),(2131,3023211),(2134,1144052852139614311),(2144,1121525515268055208),(2156,69825901289545),(2165,60480320872521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2474264 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35143dc824b0f6d 0x232447f8915174a 0x72401684f11036 0x427b85490032) (w 0x1cfc05580d703a2 0x3fda025c4a10096 0x133c6ca814189e2 0x12c06b800107ea)) (q (w 0x2025c4a10156 0x12c0dc414d89e2 0x2c92025c0ab01ae 0x7243f289c30c6a) (w 0x6409d40ab8032 0x35c2a4873a81af 0x4cc01580e10156 0x1e12055c0190086))) (q (q (w 0x17c7e684191c1a 0x10c27f80ab121e 0x2ae02580190392 0x270c41c82170411) (w 0x640e484190f06 0x2f4a06bc0490afe 0x12c7e680d70752 0x2ac08686670056)) (q (w 0x16e2a4805a81af 0x2ac08686670056 0x35e02580d7121e 0x65479085630ed1) (w 0x16c487413b85d6 0x194202dc04b1f9a 0x2f4439289c30c6a 0x16c45a82611ca2)))) (q (q (q (w 0x640e4864706ca 0x12c06b88cb0156 0x163c207858c80b7 0x2484450890e82cb) (w 0x5e62a4802d0096 0x8243e1835f1ded 0x3f341aa88b50242 0x199c2a4802d02f2)) (q (w 0x35c465805b0126 0x12c00c81c90c32 0xfec5af404b8156 0x16a45b7405b8096) (w 0x6540f240d792e6 0x144c3fe878b026a 0x199c104802b12ae 0x640e4810d0946))) (q (q (w 0x44000804b00b6 0x35a086c0ab0a92 0xd9428986530fe6 0x640e486670056) (w 0x245206bc0110002 0x150440d88c90116 0x13c427b84dd09b6 0x50400085150a22)) (q (w 0x190c19e8cdf0852 0x44000810d01ae 0x2ac00c81c90a92 0x5345d2408b80b6) (w 0x8ac46440d78022 0x35a086c4f111fe 0x1fec59489730a92 0x199c104802b12ae))))) (q (q (q (q (w 0x22c580859d07fe 0x2ac00c81c900b6 0x13cc0b5404b8096 0x6408681c880b7) (w 0x18d4025408b8002 0x13c43eb89128097 0x69400085130157 0xac02585971f9a)) (q (w 0x2f4405540d78032 0xac7e681a50002 0x430400c804b01ae 0x13c47bd40ab8096) (w 0x643a287f90ee2 0x4540e8802b0a26 0x1f1400080190b2e 0x14402d40d78096))) (q (q (w 0x91c60f8237000a 0x175c0848af30f46 0x1b4c36e881b1fb6 0x81c244848b08fa) (w 0x2bd43988b291f9a 0x20fc3fc87f70ff6 0x428980d70412 0x162402580ab0f8a)) (q (w 0x1600c81c90056 0xeea028c1930845 0x167e68005049a 0xf9c40487010185) (w 0x19a2055c02b0032 0x36bc60840c38266 0x30e061804b13ba 0x82405c83d50001)))) (q (q (q (w 0x12c01580a7035e 0x30c00c81c9000a 0x1382053c1330086 0x2ac04784a701fe) (w 0x1402590c10412 0x29c55b86670056 0x4ea05cc0190392 0x147c40f88b5183e)) (q (w 0x640e483f50a3a 0x30c65784188187 0x1e2c34584b50bae 0x1ff43ff870d1652) (w 0x23c77d87f90ff6 0xac025820907ce 0x1e2c20c408f8032 0x1d143fc87fd195e))) (q (q (w 0x3c6433040c38bae 0x4c206bc50d17a6 0x3bcc59986271616 0x15f40b7807b0072) (w 0x141c0e2808d199a 0x175c0618f9d1c42 0xc342a780d70092 0x199c04780190056)) (q (w 0x29c05c8005156e 0x1ff43c582530096 0x12c2a780d70e8a 0x2adc333802b000a) (w 0xde01b8019014e 0x4d201cc05f0155 0x22cc1b2819504a2 0x724015851309e2)))))) (q (q (q (q (q (w 0x23e0d280010032 0x14047824d0371 0x160258037034a 0x14ec66580f50259) (w 0x268c6668ef30306 0x159c2b281c507b6 0x144c3a287f915ea 0x135c02580190056)) (q (w 0xde002802d0606 0x12c07b808b0055 0x29e002802d0022 0x29a05cc04b0f7d) (w 0x405c8667006e 0xac2fc80050022 0x12c00c80b90cce 0x2aa01bc0050022))) (q (q (w 0xac289808b0636 0x44000804b005a 0x2045c037000a 0x2602053c0110c06) (w 0xb41af80a7039e 0xf400c81c90546 0x22c00d84a101da 0x12c01b82091012)) (q (w 0xde099801b800a 0x640768f8d1db5 0xdc01580050096 0x2e2c1c680fc807b) (w 0x10c01c830301c2 0xdc334804b0032 0x37f445540398036 0xa8c54f82d3039e)))) (q (q (q (w 0x2874173820907ce 0xf401c84c513ba 0x42c01b802b0cd2 0x12c00c81c9005a) (w 0x6c02184ff000a 0xde00380008037 0x1b6406a87ad02c9 0x6f201cc4830296)) (q (w 0x1e443db855902ba 0xaac12c80790dc2 0x13dc24180390552 0xfa44588817120e) (w 0xfd42418b1d07ca 0xe60f980190392 0x248430389830e11 0x241201ec02d1202))) (q (q (w 0xf41fa80390bf6 0x18cc267863f0b4e 0x1c000830d0cce 0x1400d802d0096) (w 0xf6003800101ca 0x17c5e980110085 0x2fc44482528023 0x240400780388087)) (q (w 0x25c0008043120a 0x1e2c3fc8771005a 0x6c0088f970ffa 0x12c01e80190056) (w 0x40c0474011800a 0x1f043c581348073 0x22cc2d38609032a 0xb4278863f1fb6))))) (q (q (q (q (w 0x25c0dc86670002 0xc340088039000a 0x59201cc01b0096 0x206c2d483ef214e) (w 0x13c427b88ff122a 0x72401c85110a2a 0x25c000802d0032 0x405d801b000a)) (q (w 0x1400d8011012e 0x2c7a00ccfcd0023 0x23fc0e8890f17b2 0xac5d285c48037) (w 0x245400d8b010cce 0x13c40dc891311fe 0x12c00c81a50002 0x16002802d0022))) (q (q (w 0x9a2008c34500b5 0x1408d4019876e 0xae17c88c08037 0xcea016c0051eb5) (w 0x4e75783330026 0x3d5411c80610bb9 0x7bc2bb802c8073 0xf61c182e50362)) (q (w 0xf41c182ff05bd 0x3d5401c8266807b 0xe40d980128073 0x4e1c1803d000e) (w 0x2a414381e11039 0x4c00380850706 0x12dc1de818a8073 0x8c440e803901de)))) (q (q (q (w 0xe0c00380a9050e 0x5201cc013010a 0xccc19d855302aa 0xb943da828303da) (w 0x1c00980810072 0x1433640138706 0x396408e88e68073 0xf9424a403d800a)) (q (w 0x82c1148d588087 0x196c5d4404b8df2 0x258c6b2405b8a6a 0x82c67e405f924a) (w 0x1ccc60389750916 0x14d45aa866480f3 0xadc0bf8e9e8117 0x3bc10680af05be))) (q (q (w 0x154400382ff0a9e 0x25e7fa805e811f 0x2242053c0051d89 0x142c040a98a92) (w 0x2e600289348157 0x245a05dc0051179 0x1426a40bf800a 0x35600289228187)) (q (w 0x242206bc00509a5 0x144a040e1800a 0x3b600288e681cb 0x19aa07ac0051275) (w 0x1441740f7800a 0x3fe00288d281fb 0x378a081c0050625 0x14581410b800a))))))) (q (q (q (q (q (q (w 0x4560028f1c821b 0x1cba08dc0051e51 0x1473a411d800a 0x1b6002806c8243) (w 0x138a096c0050a71 0x146264131800a 0x17a42f58374800b 0x1f4c3b6895f189e)) (q (w 0x2099c61b07ca 0x3ac4ed413589ce 0x50672b80f48277 0x4ea0a5d09d01e9) (w 0xbfc0d3413b860a 0x5ae30d80e4829b 0x65a010c0210861 0xec40b941798602))) (q (q (w 0x1e003801c82e7 0x39200ecec101c9 0x25c072405f80be 0x5ee31580e4812f) (w 0x9a029c05300ad 0x185409340278bae 0x49e174831880af 0x20bec41d0001)) (q (w 0x14bc00041858a56 0x62e20d8000830f 0x209cc1390001 0x13b4000419789d2) (w 0x4fe26b813e8003 0x520cdc4d70849 0x5043b5401589ae 0x5be17f816e833f)))) (q (q (q (w 0x9a029c05500a5 0xa8c02b40278a32 0x376c144850a80ab 0x3b417480fe80af) (w 0x13cc02841a59292 0x13a0d3c4770a8e 0x295428a851109ee 0x101c20184351a7a)) (q (w 0x184414a824717ee 0x13dc1be41ab88ee 0x69c28a8437035b 0x182430881ab07c6) (w 0x92c3e941ab88ee 0x2abc03c41b98faa 0xaf203cc2cb03aa 0x82c03c855909ee))) (q (q (w 0x259c50782cb03aa 0x301c3ef868b0fa6 0x18743ea87330916 0x6ee26c8a5480f3) (w 0x63c0ff82bd0d95 0x11dc52a81a718d6 0x115c13c8ad4834f 0x35941f083f9073a)) (q (w 0x1db43ed8b290c8e 0x13cc3ef868b0fa6 0x63c23b8c6b006e 0x18943ee878b14aa) (w 0x17bc08b821a8393 0x7462d785ad0326 0x1c220d6c4f30359 0x11dc635852d0ba6))))) (q (q (q (q (w 0x199470980b483ab 0x3c0205ac3b7198e 0x276c1f641db8a92 0x15342a583011ffa) (w 0x7ae278803683cb 0x13dc18441ed974a 0x67c6328bbf01a6 0x16a485088d11176)) (q (w 0x1f6c59486370a1e 0x29443ef868b0f16 0xb9c72986250fba 0x3a0401b81e502a2) (w 0x76c2a481ed016a 0x34e2d480f4816b 0x99205ac549016a 0xb520f6c34f076e))) (q (q (w 0x22ec02283010b22 0x234417b8e730392 0x3343488a230a9a 0x1db427b8d4f022e) (w 0x143c3ed87d30de6 0x16ec2dc8e530c36 0x7b41ae8561006e 0x76c2d4882b01a6)) (q (w 0x162a05ac0b50a92 0x9542988179017a 0x130c25f845d0186 0x20742a8854f01de) (w 0x2f629a8665069e 0xb7c17f855103dd 0x1c4432c8d5d01e2 0x14c205ec5e3017a)))) (q (q (q (w 0x196422e813f00c2 0x130c0bf834f0706 0x83407780af046a 0x178c05e854f0aa2) (w 0x2342030c535006e 0x2f62d488bb1ce6 0x45e332835d01a6 0x5020bcc5a92141)) (q (w 0x30c3a0417f8b52 0x16f2061c5530782 0x154a061c0c32056 0x53424f808b0772) (w 0x2ac02484ad1ce2 0x19141ac8d470186 0x169c030811705fe 0x13c45d2408b8a6a))) (q (q (w 0xdc0458c0b0187 0x22e2d380610a6a 0x45e23280eb0985 0x1f7c34585a9033d) (w 0x125c2a985bd0a66 0x1914221833d07a6 0x45c06184bd1d86 0x17f4232845b08c2)) (q (w 0xdc03080d30116 0x178a045c5350b4e 0x22c08bcf010072 0xabc057408b816a) (w 0x66c031813f0c8a 0xb941418da50b4a 0x15442a780ef0c1a 0x20404280370be6)))))) (q (q (q (q (q (w 0x11aa031c3891cde 0x169c66f844302f2 0x18943ee878b0c8a 0xef406990050b4e) (w 0x15c0f485530786 0xa84147419b8a1a 0x36c42a980650366 0x12dc0618499077a)) (q (w 0xdc332819b05ca 0x45c03183891cde 0x118c30840c38b4e 0xa74594868b075a) (w 0x234447b87db0fbe 0x16a405e861d1056 0x369417380d302f2 0x173414582871cce))) (q (q (w 0x39bc08b80630186 0x169c045838900ae 0x5a4008408b816a 0x28c1f4816709ee) (w 0x16e4399893311ee 0x143c24185a90b76 0x1db46b28d4f0e62 0xb7c1a78383088a)) (q (w 0x1db46a780cd14a2 0x4601b87d50fa6 0x30e06983010c36 0x45e069817f0c49) (w 0x5b45ba83e90099 0x2f40bc89331176 0x29442d485bb0b72 0x1e2c17f8d4f1aca)))) (q (q (q (w 0x1f74008897d0eda 0x30c08b87db0fa6 0xdc0698e530906 0x1a22008c0b50116) (w 0x63c068404d86a2 0xd443b040bd8326 0x1404882c28187 0x193a048c0f50172)) (q (w 0x409681191b36 0x45e21c8ec281a3 0x54405d82e70ed1 0x1ffc3458a2303ca) (w 0xd94068864f01da 0x5546ff812d013e 0xcf424f81170002 0x208bc0930c8a))) (q (q (w 0x4fa0b4c1351e92 0x2dcc00f417f8302 0x142c02b8ddb01d6 0x614006401f8602) (w 0xbfc6e54185830e 0x27cc68382b70576 0x1a20c3c3511b4a 0x4d2034c081131a)) (q (w 0x4e4000419b8816 0x4ae138812a833f 0x6ce2a384dd0645 0x1c220edc20b0579) (w 0x1e820f4c61b137e 0x75e1bd85eb03ae 0x7b62a8854f03e9 0x2fa0f7ce4f00f5))))) (q (q (q (q (w 0x262437e41f595c2 0x190c1318135032e 0x7e64ec81978c7e 0x275c0fdc64701ee) (w 0x143407b8196840f 0x6ec00741978c8e 0xa8c2ab8d6f02f2 0x1f5450787dd0f16)) (q (w 0x167c42641798c4a 0x1ee43e087ab0f16 0x2ec07085cf0e12 0x6ee07a80d30172) (w 0x10dc27b8d15009d 0x69c56885570a2a 0x2ca40d583e30bb6 0x29443ef868b0f16))) (q (q (w 0x11dc20184090fba 0x13e31287db0e9e 0x13e0278a7b1265 0x283c027800f0aad) (w 0x3e01b86250faa 0x26e2027c36707d5 0xd4467541a78bb2 0xae40df80ae8413)) (q (w 0x2dfc08c849f07a6 0x190a105c33d19be 0x27c105821181ee 0x4c453287f70e2e) (w 0x3a9c063861b01da 0xb9c01e8209034a 0xbb4112420b8c8e 0xf9c53a82178262)))) (q (q (q (w 0x82a10fc6470437 0x35404f8cef138a 0xb9c01e82091d4e 0x3a9c1738209043e) (w 0x3eec0ea420b807a 0xdc19384f30296 0x203c594876d0f16 0x1f7450488eb11b6)) (q (w 0x186c17687db0fa6 0x88601e8ea7042e 0x127c08883c5007d 0x1d443c585470312) (w 0x1524069403f88ee 0x38423b854700ee 0xf41738cea80ef 0xc8c01f871a8313))) (q (q (w 0x384036809f0582 0x3a9c10b820901da 0x6fc0578119067a 0xf4c06682e70572) (w 0x31c24f818919be 0x88201fc03d034a 0x3a9c1738209043e 0x1dc05c4119807a)) (q (w 0x2ca43a78787164e 0xdc5ea87730ee2 0x31c24f83c5042e 0xf475380e101aa) (w 0x203bc119007e 0x24c105849301f2 0x27c01f835f00ee 0x324c08c80ed01aa)))))))) (q (q (q (q (q (q (q (w 0x31c7538209093e 0x24201fc2e7007a 0x16c40f08e63022e 0x110400081350302) (w 0x127c1a88cdf1926 0x38417382b704ba 0x1c8203bc4a10126 0x5a4000902502ae)) (q (w 0x31c06b811d1926 0x31c05d82f501fe 0x1de25082e700ee 0x372c511853d0009) (w 0xadc15a8d6b02a6 0xd4406183351b4a 0x124c1ae8365013e 0xb9c03b84a10226))) (q (q (w 0x2ba002c093007e 0x18a40778175027e 0xf4c17a80ff0b7a 0x321c24d849f0176) (w 0xadc1a88cdf06b2 0x9fc1c9409185ce 0x370c170820f0306 0x3cc41c940f983be)) (q (w 0x153c07a411385b6 0x71408581178d0a 0x24c078811305ba 0x71408b40f181fe) (w 0x3c451182e10172 0xacc28980f900f6 0xbd407f809305ce 0xfc04880c70176)))) (q (q (q (w 0x152c56c8f9681e3 0x7bc0da80d30a26 0xb9c07882b50a7a 0x2ec17a80ff0192) (w 0x24c01f8091018e 0x3324034801481e3 0x205415a853d03de 0x3fc07883510e42)) (q (w 0x31c05d804905ea 0xfc17380910192 0x3e40c5807a80d3 0x612078c2b302d2) (w 0x3bc09a82e103c6 0x127c2de8c9307a6 0x8441a88cdf01e2 0xfc1738ea70092))) (q (q (w 0xbd407580ba81e3 0x3c407f81510b0e 0xb9c00280d500d2 0x11dc5d64005807e) (w 0x339c25881f70ee6 0x35405c848307ca 0x97c0e180910a9a 0x2ec25d80c70ec2)) (q (w 0x38401f81f305ea 0x77c0464113806e 0x385406b857c811b 0x23417082dd0306) (w 0x42a08bc2e7007e 0x120c08b81c51a9a 0x3fc01b80e101aa 0x6ea085c03f0226))))) (q (q (q (q (w 0x2ac422807b0a9e 0x12408580190122 0x44c07f803705ce 0x3d3a085c03f000a) (w 0x35405c83c50906 0x31c75381e5093e 0x38400280370216 0xd440b44005807e)) (q (w 0x1da085c6431312 0x3fc51180b900fe 0xfc00280cd05ea 0x3c203fc09301c2) (w 0xd9403f80d500d2 0x1a617a80ff0126 0x1fe02480ab0431 0x422c06682df12d6))) (q (q (w 0x3fc00280cd1446 0xb9c01f80bb05ea 0x6ec01b40f18566 0xb7c1e084688227) (w 0x10ec21f82110c86 0x33407881ef0c8a 0x2ec17a80ff000a 0x35a078c2e7007e)) (q (w 0x27c03480370122 0x3c415b849b06a2 0x1a6173803f0176 0x337c03380c9056d) (w 0xbd407f908b00d2 0x1a601f82e70176 0x57c09f803700ed 0x1aec04d80af01be)))) (q (q (q (w 0xbf424f871507a6 0x33415f81f3037e 0x337c06180fb000a 0x12ec64380d506b2) (w 0x1a4063803f0ec2 0x1dc52f82e080ef 0x1a425d876104be 0xfc1738005019a)) (q (w 0x19c0e09004800b 0x1d8415b82b50192 0x1401f82e719be 0x8540f18d4680d3) (w 0x1de02480ab00fe 0x12ec06382e71f59 0xbdc46b4091807e 0x44410183b48137))) (q (q (w 0xf4c7fe80af02b2 0x1d8404881bf093e 0xfc17384bb018e 0x234236409180d2) (w 0xd4410840c381ae 0xacc1fd807681bf 0x84407b863f1b3a 0xfc0028091200a)) (q (w 0x3e2078c06905ce 0xb6c73240f9837e 0xe240478e710aa6 0x2ac0a683830716) (w 0x12407882e70032 0x140489005007e 0xa7c6d4807e811f 0x22c00c808f1cde)))))) (q (q (q (q (q (w 0x24480280f100ca 0x1a4173803f000a 0x1a404890050186 0x16173803f000a) (w 0x27c0c9816501a1 0xcf41a883a7014a 0x3dc321836b01fa 0x102c0698647000a)) (q (w 0x1eac3ff868b0a12 0x3b41b58c9b0fee 0x6ea01fc13701ea 0x95c0338d9d07f6) (w 0x27c1a887210666 0xdc076835d06be 0x19601f809308ce 0x1a66d683fb093d))) (q (q (w 0x24c01b86450376 0x11dc0d9408f807e 0x1cb407087170f16 0xe9c036809f0e4e) (w 0x194047833d06a2 0xfc0498037000a 0x132032c0bb032a 0x59404f8559036a)) (q (w 0x2d243b887ab0dd6 0x1c243dd87b909ee 0x1912026c48301fa 0x2cbc309408f80d2) (w 0x47c102837d082a 0x10a41af80b70246 0xd4466f806d013e 0x17542e9808f067a)))) (q (q (q (w 0x11dc5ef80b9009a 0x120c07680fd01c2 0x19401b8ea701aa 0x24c06980f5000a) (w 0x6fc06d403f807e 0x404064810307b2 0xd44390853d0b82 0x3246d6849e809b)) (q (w 0x6ca032c53d0c8a 0x1c9c39687170f16 0x11dc032833d074e 0x1b405d819501c2) (w 0xdc04f80ed06be 0x2adc07b8005009a 0x31f4593404d807e 0x15241e280b91ace))) (q (q (w 0x3540708037093e 0x3dc02680c7190e 0x32a01fc03f156e 0x4c42aa80ff05fe) (w 0xfc10881130032 0x65a026c0e10176 0x1c944e186510a26 0x27c19e81370ed2)) (q (w 0x35c2a6846c80db 0x24c01b81bb0032 0x1341a88cdf00da 0x13605d803f000a) (w 0x3845ef81e50171 0x1340638c8701aa 0x13606980f5007e 0x2092036c0f7156d))))) (q (q (q (q (w 0x32415d82b705fe 0x23e322853d0b86 0x132030c06300c1 0x406a031c03f011e) (w 0x2ec6498769025a 0x3a9c2a7820d093e 0x2d2409e408f8126 0x12ec0638a2d0ff2)) (q (w 0x1ffc34587690176 0xd9404780d5145a 0x182047c09f0126 0xc7c0c640918a92) (w 0x63c2ec8b290f0e 0x1dcc3b88277032a 0x1c1430084f7163a 0x152405c83e51ace))) (q (q (w 0x24406a81310906 0x384047803708ee 0xcf41a8863d01fa 0xfc0268ab700c6) (w 0x35a47a0403f800a 0x224478404d9aa6 0x136026892100c7 0x81c2898b2b1e81)) (q (w 0x169c58c811c8113 0x1431287d5141e 0x7c2047c645007e 0x24607982130362) (w 0xfcc3d780150aa5 0x5601b80850102 0x24415881bf08f1 0x43440a84528123)))) (q (q (q (w 0x5404880a58206 0x1a46d680ab093e 0x19140478ea70092 0x189200ac21108ce) (w 0xf1408e40699a66 0x472034c069016f 0x137c12540b99b5a 0x173c42684f711da)) (q (w 0x1f543d5825303aa 0x1f6c5948a090fa6 0x403c31287dd0f16 0x8c3ee878b19b6) (w 0x8e31287d5141e 0x2044488e250985 0x2940248091010a 0xfec05580230a1a))) (q (q (w 0x169c7538037093e 0xb640bc81628047 0xf146bb81150772 0x540478ea70046) (w 0x191401b803f000a 0x36a47c340158422 0x19942e689728047 0x3344467408185ae)) (q (w 0x2164b98b050d8a 0xad2047c099120d 0x130c040881508a6 0x8c047808507b6) (w 0x25f400c8b290a1a 0x8e2d386250fb6 0x20426183db0109 0x25f400c8cdb1652))))))) (q (q (q (q (q (q (w 0x18943ee878b0fb6 0x94a040c03f000a 0x12dc17281c512e2 0x3e1c15a80810cb6) (w 0x8c66d8ae1036a 0x2e400c8dad0932 0x1f6c3ee897d0f16 0x169c00a87610c4a)) (q (w 0x1410886430c8a 0x3b2200ac065007e 0x18943e989c30a26 0x11dc45840238036) (w 0x20c054406590c2 0x2060bf813f0986 0x90c33e85450c25 0x1e2041c4f70042))) (q (q (w 0x27140fd408586be 0x8e00d80230c4a 0x8a047cd051181 0xfc00a835107ce) (w 0x29d40474023800a 0xfc0be81350a1a 0x337c1a883e7067a 0x3bfa011c023002a)) (q (w 0x8c04783e71abe 0xd441f3833d007e 0x51c05e4023802a 0xe9c14d82952142) (w 0x29443ef868b074a 0xd7c462408f8c4a 0xabc1fd816300fe 0x6d41e2849f0932)))) (q (q (q (w 0xa445fd80751b0a 0xcf41eb8195075a 0xec31287df0d16 0x14214833d011e) (w 0x5466f8351007e 0x68c025407f8046 0x69c2a488b88097 0xe9c0ca80511162)) (q (w 0x1a2c3ed897d074a 0x10a43128a510fbe 0x295428881ac811f 0x58c1b4835f11da) (w 0x6541d6855108da 0x1f7c345878b006e 0xec31287dd14a2 0xcf466f807f011e))) (q (q (w 0xd440118005007e 0x367431f4023802a 0x270c2ff80890216 0x3dc3128ab70fa6) (w 0xd4401f80050036 0x22ba01dc01519be 0x2d840ca8193010e 0x29441d283a7206e)) (q (w 0x1f7c38b89c30d16 0x2ba03fc7d50fa6 0x153c10680ef0102 0x2061ac83510aa2) (w 0x11b42a8801100d1 0x337c01f800501ae 0x21e00a80230076 0x161c0668a9700c9))))) (q (q (q (q (w 0x2c415982af00ee 0x283400783c5093e 0x187c3ed87dd1652 0x21c04580810032) (w 0x14011803b006e 0x752007c015007e 0x23dc476814703a2 0x35ba011c18f1026)) (q (w 0x120c52d81630546 0x10a42878023006e 0x1f6c5948a09006e 0x1a2c1d387dd0f16) (w 0x142011c6250fbe 0x8c40f8921028e 0x1a2c21483a5074e 0x8e75386250fbe))) (q (q (w 0x8c1eb80b70c09 0x3a9c31287d5141e 0x23b406781c88047 0xdc287881311b2) (w 0x15246e7867880a3 0x31c08e83c502c2 0x143c24187d5141e 0x3a9c31287d30eda)) (q (w 0xd440118c01006e 0xec31287df0d16 0xcf401f8cdf001e 0x12a032c005002a) (w 0xc8c1908105024a 0x64c5e78bab0536 0x240446f88f10a46 0xe941d38065103e)))) (q (q (q (w 0x1c5c50780370852 0x1a2c3e989670faa 0x162475386250fbe 0x337c007803b0046) (w 0xfc00a833d06a2 0x359c0e4404b800a 0x1441af880f11b6 0x1463b680370a1e)) (q (w 0x14446f835f11e1 0xcf401185890096 0x1f6c4be87d306a2 0x3c01d8ea70c4a) (w 0xfc002801519be 0x5409e84ba802b 0x31c31287d5141e 0x16002803f001e))) (q (q (w 0x2007c12b132d 0x554000c49f1926 0x39f4261401582b6 0x152c1bf838101de) (w 0xbea004c54d0012 0x1c2402c40238b72 0x40ac6838cc88077 0x2540b8800e807f)) (q (w 0x3e56d8c9b0ba2 0x400a025c50b030d 0x283c2ff85d1152a 0x1463e989c30faa) (w 0x105202cca252005 0x1f7c34584f909f6 0xaf430540658c3a 0xc2c01f407786fa)))))) (q (q (q (q (q (w 0xfe1a88d49056a 0x141ae804b12d1 0x2060be84428097 0x1448a8ed3121d) (w 0x1d8c03140878036 0x18e512801b1ea2 0x4a202cce4700b1 0x144c08a80899a46)) (q (w 0x1cd42e88adb164a 0x23e58d8775040a 0x3d0447b806503f1 0x1dd4102808f1056) (w 0x1f543d58d171636 0x52c09d814080cb 0x19417b861700a2 0x18c07b861b000a))) (q (q (w 0x1406f801b00b2 0x142c4574051944a 0x2c94707835d05f2 0x345c2e88c9b011e) (w 0x159c6df800e80b3 0x5743b18edd1ca6 0x1f543d58a0f142a 0x2c943ed897d1652)) (q (w 0x3e79d87d31386 0x24844998501004d 0x394c1cc860a804f 0x9c3268763001e) (w 0x2ca45048f3b010e 0x28dc3e989c30fb6 0x6c02887d5141e 0x283c0448604801f)))) (q (q (q (w 0x345c10287350f56 0x270c3ea8b1b0eea 0x12c7fc40278fa6 0x1f4c4e18aff004e) (w 0x6c0288f3b001e 0x9c02c88f6804f 0x14479d8b25001e 0x270c3ea87ab0036)) (q (w 0x382007c61b0fa6 0x4dc00280bf21d6 0x1b4007801b01ea 0x16d45578558801f) (w 0x12e1f88274804f 0x3ac0e290310985 0x16d43e440519bb6 0x14402b818480b3))) (q (q (w 0x16d433e855880c7 0x1b627880be80cb 0xfc4648fdb1695 0x1c840028ba516f6) (w 0xd5c093806e807f 0xd7c1518079004e 0xbb40da803f11de 0x237403a8147005e)) (q (w 0x283c40d8915174a 0x259c3ed8b290faa 0x186c3ef868b0fa6 0x13c4002800f006e) (w 0x61a013c00f006e 0x141a88383000e 0xfe40b94007801e 0x644878d650a1e))))) (q (q (q (q (w 0x13cc0dc85cf1226 0x2ca440d803709ee 0x1e2c3e9876d0fb6 0x18140a3861b0fba) (w 0xbe30d87d5141e 0xe3c00c84df2121 0x186c3ea87ab005e 0xdc323891511de)) (q (w 0x1400781eb0022 0x7d2008c027000e 0x22cc0628d49036a 0xdc487850f15d2) (w 0xd4429e8005001e 0x8200cc7210b4e 0x7d408483f1024e 0x11141ab85491226))) (q (q (w 0x2eec332800d06ba 0x206c035871100b6 0x2ca43ea8a0f05da 0x1f4c4b387db12fa) (w 0x13dc30d87df0d16 0x14007803709e6 0x169c1a88011156e 0xe3c00c400d8e42)) (q (w 0x1f4c3b68647001a 0x1400780110c36 0x3a006c00511ba 0x244a006c00d03d6) (w 0xbb415180850a92 0xdc40d88dd11de 0x4401b800509e2 0x76a006c00d001e)))) (q (q (q (w 0xfa439980d90556 0x1524489887d135a 0x243c2878d651a9e 0x1f6c4be87d51036) (w 0x1f4c01b81670eda 0x23bc00780110c36 0x660068007000a 0xb9c459805d0105)) (q (w 0x1ccc0da82b50b8e 0x184570863d12ba 0x59c00c85490116 0x23bc27984f7156e) (w 0x1f5401b800d000e 0x1a2c3ed8b290fa6 0x3c008861b0fbe 0x3044ca4007800a))) (q (q (w 0x153c570863d12ba 0x15242a8808b00c2 0x191c0028007071e 0x4455b800d001e) (w 0x1b4007803709e2 0x160078037000a 0x2b6c094850d0335 0x15c0d48dda800f)) (q (w 0x14742f28a14801b 0x29d40b68b76801f 0xdb42f340118a52 0x10ac0b885368033) (w 0x2b6c64d827108a2 0x24f477787f10252 0x9242ac4027800a 0x642017c5bf0c76))))))))) (q (q (q (q (q (q (q (w 0x24f478f8b950006 0x80437481fd0eb6 0xe00289370b96 0x235201fc00511f5) (w 0x141ad405b800a 0x186002892480bb 0x2512035c0051215 0x1449b406d800a)) (q (w 0x1e6002891880eb 0xe2041c005117d 0x140724039800a 0x22600288e8810f) (w 0x20ca045c0051279 0x14266408f800a 0x2560028de08123 0x3d0a04cc00513f5))) (q (q (w 0x140bb40a5800a 0x2ae0028f8a8153 0x3e3a058c0051e01 0x1477740b7800a) (w 0x2ee002811a8173 0x3b7a05ec00502d5 0x147d440bf800a 0x30e0028f9a8183)) (q (w 0x42b2062c0051f71 0x1410e40c9800a 0x3360028fca8197 0x48200ec0050039) (w 0x140cc40cf800a 0x34e00281ae81a3 0x3a206ac0051e65 0x143a140d7800a)))) (q (q (q (w 0x36e002873c81b3 0x178206fc00502f5 0x1475d40e1800a 0x3a6002826e81cb) (w 0x1612075c0050b91 0x143f840ed800a 0x3ce00281cc81e3 0x4a016c0050059)) (q (w 0x1402f4013800a 0x3d60028f5280bf 0x29a04bc005012d 0x1455140a7800a) (w 0x15d41fb80ce800b 0x1042067cdf9070a 0x4ca07bc50506f2 0x18403a806b0022))) (q (q (w 0x3a40d54011817e 0xe406740fd8bc6 0x2bc0aa805c819f 0x8340f680ef02de) (w 0x17617f854f0aa2 0x1f544f08a570009 0x3425d40af8c3a 0x7cc02e8002801b)) (q (w 0x25f43ea87ab057e 0x1f4c4e183790fb6 0xe036803f0c3a 0x20c3b4901508dd) (w 0xde41028003001a 0x270c34585cb1b76 0x1f4c3ef8a0f12fa 0x1b430e87d50fb6))))) (q (q (q (q (w 0x2bc0478075007e 0x344421b807e8007 0x18743ea89e11d4e 0x13d41a1800307ce) (w 0x8a4568400d800a 0x1bfc36a81cb0066 0x1cc0e98035015a 0x356c1bc8ddf17e2)) (q (w 0x270c4b389d71406 0x18743ea87d30e2e 0x22405482a303ae 0x23c03a803f00da) (w 0xe2508003001a 0x1f6c4be80f7016d 0x1d742df87d31386 0x41dc07287d513c2))) (q (q (w 0x18743ea8a0f146e 0x294025400d8006 0xddc1bc8dd3040a 0x1f4c3ef89c30d16) (w 0xfc03680790c36 0xc006808f00ea 0x270c05f88588007 0xfc036861d0fa6)) (q (w 0x1e2001c003015e 0x1e34477400d89e2 0xd60a480028067 0x25a025d00711ed) (w 0x23c01b806b01fa 0x1e2c3ed874f1652 0xe403a86250fba 0x21202ec003006a)))) (q (q (q (w 0xdc02e80890546 0xc01f8075011e 0x38c1204003806a 0xa01ac3e9050a) (w 0xd0c019405d8a92 0x16dc50789e10c76 0x2db460985fe8067 0x278459489c30156)) (q (w 0x18743ea87db0fa6 0x52402e85b700e2 0x283c02e802680e3 0x1eac03687d31386) (w 0x176038861d0faa 0x152c02480f901dd 0x1ce17f8a230276 0x1f4c4e1879700b9))) (q (q (w 0x1c4036803f0c3a 0x8ec560801c80bb 0x1fe17f8a230a92 0x1ac03f8cd100b5) (w 0x36fc037407f816a 0x24407a85490162 0xdc047856103e6 0x259c01f807f0112)) (q (w 0x18743ea8a0f0fa6 0x1be001807100ba 0x5142e9834b0645 0x38dc041804108b2) (w 0x941e2823f068a 0x7405c8059036e 0x1e42a4808b0162 0x11f424584890046)))))) (q (q (q (q (q (w 0x23c037805b0e66 0x1fc04482a3006e 0x283c01f800300ba 0x1f6c59487d50e2e) (w 0x1f7450687d312ce 0x8e038806b0c3a 0xa8c011894d00c1 0xfc001807f0112)) (q (w 0xe02e803700e2 0x2640e0801500cd 0x35ca00ac7610976 0x31c17387e1002e) (w 0xc80287610132 0x8e17b805a802f 0xf2012c2f71191 0x34201fc0031d4e))) (q (q (w 0x222020c00305da 0xfc020405985da 0xc10d855e807f 0x10f408e403f807e) (w 0x32c17980e08083 0x14602880c080bb 0xc17385490095 0x4427a80148097)) (q (w 0xafc07d8ea70036 0x14340288efa802b 0x1f4c53a897d1386 0x6c30d83650fb6) (w 0x1f52002c015000a 0x1200ac61b0066 0x382002c03f03ca 0x13409a403385f2)))) (q (q (q (w 0x14344e18099084e 0x29d43e982b70a92 0x23470a861b00f6 0xd74779818300e6) (w 0xac0198e811446 0xc002803d05ce 0x6d42a4801c8057 0x9fc024820f002a)) (q (w 0x3a0451181830726 0xf4173803303ce 0x160158003000a 0xc00280171291) (w 0x8c17b80a0802b 0x177c059804a802f 0x9ec4f089c30eda 0x293c23d87d50fa6))) (q (q (w 0x940118e3f0c36 0x1404d8017002a 0x401400b801f0006 0xc00289490136) (w 0x343c6dc8ae0800b 0x5e0a48004802b 0x3a9c04c8db10239 0x1401b80f30ec2)) (q (w 0xc27a8058803b 0x1600e8005006e 0x1400182f90105 0x40540104003802e) (w 0xbb41b583571542 0xd241a38fc30186 0x1f543e98a0f12ce 0x162db861b1a1e))))) (q (q (q (q (w 0x5e008806300e9 0x1d8419e85b71a1d 0x1b407d8016803b 0x6140044017857e) (w 0xf7c188400980ae 0x2fc04a844f04f6 0x5c00480d500c2 0x1db407d8003057e)) (q (w 0x270c58d807900d6 0x374227401780da 0x28b4501864d013a 0x2c6c00b80d90112) (w 0x270c03680fb01e6 0x5e03c806b12ce 0x31200fcdc7008d 0x3a9c01b802589fe))) (q (q (w 0xf4c0cf402b89ea 0x13d4020817d0102 0x6fc2d380b118ba 0xc00f8f1b1ba2) (w 0x34a01fc0c70056 0x3fec2758aa521b2 0x270c01b801b1df6 0x252430f87d309ea)) (q (w 0x94015801d007e 0x79400ec4f5006e 0xfe2a480b08057 0x4d200fc01d003e) (w 0x372c649839503c2 0x343c19e8689093e 0x31c00e8ea7007e 0xac00f8003006e)))) (q (q (q (w 0x1524002401f89ea 0x6c015801d03e6 0x3cf2002c01f006e 0x1eac4e180070a92) (w 0x252430e87d50fa6 0x6c015801d000a 0x1627a801f006e 0xe0c2b887110059)) (q (w 0x794008401d8026 0x1b415f80fb1d4e 0xc00e8011800a 0x1d41ae80de803b) (w 0x14001800917fe 0x3dca00fc0370602 0x1dd40ff82bd01ae 0x1f4c4e1859519ba))) (q (q (w 0x7c03080d5017a 0x1b400e8079011e 0x3200fc005006e 0x7400f802b800a) (w 0x3ac0f4806a803f 0xdc00280030012 0x4601b80108013 0x159c570819d03b1)) (q (w 0xafc00280eb00ea 0xfe0f98549003e 0x3240ee8cd10089 0x8c02d80cd053a) (w 0x80434986e9007e 0x270c013877519ba 0x1eac59486f312fa 0x1f6c3e9827b141e))))))) (q (q (q (q (q (q (w 0x4406a80bd0faa 0xdc036800900c2 0x1400f82bf01f6 0x2400e802a8013) (w 0x25f475380168013 0xdc3ef868b0fb6 0x2402c861d0fa6 0x1b453280bf000a)) (q (w 0x1f4c4e18089006e 0x1400480590c3a 0x22444e806c8023 0xa9427d807c802f) (w 0x23c07d80290d1a 0x1f544e587d30112 0x1e423e85bb0b72 0x16430e80111d4e))) (q (q (w 0x1aa00ec009000a 0x2402c80890086 0x4400280610906 0x7c2a48074803f) (w 0x7600280b1003a 0x18743e989c3002d 0x44002800900b2 0x13c55781bc803f)) (q (w 0xa9412c823f0dc2 0x155c34680290792 0x8e50784490ab2 0x8c03a80390af5) (w 0x3a9c03c847d003e 0x1f54044808f0006 0x1f6c4be8b290fa6 0x16430e87df0d16)))) (q (q (q (w 0x440f980050012 0x13dc1fc401f803a 0x17c03584290a1e 0x23c0018ceb18ba) (w 0x1f743c587db1652 0xc2c00480590c3a 0x7c030801d0022 0x14008800d000a)) (q (w 0x300468e8308801b 0xa740478003062a 0x150c5324011800a 0x22401b806d01b2) (w 0x155c2178010803f 0xe41c240118f92 0x164001801f002e 0x1b200bc005053a))) (q (q (w 0xd200fc08914ce 0x15a40db8369054e 0x73c2ac80110fd2 0x259c4be8089011e) (w 0x1734226801700c2 0x1f6c5948b4b019a 0x1a2c006805b003a 0x283c3e989c30fbe)) (q (w 0x2402c861d0faa 0x1543464011800a 0x199422b82010a1a 0x17341ae836706d2) (w 0x4445280370c8e 0x18400f80370906 0x270c14e85cd002e 0x740668b4b089a))))) (q (q (q (q (w 0x1f5439887db1652 0x1a2c04780890fa6 0x2402c861d0fbe 0x16002800d00b6) (w 0x7b416f820d01cd 0xbfc2a881070a9e 0x714087802c8013 0xc17f8ddd0706)) (q (w 0x4617f8014801b 0x50c24681a10e65 0x156401790150042 0x278431d814f141e) (w 0x123c27a84a103e6 0x18743ea8a0f146e 0x16dc002800900ba 0xe8400d40098006))) (q (q (w 0x1f4c4e180110196 0x1400480330c3a 0x1a2004c1490b6e 0x16dc0088005007a) (w 0x260a480250012 0x71c50d87750061 0x38400d81951636 0x1a2c51b9005000a)) (q (w 0x1f7c50789c30f16 0x186c3ea87d30fba 0x260a480050012 0x15342a581390001) (w 0x24001800187f6 0x1524004401189ea 0x6c00380c28013 0x243e989c30f56)))) (q (q (q (w 0x13d4008861b0faa 0x3a0406c40078292 0x4bc044400986ba 0x2fc08382e48023) (w 0x14c37d8ccf01e2 0xd7406c82c5038a 0x271c51a8a310c96 0xc5403680eb0eea)) (q (w 0x1f543d58a0f0006 0x270c3ed897d1652 0x20c17c861d0fa6 0x4200ac075000a) (w 0xc0678061001a 0x3601b80050106 0x3a405c815d0075 0x123c047808b0162))) (q (q (w 0x2ca43ea87ab141e 0x20c17c861d0fb6 0x5401b8075000a 0x28c0054011800e) (w 0x149429083e91ade 0x120c6b284f71a9e 0x33c006806100b6 0x23c00184f30022)) (q (w 0x25f437987d5141e 0x18743e9876d0fb6 0x1d4002808305f2 0x2e0038015006e) (w 0x24066400d8a92 0x22c05880ed1936 0x1f6c594806d001a 0xbe430e87d31386)))))) (q (q (q (w 0x2c00380050106 0x4bc2bd80608013 0x4c04480370072 0x1db400580090a92) (w 0xc17c861d0fa6 0xe00380050106 0x3ac60f850100ed 0x345c0ff8549011e)) (q (w 0x1dd43ed8b291636 0x20c33787d31386 0x1b40018079000a 0x1942024009800e) (w 0x23c06d8b1b001e 0x283c3ef868b05f2 0x2404580190faa 0x20c33787d31386))) (q (q (w 0x1b40018079000a 0xc03c81eb000e 0x160438003800e 0x52405d400789ea) (w 0x12004c0050006 0x1524004400b8b6e 0x24c09b8e06801b 0x14001800d013e)) (w 0x4053400b8016 0x1c00480030016 0x284f5006e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h48 h50 h52 h56 h58 h59 h61 h64 h89 h90 h100 h105 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2474264 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3896,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z977 u52 52),Z1812,(R Z2857 u120 120)⟩,⟨⟨(R u71 Z311 71),Z3986,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),(R u57 Z2074 57),Z3328⟩,⟨⟨(R Z550 u44 44),(R Z4103 u100 100),(R Z550 u44 44),(R Z550 u44 44)⟩,(R u90 Z1404 90),(R u48 (R u46 Z2342 46) 48),Z3525⟩,⟨(R u71 Z727 71),Z1572,(R (R (R Z2694 u100 100) u114 114) u120 120),Z3756⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3920,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1013,Z1892,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z379 1),Z4010,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1215 u96 96) u120 120),Z2170,Z3380⟩,⟨⟨Z592,Z4127,Z592,Z592⟩,(R Z1450 u61 61),Z2393,Z3602⟩,⟨(R u1 Z800 1),(R u32 Z1604 32),(R u113 Z2739 113),Z3787⟩⟩,⟨⟨⟨Z161,Z3942,Z161,Z161⟩,(R u6 Z1067 6),(R u70 Z1950 70),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u90 Z453 90),Z4031,(R u90 Z453 90),(R u90 Z453 90)⟩,Z1328,(R (R Z2220 u105 105) u123 123),Z3427⟩,⟨⟨Z633,Z4165,Z633,Z633⟩,(R u32 Z1484 32),(R u48 (R u46 Z2439 46) 48),Z3644⟩,⟨(R u90 Z882 90),(R u113 (R u65 Z1682 65) 113),Z2787,Z3831⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3962,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1102 70),(R u71 Z2000 71),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z496,Z4068,Z496,Z496⟩,(R (R Z1372 u89 89) u123 123),Z2291,Z3495⟩,⟨(R u7 Z688 7),(R u32 Z1536 32),Z2594,Z3706⟩,⟨Z928,Z1751,Z2817,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3902,(R u65 Z22 65),(R u65 Z22 65)⟩,Z990,(R (R Z1825 u44 44) u52 52),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z315,(R Z3992 u100 100),Z315,Z315⟩,(R u71 Z1153 71),(R u57 Z2081 57),Z3337⟩,⟨⟨Z555,(R Z4110 u100 100),Z555,Z555⟩,Z1411,(R u46 Z2348 46),Z3572⟩,⟨Z739,Z1578,Z2700,Z3761⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3928,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1027 u5 5),Z1905,Z3096⟩,⟨⟨(R u65 Z396 65),Z4014,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1234 57),Z2188,Z3386⟩,⟨⟨(R Z602 u5 5),Z4134,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1454 u61 61),Z2401,Z3616⟩,⟨(R u65 Z821 65),(R (R u32 Z1611 32) u64 64),(R u56 (R u50 Z2754 50) 56),Z3801⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3946,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u6 Z1074 6),(R u7 Z1965 7),Z3231⟩,⟨⟨(R u90 Z466 90),Z4037,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1336,Z2259,Z3436⟩,⟨(R u46 (R u6 Z648 6) 46),(R u32 Z1497 32),(R u121 (R u113 Z2525 113) 121),Z3652⟩,⟨Z902,(R u50 Z1701 50),(R (R Z2802 u114 114) u120 120),Z3837⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3970,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1116 7),Z2005,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z506,Z4075,Z506,Z506⟩,(R u32 Z1380 32),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3501⟩,⟨(R u7 Z697 7),(R u32 Z1540 32),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3712⟩,⟨Z935,Z1760,Z2823,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,Z999,Z1869,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3996,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1163,(R u46 Z2122 46),Z3352⟩,⟨⟨Z574,Z4114,Z574,Z574⟩,Z1421,(R u48 Z2384 48),Z3578⟩,⟨(R u48 Z752 48),(R Z1583 u96 96),(R Z2724 u61 61),Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3934,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1041,(R u46 (R u6 Z1920 6) 46),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z421,(R Z4020 u100 100),Z421,Z421⟩,(R u90 Z1309 90),(R (R Z2194 u44 44) u59 59),Z3410⟩,⟨⟨Z616,Z4139,Z616,Z616⟩,Z1468,Z2422,Z3620⟩,⟨(R u113 (R u65 Z834 65) 113),(R u1 Z1644 1),(R u50 Z2758 50),Z3809⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3952,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1086 70),(R u7 Z1973 7),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,(R Z1347 u59 59),(R Z2272 u112 112),Z3443⟩,⟨(R u70 Z661 70),(R u90 Z1514 90),(R u121 (R u113 Z2532 113) 121),Z3658⟩,⟨Z909,Z1715,(R u56 Z2808 56),Z3854⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3976,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1124 7),(R u56 (R u48 Z2019 48) 56),Z3318⟩,⟨⟨Z519,Z4080,Z519,Z519⟩,Z1384,(R u48 (R u46 Z2330 46) 48),Z3510⟩,⟨(R u7 Z706 7),Z1545,(R u113 Z2624 113),Z3719⟩,⟨Z950,Z1772,Z2846,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3916 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1003,Z1880,Z3052⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4004,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u56 Z1176 56),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3373⟩,⟨⟨Z580,Z4121,Z580,Z580⟩,Z1430,(R u48 Z2388 48),Z3593⟩,⟨(R (R Z790 u96 96) u112 112),(R u32 Z1592 32),(R u113 Z2732 113),Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3938,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1053 u69 69),(R u70 Z1938 70),(R u46 Z3178 46)⟩,⟨⟨(R Z442 u26 26),Z4026,(R Z442 u26 26),(R Z442 u26 26)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2205,Z3420⟩,⟨⟨Z625,Z4157,Z625,Z625⟩,(R (R Z1479 u89 89) u125 125),(R Z2430 u112 112),Z3633⟩,⟨(R u50 Z852 50),(R u65 Z1670 65),(R u56 (R u50 Z2765 50) 56),Z3827⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3958,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1095 70),(R u71 Z1993 71),Z3246⟩,⟨⟨Z487,Z4063,Z487,Z487⟩,Z1356,(R u46 Z2277 46),Z3483⟩,⟨(R u70 Z673 70),(R u90 Z1526 90),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3665⟩,⟨Z919,(R Z1744 u114 114),(R u56 Z2812 56),Z3861⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3980,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1130 7),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3323⟩,⟨⟨Z526,Z4087,Z526,Z526⟩,(R u32 Z1394 32),(R u46 Z2334 46),Z3517⟩,⟨(R u71 Z720 71),Z1550,(R u113 Z2636 113),Z3735⟩,⟨Z963,(R Z1794 u100 100),(R Z2853 u120 120),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3897,(R u1 Z17 1),(R u1 Z17 1)⟩,Z980,(R (R Z1820 u44 44) u52 52),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z312 71),Z3987,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),(R u57 Z2076 57),Z3331⟩,⟨⟨(R Z551 u44 44),(R Z4104 u100 100),(R Z551 u44 44),(R Z551 u44 44)⟩,(R u90 Z1405 90),(R u48 (R u46 Z2343 46) 48),Z3531⟩,⟨(R u71 Z729 71),Z1573,(R (R (R Z2696 u100 100) u114 114) u120 120),Z3758⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3921,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1019,Z1895,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u1 Z382 1),Z4011,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1229 57),Z2181,Z3382⟩,⟨⟨Z596,Z4129,Z596,Z596⟩,(R Z1451 u61 61),Z2394,Z3613⟩,⟨(R u1 Z804 1),(R u32 Z1608 32),(R u113 Z2745 113),Z3789⟩⟩,⟨⟨⟨Z162,Z3943,Z162,Z162⟩,(R u6 Z1069 6),(R Z1952 u110 110),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u90 Z457 90),Z4033,(R u90 Z457 90),(R u90 Z457 90)⟩,Z1330,(R (R Z2222 u105 105) u123 123),Z3432⟩,⟨⟨(R u6 Z641 6),Z4166,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1485 32),(R u48 Z2444 48),Z3645⟩,⟨(R Z894 u114 114),(R u113 (R u65 Z1685 65) 113),Z2788,Z3832⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3967,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1103 70),(R u71 Z2002 71),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z500,Z4071,Z500,Z500⟩,(R Z1373 u123 123),(R Z2302 u61 61),Z3496⟩,⟨(R u7 Z691 7),(R u32 Z1537 32),Z2613,Z3707⟩,⟨Z929,Z1752,Z2819,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3904,(R u65 Z23 65),(R u65 Z23 65)⟩,Z992,Z1852,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3993,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1155 71),(R u57 Z2083 57),Z3339⟩,⟨⟨Z557,(R Z4111 u100 100),Z557,Z557⟩,(R u90 Z1415 90),(R u46 Z2354 46),Z3574⟩,⟨(R u32 Z745 32),Z1579,Z2704,Z3762⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3929,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1032,(R u6 Z1912 6),Z3097⟩,⟨⟨(R u65 Z399 65),Z4015,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1235 57),(R (R Z2191 u44 44) u59 59),Z3388⟩,⟨⟨Z610,Z4135,Z610,Z610⟩,Z1456,Z2419,Z3617⟩,⟨(R u65 Z824 65),(R (R u32 Z1612 32) u64 64),(R u56 Z2755 56),Z3803⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3949,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u6 Z1076 6),(R u7 Z1967 7),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z469,Z4038,Z469,Z469⟩,(R Z1344 u59 59),Z2265,Z3437⟩,⟨(R u6 Z650 6),(R Z1506 u26 26),(R u121 (R u113 Z2528 113) 121),Z3653⟩,⟨Z903,(R u50 Z1705 50),(R (R Z2805 u114 114) u120 120),Z3839⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3973,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1118 7),Z2011,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨Z510,Z4076,Z510,Z510⟩,(R u32 Z1381 32),(R (R Z2326 u110 110) u125 125),Z3505⟩,⟨(R u7 Z700 7),(R u32 Z1541 32),(R (R Z2619 u52 52) u59 59),Z3713⟩,⟨Z939,Z1763,Z2824,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1000,(R Z1874 u5 5),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3997,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1168 32),(R u46 Z2135 46),Z3353⟩,⟨⟨Z577,Z4117,Z577,Z577⟩,(R Z1426 u96 96),(R u48 Z2385 48),Z3579⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1584 u96 96),(R (R Z2725 u49 49) u61 61),Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3935,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1045,(R u46 (R u6 Z1923 6) 46),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z425,Z4021,Z425,Z425⟩,(R u90 Z1312 90),(R (R Z2195 u44 44) u59 59),Z3412⟩,⟨⟨Z618,Z4153,Z618,Z618⟩,(R (R Z1476 u89 89) u125 125),Z2424,Z3623⟩,⟨(R u113 (R u65 Z837 65) 113),(R u1 Z1647 1),(R u50 Z2759 50),Z3823⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3955 u100 100),(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1089 70),(R u7 Z1976 7),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z480,Z4045,Z480,Z480⟩,(R Z1348 u59 59),(R (R Z2274 u100 100) u112 112),Z3445⟩,⟨(R u70 Z664 70),Z1516,(R (R u113 Z2537 113) u114 114),Z3660⟩,⟨Z911,Z1724,(R u56 Z2809 56),Z3858⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3977,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1126 7),(R u56 Z2023 56),Z3319⟩,⟨⟨Z521,Z4081,Z521,Z521⟩,Z1385,(R u48 (R u46 Z2331 46) 48),Z3512⟩,⟨Z709,Z1546,Z2630,Z3721⟩,⟨Z951,Z1783,Z2847,Z3880⟩⟩⟩,⟨⟨⟨⟨Z35,Z3917,Z35,Z35⟩,Z1004,Z1883,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z368,Z4005,Z368,Z368⟩,(R u56 (R u32 Z1178 32) 56),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3375⟩,⟨⟨Z583,Z4122,Z583,Z583⟩,Z1433,(R u48 Z2389 48),Z3595⟩,⟨Z792,(R u32 Z1595 32),(R u113 Z2733 113),Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3939,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1055 u69 69),(R u70 Z1941 70),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z446 u26 26),Z4027,(R Z446 u26 26),(R Z446 u26 26)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2214,Z3422⟩,⟨⟨(R Z627 u69 69),Z4159,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1480 u89 89) u125 125),(R Z2432 u112 112),Z3639⟩,⟨(R u50 Z858 50),(R u65 Z1673 65),(R u56 (R u50 Z2766 50) 56),Z3828⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3959,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1097 70),(R u71 Z1994 71),Z3247⟩,⟨⟨Z490,(R Z4065 u100 100),Z490,Z490⟩,Z1365,(R u46 Z2278 46),Z3488⟩,⟨(R u70 Z676 70),(R Z1531 u96 96),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3670⟩,⟨Z921,Z1746,(R u56 Z2813 56),Z3862⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3981,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1139 71),(R u57 Z2067 57),Z3325⟩,⟨⟨Z527,Z4088,Z527,Z527⟩,Z1395,(R u46 Z2336 46),Z3519⟩,⟨(R u71 Z721 71),Z1552,Z2639,Z3742⟩,⟨(R Z973 u52 52),(R Z1795 u100 100),(R Z2854 u120 120),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3900,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,(R (R Z1823 u44 44) u52 52),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z313 71),Z3988,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),(R u57 Z2078 57),Z3333⟩,⟨⟨(R Z552 u44 44),(R Z4107 u100 100),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1409,(R u48 (R u46 Z2345 46) 48),Z3534⟩,⟨(R u71 Z730 71),Z1575,(R (R Z2697 u100 100) u114 114),Z3759⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3922,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1022,(R Z1900 u69 69),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z383 1),Z4012,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1231 57),Z2183,Z3384⟩,⟨⟨Z599,Z4130,Z599,Z599⟩,(R Z1452 u61 61),Z2395,Z3614⟩,⟨(R u1 Z809 1),(R (R u32 Z1609 32) u64 64),(R Z2750 u125 125),Z3791⟩⟩,⟨⟨⟨Z163,Z3944,Z163,Z163⟩,(R u6 Z1071 6),Z1958,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u90 Z459 90),Z4034,(R u90 Z459 90),(R u90 Z459 90)⟩,Z1333,Z2252,Z3433⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4167,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,Z1490,(R u48 (R u46 Z2450 46) 48),Z3649⟩,⟨Z898,Z1693,(R (R Z2800 u114 114) u120 120),Z3833⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3968,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1110,(R u71 Z2003 71),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z503,Z4072,Z503,Z503⟩,(R (R Z1374 u89 89) u123 123),Z2317,Z3498⟩,⟨(R u7 Z694 7),(R u32 Z1538 32),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3708⟩,⟨Z931,Z1754,Z2820,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,Z993,Z1860,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3994,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1156 71),Z2086,Z3341⟩,⟨⟨Z563,(R Z4112 u100 100),Z563,Z563⟩,(R u90 Z1416 90),Z2382,Z3575⟩,⟨(R u48 Z746 48),(R Z1581 u96 96),(R (R Z2721 u49 49) u61 61),Z3763⟩⟩,⟨⟨⟨Z88,Z3930,Z88,Z88⟩,Z1034,(R u6 Z1915 6),Z3098⟩,⟨⟨(R u65 Z405 65),Z4017,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1237 u26 26),(R Z2192 u44 44),Z3390⟩,⟨⟨Z612,Z4137,Z612,Z612⟩,Z1457,Z2420,Z3618⟩,⟨(R u113 (R u65 Z828 65) 113),(R (R u32 Z1613 32) u64 64),(R u56 Z2756 56),Z3805⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3950,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1077 6),(R u7 Z1968 7),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z474,Z4039,Z474,Z474⟩,(R Z1345 u59 59),(R (R Z2270 u100 100) u112 112),Z3439⟩,⟨(R u46 (R u6 Z651 6) 46),(R u90 Z1512 90),(R u121 (R u113 Z2529 113) 121),Z3654⟩,⟨Z905,(R u50 Z1707 50),Z2806,Z3840⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3974,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1120 7),(R u48 Z2016 48),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨Z512,(R Z4078 u100 100),Z512,Z512⟩,(R u32 Z1382 32),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3508⟩,⟨(R u7 Z703 7),(R u32 Z1543 32),(R u113 Z2621 113),Z3716⟩,⟨Z942,Z1768,Z2832,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3912,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1001,(R Z1875 u5 5),(R u57 Z2928 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3998,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u56 (R u32 Z1172 32) 56),(R (R Z2141 u44 44) u58 58),Z3357⟩,⟨⟨Z578,Z4118,Z578,Z578⟩,Z1428,(R u48 Z2386 48),Z3581⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1585 u96 96),(R (R Z2726 u49 49) u61 61),Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3936,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1048,(R u6 Z1924 6),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z428,Z4022,Z428,Z428⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2201,Z3413⟩,⟨⟨Z619,Z4155,Z619,Z619⟩,(R (R Z1477 u89 89) u125 125),Z2425,Z3629⟩,⟨Z845,(R u1 Z1649 1),(R u50 Z2760 50),Z3825⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3956 u100 100),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1091 70),(R u7 Z1977 7),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z481,Z4046,Z481,Z481⟩,Z1353,(R (R Z2275 u100 100) u112 112),Z3446⟩,⟨(R u70 Z667 70),Z1517,(R u50 Z2560 50),Z3661⟩,⟨Z913,(R (R Z1742 u100 100) u114 114),(R u56 Z2810 56),Z3859⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3978,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1127 7),(R u56 (R u48 Z2025 48) 56),Z3320⟩,⟨⟨Z522,Z4084,Z522,Z522⟩,(R u32 Z1392 32),(R u48 (R u46 Z2332 46) 48),Z3514⟩,⟨(R u71 Z714 71),Z1547,(R u113 Z2632 113),Z3722⟩,⟨Z952,Z1786,Z2849,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3918,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1006,Z1886,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z370 1),Z4006,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u56 (R u32 Z1181 32) 56),(R (R Z2167 u105 105) u122 122),Z3376⟩,⟨⟨Z586,Z4123,Z586,Z586⟩,Z1439,(R u48 Z2390 48),Z3596⟩,⟨(R u1 Z795 1),(R u32 Z1598 32),Z2736,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3940,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1060 6),(R u70 Z1944 70),Z3199⟩,⟨⟨(R u90 Z450 90),Z4029,(R u90 Z450 90),(R u90 Z450 90)⟩,(R (R u90 Z1321 90) u122 122),(R (R Z2217 u105 105) u123 123),Z3424⟩,⟨⟨(R Z628 u69 69),Z4160,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1481,(R Z2433 u112 112),Z3641⟩,⟨(R Z866 u26 26),(R u113 (R u65 Z1676 65) 113),(R u50 Z2770 50),Z3829⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3960,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1099 70),(R u71 Z1997 71),Z3257⟩,⟨⟨Z493,Z4066,Z493,Z493⟩,(R (R Z1370 u89 89) u123 123),(R u46 Z2280 46),Z3489⟩,⟨(R Z682 u110 110),Z1534,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3699⟩,⟨Z924,Z1748,(R u56 Z2814 56),Z3863⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3982,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1142 71),(R u57 Z2070 57),Z3326⟩,⟨⟨Z529,Z4089,Z529,Z529⟩,(R Z1399 u26 26),(R u48 (R u46 Z2340 46) 48),Z3522⟩,⟨(R u71 Z723 71),Z1553,(R Z2645 u123 123),Z3746⟩,⟨(R Z975 u52 52),Z1800,(R Z2855 u120 120),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,Z986,(R (R Z1824 u44 44) u52 52),(R u56 Z2875 56)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3991 u100 100),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),(R u57 Z2080 57),Z3335⟩,⟨⟨(R Z553 u44 44),(R Z4108 u100 100),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1410,(R u46 Z2346 46),Z3553⟩,⟨(R u71 Z732 71),Z1576,(R (R (R Z2699 u100 100) u114 114) u120 120),Z3760⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3927,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1025 u5 5),(R Z1901 u69 69),Z3095⟩,⟨⟨Z391,Z4013,Z391,Z391⟩,(R u57 Z1232 57),Z2185,Z3385⟩,⟨⟨(R Z601 u5 5),Z4131,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1453 u61 61),Z2399,Z3615⟩,⟨(R Z814 u49 49),(R (R u32 Z1610 32) u64 64),Z2753,Z3792⟩⟩,⟨⟨⟨Z164,Z3945,Z164,Z164⟩,(R u6 Z1073 6),(R u7 Z1962 7),Z3211⟩,⟨⟨(R u90 Z463 90),(R Z4036 u100 100),(R u90 Z463 90),(R u90 Z463 90)⟩,Z1334,Z2253,Z3434⟩,⟨(R u6 Z647 6),(R u32 Z1496 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3651⟩,⟨Z900,(R u50 Z1696 50),(R (R Z2801 u114 114) u120 120),Z3835⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3969,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1113 7),(R u71 Z2004 71),Z3291⟩,⟨⟨Z504,Z4074,Z504,Z504⟩,Z1375,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3500⟩,⟨(R u7 Z695 7),(R u32 Z1539 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3710⟩,⟨Z933,Z1757,Z2821,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,Z998,Z1866,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3995,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1158,Z2117,Z3351⟩,⟨⟨Z569,Z4113,Z569,Z569⟩,(R u90 Z1417 90),(R u48 Z2383 48),Z3577⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1582 u96 96),(R (R Z2722 u49 49) u61 61),Z3764⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3933,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1039,(R u6 Z1918 6),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4018,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u90 Z1307 90),(R (R Z2193 u44 44) u59 59),Z3405⟩,⟨⟨Z613,Z4138,Z613,Z613⟩,Z1462,Z2421,Z3619⟩,⟨(R u65 Z830 65),Z1640,(R u56 Z2757 56),Z3806⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3951,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1079,(R u7 Z1971 7),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,(R Z1346 u59 59),(R (R Z2271 u100 100) u112 112),Z3441⟩,⟨(R u46 (R u6 Z653 6) 46),(R u90 Z1513 90),(R u121 (R u113 Z2531 113) 121),Z3656⟩,⟨Z907,(R u50 Z1710 50),(R u56 Z2807 56),Z3841⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3975,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1122 7),(R u56 Z2017 56),Z3317⟩,⟨⟨Z516,Z4079,Z516,Z516⟩,Z1383,(R (R Z2328 u105 105) u125 125),Z3509⟩,⟨(R u7 Z704 7),(R u32 Z1544 32),(R u113 Z2623 113),Z3718⟩,⟨Z947,Z1769,Z2843,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3915 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1002,(R Z1876 u5 5),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4003,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1174 32),Z2158,Z3372⟩,⟨⟨Z579,Z4120,Z579,Z579⟩,Z1429,(R u48 Z2387 48),Z3591⟩,⟨(R (R Z789 u96 96) u112 112),(R u32 Z1589 32),(R u113 Z2727 113),Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3937,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1051 u69 69),(R u46 (R u6 Z1925 6) 46),Z3158⟩,⟨⟨Z434,Z4023,Z434,Z434⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2203,Z3415⟩,⟨⟨Z622,Z4156,Z622,Z622⟩,(R Z1478 u125 125),Z2427,Z3632⟩,⟨(R u50 Z849 50),(R Z1661 u49 49),(R u56 (R u50 Z2764 50) 56),Z3826⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3957,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1093 70),(R u7 Z1978 7),Z3245⟩,⟨⟨Z484,Z4047,Z484,Z484⟩,Z1354,Z2276,Z3467⟩,⟨(R u70 Z670 70),(R u90 Z1525 90),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3663⟩,⟨Z916,(R (R Z1743 u100 100) u114 114),(R u56 Z2811 56),Z3860⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3979,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1129 7),(R u56 (R u48 Z2028 48) 56),Z3321⟩,⟨⟨Z525,Z4085,Z525,Z525⟩,(R u32 Z1393 32),(R u48 (R u46 Z2333 46) 48),Z3515⟩,⟨(R u71 Z717 71),Z1549,(R u113 Z2633 113),Z3724⟩,⟨Z959,Z1789,Z2850,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3919,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1009,Z1889,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z376 1),Z4009,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1213 u96 96) u120 120),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3378⟩,⟨⟨Z590,Z4126,Z590,Z590⟩,Z1449,(R u48 Z2392 48),Z3598⟩,⟨(R u1 Z798 1),(R u32 Z1601 32),(R u113 Z2738 113),Z3786⟩⟩,⟨⟨⟨Z141,Z3941,Z141,Z141⟩,(R u6 Z1063 6),(R u70 Z1947 70),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨Z451,Z4030,Z451,Z451⟩,Z1322,(R (R Z2219 u105 105) u123 123),Z3425⟩,⟨⟨(R Z630 u69 69),Z4161,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1483 32),(R u48 (R u46 Z2437 46) 48),Z3642⟩,⟨(R u90 Z873 90),(R u65 Z1679 65),(R u50 Z2771 50),Z3830⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3961,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1100 70),(R u71 Z1999 71),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z495,Z4067,Z495,Z495⟩,(R (R Z1371 u89 89) u123 123),(R u46 Z2281 46),Z3491⟩,⟨Z686,(R u32 Z1535 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3703⟩,⟨Z926,Z1749,(R u56 Z2815 56),Z3864⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3985,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1144 71),(R u57 Z2072 57),Z3327⟩,⟨⟨Z532,(R Z4102 u100 100),Z532,Z532⟩,(R u90 Z1403 90),(R u48 (R u46 Z2341 46) 48),Z3524⟩,⟨(R u71 Z726 71),Z1571,Z2682,Z3749⟩,⟨(R Z976 u52 52),Z1803,(R Z2856 u120 120),Z3886⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
