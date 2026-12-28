import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (lf 286739) (lf 1387141674136125476) (lf 15772475619) (lf 3539327)) (node (lf 12282175639) (lf 1564735) (lf 69826572574823) (lf 12282175639)) (node (lf 2617548835) (lf 15637995717) (lf 141304358969585) (lf 2617548835)) (node (lf 1053937981860438178) (lf 6107586579) (lf 3375425) (lf 1053937981860438178))) (node (node (lf 1417373) (lf 101717107859607) (lf 131407277777063) (lf 116560312827956)) (node (lf 1269787) (lf 140200551866551) (lf 140203907735727) (lf 1269787)) (node (lf 29140078370853) (lf 58829979607107) (lf 3383707) (lf 29140078370853)) (node (lf 3288719403) (lf 696345) (lf 3440987) (lf 3288719403))) (node (node (lf 10403094675) (lf 136901614280873) (lf 136905372803241) (lf 131953878499386)) (node (lf 2214830107) (lf 5033730115) (lf 141303419363561) (lf 2214830107)) (node (lf 56628540203047) (lf 14832738507) (lf 3211543) (lf 56628540203047)) (node (lf 16040452263) (lf 1810525) (lf 3391851) (lf 16040452263))) (node (node (lf 117108525670547) (lf 855787295844221082) (lf 1062978719843958954) (lf 136355548954736)) (node (lf 6375596055) (lf 14295802051) (lf 17181909176) (lf 6375596055)) (node (lf 1333091880732491784) (lf 13893198023) (lf 3309867) (lf 1333091880732491784)) (node (lf 3557187603) (lf 14967070879) (lf 3252619) (lf 3557187603)))) (node (node (node (lf 1335443) (lf 103916265447573) (lf 15772442787) (lf 126454038577176)) (node (lf 819742003801809042) (lf 8523341883) (lf 61030076833871) (lf 819742003801809042)) (node (lf 87650737709102135901454371) (lf 15637995657) (lf 3162371) (lf 87650737709102135901454371)) (node (lf 7315267629) (lf 121510330671253) (lf 3522881) (lf 7315267629))) (node (node (lf 148439304618014) (lf 855785096552530086) (lf 1071984270166999238) (lf 1474612)) (node (lf 10404224882845128286226) (lf 140200551833759) (lf 140203773485263) (lf 10404224882845128286226)) (node (lf 99517413499043) (lf 129206509478091) (lf 3244301) (lf 99517413499043)) (node (lf 4228243499) (lf 12765570287955625000986) (lf 3514795) (lf 4228243499))) (node (node (lf 801725406134829203) (lf 1116994424628740264) (lf 1925227) (lf 131955623329876)) (node (lf 10537361557) (lf 13624713411) (lf 141303419347121) (lf 10537361557)) (node (lf 127005338443943) (lf 14832738501) (lf 3244315) (lf 127005338443943)) (node (lf 3288719401) (lf 121510733455565) (lf 3285391) (lf 3288719401))) (node (node (lf 117110136316053) (lf 1548349) (lf 62129722712109) (lf 2080894)) (node (lf 14966595743) (lf 1630279) (lf 69826438225983) (lf 14966595743)) (node (lf 10994520702001000833058) (lf 16040714439) (lf 3375413) (lf 10994520702001000833058)) (node (lf 92484965266054652776169490) (lf 17114587295) (lf 3449251) (lf 92484965266054652776169490)))) (node (node (node (lf 1122313) (lf 846776247694688404) (lf 195720318304292) (lf 1245208)) (node (lf 10330320810210796666888) (lf 8523341871) (lf 132507192090855) (lf 10330320810210796666888)) (node (lf 11476983971) (lf 114362498449544) (lf 3227907) (lf 11476983971)) (node (lf 12684992683) (lf 120960574849172) (lf 3342661) (lf 12684992683))) (node (node (lf 13825851550) (lf 855784546461073558) (lf 1071983720075411622) (lf 126456051843126)) (node (lf 120409073885339) (lf 1144019321196232862) (lf 8855513644349823500462) (lf 120409073885339)) (node (lf 98967590576290) (lf 129207314768067) (lf 3211535) (lf 98967590576290)) (node (lf 7449600047) (lf 122610379350171) (lf 3457381) (lf 7449600047))) (node (node (lf 29139004497941) (lf 11584825526706189451290) (lf 13355938164705535475754) (lf 1785946)) (node (lf 12684894365) (lf 15235375299) (lf 811059) (lf 12684894365)) (node (lf 127005875298467) (lf 5302214727) (lf 3375401) (lf 127005875298467)) (node (lf 7583703081) (lf 1826911) (lf 3457393) (lf 7583703081))) (node (node (lf 954862087519248530) (lf 33539064504349) (lf 7584194605) (lf 954862087519248530)) (node (lf 12819095703) (lf 1695943) (lf 141304358887647) (lf 12819095703)) (node (lf 102815948431523) (lf 7583965263) (lf 3522869) (lf 102815948431523)) (node (lf 12148170899) (lf 1859683) (lf 3187075) (lf 12148170899)))) (node (node (node (lf 368669) (lf 1396149973036711958) (lf 1612349146651181126) (lf 1376296)) (node (lf 828750302635278484) (lf 69823216672815) (lf 140203907735783) (lf 828750302635278484)) (node (lf 8338730055520019054755) (lf 1663051) (lf 3416479) (lf 8338730055520019054755)) (node (lf 12684992677) (lf 1622166) (lf 3244363) (lf 12684992677))) (node (node (lf 1812127763) (lf 101717107875993) (lf 16712016103) (lf 139650191573046)) (node (lf 837756402579759250) (lf 175926021685280) (lf 1657386792662171728) (lf 837756402579759250)) (node (lf 56628003282983) (lf 7315497035) (lf 3178773) (lf 56628003282983)) (node (lf 11745452199) (lf 122060556427418) (lf 3424615) (lf 11745452199))) (node (node (lf 86321931657363) (lf 103916399583387) (lf 129207851638955) (lf 139653412798566)) (node (lf 14832607389) (lf 5704818755) (lf 1851570) (lf 14832607389)) (node (lf 1035927981128999074) (lf 7449862223) (lf 3522857) (lf 1035927981128999074)) (node (lf 97318457409704) (lf 8523604047) (lf 3391859) (lf 97318457409704))) (node (node (lf 1252017190694215698) (lf 103916399665325) (lf 131957301805228) (lf 1252017190694215698)) (node (lf 270365) (lf 127007486173379) (lf 140754603065566) (lf 270365)) (node (lf 129204361715875) (lf 131955422773452) (lf 3473719) (lf 129204361715875)) (node (lf 12550824099) (lf 811043) (lf 3383707) (lf 12550824099))))) (node (node (node (node (lf 548883) (lf 1387141674136125460) (lf 15504007363) (lf 100065759117336)) (node (lf 10671546515) (lf 4228341815) (lf 62129856897103) (lf 10671546515)) (node (lf 2885984291) (lf 13356277897) (lf 17249059064) (lf 2885984291)) (node (lf 3288703019) (lf 1744981) (lf 3408193) (lf 3288703019))) (node (node (lf 1679517) (lf 105015642841239) (lf 131407143526567) (lf 126455917625396)) (node (lf 50031738724379) (lf 140200551866543) (lf 140203773485287) (lf 50031738724379)) (node (lf 3020234789) (lf 12175256455500821782594) (lf 3178761) (lf 3020234789)) (node (lf 3288719399) (lf 991257) (lf 3490139) (lf 3288719399))) (node (node (lf 10403111059) (lf 136901614280857) (lf 16175145129) (lf 1523770)) (node (lf 4093911069) (lf 5570617411) (lf 141303419363537) (lf 4093911069)) (node (lf 10846928735012546469922) (lf 15906480331) (lf 3227927) (lf 10846928735012546469922)) (node (lf 16040583343) (lf 6241869909) (lf 3457387) (lf 16040583343))) (node (node (lf 117110136283283) (lf 855787295844155546) (lf 1071985919098699946) (lf 1966192)) (node (lf 6375858207) (lf 117111747289283) (lf 16712007864) (lf 6375858207)) (node (lf 8560081976655523119240) (lf 14966972619) (lf 3178801) (lf 8560081976655523119240)) (node (lf 3959873587) (lf 140202699612367) (lf 3375481) (lf 3959873587)))) (node (node (node (lf 1597587) (lf 846777897163571364) (lf 1053968771877191842) (lf 128653061865496)) (node (lf 1253401) (lf 4228309039) (lf 61030076833839) (lf 1253401)) (node (lf 11208532131) (lf 15638077637) (lf 3187075) (lf 11208532131)) (node (lf 7315365933) (lf 14765695172) (lf 3490115) (lf 7315365933))) (node (node (lf 1433759) (lf 855785096552530070) (lf 1071984270166999206) (lf 139650057355316)) (node (lf 10404368998033204142098) (lf 860289795624386718) (lf 140203773485231) (lf 10404368998033204142098)) (node (lf 99517413531813) (lf 129207314784459) (lf 3260685) (lf 99517413531813)) (node (lf 7449468971) (lf 12765570287955624935450) (lf 3375461) (lf 7449468971))) (node (node (lf 1220629) (lf 1531963) (lf 61030211084331) (lf 136353669906516)) (node (lf 12684861595) (lf 15235326147) (lf 8892402629997261095088) (lf 12684861595)) (node (lf 127005875314855) (lf 15906611405) (lf 3359011) (lf 127005875314855)) (node (lf 7583703087) (lf 121510733455517) (lf 3375473) (lf 7583703087))) (node (node (lf 117110136348821) (lf 4094124085) (lf 7315742797) (lf 117110136348821)) (node (lf 10671579287) (lf 179225630400578) (lf 210015244632158) (lf 10671579287)) (node (lf 10994736874783114616866) (lf 16040845519) (lf 3391797) (lf 10994736874783114616866)) (node (lf 12282405043) (lf 1144036915530023070) (lf 3473785) (lf 12282405043)))) (node (node (node (lf 17716936713) (lf 846777897163456660) (lf 195719646969892) (lf 139648178307096)) (node (lf 101715094462613) (lf 8523341855) (lf 140203907735787) (lf 101715094462613)) (node (lf 12013854883) (lf 127556637982856) (lf 3260675) (lf 12013854883)) (node (lf 15906218155) (lf 14966907031) (lf 3211591) (lf 15906218155))) (node (node (lf 1543675923) (lf 101717107974313) (lf 136905372803303) (lf 128655075131446)) (node (lf 120407194820755) (lf 1144019320927797406) (lf 9372026984762365821102) (lf 120407194820755)) (node (lf 98967590600869) (lf 981897982156300482) (lf 3244303) (lf 98967590600869)) (node (lf 11879702699) (lf 121510733373595) (lf 3539301) (lf 11879702699))) (node (node (lf 46732801155093) (lf 11584834533905444192282) (lf 13355938164155175485482) (lf 128658296356966)) (node (lf 14832378013) (lf 1017924579749298371) (lf 679987) (lf 14832378013)) (node (lf 127005875364007) (lf 6375989323) (lf 3408169) (lf 127005875364007)) (node (lf 11216124826914795126824) (lf 6376087631) (lf 3482023) (lf 11216124826914795126824))) (node (node (lf 954862087519273109) (lf 4094074925) (lf 13429734148749316948012) (lf 954862087519273109)) (node (lf 14966579351) (lf 15503843527) (lf 141304358887615) (lf 14966579351)) (node (lf 129204227498147) (lf 7583965261) (lf 3359031) (lf 129204227498147)) (node (lf 12550856883) (lf 843875) (lf 3219847) (lf 12550856883)))) (node (node (node (lf 630813) (lf 1396146124410372118) (lf 1612349146651181094) (lf 139649252048936)) (node (lf 828746454143238280) (lf 69823216672799) (lf 132507192058063) (lf 828746454143238280)) (node (lf 1351717) (lf 50033081294923) (lf 3449251) (lf 1351717)) (node (lf 15906218149) (lf 14899789974) (lf 3342667) (lf 15906218149))) (node (node (lf 5570224147) (lf 136901614297257) (lf 136904835915945) (lf 116560715481146)) (node (lf 981871590655615122) (lf 175926021586976) (lf 1657386792662171696) (lf 981871590655615122)) (node (lf 56628540153895) (lf 7315497029) (lf 3195157) (lf 56628540153895)) (node (lf 12819226795) (lf 999920078253801626) (lf 3457383) (lf 12819226795))) (node (node (lf 99516071190675) (lf 105015911276699) (lf 1071986469458690250) (lf 131957099724906)) (node (lf 2214846491) (lf 5704884293) (lf 3080313) (lf 2214846491)) (node (lf 1035927981531660455) (lf 14027448523) (lf 3162411) (lf 1035927981531660455)) (node (lf 3691421747) (lf 8523603999) (lf 3424627) (lf 3691421747))) (node (node (lf 10268893331) (lf 103916399665309) (lf 1957999) (lf 10268893331)) (node (lf 270361) (lf 15503777987) (lf 140754603065534) (lf 270361)) (node (lf 129205167055019) (lf 6107603027) (lf 3391803) (lf 129205167055019)) (node (lf 12550824083) (lf 7181492323) (lf 3408255) (lf 12550824083))))) (node (node (node (node (lf 548899) (lf 1387137825643986964) (lf 15504007331) (lf 102264782405656)) (node (lf 12282159251) (lf 4228341807) (lf 62129856897071) (lf 12282159251)) (node (lf 2886000675) (lf 15638077639) (lf 17249059056) (lf 2886000675)) (node (lf 3020251173) (lf 5704933445) (lf 3440961) (lf 3020251173))) (node (node (lf 1679533) (lf 100617327796375) (lf 127008828350631) (lf 128654940913716)) (node (lf 50031738740763) (lf 140200551866527) (lf 131407411994831) (lf 50031738740763)) (node (lf 3557105701) (lf 12175328513094859710530) (lf 3178765) (lf 3557105701)) (node (lf 4228259887) (lf 1794139) (lf 3318163) (lf 4228259887))) (node (node (lf 12013723795) (lf 136901614182553) (lf 16712016041) (lf 139650460008506)) (node (lf 4093878293) (lf 97322144410151951708749891) (lf 141303419347177) (lf 4093878293)) (node (lf 100616656707747) (lf 14027432133) (lf 3490073) (lf 100616656707747)) (node (lf 8781505959783715651750) (lf 6241869901) (lf 3195245) (lf 8781505959783715651750))) (node (node (lf 99516339658901) (lf 846779546229620890) (lf 1941613) (lf 139654083887216)) (node (lf 10805829787) (lf 14295867589) (lf 140754200363192) (lf 10805829787)) (node (lf 58827831877675) (lf 16040714443) (lf 3244337) (lf 58827831877675)) (node (lf 3691405347) (lf 140202699612319) (lf 3408249) (lf 3691405347)))) (node (node (node (lf 1597603) (lf 846777897163571348) (lf 7315431461) (lf 131951596797976)) (node (lf 18143619768341) (lf 4228309023) (lf 69826438291535) (lf 18143619768341)) (node (lf 11476967587) (lf 14027366537) (lf 3195139) (lf 11476967587)) (node (lf 11879686315) (lf 14765695124) (lf 3178821) (lf 11879686315))) (node (node (lf 1695903) (lf 828762948696850582) (lf 1044962122311188646) (lf 102266795671606)) (node (lf 120407194837147) (lf 1144019321196298414) (lf 140203773452495) (lf 120407194837147)) (node (lf 94569275629730) (lf 120410416439491) (lf 3326221) (lf 94569275629730)) (node (lf 4228243495) (lf 12765570287405265141786) (lf 3391845) (lf 4228243495))) (node (node (lf 29138736029715) (lf 11584834534455804051498) (lf 61030076801067) (lf 1736788)) (node (lf 14832345243) (lf 13624729795) (lf 9445818464107209818288) (lf 14832345243)) (node (lf 100617059360931) (lf 8707854109071898132676) (lf 3227943) (lf 100617059360931)) (node (lf 3288703017) (lf 121510666272924) (lf 3408241) (lf 3288703017))) (node (node (lf 810733705035423890) (lf 4094124077) (lf 7315742765) (lf 810733705035423890)) (node (lf 12819095707) (lf 1630403) (lf 210015244632126) (lf 12819095707)) (node (lf 102816082665643) (lf 8781650092566125297862) (lf 3424565) (lf 102816082665643)) (node (lf 12550840499) (lf 6376005665) (lf 3506553) (lf 12550840499)))) (node (node (node (lf 11342651529) (lf 1499191) (lf 195720318058532) (lf 102265856147496)) (node (lf 101715094446217) (lf 69823216705591) (lf 132507192090831) (lf 101715094446217)) (node (lf 15235080355) (lf 127557309087880) (lf 3326211) (lf 15235080355)) (node (lf 11879686309) (lf 1818822) (lf 3227975) (lf 11879686309))) (node (node (lf 1812111379) (lf 101717107974297) (lf 16175145191) (lf 131953610063926)) (node (lf 120409073901723) (lf 4228358193) (lf 9372026984762097385646) (lf 120409073901723)) (node (lf 1368103) (lf 1053955576194228418) (lf 3293455) (lf 1368103)) (node (lf 11879702695) (lf 122610245001371) (lf 3359079) (lf 11879702695))) (node (node (lf 46732801187861) (lf 105016045559963) (lf 131407546245323) (lf 131956831289446)) (node (lf 12684861589) (lf 1613893) (lf 203416228479026) (lf 12684861589)) (node (lf 819750800968704162) (lf 6375989319) (lf 3424553) (lf 819750800968704162)) (node (lf 132503030849709) (lf 8523604059) (lf 3539313) (lf 132503030849709))) (node (node (lf 1237015) (lf 4094074909) (lf 132507057873101) (lf 1237015)) (node (lf 14966841503) (lf 1892551) (lf 141304358756543) (lf 14966841503)) (node (lf 129205167038635) (lf 16174948559) (lf 3408183) (lf 129205167038635)) (node (lf 12282388643) (lf 876643) (lf 3416479) (lf 12282388643)))) (node (node (node (lf 630829) (lf 105015777091751) (lf 13208364209366475784230) (lf 100067638165556)) (node (lf 828750302635278472) (lf 105015911309487) (lf 132507192058031) (lf 828750302635278472)) (node (lf 29139809902627) (lf 58829979623499) (lf 3482023) (lf 29139809902627)) (node (lf 15906349229) (lf 14899789974) (lf 3391829) (lf 15906349229))) (node (node (lf 3422773267) (lf 136901614297241) (lf 15638257833) (lf 126456320278586)) (node (lf 981886983952629915) (lf 175925887369248) (lf 1657386792661942320) (lf 981886983952629915)) (node (lf 56628003266595) (lf 14027432139) (lf 3227925) (lf 56628003266595)) (node (lf 16040452267) (lf 120960977551514) (lf 3506535) (lf 16040452267))) (node (node (lf 117108257235091) (lf 105015911211163) (lf 1071986469458690218) (lf 136355146301546)) (node (lf 2080595991) (lf 1459212463857246274) (lf 141303956185273) (lf 2080595991)) (node (lf 1384489) (lf 14966989007) (lf 3195179) (lf 1384489)) (node (lf 3959857203) (lf 14967070927) (lf 3473779) (lf 3959857203))) (node (node (lf 100615985504407) (lf 103916332482716) (lf 62129856929895) (lf 100615985504407)) (node (lf 10805821596) (lf 15503843527) (lf 140754602934462) (lf 10805821596)) (node (lf 129205167022243) (lf 5704933395) (lf 3277117) (lf 129205167022243)) (node (lf 6863008549520194945170) (lf 6913024067) (lf 3441023) (lf 6863008549520194945170))))) (node (node (node (node (lf 141841429446674) (lf 1387141674136010772) (lf 15772442819) (lf 116558433779736)) (node (lf 12282224791) (lf 4228341791) (lf 69826438324327) (lf 12282224791)) (node (lf 3422871587) (lf 14027382921) (lf 17249009904) (lf 3422871587)) (node (lf 4094009387) (lf 12544200348022960848916) (lf 3473729) (lf 4094009387))) (node (node (lf 13691617436) (lf 105015642742935) (lf 131407143297191) (lf 131953475846196)) (node (lf 50031738707987) (lf 140200551833775) (lf 131407411994799) (lf 50031738707987)) (node (lf 3557138469) (lf 120410416455883) (lf 3195149) (lf 3557138469)) (node (lf 3154468903) (lf 12765570287955625001034) (lf 3375457) (lf 3154468903))) (node (node (lf 12013756563) (lf 833265998702641304) (lf 1117024664621465768) (lf 128657088397396)) (node (lf 10805813403) (lf 13356277955) (lf 141303419347153) (lf 10805813403)) (node (lf 100617059377319) (lf 14832771277) (lf 3195163) (lf 100617059377319)) (node (lf 1450033) (lf 6241869853) (lf 3342701) (lf 1450033))) (node (node (lf 117108525703317) (lf 855786745484361882) (lf 7584194667) (lf 2031736)) (node (lf 10805829783) (lf 116561924366530) (lf 2089087) (lf 10805829783)) (node (lf 58827831861283) (lf 14966972615) (lf 3195187) (lf 58827831861283)) (node (lf 3691405331) (lf 17114587343) (lf 3424633) (lf 3691405331)))) (node (node (node (lf 13020446866) (lf 828761849185206420) (lf 195720318304324) (lf 136349643374616)) (node (lf 1677910037) (lf 8523341879) (lf 69826438291503) (lf 1677910037)) (node (lf 15235063971) (lf 127557309087940) (lf 3219847) (lf 15235063971)) (node (lf 11611234469) (lf 14295793812) (lf 3227973) (lf 11611234469))) (node (node (lf 1695919) (lf 855785096552431766) (lf 1071984270166769830) (lf 116560447045686)) (node (lf 102814874558611) (lf 1144019321196298398) (lf 140203773452463) (lf 102814874558611)) (node (lf 98967322140834) (lf 129207314800843) (lf 3162383) (lf 98967322140834)) (node (lf 7449468967) (lf 122610379350219) (lf 3424613) (lf 7449468967))) (node (node (lf 46732801122323) (lf 11584834534455804051482) (lf 13355938164705535475786) (lf 139652204838996)) (node (lf 10805813397) (lf 15235342531) (lf 9445818464106941382832) (lf 10805813397)) (node (lf 127005338427555) (lf 5436465223) (lf 3309863) (lf 127005338427555)) (node (lf 7583703085) (lf 121510263619740) (lf 3441009) (lf 7583703085))) (node (node (lf 954848893111279762) (lf 33539064504365) (lf 7584194637) (lf 954848893111279762)) (node (lf 14966579355) (lf 15503777987) (lf 210015244501054) (lf 14966579355)) (node (lf 129204361732267) (lf 1712209) (lf 3473717) (lf 129204361732267)) (node (lf 12148170915) (lf 1585318752055590944) (lf 3539321) (lf 12148170915)))) (node (node (node (lf 11275534473) (lf 1396149973036711974) (lf 1892455) (lf 116559507521576)) (node (lf 720660063086346376) (lf 69823216705567) (lf 132507192090799) (lf 720660063086346376)) (node (lf 15235113123) (lf 127557309071496) (lf 3350935) (lf 15235113123)) (node (lf 12685025453) (lf 1818774) (lf 3195211) (lf 12685025453))) (node (node (lf 5570207763) (lf 136901614297269) (lf 132506789404841) (lf 1490998)) (node (lf 120409073868947) (lf 175926021685296) (lf 1974385) (lf 120409073868947)) (node (lf 56627600613411) (lf 5167996997) (lf 3326223) (lf 56627600613411)) (node (lf 12819243183) (lf 122060556427466) (lf 3408231) (lf 12819243183))) (node (node (lf 10182981046451145187346) (lf 103916399648923) (lf 130307900334251) (lf 1884262)) (node (lf 14832345237) (lf 5167947843) (lf 1859763) (lf 14832345237)) (node (lf 1035923583082487970) (lf 7449731143) (lf 3457321) (lf 1035923583082487970)) (node (lf 132503030849705) (lf 6376087583) (lf 3359091) (lf 132503030849705))) (node (node (lf 30238650343447) (lf 11658617006051033448476) (lf 132507057873069) (lf 30238650343447)) (node (lf 270367) (lf 13893165251) (lf 140203773386943) (lf 270367)) (node (lf 102816082649251) (lf 16174948557) (lf 3424567) (lf 102816082649251)) (node (lf 12282388627) (lf 811075) (lf 3359103) (lf 12282388627)))) (node (node (node (lf 147339658756124) (lf 105015777091735) (lf 1612345298024710182) (lf 102266661453876)) (node (lf 828750302635262088) (lf 105015911309471) (lf 140203907735759) (lf 828750302635262088)) (node (lf 3557072931) (lf 58829979639883) (lf 3547567) (lf 3557072931)) (node (lf 8707709976289488486564) (lf 991317) (lf 3391835) (lf 8707709976289488486564))) (node (node (lf 10134659219) (lf 101716973658265) (lf 16712081641) (lf 128655343566906)) (node (lf 1286173) (lf 4765294659) (lf 1657386792527724592) (lf 1286173)) (node (lf 56628540137507) (lf 13758980293) (lf 3277077) (lf 56628540137507)) (node (lf 12819226791) (lf 122060489179290) (lf 3539303) (lf 12819226791))) (node (node (lf 99516339626131) (lf 855787295844221098) (lf 1071986469458493610) (lf 1917034)) (node (lf 6375596059) (lf 13758931139) (lf 17181909224) (lf 6375596059)) (node (lf 1333091880732508196) (lf 16040730831) (lf 3244331) (lf 1333091880732508196)) (node (lf 3557187619) (lf 17114587355) (lf 3506547) (lf 3557187619))) (node (node (lf 10671562903) (lf 103915929829532) (lf 69826572574827) (lf 10671562903)) (node (lf 10805821592) (lf 14027382981) (lf 140203706269886) (lf 10805821592)) (node (lf 837765199746654370) (lf 6107586627) (lf 3350935) (lf 837765199746654370)) (node (lf 1482805) (lf 7181459523) (lf 3473791) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe62335c069071d 0xb2422d466d8102 0x14c4014466f8596 0x14342f985308ce3) (w 0x504339c0070052 0xbd41ca4675827e 0x19e614a84ec8cef 0x19ee19783e3076d)) (q (w 0x178c33ec5f90ae5 0x14242f885248cff 0x1182340c007003e 0x1a341c4070662) (w 0x143c29345098a12 0x1a162988527803e 0x118c0ce8343004d 0x100426c468788ba))) (q (q (w 0x1a2e09d82168d13 0x103c2d8c51d0b61 0x2dc1dc468d8bd6 0xa941f484fe8d1f) (w 0x16ee2e985ba8d23 0x17d42f246938af2 0xee234bc5ad0d2b 0x17e42a8469984ae)) (q (w 0x1a760af869b8b6a 0x13e234fc3f508a5 0x70c01846a18a02 0x1a9624884628d47) (w 0x1a9e1fa846708a1 0x1a8a354c17d08c5 0x6840b446ab86d2 0xae404682188d5b)))) (q (q (q (w 0x15a42c085770406 0x17dc2fe85210a36 0xfdc003408d83b6 0x10421fbc50f0a1a) (w 0x17e42da450f87e6 0x81420f85690d5f 0xe62358c1db0276 0x1a542b546b385ea)) (q (w 0x16562f085948d2b 0xe6235ac5e90bf9 0x17842a646b785d2 0x1ae61f984128a9b) (w 0xe7235dc5190b5a 0x17e42fb46bd87be 0x1b0627685e30d7f 0x1672361c24109c5))) (q (q (w 0x15ac102459d8bea 0x15c2362c5e50bea 0xcc41df45718a3e 0x1b261f0839c8d8f) (w 0x1b2e1ee832f077d 0x12ea28ec51d0aad 0x155e2fb85210b96 0x15a429085f709dd)) (q (w 0x151e2f985468d9b 0x14c601480ab0a62 0x1b3e277835909d9 0x136a368c4450d85) (w 0x136a369c51b0bce 0x1b562fb85210bc6 0x146c2f346d789de 0x15cc2fc85808bcf))))) (q (q (q (q (w 0x1b6621f84de8ae7 0x1b0236dc6b509d9 0x1512360c4db0902 0x17d42d645458b52) (w 0x1b7e36a84ea8dbb 0x136a370c5f50ad5 0x1b842c146c58d8a 0x1b9611b84e08dc7)) (q (w 0x169a373c1bf0061 0xbd421445a78d7e 0xf9c25684f88dd3 0xfcc240841a8dd7) (w 0x1bbe1f9841e8ddb 0x1204378c3f30831 0x1bd622284e28de7 0x1afc2d546f78476))) (q (q (w 0x15562f485548df3 0x156237dc48d09d5 0x2dc13345598a3e 0x1bfe05b83be8dfb) (w 0x145e01485170a6d 0x138a29bc4410a09 0x90c27047018486 0x1c1614784ee8e07)) (q (w 0x10a2383c5f50aa5 0x179426d47098802 0xa3c276470b8a32 0x1c3e09a84308e1b) (w 0x10a2385c70b0ad5 0xbc41cd47118936 0x1c562f584da8e27 0x15aa38bc4350855)))) (q (q (q (w 0xbcc214456b8e0e 0x1c661a482e68e0f 0x10a4216849d02a9 0x1c4238dc00d05f6) (w 0x114044471185fa 0xb2419f82e6808b 0xc8418e86808e3b 0xe9c05180a7063b)) (q (w 0x5960b281670752 0x7a0b3c50b0a11 0x10f421445098a4a 0x77413582008a17) (w 0x1a0613582b88a4b 0xaea38fc0510405 0x1c3207bc0f7051a 0xce4191428d890e))) (q (q (w 0x862386c45308a2 0x1a14014472183b6 0x1c8e07d82bc8d0b 0x103a286c5f30a19) (w 0x1c9e1fa872588ce 0x1ca610b86db0aed 0x106a395c2830431 0x7ac105472d890e)) (q (w 0x78c10c472f846e 0x1cce24384188e63 0xae428fc51f0b11 0x102c26c45898c02) (w 0x1cde19a83be8e6b 0x104239cc335076d 0x16b4208473b87ea 0x10c228cc5e50a32)))))) (q (q (q (q (q (w 0x11fc27545ad82a2 0x1cfe0e884ba8e7b 0xc423a0c11709b1 0x2c205474385d2) (w 0x175c26a47458012 0x9ac12745218a42 0xfcc09f841a8baf 0x1d26040809c8e8f)) (q (w 0x116a1c3c04b070d 0x17a42dc474b8802 0x15de2f485768e9b 0x4ec20d474f8bfa) (w 0xbd421c83148ea3 0x1d56232840e8ea7 0x16e428d85fd09d5 0x1d5e092850e8a37))) (q (q (w 0xe3a3acc74509b1 0x18c108475b85aa 0x1d6e025875a8ebb 0x1aa23afc1db0401) (w 0xfec20c46a98812 0x494100476188fa 0x1d960f682608ec7 0x17dc2e5c5f90b95)) (q (w 0x2c05b87368bef 0x1da6025838e8ecf 0x1cea299c5330051 0x174c2e8476b88ce) (w 0x1db621c84de8ba3 0x135427586b50bb5 0x1dbe03a83968d6b 0xba41ca47718432)))) (q (q (q (w 0x1dd60fe84d88ee7 0x99a3bbc0470171 0x10c39b477988b2 0x7ac26c47378016) (w 0x116622c83be8ef7 0x1ac23bec2ab09fd 0x17a42d746b1824a 0x1dfe0f984d88b5f)) (q (w 0x8023c0c1d1097d 0x141c27c478383ba 0x1e1e16483348f0b 0x194a297c5f10a5d) (w 0x13f23c4c3f307ea 0x18b23c5c2a907d2 0xe5a3c6c1dd03b6 0xa8c27d478f81e2))) (q (q (w 0x176426a47918942 0x1e4e28084de8bb3 0x78c3cac283042d 0x1b6628086d88f2f) (w 0x83c10580d500dd 0x3f407483968f33 0xc241cc479b819e 0x2043cd809d0f3b)) (q (w 0x1a54100479b847a 0x16e636d85b88f3f 0xab6157802b0559 0x3c4157c0f5072d) (w 0x1e860a882308db7 0x1e8e0f18295049d 0x99c12f80cb0d0d 0x1e9e1f9841a8f4b))))) (q (q (q (q (w 0x13923d4c3a30c0d 0x172c2da44e5888a 0xba41b783108b6b 0xf7c27f45cb85aa) (w 0x1eb617683948f57 0x13ac3d7c3d10729 0xe623d9c2e90f63 0x5f412f47b585da)) (q (w 0x1ee624384ea8f6f 0x63c12f47bb87aa 0x1c2617a87088f7b 0x1a2c7c5e10b1d) (w 0x1ecc379450d8a1a 0x1efe1ed84ee8f67 0x6c60d881af042d 0x9a297c52f0051))) (q (q (w 0x17023e0c47508ee 0x17a42b645c18bea 0x170e2e985c28adb 0x138a1b6c32f06d9) (w 0x129422d45d38876 0x13b23e1c32f0802 0xbf421845f78bee 0x1f1e012827e8f8b)) (q (w 0xae23e4c0d9079e 0xcfc3c347cb81f6 0x60e0c186ac8f0f 0x1e82352c4010d49) (w 0x91427246ad83ea 0x11e023875889cb 0x1a288c511000d 0x145400345138a26)))) (q (q (q (w 0x1456295801e800f 0x7a294c529003d 0x14d4014401f8a5a 0x4262a581088053) (w 0xb120f4c56703d1 0x177426a42c58b16 0x14b62ed84d48a57 0x168a26ac5df09a9)) (q (w 0x16a416245358b52 0x4262fc8108858b 0x167a2a5c5f50af5 0x17d42ec45678bea) (w 0x14b62f4852c8af7 0x14ea2adc5f10ab5 0x17cc2ae453b8be6 0x162e2f985968abb))) (q (q (w 0x7a22cbc5f30b89 0x178429e41e98be6 0x150e2f085428a7b 0x144a288c5e10a21) (w 0x172428a45138b92 0xa62d280288a2b 0x7a003c57f000d 0x100c38d401f8afe)) (q (w 0x85c2b982b68aff 0x167e0f182830276 0x64e22d819308c5 0x138a2d1c1dd0ec5) (w 0x66409645a58872 0x11e22d4c20f041a 0xb24171845b0326 0x1716042822a85c7))))))) (q (q (q (q (q (q (w 0x17261c780d70715 0x17662e483cd0715 0x82a2edc0b90779 0x17760f784d9021e) (w 0x13622efc2e10621 0x7bc26c45e1880e 0x13ba2f8c4090bd3 0xfd420745f3852a)) (q (w 0x17e6382862c8beb 0x13ba316c47d089d 0x1cb22fcc5f90512 0x3ec1f7471b87f6) (w 0x118c0c9817e87df 0x10c2396c02f06c6 0x70408c4759829e 0xdc43424763837a))) (q (q (w 0x5f43d2437186e6 0x3c16783988f43 0xd741b38314859f 0x1f361f480308f4b) (w 0x5bc22f47cf87ce 0x1f4e0f182168fa3 0x19c22d1c26b0b45 0x1b342d145478a8e)) (q (w 0x150c29946cd8512 0x167e0e8859e8a87 0x1f5602b85130a7d 0x1ad61fd84870d69) (w 0x15223ebc2950431 0x36c05580570a7a 0x1f2c15c80c1006a 0xada06dc203049e)))) (q (q (q (w 0x29433947d983a2 0x1c6a052c38106fe 0x74439146738276 0x48609082008fb7) (w 0x204115426f84de 0xdac07983ea8fbb 0x1f7e33b86b30dd2 0x15ea3f0c4870dbd)) (q (w 0xffe1ff87e386fe 0x168a3f2c081072d 0x1f9e26d85e50dc2 0x1b84209875b0409) (w 0x11f439f475b8dba 0x1fae092875a8fd3 0x171a3f6c0810d65 0x1b5a2e3c473003e))) (q (q (w 0xe0428847ef8512 0x1dbe1e8876e8fe3 0x19e2137c1dd04dd 0x124421447f388fe) (w 0x1fde1b187868feb 0x72402b853d0a65 0x1f2c15c80350182 0x306101824f056e)) (q (w 0x36a0d5c1ab0a61 0x15b40ee828904d6 0x147c2fd854b0bfa 0x49420a40db8c02) (w 0x4943858782882b 0xa2413580c08a63 0x11ac22840c183ba 0xdcc25c453d87ea))))) (q (q (q (q (w 0x6842a3437388de 0x80c15b80350156 0xa24135824f049a 0x152c2fe856d03ba) (w 0xd6300851f0bf6 0x9c402ac0550405 0x5cc22e40ab83ba 0x1b8c10141738812)) (q (w 0x151e02987cb0343 0x8640d8854300f1 0x1c2e17486f08a87 0x151a3fcc2830c71) (w 0x1dbc277454784d6 0x1fee2ba85fb0432 0xe5c3fd80810c6d 0x1b8435f84ef07a2))) (q (q (w 0x4440bf45698ad2 0x1ffe1d086108ffb 0x1ba21fbc3f907ed 0x16ec2954801886a) (w 0x1136226816a9007 0x6aa402c3d10fc9 0x34c04f404d809a 0x1f5e0f187d681a7)) (q (w 0x1c7a2a3c1dd0a8d 0x6aa38fc1dd04e2 0x93c126804f01be 0x1f4a027c1dd0406) (w 0x37e09d84db0cfe 0x1f2c127854b0b05 0x1b20d5c1dd04d6 0x8a233fc0c90082)))) (q (q (q (w 0x3bc1de4807829a 0x202e05183a89013 0x7d4406c40909b1 0x204613587ca901f) (w 0xf1c40548138512 0x2056174866c9017 0xeda40bc1f709b1 0x19fc1dc48099012)) (q (w 0x1341264819871a 0x15b42a5871f0406 0x204c0d585850b06 0x13b41d281dd04d6) (w 0x13627783db0d9e 0x19f42a585810181 0x18dc10c87fb0ad2 0x1d402686110fca))) (q (q (w 0x1b3c1e883db072e 0x36c1c181dd09de 0x1361c183a50512 0x156c0b383ff02d5) (w 0x1f62060c0570a72 0x72406040db84d6 0xadc08e80a3014e 0x9bc126824f1026)) (q (w 0x152c28f87830406 0x17f42fd86010ada 0xf54144826b09de 0x7741c1804d0ca2) (w 0x3062c982ea809b 0x13a08ec4390dd1 0xd433c87fb0a96 0x15a440280ab0c6e)))))) (q (q (q (q (q (w 0x1b341ea83db07b2 0xa2413585470c22 0x18640ee804d0c9a 0x13621f84e2806b) (w 0x19a2027c0fb00ad 0x3ec15d40ab806a 0x149c23784be8357 0x18a20e4c67106e2)) (q (w 0x7d440340ab8156 0xf6621984e284df 0x13b2009c5230025 0x16c429544bf88fe) (w 0x15a637c873c8a47 0x4943b545938e4e 0x29c05180568b63 0x40c0c2816a814f))) (q (q (w 0x1a5634a8202830b 0xea2366c03f00d9 0x124421543a986f6 0x1c7e00a83128923) (w 0x1dae10c81ad0435 0x1e0e1aa80e30ce1 0x20162018405001d 0x8a2403c0eb0111)) (q (w 0x10043fa481b846e 0x148e291840e8feb 0x97a40ec33705b9 0x1344100481f8542) (w 0x1b742e648218822 0x4140b448238e7e 0x64413341a7834e 0x1a4106482584c2)))) (q (q (q (w 0x1cee093873a904f 0x3f2414c3630779 0x39e04f809b01ce 0x98a415c1d102bd) (w 0x136a416c0f501de 0x20be09285198a32 0x1172418c28f042d 0x6c4276483382f6)) (q (w 0x30c15b41b18532 0xa5c3df40c38576 0xa661608322852f 0x13ba28ac5150af9) (w 0x38614d821901c2 0x1a9a14dc1550861 0xa0c340457d88fe 0x15613a80548d03))) (q (q (w 0x99a3dfc18104c9 0x118a41ac17b0546 0xd5420c483782f6 0x20ee0bd82669073) (w 0x15ea090c2730241 0xada0f3c1e706fa 0x404100437d8346 0x6b41be483d820e)) (q (w 0x20fe0df815686fb 0x210627f84c109f9 0x13fa421c2270739 0x116a422c4a907c6) (w 0x13b2423c3b706d6 0x21c1184849890e 0x734091815e9097 0x9cc09382068247))))) (q (q (q (q (w 0x213625184fa840f 0x20ce20084a71065 0x213e08f81df0409 0x4b2428c4010861) (w 0x214e10682110482 0x1e7e0ed879f09b5 0x98a42ac33f0665 0x1a1242bc0d9019a)) (q (w 0x3540364685839e 0x216e0ed821690b3 0x1c9a414c8290771 0x144242ec4db0d2e) (w 0x18da0f2c1e703ca 0x3a0f3c6430f2a 0x2223cac1ef03e2 0x217e33b86b301e6))) (q (q (w 0x1fc2430c1ed104d 0x36401347f186fe 0x90c00b48638696 0x7ec00748658482) (w 0x9a434c1f910cf 0x1182435c27904f6 0x20fc115486d82fa 0x119c227483f845a)) (q (w 0x21c6034838c90df 0xb9a439c0b70779 0x147c3ed48758596 0x21e605b826490ef) (w 0x1e6238ac5bb0e29 0xaf243dc20f007e 0xcc41db487d83a2 0x72e0e5868490ff)))) (q (q (q (w 0x1362342c23d09c5 0x1104361488183da 0x22161ea87049107 0x17de23f85f70e7d) (w 0xfcc09d85b90835 0x11c428445b9851e 0x2226085812c910f 0x13ba40dc1eb1035)) (q (w 0xaf21edc3db0526 0x103a0c4c1890316 0x222e2f283f30dba 0x223617a84350fe9) (w 0x123c27681ad0f4d 0x1c5e24c8716835b 0x4061fc81010821 0xe2a1fcc1db0435))) (q (q (w 0x6940e9488f85c2 0x20820d2c2b9057a 0x1cc2410c6dd0dc2 0x5f422e47318506) (w 0x9de28a82769123 0x552086c10d0259 0xa3c42d45158226 0x21ec004883e90b7)) (q (w 0x8b23ccc1eb0f32 0x21ee0f58081046a 0x224e0f982a10451 0x201a44ac2950fa5) (w 0x6e43fe48078086 0x207e0f9881e8ffb 0x2142160c2c11039 0x1024436481d8946)))))))) (q (q (q (q (q (q (q (w 0x1d66202875890db 0x1cb2399c3fb0e65 0xfd4437472d86d6 0xb8e16582e290df) (w 0x792273c4e70155 0x32401341e589a2 0x17160fb85c4912f 0xe5a39dc46d0e75)) (q (w 0x7040184899810e 0x227616a83129137 0xb9a44fc0f10d55 0x22861898315068a) (w 0x13e2451c4ab09f5 0x228a452c3e70952 0x1b8c06d48a3854e 0x4440ab40db8b46))) (q (q (w 0x9fa453c23b04ce 0x5404d48a981aa 0x3fe07e80ff019e 0xe5a401c8030ec1) (w 0xd241e748ab80fe 0x1c741df83b7019a 0xd6c19e8378915b 0x3341a383ce86b7)) (q (w 0x22be1ad83bf076e 0x13e2458c3f3081d 0x2e244fc4fd113e 0x841e748b38086) (w 0xedc06680b8916b 0xd0419a48b7877e 0x187c0f1861c9173 0x22ee07880488c3b)))) (q (q (q (w 0x13e245ec083001d 0xbc41ca48bf893e 0x22ce07588b29183 0x8c2461c4af09fd) (w 0xb3419948c5810a 0x6ec0bf48c786c2 0x5fe22d845f0812 0x106c1ab84850391)) (q (w 0x15e42e885bb083e 0xadc06187d304da 0x14a20e4c3f301ee 0x11bc23882bf03ca) (w 0x143c209841f042e 0x154436e86af0cfa 0x193408d815f0aa6 0x190c0f688610416))) (q (q (w 0x30c1f9813b0392 0x184412182b704d2 0x8020e4c1d10356 0x15c410b815f056a) (w 0x16ac2d9867d0ab2 0x4ec1f981250826 0x9b601f808883cb 0x33445942b5872e)) (q (w 0xefc35e83b7056f 0x84a2acc36506af 0x1992109c19d0336 0x66c1084571851e) (w 0x4c60cc81308b57 0x16ce1e583c9004d 0x10ba332c2390e91 0x62c100474985e6))))) (q (q (q (q (w 0xe320c5c1270a1e 0x5c412f405d80ba 0x5e60bc80308fa7 0x1c6a0d5c1d10355) (w 0x230a28dc4870a36 0x8ec00b4861854e 0xcac01348c9847a 0x232e1dc83b70162)) (q (w 0xe72466c2a109fd 0x12bc01848cf8f9e 0x8409648d1895a 0x100c007406f80de) (w 0xa9c44d84fe91a7 0x141c27e48d58062 0xc425687c491af 0xc20a8c151080a))) (q (q (w 0x127401847c585fa 0x129401848d98936 0x2141ce44a5894e 0xdac07a86a291b7) (w 0x23760db84cc8d47 0x237e33b835d0bbd 0x238635980851009 0x212a471c2fb0861)) (q (w 0x238c007484b8552 0x2314468880511c7 0x21c468484b9096 0x239e17d800e91cb) (w 0x23a6154807d045d 0x233a3a4c4ad0e91 0x1b217bc03105ee 0x3a036c38f0b92)))) (q (q (q (w 0x1aac1cd45c983ea 0x13f427c82a911ca 0xbdc1138430919f 0x5443e2800f0806) (w 0x54615382a909e6 0x239435688e70739 0x23120a8c15109fe 0x236c0fb84ff084e)) (q (w 0xa9c15487c4844f 0x233a113c8db044e 0x1f3a0a8c22702a2 0xc2113c151095e) (w 0x89c27d82f7854e 0x89e0a883e707d2 0x7dc01881531189 0x212c1c98758873b))) (q (q (w 0x238a213c1530462 0x54c21384d703ea 0x1f341f483e7073a 0xf9c11384f509e2) (w 0x119c411415182a2 0x7dc2e442278b62 0x13ce3e78676884f 0x13fa05ec0cb0179)) (q (w 0x1e1c1de45c98946 0xfec40147599052 0x122e245841a8f9b 0xe32401c7150f4d) (w 0x3ac133484b8796 0x217432f48c581e2 0x164c324485d8cc6 0x197a467c64f0c8e)))))) (q (q (q (q (q (w 0x164e33186690b26 0x103a46dc3dd076d 0x101426c46f98df2 0xd841da839491cb) (w 0x136246dc82911b6 0x146c32b48eb83f2 0x46228dc6690cbe 0x76c0f248ed82b6)) (q (w 0x195c30c86370c52 0x23be20288ea83cb 0x1832478c3010729 0x183632086270a8e) (w 0x26c04e80cf00e1 0x10c408984d880e3 0x198c393865e8137 0x2e4064838c813b))) (q (q (w 0x1c9e05586428227 0x9a479c0c90171 0xaa417b48f58252 0x3d407683ba85ef) (w 0x8c00485da8777 0x34173871d0776 0x70c0dd845c8bb7 0x1b5e36b866891ef)) (q (w 0x23e6140866707a2 0x23ee07a80310546 0x23f632f84670cc5 0x13bc2fe85af0139) (w 0x23ec21f83d10cd2 0xedc07a80310546 0xa0416a871d10da 0xc22edc5db11b6)))) (q (q (q (w 0x46247dc2a3054a 0x44c3ac48ff82ee 0x44e01585db0012 0x44c480c40911ed) (w 0x240e28284e08227 0x3b41dc4905843e 0x44c018490781ea 0x199a089c8db120e)) (q (w 0xa8c14086d78dae 0xedc1e889070062 0x242608988db0f0e 0x67a2eec4dd0bb9) (w 0x242e17280270252 0x198c27784670df1 0x79422086690cbe 0x2424472890b0f12))) (q (q (w 0x6dc0dd828105aa 0xf4405881f9053a 0x1d6412a8787076e 0x176c48380310546) (w 0xc4480811311b6 0x9f2089c8db120e 0x133212ac023004a 0x168c30c45db868a)) (q (w 0x193237cc6430c52 0xe8430248db873e 0x197c39286629203 0x3c16584d88e4b) (w 0xe6402182231213 0xab438e83bd0602 0x88e38e83b707be 0x88a479c04111e5))))) (q (q (q (q (w 0x136c33342238226 0x96c48445e78bce 0x44c1de8909816e 0x1362111c2230e3a) (w 0x10ec14d425b84b6 0x242e05b800e8537 0xe32486c3dd0061 0x1d64076890f91e6)) (q (w 0x121c32b49118446 0x83a48ac65f1227 0xb24007491783d6 0x44c48487589233) (w 0xbc15549099222 0x25c10f809e9223 0x87e0ee85d6813f 0x1862273c4e70c85))) (q (q (w 0x197c31b86570ce6 0x7c60f8875c8baf 0x19ce1c6803f0731 0x1d76018836310e5) (w 0x24663478919076d 0x246e0e187d102fd 0xdac43a802502fd 0x246c01883b70e5a)) (q (w 0x19ca0bfc71d0776 0x70c337800f0602 0xeee089890902fe 0x2432339c90f0771) (w 0x241c33983bb120e 0x5fe089890902fe 0xeee0e1866f001d 0x19ce21f84390969)))) (q (q (q (w 0x3a396c36b0061 0x247e43f891d8d1e 0x24860bf89090226 0xe34491c26d0731) (w 0xa741dd830100ba 0x241c0bf89090226 0x1d74007405d8446 0x248402e811305c2)) (q (w 0x176111890702fe 0x2e2089c86b0421 0x1c920bfc0cd01da 0x1e1c1df42238dba) (w 0x18621ddc02d01da 0x18dc32b86630b3e 0xf7c478459f8c86 0x248628286e49213))) (q (q (w 0x140c46ec1c311b9 0x3d418589090562 0x242416a859311e2 0x10fc492c8f107a2) (w 0x249c48282ac924f 0x249448483010732 0xf7448d8030855b 0x17447880f5075e)) (q (w 0x37c30c42ad855a 0x190c31b86570cce 0x2416024800e81bf 0x245a492c26b0b3d) (w 0x4640074927846a 0x24ae05586449253 0x1174230832f0969 0x172496c8f702ea))))))) (q (q (q (q (q (q (w 0x7b4089492f8e32 0x24c61ef83948227 0x1a3647e868d09b5 0xdb61f184a906d9) (w 0xf7c49886ab09f1 0x24d648683949267 0x3d41cd4937853e 0x24dc159839b81e2)) (q (w 0xab428188dd1273 0x24ee18583011212 0x24e41e888330b25 0xb5418084470cee) (w 0x164e15689091276 0x136249dc1f9001d 0x3d41dd493d90d2 0x24de14e89368777))) (q (q (w 0xe5249fc85d0ccd 0x70c3e88941875e 0xc0449f85b31272 0x164c22182ad05aa) (w 0x164e02e892f1212 0xefa497c17508c1 0xf8c018425b84b6 0x22b447c89398546)) (q (w 0x1cb247cc2ad0776 0x19bc12e83bf01ea 0xb2c164846111ee 0x19bc17088f88cdf) (w 0x1efa2c9c2ad0b26 0x792396c29d03e6 0x4a439a47bf926e 0x10e43df81ed0226)))) (q (q (q (w 0xb9c1c485b3088a 0x164c15682d50602 0xc23dfc05d0692 0xdb615182a506da) (w 0x19cc1b586ff001d 0x10244a0845f0386 0x10e40ba836d125a 0xc0417385b30616)) (q (w 0xd242c9843f055a 0x96a02ec7bf00ba 0x16dc2eb425b9272 0x1dfc33487890446) (w 0x10fc222843904b6 0xb2c164859305aa 0xab402e866f0776 0x1954243865a80bb))) (q (q (w 0x120423f865284b7 0xe7c323425b84b6 0x37a1b6c65d055b 0x37e32186370506) (w 0x18fa2c9c1250c51 0xa2432145d78512 0x190c14a86368c8f 0x183c1d0864a8ca7)) (q (w 0x175e48985d68c1f 0xef401188b30731 0x192e38c82e70e3a 0x178c35f85d709d5) (w 0x175e33386d709b6 0x195621a83d10cd2 0x1b5a32dc8f11212 0x3bc479466f8ca6))))) (q (q (q (q (w 0x1b5e14a862e8ce7 0x18da30ec78d0c39 0x5cc00746ff8506 0xedc33983bc8f1b) (w 0x1efe204800e8ce7 0x23e61cc84d9010a 0x23e2489c78d004d 0x196c180892d884e)) (q (w 0x244a32dc43501be 0x196a489c0ad0166 0x5e422e465b8886 0xfc00749378812) (w 0x1e1a49cc399007f 0x7bc472493f86ca 0xf44042866e83df 0x7bc1ca8399001e))) (q (q (w 0x24243938669088e 0x1ec20f7c65b0602 0x1e2412d82230bf6 0x24243348301087a) (w 0x7be32d82d503de 0x1842111c0fd012d 0x814314425b8746 0x46c26d85e50dc2)) (q (w 0x187400789370ec6 0x7d4491465b91f2 0x12c018800f0cb6 0x19be20489388cb7) (w 0x19c03580610cb5 0x19a2033c66f004e 0x117432dc47b0dbe 0x19c33783d102de)))) (q (q (q (w 0x1f42033c3dd0062 0xe342d983af0cb6 0x192c17283d100ce 0x19e1ee80310602) (w 0x5be31e85f30c61 0x120431a85f30c81 0x19c333416f82de 0xf840f788f11212)) (q (w 0x6f4230406791e2 0x1a5426d41ef88b6 0x93c0d4816a8c63 0x1f6c30b416b84a2) (w 0x226c494424f8c0e 0x5e60bc825188ba 0x13aa325c32f108d 0xa2431e416f82de))) (q (q (w 0x19be3fc86448cb7 0x189234ac043001d 0x189a312c63f006a 0x8c201ac641006a) (w 0x1362049c2290126 0x4ec3cb4229884e 0x136408785a88c4f 0x18fe0f58237122e)) (q (w 0xa0c2bb85850391 0x1e1c01688f28393 0x16e2339c6730eb2 0x198c30c86370902) (w 0x1e5e33487638cae 0x141403384450dca 0x111448487271212 0x1ec6033843f00ce)))))) (q (q (q (q (q (w 0x185430f847f044d 0xd60558625006a 0x19e03384390f61 0x12d622d81ef0969) (w 0x197230ac8ff0061 0x1f8432b461f89b6 0x19a41b686258cce 0x21b448483b707a2)) (q (w 0x19c38e8873001e 0x3c0f688e486db 0x19c38e887306da 0x198c3f4865e86db) (w 0x1b742e686190cae 0x1ec63c488fd081e 0x111421c800f10da 0x21cc16a836d087e))) (q (q (w 0xdb638c80670e3a 0x9c12f8171001d 0x18c17281ed10d6 0xdb402e838d00d6) (w 0x1ef4089471980ce 0xd241c485b310d6 0x1740f6836d0e32 0x5f4133436d80ce)) (q (w 0x15c62b886348e33 0x18d6331847f0cd1 0xc22c9c5930c31 0x7e42028615029e) (w 0xd9c1b58430829f 0x1cf423f85568c2b 0x2dc477800e8aaf 0x13623dec0670eb2)))) (q (q (q (w 0x1fe600787e183f6 0x211e3de840100ce 0x5f401880b504cd 0x1f0c419884703f2) (w 0x1ef6033805d0f7a 0xee419f80b1004d 0x21cc00747c3876e 0x1a3247cc7f7108f)) (q (w 0x1a36333878905aa 0x5de12f81771219 0x104a346c7bd0d19 0x179436e87890b26) (w 0xb54221866709b6 0x1a343de836d11ff 0x6643df82508d1b 0x5d405a868f0d32))) (q (q (w 0x94449d825e84a3 0xee4465832f02ea 0x19c02e868f076e 0x3cc02442518d1a) (w 0x1c660fc87188f7b 0x11861de825908c1 0x35400787bd0eb9 0x99c0ba817b004e)) (q (w 0x11841da871910ce 0x1c7449c838c8ebb 0xc061808067108e 0x17418081f90f6d) (w 0x1ede346830180ce 0x1de626b83b50ef1 0xed438c47bd908e 0xcfc3ae43b590da))))) (q (q (q (q (w 0xed43db87bd08c2 0x1a34033805d04a2 0xed43bc87f884a3 0xed4423805d00ce) (w 0x5e219fc05d00ce 0x664197800f0812 0xee44658699016a 0xc0419f868f076e)) (q (w 0x7e40bb417980ce 0x5de3fb8809108e 0x24643e181f90fa5 0x5e4033805d02ee) (w 0xc063bf88ec82ef 0x2164049c09303c9 0xcfe16a8445071a 0x45419f87c705cd))) (q (q (w 0x17447c88e509b2 0x2c4439825106da 0x5e43fb83bd04ae 0x24a12bc06702ee) (w 0xe341808859022a 0x664017871d088a 0x1a643c3825911ca 0xedc1dc89190f86)) (q (w 0x5e40bb82570d1e 0x19c1b6805d05aa 0x7bc018409384a2 0x9a0bbc8090c96) (w 0x5e60b681bd0bb6 0x1332128c7050c65 0x23fa12bc35d06d6 0x24c16482cb02ee)))) (q (q (q (w 0x63412b803084b3 0x9c435825f02da 0x17412c81ed05be 0xb241de88090162) (w 0x145430a42598126 0x95c0c6825f03e6 0x5e40cf42df8062 0x67e16582df03aa)) (q (w 0xc0601881550c29 0x6d4218433f801a 0xcfc1aec49d099a 0x67c01383450efe) (w 0x3409782cb058e 0x65c18584cc825f 0xf74018849d004e 0x2c421b805d025e))) (q (q (w 0x24c1648809077a 0x17409787c704b2 0xb241de88090162 0x4be12c84370126) (w 0x67e00682df0301 0x97c0cf81b302f1 0x76412b41798596 0x9e41a2835d0062)) (q (w 0x4bc0f6817910d6 0xb1c02e8259086e 0x5dc1de80b11012 0x4be04982c90596) (w 0x4ba0a3c1470389 0x1cf42b8412f8a06 0x178c35f84ef04a2 0x5e633383d109b6))))))))) (q (q (q (q (q (q (q (q (w 0x197433085690be9 0x19a43bf8178833f 0xb2c0bb812f0596 0x4be1ef80930592) (w 0x19743308467033d 0x6e40de843082f3 0x5dc32a419f8302 0x24c09782c90596)) (q (w 0x19a41cf8178825f 0x4bc1708179919e 0xb2c0bb83d105aa 0xedc1ef80930592) (w 0x197a097c0930592 0x10fc09741b387ea 0xb5421c87b083b3 0xb2c0bb812f088a))) (q (q (w 0x24e04982c903b2 0x12ca097c7ff0c99 0xf84018417786d6 0x1cfc30c41d987ba) (w 0x7e40b8826684a3 0x5c4433882482e3 0xd2417383b10b66 0x19e049805d00ce)) (q (w 0x24c1d781ef03b1 0x19a0b8c0670596 0x7cc0f2406785c2 0x110c2eb876504c2) (w 0xb541ef8669086a 0x5c41d883d100ba 0xd2403383cf01b2 0xf7c0bc405d8126)))) (q (q (q (w 0x5c41e882d500ba 0x5c621f805d80ce 0x189a01ac0351255 0x12d43d841798d26) (w 0x19c222843910ea 0xb540b883df07ba 0x17404983af0692 0x1bfc321405d91e2)) (q (w 0xc405a83be80cf 0x197c42486568127 0x5c626d85e30d7e 0xc20f7c0251169) (w 0x20942d94257865a 0xcbc24a845a84b3 0x3641a083ce85bf 0x209413083bf0b66))) (q (q (w 0x198a173c0b70d1e 0xe3a185c65f0ec2 0xbb4169433f807e 0xdb62d9839086bb) (w 0xc21d7c1fb10f1 0xa7401843b5816a 0xcd443943f5853e 0x11862d983b888b7)) (q (w 0x19d2035c06b06d9 0x87c39580dd0072 0xbb400740dd83c6 0xc8c34f436d810a) (w 0x15742c582bf034e 0xd543c1841308d6 0x92c148873b105e 0x18a438d87330b26))))) (q (q (q (q (w 0x191c30c8625122a 0x17042dd86570cbe 0x136c2f285eb0dba 0x5c63c483a502e2) (w 0x125620c82e90f5d 0x113c229846d034d 0x15740f480030646 0x92c32340038b16)) (q (w 0xd5416182ea834f 0x740b4853c83d3 0x7a42bd81a70006 0x1e0c299855d0b2a) (w 0xe9407183550b82 0x4ec09c86df03fe 0x17942438803026e 0x21242f585bb0e66))) (q (q (w 0x1e2426d85e30d7e 0x7a4083857a8007 0x14cc2a785950286 0xd5414880e30052) (w 0x1afc3998849051a 0x17942f585e30b76 0x1b7c24384db1006 0x5c43c484870006)) (q (w 0x761a982988007 0x432001c0030cad 0x1d5402e410d831e 0xe8c305413785aa) (w 0x179436e81370cd6 0x5c400182ad0c3e 0x5d401340038f12 0x4e6130825f0162)))) (q (q (q (w 0x9920b4c86b03da 0xd3c20c41718766 0x9d419d85c6834f 0x1b8410081210d72) (w 0x20bc26d85e50dba 0x5c422f41e987e6 0xe520b8c5b302ea 0x5c40cb84cd060a)) (q (w 0x16cc0ba845d09ae 0x232a0b8c3d10a06 0x5c443f868f0f1a 0x236c1e884ed08f6) (w 0x13a424a41718006 0x17ac2dd83f302e2 0xa36335825a82e3 0x17446d81710e4e))) (q (q (w 0xa461d1860482e3 0x5c636a817109b5 0x16cc23088970719 0x236c1e8817108ee) (w 0xf241a641718006 0x11d4195837705ca 0xa640b886568533 0xa420b8c00311b6)) (q (w 0x13bc14081690fde 0x19ac26d85e30d7e 0x81c391805682d3 0x11cc1348019039a) (w 0x7cc19d81e10272 0x18dc41786b903d2 0x165c32186290b26 0x1c1414986710a76)))))) (q (q (q (q (q (w 0x1b8436e83f30892 0x1afc28f84ef0502 0x178c2f7848d091e 0x2ac26d86df0bca) (w 0x4e630c838302d2 0x4da0b4c3a30c11 0xfcc09c84db0d2e 0xa6425b81710cae)) (q (w 0xd72001c00311b6 0x232a09cc4070662 0x7ec17341718b66 0x10240fc87a0839b) (w 0xf840bd803083d3 0x7ec17386cb04ce 0xc3334291816e 0xb9c45d80308007))) (q (q (w 0xcc40c9429383f6 0x125c49b4299880e 0xab620482df0062 0x1f82001c4430005) (w 0x5b412f42c38e8a 0xb7e0ee852082db 0x200a173c1bb04c1 0xba437742eb826a)) (q (w 0xe0018668860b 0x1e5201bc03700ad 0x34410643238f5a 0x1afc3d940cf819e) (w 0x136c2f585e30b76 0x199c32b86630902 0x84c2d940038006 0xe001866881a3)))) (q (q (q (w 0x1b9a0b8c19302e1 0x21ec3ee83dd07c2 0x1ea20c9c1eb0fca 0x16244244213873e) (w 0x1e9c0d184ba869b 0x68e2dd85d1090a 0x13e21a7c07b001d 0x84035435587be)) (q (w 0x2dc22c83ae80d7 0xdde020838e86bb 0x3a229c8f30721 0x186222cc2a303d2) (w 0x190c31485a30886 0x121e26d85e50dc2 0x121c262805d0519 0xf7c3c7428d91b6))) (q (q (w 0x123e4208933090f 0x24c41ef889f072d 0xa361468003092b 0x16a410781290b65) (w 0x230401844b58722 0x1a443d582a3099b 0xc260828d09d3 0x9661d88258851b)) (q (w 0xa3600183df0519 0x12521d8c3df091d 0xa363338003051a 0xefa0b8c32f02e1) (w 0x394018448f8682 0xa940e6800e81cb 0x130600a8742892b 0x9f2281c28d0a0d))))) (q (q (q (q (w 0xc20c8c6870322 0x70c24386ab0ab2 0x140c243c4fd09f2 0xfec31640038006) (w 0x148617889308a07 0x1cdc1df83410771 0xac25840438086 0x95419a453d805a)) (q (w 0x153e1d0860284ab 0x2c19680b9077d 0xa9c27f432d805a 0x157601689108ab3) (w 0x6122b4c3650669 0xadc1df41858abe 0x1b5c31d42b7876e 0x20fc203803e8b13))) (q (q (w 0x17c40f5863f09b2 0x10fc0014595846e 0x176e2b986268baf 0x16d639f85b50ea1) (w 0x8420bcc1790ea1 0x16a20cac195032e 0x9542ee45f5807e 0x136426e85f50812)) (q (w 0xadc17882ed113e 0xc1cb83950646 0x248412ac003088a 0x175c3cb80030bae) (w 0x956001844504aa 0xd2c23c43238e4e 0x18a432385468bbb 0x190c32686690c22)))) (q (q (q (w 0x198c24086688beb 0xc22283228c07 0x1374153826e8647 0xbb444f8031001e) (w 0x214043839505e2 0x9be1918003072e 0x18a4191c9250c85 0xc13784450c0b)) (q (w 0x372001c2550bae 0x119c2fb40dd8506 0x19242b8860c84ab 0x15c6042883e84df) (w 0x175e0058569077d 0x175a2fbc60d0c91 0x2ac4804047808e 0x182e00184e28157))) (q (q (w 0x138a306c24509c5 0x1dcc20f461f846e 0x189c09d85790b76 0x8dc12086370c32) (w 0x1842312c3f30c86 0x18a43938547048a 0x193433486470c4a 0x189632b860b0c86)) (q (w 0x189631280030f25 0x8ec2c1887d0c31 0xa0c10186370dc2 0x77407d854700a6) (w 0x8f42cf405384d6 0x9ac0298611048a 0x6aa029c6630c86 0x186430882830bb6))))))) (q (q (q (q (q (q (w 0x8dc12082430c6e 0x198c30580530c52 0x189432186570c9a 0x167e2ae84fe80a7) (w 0x176e30985470c55 0xe52144c2890bed 0x19021b6c39706da 0x4f420d42898512)) (q (w 0xfb415d413d890a 0x19c409e816687db 0x218a09ec5270a12 0xb2442a4509833a) (w 0x7619b801c8bef 0x11622d6c4050b59 0x8d40c944598956 0xd5e1ef83568327))) (q (q (w 0x19ca305c2f111bd 0x101404d46138712 0x15c60fb85708137 0x231a149c0b70525) (w 0x6ec23188f70686 0xfa437384310062 0x100442686eb09f2 0x15c2312c4a306aa)) (q (w 0x21c46a45718012 0x88e00a82228c5b 0x143e23881270a1d 0x185c12786e30b45) (w 0x47c3ea424f84d6 0x3a30bc75f0406 0x602319c33102fa 0xa4c3198335001a)))) (q (q (q (w 0x7bc1e7826501ae 0xee41df83410f92 0x7a2319c02b016a 0x13bc275828108f6) (w 0x8ac45382308c83 0x7bc2ee464783e6 0x192619884628bbb 0x12ac0bd8459080e)) (q (w 0x192e198809288b3 0x125232ac4450c19 0x125601583e50c96 0x20d232ec0b50e32) (w 0x116622c81fb016e 0x1d5a330c745102d 0xa9427e46739046 0x602346c3e50ceb))) (q (q (w 0x19740184693904a 0x21aa34bc459108a 0x6641d746998656 0x18da0ccc10d025a) (w 0x195c33486190b72 0xd7434c83be8b73 0x944331435d816e 0x186423e85b484a3)) (q (w 0x16e234cc65f0c6e 0x8b22dcc669122a 0x19543ff469f8dce 0x1f741ee83f48dab) (w 0x1b5e0f987e5047a 0x1b8e36a87970ffe 0x137a13fc19d04fd 0x4ca375c505088a))))) (q (q (q (q (w 0xa7c01846ff8336 0x1b8e371864c8e3b 0xe5c1668807077d 0x3540394723872a) (w 0x21414e804904c2 0x2282039c0b70dae 0x8c2165c3130596 0xb3e16786d7822a)) (q (w 0x18a433182270c31 0x22e41dc42278cbe 0x1cde403872b877e 0x18f23a1c18104c5) (w 0x196c30486230a8e 0x70c324800e8a8f 0x7d40fb82b10376 0x8be116822f09ae))) (q (q (w 0x15c4176814d001d 0x20411e8399045e 0x8bc2ca80aa845f 0x14c1f081d90dee) (w 0x93c31d40ab8dc6 0x8bc14480ab0c42 0x14c2ca83e103b2 0x165449586e30dee)) (q (w 0x1c2055c6e30dee 0x64c040823d0ae2 0x20411e84e30f3a 0x18fc087806e80e3) (w 0x8dc3cc84d90ae2 0x1bdc038803503d6 0x18ea01ac6e30156 0x162430386211022)))) (q (q (q (w 0x19bc2ed864e80df 0xa3c10c40718c8a 0xe6403a854f0157 0x1bc2a386f305d2) (w 0x15dc3a6851f0c3a 0x1c40b785fd0c02 0xf44368865504de 0x1be01a86e300a6)) (q (w 0xc54189834506f1 0x1bc01a879680e3 0x1c8c1788736806b 0x2032037c395072e) (w 0xa3c1a6416f83f2 0x184431b865f01f6 0x2243da41938cae 0x1834097422f801e))) (q (q (w 0x3a127c0350882 0x1cc0ec405b80b6 0x5bc2f0836d001e 0xcf418b407383e6) (w 0xe4c1db88ad066a 0x45c12f82cf0f92 0xbc4176800f07ea 0x232403982cb0586)) (q (w 0x138c0f9877f046e 0x171a039c035087e 0x1b843ab80550242 0xb6c41885750dba) (w 0x18dc0f281db0276 0x193432b86290c32 0xe5c09c834e80ab 0x125c41b4117915a)))))) (q (q (q (q (q (w 0x4e6203833103b2 0x18e202ac44900a9 0x196430d862b0d62 0xfc4174804b00aa) (w 0x1ec26c83990092 0x4e400781fb016e 0x91c25b816f022e 0x10fc2718073049e)) (q (w 0xb9c1324055806a 0x93c02a85b8822f 0x82408b405580e6 0xf841c980310092) (w 0x5bc00780b706ba 0x16e409cc1ed09b2 0x136416582f105da 0x1cc02a81ed10ca))) (q (q (w 0xd421f824f09c6 0x1c9c220860c80ab 0xb443ba40738bea 0xd2127c00b001a) (w 0x18da02ac05500e6 0x1ce32186190c4e 0x9be21f8701025d 0x19a4039874f0bf1)) (q (w 0xd413780548513 0x8f434f87dc806b 0x4ec28d40558102 0x9be32b86190c6e) (w 0xac6011802108f1 0x14f2165c02d0c65 0xb434882a50cba 0xb461d884de859f)))) (q (q (q (w 0x224c00b84dd062d 0x198a173c0550dee 0x1954189c6570d32 0x23f43c482e70112) (w 0x226c00781f9115a 0xa8c22c87ab039a 0x140445782cf0062 0xe5c17882ed113e)) (q (w 0xd41ef80531262 0xac016864a806b 0x73438c800e80a7 0x1bf2167c053016a) (w 0x19cc30c42e783f6 0xd1632b86630c52 0x180c0ed813b0e51 0x19a431b86290c32))) (q (q (w 0x95432f434d8cae 0x95633486630c32 0xc3a1aec3fb08a1 0xd8421443b186c2) (w 0x226c214444186ca 0x12cc14d4451885a 0x1014201891c8537 0x7042594497806a)) (q (w 0xc228dc42d0852 0x137a2a3c2cf1066 0x239c1ca454f8a0a 0x1a3c40284d903f2) (w 0x162617e83948ae3 0xd041e7819f10ad 0x7bc00788e705a6 0x15c42ee854711d6))))) (q (q (q (q (w 0xd40e68805115a 0xd20cfc0350b12 0x1f241314571900a 0x226c0c080b51102) (w 0x10cc2168429093a 0x1b1a131c1ef006a 0x151c3e0800f0162 0xb34007442d839a)) (q (w 0xedc1dc80b508a2 0xd2c1a384ca8a8f 0x2c421583cf036a 0xb3404983bf093a) (w 0x10b4007854704c6 0x23bc0e680350866 0x10cc0e688050e22 0x10c2058c035033e))) (q (q (w 0x70c259419f837e 0x7ec08b8292836b 0xcc41e7800f01ae 0xee41df87c90682) (w 0x1aac21541cd9102 0x732131c4510dce 0xb3443441cd816a 0x2d444082cb077e)) (q (w 0xd413181cd0a36 0xa4c00741cd8162 0x17741e788f701ae 0xefc1dc83410662) (w 0x177434140d78162 0x2dc12e800f10fe 0xa6a06bc0b101ae 0xcd439682cd033e)))) (q (q (q (w 0xee41a081ef0f92 0x73406b81b5077e 0x67e01a88810162 0x2d405b86e711c5) (w 0x35c05881b5033e 0x220431940d7806a 0x53c37f8832833f 0xd4440819f0062)) (q (w 0x153c21d80d703f2 0x7bc39c41cd806a 0x67c0a78133004a 0x7e400680351102) (w 0x153c21d80d7039a 0x123c3b340d7806a 0x15c424b80b70267 0x35e01a80d70802))) (q (q (w 0x53e1b283610b59 0x35e06b85890069 0x736217821d09c5 0xf3c0c080d9075d) (w 0x1b22149c1ef04bb 0xefc0fd800f059a 0x98c07880b5033e 0x35c05880350866)) (q (w 0xefc17c890a81e3 0x3c424d84410852 0x3c601a80d70866 0xee214dc0230f8d) (w 0x67c13142cb8f92 0x10cc07881f90162 0x10cc388803501ae 0x1a3a058c03501ae)))))))) (q (q (q (q (q (q (q (w 0x97206bc0b70266 0xefc0f7802f064e 0x201405b868f01ae 0xd405884050802) (w 0x18dc14782548163 0x1dfc28a40d78cd2 0xdac214843b09b2 0xd4017861506ce)) (q (w 0x1a4c13340f18162 0x67e47384508267 0xd212ac4390a9d 0x1f840cf825d8872) (w 0x3c405883e1006a 0xdac21440f191d6 0x216c314419f86ce 0xd2e1478636868f))) (q (q (w 0xac00781fb0265 0x6f4173800e83f7 0x6e4173417782ee 0xc4217800f037b) (w 0x6d4217417782ee 0xaca0bbc1770dce 0x3c05b8133039a 0x2c40bb802f06d6)) (q (w 0x1004202840309ae 0xd417a803501e2 0x6d6159813282ef 0x5da0e6c5770e41) (w 0x116a0bbc0350872 0x138a173c29b0f92 0x1261c980490412 0x12421786e70379)))) (q (q (q (w 0xbc24e811705ce 0x2c440280b7036a 0x1004202840309ae 0x5dc01a843301e2) (w 0xc414e839c8093 0x3c405883dd100a 0x7ea024c049006a 0x100402480b501ea)) (q (w 0x2c40788403080a 0xbe42144049806a 0x230c01840b1895a 0x234c00780b104c6) (w 0x1c1a058c049006a 0xd42028049095a 0x230a058c0b10062 0xc9c14940f18546))) (q (q (w 0x1a3c01883bf065e 0x1240788009016e 0x33c07e4177806a 0x5dc12e80b0819f) (w 0x2c6024803501e2 0x2c20bbc2430b49 0x1d0a058c04907be 0x7b41dc82cb03de)) (q (w 0xa941f2802b0266 0xa942e488ef016a 0xd402480b107ca 0x2c625384628093) (w 0xd540e183df09f9 0xefc127872a836b 0x6f615584f701da 0x6d416884b106a9))))) (q (q (q (q (w 0x13e43558934836b 0xb401783e309fa 0xf7c24341b5836a 0xd5425488fa83df) (w 0x6d60da81ef0d2e 0x7be47e87890625 0x90c335805d09c5 0x21c4034824301a2)) (q (w 0x1864361862880bb 0x15dc2c281ab0d02 0x78c14180fb0432 0x190c33186370c22) (w 0x6d4280839700ea 0x1812068c3df0006 0x9140da850100ba 0x3441ef800309c6))) (q (q (w 0x346016849480bb 0x5c41df84071215 0xc41f184a9065e 0x34622c816f01a2) (w 0xf7c037865503dd 0x6d4280805d01a2 0x190c06d862880bb 0x11ec1a240d18c32)) (q (w 0x203c3d5881b11fa 0xdb437b82f70c5a 0x1741ef83971182 0xc202ec1b50a02) (w 0x2184256842111d2 0x95c0a7800e81b7 0x13fc15488b70062 0x167a06dc86101b6)))) (q (q (q (w 0x63c132414f895a 0x5c60f6811304f2 0x22ca0c7c149085d 0xadc19a872b0046) (w 0x6d63ac838a8047 0x3c1bc82ef061d 0x3a0f7c38b0792 0x19da0f7c1ef05c2)) (q (w 0x17602e81fb87be 0x1e12104c6e10df1 0x1742834219895e 0x95e251824f89f2) (w 0x1caa12ec023072d 0x20bc30c42638166 0x127c1da42938c52 0x7cc46688250942))) (q (q (w 0x8d411542ab8542 0x117c0c684ca8597 0x2b43e08912831b 0x21fc1db83b90656) (w 0xb9e28384fa85a3 0xc3c1888015088d 0xb4e17782d285f3 0x1741c5893f0f09)) (q (w 0xc2188c3df076e 0x141c34640f181e2 0x1743c284ad01e2 0x195c260830a81e3) (w 0x1c543c488fd0526 0xc441e4802f06f2 0x1e12185c3df01e2 0xc4602e83df0962)))))) (q (q (q (q (q (w 0x1e141b4835f05f1 0xc2c02e83df0622 0x1b2078c3df01e2 0x3c607881fb0586) (w 0x3c417cc2d510b9 0xa9405a882481e3 0xc4646087868617 0x3c43334313876e)) (q (w 0xa8c0b640f180ba 0xc2c1ef84cc82db 0xe2c2d9827902da 0x1e120b6c0f103da) (w 0x1741db833506ca 0x3a13cc2e505c2 0x5c408980b70252 0x9e42d98389016f))) (q (q (w 0xf7c0b682e105ca 0x5fc46b40f181e2 0xe2c1ef80f100ba 0x25406d412986ee) (w 0xe3c2ef806d03de 0x100c17784d903fa 0xe2c1e5800f065a 0x4a41df835b01e2)) (q (w 0xd8404d409587be 0x26e00683350ad2 0x26c04a85d70f09 0xefc02e838b0792) (w 0xe5a04ac3df0252 0x26e07883df056e 0x36e1b082cd0e55 0x26c1ad83b3061e)))) (q (q (q (w 0x3c41ef80950006 0x17433382f90716 0x2e406d83948007 0x93c29e8047116e) (w 0x3c4001806b07be 0x1ae0fd838b0792 0x8c11880ed0061 0x12b420184230e56)) (q (w 0x25602e87850432 0x3a04dc14f0061 0x26c05988050bd2 0x53c3c3409b877e) (w 0x17410c82e10136 0x7ac04a84d88137 0x11c45b40958136 0xb94127893f0a7a))) (q (q (w 0x3c41ef806b012a 0x1bc432b40038006 0x1ae2f585bb008f 0x16aa04ac11b0225) (w 0x95c001409b8a12 0x11ec03584da8007 0x199c1ca878505d2 0xe02e83df0006)) (q (w 0x51a035c88b09b5 0x92404c40b383ae 0x8242f240f18446 0x7d4118411389b6) (w 0xa32094c2a7029a 0xa8c2294147886a 0x128401583b909fe 0x13fa0a6c3df0006))))) (q (q (q (q (w 0xc1ef84a10546 0x5b60898666829f 0x5b438f80890d79 0xf2c05c80db0ab2) (w 0xac1ef814f116e 0xc0a384a1029a 0x3f4078408980ba 0x1cac479806f0173)) (q (w 0x1564044800b0086 0x12840a683cb029e 0xc1ef802f0056 0xdd41d8404380ba) (w 0x3c615284fe8113 0x5361ef80430999 0x13f406d84c3061d 0x2d415280f1077e))) (q (q (w 0x1740018147029a 0xaac03740f187be 0x36e06d83be829b 0x5b438f87ab01da) (w 0x17400181470efa 0x53e078804307be 0xc5c26181bd09f9 0x53c24f816d002a)) (q (w 0xf7c02e8003028e 0xf7c3f280f10086 0x53e1ef806e81e3 0x13320b8c14b0e91) (w 0x53c02183df0552 0x2264018417f81e2 0x5fc27f81bd893e 0x10c1ef8003029e)))) (q (q (q (w 0x98c018404381e2 0xf7c189804281e3 0x75e1ef84e882ff 0x24fc250849f0125) (w 0x10c1ef800303ae 0x157401180b88127 0x27c00a816c8173 0x13fc1dd80fd0172)) (q (w 0x184c17083df00ba 0x10c0bf83cb0126 0x13fc1dd84cc813f 0xf7c04f814f0ab2) (w 0x5404b409f8086 0x109c0a282308173 0xeec00780b9029e 0x394018816d01e2))) (q (q (w 0x128424f83bf056e 0x24c309809f127e 0xb841ef800300ba 0xc441c540438086) (w 0xa049c3df076e 0x24c2d983df029a 0x53a04fc0430cd6 0x22da05cc0430cd6)) (q (w 0x87425a40898112 0x1984031874902e2 0x13fc15480310112 0x2260f580030ab2) (w 0x2e404484a10379 0xf7c02e8003028e 0x132a044c09f0086 0x25c04d81d5061a))))))) (q (q (q (q (q (q (w 0xf2c07e87770062 0x8c39583890b66 0xeec27f409f85c2 0x1740018147013e) (w 0x2241708389016e 0x10c04985b30792 0xe2405b859f07be 0x16cc1e4808905c2)) (q (w 0x27e1ef80430126 0x39404b830306ad 0x128424f83bf056e 0x2dc001809f127e) (w 0xf2404482e10712 0xf7c02180930b66 0xc204fc3df00de 0x13fc26583bb06ea))) (q (q (w 0x1b5a05cc0030ab2 0x127c20582b705ee 0x65405c8499127e 0x27c0f5877b0136) (w 0x2241708389016e 0x51c04985b30792 0x10c1ef805d0006 0x1164015890e8087)) (q (w 0x2261ef83b90086 0xe541cb82ff067d 0xa640ea82ad0996 0x2241e585b30f82) (w 0x51c02184930056 0x2261ef805d0006 0xc24982d10061 0x10c33d808907be)))) (q (q (q (w 0xdd4197818c8127 0x16cc1e587c10062 0x51c04480930926 0x176021805d0006) (w 0x1740078083072d 0x1f040b9829907be 0xc02184930796 0x63a001c0930b66)) (q (w 0xb3445b4043887a 0x17600584030862 0x20e15183df11ad 0xa8c04184a10f55) (w 0xe5c17680228107 0x20c01783df1262 0x178c33e87708047 0x18ec31781e309b6))) (q (q (w 0x1eac140839f0006 0x20c01184ab0ab2 0x972011c66707be 0x230c0df805d005e) (w 0xd401584af0092 0x17601183df0006 0xe5c1dc80211165 0x118c2ee834308f2)) (q (w 0x1a8402e840111ee 0x12446184af0376 0xf7c0018023006a 0x7ac03e82ca8047) (w 0x73c23484ba8093 0x1f6088815480bb 0xc400188ab0425 0x8e29083df0046))))) (q (q (q (q (w 0x199a041c0b50e55 0x7ec01a40238046 0x83a001c0030046 0x11fc4374023870e) (w 0x24e44f83948113 0x26e09d869d0ea1 0x27e17883e70729 0x193205bc2e91139)) (q (w 0x221a05cc6510786 0x68434040e588de 0x1dbc05540f184d6 0x1afc2c285770bf2) (w 0x18a432188130b02 0x2ae33486110c6e 0x1c1414781cd0bf9 0x21ac172866a81fb))) (q (q (w 0x20944548260828b 0x19a430184ea828f 0x3c60ed80f0829b 0x53e1b386db0d3d) (w 0x1c120b6c3a10c99 0xf5432841718b4e 0x6640f841738cd2 0xd2401083cc82ff)) (q (w 0x5fc1c7838d10a6 0x5fe0f6800900c6 0xe520c6c3d10ced 0x1224227418f87c2) (w 0x1fc46c4195863e 0x39a0ccc6b31002 0x3cc22840e780d2 0x78c31b41a18726)))) (q (q (q (w 0x91a0ddc1e70c86 0x2aa0dec85f00c6 0x2ae31b862903b6 0x19dc03a83d101f9) (w 0x18a43c986690d66 0x73621986370482 0xf441b7817107dd 0x73400b86770ea6)) (q (w 0x18441e086690c6e 0x5fc007417189c6 0xc120bfc86b02de 0xf442bc83950b76) (w 0x18dc09d828900e6 0xd241c640738c32 0x5fc0078063071e 0x1cc0f6816f0bc2))) (q (q (w 0xd32039c6570b72 0xa3c0398247009a 0x45a026c6370cd2 0xf744038031008a) (w 0x1161ca839907c2 0xa440bd86db0565 0x114176800f075e 0x9a4328865f02de)) (q (w 0x17f43e588851092 0xa3c1a385770b0a 0x18dc05586110cd2 0x5ec1d7822e80e7) (w 0x114178816f0062 0x1b6c1f082ce82ff 0x9c0cb8162839f 0x212c1cc81370606)))))) (q (q (q (q (q (w 0x1c840258075071e 0x16bc2b685770406 0xa6c09882b90b0a 0xa3c0e7817f04d2) (w 0xfcc31b862903b6 0xc6c1d5413182de 0x14cc29480a9078a 0x1dc13982750a92)) (q (w 0x2342b3803b0fe2 0x22143fd857b01fa 0x19a4147865102e6 0x43c0b1407783b6) (w 0x7e418181c709b2 0x4dc28f800f0576 0x180436e8045058e 0x21243fd826900da))) (q (q (w 0x4c432f81930586 0x4d409f814100ee 0x3ec055824b00e6 0x76c334828f0c22) (w 0xfcc20b86370c52 0x1b629b84e2808b 0x116022824509ca 0x10ec26f81cd0a09)) (q (w 0x11602286570ba6 0x11412088831205 0x5c40de838c808b 0x13412a843307b2) (w 0x1382022c12f008a 0x161415d404d80da 0x1e94038406d8aee 0xbd421c867700e7)))) (q (q (q (w 0x199407480fe80ef 0x23600a87e50102 0xc2055c2350fb9 0xf9c1f482f50086) (w 0x3f621b815481d3 0xef207fc4010921 0x115421440ad815a 0x10c41cd86e6821f)) (q (w 0x231c087413191ce 0x1142087c4010686 0x66c0964137833e 0x5c6109860e82c7) (w 0x5fe1cc81a10729 0x195a0c9c3fd0fc5 0x184007414d829a 0x65e1e5803480c3))) (q (q (w 0xaca0cdc4ab0f9d 0x686132825f01da 0x155c35381650305 0x157c2cc832508ce) (w 0xe9c01e83510a22 0x17ec2b385c10752 0x1bcc29684eb020e 0x1d341bd86ed0902)) (q (w 0xf61f982d905b6 0x59617e819f0729 0xad20cfc29d1075 0x32405d83dd0b2a) (w 0xf9c1cb40c98082 0x3b44038031037b 0x68612f82650342 0x71e01681bd0565))))) (q (q (q (q (w 0x9840e382af0061 0x101c007803f0082 0x4340be821109b2 0xfe0f682370342) (w 0x99407680c90061 0x82c106810d04be 0x3a01fc1ed007e 0x45c02085e102de)) (q (w 0xccc3e840c983da 0x58c2038139004a 0x5bc26c8399025a 0xcca086c02f03da) (w 0x4b622e84630686 0x324108810d0419 0x97c14e81c3100e 0x3260f6817b022e))) (q (q (w 0x7b40648689007d 0x143416b8526807f 0x120c0d384b88193 0x17e02f800e821b) (w 0x34a08bc0730729 0x1e2c018406580ca 0x5fa069c8a51146 0x10e417a867706d6)) (q (w 0xe64079822e8273 0x1bd4176823b072a 0xc20b1c00d0016 0x22fa0d0c4a90956) (w 0xa0427e41a787ce 0x71e0df815a8387 0x202a09cc1390dd1 0x7c0c183d70702)))) (q (q (q (w 0x16442ad852f02ce 0xe4c356401f8b1a 0x7dc098418391ce 0x3d402a86ab03ea) (w 0x4c633682fd0fca 0x1520c1c5c50305 0x60c07a813109ae 0x8f43f2866d05fa)) (q (w 0x4c617d817e80ab 0x4e403dc07b1009 0x48a09cc4390d66 0x209a090c1210ad6) (w 0x1faa091c1ed028a 0x249a0a2c1db07e6 0x45441f417f80d2 0x18420c1c4d7045a))) (q (q (w 0x19d401841cd81f6 0xd2c33441cf8f9e 0x5360b9814c83ab 0x75e301847b05cd) (w 0x2ea004c0090175 0x104007400b8016 0x16602c800e8083 0x3a042c085001d)) (q (w 0x18c00740af815e 0x18e251874a801f 0x67a055c1eb0155 0xfec0ca40bb83e6) (w 0x67e1f985b4832b 0x1a62086c3f30219 0x3cc25241e787e6 0x103c08f80c883df)))))))))) (q (q (q (w 0x2320f8c3f70822 0x5c03b408d8472 0x7de2ef892c83eb 0x1d42026c23b0099) (w 0x3a0fcc68b09a2 0x123441c41fb8be2 0x3ac00541fd8df6 0x3ac00442098d2a)) (q (w 0x1ec09b40eb8412 0x1ee1cc839500fe 0x15d2104c90b1209 0x6bc20c420b828a) (w 0x8fc07341af883e 0x18641f9817881cf 0x24f20bcc6370cae 0x15f432f42138802))) (q (q (w 0xa8c3e742198cc6 0x10ba10ec4f909f6 0xbd418a82210986 0xd8c23142218d66) (w 0x5f41fa87130d46 0x2043ee883f0306 0x241c3bc418383e6 0x2ec1de88290062)) (w 0x1dfc407891f1216 0x447 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2089179),(3,224854557343762),(4,981874339568910491),(5,981891931754954907),(7,959373385405841557),(9,26038435849),(14,1486240109874995269),(15,471004797551800011191103465346832666026018),(17,6896474881886486081176361199353924),(20,222656339492894),(26,136904634491092),(27,10182981076687983411221),(30,8539208914063286591853024137355333),(31,75264303087504856045650072),(32,106663500800149),(33,1071983718196175017),(34,139654688325784),(35,196828017311814),(36,855784546662342809),(38,139654688333993),(39,10182981049200192692242),(41,8670969634170376511647),(42,136904701304985),(44,873787398689071253),(45,873797844385079445),(46,1657386792662163501),(47,873797844385112213),(48,959373384130732181),(49,1148547663124029642),(50,8154289642427397644424),(51,12483739711),(53,66527702081604),(54,170978219261984),(55,1053964373293711512),(56,1080991467743789192),(57,1080991468884639880),(59,136905305677960),(61,127558852591769),(62,819750801170038951),(65,70730351788226114873680031),(66,106664910143639),(68,1630372891680661578),(70,12282306713),(73,140754602934423),(74,918837140468695077),(77,33249260510064489745686564),(78,195729177788484),(79,2089167),(82,27506124907062259125338139),(83,83419239239165634297397269),(85,104465887043737),(86,990912328102043805),(87,873801142919995547),(88,8671010170415783207082),(89,72846562137745039782396073),(91,127552476209221),(92,14631469149),(93,1058448729051619482),(94,981888635099136155),(96,215509514117186),(97,175926021586973),(100,14499451614501533876242),(103,828761849185181854),(104,837768498012627006),(105,140754603040951),(107,1144046262452404392),(109,1053964373293850778),(110,6369444169503699293312088990457895),(111,1117019163908817064),(112,14094708658021262049311),(114,213312839983132),(115,7859128219852025831560),(116,1148548762367156393),(117,119857237680279),(120,265742618141655060),(123,175925551824927),(126,72846377854951337586122914),(127,1085496718383702182),(128,195720317820963),(132,124825206662251983023669283),(134,13578415989046484197455),(135,8744815164409612288203),(137,102266662355065),(139,131956966211720),(142,136905171460322),(144,238718271061565478),(145,959369537316626585),(148,1148518522038804630),(150,71939757254718455763452074),(151,1736856),(152,1044962122311254211),(153,70729171052474814881349786),(155,8560329705974935371934),(156,16711999641),(158,487303126865555190616936877163705083854866),(162,15385543880822936215593),(163,7010605020107941036181),(166,1720514711740268762),(167,67404957107945609071313046),(168,17114652855),(177,136902285271192),(178,127558852821199),(179,213859441066002),(180,126454038732902),(181,6369414459848786694579663816376346),(182,1736729),(183,15772115107),(184,16644735128),(185,17047437407),(187,136904701288601),(188,1035927981128532027),(191,959367338091905177),(193,71032878246907668078067865),(194,1783483729642348581),(196,175929175679008),(197,13135468945794836873261),(198,1892447),(199,14698463391),(200,8781708649255677673628),(201,1878057675569782834),(202,13355929156956256428111),(203,1121522765885300893),(204,132506655146137),(205,140203773485279),(207,4169459615997909983273),(208,140203773485214),(209,1914091971288031279),(210,96725281694003295951323168),(211,140754603090127),(213,1441214007326613529),(214,1720571878760570927),(215,1612345298024710191),(216,14094708658021262049327),(217,1917027),(218,1053963273782337690),(221,170436786044966),(222,17114456214),(225,140754602934335),(227,1035932929870856359),(228,770073966746007859722939981865),(229,4169315483214023999516),(230,1245217),(231,1153061706165346478),(234,17047142463),(235,1117024661734809703),(236,14967070894),(242,1035927981934313540),(243,8633895973994812506215),(244,1071985916682657955),(247,1076489519061786775),(248,118790096345335697382801426),(250,1121528264114110616),(251,8670929095726617518216),(252,108210298332287599078989865),(253,1058463023441027221),(254,14094924830806597451855),(259,169328347815956),(260,66195846802872544347209876),(261,11474834137196511273001),(265,129208120000699),(268,1630435022207967274),(270,140754603065531),(271,1414164371814653978),(272,77682376285845572038353032),(273,8670960626971054661815),(275,1080992565510340718),(276,15168192695),(296,1657456615542866028),(298,139654688800999),(300,67405768890801585246396594),(301,1245305),(310,819742003801809045),(311,9371999958213309300830),(315,2804179850670448672796),(319,130304812941468),(329,810740300024479842),(331,210015244214303),(333,13758865588),(344,16108069021),(352,178126521458757),(354,129660910084843282132140099),(361,1040455772294119619),(367,1860040527677186101),(369,8855509141298811019459),(371,1148554260529397950),(373,91817341993063),(379,140201558532279),(384,571996610686721521227194974366),(398,32342123319906909152313362),(401,8855473085561676562485),(418,8855473082262201679980),(423,106663500783767),(430,13355938164705535516714),(438,14899667106),(440,4169328977519896150044),(441,202317723713613),(446,175925887361063),(468,12765570287955625025562),(493,25636626463),(502,1441204112997204016),(508,1396146124611698710),(511,1878059874593038386),(522,1603340845535633449),(531,13020618931),(550,90069069184355891866329122),(560,999919528095088794),(581,13208350698567593484326),(594,131407411994782),(607,1720444884228071486),(618,235302065684530),(627,102266662355071),(633,17114652846),(641,13355951675504417628234),(645,1071983720075411625),(646,216058464321554),(647,1603343596663513133),(648,218257487577106),(649,220456510832658),(651,224855362748446),(652,66527702040612),(654,3481897),(655,3547457),(657,486442641329258546),(658,169328750534692),(659,216059135492124),(660,217708402933788),(661,233103042428978),(662,231453774987314),(663,213860246470686),(664,544968544220520489),(665,217708537167902),(666,3514715),(669,3219733),(673,6287821823397080312320553704947730),(674,3514649),(677,3416379),(678,3252519),(679,139654688801000),(682,3449129),(686,113812272791734),(691,3416411),(697,2629943),(699,3449143),(701,229254751731762),(703,8892375605648234561704),(709,3219787),(711,3252549),(713,12080971813),(714,9187537021075908370600),(715,3219821),(718,3416405),(721,169328750534697),(724,6789217068525479542932),(726,1071983718196240547),(727,3449189),(728,1603343596931948585),(729,121510733455532),(733,3481959),(736,3416427),(737,3481963),(739,4132561623149539852316),(741,74772227088453),(744,3481969),(748,119861063286980),(752,15772180658),(755,3449080),(760,15772065955),(761,1720444882952609847),(763,119860593516741),(769,139654083764327),(773,1040448625804075144),(779,51176981723552188949457165492177534994),(782,102266796671027),(783,136904768413877),(786,140754603040999),(792,544968543817842708),(794,139654083764331),(800,14094370921041806483550),(803,616563659809352239834249511062),(809,102266796236863),(810,16711491737),(821,117111143178393),(822,13289054361),(824,215509513912350),(827,1892574),(828,1720444884026351671),(830,3383607),(831,98966449619093),(832,1441184320042999840),(834,136904768413849),(835,8781708649255677542556),(836,15772475570),(837,11437445230550093021225),(840,140203705983135),(845,2941225),(850,1085496718316355754),(851,1630365194897940522),(852,1071985917487964323),(855,3383655),(857,1892502),(858,4685954936513512489010),(859,1228871),(860,195719982514212),(861,229255087161380),(863,3383679),(864,572023680713678910),(865,136904768397481),(866,544964695325704212),(869,129207314800794),(870,810733705035440277),(871,210015244378174),(872,16711590057),(873,3448953),(874,16711491669),(876,17114800369),(877,1564831),(878,3416421),(879,69827109437534),(880,3416373),(882,140754199961781),(885,139654688800937),(887,196819494158374),(888,196819964190790),(891,16711606441),(896,136904768397465),(897,140754199945369),(898,210015244501047),(900,130857656189159),(901,196825936937063),(902,7343049350197241128486661276581930),(903,1071983720075411495),(904,1085495069049110735),(907,1148550411634622630),(908,1058450378587398298),(909,1612358492768493606),(910,927846539149631662),(912,1396149973036736534),(914,1603413424443506756),(915,139650460450984),(919,1121499673590669476),(920,170428262178838),(921,1612358492768493638),(922,1053968769662468258),(925,195720250826797),(926,1720444884228071518),(927,1657386792662171689),(928,11946778787),(931,1612349146650828835),(934,3449191),(936,13208364209366475661353),(939,1603340847884443689),(941,15385543878074022903844),(943,1387141674270367780),(945,1080990366621302911),(948,14295793685),(949,1396146124410445846),(950,17181909223),(959,15168135351),(960,1657386792527724585),(967,14899732639),(968,1153061708514156719),(969,140204444623080),(973,1121524412602065045),(975,544968543952085028),(977,11585127268431583174682),(978,127558315794568),(988,1720444883825385566),(989,1720444883825385563),(992,132507057873052),(994,127006949097630),(998,4169446102448839639090),(999,17114587310),(1003,1396185707433091094),(1004,1441214007326769193),(1005,1441214007192395801),(1006,855785096552530073),(1007,1144041864204927194),(1010,14899667097),(1011,66524413337641),(1012,13577312604388932247593),(1014,15503646873),(1016,218259165700130),(1017,14093884491596361588791),(1018,1085496718383702214),(1021,1873567268135690290),(1022,102266125508775),(1027,100065961246871),(1028,120960977551519),(1031,15772082339),(1034,12282175559),(1036,8191345281055881330840),(1038,1148547113099509926),(1039,1148521271623344298),(1040,1878060422268362788),(1042,855786745484386458),(1045,1333127614860410916),(1046,1004406083547381919),(1047,544994935116832809),(1049,1062978720179380399),(1050,9408897926320587399322),(1054,1387141674136035363),(1055,69520023853916902279889046),(1057,999907981746692263),(1062,1153061708111863998),(1063,169328347734036),(1064,1071985919434211494),(1067,995399983804268701),(1076,13020651699),(1080,120960574726297),(1083,1950120765085261849),(1085,100617462005913),(1088,15168135349),(1090,210015244476471),(1092,94569275646117),(1094,16175161575),(1095,14765695171),(1096,8781713157805590405283),(1097,1148520721666203814),(1098,1396185707433091110),(1112,195720318345284),(1118,106663500832919),(1122,842270998262964375),(1123,119860459299015),(1124,136901614297225),(1126,1148548761762881719),(1128,140203773452446),(1133,1736825),(1134,9445818463005819003055),(1136,15504007351),(1146,918833840860192924),(1147,1062978719843868847),(1149,140201558532283),(1150,16108044397),(1154,7158138430403755819156),(1157,986394983572717723),(1162,128658296529007),(1165,8707921659766834151599),(1168,1144051210657390773),(1174,129205905408183),(1175,8707921672961711890605),(1179,8781713157804248031390),(1182,15168192699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438096 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x88a116c6030cad 0x197a111c1f30bc2 0x8be32b866308fa 0x141426f82398872) (w 0x3a60748676848b 0x8ba124c7cf0729 0x11ec08e424f8272 0x5240fa411d845e)) (q (w 0x52621283950f9e 0x4740a482f5085d 0x93c117823908f6 0x3c106411d848a) (w 0x8be13487da8293 0x1c7211cc1450b6d 0x19fc1ba81470176 0x51e0f9838f062e))) (q (q (w 0x9162828703025d 0x35405683311209 0x178400740ad81b2 0x35609581eb041e) (w 0x11a007c00f0719 0xe6206cc669122a 0xbec218839503de 0x42c43d412b8802)) (q (w 0x93e203888083df 0x646343817d0321 0x1ee21e82f500f5 0x1e8c12981870899) (w 0xec01c85610af6 0x3841ac85430052 0x17cc14a87d70362 0xa62a581e30cf2)))) (q (q (q (w 0x15fc1cc8405069d 0x26201cc19905ea 0x4b202dc05b069e 0xc3a04cc46306c6) (w 0x19f40fc40e18886 0xf1c29441878d5e 0x6661d683ab0fe2 0xcac38c80ad004d)) (q (w 0x9e05a8261104a 0x3d412c80b50369 0xb6434802d0106 0x3cc12c80271011) (w 0x9e016886901ea 0x118443486db1049 0x20b2013c0b5004e 0x16cc0ba892f033a))) (q (q (w 0x14c19884071012 0x36c0c74027804e 0x9c05a802b03b2 0xb63c98044804f) (w 0xb4a029c58b0ce1 0x109c11840838806 0x24e0498396815b 0x2d62138085107d)) (q (w 0x36e299854d0285 0x1602077c0ef0c8d 0x3ba07ac1ab030e 0x2141f5802b053e) (w 0x24b440782f106da 0x3be0f985e1111a 0x6420bac0cb0175 0x11ec10e41878812))))) (q (q (q (q (w 0x12ec00f82c0831f 0x11f4281835d06e6 0xb040038590803f 0x64609286c4800f) (w 0x8fc438806501cd 0x31c4824015802a 0xf8409b4065812e 0x3aa04bc67705ea)) (q (w 0xd041e640c78196 0xa8c0bd885708be 0x47411340e78006 0x111437280d3026f) (w 0x172c25e419d887e 0x1abc2e78413083a 0x154c2a885550dba 0x224c00b81351056))) (q (q (w 0x6ae0e883f30306 0x12f415e80f906e1 0x15bc37085d10b06 0x9ac2d18287050a) (w 0x11c40d5864301a2 0x74421c8657068a 0x67426e843f0cc6 0x111430c86290b26)) (q (w 0x5843ed80128357 0xa1c28e85830a5e 0x168c068856f0dc2 0x164c0e8824b04d6) (w 0x2d2009c6190c52 0xa840f981e90bc2 0x120c24280130c86 0x195c22281ab08f6)))) (q (q (q (w 0x137421f86630872 0xa840f440b5833a 0x11142ca80b481a3 0x1e6c30840b58872) (w 0x1cbc10782690fb6 0x16bc28f84110236 0x1fa40f585cf0baa 0x186432f88fd026e)) (q (w 0x195c1f98663088a 0x67426e843f0872 0x42c0ab40b5816a 0xc8c0c7809a8217) (w 0x195c1f986290b26 0x186433181d10c6e 0xa0403681ba82c3 0x70a0c7c4fb043a))) (q (q (w 0x11ec25580f50f9e 0x1c0c30881cd031e 0x195c09d84dd02c2 0x10fc33181d10872) (w 0x111430c80b50c6e 0x147c117803e81eb 0x26c2df86430b26 0x195c1f9875102f2)) (q (w 0x184430c81d10c6e 0x9b435b841e82c3 0x61c2c285a90e9a 0x1a44134827b057a) (w 0x1b20bcc03f03da 0x18dc32181bb0506 0x154c0a2864c80db 0x18a42c9882b0742)))))) (q (q (q (q (q (w 0x58423d806d02f2 0x4ec1f98611039a 0x198c0e884390cae 0x186405a8637087e) (w 0x4f2036c0f5088a 0x11bc13a82bf0066 0x81420f83f901ee 0x19f42c387570ebe)) (q (w 0x79436e86e10d5e 0x120c2a985510a3a 0x76c04d882b0242 0x4ec1f986290b26) (w 0x18dc33181d10cae 0x93c02d40338c32 0xac447a811880b7 0x4b422e81c70652))) (q (q (w 0x10240be81e90d52 0x7b4067805b001a 0x6ea006c0030d22 0x18dc09d86430392) (w 0x46c2ce802280b7 0x67c04d85b7081a 0x193423d837b0ea2 0x7b4091800d0172)) (q (w 0x1944036803300b6 0x10e432b83f30006 0x198c0e880b50c6e 0x3d42228619087e) (w 0x198c05a81e6801b 0x23f421c8657088a 0x5a006c43f001a 0x13cc03b84f10086)))) (q (q (q (w 0x1db417a8501072a 0x10e0dc807c8047 0x10a417982ef025a 0xc20084a30856) (w 0x3402a8655026e 0x8c0bb876d0a02 0x47412182268047 0x3436c865509c6)) (q (w 0x89c30f81e680ab 0x23f408e86630cae 0x1b6011800d0f26 0x1d1c086805d003d) (w 0x170c0d182bf0a6a 0x135429185b70b9a 0xfcc2bd852b0f9a 0x43428680c080bb))) (q (q (w 0x16dc2e686f10e8e 0x1a9c081800680ef 0x17043ad87250a06 0x197c1f980770dba) (w 0xe0c0ed866311fa 0xe0c02e837f0702 0x18a431b816d03b6 0x23f403682410476)) (q (w 0x1e4c2718663023a 0x195c00680030ca2 0x154308865f0046 0x57c34d841c800f) (w 0xe4c2138231026a 0x1c41b682e905da 0x232404f880f05ee 0x18642c981d109c6))))) (q (q (q (q (w 0xfcc271823b046e 0x8c32b8663000e 0x16ec3854055801a 0x80c008856f022e) (w 0x4613a80510122 0x47c29487f10a55 0x16ec36e875b0a1e 0x195c1f980470b6e)) (q (w 0x15cc398405183b6 0x201c41a405d8d02 0x1b61ca83990f9e 0x15141b9801100a1) (w 0x11c2de874d0b9e 0x190c434806d05d2 0x22c32b866300ba 0xe32008c63703b6))) (q (q (w 0x104057829b079a 0x21a4133804784be 0x13d4321817b03d2 0xe5c07887cf09e2) (w 0x5b40088075011e 0x137c0e681630c52 0x22c27181610482 0x1c00680030ca2)) (q (w 0x15431b80230cc6 0x138c12180328023 0x4430880338caa 0x46011800d00aa) (w 0xce011800d0065 0x1bbc13488770b7d 0x45c02d82e9007e 0x186400b82470276)))) (q (q (q (w 0x195c31b8663000e 0x3427180330c22 0x11c41a403f8046 0x5bc01882a302f6) (w 0x58c04f869110d2 0x3740dd40478006 0x160c2bb854b0326 0x11c32186810b0a)) (q (w 0x1b0c314816d03b6 0xc32881cd007e 0x120c23d8007001a 0x195c31b86630022) (w 0xce01986110046 0xa6c13f833308bd 0x20d4176881f015e 0x1f3c3d2807302f6))) (q (q (w 0x190c0f980d1119a 0x8ec46482370026 0x120c242803309c6 0xc331801108f6) (w 0x1c0118657001a 0x82c34540078db2 0x594098400d83b6 0x168c1f88643127a)) (q (w 0x195c3fd86e10eb6 0x18a42c981db001a 0x19a427181d50486 0x3631b8619000e) (w 0xe3c17184210255 0x10cc37082050096 0x20ac09a812a8023 0x100449e80110aa6))))))) (q (q (q (q (q (q (w 0x1c33480d709ce 0x3421986630b26 0x5dc31481db0c32 0x10fc3b140118c6e) (w 0x4400680070cd2 0x5fc0f785a8801b 0x3411e81eb00d2 0x2040a787dc8023)) (q (w 0x3411e87e50cda 0x8e00387268027 0x4401181f30025 0x1ba006c655001a) (w 0x34490826f07a2 0x16540224011800e 0x46003800d0022 0x4e1f982390ea1))) (q (q (w 0x242c05d86cb0061 0x9c0b7877f080e 0x1c9c0098637026e 0x8b430c80110c52) (w 0x1c37580070cae 0x1c02680448023 0xdbc0fb4013801a 0x174439f84bd11fa)) (q (w 0xe541e884eb0bfe 0x1d8c00b822d05d2 0x4c30c866303a2 0x4e0038669001a) (w 0x8e2dd85ff0299 0x8b401180130de1 0x4600386570022 0x4e008800d03e9)))) (q (q (q (w 0x44009843b0a9d 0x340164011800e 0x854009c0110866 0x137c11084e28047) (w 0x57400b80230c6e 0x8e0088433001a 0x1862009c6f70025 0x1aea009c0130046)) (q (w 0x3641c785b705aa 0xba40cb880f0d9a 0xe541cb836d1032 0x195c00683d102e6) (w 0x10fc30f85930026 0x8e0038011009a 0x203c1c480850411 0x3bc0a385e10446))) (q (q (w 0x10fc30f804d002e 0x2dc378402783e6 0x17f42d7874d0d72 0x9c32f89150f72) (w 0x8c30f87270b26 0x340268017087e 0x19a400880130cae 0x10fc0164013800e)) (q (w 0x360098011001a 0x19442fe837b0a59 0x195c01a814d07e6 0x76c003800d0c9a) (w 0x1b4431486f70c6e 0x16bc01e86b88023 0x2e42fe82450b26 0x5340b980110ca2))))) (q (q (q (q (w 0x198c12a8657006a 0x3432680070cd2 0x76c34286368023 0x4421f800d025e) (w 0x187c380802c8027 0x46008843f0c52 0x8f40c140138026 0x184432f84ef03aa)) (q (w 0x14b41d086b50bfa 0xfcc33487270026 0x1934328837b0cae 0x3401a800702e6) (w 0x193436a801103fe 0x340b64007801a 0x184409c8006801b 0x1e43b54007801a))) (q (q (w 0x15041e983d70ce2 0x71c0e081e8801b 0x85a008c15902b6 0x73a009c1410516) (w 0x7a011c1a70f22 0x7e28181950642 0xfcc37781af01b5 0xb6063825e804f)) (q (w 0x22007c88f001d 0x5ec3e740098196 0x1442019c81f119a 0x2040de403583c2) (w 0x150a01ec0ab05ee 0x1b3c0f180290002 0x414002870c8053 0xec2a140058286)))) (q (q (q (w 0xfe20488908077 0x64410080c501c9 0x2332022c125105e 0xd041c840478f9e) (w 0x2c2025c3330bee 0x10040bd8833021e 0x6641e283aa809b 0x156001865080a3)) (q (w 0xbec09582250731 0x16e20086890452 0x199a02ec3810c2d 0xa74059406d800e) (w 0x141c426406f82f6 0x1c1734071800e 0x199c175823080e7 0x99a03bc00708f6))) (q (q (w 0xea2004c25f0012 0xc328864d0172 0x26462800880f3 0x4cc0c0802101d5) (w 0x55c21180468043 0xa8411884d9022a 0x1dc32b404783e6 0xa84118814b119a)) (q (w 0x11e02387cf03e6 0x8609980210059 0x11c01087410011 0x260f980030542) (w 0x204010c25b00d9 0x1cd4065800a805b 0x6e40a9825f04ce 0xac01682310252)))))) (q (q (q (q (q (w 0xa840f980030012 0xcc0ba87ce8013 0x1c44018400b919a 0x2a41d5402d809a) (w 0xe8c19b80f7001a 0x159429481d3078a 0xe043f8850d0a92 0x49c2bd81930026)) (q (w 0x159c0ed882f023e 0x17bc28f85e30cfa 0x1b7445883f30822 0xb2019c4db0bca) (w 0xb24070402d8802 0x2642318011059a 0xc427f817b038a 0x124c348800311f6))) (q (q (w 0x101c05782668023 0x440f4817b09ae 0xb404f88fb0062 0x2c26284c9098e) (w 0x124c00186910046 0x32c482400b8f82 0x2224149805f0422 0xa9c04280b3038a)) (q (w 0xe3a008c0070cce 0xdec16a864d00c2 0x179436e857b1162 0x4431b81e309b6) (w 0xc433386430cae 0x119424980030ca2 0xfc400584770f82 0x115c203840909ae)))) (q (q (q (w 0xe5a008c0070992 0xe5a011c8bd07d2 0xf9c27f855d010a 0x102420380230022) (w 0x133a008c4930016 0xe6403283070612 0x13ec27c87cf036e 0x101c20484930022)) (q (w 0x4ba008c7c109ae 0x24140668011071a 0x101c20484d70f82 0xb5403581688023) (w 0xd3c03681710bb2 0x11d423280030022 0x460038409080e 0x44030805902e1))) (q (q (w 0x1c3e08409080e 0x8e12d86668023 0x64c2bd826b00b9 0x542f286290dc2) (w 0x37c1f981e309b6 0x22c32186570c6e 0xc32880070706 0x2b2023c8db017e)) (q (w 0x1ff417882ed05ee 0x2041cc88c708c6 0x843338003008e 0x11dc23a84930022) (w 0x46003800b0f82 0x43c07f87fd0d49 0x2c0088625098a 0x1c5a005c00308ee))))) (q (q (q (q (w 0x210c27f40118802 0x1fd421b81550f9e 0x6e40888025118e 0x117400180110ffa) (w 0x2c03184930802 0x233407e881c8023 0x1a443e787c5005a 0xc008803f1066)) (q (w 0xc2008c00b0926 0x13fc12482f10f1e 0x5c2012c4930f9e 0x13d41cb838b069e) (w 0xccc1a0833d11ba 0x23dc48d84070bee 0xac49b80030546 0x94017800b0926))) (q (q (w 0x1c06f402d800e 0x190c3f38618808f 0x13631480070cce 0x11c02680ab0045) (w 0x8e003802d0022 0x2e41d585e70b41 0x20d405080410096 0x117c26b84070632)) (q (w 0xf44011817b08ba 0xac49b802d09fe 0xc3288025005e 0x8e003800b0926) (w 0x2f2012c08d02e1 0x2414115820d01da 0x7ac2f0808503f6 0xae2f880030466)))) (q (q (q (w 0x124c466806f0f9d 0x3ec053402d8046 0x159429c816b034a 0x47c3f881670abe) (w 0x62c292837b0702 0x152c2bd81930a3e 0x17942f786dd0dc2 0x9ac1f9863109b6)) (q (w 0x190c32b862903ba 0x1060ae80030ca2 0x10401580070049 0x5401140258892) (w 0x15ec1bd864d0042 0xfcc321863703c6 0x194426d85e50cae 0x1b425b80250006))) (q (q (w 0x612015c0110046 0x19f43f8824d0026 0x178c08f854b0af6 0xfcc26d879f0bca) (w 0x18dc033862904d6 0xac30e86430cae 0x194422484b7004a 0x1b401180110006)) (q (w 0x3e407d8616804b 0x47c3f88565034a 0xe041bd81db0f3e 0x14407b80a88057) (w 0x15242b2800d03a6 0x104c08f87f10a1a 0x171c1d183390676 0x4c01582750066)))))))) (q (q (q (q (q (q (w 0x19f428f818b0702 0x1b842b3857b0326 0x17942f185ef0dba 0x18a41f981db09b6) (w 0x112425b86570c6e 0x57400880030ca2 0xb4125806d0046 0x39c0184003804a)) (q (w 0x1a4401f809f001e 0x1e436985a0801b 0x13fc41a83d10142 0x7b434888fb0062) (w 0x124c012806d013e 0x94001800d0006 0x141a001c00b0926 0x1c0eb400b800e))) (q (q (w 0x3646d806c800f 0xe2007c29300d9 0x25c3ef401180f6 0x8e19886508027) (w 0x42012c3a507d5 0x8cc06a40118fda 0x21ec0df80aa8057 0x4621a8010805b)) (q (w 0xc61fd837d0915 0x1fc10d88d10e1d 0x190a01cc6b300ea 0x52201fc6370012) (w 0x10626b8409080e 0x19c2025c2e10105 0xf5436f404d87ae 0xbe017802480b3)))) (q (q (q (w 0x182a011c0230095 0x142c0128085002e 0x1fb447080870b5a 0x5e359867705ea) (w 0x7a012c27501c9 0x14fc01b401f823e 0x28c08183a30a26 0x80c10f824d0702)) (q (w 0x152c0c9857b0a4a 0x12e13581dd0dc2 0x12ea01ac1df0069 0x20f202ec1cb01ca) (w 0x11406d8101004a 0x179437086dd0a5e 0x41c0a1402589b6 0x17e17a8850808b))) (q (q (w 0xf4c02640438086 0x100417a8038809b 0x10f420080128073 0x18621e87088027) (w 0xb6016810b10f5 0x29418e804d00a1 0x1361bf83810a1a 0x198c028c0110041)) (q (w 0x1960c6873c80c7 0x5c079802f0601 0x139c32086770d66 0x197c030840107aa) (w 0x178c23d86350d7e 0x12dc00684db00b2 0x38c029402f80c6 0x12fc0d48353003a))))) (q (q (q (q (w 0x27410c80890e7a 0x84a00ec4b70cbe 0x1afc00e800d0046 0x179436e85c10bc6) (w 0x18c273802f09b6 0x170435f801d0026 0x136c2f285e30dba 0x4e334802f00c6)) (q (w 0x18dc0ed83ff05b9 0x14a42c781130012 0x11ac02a800d0706 0x104c32f800f08da) (w 0x164c26d85e50dba 0x18a433180030366 0xbe13885308047 0x2431b82750f3d))) (q (q (w 0x164c011802f0c86 0x198c00186290c32 0x126407440238026 0x76c01f402f8cc6) (w 0x17942f1857b05be 0x4c0178022807f 0x11740a880428047 0x197c251840108ca)) (q (w 0x1b7431486190b62 0xb543b48190805f 0xbc007841509a2 0x4c314800d0c32) (w 0x8c26d85e50dba 0xe8c03d8610801f 0x1fc42b2400f801e 0x1eec002871a8027)))) (q (q (q (w 0x145c2cd865f122a 0x195c0fe85330a9a 0xce417482c4800b 0x18dc0f880c90cda) (w 0x15ec0ed81e1006a 0x9a011c5270dba 0x1c82013c637102a 0x9c14784ed0076)) (q (w 0x8c26980370322 0x19f42f685e50706 0x7f4338853b0a66 0x17ac2dd81ad07e6) (w 0x184426d85e30d7e 0x402b884e8047 0x1b841c183a30046 0xf6c338853b0bca))) (q (q (w 0x16ec0d683f303fa 0x136c2f186bf0bd6 0x78402781888003 0x49c0c582071042) (w 0x1b741c1800104e6 0x17bc28f85e50dc2 0x7f41ed86710a76 0x17ac2dd81ad07e6)) (q (w 0x626d85e30d7e 0x11cc01a82bf0e65 0x4943ab86b90402 0x6c13a80f9034a) (w 0x179437086dd0032 0x165c29985ef0a3e 0xf6c29785630ce2 0x16ec0d683f303fa)))))) (q (q (q (q (q (w 0x136c2f186bf0bd6 0x19a431484b70002 0x60078657001a 0x1f9402287db0c21) (w 0x754147802504ea 0x13b420d805d07a2 0x180c33186df06e6 0xf6c29785330a9a)) (q (w 0x19a41f981fd035a 0x17ac2dd85d10c52 0x17bc28f85e30d7e 0x3c32b800109b6) (w 0x65423585288003 0xc408f804d0fe2 0x42200cc26b0a4a 0x47c09f87470896))) (q (q (w 0xcc23585290fe2 0x6432180090c6e 0x159c37085e3096e 0x147c2f585bb0b82) (w 0x1b7432f873b0bde 0xc01f84d30bca 0x6602a84db07e6 0x49408f801303a5)) (q (w 0x3e40188201057a 0x1cec269801904ea 0x16ec28f865f007e 0x17ac2f786dd0dc2) (w 0x18a402a84db0bca 0x400184b707e6 0x68c00f85188007 0xfcc47e809d0cbe)))) (q (q (q (w 0x17ac2e885c10ace 0x179436e86630a1e 0x19c025401389b6 0x24c0cd821d0c86) (w 0x2c02a838301a6 0xc26d85e50026 0x154006838307e6 0x3c32b80010c52)) (q (w 0xe0ff800180da 0xac48280cb04f9 0x203c0fd8041010a 0x8cc0f585e109b2) (w 0xb40bf400f8002 0x3c00240138002 0x17942e0821502ba 0x1afc14b85eb0b76))) (q (q (w 0x19a432184db0bc6 0x14009825a800b 0x178c2dd86bf035a 0x19a41f984db0bd6) (w 0xe8c01440058cae 0x1afc33e84ed052e 0x194c26d85e50bc6 0x1432186690c6e)) (q (w 0x5446d400591b6 0xf4000400f8002 0x400a80470027 0x16010800511b6) (w 0x1acc04384a5002d 0x5e0288004802b 0x1b7400e805b0009 0x170433485e30d7e))))) (q (q (q (q (w 0x5c33184db0bca 0x11ec09a805e8033 0x18dc33c88950037 0x190c002801d0032) (w 0x17942e086dd0cd2 0x136c2f1867d0d7e 0x197a00cc0170cc6 0x1afc3348065002a)) (q (w 0x5c33184db0bc6 0x3600680050032 0x19e444a801b0cbd 0x19f400686370fe6) (w 0x1426d85e30d7e 0x5c33186690c86 0x4e0098020801b 0xb541c2866b0c99))) (q (q (w 0xe40d9809d0af6 0x78c00086dd0042 0x1400680130c6e 0x178c33e85e50c86) (w 0x1ae2002c01709b6 0xe3c16a8349012a 0x40028069071a 0x136c2f286dd11b6)) (q (w 0x340088656801b 0x4611a8000801b 0x9da009c1ed0001 0x12400040038006) (w 0x40d080728003 0x195a000c0090542 0x1f7414086c10fda 0x19a400886630026)))) (q (q (q (w 0x6002800d0002 0x92c3ec80c30005 0x3433181d1000a 0xfcc00387508007) (w 0xa040ea80710cae 0x23f423784710006 0x17ac2dd86370cc6 0x426d85ef0a3e)) (q (w 0xe0078619001a 0x19a40ea83ed0e09 0x19a2003c63700aa 0x872004c637110a) (w 0x1400380090016 0x11ec006866303a2 0x186400182510f02 0x174435f851f001e))) (w 0x136c2f585e30bde 0x84000800d0cc6 0xda 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h48 h50 h52 h58 h59 h61 h62 h64 h96 h100 h105 h107 h112 h114 h122 h123 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u66 := (R (R Z3936 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u67 := (R (R Z3976 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1291 u28 28) u58 58),(R u121 Z2525 121),Z3886⟩,⟨(R u107 Z510 107),Z1534,Z2811,(R u107 Z510 107)⟩,⟨(R u1 Z795 1),(R u100 Z1828 100),Z3295,(R u1 Z795 1)⟩,⟨(R Z1053 u69 69),(R u57 Z2083 57),Z3614,(R Z1053 u69 69)⟩⟩,⟨⟨(R u70 Z277 70),Z1356,Z2627,Z4052⟩,⟨Z580,Z1573,Z2841,Z580⟩,⟨Z856,Z1869,Z3341,Z856⟩,⟨(R u7 Z1113 7),(R u48 (R u44 Z2236 44) 48),Z3737,(R u7 Z1113 7)⟩⟩,⟨⟨(R u65 Z399 65),Z1416,Z2691,Z4086⟩,⟨(R u6 Z635 6),(R u1 Z1647 1),Z2890,(R u6 Z635 6)⟩,⟨Z916,(R u70 Z1940 70),Z3424,Z916⟩,⟨(R u71 Z1155 71),Z2329,Z3803,(R u71 Z1155 71)⟩⟩,⟨⟨Z454,(R Z1477 u125 125),(R Z2751 u125 125),Z4162⟩,⟨(R u7 Z704 7),(R u100 Z1721 100),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u7 Z704 7)⟩,⟨(R (R Z977 u28 28) u52 52),(R u71 Z1997 71),Z3524,(R (R Z977 u28 28) u52 52)⟩,⟨(R u57 Z1226 57),(R u107 Z2421 107),Z3854,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1307,(R u121 Z2532 121),Z4026⟩,⟨(R Z521 u67 67),(R u32 Z1538 32),Z2818,(R Z521 u67 67)⟩,⟨Z814,(R u100 Z1835 100),Z3317,Z814⟩,⟨(R u6 Z1073 6),Z2161,Z3619,(R u6 Z1073 6)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1370 u123 123),(R Z2641 u123 123),(R (R Z4061 u62 62) u126 126)⟩,⟨(R Z601 u5 5),Z1579,Z2846,(R Z601 u5 5)⟩,⟨Z876,Z1881,Z3375,Z876⟩,⟨(R u7 Z1124 7),(R Z2299 u61 61),Z3763,(R u7 Z1124 7)⟩⟩,⟨⟨(R Z417 u105 105),(R Z1423 u96 96),Z2700,Z4119⟩,⟨(R u70 Z664 70),(R u65 Z1673 65),Z2900,(R u70 Z664 70)⟩,⟨Z931,(R u70 Z1949 70),Z3445,Z931⟩,⟨(R u32 Z1168 32),Z2360,Z3823,(R u32 Z1168 32)⟩⟩,⟨⟨Z463,Z1481,Z2757,(R (R Z4167 u62 62) u126 126)⟩,⟨(R u71 Z721 71),Z1746,Z3231,(R u71 Z721 71)⟩,⟨(R Z1025 u5 5),(R u71 Z2003 71),Z3563,(R Z1025 u5 5)⟩,⟨Z1237,(R u107 Z2427 107),Z3861,Z1237⟩⟩⟩,⟨⟨⟨Z141,(R Z1320 u122 122),(R (R (R u50 Z2563 50) u52 52) u58 58),(R (R Z4030 u62 62) u126 126)⟩,⟨(R Z548 u28 28),(R u32 Z1543 32),Z2833,(R Z548 u28 28)⟩,⟨(R u65 Z830 65),(R (R u100 Z1847 100) u108 108),Z3321,(R u65 Z830 65)⟩,⟨(R u70 Z1091 70),(R (R Z2168 u105 105) u122 122),Z3641,(R u70 Z1091 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1374 u123 123),(R Z2646 u123 123),Z4071⟩,⟨Z616,(R Z1584 u96 96),Z2855,Z616⟩,⟨(R (R Z896 u66 66) u114 114),Z1895,Z3384,(R (R Z896 u66 66) u114 114)⟩,⟨(R u7 Z1130 7),Z2306,Z3780,(R u7 Z1130 7)⟩⟩,⟨⟨Z433,(R Z1453 u61 61),(R Z2722 u61 61),(R (R Z4138 u62 62) u126 126)⟩,⟨(R u70 Z673 70),(R u65 Z1685 65),(R u57 Z2927 57),(R u70 Z673 70)⟩,⟨Z939,(R u7 Z1971 7),Z3508,Z939⟩,⟨(R u32 Z1181 32),Z2382,Z3829,(R u32 Z1181 32)⟩⟩,⟨⟨(R Z472 u66 66),Z1487,(R u50 Z2766 50),(R Z472 u66 66)⟩,⟨(R u71 Z729 71),(R u107 (R u100 Z1777 100) 107),Z3245,(R u71 Z729 71)⟩,⟨Z1035,(R u48 Z2019 48),Z3570,Z1035⟩,⟨(R u121 Z1252 121),Z2488,Z3866,(R u121 Z1252 121)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z1345 u28 28) u59 59),(R (R Z2615 u52 52) u59 59),(R (R Z4046 u62 62) u126 126)⟩,⟨(R Z576 u108 108),Z1552,Z2837,(R Z576 u108 108)⟩,⟨Z840,Z1852,Z3331,Z840⟩,⟨(R u70 Z1100 70),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3665,(R u70 Z1100 70)⟩⟩,⟨⟨(R u1 Z379 1),Z1409,(R u100 Z2681 100),Z4076⟩,⟨(R Z627 u69 69),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R Z2880 u52 52) u64 64),(R Z627 u69 69)⟩,⟨Z905,(R u6 Z1915 6),Z3412,Z905⟩,⟨(R u71 Z1148 71),(R (R Z2325 u105 105) u125 125),Z3787,(R u71 Z1148 71)⟩⟩,⟨⟨Z448,Z1462,Z2745,Z4157⟩,⟨(R u70 Z679 70),(R u50 Z1701 50),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u70 Z679 70)⟩,⟨(R Z948 u67 67),(R u7 Z1978 7),Z3515,(R Z948 u67 67)⟩,⟨(R (R Z1210 u72 72) u96 96),(R u48 Z2390 48),Z3835,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z1512,(R (R Z2805 u114 114) u126 126),(R (R Z496 u3 3) u43 43)⟩,⟨(R u48 (R u32 Z755 32) 48),Z1784,(R (R Z3258 u123 123) u125 125),(R u48 (R u32 Z755 32) 48)⟩,⟨Z1043,(R (R Z2061 u72 72) u112 112),Z3577,Z1043⟩,⟨(R u121 Z1260 121),(R u57 (R u50 Z2497 50) 57),Z3881,(R u121 Z1260 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1292 u28 28) u58 58),(R u121 Z2528 121),Z4017⟩,⟨(R u107 Z513 107),(R u32 Z1535 32),Z2812,(R u107 Z513 107)⟩,⟨(R u1 Z798 1),(R u100 Z1829 100),(R (R (R Z3313 u96 96) u112 112) u126 126),(R u1 Z798 1)⟩,⟨(R u6 Z1060 6),Z2117,Z3615,(R u6 Z1060 6)⟩⟩,⟨⟨(R u70 Z278 70),Z1360,Z2633,Z4057⟩,⟨Z590,Z1575,Z2843,Z590⟩,⟨(R u50 Z858 50),(R Z1874 u5 5),Z3351,(R u50 Z858 50)⟩,⟨(R u7 Z1116 7),(R u48 (R u44 Z2242 44) 48),Z3739,(R u7 Z1116 7)⟩⟩,⟨⟨(R u65 Z405 65),Z1417,(R u100 Z2692 100),(R (R Z4088 u62 62) u126 126)⟩,⟨(R u6 Z647 6),(R u1 Z1655 1),Z2893,(R u6 Z647 6)⟩,⟨(R Z919 u3 3),(R u70 Z1941 70),Z3425,(R Z919 u3 3)⟩,⟨(R u71 Z1156 71),(R u48 Z2330 48),Z3806,(R u71 Z1156 71)⟩⟩,⟨⟨Z457,(R Z1478 u125 125),(R Z2752 u125 125),(R (R Z4163 u62 62) u126 126)⟩,⟨(R u7 Z706 7),Z1724,(R (R (R Z3102 u108 108) u122 122) u123 123),(R u7 Z706 7)⟩,⟨Z1000,(R u71 Z1999 71),Z3545,Z1000⟩,⟨(R u57 Z1229 57),Z2422,Z3858,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1317 u122 122),(R Z2537 u114 114),Z4027⟩,⟨Z527,(R u32 Z1539 32),Z2819,Z527⟩,⟨(R u65 Z821 65),(R u100 Z1837 100),Z3318,(R u65 Z821 65)⟩,⟨(R u6 Z1077 6),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3629,(R u6 Z1077 6)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1371 u123 123),(R Z2642 u123 123),Z4062⟩,⟨(R Z602 u5 5),(R Z1581 u96 96),Z2847,(R Z602 u5 5)⟩,⟨Z882,Z1886,Z3376,Z882⟩,⟨(R u7 Z1126 7),(R Z2300 u61 61),Z3775,(R u7 Z1126 7)⟩⟩,⟨⟨Z421,Z1428,Z2704,Z4120⟩,⟨(R u70 Z667 70),(R u65 Z1676 65),Z2908,(R u70 Z667 70)⟩,⟨Z933,(R u70 Z1951 70),Z3477,Z933⟩,⟨(R u32 Z1172 32),Z2362,Z3826,(R u32 Z1172 32)⟩⟩,⟨⟨Z466,(R u32 Z1482 32),(R u50 Z2759 50),Z466⟩,⟨(R u71 Z723 71),(R (R (R Z1768 u3 3) u36 36) u43 43),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z723 71)⟩,⟨(R Z1027 u5 5),(R u71 Z2004 71),Z3564,(R Z1027 u5 5)⟩,⟨(R u121 Z1246 121),(R Z2432 u112 112),Z3862,(R u121 Z1246 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R Z1321 u122 122),(R (R (R u50 Z2565 50) u52 52) u58 58),Z4031⟩,⟨Z556,(R u32 Z1544 32),Z2834,Z556⟩,⟨(R u65 Z832 65),(R (R u100 Z1849 100) u108 108),Z3323,(R u65 Z832 65)⟩,⟨(R u70 Z1093 70),(R u107 Z2214 107),Z3644,(R u70 Z1093 70)⟩⟩,⟨⟨(R u1 Z370 1),Z1403,Z2678,Z4072⟩,⟨Z619,(R Z1585 u96 96),Z2856,Z619⟩,⟨(R (R Z897 u66 66) u114 114),(R Z1900 u69 69),Z3385,(R (R Z897 u66 66) u114 114)⟩,⟨(R u71 Z1139 71),Z2311,Z3783,(R u71 Z1139 71)⟩⟩,⟨⟨Z437,(R Z1454 u61 61),(R Z2726 u61 61),Z4153⟩,⟨(R u70 Z674 70),(R Z1687 u105 105),(R u57 Z2928 57),(R u70 Z674 70)⟩,⟨Z942,(R u7 Z1973 7),Z3509,Z942⟩,⟨(R Z1186 u8 8),(R u48 Z2384 48),Z3830,(R Z1186 u8 8)⟩⟩,⟨⟨(R Z473 u66 66),(R u32 Z1492 32),(R Z2777 u62 62),(R Z473 u66 66)⟩,⟨(R u71 Z730 71),(R u100 Z1778 100),Z3246,(R u71 Z730 71)⟩,⟨Z1037,(R u48 Z2025 48),Z3572,Z1037⟩,⟨(R u121 Z1255 121),(R u57 (R u50 Z2490 50) 57),Z3868,(R u121 Z1255 121)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z1346 u28 28) u59 59),(R (R Z2616 u52 52) u59 59),Z4047⟩,⟨(R Z577 u108 108),Z1553,Z2838,(R Z577 u108 108)⟩,⟨Z845,Z1854,Z3333,Z845⟩,⟨(R u70 Z1102 70),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3670,(R u70 Z1102 70)⟩⟩,⟨⟨(R u1 Z383 1),Z1410,Z2682,Z4079⟩,⟨(R Z628 u69 69),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R Z2881 u52 52) u64 64),(R Z628 u69 69)⟩,⟨Z907,(R u6 Z1924 6),Z3413,Z907⟩,⟨(R u71 Z1150 71),(R Z2326 u125 125),Z3789,(R u71 Z1150 71)⟩⟩,⟨⟨Z450,Z1466,(R Z2747 u125 125),Z4158⟩,⟨(R u7 Z688 7),(R u50 Z1710 50),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u7 Z688 7)⟩,⟨(R Z949 u67 67),(R u71 Z1988 71),Z3517,(R Z949 u67 67)⟩,⟨(R u57 Z1220 57),(R u48 Z2392 48),Z3837,(R u57 Z1220 57)⟩⟩,⟨⟨(R u107 Z504 107),Z1513,Z2806,(R u107 Z504 107)⟩,⟨(R u48 (R u32 Z758 32) 48),(R u107 Z1786 107),(R (R Z3259 u123 123) u125 125),(R u48 (R u32 Z758 32) 48)⟩,⟨Z1045,(R u57 Z2070 57),Z3591,Z1045⟩,⟨(R u121 Z1261 121),(R u57 Z2499 57),Z3882,(R u121 Z1261 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1293 u28 28) u58 58),(R u121 Z2529 121),Z4018⟩,⟨(R u107 Z516 107),(R u32 Z1536 32),Z2813,(R u107 Z516 107)⟩,⟨(R u1 Z804 1),(R u100 Z1831 100),(R (R (R Z3314 u96 96) u112 112) u126 126),(R u1 Z804 1)⟩,⟨(R u6 Z1063 6),(R u44 Z2119 44),Z3616,(R u6 Z1063 6)⟩⟩,⟨⟨(R u70 Z279 70),Z1362,Z2636,Z4058⟩,⟨Z596,Z1576,Z2844,Z596⟩,⟨(R u50 Z860 50),(R Z1875 u5 5),Z3372,(R u50 Z860 50)⟩,⟨(R u7 Z1118 7),Z2276,Z3756,(R u7 Z1118 7)⟩⟩,⟨⟨(R u65 Z408 65),Z1421,(R u100 Z2693 100),Z4089⟩,⟨(R u6 Z650 6),Z1661,Z2896,(R u6 Z650 6)⟩,⟨Z926,(R u70 Z1944 70),Z3437,Z926⟩,⟨Z1158,(R u48 Z2331 48),Z3811,Z1158⟩⟩,⟨⟨Z459,(R Z1479 u125 125),Z2753,Z4164⟩,⟨(R u71 Z714 71),(R u100 Z1730 100),(R (R Z3103 u108 108) u123 123),(R u71 Z714 71)⟩,⟨Z1013,(R u71 Z2000 71),Z3547,Z1013⟩,⟨(R u57 Z1231 57),Z2424,Z3859,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1318 u122 122),(R u50 Z2560 50),Z4028⟩,⟨Z528,(R u32 Z1540 32),Z2823,Z528⟩,⟨(R u65 Z824 65),(R u100 Z1838 100),Z3319,(R u65 Z824 65)⟩,⟨(R u70 Z1086 70),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3632,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1372 u123 123),(R Z2644 u123 123),Z4063⟩,⟨Z610,(R Z1582 u96 96),Z2849,Z610⟩,⟨(R (R Z894 u66 66) u114 114),Z1889,Z3380,(R (R Z894 u66 66) u114 114)⟩,⟨(R u7 Z1127 7),(R Z2302 u61 61),Z3776,(R u7 Z1127 7)⟩⟩,⟨⟨Z424,(R Z1450 u61 61),Z2713,(R (R Z4121 u62 62) u126 126)⟩,⟨(R u70 Z668 70),(R u65 Z1679 65),Z2909,(R u70 Z668 70)⟩,⟨Z935,Z1952,Z3501,Z935⟩,⟨(R u32 Z1174 32),(R (R Z2379 u112 112) u126 126),Z3827,(R u32 Z1174 32)⟩⟩,⟨⟨(R Z468 u66 66),(R u32 Z1483 32),(R u50 Z2760 50),(R Z468 u66 66)⟩,⟨(R u71 Z726 71),(R u107 (R u100 Z1774 100) 107),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 Z726 71)⟩,⟨Z1032,Z2005,Z3566,Z1032⟩,⟨(R u121 Z1249 121),(R u48 Z2444 48),Z3863,(R u121 Z1249 121)⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),Z1322,(R (R (R u50 Z2567 50) u52 52) u58 58),Z4034⟩,⟨Z567,Z1547,Z2835,Z567⟩,⟨(R u65 Z834 65),(R (R u100 Z1850 100) u108 108),Z3327,(R u65 Z834 65)⟩,⟨(R u70 Z1095 70),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3645,(R u70 Z1095 70)⟩⟩,⟨⟨(R u1 Z373 1),Z1404,(R u100 Z2679 100),Z4073⟩,⟨Z622,(R u32 Z1589 32),Z2857,Z622⟩,⟨Z898,(R Z1901 u69 69),Z3388,Z898⟩,⟨(R u71 Z1142 71),Z2317,Z3784,(R u71 Z1142 71)⟩⟩,⟨⟨Z440,Z1457,Z2729,Z4154⟩,⟨(R u70 Z676 70),Z1693,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z676 70)⟩,⟨(R Z945 u67 67),(R u7 Z1976 7),Z3510,(R Z945 u67 67)⟩,⟨Z1193,(R u48 Z2385 48),Z3832,Z1193⟩⟩,⟨⟨Z474,(R u32 Z1493 32),Z2782,Z474⟩,⟨(R u71 Z732 71),(R u107 (R u100 Z1780 100) 107),Z3247,(R u71 Z732 71)⟩,⟨Z1039,(R u100 Z2043 100),Z3574,Z1039⟩,⟨(R u121 Z1257 121),(R u57 (R u50 Z2493 50) 57),Z3875,(R u121 Z1257 121)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1353,(R Z2617 u52 52),Z4048⟩,⟨(R Z578 u108 108),Z1571,Z2839,(R Z578 u108 108)⟩,⟨Z847,Z1860,Z3335,Z847⟩,⟨(R u70 Z1103 70),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3708,(R u70 Z1103 70)⟩⟩,⟨⟨(R u1 Z385 1),Z1411,(R u100 Z2683 100),Z4084⟩,⟨(R Z630 u69 69),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R Z2884 u52 52) u64 64),(R Z630 u69 69)⟩,⟨Z911,(R u70 Z1935 70),Z3415,Z911⟩,⟨(R u71 Z1152 71),(R (R Z2327 u105 105) u125 125),Z3791,(R u71 Z1152 71)⟩⟩,⟨⟨Z451,Z1468,(R Z2748 u125 125),Z4159⟩,⟨(R u7 Z697 7),(R (R Z1715 u2 2) u36 36),Z3096,(R u7 Z697 7)⟩,⟨Z951,(R u71 Z1993 71),Z3519,Z951⟩,⟨(R u57 Z1223 57),(R u107 Z2419 107),Z3839,(R u57 Z1223 57)⟩⟩,⟨⟨Z506,(R (R Z1531 u96 96) u126 126),Z2807,Z506⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R u107 Z1789 107),(R (R Z3260 u123 123) u125 125),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨Z1048,(R u57 Z2074 57),Z3602,Z1048⟩,⟨Z1263,(R u57 Z2502 57),Z3883,Z1263⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1295 u28 28) u58 58),(R u121 Z2531 121),Z4021⟩,⟨(R u107 Z519 107),(R u32 Z1537 32),Z2817,(R u107 Z519 107)⟩,⟨(R u1 Z806 1),(R u100 Z1832 100),(R (R (R Z3316 u96 96) u112 112) u126 126),(R u1 Z806 1)⟩,⟨(R u6 Z1065 6),(R Z2142 u58 58),Z3617,(R u6 Z1065 6)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1365,Z2639,Z4059⟩,⟨Z599,Z1578,Z2845,Z599⟩,⟨(R u50 Z863 50),Z1880,Z3373,(R u50 Z863 50)⟩,⟨(R u7 Z1122 7),(R Z2297 u61 61),Z3758,(R u7 Z1122 7)⟩⟩,⟨⟨(R u65 Z411 65),(R Z1422 u96 96),(R Z2695 u114 114),Z4118⟩,⟨(R u70 Z661 70),(R u65 Z1670 65),Z2899,(R u70 Z661 70)⟩,⟨Z929,(R u70 Z1946 70),Z3443,Z929⟩,⟨Z1163,(R u48 Z2333 48),Z3817,Z1163⟩⟩,⟨⟨Z460,(R Z1480 u125 125),(R u50 Z2754 50),(R (R Z4165 u62 62) u126 126)⟩,⟨(R u71 Z717 71),(R (R Z1744 u66 66) u114 114),Z3211,(R u71 Z717 71)⟩,⟨Z1022,(R u71 Z2002 71),Z3555,Z1022⟩,⟨(R u57 Z1232 57),(R u107 Z2425 107),Z3860,(R u57 Z1232 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1319 u122 122),(R (R (R u50 Z2562 50) u52 52) u58 58),Z4029⟩,⟨(R u44 Z531 44),(R u32 Z1541 32),Z2824,(R u44 Z531 44)⟩,⟨(R u65 Z828 65),(R (R u100 Z1846 100) u108 108),Z3320,(R u65 Z828 65)⟩,⟨(R u70 Z1089 70),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3635,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1373 u123 123),(R Z2645 u123 123),Z4066⟩,⟨Z612,(R Z1583 u96 96),Z2850,Z612⟩,⟨(R (R Z895 u66 66) u114 114),Z1892,Z3382,(R (R Z895 u66 66) u114 114)⟩,⟨(R u7 Z1129 7),Z2304,Z3778,(R u7 Z1129 7)⟩⟩,⟨⟨Z431,(R Z1451 u61 61),(R Z2721 u61 61),Z4122⟩,⟨(R u70 Z670 70),(R u65 Z1682 65),Z2910,(R u70 Z670 70)⟩,⟨Z937,(R u7 Z1965 7),Z3505,Z937⟩,⟨(R u32 Z1178 32),(R (R Z2381 u112 112) u126 126),Z3828,(R u32 Z1178 32)⟩⟩,⟨⟨(R Z469 u66 66),Z1486,(R u50 Z2765 50),(R Z469 u66 66)⟩,⟨(R u71 Z727 71),(R u100 Z1775 100),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z727 71)⟩,⟨Z1034,Z2011,Z3568,Z1034⟩,⟨(R u121 Z1251 121),(R (R u48 Z2459 48) u64 64),Z3864,(R u121 Z1251 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1344 u28 28) u59 59),Z2594,Z4037⟩,⟨(R Z575 u108 108),Z1550,Z2836,(R Z575 u108 108)⟩,⟨(R u65 Z837 65),(R (R u100 Z1851 100) u108 108),Z3328,(R u65 Z837 65)⟩,⟨(R u70 Z1097 70),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3663,(R u70 Z1097 70)⟩⟩,⟨⟨(R u1 Z377 1),Z1405,Z2680,(R (R Z4075 u62 62) u126 126)⟩,⟨Z625,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2859,Z625⟩,⟨Z902,(R u6 Z1912 6),Z3390,Z902⟩,⟨(R u71 Z1144 71),(R (R Z2323 u105 105) u125 125),Z3786,(R u71 Z1144 71)⟩⟩,⟨⟨(R Z443 u2 2),Z1460,Z2733,(R (R Z4156 u62 62) u126 126)⟩,⟨(R u70 Z677 70),(R u50 Z1699 50),(R u121 Z2943 121),(R u70 Z677 70)⟩,⟨(R Z947 u67 67),(R u7 Z1977 7),Z3512,(R Z947 u67 67)⟩,⟨Z1196,(R u48 Z2386 48),Z3833,Z1196⟩⟩,⟨⟨Z480,(R Z1506 u62 62),Z2783,Z480⟩,⟨(R u48 (R u32 Z749 32) 48),(R u107 Z1783 107),Z3257,(R u48 (R u32 Z749 32) 48)⟩,⟨Z1041,(R u100 Z2049 100),Z3575,Z1041⟩,⟨(R u121 Z1258 121),(R u57 (R u50 Z2496 50) 57),Z3880,(R u121 Z1258 121)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1354,(R (R Z2618 u52 52) u59 59),Z4049⟩,⟨(R Z579 u108 108),Z1572,Z2840,(R Z579 u108 108)⟩,⟨(R u50 Z854 50),Z1866,Z3339,(R u50 Z854 50)⟩,⟨Z1105,(R u48 (R u44 Z2235 44) 48),Z3735,Z1105⟩⟩,⟨⟨(R u65 Z396 65),Z1415,(R u100 Z2690 100),Z4085⟩,⟨Z633,(R u1 Z1644 1),(R (R Z2885 u52 52) u64 64),Z633⟩,⟨Z913,(R u70 Z1938 70),Z3417,Z913⟩,⟨(R u71 Z1153 71),(R (R Z2328 u105 105) u125 125),Z3792,(R u71 Z1153 71)⟩⟩,⟨⟨Z453,(R Z1476 u125 125),(R Z2750 u125 125),(R (R Z4160 u62 62) u126 126)⟩,⟨(R u7 Z701 7),(R u100 Z1720 100),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u7 Z701 7)⟩,⟨(R (R Z973 u28 28) u52 52),(R u71 Z1994 71),Z3521,(R (R Z973 u28 28) u52 52)⟩,⟨(R u57 Z1225 57),(R u107 Z2420 107),Z3840,(R u57 Z1225 57)⟩⟩,⟨⟨(R u107 Z507 107),(R (R Z1533 u96 96) u126 126),Z2808,(R u107 Z507 107)⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R u100 Z1826 100),(R (R Z3263 u123 123) u125 125),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,⟨(R Z1051 u69 69),(R u57 Z2081 57),Z3613,(R Z1051 u69 69)⟩,⟨Z1269,(R u57 Z2505 57),Z3884,Z1269⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
