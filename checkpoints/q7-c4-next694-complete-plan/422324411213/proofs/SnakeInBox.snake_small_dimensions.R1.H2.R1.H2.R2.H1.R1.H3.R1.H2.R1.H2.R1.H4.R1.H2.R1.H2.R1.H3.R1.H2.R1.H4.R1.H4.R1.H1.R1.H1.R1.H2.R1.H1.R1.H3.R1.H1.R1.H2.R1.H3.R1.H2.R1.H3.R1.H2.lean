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
private def s2475392 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3391851) (lf 286739) (lf 286739)) (lf 127004935774371) (lf 13356277955) (lf 130307900334251)) (node (node (lf 401425) (lf 16107217008) (lf 401425) (lf 401425)) (lf 15906250925) (lf 6241755205) (lf 9372026984762366017742)) (node (node (lf 10330320810210796666888) (lf 136349643374616) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387141674136010772) (lf 1818822) (lf 141304358969585)) (node (lf 14966595743) (lf 1548349) (lf 778273) (lf 3244337))) (node (node (node (lf 1122437) (lf 3473779) (lf 1122437) (lf 1122437)) (lf 1333091880732508196) (lf 954875284410613892) (lf 7315742765)) (node (node (lf 10403094675) (lf 12483354682) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 6376005711) (lf 132507192074417)) (node (node (lf 10404368998033204142098) (lf 126455917625396) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396149973036613654) (lf 12765561280206010400794) (lf 3547567)) (node (lf 1335331) (lf 103916399665309) (lf 15772442787) (lf 3309887))) (node (node (node (lf 368657) (lf 3473789) (lf 368657) (lf 368657)) (lf 58827831894059) (lf 14027382921) (lf 69826572574827)) (node (node (lf 99516071190675) (lf 10201735192) (lf 99516071190675) (lf 99516071190675)) (lf 91882494582086001678942224) (lf 16040845519) (lf 203416228479026)) (node (node (lf 4093878299) (lf 128655343566906) (lf 4093878299) (lf 4093878299)) (lf 101717107875993) (lf 51133398294605) (lf 3195157)) (node (lf 15235113123) (lf 34638576148511) (lf 128108608643239) (lf 3162443))) (node (node (node (lf 385055) (lf 11275378728) (lf 385055) (lf 385055)) (lf 1417261) (lf 12175328513094859710530) (lf 132507192090855)) (node (node (lf 10256524826167014998022) (lf 15704662122) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12282405043) (lf 1744981) (lf 208914457788476)) (node (node (lf 14832607389) (lf 131956831289446) (lf 14832607389) (lf 14832607389)) (lf 11584825526706189451290) (lf 8523604047) (lf 3227941)) (node (lf 6641602578041397330052) (lf 1144019321196298398) (lf 16712081641) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (lf 100617059360931) (lf 15235342531) (lf 129207851638955)) (node (node (lf 1450129) (lf 17046741118) (lf 1450129) (lf 1450129)) (lf 8707709976289488486564) (lf 13758980293) (lf 9372026984762097385646)) (node (node (lf 101715094446217) (lf 102265856147496) (lf 101715094446217) (lf 101715094446217)) (lf 846777897163571364) (lf 14899789974) (lf 3162371)) (node (lf 12819095703) (lf 33539064504349) (lf 663585) (lf 3424565))) (node (node (node (lf 73735) (lf 3408249) (lf 73735) (lf 73735)) (lf 1333091880732491784) (lf 15503777987) (lf 7584194605)) (node (node (lf 12013756563) (lf 14630838362) (lf 12013756563) (lf 12013756563)) (lf 12819226795) (lf 7449731147) (lf 141303419347121)) (node (node (lf 120407060603027) (lf 139650057355316) (lf 120407060603027) (lf 120407060603027)) (lf 105015777091735) (lf 121510733373595) (lf 3244301)) (node (lf 6644080675) (lf 103915929829532) (lf 195720318304324) (lf 3440961))) (node (node (node (lf 1286289) (lf 3383707) (lf 1286289) (lf 1286289)) (lf 10994736881380318609451) (lf 15637979273) (lf 62129856897071)) (node (node (lf 117110136283283) (lf 12080783412) (lf 117110136283283) (lf 117110136283283)) (lf 797232803100295312) (lf 7583965263) (lf 3080313)) (node (node (lf 6241361941) (lf 119860995244116) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 761941) (lf 3227927)) (node (lf 2751766563) (lf 69823216672815) (lf 131407143297191) (lf 3342667))) (node (node (node (lf 1433745) (lf 12214902838) (lf 1433745) (lf 1433745)) (lf 3288703013) (lf 129207314784459) (lf 140203907735783)) (node (node (lf 100615985504407) (lf 16644186232) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 46734814781461) (lf 210015244632158)) (node (node (lf 2214846487) (lf 136355146301546) (lf 2214846487) (lf 2214846487)) (lf 103916399648923) (lf 14967070927) (lf 3408169)) (node (lf 810742502202318980) (lf 1441185969645944864) (lf 1117024664621465768) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (lf 6715398561535624495238) (lf 5167947843) (lf 1062978719843958954)) (node (node (lf 1812111379) (lf 10201653272) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 14832771277) (lf 1657386792662171728)) (node (node (lf 828750302635278472) (lf 128654135607336) (lf 828750302635278472) (lf 828750302635278472)) (lf 846777897163456660) (lf 189124053729304) (lf 3227907)) (node (lf 2214846493) (lf 4094074925) (lf 876643) (lf 3408183))) (node (node (node (lf 1122439) (lf 3506553) (lf 1122439) (lf 1122439)) (lf 128105521160329) (lf 13893165251) (lf 132507057873101)) (node (node (lf 46731190509587) (lf 15704580202) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 14027448523) (lf 9445818464107210014896)) (node (node (lf 120409073901723) (lf 126456051843126) (lf 120409073901723) (lf 120409073901723)) (lf 855785096552530086) (lf 999920078253801626) (lf 3162383)) (node (lf 87650737709102135901454371) (lf 4228341791) (lf 195720318058532) (lf 3178821))) (node (node (node (lf 1417349) (lf 3506559) (lf 1417349) (lf 1417349)) (lf 129204227498147) (lf 127556637982856) (lf 61030076833871)) (node (node (lf 117110136348821) (lf 12483436602) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 16174948557) (lf 17181909176)) (node (node (lf 10537361557) (lf 136353669906516) (lf 10537361557) (lf 10537361557)) (lf 1116994424628740264) (lf 121510733455565) (lf 3195163)) (node (lf 3020234789) (lf 105015911309471) (lf 1071984270166769830) (lf 3244369))) (node (node (node (lf 1695879) (lf 14228168788) (lf 1695879) (lf 1695879)) (lf 7315234853) (lf 129207314768067) (lf 140203907735727)) (node (node (lf 10671546515) (lf 98966247473176) (lf 10671546515) (lf 10671546515)) (lf 12550824083) (lf 121510330671253) (lf 141304358887647)) (node (node (lf 4228112411) (lf 139654620758136) (lf 4228112411) (lf 4228112411)) (lf 105015911211163) (lf 140202699612319) (lf 3162411)) (node (lf 56628003282983) (lf 175926021586976) (lf 13355938164705535475786) (lf 3457381)))) (node (node (node (node (lf 873787397950718084) (lf 3539313) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486322024707295297670) (lf 13758931139) (lf 7584194667)) (node (node (lf 3422773267) (lf 12080701492) (lf 3422773267) (lf 3422773267)) (lf 7449468971) (lf 8707854109071898132676) (lf 1657386792661942320)) (node (node (lf 50031738724379) (lf 100067638165556) (lf 50031738724379) (lf 50031738724379)) (lf 11437260579116744491030) (lf 52232909905995) (lf 3350935)) (node (lf 270365) (lf 499741) (lf 15772475619) (lf 3359035))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 14027382981) (lf 130307833036972)) (node (node (lf 46732801187861) (lf 16644104312) (lf 46732801187861) (lf 46732801187861)) (lf 7583703087) (lf 14966972619) (lf 9445818463007429755056)) (node (node (lf 981886983952629915) (lf 139650191573046) (lf 981886983952629915) (lf 981886983952629915)) (lf 855784546461073558) (lf 6241869909) (lf 3293455)) (node (lf 11476983971) (lf 8523341879) (lf 13208364209366475784230) (lf 3162439))) (node (node (node (lf 918828892453732484) (lf 1187973) (lf 918828892453732484) (lf 918828892453732484)) (lf 129205167055019) (lf 58829979623499) (lf 69826438291535)) (node (node (lf 7822230220957885309060) (lf 14630920282) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959873587) (lf 5704933395) (lf 25502253148)) (node (node (lf 12684894365) (lf 131956025983066) (lf 12684894365) (lf 12684894365)) (lf 33539064487979) (lf 1826911) (lf 3522845)) (node (lf 95119098552483) (lf 140200551833775) (lf 132506789404841) (lf 3211609))) (node (node (node (lf 927837191354318982) (lf 15436128358) (lf 927837191354318982) (lf 927837191354318982)) (lf 12684992683) (lf 5436448843) (lf 140203773485263)) (node (node (lf 1253401) (lf 119856968712216) (lf 1253401) (lf 1253401)) (lf 1387141674136125476) (lf 14295793812) (lf 140754603065566)) (node (lf 86441664369572614550798358) (lf 855787295844221082) (lf 778333) (lf 3309867)) (node (lf 88858040197222780681601030) (lf 5033730115) (lf 131407546245347) (lf 3424615))))) (node (node (node (node (node (lf 548899) (lf 3441003) (lf 548899) (lf 548899)) (lf 100617059377319) (lf 13624713411) (lf 131407411962059)) (node (node (lf 663569) (lf 16643981317) (lf 663569) (lf 663569)) (lf 12684992677) (lf 7315628109) (lf 9372026984762366017710)) (node (node (lf 84122774184073) (lf 139648178307096) (lf 84122774184073) (lf 84122774184073)) (lf 101716973740181) (lf 1818774) (lf 17249059064)) (node (lf 10671579287) (lf 4094124085) (lf 6376005665) (lf 3309873))) (node (node (node (lf 1220741) (lf 3506547) (lf 1220741) (lf 1220741)) (lf 10920688686960707141640) (lf 1630279) (lf 7315742797)) (node (node (lf 12013707411) (lf 14227767303) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 7449747535) (lf 141303419363537)) (node (node (lf 102815008792731) (lf 128654940913716) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579116744491030) (lf 12765570287405265141786) (lf 3383707)) (node (lf 2617548835) (lf 103916332548268) (lf 1053968771877191842) (lf 3350935))) (node (node (node (lf 630801) (lf 3506557) (lf 630801) (lf 630801)) (lf 58827831861283) (lf 15637995657) (lf 62129856929839)) (node (node (lf 117108257235091) (lf 11274616849) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849709) (lf 8781650092566125297862) (lf 1859763)) (node (node (lf 6241361947) (lf 131953878499386) (lf 6241361947) (lf 6241361947)) (lf 136901614297257) (lf 6241869909) (lf 3227925)) (node (lf 8338730055520019054755) (lf 69823216705591) (lf 131407277777063) (lf 3195211))) (node (node (node (lf 647215) (lf 12080021509) (lf 647215) (lf 647215)) (lf 3288703019) (lf 120410416455883) (lf 140203907735787)) (node (node (lf 10256632915856606773254) (lf 16107044881) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12550840499) (lf 5704933397) (lf 208914457788476)) (node (node (lf 8117414157133615939732) (lf 136354877866086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 8523603999) (lf 3309861)) (node (lf 774711505958748292) (lf 1144019321196232862) (lf 136905372803241) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (lf 127005338427555) (lf 15235375299) (lf 1071986469458690250)) (node (node (lf 1712273) (lf 1187847) (lf 1712273) (lf 1712273)) (lf 1433647) (lf 14832738507) (lf 9372022478413690945710)) (node (node (lf 720660063086346376) (lf 116559507521576) (lf 720660063086346376) (lf 720660063086346376)) (lf 846777897163571348) (lf 991317) (lf 3187075)) (node (lf 14966579351) (lf 4094124085) (lf 1585318752055590944) (lf 3473717))) (node (node (node (lf 188423) (lf 3424633) (lf 188423) (lf 188423)) (lf 101716705222823) (lf 1695943) (lf 7584194605)) (node (node (lf 801725406134829203) (lf 15435874311) (lf 801725406134829203) (lf 801725406134829203)) (lf 16040452267) (lf 6375989319) (lf 141303419314385)) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (lf 105015642841239) (lf 122610245001371) (lf 3260685)) (node (lf 2886000675) (lf 1564735) (lf 195720318304292) (lf 3473729))) (node (node (node (lf 1417361) (lf 3408255) (lf 1417361) (lf 1417361)) (lf 102816082665643) (lf 127557309087940) (lf 69826572574799)) (node (node (lf 99516339658901) (lf 12214255633) (lf 99516339658901) (lf 99516339658901)) (lf 1080961229026328720) (lf 7583965261) (lf 141303956185273)) (node (node (lf 6241624093) (lf 126458065109076) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 761933) (lf 3424537)) (node (lf 3020202019) (lf 69823216672799) (lf 1071984270166999238) (lf 3490125))) (node (node (node (lf 1695889) (lf 12482723845) (lf 1695889) (lf 1695889)) (lf 4094042157) (lf 120410416439491) (lf 132507192058063)) (node (node (lf 10671562903) (lf 17046683665) (lf 10671562903) (lf 10671562903)) (lf 12282388643) (lf 6241820741) (lf 210015244632126)) (node (node (lf 4228128799) (lf 139653681234026) (lf 4228128799) (lf 4228128799)) (lf 103916399583387) (lf 17114587355) (lf 3424553)) (node (lf 1368103) (lf 175926021685296) (lf 1925227) (lf 3375461)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 5704818755) (lf 1071985919098699946)) (node (node (lf 3422724115) (lf 11274616839) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 14832738501) (lf 1657386792662171696)) (node (node (lf 828750302635262088) (lf 131952670539816) (lf 828750302635262088) (lf 828750302635262088)) (lf 1499191) (lf 1794139) (lf 3260675)) (node (lf 2214846489) (lf 4094074909) (lf 811075) (lf 3424567))) (node (node (node (lf 1237127) (lf 3539321) (lf 1237127) (lf 1237127)) (lf 6789194545579406164104) (lf 127007486173379) (lf 132507057873069)) (node (node (lf 46732801122323) (lf 16107044871) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 14027448519) (lf 8892402629997261095088)) (node (node (lf 120409073868947) (lf 128655075131446) (lf 120409073868947) (lf 120409073868947)) (lf 855785096552530070) (lf 120960977551514) (lf 3211535)) (node (lf 11208532131) (lf 8523341883) (lf 1892455) (lf 3195205))) (node (node (node (lf 1417373) (lf 3539327) (lf 1417373) (lf 1417373)) (lf 129205167038635) (lf 127557309087880) (lf 61030076833839)) (node (node (lf 6641530511650192507012) (lf 14227767313) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959857203) (lf 1080978823360118928) (lf 16712007864)) (node (node (lf 12684861595) (lf 139652204838996) (lf 12684861595) (lf 12684861595)) (lf 1116994424628641944) (lf 121510733455517) (lf 3244315)) (node (lf 3557105701) (lf 140200551866551) (lf 1071983720075411622) (lf 3342673))) (node (node (node (lf 1433759) (lf 14630469637) (lf 1433759) (lf 1433759)) (lf 7315365933) (lf 981897982156300482) (lf 140203773485287)) (node (node (lf 12282159251) (lf 100065759117336) (lf 12282159251) (lf 12282159251)) (lf 6863008549520194945170) (lf 14765695172) (lf 141304358887615)) (node (lf 6375596059) (lf 102816351084699) (lf 17114587343) (lf 3195179)) (node (lf 56628540153895) (lf 175925887369248) (lf 13355938164705535475754) (lf 3539301)))) (node (node (node (node (lf 172037) (lf 3359091) (lf 172037) (lf 172037)) (lf 1384489) (lf 14295802051) (lf 62129722712109)) (node (node (lf 5570256915) (lf 12214255623) (lf 5570256915) (lf 5570256915)) (lf 4228243495) (lf 1695823) (lf 1657386792527724592)) (node (node (lf 50031738740763) (lf 102266661453876) (lf 50031738740763) (lf 50031738740763)) (lf 1396149973036711974) (lf 12765570287955625001034) (lf 3416479)) (node (lf 270361) (lf 4094074925) (lf 15504007363) (lf 3391803))) (node (node (node (lf 11342651529) (lf 3391869) (lf 11342651529) (lf 11342651529)) (lf 8560118009301034107016) (lf 15637995717) (lf 131957301805228)) (node (node (lf 83417800140907063963435012) (lf 17046683655) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288703017) (lf 16040714443) (lf 811091)) (node (node (lf 1286173) (lf 116560715481146) (lf 1286173) (lf 1286173)) (lf 101717107974313) (lf 6241869901) (lf 3326223)) (node (lf 12013854883) (lf 8523341871) (lf 1612345298024710182) (lf 3211591))) (node (node (node (lf 253969) (lf 10200743941) (lf 253969) (lf 253969)) (lf 129205167022243) (lf 58829979639883) (lf 69826438291503)) (node (node (lf 1237015) (lf 15435874321) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 6107586627) (lf 25502253116)) (node (node (lf 14832378013) (lf 136354072559706) (lf 14832378013) (lf 14832378013)) (lf 11584834534455804051498) (lf 6376087631) (lf 3359007)) (node (lf 99517145063587) (lf 140200551833759) (lf 16712016103) (lf 3359067))) (node (node (node (lf 1187857) (lf 15704342533) (lf 1187857) (lf 1187857)) (lf 15906218155) (lf 5167996997) (lf 140203773485231)) (node (node (lf 18143619768341) (lf 126454038577176) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674136125460) (lf 120960574849172) (lf 140754603065534)) (node (lf 10805829787) (lf 855787295844155546) (lf 6376104017) (lf 3326251)) (node (lf 88859811084653856798556166) (lf 5570601027) (lf 131407546245323) (lf 3457383))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457387) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 15235326147) (lf 131407411962027)) (node (node (lf 1187977) (lf 16644087928) (lf 1187977) (lf 1187977)) (lf 15906218149) (lf 100344827939109294114947140) (lf 8855513644349823500462)) (node (node (lf 101715094462613) (lf 98967321215016) (lf 101715094462613) (lf 101715094462613)) (lf 99517816152213) (lf 1622166) (lf 17249059056)) (node (lf 12819095707) (lf 499771) (lf 761889) (lf 3375413))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (lf 1333088032240467976) (lf 1468216364241534982) (lf 925805)) (node (node (lf 10403111059) (lf 14228185172) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 5302214727) (lf 141303419347177)) (node (node (lf 120407194837147) (lf 131953475846196) (lf 120407194837147) (lf 120407194837147)) (lf 101717107957927) (lf 122610379350219) (lf 3178765)) (node (lf 2885984291) (lf 103916332548252) (lf 7315677221) (lf 3375425))) (node (node (node (lf 368669) (lf 3539325) (lf 368669) (lf 368669)) (lf 10994520702001000833058) (lf 15638077637) (lf 69826572574823)) (node (node (lf 99516339626131) (lf 11275477032) (lf 99516339626131) (lf 99516339626131)) (lf 132503030849705) (lf 1712209) (lf 1851570)) (node (node (lf 4093911069) (lf 136351925076026) (lf 4093911069) (lf 4093911069)) (lf 136901614297241) (lf 6241869901) (lf 3277077)) (node (lf 1351717) (lf 69823216705583) (lf 131407143526567) (lf 3244363))) (node (node (node (lf 9961593105864873607174) (lf 12080685108) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3020251173) (lf 129206509478091) (lf 132507192090831)) (node (node (lf 100615582834835) (lf 16107315312) (lf 100615582834835) (lf 100615582834835)) (lf 12148170915) (lf 51132995625029) (lf 2089087)) (node (node (lf 1302559) (lf 139653412798566) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 69825364451407) (lf 3227943)) (node (lf 810740302977712260) (lf 1144019320927797406) (lf 16175145129) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3342703) (lf 1204359) (lf 1204359)) (lf 127005875298467) (lf 1017924579749298371) (lf 1071986469458690218)) (node (node (lf 1204243) (lf 1187975) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 15906480331) (lf 1974385)) (node (node (lf 828750302635278484) (lf 119858042454056) (lf 828750302635278484) (lf 828750302635278484)) (lf 828761849185206420) (lf 696345) (lf 3195139)) (node (lf 14966841503) (lf 4094124077) (lf 1859683) (lf 3522869))) (node (node (node (lf 319495) (lf 3449251) (lf 319495) (lf 319495)) (lf 101716168335497) (lf 15503843527) (lf 893005)) (node (node (lf 1220629) (lf 15436144742) (lf 1220629) (lf 1220629)) (lf 12819226791) (lf 7449731143) (lf 141303419314353)) (node (node (lf 102815008776339) (lf 116560447045686) (lf 102815008776339) (lf 102815008776339)) (lf 100617327796375) (lf 122060556427466) (lf 3293453)) (node (lf 3422871587) (lf 4228341815) (lf 195719646969892) (lf 3522881))) (node (node (node (lf 1679505) (lf 3441023) (lf 1679505) (lf 1679505)) (lf 129204361732267) (lf 114362498449544) (lf 69826572574767)) (node (node (lf 117108525703317) (lf 12215001142) (lf 117108525703317) (lf 117108525703317)) (lf 1080961228892078224) (lf 12396716465226540220432) (lf 17181909224)) (node (node (lf 85837127663781805736280084) (lf 128657088397396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614182553) (lf 761885) (lf 3490073)) (node (lf 3557072931) (lf 96114251522628260181950494) (lf 1071984270166999206) (lf 3178833))) (node (node (node (lf 1302663) (lf 12483338298) (lf 1302663) (lf 1302663)) (lf 7315267629) (lf 129206509461699) (lf 132507192058031)) (node (node (lf 12282175639) (lf 17046839422) (lf 12282175639) (lf 12282175639)) (lf 12282388627) (lf 51132995510293) (lf 210015244501054)) (node (node (lf 6375612447) (lf 136355548954736) (lf 6375612447) (lf 6375612447)) (lf 105015911276715) (lf 14967070879) (lf 3457321)) (node (lf 30239321546787) (lf 175926021685280) (lf 61030211084331) (lf 3391845)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (lf 8486322021408760414342) (lf 5704884293) (lf 1941613)) (node (node (lf 5570207763) (lf 11275395112) (lf 5570207763) (lf 5570207763)) (lf 3154468903) (lf 15906480325) (lf 13577312605488510795824)) (node (node (lf 1269787) (lf 136350717116456) (lf 1269787) (lf 1269787)) (lf 34638307680295) (lf 51133398278219) (lf 3293443)) (node (lf 270367) (lf 499765) (lf 811043) (lf 3473719))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (lf 8560081976655523119240) (lf 15503777987) (lf 131957302051020)) (node (node (lf 29139004497941) (lf 16107233392) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 14966989007) (lf 9445818464107209818288)) (node (node (lf 837756402579759250) (lf 131953610063926) (lf 837756402579759250) (lf 837756402579759250)) (lf 828762948696850582) (lf 122060489179290) (lf 3244303)) (node (lf 11476967587) (lf 4228309039) (lf 1612349146651181126) (lf 3227973))) (node (node (node (lf 1679517) (lf 1106053) (lf 1679517) (lf 1679517)) (lf 102816082649251) (lf 127557309071496) (lf 69826438324303)) (node (node (lf 7822122132367603810436) (lf 14228267092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187619) (lf 6107603027) (lf 140754200363192)) (node (node (lf 14832345243) (lf 126458467762266) (lf 14832345243) (lf 14832345243)) (lf 1116994424494424216) (lf 121510666272924) (lf 3277083)) (node (lf 3557138469) (lf 140200551866543) (lf 136905372803303) (lf 3277139))) (node (node (node (lf 1695903) (lf 14630821978) (lf 1695903) (lf 1695903)) (lf 11879686315) (lf 1053955576194228418) (lf 131407411994831)) (node (node (lf 12282224791) (lf 102264782405656) (lf 12282224791) (lf 12282224791)) (lf 1482805) (lf 120960574849172) (lf 141304358756543)) (node (lf 6375596055) (lf 7010609527555859234970) (lf 17114587295) (lf 3244331)) (node (lf 56628540137507) (lf 1597507) (lf 13355938164705535279146) (lf 3359079)))) (node (node (node (node (lf 303109) (lf 3391859) (lf 303109) (lf 303109)) (lf 26940786663461) (lf 117111747289283) (lf 893035)) (node (node (lf 82814444134824463330082835) (lf 12214919222) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468967) (lf 5436465227) (lf 141303419363565)) (node (node (lf 50031738707987) (lf 116560312827956) (lf 50031738707987) (lf 50031738707987)) (lf 1396149973036711958) (lf 12765570287955625000986) (lf 3449251)) (node (lf 88521290514576) (lf 4094074909) (lf 15504007331) (lf 3440955))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1400875) (lf 13356277897) (lf 1957999)) (node (node (lf 83418980732527781374738436) (lf 17046757502) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7583703085) (lf 14966972615) (lf 811059)) (node (node (lf 2214830107) (lf 119859250413626) (lf 2214830107) (lf 2214830107)) (lf 101717107974297) (lf 761947) (lf 3424531)) (node (lf 15235080355) (lf 8523341855) (lf 13208364209366475784230) (lf 3227975))) (node (node (node (lf 385041) (lf 10201636888) (lf 385041) (lf 385041)) (lf 837765199746654370) (lf 58829979607107) (lf 110620845065368920025317422)) (node (node (lf 30238650343447) (lf 15436226662) (lf 30238650343447) (lf 30238650343447)) (lf 3691405331) (lf 6107586579) (lf 25502122044)) (node (node (lf 12684861589) (lf 139652607492186) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051482) (lf 8523604059) (lf 3391779)) (node (lf 99517413499043) (lf 860289795624386718) (lf 136904835915945) (lf 3391835))) (node (node (node (lf 139273) (lf 15704563818) (lf 139273) (lf 139273)) (lf 11879686309) (lf 6241755211) (lf 140203773452495)) (node (node (lf 1677910037) (lf 128653061865496) (lf 1677910037) (lf 1677910037)) (lf 1387137825643986964) (lf 120960574849172) (lf 140754602934462)) (node (lf 10805829783) (lf 846779546229620890) (lf 6376103969) (lf 3178801)) (node (lf 96218610196643) (lf 5570650179) (lf 131407546245291) (lf 3539303))))) (node (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (lf 127005875314855) (lf 13624729795) (lf 131407411765419)) (node (node (lf 1319057) (lf 17046683653) (lf 1319057) (lf 1319057)) (lf 15906349229) (lf 14027432139) (lf 9372026984762365821102)) (node (node (lf 101715094462601) (lf 100066832859176) (lf 101715094462601) (lf 101715094462601)) (lf 103916265447573) (lf 14899789974) (lf 17249009904)) (node (lf 14966579355) (lf 33539064504365) (lf 6241787937) (lf 3391797))) (node (node (node (lf 1613957) (lf 3375481) (lf 1613957) (lf 1613957)) (lf 1333091880732508168) (lf 1630403) (lf 7584194637)) (node (node (lf 12013723795) (lf 14630469639) (lf 12013723795) (lf 12013723795)) (lf 11745452199) (lf 6375989323) (lf 141303419347153)) (node (node (lf 102814874558611) (lf 136351522422836) (lf 102814874558611) (lf 102814874558611)) (lf 105015777091751) (lf 122610379350171) (lf 3195149)) (node (lf 3422855203) (lf 103916332482716) (lf 6644342821) (lf 3408193))) (node (node (node (lf 9887797121271134814212) (lf 3359103) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 10994736874783114616866) (lf 14027366537) (lf 62129856897103)) (node (node (lf 117108525670547) (lf 12080021521) (lf 117108525670547) (lf 117108525670547)) (lf 132503030833321) (lf 5436465229) (lf 2039929)) (node (node (lf 6241394717) (lf 139650460008506) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 6241869853) (lf 3211543)) (node (lf 29139809902627) (lf 69823216705567) (lf 127008828350631) (lf 3293515))) (node (node (node (lf 1302673) (lf 12214255621) (lf 1302673) (lf 1302673)) (lf 7315234859) (lf 129206375243971) (lf 132507192090799)) (node (node (lf 10268893331) (lf 16643981329) (lf 10268893331) (lf 10268893331)) (lf 12148170899) (lf 51132995624981) (lf 69826438225983)) (node (node (lf 2214846491) (lf 131957099724906) (lf 2214846491) (lf 2214846491)) (lf 103916399648939) (lf 69825364451359) (lf 3309863)) (node (lf 810742502000967812) (lf 4228358177) (lf 16712016041) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 1613893) (lf 1071986469458493610)) (node (node (lf 1543675923) (lf 10200743943) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 14027432133) (lf 62129856716849)) (node (node (lf 828746454143238280) (lf 126455112319016) (lf 828746454143238280) (lf 828746454143238280)) (lf 846776247694688404) (lf 991257) (lf 3219847)) (node (lf 1318945) (lf 4094124061) (lf 843875) (lf 3359031))) (node (node (node (lf 581639) (lf 3473785) (lf 581639) (lf 581639)) (lf 128105521160359) (lf 1892551) (lf 892973)) (node (node (lf 29138736029715) (lf 15704342535) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 7449862223) (lf 9445818464107210014928)) (node (node (lf 120407194820755) (lf 119858981978166) (lf 120407194820755) (lf 120407194820755)) (lf 105015642742935) (lf 122060556427418) (lf 3326221)) (node (lf 6644129827) (lf 4228341807) (lf 1603340847549022244) (lf 3547567))) (node (node (node (lf 1286277) (lf 3473791) (lf 1286277) (lf 1286277)) (lf 102815948431523) (lf 1044949476048404616) (lf 69826438324327)) (node (node (lf 117110136316053) (lf 12482723857) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 16174948559) (lf 140754200363192)) (node (node (lf 10805813403) (lf 131955623329876) (lf 10805813403) (lf 10805813403)) (lf 833265998702641304) (lf 6241820701) (lf 3162395)) (node (lf 29140078370853) (lf 105015911309487) (lf 1044962122311188646) (lf 3211601))) (node (node (node (lf 1433735) (lf 14227767301) (lf 1433735) (lf 1433735)) (lf 4094009381) (lf 129207314800843) (lf 140203907735759)) (node (node (lf 100615985488019) (lf 92369177608216) (lf 100615985488019) (lf 100615985488019)) (lf 12550824099) (lf 12544200348022960848916) (lf 1720444884026638398)) (node (node (lf 2080595991) (lf 139654083887216) (lf 2080595991) (lf 2080595991)) (lf 105015911276699) (lf 140202699612367) (lf 3522857)) (node (lf 56627600613411) (lf 1441185969645944864) (lf 61030076801067) (lf 3424613)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (lf 8486322024707362447494) (lf 11953868503918561476612) (lf 7584194667)) (node (node (lf 1812127763) (lf 12080021511) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 15906611405) (lf 13577312605488510795824)) (node (node (lf 50029859676187) (lf 139649252048936) (lf 50029859676187) (lf 50029859676187)) (lf 34638307581975) (lf 51133398278171) (lf 3326211)) (node (lf 2214830105) (lf 499757) (lf 7181492323) (lf 3522871))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (lf 8560118005452542083208) (lf 15503843527) (lf 131957302050988)) (node (node (lf 46732801155093) (lf 16643981319) (lf 46732801155093) (lf 46732801155093)) (lf 3288719401) (lf 13893198023) (lf 9445818464106941382832)) (node (node (lf 981871590655615122) (lf 136351656640566) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552431766) (lf 1810525) (lf 3260687)) (node (lf 15235063971) (lf 4228309023) (lf 1612349146651181094) (lf 3342661))) (node (node (node (lf 1679533) (lf 1187845) (lf 1679533) (lf 1679533)) (lf 129204361715875) (lf 1663051) (lf 69826438324271)) (node (node (lf 7822230220957683957892) (lf 14630469649) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187603) (lf 5704933443) (lf 7315628093)) (node (node (lf 10805813397) (lf 128657491050586) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 121510263619740) (lf 3490077)) (node (lf 88253503491431971867082756) (lf 140200551866527) (lf 16175145191) (lf 3424597))) (node (node (node (lf 1695919) (lf 15435874309) (lf 1695919) (lf 1695919)) (lf 11611234469) (lf 1679437) (lf 131407411994799)) (node (node (lf 6715326495144419672198) (lf 116558433779736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 33538661834789) (lf 14765695124) (lf 140203773386943)) (node (lf 6375858207) (lf 855787295844221098) (lf 1144036915530023070) (lf 3260715)) (node (lf 56628540203047) (lf 4765294659) (lf 13355929156955920744490) (lf 3408231)))) (node (node (node (node (lf 565253) (lf 3424627) (lf 565253) (lf 565253)) (lf 26940786647049) (lf 14295867589) (lf 7315742797)) (node (node (lf 10134659219) (lf 12482723847) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 5436465223) (lf 141303419363561)) (node (node (lf 10404224882845128286226) (lf 119858847760436) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1396146124410372118) (lf 12765570287955624935450) (lf 3482023)) (node (lf 88521290481808) (lf 103916399665325) (lf 15772442819) (lf 3522875))) (node (node (node (lf 237585) (lf 3441021) (lf 237585) (lf 237585)) (lf 58827831877675) (lf 15638077639) (lf 62129856929895)) (node (node (lf 86321931657363) (lf 10200743953) (lf 86321931657363) (lf 86321931657363)) (lf 7583703081) (lf 16040714439) (lf 679987)) (node (node (lf 1946378261) (lf 126456320278586) (lf 1946378261) (lf 1946378261)) (lf 136901614297269) (lf 6241869853) (lf 3178773)) (node (lf 12013887651) (lf 34638576148527) (lf 128108608643271) (lf 3342663))) (node (node (node (lf 647185) (lf 11274616837) (lf 647185) (lf 647185)) (lf 1053937981860438178) (lf 12175256455500821782594) (lf 110621361578709332567638062)) (node (node (lf 30238650327059) (lf 15704342545) (lf 30238650327059) (lf 30238650327059)) (lf 3959840787) (lf 12470404363979179180050) (lf 208914457788476)) (node (node (lf 14832345237) (lf 128658296356966) (lf 14832345237) (lf 14832345237)) (lf 11584834534455803985946) (lf 6376087583) (lf 3178789)) (node (lf 99517413531813) (lf 1144019321196298414) (lf 15638257833) (lf 3490139))) (node (node (node (lf 270353) (lf 16107044869) (lf 270353) (lf 270353)) (lf 12685025453) (lf 5436448837) (lf 140203773452463)) (node (node (lf 1677910025) (lf 131951596797976) (lf 1677910025) (lf 1677910025)) (lf 11363464594523139899412) (lf 14966907031) (lf 140203706269886)) (node (lf 12819112095) (lf 855786745484361882) (lf 778321) (lf 3211569)) (node (lf 100616656707747) (lf 6644392003) (lf 130307900334283) (lf 3359083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x54409a806700b1 0x13e24b9c0230142 0x32427c4975819e 0x25e610385ce92ef) (w 0x16ea4bdc0ed0a09 0x100c305497d8846 0x1c7441f497f880a 0x1924c1c6d91303)) (q (w 0x20dc39949858e66 0x261e00280650e1a 0x14024c4c1f503ee 0xe5436d498b885e) (w 0x1baa4c7c625131b 0x1b0c4bc49918786 0x264e2b7852c92f3 0x20d43e6499588de))) (q (q (w 0x21243c749978e62 0x266e18d88271333 0x11c38488350e49 0x624cfc005133b) (w 0x18424d0c59f0b42 0x124d1c59f08e2 0x18fc2db47098e12 0x11c3878726934b)) (q (w 0x70a4d3c7330e4f 0x123402c49a9855a 0x26ae3068613050e 0x26b617782f10031) (w 0x267600281d51339 0xc6a4d7c5990d89 0x1c7c3f849b183e6 0x26ce41785a90fe3)))) (q (q (q (w 0xde24dac1330a5d 0x2b417e49b782c2 0xf5c2ba86fe9373 0x1fee40b87fa9377) (w 0xc6c2db89bd8f2a 0x270641e8828937f 0xda429749c38fda 0x271e2468532938b)) (q (w 0x1be24e4c59d0031 0xac403c49cb8e02 0x1ffe42487fe939b 0x26342f889cf9072) (w 0x17c24e8c5910c3a 0x184a4e9c5910c3a 0x17742e749d58cc2 0x185c2f949d78402))) (q (q (w 0x96c30949d98b22 0x273625f89cc93b7 0x27763e088350f61 0xc724efc28d0489) (w 0x1e4c17d83ed01f6 0x1c8c38e87850f4a 0x3ee1688847109a 0x1c3c38685930009)) (q (w 0x122c24b86108e1f 0x16aa4f0c1610aaa 0x21243fa49e38b1e 0x279e2dd878513cb) (w 0x27a616881f305fa 0x27ae169838b05f1 0x1d543bbc8090eed 0x27be217850493db))))) (q (q (q (q (w 0x27c6170833f0669 0x1e1a4f9c4d510dd 0x20943de49c19382 0x173a4fac7350f7b) (w 0x20b442649f7885e 0x27ee211850493f3 0xd6c3ccc7230f31 0x1d96412876493fb)) (q (w 0x27fe17682eb0031 0x16b2500c817105d 0x1c6c3f68a038b1e 0x14f436e4a059052) (w 0x28262b58508940f 0x282e415882d1025 0x1e2a506c849108d 0xd243694a0f8fe2))) (q (q (w 0x1e36390878c9423 0x1422509c4710a69 0x28043b64a158ada 0x285e2ae86ec9403) (w 0x1bb250cc9990f09 0x20ec36e4a1b8ab2 0x20ea50ec53d0e36 0x19a437d4a1f907a)) (q (w 0x288e23785349443 0x212440d4a258ad2 0x1db2513c6c10f0a 0xe1436e4a298e3e) (w 0xb8419f83329457 0x20bc3fd85b6945b 0x1c8c4078692945f 0x211c3764a31908e)))) (q (q (q (w 0x28d63c28a338e46 0x1d4251bc62513c5 0x4843998751906e 0x12bc375473380ca) (w 0x179c5084a398dda 0x1c7441586c89477 0x20ac41687a8947b 0x290641386c8947f)) (q (w 0x29164238a438e46 0x20d43a74a478dd6 0x292652286ec8e9f 0x1e92525c71d1055) (w 0x13ca526c78f1092 0x193c2de4a4f883e 0x294e2f086cc94a3 0x1d324fcc9f90dd5))) (q (q (w 0x20f43f6474d8fd2 0x295e52286e894ab 0x1ba252cc83d0f0d 0x29643d34a5b8946) (w 0x297e19f86d094bb 0xfb2530c5d50d99 0xab403c4a638f4e 0x299e21785ca94cb)) (q (w 0x15cc534c67d0df1 0x29b652a876894d7 0x29be17483d306f1 0x16da538c2070b99) (w 0x16ea539c58f0c8a 0x163c2da4a758b1e 0x1e2253cc64514ef 0x745014a7b9302)))))) (q (q (q (q (q (w 0x29ec36e4a7d803e 0x2a062f386d294ff 0x28343f54a838686 0x1dae416876a950b) (w 0x1dba543c6590dd1 0x1fd453a476f8e42 0xdfa520ca410e46 0x189436c4a898266)) (q (w 0x2a3653e88769517 0x1832547c1330a69 0xe2c1ae4a918d86 0x19438c873a9527) (w 0x296e2508a5a8e77 0x1b6a54ac38506b9 0x2a661c28a978c4a 0x1faa54dc5e30e09))) (q (q (w 0xd2c3694a9d93ca 0x2a861a586d0953f 0x281a551c3b90dd9 0x283c1804aa5872a) (w 0x2aa633189ca954f 0x20e2555c5db1519 0x2abe36c8aad941a 0x1b22558c34b0d9d)) (q (w 0x2ad638d8ab39052 0x21ea55bc3b90dd5 0x7ac2e94ab98c3a 0x1e1e55a87869577) (w 0x172a55ac63d14ad 0x10ac2834abd8cd6 0x2b062ac8aa2957f 0x1c7c561c82f0d91)))) (q (q (q (w 0x175c2e6471f8eda 0x2b1621685ca8edb 0x842563c4930841 0x10d42e585cf0cda) (w 0x10dc55e4ac9802e 0x2b2e05380f6957b 0x20e439188471321 0x14c1d14acd8dba)) (q (w 0x122421043a3874a 0x20d43e043a58806 0x117422c899e8f83 0x147428d8119023a) (w 0x202a567c23f0486 0x19432e87390fc2 0x2b4e4c187ee95a3 0x2dc17d4ad58b52))) (q (q (w 0x2b661ca86dc95af 0x20ec56dc61d0db1 0x1c2c3844add8e36 0x1c2e4c1882a8e13) (w 0x11a415c6b311c9 0x177c2e547258e4a 0x2b7e1c183ec9307 0xfc2570c0b505f5)) (q (w 0x2632571c195076e 0xb4418e4ae58c3a 0x9bc13483f295cf 0x117c38c87c895d3) (w 0x269c03247198ef6 0x269e0cd83f28ef7 0x16a2386c8370e19 0x1e4a575c5910c2e))))) (q (q (q (q (w 0xe041844aed93f2 0x2bc630e86da95df 0x164430f84150b51 0xb9417380188c3f) (w 0x2bd60f985ba95e7 0x14dc57bc40f09f5 0x2bee2a486d895f3 0xfaa57ec3ad0639)) (q (w 0x193c2db4aff843a 0xcfc17083089603 0x26064c087ee9607 0x2bc2582c21d0d25) (w 0x1fbc2d54b079302 0x16d2584c83f0e3a 0x1fac2d54b0b8c9e 0x1eb2586c8470e46))) (q (q (w 0x1eb61f687218e42 0x168c3624b0f90a6 0x2c4e1d98a169623 0x14b258ac4750a69) (w 0x16442d54b1788ea 0x1c6c3f685aa9633 0x8342e747ed9052 0x2c7610685d29637)) (q (w 0x1ba258fc3490d9d 0x18f42da4b218c82 0x2c9615f86929647 0x6fc593c1c10d89) (w 0x2cae15f82269653 0x1b72596c1d31405 0x166c4e44b2f8702 0x23124e4c88d10b2)))) (q (q (q (w 0x542d14b3183e6 0x206c3604b338026 0x2cd6168881b8e46 0x2cde2c781f50b6d) (w 0x2ce602680490aad 0x182a59dc0ed0221 0x23744708b3d8b32 0x1fe259fc6450c82)) (q (w 0x2d0e4268b41905a 0x21343c9c82d0f25 0x2d1e0f985b6968b 0x2d262f388c50b1e) (w 0x23a25a5c0b705f9 0x176c2294b4d8d92 0x22c0428b4f885e 0x10944fa806496a3))) (q (q (w 0x2d4e30a85a893eb 0x1fe438e884d0dd1 0x2d5e32286e896ab 0x234446682e906f1) (w 0x2d6e302837e96b3 0x1b125aec1d313c5 0x103c27c4b5f9666 0xd44067835296c3)) (q (w 0x1342b5855496c7 0x3241874b658092 0x2da60568b6096cf 0xbe25b5c4231645) (w 0x36c4fd4b6d85a2 0x2dbe2f388c493f7 0x23024edc5a113b5 0x165c2da4b718a1e))))))) (q (q (q (q (q (q (w 0xbac3624b738c7e 0x3cc20d80191392 0x216421789ef089a 0x2dd60458085111a) (w 0x4425bbc1d305f1 0x2145bcc0ed068a 0x287c3f24b7b810e 0x15dc293837896fb)) (q (w 0xeac1d988d105d2 0x20e439188470dda 0xea446483950dba 0x19c0258049067e) (w 0x23b42ac853700d6 0x17843824b7f96ca 0x2dfc5c0c6d30da2 0x191452b4b7f96ca))) (q (q (w 0x15645ba88dd1707 0x2dfc47488ed1672 0x28f441f4b7596ca 0x1b225c3c6dd170b) (w 0x1c0c35a4b898e16 0x1b6431e86151717 0x1c6c423883b0dd2 0x22441388290e46)) (q (w 0x23b42ac85370116 0x2dd44728b6516fe 0x2e3655686e896eb 0x2dfc5a64b8f8db2) (w 0x2ab436e4b4d96ea 0x2dfe067811296eb 0x23445c8c2e306f1 0xe041ca83851192)))) (q (q (q (w 0x211c39188390dba 0x1a403383e51546 0x182a5c9c8cd11da 0x21244074b958d12) (w 0x1a44423c847101f 0x15dc2938b92972f 0x156429b806b00ce 0xbe25a6cb4d16ca)) (q (w 0x74c5b2c8450f1a 0x279441c4b938dba 0x191436c8b491733 0x2d4447288dd0c4a) (w 0x163c57a4b9b8bc2 0x1b24312870a95eb 0x1c6c41d86d88e17 0x238433186b4973b))) (q (q (w 0x1c8c41c86d8973f 0x20ec56c4ba18fea 0xe2c36e4ba38e36 0x29fe53f82f8974b) (w 0x21c042834b16fd 0x23a429b8b8696ff 0x26843424ba78702 0x1a444688591392)) (q (w 0x181c23a4ba980d6 0x54099853506fe 0x1c0437f86c51752 0x1340248555174e) (w 0x16a25d3cb4d00d6 0xb8c1d44bab8c4a 0x2e9e0258049174e 0x23945d6c5370e15))))) (q (q (q (q (w 0x268c1b98534975f 0x142c46a4bb188e2 0x2ebe5d788e89767 0x1b125dacb8515b1) (w 0x17ca5d4c1331752 0x2ca412f4bb7939e 0x2322594c0690096 0x2ca41bb82e3176a)) (q (w 0x198c37f4b298a6e 0x2d344748baf1652 0x2ec44d64b29974e 0x216430285fd0d8a) (w 0x18ec5d84baf911a 0x21645d78377135a 0x2d34446804d0096 0x13e420785a8975f))) (q (q (w 0xbec05685911763 0x20fc38e87890fde 0xb8c46483950dc6 0x186429b86c5059e) (w 0x2ea41bc4bb591c2 0x155c5d78bb50d86 0x1c0447286ff0aaa 0x1340248ba71652)) (q (w 0x103c2264b29969a 0x1fbc2da85a90846 0x20fc391871d0fea 0x22c04286d91072) (w 0x2374470863f0c32 0x2c52391c58d1392 0x1c8c5d3c0150266 0x2d3429b806b009a)))) (q (q (q (w 0x1c6c0cd8a628e47 0x1b8c5bf883b1182 0x18241be83810752 0x268409985350c4a) (w 0x216447287070e46 0x2d3429b888d0096 0x1b0c024804d0aae 0x1824597837c94c7)) (q (w 0x21644d081330a6a 0x1b0c5a68537111a 0x2ea6414871b1076 0x2ea45d7cadb11c1) (w 0x14dc414871b1076 0x298c4e588e90d92 0x2ca437983ab169a 0xbec05684f88e37))) (q (q (w 0x1b7441f871d0f12 0x232429a83950806 0xb3c4d682e306de 0x21642ab871b0d8a) (w 0x14dc446804d0092 0x1b6238dcb29169a 0x1c6c2aa471d8c32 0x1f9a38dc04d0092)) (q (w 0x1cd403247e78fd2 0x298e30b8b188e6b 0x20525d4c3b30dd5 0xecc5ac4815902e) (w 0xcc25acc3ab0772 0x8042e64bb58756 0x1acc33088e08403 0x22c04486150c3a)))))) (q (q (q (q (q (w 0x12402685549773 0x2cfe31e8b3e9777 0x1b325decb7b1181 0x36c2814bbf8bb6) (w 0x1eaa5e1c31d1783 0x2d244664bc5902a 0x1fe45ae88c914be 0x2f1e2f388c50fde)) (q (w 0x1fe42da84230a01 0xbcc3624bc9905a 0x2b2c05283789797 0x2f36033888d01ee) (w 0x140a5e7c3ab0dd5 0x3b45b84bd1969a 0x22344ff4b718a06 0x2a409a49ff90b2))) (q (q (w 0x2f56033804917a7 0x2ca65a68b290df9 0x1a425ebc60906fd 0x1c6c4684bd98c4a) (w 0x20ec29b86f91456 0x2d343648829107a 0x540528b1497b7 0x2f6c3318bae97bb)) (q (w 0x1b24414883d1076 0x2ebe5d688e50a6e 0x1e5a5edc58d0b69 0x1e4c18e47978f5e) (w 0x28ac16c8bdf907e 0xd1c2f2823897c3 0x2140f581f3118a 0x1e3a5f1c8dd0112)))) (q (q (q (w 0x2f8c190878f9486 0x2b641c088c9179a 0x23345f088d10dba 0x14dc1f28503170a) (w 0x23945a6806900ce 0x2f42521cbaf175a 0x2332521ca4301b6 0x2ebc4768a430772)) (q (w 0x290c5a6898a9487 0x290c5a68b709487 0x18945d08a789487 0x2e864ff86c496e3) (w 0x2cb25d7c4351392 0x20fc207882d0fde 0x34c4628ad909f2 0x216419f83431192))) (q (q (w 0x1b125e6c8dd0092 0x2f345c04bd185c2 0x2ebe3728b7b175e 0x2f864d084091629) (w 0xb8438d86c5026a 0x2234035804d14be 0x1404033804910b2 0x2eec5a68a4311d2)) (q (w 0x10ec5e686d297c7 0x10044ff86c51392 0x23b45f180d309f2 0x14045bd80f3175e) (w 0x13429b85570a06 0x23a45a6804910b2 0x2f7c56c49ff9486 0x182429a4b7b85a2))))) (q (q (q (q (w 0x2e9c1bf86c5175f 0xfb4526831c979b 0x2f34468838505b2 0x1ac02683e50336) (w 0x2334372806900ce 0x2f7e28180a501b6 0xeac1e18bcd11a1 0x2334035804d17be)) (q (w 0xf725e6c503014a 0x180c37f86f90e36 0x23b43628bdd0a6a 0x3dc56580a5179a) (w 0x1ac0268b7f1182 0x27fc0348067111a 0x290c4748b4d0a06 0x1b4a5bfcbbb1672))) (q (q (w 0x10ec11a8bcd869e 0x2f742cc81e70432 0x140c00985010d8a 0x13407b809f09f2) (w 0x12c42c888d00d6 0x224042806900ce 0x2f843624bdf8a06 0x1be431e8bc697c3)) (q (w 0x23a45a6871b0d9a 0x1c8c415471b9486 0x1c6c476868b1736 0x187436c883f105a) (w 0x4d446e88e10c72 0x1b145f089c91342 0x1ac0268bdf01ce 0x12c0248859111a)))) (q (q (q (w 0x22c044806900ce 0x140c59c8b7f0a02 0x23a44ff88cd169a 0x1c6e29b8bbb1486) (w 0x23b4391c3b916f5 0x101c29a836f1652 0x140442c888d135a 0x23345a6850301b6)) (q (w 0x1bfa415c5371776 0xeb45bd49a187ba 0x232438d882b11a2 0x14dc28180db16fe) (w 0x1c6e4ff88cd169a 0x1d2a415c1d313d1 0x20b43f7474b905a 0x26b617486c48fdf))) (q (q (w 0x27fe3488b9d1021 0x2bca3ebc82d0fad 0x2eaa521c859111a 0xafc34d4af38b1e) (w 0x2ce61e983389653 0x201a5bfc2d305f1 0x1c1c37c4807906a 0x8c01384fa9737)) (q (w 0x16d454e85a8978f 0x2f7e2018474953b 0x1cc25f0ca0f05f1 0x16444af4731906a) (w 0x2f845ae4be38b1e 0x15d437e4be183a6 0xb444954be587b6 0x6242814be785a6)))))))) (q (q (q (q (q (q (q (w 0x8c01384f897d3 0x19c41ea86fa97d7 0x299601a8a6497db 0x26fa5f7c70114c1) (w 0x207436049bf8b2e 0x2c7e2f18b1e903b 0xc6a5f8c7010d99 0x294a5f9c2d9075a)) (q (w 0xe144a04bf58e02 0xc240ae80d497ef 0x6042814bf9861a 0x14125fdc157033a) (w 0x2ffe0888bfd8886 0x2fee1a280ed17f6 0x1fe24e0c9c105f1 0x167458d49f993f2))) (q (q (w 0x2e5e5cb89909637 0xf7e1f0807307bd 0x6241f0c18d0a05 0x300e10683389803) (w 0x1fe641687f90b6d 0x105a602c2070661 0x301e2d585b10b26 0x18da3dcc8350f71)) (q (w 0x26aa31ac63500ae 0x18de1bf837702a6 0x302636d8a1f1021 0x163c2db4c0b8d26) (w 0x303e236840c981b 0x1b52608c50f11ed 0x203c3fa46d58bce 0x203e3128c0a8feb)))) (q (q (q (w 0x1402609c56b0dfd 0x15642804c15884e 0x108c60cc6e9182f 0x307630c894c9837) (w 0x141260fc2e306ed 0x96c1bb4c21884e 0x265e4cb80649847 0xdda612c64f0dd1)) (q (w 0x20ec36d4c2784ee 0x2ab436d483b907a 0x30ae01d84549853 0xdda616c53d0db1) (w 0x79a617c1bb0372 0x20dc3d94c31836a 0x30ce05682fa8f67 0x1ed261ac25906ed))) (q (q (w 0x2a441bb47b5904a 0x30de29e871c9523 0x1c72386c70d0009 0x1a4261ccb21155a) (w 0x14f44a44c099812 0x30f630c86da9877 0x1cb602387e10e59 0x30fe05a839d05f5)) (q (w 0xf2c620c5630dd9 0xa7c14e831a9887 0x311e1ce86dc988b 0x1cc40324c498a9a) (w 0x18c431980588e63 0x31360c383789897 0x200241dc83b1051 0x20b43c44801907a))))) (q (q (q (q (w 0x44a627c2f90f13 0x205c4024c518076 0x205e23784c2900b 0x182a629c5dd0da5) (w 0x315623785990cea 0x174a423c8470dd5 0x11bc3084c57886e 0x316e237852c98b3)) (q (w 0x155c62ec0570751 0x66c1f64c5f82c2 0xe9601383a498c3 0x7825efc48917bd) (w 0x940f241e1804a 0x78e01281e283cb 0x10820f3c02503cd 0xd41094421804e))) (q (q (w 0x86601a82188427 0x67210ac0350429 0x940f4419d810e 0xb2e04482ca83d3) (w 0x84206cc02301b1 0xd410b4211806a 0x3de01980f6842f 0x277a4e6c0371399)) (q (w 0xc401e49df84c6 0x67e043819e807b 0xb22166c0890599 0x8c06b42c98112) (w 0x35601180d481af 0x134a069c02301a5 0xcc56544d38116 0x2b1e0138ac69597)))) (q (q (q (w 0x2ea618c2771861 0x20c26640bb8036 0x275e2ce89d6899b 0x109220bc01f082d) (w 0xb40fc4425805e 0x7ee01681fa83f3 0x75a071c02b01c5 0x6c05e41d7803a)) (q (w 0xb0604082c0817b 0x3824eac59913a9 0xbac60140e18056 0x318e1a686d49807) (w 0x2d7a528c59714a1 0xb44c44b5f8152 0x2b260088ac89313 0x1254ec58f1539))) (q (q (w 0x1c4c00247118e22 0x1c5638a80048e27 0x11a002c7170009 0x1ca402347178e56) (w 0x11e39780468e53 0x192395c73700c9 0x1cf404e40658e72 0x1cbe3ab814c813b)) (q (w 0x5e20a6c7590299 0x1d740d841798eb6 0x12163e584848363 0x1b0226fc7d509bd) (w 0x207c36047379042 0x1b0641186c08e73 0x1cba39ec7e90fbd 0x1fa4242472f8fd2)))))) (q (q (q (q (q (w 0x1d5e3d7879e890b 0x1f6a0a6c7af0299 0x21240bc47599092 0x1d6e41e879a82f3) (w 0x6c23aec83d0fb9 0x20f440e41b1907a 0x276416809c8f37 0x1dc239cc82d0e71)) (q (w 0x20dc3a04771906a 0x1dce41b87728e83 0x1d0a3cfc8370f85 0x20943a44743904a) (w 0x1d8641287608e93 0x1c4a388c8250e21 0x202438b47139012 0x1cae404872a8e2f))) (q (q (w 0x1c523d7c7e10f8d 0x1f8403247158fc2 0x163d1800480cb 0x62023c7a3008d) (w 0x1c400c40338066 0xc6018801880e3 0x6201ac0350031 0x1b400c4037806e)) (q (w 0x1be037801880db 0x623d1c88d0031 0x228400c47c39152 0x1f2e44a80188f8f) (w 0x623eac8ad0031 0x226400c47db9122 0x1f7e45880188fbb 0x623f0c8bd0031)))) (q (q (q (w 0x227400c47e99172 0x207645280189013 0x1e200cc8b50031 0x3c03c400d801a) (w 0x460088078801f 0xf203cc85500f1 0x94618403d8042 0xc60108030903f)) (q (w 0x1e23d1c8590f45 0x21d43e1407990b2 0x1f1e43687c68f87 0x1f523e5c8610f95) (w 0x21743ed47d590f2 0x1f7643287dc8fb7 0x1f823efc87d0fbd 0x22143f447e19112))) (q (q (w 0x202643488088fd3 0x6240ec8711039 0x166c56440199102 0x208e0e889e29043) (w 0xc6c412ca4d07d5 0x20b616c83ad03e6 0x184a0f0c27703c1 0x103213dc60b04f6)) (q (w 0xeb41f5483588e2 0x20f62ed86d2906f 0xc34185828303c5 0x154c13d80589093) (w 0x125c27e48558a4a 0x74c4f54859892a 0x23c41a2891890c3 0x7860da81e090db))))) (q (q (q (q (w 0x21d601b80350ba5 0x220601280230621 0x1b6a446c0550269 0x1894430889194f6) (w 0x9d430648958716 0x227607983329133 0x21565a6855110a9 0x13ca450c2e70d89)) (q (w 0x13ca452c4f902be 0x2462454c8a50aaa 0x4d429948ad90c2 0x1b140db83089163) (w 0x166c2e548b585ca 0x22f620d844c9173 0x182a564c59f0d89 0x1b125a6c69f0d4a))) (q (q (w 0x31962d08c3185ca 0x245c4b28af51271 0x319e1e186ec95eb 0x31a6312861d12cd) (w 0x24aa635c5910b51 0xe145784c6d9546 0x16a2638c96b18df 0x31d65f18c738c3a)) (q (w 0x4d263bcc6b12d5 0x18fc2f84c79830e 0x31f630e896a98f7 0xecc3764c7798ee) (w 0x255a640cc6d18ff 0x165c5804c838a7a 0x23fc59488ee9603 0x321e0cd858a990b)))) (q (q (q (w 0x322601b80330a09 0x322e309827b04b9 0x182a646c0770972 0x312c3064c8f9896) (w 0x82c2e94c9184b6 0xaac15781c29927 0x1ac0338576992b 0x326629e895c992f)) (q (w 0x24ca64dc187026d 0x13243bd4c9d8c3a 0x96c31b4c9f8996 0xeb41c283ea9943) (w 0x322420485049947 0x12d425e8452994b 0x15cc2ba8010994f 0x32ae29e895a9953))) (q (q (w 0xc6a656c24d0c1d 0x1d444c24caf85b2 0xecc51a88609963 0x32ce2c7879a946b) (w 0x319c65ac79b1095 0x32e61758212996f 0x47a65dc7490e69 0x2b3c2f94cb19962)) (q (w 0x20b23ffc7590ffe 0x3c3e1482d857e 0x236646c8011001a 0x1b42567c0970a45) (w 0x17543674cbd868a 0x2f43898744997f 0xf1c1e2877a8e27 0x33061e1831c878b))))))) (q (q (q (q (q (q (w 0x48405e87430ea5 0x4f404881670ea7 0xbec1ae8c6107da 0x330e15f83ea827b) (w 0x214a662c2b70ef5 0x1f043924cc78e42 0x136c08d89869993 0x7cc5804ccb89ba)) (q (w 0x333e15f89a6999b 0xbe23dcc7b90f61 0xcca1c3c387039e 0x62c2bb4cd181da) (w 0x262c4f78a670982 0x33563278a5699a7 0x140a66bc38305f5 0x22ac3bd4cd981da))) (q (q (w 0x3b44f74cdb91b6 0x337e1d98a4899bb 0x2f02670c4dd0e21 0x13643844bc18ab2) (w 0x1e244304ce389ae 0x339e50c886099cb 0x33a635d84e90b59 0x25221c3c2d3070d)) (q (w 0x142c4b84ceb8a16 0x33be320899099db 0x2f7a678c6610b95 0x2443a94cf38972) (w 0x1cce14c87328ea7 0xb4c1d983830279 0x212c3ad884d0f12 0x13da09ec8530e42)))) (q (q (q (w 0x33de17d8cf5815a 0x74c2d84cf98f12 0x74c3c38b7e99f7 0x189c26586908f0f) (w 0xbec09f835c8c4f 0x44006803499fb 0xe2405c82fa99ff 0x6541f64d0185a6)) (q (w 0x1832682c3831a07 0xbea683c5a104a2 0x2dc6308d0994ba 0x3436265858a9a17) (w 0x343e09089ed048d 0x2332688c58107d9 0x336449b4bbd977a 0x311465d80e09a27))) (q (q (w 0x25c1ae4cbb863a 0x16444b44d159976 0x1f404082289a2f 0xbac17687e08453) (w 0x346e1d689389a33 0x1bb2685c3831a15 0x1e44425831d1782 0x347e0dc825c9a3b)) (q (w 0x1c32071c09701c5 0x213226bc4d709b2 0x16543874cf999f2 0x34862eb8a668e1f) (w 0x2492691c50d11e1 0x248a692c9230c82 0x339441f4d278b22 0x1524695cba51a53))))) (q (q (q (q (w 0x34be3fd87369a5b 0x340417d80b30241 0x26143a88d3185a6 0x34d605c82fe9a67) (w 0x1ce43bb85ef048d 0x34c40e384e30eaa 0xb4c5bf838705f6 0x144c1c582990f12)) (q (w 0x224c69944e3907e 0x158c2b084e31186 0xd6c37586ed0532 0x1e243cc8a0d06ba) (w 0x15245d2883f1072 0x138e28982d30716 0xe1c13389fd0f09 0x48405982fe8eef))) (q (q (w 0x17bc1238045039e 0x1e641ae835b035e 0x20fc41c87890e72 0x33943ce404585a6) (w 0xb4c1c5829906b6 0x73e672884c835f 0x245a271c3b309c5 0x137a271c4e31a5a)) (q (w 0x48226fc0010006 0xbec38b80910eaa 0x162a1c3c2d3070e 0x336447b45ef94b6) (w 0x156466c479d925a 0x34b6327896293fb 0x34c60e98cf505fd 0x1bb269bc9810db5)))) (q (q (q (w 0x1e742ac8d39827a 0x1dda69dc3130a26 0xe1c1ae477785a6 0x213442587890eb6) (w 0x1c9c4c281af0dd6 0x2e9436d854b0eee 0x15842b182d30716 0x1bac0578732835f)) (q (w 0x283417d835d06b6 0x20fc41c87890f32 0x158c169838b035e 0x29ec61f47778ac2) (w 0x34ec3bb8d3d9892 0x144c16981cf0dda 0x73e45188d310de 0x6bc69dca1f1a39))) (q (q (w 0x234c437851305a6 0x152c1c34d3f9146 0xc745d2835d02de 0x1e243c98a1f0eb6) (w 0x34fc376884d1096 0x21bc28982d30716 0x1e6467e438791a6 0x312441f88390f12)) (q (w 0x73c496838719fb 0x2e920e7c2d30716 0xe2c67e4d3f8af2 0x33e43764cfd85a6) (w 0xe2c5d285371a7e 0x73c6948cf985a6 0x24dc4fe8900839f 0x350e00787e89a83)))))) (q (q (q (q (q (w 0xd6c37580910e65 0x1e6450682fb06ba 0x34fc41f88390f12 0xb4c1c585630ac2) (w 0x1cce67e88931186 0x4845788061048d 0x1cb438b87790eaa 0x9940d280910a96)) (q (w 0xbec5d2835d06b6 0x1e2450f875b16fe 0x1ccc376884d1096 0x230c169838b19fa) (w 0x3c3e5473390be 0xecc0e7873296ff 0x1e1a0e7c4e30a26 0xb4c67b47338716))) (q (q (w 0x259269fc53719ef 0x13cc2078bbf165a 0x1e2c3f889530a6e 0x25c41c58ba51a7e) (w 0x34a44a989170e66 0x73e27181cf122e 0x138e0b780970241 0x15745d28aad0dd9)) (q (w 0x56c0894b2d8a7a 0x21140d786ec9a53 0x21843c2878d141a 0x2cb443988a711ae) (w 0x6be0e783b319fa 0x6bc48683b31659 0x152461d41af839e 0x34fe50f8ba49877)))) (q (q (q (w 0x6bc48b8c991a55 0x18b439341af839e 0x32bc48c41cf930a 0x16642ea8a669a8b) (w 0x19344908923124a 0x73c31e865b0cae 0x158c463889710c6 0x3c3ee41cf8ac2)) (q (w 0x351e464800d0022 0x336448c82d91a39 0x352e1c28c609a93 0x1b641c6838f039d) (w 0x2c4c48f41cf8dba 0x7cc4cd86c89a9b 0x353e31786da9337 0x15e463f4d51871a))) (q (q (w 0x249c5c28a2b1aa7 0x249a6aac1af1252 0x35544268a4b0d92 0x287c6a44d55835e) (w 0x319c4c88559039e 0x73e65e89190786 0x33026abc3b31a95 0x18bc4114cc185b2)) (q (w 0x21143908d569ab3 0x73c4788d5b9456 0x6bc4948d551aa6 0x354e50f8a2a839f) (w 0x1c8465e8d5711e1 0xc742718a949abb 0x218c392874f05b2 0xf0c2a6854b118e))))) (q (q (q (q (w 0x1b6c133835a89c7 0xb641e184e3071a 0x1d6c6a98d5d1232 0x212c4298793143e) (w 0x144c6aa81cf109a 0x212a0e7c1af1252 0x247c29e8d4d1aa6 0x6be0d78929039e)) (q (w 0x142c0e7ccd91201 0x138e11e860c84cf 0x342a54ac50b1215 0xe245704d0b85a6) (w 0x142c496438985a6 0x3536241872695c3 0x34a6a9c50b12b5 0xcc26aac1510142))) (q (q (w 0x336444d4d5d8412 0x358622b860a9abf 0x358e45f8cd91195 0xb46b2c1d30449) (w 0x61c2994d678052 0x35ae08c851c9ad3 0x1b126b6cd5509ed 0x35c61758d6f8b42)) (q (w 0x31826b9c78f0639 0x35de1d98d758706 0x1b126b5c53f1ad5 0x1d0c05e4d7985da) (w 0x35f638181ae9af7 0x14ca6b4cd690a59 0x35542974d7f9ada 0xc943624d8189ee)))) (q (q (q (w 0x360e2cc86cb0b9a 0x330a6c2c58f0e71 0x1ea46bb4cc38706 0x1eec2124ce599ca) (w 0x36262ed8a669b0f 0x2b46c5c53709ed 0x2a5e1c58a969b1b 0xbfa64fc083193d)) (q (w 0x34c217fc01b003a 0x1e2450f8ba50a6e 0xecc376884d1096 0x352a698c38b05a6) (w 0x33e46c7c8450e42 0xbec3a9835c9b23 0x20fc41c87890f32 0xecc6c88cfd19f2))) (q (q (w 0x1384698855d0ac6 0x234a3a9c38b05a6 0x29ec17d4cf98a1a 0x36462f086d29a63) (w 0x2cb443788a30eed 0x1dde67c82d31a7a 0x2b5c67cca7b1749 0x71c69a4d3d8a92)) (q (w 0x11426c84d70242 0x1cac4c287790eaa 0x20fc3c482ff00ca 0x1e641ad829906ba) (w 0x357a022c2d31072 0xac016888f0646 0x2cb43bb8d38838f 0xbfe1c582d31a7a))))))))) (q (q (q (q (q (q (q (q (w 0x1bb41c385590f39 0x2cb44a4813d19fa 0x20dc6b1438785fe 0x15640e380450102) (w 0x1bb451c86eb02e6 0x1e64506872106ba 0x20fc41c88450f26 0xbfc1c38549174a)) (q (w 0xb4c3a983b3165a 0x287c3c840458716 0x4f6270813c838f 0x36043d385371a7d) (w 0xfb217fc0f91a96 0x2dec4cc857d0f4a 0x23bc4fe8907063a 0x156428180db05fe))) (q (q (w 0x2cb4486813d0dda 0x1141c582d30766 0x5cc14c8d32827b 0xd6c3768a390dd6) (w 0x28341d98b2d06ba 0x20fc41c87890f32 0x4f44858549174a 0xe2c02288c31126)) (q (w 0x1e2417d404585a6 0x5ce0e289b8827b 0x254a14cc58f12c9 0x66c05e42ff8a16) (w 0x1d4e3f3858a870f 0x1c9c0ca82b71309 0x18340df88748eef 0x19842cc86c512fe)))) (q (q (q (w 0x30c2078a0312ca 0x14dc4448d8b09e6 0x25924dcc54912a6 0x106c5018d19135e) (w 0xeb449c84f3081e 0x254c4dc89031a96 0x31c429b85490c2a 0x21143d38ba50db6)) (q (w 0x1e2c3c68a590fe2 0x22540e9886112de 0x162a4dcc9170716 0x1144dc49fd96fa) (w 0x2cb66aa84fa9373 0x278a5bec19b07e1 0x2c165398625160a 0x1b72638c2eb1ab9))) (q (q (w 0x6ba67ec54d071e 0x7ac6a24d198e0a 0x20f42cc85cd1b06 0x196c68189849a67) (w 0x18f469989210cb2 0x340e1d988c7112e 0x34ce2f086611a65 0x163c5018aff0b6d)) (q (w 0x1c9c6818d331242 0x2bc4317840f1246 0x231c43185e109e6 0x2d043c987ef0766) (w 0x33f44298721109a 0x152c29b83850db6 0x287c5158549123a 0x16141f64d039096))))) (q (q (q (q (w 0x34d62ea86d29a67 0x287c3908d331455 0xe14376884b10a6 0x25cc27b4d398766) (w 0x1c9c48e846904c2 0x152c2a4852d0a5e 0xd5c5158cfd0a6e 0x23c24b9c8c710c6)) (q (w 0x287c3908d571a92 0x248c4c28973108a 0x10bc490864f0cb6 0x225c68186eb0a02) (w 0x158448f83b3118e 0x34e42ac855d0ac6 0x24a44828d7d1a32 0x1bb20d7c1af1372))) (q (q (w 0x165c3cd4973998e 0x340e32086ea9373 0x8a268cc5911035 0x20434c4d3983a6) (w 0x1fc439b46998106 0x34fe5428b209a7b 0x74c5314aeb95d6 0x21126a2c7ef14c7)) (q (w 0x1d6428d4d498eae 0x9941234d5d9072 0x27c0694d5f834a 0x35f620784f29ac7) (w 0xca6c1c6610b99 0x322a6c9c00f0022 0x165c4d24c8b8d86 0x365601d8450934b)))) (q (q (q (w 0x365e05782d705f5 0x366618e829b063d 0x366e2cd859d0fbd 0x1a4a6cec18301ed) (w 0xa6c1488a730fea 0x13ca6cfc6450c4a 0x26340eb4da18a6e 0x12040a5872d0ec6)) (q (w 0x1b6c34c826f0346 0x29f45398b050db2 0x287c40a89e30b52 0x212c42787ef1682) (w 0x19142c78625109a 0x2c161fb84248ec7 0x15ec36c4da38956 0x368c2d487f11082))) (q (q (w 0x1a64348873b0f7e 0x367c0bb858f0c4a 0x1ba4255802f0dd6 0xcc26cfc6450ec6) (w 0x13ac20b4da3867e 0xfdc6c384810f66 0x1fbc50f85a90db2 0x12ac6cf88131022)) (q (w 0x1d8c374858f0c4a 0x15ec34844eb8c8a 0x16d45b88b411026 0x19143b186e909d6) (w 0x353a275c6250b1e 0x166467847638736 0x1bac0f58bb48f67 0x26760e6899c96e3)))))) (q (q (q (q (q (w 0x105a5dacd3d0b51 0xf4c1bb4cf188f6 0x367e35e82f89a9f 0x36963f787890b56) (w 0xc746cc83b70e61 0xe640cb83f29b4f 0x164469e8a62832f 0x2c9452a88109a7b)) (q (w 0x164432085a91b53 0x36b66be85a89b57 0x74c6d24daf8b1a 0x6ac1224db1872a) (w 0xe1441641ab852a 0x36ce1ca8be0852b 0x9e41bf4db585a2 0x1e6c3c84db786f2))) (q (q (w 0x20fc3f785a89b73 0xeb46dc831c9b77 0x36f62f084549b73 0xd2c6dfc0cf0615) (w 0x2c660ea8b189b83 0x370e31783970dc5 0x21c26e2c1810339 0x12e42994dc78a1a)) (q (w 0x372e40d88389b93 0x1f726e6c6250031 0x28ac3e382e315b2 0x373e0058009000e) (w 0x374620a8413133d 0x34f43e54dd38172 0x1c2ea85dd0032 0x67269ec00b0012)))) (q (q (q (w 0x5f6089810f02fa 0x1b6a41bc2bf106d 0x224417d4dd5907e 0x20fc2a48dce9123) (w 0xb3c1ca82fb0f12 0x2e926e7cbeb10e2 0x279c17c4dd78a92 0x21a40e9839503e6)) (q (w 0x21741a683450f96 0x1f542c78dcf016e 0x11443698423085e 0x840058009000e) (w 0x2fac43882cf004e 0x643128db293cf 0x176c2f087cb0faa 0x2400389e70bce))) (q (q (w 0x8824f3c2cf0016 0x2fac6e34db3857e 0x164c2ca87089b8f 0x8c010817c9b9f) (w 0x371c3ed4dd9809e 0x2c00480070696 0xe9a6edc9e710ca 0x2204171804f00a2)) (q (w 0x22064f388651bb6 0x1d7e671875f03ad 0xdea4f3cbeb1039 0x1b22671c18d030e) (w 0x376e0e987ed8fda 0x279a6eec3b90635 0x220644087e90a16 0x14dc2a48bc71039))))) (q (q (q (q (w 0x2f1e0058009000e 0x22026efc2590c19 0x22060058009000e 0x31161e48c450dd5) (w 0x1ba23e1c56b0f85 0xfaa6f0c64b0ac2 0x31020a2c3f1028a 0xec468243c7878e)) (q (w 0x7cc51786c89883 0x1c26a87c2945f 0x1fa23e1c00b0012 0x2cbc1bc4d058a16) (w 0x37961fc845e9bc7 0x279a6f3c50f0fb5 0x37a600480070016 0x14741d5811506f1))) (q (q (w 0x1b626f5c55d0dda 0x18b467d8ded8902 0xc740ba86ec9bdf 0x195439843cb8796) (w 0x37ce10885d29be3 0xd3a6fac50d0fb5 0x20fc56c4df78bc6 0x37ee17d87891bf3)) (q (w 0x37f61ca80b70a92 0xaac03c867904bd 0x2b7e1d68ade9bff 0xfaa700c25f06f9) (w 0x381610e8e03872a 0x1e4c39082f90636 0xb4442688530f12 0xdfa703c3950772)))) (q (q (q (w 0xf92704c25907aa 0x9643094e0b8562 0x383e5d187a69c1b 0x1f1c1bb8dff0dfd) (w 0x2400383ab075a 0x21a444080510016 0xbe457f83189bff 0x21143c487930e42)) (q (w 0x152456c82d1107e 0x2fac1a688710f96 0x21a40058009000e 0xc661ca8dc710ba) (w 0x36c18c8d730fd1 0x240038dd90216 0xb4401180210016 0x37fc6e3885d10d2))) (q (q (w 0x67417a80510752 0x12ac2da4051809e 0x2bfe12c837e8633 0x34126b9c2d11b71) (w 0xaac15385d11a7a 0x38241bf887d0b46 0x22046b987c707aa 0x13c64d886905a2)) (q (w 0x1f0c2c6857300f2 0x2c00480510ad6 0x36c27f8871000e 0x8c010810b09f2) (w 0x67402886c5004e 0x22046e3885d009e 0x193c2178878804f 0x74c67489e880a3))))))) (q (q (q (q (q (q (w 0x1443ef85990faa 0x1f2c2c684230f36 0x1c1a686c50a02 0xb44440800b0012) (w 0x21746ec888910d2 0x15646828a551b8e 0x1e4c42686ed0dd6 0x42c06d831d0f22)) (q (w 0x217416880230042 0xee4027819d1b8e 0x2c43480271112 0x1c4f380070012) (w 0x140a013c00b0012 0x8c010810b1b8a 0x217401380eb009e 0x9a41f540219b8e))) (q (q (w 0x13e1c882f9004f 0x37d2028c5430db9 0x292c36488850696 0x2fac438830d107e) (w 0x244408023004a 0x8443280070016 0x941878bc7165e 0x8443288810046)) (q (w 0xb7426c879a8043 0x9650f87a68047 0x1f0e1f580798db6 0x1bf2432c2ad0425) (w 0x1422434c6ff0d3e 0x5b43764871865e 0x15bc37f487982d6 0x1304305487d8cf2)))) (q (q (q (w 0xef43bd48818a5a 0x22261e986fa910b 0x624f3c64f0dd5 0x2d418049e989d6) (w 0x3d419c439d873a 0xe0c1698be0965f 0x29c62ec8a70978f 0x1b6a5f5c83f1319)) (q (w 0x1bea64dc62f072e 0x19dc6ef4ce98ce6 0x33e44f54d3d8b32 0x21741a28dd899f3) (w 0x34146f480210a1a 0x2c00480071bd2 0x202459c87c6800f 0xcc16782d105a6))) (q (q (w 0x267a004c007006a 0x2e4f188230392 0x8620a84131339 0x174a42ec3950dc5) (w 0x1c644499d8b32 0x1f6c286881c9913 0xc3c1a481e29a0b 0x142c40e4d738616)) (q (w 0xb444e086c89b73 0x37166f387e89383 0x14226e3c27704b9 0x37660038033006e) (w 0x11ca6f3c1530269 0x5541bd4de98912 0x1c4d54df582c2 0x16600380589357))))) (q (q (q (q (w 0x312a5fcc00717f1 0x1c31b4c4b800e 0x32960038ca48c6f 0xda43ac00710e9) (w 0x1c01a4037800e 0x1c60038070806b 0x1b2019c0070065 0x1c42a406d800e)) (q (w 0x323e0038c8e90ab 0x3282037c00700dd 0x1c6484ca1800e 0x33fe0038cfe9923) (w 0x1dea003c0071b25 0x20b448d4d93857a 0x24144908919124a 0x384631f89229bff))) (q (q (w 0x1f6a709c2d10635 0x23040078011001a 0x37266e4852e8fb7 0x385606480d1026d) (w 0x264418d863d1575 0x742d84abb8786 0x176431d4e17803e 0x101c2e585d30422)) (q (w 0xb841718c8b091a 0xb9c2cc82e510ea 0x21e414989849c33 0x322270dc6eb1472) (w 0x344270ec2e505ce 0x1b72688c8450e42 0x3da688cd110af2 0x387e4c589ef0316)))) (q (q (q (w 0x3c00680111011 0x10a42e74e21919a 0x389610285cc9c47 0x1fbc3c48d9f0b59) (w 0x5c40a18cb09c4f 0xd20a1c5230a36 0x174445c80e70b3a 0x32c621789ef1a42)) (q (w 0x162670c4db19c1 0xf2714c49702c2 0x2842715c3490696 0xbc44044e2d8bba) (w 0x26a431b4e2f85de 0x26a62d085fb050a 0xe861cf83a100b1 0x1842718c2e30612))) (q (q (w 0x21941994e3384b6 0x185c2f84e35866a 0x38e61c2892a9c6f 0x13da71dc4070c15) (w 0xcf40884e3d819e 0x2d2271fc087010a 0x23144668b250fea 0x2d2646e8349067e)) (q (w 0x39063f888411319 0x18942c681d30b56 0x89a5b7c6cd16de 0x26643b5832101fe) (w 0xeac5be87a90f4a 0x2d240f9863d0df6 0x233415f85db11ba 0xd2c19f88c51182)))))) (q (q (q (q (q (w 0x18945b788c90692 0x238207fc6d10d9a 0x18745cf4b6f8cc6 0x2e7e04580890c2a) (w 0x1b3407f85e111c9 0x13ac5df88dc81ff 0x3fc4768a5311ca 0x204450f871c81ff)) (q (w 0x2bbc4644a538a92 0x390e099853295df 0x2bba722c4050841 0x16ac5ae86e3038a) (w 0x1b0c2c68a55143e 0x30466788c09c8f 0x232400588490732 0x215c2d48b5d0826))) (q (q (w 0x1b0c2c6888b00f6 0x2bba724c08d118a 0x1fc442086e310ba 0x16843d181e31c92) (w 0x2ca431f84cb11c2 0x1e9c3fb881117b6 0x231446e85491c8e 0x179c2df84230812)) (q (w 0x12c22a844d0d96 0x3fc361808b010a 0x189402684e11c8a 0x2f6e2a4871c95df) (w 0x39145778dbd11c9 0x22c042804d09c2 0x391e2bb850295df 0x1e8c050809f0a66)))) (q (q (q (w 0x1acc47086030b42 0x19c03586150c3a 0xfb2724c08b0112 0x26345ac8e4b804a) (w 0x351c1d4819b072a 0x28406180c91182 0x19c025804900d6 0x1a2c3594b5980d2)) (q (w 0x2d643d185a10c72 0x1a4025806b1c92 0x23b427b808b0112 0x10142f080ff0e02) (w 0x1c6c57788d509e6 0x2ee45ac468b809a 0x13dc2f0868b1392 0x23b438d8aef11aa))) (q (q (w 0x231207fc0ff0e02 0x263c59288c91476 0x1fc452a88411022 0x238430b863f18ea) (w 0x2bbc46a84f3081e 0x3fc47288dd0e36 0x1fc4420898e8d17 0x351c31285a916b3)) (q (w 0x1a2c2d087a30192 0x1634034806700d6 0x3fc47284f7081e 0x2bbc46a84f3080a) (w 0x74c553468b8e36 0xe5411a88c514c6 0x114c6a381e70b8e 0x27242ed88e10192))))) (q (q (q (q (w 0x239434585990b3a 0x235427b80ad01fe 0x19c025806b15de 0x22c044808500d2) (w 0x2d042da40ff8e36 0x1acc37886b88d17 0x31d235cc08b0112 0x1684470861d15a6)) (q (w 0x13dc282809f0f46 0x1ae4722843b0bae 0x14f4202840f009a 0x1a4035856b11b2) (w 0x189456a46b980ce 0x14f4207858d1393 0x15ac46c86b911ca 0x1ae6034806700d6))) (q (q (w 0x1ac2b5853d11b1 0x2eca553c06900ce 0x1ae407f88e909e6 0x2b4e1ca82fa8d73) (w 0x1fbc577cdaf1765 0x185455386d9107e 0x1ae607f88e90d72 0x2ee607f8bb311d1)) (q (w 0x17fc301843b0d65 0x28404f85330a0a 0x325c5dc84f309ee 0x16843d1808b0112) (w 0x23b427588e50b3e 0x17fe2cc88dd0d72 0x23a435cc7f11585 0x23a430e8aef01fe)))) (q (q (q (w 0x17fe2ff88e101fe 0x16aa577c62d0db1 0x13dc5d94bb98c3a 0x2cc25d9c0ff11d2) (w 0x1e8c0db8a410476 0x102421d8105119a 0x336406188dd0846 0x262c280850309e6)) (q (w 0x142c28788d51182 0x22404285ff1766 0xdf207fc0ff11d2 0x1c6c07f45ff8266) (w 0x2cc61d58c6081ff 0xfaa561c7fb1585 0x27c5fc4bb384da 0xafc1f94c97861a))) (q (q (w 0x3926238852c9b5f 0x128625084af0d21 0x1b6a726c39707d5 0xbbc3d14e4f870a) (w 0x1baa054c0a917aa 0x1baa5eac3bb0cb6 0x20fa1e4c64d0792 0x28b2728c98d1b62)) (q (w 0x32e419b4e5381b6 0xaf43494cb98666 0xae46c9462b8c56 0x39561a286d29b27) (w 0x35a72bc98f1a8d 0x1240898111013e 0x1b7272cc087010a 0x183272dc3990a9e)))))))) (q (q (q (q (q (q (q (w 0x397e12e8e5d8d12 0xbea730c2e30d89 0x39961ca8e6385a2 0x1b12733c14707d9) (w 0xd3427b80d30146 0x12451d85e70da6 0x8ca051c71b01fe 0x2352734c5dd0432)) (q (w 0x39b60518e6b8a1a 0x23041a68a3b1cb1 0x299a051c0a31cda 0x18f432288dd0bbe) (w 0x28341dc86eb01fe 0x396647486c9104e 0x3962736cab71199 0x291a051c8cd0146))) (q (q (w 0x2d2c4604a478772 0x8d411c81c5069a 0x2141688e1303d6 0x2d2e3c987890112) (w 0x13da72cc5e31421 0x7ac46a823502e6 0x2141688e131696 0x1e4c3c4871b0112)) (q (w 0x5cc50888c882e7 0x178c46683b9109a 0xee437580a311ca 0x29147364b4b919a) (w 0x1ada5a5cb4b11d2 0x39b604580890e06 0x972737c55d1545 0x1a402587a30266)))) (q (q (q (w 0x4c12d81348f47 0x1e8e03380490f46 0x39b2560cac10a5d 0x18f436386e50bca) (w 0x39b605188e51696 0x21411d81b30471 0x5cc5f54e718112 0x2abc73741738772)) (q (w 0x38643624beb8a7a 0xd2411c8e710432 0x185431c81731192 0x39b447485e30d66) (w 0x28c4728b4b0c7a 0x214034804b009a 0x233407f808b0112 0x5ce52186c48147))) (q (q (w 0xdcc3624a4381fe 0x184c2998c791697 0x12400a84710a5a 0x1a74521871b01fe) (w 0x163c0f987f88093 0x198437588dd109a 0x12446c469d8c7a 0x1a4035861517d6)) (q (w 0x2d944c6404980ce 0x74c16883950ff3 0x1242f086b69487 0xee434e808b0112) (w 0x231430a8a431192 0xfc2024c8cd0146 0x152c2be8397198a 0x310c5518a390296))))) (q (q (q (q (w 0x283439086d90db6 0x20a44138833143e 0x18e402488e90d92 0x215c02686150c76) (w 0xee4445807b0096 0x12646680a3118a 0x1a74305847102e5 0x232402483b901fe)) (q (w 0x236405188c51486 0x1a403588cd17d6 0x211c592404d80ce 0x2ca42c383f08afb) (w 0x287c40a87210db2 0xafc425884f10a6 0x183423887a31582 0x1c6c2be863d167e))) (q (q (w 0xee407f804d11ca 0x236402480a3118a 0x1a403588cd17d6 0x19042be404d80ce) (w 0x23742ea87028afb 0x18f432786b30d6a 0x161e372808b0112 0xe1411e8c1f11a1)) (q (w 0x200436d85f30702 0x161c375884b143e 0x23842c8857d11ca 0xf9452188c9009a) (w 0xee403486e500ce 0x12405188c5119a 0x1ad42f08702809b 0x2394470869d0d66)))) (q (q (q (w 0x12402686250c3a 0xee4372808b0112 0x12646680a3118a 0x16da026cb5111d1) (w 0xee42c781f313f2 0x161e0d981e28147 0xc2231cc53d15b5 0x2bc42d58381038a)) (q (w 0x34d234ec61d0b22 0xb846d147a3867e 0x236607f86c4908f 0x158c521c3bd0dd9) (w 0x2cfe13582c09583 0x23140e983950601 0x38fc05683411a8e 0x19c035810b0222))) (q (q (w 0x2964043808500d2 0x2d4607686c91052 0x124474850f1182 0x13cc20d8ba096cb) (w 0x3fc5de850d11aa 0x1245b2871b0626 0x2d965ba86ea8093 0x34a5d0cb430ddd)) (q (w 0x29542d44bbd802a 0x3316414858f183f 0x386621785d70f65 0x196c375829b1819) (w 0x1db6334876c8537 0x23a2026c50f0099 0x21844684e3f8a1e 0x1ac17082e91a8e)))))) (q (q (q (q (q (w 0x16aa736c06900ce 0x2722738c5950346 0xb4418f4e738a92 0x39de20d84f29ceb) (w 0x1b3236ac3490da9 0x179c11a422f845e 0x1b441178089010a 0xeac3908b7c845f)) (q (w 0x18f42dd86fb0ffa 0x11542268b490846 0x1b4419f88cd03e6 0x21436a88c5057e) (w 0x18942d4840f0116 0x23b402688dd0b1e 0x31244cf4b498092 0x1ec42b83951b2e))) (q (q (w 0x8bc462488b9116 0x1ac5a48d4716ba 0x28dc0e2806900ce 0x38fc02688dd0c4a) (w 0x74c0b988c8845f 0x115421385e7118a 0x3fc0458085089a 0x8bc3468707081e)) (q (w 0x189451b858f0b52 0x36b20b9c04d11ba 0x39ac02688dd0b1e 0x8be38d88e10c3a) (w 0xfb41f982910581 0x23863808e3e9193 0x239402488ed173e 0x392c36d4b4982e6)))) (q (q (q (w 0x23444668385075a 0x38fe0cd82e305c2 0xb3c5dd8cf51121 0x2eee1ca80ff0d8a) (w 0x1c841f683ab1825 0xe54331885d108a 0x2a4553852e9cf3 0x1e2450f888b07ea)) (q (w 0x1dfc46487a90f4e 0x14dc2a5854d0e4e 0x7341ca8bbb1cf2 0x38fc6a381d303aa) (w 0x215c0358b490d8a 0x3fc03d806900ce 0x2394735822f0336 0x1ee02488ed02e6))) (q (q (w 0x1244768b9f0b55 0x5cc472807b11c2 0x23742c7804911da 0x38fc362404d809a) (w 0x189472b807b81fe 0x143c474870111ca 0x23b4034806700d6 0x1343f888410092)) (q (w 0x3fe3128db48153 0x23b43128b9f11c9 0x34dc02641738092 0x351a026c0a902e6) (w 0x1ac026807b072a 0x2a40b9806900ce 0x21c0428112809b 0x2a600980d680f7))))) (q (q (q (q (w 0x1b22117c1ff0661 0x351c1fac3951076 0x5cc034806700d6 0x1c6c71e88d49077) (w 0x230441d871b8a16 0x1aca41dc8e9009a 0x22430a861d16de 0x22e02488ed0116)) (q (w 0x287c38d898d1a8d 0x19c03586c91052 0x23a402688c100d2 0x96c306408b8116) (w 0x27045a888cc90af 0x23042f288c503a6 0xe5447288e9009a 0x1ac6a388e50116))) (q (q (w 0x230438d806900ce 0x1c1a045c8e9009a 0x22e41d808b0d1a 0x44238dc1b503c5) (w 0x1344608087010a 0x1c044c788e4810f 0x32f4045804911da 0x23147368789107e)) (q (w 0x79c043832d0466 0xd1417082eb1a8e 0x1a4033804b00d6 0x1344608089010a) (w 0x6ec10c40878116 0xd3411d82330bba 0x218417c88c5038a 0x1a4727883f0f12)))) (q (q (q (w 0x1344608089010a 0xe5404382cf0116 0xd34734823a9077 0x2304044808500d2) (w 0x1fe2042c08b009a 0x79c04288c503a6 0xe5441d88d105de 0x351c04382cf0096)) (q (w 0x12e035806900ce 0x1894025406782e6 0x23b4033870111ca 0x1ea025c08b0092) (w 0x2304045804b0696 0x9441b4067809a 0x23941c28e4f00d3 0x1344608aa10e02))) (q (q (w 0x233402488ed0116 0x21446282e311a2 0x12c1728067060a 0x1c04472404b810e) (w 0x23b4025862502e6 0x20fa024c08b0092 0x2362025c1d31b4a 0x6ec10840498092)) (q (w 0x19e1dc8e12809b 0xc32035c38b0db5 0x2a1a03dc0cf068e 0x3ec55140858ac2) (w 0xe1441b40878772 0x22e1c588908113 0x2fe464b80131c69 0x4c069417385c2))))))) (q (q (q (q (q (q (w 0x3b419e83348ff3 0xf4c198483785c2 0x14f4515483b85d2 0x23061ca8b6c9117) (w 0x2992462c00f19fd 0x30c05548cd8092 0x44007887491a3 0x2b1446ac049001a)) (q (w 0x3400887d491b3 0x115246ec049001e 0x366a259c4510966 0x2946ce48e18b32) (w 0x23a60da8dc691cb 0x38a476c2a71a3d 0xba46a740e382de 0x29961fc8cf082df))) (q (q (w 0x38ca553c6731339 0x16746494b498b42 0x2c2e2cb8b0a96a3 0x38da5b7c4c11919) (w 0x21dc66d4b9f8b22 0x99e28682669777 0x1a0a010c01d0041 0x162340c68100ee)) (q (w 0x2272341c04902a2 0x188458c489d85da 0x2c662f58c748c43 0x36aa022c2f50089) (w 0xb6455d4bf98c2e 0x31d661d86d89577 0x388401a80330671 0x15d4654800f001a)))) (q (q (q (w 0x1244624c8d8092 0x324e07a8502918b 0x8e264bc2af1189 0x71451b42398076) (w 0x33c60c489cc99b7 0x1144229848f0841 0x347e33d86fa99ff 0x353e2b986790df1)) (q (w 0x84a68fc3d91a3d 0x366e1a1837f0372 0x43a6cec15d0751 0x6740cf81570076) (w 0x371e10183309b57 0x140a5b9cd2f16e5 0x124c2ab4d2f81d6 0xe9429a852d02aa))) (q (q (w 0x12c424384d29c67 0x55424885568963 0x38de25885350a5a 0x38464928e111241) (w 0x16a271fc50d11f5 0x74c5b64e578b1e 0x12400680069cd3 0x39b61d68d4a9cd7)) (q (w 0x39e648c88f11236 0x12437e8cf10df1 0x39f605281349cf7 0x249273fc6251285) (w 0x14c2ab4e818c4a 0x14b40aa81349d07 0xe146ff4e858a6a 0x22b44834dff9236))))) (q (q (q (q (w 0x3a1e0e98908915b 0x242449f80ff1255 0x372c36c4e899286 0x3a3624584749d17) (w 0x3a3e48d82d91231 0x2b42639c59118e5 0x1ba428d829f0952 0x2b4650687590dda)) (q (w 0x31fa748c64f0145 0x3a567278e93955a 0x35ac1c785830e5d 0x277c22f811d0162) (w 0x1dcc3cf84d70e1a 0x13241468c9f130a 0x1a4c20981a504ca 0x272430f85ab0d22))) (q (q (w 0x1fbc421861d0b22 0x20e43ac8815107e 0x210440289d913a6 0x2722132c54915b6) (w 0x115c4e944d7881e 0x187e5c68ada8b07 0x2aa397c20f0b99 0x393a74bc0f1025e)) (q (w 0x17ca74ccba9155a 0x13ac4924e9b847a 0x199c74ec9211252 0x2a8a74fc6770cf6) (w 0x246a750c6d9155a 0xb641914ea3835e 0x212c4c843238786 0x31461a68c509d4b)))) (q (q (q (w 0x2aa753c2630581 0x3c40364ea98312 0x3ab633786f89d57 0x8e2757cdab0221) (w 0x193c49142398bca 0x3ace21585009d63 0x39f275ac12b06f9 0x19fc37f4e7d8306)) (q (w 0x3ae607983389d6f 0x97a4fbc5df13ed 0x11ca75dc01708da 0x97275ec4b7080e) (w 0x3b062d08ebf8552 0x183a761c7410e8d 0x1f1a760c60b1d82 0x124007800d0022))) (q (q (w 0x182c155825c9d8b 0x15442994ec78c22 0x19145d08a729d93 0x2e86157821094e7) (w 0x1bfa626c18d1899 0x3b2e1ea83770556 0x140c766c09f01ed 0x3b460aa8e7c9d9f)) (q (w 0x3b4e29a8a090a5a 0x33c42e64ed58976 0x33c602483350b9e 0x2dfe024801116fd) (w 0x2b6a76bc5db0895 0x947274ed98a92 0xa141884edb9aae 0x5841d34edd850e)))))) (q (q (q (q (q (w 0xe82770c2831dbf 0xee44b743a18092 0x1bec64b83389dc7 0x1240088d429dcb) (w 0x3b9e142830e9a87 0x79a774c34119a1 0x16445dc41e78506 0x56e0ad84f69773)) (q (w 0x154402c4eeb819e 0x2cea776c0490aa6 0xdc2e84b3b8682 0x23140068011001e) (w 0x10b42e84eef8092 0x26ae02489aa9de3 0x273202cc04900b1 0x12401e49cd8092))) (q (q (w 0x312e0248c4a807b 0x2fea31bc0490c6d 0x1246544bfb8092 0x4602480109953) (w 0x3a006c0490019 0x124647400f8092 0x32860248ca0991f 0x1a648c0491921)) (q (w 0x12471840078092 0x38ae0248e2a9c63 0x26a2714c0491c51 0x30c27b40498092) (w 0x1994333800c9353 0x3afe1b88ebe9de7 0x377277ac24f06ed 0x9a0f6c2db03da)))) (q (q (q (w 0x9cc5d9402784de 0x2bc430e8bb69767 0x2d8c1874ef78b22 0x2b427e4ef98612) (w 0x3bf622c877a9df7 0xddc1be83d7026d 0x3c0633f86fa9dff 0x30b212bc257001d)) (q (w 0xd642f94f038c4a 0x213442588010e72 0x21842c78a2686b3 0x3c1615f8b7c944f) (w 0x2d563278b551601 0x3ada783cae3193d 0xd0c3694f0987b2 0xd141a1803c9e17))) (q (q (w 0x386c0a38d4c9e1b 0xfb44c68ad904da 0x1ea441f884d1c06 0x11a402c426d872a) (w 0x3536297852d0256 0x13cc0ae849500b1 0x1a941444f0f89ee 0x81c19a46ad8d5a)) (q (w 0x3c4e065830a9e23 0x2fb437d866f1cd5 0x37c632b8df09e2b 0x3c5e17382e50fc1) (w 0x142278cc3d30dfd 0x19fc7354f1b9952 0xf641984f1d8cfa 0x177c2e84f1f841e))))) (q (q (q (q (w 0x173410788d89e43 0x3c9650f8c2c9e47 0x3c9e06a805303c5 0x3ca62ce859b0065) (w 0x3cae170833b1b8d 0x39ac1ec8c970dfd 0x352c50e87a69e5b 0x1c1c37e4a1d870a)) (q (w 0x23542df85089e5f 0xcec78845bf9dde 0x19f462b4f3185c2 0x836106859d001e) (w 0x10d421b800d006d 0x3cce15f8c0a98af 0x3cd6170833b1809 0x1ca2763c4711d8d))) (q (q (w 0xa0416447618ec2 0x39aa140c6b70d5e 0x39aa79bc66b0cda 0x142279cc6770cea) (w 0xac40074f3b81e6 0x1f8279ec4c1031a 0x1ad279fc00d0022 0x3cc7944f41854a)) (q (w 0x10d42e94f4393de 0x3d1e64b85ce9e8b 0x2cba7a4c39507d9 0x3d140194b2f87b6) (w 0xce475c8f1d1e52 0x3d478e4f45965e 0x3d3621a80369e97 0x3d3e1ed80e9066d)))) (q (q (q (w 0x3c6a778c67d1de1 0x25e278dc0110862 0x34a4bcc5df0852 0x13ca7a8c4f9114a) (w 0xbac0364f53880a 0x35266a4835c9eab 0x141a7abc38b00d6 0x1be41ed8f4b139a)) (q (w 0x1c2df4f598dfa 0x3c6c19785d28b7f 0x315c2df80710b36 0xf641ed86f3041a) (w 0x300c7a685088b7f 0x14262df86ff1e96 0xbb437f85c91d71 0xf6c62b45bf9e76))) (q (q (w 0x4c79d85bf07b2 0x16fc2848f588b7f 0x32a41068c888a13 0x16fe28485750cfe) (w 0x8340038ca511a9 0x15d42df86fb07b2 0x3b92003c5090ae6 0x3cc176800d07b2)) (q (w 0x14242b98575000e 0x341078eb8800f 0x13fc5a8420d85da 0x16fe10783391e8a) (w 0xbac2e4cf4d0ba5 0x83410785bf0d86 0x23522dfc5750ae6 0x1bc42df8c8d0d86)))))))))) (q (q (q (q (q (w 0x15d42b980070dea 0x185c6d440078a12 0xbac64446f394c6 0x15cc4624a6385da) (w 0x32a607380aa991b 0x3ae62ce859b1011 0x39aa658c5d71961 0x262c4f785750ae6)) (q (w 0x32362ba8c8c9e37 0xf32790c42f1e41 0x3ac73543cd8f42 0x3cee33986fe8f43) (w 0x39aa7a2cb85131d 0xc3a7acc6650cce 0x2f7c2994f179e2e 0x165c5b94f5b9b92))) (q (q (w 0x3cfe0078f3e96e7 0xefe1df83c11309 0x25521e0cac31819 0x60c1bf4ac38a86) (w 0xe8475a4f5d8312 0x18343188c4b1d6b 0x11a46474f5f85c6 0x125c3054f6180b2)) (q (w 0x3d96168899a9ec7 0x1fce78287210fe5 0x253a7b3c3a50a59 0x3da64a9894d15d6) (w 0x16a27b5c5690a59 0x1b127b6c6ed150a 0x14ac2804f6f8b3a 0x3dae6e48f6b096e)))) (q (q (q (w 0x259a7b8c2ef0d89 0x3dce4b7896116aa 0x259449480ff1271 0xd241844f75922e) (w 0x3de60f98b549eef 0x245c63e8ddb1251 0xb245c54ddb92e2 0x34b669689689717)) (q (w 0x2c627bdc9c318ed 0x25a44b189e7150a 0x3dfe2ce8f709efb 0x24427c0cc7312d1) (w 0x16b458c892303a6 0x1fbc7c2cbe31f07 0x3e1c42686ec9f0f 0x3e2621d85009f0f))) (q (q (w 0x3e2e4a685971295 0x250c4928d0b11fd 0x24846ba88fa9f1b 0x165c2db4f8f927e) (w 0x4440ab80d69f23 0x330c49040d7821e 0x1b127c9c90f127e 0x2a4a0ddc5d30376)) (q (w 0x29547c24f9585a6 0x3e5e63485a89f0b 0x3e6609a815109ed 0x1627cdc1510269) (w 0x13ac4a14f9d83ba 0x3e864a3893f1f3f 0xf640074fa3835e 0x6142984fa587b6))))) (q (q (q (q (w 0x1c847824531831a 0x1bb436489709f4f 0x1fac3f88a0d105e 0x3eae7be89709f53) (w 0xafc31f8385101d 0x25944a3896b12de 0x4c4584fad922e 0x10841d2853100aa)) (q (w 0xaa430648b1802e 0x27944d24faf8562 0x24e463b81f30fd6 0x245c4b2896b12de) (w 0x25845fc895e93cb 0x2d0c6664bf9921e 0x3dee7bd86c89f63 0x2d247d585591492))) (q (q (w 0x63400783d50756 0x21343f78f969493 0x3ece5f189e50dda 0x179c2f08fb58ab2) (w 0xf541e78b511492 0x14b40c68f3d001e 0x103c1d28b490876 0x22c64588f6b0756)) (q (w 0x29261ea83d7001d 0x3d6a7dbc2550385 0x1cc45880131f32 0x3ee62d08fae9f33) (w 0x331c6ab4f999f32 0x3eee2878902998f 0xca47dec7050da1 0x3f060c2852e9f7f)))) (q (w 0x3e640074fc3831a 0x3dfc7cccf6b1f86 0x28ce5198c769f8b 0x3eac3648fa9104e) (w 0xf541d5840f1f8a 0x14b42ac8fc3001e 0x3f167cc8f6b17be 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,140203236188214),(4,9408713264989821378611),(5,484580037162635844347011856612615077806084),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(16,210470662604424519479910858758),(17,1878054926387961875),(18,3121473),(19,175926021562405),(24,106663500726409),(25,106663500767378),(26,106663836401810),(27,109414427410578),(30,11275534473),(34,92367500042293),(35,15089778950057228369924),(36,4807512969243795248667651682418851),(37,1715930835683024937),(38,819753550150434983),(39,11807303349947760787501),(40,208913316880444),(44,13691617436),(50,14942214005766452543494),(51,1396185707164639270),(52,14056927923913879904297),(53,208914457518133),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,21542830140),(61,7859128224800700661913),(66,210015244574799),(67,4685896366076239192089),(68,1441214007125401641),(69,486421198906212372),(78,127242468005662085500534803),(81,572017632728244265),(84,954862087989067925),(93,10182836931263069331474),(94,10182981046451145187346),(105,810733705035423890),(106,954848893111279762),(107,64079857652126527008161928),(108,954862087519273109),(112,1252017190694215698),(113,152835740360727),(123,819742003801809042),(125,14130485216627453763609),(127,508963386433118249),(158,1896048432028991508),(161,3858156880637391879129872562009310750438457350),(162,175926021586973),(166,130869614444426742494085140),(173,117108794171540),(183,1148521271623344298),(185,569516497928940579173858312344),(188,124825059142337090847719446),(190,828748103612006536),(203,175925081907225),(206,10805821596),(207,10805821592),(213,1342104577746755623),(215,139650057699387),(216,126034132481866612198375459),(221,1071983720075411619),(227,3121463),(231,1117014765660471320),(235,10773132750418941878306),(240,98967523492005),(241,94569275629730),(242,98967322140834),(243,103915929772194),(244,98967590600869),(246,1396185707164540963),(252,10846928735012546469922),(253,10847144907794660253730),(256,8781695141208057520291),(262,8523323608042938024083),(264,819750800968704162),(265,1035923583082487970),(266,1035927981128999074),(267,1035927981531660455),(268,1035927981531652258),(276,162730472669201),(279,7010591510958326489251),(284,8892159402627806052505),(299,1058459173606678686),(306,279807698286521398665425240068),(307,136354341511253),(310,126941896811783100599156740),(317,1071985919098699949),(320,77380144857964063808143528),(330,508963386701570089),(332,139653412798563),(333,1720571878760570927),(352,11216124826914795126824),(356,97318457409704),(357,131953275027628),(358,131953275011240),(383,139652204839033),(396,13208364209366475989071),(401,11437553315291882373142),(428,948295319537619351837998555195),(451,10182981049200192692242),(452,1387141124380139545),(462,1387137824704405529),(464,112162871140533),(465,12685099188),(466,14228742341),(479,118477608298068373619736582),(480,66527836299302),(482,21103076649220553042591711637287256068),(483,210015244214303),(484,1720444884227645487),(485,14094708658021262049311),(486,122106156644342787438133278),(495,139650796044470),(496,12819095702),(506,8121057333),(523,1459212463857246274),(528,116561924366530),(530,179225630400578),(578,129661279064764051601571908),(592,1657386792527847503),(600,16107839691),(601,127557241962632),(614,1513271052884099148),(617,131955422773452),(619,108309479440476),(623,1801489334609272867),(625,1071986469458690091),(629,8523751527),(644,140203236507831),(664,990912328102305951),(702,4685981960860928032809),(705,199025228628075),(707,94569275646117),(735,77077802691065817855353007),(740,8781690634855624491154),(759,115465402853033813605998624),(767,8080520683831013228691),(783,572017632996999260),(784,195720250826797),(787,202317723713613),(789,202317723713581),(794,16108069098),(795,71939757254703061325463722),(796,25502244955),(832,1144046262788374758),(833,112161730027669),(837,1896075923175522374),(844,202317723713553),(846,14021128878653821042795),(854,77682376290325531360313508),(860,2924665),(864,235302065684530),(874,140754199945385),(889,508967238213476393),(900,14351864145614343290884),(901,8121098332),(902,14499438098204019703812),(903,1769969080590188548),(904,14647012050793696116740),(905,1703885825068828578298268649308164),(906,14942159955973048942596),(907,14794631044877875544068),(908,11031558322930829582402),(909,94569476980901),(910,208914793455708),(911,2433145),(912,3547457),(913,572007733902352406),(914,14315015698961427202052),(915,14499483139698522718212),(916,14610163604140780027908),(917,14794640053176776130566),(918,14942204997467551956996),(919,8781695141208057634991),(920,14351918195407746891782),(921,66524413337641),(922,14610172612439680614406),(923,233103042428978),(924,231453774987314),(925,15089787958356128956422),(926,3514715),(928,3219733),(929,3252501),(932,3252503),(933,3449113),(934,3514649),(935,3186971),(936,3219739),(937,1932095923363119136),(939,3547451),(940,3383643),(941,3416379),(942,3416411),(943,1724210330074572507794143667339268),(944,10810134324956612395012),(945,25501802541),(946,3252519),(949,3449129),(950,1148550411634622630),(951,3547433),(952,3186987),(953,3219755),(955,12961514543364230834529014915990077444),(957,1582216129875072045039775274549252),(963,544968544220520489),(964,3449141),(966,3547445),(967,2547833),(969,3449143),(971,3547447),(972,3383611),(973,229254751731762),(974,999915671146381336),(975,3219787),(976,113261375856791),(977,1121528813870047413),(982,238048428654624),(983,3318091),(985,1085496718383702214),(986,3252549),(988,2679109),(990,3252551),(992,3187019),(993,59377789141040),(995,873800593164091450),(997,873790697559441448),(1002,1035934577795940454),(1003,3449173),(1005,927837191354384408),(1006,873797294629208116),(1007,1053948976305422442),(1008,1144020968852832382),(1011,3514721),(1012,1116999371088609400),(1014,66527702040612),(1015,3449189),(1016,3481957),(1017,1607847193539321881),(1018,3023207),(1020,810737553594581141),(1021,3481959),(1023,37726237701609613682603340368872850858710633857028),(1024,3416427),(1026,3481963),(1027,3187055),(1028,873798394140835894),(1031,62129789435952),(1034,3481969),(1035,71939757236704607144108230),(1037,227055728476210),(1038,954869784503271508),(1039,12080996517),(1040,8892375605648234561704),(1041,1603340847884378153),(1042,170978219360304),(1045,31133455732197362363605012),(1046,4169428064409286533161),(1050,8670987648569087393987),(1051,100617462005913),(1053,1148520721666203814),(1054,16711999672),(1059,1121500773102297254),(1060,6789217068525479542932),(1066,71939757254721205549359317),(1067,8781713157805590405283),(1068,130306423758996),(1070,208914457788469),(1072,169328750534697),(1074,1035932928931324066),(1076,1148550411768807614),(1078,9187311813598091051032),(1080,999907981746692263),(1082,8781690634857503539346),(1084,210015244001311),(1086,1148547112294277310),(1088,71335294344912241560248522),(1090,21103076649220552562976365720838914052),(1092,1153061708312830135),(1093,25502113851),(1094,923340188796805266),(1096,486421748662026260),(1098,62126366826537),(1100,8781713157805590323373),(1102,104465954168979),(1104,15168086163),(1106,14295793821),(1108,119861063286980),(1110,11364014103504586498102),(1112,584378126589245839213864673443),(1114,103366442524835),(1116,1071984270166769859),(1118,959381083128357000),(1120,169328482099236),(1122,113261375971486),(1124,96725281694003295951323168),(1126,113262516822174),(1128,7859114700806605160595),(1130,8781690634858308944030),(1132,8781695141208057561246),(1134,1035941175671111782),(1136,127008827916394),(1138,100065961246871),(1140,102266259726501),(1142,102266125508775),(1209,176480139853886),(1210,117111143178393),(1211,117111143178387),(1212,1040438728588681385),(1213,13289054361),(1214,1612398074918617126),(1215,1071986469458452675),(1216,3121509),(1217,1071983720075411625),(1218,14462598659850004201478),(1219,1582191371073917402547305542893572),(1220,2089281327771555914135819929124868),(1221,1892574),(1222,25502253109),(1223,25502294069),(1224,1720444884026351671),(1225,1148538865957069002),(1226,1148547112361484495),(1227,12433456811741953523718),(1228,3383607),(1229,4464575970687882510377),(1230,1071985919434211494),(1231,1541626551262151142884897198227460),(1232,77077802650513079706960030),(1233,1062978719374139562),(1234,1612350796187099174),(1235,175925887369241),(1236,120960574496915),(1237,8781708649255677542556),(1238,15168135351),(1239,15772475570),(1240,11437445230550093021225),(1241,207265190395972),(1242,999920078253678739),(1243,8154316667325106069658),(1244,1878059875398467634),(1245,140203705983135),(1246,2941239),(1247,33249408106538926319484966),(1248,544968543952085028),(1249,3088741),(1250,8191345281054270775475),(1251,1067474072664383642),(1252,62128984391748),(1253,1148554810352320734),(1254,131404995747998),(1255,3121515),(1256,60480320782389),(1257,199018987479114),(1258,1085496718316355754),(1259,1121523314097201315),(1260,1630365194897940522),(1261,1071985917487964323),(1262,2711877),(1263,1342104578082299938),(1264,8670987649669941141674),(1265,195720318345252),(1266,628946084140262211876436295748),(1267,1720444883825385534),(1268,8855310942778535436391),(1269,169328750534692),(1270,2449691),(1271,1892502),(1272,1121496924677259414),(1273,116554340130821),(1274,23576673217406601850388486),(1275,127008760996006),(1276,197370860912702),(1277,581655),(1278,1715923141249335328),(1279,508967238280904784),(1280,3088681),(1281,195719982514212),(1282,207264854605860),(1283,25502113852),(1284,140202431004822),(1285,3088753),(1286,3383679),(1287,2924853),(1288,136904768397481),(1289,1058467972921188506),(1290,120409812099222),(1291,210015244476478),(1292,2548021),(1293,210021687222334),(1294,50031940296729),(1295,3416445),(1296,1153061708514517182),(1297,1058467972921286810),(1298,129207314800794),(1299,3800398606792762212393),(1300,3481897),(1301,25502122043),(1302,1121500773102297238),(1303,4464607518428148195369),(1304,1724940787072729136),(1305,124834726101033898010509374),(1306,572008833682415657),(1307,195720653889572),(1308,210015244378174),(1309,16711590057),(1310,3448953),(1311,3088705),(1312,66527366266918),(1313,210015244501023),(1314,3137657),(1315,69827109437495),(1316,1148531167496462499),(1317,3449209),(1318,2629943),(1319,14765695181),(1320,13208440772759499882534),(1321,202867479502933),(1322,3416421),(1323,69827109437534),(1324,3416373),(1325,210015244394575),(1326,2629941),(1327,140754199961781),(1328,140754200436967),(1329,13020618931),(1330,178126521458757),(1331,130857454854370),(1332,1153061707843354831),(1333,140754603008207),(1334,2924841),(1335,1148521271623344282),(1336,8892402627248079167657),(1337,4685981958111276548134),(1338,196819494158374),(1339,196819964190790),(1340,1612358493171146822),(1341,3121461),(1342,23891599365),(1343,414364154624098340),(1344,16711614633),(1345,16711606441),(1346,3137893),(1347,1720444883556876367),(1348,8080529691030267969683),(1349,25502294108),(1350,23892639749),(1351,999919527357014163),(1352,71939794188723605458084010),(1353,11584834533905645584410),(1354,116559507824680),(1355,208914793062453),(1356,25502294075),(1357,1157564758922961065),(1358,495455339551440964),(1359,136904768397465),(1360,140754199945369),(1361,210015244501047),(1362,25502113845),(1363,1148547113099509926),(1364,1148554810352296158),(1365,195729781760005),(1366,3137917),(1367,25703579740),(1368,1153058409375244441),(1369,3407993),(1370,131400163336286),(1371,210015244632119),(1372,15704367109),(1373,945879890288464348213743673399),(1374,1085495069049110735),(1375,14899863702),(1376,25636626463),(1377,1035947767908507733),(1378,1071984270166999247),(1379,121510263562434),(1380,15772180658),(1381,819753549076562071),(1382,4685968441262798757943),(1383,104575551794423932041486355),(1384,4605276765550311644441555680910001317462802438),(1385,169328347856916),(1386,59380205322308),(1387,11363577188362316300313),(1388,25502122037),(1389,25502244956),(1390,27985272924),(1391,1441184320042999840),(1392,116560447348790),(1393,175925551824927),(1394,25502244917),(1395,1396149973036736534),(1396,175924880646176),(1397,572019282264440900),(1398,170982581846078),(1399,25502122061),(1400,25502244924),(1401,195720653889604),(1402,108208232837426736717086790),(1403,120960574455877),(1404,117107921231941),(1405,25502253141),(1406,1396148323769270294),(1407,8670825501388973662362),(1408,1612358492768493606),(1409,1121499673590669476),(1410,179225630400581),(1411,23958741052),(1412,209464213651492),(1413,1612358492768493638),(1414,210563725279268),(1415,210560637960224),(1416,1053968769662468258),(1417,210015244476475),(1418,70730351788226115544826010),(1419,70730351792736862132076738),(1420,195728505659460),(1421,1044962120432017571),(1422,8781690634857772146851),(1423,1153058409979224233),(1424,1720444884228071518),(1425,1612420065151172678),(1426,1657386792662171689),(1427,11946778787),(1428,1657386792527724585),(1429,1333127614860410888),(1430,8117526766917053014168),(1431,1148518522240155807),(1432,175934678728729),(1433,128658297348243),(1434,1860040527677153333),(1435,1612349146650828835),(1436,9408681751339450286230),(1437,824251651280019592),(1438,1071986469458731210),(1439,11216124833512066236456),(1440,3449191),(1441,3137895),(1442,3137847),(1443,13208364209366475661353),(1444,1062978718233223331),(1445,124257364697243),(1446,9482711950605160300746),(1447,136904701509768),(1448,1071983718196175011),(1449,195728975347780),(1450,572015983461122086),(1451,1720444884228038750),(1452,23958790197),(1453,72241988714110318246510746),(1454,1603340847884443689),(1455,128658296758419),(1456,14295400517),(1457,9150544428997608276117),(1458,572017631990104124),(1459,7859159751647963676819),(1460,14294753301),(1461,1612420071593664610),(1462,1387141674270367780),(1463,8670987650768714547362),(1464,115459204999272808166834215),(1465,4169446102448839639090),(1466,25703448636),(1467,1387141674136125481),(1468,1121496923267866760),(1469,414365254269968406),(1470,175926021586969),(1471,7600842277073078861864),(1472,17047691448),(1473,572023680713678942),(1474,3121273),(1475,8120926268),(1476,8121057372),(1477,5152346130433572181223318261956776),(1478,209465488818270),(1479,572017633064108124),(1480,855787295844245658),(1481,414364154624098345),(1482,5152326321881675633144491138433198),(1483,38387564232380472663433271),(1484,3121511),(1485,1148554260529397982),(1486,27985281116),(1487,1630365194897940554),(1488,1076460377775333538),(1489,27985150005),(1490,208913383776309),(1491,70730351788226115544768659),(1492,210015244632123),(1493,195720653848644),(1494,14832050289),(1495,8670992153819391287450),(1496,1603398575265251426),(1497,175929175818285),(1498,486442641329258546),(1499,14056914439506498437162),(1500,23891632164),(1501,569483248557709473859642834972),(1502,878300893853974677),(1503,17181909223),(1504,778263),(1505,1396237934436737074),(1506,3023169),(1507,486445388564701225),(1508,1896137496296480866),(1509,8338766090915047293074),(1510,9187523483888545759384),(1511,210019539738734),(1512,15168102581),(1513,837767947586076827),(1514,210015244574767),(1515,71032767638504118662086810),(1516,202317723713616),(1517,208914793455701),(1518,70730351788226115544473747),(1519,128656686538949),(1520,3984960623671788322857),(1521,15705358435),(1522,140754602614943),(1523,102266795630643),(1524,14899732639),(1525,69826236866615),(1526,1153061708514156719),(1527,140204444623079),(1528,140204444623080),(1529,170428262178854),(1530,17114800369),(1531,128655343566909),(1532,72544183289024528348135492),(1533,1121524412602065045),(1534,15637594249),(1535,1049439878985752726),(1536,1564831),(1537,1040435979809480854),(1538,8523251547150365376681),(1539,107606351922296704683245572),(1540,508967238280806460),(1541,508967238280642608),(1542,196819964190758),(1543,8670987641972017627331),(1544,116558434082900),(1545,140203706245310),(1546,1818819),(1547,1622111),(1548,210020009500782),(1549,210015244632135),(1550,1053958868621434964),(1551,229255422951492),(1552,1597590),(1553,8670825501939333480611),(1554,1720444883825385566),(1555,7010609527555859259557),(1556,25703579708),(1557,1044949475913965721),(1558,25502253147),(1559,855787295844130979),(1560,15168086179),(1561,1387190602873348146),(1562,8670825501939333480623),(1563,208914793455707),(1564,572019282264440924),(1565,14631469149),(1566,208914793455676),(1567,1387137825643929625),(1568,175925820301343),(1569,210015244181535),(1570,14094708658021262049327),(1571,208913383727133),(1572,25501802525),(1573,132507057873052),(1574,1004406083547447455),(1575,1896048432028991524),(1576,1121489226686472340),(1577,136904701313193),(1578,1062978720179642575),(1579,1040440927007817886),(1580,8707921672962852905130),(1581,1058467972988494031),(1582,112712626897052),(1583,121510263496884),(1584,175926021685273),(1585,140754199847065),(1586,15772065955),(1587,1720444882952609847),(1588,16108044397),(1589,195720318378052),(1590,14094150241908870070330),(1591,25502244923),(1592,855785096552505507),(1593,23891632196),(1594,208921840746604),(1595,1603421121025130564),(1596,1004404981955256466),(1597,109411956125732189210689610),(1598,139653681234029),(1599,210015244501051),(1600,1720477324451766366),(1601,128657491050589),(1602,111230030598389572188110872),(1603,1585318752055590937),(1604,13020446866),(1605,71939757146614470708412578),(1606,140202699243687),(1607,8892402629447102578844),(1608,72846562340430663319314588),(1609,14899667103),(1610,8818561578617231671459),(1611,131405465313438),(1612,139652607492189),(1613,3113005),(1614,128655075156022),(1615,279798931323641768027426439172),(1616,71939757254703061325463715),(1617,175925820317744),(1618,124805442617490),(1619,127558315794568),(1620,801725406336155795),(1621,136354072559709),(1622,8781713157803979694253),(1623,1396149973305188390),(1624,132507124949145),(1625,229255087276082),(1626,210563054059570),(1627,38387010757986372278476850),(1628,69520245219352135603650710),(1629,421968579602586680676597562990033339809798),(1630,140754199961753),(1631,1153058409979633848),(1632,1396185707433091094),(1633,11806425148020826218537),(1634,207265190436932),(1635,210565000028185),(1636,12212086874558538317828),(1637,15121652085187000624538223610226065412),(1638,13208440772759499759657),(1639,1441214007192395801),(1640,855785096552530073),(1641,1144041864204927194),(1642,572023680311025758),(1643,1387141124380311572),(1644,14899667097),(1645,195724143632487),(1646,15503646873),(1647,69827109306427),(1648,14647124667723489001476),(1649,1004406083547381919),(1650,571989591826178073),(1651,170978017976361),(1652,1153061708111863998),(1653,119860995498074),(1654,139654620758101),(1655,14093884491596361588791),(1656,574474002033287802400930152614),(1657,128657827389637),(1658,14765694997),(1659,11364185258425120677941),(1660,50581494734884),(1661,1603340845535633449),(1662,25501851677),(1663,1044951675071643784),(1664,1387155418434150429),(1665,1720444884228071486),(1666,954869784503320722),(1667,1071986469458256035),(1668,1445688469291941908),(1669,382840057146810393),(1670,12987016786332638355488),(1671,17614096474918247351157474233877225490),(1672,6375850044),(1673,1117014763647205430),(1674,234991013062435423517473174738464529231097268984217606),(1675,136355146301539),(1676,227056332455986),(1677,1144014369366466619),(1678,1873567268135690290),(1679,1153061708111470767),(1680,132507124949218),(1681,98966247743540),(1682,8855491096657959706676),(1683,128654940856372),(1684,8154289629232989634696),(1685,50581494734889),(1686,9150639029325103300719),(1687,14899470489),(1688,1715904446934171668),(1689,175928102076476),(1690,136905372786872),(1691,23958749244),(1692,162731278016529),(1693,1715941281177722930),(1694,1062978720179380399),(1695,1607854893543809118),(1696,1116958684661334040),(1697,9150512897751291936888),(1698,1896077572711030825),(1699,927840490963058740),(1700,14056698240332883968026),(1701,175926021677081),(1702,8670969634721742938284),(1703,140754603040975),(1704,25501851693),(1705,136354072313941),(1706,98966449619093),(1707,175930383753241),(1708,195719982325801),(1709,69825162862617),(1710,14056842373115293614154),(1711,1342130966160039973),(1712,1071986469458690123),(1713,810733705035440277),(1714,1333094629511577608),(1715,162731278016519),(1716,120960977551519),(1717,12765570287405265018909),(1718,990909028090732696),(1719,15772041379),(1720,15772082339),(1721,75262569062031781549850772),(1722,1441185969578876953),(1723,1441221703706779673),(1724,15168102547),(1725,14647093112288856678418),(1726,14765695045),(1727,8117553797862142673048),(1728,8191345281055881330840),(1729,8892389116999288766630),(1730,231454110531634),(1731,215509514117186),(1732,136905171460322),(1733,14295400541),(1734,14294949909),(1735,209461126324249),(1736,16712081592),(1737,2292105426830165765949484571869188),(1738,1044943978355826841),(1739,1387141674135920659),(1740,1396146124410445846),(1741,41376886793488085464959554867162308762),(1742,103915929829525),(1743,1387163115082653732),(1744,14295793757),(1745,9187334333254019203238),(1746,1896074820777844772),(1747,963211045192985788600021024774),(1748,1607847196761096233),(1749,828755250974539926),(1750,1603402427918024802),(1751,1441214007192395808),(1752,231454445838377),(1753,1333127614860410916),(1754,486445388296265769),(1755,855786745484386458),(1756,954869784503271545),(1757,209464213651524),(1758,1121528812326649992),(1759,7859159753297432559769),(1760,9187437918794227794073),(1761,25502122029),(1762,1116999371088658578),(1763,7010591510958326538409),(1764,120960977592474),(1765,209463542431794),(1766,1080970574069645421),(1767,1751954682080706564),(1768,1724175665335251888982071854546948),(1769,14124447072712326717601454937149063172),(1770,28186607676),(1771,208912914014261),(1772,122058811130002),(1773,76775940184530792657961058),(1774,1396185707164614694),(1775,8781713157805590405295),(1776,210015244656719),(1777,14020381282764743458908),(1778,12175256455500821782597),(1779,851282594758877330),(1780,981897982089142466),(1781,7748737179928536990979777603788882),(1782,208914457665605),(1783,1711563576638349353),(1784,117572721930475793989894150),(1785,589329282504743889796995547298),(1786,995399983804268701),(1787,75264524651094624347521176),(1788,28186476597),(1789,414364154624098324),(1790,46732801359897),(1791,72544035516921255206125620),(1792,579412764798963876194101248154),(1793,175926021627952),(1794,11806195459490819924005),(1795,1724948479962685481),(1796,9408897926320587399322),(1797,1144045709810909342),(1798,8781708649256550097071),(1799,21542699061),(1800,8855491124149307170868),(1801,1396149973036736550),(1802,8043739782374401204373),(1803,23891640325),(1804,16175161575),(1805,970660447901263577446470516742),(1806,13020602547),(1807,127005808066706),(1808,927841590474686518),(1809,1044962122311164070),(1810,8781695141208057569449),(1811,1896052830545289252),(1812,130306960498860),(1813,136901614280841),(1814,136904701288617),(1815,873801144262352950),(1816,918837140670292132),(1817,122060489261253),(1818,69520023853916902279889046),(1819,1080985971058180305),(1820,102266795696182),(1821,8781713157805590503619),(1822,120960574726297),(1823,126454038577237),(1824,23958749237),(1825,990912328102273171),(1826,124808798503109),(1827,1144034165945254038),(1828,1058467972988494019),(1829,209461126332448),(1830,175926021586989),(1831,25502253115),(1832,7248191529),(1833,1121500773102297111),(1834,136904768413849),(1835,195720318345284),(1836,136905372377257),(1837,25502064669),(1838,5152326321881675633144491138203818),(1839,345766766418777594156807548149522566054050),(1840,15168135349),(1841,1387141674270367764),(1842,169328482099220),(1843,1441203012210491421),(1844,1387141674270367785),(1845,113261375897751),(1846,175925820317721),(1847,210015244476471),(1848,195720317820963),(1849,62128984334404),(1850,1396146124611698710),(1851,14765695171),(1852,11806753976772442914868),(1853,1153061707239186583),(1854,102265051635863),(1855,131953878474810),(1856,131953475821620),(1857,121510263619757),(1858,8191340768108593004690),(1859,837761893560393765),(1860,72544035516921254399918133),(1861,486442642000461874),(1862,1053963822665654466),(1863,837769598329061427),(1864,572015983460802601),(1865,209465488687163),(1866,69826236891195),(1867,986386185600532627),(1868,69826371223611),(1869,13356212885382383886434),(1870,1144046262183952436),(1871,1076489515638841396),(1872,572016532612939831),(1873,1144016572014460980),(1874,1873567271356948535),(1875,11216124826914795118632),(1876,7047457964312231051411),(1877,106663500832919),(1878,1153061708514443471),(1879,6789163014333828087944),(1880,8633886944255435137076),(1881,1818831),(1882,66196215737755668879589533),(1883,1148544913472209071),(1884,1040456320707346486),(1885,7637866384454172639403),(1886,119860459299015),(1887,860282098304696475),(1888,71939794188730202729169068),(1889,2285845),(1890,927843789497942074),(1891,584378731273516566066379456674),(1892,986405430141468826),(1893,9408839380075791401135),(1894,819742003801809045),(1895,999899183438823573),(1896,121508518387863),(1897,9408839397119228428474),(1898,77077839544019370745839802),(1899,1121523314768527556),(1900,25502244949),(1901,69826236604441),(1902,1067454278904684692),(1903,121508719968428),(1904,121508719968421),(1905,1144046254264148023),(1906,633902376736029476273035395222),(1907,8744603467186022228116),(1908,855784546461098137),(1909,959366237238042777),(1910,121510733455532),(1911,8781695141206715383966),(1912,1148545463832141990),(1913,1085498917607686291),(1914,7010609527555859259555),(1915,60480320667690),(1916,614082641722238621718240624804),(1917,120960574849045),(1918,145655974592827369775372087065332959723524),(1919,631415313429530980201629188242),(1920,1153061707843092655),(1921,25502294107),(1922,1441214007326613529),(1923,53171411944244758420256114985530343428),(1924,1148544913472151727),(1925,136904768413865),(1926,136901614297225),(1927,1067474072261599404),(1928,8523224525002509721750),(1929,6936804533563976556697),(1930,77380661380285835404099735),(1931,76773947729005798654902398),(1932,1148548761762881719),(1933,17114652846),(1934,1148549312122437783),(1935,9408879910273146044591),(1936,130857387237542),(1937,8781695141208057634974),(1938,27985281115),(1939,64079267288767121828520082),(1940,127008827957394),(1941,855784546662473897),(1942,77077212282643476689174679),(1943,1148554260529266878),(1944,1040432131384615062),(1945,508967238280642601),(1946,1040435979809628329),(1947,1085498917339250839),(1948,1076489519061254295),(1949,1148547113099706558),(1950,131406606360739),(1951,1144027566728003710),(1952,77380144857966262831538351),(1953,15504007351),(1954,8121098293),(1955,72241878051680066983215262),(1956,175926021627936),(1957,1148549312122642583),(1958,127006948999314),(1959,9408668240539762811033),(1960,959374484850278546),(1961,124809335447747),(1962,873798945037607058),(1963,3984775975537310318618),(1964,1085498917607686295),(1965,1053963273782206618),(1966,842270998262964375),(1967,596759038692808011505621967018),(1968,72846562340430665466871964),(1969,8781708649257825312970),(1970,4464575970687882534953),(1971,999920078253883589),(1972,76775645036643200524779588),(1973,14765744335),(1974,4685959437364360675390),(1975,15503605923),(1976,15168135331),(1977,76775645036653097337471014),(1978,76775275867556958490837105),(1979,9187325324955051434148),(1980,4685954936513512267817),(1981,1144042956669263940),(1982,74962034928231246239137854),(1983,15503679651),(1984,1603417822490198084),(1985,107603032057855374235811908),(1986,15385638526242488909892),(1987,579425458261770350928469721150),(1988,15638184133),(1989,1053968770869780564),(1990,72542412176404673762861118),(1991,96722551909212737309032510),(1992,1612349146919657510),(1993,792351145240270752832425869374),(1994,1414164371814653978),(1995,1603413424443506756),(1996,584378126589245830967124770979),(1997,837756402512601234),(1998,918833840860192924),(1999,1080966173673971770),(2000,1144046262184001594),(2001,9372026979811342057640),(2002,1148531167496429731),(2003,1950120765219479577),(2004,1607924721591763006),(2005,76775940184558277226954814),(2006,76775645036653102304133246),(2007,1062978719843868847),(2008,14130777976444977340457),(2009,5152326321277028039691763987284030),(2010,5152326321277028224347050256924734),(2011,68311208692247067823997091),(2012,1062978717494927523),(2013,139648178307193),(2014,139654688800952),(2015,9372067517705882099863),(2016,999920078253711519),(2017,120960977461407),(2018,5030621960134914585735153843691683)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475392,get4 s2475392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2245ac6cb1169 0x3f1e20f805903ba 0x245c4b28c7d1b69 0x3e1c6dac9291272) (w 0x25bc5ac8c769f0f 0x178c6348f6d1252 0x3dbc7e38be31f0e 0xaa41d5840f1f8a)) (q (w 0x4ac17783cf054a 0xd945ef852d0ab2 0x3f0c00783d51eb6 0x3ee47cc8f6b1162) (w 0x22c67b58fc3001e 0x3dae02a8057074d 0x25b27b6c48f0d69 0x143447a4f8789d6))) (q (q (w 0x6bc7dcc93b1f33 0x3f1e63486da9f8b 0xcc7e4c4050d89 0x10ec28280a50656) (w 0x15ac1ef83a50a66 0x3e6a195c3a50a5a 0x179c7d94f9b8142 0x22c41954fcb8bb6)) (q (w 0x3f360d7893a8657 0x44006888d0841 0x3f3e285893a911b 0x213452586c91f01) (w 0x3e067d48c770dda 0x1ba676cced12a5 0x14cc099836f1f92 0x3ea619583a51162)))) (q (q (q (w 0x28224d2c1f31349 0x14c421d89931cd6 0x15647c04fd1874a 0x3f441d5840f1ece) (w 0x3f567d485e11fa7 0x3f242ed85a31359 0x3f2a7e4cfd305d2 0x37ca7e5c559081e)) (q (w 0x3f247e54df38bba 0x3f447e98fd51ece 0x3ea419588b10756 0x3d9e0998c888657) (w 0x13da7d4c5690021 0x3d6c0c28fc99f36 0xd1c185432b8656 0x331e6638c7e9f97))) (q (q (w 0xda7e8c3430da1 0x140473580f30862 0x440068c889fa7 0x24827ebc5691fab) (w 0x3a1c48d4eb19d62 0x3f6e170830c9fb3 0x3f765ef840300e1 0xdbc36284051911)) (q (w 0xcac4588f5b0266 0x3f7e03b83dc8657 0x3f8608583290225 0x3f8e4b5861912dd) (w 0x3f964a086191285 0x3f9e49f86451285 0x2352692cd251251 0x17b41ad4fe98d0e))))) (q (q (q (q (w 0x2d9e1738b668bdb 0x3fae27b809f0a09 0x3fb600684b91c85 0x3f764da8fdd0a59) (w 0x3fbe1588cad1d81 0x22361d2888d0a65 0x130472280571d81 0x3fbc446852d16de)) (q (w 0x258a446c3a50a62 0x3faa5b7c9711f0e 0xac44bf806f0876 0x3e1e458832b111a) (w 0x3f5a7f8cfc90a5d 0x3fc47c388b11f86 0x22c4195888d1f86 0x316e62d800c911b))) (q (q (w 0x3e1e158897f00dd 0x3fce30783710a65 0x3fd62f085db0d11 0x1c47fa850b1a85) (w 0x1bdc2608011103a 0x390c2968f871fe6 0xcac45883a50a62 0x26d46ec4531911a)) (q (w 0x22c47fcce491fef 0x25ba7fdc88d0656 0x3b342824f759eea 0x10ec4d484f71ffb) (w 0xcac45883cf1f0e 0xcae2988fc3111a 0x22c420d8fed1911 0x3f0c4468ffb0656)))) (q (q (q (w 0xe84187432b8a62 0x5540c281348a63 0x2b52458c535111b 0x3e024d4cc6917c6) (w 0x25b256ac5590756 0x2f7c29a4f879392 0x2e727fdc075030a 0xbb40384b9d98d2)) (q (w 0x15ac7c44fff85d6 0x400e3828a5ea003 0x1c0c7a0c2b11e81 0x634222900107c6) (w 0x1fbc51950059f12 0x31a436c883f1072 0xeac20790051467 0x1564800832b0a6e))) (q (q (w 0x401e2f090059f12 0x14148038fbf07bd 0x3efe80290010876 0x15a47f78e6b0a09) (w 0x10ec7c4818d0a4a 0x1b27dfcfbf0656 0x319403650058156 0x3c2d08c58a00f)) (q (w 0x13040084c5984a2 0x402e19e8fdaa013 0xc3a806c1c300dd 0x248a807c15f02c2) (w 0x2e94808c9250e3a 0x40562b4800ea027 0x3f968098fe50db1 0x254c809c50d1205)))))) (q (q (q (q (q (w 0x40660d78946a02f 0x22c600a84711161 0x1b1463282e700d9 0x149437b860aa037) (w 0x182c2608688a03b 0x11bc344501f8a4a 0x3ebc129860d0c22 0x408e563832aa043)) (q (w 0x1402298c2e30a61 0x3e1441450258ad6 0x31a44d986c89f0b 0x15bc33c88169367) (w 0x40944e686f8902f 0x3c7eb50278ad6 0x40a628085691faf 0x634283502b87a2))) (q (q (w 0x40ac1f2902d8312 0x1b0c2d09004a057 0x40be17781e4a00b 0x3efc3818f412055) (w 0x40c6222843b2002 0x24ca7c2cf850d91 0x40ce4af89111eca 0x40ac2ac8d3d1465)) (q (w 0x10ec2f483ab1316 0x400429b9031081e 0x3222519c32b1f7e 0x1b14818c2f105de) (w 0x3fee0c68ffaa06b 0x32b481bc5250a01 0x40ae776902b0562 0x26a25d5cbab12dd)))) (q (q (q (w 0x3222815c5372056 0x177c81550398bfe 0x17947df840f0876 0xcac81190011466) (w 0x408e12986109467 0x2b541ea856f0021 0x25a42c88f8695ab 0x103c56a8e329f0f)) (q (w 0x2b567df8a331ff6 0xdc429a818d2011 0x100c3088faf12fe 0x106c56a5009880a) (w 0x28ce7df8a332012 0x2b561e782e91c01 0x380615482a50511 0x26a2815c2e3205d))) (q (q (w 0x178429b840f0bb6 0x1f6a817c32b1466 0x18942c785a90fe6 0x39ac5bf80190216) (w 0x67462c88dd001a 0xeac1ea83d7102e 0x130454780708fb7 0x40dc30782b11fea)) (q (w 0x94c3ed90210b42 0x112422285e70bb6 0x10842a984f11dda 0x17847df840f0876) (w 0x40bc19584931466 0xcac804902e8657 0x193c4b3432b9f7e 0x19044af47db92c2))))) (q (q (q (q (w 0x2fda3edc7db0c8a 0x25323f9c6dd15b6 0x28ce4b488178a16 0x14b47f8807517bd) (w 0x31660068134951f 0x3eaa7dfc3b31281 0x31aa7d5c9450766 0x2502804c933193a)) (q (w 0x260456d502198e6 0x408263bc96b18ee 0x2542804d0090786 0x3efa810c9010a1a) (w 0x39f42824fbf9632 0x10841d2853300aa 0x25c281bcac7205f 0x40ee2078f7b9ef6))) (q (q (w 0x1b244148a551f7d 0x40ec7d5cfab1f02 0x3efe2eb8559081e 0x402281dcf892002) (w 0x3e04364882914aa 0x319c5428c6a9f03 0x25144b489370c3a 0x1b142e08338a07b)) (q (w 0x40fe0c38f9a8b83 0x24b2820c1d3120d 0x2f9c74750438786 0xe143c387e89d1f) (w 0xbb43ee87cb0f8e 0x266a3c3c2e105d6 0x1f1c3f48809075a 0x31c74787d50f96)))) (q (q (q (w 0x15421084f701a2 0x41167cd830e9337 0x284823cd0700d9 0x41262978ff10d06) (w 0x24fa456cafd1159 0x26644568fd91406 0x20a44138a5514b2 0x351a456ce8f0d92)) (q (w 0x2dfc7628d430e66 0x40fc2994733801a 0x1684019504b8a5a 0x413628286c501e6) (w 0x1f843e38cdf0fd1 0x34406480591a0e 0x974063806ea09f 0x934399505180b2))) (q (q (w 0x1834827825720a2 0x3b1466f8d42a0a3 0x3b163338ef31e7e 0x3f6449f8a050d91) (w 0x413c829c1af128a 0x412620790490ab2 0x6bc4a28a57128d 0x10ec3c3904ca0ab)) (q (w 0xb0c1594787a076 0x266c399821500b2 0x413c82885a10c12 0x3fc4825855908de) (w 0xcac817841f09ee 0x175c80087870876 0x7cc1e0499ba076 0x2dfc46e8d431c42))))))) (q (q (q (q (q (q (w 0x18f43338ef30cca 0x1e1c81d85d71336 0x108402b8b8a9337 0x412427b4ff180e6) (w 0x11148008ff1083e 0x3fc64cd903b0bae 0x5ec088901b01a5 0x14bc0a880a11cfa)) (q (w 0x156480d90548223 0x180c27b8b630222 0x3fc431e8d69074a 0x40ec22487871336) (w 0x411c02c4111a002 0x2e2a3c3c125025e 0x14bc0c580ab208e 0x35a423480730f0e))) (q (q (w 0x2d8e82584f69337 0x1cca088c5e50221 0x183c361846f061e 0x9f4161827f0c1a) (w 0x34427f8c6b504ea 0x1f1c76283850766 0x3bcc332800f0fc2 0x3b163818ff10cce)) (q (w 0x3bc0d788ad1289 0x1b0c802830f01b6 0x9d413e827f0c1a 0x1e1c68386b500da) (w 0x1842077cec50e06 0x2aa456c5a104a2 0x15640c5905505ce 0x22b4036812f0a6a)))) (q (q (q (w 0x180c80d9052915b 0x3b14077863d115a 0x3bb42f284450bae 0x4442498ac709e2) (w 0x3be800903b081e 0x4462d082570c19 0x141404fc09f1911 0x3b161c58360915b)) (q (w 0x40f2779c3b91255 0x2f4c2e08ced1f02 0x14cc6b485591cfa 0x10841d280550a5a) (w 0x17062f4840f158e 0x2f7a7f8c279061d 0x40fc27b50058976 0x3dba547ca8f1eb6))) (q (q (w 0x3cc7c0501b85ca 0x14042828c890ab2 0x3e1c63b85e92036 0x250c2c889c89f03) (w 0x14dc7c081af1282 0x10ec80085c1151e 0x1706077832b081e 0x14b42998b5f18f1)) (q (w 0x10841d280550bbe 0x2a16542900898f3 0x31e27c0c4eb1269 0x212c60c4c79951e) (w 0x10ec2ef87db173a 0x400463c853718ee 0x1706077840f0b82 0x2e7637f90050a59))))) (q (q (q (q (w 0x23b260cc98100d5 0x3ce430685d3049a 0x14044f7856d1cd6 0x17a421d859918aa) (w 0x248263cc5c101de 0x2a5e49f8961152e 0x18327aac2ed1ea9 0x2492804c67b049a)) (q (w 0x1a22817c943174a 0x674085503b80e6 0x3c5798018a07b 0x70a579c00d11ba) (w 0x19ec656503f83fa 0x296417e8e9ea08f 0x32540e286c91052 0x397a17ec06f0222))) (q (q (w 0x3a3c17e4e5f801e 0xbac7fe42fda09a 0x2b472f806f05fa 0x397e2d088ac85fb) (w 0x33406880c705f9 0x3cfa17ece5f00b2 0x27a646e800f13d2 0x295452b82991755)) (q (w 0x183431e86c91052 0x27a214cc559049a 0x397c14c49e9801a 0xa662b489e905fa) (w 0x295c4148a551755 0x184431e858d0d92 0x3bb4292824d195a 0x1564207829909ee)))) (q (q (q (w 0x27a421d9037083e 0x24c214cc5df0ad2 0x250a17ec93f18ce 0xbf4322893518ce) (w 0x400414c8b6e9757 0x170463c85df1f12 0x3be7c4856d01de 0xa6630582ab0c21)) (q (w 0x21d22e0c3531091 0x24da5a8c8d516a2 0xeb44964c7985b2 0x3a7e1d689349cbf) (w 0x9720ebc76103ad 0x976029812900de 0xd841ae8297048d 0x36be6d7890e8ec3))) (q (q (w 0x3cfe47b8ccf1215 0x1a227fec1710241 0x40363068c97201a 0x4126170833b0611) (w 0x220212bc2572019 0x33427b488188de 0x2eae5d586e8a09f 0x24ea828c3b3127d)) (q (w 0x346c4a350538a92 0x415605280329a37 0x415e4a080451245 0x41664a180451249) (w 0x252a82dc6190d25 0x355c47e505d8a16 0x298c362505f9282 0x418e5158942a0c3)))))) (q (q (q (q (q (w 0x41961c283951235 0x1b741c28ad91235 0x41a60f98bf2a0cf 0x41ae5158aad1751) (w 0x2f4a749ce931455 0x352836c5331ad2 0x41be18783090696 0x2f1a838c5491295)) (q (w 0x242c48e90738c4a 0x202414a87d4a0eb 0x41de3e587c70032 0x212283cc3ad1261) (w 0xcfc7ed86c5036e 0x71c515507b85c2 0x248283ed069038f 0x1b1283fc90f10c2))) (q (q (w 0x3a2448d50818c06 0x228463290769d13 0x245c14a8938a0ef 0xa564a3896512de) (w 0x2e5614c88811729 0x24cc4af882d1221 0x2f7c03a8f9aa107 0x24e2842d04b1eb6)) (q (w 0x25944b78917105a 0x330c4835087928e 0x163c7394cc3926a 0x39ce4b2896f12a6) (w 0x24a281bc43b206d 0x38d2844c91720e6 0x3194456508b813e 0x423681b84f70876)))) (q (q (q (w 0x1fbc3908b1920bd 0x3e2282fc84d10a6 0x417c640908f8ab2 0x40dc2078e3d211a) (w 0x179c3828a5f052a 0x418a81bd00101de 0x287c83b858d1392 0xa5614a8c811096)) (q (w 0xa5282fc6450145 0x1c1452f840f211e 0x40dc29b89a90bce 0x3e8c80080ef081e) (w 0xa5607785e72002 0x1bc038806d13d1 0x3bc2f082949353 0x246c32086f2852b))) (q (q (w 0x6bc82b90591212 0x3bc2ed8294a06f 0x182c14c868881df 0x1a263318f60852b) (w 0x24da7b0cfb7001d 0x3df67be8fb78772 0x242c4a68e911259 0xa6c3bd4e919296)) (q (w 0x418e3648968a0af 0x41de0198a091351 0x2c62846cdb90fd1 0xe045198b07960e) (w 0x15a4007825506ee 0x42345a4852d1ad2 0xe9472182e3081e 0x3dba519c0ef0656))))) (q (q (q (q (w 0x390c519908d05c6 0x2532519c0ef074a 0x6d4837508d8a92 0x3f1a847c2e306ee) (w 0x42462d487f11082 0xe04849cbe318d2 0x176c83b8b49211e 0x10ec02a8a330bc2)) (q (w 0xe94721840f0842 0x8ca519c0ef0656 0x2b1c51942338596 0xddc1278dc48597) (w 0x107c17183a100b2 0x38f427b80d10192 0x28ce07782cb0656 0x1b1412782530b45))) (q (q (w 0x107c1d0805906ee 0x3bc19580d105c6 0x28cc2ed82cb09ee 0xe8461385309467) (w 0x28cc24984f11dda 0x3bc19582e30596 0x28ce12d837e8597 0x17ca613c3951879)) (q (w 0x15244a74dc59002 0x42561dc8930a11f 0x3fa2771cee31269 0x3fa6037807100da) (w 0x2ede30c8bb71879 0x1f8284bc2ef1fd1 0x2bae00c87df15d6 0x16747b0820b001d)))) (q (q (q (w 0x2e7284cc2ef0417 0x1564575509b8ad6 0x174a575c40f1fba 0x28c284ec4bd0982) (w 0x2baa518cb210c82 0x3d6c099909b1efe 0x2bae2eb80ef0656 0x426e19586731825)) (q (w 0x322484fc2f10d89 0x4286575859901de 0x96c007813106fd 0x315469e90a105de) (w 0x2bae077832b15d6 0x16262ac3b91265 0x14b429784890256 0x3bc2b58fdca143))) (q (q (w 0x428c66a87e0a147 0x390c3f487d50fbe 0x3bc7ee855919e6 0x2c1c4b44cd595d6) (w 0x2f8c20789b2a147 0x1f6c37449b396de 0xddc12a9014a14b 0x2bac80089b2a02b)) (q (w 0x258c32789d09367 0x376c7c2892712d2 0x103c29685e508ae 0x2bac8008be30596) (w 0x3e148514ddb9366 0x429e20790018702 0x7840e085691ec1 0xcac8538377185e)))))))) (q (q (q (q (q (q (q (w 0x35a45758cd505de 0xb2c0778ddb19e6 0x3356583896a83c3 0x7864d985e503c1) (w 0x26ce487864f1221 0x28126edc2c90d69 0x1f543e586c903a6 0x3a502c7e90fba)) (q (w 0x28142d08ca1192a 0x32564da89c50506 0x2a4481586a10511 0x103c2f48c9506ee) (w 0x14b42378aeb0656 0x3534129852f0262 0x1a8616581e101de 0x26a235cc6b915e5))) (q (q (w 0xa0c812900d0b42 0x94c09889b5138a 0x1fa403786b895e7 0x1794579837705de) (w 0x4c4129843b0d42 0x14b42978d4d08de 0x3bc195840f136a 0x3fb2350c1e115d6)) (q (w 0x15c417881331c12 0x32560c580aa95e7 0x1842519c2ef1465 0x18327b0c53306d6) (w 0xd9c3f487e1156a 0x2ad43f0500d85e2 0x2ad6721860b0fd2 0xbc41b3806f1cb9)))) (q (q (q (w 0x645c187e086cf 0x3fb25c1c7e90faa 0x1640ae8b83192a 0xd9c1bf825304b2) (w 0x14ac51988810ab2 0x22b427b4b839ec2 0xe962ac8ab5074a 0xe9455acaf31409)) (q (w 0x78407782cb081e 0xe96575843b0d42 0xe943618f6706f1 0x308a1d2c0ef0656) (w 0x31243924c2385de 0x17941d24c958e62 0x784077832b1846 0x28144cd8fec874b))) (q (q (w 0x964303805902ba 0x1564806837f04a6 0x122455a8f610a56 0x2f5a303c40f1ec2) (w 0x20224cdc6c30a56 0x1f2c19c81d31382 0x1fa43ee80350066 0x181c361899b1c86)) (q (w 0x14ac51946078702 0x111430349c19692 0x1a844e08aeb0596 0xe9419580ef03c2) (w 0xbc483b43a58bca 0x1a844e0852b06f2 0xe9421d832b01de 0x41da303c1e115d6))))) (q (q (q (q (w 0x1a844e086071c86 0x10ec19580ef03c2 0x41da303caeb074a 0x12244e08b8315e6) (w 0x1c435c4a059ec2 0x390c6b487e900de 0x10ec3038a051336 0x103c35089c1074a)) (q (w 0x78457580ef0656 0x26a21d2c5e103c3 0x14ac1bc85db05e2 0x1a865a586108c0f) (w 0x390c29989a90b32 0x3bc61181e10c0e 0x1f2a303c3a50656 0x29bc2f38e2f01fe))) (q (q (w 0x184235cc52b06f2 0x8cc3e5437386e6 0x202437d80ff0d96 0xce440f82530c0a) (w 0x14cc35086c306ee 0xcc03780310d72 0x1f5400c87dd006a 0xb2c303909b15e6)) (q (w 0xcac0778c2303c2 0xcac6118ff7074a 0xd9c362423381de 0x78425c899b0bb6) (w 0xb2e19580ef1382 0x3d841b3c5991351 0x3bc4e082cb1c86 0x34dc2d442cb8656)))) (q (q (q (w 0x1f5400c858f0c4a 0x103c165909b15e6 0x27041d282330702 0x1832165c32b01de) (w 0x11bc0378ff506ce 0x82c12b43678bc2 0x11bc07783670b42 0x420437f420b8bc2)) (q (w 0x4c41b582830416 0x14b42978d4d138a 0xcac11982cb136a 0x2022105c1e101de) (w 0x1f543e589ad1ef2 0x390c2d187df0fc2 0x4052119c5d50bc6 0x1564119825785de))) (q (q (w 0x26a2141ccf31ad2 0xb2e6798e430bb6 0x33cc6b4828304ae 0xbbc77a42578ad6) (w 0xcac12b8fdd2142 0x95e10581e101de 0x33cc2ac82330595 0x287c7e342338ad6)) (q (w 0x33543ed86e91096 0x3dbc2ac840f074a 0x14cc1b483810466 0x78412b820b19e6) (w 0x1c045f6428381de 0xe0420790908597 0x3c1658be318d2 0x8cc7b782830ade)))))) (q (q (q (q (q (w 0x14cc1b48d6903c2 0x3bc12b820b19e6 0x3dbc2f090928467 0xe041198fdd138a) (w 0x3bc207820b04ae 0xa6400841e183c2 0x162105cd691102 0x8ce12582ab1eda)) (q (w 0x1ad212bcaa31265 0x3df2141c4b50982 0x9d47c2837705d2 0xb0c14443678506) (w 0x7941b380110496 0x1646769001002e 0x103c20c841b0bca 0x1014105812b0656))) (q (q (w 0x78420185331ad2 0x9d4141801086cf 0x1641d083770496 0xcac1b382e30832) (w 0x100c2998d690256 0x13484e436783c2 0xa0c13a837705d2 0x8cc144436b8022)) (q (w 0xe96202836b0586 0x5c00882112139 0x1ad415185d28c0b 0x26b430286078cda) (w 0x10041d28059091e 0xe9600b81e5080a 0x16413f84450d69 0xe942b480110cda)))) (q (q (q (w 0x14cc09585d90656 0xd9c0f084031ad2 0x4ac19583a518ba 0x78420185331ad2) (w 0x97a1d2c3670bb2 0x8ca1b5c01706d6 0x10141bb836b0542 0x4416482828467)) (q (w 0xe841cf848f0c0e 0x17641d282e30466 0x35a4200832b06ce 0x101410585330256) (w 0x2e3a119c1e10806 0x80c15942838a92 0x8ce38182328407 0x1bb412b8b211dc5))) (q (q (w 0x1b244138a0d06cf 0x1904141436b8ab2 0x25a44a8896d0c32 0x31aa1b5c55906d6) (w 0xe964b4896d1a7e 0x10147bd89ad06d5 0x82c119841b081e 0x15ac0f08403080a)) (q (w 0x1bb432790948467 0x1b244138a0d14ae 0x25b430b83a486d7 0x74c48543a592d2) (w 0xaac2e94445923a 0x3efa302c25f054e 0x8cc20184050416 0x142c1d2423383c2))))) (q (q (q (q (w 0x8cc20d8f691ef6 0x10141058559081e 0x14b42b581e10806 0x4112119c1e10806) (w 0x193c12b43a59bce 0x178411946078dd2 0x31ac67d89108d43 0x1f7e2758ee28d73)) (q (w 0x22064f28bf91f6a 0x1ae635c8c6b1245 0x24b24e0c83f0fde 0x35a47d449c58a92) (w 0xba444049e58806 0x424c125838106ee 0x103c20c85db00b2 0x8cc19589e50bce))) (q (q (w 0x4ac35084050416 0x15ac0f084030a66 0x220626086868833 0x27962b4856d0021) (w 0x28167d98a852149 0x39cc50290031f45 0x103c54785e70bb6 0x100c202820b0466)) (q (w 0x1064350855903c2 0x784201852d0ad6 0xbbc127837e83c3 0x10661788c888467) (w 0x149c77682331b6e 0xcac07784930842 0xa644f240ef83c2 0x3bc20281e10a4a)))) (q (q (q (w 0x3be20d80ee8467 0x25a44b1864f0c3d 0x3eac29b8b911f0a 0x15ac63b85d70bca) (w 0x156429b832b081e 0x155c0b082330a4e 0x10860f0849301de 0x15ac7b4850b1f0d)) (q (w 0x156429b840f0842 0x8ce077823303c2 0x40dc80c44218bc2 0x424c1ca90108d43) (w 0x1fc4420837905c6 0x28166348be30b52 0x250c542cd2b1249 0x7cc7b94a8f9226))) (q (q (w 0x2ad64898961126a 0x251c4d289bd20d1 0x259448b896b1272 0x155c0b08a04937b) (w 0x7cc4994a058a6e 0x16a460686171222 0xd9c42687ef1682 0x2ad45f187db17f2)) (q (w 0x1a841708ab5137a 0x391414a8a050d8a 0x15a407785e70bb6 0xcac20784210ad6) (w 0x149c29285590926 0x3be7c4823303c2 0x23020f0c5970b75 0x2b6449142338f12))))))) (q (q (q (q (q (q (w 0x242c0f9892c8657 0x28161d98d1a8843 0x428c55ac395124d 0x44098853495d7) (w 0x258c58589689697 0x1fa47b287ca9707 0x1f563ee88090faa 0x237c457887b04d9)) (q (w 0x22ac43b826c9013 0x3ac440489e711b6 0xaa412f48098dd6 0x20225ebcb9106fa) (w 0x1b244138a4b141a 0x2fe602b8e829013 0x3bb2676c46b0021 0x196c3984cfb9b6e))) (q (q (w 0x11bc332860a9a6f 0x379e7d78c349a7f 0x38ba6efc6671bbd 0x346a14e2f85d2) (w 0x30f650f8c3c9cbb 0x3bb40b0848b0aad 0x26d46db83790a6a 0x27c27c4e738266)) (q (w 0x3bd6213840c9d07 0x1baa7b0ceed09f5 0x12fc14a4aaf955e 0xa56238840d0c16) (w 0x17fa25fd0331245 0x4c400745ff85e2 0x3da6177837f0566 0xdae1b58c55097d)))) (q (q (q (w 0x12fe1e883cf001d 0x3db61bc852710d1 0x351a7b9c56f1d59 0x23746a18b7f1eca) (w 0xeac1ea83d71c42 0x3d967f689b49a87 0x350a721c4751c85 0xf5c1e983d5001a)) (q (w 0x3de6776852e9a87 0x42527bdcfb712e1 0x1bb43748ee30c8a 0xe2c169835a9efb) (w 0x3d860688f609f0b 0x3cca7c3c0e50065 0x20144274f33870a 0x250c4c889349f53))) (q (q (w 0x24fc32789409f57 0x3cc21380369f67 0x212c1ac8c3c9f6b 0x2dc65b88f9086b3) (w 0x17cc25587190489 0x120413781a313a6 0x2c2c56d8af107ee 0x2ee4373861d1602)) (q (w 0x315484a8f830536 0x20245f1836b0766 0x20a44008a1f14aa 0x209c506882f0ff6) (w 0x160c29641a38d92 0x24821b5cadb0a6e 0x13b418044ab95ca 0xcac7c1839503a6))))) (q (q (q (q (w 0x2f8c4918911129a 0xce4076835489db 0x68c40483ab0662 0x12ac58081eb0a26) (w 0x2964276882f0ff6 0x1b244148a55143e 0x31cc272893a8663 0xb3c17489b90fe6)) (q (w 0x68c1988a1f14aa 0x296427684ab0a26 0x1b244148a1f14aa 0x13b4255864f1752) (w 0x20a452c8a1f14aa 0x68e3648827141a 0xcc64008a1f06d5 0xdae3278a570ab2))) (q (q (w 0x1b244148a1f0956 0x139677d83008957 0xe540e98537081e 0x248c488832b1f06) (w 0x29545f181a30956 0x1b244148a59143e 0x12ae0e98bb88347 0x2c2a276c423182d)) (q (w 0x193c3fb884b1836 0x295c27685b48b07 0x1a9407784f289db 0x1b241b588288e33) (w 0x295450f869c86d7 0x12946648de48d3b 0x274c240826f0296 0x187c5dc8b1915e2)))) (q (q (q (w 0x200450f884d0fde 0x3792252c6e91096 0x158c6f84809894e 0x1c943e4880913a6) (w 0x9bc240814b008e 0x2ee458c8adb15e2 0x236c52a8a1f1002 0x1b2441488771156)) (q (w 0xef46f849b98a26 0x291439286e90dda 0x2bc40e884810296 0x287c5dc8b1915b6) (w 0x21dc45588db14aa 0xdac48789b91566 0x105431685a886d7 0x7bc21285ba9373))) (q (q (w 0x2ecc41141ef8006 0x2b9613b871a9047 0x13342a681990b15 0x2d4c0774b0b8e4e) (w 0x152c5774b53881e 0x25d428788fc95df 0x418c4148a5516a6 0x2f8c0d1836b102e)) (q (w 0xdae15d8e4c8347 0x231a40bc4690931 0xb42dd4c179a72 0x37b472b4c1b805e) (w 0x30f650f8a550c5a 0x287c1cc8e670db9 0x31ce41987211052 0x16a2664c25300b1)))))) (q (q (q (q (q (w 0x29544114ded8906 0x208e41987211052 0x7c60f8865b1819 0x39362a683990db9) (w 0x15842b189850e4e 0x306c53e8a1f1ccf 0x20bc3fd81f10b1e 0x20a452a8d59187a)) (q (w 0x3e0e28588d29df7 0x4446ec4efb9df6 0x140c215842701e6 0x167c41a4fb78a02) (w 0x2a5477d86c8906b 0x268c40e4efba0ba 0xddc0958cc89f7f 0xe841718cc986f2))) (q (q (w 0x1ad4150860e9fdb 0x1f345854b8b9716 0x1bb41de89850e62 0x3e0c64d8c3d150e) (w 0x1f9c53e8c1b03e2 0x295450f87fb141a 0x20a441788271062 0x163c77d868d0d92)) (q (w 0x3fde67e83c49feb 0x126254acff51529 0xdf27fac46909a2 0x127c2da50018a52) (w 0x40360068b7e893f 0x183a54aca9520b9 0x400677682532002 0x40461d082e309e6)))) (q (q (q (w 0x9fc35a843f0a01 0x94c30686c32002 0x10fe2ac87031dda 0x3534683826d0fb9) (w 0x404421f8e49136a 0x2a542ac86eb0c7a 0x399a21fc0ef0346 0x295453e8a1f187a)) (q (w 0x7c42c78c1b1052 0xfc2800c82f0ff6 0x400480ac07f0102 0x208e41987211046) (w 0x163c41186e709d9 0x23d2276c82f0ff6 0x143c45f48238a1e 0x13b627686c8a003))) (q (q (w 0x283464d829b1ccd 0x209c50f8c3d0ff6 0x1b24815c829105e 0x13b4461889310be) (w 0x107c2a8849889db 0x40ce318846909a2 0x33246f783a11241 0x42541dd82e91cce)) (q (w 0x22ac46d843f0756 0x283452a8a4b10ee 0x20a450f8c9b104e 0x40cc276890f0d92) (w 0x344221fc1a3152a 0x10fc49f9051070a 0x3e2427a443f89da 0x18cc7768f790d06))))) (q (q (q (q (w 0x2a548198559087e 0xe04548443f8346 0x14dc77686dd04a6 0x3fb466f882289db) (w 0x209c50686ed0756 0x2c2a66fc9750d92 0x1f3452a8c3d1ab2 0x1bb41de89850e62)) (q (w 0x1f9c53e8c171836 0x295451487fb141a 0x209c41886590cb6 0x1b2452b8829105e) (w 0x32523e6c58f19be 0x287c61e83bd1936 0x292c32c865b04da 0x1b2452b89051052))) (q (q (w 0x230c28788ef12ea 0x1f363e6885f1126 0x1f3253ecac91911 0x2a54819843f01de) (w 0x23ea585c68d0346 0x3bc4ba8c178a1e 0x13b41ca84e4992b 0x296450686ed0756)) (q (w 0x20a4413863d143e 0x24fc0e986c914ae 0x243c64a81af1242 0x68c54a80ef1616) (w 0x34427b44e5887e 0x2d4a585ceed09db 0x163c3e686c91386 0x243c72889208f9b)))) (q (q (q (w 0x18cc6258b0b0f9a 0x1a3421f84e50c2a 0x68e0d18a952066 0x10fe2cf84711de9) (w 0x326a272ceed1a99 0x2bea3e6cd591302 0x18b44dc89c39302 0x341c4da87e8952b)) (q (w 0x1c9c09d80590aae 0x220c31e865b130a 0x399a64ac8e7116e 0x212c5a08a1f03e2) (w 0x2f3a66fc7cd109a 0x24da5e7cfed192a 0x1c848348d57039e 0x28ac41f88450f26))) (q (q (w 0x2a5466f8bcf128a 0x15242b08563087e 0x163c47388b71106 0x15643e6895101de) (w 0x2d2409987e8839f 0x183c11e835e979f 0x41ac41c863d0f32 0x25141d983851456)) (q (w 0x10fc29a8115179e 0x11a426884990a6e 0x73e0778559039e 0x261426681950b15) (w 0xf441e78e5c8933 0x19640518937179f 0x1c9c3e984990936 0x1f9c0f88e5b008e))))))))) (q (q (q (q (q (q (q (q (w 0x212c4288b41143e 0x220c1d586ed109a 0x126e2a488e7116e 0x378a3e9c7031715) (w 0x39744258131143e 0x18f433286670dd2 0x15c23484d10fa6 0x152454a849b1fda)) (q (w 0x1f342c7868d05c6 0x1524749449b922a 0x24540e7849b128a 0x91c1af41cf92a2) (w 0x2d043cc811503de 0x155c41f88390a5e 0x1c9c09d8cfd071e 0x270a0f7c7730bd6))) (q (q (w 0x7ba123cd590c5e 0x7be4c287350f7a 0x7bc32d89f903e1 0x39f428141ef8b1e) (w 0x99e13389368937 0x73e0d181cf12c5 0x28c72e83d1126d 0x404431e86650cce)) (q (w 0x37623e9d0331fda 0x13e406489c398ca 0x25146638559087e 0x73c4ba89010fa6) (w 0x68c0778963122a 0x2db43c4826c839f 0x22dc44189371ef6 0xbc473947d391ce)))) (q (q (q (w 0x133443c858a9717 0xbbc6504c95930a 0x9640064ca18b42 0x39cc512837f0ada) (w 0x3eda66fc13305e2 0x344628180f51eb2 0x34444938ab50fa5 0x266c3074de38ab2)) (q (w 0x199c12c8ddf079e 0x34442b685691cba 0x2ad451a87d3128a 0x245449381d31bc6) (w 0x2e0a0e7c1a3039e 0xcc428087f70846 0x15644b189690c9e 0x104c2a7800a8fa7))) (q (q (w 0x8c58c89b915b6 0x33343fb8a55143e 0x2e0a005c61d0b1e 0x220c25286e91686) (w 0x258c4b4864f11ce 0x144c0e784a58fa6 0x1ef421241cf8346 0x1f3c24c454f94ea)) (q (w 0x2d040f889848933 0x2a54123883f0e4e 0x25442b0856315f6 0x22dc44185591ef2) (w 0x4ec30a858f11ce 0x2a1c64a47bd8256 0x28343f387cf03e2 0x20e442187271682))))) (q (q (q (q (w 0x152454a8247107e 0x22dc441895115f6 0x4ec30a858f11ce 0x1ef64b189150f7a) (w 0x2c2c4938e4116b9 0x1a343198c4b0f7a 0x73c30a891512c6 0x68c28984a50346)) (q (w 0x91c1e281ee8f7b 0x25442b08563152a 0x163c47388b71106 0x6ba0f7c559128a) (w 0x251448a81ef1616 0x312c3188e950276 0x73c30a89630c66 0x12940d187bd128a))) (q (q (w 0xa220d1c1a30a26 0xe7c163825303be 0xb8c75a8058839f 0xe840af831083df) (w 0x11a4308431180b2 0x3aa400643c583de 0xdfa252c2f11ce6 0x152440e47bd8756)) (q (w 0x11a40af80588fa7 0x28d62348b489373 0x140a5a1ca2b127d 0x9ea5c1cdd901ce) (w 0xa2264ac59f08e2 0x323a0ecc1d904a2 0x167c238840d16d6 0xa26333811084a3)))) (q (q (q (w 0x2dae00b859f1d8d 0x168469f8289001d 0x333603884748513 0x3fdc3928d370dd5) (w 0x34462b0856319fa 0x32a20e7c633039d 0x26043b14ca98186 0x17940d146218c42)) (q (w 0x34de0e687608347 0x2322117c2eb045d 0x2ccc84f4147828e 0x312c3338cac9bbf) (w 0x37be12583769bc7 0x39063fe87970641 0x2db2754c2a906f1 0xdf2507c5ad141e))) (q (q (w 0x9642ff4eb585de 0x68c51e89709d8f 0x6dc0da83c49deb 0x18c451a41b583c6) (w 0x3d6676e80ee878b 0x13d27dbce3d1f75 0x2b47fbcad90a6e 0x24a41ca81d30602)) (q (w 0xbfc287890312ea 0x20a452a8a5916a6 0x25c477a86c9107e 0x68c48b89650b1e) (w 0x3bd604a80bc8347 0x253a0d1c5e50345 0x305470e503789d6 0x55c0ac830a982b)))))) (q (q (q (q (q (w 0x41162d081c282b3 0x2dbc82e850b206d 0x25d447f50638346 0x20a452a850f16a6) (w 0x41de36484eb0b1e 0x326c624829b1109 0x1fec506826d150e 0x292c8158a1f187a)) (q (w 0x1b24414882f104e 0x21fc4599077124a 0x399a442c4eb11c6 0x15ec2a586910c9a) (w 0x287c40a8c9b0db2 0x1b243128829105e 0x40ae43b88ab11b6 0x153432683bd1775))) (q (q (w 0x1ba46f086ed0a96 0x287c5068c9b0db2 0x1b243128829104e 0x418c44289612056) (w 0x23fa442c1a316de 0x14dc71e502b8a1e 0x25d47ac8eeca0c7 0x3bb27acce3d019e)) (q (w 0x3d644a94edd9dba 0x2dbc2f483470a16 0x2dbc7dd88850346 0x24a22f4c8850346) (w 0x18945b785e907ea 0x68e44281a312de 0xfd609982f11951 0x233213dc27b09c9)))) (q (q (q (w 0x20dc66885690ada 0x1132272c2e119b2 0x28347be45e989a6 0x32a60998070910b) (w 0x3d6615381b90431 0x304283bc2530bfd 0x35547ad4c118a16 0x16a2840c4f709e6)) (q (w 0x42462c789e30042 0x13ea587cb0f13cd 0x2cc010504ba096 0x30341478692a127) (w 0xa3e3fd88150c92 0x14d25c1c56b1705 0x376a75fc6f51d7e 0x198c2ab84d117da))) (q (q (w 0x376e171900f17f2 0x11a43078ebf1825 0x198c34485570b42 0xd4a84dcbf90346) (w 0x5540b0831114de 0x6d46ed909b00aa 0xc462f28bf90346 0x39aa84dc0e70065)) (q (w 0x2ac12c887d0ae2 0x3afc06081331ce6 0x167c234881d0c1e 0x198c34485570b42) (w 0x376c80782e317f2 0x24ec17181b50622 0x1b244148a1f1456 0x2fe429b81a30bca))))) (q (q (q (q (w 0x142c7df41b58a16 0xe84683825320ee 0x68c3318ff500b2 0x1bea188c1b501de) (w 0x11a440b8ff30d56 0x1aae077866300b2 0x96c7b284711b71 0x7bc70483d71fe6)) (q (w 0x154029812b1fda 0x68c33182e30622 0x28ac3e341ef836a 0x20723e3c7d30623) (w 0xcf471a80e504a2 0x2664834892d05c2 0x1b2441788270ff6 0x252c49d890b0b1e))) (q (q (w 0x3fd402c8d070a16 0x6d407781a30cc6 0x14ba072c5e503de 0x39460842518ad6) (w 0x30445c181a281cb 0x3940298b6b0b42 0x974128481783de 0x15c43c3852e84bb)) (q (w 0x1540da825d0512 0x205c30681ef16d6 0x39402981a30cc6 0x6d62b586f881cb) (w 0x68c33180e50d4a 0x22c44bb831081cb 0x7be29b81a30dea 0x167c823800d0621)))) (q (q (q (w 0x15c442a825d8a4a 0x3bc0f7887d10d2 0x14dc0d186631a0e 0x40742b8825c83df) (w 0x7bc37d86f91ee6 0x341c80884f30a6e 0x20a450f90330cc6 0x68c07280ef0d92)) (q (w 0x7bc585805883df 0x3d820f7c0e52066 0x154c276425d80a6 0x39607281ef1896) (w 0x1f520f7c99b10d1 0xf541e983d7001a 0x183c23781ef0756 0x341c12989a30c1a))) (q (q (w 0x316a0f7c1a30cc6 0x392443487c71f82 0x15bc2b887328623 0x794356824d0622) (w 0x7bc1d186631a0e 0x1f1a188c1a317f2 0x15c47008011001a 0xc447b986f90df6)) (q (w 0x198c68381e50746 0x350a188c1a303de 0x13b60d188691446 0x149466486c31699) (w 0x16409584ed0dea 0x3afc7b647d58346 0x28d4344860f0d86 0x198c3ea805508d2))))))) (q (q (q (q (q (q (w 0x350c37d46898346 0x317c3448f730fab 0x2b62344c1a30cc6 0x9640088d470fa6) (w 0x15c457986f51522 0x68c33184ed0ade 0xa241eb8a328fa7 0x1834361837e902f)) (q (w 0x260048b7690ab 0x9640088d4716fe 0x1f4c37a838110aa 0x2bcc2b8856f0cc6) (w 0x1f540d1881709da 0x1aac09584ed0ade 0xc440d186630d12 0x1b244148a1f14b2))) (q (q (w 0x287c83384ed81ca 0x14dc07286c91052 0x20a450f90668d13 0x942355c5370d92) (w 0xe141ad42518252 0xf6c747906720a6 0x1834434823d0756 0x1f1c14485a10ae2)) (q (w 0x2dac3ad866304a2 0xc440778ff500b2 0x1a243648829143e 0x9460d180e509da) (w 0xc460998baf0bfd 0x39e2128c5e504a1 0x11c410544ed93d6 0xe54004420b8b3e)))) (q (q (q (w 0x15c414487dd0f96 0x353452c8af30416 0x1b240f788291dda 0x179412880e50346) (w 0x7be05084f88013 0x1a2607280090d55 0x1e1c355cf9b09f5 0x198c3448e490a5e)) (q (w 0x40cc00480ef0346 0x411c399468984a2 0x15c42b78eed0a4a 0x93612686ac8f8f) (w 0x93402c80c709e9 0x82c399903300de 0x15c414481e50f8e 0x3bc2f286890ade))) (q (q (w 0x39400483a304a2 0x68c33181b50346 0x39633181b48013 0x7961ea8ca100dd) (w 0x68c00486a501c9 0x20a450f87f28013 0x2429b80e58d92 0x31bc846424d8e32)) (q (w 0x287c128c7f320a6 0x2412686c91052 0x9362b58be88013 0x140a344c869204e) (w 0x1ab6812856b1cf6 0x2c52004c0090346 0x3bb2399cc590022 0x13ec424830d03ba))))) (q (q (q (q (w 0xf547598e6a8f8f 0x26ec60985030f97 0x260d1869f0012 0x223e9c52719f5) (w 0x1a22004c1a30ad6 0x2435646898ad6 0x3c5477240098346 0x1c623eac2e907a6)) (q (w 0x251450f8a2b0a6e 0x24dc06d8afc8e33 0xb4c4808cd90a06 0x1f763d387911aea) (w 0x249c4ba8d4b1201 0x304c1d587dd8fba 0x68c3318009128a 0x1a9438c87a701de))) (q (q (w 0x68c2b5800912d2 0x205e34481a28e33 0x393c1ad861509c5 0x138e1c28a1f0eb6) (w 0x251238cc719102d 0x68c37a83ab0fba 0x1c8450f8b07081e 0x25141c28af1108a)) (q (w 0x1a7c60987190012 0x41a449b47198346 0x205e33886fa8fbb 0x1c660d187190d11) (w 0x179448a906904cd 0x1b7441f87930dea 0x25444a283850a92 0x1c64356869f1826)))) (q (q (q (w 0x1a7e00489630346 0xf541eb8eb31cb9 0x260d180090d3e 0x20fa13dc46f04f5) (w 0x24434468b8d16 0x260d1856b0346 0x1a7e48281f31241 0x24ec2108caf1259)) (q (w 0x1c6624585348d5b 0x5ee0bd814f18b1 0x21561eb8b8b00d9 0x40ba3eec7dd12c5) (w 0x125c29648699516 0x28d600487069447 0x2c52579c1850dfd 0x140c8128e7d084e))) (q (q (w 0x140a583c5530aa2 0x11a47b14b0b9cd6 0x340078dcc962b 0x1e863d08502969b) (w 0x1b6436e83851cfd 0x26ac13c83a696d7 0x273476a8e6a84f3 0x1be4158824d0a06)) (q (w 0x68c51a824d8dfa 0x28d62cb8c7a8347 0x34a5bfc42b2049 0x387473580eb014e) (w 0x140c36284f9114a 0x122c29740a7887e 0x2960528bdd0a6a 0x34e03a80730d09)))))) (q (q (q (q (q (w 0x11d25c1cbf72105 0x163c4904baf9ed6 0x12062408dec97bb 0x24b4637c50d11e5) (w 0x32be21f8dd898f7 0x343a4f6c9ed0241 0xfac1f6828d02ce 0x33260788e6a82cf)) (q (w 0x2e7a657c503195e 0x4d429a4cfb8c7e 0x11ae03a801508d6 0x3f7a687c3d90dfd) (w 0x33ec4a54d4380ea 0x24cc834891099f7 0x41a44894db992be 0x376e4b08dcd926a))) (q (q (w 0x24226f6c4bb08e9 0x39ce4a18e01964a 0x3afe15c8649101d 0xe1472783ad1a91) (w 0x2e48494d4985b2 0x14b476885349dab 0x253432789529da3 0x3c5675889289dcb)) (q (w 0x5ca7b0d0431275 0xeac6d14f6399b2 0x212c58089e703d6 0x193c17083310fee) (w 0x38d42cf809e9b47 0x3194170907b0d8a 0x17840d14f6d867e 0x3f065a283209f7f)))) (q (q (q (w 0x259a7efca4d20d1 0x251a6d1c4eb1b46 0x3ccc4854f9f9f3e 0x2c943fa8b469fe7) (w 0x9f413f830e9feb 0xf7c15982cd04fb 0x85404f86030c12 0x31943628ed1195e)) (q (w 0x30542818f891eda 0x68c28084270856 0x68c6d18fac87bf 0x24d2301cfbf07be) (w 0x238c4a789130016 0x259c4b7887f1166 0x2bd45cc8ed88017 0x2c275895312d6))) (q (q (w 0xf7c28084230c06 0x2e0d185e71f7e 0x22d2301c09f1091 0x1b2c30185a1175e) (w 0x10ac2138e7b0d8a 0x140c2808c151da2 0x180e0d185e70346 0xcfc7b1400b8016)) (q (w 0x24d47d88faa916b 0x25025d7c9671226 0x180c8014b839706 0x3ef2657c1a31f7e) (w 0x31944d48ac90606 0x3efc0d184f90192 0x2d9c63289a88607 0x106c31d8287050a))))) (q (q (q (q (w 0x3efc18180ef083e 0x1f6c31f896a8607 0x1f6c2758bae9b47 0x3efc65783031f5a) (w 0x1c42f4400b8016 0x180c00545e9806e 0x2ebe2f381a28017 0x2e0d185e70015)) (q (w 0x1b4038806f0e65 0x2c7df8fa2995f 0x3d8e24b863a9db3 0x8627d5c0752075) (w 0x41644b74fad855a 0x3e7c27590889f63 0x179c76c50119f62 0x41d449d4ed98346))) (q (q (w 0x423c542501d929e 0x31c2542c9431226 0x39ac6ec86cb07b2 0x140421584271cf6) (w 0x68c28180f301ea 0x241a813ced918e3 0x1fbc3c98b5d15fa 0x2a143128e4f107e)) (q (w 0x36c6ff8e8f1d12 0x409c2f38a858a06 0x409e0058fbf0346 0x3a2480486150115) (w 0x3bb405685a1014e 0x13e4583809f1bfe 0x3e24759842709e6 0x3b646388e8f0bce)))) (q (q (q (w 0x68c81385030a02 0x384a005c00b1f7e 0x30747f940a7904a 0x68c2f383de904b) (w 0x22d449843df9f7e 0x2ee44c885e7038a 0x20fc41c87ef141a 0x1f6c30c894b15f6)) (q (w 0x25844b283df12be 0x68c005893f1f7e 0x68c2f381ae87bf 0x180c005893f07be) (w 0x1e242f3907e87bf 0x41c45d288b5907e 0xf7c490893f0346 0x1f6c79943df8016))) (q (q (w 0xf7c49f890f0606 0x3efc4b0862512ca 0x112181cbaf0016 0x68c18189210bce) (w 0x180c0058965127e 0x248445a806a8607 0x258449f86250606 0x2e0d1800b1f7e)) (q (w 0x2c920d1c6170af9 0x6bc49f43038c2e 0xf7c82f8fb087bf 0x15f60d789091256) (w 0x180e4a78ee31f19 0x14d245ac0f31c69 0x253a4c8c0151bda 0x2c944824b079f1a)))))))) (q (q (q (q (q (q (q (w 0x2d7e5af8990975f 0x242448d86f31281 0x24946738dcc98e3 0x339e489894312c2) (w 0x37367c98a5d20fd 0x3e6276cc7211ae9 0x2c3664f33835e 0x1ab45268d569f13)) (q (w 0x1ab64a98e5f11ee 0x247483380251aed 0x27b27c6c95311ee 0x13b432d8d5f1a02) (w 0x1bac1ad835d1cf2 0x1c8426c89e7078e 0x1e2439c8a0d0f32 0xe1441f8839108a))) (q (q (w 0x13661d98e8f20ce 0x414447d8d8f1685 0x3e32276c93f12ca 0x27b649d8fcd069a) (w 0x136449c8d1b16f5 0x6bc1a683430b1e 0x3a1c17c4b7b93da 0x23d466c834d1d1e)) (q (w 0xe5441f87890a1a 0x144c4f68b7b20ce 0x34066fe890296f7 0x1b4a6c7c2d31bf9) (w 0x2ee46dc4e878016 0x1fcc41f87ef0f26 0x71438d81b70c1a 0x155c0af900f1ae6)))) (q (q (q (w 0x36f435386a30922 0xcfc60a8427158e 0x3b7c29b83491c56 0x1b4c2808bf91f12) (w 0x2f7426c471b8016 0x2dec1a683431252 0x144c38d81af13da 0x1b4c28180db0a6e)) (q (w 0x390453a44d98016 0x242449583b903e6 0x246a38dc349067e 0x13644a3871b16f6) (w 0x140436980db0846 0x136629b800b0a06 0x14dc369834b09d9 0x27b61a686d28e37))) (q (q (w 0x252c38d83df1c7e 0xcfc36943df8016 0xf7e26c83de8e37 0x356050815101a9) (w 0x18e26680630581 0x212c4228d1118fd 0x1d6c3ab862d0c5e 0x14bc08a8a931eae)) (q (w 0x228c48e82d30766 0x136649d886f11a6 0x254c3abcd011251 0x4f609e826c9527) (w 0x23ba680c6ad1275 0x1c846ab88f320d2 0x28ac41f88450f26 0x41f448b4d118a92))))) (q (q (q (q (w 0x34462a48d111272 0x14bc6dec8e50a05 0x254a720c33f0696 0x330443644d989b2) (w 0x36c5bd891b1aae 0x1c8441f87930a06 0x2dee2a49067108a 0x4064286834d1205)) (q (w 0xf7c72084d916f6 0x347449843df9d0e 0x287c66c834b1d1e 0x41c48288b4309da) (w 0x3a1c1ef84d992ca 0xe2c05b8d3087bf 0x3a3c49288ff205e 0xd2c68886ac9687))) (q (q (w 0x2a4a356c33f0692 0xd34747860309d6 0x3e7c35690110686 0xf7e1ef8e8709b2) (w 0x136616c8d4b11e5 0xf7e1ef800b17e1 0x252c4908d8f11f5 0x3b6447b4a93927e)) (q (w 0xd0c1a688451cbe 0x24744a7901d131e 0xd344874b7b9276 0x25844908a93112a) (w 0x13a44e44a93927e 0x20fc31287391122 0x163c1c28ba51686 0x37f447a44e99d1e)))) (q (q (q (w 0x13a6747854909d2 0x249473c80251515 0x152422a8f0d09d2 0x33641a68a8489d3) (w 0x2a161ef8e871526 0x2a1454984e916f5 0x3a1c0058e331c6e 0x397c6a544e987be)) (q (w 0x38cc71b8454950b 0x13a47438e2b0016 0x1c8473643df87be 0x3f7c78244e9908a) (w 0x253c44a890a9527 0x40dc4a94895923a 0x2dee1d688f29687 0x58e0b1817f033d))) (q (q (w 0x1baa0cfcd430dfd 0x363c4814d119096 0x363e4a98929128e 0x1e4c390831d1985) (w 0x330e727883f108a 0x24e448b8fdf1a95 0x24a2720c9031a36 0x2c1a743c9031a16)) (q (w 0x3ed42804b078766 0x2c1c4a14ed98a06 0x194c0fb8f90960f 0xeec32d86ee9eaf) (w 0x1fc04083f28ddf 0x38a61438e289f13 0x37926f4c4031bd1 0x1dc75d4de588f6)))))) (q (q (q (q (q (w 0x202623d88089d77 0x3242502c3571409 0x167458e4c918b42 0x3c3e1438f0e963b) (w 0x3b12458c8b11c91 0x16cc6d14ec585a6 0x79633d81e49b47 0x13926f1c0531bc5)) (q (w 0x154c82744e5867a 0x2bf61688afc9f1b 0x3b4a045c2d30115 0x13c48424ed38ad6) (w 0x2d360088b4c9f23 0x6ea024c25b0091 0x19fc2df41bb8b3a 0x27a600889e88b7f))) (q (q (w 0x425a5ebc2e317ad 0x743af4f938d86 0x22d617688b48ebf 0x301a2f4c0310bd1) (w 0x20470d4c079c2e 0x129609984a49c37 0x3af21b3c6e506cd 0xaa43098faf091a)) (q (w 0x15d446685d311aa 0x16646748a6b0df2 0x3c3a46ac673036a 0x1a346d14ce99c52) (w 0x12617780489b47 0x3e4a2dfc3d90b7d 0x4c45a4f0f85e2 0x3cb607a8f2c916b)))) (q (q (q (w 0xd627c9c03b2079 0x7544f143598c32 0x218447746298c52 0x3ec61c182d315ae) (w 0x242c79f8a5d10c1 0x18fc4a64fb58706 0xbec0e687129f9b 0x139c17d471396da)) (q (w 0x205e380881689cf 0x211a7efc62512dd 0xf6440b4ff383d6 0x8dc1518218902f) (w 0xb6465b42198476 0x11c412d806c846f 0x11d400b825e8477 0xdf40af84a50476))) (q (q (w 0x122c62f8bf90aae 0x1cc098852f0a6a 0x32de1a28d908477 0x1ba41d5863d1941) (w 0x1e2438950098dda 0xccc6cd8338a01f 0x2fe47b14d9b85d2 0x3d8c1b8860ea023)) (q (w 0x19e44c9853517f2 0x264e2b7887d08de 0x167c80ec4710c25 0x79633d825903ca) (w 0x27b2813c4711695 0x409c42a50378bce 0x4c451980730ae2 0xbc40998e0890ab))))) (q (q (q (q (w 0xf5c42a41e583ca 0x40f615c8692a077 0x2d72599cb331af1 0xf5c37e50439b52) (w 0xfc2827c571208f 0x333a82cc3b50572 0x36dc12f5075872a 0x38847178b38a0ef)) (q (w 0x231646280111cd6 0x79443e885511b9 0x26943fa8b249673 0x24e448b8fe31b46) (w 0x28c23fac96f12d6 0x407c71949a5857e 0x11c45ca82950532 0x18ec7b189c6852b))) (q (q (w 0x28c623483a0938f 0x252a58acb1500b1 0x292442a4b439686 0x3d7a5cac1e5001e) (w 0x2dd2710c66704b2 0x38a469f4e2f8702 0xf940068f6506f2 0x178c3694d3f8266)) (q (w 0xc4451885349ec7 0xf141d04a318266 0x1994007813106fa 0x168412d8e211ebe) (w 0x1fd44b243c585c6 0x388616e87108feb 0x269a7afc3d3045d 0x18747504f65804a)))) (q (q (q (w 0x2c7e3808b1e9fc7 0x21140cc83990f59 0x2a8c4c28e670e4e 0x155a3d6c3b91886) (w 0x407e29685350256 0xcd283ecae506ed 0xcd2842c033006a 0xf445129089919a)) (q (w 0x421444e813301e6 0x26b41a18ac90b42 0x12fc71a508585d2 0x3b41a28cd10ad2) (w 0x20e2849c2e919b2 0x271a442cafb110a 0x9647d785ff050e 0x425e14383a895f7))) (q (q (w 0xb3c17488850ead 0x184c158909706ee 0x15644f2812b04b2 0x18548088e490a66) (w 0x3df2850c471052a 0x379c73550a396ea 0x26d411d8c5f2022 0x42960998a250a06)) (q (w 0x42942b68afb0019 0x2bee66f8133144a 0x1c14852c5e70d99 0x3dd42ac8884a14f) (w 0x42ae14281e8a153 0x42a257dc2f115f5 0x428430a85012126 0xa568538295084e))))))) (q (q (q (q (q (w 0x2bec14a8f711351 0xf3c1e889e8852b 0x341c08ec693d3 0x28942ac856d2146) (w 0x317c4da4afb8266 0x27a47ba8afb0622 0x26a466f8133144a 0x429c14a859f0b42)) (q (w 0x183a14acb430a92 0xe841cf8469138e 0x3470582590bfe 0x28c4512856d13d2) (w 0x2b244d48cdf0266 0xa541718c650d8a 0x101c4728534852b 0x241a4d4c5010a06))) (q (q (w 0x26964998935134a 0x2ac1bc815d01b1 0x4cc84980f3079e 0x271e3ed8aec81b3) (w 0x271c573869f0641 0x1a7e1dc850301b6 0x24cc49a86f3120d 0x1a7e3ed869f1232)) (q (w 0x245c4b58da30de5 0x1bce494896512de 0x271e4af80a31221 0x27a64b08303121d) (w 0x2bb617483cf1b8d 0x2bee2b4856d1fad 0x33fa166c27f0599 0xce267fc451080a)))) (q (q (q (w 0x32966528dc7837a 0x205453b89e912bd 0xb3415949e99682 0x3c12a820906ee) (w 0x3b6421580f5097e 0xb3617485010a06 0x1bcc63487db0505 0x2d0c7e882cd0ab2)) (q (w 0xa54382868114be 0xb3616887568507 0x1a06550869f1b69 0x1a7e29a8e8d0a5d) (w 0x109c34086f391ca 0x1a0628085030856 0x1a042ac88850fe9 0xa0c6348b43214e))) (q (q (w 0xdea141c705052a 0x342c49f429584be 0x1a0682888fb1242 0xaa4158901d00dd) (w 0x1b0c17582ed07c6 0xd219bc335066e 0xcdc45a84270412 0xcde07683450a0a)) (q (w 0x2a0c19b8f6d1e65 0xa0c1ef856d15f6 0x24747da893a8eaf 0x2bec19b8b070eae) (w 0x2a0c1ef8f6d0ada 0x2a0c7b690190506 0x22d406b43378506 0x2ff427280ed068a))))) (w 0x35e07683450da6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725355524),(3,140203236188214),(4,1117025214377279707),(5,1049465171914481850),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(16,210470662604424519479910858758),(17,1878054926387961875),(18,3121473),(19,175926021562405),(24,106663500726409),(25,106663500767378),(26,106663836401810),(27,109414427410578),(30,11275534473),(34,92367500042293),(35,15089778950057228369924),(36,71637525696214962529476771),(37,1715930835683024937),(38,819753550150434983),(39,11807303349947760787501),(40,208913316880444),(44,13691617436),(49,831987588894501762414976270376),(50,14942214005766452543494),(51,1396185707164639270),(52,14056927923913879904297),(53,208914457518133),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,21542830140),(61,7859128224800700661913),(66,210015244574799),(67,4685896366076239192089),(68,1441214007125401641),(69,59377587757076),(78,127242468005662085500534803),(79,106663500767381),(81,572017632728244265),(82,8634076146023695310995),(83,2287666511357753557030),(84,954862087989067925),(93,10182836931263069331474),(94,10182981046451145187346),(105,1080995317913796767),(106,116558635663509),(107,75264118759689451428184217),(108,338959457200506172241274303596722279219347),(112,1252017190694215698),(113,152835740360727),(114,128655343689820),(119,129758010237125),(123,819742003801809042),(125,14130485216627453763609),(127,508963386433118249),(136,8781713157804248031390),(158,2576019542364476405277616796385284),(161,3858156880637391879129872562009310750438457350),(162,175926021586973),(163,792373507637423628017304141853),(166,130869614444426742494085140),(172,828761849185181853),(173,117108794171540),(177,66497967581803813602001044),(179,435579043755315770397467999636953747382290),(183,1148521271623344298),(185,569516497928940579173858312344),(188,124825059142337090847719446),(189,927843789497966747),(190,828748103612006536),(203,175925081907225),(206,10805821596),(207,9408911456362869244086),(209,572019282264178729),(213,1342104577746755623),(215,139650057699387),(216,126034132481866612198375459),(218,140754603065563),(221,130857387475107),(227,20871610427),(231,8892389092256921264297),(235,1541591888941272553707278082113540),(236,71335294173751263377039523),(240,1612347497383510054),(241,94569275629730),(242,1148547112294113455),(243,103915929772194),(244,98967590600869),(246,1396185707164540963),(247,117111142965395),(248,1612358492499599401),(252,10846928735012546469922),(253,10847144907794660253730),(256,8781695141208057520291),(257,71938096854073946102120617),(261,1062978719441445059),(262,8523323608042938024083),(264,819750800968704162),(265,1035923583082487970),(266,1035927981128999074),(267,1035927981531660455),(268,574473698252265855907775398024),(276,162730472669201),(279,855785096552456355),(281,231450889068580),(283,4685914399168258334775),(284,8892159402627806052505),(285,549711573953680074595032776863),(291,56630553452585),(294,1153061707239350458),(296,208922914488506),(299,14094366414690983952478),(302,986405429537317021),(306,279807698286521398665425240068),(307,1117014761432326198),(310,126941896811783100599156740),(316,8781708649255677673628),(317,589330491430671611160809824443),(318,815249400968618132),(320,77380144857964063808143528),(321,76775977105068029055238331),(324,8892393622247377756318),(327,1914091971288031279),(330,579413369298807704052754038938),(332,1062978719843958959),(333,1720571878760570927),(352,11216124826914795126824),(356,97318457409704),(357,1148554810351902895),(358,76773431058011906329993269),(382,115460902113240587350884446),(383,139652204839033),(385,1657386792662163497),(392,71032767724088454567911571),(396,13208364209366475989071),(401,11437553315291882373142),(405,1711496513341702236),(408,1878123105101922411),(411,628948804444739818066433179831),(428,115758816687716191296962619),(435,14094393464879741657182),(437,175926021562409),(441,71335294344902343807885467),(451,10182981049200192692242),(452,1387141124380139545),(462,1387137824704405529),(464,112162871140533),(465,12685099188),(466,56221729135165843711418514),(479,118477608298068373619736582),(480,66527836299302),(482,8892389109849510027427),(483,210015244214303),(484,1720444884227645487),(485,14094708658021262049311),(486,122106156644342787438133278),(495,9187514498682141180090),(496,12819095702),(506,986405428933107859),(523,1459212463857246274),(524,106665178718370),(528,7822239234750920949799),(530,179225630400578),(543,129207314710723),(546,954862088324022309),(565,8191340770857976283292),(576,195719647174733),(578,129661279064764051601571908),(588,65139311478968345111514132867220373510),(589,122058274209947),(591,13208364209366475874383),(592,1657386792527847503),(594,67103463590360543233474707),(597,195720250826793),(600,16107839691),(601,127557241962632),(607,927846539149631651),(614,1513271052884099148),(617,131955422773452),(619,108309479440476),(620,11806735945873339408435),(623,1801489334609272867),(625,126039298403474338616926258),(627,93090719587575758514987058),(628,209460924964889),(629,8523751527),(630,9371981919623530201180),(644,140203236507831),(664,918837140468826260),(679,14648327139822066483238),(702,628946083992490100903961231487),(705,228706942279783),(707,94569275646117),(735,1148544913539260591),(736,614073272288864169763793993876),(740,8781690634855624491154),(756,8855355997469728325778),(758,777459896384585245913946480690),(759,115465402853033813605998624),(767,986391685037899923),(769,628946083328407314250417242224),(770,70730683861140239514165410),(771,14094366414690983927902),(783,572017632996999260),(784,7181082669),(787,202317723713613),(788,1603343596663513133),(789,202317723713581),(794,16108069098),(795,71939757254703061325463722),(796,25502244955),(832,69520097627368101832867925),(833,112161730027669),(836,1153061708514533595),(837,1715931938080702534),(844,202317723713553),(846,1878102211831414891),(847,8634076146023695663258),(848,9372026982010365313192),(853,8117526766917455691931),(854,628948803411501448815394480187),(860,13135135721761327120452),(864,235302065684530),(874,140754199945385),(887,1720444883556876335),(889,579423041849148333044851212439),(900,14351864145614343290884),(901,8121098332),(902,14499438098204019703812),(903,1769969080590188548),(904,14647012050793696116740),(905,3434429106416349445111423792840035259767635972),(906,14942159955973048942596),(907,14794631044877875544068),(908,999920628009640090),(909,136904768413877),(910,208914793455708),(911,2433145),(912,3547457),(913,572007733902352406),(914,14315015698961427202052),(915,14499483139698522718212),(916,14610163604140780027908),(917,14794640053176776130566),(918,14942204997467551956996),(919,8781695141208057634991),(920,14351918195407746891782),(921,4746633558828223189341617905713308),(922,14610172612439680614406),(923,233103042428978),(924,231453774987314),(925,15089787958356128956422),(926,3514715),(928,3219733),(929,3252501),(932,3252503),(933,3449113),(934,3514649),(935,3186971),(936,3219739),(937,1932095923363119136),(940,3383643),(941,3416379),(942,3416411),(943,210474893807931214330339803142),(944,6369414459848786694579663816376346),(945,25501802541),(946,3252519),(949,3449129),(950,1148550411634622630),(951,3547433),(952,3186987),(953,3219755),(955,12961514543364230834529014915990077444),(957,1582216129875072045039775274549252),(963,589330793994154389098380648603),(964,3449141),(966,3547445),(967,2547833),(969,3449143),(971,3547447),(972,3383611),(973,229254751731762),(974,999915671146381336),(975,3219787),(976,122059616534681),(977,1121528813870047413),(982,63473212857891014441741667149121896452),(983,3318091),(985,1085496718383702214),(986,3252549),(988,2679109),(990,842270998262923327),(992,3187019),(993,59377789141040),(995,542282119738843478152698986644),(997,9408839381725058678935),(998,6912581673),(1001,67405768890801585246396594),(1002,77380661380294631497326750),(1003,3449173),(1005,1080992568865448047),(1006,93700901641122298884218921),(1007,9372026953419102937151),(1008,1144020968852832382),(1011,3514721),(1012,1116999371088609400),(1014,66527702040612),(1015,3449189),(1016,3481957),(1017,208922914275420),(1020,810737553594581141),(1021,3481959),(1023,37726237701609613682603340368872850858710633857028),(1024,3416427),(1026,3481963),(1027,3187055),(1028,1486240109874995269),(1031,62129789435952),(1034,3481969),(1035,1148554810351870127),(1037,227055728476210),(1038,954869784503271508),(1039,12080996517),(1040,8892375605648234561704),(1041,102264782921786),(1042,70729982623609926758072379),(1045,31133455732197362363605012),(1046,4169428064409286533161),(1050,1058466322244468931),(1051,100617462005913),(1053,1148520721666203814),(1054,16711999672),(1059,1121500773102297254),(1060,6789217068525479542932),(1066,77077691956548834220794015),(1067,8781713157805590405283),(1068,130306423758996),(1070,208914457788469),(1072,169328750534697),(1074,1035932928931324066),(1076,1711499812279844956),(1078,9187311813598091051032),(1080,999907981746692263),(1082,8781690634857503539346),(1084,210015244001311),(1086,1148547112294277310),(1088,9372026984762365960366),(1092,1153061708312830135),(1093,25502113851),(1094,995400533492850834),(1096,486421748662026260),(1098,8855392017468908798011),(1100,8781713157805590323373),(1102,104465954168979),(1104,15168086163),(1106,14295793821),(1108,119861063286980),(1110,108864671596693),(1112,8670969634170376544442),(1114,1035929081647267987),(1116,1071984270166769859),(1118,959381083128357000),(1120,169328482099236),(1122,9408767321931125080118),(1124,96725281694003295951323168),(1126,113262516822174),(1128,7859114700806605160595),(1130,140754603040999),(1132,8781695141208057561246),(1134,1035941175671111782),(1136,127008827916394),(1138,100065961246871),(1140,102266259726501),(1142,102266125508775),(1209,176480139853886),(1210,117111143178393),(1211,117111143178387),(1212,1040438728588681385),(1213,13289054361),(1214,1612398074918617126),(1215,1071986469458452675),(1216,3121509),(1217,1071983720075411625),(1218,14462598659850004201478),(1219,1582191371073917402547305542893572),(1220,2089281327771555914135819929124868),(1221,1892574),(1222,25502253109),(1223,25502294069),(1224,72241951798120116749811859),(1225,77077876496054313656377531),(1226,1148547112361484495),(1227,12433456811741953523718),(1228,3383607),(1229,71032767728592055201939643),(1230,1071985919434211494),(1231,1541626551262151142884897198227460),(1232,77077802650513079706960030),(1233,1062978719374139562),(1234,594281947732801505152211861558),(1235,175925887369241),(1236,999919526887211160),(1237,8781708649255677542556),(1238,15168135351),(1239,15772475570),(1240,11437445230550093021225),(1241,8634112146777865838632),(1242,999920078253678739),(1243,8154316667325106069658),(1244,8670965130571285889173),(1245,140203705983135),(1246,628944270603760678959393521777),(1247,33249408106538926319484966),(1248,14057472925446804701252),(1249,1058467971243352210),(1250,116560447119414),(1251,70730646706404276883505207),(1252,62128984391748),(1253,1148554810352320734),(1254,131404995747998),(1255,3121515),(1256,60480320782389),(1257,199018987479114),(1258,1085496718316355754),(1259,1121523314097201315),(1260,1630365194897940522),(1261,1071985917487964323),(1262,2711877),(1263,1342104578082299938),(1264,8670987649669941141674),(1265,195720318345252),(1266,122610244935854),(1267,1720444883825385534),(1268,1052376281690578797533395271750),(1269,169328750534692),(1270,136904768299161),(1271,1892502),(1272,1121496924677259414),(1273,116554340130821),(1274,23576673217406601850388486),(1275,127008760996006),(1276,197370860912702),(1277,581655),(1278,1715923141249335328),(1279,508967238280904784),(1280,3088681),(1281,195719982514212),(1282,139650191056955),(1283,25502113852),(1284,140202431004822),(1285,3088753),(1286,3383679),(1287,3615868116210773565476),(1288,136904768397481),(1289,1058467972921188506),(1290,120409812099222),(1291,210015244476478),(1292,2548021),(1293,210021687222334),(1294,50031940296729),(1295,3416445),(1296,1153061708514517182),(1297,1067475172176011466),(1298,129207314800794),(1299,3800398606792762212393),(1300,3481897),(1301,25502122043),(1302,1121500773102297238),(1303,4464607518428148195369),(1304,71032767724088454500753555),(1305,1058450378587398298),(1306,13355951675504417628234),(1307,195720653889572),(1308,210015244378174),(1309,16711590057),(1310,3448953),(1311,3088705),(1312,66527366266918),(1313,210015244501023),(1314,3137657),(1315,69827109437495),(1316,1148531167496462499),(1317,3449209),(1318,2629943),(1319,14765695181),(1320,13208440772759499882534),(1321,202867479502933),(1322,3416421),(1323,69827109437534),(1324,3416373),(1325,210015244394575),(1326,2629941),(1327,140754199961781),(1328,140754200436967),(1329,13020618931),(1330,178126521458757),(1331,130857454854370),(1332,1153061707843354831),(1333,140754603008207),(1334,2924841),(1335,1148521271623344282),(1336,8892402627248079167657),(1337,4685981958111276548134),(1338,196819494158374),(1339,196819964190790),(1340,1612358493171146822),(1341,3121461),(1342,129204562968722),(1343,414364154624098340),(1344,16711614633),(1345,16711606441),(1346,11806871070356311334937),(1347,1720444883556876367),(1348,8080529691030267969683),(1349,25502294108),(1350,23892639749),(1351,8855274923878597394524),(1352,71939794188723605458084010),(1353,34155954712648074534395929),(1354,6577365069),(1355,14020606486386149064806),(1356,25502294075),(1357,1157564758922961065),(1358,495455339551440964),(1359,136904768397465),(1360,140754199945369),(1361,210015244501047),(1362,25502113845),(1363,1148547113099509926),(1364,1148554810352296158),(1365,195729781760005),(1366,3137917),(1367,572017633064091710),(1368,1153058409375244441),(1369,3407993),(1370,136351522422845),(1371,210015244632119),(1372,15704367109),(1373,945879890288464348213743673399),(1374,1085495069049110735),(1375,14899863702),(1376,25636626463),(1377,1035947767908507733),(1378,1071984270166999247),(1379,121510263562434),(1380,15772180658),(1381,819753549076562071),(1382,4685968441262798757943),(1383,104575551794423932041486355),(1384,4605276765550311644441555680910001317462802438),(1385,169328347856916),(1386,579413671530262612657850040474),(1387,11363577188362316300313),(1388,25502122037),(1389,25502244956),(1390,27985272924),(1391,1441184320042999840),(1392,116560447348790),(1393,175925551824927),(1394,11476992165),(1395,1396149973036736534),(1396,175924880646176),(1397,9150639029328660070468),(1398,842274297670394025),(1399,3113037),(1400,25502244924),(1401,1148548761762652315),(1402,108208232837426736717086790),(1403,120960574455877),(1404,117107921231941),(1405,14967070894),(1406,1396148323769294870),(1407,8670825501388973662362),(1408,1612358492768493606),(1409,1121499673590669476),(1410,179225630400581),(1412,209464213651492),(1413,122059616534686),(1414,210563725279268),(1415,4685954936511364825120),(1416,1053968769662468258),(1417,210015244476475),(1418,71939757254720105903128732),(1419,70730351792736862132076738),(1420,195728505659460),(1421,1044962120432017571),(1422,1071983718196240547),(1423,1148554810351853737),(1424,1720444884228071518),(1425,1612420065151172678),(1426,1657386792662171689),(1427,11946778787),(1428,1657386792527724585),(1429,1333127614860410888),(1430,8117526766917053014168),(1431,1148518522240155807),(1432,175934678728729),(1433,128658296987795),(1434,1860040527677153333),(1435,1612349146650828835),(1436,77077692006095576947449958),(1437,824251651280019592),(1438,1071986469458731210),(1439,11216124833512066236456),(1440,3449191),(1441,1144046262184214612),(1442,3137847),(1443,13208364209366475661353),(1444,1062978718233223331),(1445,67103463590368790980288686),(1446,1080977171944816749),(1447,136904701509768),(1448,589329282504779927391449628818),(1449,1603409575146987618),(1450,572015983461122086),(1451,1720444884228038750),(1452,23958790197),(1453,72241988714110318246510746),(1454,1603340847884443689),(1455,72241951834150564043260051),(1456,14295400517),(1457,990912328840593594),(1458,572017631990104124),(1459,959370086870974611),(1460,14294753301),(1461,208923316928604),(1462,1387141674270367780),(1463,1144050660901961848),(1464,7748766889280406446539157539741799),(1465,4169446102448839639090),(1466,25703448636),(1467,1387141674136125481),(1468,1121496923267866760),(1469,819738699293483032),(1470,175926021586969),(1471,17114554575),(1472,17047691448),(1473,70730646787499310638309482),(1474,3121273),(1475,8120926268),(1476,8121057372),(1477,999919526551707795),(1478,209465488818270),(1479,572017633064108124),(1480,855787295844245658),(1481,414364154624098345),(1482,9408897943914652590243),(1483,38387564232380472663433271),(1484,3121511),(1485,1148554260529397982),(1486,77077655076579184211435710),(1487,1630365194897940554),(1488,1076460377775333538),(1489,27985150005),(1490,208913383776309),(1491,70730351788226115544768659),(1492,210015244632123),(1493,115461271246282647860666462),(1494,14832050289),(1495,111227816989079286699622452),(1496,1603398575265251426),(1497,175929175818285),(1498,486442641329258546),(1499,4169459615447818666026),(1500,23891632164),(1501,569483248557709473859642834972),(1502,878300893853974677),(1503,17181909223),(1504,778263),(1505,1396237934436737074),(1506,3023169),(1507,486445388564701225),(1508,1896137496296480866),(1509,8338766090915047293074),(1510,9187523483888545759384),(1511,9150512907099087233144),(1512,15168102581),(1513,837767947586076827),(1514,210015244574767),(1515,70729097265500169176367258),(1516,202317723713616),(1517,208914793455701),(1518,126455917600820),(1519,128656686538949),(1520,3984960623671788322857),(1521,15705358435),(1522,140754602614943),(1523,102266795630643),(1524,14899732639),(1525,69826236866615),(1526,1153061708514156719),(1527,140204444623079),(1528,140204444623080),(1529,170428262178854),(1530,17114800369),(1531,128655343566909),(1532,14832795821),(1533,1121524412602065045),(1534,15637594249),(1535,1049439878985752726),(1536,1564831),(1537,1040435979809480854),(1538,8523251547150365376681),(1539,13135541006139734458404),(1540,508967238280806460),(1541,508967238280642608),(1542,196819964190758),(1543,8670987641972017627331),(1544,14228324473),(1545,140203706245310),(1546,14899650739),(1547,126454038732902),(1548,196270073798709),(1549,196819494387719),(1550,1053958868621434964),(1551,229255422951492),(1552,1597590),(1553,1058450378654703779),(1554,1720444883825385566),(1555,208914793455669),(1556,25703579708),(1557,1044949475913965721),(1558,25502253147),(1559,855787295844130979),(1560,15168086179),(1561,1387190602873348146),(1562,8670825501939333480623),(1563,208914793455707),(1564,572019282264440924),(1565,14631469149),(1566,27985240141),(1567,1387137825643929625),(1568,175925820301343),(1569,210015244181535),(1570,14094708658021262049327),(1571,208913383727133),(1572,25501802525),(1573,132507057873052),(1574,1004406083547447455),(1575,1896048432028991524),(1576,1121489226686472340),(1577,136904701313193),(1578,1053942376886517823),(1579,1040440927007817886),(1580,7600896323567142273179),(1581,71032583247640517277892755),(1582,112712626897052),(1583,121510263496884),(1584,175926021685273),(1585,140754199847065),(1586,15772065955),(1587,1720444882952609847),(1588,16108044397),(1589,195720318378052),(1590,14094150241908870070330),(1591,100065759371318),(1592,70729023446991526161137722),(1593,25300549661),(1594,208921840746604),(1595,1144042956669026372),(1596,1116992771199557683),(1597,116560447602742),(1598,139653681234029),(1599,210015244501051),(1600,1720477324451766366),(1601,128657491050589),(1602,111230030598389572188110872),(1603,1585318752055590937),(1604,13020446866),(1605,71939757146614470708412578),(1606,140202699243687),(1607,8892402629447102578844),(1608,8892402629444485013660),(1609,14899667103),(1610,1071985918628880557),(1611,131405465313438),(1612,139652607492189),(1613,3113005),(1614,128655075156022),(1615,279798931323641768027426439172),(1616,1071985916682657955),(1617,175925820317744),(1618,8375677594010597376146),(1619,127558315794568),(1620,8080606256072827879579),(1621,136354072559709),(1622,8781713157803979694253),(1623,4746633558828149357329325988479122),(1624,132507124949145),(1625,229255087276082),(1626,210563054059570),(1627,136905372393625),(1628,69520245219352135603650710),(1629,421968579602586680676597562990033339809798),(1630,140754199961753),(1631,1153058409979633848),(1632,1396185707433091094),(1633,4868228965829569979957366237839382),(1634,207265190436932),(1635,69825297080345),(1636,113261375840403),(1637,15121652085187000624538223610226065412),(1638,8633995072433504403602),(1639,1441214007192395801),(1640,855785096552530073),(1641,1144041864204927194),(1642,9371999958209550385212),(1643,1387141124380311572),(1644,14899667097),(1645,195724143632487),(1646,15503646873),(1647,1058466321707524243),(1648,14647124667723489001476),(1649,1004406083547381919),(1650,571989591826178073),(1651,72544035516921255206125680),(1652,15906545853),(1653,119860995498074),(1654,986399931912011934),(1655,14093884491596361588791),(1656,574474002033287802400930152614),(1657,128657827389637),(1658,14765694997),(1659,11364185258425120677941),(1660,50581494734884),(1661,109416273132223097295503434),(1662,25501851677),(1663,1044959922348408968),(1664,628937619888421297916327288916),(1665,1720444884228071486),(1666,954869784503320722),(1667,1071986469458256035),(1668,1445688469291941908),(1670,12987016786332638355488),(1671,1148548761762848943),(1672,228706942304318),(1673,1117014763647205430),(1674,234991013062435423517473174738464529231097268984217606),(1675,136355146301539),(1676,227056332455986),(1677,1144016572148334655),(1678,1873567268135690290),(1679,1153061708111470767),(1680,132507124949218),(1681,98966247743540),(1682,9372026982009962094644),(1683,128654940856372),(1684,8154289629232989634696),(1685,50581494734889),(1686,9150639029325103300719),(1687,14899470489),(1688,1715904446934171668),(1689,175928102076476),(1690,136905372786872),(1691,52178243255081260602010120081843200026),(1692,162731278016529),(1693,1715941281177722930),(1694,1062978720179380399),(1695,345766932551972371420947895787740986589331),(1696,1116958684661334040),(1697,113812272791734),(1698,1896077572711030825),(1699,927840490963058740),(1700,59377587773466),(1701,175926021677081),(1702,8670969634721742938284),(1703,140754603040975),(1704,25501851693),(1705,136354072313941),(1706,98966449619093),(1707,175930383753241),(1708,195719982325801),(1709,69825162862617),(1710,14056842373115293614154),(1711,1342130966160039973),(1712,1071986469458690123),(1713,810733705035440277),(1714,1333094629511577608),(1715,162731278016519),(1716,120960977551519),(1717,12765570287405265018909),(1718,990909028090732696),(1719,15772041379),(1720,15772082339),(1721,75262569062031781549850772),(1722,1441185969578876953),(1723,1441221703706779673),(1724,15168102547),(1725,14647093112288856678418),(1726,14765695045),(1727,8117553797862142673048),(1728,8191345281055881330840),(1729,8892389116999288766630),(1730,231454110531634),(1731,215509514117186),(1732,136905171460322),(1733,14295400541),(1734,14294949909),(1735,9371900854832116990078),(1736,16712081592),(1737,2292105426830165765949484571869188),(1738,1044943978355826841),(1739,1387141674135920659),(1740,1396146124410445846),(1741,616563659809352239834249511062),(1742,103915929829525),(1743,1387163115082653732),(1744,14295793757),(1745,1144042955796766823),(1746,1896074820777844772),(1747,963211045192985788600021024774),(1748,1607847196761096233),(1749,828755250974539926),(1750,1603402427918024802),(1751,96722551828111107021045792),(1752,231454445838377),(1753,1333127614860410916),(1754,76775423657683430598312062),(1755,855786745484386458),(1756,93700385132288238238384187),(1757,209464213651524),(1758,122058005766296),(1759,7859159753297432559769),(1760,9187437918794227794073),(1761,25502122029),(1762,15385080012813586153514),(1763,8375677594010597482646),(1764,120960977592474),(1765,209463542431794),(1766,569508639763471540112310386747),(1767,1751954682080706564),(1768,1724175665335251888982071854546948),(1769,14124447072712326717601454937149063172),(1770,28186607676),(1771,208912914014261),(1772,122058811130002),(1773,93700606493217122753052731),(1774,1396185707164614694),(1775,128658297020563),(1776,210015244656719),(1777,1085496716369977517),(1778,1486237360290619461),(1779,71335294344894647226482863),(1780,119860593516741),(1781,7748737179928536990979777603788882),(1782,1076488967493869762),(1783,7010609527555859275949),(1784,117572721930475793989894150),(1785,5050909321196418182810300444950690),(1786,995399983804268701),(1787,75264524651094624347521176),(1788,28186476597),(1789,414364154624098324),(1790,46732801359897),(1791,72544035516921255206125620),(1792,111228038350008171214241850),(1793,175926021627952),(1794,11806195459490819924005),(1795,1724948479962685481),(1796,9408897926320587399322),(1797,1144045709810909342),(1798,8781708649256550097071),(1799,21542699061),(1800,8855491124149307170868),(1801,1396149973036736550),(1802,8043739782374401204373),(1803,23891640325),(1804,16175161575),(1805,118488824206697214043758598),(1806,13020602547),(1807,127005808066706),(1808,119988322814695694584037380),(1809,1044962122311164070),(1810,8781695141208057569449),(1811,1896052830545289252),(1812,15906611389),(1813,136901614280841),(1814,136904701288617),(1815,25704243292),(1816,918837140670292132),(1817,122060489261253),(1818,69520023853916902279889046),(1819,1080985971058180305),(1820,102266795696182),(1821,8781713157805590503619),(1822,120960574726297),(1823,126454038577237),(1824,628929761722956791044394246203),(1825,579422437386238531228627591315),(1826,124808798503109),(1827,1144034165945254038),(1828,1058467972988494019),(1829,209461126332448),(1830,3112989),(1831,25502253115),(1832,7248191529),(1833,1121500773102297111),(1834,136904768413849),(1835,195720318345284),(1836,136905372377257),(1837,25502064669),(1838,1117005968963780728),(1839,954863182198333499),(1840,15168135349),(1841,1387141674270367764),(1842,169328482099220),(1843,7707630114872405575826199806001156),(1844,1387141674270367785),(1845,113261375897751),(1846,175925820317721),(1847,210015244476471),(1848,195720317820963),(1849,111230030679463161708249146),(1850,1396146124611698710),(1851,14765695171),(1852,11806753976772442914868),(1853,1153061707239186583),(1854,102265051635863),(1855,131953878474810),(1856,131953475821620),(1857,959374485789884567),(1858,8191340768108593004690),(1859,76773431058011906330050619),(1860,72544035516921255206125626),(1861,486442642000461874),(1863,102266796671027),(1864,70730646904592900950057044),(1865,69825297350715),(1866,69826236891195),(1867,986386185600532627),(1868,69826371223611),(1869,13356212885382383886434),(1870,1144046262183952436),(1871,1080963973643755579),(1872,572016532612939831),(1873,1144016572014460980),(1874,1873567271356948535),(1875,11216124826914795118632),(1876,6936818042713390014618),(1877,106663500832919),(1878,1153061708514443471),(1879,6789163014333828087944),(1880,8634112153374935605300),(1881,1818831),(1882,846779545692692634),(1883,1148544913472209071),(1884,1040456320707346486),(1885,932356736383549611),(1886,119860459299015),(1887,62129319673903),(1888,71939794188730202729169068),(1889,2285845),(1890,1414162722144469018),(1892,986405430141468826),(1893,9408839380075791401135),(1894,819742003801809045),(1895,999899183438823573),(1896,999919527357005975),(1897,1148538315060330682),(1898,25692219556204164505796614),(1899,1121523314768527556),(1900,14899667106),(1901,69826236604441),(1902,71637009259452786955165844),(1903,121508719968428),(1904,121508719968421),(1905,1144046258962169919),(1906,9371999948312939389012),(1907,8744603467186022228116),(1908,855784546461098137),(1909,959366237238042777),(1910,121510733455532),(1911,8781695141206715383966),(1912,1148545463832141990),(1913,837769594772381754),(1914,10182981076687983411221),(1915,60480320667690),(1916,614082641722238621718240624804),(1917,8486457129394896838751),(1918,145655974592827369775372087065332959723524),(1919,631415313429530980201629188242),(1920,1153061707843092655),(1921,25502294107),(1922,1441214007326613529),(1923,53171411944244758420256114985530343428),(1924,1148544913472151727),(1925,136904768413865),(1926,136901614297225),(1927,76775645036653652596973747),(1928,8523224525002509721750),(1929,6936804533563976556697),(1930,9371999958213174616116),(1931,76773947729005798654902398),(1932,1148548761762881719),(1933,17114652846),(1934,1148549312122437783),(1935,9408879910273146044591),(1936,130857387237542),(1937,8781695141208057634974),(1938,27985281115),(1939,64079267288767121828520082),(1940,127008827957394),(1941,855784546662473897),(1942,9408839389971127525527),(1943,1148554260529266878),(1944,1040432131384615062),(1946,1040435979809628329),(1947,1085498917339250839),(1948,1076489519061254295),(1949,1148547113099706558),(1950,131406606360739),(1951,96721887745345894692323388),(1952,9445818463005819003055),(1953,15504007351),(1954,8121098293),(1955,72241878051680066983215262),(1956,175926021627936),(1957,1148549312122642583),(1958,127006948999314),(1959,9408668240539762811033),(1960,959374484850278546),(1961,124809335447747),(1962,106664910282911),(1963,1612347497383387183),(1964,126456052408487),(1965,1053963273782206618),(1966,842270998262964375),(1967,9408681751889541669027),(1968,7822257256847622438975),(1969,136905372401833),(1970,209460992016409),(1971,986394983572717723),(1972,4827755765672994872631162500858019),(1973,13758865594),(1974,9187537021075908370600),(1975,15503605923),(1976,15168135331),(1977,1153061708514418895),(1979,9187325324955051434148),(1980,999919528095088794),(1981,1144050657008746559),(1982,115461787800176897257627742),(1983,15503679651),(1984,1080963974650716214),(1985,14228070417),(1986,1414164371814653994),(1987,873798943896707223),(1988,21475328017),(1989,1053968770869780564),(1990,120410818715801),(1991,96722551909212737309032510),(1992,8634062631925674623125),(1993,6235711151427128836244),(1994,1414164371814653978),(1995,1603413424443506756),(1996,102264782626874),(1997,102265185853589),(1998,918833840860192924),(1999,1144046259230531642),(2000,1144046262184001594),(2001,9372026979811342057640),(2002,1148531167496429731),(2003,1950120765219479577),(2004,3137899),(2005,1144046262788341919),(2006,1035932929870848162),(2007,1062978719843868847),(2008,11363951037711070486581),(2009,8634112156673470488634),(2011,9371936898472609824889),(2012,116560716038202),(2013,139648178307193),(2014,139654688800952),(2015,8892380108699918360762),(2016,1724912745834659862),(2017,120960977461407),(2018,9371900854832117121176),(2019,208923317321788),(2020,990909028493410459),(2021,6936791021115222990996),(2022,8634031051746929598548),(2023,116560715784250),(2025,8191178623127234265239),(2026,113261375930526),(2028,837768498012176421),(2029,828762948898160788),(2030,70730351792736861527957666),(2031,139654083887213),(2032,7047480482860056608904),(2033,572015982857125943),(2034,14020606488585172320348),(2035,8855473085557985108026),(2036,628946084140266739667064602770),(2037,120960574865555),(2038,8670956115124821647541),(2039,8707921659766834151599),(2040,6678523090535762395284),(2041,1121500773102297127),(2042,34156213174254881468768297),(2043,1711484969543696437),(2044,8670969634721742938274),(2045,1053962722549948575),(2046,10404369016175146000402),(2047,113812474093747),(2048,10201538577),(2049,1144051210657390773),(2050,131407344656581),(2051,1058452577207967890),(2052,14094370921041806483550),(2053,824258248618221716),(2054,927837192025522216),(2055,4694421210133329652608191875244667684855529476),(2056,131957301944532),(2057,139648178307157),(2058,21475344401),(2059,139652205052030),(2060,1144016572014461054),(2061,15503630499),(2062,8781708649257691013290),(2063,8191340773607359463611),(2064,136353670168696),(2065,8707921672961711890605),(2066,17114554566),(2067,71032583243129772234465454),(2068,120409812222110),(2069,131951596871792),(2070,13289119903),(2071,14020606462196490043484),(2072,13020651699),(2073,1085496717511139533),(2074,15168192699),(2075,16711491737),(2076,66195846807381092850811042),(2077,9408897943914652590239),(2078,1657386792662171695),(2079,68310876637340193592213667),(2080,819747494782476325),(2081,4169459615997909966889),(2082,8670771448846790983843),(2083,1153061707239088287),(2084,846777347407683748),(2085,8117553797862142804154),(2086,1058454777103835314),(2087,1153061707037761695),(2088,1035930177400258623),(2089,116560715554874),(2090,106663500800151),(2091,4259929638372363518329334689455885696635027460),(2092,1441214006856900640),(2093,1657386792662163504),(2094,126458065264742),(2095,572019281995685929),(2096,15168192695),(2097,117110136315997),(2098,12483723325),(2099,208919693000796),(2100,1396172513293557801),(2101,69826371092539),(2102,8117553791813754970268),(2103,616558219569349973360910762130),(2104,126458065109085),(2105,508963386701553705),(2106,1441214006722633753),(2107,579413369261873683508621492378),(2108,1035927976698961979),(2109,1121496924677275796),(2110,7010609527555859218597),(2111,11364230276286700634171),(2112,8634067138824910569624),(2113,579425458335557319527531774011),(2114,9187537015028862869673),(2115,628946083992490100903155580988),(2116,62266727195152508242870422),(2117,569511057762752311693304676501),(2118,128657088397405),(2119,131955623329885),(2120,7220805245081456353340006162628614),(2122,1035927978377003071),(2123,130304812941468),(2124,8523323606392395554974),(2125,106663500783767),(2126,1040455773703495846),(2127,15168135315),(2130,17181909161),(2131,139654688800937),(2133,130304208863397)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475392 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22d483d81b71e4d 0xb8419f81730d8a 0xcdc54180d70d42 0x2d4c41a43378506) (w 0x108c28280e70066 0x1a86573891c89cb 0x23dc48e8d751275 0x3a1c4a947579ec2)) (q (w 0xc723fac9471a36 0x36c63788358772 0x1a0453c84230a0a 0x2d043908e8f0eae) (w 0x2eac42688530f26 0x28ec81b86030fea 0xcdc14183df0ab2 0x2424051892a8c07))) (q (q (w 0x29e42c784e48d03 0x36c0c78bfe89cb 0x24fc15f8cc107e2 0x1fd6828890f1262) (w 0x10867b0842114e5 0x8da272cc6509c9 0x278c738823f0ebe 0x185c4ec81a3134a)) (q (w 0x163c01784e51b72 0x10841d98a7914e6 0x1fbc3fa86450d02 0x20044268b410f26) (w 0x2eac42987211096 0x376c4a1442185ea 0xd2c369842109cb 0x2eac42687930afa)))) (q (q (q (w 0xcdc14183df0ab2 0x22b478b44218c06 0x88421f8423038a 0x28a43fd8b530b76) (w 0x1e443ca858f14aa 0x7cc1c08c650da6 0x26f41a59069057e 0x25bc49c8917210e)) (q (w 0x10844a3901912ca 0x88630183370506 0x41444878f0511f5 0x114424784d28843) (w 0x13ac210448f88a6 0x214c3c9872109ca 0xf7c2ac8bab109a 0x180c19b82210506))) (q (q (w 0x245c54989028843 0x346c4b2896f1272 0x180c1108421128e 0x2462110c283066e) (w 0x10ac379428395b2 0xcde28085031352 0x23dc48e839501f5 0x181c84a86ec8843)) (q (w 0xb3616689288afb 0x152436c861d0655 0x180e4c085ae8657 0x35ba322c3431ec5) (w 0x139c36e468185de 0x347450f8a590f36 0x139e16883950772 0x1b7436d861d2119))))) (q (q (q (q (w 0x20e4506857c8de7 0xb3449c475f8de6 0x34fc15485fe859b 0x3c466f82f10622) (w 0x317c28189a91bb2 0xc464d48dd9136a 0x1e5664480f71841 0x1b742a484211389)) (q (w 0x1bb41c0884b143e 0x341d582a906fa 0x1e5466f82f10266 0xc442ac85690ada) (w 0x28444f690850d02 0x248a188c2210bc6 0x139c75087f58c3a 0x139e5f1854918de))) (q (q (w 0x24b430383b90841 0xcdc2ac84e71296 0x178c50889ed1506 0xb32188c3110442) (w 0x178c50889ed1506 0x88418882cd92a6 0x10860608c888623 0x3b6464480d915f5)) (q (w 0x36617486811592 0x38cc23a848708a9 0x329462f84ff0a5a 0xdc25f81c106ee) (w 0x33fc6ef842b084e 0x26b419f8f0d01b2 0x1784369831105d2 0x10fc84d40d98442)))) (q (q (q (w 0x17fa273ce330a06 0xeac12c86ed1c5e 0x3832303ccdf001a 0x167c23889e50cce) (w 0x242c703891c910b 0x181c2a489c50dda 0x24e2303ccdf0756 0x259448b89291056)) (q (w 0x163421180ad0c0e 0x39c36285050156 0x221464482f10266 0x139c2ac85690ada) (w 0x364188834f0d02 0x181e11085e10da6 0x407a415cea906f9 0x109c22a84d108ea))) (q (q (w 0x140c28081070856 0x22d62f086d31c66 0x212c50f832b1d21 0x36d445a85590afa) (w 0x1b4c188834f0c0e 0xc4606c82210bc2 0x3405583071055 0x4cc518856d09fe)) (q (w 0xb8c3628681006e 0x41bc095882a8657 0x1d7c66a460785c6 0xe842688455081e) (w 0x3c0db86070702 0x377c2d185590ada 0x10ac213832b066e 0x38ac1a586c519fe)))))) (q (q (q (q (q (w 0x1b4c06c831105c6 0x3f1206cc2210bc2 0x364110864501ae 0x419c2a4875681af) (w 0x212c4298a1f0e42 0x27b2188cd8f1902 0x381c64044d18bc6 0x6bc75189091256)) (q (w 0xc4618884d12032 0x5400b840b1795 0x88406b83108817 0x35e06c83df0ab2) (w 0x3642188d07109d9 0x13b611080d7067e 0x181e1108e5901ad 0xc4468086ad1f31))) (q (q (w 0x1ab672089468623 0x178454f83110da5 0x88406b84ed0c0e 0x422466840d781b2) (w 0x1dea06cc0ed068a 0x88643d88af11be 0x18ea188cee51295 0x3f4a276c05500a6)) (q (w 0x1d411d460781ea 0xf5c42a80d28eaf 0x1b323afc0751376 0x1b2c22a46898d12) (w 0x364541883b007a 0x1b8c198908c8ef7 0x215653b87f7143e 0x257c59283311021)))) (q (q (q (w 0x40dc42a8961121e 0x31a41c0877b01ee 0x37641778ecb1c66 0x304c5c5863d192e) (w 0x1d7c73583d503ca 0x109c73d87011c6e 0x409428184230856 0x35e06b856b07be)) (q (w 0xf7e0398075204d 0x4c45c58a3300d9 0xb446fd477b87be 0x22d63ed8ab690ab) (w 0x23fa3efc7df2129 0x16ba4d2c8fb09d6 0x187462a49a9881e 0x279661486ec937b))) (q (q (w 0x32d2518c2f11511 0x2ebc4924a7385a2 0x17fc177806e94f3 0x165c2f94a899056) (w 0x2ade25b844a9527 0x2d92583c34315d9 0x7cc0534b538c7a 0x403400c8395057e)) (q (w 0x2314008800d11ba 0xf541d58d471492 0x2c2437140a787ae 0x3fd2584cc6917c6) (w 0x403400c858f0c4a 0x2314008800d11ba 0x23761eb83d51492 0x2d9625d84b70b95))))) (q (q (q (q (w 0x2eae2e78c970b95 0xdc01884b1089d 0x2ebe4da852d1fba 0x3b5a5e5c6871be5) (w 0x14b47ee80370962 0x16642ce859b136a 0xdc76b4bff81ae 0x2d467a38b509843)) (q (w 0x173c2e582af0d0d 0x3c01b8b509853 0x2e2c3bd8d3d0022 0x38cc71b8c2096a3) (w 0x1b32610c59b0b3a 0x3d342804ca58e0a 0x376265ac6c505de 0x32d466ac59b0b3a))) (q (q (w 0x10dc2804cb5936a 0x440078dd899bf 0x2e2c3bd8d3d1a03 0x155c3028df49a17) (w 0x3fa47a6840d0916 0x40446858f7117f2 0x2e2c66a8e33196a 0x181606b8cdf01ae)) (q (w 0xdea610cc2101ad 0x97c0988e6118be 0x173c2e5866d192e 0x325e5fc80d70baa) (w 0x312c43a812b1425 0x21d65c58b510cc2 0x4c45d58407006d 0x173a5a8c52d0a5e)))) (q (q (q (w 0x1aca01ac035006e 0x155c15184970922 0x14d4336812b0b9a 0x2d4464b84071696) (w 0x35c2ea8875006a 0x335455e8f7f1716 0x35c30285d51716 0x181615685d28547)) (q (w 0x21d62f88fa90dd5 0x2d2e32086170b22 0x1292343c2b10d0d 0xd40af82f11056) (w 0x317c24584710aae 0x35c730852f0a6a 0x23344e685cc96a3 0x4c45a84b8b9756))) (q (q (w 0x14d42038f0e96a3 0x4c406b8e610eae 0x35c5c58b511852 0x12946ec47578546) (w 0x40442ab8faf02be 0x14d4297848b08e2 0x40444d1415f8546 0x4cc1b88dd91c92)) (q (w 0x2f2a0afc2a302be 0x11d456a84070c0a 0x14bc2458bf918be 0x1d5c0af86870a6a) (w 0x129606b8e610546 0x4c409988cd0b91 0x57c1518687094a 0x398411d415f81ae))))))) (q (q (q (q (q (q (w 0x42648558d3c8477 0x35c730823b001e 0x32942ee815f05de 0x2fe458b44a581ae) (w 0x8ec84c81e900ae 0xbbc00b80d71cc2 0x32942ee815f094a 0x1c645d3415f81ae)) (q (w 0x30845ff813303d3 0x57e06b815f0b32 0x129625d84b71639 0x57e0af8cdf01ad) (w 0x17262e883270da5 0x155c12f81610bfd 0x2852302cbf90bff 0x14d4178806d080e))) (q (q (w 0x2e2c0c481310476 0x57c15180d70baa 0x14d42198ca88e33 0x1c643358b650b96) (w 0x1c6606b815f0baa 0x14ba3abc05518b9 0x8ec5c54a1598be 0x175438c82ef0546)) (q (w 0x175455e80d702be 0x26d20afc0d702be 0x17fa0f4c13303d2 0x14d45fc807708c6) (w 0x335409989b503d2 0x35c0af859d0b32 0x94c319860c82bf 0x1b144d6804c8477)))) (q (q (q (w 0x12f426085cb0bba 0x57c06b8077213a 0xa9c15585cc809b 0x173683b837e8547) (w 0x32922ffcf4d1755 0x176c06b47198bb6 0x35c84f85ff15ab 0x3dc4026815f0ada)) (q (w 0x12f426085ca809b 0x2c5e572837c8bff 0x17325a8cb750dd1 0xbc6039806d05e2) (w 0x22041558a3100dd 0x28c61538a309103 0x220477785d100de 0x233434385d09103))) (q (q (w 0x17241f246879102 0x130403881330b9a 0x1b0c0af868700ee 0x1342cc859d0b36) (w 0x172606b842f01ae 0x2b9a343c3e50b99 0x176c2e448818f26 0x15247f145c981ae)) (q (w 0x238475c87e1103a 0xf23f0c59d0b36 0x33fc28286d3020e 0x317c7214107885e) (w 0xc1c369481d8eae 0x28c2470c4ff0156 0x207447085d1119a 0x1a1c03b866d1056))))) (q (q (q (q (w 0x57c2ac87e10266 0x16642ce859b0d86 0x172406b85d5009a 0x16742cd8d048b93) (w 0x341e7820c8fc3 0x57c2b480d90fc2 0x172406b804d0d86 0x4c40c682f0841b)) (q (w 0x166c2ce8599041a 0x13606b815f009a 0x57e33e84330b95 0x57c5c58eb70021) (w 0x12442694035806a 0x1c45d78ac7089e 0x166c2cc80370062 0xd602680d7006a))) (q (q (w 0x2b120afcf3f129d 0x35c2ce804d0cfa 0x3ada01ac035001e 0x118c302420d87aa) (w 0x26d4006853508de 0x13410680130266 0x5640ce443381ae 0x10cc56a803482b3)) (q (w 0xd602680d7041a 0xd2219c34b1079 0x3bba01ac04d0ad6 0x1c041658f730cd2) (w 0x13406b80350baa 0x28545fc8294806b 0x1cc2e682e30a5e 0xa5609883d70ae2)))) (q (q (q (w 0x15c41eb8f3b1efe 0xd606b804d006a 0x14d4296815508d5 0x118e33b8612889f) (w 0x81c1a18cf11809 0x172633b8e248ae3 0xbe2302c56b0df9 0xac43024677872a)) (q (w 0x41fc49f4605836a 0x14d4205869e8fc3 0x102e1ee86f7030a 0x181434486850369) (w 0x1be44e690288c0b 0x1d403b856f0dfa 0x15ac12646058c0a 0x18f433c88dc849b))) (q (q (w 0x620dac1b50d0b 0x348068b4d1fea 0x21f459c863d118a 0x2b242c681b50df6) (w 0x413c34482e30d8a 0x1814126868103ca 0x29e2b780a6836b 0x1a2405386850df1)) (q (w 0x29e0da8605049a 0x446a380ff0031 0x2ce4462800d201a 0x1a040da80a710fa) (w 0x1814126904f03ca 0x2b4c73c40198d12 0x21143c48721014f 0x39e207fce8f107e)))))) (q (q (q (q (q (w 0x21143c487210cee 0x620dace8f107e 0x29347364019a14a 0x23fc49a894309ca) (w 0x1fbc0568bb0849b 0x1816727883f01fe 0xd2c4ba80ef0da5 0x38f4067834b1dba)) (q (w 0x20fc09f900e8cef 0xe1403588911a92 0x24c483989068d0b 0x1a141fd85a88d13) (w 0x20fc04b87ef0e72 0x217c4498d491986 0x20b42c78625131e 0xe1434483ad1b9a))) (q (q (w 0x25e7478ce71d12 0xfee7bc8eed1ad9 0x2d7c74290051ea1 0xfee1fd805701a6) (w 0xeb4498858f0c09 0x16344e4824c8c0b 0x115460a840f0d8a 0x12c4369803d069e)) (q (w 0x23fc7368934849b 0x69404881668d0b 0x3d247c28f950332 0x18943024167872a) (w 0x59e73c868502ce 0x59c49f8e7f1cad 0x1c8405684f9081e 0x3fc0da87ef0f32)))) (q (q (q (w 0x21a441f8839108a 0x9842f5824d1476 0xcdc2978f790a6e 0x144c28188e51da2) (w 0x15ac00580190e02 0x3e4270809681ff 0x6438086771bfe 0x15ac00586d3069a)) (q (w 0x34c442e409781fe 0x6740ab815a81ff 0x14d42cf8ca882af 0x15bc33c846f04f6) (w 0x59e3f78a3682b7 0x2152126c397193d 0x56c735427b872a 0x24922b7c1e50d02))) (q (q (w 0x2102302c93504f6 0x14dc371883f13d2 0xe043ab84750a5a 0xbbc60983770c7a) (w 0x31a46ec83d504aa 0x19dc81b83f51cd6 0x15bc19b8eb3084e 0x140c280875f0846)) (q (w 0x25c00c87010ad6 0xfd617487d2812f 0x103c1c089c10dc5 0x36047a8816f0a6e) (w 0x211c1558c6907f6 0x3cb47358d711826 0x3acc76c8a831f4a 0x336428180f301ea))))) (q (q (q (q (w 0x6438080970ad6 0x170c7a787328033 0x333204bcf090cfa 0x1ccc1fdcced094a) (w 0x25c37f83db1d0a 0xfec74240979e12 0xb441ca80fe87f7 0x129633489ca81ff)) (q (w 0x67a2b7c701197d 0x101c45c45c38cfa 0x1bfc0c2869f0a6a 0xe7c13b837c8d0b) (w 0xfb213bc2e30a62 0x8142e8439f8332 0x18d631a80ee8d13 0x11d434f80551cf9))) (q (q (w 0x3d6c27946e39da2 0x134c214844a8def 0x1d7e27985510bd2 0x106c0188037091d) (w 0x2dec47a475f8ebe 0x21562b5898a903b 0x18744b440198032 0x238633f8b9a91bb)) (q (w 0x1b24dacaf11281 0x1a124e0c59b0b3a 0x64383468580ea 0x285633989e98df2) (w 0x1a7a518c6e30a05 0x29241bb4a4d825e 0x2926177800f04aa 0x19c433781311189)))) (q (q (q (w 0xc4c1748f191b6e 0x34c57948c587a6 0x2b4e19e8332958b 0x9d630782750d65) (w 0x2b5619c81eb14e9 0x56a1b0cffd06c1 0x56e33c846f13b6 0x11a40928c4b0f0d)) (q (w 0x1e1e724852d0a5e 0x322c06488e91fe1 0x11bc22780710c1e 0x3972038cd0700ee) (w 0x218448a444fa076 0x2bce17187d291d3 0x277653289dd1bc9 0x2e6a59cc43d0469))) (q (q (w 0x14b400c84f3200a 0x31a45c44b4d8ad6 0x36da5a6cb4d0a6e 0x2f7a5b2c3d70262) (w 0x2dee2968b759d66 0x115c38e89cf13a5 0x4c429785350a6e 0x2e6c31e867d1cba)) (q (w 0x83600c896d041a 0x210440289dd13a5 0x273e2c8871d1392 0x274c40187ef1b59) (w 0x273c29b852d08ae 0xcc440886910992 0x185c10689630c7e 0x2d344b4896d0b22)))))))) (q (q (q (q (q (q (q (w 0x15ac00c84e10a26 0x4600885e8841b 0x3cba2f4c3d51bdd 0x15ac1068019111a) (w 0x25a0f7c1ef09e6 0x22f47a8875f0212 0x10a436282f309f2 0x154c666846b0b36)) (q (w 0x12c410684f30aa2 0x25e2b581ef0a6a 0x11d46f684b70375 0x26445cd4109802e) (w 0x13cc2a88109012e 0x15ac0f785350032 0x15ac7688502812f 0x101c34f4109841a))) (q (q (w 0x14a422581bb896e 0x25c00581090962 0x25e279820d0ad6 0x42604b856b16f5) (w 0x2f8c6348dbb1fc9 0x834084853710aa 0x140204bc097081e 0x3a1409a81098376)) (q (w 0x15ac4f480d316be 0x1544106809704ba 0x31620f7c85509e6 0x1a7c3718339030a) (w 0x238433e859b0b8a 0xf7212ec0191736 0x3162179cb9d1ff6 0x1b21eec5350b86)))) (q (q (q (w 0xf7409789c11862 0x170c5ef412f8a6a 0x106c1798553025e 0x972097c01911c2) (w 0x4014362852d0aa6 0x640978b9b05c2 0x34c5af8e84825f 0x4bc20f89e9200a)) (q (w 0x25c106856b03de 0x11540818502812f 0x2e6a069c00b09f2 0x4be00c81038cf6) (w 0x40ec00841ef812e 0x4604b815b172a 0x287c3fd8a77152d 0x3a12106c829105e))) (q (q (w 0x34a12ec07508de 0x1544008825d09a6 0x13cc0f78097142a 0x32008cf510ad6) (w 0x140a069c15b2076 0x7bc0088eb31992 0x2e6453a40118ad6 0x163c34586d883df)) (q (w 0xf764b182f38c4a 0x15ac04b843f1385 0x38a4773443f8022 0x444bb843e88d7) (w 0x258c60c8e568023 0x25a21fc927128a 0x40c00744b1942a 0x106c04b80191bb2))))) (q (q (q (q (w 0x10fa25bc56b0022 0x1b2221fc96d0c4a 0x2e6c211863d041a 0x12dc81d843f0a02) (w 0x15ac258840f012e 0x972106c0190022 0x15ac106815b82b6 0x269c47a420d812e)) (q (w 0x34e0f280d2887f 0x140c07881030019 0x83404b80191d66 0xa145b341038ad6) (w 0x13c4297420d850e 0xa1c14283a5061e 0x1bc08882e50c76 0x56c03981e50cf6))) (q (q (w 0x1be04b841b083e 0x39ac00780371411 0x25c20d815b05cb 0x44081856b00de) (w 0x40c20d8097200e 0x83431d406f8022 0x25c2b5812e82b7 0x19e40388eec825f)) (q (w 0x4bc74b800d18b6 0xb9c06480d302b6 0x107c081856b00de 0x1b22008c0970022) (w 0xb14101406f998a 0x231c69c88c280e3 0x3e4c1a8810c812f 0x824175833881a7)))) (q (q (q (w 0x2f1c48a410387b2 0x4be493894512c6 0x4ba004c5d70011 0xf54355412f91ba) (w 0x19c4039852f0dfe 0x1bfa0adc56b0022 0x442b5867107aa 0x396072812e8407)) (q (w 0x3946ca80f71411 0x6ec45c8d0f0a6e 0x3a1423a8553026a 0x1544039856b0406) (w 0x24338807702b6 0x34a097c0190022 0x4d619b80d3833a 0x54052869f1f36))) (q (q (w 0x154c1018d0f025e 0x1dc039867102b6 0x29600c80110ad6 0x1bfa097c4cf156d) (w 0x3acc680415b87ae 0x14d2101c56b014a 0x8360f48133025e 0x1bf40dd86a30895)) (q (w 0x4c41eb815b0a6a 0x44004820d0406 0x5ba101c56b0032 0x231419b420d84be) (w 0x13d4066849a85cf 0x80c2b5852f165a 0x6ee0dd853486a3 0x3946ca8c13030a)))))) (q (q (q (q (q (w 0x4400489a10d0a 0x80c052856b0032 0x1bf21d2c3510a6e 0xec22a86a30816) (w 0xe94334866f01ca 0x15ac00c80110012 0xd4429b8203014a 0xcda1d2c56b19b2)) (q (w 0x81c778440b8ad6 0x126e759873288eb 0x154c052856b07b6 0xd441d2840b0aa2) (w 0x324c39944b18406 0x12c437f84b78cde 0x2942b580110816 0xd442a885530406))) (q (q (w 0x293439940a5874a 0x15ac5bd80a48407 0x4d43e58c1286a3 0xd442a984f102b6) (w 0x29400c856b1e32 0x7a40988d00826b 0x4014338866f0a6a 0x2942b58011026a)) (q (w 0x350c37180d2826b 0xfec19788d081a7 0x130c07285291de2 0x10f4223803b1ffe) (w 0x34c1ec8fe10e66 0x2437f8ffb033a 0x106c2b580190022 0x14dc09a8f91083e)))) (q (q (q (w 0x34e05283510aa6 0x343c37f8ffb0935 0xd442a980d30816 0x4d4052841f0ad6) (w 0x56e01d810a81a7 0x102c7aa81ff0671 0x80c7fd8caf02b6 0x14dc2a98c5901ca)) (q (w 0x14b429a8ed102f6 0x19a480286710cde 0x6409a8f9101a6 0x107c20d856b0022) (w 0x2dd427940a5814a 0x42069c56b0a5a 0x34c776856b05ce 0x102a072c0a512ea))) (q (q (w 0x3a1209ac0a512ea 0xc9c3e3412f825e 0x2ccc0648ef108ea 0x1bfc1ed8733025e) (w 0x15442a980111a1e 0x19c425b412f85c2 0x440048135025e 0x15442a9856b0032)) (q (w 0x39607280a501a6 0xd4c01880330215 0x77c0ee8133033a 0x14c413b8b650616) (w 0x6417183a1118a 0x111c35940318022 0x1ccc085846b0586 0x3bb42a9819d17a6))))) (q (q (q (q (w 0x1b8c34f84f10aa2 0x3fec37f40338836 0x6400880090066 0x39420d84f10062) (w 0x34c2a98eed0aa2 0xc40cf856b014a 0x1544072841b09e2 0x29406985531dda)) (q (w 0x10f476940338ad6 0x14d4768817b0216 0xcc80286710cde 0x106c27880310022) (w 0x154c776855101ca 0xcdc2b580a501a6 0x133c39940338ad6 0x343c37f86b31ff6))) (q (q (w 0x3e946e3412f8022 0x401433785a31da2 0x11ac13e812f0cd2 0xc401982e117a2) (w 0x1544072841b09e2 0x2406985531dda 0x2942b580190022 0x3bb42928de28063)) (q (w 0x3cec2cc8b8a8067 0x3f22052c07300ee 0x14bc01881e500e6 0x10e474140d38ad6) (w 0xa2435985010a06 0x3bb46258c950586 0x198c03980d30aa6 0x6400880090062)))) (q (q (q (w 0x392417240d38ad6 0x44331878718b6 0xc44ca80d30ad6 0x133c237827481cb) (w 0x32540068dd8825f 0x154c625812f1a0e 0x34c07286631dda 0x6400880090ad6)) (q (w 0x3c428140098062 0x32542b5800900da 0x198c2a98c4b1a0e 0x39477680110062) (w 0x362ef86888013 0x462cc85dd0b91 0x3a1200cc38500d1 0x542cd85d3080e))) (q (q (w 0xf542b58f2e8063 0x1a43388c1280d3 0x109c371406987aa 0x1dc2b590250a06) (w 0x26645e1406d80d2 0x24b416c86c9104e 0xeac28580091276 0x1b433d8d0f1826)) (q (w 0x3eba034c56b00d2 0x1b62cc80a50d4a 0x1bf437f86710e0d 0x34e0848534814b) (w 0x139c22a86a70511 0x2c3ee89150076 0x34c458806d158e 0x39b408a89010a5e))))))) (q (q (q (q (q (q (w 0x1cc49b82d906ba 0xac45cd86f90756 0x1e6441f8793070a 0x28ac42287211072) (w 0x15ac05283d5128a 0x1a400489510a92 0x2e2b580a507b2 0xab401880771461)) (q (w 0x1cc33f80351d6e 0x2c2b5800901ae 0x14bc0298e7c8063 0x4044246863b0a06) (w 0xc42cc8faf0c26 0x3adc33f82a91396 0x2400580d7006a 0x9142fb400b8ad6))) (q (q (w 0x25041d689328063 0xb840748ad280d3 0x2960fb8c0c80db 0x34e15e861b0d25) (w 0x842072c59d1091 0x192405240e98372 0xa5400b869e814b 0xc4c00340f18262)) (q (w 0x246978c10800f 0x4262b5800b1616 0x422097c6a11259 0x312c4d1410996fe) (w 0x56e098869e826b 0x15ac00480f11cb9 0x15ac75981090016 0xdc409a87e881e3)))) (q (q (q (w 0x264c4ed812b0266 0x19e42378a2510fa 0x2c00480f1089e 0x4540dd40f18212) (w 0xeb441c879906ba 0x25442a48a2b070a 0x251416c856b0012 0x28aa099c10901e2)) (q (w 0x3ac480813589d2 0x3c44a281331412 0x397400489510a92 0x15ac133800b0212) (w 0x10ac084800912a2 0x25b2099c56b0a02 0x15ac5cd863d07ba 0x42400489510a92))) (q (q (w 0x24020bdc42f0846 0x211469787211cda 0x25142b589371456 0x244a8854901e2) (w 0x67600581091cba 0xf6c609866302f5 0x6740058e5d0266 0x288c760400b8212)) (q (w 0x9740948bf90aae 0x19e42378a25132a 0x1402084c00910fa 0x4cc07881090016) (w 0x215406b400b8ad6 0x1b7a004c0090016 0x2e1c28089004a 0x24ec496894f1216))))) (q (q (q (q (w 0x426119883e81e3 0x1be2094c8951275 0xf4c37e41338cfe 0x18cc44c86b082f7) (w 0x67e412894e833b 0x5a60b581690639 0x249a0b5c641173d 0x419a045c9450116)) (q (w 0x38146ee41e585ea 0x1e243c9872105f2 0xee456c826d108a 0x383c1f541e9872a) (w 0x419a101c395057e 0x405a119cc81155a 0x314c06b425d869a 0x3bac089425d84ba))) (q (q (w 0x2df2089c0d10696 0x1402133c2b7075e 0x103213ac42b0ae6 0x17742b8427d8d86) (w 0xe5409e42958b32 0x74c3128da4827b 0x23cc6bb892a85cb 0xcde41a82e79232)) (q (w 0xcda1a8c82b07c9 0x40c41bc43379d1e 0xe0c6848ade874b 0x1e4c390833687bb) (w 0x32045e0883487f7 0x1e9450687a90f26 0x29e74780a68817 0x1036640884d0f12)))) (q (q (q (w 0x1e2448c8cd71255 0x3a3c20687a90816 0x24a47328938881b 0x13dc29b8232887b) (w 0x2112206c40d015a 0x29a1fdc83f07f6 0x24ba053c3371432 0x29c20583378aba)) (q (w 0x14dc27b8d81015a 0x140c06d83fb20ce 0x29e747840d0ab2 0x2a8c1dc88811099) (w 0x36dc6ce837887f7 0x113e1ca8890881b 0x11d6279843b12f5 0x24aa1eec2d107b9))) (q (q (w 0x126e49c88f31ab6 0x255a258c3b9125d 0x281477944b78c3a 0x61470544c39a36) (w 0x2c5a273c37d06ee 0x19846b044e982aa 0x23da27ac51b0b32 0x138a294c549150a)) (q (w 0x287c37985990cc2 0x14a416c87a7070a 0x130c54f9053138a 0x24ea271c5d5006a) (w 0x14a647b89531ab6 0x3a4c0ba8a391a29 0x223c45f8a0d0f32 0x2b3441c82d91982)))))) (q (q (q (q (q (w 0xe14515849b1ab6 0x240a0bac7930986 0x4d60ba8939026a 0x166463288a1006d) (w 0x3e6201bc5d50f66 0x1fca09ac529026a 0x138c01b8135107e 0x175454f8821006a)) (q (w 0x253421787b2826b 0x14344a48beb0c3a 0x143449641758baa 0x13d447e417582ea) (w 0x212c30a861d0eba 0x157473784d517d6 0x5d447988f711f2 0x405c61d85d5153e))) (q (q (w 0x4d62ea8a9f026a 0x5d609a80091875 0x13dc0648f6f1911 0x5d42ea88211c3a) (w 0x283473741758a6e 0x175450881748937 0x352a0bac5d50e36 0x23ca271c6e50986)) (q (w 0x1c8426c84e31a3a 0x1b942618845143e 0x198471d803689b3 0x1fcc30a87b30b32) (w 0xde0ba85d50db2 0x31b2271c5991cc1 0xdc41c84d9141a 0x3fac466857715e6)))) (q (q (q (w 0x133c35185d10316 0x262c21789ef1c3e 0x38ac1a585d5169e 0xcfc372813514c2) (w 0x155201bcd350692 0x15644c544d980a6 0x240a01bc03709eb 0x34d41a5803717de)) (q (w 0x162c2628b4e8a53 0x251c271896a8aaf 0x1f9450f8a2b15b6 0x14a45f7819b0aae) (w 0xdc69a8e2b02ea 0x36946ea403789ea 0x38f424985548a53 0x44e089867712ea))) (q (q (w 0x23aa2abc56d0a01 0x17c22b5c8d70012 0x3cda2b8c45b0ca2 0x170e4f78d2101d6) (w 0x5622e4cba10b9d 0xb845bc8cd102fe 0x33c0be417f8696 0x34d419f81348b9f)) (q (w 0x18ee1d58ff28c37 0x2eaa33ec38100a1 0x254a342c4ff0316 0x124c27b46898a92) (w 0x2b2c415468b89f2 0x15b42b488e51cd6 0x1b4a34fc5010a0a 0xd3463186a19536))))) (q (q (q (q (w 0x1aae1a48d348d47 0x32e2350c6a10da1 0x40dc1a28cbd0dea 0x3e0078fd48dc7) (w 0x1bce1dc82d10279 0x141a399c2d3144d 0x2a7c0bf80ed0886 0x123e653848e82ff)) (q (w 0x1d7e21785db1316 0x13cc27b84950d05 0x1f2e19f830a8f8f 0x253a3f4c07707c9) (w 0x3ec422248039f9a 0x209617a838305f2 0x25c21edc3db001d 0xa7c37648358df6))) (q (q (w 0x39d444d48558dd2 0x412a43ec02b005a 0x15cc00748819dda 0x3ac4f7488d8aea) (w 0x22660c68d2e912b 0x3b459d81811b55 0x20e2458c03b19b2 0x5842aa48c58eb2)) (q (w 0x13e446bc49311a3 0x25de26a8e8a91c3 0x50a4c8cbc11981 0xb6c16e871108ba) (w 0x26464c88c668287 0x33424c9c6691a41 0x340074995867a 0x26862b98575085e)))) (q (q (q (w 0x9656c802520e9 0x360a4e0c5d90421 0x19ac00749c38b32 0x17644e149cf8cda) (w 0x207c11a49dd840e 0x4960928532903f 0x13ca4f4c5fb0b95 0x25b224ac495092e)) (q (w 0x40b44664a058c82 0x27a2466cf4d0ba6 0x27a62cc848d1d7a 0x78a2ffc5ff1755) (w 0x30448104a09850a 0x141434285009423 0x93c1d08374942b 0x41ac4a2424f80ae))) (q (q (w 0x106c225437592e2 0x288e6ae8c2c9433 0x96c75a4a278a7a 0x31e0638c889463) (w 0x2e3a530c55301ad 0x19ec4464a858aba 0x3c042ba800e952f 0x3a54dca6b0dfa)) (q (w 0x2a6c556c3d707aa 0x143447c4a6b94d6 0x2ade1a68c529537 0xdf41bb818507c9) (w 0x14e629c895c958f 0xf8e03a807707c5 0x13e2566c3cf15fd 0xc1c3454ad38926))))))))) (q (q (q (q (q (q (q (q (w 0x29b46d94adf8742 0x6340074a6d946e 0x2bce37c86fb17da 0x3b3a539ca731545) (w 0x54409b85691eda 0x15cc2814aff8142 0x614472800f1617 0x2c5e1bb837d158e)) (q (w 0x2cb603a8b0b07c9 0xde459683e1001d 0x167c644809f0142 0x2b9412d830f0d8a) (w 0xf86171833f162e 0xdf40c28aff001d 0xc241858ae506ee 0x32221f0c2e307c2))) (q (q (w 0x20ac0508ac90d02 0x11cc6564aff85c6 0x28242cf832b00ae 0x1a04362850503c6) (w 0x11ca195c07705c6 0x12363068613091a 0x2bfc187832b0615 0xddc1e782b111ca)) (q (w 0xac617182591056 0xb8c15889af07c1 0xcae171837c8563 0xf8638684110e4d) (w 0x7ea208c0750fd1 0x1a423f4c58f0b2a 0x3a24fc647093e 0x1062332c6650cce)))) (q (q (q (w 0x6fe544882b037e 0x322220cc34b1e25 0xe422640c5818a 0x1a4684189408ccf) (w 0x34a2504c48f0a01 0x2f940074a898196 0x172a57fcd4f1a3e 0x2b743f245c98b92)) (q (w 0x2c5e30e891095bb 0x1ebc03285671011 0x1ebe25382450ef2 0x3d2c78e80eb069d) (w 0x1c1437886d30a0e 0x141e5df85db085e 0x10bc4c584c11429 0x2ddc48348098bb6))) (q (q (w 0x2ac6444a159232 0x164402289408157 0x15744a44b2d9a4e 0x2cee0d789089667) (w 0x1e525a6c45b1df9 0xd0c28085050316 0x5c00a8a81084e 0x14e629c89528f2b)) (q (w 0x2d3e33c867b001d 0x1b425afc5731d59 0x240a5b2c6cd1bee 0xb9441f49a5934a) (w 0x7a25b3c98f072a 0xab410b41e985a2 0x2dde1eb800e96eb 0x4ce37e8a690266))))) (q (q (q (q (w 0x322245cc4351171 0x314a534c59b0b3a 0x2412e4b7b8686 0x2df671680d684bb) (w 0x15b400a80751499 0x35c0048718949b 0x1c8418d82e696ff 0x94441f88450f26)) (q (w 0x130c74781eb1b1e 0x240268b7d1506 0x3c842b689ce809b 0x2dfc06b804d1316) (w 0x9464048a66809b 0x1360268ab701ad 0x3a173c2051e41 0x1c12526ca69149a))) (q (q (w 0x17441168453099e 0x2934128422d885a 0x1b3400482e7045a 0x2024116cc530bba) (w 0x10b663e898c85cf 0x19ac52644539252 0x8b417387050cda 0x8b62ee80090d9a)) (q (w 0x1742173c3b91251 0xe544f2466d939e 0x2465247df8fbe 0x107c34148098bce) (w 0x3bb427984f71eb6 0x157c26e8d6a8d07 0x1cc4384804713be 0x277e3d887b70ee2)))) (q (q (q (w 0x9424f2c3d319a1 0x13fc6014a4d820e 0xbb446644ff9e9a 0x63406c89cd05d6) (w 0xbae4bd843719b2 0x362176c89d09fd 0xbb40c682eb0d86 0xd1466c897b086e)) (q (w 0x176c2838a6685d7 0x9b41ca8c4e85db 0x39e0738f2884db 0x13fe2ed89ef04a2) (w 0x141e1ca82d11725 0x26c2136c1d304d9 0x1b945c0489d968a 0x250c02289250696))) (q (q (w 0x25644458942808b 0x287c022896f0012 0x139627f84e50f22 0x253c29b84750da5) (w 0x1ccc0e984d519f2 0x244ac84ff12c2 0x1144b784e5068a 0x38d223ac9131286)) (q (w 0x20dc0bf86e30412 0x11d449282e101da 0x1144b784e5068a 0xf4c5c0404589fe) (w 0x1141748345132a 0x4fc1fc899e82ff 0x25ba104c51d0a36 0x18b4104855d13ca)))))) (q (q (q (q (q (w 0x389c3ac8d590602 0xb5c3f787891b62 0x20fc41c86bf05aa 0x21fc29e8ad914fe) (w 0xe5417488e31166 0x245c0447583a6 0x258423a895909cb 0xd14022891309fe)) (q (w 0xc020bfc17f124a 0xb4413644759ba6 0x1b8e1a58b8084db 0x22cc43f826d124a) (w 0x25bc489893511c6 0x2c22399c17f1dc6 0x125c24581c51692 0xe041d08849061a))) (q (q (w 0xb8c6df80cf1c7a 0x6643bb48cd8696 0x29d41f683eb095a 0x2d043908d59168e) (w 0x1b7441f88450fde 0x3bfa3bbc58f03e6 0xc24060c0c115ca 0x11dc3bb83810616)) (q (w 0x156171800900aa 0x38c418584190181 0xb8c29e80550742 0x238c459887f0696) (w 0x11448984ff12c2 0x244ac817f126a 0x296473440558e66 0x24941ca8e130f22)))) (q (q (q (w 0x5fc49a81f300aa 0x15648984ff12c2 0x156440681430cbd 0x12b437f873b0e6a) (w 0x1d646068a750c7a 0x20fc41c8b410e72 0x1b9447188b310fe 0x163c1d5800912b2)) (q (w 0xe0483e83088183 0x253c26a80c100a2 0x24941a582e3119a 0x1140f983570a0e) (w 0xeac399800912b2 0x24d402a83b5076e 0x244c27f896102fe 0x1ccc00489590a7a))) (q (q (w 0x1563c088c8808b 0x3592022d0370089 0x14f454240c183e6 0x5fe067900a8287) (w 0x1b0c19a81bd1c69 0x35e46b88c88866b 0x11de561894a8833 0x23da399c8a114f9)) (q (w 0x22864a4893b143a 0x23fc74f8a1d12b1 0xeb450e48cd9286 0x2234823800e933f) (w 0x24bc084885c939b 0xb9c48c4109923e 0x23fe02288fe93cb 0x299e3748c7f1fcd))))) (q (q (q (q (w 0x67a07fc0b701fd 0x67e4a5893b1006 0x4da07bc01301ed 0x5409b40138026) (w 0x2360468c88802b 0x3222050c0a11911 0x2fc64440c38186 0x3ce0798c88817f)) (q (w 0x3222096c12d1911 0x3246444127824e 0x4de4bc8a628193 0x26524bcc6731679) (w 0xba4566499585c2 0x186e355861a94d3 0xbc2127c2ef049d 0x165c2b842f1825a))) (q (q (w 0x29f60c38ac48ae3 0x25c209ac6ab0269 0x298c82646ab9f6e 0x2b0e2c78ff4950b) (w 0x102a24fc58f093d 0x6c104440b8626 0x2b160c58f388413 0x2b362cd859d013d)) (q (w 0x16ac2d481cd07c1 0xd044584b3d8e1e 0x19341dd86ea9163 0x2df661e90569693) (w 0x28ec5bfc03d0ebd 0x2ca40cb8f06971f 0x210442288150e42 0x21ac44f88f51e06)))) (q (q (q (w 0x2449e892b057e 0x44c2248974972b 0x2b0c0e88649172a 0x417c4a38e7f14da) (w 0x28ec484892b03e6 0x2e66369891b1286 0x16cc5b38f6d1235 0x2e6e31f89410436)) (q (w 0x410a5cec9430e0e 0x25125d0c9431cfe 0x28dc36481c51606 0x204c1c087ef1496) (w 0x246c73f8e011816 0x86c15f8b9d1742 0x2cf44c24b9d9286 0x3a3c1db8c3f093e))) (q (q (w 0x31846cb8a831256 0x21ac467889f11ea 0x40dc314839505ea 0x1e245a088150e42) (w 0x210442289090fde 0x263c5b38ebf107e 0x24fc4a18e7f072a 0xd3400486a09743)) (q (w 0x2b0c19f892a974f 0x18fc30b890918e2 0xd2c7cc4bab9282 0x246c5fa8ba0975f) (w 0x2ebe49d8baf1763 0x7cc57189f514e9 0xafc32486471256 0x28ec4848e731736))))))) (q (q (q (q (q (q (w 0x104c5a088150e42 0x272441f8841108a 0x1c044a18e7f16d6 0x227c5d78bb10da2) (w 0x150c49f858f119e 0x27d606b893d1276 0x24ac1a28d911f3d 0x250a5cdc9f5127e)) (q (w 0x246c82f8a9f0bc2 0x157481b8a731212 0x135449f858f1736 0x27d44a3893b127a) (w 0x1624facfb901ae 0x10e406386b30586 0xcc2f084f309ee 0x199472890330c2a))) (q (q (w 0x3cc281856d15f6 0x35c44848fa1150a 0xce4fa8f6d1236 0x378c3328afb1925) (w 0x2d8c5308eed191e 0x3e84019859f08e2 0x15645e4403393ea 0x14dc36c861f107e)) (q (w 0x3092539c61d0b1e 0x283421185010ab2 0x103c2d48a9d0fd6 0x3ecc30e8a7309e6) (w 0x251c2c780331282 0x3e8432289f5127e 0x29e72c80a68067 0x32023f5c947174e)))) (q (q (q (w 0x1e5c42783211782 0x3202539c7fd0ff6 0x156406d8b9b9f82 0x29d421185010a0a) (w 0x24240f984c314e6 0x24fc019892b0fd6 0xce4fa8fa1128e 0x7cc4a384c31735)) (q (w 0x32023f5c93f1256 0x108c53a87fb109e 0x251c3f580db0a0a 0x157449f892b03e6) (w 0x1fae019893d128e 0x2422053c4d1014d 0x251c4fa80a70fd6 0x82418047eb9f42))) (q (q (w 0xb543c48e270eb2 0x20e431686bf05ae 0x419c7288a7f107e 0x227c48d8fd920ca) (w 0x82610d853d119e 0x824539c33f1701 0x8264a3855d0f9a 0x2424350c3430d41)) (q (w 0xcc49e87eb0412 0xa3c5ca4033927e 0x39fc536884103a2 0x82649581f31e06) (w 0x242407c8009127a 0x1b445d58aff1286 0x1fae4a1893f0066 0x3e43f58b9d0411))))) (q (q (q (q (w 0x24240198009127a 0x2e62104c943127e 0x2e745d08e890696 0x23d449f890913ea) (w 0x2e8448d47eb8412 0x82447a87eb1542 0x246a104c03317ea 0x1fae1048ba11476)) (q (w 0x1c0458f8c6316c9 0x2a0c10480330fd6 0x4dc14a40338412 0x8262ed8250826f) (w 0x138482942518b32 0x1a3438c8032852b 0x2429e893c8fd7 0x10042ff47eb8fd6))) (q (q (w 0x22066b488810a5a 0x41b44fac40309e5 0x14c4fa888094db 0x17543628a6314da) (w 0x1fbc4d484f29103 0x18747ec898d107e 0x16342cc822d1282 0xcc0ba891b0a6e)) (q (w 0x14f449e82951276 0x180a4d4c7eb1286 0x2cb44da8fd90c3a 0x180e4a09065128e) (w 0x14dc29e88811279 0x250c14a893b1352 0x1bca440c0330fd6 0x233c44f84f7015a)))) (q (q (q (w 0x5d448d853710d6 0x251c14a893b0066 0x250c29e893d0012 0x5d6440892b0fd6) (w 0xca14acc650191 0x1a343af47eb907a 0xdc4a148818066 0x1fac71580331102)) (q (w 0x5d4283892a8fd7 0x2adc48487eb1236 0x220601982eb0066 0x250430e804b0dc1) (w 0x41944a185d51386 0x246c0ba803316ce 0x5d40f2404b8fd6 0x21144a0c7eb1236))) (q (q (w 0x146c5a68ad09353 0xaec630855d077a 0x1c0421f8947056e 0x16cc43588cf113e) (w 0x220447a81750066 0x1afc5df87591286 0x41941ce883905f2 0x1e343908db31282)) (q (w 0x12c0f589a90ede 0x242448d88f50066 0x12e3f58fd91102 0x106c30185990831) (w 0xc0405684f9081e 0x246c019878d20ca 0x24f400487eb1fb2 0x20f2025c9a90096)))))) (q (q (q (q (q (w 0xcc02582b7869e 0x321a025c8810fd6 0x2fd44a18c9f09ea 0x130c1db8c3f03aa) (w 0x2a0c4958e8f036a 0x1c8421f8c610522 0x210c42287890fce 0x21ac44f81e5107e)) (q (w 0x220447a81750066 0x1fac832804b1236 0x12c286893a8097 0x175472a892a836b) (w 0x2adc48441e58066 0x23d40f281750a0e 0x246a0dac033036a 0x6d601981b5006e))) (q (q (w 0x24241a68c530065 0x7960da894316ce 0x7960f28a9f1235 0x39fc07f8b8f1235) (w 0x12c49d81750066 0x176c0f288f5036a 0xbac7cc40ff8066 0x24ec01980ff1256)) (q (w 0x3f3c4a240338096 0xbdc36d404b8066 0x295450f879b146e 0x159c52140ff8b1e) (w 0x79616883ca82eb 0xaee54386590631 0x5204ac095070d 0x4a17bd0550306)))) (q (q (q (w 0x23f20c1c2f70306 0x18744a642f78c3a 0x187431782208633 0x3ac07385fe870f) (w 0x3ca073c5050a02 0xca1cec9cf1172 0x29c63e4419835e 0x10fe6348bf51506)) (q (w 0xc6405b903705ed 0xb4c1ab8dfb087e 0x12dc05bc53d0716 0x3c2c053443f8012) (w 0x2dc25b804d0acf 0xd5c2f1843f18fa 0x18744af40b798d2 0xbd400481ae887f))) (q (q (w 0x14f45c94603816e 0xe2c1698603096e 0xe7205bc0b7162e 0x10bc58d89ef01ea) (w 0x180e634839d8bae 0x1e362ec82070ba1 0x3cc197859b0ba5 0x32c417b432f963a)) (q (w 0x31a44e78c690a1e 0x220662487f48fd7 0x1fac287889505ed 0x180c4cf8c9c8fd7) (w 0x4cc25a8af29277 0x24ec17b41338e02 0x6d405b87f51562 0x1c0425b86af0266))))) (q (q (q (q (w 0x23742ea86150012 0x1fd205bcc690fd6 0x126c41c41b5806e 0x3dfc7b381ba8937) (w 0x12dc2ac88b90a02 0x381c0198e6f0dda 0x2c5c1a587f5035e 0x32742ea8ab70da6)) (q (w 0x2dc63e8603137a 0x1abe3f588dd18d2 0x1b4c1168037069d 0x23742ea86030d5e) (w 0x6d2357cc690fd6 0x39bc4258a1f15b2 0x31f435784b70a7a 0x180c64e8c69016e))) (q (q (w 0x237205bc7eb11ba 0x6d663487eb006e 0x3ec58b8ab705ed 0x6d43fa83951c0e) (w 0x1fac46e83b90dd6 0x2dc3348c7d0c7a 0x2de3018c9d18d2 0x151c62341b5887e)) (q (w 0x109c20d8d94887f 0xb2c5af89cc8c07 0x392c36e46af8e02 0x26f469d86dc8fd7) (w 0x109c50c493b993a 0x26a628583189283 0x26d61cc854d170d 0x2145608e4d070d)))) (q (q (q (w 0x2f544148a1f0c5a 0x6d43648827141a 0x173e1a385ce9433 0x1e864468eb30f41) (w 0x8e40fe909b1d5d 0x7f616280730076 0x20ac24981550aa9 0xb8c3d08e3d12ea)) (q (w 0x2e1c3f987f50702 0x2425b853d15b2 0x20a450f8a1918fa 0xad435a42398d92) (w 0x8e44d446b587e6 0x17402f83868473 0xbda3f9c62d00b6 0x220211cc50f0472))) (q (q (w 0x2b0404283870e36 0x287c50688550afa 0x2dc31687e50fc6 0x31a411c88dd0bc2) (w 0x2d045914387836a 0xb0c21c883f0d66 0x14dc00784f915b2 0x360421180f50ff2)) (q (w 0x14042818eb31db2 0xb0e02985e10e36 0x92c1bf83f51ad9 0x1a0c1618afb079e) (w 0xb0e17485e10e36 0x237c2668ac1132d 0x19646438a0d115e 0xe1c41c864f0cb6)))))))) (q (q (q (q (q (q (w 0x14f42ae8ad916a2 0x6bc01982c3096e 0x18b434686151506 0x1b9407c80b717c6) (w 0x1c6c3fa8395036a 0x31a411c88dd0bc2 0xb0c28683188587 0x24ec2bc857c8587)) (q (w 0x2dc1ca82d101f6 0x3ee1618c9d137a 0x1b5c2bc897307d9 0x22bc46f87768633) (w 0x6d455c862d161e 0x21442b18752870f 0x19643d68221099a 0x1a3445789c70cb6))) (q (q (w 0x1f3c0da80b718d2 0x2ae431687f30e4e 0xc844fd8a50816f 0x279c42687931682) (w 0xe1c1398399016e 0x28ec58b81f30632 0x26f40cd80fb0fea 0x23740da82c3193a)) (q (w 0x2fd463e40b78472 0x31a411c88dd016e 0x23745fa8c68816f 0x395464e40fb8472) (w 0x178454f42c38bc2 0x2dc17b8c690633 0x2c5a1c3c23911ba 0xe1c3fa826d206e)))) (q (q (q (w 0x237c4578ab90772 0x31f405b82f70c3a 0xb0c11c88dd01f6 0x8e446e80b705ee) (w 0x394443640b798d2 0x3e41a689070696 0x3ee05b8cb71b22 0x2cf41fc83890061)) (q (w 0x1dfc14887710e12 0x318446483f30efa 0x1c842d48d97039a 0x1fbc3c48da5100a) (w 0x263441f8841108a 0xe542c8819b0c42 0x2dc10d83491232 0x219c46589330d1a))) (q (q (w 0x364407d88f31136 0x1b642078da08063 0xa4652a8a1f0b52 0x24c45fa89390b06) (w 0x3644018834f006e 0x24cc2c880fb016e 0x2c0431d89e68063 0xb8434e87f71096)) (q (w 0xbde2cd80f28587 0x1c721c3c5991359 0x26c21fac95f08ee 0x34ec4c644398f26) (w 0x245a23bc2d10772 0x5440c1458396ce 0x1a7656484208c77 0x22d436bc2911095))))) (q (q (q (q (w 0x2ef43fc88ac8ea7 0x160e2c1896e8fc7 0x23fa3f9cb671221 0xf5444647f58a1a) (w 0x1f2a440c6f90df6 0x82c7b347cb85c2 0x11a431885510a66 0x295a45acfed078a)) (q (w 0x2a3a2b2c64b0aca 0x2564466853d0686 0x103246fc2f5008a 0x1984306493b9aaa) (w 0x2bec3c3800e92e7 0x16640088661157a 0x287c78147878bba 0x3cf425c8612932f))) (q (q (w 0xcd412d84bf157e 0xba40768cd11c6a 0x3c7e1899a866b 0x3d9c53485331b92) (w 0x26a64d68d711ff2 0x21dc498909504d9 0x3fe246dc8ab11b6 0x22d41e283ab1436)) (q (w 0xba456489a8937b 0xb0e19f82c29353 0xafc4d38bfb11f5 0xcfc581830d0702) (w 0x1c842f3890f05c2 0x244aa8f03108a 0xe646d749fb8bb6 0x2ca45718c9f0332)))) (q (q (q (w 0x243c4558877057e 0x7140e889fb1262 0x1c842558bb91c22 0x210442287ef102a) (w 0x244aa8f03107e 0x18fc3218965121e 0x31a42ed87db0bce 0x89c262866683a3)) (q (w 0x16ec2118b29057e 0x2724207893303e6 0x2d043b58c8317c6 0x3c0c41f8841102a) (w 0x179c488800912ae 0x23f2333c5db12be 0x244415f89a717f6 0x3f6c58183810bce))) (q (q (w 0x7144918667067e 0x1fbc39085ab16ba 0x255c781883f108a 0x25ac4af89110012) (w 0x2f8c3ed85e703a2 0x4020e8cc690bb6 0xfb410f83ab1ca6 0xc240568381134e)) (q (w 0xcfc5dc81c51fb6 0x1fbc3a5872105c2 0x66c41f8845124a 0x23fc63486d91ca2) (w 0x14f42f3891312ce 0x1f6c4b7800912b2 0x162a333c1d10bb6 0x1efc262873b0abe)))))) (q (q (q (q (q (w 0x108c1fb8425089a 0x1f9c2d48a75081e 0x20fc42187ef1682 0x238c45986d90336) (w 0x24d40f9853d11fe 0x194400489590cce 0x244c4b0803d0ca6 0x744022896712de)) (q (w 0x179c3ed8be318d2 0xcfc49241d18bb6 0x368c4b2465191be 0x1efe401894a8ccf) (w 0x1f6e38281d10d99 0x167406448df8dca 0x74436949fb8b36 0x1d6c2f686de9433))) (q (q (w 0xe1473687a7143e 0x17b649a82d91d3e 0x1d7c41f843912c1 0x38ac63489130db2) (w 0x14f449a86d30692 0x25bc004895903a2 0x47c290443991be 0x1cae3958b4d0eaa)) (q (w 0x288c22c87270931 0x20e43ac872b0abe 0x14f436c88430fce 0x156c22d8a228e57) (w 0xe5c1cc82930e56 0x211439083ed07e2 0x31a40cd853d0db2 0x22cc21c86bf05ba)))) (q (q (q (w 0x24d42f688e310fe 0x244ac89670a7a 0x10e647f88df12de 0x1d7c395ca490b45) (w 0x250471586c515be 0x143426286d3129e 0x2b7417188ff190e 0xeac37f85590ae6)) (q (w 0x17b44a189bb0872 0x244ac853d11fe 0x237c4b7863d12ce 0x10e60e8871b03a2) (w 0x3f42518da70ef9 0x156410d8c871192 0x1c8437f834f15d2 0xeac36987930fce))) (q (q (w 0x1fac41f8843108a 0xe540cd8ad914fe 0x22cc49a82d10c0a 0x14f447f804511c6) (w 0x18f4492800912b2 0x74446f896f0872 0x11542078f9681fb 0x15642c68c87098a)) (q (w 0x19447868f19135a 0x210c3f787e70da6 0x249407e8ad9107e 0x244ac853d0872) (w 0x74431e88ff12de 0x15642c540fd91be 0xfcc1d5868f0dfe 0x18f41ca819b1e92))))) (q (q (q (w 0x128e4d0898a8873 0x21143f387210871 0x3f438e84399086 0x262c4d08b7e8bdb) (w 0x3e431e85ed1c22 0x248c21c8ad88bdb 0x14f407e85ed0873 0x181645c90348bdb)) (q (w 0x35ca38ec88d0a01 0x17a45248e111c2a 0x241c0839506f2 0x220437a86c31376) (w 0x17a62b9888d0c7a 0x250e56c8c271905 0x320c29e863f12a9 0xd2421c88fc92cf))) (q (q (w 0x2b7c3954a1b93da 0x10e4204850d0f7e 0x26ec01e88fd091e 0x259c3698a1b0ae6) (w 0x74407e863d0012 0x38442838932891f 0x24440e88a9f01b2 0x259c4dd8a1b091e)) (q (w 0x1b0c07e80090c7a 0x3660e886d30ae6 0x259c1fa85e90dbd 0x18fc46f86670012) (w 0x1fac0fd0c32 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,15089733908562725355524),(3,17114652855),(4,2089179),(5,4169450599999609430057),(6,1071983718196175017),(7,13825851550),(8,1121525515335098537),(9,981874339568910491),(10,981891931754954907),(12,1715933584395001897),(16,210470662604424519479910858758),(17,1878054926387961875),(18,508957338984849433),(19,175926021562405),(24,9187564044874709123126),(25,16711630906),(26,136903896236219),(27,136905372786869),(30,11275534473),(34,136905305038960),(35,15089778950057228369924),(36,71637525696214962529476771),(37,14228602938),(38,1121524964774281385),(39,11807303349947760787501),(40,208913316880444),(42,119695462562491608976392224),(44,13691617436),(49,831987588894501762414976270376),(50,14942214005766452543494),(51,1396185707164639270),(52,1053944579600760895),(53,208914457518133),(54,855784546662342809),(55,66527702081604),(56,72846562137745039782396073),(60,21542830140),(61,7859128224800700661913),(66,210015244574799),(67,4685896366076239192089),(68,1441214007125401641),(69,9150422829054728962068),(70,13020446739),(74,10182981076688318988309),(75,162739801882641),(78,127242468005662085500534803),(79,106663500767381),(80,106663500800149),(81,572017632728244265),(82,1612350795918270511),(83,75264524561023181555835007),(84,954862087989067925),(85,7158138430403755819156),(91,1917037),(93,10182836931263069331474),(94,10182981046451145187346),(95,873787398689071253),(96,10920936392637800587272),(97,959373384130699413),(98,873797844385112213),(99,959373384130732181),(100,959373385405841557),(105,1657386792662163501),(106,116558635663509),(107,136904634491092),(108,42374193279917452218699114300209750122),(112,1252017190694215698),(113,152835740360727),(114,69823841733316148160954516),(115,127558852591769),(116,819750801170038951),(119,129758010237125),(120,594275298788430650216198930516),(121,106664910143639),(123,819744752983539863),(125,1121528814071128118),(126,1121528264314978415),(127,15385093523612199698485),(129,1148518522038804630),(131,9187523510829735116968),(132,65893172594547433027616804),(136,8781713157804248031390),(137,1121513417351569544),(146,990912328102043805),(147,873801142919995547),(148,8855392020768249675860),(150,873801142920011931),(151,93699573259375107755196438),(153,77078208564479684828078267),(154,76775977109572177968414901),(155,1121525515335164073),(158,314455510284270679367356563460),(161,69826371223643),(162,175926021586973),(163,792373507637423628017304141853),(166,130869614444426742494085140),(171,14295507102),(172,828761849185181854),(173,70730351788226114873680031),(175,96722920961181204741783612),(177,66497967581803813602001044),(179,231454781792292),(180,1396146124410331167),(181,1630372891680661578),(183,1148521271623344298),(185,569516497928940579173858312344),(186,210015244476447),(188,124825059142337090847719446),(189,1153061707239088311),(190,828748103612006536),(191,959367338091905177),(193,119857237680279),(203,175925081907225),(206,77380144857965714686623917),(207,72544183289048721563910228),(209,572019282264178729),(213,1342104577746755623),(215,139650057699387),(216,126034132481866612198375459),(218,15704367206),(221,1053964373293850778),(223,8080547705979137286298),(227,20871610427),(231,8892389092256921264297),(232,1121528264315969647),(235,1541591888941272553707278082113540),(236,71335294173751263377039523),(240,1612347497383510054),(241,94569275629730),(242,14094708658021262073887),(243,103915929772194),(244,314464577301718287724759269380),(246,1396185707164540963),(247,209463877877798),(248,1612358492499599401),(252,10846928735012546469922),(253,10847144907794660253730),(254,8892204443022528946329),(256,8781695141208057520291),(257,508957339588927529),(260,16711999714),(261,1062978719441445059),(262,631420149132809441467375648930),(264,819750800968704162),(265,1035923583082487970),(266,1035927981128999074),(267,1035927981531660455),(268,574473698252265855907775398024),(272,579387977797812130688010534940),(276,162730472669201),(278,1121524965579645097),(279,855785096552456355),(281,6863008549516704727132),(283,4685914399168258334775),(284,15704465517),(285,8892402629447102455981),(291,56630553452585),(294,279798931877053097437967728644),(295,7010605020657361379482),(296,16712032487),(299,14094366414690983952478),(302,1121516717966958718),(306,279807698286521398665425240068),(307,1441184319506030617),(310,314455510358071178005948973060),(314,2089167),(315,7527113854721228750996),(316,8781708649255677673628),(317,50581226299412),(318,909835989534924979),(320,77380144857964063808143528),(321,1711467926039265334),(324,8892393622247377756318),(327,1914091971288031279),(328,229262469464162),(330,1058463023441027221),(332,1062978719843958959),(333,1720571878760570927),(337,1044962122311000235),(344,75264303087504856045650072),(347,9187518980288918388888),(349,14094924830806597451855),(352,11216124826914795126824),(353,9187302806953491521639),(356,97318457409704),(357,1148554810351902895),(358,9372067518257047085182),(370,1896077569556914217),(371,1144013265626914868),(373,136904701304985),(374,9187559539626686709928),(376,8633950029289935356063),(377,508967237945360454),(379,1040456320774586519),(382,115460902113240587350884446),(383,139652204839033),(385,1657386792662163497),(392,9371999958215322099796),(396,136905372377241),(401,11437553315291882373142),(405,846779546430947482),(407,8781690619464139595927),(408,1878123105101922411),(410,71032878246907668078067865),(411,981884782848499766),(424,628931273101677823104461815962),(428,115758816687716191296962619),(432,52177918696914427649436388845980712978),(435,14094393464879741657182),(437,175926021562409),(441,71335294344902343807885467),(442,9372062984414675451996),(451,129208119943351),(452,1387141124380139545),(462,16175128759),(463,175926021685277),(464,112162871140533),(465,12685099188),(466,873802793932513434),(479,118477608298068373619736582),(480,66527836299302),(482,8892389109849510027427),(483,210015244214303),(484,1720444884227645487),(485,14094708658021262049311),(486,122106156644342787438133278),(493,1148531167496429742),(494,265742618141655060),(495,8670969634170376511647),(496,7971157823259966379557825250639876),(497,139651869827258),(506,63143380714056762732821099617090134123),(509,572008833413980182),(517,1445757743490588722),(518,7010605020107941036181),(520,139651869827254),(523,1459212463857246274),(524,1144051207033487528),(528,873797844385079445),(530,179225630400578),(534,1711507512082022453),(537,136904701288601),(540,631420148837328230328614748185),(542,11364338363778074656788),(543,208913316618269),(546,954862088324022309),(551,59377185079316),(553,1711507512082464894),(561,8671010170415783207082),(565,8744752085973725454484),(570,3434430468044277622330140341959922854433701892),(571,69826236571701),(576,195719647174733),(578,129661279064764051601571908),(582,71939757254718455763452074),(586,15906545869),(588,65139311478968345111514132867220373510),(589,209465488662583),(591,13578415989046484197455),(592,1657386792527847503),(593,140203706343593),(594,1148554810352263390),(597,195720250826793),(600,981884782848458815),(601,127557241962632),(603,128657491075162),(607,927846539149631651),(609,139650460467263),(614,1513271052884099148),(616,136905372278937),(617,131955422773452),(619,108309479440476),(620,121510666272941),(623,1801489334609272867),(625,129208119943349),(626,16711901368),(627,76775607935975732257636522),(628,66800088351750974822719645),(629,8523751527),(630,16108069021),(634,1892447),(639,16711999641),(643,50581226299433),(644,140203236507831),(660,59377654865956),(664,918837140468826260),(668,1144034166347645021),(679,14648327139822066483238),(683,14698463391),(690,572023680713580623),(691,75264524646606418151284863),(693,8456454161),(695,1148554810352263352),(696,13355929156956256428111),(702,14094366441082954178654),(705,1144046258022760501),(707,94569275646117),(735,1148544913539260591),(736,614073272288864169763793993876),(737,132506655146137),(740,70126220951332925597876386),(742,70729171052474814881349786),(743,7859128219852025831560),(758,631424684523306047521564614681),(759,115465402853033813605998624),(767,8560329705974935371934),(769,1044952224625926297),(770,1071984270166999227),(771,999899734268461207),(781,9372067518258322505909),(783,572017632996999260),(784,7181082669),(787,202317723713613),(788,1603343596663513133),(789,202317723713581),(794,1080992569067528389),(795,71939757254703061325463722),(796,25502244955),(797,119857170538645),(802,136905372393641),(808,75264487690053032475025520),(818,132507192090782),(819,9371999958209550753903),(822,8892375605648435757214),(827,1121516718034165913),(830,208919893598293),(832,15772115107),(833,128657559036076),(834,8560329705974935437463),(835,5152311451789907329214400867582106),(836,139652204839005),(837,14295867540),(840,579425458483194352749031276604),(844,202317723713553),(846,8670784964043451080853),(847,8080565720377646825624),(848,139654688333993),(849,139654688219289),(853,9372063003112614830206),(854,76773652554071873906786407),(855,140204444623035),(858,792359005287501342198269968416),(860,13135135721761327120452),(864,235302065684530),(874,140754199945385),(875,210570771791970),(881,139654688317593),(887,1720444883556876335),(889,38385424153314360788303876),(891,1053963273782337690),(900,14351864145614343290884),(901,8121098332),(902,14499438098204019703812),(903,1769969080590188548),(904,14647012050793696116740),(905,3434429106416349445111423792840035259767635972),(906,14942159955973048942596),(907,14794631044877875544068),(908,139654688800999),(909,136904768413877),(910,17114382510),(911,2433145),(912,3547457),(913,572007733902352406),(914,14315015698961427202052),(915,14499483139698522718212),(916,14610163604140780027908),(918,14942204997467551956996),(919,8781695141208057634991),(920,14351918195407746891782),(921,1058470169394167970),(922,14610172612439680614406),(923,233103042428978),(924,231453774987314),(925,15089787958356128956422),(926,3514715),(928,3219733),(929,3252501),(932,3252503),(933,3449113),(934,3514649),(935,3186971),(936,3219739),(937,594281949503891598211560521783),(939,13758865588),(940,3383643),(941,3416379),(942,3416411),(943,136905305677960),(944,6369414459848786694579663816376346),(945,25501802541),(946,3252519),(949,3449129),(950,1148550411634622630),(951,3547433),(952,3186987),(953,3219755),(955,17115676615599954352754356950816309252),(957,8670969634170040967327),(963,75264524660127114920157353),(964,3449141),(966,8892402627246200119465),(967,2547833),(969,3449143),(970,136902285271192),(971,3547447),(972,3383611),(973,229254751731762),(974,999915671146381336),(975,3219787),(976,17114185881),(977,1121528813870047413),(982,63473212857891014441741667149121896452),(983,172879228499638258845803380607088704225286),(985,1085496718383702214),(986,3252549),(988,2679109),(990,842270998262923327),(991,8855491124151454654548),(992,3187019),(993,59377789141040),(995,1067474072261460123),(997,1121499673590669460),(998,6912581673),(1001,67405768890801585246396594),(1002,77380661380294631497326750),(1003,3449173),(1005,1144051210657808495),(1006,93700901641122298884218921),(1007,628946083992472056264049541173),(1008,11364230279586041364582),(1009,891811692736086165),(1011,3514721),(1012,1324112719359836199),(1013,50581696118816),(1014,66527702040612),(1015,3449189),(1016,3481957),(1017,1053934679365599285),(1018,136905304703061),(1020,810737553594581141),(1021,3481959),(1023,37726237701609613682603340368872850858710633857028),(1024,3416427),(1025,8855491114249071943764),(1026,3481963),(1027,3187055),(1028,136905305579689),(1031,62129789435952),(1034,3481969),(1035,1148554810351870127),(1037,227055728476210),(1038,837769596450103320),(1039,70124339158242581575680136),(1040,8892375605648234561704),(1041,102264782921786),(1042,93095110286502003544072242),(1045,846779546229661850),(1046,4169428064409286533161),(1050,9445849989301513732216),(1051,100617462005913),(1053,1148520721666203814),(1054,16711999672),(1059,1121500773102297254),(1060,6789217068525479542932),(1066,210015244501039),(1067,8781713157805590405283),(1068,130306423758996),(1070,208914457788469),(1072,169328750534697),(1074,1035932928931324066),(1076,1711499812279844956),(1078,9187311813598091051032),(1080,999907981746692263),(1082,38387453542908282603651134),(1084,210015244001311),(1086,170436516552711),(1088,140754603065531),(1090,8892389112050680881339),(1092,1153061708312830135),(1093,25502113851),(1094,17114587310),(1096,486421748662026260),(1098,15503450265),(1100,12819095705),(1102,14130669865311687557161),(1104,8043735281523149668414),(1106,14295793821),(1108,119861063286980),(1110,108864671596693),(1112,12282306713),(1114,72846451587901480400019637),(1116,130857454854339),(1118,959381083128357000),(1120,169328482099236),(1122,3121499),(1124,96725281694003295951323168),(1126,8855419042366147985520),(1128,121510666272957),(1130,140754603040999),(1131,121510666215613),(1132,8781695141208057561246),(1133,8486321998864409075753),(1134,136355146301549),(1135,1121528264315101295),(1136,995415378712043668),(1138,100065961246871),(1140,11364311334479701958709),(1142,102266125508775),(1151,136905304703000),(1181,7010605020107941019797),(1184,127557644714179),(1185,1711496515891896373),(1203,8634112174264717008989),(1209,8892393622248183578794),(1210,117111143178393),(1211,3984938123268387938354),(1212,1148547663124029642),(1213,13289054361),(1214,1612398074918617126),(1215,1071986469458452675),(1216,3121509),(1217,1071983720075411625),(1218,14462598659850004201478),(1219,1582191371073917402547305542893572),(1220,2089281327771555914135819929124868),(1221,1892574),(1222,25502253109),(1223,25502294069),(1224,1720545490481143863),(1225,140203907670242),(1226,104465887043737),(1227,27985322075),(1228,3383607),(1229,71032767728592055201939643),(1230,1071985919434211494),(1231,50031738937369),(1232,1148548762367156393),(1233,1062978719374139562),(1234,1144046262183723032),(1235,175925887369241),(1236,1058466873409495223),(1237,8781708649255677542556),(1238,15168135351),(1239,15772475570),(1240,11437445230550093021225),(1241,8634112146777865838632),(1242,991261),(1243,8154316667325106069658),(1244,8670965130571285889173),(1245,140203705983135),(1246,7748477226726383111397676519170175),(1247,33249408106538926319484966),(1248,72846377854951337586122914),(1249,1085496718383702182),(1250,116560447119414),(1251,70730646706404276883505207),(1252,62128984391748),(1253,1148554810352320734),(1254,1153061706165346478),(1255,132507192058014),(1256,60480320782389),(1257,199018987479114),(1258,1085496718316355754),(1259,1121523314097201315),(1260,1630365194897940522),(1261,1071985917487964323),(1262,1085496718316200105),(1263,258937625823242484991772593896565196514078413247528964),(1264,8670987649669941141674),(1265,195720318345252),(1266,1144014372990345268),(1267,1720444883825385534),(1268,8744815164409612288203),(1269,169328750534692),(1270,136904768299161),(1271,1892502),(1272,1121496924677259414),(1273,116554340130821),(1274,120960574906563),(1275,127008760996006),(1276,197370860912702),(1277,1040456322788008085),(1278,1715923141249335328),(1279,508967238280904784),(1280,3088681),(1281,195719982514212),(1282,9150665994297548857451),(1283,25502113852),(1284,131956966211720),(1285,3088753),(1286,3383679),(1287,3615868116210773565476),(1288,16644735128),(1289,1058467972921188506),(1290,93094003535909572659560498),(1291,210015244476478),(1292,1121528264315568239),(1294,50031940296729),(1295,3416445),(1296,1153061708514517182),(1297,3984920108869878431818),(1298,129207314800794),(1299,486440442910097482),(1300,3481897),(1301,25502122043),(1302,1121500773102297238),(1303,4464607518428148195369),(1304,1058449279075770522),(1305,1058450378587398298),(1306,13355951675504417628234),(1307,195720653889572),(1308,210015244378174),(1309,16711590057),(1310,3448953),(1311,3088705),(1312,66527366266918),(1314,3137657),(1315,69827109437495),(1317,3449209),(1318,1121523866067959976),(1319,14765695181),(1321,202867479502933),(1322,3416421),(1323,69827109437534),(1324,3416373),(1325,210015244394575),(1326,2629941),(1327,140754199961781),(1328,1121522765885300893),(1329,13020618931),(1330,178126521458757),(1331,14094393462680986837086),(1332,1058448729051619482),(1333,140754603008187),(1335,1148521271623344282),(1336,8892402627248079167657),(1337,139654688334005),(1338,196819494158374),(1339,196819964190790),(1340,111230030652441563944026164),(1341,3121461),(1342,9408920470160737034395),(1343,414364154624098340),(1344,16711614633),(1345,16711606441),(1346,129205905408183),(1348,8154289642427397644424),(1349,25502294108),(1350,23892639749),(1351,8855274923878597394524),(1352,71939794188723605458084010),(1353,13355938164705535516714),(1354,6577365069),(1355,140203773485279),(1356,25502294075),(1357,119856968712277),(1358,495455339551440964),(1359,136904768397465),(1360,140754199945369),(1361,210015244501047),(1362,25502113845),(1363,1148547113099509926),(1364,1148554810352296158),(1365,195729781760005),(1366,140201558532283),(1367,572017633064091710),(1369,3407993),(1370,136351522422845),(1371,136904701190297),(1373,945879890288464348213743673399),(1374,1085495069049110735),(1376,25636626463),(1377,4169459615997909983273),(1378,1076489519061786775),(1379,76773726363573865208463530),(1380,15772180658),(1381,819753549076562071),(1382,127008827957397),(1383,104575551794423932041486355),(1385,121510330736788),(1386,108205871442513919176663110),(1387,11363577188362316300313),(1388,25502122037),(1389,25502244956),(1391,959370637029613749),(1392,116560447348790),(1393,175925551824927),(1394,11476992165),(1395,1396149973036736534),(1396,175924880646176),(1397,9150639029328660070468),(1398,842274297670394025),(1399,3113037),(1400,25502244924),(1401,9445881516151394648251),(1402,108208232837426736717086790),(1403,120960574455877),(1404,117107921231941),(1405,14967070894),(1406,1396148323769294870),(1408,1612358492768493606),(1409,1121499673590669476),(1410,179225630400581),(1411,1121499123834806441),(1412,8855491124143401173028),(1413,17114456214),(1414,210563725279268),(1415,4685954936511364825120),(1416,1053968769662468258),(1417,210015244476475),(1418,71939757254720105903128732),(1420,195728505659460),(1421,1044962120432017571),(1424,1720444884228071518),(1426,1657386792662171689),(1427,11946778787),(1428,1657386792527724585),(1429,1333127614860410888),(1431,1148518522240155807),(1432,175934678728729),(1433,981901275522916436),(1434,1860040527677153333),(1435,1612349146650828835),(1436,70125040229095723492491428),(1437,1144016572014460968),(1438,65305546098163960627262069445190795268),(1439,11216124833512066236456),(1440,3449191),(1441,1144046262184214612),(1442,3137847),(1443,13208364209366475661353),(1444,210015244656687),(1445,572019282264277054),(1446,17780270328602092265278209970992627716),(1447,140203773485214),(1448,572017632124567612),(1449,1076430136104435772),(1450,572015983461122086),(1451,1720444884228038750),(1452,23958790197),(1453,72241988714110318246510746),(1454,1603340847884443689),(1455,140754603090127),(1456,14295400517),(1457,990912328840593594),(1459,7583735849),(1460,14294753301),(1461,208923316928604),(1462,1387141674270367780),(1463,1144050660901961848),(1464,7748766889280406446539157539741799),(1465,4169446102448839639090),(1466,1035932929870856359),(1467,1148531167496462510),(1468,1121496923267866760),(1469,136904701305001),(1470,4650225384835819051416242140555970131907362820),(1471,1121528264114110616),(1472,17047691448),(1473,70730646787499310638309482),(1474,3121273),(1475,8120926268),(1476,8121057372),(1477,8560329705973794463902),(1478,209465488818270),(1479,1121528264114217112),(1480,855787295844245658),(1483,38387564232380472663433271),(1487,1630365194897940554),(1489,27985150005),(1490,208913383776309),(1492,210015244632123),(1494,14832050289),(1497,175929175818285),(1498,486442641329258546),(1499,4169459615447818666026),(1500,23891632164),(1501,569483248557709473859642834972),(1502,878300893853974677),(1503,17181909223),(1504,778263),(1506,3023169),(1510,9187523483888545759384),(1511,9150512907099087233144),(1512,15168102581),(1515,70729097265500169176367258),(1516,202317723713616),(1517,208914793455701),(1518,126455917600820),(1520,3984960623671788322857),(1521,15705358435),(1523,102266795630643),(1524,14899732639),(1525,69826236866615),(1526,1153061708514156719),(1527,140204444623079),(1528,140204444623080),(1529,170428262178854),(1530,17114800369),(1531,128655343566909),(1532,14832795821),(1533,1121524412602065045),(1534,15637594249),(1536,1564831),(1539,13135541006139734458404),(1540,508967238280806460),(1541,508967238280642608),(1542,196819964190758),(1543,8670987641972017627331),(1546,14899650739),(1547,126454038732902),(1549,196819494387719),(1550,1053958868621434964),(1551,229255422951492),(1553,1058450378654703779),(1554,1720444883825385566),(1557,1044949475913965721),(1558,25502253147),(1559,855787295844130979),(1560,15168086179),(1561,1387190602873348146),(1562,8670825501939333480623),(1563,208914793455707),(1564,572019282264440924),(1565,14631469149),(1566,27985240141),(1567,1387137825643929625),(1568,175925820301343),(1569,210015244181535),(1570,14094708658021262049327),(1572,25501802525),(1573,132507057873052),(1574,1004406083547447455),(1576,1121489226686472340),(1578,1053942376886517823),(1579,1040440927007817886),(1584,175926021685273),(1585,140754199847065),(1586,15772065955),(1588,16108044397),(1589,195720318378052),(1591,100065759371318),(1593,25300549661),(1594,208921840746604),(1595,1144042956669026372),(1596,1116992771199557683),(1597,116560447602742),(1598,139653681234029),(1599,210015244501051),(1600,1720477324451766366),(1602,111230030598389572188110872),(1603,1585318752055590937),(1606,140202699243687),(1608,8892402629444485013660),(1610,1071985918628880557),(1612,139652607492189),(1613,3113005),(1615,279798931323641768027426439172),(1616,1071985916682657955),(1617,175925820317744),(1618,139654688801000),(1619,127558315794568),(1621,136354072559709),(1622,8781713157803979694253),(1624,132507124949145),(1625,229255087276082),(1627,136905372393625),(1629,421968579602586680676597562990033339809798),(1630,140754199961753),(1635,69825297080345),(1637,15121652085187000624538223610226065412),(1639,1441214007192395801),(1640,855785096552530073),(1641,1144041864204927194),(1644,14899667097),(1645,195724143632487),(1646,15503646873),(1648,14647124667723489001476),(1649,1004406083547381919),(1650,571989591826178073),(1652,15906545853),(1653,119860995498074),(1655,14093884491596361588791),(1657,128657827389637),(1658,14765694997),(1659,11364185258425120677941),(1660,50581494734884),(1661,109416273132223097295503434),(1662,25501851677),(1665,1720444884228071486),(1670,12987016786332638355488),(1672,228706942304318),(1673,1117014763647205430),(1675,136355146301539),(1676,227056332455986),(1678,1873567268135690290),(1680,132507124949218),(1681,98966247743540),(1682,9372026982009962094644),(1683,128654940856372),(1685,50581494734889),(1686,9150639029325103300719),(1689,175928102076476),(1690,136905372786872),(1691,52178243255081260602010120081843200026),(1694,1062978720179380399),(1696,1116958684661334040),(1697,113812272791734),(1698,1896077572711030825),(1700,59377587773466),(1702,8670969634721742938284),(1704,25501851693),(1705,136354072313941),(1706,98966449619093),(1707,175930383753241),(1708,195719982325801),(1709,69825162862617),(1710,14056842373115293614154),(1711,1342130966160039973),(1713,810733705035440277),(1714,1333094629511577608),(1715,162731278016519),(1716,120960977551519),(1717,12765570287405265018909),(1720,15772082339),(1721,75262569062031781549850772),(1722,1441185969578876953),(1723,1441221703706779673),(1725,14647093112288856678418),(1726,14765695045),(1727,8117553797862142673048),(1730,231454110531634),(1731,215509514117186),(1732,136905171460322),(1733,14295400541),(1734,14294949909),(1736,16712081592),(1737,2292105426830165765949484571869188),(1739,1387141674135920659),(1740,1396146124410445846),(1741,616563659809352239834249511062),(1743,1387163115082653732),(1746,1896074820777844772),(1748,1607847196761096233),(1751,96722551828111107021045792),(1752,231454445838377),(1755,855786745484386458),(1758,122058005766296),(1759,7859159753297432559769),(1760,9187437918794227794073),(1761,25502122029),(1762,15385080012813586153514),(1764,120960977592474),(1765,209463542431794),(1767,1751954682080706564),(1768,1724175665335251888982071854546948),(1771,208912914014261),(1774,1396185707164614694),(1776,210015244656719),(1778,1486237360290619461),(1779,71335294344894647226482863),(1780,119860593516741),(1781,7748737179928536990979777603788882),(1784,117572721930475793989894150),(1786,995399983804268701),(1788,28186476597),(1789,414364154624098324),(1790,46732801359897),(1791,72544035516921255206125620),(1793,175926021627952),(1796,9408897926320587399322),(1797,1144045709810909342),(1800,8855491124149307170868),(1801,1396149973036736550),(1802,8043739782374401204373),(1803,23891640325),(1804,16175161575),(1805,118488824206697214043758598),(1806,13020602547),(1808,119988322814695694584037380),(1809,1044962122311164070),(1811,1896052830545289252),(1812,15906611389),(1820,102266795696182),(1822,120960574726297),(1823,126454038577237),(1826,124808798503109),(1827,1144034165945254038),(1831,25502253115),(1832,7248191529),(1834,136904768413849),(1835,195720318345284),(1836,136905372377257),(1837,25502064669),(1839,954863182198333499),(1840,15168135349),(1841,1387141674270367764),(1842,169328482099220),(1843,7707630114872405575826199806001156),(1846,175925820317721),(1847,210015244476471),(1848,195720317820963),(1851,14765695171),(1852,11806753976772442914868),(1856,131953475821620),(1861,486442642000461874),(1863,102266796671027),(1865,69825297350715),(1866,69826236891195),(1868,69826371223611),(1869,13356212885382383886434),(1870,1144046262183952436),(1872,572016532612939831),(1873,1144016572014460980),(1874,1873567271356948535),(1875,11216124826914795118632),(1877,106663500832919),(1880,8634112153374935605300),(1881,1818831),(1885,932356736383549611),(1886,119860459299015),(1887,62129319673903),(1889,2285845),(1890,1414162722144469018),(1892,986405430141468826),(1893,9408839380075791401135),(1894,819742003801809045),(1895,999899183438823573),(1898,25692219556204164505796614),(1900,14899667106),(1901,69826236604441),(1903,121508719968428),(1904,121508719968421),(1908,855784546461098137),(1910,121510733455532),(1914,10182981076687983411221),(1915,60480320667690),(1916,614082641722238621718240624804),(1917,8486457129394896838751),(1921,25502294107),(1926,136901614297225),(1928,8523224525002509721750),(1930,9371999958213174616116),(1932,1148548761762881719),(1933,17114652846),(1934,1148549312122437783),(1935,9408879910273146044591),(1937,8781695141208057634974),(1938,27985281115),(1941,855784546662473897),(1944,1040432131384615062),(1946,1040435979809628329),(1951,96721887745345894692323388),(1952,9445818463005819003055),(1953,15504007351),(1954,8121098293),(1961,124809335447747),(1963,1612347497383387183),(1964,126456052408487),(1966,842270998262964375),(1967,9408681751889541669027),(1969,136905372401833),(1970,209460992016409),(1971,986394983572717723),(1972,4827755765672994872631162500858019),(1973,13758865594),(1974,9187537021075908370600),(1975,15503605923),(1976,15168135331),(1979,9187325324955051434148),(1980,999919528095088794),(1981,1144050657008746559),(1982,115461787800176897257627742),(1983,15503679651),(1984,1080963974650716214),(1985,14228070417),(1986,1414164371814653994),(1987,873798943896707223),(1988,21475328017),(1989,1053968770869780564),(1990,120410818715801),(1991,96722551909212737309032510),(1994,1414164371814653978),(1998,918833840860192924),(2000,1144046262184001594),(2001,9372026979811342057640),(2003,1950120765219479577),(2005,1144046262788341919),(2006,1035932929870848162),(2007,1062978719843868847),(2013,139648178307193),(2014,139654688800952),(2015,8892380108699918360762),(2019,208923317321788),(2021,6936791021115222990996),(2023,116560715784250),(2031,139654083887213),(2038,8670956115124821647541),(2039,8707921659766834151599),(2043,1711484969543696437),(2044,8670969634721742938274),(2048,10201538577),(2049,1144051210657390773),(2052,14094370921041806483550),(2057,139648178307157),(2058,21475344401),(2059,139652205052030),(2060,1144016572014461054),(2061,15503630499),(2062,8781708649257691013290),(2065,8707921672961711890605),(2069,131951596871792),(2071,14020606462196490043484),(2072,13020651699),(2073,1085496717511139533),(2074,15168192699),(2075,16711491737),(2076,66195846807381092850811042),(2078,1657386792662171695),(2079,68310876637340193592213667),(2080,819747494782476325),(2082,8670771448846790983843),(2084,846777347407683748),(2088,1035930177400258623),(2090,106663500800151),(2092,1441214006856900640),(2093,1657386792662163504),(2094,126458065264742),(2096,15168192695),(2097,117110136315997),(2098,12483723325),(2099,208919693000796),(2108,1035927976698961979),(2112,8634067138824910569624),(2117,569511057762752311693304676501),(2118,128657088397405),(2119,131955623329885),(2120,7220805245081456353340006162628614),(2122,1035927978377003071),(2123,130304812941468),(2125,106663500783767),(2130,17181909161),(2131,139654688800937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475392 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfcc57181970499 0x21143f38721190e 0x259c2ac83f51086 0x22ac43b86430012) (w 0x237c333819b0c7e 0x3dc2d1419781fa 0x65c28085030812 0x23ec15f833f1262)) (q (w 0x199c31e89bb0c7e 0xca0cbc8df01fa 0xcfc0cb89310016 0x237c333800912ce) (w 0x65e07e86190c7e 0x28640cb80251c21 0x199c004896711f6 0x3f431f890f11be))) (q (q (w 0x2a7c5b38e10832f 0x18fc0e8890f032e 0x17b44aa419781fa 0x237c07e86670012) (w 0x28ec0e889ed11f6 0x3f431f8197049b 0x3f431f824c832f 0x224730893e849b)) (q (w 0x9470888450e42 0x199c004896711f6 0x3c0c49880fd11be 0x947088a19067e) (w 0x259c47d824d121e 0x199c004863f12aa 0x65e0cb88df01fa 0x9364878b6701f9)))) (q (q (q (w 0xfd60e88a9f1c21 0xfd4126834d1431 0x1a20cbc95f032e 0x9450e89111506) (w 0x199c004896712ae 0x18fc47e803311be 0x1c6c348402581fa 0x14343df40699476)) (q (w 0x940348e10849b 0x3f431f81d117ee 0x10ac765800e804b 0x1b1450480d915be) (w 0x28ec369803d1376 0x18fc0e880f9049a 0x18f446f80fd0cce 0x2a7c47e406985c6))) (q (q (w 0x3f431f81d100d2 0x1b4c1a687f280d3 0x1a4708843911fa 0x199c004896703a2) (w 0x1a607e863f11be 0x1b4c1a683451705 0x3f431f81d1004a 0x13fc012c19700d2)) (q (w 0x9431e8d8880d3 0x22341028b7e81b3 0x174207ec5c70a02 0x18f406c80fd085e) (w 0x1f6c034802503a2 0x1bfc0c48b8a804b 0x1a62e584370a06 0x39206cc4230d3d))))) (q (q (q (q (w 0x1b0c2ce859b0192 0x65e064830a81fb 0x7464b58bdb12dd 0x13cc2078da918d5) (w 0x257429b8809122e 0x254c0128f0315b6 0x25ac4b781d10c32 0x185c592896e83a3)) (q (w 0x25bc0128a3b122e 0x744420881512d6 0x7446a2883e849b 0x934494896b12de) (w 0x744853891683a3 0x226044803283a3 0xddc1e883cf001d 0x184425d847287eb))) (q (q (w 0x26ac51844398c1a 0x123e171873304b6 0x168456f80c9061d 0x61400945c785c6) (w 0x17a606184f68b97 0x20fa2f6cb351271 0x3c0c0e2816782ce 0x1a46248844c8ccf)) (q (w 0x114234fc6e3202d 0xa4420787f712fa 0x93405b8c770bc2 0x2b7c158424d8b1e) (w 0x16ec18380d88e57 0x14dc64c87f709ee 0x1cac05b824d0522 0x7cc371803d1702)))) (q (q (q (w 0x163c5398939122e 0x1b8c356869f12ca 0x2e3a06cc96514e6 0x364126c433006e) (w 0x41841928e2281b3 0x40c421485c8860f 0xc1c0d780330d02 0x7442cc883d0d8a)) (q (w 0x40620e8c5db01b2 0x10a42cc80d9206a 0x7462ed81d10f66 0x1e242d78b690601) (w 0x114c2c8883f0fde 0x74c0e8896b18fa 0x3644948395122e 0x24e4175901283a3))) (q (q (w 0x7444a986890a0e 0x74648b80d91252 0xb543c484751c4d 0x29fc41f862f05ae) (w 0x74c1ca8ad91ca2 0x59e0b38f02860f 0x23ac44388bb060d 0x74406b853912a6)) (q (w 0xc9648b80d91252 0x114e06c85831251 0x2bd401c842308a1 0x103c51487fb0182) (w 0x24e44608a0f0f16 0x25942c7891703a6 0xf440074039872a 0x3554267840d14d2)))))) (q (q (q (q (q (w 0x30617484f908aa 0x1b7429b89a91931 0x3042078e27107e 0x3954494839503a6) (w 0x31f472840c18bc2 0x1144060901888a3 0x178401c8e55007a 0x24a40e8832508a6)) (q (w 0x256201cc91701b2 0x13ac4aa40c18aba 0x1c3a060c0c10aba 0x3664e484ef0122) (w 0x36423d841308c1 0x192c0b889850f3e 0x1f5c37486ed10aa 0x1b6441c8a0d107e))) (q (q (w 0x27e206cc51d0c4a 0x7460f8865b0776 0x2d0c0f8c50d1349 0xc963828bbf1542) (w 0x10e600b85a10871 0x57409284710155 0x326436e412582c2 0x11463dc841682bb)) (q (w 0x38f2229cf451251 0x240c4a98453175a 0x25bc4b8850f0a16 0x1156505869a88a7) (w 0x1a4223ad09b0155 0xf40648059084e 0x25d427984f9114a 0x27bc0c580f6899f)))) (q (q (q (w 0x34f400740f79316 0x160e1c28b868a73 0xe41a187050d9d 0x2b2406445bb8012) (w 0x77c170830d0b93 0xe42f385ba83bf 0x2401c86450012 0x247b180388b77)) (q (w 0x106c5de84f88d13 0x1f4c6de8db68d23 0xeac3f5469f9dda 0xe5429b90310d3e) (w 0x1ab426187ea8d5b 0x24a40cd83950d22 0x1a241a683491206 0x154c2dd80390a6e))) (q (q (w 0x2401c825d0012 0x1ab685380388b77 0x2e222ddc0090b76 0x219466846cf8a6e) (w 0x375a3c5c2e1106e 0x362c36e47b9943e 0x234c50f838b0f7f 0x145c3cd47db8f72)) (q (w 0x21963ba87608fe7 0xe2c1698c330fb5 0x13ac47547db94b2 0x29646c682fa91bf) (w 0x287c56c82d30716 0x253c56b88fe91fb 0x29641c588fd131e 0x25ca47eca1f05a6))))) (q (q (q (q (w 0x178c2b349678b32 0xd5c59d88fd06ae 0x296443086e505ea 0x163c3f989488acf) (w 0x259c2b3894b01ae 0x8f447e80b70f72 0x2b6430a8f851f2a 0x287c169898d0766)) (q (w 0x30ec5d245678eb6 0xe2c67b47b9943e 0x9742b385bb14b2 0x1ee42b380090072) (w 0x22dc441898684bb 0x1fce6af8f848f73 0x23e247eca5913d5 0x5c43f949678a1e))) (q (q (w 0x1d8404d812100c2 0x1d543ad82d315e2 0x7439687790e2e 0xe2c36e84830fb6) (w 0x23f450f806b04e2 0x3e540d2851700c3 0x1b7447e875b1f0a 0x33f204dca1f0716)) (q (w 0x6941b04171943e 0x1e6c04d80610002 0x120c38b85a50eaa 0x281c03586dd04e2) (w 0x1d6c50f838b05a6 0x5c447e801d0fb6 0x1e9c598899a8003 0x10f42388a59206a)))) (q (q (q (w 0x35547fc83950a66 0x16ec72c86811252 0x13dc01c80f9015a 0x240a030c5bb1352) (w 0x18601c80610d46 0x312c02c82c703b1 0x19dc7c680c30746 0x26e1a4868880d7)) (q (w 0xe432283dd1271 0x5c404d892882e3 0x11c403589030336 0x1844a38b6308d2) (w 0xe42dd84f7015a 0x1ae72c803880c3 0x24a4322827b1271 0x26e64c803900d6))) (q (q (w 0x1a8c01c4171815a 0x373c67085ec83b3 0xb043be8781039a 0x1c8453f83f315d2) (w 0x20e442283b505a2 0xe5456c87eb1272 0x66c49480af0c8a 0x764481806b0136)) (q (w 0x22ec030895d1932 0xe4346821b110e 0x131c311848480c3 0x1df43bf87310e4e) (w 0x13e41608b4d081e 0xedc39083f315d2 0x2d44218845076a 0x26c0ae87eb14fe))))))) (q (q (q (q (q (q (w 0x23ac4ae8c9902e2 0x1a3410d88871176 0xe540cd806112d6 0x240c322893905a2) (w 0x16ec840409b8072 0x1ac03089290136 0xe2030c0390d46 0xe63568061059a)) (q (w 0x1b641cc862d0e59 0x151439640618dba 0x13da030c0610a8e 0x2b14282406b8192) (w 0x166421a85d30a02 0x57620d84f88137 0x3e220b8c09b1c39 0x26ba0ecc6c9147e))) (q (q (w 0x25c11381eb02e2 0x5c610d808100fa 0x5c2138c837117d 0x5c6364882f1452) (w 0xb1e0b885db11cd 0x1ac40ce82a10591 0x7ac4e1419d8c1a 0xb2616389c28543)) (q (w 0x74c040807d0445 0x312c09589e88447 0x233c1be89d50c1a 0x7ac11187690fb6) (w 0x198446385990592 0x43b442c9858e 0x7ac8188223119e 0x1ecc4e189d5080e)))) (q (q (q (w 0xeac1f442cd858e 0x1f6c3d588cf0c6e 0x20403f87691452 0xa8411143618702) (w 0x166416682c906c2 0xa8633088c7058e 0x1da43ed8387119d 0xb1c4e181eb0446)) (q (w 0x270c15181b90422 0x231c16385990436 0x36c440942238542 0x231c11188e30c4a) (w 0x88c47186250d36 0x233a111c0810106 0x204450f8a991cc2 0xdc47186250d36))) (q (q (w 0x88c2cc80810106 0x88c0b888e68447 0x88e05b8b8882e3 0xa86187838103b1) (w 0x36c418874d0201 0x1fc45f89ef0d92 0x33c7c142a380fa 0xa8615080ad0546)) (q (w 0xa8e150843311cd 0x20404186170d2d 0x16c110868d004a 0x17c021805d007e) (w 0xdc47142c78082 0x232c18b82268593 0x3e2480a83811606 0x20403e807f0202))))) (q (q (q (q (w 0x1c84409876b0e96 0xdc47182c71032 0x2b415188bf02e2 0x238a151c2a111ce) (w 0x1eac40a8037058e 0xa8c18783811f12 0xa860b882a111ce 0x18741ca80791f11)) (q (w 0xfc02d822100f3 0x10402f804300ba 0xa860b882a1118e 0x8a43b48a551771) (w 0x17401f805b0442 0x714020805f0086 0x2062150c1710542 0x232c1d688bf1f4e))) (q (q (w 0xa8417188cf05c2 0x1a3401286170d2a 0x5c411080810106 0x10c02e803f00b6) (w 0xa8e164804100be 0xa8e151900111cd 0xeb41f88a3d0f51 0xb8c467808100fe)) (q (w 0xb1e15082e11196 0xeb434c8bc507e1 0x238c012808100fe 0xb1c473834b1a6a) (w 0xb8446788cb0546 0xa86150817105c6 0x8841508079118d 0x10c01f804102e2)))) (q (q (q (w 0x1e602f805d00b6 0x3e243d4876b012d 0x25e10d82f5072a 0x36c056810104e1) (w 0xb8419f89f1061a 0x7140f581f31196 0x1f403f8229044e 0x10c03c8bbb0102)) (q (w 0x174020805f007e 0x1dac3a588c700b6 0xfd20b8c0970f52 0x6cc1098077054e) (w 0x8861718b03108e 0x232c1dc86af11d5 0xe141d588cf0442 0x5c47c490150702))) (q (q (w 0x25c46380790436 0x8861ca8f8882e3 0x189434d89971021 0x1b942b580810106) (w 0x232a138c17111c6 0x9c446f42a183e6 0xfc02180791776 0x16c02e804100be)) (q (w 0x55a0b8c17111c6 0x55e66c8b790302 0xe04184833d2001 0xb840b888e703b2) (w 0x6064638229038a 0x5c60b8871f11cd 0x5c411381810541 0x2eec040807d012e)))))) (q (q (q (q (q (w 0x17c01f804300f2 0xfe02d805d0082 0x1152020c59f1cc1 0x20404186c90c4a) (w 0x143c45888be8087 0x16202dc03f1186 0x28fc80a405d824e 0x10c471405f8d92)) (q (w 0x232c1dc805e80f3 0xd1c40f407d80b6 0x7f416286710566 0x22fc01d86030f42) (w 0xeac28588d30a1e 0x1fc419872107e2 0x230c03c85e50102 0x1b2403e88eb007e))) (q (q (w 0x1fc1dc83f080f3 0x1f602d88cb0102 0x20e03c8c8d0dfd 0x1fc04183ab07e1) (w 0xfc46182050102 0x884463407f80f2 0x232c5f988ce8103 0x20e03c81eb00b6)) (q (w 0x3d641bb82e30101 0x1e47c4838100b6 0x16c334807e80b7 0x1c84475805f0756) (w 0x10c47180831066 0x10e36488271332 0x10c419872100f9 0x2a0446140438d92)))) (q (q (q (w 0x16e02188e7007e 0x2b5c05687bf11a5 0x1e9c3c48a1f05f6 0x22fc1ca82210f52) (w 0xd0c46582d1069a 0x239c02d8349118e 0xfe01f88c30086 0x1664339888d00d1)) (q (w 0x2b1a008c5dd0022 0x10e039807507ea 0x4b4091846700b1 0x388202dc25b04a6) (w 0x3594449405f85b6 0x26ac12d827880d3 0x22cc0f78f0280f3 0xbc0048701114e))) (q (q (w 0x13ac45d407d805a 0x22d4457407f80fa 0x157445380d70662 0x1ba401983ab0ab2) (w 0x1fec4278ba90dd6 0xb401785bd0fee 0x3bb2040c58f0b66 0x3d9c064855104ee)) (q (w 0x28b2041c0d7137a 0x1bb444d83ab01e6 0x20c453855d1cde 0x16cc34086c50b3e) (w 0x3efc38d408385c6 0xc8c2ac88a71136 0x20c44f8c7f1626 0x1ff43fd8797109e))))) (q (q (q (q (w 0x22ec2d9802d0056 0x20432788af14ea 0xbc44b807f1166 0x1fe03e88bb005a) (w 0x19c44986a11135 0x1ff43b787971aca 0xb4014802f14ea 0x19e03f807d1176)) (q (w 0x22dc016802f1481 0x223a033c067005f 0x1abc45d407d8a1e 0xcc59583b91166) (w 0xac18f832105b2 0x1e5c3b7802d0052 0x297c44d407f805e 0x1ff4033889300fe))) (q (q (w 0x1b5401788971836 0x1fe0178067112e 0x19e01780670da1 0xbc033834310f9) (w 0x1fc60d87fd0f2e 0x1ff43b7807f00d2 0xbe01680291836 0x1bec37c8faf1119)) (q (w 0xbe2c7802e80cf 0x30b441f876b1655 0xa43828009114e 0x1fe312868d005a) (w 0x3aac3828f1d0945 0x39c28289d70f2a 0x1fc44985dd085e 0x1fe01788ab0d1a)))) (q (q (q (w 0x226c3b58b7b00d1 0x157456c83fb107e 0xb4014802b0a7a 0xca034c02f1156) (w 0x159c33085990c0a 0x35947288769036a 0x225c2ea802d0052 0x22ec01788ab006e)) (q (w 0x14dc39140818e02 0x2dec116889b0f0e 0x1a445380811126 0x1c0401b88bb112e) (w 0x22ac015807f1166 0xbc4558bbf005e 0x177c21780e680d3 0x1a428588b680ff))) (q (q (w 0x273c79140819146 0x27dc58d82f68107 0x177c10389ef085e 0x5fa04bc02f1156) (w 0x359c1128897038a 0xa4364882f1452 0x20403488b7005a 0x22dc03e80971126)) (q (w 0x1fc455408180d2 0x1a445b807d005e 0xa4595407d9126 0x22da014c07d005a) (w 0xa203ec0690f1e 0x1a445b86c91402 0x22cc3348cb08053 0x22ec01788ab0052)))))))) (q (q (q (q (q (q (q (w 0x143c44783210772 0x226c03e802d0056 0xa603488b70102 0xae70e80cf02b9) (w 0x28343ac8b2101b1 0x189451186d91072 0xfc014854309aa 0xbe3858934805b)) (q (w 0x2084282859d2135 0x432034c5c3085e 0x141203ec4212136 0x167475540818306) (w 0x12e424640978b36 0x179422540d98c26 0x43617e896481cf 0x243a091cc791289))) (q (q (w 0x26220aec92111b6 0xfc3924171807e 0x6d601f87268303 0x11a0ecc03f0e51) (w 0xfc3964047807e 0x7f601f871683df 0x196014803f00c9 0x886014803f0e75)) (q (w 0x89601f80290e61 0x89e014803f0e69 0x8a6014803f1309 0x1c42138c0290e11) (w 0xfc66542798052 0xa438642a18052 0x1601480048547 0x32ea163c0290e29)))) (q (q (q (w 0x327a164c029007e 0xa438742cd8052 0xa401f802085ef 0xbf60148e1a8043) (w 0x1ffa18bc02919c1 0x992191c029007e 0x37c2132c03f0052 0x373a198c029007e)) (q (w 0xa41df43498052 0xa47334361807e 0xfc24c43a3807e 0xa484843bf8052) (w 0xa476a43dd807e 0xfc6c943e9807e 0xfc3d643fb8052 0xa4389443d8052))) (q (q (w 0x75e01f81d688ab 0x4f6014803f0279 0x1216014803f0de5 0x1266014803f1ba1) (w 0xf8601f802907c1 0x131e014803f0f5d 0x145e01f80290eed 0x7a6014803f03d1)) (q (w 0x9b601f802904d9 0x151e01f802916f9 0x159e01f80291679 0x15ae01f80291699) (w 0x1696014803f13bd 0xc1e01f8029060d 0x1822ddc03f0f71 0xa402f403f807e))))) (q (q (q (q (w 0x17e11281808053 0xe7a030c2710301 0x14fc0ec43938726 0xe7e291851f062e) (w 0x411229fc1231035 0x19e45bb45c384b6 0x192481e45d38cf6 0x28cc09280588bdb)) (q (w 0x4c41bc8db708d2 0x180e1689040824b 0x1bda302ca0512d1 0x56c0c687d30262) (w 0x35a203ad03100ea 0x6340c587d3024a 0x36da03ac0752062 0x1d47bc90311802))) (q (q (w 0x2dc36c40758262 0x408c1438ce2824b 0x167c6b48eed04a6 0x1d603a83df08e2) (w 0x1cc57d81bb0aad 0x21ea03ac0750262 0x56e44388770c9e 0x2b2a0ddc0250c09)) (q (w 0xf641ed42878316 0x39bc5a28ddc87b7 0x12740da83be8aaf 0x136223ccc8708f2) (w 0x7cc2ab44d980ae 0x250411888bc8aaf 0x338c2bb42318812 0x181666388fa8813)))) (q (q (q (w 0x27bc2eb866b0d09 0x7e2311cd211316 0x40c20fcc2270eca 0x61c6cd427d84fa) (w 0x205c3ea818b0c6f 0x62e1e986fb0982 0x23e2322ca8b12b1 0x8a2324c50d206e)) (q (w 0x2d41f083b7093e 0x24bc7328d9718c2 0x73481b8a8311f2 0x18a451b8e570bda) (w 0x1e245a088150e42 0x20fc42088450fde 0x247c439839510ba 0x18a64ac86251476))) (q (q (w 0x1de464384a700c9 0x7341228c3f059a 0x274c1688e6d076e 0x24bc0848591176e) (w 0xaf45418957004a 0x31841f980110572 0x21cc1ca819b0e0a 0x2adc47c89590c4a)) (q (w 0x2104402883f0f12 0x211439088430fce 0x247c31489550c8a 0x1a8425841099476) (w 0x1c844f688f918c2 0xe41ca8ad9108a 0x247c08485e30e02 0x2562084d0a51476)))))) (q (q (q (q (q (w 0x1c04008883f1286 0x121473280390f12 0xae64398b7b125e 0xaf63128b591cad) (w 0xe43508485125d 0x255415e89590e02 0x13dc20780ad0572 0x42429b887309e6)) (q (w 0x42451d891e8213 0x19244a44109a14a 0x17844ac41098212 0xd14369895509d6) (w 0xae654d803905d6 0x13ba15ec4e10649 0x126407c80bb0d7e 0xac43a189b103da))) (q (q (w 0x7643eb87930046 0xe64426884b0066 0x255c21e8381070a 0x2a5432786590a2e) (w 0x163c12381d10146 0x247c15e813512aa 0x243443984b103d2 0x30ec15c892f0212)) (q (w 0x8a2011c03909c2 0x1c644aa41358c96 0x7a601c868d09d6 0x193c16180a3125d) (w 0x1caa123c109121a 0x255c0848b810696 0x256401b8955048e 0xe4011894903d2)))) (q (q (q (w 0x1cc1e88636848f 0x10ac76c80f30aee 0x2b2470c8a851ae2 0x7a44ac82b985d2) (w 0x24bc258826c857b 0xb0e084890d10e6 0xb0c15e84b71ca1 0x4244868247123e)) (q (w 0x153402f42478072 0x356c2b085630a96 0x331c3e681d1057b 0xcc084890d10e6) (w 0x256401b8955048e 0x23e2161c03903d2 0x7a44ac82c30632 0x4241238033035e))) (q (q (w 0x4c00a842083d3 0xcac02180d502a2 0xb8c185830915ca 0x189415f87c28087) (w 0x5460a98a6881ab 0x31d20f4cbf503d1 0x2c944088a1f0522 0x24344ab80250b22)) (q (w 0x7a44ac86250212 0x123c2e58c22848f 0xc3c2e380d10192 0x1ed460381c50612) (w 0xe041cb839903b2 0xb0e1718ac909c2 0xca18ccf650db5 0xc641c083850562))))) (q (q (q (q (w 0xafc123862511f2 0x7a44ac8b67123e 0x2782192c109121a 0x212427e8ae5036e) (w 0xac2248dc1061a 0x44c067834b0da6 0x2d9c48f8247064a 0x42448681e912b2)) (q (w 0x1a742d08078836f 0x18f4123830d0196 0x7144208815164a 0xd2c41e8955146e) (w 0x4244868b67123e 0x6dc63a883f0fde 0x1e60f489590c4a 0xb8c497882d0065))) (q (q (w 0x25541c0807905c2 0x2d9c48f834b107a 0x42448681e912b2 0x24bc171808880f3) (w 0x71403c8b030612 0xd2c41e8955146e 0x4244868b67123e 0x2114390883f0fde)) (q (w 0x256431281b718ea 0x252428688f903d2 0x16945324079836e 0x28d454986270d26) (w 0x143db40898c7e 0x3fda065c1cd14ca 0x367c05685ad081e 0x1e0a084c3950602)))) (q (q (q (w 0x2a242e741b783de 0x7a601d83471c7a 0x42e085814f0155 0x262c217856d0bfd) (w 0x91e2188c0e829f 0x182192c5370249 0x28b21a3c0b30172 0xcc1e98a6f0c76)) (q (w 0x10c61c083850f96 0x8a221ec1530305 0x122c2aa448f8ee6 0xf5412c8df50c1e) (w 0xf4c65044a78012 0x6ce0d982128963 0x70a020c04100f9 0x2dd423284ed1f3a))) (q (q (w 0x32844ed848d0c1a 0x10400b85a104b6 0x244dd82e302b2 0x1bc4006803c802f) (w 0x1c042808f1b0ebe 0x41c176400d885e 0x1f60068bbe8083 0x222074c2a701d1)) (q (w 0x1cf459b849f01a6 0x2044402828f07ee 0x2dcc3608bb50fee 0x34e2c7879b0e6e) (w 0x2cdc24f82a31b0d 0x41e3fb881114ee 0x1d5c0acc55509ed 0x38241bb80a1024e))))))) (q (q (q (q (q (q (w 0x1a0400783d504b2 0x1e5413a89bb2062 0x24428e41c38012 0x29a4512800e85db) (w 0x11bc007448d9ece 0x94c7b3860f14d2 0x4dc02644ed9896 0x7fc2e1404d81ae)) (q (w 0x5d442a8228826f 0x2b6424d8c6e8a2f 0x28ec691449b8a92 0x320401c4591a06e) (w 0x35c128822c8b4b 0x212c2d2855d0046 0xe4270803304ba 0x1fc24d40238b22))) (q (q (w 0xd403c85910072 0x126a128c4e10046 0x16447be803909a2 0x8c01a80790aba) (w 0x8e128803909c2 0x15240118ba31095 0x138452640238b22 0xb2128c5db0046)) (q (w 0x7c402284eb10ee 0x138406b80790aba 0x22641f2402d8072 0x147408a83791056) (w 0x212c39c875d059e 0x2d443748381109a 0x594114425d8aba 0xde441581b507ca)))) (q (q (q (w 0x9cc1c081150282 0x1b640288aef0a3a 0x1ce450f875d059e 0x13542a4884d1096) (w 0xc1c48341418aba 0x14441f873905a2 0x50437689e5072a 0x15242ae823309aa)) (q (w 0x9ec43140518b1e 0x1964028801b10ce 0x8cc2c7825d0cb6 0x13542a48a9f02ba) (w 0x138406b80790aba 0xb601685e10072 0x35c03c849b1a45 0x146128803909c2))) (q (q (w 0x8c128802d18dd 0x287c33e82b08283 0x39bc5f5884b016e 0x1440a082370066) (w 0x1e42ae84d50b1e 0xb401c84e101ae 0xb471f802304a2 0x10a011c02304a2)) (q (w 0x2e34092402d8696 0x4fc08f4043804a 0x26b443440518122 0x8c2a481250b32) (w 0x5063828cbc8123 0x246011809103e2 0x15740a08b571c7d 0x138406b80790fea))))) (q (q (q (q (w 0x20e450680230072 0x8c80187190122 0xb5c68c84608123 0x13bc08f83f908f6) (w 0x1e7c02c80510276 0x1d5c1148db70ea2 0x37ac1d584a9022a 0x21540ba851b0a3a)) (q (w 0x1f5c50687590dda 0xe5441f883916a2 0x157426a854915b2 0xcc02681ae8283) (w 0x138406b80350c36 0x502026c0910046 0x1574749803305d2 0x152401c804d00f2))) (q (q (w 0x32dc478404d8046 0x244011804d0a1a 0x5ea011c02314e6 0x43a026c7010316) (w 0x1b4c0768bfb17fa 0x2b647404091868a 0xb94477410f985a 0x1fd469183950a1a)) (q (w 0x1e42a4810f107e 0x2c22087c0230012 0x5cc0e284311eda 0x1384541810f067e) (w 0x8c04880090a92 0x10c2048c02317ea 0x1424048410f8012 0x16fc44641738046)))) (q (q (q (w 0x244011817302f7 0x5ce3808a208123 0x176c5f7807f0081 0x10601184e10866) (w 0x2efc21787011411 0x8c020803d0bb6 0x140437889a08083 0x1040c5cbbf085e)) (q (w 0x118451340418046 0x1f24114863f0abe 0x14151849f020e 0xa3c16e8413082a) (w 0x27240d38b41102a 0x20fc4208a1f1d16 0x1524781862502ce 0x2fd449241f189aa))) (q (q (w 0x24844318bdd03e2 0x8c00480791232 0x37e2119c0410122 0x1e426a85490e72) (w 0x357211bc0230012 0x185430986e108ae 0x19c37d82a920ca 0x198c2ac888d1102)) (q (w 0x1e42c68be31552 0x2f9a033c7010012 0x152403382370d5e 0x8c004807909aa) (w 0x19e11980410122 0x18940b386031d15 0x13542a487f50b1e 0x244011800900f2)))))) (q (q (q (q (q (w 0x8a40708d98846f 0x9463a3855b0abe 0x1434745862511fd 0x2403c84d50a92) (w 0x2a40be425d8046 0xd3401d813b0432 0x27240e28c7b0042 0xb4416b893502ce)) (q (w 0x163c11b85e704ba 0x8cc033854909c2 0x2403c80910082 0x94468640218046) (w 0x31442b38347031e 0x1fbc3c987e703aa 0x2cc47d85950b26 0x29fc48780ad0172))) (q (q (w 0x37f412e883f1086 0x18941ca8b6704f6 0x21dc4b082d11e06 0x19c2a480211262) (w 0x1e404880410466 0x23ba010c0230012 0x2fd4011403b933e 0xfe40e5827080cf)) (q (w 0x385c1a489c90b56 0x1f142f584608153 0x72c6058279004a 0x41e41f740b384d2) (w 0xfe405989e307f6 0x2a439f80bb09de 0x24426a8549071a 0x19c01082f50082)))) (q (q (q (w 0x385c42287210fae 0x138463a883f0fde 0x2a6011800900f2 0xfe423086430645) (w 0xb343e083491392 0x143470b80a90302 0x4746b5883f0fde 0x20e43ac851d0236)) (q (w 0xcc2a484e118ea 0x1354513849d0996 0x1624011800900f2 0x127425489fe8153) (w 0xa4c3a182268167 0x13bc4ff869b0176 0x1524059847b0996 0x2a41fd869a8173))) (q (q (w 0x2a7c55580b30172 0x289c286802105ea 0x205441f87d70fde 0x46c08e8d6b1082) (w 0x31d441c87590a3a 0xcc26a854909c2 0x2a6011800900f2 0x23cc51d800b11dd)) (q (w 0xcc04885490152 0x2a631280210a1a 0x92059c58f03e1 0x5e1a5863d002e) (w 0x2e648380b3121d 0x2aac81b8017164a 0x20fc42087ef102a 0x1e454f8f030c4a))))) (q (q (q (q (w 0x10404880230012 0x2a601080a900ce 0x23cc47d885b0165 0x24400480790152) (w 0x2a628680230082 0x15fc5ec80171909 0x189442088150a1a 0x2441c280331e06)) (q (w 0x2403c80670082 0x840548a3b0046 0x189459480b8802f 0x1b7442088150afe) (w 0x6c27740b98a92 0x24405c401b803e 0x840548a3b0082 0x1b7441f87d70036))) (q (q (w 0x2403c84d5002e 0x19c3fa85490046 0x2dd41578ca0802f 0x347200dc215042e) (w 0xc7200fc2d10772 0x10840724021811e 0x1f42011c59d0b36 0x33d424240418052)) (q (w 0x64c1de8b0e80cf 0x2a6056844e8123 0x96c61187570871 0x29842768eec8173) (w 0x1a0433289a91592 0x26da05dc2e900ea 0x396249855502aa 0x24ec27b84f90d3e)))) (q (q (q (w 0x102482a8502823b 0x13e20bed0391056 0x1acc2208447115a 0x179c0f38ce9046a) (w 0x1994162825902fa 0x3eb42088c01001e 0x1c143508681023a 0x1e5481885e70d9a)) (q (w 0x13e446b882a823b 0x140c76688e509ee 0xc20bec00f0aee 0x29c08e80b708ee) (w 0x1c14350803905ea 0x21a0c7c5e70d9a 0x35c47b892d1666 0xe5400b86a1031e))) (q (q (w 0xb5c08f40878072 0x39427c418f9bf6 0x63a072c93b09ee 0x1d4418b851d00a2) (w 0x21541ca8517044e 0x20e43ac86ed077a 0xba450a418f95b2 0x1bb41d580e5059e)) (q (w 0x21c0d78033072a 0x20fc3c48aa305ea 0x146a0c9c03915b2 0x3fe20e5c4590a82) (w 0x325406141e7878a 0x40cc144866500b2 0x33603a80cd1896 0x39420f8cb6712c1))))))))) (q (q (q (q (q (q (q (q (w 0xbd43f080bb016e 0x236c2a4894b0436 0x14f403c800912ca 0x310409040bb83e2) (w 0x24fc828808d1f2a 0x82c4d48d710eaa 0x1d8c30a80b703fa 0x1e643d3883f131a)) (q (w 0x2ec3c28a590f12 0x1e4004896511b6 0x21dc29e854b0a9a 0x13f44a5408d8a6e) (w 0x2b40a48499081e 0xc0416a82d70b5a 0xe5431782f91b3e 0x29540e9853710ee))) (q (q (w 0x3944364882914b2 0x2ec04689628177 0x143c45888fa811b 0x214c3908d328177) (w 0x4842bc8aa28243 0x23c6bd41218772 0x13c5738c6103b2 0x20cc39088271332)) (q (w 0xb444148a5905f6 0x23e4ca891c809f 0x5260fb83b50635 0x27320f8c9f3062d) (w 0x280a105cb5f17da 0x57210bc1d316c2 0xc040568217135e 0x1fbc3c482cf01f6)))) (q (q (q (w 0x2d9c41f8a7f126a 0x21b4141839503a6 0x3e449c8b810696 0x5c4969037120e) (w 0x24c466d830c842f 0xd2c067802b0fde 0x3c0c48c883f0866 0x2fd4497893516ce)) (q (w 0x40dc48382170012 0xb0a10bc017125a 0x18f40128e390996 0x2c946678b291232) (w 0x1fbc312886716ce 0x1c844208815107e 0x2fd449a8f03108a 0x244978017125a))) (q (q (w 0x13e474780a88433 0x24b451d89190386 0x117404440a9802e 0x16e2044ca350ae2) (w 0x59422581f90846 0x302400784c50992 0x2a431e867b0cf2 0x7540e680891266)) (q (w 0x28ec2f38919072a 0x395c2078219120e 0x24c42f681670b1e 0x1fbc31288f310ce) (w 0x201440a883f1682 0x3c0c41c87591082 0x24bc00b8bf5126a 0x63a03ec07d0012))))) (q (q (q (q (w 0x146c5a8813f0952 0xc0435f82d50a3a 0x2a61ca8a7f19f2 0x1e24506875903a6) (w 0x14f4141883f1072 0xd2c49c8919066e 0x24bc43386d317e2 0x2a20c7c4d1120e)) (q (w 0x24aa054cad914f6 0xd2c07d80cd035e 0x13dc3828009069a 0x24d2066c6cd0012) (w 0x24640c781c396ce 0x63e1a689070696 0x63c0668537042d 0x63e00b892c819b))) (q (q (w 0x24640e1c5e10385 0x318c55086cd120e 0x63c06686d2842f 0x2a0448381c3019b) (w 0x70e10b80cd0d96 0xac49a86670619 0x24bc21989310bc2 0x1b2c0c780cf0cee)) (q (w 0x2462066c217019a 0x21a066c0cd0386 0x33451d891900fa 0x17743468ca480fb) (w 0xc20e1c6e500fa 0x5c496807d1c32 0x24e20e1c1c3126a 0x1f603e81c30316)))) (q (q (q (w 0x3342ea80371799 0x3345bf41c380fa 0x1b120e1c1c300fa 0xaf4663421793f6) (w 0x14dc14a84f68467 0x8cc3958032846b 0x1b4c1a787cd03a2 0x33447988670bc2)) (q (w 0x3e04018807d120e 0xc60c781c31262 0x241c066821911e5 0xc6018893900fa) (w 0xf3203ece1d0e65 0x31c02c40cd80ca 0x63e27984f7083e 0x70e4b2800912a9))) (q (q (w 0x206a10cc0791aa5 0x8ce20985a70052 0x256c36480011051 0x1b244ad423780f2) (w 0x10f41bb425180f2 0x39c416d831a84bb 0xa0e1db822884e7 0x151a10cc2191291)) (q (w 0x259a144c58f0576 0xa3e03c895b03d2 0xa4e03c850f12b5 0x172157c62d0369) (w 0x16c00784651d76 0xdfa02dc25904a6 0xba41fa805d887a 0x1ae73b806a857b)))))) (q (q (q (q (q (w 0xd52084c1d30211 0x63a0e9c0c30192 0x7ac597418f9cee 0x255c11c8c6a8587) (w 0x15da11cc07912b6 0x4a162c4c11f56 0x3dc449e42cd82a6 0x247a11bc5a1046e)) (q (w 0x8de2d082371862 0x5bc78c82591119 0xa4e14988f885ab 0x30ea172c4370cd9) (w 0x232217cc53709e6 0x29541ca81090b0a 0x3d14419872114b2 0x152c3b181ef0f06))) (q (q (w 0x287c624887315b2 0x256c10c82511052 0x33c4b3421980f2 0x103c27d807912b6) (w 0x20a429b8a5518d6 0x1e44ad82511712 0x12dc4ab8219123e 0xa3c48f4237846e)) (q (w 0x8e44fd8af884a3 0xb8c27186c5024a 0x94211cc219123e 0x33c7e542518432) (w 0x256c8318b86851f 0x86448f829300f2 0x280c26c8af68603 0xc3c4aa81c503c6)))) (q (q (q (w 0xe1449e82e30472 0xa4c06783010702 0x1b244148a55143e 0x86448f823704a2) (w 0x256c675807912b6 0x3b4585407980f2 0x8210cc99507b6 0x168442b40218126)) (q (w 0x8de321903c8127 0x1f041228de50be9 0x12ec1fa42398ee2 0x379c308860d158e) (w 0x143c03f890284a3 0x117422c80608527 0xc0601c897080c3 0x17a183c0331289))) (q (q (w 0xfec1f990590722 0xd1e4468f18866f 0x1361e981730099 0x2b6436e84311239) (w 0x2d9c4854173802e 0x10c40af4349802e 0x1c841a4891d011e 0x1344a78173108a)) (q (w 0xd454183d31876 0x5ce539808f802e 0x28343ac84450151 0x5cc48e8ad91072) (w 0xd403c8c3b1666 0xe4541801710de 0x1e8c7de408f811e 0x157402140a9867e))))) (q (q (q (q (w 0xe403c83870a7a 0xc9c172800e8087 0x175436983d1079e 0x175472a82e901ca) (w 0x10e0548043011e 0x3ac2054c3650155 0x14f4374819314e6 0xe405b8f251096)) (q (w 0x3ec2ae817380f2 0x1e404783130572 0x15da07dc0390086 0x10ac76c80e507a2) (w 0x2b24542868114be 0x3043828cbd02e6 0xba4021803901f6 0x1a040794043811e))) (q (q (w 0x3dba07dc2e91592 0x174617417385d2 0x24ec27b405d8372 0x17441d8847068a) (w 0x10c1e9808f05d2 0x54c53e80128327 0xce40818c2f1b36 0xf4c17481730326)) (q (w 0x3920c9c043009a 0xf4c5168333068a 0xae6021808f05d2 0x1b1415c8f5301e5) (w 0x64e04782e90326 0x17a44d78f6d01c9 0xba40c98ac907a6 0x2e215cc08f0086)))) (q (q (q (w 0x54c7ae8a2d212e 0x308c519825b169e 0xba40c982b90962 0x278205cc04307a6) (w 0x64e61185a104b6 0xba4423805d1459 0xea202ec04307a6 0x55400942b982c2)) (q (w 0x17415c8a6f14fa 0xf4c26c819302e6 0x4e05c8043009a 0xa9c10989af04bd) (w 0x29bc0aa81830672 0x1361e982e902de 0xa9c10989af0b99 0x211c516818306fe))) (q (q (w 0x136402681610572 0x2e402183d305d2 0x238427b40138026 0x2b2482a809f14de) (w 0xd0c199808f1ebe 0x10c1e982e90026 0x14c0a9820c809b 0x1342e6818300bb)) (q (w 0xd0c5838f5f0666 0xba402183d30026 0x12ca021c4e50027 0x3c0558dc909e2) (w 0x176c6db83cf0652 0x1b1403a85a31ece 0x14c3488f0d05d2 0xd1404780130d06))))))) (q (q (q (q (q (q (w 0x140a026c043067e 0x3c3425f8329194e 0x257a05cc043009a 0x1dcc12285f3153a) (w 0x2d442b185610452 0x3da4007863d0516 0xe0413f8eb30846 0xd5c3e983770a02)) (q (w 0x9842c6803900ea 0x6f47bf81a1016e 0x201427c840f0382 0x13dc29b81251082) (w 0x1343fc82e90d8a 0xcfc1a2868300a6 0x4c0048043011e 0x2e42f0863482df))) (q (q (w 0x1343fc84f902de 0x14c0218345067e 0x10e04780130d06 0x10c5648d710919) (w 0xba4047801300ea 0x4741a78b808027 0x1494281909b0087 0x6fc2cc8e29195a)) (q (w 0x4c7768c95206a 0x10a026c0090d02 0x17a42cc80090026 0x1342998471206a) (w 0x2400983e51c16 0x3b22021c68100ea 0xaa419583a108d2 0x2403a83e50086)))) (q (q (q (w 0x122427d40438026 0x182419583a10916 0x1d65a78e0a809b 0xcac30788590741) (w 0x94c1b18d72811f 0x6240268075011e 0x1a0473082950156 0x1361718ac90026)) (q (w 0x13640c482b906a1 0x4c06185e90156 0x30040be408fa062 0x40c40268043011e) (w 0x3a026c0130822 0x1341eb83d504ea 0x14045568576809b 0x1d4309840708da))) (q (q (w 0x2b242cf836d1802 0x1a040218013009a 0x104425c89ca8087 0x37a424584fa809b) (w 0x183c026808f88e6 0x3043ef404d9896 0x164142830f1d3a 0x23c307861510b2)) (q (w 0x16641b28aad0072 0x61403a804d0d8a 0x1a047b380a1024e 0x10c1b8836f1592) (w 0x2164307404d8026 0x3d9c026855508ca 0x61403a84f7024e 0xdbc56480a10026))))) (q (q (q (q (w 0x10e02183710d02 0x10c27b8df502b1 0x125c245860e809b 0x13627b804d00eb) (w 0x10c6fa80750aa9 0x40c44fa861280eb 0xdfa03ac0750d86 0x1d405ccac90142)) (q (w 0x1360218ca1009a 0x1d65648f6706fd 0x1d4361901d2061 0x1360218ca1009a) (w 0x328456480a109ed 0x28402c8ad30086 0x32845648253024e 0x1032060c04d0086))) (q (q (w 0x10c0608ac9052a 0x58402c849309f2 0x3041bc804d04a6 0x134129818f0086) (w 0x162060c0431942 0x182c4bf8467114a 0x47620d88a48187 0x40c4061849500b2)) (q (w 0x13412980c10d86 0x14c6fa87c6809b 0x41454b8fbc8183 0x10046aa85050a02) (w 0x1362061c4f309ee 0x41620085010a4e 0x30c082842704f9 0xdec06080591896)))) (q (q (q (w 0x33a43628e61206a 0x17e424a85fd0bf6 0x202060c04d0086 0x40c481189a3080e) (w 0x94c1bb837b0d86 0xda403a85548103 0x20412980570d02 0x155203ac0430182)) (q (w 0x1d46db90311346 0x10c060825300ae 0x40c4201902280eb 0x13cc27b80b90d86) (w 0x1a04021825300ea 0x119c1b940758182 0x2060508ac90b3e 0x21345a08a7702b9))) (q (q (w 0xe416286e909a2 0x3ac2818559152e 0x2ef42118435001e 0x9f412382991d92) (w 0x167c20e846705c6 0x13431e80131592 0x1d402c868b0102 0x40d205cc6810182)) (q (w 0x2e4061d03116b6 0x1d402c868b0102 0x304340804d0086 0x47409380c280eb) (w 0x134021868100ea 0x1362bb85008087 0x22042e98a970df9 0x5c781894e80eb)))))) (q (q (q (q (q (w 0xd401682b08103 0xe040408e590086 0x287c56c891d0dba 0xe45998aa31096) (w 0x30ec03c80130062 0xb600b8043006a 0x1faa008c0110889 0x382040c169076e)) (q (w 0x8463080bd1d86 0x2e648e812f0726 0x3063a087d90a21 0x1aec26d81710b6d) (w 0xfcc28e84c90d1e 0x30e0cc813f0b16 0xcda060c0c10179 0x321c0cd84cb0992))) (q (q (w 0xbb2060c0c30182 0x3612060c0c109ba 0x9e2061c2d109ba 0x1ce429081a907fe) (w 0x38459b81f081c3 0x18f43a880510186 0x156c37f82270452 0x2e41d580c10ab2)) (q (w 0x444a581490102 0x2d043ac87e70e42 0x210c4228a7f0f26 0xe5413d883f1072) (w 0x1b1c48e82d115b2 0x30ec009803106ae 0x253c437803500f2 0x10c00b802d0d5e)))) (q (q (q (w 0x89c0b8854e8023 0x1ce424f84db09ba 0x524040858f0c4a 0x253c43780130062) (w 0x2d043c9802d0d5e 0x1b744208815107e 0xd403c80171876 0x138c00840518086)) (q (w 0x30e1f082288183 0x1fac01381950332 0x9e36e88450e42 0x89c53a83f70051) (w 0xb7401383b7062a 0x294437805105b6 0x127c3f78e5702ce 0x253c41f8b410c4a))) (q (q (w 0x1b7442088150d5e 0xc401a80791876 0xb400980c11296 0xac2013c0170086) (w 0x7141848f770696 0x253c01a807902ce 0x10c00b802d0d5e 0x9c1c0801105c6)) (q (w 0x9c271894a804f 0x4600b80430022 0x96469e89e908c5 0x2b6448e40278b32) (w 0x212c4a78a1f0c36 0x30ec5998e6f1872 0x1e400980310072 0xb6008894d006a))))) (q (q (q (q (w 0x1adc25e822b0ba1 0x2bcc09982810ade 0x19a425287010596 0x62c48540438baa) (w 0x30dc4208815164a 0x10c012894f0c32 0x253401a8079005a 0x20aa016c0170022)) (q (w 0x1a2c34384f711a2 0x25c1168acd20aa 0x3dc4f787950d86 0x44009818b0412) (w 0x2e3a016c02d156e 0x3c92021c0430866 0xdc38c4051816e 0x13fc15b40378086))) (q (q (w 0xb601b802d0026 0x50a006c4ff0019 0x4401884771e2a 0xde01680130072) (w 0x1abc01c80b717d5 0x10e00880130062 0x395c4f180cb19f5 0x13740838a551002)) (q (w 0x247416880d309b6 0x944a78c1d1476 0x1e400980310086 0x444a6886f006a) (w 0x10e00b802d1296 0x106c556903101c9 0x13e40218275206e 0xe5401b8891015a)))) (q (q (q (w 0xc416882f5016e 0x202403c80430026 0x1abc04340c18022 0x30601680c109a2) (w 0x1e429b84571afd 0xb9c01b8aaf10ea 0x1abc4918f150072 0x4c01884d11cb2)) (q (w 0x10c00880b717c6 0x385201bc0c1005a 0x222065c37f14fa 0x29472b862b166e) (w 0x218c4918921124a 0x205440287591476 0x210441c87ef1682 0x4c0188c2d107e))) (q (q (w 0x30405b84e1005a 0x444048079004a 0x2b0a01bc043006e 0x253c4a5890b183a) (w 0xb40098031002e 0x10e0088025006e 0x4c01887530071 0x2dc021802d17c6)) (q (w 0x70406540898022 0x2417186c5099e 0x9ec13a8aad14f2 0x13cc27c84d9015a) (w 0x20fc3f785a9081e 0x4c018853d185a 0x2240048079004a 0xdc05b82911022)))))))) (q (q (q (q (q (w 0x440168be30086 0xc440a189488087 0xb43578039006a 0x4402180b7002e) (w 0x425436b86ea806b 0x4c357803917c6 0xd400880b7005a 0x6940eb40898086)) (q (w 0x326c2f985af0296 0x287c400840f0db6 0x11f427980670fde 0x217c29b884d1096) (w 0x271c55786eb10ea 0x2f8c01883b90146 0x4c3578039006e 0xd400880b7005a))) (q (q (w 0x95a033c0890086 0x1e4442583211782 0x193c0f98c550522 0x2dc0098be30062) (w 0xb403389b3006a 0x4402186af0072 0x21e40614089806e 0x16a410e83f1028a)) (q (w 0x93c02c40a58b56 0x239420f806b1802 0x13cc71e80d11d9e 0x210436c853709ee) (w 0x36c19080a50fe2 0x15f416e85590a06 0x212c68e81ed06d6 0x2f8c14887910f4e)))) (q (q (q (w 0x5740ad8035016e 0x257c32a8657212a 0x26cc00980310112 0x1abc01c802d00ce) (w 0x4601b80110086 0x2a62009c48f0489 0x1062016c58f1b96 0x1b0c01140358022)) (q (w 0xcc72f88a08047 0x28aa01bc0170022 0xcc466803b0032 0x6629e80310022) (w 0x20e43c98a0d1321 0xa1c2824043907e 0xe7c29d851e80cf 0x18947b680f08113))) (q (q (w 0x40dc0228c3b002e 0xd2c12680111b22 0x13f2052c6e30012 0x11246df830d1dc2) (w 0x1b4c08980110056 0x294060c0cf0696 0x30e18285c8814b 0x32e0088edf1ae5)) (q (w 0x11ac00480ef1949 0xa5427c80cb09b2 0x32e632806b1592 0x387460a842700cd) (w 0x32e05280cb00cf 0x38651d824d1ed9 0x1814640889d0075 0xc416c80790aba))))) (q (q (q (q (w 0x4426180390066 0x2b2411a8a2a8077 0xe42618d1d143e 0x19c06582d917ea) (w 0x4401980e10062 0x17840af40cb814a 0x21143908a810da6 0x30ec00b83851456)) (q (w 0xda075c0110066 0x29406580d701c2 0x287c4454037849a 0xc416c89b10f22) (w 0xcc1d680110066 0xea052c0310022 0x29945cf403b97ea 0x1edc52a88010b52))) (q (q (w 0x136c26e8005020e 0x185c4df81f501a6 0xeb401d80251226 0x2f8c052885f1222) (w 0xb64289824d006e 0x28ec00880330062 0xee19f80ea800b 0x211c1f181890099)) (q (w 0x16d40f5842313e2 0x299c4268b410b6e 0x2f8c00880390aba 0xdc0128513049a) (w 0x2c0c7b588a8804b 0x16ac2d481c5081e 0x43c36f883f0fde 0x17840128c690a7a)))) (q (q (w 0x144c002803b0e36 0x93401b8be30022 0x347450f8e4e800b 0xcfc01884c305b2) (w 0x2401c8b81016e 0x9601b80110066 0x9403c80170009 0x2e045fa8960800b)) (q (w 0x2dc1c28319057e 0xdc0088033121e 0x23ec51d833f049a 0x70a012c24d000a) (w 0xc405b8edb133e 0xcc00288fb004a 0x1601b824d0022 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,27984879669),(2,16711590040),(3,17114652855),(4,2089179),(5,4169450599999609430057),(6,141304358969575),(7,13825851550),(8,2039995),(9,23576193511987594215571486),(10,981891931754954907),(11,2039893),(12,75264487690050832310665307),(13,8671005645374336860327),(15,228706941853749),(16,1396149973036474387),(17,8523418180336443785369),(19,8671014676765263487151),(20,1787965339641208836),(21,117110136529049),(22,508963388245106738),(23,1080963974247972918),(24,16711598134),(25,16711630906),(26,139654688309416),(27,16712032437),(28,17047691390),(30,11275534473),(31,1824166762401595396),(32,1517749361998979076),(33,209465488400439),(34,136905305038960),(35,1842014031989407748),(36,71637525696214962529476771),(37,14228602938),(39,7646676417475157932903608860508164),(40,27986313307),(42,119695462562491608976392224),(44,13691617436),(45,8670884048183659610267),(46,631420149095897933972839309467),(47,23576857594774246886965252),(48,264946674236677399775751061508),(49,831987588894501762414976270376),(50,222656339492894),(51,100067706298520),(52,8892375605647362031769),(53,120960574726306),(54,855784546662342809),(55,66527702081604),(56,72846562137745039782396073),(58,140754603040955),(60,1785946),(61,7859128224800700661913),(62,1058470170266607778),(63,15503532185),(64,11437395689854680317983),(65,8892375605650314944670),(66,210015244574799),(67,9372067512206847311925),(68,856682920299884805994901094404),(69,9150422829054728962068),(70,1035883995629789225),(71,8043739796121316769940),(72,4685954936511230369817),(73,1071986469458370723),(74,10182981076688318988309),(75,127008828022935),(77,129208120008870),(78,127242468005662085500534803),(79,106663500767381),(80,106663500800149),(81,572017632728244265),(83,75264524561023181555835007),(84,480378468424325676063888949396),(85,7158138430403755819156),(89,4169428081453461594116),(91,1917037),(92,435612941543959399276409743251991731355669),(93,1035928530951544934),(94,10182981046451145187346),(95,873787398689071253),(96,136903493329049),(97,8670929080880995778709),(98,873797844385112213),(99,959373384130732181),(100,959373385405841557),(102,38084041293694983679098910),(106,62126568210473),(108,71939757254721205347827882),(113,152835740360727),(114,65894316337759435909120152),(115,1085481872694739113),(116,100067035119783),(121,106664910143639),(123,127005808156824),(125,129205167120535),(126,8523418196279563821224),(127,15385093523612199698485),(129,1148518522038804630),(132,14021128946825688424489),(133,480374538419152626805233582216),(134,115461787755116711727906910),(136,8781713157804248031390),(144,69825229979703),(145,1116994974384062515),(146,25503285340),(147,873801142919995547),(148,8855392020768249675860),(150,873801142920011931),(154,14462819373070820950046),(155,71031291808899631072706723),(158,4685752247039536824324),(160,463043982922227778551894458421),(161,69826371223643),(163,792373507637423628017304141853),(164,1396172513025081391),(166,130869614444426742494085140),(167,127558852821211),(168,8670820997789681836189),(171,1121513417485787272),(177,66497967581803813602001044),(181,1630372891680661578),(186,210015244476447),(188,124825059142337090847719446),(189,140203236516023),(191,959367338091905177),(192,1747438439814627332),(193,119857237680279),(203,64382458077957500022702242),(206,633898146676459639962121027752),(207,72544183289048721563910228),(209,572019282264178729),(213,1342104577746755623),(215,139650057699387),(216,126034132481866612198375459),(217,1035923583082487973),(218,1769956437951479812),(219,1373639670742876164),(221,1080992561953177711),(227,20871610427),(229,104576031423285595912945741),(231,8892389092256921264297),(232,69825900961833),(233,74961260002882452911833237),(235,188182603630526434778720468996),(236,1783467236833591300),(239,581896200553249285580478816418),(240,1612347497383510054),(241,94569275629730),(242,14094708658021262073887),(243,72846451601416129518985397),(244,117110136447129),(246,1396185707164540963),(247,1823999633479925764),(252,23576045938032805247467550),(253,10847144907794660253730),(254,1805985234970443780),(256,8781695141208057520291),(257,508957339588927529),(261,140754603090107),(264,819750800968704162),(265,1035923583082487970),(266,1035927981128999074),(267,1040448624059105429),(268,140200014946457),(272,224855362748446),(273,15704465500),(274,213860246470686),(275,217708537167902),(276,215509513912350),(279,855785096552456355),(280,8375781190547063382185),(281,1022658461473636684649176801284),(283,1657386792527945775),(284,4337987688260583427149951919310364642023669794),(285,8892402629447102455981),(294,16711999669),(296,628944875251318074295981588650),(302,65893467774016297914032279),(306,4169459615446946004996),(307,1441184319506030617),(310,4685752248139249950724),(312,1751936541212688388),(313,13135477955743474704419),(314,2089167),(315,7527113854721228750996),(316,1787965338231652356),(321,1765453939111026734),(324,8458710699116307389715012967956484),(327,7859159751647963717785),(329,1144041310287544441),(330,1058463023441027221),(333,1720571878760570927),(336,225330175238654026754770034692),(337,1769950939722170372),(343,1769974579893338116),(348,121508719919276),(349,14094924830806597451855),(350,65894058083342404176658583),(352,11216124826914795126824),(353,1148518522240098343),(355,1823994135250616324),(356,6287821823397080312320553704947730),(358,981888633555632283),(362,9408911463508419764407),(373,136904701304985),(376,8633950029289935356063),(377,508967237945360454),(379,216060678782980),(380,14631338077),(382,14463967798669093511201),(383,139652204839033),(384,17046683768),(385,1657386792662163497),(387,12483231802),(395,1787979085415464964),(401,562164749229097570219685738814962668101636),(402,25503285469),(405,846779546430947482),(407,8781690619464139595927),(408,1751970081485447198),(410,71032878246907668078067865),(419,1148548759414038702),(428,115758816687716191296962619),(432,1765453939111059511),(435,14094393464879741657182),(442,9372062984414675451996),(451,129208119943351),(452,1387141124380139545),(462,16175128759),(464,112162871140533),(465,114852638764268242952617988),(466,873802793932513434),(479,970651380404358284346969915438),(480,66527836299302),(482,8892389109849510027427),(483,210015244214303),(484,1720444884227645487),(485,14094708658021262049311),(493,140201558532279),(494,107598382906339412232339474),(495,8670969634170376511647),(500,382843905034723349),(506,7600905337914900496554),(517,1445757743490588722),(523,1459212463857246274),(528,873797844385079445),(530,179225630400578),(534,1711507512082022453),(543,208913316618269),(552,1472723262739357762),(553,139654621692030),(554,419241834279339531873953099711918366670852),(570,7158138430403755843732),(572,58488303677172442841576421726959640580),(576,195719647174733),(591,13578415989046484197455),(592,1657386792527847503),(593,140203706343593),(595,77077802713590415142379695),(597,195720250826793),(607,927846539149631651),(609,139650460467263),(611,2576101250941131395784070798860322),(614,1513271052884099148),(615,7859195780444580020386),(616,136905372278937),(617,131955422773452),(619,108309479440476),(620,14832844973),(623,1801489334609272867),(625,129208119943349),(627,76775607935975732257636522),(628,66800088351750974822719645),(629,8523751527),(634,1892447),(643,50581226299433),(660,59377654865956),(664,918837140468826260),(668,8707921675710759395486),(671,124830741298040616528920658),(675,69293758047160790136698516317545922564),(683,4685936915515315732521),(690,572023680713580623),(691,973128469260990032959909281796),(693,264946674236686412472698241028),(696,13355929156956256428111),(705,8120926267),(707,94569275646117),(733,614054530138126393590352691218),(736,614073272288864169763793993876),(742,70729171052474814881349786),(758,1657386792527913007),(759,115465402853033813605998624),(771,999899734268461207),(783,572017632996999260),(784,7181082669),(785,16175128802),(796,25502244955),(808,75264487690053032475025520),(818,132507192090782),(822,8892375605648435757214),(840,959373935094497432),(848,139654688333993),(853,9372063003112614830206),(858,792359005287501342198269968416),(860,13135135721761327120452),(871,14832050284),(887,1720444883556876335),(901,8121098332),(910,17114382510),(912,3547457),(919,8781695141208057634991),(924,231453774987314),(926,3514715),(929,3252501),(932,3252503),(933,3449113),(935,3186971),(940,3383643),(942,3416411),(945,25501802541),(946,3252519),(950,1148550411634622630),(952,3186987),(957,8670969634170040967327),(964,3449141),(965,69520023853918551547330713),(966,8892402627246200119465),(969,3449143),(972,3383611),(973,229254751731762),(974,999915671146381336),(975,3219787),(985,1085496718383702214),(986,3252549),(990,842270998262923327),(992,3187019),(998,6912581673),(1006,93700901641122298884218921),(1008,11364230279586041364582),(1009,891811692736086165),(1011,3514721),(1012,1324112719359836199),(1013,50581696118816),(1014,66527702040612),(1015,3449189),(1021,3481959),(1024,3416427),(1025,8855491114249071943764),(1026,3481963),(1027,3187055),(1031,62129789435952),(1034,3481969),(1037,227055728476210),(1038,837769596450103320),(1041,102264782921786),(1042,93095110286502003544072242),(1045,846779546229661850),(1050,9445849989301513732216),(1051,100617462005913),(1053,1148520721666203814),(1066,210015244501039),(1072,169328750534697),(1074,8032611661429480801512135193804826),(1080,999907981746692263),(1084,210015244001311),(1090,8892389112050680881339),(1092,1153061708312830135),(1094,17114587310),(1096,486421748662026260),(1098,15503450265),(1106,14295793821),(1108,119861063286980),(1112,12282306713),(1116,130857454854339),(1120,169328482099236),(1122,3121499),(1124,96725281694003295951323168),(1130,140754603040999),(1132,8781695141208057561246),(1134,136355146301549),(1138,100065961246871),(1140,11364311334479701958709),(1142,102266125508775),(1151,136905304703000),(1184,127557644714179),(1210,117111143178393),(1211,3984938123268387938354),(1212,1148547663124029642),(1213,13289054361),(1216,3121509),(1217,1071983720075411625),(1221,1892574),(1222,25502253109),(1223,25502294069),(1225,140203907670242),(1226,104465887043737),(1228,3383607),(1230,1071985919434211494),(1231,50031738937369),(1232,1148548762367156393),(1234,1144046262183723032),(1235,175925887369241),(1238,15168135351),(1239,15772475570),(1240,11437445230550093021225),(1242,991261),(1244,8670965130571285889173),(1245,140203705983135),(1248,72846377854951337586122914),(1249,1085496718383702182),(1250,116560447119414),(1252,62128984391748),(1256,60480320782389),(1257,199018987479114),(1258,1085496718316355754),(1260,1630365194897940522),(1262,1085496718316200105),(1265,195720318345252),(1266,1144014372990345268),(1267,1720444883825385534),(1268,8744815164409612288203),(1269,169328750534692),(1270,136904768299161),(1271,1892502),(1277,1040456322788008085),(1278,1715923141249335328),(1279,508967238280904784),(1283,25502113852),(1286,3383679),(1288,16644735128),(1289,1058467972921188506),(1291,210015244476478),(1294,50031940296729),(1295,3416445),(1298,129207314800794),(1299,486440442910097482),(1301,25502122043),(1303,4464607518428148195369),(1304,1058449279075770522),(1307,195720653889572),(1308,210015244378174),(1312,66527366266918),(1314,3137657),(1315,69827109437495),(1317,3449209),(1319,14765695181),(1321,202867479502933),(1322,3416421),(1323,69827109437534),(1324,3416373),(1325,210015244394575),(1326,2629941),(1329,13020618931),(1330,178126521458757),(1332,1058448729051619482),(1333,140754603008187),(1336,8892402627248079167657),(1342,9408920470160737034395),(1343,414364154624098340),(1345,16711606441),(1346,129205905408183),(1350,23892639749),(1351,8855274923878597394524),(1352,71939794188723605458084010),(1356,25502294075),(1361,210015244501047),(1362,25502113845),(1363,1148547113099509926),(1366,140201558532283),(1367,572017633064091710),(1369,3407993),(1370,136351522422845),(1373,945879890288464348213743673399),(1374,1085495069049110735),(1376,25636626463),(1379,76773726363573865208463530),(1380,15772180658),(1382,127008827957397),(1383,104575551794423932041486355),(1386,108205871442513919176663110),(1388,25502122037),(1392,116560447348790),(1394,11476992165),(1396,175924880646176),(1397,9150639029328660070468),(1398,842274297670394025),(1399,3113037),(1400,25502244924),(1402,108208232837426736717086790),(1405,14967070894),(1406,1396148323769294870),(1408,1612358492768493606),(1410,179225630400581),(1414,210563725279268),(1415,4685954936511364825120),(1416,1053968769662468258),(1418,71939757254720105903128732),(1420,195728505659460),(1424,1720444884228071518),(1426,1657386792662171689),(1427,11946778787),(1428,1657386792527724585),(1435,1612349146650828835),(1436,70125040229095723492491428),(1439,11216124833512066236456),(1440,3449191),(1441,1144046262184214612),(1443,13208364209366475661353),(1444,210015244656687),(1445,572019282264277054),(1447,140203773485214),(1449,1076430136104435772),(1450,572015983461122086),(1454,1603340847884443689),(1459,7583735849),(1461,208923316928604),(1462,1387141674270367780),(1463,1144050660901961848),(1464,7748766889280406446539157539741799),(1469,136904701305001),(1471,1121528264114110616),(1474,3121273),(1475,8120926268),(1476,8121057372),(1480,855787295844245658),(1483,38387564232380472663433271),(1487,1630365194897940554),(1492,210015244632123),(1497,175929175818285),(1500,23891632164),(1501,569483248557709473859642834972),(1503,17181909223),(1511,9150512907099087233144),(1512,15168102581),(1515,70729097265500169176367258),(1516,202317723713616),(1518,126455917600820),(1520,3984960623671788322857),(1521,15705358435),(1524,14899732639),(1525,69826236866615),(1527,140204444623079),(1530,17114800369),(1532,14832795821),(1539,13135541006139734458404),(1542,196819964190758),(1547,126454038732902),(1551,229255422951492),(1554,1720444883825385566),(1557,1044949475913965721),(1558,25502253147),(1562,8670825501939333480623),(1565,14631469149),(1566,27985240141),(1569,210015244181535),(1570,14094708658021262049327),(1572,25501802525),(1573,132507057873052),(1574,1004406083547447455),(1579,1040440927007817886),(1584,175926021685273),(1586,15772065955),(1588,16108044397),(1589,195720318378052),(1593,25300549661),(1599,210015244501051),(1600,1720477324451766366),(1603,1585318752055590937),(1608,8892402629444485013660),(1610,1071985918628880557),(1613,3113005),(1616,1071985916682657955),(1617,175925820317744),(1621,136354072559709),(1625,229255087276082),(1635,69825297080345),(1640,855785096552530073),(1641,1144041864204927194),(1644,14899667097),(1646,15503646873),(1650,571989591826178073),(1655,14093884491596361588791),(1657,128657827389637),(1662,25501851677),(1665,1720444884228071486),(1672,228706942304318),(1673,1117014763647205430),(1675,136355146301539),(1682,9372026982009962094644),(1683,128654940856372),(1685,50581494734889),(1686,9150639029325103300719),(1691,52178243255081260602010120081843200026),(1694,1062978720179380399),(1696,1116958684661334040),(1697,113812272791734),(1700,59377587773466),(1702,8670969634721742938284),(1704,25501851693),(1707,175930383753241),(1708,195719982325801),(1709,69825162862617),(1711,1342130966160039973),(1713,810733705035440277),(1720,15772082339),(1722,1441185969578876953),(1723,1441221703706779673),(1726,14765695045),(1733,14295400541),(1736,16712081592),(1739,1387141674135920659),(1746,1896074820777844772),(1751,96722551828111107021045792),(1755,855786745484386458),(1761,25502122029),(1762,15385080012813586153514),(1776,210015244656719),(1778,1486237360290619461),(1779,71335294344894647226482863),(1780,119860593516741),(1789,414364154624098324),(1791,72544035516921255206125620),(1793,175926021627952),(1796,9408897926320587399322),(1801,1396149973036736550),(1803,23891640325),(1804,16175161575),(1812,15906611389),(1822,120960574726297),(1826,124808798503109),(1827,1144034165945254038),(1831,25502253115),(1832,7248191529),(1834,136904768413849),(1837,25502064669),(1839,954863182198333499),(1841,1387141674270367764),(1846,175925820317721),(1847,210015244476471),(1852,11806753976772442914868),(1861,486442642000461874),(1863,102266796671027),(1865,69825297350715),(1866,69826236891195),(1868,69826371223611),(1869,13356212885382383886434),(1870,1144046262183952436),(1872,572016532612939831),(1873,1144016572014460980),(1874,1873567271356948535),(1875,11216124826914795118632),(1877,106663500832919),(1881,1818831),(1886,119860459299015),(1887,62129319673903),(1890,1414162722144469018),(1894,819742003801809045),(1901,69826236604441),(1903,121508719968428),(1904,121508719968421),(1908,855784546461098137),(1914,10182981076687983411221),(1915,60480320667690),(1916,614082641722238621718240624804),(1917,8486457129394896838751),(1921,25502294107),(1928,8523224525002509721750),(1932,1148548761762881719),(1933,17114652846),(1935,9408879910273146044591),(1938,27985281115),(1941,855784546662473897),(1944,1040432131384615062),(1946,1040435979809628329),(1951,96721887745345894692323388),(1952,9445818463005819003055),(1953,15504007351),(1954,8121098293),(1963,1612347497383387183),(1966,842270998262964375),(1971,986394983572717723),(1981,1144050657008746559),(1987,873798943896707223),(1989,1053968770869780564),(1991,96722551909212737309032510),(2000,1144046262184001594),(2001,9372026979811342057640),(2007,1062978719843868847),(2013,139648178307193),(2019,208923317321788),(2023,116560715784250),(2031,139654083887213),(2038,8670956115124821647541),(2039,8707921659766834151599),(2044,8670969634721742938274),(2052,14094370921041806483550),(2061,15503630499),(2069,131951596871792),(2071,14020606462196490043484),(2072,13020651699),(2075,16711491737),(2079,68310876637340193592213667),(2084,846777347407683748),(2088,1035930177400258623),(2093,1657386792662163504),(2094,126458065264742),(2096,15168192695),(2098,12483723325),(2099,208919693000796),(2117,569511057762752311693304676501),(2118,128657088397405),(2119,131955623329885),(2125,106663500783767),(2131,139654688800937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475392 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67a012c00900f1 0x1481b80370022 0x140608017049a 0x16002834b1b22) (w 0x39e201acbf5006a 0xc4747840b010e 0xe401a84d10d42 0xd6008800517ea)) (q (w 0x2a0c01c8011014d 0x156400f879c806f 0x1e9c4258d7718fe 0x1401b891d0002) (w 0xe400b80110066 0x440198005035e 0x209200fc03517de 0x4409440358f12))) (q (q (w 0xde5418005003e 0x39540ab844312f5 0x298c2118ad48077 0x13e434887e31ac6) (w 0x163c4e4840f114a 0x9d41ed803b151e 0x14f4503883f1682 0x7c7d1800900f2)) (q (w 0x142d9801120ca 0x3c7a01bc0371506 0x3d40078a630ca2 0x14042818437086a) (w 0x7c008800902f6 0x1346728038809b 0x23fc4928b7b1226 0x14008803312c2)))) (q (q (q (w 0x1412026c037003e 0x418421a809b065a 0x2dfa043c599135e 0x26e00f82eb16f6) (w 0xcc7c780010f4d 0xec00289210022 0x4401c809b20a2 0x29743f04039806e)) (q (w 0x23ec0cd8a831b5e 0xcc49083830076 0x13401b80050022 0x1ea201cc039000e) (w 0xbac5bd8f3f006a 0x24744a582d30706 0xcc01b804d0072 0xd600b80050022))) (q (q (w 0xcc0d7801f214d 0x141201bc0050022 0x36c15a84f91672 0x2bf465180ad03d6) (w 0xbec0e283ad1c26 0xcc4f68e7913d6 0x179c01a8e8f0062 0x1c8441f87930f12)) (q (w 0x2403c8a07108a 0x4401b800520ca 0xbec04080b88073 0x1c8401c8e5f123a) (w 0x20fc42287890f26 0x5c832853d140e 0x1401a8e8f0062 0xcc01b800900f2))))) (q (q (q (q (w 0x80c48540398022 0x5c29e894f123a 0xcc1d6801f000a 0x1e401a80310022) (w 0x5e01c80370012 0x135a006c00d177d 0x2b448784f90b1e 0x14f46fd80450406)) (q (w 0x7c00c8dff20ca 0xeb400480791d1e 0x5c00680110066 0xe401a8031006e) (w 0x362298005800a 0xce2008c6c90601 0x5e17481bd097e 0x2ac7b3812d1c8d))) (q (q (w 0x5e4d682e9002e 0x660028a1d1201 0xa3c03d83a11dc1 0x1c200fc9750926) (w 0x2aa018c259079e 0x6340c485351372 0x167c64a8b148067 0xde110880c806b)) (q (w 0xe6306805b0c15 0xdfa01dc40f183d 0x1167ae8377059a 0x173412f80530305) (w 0x84c2e28346809b 0xf4c19c86c5037a 0x15c4066405b85d2 0x21043f58805052e)))) (q (q (q (w 0x240436d8ef70336 0x25a446e89631956 0x1400480790dca 0x20fc52586c9156a) (w 0x3c0b280b7185a 0x1e478c863d0cde 0x81c1ab83130012 0xccc1a0833b0672)) (q (w 0x223400282e907a6 0x2c4402e801480f7 0x7fc2e6807b14fa 0x2419c805b040e) (w 0x97202dc3d305d2 0x2baa026c5cd009a 0x2c9c022405d800a 0x241e9805b009a))) (q (q (w 0x8c4267404585d2 0x321c4a884c501ca 0x32ac79287e50a1a 0x92c03c88dd1202) (w 0x3c6407685591076 0x26b407984050556 0xaf412a82a705d2 0x114004807707a6)) (q (w 0xbe4111404d800a 0x3cc4d68405009a 0xf4c00482bd04aa 0x52026c04500ee) (w 0xddc1bf8b1102a6 0xce408182a7041e 0x240228073009a 0x30b200ac3d305d2)))))) (q (q (q (q (q (w 0x644a24045816e 0x1bfc78c83ab009b 0x16e002800900f2 0x2450f8cab0db9) (w 0x9e43c0407b800a 0x136c43081cd0582 0xfcc57484790a36 0xe242ac83af14fe)) (q (w 0x16c00c819b1b2e 0x220c34680791202 0x1e2403d87e50f4e 0x1b7441c8759107e) (w 0x198c55a80091956 0x66002892705a6 0xf6c4ca8d2b124d 0x141448a842b1956))) (q (q (w 0x1400480ed1162 0x7e00f8e3c80b7 0x3c6416a81511119 0x223437a8c348103) (w 0x66c18b80548137 0x230422a81cd03aa 0x220c55a89270a0e 0x136c26e84d50d7e)) (q (w 0x3a052c005126e 0x9e2cc8027157a 0x6c203840301cd 0x96415980d90c26) (w 0x24556800f0dfe 0xdfa00dc6631376 0x964361859f024e 0x2ab4007801b1942)))) (q (q (q (w 0x1aa4353802704ea 0x26ec10580810d4a 0x6e62586630012 0x31c040c6cf09ed) (w 0x29e2d0859f0c2a 0x147228c2b1421 0x16841598215014e 0x20450840a78c02)) (q (w 0x1bd4281909b1d9a 0x167c2d08615014e 0x2402053c005001e 0x39b4062811508ea) (w 0x32ac49b80a51a92 0x4ec05389450a7e 0x167c2d086c30b1a 0x1c8441f87891072))) (q (q (w 0x1e430a8c2d108a 0x2aa053c0050012 0x249c062830f02a6 0x161c36489151ca2) (w 0xf6407980710566 0x30b441f8a4b014e 0x198c00480790d1a 0x18cc3188c4b0c2a)) (q (w 0x167c2d086c30036 0x1a9c35486a50c02 0x140a038c005001e 0x140a053ceab0aea) (w 0x15cc37f8d4301e6 0x16842cf80a700e2 0x1ada038c6630036 0x141408584410886))))) (q (q (q (q (w 0x1bec37c888d054a 0x167c2d0866300e2 0x2842053cc4b0d86 0x29c27b80b9800a) (w 0x1b0c62580ab02aa 0x132053c59f0b42 0x1bc60b404d800a 0x13450888a9081e)) (q (w 0x2403c80a72136 0x16842cf86310c2a 0x1c437d83ab0036 0x2842037c0050cc6) (w 0x167c03780c7017e 0x1be0028c4b0b42 0x134038cb851859 0x25147368936809b))) (q (q (w 0x2074792850f0f4e 0x140048079009a 0x29e5e88018809b 0x1bc29e8b89128a) (w 0x1e430a801b009a 0x1e2026c0050012 0x2512037c00900e2 0x2fe002801b00b6)) (q (w 0x135405281e912a1 0x2fc3ee853f122a 0x21143c487930e42 0x30b42c7883f1072) (w 0x1bc4a289631956 0x2403c868d009a 0x6c625813b0c2a 0x23b44ea404d800a)))) (q (q (q (w 0x235435289e91386 0x24319801b009a 0x1362cc876c8037 0x84444688710dfd) (w 0x15c75e87b30bb2 0x13447682a70372 0x198c2cc860d0012 0x2a9a026c01b12f2)) (q (w 0x315c0138f191382 0x24c69e89bb111a 0x6c3318009009a 0x10ac5f4800e804f) (w 0x198c44686ff0e3a 0x13cc84d8a10809b 0x121c7a086f50a06 0x167c6f484730916))) (q (q (w 0x241ea8faf1fde 0x6c33180730222 0x2fe002804d00ee 0x29041e084ad077d) (w 0x7cc1cc87e7036a 0x2e1c418862f0c5a 0x21ac49f89091256 0x3062c186c91712)) (q (w 0x251448a81c70fb9 0xa2c29e80c1000a 0x2429e80788183 0x1b244748944818b) (w 0x419c41f87891496 0x160c48d40c7800a 0x31e00280c7124e 0x32e287858311e9))))))) (q (q (q (q (q (q (w 0x1364359843b099d 0x167c26282b5150a 0x29c64389a700d6 0x21143f387211422) (w 0x240451583851086 0x1cc08880cb128a 0x31c4ca80770036 0x1bfc2ac80c1018a)) (q (w 0x1e43318027009a 0x1405f868d0012 0x1cf442186dc814f 0x2840478c3b0a3e) (w 0x167c22b8e09022a 0x183430783810d86 0x156405382591522 0x1cc08880bf0dfe))) (q (q (w 0x2403c804d00ee 0x147a026c01b0cc6 0x45436e8457118a 0x96470483810c1e) (w 0x2403c888d0136 0x1bfc7598aac80e7 0x82c1718073011f 0x198c00d80091956)) (q (w 0x156404740a1800a 0x2842050c6630142 0x254426a853f1162 0x28ac41c89630b1e) (w 0xc2a053c005128a 0xcec17090490186 0x39b426c8edf126e 0x7a4632890100d6)))) (q (q (q (w 0x28ac4228721014e 0x2840028cab128a 0x24026802700f2 0x3c64018888c8143) (w 0x152018c04d0cc6 0x75405283170332 0xb445b68739039a 0x258c2c78883126e)) (q (w 0x1b7441f8789124e 0x6202ac005156a 0x154018894500b6 0x28455a807b0f4e) (w 0x2403c868d1956 0x14026821b004e 0x419429e8b868033 0x13202ac00900f2))) (q (q (w 0x14f4515882303d2 0x1e43648829143e 0x28ac7e780190012 0x1b244148a1f0a7a) (w 0x15400c800900f2 0x12b432f404d8032 0xc5c0fa8b371482 0x20bc3fd879b0292)) (q (w 0x15636488271332 0x154167809b011d 0x18b401f81d91016 0xe641cb886317ba) (w 0x1b942f58381072a 0x281c50f800900f2 0x2403c8a1f185a 0x16e552891880ab))))) (q (q (q (q (w 0x16c02a8aa51241 0x2acc0048079143e 0x82c00c80270d1a 0x66331804d0062) (w 0x9d403584a7001d 0x1ca013c9bb0126 0xb8c55686ff0ab2 0x82c13a80091876)) (q (w 0x64331801b009a 0x198c0268019004e 0x26046ac40098036 0x215411240199b86) (w 0xf7c019401b9582 0x3a013c77b0262 0x28944158a130066 0x4ac01a8f668063))) (q (q (w 0x3fb41d080308067 0x2fe4019853508d2 0xd617181e7078a 0xae450990310061) (w 0xc67fc803317f2 0x4ac1be8e291a99 0x324412d82ef0476 0xe92026c5a10126)) (q (w 0xc45fc82b91426 0xd40268ff90066 0x19945fc80268063 0xf14171803103ce) (w 0x3d9c2108474804f 0xb8c1e28027110a 0x3d9c81887bc804f 0x221480486ed04b2)))) (q (q (q (w 0x2d4a019c55915f6 0xcc66c80311ef6 0x2ad436e8839141a 0x15240048301004e) (w 0xf92013c00512a2 0x26466c811f02ca 0x60439c882b0e9e 0x163c08a82e31722)) (q (w 0x249c1c0839715de 0x2b6436e8e5b0a3a 0x21344258a1f0eba 0x13541ab85491106) (w 0xc600283010aba 0xc040188e6f1a25 0x5044934031800a 0x24dc1d582e9132a))) (q (q (w 0x15741ab8e6f0dda 0x25ea019c00500f2 0x20ac2bb83e5097a 0x4541718b91189a) (w 0x1b7428e89270702 0x212c50f875d15b2 0x13542ae80310066 0x1524180802700f2)) (q (w 0x38644b180091422 0xd6a013c00512a2 0x48c3ee83ef1d4e 0x1e4c3cc87210efa) (w 0x20e4422822519b2 0x15642c08563107e 0xe1451584af0cb6 0x25141ba8e930766)))))) (q (q (q (q (q (w 0x284470c8963004e 0x1a344a883010a92 0x40fa013c0050012 0x144b1403183b6) (w 0xd600289008067 0x2542026c005124d 0x143834055800a 0x1ae002870280b7)) (q (w 0x24da039c00512d9 0x144b4407b800a 0x2660028882811f 0xd4a04dc0051229) (w 0x146a040a1800a 0x29e0028ef8814b 0x2ad205fc00516dd 0x147bd40c1800a))) (q (q (w 0x31600287dc8187 0x2372063c005179d 0x1441a40cb800a 0x22e002808a819b) (w 0x345a069c0050d55 0x142dd40d7800a 0x386002812281b3 0x14fa072c0050b81)) (q (w 0x140e940e7800a 0x160028d2c81d7 0x83c2cd80f30671 0x1e2076c6c30b3a) (w 0xba41fa40ef8a6a 0x3d6177813681e3 0x75a02bc05704ed 0xcf43c5401d803a)))) (q (q (q (w 0x41626a81ca8207 0x334a034c07f00d1 0xac0334107829e 0x19e70b85668057) (w 0x1e2085c46900f1 0x15a403c410f88e2 0x44e23780788223 0x1e208ec56d00f1)) (q (w 0x4ac03c411f8262 0x4a629580788247 0x1e2095c55300f1 0x3d9c03c412d8aa2) (w 0x4c62978078825f 0x1e2099c52d00f1 0x144c09c40798a66 0x4e62898554826f))) (q (q (w 0x1a201cc0930071 0xcec0ef406999ba 0x20dc15689948127 0x9400480448277) (w 0x506102866c808b 0x181a034c5d700d1 0x1842914145911a 0x1afc16f819102da)) (q (w 0xfac1f682630486 0xec408d835f06ba 0x20a450f80448237 0x2dc03840458d92) (w 0x5460268025029f 0x134012853d0e15 0x5460a88009124a 0xcf47c38f110045))))) (q (q (q (q (w 0x8e2ce859b05c2 0x17a0abc9fb0c45 0x1ea0acc199032a 0x4da0adc04d1cc6) (w 0x1a405c4137830e 0x3a0afc4e102bb 0x8a208ec11d0222 0x195c0b0cac11472)) (q (w 0x115c09941658dd6 0xc1c00a807a82cf 0xa5c009416985a2 0x298c075908a8027) (w 0x5b6097813081d7 0x113424884b509a5 0x25d4217898b007a 0x44c305403d89e6))) (q (q (w 0x1654137801c82df 0x1620b8c5a90b62 0x5ce305823b0216 0x5be2cc867502dd) (w 0x5ee624854d13f9 0xdf209ac64d0269 0x5f6361859f025e 0x8020c1c0011d49)) (q (w 0x167c30541858b3a 0x32440974187821e 0x25da0c3c123030e 0x167c0cb41898a86) (w 0x117a0c5c6c30b42 0x6362fb85f30caa 0x26820c7c1130265 0x64e4c58f1b0cfe)))) (q (q (q (w 0x8a20cac3b50505 0x8405e41978abe 0x67e2ae8a56817b 0x140a0d4c40f18d5) (w 0x10ac00b80ab026e 0x2b2414a8a8501e6 0x33cc098401785c2 0xac362413780f2)) (q (w 0x4e00989d88373 0x246209bc13709f5 0x19920decd25148e 0x1e40c3c187023e) (w 0x66404a41bf8216 0x66603f809a812b 0x4a0e1c7710301 0x340c32084a102ee))) (q (q (w 0xdc32e40139642 0xfc459f83ec806f 0x72e217899c82ef 0x72a0e9c0c30dd5) (w 0x1e0c0bb40e981d2 0x2e20e5c06502b2 0x39bc49641d799ba 0x15842b181ca83bf)) (q (w 0x79e458809a8397 0x77e522850b03bd 0x28ba0f5c233044d 0x252c4858f8b1006) (w 0x27c02b8bd683e3 0x156c0cb409f91ca 0x5ac2ac8166832f 0xb44659416b9642)))))))) (q (q (q (q (q (q (q (w 0x7fe49a892512c2 0x41e2ef8599020d 0x63c098811f001d 0x20da08fc11d001f) (w 0x24b209dc13b0366 0x65c044418f83e2 0x137415182a100c2 0x195452b406189b6)) (q (w 0x43c0b640898ac2 0x30c136416d8266 0x6ce03d83010132 0x61e0918c4b030d) (w 0x151a0b4c2d302d1 0x1d8c62480851582 0x209c50f87fb141a 0x252c3648829105e))) (q (q (w 0x254a0f8c86f02ba 0x142c48e81f1008a 0x57e0af805483e3 0x79c0e9420183e2) (w 0x804019800516ba 0x1fbc01380cb0602 0x143401a8839141a 0x1542a48ad9107e)) (q (w 0x6220f3c1f1009a 0x35c0f3802502d2 0x13402a80270196 0x3d144a741e783e2) (w 0x7c6285891d03ce 0x8a409a8a5b17b1 0xe6c0ea8da4826b 0x35c0b4881a8403)))) (q (q (q (w 0xd45b381988407 0x1cc02a804d0a1a 0x5320ccc1f103ce 0xf7406c8191022e) (w 0x17b444882d7093e 0x28dc0e683e90182 0x21143f78b41102a 0x1b64209883f1082)) (q (w 0x163c312804d1392 0x15401285430066 0x7c40cc80bf00e6 0xf9c2f7414d83ce) (w 0x18e45c38855006e 0x14f42ae819f142e 0x20c43f38829143e 0x1b244138a0d1582))) (q (q (w 0x6461c380b6806f 0x59419883bb0471 0x295449186b90112 0x209c5068ac11002) (w 0x2e242a68181036a 0x287c64d8aef10c6 0x3a044c6c91052 0x198439788d9189a)) (q (w 0x301c0e480890b32 0xba44828a550bae 0x1ed436d83810a6e 0x326c5c4854d03b2) (w 0x20a450f8aef10c6 0x3a8c01b81910d92 0x16cc0a684e1035e 0x17da0b2c9251252))))) (q (q (q (q (w 0x69440d818d0a2a 0x743e08003034e 0x2bc4240814b0302 0x349c05b81251772) (w 0x59410d89dd1246 0x295450f88011936 0x218c3648829104e 0x4d2001c9251252)) (q (w 0x2d240b2c175036a 0x287c43185451936 0x283441788151052 0xe1c4914175904e) (w 0x52c0ba906502d6 0x287c4008a0d0db6 0x1b2429b8829104e 0x24a400186250e16))) (q (q (w 0x24a42d980368007 0x5cc095800e806f 0x19741458c451d1e 0x18b42cc8181100e) (w 0x16cc30a80b70c3a 0x18f40a68999141a 0x349c625803882e7 0xa2c08f41758b1a)) (q (w 0x12040da81610112 0x4194098812302ea 0x2e2436d8e4f0a6e 0x31cc2ac863d02e6) (w 0x2a8c0f686eb1472 0x249401b89e51936 0xc48c892910c6 0x28344148a1f14aa)))) (q (q (q (w 0x241436488271332 0x2ca42bd8aa2806f 0x283401b86250e16 0x1b244178827102a) (w 0xc48c8929120a 0xa740d681fa806f 0x140c06d8321063a 0x1bac01f85590ece)) (q (w 0x28344cc8c9b1546 0x1b244148827143e 0x246449488630b66 0xdc10d800313ca) (w 0x120400e85aa807f 0x246c098812302ea 0x2e241398e4f0a6e 0x28e42ac863d02e6))) (q (q (w 0x266464d8aa30dd6 0x31cc52a8a1f141a 0x218c3648829104e 0xfc4f289251232) (w 0xdc10d80031252 0xc7c3738ace807f 0x1d9423087e90636 0x4d4113879f05ee)) (q (w 0x1aec35e85930796 0x9ac5dc87ed0d26 0x1d7452a862504de 0x266441788151052) (w 0x1b244138a0d0792 0x15140b2870b0a8a 0xf2441788150aca 0x1b6c0a58827141a)))))) (q (q (q (q (q (w 0x18943648829143e 0x12402c40898e16 0x43c091812f0072 0x4cc098800f0216) (w 0x1bac2ac85990c7a 0xee455181bd20ca 0x287c50686db0112 0x1b2429b8829104e)) (q (w 0xfc34686250e16 0xc48c80370436 0x2a92001c8631252 0x3e3648829143e) (w 0x296408440378006 0x1b244148a1f14aa 0x4945668d8a8073 0xfe70c862313de))) (q (q (w 0xfa024c07f2055 0x2263648829143e 0x47206dc2f118ad 0x10bc4f780970282) (w 0x25e2ec86231316 0x166433085d70339 0x42e30a80b70213 0x244a044c0890299)) (q (w 0xc0a680890072 0xe401b80968073 0x2260b78538806f 0x3d1401c80370091) (w 0x3c01240038006 0x274a001c00302a2 0x9bc2d5400f8c7a 0x2e1a01bc62f0db6)))) (q (q (q (w 0x1941cc8783028e 0x163c15d829b0512 0x31cc0db81768073 0x1c8401c8879077a) (w 0x295450f80371066 0xa6c4148c3d0b1e 0x209c506882f0ff6 0x189407f40398d92)) (q (w 0x18c40df404983fe 0x152c5c440ff825a 0x26d414441238c5a 0x163c01b8ac10267) (w 0x1fec4148a1f14aa 0x1b244138a0d105e 0xdfc1d5804e826b 0xe5453482591272))) (q (q (w 0x4744148001128e 0x1e4098810f2062 0x251c29b853d030e 0x31240918ad9085a) (w 0x2a3409a89290002 0x1b244148a55143e 0x13e001814d09c2 0x48448780bb1261)) (q (w 0x25941ca8b87011a 0x13e001804f1242 0x287c3b18c490a8d 0x342c782bb1582) (w 0x283441787fb1d3a 0x20a452a8a8d104e 0x1e6001804f0d92 0x2eec07881e51261))))) (q (q (q (q (w 0x47c03b828b04b2 0x14dc1c0816b12be 0x3c0c6f08fa10db6 0x1d8c62486250e16) (w 0x1e44b081230002 0x287c4008a0d1332 0x3a743648829104e 0x13e001804f001a)) (q (w 0xb0c6064077808a 0xba416a863d169e 0x6c414f824880f3 0x7340fa8b370636) (w 0x12449a86bf062e 0x7bc1c0877900f2 0x3c0c81786dd03b2 0x20bc3fd853d0246))) (q (q (w 0xdc00088271332 0x287c21f858f14aa 0x54401286c91052 0x13c01280510bd6) (w 0x1b244148a55151a 0x88a024c00300ee 0x14f438589610012 0xc02780250092)) (q (w 0x153405a8dfa8007 0xaba024c38b05a6 0x1fbc033404f8c5e 0x14a441f80af03aa) (w 0x12402786db0116 0x134183838b0132 0x1e6409f8d368093 0x153441c8dfb14fe)))) (q (q (q (w 0xb4c317804f1892 0x4fc77a404f8716 0x357c39c87991d8a 0x22c294883f1072) (w 0x1de4024804f0db6 0x89c03282290e86 0x212c15d829b078e 0xb4c000838b0fee)) (q (w 0x163c0268099060e 0xf1c0e681f88093 0x14a415d8b010536 0x60c5f087f71096) (w 0x163c16980010716 0x212c0d58dc4809f 0x13a028cc2516aa 0xc1c024861d0c9e))) (q (q (w 0x31240da4049809a 0x1ad2027c76315de 0x5ec42284c50e42 0x8a431e8181009e) (w 0x1bbc374801b02b2 0x18bc30a8ac1010a 0x6cc0e5401b8c5a 0x1c841d580c70536)) (q (w 0x20fc4228db71682 0x44c56c80592062 0x3bc29b812b021e 0x157407f81870262) (w 0x18bc316801b0ab2 0x6e34683010132 0x30c01a82e91dd1 0x2324701819b0756))))))) (q (q (q (q (q (q (w 0xa6c112877d0582 0x21140ea8b410e42 0x2634294809b107e 0x214560801b1ca2) (w 0x2f200dc68d0602 0x1ec061815b18c2 0x1d1408f818714d2 0x2b640fe85370a7a)) (q (w 0x1c843b18aef1892 0x214c3c48793143e 0x138400d884d1096 0x6e060804d0132) (w 0x283414d84c71849 0x20fc41c81cd1682 0x14a431089d11dee 0x23c002805d131a))) (q (q (w 0x1241ab801b0196 0x1340a684e10066 0x6e00180c10602 0x4f405280210591) (w 0x1e443d384af1aea 0x45d483b318fe 0x6560809905a6 0x61445c80ed01b5)) (q (w 0xeac31e8a710f1a 0x2a8c37686e900f6 0x394404d84f50bb2 0x41838e190196) (w 0x1ac00d8301009a 0x386404740218006 0x82024ca1f15e2 0x30400d80491096)))) (q (q (q (w 0x32a00dc06b0006 0x41c04740219c32 0x2d9c04d80010026 0x28344208805102a) (w 0x263c41f82011072 0xc043128529039a 0x2fc060804d00e6 0x2322000c0030036)) (q (w 0x1cfc0608891012a 0x73418b82710f02 0x138410085ab0956 0x1374047868d0132) (w 0x1340b48e8b09b6 0x9429e80090196 0x20fc42287210fde 0x53400480d7024a))) (q (q (w 0xc00080250a7a 0xc5c15088648027 0xc1a00dc2d31d16 0x3afc24f801b00ea) (w 0x189429e80990b1e 0x210440a883f1682 0x9478188390f32 0x2354019401b8bd6)) (q (w 0x6e02d80730036 0x2542c584cb082d 0xa8c39f87b1032e 0x224426e84db04e2) (w 0x5a41018c6b046e 0x36940e6801b011e 0x53427082010182 0x189429e804d0132))))) (q (q (q (q (w 0x205441f87ef1072 0x3c0c42187e71082 0x4012801300e6 0x4ac02c40018006) (w 0x17c429b81668007 0x4e50f88010db2 0x287c67e83c70511 0x12602d80748037)) (q (w 0xe2026c2f50001 0x24fc43589470d1a 0xa5405b404f9f42 0x13dc2798e4f0836) (w 0x2e1c4148537143e 0x17600083850d92 0x24c0558153074d 0x35c414a818b01e6))) (q (q (w 0xcec1708ac90d8a 0x393c05b80678002 0x1b244148a1f009e 0x4ec0bf40778436) (w 0x17441140798002 0x6a02ec07700f2 0x209c506882f0ff6 0x1b244148a1f1aa2)) (q (w 0x2160968a4e80ef 0x120c0da82fd01a5 0x393c1f583ed1766 0x287c5068721151a) (w 0x20cc639853714aa 0x1b242c18829104e 0x41c2805d0986 0x4ca027c21b009e)))) (q (q (q (w 0x251c4848d591886 0x20bc3fd893f1256 0x29545468827141a 0x6a045c6c91052) (w 0x17a00dca1f1aa2 0xf1c16c8c450ac2 0x24c4086812319fa 0x1fec50f8d510036)) (q (w 0x209c4cc8a0d105e 0x1b244148a55151a 0x6d425683608037 0x33f46ac8b471362) (w 0x2bd42c782d90246 0x6c4b28939122e 0x20bc3fd8a1f0116 0x295454688271332))) (q (q (w 0x17402786c91052 0x2a3403b905c8037 0x12c364882914aa 0x142c5a1404f8036) (w 0x6c02782fe80bb 0x2027c0450037 0x14f45b5405f8432 0x943648829143e)) (q (w 0x6e027801b00ef 0x3204149404f873a 0x156441c80e5141a 0xfc034802b01ee) (w 0x6c027898b02ae 0x57400d402b8002 0x28407e402b8056 0x264c0348193007f)))))) (q (q (q (q (q (w 0x4027802b0036 0x3362015c01b02ba 0x3d0c362404f8222 0x1f2045c00105c2) (w 0x19cc4c181850852 0x1f600085df0b32 0x6e4046c08b0035 0x24e000801b0b32)) (q (w 0x26645b58abb1389 0x20a44138a1f141a 0xac006804b0d92 0x10bc0498599011a) (w 0x29141b3404b8036 0xac00d898b0ab2 0xac006804b011a 0x200dc02b00ee))) (q (q (w 0x25c01f402b97a2 0xfe000862300d2 0x269200fc01f0001 0x514199404b8a1e) (w 0x9d41ed822f1e56 0x252a034c00105c2 0x86c437803900fe 0x3d203bc00103d2)) (q (w 0x1da046c00103b6 0x7a417f868d0a16 0x4bc02b40778002 0x106c02c853103ba) (w 0x38f427c812b025a 0x12fa049c001019e 0x5746688103009e 0xcf400d809305c6)))) (q (q (q (w 0xf44036404f8002 0x3bec551406d8106 0x1b244138a0d15c2 0x6c049804f02ba) (w 0xcd4111404f80ee 0x14f4000833d0036 0x175c011806c8107 0x400d80830047)) (q (w 0x55451881e280db 0xe8409c853100a6 0x25d429b841f024a 0x14e00080cf09ee) (w 0x6c3648829143e 0x1dc027806d03be 0xbfc0298092809f 0x13c0088829143e))) (q (q (w 0x2008c0770036 0x33c04040238046 0x114008404f8002 0x14e19d80008023) (w 0x2036c2e30001 0x3440004077819e 0x20e63280008103 0x204ac3a10001)) (q (w 0x25d400040979e6a 0x2d67988000815f 0x2053c0a70001 0x38f400040bb8a62) (w 0x3060e78000817b 0x7202bc0570001 0xcac000401d809a 0x3260648000819f))))) (q (q (q (q (w 0x2068c1e90001 0x406c00040d381ca 0x3964fd800081b7 0x2076c4e30001) (w 0xc400040ef852a 0x3c60c580008063 0x200bc0170001 0x1340b8403d807a)) (q (w 0x3ce10b8000809b 0x5f2000c09f0001 0x28341288e6f0b42 0x1d44138ae5001a) (w 0xbc36480950176 0x14dc249861518d2 0x1e427b84f9009e 0x6c0368077003e))) (q (q (w 0x172017c01100b6 0x13e0178011004a 0x53a02ec01100b9 0xbc027805d00ea) (w 0xbe008805b0036 0x31a2027c06d0d89 0xba02ec6150112 0x3b4192408999ba)) (q (w 0x20a450f807709ee 0x27e017801b0d92 0x6c017889500b9 0x3b4846405d8022) (w 0x209c4008a0d02d6 0x6c01786c91052 0x423c29b8025001a 0x1745c4809f0022)))) (q (q (q (w 0x18f4074860c80bb 0x1664006807f033e 0x6c30a8c6900ea 0x224017801100b6) (w 0x3602e807100ba 0xde4040812b02c5 0x3fc0c3809500b2 0x6c006806d0182)) (q (w 0x3f7c43f80388023 0x2dc10d801112c2 0xccc07780a88023 0x26b407d859f01e2) (w 0xbe0368053011a 0x86c01c800d1f75 0x24c473789648073 0x6c008802f0072))) (q (q (w 0x2a344138a0d016e 0x46364882914aa 0x6c01cc0090091 0x189405b80110093) (w 0x1366be804c8023 0x7f426f81a70f35 0x16ac01b8481003a 0x287c36d814b14aa)) (q (w 0x20a401d84f2803b 0xde5c486c90a6e 0x4a40b6403b97c6 0x163427386130062) (w 0x47c00e882b04b2 0x14dc00d821b00da 0x7650f86db0702 0x86c00e85450099))))))))) (q (q (q (q (q (q (q (w 0x52c52a8a8d09c2 0x1b244148a1f0db6 0x440178b890a6e 0x1bc008803b0036) (w 0x3405c40118022 0xa008c011003b 0x20ac067811f04a6 0x1b407f8187012a)) (q (w 0x2ac09380168007 0x3ec56480eb002f 0x6c001806d1ae2 0x2b1c57280a68063) (w 0x18541c080f11bce 0x6c0368b89170e 0x14f4008800d0142 0x6c00180110062))) (q (q (w 0x340254031803a 0x2dc01b40318062 0x7600e803117c6 0x163401b4031808a) (w 0xde00d806d0d8a 0x63a01dc0490039 0x2dc5c48543006e 0x7400a8031004a)) (q (w 0x46008803b0036 0x7600d806d135e 0x4bc09b4031829e 0xac06d80e50b36) (w 0x166c04a80008057 0x13c04589ef010a 0x4400d800d01b6 0x3405c8031003a)))) (q (q (q (w 0x187a006c0990003 0x4180808f000a 0x6d40a481608023 0x18bc2a68793141a) (w 0x356c3d487a50906 0x1ec0708e6d1db6 0x3401a83070766 0xc0406880670002)) (q (w 0x1474c401b8002 0x7600083010196 0x2f40628537038d 0xc6000809b00f2) (w 0xe8a01bc001060e 0x1fac3f78a1f0902 0x331c0cd87a90f4e 0x74401b80351aae))) (q (q (w 0x9c00d809b0f9a 0xecc1c280330b1e 0x34183801d0602 0x14557401b8002) (w 0x15401385490196 0xc0445880c3003e 0x76000801b00da 0xc03d80050145)) (q (w 0x404d803300f2 0x156466c807a806f 0x152400280110146 0x26c01b8055004e) (w 0x6c1808033003a 0x13a405d401d8002 0x7c24980950272 0x9c03b80bd015e))))) (q (q (q (q (w 0x7429e855d0022 0x400d806d0602 0x1fdc4258b70803b 0x23c06580050026) (w 0xcc2c783010006 0x2e4000801b00da 0x740298aed023a 0xa340bb40378036)) (q (w 0x1c843c185f307e2 0x214c2a581ef1002 0x2abc0a583971096 0x32c0028b0f13ce) (w 0x341808033011e 0xc013403b8002 0xdc061803b0007 0x6c019858f0d1a))) (q (q (w 0x86c00e80350336 0x1f3c03140378002 0x6d464383f10efe 0x18b41cc87e70e42) (w 0x1fac42888530c5e 0x1ec0618e6f17d6 0x15740088027005e 0x1a3410d80370a7a)) (q (w 0xd40cd801b0602 0xbe000800d003a 0x1de4114856100a1 0x15342a581ef036a) (w 0x1e7c6f24037801a 0x20141148b190be2 0x20fc42085610fde 0x163c01b81250022)))) (q (q (q (w 0x14065808f0066 0x70a01bc0010602 0x2abc0a580510a96 0xdc1de80910ac6) (w 0xc0404780cb000a 0x400680330b1e 0x1f3400d83570006 0x26c180803303a2)) (q (w 0x400e8035005e 0x20c06480168007 0x6c03680fb1592 0xc042ae8011004e) (w 0x1600080030a7a 0x1d743f384790a35 0x1afc42588510732 0x30c2ab8e6f0fd6))) (q (q (w 0x14f42ae800500f6 0x26c3e681d10006 0xcc346819b005e 0x3400e80350602) (w 0x14c03440038002 0x402008c003000b 0x2994056852101c6 0x1d243da831709f2)) (q (w 0x103c08d8227043e 0x7240cd8267134e 0xc45dc80351632 0x1d2c3f780110136) (w 0x20e43ac8799107e 0x20142b888450e42 0x23c29e86d91082 0x138406580250066)))))) (q (q (q (q (q (w 0x5418383850626 0x400680030012 0x90c12080608023 0x35241ad8119047e) (w 0x3840738385075a 0x1d643cc8597060e 0x210440285711072 0x1ec019853d0db2)) (q (w 0x133200bc001001a 0x321c22c845d0082 0x1b6442187e7144e 0xdfa00dc00d0a7a) (w 0x1bfc472863d1d36 0x2ab400d85590a06 0x1b64420880504ea 0x1b403d80250a7a))) (q (q (w 0x165c39c8001006a 0x21044028571107e 0x5c019853d0db2 0x5e200dc001004a) (w 0xdfc0ca80dd022a 0x6840e082a301b2 0x321c26289410b46 0x15c442187e71072)) (q (w 0x14f436c8841100a 0x32c0128033011e 0x2ab40cd806d0d8a 0x76006800104ea) (w 0x156428c800f0dfd 0x9d42f28aad003a 0x137401a8841100a 0x6c35f814909b6)))) (q (q (q (w 0x20fc3c980330d1a 0x7c03d853d0db2 0x23c065801700da 0x4400180250012) (w 0xedc06c400f8002 0x6c0cd84dd0fd6 0xfdc0578381006a 0x7240f0840f014e)) (q (w 0x7cc7ab8b19038a 0x1a34007809b1772 0x15c441f8b410fde 0x14f436c8841100a) (w 0x5c036807b0066 0x2404780cb0022 0x3e0008003004a 0x46001805f0172))) (q (q (w 0x109432981f70b79 0x117415187bb077e 0x20fc5a08a27020a 0x210c3f388390eb2) (w 0x1b6442088050ae2 0xb7416d84d50a7a 0x5e00685970312 0x2ee47ab81eb1631)) (q (w 0x20e434680170abe 0x15c441f8b410fde 0x14f436c8841100a 0x15401284d5011e) (w 0x240658033001e 0x34008807b0006 0x42c74a40038002 0x3e40018313014a))))) (q (q (q (q (w 0xc1c03580d10602 0x10c727400f8002 0xc1c03580030216 0x344007807b0602) (w 0x46049800f8002 0x3e00780230005 0x3a8430a81090195 0x14f42ae800f00f6)) (q (w 0xc04001806b0022 0x2ba007c00101a2 0x30b441f87ef0352 0x24065808f004a) (w 0xa004c001001e 0x15c02c400f873a 0x166c096812b025e 0x13c06d802b01ca))) (q (q (w 0x2fac01f4011810e 0xc007807b0042 0x34a00bc0010602 0xc1c03680f30326) (w 0xc0128035133e 0x3c004807b002e 0x57c00180db0002 0x1ca001c0010006)) (q (w 0x1142004c0030002 0x13242658b0507ee 0x2cc4ff82f31392 0x3e00680090a7a) (w 0xc0008005017d 0xc1c1c283ee800b 0x33444481590756 0x2ca431e86470996)))) (q (q (q (w 0x20543908b250bda 0x3c0c00c8841108a 0x13ac312805b0a7a 0xafc05f80250066) (w 0xc004800d0002 0x1600080050136 0x127c1ad81a50541 0x2d0440a879913c6)) (q (w 0x210441c8ebf0fde 0xeb46a4802d107e 0xc1c0708a99070a 0x1894002807b0066) (w 0x2400680bf004a 0x2fc01c80030002 0x1ea00bc0010006 0x163c3128005001e))) (q (q (w 0xcc31f80bf004a 0x23c00180010012 0x22002c001002e 0x31c04b400f8c4a) (w 0x1200bc0050002 0x66002807d020e 0x26c1d9838501a9 0x418383010032)) (q (w 0x6e00280ed0012 0x1ea003c0070009 0x6404d80070016 0x1894012853d060e) (w 0xe400480010036 0x404740078036 0x6ec74c400b800e 0xc00083070602))))))) (q (q (q (q (q (w 0xc0a00cc007001e 0x418081bb14a6 0xc00380090016 0x4440098d108037) (w 0x26c04b80170756 0x35c18081bb0036 0x400c801100aa 0x1c00780050016)) (q (w 0x13044c540118006 0x25c00b8437065e 0x2e7a009c005016a 0xe5c1cc88010ad6) (w 0x203c40883bb077a 0x26c15f83030346 0x2c00483010376 0x1c0008003001a))) (q (q (w 0x5c0098018802f 0x12745cb40118022 0xe3c02387c908be 0xff423e8fc71aa2) (w 0xd645578b4b143e 0x6ec67783c31096 0x35c008807b0602 0x24000800b0006)) (q (w 0x4e003800d001e 0xa2c12281a51619 0x8f40f78ac70ef2 0x3f1c4ec83810732) (w 0x11f450f88011936 0x74c5578b4b1096 0x4c183806d0186 0x4418081bb01ae)))) (q (q (q (w 0x34005800f0012 0x50c00080070006 0xc00783010376 0x94008c0070002) (w 0xc251803c8027 0x272200bc011000a 0x35c00b840f0a7a 0x1c00080090026)) (q (w 0x38200cc63d002f 0x6e000800503ae 0x62400d805b14d5 0x3c00c805501ae) (w 0xc00880050002 0x5a001c013000e 0x440028f1b0cfe 0x4c2af8264800b))) (q (q (w 0xc8c005800d0012 0x35c41c84d5060e 0x1542a181250006 0x2c0068001000a) (w 0x5e0038013001e 0x37c08b80b10139 0xa403281ef058e 0x91403d87790eea)) (q (w 0x69422d8357002a 0x2e7c1468269002e 0x20145dc905b13b2 0x11fc20987ef102a) (w 0x27fc4e4883f1082 0x15426a8543024a 0x4c00180d7000a 0x1c0088001001a))))) (q (w 0x780090016 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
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
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have good : Claims4 f s2475392 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R u1 Z15 1),(R u1 Z15 1)⟩,Z928,(R u65 Z1670 65),Z2733⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3932,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1099 70),(R u6 Z1923 6),Z2853⟩,⟨⟨(R Z548 u28 28),Z4029,(R Z548 u28 28),(R Z548 u28 28)⟩,(R (R Z1295 u28 28) u58 58),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3295⟩,⟨(R u71 Z721 71),Z1481,(R u48 (R u44 Z2442 44) 48),Z3547⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3839,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z973 u28 28) u52 52),(R Z1744 u114 114),(R u50 Z2760 50)⟩,⟨⟨(R u65 Z399 65),Z3952,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),(R u7 Z1967 7),Z2892⟩,⟨⟨(R Z602 u5 5),Z4057,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1347 u28 28) u59 59),(R Z2301 u61 61),Z3339⟩,⟨Z792,Z1513,(R u121 Z2532 121),Z3611⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3877,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1019,(R u100 Z1832 100),Z2808⟩,⟨⟨Z450,Z3980,Z450,Z450⟩,Z1186,(R u71 Z2004 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z641 6),Z4085,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1409,Z2334,Z3413⟩,⟨(R u65 Z837 65),Z1546,Z2624,Z3661⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3906,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1057,(R Z1875 u5 5),Z2833⟩,⟨⟨(R Z496 u43 43),Z4006,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u121 Z1246 121),Z2117,(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨(R u70 Z679 70),Z4154,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1453 u61 61),(R u48 Z2390 48),Z3491⟩,⟨Z892,(R Z1583 u96 96),(R u100 Z2690 100),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,Z935,(R u65 Z1682 65),Z2745⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3938,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1105,(R u70 Z1938 70),Z2857⟩,⟨⟨Z567,Z4034,Z567,Z567⟩,(R Z1317 u122 122),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3317⟩,⟨(R u71 Z729 71),Z1487,(R u48 (R u44 Z2453 44) 48),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z977 u28 28) u52 52),(R u100 Z1775 100),(R u50 Z2766 50)⟩,⟨⟨(R u65 Z411 65),Z3962,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1150 71),(R u7 Z1974 7),Z2900⟩,⟨⟨Z613,Z4062,Z613,Z613⟩,Z1354,Z2311,Z3375⟩,⟨(R u1 Z802 1),(R (R Z1533 u96 96) u126 126),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3616⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3881,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1028 u5 5),(R u100 Z1841 100),Z2813⟩,⟨⟨Z457,Z3984,Z457,Z457⟩,(R Z1210 u96 96),(R u48 Z2019 48),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z651 6),Z4114,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,(R u62 (R u48 Z2341 48) 62),Z3425⟩,⟨(R u50 Z849 50),Z1552,Z2639,Z3670⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3910,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1069 6),Z1886,Z2837⟩,⟨⟨Z506,Z4010,Z506,Z506⟩,(R u121 Z1255 121),Z2126,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4159,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1460,(R u107 Z2419 107),Z3509⟩,⟨(R Z897 u114 114),(R u32 (R Z1608 u28 28) 32),(R Z2695 u114 114),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,Z945,(R u50 Z1699 50),(R Z2751 u125 125)⟩,⟨⟨(R u1 Z373 1),Z3944,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1118 7),(R u70 Z1946 70),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z578 u108 108),Z4043,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1321 u122 122),(R u44 (R (R Z2247 u36 36) u43 43) 44),Z3321⟩,⟨(R u32 Z742 32),(R u32 Z1492 32),(R u57 (R u50 Z2493 50) 57),Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3863,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z997,(R u107 Z1783 107),Z2782⟩,⟨⟨Z428,Z3970,Z428,Z428⟩,(R u71 Z1156 71),(R u71 Z1988 71),Z2907⟩,⟨⟨Z622,Z4071,Z622,Z622⟩,(R Z1370 u123 123),(R Z2326 u125 125),Z3382⟩,⟨Z814,(R u32 Z1537 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3632⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3885,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1037,(R (R u100 Z1849 100) u108 108),Z2818⟩,⟨⟨Z466,Z3988,Z466,Z466⟩,(R u57 Z1220 57),(R u100 Z2049 100),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z664 70),Z4120,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1423 u96 96),Z2360,Z3443⟩,⟨(R u50 Z858 50),Z1572,(R Z2645 u123 123),Z3691⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3918,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1076 6),Z1895,Z2841⟩,⟨⟨(R u107 Z513 107),Z4016,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1261 121),Z2161,Z3245⟩,⟨⟨(R u7 Z700 7),Z4166,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1468,Z2424,Z3517⟩,⟨Z905,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2721 u61 61),Z3780⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3832,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z950,(R u100 Z1720 100),(R u62 Z2755 62)⟩,⟨⟨(R u1 Z385 1),Z3948,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1126 7),Z1952,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z590,Z4048,Z590,Z590⟩,(R Z1343 u28 28),Z2287,Z3328⟩,⟨(R u48 (R u32 Z755 32) 48),(R u62 (R u32 Z1497 32) 62),(R u121 Z2525 121),Z3589⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,Z1002,(R u100 Z1826 100),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z440,Z3974,Z440,Z440⟩,(R u32 Z1172 32),(R u71 Z1999 71),Z2911⟩,⟨⟨(R Z630 u69 69),Z4076,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1374 u123 123),(R u48 Z2330 48),Z3388⟩,⟨(R u65 Z830 65),(R u32 Z1541 32),(R Z2617 u52 52),Z3642⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3902,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1045,Z1860,Z2823⟩,⟨⟨Z473,Z3998,Z473,Z473⟩,(R u57 Z1229 57),(R u57 Z2074 57),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4136,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1433,Z2382,Z3458⟩,⟨Z872,Z1578,Z2680,Z3726⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3928,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1091 70),(R u6 Z1909 6),Z2846⟩,⟨⟨Z527,Z4023,Z527,Z527⟩,(R (R Z1291 u28 28) u58 58),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨Z709,(R Z1477 u125 125),(R u48 (R u44 Z2436 44) 48),Z3524⟩,⟨Z919,(R u1 Z1647 1),Z2727,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3805,(R u1 Z17 1),(R u1 Z17 1)⟩,Z929,(R u65 Z1673 65),Z2738⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3933,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1100 70),(R u6 Z1925 6),Z2854⟩,⟨⟨Z555,Z4031,Z555,Z555⟩,Z1298,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨(R u71 Z723 71),(R u32 Z1482 32),(R u48 Z2444 48),Z3550⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3840,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z974 u52 52),Z1746,(R u62 Z2761 62)⟩,⟨⟨(R u65 Z402 65),Z3957,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1142 71),(R u7 Z1968 7),Z2893⟩,⟨⟨Z609,Z4058,Z609,Z609⟩,(R Z1348 u59 59),(R Z2302 u61 61),Z3341⟩,⟨(R u1 Z795 1),(R (R Z1529 u96 96) u126 126),(R Z2537 u114 114),Z3613⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3878,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1022,(R u100 Z1835 100),Z2810⟩,⟨⟨Z451,Z3981,Z451,Z451⟩,Z1193,Z2005,(R u121 Z2943 121)⟩,⟨⟨(R u6 Z642 6),Z4086,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1410,(R u62 Z2335 62),Z3415⟩,⟨Z840,Z1547,Z2627,Z3663⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3907,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1060 6),Z1880,Z2834⟩,⟨⟨(R Z500 u43 43),Z4007,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u121 Z1249 121),(R u44 Z2121 44),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z682,Z4155,Z682,Z682⟩,Z1456,(R u48 Z2392 48),Z3495⟩,⟨(R Z894 u114 114),(R Z1584 u96 96),Z2691,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,Z937,(R u65 Z1685 65),(R Z2747 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3940,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1110,(R u70 Z1940 70),Z2858⟩,⟨⟨(R Z575 u108 108),Z4037,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1318 u122 122),(R u48 (R u44 Z2235 44) 48),Z3318⟩,⟨(R u71 Z730 71),(R u62 Z1488 62),(R (R u48 Z2459 48) u64 64),Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3860,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z982,(R u107 (R u100 Z1777 100) 107),(R u62 Z2768 62)⟩,⟨⟨(R Z417 u105 105),Z3967,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1152 71),(R u7 Z1976 7),Z2902⟩,⟨⟨Z616,Z4063,Z616,Z616⟩,Z1360,Z2317,Z3376⟩,⟨(R u1 Z804 1),Z1534,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3617⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3882,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1032,(R (R u100 Z1846 100) u108 108),Z2814⟩,⟨⟨Z459,Z3985,Z459,Z459⟩,(R Z1213 u96 96),(R u48 Z2025 48),Z3096⟩,⟨⟨(R u6 Z653 6),Z4117,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,(R u62 (R u48 Z2343 48) 62),Z3434⟩,⟨(R u50 Z852 50),Z1553,(R Z2641 u123 123),Z3677⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3911,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1071 6),Z1889,Z2838⟩,⟨⟨(R u107 Z507 107),Z4013,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1257 121),(R u44 Z2128 44),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4161,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1462,(R u107 Z2420 107),Z3510⟩,⟨Z898,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2700,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,Z947,(R u50 Z1701 50),(R Z2752 u125 125)⟩,⟨⟨(R u1 Z376 1),Z3945,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1120 7),(R u70 Z1949 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z579 u108 108),Z4044,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1322,Z2276,Z3323⟩,⟨(R u32 Z745 32),(R u32 Z1493 32),(R u57 (R u50 Z2496 50) 57),Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3864,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z998,Z1784,Z2783⟩,⟨⟨Z431,Z3971,Z431,Z431⟩,Z1158,(R u71 Z1991 71),Z2908⟩,⟨⟨Z625,Z4072,Z625,Z625⟩,(R Z1371 u123 123),(R (R Z2327 u105 105) u125 125),Z3384⟩,⟨(R u65 Z821 65),(R u32 Z1538 32),Z2594,Z3633⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3886,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1039,(R (R u100 Z1850 100) u108 108),Z2819⟩,⟨⟨Z468,Z3993,Z468,Z468⟩,(R u57 Z1223 57),(R Z2061 u112 112),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z667 70),Z4122,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1426 u96 96),Z2362,Z3445⟩,⟨(R u50 Z860 50),Z1573,(R Z2646 u123 123),Z3696⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3921,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1077 6),(R Z1900 u69 69),Z2843⟩,⟨⟨(R u107 Z516 107),Z4017,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1263,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3246⟩,⟨(R u7 Z701 7),Z1471,(R u107 Z2425 107),Z3519⟩,⟨Z907,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2722 u61 61),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3833,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z951,(R u100 Z1721 100),Z2757⟩,⟨⟨(R u1 Z386 1),Z3949,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1127 7),Z1958,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z596,Z4049,Z596,Z596⟩,(R (R Z1344 u28 28) u59 59),(R Z2297 u61 61),Z3331⟩,⟨(R u48 (R u32 Z758 32) 48),(R u62 Z1499 62),(R u121 Z2528 121),Z3591⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3874,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1003,(R u100 Z1828 100),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z442,Z3977,Z442,Z442⟩,(R u32 Z1174 32),(R u71 Z2000 71),(R u57 Z2926 57)⟩,⟨⟨Z633,Z4079,Z633,Z633⟩,Z1403,(R u48 Z2331 48),Z3390⟩,⟨(R u65 Z832 65),(R u32 Z1543 32),(R (R Z2618 u52 52) u59 59),Z3644⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3903,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1048,Z1866,Z2824⟩,⟨⟨Z474,Z4003,Z474,Z474⟩,(R u57 Z1231 57),(R u57 Z2081 57),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4137,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1450 u61 61),(R u48 Z2384 48),Z3460⟩,⟨Z873,Z1579,(R u100 Z2681 100),Z3733⟩⟩,⟨⟨⟨Z315,Z3929,Z315,Z315⟩,(R u70 Z1093 70),(R u6 Z1912 6),Z2847⟩,⟨⟨Z528,Z4026,Z528,Z528⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2168 u105 105) u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z714 71),(R Z1478 u125 125),(R u48 Z2437 48),Z3525⟩,⟨Z921,(R u1 Z1649 1),Z2729,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3806,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z931,(R u65 Z1676 65),Z2739⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3934,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1102 70),Z1926,Z2855⟩,⟨⟨Z556,Z4032,Z556,Z556⟩,Z1303,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨(R u71 Z726 71),(R u62 (R u32 Z1485 32) 62),(R u48 (R u44 Z2448 44) 48),Z3563⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3854,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z975 u28 28) u52 52),(R (R Z1768 u36 36) u43 43),(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R u65 Z405 65),Z3958,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),(R u7 Z1971 7),Z2896⟩,⟨⟨Z610,Z4059,Z610,Z610⟩,Z1350,Z2304,Z3372⟩,⟨(R u1 Z798 1),(R (R Z1530 u96 96) u126 126),(R u50 Z2548 50),Z3614⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3879,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1025 u5 5),(R u100 Z1837 100),Z2811⟩,⟨⟨Z453,Z3982,Z453,Z453⟩,Z1196,Z2011,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z647 6),Z4087,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1411,(R u62 Z2337 62),Z3417⟩,⟨Z845,Z1549,Z2633,Z3665⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3908,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1063 6),Z1881,Z2835⟩,⟨⟨Z503,Z4008,Z503,Z503⟩,(R u121 Z1251 121),Z2122,Z3211⟩,⟨⟨Z686,Z4157,Z686,Z686⟩,Z1457,Z2396,Z3501⟩,⟨(R Z895 u114 114),(R Z1585 u96 96),(R u100 Z2692 100),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3825,(R u65 Z25 65),(R u65 Z25 65)⟩,Z939,(R Z1687 u105 105),(R Z2748 u125 125)⟩,⟨⟨Z368,Z3942,Z368,Z368⟩,(R u7 Z1113 7),(R u70 Z1941 70),Z2859⟩,⟨⟨(R Z576 u108 108),Z4039,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1319 u122 122),(R u48 (R u44 Z2236 44) 48),Z3319⟩,⟨(R u71 Z732 71),(R u62 Z1490 62),Z2488,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3861,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z985,(R u100 Z1778 100),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z421,Z3968,Z421,Z421⟩,(R u71 Z1153 71),(R u7 Z1977 7),Z2903⟩,⟨⟨Z618,Z4066,Z618,Z618⟩,Z1362,(R (R Z2323 u105 105) u125 125),Z3378⟩,⟨(R u1 Z806 1),(R u32 Z1535 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3619⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3883,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1034,(R (R u100 Z1847 100) u108 108),Z2815⟩,⟨⟨Z460,Z3986,Z460,Z460⟩,(R Z1215 u96 96),(R Z2034 u36 36),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z656,Z4118,Z656,Z656⟩,Z1421,(R u62 (R u48 Z2345 48) 62),Z3437⟩,⟨(R u50 Z854 50),Z1560,(R Z2642 u123 123),Z3689⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3912,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1073 6),Z1890,Z2839⟩,⟨⟨(R u107 Z510 107),Z4014,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u121 Z1258 121),Z2135,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4162,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1465,(R u107 Z2421 107),Z3512⟩,⟨Z900,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2704,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,Z948,(R u50 Z1710 50),Z2753⟩,⟨⟨(R u1 Z377 1),Z3946,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1122 7),(R u70 Z1950 70),(R Z2882 u52 52)⟩,⟨⟨Z580,Z4045,Z580,Z580⟩,Z1333,Z2281,Z3325⟩,⟨(R u48 (R u32 Z749 32) 48),(R u62 (R u32 Z1494 32) 62),(R u57 (R u50 Z2497 50) 57),Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1000,(R u107 Z1786 107),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z433,Z3972,Z433,Z433⟩,Z1163,(R u71 Z1993 71),Z2909⟩,⟨⟨(R Z627 u69 69),Z4073,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1372 u123 123),(R (R Z2328 u105 105) u125 125),Z3385⟩,⟨(R u65 Z824 65),(R u32 Z1539 32),(R (R Z2615 u52 52) u59 59),Z3635⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3898,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1041,(R (R u100 Z1851 100) u108 108),Z2820⟩,⟨⟨Z469,Z3994,Z469,Z469⟩,(R u57 Z1225 57),(R u57 Z2070 57),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u70 Z668 70),Z4134,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1427 u96 96),(R (R Z2379 u112 112) u126 126),Z3446⟩,⟨(R u50 Z863 50),Z1575,Z2678,Z3703⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3922,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1086 70),(R Z1901 u69 69),Z2844⟩,⟨⟨(R u107 Z519 107),Z4018,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1269,(R (R Z2165 u105 105) u108 108),Z3247⟩,⟨(R u7 Z704 7),Z1475,(R u107 Z2427 107),Z3521⟩,⟨Z913,Z1640,(R Z2724 u61 61),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3835,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z952,Z1724,(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨Z391,Z3950,Z391,Z391⟩,(R u7 Z1129 7),(R u7 Z1962 7),Z2887⟩,⟨⟨Z599,Z4052,Z599,Z599⟩,(R (R Z1345 u28 28) u59 59),(R Z2299 u61 61),Z3333⟩,⟨(R (R Z789 u96 96) u112 112),(R u62 Z1500 62),(R u121 Z2529 121),Z3593⟩⟩,⟨⟨⟨Z188,Z3875,Z188,Z188⟩,Z1004,(R u100 Z1829 100),Z2806⟩,⟨⟨Z443,Z3978,Z443,Z443⟩,(R u32 Z1178 32),(R u71 Z2002 71),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z635 6),Z4081,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1404,(R u62 (R u48 Z2332 48) 62),Z3405⟩,⟨(R u65 Z834 65),(R u32 Z1544 32),(R Z2620 u59 59),Z3645⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3904,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1051 u69 69),Z1869,Z2829⟩,⟨⟨Z480,Z4004,Z480,Z480⟩,(R u57 Z1232 57),(R u57 Z2083 57),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4139,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1451 u61 61),(R u48 Z2385 48),Z3479⟩,⟨Z876,(R Z1581 u96 96),Z2682,Z3735⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3930,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1095 70),(R u6 Z1914 6),Z2849⟩,⟨⟨(R u44 Z531 44),Z4027,(R u44 Z531 44),(R u44 Z531 44)⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2169 u108 108) u122 122),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z717 71),(R Z1479 u125 125),(R u48 Z2439 48),Z3545⟩,⟨Z925,(R u1 Z1658 1),Z2730,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,Z933,(R u65 Z1679 65),Z2742⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3937,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1103 70),(R u70 Z1935 70),Z2856⟩,⟨⟨Z561,Z4033,Z561,Z561⟩,Z1307,(R (R (R u107 Z2221 107) u108 108) u123 123),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨(R u71 Z727 71),Z1486,(R u48 Z2450 48),Z3564⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3858,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z976 u28 28) u52 52),(R u107 (R u100 Z1774 100) 107),(R u50 Z2765 50)⟩,⟨⟨(R u65 Z408 65),Z3961,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1148 71),(R u7 Z1973 7),Z2899⟩,⟨⟨Z612,Z4060,Z612,Z612⟩,Z1353,Z2306,Z3373⟩,⟨(R u1 Z800 1),(R (R Z1531 u96 96) u126 126),(R u50 Z2551 50),Z3615⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3880,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1027 u5 5),(R u100 Z1838 100),Z2812⟩,⟨⟨Z454,Z3983,Z454,Z454⟩,Z1202,(R u48 Z2013 48),Z3052⟩,⟨⟨(R u6 Z648 6),Z4089,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,(R u62 Z2339 62),Z3424⟩,⟨Z847,Z1550,Z2636,Z3668⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3909,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1067 6),Z1884,Z2836⟩,⟨⟨(R u107 Z504 107),Z4009,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1252 121),Z2124,Z3231⟩,⟨⟨(R u7 Z688 7),Z4158,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1459,Z2398,Z3505⟩,⟨(R Z896 u114 114),(R u32 Z1590 32),(R u100 Z2693 100),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R u65 Z26 65),(R u65 Z26 65)⟩,Z942,Z1693,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z370 1),Z3943,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z2869⟩,⟨⟨(R Z577 u108 108),Z4042,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1320 u122 122),(R u48 (R u44 Z2242 44) 48),Z3320⟩,⟨Z739,(R u62 Z1491 62),(R u57 (R u50 Z2490 50) 57),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3862,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z986,(R u107 (R u100 Z1780 100) 107),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨Z424,Z3969,Z424,Z424⟩,(R u71 Z1155 71),(R u7 Z1978 7),Z2906⟩,⟨⟨Z619,Z4068,Z619,Z619⟩,Z1365,(R (R Z2325 u105 105) u125 125),Z3380⟩,⟨(R u1 Z811 1),(R u32 Z1536 32),(R (R u50 Z2566 50) u58 58),Z3620⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3884,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1035,(R u100 Z1848 100),Z2817⟩,⟨⟨Z463,Z3987,Z463,Z463⟩,Z1216,(R u100 Z2043 100),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z661 70),Z4119,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1422 u96 96),(R u62 Z2348 62),Z3441⟩,⟨Z856,Z1571,(R Z2644 u123 123),Z3690⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3917,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1074 6),Z1892,Z2840⟩,⟨⟨Z512,Z4015,Z512,Z512⟩,(R u121 Z1260 121),(R Z2142 u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4164,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1466,Z2422,Z3515⟩,⟨Z902,(R (R u32 Z1611 32) u64 64),Z2713,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,Z949,(R Z1715 u36 36),(R u50 Z2754 50)⟩,⟨⟨(R u1 Z379 1),Z3947,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),(R u70 Z1951 70),(R Z2883 u64 64)⟩,⟨⟨Z584,Z4047,Z584,Z584⟩,Z1339,Z2283,Z3327⟩,⟨(R u32 Z751 32),(R u62 (R u32 Z1496 32) 62),(R u57 Z2499 57),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1001,(R u107 Z1789 107),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z437,Z3973,Z437,Z437⟩,(R u32 Z1168 32),(R u71 Z1997 71),Z2910⟩,⟨⟨(R Z628 u69 69),Z4074,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1373 u123 123),Z2329,Z3386⟩,⟨(R u65 Z828 65),(R u32 Z1540 32),(R (R Z2616 u52 52) u59 59),Z3641⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3900,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1043,Z1852,Z2821⟩,⟨⟨Z472,Z3997,Z472,Z472⟩,(R u57 Z1226 57),(R u57 Z2072 57),(R u62 Z3178 62)⟩,⟨⟨(R u70 Z670 70),Z4135,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R (R Z2381 u112 112) u126 126),Z3456⟩,⟨Z866,Z1576,(R u100 Z2679 100),Z3710⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3927,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1089 70),Z1905,Z2845⟩,⟨⟨Z521,Z4021,Z521,Z521⟩,Z1274,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3257⟩,⟨(R u7 Z706 7),(R Z1476 u125 125),(R Z2432 u112 112),Z3522⟩,⟨Z916,(R u1 Z1644 1),(R Z2725 u61 61),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3837,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z963,(R u100 Z1730 100),(R u50 Z2759 50)⟩,⟨⟨(R u65 Z396 65),Z3951,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),(R u7 Z1965 7),Z2890⟩,⟨⟨(R Z601 u5 5),Z4054,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1346 u28 28) u59 59),(R Z2300 u61 61),Z3335⟩,⟨(R (R Z790 u96 96) u112 112),Z1512,(R u121 Z2531 121),Z3596⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3876,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1013,(R u100 Z1831 100),Z2807⟩,⟨⟨Z448,Z3979,Z448,Z448⟩,(R u32 Z1181 32),(R u71 Z2003 71),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z638 6),Z4084,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1405,(R u48 Z2333 48),Z3412⟩,⟨(R u65 Z835 65),Z1545,Z2623,Z3651⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3905,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1053 u69 69),(R Z1874 u5 5),Z2830⟩,⟨⟨Z486,Z4005,Z486,Z486⟩,(R u57 Z1235 57),(R Z2086 u43 43),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4153,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1452 u61 61),(R u48 Z2386 48),Z3488⟩,⟨Z882,(R Z1582 u96 96),(R u100 Z2683 100),Z3739⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3931,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1097 70),(R u6 Z1918 6),Z2850⟩,⟨⟨(R u44 Z536 44),Z4028,(R u44 Z536 44),(R u44 Z536 44)⟩,(R Z1294 u58 58),(R u107 Z2214 107),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z720 71),(R Z1480 u125 125),(R u48 (R u44 Z2440 44) 48),Z3546⟩,⟨Z926,(R u1 Z1659 1),Z2732,Z3801⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
