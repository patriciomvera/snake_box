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
private def s2109208 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1187975) (lf 286725) (lf 286725)) (lf 1333091880732508168) (lf 129206509478091) (lf 8892402629997261095088)) (node (node (lf 1695903) (lf 119858042454056) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 5704933445) (lf 3326221)) (node (lf 84122774184073) (lf 136901614297241) (lf 69825364451359) (lf 3440955)) (node (lf 10671579287) (lf 140200551866543) (lf 1071986469458493610) (lf 3539307))) (node (node (node (lf 303109) (lf 15436144742) (lf 303109) (lf 303109)) (lf 58827026554915) (lf 6241755205) (lf 17181802716)) (node (node (lf 1812127763) (lf 116560447045686) (lf 1812127763) (lf 1812127763)) (lf 132503030833321) (lf 14899789974) (lf 3490073)) (node (lf 10404368998033204142098) (lf 11584834534455803985946) (lf 1892515) (lf 3342661)) (node (lf 3422871587) (lf 175925887369248) (lf 1957999) (lf 3473779))) (node (node (node (lf 11342651529) (lf 12215001142) (lf 11342651529) (lf 11342651529)) (lf 1417261) (lf 5436465227) (lf 140754603065566)) (node (node (lf 99516071190675) (lf 128657088397396) (lf 99516071190675) (lf 99516071190675)) (lf 33538661834773) (lf 12765570287955624935450) (lf 3227943)) (node (lf 2214830107) (lf 33539064504365) (lf 1612349146650951718) (lf 3342675)) (node (lf 88253503491431971867082756) (lf 11953868503918561476612) (lf 69826438291503) (lf 3408255))) (node (node (node (lf 1679517) (lf 17046839422) (lf 1679517) (lf 1679517)) (lf 12684992677) (lf 16040845519) (lf 3326211)) (node (node (lf 30238650327059) (lf 136355548954736) (lf 30238650327059) (lf 30238650327059)) (lf 1396149973036711974) (lf 6241820701) (lf 3260721)) (node (lf 8117414157133615939732) (lf 4228341791) (lf 1925227) (lf 3539297)) (node (lf 88858040197222780681601030) (lf 127557309087940) (lf 8855513644349823500462) (lf 12483338298)))) (node (node (node (node (lf 1204357) (lf 11275395112) (lf 1204357) (lf 1204357)) (lf 101716168319113) (lf 120410416439491) (lf 679987)) (node (node (lf 270353) (lf 136350717116456) (lf 270353) (lf 270353)) (lf 16040452263) (lf 51132995510293) (lf 3260687)) (node (lf 6789122479188201341064) (lf 136901614182553) (lf 140202699612367) (lf 3309885)) (node (lf 14966579351) (lf 860289795624386718) (lf 7315742797) (lf 3285391))) (node (node (node (lf 1351813) (lf 16107233392) (lf 1351813) (lf 1351813)) (lf 10994736874783114616866) (lf 14027432139) (lf 15839494332)) (node (node (lf 82814444134824463330082835) (lf 131953610063926) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3691421747) (lf 991257) (lf 3277083)) (node (lf 102814874558611) (lf 105016045559963) (lf 7315431461) (lf 3342663)) (node (lf 1351843) (lf 5570601027) (lf 62129856929839) (lf 3375481))) (node (node (node (lf 630801) (lf 14228267092) (lf 630801) (lf 630801)) (lf 4094042157) (lf 5302214727) (lf 17249067257)) (node (node (lf 117110136283283) (lf 126458467762266) (lf 117110136283283) (lf 117110136283283)) (lf 1387137825643986964) (lf 122610245001371) (lf 3424553)) (node (lf 4093911069) (lf 11658617006051033448476) (lf 131407143297191) (lf 3227993)) (node (lf 99517413531813) (lf 1630279) (lf 132507192090799) (lf 3539327))) (node (node (node (lf 385041) (lf 102264782405656) (lf 385041) (lf 385041)) (lf 1433647) (lf 7583965261) (lf 3482023)) (node (lf 100615985504407) (lf 105015777091751) (lf 14832853197) (lf 3391797)) (node (lf 4228128799) (lf 8523341879) (lf 1630363545496281162) (lf 3457381)) (node (lf 127005338443943) (lf 127557309087880) (lf 62129856946257) (lf 14630821978)))) (node (node (node (node (lf 1335431) (lf 12214919222) (lf 1335431) (lf 1335431)) (lf 128105521160329) (lf 981897982156300482) (lf 141303956185273)) (node (node (lf 1319057) (lf 116560312827956) (lf 1319057) (lf 1319057)) (lf 3288719401) (lf 14765695124) (lf 3522835)) (node (lf 828750302635262088) (lf 1116994424494424216) (lf 1144036915530023070) (lf 3408193)) (node (lf 270365) (lf 1144019320927797406) (lf 13429734148749316948012) (lf 3441009))) (node (node (node (lf 319495) (lf 17046757502) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 14027432133) (lf 210015244632126)) (node (node (lf 84672462880915) (lf 119859250413626) (lf 84672462880915) (lf 84672462880915)) (lf 3959873587) (lf 51133398278219) (lf 3522847)) (node (lf 120407194820755) (lf 104466222637210) (lf 195720318058532) (lf 3293515)) (node (lf 1351717) (lf 1614019) (lf 69826572574799) (lf 3473785))) (node (node (node (lf 630829) (lf 15436226662) (lf 630829) (lf 630829)) (lf 7315365933) (lf 14027448523) (lf 141304291852528)) (node (node (lf 117110136348821) (lf 139652607492186) (lf 117110136348821) (lf 117110136348821)) (lf 103366442524836) (lf 120960977551514) (lf 3195179)) (node (lf 12684861595) (lf 12685107373) (lf 16712016103) (lf 3490139)) (node (lf 1368103) (lf 1695943) (lf 140203907735759) (lf 10201636888))) (node (node (node (lf 9961593105864873607174) (lf 128653061865496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 1080978823360118928) (lf 3178761)) (node (lf 12282159251) (lf 101167352037526) (lf 995415378645057692) (lf 3522869)) (node (lf 6375596059) (lf 69823216705583) (lf 16040960235) (lf 3408231)) (node (lf 127005875364007) (lf 50032947060803) (lf 1657386792662171728) (lf 15704563818)))) (node (node (node (node (lf 1597603) (lf 14228185172) (lf 1597603) (lf 1597603)) (lf 8560118009301034123400) (lf 5436448843) (lf 140754200363192)) (node (node (lf 1543675923) (lf 131953475846196) (lf 1543675923) (lf 1543675923)) (lf 7583703081) (lf 14966907031) (lf 3277077)) (node (lf 50031738724379) (lf 33539064487963) (lf 6241787937) (lf 3547567)) (node (lf 1335331) (lf 175926021685296) (lf 15906726061) (lf 3539313))) (node (node (node (lf 1368199) (lf 11275477032) (lf 1368199) (lf 1368199)) (lf 129205167055019) (lf 15906480325) (lf 141304358887647)) (node (node (lf 29139004497941) (lf 136351925076026) (lf 29139004497941) (lf 29139004497941)) (lf 3959840787) (lf 50033349713947) (lf 3227941)) (node (lf 981871590655615122) (lf 1548349) (lf 196819964190790) (lf 3178833)) (node (lf 29140078370853) (lf 1613893) (lf 61030076833839) (lf 3219847))) (node (node (node (lf 1679505) (lf 16107315312) (lf 1679505) (lf 1679505)) (lf 15906218155) (lf 14966972619) (lf 3219847)) (node (node (lf 7822230220957885309060) (lf 139653412798566) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 846777897163456660) (lf 6241869901) (lf 3457325)) (node (lf 14832378013) (lf 851282596235411612) (lf 136905372803241) (lf 3408225)) (node (lf 56628540153895) (lf 15637995717) (lf 140203773452495) (lf 12080685108))) (node (node (node (lf 1302663) (lf 98967321215016) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 6107586627) (lf 3195149)) (node (lf 18143619768341) (lf 101717107974297) (lf 6376087583) (lf 3473719)) (node (lf 10805829787) (lf 96114251522628260181950494) (lf 130307900137643) (lf 3359083)) (node (lf 1384489) (lf 58829979607107) (lf 1657386792527724592) (lf 16644087928))))) (node (node (node (node (node (lf 286739) (lf 10200743943) (lf 286739) (lf 286739)) (lf 1333091880732491784) (lf 120410282221763) (lf 9445818464107209818288)) (node (node (lf 1695919) (lf 126455112319016) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 5704933397) (lf 3162383)) (node (lf 101715094462613) (lf 101716973658265) (lf 14967070927) (lf 3473723)) (node (lf 12819095707) (lf 140200551866527) (lf 1941613) (lf 3178861))) (node (node (node (lf 565253) (lf 15704342535) (lf 565253) (lf 565253)) (lf 58827831894059) (lf 7315497029) (lf 17181802684)) (node (node (lf 5570224147) (lf 119858981978166) (lf 5570224147) (lf 5570224147)) (lf 1080961229026328720) (lf 14899789974) (lf 3162395)) (node (lf 10404369013426501148690) (lf 11584825526706189451290) (lf 1925315) (lf 3162439)) (node (lf 10699336765825203077155) (lf 1597507) (lf 62129856929895) (lf 3506547))) (node (node (node (lf 6198790635083801870468) (lf 12482723857) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703019) (lf 5436465223) (lf 140754603065534)) (node (node (lf 117108257235091) (lf 131955623329876) (lf 117108257235091) (lf 117108257235091)) (lf 29140480991253) (lf 12765570287405265141786) (lf 3309863)) (node (lf 1946378261) (lf 33539064504349) (lf 15638257863) (lf 3424597)) (node (lf 95119098552483) (lf 14295802051) (lf 110620845065368920025317422) (lf 3441023))) (node (node (node (lf 1679533) (lf 92369177608216) (lf 1679533) (lf 1679533)) (lf 15906218149) (lf 1712209) (lf 3350935)) (node (node (lf 10256524826167014998022) (lf 139654083887216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1396149973036711958) (lf 121510733455565) (lf 3309873)) (node (lf 1302559) (lf 8523341883) (lf 61030211084363) (lf 3375461)) (node (lf 96218610196643) (lf 114362498449544) (lf 9372026984762365821102) (lf 14227767301)))) (node (node (node (node (lf 1335429) (lf 12080021511) (lf 1335429) (lf 1335429)) (lf 128105521160357) (lf 129206509461699) (lf 24830951474)) (node (node (lf 401425) (lf 139649252048936) (lf 401425) (lf 401425)) (lf 16040583343) (lf 12544200348022960848916) (lf 3293455)) (node (lf 720660063086346376) (lf 833265998702641304) (lf 140202699612319) (lf 3309887)) (node (lf 14966841503) (lf 1144019321196298414) (lf 7315742765) (lf 3309935))) (node (node (node (lf 1613957) (lf 16643981319) (lf 1613957) (lf 1613957)) (lf 96218878664867) (lf 13758980293) (lf 2089087)) (node (node (lf 10134659219) (lf 136351656640566) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 189124053729304) (lf 3391773)) (node (lf 120407060603027) (lf 103916399583387) (lf 23891640388) (lf 3162443)) (node (lf 11476983971) (lf 5033746499) (lf 69826572574823) (lf 3408249))) (node (node (node (lf 368645) (lf 14630469649) (lf 368645) (lf 368645)) (lf 7315267629) (lf 7449731147) (lf 17249067249)) (node (node (lf 99516339658901) (lf 128657491050586) (lf 99516339658901) (lf 99516339658901)) (lf 11363464594523139899412) (lf 122060556427466) (lf 3457321)) (node (lf 4093878293) (lf 103916399665325) (lf 1071984270166769830) (lf 3359067)) (node (lf 774711505958748292) (lf 56630151012419) (lf 140203907735783) (lf 1106053))) (node (node (node (lf 647185) (lf 116558433779736) (lf 647185) (lf 647185)) (lf 3288719403) (lf 12396716465226540220432) (lf 3514795)) (node (lf 10671562903) (lf 105015777091735) (lf 14832853149) (lf 3424565)) (node (lf 6375612447) (lf 8523341871) (lf 1630363545496281130) (lf 3506533)) (node (lf 127005875314855) (lf 127557309071496) (lf 62129856946225) (lf 15435874309)))) (node (node (node (node (lf 1597575) (lf 12482723847) (lf 1597575) (lf 1597575)) (lf 6789194545579406164104) (lf 1053955576194228418) (lf 17181909224)) (node (node (lf 1450129) (lf 119858847760436) (lf 1450129) (lf 1450129)) (lf 7583703087) (lf 14295793812) (lf 3178773)) (node (lf 1269787) (lf 1531963) (lf 778321) (lf 3440961)) (node (lf 270361) (lf 4228358193) (lf 16175177963) (lf 3457393))) (node (node (node (lf 581639) (lf 10200743953) (lf 581639) (lf 581639)) (lf 129204227498147) (lf 14832771277) (lf 210015244501054)) (node (node (lf 1220629) (lf 126456320278586) (lf 1220629) (lf 1220629)) (lf 3691405347) (lf 51133398278171) (lf 3522851)) (node (lf 120409073901723) (lf 855787295844155546) (lf 195720318058532) (lf 3342667)) (node (lf 29139809902627) (lf 13624729795) (lf 69826572574767) (lf 3506553))) (node (node (node (lf 9887797121271134814212) (lf 15704342545) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 90673421238059478307651620) (lf 14027448519) (lf 3162371)) (node (node (lf 6641530511650192507012) (lf 128658296356966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103366442524820) (lf 122060489179290) (lf 3244331)) (node (lf 14832345243) (lf 12685107357) (lf 136904835915945) (lf 3539291)) (node (lf 56627600613411) (lf 1892551) (lf 140203907735727) (lf 11274616837))) (node (node (node (lf 1302673) (lf 131951596797976) (lf 1302673) (lf 1302673)) (lf 3154468903) (lf 6107603027) (lf 3211529)) (node (lf 12282224791) (lf 855785096552431766) (lf 1826911) (lf 3359031)) (node (lf 6375596055) (lf 69823216705567) (lf 131407546245291) (lf 3424615)) (node (lf 8486285992611741450374) (lf 58829979623499) (lf 1657386792662171696) (lf 16107044869)))) (node (node (node (node (lf 873787397950718084) (lf 14630469639) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034107016) (lf 5167996997) (lf 17248919773)) (node (node (lf 1812111379) (lf 136351522422836) (lf 1812111379) (lf 1812111379)) (lf 91882494582086001678942224) (lf 1818822) (lf 3211543)) (node (lf 50031738740763) (lf 33539064422427) (lf 1585318752055590944) (lf 3178821)) (node (lf 2617548835) (lf 175926021685280) (lf 16175177933) (lf 3359091))) (node (node (node (lf 1630343) (lf 12080021521) (lf 1630343) (lf 1630343)) (lf 129205167022243) (lf 15906611405) (lf 141304358887615)) (node (node (lf 46732801155093) (lf 139650460008506) (lf 46732801155093) (lf 46732801155093)) (lf 92484965266054652776169490) (lf 12765570287955625001034) (lf 3309861)) (node (lf 981886983952629915) (lf 4094124085) (lf 196819964190758) (lf 3211601)) (node (lf 3020234789) (lf 5167947843) (lf 69826438324303) (lf 3416479))) (node (node (node (lf 1286277) (lf 16643981329) (lf 1286277) (lf 1286277)) (lf 11879686309) (lf 16040714443) (lf 3227907)) (node (node (lf 1237015) (lf 131957099724906) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 6241869853) (lf 3178801)) (node (lf 12684861589) (lf 1564735) (lf 16175145129) (lf 3473761)) (node (lf 56628003266595) (lf 13356277897) (lf 140203773452463) (lf 12214255621))) (node (node (node (lf 1433735) (lf 100066832859176) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 6107586579) (lf 3244301)) (node (lf 2214797335) (lf 136901614297269) (lf 8523604047) (lf 3522871)) (node (lf 10805829783) (lf 105015911309487) (lf 16040943819) (lf 3391851)) (node (lf 26940786663461) (lf 12175256455500821782594) (lf 132507192107241) (lf 17046683653))))) (node (node (node (node (node (lf 548883) (lf 10201653272) (lf 548883) (lf 548883)) (lf 128104447402149) (lf 129206375243971) (lf 9445818464106941382832)) (node (node (lf 927837191354318982) (lf 128654135607336) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 46734814781461) (lf 3211535)) (node (lf 101715094462601) (lf 136901614280873) (lf 17114587355) (lf 3522875)) (node (lf 14966579355) (lf 140200551833775) (lf 7584194667) (lf 3309933))) (node (node (node (lf 1122437) (lf 15704580202) (lf 1122437) (lf 1122437)) (lf 58827831861283) (lf 7315628109) (lf 17181671612)) (node (node (lf 3422773267) (lf 126456051843126) (lf 3422773267) (lf 3422773267)) (lf 1080961229026295952) (lf 991317) (lf 3195163)) (node (lf 102815008792731) (lf 11584834533905444192282) (lf 1925283) (lf 3211591)) (node (lf 11208532131) (lf 4765294659) (lf 69826572574827) (lf 3539315))) (node (node (node (lf 237585) (lf 12483436602) (lf 237585) (lf 237585)) (lf 3020251173) (lf 6376005711) (lf 140754602934462)) (node (node (lf 99516339626131) (lf 136353669906516) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136125476) (lf 122610379350219) (lf 3375401)) (node (lf 4093878299) (lf 4094074925) (lf 131407277777095) (lf 3473749)) (node (lf 99517145063587) (lf 14295867589) (lf 140203907735787) (lf 3473791))) (node (node (node (lf 918828892453732484) (lf 98966247473176) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906349229) (lf 62127843434573) (lf 3416479)) (node (node (lf 100615582834835) (lf 139654620758136) (lf 100615582834835) (lf 100615582834835)) (lf 1396146124410372118) (lf 14832853205) (lf 3195187)) (node (lf 2214846491) (lf 4228309039) (lf 61030211084331) (lf 3391845)) (node (lf 100616656707747) (lf 1044949476048404616) (lf 9372026984762097385646) (lf 14228168788)))) (node (node (node (node (lf 1597573) (lf 12080701492) (lf 1597573) (lf 1597573)) (lf 101716705222793) (lf 129207314800843) (lf 2039929)) (node (node (lf 663569) (lf 100067638165556) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 121510330671253) (lf 3326223)) (node (lf 828746454143238280) (lf 1116994424628740264) (lf 17114587343) (lf 3350935)) (node (lf 1318945) (lf 1144019321196298398) (lf 7584194637) (lf 3375473))) (node (node (node (lf 73735) (lf 16644104312) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 14832738507) (lf 69826438225983)) (node (node (lf 10403094675) (lf 139650191573046) (lf 10403094675) (lf 10403094675)) (lf 3557187619) (lf 1794139) (lf 3490077)) (node (lf 120409073885339) (lf 105015911211163) (lf 23891640356) (lf 3195211)) (node (lf 1368227) (lf 5570617411) (lf 62129856897103) (lf 3424633))) (node (node (node (lf 368669) (lf 14630920282) (lf 368669) (lf 368669)) (lf 4094009381) (lf 6375989319) (lf 141304358969585)) (node (node (lf 117108525703317) (lf 131956025983066) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674136010772) (lf 122060556427418) (lf 3522857)) (node (lf 85837127663781805736280084) (lf 103916399665309) (lf 136905372803303) (lf 3391835)) (node (lf 810740302977712260) (lf 1468216364241534982) (lf 132507192058063) (lf 1187973))) (node (node (node (lf 385055) (lf 119856968712216) (lf 385055) (lf 385055)) (lf 3288719399) (lf 16174948559) (lf 3547567)) (node (lf 12282175639) (lf 104465954168998) (lf 14832804045) (lf 3473717)) (node (lf 2080595991) (lf 8523341855) (lf 1630362445917274154) (lf 3539301)) (node (lf 100617059360931) (lf 1663051) (lf 62129856716849) (lf 15436128358)))) (node (node (node (node (lf 1335443) (lf 12483354682) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 1053962173398212802) (lf 17181909176)) (node (node (lf 1712273) (lf 126455917625396) (lf 1712273) (lf 1712273)) (lf 3288703017) (lf 120960574849172) (lf 3195157)) (node (lf 50029859676187) (lf 34638710399027) (lf 778273) (lf 3473729)) (node (lf 88521290514576) (lf 4228259873) (lf 132507057873069) (lf 3482023))) (node (node (node (lf 1122439) (lf 10201735192) (lf 1122439) (lf 1122439)) (lf 129205167038635) (lf 15906513101) (lf 1720444884026638398)) (node (node (lf 29138736029715) (lf 128655343566906) (lf 29138736029715) (lf 29138736029715)) (lf 3691405331) (lf 51133398212635) (lf 3178789)) (node (lf 120409073868947) (lf 103366643761306) (lf 1892455) (lf 3391821)) (node (lf 2751766563) (lf 1630403) (lf 69826438324327) (lf 3539321))) (node (node (node (lf 1286289) (lf 15704662122) (lf 1286289) (lf 1286289)) (lf 11611234469) (lf 14966989007) (lf 3187075)) (node (node (lf 7822122132367603810436) (lf 131956831289446) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 101167217803412) (lf 1810525) (lf 3260715)) (node (lf 10805813397) (lf 12685058221) (lf 15638257833) (lf 3318163)) (node (lf 30239724216359) (lf 15503777987) (lf 140203773485263) (lf 11275378728))) (node (node (node (lf 1433745) (lf 136349643374616) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 5704933443) (lf 3227913)) (node (lf 6715326495144419672198) (lf 104465886920854) (lf 6376087631) (lf 3408183)) (node (lf 6375858207) (lf 69823216672815) (lf 15906726091) (lf 3457383)) (node (lf 8486322021408760414342) (lf 58829174300739) (lf 13577312605488510795824) (lf 16107217008)))) (node (node (node (node (lf 73733) (lf 14630838362) (lf 73733) (lf 73733)) (lf 1400875) (lf 7315497035) (lf 17248788669)) (node (node (lf 3422724115) (lf 139650057355316) (lf 3422724115) (lf 3422724115)) (lf 97318524526761) (lf 1818774) (lf 3227927)) (node (lf 50031738707987) (lf 11584834534455804051498) (lf 1925351) (lf 3195205)) (node (lf 2885984291) (lf 1441185969645944864) (lf 16175177901) (lf 3391859))) (node (node (node (lf 1122313) (lf 12080783412) (lf 1122313) (lf 1122313)) (lf 837765199746654370) (lf 8707854109071898132676) (lf 141304358756543)) (node (node (lf 46732801187861) (lf 119860995244116) (lf 46732801187861) (lf 46732801187861)) (lf 1482805) (lf 104575551798932480008470554) (lf 3162407)) (node (lf 981886983818403986) (lf 4094124077) (lf 196819494158374) (lf 3244369)) (node (lf 3557105701) (lf 5704818755) (lf 69826438324271) (lf 3359103))) (node (node (node (lf 1417349) (lf 16644186232) (lf 1417349) (lf 1417349)) (lf 12685025453) (lf 14966972615) (lf 3260675)) (node (node (lf 30238247673875) (lf 136355146301546) (lf 30238247673875) (lf 30238247673875)) (lf 30239992635415) (lf 51133398294605) (lf 3211569)) (node (lf 14832345237) (lf 4228341815) (lf 16712016041) (lf 3490145)) (node (lf 56628540137507) (lf 15637995657) (lf 9372026984762366017742) (lf 12214902838))) (node (node (node (lf 1695879) (lf 102265856147496) (lf 1695879) (lf 1695879)) (lf 7449600047) (lf 12470404363979179180050) (lf 3260685)) (node (lf 1677893641) (lf 101717107875993) (lf 8523603999) (lf 3359035)) (node (lf 12819112095) (lf 105015911309471) (lf 16040943787) (lf 3441003)) (node (lf 1333091880732508196) (lf 12175328513094859710530) (lf 141303419347177) (lf 17046741118))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11274616839) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168335497) (lf 129207314784459) (lf 9445818463007429755056)) (node (node (lf 139273) (lf 131952670539816) (lf 139273) (lf 139273)) (lf 12819226791) (lf 5704818709) (lf 3244303)) (node (lf 101715094446217) (lf 136901614280857) (lf 14967070879) (lf 3277117)) (node (lf 12819095703) (lf 140200551833759) (lf 62129722712109) (lf 3342701))) (node (node (node (lf 1220741) (lf 16107044871) (lf 1220741) (lf 1220741)) (lf 10994520702001000833058) (lf 100344827939109294114947140) (lf 140753327849660)) (node (node (lf 5570256915) (lf 128655075131446) (lf 5570256915) (lf 5570256915)) (lf 1080961228892078224) (lf 696345) (lf 3244315)) (node (lf 120407194837147) (lf 105016045559979) (lf 128658297077922) (lf 3227975)) (node (lf 11476967587) (lf 5033730115) (lf 62129856929871) (lf 3252619))) (node (node (node (lf 368657) (lf 14227767313) (lf 368657) (lf 368657)) (lf 3288703013) (lf 7449747535) (lf 140203706269886)) (node (node (lf 117108525670547) (lf 139652204838996) (lf 117108525670547) (lf 117108525670547)) (lf 1387141674136125460) (lf 122610379350171) (lf 3408169)) (node (lf 2214830101) (lf 4094074909) (lf 15503777959) (lf 3490133)) (node (lf 99517413499043) (lf 954875284410613892) (lf 132507192090831) (lf 3506559))) (node (node (node (lf 253969) (lf 100065759117336) (lf 253969) (lf 253969)) (lf 8707709976289488486564) (lf 7583965263) (lf 3449251)) (node (lf 10268893331) (lf 1396149973036613654) (lf 121510733455517) (lf 3375413)) (node (lf 2214846487) (lf 4228309023) (lf 59930564976683) (lf 3424613)) (node (lf 100617059377319) (lf 127556637982856) (lf 1974385) (lf 14630469637)))) (node (node (node (node (lf 1204359) (lf 12214255623) (lf 1204359) (lf 1204359)) (lf 128104984289417) (lf 129207314768067) (lf 3080313)) (node (node (lf 1187977) (lf 102266661453876) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 14765695172) (lf 3391763)) (node (lf 828750302635278472) (lf 1116994424628641944) (lf 17114587295) (lf 3375425)) (node (lf 270367) (lf 1144019321196232862) (lf 7584194605) (lf 3408241))) (node (node (node (lf 188423) (lf 17046683655) (lf 188423) (lf 188423)) (lf 129204361732267) (lf 15906480331) (lf 210015244632158)) (node (node (lf 10403111059) (lf 116560715481146) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 52233044189267) (lf 3359007)) (node (lf 102815008776339) (lf 104466222637226) (lf 23891312676) (lf 3244363)) (node (lf 1400995) (lf 13624713411) (lf 62129856897071) (lf 3449251))) (node (node (node (lf 630813) (lf 15435874321) (lf 630813) (lf 630813)) (lf 7315234853) (lf 7449862223) (lf 17249018097)) (node (node (lf 117110136316053) (lf 136354072559706) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447573) (lf 999920078253801626) (lf 3162411)) (node (lf 10537361557) (lf 12685107381) (lf 16175145191) (lf 3440987)) (node (lf 810742502000967812) (lf 1630403) (lf 132507192058031) (lf 10200743941))) (node (node (node (lf 647215) (lf 126454038577176) (lf 647215) (lf 647215)) (lf 4228259887) (lf 16174948557) (lf 3383707)) (node (lf 10671546515) (lf 104465954168982) (lf 14832803997) (lf 3506485)) (node (lf 4228112411) (lf 69823216705591) (lf 1630363545428901930) (lf 3359079)) (node (lf 127005875298467) (lf 43435877294147) (lf 62129722499121) (lf 15704342533)))) (node (node (node (node (lf 1597587) (lf 14227767303) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 1679437) (lf 16712007864)) (node (node (lf 1204243) (lf 128654940913716) (lf 1204243) (lf 1204243)) (lf 7583703085) (lf 120960574849172) (lf 3227925)) (node (lf 32437539397651) (lf 34638710399019) (lf 6376005665) (lf 3522881)) (node (lf 88521290481808) (lf 4094042145) (lf 15906726093) (lf 3506545))) (node (node (node (lf 1237127) (lf 11274616849) (lf 1237127) (lf 1237127)) (lf 102816082649251) (lf 14832738501) (lf 1720444884026638398)) (node (node (lf 46732801122323) (lf 131953878499386) (lf 46732801122323) (lf 46732801122323)) (lf 3959840803) (lf 52232909905947) (lf 3195173)) (node (lf 837756402579759250) (lf 104466155389082) (lf 61029808136231) (lf 3440973)) (node (lf 3557072931) (lf 1663171) (lf 61030076833871) (lf 3187075))) (node (node (node (lf 1417361) (lf 16107044881) (lf 1417361) (lf 1417361)) (lf 12684992683) (lf 13893198023) (lf 3195139)) (node (node (lf 7822230220957683957892) (lf 136354877866086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 103366241058964) (lf 6241869909) (lf 3309867)) (node (lf 12684894365) (lf 12685058205) (lf 16712081641) (lf 3375457)) (node (lf 56628003282983) (lf 15503843527) (lf 140203773485231) (lf 12080021509))) (node (node (node (lf 1695889) (lf 139648178307096) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 5704933395) (lf 3178765)) (node (lf 1253401) (lf 101717107974313) (lf 8523604059) (lf 3424567)) (node (lf 86441664369572614550798358) (lf 69823216672799) (lf 15906726059) (lf 3539303)) (node (lf 8486322024707295297670) (lf 58829979639883) (lf 1657386792661942320) (lf 16643981317)))) (node (node (node (node (lf 172037) (lf 15435874311) (lf 172037) (lf 172037)) (lf 58827831877675) (lf 5436448837) (lf 15906611389)) (node (node (lf 5570207763) (lf 102266795671606) (lf 5570207763) (lf 5570207763)) (lf 132503030849705) (lf 1622166) (lf 3277079)) (node (lf 10404224882845128286226) (lf 11584834534455804051482) (lf 1892547) (lf 3293509)) (node (lf 2886000675) (lf 175926021586976) (lf 1080994218401956012) (lf 3424627))) (node (node (node (lf 9739988966106397196292) (lf 12214255633) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1053937981860438178) (lf 1695823) (lf 140203773386943)) (node (node (lf 83418980732527781374738436) (lf 126458065109076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538661834789) (lf 12765570287955625000986) (lf 3211559)) (node (lf 1286173) (lf 4094124061) (lf 1612349146650951718) (lf 3162451)) (node (lf 3557138469) (lf 5704884293) (lf 69826438291535) (lf 3383707))) (node (node (node (lf 1417373) (lf 17046683665) (lf 1417373) (lf 1417373)) (lf 15906250925) (lf 16040714439) (lf 3293443)) (node (node (lf 30238650343447) (lf 139653681234026) (lf 30238650343447) (lf 30238650343447)) (lf 34638307581975) (lf 6241820749) (lf 3244337)) (node (lf 14832607389) (lf 4228341807) (lf 1117024664621465768) (lf 3514795)) (node (lf 56628540203047) (lf 15637979273) (lf 9372026984762366017710) (lf 12482723845))) (node (node (node (lf 1433759) (lf 116559507521576) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 1744981) (lf 3293453)) (node (lf 10330320810210796666888) (lf 136901614297257) (lf 69825364451407) (lf 3391803)) (node (lf 14966595743) (lf 140200551866551) (lf 15772246187) (lf 3457387)) (node (lf 1333088032240467976) (lf 120410416455883) (lf 9445818464107210014896) (lf 139271))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x127a473c0cf0925 0xbf408748e981da 0x1e6c3df87a891d7 0x1c2476c60b0c1e) (w 0x1ee434248ef8d0a 0x23c600380710cae 0x126a479c1dd03be 0xdbc31848f587a6)) (q (w 0x23e628484ca91ef 0x165c03248fb881a 0x6c429648fd8b32 0x1bca480c58311ff) (w 0x24163d489038f7e 0x1edc33b490785c2 0x1c484c0530ca6 0x148c292801a9217))) (q (q (w 0x194e3298006921b 0x19e2487c5a30a75 0x1a1432cc0530cb2 0x24461a988fc8cf3) (w 0x2422489c4e900c9 0xb82484c007037e 0x19a43b4491583b2 0x24663d8852b122f)) (q (w 0x191a48dc1350999 0x1dd248ec3830a1e 0x248637c891f8f2a 0x1eaa491c2e10a76) (w 0x249e3b289258f76 0x1744494c64b0c81 0x24b61dc852e9257 0x1b12497c42f0c41)))) (q (q (q (w 0x7f43b789318f7e 0x24d6290801a9267 0x1de249bc28b0109 0x16142b547798f7e) (w 0x24de22f89369273 0xb8a49dc26b044d 0x1bdc163839b01f2 0x19bc33386e70e1e)) (q (w 0x24f615487bd0f86 0x1dba497c42d125d 0x14f4373893f8f7e 0x250615481d90592) (w 0x1aa436ac7890da9 0x25161e9849e9287 0x1f8a4a3c2fb05e1 0x2494374494988e6))) (q (q (w 0x252e2e58604924b 0x1f0a393c7a70e4d 0x1d94297494d8f5e 0x25461e4849e929f) (w 0x254e010801f0591 0x19bc37e49558556 0x1b063d386c08dfb 0x128a4abc7950f61)) (q (w 0x1ebc3c849598a0a 0x1efc3de495b8f5a 0x18c44afc7a912bb 0x258e48b86ec92c3) (w 0xc1430b49658a5e 0x1da43ca874492cf 0x253e332894e8e8b 0xbc2335c66b0e8d))))) (q (q (q (q (w 0x1ba4164474785ee 0x25ae3d589698f76 0x1b2a378c66d0de1 0x13dc319495792ae) (w 0x25be332877092db 0x1b1a4b8c9030dcd 0x24c43de4973929e 0x172c321497583fe)) (q (w 0x140c20684d292ef 0x1b9c3df879a92f3 0x19a4365497b8c16 0x19bc3c685f292fb) (w 0xd3c198497f8f7a 0x19bc3de86329303 0x1ee435249838dce 0x1c409086850d4b))) (q (q (w 0x18cc22786308d0b 0x261e0c58390930b 0x183a4c4c55d12cd 0x1c4a4c5c6670f5a) (w 0x183a4c6c7ad0f5e 0x2646337898f8f52 0x265631889938f7a 0x18ca351c7b70d45)) (q (w 0x199c3d649979326 0x1bcc3df870e9333 0x26761e2848e9337 0x184a2a0c5b50a81) (w 0x16ac318499f8aae 0x268e4a686309343 0x258630785ab12c1 0x192350c75f0d41)))) (q (q (q (w 0x1eec3b249a58b3a 0x26a64c9862e934f 0x183a4d5c7bb0dd1 0x111c317496b92d6) (w 0x26b64d58710888f 0x14e24d7c2fb0c29 0xa1c04249b18792 0x18bc4ae87569367)) (q (w 0x14342ec8640936b 0x26e61e8849e936f 0x80a4ddc9a70d8d 0x1f4c3f9829912e6) (w 0x185430982ff0aae 0x25ce0118021003a 0x14ea4dec37f0661 0x16ac29c49bf8b56))) (q (q (w 0x26962cd89a49383 0x270e01180210a5d 0x14ba4e2c4fb0c69 0x271e3de866f0ec6) (w 0xbfc4e4c55d0c2d 0x27360e881fe9397 0x273e0c58287071d 0x1b224e8c95d0ec5)) (q (w 0x16fc31749d38f5e 0x1b3633686cc93ab 0x263c337876f0a79 0x275e09a8336931f) (w 0x198e03886630d19 0xe7a223c445088d 0x24fc3b1468d8a2a 0x276e13082d493b3)))))) (q (q (q (q (q (w 0x18524eec3070c2d 0xda431949df860e 0x278e4b182cc93c3 0x183a4f2c7bb0d8d) (w 0x18c24f3c6650f56 0x279c37449e986d2 0x27ae3d8860e93cf 0x1ba2365c6cb0cd2)) (q (w 0x13ac48949e593ca 0x2bc27581369227 0x27b626984cb0946 0x10424f7c437078d) (w 0x13bc4d249f1925e 0xf1a4f9c6250c46 0x1caa4fac3af0856 0xfcc485472b8f6e))) (q (q (w 0x12ec08c811d07f2 0x27de10f8225097e 0x170c34587550f15 0x2ec16345c380e2) (w 0x194e32a86528f17 0x13cc27b84cb1099 0x19de33b80528cab 0x254049864b1295)) (q (w 0xaac19d82c49297 0x27ee19d839a93f3 0xe7a05cc0b9058d 0x27a24fec18f06ce) (w 0x10741fd49ff8b6a 0xb8a20ec56f0ad6 0x91c1d04a018552 0x19e40384a03849a)))) (q (q (q (w 0x28160c983a08cf3 0x14aa32bc7b90cad 0x268c37b4a078b0a 0x282e19c82d09413) (w 0x1624506c3bf0a55 0x28462c18628941f 0x132a509c35d05c5 0x16d429d4a1589e6)) (q (w 0x286617d82d0942f 0xb8a50dc1fb0be5 0x16d429c4a1d8562 0x28863b1852c943f) (w 0x1c5a511c7bd0cde 0x1f241cd866d8cda 0x289632586208e2f 0x25b2513c64b0c45))) (q (q (w 0x104c2694a2986c6 0x19943b2852c9457 0x288c3174a2d8f56 0xce43144a238b4a) (w 0x28c63df86e6945f 0x132a511c5851445 0x16943174a3389ca 0x28de2d08538946b)) (q (w 0x20e451cc2990be5 0x26bc1c44a3b860a 0x28f603a8073069e 0x160426283b70821) (w 0x8f2262c07700b2 0x18842628327035e 0x15c32186410c46 0x6f416444c580ea))))) (q (q (q (q (w 0x290614c8200947f 0x24d2521c1bd0599 0x24d640087cd0a3e 0x29161da83b107c9) (w 0x291e00a80170a4d 0x1e6e337879b0c15 0xcec18f4a498552 0x29360ee853a9497)) (q (w 0x1dca527c0ed021d 0x294e3e18a518f5e 0x1f0c37bc7af0ded 0xda44f082e114ab) (w 0x14ec4b7879c94af 0x14ea4b7c1d90c16 0x157441c8a5983b2 0x297605d82c894b7))) (q (q (w 0xfa252fc4a71069 0x25404783d30aa2 0x2172531c85114c3 0x160c2954a65894a) (w 0x29a64d883e894cf 0x288a535c095011e 0x14ec41c85851436 0x1e343b98a6b0aba)) (q (w 0x1ef43e1866f0cce 0x18ba50dc5ab0c5e 0x1dcc3338a238f86 0xf8c1e4853914d7) (w 0x286c42a8523078e 0x1f3453088510b56 0x13cc04a808f00b2 0x286e4248a6510c2)))) (q (q (q (w 0x2174532c64f133d 0x15343024a6d894a 0x29be04a80930c9e 0x24c302861b0c01) (w 0x155c42e4601812a 0x29ce2be833694e3 0x212450d8a6d10b1 0x286c28284f09437)) (q (w 0x14b250dc05900aa 0xee42494a6d837a 0x29de325899e94eb 0xe7c17c81931069) (w 0x20e40de81fb107a 0x150c428853d0ab6 0xd6c175849f0792 0xc34067830e94f3))) (q (q (w 0x124c53c855b061b 0x1c4c296852b0772 0x1994333876f0eca 0x1ea43d587ad0cde) (w 0x160c2fd860f0c86 0x1dbc53447ad90ba 0x214430787a90cde 0x1eb4300894b0b42)) (q (w 0x192c50d8095011e 0xf8a300ca7710ba 0x43c0888499091a 0x23c30084a9106a) (w 0x29dc42e80950122 0x23a442046019436 0x14ec29c81d90792 0x183c3d4866f0ede))))))) (q (q (q (q (q (q (w 0x12a441a855b1072 0x16842e5885114e2 0x192c30086070c06 0xb5a300c0950126) (w 0x168432146078192 0x14ec4a5c35b0f5b 0x29a6379876f05c2 0x29c61ad87ad0be5)) (q (w 0x28da53ac0b314e9 0x21541f184c50792 0x14bc2c185850772 0x25404781bd14da) (w 0x1b9c337876f0c92 0x131637686690ed2 0x296c14c894b073d 0xbec41a88410326))) (q (q (w 0x1c44262883d13be 0x1ba433786650ede 0x181a262c6490dce 0x199448687651202) (w 0xe7c31187110b3e 0x15c3e6835b147a 0x19a6324880100b2 0x1ba619c85830c45)) (q (w 0x1c3c3c683a11476 0x168429d876f0cde 0x76414c86690c86 0xbec41a88410326) (w 0x192430a885913be 0x21142b9832e8cd3 0x15ce19c833b0c46 0xcdc3a58113097d)))) (q (q (q (w 0x1c3c422866f0afa 0xb141d086090556 0x15ce41e81930ae6 0xaa40fe893114d1) (w 0xc04420876983b2 0x192414c8573106a 0xaa41624573907a 0x18fc2b985e09203)) (q (w 0x2164279807700ea 0x27e4422457390a2 0xa643b4884106fe 0x20f40de85730c86) (w 0x185442c84c50cd2 0x131642886490c26 0x13122b9c0db12a1 0x1316282884d14c2))) (q (q (w 0x131431fc55d1071 0x2152262c6490c26 0x14e42d186698a4a 0x30c00d885110b2) (w 0x12641e783d30216 0x23c40087cd0792 0x1ea4337876f0122 0x19a23b4c85d0c1e)) (q (w 0xee41e1801b140e 0x1da424f83e301ce 0x25404788010f9a 0x183c3d586650eca) (w 0x216450d84c510ba 0x20d2334c4d50c02 0x131442e86690952 0x131626a86011436))))) (q (q (q (q (w 0xb12300c5a30a71 0x13942884669837a 0x1da650d807700e6 0x24c60768301021d) (w 0x1da250dc091011e 0x1efc3c644c5898a 0x178251bc7bd0ed3 0x20043e68935121a)) (q (w 0x212251dc07700ea 0x29ee2728a79894a 0xb1a51dc1351475 0x199e33380b30dd6) (w 0x29f600b81351455 0x200406780c901e9 0x6c42974a7f80e6 0x29fc24982d70772))) (q (q (w 0x36c17182a9107a 0x19943798765093a 0x183c3d487ab0cde 0x1996420835b098a) (w 0x14e2337c75f0eb9 0x1c23aec7950eea 0x161429646878d0e 0x29fe1b186308ecb)) (q (w 0x17dc540c7950f25 0x2bc24e4a838f8a 0xd8c42283310272 0x2a161ad807300aa) (w 0x298a543c5ab10b1 0x1f0c3d787731382 0xf2442684f70c66 0x18ca531ca850936)))) (q (q (q (w 0x2162544c9c114a6 0x1924327886114c6 0x184a531c4c50c3a 0x15741f44a8b8aa2) (w 0x17cc14c8a8d9072 0xf243e287950f26 0x21442d58a890c66 0x2a3e04a808f1516)) (q (w 0xd8c4228577065d 0x160c2cf8a8f06b6 0x13dc02b80590c46 0xb32547c5e7109a) (w 0x1b24375820301fa 0x6f41d087130f5e 0x20d441c81930532 0x185441e830105fe))) (q (q (w 0xc2441c40fd935e 0xe640c98299106a 0x1c3c30a86c98736 0xda44f087bd0f7e) (w 0x2a3c19c80fd1082 0x1e7a07ec84d09ee 0x1ef6305862f129a 0x36c24e48358b56)) (q (w 0x2152547c2e3129b 0x29bc2c988510b6a 0x25404985a10c06 0x3f44cf885894df) (w 0x2a0438a40fd94c6 0x26bc52d88409523 0x1d9c3b98a6d107a 0x28e2549c55d1072)))))) (q (q (q (q (q (w 0x20e454987af0f22 0x214442c86130aba 0x1ebc3b98a5a9527 0x1b241bf87131082) (w 0x188c19c8a3d06b2 0x15c02a8a930b06 0x214442c85a106b6 0x191430a86130aa2)) (q (w 0x28c453446c98c82 0x210415481d9058a 0xd6441e837f037a 0x20e43118339147a) (w 0x172c2ac85fb10a2 0x191430986410d92 0x15453180fd10c2 0xe2207ec4c500ae))) (q (q (w 0x164c42a45fb869e 0x24c2d085b50c06 0xf2424d46c9812a 0x1dcc51ec5391463) (w 0x298e31787c30f5e 0x28f2364c4f70d92 0x29a63d887950eea 0x3f442e84c50c1e)) (q (w 0x1b2443086410b42 0x1b26428884d098a 0x218427b8a85132d 0x2134262861d0c96) (w 0x1b2636480fd10ba 0x2a1632585cb0c81 0x1b2626288f50d91 0x23d442885ab14c5)))) (q (q (q (w 0x3c44864a6389ee 0x190442a861d0cca 0x14e42d085a30c8e 0x183c3d887950eea) (w 0xf2424e87cd1002 0x216453188610936 0x213407e885d0d92 0x23d442840fd898a)) (q (w 0x16427884c501fa 0x2bc198405580aa 0x1cc40080f501fb 0x1b261ad86308ccb) (w 0x24d4486c9c110a1 0x29ee53d805494c7 0x1694428851d10a9 0x15fc19b4a938b56))) (q (q (w 0x2a5e5498630952b 0x1bca54cc7190df5 0x134a379c2e71322 0x29f419b89918afe) (w 0xb8c49089c09537 0x21142ab82b110b2 0x1dc02c80af1536 0x2a6e42883c901b6)) (q (w 0x1dd429f8a6f150d 0x76417186f90f2a 0xc2441e88390552 0x214454d80f5060e) (w 0xf2406d80731002 0x18543098a611082 0x217424e849b06d2 0x2104262805514f6))))) (q (q (q (q (w 0x211418386648a7f 0x210415482b1107a 0x29844d088508ccb 0xb8c37d87190f92) (w 0x218442080db0cca 0x1d743e2466590b2 0x2a5c54988510df7 0x216433286170a86)) (q (w 0xda429f861d0c9e 0x1d403988410722 0x217424d83c9093a 0x14fe43084c514f6) (w 0x212429f8a1b14bd 0x15453d885d09ca 0x17842bd84d28a7f 0x184c2a285571476))) (q (q (w 0x1dc32083890936 0x127430a82eb00e6 0x192402a84c50c8a 0x1d453d885d0a7e) (w 0x13163d7876680ab 0x17e229fc7af0e85 0x192432046658532 0x1d7615582c48e87)) (q (w 0x1d9e013802b0929 0x1dd6013815b1349 0x268629c89d90a55 0xb1250dc3af0825) (w 0x1edc3414a3b92c6 0x26ee4dd81fe8d07 0x28ee0de8a3b14d9 0x297e1c3850f0c89)))) (q (q (q (w 0x298615582a9113d 0x124a537c1870939 0x27cc53dc0270056 0x174c1c0864293e7) (w 0x2a5e1bf82f4950f 0x182a4d9c0391365 0xd74170479d8f3a 0x56c06a4a9b8562)) (q (w 0x127a54ec2d505a2 0x2a860878a9f87ba 0x2a8e030806306b1 0x826105820907d5) (w 0x82e27784ed00c9 0x1dca552c9250589 0x1bec31847739346 0xe3403f838a8df7))) (q (q (w 0xe360c5849c8717 0x24bc03249a3830e 0x1334265826502a2 0x2aa62728625154f) (w 0x2aae030805f0b3d 0xc7a556c1ef05e9 0x1c8a557c2b106de 0x12a443547238f6e)) (q (w 0x18662ae86189563 0xf8a3b4c7690edd 0xee43b7c3c908c6 0x2ad628286469567) (w 0x126a55bc3cf0935 0x13cc3174ab989e6 0x2af61e7849e9577 0x18ba55fc23b065d)))))))) (q (q (q (q (q (q (q (w 0x2b0e27b8ac18b6a 0x43a562c255065d 0x6ac1974ac78082 0x42602081089593) (w 0x2302565c1a7039d 0x1ee438e4acd8b0a 0x2b3e11c832e8e3b 0x2b46137826d05c1)) (q (w 0x2b4e06d83c90941 0x1a38fc7550e3d 0x1e543ad46578cae 0x1d5433f475b8f26) (w 0x13f4319467f80a6 0x9f413d82e08f27 0x2b5e12c823e95ab 0xcba341c68300e1))) (q (q (w 0x6141984ad9846a 0x1dee3dd877a95b7 0x1342375c7af0dd5 0x1e543bf45798af2) (w 0x2b762a986168eff 0xe6a51bca370c61 0xac4fa4adf8326 0x286e2158a1a93eb)) (q (w 0x72a0e6c0290399 0xa40e741cb8052 0xf1e01583c6839f 0x7da0f9c03903e5) (w 0xe40fa41f78072 0x656048819483eb 0x362151c0930545 0xdc07a40d9804e)))) (q (q (q (w 0x24de01d893681eb 0x10a49dc2431275 0x2440cb4043806a 0x65e04982a68123) (w 0x35a152c0930549 0x9c06a40d7804e 0x34e01380d281ab 0x27ba153c09508e1)) (q (w 0x95456544718056 0x11ae046846a93df 0xf0200ec01d007d 0xcc1e6403f8046) (w 0x78601881e08783 0x2fa0e0c0210381 0x22c14d40bf803e 0x38e01780e28537))) (q (q (w 0x18621e6c309158d 0xc44794ac78612 0x196e32d800691e7 0x1a32ec65d000d) (w 0x1984003465f8cbe 0x198633e8052800f 0x14a33dc67b00a5 0x1a2403840538d02)) (q (w 0x1c634580708cfb 0x2a2340c6910151 0x1ab40a640a98d1e 0x536355814c8d13) (w 0x5da345c6af02ed 0x1acc0d141778d62 0x94e36c82528347 0x109a15dc6e50575))))) (q (q (q (q (w 0x1cd4213468f8e6e 0x1a463a0847c884f 0x182a23ec73f08f9 0x1e7c30546ab8f42) (w 0x1abe3d1860a8d5b 0x94a305c7a50c15 0x1d7c3a842538f2a 0x1a263af86888d63)) (q (w 0x1a02359c7190e09 0x1c640bb46818e32 0x68e38c81a282ef 0x1a2a36cc7bf0e95) (w 0x1eec37f468b8f7e 0x1bfe3dd874c8dcb 0x532054c7bb0151 0x1eec213414d8f76))) (q (q (w 0x1c163dd879c884f 0x1af2356c7af0d59 0x1edc36746bd8f6e 0x11f63db847c8d9f) (w 0x1ada34ac7b90d29 0x1ee436846b78f72 0x1c663dc872c8da3 0x19d215dc7b90575)) (q (w 0x1e9c34b46758f4e 0x1a763d3869c8d2f 0x1d2235cc7a70d71 0x1e9c32d472d8f4e) (w 0x1b863c486e08cb7 0x198232ec7890cb9 0x1e2433e46618f12 0x1cc63aa87308cfb)))) (q (q (q (w 0x1c232fc7550cbd 0x1c3400340718eaa 0x14e3868052800f 0x6a01bc0370035) (w 0xd400d407d80fa 0xe601c801a806b 0x6a01dc03b0035 0x1ec00d407980f2)) (q (w 0x1c36400801a80f7 0x6a39ac81d0035 0x202400d4737902a 0x1d06410801a8e7f) (w 0x6a3a4c8050035 0x209400d474b901a 0x1d46418801a8e9b 0x6a3aac82d0035))) (q (q (w 0x206400d475f9022 0x6e414801a8f13 0x212007c00f0109 0x4c04240118022) (w 0x2163e580848027 0x76043802d0039 0x27ba021c0250085 0x9401a47958052)) (q (w 0x1c363e6870c806b 0x1cd2042c7cd0109 0x1f8439b47358fd2 0x1cfe3ea873e8e6f) (w 0x1d223a0c7ed0e81 0x1f643a547498fa2 0x1d363f8874c8e97 0x1d523a8c7fd0ea1)))))) (q (q (q (q (q (w 0x1f743af47558ff2 0x1e263f287888ebf 0x17e200dc7f50035 0x14b23adc51b0eb6) (w 0x266c1cc479d8376 0xac41ae81d905c2 0x1e861ae83988f3f 0x185a3d1c2ab0cd1)) (q (w 0x9840e547a58aa2 0x22323d3c2d505a6 0x4da3d7c8650602 0x3c417747b780c2) (w 0x124c0ae848e8f73 0x1efe09b84d08f77 0x124424780d11436 0x1f860d482d08f97))) (q (q (w 0x18ca3f4c3c307c5 0x278444f47f586de 0x20160c281369003 0x18ca404c5a30ad1) (w 0x2006400880d86c6 0x127a408c1930a35 0x239240ac03b006e 0x206645588b90fea)) (q (w 0x218a40ec1850271 0x119c33c4821940a 0x2af440a482588d2 0x115422e83e89053) (w 0x14342878012905b 0x27be11785809063 0x1e8a565c2b105c1 0x1a9447747a38676)))) (q (q (q (w 0xd8c4c187a295c3 0x2b8e38287c09307 0x1a743434ae58fea 0x94e2c5825295cf) (w 0x1b643bc89f70ad5 0x2bae14c879e95d3 0x4c00780110e69 0x1a5c33d484d909a)) (q (w 0x2bbe08e890a95db 0x94a578c3010c29 0x6ec19e8295043e 0x2fc32e869884a7) (w 0x1ef62da87bc95e7 0x1a9a57ac36f05c5 0x59409080bf0d2e 0x2b7c1cd81410136))) (q (q (w 0xe6257bc2c7063e 0xdbc48a4af98532 0x2bf633687c895f7 0xc7257fc15f09e1) (w 0x2c06380874f13ee 0x23c2581c2990bed 0x2c1623d84790236 0x2812583c1d9142d)) (q (w 0x6e41624b098532 0xbba1a0c3410373 0x16d44d44b0b81da 0x2c3e19d82c6961b) (w 0x2c460eb81d311e1 0x1272589c4790e09 0x26ac3d14b1581da 0x222c58bc60f0f56))))) (q (q (q (q (w 0x14bc53a82c89633 0x22b258dc9a71356 0x28143d088770602 0xa644cf88e2963b) (w 0xcec4d58711163a 0x2c6447286150f46 0x1eaa58cc89d1116 0x2c6a58fc60f1636)) (q (w 0x207c33c4b21837a 0x23d44644b23909e 0xf2458d8771143e 0x13cc27b81bd0936) (w 0x2c9658c82ab1306 0x1fd2593c4f71619 0x257e43d860f12be 0x218c594c0ed1289))) (q (q (w 0x2c9c441895f0952 0xcec410495f89ee 0x21ec0f0830104da 0x127c35f80db15ea) (w 0x14e40db83c90cae 0x294458d866d142e 0x1f0c3e087c90dee 0x1ef4317847b08f2)) (q (w 0x201c3e982ab0b6a 0x1afc54588828d7f 0x13dc4af88890c2a 0x1afe58c8b251102) (w 0x2fc11486d50d31 0x21ec1238ad1036e 0xc041cc875d058e 0x218c19d82ab0c2a)))) (q (q (q (w 0x1b5430788888dab 0xc7456f8119023a 0x2664372866d063e 0x1f043e486eb0dee) (w 0xd8c19d86330f86 0x2c6423f888109ee 0x21b235fc6bf0556 0xb8c56f88a30602)) (q (w 0x1b9c4d589030e22 0x36c1b187a30676 0x13dc4678615093a 0x1b564c182ab09e6) (w 0x1e1e2c880530f0d 0x2c6435f8b170da9 0x1b561b189968d7f 0x2262410c47b0cb5))) (q (q (w 0xe6c14c833913e6 0x22524afc83d073e 0x1ebc56581d91516 0x257e30a895f0326) (w 0x19b44af86d51135 0x18cc3e187c90dee 0x21e444984f706c6 0x253235fcb190d7e)) (q (w 0x2b8c319495f89e6 0x11cc27b82ab06c6 0x22224cbc88110fe 0x11dc3294b17894a) (w 0x1bac3d14b1988ea 0x260a593c7c3164b 0x25c43d14b2b89ee 0x228c1b182e312e3))))))) (q (q (q (q (q (q (w 0x185424e830101b6 0x13cc15584a710da 0x13dc45e88cf09ee 0x14ba593cb27101a) (w 0x2cb61648485890a 0x19621a0c2ab0681 0x22f2597c4e109be 0x1b5427b8b31894a)) (q (w 0x265e35f8997164e 0x236414c854d11c5 0xaac4bd87a2964f 0x2cce46384731116) (w 0x234259ac4a511c9 0x265e35f89971666 0x295a599c6b30f91 0x1544158889503b2))) (q (q (w 0x129c30986150f5e 0x224c27b8891166f 0x2ce4252889a9673 0x265c44e889110f2) (w 0x56c1ac46bf8d7e 0x12424cbc2650922 0x2b44024b3989ca 0x56c032892f09a2)) (q (w 0x9943b38aa91672 0x2aa627286250c42 0x188259dc4591435 0xc4c2728625132e) (w 0x2cf647e8622932f 0xce431185830a59 0x6f426286eb0eba 0x18945538620967f)))) (q (q (q (w 0xa644cf88c2954f 0x188c19c83630732 0x230c2d28a389683 0x160c47e89a51182) (w 0x2cfc38987911682 0x260c2798aa709d6 0x1a1a59fc8490fca 0x50414880bf0d2e)) (q (w 0xe6456f839b0136 0x1a120a0c2c7063e 0x2cfc43f429184ee 0x2aa44634685932e) (w 0x1a16189868510c2 0xaac1b1833b15ed 0x1f0437287c30dd6 0x1afa57bc7c90cda))) (q (q (w 0x6f429946858d0a 0x6f44f3875c967f 0x2d0e34a80be9683 0xaac1b1833b0281) (w 0x1ed44d586e50cda 0x13f427d860f0f56 0x21fc40b88471306 0x2d162c4856a8283)) (q (w 0x2d1e2c684690be1 0x5064cb81411189 0x139431283391681 0x50444588c711ca) (w 0xc8c04d81208283 0xc8e35286d10452 0x265e009800f0071 0x50635f86850281))))) (q (q (q (q (w 0x26c090826b15c1 0xc7c18e82c70732 0x1bac15583630676 0x19b43e086e50f86) (w 0x2f416346858f92 0x2d26155834315c3 0xfbc2c68469084d 0x19841de829b09be)) (q (w 0x1a9c354865b0dc2 0x1bc04d819d0242 0xc7c18e875d058e 0xd8c19d86850732) (w 0x19b43e086e50556 0x1f0c3758b490f92 0xcec0c7839a87df 0x109c0df83ee884f))) (q (q (w 0x1f4c41b84ad0eba 0x1bac19d8363100e 0x18cc3e4866d0f86 0xfbc31844df86c6) (w 0x1f4c41b84ad06c6 0x244c12084fd100e 0x1f5426f84f3154e 0x149440a43ef9072)) (q (w 0x134c22b83b30826 0x126c07580e7026e 0x26b41634685893a 0x2ee05d8adf1697) (w 0x18b419d868510c6 0x13a4155831307de 0x137c2798aa709d6 0x1ab21f7c8390faa)))) (q (q (q (w 0x121c29947d588ea 0x2d3e0de83ee969b 0x13141558b4d0591 0x1d7419c86230b06) (w 0x2d3c53f87c30dd6 0x1743428872969b 0x4844a1822880bb 0x2d3e4c183ee9287)) (q (w 0x1725a8c5570bfd 0x2d4456f83990532 0xd644d5825d0e22 0xce455184eb0eba) (w 0xc4c2d086230c42 0xaac19d8a3a80bb 0xe6a5a8c5831477 0x2d4402e4b538a2a))) (q (q (w 0x6f45a784f30c5a 0x196a02ec3ef169a 0x20ac1f7c6a70faa 0x67405b84a50242) (w 0xc7c18e875d058e 0x1b941b1833b084e 0x254c3e4866d0f82 0x1f0c3758b490556)) (q (w 0x254e256880d0d4f 0x1b9418f82910639 0x2b5457380e2969b 0x2d3437a4ae785c6) (w 0x2dc415885b15ce 0x2d361558b49058e 0xb8c57380a1063d 0x2d3437389030dfa)))))) (q (q (q (q (q (w 0x2d36155882b10b6 0x2c5e02e81bd162d 0x1d744d5871116a5 0xcec02e8953162e) (w 0x2664380405d86c6 0xce4089831e92a7 0x9c413d81fc962f 0x21c0458202969f)) (q (w 0x7bc1eb899696a3 0x28863cd8a2083df 0x2bc45a9c35d1159 0x129447284a710ee) (w 0x2c740ec8b2696ab 0x26ac481871105c2 0x185445687a30dce 0xcec1558af10c26))) (q (q (w 0x2d5444584a511ca 0x2ee19d80ba964f 0xaac5aa8b2710ee 0x740ff405d80ba) (w 0x1afa593c67503a6 0x18ca02ec14100ba 0x1bd43e082e312be 0x11d423b86568283)) (q (w 0x3b450e888c92bf 0x21925aac49d01b6 0xc4c3424b57894e 0x1f6455384eb09d2) (w 0x169444c4685907a 0x16ac44a4b59912e 0x1a145ab4b5b9132 0x129444d8b3709e6)))) (q (q (q (w 0x2aa4448468590f2 0x17444e883d0d0a 0x1aaa02ec3130d7e 0x2dc0904685923e) (w 0x1afe1558b49058e 0x21aa165c0bd0595 0x2d764508b37962a 0x235a5afc4f31629)) (q (w 0x2bb405f4b618b6a 0x22ac5af887495db 0x2d96008875496c7 0x1ccc02987ff000d) (w 0x16ac46147ff87fa 0x5640884b67917e 0x4c008874a96d3 0x183a5b5c83d001e))) (q (q (w 0x2192483c1d9120e 0xac457a4b6d8952 0x129458a887495eb 0x13cc59b84f316df) (w 0x129443f4b37901a 0x2ea5b9c88916e3 0xd0c05c4b758556 0x12a446240b98556)) (q (w 0x2cde59b8b77894e 0xdbc47b833b1699 0x13f425684a51156 0x26451f4b4d89f6) (w 0x26ac4818ae705c6 0x23dc30787ab0f52 0x205c46288a106de 0x13f41558b4d108e))))) (q (q (q (q (w 0x28fe5b98b7709f6 0x20645a6c4a51141 0xc4c59b8a3f0fea 0x28fe25288ce9033) (w 0x203459bc4f7117a 0x5c414848199032 0xb1c18f831d016e 0x23f431442918556)) (q (w 0x20403983390826 0x4dc1d7842b058e 0x132c059814f015a 0x1d9c2478491099a) (w 0x2bec4644b7389ca 0x21b458a88f51146 0x1ea44d5890316e6 0x13cc15583130f56))) (q (q (w 0x279c5b94afb8c1e 0xaac1898afb1102 0x279e40c84f709e6 0x2bee078814f01a5) (w 0x12424f3c4a913cd 0x22ac07b849d15f6 0x1394266836f16c6 0x2bee27984f7119e)) (q (w 0x2d8c5b989ab0281 0x2d8e27b88cf09e6 0xc7c5bbc6e50e21 0x2de6155833b15be) (w 0x13340898afb16c6 0x13dc4f388cf09ca 0x2064155831309e6 0x53c05680d29033)))) (q (q (q (w 0x2bee58a886e93cf 0x13420ffc1bd03fd 0x279c2684b63830a 0x206640c880c96f7) (w 0x28425bec119097d 0x279c2484b7f8672 0x2e0e06d89449703 0x14425c2c9931031)) (q (w 0xcec56f4b8788ba 0x2df25c5c3631713 0x260c4444b7d89b6 0x2dcc4674b8d970a) (w 0x2e3427984f7170a 0x1f0c37582ab0626 0x12b43534b739032 0x20645b98993118a))) (q (q (w 0x1a9c59b89828d4f 0x2dcc40c89931112 0x1a5e34b80be8d4f 0x133240ccb630995) (w 0x286a59bc49113ce 0x4dc04080790a4a 0xebc4f380cd0186 0x132c2668491091e)) (q (w 0x13943b3863309e6 0x12b423f831315ee 0x634527476786c6 0xb1c05a812096c7) (w 0x19f437586a90172 0x2e2c5bc85b30e26 0x206c42588cd0676 0x18c44c284f709fa))))))))) (q (q (q (q (q (q (q (q (w 0x193c1b182ab0c66 0x114e22982a696e7 0x2de63e4866d1715 0x2dce02e86a716e6) (w 0x228a5c2ca291199 0x1bdc58a80db05c6 0x13dc389886d093a 0xa64319839909e6)) (q (w 0xaac5c283630676 0x2dcc02e86a70c9e 0x1a4c5898652970b 0x26c0d98693817e) (w 0xb1c3ae831f0322 0x1fcc1b1833b0736 0x1b9415588cd104e 0x2e3e26a8628971b))) (q (q (w 0xd8c5c8c33b15f1 0x1bac3368b8d1727 0x2e143e187c10f92 0x1a9c02e864f16e6) (w 0x2e2a3b3c76708fe 0x2c965928b738e26 0x26ac3728b490521 0x13cc58a88a90282)) (q (w 0xcec3198631130a 0x209c42b887306c6 0x2e1625682ab1186 0x26c0a181b31285) (w 0xb1c3ae831f063a 0x1c4437586e50682 0xe642d985a50e26 0xd8c19d82990c62)))) (q (q (q (w 0xaac5c2880d09fa 0xfbc35f4b85895a 0x1d7418f809b0366 0xd8c19d8427058e) (w 0xaac46188270fe6 0x1c941e043ef8dd6 0x19b45c983ee8d7f 0x1f0c3e087c90dca)) (q (w 0xfbe2568b25170a 0x23ba595cb2b1199 0x169440d884b0646 0x6cc0b884f70b66) (w 0x18cc31889850286 0xb1c3ae8341063e 0x1c3c37586e512ba 0xa641cc87130e22))) (q (q (w 0xfbc59583630676 0x1743b382ab0c9e 0x12b457b41b38d4e 0x67c349432388fe) (w 0x46418e8a57058e 0xd8c372831f023a 0x2e1a1a0c2ab0676 0x2c2c076849f1346)) (q (w 0xd0443d8301162a 0x2e2c43183231102 0x1f043e486eb0cda 0x201c3e986330f86) (w 0x11fc0d986a706c6 0x279c06681368647 0x13342488181015e 0x13dc44084e5093a))))) (q (q (q (q (w 0x6cc189832309e6 0x43c0aa81948647 0x11cc3564341821a 0x18cc3e184df1102) (w 0x18c21f7c3630556 0x2a645a482910f92 0x50417189ab0dca 0x2c5424e887b01b6)) (q (w 0x13dc27d8b7510c6 0xc8c43f83ef09e6 0x20dc40383630676 0x12420d9c2ab0366) (w 0x234412432389aa 0x137e253884687df 0x38a349c4f316b9 0xaac59046a78132))) (q (q (w 0x2394445860f0f56 0x108c2f8475d8366 0x1294463476788d2 0x6cc472875d15ef) (w 0x1d8633687608ebb 0x21da595c193017d 0x2c7401e88ad16c6 0x80c3d08a050742)) (q (w 0x1bb44d5897d0e22 0xa6419d81bd0f46 0x1d74445864f11c6 0x2b7a3aec1b300ba) (w 0x2d544f34b1d86c6 0x240c27284cd1672 0x13cc27b87a91126 0x22741b186d50c1e)))) (q (q (q (w 0x2d263ae889b0eba 0x22425aac1d30a75 0x226c5a48b5d894a 0x64c1cf4b498eba) (w 0x19642c685f896c7 0x16cc2d888ef07de 0x2e1641d880b0fae 0x75c3d787a51129)) (q (w 0x19cc00e820103aa 0x17dc23488250cb2 0x20ec40587d7170a 0x1f1454087c313a6) (w 0xe6419e833f16c6 0x21e414c839f031e 0xd8c31987c90cda 0x28be26a8a2e904b))) (q (q (w 0x1f0c5c2ca511381 0xf4c44a85ab0c62 0x2094279849b0792 0x2d24327889906c6) (w 0x1763ae889d00ba 0xd8c5c88afd0c65 0xefc2c68b3e8ebb 0xaac1a182ca904b)) (q (w 0x2cfe2d286308597 0x17da5a4c1bd16a1 0x1aaa5c6c08d0116 0x274451a4b93922e) (w 0x6f43b24b95940e 0x1d925cbc4c50ecb 0xd625ccc6ed122e 0x4643444b9b84ca)))))) (q (q (q (q (q (w 0x6741228228973b 0x249649282c68453 0x12fa5cfc0ab01a5 0xee42474ba188e6) (w 0x2e9627f89d49747 0x2e9e0088013006d 0xb1a5d4c04107cd 0x2d605a8bab855e)) (q (w 0x2eb6226817511dd 0xf025d7c18101e9 0xbec1764bb1874a 0x2ed615687049767) (w 0x1ab2484c1b71211 0x2e4c2954bb7855a 0x2eee20d803e9773 0x14b25dec37f065d))) (q (q (w 0x2e4c3b24bbf898a 0x2f064d3878e9727 0x2f162958bc39472 0x2e8c2954bc78b4a) (w 0xcd41418ad69747 0x67c1134bc98662 0x256c3074bcb84e6 0xcda5e6c5f112b7)) (q (w 0xcd25e7c33104ae 0x1c1437a4bd182a6 0xd4c21c806497a7 0x1394312862106a2) (w 0x2f4c1714aa99552 0xd5c0324bd586ba 0x155c1f54bd786aa 0x2f6e06782d297b3)))) (q (q (q (w 0x6fc2964bdd860e 0x2f860bf819497bf 0x1f925f1c6490c29 0x11642684be5894e) (w 0xefc1de890a97cf 0xf9c22983ea97d3 0x6c5c9873e88a7 0x2c004854d0aa6)) (q (w 0x5ec0ca4b93801a 0xe620bdc111021a 0x6f414c8bbf0e26 0x2fb60ec81fc97d7) (w 0x2f925f7c29903f9 0x940bd4be594f6 0x7025f8c05b004e 0x2fd658c8bf38d6a))) (q (q (w 0xcca3c4ca7b0f11 0x183a53dc18b030a 0x2fde0de8a2d945a 0xb825fcc60f0ea9) (w 0x42c3e84bfb86d2 0x36c013802501f6 0x12943c440fb831a 0xdd456a863097fb)) (q (w 0x6fc1a282c486eb 0x1cd6282873495ab 0x2ffe2d884fb0c5d 0x5261cf81490731) (w 0x271207dc0fb0735 0xdcc3c949c58b62 0x109e1b0842686e7 0x1cd23c9c5a312dd))))) (q (q (q (q (w 0x34005800908e6 0x300625287548e6b 0x34005800917f9 0x300e1d383fa97fb) (w 0x2c004800d0f11 0x1c1e3308706980b 0xddc17181730c65 0x301e2dd868286ef)) (q (w 0x27ea604c95f11dd 0xd1c57049fb86ba 0x8e41c0833695c3 0x303614583909817) (w 0x1d0c32289370935 0x1f345fe87f90c92 0x2ff611c83368f9b 0x30025eac2a917a9))) (q (q (w 0xa14140854b1726 0x302c19b87f10a4e 0xaa45ea87370702 0x21402d881d0fba) (w 0x1f3428287350a1a 0x1f94004800d0016 0x42c24980db0932 0x1f340158027004a)) (q (w 0x2f943e8805b032a 0x16d41e987ec8057 0x6f42428940810b 0x2143a6851d0e82) (w 0x126c39f83c90e0a 0x3400580090612 0x2fc43fe87dd0552 0x30044d38be50fa2)))) (q (q (q (w 0x1f0c319863109e6 0x36c17186f50dee 0xaa401380250216 0x16c0ca8be50fa2) (w 0x1f7401587fd06d2 0x1e24004800b001a 0xae006800b0012 0x2160858be10939)) (q (w 0x3ac02d8027004a 0x965f287d10056 0xe62015c0b70d01 0xd14162805b848e) (w 0x1a061c0832e890b 0x3ea0dcc3450371 0x9c01482d70672 0x1f7417180250fb2))) (q (q (w 0xce456f874881f7 0x1fe416a82d7060e 0x7644a287ec8e6b 0xa416a83050e7e) (w 0x9c006800b0012 0xb8c06d80250fb2 0x26645fc87dd05c2 0x2c00480fb0e26)) (q (w 0x183c39a40fb801a 0x1bdc54c87130f6a 0x2c004802901f6 0x943ec8027001a) (w 0x1cd61a782d681f7 0xa407d835d0e6e 0x9c006800b0012 0x3ee01287d90fba))))))) (q (q (q (q (q (q (w 0x1cdc01380290e69 0x1f643ee80fb0562 0x24005800d004a 0xad423b8704804b) (w 0x9e41368398804f 0x3ee15787048053 0x7ca39bc1d105e9 0x5ac3194749850e)) (q (w 0x192c322416b82d2 0x1f362da86308f13 0x7f23ecc0f305e9 0x5da14ac2950376) (w 0xb323eec11b06c2 0xf9a3f2c345037e 0x192c32147ed87a6 0x1f441808bf08fe3))) (q (q (w 0x30046028025094e 0x340058009180a 0x6dc15682c88013 0x360da890a8017) (w 0x2d3c29d40258376 0x92c32c41b583ae 0x6ee58888ef03fa 0x36296879d0019)) (q (w 0x9400681b50375 0xefc1de8908801b 0x6ee0048814804b 0xb4c16b83050395) (w 0xaa4552860e8f3b 0x1fe60a981388fa3 0x2401b803b0945 0x4da40ac5110ffb)))) (q (q (q (w 0x974151481d82a2 0x57c0a983328547 0x244600489109213 0x19247ec00911f9) (w 0x2448940658012 0x269600489a49227 0x82a54ec0091539 0x24414420b8012)) (q (w 0xee004803a9053 0x1f201cc0090071 0x2401b407d8012 0x1e60048078806f) (w 0x265a03dc00900f5 0x240f749978012 0x2a960048aa683df 0x2e9a553c0091679))) (q (q (w 0x245eb4b3d8012 0x260048aa8969f 0x223a554c2970cf1 0x2254446889915d6) (w 0x168c44b4b9390f2 0x2f560ad80d2974f 0x13325ebc2a905c1 0x249c5034be197ce)) (q (w 0x20cc33f49278c1e 0x8429947cf8f9e 0x62407a4be58046 0x1d7a5f3c8f5128a) (w 0x2104008800f0026 0x2fe6262852e97e3 0x300647e83570c49 0x189431083531349))))) (q (q (q (q (w 0x39c2908038980b 0xf4c4a2854b0a3e 0x208623c8820981f 0x304621d815f00c9) (w 0x2e84609c6b10f8d 0xc141838042982b 0x30662a98966982f 0xd361a5834d00c9)) (q (w 0x2ddc18e4c1b85a2 0x1e861ae82b10f42 0x2dde178874905dd 0xcba60ec5850ad1) (w 0x33c2484c1f869e 0x85c0f583909843 0x2fdc4228839065e 0x192c2fe885d0676))) (q (q (w 0x18a42c1859f0c9e 0x23c03980590c4a 0x8fc02a83390126 0xaf40e7851d00ea) (w 0x18fa422c0570a42 0x1cc03b8b6b17d6 0xd6c2c1833900ea 0x184c2cf85710c86)) (q (w 0x188402b85e700b2 0x17ea31fc0550c4a 0x15c4321863f05f6 0x16431286210b3e) (w 0x15403a807300ae 0x296a2b8c5e70c2a 0x20e44208a390ed2 0x17ee428830505f6)))) (q (q (q (w 0x184c2b8855710b1 0x29b44ec89c08ae3 0x15741f188390792 0x254047847f078e) (w 0x17ec5b588510a46 0x15c02c859f0a3a 0x160c2b888611526 0x267c42c80550c42)) (q (w 0x1d403986130c2a 0x290c41c463f80ee 0x2cc3b6855d0de2 0x18fc42484911746) (w 0x167c28e85fb16d6 0x189431083390b06 0x1644cf88591526 0x1d4039805700ee))) (q (q (w 0x218430a861300aa 0x4d426845718ae2 0x18fe38b86348bf7 0x133429280af0e19) (w 0x19541da884d0826 0x13cc24d849d09ee 0x1d4039807700b2 0x2106549862e8cab)) (q (w 0xf8c2a183c91219 0x243604a808f07d6 0x21024cfc3b1078d 0x1954486891f0f8a) (w 0x27663248860921b 0x267c2b88055121a 0x2162486c05908fe 0x11fc4cf890d17b2)))))) (q (q (q (q (q (w 0x16604a808f00b2 0x15c2486c5110939 0xf245464a5b8c9e 0x2a045318a39151b) (w 0x28d43e187c514a2 0x15404a808f0caa 0x296c42c85a30b0a 0x15c442a8a4713b2)) (q (w 0x6f454649d990a2 0x1314528852f1382 0x218432a88410f86 0x1c340648b6b0c92) (w 0x1dc42889d90a4a 0x254047807500e6 0x216424883b90ae2 0x212424783b114b6))) (q (q (w 0x278a2b8c05500b2 0x85c41c8765037a 0x2dac0e78547108a 0x154442a80c907d2) (w 0x15c428e8521126a 0x12440598a5b10b2 0x15c03b80591092 0x24c047807500e6)) (q (w 0xb3202cc055012a 0x1cec23545478672 0x195648b89ea8ae3 0x123a420c1350669) (w 0x249c42c484580aa 0x1f2a424c05910ba 0x289441e8511069e 0x14bc2c181bd0c52)))) (q (q (q (w 0x15403980770a56 0x20e432a88450772 0x126c05588490ab6 0x16442e83d9093e) (w 0x15424888450772 0x192c30247cb90aa 0x287c29c88610b42 0x27aa302c0950126)) (q (w 0xf24302883d923e 0x23c1f483d310a2 0x181602c885d012a 0x168c424c5851341) (w 0xf4c428860510b2 0x23c3e583e90792 0x215442283b9012a 0x263c0e88216812b))) (q (q (w 0x24c04783c907b2 0x6f441c8057039e 0x183c3d589a70a5e 0x217428e88510772) (w 0x1c340648b6b00b2 0x21141d880950a4a 0x1d403980550922 0x1c34055849f00ee)) (q (w 0xec424880950a4a 0xe6202ac055108a 0x15453c40578496 0x2a7202ac05910ba) (w 0x284202cc2d50156 0xa641d04073869e 0x1de538839880eb 0x17c2047c40f0995))))) (q (q (q (q (w 0x18c2049c445089e 0xe4204ac36b0b82 0xa4c55441cf928e 0x111615482c68497) (w 0x1882302c3691329 0x13dc4f0470d8b26 0x169451b8a388f97 0x7643b9853a9073)) (q (w 0x19da428c369108b 0x6940e548558b1e 0x217627b862e90b3 0x13f4430c36d0c65) (w 0x926124829a926b 0x34a4caca530c69 0x66c29649d9802e 0x27ae15482e493c7))) (q (q (w 0x2a72508c3c3091d 0x186251bc015034a 0x9bc14d4619860a 0x2872137c39b0742) (w 0x33c16b4a1d86ba 0x26c64d883e294b7 0x18a2383c7070691 0x69c0e54a63869e)) (q (w 0x29e632489de94e3 0x1272546c36917ad 0x2752549c4910156 0x24f44f049d589f6) (w 0x545bb4aa986d2 0x34a02cca9d00b2 0xbe41784b6b802a 0x1c445024bd981da)))) (q (q (q (w 0x265a5f5c2991356 0x1544d949978022 0x2ebe0578bae9367 0x2eb25ddc3a71775) (w 0x1fac5914bad8066 0x2c460188b109647 0x6ca5b7c4a716dd 0x8401241b38c56)) (q (w 0x308e0fc805c804b 0x17762ee80830bbd 0x177e02a814f00c9 0x6ca612c58b17bd) (w 0x16145e341b3857a 0x308e15e8c22978f 0x2fc401c803705e9 0x143c4188011001e))) (q (q (w 0x1544cb4bf180aa 0x309e079849c932f 0x862614c289132d 0x61c49b42198082) (w 0xfa421883c69857 0x175c3214c2d87ce 0x14342ea8640985f 0x30be1c28c2e9863)) (q (w 0xbfc19b81ab03e5 0x6540aa810c8357 0x432619c3cd0082 0x65404881550082) (w 0x30de0f382ec986b 0x1272342c6850c01 0x10a41534c3981d6 0x2e9c44a442988a2)))))))) (q (q (q (q (q (q (q (w 0x129c43944519132 0x30ee253886e974f 0x3c59e4c3d917e 0x30ac3204c3f80aa) (w 0x4da615c0550c8a 0x54c09b4c41815e 0xe22621c4d30996 0x6f443e4c45830e)) (q (w 0x31262168412988f 0x312e44782b11119 0x313638287c10c6d 0x10a627c18f07dd) (w 0x1e2106c055041a 0x17443204c5181de 0x315623385f098a7 0x86262bcc35021d))) (q (q (w 0x16d444b42198ab6 0x316e1e8849a98b3 0xcd218cc319097d 0x6046204c5d825a) (w 0x317e2ed86469883 0x8fa630c0f105e9 0x1042205c0190816 0x1882631c4570766)) (q (w 0x2a9a600c0551802 0x15427484eb169e 0x1494141823c98cb 0x1a5634a869a847b) (w 0x26fa11ec23d0b01 0x14ea4cac5ab132a 0xb12633c63514a6 0x1bc417081fd0726)))) (q (q (q (w 0x1d8c3b689030d9a 0xe4e0ec81bd0a5e 0x2b6a634c9bb0a5d 0x2ac07a4adb8316) (w 0x3102636c49d18d7 0x25642658c6f82a6 0x31ce22d8c7189a6 0xd3263ac55107c1)) (q (w 0x2484171434d80aa 0xda44714c778c02 0x190c61482f498f3 0x44418875498f7) (w 0x31f602a850f0a1a 0x31f4287850d001d 0x4c5b24c7d80aa 0x98c16b4b6580aa))) (q (q (w 0x1545a7862318ff 0x320e17e8b0a9903 0x1920acc1590921 0x138e02a84e709c6) (w 0x293a642c5930b01 0xec2a54a4f85fa 0x265c00780130022 0x9441624c8780aa)) (q (w 0x23ca644c1bf0a5a 0x1fe2645c47508ee 0x1fe619a832f0306 0x23f2488c0551221) (w 0x15403248fd80aa 0x24de02a893680cb 0x244a021c0550085 0x1544d2491380aa))))) (q (q (q (q (w 0x27ce02a89f2934b 0x82a3bac0550ee9 0x154418420b80aa 0x4e02a80129063) (w 0x42007c055001d 0x1540f7401180aa 0x2a9602a8aa483df 0x2cf2553c055154d)) (q (w 0x1545a74b3d80aa 0x2602a8008969f 0x306a602c0551809 0x15460b4c1b80aa) (w 0x15602a8c10982f 0xcba608c0c30921 0x60c646c3510462 0x2aba647c13900ca))) (q (q (w 0x1272648c7c10dca 0x30440668c41100a 0x93402d4c938922 0x15e128805680b7) (w 0x93631889850b85 0x946168830d05ad 0x125a2e1c64b1809 0xd441054c958166)) (q (w 0x192c2e189f3192f 0x326e1f986789933 0x32761a9835100c9 0x327e19a81830271) (w 0xd8c30789530639 0x32862ed864292a7 0x1f2a651c04307c5 0x2d3a652cb1d15fa)))) (q (q (q (w 0x18943108ca78b36 0xce40e282d09953 0x32b614c8b629957 0x29ae2da8a6b142d) (w 0x188c31084ed169d 0x329e4f98ca7195f 0x10a56cc35115b1 0xb12658c30105fe)) (q (w 0x192659c399135a 0x1334265812d080e 0x56c21c8064996b 0xbc265bc491091e) (w 0x32c4d24cb983d6 0xd3c5318cbb85a6 0x187e30f8cba997b 0x146a603c5bd180d))) (q (q (w 0xdfc32349b5936a 0x17642ed8c3e9977 0x33062aa854a997f 0x330e06a805f0395) (w 0x147c01b4a9d953a 0xbdc61b4cc58a42 0x331e2ea8646986f 0x128a664c33f07dd)) (q (w 0x128a0f7c1f103de 0xea2a1cc870a86 0x332e1ea83d7001e 0x143c07985490945) (w 0x333e35c867a999b 0x3312668c0f10945 0x1f62669c94501e2 0x318466247d9870e)))))) (q (q (q (q (q (w 0x14340074cd585ea 0x3cc65f4cd799a2 0x33661ea803a997f 0x335e668850f19ad) (w 0xbca56bc1af15ad 0x1eec06942f383ce 0x79c17a4cdb8926 0x33762e987f083cf)) (q (w 0x22ca57dc4a915f5 0x12825c8c35b1722 0x19041c38cbf126e 0x2cf42a14cdf8c8a) (w 0x150c28f807c8a87 0xe141c3863b0a42 0x2ab466c84a28a87 0x150e2a18647197e))) (q (q (w 0x3344323854918c1 0xe141c38cca8a93 0x152600a8cd10a92 0x150e2a4854319bd) (w 0x20c42a4c5210375 0x20a231dc5430bb6 0x190c1c28521167a 0x150c286850f0c76)) (q (w 0x3c1c28c7a8c77 0x1434287863b01e2 0x7c466a463b8a86 0x18ec31e8bf103e3) (w 0x8fa2a1c5430a1a 0x61419b8adb04ae 0x1d942c28bc28c77 0x265e28689969063)))) (q (q (q (w 0x303a59ec64b194d 0x143461f4bf18a9e 0x303e47a89450a1e 0xf924cbc50f132d) (w 0xf4c6604cbf93ea 0x2bbe08c8aee9983 0xde2627cc4f073d 0x3ac61f4cd58e16)) (q (w 0xb660e482d899bf 0x33865f08a1b09a1 0x338e1aa859d0c45 0x75c2dcc5b90a75) (w 0x339e41e853a99cb 0x19262ec34d18b9 0x140c2654ce986a6 0x115c264849a99d7))) (q (q (w 0x236a5f0cbe119d6 0x33ae47188d514d6 0xe4a676cafd1959 0xc1416843938552) (w 0x2d865b088dc99df 0x21ca678c3d90935 0x33ce45b889916ea 0x22cc44a8b8910dd)) (q (w 0x43c0aa80d699eb 0x53c24840d7821a 0x17445c4cf7826e 0x33ee0a7813699f3) (w 0x133e0c58183099d 0x133c03080150f7d 0x1efe00c83c713ea 0x22fc43f85a510a1))))) (q (q (q (q (w 0x33f646088a11186 0x27d4314832909a1 0xe0c00847bf8f7e 0x33dc6704cff8702) (w 0x149403f87bf002a 0x33de25488768f7f 0x62c680c1830999 0x340c3df80109a07)) (q (w 0x71c13347bf97c2 0x3384194862897c3 0x1efe29287bf1a0b 0x22bc683c4a710d1) (w 0x2bc1d880369a13 0x27d426883d9093e 0x33ee0568cfa9a17 0x238a685c7bf1a15))) (q (q (w 0x22ba686c8df140e 0x1edc1e34d0f80ba 0x22ba3dbc013001e 0x2cd44634d11894a) (w 0x345606d849e9a27 0x18ca68bc1d9121d 0x4d40dd4d198f82 0x124268ec4d11a37)) (q (w 0x33840c18d1f99f6 0xc0c1694d219a16 0x22e449388b69a47 0x3c0dd4d25916a) (w 0x34a62818d278026 0x223a62ccc591129 0xebc03e4d2b988e 0x16d431b43af9436)))) (q (q (q (w 0x34166828d209a5b 0x1f7a1c4c0830711 0xaac525495592aa 0x34865298a1e9497) (w 0x22e444d82ab063d 0x22cc2d588b69a5f 0x2d665ac889c9a63 0x34ce24880ab093d)) (q (w 0x34d600784590bf5 0xebe48d83af0995 0x8f2529ca530f99 0x134269bc28b13de) (w 0x8f23dbc9f50f6e 0x132c230899f00c6 0x27d42678d370f6e 0x183c1558924899f))) (q (q (w 0x1ec1ec8d328f6f 0x1efc68284cf0762 0x347e68f84cc9a67 0x34cc3df8d031a51) (w 0x34142678d031a3e 0x34ce1d8807a899f 0x34de2c0832d09a1 0x1efc047891b0ff9)) (q (w 0x127a682c4cf1a0a 0xf64608849118d6 0x133c3df837b1a66 0x6ea699cd0b1a06) (w 0x34cc3df83c31a6a 0x342c68184cf1a0a 0x1efe1a682d6899f 0x340e0a98183026d))))))) (q (q (q (q (q (q (w 0x34162678437133d 0x3412685c50519e1 0x1e2267c4cf09ca 0xbe416a4d058162) (w 0x5740af82d69a67 0x231c3e688be9a6b 0x129c43b4d399182 0x22ea69ec8c71a77)) (q (w 0x266c6564d3f80ba 0x350e19684d29a83 0x183a6a2c5050935 0x4469449199232) (w 0x34162928d049a53 0x351e141827f04cd 0x352621b84e5078d 0x352e46a85b511b5))) (q (q (w 0x352c2d585a511a5 0x353625288c09a97 0x132c68f80811435 0x354600781369a9f) (w 0x23126a9c3631169 0x355e43a8d55894e 0x1846accc41093d 0x356e1e389f509a2)) (q (w 0x353e2658d4f13e9 0x33ea6aec0ad1671 0x338459c8d5f830a 0x1841ec8d589ac3) (w 0x35841e389f509a2 0x22826accd491a9e 0x29846254d6186de 0x312e292807894c3)))) (q (q (q (w 0x358e2658d5f09a1 0x35960788525006d 0x4c46254d67893e 0x35a66b184909897) (w 0x127c6b5c0ab0375 0x2cce599831c9adb 0x227a6a4cd491ab5 0x14946b64d5b86d2)) (q (w 0x35641ec8d491672 0x352622d8a1a87b3 0x20162688a471009 0x132a6acc1c905a1) (w 0x1e26a4c6471a92 0x1fc2f241318262 0x35c60ca810a9adf 0x22926b9c5d713dd))) (q (q (w 0x22da6bac8b30fea 0x35d42d588a90fea 0x35de18787a69aeb 0x1942492c9250c1d) (w 0x22aa6bcc6211a16 0xd744504d7b8562 0x35fe1ae88a89afb 0xc7a667cccf0381)) (q (w 0x1d44414d8186ba 0x21ac584887e9b07 0x361e17b82d09b0b 0x18ba6c4c0cd0921) (w 0xd8c4594d759aea 0x2d4e5a988ba9b17 0x225a6c6c0af006d 0x22626c7c8b50366))))) (q (q (q (q (w 0x13320d9c8b70366 0x16d46c54d919882 0x22fa6a9c6331aa6 0x76454d4d93894a) (w 0xb4418380d49b2b 0x25943d14d9785ae 0xd744524965837a 0x366e0d487a69b33)) (q (w 0x22626cec2fb05aa 0x22526cfc88712ca 0x22126d0c8830f46 0x368e45388d315d6) (w 0x286c6d2c08119f5 0x22b26d3cd6319c2 0x2364471888b15d6 0x35ac5bb4da99176))) (q (q (w 0x36b62d588509b57 0x21f444785a51061 0x363e02e8d8f0366 0x22aa6d7c5a51151) (w 0x183c46e4db186d2 0x36d653183d89b67 0x2b143df4db788e2 0x12342718ac5869a)) (q (w 0x133c6db8db5086e 0x8ec19b4db587b2 0x236c03a88849b6f 0x36e61b488a480eb) (w 0x288a63ccc791151 0x288e0de85b517f2 0x222c45682a90f25 0xe4c456479391c6)))) (q (q (q (w 0x1d426ddc88b113a 0x6e00d874d172a 0x6a6a4c5051a91 0x6e1dc83af09e6) (w 0x25fe51a85a512fd 0x4d46a485210035 0x153c1ec84cf19c2 0x35261a886288037)) (q (w 0x6a6dec3d9196a 0xda4453401b8a3a 0x10ac09680649b7f 0xeba6e0c4cb099a) (w 0x1d426e1c3d90a0a 0x1d043a68dc3161a 0x13cc59d85fb0eaa 0x1d0600d83d9075e))) (q (q (w 0x18ba3a6cc8d1b81 0x133c3a647519a96 0x22123a0c3d90e82 0x14bc0de88830b6a) (w 0x1eac4d389a918b2 0x288c46b474d8c1e 0x1d3444d88dd1112 0xd4403283c51a26)) (q (w 0x36d431484f30772 0x1344096801b1a16 0x1d061ec87411676 0x1d023a6c1e30519) (w 0x36f43a0cd790ab6 0x133c68d83309447 0xf642678abf07b2 0x132454a4b0d8e82)))))) (q (q (q (q (q (w 0x6f43e8875e8993 0xe401b873f05ea 0x13242fd87550e96 0x288c2928db50672) (w 0x2c3426783d90e82 0x18e4310473f8ab6 0x1f419585810bca 0x13242fd84d100f6)) (q (w 0x288c292873f0c52 0x1d0400d83d9099e 0x1942158d1c8037 0xf64292835306a2) (w 0x193454344c98c52 0xa342ae81968bcb 0x6b42ee85030022 0x192432781bb0a42))) (q (q (w 0x206419583510c42 0x133c59d85fb09a2 0x18a4264801b07b2 0x6c1a88dc08037) (w 0x229a00dc3d90c52 0x1184301432b93c2 0x28d463c44c988aa 0x21fa301c6330656)) (q (w 0x18ba39fc891037a 0x16d419547419aa6 0x11842f1432b8c5e 0x6e1d8801a8e97) (w 0x138a3afc231066d 0xf1c511c4c7179e 0x6c26783d9086e 0xe4c455401b8762)))) (q (q (q (w 0xf666c78d3e878f 0x21fc46088311121 0x22a40ec8cea899f 0x365254ac88711aa) (w 0x22b445d8d171242 0x2c3646c888b11be 0x228200dc01b19e1 0x365a62cc87f03b2)) (q (w 0x27fc44f4c8d869a 0x33ae45a88bb1166 0x2222685c36316a5 0x134a1e3c8d7078e) (w 0x237268ec0130266 0x8fa6a9c8d7143e 0x35e619883350506 0x1f26c7c4090025))) (q (q (w 0x3c5b24db58812 0x4b4201806496cb 0x42201c4cd0996 0x36f619b828d0266) (w 0x2c1c154892117f5 0xdec0084dc183b2 0xd444894dc386fa 0x14262848c529b8b)) (q (w 0x13326dacdb511f1 0x36c44724dc789c6 0x37266a586309b63 0x18bc63c85ab1b71) (w 0x148c3aa4dcb8c66 0x1e445288a1e9b9b 0xda6e7c093089a 0x1dfc3e24dd181ca))))) (q (q (q (q (w 0x33ae53f8cea9ba7 0x284c0b680a111e5 0x22ba6eac2b11496 0x32424a4dd794fe) (w 0x3c41e7803a9bb3 0x2f2c1fd856e9bb7 0x16243688719074a 0x2fdc0de8bad0a5e)) (q (w 0x9e42268b491846 0x2c0f04c23984a 0x283c33b86c3017a 0x21fc341807106d2) (w 0xc46128c23106e 0x308e13c8175089a 0x15a42b7858b1795 0xaee15d800507f6))) (q (q (w 0x1b4438c895f0e0a 0x2c1c5aa8363141e 0x20ec43c8891175a 0x269c25689c31846) (w 0x25f43d5877b1356 0x26a450f844d0062 0x25743e682790b6a 0x1ec448f8a170f52)) (q (w 0x6c24742798c1e 0x2a946eec5fd1847 0x26a4279827909ca 0xaa438242798b6a) (w 0x18a405985469bbf 0x364c2a3c4e5092a 0x183c00d87ab1356 0x22545fb81bd0b06)))) (q (q (q (w 0x3ea13cc2791106 0x5d45d68b1112be 0x1eac4d48631089a 0x14e429d87a912ba) (w 0x183c3d8891f16aa 0x1ec448f897d036a 0x1eac4d3852f077a 0xe6a07dc1bd0c1e)) (q (w 0x19fc0b58de1868e 0x16443c187850d06 0xabc006405780ae 0x1e0c2c8804d1912) (w 0xdb402b400d8d06 0x26ac07d85bf001a 0x1ed433687a912ba 0x1ec448f897d036a))) (q (q (w 0x14bc1de8bf70846 0x6f430787ab134e 0x1eac4d585471182 0x6f42c1860f0036) (w 0x234c44b888517ee 0x9e442988230fde 0x1b4415d400d8bce 0xeb41e040578e32)) (q (w 0x89c5a240fb889a 0x3ec382805700a2 0x1a1c368872714fe 0x75c01885b5175a) (w 0x11343bd81d303b2 0x1f3a02bc7cd02ea 0xb4438482f90952 0x29fc0d883390692)))))))))) (q (q (q (q (w 0x22c41f8b510742 0x11c02280890092 0x25743368a1f00ae 0x1ed40ec897d123e) (w 0x26a43d587b10f52 0xaf4256860f19ce 0x7445ec40578b6a 0x684382416b94d6)) (q (w 0x1b0c39381e101f6 0xdac0ba80710d0e 0x287c3e689ff089a 0x1ec43d4891f12ba) (w 0x16d43078ce70f56 0x26a441b880701f7 0x15e00685b500ae 0x364c2728ddd194d))) (q (q (w 0xb9a02bc00d00ae 0x247c0ec853d15a6 0x6d63d489030f62 0x6a13cc25514e1) (w 0x21c215dc3b914ce 0xaec47385478952 0x35346d987ab134e 0x32d2006c00d00ae)) (q (w 0xc429e40579226 0x8d403245918066 0x1096212852a8f07 0x75e0eb85c10a75) (w 0x1ff23c2c4a5108d 0x12741e780f10a4a 0x6d434947cf8936 0x15a0dac4f30952)))) (q (q (q (w 0xd6c1b188af15b2 0x183c25284f3036a 0x6d60068d9316e2 0xcc4197812d0f05) (w 0x27fe39c846a8d27 0x33a2533cb4f0c51 0x10f2538c69315b2 0x13a421e4ad388de)) (q (w 0x2d162c9840708de 0x2574319835b14e1 0x183c36a87a9115e 0x14e236acb45094a) (w 0x6c36a4b718886 0x6d60da800d0b26 0x1b56044808b073d 0x80a5d6c4a91065))) (q (q (w 0x12a44374cb5803a 0x36ce068849099d3 0x6d427285931845 0x8cc5f0400d801a) (w 0x8ce4208754836b 0x23bc235818f0a35 0xdf41bd8b6497c3 0x378e620849c9bbb)) (w 0x3a5b7cb6f1155 0x16026f2c5070472 0x2d9420685c71a86 0x6a1c37d06f6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,140752186941637),(5,169328347734036),(6,5152346130433387686767030313148537),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,129758010237125),(14,17716936713),(18,210470662604424519479910858758),(19,229253879095315),(20,175925887361063),(21,1072081766720310875290756890643),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,1459212463857246274),(33,11275534473),(41,15089778950057228369924),(42,130306960498860),(43,1058467972921122988),(44,569516497928940579173858312344),(45,175926021562405),(46,139650057699387),(50,13691617436),(56,14942214005766452543494),(57,120958829895789),(58,96722921060260393456730144),(59,911220592425490498433657045040),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,702645664576864392),(71,1058467972988494019),(72,10805821592),(73,1657386792527847503),(74,210015244574767),(84,126033542186047456325828627),(90,1387141674135920659),(92,1387141124380139545),(93,3136225748146670944281),(95,10182981046451145187346),(105,810733705035423890),(106,954848893111279762),(107,64079857652126527008161928),(108,954862087519273109),(113,1252017190694215698),(122,819742003801809042),(125,314473343932597087121862426630),(126,855787295843999891),(132,6789163015433339715732),(152,986394981894971547),(160,1873567268135690290),(164,175926021586973),(166,126033911165968225795260436),(172,117108794171540),(181,55315034657844536758034526),(187,130869688240410236721250326),(189,828748103612006536),(202,10805821596),(203,131953275011240),(209,15975105570906134839331),(213,5050889501158213557734320394002586),(217,8855274923878597517424),(218,71335294173754012357468323),(220,1387137825644060713),(221,13020446866),(224,10773132750418941878306),(229,94569275629730),(230,98967322140834),(231,628948802636715673673136324758),(235,1612358492499599401),(240,10846928735012546469922),(243,855784546259771542),(247,8523395661787611512982),(248,127006345191599),(249,1035923583082487970),(250,1035927981128999074),(251,1035927981531652258),(255,1333094629511577608),(260,936856487049109669),(261,14832804012),(262,101716705083529),(268,8892159402627806052505),(276,1342130966160039973),(281,614084455332355997442279489656),(286,71939794188730202729169068),(292,11216124833512066236456),(293,2292105426830165765949484571869188),(294,63473212942080005790860637184259653638),(296,74961259975859206752632996),(297,1914088669464338473),(311,96725281694003295951323168),(316,11476992165),(328,234990830374753901008364115624510278187226418355765254),(330,162730741145638),(333,11216124826914795126824),(337,131954080358574),(338,131953275027624),(339,131955422773452),(349,195728707903685),(357,11363577187812560371741),(364,6936804533563641110676),(377,7010591510958125162646),(390,9150544428997608276117),(396,856682920336854876228518633523),(401,14295400541),(405,14094366414690983927902),(416,828749203123650696),(422,112162871140533),(441,210015244214303),(442,14094708658021262049327),(443,14094708658021262049311),(452,932350138709885086),(453,139650796044470),(454,12819095702),(457,463908148705927209),(471,70730351792736861527957666),(480,179225630400578),(483,74961887138128414437310517),(486,1121489226686472342),(492,9372026982010365313192),(503,279798931323641768027426439172),(513,8191345281054673428652),(517,7637866384454172639403),(526,896368328881499156793367478314),(530,195719311499332),(531,175925820301343),(532,16107839691),(546,1387141674270367764),(547,210015244394575),(552,8855491124149307170868),(553,1080991467609555080),(565,1513271052884099148),(568,121510263562434),(574,14351972259497553444882),(578,11807303349947760787501),(610,3449189),(612,9445818463006825767088),(615,70729982677683359057821780),(623,14227283985),(625,121510733455532),(644,1153061708514418895),(671,3449173),(672,13208440772759499882534),(673,140203236188214),(675,128653061988458),(676,15503736978),(696,1765472632016846924),(697,581655),(700,8744815157811736830106),(712,24025817095),(732,1612347497383321638),(737,140203907580091),(750,1144046262788374758),(751,112161730027669),(754,1148554810351902895),(765,990912328102273171),(768,1612350796187099206),(769,115461787800179096280883294),(770,69827109437495),(771,959370086870974611),(773,28991701042),(780,140754199945385),(783,8892398118148075069593),(797,70730388551099426396192927),(799,4685968442362444611616),(809,14351864145614343290884),(810,2924665),(811,14499438098204019703812),(812,14499483139698522718212),(813,14647012050793696116740),(814,14794586003383372529668),(815,14942159955973048942596),(816,14794631044877875544068),(817,15089787958356128956422),(818,1657386792527724585),(819,1896097360766214194),(820,1387141674136125481),(821,3514709),(822,3547457),(823,3514721),(826,3252489),(827,14315015698961427202052),(828,1582216129875072045039775274549252),(829,14610163604140780027908),(830,14794640053176776130566),(831,14942204997467551956996),(832,1148521271623278762),(833,14351918195407746891782),(834,4169446102448839639090),(835,14610172612439680614406),(836,129660688624812113319378964),(837,124825059142337090847719446),(838,175928236294192),(839,126941195970631135958483012),(840,15052948534298516406290),(841,8670956115124821655739),(842,2285845),(843,14647093112288856678418),(846,3252503),(848,3514649),(849,3186971),(850,3219739),(851,1252017190694215701),(853,28454830130),(854,28253503538),(855,28723265586),(856,3514715),(857,3547451),(859,3219749),(860,3252517),(862,3186983),(863,215509514117186),(864,3252519),(868,210019539738734),(869,2433145),(870,3547433),(871,3186987),(872,3219755),(874,21475344401),(876,3383643),(880,3285297),(882,3416379),(884,17180762173),(885,3449141),(888,3547445),(889,544969643463589910),(891,3449143),(893,572017632728367166),(894,3383611),(895,3416411),(898,27985068082),(899,188185324230183448801647394820),(902,140753663516892),(907,210560637960224),(908,3219787),(910,3219781),(911,3318085),(913,3187015),(915,3252551),(917,3187019),(918,3252569),(920,3318091),(922,102816485245076),(923,104465886789671),(927,954862088324022309),(928,14094366441083222614110),(929,140204444598494),(930,2924885),(931,824258248953872534),(932,1035932928931324066),(933,9372026984762365960366),(934,71938096822548198619160739),(936,14094393464882962882654),(938,1116999371088609400),(941,34156139324222143325405216),(942,4685981953161125339177),(943,855786745148760218),(944,2892097),(946,1603343596931948585),(947,1657386792661917765),(948,3023207),(951,107761266991175),(953,197370860912702),(954,132507057496213),(956,3383659),(957,3416427),(959,3481963),(961,1058458075168858268),(962,14228070417),(963,277331515939561721611654660100),(964,140203907596478),(965,11363577188362316300313),(969,5152326305558704736201331098402869),(970,12080996517),(973,27716632626),(974,9187325324954648723604),(975,3800299527601094262825),(976,270248416926629930),(977,169328750534697),(978,16711999672),(979,828761848514101396),(982,140754602672239),(983,9187311813598091051032),(987,544968544220520468),(988,104465954168979),(989,14295793821),(990,4685954936513512489010),(991,918837140468826260),(997,210015244476471),(998,1720444883825385534),(999,15772401847),(1000,544968543952085028),(1002,231452902449202),(1004,140200014823583),(1006,130869688371029469389119510),(1008,103366442524835),(1010,169328347815956),(1012,959381083128357000),(1014,127558852575368),(1016,140203907727550),(1018,1720444882952609847),(1020,8154442768665032343698),(1022,122058811130002),(1023,17613853160288775911932482322849480708),(1024,1720477324451766366),(1026,579425459848424579032898027676),(1028,13355951675504417628234),(1030,210015244501051),(1032,1585318752055590937),(1034,76774833253793276697493650),(1036,120960977551519),(1038,851282594758877330),(1040,14647124667723489001476),(1042,13134590733973505613865),(1044,10872864914),(1046,127558315794568),(1048,508967238213476393),(1050,4685981958111276711986),(1052,4685981960860928032809),(1054,2941049),(1056,986391685037899923),(1058,4685968447310246895657),(1060,4169459615448154292292),(1062,981897980142665818),(1064,572017632728244265),(1066,117269973957713831009583108),(1068,94569275646117),(1070,210015244632155),(1072,210015244501023),(1139,117111143178393),(1140,13289054361),(1141,6752269527285920612488),(1142,8120844338),(1143,14462598659850004201478),(1144,1582191371073917402547305542893572),(1145,2089281327771555914135819929124868),(1146,1892574),(1147,1720444884026351671),(1148,1148538865957069002),(1149,1148547112361484495),(1150,15906726044),(1151,23892107372),(1152,1387141674270367780),(1153,3383607),(1154,3088695),(1155,4464575970687882510377),(1156,995399983804268701),(1157,1541626551262151142884897198227460),(1158,1144034165945254038),(1159,1612350796187099174),(1160,130307900022971),(1161,14832853164),(1162,11437445230550093021225),(1163,3481957),(1164,8121057348),(1165,999920078253678739),(1166,140203705983135),(1167,3481959),(1168,2941239),(1169,4058747601066272374822),(1170,544968543817842708),(1171,66528037658692),(1172,140203907727582),(1173,140203907596495),(1174,23892369444),(1175,17181548747),(1176,1121496923267866760),(1177,1616818657256849444),(1178,25636626463),(1179,131404995747998),(1180,1630365194897940522),(1181,1342104578082299938),(1182,14130485216627453763609),(1183,3383655),(1184,31132422646974139901181972),(1185,17614096474918247351157474233877225490),(1186,1892502),(1187,1121496924677259414),(1188,116554340130821),(1189,140754602025023),(1190,1818647),(1191,27984953380),(1192,1228871),(1193,4686017963266446606378),(1194,169337273360389),(1195,3088681),(1196,140202431004822),(1197,3022969),(1198,3383679),(1199,14499523693536048365572),(1200,572023680713678910),(1201,2924853),(1202,37387355201577),(1203,136904768397481),(1204,1878030185027371028),(1205,544964695325704212),(1206,210015244476478),(1207,4058747612061388652585),(1208,170978017976361),(1209,140754199961605),(1210,1724901199821701128),(1211,1153061708514517182),(1212,129207314800794),(1213,20737310770),(1214,3481897),(1215,4685981960860928294960),(1216,104466155479194),(1217,572008833682415657),(1218,210015244378174),(1219,1144036913717887150),(1220,16711590057),(1221,3448953),(1222,3088705),(1223,66527366266918),(1224,1058467972920991898),(1225,3137657),(1226,4685981958111276548134),(1227,140202699243687),(1228,3449209),(1229,2629943),(1230,14765695181),(1231,14228750533),(1232,495455339551440964),(1233,1564831),(1234,16175177884),(1235,3416421),(1236,69827109437534),(1237,3416373),(1238,2629941),(1239,140754199961781),(1240,13208805613259799248999),(1241,113262516822174),(1242,4685968442364458041376),(1243,140754603008207),(1244,1695894),(1245,1607807609510068232),(1246,1148521271623344282),(1247,1612358493171146790),(1248,1612358493171146822),(1249,2916357),(1250,1720444884227842110),(1251,25703252004),(1252,16711614633),(1253,16711606441),(1254,1333157301674344456),(1255,1144036913717919911),(1256,3137893),(1257,3449129),(1258,210015244574799),(1259,986392784549527699),(1260,878300893853974677),(1261,851281496790900884),(1262,136904768397465),(1263,140754199945369),(1264,210015244501047),(1265,195720317820963),(1266,2531625),(1267,98966449619093),(1268,210015244632119),(1269,1396146124611698710),(1270,8191340768109398540446),(1271,8781713157803979694253),(1272,1153041365200363714),(1273,140753663336636),(1274,14228742341),(1275,470968576149796767899684002923542193684484),(1276,169328750534692),(1277,1441184320042999840),(1278,175925551824927),(1279,1747458233507364940),(1280,1396149973036736534),(1281,175924880646176),(1282,175925887369241),(1283,195720653922372),(1284,170982581846078),(1285,101167217803325),(1286,195720318197837),(1287,195720251088973),(1288,14765695171),(1289,1396148323769270294),(1290,120960977551455),(1291,1612358492768493606),(1292,1121499673590669476),(1293,128656686538949),(1294,170428262178838),(1295,1612358492768493638),(1296,59379131236388),(1297,8228243272802927886523),(1298,140203907711196),(1299,140203907711164),(1300,210015244476475),(1301,70730351788226115544826010),(1302,8121057316),(1303,15838453821),(1304,1818695),(1305,122060489269450),(1306,1720444884228071518),(1307,7822248249101296885912),(1308,1657386792662171689),(1309,59377587757097),(1310,196827480440935),(1311,136354072313941),(1312,1333127614860410888),(1313,1387141674136051732),(1314,127557309063304),(1315,15705358483),(1316,227054654513205),(1317,1414164371814653978),(1318,1612349146650828835),(1319,824251651280019592),(1320,3449191),(1321,1616862092395864126),(1322,3137847),(1323,572008833413955622),(1324,1612349146650828841),(1325,959370086870974617),(1326,11363577184513824161817),(1327,140754602614943),(1328,102266796671027),(1329,129757137559733),(1330,2040049),(1331,129757137698997),(1332,207272840904807),(1333,572015983461122086),(1334,195720317935657),(1335,14899732639),(1336,1058466322647072955),(1337,1076489516310028442),(1338,14294753301),(1339,17114800369),(1340,140204444131481),(1341,1004406083547381919),(1342,70730351788226115544768659),(1343,210015244632123),(1344,3481969),(1345,1724940787072499760),(1346,140203907670238),(1347,1153061708514156719),(1348,4685981958111276613694),(1349,17181909223),(1350,1396185707164639270),(1351,1396237934436737074),(1352,3023169),(1353,122060556378259),(1354,628946084140262211876436181086),(1355,1148520721598955670),(1356,3547447),(1357,170428262178854),(1358,524942193923181557990164701330),(1359,15637594249),(1360,1049439878985752726),(1361,112712626946228),(1362,140752388325595),(1363,140753260478620),(1364,4685896366076239192089),(1365,131957302050973),(1366,1040435979809480854),(1367,11585127268431583174682),(1368,116558434082900),(1369,74772227088453),(1370,140203706245310),(1371,1818819),(1372,1622111),(1373,210021687222382),(1374,1597590),(1375,1058450378654703779),(1376,1720444883825385566),(1377,1720444883825385563),(1378,7527127368819182772372),(1379,140754199847065),(1380,855787295844130979),(1381,1396149973305188390),(1382,1053958868621434964),(1383,1058450378654703791),(1384,1396146124410462255),(1385,8892393614000101343428),(1386,169328347856941),(1387,130307832791211),(1388,129205368479917),(1389,122608164495519),(1390,136904701313193),(1391,175926021685273),(1392,1387155418031472669),(1393,25703366706),(1394,4685896378171135549490),(1395,421968579602586680676597562990033339809798),(1396,4605253625684767285335540758245291471973433348),(1397,4169428064409286533161),(1398,1703910586891928834940339568640004),(1399,15121510078609214046209153087049875460),(1400,140754199961753),(1401,1703885825068828578298268649308164),(1402,1396185707433091094),(1403,139652204839033),(1404,1441214007326769193),(1405,1035949972367810662),(1406,3137857),(1407,995415378645057725),(1408,38365611197765780921311502653806152128594427559940),(1409,1657386792661942313),(1410,15121652085187000624538223610226065412),(1411,13208440772759499759657),(1412,1441214007192395801),(1413,104465954168985),(1414,628944270603760678959393521777),(1415,1387141124380311572),(1416,2089281327771039405301756061679620),(1417,229254281846834),(1418,14899667097),(1419,11585406543835483824178),(1420,14351949740946371952644),(1421,1878118146159034404),(1422,1441221703773937689),(1423,959333244640575524),(1424,1878118146159034409),(1425,569483248557709473859642834972),(1426,571989591826178073),(1427,119996808533136885667880984),(1428,15503646873),(1429,10182981049200192692242),(1430,107605761522903003248869412),(1431,14499559723433250127876),(1432,119860995498074),(1433,14130485216627722174506),(1434,139654620758101),(1435,8191345281055881330840),(1436,14698586260),(1437,128657827389637),(1438,140203907522741),(1439,1720444884228071486),(1440,544968544220520489),(1441,14499519159699180265490),(1442,1085496717511073988),(1443,202317723713613),(1444,162731278016529),(1445,1445688469291941908),(1446,116560447348790),(1447,13691756725),(1448,162730472669201),(1449,1144016572148334655),(1450,1612349146650714147),(1451,98966247743540),(1452,9372026982009962094644),(1453,8855473082259450224692),(1454,116560313131060),(1455,12282175583),(1456,9150639029325103300719),(1457,175926021586969),(1458,1117005968963780728),(1459,8855473099851636269140),(1460,8154289629232989634696),(1461,810737553594581141),(1462,98966248038452),(1463,1117014761432326198),(1464,1612349146651041871),(1465,1891581666443829273),(1466,382840057146810393),(1467,8486331036854419472534),(1468,1724948480231120921),(1469,8117553791813352095893),(1470,12765570287405265018909),(1471,14764843069),(1472,990909028090732696),(1473,1892375),(1474,1896085269695488070),(1475,1144036915529965726),(1476,1441185969578876953),(1477,1441221703706779673),(1478,202317723713553),(1479,15839232093),(1480,792351145424765184929977245737),(1481,594280738954618922648581144628),(1482,572019282264440900),(1483,1896077572711030825),(1484,1391674414445535273),(1485,1067457028019355804),(1486,1062180362358285082164988190740),(1487,810733705035440277),(1488,12765570287955625025562),(1489,195727835439212),(1490,1720444883556851791),(1491,131951596798037),(1492,1044943978355826841),(1493,1387141674135879699),(1494,10201538577),(1495,100065961246871),(1496,179225630400581),(1497,1121500773102297254),(1498,229253677752355),(1499,231452701007907),(1500,59379131383858),(1501,178126521458757),(1502,1148521271623344298),(1503,28253716516),(1504,3023205),(1505,1607847196761096233),(1506,508967238280708137),(1507,572019282264227881),(1508,8744810636617775857818),(1509,1342104577746755623),(1510,544997684701659216),(1511,104466155413658),(1512,995398884292640925),(1513,20871528498),(1514,851279295821291666),(1515,1396149973036736550),(1516,100617462005913),(1517,959370087072440473),(1518,1121513417821560985),(1519,195720317935661),(1520,533621244179013000817891652767422353637382),(1521,17114800312),(1522,23891640325),(1523,127005808066706),(1524,1724175665335251888982071854546948),(1525,1391674411291320345),(1526,10920936392637465042980),(1527,1333127614860410916),(1528,132507124949145),(1529,14314907612571175788578),(1530,1724210330074572507794143667339268),(1531,66527701671977),(1532,28253388836),(1533,1396185707164614694),(1534,1058450378587496602),(1535,210015244656719),(1536,140753260740789),(1537,12175256455500821782597),(1538,140753663393979),(1539,117572721930475793989894150),(1540,1724210337932664095240080878256132),(1541,1148547110146531482),(1542,1144045709810909342),(1543,17114652846),(1544,120960574496915),(1545,3137883),(1546,14130629349410131845146),(1547,136901614280841),(1548,136904701288617),(1549,918837140670292132),(1550,1630365194897940554),(1551,104466155479210),(1552,120960574726297),(1553,1062977619929817301),(1554,195720250826797),(1555,14899667103),(1556,131405465313438),(1557,1153061707239186583),(1558,1044951675071643784),(1559,1153061708111470767),(1560,140754603040975),(1561,9187307303958129877142),(1562,828755250974539926),(1563,855784546662473897),(1564,14899470489),(1565,126454038577237),(1566,126458065518694),(1567,113261375897751),(1568,102265051635863),(1569,8191340768108593004690),(1570,860289795624386711),(1571,837761893560393765),(1572,1053963822665654466),(1573,1058466321975730331),(1574,4685968442363786805298),(1575,53171411944246874040440440586586079236),(1576,106663500832919),(1577,1153061708514443471),(1578,1657386792662171727),(1579,6789163014333828087944),(1580,7822239234750920949799),(1581,1818831),(1582,8080592741425252483229),(1583,1148544913472209071),(1584,104465886920851),(1585,119860459299015),(1586,1153050712055963829),(1587,4685968447312394436646),(1588,306267317199994888),(1589,819742003801809045),(1590,999899183438823573),(1591,121508518387863),(1592,9408839397119228428474),(1593,77077839544019370745839802),(1594,1121523314768527556),(1595,279806791444515198704260890646),(1596,1144046258962169919),(1597,77380661222659848177696918),(1598,1148554259388022904),(1599,1067456477927940244),(1600,1153033666941001876),(1601,104465886945433),(1602,1085498367852232874),(1603,8781695141206715383966),(1604,1603450795691753517),(1605,2089298664070889265111775794298884),(1606,616558220159672806966648078482),(1607,65893984282842114504745106),(1608,14130777950603501297690),(1609,990909028493385881),(1610,120960574849045),(1611,121510330605755),(1612,140203907522747),(1613,145655974592827369775372087065332959723524),(1614,13691756731),(1615,65893504672012992762839186),(1616,1153061707843092655),(1617,936857587298926744),(1618,4685882855277625532441),(1619,140753663336629),(1620,140753663393973),(1621,828761848581218365),(1622,1441214007326613529),(1623,140753327792309),(1624,136901614297225),(1625,2287666510258040602660),(1626,10921661468328711192600),(1627,1067474072261599404),(1628,1040432681274646678),(1629,1148548761762881719),(1630,8892321538262712098969),(1631,8560244127685068505224),(1632,130857387237542),(1633,64079267288767121828520082),(1634,15503384722),(1635,1148547112495603902),(1636,2292112849937298661624139822972932),(1637,1040440927007817886),(1638,9408915964908688171167),(1639,1541591888941272553707278082113540),(1640,122059079737491),(1641,1892535),(1642,122106156644342787438133278),(1643,1148526768912973971),(1644,127006948999314),(1645,959374484850278546),(1646,140203907334319),(1647,113261375856791),(1648,1053963273782206618),(1649,140753663074477),(1650,1612347497383321641),(1651,66527836299302),(1652,126454038732902),(1653,945862965437688215652686356590),(1654,1724940783850954777),(1655,1121499673456353444),(1656,15638184133),(1657,72542412176404673762861118),(1658,96722551909212737309032510),(1659,139648178307193),(1660,9372062984418702459000),(1661,102265185853589),(1662,594281949503887124852529684564),(1663,1148531167496462499),(1664,999920078253711519),(1665,995400533492850834),(1666,8670843500392709537940),(1667,102264782626874),(1668,116560716038202),(1669,1144016572147818555),(1670,13135225826743652696132),(1671,9371900854832117121108),(1672,116560715784250),(1673,139654621462654),(1674,1622039),(1675,13208377722364716572713),(1676,228706942173246),(1677,986394983572717723),(1678,67103463590368790980288686),(1679,8191345281055881379998),(1680,1724948483452756038),(1681,846776247090618516),(1682,9150666053125849776186),(1683,113261375930526),(1684,1004423127252713630),(1685,837768498012176421),(1686,14093884488297558556734),(1687,777501304935034428973220593690),(1688,8855473085557985108026),(1689,824258248618221716),(1690,121508182917277),(1691,589330793994158900944882360507),(1692,115461787773155301506318398),(1693,139648178307157),(1694,139652205052030),(1695,1144016572014461054),(1696,1400681610680279065),(1697,41210956514425603238532801433997598840),(1698,17114554566),(1699,8707723493685574607012),(1700,129757137559725),(1701,1080992568865448047),(1702,128657088520298),(1703,8634076146574323916986),(1704,7600896323567142273179),(1705,108208011494538636239503430),(1706,136353669906457),(1707,136353670168696),(1708,846777897163530409),(1709,837769594772381754),(1710,120410818699411),(1711,122608030015637),(1712,7822239212209657339963),(1713,990912328102264981),(1714,129205636882583),(1715,129205905408183),(1716,990912328840593594),(1717,106663500767381),(1718,108864671596693),(1719,9372026984762097385631),(1720,5829873772956795175048),(1721,9408902456310104449197),(1722,115461271246282647860666462),(1723,74960116246193741512245396),(1724,8633923006041897058458),(1725,1116992771199557683),(1726,954863182198333499),(1727,1080963973643755579),(1728,11584825526706525061146),(1729,96722551828111107021045792),(1730,96721887745345894692323388),(1731,846777347407683748),(1732,120960574529689),(1733,1035930177400258623),(1734,106663500800151),(1735,986399931912011934),(1736,8191345281054069194903),(1737,126458065264742),(1738,1396172513293557801),(1739,75263454537274165730443410),(1740,1035927976698961979),(1741,828761848514125972),(1742,1121496924677275796),(1743,8855247895680004948027),(1744,11364230276286700634171),(1745,579425458335557319527531774011),(1746,113811936993429),(1747,8634067138823836876949),(1748,628946083992490100903155580988),(1749,69520392793304724877361301),(1750,572019281995685929),(1751,8855256880339204530230),(1752,1144050657008746559),(1753,120960574726301),(1754,9408830389920308936850),(1755,1058450378587398298),(1756,1035927978377003071),(1757,76773504971112083230613572),(1758,4827755765672994872631162500858019),(1759,1053942376886517823),(1760,4685954936510895005737),(1761,927846539149631651),(1762,121510733258939),(1763,999919528095088794),(1764,14094393464882962882622),(1765,115461787800176897257627742),(1766,1117021911076978808),(1767,38387564223372725196677199),(1768,873798943896707223),(1769,3137899),(1770,3501638963419682434022504760086342791531200516),(1771,14094267337698205089876),(1772,990909029164687507),(1773,109413689213079),(1774,9150512907099087233144),(1775,229253677768757),(1776,1441185969176051741),(1777,122058274209947),(1778,71032620136617919116566675)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2109208,get4 s2109208 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2109208 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8d442085250ea9 0xf026f3c05706a2 0x1a1c23a853d0e4e 0x1be42e08705123e) (w 0x365442882b10dea 0x1f3c455472783b2 0x20ac6f388b90e4e 0x13f427d888910b6)) (q (w 0x1c9e46284f30a46 0x1c9c6f3c4e5091d 0x148c11947278036 0x299c48982350a4a) (w 0x121c1644233969e 0xaa45eb86f51356 0x22ac6d883c703b2 0x22240de88c511ae))) (q (q (w 0xf1c6a18a70878f 0x6c5a282331136 0x8d44894d43801a 0x10342e38c851a6e) (w 0x29c40c5837b16ca 0x8cc44d8d43078e 0x8ce006801b168a 0xbe416980c11b99)) (q (w 0x29c62538874878f 0x365429288ab078e 0x226c3e18b4f0dee 0x8cc45c8983101a) (w 0x1c9c00d8b451112 0x8ce00688c511ae 0x260c03283511171 0x299c24a889b02b6)))) (q (q (q (w 0x1c9c11984e50c52 0x3444488d7168a 0x21445b742338036 0x8cc46e85b51112) (w 0x13cc00688c511ae 0x1c9e39d8be0878f 0x231425388e910e9 0x22ac5288d530792)) (q (w 0x29ac31781d90f86 0x23742da8889078e 0x379c00688d70466 0xcfc58e42338036) (w 0x2f6447788750cb2 0x226c22681d109fa 0x1e8c6a98a1719ca 0x2944129866d141e))) (q (q (w 0x1f143e484c50dd6 0x214453f88ab0f86 0x16d442d882b0fee 0x222446288d711ba) (w 0x30146a78de71172 0x164c2fe800d09e6 0x94e119859d1226 0x29b444d8b4f0c49)) (q (w 0x94c31787c3098a 0x166c46e89130b6a 0x160c2fe85930b3a 0x3446b88890466) (w 0x8d40e48266801b 0x18c2119c34b0542 0x317403242539b72 0x1ff4073849c878f))))) (q (q (q (q (w 0x17f603e84128b3b 0x8ca39dc34b1ab1 0x156c00642338b2a 0x165611a8334801b) (w 0x2f2c20e498386a2 0x2dbe00a80d4968b 0x269c4d58b2d0e09 0x2f86116832e965b)) (q (w 0x1dc262ec2830661 0x346894ce5965a 0x350e04f80be9a6f 0x269c15d8de71a6d) (w 0x34472860f0f56 0x5540ab82d2801b 0x34de254887282af 0x19235cc6b90381))) (q (q (w 0x31946004d4f8392 0x140c28389b298cb 0x373658a8bd91616 0x13a44898b4f1ab1) (w 0x358c0884de98606 0xd3c5a78195125e 0x188431285071556 0x1046f48c65154a)) (q (w 0x34328855f0606 0x3ee07d89a88223 0x3724675835b183d 0x96430787a912ba) (w 0x2d3c0e486231b0e 0x31946a584e91226 0x2d3c497880499d7 0x18843128aab069e)))) (q (q (q (w 0x157c6328ceb154a 0xf1a402c00d0ca2 0x31921e3c12d0af2 0x194431245798ca2) (w 0x257450a8750954b 0x14b40328763085e 0x28562c181b10392 0x35522bcc00d0af1)) (q (w 0x1cc435d4ceb89ca 0x16c22181c11806 0x29342b485f1083e 0x19b4295852d1aa6) (w 0x1314528877b1502 0x1f0c3e087c50f92 0x16ac4558db10f9a 0x1cc646e858511ae))) (q (q (w 0x10bc50a8d6305a9 0x18841a78b4f06ae 0x1cc417b86510c4a 0x7e4256857919d6) (w 0x3447082bd0abe 0x446402811110ea 0x230a2bcca7f1a21 0x13ac5534731894a)) (q (w 0x3022402c00d0ca2 0x1eac5968705033a 0x183c155895306e6 0x207c3f588bf1166) (w 0x16cc2d88b5b109e 0x25742bc87310b56 0xce41a8860f0f52 0x342728913100a)))))) (q (q (q (q (q (w 0x27a444f45798222 0xaec4d8480594fe 0x254e2f884630b56 0x1ec44d38a81123e) (w 0x2a924d8c5ab0f56 0x1cc24f4c579001a 0x188447e815b092a 0x1eac4d382bb0ca2)) (q (w 0x27a42bc800d0c1e 0x18cc4c28290942b 0x26ac372895d14fe 0x24943d587a9017a) (w 0x362c45982ab0c1e 0x213c40f8895117e 0x19442bc86208523 0x1044d84aa5801a))) (q (q (w 0x342af8c098c1e 0x24440ad84910522 0x2854552858311fa 0x12b42bc89e90672) (w 0x2a044a942918222 0x1f0c3e284c514a2 0x23f427586248af3 0x254e00686510c46)) (q (w 0x27a664e84e90c41 0x1b5c0f082291201 0x67c139865f0d86 0xeb4697831d014e) (w 0x1ab437289bf1382 0x1f0c3e086eb14a2 0x22e41b182ab14fe 0x16ac44d882b0fee)))) (q (q (q (w 0x29c48889e8814f 0x23844a983390ca2 0x7e42b0829111ae 0xa46088800d0abe) (w 0x209c46a80fb11b5 0x353207dcd4b10ae 0x10430789b10b0a 0x13946c981f901f6)) (q (w 0x26c430743ad8c4e 0x7e460480fa8c4f 0xa4432883ad0b06 0x94a1d6c00d0abe) (w 0x1ea4279895d162a 0x352c1d6860f1352 0x22d2129c00d0522 0x13a43138c9d0b0a))) (q (q (w 0x1ea44ae8a7f0c42 0x1046a580fb0c1e 0x94c2af829103f2 0x189a1d6c00d0ca2) (w 0x3ec02083ad0b06 0x342af81f90522 0x2c546dc839a875b 0x1ed427985170cda)) (q (w 0x16143078bcd1352 0x94c19c83ad11a6 0x352c2af81f901f6 0x36c207dc00d0522) (w 0x2b043e684f3162a 0x352c2af80410af2 0xa4446e858511ae 0x3ee00680fb11c2))))) (q (q (q (q (w 0x2072129c2351081 0xa46266849d015e 0x13941d6c4a51561 0xeb2361c0fb0c4f) (w 0x3ec00d86c3091e 0x3407d8d368d87 0xe9439483c0903b 0x27040df846700a6)) (q (w 0x14ac5c685f10ece 0x2a0448f89c30a5a 0x16ac3d587b1134e 0x4fc5b6881d0c1e) (w 0x3ec361858311fa 0x279c67046c38222 0xeb440ec491091e 0x44407d86270d86))) (q (q (w 0x189c07d8ce88c4f 0xce44f480a68c4f 0x157c0fc86510c46 0x189c47088d70222) (w 0x14aa053c561001a 0x1892361c52d004a 0x23f427589539222 0x15e455d84cc9363)) (q (w 0x123c24883df13ce 0x15e625388c50b56 0x29c2c188fd09d6 0x238407d88750222) (w 0x29e31388d7001a 0x15e238bc7170f99 0x29c46e858519d6 0x189c46b88e110ea)))) (q (q (q (w 0x36006811101f6 0x10e42178d630929 0x1894310834f169e 0x379c46340a789ca) (w 0x1eac4d382bb094a 0x3600688e50c1e 0x16bc29d826d0be5 0x308a07dc91f1502)) (q (w 0x14142ce411189ca 0xaee073803684db 0x15e609a89911081 0x1ea313c64b0019) (w 0x141453748418a4a 0x1414615849c9323 0xe1432149e99a8a 0x189c4f4800c942b))) (q (q (w 0x35440098a2a8c4f 0x14f416e879a8027 0x29be6ca88aa85bb 0x2252552c439091d) (w 0x2282558c87903b2 0x2aee4578c591596 0x235a604c42d09a5 0xf3c5154a6f94de)) (q (w 0x28ae24e8d451882 0x1272611c5e10c8d 0x337c24e4ce9987e 0x5f40c3810e99bf) (w 0x24dc6398c3e99d7 0x24de1458991093a 0x19126a8c33b1249 0xf446a24937926e))))))) (q (q (q (q (q (q (w 0x21f45f6889e9aa7 0x31ce22f8c7297db 0x17826aacc4b09a5 0x312a6b1c08100fe) (w 0x13942668d1f011e 0x30fc292807c9897 0x347e291849d01e2 0x361a6c9c33b1131)) (q (w 0x244c30e8de98392 0x219c292826c9bd7 0xb8c450888d16ea 0x127455a80db06b6) (w 0x7246a34ded8a46 0x134c2ba89130c3a 0x311401b80af099a 0x148c24e8ab50a4a))) (q (q (w 0xe1c68f4def98ca 0x347e0068647070a 0xd6c4478a01113d 0x127455a8ded01b6) (w 0x240c6258d1f14c2 0x347e006860f0f52 0xe1c4d98c3f0e8d 0x37ac32388fb070a)) (q (w 0x347c6f7874798ca 0x108421248fb801a 0x109625388668843 0x148c3fe4d1f9142) (w 0x9ac0b289428ffb 0x30fa4a1c3990736 0x1ff624e87fd01de 0x1ff261fc57b1aa9)))) (q (q (q (w 0x23ec2eb85d50a4a 0xa645f648fb801a 0x2fb645988b710fa 0x23ee31388fb0abd) (w 0xf8a6aac5a31839 0x99c2148457041e 0x4dc0d781a909a6 0x13ac4898a470a4e)) (q (w 0x190430e80810036 0x189c47d855f001a 0x102409b84d2841f 0x83c204c081002e) (w 0xe1c323420f89d6 0x26464c88ab49bdb 0x23ec006820f0026 0x191a009c4eb09d2))) (q (q (w 0x20c515420f870a 0x13a447d800d0026 0x2041c4401389d6 0x4c30d89e88713) (w 0x2aac3144013801a 0x12744c88c410522 0x340098991899a 0x22fa009c62711f6)) (q (w 0xf3c20949e99aaa 0x127462080610936 0x35566398a2a9883 0x4c00684e909d6) (w 0x116c6204df191f6 0x37c422dc4cd0996 0x21c2009c8fb0026 0x365444248fb8326))))) (q (q (q (q (w 0x221a620c8d3114e 0x23546f8c8a91b2a 0x22dc51c887c9be7 0x39467d81089beb) (w 0x103443a84d305fa 0x226c5b2819516ea 0x22e43a38ded041e 0x346f7855e8213)) (q (w 0x2dd413688748e8f 0xd6c08487471136 0x22e429186470eaa 0x312c46286270abe) (w 0x14942758013001a 0x340414886288213 0x132c00685750c8e 0x1de43c641098212))) (q (q (w 0xfb414788090be6 0x186c30e84d304ce 0x191c68181af0352 0x168c52385270c82) (w 0x235c00684091226 0x42427588dd0b0a 0x28ac009862711c2 0x3408484e909d6)) (q (w 0x3431381091322 0x9b649f870e8213 0x23e04781310999 0x17545b28523187d) (w 0x4c084800d0bae 0x346aa81088027 0x116c00984eb09d2 0x134a006c0130212)))) (q (q (q (w 0x2d92009c4cb18de 0x16d446341099256 0x358445741319182 0x2ddc2918d6a8523) (w 0x102617d85251b3a 0x296222dc99b1b29 0xb5a2baca390ed2 0xa340cb825b04ba)) (q (w 0x35ac2bd857f0716 0x149400987fd03ea 0xf3c1e8849d0812 0x237a0fac00d0936) (w 0x3212dcd4b0b46 0x2046b7457b8aba 0xf3c20980128b6b 0x6cc471462787a2))) (q (q (w 0x1d560db89428e8f 0x32a23b4c35d1ba9 0x7d43278ce31226 0x2f0429641f5801a) (w 0x1ff646f85851472 0x28e241cc5851071 0x13a46c849918b0a 0x115c515c41300c2)) (q (w 0x1274009849b0766 0x22ca0fac57b03ea 0x1494515457b80ba 0x126c1d984570076) (w 0x2f0624e80f10026 0x227c2bd8dad0e8d 0x34fc2bdc05d10fa 0x345e081f50aae)))))) (q (q (q (q (q (w 0x230c63c8cf283eb 0x342ae81f48e8f 0x2f060788b7683eb 0x230a61fc2fb00b1) (w 0x28e443c4c4b99e6 0x33ce2c2889698df 0x21f444788311169 0x22644b88df09a03)) (q (w 0x340e44388b711aa 0x1d0a6aac1bd1965 0x340fa8649126e 0x7d602e8d06801b) (w 0x185a49bc3090c2d 0x53c06a4d6185f6 0x2ebc24e4d6f815a 0xac45e98d949b23))) (q (q (w 0x116e22d8cac9bab 0x191a6f6c35d10cd 0x1a8c0904def8712 0x223405d88668d47) (w 0x192430940bb9142 0x184a6fbc00d1be3 0x37ee0068df98c9e 0x37f643b8b751139)) (q (w 0x13a424e86270935 0x312e1b18c4a8c4f 0x376e24e8ddb0935 0xd626ffc42f0b3d) (w 0x5466ff862902a2 0x132c0a8805f1bc5 0x5463138dfb099a 0xb540e283b70a4d)))) (q (q (q (w 0x35bc6c882fb1b3a 0x189c0a884cd0996 0xc2418383d882a3 0x37dc00681510c2e) (w 0x312c45b41519bf6 0x186c2bf826685ab 0x82426689130c3a 0x4141858baf041a)) (q (w 0x10a44fa83eb1962 0x127430b86130026 0x5460068dfb02a2 0x305c21489f507d5) (w 0x54424e86170026 0x23ba0a8c00d1bf6 0xa429d42098b5a 0x76c29d420d8b5e))) (q (q (w 0x22c1d041db8b5e 0x99402a43b78112 0x189e20d8c0280ab 0x342a205c0830815) (w 0x99465b4c038626 0x96e29a825a9897 0x362265bc2f91b99 0x11dc01544e789ce)) (q (w 0x284e1548a128057 0x369a638c50518e1 0x18c5624d0b891a 0x32060318c80958b) (w 0x2fd231dc07f0c75 0x323c09e4bf58042 0x180e3158602827b 0x36021e3c3c700c9))))) (q (q (q (q (w 0x1546254c8f8562 0x96e2f3825a9897 0x3412015c2af0055 0x62c31d4d058a46) (w 0x36061c281f08c77 0x4f25e0c0151781 0x1046b8413d802a 0x2f7e2c78bde9ae3)) (q (w 0x37e221ac435054d 0x1e8c43145598ab2 0x1e2e19d82ab0f16 0x21fc6c289ad0f45) (w 0x168c4604da78676 0xb1c0db8af29b9b 0x4ac0b04af39202 0x58617e82f28257))) (q (q (w 0x2b92179c5850ae9 0x6ac17a4ae58562 0x269431141ab85de 0x301427484eb193a) (w 0x148c4204c058c9e 0x34762078d1c9083 0x302a6f1c55d126d 0x188a420c841026a)) (q (w 0x17ca605c6211b8a 0x2f0c5364dc58526 0x17cc54883a09787 0x228462c8a8c9bef) (w 0x37ee1c186449bf3 0x2f3c11f450b8a16 0x380614c897e9bff 0x244c5318597078d)))) (q (q (q (w 0x1e401b81ce878f 0x94c56c803900f6 0x32320e7c34f078e 0xcd4031805f04f2) (w 0x352c31a42539af2 0x165e12d8574878f 0xbc2646c35b18cd 0x101c2fd4e039366)) (q (w 0x302a702c61d193a 0x148c0dd49b19362 0x37942bc4e078a4a 0x4d47028979066a) (w 0x2dda2bcc9b11c0e 0xc0458585031b86 0x184a4d8cb1501da 0x2ebc2694de58aba))) (q (q (w 0x381624d849d0766 0x229c4548e0110f5 0xf1c5608dbe9c03 0x22a21e3c3c71b72) (w 0x2262703c8a70b0a 0x352c5044cf399e6 0x280455882e69413 0xda424e80db1412)) (q (w 0x22a4418887a9413 0x2824558c88d114e 0x96c4184a099a96 0x2364471888b11be) (w 0xc1c504ca09113a 0x382e1a787e09c13 0xf3c0dd8e091412 0x21444424a098936)))))))) (q (q (q (q (q (q (q (w 0x201c0124e0991a6 0x14b429582a915c2 0x2a542c28c6f1472 0x2a043e186eb098a) (w 0x19b41b486d50f8a 0x1f0470480270f92 0x2a566a58ab1078e 0x382646a89911105)) (q (w 0x298a706c3071529 0x94c0e584c704c6 0x2a541a78e0b05a2 0x94e27989b11c1a) (w 0x222c46f825b05e5 0x94c46c88e3115a 0x15e46f189b11412 0xc042838c3284a7))) (q (q (w 0xbce4d88b1501da 0x231c1798de319f9 0x287a129c57904a6 0x141c69442f394a6) (w 0x9740cb49b18a06 0xf446e18dbd065e 0xed40dd81ad035e 0x9b403a41978936)) (q (w 0x352c46988fb0a76 0x9b6418888280eb 0x1d4535889511aa 0x307c19783391a96) (w 0xdec17681d10502 0xf9c1d88c2c80eb 0x20a40d682f485db 0xf8c21c899e91f7)))) (q (q (q (w 0xbb43088c0b086a 0x140c279804300ea 0x6c461f40759362 0x96c41887fd113a) (w 0x2364471888b11be 0x267e26788c28ffb 0x23ec24c80750ff9 0x272c0cb89b106f6)) (q (w 0x1d612985790bba 0x134c26680811891 0x12747028baf01ea 0x30ec4e08ba6832f) (w 0x22fc4e088c28bbb 0xf1c3e18a510bba 0x382446945dd9a7a 0x1f145288a810a72))) (q (q (w 0xf1e6a583c70f86 0x3d424f83c90bb9 0x1d40cb84f30a0e 0x15e4523857904a6) (w 0x134c62484cc80eb 0x22545ba88b2832f 0xe2129cd8b10de 0xbc45e083cf03da)) (q (w 0xe60768301093e 0x272c01c840903e9 0x7d603a81511362 0x7d44488da7115d) (w 0x10244d8803905aa 0x34fc03a89cb02a2 0xe603a89cb0812 0x3b41808bc101ad))))) (q (q (q (q (w 0xc0430b8a9f196e 0x6a466141f581da 0xbec02c8bc11b3a 0xe44e581f507b2) (w 0x148c01b403980ea 0xde1e4849f01ce 0xb1a0faca011121 0x2e2445744838906)) (q (w 0x15e6148886b1122 0x22ec5a98dfd118d 0x1ff61b482e28bbb 0xf2424f80db084a) (w 0x29842bc82531382 0x1f2437b8a510cda 0x1d1c2ee8d750f86 0x54427989891bc6))) (q (q (w 0x227a129c03900ea 0x27022bcc87d10a2 0x6345504037806e 0xa6457a839f01b6) (w 0x362c44188a51166 0xa4462c89948bbb 0xde29280368523 0x278c10f8bf515c9)) (q (w 0x24e441c8e010a5a 0xcc01b8c410b0a 0xa441b189c1132a 0x13142ee85ab0af2) (w 0x1dec3e18a510dee 0x35d43e4866d0f82 0x37cc45b4037857a 0xc1c30b80370bbb)))) (q (q (q (w 0x35d43e186f70af6 0xe403a815109e6 0x35b416b403784a6 0x7f429183c90362) (w 0x1be44be891f0a7a 0xa640ec83390a4a 0x222c6d48b0d1b2a 0x34fc46c88e3115a)) (q (w 0xe403a80371176 0x32b4437403784a6 0xa9a3a3cd8b1106 0xf9e1f483e70862) (w 0x1e9c523861118c9 0xf9c07a8c6b002a 0xd8c54483c9093e 0x17743a385ab0af2))) (q (q (w 0x1f0c3e486f70cda 0x140c2798d750af6 0x10c03a81510a0e 0x5461298039006e) (w 0x22b4445845b10ed 0x22ec5a988d911c6 0xe4129803702a2 0x36e4319403780ea)) (q (w 0x3d455e40398656 0x299401b40758376 0x54606081ba806f 0x2c2a129cc5d0669) (w 0xcae07683011c06 0x1fbc41188530cf1 0x4c609888be87d3 0x351424e86491855)))))) (q (q (q (q (q (w 0x347201bc0370a0a 0x2272218c07f0102 0x1ea2bdc8df0f26 0x246c11b822d0806) (w 0x19e61548ae28807 0xec01a842907c9 0x1d1e48d84cb075e 0x31d23c9c5a51181)) (q (w 0x132c1d7803b0852 0x1474290851f1236 0xf5c24d43af806e 0x15a46e9863091f7) (w 0x28262d28585132b 0x178a535cdaf1561 0xec1f2428b8516 0x11c41538a7d006a))) (q (q (w 0x148428f83af09d2 0xdc2a880370a3a 0x178e57c888a875f 0xcd253ecc0914f9) (w 0x23ec01b4a958462 0x2a862d28994953f 0x185a1d7ca9f075d 0x246a54fc54b05d2)) (q (w 0xeba53ec13514fa 0x1e4c46143af980a 0x2ac66ff83368f27 0x2ac255ec551006d) (w 0x275c03d4ae380fe 0x275a3a5c74b050a 0x321c2a5807b0502 0xa2c2a5474b8e96)))) (q (q (q (w 0xe42145c74b1366 0x1f409a8ab1153e 0xebc145808308c2 0xdc28e85210a3e) (w 0x2802145c03707a6 0x1544145474b8dee 0x414021428b806e 0xf4c176849f0c2e)) (q (w 0xa2e602828a820b 0xa2c099818b15c5 0xdc1d785210a3a 0xf9421982a68517) (w 0xd403e874708e2 0xdc28f851d0076 0xee2908036806b 0xe0462f4035806a))) (q (q (w 0x3c2ec874285db 0xebe01b828b05da 0xd20abc1570329 0x1e9201ac3af157a) (w 0x141401a43af860e 0x172c64340358516 0x153432685e50a12 0xd61458037006a)) (q (w 0xa2c01a86490a15 0xf9654e87a6806b 0x22ca004c0091bcd 0xc1439d45099b42) (w 0x1be448f853c8a9b 0x1d1e15383e08e77 0x8be117829d0519 0x2a766e384e31701))))) (q (q (q (q (w 0x5560ca815502b1 0x6f419d82ab1965 0x363c29085fc82b3 0x17646f745fd9886) (w 0xd2c12a8334953f 0x6441cd4abd8f7e 0x2f060f4854a974f 0x123a515ca2b0025)) (q (w 0x2e643d14c0599c2 0x302628288f49733 0x17f22a2c5450935 0x20c1eb8a9f19a2) (w 0x2aac5cd45fd8a0a 0x5861c28160953f 0x4411b8cff065d 0x2e6e17c82ee846f))) (q (q (w 0xc7a605c7370a79 0x16646a44c2d8c12 0x148403d4c3389ca 0x2d3c63f4c3f8a3e) (w 0x316c50d4c4994ce 0x14142728de70996 0x100e201868098b3 0x65a340c38117c1)) (q (w 0x2ce262ec4570766 0x15463f4c5f9a16 0x194619813698cb 0x17c2738a9c826f) (w 0x379c1e28c59026e 0x4de28284e5099a 0x2e042728c930999 0x139426681370266)))) (q (q (q (w 0x357426641378a0a 0x4de282813709ca 0x3044048812b11f9 0x3242728a67169e) (w 0xf0c29281ba8123 0x242095cde718b2 0x4ac00a84e5011e 0x379c1e281370a0a)) (q (w 0x2d2441b408f98b2 0x7b417a40919076 0xe043af412b870a 0x172c2a7854a826f) (w 0x139e1c1864683db 0x1b4a2a5cc5d09a5 0x61c32346b98d72 0x189454f86208ebf))) (q (q (w 0x15562aa8bc0953b 0x21ea54fc3391201 0x32d25c0c88d1732 0xcf432c4bc18532) (w 0x100c34089129823 0x30ce2148cbe8807 0x24a2201c34f0805 0x168c53449298ba6)) (q (w 0x22fc46088c30c1e 0x141417689291082 0x28f2534c4a5011e 0xe0455a85a10a0a) (w 0x12741e78a2a947b 0x316604185051a8a 0x240c5474c5d94d2 0x2284158860f0f52))))))) (q (q (q (q (q (q (w 0xb5a547c08f115e 0x12945474c758392 0x175c1078ab506b6 0x29a62828a6918ba) (w 0x20c515812b00f5 0x235c48f8a3c8257 0x28ae28282ed14d2 0x36c480802b0049)) (q (w 0x268424e83390eee 0xf2408982370c02 0x2adc24d819700f6 0x216c415807f0b0a) (w 0x23742d1808314fa 0x231447088d71082 0x2b8417688ab011e 0x22ac1548a2b0dda))) (q (q (w 0x1414201889b1252 0xae0478a69118a 0xac17a80ed14e1 0x20c1c086471852) (w 0x141404788c500fe 0x1ee62c802b94d2 0x22ac53781d90e75 0x104538440391ae)) (q (w 0x27d41f584031112 0xf2424e80130852 0x1474006808f118a 0x29a401588b900f6) (w 0x141424d85051252 0x4ac1d9849a8027 0x175c6148c611886 0x20c009820f070a)))) (q (q (q (w 0x4e015850500fe 0x4c01b85db0e85 0x2e6a009c505011e 0x77c29d402b81d2) (w 0xa5c2c385f280f7 0x17842738b6481d3 0x42628581088257 0x313a107c255047d)) (q (w 0xa8c10a423f8292 0x36d40e281e51b0e 0x1e9a0f2c2f71bd6 0x8d42c042158a42) (w 0x103447c80570c36 0x1e42be89d680af 0x1902151c1331b6e 0x139a02bc5d500ae))) (q (q (w 0x2d9421883830546 0x34ac5f6405780ae 0x22445c4886a8547 0x1ee2d7807a8767) (w 0x33d2201c2db0a85 0x30e41d644299b32 0x14140098ce9011e 0x7d60fa88a08863)) (q (w 0x126a218cd530861 0x291c621445f88be 0x31cc1c48ab489cf 0x17f41ff89ec8a17) (w 0x65a1ffc08107ae 0xf545b281978266 0xf4409543d587ae 0x15e24d805707aa))))) (q (q (q (q (w 0x141402b864b0211 0x1f6202bc4310026 0x30e45384109999a 0x4c5b2808f118a) (w 0x139a095c4310a0a 0xf561ff808108ae 0x30cc44d81e50085 0x335c076887516ea)) (q (w 0x341ea895913da 0x19041ad850b07fe 0x2044958c73156a 0x231400985050256) (w 0x10c402b88b9011e 0x10341e88c708027 0x4e02b80130256 0xda02bcd351b2d))) (q (q (w 0x4e04780131812 0x14e2047c5d31429 0x1cbc5a2412b907a 0xdfc32241e58da6) (w 0xffe36b822687ab 0x59e0b4816705c5 0x22c20b4c5a51839 0x126a218c4e509ee)) (q (w 0x98c03244e79856 0x14161698c1b01a2 0x3312285c3091a79 0x11cc46840e781ce) (w 0x7644998a588a87 0xf44286849a8afb 0x17f621d84f08b0f 0xf1424b473b8c46)))) (q (q (q (w 0x33c30e8b4f092f 0x154657483d97ba 0x194c1a3867680ab 0x1c145da82cd055e) (w 0x7ec66748419356 0x14b42f989e3048e 0x178c6f18876848f 0xc7a47cc33b1712)) (q (w 0x163442a4929867e 0x11841038cc090ab 0x3bc59c8511105a 0x2f9c4a288f50156) (w 0x2ce42728b7a840f 0x25666ac80649267 0x10c24ebc4f71191 0x2292218c62f14fe))) (q (q (w 0x14e46dc88951402 0x10c43e186f714a2 0x27b655186288863 0x2d4c509899b11f1) (w 0x238c44e88ad1176 0x219c5c5889e93eb 0x1bdc33687fd111a 0x27d46ba87c30f92)) (q (w 0x18741c880fd14c2 0x3d428884910106 0x1924279818918d6 0x168421840f581b6) (w 0x2f3c4fa852713de 0x2a4c077800f0c36 0x316c06d8649002a 0x10c207ec49b0792)))))) (q (q (q (q (q (w 0x149454a89f51a96 0x6ec06984910c3a 0x34e5d780db0c92 0x3f430e82530715) (w 0x34c54980ef001e 0x2ebc1e1864900ca 0x126c63183c918b6 0x2aaa007c3c501ea)) (q (w 0x35ac27786290a4a 0x13bc2488a9317aa 0x37942ac80f5001e 0x259c30b82ff0786) (w 0x31aa007c55d126e 0x2ce42728b370312 0xbfc4b38937001e 0xe42007c55d0c2e))) (q (q (w 0x34e64e869304a6 0x1f0c3758a61161d 0x270445940ef9aea 0x2a2444c40f5916e) (w 0x3d4601842901de 0x1f0c3e48a510cda 0x2d2c47c40ef9aea 0x227445d8b530676)) (q (w 0x34c53080ef11c6 0x141c05989e71676 0xf143248b391266 0x199c38940d389e6) (w 0x2d4c19d88f91a0a 0x614471889d1176 0xf240778a61093a 0x3f624e84f3093e)))) (q (q (q (w 0x3f41c5cc9d0661 0x268c1e28d050166 0xf240698511030a 0x127c1e88649093a) (w 0x237c12d884881fb 0x10c61dc88e311b2 0x19b407a85390851 0x352c3e187c914a2)) (q (w 0x3f41c584311002 0x34c28889a3030a 0x12741e483d109e6 0x15641e2800f093e) (w 0x185c17f8de50c92 0x3e2ae893712ce 0x64c19d8b4b13f5 0x21dc44e88ad1176))) (q (q (w 0x149c4c18a6101de 0x35b424e83c909e6 0x279c00a80170156 0x124c66d820b0166) (w 0x19242ac800f091e 0xbfc4b389371bca 0xbfc103855d0c2e 0x19242ae8617126e)) (q (w 0x13dc451400f9bca 0xda43a587c281a7 0x268c70140ef93c2 0x2c2c07688e908ba) (w 0x2b2a07ec301162a 0xda445142079806 0x2d4c6018d5a8863 0xcbc0c18c0c8ab3))))) (q (q (q (q (w 0x329445e4667866a 0x228443588c7115e 0x1d2e4ae87ca8d27 0xf963d380ab07c9) (w 0x2172424c33f1821 0x217645288ad0b56 0xe8247cc5070935 0x217a499c191028a)) (q (w 0x15a2425c84b0026 0x13c22dbc3f70b6e 0x10dc16b8d35091a 0x94c2bb8ad693df) (w 0xd343df85df066a 0x2c2c0be8156869b 0x5ea0abc3071262 0x2aac2fe417b819e))) (q (q (w 0x177e33c89e082fb 0x12422fec4f301dd 0x349a3dfc493086e 0x1ba416240118022) (w 0x27d647e86288dd3 0x55c07683dd0941 0x20b41f3415793ba 0xf4c2a888f5105b)) (q (w 0xd3c64f8c1e9427 0x3ac09c8d789457 0x2052414c8290a46 0xd4414807d00f2) (w 0xb4c06080cb17b6 0xe441984079860e 0x1e203ec13904a6 0x28ac0d382550c92)))) (q (q (q (w 0xb445ed80350196 0xd3c18382d30182 0x188c21d862480f3 0x28ac12a806500f2) (w 0xb4c01a80cb0182 0xd3c1838bdb05a2 0x5740d3879c80f3 0x964105806500ae)) (q (w 0x188c312843b0ff2 0x5743ce40c1869e 0x2b4640481580be 0x205455380651792) (w 0x188c312843b002a 0x13941454829869e 0x20a40608013147b 0x1e72060c34f0c4a))) (q (q (w 0x69c12a881501aa 0x2b6c55b405780ae 0xb440dd82fb00fa 0x82c27782550462) (w 0xd3c51e87f900ae 0x15e060864900f2 0x238c445859711b1 0xf2427983c7115a)) (q (w 0x20c61f83e7093a 0x18440998baf0722 0xcd4515804305f6 0x9642a68505183e) (w 0xd3c031805f0b32 0x304327864900f2 0x1f602b8a630b06 0x23f2118c0d111f9))))))))) (q (q (q (q (q (q (q (q (w 0x2a942cf45059b66 0x304531864f0a0a 0x72a03ec07d00ae 0xd32282c2630352) (w 0x14146cb806100be 0x15c531834f060a 0x15dc19a430580fa 0xb4c06a8d6f1556)) (q (w 0x15c531807d060a 0x3043278079069e 0x2b4562879c80af 0x15c00a834f1302) (w 0x37640e78b3a80fb 0xa2c51e891b0bf6 0x5c00a80c10c92 0xbec16940d580ae))) (q (q (w 0x20c057890c839f 0x367413c8391066a 0x324303800f1346 0x3540608649069e) (w 0x3122182c07d00ae 0x1e74031805f09e2 0x35402b8015069e 0x9642788a62869b)) (q (w 0x147461e450580c6 0x31419a85051af2 0xd3c182834d1ade 0x15c06a801500f2) (w 0x35e402f8504818b 0x259a282c34f066a 0x251c20482d1040a 0x35bc282853505f6)))) (q (q (q (w 0x3141a680ab002a 0xd3c03c805701aa 0xe4456d849c818b 0x35bc0558253018a) (w 0x192403c834f069a 0x15e03e80c100ae 0x15a03ec0830721 0x2a943144057860a)) (q (w 0x238a055c20b00ca 0x373446140c1961a 0x8163d18880818b 0xcec162878b0e7d) (w 0xe1c0084305857a 0x221417f88a6869b 0x18bc13e8632870f 0xc44f5880e84fb))) (q (q (w 0x14340084505805e 0x5fc61a454d8a1e 0x10458a80ed149e 0xb140a58aec82ff) (w 0xe0db80030016 0x2c2a0a5c4e31841 0x155400844e385f2 0x165e286850f07a6)) (q (w 0x17362e785cd0021 0x134210bc795042d 0x16944704127824e 0x17ee26b88a28b9f) (w 0x2f321d6c3ad1aad 0x169443846078b0a 0xf0c1f0478b90ee 0x17041b886308f2b))))) (q (q (q (q (w 0x1e7611d833486e3 0x22b44458d951175 0xaa452e47f991b2 0x31e06381ba902b) (w 0x1532414c3470495 0x143c008491b8bae 0x259e4db86451942 0x28f61c183810021)) (q (w 0x21b24b3c9b712ce 0x2aac3114a47894e 0x297628e88be949f 0xe42534c30915b9) (w 0x29c619a832f0306 0x19b456f8829073d 0x1f2c07787c901be 0x119c4e588a106d2))) (q (q (w 0x211c40b881108d2 0x21ac0c984f70fc6 0x1e4c2d58a5c902f 0x205c3ab895d0c5e) (w 0x13dc32788c309aa 0x22f46f28649118e 0x291a327cde3006a 0x2784212481789ee)) (q (w 0x11cc4e58d1f0cf2 0x378c3248d3b102e 0x291c01a8de50c9e 0x193e32780351bc6) (w 0x224440bcde316ad 0x205a327c0570c9e 0x163c123481780ae 0x27dc49d424797be)))) (q (q (q (w 0xff42c2897f1272 0x112432d86d30e5e 0x2e8425d8b8d014a 0x1f1437f877b1502) (w 0x164431781a10f82 0x26fc2d589c10d5a 0xefc0118a5108e6 0x142c4e44829877a)) (q (w 0x3c463450b88fe 0x135c468450b8a16 0x204041838e94bb 0x2a261bd8bfc94fb) (w 0x2b2a547c50d0939 0x1962549c2b117a6 0x1f2552c6570776 0x2dc42f8407d8102))) (q (q (w 0x273c0ab4ab58b5a 0x273e1808b0b17b2 0x2102565c3cf11d1 0xb2421183bd0c12) (w 0x26ac536852f0fca 0x2fa2211c1bd134e 0x2fa2420c67b164e 0x2c16682af068e)) (q (w 0x423f2c7e50592 0x13c22e3c5c70b92 0xbe416945c98026 0xf41f14ad78196) (w 0x188457f862295db 0x2c9e6ca88c895ff 0x12fa59bc9151101 0x20b424d4b459826)))))) (q (q (q (q (q (w 0x2d2e0658b68905b 0x30c46178a5f0021 0x293e1ab8a4e94bf 0x2d8a39dc73b0c49) (w 0x2bf61b18a2915fa 0xd7c1b0833d1991 0x21943d78b0a867b 0xa641978339140a)) (q (w 0x20e41ad8369111a 0x19b4418889b111e 0x1e444cc860f0f32 0x1e3c3bd8939043a) (w 0x28aa3d7c5851472 0x1cd419a80ad029e 0x19a443d4999869e 0xdbc6964669911a))) (q (q (w 0x229c3e588ca96a7 0x150e2a188c696af 0x2d9645d82ab1139 0x2da6321818b0c81) (w 0x2ee53080bb113d 0x22c2058c0b10375 0x13dc2ef4b7186c6 0x2dca5cdc8b116f7)) (q (w 0x2dce5308b9b0d5a 0x224c44784f715c9 0x11cc4484b7396e6 0xcec3494b9b9126) (w 0x2dd44584693915e 0x2dcc5cd869308e6 0x21fa05dc5590176 0x22fa349c88108e6)))) (q (q (q (w 0x22f25b9c8c908e6 0xd745494bd389ee 0x188c5518afe97ab 0x2f9e1fb8c9a97bb) (w 0x142a4b3c64912cd 0x1d25f6cde50c92 0xbfc24d849f0312 0x6400b89c9079e)) (q (w 0x297652e88c680eb 0x5f654e817d17b9 0x2ff62ea85d70021 0x5f2604c50d18a5) (w 0x20e444c417d94be 0xda46594c11912e 0xd6c3224c138552 0x22745ad88509857))) (q (q (w 0x252a5adc53510f2 0x238c48a853b0c92 0x7646e086f50ee2 0x221c46d82a90e0a) (w 0x4e24a5ca651132 0x2ef419b8353015e 0x358c2f08c7b050a 0xdfc1ea864308c2)) (q (w 0x30c61c18010850b 0x2362004c0090069 0x20c412d83c30a92 0x338409a800f1116) (w 0x1394009889d091e 0xf0c0dd454981aa 0x123c67081350a42 0x3c43c413589ca))))) (q (q (q (q (w 0x33c2619c5a50f5e 0x3c30b887b0bfa 0x4b40ca8c331262 0x36c18985490266) (w 0x33844f381010206 0x2ce406a84e5091e 0x152461985a51062 0x43a2fec31301aa)) (q (w 0xf7e180861707be 0xda429589d11b91 0xf7c1e6858514d6 0x279c0ca81350bfa) (w 0xee4670812d0266 0x354532848f1672 0x207209ac54909ca 0xe4c45443cd89ca))) (q (q (w 0xee429080fd11aa 0xec40dd40fd891e 0x30c007888701fa 0x2264272848f1672) (w 0xf3409a8a6501aa 0x3541e640fd81aa 0xf3607683de826b 0x36fc15489690281)) (q (w 0x22140de83cd114e 0x3340998195001e 0x123c59c8ce10166 0x3f444b88df026a) (w 0x317c27280d50026 0xa2c1ec40d59bce 0x3f653280d50026 0x6ea01dc0d50075)))) (q (q (q (w 0x35401b803b0a3e 0x4d621789ec8077 0x115c26680af0945 0x5c09a841308b2) (w 0x4c06a828b0076 0x3544a28036826b 0xf7e17f8adc879b 0x4d426880af0799)) (q (w 0x1544082403b8076 0x3064057c0d5006e 0xee06a80370076 0xa2c1d78de307b1) (w 0x299406a80370026 0xa2e16a88e2826b 0xf4c23885030e8d 0xdc2a9807511ea))) (q (q (w 0x4d453280d509d2 0x33ba03ac0fd0076 0x1d41aa80af0392 0x1e2a01dc03b1226) (w 0x11ec5be4075894e 0x194c029893b09f2 0x1c6c39086cf0d06 0x336424c8aac815f)) (q (w 0x62c19540d58f72 0x2c5447483d701aa 0x39c4a240d58602 0xaa40de8a2081fb) (w 0x2ce406689f4826b 0x65216ac03b09ca 0x43c0868ceb019a 0xd5c169410d85de))))))) (q (q (q (q (q (q (w 0x18942778aa68657 0x2444105862086af 0x2dda1e6c35706a2 0xa52072c01501ca) (w 0x26ea14ac1b913ca 0x1e1c33a852d003a 0xf6642b87f30cf6 0xf242198aed03fd)) (q (w 0x250464e862112fa 0x2f455388fd0dda 0xefc1ec813f15c2 0x6f42b083cd1186) (w 0x76414a83930772 0x254429e42958552 0x2c6c24987710206 0xa544a584731186))) (q (q (w 0xe4c00483b9119a 0x340c15481d9037a 0x3dc57886151152 0x221c15e80fd11aa) (w 0xf1464e40099bc6 0xa5601b8de705aa 0x23a408683dd0c2d 0x2452086c0ed0602)) (q (w 0x22a463c8dcb14aa 0x34621c9c8e311aa 0x230c1ad81bd165a 0x3b4180810d05de) (w 0x13dc6f188870726 0x238c07e8295119a 0x18ca1ecc0090c92 0x74401e81bd12ea)))) (q (q (q (w 0xbbc17880d706b6 0x3b418080e5021a 0x13dc1ec82a91152 0xaf407e8295119a) (w 0x19244718de3110e 0x192447181b30012 0x266f182bd0012 0x13cc27b800d1199)) (q (w 0x238c45482b10726 0x1e432488b7139e 0x2444c89df13ba 0x2607e8de3110e) (w 0x12ec0a183a71215 0xaa4590400d897e 0x35e0678d3280f3 0x39617881ad16ed))) (q (q (w 0x139406482551455 0x2bf20d9c15d0416 0x2324441886f0532 0x4214ac8d51166) (w 0x21ca1c9c54d1bf6 0x203469843d98012 0x104475442f8c5e 0x5600a813888af)) (q (w 0x6ea00bc0170271 0x2b40dd4097812e 0x30e06181ba815b 0x6ea078c0f10375) (w 0x4a40dd412f825e 0x32606481ba8253 0x81a09cc12f15c5 0x18ac6e541bb85b6))))) (q (q (q (q (w 0x10a621488b2840f 0xa122a4c2ab161d 0x14412342858026 0x3600f800c80a3) (w 0x35aa123c6490c85 0x19922fec51f0a42 0x52411f868310aa 0x2a920a4c29913fa)) (q (w 0x1d1e296852b036e 0xb223c3c6091659 0x5fa3dcc2af016e 0xdac318417f85fa) (w 0x102401d47f38b66 0x21ce0218a12903b 0x9c434148eb9312 0x1e1c5da4271889e))) (q (q (w 0x2f43f24787836e 0x20943dc852f1082 0x2f7c6f1887d188e 0x204c26289d30dd6) (w 0x22cc45b87df1086 0x10ba420c8af01ee 0x4d443e490b89ee 0x2f7444f8583158e)) (q (w 0x11cc15e864915e2 0x1f0a489c8af1162 0x244c45d890b1082 0x341a420c0371162) (w 0x244e457864913be 0x223c53288411a11 0xbec44f49139226 0x161443e8d010aea)))) (q (q (q (w 0x223a498c8b50b46 0x227c53289cf1082 0x155c45b48419226 0x21f44478dad13ba) (w 0x210427b8de30bbe 0x22bc45884731166 0x342401b89131176 0x11543f48d669083)) (q (w 0x3cc2c28511116a 0x127c2bc8df50086 0x22dc2d5800f0936 0x23a42bc49139176) (w 0x3d41e489131bc6 0x1f0c3e28a511502 0x22dc2d588411216 0x242e45d88b3095a))) (q (q (w 0x2104459800f0af1 0xf2449f80f48af3 0x103c2978d670ec6 0x20746b483b91a56) (w 0x13942bc800f091e 0x16ac48588b10076 0x22ec42088b3116e 0x15460040f594ca)) (q (w 0x3dc185805586ae 0x297c45b86151262 0x22cc07a86151262 0x3d43248841116e) (w 0x207632480f48af3 0x1b1c1ab89ab153d 0x227c4478d2b0546 0x185457889df1262)))))) (q (q (q (q (q (w 0x21042bc8869103a 0x3d453b88b71166 0x3d4007884081eb 0xa8e28e803a81eb) (w 0x119c2d88a831389 0x3d40fc88728af3 0x210653288b6903b 0x1e92485c5250191)) (q (w 0x1e9407a491385f6 0x3d42f38a129263 0x21064988c171082 0x2a0433681d50291) (w 0x13dc3e287c914ae 0xd1416a88b10f96 0x204c6958c130672 0x223c53087df1086))) (q (q (w 0x299445b82991082 0xda407a8a6910fa 0x156414c8579113e 0x299432488b71176) (w 0x3d45458a6910fa 0x20720eac0f501aa 0x75643e81d514ca 0x75216ac30b0f49)) (q (w 0x29a408241d5801e 0x2ea2bcc1d501ea 0x22ec60b851d0076 0x2a2c1e98649105a) (w 0xb6c53281d501ea 0x154430b857910d2 0x35468340bb81ea 0x22bc07a80bb113e)))) (q (q (q (w 0x344445c40bb83aa 0x140443040f58176 0x140604f8b2a83ab 0x5a2bcc1c705ad) (w 0x523efcd8d0302 0x127a0c0c7df0302 0xacc38247df81ce 0x210602e80ba903b)) (q (w 0x2ea2430c51f01e1 0x1bd2498c3cf0786 0x30241c9493b80f2 0x2f6a2f2c64d0bca) (w 0x9ec29c494185f2 0xf3c3ca427b8a7a 0x5ee181817a8f2b 0x252e2a68c5b19bd))) (q (q (w 0x8640f182bb18ad 0x86614f807f0082 0x25a643c8cf30ae9 0x2232104c5af0411) (w 0xf624bac89516b6 0x18ac4ba49bb894e 0x2716490891492eb 0x190432183810a99)) (q (w 0x27961de852e93a3 0x23624f6c0ed01c9 0x2886471825b0aa2 0x32ca12dc25b11b1) (w 0x28ae0de82990676 0x1d0c3248a150a99 0x42a50aca210b42 0x229a535c1550186))))) (q (q (q (q (w 0x31445f4a839702 0x2a962d18da2953f 0x233445484731ba9 0xce461d8aa5110e) (w 0x27da54fca9f0e76 0x1e8418f8225160a 0x37c34547a18562 0x1e8442488ef0236)) (q (w 0x1c3c23486e50dfe 0xa64656875b0e22 0x229444185a70326 0x213c40f88c910de) (w 0x1a2e46a88d30fd6 0x2214438845b114d 0x27bc1f1445b8b46 0x1be448f853d0792))) (q (q (w 0x221c45485dd03b2 0x1354131868b08b6 0x10d462586250156 0x293c54f8caf0b06) (w 0x157402186150616 0x28541ad84f30076 0x19244e880bb0a1a 0x91c3a1854d04d2)) (q (w 0x2ae2a88a210b42 0x368c5528b991105 0x2b1c4ef84510676 0x2ec50a80ab0012) (w 0x28842d0864913a2 0x15446a540ab8aa2 0x131449640ab8156 0x19b41a28148886b)))) (q (q (q (w 0x1f143e48c131502 0x208c5ab88a71b7e 0x6f414c88530fde 0x1e4c315807488b7) (w 0x2d6203acd4b01fa 0xc04183888508b6 0x16cc2d2861714d2 0x18ac6a580ab0b62)) (q (w 0x3c442445b8076 0x36fc3e4866d195a 0x116c439450d96ae 0x1e2c28689cb1a96) (w 0x18ac01d807508b6 0x148406440758b4a 0x2de4514445b8a3e 0x1e4c00788728a1b))) (q (q (w 0xf640048d4b094e 0x37c4471407580ea 0x37c22d8c0750156 0x1d42d8825b0156) (w 0x21ca12dc0fd0157 0x1d4055825b17da 0x2ae06482d280eb 0x16212dc1510161)) (q (w 0x14b427981b102ae 0x1e443c684c515d2 0x217c3fd882f1472 0x150c46888e30b0a) (w 0x2ec17d888b14ba 0x34ea02cc89d00ae 0x20c444e4157875e 0x142c44581570b63)))))))) (q (q (q (q (q (q (q (w 0x55e46f88e300ea 0x236406080570af5 0x3045e180588183 0x1614445854300ea) (w 0x55c28588df11c6 0x222a02cc03b08fe 0x305c50940c18b62 0x3c47186170182)) (q (w 0x231c2a888df00ea 0x55e03c87708183 0x28622bdc29911c5 0x1e4419c84c511fe) (w 0x64c2c285f31bee 0x237c03a8057161a 0x222c2bd85b111c6 0x238c46f8877001e))) (q (q (w 0x30646380c100ea 0x22742bdc83d13bd 0x1d447185851786 0x3c44545b191be) (w 0x16446380c10b62 0xdf41bd801080b3 0x304443c40c1865e 0x16ce0c180148b63)) (q (w 0x162345ca491159 0x2f6a3c5ca650812 0xdc0a580cf13b6 0x2f5405d414b860e) (w 0x52c41e80570a86 0x32b4471414b93be 0x156437b871314ca 0x52c43b80570ff2)))) (q (q (q (w 0x222c3c588ad03b2 0x2994475414b91b2 0x52e0a5878b875e 0x1e4e532851d00b1) (w 0x7f43b885eb14b1 0x76459681350d8a 0x6f4456868b0552 0x22744f6813591b2)) (q (w 0x150c4638d3b1116 0x238c09a8d3b0602 0x231c01b854314ca 0x222c0a5889d0f26) (w 0x14940638490826b 0x32522a1c52313ea 0xce464e82cd078a 0x29ac43b45438a86))) (q (q (w 0xdf42928d8d195a 0x8d456c833506b6 0x148c2a1820b0c3a 0xf405d88ad079a) (w 0x2fbc10187a303b2 0x6f436686f10cda 0x4d402c88e30532 0x52c44e879311b2)) (q (w 0x2b424945439116 0x8d429183350a4a 0x1b160a5805c8d17 0x123c10583510d15) (w 0xee436280bb0d17 0x1642a1876d0a5e 0x222c0a5889d037a 0x42a02cca65026a))))) (q (q (q (q (w 0x13dc466413587b6 0x17041b587728297 0x1394314454383ae 0x1b1606184928b83) (w 0x56c093840f0161 0x19d45e0412782be 0x254c31047738cf6 0x12245d580248f27)) (q (w 0x16a4113402589c2 0xe9c60e84898ada 0x19fc33d86d70cb6 0x9424788c68f43) (w 0x183c49387ab1356 0xd3c21c889d145a 0x237c2c18339193a 0x13543c986210c4a))) (q (q (w 0x2394471885f105e 0x15ac2258070804b 0xde410e870b0ada 0xa4c089816f066e) (w 0xe6c1d0868906b6 0x5be2c283130322 0x16a432f83ff0ad9 0x1e843b383bb0836)) (q (w 0xabc16182bf02de 0x6fc2c283130552 0x106c244416f836e 0x2b8401f42bf8ece) (w 0x1b5c39082bf0f42 0x6dc0df865f000e 0x1dec4d58585145a 0xea43d88a810f56)))) (q (q (q (w 0x249c30787a90f36 0xde62728624857f 0xb1c46888c70672 0xafc04f847b08ee) (w 0x217c3fd882f0f36 0x1eac4d587a90626 0xde446342bf8c1e 0xafa1bcc339094a)) (q (w 0x1dec540866d02de 0x1eac3d887b30f6a 0x20bc3078927145a 0x5be2c2885f0ff6) (w 0xde4181866d0bc5 0xd6c3078d6f0f6a 0x266460f8335014e 0x98c63282591836))) (q (q (w 0x188c312843b00ca 0x5bc44e834f149e 0x94472856111c6 0xf3468940258ca2) (w 0x96328802511be 0x238c4938a751249 0x2cd446388bb0676 0x9444e88e516ca)) (q (w 0xaec04240a791be 0x148c27780410a4a 0x2394254849110ee 0x26ac19d82c70166) (w 0x29c472860f0f56 0x34fc5b28b35118e 0x9601288bb113a 0xf04224844d0975)))))) (q (q (q (q (q (w 0x12a44738876810b 0x231c4728d0d0772 0x2cd446380550caa 0x96012865111ca) (w 0x12fa053c3a707f9 0xf0c078416f8c12 0xf0c4ec8492857f 0x2f643a48b0a86f3)) (q (w 0xea61d48704874f 0xeee41587f711e1 0x1621fec4a910d9 0x32424840598a16) (w 0x183c4c683b687ff 0x10e650c883e8837 0x112e42d86cb1691 0x2d4221cc35d0871))) (q (q (w 0x106a226c60f12ae 0x3fa244c2d70672 0x183c06d87b30d42 0x21c0448833128a) (w 0x3fc067878481ff 0xeda07fc4890166 0x16142fa44898672 0x1d4045808d0a17)) (q (w 0x11403383e90bce 0x11c035804900d2 0x1b5424484388bc7 0x210c2f187990cda) (w 0x1474532805710ae 0x1e4207fc0ff10b6 0x19c1f485e3172e 0x1ac0248069008a)))) (q (q (q (w 0x147407f883b008e 0x20ec2258a6510ae 0x1d428540ff81fe 0x274c3c88a6510ae) (w 0xfa4045808d16a2 0x124034804500ce 0x3fc0d8804700d6 0x6c422643e98a3a)) (q (w 0x3fe1f4885b01fe 0x2eca1f4c1d9107d 0x74441f80910d92 0x274c0fc89bf14b2) (w 0x1e344ae879114a2 0x299442b85ab171a 0x11402480ff1646 0x19c034804700d6))) (q (q (w 0x20fc4d780908873 0x1e444e98a5114b2 0x299442b81f9171a 0x11402480ff1646) (w 0x19c034804700d6 0x24621c885f0c92 0x20ec19c82ab1aa9 0xf3402a83571086)) (q (w 0x299403a86490116 0x2442d0824706b6 0x8f2226c43910be 0x18c4978581064e) (w 0x1d6c2c1862315fe 0x13cc226884709ae 0x168403a82470e86 0x22c044808d0122))))) (q (q (q (q (w 0x4c4258a6510ae 0x24621c885f0c92 0xbe45d644398896 0x216c20d833905a2) (w 0x20ec5a881b10122 0x244365885a8837 0x80420d83e88123 0x22c04384390122)) (q (w 0x11402480ff1646 0x19c034804700d6 0x11e4ad8b8c808b 0x20ca024c1c10a5d) (w 0x11441b84a902fe 0x1a6094806480cf 0x1ae307898d0da9 0x8d43c2820b0c51))) (q (q (w 0x160c19c8853065e 0x17dc2fc83b70b46 0x1ed44218a810cda 0x183c1ad835d0f62) (w 0x20fc045808d00d6 0x23642b808780ce 0x19c41f836900d5 0xa3418182168123)) (q (w 0x252c10c829f0ba6 0x12a441980411262 0xe7c1ad84a5108e 0x22c04487b50cda) (w 0x11441b808d0ab6 0x236307809110be 0x215c2e68c511289 0x148428f85a1008e)))) (q (q (q (w 0x20dc046884f1982 0xda41cf408d808a 0x19c41f808b0112 0x3fe2d18bcc8123) (w 0x80604689970c8d 0x224100835b073d 0x11441b81e90116 0x24442f4089811a)) (q (w 0x1684043884f0112 0x183c3da866d008e 0x20fc54d8842808f 0x21e04681d100ce) (w 0x2b240338cdd03ed 0x19e04683b70672 0xd6c03385cb0111 0x1ed4336885f00d6))) (q (q (w 0x240c0238857010e 0x242023c60f0f52 0x183c02387b50cda 0x1144e48836808f) (w 0x137a033c04710b6 0x19c1848833001e 0x11c42d8045106e 0x233453288ce808b)) (q (w 0x2040608a70808f 0x1014032406780fe 0x8ec11a812f024a 0x2afc291812e80d7) (w 0x22f2043c3830662 0x7fc4034089948e 0x1f1453f88128117 0x16ac4df891f00ae))))))) (q (q (q (w 0x236324882f0062 0x202c0468a65104d 0x201c4e5880e811b 0x1b3454c81ff151a) (w 0x299441389bf0eee 0xb4324882f011a 0xcc4c7408d8062 0x234019c82b0062)) (q (w 0x2462548802811b 0xda441385e5105d 0xb9c15880bb1482 0xc4016802f05ca) (w 0x4960198a990d9a 0x201c09289af101d 0x202c2c88777011a 0x23440586190066))) (w 0x1258066 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51176981748308873930472464008756723716),(3,15089733908562725355524),(4,136905305038960),(5,169328347734036),(6,31606021167544139204145519899826778643484100395014),(7,16711852201),(8,13825851550),(9,2089179),(10,981874339568910491),(11,981891931754954907),(13,129758010237125),(14,17716936713),(18,139654621692030),(19,229253879095315),(20,175925887361063),(21,855784546662342809),(25,16643842055),(26,136903896236219),(27,136904634491092),(28,14094366441082954178654),(29,16712024283),(31,1459212463857246274),(33,11275534473),(34,17),(35,119854821408858),(36,107605171150514407843627042),(40,7464808181607998797261232524099588),(41,15089778950057228369924),(42,140753260683445),(43,16711639221),(44,17047691390),(45,175926021562405),(46,139650057699387),(50,13691617436),(51,1144017671995867295),(52,7527145383217088184475),(53,8670884048183659585691),(56,14942214005766452543494),(57,120958829895789),(58,136905305702511),(59,911220592425490498433657045040),(60,1878118146293276713),(61,1612350795918270511),(62,139651869827254),(66,104584111088182681240395842),(67,1148547110213738655),(68,119860995752026),(69,10921229125513061138439),(70,17247821831),(71,1153061708514123951),(72,10201538567),(73,1657386792527847503),(74,210015244574767),(75,13020446739),(83,12175328513094859710533),(84,126033542186047456325828627),(85,7859186777094421389474),(86,106663500800149),(87,258937625823242484991772593896565196514078413247528964),(88,873787398487720084),(90,1387141674135920659),(92,1387141124380139545),(93,16711630906),(95,10182981046451145187346),(96,927844889882189994),(97,959373384130699413),(98,8855491114249071943764),(99,959373384130732181),(100,959373385405841557),(105,981884782848499766),(106,136904701304985),(107,959367338091905177),(108,954862087519273109),(113,1252017190694215698),(114,1035929081647267990),(115,15503401111),(116,1657386792662163501),(119,572008833413980182),(120,106664910143639),(122,14228602938),(125,1914091971288031279),(126,1892505),(127,4464621031976413749328),(130,1121523866067959976),(132,1148549312122642591),(134,136903493345433),(136,129758010237141),(146,6912638983),(147,581898014126351560573459841174),(148,873801142919995547),(149,66527836299334),(151,873801142920011931),(152,9371999958215322099796),(154,7342691438434192638100),(155,9408681746941068206234),(156,8633950029289935356063),(158,981896879892824219),(160,1873567268135690290),(164,4103772696736221081208016115429644737060061188),(165,1080983765860089951),(166,126033911165968225795260436),(168,873797844385079445),(170,14295507102),(171,1616909367905787945),(172,279255616047153193),(176,9408663732542290206870),(179,1396146124410331167),(180,1630372891680661578),(181,55315034657844536758034526),(183,12765570287955624747034),(187,130869688240410236721250326),(189,7859128219852025831560),(190,633902377990534190018306957492),(191,12282306713),(192,119857237680279),(202,10805821596),(203,70730351788226114873680031),(209,15975105570906134839331),(213,616563659809352239834249511062),(217,8154420250116736983189),(218,71335294173754012357468323),(220,1387137825644060713),(221,1396255526421454886),(224,10773132750418941878306),(229,94569275629730),(230,98967322140834),(231,1121499673590669460),(234,210015244476447),(235,1612358492499599401),(237,1612350795918204963),(240,10846928735012546469922),(242,65804128296009008342655520523503894567),(243,855784546259771542),(246,1148550411634393254),(247,8523395661787611512982),(248,127006345191599),(249,1035923583082487970),(250,93699573259375107755196438),(255,1333094629511577608),(258,11364176226488867577909),(259,14094393462680718401630),(260,118478899786350502980222982),(261,14832804012),(262,13209309970786117189679),(263,1053937981793280162),(266,1040432681140420756),(276,1342130966160039973),(279,71939757092565227463319718),(280,1067482318598742165),(281,8892389092256921264297),(283,9408767322481753350302),(286,71939794188730202729169068),(287,6490650872100448491264702219862020),(291,140204444598462),(292,11216124833512066236456),(293,2292105426830165765949484571869188),(294,63473212942080005790860637184259653638),(296,74961259975859206752632996),(297,103366643802266),(301,7158151941202637955222),(310,69519433242817182168825909),(311,96725281694003295951323168),(312,117572131562575955409108998),(316,11476992165),(317,196819494158383),(318,210015244501039),(322,77380661375806427918459063),(325,76775644937549720843386992),(328,4300331404681091761832755601326164),(330,594280740135228551166358970470),(333,11216124826914795126824),(337,16711999707),(338,131953275027624),(339,131955422773452),(349,106663500783767),(351,959375034807500951),(357,11363577187812560371741),(362,9187518980288918388888),(364,6936804533563641110676),(366,124834799207883084621340695),(374,1148544913472184495),(377,572015983460925502),(386,93095110286502003544072242),(390,9150544428997608276117),(396,856682920336854876228518633523),(401,14295400541),(405,101167217746068),(414,34155143060413530721271812),(416,828749203123650696),(422,1148531167496429742),(427,140753260683452),(440,1720444883556589615),(441,210015244214303),(442,14094708658021262049327),(443,14094708658021262049311),(444,959373935094497432),(451,9187532492732100952104),(452,113812272791734),(453,112162938249370),(454,12819095702),(457,1153061706165346478),(467,69520023853918551547330713),(468,229252805451826),(470,16644735128),(471,136904701288601),(473,96721887799389088274432059),(477,5030334710891531416292169246457872),(480,179225630400578),(483,594281949503752009164375441478),(486,140753260683451),(490,1153061707239088311),(492,136905304703000),(495,136904701305001),(498,64079857656638373778096279),(499,1080991467743789192),(503,279798931323641768027426439172),(510,119856968966234),(511,990909029030469794),(513,17114652855),(516,9187537021075908370600),(517,932356736383549611),(526,896368328881499156793367478314),(528,23891517517),(529,1032467684393213490529956839428),(530,100065759371318),(531,175925820301343),(532,96722551909213838700118118),(535,14094393462680986837086),(536,981884782848458815),(538,28254445604),(546,1387141674270367764),(547,210015244394575),(552,8855491124149307170868),(553,1080991467609555080),(555,824251651280019606),(557,127007888679061),(559,16040837327),(565,1513271052884099148),(568,121510263562434),(574,14351972259497553444882),(577,11363577201007169806386),(578,11807303349947760787501),(587,120960574922900),(610,3449189),(612,9445818463006825767088),(615,70729982677683359057821780),(625,104465887043737),(627,140754602934423),(640,10182981076688318988309),(642,170436516552711),(644,11364230279586041364582),(646,572007184414973977),(671,3449173),(672,13208440772759499882534),(673,69825900961833),(674,131407277777118),(675,128653061988458),(676,169328750534676),(677,1053964373293850778),(678,17114587310),(682,1071983718196175017),(684,139650460467263),(696,1765472632016846924),(697,581655),(698,4169459615997909983273),(700,846776247359135892),(701,136903493329049),(702,4058747597217511841828),(707,2089167),(712,24025817095),(714,1058449279075852442),(715,1148548762367156393),(718,122058811130009),(728,72544183063844546979282996),(729,981889733067243675),(730,1144046262788341919),(731,13355929156956256428111),(732,1612347497383321638),(736,129757070663868),(737,140203907580091),(739,132507192090782),(740,1148539415243096220),(743,9150665994297548857451),(750,93700606493219322716291184),(751,572008835225935925),(765,981884780566716470),(766,15503384725),(768,1612350796187099206),(769,14094393464879741657182),(770,69827109437495),(771,544997684701651024),(773,28991701042),(783,8892398118148075069593),(787,1486237360290619461),(797,1053964920901877919),(799,4685968442362444611616),(807,1121517817478733993),(809,14351864145614343290884),(811,14499438098204019703812),(812,14499483139698522718212),(813,14647012050793696116740),(814,14794586003383372529668),(815,14942159955973048942596),(816,14794631044877875544068),(817,15089787958356128956422),(818,1657386792527724585),(819,9372022453122037629098),(820,93094003535909572659560498),(821,3514709),(822,3547457),(823,3514721),(826,3252489),(827,14315015698961427202052),(828,210561980096565),(829,14610163604140780027908),(830,14794640053176776130566),(831,14942204997467551956996),(832,1148521271623278765),(833,14351918195407746891782),(834,4169446102448839639090),(835,14610172612439680614406),(836,129660688624812113319378964),(837,129206912057531),(838,175928236294192),(839,126941195970631135958483012),(840,15052948534298516406290),(841,981901278274281512),(842,2285845),(843,14647093112288856678418),(846,3252503),(849,14351972229807048187922),(850,3219739),(851,1252017190694215701),(853,28454830130),(854,28253503538),(855,28723265586),(856,3514715),(857,3547451),(859,3219749),(860,11031387167450875600930),(862,3186983),(863,215509514117186),(864,3252519),(865,881445952104505549421138804742),(866,959374485789884569),(870,3547433),(871,3186987),(872,3219755),(876,3383643),(880,3285297),(882,3416379),(884,11364347330836631535652),(885,3449141),(888,3547445),(889,544969643463589910),(891,3449143),(893,572017632728367166),(894,3383611),(895,3416411),(898,27985068082),(899,188185324230183448801647394820),(902,140753663516892),(907,4685954936511364825120),(908,3219787),(910,3219781),(911,3318085),(913,3187015),(915,65139311478968345111514132867220373510),(917,3187019),(918,3252569),(920,131955623403632),(922,102816485245076),(923,104465886789671),(925,1153041365602893980),(927,954862088324022309),(928,14094366441083222614110),(929,140204444598494),(930,2924885),(931,65305546098163960627262069445190795268),(933,227057674706999),(934,71938096822548198619160739),(936,14094393464882962882654),(938,3568263526443546791098777973054083506133753874),(942,4685981953161125339177),(943,1148548761762652311),(944,2892097),(946,1603343596931948585),(948,427446162526816703371777089616536173412356),(951,107761266991175),(953,49183727944507285604387489000898822148),(954,132507057496213),(956,3383659),(957,3416427),(959,3481963),(961,1058458075168858268),(963,229253879078947),(964,140203907596478),(965,16711999669),(969,140753260740795),(970,127557644714179),(973,27716632626),(974,1058449279075770522),(975,3800299527601094262825),(977,169328750534697),(978,16711999672),(979,828761848514101396),(982,140754602672239),(983,54406347864620273301405737),(987,544968544220520468),(988,1387155418031357971),(989,14295793821),(990,4685954936513512489010),(991,14295867540),(997,210015244476471),(998,1720444883825385534),(999,15772401847),(1000,544968543952085028),(1002,231452902449202),(1004,140200014823583),(1006,130869688371029469389119510),(1007,15503769753),(1008,103366442524835),(1010,6247192628587318910587235498770436),(1012,959381083128357000),(1014,127558852575368),(1016,140203907727550),(1017,210015244656687),(1018,1720444882952609847),(1020,93701123002053386583736446),(1022,1396185707164614678),(1023,17613853160288775911932482322849480708),(1024,1720477324451766366),(1026,1720477324451766382),(1028,13355951675504417628234),(1030,210015244501051),(1032,1585318752055590937),(1034,11363577185613537116185),(1035,1121499122894544948),(1036,120960977551519),(1038,229253677768739),(1040,14647124667723489001476),(1042,13134590733973505613865),(1044,8539208914063286591853024137355333),(1046,131956966211720),(1048,508967238213476393),(1050,4685981958111276711986),(1052,572019282264178729),(1056,1144051207033487528),(1058,4685968447310246895657),(1060,14499483149046451929092),(1062,981897980142665818),(1064,572017632728244265),(1066,14315182367881767813124),(1068,94569275646117),(1070,115461787755114508074049590),(1072,127005875257495),(1081,1121528264114110616),(1139,117111143178393),(1140,13289054361),(1141,1121528264114217112),(1142,8120844338),(1143,14462598659850004201478),(1145,2089281327771555914135819929124868),(1146,1892574),(1147,1720444884026351671),(1148,14698463391),(1149,15503966415),(1150,15906726044),(1152,1387141674270367780),(1153,3383607),(1154,3088695),(1155,4464575970687882510377),(1156,995399983804268701),(1157,1058463023441027221),(1158,1144034165945254038),(1159,1612350796187099174),(1160,130307900022971),(1161,136904701305013),(1162,11437445230550093021225),(1163,3481957),(1164,8121057348),(1165,140203773485279),(1166,140203705983135),(1167,3481959),(1168,2941239),(1169,4058747601066272374822),(1170,544968543817842708),(1171,66528037658692),(1172,11584834533905444085786),(1173,140203907596495),(1174,23892369444),(1177,175925081907227),(1178,25636626463),(1179,136904768299161),(1180,1630365194897940522),(1181,1400736585792004137),(1182,14130485216627453763609),(1183,3383655),(1184,959370087005331609),(1185,435579043755315770397467999636953747382290),(1186,1892502),(1187,1121496924677259414),(1188,116554340130821),(1189,17114185881),(1190,1818647),(1191,27984953380),(1192,1228871),(1194,169337273360389),(1196,7527118359970660556956),(1198,3383679),(1199,14499523693536048365572),(1200,572023680713678910),(1201,2924853),(1202,37387355201577),(1203,140204444541115),(1204,4868357715222646957350310314958900),(1205,544964695325704212),(1206,210015244476478),(1207,4058747612061388652585),(1208,170978017976361),(1209,140754199961605),(1210,72544035498905756379373620),(1211,1153061708514517182),(1212,129207314800794),(1213,20737310770),(1214,3481897),(1215,4685981960860928294960),(1216,104466155479194),(1217,129205167038618),(1218,210015244378174),(1219,1144036913717887150),(1220,16711590057),(1221,3448953),(1224,1657386792662163497),(1225,3137657),(1226,4685968450062046019646),(1228,981887535252062372),(1229,2629943),(1230,14765695181),(1231,72544183207966334876762196),(1232,495455339551440964),(1233,1564831),(1234,16175177884),(1235,3416421),(1236,69827109437534),(1237,3416373),(1238,2629941),(1239,140754199961781),(1240,14967070894),(1241,113262516822174),(1242,4685968442364458041376),(1243,140754603008207),(1244,1695894),(1245,136905304703061),(1246,1148521271623344282),(1247,1612358493171146790),(1248,1612358493171146822),(1249,2916357),(1250,13245226149773629079593),(1251,25703252004),(1252,16711614633),(1253,16711606441),(1254,1333157301674344456),(1255,9372067488018531262617),(1256,140754603065531),(1257,3449129),(1258,210015244574799),(1259,1035947769586303071),(1260,878300893853974677),(1262,136904768397465),(1263,140754199945369),(1264,210015244501047),(1265,195720317820963),(1266,195718774546468),(1267,98966449619093),(1268,109416273132223097295503434),(1269,1396146124611698710),(1270,1035929081647267993),(1271,8154442773612901867684),(1272,1153041365200363714),(1273,140753663336636),(1274,129207381754012),(1275,470968576149796767899684002923542193684484),(1276,169328750534692),(1277,1441184320042999840),(1278,175925551824927),(1279,1747458233507364940),(1280,1396149973036736534),(1281,175924880646176),(1282,175925887369241),(1283,195720653922372),(1284,572019282264277054),(1285,101167217803325),(1286,195720318197837),(1287,195720251088973),(1288,14765695171),(1289,136905305677960),(1291,1612358492768493606),(1292,1121499673590669476),(1293,128656686538949),(1294,170428262178838),(1295,1612358492768493638),(1297,8228243272802927886523),(1298,140203907711196),(1299,140203907711164),(1300,210015244476475),(1301,4169243416274405834793),(1302,8121057316),(1303,15838453821),(1304,1818695),(1305,122060489269450),(1306,1720444884228071518),(1307,7822248249101296885912),(1308,1657386792662171689),(1309,59377587757097),(1310,140201558532283),(1311,136354072313941),(1313,1387141674136051732),(1314,127557309063304),(1315,119856968712277),(1317,1414164371814653978),(1318,1612349146650828835),(1320,3449191),(1321,1616862092395864126),(1322,3137847),(1323,572008833413955622),(1324,1612349146650828841),(1325,959370086870974617),(1327,140754603040951),(1328,102266796671027),(1329,129757137559733),(1330,2040049),(1331,129757137698997),(1333,64382457960849614180630664),(1334,195720317935657),(1335,93700901641122298884218921),(1336,9371792768990950310058),(1337,1076489516310028442),(1339,17114800369),(1340,140204444131481),(1341,1004406083547381919),(1342,139651869827258),(1343,210015244632123),(1344,3481969),(1345,70728875873038936484306998),(1346,140203907670238),(1347,1153061708514156719),(1348,1058448729051619482),(1349,17181909223),(1350,1396185707164639270),(1351,17114456214),(1352,3023169),(1353,369329258264715302),(1354,846779545894019226),(1355,1148520721598955670),(1356,3547447),(1357,170428262178854),(1358,9445813958307485270196),(1360,4685981960860928131134),(1361,112712626946228),(1363,140753260478620),(1364,4685896366076239192089),(1365,131957302050973),(1367,11585127268431583174682),(1368,8633932013241286017178),(1369,74772227088453),(1370,13578415989046484197455),(1371,1818819),(1372,1622111),(1373,767586904288383888701740711998),(1374,7527113854721228750996),(1376,1720444883825385566),(1377,1720444883825385563),(1378,855786745685713044),(1379,140754199847065),(1381,13087727769),(1382,1053958868621434964),(1383,1058450378654703791),(1384,1396146124410462255),(1385,8892393614000101343428),(1386,169328347856941),(1387,846777347407585433),(1388,129205368479917),(1389,122608164495519),(1391,175926021685273),(1392,1387155418031472669),(1394,572008835225968695),(1395,421968579602586680676597562990033339809798),(1397,4169428064409286533161),(1399,15121510078609214046209153087049875460),(1400,140754199961753),(1401,3434429106416349445111423792840035259767635972),(1402,1396185707433091094),(1403,139652204839033),(1404,1441214007326769193),(1405,1035949972367810662),(1407,1153051261610393804),(1408,38365611197765780921311502653806152128594427559940),(1409,1657386792661942313),(1410,15121652085187000624538223610226065412),(1411,13208440772759499759657),(1412,1441214007192395801),(1416,2089281327771039405301756061679620),(1417,229254281846834),(1418,14899667097),(1419,11585406543835483824178),(1420,14351949740946371952644),(1421,1878118146159034404),(1422,1441221703773937689),(1423,959333244640575524),(1424,1878118146159034409),(1426,571989591826178073),(1427,93700237504241868183363625),(1428,15503646873),(1431,14499559723433250127876),(1432,119860995498074),(1433,14130485216627722174506),(1435,767588717012674696737691459634),(1436,14698586260),(1437,128657827389637),(1438,140203907522741),(1439,1720444884228071486),(1440,544968544220520489),(1441,14499519159699180265490),(1442,14130629349410131820570),(1443,202317723713613),(1445,8154289642427397644424),(1446,116560447348790),(1447,13691756725),(1449,115457101728133599696740407),(1450,1612349146650714147),(1454,116560313131060),(1455,12282175583),(1456,9150639029325103300719),(1457,175926021586969),(1458,1144016572014116915),(1459,8855473099851636269140),(1460,140754603065503),(1461,810737553594581141),(1462,98966248038452),(1463,954852741670437013),(1464,981886981871714367),(1465,1035947775290556499),(1466,382840057146810393),(1467,8486331036854419472534),(1469,572007185958494261),(1470,12765570287405265018909),(1471,14764843069),(1473,1892375),(1474,1896085269695488070),(1475,1144036915529965726),(1476,1441185969578876953),(1477,1441221703706779673),(1479,15839232093),(1480,792351145424765184929977245737),(1481,594280738954618922648581144628),(1482,572019282264440900),(1484,508965585724809257),(1485,981901279079587892),(1486,1062180362358285082164988190740),(1487,810733705035440277),(1488,12765570287955625025562),(1489,195727835439212),(1490,1720444883556851791),(1491,175926021685277),(1495,100065961246871),(1496,179225630400581),(1497,1121500773102297254),(1498,229253677752355),(1499,231452701007907),(1500,59379131383858),(1501,178126521458757),(1502,1148521271623344298),(1503,28253716516),(1505,508967238280585257),(1506,508967238280708137),(1507,572019282264227881),(1508,8744810636617775857818),(1509,1342104577746755623),(1511,104466155413658),(1512,995398884292640925),(1513,981901275522916436),(1514,45083936612390),(1515,1396149973036736550),(1516,100617462005913),(1518,9445795935112345895092),(1519,195720653479981),(1520,855787295844196525),(1521,17114800312),(1522,23891640325),(1523,17780270328602092265278209970992627716),(1524,1724175665335251888982071854546948),(1525,1391674411291320345),(1526,16711491710),(1527,1333127614860410916),(1528,132507124949145),(1529,14314907612571175788578),(1530,210474893807931214330339803142),(1531,66527701671977),(1532,28253388836),(1533,1396185707164614694),(1534,140203773485214),(1535,210015244656719),(1536,140753260740789),(1537,139650191056955),(1538,1053963273782337690),(1539,117572721930475793989894150),(1540,140754603090127),(1541,13208724541320620466246),(1542,1144045709810909342),(1543,17114652846),(1546,14130629349410131845146),(1550,1630365194897940554),(1551,104466155479210),(1552,120960574726297),(1553,631421964218832994419017760942),(1554,195720250826797),(1555,14899667103),(1556,131405465313438),(1557,140754602934335),(1558,11584929111147557642266),(1559,1153061708111470767),(1560,1148531167496462510),(1563,855784546662473897),(1564,14899470489),(1568,93700385132288238238384187),(1570,860289795624386711),(1572,990904080355664020),(1573,15906545853),(1574,4685968442363786805298),(1576,106663500832919),(1578,1657386792662171727),(1581,1818831),(1587,4685968447312394436646),(1588,306267317199994888),(1590,999899183438823573),(1591,111227816989079286699622452),(1594,846776247359185044),(1595,279806791444515198704260890646),(1598,1148554259388022904),(1601,104465886945433),(1602,1085498367852232874),(1604,1603450795691753517),(1605,2089298664070889265111775794298884),(1606,7047228253789777281062),(1607,1414163272303042586),(1608,14130777950603501297690),(1611,121510330605755),(1612,140203907522747),(1614,13691756731),(1617,936857587298926744),(1619,140753663336629),(1620,140753663393973),(1621,828761848581218365),(1622,1441214007326613529),(1623,140753327792309),(1624,136901614297225),(1625,2287666510258040602660),(1628,1040432681274646678),(1629,1148548761762881719),(1630,8892321538262712098969),(1635,1148547112495603902),(1637,1040440927007817886),(1641,1892535),(1642,122106156644342787438133278),(1647,122059616534681),(1649,140753663074477),(1650,1616838999027367972),(1651,66527836299302),(1654,1724940783850954777),(1656,15638184133),(1657,1080992565509857332),(1658,96722551909212737309032510),(1659,139648178307193),(1660,9372062984418702459000),(1661,102265185853589),(1665,72544035516921255206125680),(1666,1058433333942468756),(1671,9371900854832117121108),(1674,1622039),(1675,13208377722364716572713),(1676,228706942173246),(1677,986394983572717723),(1680,1724948483452756038),(1681,846776247090618516),(1682,9150666053125849776186),(1685,837768498012176421),(1687,777501304935034428973220593690),(1690,121508182917277),(1691,131951596871792),(1692,115461787773155301506318398),(1695,1144016572014461054),(1696,1400681610680279065),(1697,10182981076687983411221),(1699,8707723493685574607012),(1701,1080992568865448047),(1702,128657088520298),(1703,918833841128644764),(1704,544967994062028820),(1706,2287666510258040602665),(1711,122608030015637),(1712,136904768413877),(1713,1080995317913796767),(1714,129205636882583),(1715,129205905408183),(1717,106663500767381),(1719,116558635663509),(1720,6235711151427128836244),(1721,9408902456310104449197),(1722,115461271246282647860666462),(1723,74960116246193741512245396),(1724,8633923006041897058458),(1725,1116992771199557683),(1726,954863182198333499),(1727,1080963973643755579),(1728,140203236188335),(1729,96722551828111107021045792),(1730,96721887745345894692323388),(1731,846777347407683748),(1732,120960574529689),(1733,1035930177400258623),(1734,106663500800151),(1736,122058005766296),(1737,1080962874132111419),(1738,1396172513293557801),(1740,1035927976698961979),(1741,828761848514125972),(1743,8855247895680004948027),(1746,113811936993429),(1749,69520392793304724877361301),(1752,1144050657008746559),(1753,120960574726301),(1755,1058450378587398298),(1757,76773504971112083230613572),(1761,927846539149631651),(1762,1657386792662171695),(1763,999919528095088794),(1764,14094393464882962882622),(1767,38387564223372725196677199),(1768,873798943896707223),(1770,463915845555773481),(1771,14094267337698205089876),(1773,14899667106),(1774,9150512907099087233144),(1775,229253677768757),(1776,1441185969176051741),(1777,16711491737),(1779,14698586308),(1780,846777347407716521),(1782,819738699293483032),(1784,17114800360),(1787,4169459615995024244768),(1788,767586904140746863177292742709),(1795,1080992565644075062),(1796,111230030877621545312542822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2109208 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236019808d0c29 0xcc04682ff0a09 0x4942c887771532 0x1ddc36681250116) (w 0xb6018802d0b22 0xebc40780ef1015 0xb440f802f01aa 0xc6324882f09ee)) (q (w 0x3bc4078cb11425 0x185c01888eb1016 0x207c01784f70aa2 0x19244178a65005a) (w 0xbc151881a805f 0x207c545802d103e 0x3f440f402f805a 0xbc4158091005a))) (q (q (w 0x2b9c0518704805b 0xdbc57a8377089e 0xb415888f70fea 0x2b94455402f808a) (w 0xf82018c8e51172 0x35ec45c40338ab6 0xd3c5e8873a8117 0x22246ea88aa811b)) (q (w 0x49646b80919172 0x231446b84730121 0x7a6105899c8123 0x139453382311671) (w 0x80602288f283ef 0x85e016804513ed 0x19da10cc0451621 0x11432c4231808a)))) (q (q (q (w 0xa8e022867a853f 0x19fa029c04500a5 0x11433042e5808a 0xb4022807085cf) (w 0xb4022867c80e3 0xb4022866285ff 0x114016868286ef 0xb40228686876f)) (q (w 0xb402288ee87c3 0x1016016865287d3 0x2c1220dc02d0cb5 0x2c0221cc02d008a) (w 0x195a225c045005a 0xb432e444d805a 0x1e01680068913 0x2b9a26fc02d0cbd))) (q (q (w 0xfba282c02d008a 0x11459743ef805a 0x16460168b188a17 0x20822e6c02d12bd) (w 0x11438345e3805a 0x17d60228c8a8bcb 0x18660168045180d 0x194e016804515dd)) (q (w 0x936022802d0499 0x195601680450e4d 0x1da232bc02d17e9 0xb43614659808a) (w 0x114125465b808a 0xb4579424b805a 0x8fe016823e8cbb 0x197e016804517d1))))) (q (q (q (q (w 0x1986022802d0fc9 0x108e01680450845 0x2152001c0450005 0xb419e4663808a) (w 0x19de0228848867b 0x32028c04500a1 0x522006c02d008a 0x9c20a4c045005a)) (q (w 0x1d1a138c045005a 0x2f9a33dc045005a 0x2ba33ec045005a 0x822057c02d008a) (w 0x1dca016c02d008a 0x1141dd4209808a 0xeee1db8230808b 0x2e9a33fc4050461))) (q (q (w 0x106c1f04683868e 0x63c35182308d0f 0x136c15146a18322 0x1a8e26184c10bc6) (w 0x30c2361c08b0f35 0x37122eac5d70baa 0x58463e46c98b5e 0x744646416181da)) (q (w 0x192177c2f105de 0x2f3c2038db7024e 0x2372093c1330662 0x4cc60245cf8b9e) (w 0x2040cb818b1446 0x288c09388188103 0x206040818b0312 0x2046e389a3179d)))) (q (q (q (w 0x23e2040c5230266 0x4cc03f89b10a96 0x1d42e740818102 0x14e42248808824f) (w 0x1f0c3e08a510ef6 0x4ce2d58dcf0c5e 0x6264498c1f1161 0xd320c5c18f0495)) (q (w 0x29545fd4197870a 0xa7c32a434d8f96 0x106640884190882 0x13cc27b8a33119d) (w 0x166c1e28ad28883 0x351c5f0454b89da 0x18a4133820a8b37 0x186c6c488fc8b9f))) (q (q (w 0x1b5633b831e8d97 0xd3216cc30305b1 0x37463b470783b2 0xa8c392841b0782) (w 0x187416c40dd853e 0x1fa2385c0cf0416 0x1c9e1da87950422 0x1442273c4e70939)) (q (w 0x271468b474794f6 0x16ac12380588e93 0x1cac118475b8b42 0x1d9e0788b768e57) (w 0x19f6111821f0cf9 0x1b061f086c103c1 0x812195c15d0655 0x1da619d888117d6)))))) (q (q (q (q (q (w 0x220445184311089 0x21b23b9c8c90b56 0x22f23bbc4a71bc6 0xf823bbc777001e) (w 0xc044f647858cea 0xc06523877701aa 0x20e43d0c51d1195 0x11c3b984310fcb)) (q (w 0x1ddc44080590c1a 0xda43f243018602 0x16416d88810ee6 0x56444947738eee) (w 0x1ddc44082991226 0x56602c8b710176 0x28e42fb858f047d 0x1f143e48a810cda))) (q (q (w 0x23242d5854314fe 0x220414c87e702b2 0x2ec3b988a30eee 0x20c20acc05916e2) (w 0x1494465823f80ea 0x1ddc44084f31bb6 0x10d434547e58bce 0x1ebc31788cb0f86)) (q (w 0xc4c02c88c90b56 0x220402b8893037a 0x1d43d744358eee 0x179c3bb88811196) (w 0x1a2c28e84348d17 0xc4c02b88930fca 0x22f43b988a302b2 0x183402380590602)))) (q (q (q (w 0x5400b8150808f 0xcd40338d6f029e 0x53e16982d104f2 0x1cea0acca77008d) (w 0x1d6a180c6231556 0xaa42be8cb306b6 0x2bc404444358532 0x22040de84351146)) (q (w 0xce40ac88cd0eee 0x11c324851d1192 0x1e7c52f88a28113 0x22444980570176) (w 0x11c324851d1192 0x23343bb88810532 0x1da044c33902b2 0x1de5df87130f22))) (q (q (w 0x1e4451c85a113a1 0x6f403b833b0176 0x220414c86230b06 0x2240ac88cd0eee) (w 0x82221ac0470c92 0x274c3758825102a 0x26f44518435098a 0x1dc19d83450176)) (q (w 0x220414c87e7037a 0x22f40ac88cd0eee 0x54c09f86230b06 0x192404486250e76) (w 0x14745934435808e 0x21b45b187130dee 0x2ec451830706ba 0x224c02b81cf05a6))))) (q (q (q (q (w 0x189439d815d086a 0xa6402386490112 0x56446687771102 0xd7457888a28113) (w 0x1da41558cb310da 0x224c05d8339037a 0x22402a83cd06ae 0x220414c80470c92)) (q (w 0x2260ac88cd0eee 0x232465683af10d9 0x26bc4518d1706ba 0x19b43c88a510c92) (w 0x161414c85f30f32 0x20c444980570176 0x1ddc440804700ea 0x2244658159119a))) (q (q (w 0x21b458a88a2808f 0x2eea044c4f709e6 0x15ac5a385f3015e 0x1c820acc5a31012) (w 0x5760db8bbb000e 0x5ea0e7c1bd12d5 0x1041818c211696 0x156c23783ea82f7)) (q (w 0x14bc1dc86c4875f 0x327409e8a94886b 0x4f6276820b09ca 0x82a237c4ef1349) (w 0x16ac4eb468b84aa 0x2f433f414b8296 0x1b441f4475b816e 0x1fc1c18ab08ed3)))) (q (q (q (w 0x1dde2a68cde8ee7 0x176c309854d0a89 0x6960d281f28a8b 0x284c31c85550085) (w 0xf4c326849b181e 0x2ad4074815883e7 0x3ec1d286b1149a 0x2ee43b8878f0efe)) (q (w 0x1c1435586850d5e 0x155622686be874b 0x1e3c29c8a4d156a 0x266c50e464d8ee2) (w 0x10442c046bf93f6 0xaa449d89148f3f 0x55e0ab8a588fcb 0x346c54489790021))) (q (q (w 0x200e1db89fe8fdf 0x18641184447888e 0x75413e83e8900f 0x14bc24384229017) (w 0x111e223851a901f 0x204e09086a507d1 0x176c084c1090021 0x36042a648158bb2)) (q (w 0x206e0ec8a929033 0x122a2d9c5b30669 0xb8a40fc023003e 0x54410a48218132) (w 0x1cba10ac5210a3e 0x2e941db48238836 0x2f4c554482783aa 0x20ae01b886b1142))))))) (q (q (q (q (q (q (w 0x1eaa08fc2af023d 0x1ea4481895d005e 0xfcc26e84ba905f 0x6e4570820889bb) (w 0x13144e986eb104a 0xaa444181bd0fd6 0x246c61541b9912a 0xce4551839913a2)) (q (w 0x28e42c1862315fe 0x1924009883111a6 0x2e42104c299112a 0x8242d087ad13a2) (w 0x22940dc87130f22 0x2b1c57888951106 0x192407b88d513be 0x26434b41b9917e))) (q (q (w 0x12145008adf0546 0x1ed433687a91206 0xaa43d589ab058e 0x1a5e0ec86f28413) (w 0xf8415a869d01c5 0x261404a8697120e 0x1a5e3d4895d06d2 0x240c1b381670735)) (q (w 0x59e3da866d0f52 0xd960ef836505c1 0x1c12379c9490bc5 0x7b23d6c8c508e6) (w 0xc0c13c41ed87a6 0x1cec30f808d1a6a 0x32a4009834f144e 0x30245438392811b)))) (q (q (q (w 0x160419386228727 0x17442c9892b08b2 0x17461c183810022 0x235a2e1cc970b85) (w 0x156c2a788890fca 0xd6c44d85d30bfe 0x31141c6461f9156 0x11bc1c4861f0022)) (q (w 0xe36264892a8713 0x329c2e18389032e 0xe26105825d08de 0x1e22264c97114dd) (w 0xe243f885d30a9a 0x112e356844a8713 0x16dc2e1c3f902b1 0x1474453461f9012))) (q (q (w 0x18ac42e873b8eca 0x1d9653288a91146 0x217437689170e75 0x228c3158a651152) (w 0x22343ae88ac8e77 0x299445489dd1be2 0x298419d8d548ebb 0x1f9601a889f0ab2)) (q (w 0xec29185250185 0x49c41847eb8922 0x29c23f8c8a9114e 0x1d7405d82350b36) (w 0x18a41058525039a 0xc2443d8a650fe2 0x34c3068307111a 0x1d923aecdf1115a))))) (q (q (q (q (w 0x2fe437687c3122e 0x123c05983b9059a 0x6f46f888ad0922 0xc2443d8307111a) (w 0x1d74309861d0672 0x37c445687f10d96 0xc1c446830910f6 0x1d763098a650c1a)) (q (w 0x1d763ae84e50fd5 0xc1c44680130fc9 0x22a4184887b0532 0x257439d476594ca) (w 0x21ec183888d0dce 0x3239dc7650612 0x2efc37f88250b1e 0x1f0c3e084c517f2))) (q (q (w 0x2172006c1bd08e6 0xb34156800d0a3a 0x22b43f888a90cd2 0x29940de87b90c1a) (w 0x36446887b1142 0x197c24587450a5d 0xb063dc82ad0582 0x1d8c4ae80fd10b9)) (q (w 0x14bc4518a651152 0x1d9443d888d037a 0xb242438309060e 0x341a283470582) (w 0x22b406981bd0e76 0x21ec183888d0fb6 0x228c23985fb0612 0x14b2006c8a10eca)))) (q (q (q (w 0x1b1c4d389ab0dd2 0x6f415681d317de 0x108c5ef875a83a7 0xb061df83bd134e) (w 0x24cc0c883470d11 0x1bbc48b8bdf0546 0x10143dc80b70dda 0x80c00e86710cea)) (q (w 0xefc16086c70e22 0xb060de8299077a 0x2d1c339858f053d 0x168405e801d0be6) (w 0x1e3c4e8848b0406 0x1db44d3866b0d9a 0x74c160852f0ed6 0x3dc3ed8a8b114a))) (q (q (w 0x228c23985fb0532 0x6f400686490eca 0xc2443d8307111a 0x74e4508a651152) (w 0xcec03b858317b9 0x22340de81d3113e 0xc2443d8299060e 0x19243b28a651152)) (q (w 0x1de3d2800d801a 0x110c1d589330ffd 0x2d1c2fb858f0136 0x122c4e084bf0976) (w 0xa645aa8bc70a56 0x20a437f8a810cda 0x21ec262853f14a2 0x1f0c3e087c50f92)))))) (q (q (q (q (q (w 0x34c239885d1bc6 0xdc2d588a30bf6 0x19244568077114a 0x228453288a90fb6) (w 0x10d2006c00d0c2a 0x148c37689170a4a 0x22a444f8a830f46 0x21ec0de86130aae)) (q (w 0x344ef888d158e 0x22a411f88a680ef 0x74c1e6807683a7 0x184c43d888d0aae) (w 0x1de0068ac713be 0x17dc1dc803d0edd 0x2a0429782031382 0x1f1426289d314a2))) (q (q (w 0x11a01ec5ab0f86 0x160c01e885d0222 0x1e9445285ab1786 0xa6432488ad001a) (w 0x21ec0de8a651152 0x185a01ec0770c22 0xf4088c00d0eba 0x1dc08886111392)) (q (w 0x362bd800c807b 0x36006803d1119 0x3c01ec8a1084a 0x1dc006887280ef) (w 0x33b4406411194ca 0x34433889f0ab2 0x74e456807710f6 0x2f0c30b85830035)))) (q (q (q (w 0xf140fb888d0616 0x21ec006803b1bce 0x22a42d5803d00ee 0x6e08888a514ca) (w 0x219c51c8b7f1611 0x16ac03b887b001a 0x19b43e28a81114a 0x6c451885d0f92)) (q (w 0x44453288a90c56 0xfbc1a3888c83ef 0x2c24408805706da 0x82c12081d3195a) (w 0x219c3ed81f709aa 0x19bc069803d001a 0x75c3e4866d0f8e 0x228c42e87c314a2))) (q (q (w 0x2994454862b0036 0x444452807710f6 0x204419e8cac8037 0x1e6426a866f0cda) (w 0x28e46fb86250f2e 0x227c03a8e071896 0x64c02b8055195e 0x139c279830b0532)) (q (w 0x299432488a90c2a 0xf400688670fb6 0x6c456807710f6 0x14f413d86c0801b) (w 0xf60388cd48037 0x12441e280c700c9 0x11c51f4077891e 0x1e24495819681a7))))) (q (q (q (q (w 0x192c047854d0223 0xa6c370869e811f 0xa404c81d381c6 0x12141cc8b8903f6) (w 0x228c1ae8a9b143a 0x203421388d1011e 0x240c33689f9058e 0x1ea43da89ab12ba)) (q (w 0xcec15585e70f56 0x11c467860f1162 0x7de36d829a83af 0x19b44fd81111145) (w 0x11c467860f0f6a 0xb0628a81d6847f 0xb36023860f119d 0x7ec04c80f903a5))) (q (q (w 0x287424283990052 0x19b44fc82c71536 0x1ed40b389ab1206 0xd7416687ab0f52) (w 0xaac11f81111146 0x75a07cc8cd0676 0x233418980f909e6 0xc4c16088cc81f3)) (q (w 0x26c0a188128223 0xc74525827702e2 0x1c4437586e5058e 0x59e19d82ab0e26) (w 0x26140b381110735 0x264c53f833b101a 0x3e4468831316e2 0x181a07cc047119e)))) (q (q (q (w 0xb9c17f84650b4e 0x9ac4a181210d52 0x292c0ce81650136 0x27e437287e7063a) (w 0x51c07c8399090a 0xaac3d589ab058e 0xb343da866d0736 0x26e19d8047119e)) (q (w 0x233c254817f10d9 0x26ac10280f9808e 0xd7445182cd0f56 0xacc170409b8136) (w 0x6dc516411193c6 0x34e06988bc828f 0x59602384a9119d 0xfea0b3c48f1179))) (q (q (w 0x102c03441718e56 0x8d403580110802 0x28441ff40698472 0x30c064831080d7) (w 0x1de508807683a7 0x11c467843112c1 0x7ee0e887d883af 0xbb465d85d90211)) (q (w 0x4401583fc8213 0x224c2ec85db032e 0xae02388cf0136 0x224c0b28bd910d9) (w 0x59608488b10136 0xba40d88a0b15f1 0x19b432381fd06b6 0x1ec43da802b12fa)))))))) (q (q (q (q (q (q (q (w 0x26c14c8893059a 0x4244588a85119a 0x5940f5888103a2 0x6143b9402b9032) (w 0x4f6277813c8213 0x2ef465d82390a99 0x7ae10089ea82cb 0x190a102cab70575)) (q (w 0x8fe2e2864b0ba2 0x63c4fe85ef0a35 0x163414f83e902e6 0x10fc1bf88a30fce) (w 0x5ce1c08383109a 0x5ca160c5910f35 0xaa45008365171e 0x22c41ad837f1146))) (q (q (w 0x1ea448185830136 0x1ed433687b30cde 0xce402388cf0c1e 0x191a0b9c347068a) (w 0x22c419782390a9a 0x2ff2174c3390136 0x5cc17482ed810e 0x232c04d88b10672)) (q (w 0x8d41058b3082e7 0x26c4588629065e 0xc1e02388cf0b06 0x274430e899d1661) (w 0x233c04d88b1193a 0xc264658307008e 0x2b8411881b70581 0x93c3d589ab0f52)))) (q (q (q (w 0x93c0f488bc849f 0x1eac4d587e7058a 0x22c464e841706a2 0x7ec45141e98136) (w 0x2ff40f482a90a76 0x232c18383090b42 0x233c30787b1123e 0x2d0a0f4c173008e)) (q (w 0xfa425289250132 0x63c21f82a91402 0xe6c42688a30526 0xdfc56f86830732) (w 0x7a41ad83810706 0x1ed4481866d02e6 0x26c458860f0f52 0x23320b9c047119e))) (q (q (w 0x22c44688173047e 0x59a0b9c8cb0136 0x187429583b9094a 0x183c3d589a70c86) (w 0x59e02388cf11a2 0x2b8429583a9007d 0x1a0c38e803d0552 0x58c233824b07d2)) (q (w 0x16845fe85f10be6 0x1f9c64e841702ce 0x19b43d589ab134e 0x1ec454086c90f6a) (w 0x8fc46681730c1e 0x233c04d88b11196 0x22c201ec8d1008e 0x82a0b3c09b05da))))) (q (q (q (q (w 0x7ee19781e9846a 0x23f445e824f8c52 0x26c458813f15c2 0x22c40fd8ba28527) (w 0x2dc32d42c18136 0x249414982c1117a 0x183c3d589ab134e 0x228a149c047119e)) (q (w 0x22c414982a902ca 0x1a420b2c1670136 0x6dc32d8293800e 0x148c04b42c18a5a) (w 0x59c174816485db 0x23444658173007a 0x1ea4051879a807b 0xea416041658c1e))) (q (q (w 0x59438289a70a56 0x1a0c45182a91402 0x19b401e835b06fe 0x1eac3d487b51206) (w 0x23443f381730c1e 0x11c467809b1162 0xfec0cf8822807b 0x15ac300890f0756)) (q (w 0x119c3bd891f1012 0x3fc3d587b108d2 0xe4a0b2c60f0b46 0xd1c0b841678c96) (w 0x2a04492880901d2 0x119c002809f0ef6 0x5943d587b108d2 0x183c47685a301fe)))) (q (q (q (w 0x22c43f38167119a 0x27e02388cf0136 0xabc0b281671199 0x26c45887e7013e) (w 0x22c204fc047119e 0x233207fc09b02ce 0xf404f80ff0b0a 0x16143d0403d91a2)) (q (w 0x147c04b8292813f 0x27c29583a90a42 0x1eac4d387e7094a 0xaa40b388cd0c1e) (w 0x26c458802b1146 0x51a07fc047119e 0x1ea43cd80ff013e 0xaa40b388cd0c1e))) (q (q (w 0xf4464802b1146 0x11c467809b1162 0x33c1fe402b91a2 0x233c07fc735007b) (w 0x28c1494147808e 0x22c41ae8a1d0222 0x14ac0d883a9028e 0x269c23f87e7145a)) (q (w 0x1eac38287a91206 0x233c01588930c1e 0x2c5c0584147808e 0xa4a0b2c0c905ae) (w 0x6c40cd81650746 0xd743d586e508fe 0x287405180db1536 0x59630787a91206)))))) (q (q (q (q (q (w 0x198c192819f0809 0x16342c781910d42 0xcfc23e866282e3 0x14bc1d481710736) (w 0x2a6c50e80a302ca 0x1b944d3847f06ba 0x1ed433687a91206 0x28e30787ab0e0a)) (q (w 0x26641ad81c9166d 0x2324105823515b2 0x28c458809f14c6 0x160c2c288cb0a4a) (w 0x1ea448187e7028e 0x224c59e88cd0c1e 0x11c46788d10056 0x10fc0a488808147))) (q (q (w 0x1a044cc884d0392 0x82c043807b046a 0x27c53188cb1192 0x1f9c2c1858f0b0a) (w 0x19b43d8891f1502 0x2cf4466860f0f6a 0x27e1a78047119e 0x27c51681b101fd)) (q (w 0x27e4498047119e 0xf6023803d119d 0x6c410580731459 0xd6c01e8735158a) (w 0x28c15888b1013e 0x233c468802b1126 0xbe46cd403d808e 0x12a443680d7019e)))) (q (q (q (w 0x228c07c8047119e 0xae0158893007a 0x23201ec0cf1a45 0xac59840738c96) (w 0x2a3a015c047119e 0x236271819701da 0x183c4a0882f1145 0x21b461084ed169e)) (q (w 0xac25284a9117a 0x11c467809b1126 0x2d3c56b89588137 0xd3c4a0814e813f) (w 0x26c458802b0c56 0x2082051c0f905f2 0x39c24e409d813a 0x1d1c49a86971192))) (q (q (w 0x6243d4807d12ba 0x94413c88810c1e 0x228c1a780d3007a 0x11c46780f70146) (w 0x22c415e802b0c56 0x11c46783fd0136 0x121414d868c8137 0x10c40eb82a913c2)) (q (w 0x224c0fc80f91146 0x19b43d589ab0136 0x27541db86db0f6a 0x1ea44ae8935012a) (w 0xd6c605409b8056 0x23a407686330792 0x220434b88a30112 0x24d43d8891f0136))))) (q (q (q (q (w 0xac16687a912ba 0x11c46784a910da 0x13cc21886328113 0x22446488f51652) (w 0x11c46784a910da 0xb343d4895d0056 0x3c40f782f48057 0x1474290851f0272)) (q (w 0x2262d68c54808f 0x2dda04dc29f0ae1 0x3712051c2f1146e 0xa8413340d38b52) (w 0x39e105807681af 0x3e61a8823501ad 0x18bc6c585bf1015 0x2fa07fc4f712da))) (q (q (w 0x9bc16381930322 0x1a6407f88bb0676 0x11ec36f844d0912 0x26ac23985e308f2) (w 0x19b43d4895d0f56 0x3fe3d4879b0f6a 0x4e61fc83f30cfd 0x22e20a3c05911c9)) (q (w 0x2764293414f8176 0x1924142416596d6 0x16cc197417194ca 0x28e44e5888482e7) (w 0x5cc10e856b11b6 0x1d401d86290b06 0xdb41cd417394ca 0x378c4414189831e)))) (q (q (q (w 0x21bc53288d51062 0x1d444a88d3094e 0xf7c08241d794ca 0x1e4c0b841058aa2) (w 0x4a419a41ef8c92 0x30ba142c5230aee 0xa4e00885110c92 0x1fc1be812f0355)) (q (w 0x3c46b383d10526 0xd429285231bb6 0x115465141ab820a 0xf3c28883b111d2) (w 0xd46ed863b0a4e 0x4140d581711396 0x11241d585548527 0x2e8425d80a50a72))) (q (q (w 0x294435686ff103e 0x18bc3e187c10a7e 0x267c26b81d708e6 0x16427b82930332) (w 0x4140d5807502e2 0x29944e580350056 0x26ec461410580ae 0x6ae32483d482e3)) (q (w 0x5ca0ebc5231ac9 0x4f453286291556 0x2be41ec4173820a 0x6bc19b835b15be) (w 0x2a0433681730672 0x1f043e287c90ef6 0x149453280590ea2 0xa8629287508527))))))) (q (q (q (q (q (q (w 0xd4c194818105e9 0x1dec29281728303 0x5ce3e28a810f82 0x4cc06985c31729) (w 0x2f7c4428585183a 0x21e444387d30b56 0x664082847f0526 0x1f14540877b0dfe)) (q (w 0x14940c087c1134e 0xac53282a102e6 0x5ce0d6805700b2 0x235403a87af11a5) (w 0x13dc0b9888314ca 0x16401583130a4a 0x1484082800f00ae 0x99c2cd82a482e7))) (q (q (w 0x6061a88599046a 0x604293810d06f1 0x272c0e680e700be 0x5cc082805714ca) (w 0x127c31d8b868303 0x5cc28f80f1093a 0x7ba0b9c1810a3a 0xdfc32482470a8a)) (q (w 0x4f4082418182e6 0x1a0400841cd8302 0xf34230810906a2 0x192412381ab0416) (w 0xdfc0828181039a 0x5ce01d810982e6 0x5cc29185250fdd 0x20608281090102)))) (q (q (q (w 0x16d2082cbfd1819 0x204082838314ca 0x24442c041098a3a 0x16020b9c28304a6) (w 0x31c47e89f5064e 0x5cc00881871a0a 0x20403e89830416 0x19241e640c78212)) (q (w 0x5ce6b5849c8213 0xe0c1c085870021 0x10ac24740c7818e 0xcd41e68c9d0c3a) (w 0x149429180c70afe 0x13b403e879e818f 0x414248810911fa 0x149468d80ad0252))) (q (q (w 0x31c19681830a46 0x2b6403240c78102 0x31c2488909018e 0x10ec2168580820b) (w 0xcda082c491020a 0x14940828523015a 0x1dc0f48105818e 0x1de2928105046a)) (q (w 0x2b62082c3c30f75 0x148c0564109818e 0x42403287bf14e6 0x4262928077018e) (w 0x424082812914e5 0x1de03b80c70a4a 0x23f2063c5110935 0x4162928911050a))))) (q (q (q (q (w 0x1d0c32485d50c89 0xa7c34d86a68213 0x121449e82c70312 0x1f8c44881f50552) (w 0x1bac1b484db09ae 0x1f2433687c30dee 0x18c428e814a8253 0x1641b481290c66)) (q (w 0xce464e8649082e 0x3426a86290f26 0x1dc01a802b0102 0x4a6082805714ca) (w 0x1dc01a84f70055 0x52c08481468297 0x1912084c60d09e6 0x19244e885d51236))) (q (q (w 0x21e434985de8297 0x5c41b483990532 0x20400687c90cda 0x14741034171806a) (w 0x15c53281710303 0x1dc0a580590102 0x7d20b8c3390212 0x341b480ef102e)) (q (w 0x36405880db0102 0x20ac44840d98dee 0x20406c81131742 0x1bfc3e180350056) (w 0x14746f182070f82 0xce41a981710a46 0x4a4292805714ca 0x1dc0a580590102)))) (q (q (q (w 0x37e45b940d98212 0x25d415486ad08e6 0x1f0c37b802b0a3a 0x364314864f0302) (w 0x41402b8a650212 0x52c02c8081001a 0x38a03bc077006a 0x1bcc15140d98d2a)) (q (w 0x24e42ef83f3033e 0x12143418acd1542 0x1f24375877b0cda 0x1f2c1a687c30f82) (w 0x259c02c836917a6 0x1d446188910552 0x1f8c4608a6500ae 0xac03b8081001a))) (q (q (w 0x24dc4324105806a 0x11cc27b84a70bbe 0x15c040800d0056 0x154c0828109806a) (w 0x177c2d8412980b2 0xac239836909ee 0x16403b8057006a 0x29940948081001a)) (q (w 0x4160078967020a 0x41404080fd05a9 0x3f40f9410580ae 0x52e154865c8253) (w 0x42602c855d0211 0x4240b8c62b17d9 0x60636b8bca8213 0x14ac296815d13d1)))))) (q (q (q (q (q (w 0x11ec32689a70ef6 0x224415483a508f2 0x1d44618acd1312 0xac040800d14ca) (w 0x1dc46087e3006a 0x3c0848105117e 0x1645bd89748213 0x42402b8081001a)) (q (w 0xd40158473020a 0x20241d5875a8307 0x16145ef82c7149a 0x247c3bf86f10d0a) (w 0x182c3e98885122e 0x25a4154896f0d56 0xc0419c8c9d082e 0x340c186490372))) (q (q (w 0xac239800900ea 0x41403b8057006a 0x15c26781090102 0x2403b80750212) (w 0x21fc5668574806b 0x60a0d5c8c3117e 0x15c18586150c92 0x20400680350356)) (q (w 0x1dc03a8109020a 0x15d40ab8cf2806b 0x14ac0ae8c1c82af 0x19344d3877b1636) (w 0xaa41d2847908f6 0x1f4c44288790b0a 0x22520abc47f02ae 0x240ab88d304da)))) (q (q (q (w 0x3432486150616 0xac08280350102 0x1d408480570076 0x15cc077403580ee) (w 0x16427b8975078e 0x414040800d006a 0x42402b803b0056 0x89a01aca6500ee)) (q (w 0x69c10740578ed2 0x694144824680ef 0xce45d981471432 0x32b4502835b06c6) (w 0xa6401a80bb0c1a 0x41617d8be28103 0x2102084c03517b9 0x19f42b44157806a))) (q (q (w 0x2a044c8415d8ad6 0x13020c1ccad0e2a 0x22fa0d2c6a309b2 0x11cc57241ab8522) (w 0xac27b81ab039b 0x34004857b006e 0x1643c589cf14ca 0x6ae6f180350176)) (q (w 0x6aa0c5c1910315 0x2e1444341ab94f2 0xf2421787070f86 0x16441684f7052a) (w 0x139432486110056 0x2624021878b00aa 0x2ec00682b10356 0x148c48587a7006a))))) (q (q (q (q (w 0x7a6292806b1312 0x7be4c4878b0811 0x7a60f78a6503d1 0x21bc6f6881b10c5) (w 0xac23984a71312 0x7bc00680350176 0x1e2c0f480370356 0x21fc6a08aba83e7)) (q (w 0x21ac4618d7d1312 0x7bc53281f3117e 0xd405d81ab03d2 0x1d452c41e98f16) (w 0x245437c891f14ca 0x2ec00682b103d2 0xd405d835d006a 0x2eec60e41ef801a))) (q (q (w 0x1c844d3877b0a56 0x11e423d80070c9a 0x161449181dd074a 0xd745328075110e) (w 0x7a40f787d3110a 0xd405d800d0562 0x2a4404041ef9312 0x29f40c380c68103)) (q (w 0x7441e489471766 0x1f0c528853b0a72 0xd402c84f7085e 0x7a403a84ad0f16) (w 0x26bc6b085570c92 0x7a401d40c783de 0x17c4559852a83df 0x31042ee86850b0a)))) (q (q (q (w 0x1e4453280750086 0x2a643cd87630d5a 0xd405d82b10c16 0x11cc0f4800d0f16) (w 0x26240f7802b018e 0xeac224868683e7 0x270c5d084bb0236 0xae437d84c50dfe)) (q (w 0x10bc62687c30f82 0xe3c02c826909ee 0x2ecc1ad8187020a 0x28c1f28199146e) (w 0x1d40f982fb1396 0x11fc26b847314ca 0x2ec0f7802b018e 0x28e3c581e9006a))) (q (q (w 0x1d446a80811c11 0x220c0f488d314ca 0x28c43789890f16 0x60c46a40818f16) (w 0x220c53288d300ea 0x21bc0408d991312 0x1e2c01a80bb0146 0x4c015408183d2)) (q (w 0x2060d580808147 0x194c0d240c782ae 0x55e3758304820b 0x192452f8075099d) (w 0xd446189cb1a1e 0x2f120c1ca650102 0x5720d5c96519e6 0x1de437887dd0172))))))))) (q (q (q (q (q (q (q (q (w 0x161429587630eda 0x21e443183870326 0x20401a80bb0356 0x2ea03aca6500ea) (w 0x299404080351b3e 0x36c24983b900ea 0x13bc61482f502ca 0x13cc287864312e6)) (q (w 0x18542738197153a 0x19242c38af114be 0x20401a80130056 0x3c29a82db14ca) (w 0x1d60c1800f018e 0x31e40c88150e85 0x221c0638b2500b1 0x23541ec889907be))) (q (q (w 0x299404080350176 0xf7c43940c780ea 0x14220b2ca6501aa 0x33d438986eb001e) (w 0x362c0868081006a 0x1d401a805902ca 0x360c4d685088307 0x43443781931396)) (q (w 0xd405d88950676 0x100c06380750102 0x55c389410d8306 0xcec06a83df1b0a) (w 0x43444888bf0556 0xd405d8075018e 0x19240be40758102 0xdc5328081006a)))) (q (q (q (w 0x17403a847f02ca 0x20401a80bb1396 0x16ac2398c4c80eb 0x1f2433684290766) (w 0xdc01584f71aea 0x16405d855914c2 0xd4040828b00ea 0x3bc5cd403794ca)) (q (w 0x1c1406d84f30076 0x147424f849b0282 0x1642ac8a6107a6 0x1d40408035001a) (w 0x2ec02e8de3006e 0x17400780350102 0x3e04080350176 0x2ad432c403782e2))) (q (q (w 0x1c043c886f50ee2 0x1ab43828bd5077a 0x1f4c43f86931772 0x375201dc33b15d6) (w 0x6e401d88791736 0x2ec5308a651a06 0x160c03a800d006a 0x4c04086490212)) (q (w 0x192454586150616 0xdc00780750102 0x1660948a8a8077 0x1972063c649001d) (w 0x26ac3828b1308f6 0x280435f86f50322 0x10e206ac33b06ba 0x1e6c29c831f0b5a))))) (q (q (q (q (w 0x1bb4373891f0dfa 0x29ac0598199058e 0xf241ee83cf0216 0x1f4c06a80db093e) (w 0xac530833b15d6 0x2ec1ae847f0026 0x2407b8613006a 0x1fc0aa826914ca)) (q (w 0x31c30a830b1296 0xec0078081006e 0x225a06ac075001a 0x21e419c874906ae) (w 0xd7453080d51726 0x3c02c80350176 0x18541858009001a 0x1d401b803b018e))) (q (q (w 0x220a01dca650102 0x2401d88951456 0xd7406386150616 0x2ec007803700b2) (w 0x1d4530800d14ca 0x92004c081006a 0x92006c0090bce 0x253c3d5400f8012)) (q (w 0xee44f7860f0362 0x3084473834f09ca 0x35c46dd4025828e 0x2c44a2812f11b2) (w 0x13bc01282db0576 0x124409e84930772 0xd624983c310ee 0x15b201bc60f028d)))) (q (q (q (w 0x178c09c82a30b12 0x237c10e870508f6 0xac10580f901ae 0xce41a385c10c52) (w 0xb1c4d2888b0362 0x3340e782c90016 0x1dec56a80350166 0xaa401b87ab1356)) (q (w 0x51c3fd8025113a 0x2e00688e310ee 0x360d68dc305e9 0x2c459c812f0a21) (w 0x11741da800d0186 0x22b458a88e901da 0x2432005c8770016 0x340588d1b025e))) (q (q (w 0xd2c1168334801b 0xaec078830e804b 0xb5c1d881a90392 0xd6004849305a6) (w 0x237408e81190271 0xee00487f71172 0x4e202cc66313c5 0x13145364075855e)) (q (w 0xa6c20d86de8103 0x30e1f684c08177 0x2d3c321842d0479 0x171467186231802) (w 0x31e2c9864b047e 0xe3429189f11909 0x57c1ac825d04ae 0x164c11f85c50026)))))) (q (q (q (q (q (w 0x289c325870d018e 0x18f456740138b26 0x10145f940c78a9a 0x1c14589891508f6) (w 0x3e6078849c81ab 0xbd2084c0090759 0x492085c3d1032e 0x24048410d8012)) (q (w 0x240bf83ac8123 0x6440c9865c824b 0x6dc2f186df04de 0x11ec23982a90fa2) (w 0x4be004855e8253 0x21d20a0c00911ad 0x2444d41558012 0x57e00488c482af))) (q (q (w 0x22aa0b2c00911c1 0x2446e41718012 0x60e004865082fb 0x22220d4c0090fed) (w 0x2418741ab8012 0x73e004830c8373 0x9420f4c00919f1 0x2469241ef8012)) (q (w 0x81e0048d2e83e7 0x29ba107c0091b61 0x246ee422d8012 0xc60048030847b) (w 0x22a022c0090089 0x240b0408b8012 0x8fe0048d7682c3 0x1102123c0090d85)))) (q (q (q (w 0x243d642518012 0x9b6004838884cf 0x13220e9c00903a5 0x245b042838012) (w 0xa1619d8b328013 0x284121819f1285 0x81c18e86830732 0x1f043e486e50cda)) (q (w 0x203419d80ef14ae 0x29840a7815702e2 0x3b417e82f08143 0xa2e269802a8513) (w 0x55a148c0ed1971 0x13b44ce429396da 0x1a611d8068852b 0x27a11dc2fd0521))) (q (q (w 0x18c55e409f85f2 0xa86011865e8523 0x1d6a152c2f9074d 0x11cc26e401f803e) (w 0xb06307815e8573 0x1982164c5a50f5d 0x2f9433d40238046 0xb5649f82dc859b)) (q (w 0x142000c0010005 0x90c05740038096 0x146203802a8097 0xaa057c40f0055) (w 0x103401542db8a06 0xba6283802a85bb 0xaa178c4e90055 0x4b401542fb89ca))))) (q (q (q (q (w 0xbf6263802a825b 0xaa180c4eb0055 0x133401543059a36 0xc26265802a860f) (w 0x4ea015c4d10055 0x12b420a413b895a 0xc3625684108617 0x5200bc4ad002d)) (q (w 0x12b42784015895a 0xc462568510861f 0x2193c0631891 0x1340014001855a) (w 0x12e135804a8007 0x1365ec828709c5 0xfe45dd819d0095 0x24e42db8b470be6))) (q (q (w 0x1dec3c8852d0ad2 0x1dc452889a70dfe 0x16e2135c6011342 0x38405440298052) (w 0xd8423d82b5013a 0x10140f082270236 0x1ad435e86cf076e 0x16dc51c81c107f2)) (q (w 0x240c0018c1d1272 0x269c3bd8a8101f6 0x1eac3d887a90336 0x33cc3078ce7145a) (w 0x22543eb889908a2 0x2982054c89702ae 0x223a0cdc313011e 0x2a4325819b0726)))) (q (q (q (w 0x183c3d580a30e0a 0x1b7c14d419b82ae 0xc741cc85e3043e 0xd746ca8a9b03ba) (w 0x223c19c888d0052 0x224464c89f3011e 0x19b40cd860908e6 0x1ed4372891f1206)) (q (w 0x183c3d587b10f52 0x225c0ab88950fae 0x28c054864b0bce 0x77402d80d48053) (w 0x163401f405b85c2 0x1c6c02d852d0a5e 0x269c17081dd080a 0x1ed433687a91206))) (q (q (w 0x1c1423d84731626 0xb7c02dc60f0f56 0x2a4085888c8153 0x127c1e4853d03a2) (w 0x1ec448f87d701b6 0x4c44c860f112a 0x2a605181570052 0x15346b985230619)) (q (w 0x65c07386470b32 0x3560518587052a 0x8641db80590035 0x14f40c781910402) (w 0x35202cc5390b5a 0x86400d888d0332 0x168429e87d70402 0x1ec448f85390b5a))))))) (q (q (q (q (q (q (w 0x226444a81570c1e 0x93a00dc0290026 0x28f464e80e70b32 0x1f74447819b8a4a) (w 0xa5402c801b09f2 0x22543eb827b0b0e 0x247c3d589a70f6a 0x22640ab860f0f62)) (q (w 0x224423d80290026 0x66a00dc0a308e6 0x223c02cc587052a 0x1ed40c784f90fba) (w 0x224401481570c1e 0xdda0cdc0a308e6 0x1c94394844d03b6 0xd6c02d41db8782))) (q (q (w 0x354073888d045e 0x2c0c29281d110f2 0x76c2d6846719ce 0x66c24d854d1236) (w 0x2244054801b0792 0x1c14589847308f6 0x1eac44a87d70146 0x183c3d8891f1502)) (q (w 0xa4009889902ae 0xa5464e824e8037 0x22451e858316ba 0x1ec45408895087e) (w 0x4c44c81570c1e 0x164530405b8052 0x1294149889102fe 0x21e400d802902ae)))) (q (q (q (w 0xa400988990532 0x129410588908153 0xce44478ad90c52 0xe7c1d0835b062a) (w 0x55c30787b50cda 0x66e01485830036 0xd2428c85170631 0xfa4016820d0bee)) (q (w 0x1c240c781910c12 0x66c0c8829f05ca 0x1f5c051858d0b1e 0x2a043d586ff112a) (w 0x1ed433687b1123e 0x4c44c81570c1e 0x66e054801b0052 0xfa425d8719014d))) (q (q (w 0x107c0c785190a2e 0x10f42768890814f 0x19403488fd094a 0x2b641978331027e) (w 0xc5419c888f0bca 0xe7c1d08a0306b6 0xee4231841f014e 0x28b407d852b0bf2)) (q (w 0x1f5c05180a90336 0x1bfc4d38561112a 0x19b43d88a810f56 0x22640ab860f0f6a) (w 0x6c30480290026 0xf2c082888e80d3 0x14e40d0805b0892 0x13d42c6858f19ce))))) (q (q (q (q (w 0x6c03480890b5a 0x1ec437f8a81123e 0x4c44c860f0f56 0x1f5c05188950052) (w 0x1f7c149401b82ae 0x85200dc01b07a6 0x147c17c8dd11972 0x2b3446140298a42)) (q (w 0x5f42c2816480b7 0x2262a687ce80d3 0x65a053c5850a8d 0x2a62a6864718b6) (w 0x224054845f0bc1 0x2a604784030a9a 0x4ec31482cf0161 0x16041868061085a))) (q (q (w 0x1d9c17a8281183e 0x175c292852301e2 0x30dc03f80830146 0x29c0344061870a) (w 0x13403080691a6e 0x23c2c1801b0152 0xadc01d40838806 0x1b5439240a7829e)) (q (w 0x1dda042c0850ca6 0x2a63258c090ba6 0x7b42ff855b0219 0x2da42a689b304fe) (w 0x302405486410c86 0x11cc084808f0726 0x1a4325858308fe 0x9b451240a98146)))) (q (q (q (w 0x192c054815f13e6 0x194a054c0690b06 0x292c10b822508f2 0xaac37286ff063a) (w 0x4fe3e08a28821b 0xc42086c363021a 0x4fc0a7419b87ae 0x12cc62641e1828e)) (q (w 0x1b9418e8a4b0aca 0x55c155810d03c2 0xd8c2c585890352 0x30b2086c147029e) (w 0x1bfc3728b7d0232 0xe74111829a83c3 0x83608d83e88403 0x130408d81190775))) (q (q (w 0x8562dd85bd0ac6 0x12ec11284790209 0x12e419242198ade 0x29c626421f8c12) (w 0x182419240a7897e 0xa7c1f4811b0986 0x15942b1821509b6 0x1b9427b85bb0b7a)) (q (w 0xc2c2a542158dfe 0xfa4086843f169e 0xa7c1d1811b0636 0x136c08281a50c52) (w 0x864111822509aa 0xc4c03485830ade 0x162c10a877b0dfe 0x13dc0d4817d0b12)))))) (q (q (q (q (q (w 0x416054814706c6 0x12d431483390641 0x159c10f80a709aa 0x1b9437f8215020a) (w 0x162c2c481a90b06 0xd8c18984f702fa 0x832053c0a9028e 0x41618e83250cee)) (q (w 0x2a40a380a7027d 0x62451784ba814f 0xa7c15183e90bc6 0x43627b80010d06) (w 0xce431484d50ca9 0x1a0c086829f15be 0x43627b81a902ae 0x298c105845b0521))) (q (q (w 0x1bfc337866d021a 0x1f043e387c90dd6 0x57c2c186330f86 0x436089814709ee) (w 0x178c0cc81f11561 0x290c137411b8352 0x1d3c3a986eb0cda 0xd1c0a1811b0976)) (q (w 0x1b6c11884db0322 0x260430c83e102ae 0x4341ad836d041e 0x16242c281a90226) (w 0x29c0a784f70b16 0x16f400485bb02be 0x5f42b180a9028e 0x1d643e08446821b)))) (q (q (q (w 0x136c0c884c10dfe 0x6a41b686190462 0x158c0a385bd09ee 0x13dc37f8d188237) (w 0xfa43368188827f 0x18a414f87c90672 0x130426a84db0c66 0x158c086811b027e)) (q (w 0x6a42c185bb0b7a 0x5f42c585890b0a 0x436054814709ee 0xfa41b6818f0c7d) (w 0x136c314829f0672 0x46e27b81a909aa 0x18d43e3866f0ca9 0x6a414f83e906da))) (q (q (w 0x4fe2c1811b09ee 0x36c24e819b093d 0x13dc0b1811502ee 0x19bc28d8803028e) (w 0x13dc31a87c70f92 0x83a0b1c191028e 0x46c09f816319a6 0x162c2c485850b06)) (q (w 0x46e054814702fa 0xa7c19c818907d1 0x6a426a84db0c52 0xf0439b8540827f) (w 0x5dc26080db07f2 0x1c8c1db836d022a 0x26d404d846b0e72 0x1f0c52887c90352))))) (q (q (q (q (w 0x13dc56087c10dfe 0x6440c783ba82c7 0x5dc06d89b88337 0x1f240b1835b047a) (w 0x11ac39c83b7022a 0x6a40cd89b50136 0x5c20b1c4f71582 0x58c1b6817701be)) (q (w 0xedc39681150956 0x26c23587390e7a 0x19b409f819b136a 0x46c0a08ac10f92) (w 0x16242c281a90b06 0x51c27b817d0b16 0x57c053814f0152 0x327419a4115821a))) (q (q (w 0x15bc089821d052a 0x1f0437f877b0982 0x5f41fb84f70c5e 0x674162411b829e) (w 0x55c36b8227055a 0x18a453182e50672 0x15bc08d84d509b6 0x1f0c3e086eb0ef6)) (q (w 0x160c08a83f70c5e 0x5f42c585890352 0x53c054814709ee 0x456086815f014e) (w 0x178c0d2811f0d59 0x1b6036856f0442 0x2edc03ac0750d59 0x1aa426d806d0962)))) (q (q (q (w 0x298c17382a302ae 0x5f40d484d509b6 0x1dec37f87c3029e 0x13dc1b586350f82) (w 0xcc021411b828e 0x127c07883b10fd2 0x5140b78ad08067 0x47e0b8839b073e)) (q (w 0x3274314813d0066 0x118c14a809b07a2 0x6a407b81931022 0x178c151413f80de) (w 0x55c2ef80010d06 0x5160b884f70352 0xd3c52d868b183d 0x51c03e814514c6))) (q (q (w 0x25020b1c15502be 0x1d4036416f869e 0xb9c15186a90bc6 0x1b637580010d06) (w 0x1d629d81d10511 0x1b60b7806d02ad 0x6a409f815502c6 0x1bdc375814f02be)) (q (w 0x1f1c337877b0f86 0x1f0437f87c90cda 0x51c27b836b0c6a 0x5f40d4806c827f) (w 0x1b60aa814f02be 0x296c105825500cd 0x1b40a28a63069e 0x1f0c375814f02aa)))))))) (q (q (q (q (q (w 0x57c3e4866d0ef6 0xdac31a87c10dfe 0x9a4008814709ee 0x3cc31d849c80db) (w 0x3274314813d023e 0x64c408809b052a 0x46c09f801100da 0x1bdc37f866f0cda)) (q (w 0x1f0c3e087c70f92 0x9a4037836b0c6a 0x29c0a7810d022a 0x16140d4858309ee) (w 0x51c034858b0b12 0x1b60af817d0152 0x1be0ab844502e1 0xbec31482951939))) (q (q (w 0x44c64886328137 0x29e17d802b04a2 0xc1a086c2fb0921 0x45659d8a1b1b4a) (w 0x46e1848d5f0055 0x43408d8115091d 0x1b417d809b021b 0x4ea036c15f0b06)) (q (w 0x1acc192409b830a 0x148428f80f8822b 0x42208dc4f301f3 0x22c014811f88fe) (w 0xa615581570626 0x51c17c80ed05dd 0x240a08109027f 0x47a0a2c14708fe)))) (q (q (q (w 0x22c0a284f3162a 0xa415581570626 0x4fc25381548053 0x5160bf8154827f) (w 0x51c02e836316ea 0x240a0813f02ae 0x4fe054814700da 0x6dc0b1c1dd0345)) (q (w 0xd0c037416f844a 0x5bc2c8801f0462 0x162c2c481a902ae 0x1bac1b78c4d0f92) (w 0x5c45a987c30faa 0x5be5268656803f 0xc720b1c22502c5 0x8c419f81910402))) (q (q (w 0x58c2e685910dba 0x7c15e885102de 0x313452886e50cda 0xdbc3e187c10f92) (w 0x2409f817116a6 0xa40a381a90282 0x16242c580a900da 0x42200fc17d0b0a)) (q (w 0x58e23f813f81fa 0xdbc18982851001 0x14a4165416f82e2 0x2f429f86eb0916) (w 0xba416d801082ef 0x1b40b1801e8347 0x2d3c63a8064803f 0xc1c11f830105e2))))) (q (q (q (q (w 0x148415d8d8d0bfa 0x13cc08d849d0a3e 0x1caa08dc14709ee 0x7c618e841d067e) (w 0x80611182250089 0x1b943bd847703e2 0x1f0c3e086ad0faa 0x46c0a080090f9a)) (q (w 0xa40be81a906c6 0x51c27d84fd09ee 0x11dc100831c8237 0x1f0435687d50dca) (w 0x29fc1b1833b0f86 0xa7c0db82ca83e3 0x8060d483e9008a 0x15bc08983ed0515))) (q (q (w 0x240f8420d864a 0x51c27d84fd02fa 0x23ec20941f182ae 0xa2c02282f10746) (w 0x81c0898117060e 0x8941f4829f0686 0xc4c0be81a90446 0xd0c403411782ae)) (q (w 0x1df408b831d041a 0x55c0be81a90e02 0x1f5423b8200822f 0x83637585bd0d5a) (w 0x5dc16581b70b99 0x5de375850b053e 0x1c3bf87330839 0xb2c18e81b70e06)))) (q (q (q (w 0x85623a84770686 0x107409081150f01 0x14c17387330d52 0x1ab423b8475042a) (w 0x8340bb83e90446 0x7c41b181170dd6 0x13f427d811b02ae 0xa400f84f309ee)) (q (w 0x51c2c585890352 0x7e036817d0152 0xa649a86190c61 0x16f40cd8de10461) (w 0x6a431889850052 0x58c036405382ae 0x17f40d1849c822b 0x1941828291004a))) (w 0x148418082f10a3e 0x2594c6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93090387505633541348417560),(1,13578406981847363199015),(3,1842008533760098308),(4,1053968765165699183),(5,1144031415890853912),(6,76774390477888465258332308),(7,17047617662),(8,13825851550),(9,17114734827),(10,734173611150237787),(11,878288799226093659),(13,17114234932),(14,17716936713),(15,128650914406459),(17,11363577193310118510612),(18,1062976518203285594),(19,229253879095315),(20,1752110270291730494),(21,120959836307546),(22,1765473183786131486),(23,126044611403483112993644568),(24,9371783759038755094610),(25,72845639881614394471497880),(26,7859159751647628026004),(27,25235013758),(28,14094366441082954178654),(29,579412157863798495400436187163),(30,959370086871015577),(31,1459212463857246274),(33,11275534473),(34,36270652577777240387076114),(35,1040453572465483959),(36,107605171150514407843627042),(37,57495702826147462303601497234519375876),(38,100617462079641),(40,129206375243866),(41,7748672804626428641467604775977004),(42,140753260683445),(43,23576193511987594215571486),(44,140203504869563),(45,1080992567657341012),(46,139650057699387),(48,77077728922107769347547311),(50,13691617436),(51,1144017671995867295),(52,131957099790445),(53,120960574726306),(54,128650914406484),(55,11364014103501365280788),(56,222656339492894),(57,9408924961662850998425),(58,13208693008426848862311),(59,128654538793125),(60,1878118146293276713),(61,1612350795918270511),(62,139651869827254),(64,231454445838377),(65,140200014356532),(66,258936621052034888275485404644241101877166087206092804),(67,1148547110213738655),(68,140203504623790),(69,102266796179507),(70,140200014946457),(71,17114734775),(72,69521056885098027919802459),(73,1657386792527847503),(74,210015244574767),(75,13020446739),(77,1004404981955256411),(78,1396149973036474387),(79,918834941445611673),(80,3772978850859858473417522818007102),(81,2089050),(83,4320653411741499490632045710237751),(84,140203436998765),(85,7859186777094421389474),(86,106663500800149),(87,129206240960602),(88,873787398487720084),(90,1387141674135920659),(92,1387141124380139545),(93,2271793298505211346592743616036868),(95,10182981046451145187346),(96,927844889882189994),(97,12766061181414587195418),(98,8855491114249071943764),(99,9482775000999272087739),(100,959373385405841557),(105,1657386792527945775),(106,9408911463510097453218),(107,72846488341756047795757220),(108,1247513591066845202),(110,84566413670210928100669053925373373560404189523419140),(113,1252017190694215698),(114,1035929081647267990),(115,14295597218),(116,1657386792662163501),(119,572008833413980182),(120,106664910143639),(122,14228602938),(124,15503966391),(125,1914091971288031279),(126,1892505),(127,4204036235026891819987046057580164369829085188),(130,52174044726973498320237012163330654212),(132,1736856),(133,1148527318668722326),(134,1053963273379463258),(136,13135477955743474704419),(138,128658363580525),(143,1245269),(146,14228578473),(147,1080992561953177711),(148,29233467226093908707617490221746873898789478137860),(149,66527836299334),(150,102814874558554),(151,131957033582760),(152,9371999958215322099796),(153,4685981960860928368719),(154,7342691438434192638100),(155,9408681746941068206234),(156,264946674236677399775751061508),(157,837756402579759195),(158,121510330589347),(159,1892564),(160,15436021862),(162,100616656322584),(163,17046683768),(164,61150978456977323907733203700626563076),(165,51176981723552188949457153397281144836),(166,126033911165968225795260436),(167,12483231802),(168,873797844385079445),(170,10201530392),(171,12080578612),(172,18482006821439823091943128905249836893707718684069031437418500),(174,7342504655975492619816148031209476),(175,14228062292),(176,9408843880925431537784),(177,1892437),(178,16107110512),(179,17114734779),(180,1630372891680661578),(181,55315034657844536758034526),(183,450648562122293133033993551914),(184,12214796342),(185,122058811130005),(189,117110136447129),(190,15704457322),(191,12282306713),(192,1819486138248028199),(193,17249059056),(196,175930383761439),(197,4169315483214024024068),(202,10805821596),(203,140201558532279),(205,2878034374362090708996),(209,14966702170),(210,856682920299884805994901094404),(212,983045),(213,11275272232),(217,8154420250116736983189),(218,71335294173754012357468323),(220,101717040758936),(221,1396255526421454886),(224,10773132750418941878306),(229,94569275629730),(230,4685896383120682737719),(231,959368437670674581),(233,7859186775444080050325),(234,210015244476447),(235,15772082327),(237,7261382443688894374659302541639684),(240,126033985092572603837014045),(242,65804128296009008342655520523503894567),(243,855784546259771542),(244,1144016572014461048),(245,51509674117993261630999709800844115972),(246,140203907670182),(247,7859159752197920850084),(249,1080992565912174650),(250,93699573259375107755196438),(251,14315177831297999798312),(253,8670965127271878721723),(255,1333094629511577608),(256,3434478110234467685609614438051392757489188882),(258,122056663572631),(259,94907539839257717953232922),(260,7646676417475157932903608860508164),(261,14832804012),(263,139650191523903),(267,7017978670445036409790575547867140),(276,1342130966160039973),(278,11438017253677828890665),(280,1747438439814627332),(281,8892389092256921264297),(283,9408767322481753350302),(285,127005875314841),(287,6715430086732680462484),(291,1860088912900194386),(292,11216124833512066236456),(293,34155032438489284604035076),(294,945824577541351404649922805790),(295,8707921665814081011899),(297,103366643802266),(301,7158151941202637955222),(307,1878117600899850290),(309,2292184664666226738314073799704580),(310,77380661380302879579414648),(311,96725281694003295951323168),(312,1751961284318208030),(316,11476992165),(318,210015244501039),(321,8486321995013232697385),(325,122059347935322),(328,842272647731691668),(330,1745101),(335,1769956437951479812),(336,3136257265096450080786),(338,8486326532155280474265),(339,131955422773452),(348,12765628835850292469837),(349,106663500783767),(351,959375034807500951),(352,25234669652),(356,6641399885817702727721),(358,118790096345335697382801426),(362,15237474520730383605783),(364,6936791018366443921556),(366,129206509461594),(370,1823999633479925764),(374,15771910163),(376,14832738394),(377,572015983460925502),(381,14832803930),(382,122610378825818),(383,220457316237342),(384,14832345178),(386,873801142919979098),(387,122060555894874),(388,122060556288090),(390,927853687049044059),(391,995412079572910171),(392,1144036914724323419),(401,14295400541),(403,120958427177108),(405,121508384383133),(416,828749203123650696),(422,572007184146513958),(434,1396172513025081391),(440,1720444883556589615),(441,210015244214303),(442,14094708658021262049327),(444,959373935094497432),(453,112162938249370),(471,1085480223292858504),(473,96721887799389088274432059),(475,213860246470686),(486,140753260683451),(496,217708537167902),(499,1080991467743789192),(500,215509513912350),(503,34155142983842989261160452),(513,17114652855),(514,1751936541212688388),(524,58488303677172442841576421726959640580),(525,1787965338231652356),(526,896368328881499156793367478314),(528,23891517517),(529,15384967392581902303236),(531,175925820301343),(540,225330175238654026754770034692),(549,17780331217934466373559758122606018564),(550,1769950939722170372),(553,1080991467609555080),(555,824251651280019606),(557,127007888679061),(567,132507057758421),(568,121510263562434),(577,11363577201007169806386),(578,11807303349947760787501),(580,1805979736741134340),(587,120960574922900),(610,3449189),(623,1823994135250616324),(625,104465887043737),(627,17181958366),(640,10182981076688318988309),(642,6287821823397080312320553704947730),(645,1769965786551910404),(646,572007184414973977),(671,3449173),(673,69825900961833),(676,169328750534676),(678,17114587310),(684,139650460467263),(698,4169459615997909983273),(700,846776247359135892),(702,4058747597217511841828),(707,2089167),(714,1058449279075852442),(715,1148548762367156393),(717,8707709982336936681636),(718,122058811130009),(731,13355929156956256428111),(739,132507192090782),(740,1148539415243096220),(742,1769961388371099652),(743,8707822572877443842212),(751,572008835225935925),(753,1787979085415464964),(762,255041340828965974745089818628),(768,1612350796187099206),(769,14094393464879741657182),(770,69827109437495),(783,275403362832066760837184323448685361310642763087495172),(787,1486237360290619461),(797,1053964920901877919),(806,8437762202817418392333456498638852),(809,225328059175747842285173432324),(810,970651380404358284346969915438),(811,25692736060538478311809058),(813,13134568215973757943826),(817,1747458785141817348),(818,1657386792527724585),(819,9372022453122037629098),(821,3514709),(822,3547457),(823,3514721),(826,3252489),(827,1769956439092584452),(828,210561980096565),(832,1148521271623278765),(833,175926021627933),(839,126941195970631135958483012),(846,3252503),(850,3219739),(851,1252017190694215701),(853,28454830130),(854,28253503538),(855,28723265586),(856,3514715),(859,3219749),(860,11031387167450875600930),(866,959374485789884569),(868,1657386792527913007),(869,1157555412134437017),(870,3547433),(872,3219755),(876,3383643),(882,3416379),(885,3449141),(888,3547445),(889,1788045606406217762),(891,3449143),(895,3416411),(898,27985068082),(899,4685936915515315732521),(901,9482621866514494857369),(907,4685954936511364825120),(908,3219787),(911,3318085),(915,959381082926948521),(920,131955623403632),(922,102816485245076),(927,954862088324022309),(928,14094366441083222614110),(932,34156102471249898200514601),(933,227057674706999),(934,71938096822548198619160739),(938,3568263526443546791098777973054083506133753874),(943,1148548761762652311),(944,2892097),(954,132507057496213),(956,3383659),(957,3416427),(959,3481963),(961,1058458075168858268),(962,145690525548574),(963,229253879078947),(969,140753260740795),(970,127557644714179),(973,27716632626),(974,1058449279075770522),(977,169328750534697),(987,544968544220520468),(988,1387155418031357971),(990,4685954936513512489010),(997,210015244476471),(998,1720444883825385534),(999,15772401847),(1000,544968543952085028),(1008,103366442524835),(1012,959381083128357000),(1014,127558852575368),(1017,210015244656687),(1018,1720444882952609847),(1020,93701123002053386583736446),(1022,1396185707164614678),(1023,17613853160288775911932482322849480708),(1024,1720477324451766366),(1026,1720477324451766382),(1028,13355951675504417628234),(1030,210015244501051),(1031,126043651159440680800256004),(1032,1585318752055590937),(1038,229253677768739),(1043,14353287334229588009006),(1044,8539208914063286591853024137355333),(1050,4685981958111276711986),(1052,572019282264178729),(1064,572017632728244265),(1068,94569275646117),(1072,127005875257495),(1139,117111143178393),(1140,13289054361),(1142,8120844338),(1146,1892574),(1152,1387141674270367780),(1153,3383607),(1154,3088695),(1155,4464575970687882510377),(1157,1058463023441027221),(1159,1612350796187099174),(1162,11437445230550093021225),(1164,8121057348),(1165,140203773485279),(1166,140203705983135),(1167,3481959),(1168,2941239),(1169,4058747601066272374822),(1171,66528037658692),(1172,11584834533905444085786),(1174,23892369444),(1178,25636626463),(1180,1630365194897940522),(1184,959370087005331609),(1186,1892502),(1189,17114185881),(1190,1818647),(1192,1228871),(1194,169337273360389),(1198,3383679),(1201,2924853),(1206,210015244476478),(1211,1153061708514517182),(1213,20737310770),(1214,3481897),(1215,4685981960860928294960),(1216,104466155479194),(1218,210015244378174),(1219,1144036913717887150),(1221,3448953),(1224,1657386792662163497),(1225,3137657),(1226,4685968450062046019646),(1230,14765695181),(1234,16175177884),(1235,3416421),(1236,69827109437534),(1237,3416373),(1241,113262516822174),(1242,4685968442364458041376),(1243,140754603008207),(1244,1695894),(1247,1612358493171146790),(1248,1612358493171146822),(1249,2916357),(1251,25703252004),(1254,1333157301674344456),(1256,140754603065531),(1257,3449129),(1264,210015244501047),(1265,195720317820963),(1266,195718774546468),(1267,98966449619093),(1273,140753663336636),(1274,129207381754012),(1276,169328750534692),(1277,1441184320042999840),(1278,175925551824927),(1280,1396149973036736534),(1282,175925887369241),(1283,195720653922372),(1284,572019282264277054),(1286,195720318197837),(1287,195720251088973),(1291,1612358492768493606),(1294,170428262178838),(1295,1612358492768493638),(1298,140203907711196),(1302,8121057316),(1304,1818695),(1306,1720444884228071518),(1308,1657386792662171689),(1309,59377587757097),(1310,140201558532283),(1314,127557309063304),(1317,1414164371814653978),(1318,1612349146650828835),(1320,3449191),(1321,1616862092395864126),(1325,959370086870974617),(1327,140754603040951),(1328,102266796671027),(1329,129757137559733),(1331,129757137698997),(1334,195720317935657),(1336,9371792768990950310058),(1343,210015244632123),(1344,3481969),(1346,140203907670238),(1348,1058448729051619482),(1350,1396185707164639270),(1355,1148520721598955670),(1363,140753260478620),(1365,131957302050973),(1367,11585127268431583174682),(1370,13578415989046484197455),(1371,1818819),(1372,1622111),(1376,1720444883825385566),(1377,1720444883825385563),(1381,13087727769),(1382,1053958868621434964),(1384,1396146124410462255),(1386,169328347856941),(1388,129205368479917),(1389,122608164495519),(1391,175926021685273),(1392,1387155418031472669),(1394,572008835225968695),(1402,1396185707433091094),(1403,139652204839033),(1405,1035949972367810662),(1411,13208440772759499759657),(1417,229254281846834),(1418,14899667097),(1421,1878118146159034404),(1422,1441221703773937689),(1423,959333244640575524),(1424,1878118146159034409),(1428,15503646873),(1437,128657827389637),(1438,140203907522741),(1439,1720444884228071486),(1440,544968544220520489),(1442,14130629349410131820570),(1443,202317723713613),(1445,8154289642427397644424),(1446,116560447348790),(1447,13691756725),(1450,1612349146650714147),(1455,12282175583),(1458,1144016572014116915),(1459,8855473099851636269140),(1460,140754603065503),(1461,810737553594581141),(1463,954852741670437013),(1466,382840057146810393),(1473,1892375),(1476,1441185969578876953),(1477,1441221703706779673),(1484,508965585724809257),(1486,1062180362358285082164988190740),(1487,810733705035440277),(1488,12765570287955625025562),(1490,1720444883556851791),(1495,100065961246871),(1496,179225630400581),(1498,229253677752355),(1500,59379131383858),(1501,178126521458757),(1505,508967238280585257),(1508,8744810636617775857818),(1509,1342104577746755623),(1515,1396149973036736550),(1516,100617462005913),(1519,195720653479981),(1522,23891640325),(1527,1333127614860410916),(1528,132507124949145),(1531,66527701671977),(1532,28253388836),(1534,140203773485214),(1535,210015244656719),(1536,140753260740789),(1537,139650191056955),(1543,17114652846),(1546,14130629349410131845146),(1550,1630365194897940554),(1551,104466155479210),(1552,120960574726297),(1553,631421964218832994419017760942),(1554,195720250826797),(1555,14899667103),(1564,14899470489),(1576,106663500832919),(1587,4685968447312394436646),(1588,306267317199994888),(1590,999899183438823573),(1591,111227816989079286699622452),(1601,104465886945433),(1602,1085498367852232874),(1604,1603450795691753517),(1607,1414163272303042586),(1612,140203907522747),(1614,13691756731),(1620,140753663393973),(1621,828761848581218365),(1622,1441214007326613529),(1623,140753327792309),(1630,8892321538262712098969),(1635,1148547112495603902),(1637,1040440927007817886),(1641,1892535),(1649,140753663074477),(1650,1616838999027367972),(1651,66527836299302),(1656,15638184133),(1659,139648178307193),(1661,102265185853589),(1665,72544035516921255206125680),(1671,9371900854832117121108),(1674,1622039),(1675,13208377722364716572713),(1680,1724948483452756038),(1681,846776247090618516),(1685,837768498012176421),(1690,121508182917277),(1692,115461787773155301506318398),(1695,1144016572014461054),(1697,10182981076687983411221),(1701,1080992568865448047),(1702,128657088520298),(1703,918833841128644764),(1704,544967994062028820),(1713,1080995317913796767),(1715,129205905408183),(1717,106663500767381),(1719,116558635663509),(1721,9408902456310104449197),(1724,8633923006041897058458),(1727,1080963973643755579),(1731,846777347407683748),(1736,122058005766296),(1737,1080962874132111419),(1738,1396172513293557801),(1749,69520392793304724877361301),(1753,120960574726301),(1764,14094393464882962882622),(1770,463915845555773481),(1771,14094267337698205089876),(1775,229253677768757),(1780,846777347407716521),(1787,4169459615995024244768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2109208 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45e27b84730f79 0x15bc20e83ab143d 0x285a08dc3e90e32 0x1b4408d8227033e) (w 0x1df408b836b07d2 0x13f438287710d5a 0x50400487bd09f6 0x1f0c3e6814702fa)) (q (w 0x1b40be858b0d5a 0x51c08a8141003e 0x294c50b41218152 0x319a0bbc1a90bea) (w 0x106c0f2419f89fa 0x1f043bd819f03ba 0x6a40bb84fd0c6e 0x11d423b81170b16))) (q (q (w 0x15bc2248a1e82ef 0x77420d86d31796 0x240a0817d0352 0x319c0a3847508ee) (w 0x1f0c3e08a510ef6 0x162c0bb84fb0c6e 0x240a0801f02fa 0x4840548147022a)) (q (w 0x47c036417780da 0x454004814100ea 0x107203ac0a9028e 0x1cbc5e5856f0892) (w 0x14ec29c841b0da6 0x1dec03a81ab16aa 0x1f343e187c114a2 0x2408b858b0352)))) (q (q (q (w 0x51c00f81150282 0x11d423b817d0152 0x5dc0b8806d0242 0x6f4672853a80eb) (w 0xbd40d5815703a2 0x4240768c8309c6 0x2403a835b041e 0x2a40a381150282)) (q (w 0x9e203ac06d08fe 0x35bc16982d705ee 0x4561a78c1f1302 0x101411383f50add) (w 0x45e17282310dae 0x19c41de801d18d1 0x6f407b83b7008a 0x2f4011848a8243))) (q (q (w 0x1bac3bd811709c2 0x18bc3e187c10a7e 0x6f409085bb09f6 0x320c17a81ab03a2) (w 0x6a415682af01da 0xdb41b5835b0c12 0x2b400b82f08047 0x1dc0d3809f00fe)) (q (w 0x54c16882d304f2 0xd3c17c8c1f1302 0x47c011815714c6 0x51c0be835b041e) (w 0x1dc0334023829e 0x21645ec407f80fe 0xc3c03180ed08ae 0x2c5204fc2d108fe))))) (q (q (q (q (w 0x19412a833505fa 0xd3c168809f05e2 0x26141f4409f8656 0x2c1c0a04117926a) (w 0x1f0c52880fd023f 0x9a41d1844d022e 0x71c0d58a7102a2 0x51c0d481c904aa)) (q (w 0xad415982d305a2 0x94c03b412182e2 0x540a84077866a 0x48403282f1002e) (w 0x65403b8d6f013e 0xb44169832b00fe 0x1b403a802308fe 0x5f42c4858b0152))) (q (q (w 0x53c2c18a63069e 0x2adc182409f803e 0x72c031830f05fa 0x192090c15308fe) (w 0x540e3817785e2 0x724090419582a6 0x13dc60a87ca8243 0x5c4090806505e2)) (q (w 0x54c08984d5028e 0xbe40844121832a 0x11fc03f80770242 0x1fe0a78157069e) (w 0x45e31885bd022d 0x1f0c5288163023d 0x5441d1844d022e 0x153c3f6411f8352)))) (q (q (q (w 0x4865288b070282 0x1f343e580250281 0x6423881210f86 0x6ac15982b5023e) (w 0xbe4181810702e2 0x1cd42c18a6308fe 0x298c04f807f0212 0x11fc0a7814702ae)) (q (w 0x1b400f80750046 0x16242c580690152 0x1c4200cc58302fa 0x2f41a38123029a) (w 0x8c4352850b00a6 0x45c2de819b09ee 0x24d44c286330052 0xa615e81a90c62))) (q (q (w 0x4240bf84230355 0x2fe2029c47f0352 0x14c16180bd0542 0x5c401487c30f82) (w 0x6415482ad055e 0x162c2c485830046 0x1b40be80a9028e 0x18ba00cc075003e)) (q (w 0x7e30484f7168a 0x15a011c2050939 0x58458a402984ea 0x23a41e786c480a7) (w 0x1a60e98daa80af 0x1b66b78b6f1af1 0xc2203ac12d0055 0x4b4183407f80a2)))))) (q (q (q (q (q (w 0x1494291859c813f 0x148c18283348153 0x148c2928304822f 0x149429180aa823f) (w 0x35cc29280e68157 0x56c31441218a9a 0x48e032820b0922 0x18e43a685970a4d)) (q (w 0x86a0a6c54d0c7a 0x33c45cf83db0206 0x6ac0a6849d0936 0x6c1e1817d1732) (w 0x1494090817282a3 0x5940a8814e82a7 0x299c512862100be 0x9741308257193a))) (q (q (w 0x161c18681530c52 0x124424783c30146 0x7ca0a8c2950246 0xc340a981510f6e) (w 0x2cc19c8c9d0036 0x18a453383b90786 0x28c2478a250922 0x149a0a8c2950b0e)) (q (w 0xa742cb814d0456 0x35420a6c6390a9a 0x1043f441538556 0x84a0b0c3cf06f2) (w 0x40c0e181e3053a 0x2e7c6b580411296 0x17c0b0814d093a 0x4dc1dc81f28207)))) (q (q (q (w 0x4044a5801507d6 0x6c5cf815301d6 0x35ac02f80b30146 0x4bc24e849b079e) (w 0xee448c401591ea 0x10c0f783eb0106 0xaf40678b4f038e 0xa542c382a7002a)) (q (w 0x127424d83cf1ad6 0x5647a864b025e 0x32b45028317029d 0x3cc49c8155046e) (w 0x1dec33680cf169e 0x1e3c3cc815702e2 0x28e45e182990aea 0x640a081ab0b46))) (q (q (w 0x161c00a816502fa 0x35ac32588f5052a 0x5624e849b079e 0x361c6368d630ebd) (w 0x40c0e1817b169e 0x126c1e78d6b002a 0x192c15388f5093a 0xb4200ac2950b0e)) (q (w 0x1e541e787e90422 0x40c0a68b4f0392 0x2d3c3f04083852a 0x4041f340eb8192) (w 0x168c13540f3893e 0x6a40be80190282 0x21f403c889e8203 0x40430781530f56))))) (q (q (q (q (w 0x8dc68180f30792 0x161c051847f16d6 0x6c09780b30a1e 0x99430e815080f3) (w 0x1e54075852700f2 0x17c041812f039e 0x1e62c38295054e 0x52041c59f0245)) (q (w 0x72416b807980f2 0x3ae14a8083169e 0x5041ae85a31245 0x3ce158816502fa) (w 0x1ed433686830411 0x40e27c83e88203 0x26a204ec09d017d 0xd5416c40bf89ee))) (q (q (w 0x5364d28182826f 0x171c64241518c4a 0x5861dc852a82a7 0x18a44d280d1092a) (w 0x5540c9839b0672 0x1f0c26280191842 0x18cc0b9c7c90cda 0x5ee0b8836909e6)) (q (w 0x5cc3e58d91060d 0x5ec610817106d2 0x6ac0e485ce82e7 0x242b58851043a) (w 0xd540be80190282 0x251422d803482f7 0xe7c147817b006b 0x11bc1b481550326)))) (q (q (q (w 0x1f043bd820b06aa 0xbec3e587c90cda 0x239a0bdc17102e6 0x131400c817b02c2) (w 0xbec0b887cb0f86 0x574053416182e6 0xe6c0c4814f0322 0xda40d48339069e)) (q (w 0x444025803e814f 0xfcc0c9839f0a56 0xb6201fc3f907ee 0x82c01f8155019e) (w 0x60c053862505f6 0x6431581a908fe 0x20e40d58a0907da 0x1bfc3e186f7098a))) (q (q (w 0x1dec49c87c90cda 0x5c41b48b3f0f82 0x584093816502fa 0x1ac29080ea807f) (w 0x6e43f0404b967a 0x12e312806b0096 0x2d3a053c03f028e 0x30840538111852a)) (q (w 0x15346078c22814f 0x5762c38681147a 0xfcc01d892901b9 0x1dec60e85b71626) (w 0x5f400c81a90dca 0xfba01dc14f06ba 0xe6c28d80df067e 0x1bd43888759143a))))))) (q (q (q (q (q (q (w 0x3cc0ef81dd0076 0x5940c981a90282 0x5c40a7835d0116 0x3ac27385a309e6) (w 0xd40a087490356 0x574045814f06ba 0x28c0be817102aa 0xfc0a38b3d02ca)) (q (w 0x82c1aa824109aa 0x119c3c2403b814e 0x27f433280d3003a 0x1b34336878f0406) (w 0xee4299876d134e 0xa6452d84930362 0x3dc06781370356 0x29c10583550076))) (q (q (w 0x59400c817d02e2 0xee01f8147167a 0x1f2c08980510055 0x1c3c372895d063e) (w 0x53c19c8b1d0e22 0x298c53386290116 0x6cc11f403f82e2 0x1874105823303de)) (q (w 0x2ea053c52500aa 0x2b44383847b03ba 0x22c018834d1626 0xe7c28e8141014e) (w 0x1f043e486f70cda 0x1f2c27b82410f86 0x64c01f82fb0416 0x179c0b881a902aa)))) (q (q (q (w 0x83c0a3803b0b26 0x30c6424031967a 0x8d414886670226 0x53c28e822c807f) (w 0x1f0437b86ff007e 0x1f2c27b81ab0f86 0xbec105861d0e16 0xc40678c2109aa)) (q (w 0x1540b88b3d028e 0x149403540318076 0x242c16b403f8076 0x7240dc40a78a46) (w 0x82c30e80a70156 0xfe01d8055007e 0x1164663835b0291 0x274c18687150f22))) (q (q (w 0x16b40fe858112fa 0x15f40ec85a10b5e 0x6c412a81410786 0xa6452d851d0926) (w 0x186c38582410356 0x308410584ed0c3a 0x60c051803f019e 0xec02a81710352)) (q (w 0x2692018c03102ca 0xee08886291b66 0x153201fc1830c49 0x540d68639051a) (w 0x1244035825904be 0xa542c3859f032e 0xfc3128629002b 0xee088803b0062))))) (q (q (q (q (w 0xf3c4da84630065 0x4f401a85270012 0x64c59e814709ee 0x82c1aa894102aa) (w 0xc401d84d505f6 0xcfc33784188067 0x150c38b89950f8e 0x6a40a080091586)) (q (w 0x13dc0c9817d0032 0x53c01a814706c6 0x2cf42f382410066 0x25046f481ab02aa) (w 0x135417d820b06aa 0x25fa019c0310076 0xbec0be814709ee 0x5946f481ab0532))) (q (q (w 0xc410583550066 0x149a01fc0190076 0x114c522848d0af2 0x161c20182a7025e) (w 0x1ae4a08de90086 0x13b41aa8033007e 0xce018803b0416 0x34058809b0939)) (q (w 0x242c6b380f107a2 0x149417d84ef0a46 0x60c2c98629001b 0xee018803300aa) (w 0x22201fcdb313e9 0x186c030c51d00c2 0xcc02a803b007e 0x33c24b40318062)))) (q (q (q (w 0xc608880308067 0x8fa01dc4f70e81 0xb5c0e382d70392 0xbac00b83308113) (w 0xed424d849f0c76 0x4f40d980c905a2 0x54a053c4ef05f6 0x19c03e8017061a)) (q (w 0x19e56c82350522 0x18a203ec15114c5 0x344055c625029a 0x116c6a580be8177) (w 0x126a061c031001e 0x1e54236801115b6 0x7bc064855b079e 0x19409e81b30b36))) (q (q (w 0x34623780d1052a 0x33dc22d89930075 0xbec061803101a2 0x4bc22940c38176) (w 0xec67b40d188b6 0x1ea44ae82fb014e 0x30c05d845b0c1e 0x2cec18340a78062)) (q (w 0x29c24840bb8056 0xf440c283108187 0x3c424f849d0162 0xf0c16b8089038e) (w 0x30c17d820b0926 0x30e61080a7814e 0x3761ad8c1f0ab1 0xda06fc9c712d9)))))) (q (q (q (q (q (w 0x37c00587f9120a 0xf0c06e82bb128a 0x82c0e384930772 0x9e40d880c305f6) (w 0x33c4a0803d14b6 0x12a01ec0a701ee 0x2cf43128629002a 0x10c0684015807a)) (q (w 0x137a021cb3d1bd2 0x2eec25d847b08f2 0x14ac0e086bb0e3e 0x1bfc0cc8be50a5a) (w 0x1c9c3d580c9134e 0x7bc168860f03f2 0x32bc279858304c6 0x161c03c82a709ce))) (q (q (w 0x1234120804308b6 0x5426a820b09da 0x28c01882bd08fe 0x167a018c03d167a) (w 0x18a424a83c50112 0x10c044820a8087 0xc6018803d167a 0x5410584ed00d5)) (q (w 0x5601e8b3d0062 0xcc31483270b3d 0xd42934031819e 0x82c0e384930786) (w 0x540678a5b0062 0xfc00ac03d167a 0x149429180c88063 0xc41058089002a)))) (q (q (q (w 0xc400a800d0067 0xc430d803300c2 0x4d2006c01500aa 0x26c09d84a102f2) (w 0x19c1e182bb0162 0x13b40c181c70926 0xc417d820b09de 0x33c16b894100aa)) (q (w 0x35ca019c00d002a 0xf0c2c3894b061a 0x82c276861b0926 0x33c01980a30062) (w 0x3600a8055001a 0x3200acd7f116d 0xa449c400d8222 0xc64f380ba8053))) (q (q (w 0x27d43ce805f01cd 0xd445b580e68067 0x12444f3803302b6 0x14408f802a8067) (w 0x5c43a586e68057 0x12a4005403580de 0x3c466584a28017 0x11c28f837b06fa)) (q (w 0x6ac0d880d6807b 0xf201fcb211636 0x109c06c403d8a42 0x7843368099013a) (w 0x1f043e480ef0dee 0x5c401a850d0f86 0xd8c0ab833b1002 0x327201ac4f7029e))))) (q (q (q (q (w 0x60c2c986290056 0x2aa021c2fb079a 0x26742488c9d019a 0x123c0188490808f) (w 0xbec0218031808e 0x2ebc1c5404b801a 0xe4301894517e2 0x21844a24039852a)) (q (w 0x149c565837880a3 0x6bc073805f00a2 0x32740068039065e 0x11c0194039852a) (w 0xd6c2d0803903f6 0x3274006896d0c5e 0x264c02584f7052a 0x3417d80308067))) (q (q (w 0x5c466981408063 0x265201cc9e11582 0x50400481dd0272 0x121406d847b128a) (w 0xaa40778a8d0bbe 0x6a410781710d06 0x13dc0be801902ae 0x127c09e82be808f)) (q (w 0x279c1e884910926 0x8740bf83350182 0x24536856b0356 0x1dec336804719a6) (w 0x1f2426286eb0dee 0x13dc01c87c30f82 0x55c00c817d0062 0xa5464e8033001a)))) (q (q (q (w 0x18cc1ad824e8063 0x5c4154803e8073 0x75c4dc403f82ae 0xe43e0803f0182) (w 0x13dc2c98123046a 0xc41e680430306 0x340198295193a 0xc400581468063)) (q (w 0x33ec61c89e68017 0x1244005800d060e 0x79c034403185f6 0x359c28e85250932) (w 0x434319880106b6 0xbec24783c30922 0x2c4c981a309e6 0x34ac49640318062))) (q (q (w 0x12a4434817f00ae 0x149430787ab134e 0x20044068cd30076 0x34005803109ee) (w 0x149405640319326 0xf0c248810d060e 0x1522019c2fb091e 0x13cc31987c30dd6)) (q (w 0xbec24880b30066 0x55c005814f06c6 0xd2019c00d0062 0x2e2c0d5815502fe) (w 0x1f24375866d0f46 0xcc27b86330f86 0xc40ab814f06c6 0xc6005800d08fe)))))))) (q (q (q (q (q (q (q (w 0xbec07f80fd19ed 0x34fc0fc87fb0922 0x6dc56a800f0bce 0xb1c059814713f2) (w 0xcec01b87ab1356 0x345b2889d1176 0x20a005c00b0062 0xa5464e8c9902ba)) (q (w 0x24841b2403180b2 0xc4005403380f6 0x1a0c56f814a8063 0x22dc45480151b26) (w 0x26ac4aa87b50cda 0x1c143d540158f56 0xde53088ec806b 0x5623f80150c1d))) (q (q (w 0x15b40598d51044d 0xee45dd80d30926 0x6fc23f89270b0a 0x1eac3bd8b1f036e) (w 0xe630787b11502 0x1c6c01c80fd10e1 0x6dc2f184050da6 0x12a400a8b1f0042)) (q (w 0x28c01b847b08f2 0x7b200aca610036 0x172c4db8b691366 0x54005864b12ee) (w 0x34018800b0806 0x6f409440158a3a 0x192c4f983390fa2 0x860518479116e)))) (q (q (q (w 0x168c2db8a4d02b1 0xd940108a070b0a 0x11fc45a889f1166 0x1bfc4d380a308f2) (w 0x2a044d58ad50ef6 0x1ea448187b1123e 0x1402010c7b50cda 0xe445340378322)) (q (w 0x1a6401b89fb04de 0x122436986df0e42 0xb1c0db85e3000e 0x8419d89f90f46) (w 0x11ec23f87b50cda 0x26ac56a80a308f2 0x183c3d589ab12aa 0x54005801b11da))) (q (q (w 0x1e018800d14c2 0x1b2c1868d7301cd 0xa542c385251296 0x8605184a910d2) (w 0x35cc24e8c510021 0xc3407385990242 0x28c14a85870a4a 0x2c00380398a46)) (q (w 0xee21c8c8e800f 0x7cc2c286c90c3d 0x243a01fc8b5116e 0x22dc01f858513c6) (w 0x2a0448f8c25011e 0x1ec44d386ff0ef6 0x22d4459860f0f56 0x146a01fc0a308fe))))) (q (q (q (q (w 0xf8423384f50646 0x109c137839b06be 0x1ecc3da866f0cda 0x183c36f80b30676) (w 0x178c2448699006e 0xb1c23d8479036e 0x26ac3828ad513f2 0x2d0415580a308fe)) (q (w 0xfc01bc01b0676 0x183c3d589ab12aa 0x8452f403f8036 0x54003803f0a46) (w 0xdc006800b0062 0x183c3d589a71386 0x350a003c00d0016 0x67425484890d32))) (q (q (w 0x292c18e847b0232 0x2c4c38289f9058e 0xcec15589ab0dca 0x2e243b08810802b) (w 0x12cc329814b08d2 0xd7419d8479096e 0x11fc3828119023a 0xd7410389ab0352)) (q (w 0xcec05182ab02e2 0x6c0038031029e 0x86372800d0016 0xde54285cb0b2d) (w 0x6ac01b802102c9 0xb140db81bf0f46 0x53c155833b1356 0x2c00d80070062)))) (q (q (q (w 0x860058403001a 0xd7456f80fd02a9 0x84388833b02e2 0x2c00d8031029e) (w 0x2c2018007001a 0x28943ba84908043 0xde32589f304da 0x1dec38285b70075)) (q (w 0x2d1c125403b8dca 0x109c1cc8683156a 0xec38887710f1e 0x3cc01985a303ba) (w 0xcec15581a902ca 0x5f400c835d0282 0x28c0b880370072 0x2c00d8031029e))) (q (q (w 0xde0038021001a 0x202405c80b50271 0x1d8c3b687790de2 0x2dac24983b90a56) (w 0x17c1bc85270332 0xa546fb8083052e 0x6ac02981550326 0x640be8a3b0b46)) (q (w 0x53c19d80a30352 0x34005801b0062 0x59401080370282 0x309c5fe4007800e) (w 0x1c29280d51236 0xdc04780370016 0xd7400a40078016 0x2dbc6b78bc88017)))))) (q (q (q (q (q (w 0x24c0ba8028801b 0x5651a8b3f0b4a 0x52010c4e30229 0x6dc3bd8a8112ba) (w 0x1eac3d887a9037e 0x2b34448860f145a 0xb44181800c8053 0x2302018c34f0e6a)) (q (w 0x262c3be40298052 0xd6c60f821d0ad6 0xd6c010820e806f 0x1e1c00a4039800e) (w 0x169463785f3052e 0x2fdc44240158ef6 0x2a044ae8015112e 0xa43d587b10f52))) (q (q (w 0xb240d540158c1e 0x11200ac01502fa 0x26ac5da87b913ca 0x198c506403b934e) (w 0xfe1f483b7053e 0x10e1cf82490735 0x12ea022c1bd101d 0x122023c4ff0892)) (q (w 0xedc0ed86b5077a 0x240c4a681f48093 0xdd4126404b8f52 0x1464ae890303aa) (w 0x77429b86f305a9 0x2543fe82e107c2 0x144402898503aa 0x375a028c95d1206)))) (q (q (q (w 0x1c12029c1311326 0x1f202ac9ab0906 0xa44614057869e 0x166003813e8053) (w 0x13dc0f9862702d1 0x1c642d28a3514fe 0x2ffc49a87f307d2 0x34e401b802880bf)) (q (w 0x352c00388c1159a 0x29fc2528059001e 0x1c39887a912ba 0xa600780591a96) (w 0x1cc4014805f1169 0x1646a5800714fe 0x25743d5877b001e 0x18c2014c60f0f52))) (q (q (w 0x49400a4037841e 0xdc53f814f0072 0x59409380191b92 0x1c007802900b2) (w 0x2f41a38b9c802b 0x142c0e08bcb0c4e 0x1adc3688719053e 0x6745d8818b0e4a)) (q (w 0x20244c885f301d2 0x14b4300890f0ad6 0x1dec540852b141e 0x1f143e384c514a2) (w 0x4cc00a87c30f82 0x1c0af81650352 0x50400781270032 0x56014817d00b2))))) (q (q (q (q (w 0x2d3c55340298a3a 0xe6600830105e2 0xc041788c9d154d 0x12945b3405f8f26) (w 0x186003800f0052 0x27041e48ab91351 0x183c3d8891f117e 0xa40308731094a)) (q (w 0x502030c007001e 0x59400785ab0a3a 0x802033c01500c2 0x26fc18e8b4704e6) (w 0x2a0423a847717be 0x13143758a510dca 0x1f0c3e087c50d5a 0xd8c53f82ab0676))) (q (q (w 0x1ae178807e80d3 0x327400a8183154d 0x1bc180809e80df 0x55c034814f00d6) (w 0x13dc27d84fd0072 0x540c1800f09e6 0x19c003815f02ca 0x1a601480610282)) (q (w 0x17e00a818300bd 0xd8c5ba81450141 0x55c02f814f03d2 0x15840c1800f0072) (w 0x184003815f002a 0xeac3ff403980d2 0xc0d080470286 0x270424584bb168e)))) (q (q (q (w 0x20a437f8a81137e 0x294262853f14a2 0x1f0c3e087c5003e 0x135c239862f106a) (w 0x158400780690072 0x57c0b281a9002a 0xa40a08067000e 0x4b45e4400380c2)) (q (w 0x1484012834f134a 0x5651882f2801f 0x1ea4481894d15e9 0x129445788a10c1e) (w 0xc003800f01f2 0x7e01e804a801f 0x22bc687823b0765 0x1ed4025801f0cda))) (q (q (w 0x18b400784a50c1e 0x422007c4f3000e 0x18c41b488a1162a 0x1c30787a912ba) (w 0x3e279800f094a 0xd6c1b18021115d 0x4c430288a1002a 0x10a00fc8c1117e)) (q (w 0x86038819b0dc6 0x7a00ac01515f5 0x3c00384f3094a 0x1c40c0811a803f) (w 0x1dec48f836b184a 0x1eac3d88015134e 0xc4c302860f1142 0x4c4029889119ce))))))) (q (q (q (q (q (q (w 0x13f425288c1117e 0x3c00f84f309f6 0x2ca4084400f800e 0x3e27b800e802b) (w 0x1c45f80151141 0x1ea44ae8ac113c2 0x3c0038d4d094a 0xbc46a7400f8c1e)) (q (w 0x348c65e82d10196 0x68a00ac34f0606 0x3c57b401f809a 0x58c0af400f800e) (w 0x5da012c007001e 0x4b46b780570112 0xd3c00a821d066a 0x1ab43bd808b0ad6))) (q (q (w 0x21443e187c10356 0xc0038171006e 0x19e401b4015828e 0x540ab814702e2) (w 0xf246908ac0802b 0x42458a88e909e6 0x38c2138bca8053 0x1a6c3698a0117ae)) (q (w 0x9142e6841b0cae 0x19b4298856b033a 0x120426286f70ef6 0x1f043e4847508ee) (w 0xdc00a88510f86 0x129c014820f02e2 0x6a401281410012 0x5f4003801902be)))) (q (q (q (w 0x15aa004c00f028e 0x113410e86550b7a 0x44c1fc83f7066a 0xd3c15c8ba10976) (w 0x1dec013881d0cde 0x1f1c0a781570dfe 0x18cc57285df0f82 0xc2f3820f02e2)) (q (w 0x11cc0a384f70352 0x56003815f09ae 0x2b0c0ab80810f85 0x6ac594814102d6) (w 0x51c27b801502fe 0x640be80090212 0x10a004c007001e 0x2282007c1930db6))) (q (q (w 0x147400440158f96 0xc041788782804b 0x47c1a78a63066a 0xedc00740298b26) (w 0xdc41b9844f005e 0x22bc6eb87f51b2a 0x1ed44ae89030cda 0xb041b487ab0f52)) (q (w 0x82007c8a1117e 0x25a010c4fb09fa 0x38c145879d015e 0x105c254869f193a) (w 0x13ec27e802105fe 0x863da866d09e6 0x6240d1833904a5 0x149404b85050152))))) (q (q (q (q (w 0x8431a85bf0a46 0xd9417189151912 0x26ac4ae89030cda 0x1ea43da82a9134e) (w 0x22fc16088910f56 0x4242f387e31142 0x1c28e8af70952 0xc0048029023e)) (q (w 0x2d3457b8369094a 0x12940074021800e 0x1c57b851d0042 0x3e00480030bce) (w 0xc1c010c30100c9 0xc0403a402f80d6 0x8d4008806505ba 0x3274198833506fa))) (q (q (w 0xbc401540119512 0x4608f80110057 0x49402e85250549 0x1c457851d0212) (w 0x3e004800f0022 0xbc42c9806b14cd 0x3e252800e806f 0x1bdc35685f50375)) (q (w 0xa3c0da80228073 0x1c4c180839f00ca 0x1ac01c8b4f14ce 0x13cc28a84fb09fa) (w 0x5c410781a90b26 0x53c01281410116 0x51c00180090052 0x3c003815f0212)))) (q (q (q (w 0x43c0c68042807b 0x173418180410dba 0xd940ee80db0356 0x19b40dd8af51b2a) (w 0x2b943e187c90dee 0x179c084803d0c66 0x83c003815f0352 0x940a0808b02e2)) (q (w 0xc0048029029e 0x1aa014c00f028e 0x1654017403d89e6 0x7da017c11f193a) (w 0x29fc13b824304e2 0x1c4c3e1831d0732 0xa0c19d80390e02 0x940a0802f029e))) (q (q (w 0x13cc27d84fd007a 0x6a400480030bce 0x83c003815f028e 0x5c401481570552) (w 0x843144025801e 0x8664e8333046a 0x844c38239022d 0x47c64e879d005e)) (q (w 0xac00480030b26 0x9c3aa40218012 0x24045708485155e 0x1f2437586e50cda) (w 0x18cc0b787c30f82 0x94010814f0676 0x5c401481570552 0x51c0048561041e)))))) (q (q (q (q (q (w 0x86007800702be 0x392012c4f30f9d 0x5546f480ed05f2 0x299c18084a700ca) (w 0x1c0af8593169e 0xc00480210a3a 0x7c01b4027801e 0x18a419c8b1d02aa)) (q (w 0x1f24336802705e2 0xd8c2c980250c66 0x840a38011029e 0x7e00780030012) (w 0x55c5ba8b5f02a9 0xd8c003815f003e 0x240108011029e 0x1f02012c00f028e))) (q (q (w 0x51c1b1863300aa 0x440a7833b0556 0x8400f8157004a 0x24003800f02be) (w 0x264c2528014801f 0x2bdc00780070023 0xf3c12d4015800e 0x261c1c881870942)) (q (w 0x5544c0879d04a6 0x1bfc25f84a70226 0x11cc3e5834f0f82 0x5c40a784f709ae) (w 0x1c00a814702be 0x2bda00ac00f0012 0x11cc2ef40118022 0x57c0b8815709ee)))) (q (q (q (w 0x1ea2008c011028e 0x2d34158860f00a2 0x2bdc18985610bce 0x13dc0e6401f9806) (w 0x7c0a3815f02e2 0x240038011002a 0x392001c00f0006 0x49417c80ed1652)) (q (w 0x4600180070212 0x19d40e8801d03fd 0x22fc2df83e105ea 0x9f41ad889110fe) (w 0x13dc4b684a5017e 0x1ea44be895d03aa 0x494254860f0f62 0x2bdc28e810901da))) (q (q (w 0xc0078009000e 0x744e640158022 0xec33882f50d8e 0x18cc5d2882706b6) (w 0x6f42a1847303aa 0x1f04262880e803b 0x6a40de801d0f86 0x14740bf81410356)) (q (w 0x13dc253815501da 0x540a3815f02ae 0x2400780030022 0xf4c1f14003800e) (w 0x345c33288bf08c6 0xc4006887f020e 0x1c56688c11556 0xd3c16887350772))))) (q (q (q (q (w 0xfac1e9812e8013 0x1b4181810707c6 0x34d42e480630866 0x1cd4168800914c6) (w 0xee40038003069e 0x360b380028013 0x28b429581b10011 0x247c006805b1186)) (q (w 0x1eac3d889a71502 0x1ca004c0070c1e 0x22006c003000e 0x2e0c50e4009894a) (w 0x3d430787a91206 0x187a004c0070012 0x3ec0628a4d01d2 0x22fc02d88c30a56))) (q (q (w 0x247c540877b0dfe 0x1eac4d389c30f62 0x34252800f8c1e 0x353408480030146) (w 0x460038b4d0012 0x19400ac437075d 0x338c18180411696 0x241c325887f1952)) (q (w 0xc05188bf001e 0x12940038d4d0212 0x4407a835d0562 0x260038b4d0012) (w 0x4645f890710fd 0x2a200ec51d0011 0x21c5fe89d1018e 0x2400fc109069e)))) (q (q (q (w 0xe6a004c003000e 0x143c0c680231956 0xc0c0208341021e 0x8425280108043) (w 0xd741588a1d01b6 0x240c336800901ea 0x7430787a90f6a 0x1c0018b4d0212)) (q (w 0x4604681088013 0x2600180070012 0x247200ec4f50205 0x5c6b540219ac6) (w 0xd0406581c500ee 0x1041818d2305a2 0x5942d185750356 0xd3c084800d0042))) (q (q (w 0x6400380030146 0x36004814102fa 0x24e42f88513042d 0x5040d481650b46) (w 0x2d2c00a830e802f 0x135c00b864b1952 0x1dfc08480410606 0x1abc355878d0d62)) (q (w 0x53c0458091048e 0x640be8059001a 0x28c003815f08e6 0x3600481710006) (w 0x7c00640158a3a 0x1ae200bc0070006 0x4141148245033a 0x2ee42968ab5077e))))))))) (q (q (q (q (q (w 0x247c3cd878d0ec6 0x11cc35687010d56 0xe7433b801c8033 0x17ac2f4819b0a36) (w 0x13e425d401f8b5a 0x141e583ab0092 0x7c5268539010a 0x1ec00c858d0b1e)) (q (w 0x1c3c358891f0e02 0x1aac35687630eae 0xd746ea879b0d5e 0x50400b814f0116) (w 0x4c0b284d7002a 0xaf40b8800d0ac2 0x1c0af84730352 0x4400480030146))) (q (q (w 0x2402002c0070006 0x23b2004c1bf068a 0x6c0038b4d0552 0x3d2006c003000a) (w 0xb040b387ab0016 0x3423987e3001e 0x1c02c8d4d169a 0x14001801b0146)) (q (w 0xe541cb81008017 0x74016851b0bee 0x19bc3d88a81053e 0xbb2006c3ef0f66) (w 0x2d1c01682cd0a4a 0x2a043f1800d0b1a 0x230c4d38bdf0f62 0x240c15483650f56)))) (q (q (q (w 0x4aa006c60f0f52 0x28042f680db12a2 0x63c1b389fd0a36 0x1ea448180a309f2) (w 0x1ed433687b30cde 0x119c28d400f8c1e 0x6c15480348023 0x40d240158c1e)) (q (w 0x12bc25984b10842 0xf8400e8010802f 0x64400086f3089a 0x5c007800d009e) (w 0xd9400a847b08f2 0x19bc5ef851d117e 0x269c4d586ff1206 0x183c3d587a90f66))) (q (q (w 0x4c05187e31186 0x129400d82a90952 0xc003800b169a 0x74454b4001800a) (w 0x230c4fc8bef01ea 0x25f4252873f10fe 0x183c3d587b11356 0x424092808f01da)) (q (w 0x1400d80070002 0x258c00440018006 0xaa4133400997be 0x377c0b8400b82e2) (w 0x6c0af80a308e6 0x5fc02281aa801b 0x6a400d89a7001a 0x7aa006c15f0212))))) (q (q (q (q (w 0x122c1f880b70d4e 0x1a7433583bf0d1e 0x1dac262829f0cc6 0xfbc1f483b707c2) (w 0x3e26b8473007e 0xeac3b186d90979 0x38429c864d0cb6 0xb8c2f685ef02da)) (q (w 0x63c1b389fd0a36 0x1bd426b847309f2 0xaa43b887590e22 0xf2468a82e28023) (w 0x146c29c85f7072a 0xfbc00784f50b5a 0x28c26b81a90022 0x1e3c3b887590dea))) (q (q (w 0x2600482a90066 0xaa4004897b15c1 0x28c239801b02e2 0x42c24f40098282) (w 0x6f414c81fd03a2 0x240bf80ed0356 0x59407e800d0d8e 0x57c25381090036)) (q (w 0x1c4428a89fa8013 0xd7419d800b0896 0x5f40b8814f14c2 0x24009808f02ce) (w 0x6a40af847309ae 0x6c05180070002 0x3000a 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  intro h28 h32 h44 h48 h50 h52 h58 h59 h61 h64 h89 h96 h100 h105 h107 h112 h114 h122 h123 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2109208 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3942,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z976 u28 28) u52 52),Z1881,Z2908⟩,⟨⟨(R u71 Z312 71),Z4039,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),(R u44 Z2119 44),Z3380⟩,⟨Z555,Z1411,Z2398,Z3593⟩,⟨(R u71 Z723 71),Z1575,(R Z2750 u125 125),Z3809⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3968,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1017,(R u6 Z1923 6),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z379 1),Z4066,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1202,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3437⟩,⟨(R Z602 u5 5),(R Z1452 u61 61),(R u121 (R u113 Z2529 113) 121),Z3641⟩,⟨(R u1 Z806 1),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2806,Z3839⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3986,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1057,(R u7 Z1962 7),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z450,Z4118,Z450,Z450⟩,Z1275,(R Z2300 u61 61),Z3501⟩,⟨(R u6 Z635 6),Z1486,(R (R Z2620 u49 49) u59 59),Z3706⟩,⟨Z866,(R Z1715 u36 36),Z2824,Z3882⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4014,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1100 70),(R u71 Z2004 71),Z3327⟩,⟨⟨Z486,Z4162,Z486,Z486⟩,(R (R Z1344 u28 28) u59 59),(R u48 Z2342 48),Z3548⟩,⟨Z682,(R u32 Z1537 32),Z2700,Z3764⟩,⟨Z919,(R (R u100 Z1846 100) u108 108),Z2855,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3946,(R u65 Z21 65),(R u65 Z21 65)⟩,Z991,Z1889,(R u57 Z2928 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4045,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),Z2135,Z3386⟩,⟨Z574,Z1421,Z2422,Z3603⟩,⟨(R u71 Z730 71),(R Z1581 u96 96),(R u50 Z2759 50),Z3823⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3972,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1027 u5 5),(R u70 Z1935 70),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z391,Z4073,Z391,Z391⟩,(R u57 Z1220 57),(R u48 (R u44 Z2242 44) 48),Z3446⟩,⟨Z612,Z1457,(R u50 Z2560 50),Z3651⟩,⟨(R u113 (R u65 Z828 65) 113),(R u1 Z1649 1),Z2810,Z3858⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3994,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1071 6),(R u7 Z1971 7),(R u126 Z3291 126)⟩,⟨⟨Z457,Z4134,Z457,Z457⟩,(R (R Z1293 u28 28) u58 58),Z2317,Z3510⟩,⟨(R u6 Z647 6),(R Z1506 u62 62),Z2639,Z3727⟩,⟨Z882,Z1746,Z2836,Z3886⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4018,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1110,(R u48 Z2025 48),Z3335⟩,⟨Z506,Z1353,(R u126 Z2363 126),Z3564⟩,⟨(R u7 Z694 7),(R u32 Z1541 32),(R (R Z2721 u49 49) u61 61),Z3780⟩,⟨Z931,(R (R u100 Z1850 100) u108 108),Z2862,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,Z997,(R Z1900 u69 69),Z3096⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4052,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1168 32),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3410⟩,⟨(R Z579 u108 108),(R Z1427 u96 96),(R Z2432 u112 112),Z3615⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1585 u96 96),(R Z2777 u62 62),Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3978,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1035,(R u70 Z1944 70),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4081,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1229 57),Z2281,Z3467⟩,⟨Z619,(R (R Z1477 u89 89) u125 125),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3668⟩,⟨Z845,(R u113 (R u65 Z1676 65) 113),Z2814,Z3862⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4004,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),(R u71 Z1988 71),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z466,Z4139,Z466,Z466⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2327 u105 105) u125 125),Z3519⟩,⟨(R u70 Z667 70),(R u126 Z1516 126),(R u100 Z2681 100),Z3739⟩,⟨Z898,(R u107 (R u100 Z1777 100) 107),Z2840,Z3904⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4027,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1120 7),(R Z2061 u112 112),Z3351⟩,⟨(R u107 Z516 107),(R (R Z1372 u89 89) u123 123),(R Z2377 u112 112),Z3570⟩,⟨(R u7 Z701 7),Z1549,(R u113 Z2727 113),Z3786⟩,⟨Z942,Z1857,(R (R Z2880 u52 52) u64 64),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3958,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1002,(R u6 Z1909 6),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u1 Z370 1),Z4059,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1181 32),(R u107 Z2214 107),Z3417⟩,⟨Z590,Z1434,(R u48 Z2450 48),Z3620⟩,⟨Z792,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u126 Z2788 126),Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3982,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1045,(R u70 Z1950 70),Z3245⟩,⟨⟨Z433,Z4087,Z433,Z433⟩,(R u57 Z1235 57),Z2294,Z3491⟩,⟨(R Z628 u69 69),Z1481,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3689⟩,⟨Z856,Z1693,Z2819,Z3868⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4008,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1093 70),(R u71 Z1999 71),Z3320⟩,⟨⟨Z473,Z4157,Z473,Z473⟩,(R Z1321 u122 122),(R u48 Z2331 48),Z3531⟩,⟨(R u70 Z674 70),(R Z1528 u96 96),Z2691,Z3759⟩,⟨Z907,(R u100 Z1828 100),Z2849,Z3908⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4032,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1127 7),(R u57 Z2081 57),Z3373⟩,⟨Z528,Z1404,(R u48 Z2386 48),Z3577⟩,⟨(R u71 Z714 71),Z1560,Z2736,Z3801⟩,⟨Z951,Z1869,(R (R Z2885 u52 52) u64 64),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3943,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z977 u28 28) u52 52),Z1883,Z2909⟩,⟨⟨(R u71 Z313 71),Z4042,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),(R u44 Z2121 44),Z3382⟩,⟨Z556,Z1415,(R u107 Z2419 107),Z3594⟩,⟨(R u71 Z726 71),Z1576,Z2753,Z3810⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3969,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1019,(R u6 Z1924 6),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z383 1),Z4068,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1213 u96 96),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3441⟩,⟨(R Z606 u5 5),(R Z1453 u61 61),(R u121 (R u113 Z2531 113) 121),Z3642⟩,⟨(R Z814 u49 49),Z1640,Z2807,Z3840⟩⟩,⟨⟨⟨Z188,Z3987,Z188,Z188⟩,(R u6 Z1060 6),(R u7 Z1965 7),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z451,Z4119,Z451,Z451⟩,Z1277,(R Z2302 u61 61),Z3505⟩,⟨(R u6 Z638 6),Z1487,(R u113 Z2623 113),Z3710⟩,⟨Z872,(R u100 Z1721 100),Z2829,Z3883⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4015,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1102 70),Z2011,Z3328⟩,⟨⟨(R Z496 u43 43),Z4164,(R Z496 u43 43),(R Z496 u43 43)⟩,(R (R Z1345 u28 28) u59 59),Z2360,Z3550⟩,⟨Z686,(R u32 Z1538 32),Z2703,Z3775⟩,⟨Z925,(R (R u100 Z1847 100) u108 108),Z2856,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R u65 Z22 65),(R u65 Z22 65)⟩,Z992,Z1890,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4047,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R Z2142 u58 58),Z3388⟩,⟨(R Z575 u108 108),(R Z1422 u96 96),Z2424,Z3611⟩,⟨(R u71 Z732 71),(R Z1582 u96 96),(R u50 Z2760 50),Z3824⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3973,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1031,(R u70 Z1938 70),Z3211⟩,⟨⟨(R u65 Z396 65),Z4074,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1223 57),(R u44 (R (R Z2247 u36 36) u43 43) 44),Z3452⟩,⟨Z613,Z1462,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3661⟩,⟨(R u65 Z830 65),(R u1 Z1653 1),Z2811,Z3859⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3997,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u6 Z1073 6),(R u7 Z1974 7),(R u126 Z3292 126)⟩,⟨⟨Z459,Z4135,Z459,Z459⟩,(R Z1294 u58 58),(R (R Z2323 u105 105) u125 125),Z3512⟩,⟨(R u6 Z650 6),Z1512,(R Z2645 u123 123),Z3733⟩,⟨(R Z894 u114 114),Z1758,Z2837,Z3898⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4021,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1113 7),(R Z2034 u36 36),Z3337⟩,⟨(R u107 Z507 107),Z1354,(R u126 Z2365 126),Z3566⟩,⟨(R u7 Z695 7),(R u32 Z1543 32),(R (R Z2722 u49 49) u61 61),Z3782⟩,⟨Z933,(R (R u100 Z1851 100) u108 108),Z2863,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,Z998,(R Z1901 u69 69),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4054,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1172 32),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3412⟩,⟨Z580,Z1428,(R u48 (R u44 Z2440 44) 48),Z3616⟩,⟨(R u48 (R u32 Z758 32) 48),(R u32 Z1589 32),(R u126 Z2781 126),Z3829⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3979,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1037,(R u70 Z1946 70),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z421,Z4084,Z421,Z421⟩,(R u57 Z1231 57),Z2283,Z3486⟩,⟨Z622,(R Z1478 u125 125),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3670⟩,⟨Z847,(R u65 Z1679 65),Z2815,Z3863⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4005,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1079,(R u71 Z1991 71),Z3317⟩,⟨⟨Z468,Z4153,Z468,Z468⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2328 u105 105) u125 125),Z3521⟩,⟨(R u70 Z668 70),(R u126 Z1517 126),Z2682,Z3741⟩,⟨Z902,(R u107 (R u100 Z1780 100) 107),Z2841,Z3905⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4028,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1122 7),(R u57 Z2070 57),Z3352⟩,⟨(R u107 Z519 107),(R Z1373 u123 123),Z2382,Z3572⟩,⟨(R u7 Z704 7),Z1550,Z2730,Z3787⟩,⟨Z947,Z1860,(R (R Z2881 u52 52) u64 64),Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3961,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1003,(R u6 Z1912 6),(R u126 Z3198 126)⟩,⟨⟨(R u1 Z373 1),Z4060,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1186,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3424⟩,⟨Z596,Z1436,(R (R u48 Z2459 48) u64 64),Z3632⟩,⟨(R u1 Z795 1),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u126 Z2793 126),Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3983,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1048,(R u70 Z1951 70),Z3246⟩,⟨⟨Z437,Z4089,Z437,Z437⟩,Z1237,(R Z2297 u61 61),Z3495⟩,⟨(R Z630 u69 69),(R u32 Z1482 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3690⟩,⟨(R u50 Z858 50),(R u50 Z1699 50),Z2820,Z3875⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4009,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1095 70),(R u71 Z2000 71),Z3321⟩,⟨⟨Z474,Z4158,Z474,Z474⟩,Z1322,(R u48 Z2333 48),Z3545⟩,⟨(R u70 Z676 70),Z1534,(R u100 Z2692 100),Z3761⟩,⟨Z911,(R u100 Z1829 100),Z2850,Z3909⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4033,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1129 7),(R u57 Z2083 57),Z3375⟩,⟨(R u44 Z534 44),Z1405,(R u48 Z2390 48),Z3579⟩,⟨(R u71 Z717 71),Z1571,(R u113 Z2738 113),Z3803⟩,⟨Z952,(R Z1874 u5 5),Z2886,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3944,(R u1 Z16 1),(R u1 Z16 1)⟩,Z981,Z1884,Z2910⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4043,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),Z2126,Z3384⟩,⟨Z561,Z1416,(R u107 Z2420 107),Z3596⟩,⟨(R u71 Z727 71),Z1578,(R u50 Z2754 50),Z3816⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3970,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1022,(R u6 Z1925 6),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨(R u1 Z385 1),Z4071,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1214 u96 96),(R u48 (R u44 Z2235 44) 48),Z3443⟩,⟨Z609,(R Z1454 u61 61),(R u121 (R u113 Z2532 113) 121),Z3644⟩,⟨(R u65 Z821 65),(R u1 Z1644 1),Z2808,Z3841⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3988,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1063 6),(R u7 Z1967 7),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z453,Z4120,Z453,Z453⟩,(R (R Z1291 u28 28) u58 58),Z2304,Z3508⟩,⟨(R u6 Z641 6),(R u32 Z1492 32),Z2626,Z3712⟩,⟨Z873,(R u100 Z1730 100),Z2834,Z3884⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4016,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1103 70),Z2014,Z3331⟩,⟨⟨Z503,Z4166,Z503,Z503⟩,(R (R Z1346 u28 28) u59 59),(R u126 Z2361 126),Z3555⟩,⟨(R u7 Z688 7),(R u32 Z1539 32),Z2704,Z3776⟩,⟨Z926,(R u100 Z1848 100),Z2857,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3948,(R u65 Z23 65),(R u65 Z23 65)⟩,Z994,Z1892,Z3052⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4048,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,Z2161,Z3390⟩,⟨(R Z577 u108 108),(R Z1423 u96 96),(R u107 Z2425 107),Z3613⟩,⟨Z739,(R Z1583 u96 96),(R u50 Z2765 50),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3974,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1032,(R u70 Z1940 70),Z3231⟩,⟨⟨(R u65 Z399 65),Z4076,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1225 57),Z2276,Z3456⟩,⟨Z616,Z1468,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3663⟩,⟨(R u113 (R u65 Z834 65) 113),(R u1 Z1655 1),Z2812,Z3860⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3998,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1074 6),(R u7 Z1976 7),Z3295⟩,⟨⟨Z460,Z4136,Z460,Z460⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2325 u105 105) u125 125),Z3515⟩,⟨Z656,Z1513,Z2678,Z3735⟩,⟨(R Z895 u114 114),(R (R Z1768 u36 36) u43 43),Z2838,Z3902⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4023,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1116 7),(R u100 Z2043 100),Z3339⟩,⟨(R u107 Z510 107),(R (R Z1370 u89 89) u123 123),(R u126 Z2372 126),Z3568⟩,⟨(R u7 Z697 7),(R u32 Z1544 32),(R (R Z2725 u49 49) u61 61),Z3783⟩,⟨Z935,Z1852,Z2869,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,Z999,(R Z1904 u69 69),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4057,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1174 32),(R (R Z2168 u105 105) u122 122),Z3413⟩,⟨Z584,Z1429,(R u48 (R u44 Z2442 44) 48),Z3617⟩,⟨(R (R Z789 u96 96) u112 112),(R u32 Z1595 32),Z2783,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3980,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1039,(R u70 Z1947 70),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z424,Z4085,Z424,Z424⟩,(R u57 Z1232 57),Z2285,Z3488⟩,⟨Z625,(R (R Z1479 u89 89) u125 125),Z2594,Z3672⟩,⟨(R u50 Z849 50),(R u113 (R u65 Z1682 65) 113),Z2817,Z3864⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4006,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1089 70),(R u71 Z1993 71),Z3318⟩,⟨⟨Z469,Z4154,Z469,Z469⟩,(R (R Z1319 u89 89) u122 122),Z2329,Z3522⟩,⟨(R u70 Z670 70),(R u126 Z1525 126),(R u100 Z2683 100),Z3756⟩,⟨Z903,(R u107 Z1786 107),Z2846,Z3906⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4029,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1124 7),(R u57 Z2072 57),Z3353⟩,⟨Z521,(R (R Z1374 u89 89) u123 123),(R u48 Z2384 48),Z3574⟩,⟨(R u7 Z706 7),Z1552,(R u113 Z2732 113),Z3789⟩,⟨Z948,Z1864,(R Z2883 u64 64),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3962,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1004,(R u6 Z1915 6),(R u126 Z3200 126)⟩,⟨⟨(R u1 Z376 1),Z4062,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1190,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3425⟩,⟨Z599,(R Z1450 u61 61),(R u121 (R u113 Z2525 113) 121),Z3633⟩,⟨(R u1 Z798 1),(R (R u32 Z1611 32) u64 64),(R u126 Z2794 126),Z3835⟩⟩,⟨⟨⟨Z141,Z3984,Z141,Z141⟩,(R Z1051 u69 69),Z1952,Z3247⟩,⟨⟨Z440,Z4114,Z440,Z440⟩,Z1269,Z2298,Z3498⟩,⟨(R Z631 u69 69),(R u32 Z1483 32),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3691⟩,⟨(R u50 Z860 50),(R u50 Z1701 50),Z2821,Z3880⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4010,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1097 70),(R u71 Z2002 71),Z3323⟩,⟨⟨Z477,Z4159,Z477,Z477⟩,Z1336,Z2334,Z3546⟩,⟨(R u70 Z677 70),(R u32 Z1535 32),(R u100 Z2693 100),Z3762⟩,⟨Z913,(R u100 Z1835 100),Z2853,Z3910⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4034,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1130 7),(R Z2086 u43 43),Z3376⟩,⟨(R u44 Z542 44),Z1409,(R u48 Z2392 48),Z3589⟩,⟨(R u71 Z720 71),Z1572,(R u113 Z2739 113),Z3805⟩,⟨(R (R Z973 u28 28) u52 52),(R Z1875 u5 5),Z2896,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3945,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z985,Z1886,Z2911⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4044,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),(R u44 Z2132 44),Z3385⟩,⟨Z567,Z1417,(R u107 Z2421 107),Z3602⟩,⟨(R u71 Z729 71),Z1579,Z2757,Z3817⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3971,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1025 u5 5),Z1926,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R u1 Z386 1),Z4072,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1215 u96 96),(R u48 (R u44 Z2236 44) 48),Z3445⟩,⟨Z610,Z1456,(R (R u113 Z2537 113) u114 114),Z3645⟩,⟨(R u65 Z824 65),(R u1 Z1647 1),Z2809,Z3854⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3993,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1069 6),(R u7 Z1968 7),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z454,Z4122,Z454,Z454⟩,(R (R Z1292 u28 28) u58 58),Z2306,Z3509⟩,⟨(R u6 Z644 6),(R u32 Z1493 32),(R u113 Z2636 113),Z3713⟩,⟨Z876,(R Z1744 u114 114),Z2835,Z3885⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4017,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1105,(R u48 Z2019 48),Z3333⟩,⟨(R u107 Z504 107),(R (R Z1347 u28 28) u59 59),Z2362,Z3563⟩,⟨(R u7 Z691 7),(R u32 Z1540 32),Z2710,Z3778⟩,⟨Z929,(R (R u100 Z1849 100) u108 108),Z2859,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,Z996,Z1895,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4049,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3403⟩,⟨(R Z578 u108 108),(R Z1426 u96 96),(R u107 Z2427 107),Z3614⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1584 u96 96),(R u50 Z2766 50),Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3977,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1034,(R u70 Z1941 70),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u65 Z405 65),Z4079,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1226 57),Z2277,Z3460⟩,⟨Z618,(R (R Z1476 u89 89) u125 125),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3665⟩,⟨(R u113 (R u65 Z837 65) 113),(R u65 Z1673 65),Z2813,Z3861⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4003,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1076 6),(R u7 Z1978 7),(R u126 Z3301 126)⟩,⟨⟨Z463,Z4137,Z463,Z463⟩,Z1307,(R Z2326 u125 125),Z3517⟩,⟨(R u70 Z664 70),(R u126 Z1514 126),(R u100 Z2679 100),Z3737⟩,⟨(R Z896 u114 114),(R u107 (R u100 Z1774 100) 107),Z2839,Z3903⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4026,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1118 7),(R u100 Z2049 100),Z3341⟩,⟨(R u107 Z513 107),(R (R Z1371 u89 89) u123 123),(R u126 Z2374 126),Z3569⟩,⟨(R u7 Z700 7),Z1547,(R (R Z2726 u49 49) u61 61),Z3784⟩,⟨Z939,Z1853,Z2875,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3957,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1000,Z1905,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z368,Z4058,Z368,Z368⟩,(R u32 Z1178 32),(R (R Z2169 u108 108) u122 122),Z3415⟩,⟨Z586,Z1430,(R u48 Z2444 48),Z3619⟩,⟨(R (R Z790 u96 96) u112 112),(R u32 Z1601 32),(R u126 Z2787 126),Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3981,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1041,(R u70 Z1949 70),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z431,Z4086,Z431,Z431⟩,(R u57 Z1234 57),Z2289,Z3489⟩,⟨(R Z627 u69 69),(R (R Z1480 u89 89) u125 125),Z2613,Z3674⟩,⟨(R u50 Z854 50),(R u113 (R u65 Z1685 65) 113),Z2818,Z3866⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4007,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1091 70),(R u71 Z1997 71),Z3319⟩,⟨⟨Z472,Z4155,Z472,Z472⟩,(R (R Z1320 u89 89) u122 122),(R u48 Z2330 48),Z3524⟩,⟨(R u70 Z673 70),(R u126 Z1526 126),(R u100 Z2690 100),Z3758⟩,⟨Z905,(R u107 Z1789 107),Z2847,Z3907⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4031,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1126 7),(R u57 Z2074 57),Z3372⟩,⟨Z527,Z1403,(R u48 Z2385 48),Z3575⟩,⟨Z709,Z1553,(R u113 Z2733 113),Z3792⟩,⟨Z950,Z1866,(R (R Z2884 u52 52) u64 64),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3967,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1013,(R u6 Z1918 6),(R u126 Z3204 126)⟩,⟨⟨(R u1 Z377 1),Z4063,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1196,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3427⟩,⟨(R Z601 u5 5),(R Z1451 u61 61),(R u121 (R u113 Z2528 113) 121),Z3639⟩,⟨(R u1 Z804 1),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2802 u114 114),Z3837⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3985,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1053 u69 69),Z1958,Z3257⟩,⟨⟨Z443,Z4117,Z443,Z443⟩,Z1274,(R Z2299 u61 61),Z3500⟩,⟨Z633,(R u32 Z1484 32),(R (R Z2619 u52 52) u59 59),Z3697⟩,⟨(R u50 Z863 50),(R u50 Z1710 50),Z2823,Z3881⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4013,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1099 70),(R u71 Z2003 71),Z3325⟩,⟨⟨Z480,Z4161,Z480,Z480⟩,Z1339,(R u48 Z2340 48),Z3547⟩,⟨(R u70 Z679 70),(R u32 Z1536 32),(R Z2695 u114 114),Z3763⟩,⟨Z916,(R u100 Z1841 100),Z2854,Z3911⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4037,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),Z2117,Z3378⟩,⟨(R Z548 u28 28),Z1410,Z2396,Z3591⟩,⟨(R u71 Z721 71),Z1573,(R u113 Z2745 113),Z3806⟩,⟨(R (R Z975 u28 28) u52 52),Z1880,Z2907,Z3939⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
