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
private def s2109208 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17046683665) (lf 286725) (lf 286725)) (lf 129204361732267) (lf 7449862223) (lf 17249067257)) (node (node (lf 1695903) (lf 139653681234026) (lf 1695903) (lf 1695903)) (lf 1499299) (lf 122060489179290) (lf 3457321)) (node (lf 828750302635278472) (lf 12685107381) (lf 16712016103) (lf 3490145)) (node (lf 6644129827) (lf 1468216364241534982) (lf 132507192058031) (lf 12080021509))) (node (node (node (lf 303109) (lf 116559507521576) (lf 303109) (lf 303109)) (lf 7315365933) (lf 16174948557) (lf 3482023)) (node (lf 1812127763) (lf 170428463505446) (lf 6376087631) (lf 3522869)) (node (lf 837756402579759250) (lf 69823216705591) (lf 13355938164155175485482) (lf 3441003)) (node (lf 95119098552483) (lf 127556637982856) (lf 62129856716849) (lf 16644087928))) (node (node (node (lf 11342651529) (lf 102266795671606) (lf 11342651529) (lf 11342651529)) (lf 7449468971) (lf 14765695124) (lf 3244303)) (node (lf 46732801187861) (lf 101716973658265) (lf 6376005665) (lf 3473729)) (node (lf 14832345237) (lf 1144019320927797406) (lf 16175177963) (lf 3391859)) (node (lf 100617059377319) (lf 129207314800843) (lf 24831082578) (lf 14630838362))) (node (node (node (lf 1417373) (lf 126458065109076) (lf 1417373) (lf 1417373)) (lf 7583703087) (lf 51133398278171) (lf 3490077)) (node (lf 10671562903) (lf 12685107371) (lf 1603340847549022244) (lf 3178833)) (node (lf 12819095707) (lf 6644392003) (lf 69826572574799) (lf 3359103)) (node (lf 101716705222823) (lf 14832738507) (lf 15839494332) (lf 12214255633)))) (node (node (node (node (lf 1204357) (lf 100065759117336) (lf 1204357) (lf 1204357)) (lf 129205167055019) (lf 13893198023) (lf 141304291852528)) (node (lf 139273) (lf 837769598329962642) (lf 6241869853) (lf 3244331)) (node (lf 32437539397651) (lf 12685058205) (lf 136905372803241) (lf 3391845)) (node (lf 11476983971) (lf 15503843527) (lf 131407411994831) (lf 12482723845))) (node (node (node (lf 1351813) (lf 131952670539816) (lf 1351813) (lf 1351813)) (lf 15906218155) (lf 5704933395) (lf 3178761)) (node (lf 10134659219) (lf 12819308727) (lf 8523603999) (lf 3473719)) (node (lf 1946378261) (lf 69823216672799) (lf 130857723322538) (lf 3309933)) (node (lf 810742502000967812) (lf 43435877294147) (lf 13577312605488510795824) (lf 1187975))) (node (node (node (lf 630801) (lf 128655075131446) (lf 630801) (lf 630801)) (lf 11879702699) (lf 1818822) (lf 3391763)) (node (lf 117110136283283) (lf 833265998702641304) (lf 811075) (lf 3195205)) (node (lf 2214846491) (lf 175926021685296) (lf 15906726061) (lf 3539315)) (node (lf 127005875298467) (lf 1053962173398221003) (lf 17181909224) (lf 16107044871))) (node (node (node (lf 253969) (lf 139652204838996) (lf 253969) (lf 253969)) (lf 91882494582086001678942224) (lf 104575551798932480008470554) (lf 3522851)) (node (lf 12282224791) (lf 105015911211163) (lf 1612349146651181126) (lf 3342675)) (node (lf 14966841503) (lf 111063963566275) (lf 61030076833839) (lf 3473791)) (node (lf 6789194545579406164104) (lf 15906513101) (lf 210015244632126) (lf 14227767313)))) (node (node (node (node (lf 1335431) (lf 126454038577176) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 16040714439) (lf 3219847)) (node (lf 1187977) (lf 169328347742228) (lf 14832853205) (lf 3211569)) (node (lf 10404224882845128286226) (lf 4228341807) (lf 1925227) (lf 3539301)) (node (lf 29139809902627) (lf 15503777987) (lf 140203773452495) (lf 14630469637))) (node (node (node (lf 319495) (lf 102266661453876) (lf 319495) (lf 319495)) (lf 8707709976289488486564) (lf 1744981) (lf 3178765)) (node (lf 1237139) (lf 12819292311) (lf 14967070879) (lf 3440955)) (node (lf 4093878293) (lf 140200551866543) (lf 1941613) (lf 3375473)) (node (lf 30239724216359) (lf 58829979639883) (lf 141303419363561) (lf 11275395112))) (node (node (node (lf 630829) (lf 116560715481146) (lf 630829) (lf 630829)) (lf 12819226795) (lf 14899789974) (lf 3277077)) (node (lf 117110136348821) (lf 33539064422427) (lf 6913024035) (lf 3342663)) (node (lf 2080595991) (lf 175925887369248) (lf 1957999) (lf 3424633)) (node (lf 8486322024707295297670) (lf 7315497035) (lf 140754200363192) (lf 17046683655))) (node (node (node (lf 9961593105864873607174) (lf 136354072559706) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833321) (lf 122610379350219) (lf 3309861)) (node (lf 13745439023113) (lf 4094124085) (lf 130857454854342) (lf 3359067)) (node (lf 270361) (lf 5704884293) (lf 69826438291503) (lf 1089543)) (node (lf 8560118009301034107016) (lf 8707854109071898132676) (lf 1720444884026638398) (lf 15435874321)))) (node (node (node (node (lf 1597603) (lf 139648178307096) (lf 1597603) (lf 1597603)) (lf 4094042157) (lf 62127843434573) (lf 3326211)) (node (lf 1204243) (lf 103915996881045) (lf 14832804045) (lf 3391797)) (node (lf 120409073885339) (lf 4228309023) (lf 61030076801067) (lf 3457383)) (node (lf 3020234789) (lf 15637995657) (lf 9372026984762097385646) (lf 15704342533))) (node (node (node (lf 1368199) (lf 128654940913716) (lf 1368199) (lf 1368199)) (lf 4228259887) (lf 5704818709) (lf 3293453)) (node (lf 29139004465171) (lf 136901614297269) (lf 17114587295) (lf 3350935)) (node (lf 14832345243) (lf 860289795624386718) (lf 7315742765) (lf 3482023)) (node (lf 56628540137507) (lf 129206375243971) (lf 9445818464107209818288) (lf 12482723847))) (node (node (node (lf 1679505) (lf 131953878499386) (lf 1679505) (lf 1679505)) (lf 16040583343) (lf 189124053729304) (lf 3162395)) (node (lf 30238650343447) (lf 1414164371814563866) (lf 7315431461) (lf 3293515)) (node (lf 86441664369572614550798358) (lf 5570601027) (lf 62129856929839) (lf 3539321)) (node (lf 10920688686960707141640) (lf 7315628109) (lf 17181802716) (lf 11274616849))) (node (node (node (lf 1302663) (lf 136354877866086) (lf 1302663) (lf 1302663)) (lf 1532085) (lf 122060556427466) (lf 3309863)) (node (lf 101715094462601) (lf 33539064504349) (lf 130857387475110) (lf 3318163)) (node (lf 2617548835) (lf 14295867589) (lf 132507192090831) (lf 10200743941)) (node (lf 58827831861283) (lf 7449747535) (lf 140754603065566) (lf 16107044881))))) (node (node (node (node (node (lf 286739) (lf 17046839422) (lf 286739) (lf 286739)) (lf 129204227498147) (lf 14027448523) (lf 17249067249)) (node (node (lf 1695919) (lf 136355548954736) (lf 1695919) (lf 1695919)) (lf 1499283) (lf 1810525) (lf 3522857)) (node (lf 828750302635262088) (lf 12685107373) (lf 136904835915945) (lf 3514795)) (node (lf 10699552938607316860963) (lf 1630403) (lf 140203907735759) (lf 12080685108))) (node (node (node (lf 565253) (lf 119858042454056) (lf 565253) (lf 565253)) (lf 11879686315) (lf 1080978823360118928) (lf 3514795)) (node (lf 5570224147) (lf 170428463505430) (lf 8523604059) (lf 3359031)) (node (lf 981871590655615122) (lf 69823216705583) (lf 131407546245323) (lf 3457387)) (node (lf 99517413499043) (lf 127557309087880) (lf 62129722499121) (lf 17046683653))) (node (node (node (lf 6198790635083801870468) (lf 116560447045686) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243495) (lf 14295793812) (lf 3260687)) (node (lf 83418980732527781374738436) (lf 136901614280873) (lf 1585318752055590944) (lf 3522881)) (node (lf 14832607389) (lf 4228358193) (lf 132507057873101) (lf 3424627)) (node (lf 127005338443943) (lf 129207314768067) (lf 2039929) (lf 15435874311))) (node (node (node (lf 1679517) (lf 128657088397396) (lf 1679517) (lf 1679517)) (lf 3288703017) (lf 52232909905947) (lf 3359007)) (node (lf 12282175639) (lf 12685107355) (lf 195720318058532) (lf 3211601)) (node (lf 14966579355) (lf 13356277955) (lf 69826572574767) (lf 3383707)) (node (lf 101716168335497) (lf 15906480331) (lf 2089087) (lf 12215001142)))) (node (node (node (node (lf 1335429) (lf 102264782405656) (lf 1335429) (lf 1335429)) (lf 129205167022243) (lf 14966972619) (lf 3162371)) (node (lf 270353) (lf 1482805) (lf 6241820749) (lf 3260715)) (node (lf 50031738724379) (lf 851282596235411612) (lf 16175145129) (lf 3424613)) (node (lf 1368227) (lf 1892551) (lf 131407411994799) (lf 12483338298))) (node (node (node (lf 1613957) (lf 136350717116456) (lf 1613957) (lf 1613957)) (lf 12685025453) (lf 6107586627) (lf 3211529)) (node (lf 10403094675) (lf 12416639143) (lf 69825364451359) (lf 3522871)) (node (lf 4093878299) (lf 105015911309487) (lf 1071986469458493610) (lf 3342701)) (node (lf 1368103) (lf 50033081294923) (lf 1657386792661942320) (lf 10200743943))) (node (node (node (lf 368645) (lf 131953610063926) (lf 368645) (lf 368645)) (lf 11879702695) (lf 1818774) (lf 3178773)) (node (lf 99516339658901) (lf 1116994424628740264) (lf 811043) (lf 3342661)) (node (lf 2214846487) (lf 175926021685280) (lf 16175177933) (lf 3252619)) (node (lf 127005875364007) (lf 1053962173398212802) (lf 140754200363192) (lf 16107233392))) (node (node (node (lf 385041) (lf 126458467762266) (lf 385041) (lf 385041)) (lf 97318524526761) (lf 12765570287955625000986) (lf 3178789)) (node (lf 6715326495144419672198) (lf 12550758555) (lf 1612349146651181094) (lf 3424597)) (node (lf 1318945) (lf 1613893) (lf 69826438324303) (lf 3506559)) (node (lf 8560081976655523119240) (lf 14832738501) (lf 210015244501054) (lf 14228267092)))) (node (node (node (node (lf 1597575) (lf 128653061865496) (lf 1597575) (lf 1597575)) (lf 3020251173) (lf 16040845519) (lf 3227907)) (node (lf 1319057) (lf 1387141674136010772) (lf 121510733455517) (lf 3244337)) (node (lf 10404368998033204142098) (lf 4228341791) (lf 61030211084363) (lf 3359079)) (node (lf 2751766563) (lf 15503843527) (lf 140203773452463) (lf 14630821978))) (node (node (node (lf 581639) (lf 116560312827956) (lf 581639) (lf 581639)) (lf 1433647) (lf 5704933445) (lf 3195149)) (node (lf 1269907) (lf 105015642742935) (lf 140202699612367) (lf 3473723)) (node (lf 85837127663781805736280084) (lf 140200551866527) (lf 7584194667) (lf 3408241)) (node (lf 56628003282983) (lf 58829979607107) (lf 141303419347177) (lf 12080021511))) (node (node (node (lf 9887797121271134814212) (lf 119859250413626) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452267) (lf 991317) (lf 3211543)) (node (lf 6641530511650192507012) (lf 1414164371881812010) (lf 7181459523) (lf 3162443)) (node (lf 6375596059) (lf 1597507) (lf 62129856929895) (lf 3449251)) (node (lf 1384489) (lf 5436448837) (lf 17248919773) (lf 17046757502))) (node (node (node (lf 1302673) (lf 139652607492186) (lf 1302673) (lf 1302673)) (lf 1080961229026328720) (lf 122610379350171) (lf 3162407)) (node (lf 2214797335) (lf 4094124077) (lf 130857454854310) (lf 3391835)) (node (lf 88521290514576) (lf 11953868503918561476612) (lf 110621361574202983892762670) (lf 1187845)) (node (lf 1400875) (lf 1695823) (lf 141304358887647) (lf 15436226662)))) (node (node (node (node (lf 873787397950718084) (lf 98967321215016) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315267629) (lf 7583965263) (lf 3350935)) (node (lf 1543675923) (lf 846777897163456660) (lf 14832803997) (lf 3424565)) (node (lf 120407194820755) (lf 8523341879) (lf 13355938164705535475786) (lf 3539303)) (node (lf 3557105701) (lf 15638077637) (lf 1974385) (lf 16107044869))) (node (node (node (lf 1630343) (lf 131953475846196) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 12544200348022960848916) (lf 3326221)) (node (lf 46732801122323) (lf 101717107875993) (lf 1144036915530023070) (lf 3375425)) (node (lf 10805813397) (lf 1144019321196298414) (lf 7584194637) (lf 3506545)) (node (lf 56628540203047) (lf 129207314784459) (lf 9445818464106941382832) (lf 14227767303))) (node (node (node (lf 1286277) (lf 136351925076026) (lf 1286277) (lf 1286277)) (lf 8781505959783715651750) (lf 1794139) (lf 3195163)) (node (lf 30238650327059) (lf 12819341499) (lf 195720318304324) (lf 3342667)) (node (lf 10805829783) (lf 6644342851) (lf 69826572574823) (lf 3187075)) (node (lf 1333088032240467976) (lf 100344827939109294114947140) (lf 17181802684) (lf 11275477032))) (node (node (node (lf 1433735) (lf 139653412798566) (lf 1433735) (lf 1433735)) (lf 1482915) (lf 122060556427418) (lf 3375401)) (node (lf 6789122479188201341064) (lf 4094074925) (lf 136905372803303) (lf 3375457)) (node (lf 2885984291) (lf 954875284410613892) (lf 132507192090799) (lf 10201636888)) (node (lf 10994520702001000833058) (lf 5302214727) (lf 140754603065534) (lf 16107315312))))) (node (node (node (node (node (lf 548883) (lf 92369177608216) (lf 548883) (lf 548883)) (lf 129205167038635) (lf 14027448519) (lf 141304358969585)) (node (node (lf 927837191354318982) (lf 139654083887216) (lf 927837191354318982) (lf 927837191354318982)) (lf 1532067) (lf 6241869909) (lf 3162411)) (node (lf 1269787) (lf 12685107357) (lf 15638257833) (lf 3539297)) (node (lf 11476967587) (lf 15503777987) (lf 140203907735727) (lf 12214255621))) (node (node (node (lf 1122437) (lf 126455112319016) (lf 1122437) (lf 1122437)) (lf 11611234469) (lf 6107603027) (lf 3547567)) (node (lf 5570256915) (lf 170427993604118) (lf 6376087583) (lf 3408183)) (node (lf 1286173) (lf 69823216705567) (lf 131407546245291) (lf 3539307)) (node (lf 774711505958748292) (lf 127557309071496) (lf 1657386792662171728) (lf 17046741118))) (node (node (node (lf 237585) (lf 119858981978166) (lf 237585) (lf 237585)) (lf 7449468967) (lf 120960574849172) (lf 3293455)) (node (lf 117108257235091) (lf 136901614280857) (lf 843875) (lf 3547567)) (node (lf 8117414157133615939732) (lf 4228259873) (lf 132507057873069) (lf 3473779)) (node (lf 127005875314855) (lf 981897982156300482) (lf 3080313) (lf 15436144742))) (node (node (node (lf 1679533) (lf 131955623329876) (lf 1679533) (lf 1679533)) (lf 7583703085) (lf 50033349713947) (lf 3522847)) (node (lf 10671546515) (lf 12819325099) (lf 1892455) (lf 3244369)) (node (lf 12819095703) (lf 13624713411) (lf 69826438324327) (lf 3408255)) (node (lf 128105521160359) (lf 14027432133) (lf 69826438225983) (lf 12482723857)))) (node (node (node (node (lf 1597573) (lf 116558433779736) (lf 1597573) (lf 1597573)) (lf 837765199746654370) (lf 16040714443) (lf 3187075)) (node (lf 401425) (lf 169328817643556) (lf 6241820701) (lf 3309867)) (node (lf 50031738740763) (lf 1564735) (lf 16712016041) (lf 3457381)) (node (lf 1400995) (lf 13893165251) (lf 140203773485263) (lf 14227767301))) (node (node (node (lf 73735) (lf 139649252048936) (lf 73735) (lf 73735)) (lf 12684992677) (lf 6107586579) (lf 3227913)) (node (lf 1220755) (lf 12416639127) (lf 14967070927) (lf 3359035)) (node (lf 2214830101) (lf 105015911309471) (lf 129758144315562) (lf 3285391)) (node (lf 30239321546787) (lf 50032947060803) (lf 1657386792527724592) (lf 10201653272))) (node (node (node (lf 368669) (lf 136351656640566) (lf 368669) (lf 368669)) (lf 12819243183) (lf 1622166) (lf 3195157)) (node (lf 117108525703317) (lf 1116994424628641944) (lf 7181492323) (lf 3211591)) (node (lf 4228128799) (lf 1441185969645944864) (lf 16175177901) (lf 3375481)) (node (lf 6715398561535624495238) (lf 1679437) (lf 17181909176) (lf 16643981319))) (node (node (node (lf 647185) (lf 128657491050586) (lf 647185) (lf 647185)) (lf 132503030849709) (lf 12765570287955624935450) (lf 3195173)) (node (lf 1253401) (lf 855787295844155546) (lf 1612345298024710182) (lf 3490133)) (node (lf 270367) (lf 5167947843) (lf 69826438324271) (lf 3539327)) (node (lf 8560118005452542083208) (lf 15906480325) (lf 1720444884026638398) (lf 14630469649)))) (node (node (node (node (lf 1335443) (lf 131951596797976) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 8781650092566125297862) (lf 3260675)) (node (lf 1450129) (lf 1387141674136010772) (lf 14832853197) (lf 3260721)) (node (lf 120407194837147) (lf 8523341883) (lf 61030211084331) (lf 3408231)) (node (lf 3557072931) (lf 15637995717) (lf 8855513644349823500462) (lf 15435874309))) (node (node (node (lf 1122439) (lf 119858847760436) (lf 1122439) (lf 1122439)) (lf 3288719403) (lf 5704933397) (lf 3244301)) (node (lf 1220629) (lf 855785096552431766) (lf 140202699612319) (lf 3522875)) (node (lf 10537361557) (lf 140200551833775) (lf 62129722712109) (lf 3441009)) (node (lf 56628540153895) (lf 12175256455500821782594) (lf 9445818464107210014896) (lf 12080701492))) (node (node (node (lf 1286289) (lf 126456320278586) (lf 1286289) (lf 1286289)) (lf 12819226791) (lf 696345) (lf 3227927)) (node (lf 7822230220957683957892) (lf 1414164371881811994) (lf 7315677221) (lf 3195211)) (node (lf 6375596055) (lf 4765294659) (lf 69826572574827) (lf 3473785)) (node (lf 26940786663461) (lf 6241755205) (lf 17248919741) (lf 10200743953))) (node (node (node (lf 1433745) (lf 128658296356966) (lf 1433745) (lf 1433745)) (lf 1080961229026295952) (lf 121510733373595) (lf 3211559)) (node (lf 1677893641) (lf 4094124061) (lf 127558852591782) (lf 3440987)) (node (lf 88521290481808) (lf 14295802051) (lf 132507192090855) (lf 1089553)) (node (lf 58827831877675) (lf 5436465223) (lf 141304358887615) (lf 15704342545)))) (node (node (node (node (lf 73733) (lf 100066832859176) (lf 73733) (lf 73733)) (lf 4094009381) (lf 7583965261) (lf 3416479)) (node (lf 1812111379) (lf 1499191) (lf 995415378645057692) (lf 3473717)) (node (lf 120409073901723) (lf 8523341871) (lf 13355938164705535475754) (lf 3359083)) (node (lf 3557138469) (lf 15637979273) (lf 62129856946257) (lf 16107217008))) (node (node (node (lf 1122313) (lf 136351522422836) (lf 1122313) (lf 1122313)) (lf 3154468903) (lf 121510330671253) (lf 3162383)) (node (lf 29139004497941) (lf 136901614297257) (lf 778321) (lf 3408193)) (node (lf 14832378013) (lf 1144019321196298398) (lf 7584194605) (lf 3539313)) (node (lf 88858040197222780681601030) (lf 120410416439491) (lf 9445818463007429755056) (lf 14228185172))) (node (node (node (lf 1417349) (lf 139650460008506) (lf 1417349) (lf 1417349)) (lf 1450033) (lf 52233044189267) (lf 3244315)) (node (lf 10256524826167014998022) (lf 105016045559979) (lf 195720318304292) (lf 3391821)) (node (lf 14966595743) (lf 5033746499) (lf 62129856897103) (lf 3219847)) (node (lf 1333091880732508168) (lf 14027432139) (lf 17181671612) (lf 12080021521))) (node (node (node (lf 1695879) (lf 131957099724906) (lf 1695879) (lf 1695879)) (lf 1482899) (lf 999920078253801626) (lf 3408169)) (node (lf 720660063086346376) (lf 4094074909) (lf 16175145191) (lf 3408225)) (node (lf 2886000675) (lf 1630279) (lf 140203907735783) (lf 11274616837)) (node (lf 10994736874783114616866) (lf 6375989319) (lf 140754602934462) (lf 16643981329))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 98966247473176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204361715875) (lf 14966989007) (lf 17249018097)) (node (node (lf 1187857) (lf 139654620758136) (lf 1187857) (lf 1187857)) (lf 1532051) (lf 6241869901) (lf 3195179)) (node (lf 50029859676187) (lf 12685058221) (lf 16712081641) (lf 3375461)) (node (lf 1351843) (lf 1695943) (lf 140203773485287) (lf 12214902838))) (node (node (node (lf 1220741) (lf 128654135607336) (lf 1220741) (lf 1220741)) (lf 12684992683) (lf 5704933443) (lf 3383707)) (node (lf 10109185061857406386195) (lf 1396149973036613654) (lf 8523604047) (lf 3424567)) (node (lf 2214830107) (lf 69823216672815) (lf 130857723322570) (lf 3178861)) (node (lf 810740302977712260) (lf 1663051) (lf 1657386792662171696) (lf 1187847))) (node (node (node (lf 368657) (lf 126456051843126) (lf 368657) (lf 368657)) (lf 7449600047) (lf 14966907031) (lf 3326223)) (node (lf 117108525670547) (lf 136901614182553) (lf 876643) (lf 3178821)) (node (lf 1302559) (lf 4094042145) (lf 15906726093) (lf 3506547)) (node (lf 100617059360931) (lf 1053955576194228418) (lf 141303956185273) (lf 15704342535))) (node (node (node (lf 918828892453732484) (lf 136353669906516) (lf 918828892453732484) (lf 918828892453732484)) (lf 7583703081) (lf 12765570287955625001034) (lf 3457315)) (node (lf 12282159251) (lf 12819325083) (lf 61029808365607) (lf 3162451)) (node (lf 14966579351) (lf 13624729795) (lf 61030076833871) (lf 3441023)) (node (lf 101716705222793) (lf 14832771277) (lf 210015244632158) (lf 12483436602)))) (node (node (node (node (lf 1204359) (lf 119856968712216) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 14966972615) (lf 3195139)) (node (lf 663569) (lf 169328817643540) (lf 121510733455565) (lf 3178801)) (node (lf 50031738707987) (lf 4228341815) (lf 1117024664621465768) (lf 3506533)) (node (lf 1351717) (lf 127007486173379) (lf 140203773485231) (lf 14228168788))) (node (node (node (lf 188423) (lf 100067638165556) (lf 188423) (lf 188423)) (lf 15906349229) (lf 12470404363979179180050) (lf 3326217)) (node (lf 10403111059) (lf 105015777091735) (lf 17114587355) (lf 3391803)) (node (lf 4093911069) (lf 140200551866551) (lf 130857655943338) (lf 3342703)) (node (lf 56627600613411) (lf 58829979623499) (lf 132507192107241) (lf 11274616839))) (node (node (node (lf 630813) (lf 139650191573046) (lf 630813) (lf 630813)) (lf 11745452199) (lf 14899789974) (lf 3227925)) (node (lf 117110136316053) (lf 1531963) (lf 6913024067) (lf 3227975)) (node (lf 6375612447) (lf 175926021586976) (lf 1080994218401956012) (lf 3408249)) (node (lf 8486285992611741450374) (lf 5167996997) (lf 16712007864) (lf 16644104312))) (node (node (node (lf 647215) (lf 131956025983066) (lf 647215) (lf 647215)) (lf 132503030849705) (lf 12765570287405265141786) (lf 3227941)) (node (lf 18143619768341) (lf 1548349) (lf 1612349146650951718) (lf 3227993)) (node (lf 270365) (lf 5704818755) (lf 69826438291535) (lf 1105925)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 1720444884026638398) (lf 14630920282)))) (node (node (node (node (lf 1597587) (lf 136349643374616) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 1712209) (lf 3293443)) (node (lf 1712273) (lf 12685090997) (lf 14832853149) (lf 3375413)) (node (lf 120407060603027) (lf 4228309039) (lf 59930564976683) (lf 3424615)) (node (lf 29140078370853) (lf 13356277897) (lf 9372026984762365821102) (lf 15436128358))) (node (node (node (lf 1237127) (lf 126455917625396) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 46734814781461) (lf 3260685)) (node (lf 29138736029715) (lf 101717107974297) (lf 17114587343) (lf 3277117)) (node (lf 12684861595) (lf 140200551833759) (lf 7315742797) (lf 3457393)) (node (lf 56628003266595) (lf 129206509478091) (lf 8892402629997261095088) (lf 12214255623))) (node (node (node (lf 1417361) (lf 128655343566906) (lf 1417361) (lf 1417361)) (lf 16040452263) (lf 991257) (lf 3277079)) (node (lf 1237015) (lf 1414163272302936090) (lf 6644342821) (lf 3244363)) (node (lf 6375858207) (lf 5033730115) (lf 62129856929871) (lf 3506553)) (node (lf 1333091880732508196) (lf 7315497029) (lf 17248788669) (lf 10201735192))) (node (node (node (lf 1695889) (lf 131956831289446) (lf 1695889) (lf 1695889)) (lf 1499317) (lf 122610245001371) (lf 3227943)) (node (lf 101715094462613) (lf 33539064504365) (lf 1071984270166769830) (lf 3490139)) (node (lf 1335331) (lf 117111747289283) (lf 140203907735787) (lf 1187973)) (node (lf 58827831894059) (lf 6376005711) (lf 141304358756543) (lf 15704662122)))) (node (node (node (node (lf 172037) (lf 102265856147496) (lf 172037) (lf 172037)) (lf 7315234853) (lf 12396716465226540220432) (lf 3449251)) (node (lf 5570207763) (lf 34638307581975) (lf 1826911) (lf 3506485)) (node (lf 120409073868947) (lf 8523341855) (lf 13355929156955920744490) (lf 3391851)) (node (lf 88253503491431971867082756) (lf 114362498449544) (lf 62129856946225) (lf 16643981317))) (node (node (node (lf 9739988966106397196292) (lf 139650057355316) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228243499) (lf 14765695172) (lf 3211535)) (node (lf 46732801155093) (lf 136901614297241) (lf 778273) (lf 3440961)) (node (lf 12684861589) (lf 1144019321196232862) (lf 13429734148749316948012) (lf 3359091)) (node (lf 96218610196643) (lf 129206509461699) (lf 811091) (lf 14630469639))) (node (node (node (lf 1679493) (lf 119860995244116) (lf 1679493) (lf 1679493)) (lf 3288719401) (lf 51133398278219) (lf 3277083)) (node (lf 10268893331) (lf 105016045559963) (lf 195719646969892) (lf 3440973)) (node (lf 10671579287) (lf 5570617411) (lf 62129856897071) (lf 3416479)) (node (lf 1333091880732491784) (lf 13758980293) (lf 140753327849660) (lf 12080783412))) (node (node (node (lf 1433759) (lf 136355146301546) (lf 1433759) (lf 1433759)) (lf 1532087) (lf 120960977551514) (lf 3424553)) (node (lf 828746454143238280) (lf 11658617006051033448476) (lf 132506789404841) (lf 3473761)) (node (lf 6644097059) (lf 56630151012419) (lf 132507192058063) (lf 11275378728)) (node (lf 102816082665643) (lf 7449731143) (lf 140203706269886) (lf 16644186232))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d4090807300cd 0x110a444c0270156 0x38c226488b819e 0x223e1b28526911b) (w 0x171439f87630e99 0x18fc03848918b82 0x183c3ae863e9127 0x6ec44ac00700e2)) (q (w 0xe2c22448978372 0x226e19085e89133 0xf0444ec4b308f1 0x15242a38066913f) (w 0x228e3b186a29143 0x229e15088a58e9a 0x14c305875b0c61 0x14b2455c0071153))) (q (q (w 0x182c00348ad8786 0x22be30680bb0c17 0x18ca458c55309d5 0x18fc319c0530c22) (w 0x163c2c680849167 0x8bc1f18066916b 0x6a45bc5290a5e 0x228245cc285050e)) (q (w 0x125403348bb860a 0x1c0ce88a8917b 0x22fe0da82a09153 0x11ea460c6210e19) (w 0x2d414848c3823e 0xccc25c85fe918b 0x232639c8718918f 0xa8427588cb8d52)))) (q (q (q (w 0x233e3af874e919b 0x180c2fc48d18e12 0xbb246ac58311a7 0xb8c23d41ff83fe) (w 0x23661f185d891af 0x1c4c46dc7630cf5 0x148246fc1d711bb 0x96404248e1898e)) (q (w 0x1c763b1871c91c7 0x239626385330a39 0x238a473c20b0a5d 0x8d40fd48e38822) (w 0xd2c07782a291d3 0x1a5c35d86a7051e 0x1d843b386270c3e 0x183c264800691d7))) (q (q (w 0xf8446c46118c22 0x23b626284dc91b3 0x1a5c477c7630e25 0x23c60da829109da) (w 0x197c345c72d0d15 0x23d61c5844c91e7 0x1a6247bc4250f19 0x15f42dd48cf919e)) (q (w 0x1b3e3a586ce91f3 0x1d9a47dc38b09e9 0x1c2426f48fd8ea6 0x24061be844c91ff) (w 0x240e010801f0521 0x19da356c6270d59 0xa0400d46778e96 0x131426f49058506))))) (q (q (q (q (w 0x24262578450920f 0x242e3a887530e69 0x1d34486c7630ec1 0x1a72488c5e9121f) (w 0xb0c2e749139182 0x23fe30e88fe922b 0xa42311c6230dd9 0x1d3c376c75f0d32)) (q (w 0x1a8631286a0922f 0x17aa48cc55109e5 0x187438a491b8946 0x247e4518696923b) (w 0x1cfa47fc8ff0cf9 0x24862e086970ec6 0x1b02491c6210d01 0x1cc42d349258c42))) (q (q (w 0x17aa493c7610c4e 0x24a634b86270ec2 0x13ec3cd492b8522 0x6d40ef879504ce) (w 0x196a496c021003a 0x44c31f865b8eba 0x10042f4463f80e2 0x5a41a0492f8bd6)) (q (w 0x24ce22b879e9263 0x143448a49358c02 0x187c3a885c4926f 0x14340da877c9273) (w 0x1d4c35f493b8f2a 0x1d342e2493d8ea2 0x1d844a0c627127f 0x19624a2c5e91287)))) (q (q (q (w 0x250c2f546598eb6 0x1d4630f8750928f 0x172449dc8f51275 0x1a8c3b186ba9293) (w 0x25361bc843e9297 0x1d9c30f86a70541 0x112c24f894f8bd6 0x17224a8c9350f46)) (q (w 0x24941a749538a0e 0x1df40ed82670d02 0x1724283850d0f36 0x115c3cf8021003a) (w 0x25562ad85e8924b 0x24424abc8fd0bd1 0x19a488c5c50ab6 0x1d7c38449598a9a))) (q (q (w 0x25764a185e692b7 0x17124afc75f0d31 0x257c35e4917922e 0x258e15c85cc92c3) (w 0x17224b2c37d09d1 0x954042496789f6 0x179c48686fa92d3 0x25b61c584f092d7)) (q (w 0x25be25b85910bf1 0x77a4b8c95b0cf9 0x1e5413384c511fe 0x141c280877d0f36) (w 0x742e685c9057a 0x13aa47fc0230042 0x13b24b9c4c50ab6 0x13142744975898a)))))) (q (q (q (q (q (w 0x25624bcc55b12ef 0x8448349598a96 0x129c2f7497b8046 0x189c38384de92fb) (w 0x156c26285e90ec2 0x1424281879b0f2a 0x25fe0118021122a 0x25fc3be81b512a1)) (q (w 0x254447a879492a3 0x112c24f892a92a3 0x24ae3c08021003e 0x24d43d1495192a2) (w 0x13b24a8c951126b 0x7413381d911ba 0xc6c49a41d98042 0x249246ec0d712a2))) (q (q (w 0x3ce07980d71292 0x17240ec850d0ef9 0x1e6c266844d06fa 0x21445a85850f32) (w 0x17ec3ca84b9096e 0xc6c3d188f50bfa 0x2374079830d053e 0x3ce06b87730ede)) (q (w 0xaf40ecc50d0b9d 0x24d413b892a8edf 0xc5413f8788916b 0x1e1406b88b5126a) (w 0x243438348b581e6 0x24963a9867e91bb 0x23fa495c56f0bcd 0x3ce0798785116a)))) (q (q (q (w 0x25d2341c6250d05 0x22d649f86270e26 0x25ea079c0f31265 0x25ec3ca48ff92e2) (w 0x1c430d86469267 0x76c47f87948c37 0x23fe25f834e8c8f 0x24ec28086470ef9)) (q (w 0x35c010801d126e 0x3cc3bc82c50b9e 0x191c13b87848c8f 0x23be47787068c8f) (w 0x76a49ac2c50b9d 0xb142e6492d925a 0x24fe18d85ea9277 0x127c49f86010f45))) (q (q (w 0x1a5c31387610896 0x7c15f87850522 0x191c3c080d70042 0xa424a4c0f30ef2) (w 0x25ec38686210d3a 0x8400f85010f2a 0x252432387810b9e 0x1d7c33e49498f3e)) (q (w 0x8400e892c92a3 0x1a6430e867d0b92 0xb1c3c2877d0522 0x1734010801f057e) (w 0x3cc3bc86470f02 0x1712079c79f1292 0x17a2323c61d0e9e 0x6ac27c492d8636))))) (q (q (q (q (w 0x191e32386989293 0x18844bfc7550b89 0x254434c46818d02 0xe261c484f092a3) (w 0xdea45ec4971179 0x2c4075498187d6 0x21e42ba887e9307 0x25624c2c4c5098e)) (q (w 0x261e2ee85db0936 0x26261b283df06f5 0x17b2369c75b0da5 0xebc45545ed862a) (w 0x119c085810f0766 0x262e0fa81f908d6 0x14a305c60d0c15 0x1414278460d8c62))) (q (q (w 0x25430188f88c63 0xbc414648f9812e 0x263e178834a931b 0xd3a05ec0bd051d) (w 0x24b24c8c16d0632 0xf441da49938aca 0x1c21e8c5210a3a 0x5c41a848b39166)) (q (w 0x183e3ae860e932b 0x265e263853309b5 0xa844ccc9570d4d 0x14dc1b884da9337) (w 0x9f400d499d898e 0x14c42f0499f84f6 0x268e1b584449343 0x13aa4d2c30f0545)))) (q (q (q (w 0x7542d349a78aca 0x26ae2b284e89353 0x189c4d6c70709b9 0x189436149af8ec2) (w 0x1b0e3b6834b0c4b 0x176a4d8c6030bb1 0xc5448d49b38c06 0x26de1e38480936b)) (q (w 0x13724dcc4c709b9 0x26ee3a7861d0e12 0x26be2aa89af0bcd 0x17824dec1c909f1) (w 0x1d8c34b49bf85de 0x131c29989ae9383 0x270e2aa85e6935f 0x169a4e2c55109d1))) (q (q (w 0xb0c3ed89c784ce 0x15dc2a085b89393 0xce24e5c097012a 0x1d4039830112c6) (w 0xb740c6820c939b 0x15c2fd85db0a52 0xae43f149cf80ea 0x274e17887e693a3)) (q (w 0x7724eac19b0521 0x1cfc2e049d784ce 0xbc416a473f8c4e 0x13140dc84ea93b3) (w 0x2776071810093b7 0x1d9c4efc7530e2d 0x1a9e3a986a693c3 0xc6c4a749e38ece))))))) (q (q (q (q (q (q (w 0x13ac48e8740929f 0x13aa48ec1b50b82 0x1f6c26289e5836a 0x2fc14849e78a1a) (w 0x7ac3eb818f13d3 0x6ac0da87db058e 0x17143ff89e7129e 0x1d3434b80950122)) (q (w 0x187c38b87610c4e 0x27ae2ad85e70ece 0xb144f6c4550fad 0x27bc2e287fe93df) (w 0x189c3a689eb0fbe 0x27ae2ad85e70ec2 0x114c3ff89e70b9d 0x1d9c30f871713d6))) (q (q (w 0xe8a4f5c55b0bce 0x25c048838b0a02 0x27ac4f8c7f313df 0x27ce22987fe93d7) (w 0x14c426d49eb93d6 0x1fac24f89ea93eb 0x25941d149eb9006 0x27e604b809113ef)) (q (w 0x1f6c29989a9135d 0x1c5c4fc850d09d6 0x1d9c313861f0e62 0x156c26685e70ec2) (w 0x14bc13f820c9353 0x26be03a80570032 0x1c5c30f87670bcd 0xe7c1be84e90c3f)))) (q (q (q (w 0x1fdc26289af06f6 0x1fcc2cc855b1352 0x1d402c877713de 0x127c04b809100ee) (w 0x1fac4f988030b36 0x127423889eb0fc6 0x254a4d4c05900aa 0x114c3ff89af8c0e)) (q (w 0x27ce27d85ba93d7 0x27e604b80950c0e 0x2542dd85d30b6d 0x141c3ff49fb812e) (w 0x26a44f587fa93fb 0x12bc24e49a98fd6 0x26a602c80551352 0x110a4f5c19b11d9))) (q (q (w 0x180c4a949ff86d6 0xb2c06782cc9403 0xdac22182a90a16 0x1d3c30e870909b6) (w 0x14c42d785c50bf6 0x1c4c4fb42a98ffe 0x1fcc2e2874d0c4e 0xaa44fd88f90aa2)) (q (w 0x131c4d480970122 0x1ffc30189cb0fee 0x10f41cf42a99402 0xb360808103088e) (w 0x24415484570fae 0x28043ff80970126 0x22343f142a99352 0x13ac27481b506fa))))) (q (q (q (q (w 0x17143a686270e26 0x115c3eb850b0fb6 0x1fcc3fb89fd099a 0x16f42dc85510afa) (w 0x25430189cb0552 0x15442fd42a9812e 0x13ac384c30d0b7b 0x272e35187130542)) (q (w 0x27de18685bd0b4d 0x27124fdc0b513fd 0x1fdc1cf89cf06fa 0x137c298853306d6) (w 0x25c048819b13d6 0x189c38984c50c02 0x1a74310870d0d2e 0x99c384834e8c43))) (q (q (w 0x1f5c3f1817113ce 0x18843ef893b0572 0x189c30e87130d7a 0x188630086970d32) (w 0x1d403982790671 0x1c3630085cd0572 0x271617785310bb5 0x1aec39883511392)) (q (w 0x154427587130c4e 0x6d4133870d0bf6 0xae43eb87e302e2 0x18042e687fb1276) (w 0x9fc3f3470d898a 0xb2414682f11393 0x272a4e7c7df01da 0x1f8c0da81d711b6)))) (q (q (q (w 0x99c4e787d7057e 0x1fcc3fd81d30c02 0x188438687df0336 0x17242e687fb098a) (w 0x2402310c7f30c02 0x27bc310470d81ae 0x188428687da8c43 0x1f9a310c6010b92)) (q (w 0x154c17887f711ce 0x1fec26284e90aa2 0x1f7c00d828f0fe6 0xf1405a80cf018a) (w 0x111c1c1838b01fa 0x1ea402c877706fa 0x12bc049809100ee 0x1a643a686270e26))) (q (q (w 0x1ffc2e2874f0c3a 0xa8c18787e68c3b 0xe7c06b83751172 0x1ea43bb861d089a) (w 0x1a8c3f180970122 0x1ffc2e2874d0c4e 0x187615489a90c42 0x187434cc4570fad)) (q (w 0x187615486210ffe 0x10f422380fd0d31 0x24c04883a50746 0x26a431087ff012e) (w 0xaec34c48db8552 0x154c26684e891cf 0x27f61c5850e939f 0x239c4fe82ad0899)))))) (q (q (q (q (q (w 0x18843ff88db0c3a 0x24416642ad8552 0x1a644d480970126 0xaa431087ff055a) (w 0xab60cd828c8553 0x1dc03984910975 0xafc08042cd9352 0x1876049809101c6)) (q (w 0x1cc2154c2a90599 0x18863b082cd8ec6 0x15dc3f984cd0fed 0xb8429646998afa) (w 0x22b4175848091b7 0x114c3f542eb8786 0xda24d4c49111cf 0x47c4db49fd86ea))) (q (q (w 0x35c15149ff802e 0x189c3518a038896 0xaa4313c5c50e9a 0x1c02502c7e3061a) (w 0x278c15147018e06 0x2d406b80fa940f 0x190632080709413 0x17a2505c5331371)) (q (w 0x1ce439b4a0d862a 0x28463b485ab141f 0xc6c18a89c90fc5 0x284e1c884489393) (w 0x27c250ac55b0ff5 0x1d9c3a9871712f2 0xdf43f784a30bd6 0x17aa4f8c9c90892)))) (q (q (q (w 0x1fea50bc97913c2 0x1804303880313e2 0x18743eb49f18552 0x286e28085c89433) (w 0x99c3ed850d0745 0x1da439c87370b4e 0x156c50b85eb06fa 0x25c0488a1b0fe6)) (q (w 0x128c2ed85311392 0x3d414a4a1d8fde 0x1d4c33f869b03be 0x99c0cd83510d7e) (w 0xaf43eb87db02e2 0x258c2e687df057e 0x1f5c16387da81eb 0xd2c1a4817104ce))) (q (q (w 0x1d8c35d85cd0cff 0x1f8c18d893f0ec2 0x128c50e82ef01ea 0x23f43a140f58fde) (w 0x156c3b0c5c10bce 0x35c22548fd898a 0x1fcc2b287f6943b 0x15442dc89f90a82)) (q (w 0x1fea4fcc097012a 0x3d64f880f512a6 0x1f8a50fca0f0d81 0x27ac3ef896313ce) (w 0x14343ed870b0e2e 0x1d4c39a89c69443 0x172428687db1442 0x279a510c7f30ff6))))) (q (q (q (q (w 0x1afc3f187530e2e 0x2734185867f065e 0x288429885db05de 0x1544186805700aa) (w 0x172428087f30ff6 0x19fe2fc85fd0b9a 0x6d414689c11395 0x1f7c197819b0fc6)) (q (w 0x176c17789cd0616 0x14242d787f30fb6 0x17e433f857d0d32 0x3d440185fd0b92) (w 0xaa402b805513e2 0x19fe180833881eb 0x15942dc85410fed 0x1a6604b80950aa2))) (q (q (w 0x13a44e0c37d0891 0x1d9c3a987171397 0x128c34c89cd8bce 0x1ce438c89ca93cf) (w 0xaa42e289cb8eaa 0x154407a87ff098a 0xaa44f388030bf2 0x279e3f984c50fde)) (q (w 0x200c25189c9128d 0x3d43ff87ef0c06 0x15f42fc49e793ce 0x22644f349f18c06) (w 0x156c4e649e78552 0x128c44c87f3098a 0x17fc1588a04939b 0x1ce438c84e90aa2)))) (q (q (q (w 0x112c26285c50eaa 0x2734401844906fa 0x3d43ff89e70ff6 0x1fca07ac2a90fde) (w 0x3d615480f51132 0x1ea448249a99352 0x2cc09049058eee 0x279e0398055139b)) (q (w 0x1a8a502c6c50d55 0x15444bb46a39282 0x13bc4fc8a149283 0xa8c35487390e32) (w 0x3ac16387db036a 0x1cc3d487f30162 0x27bc3f1837d01ae 0x112c224831b0b9a))) (q (q (w 0x1f8c15489a90ffe 0x27bc4aa87f289df 0xa8c35586c50eda 0x1fec40187e301ae) (w 0x1c661b384808d57 0xc6c27786070d55 0x26a43ff844b0fc6 0x27b2277c8030552)) (q (w 0x12443f584ef0c3a 0x13be07a89a90ffe 0xce417387191171 0x18042fe85cd055e) (w 0x1ea4225844909de 0xaa403a80730eee 0x3d64d487ff01ea 0x1baa154c7530e15)))))))) (q (q (q (q (q (q (q (w 0x1ea44cf42af8ea6 0x99c2d644ef8eee 0x17e2355c5310c3b 0xac22246eb8c02) (w 0x4fc4ac470b804e 0x23bc26d4719804e 0xd941e348b989d2 0x2556489828c91df)) (q (w 0x76a31ec75b0c79 0x131c43a499f92e2 0x25544f549a9898a 0x12e42fe49558336) (w 0x59422549ed866e 0x9c015844293f3 0x17ea4c3c987142b 0x25a2510c5850662))) (q (q (w 0x133446649698072 0x1d063a085c0919b 0x1132511c30f0541 0xc2a512c1010732) (w 0x19a032c06300ca 0x1c5a513c49b0932 0x1fc19d471792ae 0x5a4225433b867a)) (q (w 0x19a4abc165067b 0x11e4117813711b2 0x12442ee8a2988f6 0x18c030854e9457) (w 0x28be19082d4945b 0x13aa518c5310b59 0xefc1b44a33898a 0x28de22b880c946b)))) (q (q (q (w 0x1c4a2e8c50d0ba1 0x105c1cf42cd859a 0x28e61b5871386fa 0x112251dc4af0bfd) (w 0x127c2244a3d8706 0x29064628102947f 0x179a521c49f0bcd 0x6140d44a458aca)) (q (w 0x291e2998862830b 0xa82364c75d0d91 0x113a524c239046e 0x1a525c0d706fa) (w 0x35c152460f8c1e 0x1ce437f4a4d8356 0x1be431c46ff8e6e 0x12a42f5463980a6))) (q (q (w 0xa82527c3290e6f 0x1c2528c247048a 0x1514033463d8c7a 0x1d7c38f45438a86) (w 0x1a6e3a9869a8a8b 0x1c8a38fc0410205 0x140c2e747238e72 0x295631085e894a7)) (q (w 0xd2a52bc39309f1 0x88c1394a5982e2 0x262601589888447 0x69a477c3df11dd) (w 0xa40d241a78052 0x6a601481a8834b 0x73a1bdc02b06f5 0xe40e841cf8072))))) (q (q (q (q (w 0x5ce049817283a3 0x732139c09504e5 0xdc07541cd8072 0x238e01d88e281d7) (w 0x10a474c21111d1 0x24c0ba4035806a 0x5d604a82748087 0x34a06ac02701a9)) (q (w 0x25c21140d3804e 0x108e01b898284eb 0x88a4c0c02b1301 0x8940c24223812a) (w 0x896047841e830b 0xdca00ec01d007d 0xcc1c0403f8046 0x6f601881bc86e7))) (q (q (w 0x30a0cfc021033d 0x23413440c3803e 0x37601780dc84d3 0x225a1c0c2c70ba1) (w 0x131445c441f8062 0x184e3098006912f 0x1a30ac615000d 0x186400346178c2e)) (q (w 0x186631b8052800f 0x14a31ac63500a5 0x190c03840538c76 0x1c632280708c6f) (w 0x4ca053c649014d 0x198c0ac41338cc2 0x56633281588c77 0x60a321c6690305)))) (q (q (q (w 0x1b7c1ed41838cce 0xf6e36e83da8c8b 0x10ba324c6e9085d 0x1d142e0442f8dce) (w 0x198e3a185c08cc3 0x1702332c7470b81 0x1ce40c145c18e92 0x199e38186f68307)) (q (w 0x1ad2099c7030265 0x1b140ac46698d8a 0x190e362864282b3 0x18ea35ac7630de1) (w 0x1d7c357463b8ec6 0x1b163af86f28d5f 0xf6a053c75f014d 0x1d7c3a043db8ebe))) (q (q (w 0x198e3a986628dbb 0x1a12339c75b0ce5 0x1d6c21746858eb6 0x19363ae864c885f) (w 0x1a1a336c75d0cd9 0x1d7436a46878eba 0x18b63a5862c8dab 0x1952327c74b0c9d)) (q (w 0x1d2c33746558e96 0x1b7e3a586ee8cdf 0x1a52309c74b0c25 0x1cb430a46958e5a) (w 0x186639686188c2b 0x1b6231bc72d0c6d 0x1be430b46d98df2 0x1c637c80708c2f)))))) (q (q (q (q (q (w 0x1a317c6b90c5d 0x1ae402940078d72 0xde01b801a80a7 0x6a03ec07d0035) (w 0xec00d40398072 0x1e603c801a8077 0x6a03dc07b0035 0x1f0400d46b98f52)) (q (w 0x1ba63d8801a8dcf 0x6a377c7c50035 0x1ed400d46f18f5a 0x1bde3e9801a8de7) (w 0x6a37cc7cf0035 0x1f2c00d47038f7a 0x3e00780848037 0x212008c0110109))) (q (q (w 0xb400e40138026 0x9401a401d8112 0x2161248222806b 0x1ae20c2c0290309) (w 0x1e4c37342238eee 0x1ae63bf86e88493 0x1bc2373c7970ddd 0x1e0c37946e98ef6)) (q (w 0x1bc63d286f68ddf 0x1c0a379c7a10df1 0x1e7400d46f78f1e 0x130c37f85ac8037) (w 0xa844a583488df3 0x14ba37fc30f036a 0xda2114c5270452 0xc3c1a447038786)))) (q (q (q (w 0x1ce628085ce8e5b 0x1d0640382bf105d 0x1d0e01d803909f1 0x1d1601480270535) (w 0xad23a3c0630241 0x1d2614480370072 0x1d2e2218141087d 0x640c683c50a5d)) (q (w 0x2400582888ea7 0x1d76090847e8eb7 0x7e415281830d51 0x60e26381ad0326) (w 0x69614d827b0349 0x17aa14dc375073d 0x131c26d475f8642 0x1dde49f88408ec7))) (q (q (w 0x146a3c9c1630241 0xc542f547a18aa6 0x269a3bbc7770f53 0x5c426147ad899a) (w 0xec01b844c8f63 0x14bc114820c8f6b 0x14a23dec0830816 0x221a105c20b0a86)) (q (w 0x150e426885b0ebe 0x22ca3e0c9951009 0xe8a3e2c41d0836 0x4a3e5c407081e) (w 0x14aa3e7c4b70972 0xbc415647d38402 0x260e32d88929173 0x24a618a89291171))))) (q (q (q (q (w 0x1b744d3c4c510c1 0x297636e876494b7 0x19543204a5f8ebe 0x21ac2c3886c94c3) (w 0x1bfa531c4c5098e 0x441244a6584ce 0x9263f78013001e 0x22aa3f7c64f0c69)) (q (w 0xafc2e64a67821e 0x30c30a865094d3 0x13342b2876094d7 0x29b619082a28ec3) (w 0x44c061864f0cb9 0xd2c093809d0292 0x29be14782d514b2 0x22fa538c2670691))) (q (q (w 0x18943b64a738642 0x29de30a865694eb 0xb4a53cc1430939 0x1bd635886f51316) (w 0x225253dc2670b55 0x29f6216842b021a 0xa3253fc2671329 0xbde17b8197832e)) (q (w 0xa3a540c56512b9 0x6bc44a4a8385e2 0x10ac36e4a858366 0x112a544c4d3150f) (w 0x257c45c4a8b81c6 0x20b4546c5c50e9e 0x137c4fd8290951f 0x213a548c95b12be)))) (q (q (q (w 0x26543968819057e 0x99c4a988849527 0xbc44af86bd1526 0x2a3c44385cd1172) (w 0x1d3a547c83f105a 0x2a4254ac5c51522 0x1f0c4594a978336 0x22644354a998fe2)) (q (w 0xdf454887151356 0x128c263819b0892 0x2a6e5478929093e 0x1d7a540c4a31501) (w 0x243e40e85c5121e 0x201454ec0e311e9 0x2a04412890f08ae 0xbc43e0490f8946))) (q (q (w 0x20740de82bf046e 0x113433a80d714da 0x13a40ca837d0c1e 0x277c54886250f5a) (w 0x1d9c3b2876d0d4e 0x1d842f3842d0856 0x131c3d7877d0aca 0x1f0450d88248f83)) (q (w 0x128c487882b0b9a 0x1f065478a9b1046 0x30c0fe868b0ca1 0x207410b8a49032a) (w 0xafc1a4828d051e 0x243e40282f10b9a 0x43c48785c51055 0xb541698a590216))))))) (q (q (q (q (q (q (w 0x1a9c3a886af0c4a 0x1d9c3b2876d0d36 0x128c18a82f10bd6 0x1f0454784311046) (w 0x211415f880e8f83 0x228c35e82a314b2 0x22e4178869712be 0x173422580d7062a)) (q (w 0x24a424f84a310e2 0x14fc029872a921f 0x120c2df846a8e57 0x2d436284411522) (w 0x243a540c95f0522 0x1f0654787c1151a 0x184a487c315128d 0x261c41d4947885a))) (q (q (w 0xd3c1a5826705de 0x286c41b4a8d8fbe 0x5c43a082a1036a 0x20f2546c5cd151a) (w 0x1a9c3128a8d121e 0xc542f587670eda 0x1f0440d88350946 0x127c50e47c1951e)) (q (w 0xafc151881c951b 0x194c2e680dd151f 0x6041b088050c1e 0x119c52c810f021a) (w 0x1b1431282d505a6 0x1db435386630d5e 0xbc42f587670eca 0x128c3d7877d062a)))) (q (q (q (w 0x208c4108485084a 0x2a7e229882a9537 0x182a54dc8211536 0x22e2550c4270852) (w 0x2a963b38aa38d36 0x73a553c4a31251 0xe441c684bb00fe 0x22e20e7c44d0896)) (q (w 0xc54151891f923e 0x112c15f80d7108a 0x127c22a880f0b9a 0x128c42f88710946) (w 0x137a552caa50f52 0x10de14885bf086e 0x1236246848b0c65 0x128c554c45310bd))) (q (q (w 0x1f0454d8aa5121e 0x99c27d88849537 0x13141a48aa590f6 0x1a5c4af873f0d7a) (w 0x213c18788b905e2 0x20642e485cd057e 0x21a4212882d08aa 0x2ab622988869557)) (q (w 0x2a6c43488731556 0x19a43b64a9b8f82 0x2abe2ba84f09557 0x140441b81b5129d) (w 0x11542e485cd0e82 0x20d425188331563 0x2acc229883c9567 0x2a6c41f88331036))))) (q (q (q (q (w 0x4fc18547c18f82 0x110254dc22f0882 0x2ac3c94ab38922 0x4fc03388d908fe) (w 0x8bc3858a2b1566 0x28ae24885dd0bb2 0x176255ac40b11dd 0xb3c24885dd1536)) (q (w 0x2ade45085da9537 0x125c45089b910c5 0xbbc2ed85dd0a62 0x1fac154869b051a) (w 0x176255cc19b0f1e 0x2192514c5dd1452 0xc541a4826712a6 0x271a4a9c5db05de))) (q (q (w 0x256443188650aaa 0x1cd44a985311142 0x28a424b8ab90d7e 0x1fac3c78929093e) (w 0x30c327864092a7 0xd2c04e812704be 0xa3c16a834914b2 0x18fe120863e824f)) (q (w 0x254e54d89531041 0x254c4018a2b10d1 0xbc45374953859e 0x1abc3b3869b062a) (w 0x29be3b686250eca 0x138a4a9c9530f81 0x191c1464ab98336 0x49a55ec19b1577)))) (q (q (q (w 0x1abc312831505e2 0x17143a7875912be 0x1fa449484a9094e 0x1692093c8210f76) (w 0x219a55fc53b083a 0x2af2093ca9b024e 0x221c24885dd05de 0x49e093882d10d2)) (q (w 0x7f416b809d0225 0xe254dc65b0d0e 0x49a560c013001e 0x260a093c7c112a6) (w 0xd2404e8113046a 0xbc416a82d3051e 0x1abc3b3869b062a 0x254e3b686250eca))) (q (q (w 0xbe44c1c0c1051d 0x14ec20e83da9587 0xdbc134848b0752 0x197c30986950c32) (w 0x2740bd81130cba 0xb4c146828f00de 0xbc44a9834905aa 0x18943b286af062a)) (q (w 0x1d9c34d8ac30eda 0xbc40b6834a8753 0x122c0ce83a88917 0x1df43ec845b051a) (w 0x1a6c17883150f5e 0x17ac3b686250ece 0xea42f44953862a 0x1df43ec845b062a)))))) (q (q (q (q (q (w 0x22f410784a90f5e 0x1dfc4a9849f1452 0x80c29443a98fb6 0x1ed4563c8a1158b) (w 0x12042048367078e 0x112407080df0242 0x25841474ac98896 0x2b3605f8a591597)) (q (w 0x17941788ac9100a 0x125416783a90aa2 0x127c51488bd092e 0xea63ed877f12a6) (w 0x134e21384d30cc5 0xea2567c43909c5 0x2b3c1484ad18336 0xbbc2ed85310552))) (q (q (w 0x28343b3869b051a 0x2b2440a4acf95a2 0x23cc0fe4ad180ba 0xc2c2ee48f38226) (w 0x2b4e02a805701ea 0xea256ac69b1319 0x141c2da4ad79252 0xd241338ad095b3)) (q (w 0x2b642a88ad194b2 0xc2c4af822b0d7a 0xbbc0328497051a 0x2b4c2a885db0bb2) (w 0x259c3cb4ad9859e 0x2b4445e479792b2 0x255413387970f3a 0x125424b82f10692)))) (q (q (q (w 0x1e5e2988551059e 0x11ea3cec4bf0695 0x177417782d5020a 0x2b5435886bf0f2e) (w 0x2b5c24f85e515b2 0x2b3c0cd82cf15a6 0x28643f143a98752 0x1a2c26981fc8f2f)) (q (w 0x1a2e32e865f0c26 0x2ec22981130f9a 0xa34147825f02f6 0x122c1a482d505a6) (w 0x1d94357831505e2 0x2b0c481876d0c4a 0x259e3b3869b05ee 0xb4a50cc45b0f52))) (q (q (w 0x2b3e35782d50c7e 0xa8c5288a6101b9 0x298456786a494c3 0xa3c05d87cd0ffa) (w 0x28416a4acf9586 0x228c35682a314c2 0x1f343fe8acf0d2e 0xea40cd8a9e959f)) (q (w 0x257c35e879c95a3 0x2a7c50c8ad1051a 0xea618a82f10752 0x1b7250cc7510d61) (w 0x9140eb435b86b6 0x131c43f4a9f8476 0x22404681de95a3 0xa0414186f095a7))))) (q (q (q (q (w 0x26b639f89ac95ab 0x29a456bc30f109d 0x114c44384551032 0x2a4c0da8aa495b3) (w 0x257c45186bd0542 0x173442788b90d2e 0x221c1788a690b92 0x2a9656c882d08a6)) (q (w 0x2064566c2f11599 0xea61d48ad9154a 0x18b40d7801d03b5 0x49c1d487c0954b) (w 0xea633e81d6824f 0x1d941518a8d0bd5 0x6241064ad98d4a 0x109c214860e841b))) (q (q (w 0x1846265861095b7 0x35c07182a3105d 0x13f44b64add8896 0x2b8622a880695bf) (w 0x154444d80d7140d 0x29a4564882f0896 0x22f424b8495059e 0x2b263ef87831452)) (q (w 0x2b8e41d855b106d 0x2ac424f8ac915c1 0x206c229883d062a 0x2ac451588329563) (w 0x1f04093883f0fbe 0x23243304127859e 0xa3c05d81128f83 0x3041494ab19586)))) (q (q (q (w 0x146628c81fc9593 0x210c572ca8b1019 0x2ba624f8a8a95cf 0x30a575c56510f1) (w 0x1abc16a47ef8fde 0x2134574881695db 0x2bc600886f295df 0x2bce430855b10c9)) (q (w 0x1d2257ac13d0205 0xad41408283039e 0x4437741cf81c6 0x1bbe3ef800f0026) (w 0x6d43a4c8a70b89 0x2bde22b8806914f 0x2be62298a8b102d 0x1ea424f8ae5093e))) (q (q (w 0x2bee229882095cb 0xbe405e4afd9056 0x115422b8866817b 0x2b3a572cae515ff) (w 0x2134190889b05e2 0x129c254845b08a6 0xa8c04d89d4959f 0x1d344af88a314c2)) (q (w 0xc8444d85c50e9e 0x1fa43dd88671086 0x2bfc25384a9159e 0x114c42149d595fa) (w 0x27543af8543159f 0x21c22a1c2cf15ca 0x2756251885f08a6 0x18fa2a1c5430f52))))))))) (q (q (q (q (q (q (q (q (w 0xb5416980bb02a6 0x22842f0463f851e 0x20403982ef078e 0x4841b283df051e) (w 0x11e405a81350156 0x1c2c21f844108f6 0x29cc4354ae58922 0x203c5458899108a)) (q (w 0x1d344af88a315ca 0x171424f82cf0e9e 0x208c3238ae494e7 0x128c24f82cf14e6) (w 0x4d406946478a86 0x115c3234a7381ce 0x112c53984408c8f 0xc84577884d01da))) (q (q (w 0x128c438849108f6 0x257c56c4a73893e 0x21c424f8aef15ca 0x1abc35e4aef8946) (w 0xbc452c82d515fb 0x4145398aef15ff 0x191c438849108f6 0x150c167849f0946)) (q (w 0x4d405580d28a87 0x29ce1d385268c8f 0x76a577ca8b1021 0xb40188b018336) (w 0x2c160b1847e9607 0x1ea2583c64708fd 0x42c23545438a86 0x268617789a09613)))) (q (q (q (w 0x2c3655e8b0b9572 0x23d2587c6470881 0x250c2a14b1181ae 0x2c5620784ba9627) (w 0xc5458bc2f114b1 0x2c262448b089633 0x2c6e58989291055 0x128c5898ae510e1)) (q (w 0x1a6c1678b1b093e 0x259a572c5430ece 0x250c415886708b6 0x24a24b3c54315ca) (w 0x250c415896713aa 0x30a2a1cae50a86 0x2c1423c464f8c9e 0x1104323847a92cf))) (q (q (w 0x1e456388ee93ab 0x222409080570102 0xd9432380cd018a 0x11ec220843f07be) (w 0x1c2c2f5849f08f2 0xb3c2a88a6f0922 0xa4a385c45b0862 0x2d41b5819b1616)) (q (w 0xaa434d8441087e 0x124438585e90ece 0x5ac4ee4293862a 0xa3c05b81128e17) (w 0x18dc34d865f017a 0x2c6457f85630d7e 0x1efc3f6886f05e2 0x17a449784a30952))))) (q (q (q (q (w 0x2de30383150bd6 0x2c6205ec40504e9 0x2dc202c76d0c4a 0x21ba05bc1270a86) (w 0xa8c4224889936a 0x112c3538a8b01ae 0x127c25186bf101e 0xbc413385eb0692)) (q (w 0x150c3038889062a 0x7f2444c0b7024e 0x192c342860b1512 0x2740c88a898186) (w 0xb4c17b816f04be 0xd24147828d05aa 0x1e6c18a82f10696 0x2b1e357886f0f92))) (q (q (w 0x1782572c4c50cc5 0xbc45384aff8906 0x2b1c585c315160b 0x1d943b6869b0c4a) (w 0x181c05b88890ece 0xa4c2188543024e 0x2a8c35f8b18816f 0x1abc561863e8527)) (q (w 0x2a2c4258ad912be 0x17ac2f4892f093e 0x1fe440a831505e2 0x222622d88650f92) (w 0x274094819111e5 0xa3c14682d505a6 0x1af434d86af05ee 0xd242b185550d7e)))) (q (q (q (w 0xc5417882670bd2 0x116c44487a90952 0x6443458ab09113 0xb4c17b825f013a) (w 0xd24147828d05aa 0x1e6c18a82f10916 0x97e34d88650f92 0x97a345c6cd06e5)) (q (w 0x1db435786251616 0xa4c44487670eca 0x2a9c437425f88b6 0x1fb454d88928527) (w 0x128c2b185550f7e 0x24bc094819102a6 0xbdc16a85eb0bd2 0x1abc486828f051a))) (q (q (w 0x1afc35e86bb0d36 0xc5417882670692 0x2dc303825f0526 0x29ba05bc543024e) (w 0x2a220c8c43108b6 0xa3c11e817d0426 0x42c169894f051a 0xc5435782d5021e)) (q (w 0x255c58a425f85e2 0x2a2c0e780e3089a 0x208c12f881d057e 0x189458c88050322) (w 0x1d9c3b2876d0d36 0x1dfc3be82cf0bd6 0x2dc2a183150f5e 0x33409041918862)))))) (q (q (q (q (q (w 0x11040af80af0c8e 0x208c248844b08f6 0xb3c0c8849f0946 0x4ec0b94191816e) (w 0x1ce20e7c0ff0202 0x131441280dd151e 0x6041b0860f0ca6 0x43c086866308ce)) (q (w 0x254c4118425090a 0xb541698b19100a 0x1a9c35786c50c4a 0x17ac3b387650eda) (w 0xbc418a87af0efa 0x18fc3b685e88303 0x257c3578a051586 0x207406b8ad90546))) (q (q (w 0x2b344028a8b0896 0x60424f84a3094e 0xc5417881911042 0x150c05b87d90f5e) (w 0x6062418440816f 0x1fa20c8c08f0f89 0x141c2e7425f88aa 0xbde24f8ae68527)) (q (w 0x2d45598a8110e5 0x150e4af819b0522 0x2c323dfc18f1189 0x21ea402c4911346) (w 0x222644c8a91098a 0x221a462c09b01b9 0x29aa4a9c0b708ae 0x2a4408784c90996)))) (q (q (q (w 0x2d440288730a86 0x66c55e829105f2 0x10c43e887a312a6 0x17143a7895f12b6) (w 0x150e05b8887105a 0x150c24f819b1111 0x20b444385c50e9e 0xf5c2d24543816e)) (q (w 0x114c4344805883a 0x2dc44385431113 0x1c1631287048a87 0x20624a9c1710185) (w 0x2a4c01e884f0e16 0x77c396899506a2 0x1a744af89230d7a 0x99c178819b1172))) (q (q (w 0x150c4168607110a 0x191a2a1c0b7024e 0x124423d8ab315ba 0x128c3a688351146) (w 0xc5448785c5093e 0x150c41e8543107e 0x13440d784ea8e17 0x1c2c22988329347)) (q (w 0xd3a385c543107a 0x14ec2d64a6f82e2 0x158444981910c66 0x1f743d987810ac6) (w 0x1d0439c88369503 0x740ee81b10366 0x10743e286330c56 0x1ecc3c08a810b56))))) (q (q (q (q (w 0x283c3b389250fba 0xbcc17a8a6f0ed2 0x99c1a7816d0692 0x17ac3b686251036) (w 0x120c4df4741862a 0x1d9c4ef8978937f 0xe2c41b855b0bd2 0x1d0424f844906fa)) (q (w 0x1c2c303883b062a 0x49e2a1883f024e 0x2ae227dc4fb0b9d 0x18322a1c3710a76) (w 0xbe4564470b915e 0x22be26686dc8e83 0x2182540c5550bd1 0x66c5694a8992f2))) (q (q (w 0x23c04685aa951f 0x2a6e46086609527 0x265c46ec8dd1385 0x282e0cd8a0a9547) (w 0xc2a553c69d1182 0x42c0614ab1845e 0x42c0994ac3821e 0x5ec10981fc958f)) (q (w 0x233e467828e9593 0x10fa569c42508d5 0x15d42794add86d6 0x44009803695cf) (w 0x22c626688b09617 0x224a586c0410741 0x3aa589c3fd02ae 0xd541b94b1582be)))) (q (q (q (w 0x2c7626586dc9637 0x136a454c1951151 0xf3c01f4a9b9536 0x17b431089c6963f) (w 0x2c8634d828c8c43 0x2c8e4e3895b0e65 0x2c96263855509b6 0x2c9e05682850075)) (q (w 0x7ea56ecadd09b5 0x1712594c23d02fa 0x2cae2d2890b9216 0x11fa596c6dd0d49) (w 0xfb40334b2f8232 0x17742ec8303060a 0x19a515ca2b0922 0x26e2598c3070612))) (q (q (w 0x5740b949b9833a 0x2cd630085cc9667 0x2cd259bc4550f1d 0x11fa3adc75b052e) (w 0xdbc4554b358816 0x2f41d24b3986e2 0xac012805f0742 0x3fc0ad81728057)) (q (w 0x9fc185405f8206 0x2f614b805d00b6 0x56e59086bf0691 0x75a14bc2670e59) (w 0x1e1c1338b3b836a 0xa4405f877b057e 0x28543c786830d42 0x2cfe13381d6967b))))))) (q (q (q (q (q (q (w 0x1e1c34e81b51246 0x176c17780bd051a 0x2cf438889eb0a62 0x1ae4373801b0336) (w 0x143428085070b9a 0x1724004800b001a 0x1ae650a8b36817b 0x7b40f8824b04e5)) (q (w 0xa602e80250052 0x17626484cb0c15 0x16c013802500bd 0x942e3802a804b) (w 0x2f430386b90ef6 0xb1435c86e8804b 0x1e0c006800b0012 0x11545304027804a))) (q (q (w 0x226c4978a4f0142 0x1abc48682a305aa 0x1afc35e86bb0d4e 0x1dd43b882670692) (w 0xc3c1778a150f1e 0x9e43ad87a50f16 0x9dc3c380270e8a 0x67a012c0250f06)) (q (w 0x16e550802b8cd6 0x943bf850d0051 0x3400580090036 0x9c2e6401b804e) (w 0x1bda00dc01b0c0e 0x58c1764025942a 0x26ec2e2402782d2 0xa8202fc19b0053)))) (q (q (q (w 0x114c01240bd8636 0x14a200dc01b0de6 0x2400d40258412 0x17a2004c00d0016) (w 0xa32005c32714a2 0x169a006c19d05f6 0x179a00dc26114a2 0xd220f6c561094e)) (q (w 0x25f2097c34f025e 0xc9439b424b8ac2 0x122e189848a864b 0x1ada35cc3570769) (w 0x5542f546b78c32 0x18f2373c3290546 0x73427c46e98ad6 0x1cde187898e8def))) (q (q (w 0xd023a2c2fd1305 0x2ccc225475b84b2 0x85c1a4477181fa 0x1dee17d828d0eeb) (w 0x1b720cbc2fb032d 0x8dc1a4477f8852 0x53c2f547838486 0x104c293414f829a)) (q (w 0x180c2fe478788f2 0x1e3e2b285e88f17 0x75a3d2c2f112a9 0x562131c2630332) (w 0xa524bec10d0626 0x17ea4c1c2fb033a 0x161c2fd498f8c06 0x962c580249377))))) (q (q (q (q (w 0x22aa50ac1950521 0x13aa0ccc1990326 0x22a2455c1b3153e 0x1ed2454c37106de) (w 0xec22847b58012 0x482527c009006e 0x4e41764a51826e 0x14143f94a9f8286)) (q (w 0x22ee00488ba9667 0x22da450c0091141 0x2403348b78012 0x22f600488bc80cf) (w 0x289a4acc00912b1 0x243a14a278012 0xee004803a8e87 0x1f201cc0090071))) (q (q (w 0x2401b407d8012 0x1e60048078806f 0x82a03dc00900f5 0x24560420b8012) (w 0x28a60048a289583 0x2ada593c009164d 0x245854ab78012 0x2cc60048b309617)) (q (w 0x22ca004c0091455 0x29944184a2b84ca 0x206c41b882f1076 0x2cf62a98838966f) (w 0x252259acb3508f5 0xc8444d82a10aa2 0x171446889969683 0x135626a828c91a3)))) (q (q (q (w 0x138e011802109c5 0x2d0e13d827d0f69 0x226447a816701d5 0x2d1e1c284f4968b) (w 0x2d2645083090bb9 0x17742ec830512b1 0x251e21589469697 0x2d361f7814300cd)) (q (w 0x2d3e16182c50069 0xb4a397c61b0e5d 0x1cb6187872d15fa 0x110257ec5330a35) (w 0xadc0804b51819e 0x3f25a9c0930122 0x63c05a81eb149a 0x24c0488abb051e))) (q (q (w 0x228c3a7895f012a 0x732526c5c50e9a 0x11043f54b558316 0x2d6608f847e96af) (w 0xa52361c6c30bdd 0x1b8c1124b5b85de 0x2d7e460897e96bb 0x25fa5b0c44111cd)) (q (w 0x14cc44b497f9192 0x86e10d8348912f 0x11e24fbc9f70691 0x10042d24b638786) (w 0xa1411143f787ee 0x279a111c0b313ce 0x17a24f3c47b04f2 0x27ca5b2c31d0ae2)))))) (q (q (q (q (q (w 0x27ce04b80950afa 0x352515c2611455 0x15408181010152 0x1f7a06ac0930122) (w 0x2d9e05a828f019e 0xb1c22080ad01a5 0x15449b850d0b9e 0x7440f44b6981ea)) (q (w 0x11543f54b6b8a06 0x3525b7cb6916db 0x2dbc3eb82c7126e 0x14144b640d596d2) (w 0x17a42a8855b0fe6 0x17143a6890d0636 0x24b43f14b698ffe 0x1f8c06a8b6896df))) (q (q (w 0x2da618d894481ab 0x63c16389e90fad 0xa840d581eb03de 0x1a9c34d80950122) (w 0x7ac3df844096e3 0xa845b881ab0fd6 0x1a6c07a80950122 0x24543ef47bf8d4e)) (q (w 0x1f8c18d87670f7e 0x1efe06a87fb0a12 0x17a25b8c5410bb1 0x1efe3f1831b0f7e) (w 0x2dbe3ff894316dd 0x6ac05e47bf8f7e 0x16da5b9c4ff09e6 0x16de04b80950a82)))) (q (q (q (w 0x16da5bac4a3127d 0x1fcc2b287f70a16 0x17143a688a316e6 0x3543fd87bf0aa2) (w 0x181c2dd45b78fc6 0x15442db87ff0a12 0x25406a87fb0f7e 0x127c4f34097812e)) (q (w 0x29544e340d5927e 0x1d243ff45b78aaa 0x6d43fd86990c0e 0x25c3ed831b0ab6) (w 0x35412445bb8fc6 0x1cc03a807716ea 0x17c4d08aba81ab 0x1dc06a86ef0336))) (q (q (w 0x1f6c07a807500e6 0x177206ac7e3012e 0x3543ff474985de 0x2d5428084f281ab) (w 0x154406a809700ea 0x88a06ac5bb0fe6 0x127c23c847b0786 0x354263893f0fee)) (q (w 0x1cc03b8b750492 0x35607a87e300ea 0x1714111c9ef0ffd 0x16ee06a87670ea2) (w 0x156c3fd86070d31 0x1a642dd87f28d33 0x1d9c3a885c50ffe 0x1c5c27540d581aa))))) (q (q (q (q (w 0x16ee18d84c5036a 0x2dba34cc53d0c19 0x3542dd87f313de 0x25e3f180970fb6) (w 0x1f9c58c82770fbd 0x17a43b6862504fe 0x1ffc04b829d0f2e 0x128c2f340d5928a)) (q (w 0x3564e480d48ea3 0x12a43dfc31f0bd5 0x86610c82688fef 0x25c22b8a9d0fad) (w 0xbf439549458ffe 0x17c483829507ae 0x1bbc4c187db0336 0x4045a980b50576))) (q (q (w 0x1cc3b9807701fa 0x24c048808700ea 0x1d3c4af895b098a 0x115c3eb80e30b8a) (w 0x25143f9855b0aca 0x35606a80970ffe 0x1fac21f83751209 0x3d414e879708aa)) (q (w 0x25e04b80d5052b 0x34a06ac9e10bdd 0x13f45574797802e 0x115c11149058716) (w 0x251622b87fe8447 0x1e9c043872f0ae5 0x132c0bc84dc8ae7 0x181630289f28e5f)))) (q (q (q (w 0x17424e4c375087d 0x283c4e387db0586 0x17ec1a585510d82 0x258c3f1867f061e) (w 0x1d403983010fce 0x17642ee82ef0a62 0x25c40180f50c02 0x7942e442c382e2)) (q (w 0x24428681ea8ba3 0x63c2e685d1012a 0x1bbc4f588ed0fb6 0x1fcc03a807300ee) (w 0x176416185310446 0x3d422b87ff0c02 0x2b722e8c0971006 0x14c43f9867f898a))) (q (q (w 0x25c40186030bb2 0x1fec11189e781ea 0x9a2111cb6d0ba2 0x8e61a583510472) (w 0x25c40186011289 0x2d405f8b568ba3 0x88c38886a1051e 0x1d403980770dde)) (q (w 0x174407a85dd05de 0xc3c4e885ca817f 0xc043fd87e70b5e 0xc342fd80bf0586) (w 0x177417781710696 0x189422b87ff0bb2 0x3d42e882230e22 0x1bba05fc0971006)))))))) (q (q (q (q (q (q (q (w 0x13bc05a86a1051e 0x2724220871105de 0x114c3f589e70bba 0x1d4039807709ca) (w 0x13f447c422381ea 0x25c40182230fe6 0x283c31289f68447 0x171413387550eb2)) (q (w 0x1faa161c0971006 0x24c229871f019e 0xbbc16187db0582 0x1f5c2ec85dd0a62) (w 0x88c3fd80f5017e 0x2d43a4828e8447 0x1d403986ef01ea 0x1d3c4af8b6100ee))) (q (q (w 0x1ffc11180f50b8a 0x3d45a887ea8447 0x1ffc05f87d708a6 0x13e41c88b268587) (w 0x136c26287f30b0e 0x3d421f844106d6 0x180c02c854f0a62 0x15c11180971006)) (q (w 0x16b2277c0f50bc2 0xbec17e83430322 0x7941508a4d0632 0x14c400d84ef0356) (w 0x1f5c3d387730bc2 0x180c3fd80f5017e 0x1d54507874f12b6 0x1ffc2e2874d1146)))) (q (q (q (w 0x88c14e828b0596 0x110200dc0971006 0x1f5c00d82ef16ce 0x1d3c4af80f5017e) (w 0xe7a00dc7ff0b8a 0x6c47341e592ca 0x1adc17f401b8ffe 0x6c41a4812f04c6)) (q (w 0x248c0438773062e 0x99c3ac86250eaa 0x200c11186030ff6 0x740ee42cb812e) (w 0x15cc31e81b50c52 0xfe420e89910596 0x153c2d685a70a22 0x1f6c2f082670a62))) (q (q (w 0x6c3ef82c10602 0x1e9c043805700b2 0x1fec07a80bf0fae 0x1d544918a0f0c06) (w 0x88c2e287590c4a 0xb3c3ff80971006 0x6c13f87e28037 0x1bbc45c87da8037)) (q (w 0x1cc03b82b70576 0xade05f87d700ea 0x26442f087c50d55 0x6c417782f305ea) (w 0x21c3b9829704ce 0x18943aa8a0f0f4e 0x3f2165c7e30eb2 0x1bbc178828f016a))))) (q (q (q (q (w 0x35c16587db0582 0x1f8c18782a10546 0x1dc00d87e7056e 0x24c048807500e6) (w 0x1fec07a80bf0fae 0x228c3a7895f0c06 0x200c11185c50e9a 0x2cca00dc7ff012e)) (q (w 0xa642f0853111da 0x3ec0c7898d0fbe 0x6ac06b81ef03d2 0x24418782a10546) (w 0x2fc3eb80950126 0x1d3c4af895b01ea 0x6c2e2874d1146 0xa140d442b78ffe))) (q (q (w 0x24402b81e904f2 0xadc3f3801b012a 0x1f1451885e083d3 0xa3c17782fd0686) (w 0x35c07d80b51306 0x2440438773054a 0x2fc3eb87a70126 0x257c30187fb01ea)) (q (w 0x228c3aa8a0f0e9e 0x1ffc00d85c50e9a 0xc6418b81e90356 0x21e04b88030446) (w 0x21c07dc2790fbd 0x6ac15082b70fce 0x17143a688a303d2 0x282414840878ffe)))) (q (q (q (w 0xb0c377819b0546 0x24403a807300ee 0x257c05f87d70126 0x17143a688a30e9e) (w 0x21c3ed87ff0036 0x2440cd8a4083d3 0x257c05f87d70126 0x1ffc00d85c50e9e)) (q (w 0x1f9c07d80870fb6 0xa3a043c1e9061e 0x257c05a827f13a6 0x21c3f185c50e9e) (w 0x1d403982c30dde 0x24408187ff00ee 0x6c05f87d70126 0x7c2043c2950037))) (q (q (w 0x24403a82c716d6 0x6c05f87d7012a 0x18144dd854e8123 0x2443ed89550fe6) (w 0xc2c14282db0352 0x21c02b805500b2 0x1dc03a80730dde 0x177417785d90a62)) (q (w 0x3d404b88030c02 0x180449d40558036 0x6c05f87d700af 0x6e02a80971006) (w 0x24aa02ac1ab1231 0x540694059894e 0x257c35e899480e7 0x44560407584ce)))))) (q (q (q (q (q (w 0x21e00d896880ef 0x3c00980110e85 0x2bc58a40918036 0x256127820c8127) (w 0x13e204bc357163d 0xcc58940bf8b0e 0x3ee26689aa81eb 0x2bf2081c4130f79)) (q (w 0x1e5454c41a9898e 0x8360188a8483d3 0x2da111c45515f1 0x8445440b78bc6) (w 0x6660108198852b 0x49a15bc5e3024d 0x4d403342c383a6 0x14e44dc42cb8036))) (q (q (w 0x2de14580b685b7 0xada17fc5331649 0xa2c16142b783a6 0x1de00d80768587) (w 0x1da1fcc0e90895 0x1040f744ef84ae 0x15ce0b288e283df 0x17e22d7c58f0bf5)) (q (w 0x16ba2e5c4b70b1a 0x10407f45af866a 0x3fe0b980430276 0x112a2e8c7c1139d) (w 0xf7413a460581c2 0x2cf441b43dd8806 0x115440a44039076 0x1ade22a88108d57)))) (q (q (q (w 0x2182377c4c509b5 0x3c58547438d6e 0x15cc2fc47498036 0x4822b9c01b0bfa) (w 0x4e40904773815e 0xce23d3c48108f2 0x66c40f47bd82ca 0x1f161f083c68f83)) (q (w 0x17c23ebc5650b75 0xc843edc6dd0eca 0x1f8e0b681908fbf 0x79e00d81e70069) (w 0x16e23f3c0e500f1 0x160c2fc426d84da 0x1fce20d85a48fd7 0x7ba3fdc0ff0201))) (q (q (w 0xe1c22441ef8a16 0x1dce0af87728fff 0x23ea401c5930bfd 0xd9c1e248a98a0a) (w 0x2d242ec48e78812 0x2cc455b48f98036 0x246600d8495092e 0x25ca495c64d0ca5)) (q (w 0x28ca06ac55b01aa 0x7324a2c5ef13c2 0x255627a84f104ae 0xa840eb83430519) (w 0x1c4445186830d42 0x13140cd84df0e0e 0x267c4834965836a 0x260e05480ea92d3))))) (q (q (q (q (w 0x11e44cac1390ee5 0x26ae20684811212 0x26e600d88a10a51 0x1bca4e8c31b1109) (w 0x12e425b80110f9e 0x12dc00749d38036 0x274e00d89d30972 0x279e00d801315e1)) (q (w 0x19a4f7c13d0881 0x123e00d8493091e 0xa324eec2bb13b9 0x27ce0ce88ed0442) (w 0x28262138429083d 0x228245dc01b1175 0x6c45b48a18036 0x19e00d8066916f))) (q (q (w 0xd2471c01b11c5 0x6c45e40358036 0x256600d8958917b 0x1c624c3c01b130d) (w 0x6c51347198036 0x1f3e00d87ce944f 0x3a009c01b0025 0x6c008400f8036)) (q (w 0x82e00d820a8023 0x2ada514c01b1451 0x6c5984a318036 0x2600d80089483) (w 0x2d3a526c01b1695 0x6c5a64a558036 0x2a1606284408037 0x3343b987930895)))) (q (q (q (w 0x1dd23c9c441150a 0x88410d421d843a 0x8863018a4c8437 0x261c3bac303144d) (w 0x22ca54cc6030442 0xc0c0334aaf875e 0x28641694ab7860a 0x224250cc3150b8a)) (q (w 0x81c0084ac1899a 0x2b762a58a40840f 0x29ba578c5dd0bb2 0x187c3d64af984ce) (w 0x1264520461f8aca 0x2b7457ec5db0bb2 0xaf401a4add930e 0xeec0334b0b857e))) (q (q (w 0x2c4e23d84790232 0x10fc09f83ed00cd 0x15b43744b158882 0x9f413d86f08dd3) (w 0x62c0c381ea8de3 0x25ae4b584c2963f 0x1d22592c7cf08a1 0x13da598c5910b26)) (q (w 0xbd40c84b338a0a 0x442c88a56967b 0x3c01d41c98392 0x18d252bc3910726) (w 0x16043a44b498cde 0x16243a445818afe 0x101c14d458b8b16 0xe4427c4b4b9132))))))) (q (q (q (q (q (q (w 0x2d3e0748b30969b 0x2c925a8c3910075 0xad2592c013071a 0x1d2c06941c18382) (w 0xcdc0094b538886 0x16144c74b57866a 0x2bbe22b8aee96c3 0x2d9e1868b0510a9)) (q (w 0xcdc5a788e3089d 0x13e25b5c5fd0bf2 0x24403e8b250566 0xcdc2fa81c914ae) (w 0x2d4422842b3866a 0xacc2ff8b4f0502 0x1ed2159c28316d6 0x12e42c987cf0392))) (q (q (w 0xcd404841c98566 0x12dc25c81c90bf6 0x13e20e4c2830566 0xa0c0e5828116a2) (w 0x12dc0e485f30122 0x2c8a0e4c2b30972 0x1ed20e5ca0b0a66 0x1da159c2830502)) (q (w 0x180c56e4077896e 0x12e425b87488beb 0x1da3e7c89911ea 0x9540e640778972) (w 0x2c961c58b3294af 0xd3a533c10b14cd 0x3843a447e38fc6 0x15e42bd87489667)))) (q (q (q (w 0x2cd4477847e969f 0xc1c2a685da96d7 0x174626685d0860f 0x28ca2b4c56909d5) (w 0x2a8c4324b6d92fe 0x11e2551c86910c6 0x131c02f4b6f895a 0x21f441488831076)) (q (w 0x102423b844896e7 0x21f223bcb3516de 0x2cd644288770c3e 0x21fa53aca7515f1) (w 0xe542244aeb95d6 0x218c266886096df 0x20ec566881496ef 0x2c5c4084b7990b2))) (q (q (w 0x13e25bdc855106e 0x4d42204b7d8316 0x49c42d4b7f8242 0x4d609a81209703) (w 0x11f60b4816108f9 0x1d725c1c62515f1 0x262423e8063002a 0x14a23aec01906f6)) (q (w 0x16ea5c2c25904a2 0x219443088210aaa 0x21d25c3c8631086 0xbfe412887705fe) (w 0x2e262f082df08fd 0x2daa3aec75d1312 0x1fc3ae801516fe 0x115c40c475d970a))))) (q (q (q (q (w 0x5a40b0847a96ff 0x2e2c3ae80109717 0x68c118475d88ee 0x2dac16f85e08347) (w 0x445c2875d05bf 0x202a23bc4771716 0x2e36428875d88aa 0xe545c7c2b10899)) (q (w 0x262423c84af0676 0x4d605581349723 0x2e4e44089971109 0xdea5cac12710a1) (w 0x1d1e009800f0e8e 0x21a25cbc45310a1 0x35c2264b99955a 0x2e760da88b09737))) (q (q (w 0x1ed237bc5030ded 0x2e245c84b9f823e 0x4d42204b899312 0x2e245b581611723) (w 0x216c46888589743 0x3c3da4ba390ae 0x2e9e2568ba58026 0x17c25d4c7c11061)) (q (w 0xb7c5d04bab8aca 0x2e86041833885bf 0x216a5d6c9e101f5 0x156c42c4baf85aa) (w 0x165c0484bb190aa 0x1104054844c9767 0x3c2058b58976b 0x27864f0878e96b3)))) (q (q (q (w 0x11fa5dbc2590a4d 0x11e23a3c9890e8e 0x11f45db87470206 0x233c2e241039312) (w 0x1ec1ca8bb488fb 0xb7c0818259111e 0x2e4423d474788ee 0x11dc5c58ba6919f)) (q (w 0x40c5c588cf0e8e 0x1ea081c47705be 0x293a3a3c259111e 0xb7c23b8b631186) (w 0x260c2264b918206 0x1d1c1ca8a850882 0x40c16f84770656 0x1ed216fcb891716))) (q (q (w 0xb7c23b837516b2 0x2e245c581031722 0x4e40b081208207 0x176c520828885bf) (w 0x5c2fb84b316ae 0x2e3c19d44778032 0x5c16f848108ee 0xfac4c483951302)) (q (w 0x23bc24042df8206 0x1f20b0c08102c2 0x2dba19dc2810506 0x124416f4477895e) (w 0x104c00942df8206 0x21a43c788608bef 0x115440c474790c6 0x21725acc86916af)))))) (q (q (q (q (q (w 0x9f403c4b89824e 0x26040814b8b84f6 0x2e3e25784489303 0x12b45c8c011174d) (w 0x113a196c32d0892 0xcb41a0816502d2 0xcb614281a682cb 0x260608184911301)) (q (w 0xa1c5d3c2850f69 0x5860b48160976b 0x4c25985830829 0x1d1a20ac3310666) (w 0x137c383890d08a6 0x1f5c42647479352 0x221c43f882b10f2 0xcac118818f0e8e))) (q (q (w 0x5941868251049a 0xd941b58303082a 0x13f41cd898106c6 0xb7c08188bd0a16) (w 0xcae102852c82cb 0xb7c08188bd02ca 0x40c248898106ca 0x1056173848082cb)) (q (w 0x1d1e19884b30025 0x22f418186090bb5 0x26041b182df171e 0x17da0b2c10302ca) (w 0x223c174848102d2 0xba61b2852d170a 0x17de128824d0461 0xdea196c2790659)))) (q (q (q (w 0x1052447c3eb0922 0xcb42fb44158e8e 0x22f413f83030682 0x594081850d082a) (w 0x2604174816106ca 0x159443e410385be 0x155443a416190ee 0x218a0b0c1610ab6)) (q (w 0x204477416588a6 0x48216fc479119e 0xc5442b42e9801e 0x2ea426384de865b) (w 0x1154433434190ae 0x11322fbc817082b 0x11fc03187478ee6 0x26224c0c37b1312))) (q (q (w 0x2aca16fc47905be 0x58c09a4bb78156 0x2ee65b58ab302c7 0x11fc03183950e8d) (w 0xb7c5dc837b1312 0xc8442142df911e 0x1d1e562807886f7 0x2ee623c816308fd)) (q (w 0x45408d874700cd 0x2eee5dc84408e8f 0x14a25dec2030a59 0x2a43da4207840e) (w 0xb4a5e0c44d177f 0x223c4c04bc39556 0x2f1618d88409303 0x4fc1858ac51781))))) (q (q (q (q (w 0x26041bc8ab31482 0x223c5b885e10b62 0x13e216fc2df072a 0x2f062c989818386) (w 0x14a208dc11b00f1 0x2f262c78bc78402 0x211a3e9c58f0fa5 0x21625e5c8550ebe)) (q (w 0x2f2c2ad884b0ebe 0x149c129852c9797 0x176423b860884a7 0x212a16fc88f05be) (w 0x2d240cf4bcd861e 0x2f3e18782d49693 0x3c08b8bc900cd 0xb5411f81fc97a3))) (q (q (w 0x29fc41041fd85ae 0xf043c342d7901a 0x2f4e06684408f0f 0x21525e5cbcb0bcd) (w 0x2b5c42e4bd5862a 0x2f5e057803695af 0x2f6642b80b71071 0x2de42c80b71075)) (q (w 0x2f525edc77308f5 0xcb62f5832d0aca 0x288a5eec45310c1 0x259c4e64bdf836a) (w 0xc3c42349cd88fe 0x209445c883697c3 0x21d4532882697c7 0x20409a4be59092)))) (q (q (w 0x2ee45b588ef17cf 0x212c582881c9773 0x2fa62ad85ba960b 0x207c41885550395) (w 0x2f660938bd9016e 0xc2452083df1399 0x21021efc88f0bc2 0x49c40f885512ca)) (q (w 0x143428082b3166e 0x178430382ef07be 0xb7c23b888f0bb2 0x94c2cc42df86d6) (w 0x3df8a4e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,140752186941637),(5,1720545490481111087),(6,20669964333),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,130306960498860),(14,17716936713),(18,1062978720179380399),(19,1004406083547381919),(20,66527702040612),(21,14314907612571175788578),(26,11275534473),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,1459212463857246274),(33,10805821592),(41,15089778950057228369924),(42,127558851878951),(43,140204444131481),(44,210015244574799),(45,1724210330074572507794143667339268),(46,1751954682080706564),(47,544994935116832809),(50,112712626946228),(51,13691617436),(56,14942214005766452543494),(57,810737553594581141),(58,1391674411291320345),(59,140202699243687),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,16107577515),(67,113262516822174),(72,1071983718733037726),(73,100065961246871),(74,102266125508775),(75,178126521458757),(83,15384953866938338148371),(91,8855274923878597517424),(94,170432825581606),(95,1148547113099509926),(97,10182981046451145187346),(105,810733705035423890),(106,4685981958111276548134),(110,1252017190694215698),(117,819742003801809042),(121,8053252101),(122,14462675234789779685392),(125,1612358492768493638),(127,828755250974539926),(129,1062977619862528191),(141,986394981894971547),(147,139650057699387),(151,175926021586973),(153,129660688624812113319378964),(154,102265185853589),(167,210015244001311),(172,130869688240410236721250326),(173,279256165802967076),(176,1080992568865448047),(177,122608030015637),(178,128657088520298),(185,10805821596),(186,131953275027624),(192,14295400541),(193,3947868974391180419094),(194,12080996517),(200,279798931323641768027426439172),(203,169328347815977),(204,188186834760201105790816354310),(207,10773132750418941878306),(209,71333560148283137287602339),(210,6936804533563573993620),(211,98967322140834),(212,1630365194897940554),(222,10846928735012546469922),(224,7010591510958125162646),(228,17114652855),(229,508967238213476393),(230,819750800968704162),(231,828749203123650696),(232,1035927981531652258),(236,16711614633),(242,108206535583824275447799906),(243,101716705083529),(244,569483248557709473859642834972),(246,210015244656719),(247,8892159402627806052505),(254,777516413555760094552778883098),(255,7010609527555657932954),(259,8781713157804248031390),(261,8892402629444485013660),(262,2089281327771039405301756061679620),(268,11216124833512066236456),(269,175929175818285),(270,175926021562405),(272,140203907580091),(273,136354341511253),(274,1513271052884099148),(276,130857655943341),(284,96725281694003295951323168),(292,981897980142665818),(293,1720444884227842110),(297,129758144315567),(303,14227283985),(305,162730741145638),(308,11216124826914795126824),(310,77380144857966262831407277),(313,131953275027628),(314,131955422773452),(329,16712081592),(330,210470662604424519479910858758),(331,11806425146921314607145),(333,959381083128357000),(340,3449189),(342,169328817643561),(343,3449173),(345,1589431),(347,98964569808937),(353,139641936584745),(357,112161730027669),(358,3023207),(363,96721887745345894692323388),(365,195720250826797),(367,8707912661913830965434),(372,7600896323567142273179),(373,8707921670763829551291),(379,954815353442451480),(383,72544183289024528348135492),(387,140753663074477),(402,210015244214303),(405,1062978718233223341),(406,115461049885353759654928478),(413,13893124279),(414,12819095702),(416,107603031859696990631264314),(429,229253677883459),(441,179225630400578),(445,7822239212209657339963),(448,140754199847065),(452,130857454854351),(468,1873523836016967716),(488,7343049350197241128486661276581930),(493,126034501605920164077453380),(494,16107839691),(495,76775645045663053291045066),(507,1657386792527847503),(508,14899667103),(513,8855491124149307170868),(514,1724948480231120921),(522,136353669906457),(527,2089281327771555914135819929124868),(529,100066162573463),(535,14351972259497553444882),(539,13135468935901245513764),(574,66524480446484),(581,175925820301343),(582,14499559723433250127876),(583,121510733455532),(617,231454378991683),(618,1387168615258095669),(625,23891640325),(631,131405465313438),(637,136905372786872),(652,90069069184355891866329122),(673,13134590733973505613865),(674,3416427),(692,13208350698567593484326),(697,1153061707239186583),(704,1085498917339250839),(709,1076489519061254295),(727,1153061708111470767),(731,4685981960860928032809),(733,572017632728244265),(734,140754602672239),(736,28991832146),(741,140754603040975),(744,508965588677836870),(758,1720444884026638395),(762,140203907522741),(763,136353670168696),(770,14899470489),(773,14351864145614343290884),(774,14315015698961427202052),(775,14499438098204019703812),(776,1769969080590188548),(777,14647012050793696116740),(778,14794586003383372529668),(779,14942159955973048942596),(780,14794631044877875544068),(781,15089787958356128956422),(782,1657386792527724585),(783,572015983461122086),(784,38387564232380473602957353),(785,3514709),(786,3547457),(787,122053911363639),(790,3252489),(791,3350793),(792,130857387475113),(793,14499483139698522718212),(794,14610163604140780027908),(795,14794640053176776130566),(796,14942204997467551956996),(797,124825059142337090847719446),(798,14351918195407746891782),(799,234990830374753901008364115624510278187226418355765254),(800,14610172612439680614406),(801,15975321743688248623139),(802,126941195970631135958483012),(803,98966449619093),(804,15052948534298516406290),(806,3219733),(807,14647093112288856678418),(810,3252503),(812,3186971),(813,3219739),(816,28454961234),(817,28253634642),(818,28723396690),(819,3514715),(820,3547451),(822,3219749),(823,3252517),(825,3186983),(827,3252519),(831,1603402427918024807),(832,2433145),(833,3547433),(834,3186987),(835,3219755),(837,215509514117186),(842,3285297),(844,117269973957713831009583108),(845,3449141),(848,3547445),(849,2547833),(851,3449143),(853,131951596798037),(854,3383611),(855,3416379),(858,3383643),(859,126454038577237),(860,12175256455500821782597),(865,4685968442362444611616),(866,3416411),(868,3219781),(871,3252551),(873,3187019),(874,3219787),(876,3318091),(878,27985199186),(879,3252569),(883,1720545490481111071),(884,117572721930475793989894150),(885,140204444598494),(886,229251731456020),(887,195720318345284),(888,139650997330046),(889,1116999371088609400),(890,4683302148164768178871033038794696302478278660),(891,616566079247609626062098907298),(892,34156139324222143325405216),(895,3800299527601094262825),(896,3514721),(897,1058466322244468931),(898,2892097),(900,140754602025023),(901,115708633757849303062952971453800430747652),(902,581655),(905,107761266991175),(907,197370860912702),(908,132507057496213),(910,3383659),(911,828755250907390100),(913,3481963),(917,277331515939561721611654660100),(918,270248416926629930),(919,195720317820963),(923,1441184320042999840),(924,16711999672),(927,27716763730),(928,11363577187812560371741),(929,126458065518694),(930,169330495365149),(931,589330793994154389098380648603),(932,113261375897751),(933,14295793821),(936,210015244632155),(937,8781708644858772160675),(941,1144045709810909342),(942,102264782626874),(943,1720444882952609847),(944,572015983461122130),(945,195720318378052),(951,16711606441),(952,702645664576864392),(953,102265051635863),(954,121510330605755),(955,1720477324451766366),(957,1441321209710420013),(959,229254751756307),(961,175925887361063),(963,1062978719441445071),(965,140203907596478),(967,1720444883825385534),(969,990909028493385881),(971,878300893853974677),(974,175928236294204),(976,109411956125732189210689610),(978,486445388564701225),(979,8191340768108593004690),(980,210015244501051),(982,1612358492768493606),(984,1585318752055590937),(986,13020446866),(990,860289795624386711),(991,210015244501023),(992,837761893560393765),(994,1053963822665654466),(997,127558315794568),(999,17114652846),(1001,9408902456310104449197),(1003,572015983460802601),(1005,4685968444563615531070),(1007,38387453497865138430500919),(1009,53171411944246874040440440586586079236),(1011,106663500832919),(1013,1153061708514443471),(1015,1703910586891928834940339568640004),(1017,1657386792662171727),(1019,25636626463),(1021,6789163014333828087944),(1023,1818831),(1025,1148544913472209071),(1026,1657386792661917765),(1092,139652204839033),(1093,117111143178393),(1094,13289054361),(1096,8120975442),(1097,14462598659850004201478),(1098,1582191371073917402547305542893572),(1099,4169459615448154292292),(1100,1892574),(1101,1720444884026351671),(1102,1148538865957069002),(1103,1148547112361484495),(1104,15906726044),(1105,3383607),(1106,3088695),(1107,544992183921860649),(1108,15503532198),(1109,108209781791925588034134052),(1110,1062978719374139562),(1111,229255355883602),(1112,1612350796187099174),(1113,1582216129875072045039775274549252),(1114,66527366266918),(1115,1071985916615409820),(1116,169328750534697),(1117,130307900022971),(1118,14832853164),(1119,1396172513494884393),(1120,3481957),(1121,999920078253678739),(1122,1252017190694215701),(1123,140203705983135),(1124,3481959),(1125,2941239),(1126,4058765638005240029222),(1127,8191345281055881379998),(1128,66528037658692),(1129,140203907727582),(1130,140203907596495),(1131,999920078253695163),(1132,17181548747),(1133,1062978718233239739),(1134,1607854893543809118),(1135,1616818657256849444),(1136,1630363545428901930),(1137,131404995747998),(1138,1630365194897940522),(1139,119860459299015),(1140,1342104578082299938),(1141,14130485216627453763609),(1142,195720318345252),(1143,128656686538949),(1144,255045269358160792482652389396),(1145,17614096474918247351157474233877225490),(1146,1892502),(1147,116554340130821),(1148,140753260740789),(1149,15571148966),(1150,572019281996005458),(1151,175928236294192),(1152,1228871),(1153,20669964293),(1154,16175161575),(1155,195719982514212),(1156,140202431004822),(1157,3022969),(1158,3383679),(1159,69827109306427),(1160,572023680713678910),(1161,2924853),(1162,136904768397481),(1163,66524010545172),(1164,1153050712055963829),(1165,210015244476478),(1166,4058747620859293655081),(1167,170978017976361),(1168,20737441874),(1169,3481897),(1170,3449129),(1171,1724940787072729136),(1172,572008833682415657),(1173,2285845),(1174,210015244632119),(1175,210015244378174),(1176,1144036913717887150),(1177,23892639749),(1178,136904768397465),(1179,16711590057),(1180,3448953),(1181,140754199945369),(1182,3088705),(1183,210015244501047),(1184,196828621234246),(1185,3137657),(1186,4685968447312394436646),(1187,14647124667723489001476),(1188,130857387474983),(1189,2629943),(1190,14765695181),(1191,69825297047590),(1192,2531625),(1193,10182981049200192692242),(1194,8560329690579020873890),(1195,1564831),(1196,16175177884),(1197,3416421),(1198,69827109437534),(1199,3416373),(1200,2629941),(1201,140754199961781),(1202,463908148705927209),(1203,120960977551519),(1204,3800335546501367627784),(1205,4685968442364458041376),(1206,15973810407),(1207,140754603008207),(1208,2924841),(1209,1612358493171146790),(1210,196819494158374),(1211,196819964190790),(1212,1612358493171146822),(1213,23891599365),(1214,130869688371029469389119510),(1215,2941049),(1216,1071983718196175017),(1217,819742003801809045),(1218,1117025214779031651),(1219,140753663336636),(1220,14228742341),(1221,470968576149796767899684002923542193684484),(1222,169328750534692),(1223,140203907727550),(1224,175925551824927),(1225,1720444883825385527),(1226,121508518387863),(1227,195720653922372),(1228,170982581846078),(1229,572017629976780838),(1230,195720251088973),(1231,1607807609510068232),(1232,14764843069),(1233,1612349146650714147),(1234,170428262178838),(1235,126458065084500),(1236,15705358435),(1237,77077839544019370745839802),(1238,59380205240356),(1239,2040049),(1240,140203907711196),(1241,140203907711164),(1242,210015244476475),(1243,70730351788226115544826010),(1244,130857655681180),(1245,1153061708111863998),(1246,1071983718196240547),(1247,15838453821),(1248,1818695),(1249,1720444884228071518),(1250,17180762173),(1251,1657386792662171689),(1252,14765695171),(1253,1697979112692179042),(1255,1612350796187099206),(1256,1144046254264148023),(1257,1148554259388022904),(1258,8191345281055881330840),(1259,1333127614860410888),(1260,1414164371814653978),(1261,1612349146650828835),(1262,824251651280019592),(1263,3449191),(1264,1616862092395864126),(1265,3137847),(1266,13208364209366475661353),(1267,9150512897751291936888),(1268,1387155418031357977),(1269,1603340847884443689),(1270,140754602614943),(1271,117108794171540),(1272,140203907670238),(1273,1603450799047221293),(1274,195728975347780),(1275,911220592425490498433657045040),(1276,14899732639),(1277,14294753301),(1278,117111545970883),(1279,70730351788226115544768659),(1280,17114800369),(1281,170439200981047),(1282,3547447),(1283,210560637919254),(1284,2089298664070889265111775794298884),(1285,1603343596931948585),(1286,210015244632123),(1287,3481969),(1288,1724940787072499760),(1289,15503966403),(1290,169328347734036),(1291,4685981958111276613694),(1292,572023677156548650),(1293,17181909223),(1294,1818647),(1295,3023169),(1296,1153061708514156719),(1297,170428262178854),(1298,1049439878985752726),(1299,14832804012),(1300,140752388325595),(1301,2292105426830165765949484571869188),(1302,131957302050973),(1303,11585127268431583174682),(1304,140753260478620),(1305,196819964190758),(1306,1058459725174702275),(1307,116558434082900),(1308,74772227088453),(1309,140203706245310),(1310,1818819),(1311,1622111),(1312,13691756725),(1313,210021687222382),(1314,1720444883825385566),(1315,1053958868621434964),(1316,170427993694255),(1317,14898749463),(1318,140753663393979),(1319,122058811130002),(1320,851282594758877330),(1321,136904701313193),(1322,136901614280841),(1323,860287595661549730),(1324,175926021685273),(1325,1878127502678458450),(1326,25703497810),(1327,4685914399168258334775),(1328,51509836377268881918439900659446841350),(1329,1148549311249539162),(1330,4169428064409286533161),(1331,15121510078609214046209153087049875460),(1332,140754199961753),(1333,1703885825068828578298268649308164),(1334,1396185707433091094),(1335,175926021586969),(1336,1441214007326769193),(1337,130857723322443),(1338,1724940783850954777),(1339,10293580449398241935364),(1340,995415378645057725),(1341,1657386792661942313),(1342,15121652085187000624538223610226065412),(1343,1441214007192395801),(1344,1720444884228071486),(1345,169328750534676),(1346,120960574496915),(1347,229254751805507),(1348,108207347312616165104844870),(1349,14899667097),(1350,778263),(1351,162731278016529),(1352,1878118149178957860),(1353,202317723713553),(1354,959333247660498980),(1355,1878118149178957865),(1356,140203907522747),(1357,59380205240388),(1358,15503646873),(1359,995399983804268701),(1360,14351949740946371952644),(1361,76775645036643200524779588),(1362,119996808533136885667880984),(1363,1391674414445535273),(1364,119860995498074),(1365,3137851),(1366,139654620758101),(1367,145655974592827369775372087065332959723524),(1368,1067457028019355804),(1369,14698586260),(1370,128657827389637),(1371,13691756731),(1372,1603340845535633449),(1373,66524480446500),(1374,66524480446505),(1375,202317723713613),(1376,66527634972754),(1377,83419239239165634297397269),(1378,1071986469458256035),(1379,1062180362358285082164988190740),(1380,1342130966160039973),(1381,176475643224084),(1382,382840057146810393),(1383,116560447348790),(1384,136355146301539),(1385,12765570287955625025562),(1386,139650997346430),(1387,1144016572148334655),(1388,228706941911095),(1389,14499523693536048365572),(1390,140753663336629),(1391,16175186151),(1392,98966247743540),(1393,8855473082259450224692),(1394,28253675602),(1395,1085496718383702182),(1396,12282175583),(1397,9150639029325103300719),(1398,1878035133500973082),(1399,1035949972367810662),(1400,140753663393973),(1401,8855473099851636269140),(1402,8154289629232989634696),(1403,98966248038452),(1404,1441214007326613529),(1405,116559507824680),(1406,140753327792309),(1407,15839232093),(1408,1333094629511577608),(1409,162731278016519),(1410,792354167407191735342417231925),(1411,8117553791813352095893),(1412,12765570287405265018909),(1413,136901614297225),(1414,1044943978355826841),(1415,990909028090732696),(1416,1892375),(1417,8670969634721742938284),(1418,1067474072261599404),(1419,1441185969578876953),(1420,1441221703706779673),(1421,179225630400581),(1422,27985068067),(1423,1044931881915932808),(1424,231451224612900),(1425,1607847196761096233),(1426,130857387237542),(1427,109414427615381),(1428,1342104577746755623),(1429,544997684701659216),(1430,20871659602),(1431,990912328102273181),(1432,1148549312122437783),(1433,113261375856791),(1434,76775645036653097337471014),(1435,594280738954618922648581144628),(1436,1724175665335251888982071854546948),(1437,10920936392637465042980),(1438,2292112849937298661624139822972932),(1439,1333127614860410916),(1440,115463853794963160203485239),(1441,1589429),(1442,127005808066706),(1443,127558852567206),(1444,1541591888941272553707278082113540),(1445,8523355142587185389704),(1446,130857387450534),(1447,1085498917607686295),(1448,127006948999314),(1449,959374484850278546),(1450,100067236446375),(1451,139648178307157),(1452,139652205052030),(1453,1387212592636002324),(1454,1765472632016846924),(1455,2924665),(1456,140203907334319),(1457,1058467972988494019),(1458,210015244574767),(1459,792351145424765184929977245737),(1460,69827109437495),(1461,1053963273782206618),(1462,66527836299302),(1463,15638184133),(1464,140753663516892),(1465,74962256307203669542961260),(1466,210015244476471),(1467,1053968770869780564),(1468,72542412176404673762861118),(1469,96722551909212737309032510),(1470,130857387475107),(1471,139648178307193),(1472,9372062984418702459000),(1473,1950120765219479577),(1474,129758144225455),(1475,594281949503887124852529684564),(1476,1144016572014461054),(1477,13020602527),(1478,116560716038202),(1479,17114554566),(1480,1004423127252713630),(1481,13135225826743652696132),(1482,9371900854832117121108),(1483,116560715784250),(1484,139654621462654),(1485,1622039),(1486,13208377722364716572713),(1487,986394983572717723),(1488,932350138709885086),(1489,9150666053125849776186),(1490,113261375930526),(1491,13020651666),(1492,837768498012176421),(1493,14093884488297558556734),(1494,1724948483452756038),(1495,94909827262544455701856282),(1496,8855473085557985108026),(1497,76775645036653653402173598),(1498,1589435),(1499,120410818699411),(1500,8634067138823836876949),(1501,990912328840593594),(1502,1062978718233108643),(1503,106663500767381),(1504,1148544911861473449),(1505,1724912746170376234),(1506,837769594772381754),(1507,1071986469458272429),(1508,1148547663123570861),(1509,115461271246282647860666462),(1510,1080963973643755579),(1511,1414163272303042586),(1512,5172598827662191161713734290989203),(1513,120960574529689),(1514,1035930177400258623),(1515,106663500800151),(1516,76775645036628912645668991),(1517,8191345281054069194903),(1518,126458065264742),(1519,1396172513293557801),(1520,1035927976698961979),(1521,11364230276286700634171),(1522,579425458335557319527531774011),(1523,113811936993429),(1524,572019281995685929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2109208,get4 s2109208 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2109208 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fa23bc31b1099 0xc6c423488f8b8a 0x27464e8884a939b 0x1ec03e80791765) (w 0x103c20984f880fb 0x270c2aa89269767 0x20e455e8826924f 0xc0c2f04beb90fe)) (q (w 0xb7c14387b497db 0x212216fc2df050a 0x94c0094bef8636 0x21223c3c9670f0e) (w 0x104c2dc4bf1927e 0x270c4e845b9880e 0x1d8a5f9c5eb17e2 0x14cc43f888311ba))) (q (q (w 0x208246ec87f1106 0x179a5fac8330336 0x15945f8432d865a 0xaa41a04bf18bce) (w 0xd0619681270ece 0x2ae63b18ab9104d 0x2ae655c87631071 0x2fde25684b10025)) (q (w 0x11fc4b382e314a1 0xb7c00b83650bc2 0x11c41298bf685c7 0xb7a129c2df05c6) (w 0x2594426496786ea 0x4c2c2826c97f3 0x12cc25a86030736 0x9b617188bd05be)))) (q (q (q (w 0xcb20ffc30303fd 0xcb624f88891286 0x16ec1cdc2771099 0x21e441583410aca) (w 0x142c196887f110e 0x259c24f836b09fa 0x22f416f8bf703fe 0x9b408182e308e6)) (q (w 0x2374443426d84a6 0xdac24f8aa308a6 0x94c257826d12ce 0x2e22136c50704a7) (w 0x72c41942df97b2 0x2cd2196c82110c6 0x20a443b884b036a 0x2e744658bde8683))) (q (q (w 0x20b4440884f10ba 0x7fc45e44b390f6 0x209c0da884883ff 0x277c26d8a330a66) (w 0xbfc5f987670552 0x12cc1a089a902c2 0x7fc16f82770682 0x1404226874907be)) (q (w 0x12b425883950a1a 0x40c1b5826d095e 0xb8c2398471093e 0x89c296410384a6) (w 0x40e0818b6e83ff 0x94e41081b51085 0x217442a89931081 0xc5456b426d90ae))))) (q (q (q (q (w 0x21e45fc882a85c7 0x21e407d887e85ff 0x11ce00789e6872b 0x22f246ec38306d1) (w 0x123c23d49678606 0x11de23b88869327 0x179c4e8855b1399 0x277c07d49e78bd6)) (q (w 0x2a8e1fb83fd0e6a 0x9b259ac7230ed1 0x28420f426d941a 0x2f664ec89a502a2) (w 0x23825fbca0d10a1 0x1b541aa8b29076a 0x3d426f85370d0e 0x2a3c161805f0336))) (q (q (w 0xb0e16d824307fa 0x19e40608a150379 0x1c418d899d0c1a 0xb0c3ec88210c7a) (w 0x55c1fe803105b6 0x2b6c36e42c38486 0x20cc07a89a30cf3 0x25ec16187dd1036)) (q (w 0x257c4ad89a908b6 0xc4491874f0a8a 0x90c2b2895d01f6 0x1eb43a6890d0f1e) (w 0x90e2e287551192 0x16cc161c103087d 0x90c2488a2917f3 0x90e2b2895d093e)))) (q (q (q (w 0x11142f080b516b5 0x257c5ee8a298922 0x14c42e281030e9e 0x209441b805f0336) (w 0x3d2121c9a90486 0x1d3c4ae85e90cf2 0x268c274874d121a 0x22ac2e287551192)) (q (w 0x17143aa88c91246 0xbf41a540f58336 0x1ca431e8639029e 0x53e10d853f0e4e) (w 0x18f439389f30a7d 0x86c18f814e8437 0x24344af80f50ade 0x22ac3ac86250e9a))) (q (q (w 0xf5c3aa88c91246 0x1d3c4ad84df00be 0x28a4431819b0b8a 0x1714081874f12be) (w 0x209c02f819b0a62 0x1f1c3cc88751072 0x26a42cd82430fea 0xff41af837281eb)) (q (w 0x53e32086cf0dba 0x55c1fe81b30062 0x9dc3f0421b8f1e 0x243407d821b0487) (w 0x1d543a681b51192 0x17145b6895d0e9e 0x53a10dc9a90aca 0x1e3c1fe831d02ae)))))) (q (q (q (q (q (w 0x1d34464890d01f6 0x53e2e2874f0eaa 0x86c4ae87d90f5e 0x86e07a89a90aca) (w 0x2f742488bf915b9 0xa9a10dc0f50436 0x23240da84ed1496 0xa9e3a688a30eaa)) (q (w 0xf5e1b589f50205 0xf5c44584571025 0x594447874f12b6 0x3d64d480f50436) (w 0x13b210dc8bd1625 0x136a29fc0330062 0x15c451943d987b2 0x114c3f441b38366))) (q (q (w 0x39c1038a4e8cf3 0x112422583870706 0x115c15382f68e4f 0x210a153c4c5093e) (w 0xc6c42882f784fe 0x171422982a7062a 0x892153cbdd15f6 0x29042f047298dc2)) (q (w 0x22ae21083f0911f 0xeec210849507e1 0x24fc17b43f18a82 0x243c3a68851121a) (w 0x13a2487c4530b8a 0xa9c48749a387ea 0x22c046834e854f 0x27ce22b87d4921f)))) (q (q (q (w 0x20424fac01d03bd 0x15041614a2988ae 0x3d607a82a70922 0x68a153c3c311b9) (w 0xa1c37941a38406 0x8940b684c291bb 0x1dcc2254a4b9126 0x88e111884c95f7)) (q (w 0x112c0748b4f0e4d 0xa1c14286f28e4f 0x25d436783729627 0x1b744648641084e) (w 0x16ec35286a90ae2 0x1b3e26281b517be 0x216c36787271099 0x20ac3fe87cd1626))) (q (q (w 0x40c15384a9094e 0x10fa367c867093e 0x40c36787278922 0x2b1445688dc8d9f) (w 0x176c45e85b1040a 0xa422d8ca41111e 0xa84352895f0872 0x213423b82ff036a)) (q (w 0x20ac0cd886710f2 0xfc42d8883d04fe 0x205a17fc0f50206 0x2f7c1cd45b188aa) (w 0x1ea441e87670d4e 0x20ac17f885b1252 0xbfe07a88790d9e 0x24a4033830310b5))))) (q (q (q (q (w 0x223c222883d027e 0x1b3c17f84910bc2 0x3d4415887907e2 0x16ec11142ff8206) (w 0xbfc43f85651056 0x127c07a886710f2 0xe6e3718a4a8447 0x219c22a888d102d)) (q (w 0x21344ef839506fa 0x187c2f381b50ece 0x21fc2b2882b0446 0x1c9c07a887905fe) (w 0x9dc41e42238206 0x1d9c34d88b905ff 0x15942dd8a0d109a 0x216c415887910fe))) (q (q (w 0x15042d980f5149a 0x3d6111854d117a 0x112a111c9cd0bd1 0x8c21f8ca4f01be) (w 0x3d20d0c1a10406 0x11c419540f58a16 0x2ca41e84471917a 0x257c21b86dc8a9b)) (q (w 0x3d45cc443792b6 0x187e04f80c28b67 0x256c1eb87270b65 0x21ec26285c50e9e) (w 0x2d0a07ac0f5110e 0x115c40a45b3947a 0x19be337819e8d9f 0xe7a371c91911f1)))) (q (q (q (w 0x53c4ae48dd84ea 0x243413c826c829f 0x58413b85c50e9a 0x9b607a86090dc6) (w 0x177248cc6090dc5 0x3d448c49298c12 0x105624884149233 0x67c35c86d90ce1)) (q (w 0x16941e9821d07ea 0x13741ca89db0a36 0x1514507862509b6 0x1da43b682a913be) (w 0x11dc3c787670eca 0x21e42ad84c5109a 0x246413b887f0a66 0xa2c28781d308b6))) (q (q (w 0x9b613680f51106 0x21921caca0d172d 0xbc450c43d388a6 0x2b8c4dc885503e6) (w 0x16621fac5510ab6 0x9ac4dc852d081a 0x28c2042c549010a 0x19c607a8609092e)) (q (w 0x24341ca83f507a5 0x19c418185c50e9a 0x3d424888bd092e 0xf5c0f2439584da) (w 0x169420b84c50ab6 0x256c50788c903cb 0xfd62ad874f0eaa 0x105e1ca80f51251))))))) (q (q (q (q (q (q (w 0x228409f844507a5 0x256c1eb86090bb2 0x21dc26285c50e9e 0x19c620b839501ea) (w 0x28342f5892f0c7d 0x3044af86af121a 0x171423e874f0e9a 0x20dc4308bd510aa)) (q (w 0x176231fc7f10f86 0x1b6607a8609072a 0x24662e2804107e9 0x110431f80f50a1e) (w 0x14c445088bb027e 0x105c17786710db2 0xe56136845b072a 0xaa44ef8a0f03c9))) (q (q (w 0x17720f2c7670ed2 0x18242ed88a1092e 0x12542ec441781ea 0x2b24146463f956e) (w 0x5f411e86170d1a 0xd7c5d782d3014a 0x198c357897312f2 0x1d9c3b2869b13be)) (q (w 0x1e7c42d8315141a 0x156c262883d0f9a 0x29445d863e814b 0x220c20b82ef0c12) (w 0x3d4288839510f2 0x53c43e435f84da 0x5843fc87c910ee 0xfd42998164829f)))) (q (q (q (w 0x2f740a780410b8a 0x17121cac5df0922 0x24640a743f587ea 0x26a430483950a62) (w 0xe5607a850f06be 0x127c4868a8b0445 0xe542e2895d0e9a 0x88e07a835f02c2)) (q (w 0xfd455b853310ad 0x243450685d9092a 0x5840a785c50e9a 0x143c1af89a90082) (w 0xe5607a86090446 0x1041ca853107e9 0x143c1af89a9029e 0x27341a5439581ea))) (q (q (w 0x127c26086251516 0x1714595895d0eb2 0xbbc1ca88750a66 0x5844d4814f0446) (w 0x11da0a7c0f506be 0x29143c7849f1516 0x584287804103ca 0xd7c43f853310f2)) (q (w 0x53e07a814f1106 0x11ec22580af14a1 0x88e2298a36815f 0xe560a7835f8922) (w 0x40c1ca843f0445 0x53c3674395829e 0x1b441b943f581ea 0x67420d805306aa))))) (q (q (q (q (w 0x2a4c2d2880512f2 0x23244bd88ed0dde 0x1d3c3aa895b141e 0x2bdc1fa85c50ab6) (w 0xe5429888a1024a 0x2daa1cac26d029e 0x88c220843f0c8e 0x9b40a7835f072a)) (q (w 0xd7c0a78a2886bf 0xbbc31f80a486bf 0x21e413686090bb6 0x144407a835f1106) (w 0x23b414a84da814b 0xfd645d85dc872b 0xe5220bc8a1092e 0x290c23d4395898a))) (q (q (w 0x11041ce864703ca 0x1154433855b087e 0x14c4450849703cb 0x53c40b826d014a) (w 0xd7c43c80f51106 0x14cc20a81e4814b 0x220c40b80a510fe 0x9b40a7835f10f2)) (q (w 0x1c9c43440a581ea 0x2ec14a40f588a6 0x256c1eb80f4829f 0x21ec26285c50e9e) (w 0x169a052c0a5110e 0x283c2af8a33046e 0x124416140f59192 0x8de25783f083cb)))) (q (q (q (w 0x17e2136c0df006d 0xf0c3c342c3895e 0xe7630180a486bf 0x27e21f8c28500f5) (w 0x15cc2254415895e 0x17ea260cb8f095e 0x1304052450f866a 0x4c4db439d873a)) (q (w 0xcd423942e985d2 0x177e5ef884c8983 0x21e231fc3e10901 0xe0c4db45df8bbe) (w 0x19c62258b8f0ee6 0x112a367c7490895 0x57c22546d99666 0x26ac3a4478788f6))) (q (q (w 0x96420a844b11c6 0x24a6178847c9233 0x8a248cc9190bf9 0x13343d0497b8782) (w 0x81c5e8807a8f43 0x27e61c38b8e936f 0x286640f8b3b1081 0x1d1a4d5c4111355)) (q (w 0x11e408a83bb1142 0x124423d88cf16c6 0x28a6158844a919f 0xe5251bc2f11075) (w 0x8dc05d82070a62 0x1d14178880908fa 0x1edc3f0882f159a 0x20c15188471086)))))) (q (q (q (q (q (w 0x105406b87bd061a 0x2dbc153844b1476 0x9ec13e80369487 0x9f65b782a70896) (w 0x28a60528a290bfd 0x35c18682a31081 0x28a42258a3b1486 0x1d3c4af895b119e)) (q (w 0x2942e2874d1146 0x131441b427d84fa 0xf561ea83d89453 0x210c1ecc4551011) (w 0xa0c1538a4e9487 0x22f42a481030502 0x35c4d28ace9497 0x17143a688a30896))) (q (q (w 0x292e2488a4b172e 0xd2c11a814911e5 0x1e1c52848f38692 0x11e429185e10166) (w 0x2ce13e8a4b08f6 0x216440f82671431 0x154c0d4427d90aa 0xef409084808a47)) (q (w 0x28ea1dec081002e 0x2041de833b0672 0x17fa19cc497014a 0x105451d433b866e) (w 0x29419c82e9077b 0xba624b84950166 0x19c219cc3350bfd 0x2cc05282e90106)))) (q (q (q (w 0x2e82174c497092a 0x28b42f044158102 0x112c1de8773015e 0x29417480af88f6) (w 0x2182174c39d0166 0xe0c1e345238a46 0x112c3b980630892 0x292e4d586709433)) (q (w 0xba40528495092e 0x103450c4a518166 0x294450cc47b08f2 0x209a059c0b305d2) (w 0xba643a884917be 0x29464258bdf1051 0x13042ff4ac590ee 0x2f241de84728983))) (q (q (w 0x152405980a512f6 0xcec260497b917a 0x23b40a7828e8677 0x1a944ad895f09b6) (w 0x1dcc29882a3024a 0x112c11b820701ae 0x11ca0a7c4c5077a 0x205a11bc747136e)) (q (w 0x20f41788acd029e 0x219c43c87fd0f9a 0x21341878b63119e 0x227c23d885b0676) (w 0x9ec05980a512f6 0x8dc45081170de6 0x11ec44f8b630166 0x2944bd84790776))))) (q (q (q (q (w 0x8de38e8730829f 0x28ec22582b10829 0x125424b8671014a 0x53c05780a5029e) (w 0x2b32057c0a5073a 0x205c433884d061e 0x112c070849101d2 0x20f4059885b0f0e)) (q (w 0x2942c7858d08e6 0x11ea0a7c0b3015e 0xa9a08dcb630236 0x46c2e98b8b0206) (w 0x11cc0a786e304f6 0x2bc052858f0b1a 0x292c05740b38166 0x2cc24b8495014a))) (q (q (w 0x29605980af1432 0x2be23c89950901 0x21a2059c8d508e5 0x21420a7c8630aca) (w 0x252c5ef42b186f6 0x271c16689e48677 0x5842a98880859b 0xe0c1e380ae86f7)) (q (w 0x2dc442439d870e 0x13060ca88f2877b 0x16da2b2c30f17b1 0x14cc4e345b78a66) (w 0x18c24a8bda8ce3 0x49c42a46e3878e 0xd9c140803a8de7 0x112c07380af0892)))) (q (q (q (w 0x1bcc5f483bc8e3b 0xef6093881f1082 0x1c742d985071712 0x27445bc46f3814a) (w 0x1434379471d90ca 0x2de443246f3814a 0x1dce4e3881a8e8f 0x215a3c3c5331071)) (q (w 0x227e40f88310396 0x21dc41d891f14a1 0x56a467c82910b2 0x2464375497b8336) (w 0x29605286f30c02 0x173a379c1270eb9 0x24c2254919858e 0x26de5968bde932b))) (q (q (w 0x44a19dc33b15f1 0x18042e446598cb2 0x1722525c0a51433 0x2c4e0528a518c0e) (w 0x2cce40c8acd107d 0x1254225839d0891 0x1d1e18a8746873b 0xc2a59dc3e30a9d)) (q (w 0x4de59d85e1026e 0x11e409b806115f5 0x4de1ce8b1308f6 0x4dc23d82771329) (w 0x2aac4ec4137873a 0xb7a1cec315141a 0x4dc2e782c7058a 0x4de5898a4b014a)))))))) (q (q (q (q (q (q (q (w 0x293a3a3c74710b1 0x175c2e981a10162 0x24c0f3847b117a 0xe9458580f90592) (w 0x2bc1c183dd1312 0x112c22485cf0b92 0x4de0528b13026e 0x29541ee89890749)) (q (w 0x4dc22585cf015e 0x224a09bc0a51626 0x6dc27541a18aba 0x2341a841b78abe) (w 0x8bc00d41e78116 0x1ae61e786b88037 0x2c52171c2cf05c5 0x13941bd422f845e))) (q (q (w 0x124e2498bd286f7 0x2ee24cac3871695 0x13440db443d887a 0xade14582b6836f) (w 0x2fca02dc02100b5 0xf8c47344d18bc6 0x244128852f170a 0x17e425c808709f2)) (q (w 0x161c16189bb12de 0x8be00d822e8123 0x23b2161c59b06f5 0x9d21bdc53d033a) (w 0x142452843e987d2 0xb5c4b088b88a13 0x218a16bc2f11042 0x654535496f8aa6)))) (q (q (q (w 0x5124ddc28d051e 0xaec0e04117822e 0x70629982cc828b 0x125c55b89590bb5) (w 0x292e3038a4d092a 0xfc4526c3c30a5d 0x2462527c58f0412 0xa1c5274a518a1a)) (q (w 0x17644b385da949f 0x98613085a692cf 0xd424f5cb2313d5 0x17f2535c5a7143e) (w 0x12d625a8aab8666 0x249a23ac47505d9 0x5842f7492784ce 0x11d623a832a95f7))) (q (q (w 0x11c61af847105d5 0x11c445085d3165d 0xa1414387b50786 0x11c420b896688e3) (w 0x259e28685c8882f 0x112c1b380930901 0x249c40e4b0b8892 0x2fba493c8491096)) (q (w 0x2bec4e68afb148a 0x2124299884a95f7 0x1e1e3c3883a9627 0x35c15181611331) (w 0x20724ccc31b0896 0x20bc424884b0396 0x26660b08999162b 0x20b444082c30395))))) (q (q (q (q (w 0x266441f887b110a 0x11241c187b504f6 0x21d42dd88269333 0x1d143d782949647) (w 0x1dcc4e384dd0ec6 0x1a6c15483410a66 0x243c3b48a0f0ece 0x1dfc3b686250636)) (q (w 0x26a457d87651646 0x209214ac161162a 0xa521a0c8770ce2 0xa5624f827f04f2) (w 0x20b444082c30381 0xa5443d8885109e 0x26a4528827f1332 0x29445c341c1882e))) (q (q (w 0x105c0e0886904fe 0xa564f080fa8383 0x266625684b11721 0x1f1258ac1cb1049) (w 0x3ac240847b0102 0x24e2258b0b0126 0x1aae35b89790d55 0x1aac430897910c9)) (q (w 0x2d6457d876713be 0x25dc1a088748d57 0x1d9c3b489df141e 0x1aaa1a0c16115f6) (w 0x12c4075844d06fa 0x70413f8093093e 0x11ea049c287082e 0x21520e0c4810f8a)))) (q (q (q (w 0x2f544088837159a 0x964526807a882f 0xa04141833f04a2 0x71c01c4251856a) (w 0x113412882830706 0x1bca0e3c0e3057e 0x26643b781c704ee 0x94604981370962)) (q (w 0x94441982d710a1 0x12c44cc81c70e8e 0x24c3b7813704ee 0x24c3b782771712) (w 0x1dbc13b82de838f 0x1c0a0e3c093038e 0x113406f803707ae 0x10d414740df86fa))) (q (q (w 0x20cc58b885084a3 0x21a215fc2b1101a 0xb5e42e8ad71666 0xf6416fc31b0545) (w 0x25e41be844d01ae 0x277c31282bf082e 0x2f2c3b3876d0d4e 0x24dc528871d05ae)) (q (w 0x71c0498137093e 0x207c2dd8840857f 0x25e426280de85af 0x35c0b58a2481bf) (w 0x21541338a6d069e 0xcfe5ea8825108e 0xac6158825301a9 0x297a06fc27b01bd)))))) (q (q (q (q (q (w 0x23b439781f500b6 0x14cc47285b7124e 0x131401980df05d2 0xac418a897901aa) (w 0xaa419f855b05ae 0x15143b389df0d4e 0x2f2c3b686250eca 0x2b1442c40d58516)) (q (w 0xb142e780d501bf 0x2f2c3b386a7077a 0x71c0498137093e 0xa9c37840d5857e) (w 0x1a94262895b07ae 0x12cc1628bdf0b9e 0x21ec442884f105a 0x24c06a885d1712))) (q (q (w 0x204206ac2bf038e 0xa9e5ea882515f2 0xe8c1d083e504e9 0xdf4211844c84eb) (w 0x156c16b8315142e 0x1a9c31280df054e 0x127c5e587670eda 0x35404981370962)) (q (w 0x206209bc2bf038e 0x2214427882d0676 0x4dc42e8ad710f6 0x24c0e382bf01aa) (w 0x2fc44e685ea8127 0x24e4d7809281ab 0x1e643e387f51165 0x53e0a78860826f)))) (q (q (q (w 0x2e3c22586010ae5 0x266a049c093095e 0x14720e3c1b50ab6 0x102427842a7899a) (w 0x13bc27842bf881a 0x2284175433f89ea 0x235c2a485e085d7 0x81423a43a18436)) (q (w 0x2adc45e84971142 0x155443143a3892a 0xf5e2cb86f6877b 0x13d427882570b2d) (w 0xa145a8844884af 0x112220bc8c307cb 0x27fc1f244358726 0x105c21a84950746))) (q (q (w 0xd9c01d43e58126 0x11e423d811d067e 0xe401d84f4882f 0xbac1b382568073) (w 0x105c17384970902 0x1e43ad403b8072 0x1e617282eb1372 0xf5c12c825509f1)) (q (w 0x125c03c807d06ce 0x9fc173847b0902 0x17a201dc2870076 0xea03cc51b166a) (w 0xee1f28093050a 0xcfc04388e309e5 0xb9e538882c80fb 0x24a175c63f13fd))))) (q (q (q (q (w 0x230a01dc03b086a 0xea175c11f05d6 0xef4432403b9496 0x140c13f8b54877b) (w 0x2ecc207841309e2 0xf5e01d80930106 0x24a1f2cb51067d 0xa1c1f284178a02)) (q (w 0xf5c01d84b10126 0x104c278403b850a 0xe3c27843d7881e 0x200c009438f8b22) (w 0x24c01c838f00fa 0x16441c440138076 0x4c00880930076 0xe619888028027))) (q (q (w 0xe400785910dd5 0x4a007c0930076 0x24c01c800f082e 0xb1439c400f8076) (w 0xec257800e8027 0x3c30084b4801f 0x24393400f8076 0xee5f188548013)) (q (w 0x1f635488c912e9 0x806100826b04b5 0x9ae00b80190511 0xa264c9848f161d) (w 0x4ee0b9813b13dd 0x66c0b9c2f102b5 0xe3e0b7834a8713 0x22e21f2c6e3015d)))) (q (q (q (w 0x12bc44c440f954e 0x11d65168ab0882f 0x2fb20a2c3350289 0xda2247c4910a92) (w 0x1ffc4774369870a 0x12bc248872708f2 0x10f621e8ab28967 0x486033848f0241)) (q (w 0x48403084930511 0x11ec39383790966 0x11ea090c4af0922 0x47458784910f26) (w 0x12bc248847b0242 0x12445db847a8243 0x2282090c4af0242 0x29045428043022e))) (q (q (w 0x10e0648491111e 0x4841ba827b0f69 0x46c02140c98e4e 0x12bc06480150922) (w 0x12cc39383790242 0x1f7454787d88087 0x15f427e84f68193 0x46e19985fe822f)) (q (w 0x1762090c66f0d11 0xa32144c5dd08ea 0x103c40e447585de 0x99c4fa448f905e) (w 0x13be17986328967 0x272a279c58511a5 0x2ddc43285c50aa6 0x13cc527886110c6))))))) (q (q (q (q (q (q (w 0x114c02184af0072 0x112c1c183e48073 0xf9604184af171e 0x189c42140398072) (w 0x28ec18684530086 0x12bc01c858f0672 0x1ee140807a8073 0x20c1758a3d07e1)) (q (w 0xf94175c4af149e 0x9541c580be8673 0x1f212ac58f1476 0x21e442685df036a) (w 0x20ac02085b080fb 0xf744c483a500fa 0x219c1be844b015e 0xce412a80a50086))) (q (q (w 0x13cc01c82eb10b6 0xe62578449095e 0x1ec03ec3670891 0x1fc01c82830f4e) (w 0x1baa01cc2eb095e 0x10c01c80930b26 0x8dc4724039895e 0x14cc2ac81f7138e)) (q (w 0x2be0dd8a3280f7 0x8de13285350b4d 0x46e2ca811b08e5 0x1f8a059c4b50165) (w 0x8142954255825e 0xf0444e821b0ba6 0xbae1d183a08437 0x86e2c6821b0bf1)))) (q (q (q (w 0x86c239833305d5 0x9f65d4827c8437 0xbae4198b171019 0x2ba0c4c1890399) (w 0x2f845bd40af8abe 0x10c30282228673 0xe8625780390d9e 0xe821d1c2a31085)) (q (w 0x104422443a193f2 0xa0e14187a687cb 0xfc64d584151475 0xe44239811d0381) (w 0xe1c08d41c18726 0x46e224821b0382 0x12bc08d86030165 0x16c2059c3a10072))) (q (q (w 0x11cc02188670c0a 0xe61d084af0072 0xfc404084090505 0x205c56682fe8103) (w 0xfc4040890901c6 0xe44d58a3b061a 0x216c0218867095e 0x24a01cc3a10166)) (q (w 0xe60218039082e 0x13a2021c5850a1d 0x1b5c2a6408192fe 0xe2c12b40b38d12) (w 0x52c151411b895a 0xe408d414b829a 0x5362aa81a88237 0x70624884a310a5))))) (q (q (q (q (w 0xdc3a4858f0ea5 0x113425b84b90162 0x15cc22440378892 0x95e1638b588437) (w 0x2792141c42510e5 0x112217fc1b511be 0x12721d0c387096e 0xfc62ed83ef87de)) (q (w 0x2d22208c01b15f9 0x169c397821703aa 0x3c4148421791da 0x1a0c35082a503b6) (w 0x3c638387111146 0x2c5c1738a511031 0x14cc44041db85e2 0x22a443d80850dde))) (q (q (w 0xb4c0f9823103c2 0x289c2eb849b0ba6 0x63c41680b50882 0x1abc14688b9051e) (w 0x1afc35e82a90d36 0x2b5c44282f103b6 0xdac2e485cf0c0e 0x1bc441f8ad510ba)) (q (w 0xbe4061408586ea 0xa34148864d0136 0x1a94350862b054a 0x3c45488711003a) (w 0x6d4262890712d2 0x1404416887b0336 0xdac21880850a1a 0x20fc56a884f10ba)))) (q (q (q (w 0x22a2042c3750de2 0x14ec34c40f1838a 0x104c0f18b2483c3 0x39455984bb0f96) (w 0x2d1447a88990152 0x2acc2488b068153 0x179c50681c081cb 0x273415188468383)) (q (w 0x1d9c35389df09d2 0x252c0ed41c18382 0x213c42e8ad7134a 0x21020f1c885107e) (w 0xb9e41788091632 0x1db4353862505be 0xa1c0f18bcb0ece 0x180424f816701d6))) (q (q (w 0x5840e0428781ae 0x2ef414289a903c6 0x1ed406984410ba6 0x19c05880d70c02) (w 0x1124473837d06ea 0x2c7a069c379050e 0x2efc4c1807f04e6 0x34c030849b0882)) (q (w 0x14241438449072e 0x173c15e837512ce 0x34e2868919122a 0x12444ea81671305) (w 0x245448c80d31566 0x34e28685cf057a 0x7063b3869b1505 0x25e442a41e39796)))))) (q (q (q (q (q (w 0x285c41d427390b2 0x9cc171833903c6 0x1d9c3b689df0c4a 0x2b2c0ed41e39796) (w 0x20fc42e8ad705e2 0x2ad423881e3110a 0x180455980e5016a 0x174c29340e5893e)) (q (w 0x78c04241db8882 0x112c24f844d06fa 0xdd40ed80b5176a 0x1fc2cc837911ce) (w 0x112c1be80e50976 0x21622683870c02 0x21ec44082c3112d 0xce2072c36b110a))) (q (q (w 0x277c312827309d2 0x1ddc0b087670eda 0x2144d48bb501ca 0x1134225837d093e) (w 0x1804284837501a6 0x24542e782bd12ce 0x2d4a042c50d1232 0x24640428443015a)) (q (w 0xaf4054850d122a 0x180428685cf1232 0x128c422408592ce 0x24fc18d8a068153) (w 0x34e17182a0815b 0x2f12072c31b1089 0x2dd20edcad705c6 0xbd427741e3921a)))) (q (q (q (w 0x213c2ad8750850f 0x4ac1a842df908e 0xe4400412b82de 0x7fc03343518fda) (w 0x6c0a183eb06ca 0xec42b3851a83ff 0x2b7c070858086cb 0x28b41f7438791ea)) (q (w 0xa44264870a872f 0x198c17d82fd0a86 0x56c0d682a90d36 0xc6c49f894f0ece) (w 0xcfa0d6c2670336 0x26e21f7c44702ce 0x2e9220bc061040a 0x271414640118022))) (q (q (w 0x11c645085e0888f 0x140444c87cb04e9 0xfb416542758716 0x22821f6c43f0882) (w 0x25bc43240d181a2 0x12be45c882288e7 0x17aa19bc3370021 0x1eda123c5e7048e)) (q (w 0x12d60178031054a 0x13be25c84b70021 0x38c4ee815d01fd 0x14ba07fc0411516) (w 0x4c43f74095812a 0x6540018a15051a 0x1d7c5468a6c82bb 0x13d40d5899a89e7))))) (q (q (q (q (w 0x260400844f58aa2 0x13de25b84b90716 0x140e1c58bc10f9d 0x14260e284ff15cd) (w 0x220a0c2c18503d5 0x121442241eb8aaa 0x161c04a80be8a6b 0xcfe1eb833e812b)) (q (w 0x2caa111c2230bed 0xfbc22443d78a66 0x133c543454d889a 0x15c419185e88acf) (w 0x20b45ef885c8647 0x1ed22b9c87b109e 0xbf451540c7818e 0x16462c784ee8b03))) (q (q (w 0x164e19983310021 0x176a2cac455101d 0xf844734597945a 0x175e1638a528b63) (w 0x189452c8581069d 0x2dd4056876d01b2 0x106c3b788430636 0x1fa43dd87b1083a)) (q (w 0x20340b884a30f1a 0x24345ba82f68b03 0x219424185810df6 0x259c30088690c0e) (w 0xbde528800f10be 0xf622c0c4a30b29 0x29dc06e45f7927e 0x11ac1b081510142)))) (q (q (q (w 0x198c362817f08ce 0x2b43b38765129e 0x1de43b78a430bee 0x160421284550f56) (w 0xbdc528860116ae 0x1654007848312ce 0xbde17b800f14a2 0xbdc4198a5115c1)) (q (w 0x14f410b42f784f2 0x1094331421786f6 0x95c0ec4581898a 0x21443442578862) (w 0x297449f425784ae 0x14bc1f183c48bef 0x2cb415043e38a52 0x183c1b686328c0f))) (q (q (w 0x15744d185a486db 0x18fe0cd86ec8c4f 0x193631a8aa51671 0x15e62bc857b0021) (w 0x29a2bdc03d073d 0x29e42ed466f81ae 0x2f7c43546998bb2 0x1b3e0658af48d57)) (q (w 0x172c2d789ed0021 0x165e18485968b5f 0x2cf21f8c3f10bb9 0x172e188831305e6) (w 0x16dc18d827f105d 0x1532371c1cb1062 0x14041c588990826 0x20bc156881c8a9b))))))))) (q (q (q (q (q (q (q (q (w 0x1bb61908baa855b 0x17e2141c28310d1 0x213a378c5fb02d2 0xc5442942e785ce) (w 0x20d421288328de7 0x208c21288208e07 0x21ac21288608e17 0x1d2618786068e3b)) (q (w 0x1d462ed80650d31 0x95a1d8c3b1155d 0x1d423a9c9670c02 0x421cbc289072e) (w 0x1faa3bcc58d0b1e 0x16bc1cb4793896e 0x1e6618d815a872f 0x16ea3d3c30d0bf9))) (q (q (w 0x139440d883f15c6 0x13ac300870889cb 0x1a9438a8885117e 0x22bc0da87d7099a) (w 0x13ae4d7882910fa 0x3a384c3330021 0xdd45d340098012 0x124421f8b6b023e)) (q (w 0xa64185411f887a 0x1c9a116c13f045a 0xaf4529411f823e 0x140408d88988533) (w 0x46e4d7811f0126 0x25b208fc7471109 0x10b4584443d8a9a 0x182c02988e9094a)))) (q (q (q (w 0x1b1c36586850c7a 0x1d1e1b589068a9b 0x14041c584f512d9 0x1eae280843c89eb) (w 0x11c23ddc19b1359 0x46c2488ab3019a 0xc2618481a48f8b 0x1f1e2ee849b1461)) (q (w 0xc0c45d8a270bb1 0x254413147cb8f8e 0x744cf4263832e 0x18d4395862d11da) (w 0x2c02395c7f90f36 0x248c1be83e70af6 0x1a744788ab70bb2 0x1d140608a311142))) (q (q (w 0x21941b8872b024a 0x66c26285110f96 0x6d4131896506d6 0x3dc480897484c7) (w 0x219454884430e2a 0x21bc13184eb084a 0x66c4b2800906d6 0x212c46781b5098a)) (q (w 0x21dc0768a690b9a 0x2944414828b0f56 0x1f141bc8ab68013 0x22fa07bc0930e4e) (w 0x212c4e889e713c6 0x9fc131c88510ee 0x21bc2518a511052 0x180444287ab01ee))))) (q (q (q (q (w 0x180444280b70012 0x26528828b0012 0x127c25180a510dd 0x180413b888504c6) (w 0x20ec49d893504f2 0x1eac52888290012 0x2962628a968013 0x4204ac2290129)) (q (w 0x21aa05bc4ef1556 0x205207bc823038e 0x1ea45d841c78012 0x5407542298bce) (w 0x5600a812281d7 0x1ed200bc0170245 0x2ac3da40998132 0x2c605887b48157))) (q (q (w 0x1ed2062c0c50f69 0xe453140e781ce 0x98e2c385268247 0x2521b2c4cd06c9) (w 0xa7406940958b0e 0xb3626282cc81a7 0x279a1f3c4c50c4d 0xce442a44eb8bc6)) (q (w 0xde01c80368673 0x17ea028c051042d 0x59c2c542178c02 0x18f40f0861c8af7) (w 0x99c4c8812f04aa 0x136c0ca836c825f 0x10da2c5c61109ba 0x2ec14846278b7e)))) (q (q (q (w 0x3fe15d80fe8e57 0x1e6e2b1831d0bd1 0x24dc3dac03504e9 0x100411d863c8f9f) (w 0x6543138b1c8477 0x1f8e06082908faf 0x150c39584df0c9a 0xdec528881f0f82)) (q (w 0x1ee415489250d36 0x216426287890fca 0x193642880ed10aa 0x1eea114c4a30451) (w 0x14c41c0881f098a 0x109414586010ea2 0x1d9a3e0c85110a6 0x1f0442e82290c9a))) (q (q (w 0x193642a809310a6 0x40c115804103e1 0x2acc450822d0616 0xb1c08d87c50e4e) (w 0x24ec3ae41f18926 0x2e32116c8510c02 0x8b441889af0c9a 0xb3415c8840845b)) (q (w 0x154c299881f113e 0x1934418449390ae 0x193642089af04ee 0x19343e0c4a30bed) (w 0x214c2128855098a 0x24c116885d10a2 0xa6c159422d971a 0xd407484bb080e)))))) (q (q (q (q (q (w 0x214224844d05ae 0x101e42e88590ab6 0x101c528888d05ad 0x1d9c4ef827306fa) (w 0x21642ad822d0452 0x8a642e885508b6 0x8b442a808505ad 0x2eec1e182b284e7)) (q (w 0x214c08d849104e6 0x215442c855b0452 0x8a64d7885d045a 0x9ce3e3841111f1) (w 0x173424980ed0592 0x173424985af10b2 0x8b442c88550452 0x8a216bc2290c02))) (q (q (w 0x257c23a44078c02 0x2ea413e867d0f8e 0x29a449d84931062 0xb5c40584070b9a) (w 0x280442c8855045a 0x21411642298452 0x284412542298452 0x1ed2116c41b0ac2)) (q (w 0x2162125c22903a6 0xae439c427d935e 0xb5e39c82288573 0x9f4114859b04e9) (w 0x4ba13ac2d714aa 0x253c50786250362 0x2dd425187690eda 0xbbc17d87c510a6)))) (q (q (q (w 0x1f943dc8ba90f32 0x99c13a88310f12 0x175c40f89af10b2 0x8b4420831b0452) (w 0x216442e81db04ce 0x175c40f89af0c02 0x8a454e82291436 0x4bc4d7824a825f)) (q (w 0x13d2097c085103e 0x180442e822d83b6 0x140414e82290b92 0x2a743ae424b8452) (w 0x2144114824b1082 0x2e5c42d412f825e 0x12ac3df4229825e 0x9d604f89528497))) (q (q (w 0x5e5eb815f002d 0x5600b815f0029 0x113422480e1067d 0x57e093812e802f) (w 0x9f61c183751619 0x13a216bc0a50d49 0x1b62122c4ed048a 0x1fea19fc4ef0ffe)) (q (w 0x1040f781bf04da 0xb320dfc26f00fe 0x6820f7c81b0f0e 0x139441741a18abe) (w 0x11540e34407906e 0x101e2f18406838f 0x20fa208c8cb117d 0x141c41d8be90c02))))) (q (q (q (q (w 0x20dc16485cf0b9a 0xb2439c881b105e 0x11d457b883c88eb 0x17ec19884ee88eb) (w 0x140443d44938bf2 0x21ea272c8850586 0x99c0b942c38586 0x143c27741738336)) (q (w 0x13942a886eb0c02 0x4ec06280fc89eb 0x123e24788488a1f 0x2f922ebc47310c1) (w 0x10944db464d8aa6 0x1934414886f1096 0x175c1f882ef0d6e 0x7e453e898a8baf))) (q (q (w 0x18ea35bc72d05aa 0xa1c449810d01b2 0x107435786c50d6e 0x2be437c86bd0d76) (w 0x20942ab817104ce 0x1f0c4358811108e 0x21dc43a87950fe2 0x204c19d88488c77)) (q (w 0x2c219dc553104e 0xdf4226829b01d6 0x6d435488c912ea 0xcec414884b01be) (w 0x8bc2ee84830c76 0x175c57e853107d2 0xd42e682c90b2e 0x127c378811b0a1a)))) (q (q (q (w 0x4bc25b84f5061a 0x13bc11986010926 0x13942a882170dd6 0x2092075c5011352) (w 0xbc45f2864d081e 0x241c0893b0806 0x124c09784f501d6 0x140427285510c02)) (q (w 0x3ac280816081d7 0xa6e3d5816081d7 0x221219dc4051369 0xfa614d80eb1432) (w 0xfa416180eb1431 0x1c52075c7ab0536 0x10341e2429b814a 0xea2161c5290a5a))) (q (q (w 0x2960da819b014a 0x7414989d71109 0x108c31780ed058a 0x11341b981670da2) (w 0x9dc5a183530b66 0x13b44f283ff06fa 0x6d435489231192 0x9dc13c884f0ae6)) (q (w 0xea6416887b098a 0xfa600989af0f9d 0xaac5a343a98752 0xe144aa42ab8566) (w 0x49c0978285176a 0x14041d487390556 0x1c542cf89e48557 0x10dc3dd867b03ae))))))) (q (q (q (q (q (q (w 0x66c427873f036a 0x2e221c2c87b098a 0x20b441f838504fe 0x26bc442828310d2) (w 0xa0e1d482ab0126 0x213a1c2c3a9024d 0xe14097827f014a 0xea441f888504ce)) (q (w 0xa0c155887b105a 0xc7438b40a5935e 0x224a141c1b30ae2 0x43c53386110756) (w 0x12442f042ab8992 0x6600c82c2870b 0x214a161c0c50885 0xade4118835056e))) (q (q (w 0xea631a862d0965 0x7ea1d5c3f50bb1 0x6a41fac51f0ab2 0x18d4346861306ae) (w 0xfd21abc4c70c72 0xfa1e7c805079e 0x1b2c1e783570e8a 0x67430b80070d1a)) (q (w 0x257c2998029032a 0x1d54507874f0a8a 0x17143a6873f06b2 0x17721abc8d1098e) (w 0x21cc43482ef0922 0x27c2168429051e 0x1e8c3e8873f06ae 0x1d3426382cf1002)))) (q (q (q (w 0xd5e2e2874f12be 0x22141ab8279107d 0x2e621abc609110e 0x18241ab88810f96) (w 0x23444fd847c86af 0x21a442e82f1110a 0xd5c41f8887155a 0x9b43b843cf9102)) (q (w 0x6c02082270032 0x20640ff8a270936 0x221c22b84410886 0x257c178828f016a) (w 0x2acc44385c50e9e 0xf3c05a87c700ca 0x17143a7895f051e 0x2e241788aad10d2))) (q (q (w 0x21743048887107e 0xff4233401b86ae 0x20620ffc37307f6 0x2e4c1b584571116) (w 0x9cc5af8869110e 0x18244438aad10d2 0x1e5c221401b8036 0xd641ad435786ea)) (q (w 0x1f343cf889486b3 0xf3e1e18bb486b7 0x1132052c2570149 0xe4427c84490af6) (w 0xfd61ba844284af 0x7740d582571685 0x74c04680890192 0xff62e287551246))))) (q (q (q (q (w 0xffe1fe85010ff9 0x1ff4202c681151d 0x101620287dc881b 0x248c0ee81ab15cd) (w 0x23404485c50eaa 0x103e4d787fd07fe 0x156549805503b9 0x13c429388bd0b61)) (q (w 0x14c42a884170bc2 0x16b454987e505de 0x1b0439a88b903ce 0x19f4491892512be) (w 0x23404787dd0192 0xffc20787f903a6 0x130c382890e886f 0x180405284a3062a))) (q (q (w 0x23c2f085db0906 0x12ce13c87e50116 0x18941a7830f0485 0x12cc29885ad0e7a) (w 0x1f94046808b011e 0x283c02a424384f2 0x22435f86c1124a 0xd4202ac3ff011a)) (q (w 0x79c18a82ef0486 0x9e43f28055069e 0x1fe4046808b086e 0x1561fe87fd081e) (w 0x282a121c9af0ff1 0x1cf21feca8f12e2 0x1f8418787d51706 0x16a413c87e504ee)))) (q (q (q (w 0x23c2cd80eb0a66 0x1a402a8137011a 0x1b4024806b008a 0x1ff2121c243008e) (w 0x1afa121c24313e6 0x22c187834f1272 0x1f8413c87e5011a 0x287c1a743ff84ee)) (q (w 0x234045830f1526 0xb1427d87f901d6 0x1f8412183ff0ffa 0x15413c82770fca) (w 0x1541fe81368487 0x124035804500d2 0x90c3ee804700da 0x61c0d340558ff2))) (q (q (w 0x61e1218404826f 0x61c3fe89af00a9 0x61e0da87e080ab 0x27943f082770191) (w 0x277c49281d3098a 0x1fe42ad8a930e6a 0x12402a81e9135e 0x1ac023806d008a)) (q (w 0x258c06441a780d2 0x277c26289e50fc2 0x74c5498735124a 0x1540f489af0ff2) (w 0x11c03680450092 0x2004300806900d6 0xbbc4bd40c9834e 0x23413987c70fba)))))) (q (q (q (q (q (w 0xc344d780eb0c02 0x20040648551042e 0x236429341b5834e 0x121437c85310d32) (w 0x1bac24f81b50fd2 0x23c064855101d6 0x26bc3fc808d0116 0x2004300803906a2)) (q (w 0x69e20680c9834e 0x1ff20dac2770fb9 0x61a064c0c90d02 0x69c06481dd036a) (w 0x1540f4808d0112 0x11c03680450092 0x2a4a022c06900d6 0x67c26f40479216))) (q (q (w 0x115c07f87d48093 0x243a02ac0450fb2 0x1782034c5c5127a 0x81433c806b944e) (w 0x14c417787f50a52 0x16b40f385510aa6 0x1f9450786250b56 0x171418787550eb2)) (q (w 0x1f84046808f00d2 0x2263fc806d80aa 0x1543f0831b00d1 0x96c1608184811f) (w 0xcfc0df826f0b0a 0x115c3ea804104fa 0xd3c18684530fd2 0x23404587590c4a)))) (q (q (q (w 0x1143ec80890a16 0x2262e2808f1002 0x1f6404488a90fe1 0xc6c1a74089808a) (w 0x1543f0808d0116 0x3262a98b2a811f 0x1de04480770bfd 0x22c03b830d069d)) (q (w 0x1143ec81c3011a 0x23c40040778112 0x154403687f100ee 0x17143ac8625008e) (w 0x1545b081d0808f 0x1da02ac0890316 0x1a418680550afa 0x1fe43ac86251002))) (q (q (w 0x23a023c5c5008e 0x171402387590c4a 0x1140ec87d8808f 0x97a02ac0470ffa) (w 0x15416387d5010a 0x11c3fe80450fb2 0x21bc4d78870808b 0x1562ca885e808f)) (q (w 0x1ee2034cb010f5d 0x232413c8769141a 0x1f44018855b12e6 0x26bc3e4406d8c02) (w 0x1eda036c7b300da 0x2c0405e87af0ede 0x25cc38d8683140a 0x1f4403689af0f92))))) (q (q (q (q (w 0x1b6018802d0c02 0x1f3401880331169 0xa92036c06d0067 0x2814017c031005e) (w 0x1dc4b187b680ef 0x1ecc29f871b00da 0x1b42e640778066 0xaf425a406d8066)) (q (w 0x1c6c502803300da 0x1a0c03b80690a7e 0xc4016853f0e36 0x1eac3e1402d898a) (w 0xe2c00b4031805a 0x3c43e140338a0a 0x9dc3d9402d805a 0x17143aa89231606))) (q (q (w 0xb43d780310f9a 0xc435187cc805b 0x1a62be8ade8063 0xb43db8031005d) (w 0x2d0c06783f4805b 0xb6410a8518805f 0x28434686dd145e 0x100453080710146)) (q (w 0xc84536800b0dce 0xb4357889b0ebe 0x54226400b808a 0x20ac4db884c802b) (w 0x131443c803190b6 0x1094018406d90f2 0xc64338879098a 0x2c1203bca271299)))) (q (q (q (w 0x26bc41782e703e2 0x2aca044c12f05c6 0x22e248888f01a2 0x262a046c045083d) (w 0x832047c02d008a 0x11430640cf808a 0x616022863281a3 0x14a0c3c0450c69)) (q (w 0x11430c4053808a 0xb402280708317 0xb4022863680e3 0xb4022861a834f) (w 0x114016863c836b 0xb40228640837f 0xb402288928387 0x776016860a83a3))) (q (q (w 0x29f20f3c02d0c25 0x1bd20f4c02d008a 0x183a0f8c045005a 0xb430a420d805a) (w 0x1e0168006842b 0x90e016804514c1 0x12320c8c02d0321 0xb4550425b808a)) (q (w 0x9be0168ada84bf 0x66601680450331 0x282213ec02d128d 0x11437442bd808a) (w 0xb402e42e3805a 0xb40228a6680bb 0xb4022839a85cf 0x16e016805a86a3)))))))) (q (q (q (q (q (q (q (w 0xe521cdc0450ac9 0x28aa1cac045005a 0x26ea1fac02d008a 0xb412a43fd805a) (w 0x11401681ac84ab 0xb40228b38835b 0x576022815c87ff 0xdb6022802d06d9)) (q (w 0x172a0f0c04503c1 0x1141434405805a 0x1460228050850f 0x8ee022802d0475) (w 0x1036022802d0b15 0xec6022802d0761 0x103e01680450a99 0x68601680450341))) (q (q (w 0xb601680450555 0xd6a155c0450751 0x6fc0684045808a 0xea60ee80d086b7) (w 0x3421c7c2fd071d 0x107e0b7816d0cb2 0x11b413e8489030d 0x1634384443788de)) (q (w 0x157c130446f8b1e 0x38c0a289d2891b 0x3ac0f5887e828b 0x13a41fd87a083d7) (w 0x1d9c3b289df0a8a 0x13342ad8aa30bce 0x12d60b683f48967 0xcda0b3c1670845)))) (q (q (q (w 0xde44554335866a 0x289a19bc4990a96 0x2282211c5e10462 0xb5225bc5d317a6) (w 0x86c22544e5850e 0x9e01384ba8437 0x292208c4111739 0x85e2a8855b042e)) (q (w 0xfba274c6d301a1 0x226447a84fd0afe 0x19dc0de43ef95be 0x1d425744ed8386) (w 0x3da03ac2f11046 0x39407b44f58642 0x294440740f7908a 0x21442f44fb88aa))) (q (q (w 0x9fc15b44fb89f6 0x146613b80a509f6 0x6b424f8a131769 0x11c15b80f70f22) (w 0x208c41a80a50b86 0x14b628c884509f6 0x2b6229fc2550c39 0x208c41a819b0c4e)) (q (w 0x394296884509f6 0x13d2296c0a50a32 0x9e409785950026 0x146442284fb0a5a) (w 0x13d605285c3008e 0x203c1778bd308e1 0x13d442f8af90692 0x2942db886d04ce))))) (q (q (q (q (w 0x4ba28cc4fb1046 0x13cc2248363164e 0x17ac24f843f0882 0x1afc35d86a7121a) (w 0xc6c27a885f0a32 0x105c0974363814a 0x24342f4855109e6 0xc6c35f86bb0d4e)) (q (w 0x5d409b842289e7 0x4c15b8205004a 0x2be41a4880f05de 0xd8c513854909e6) (w 0x99c2cd84f510be 0x3dc18d85b710da 0x13ec052829d1046 0xae41c4883481ef))) (q (q (w 0x4bc27d882304ce 0x95209bc0a50de6 0x18944e385ab0a7a 0x28343b4876d141e) (w 0x4dc435855b0506 0x13ec41182670f22 0x1bcc09780f7108a 0x3dc422827f014a)) (q (w 0x2804023c5c3008e 0x176c51683f081ef 0x56c1868216826f 0x1520bac26705fe) (w 0x66c0ba884514d2 0x3dc43784fb1046 0x98c43584c505de 0x11c300869911b2)))) (q (q (q (w 0x1bfc2d7884480ab 0x15441a8279025e 0x1a6446c826310d6 0x208c13380470c02) (w 0xbbc07b886f09f6 0x1afc39a89f680ab 0x20d40cd81759642 0x15429885471482)) (q (w 0x99c023860105de 0x3dc43784fb1046 0x271c2a8849280ab 0x5d4178812f0e6a) (w 0x99c2ed85310336 0x3dc43784fb1046 0x85e023860100aa 0x1a6c2a189e90555))) (q (q (w 0xbec10b82a9124a 0x99c3c8819b02ea 0x3dc43784fb1046 0x4942ed853110be) (w 0x11c300805507e2 0x1a9c04886aa842f 0xc3c4078a6f0d7e 0x6940978845058a)) (q (w 0x85c41a827904ee 0x17741f885490282 0x11c30080550bb6 0x21bc27d882304ce) (w 0x29a4422405581ee 0x1d40ad880f061e 0x20d409782ef0336 0x15413987cb0f8e)))))) (q (q (q (q (q (w 0x208c13380470c02 0x15607b886f09f6 0x21ac57c8013101d 0x258c4228b9d061e) (w 0x189439a89df0c02 0x14cc13385a70e7a 0x72c41a8279025e 0x13ec411804701d6)) (q (w 0x15443680f710de 0x169c20780968027 0x154c3d082a7157e 0x25c00386ca808f) (w 0x66c48b4055832a 0x142c21083a480eb 0x124410180188123 0xb0a00cc499144e))) (q (q (w 0x256207bc4df06d6 0xe3451a415b8936 0x11c41e78b2e834b 0x3041d442178922) (w 0x1a1c0e842558176 0xa0e27786d884c7 0x11a0c4c24f0311 0x199c4ed83e7046e)) (q (w 0x1ccc39180f506aa 0x17443328a9b0e2a 0x93e26286dd0cc2 0x276c1f3820d0d15) (w 0xade38a873312ee 0xae639b894b1349 0x279216bc2d7117d 0x1ca214dc4c50536)))) (q (q (q (w 0x17426f42ff837e 0xb8e17180d080bb 0xd562b181b11335 0x91e125824703a1) (w 0xecc1d781f50751 0x44c32d81d08497 0x274094811086c7 0xf3e04d82a2874b)) (q (w 0xaaa1f8c1e70dad 0x1a6c2a181970e8a 0x66c3ca82a9124a 0x1e9a155c837104a) (w 0x1941a484930b22 0x14c42ed869905de 0xe40e58875138e 0x19613388370c02))) (q (q (w 0x15442de849316cd 0xaac35f873500ca 0x24ec1c08837104a 0x218430080ed10ee) (w 0x115c07f881080cb 0x61c04d864e8557 0x228c3bd82a314b2 0xa3c3ac86250e9a)) (q (w 0x229a207c74f12be 0x52c1a544218636 0x18943a688a30632 0xc5c150414b8eb2) (w 0x23dc13e41bb8376 0x219c21288ae862f 0x45e1c581168847 0x2da279c2c10e3d))))) (q (q (q (q (w 0x176a05bc7931442 0x2354205852b05ba 0xcc400885830a82 0x1dd411042dd8666) (w 0x20ac16b88788443 0x16142da850b09fa 0xb5e426830d107a 0xb5c00887bd0679)) (q (w 0x235216bc15b082a 0x88416b83350b72 0x289c115815b15ba 0x88648f85de82b7) (w 0x263c2c284ef0f15 0x198c0f8415b82b6 0xd941d9804683e3 0x6ac47d422b8f42))) (q (q (w 0x1a744918501167e 0x178c4d7884b05be 0x76c1c442d7908a 0xab219ec00f1082) (w 0x314142808912c2 0x1f1425b82ef06be 0xe416382c50236 0x2a443b240898882)) (q (w 0x10f442382df098a 0x20744d7884b0336 0x2114162882f058e 0x124404440c59432) (w 0xcf2044c5c9018a 0x99c162882f0072 0x26bc42582c7103a 0x1a5c48682d6818b)))) (q (q (q (w 0xb5e06282c7103a 0x1c1c48687ab05bd 0xcf642289af1096 0x150c26f84c904a9) (w 0xa4439583ff067a 0x212c15682fb05fa 0x3140cd82d70f0a 0xb1c40e8843135e)) (q (w 0xab6162882f109e 0x20bc0cd833d09bd 0x31415684cb103a 0xa4421c82c7058a) (w 0x20bc427819b05ae 0x210c163881d058a 0x257c22384dc855b 0x6bc59f867d12b6))) (q (q (w 0x9520d7c4c50336 0xdbc4ad863f06f6 0xbf409942d786e2 0xdec0c3812b02de) (w 0x2ec34e869f1182 0x18a431681dd0e56 0x19f435e81df003a 0x99c1b7837105ae)) (q (w 0x14f40c2412b8336 0x742d38abf0c56 0x10ec0ef85510182 0x188c34187330926) (w 0x137c387871112b6 0x211c26281af0256 0x99c07687851436 0x31442284250a6a))))))) (q (q (q (w 0x20bc0cd82ad0c02 0x212c163881d058a 0x1d42095c843135e 0x210417881750a62) (w 0xb14417819b0256 0x212c163881d04ce 0xab430080c5135e 0x1d9a095c739018b)) (q (w 0x24c42282df0b02 0x212c300812b108e 0x3142e68843135e 0x230400c80f6818b) (w 0x9ac298869d0bb2 0x210424787a51172 0x66c2e485071096 0x24ec4178381103a))) (q (q (w 0x31450d8847098a 0x212407581ca8033 0x1f2c00c40f79096 0x2074417850701ee) (w 0x3141c0893b0b92 0xdac01e87128033 0x137c0ef89790b56 0xaa449289df141e)) (q (w 0x13142ad87670ed2 0xb7c0f28012807b 0x156c4f58531007a 0x213c0628739108e) (w 0x26bc42582670c02 0x642e3881d0336 0x7b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1842008533760098308),(4,136905305038960),(5,1032557456617333661643936383000),(6,20669964333),(7,136903896236219),(8,13825851550),(9,16711893082),(10,119860056260763),(11,127558852591769),(12,1153058406019571766),(13,139654621692030),(14,17716936713),(18,1062978720179380399),(19,76775017775283808136290474),(20,66527702040612),(21,14314907612571175788578),(22,16451042332821105475138180444626051076),(23,14295670937),(24,614087780542433714377885417563),(25,15503532185),(26,11275534473),(27,1148547111287570626),(28,2089179),(29,11364230279586041364582),(30,75264229273496516202774581),(31,1459212463857246274),(33,1153061708514123951),(34,614054530138126393590352691218),(35,18482006821439823091943128905249836893707718684069031437418500),(36,881501563171890735469918748706),(40,7464808181607999058473310184767492),(41,1842014031989407748),(42,207996596505009609366944497668),(43,140204444131481),(44,210015244574799),(45,25692736060538478311809058),(46,14353170208199186464772),(47,544994935116832809),(50,77078208559971685878669414),(51,13691617436),(52,17114734823),(53,129756667805868),(54,74961887156150512749838418),(56,222656339492894),(57,810737553594581141),(58,66524010586132),(59,14295867564),(60,38387453542908282603651134),(61,508965585724760105),(62,14899830979),(64,544996034964373574),(66,16711852201),(67,113262516822174),(68,75264192519629305027960886),(69,1058466323251167413),(70,255039224581488759049782706180),(71,7017978670445036409790575547867140),(72,1085480223292858504),(73,136904634491092),(74,9408897950511454011578),(75,178126521458757),(76,13020446739),(82,17047691390),(83,15384953866938338148371),(84,981884782848499766),(85,106663500800149),(86,69825297047574),(87,1612350795918270511),(88,13020446871),(89,539067419000905798761328439263165797466151),(91,140754603090107),(94,170432825581606),(95,1148547113099509926),(97,10182981046451145187346),(98,1121512867662864438),(99,959373384130732181),(100,4464621031976413749328),(103,255039224581425708654999519236),(104,1747438439814627332),(105,1396255526421454886),(106,14094366441082954178654),(110,1252017190694215698),(111,93700606493219322716291184),(114,981884782848458815),(115,106664910143639),(117,136905305702511),(120,15503646889),(121,8053252101),(122,1914091971288031279),(125,1612358492768493638),(127,12282306713),(129,129758010237125),(139,140203907670182),(141,16712024283),(143,76775644937549720843386992),(144,11031387167450875600930),(145,140203772371034),(147,139650057699387),(151,16711630906),(154,102265185853589),(155,9445813958307351265468),(157,14295507102),(162,77078171589896503385333880),(165,207261968818207),(166,1630372891680661578),(167,9371999958215322099796),(172,130869688240410236721250326),(173,633902378285785682938703618168),(174,762596454446149970726236651524),(175,1144051207033487528),(176,1080992568865448047),(177,122608030015637),(178,128657088520298),(179,122607761555607),(185,508940846713184297),(192,14295400541),(193,3947868974391180419094),(194,1769956437951479812),(195,1783467236833591300),(196,100067035119783),(197,1805985234970443780),(200,34155142983842989261160452),(203,169328347815977),(204,2804202359321729925138),(207,10773132750418941878306),(208,1765473183786131486),(209,71335294173754012357468323),(210,129206509404355),(211,220457316237342),(212,1630365194897940554),(214,2576145822525533716545153916018692),(217,1612358492499599401),(218,224855362748446),(219,1612350795918204963),(221,170431214968879),(222,10846928735012546469922),(223,213860246470686),(224,210560436576276),(225,217708537167902),(227,136905304703061),(228,17114652855),(230,819750800968704162),(231,828749203123650696),(232,215509513912350),(236,16711614633),(237,139650460467263),(238,1751936541212688388),(240,1747458785141817348),(241,227057674706999),(243,1787965338231652356),(244,225330175238654026754770034692),(245,1080992561953177711),(246,210015244656719),(247,4868357715222646957350310314958900),(248,17780412352524943700969345087399485444),(254,777516413555760094552778883098),(255,104584111088182681240395842),(256,71939757092565227463319718),(259,8781713157804248031390),(261,8892402629444485013660),(262,1769950939722170372),(266,1805979736741134340),(267,1058466323251036347),(268,11216124833512066236456),(269,17181958366),(270,175926021562405),(272,74961887138102022064480297),(273,16644735128),(274,1513271052884099148),(276,14228602938),(277,275403362832066760837184323448685361310642763087495172),(278,76775977064511440669368375),(279,15906545853),(283,1657386792662163501),(284,96725281694003295951323168),(285,1751961284318208030),(289,767556374926401405311225364498),(290,1612345298024710191),(291,14463967798671241338958),(292,981897980142665818),(293,2170443155347414701820859834843140),(295,18777576772945729440268892567985643524),(296,1387155420044820533),(297,7822239234750920949799),(298,210472778704296257388619669508),(299,129208120008870),(301,1769965786551910404),(303,1751946989861617668),(304,1657386792662171695),(305,164382223220766),(308,11216124826914795126824),(309,107214867447988),(310,106663500783767),(311,1769961388371099652),(313,140753260683445),(314,10182981076688318988309),(318,1787979085415464964),(321,140201558392985),(323,1769956439092584452),(324,9445813958307485270196),(329,16712081592),(330,572015983460925502),(331,11806425146921314607145),(332,136904701305001),(333,7858808427987819995177),(339,13355938164705535516714),(340,3449189),(341,1035928530951544934),(343,3449173),(344,4300331404681091761832755601326164),(345,1589431),(347,8437762202817418392333456498638852),(348,265742618141655062),(350,255041340828965974745089818628),(351,127558852665547),(353,959374485789884569),(357,112161730027669),(358,4169459615997909983273),(365,195720250826797),(366,9445881516151193198779),(367,115461787755114508074049590),(369,314470321617926425320769159172),(371,225328059175747842285173432324),(372,93700385132288238238384187),(373,96721887799389088274432059),(379,1121517817478733993),(383,4132435506966810705950),(387,140753663074477),(388,6789217065226944618644),(395,1788045606406217762),(401,1720444883556589615),(402,210015244214303),(405,1062978718233223341),(406,70729982677683359057821780),(410,140201558532279),(411,132505447014602),(412,96722551909213838700118118),(413,572007184414973977),(415,17114185881),(416,594281949503752009164375441478),(424,970651380404358284346969915438),(426,4685981935568670810153),(427,959373935094497432),(428,27984961603),(429,23576857594774246886965252),(431,1062978719441445059),(433,27203708840586732533669906),(434,13355929156956256428111),(436,127007150604483),(438,118779507625996565514174468),(441,179225630400578),(445,1603343596663513133),(450,129757070663868),(451,16175128729),(455,175926021627933),(458,107598382906339412232339474),(459,633902377990534190018306957492),(461,52178486636574304610812633009831075844),(462,572017629775437850),(464,2089167),(465,11437936188882120327190),(466,1270046982769172501),(468,22972025741072761161400324),(469,140753260740795),(472,264946674236686412472698241028),(478,8855491114250145751124),(487,1396149973036474387),(488,7343049350197241128486661276581930),(489,131955623403632),(490,195719647174733),(491,544997684701651024),(492,100065759371318),(493,126034501605920164077453380),(494,16107839691),(495,76775645045663053291045066),(497,8781708644858772078762),(498,16040837327),(499,13578415989046484197455),(500,16711999669),(502,1067474072261460123),(503,1974503),(504,1490727762825199620),(506,34155032438489284604035076),(507,1657386792527847503),(508,14899667103),(510,6247190151800804306098338001993732),(513,8855491124149307170868),(514,4169328986866886074372),(515,72544035498905756379373620),(518,973128469260990032959909281796),(519,7646676417475157932903608860508164),(520,4169446102447497338921),(523,130857655820461),(527,27203635044604887640981508),(528,572023680042197033),(529,126039667234714750282424411),(535,14351972259497553444882),(538,15503966415),(539,7017946483096730252800011519868932),(567,1148549312391143611),(568,129207381754012),(569,8855491114249071943764),(570,819754099503464500),(571,1144050657008746559),(574,66524480446484),(581,175925820301343),(582,1657386792527913007),(585,140754603065531),(599,11364176226488867577909),(601,4685981960860928368719),(602,34155032438489284805361668),(608,3568263526443546791098777973054083506133753874),(616,14094393464879741657182),(617,231454378991683),(618,1387168615258095669),(625,23891640325),(626,118788546674723266513551364),(628,1490733261054509060),(629,14094393462680718401630),(630,23576045938032805247467550),(631,17114587310),(633,815244452025278612),(635,1148548762367156393),(641,17114652841),(644,1085496718316200105),(647,64382457960849614180630664),(657,109416273132223097295503434),(671,61150978456986390851348788222045265924),(673,13134590733973505613865),(674,3416427),(691,229255087349827),(692,13208350698567593484326),(700,132507192090782),(712,140203773485279),(713,140201558532283),(727,140754603040951),(729,1818805),(731,572019282264178729),(733,572017632728244265),(736,28991832146),(744,508965588677836870),(758,1720444884026638395),(762,140203907522741),(763,572011035054719031),(770,14899470489),(771,441397847620247590),(782,1657386792527724585),(783,10182981076687983411221),(784,38387564232380473602957353),(785,3514709),(786,3547457),(792,130857387475113),(801,15975321743688248623139),(802,126941195970631135958483012),(803,98966449619093),(804,15052948534298516406290),(810,3252503),(816,28454961234),(817,28253634642),(818,28723396690),(819,3514715),(820,3547451),(822,3219749),(823,15385264646099220725779),(824,1657386792662163497),(825,3186983),(831,1603402427918024807),(834,3186987),(835,3219755),(842,3285297),(845,3449141),(848,3547445),(851,3449143),(854,3383611),(855,3416379),(858,3383643),(860,1486237360290619461),(865,4685968442362444611616),(866,3416411),(868,3219781),(871,8154289642427397644424),(874,3219787),(878,27985199186),(879,3252569),(881,54406347864620273301405737),(885,140204444598494),(886,115457101728133599696740407),(887,195720318345284),(888,140754603065503),(889,981886981871714367),(891,616566079247609626062098907298),(896,3514721),(897,981901279079587892),(898,2892097),(901,981901278274281512),(902,581655),(908,132507057496213),(910,1035947775290556499),(913,3481963),(915,14698586308),(917,1387155418031357971),(918,270248416926629930),(919,195720317820963),(923,1441184320042999840),(927,27716763730),(928,11363577187812560371741),(929,126458065518694),(930,169330495365149),(931,195726291034148),(932,441397847418920998),(933,14295793821),(936,9445795935112345895092),(937,16711491710),(941,1144045709810909342),(943,1720444882952609847),(944,572015983461122130),(945,195720318378052),(951,16711606441),(953,111227816989079286699622452),(955,1720477324451766366),(956,140203773485214),(957,1441321209710420013),(959,229254751756307),(961,175925887361063),(963,1080992565509857332),(965,140203907596478),(967,1720444883825385534),(969,140754603090127),(973,210015244656687),(974,175928236294204),(976,13355951675504417628234),(978,486445388564701225),(980,210015244501051),(981,2040039),(982,1612358492768493606),(984,1585318752055590937),(986,1121528264114110616),(992,572011034853392439),(995,140753260683452),(997,140753260683451),(1001,9408902456310104449197),(1003,229253879078947),(1005,4685968444563615531070),(1007,38387453497865138430500919),(1009,1387155418031357981),(1011,106663500832919),(1017,1657386792662171727),(1019,25636626463),(1092,139652204839033),(1094,13289054361),(1095,129757137698997),(1096,8120975442),(1100,1892574),(1104,15906726044),(1105,3383607),(1106,3088695),(1107,544992183921860649),(1110,1062978719374139562),(1111,229255355883602),(1112,1612350796187099174),(1114,66527366266918),(1115,1071985916615409820),(1116,169328750534697),(1117,130307900022971),(1119,1396172513494884393),(1120,3481957),(1122,1252017190694215701),(1123,140203705983135),(1124,3481959),(1125,2941239),(1126,4058765638005240029222),(1127,72544035516921255206125680),(1128,66528037658692),(1130,140203907596495),(1133,1062978718233239739),(1134,8855365009067298291848),(1136,1630363545428901930),(1138,1630365194897940522),(1141,14130485216627453763609),(1142,195720318345252),(1143,128656686538949),(1145,435579043755315770397467999636953747382290),(1146,1892502),(1148,140753260740789),(1150,572019281996005458),(1151,175928236294192),(1152,1228871),(1153,20669964293),(1154,16175161575),(1158,3383679),(1160,572023680713678910),(1161,2924853),(1164,136904768299161),(1165,210015244476478),(1166,4058747620859293655081),(1168,20737441874),(1169,3481897),(1172,66524413337620),(1173,2285845),(1174,210015244632119),(1175,210015244378174),(1176,1144036913717887150),(1177,23892639749),(1179,16711590057),(1181,140754199945369),(1183,210015244501047),(1184,196828621234246),(1185,3137657),(1186,4685968447312394436646),(1188,130857387474983),(1190,14765695181),(1191,69825297047590),(1195,1564831),(1196,16175177884),(1197,3416421),(1198,69827109437534),(1199,3416373),(1205,4685968442364458041376),(1209,1612358493171146790),(1210,196819494158374),(1211,196819964190790),(1212,1612358493171146822),(1214,130869688371029469389119510),(1218,1117025214779031651),(1219,140753663336636),(1220,14228742341),(1222,169328750534692),(1224,175925551824927),(1226,1040448625804075144),(1227,195720653922372),(1230,195720251088973),(1232,14764843069),(1234,170428262178838),(1235,126458065084500),(1236,15705358435),(1239,2040049),(1240,140203907711196),(1241,140203907711164),(1242,210015244476475),(1243,3800470677031586553897),(1244,130857655681180),(1246,1071983718196240547),(1247,15838453821),(1248,1818695),(1249,1720444884228071518),(1251,1657386792662171689),(1252,14765695171),(1255,1612350796187099206),(1260,1414164371814653978),(1261,1612349146650828835),(1263,3449191),(1264,1616862092395864126),(1266,13208364209366475661353),(1269,4169459615997909966889),(1272,140203907670238),(1278,117111545970883),(1281,170439200981047),(1282,3547447),(1283,210560637919254),(1286,210015244632123),(1287,3481969),(1290,169328347734036),(1293,17181909223),(1294,1818647),(1297,170428262178854),(1299,14832804012),(1300,126455917600820),(1303,11585127268431583174682),(1304,140753260478620),(1307,1080962874132111419),(1308,74772227088453),(1310,1818819),(1311,1622111),(1312,13691756725),(1314,1720444883825385566),(1315,1053958868621434964),(1316,170427993694255),(1320,16711491737),(1323,860287595661549730),(1324,175926021685273),(1325,1878127502678458450),(1326,25703497810),(1327,4685914399168258334775),(1330,4169428064409286533161),(1332,140754199961753),(1333,4169459615995024244768),(1334,1396185707433091094),(1337,130857723322443),(1338,1724940783850954777),(1341,1657386792661942313),(1343,1441214007192395801),(1344,1720444884228071486),(1348,108207347312616165104844870),(1349,14899667097),(1352,1878118149178957860),(1354,959333247660498980),(1355,1878118149178957865),(1356,140203907522747),(1357,59380205240388),(1358,15503646873),(1359,995399983804268701),(1364,119860995498074),(1370,128657827389637),(1371,13691756731),(1372,13135135721761327120452),(1373,66524480446500),(1374,66524480446505),(1375,202317723713613),(1376,66527634972754),(1377,83419239239165634297397269),(1379,1062180362358285082164988190740),(1380,1342130966160039973),(1382,382840057146810393),(1383,116560447348790),(1384,136355146301539),(1385,12765570287955625025562),(1394,28253675602),(1396,12282175583),(1397,9150639029325103300719),(1398,1878035133500973082),(1399,1035949972367810662),(1400,140753663393973),(1401,8855473099851636269140),(1403,98966248038452),(1404,1441214007326613529),(1406,140753327792309),(1407,15839232093),(1412,12765570287405265018909),(1416,1892375),(1417,1080992565644075062),(1418,69519433242817182168825909),(1419,1441185969578876953),(1420,1441221703706779673),(1421,179225630400581),(1428,1342104577746755623),(1429,544997684701659216),(1432,1148549312122437783),(1435,594280738954618922648581144628),(1439,1333127614860410916),(1440,115463853794963160203485239),(1441,1589429),(1446,130857387450534),(1454,1765472632016846924),(1458,210015244574767),(1460,69827109437495),(1462,66527836299302),(1464,140753663516892),(1465,74962256307203669542961260),(1466,210015244476471),(1470,130857387475107),(1471,139648178307193),(1472,9372062984418702459000),(1474,129758144225455),(1476,1144016572014461054),(1482,9371900854832117121108),(1485,1622039),(1487,986394983572717723),(1489,9150666053125849776186),(1492,837768498012176421),(1494,1724948483452756038),(1495,94909827262544455701856282),(1498,1589435),(1505,1724912746170376234),(1507,1071986469458272429),(1509,115461271246282647860666462),(1510,1080963973643755579),(1511,1414163272303042586),(1514,1035930177400258623),(1519,1396172513293557801),(1520,1035927976698961979),(1523,113811936993429),(1525,9150639001840063955004),(1530,954862088324022309),(1531,14094267337698205089876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2109208 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22606280890b9d 0x2242e381d9007a 0xbc06240198032 0xf400c882e807b) (w 0xf642183d90033 0x17541af4089810a 0x1ed2062c491042e 0x3de4d780890032)) (q (w 0x21040ed8a750f51 0x22440e80191012 0x14c4081412b909e 0x20bc16489eb0b9e) (w 0x46c39383790116 0xf4044881d0032 0x211c4d7884b0ab6 0x268453f408b81ee))) (q (q (w 0x207400c8809138e 0x283c423855b0112 0xb7c3b686250ed2 0x212c2f1808b108a) (w 0x20ba081c0f7135e 0x9e418f819105fa 0x4ac57c8a7f0f62 0x40c2418a27041e)) (q (w 0xf400c88090f0a 0x18943b587010152 0x1d9c4ef81b30eda 0x178c045884505be) (w 0x22440e89af1096 0x2be2045c0f7108e 0x1c0431287b1080a 0x177439d873d0906)))) (q (q (q (w 0x2c4c11789c714d6 0x9cc57e884101d6 0xb24133817104f2 0x212c2e6821b093e) (w 0x20243c289af0c02 0x22440e803d0032 0x13b200cc08b109e 0xf62628975048a)) (q (w 0x2263e580c51769 0x11041bc80c700cd 0xafc1e4408b887e 0x235419a40a986d2) (w 0x10c27780c58f16 0x1a5432b40438c06 0x26c063c0dd04d2 0xd2458b81d50f06))) (q (q (w 0xc3c51189a50ef6 0x122c4398043108a 0x18944c6828f0f52 0x1d644af890d1146) (w 0xbc42cd874f0e9a 0x4c43885c510a6 0x40e347826881ef 0x189439b80c51089)) (q (w 0x4c43885c50eb2 0x4ce25f80f68257 0x5d600985c510e1 0x75404d80ef018d) (w 0x26943bd83490f06 0x18944c6828f1446 0x1d640a5895f1146 0xc3c0ba874f0e9a))))) (q (q (q (q (w 0xbc409580c5108a 0x127c07b40c590de 0x31643782cf018a 0x31e167813310dd) (w 0x54c04e812906c5 0xa3c16989d90482 0x1afc35e869b0d5e 0x31c1a540ef85e2)) (q (w 0xbc43d4892f01de 0xb3c3798943141a 0x4c43880c510e6 0x10642ab83d6818b) (w 0x44c32f818b034e 0x52404e823511e6 0x1e4416989d902f6 0xd243bd898d0d5e))) (q (q (w 0x257c147812d018a 0x1d64312834b0e9e 0xbc4009887102ea 0x115c07f880e813b) (w 0x12bc062c01310e2 0x21140ba874f12be 0xa8204ec09d061e 0x10fc42f40c78e5e)) (q (w 0x4a627483b481ef 0x9640b484130021 0x22e4e4808a8257 0x4c43880e51221) (w 0x4ce04682a4825b 0x17ea0a4ca3d04d9 0x52e2bb860305ba 0x5b44c885a30985)))) (q (q (q (w 0x14ec0c281d102aa 0xfcc19788450f22 0x54e19883330492 0x54a0aac25f0e7d) (w 0x211415181bb15fe 0x274429830d065e 0x1c043a688a30a62 0x17143ac86250eae)) (q (w 0xbec177801310e2 0x13bc2ff415385fa 0x27442985290412 0x16ac1a18a0282d3) (w 0x9fc42281bb0322 0x15442f98779028e 0xbf40a985db02d2 0x214c3c882ef05f6))) (q (q (w 0x283c298886d013a 0x17143a688a30eaa 0x2ed20a9c01310e2 0x176c0d7c5f3147a) (w 0x6ce298809d10a6 0x14a41028a271551 0x27442985e10366 0x6ce00988710a62)) (q (w 0x344262819502a9 0x1d3c4af874d0e8a 0x1dc42f4155843e 0x257c3c8828d02aa) (w 0x2adc1e683030e9e 0x21b40d9809d10a6 0x54c00988710b8a 0x1dc0a5886e80ef)))))) (q (q (q (q (q (w 0x21b404e885310e6 0xedc463801080ef 0x214c45b85270412 0x114c07b4153813a) (w 0x21ca07bc4db06d6 0xc1455b88bb02a6 0xfa0a9c09d10a6 0x1d1426284db06b2)) (q (w 0x106c1fa81d10d92 0x1de42d285a7028e 0x2adc1e681530aa2 0x1d3c4af895b0f22) (w 0x17143aa8a0f091a 0x21b40a5886f00ee 0x4c438809d10a6 0x276c106415390e6))) (q (q (w 0xbf423e88450172 0xfd41a981d104fe 0x2ed40a3841d0836 0x15443bc85a50b4e) (w 0x283c24688c90f22 0x52c43785c50eaa 0x4c438809d10a6 0x14a41028a268173)) (q (w 0x217c0d9c5e102ab 0x214c09287451142 0x174c0aa41cb813a 0x214c33f81558f96) (w 0x2ec1ca41d5813a 0x11f40e581d510be 0x17143a7895f12b6 0x72e05c801310e2)))) (q (q (q (w 0xe540eac0070c91 0x76626284dd032a 0x111410482cb05d9 0x69446381550492) (w 0x764214809910be 0x136c1b586dd06b2 0x5a42a38549098a 0xa1405c81cb05fa)) (q (w 0x1d3c4ad879102a6 0x214c43680770b8a 0x21cc0098871013a 0x6442738b2a8173) (w 0x1d3405180db0e7e 0x107406841538b8a 0x133c27381dd0b4a 0x136c1ac81d882d3))) (q (q (w 0x54c0b486dd12b6 0xa8c150877b0372 0xc34197838f108a 0x228c312848d0172) (w 0x1d343ac895f141e 0x21bc2e2874f0eaa 0x1e4443680770296 0x21c404e885310e6)) (q (w 0x5f41f840778026 0x273c458835d076a 0x151446487a10a3a 0x1d3c3aa841d0836) (w 0x13342e285530192 0x54e30180b68173 0x1e8411b82fd0251 0x27c2a28a0f08fa))))) (q (q (q (q (w 0x1d5420e841b000a 0x154c06480b90e9e 0x54c43785c51582 0x21c404e88530f22) (w 0x54c429409f8026 0x14cc43740b9813a 0x21cc03b809f0172 0x14a4170806a80ef)) (q (w 0x14cc4368587082e 0x289c21f406b8a62 0x214c2c38417013f 0x256c26d836b013a) (w 0x4c43885c50e9e 0x256c2df80f68173 0x4c43885c50e9e 0x126428280a88193))) (q (q (w 0x2744298bb50192 0x17c411845310be 0x256c2df84db06d6 0x4c43885c50e9e) (w 0x217c2df806b0172 0x214c0a9886f08a6 0x1ae0098871013a 0x105c5da8a271391)) (q (w 0x131c091886d0153 0x2e6439809d10a6 0x1d3405c806b0e7d 0x21ac22985c510be) (w 0x21cc009887100ee 0x31c05181d480d7 0x9e4429830f134a 0x10c43c884db06b2)))) (q (q (q (w 0x1b743a688a312b6 0x1ac41a85c50e9e 0x75203bc01310e2 0x10c40bc8b4306a6) (w 0x228c4d280a31446 0x77205cc5c50e9a 0x107c0f082d902fa 0x31e29d853d02de)) (q (w 0xd2c17a842f03c1 0x2e426f8359018e 0xc3c51189a50146 0x228c357895b0862) (w 0x1b743ac86250e9a 0x214a051c5c50e9e 0x1dc05180b984f2 0x20d42fa886f0f22))) (q (q (w 0x4c438887300d6 0x1dc13b884480ef 0x2d3203bc06b106a 0xc3c45182a10356) (w 0x17145a188530e9a 0x9dc435884504f2 0x20d403b84c50246 0x4c438887300d6)) (q (w 0x1ae00988711552 0x24bc00580030485 0x217c017880e8007 0x27441a845308ae) (w 0x2e4005c01310e2 0x1dec13488fe80ef 0x2114072812d127e 0x1dc41a81d3018a))))))) (q (q (q (q (q (q (w 0x1d64312874f12be 0x2d9402c81bf0d1e 0x1ac3a6890d0fee 0x108413f884480b3) (w 0x2c42980591046 0x4c438806b02ea 0x127c07285ea8017 0x2c4358899153a)) (q (w 0x4c4388457101e 0x5d43a6890d00d6 0x4e2ae87f28017 0x78202cc18516b9) (w 0x17c03a828d0262 0xbf4147406b8336 0x2762ac826080ef 0x22a051c2710461))) (q (q (w 0x814051408b944e 0x15bc12340b98606 0x128c48d85e717aa 0x5c40b780c2818b) (w 0x21741788239051e 0x83410a8651018a 0x9f4215842d0d26 0x24343a7895f084a)) (q (w 0x3163ac86250e9a 0x131443d8bd51235 0x1d3448680c50e7e 0xecc1d783a8818b) (w 0x3260528886818f 0xd2a072c12f10b5 0x209207bc16d063e 0x71c432412394a2)))) (q (q (q (w 0x1d6a096c55b0253 0x164c25d41318ef2 0x14bc1b383bf0892 0x2ed417289570262) (w 0x1d2a044c08904fe 0x2a7c1f6413186ea 0x8bc17688a100c2 0x5a605480890a4a)) (q (w 0xcac45683670029 0xc0c10282ed176a 0x27a00ac08902d2 0x2ed400a806706ee) (w 0x2260988bb4802b 0x1bdc2784015802a 0x9c03e852e813f 0x3c30088bb07c6))) (q (q (w 0x6b4091407d802a 0x28a426287950e86 0x4a400584250cc6 0x4b40c885a48247) (w 0x20cc43081bb06f6 0x283c09481230f1a 0x1d9c3b482a90d4e 0x294251801909d6)) (q (w 0xe4404f412d8016 0x26bc007827f025a 0x2ed4098c60104f2 0x1f41048011028e) (w 0x4942988285002a 0x104c1f2407d9142 0x4a40918a8882d3 0xdf42f3876713be))))) (q (q (q (q (w 0x226409684490956 0x15442928169004e 0x22ec2988279135e 0x9fc00c88a1024a) (w 0x3c0058601014a 0x48c1d14129802a 0x1d9c22686a701ae 0x12ac194809f09d6)) (q (w 0x1f40418131071a 0x18040528bb50252 0x3c005827f0032 0x14c413c89af002a) (w 0x1f614288a1024a 0x13ac06b8329140d 0x112424f844d025a 0x2284092853104f2))) (q (q (w 0x3c052827f0032 0x2ed41c189af002a 0x62452b82ec8107 0x124c5a68082813f) (w 0xbdc4508139013e 0x22ec00a807d0756 0x20e5da827f050a 0x3c2cc80271131)) (q (w 0x11bc0b48525002a 0x20c29282ed04b2 0xeac09c88bb135e 0x17f2013c8a100fa) (w 0x1f6375860108de 0x19741d280770221 0x2840a8836103ce 0x1a6c362846b08ce)))) (q (q (q (w 0x1d9c3b280f302fe 0x24fc05685f7129e 0x61432988c480ef 0x1dec475828f01ee) (w 0x12143c688330746 0x1a9c34d831b0912 0x20e3b686250ece 0x17a42a882e11371)) (q (w 0xf34052831b0106 0xbbc1828ab70c02 0x6424185e10756 0x54007800b04fe) (w 0x95a041c02704f2 0x128c005409f839a 0x322079c015001e 0x170c24f80f300fa))) (q (q (w 0x11bc2c885fc80fb 0x2d32079c6010926 0x942a88bb5039a 0x236a088c4eb0bce) (w 0x9c5da8ab70772 0x1094129871c8247 0x101c0058077017a 0x9fc00c82cf0b86)) (q (w 0x26bc13c86a7014a 0x9404f4125801e 0x4443b38bb5024a 0x1f409185e105ee) (w 0x20c1428027135e 0x5407980a504fe 0x9e49580dc802b 0x201a03ec1890a5d)))))) (q (q (q (q (q (w 0x128c22a80771232 0x109416785c3090a 0x9e413f80190016 0x1de052850d001e) (w 0x1dc041c5e30ea5 0x27e3468b2880ef 0x1bbc47680550a45 0x10b415b895b0a8a)) (q (w 0x24dc419824f0856 0x26bc0758865148e 0x3c005827f0032 0x218400a88630f1a) (w 0x1de04280770f56 0x9fc00c87c10149 0x10943d580151352 0x952079c00f0016))) (q (q (w 0xa3c4ed87a106ba 0x1a842e8853306f6 0x209c46088c90e46 0x247433085c10efa) (w 0xbbc55b83cd03de 0x3cc3008065026e 0x2407589a90032 0x9e4007800b084a)) (q (w 0x1dc13f87ab002a 0x3ac03b8279065a 0xb32007c009002a 0x21944308821148e) (w 0x173430080f28223 0x3c08882790592 0x1dc3d5827f0032 0x1e1a007c01501d6)))) (q (q (q (w 0x6a2079c2cd0536 0x151454884db00aa 0x10ac21682b712b6 0x209c40d8533049e) (w 0x15621880f30efa 0x15443a8b15106d 0x18042e682c90012 0x3c4d4827f0032)) (q (w 0x9e408d800b0f56 0x3e00a80eb00ee 0x128c1a0870d0159 0x9fc00c800f014a) (w 0x1dc08d800b0f56 0x7ea007c9af002a 0x3c3a8401584c6 0x1de007815e80ab))) (q (q (w 0x2be43608a0f0ce1 0x4460b3844c81e7 0x48e21b848708d9 0x32e03080cb0611) (w 0x16ca092c2b110c1 0xe9c1ef85270826 0x494242842508ce 0x1d9436280cb1142)) (q (w 0x24c00584a30eee 0x9dc4d78009005e 0x3c05282c507d2 0x5bc25a412594a2) (w 0x15e02b81248253 0x2d0c2d983830221 0x15e13b80570223 0x26a44d780eb13c9))))) (q (q (q (q (w 0xfa445f86a91192 0x4bc187801900ae 0x6a2092c019001e 0x256c2a284db012e) (w 0x10b400382b70d96 0x23340dc824f0856 0x26bc07588290a66 0x4943be8827061e)) (q (w 0x641f480571352 0x9dc49b800f025e 0x46e02b811a824b 0x14cc2d28a3909b5) (w 0xd417480df0ba2 0x198c39a89af01d6 0x1704502873f0e0e 0xfa44d4800f025e))) (q (q (w 0x2c092842500ae 0x37e13b89370236 0x21d407580f310ed 0x2f8449b8825135e) (w 0x4bc06f881104ee 0x37e02b83e9001e 0x1882079c0390015 0x208430080a50946)) (q (w 0x24007812f148e 0x294449d805701d6 0xfa4049800b01be 0x297c13b80188237) (w 0x109430080a50946 0x4bc049800b0236 0x24ec02b89a9001e 0x37c01780df07d2)))) (q (q (q (w 0x15e06f82c50526 0xb9c091407780ee 0x16bc075832c81bf 0x21943b78b950c02) (w 0x3ae4d78057001e 0x126c08dc3570565 0x180453485af0512 0x1dc4d78057001e)) (q (w 0x1ed203bc0eb010a 0x3ae4d78a9d0532 0x15c0078601072d 0x10c40758093135e) (w 0x4bc3b7812700ee 0x1f6a03bc057001e 0xbac2ad84c5084a 0x2f2c3b686250672))) (q (q (w 0x76c049800b0946 0x47c03b80a5025e 0x24e4d7800f00ae 0x3c00c822d0149) (w 0x49c528809300ee 0x2140078057025e 0x15c007812f024e 0xe6a041c083010b)) (q (w 0x1cd4352871507ce 0x1b743a4836f0d62 0x1c2c2628a9b15ca 0xbc4532877d1042) (w 0x28a438189b68127 0x233c03280931036 0x64007812f135e 0x180402a853100ee)))))))) (q (q (q (q (q (q (q (w 0x1734164803900ae 0x1dc02b86011436 0x21202ac083010a 0x10b41fe40658c02) (w 0x5bc4af86dd0ace 0xc3c15182b90d4a 0x7a2049c4c505e2 0x1cfc4bb82d50aba)) (q (w 0x1a7434b88c90d5a 0x143c05a8177051e 0xdf41cc838301fa 0x131404980d7089a) (w 0x2c1788a650efa 0x4bc18784310072 0x2407685c9001e 0x1fc09d8233135e))) (q (q (w 0x1942e682c9067e 0x15404280570106 0x20e201cc0770032 0x206c17784110f8e) (w 0x4bc1878039166e 0x2400c87ab001e 0x15403285cd0592 0x26bc02b80770106)) (q (w 0x20dc0b988248073 0x173416480090072 0x20c3d5830f00ca 0x1dc00c89af025e) (w 0xb2004c057001e 0x166c00d400f8996 0x2400d40198012 0x110c1ba8bb48037)))) (q (q (q (w 0xe62e280c8805b 0x31c0c385370a3d 0x131c36e842d04fa 0x2e4051888103e6) (w 0xe142f0800b144e 0x20b40c782ef05fa 0xa4450a828f12b2 0xb405a80cd00ea)) (q (w 0x1d3c4af8545001a 0x1e8c13c883f0072 0x6444288190192 0x43c08580c68033) (w 0x243cf885b10fe 0x1560f0872e805b 0x23e452083e10a4d 0x150430185770bb6))) (q (q (w 0xc2c11389b880af 0x15c0a585770286 0x15044d9860316e2 0x10b40ee802a80af) (w 0xae36e8567117e 0xaca032c0090445 0x2403640758706 0xc6004803080db)) (q (w 0x1de00480ff0445 0x8e40b7817107f9 0x2aec0ca827d0d26 0x215203fc42d084a) (w 0x2443c4083916a 0x24e0048816810b 0x219a052c0091079 0x2444140b98012))))) (q (q (q (q (w 0x3f6004884c81d7 0x182208fc00910fd 0x243cf41258012 0x4be004882a825b) (w 0x2e02098c0091309 0x245d141378012 0x4ee0048bae8273 0x11da0a1c00917d5)) (q (w 0x245b9414b8012 0x59e0048ad082bf 0x512022c0090089 0x2421141458012) (w 0x56e004815a82d3 0x2baa0b9c0090441 0xbc45e140098012 0x8440be88f282eb))) (q (q (w 0xb4c1c783490142 0x1db435786250276 0xbc4056894f0eca 0x39405280fd0f52) (w 0x5fe240800a8143 0xe445a6812b08a1 0x38c0e282b50566 0x71657b80a48257)) (q (w 0x4aa0e3c4991299 0x8c1b6412b8576 0x7e00f82548047 0x4420e5c5c50171) (w 0x20c072402f805e 0x4462aa86e28107 0xd520eac4e30819 0x40ae41d9864e)))) (q (q (q (w 0x12e02580508003 0x2a028c3bb0015 0x12b4005415d8786 0x7961e0800a83b7) (w 0x2a0f7c4b10015 0x12440054209892a 0x47608e800a841f 0x2a08cc1190015)) (q (w 0x125c0054115822a 0x86e5cf800a842f 0x2a10fc47b0015 0x11fc005422188f2) (w 0x88e22d83ca8017 0xf22113c45b0789 0x116c24e422d88b6 0x8c622d84ba845f))) (q (q (w 0x12a007c10d001d 0x1e0c2b4404b809a 0x36c053404d899a 0x434189842d079e) (w 0x6fc0ee81bd03f6 0xecc33586730d0a 0x23941b289c7033e 0x3d4451804b0352)) (q (w 0x5e44ad8545141e 0xa43a787550e9a 0x100c3c385c516da 0x20dc51487811076) (w 0x20e2025c839014a 0x20dc2e2874f115e 0x1a4c13440a7814a 0xb4c1a4827d03ea)))))) (q (q (q (q (q (w 0xc3c5ef8a230372 0x20c4177882f009a 0x20cc54c89870086 0x228c31280a7084a) (w 0x1d343ac86af1192 0x1e042e2874f0eaa 0x166c41c80a5106e 0x12e079804b0c06)) (q (w 0xa840dc821d0055 0x137c29d803e8057 0x774363802b11da 0x228c4ad82a10372) (w 0x159c3ac86250e9a 0x1d3c36e842d084a 0xfe14f802b8b8a 0x25d401f8075105d))) (q (q (w 0x1e0406b844d06fa 0x171441b87551192 0x29402580571076 0x13ba01fc0f31452) (w 0x22c2ff8549178e 0xf2026c3a1066a 0x23406781bf00aa 0x15744ba816d02de)) (q (w 0x5dc026405592ee 0x234067803d105e 0x15742a889750f02 0x17143aa88c912ee) (w 0x15c41d8837014a 0x15240d9403d8096 0x20c41428ab70116 0x15401e84a512fa)))) (q (q (q (w 0x25dc1228551038e 0x1d6441b8a290f02 0x1d54464874f12b6 0x15c41d80a50b8a) (w 0x1094419842d0096 0x2a4418403d81e6 0x5b4252877912fa 0x2942e28759028e)) (q (w 0x3cc21288330096 0x8340db81b480ab 0x2361b986cd0da2 0x20bc100830d0055) (w 0x6ac40d804d0116 0x14c45b68a7b040e 0x234009855d0836 0x112427784b90b22))) (q (q (w 0xf41be80550742 0x10942168833007e 0x1e0407986dd0ace 0x283c3a788371452) (w 0x2942e287551192 0x4e02580571076 0x4c1c580170389 0xa945988948802f)) (q (w 0xae47a80d701c2 0xe2c0e4882f08ea 0x17143a688a30a0a 0x4e0098017014a) (w 0x3aa00bca4710c9 0x4201ec11f0a66 0x1394366403f87f2 0xa0a025c1ff05ce))))) (q (q (q (q (w 0x15630187930b0a 0x45c2da850b00d9 0x1bc42778087049a 0x1e4c02a85f90bf6) (w 0x10940328043016e 0xf430185310862 0x56c4d8405581e6 0x180c02a80b9130e)) (q (w 0xb9a02ac03d0a62 0x276404781f90856 0x1b635786c505a6 0x1b4043c7651369) (w 0xe4c118406d862a 0x32404380e4814f 0x145423087da816f 0x2dc35782d313b2))) (q (q (w 0x131c09680a500da 0x39418a85390a6e 0x42c16a406d8192 0x7dc13440b78d5e) (w 0x4340e840cf869a 0x434085835a81c3 0x15ac2b6851308da 0x7e421580de822f)) (q (w 0xb620bbc52108ce 0x43416c417988ca 0x45c244818503a2 0x128c2b5856d0a2a) (w 0xcda08bc6c50d5e 0x1b41f98a410446 0xd4c08682d103a2 0x37c09185e1030a)))) (q (q (q (w 0x7dc0fc84830912 0x131c298852102ee 0x151436282cf007a 0x47c29b8539022e) (w 0x32418a84a3025a 0x5e43ed406d80aa 0x1abc08b806d0a2e 0x14e429b84c7025a)) (q (w 0x32418a84a3023e 0xa1c070406d80aa 0x21a06fc2d305b2 0x1b602a80c900da) (w 0x9f407b89bf08cd 0xe3c0c2818703a2 0xd42043c4a30002 0x296417785e10906))) (q (q (w 0x2941c78087030a 0x189413c84a3025a 0x1db434d86c50e02 0x17ac3b387650ed6) (w 0x21e06484a30a62 0x21c070c27f0295 0x39429c85370a66 0x15b42b580b900da)) (q (w 0x47c28980550192 0xc7c0b686c2810f 0x17840c282ef03a2 0x128c09684830912) (w 0x1dac3808350822f 0x6140e8831f0bde 0x14c408b84a3025a 0x112c053844c82ef))))))) (q (q (q (q (q (q (w 0x51c083815901ae 0x130c17f80c90946 0x17bc3b5876d0e02 0x3840b780c90946) (w 0x14cc298811702ee 0x32408f85390a6e 0x29e03680e500aa 0x61417780f703a1)) (q (w 0x4b424184890bc2 0x5bc0b6835a81ef 0x56406c80fc822f 0x41c22c827f063e) (w 0x1b8437281bf0dbe 0x45c4b58059044a 0x29143b6862501ee 0x4b429880a7010a))) (q (q (w 0x47c29c85370a66 0x39402a80c90946 0x16604380b900da 0x8b45da838313f9) (w 0x3941f981c7014f 0x16605c806d00b2 0x9fc07e8a49069d 0x9f40c340d982e2)) (q (w 0x2942fb8001071e 0x9e407e84a3025a 0x41e13f80e481ef 0x39408f84c701ee) (w 0x1db431287670d36 0x324251831d0bde 0x1db4353862501b2 0x16418e85ef0ece)))) (q (q (q (w 0x128c03680e5010e 0x15406485390a6e 0x29202cc0b9023e 0x71c55b406d851e) (w 0x1102043c20f0bc2 0x2f9c10f40d9841e 0x2a07bcab511de 0x10fa0a3c22102c6)) (q (w 0x36606c814701ee 0x14c402c820f010e 0x19a416c40598172 0x3de22a8092810f) (w 0x2b340a3c0ff0125 0x2940648127062a 0x56602a805904ee 0x6540b1c1b90c85))) (q (q (w 0x1b20bbc4c703f2 0x97c00f80d105f2 0x14dc09680a502ee 0xc843ed876d0a72) (w 0x1bb43b384d30d36 0x16a0bbc0fd098e 0x7e40b1417993b6 0x5bc06782d282c7)) (q (w 0x97c34880d105ea 0x16ec0bc816304de 0x1abc31281770516 0x1d943b687db13be) (w 0x3f437683210ece 0x4b4042800902b2 0x15402c80c9098e 0x47c29985370a72))))) (q (q (q (q (w 0x10c41c38064819f 0xb3c0ba877682b3 0x1d020b1c0fd0642 0xabc34d843b09b2) (w 0x2a7404941758182 0x24c095812e82ef 0x3da0bccacd1172 0x76c00840f7953a)) (q (w 0x564067418783de 0x112067c03d00b2 0x181c11981830852 0x13fc0d581cd025e) (w 0x3f426384f1169a 0x26920c1c39106a6 0x15442f487670d4e 0xe4422880d70306))) (q (q (w 0x9ec13b80fd1686 0xc5425384a9093e 0xbd427441838192 0x1120d4c2d307a2) (w 0x6a40dac1f703f2 0x134c35785450852 0x1e3c3b387650cc6 0xc540c180850012)) (q (w 0x128c08f84c7025a 0x60e06484a70952 0x1abc21481b505a5 0x1d9c3b2866309a6) (w 0x6a6506831505e2 0x1140c281950e81 0x5fa0dac12d03a2 0xb642908105074e)))) (q (q (q (w 0x131c00481a8836f 0x32425384a9023e 0x10d41e341a9814a 0x5fc022820906a6) (w 0x4ec0828109043e 0x7e40e8818505f2 0xb3c08f812d03ee 0xbe41714045814a)) (q (w 0x1c8402282d3036e 0x29408f812d0d62 0x134c21481b4808b 0x1a6c263856d0cc6) (w 0x1d040ca826e8213 0x1a6c12d818502ea 0x1c8c36d83d082eb 0xb4c0ca86b3000e))) (q (q (w 0x10a426382f90e82 0x21c39241b7884e 0x1b6c32f83d10226 0x109c0db80530316) (w 0x7dc33184c70852 0x1a6c084817503a2 0x2940d48315008a 0x128c25484a70306)) (q (w 0x131c09680cf093e 0x32401e85390a6e 0x11602c811f00aa 0xf601e815900b1) (w 0x14e25184250ec1 0x23841e8835d01f5 0x21e0e886d5098e 0x21c0fd817d0f59)))))) (q (q (q (q (q (w 0x14c18e81d10d0e 0x1b7438a86630e42 0x1d8425384a9098e 0x32408f80850012) (w 0x131c33187670f1e 0x11402c811f0a72 0x154064803d010a 0xaf44f087ac819f)) (q (w 0x12a44a24109825a 0x6e40f380b28227 0x17c43b285450226 0x14e409681090952) (w 0x109c21484c700a6 0x23841fd80fa80a7 0x6e40f386891652 0x24042811f025a))) (q (q (w 0x251406484270852 0x1d9c3b289df0a8a 0x14e402984a70be2 0x240428045023e) (w 0x33c02a80c9007a 0x114083403d80b2 0x154070803d01fa 0x112a01ec04501ca)) (q (w 0x8fc00a40458292 0x8cc08683b0802b 0x13bc56984671612 0x3cc2428425093e) (w 0x1560a28a8a80a7 0x16644683830585 0x882059c5511371 0x46410f40cf80a2)))) (q (q (q (w 0x16240f2852681c3 0x41e0ae852681f7 0x464083820b0435 0x44e09885288213) (w 0x46607e87df01c9 0x4b428d824b0a39 0x22a0a2c511007a 0xe843e98591040e)) (q (w 0x17820a4c4b909de 0x19c5138441027e 0x23320bec54f02eb 0x47c042830f0aa6) (w 0xe3c207418381d6 0x7420c5c7590c4a 0xf3c06141a9894a 0x6de251895c8187))) (q (q (w 0xba0e2c9590249 0x7142f0402f84ee 0x2ad410f41c58bba 0x2f3442c41cd8016) (w 0x5600a88e483b7 0x11c20e6c6470399 0x1cc04540898112 0x1104044813f0606)) (q (w 0x42408e857880e7 0x2e028800b0113 0x1b407e81e30d2d 0x6622b801880a3) (w 0x2a44097818f0145 0x122c01340a3952e 0x2dc312809b0186 0x1d943b680ad0d4e))))) (q (q (q (q (w 0x3f4028833b0ece 0xc5405282f10eee 0x2ada013c4a301ca 0x4942a085e10016) (w 0x712028c20f0f96 0x25342208ab7019a 0x10fc0e684408137 0x83c02880b78136)) (q (w 0xfbc26840c3805e 0x1ca066c27f01aa 0x154406681550136 0x30c251802f0bce) (w 0x83c05b40739286 0x9fc07e409b805e 0x31c03c40b7927e 0x23d404280090372))) (q (q (w 0x17dc3bd80d7085a 0x3f41c780ad017a 0xf4052812d0296 0x189413f84a3023e) (w 0x1d9c3b6869b0d4e 0x59c04d84a3016e 0x6ca03cc073005e 0x29204dc5e70aa2)) (q (w 0x26c3b284c50146 0x15040428175040a 0x14409284a3120a 0x71c55b80790f96) (w 0x322028c02f00e6 0x191a00cc0510032 0xbc10f81350c0a 0x14610784410032)))) (q (q (q (w 0x10fc1ba82b30eed 0x644a1849f041e 0xd44ca405180a2 0x26f4318823101ce) (w 0x22641c58a9d01d2 0x2ea43a3403591ea 0x115c40580ff00b2 0xa042e2874f12b6)) (q (w 0x1ea42a8803510aa 0x14425185e70eee 0xd64a1802f0032 0x4541ce82030165) (w 0x41409a80ab0596 0x110406c81c7043e 0x146107843f06ea 0x14424f81c10bd5))) (q (q (w 0xc541078441016a 0xd4052801901ca 0x3fc0134051805e 0x22e458c812f0126) (w 0x1d9c3b6869b0c4a 0xc5402884a30bd6 0x10c401a80a501ca 0x2dfa013c019005e)) (q (w 0x110410780c5070e 0x166c5c481d30f46 0x26340ca800d0036 0x257c14780b50192) (w 0x217417880390e9e 0x64013802f107e 0xe8405380f28033 0x6bc0544027838e))))))))) (q (q (q (q (q (q (q (q (w 0x6ea013c0270f96 0x6201ac0af1196 0x43c1fe4027804e 0x29641fe403993b2) (w 0x21640ed8a37071e 0x257c48187590c4a 0xbc40a140518e9e 0x1b7426388570a06)) (q (w 0x16600985c50e9e 0x14621880510b89 0x147c05a892903f5 0xdac04b809d0886) (w 0x67421888d10a66 0x1d3c2a28a95032a 0x1ce2e28755141e 0x1cc4098033104d))) (q (q (w 0x9f40ee86890d8e 0x2a54010819b032a 0x10b4215845700a2 0x4c07980590b7e) (w 0x8403480188043 0xbc01380190392 0x18c20482268043 0x6345be89b90a5e)) (q (w 0x23d2028c58701e6 0x6413580510162 0x86010802f004e 0x192c0fe84571585) (w 0x65413e81dd0d12 0x146178898d08fa 0x8600c81c90041 0x1fa02cc9a91121)))) (q (q (q (w 0x261c1778abb0336 0x3cc21588590c06 0xd944ed804680c7 0x18c4cb85330aa6) (w 0x215c42088550376 0x256c079842b0862 0x257c00685450d8a 0x228c3aa88c9141e)) (q (w 0x11e3ac86250e9a 0x2122031c16f04e9 0x18c39b823900e6 0x1a2434986cb0ca2) (w 0x65413e8007042a 0xbc44c688b9051e 0x10c43ac8625008e 0x34079842b085a))) (q (q (w 0x1d3c4af890312be 0x4c4d480590b8a 0x9c01780210032 0x14bc1be8940808f) (w 0x71c113818d006e 0x4201bc3a101e6 0x5243e9844b0fce 0xdc113808b0a92)) (q (w 0x4607981c70742 0xbc4076838f0071 0x132442a833917c2 0x4442a4037898a) (w 0x1b74216842b00a2 0x1894499800d006e 0x256c4af86af1192 0x17143a787550eb2))))) (q (q (q (q (w 0x10c4023851104d6 0x8400c801301e6 0x2f3a01bc027005e 0x1234115403983d2) (w 0x215c42c81390a66 0x14cc39788b0808f 0xb6c0218859008e 0x1b142a28a0f1192)) (q (w 0x17143a7875512b6 0x3cc218885710aa 0x12840c084c2808f 0xd2c18881c30836) (w 0x1c04312848b0472 0x2d417887570eb2 0x194403185c50d26 0x10ac0ca827d042a))) (q (q (w 0x344c6828f085a 0x3cc218895f0dba 0x14600982f1157a 0x1d3c4af8903008e) (w 0x11e00989a90b8a 0x20c5b6855d06e5 0xdcc122406390aa 0x1ac03181bd00de)) (q (w 0x8340ee86d10cea 0x24cc3aa88c9000e 0x10b42b3895b12be 0x13142e2874f0dba) (w 0x65454a400790aa 0x216442a84c5000e 0xdc14e804700ae 0x3cc00980270042)))) (q (q (q (w 0xea003c02f0032 0x1c02884c50556 0x1d3c4ad895f1266 0xbc01380190b8a) (w 0x187a003c0370042 0x5ec22b82150ca2 0x2764169842d0216 0x159c36e898d051e)) (q (w 0x86178895f0d5e 0x107458b87050f61 0x118c23082e707fa 0x43c18782f10856) (w 0x121c1ed40378216 0x155c0e88023030a 0xb40fb81450322 0x1514096803d023e))) (q (q (w 0x394085810f021a 0x10c401b86dc8047 0xc3c09d895f025a 0x39417880f301fa) (w 0x640098007004e 0x13da016c6af005e 0xf6a01dc9f10afa 0x14bc243841d074e)) (q (w 0x135426b858705ce 0x3ac01681670992 0x4ec16981f30076 0x3cc09680fd061e) (w 0x67445c812f0d5e 0xbc44af828d032a 0x4c003802701ca 0x640e4802f0032)))))) (q (q (q (q (q (w 0x24c019812e805b 0x3f4187829714b2 0x39401686bd05e2 0xbc00c8013004e) (w 0x6407581c9000e 0x1c64220402d800e 0x180c4c3815b1362 0x64003802d0077)) (q (w 0x1b741b28038805b 0xfd201cc6af0a8a 0xd241c783e7157e 0x1af438a87330916) (w 0xd42a981b90072 0xbc409680eb0306 0xf41878085098a 0x65401b4039823e))) (q (q (w 0x1b741bd828d0276 0x4b44ad895f0d5e 0x39418784c505e2 0xdc38a8010806f) (w 0xec075803904d6 0x394079843101fa 0xbc00c8013004e 0x46003802d010a)) (q (w 0x71c0be80610235 0xf43d2812f00aa 0x64009802701ca 0xb40088085005e) (w 0xfe43bc4007800e 0x1c140804d0b22 0x4402180110032 0xc3c01040078032)))) (q (q (q (w 0xfdc0ab80148023 0x564e18a810aaa 0x6542a28a0f121a 0x1d3c3aa874d033a) (w 0x20cc26385c50052 0x2da44214019948e 0x644314021877a 0x9943eb80148033)) (q (w 0x15142aa87730b4e 0x132c00f8290802b 0x17c0cd854306de 0x20e44138ab9001a) (w 0x257c507890d002a 0x1d3c3aa874d12b6 0x4ba00ac5c50032 0x5600a811f0222))) (q (q (w 0x2fd459f401f82be 0xdc437740279042 0x7440df818503c2 0xd3c10c834a805b) (w 0xde1c584f8805f 0x234335836f0091 0xe8a01cc4c5037e 0xee3a688a3143a)) (q (w 0x11e0a7894317ed 0x1264af82510db9 0x2192026c3010bb5 0xcc03240198032) (w 0xb3c00d801f00a3 0x156003853104f2 0x6c16784530031 0x1c0928055009a))))) (q (q (q (q (w 0x16dc03b8820809b 0x21940108851062a 0x532010c45310c6 0x283425181390d72) (w 0x74436a85551386 0x1560f687f70f36 0x13400d80070041 0x1c13c80188043)) (q (w 0x243450684530036 0x6c01081610e9a 0x6402a88568033 0x5840038a0d07a6) (w 0x1d3c2a2801b0042 0x662e2874d121a 0x7a010c14b0bd1 0xf416780f104f2))) (q (q (w 0x6c0f58021000e 0x9dc052401f8032 0xc5454e8093159a 0x7ac010801f01ca) (w 0x6400380b90036 0x19c4028812e803f 0x3ac00f8769141e 0x6408f81eb000e)) (q (w 0x1dc00a401f8036 0x8450680e504f2 0x6407581eb007a 0x2b1a00ac0070036) (w 0x2ca435c80c105fa 0x1b540c2825b033e 0x4a4366866d0d0e 0x169c11b817b1636)))) (q (q (q (w 0x22c415387a10ce2 0x1d8c4ce84dd139e 0xaa44ef8545141e 0x1d9c3b287690ed6) (w 0x3ac09684b3002a 0x7ac01e80070172 0x7c04284cd0036 0xf4a00ac019023e)) (q (w 0x9e40134019800e 0x2d0431881ab10a2 0x6c003838b006e 0x1d543a689231146) (w 0x9a00fc5510b8a 0x3c401b81ab04ee 0x9e2a887551246 0x1712026c0f11041))) (q (q (w 0x6400f8843004e 0x271c026401f800e 0x3ec0c3803e804f 0x283c0138531004a) (w 0x210c2e281b70eaa 0x1c00f8bf7125a 0x6600c80150036 0x85c1048a411461)) (q (w 0x114c00c401f91f2 0x2adc51840199286 0x961d582170412 0x6c00c845315e5) (w 0x28fc4ae4027800e 0x2324430897906fa 0xf4c22985c50eaa 0x1c00d8019004e))))))) (q (q (q (q (q (q (w 0x2dd413b80fc8033 0x62401b4027803e 0x50409e827709e6 0x24c293852f1142) (w 0x1b142338455074e 0x109425180270eca 0x49447c801f0906 0x2142a880070172)) (q (w 0x64075801b0ab6 0x3bc3ce4027802a 0x179401280e505e2 0x29407585610946) (w 0x3945668176807f 0x2e400a8125004a 0x3f2026c0070032 0x1c05c893f01ee))) (q (q (w 0x3ac00d855b010a 0x5400c803f0032 0x282028c01b024a 0x49400d804d004a) (w 0x6405280150a22 0x18c454e807c809b 0x24c1d3838b006e 0x1214212845508ce)) (q (w 0x21400380b9009a 0x52a026c0150032 0x1d94362804d01ee 0x214013803f00a2) (w 0x49400d85510ab6 0x1c05c80eb002a 0x9e407240278032 0x5400f84a30bda)))) (q (q (q (w 0xfe00c801b024a 0x46429e81d9001d 0x4bc13b862101fa 0x24c13c803301ca) (w 0x1b14569846708aa 0x1094251803f0eca 0x6c47c801f0906 0x3ac0968015024a)) (q (w 0x9c00c80070172 0xc5401280e4801f 0x6c2518015024a 0x6c2f4803f8032) (w 0x9c00d85e7004e 0xb4c05d84c0809b 0x2764036877b051a 0x941c780e505e2))) (q (q (w 0x2e400a8511024a 0x1a6c00780a5000e 0x18943b286af0ece 0x128c01f804d0eda) (w 0x28201fc0190036 0x6c072831502f2 0x14440928025014a 0x3c00380b9002a)) (q (w 0x1343b3869b0032 0x2a7407e404d807e 0x24c019812f035a 0x6c026842508aa) (w 0x1c05c80eb025a 0xfc00c800f014a 0x2afc11e81b4801f 0x10a41bd897305a6))))) (q (q (q (q (w 0x277c3578a0f084e 0x1da433182a90d36 0x283417887670eca 0x33a01fc4c5062a) (w 0x494518404d8412 0x382028cab7002a 0x3940268051042e 0x12a400f80a5007e)) (q (w 0x6c24f84a3094e 0x2e40758015024a 0x640428027000e 0x4940124027801e) (w 0x51c0504025802a 0x39409b8315159a 0x6c00f80a5004a 0x2e400a8511024a))) (q (q (w 0x560138019000e 0x9c00a842511f9 0x1c05c80eb0036 0x3e00c800f010a) (w 0x29b200ac9c10529 0x17143a688a3143a 0x9dc22988511086 0xea00cc00704f2)) (q (w 0x4ac175401b84fe 0x6c3128851172a 0x114c2e287590076 0x127c00385e50032) (w 0x210c54580648033 0x1d3448685e90636 0x6422980070b8a 0x9e44284019893e)))) (q (q (q (w 0x218c4308015062a 0x5600a8aee8037 0x1c24f84530035 0x27c043401b8032) (w 0x232418e82db00e2 0x1d5400a895b0a8a 0x2da42e288430e9e 0x11c4198b6d059e)) (q (w 0x114c4318861029e 0x6c24f84a70952 0x19200ac0070032 0x128c00a4019953a) (w 0x218400c8842802b 0x2434522893f000e 0x1c0b284530e9a 0x1c44485c5002a))) (q (q (w 0x2e40ac800e802b 0x8200cc007002a 0x291200dc0c914ba 0x223424f837d175a) (w 0x2ca200fc0651516 0xa8c15080dd0916 0x79c02d86530d12 0xa9c0bd821304de)) (q (w 0x1a9c2a2862509c2 0x109c21484330552 0x16ec3b387650eda 0x52c07e80210036) (w 0x2140048455003e 0xf405c812d0032 0x32408f8167000e 0x1a3c0174009802a)))))) (q (q (q (q (q (w 0x2dd4421401582e2 0x15d40838b428033 0x6e00780090a82 0x100400181bf0029) (w 0x1d7c5ef8323064a 0x228c312885117ee 0x1d3c3a68759121a 0x210c43081cb0636)) (q (w 0xa140ae80988007 0x115c32b80dd02fe 0x127c25384a9034e 0x15440838bb4802b) (w 0x6ec15180150bde 0x72c3a6890d1146 0x2414444884310c2 0x242a08089000e))) (q (q (w 0x222418d8453001e 0xa00ac007159e 0x2224482801508a6 0x24007859b000e) (w 0x5610b80668007 0x49a005c2090015 0x86284801f84ee 0x1c4288077003d)) (q (w 0xe229800304fe 0x1a9c33182bd01a5 0x9740d18044803f 0x1afc10b834f00ce) (w 0x13400f8a41111e 0x127c25f84a70952 0x3f40a5812d0a82 0x39400d8085098a)))) (q (q (q (w 0x324007800904f2 0xc00380b900ca 0x4040b5802e804b 0x9bc16080410d22) (w 0x6ec0dc80d7025e 0x18940698a6d17be 0x297c3b3876d0d4e 0x166c03280250bd6)) (q (w 0x52c00380b9025a 0x6c04284c501fa 0x324007827901ca 0x2414004401b8006) (w 0x5745da4025801e 0x9e2a0808902fe 0x904108823b0205 0x1d9c1698349141a))) (q (q (w 0xbc400f86b10d7e 0x131401380e502e6 0x129c2548025010a 0x24007859b093e) (w 0x1c05c80c9025a 0x3f400d80a50296 0x542f0401f8006 0x5655b82ed040a)) (q (w 0x9c00a8b851261 0x2400785410112 0x3c00485410016 0x28bc3bf84c08017) (w 0x44c14687450ef6 0x7cc34d86af0c4a 0x58c3b387650eda 0x2c07282f10bd6))))) (q (q (q (q (w 0x3f400d80a5003e 0x242a085110296 0x1c05c80c9001e 0x5613b800b8006) (w 0x6e13f802101c9 0x2945668ae90125 0xc5400380b9002a 0x324005827f01ca)) (q (w 0x1243b2401f8006 0x6c04285eb098a 0x39417880c9062a 0x54052801f04fe) (w 0x1c00180b90016 0x62001c009001e 0x2e444894308a6 0x1b140988a7308cd))) (q (q (w 0x121421287650bee 0x2e407e8b750946 0x1504003800b0192 0xe001800f0012) (w 0x9fc114400984ee 0x1c03b81270017 0x2692001c0090006 0x17143a688a31622)) (q (w 0x1c13c82290013 0x276c11b822a801f 0x219437780f508e6 0x15143628861002e) (w 0x24cc3aa88c9141e 0x562e2874f12b6 0x19c00cc3eb0121 0xc1c16080410d9e)))) (q (q (q (w 0x229c301882115e2 0xc0798861002a 0x114c003816500ca 0x3c13c8229061e) (w 0x2082007c007159e 0x288a00dc861114e 0x8a40d585c5114a 0x2b3c2c38279006e)) (q (w 0x3e001800f000e 0x1040e784b90b65 0x114c00d401f8582 0xc3c4d280d7003e) (w 0x1d3445182790452 0x2b3c032800f0b8a 0x3e13b80070006 0x7e40fa802315d9))) (q (q (w 0x47c14b872d0d7a 0x6e13380e5061e 0x19ba00fc4a10351 0x64c0cc844f05ce) (w 0x2674029843906de 0x256c36284db09ba 0x14fa010c0f3084a 0xbcc01086bd0e66)) (q (w 0x6c133807b05ea 0xf409680f301d6 0x3941878167023e 0xe2c0198387025e) (w 0x2e4001806504f2 0x6e00780fd000e 0x23942d284bd011d 0x21409680eb0aa6)))))))) (q (q (q (q (w 0x1b3c00c822e8043 0x1214010860315e2 0x1c8c03280410582 0x199433087310cce) (w 0x9e407280310e7e 0xf408f81670036 0x3cc00380b9084a 0x32a00cc00f0006)) (q (w 0x26244dc839f01f2 0x254226818907ba 0x161c1c58033006e 0x64032805704f2) (w 0x48200dc0070006 0x37c564821302f6 0x2a6c26e83e706e2 0x232439f87310e0e))) (q (q (w 0x109433186b10cc2 0xa1c00f4021898a 0x167408b84c3069a 0x119a011c55d0b3e) (w 0xdfc1ae8039094a 0x276c4bb804b000a 0x8429d853d0046 0x199c46486b1015e)) (q (w 0x198c38386fb0d76 0x26dc39f86650cc2 0x131413c80e5061e 0x3ac242801b010a) (w 0x3f400c851100ae 0x2e4212812d0516 0x3c00180f3000e 0x54c00b400584ee)))) (q (q (w 0x2084263822900be 0x59400280130012 0x1c03280330006 0x3e17882288013) (w 0x1c56784530011 0x8a200bc0590013 0x72c0a9874f0022 0x10943c68861002a)) (w 0x26a40b28acf002e 0x4c07980070012 0x4c0050006 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93090387505633541348417560),(1,254),(2,181),(3,213),(4,15704965241),(5,14228578362),(6,20669964333),(7,116560715292725),(9,17114234932),(14,17716936713),(15,215510655131694),(20,66527702040612),(21,11438129870611783295031),(22,59152937979755309627331732993871151108),(25,15503532185),(26,62129319632943),(30,15704457325),(33,17114734775),(43,17114734827),(46,14353170208199186464772),(50,1736856),(58,1630391),(59,14228578473),(64,544996034964373574),(66,15436021862),(76,13020446739),(92,14228062292),(95,1148547113099509926),(104,1747438439814627332),(114,12483231802),(117,16107110512),(121,2089050),(126,12214796342),(143,15704457322),(145,856682920299884805994901094404),(150,983045),(151,11275272232),(153,6287802016356599320177749342175236),(169,17114734779),(179,15704457315),(180,15385539386572647751771),(194,1769956437951479812),(197,933432179867572989856397565956),(200,34155142983842989261160452),(203,169328347815977),(208,1765473183786131486),(210,129206509404355),(221,170431214968879),(223,213860246470686),(225,217708537167902),(228,17114652855),(232,215509513912350),(234,118790096345335697382801426),(240,1747458785141817348),(248,17780412352524943700969345087399485444),(262,1769950939722170372),(340,3449189),(347,8437762202817418392333456498638852),(395,1788045606406217762),(445,1603343596663513133),(451,16175128729),(458,107598382906339412232339474),(490,195719647174733),(510,6247190151800804306098338001993732),(673,13134590733973505613865),(782,1657386792527724585),(785,3514709),(786,3547457),(802,126941195970631135958483012),(810,3252503),(858,3383643),(866,3416411),(878,27985199186),(887,195720318345284),(896,3514721),(917,1387155418031357971),(923,1441184320042999840),(930,169330495365149),(1009,1387155418031357981),(1105,3383607),(1122,1252017190694215701),(1134,8855365009067298291848),(1152,1228871),(1161,2924853),(1168,20737441874),(1197,3416421),(1199,3416373),(1211,196819964190790),(1222,169328750534692),(1224,175925551824927),(1235,126458065084500),(1287,3481969),(1325,1878127502678458450),(1375,202317723713613),(1383,116560447348790),(1485,1622039),(1530,954862088324022309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2109208 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x461a283470315 0x16aa00ac38b0055 0x7c0d084c30022 0x1c043aa8a0f030a) (w 0x2372008c1910eae 0xa1404c8383034a 0x2fd41b581d50082 0x2afc01486ef0342)) (q (w 0x1e3400883cd0a76 0x256c0068755141e 0x6ec3a7895f10ca 0x462e2874d1146) (w 0x168406b89010101 0xc644c884c30546 0x228c07984a502da 0x18943ab87010e9a))) (q (q (w 0x130a00bc5c50eb2 0x296c3a740198836 0x1d344518065002a 0x4091401b8b8a) (w 0x1174230845f07aa 0x4400783fc8043 0x257c3c6845700ca 0x62007c5c50e9e)) (q (w 0xc5c10681c3003e 0x3c027816f0002 0x10b42158021002e 0x269c43081bb0036) (w 0x228c380800d002a 0x1d5c4ad895f0d8a 0x21942e2874f0e9a 0x19402b80f30f1a)))) (q (q (q (w 0x2b3c229801308ae 0x1400180070012 0x2fd44c6800a8003 0x17143a7895f08a6) (w 0x4c003800100ee 0x32000c003000a 0x212004c37b1226 0x10e402e400b82d2)) (q (w 0x65c148872b01a2 0x256c4af85430fc6 0x106c30e400d8336 0x2fc314803d037e) (w 0x26440d581b1003a 0x1af439981d703be 0x66c133800d0cfa 0xcc1c580fd025e))) (q (q (w 0x3ac22a812d0392 0x3cc21286dc801b 0x3e04284c50172 0xeb405d88c50265) (w 0x188c1b886450876 0xaa40c281e10caa 0x7440df81c30e1e 0x1214212802d0322)) (q (w 0x1c1c35a84688023 0x25dc15b839506ba 0x16842d1815101b6 0xc644c884c30546) (w 0x121421284a502da 0x1c5437e86bd0d4a 0xdf45cd82a2802b 0x130c4bb85ab068a))))) (q (q (q (w 0x64400884a10aba 0x3cc242812d002a 0x1ccc38a86fd0d4a 0x1d12004c009006a) (w 0x4c07e80091242 0x21426280f3084a 0x38c03a844c8013 0x3ac006800f0012)) (q (w 0x2e422a80650026 0x1af425f87368013 0xbc41c3800b03e2 0x59c07e80e5061e) (w 0x15c0218153023e 0x109424280650012 0x1c000812d0172 0xc002801301e6))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u25 := (R u89 Z1216 89)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2109208 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4013,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1034,(R u7 Z1978 7),(R u126 Z3291 126)⟩,⟨⟨(R u71 Z312 71),Z4161,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 (R u89 Z1257 89) 121),(R (R Z2328 u105 105) u125 125),Z3512⟩,⟨(R Z578 u108 108),(R u126 Z1514 126),(R u100 Z2681 100),Z3762⟩,⟨(R u1 Z811 1),(R (R Z1768 u36 36) u43 43),Z2839,Z3907⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4037,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1077 6),(R u100 Z2049 100),Z3335⟩,⟨(R u1 Z379 1),(R (R (R Z1344 u25 25) u28 28) u59 59),(R u48 Z2384 48),Z3570⟩,⟨(R Z627 u69 69),Z1547,(R Z2726 u61 61),Z3805⟩,⟨Z872,(R (R u100 Z1849 100) u108 108),Z2869,Z3934⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4063,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1126 7),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3385⟩,⟨Z440,Z1415,(R u48 Z2444 48),Z3617⟩,⟨(R u70 Z677 70),(R Z1585 u96 96),(R u126 Z2781 126),Z3835⟩,⟨Z929,Z1892,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z3962⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4117,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u32 Z1172 32),Z2283,Z3456⟩,⟨(R u107 Z507 107),(R u89 Z1459 89),(R (R u50 Z2566 50) u58 58),Z3689⟩,⟨(R u71 Z726 71),(R u1 Z1659 1),Z2814,Z3880⟩,⟨Z982,(R u70 Z1940 70),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4017,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1045,(R u71 Z1997 71),(R (R Z3315 u96 96) u112 112)⟩,⟨(R u7 (R u6 Z316 6) 7),(R u89 Z1263 89),(R u48 Z2333 48),Z3521⟩,⟨Z586,(R u126 Z1526 126),Z2691,Z3776⟩,⟨(R u65 Z830 65),(R u100 Z1778 100),Z2844,Z3911⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4044,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1093 70),(R u57 Z2074 57),Z3351⟩,⟨(R u65 Z396 65),(R u89 Z1349 89),(R u48 Z2392 48),Z3577⟩,⟨(R u6 Z638 6),Z1553,(R (R Z2748 u113 113) u125 125),Z3816⟩,⟨(R Z896 u114 114),Z1853,(R Z2882 u52 52),Z3942⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4072,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1139 71),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3403⟩,⟨Z457,(R Z1422 u96 96),(R u57 (R u50 Z2496 50) 57),Z3633⟩,⟨(R u7 Z688 7),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u126 Z2788 126),Z3841⟩,⟨Z939,(R Z1902 u69 69),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3971⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4122,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1186,Z2298,Z3486⟩,⟨(R u107 Z519 107),Z1468,(R (R Z2615 u52 52) u59 59),Z3706⟩,⟨(R u71 Z732 71),(R (R Z1687 u105 105) u113 113),Z2819,Z3884⟩,⟨Z998,(R u70 Z1947 70),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4026,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1060 6),(R u71 Z2003 71),Z3320⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z1293 u25 25) u28 28) u58 58),(R u126 Z2361 126),Z3546⟩,⟨(R Z601 u5 5),(R u32 Z1536 32),Z2700,Z3783⟩,⟨Z847,(R u107 Z1786 107),Z2849,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4049,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1105,Z2117,Z3372⟩,⟨(R u89 (R u65 Z408 65) 89),(R u89 Z1360 89),(R u107 Z2421 107),Z3593⟩,⟨(R u6 Z650 6),Z1575,Z2753,Z3826⟩,⟨Z903,Z1866,Z2890,Z3946⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4079,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1150 71),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3417⟩,⟨Z466,Z1436,(R u57 Z2503 57),Z3651⟩,⟨(R u7 Z697 7),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2806,Z3860⟩,⟨Z950,(R u6 Z1915 6),(R (R Z3103 u108 108) u123 123),Z3977⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4137,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1202,Z2304,Z3495⟩,⟨Z529,(R u32 Z1482 32),(R (R Z2641 u113 113) u123 123),Z3733⟩,⟨(R u48 (R u32 Z758 32) 48),(R u50 Z1710 50),Z2824,Z3897⟩,⟨Z1003,Z1952,(R (R Z3237 u59 59) u61 61),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4031,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1071 6),Z2014,Z3327⟩,⟨Z368,Z1312,(R u126 Z2372 126),Z3564⟩,⟨Z616,(R u32 Z1540 32),Z2713,Z3789⟩,⟨(R u50 Z858 50),(R u100 Z1835 100),Z2857,Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4058,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1118 7),(R u44 Z2132 44),Z3378⟩,⟨Z427,Z1405,(R u107 Z2427 107),Z3613⟩,⟨(R u70 Z668 70),(R Z1581 u96 96),(R u50 Z2760 50),Z3830⟩,⟨Z913,Z1884,Z2909,Z3951⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4086,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1156 71),(R u44 (R (R Z2247 u36 36) u43 43) 44),Z3441⟩,⟨Z480,(R (R Z1454 u25 25) u61 61),(R u50 Z2560 50),Z3668⟩,⟨Z709,(R u1 Z1649 1),Z2810,Z3864⟩,⟨(R Z974 u52 52),(R u6 Z1925 6),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z3981⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4155,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 (R u89 Z1249 89) 121),(R (R Z2323 u105 105) u125 125),Z3505⟩,⟨Z561,Z1487,(R (R Z2646 u113 113) u123 123),Z3756⟩,⟨(R u1 Z795 1),(R u100 Z1730 100),Z2835,Z3903⟩,⟨Z1022,(R u7 Z1968 7),(R (R Z3258 u123 123) u125 125),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4014,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1037,(R u71 Z1988 71),(R u126 Z3292 126)⟩,⟨⟨(R u71 Z313 71),Z4162,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 (R u89 Z1258 89) 121),Z2329,Z3515⟩,⟨(R Z579 u108 108),(R u126 Z1516 126),Z2682,Z3763⟩,⟨(R Z814 u25 25),(R u107 (R u100 Z1774 100) 107),Z2840,Z3908⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4039,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1086 70),(R Z2061 u112 112),Z3337⟩,⟨(R u1 Z383 1),(R (R (R Z1345 u25 25) u28 28) u59 59),(R u48 Z2385 48),Z3572⟩,⟨(R Z628 u69 69),Z1549,Z2729,Z3806⟩,⟨Z876,(R (R u100 Z1850 100) u108 108),Z2875,Z3937⟩⟩,⟨⟨⟨Z188,Z4066,Z188,Z188⟩,(R u7 Z1127 7),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3386⟩,⟨Z443,Z1416,(R (R u48 Z2459 48) u64 64),Z3619⟩,⟨(R u70 Z679 70),(R u32 Z1589 32),Z2782,Z3837⟩,⟨Z931,Z1895,Z3052,Z3967⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4118,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1174 32),Z2289,Z3460⟩,⟨(R u107 Z510 107),(R u89 Z1460 89),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3690⟩,⟨(R u71 Z727 71),(R u65 Z1670 65),Z2815,Z3881⟩,⟨Z985,(R u70 Z1941 70),Z3211,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4018,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1048,(R u71 Z1999 71),Z3317⟩,⟨(R u7 (R u6 Z317 6) 7),Z1269,(R u48 Z2340 48),Z3522⟩,⟨Z590,(R Z1528 u96 96),(R u100 Z2692 100),Z3778⟩,⟨(R u89 (R u65 Z832 65) 89),(R u107 (R u100 Z1780 100) 107),Z2845,Z3912⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4045,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1097 70),(R u57 Z2081 57),Z3352⟩,⟨(R u65 Z399 65),(R u89 Z1350 89),Z2398,Z3579⟩,⟨(R u6 Z641 6),Z1571,(R Z2750 u125 125),Z3817⟩,⟨Z898,Z1854,(R (R Z2884 u52 52) u64 64),Z3943⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4073,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1142 71),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3412⟩,⟨Z459,(R Z1423 u96 96),(R u57 (R u50 Z2497 50) 57),Z3641⟩,⟨(R u7 Z691 7),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u126 Z2793 126),Z3854⟩,⟨Z942,(R Z1904 u69 69),(R (R Z3100 u122 122) u123 123),Z3972⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4134,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1190,(R Z2299 u61 61),Z3488⟩,⟨Z521,(R u89 Z1471 89),(R (R Z2616 u52 52) u59 59),Z3710⟩,⟨Z739,Z1693,Z2820,Z3885⟩,⟨Z1000,(R u70 Z1949 70),(R (R (R Z3234 u59 59) u61 61) u64 64),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4027,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1063 6),(R u71 Z2004 71),Z3321⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R Z1294 u25 25) u58 58),Z2362,Z3547⟩,⟨(R Z602 u5 5),(R u32 Z1537 32),Z2703,Z3784⟩,⟨(R u50 Z849 50),(R u107 Z1789 107),Z2850,Z3922⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4052,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1110,(R u44 Z2119 44),Z3373⟩,⟨(R u89 (R u65 Z411 65) 89),Z1365,Z2422,Z3594⟩,⟨Z656,Z1576,(R u50 Z2754 50),Z3827⟩,⟨Z905,Z1869,Z2896,Z3947⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4081,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1152 71),(R u48 (R u44 Z2235 44) 48),Z3424⟩,⟨Z468,(R (R Z1450 u25 25) u61 61),(R u57 Z2505 57),Z3661⟩,⟨(R u7 Z701 7),Z1640,Z2807,Z3861⟩,⟨Z951,(R u6 Z1918 6),(R u126 Z3198 126),Z3978⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4139,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1213 u96 96),Z2306,Z3498⟩,⟨(R u44 Z534 44),(R u32 Z1483 32),(R (R Z2642 u113 113) u123 123),Z3735⟩,⟨(R (R Z789 u96 96) u112 112),(R Z1715 u36 36),Z2832,Z3900⟩,⟨Z1004,Z1958,Z3245,Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4032,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1073 6),(R u48 Z2019 48),Z3328⟩,⟨(R u1 Z370 1),(R Z1321 u122 122),(R u126 Z2374 126),Z3566⟩,⟨Z619,(R u32 Z1541 32),(R Z2721 u61 61),Z3792⟩,⟨(R u50 Z860 50),(R u100 Z1837 100),Z2859,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4059,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1120 7),(R Z2142 u58 58),Z3380⟩,⟨Z431,Z1409,(R Z2432 u112 112),Z3614⟩,⟨(R u70 Z670 70),(R Z1582 u96 96),(R u50 Z2765 50),Z3831⟩,⟨Z916,Z1886,Z2910,Z3957⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4087,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1158,Z2276,Z3443⟩,⟨Z486,(R u89 Z1455 89),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3670⟩,⟨(R u71 Z717 71),(R u1 Z1650 1),Z2811,Z3866⟩,⟨(R (R Z975 u28 28) u52 52),Z1926,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z3982⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4157,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 (R u89 Z1251 89) 121),(R (R Z2325 u105 105) u125 125),Z3508⟩,⟨Z574,(R u32 Z1492 32),Z2678,Z3758⟩,⟨(R u1 Z798 1),(R Z1744 u114 114),Z2836,Z3904⟩,⟨(R Z1025 u5 5),(R u7 Z1971 7),(R (R Z3259 u123 123) u125 125),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4015,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1039,(R u71 Z1991 71),Z3295⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4164,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u121 (R u89 Z1260 89) 121),(R u48 Z2330 48),Z3517⟩,⟨Z580,(R u126 Z1517 126),(R u100 Z2683 100),Z3764⟩,⟨(R u65 Z824 65),(R u100 Z1775 100),Z2841,Z3909⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4042,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1089 70),(R u57 Z2070 57),Z3339⟩,⟨(R u1 Z386 1),(R (R (R Z1346 u25 25) u28 28) u59 59),(R u48 Z2386 48),Z3574⟩,⟨Z633,Z1550,Z2730,Z3809⟩,⟨(R Z894 u114 114),(R (R u100 Z1851 100) u108 108),(R (R Z2880 u52 52) u64 64),Z3938⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4068,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1129 7),(R (R Z2168 u105 105) u122 122),Z3388⟩,⟨Z451,Z1417,(R u57 (R u50 Z2490 50) 57),Z3620⟩,⟨Z682,(R u32 Z1595 32),Z2783,Z3839⟩,⟨Z933,(R Z1900 u69 69),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3968⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4119,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1178 32),Z2294,Z3467⟩,⟨(R u107 Z513 107),(R u89 Z1465 89),Z2594,Z3691⟩,⟨(R u71 Z729 71),(R u65 Z1673 65),Z2817,Z3882⟩,⟨Z986,(R u70 Z1944 70),Z3231,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4021,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1051 u69 69),(R u71 Z2000 71),Z3318⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z1291 u25 25) u28 28) u58 58),(R u48 Z2342 48),Z3524⟩,⟨Z596,Z1534,(R u100 Z2693 100),Z3780⟩,⟨(R u89 (R u65 Z835 65) 89),(R u107 Z1783 107),Z2846,Z3917⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4047,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1100 70),(R u57 Z2083 57),Z3353⟩,⟨(R u89 (R u65 Z402 65) 89),(R u89 Z1351 89),(R u107 Z2419 107),Z3589⟩,⟨(R u6 Z644 6),Z1572,(R (R Z2751 u113 113) u125 125),Z3823⟩,⟨Z900,Z1857,(R (R Z2885 u52 52) u64 64),Z3944⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4074,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1144 71),(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3413⟩,⟨Z460,(R Z1426 u96 96),(R u57 Z2499 57),Z3644⟩,⟨(R u7 Z694 7),(R (R u32 Z1611 32) u64 64),(R u126 Z2794 126),Z3858⟩,⟨Z945,Z1905,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3973⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4135,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1193,(R Z2300 u61 61),Z3489⟩,⟨Z527,(R Z1478 u125 125),(R (R Z2618 u52 52) u59 59),Z3713⟩,⟨(R u48 (R u32 Z749 32) 48),(R u50 Z1699 50),Z2821,Z3886⟩,⟨Z1001,(R u70 Z1950 70),(R (R Z3235 u61 61) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1065 6),Z2005,Z3323⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1295 u28 28) u58 58),(R u126 Z2363 126),Z3548⟩,⟨Z610,(R u32 Z1538 32),Z2704,Z3786⟩,⟨(R u50 Z854 50),(R u100 Z1828 100),Z2855,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4054,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1113 7),(R u44 Z2121 44),Z3375⟩,⟨Z421,(R Z1373 u123 123),Z2424,Z3596⟩,⟨(R u70 Z664 70),Z1578,Z2757,Z3828⟩,⟨Z907,(R Z1874 u5 5),Z2907,Z3948⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4084,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1153 71),(R u48 (R u44 Z2236 44) 48),Z3425⟩,⟨Z472,(R (R Z1451 u25 25) u61 61),(R u50 Z2548 50),Z3663⟩,⟨(R u7 Z704 7),(R u1 Z1644 1),Z2808,Z3862⟩,⟨Z952,(R u6 Z1923 6),(R u126 Z3199 126),Z3979⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4153,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1214 u96 96),Z2311,Z3500⟩,⟨(R u44 Z542 44),(R u32 Z1484 32),(R (R Z2644 u113 113) u123 123),Z3737⟩,⟨(R (R Z790 u96 96) u112 112),(R u100 Z1721 100),Z2833,Z3901⟩,⟨Z1013,(R u7 Z1965 7),Z3246,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4033,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1074 6),(R u48 Z2025 48),Z3331⟩,⟨(R u1 Z373 1),Z1322,(R Z2377 u112 112),Z3568⟩,⟨Z622,(R u32 Z1543 32),(R Z2722 u61 61),Z3801⟩,⟨(R u50 Z863 50),(R u100 Z1841 100),Z2862,Z3932⟩⟩,⟨⟨⟨Z141,Z4060,Z141,Z141⟩,(R u7 Z1122 7),Z2161,Z3382⟩,⟨Z433,Z1410,(R u48 (R u44 Z2440 44) 48),Z3615⟩,⟨(R u70 Z674 70),(R Z1583 u96 96),(R u50 Z2766 50),Z3832⟩,⟨Z919,Z1889,Z2911,Z3958⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4089,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1163,Z2277,Z3445⟩,⟨(R Z496 u43 43),Z1456,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3672⟩,⟨(R u71 Z721 71),(R u1 Z1653 1),Z2812,Z3868⟩,⟨(R (R Z976 u28 28) u52 52),(R u70 Z1935 70),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z3983⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4158,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 (R u89 Z1252 89) 121),(R Z2326 u125 125),Z3509⟩,⟨(R Z575 u108 108),(R u32 Z1493 32),(R u100 Z2679 100),Z3759⟩,⟨(R u1 Z804 1),Z1746,Z2837,Z3905⟩,⟨(R Z1027 u5 5),(R u7 Z1976 7),(R (R Z3260 u123 123) u125 125),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4016,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1043,(R u71 Z1993 71),(R u126 Z3301 126)⟩,⟨⟨Z315,Z4166,Z315,Z315⟩,(R u121 (R u89 Z1261 89) 121),(R u48 Z2331 48),Z3519⟩,⟨Z584,(R u126 Z1525 126),(R u100 Z2690 100),Z3775⟩,⟨(R u89 (R u65 Z826 65) 89),(R u107 (R u100 Z1777 100) 107),Z2843,Z3910⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4043,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1091 70),(R u57 Z2072 57),Z3341⟩,⟨(R Z391 u25 25),(R (R Z1347 u28 28) u59 59),(R u48 Z2390 48),Z3575⟩,⟨(R u6 Z635 6),Z1552,(R (R Z2747 u113 113) u125 125),Z3810⟩,⟨(R Z895 u114 114),Z1852,(R (R Z2881 u52 52) u64 64),Z3940⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4071,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1130 7),(R u107 Z2214 107),Z3390⟩,⟨Z454,Z1421,(R u57 (R u50 Z2493 50) 57),Z3632⟩,⟨Z686,(R u32 Z1601 32),(R u126 Z2787 126),Z3840⟩,⟨Z935,(R Z1901 u69 69),Z3096,Z3969⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4120,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 Z1181 32),(R Z2297 u61 61),Z3483⟩,⟨(R u107 Z516 107),(R u89 Z1466 89),Z2607,Z3697⟩,⟨(R u71 Z730 71),(R u65 Z1679 65),Z2818,Z3883⟩,⟨Z994,(R u70 Z1946 70),(R (R (R Z3232 u59 59) u61 61) u64 64),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,(R u71 Z2002 71),Z3319⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z1292 u25 25) u28 28) u58 58),Z2360,Z3545⟩,⟨Z599,(R u32 Z1535 32),(R Z2695 u114 114),Z3782⟩,⟨Z845,Z1784,Z2847,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4048,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1103 70),(R Z2086 u43 43),Z3359⟩,⟨(R u65 Z405 65),Z1354,(R u107 Z2420 107),Z3591⟩,⟨(R u6 Z647 6),Z1573,(R (R Z2752 u113 113) u125 125),Z3825⟩,⟨Z902,Z1860,Z2886,Z3945⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4076,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1148 71),(R (R (R u107 Z2221 107) u108 108) u123 123),Z3415⟩,⟨Z463,Z1428,(R u57 Z2502 57),Z3645⟩,⟨(R u7 Z695 7),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2802 u114 114),Z3859⟩,⟨Z947,(R u6 Z1912 6),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3974⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4136,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1196,(R Z2302 u61 61),Z3491⟩,⟨Z528,Z1481,(R (R Z2619 u52 52) u59 59),Z3727⟩,⟨(R u48 (R u32 Z755 32) 48),(R u50 Z1701 50),Z2823,Z3896⟩,⟨Z1002,(R u70 Z1951 70),(R (R Z3236 u59 59) u64 64),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4029,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1069 6),Z2011,Z3325⟩,⟨(R u71 (R u70 Z345 70) 71),(R u89 Z1296 89),(R u126 Z2365 126),Z3563⟩,⟨Z613,(R u32 Z1539 32),Z2710,Z3787⟩,⟨Z856,(R u100 Z1829 100),Z2856,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4057,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1116 7),Z2126,Z3376⟩,⟨Z424,Z1404,(R u107 Z2425 107),Z3602⟩,⟨(R u70 Z667 70),Z1579,(R u50 Z2759 50),Z3829⟩,⟨Z911,Z1881,Z2908,Z3949⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4085,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1155 71),(R u48 (R u44 Z2242 44) 48),Z3427⟩,⟨Z474,(R (R Z1453 u25 25) u61 61),(R u50 Z2551 50),Z3665⟩,⟨(R u7 Z706 7),(R u1 Z1647 1),Z2809,Z3863⟩,⟨(R (R Z973 u28 28) u52 52),(R u6 Z1924 6),(R u126 Z3200 126),Z3980⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4154,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 (R u89 Z1246 89) 121),Z2317,Z3501⟩,⟨Z556,Z1486,(R Z2645 u123 123),Z3739⟩,⟨Z792,Z1724,Z2834,Z3902⟩,⟨Z1019,(R u7 Z1967 7),Z3247,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4034,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1076 6),(R Z2034 u36 36),Z3333⟩,⟨(R u1 Z377 1),Z1339,Z2382,Z3569⟩,⟨Z625,(R u32 Z1544 32),(R Z2725 u61 61),Z3803⟩,⟨Z866,(R (R u100 Z1847 100) u108 108),Z2863,Z3933⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4062,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u7 Z1124 7),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3384⟩,⟨Z437,Z1411,(R u48 (R u44 Z2442 44) 48),Z3616⟩,⟨(R u70 Z676 70),(R Z1584 u96 96),(R Z2777 u62 62),Z3833⟩,⟨Z925,Z1890,(R u57 Z2926 57),Z3961⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4114,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u32 Z1168 32),Z2281,Z3446⟩,⟨(R u107 Z504 107),Z1457,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3674⟩,⟨(R u71 Z723 71),(R u1 Z1655 1),Z2813,Z3875⟩,⟨(R (R Z977 u28 28) u52 52),(R u70 Z1938 70),(R u126 (R Z3208 u125 125) 126),Z3984⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4159,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 (R u89 Z1255 89) 121),(R (R Z2327 u105 105) u125 125),Z3510⟩,⟨(R Z577 u108 108),(R Z1506 u62 62),Z2680,Z3761⟩,⟨(R u1 Z808 1),Z1758,Z2838,Z3906⟩,⟨Z1032,(R u7 Z1977 7),(R (R Z3263 u123 123) u125 125),Z4010⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
