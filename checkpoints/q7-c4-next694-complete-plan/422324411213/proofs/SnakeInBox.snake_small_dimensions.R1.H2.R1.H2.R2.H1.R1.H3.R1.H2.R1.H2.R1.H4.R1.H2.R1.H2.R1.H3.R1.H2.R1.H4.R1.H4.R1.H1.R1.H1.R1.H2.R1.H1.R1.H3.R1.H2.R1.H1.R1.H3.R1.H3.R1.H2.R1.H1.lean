import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2194786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 327685) (lf 286739) (lf 286739)) (lf 4094009381) (lf 5167996997) (lf 7584211047)) (node (node (lf 1695903) (lf 16107044881) (lf 1695903) (lf 1695903)) (lf 170428060712982) (lf 14430134467) (lf 16712106168)) (node (node (lf 10404224882845128286226) (lf 136354877866086) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 864795044787617948) (lf 14832853197) (lf 3277089)) (node (lf 6644129827) (lf 598085) (lf 131407277777095) (lf 3490139))) (node (node (node (lf 172037) (lf 16107044869) (lf 172037) (lf 172037)) (lf 4228259887) (lf 15906513101) (lf 132507192058063)) (node (node (lf 5570256915) (lf 138548666662936) (lf 5570256915) (lf 5570256915)) (lf 66524816023593) (lf 6376054807) (lf 1139544861982818492)) (node (lf 4093911069) (lf 516127) (lf 14967070927) (lf 3260721)) (node (lf 11074289796) (lf 118211393167559) (lf 61030211084363) (lf 3391851))) (node (node (node (lf 1122313) (lf 13422878792) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 14027448519) (lf 1657386792527724592)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 105015911276699) (lf 8120885321) (lf 3416479)) (node (lf 2214846487) (lf 106115691389105) (lf 14765654176) (lf 3440955)) (node (lf 126455515504774) (lf 44535120437257) (lf 1071985919098699946) (lf 3424627))) (node (node (node (lf 1417373) (lf 10201735192) (lf 1417373) (lf 1417373)) (lf 132504104607917) (lf 132505178595529) (lf 1085497268139327664)) (node (node (lf 3825410071) (lf 131954818023496) (lf 3825410071) (lf 3825410071)) (lf 68723570860077) (lf 121510733373595) (lf 3211535)) (node (lf 12819095703) (lf 5570650179) (lf 7315677253) (lf 3195211)) (node (lf 129204361732267) (lf 58829979607107) (lf 139104396091627) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 12885426181) (lf 1204357) (lf 1204357)) (lf 11611234469) (lf 6241787981) (lf 7584210991)) (node (node (lf 270353) (lf 16912449553) (lf 270353) (lf 270353)) (lf 466985) (lf 981902380672499858) (lf 208915598770268)) (node (node (lf 102814874558611) (lf 138554169589866) (lf 102814874558611) (lf 102814874558611)) (lf 4362592315) (lf 139103053766813) (lf 3375401)) (node (lf 12013854883) (lf 109964384813188) (lf 1071984270166769830) (lf 3514795))) (node (node (node (lf 1220741) (lf 16912449541) (lf 1220741) (lf 1220741)) (lf 7449468971) (lf 8707854109071898132676) (lf 1080995317913796814)) (node (node (lf 10403111059) (lf 14362001448) (lf 10403111059) (lf 10403111059)) (lf 16644571321) (lf 122609976631495) (lf 25636356158)) (node (lf 6241624093) (lf 105565935583390) (lf 122610245099727) (lf 3424565)) (node (lf 2751782947) (lf 127007486173379) (lf 61030076801067) (lf 3309933))) (node (node (node (lf 900799099506311300) (lf 14630838362) (lf 900799099506311300) (lf 900799099506311300)) (lf 35737416622121) (lf 14966972619) (lf 132507192074449)) (node (node (lf 5838659603) (lf 109964048269376) (lf 5838659603) (lf 5838659603)) (lf 855787295844221082) (lf 1794139) (lf 3547567)) (node (lf 4228112411) (lf 106115557171361) (lf 811075) (lf 3309885)) (node (lf 10920688686960707141640) (lf 128107132035271) (lf 62129722712141) (lf 3252619))) (node (node (node (lf 253969) (lf 12885426193) (lf 253969) (lf 253969)) (lf 12550824099) (lf 16174948557) (lf 2007251)) (node (node (lf 101715631349897) (lf 126458199326806) (lf 101715631349897) (lf 101715631349897)) (lf 68723839311917) (lf 999920078253867210) (lf 3326223)) (node (lf 1318945) (lf 13624713411) (lf 195720318304324) (lf 3178833)) (node (lf 129204361715875) (lf 120410416455883) (lf 139104127639725) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 14362001413) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 7315628109) (lf 7449960527)) (node (node (lf 1319057) (lf 105563317338136) (lf 1319057) (lf 1319057)) (lf 8120705081) (lf 5570600981) (lf 1711436585126035516)) (node (lf 120409073868947) (lf 4362592287) (lf 1826911) (lf 3522857)) (node (lf 1351717) (lf 56629748359235) (lf 136904835915977) (lf 3457381))) (node (node (node (lf 73735) (lf 10201653272) (lf 73735) (lf 73735)) (lf 11879702699) (lf 6376005711) (lf 1076488969238724782)) (node (node (lf 1220629) (lf 16107044904) (lf 1220629) (lf 1220629)) (lf 1414164371881812010) (lf 122060220809414) (lf 3162371)) (node (lf 14832345243) (lf 35738356260913) (lf 14967087265) (lf 3359031)) (node (lf 6912548903) (lf 8486430125394151096454) (lf 13355938164155175485482) (lf 3342703))) (node (node (node (lf 368669) (lf 15704580202) (lf 368669) (lf 368669)) (lf 62126769446957) (lf 16040845519) (lf 132507057856689)) (node (node (lf 118208171548823) (lf 128655746220096) (lf 118208171548823) (lf 118208171548823)) (lf 1548349) (lf 12765570287955625001034) (lf 3227913)) (node (lf 6375858207) (lf 869299194305118368) (lf 6913024035) (lf 3440961)) (node (lf 1400875) (lf 1044949476249747652) (lf 8389533805) (lf 3449251))) (node (node (node (lf 647215) (lf 14362001425) (lf 647215) (lf 647215)) (lf 169328817668132) (lf 712787) (lf 1728691)) (node (node (lf 828746454143238280) (lf 138552827412566) (lf 828746454143238280) (lf 828746454143238280)) (lf 95509714830349899919622172) (lf 999919527894007962) (lf 3227927)) (node (lf 10805813401) (lf 14161633475) (lf 195720318058532) (lf 3391829)) (node (lf 1053937981860438178) (lf 129207314784459) (lf 1135039063399415980) (lf 3539327)))) (node (node (node (node (lf 1597603) (lf 15435874309) (lf 1597603) (lf 1597603)) (lf 8707709976289488486564) (lf 14832738507) (lf 110620845065368920025317422)) (node (node (lf 1543675923) (lf 126454038577176) (lf 1543675923) (lf 1543675923)) (lf 4362543129) (lf 6241689621) (lf 139104597410012)) (node (lf 1946378261) (lf 516155) (lf 6376054863) (lf 3309867)) (node (lf 3020234789) (lf 98530627489893313900199942) (lf 131957033582792) (lf 3408231))) (node (node (node (lf 1122439) (lf 12483354682) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 6375989319) (lf 1657386792662171696)) (node (node (lf 204821) (lf 109963645616186) (lf 204821) (lf 204821)) (lf 105016045559963) (lf 999917328870719638) (lf 3227907)) (node (lf 12684861589) (lf 11806208975238511067168) (lf 122060556337312) (lf 3506487)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 1071986469458690250) (lf 3457393))) (node (node (node (lf 1679505) (lf 16644104312) (lf 1679505) (lf 1679505)) (lf 91882494649641645491191824) (lf 62127843418185) (lf 1085498367919587504)) (node (node (lf 963857191810515078) (lf 117661166649416) (lf 963857191810515078) (lf 963857191810515078)) (lf 68723839311931) (lf 12765570287405265141786) (lf 3260685)) (node (lf 14966595743) (lf 4765294659) (lf 15504007331) (lf 3490115)) (node (lf 10994520702001000833058) (lf 1044949476249731208) (lf 68727060930605) (lf 3219847))) (node (node (node (lf 1302663) (lf 15435874321) (lf 1302663) (lf 1302663)) (lf 1387141674337337364) (lf 6107619411) (lf 2039929)) (node (node (lf 32437539397651) (lf 136354072559706) (lf 32437539397651) (lf 32437539397651)) (lf 139100906021037) (lf 6241869853) (lf 3244315)) (node (lf 1335331) (lf 4899512387) (lf 1612349146651181094) (lf 3490135)) (node (lf 7315234859) (lf 129207314768067) (lf 1957999) (lf 1089553))))) (node (node (node (node (node (lf 548883) (lf 1089576) (lf 548883) (lf 548883)) (lf 7315234853) (lf 6241755211) (lf 62129856897103)) (node (node (lf 1695919) (lf 16107315312) (lf 1695919) (lf 1695919)) (lf 1396149973103722518) (lf 14430134419) (lf 136905574121656)) (node (node (lf 10404368998033204142098) (lf 138553901154406) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1135011022429847708) (lf 16980353243) (lf 3162407)) (node (lf 11208532131) (lf 630853) (lf 1071984270166999238) (lf 3277151))) (node (node (node (lf 303109) (lf 16107217008) (lf 303109) (lf 303109)) (lf 7449485359) (lf 14832738501) (lf 132507192058031)) (node (node (lf 10109185061857406386195) (lf 12482723880) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 66524279021593) (lf 52232641470487) (lf 7449862207)) (node (lf 6241394717) (lf 106115691405487) (lf 14967070879) (lf 3309873)) (node (lf 94569074278532) (lf 127007486189767) (lf 61030211084331) (lf 3441003))) (node (node (node (lf 40134926082057) (lf 14362001415) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 14966989007) (lf 132507192107241)) (node (node (lf 1677910035) (lf 131953878499386) (lf 1677910035) (lf 1677910035)) (lf 105015911211163) (lf 991305) (lf 3449251)) (node (lf 4228128799) (lf 106115691389089) (lf 1859683) (lf 3522875)) (node (lf 26940786663461) (lf 5436416009) (lf 1941613) (lf 3473779))) (node (node (node (lf 1679517) (lf 327697) (lf 1679517) (lf 1679517)) (lf 864788446912544912) (lf 16174948559) (lf 811091)) (node (node (lf 101715631349911) (lf 136352864600136) (lf 101715631349911) (lf 101715631349911)) (lf 4362575917) (lf 122610245066907) (lf 3244303)) (node (lf 14966579351) (lf 6644392003) (lf 7315677221) (lf 3293515)) (node (lf 102815948431523) (lf 12175256455500821782594) (lf 132507057873101) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 12885991488) (lf 1335429) (lf 1335429)) (lf 12684992683) (lf 7315529805) (lf 7449960551)) (node (node (lf 401425) (lf 16912621692) (lf 401425) (lf 401425)) (lf 466969) (lf 680005) (lf 208915598770236)) (node (node (lf 120409073885339) (lf 136355548954736) (lf 120409073885339) (lf 120409073885339)) (lf 35738356244511) (lf 16980353229) (lf 3408169)) (node (lf 15235080355) (lf 112163408068740) (lf 1071983720075411622) (lf 3375461))) (node (node (node (lf 1351813) (lf 16912523388) (lf 1351813) (lf 1351813)) (lf 4228243495) (lf 1695823) (lf 1080995317913796782)) (node (node (lf 12013756563) (lf 14630469672) (lf 12013756563) (lf 12013756563)) (lf 16644513944) (lf 122609976631447) (lf 210014103650366)) (node (lf 10805813403) (lf 105565935485086) (lf 122610245099679) (lf 3473717)) (node (lf 56627600613411) (lf 127008023044291) (lf 61030076604459) (lf 3342701))) (node (node (node (lf 237585) (lf 15435874311) (lf 237585) (lf 237585)) (lf 62125695688745) (lf 16040714443) (lf 132507192074417)) (node (node (lf 5838725143) (lf 117660629778496) (lf 5838725143) (lf 5838725143)) (lf 855787295844155546) (lf 51133398278171) (lf 3383707)) (node (lf 6375596059) (lf 106115557105825) (lf 811043) (lf 3350935)) (node (lf 10920724715757726105608) (lf 128107132035269) (lf 8389501035) (lf 3375481))) (node (node (node (lf 385041) (lf 12886089792) (lf 385041) (lf 385041)) (lf 12550824083) (lf 16174948553) (lf 2007219)) (node (node (lf 6789122479188201341064) (lf 128657222615126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723839311901) (lf 999920078253867162) (lf 3490067)) (node (lf 10625473221738958618640) (lf 15235326147) (lf 195720318304292) (lf 3211601)) (node (lf 129205167055019) (lf 129206509478091) (lf 139104396091597) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 14362386518) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 100344827939109294114947140) (lf 7449960495)) (node (node (lf 1450129) (lf 109961363914776) (lf 1450129) (lf 1450129)) (lf 8120639529) (lf 761925) (lf 139104664527069)) (node (lf 837756402579759250) (lf 532543) (lf 6376087639) (lf 3162411)) (node (lf 2751766563) (lf 56630687899719) (lf 136905372803273) (lf 3506533))) (node (node (node (lf 188423) (lf 327687) (lf 188423) (lf 188423)) (lf 11879702695) (lf 7449747535) (lf 1974385)) (node (node (lf 1677893651) (lf 16643981352) (lf 1677893651) (lf 1677893651)) (lf 1414164371881811994) (lf 122060220809366) (lf 3187075)) (node (lf 10805813397) (lf 96716463925156082222497824) (lf 14966988961) (lf 3408183)) (node (lf 3154436131) (lf 8486466154191170060422) (lf 131407546245323) (lf 3375473))) (node (node (node (lf 630829) (lf 16107044871) (lf 630829) (lf 630829)) (lf 62126769446953) (lf 8781650092566125297862) (lf 132507057660081)) (node (node (lf 711652314142883974) (lf 131954281152576) (lf 711652314142883974) (lf 711652314142883974)) (lf 4362575931) (lf 12765570287955625000986) (lf 3178765)) (node (lf 10805829787) (lf 869299194305052832) (lf 7181459523) (lf 3473729)) (node (lf 58827831877675) (lf 936859236700815496) (lf 7584194637) (lf 3473785))) (node (node (node (lf 9961593105864873607174) (lf 14362484822) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 169328817668116) (lf 745555) (lf 134155586912434)) (node (node (lf 828750302635278472) (lf 126458467762266) (lf 828750302635278472) (lf 828750302635278472)) (lf 106115557187757) (lf 1810525) (lf 3277079)) (node (lf 12953329821) (lf 15235375299) (lf 1892455) (lf 3424597)) (node (lf 1417261) (lf 120410416439491) (lf 1080994218401956012) (lf 1105925)))) (node (node (node (node (lf 873787397950718084) (lf 15436128358) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 15906480331) (lf 132507192090855)) (node (node (lf 1812111379) (lf 128653061865496) (lf 1812111379) (lf 1812111379)) (lf 8120705081) (lf 1531274456344330260) (lf 139104597409980)) (node (lf 4093878299) (lf 4228341807) (lf 6376054815) (lf 3326251)) (node (lf 3020234789) (lf 113812943986883) (lf 136355080093896) (lf 3424615))) (node (node (node (lf 1237127) (lf 12885426183) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 7449731143) (lf 13577312605488510795824)) (node (node (lf 237589) (lf 117660227125306) (lf 237589) (lf 237589)) (lf 103916399648939) (lf 712777) (lf 3260675)) (node (lf 14832607389) (lf 11806208974138999439392) (lf 14899970208) (lf 3522871)) (node (lf 127005338427555) (lf 44535120453701) (lf 1071986469458690218) (lf 3482023))) (node (node (node (lf 1286277) (lf 16912449543) (lf 1286277) (lf 1286277)) (lf 106114751783085) (lf 12396576851988690042896) (lf 8892402629997261095088)) (node (node (lf 1253401) (lf 119860189937736) (lf 1253401) (lf 1253401)) (lf 4094124077) (lf 122610379350219) (lf 3293453)) (node (lf 10671579287) (lf 5033730115) (lf 15772442819) (lf 3211591)) (node (lf 10994736874783114616866) (lf 1663051) (lf 8389501005) (lf 3375485))) (node (node (node (lf 1433735) (lf 15436226662) (lf 1433735) (lf 1433735)) (lf 4228177943) (lf 6107586627) (lf 25233924152)) (node (node (lf 50031738724379) (lf 138553095848026) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021021) (lf 68725718605853) (lf 3277083)) (node (lf 2617548835) (lf 5167947843) (lf 1612345298024710182) (lf 3359067)) (node (lf 3288703013) (lf 981897982156300482) (lf 62129856929895) (lf 1187973))))) (node (node (node (node (node (lf 548899) (lf 12482723845) (lf 548899) (lf 548899)) (lf 7315365933) (lf 7315497035) (lf 62129856897071)) (node (node (lf 927837191354318982) (lf 16643981329) (lf 927837191354318982) (lf 927837191354318982)) (lf 1515577) (lf 14698569923) (lf 16712007864)) (node (node (lf 102815008792731) (lf 131957099724906) (lf 102815008792731) (lf 102815008792731)) (lf 1135012671898615964) (lf 14832853149) (lf 3227943)) (node (lf 11476967587) (lf 112713432342723) (lf 1071984270166999206) (lf 3318163))) (node (node (node (lf 565253) (lf 16643981317) (lf 565253) (lf 565253)) (lf 3154468903) (lf 15906480325) (lf 131407411994831)) (node (node (lf 10134659219) (lf 12885426216) (lf 10134659219) (lf 10134659219)) (lf 136902151184537) (lf 52232641372183) (lf 25636487262)) (node (lf 4093878293) (lf 106115691405471) (lf 14967038159) (lf 3375413)) (node (lf 11544076420) (lf 127008023060679) (lf 59930565173291) (lf 3457387))) (node (node (node (lf 79791760533807327459983364) (lf 14362402902) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8781505959783715651750) (lf 16040730831) (lf 132507192107217)) (node (node (lf 2080579607) (lf 136351925076026) (lf 2080579607) (lf 2080579607)) (lf 102816351084699) (lf 598041) (lf 3482023)) (node (lf 6375612447) (lf 106115691323553) (lf 843875) (lf 3178813)) (node (lf 31338833174565) (lf 12101424440460528091144) (lf 7584194667) (lf 3506547))) (node (node (node (lf 1679533) (lf 1187880) (lf 1679533) (lf 1679533)) (lf 1080961229026328720) (lf 14027432137) (lf 24831082578)) (node (node (lf 101715094462601) (lf 138551887888456) (lf 101715094462601) (lf 101715094462601)) (lf 4362575901) (lf 122610245001371) (lf 3260687)) (node (lf 14966841503) (lf 97322144410151951708749891) (lf 6644342821) (lf 3342667)) (node (lf 129205167038635) (lf 12175328513094859710530) (lf 132507057873069) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 13422362629) (lf 1597573) (lf 1597573)) (lf 15906218155) (lf 6241755205) (lf 61030076833871)) (node (node (lf 663569) (lf 10200875032) (lf 663569) (lf 663569)) (lf 991289) (lf 679957) (lf 208915598639164)) (node (node (lf 102815008776339) (lf 138554572243056) (lf 102815008776339) (lf 102815008776339)) (lf 4362592315) (lf 16980353181) (lf 3424553)) (node (lf 15235113123) (lf 112163609419908) (lf 136905372803303) (lf 3391845))) (node (node (node (lf 1613957) (lf 1105937) (lf 1613957) (lf 1613957)) (lf 7449468967) (lf 5436465227) (lf 1080995317913600174)) (node (node (lf 14161240211) (lf 15435874344) (lf 14161240211) (lf 14161240211)) (lf 1531963) (lf 118211661586583) (lf 210014103650366)) (node (lf 10537361557) (lf 105015844126878) (lf 1004422578034032798) (lf 3506485)) (node (lf 3154452519) (lf 127008023109831) (lf 13355938164705535475786) (lf 3285391))) (node (node (node (lf 368657) (lf 15436144742) (lf 368657) (lf 368657)) (lf 62126769446959) (lf 14966972615) (lf 132507191877809)) (node (node (lf 84023517438318590189256710) (lf 119859653066816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 846779546229620890) (lf 52232909905995) (lf 3178761)) (node (lf 4228112407) (lf 106115288670369) (lf 7181492323) (lf 3375425)) (node (lf 10920724719606218145800) (lf 128106595131529) (lf 7315742797) (lf 3408249))) (node (node (node (lf 647185) (lf 13422362641) (lf 647185) (lf 647185)) (lf 102266595197074) (lf 8855378520966094717072) (lf 1859795)) (node (node (lf 720660063086346376) (lf 131955757547606) (lf 720660063086346376) (lf 720660063086346376)) (lf 8389107757) (lf 999920078253801626) (lf 3162391)) (node (lf 10805829785) (lf 13624729795) (lf 195719646969892) (lf 3342673)) (node (lf 129205167022243) (lf 120410282221763) (lf 139104396091565) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 14630469637) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 14027432139) (lf 7449927759)) (node (node (lf 1712273) (lf 117657945423896) (lf 1712273) (lf 1712273)) (lf 8120639513) (lf 761877) (lf 139104664395965)) (node (lf 981871590655615122) (lf 4362592303) (lf 6376087631) (lf 3195179)) (node (lf 2751766563) (lf 56630687883331) (lf 1117024664621465800) (lf 3539301))) (node (node (node (lf 319495) (lf 1105960) (lf 319495) (lf 319495)) (lf 12819243183) (lf 6375989323) (lf 62129856946225)) (node (node (lf 172051) (lf 16912449576) (lf 172051) (lf 172051)) (lf 1414163272302936090) (lf 118211594469526) (lf 3195139)) (node (lf 12684894365) (lf 11806208975238779568176) (lf 14832771233) (lf 3424567)) (node (lf 6912532515) (lf 8486466157489772093574) (lf 130307900137643) (lf 3408241))) (node (node (node (lf 9887797121271134814212) (lf 16107233392) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 91880723694654925561987088) (lf 1712209) (lf 132506789224625)) (node (node (lf 963853893275631750) (lf 136352327729216) (lf 963853893275631750) (lf 963853893275631750)) (lf 35738222026797) (lf 12765570287955624935450) (lf 3195149)) (node (lf 10805829783) (lf 869299194036617376) (lf 15772475619) (lf 3522881)) (node (lf 58827831894059) (lf 1044945627757707400) (lf 7584194605) (lf 3539321))) (node (node (node (lf 1302673) (lf 14630469649) (lf 1302673) (lf 1302673)) (lf 169328549068820) (lf 680003) (lf 16980582645)) (node (node (lf 828750302635262088) (lf 128657491050586) (lf 828750302635262088) (lf 828750302635262088)) (lf 106115557187741) (lf 6241869901) (lf 3162395)) (node (lf 12953329817) (lf 8338874188302428700867) (lf 61029808365607) (lf 3473749)) (node (lf 3020251173) (lf 129206509461699) (lf 1135037413930401964) (lf 1089543)))) (node (node (node (node (lf 1089541) (lf 15704342533) (lf 1089541) (lf 1089541)) (lf 3288719403) (lf 14027432133) (lf 132507192090831)) (node (node (lf 1812127763) (lf 131951596797976) (lf 1812127763) (lf 1812127763)) (lf 3825541145) (lf 1761367) (lf 139104597278908)) (node (lf 6241361947) (lf 4228341791) (lf 12913148743045081579550) (lf 3178801)) (node (lf 335909) (lf 118210990497987) (lf 136355549880520) (lf 3457383))) (node (node (node (lf 1368199) (lf 12886007872) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 7449862223) (lf 13577312605488510795824)) (node (node (lf 85771907383428) (lf 119859250413626) (lf 85771907383428) (lf 85771907383428)) (lf 103916399648923) (lf 991319) (lf 3293443)) (node (lf 1302559) (lf 106115691421873) (lf 122060556337312) (lf 3359035)) (node (lf 95668720124038) (lf 40136939708425) (lf 1071986469458493610) (lf 3359091))) (node (node (node (lf 1417349) (lf 16912539772) (lf 1417349) (lf 1417349)) (lf 132503030849709) (lf 14027448525) (lf 1085498367919390896)) (node (node (lf 18143619768341) (lf 126457259802696) (lf 18143619768341) (lf 18143619768341)) (lf 4094124061) (lf 122610379350171) (lf 3326221)) (node (lf 12819095707) (lf 5570601027) (lf 15772442787) (lf 3490121)) (node (lf 96218878664867) (lf 58829979623499) (lf 8389500973) (lf 3391869))) (node (node (node (lf 1695879) (lf 15704342545) (lf 1695879) (lf 1695879)) (lf 170428463513638) (lf 6107586579) (lf 136905641238713)) (node (node (lf 50031738740763) (lf 128658296356966) (lf 50031738740763) (lf 50031738740763)) (lf 139101174472877) (lf 8389369933) (lf 3178785)) (node (lf 2885984291) (lf 565315) (lf 1612349146650951718) (lf 3391835)) (node (lf 4094042157) (lf 1053955576194228418) (lf 7584211051) (lf 10200743941))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12483338298) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686315) (lf 5436448837) (lf 7584211023)) (node (node (lf 139273) (lf 16644186232) (lf 139273) (lf 139273)) (lf 532537) (lf 14698569875) (lf 2072701)) (node (node (lf 120407194837147) (lf 136355146301546) (lf 120407194837147) (lf 120407194837147)) (lf 1564735) (lf 139103053766861) (lf 3309863)) (node (lf 11476983971) (lf 918844288368394372) (lf 1044962122311188646) (lf 3342687))) (node (node (node (lf 1122437) (lf 16644087928) (lf 1122437) (lf 1122437)) (lf 4228243499) (lf 15906611405) (lf 131407411994799)) (node (node (lf 10403094675) (lf 13422362664) (lf 10403094675) (lf 10403094675)) (lf 12886417560) (lf 12617996332616565440534) (lf 25636487230)) (node (lf 6241361941) (lf 105565935583406) (lf 14967038111) (lf 3391797)) (node (lf 1368103) (lf 118211393151171) (lf 61030076801099) (lf 3178861))) (node (node (node (lf 684626317392527492) (lf 14630469639) (lf 684626317392527492) (lf 684626317392527492)) (lf 1450033) (lf 13893198023) (lf 132507192107185)) (node (node (lf 5838675991) (lf 138550948364346) (lf 5838675991) (lf 5838675991)) (lf 855787295844221098) (lf 991257) (lf 3514795)) (node (lf 2080595991) (lf 106115557171377) (lf 876643) (lf 3277117)) (node (lf 10920724719606218145828) (lf 128106595147973) (lf 68727060930667) (lf 3539315))) (node (node (node (lf 918828892453732484) (lf 12482723857) (lf 918828892453732484) (lf 918828892453732484)) (lf 1080969475564880016) (lf 132505178579145) (lf 2007267)) (node (node (lf 101715094446217) (lf 119861129461846) (lf 101715094446217) (lf 101715094446217)) (lf 8389140541) (lf 120410684874907) (lf 3293455)) (node (lf 8191210140627843104918) (lf 13356277955) (lf 7315431461) (lf 3490125)) (node (lf 102816082649251) (lf 12175328519692063694914) (lf 139104127639757) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 13422862408) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 7315497029) (lf 61030076833839)) (node (node (lf 1187977) (lf 102264782405656) (lf 1187977) (lf 1187977)) (lf 4362543145) (lf 6241804309) (lf 1711436585126035516)) (node (node (lf 120409073901723) (lf 138555109113976) (lf 120409073901723) (lf 120409073901723)) (lf 4362592303) (lf 1135028616763637916) (lf 3457321)) (node (lf 8338730055520019054755) (lf 1630279) (lf 132506789404873) (lf 3424613))) (node (node (node (lf 1105927) (lf 1187975) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 5436465223) (lf 1080995317645164718)) (node (node (lf 7748434236364146507923) (lf 15704342568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638710399019) (lf 122609976533143) (lf 210014103650366)) (node (lf 12684861595) (lf 1581121) (lf 14967087313) (lf 3522869)) (node (lf 56628003282983) (lf 7896134315035445444742) (lf 13355938164705535475754) (lf 3309935))) (node (node (node (lf 630801) (lf 15704342535) (lf 630801) (lf 630801)) (lf 35737416605737) (lf 16040714439) (lf 132507057856721)) (node (node (lf 118207768879251) (lf 126456722931776) (lf 118207768879251) (lf 118207768879251)) (lf 855786745484361882) (lf 52232909905947) (lf 3211529)) (node (lf 6375596055) (lf 869299194305118384) (lf 6913024067) (lf 3408193)) (node (lf 10920724719606218129416) (lf 128107132035209) (lf 7315742765) (lf 3424633))) (node (node (node (lf 385055) (lf 13422960712) (lf 385055) (lf 385055)) (lf 4094107685) (lf 1728595) (lf 1859763)) (node (node (lf 828750302635278484) (lf 136353804124246) (lf 828750302635278484) (lf 828750302635278484)) (lf 8389107741) (lf 990912328639266970) (lf 3211543)) (node (lf 12953329823) (lf 15235342531) (lf 1603340847549022244) (lf 3375445)) (node (lf 837765199746654370) (lf 129206375243971) (lf 1135039063399416012) (lf 3473791)))) (node (node (node (node (lf 1597587) (lf 14630821978) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 13758980293) (lf 7449927727)) (node (node (lf 1204243) (lf 119856968712216) (lf 1204243) (lf 1204243)) (lf 4362543145) (lf 565269) (lf 139104127525053)) (node (lf 1286173) (lf 4362592287) (lf 6376087583) (lf 3260715)) (node (lf 303139) (lf 56630687948871) (lf 136355549880550) (lf 3359079))) (node (node (node (lf 581639) (lf 12482723847) (lf 581639) (lf 581639)) (lf 16040468655) (lf 7449731147) (lf 1657386792662171728)) (node (node (lf 1946361877) (lf 105565599039546) (lf 1946361877) (lf 1946361877)) (lf 1414164371814563866) (lf 122060220711062) (lf 3219847)) (node (lf 14832378013) (lf 11806208975238779568160) (lf 14899970256) (lf 3473719)) (node (lf 6912598055) (lf 8486466157489704943750) (lf 129207851638955) (lf 3441009))) (node (node (node (lf 1286289) (lf 16643981319) (lf 1286289) (lf 1286289)) (lf 91882494582086001678942224) (lf 62127843434573) (lf 1085498367919587536)) (node (node (lf 963857191877664902) (lf 138551351017536) (lf 963857191877664902) (lf 963857191877664902)) (lf 35738222026781) (lf 12765561280206010400794) (lf 3244301)) (node (lf 12819112095) (lf 869298094524989600) (lf 15504007363) (lf 3547567)) (node (lf 58827831861283) (lf 1044949476249747592) (lf 68727060930637) (lf 3187075))) (node (node (node (lf 1695889) (lf 14630920282) (lf 1695889) (lf 1695889)) (lf 169328817504276) (lf 679955) (lf 16913465589)) (node (node (lf 1269787) (lf 131956025983066) (lf 1269787) (lf 1269787)) (lf 139101174472891) (lf 8389369947) (lf 3195163)) (node (lf 7084274890716363292816) (lf 1613893) (lf 1612349146651181126) (lf 3490133)) (node (lf 4094009387) (lf 129207314800843) (lf 1135039063399170220) (lf 1106053)))) (node (node (node (node (lf 73733) (lf 15704563818) (lf 73733) (lf 73733)) (lf 3288719399) (lf 14832771277) (lf 132507192090799)) (node (node (lf 5570224147) (lf 136349643374616) (lf 5570224147) (lf 5570224147)) (lf 8120639529) (lf 6376054855) (lf 139104060407996)) (node (lf 2214830101) (lf 516143) (lf 14967070935) (lf 3211569)) (node (lf 368677) (lf 127007083520195) (lf 1925227) (lf 3359083))) (node (node (node (lf 1630343) (lf 13422362631) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 14027448523) (lf 1657386792661942320)) (node (node (lf 85772108734596) (lf 126456320278586) (lf 85772108734596) (lf 85772108734596)) (lf 103916399583387) (lf 712729) (lf 3350935)) (node (lf 2214846491) (lf 106115691421857) (lf 14899871904) (lf 3391803)) (node (lf 126455045701766) (lf 5436416071) (lf 1062978719843958954) (lf 3391859))) (node (node (node (lf 1679493) (lf 10200743953) (lf 1679493) (lf 1679493)) (lf 132504104607919) (lf 14027448521) (lf 1085498367650955440)) (node (node (lf 1677910037) (lf 128656283091016) (lf 1677910037) (lf 1677910037)) (lf 8389107771) (lf 121510733439131) (lf 3162383)) (node (lf 14966579355) (lf 5570617411) (lf 1053968771877191842) (lf 3162443)) (node (lf 102816082665643) (lf 58829979639883) (lf 110016824881924623630434348) (lf 3416479))) (node (node (node (lf 1433759) (lf 15704662122) (lf 1433759) (lf 1433759)) (lf 170428463513622) (lf 14698602707) (lf 16712106216)) (node (node (lf 50031738707987) (lf 131956831289446) (lf 50031738707987) (lf 50031738707987)) (lf 139101174472861) (lf 8389369885) (lf 3211553)) (node (lf 2886000675) (lf 5167980613) (lf 128108608643271) (lf 3440987)) (node (lf 7315267629) (lf 1053962173398221003) (lf 62129856929871) (lf 10201636888))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24461b583690b71 0x19ec3de87e90f95 0x1b0c3f049138cca 0x1ca48bc689122b) (w 0x1f6437049198dc2 0x246e00380730d6a 0xdd248ec1b5036e 0x199c1cd891f87e6)) (q (w 0xe9425849218cd2 0x2496173868a9247 0xc6435349278ba2 0x17a42f380669253) (w 0x1b7c3eb87689257 0x1cc2496c07308b6 0x24c63e5892f8fd2 0x1f5c369493384fa))) (q (q (w 0x1c49ac0550d62 0x156c1fc85be926f 0x1ac635880069273 0x15e249dc6b3016a) (w 0x1adc36a493d8bf6 0x1b8449fc0550dab 0x250611f818e8dc3 0x170410b841b00cd)) (q (w 0xbec49549438b76 0x251e2838066928b 0x24d6003819f1269 0x9f24a4c5550ce5) (w 0x31c13f494b8362 0x253e3628790929b 0xc9416449518ad2 0x255608884ea92a7)))) (q (q (q (w 0x1cdc3cec7bb0f39 0x25663ef87cc92af 0xaf4275495b8f1a 0x106c34c495d8ce2) (w 0x258633582c692bf 0x63a4b1c41b09dd 0x8340334965834e 0x151c2d849678836)) (q (w 0x25a612180848b63 0x1f6c3cfc7e90f3d 0x151c2e589250b5a 0x151c2e585ac92d7) (w 0x25be30d85c092db 0x25c62a385c50b5d 0x25a24b9c1ed0b81 0x15240034969889e))) (q (q (w 0x257a35bc6b70d6a 0x11cc332495f8832 0x25de2a2856a92eb 0x1e5a4bcc3810ad9) (w 0x15ec392897b8fd2 0x25f614481b104ea 0x1c5a4bfc2df04e1 0x12d238bc6fb0f5a)) (q (w 0xe942c885870cda 0x25664ac87269303 0x1fb24c1c5270a7d 0x1b1c3ae49858fa2) (w 0x8c01082748ebb 0x1cf6365873c930f 0x1f2438249898562 0x262e2a2856c8e0b))))) (q (q (q (q (w 0x26363e686c10f1a 0x263e3e787d10f6d 0x20824c8c97b0f95 0x1fa43f349938ba2) (w 0x1a9c4cbc7cb132b 0x266e4a7872a9333 0x26762a282750ada 0x1dda3b8c7df0ee1)) (q (w 0x1c9c13a47778d8e 0x19a4cfc7cd0fbe 0x1b2439749a185fa 0x268e235853e8e5f) (w 0x1e624d2c5110965 0x24bc39249a78d82 0x8413a827d1353 0x1c240e549ab8046))) (q (q (w 0x12ca384c7310d96 0x1c2c0e549ad8a4e 0x1f724d7c7270d82 0x72c40049b18fbe) (w 0x14a41fb84f09367 0x1c943f487bc936b 0x1b1438749b78cca 0x26e616c868c8e1f)) (q (w 0x26ee3e9879d0af1 0x1f9c36587b30c71 0x1b2c3f386a8937b 0x27064cb86a8937f) (w 0x20824e1c9bf0e49 0x73c40c82530b1a 0x2716011801f0362 0x1a9a37bc7d90ded)))) (q (q (q (w 0x12ca4e3c6a9087a 0x1f3c33d49c98cd2 0x6c440049cb8d86 0x1f2c33d49cd9032) (w 0x1f9c4e8c6cb139f 0x1bd24eac6a713a7 0x274c35446f58fae 0x276636187ce93af)) (q (w 0x19fa4e6c9811399 0x1e2c4c549db8cd2 0x1cc43f4874c93bb 0x27861d284b693bf) (w 0x1fb4361873504f9 0x27962c9867e93c7 0x26624c2c9850d4d 0x19a4ccc67b0c02))) (q (q (w 0x1f7c3c649e78bda 0x13144e6880c93d3 0x131c41249cd834e 0x147c25949cd939a) (w 0x27b64e986a493d7 0x19ea4f7c7df0e4d 0x7c4d9499f933e 0x1d1417849b38046)) (q (w 0x10ce21986a493e3 0x2124f9c58d0cfd 0xe942c149f5847e 0x27e64f4870a93ef) (w 0x15144fdc6010af1 0x27fe2a2857a93fb 0x1804500c5450aed 0x281648a87289407)))))) (q (q (q (q (q (w 0x262a4f3c5eb13cd 0x1a32503c0250046 0x26543c54a09940a 0x1c363e8870c9417) (w 0x26aa506c6150d49 0x26ae06080e1139a 0x1c2c3608727130d 0x3844d5827b1366)) (q (w 0x1b2438840e19022 0x1b2c3cb89fe84f7 0x4441674711939e 0x38625f80e09357) (w 0x1f844d9c5d10d11 0x283e5038818939b 0x16ea4f5c47f13d5 0xb7c1594a118cde))) (q (q (w 0x1cc35f86e89427 0x10ca3c3c7870dd3 0x174434544338862 0x285e1c98576942b) (w 0x1fba50cc45d0851 0x286e3c886a70d8a 0x1e2a50ec58d141d 0x27140e54a1f92f6)) (q (w 0x288618986a8938b 0x1c2a511c7e90f15 0x1f843444a258fbe 0x8c00f89c4944f) (w 0x12cc2888a20938b 0x1c2c4e2867f0cd2 0x1c9c36586c10fce 0x202440082750e4a)))) (q (q (q (w 0x3040118021054a 0x15c2514c0e10ffa 0x1e444c9ca1d1326 0x20a413a872b0d8a) (w 0x28a434086850cea 0x28a601280230042 0x170c235861b0cad 0xb9c493868b1042)) (q (w 0x1514406881d1032 0x11c433284bb0a8e 0x1b2c3de86751052 0x1ca436187e10e4a) (w 0x19fc011802104ea 0x1c9c360870b138a 0xa94404880104ea 0x264a4e2c0230042))) (q (q (w 0x19d441480250046 0x1b1439589869327 0x1a1434089930f22 0x1ff45148811138a) (w 0x1f6a070c82501c2 0x1e4634486c5932a 0xa2440049938d52 0x1b2c3f386ae938b)) (q (w 0x382514c78b0c02 0x1f3433d40e1938a 0x1612515c6c1138b 0x1a9a516c543034e) (w 0x172c40e4a2f8626 0x28ce0d3858a9463 0x160a515ca2b0e4d 0xe8425b4a358c42))))) (q (q (q (q (w 0x8dc32b4a378a4a 0x28943934a398cc2 0x28961d185828e4f 0x251a51dc17501e5) (w 0x5841a949478a12 0xbf44a34a3d82aa 0x1a7251fc6990d36 0x251c0338a4185fe)) (q (w 0x290e51f85ed0bd6 0x291604880950a7d 0xe2a523c6230cbd 0x188c0de4a498846) (w 0x641d585830b0e 0x28d61d68a349497 0x29360b9850d0a75 0x188c527c1bb0b09))) (q (q (w 0x268617f89a094a3 0x1f6c36587e71251 0x105c1c54a538d1a 0x1f5c3af4a5586d2) (w 0x1aae18686aa8ebf 0x3fc1f083dd126d 0x75c26984d101f6 0x1e143d74a5783a6)) (q (w 0x296603986190dce 0x1e3a4dac47f1369 0x9ca52dc569122e 0xb9c3464a5d8172) (w 0x29862e5868894bf 0xb1a358c6b30d61 0xe042b446b3860e 0x1f3e48b87ce94c7)))) (q (q (q (w 0x9c2369c6d300a9 0xcda48bc29b05a6 0x182c5174a6585a6 0xf8c35f876494cf) (w 0x1b8403946bf8e36 0x1ad63ec86b48dc3 0x151c38dc5c50ad1 0x9f44c287348ecb)) (q (w 0x29ae2e5868a94d3 0x151c2e683830ad1 0x29be0d8857a94db 0x15e2538c30904fd) (w 0x24543c74a738c16 0x29d60e18638922b 0x15da53bc91514d5 0x29ee1c98a798c16))) (q (q (w 0x1d5253ec78b0ad5 0xff427846c98d92 0x29fe2a3856a8eab 0x1f34360878d0ad5) (w 0x2a0e281869c9503 0x44a542c3070d51 0x17f43524a87890e 0x2a2e4d4827e9513)) (q (w 0x18e2546c2d104e1 0x178432e4a8f84a6 0x2a4e25e88869523 0x21ba54ac4bf10c1) (w 0xc4c13f4a978976 0x21bc1c583d29533 0x1de425384bb071e 0x21ac54c87390d8e))))))) (q (q (q (q (q (q (w 0x29407a8285054a 0x1643fd80d9002e 0x2440478075105e 0x3044398471012a) (w 0x2a4c2888873152a 0x67413a407590e6 0x1b1e0ce898a894f 0x21bc2c883b707a5)) (q (w 0x1643fd838b0976 0x2540478077105e 0xf6454b407790e6 0x23c02c87fb0716) (w 0x2f400b8077012a 0x1fec25f886101da 0x21cc048808f00ae 0x1d64398a9300ea))) (q (q (w 0x1de00a80170abd 0x157e36587bd0cc9 0x143a39cc2d30565 0x1d402c80570a3e) (w 0x1662aa85b880af 0x273c36587e71441 0x21fa3bcc5110536 0x150c2d385f90b72)) (q (w 0x134433286a507b6 0x169e3bd87bd0fce 0x1ef6239851113a2 0x20be13a84970ad9) (w 0xd4a439c28d0cf5 0x2443de8697150a 0x15c28884f30126 0x1f9c03a851f10ee)))) (q (q (q (w 0xa3443987cb0d96 0x21823bcc77910d6 0x19023dec2a5098a 0x1ed40e783c38786) (w 0x15c43c686c10e16 0x21ac129819d0702 0x169a3c6c2850f7a 0xb4413887250d96)) (q (w 0x1a0414285630d36 0x25e22d3c5c30cea 0x1ef60ce82711336 0x1a6c16882850b4e) (w 0x220c432878d0b86 0x19fc2c8886f0b1a 0x169e33a84730d02 0x1fb43c6c7d10f35))) (q (q (w 0x1cd63e8873490d7 0x21fe18989e31441 0x15e44d3c9a70f7d 0x18044e8c1b10cca) (w 0x2a4e43d8a858a8a 0x25e454ac55f0f15 0x220c2c9886f152f 0x21ec2a2819d1526)) (q (w 0x19d433f85a710ca 0x21dc2398779110e 0x1d428884f30a3e 0x6c42bc405780ae) (w 0x169e05c827480eb 0x1a923bcc5c30ad1 0x1e6c361886f8fda 0x1cc651187308d87))))) (q (q (q (q (w 0x19ca43bc19d12ed 0x15744b9487b80ee 0x17ec2a6857692e7 0x2a4e0ce82709447) (w 0x1a344e5c9cb0fc1 0x2a6e3e7867a9533 0x1a3254ec6c50d49 0x1fa43d94a9f8d8a)) (q (w 0x9c23f3c7e71543 0x2a8e0ce87e50e5e 0x17443e74aa58d1a 0x1f7434447cf8cf6) (w 0x1f6c34446c18d82 0x19ea365c7970d96 0xb7c3464aa78536 0x1a462e886909553))) (q (q (w 0x15a2504ca0904e1 0xb142784aab8ba2 0x2ab633883f91272 0x1d5600b81110ea9) (w 0x1ca557c5c70d11 0x171453f46e38dc6 0x2ace18686a69563 0x18fc3dcc7bb0f71)) (q (w 0xeac2584ab58fde 0x2ae62fc86a6956f 0x1a9255dc26d0ce5 0x17445314abd932e) (w 0x2ac0894abf8a8a 0x16de2db82ce9583 0x1cea561c5d10c6d 0x1cd413f473b8eae)))) (q (q (q (w 0x280a563c7e1158b 0x2b1a365c5d10d96 0x9fa563ca5f050e 0x2b1a564c33713be) (w 0x1f443c74ac78626 0x18dc36087b48f1f 0x1dce3e887728d83 0x15aa555c5451555)) (q (w 0x287c2b44acb8baa 0xda41fe4acd8aee 0x2b464cd8270959f 0x1b7a4a8c9510f85) (w 0x269c2bb46df8fae 0x72a4d3c3930cca 0x151c47e49f993f2 0xdc41fe4ad38a8a))) (q (q (w 0x21da56ac4eb09da 0x25d256bc19d15a2 0x25d61c0895192a2 0x1a024fac03d13e9) (w 0x1efc3324ad9850a 0x2b6e33a867e8f7f 0xa3c56ec30904f9 0x230416c88d095bf)) (q (w 0x2b8e2e3863695c3 0x2b9603180650601 0x2b9e285850d00cd 0x15f43cdc9850f35) (w 0xc8428d86a8930b 0xca403f832695d3 0x18c03085f2864f 0x2bae18c82b28653)))))) (q (q (q (q (q (w 0x17c243dc0ad10f5 0x250a2f7c5ef00ca 0x17c616782c7025e 0x18e434589b10f69) (w 0x2bbe2a2857895db 0x1e5a578c46b0cbd 0x11541e947979542 0x5bc08781669543)) (q (w 0x2a861c78aa095e7 0xb1a57ac47f0ce5 0x182c3524af783da 0x2bee362868a95f3) (w 0xb1a57ec9a90501 0x68a57fc189030e 0x4b405e41a3830a 0xbdc34d4b01814e))) (q (q (w 0x2c160f582c69607 0x1c7a508ca11058d 0x95436ac0550daa 0x1ad635a8006960f) (w 0x197a584c17306a5 0x1a2a585c6590842 0x1f7450a4b0d8b8e 0x1e1436d47dd8fbe)) (q (w 0x49c13946db80aa 0x8bc116827c961f 0x2c4e10681f09623 0xb1a36fc6df00e5) (w 0x17940334b1583ca 0x57c1644b178bc6 0x1e863ef87a09633 0x9c4394c7d10e51)))) (q (q (q (w 0x2c762da84ee9637 0x1e9258fc9951511 0xa2c4a647a58f76 0x253623f84b08f77) (w 0x16e2590c3f708a5 0x2c8e1fb85550c4a 0x2c0a592c4090c6d 0xeec31b4b278cea)) (q (w 0x2ca62f0869a8777 0x1502595c7e70d4d 0xeb42c54b2d82ea 0x2cc617b8a82965f) (w 0x2952599c0650609 0x105c5674a55805a 0x2c060148b00959f 0xe320d0c02b0341))) (q (q (w 0xb41c3438d805a 0xe2e016838a870f 0x6920dfc03d037d 0xa405f41a58056) (w 0x36601d80d8817f 0x7020dec03d0379 0xec06a41c1807a 0x35e01d80d681ab)) (q (w 0x25a2069c03b01a5 0xe40234969807e 0x5de0488176808f 0x98a133c09304cd) (w 0x24c13242638126 0x2f601480bc8127 0x122132c09508d9 0xb41c440498072))))) (q (q (q (q (w 0xec601f83b08713 0xeca1dac03f0769 0xfc1d743b3807e 0xede01f83b6875f) (w 0x68a236c02d1491 0x7c02241a38412 0x116046845a803f 0x6e2104c0370731)) (q (w 0x22c12a41b9806a 0x5ae044816a84ab 0x25ba12bc08b04ad 0x22c12c43998aaa) (w 0x33601980cc84b3 0x1d5222dc55914a1 0x2ac43d4755890e 0x21ee01a891c8157))) (q (q (w 0x2b3248ec0131495 0x151c4ba496f8a8a 0x1ae635c800692eb 0x1a35dc6bb000d) (w 0x1b6402a40078d7a 0x1b5e36b80548d7b 0x1ca02ac6dd00a9 0x1b9c03946d98dca)) (q (w 0x28e37580a280e7 0x104a1b2c75906c9 0x1f0c33244138ece 0x1b963e086648dbb) (w 0x1992373c7c50cc9 0x1e243c046658f8e 0x28e3c480a28dd7 0x104a1b2c78906c9)))) (q (q (q (w 0x1d5c3a144138f12 0x1d5e3f4877a8e87 0x1df239fc7df0e7d 0x1f7c3df47598fbe) (w 0x1b963e886e48ecf 0x1c0a376c7d70dd9 0x1f5c38947038fae 0x1c563ec87148e27)) (q (w 0x1b423b0c7d90ec1 0x1f2437846d18f92 0x1ae63e486b88de3 0x1aea390c7ad0e41) (w 0x1eb435e46bb8f5a 0x1b663d686d88d7b 0x1a3b1c7850ec5 0x1e1403940078f0a))) (q (q (w 0x1563a5805480e7 0x6a01dc03b0035 0x1fcc00d407d80fa 0xbe017801a8e97) (w 0x6a01cc0390035 0xfc00d403d807a 0x1e603c801a807f 0x6a03dc07b0035)) (q (w 0x212400d477b905a 0x1e0641c801a8efb 0x6a3c2c8350035 0x20c400d4789909a) (w 0x1efe420801a8f5b 0x6a3e0c8510035 0x217400d47c390b2 0x1f1e41e801a8f8b)))))))) (q (q (q (q (q (q (q (w 0x6a3e4c8450035 0x3c042401b90aa 0x460088084801f 0x212009c0130109) (w 0xc400f40858fee 0x9c023401f810e 0x1260138048808f 0x1d2a015c02b0345)) (q (w 0x1fd401741a3803a 0xe60138038805f 0x2123a5c7f90ef5 0x205c3be40858ff6) (w 0x1df640387808ef7 0x1e223c0c8030f09 0x1ffc3d647859036 0x1eb640787be8f13))) (q (q (w 0x1f0a3dfc81f0f81 0x20ac3e247c1904e 0x1f1640587c68f87 0x6a3e3c8130f91) (w 0x155c48e401b9046 0x1f460cd89768f93 0x17023ebc9df0669 0xdd23ecc5b9041a)) (q (w 0xa3c19a47df87f2 0x1fce14b8a928fd3 0x17da3fbc19d12fd 0x162a416c5b90fb2) (w 0x44a418c03f007a 0x2814345483580c6 0xb7c2e887f71073 0x210610385ba907b)))) (q (q (q (w 0x225a422c0930422 0x23c0244849818e 0x23e18c86a88093 0x21362e885cb1209) (w 0x22da428c5470ad1 0x172c2b448559442 0x44a42ecad310b3 0x17ec2d6491d82be)) (q (w 0x215604788548bf7 0x12d24efc54d14e5 0x160a524c03f0076 0x1f640f74a4b8b1e) (w 0x294604184490b82 0x16ea539cb170b71 0x2312566c1ed162e 0x6ec2c54b35811e))) (q (q (w 0x8f4120818e966f 0xa54149888c9673 0x2cf60f685f09677 0x2cfe524836f0969) (w 0x2d06221844d07ad 0x1fca5a1c1e10b79 0x276443947f385a6 0xa7c4524b458fda)) (q (w 0x270c3f94b478536 0x2e425349c3861a 0x2d2e2a288e89693 0x15143b34b4d8ece) (w 0x27462a289d0969f 0xdd421284230d31 0x1d9c3f54b5192be 0x1a025aac08f16a7))))) (q (q (q (q (w 0x1bc43714b57854a 0x1a7417f892a8de3 0x268434d4b598d32 0x164433f4b5b9256) (w 0x2d7e07f893696bb 0x73c10f86d504b1 0xa7c33d46d58396 0xc7418d86e096c3)) (q (w 0x24642e6893e96c7 0x1fac3524b658ad6 0x2da618c827e96cf 0x278a3f4c2530fd1) (w 0x23c18c82890362 0x2db636487f096d7 0x277a5b7c2530c7d 0x6641384b718362))) (q (q (w 0xcd25bac2db16e7 0x1fa44854b7784a6 0x182c4f64b799166 0x2df623d876696f7) (w 0x212c3704b7f8aa6 0x265c0474b8190f2 0xa345c2c67b1707 0x2e265a3867a970f)) (q (w 0x1eae2ef80550f55 0x15b448c840f127d 0xc3415089d69717 0x2e3623e86b893af) (w 0x1b525c7c0b91119 0x1c3413882dd05b6 0x11dc35842db8e52 0x266c13a46d588ea)))) (q (q (q (w 0x26a64d487f29723 0x2e4e33184910ad9 0xa7c5ba4b9584ea 0x2e66123863e972f) (w 0x24a25cdc7430fe1 0x186c2c14b9d8bfa 0x2e862248ace973f 0x2d6a5d1c92b0d35)) (q (w 0x2d6e5ac85070a12 0x9c25d2c19d0ae1 0x2e9e0ce8a2b9456 0x2d962a3861316c9) (w 0x151443b86171715 0x26c0814b8b833a 0x1bdc38a81db056a 0x4c007803c9753))) (q (q (w 0x2eb60ac83529757 0xb745d7c0bb04e5 0x11d42a986e49763 0x2ece1688a928aa7) (w 0x2e45dacb570ffd 0x29062848a40976f 0x234a5dcc54711d5 0x76a5ddc8d10bfa)) (q (w 0x233a38bc1030e2e 0xe042b84bbd8c02 0x2f065ab889a977f 0x3325e1c55303b5) (w 0x1bc613f8b110de2 0x2f1616880f70565 0x8b6111822d038d 0x73a5e3c547120d)))))) (q (q (q (q (q (w 0x72a5e4c0870116 0x12d25e5c031006a 0x157c53e4bcd874a 0x2f3e33a8b5694fb) (w 0x9fc35480c11349 0x7ba4d2c7330fd6 0x11dc35a4bd1830e 0x152c35b4bd388ea)) (q (w 0x24625eac55f0d6f 0x163c4fb4bd78ec2 0x2f6e1c186e097b3 0x2f4a5eec1db0569) (w 0x15143de4bdf832e 0x2f8e3ce86dc97c3 0x76a5f2c0bb04ed 0xa7c5d34be78b52))) (q (q (w 0x26264c4872497d3 0x9da5f5cb7503f2 0x1c3c0e34bed816a 0x2fc62c6868497df) (w 0x19822d2c5a503b5 0x2a2c4c34bf384c2 0x443e040e181c2 0x2fd600887809517)) (q (w 0x40a5fbc6f70205 0x1aa25fcc147013a 0x24cc33d4bfb8d8a 0x177434549338362) (w 0x2ffe2ee87d097fb 0x300618e831b1231 0xb8434581f90561 0x300e38a81da85c3)))) (q (q (q (w 0x104449f4c059232 0x2c3e16e8b0e980f 0xd4604c19d0395 0x1b643804c0b8062) (w 0x303e0af84ee981b 0x1362608c15f015d 0x19ca609c4d30806 0x172431b4c158aba)) (q (w 0x2d84487445988b2 0x303e60784e88b93 0xe1a60bc44707f9 0x13ba60cc367078e) (w 0xc343544c1b923a 0x307e2a286e4983b 0x1fa2610c5c511a1 0x8223f4c30d05a6))) (q (q (w 0x16444fb4c238eb6 0x309e16f8a14984b 0x9ca614c9b11349 0xa7452e4a05940a) (w 0x1f763ee87ea9857 0x1f72616c2550c81 0x17f460147dd85be 0x64c0a582291232)) (q (w 0x1ada617c9c70d4e 0x9ca5f6c19d17da 0x6042d24c318e52 0x3036606816a9867) (w 0x2fa25d3c2d3174d 0x105c1c34c3585be 0x6ac2bc4c3786d2 0x2ad435345518aa2))))) (q (q (q (q (w 0x174453a8976956b 0x17643454a7593fa 0x18241258ab48bb3 0x23541698b78956b) (w 0xa7c5d388d296f3 0x1fcc4664ba79216 0x2dde1698b769873 0x9c41598c2f0561)) (q (w 0x1ca439f899516ea 0x30be3a8874f0e9a 0x2de261dcb7905a6 0x30f63ea86c9097a) (w 0x30fe33d87f311a9 0x2de261ec319187a 0x27643648b798cf6 0x310635387ed0fe2))) (q (q (w 0xe942c581a704f9 0x234446788cb0aaa 0x1f5449786c916ee 0x17f43008c3f0f96) (w 0xc6461e8c410bf2 0xa5c46a4ba7974e 0x1d3c5bc4c3d853e 0x2de639789ef0faa)) (q (w 0xfdc61fc3f104c9 0x310e26188e49883 0x275c4694c45921e 0x2db435449d79216) (w 0x21525b6c30d16ee 0x235433d87cb132a 0x30f415689d716da 0x76c5bf810293af)))) (q (q (q (w 0x246435a87190df6 0x46411480730db2 0x1a9c0c9814b0136 0x9cc15982b1138e) (w 0x1cfc4ca8b75122e 0x19ec3e687cb13de 0x2204469830d05a6 0x30f448588531042)) (q (w 0x311e26188c896ff 0x1f54364831916ee 0xc3461d4c498cf6 0x312442b888511aa) (w 0x2e124ebc9d716fe 0x2d225bfc90b053e 0xc6435487ed0e52 0x2f546004b85853a))) (q (q (w 0x9d45c980b51796 0x1a94303819d1792 0x1c3c4ca89870d52 0x1f4c3e589e913de) (w 0x2f2e14f867b0f9a 0x30ee1c185d31749 0x9d4624c93b0da5 0x2f92625cb751762)) (q (w 0xa246254be585ba 0x6742a4854b1876 0x31364428857104a 0x11c44f489ef0ece) (w 0x147c29d4c4f9796 0x31343724c518a06 0x23bc62888f908e6 0x1fac3c78729189e))))))) (q (q (q (q (q (q (w 0x227c0ba8b350fda 0x2cd61568b851796 0x2dfc59a8b830b91 0x2cd62a687668b93) (w 0x73c0e5821f04b1 0x1c3c367871f003e 0x2d43e987cb17aa 0x9d433d80b91726)) (q (w 0x27a44f78b97033a 0x2084429832f0772 0x242c14f89c5053e 0x2dfe2fe86a6938b) (w 0x44a5c1c6690961 0x11fc62884eb02de 0x293400488170a06 0x2d407f80a2970b))) (q (q (w 0x2a44f540a388e6 0x2b9a626c16f0226 0x313e5ac8ba305fa 0x152c0e580351895) (w 0x1b3c3b3801f0a92 0x9d449f80b91726 0x2ec40ce8c3b1792 0x1f4c38789e90772)) (q (w 0x1f344f78b97130e 0x157a367c29f0cf6 0x1c944838c538a8e 0x2e434f82751256) (w 0x119444f89a1053a 0x293429d853702ea 0x11c40ce8887104e 0x144428988f90a06)))) (q (q (q (w 0x314462684ea98ab 0x3136526850308fe 0x2f8e2a28be31405 0x31461c783a51202) (w 0x241c2a385c514f9 0x11cc6288b83189e 0x29340ce8c4d11f2 0x221c4878c5511de)) (q (w 0x14444e286cf104e 0x2de22e4c2ad0b92 0x172461e8ba70632 0x15242a58c4a8b93) (w 0x271626188e08d9f 0x15c2a04b799216 0x15e5228091012a 0x25e2048c4bb11c5))) (q (q (w 0x1e3c3948c3b0d9e 0x215c412808f0fda 0xa24471819d110a 0x6745e440959796) (w 0x2e9e1c08764948b 0xc6c5e5c6090d4d 0x234045863e8637 0x2e4c36787669897)) (q (w 0x20fc0ce8c3b04ea 0x130c4f7898713d2 0x1f4c3878a450f9a 0x13a2628c29f0cf6) (w 0x31065ac86691882 0x171436e87b90c6d 0x310448385fd0a8e 0x140c238853708aa))))) (q (q (q (q (w 0x209c288851311f2 0x24ac34f4c55910e 0x14f41f881731342 0x140c23f8c4109d2) (w 0x30ec35b8a949883 0x2ec413a893f016a 0x71a62bc19d16ea 0x253c3878ba50c6a)) (q (w 0x69c48c8c570e56 0x182448085550b0a 0x20942fc843d0c02 0x18d60ce888510ae) (w 0x2ad40ba84550a7d 0x2464600889f18b3 0x209413a8c570172 0x316e0ce888510ae))) (q (q (w 0xb7407d85a50569 0x175448c8b630e2a 0x2e9418d86a70a96 0x1cf44ca855f1876) (w 0x316c3958725129e 0x145c23986350a2a 0x20942888c4111f2 0x221442b8887104e)) (q (w 0x238c1c08c5511de 0x25c415786a68b4b 0x1ef43c5879f132a 0x241c2fe854712f2) (w 0xa242ce819d0b4a 0x311404a8c5111c6 0x2dda04ac5c916f2 0x30f44eb42af985e)))) (q (q (q (w 0x1b9204ac5c9012a 0x282c54445a58a8e 0x22bc31ac7650b93 0x2d642868c4e910f) (w 0xe945f188ac93af 0x1da40224b59871e 0xc6c536892c96f3 0x1ed43f5878b0c6e)) (q (w 0x151c2e287670abe 0x2e0c62788af0bfa 0x145428b847316b2 0x22a45268c4d1156) (w 0xee45c38511097a 0x200c4328863055a 0x22d445888b31066 0x130c453492d812a))) (q (q (w 0x24b604a88b3125a 0x65c0cf814b1809 0x1cfc48b82b10566 0xb4c33d87cd13de) (w 0xc6c35389c70bfa 0x2d1c18689d30d52 0x22cc458892d114a 0x25604a88631066)) (q (w 0x24b65ae8b6b11fd 0x151c16d837f0ad9 0x23c3f6878f033a 0x2d5c44e829d0086) (w 0x24b447089d7120a 0x220444188230cea 0xb6e197890d1042 0x1a94544860111f9)))))) (q (q (q (q (q (w 0x29365b5881a925b 0x15ac2e28b6b11f9 0x24b456987ed0f1e 0x15c0ce8a4d13ae) (w 0x1b3a496c67516ba 0x30ec4bc86cf8512 0x1fd400e87290f1e 0x2936407819d0ff2)) (q (w 0x1fb4526805713ad 0x24b64968675011e 0x169a526c19d1561 0x2f04558c19d0512) (w 0x24b45268b598cea 0x23c3f6878f0e52 0x12441448274925b 0x1b3c0ce87670ada))) (q (q (w 0x1fac3c787291876 0x222442d808f0fda 0x24b416d819d1052 0x234a16dc09505b6) (w 0xa5c5b644919386 0x2e8c286869c8d9f 0x293413888d105a2 0x1fb4144878f0e52)) (q (w 0xab402b819d10aa 0x1244367880b0cea 0x243436788d68923 0xb6e04a82db0922) (w 0x11bc23889a511d9 0x169c39289ef0abe 0xc6434082a5113a 0xa240ce85470cea)))) (q (q (q (w 0x19d444189d7120a 0x140c40b44919046 0x23d2367c9d70d3a 0x2f52367c6cf1506) (w 0x9fc48c84a30192 0x1c3c4978bc91816 0xb44138872b0e4a 0x24a42fe819d0d9e)) (q (w 0x144c28c851b0636 0x2ecc36748178632 0x128c37285470d9f 0x1fb4394873504fe) (w 0x144c18c80e1102e 0x1e1c28e44a380ae 0x9fc40bc14f0f0f 0x1c3c4978bc91816))) (q (q (w 0x674367872b0e4a 0x9d45db89d68d9f 0x19d402b819d16b2 0x11cc0618bd49107) (w 0x2f52496c675176a 0x2f0425980c308de 0x30449689d711d6 0x2f24605827f1232)) (q (w 0x1cac392870f125e 0x67436785171106 0xc6c49489c70bfa 0x38425180570a22) (w 0x38633a86790632 0x1e3c3948a4d1105 0x38614480e10fda 0x1242251c78f1499))))) (q (q (q (q (w 0x316445040e181c2 0x315c05c89191802 0x20a4444885b04ea 0x12ec4724491833a) (w 0xa9434285910d9f 0x151448184bf1142 0x11c424887250abe 0x151c2a483e68923)) (q (w 0x1e2c3c9855f0826 0x24fc2e98c3b0706 0x300455a43e78ec2 0x3e45ee44139232) (w 0x2f54526831b0a96 0x253c39e89950abe 0xb745f2872b0e4a 0x7cc209871507ce))) (q (q (w 0x1414280845500ce 0x5d429d853f09e6 0x11c4248829d1142 0x146c28c851311f6) (w 0x20ac444885b0a22 0x3e60ce888b1052 0x53c0618bd51231 0x9fc18d89c708de)) (q (w 0x27bc4978995134a 0xc6405c82750e4a 0x2d5c34088a1050a 0xb76414888910b6) (w 0x107c1e4844104c9 0xa9429d853f0d0a 0x131447243e782ea 0x1e745018903074a)))) (q (q (q (w 0xa7405c82750e56 0x2e0c1c783e71142 0x67407c88f105ba 0x38628880e1121a) (w 0x4d407cc2170601 0x140c29d86990d3a 0x16a40c08c0285bb 0x8a4127855f1232)) (q (w 0xacc3538335099e 0x1cf44ca874f0562 0x145c3f9872513de 0xab416e88f70a2a) (w 0x220442986750a22 0x234c14b82d3061a 0x24642fe8ba887cf 0xc6c35381930232))) (q (q (w 0x9c41398b750566 0x1d34394873f132a 0xa5c5bb87510e9e 0x211c43a830d05a6) (w 0x146c28c8513119a 0xc6c56287ec8827 0x300405c80b5019a 0x315c13a86ef1232)) (q (w 0x261c434883b033a 0x145428b84730fe6 0x2dda248c4131872 0x179c13245a9861a) (w 0xeb427985370d32 0x233c26b84b716ba 0x3fc2a283e50182 0x2f542af80030146))))))))) (q (q (q (q (q (q (q (q (w 0x1d8446884731876 0x145428b8919149a 0x21a441d88cd1196 0x1d3c18d85a91012) (w 0x27bc4a78757132a 0x124439587250e5a 0xab416e841315b2 0xe1f386750a22)) (q (w 0xc341698297055d 0x216c444890d11ae 0x25416d80e10006 0x31c5ab888c8007) (w 0x2b6413f40a38cea 0x1fb439a80a301c3 0x21944eb88af1512 0x1692051c6751006))) (q (q (w 0x3044f588ab08e6 0x22a4340828504fe 0x1fb439a83190146 0x19d44eb88af1512) (w 0x21fa051c80310ca 0x151437e87030372 0x11c405c86e502d6 0x4640be813f049a)) (q (w 0x9cc1388337066a 0x1fc436487ed0e52 0x1fac39f82b30562 0x2294169830d0d52) (w 0x9fa157c8b10146 0x5ac37e86ed019a 0x46404d813f0172 0x2b641398337055e)))) (q (q (q (w 0x1fb439a87290cea 0x1cfc15987f10d92 0xb4c18686a90fd6 0x28e45880a3114a) (w 0x14ea157c29914b9 0x223428182db82ea 0x144428980c71156 0x12cc23785a487cf)) (q (w 0x144406083e71152 0x200c43289d7115e 0x1fb439a80e10cea 0x22bc2fe83190d4e) (w 0x19d4401886513ae 0xcdc18d8c0c81c3 0xf9e18687510fda 0x1b2436c824d0669))) (q (q (w 0x1a9c06687f10de6 0xf9c39a86f104fe 0x9cc5d880b9016a 0xb4c186883310c6) (w 0x17f41288c0287cf 0x1a9c0c083351232 0x157c3a782b10636 0x1c944f7873d132a)) (q (w 0x145c289847307ce 0xb4c56c88ab0a2a 0x38445282dd061a 0x19d44198863055a) (w 0x22d445880a30a22 0x1f92001c0950006 0x1d5c26840a38e86 0x1a1c33b40e18fb6))))) (q (q (q (q (w 0xac42d186a685bb 0x67424a827687cf 0x1fac39489b11552 0xb7c18c86a90fda) (w 0x22c2e886408827 0x1fb41f34491811a 0x8a448c43e78e82 0xacc35389c70296)) (q (w 0x1c9439e89950562 0x13fc5f5893f0fee 0xb7c554868b09fa 0x1ae438c8bc28b4b) (w 0x52c11486e300e6 0x1a9c4e38193016a 0x9cc5ba82b10566 0x1ca439e899512fe))) (q (q (w 0xb7c2d287e10fb6 0x220441088530512 0x1120c9c4130632 0x24fc21983810ed6) (w 0x104e5f689188453 0x1ca42b8849704ed 0x174434587e10f1e 0xc0c982df033a)) (q (w 0x169625e88a88327 0x7d60be81f503b5 0x1b922d4c95904e5 0x2d408184730d6e) (w 0x1c640fa827717ca 0x1b6403989190df6 0x1cf415882b30296 0x309c3f087db0e52)))) (q (q (q (w 0xc6c35389c70bfa 0x218c16f87dd0d52 0x22c418c88331002 0x3132001c0030326) (w 0x98432e45e78a3e 0x1c0e23485368ddb 0x15023b5c47309a5 0xd2434047dd88d2)) (q (w 0x186c2c248038a82 0x211e0ba80f49057 0x219600880130075 0xa02441c54d1279) (w 0x2462445c27f0456 0x24f621c892d82a2 0x25662ab85590f7d 0x18e255ac15b01a5))) (q (q (w 0x8ac11089fd0f2e 0x2afa3cbc6010ba2 0x2afe62587b70f1e 0x1e5c562c93f1279) (w 0x1a9c100837f0252 0x15a450386890d16 0x1e3c4d8899512ee 0x17443db87b50f66)) (q (w 0xdfe01b86010a8a 0x17441bf83bf0c6d 0xdfe3008abf0c02 0x1e3c3dc83bb0ad1) (w 0xdfc35287ed0fde 0xdfe30085450ba2 0x24fc38f892504a9 0x804206821f0252)))))) (q (q (q (q (q (w 0x1a243458c4b0c72 0x15a450389fd14ea 0x1e344d887b912ee 0x1fb43f587ef0f1e) (w 0xeee30085450ba2 0xefe21c84070089 0x1f8c34484090089 0x1da41df8569129e)) (q (w 0x174462586370dbe 0x1a9c3cb81510a8a 0x1a9421c837f006e 0x2b121bfc6010776) (w 0x124c34443bf806e 0x1ed43c789b10ad2 0x15142e8837f0f6e 0x4a4100822886ff))) (q (q (w 0x25dc3458c4b0c6e 0x10344f489b10f6e 0x1b2c3cc878d004a 0xeec1bf857712de) (w 0x8a62e885450c02 0x2ff21bfc54b0ecd 0x15545cf43bb85da 0x1e5e0cb89348d97)) (q (w 0x13c409d841900cd 0x15a249ac66909d6 0x19ac5814a75952a 0x2b160ac8176957f) (w 0x2c0e2a38a951499 0x2d6654789e90f69 0x2dae2a385fd0ad2 0xa5c5b6c19d1635)))) (q (q (q (w 0x5fc0ec4b7785ce 0x54c29c4b87844a 0x2ea64bd8578973f 0x263e31b898f0cf5) (w 0x6c43c5897b13f5 0xb3a4fdc54510ee 0x1cca5d9c2c90416 0x1e3c2b44bc18ece)) (q (w 0x2f2623585409787 0xf5a5eac367076d 0x2f0413f4bdd88d6 0x164c1ec4be38612) (w 0x18c03085f497d7 0x29fe0cf8a7e97db 0x9b25fec66b0d01 0x9b6005800905ee))) (q (q (w 0x6a600c55f0fb5 0xdf449b4c038ba2 0x2f844074c058706 0x16342c987850f02) (w 0x2f86006800b0012 0x162c605c591075d 0x6743c04c2f8b0a 0x6c58187809873)) (q (w 0x3400580090b1a 0x311625f87889883 0x313658d87510669 0x31460ce8c4f84a6) (w 0x1e1262ac3811749 0xa145fe4c578452 0x316625f881297fb 0x9ca62dc7e10d15))))) (q (q (q (q (w 0x5a429c48399072 0x30e661c827498bb 0x24da62fc66b0cfd 0x27aa630c5490a96) (w 0x1dec28f84eb156a 0xa143414c6389ee 0x315e62b801a98cb 0x674568cad11749)) (q (w 0x6c2e8878118cf 0x34005800917c2 0x31a61c08bfd18be 0x1f14635c4c51769) (w 0x2c0048c6905ce 0x9d2634c66b001a 0xb9c39787c5176e 0x17444bb8ad70f2a))) (q (q (w 0x1e043c2801b033a 0x31a43d685910b26 0x2c0048c5f17fa 0x71a5dbc66b001a) (w 0x2ed440582530362 0x9ec39782750172 0x71a5dac2850cd6 0x202c3878c6984a6)) (q (w 0x9c4136872b0362 0x21dc2e1869b05a2 0xa140ce8bb50f2a 0x1a043c087850036) (w 0x1f0c33585910b26 0x24005800d176e 0x189428183fa976b 0xc0415d85bb0b7e)))) (q (q (q (w 0x170c3df86990d36 0x17c0048ba5149a 0x17402d800d0016 0x31b61c0866b0cde) (w 0xb4434d85c30785 0x1cbc3da81cf04e2 0x31b43ca89e904f6 0x1e042cc819d04a6)) (q (w 0x345db87c30cd6 0x2ed440780090016 0x2ea21e1c6331016 0x207c3c5860b0362) (w 0x15140ce85e11316 0xb443c287810d36 0xf0c4118be10b1a 0x2edc3e1866b17fa))) (q (q (w 0xe04004800b001a 0x19ac6358bb5101e 0x19ac33f8bb5101e 0x26760ce899c8787) (w 0x2ea62a4854b0d61 0x6f25dac4c5101d 0x2ede2c185870c46 0x1b643c184bd0a39)) (q (w 0x5a40608ac88a3b 0xa401380f501e2 0xa6c26387ff0626 0x2c00483c30f82) (w 0x19ea3c1c80b001a 0x2b260ce8a819502 0x1f1c2fc8bd91035 0x11c43538a670f5a))))))) (q (q (q (q (q (q (w 0x27a43b3899514c6 0x151c33787cd0f96 0xc4c006800b0012 0x170c2f0881f0cf6) (w 0xb4417387c30d36 0x19ac405829b0f06 0x2c00483c30f82 0xa343e04783801a)) (q (w 0x3400580090786 0x299e23583d8903f 0xf0c3e0881f0cf5 0x2f86006800b0012) (w 0x2e45fec8470ffd 0x9c3c0819d04ea 0x2f843e689ef0052 0x2c004800d0f06))) (q (q (w 0x2f860ba83568f07 0xf0c3e0828d0f05 0x1e0e006800b0012 0x3b4635c4af0a7d) (w 0x1f1c23583d302ea 0x131c25e87ad0ffe 0xb401480270986 0x2c00483c30f82)) (q (w 0x126413a4c6d801a 0x31c633d87c098df 0x3400580090786 0x31d6189827c98e7) (w 0x31b43c183c30551 0x31b60f585ba8f07 0x31de18f8b110d4d 0x2c00487831805)))) (q (q (q (w 0x12cc3e34c79801a 0x27bc05a8c3898f7 0x3400580090f9a 0x2ff43e24c3998e6) (w 0x30e41428291052a 0xf0c3e08029004e 0xa56006800b0012 0x30e60148027108d)) (q (w 0xf0c63ec4c70f81 0x31fe006800b0012 0x31fc29d81750ffd 0x1a2427989250f8a) (w 0x31e463987cd1362 0x2c1e187c1051a 0x246263fc009001a 0x1aa430486070642))) (q (q (w 0x24fc63f85110d4a 0x1a2c09484fd05da 0x1fe43fa801d0d12 0x26543e689b118f2) (w 0x1e0c00d8c730f96 0x1f0c1e187c1051a 0x4a6004800d0016 0x17c22484db07f5)) (q (w 0x17e43564c79801a 0x31e440585b90626 0x19bc34d869904da 0x2a243df81290cd6) (w 0x207c63987cb132a 0x2428887830036 0x31ca63cc00d0016 0x31fe288881f157a))))) (q (q (q (q (w 0x15a41ae81970d71 0x1b8c35b855f0ad6 0xc8463f86071232 0x1fe43fa801d063e) (w 0x170c3e689e9052a 0x207c63987cb18f2 0x2c00487830036 0x1f2c4ca86a9001a)) (q (w 0xd76288881f18e6 0x1adc2af8bdf0ad5 0x2f7e14a87f5003a 0x170c31b84311232) (w 0x1e0c00d87f90fea 0x1f4c3dc87cd13d2 0x31cc3e589950d4a 0x340058009103e))) (q (q (w 0x4a4136866b0d36 0x9b60cb82748253 0x157c3698bd30176 0x2f7c35b85d50ba6) (w 0x6c3fc87f5003a 0x2c00482950f06 0x181c48c86df001a 0x6c3fc87f50252)) (q (w 0x27bc4f487cb0f06 0x2440f8c730f9a 0xc843e2800d0016 0x2c004831f0626) (w 0x12f43e04129801a 0x2c00483c3052b 0x3043388c7b001a 0x1f2c497812904fe)))) (q (q (q (w 0x2c004881f18e6 0xcd2094c35d001a 0xb1a090c3390242 0x26ec33d435d85ee) (w 0xf8a1e1c1b10526 0xa2c5fe435b86b6 0x1e0e0148027050a 0x37c0a384a10de1)) (q (w 0x23c4e382b30132 0x1cd44ca873d04fe 0x2aa452987e10fb6 0xc643fc87f5092a) (w 0x47436940df85be 0x1a2c0a786df0822 0x2c4415982e11552 0x1a9c04789c704fe))) (q (q (w 0x2654497873d0fc2 0x37c13987250e52 0x1fd400e82df0f06 0x1a2206fc3190ff2) (w 0x37c403481f89fa 0x1dec28f8b8481bf 0x2423884730f8e 0x30e24ddc00d0016)) (q (w 0x2d745da4a53854a 0x294c3c485451036 0x2c004800d0cea 0x26040d88784970b) (w 0x1f1c26287ad0f02 0x9f406080c7034e 0x2e143b3873304fe 0x343c18a530f12)))))) (q (q (q (q (q (w 0xc644dd800b0012 0x3406f87c3100e 0x31f2063c0090016 0x26ee006800b0012) (w 0x1eb42358c6b07a5 0x12f426180ed0f8e 0x9c006800b0012 0x2545dac02d0052)) (q (w 0x26ec3ff87c102ea 0x31c004800b001a 0x1d1a04ac80701be 0x299a063c2f10d7a) (w 0x9fa06fc02d004e 0x1762062c321018a 0x125413a45d985da 0x67433d87cd13de))) (q (q (w 0x5d45da4747851a 0xa343e788230ffe 0x299e04d81009377 0x1a223a3c7471375) (w 0x176c5d289bb881a 0x9fc0a786a8976b 0x2e43a343218642 0x19ec3e689ef04ea)) (q (w 0x24ea3a3c19d051a 0x15b449dc54b0a92 0xbc43a486db081e 0x1fe43fa801d040a) (w 0x2b225efc125065e 0x9d41388bdf1276 0x19ec3e689e913de 0x67414687f5003a)))) (q (q (q (w 0xfec223858a9277 0x186c34f85b90a06 0x2f7e006805f0bc2 0x190421983c10089) (w 0x2c0048bdf0036 0x150c40d87bf001a 0x2e9443b8a7f034e 0x8140e781c71592)) (q (w 0x494178805303fa 0x1c3c4ca827504e2 0x1f2c4f489ef0f72 0xcbc33d87cd0fa6) (w 0x343e1819d051a 0x1da43a280090016 0x1d1c3e182f71276 0xab4006800b0012))) (q (q (w 0xf0630886de80a7 0x1d1616884f30d19 0x2c00480530f01 0x162a029c095001a) (w 0x6f42c24747837a 0x2f7e2c986849277 0x13145feca530ffd 0x31ae2c88c569873)) (q (w 0x3400580090b26 0x37c1d28c5698e7 0xb40138c7307aa 0x240058c390f5a) (w 0x12fc5fe402d801a 0x14c413802d1026 0x1e0439284a6805b 0x11cc05c8b850abe))))) (q (q (q (q (w 0x2a0c529877b0f12 0x1f0c17b86750f06 0x2540298827005a 0xb6006800b0012) (w 0x19d4029c2a70d01 0x129e06d802d012b 0x1a44411859301bd 0x2c00484c50f5a)) (q (w 0x9cc39487e1001a 0x1f0c17382870172 0x24005800d094e 0x14a06fc02d1016) (w 0x1f0a253c0db005a 0x2416882e70d3a 0x1f0a348c00d0016 0x129c334867518c6))) (q (q (w 0x2c00480df09e6 0x37e62c80db001a 0x31f2253c3050591 0x34005800901be) (w 0x1aa44e3878681bf 0xc24164877c8f07 0x3640ad827f02c2 0x3400580090182)) (q (w 0xb440582870252 0xc245324813893a 0xb945d74a53850e 0xc44065827e94cb) (w 0x2414a4b85850e 0xcd214ac00d0016 0x144c43f4baf85ce 0x202c1438781035a)))) (q (q (q (w 0x24005800d005a 0x140c348833497fb 0x1f0c33a8bfd0ef6 0x9f439a8751175e) (w 0xa1c1878249035a 0xa543c0802d1016 0x926006800b0012 0x1a4439989ef1525)) (q (w 0x6a187c6750a06 0x6c440d89f318a2 0x140c348830f04fa 0x2c0048781050e) (w 0xb44058313001a 0x1efa187c2950cea 0x2433f8c411292 0x19d4094800d0016))) (q (q (w 0x9f45a787328d23 0x122434887850362 0x1e042388287061e 0x2c0048295093a) (w 0xb44058313001a 0x144c5fd8a5e852b 0x70c5d7430f89ee 0x1cd4364827104fa)) (q (w 0x1fb43f884898e52 0x1a461738313050e 0x154c4d889270c31 0x5a419b87510e9e) (w 0x204c06480ed0d6a 0xa4013801d04fe 0x246435382e7050e 0x271c57480730f5e)))))))) (q (q (q (q (q (q (q (w 0xb440583130d22 0x6c40d487f90fea 0x2406f87ff0f02 0x1d9a3bdc00d0016) (w 0x7439989ef0826 0x104e3fc87f505ce 0x2ba4209877b04f9 0x1f0c1828691138e)) (q (w 0x17402d8313052a 0x11c4016880b050e 0x3400580090f02 0x5b44b442498492) (w 0xa401380ed096e 0x90c19542958ff6 0x1cd43f68ab88827 0xa1c18980c104fe))) (q (q (w 0x294a3bdc02d1016 0x1fc440387af8d92 0x21411e86a7059e 0x5a40b68115089e) (w 0x3b44f584b7052a 0xa401385f90ef6 0x9243e3812900b6 0x1ffc004800d0016)) (q (w 0xb4405831301be 0x27944f983b080b7 0x1efc0f585c0852b 0x1df43a886e50a8e) (w 0x6c12981930672 0x2c0048781052a 0x6e214ac083001a 0xa5415447058e0a)))) (q (q (q (w 0xa1c02f808307f6 0x34016880b0626 0x208c54887be852b 0x6c44c286010c16) (w 0x2c004878104c6 0x202c189805d001a 0xeb42208785005a 0x11bc1c78295010a)) (q (w 0x5a40b6866d0cd2 0x3c44f584b3096e 0x1f1c014802701da 0x24006800b0492) (w 0x17602d80df0ffe 0x17840de82390b75 0x14fc0418264810b 0x1a0461280e3037a))) (q (q (w 0x162c042867b104e 0x15142a3881b0f7e 0x19a423784ad0ece 0x9243e3805f0cda) (w 0x1ffc004800d0016 0x1f54399805b01be 0x174060827f0e76 0xb440582870626)) (q (w 0x19fc2bf867280b7 0x203c26188270cea 0x29ba02fc129074a 0x19d433987810a86) (w 0x4a4006800b0012 0xe3c02f878518e2 0x1e743ea805b0962 0x30413f87370e76))))) (q (q (q (q (w 0x9243e3828700ba 0xc4c004800d0016 0x209a02dc02d1016 0xb4434e867b0cea) (w 0x3b40b48531066e 0x2764364827f0182 0x28843f687f10e6a 0x1ffc1438029004e)) (q (w 0xb4405831301be 0x1b8202dc05b0a22 0x10440918223028a 0x1aa435389c70406) (w 0x297c1388baf066e 0x27bc3a887ed124a 0x7439987351362 0x7617387f90fea))) (q (q (w 0xc8402ec0990de1 0x265413986a7138e 0xcdc3a8874d0e52 0x9fc06080ed02d2) (w 0xa40138313003a 0x92414387f90fea 0x1f0c17380df0ffe 0x24005800d00b6)) (q (w 0x15da004c02d1016 0x7ec19a400b8872 0x2dca006c2e304e2 0x13dc346401d85c6) (w 0xa604c8936804f 0xcd2016c4770ecd 0x5ec138405b843e 0x16e115805a80bf)))) (q (q (q (w 0x21634589b10e9d 0x37e12982e715d9 0x4a60a181450d51 0x5a627484510b71) (w 0x1b820fdc5130d51 0x118c32b4249862e 0xde42a4856c852b 0xde6123865a8553)) (q (w 0x6a256c60b0d4d 0x2dc13c465b8452 0x13ec34640b785de 0x66c0e3477b85d6) (w 0xec425c424f849e 0x1fd630d85b88973 0xba62ee82e90d15 0x1fe62aa862718d9))) (q (q (w 0x66c0cac195126d 0x6bc11685788337 0x25dc3e881948ff7 0xe0c1be8796832b) (w 0x146c18b86ac8f2f 0x1ffe00489d68fa3 0x1e12403c5550b15 0x202e2fc86011062)) (q (w 0x28aa407c4311259 0x4c408a4813851a 0x202e004880a9037 0x44a411c5f90b15) (w 0x144c3524827825e 0x4ec09882ca925b 0x25160048944926f 0x250a495c0091255)))))) (q (q (q (q (q (w 0x2403349438012 0x2526004896680cf 0x290a4a3c009128d 0x244d049678012) (w 0x268600489e6930b 0x17c24ebc009162d 0x2457345f18012 0x28ae0048b3e93cf)) (q (w 0xfa418c0091061 0x24524403f8012 0xf6004803c9487 0xea03ec00900f9) (w 0x2403c403b8012 0x29260048a7280f3 0x2cf203dc00900f5 0x245664a538012))) (q (q (w 0x2a460048baa94e7 0x2d6a51fc009147d 0x245d14a938012 0x219600488649573) (w 0x1b82004c0091269 0xa1c13e493584a2 0x4c0078788959b 0x28ca3c4c8610022)) (q (w 0x24a413e88618bf2 0x256c3b24a338632 0x158c1384ae78cf6 0x94011857095d3) (w 0x4a411189188ae3 0x14da111c6a7138e 0xbec4d04aed88d6 0x1a6a58bc69d0d32)))) (q (q (q (w 0x279c4d08b3d85f2 0x2e3259fcb170a1a 0x4ec0334b5b88f6 0x158c3b34b73884e) (w 0x2e8e1108bca971b 0x16cc10a89410be1 0x7b42df49418aba 0x2f2e5b888c09757)) (q (w 0xf625fdc5c50b59 0x3625fec3d717aa 0x309607a80f3014a 0x13ba61ccaff0379) (w 0xdac1c54c418222 0x316627b868898af 0x15aa631c5d114b5 0x4441664c6d8b96))) (q (q (w 0x256e4ad856c98e3 0xec2639c1ff0669 0x16742c14c7986de 0x31f61fc84e898f7) (w 0x18da63fc5fd1565 0x1a2a640c431087a 0x121c4aa4c8385b2 0x321605c827892ab)) (q (w 0x321e304831f0d4d 0x2dde4928b770fc1 0xa0a49ac24d1269 0x13fc3464c898522) (w 0x16ea175c2eb1917 0xa444ea4c8d8c5e 0x1a62647c31313ab 0xdb41d84c918bc2))))) (q (q (q (q (w 0x17f45958a8e9927 0x6c43cd85789657 0x1b4a3cdc3130a8a 0xa8433d4c958baa) (w 0x32660d2818e992f 0x95a64dc3170d51 0x2f541eb4c9d83fa 0xd9c1c54bd597d6)) (q (w 0x2a7e54f86a6993f 0x11c42af4ca185a2 0x32965ab80d29947 0x2bba384c7090501) (w 0x329e30b86a70456 0xeba654c6750d31 0x17444fd4cab8032 0x32b600a80bc93f7))) (q (q (w 0x1b4c657c6d50ecd 0x319e1448c669963 0x2b320c4c1890379 0xb7c3454cb38626) (w 0x2e41458272996b 0x20e616f8838996f 0x44a65cc93f101d 0x26bc2d34cbb802e)) (q (w 0xa1c13840438086 0x32f618c827c935f 0x2a4265fc2f70d39 0x15c4fa4a918022) (w 0x4c008883093eb 0x2894660c057001e 0x3c00987c4944b 0x1e12661c0570022)))) (q (q (q (w 0x15c008800f0026 0x25662aa8958998b 0x324a55ac0a91569 0x8e45e84c93888e) (w 0x30ce0fc8c3297a3 0x2cda5d5c55d1755 0xdc49e4b378ab2 0x203e046880e927b)) (q (w 0x29e2515c66d1455 0x11445284a798a9a 0x7614b801c94a3 0x2e025fdc54717f5) (w 0xa7c5644b819032 0x1e5e01187969593 0x31420cdc0230335 0x20c3154cc7852e))) (q (q (w 0x173c53f46298c52 0x21762cf885c8c57 0x2a4253fc5c516d5 0x2dae1208a9180ae) (w 0xf541eb841d0715 0x4c00787c287ab 0x2282664c0570022 0xe845c14ccb897e)) (q (w 0x333e1528350999b 0x17c2668c1390609 0x15c335866703d6 0x33562a2856899a7) (w 0x219602b800f10c9 0x230a66bc0a90225 0x6744514cd98ba2 0x228c4fd88be99b7))))))) (q (q (q (q (q (q (w 0x30043444cdd9186 0x33861438a7099bf 0xf42671c41907f9 0xe4c4b74ce58b26) (w 0xd9c2364ce78702 0x11c674cbeb07ae 0x11ac5ef8537054a 0x28ea675c0570b26)) (q (w 0x151c42c4a3b854a 0x33b6305879a90b3 0x320c677c6c51839 0x19c4a0807a99e3) (w 0xfe41f8810b0222 0xf6c4b64cf380ae 0x1d9c3f586ae99eb 0x25ba67cc31919ef))) (q (q (w 0xe3c53c496f8702 0xd061a0868499f7 0x14cc0b989d70cb9 0x81c1314cfd80ae) (w 0x1a243628a2099ff 0x340613285368d8b 0x13aa681c4550c6d 0x15c0234d058a0a)) (q (w 0x2ba5eacbd5008f 0x41c6824d0782c2 0x279c4c2869e9a0b 0x196432b826108d2) (w 0x52c5334d0980ae 0x1b4a26bc4d709a2 0x5d429f4a678e26 0x19ac08582cc9a17)))) (q (q (q (w 0x343e1d68b829a1b 0x19a66bc15b19ad 0x341602b83f11a0a 0xfd600c83f503e1) (w 0x3446223836d07f5 0x19bc33681631821 0x344e11d81ee9823 0x34562dc85bd0aba)) (q (w 0x4400780130ef9 0x8f40f7477d80ae 0x2bba68bc5bf0b72 0x6f268cc6ad10d6) (w 0x1b7c4f84d1b8482 0x5340fe8331024a 0x71c13882750876 0x15ec13e82810ff6))) (q (q (w 0x24bc13d872f15de 0x15b43c5879512f6 0xa240d88545033a 0x2c660b28b1893e3) (w 0x2fd602b801317e9 0x347602b892b0b75 0x1e021e8c59107a1 0x9fa68fc5570ab2)) (q (w 0x992511ca2312ae 0x348629d853f083e 0x2a2a691c31311a5 0x452545c0570026) (w 0x151c6364d25825e 0x4401f858898db 0x15c548800f0026 0x25dc10282709a4f))))) (q (q (q (q (w 0x11dc43d4d29833e 0x57440d4d2b88ea 0x251240dc2cd058e 0x15c495494580ae) (w 0x250e02b89429257 0x25a2033c05700cd 0x15c4a4496980ae 0x251e02b89469293)) (q (w 0x26124b3c05712cd 0x15c4d0498580ae 0x275e02b89d69343 0x279a2f8c0570be1) (w 0x15c00949e780ae 0x3e02b800e8027 0x2922008c0570021 0x15c5294a4980ae))) (q (q (w 0x29ce02b8a7294a7 0x2a4a51fc057147d 0x15c55c4a9380ae 0x2602b80089573) (w 0x2c5a3ffc0570ffd 0x15c59f4b1780ae 0x2dce02b8b72967f 0x248a02bc0571281)) (q (w 0x18745fa49418cda 0x34b62dc85bf047a 0x34b42ad855d0f01 0x187430f800e9a5b) (w 0x19ec4cb8ab29a5f 0x34ce0f182c69a63 0x34d614781a918e9 0x2962639c20518e5)))) (q (q (q (w 0x17da52cc6a7138e 0x16ec4a282170836 0x1b8269bc66d12e6 0xbe40334d3987ba) (w 0xbcc0334d3b85f6 0x19a434c4d3d85ea 0x7a60f480109a7f 0x26da6a0c4f30a81)) (q (w 0x23aa6a1c7f30a8a 0x1b0c4ef4d458b8a 0x19d433946c38c16 0x49c20880289a8f) (w 0x2494006827300be 0x1b2413e827f14be 0x1fc439487351362 0xa1c35387ed0fd6))) (q (q (w 0x2b1429b402985ce 0xbe458a4ac58a82 0x12142438784962b 0x17043ec8bd09a93) (w 0x2b41664d4b8cda 0x19c434d820d1036 0x301a056c2f90cd2 0x297c0ff82230246)) (q (w 0x1fb45d78337124a 0x48e17387510fc2 0xc4c2ba854f0051 0x42c1f880668053) (w 0xf020ffc4eb09d2 0x17840f843c18c26 0xb2411882690126 0x8440338131126e)))))) (q (q (q (q (q (w 0x140c08a481b884e 0xb2c163815304d6 0xd4c09b8067041a 0x3ba40dc4271036) (w 0x148c68240ef82ea 0x301e22083ae926f 0x34162ac85570075 0x4c00780110f8d)) (q (w 0x195c10882629a9b 0x188c4324d4f8cbe 0x18944324d518c42 0x34142c54d538c4e) (w 0x59412180109aab 0x8d432e4d5788a2 0x356e4c2869e9ab3 0x9926aec2650a81))) (q (q (w 0x162a6afc5410a4a 0x2dac2c34d618756 0x131c26188929ac7 0x34146b0803a9acb) (w 0x35a61d5803e9acf 0x35ae3e689e91499 0x35b652685c516b1 0x21925afc0fb16bd)) (q (w 0x272c4934d6f81a2 0x187c43249cb8536 0x108c2a04d718c3a 0x121463e4d73883a) (w 0x35d613582ce98fb 0x264657789910cf5 0x35de0ce82970395 0x35e603180650605)))) (q (q (q (w 0x35ee48184f711e5 0x17146bec54714e9 0x56c05480d89aff 0x360611f832a81b3) (w 0x360e0b0815b059d 0x1e126c2c87b04f9 0x202c30085fd12b2 0x361e1e585369017)) (q (w 0x3626476876511d5 0x362e48686351211 0x14da6c6c52109d1 0x148400c838b083a) (w 0x1aa450585689b1f 0x242c2a38ac89b23 0x23826c9c9051162 0x24126cac8ff0726))) (q (q (w 0x19ca6cbc8ff0d86 0x27c445a4d998ab2 0x366e42d88891206 0x19ea6cec1b10d85) (w 0x282c42e495b92b6 0x241c480890f095a 0x241c42c890e9b3f 0x21740ce88ae9b43)) (q (w 0x36965698da38ada 0x23c44848a7b1205 0x1e3c3c68da511ca 0x1e3c6d24a7b8fda) (w 0x369c3f686a89b4f 0x36ae23888ba9b53 0x15e26d6c47111d9 0x4cc05e4daf8a9a))))) (q (q (q (q (w 0x2422099c0f101e6 0x27a46d247658eca 0x36ce42685689b63 0x1d966d987651219) (w 0x230a096c12d0225 0x19c40c74db38452 0x27d4089823b09de 0x13b26dac0150022)) (q (w 0x36d46dbc16502ba 0x36e600c83889b6b 0x15b44dfc9bf0f15 0xc1c5698dbb8a22) (w 0x13b42dc8b370322 0x5400881130486 0x29546db80631b6a 0xf1c00c83770716))) (q (q (w 0x16ea6dacd8f1b72 0x13a26dcc2430476 0xe2c52a80631836 0x6400a8db50cda) (w 0x22a464b88ca9837 0x23f453f88ce9b6b 0x23526dec8ad11fe 0x242c459890714fe)) (q (w 0x2d143544dbf897a 0xc1c5d58d9f0a22 0x370e15c84ee9b83 0x3716333866d0d42) (w 0x23bc6e3c4bf113d 0x32666e28c989b93 0x79c4fa82691b82 0x24326e0c1650022)))) (q (q (q (w 0x371642689090b8a 0x1aa43f6878f0ec9 0x372e288876595a6 0x2cdc6e085931932) (w 0x355c00889f503ce 0x2eac1e3853702ca 0x29541c48065083a 0x6418383770716)) (q (w 0x306e60d82691b1e 0x8fc64cc1e7031d 0x5d46124d5784d2 0x370614889d29b1f) (w 0xe226d4cda91b35 0x19726e6c3c706ce 0x10741c64dcf883a 0x5c41a4dd18796))) (q (q (w 0x237a6e9c389071a 0x12f44784dd58986 0x3766114890a9baf 0x24326edc84d0d15) (w 0x1ea6eec9090e36 0x19726efc485090e 0x378611a82431ba2 0x253c6d587e31905)) (q (w 0x35526f1c56914ea 0x36426aac4b50152 0x364618383770a86 0x162a053c0a70259) (w 0x8fc1218dcd1b22 0x165c1bb8d8b109a 0x16443b2412d8a22 0xddc6f0812d0ecb)))))))))) (w 0x374c2748511060e 0x295460d8ddf09de 0x12d80fe 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1966139),(3,14942159955973048942596),(4,9039904515644164767898),(5,13208364209366475989071),(6,11807303351597632258093),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,169329153122345),(15,145140366901257),(19,208915598630972),(20,309516143313948227437850574852),(21,1400997),(22,27985199123),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,2693476858883266084889),(34,1513254010252525640),(35,1245321),(36,1638537),(41,136905573793944),(42,15089778950057228369924),(43,4807512969243795248667651682418851),(44,1071986469458731210),(45,11806208974138999431207),(46,3456766605433942619774235474369691877487280134),(47,1387141674337361955),(51,13691617436),(57,14942214005766452543494),(58,1612349146651181097),(59,128658297348243),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,176480005750844),(71,25636356155),(72,136352864600151),(73,131953275027628),(74,139104932593816),(81,3121467),(83,102265185853589),(85,1099006967375159443),(86,9335047916675610927277),(91,11363757330147246841881),(94,10470203538),(95,10470228117),(98,170428060655641),(99,2515206977083842388215272709423108),(102,10256777031044749778962),(105,86871620378770),(106,117657945956498),(107,117658348617879),(108,14362566807),(111,4612194985665668587561),(112,14056842373115293614154),(119,869295893421146260),(124,1067458677488173212),(144,11806208975238511067165),(145,1039907414329938371623511965700),(148,25635856415),(150,41875469095317678222794283817662628015),(153,828746454143221896),(180,584378731273521082861757259978),(181,1297054836638056472),(187,864779649745649816),(196,12013912231),(201,16106610729),(202,484580037162635844347011856612615077806084),(205,188186834760201105790816354310),(208,1351842),(209,106663500726277),(210,1409189),(220,10847144907794660253730),(222,11678310562),(223,15436406946),(224,15436464295),(244,1058459173606678686),(250,1342130966160039973),(253,210012828524606),(255,71032583247640519694049452),(260,12027664488512367419458),(273,118488823913956090365214726),(276,8389533799),(278,10920972421984172711972),(292,12961514582984054673821333534338498564),(295,10920765256401179451430),(298,11215908654132681343016),(299,11216124826914795126824),(300,11216124835161333678124),(305,105564995961004),(306,1080978823360118984),(307,131954281685166),(310,169328549060628),(317,3547433),(330,1085498367919587535),(340,195717969240100),(343,169329153245209),(365,122060556214425),(366,16645005437),(368,14020939695025891532845),(372,208915598417965),(373,208915598417949),(391,562999987039379518),(397,210014304690223),(400,210027525111839),(403,12886466746),(404,131957302050973),(416,1121523863517651121),(429,12175256455500821782597),(430,9334921800491271078058),(434,129660910084843282132140099),(444,8892402629997261094961),(447,27985068067),(451,112163609419970),(452,13423386818),(453,13691822274),(454,13691846853),(460,1085496718316355754),(471,963883583378350274),(472,1035941177416278210),(473,1035945575462789314),(474,1035945575865450695),(475,1035945575865442498),(477,25502392365),(479,1927017100693637863179502787624964),(480,14352066847730554765318),(481,544996034964373545),(488,9187518994583979081924),(490,1044945627757691016),(499,15495755973103440068667),(506,7637866384454172639403),(521,131404525985950),(537,25636249679),(556,13577312605488443662409),(557,1085495069048692899),(566,14832672962),(580,1072183318075632544275333840937),(584,202318529044497),(593,231454781825065),(595,623979815249778179757571276954),(598,210013902397502),(604,569519521387309359252769357974),(619,7018411948854286449054533474811925),(654,299610204816043113297922359302),(680,1612349146650714147),(681,28253708355),(687,27716763730),(696,23891640325),(722,14362288168),(723,169328549068825),(724,207261968826388),(728,1630363545428901930),(731,71032767638504118662086810),(740,196270409736286),(748,208915598811181),(755,1139531116677963962),(759,138554573168874),(760,71939757254703061325463722),(765,109411956125732189210689610),(788,131957436268774),(789,23891632173),(794,62129588387908),(813,8855310942778535420007),(818,28991832146),(840,210564865859625),(853,1720435537103822907),(856,14351864145614343290884),(857,846779546229620799),(858,14499438098204019703812),(859,1769969080590188548),(860,14647012050793696116740),(861,14794586003383372529668),(862,14794631044877875544068),(863,11031558322930829582402),(864,4612194985665668808784),(865,58830785069094),(866,563009333358198849),(867,195719982514217),(868,3547457),(869,1085496718383702214),(871,138551887888471),(872,3252489),(873,14315015698961427202052),(874,1751945887061426180),(875,14610163604140780027908),(876,14794640053176776130566),(877,14942204997467551956996),(878,28454961234),(879,14351918195407746891782),(880,1582216129875072045039775274549252),(881,14610172612439680614406),(882,28253634642),(883,28723396690),(884,15089787958356128956422),(885,3514715),(886,8892402629995650359469),(888,421968579764885573702909603804893692428294),(890,3186971),(891,3219739),(897,132506051117261),(898,14647174186978827886626),(900,2066220004733328998408),(902,3449129),(903,3481897),(904,544992184458739750),(905,3186987),(906,3219755),(907,17614096474918247351157474233877225490),(909,1603343596932317252),(912,3285297),(915,2531625),(916,3449141),(919,3547445),(920,2924855),(922,3449143),(924,1414166021283471386),(925,3547447),(926,3383611),(927,3416379),(929,3547451),(930,208922041884797),(931,8781690634857772073122),(933,106663500726289),(938,70730351788226115544768659),(939,3383643),(940,3416411),(942,3514697),(943,3187019),(944,3219787),(945,3318091),(946,5111783786803968368765074045173822),(947,27985199186),(949,1558297154291458074),(952,3416405),(953,3449173),(955,3514709),(956,195728975347780),(957,1711436583984963613),(958,927843789497942074),(960,106663500726312),(961,945813394018091088325082480646),(962,1035934577795940454),(963,235235811468354868127023104006),(964,927837191354384408),(966,3449191),(967,3449189),(968,210564866211932),(971,2545817330752501710854),(973,60480052273193),(974,3481959),(975,3383659),(976,3416427),(978,3481963),(981,2515296122368746694291070814126084),(982,900826588974825544),(983,238048629973024),(988,3481969),(989,170430141284377),(990,441392899683713065),(991,1053948976305422442),(992,1116999371088609400),(993,1135013769598091388),(994,873803891698974784),(995,963876983758012502),(996,1085495069049020611),(999,563016481458847800),(1000,1720435536634060831),(1003,11474167581912007639088),(1004,1071985919098699949),(1006,132505916776608),(1007,71032730817084561135534275),(1011,3137905),(1012,1441214007528087593),(1017,169329153237033),(1018,8892393622248183578826),(1019,1387177408666730537),(1020,1062978720179380399),(1021,886454532439454422123831173156),(1023,139104597401793),(1025,9187577547976674386109),(1027,1071985919434211494),(1029,873787397950546031),(1031,14462675240287337824262),(1033,8120664100),(1035,235235811468354868126553341958),(1037,76473302842717866900816059),(1039,208915598770253),(1041,1040455772025438319),(1043,851282594758877330),(1045,8892389116999288766630),(1046,76171182144862937689981130),(1047,1603450798711701540),(1048,8781690634857503539346),(1050,923340188796805266),(1052,563009331009093652),(1054,563012079788163113),(1056,8781713157805590323373),(1058,8855509141299683270830),(1059,869295893421129864),(1060,981868287690989591),(1062,131957099831405),(1064,195720318378052),(1066,210019607330910),(1068,195721459228740),(1070,1603407919570575428),(1072,1040455772024987687),(1074,113261375897751),(1077,3137895),(1079,28186624094),(1081,3080313),(1083,195720318345257),(1085,255039224581416696507137130500),(1087,51681409040422),(1089,1612350796187099174),(1091,1053904441520455720),(1093,170428060786710),(1160,1071986469458452675),(1161,66527030820920),(1162,3121509),(1163,1387175210046152740),(1164,14462598659850004201478),(1165,1582191371073917402547305542893572),(1166,1004404981955256466),(1167,68312389428000567644946627),(1168,9039890998249018392771),(1169,1040453574143393993),(1170,208915598770241),(1171,208915598811201),(1172,25636487227),(1173,139104127639708),(1174,210014103625815),(1175,3383607),(1176,3088695),(1177,544992183921868841),(1178,18776927656597554358921924727409786884),(1179,8670956118424228823199),(1180,1062978719374139562),(1181,8781695141208057561250),(1182,14462675234789779685392),(1183,14499483139698522718212),(1184,1040456323392266441),(1185,8781708649255677542556),(1186,1139541013624758459),(1187,139103053766828),(1188,130305752391836),(1189,1396172513494892585),(1190,122060489285830),(1191,3481957),(1192,59380205314116),(1193,7121289991998116454554),(1194,999920078253678739),(1195,2941239),(1196,127008827916394),(1197,544989435545452580),(1198,8191345281054270775475),(1199,139104597156043),(1200,1103486374928408746),(1201,8744747603266966757530),(1202,8338730055519884828711),(1203,1139544862318354625),(1204,131404995747998),(1205,563010433742094401),(1206,1630371791967707210),(1207,495455339551465542),(1208,1630365194897940522),(1209,1071985917487964323),(1210,59380809293897),(1211,195720318345252),(1212,195719647010852),(1213,3383655),(1214,3800470670433308672020),(1215,1387177408666730532),(1216,9187518998432269516950),(1217,118211459940511),(1218,139101912703165),(1219,20669988869),(1220,1391646373744959530),(1221,195719982514212),(1222,207264854605860),(1223,4464621033075992297528),(1224,544996034964029478),(1225,563009333358198846),(1226,3383679),(1227,3137913),(1228,544997684231520312),(1229,2924853),(1230,463908148772937748),(1231,66524211871764),(1232,139104396091548),(1233,132506050961568),(1234,1873615656579481656),(1235,4058747620859629420617),(1236,170978420678697),(1237,8080529691030267969683),(1238,118211594150038),(1239,169329153245220),(1240,3416445),(1241,208915598811228),(1242,1058466323385409690),(1243,20737441874),(1244,1711436584052072507),(1245,1711436585125912645),(1246,1724940787072729136),(1247,23958634558),(1248,25300811838),(1249,51681409065001),(1250,131954818097264),(1251,25636233278),(1252,134705074331798),(1253,68727597834305),(1254,230905831366748),(1255,27649843256),(1256,60480052412457),(1257,25703686200),(1258,66527835988030),(1259,132507057873052),(1260,3449209),(1261,16712007891),(1262,226506308091940),(1263,196819762864166),(1264,1040453574143320214),(1265,210560637927462),(1266,136905574195401),(1267,16980353196),(1268,3416421),(1269,14698602646),(1270,66527836225592),(1271,3416373),(1272,37480500743609351833518086),(1273,136905574195431),(1274,113262516822174),(1275,8781695141208057897161),(1276,13171227492750291402760),(1277,68727060881449),(1278,196820165517350),(1279,196819494158374),(1280,196819964190790),(1281,196820165517382),(1282,209460992081940),(1283,23891599365),(1284,563000534983180324),(1285,3137893),(1286,210013633888335),(1287,23892639749),(1288,71939794188723605458084010),(1289,1414199006632304666),(1290,208915598811196),(1291,13208364209366475923529),(1292,8707854108522142318788),(1293,23958765630),(1294,1603418372716699653),(1295,2941285),(1296,25636356161),(1297,34156102471254296716836886),(1298,71939646596776409353797790),(1299,230905831325788),(1300,1607847196291219518),(1301,1022435323785953426),(1302,1071984270165958695),(1303,25636487233),(1304,128651249950725),(1305,115463853794978558131003448),(1306,8892375605650315206863),(1307,118211393167510),(1308,1085497268139327663),(1309,1121502420356219016),(1310,869298093987979415),(1311,1139544861982810305),(1312,1139544860841746589),(1313,968389381626019986),(1314,162731479343121),(1315,8892375605649106927791),(1316,8892402629447102578844),(1317,8892402627248079315142),(1318,195720653922345),(1319,8781695141208057569443),(1320,8670987650768714547362),(1321,71939757254703061325463715),(1322,1663173),(1323,470968576149796767899684002923542193684484),(1324,7748157799204035661956604951134214),(1325,563009333626634308),(1326,169328817668121),(1327,208915598639169),(1328,208915598762076),(1329,195720318304329),(1330,169329153212445),(1331,11031495253841127014404),(1332,60477300736038),(1333,208915598762044),(1334,23891632205),(1335,1612345298024710185),(1336,1396151622572638230),(1337,72846562340430663319314588),(1338,59380205240388),(1339,196271215042620),(1340,196819762864198),(1341,948338241053349184282267762756),(1342,59380205240356),(1343,508965586328887337),(1344,544994935116857380),(1345,139104597270716),(1346,62129319854121),(1347,8080624266071344644251),(1348,210014305083486),(1349,9150512897751291936888),(1350,169337474711588),(1351,13577312605488510672937),(1352,113261375971486),(1353,1139544861915701441),(1354,23958667346),(1355,53881573285924),(1356,563016480049299512),(1357,563016481123303480),(1358,25569378398),(1359,563010432735363132),(1360,905331286368460871),(1361,209460992081961),(1362,563000534983180329),(1363,25233924161),(1364,208915598639163),(1365,1603350194404778052),(1366,71335294326897291684176051),(1367,1711436585461702748),(1368,20669866009),(1369,210014103412795),(1370,10403119255),(1371,1040453574143393987),(1372,1139544861915447452),(1373,9003029036947251413138),(1374,25300942942),(1375,1139540461050355891),(1376,837767947586076827),(1377,1657393389933281360),(1378,990906280116977816),(1379,68725651283990),(1380,66527702040617),(1381,1603343596327903268),(1382,170428664889382),(1383,128656686538949),(1384,3984802997685031608356),(1385,15705358435),(1386,70730351792736862132076698),(1387,486445388631834665),(1388,16712106041),(1389,16980582632),(1390,1396151622572638246),(1391,1396151622572515366),(1392,8633941019887496151101),(1393,13577366650333441122384),(1394,112712828297402),(1395,544997684500004920),(1396,1387168615258095672),(1397,172627352576026),(1398,132506051117257),(1399,196819964190758),(1400,1085498367650898096),(1401,67103463531815398217605270),(1402,1099002568590942386),(1403,8670825501939333480611),(1404,210013902397534),(1405,210564866211900),(1406,169878304899094),(1407,855787295844130979),(1408,1269909),(1409,62129588289577),(1410,8670825501939333480623),(1411,1541621601013594069809542570573828),(1412,869299194305052829),(1413,1085498367650930864),(1414,1711436585461702716),(1415,1387159816480686109),(1416,170431751847983),(1417,1067481766225600674),(1418,9335110951675620638893),(1419,1139544862318362811),(1420,1004406083547447455),(1421,231451224637476),(1422,71637525772793750729613466),(1423,227056735314014),(1424,71939757236704607144108230),(1425,1062978720179642575),(1426,13577312605488510902349),(1427,1139547610761666747),(1428,1139544862318485692),(1429,4169450608246349348905),(1430,120960239280281),(1431,8781690634858913194150),(1432,1139544860841746619),(1433,1135019818925662364),(1434,229255355883602),(1435,1071983718196175011),(1436,8818561578617231671459),(1437,10201538617),(1438,1139544861982548141),(1439,139104597450939),(1440,1044957722989633672),(1441,8781713157803979694253),(1442,3137657),(1443,12885893177),(1444,169328549109785),(1445,126458199302230),(1446,1878127502812692562),(1447,27985240146),(1448,76473561119662243826942147),(1449,25703497810),(1450,53882378666043),(1451,136905573802137),(1452,13171484235866900537385),(1453,14647124667723489001476),(1454,136905574113481),(1455,15121510078609214046209153087049875460),(1456,25233924137),(1457,1582216135013560243774555336785924),(1458,484580535704268847215951552448650541056004),(1459,27918188638),(1460,170428262187030),(1461,131405465313438),(1462,231451224637481),(1463,13577312605486631624745),(1464,196819762864169),(1465,130306960498860),(1466,1387141124581597225),(1467,68726725025833),(1468,1747441190875791432),(1469,544994385696899128),(1470,229254751805507),(1471,210014305083454),(1472,569483248557709473859642834972),(1473,134705074331846),(1474,170430141308959),(1475,1342104577746755623),(1476,25234505849),(1477,484580535623139208801529338193598631428100),(1478,229255489929253),(1479,10200875029),(1480,196266583949332),(1481,195718640074773),(1482,1603450797705068580),(1483,1387175209643384873),(1484,1657421977235603536),(1485,3137851),(1486,210014305083451),(1487,999920077515251867),(1488,128657827389637),(1489,210014304608303),(1490,195720318058537),(1491,195720653922377),(1492,1751954682080706564),(1493,1062978718233223331),(1494,8228117156068765073567),(1495,11806479192865823457328),(1496,169328750559261),(1497,855786745484386458),(1498,1711563579859771433),(1499,8892375605650315067554),(1500,128657222557782),(1501,1080992566315180096),(1502,1035933474995691584),(1503,195720318099492),(1504,20871659602),(1505,231454446207044),(1506,1414234197245542459),(1507,136355146301539),(1508,132505916743840),(1509,13208922701350337724457),(1510,1040449725517078678),(1511,139104932602009),(1512,102266125508775),(1513,1769960285570908164),(1514,5050916748534385492662448767443096),(1515,12212095882857438904326),(1516,8892402627248079429833),(1517,1582198798714522049715926686810116),(1518,1085495067035615368),(1519,136905372541112),(1520,869298094524989593),(1521,3615931169354604281878),(1522,169328750395421),(1523,90069069184355891866329122),(1524,8120664105),(1525,9187564030580252770440),(1526,138554371817629),(1527,15679984690623282462756),(1528,136905372786872),(1529,8892393620597372362925),(1530,927837191354335272),(1531,14499546182396724600850),(1532,1270064574820999191),(1533,1630365194897940554),(1534,70126184003807081819349128),(1535,1603350193733214249),(1536,25569280082),(1537,8855310942778535420013),(1538,170849024859902946555495235588),(1539,963885232645791938),(1540,1333096278779019272),(1541,75264229494198190269325506),(1542,193132549993065123368197554182),(1543,990912328639266975),(1544,1022439721631121555),(1545,12765570287405265166362),(1546,1099007515788984483),(1547,1053954476615459010),(1548,128106796474565),(1549,71335220530913797725479075),(1550,210013029670971),(1551,28253675602),(1552,1053947873505157184),(1553,14462634706242028232770),(1554,7896035213850658939016),(1555,208915598811195),(1556,1715989669621514296),(1557,169328817545241),(1558,7464679435843839488376080238477352),(1559,616566079173800140566827647142),(1560,231451224637460),(1561,1342132618984276011),(1562,68727597391913),(1563,13624737989),(1564,855787295844188327),(1565,195720653676585),(1566,136352327213097),(1567,72544220132995625156960456),(1568,8117553796212875288723),(1569,138551887888505),(1570,873787398353469527),(1571,109964048670784),(1572,1541626551262151142886546465669124),(1573,202317723713553),(1574,2398355985748246003748),(1575,34154552760099022431395876),(1576,4169256928723025199145),(1577,27716837458),(1578,195720318099497),(1579,15235383493),(1580,208915598770267),(1581,230905831325756),(1582,122060556337185),(1583,16712007859),(1584,245135098992517561557031370756),(1585,563012082405703748),(1586,136905574121529),(1587,59378191794217),(1588,89464679908407982143356964),(1589,616566683710384323187499483261),(1590,195721459228708),(1591,1387159817151774756),(1592,8080520683831013228691),(1593,11806407135271785529389),(1594,170428664840230),(1595,210027525111855),(1596,1035952722691031239),(1597,74962256325246109491986630),(1598,1058467972988494019),(1599,1720437187243679803),(1600,1657386792527847503),(1601,1711436585125814331),(1602,1387141674337337369),(1603,25636511791),(1604,11437526296993122795542),(1605,208915598376989),(1606,594282554151345461889311555754),(1607,8121073729),(1608,1139544862318485724),(1609,126457461932231),(1610,117269973957713831009583108),(1611,206716306726953),(1612,68311208692247067823997091),(1613,210013029670943),(1614,11216124833512066236456),(1615,13691838661),(1616,851249056432488510),(1617,27716763735),(1618,9187577533129911623826),(1619,210030746722351),(1620,139104932954332),(1621,963883583378350243),(1622,10940022933),(1623,15386336511607164682244),(1624,8458007463941660540614106341752836),(1625,20804280358),(1626,208915598770235),(1627,20670021657),(1628,15786225513309700026372409321471393796),(1629,878304192523108507),(1630,170428262187046),(1631,1139544860908855483),(1632,8781690634858308944030),(1633,927847088032825408),(1634,1035941175671111782),(1635,508942496182009897),(1636,1135020367473262716),(1637,138548666662999),(1638,1103503968926556361),(1639,9187347847901661626521),(1640,1135012671898615957),(1641,9039976582034362949807),(1642,195720318345284),(1643,102265051635863),(1644,1080966173539803194),(1645,12482723877),(1646,1080990366889386042),(1647,563009333626634322),(1648,170428664864790),(1649,1053963822665654466),(1650,9187564030580252786884),(1651,495455339551580233),(1652,75264524646610817674453128),(1653,1121528813266215105),(1654,58830784831529),(1655,209463273857083),(1656,563009333357977659),(1657,4807512974080088863470573134889115),(1658,1630414673927848043),(1659,495449841389420606),(1660,495449841389420603),(1661,196825936912487),(1662,72846562340429014454632609),(1663,105564995961003),(1664,8855437075457966178504),(1665,1657439569421647980),(1666,127008827957394),(1667,63475652987732343903125651),(1668,9335137999664952705217),(1669,122059750908057),(1670,9039890987802718191773),(1671,1103508917198708943),(1672,119860459299015),(1673,860289794953273506),(1674,71939794188730202729169068),(1675,71335294344902343740719266),(1676,495452590168326182),(1677,16040386722),(1678,9335124487216131555484),(1679,127008827916328),(1680,1080985970185666720),(1681,131954281152575),(1682,981888633220063378),(1683,8781695141206715383966),(1684,1603450799047245869),(1685,31132902365895150459289604),(1686,72846488553441172395278376),(1687,1085498917607686291),(1688,544996032413917240),(1689,7010609527555859259555),(1690,170428664717347),(1691,594283158614169680468738654371),(1692,145655974592827369775372087065332959723524),(1693,139101912670395),(1694,112163139592379),(1695,139104060408019),(1696,13959954525),(1697,463915845958459433),(1698,1053959968133062742),(1699,1139547610090717362),(1700,1035948324979753062),(1701,8781708641010212880551),(1702,963883581633183830),(1703,8892402627796627095726),(1704,1085498917339250839),(1705,1076489519061254295),(1706,71939609631221871602352283),(1707,8338788611661627687075),(1708,8892402629995650343087),(1709,1139540462862434497),(1710,8855428060561995792544),(1711,72543777415644754155733152),(1712,8781690634858913095846),(1713,72241878051680066983215262),(1714,13423018105),(1715,71939609631197679930499218),(1716,1040449724778561682),(1717,207265526013993),(1718,508967238213574697),(1719,968387181260513431),(1720,1085498917607686295),(1721,13758931104),(1722,855786744947359891),(1723,1333101226581344264),(1724,138552223965370),(1725,1135033564565127261),(1726,59380809220164),(1727,62129588289604),(1728,105565935427742),(1729,842270998262964375),(1730,51509674117993261889267637631391498244),(1731,1049460773733605573),(1732,13135162773048992120900),(1733,9298240005711365652548),(1734,990912328639307978),(1735,7896075759441444806792),(1737,1117024664687607916),(1738,8855473093253559672903),(1739,8855491124144743628838),(1740,1099005316765728931),(1741,1135033558256615482),(1742,58830785069097),(1743,76171477274750962639601726),(1744,13135216823942444417092),(1745,13135135749246232051780),(1746,1603410125640409156),(1747,1896144101419491396),(1748,76170960747827729982275642),(1749,117660227100730),(1750,131955757547603),(1751,1612349146919657510),(1752,1878129702910009412),(1753,1080966173539754042),(1754,1693471120521371734),(1755,990912328102305951),(1756,1062978719843868847),(1757,1004356597537292324),(1758,8855491124150112403524),(1759,9150666053126252585028),(1760,25703686209),(1761,66499000698575874633998523),(1762,138554573144173),(1763,136349643374679),(1764,136353804386424),(1765,76171182126845790198988862),(1766,15637995717),(1767,8892402629995449065648),(1768,15638077637),(1769,900828239852978331),(1770,128656283213930),(1771,138552827412601),(1772,1117024657372807271),(1773,1711499815500619836),(1774,107603696185707707914534980),(1775,120410684645538),(1777,64684394101187414426419265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2194786,get4 s2194786 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2194786 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b940978cbb0715 0x36fc6c44cbb8d3e 0xddc6e68d55137e 0x241c38d890a9aab) (w 0x1fb43c78d89097a 0x355428f8ad30d52 0x374418383770cba 0x144411a823f0486)) (q (w 0x306c6ef84ef09d2 0x209c350471b94aa 0x1c6c2c886750156 0x13bc096807f1ba6) (w 0x2ae52a8c1b1bbe 0x2ac34f833f0a81 0xe2a055cdd1025a 0x4b6009800f106a))) (q (q (w 0x1c6e242848700f9 0x2ac52a8db70659 0x276433d8da08157 0x20d64df86a90fda) (w 0x12f44dfc4c311b1 0x14442c58da89aab 0x36461b58dcd06ee 0x3686146828711a9)) (q (w 0xae403d869f1b21 0x377c27784e90222 0x306c1838243047e 0x364605582ad14aa) (w 0x3532441c1b11105 0x1c6c3e08dbf897a 0x2554274848508fe 0x18d400d4de194aa)))) (q (q (q (w 0xa4c5fa4de58f7e 0x14840078a8b106a 0xc1c1bb8de10a22 0x36a26f0ca551b6e) (w 0xe2424284e90a22 0xc1c1bb85930b1a 0x36446f082ad14aa 0x1f0a6d4cc1b0156)) (q (w 0x1214635c38918d6 0x379e52a895509d2 0x6a6f4c5210025 0x1d941c44deb801e) (w 0x379c6f4851106ee 0x306c1838de11b52 0x36440558a551b6e 0x1a7c3348dc28ecb))) (q (q (w 0x295405587650d32 0x231457388c28157 0x182c48147659182 0x23226d4c9091b23) (w 0x1f26e1c8cb0982 0x1aba567cacf06d2 0x12b44674de18c16 0x21ac53c4de791a2)) (q (w 0x23bc48084ad0726 0x23121c9c90711c6 0x64c45a4ded8566 0x335c2764def918e) (w 0x23140c988b29be3 0x37d63168cc09be7 0x228a6fbc5211b7d 0x37ca5e5c8bf1796))))) (q (q (q (q (w 0x2dc445a4df990e6 0x32d26fdc9091206 0x12b445f82df07ce 0x31062438c4087cf) (w 0x13a2224c00f0892 0x1f1a567c955159e 0x34526fec7c1097a 0x345a6ffc2431686)) (q (w 0x13bc1c5866d00ca 0x4b652a812d0026 0x114462b80651a29 0x4b438d84e914a2) (w 0x345652a8db71bfe 0x37664878dd91201 0x2aa2d4c5a90cf5 0x13aa68acc1b1a2a))) (q (q (w 0x38060ae8079090e 0x13b433682c30b7d 0x244403d4e0389d2 0xb0c2774e058486) (w 0x381e2dc85bd0cda 0x38262c985910c5d 0x1f4704851f1bf9 0x381c22880130712)) (q (w 0x36dc6208e031c0a 0x34540558c1b14aa 0x22c434888d28157 0x26c434585d11837) (w 0x5740894d158fd6 0x1a246ee4e038262 0x13c2702c9e91362 0x11b424280171c06)))) (q (q (q (w 0x243a701ca550156 0x296a703c8f1097a 0xd0c3404a5b95a6 0x371452d43438a7e) (w 0x383625e88ea9c17 0xc1c32e8dc51325 0x8d4121851109e6 0x20d40e28dba9327)) (q (w 0x163c48188b50d86 0x264c4848d8b0a8e 0x240a0e2c511060e 0x382c4868ddd1452) (w 0x7142c9859115a6 0x37a428884f3060e 0x37441bb8e0302ca 0x2ac211838d08da))) (q (q (w 0x264e34a8aba8d87 0x1b0e05585030d85 0x28a64878c631215 0xcb255dcdc51c09) (w 0x90c6ac4d8b8106 0x243c49988b49ab3 0x2bc03c4dbb9206 0x6452880129c0b)) (q (w 0x594211846d18ae 0x2ac70184db1bfe 0x114400946c38d86 0x131c25e889494a3) (w 0x362e0408d8a9bff 0x19a701c47111e1 0x5844324e0b8a0a 0x16fc1fb862e9c1f)))))) (q (q (q (q (q (w 0x38466dc81e50b76 0x1f32709c46d0155 0x15747024db19b62 0x9a40d04e058cde) (w 0x36c66d888729c2b 0x385e47e8933115d 0x19cc13582691485 0x14840e280129c33)) (q (w 0x287c5b841c582ca 0x38760f285be9c37 0x18e44868a611209 0x253c4f487e30f6a) (w 0x12f46da4e1f8ad2 0x241c2a38a289b6b 0xb0433b86729453 0xddc0e2848509e2))) (q (q (w 0xe346e8836b06d2 0x1b0c70980ab0846 0x29420e2c0ab0a06 0x244416184f102ca) (w 0xda424285bf1b72 0x384c0e282c186d6 0x171c46941c58d86 0x8ec11a82188587)) (q (w 0x42c6e584f08cef 0x2446183894700ce 0x296c55d87991bf5 0x114a528cdc515a6) (w 0x2cf45284a5b8a42 0x2446242891109e6 0x1644488867514a1 0x13cc1bb838d0b26)))) (q (q (q (w 0xda40e280ab0846 0x2ae3618e130582 0x71647f860b1209 0x71430085fd11f9) (w 0x1a345308ae0838b 0xa4c1848dba8583 0x231c48788b511ae 0x244600781128d87)) (q (w 0x367a528c25f0cb9 0x2342570c8c50632 0x367a59ec8c1061a 0x36ee46288d5061a) (w 0x30dc1c3842309d1 0x1cfc16f8aea9b97 0x388652a84e89c27 0x21644604e2388da))) (q (q (w 0x3896305892890b3 0x389e46389031212 0x231a42cc31910b1 0x21643544e298632) (w 0x1f2c4f489951c4e 0x2cec33d4e278f9a 0x22ba570cae11c4e 0x2162715c85d0526)) (q (w 0x19ec71487cd13d2 0x282c4284859906a 0x241c48785cb011e 0x36443524a0b918a) (w 0x1f2c4f4899510ba 0x20d433d8b3d0f9a 0x5d45e44835968e 0x1fb43c78e2a967b))))) (q (q (q (q (w 0x30940ba88550d86 0x2b8642c8ae1050a 0x243c4808e1b10b9 0x163c57089071166) (w 0x148c28f8389079a 0x2b861bb8e230a22 0x3722053c15f014d 0x32ec0ba8d919bfe)) (q (w 0x13bc0af851f0a82 0x38841c483cb14aa 0x44a570cae108da 0x21ca65dc4ed173e) (w 0x172c53a4dc99c4e 0x14446e48907121e 0x1a6456980631976 0xe246e88a550b1e))) (q (q (w 0x11bc243846d0716 0x2b861bb8ae10cd2 0x30dc2cd861b00b1 0x13a405384ee80b3) (w 0x37264358ab2814f 0x361a70dcb4713d9 0x384c6d54e278a46 0x21543f687eb0dca)) (q (w 0x3dc66b8543096a 0x13a427785b90a22 0x1b0c1c58a5500c6 0x2b8402c858f078e) (w 0x1b0e0d88990878f 0x33145458cc30542 0x187c697861d17ea 0x1642c783c70bf2)))) (q (q (q (w 0x295460743c795c2 0x1e6c66143c7878e 0x11b41e34e13998a 0x157452881ee878f) (w 0x295403285b90b7a 0x7a42dd4e2b8716 0xc644994e2d8aba 0xf2c71583c69c5f)) (q (w 0x4b2715cae100b2 0x38ac30f861d0022 0xb7c15a412d95c2 0x38c60b78bc89c57) (w 0xf1c0968c0f186e 0x389c0f4412d88da 0x16e42df8d170c3a 0xe2c1c48a5500ca))) (q (q (w 0x2b84096866d08da 0xf1e18988b6825b 0x2b84096846d1921 0x16e4697891c9c4f) (w 0x18c27484ef181e 0x389c333838b14aa 0x3242713c46d15c2 0x4b42368e270cd2)) (q (w 0x8a4469412d95c2 0x389e46788d715c3 0x216414280f11675 0x29c66b85111416) (w 0x295403184e909de 0x16741e683770716 0x362242cc46d025a 0x1fb43c78a0b097a))))))) (q (q (q (q (q (q (w 0x377c59b85f90d4a 0x144429185211bea 0x11fc33685971976 0x29546e68063090e) (w 0x2164236838b1ba2 0x345a42cc12d06ee 0x1942df8c0f03d2 0x2c8c236838b14aa)) (q (w 0x2aac00d4a0b8aaa 0x3c6648cc50022 0x3314008865a9557 0x22fa32dc00f1992) (w 0x23c4614b3b811e 0x2af44ca8b3b0c02 0x282c42c4abd8f96 0x16e411e85be9417))) (q (q (w 0xa140788dfe9677 0x29c66b8abd0cf6 0xe2c52a806309de 0x16546ec83cd0a22) (w 0x11b4711851f1416 0x114427643cd825a 0x32ea2cac11303d2 0x16fc68b85950a46)) (q (w 0x295403180650b72 0x121c236838b1ba2 0xf3642c83cd0cda 0xa344ca808f0ec9) (w 0xddc6fc8df30f96 0x11b40968e210a22 0x296052803a825b 0x5468b86670d31)))) (q (q (q (w 0x18c03284ef0226 0xf34236838b14aa 0x2e7c275412d825a 0x303c61b83cb0a46) (w 0x20c2096c46d025a 0x34fa2caccc1166e 0x4b61e6812d08da 0xf363388b391bbd)) (q (w 0x76a42cc2e7116d 0x76e15a82b3044e 0x2b02505c3f71b19 0x83c181412f825e) (w 0x330c60e877c8607 0x2ef65de88d2957b 0x38ba65dc1e9031d 0x96c10c4d898526))) (q (q (w 0x5a61fb81689b1b 0x13b26ecca891185 0x233a5cfc523173e 0xea6fcc8bf061a) (w 0xc46040a98152 0x388e00188c29bff 0x13aa717c4bd1195 0x2302719c17319ae)) (q (w 0x18e26ecc08f1bb2 0x148429b45c78b8e 0x38de32a83549c6b 0x36264608d89115d) (w 0x38e660e8bbd0d49 0x38ee23f851f09d1 0x2b7a42cc2df10b1 0x18045594adf8362))))) (q (q (q (q (w 0x33be67789b89c7b 0x19c42778c0f1581 0x22b43f988ce9583 0x37c66f884b29c7f) (w 0x1804494828913c5 0x243445a8e290362 0x33724f1c8c71206 0x164c66ec9e30006)) (q (w 0x390609683890b22 0x1e6a721c78f10a1 0x22d446b8e458c02 0x196a723c903121a) (w 0x392603d807d00f2 0x22fa725c5fd1181 0x20dc43388a313e2 0x19d423686989c9b))) (q (q (w 0x18ba096c12d1c82 0x1f4720c5b91676 0xc4c1c94e4f9756 0xf346fa439391aa) (w 0x326400843cd8b2a 0x394625e88e89933 0x394e087852309d9 0x367a72acbab1bf9)) (q (w 0x23aa6cfc8d50626 0x23a445488cb19da 0x396665386e09caf 0x396e6cf84bd1cad) (w 0x326459c82330cb9 0x29dc42e4e5d8022 0x397e0c3858a94ef 0x1fc087862d059e)))) (q (q (q (w 0x2342730c5590102 0x7b41674e638b96 0x399e18988ce9ccb 0x37d2734c5fd1219) (w 0x39ae03d807d00f2 0x39ac7308e350799 0x395424386710cda 0x121c23f812d0156)) (q (w 0x163c6e68a551ba2 0xe2c0328389034a 0x11fc6fe43cd8b2e 0x38d472e4e55890e) (w 0x22d271ac6710cda 0x394c71a4e5d833a 0x69452a8dd11caa 0x4b41e6838b00ca))) (q (q (w 0x182c58d886e879b 0xe22437c19d187a 0x138c6c34e358b22 0x296c32d81e7059e) (w 0x19c409680ab1ca6 0x18a46e68a551ba2 0x38d41c485931c92 0x19a434c8487079a)) (q (w 0x1e044fd89f09b0f 0xbc3a58d490036 0x29542c98d871756 0x121c1e68e350712) (w 0xf3609682ad06ee 0x424fdc1e3031d 0x156464c8d498376 0x3736263889a9b0f)))))) (q (q (q (q (q (w 0x14846c3c2691b0d 0x6942888de51cab 0x1946208c0f09d2 0x4b41bb838b14aa) (w 0x11442c54de5879a 0x17f44de4e61889a 0xa7c4ad49bd9512 0x1efc3c08547033a)) (q (w 0x22ba4adc3770f82 0x3952736c90717d2 0x256c1c38065034a 0x372c61b8c0f1882) (w 0xf340968de50b1e 0x256e14f89ec870f 0x1f0400d87811016 0x372c52a8c409b97))) (q (q (w 0x13a420b838a9bcb 0x14446f24e55879a 0x1626f2c12d1caa 0x43c16740598b1e) (w 0x9a40f680111cdf 0x2c8c3fc80591bca 0x16609680ab070e 0x19a1c3c31311a1)) (q (w 0x13a427584170216 0x1efc1468b7a9647 0x2e8462087c10f0a 0xf340968acf0a22) (w 0x29dc4874b7b80b2 0x29dc7364de5920e 0x7143524e6d9b36 0x79c29080109ce3)))) (q (q (q (w 0x182c4b54e73858e 0x241c48788d51202 0x368c72e856c9ceb 0x2e243e689e915a6) (w 0xbe41798e751cef 0x2c8c1ed81e3058e 0xf34055837709d2 0x1640968b7b04d2)) (q (w 0xddc1688e6c9ceb 0x39dc6f24e6d855a 0x2ac7368e729bcb 0x303c02c8b7b04d2) (w 0x4b41e68e751742 0x22b430588ae96f7 0x2b4c70d856d033a 0x386e5c487cd13d2))) (q (q (w 0x241c459886f1201 0xddc16882f71c36 0x39d402c869f0a22 0x1972437cb7b025a) (w 0x6744c64b7b84c6 0x1f043c287811712 0x386e0b180ae931b 0x16fa732c2691cc9)) (q (w 0x256a736c4ef057e 0x16e469687c10bf2 0x372a696cc41181e 0x390427282c904d6) (w 0x1ec6464dcb8a22 0x27b215dc26b0576 0x1e1400d828d0c02 0x386c2244c8d8f82))))) (q (q (q (q (w 0x7ac0338139191a 0x144415d82cf03ca 0x39b42728e6502d2 0x11260b98bc88577) (w 0x9ac0f2898d00ce 0x105c27282c90596 0x2ac28883771a5a 0x395443783cd025a)) (q (w 0x37da4c6c0590b36 0x7ac08887c11486 0x19bc16382c91632 0xf3409680ab131a) (w 0x2bda4c6ce5510de 0x2ac4c68af784d2 0x39b24c6c86f025a 0x13942db4d2d94aa))) (q (q (w 0x2fa43c045b78cde 0x34b42db8c410f82 0x13947324be985a2 0xf345f44d2d9756) (w 0x4b44378e551a5a 0x372a4c6c98d0156 0x2ac0968e551a5a 0xf340b48059131a)) (q (w 0x31046464be990de 0x34b42888be90b6e 0x2ac096886f1caa 0xaea5f4c059131a) (w 0x2aaa15dce6d082e 0x19ec3e689e90d32 0x1f0403d807d051a 0x199c2db8c41181e)))) (q (q (q (w 0x34b44c68be90576 0x4b405583771caa 0x1664378059079a 0xaee02c85930711) (w 0xb242c8826b1c91 0x31aa1c4c4e5186e 0x1641c484179882 0xaec055812d15ee)) (q (w 0x16de33a86a08713 0x7945088e09186d 0x13a40ff807b00fa 0x2bdc2db838912aa) (w 0x1641e6812d0156 0x39b42aa8e488713 0x34b41e68a551882 0xaec1c480ab025a))) (q (q (w 0xe2672a80591952 0x1efc3c28d9d0f01 0x39ca437c58d1882 0x1444437898d84d2) (w 0x105a437cba1181e 0x303c437898d1742 0x9a469944179742 0x16dc20b8acf1646)) (q (w 0x1641e6812d0156 0x12fc44d44178712 0x376c6ee45b791d6 0x1fb43f5878f1362) (w 0x21be56981c50d4a 0x38d428883770576 0x16420b838905a2 0xe262e289bc8577)))))))) (q (q (q (q (q (q (q (w 0x388402c8ca90575 0x2cec0094059879a 0x5a62428c0f02d2 0x19a15dc28d13d9) (w 0xf360ef823d1b9e 0x379220bca2111a1 0x97410c82d11a7a 0xe1403381a103be)) (q (w 0xddc29080130b36 0xdac0b4810b0032 0xda424284ef181e 0x114432e498d80b2) (w 0x6247304aab8886 0x4c5558207058e 0x9741e682188313 0x39820c4c36b0312))) (q (q (w 0x6400983cd837a 0x2c8e119858a959f 0x2b3c5d0c6230cba 0xd9c0c48067083a) (w 0x62600c81a106d6 0x2b3e4c6858f0719 0x19420e8a510609 0x14840098623159e)) (q (w 0x303c08580ab0312 0x1641b4848509de 0x98c5554189931a 0x235220ecba10026) (w 0x77c6c6498d8626 0x105c5448d2294a3 0x14a46fb4acf8d52 0xbcc52845298026)))) (q (q (q (w 0x265456785291743 0x14a628888730f96 0x23541798a511bd1 0x22cc4858a890d22) (w 0x1444294890f120e 0x242c2e488508a53 0x68429445c9920e 0x385416345298032)) (q (w 0x14a6294806697d3 0xe142e48e3b1aa9 0xddc0c48dc50a52 0x13bc0858c0f0a22) (w 0xda41b58169090a 0xb4410c418980b2 0x172617387bc8a53 0x62403382f90d3d))) (q (q (w 0xda424284ef0216 0x182c7334c3780b2 0x1f2c4ca89ed0d52 0x1a7c0c44c6b8cf6) (w 0xa346358dd4991b 0xbdc288851f0726 0x5a461b8385191a 0x1641b4818906d6)) (q (w 0x1a7c17b841c8727 0xdac60783670726 0xda424281891ba2 0x62602c8c3700ca) (w 0xe4e11c823d0b15 0x30dc1c281890b39 0x97c009418980b2 0xe3220ec52106a6))))) (q (q (q (q (w 0x13bc00b891d00c6 0x1640c4848506d2 0x163c41a8dba986f 0x14441bb841d186e) (w 0x24740958c0f104e 0x5a424284ef002e 0x1640c4836906d6 0x14846ae48358156)) (q (w 0x30dc1e58540986f 0x24740958063106a 0x12142778189002e 0x1a7a1e5c05906d2) (w 0xf2c2778c0f104e 0xda424280170312 0x172c460418980b2 0x12140c484e88797))) (q (q (w 0x24220c4c05906d2 0x182c20b48278a8e 0x37442a044178d4a 0x395c651878a906b) (w 0xab45698d9b1b46 0x17e453d86a4991b 0x3234569825f0cba 0x14441bb88350a66)) (q (w 0x2cec2c6851f0b26 0x4c0c4836906d6 0x20d602c85230a42 0x224a53dc4c51129) (w 0x357625d8d33897e 0xda42428dd309dd 0x62441a85230b26 0x20d60c48ca900b2)))) (q (q (q (w 0x363615e8e150431 0x19a6ddc25f06a5 0x372e69e8a5194a2 0x21bc1c282d114a1) (w 0x23aa437c3770b32 0x2c7c6d64a519aba 0x151c4288a750f16 0xddc6b9817514a2)) (q (w 0x6844378591071a 0x21be6e285110032 0x35ce1638231069d 0x373e4288ba5115d) (w 0x348a591c2371645 0x1e3c6e74dd38452 0x37966e287ed1bbb 0x21bc1bb8511159e))) (q (q (w 0x147c277810b106a 0x4c1b581690312 0x12141b48c0f0a42 0x12fc44e483580b2) (w 0x37743f0486f91da 0x16641c28dca9bbb 0x4a1c2c0190342 0x18b26e5c5210a46)) (q (w 0x4ac2a04de988a2 0x2b4c5e1491d923a 0x374448e84ee9787 0x1641b48485002e) (w 0x62465484e9106a 0x16602c848506d2 0x2cec6e5418988da 0x6241b5805909b6)))))) (q (q (q (q (q (w 0xb2c69e8c8c906b 0x147c26e80ab06ee 0x1974311823d106a 0x14bc282806704ba) (w 0x16421181891b96 0x1a34168841c923b 0x1a943f589b10582 0x147c29185111c0e)) (q (w 0x97432e85f9123a 0x372c41a84f30156 0x19c298852f0312 0x62602c84230a0a) (w 0x12f4475863511d9 0xddc28f81891452 0x20d4288805909e6 0x23220c4c0590a06))) (q (q (w 0x22e445388dd15be 0x10762c9838c8583 0x14be0c480590846 0x2b4c7388abb0fd5) (w 0x372c1c68b3b0b22 0x13cc1bb846d06d6 0x16426d85110846 0x28fa0c4c52f0312)) (q (w 0x140c0c4436b8cea 0x34f4165418980b2 0x23fc0d88d9689b7 0x16441c6452f9162) (w 0x98469e82188a63 0xfc01d84b68c6b 0x24762318a5a906b 0xaaa514c4bd120d)))) (q (q (q (w 0xd3e1a9834f02ea 0xd4a646ca5f11a1 0x28a44754d978a6a 0x19c426f8bb29453) (w 0x38563468e069bef 0x23a447581b11b5d 0x36c46cd4e1b9152 0x2ad41568d0b1b3e)) (q (w 0xddc25b848509e2 0x19c70e8dd11832 0x29541c581890a0a 0x367e02c842318ae) (w 0x396a6d8c2e711a9 0x14140338e1d06ee 0x108c6cf8c5714aa 0x342c6c84e2180b2))) (q (q (w 0x6246e88e211c83 0x54c29f4d9f9b3e 0x37446cf8e218226 0x141452a84f1002e) (w 0x108c1c584850312 0x91c70f4d9f80b2 0x1e642bc81a7048a 0x2b4c55d81c51b7a)) (q (w 0x77c1c286291b8a 0x387431484530026 0x13c4282810f00ce 0x62427980ab06ee) (w 0x374462b8a551832 0x367c20e838b090a 0x3882055c0590846 0x29540c484f10a0a))))) (q (q (q (q (w 0xe2c24280171ba2 0x2ae05580590846 0x221448089f11165 0x140c055438590ae) (w 0x390c3f040ab80b2 0x38745148dc50d12 0x12c4703850500ce 0xe341c5858f090a)) (q (w 0x13cc1bb8a5518ae 0x108c60c80ab0312 0x374429f457980b2 0x4c400b811302a6) (w 0x4b4242836909e2 0x140c0c480590af2 0x43c278411380b2 0x14c2096c4850026))) (q (q (w 0x2ac08980590846 0xfc1d3812c80b3 0x13c408881e303be 0xa4c499411388fe) (w 0x6263c287c10f02 0x24221b4c2130609 0x21f4427881d0246 0x20640918902874f)) (q (w 0xe9c25688791096 0x6c402143a79bce 0x26541d340438512 0x2d1c5c487cb13b2) (w 0xfce1f98012874f 0x96636f871d04b1 0x16e2298c3231b75 0x12e22bcc3f70c3a)))) (q (q (q (w 0x334a25cc01310ca 0x1e166dc871d8c3e 0x2c12499c5011c15 0x3c5454a299b72) (w 0x1f0613587c09517 0x2aee1838b450d4d 0xb22490c92100f9 0x27ea004c66b0012)) (q (w 0x14ea4fdc2f315fe 0x2ecc0044b059266 0x74416340098cd6 0x25545d989329833) (w 0xfb40334c578222 0x121427584e90216 0x36ee3c886a69b3f 0xfdc2dd82410c5d))) (q (q (w 0x36f65d581ed031e 0x31c26f3c3210de1 0x43c0084c7184d6 0x381e13482cf048a) (w 0x2d1c63583871c2d 0x382e17c894698d7 0xb1a70bc10b0609 0x1a9a106c2f3041a)) (q (w 0x18047334e1f838a 0x388635486a51a46 0x13b433885b50599 0x7b46fe4e4383fe) (w 0x19c4242847f059a 0x6226fecc4109de 0xb34638830704d2 0x37f42da83f909b6))))))) (q (q (q (q (q (q (w 0xc641f341899a7a 0x36267128d8887cf 0x2f2c6c483e711f9 0x27644d8879d132a) (w 0x21cc3e687d30f96 0x362614988a287cf 0xac26fec0db0199 0x141466b4e2585be)) (q (w 0x12cc64984e909e2 0x15da72ac47f129a 0x12f44764e5b8a9e 0x39ce3d287ee9cc3) (w 0x2b56040852315a9 0x33840a3809d10f5 0x130c45c41478e72 0x10e435f81d890f7))) (q (q (w 0x8040bd896d0b5e 0x29845358359081a 0x1a8c2e589df14f2 0x37ec6d18ca718da) (w 0x31ac18c83871cce 0x26c44f483a715a6 0x1f4c3ce87cd0f42 0x5ee5c487cb132a)) (q (w 0x29842798cf509d1 0x5ee264817a8403 0x8063d089b10401 0xd645c383e30b61) (w 0x15b42e687150ec2 0x19c460c4359927a 0x172c10082d10b5e 0x27b455d851114d6)))) (q (q (q (w 0x26c41468ad30c16 0xe9e43987cd0f42 0x22b4206c19d18d9 0xf9c3e689e9074e) (w 0x11ac68543a790e6 0x16c630a8b8a87cf 0x1a9c21c81510f0d 0x1f4c3ce89ed0aee)) (q (w 0x1afe33d87cb132a 0x1bb44b6c9330a6d 0x1afa55dc46b0a3e 0x132424e8abb0bf2) (w 0x1c3c3ce87fb1c1a 0x67433d85c30fa6 0x23f4457829f1592 0x2b4c1d3887d109e))) (q (q (w 0x1b0a0bdc17b0b36 0x240c45a8da9053e 0x6741ac417b82f6 0x10e452283191592) (w 0x29e4256862b0456 0x1e84387879d132a 0x1f343e987cb13d2 0xa7c33d89ed1322)) (q (w 0x2f4c3b343598c16 0x246405d826d074f 0x12b40a8822b077e 0x27bc4ca862b14da) (w 0x19ec3e687cb13d2 0x27b453c843913be 0x20cc400860b051a 0x1f4c43943bf90c6))))) (q (q (q (q (w 0x13241ac83bf0f3a 0x21e43c3435995a6 0x140c57643bf9096 0x5da361c5110d7f) (w 0x27b2095c1530256 0x140c34f4a798d86 0x4a419b82d1170f 0x2e2c25e83be9717)) (q (w 0x1f2c4ca84c90d46 0x184c33d87d50d92 0xb9413c43bf8c22 0x1aa418b8b650176) (w 0x21e453c8611077e 0x27bc4f488191096 0x19ec3e589950f9a 0x22b414f819d119e))) (q (q (w 0x78c4908cc4877f 0x43c088894703be 0x2434f8921858e 0xc1c18c88bf05ee) (w 0x26544f686a70a22 0x19ac14f867b0f96 0x1a7c1a5853c94f3 0x1444281846b0cba)) (q (w 0x24841644b658bf2 0xc6445f82f70d3e 0x29e45b286a9060e 0x26541df89670cd6) (w 0x173c33d80590f96 0x22b4564829f0b86 0x5ec569859b06b2 0x1a9c1d3893c86b3)))) (q (q (q (w 0x1f2c4ca87cd13da 0x1f4c3ce85510aee 0x1c3c3fd829f0cf6 0xa7c33d87d30f3a) (w 0xb9419b43a7833a 0x1ea436f86db0252 0xefe63985df0f4e 0x1b7c3d38d290bbd)) (q (w 0xc5c1df47a7853e 0x27bc1d386150f4e 0x1f5436487cb132a 0x1f4c3ce870f0ff6) (w 0x27a42b68ac9081e 0x67414f867b0f9a 0xefe05d8274874f 0xa7c2ef87a90db6))) (q (q (w 0x1e9e17b869e8bbf 0x7cc5cb89471182 0x103c1d388d10bbe 0x1f344f489ef0ada) (w 0x67414f85c30cf6 0x207447e88af1592 0x1a1c1ac887d109e 0x5ee569863302f6)) (q (w 0x205a0f9c43506b5 0x6c42bd8283094a 0xe0c2ed856886b3 0x6ac104857a881f) (w 0xbac12441ab800a 0xddc3bc80aa8493 0x12961778c8a8157 0x15dc01a84390a39)))))) (q (q (q (q (q (w 0x329c351815115de 0x1f2c4ca87d30f3a 0x6ac657451d8a8a 0x129449f86d30eb6) (w 0x281c3e9879d1362 0x1f344f4840f17fe 0xd42bd41ab8a8a 0x26ec66a4037806e)) (q (w 0x15ee4d889e90bb6 0xfc42efc5010851 0x79403347798bc6 0x19c0b98b048f53) (w 0x205c2f286ec902f 0x13241ac481788d6 0x1e7401b87cb125e 0x271c14985450fa6))) (q (q (w 0x1e7465384c90a3a 0xd663e589950fa6 0x22c04381b10399 0x21a4685885e839b) (w 0x11ac0e682a10546 0x248626388a08547 0x6be0d7861715dd 0x1f4c38782a306b1)) (q (w 0x1e22151c59b0a22 0x14fc30e861f02de 0xd6623588171a16 0x1f7a151c2a316c1) (w 0x51419c47df8ab6 0x271c391891904ae 0xba428e86db127e 0x1f342bd89b105d6)))) (q (q (q (w 0x1e7465387d50d92 0x19ec3e589950fa6 0x17e428e86a6828b 0x1de40a288a5102e) (w 0x1f2c4f489950156 0x18cc264867b0f9a 0x20cc40085450a22 0x2d1a055c46b10c6)) (q (w 0x2ac263888d1a16 0xa8c45a851108d6 0x1e1a055c17b0b36 0x1f2c49789950642) (w 0x399c35389c71622 0x13241978e51093a 0x24bc4ca884b10f2 0x1643bc41458f96))) (q (q (w 0x1d1429e42a38bc6 0x3314183816f06a6 0x192c30e861f0d4e 0x11ac15188170bf2) (w 0x1f2c4ca87cd1362 0x233c15081448a3b 0x71a0a2c5110a3a 0x8b435382210456)) (q (w 0x240c0a28b608457 0x5ec2cd80ab115a 0x51612b81208157 0x166c28886bf0155) (w 0x26c42bd82488157 0x283435483a7045b 0x281c3e589950b3e 0x151401b87cd13d2))))) (q (q (q (q (w 0x18cc3e9879d035e 0x2ffc1d3451d8cf6 0x281c2cf86330a3a 0x1e7401b87cd13d2) (w 0xe9e2a2867b0fa6 0xb24163810b0f51 0xee424e81aa8a3b 0x15143e9879d006e)) (q (w 0x38bc3e58995141a 0x27b42fc881711ae 0xe9c33d846b0546 0x5ec2cd80ab039a) (w 0x73633d87d30e1e 0x23c21d3c4bd10e1 0x265450684bd0356 0x1e742a280370f96))) (q (q (w 0x147c1d3867b0fa6 0x166c05583b9039a 0x2d8c35441ab8526 0x8b435441cd941a) (w 0x185c4d8899505d2 0x27b43e687cb0c2a 0x20041978b470cf6 0xd62116c8631066)) (q (w 0x16941acc4c70a3e 0x11ac151822d114a 0x5ec2cd81ab116a 0x83c13141ab8156) (w 0x19742dd8231045b 0x2bbc0d88bf4874f 0xe9c2fc861f1a5e 0x199c5c487d30f3a)))) (q (q (q (w 0xa8c2918521130a 0x11ac35f869f1922 0x10a21d3c5e10a06 0x17841f884670a0e) (w 0x10be21785768e8b 0x6aa3bcc00f17e9 0x6ae0bd859b074e 0x26541d3ce670d51)) (q (w 0x1e1e1978c970f96 0x1e1c46783591ca1 0xd6423382a286b3 0x166c05581ab115a) (w 0x22c19c40ab82f6 0x7c0e7417b8112 0x62608581888357 0x1a343f0873515bd))) (q (q (w 0xaca1acc8c505b2 0x2ffc49f89190296 0xba2233c9e90e7e 0x2b7a174cbff122a) (w 0x1a9c30b84670e66 0x221442b8825138e 0x2c82233c2d9061a 0x118630e84610742)) (q (w 0x15da3c3ccd70965 0x48a1cbc615072e 0x26344d787a98e52 0x23544428857104a) (w 0x48c18a8248927b 0x245470a42498fc2 0x24f24ddc4fd081e 0x6744878db1187a))))))))) (q (q (q (q (q (q (q (q (w 0x2a2c0b7853e927b 0x205c30e8a798c3e 0x22cc23582a3127a 0x9ac62b4b658a22) (w 0x2bdc1f88d3c9717 0x28341244b979756 0x20944dd8b1b0fda 0x243c2a2888510ae)) (q (w 0x2ac49e88b29377 0x2aec2308a78927b 0x1f02230c46b0a3e 0x34b428e825f1b96) (w 0x17e4183865d102e 0xa8c69e86a50d52 0x15145a947c188d6 0xc644624a799202))) (q (q (w 0x11c453c86a90f82 0x2d9449e846111de 0x294a230c59b0156 0x3a3e0c55d04d2) (w 0x26d4167852b03d6 0x14ae088826b18ae 0x29841be84ff0329 0x26c4016885d081e)) (q (w 0x15145b8879913d2 0x240445989070b96 0x243c4128857110a 0x103e0558461032b) (w 0x27bc230c49704e9 0xe140d88acd0e66 0x67446a8901131a 0xab434388b3187a)))) (q (q (q (w 0x23121c2c0ab081e 0x22cc46a83851386 0x2ac2cd840f0d86 0xe144c28b86870b) (w 0x166c20780590e8a 0x103c35f859a870b 0x241c4598d9d0a22 0xe160558901070a)) (q (w 0x24cc58281351c85 0x1afe288840f8216 0xba46d88c3d1375 0x6240ce890f11aa) (w 0x1afc499840f0a3e 0x275c2f189011166 0x65405583850bca 0x265423341898156))) (q (q (w 0x320c1ac87db09fa 0x1444462881711aa 0xba608b88b3121e 0x33c446a89330891) (w 0x275c2f182e9118a 0x170c480859b0bca 0x62448783850c86 0x62605581950156)) (q (w 0x6560c486c30b35 0x1a943f6878f10ed 0x1784483860b032a 0x22cc1c285c30312) (w 0x13c2055c0ab1202 0x341c00741898216 0x14f20cac26b18ae 0x42c4998e43026a))))) (q (q (q (q (w 0x12ca174c5e513ae 0x16ea1acc835019e 0x37520f0c1e10cce 0x24541dd43858b96) (w 0x11a4151440f8c56 0x112669e851c8547 0x19ca233cd3b0d3d 0x1d9a03bc07704d6)) (q (w 0x1afe4f489ef172a 0x1b0e69e832306a5 0x1d164eb861f1685 0x205e2f083f11ab5) (w 0x39b459d82ff1221 0x205c34f84ef181e 0x19a433385e10af2 0x190c229481792ce))) (q (q (w 0x13a454384ec88a7 0x97c30f8cfc90bb 0xfa422984289223 0x24f61ed84ec88a7) (w 0x42c4b3c23b0591 0x1e624dac66b1a1a 0x6741448b710d7e 0x5945d649bb8a8a)) (q (w 0x15b44cd89ae94a7 0x298613482cc9337 0x1e1253cc6d50abd 0x8a447847858cce) (w 0x119429b4a8791da 0x104c4164abb8a02 0x235c71e88c6960b 0xa3413f4b3b921a)))) (q (q (q (w 0x15dc55086369687 0x1e2c4f4897b0f6a 0x2a862a2860112ee 0x2d964948a2f116d) (w 0x19a40858b1d1a19 0x1c640fa89ae963b 0x2840bf8225000e 0x280c1af8ded0562)) (q (w 0x1e34372873f13fa 0x2acc3f687eb0e52 0x215c41288c5061a 0x2d9a0bfc6010a8a) (w 0x1fb435642258ece 0x2ae055859686bf 0x25925b3c1e518e1 0x2c7434e496583a2))) (q (q (w 0x2c764958509128a 0x1c8a5c3cd030a71 0x5040b54b958ec6 0x2bbc10f86389757) (w 0x18163ce87b90c0a 0x1f7a577c0cf0075 0x19bc16747df890a 0xfe40b44bad8b76)) (q (w 0x5cc29e41698ab6 0x126624c856c97eb 0x12c25ffcca311b1 0x303e23f84e91926) (w 0x15e260cc46b1c81 0x13745d9457993ae 0x315e20c84f0987b 0x31ae56f895714dd)))))) (q (q (q (q (q (w 0x23c2639cadf1201 0x328c4784c83897e 0x3c0088c029917 0x325e6b784b29807) (w 0x234a5cacb9504a9 0x1a3466c85d105b2 0x5840794ca38d12 0x2a9c6614ca782ae)) (q (w 0x335e1fb882c995f 0x17ea670c3f70fb1 0x24dc27445fb8a9a 0xdd403e49379266) (w 0x234a67ac44f0896 0xec2594cfd85a6 0x87409f87169a07 0x22c238bc335066e))) (q (q (w 0x24f2683c8d315be 0x1e9439c85fb01ee 0x24f633286dd0e86 0x1eb2686c1570a7d) (w 0x3c0098d2d8976 0x35be6a68d2f8022 0x23726d1c60b11bd 0x182c4754db18976)) (q (w 0x385600b80d29bf7 0x23c271ec3811b49 0x11c44544e418d9e 0x39b625d88b89c87) (w 0x5841a84e759176 0x39de0ba80f3184a 0x2f253dc4bb14f5 0xa743de4e798a0a)))) (q (q (q (w 0x30940b08e369cf7 0xa940ba80f30a7e 0x29ec71bc5930092 0x2aa424c827694f7) (w 0x1f6c39282df033a 0x29ec4538bff0f16 0x151405585931caa 0x2ac2c98e551cea)) (q (w 0x25e4175819a8933 0x176c4f489b1005a 0x2b7c6f183910e66 0x210c465838118d6) (w 0x151425d88a910e2 0xb042388bc08337 0x12642a2819b11b2 0x39d405585931caa))) (q (q (w 0x66e05585931caa 0x22a446582970f79 0x11c472e8a968933 0x164c4728e5511e2) (w 0x66e0cd80ab0a8a 0x237472a84bb11d1 0x66e055819b0b26 0x37e471f82970f51)) (q (w 0x206445688bf119e 0x23823d4c8791096 0x35c0574a7b8976 0x2ffe20a826495bf) (w 0x278a635c0111bd5 0x2a824f1ce230452 0x66c4f14aa19cba 0x378e21385f693c7))))) (q (q (q (q (w 0x2432641cc831141 0x8a46d64deb8c02 0x39d61c08a749b5b 0x1b4c357851b0dbd) (w 0xe5c5f28c3b16c6 0x1fac397878b035e 0x1d9c332855f0f32 0x39746f5854508e2)) (q (w 0x222448688b511e2 0x216e463882910b6 0x8a44708d9512dd 0xc240a34d95950e) (w 0x34840408c24828f 0x4ca73ec175054a 0x2b32099c865001e 0x2d463047d78fae))) (q (q (w 0x22fc0cd800298c3 0x1714595419b93c6 0xe26129838893c7 0x2172549c6751525) (w 0x26144af8421173e 0x217654185031482 0x217418081350a75 0x140c5418ca9042e)) (q (w 0x66e055819b0cea 0x23aa520c2150d35 0x2cae46588a91ada 0x228c45b8d6d1181) (w 0x234c4d48d06973f 0x341e45888c311fe 0x1a1273fc2df0f79 0x13144484e818336)))) (q (q (q (w 0x15146004e839192 0x11c45a98c1c9d0b 0x3a2614389a49d0f 0x2e4618cc310245) (w 0x1b940914e8b8532 0x3a3e55a84b29d1b 0x3a46143828b1121 0x2f5273dce7b1151)) (q (w 0x14dc09b81770102 0x35745eac46b0a7e 0x3a46744e938336 0x33a623589a30a6e) (w 0x1ccc67484bb0581 0x66c2388e930ece 0x131446c42c18a8a 0x3a4e0cd889517aa))) (q (q (w 0x3a4c674849911b1 0x151416088cb05b2 0xb063d48e810336 0x22ec16cc4bf111d) (w 0x228c2e488b88933 0x22dc2a2849919d2 0xa140cd82c1117e 0x12fc44c42c19d02)) (q (w 0x4dc0aa81768933 0x1726674853f0a6e 0x11fc2598e5508d6 0xb06740819b0582) (w 0x357446c8e7f1151 0x357447447a98a8a 0x1ea46ae88ba9cff 0x33ac1528e551cfe))))))) (q (q (q (q (q (q (w 0x337474082850582 0x1ea615286848583 0x2f563428ce917a9 0x2cea367c8f10d9e) (w 0x15140cd86cf16a6 0xb0447884711206 0x22d43928b748d9f 0x1a141428c8b10b6)) (q (w 0x39042a288c719d6 0xb04481819b0d9e 0x11ac2e486848d9f 0x37ac6e48a028b93) (w 0x395242dc8d7121a 0x231c0cd885b0b92 0x12c41c784b31206 0x39744be485b88fe))) (q (q (w 0x1ea445080b9116a 0x11fc258838f10b6 0xb0448185450d9e 0x2fbc39b42c18336) (w 0x237c3de88ae8d9f 0x280e4db827290b7 0x1ce259dcad30ecd 0x2e6e1868ab31736)) (q (w 0x66e0cd8adb0581 0xb0630781b71b5d 0xcee044808b0675 0x4ba307c21716e5) (w 0x10041ad412f857a 0xd6e04183f4857b 0x29ca0f9c40103e5 0x11ac67243f58aba)))) (q (q (q (w 0x17b62f686ec94e7 0x32623a2c0610e89 0x19b47024b7384d2 0x322e0b28e0097df) (w 0x300a31ac0650c69 0x7b402b4c038026 0x16d62da8cf280af 0x34da34bc6971035)) (q (w 0x4c32d481b83da 0x27ee13489fa8cb7 0x96264cc3231ae5 0x38dc3d442598116) (w 0x339623f8df099bb 0x88a3ebc2870fad 0xd401442238116 0x65608881948053))) (q (q (w 0x36124c9cd3b1325 0x33a613f80cb0192 0x15a5f7c55b17dd 0x1a5c593405784d2) (w 0x2ade2408ab68d2f 0x25da593c2e71d15 0x1ce2679c5d5033e 0xa5c459430b8616)) (q (w 0x1c944dc849504e6 0x23bc238855f0fb6 0x231448788d505a6 0x66c48085450336) (w 0x12ec57688e2892b 0xc3449e49b98a06 0x140c46289010b8a 0xb4c0bf493d9216))))) (q (q (q (q (w 0x14ea0bfc90b118a 0x24f40bf4d3782da 0x23bc23889011372 0x151424a819b11aa) (w 0x238a0bfc19b1202 0x125647784bb1832 0x17442b484930d1d 0x1e2c3ed84951216)) (q (w 0x11c448782df0abe 0x217451f449591de 0x140c16d8dc690bb 0x66c46288ef092a) (w 0xd34330417f82fe 0x24042a2817e892b 0x1fcc446417f8336 0x23c249ec2d3055e))) (q (q (w 0x1eb24dcc8d71d0e 0x1eb600780130022 0x38e251fc48f04e5 0xa945ef4c1996a6) (w 0x353425f87889ae7 0x36be60e88c89b0b 0x28e62c9846b1471 0x2af42e18daf1832)) (q (w 0x1f6c3f584bb196a 0x11c44dc855f0ece 0x2af61428ad69373 0x9dc36b817d0d71) (w 0x11d424782e10562 0x1b944d8873f08ee 0x30743f687eb0e52 0xc3416984fd09fe)))) (q (q (q (w 0x210c46588f119de 0x210e4dc88711022 0x11ac5e4849517bd 0x203441f81cc892b) (w 0x13f42e1849510da 0x129465a83bb09e6 0x1d9c3ed87eb1552 0x125623884bb0abe)) (q (w 0x2f7c2e18abd1151 0x39ec46c48719472 0x353444a88711373 0x225224ac2df092a) (w 0x12542c98d5d1372 0x124612449585be 0x21c60ba82a51ae6 0x11ac4dcc04717f9))) (q (q (w 0x210c4388494957b 0x208444081cc892b 0xeec27e85d110a6 0x1fac55484a5196a) (w 0x36b42af87670fb6 0x148c2908511092a 0x21c42c98abc839b 0x37ac71486ae892b)) (q (w 0x1fac25d88e5092a 0x73447884710ece 0x148429185111086 0x368c35541cd82fe) (w 0x1d9c3f584bb1192 0x2f0c3f646ab88e2 0x37ec18683810d5e 0x2f2435588cb11b2)))))) (q (q (q (q (q (w 0xc0409a85c30bc2 0x140c34e8ca9042e 0x200a355c0030cea 0x1aac401c9850842) (w 0x19d42818ca90d3a 0x7360bf8511039a 0x28e42e18c011249 0x231c6d988b7118e)) (q (w 0x1f445ed46ab9cda 0x26542b48cf3072e 0x1edc3d9878f0f1a 0x230c22a86010c6e) (w 0x201441b8bc90a82 0x4d473685c310ce 0x1a7410b8301022e 0x1aac33a85031952))) (q (q (w 0x36ca180c21b116e 0x22ec73688c7092a 0xdac4018a828d57 0x1aac3d9c6750a06) (w 0x22ec6d5877d0602 0x5fc2908523039a 0xc0660e88ce839b 0x1aa4208860716c5)) (q (w 0x89434684a50bb2 0x206442588ff196a 0x1f6c3b387eb10f2 0x89645f82df0abe) (w 0x11c411288710931 0x1ecc481422591d2 0x1d9c3f58301044a 0x73447488bf08e2)))) (q (q (q (w 0x7360bf85230a22 0x30ca014c02918e9 0xb8471286db0e32 0x13fc3f589b10e7e) (w 0x33bc67886a909fa 0x233c481821b1bf2 0x151440c8879198a 0x89629085230a22)) (q (w 0xc33a8c9115a5 0xa112c2250a06 0x15144748db1092a 0x8962908523044a) (w 0x7341128545117d 0x7b403c417f82fe 0x6242bc41cd87f2 0xa1c746418987ee))) (q (q (w 0x268434d42258626 0x2c5c28385091a76 0xc061fc812c85c3 0x126634c8e0b0d35) (w 0x1426189828719d1 0x8922bccb5910ed 0xb3a014c2870052 0x36407846ab8216)) (q (w 0x7c0cc81ce81b3 0x396a0ccc6cd0da6 0x2ecc0f84395872a 0x17dc6f189628d9b) (w 0x235c3cd88b48fa3 0x71435648039206 0x200e6d488028d5b 0x1262421ca050d19))))) (q (q (q (q (w 0x10941c64963963a 0x1f4610b87d0940b 0x692182c2170609 0x36f45148b178426) (w 0x2ad42784b1d84d2 0x12c4259836d16b3 0x36744684b6388fe 0xe1a5e1c8cf114a)) (q (w 0x1ab473386ad15f2 0x2be609c80be8d5b 0x23425edc28704fd 0x2f7e46788a51376) (w 0x306647e879b115d 0x214453288330f2d 0x14bc2e28a8f0ad6 0x1ee43f687290f1e))) (q (q (w 0x1b24189817b0fde 0x1fac60c802d0fe2 0xa1c0e28ad30d5a 0x35b445a402d9786) (w 0x14be48488d7121a 0x1ab62788ce309d5 0x2da41e34797956a 0x32346d44bc384fe)) (q (w 0x2d62256c6a7095a 0x11fc25884b31926 0x2d8c1d0879696b3 0x1e5e23f84b10966) (w 0x32321d3c417074d 0x277a20bc6890b96 0x9a460a49df943e 0x1d9c51f868c943f)))) (q (q (q (w 0xa1c4d289b113de 0x366a5b1c2e70626 0x12d260ac8e50702 0x1e6c4534c19819e) (w 0x25323cdc8dd1b46 0x8dc131436f86de 0xb324a6c6610cae 0x3096085896792ce)) (q (w 0x1a5e33a8697197d 0x652671c28b0b4d 0x20d4052852b0646 0x69459c4cef88fe) (w 0xc8c58e8cd3041a 0x7b450f8d830cb6 0xe7467782690aba 0x11fc25884b30742))) (q (q (w 0x213c43e86e0841b 0x9042e046e1903a 0x18c03085f6963b 0x33c6210853699df) (w 0x140c54184991a76 0x1fc04083008933 0x2e2c73280788603 0x210a6c1c301021e)) (q (w 0x30fc29c4d9d850e 0x30fe0ab80811b6e 0x19c46d6c81b0599 0x36dc2758c8b039a) (w 0x36be180810f12aa 0x1a9a6d8c1c5145d 0x183c1664db796a6 0x233a6e3ce1103ca)))))))) (q (q (q (q (q (q (q (w 0x26c44928ae195c2 0xed26e4c6a70fd6 0xe3441687df19ea 0x156c1fc8c7d0a02) (w 0x374c7334cf59c92 0x24cc3078e1c9ba7 0x7fa6f1c3f918fa 0x84c6de4df19266)) (q (w 0x33d400880571452 0x25542748a0b03fe 0x2264114889c80af 0x11246788b969417) (w 0x255463e8e4904d2 0x2a1e54388e899e3 0x33d26fcca0b097e 0x24cc5b38af71bee))) (q (q (w 0x170c2fc8dba9bf7 0xc1c7088cd71c03 0x19b42ae8cf499af 0xc94191865b19ae) (w 0x24cc69e8b671bf6 0x335e72084f30a02 0x3652077c2a501dd 0x237267ac1c51b8a)) (q (w 0x2b4c6e28cf51cea 0x26ba67aca8708e2 0x12ec46f4d958e4a 0x38162cc867e9bf7) (w 0x39da699cd3311b1 0xa946c74e0b854a 0x38a62cc87a89b1f 0x2a1c71484bf1415)))) (q (q (q (w 0x96c3614e299c82 0x77c6cf807a84b7 0x197a71bc95503ce 0x15141124e39846a) (w 0x232c4b588f09c83 0x24cc6cf496b91d6 0x396e67687be9cab 0x39b60408d830c61)) (q (w 0xb1a709ce130ef1 0x39d61318207041e 0x39de3c484c50f59 0x39ee47284c51141) (w 0x3a0629085231add 0x269a3cdc79b1191 0xe1c305896b08e2 0x38f24b5cad31cce))) (q (q (w 0x25ac13f873313d2 0x1a04278828507b6 0x59c49980c11bee 0xab460a816d0a76) (w 0x14c59f8d83021e 0x38147408d830f36 0x25ae1d9891c82cf 0x2c4c4a480190022)) (q (w 0x4c72d8cc49293 0x25ba4d3c7791986 0x29bc4744b138c16 0x29d44bd8e4308e2) (w 0xe3c71e83810f16 0x2b4c27089a7123a 0xb2c134853709c3 0x2fb41828949058e))))) (q (q (q (q (w 0x19742e182e90f36 0xab460a8e811716 0x396c2318d6e9cb7 0x396e2e583869adf) (w 0x172c6d387e11919 0x14dc27984e10702 0x9a450882cb0f36 0x19541078e75040e)) (q (w 0x59c6b782630422 0x2e2c33f82ad182a 0x59e7028b3f1d02 0x1e2c4bd84bb1c35) (w 0x1874270c79b1c7a 0x17e47368c151c26 0x2cfc74082ad02ce 0x19b42dd41679c0a))) (q (q (w 0x394c56a84eb039a 0x8920e6c10f12aa 0x21b440688c908e2 0x232a41fc8d9107e) (w 0x20fc6ce8ad58976 0xb3405882d11adf 0x16ec2a1866f17de 0x39d61568c1503ca)) (q (w 0x39fc3f087ed0959 0x2f41c080ed1b4e 0x24cc73a87550f36 0x193c0e684f30a0a) (w 0x204183804908d2 0xcac0ab8161021e 0x3a0433f8c1502ce 0x14fc1568e05167e)))) (q (q (q (w 0x59c740832b02ae 0x1924686832a839b 0x3a0433f8167039a 0x1f7c03d41679c0a) (w 0x15745b941cd8f82 0x1f7c2f2807b034a 0x2492256c07f0106 0xe046d38bdf0fc2)) (q (w 0x183c57f81be96e7 0x77c12e865d048a 0x38f212ec5371266 0x11bc2af4da78f1e) (w 0x6fc00c83fd09d2 0x2b4c0418e37048a 0x6fc2798416837f 0x369c71e87e10f16))) (q (q (w 0x37440e68c150f36 0x2e2c12e865508d2 0xed47028b3f055a 0x6fe33f81670106) (w 0x170c1748b730f35 0x2b1c56a425d9ab2 0x35bc05880af0182 0x31c427982d1107e)) (q (w 0x150c337811112aa 0x1f7c2dd8ddf00f6 0x20c1da807f1c5a 0x20744278248882f) (w 0x176c143817b138e 0x1d443f685dd0b96 0x1e6c6d38b7317be 0x9746e8864f082e)))))) (q (q (q (q (q (w 0x6fc183823b182a 0x381459f82ad0cfe 0x35d40e641bf82ce 0x178c4eb838d0216) (w 0x2eb408881cc84bb 0x7ac151825d083a 0xe9c6d387ec839b 0x73460a825d8f36)) (q (w 0x381459f82ad0cfe 0x14440b38083076a 0x2bec3544417837e 0xa8c1c684ac883b) (w 0x12b471e879a895b 0x170c34582d118e2 0xa0a256c083076a 0x5ac12b81410386))) (q (q (w 0xcdc49f86ff0e3e 0x177456a817b066a 0x1e3c41f897909fe 0x1fc436487ed0e6a) (w 0x1fac4d8868d0822 0xb4406d841d0d52 0x1a046388285054e 0x16ec49c854300f6)) (q (w 0x86c03f80831c5a 0xa0c6d3879a8507 0x1e3c4d88a1d095a 0x19fc35487ed0fd6) (w 0xc1c11f823b182a 0x18cc0df8511082e 0x59c7028b3f055a 0x187c2708c14837f)))) (q (q (q (w 0x2cfc15681bf0bf2 0x37ea0b3c1671c0a 0x1e6c1c08e5714ee 0x14842918e76837f) (w 0x118c17486568507 0x105e1418d831cee 0x12b66cf83e912d5 0x195c13089330bea)) (q (w 0x2bcc73b84630cbe 0xa0c5c5841701aa 0x39da20bcb3f0f52 0x19c414181891b06) (w 0x34f42248e0b0cde 0x363a151c0490546 0x19a270ccdd0a46 0x14f41d9817308a6))) (q (q (w 0x1bb402c89331b3e 0x140425643b388c6 0x26ec453445380ca 0x2942256c8dd11be) (w 0xe3c2568e7f1626 0x9a403e83f3123a 0x25242298d3d058e 0x39dc1d985c317da)) (q (w 0xa0c5c580d515e6 0x12420b82a309c2 0x3567028b3f02ce 0x18d2151cda70959) (w 0x172c2d7441797d2 0xa8e56982a30f46 0x19c528841703a2 0x177c69e835302e6))))) (q (q (q (q (w 0x19fc321864b00b2 0x39dc231844b0c3a 0x305427082831cda 0xab406a85f90092) (w 0x3567028b3f02ce 0x14d40338e37082d 0x34f436181730a66 0x105e12f865d08d2)) (q (w 0x114e47e8ce711d5 0x114c73f89df1c79 0x182c73f4453895a 0x69c0e882448bbf) (w 0x29442ef84530546 0x19fc0e684170b86 0x2cfc73d83b504be 0x354041807f10e2))) (q (q (w 0x386a0e6ce0502ce 0x38f43c5897b142e 0x91656984ad1cfe 0x39ec0e685f90c3e) (w 0x59c06a807f10e2 0x14f206ace05167e 0x197c13083451266 0x16da0e6c4630a42)) (q (w 0x732122c2450bbe 0x91430e82e90766 0x138473b828308c6 0xc941918049182a) (w 0x381459f82ad01aa 0x35633c817f02ce 0xac0b3c6ab06d1 0xa8e13589aa839b)))) (q (q (q (w 0x259a174c5231b05 0x287c03d43b395f2 0x4400789a6876b 0x12644b185210a46) (w 0x1a9c2e18790882f 0x24cc2fc81e50432 0x31f45908de309e6 0x39240d0839b0ab6)) (q (w 0x63a229c45f0a42 0x2bdc0f6855d039a 0x14845c5845304d2 0x114e13382e90cb6) (w 0x12b65698b531c3d 0x374c543847108a6 0x35420b81c11c8e 0xe6c1f98a5a88a7))) (q (q (w 0x1444016439b88be 0x1f02016c49912c6 0x1ec0e6855d1672 0x7365c58c7d12ba) (w 0x183c6fb89390769 0x2e2c0f581cd1266 0x17042798e00839b 0x19bc1fc8c7d155a)) (q (w 0x73457b82c71c92 0x233a0e6c1eb1716 0x1744114841d05ce 0x391c6e98e211836) (w 0x14440e684ac876b 0x374c5438471076a 0xb6229802d1c8e 0x73646b8b531b61))))))) (q (q (q (w 0x243446b85791169 0x37140e28dc91206 0x31c4134807a87e7 0x297c161445392ce) (w 0x1fac4d88c8d0d12 0x6c453442c39c3e 0x22d46f58287095b 0x36722efc90311ae)) (q (w 0xb340588ae105a2 0x170c2dd866f17de 0x2ef42508ac68beb 0x24cc0f285f51b92) (w 0x5843178daf09e6 0xc1c1958081021e 0x208411244a18a22 0x2b842e8888110a6))) (q (w 0x17d62e18db90a86 0x26bc2a2819d1159 0xb9c3f087290dca 0x17d46e48bbd124a) (w 0x2a1c23883b50942 0xb418389630bbe 0x76b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1966139),(3,14942159955973048942596),(4,9039904515644231999642),(5,13208364209366475989071),(6,11807303351597632258093),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,169329153122345),(15,145140366901257),(19,208915598630972),(20,767560607089197337687980294148),(21,1400997),(22,5050924178592472866694652243722427),(23,106663500726279),(27,196819494387719),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,463910896545333273),(34,1513254010252525640),(35,1245321),(36,1638537),(41,136905573793944),(42,15089778950057228369924),(43,188590712400193039822194890261407596958618661904859294),(44,129758010237125),(45,11806208974138999431207),(46,3456766605433942619774235474369691877487280134),(47,1387141674337361955),(51,13691617436),(57,14942214005766452543494),(58,1612349146651181097),(59,9003065076740997472403),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,176480005750844),(71,25636356155),(72,136352864600151),(73,131953275027628),(74,139104932593816),(81,3121467),(82,106663500767381),(83,8117553796212875280533),(84,106663500800151),(85,136355080093915),(86,9335047916675610927277),(91,11363757330147246841881),(94,10470203538),(95,10470228117),(98,170428060655641),(99,2515206977083842388215272709423108),(102,10256777031044749778962),(105,86871620378770),(106,9187577553474970894536),(107,117658348617879),(108,7896035211101544284296),(111,4612194985665668587561),(112,14056842373115293614154),(119,1121502420356219028),(124,1067458677488173212),(137,549711574064342531236320092331),(144,11806208975238511067165),(145,1039907414329938371623511965700),(148,25635856415),(149,105563922063512),(150,67103463590368790980288686),(151,103915862605979),(153,7600887316367887507592),(162,53175285961234361156103573687935238173),(163,52178486636574304610839656805678841860),(179,5111709495892877898928469012988069),(180,1062978719441445059),(181,1297054836638056472),(187,864779649745649816),(189,1441187619047669777),(191,9187514497032537981048),(196,596758131666383892810003243195),(201,16106610729),(202,549711573879893098299791671443),(204,528167416438781947352371425273775267119108),(205,1121522765952409786),(208,1351842),(209,106663500726277),(210,1409189),(213,732940295017623062850151153688),(215,196819493969961),(220,10847144907794660253730),(222,11678310562),(223,70730646913609997420044348),(224,15436464295),(226,131957100691567),(230,623994323983120696271444918354),(237,777516413555760094552778883098),(240,9039976582587138564269),(244,1058459173606678686),(249,1486240109874995269),(250,1342130966160039973),(253,210012828524606),(255,71032583247640519694049452),(256,126038708035597594008600683),(260,12027664488512367419458),(262,41875550227431066287469015375698993339),(273,14463967762934093062150),(274,37782547794126513427759108),(276,8389533799),(277,14094645568593279131684),(278,105565801291950),(290,8634112172071532560509),(292,69787005273050157903673820261415698436),(295,10920765256401179451430),(298,11215908654132681343016),(299,11216124826914795126824),(300,277322145214811609954594832390),(301,7527140879617662230688),(302,8634112164374414073950),(305,105564995961004),(306,1080978823360118984),(307,131954281685166),(310,169328549060628),(317,3547433),(321,1004423126850060440),(330,1085498367919587535),(337,986392784549527699),(340,195717969240100),(343,169329153245209),(349,8121073758),(350,1486237360290619461),(352,196819762864175),(353,72544183289037722353369150),(364,102264782643258),(365,122060556214425),(366,16645005437),(368,1139544862318354619),(372,1058466321707524255),(373,208915598417949),(384,8670969634170376511647),(385,1135011022429888668),(386,1135037411111706780),(389,1414166021081915418),(391,562999987039379518),(397,210014304690223),(400,210027525111839),(403,12886466746),(404,131957302050973),(413,1441187618913452049),(416,1121523863517651121),(417,9187577549076186013887),(423,1116998823212187824),(428,8191322758108666937497),(429,932356736383549611),(430,9334921800491271078058),(431,230904824578110),(434,129660910084843282132140099),(436,1135012671898558620),(437,1139547610761879745),(439,1022439175902388419),(444,8892402629997261094961),(447,27985068067),(450,1053952272357073005),(451,128655746220095),(452,508965588073717801),(453,13691822274),(454,13691846853),(457,1040455772025512107),(458,1612349146651091011),(459,1612345298024849487),(460,1085496718316355754),(461,71939166873330357550563486),(467,1720503715952590942),(471,963883583378350274),(472,1035941177416278210),(473,6899884020518647693461),(474,5050924178592657383677735495794875),(475,1035945575865442498),(477,25502392365),(479,169328549068829),(480,14352066847730554765318),(481,544996034964373545),(483,105565599031354),(485,1053944575775580218),(486,8523413698179038036130),(488,9187518994583979081924),(490,1044945627757691016),(499,1085489569477435545),(505,9298240005718479994942),(506,8892402629444485013660),(518,195721459228713),(519,8389484589),(521,131404525985950),(523,76473561137681589266243758),(526,563009333357953084),(535,13208364209366475874383),(537,25636249679),(548,71032472495104188405473458),(553,66195846807381092649484442),(556,13577312605488443662409),(557,1085495069048692899),(560,169329421647908),(563,1139540462862434491),(566,14832672962),(580,1072183318075632544275333840937),(584,202318529044497),(586,616566985831217315797379063966),(588,1139544861043286203),(593,231454781825065),(594,25502392349),(595,623979815249778179757571276954),(598,495452588020793385),(604,569519521387309359252769194142),(619,7018411948854286449054533474811925),(621,7527140881267734954138),(624,75264524588060173220913288),(644,767553957406875633023348506628),(654,71032472495102539003814066),(660,8707655931444491223101),(661,8670956121172135600275),(663,9298240005715929301102),(664,8892199941622730186912),(680,1612349146650714147),(681,28253708355),(687,27716763730),(696,23891640325),(700,4169459615997910065193),(701,229256563843149),(714,589329282504779927391449628818),(722,14362288168),(723,169328549068825),(724,66524480471060),(728,59152897414923709469208707304750366724),(730,586854611093760847591622697115),(731,128657222991978),(739,13577366650333441122352),(740,75264524646611366960431255),(748,208915598811181),(755,1139531116677963962),(758,9335137999663073337517),(759,138554573168874),(760,71939757254703061325463722),(765,13355951675504417628234),(770,1914091971288031279),(775,15906611389),(788,131957436268774),(789,23891632173),(813,9298240003517845979294),(818,28991832146),(827,8707723493685574607012),(840,210564865859625),(843,1139547607875961019),(854,70730351788228314702299290),(856,14351864145614343290884),(857,846779546229620799),(858,14499438098204019703812),(859,1769969080590188548),(860,14647012050793696116740),(861,14794586003383372529668),(862,14794631044877875544068),(863,229254751518756),(864,4612194985665668808784),(865,7527140879617729355936),(866,563009333358198849),(867,195719982514217),(868,3547457),(869,1085496718383702214),(870,579413369261873683508621492378),(871,11474127041817504694308),(872,3252489),(873,14315015698961427202052),(874,1751945887061426180),(875,14610163604140780027908),(876,14794640053176776130566),(877,14942204997467551956996),(878,28454961234),(879,14351918195407746891782),(880,579387977797812130688010534940),(881,14610172612439680614406),(882,28253634642),(883,28723396690),(884,15089787958356128956422),(885,3514715),(888,421968579764885573702909603804893692428294),(890,3186971),(891,3219739),(897,132506051117261),(898,14647174186978827886626),(900,2066220004733328998408),(902,3449129),(903,3481897),(904,544992184458739750),(905,3186987),(906,3219755),(907,29231214808626033813761762493379106538569716686866),(909,120410684907682),(910,9039990092833245061295),(912,3285297),(915,2531625),(916,3449141),(919,3547445),(920,2924855),(922,3449143),(924,1414166021283471386),(925,3547447),(926,3383611),(927,3416379),(929,3547451),(930,1085496716369977517),(931,8781690634857772073122),(933,106663500726289),(938,70730351788226115544768659),(939,3383643),(940,3416411),(942,3514697),(943,3187019),(944,3219787),(945,3318091),(946,74962256307206961366515768),(947,27985199186),(949,1558297154291458074),(952,3416405),(953,3449173),(955,3514709),(956,113261375897640),(957,1711436583984963613),(958,927843789497942074),(960,106663500726312),(961,945813394018091088325082480646),(962,9039990093386020774063),(963,8191322758108130017435),(964,927837191354384408),(966,3449191),(967,3449189),(971,8634076146024299700376),(974,3481959),(975,3383659),(976,3416427),(978,3481963),(979,1139540462862344379),(980,136904768495769),(981,2515296122368746694291070814126084),(982,927851486079336520),(983,238048629973024),(985,139104932815041),(988,3481969),(989,170430141284377),(990,441392899683713065),(991,1053948976305422442),(992,1071985916682657955),(993,1135013769598091388),(994,873803891698974784),(995,963876983758012502),(996,1085495069049020611),(999,563016481458847800),(1000,76171182140350540895723674),(1003,292768064666468390),(1004,1071985919098699949),(1006,132505916776608),(1011,3137905),(1012,1441214007528087593),(1017,169329153237033),(1018,8892393622248183578826),(1019,1387177408666730537),(1020,1062978720179380399),(1021,886454532439454422123831173156),(1023,139104597401793),(1025,1135035764394426492),(1027,1071985919434211494),(1029,873787397950546031),(1031,14462675240287337824262),(1033,8120664100),(1035,9335137998014611415233),(1037,72544330885518759822844067),(1039,208915598770253),(1041,1040455772025438319),(1043,138554169589859),(1045,8892389116999288766630),(1046,76171182144862937689981130),(1047,1603450798711701540),(1048,8781690634857503539346),(1050,999917327796682898),(1052,563009331009093652),(1054,563012079788163113),(1056,8781713157805590323373),(1057,563000534983180308),(1058,8855509141299683270830),(1059,869295893421129864),(1060,981868287690989591),(1062,131957099831405),(1064,195720318378052),(1066,210019607330910),(1068,105565599539261),(1069,8633977004702237687864),(1070,9335151501666600624314),(1072,1040455772024987687),(1074,113261375897751),(1077,3137895),(1079,131955757875312),(1080,9187564033878250471577),(1081,3080313),(1083,195720318345257),(1085,109963646017594),(1087,51681409040422),(1089,1612350796187099177),(1091,1053904441520455720),(1093,170428060786710),(1160,8892389112048935887009),(1161,66527030820920),(1162,3121509),(1163,1387175210046152740),(1164,14462598659850004201478),(1165,1582191371073917402547305542893572),(1167,68312389428000567644946627),(1168,138548666663033),(1169,1040453574143393993),(1170,208915598770241),(1171,208915598811201),(1172,25636487227),(1173,139104127639708),(1174,210014103625815),(1175,3383607),(1176,3088695),(1177,14832853164),(1178,18776927656597554358921924727409786884),(1179,8670969634171383021727),(1180,1062978719374139562),(1181,8781695141208057561250),(1182,169334991757371),(1183,14499483139698522718212),(1184,1040456323392266441),(1185,8781708649255677542556),(1186,1139541013624758459),(1187,139103053766828),(1189,1396172513494892585),(1190,8892393620597372354732),(1191,3481957),(1192,59380205314116),(1193,7121289991998116454554),(1194,999920078253678739),(1195,2941239),(1196,127008827916394),(1197,66527836225577),(1199,139104597156043),(1200,1103486374928408746),(1201,1139544861915701435),(1202,8338730052221281853479),(1203,846779546229661850),(1204,131404995747998),(1206,122060489228460),(1207,495455339551465542),(1208,1630365194897940522),(1209,1071985917487964323),(1210,59380809293897),(1211,195720318345252),(1212,195719647010852),(1213,3383655),(1214,3800470670433308672020),(1215,1387177408666730532),(1216,9187518998432269516950),(1217,118211459940511),(1218,139101912703165),(1219,20669988869),(1220,1391646373744959530),(1221,195719982514212),(1222,136352327729215),(1223,4464621033075992297528),(1224,544996034964029478),(1225,626465972341617394311568310418),(1226,3383679),(1227,3137913),(1228,544997684231520312),(1229,441390151240220708),(1230,463908148772937748),(1231,66524211871764),(1232,139104396091548),(1233,132506050961568),(1234,1873615656579481656),(1236,170978420678697),(1238,118211594150038),(1239,169329153245220),(1240,3416445),(1241,208915598811228),(1242,9039890987802718232733),(1243,20737441874),(1244,70126184003807081819349144),(1245,7181492265),(1246,508966138702184496),(1247,117661166936150),(1248,25300811838),(1249,51681409065001),(1250,131954818097264),(1251,25636233278),(1252,134705074331798),(1253,68727597834305),(1254,230905831366748),(1255,27649843256),(1256,60480052412457),(1257,25703686200),(1258,66527835988030),(1259,132507057873052),(1260,3449209),(1261,16712007891),(1262,226506308091940),(1264,1040453574143320214),(1265,508965586127536169),(1266,136905574195401),(1267,16980353196),(1268,3416421),(1269,14698602646),(1270,66527836225592),(1271,3416373),(1272,37480500743609351833518086),(1273,136905574195431),(1274,113262516822174),(1275,8781695141208057897161),(1276,13171227492750291402760),(1277,68311430107225745406591139),(1278,196820165517350),(1279,196819494158374),(1280,196819964190790),(1281,441397847486038036),(1282,15906439365),(1283,23891599365),(1284,563000534983180324),(1285,1080990364607684632),(1286,210013633888335),(1287,23892639749),(1288,71939794188723605458084010),(1289,1414199006632304666),(1290,208915598811196),(1292,8707854108522142318788),(1293,23958765630),(1295,1099007515789058211),(1296,25636356161),(1297,34156102471254296716836886),(1298,71939646596776409353797790),(1299,230905831325788),(1300,71335294344894647226482863),(1301,1022435323785953426),(1302,1071984270165958695),(1303,25636487233),(1304,128651249950725),(1305,115463853794978558131003448),(1306,8892375605650315206863),(1307,118211393167510),(1308,1121528814205739183),(1309,1121502420356219016),(1310,869298093987979415),(1311,1387159818091331640),(1312,1139544858761207973),(1313,968389381626019986),(1314,162731479343121),(1315,8892375605649106927791),(1316,8892402629447102578844),(1317,8892402627248079315142),(1318,195720653922345),(1319,8781695141208057569443),(1320,1053959973971886186),(1321,1004408832393609375),(1322,1663173),(1323,470968576149796767899684002923542193684484),(1324,7748157799204035661956604951134214),(1326,169328817668121),(1327,208915598639169),(1328,846779545692692634),(1329,195720318304329),(1330,169329153212445),(1331,11031495253841127014404),(1332,60477300736038),(1333,208915598762044),(1334,23891632205),(1335,1612345298024710185),(1336,1396151622572638230),(1337,1121528811856904388),(1338,59380205240388),(1340,15238762559017488269316),(1341,131954818023511),(1342,59380205240356),(1343,508965586328887337),(1344,544994935116857380),(1345,139104597270716),(1346,62129319854121),(1347,1135039062929490006),(1348,210014305083486),(1349,1117005968963780728),(1350,169337474711588),(1351,13577312605488510672937),(1352,113261375971486),(1353,1139547610694770881),(1354,23958667346),(1355,53881573285924),(1356,563016480049299512),(1357,563016481123303480),(1358,25569378398),(1359,563010432735363132),(1360,623982535554003528285959323751),(1361,209460992081961),(1362,563000534983180329),(1363,25233924161),(1364,208915598639163),(1365,1085497267535339696),(1366,71335294326897291684176051),(1367,1711436585461702748),(1368,20669866009),(1369,210014103412795),(1370,10403119255),(1371,127008492937411),(1372,1139544861915447452),(1373,122060489203913),(1374,72846340956977184873455768),(1375,1139540461050355891),(1376,8117553791813754970268),(1377,1657393389933281360),(1378,990906280116977816),(1380,66527702040617),(1381,1603343596327903268),(1382,170428664889382),(1383,1720507014755909726),(1384,3984802997685031608356),(1385,15705358435),(1387,486445388631834665),(1388,16712106041),(1389,16980582632),(1390,1396151622572638246),(1391,529901811987425069342819254419),(1392,1080990367292039232),(1393,13577366650333441122384),(1394,112712828297402),(1395,544997684500004920),(1396,1387168615258095672),(1397,172627352576026),(1398,132506051117257),(1399,968380583385440407),(1400,1085498367650898096),(1402,1099002568590942386),(1403,1058450378654703779),(1406,169878304899094),(1407,855787295844130979),(1408,1269909),(1409,62129588289577),(1410,5111761502371808678892827179475102),(1411,1541621601013594069809542570573828),(1412,869299194305052829),(1413,1085498367650930864),(1414,1711436585461702716),(1415,1387159816480686109),(1416,170431751847983),(1418,9335110951675620638893),(1419,1548453),(1420,1004406083547447455),(1421,231451224637476),(1422,8670987639221694840999),(1423,227056735314014),(1425,1040455772025528495),(1426,13577312605488510902349),(1427,37781330218923665817387012),(1428,1139544862318485692),(1429,8634040102377027911766),(1430,120960239280281),(1431,8781690634858913194150),(1432,1139544860841746619),(1433,1135019818925662364),(1434,229255355883602),(1435,1071983718196175011),(1436,8818561578617231671459),(1437,229263879749714),(1438,1085488469965807769),(1439,139104597450939),(1440,1044957722989633672),(1441,170432422985750),(1442,3137657),(1443,12885893177),(1444,169328549109785),(1445,126458199302230),(1446,1878127502812692562),(1447,27985240146),(1448,76473561119662243826942147),(1449,25703497810),(1450,53882378666043),(1451,136905573802137),(1452,8486502193434623279256),(1453,14647124667723489001476),(1454,136905574113481),(1455,15121510078609214046209153087049875460),(1456,25233924137),(1457,968389376994984001),(1458,210019607330926),(1459,8670956106328527184019),(1460,170428262187030),(1461,131405465313438),(1462,231451224637481),(1463,13577312605486631624745),(1464,196819762864169),(1466,1387141124581597225),(1467,68726725025833),(1468,1747441190875791432),(1469,72846562344924367677669548),(1470,229254751805507),(1471,210014305083454),(1472,569483248557709473859642834972),(1473,134705074331846),(1474,170430141308959),(1475,111229366749794497649819756),(1476,25234505849),(1477,999919526551707795),(1478,229255489929253),(1479,10200875029),(1480,196266583949332),(1481,195718640074773),(1482,12212032834112997130280),(1483,71335294313372198815359139),(1484,1657421977235603536),(1485,60477502087194),(1486,210014305083451),(1487,8633941019886690877498),(1488,8707732500335073534116),(1489,210014304608303),(1490,195720318058537),(1491,195720653922377),(1492,1751954682080706564),(1493,1297054836503805975),(1495,11806479192865823457328),(1496,169328750559261),(1497,855786745484386458),(1498,1711563579859771433),(1499,8892375605650315067554),(1500,128657222557782),(1501,1080992566315180096),(1502,1080990367291924544),(1503,195720318099492),(1504,20871659602),(1505,1396221450083827734),(1506,1414234197245542459),(1507,136355146301539),(1508,132505916743840),(1509,1612417324895649850),(1510,1040449725517078678),(1511,139104932602009),(1512,102266125508775),(1513,1769960285570908164),(1514,616566985905076358483220701376),(1515,12212095882857438904326),(1516,8892402627248079429833),(1517,170428664889366),(1518,1085495067035615368),(1519,128658297061440),(1520,869298094524989593),(1521,3615931169354604281878),(1522,169328750395421),(1523,90069069184355891866329122),(1525,9187564030580252770440),(1526,138554371817629),(1527,8670992119180412764308),(1528,136905372786872),(1529,8892393620597372362925),(1530,999920077515530397),(1531,14499546182396724600850),(1532,1270064574820999191),(1533,1630365194897940554),(1534,70126184003807081819349128),(1535,1080978823360110792),(1536,25569280082),(1537,8855364992571938938989),(1538,170849024859902946555495235588),(1539,963885232645791938),(1540,1333096278779019272),(1541,75264229494198190269325506),(1542,193132549993065123368197554182),(1543,8486502193984647651528),(1544,1022439721631121555),(1545,12765570287405265166362),(1546,1135033563357347898),(1547,1053954476615459010),(1548,968389381894381715),(1550,210013029670971),(1551,28253675602),(1552,1053947873505157184),(1553,14462634706242028232770),(1554,8080520683831013269661),(1555,208915598811195),(1556,1715989669621514296),(1557,169328817545241),(1558,7464679435843839488376080238477352),(1559,616566079173800140566827647142),(1560,2535462151402129967957315973857284),(1561,1342132618984276011),(1562,68727597391913),(1563,72543777415646953178988704),(1564,855787295844188327),(1565,195720653676585),(1566,67405768890788940661276845),(1567,594282251440230172470602621087),(1568,990912328102273171),(1569,138551887888505),(1570,873787398353469527),(1571,109964048670784),(1572,1541626551262151142886546465669124),(1573,202317723713553),(1574,2398355985748246003748),(1575,34154552760099022431395876),(1576,4169256928723025199145),(1577,27716837458),(1578,195720318099497),(1579,8191349784655307579546),(1580,208915598770267),(1581,230905831325756),(1582,122060556337185),(1583,16712007859),(1584,245135098992517563206298812420),(1585,563012082405703748),(1586,136905574121529),(1587,59378191794217),(1588,89464679908407982143356964),(1589,8855365003568129228912),(1590,195721459228708),(1591,1387159817151774756),(1593,93700901641088210332770345),(1594,170428664840230),(1595,210027525111855),(1596,1035952722691031239),(1597,74962256325246109491986630),(1599,1720437187243679803),(1600,1657386792527847503),(1601,138552827641980),(1602,1387141674337337369),(1603,25636511791),(1604,11437526296993122795542),(1605,8117553787416043864223),(1607,8121073729),(1608,1139544862318485724),(1609,126457461932231),(1610,117269973957713831009583108),(1611,8191322758109472342169),(1612,7121289991998519263407),(1613,210013029670943),(1614,11216124833512066236456),(1615,13691838661),(1616,851249056432488510),(1617,14020606465495427686492),(1618,9187577533129911623826),(1619,860288694569083016),(1620,139104932954332),(1621,963883583378350243),(1622,10940022933),(1623,13872879390517615640697),(1624,8458007463941660540614106341752836),(1625,20804280358),(1626,208915598770235),(1627,20670021657),(1628,15786225513309700026372409321471393796),(1629,581900130373797246123438792862),(1630,170428262187046),(1631,1139544860908855483),(1632,8781690634858308944030),(1633,927847088032825408),(1634,1035941175671111782),(1635,508942496182009897),(1636,1135020367473262716),(1637,138548666662999),(1638,1103503968926556361),(1639,9187347847901661626521),(1640,1135012671898615957),(1641,9039976582034362949807),(1642,195720318345284),(1643,343044507463115295027019978955566796513467),(1644,1080966173539803194),(1645,12482723877),(1647,563009333626634322),(1648,8781708649257691111597),(1649,20669825049),(1650,67103500542410880850542748),(1652,6287802019077125185725624383307780),(1653,1121528813266215105),(1654,58830784831529),(1655,138554573168797),(1656,41875550227431066287473521173812723899),(1657,195720653889581),(1658,76171182126845789596090493),(1659,495449841389420606),(1660,495449841389420603),(1661,196825936912487),(1662,1080969471201878075),(1663,105564995961003),(1664,8855437075457966178504),(1665,8191322758108666937490),(1666,127008827957394),(1667,1080990367292538992),(1668,9335137999664952705217),(1669,122059750908057),(1670,122059750891679),(1671,1103508917198708943),(1672,119860459299015),(1673,860289794953273506),(1674,1725010611564159036),(1675,71335294344902343740719266),(1676,495452590168326182),(1677,16040386722),(1678,9335124487216131555484),(1679,127008827916328),(1680,1080985970185666720),(1681,131954281152575),(1682,981888633220063378),(1683,8781695141206715383966),(1684,1603450799047245869),(1685,31132902365895150459289604),(1686,900826588974825559),(1687,927851486079336535),(1688,544996032413917240),(1689,117661167190088),(1690,170428664717347),(1691,122060555935897),(1692,145655974592827369775372087065332959723524),(1693,139101912670395),(1694,112163139592379),(1695,139104060408019),(1696,13959954525),(1697,463915845958459433),(1698,1053959968133062742),(1699,1139547610090717362),(1700,1040444774828761246),(1701,8781708641010212880551),(1702,963883581633183830),(1703,8892402627796627095726),(1704,1085498917339250839),(1705,1076489519061254295),(1706,14362935417),(1707,8338788611661627687075),(1708,1085497266528575663),(1709,1139540462862434497),(1710,13423018071),(1711,72543777415644754155733152),(1712,8781690634858913095846),(1713,72241878051680066983215262),(1714,13423018105),(1715,71939609631197679930499218),(1716,1040449724778561682),(1717,207265526013993),(1718,508967238213574697),(1720,1085498917607686295),(1721,1121528811856863385),(1723,1333101226581344264),(1724,138552223965370),(1725,1135033564565127261),(1726,59380809220164),(1727,62129588289604),(1728,105565935427742),(1729,8670969634170040967327),(1730,963883581633183896),(1731,8523323606392395554974),(1732,102262702030905),(1733,13893099706),(1734,71333523245787790613758107),(1735,9187442425141090525320),(1736,16644751512),(1737,1117024664687607916),(1738,226503757889572),(1739,8154402239017366552752),(1740,1099005316765728931),(1741,1135033558256615482),(1742,563000535318757396),(1743,8191345281054673428652),(1744,16644571193),(1745,1053952271417401416),(1746,1603410125640409156),(1748,1135035764393869423),(1749,117660227100730),(1750,4868367635367278013387759999541402),(1751,4868367635367683990398710710755487),(1753,1080966173539754042),(1754,206722548891769),(1755,60479716868158),(1756,1062978719843868847),(1757,563010433809350718),(1758,39881627104115278019005546191243215011),(1759,963883581633183865),(1760,25703686209),(1761,963880284305956928),(1762,138554573144173),(1763,326710122981990931367479429761907215933594),(1764,72544035543911512190844990),(1765,122610244935854),(1766,128653061988458),(1767,195728774103108),(1769,1080990367292039231),(1770,128656283213930),(1771,138552827412601),(1772,1720507014755860574),(1773,1711499815500619836),(1774,209472669450308),(1775,120410684645538),(1776,1720433888440598590),(1777,71032730830600307618586811),(1778,1725017211856044100),(1779,520002966491591052930545056109938604113926),(1780,1080995317913739438),(1781,1135039055815106663),(1782,94909827262544455701856282),(1783,138554572750972),(1784,8670969634171383144620),(1785,136355549495416),(1786,72544183293560019114901662),(1787,8154447284909244899501),(1788,9298240003518382669949),(1790,10257078803006511833106),(1791,131957100331114),(1793,138552827412563),(1794,1121530463741853896),(1795,4827755765672994872631162500858019),(1796,9187555037125228961966),(1798,128657222738026),(1799,113262516879511),(1800,4868362683607822023804388231307437),(1801,8486430120994426568814),(1802,107212988154007),(1803,76170407174420967644823707),(1804,9003029039697641357499),(1806,8707921672961711890605),(1807,1720507014756220990),(1808,1720507014487474270),(1809,16107651184),(1810,1414199006632304682),(1811,1135039062929309760),(1812,76171514195260714132242625),(1813,1414199006430838810),(1814,8781713157804248031390),(1815,117660630065216),(1816,1085488469965807775),(1817,549711876443407412981707055255),(1818,1121524415823651010),(1820,8892402627796627087535),(1821,120960977658058),(1822,1603410125640409161),(1823,1387235141953044539),(1824,37782732261567250523275268),(1825,14361976872),(1826,62129319714857),(1828,9298240003517040574610),(1829,1053944574970290234),(1830,1035930177198653498),(1831,4868362683607822023795042583797906),(1832,126458199482470),(1833,990912328102273183),(1834,999919526887252140),(1836,520010941697286677950813439790964336017412),(1837,1053947874310463551),(1838,16912449573),(1839,8781690634857772048547),(1840,131955757621360),(1841,1053947874310463552),(1842,1058450378587398298),(1843,126456722931775),(1844,1135039055815106667),(1845,72544183293560018309496978),(1847,8080529691030267969695),(1848,1720507014756221022),(1849,3137899),(1851,927851486079336600),(1852,121510732931218),(1853,138551888117884),(1854,616566683304614503661660479624),(1856,1004423127789797550),(1857,109964048924736),(1858,25569321042),(1860,1873615656579506238),(1863,999917328870367384),(1864,12886147129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2194786 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13bc3368d571bbd 0x34ec15c841b034a 0x1a7434c841705f2 0xc1c1da83f30a06) (w 0x148c0ff402d805a 0x36e4708832b1266 0x36bc6e389368573 0x204291810f0c5e)) (q (w 0x278c48443b58656 0x105e48688d7116a 0x5a662081691c9d 0x8ec724855b0b81) (w 0x3104209832b12e6 0x128628083f11ca6 0x177e2098e390655 0xb606a89e50059))) (q (q (w 0x24346cd83771541 0x17d60238df91206 0x1a0455682a50b86 0x34f42248af71c92) (w 0x1a5c1568b8b1576 0x3922317c0d5005a 0x18d61518b971272 0xab434082a50be9)) (q (w 0x7ac31a85c30c87 0xba431785210cb6 0x18be01680d50d2e 0x12fc31aca0b1141) (w 0x371432146ab950e 0xb406a86970c5e 0x39241cd865a8c5f 0xac03389fb1742)))) (q (q (q (w 0x96c61280668737 0x96e23285331a7a 0x3712321c7a91371 0x17d62fa85c31c22) (w 0x196c290845f0685 0x35431783250646 0x33aa1a1c02d1662 0x35cc2c98abd0a42)) (q (w 0x5fc06a802d0686 0x25bc481402d8cf2 0x374c6e440d591ca 0x17042e185f901aa) (w 0x287c724836f1272 0x24cc0898499071e 0x324c2788111181e 0x147c0cd847f0962))) (q (q (w 0x36a406a4343805a 0x3546e982c281ab 0x13cc1a180d59b8a 0x11fc258838f181e) (w 0xb428f819b0932 0x27bc65b86348587 0x259c13f82d10e66 0x33c0ca8e91060e)) (q (w 0x294295826b0222 0x30423f8a1f1c92 0xb3c1078e16814b 0x6561348e07058e) (w 0x62c0ca830707e5 0xfc1348673031a 0xe74052862900ee 0x12cc25882c30742))))) (q (q (q (q (w 0x147c0cd849908fe 0x275c2de4077805a 0x363433940a59ae2 0x118c327865518f2) (w 0x44c5ac80e30a7e 0x303c649893309e2 0x12c44f2867f0d02 0x1dc28f847f0966)) (q (w 0x1de016851f0336 0x2d644f2820d0f2d 0x66c24c807716ae 0x7fa016c02d0a3e) (w 0x392203bc0650a02 0x378c18283691b7a 0x245c5810b0a3a 0x19a403b866b0cce))) (q (q (w 0x62e2da896681c7 0x6362fb8217105a 0x38c1da82b90486 0x19ac334866700ee) (w 0x387a0cac02d0cea 0x7343728dd30fda 0x7365698a8708e2 0x6560168675032a)) (q (w 0x1374272830502d1 0x5a616382cf0216 0x128415c84130319 0x19a433381eb02d2) (w 0x19d4290865b0cd6 0x19d40ca81cd0a46 0x13cc6504169805a 0x360c27582cd060e)))) (q (q (q (w 0x29cc60a8e13021e 0x16ec52a83b70bf2 0x179470e89390f0a 0x199c0c48df103ca) (w 0xb433a866b0cd2 0x2f520c6c169055a 0x368c46e41958b26 0x2f7c17381be839b)) (q (w 0x19d40c68195182a 0x6360b482ad005a 0x275c20e82d11369 0x1c743c283070b86) (w 0x19d47408c1504ba 0x14440b482ad005a 0x30f44994195831a 0x177c15380e91792))) (q (q (w 0x164c235868517fa 0x6342908523032a 0x5a6016866b02d2 0x33c202bccd700ad) (w 0x33d466b8057064a 0x305433586690cce 0xab401681690cea 0x19a403b844880af)) (q (w 0xc946c2418d8cd6 0x37c42f2818d0f0a 0x15c27082450312 0x19a43338049182a) (w 0xb40b482ad0cea 0x18a42f7839a80af 0x634163810f0216 0x19ac33380091716)))))) (q (q (q (q (q (w 0x5d42fa41899a7a 0x117c29b853f1266 0x62419283230cb6 0x199c02b8ceb1576) (w 0xb40b482ad0cea 0x39dc38e824480af 0x19d47148871182a 0x21c46ae418d855a)) (q (w 0x634191865b1a9a 0x5d4355418d8cea 0x326469e85010a82 0x196c12d86430cfa) (w 0x1484291818d092a 0x19d4335816900ae 0x7342bb4057805a 0x1e3c3c68e3d11ba))) (q (q (w 0x5a6569868d0fc2 0x199c06a8b0501c5 0x35633484f1021e 0x30540b482e717bd) (w 0x44c08780d5014a 0x1404282893309e2 0x19d46078c9309e6 0x12c41c784b3055a)) (q (w 0x15c01686690a3e 0x43c0b08008814b 0x200c5b18ae081ab 0x147c33480e315a6) (w 0x184182818a81c7 0x1dc6f88e11105a 0x38c183841307e6 0x219433a866b0cce)))) (q (q (q (w 0x333433484b301aa 0x15c016851f014a 0x38c2c985c881c7 0x147c33484b3014a) (w 0x14fa052c02d00ae 0x2d6425c81750882 0x34f408982c70646 0x303c64985011266)) (q (w 0x19a425980d50cd6 0xc8c0c440e38a3e 0x33346758abb10ca 0x12cc06a80a501c6) (w 0x19a402b851f0962 0x66a016c02d0cea 0x19e4016817f0a3e 0x16142278586805b))) (q (q (w 0x112c223858280af 0x161c5b58582814b 0x16540c38e6e81ab 0x39bc69340e38b16) (w 0x44e2c281bb030e 0x16520b4c62d0e8d 0x189c008417f9ac6 0x90431641898f82)) (q (w 0x5fa0c5c5870b06 0x1fe40098011007e 0x237a0bfcb8b1b06 0x94c3eb418d977e) (w 0x23444828387115e 0x66e6b484b0832b 0x6fe2ab85591a05 0x340a0e6c3ad0961))))) (q (q (q (q (w 0x32fa0ffc0130022 0x2c0c45a420d8cea 0xea448f4245921a 0x9761d183d084b7) (w 0xfa15cc67505c1 0x13ac08780d506da 0xfc2c342c389d2 0x9ac6a3403d807a)) (q (w 0x39cc35342e1890e 0x17f42e285470b5a 0xda6121862c8687 0x3544fa89690b09) (w 0x1214243803c86df 0x12142438e6a870f 0xe8662b87548737 0xb321dac4470e8d))) (q (q (w 0x251c69d83b783c6 0x25ca1e8c2690a0e 0x2cca1f9c3f70c4a 0xe844aa441d80c6) (w 0x19d424c43a18222 0x39741438c4e8893 0x2a7c48688b511ae 0x13cc16889430bf2)) (q (w 0x322c1838b67092b 0x79418082e900f2 0x11241c38df100c2 0x189c4164301805a) (w 0x2e2c01e83f90026 0xc94180449986de 0xe1c03b849905d2 0xba2180c449005a)))) (q (q (q (w 0xfe441642e99a1a 0x37c00d44999062 0x330c00987791806 0x12642fc86271992) (w 0x3c30787f88943 0x39da25cc95516ce 0x12843138d5301de 0xba425c80bd0932)) (q (w 0x1dc6f8826500c2 0xb418085910892 0x3be2e880de80ef 0x1f14174cd8f1ced) (w 0x377c23f804901de 0x121424380790f02 0x11fc69687c681df 0x164403b8485090e))) (q (q (w 0x361a03bc02d0602 0x5fe6c1817f042a 0x43c27584950599 0x5fc183836f064a) (w 0x11240168df100c2 0x5fe03b81ed04d2 0x36b2180cd830311 0x9a4180836f021e)) (q (w 0x3454353449583da 0x3b2250ce7b0933 0x1242508c3f1cf2 0x5860ab8161060e) (w 0x22d446b8e5d189d 0xa1424c84a1921a 0x12542fc83070d06 0xc9408782cd05a2))))))) (q (q (q (q (q (q (w 0x9a40bf866906de 0x112403b830103da 0x8543fc417f805a 0x34840ab80111b0e) (w 0x8562c883011be2 0xb4440d85f902c1 0x540878325059a 0x112418081ed04d2)) (q (w 0x1dc0bf82150b22 0x189c2ca4161805a 0x11fc1d781610022 0x640bf8591042a) (w 0x1de0168077002a 0x58646f8b03114d 0x348c59584710976 0x856297817f8932))) (q (q (w 0xc0646b8313082d 0x237a24ac6a3159d 0x138647084b98bfa 0x1f843c78dcf0702) (w 0x147610a83010d1a 0x68410c8ba105a2 0x77c1198dc50bde 0x17e416882148a57)) (q (w 0x8622bbc02d0b0a 0x24cc0ef85770342 0x17bc0168585046e 0x6845d045778892) (w 0x4b429585ef0aee 0xdb41cf84f31266 0xe846b4803f0586 0x112401683870316)))) (q (q (q (w 0x13cc28e418b80ee 0xb4403b8dc50a6e 0x1644224841d04ca 0x55c6fa451d805a) (w 0x4aa004c00912ce 0x34840048b0101b2 0x12403b86730cfa 0x2628e802d0b22)) (q (w 0x5a40ef86770595 0x13c4275836d1266 0x39ac0d084490bde 0xdb459140d98742) (w 0x5a66cf84e90432 0x18e46e783810971 0x1f8c3dc87e10f1e 0xa3c5d744b98d12))) (q (q (w 0x12e469188d31162 0x8643f282470d92 0x5a427989330d12 0x36408782c51bea) (w 0x164428e80090602 0x62c0d085ef1b8a 0xb403b83a11cd6 0x43c06c40098892)) (q (w 0x39545d082f31bea 0x684735819b0012 0x1dc01685ef0742 0x1dc016839b0892) (w 0x36658b82c68013 0x79c6c3826906de 0x64356810f0022 0x62e636818c82d3))))) (q (q (q (q (w 0x1a240c6c7e10f1e 0x14dc18384f3082e 0x84c13282c71932 0x164433e81a500ca) (w 0x361c0f3819102d2 0x3714356810f0022 0x112403b802d1b32 0x5a600482690032)) (q (w 0x6542fe8acd11a5 0x1a2c3f08735032b 0x69c250819b8932 0x18b40898585060e) (w 0x9a458b8d8700fe 0x11246e282d1050a 0xb400480770d06 0xb1a109c1690cd2))) (q (q (w 0x6142c282c586d2 0x1612179c2690306 0x18b41668369830e 0xbcc6c3807f021e) (w 0x9a403b802d0426 0x63434542138012 0x1dc6e281910602 0xb410985910892)) (q (w 0x65424c418d85a2 0x69c0cd8300832b 0x18b4071858b060e 0xb440c68d8700fe) (w 0x11246e28269002a 0x84c2c883af00ee 0x11fc0048019005a 0xb142c5418d82d2)))) (q (q (q (w 0x6161348183030a 0x43c3168e5f0599 0x6340c28d8700fe 0xb41098591075e) (w 0x24134801900ee 0x38a0c6c16908fe 0x5403f83250c5a 0x6120cdc2690032)) (q (w 0xebc0cd8d87162e 0x11fc0c6867f0b22 0x2400c81690cd2 0x16ea004c02d00ee) (w 0x37c203bc1e50bca 0x163430d807713b6 0xdb40de858682d3 0x183c32c8623025a))) (q (q (w 0xb0c01e8e55041e 0x16341c381690742 0x2eda0c2c02d0012 0x63601680090b1a) (w 0xdbc0cdcc5f058d 0x77e2c6807f03be 0x77c096836d0319 0xe8401e8e55030a)) (q (w 0x242c68169070e 0x276c356412d805a 0x6422d8011021e 0x242c68169025a) (w 0x24cc2744009805a 0xfdc3128ce10e36 0x3774344412d87e6 0xddc2fc852f1b8a)))))) (q (q (q (q (q (w 0x1f41d483750b06 0x13a427884f30222 0x2438d812d014a 0x229a0b4c449005a) (w 0x373c0c58381033a 0x105c34487e10f1e 0xc1c27981859b8a 0x16442248b8b12aa)) (q (w 0x16412d8e6b005a 0x4b422481690bde 0x5a601680090e36 0x1ea40c6c04707ad) (w 0x160c222838d03bf 0x44403e83a906ea 0x29427484f10a02 0xed2109c71b005a))) (q (q (w 0x39ac08884f10896 0x84c2f7805904b6 0x20c224871b02d2 0x5a60168009025a) (w 0x652109c45f04b9 0x1f6c39a8995092a 0x85418086890fc2 0x84c16882159b8a)) (q (w 0xcac279846d15fe 0x15c05281a709d2 0x4b404180810892 0x240e681690032) (w 0x14a410a425b805a 0x8562f781a70306 0x2c5c16383070309 0x24cc0f18215031e)))) (q (q (q (w 0x5a4134812d09e6 0x99c2c88449039a 0x24041802d04b6 0x13a421f8536830b) (w 0x6160048185042b 0x1e3c6e783811a65 0xd0410c425b944e 0x14044998d3d13f6)) (q (w 0x2940c1818709d2 0x4b40b485ef00ae 0x61401680090892 0x227426288e0814b) (w 0x363c12d8e7a8307 0x11246e2808109e6 0x61400481cd025a 0xb405285910092))) (q (q (w 0x11a052c009042a 0x1a0c1ea853901d2 0x5fa0c2c3a308be 0x1a2c3ed8995092a) (w 0x1a2c3f08735032a 0x5fe1688dc50602 0xb3c57f84df030a 0x15c0d381870656)) (q (w 0x4b404180810892 0x9a400c802d0012 0x29423f866902d2 0x24cc1958df680af) (w 0x69c0bf8afe830b 0x139c50c806682ff 0xb1c16481e30216 0x112c2c5419584d2))))) (q (q (q (q (w 0x63c15f84ed088e 0xcac0bf8195162e 0x38d42c8847f04d2 0x4b402b85ef0032) (w 0x5a405281850892 0xb400480810106 0xe0449288c880af 0x37143f58de51362)) (q (w 0x6161f48a1882ff 0x65210acdf71265 0x65610a81851a7a 0x24cc26f8d3d076d) (w 0x62a10ac2690a02 0x19c0f182190322 0x1154123853902e6 0x1e3c3dc86370c72))) (q (q (w 0x34f435387ed0fde 0x62c2fe8a508317 0x17bc6e28e7b0306 0xc1c6c78215030a) (w 0x38d42f78049032a 0x11fc02b89db0b22 0x11240b48019014a 0xb4004812d0102)) (q (w 0x195c108896c80af 0x163431084630cbe 0x26016800900ae 0x20c03e832b1715) (w 0x242ac85570102 0x2a3c3bc4057805a 0x1f1440582010f6a 0x1ec03c801b0f86)))) (q (q (q (w 0x19b402b83a112b2 0x11246e285590aae 0x15e01680090aaa 0x12473e80bf15bd) (w 0x2554282846d0426 0x2040e6807d0222 0x164469740a5805a 0x1e46a6862d1a4e)) (q (w 0x2941d081bf00f6 0x155c337866d00ae 0xb400485550ab2 0xb4004866713e6) (w 0x161202bc5210013 0x2b3a052c239047a 0x161205fc7db132a 0x66a096c2370466))) (q (q (w 0x2fc1808ddb05a2 0x37d405280090a22 0x15c004852306de 0x3c01e4169805a) (w 0xfa0c2c5231b96 0x7ac2e082a307f2 0x6140b4818b8c4e 0x2429180d506de)) (q (w 0xb3a0b4c02d00ae 0x2fc34541958d9a 0x5fc56740bf8602 0x1644288817f8602) (w 0x5a6004802d02d2 0x6c2fc8c0301bd 0x330c6608cc90ef2 0x37e2918dcb001e)))))))) (q (q (q (q (q (q (q (w 0x13941fc87d108a5 0x1fe431381eb0b82 0x240b480df037f 0xbca06fc02d00ae) (w 0x361c0f381bf02ce 0x59e134836f0022 0x594732862d0225 0x9a40b3807f021e)) (q (w 0x440df817e82cf 0x37c0b385910a22 0x5a6016800900ae 0x43c0b28e6502fd) (w 0x37c0b3859102d2 0x15c0048511005a 0x16442fc80ee81bf 0xe1c41887c30036))) (q (q (w 0x121c2428057005a 0xebc59b40ef81be 0xdbc121859102cf 0x5a600881e7059e) (w 0x39940c3862d185d 0x5a403f8165059e 0x121423f84e301de 0x2401680df0ce2)) (q (w 0xfb427740df80ae 0x140c5418d3b025e 0xb846a38e6b0cea 0x148c33a8963005a) (w 0x39aa077c0df0012 0x19d4077848512c6 0x3be01680df05c2 0x18b40898c0b01c5)))) (q (q (q (w 0x5a403f81651cca 0x9a46cc8af509c6 0x19d417080ef0032 0x24016805701be) (w 0x1134228858280af 0x19fc182896081bf 0x294096865917da 0x37c1b780130c46)) (q (w 0x29415140e38b1a 0xdbc071803d001e 0x148c2c680df0572 0xf601680570012) (w 0x38e1b7818b1a4d 0x38a077c31311ad 0xf430d86cb0a46 0x2402b858d01be))) (q (q (w 0x148c008403d805a 0x163406f803d08b6 0xf6004802d00ae 0x376c3ed8b1f14a1) (w 0x1444168886f1cf6 0x66c004803d0f52 0x35401f8d69073e 0xdbc6fa80a50546)) (q (w 0x15e016800901be 0x15c13480d91b0d 0x37c1b78df5014a 0x136a02bc02d0012) (w 0xe4c1ba84e507da 0x26f42db40d98646 0x363c0c18355048e 0x12428886730cfa))))) (q (q (q (q (w 0x147c02b8dc50b22 0x242908df50646 0x2942071c03d005a 0xd4c0c18247137a) (w 0x14cc071812f1b1e 0x13bc08580670852 0x12428880d906da 0x17bc02c8dc50b22)) (q (w 0x37d4191851f00ae 0xf401680090a42 0xe4c15140599266 0x2e8402c8e6b075e) (w 0x147c2908df50646 0x17bc2c8803d0012 0x16601680570342 0x37d46c38b171931))) (q (q (w 0x366433e852104d2 0xf4004805904d2 0x5a202bc02d00ae 0x11fc2718e6b0a42) (w 0x15c3388485090e 0x1d1a02bc009005a 0x37d46f483d1089a 0x1a5c106832309ba)) (q (w 0xf4004802d00ae 0x14840c5818480af 0x14841b780d50312 0x6fc02482e880b3) (w 0x147c29080590b22 0xf402b802d1526 0xe417440d98012 0x1640b485911bbe)))) (q (q (q (w 0x1214338802d0a42 0x364271847f090e 0x148c01e800900ae 0x14cc36140578012) (w 0x188c12f8a471616 0x164008818480b3 0x116c008405981be 0x163402c803c81b3)) (q (w 0xf6016800900ae 0x1fc03c826b0329 0x24291803c80af 0xf4333867e807b) (w 0x6c1c487c480b3 0x15642ab89591a3e 0x34ec4af8c4081c7 0x371405f41138a06))) (q (q (w 0x199c28882d10226 0x24016803d0aaa 0x38c088800f12ce 0xb401e866f0a22) (w 0x2f6a05fc0090a42 0x31143e340e38e6a 0x2ba089c5590aae 0x44c088800f0766)) (q (w 0x16440248d8f01ae 0x2428f852100b2 0xb401e866f0cda 0x163402c40bf817e) (w 0x15a02cc02d017e 0x155402c810f02ca 0x2401e85570ab2 0x189c2e04009805a)))))) (q (q (q (q (q (w 0x23041c08d7c807b 0x22fa02bcdab1172 0xb9c6ce40599c7e 0x241c2e5890e817f) (w 0x3e619480f881af 0x44e1a8830306a9 0x230a097c667149d 0x32ea0b4c90d05be)) (q (w 0x240a0bfc66b0cce 0x291443141859402 0x1a7407c86988313 0x228c66d8c6881f3) (w 0x65612981aa8317 0x22e20cdc2d5127d 0xe0447141a1974e 0x6860d088c08357))) (q (q (w 0xad20dfc1870379 0x7fa100c10302fa 0x28b413e41ff801e 0x303419c420d8ece) (w 0x207a109c253035a 0x443df42158bae 0x31aa10cc013001e 0x85c1a942378026)) (q (w 0x210432c425b8422 0x17f44f6425d8bca 0x50c0a0827e84cf 0x50e2fe8bfa8283) (w 0x1f92151c7350245 0xc4c52f81230912 0x33c6b342b585ce 0x1114228853e8573)))) (q (q (q (w 0x11cc23888e6857f 0xb165e88b1c8587 0x279a16ac2e71861 0xb8634d869905f2) (w 0x17a44f342e98cea 0x174c64a42f38d3a 0xc0e13483b68603 0x288418980e30fd9)) (q (w 0x2ecc66882c88683 0xe260968a46870f 0x353a1c6c4f711ad 0xc4c466439b8c42) (w 0xea61c088e48743 0xece47d85cb11e9 0xe6a1dac319078d 0xe6e1d78c070106))) (q (q (w 0xede18382c70769 0xb34163815d0825 0x155c1b38bb6878f 0x66e16b819a87a3) (w 0x2e9216bcb1b18b5 0x16b21f4c689122a 0x1a021f6c3df0c1a 0x4dc0bb43f38cea)) (q (w 0x35420bbc5370a7e 0x10a65e68bd901a2 0x3122222cd1b0b0d 0xb9461d82750a92) (w 0x1e3c39486e505c6 0x21fc3f68c4d0352 0x94c0ce83131442 0x58c25a4447852e))))) (q (q (q (q (w 0x19a4224c0df01aa 0x2d74229cb830cce 0x35222dc3a50b22 0xea06ac4af02c6) (w 0xee06880cf01b2 0xd0206cc13b0a1d 0x34721a0c0c10a22 0x2f72244c06103ca)) (q (w 0x4c007803f0072 0x130c3d644958022 0x86224aca8b092a 0x8662fc860b1492) (w 0x256a24cc46b07a5 0x29543bc80630432 0x12642888cc50716 0x1eb451588350b1e))) (q (q (w 0x125425e84c31a9a 0x3c01f803910ca 0x86654580110026 0x32ba24acdbf1515) (w 0xa144ec80f302ea 0x202c35289ed0fda 0x20d428884c70f12 0x2a2c10c801b092a)) (q (w 0x44007803910ca 0x19a434042198026 0x3c00882191486 0x111c3bc44958026) (w 0x14443a581a3005e 0x44521883508de 0x331224cc013001e 0x1a944c087ed183e)))) (q (q (q (w 0xa943c484c50f5a 0x2a4440584991986 0x11bc41a851110ca 0x3c00882191486) (w 0x27c224ac4950026 0xbc1528cc3044a 0x44007874b0346 0x2d5434085450026)) (q (w 0x1de43c485450702 0x27cc3d68cc5098a 0x144424a823713ca 0x290c2378669106a) (w 0x4c00780110432 0x68e2c98bdc805f 0xfc25d83d50f59 0x3c0178d4d0072))) (q (q (w 0x1c2a11bc0110026 0x6c42a281c70d7e 0x164466283d5833a 0x330c3bc8253046e) (w 0x12fc3c48285054a 0x12ec3d681a30036 0xfc10c802f1a9a 0x4400780130072)) (q (w 0x353425f87890266 0x4c0078039005e 0x67416b400f8022 0xc4c14382d48023) (w 0x6e239855e8027 0x1a82017c94505e5 0xa6c09140399256 0xbe01782e0807f))))))) (q (q (q (q (q (q (w 0x283430a84390af9 0x49410280c68267 0x237a063c27504e2 0x1e400742198b8a) (w 0x224a03cc07d00f6 0x20c195407b8702 0xdcc23183fa80fb 0x8de2de89430cba)) (q (w 0xb5633a86490cfd 0x5b4095815517dd 0x19d43ff8c110a7e 0xbce2ad855d00f2) (w 0xb4417980b11405 0x187430f82d5001e 0x279c107820b046e 0x142c28685030d36))) (q (q (w 0xbce2f086751922 0x5c00c83711325 0xa1417985bf07f6 0x83c10582370c3a) (w 0x1434281869b13ce 0x178433a8c910a16 0xdc626288b885e7 0x26b416a81550a7d)) (q (w 0x140c23782c30a4e 0x187c30e800f05e6 0x1a6c107820b046e 0x142c28689e70a06) (w 0x8de33a8c910bc2 0xb5646687f31155 0xbce34e850d1571 0x19d43ff80db00a5)))) (q (q (q (w 0x12562c6800286e7 0x8be352822f0d51 0x11cc070c0e118b1 0x29a224cc8d7071a) (w 0x12862fc8587034e 0x2d7a25cc2070125 0x6041b1840503f2 0xacc15884d10d1e)) (q (w 0x6063a0877f0fc2 0x292a0fcc5551055 0x144c47d43638746 0x188c310800e880b) (w 0x34f4192835289b7 0x178c234865689bb 0x138e2d9858289bf 0x1e2272c5fd1215))) (q (q (w 0x238a273c487090a 0x13c66b2889f098a 0x8ec28ec325001d 0x189c00745299a26) (w 0xc94163452b8c4a 0x106c68884e28a5f 0xf3400744e38aaa 0x15762e2898e879b)) (q (w 0x12c22bbc5fd1135 0x12c206ac4b501aa 0x155c1d584498892 0x153e2a78b7c8afb) (w 0xe1a2c3c1ed14c1 0x106468843879602 0x16de300892c8b6b 0xb34163815d0655))))) (q (q (q (q (w 0x239411488dc82bb 0xb9c64245bd91c2 0x120c24080788b93 0x17965a98a208baf) (w 0x16ec2e0841b07f5 0x19b4240847f0bdf 0x17de3128b2e8beb 0x16fe2dd844b0b7d)) (q (w 0x252a306cbc104f9 0x24fa314c8770e62 0x18a21bdc6b506f6 0x20403e462d8512) (w 0x180c217863680fb 0x187430f800e885f 0x9ae13580788c07 0xd441ab82350125))) (q (q (w 0x187e02083d28127 0x22ba222c4450b05 0x18be45888a318fe 0x342a327c975115d) (w 0x22b232dc6a90a22 0x172c457465f8452 0xb4407b82ca8cdf 0x26c43ac868d09a6)) (q (w 0x18c09b8d008cef 0x131444646839a42 0x145c0f946ab914e 0x76438c876300e6) (w 0x114406a41f3886a 0x3562c883a51246 0x8ce12082330cb1 0x9063948c1f00b1)))) (q (q (q (w 0x10d6474851311e5 0x1e2356c3191bc1 0xc3445e40af815e 0x131444b46c3919a) (w 0x163401646cd91b6 0x350c46e46ed95b6 0x1c6e45c88a71192 0x232c4548d4311d1)) (q (w 0x12ec38d47319176 0x1bb416187310b26 0x19d459f8adb0b1a 0x27bc546869a8e8f) (w 0x31d431487330b86 0x67414481b10626 0x18a645388c911ba 0x35dc1dec3bd1315))) (q (q (w 0x15140d88a6f033a 0x1e74387873313d2 0x8dc340474b8e6e 0xc4c357860b115e) (w 0x1fb42a286750e96 0xef40e547558e6a 0x6c4537819d0512 0x1ccc4f48545114a)) (q (w 0x72e39b879d0e1e 0x16342c986290eaa 0x12d21dec67515b6 0x1fb4237878d19f6) (w 0x22bc30586ad19ee 0x2cfc34088a3046e 0xc4c5ed894b0182 0x182e14387470cea)))))) (q (q (q (q (q (w 0x182a356c675167d 0x27c2305c3bd0a8a 0x6c41448cbd0702 0x182c41d8869114a) (w 0x164c3148687077a 0xef633a8adb0b1a 0x1aec15386f31bf9 0x127469a8bdb0d02)) (q (w 0x270c45f42a78626 0xef446788ad0d5a 0x19721decadb0b1a 0x11cc455460b8c06) (w 0x1d1e23988da8d77 0x1b323aac47311e5 0x11cc56d85930dda 0xa3c3a58c748ec7))) (q (q (w 0x1d8c5ab88cd0ef3 0x1d1c3aa84730362 0x164c2c686750d76 0x1de23a3c6ed15b6) (w 0x23cc46687638362 0xf841b247799156 0x51c11b885b0722 0x9f4726868105a6)) (q (w 0x1b9c39d8743167e 0x218c28a83130cca 0x19d434387631002 0xe042c687470b26) (w 0xef456d82870a8a 0x2b6c2c686ed0ef2 0x72c65e89f0828f 0x22941c081b10512)))) (q (q (q (w 0x1a1c0a3883b10d2 0x152407f82a6828f 0x1c944cd82b3125e 0x90402c82d30e82) (w 0x1ab40ce85171c9a 0x233c4568e670702 0x1a1c0a388191096 0x1de41de87470cea)) (q (w 0x16656d858d0dda 0x16459f85130e61 0x163433a83bd0ef2 0x1663a386ed15b6) (w 0x18a20a3c4c51131 0x164c02c858d0cea 0x142c4c2405995b6 0x51e0a388dc8397))) (q (q (w 0x1aaa11bcbcf00b1 0xfcc14283191296 0x1e645e58237028e 0x2cfc3ff8b3b0e66) (w 0x164c2c6867500b2 0x183202cc74715b6 0xf7c69c42378632 0x4d46af853a854f)) (q (w 0x19d402c89e70d3a 0x236c02188aa86cb 0x12da021c89711e6 0x17d21c8c3ad01a6) (w 0x3a1dec5d703d2 0x2041c843df8486 0x14e33480528723 0xb1a314c4c5114d))))) (q (q (q (q (w 0x79c19182cf1a4a 0x5bc2938d2083cf 0x20f40d046ad8102 0x31640c187e10f1e) (w 0x371473d86ab0d9a 0x3c1de81e70343 0x19c425b83910b02 0x120c069847f0bae)) (q (w 0x79c31381a08b03 0x12a4292800f0b2a 0x19c433685990b02 0x11fc24184810bae) (w 0x19a434082850cfe 0x29020d0c0530d5a 0x160633481a5162e 0x279c69083490d39))) (q (q (w 0x63c1c981dd0952 0x19a4336800f0376 0x6ee35685d70ce2 0x16040dd85250721) (w 0x19fc24181a10b32 0x68602986690d02 0x5cc28784270cb9 0x14fc29b844f069a)) (q (w 0x149423180d3096e 0x6ee23f84830102 0x11a432a80d91479 0x32940aa853b0a7e) (w 0x19fc23f8483096e 0x38920aac0590cd2 0x18340d3818f03a2 0x1b945e587410632)))) (q (q (q (w 0xef459d8ad30f32 0x19c4237866d1672 0x2f2a0eec00f0bae 0x19943cc872f12fe) (w 0xfec3a28ad31676 0x7740c881a500ca 0x554293800f03ce 0x163473d81bb0762)) (q (w 0x1a0414281a100b2 0x11bc33480530cfe 0x120c24085d70ce2 0x131444d405388fe) (w 0x6861b8888e82ab 0x2d5a0ddc5d107d1 0x2a8a0eec0530cd2 0x79e14b892705ce))) (q (q (w 0xad21a4c3131899 0xd3627b82b5852e 0x20844298881121a 0xdc623f88f711a6) (w 0x21e44258d7b0569 0x27cc46789031032 0x17d21c8c47f0cd2 0x2bdc0f6807d078e)) (q (w 0x6741a482d1082e 0x94c18981e71bde 0xf1e14485d70ce2 0x13dc0ddc3810375) (w 0x232446688d707d3 0xe441b8847f078e 0x26543038de686e3 0x1f6c05a8a9f0e6a))))))))) (q (q (q (q (q (q (q (q (w 0x9c42183130fc2 0x13dc4f982e71162 0x22ac45688b5050e 0xdc441988a510c6) (w 0x36c23f8669093a 0x2e7a1b8c1dd00a6 0x1a744f380ad1c96 0xc62882d105e6)) (q (w 0x11fc02c86690626 0x2b63348681050a 0x1d042a48b5f15d5 0x2c6c3de85d50ba6) (w 0xbcc45b82d118ce 0x67458188d1005e 0x21a446488cd0702 0x11bc05688091076))) (q (q (w 0xa142eb817908fe 0x193a056c6690d02 0x228c174802f0b86 0x2b445388ab0006) (w 0x2b6334805908fe 0x24bc15889651599 0x1fcc58d87250e82 0x5e60ce88d319fa)) (q (w 0xbc2e189751209 0x16040bc88c305d2 0x348c45888f711c2 0x1643408285015a) (w 0x19a433681dd06e2 0x2b623f85d70ce2 0x18cc05685731c09 0x1d2c14041798cd2)))) (q (q (q (w 0x7760d882850182 0x143c032842716f5 0x113c29f853702e2 0x12dc1d884410106) (w 0x15cc23f848103ba 0x1d9c3998c7483bb 0xdc60d8857315a6 0x1f40ee87c10e35)) (q (w 0x15cc1b885d70a4a 0x12da0eec46f050a 0xec41de80d10a4e 0x15cc1b8848103ba) (w 0x260a0eec46f050a 0x774301864902da 0x776142846f06e2 0x15140ce855f13b9))) (q (q (w 0x11bc0ee88c90702 0x22d472088a483bb 0x774400883310c6 0x11bc334867f0d02) (w 0xd3445841dd80a6 0x20844298881121a 0x11fc0ee88f711a6 0x38120bcc0ad02f2)) (q (w 0x15cc334817900b2 0x14c3348b57015a 0x70611f81c082f3 0x234c4588ced1209) (w 0x85c34e41dd80b2 0x16433a841b0be6 0x156403c434d9952 0x19d407c43718aae))))) (q (q (q (q (w 0xec602c83918012 0xa0c2908b3902cd 0x19cc2428af510ba 0x121403c8adb0b22) (w 0x1a745608b170ce6 0xdc41d8836b0652 0xb40048675069a 0x1d04575416780b2)) (q (w 0x6742b542838dca 0x390c57587410f1e 0x2d7402b85430506 0x2b0407b86731c76) (w 0xb444c2895f09de 0xdac2e183290d3a 0x16401680090cea 0x1641c88167090e))) (q (q (w 0x1a0415280f880af 0x164004867500ae 0x3544fb40578a06 0xe9425089f681ab) (w 0x2d7405640f98b22 0x2c6a056c6690ae6 0x12d20b3c12305ce 0x38641d584b10682)) (q (w 0x234c0568e230507 0x6740b3890d0cea 0x348c44088531042 0xca645888d3050e) (w 0x59c2bf8adb1219 0xdc4067819d096a 0x214c41088b10652 0xa1c69180ad1102)))) (q (q (q (w 0x15fc60c432991a6 0x49c658434186e2 0x9cc0cb841115d2 0x2084138868b0d1a) (w 0xeec4f7888110a6 0x176c630434d9362 0x11cc62c849b0ece 0x241c088f709ee)) (q (w 0x1dc444088531042 0xbbc0b489b10776 0x238405689a5069a 0xca415283f3121a) (w 0x2c4168884282d3 0x13dc0ba884706a2 0x124152800911ee 0xc1c48688b10512))) (q (q (w 0xa941f98e2302d2 0x5a619488b10512 0x2f3406a80cf1a09 0x2b605681690b22) (w 0x1a12067c2e71549 0x67453e40d58b22 0x6742af8d9482d3 0xd3606a8a7a8653)) (q (w 0xdae05688ed054a 0x23b21b8c19d02cd 0x5a21a6c0ad069a 0x29ea1c8c4790a8e) (w 0x59c486867516ba 0xd3414288b1033a 0x20841b588d31a46 0x2b4476888110a6)))))) (q (q (q (q (q (w 0x74393824e815b 0x7c4fc401d852e 0x1b5c3d586d112ee 0x35da0b3c8811042) (w 0x1c3c1c7841f0c3e 0x1cac4be8d3b1952 0x299405d8ab91256 0x167c1c18167022e)) (q (w 0x151414b86750772 0x27c41bb890d033a 0x744408853055a 0x36c68381dd0362) (w 0x22c446980ad11fe 0xb447b401d921a 0x23dc27b8a0882cf 0xb9c14b819d005a))) (q (q (w 0x22c400e88d3015a 0x7761478370803b 0x33a127c2a31599 0xa2460440cf851e) (w 0x1b4400f88b10362 0x176c2ee84a50dae 0x1b9466f870b0fc2 0x151423984f70ece)) (q (w 0x22044108675121a 0x4cc12c401f8772 0x1fac0e38321035e 0x6c438587330f32) (w 0x36c00f8b568267 0x59c00e80ad11fe 0x1cd4014401d815a 0x214c4108a5f0fc2)))) (q (q (q (w 0x13dc23988ff1102 0x2b401688f7121a 0x9bc4bc401f91a6 0x1f843c589a5004e) (w 0x1514372855f0ece 0x23fc25d88ed02f2 0x23dc239801d11c2 0xa648680ad005a)) (q (w 0xd441688e85004d 0x23dc23988ff02ea 0xa9448680ad005a 0x7e00f8029060e) (w 0x19d4056801d1c09 0x9a4135401d803e 0xa600e886e803f 0x232a056c60100e9))) (q (q (w 0x6be28981678626 0x22746918b2711a5 0x214c440890d003a 0x7444e42699042) (w 0x9be1c688cc84d7 0x452069c01501a5 0x5c08a4015802a 0x5e00b80bc822b)) (q (w 0x1e204bc09700f1 0x43403c40bd8222 0x1e60848078821b 0x15f2084c96300ad) (w 0x15341f641118902 0xa6614c85c88547 0x10ba1a6c01907a1 0xa1c1a4436b8a8a))))) (q (q (q (q (w 0x93e143824e8693 0x3892109c28f0425 0x65c1bd40a38146 0xdc635b856b0ad2) (w 0x204a1bdc7070371 0x30142b643b199b6 0xc040c58ba90352 0x219c41b80c70baa)) (q (w 0x30ec3e9870f100a 0x2d41d8812513d2 0x19ec3e689ef04ea 0x336c33a88c5053e) (w 0x7f40cc40c7918e 0x2efc2a58ba9180a 0x2d4063856b174a 0x30ec13a8ce3024a))) (q (q (w 0x1f4c4f489ef0e1e 0x20dc33d83b10f9a 0xa7c66d880510ce 0x31e4638675118a) (w 0x9d2092c6630d7d 0x208c352418b816a 0x29a0d4c511095e 0x12407a854117fe)) (q (w 0xb6c06a81750a42 0x2312053c02d0cd2 0xc5435340f5897a 0x67c13843b18c12) (w 0x15ec72c43c785c6 0x149c06889e087a3 0x10466d870887db 0x10fc4518d8907a6)))) (q (q (q (w 0x352c1de81a714aa 0x27840608d530b16 0x15541f683a51246 0x1f2c4978280882f) (w 0x69c25a867b0182 0x189c2c583bd1b12 0x155420b8525001e 0x131c44783ed074a)) (q (w 0x10a413388c2877b 0x2cdc5778d890aae 0x17e415d4267874a 0xef4460426784ce) (w 0x3c28884ab04ce 0x131c44783ed0a4a 0x17e46c489ec84cf 0x99c5e685d7166e))) (q (q (w 0xe942888525001e 0x99e263888f07da 0x36242e285471501 0x2ce431181911186) (w 0x22da0c8c3a5166e 0xaee2fe8c8f1a16 0xaec46184db17b1 0x23040c8877d08be)) (q (w 0x250420b86710bae 0x223c1f682671246 0xf7c1a94191898e 0x2fd40b9845114a6) (w 0xaee3008a2e84cf 0x1d9a1dec4bf1175 0xdfa1efc4730a8e 0x231a20bc197024a))))))) (q (q (q (q (q (q (w 0xa946b98db307e6 0x22e466d8a9687e7 0x22f4239854507e6 0x16411288c687e7) (w 0x20dc4518e451186 0x22fc2a2880510ce 0x11cc45f83f3116e 0x231a1f9c02d117a)) (q (w 0x336c671441b95b6 0x11cc2a2855f0e4a 0x223c01688bf117a 0x1a4445143f387e6) (w 0x150c2c285f90d4e 0x48c24781a70dca 0xed41438013049e 0xfcc4028867106e))) (q (q (w 0x147c2584013865e 0x231a127c3a508fe 0xb62009cadb0026 0x4e00988b70f52) (w 0x13dc45e824f1176 0xb661f98adb118e 0x107e28f8e330a75 0xed414380e30245)) (q (w 0x27ac060841f116e 0x5e446384f7117a 0xb6400988bb15b6 0x13cc4028867106e) (w 0x85c1b2892a8027 0x23041798ae51952 0x79c463867514fe 0x682071c8a3116e)))) (q (q (q (w 0x3392091c67516ae 0x14dc3418265082a 0x13dc45e851f039a 0x5e40718123118e) (w 0xe042c688c309e6 0xfcc00985911172 0x58c221852c81c7 0x3cc2a08681014e)) (q (w 0x29e16d8175054a 0x230417982d10691 0x94c46386751606 0x68405388b703ce) (w 0x228c02480e31b56 0x16342c888c319b6 0x4e27983f30026 0x131445c845b0779))) (q (q (w 0x163434282a5111e 0x33c45140a787e6 0x22dc02c88c70026 0x79c45140a7814e) (w 0x29c46187a9116e 0x116c0d080cf8836 0x33c44783bd07e6 0x2d5c0dd80c6819f)) (q (w 0x230c00984c5111e 0x164445c88a3014e 0x84a071c0cf07e6 0x320463a8121098a) (w 0x1ee44ca86c90642 0x1f6c3f286c50e6a 0x328c66c87e10fc6 0x22e40098867106e))))) (q (q (q (q (w 0x22dc129828f0b22 0x230c1f980cf1146 0x48e07183b5014e 0x2f0c26284bb00b9) (w 0x20dc331849b0642 0x1cd43b9801310ce 0x26544e38b650ea2 0xbcc16883350e9a)) (q (w 0x230409180c7118e 0x164445c838114fe 0xa3c05388c304a6 0x22dc1f980cf1146) (w 0x15b2009c0e3076a 0x1d443c7801319b6 0x31c17982d1066a 0x29fc4608123118e))) (q (q (w 0x164445c8381076a 0x38c45b8253051e 0x230c1f980cf1146 0x136c5124013814e) (w 0x176333846b0712 0x29e45d801301e9 0x2312063c56518dd 0x114a067c013051a)) (q (w 0x3d605380e3874a 0xb72091c2e7004d 0x11cc48941a18026 0x231c2f388bd0377) (w 0x4c46285450342 0x3d606780f5117e 0x144425980c11785 0x1f2c4ca892f10aa)))) (q (q (q (w 0x33c07a88b7154e 0x29c3348013118a 0x10ec1988258819f 0x1c4413887fb038e) (w 0x336c2a28d291322 0x27bc4f488370c66 0x1f4c3ce870f0f9a 0x252c0d88281029a)) (q (w 0xa7c33d87cb125e 0x15cc2cb8013118a 0x326a067c0cf0026 0x33c45140f58a2e) (w 0x23140c880a6819f 0x29e06788bf0026 0x2f4201fc313007d 0x186c33381f904ba))) (q (q (w 0x5361468320819f 0x4c46280a710f5 0x283430a800a814f 0x2a40ad81148017) (w 0x2a40ad80148153 0x6462e5889a8153 0x237a0d0c2891169 0xa2433742178b96)) (q (w 0x172c47541a18342 0x21f41e888fc84b3 0x1b82143c5cb0bba 0xea16cc5cb0bba) (w 0x196201dc3ab075a 0xa5426d800f04be 0x172c47e429589b6 0x96625e825885bb)))))) (q (q (q (q (q (w 0x3a198c4c50321 0x37521b2c5250a4e 0xef62e5884d0b1e 0xc7c35386131ba9) (w 0xf944278bd687e7 0x134c1b084370b42 0x13ec54c811b09aa 0xef414a43618096)) (q (w 0xda214ac84d0b86 0x41416581f10ab2 0xc1c18c83cb1a7a 0x1f2c4ca83f314b2) (w 0x19c427887d0cf6 0x11ac23482610b96 0x170c32b86590342 0x1a1c2b9884d0c66))) (q (q (w 0xa5409e807f077a 0x193423484dc83e3 0xf2c288853f02de 0x1f2c4ca89290d4a) (w 0xda60b7884d0bf2 0xda41dec1a10cf5 0x7c6343829503e2 0x85c12c894117b1)) (q (w 0x2884288884d0986 0x396c35385f91cc6 0x7c47318dc103e2 0xb9c0d387d683e3) (w 0x199c7318e5b0b0a 0x21342c689f30f52 0xcc434381f101ae 0x91c32b846b042e)))) (q (q (q (w 0x21342c685c30cb2 0xa5634381f101ae 0x1a9c3f589b10245 0xcc614a85f90626) (w 0xecc19887a91cc5 0x7c406b884d0b1a 0x159c24d43318d0e 0x13dc23985a706d3)) (q (w 0x1ca43b9828b0172 0xc7c25282d88797 0x1fb435286a70a2a 0xcc40c883cb0fc2) (w 0x4f42fc85db0766 0x1a1c426829509b6 0x24a400480128663 0xa542fc81f101ae))) (q (q (w 0x19ba14ac3310d0e 0x19ba198c2950d22 0x1fb439481a11692 0x64214ac687052a) (w 0xcc473182950f52 0x21340f880d70b1a 0x26dc65b41f18d0e 0x1dd44a78da4852b)) (q (w 0x12442380b10936 0xe046b982a508e6 0x21341f383848663 0x96628f8258870b) (w 0x10dc16c81a106c1 0x8bc3b584d10292 0x26543ab86a50d52 0x11cc27b85db0d0e))))) (q (q (q (q (w 0xb643e583bc85b3 0x144434382590766 0x7c416e4259870a 0xdc518828685b3) (w 0xde0f88ad305b2 0x96612c84c70321 0x33ac32b8b410c61 0x85c2c9846b1472)) (q (w 0x170c0c88047098a 0x96406b81f1109a 0xcc410b41918d0e 0xecc27b884d1ae6) (w 0x96406b81f1005a 0x1c220c8c1910d0e 0x108c5624259833a 0x19ba143c06308d2))) (q (q (w 0x7c4569899b033a 0xe040c88e6305ce 0x6441488e6285bb 0xbac73143318cf6) (w 0xcc43e689b10322 0xce42fc837885d7 0xdc18b81290d4e 0x1a1c0d082eb0016)) (q (w 0xb640f88ad30b86 0x1e743e681911cc6 0x1b243e589950fa6 0x213423583310faa) (w 0xda094c2dd042e 0x2c1d980f50ef6 0x1e744ca81290156 0x1f343e987cb1362)))) (q (q (q (w 0x7c456986870662 0x644731867905b2 0x2ae123865c806f 0xb41d984730449) (w 0x21f44278ad31462 0x7c401b80d70b96 0xde0c88e630d0e 0x4a64538b771191)) (q (w 0x64654787e71259 0x383a051c0a31551 0xb1c00941a18486 0x38620f8c2d105be) (w 0x30a449242178aaa 0xc7c65c42258626 0x2694567863708b2 0x1e2c4f489950f6a))) (q (q (w 0xa0c46b42d985de 0x21fc24c88cc8507 0x162c2e183db034e 0x354c1c987f90b82) (w 0x144428f8527079a 0x287c1d584b1096a 0xb5a16ec2851c32 0x6742078a4d05b2)) (q (w 0x20ec4528bbb11a2 0x4a411288691012 0xa0c00e82dd1b8a 0x5e433f85990682) (w 0x4a112c681050a 0x2d5c11282838006 0xdd429283fe844b 0x38641d584b116a2)))))))) (q (q (q (q (q (q (w 0xb840848a05005e 0xb7624a801285b3 0x894702834105b2 0xd02112c1790cfe) (w 0x79c45642d98cda 0x255c4a542eb8452 0x181c28a89ec8663 0x16dc43589fc8683)) (q (w 0xdd61be856c86c3 0x32da1bcc61b0b75 0x149c70a438585be 0xef624084b1096a) (w 0x7721e5c675005d 0x212c43c88191cce 0x37ac48143cd919e 0xffe2c881c487e7))) (q (q (w 0x10344a787e318b1 0x37142fe88b111ee 0xfa446f441b9cd2 0x242447a8905115e) (w 0xa0a1ffc3ff0836 0xffe1ff841b8012 0x107e47084c504d5 0x229c46c82190721)) (q (w 0x86647088db11be 0x23ac4578513088d 0x213c40e887d11ea 0x107c1ff80570bfa) (w 0x2eec11281c50b22 0x131444d83ff0cea 0x164420f85fd11be 0xffc33a8b57038a)))) (q (q (q (w 0x17f446f84c51136 0xe460e28591083e 0x23d20aac15511bd 0x11cc20fc8f70bfa) (w 0xe461c883ff00ae 0x17f4457442395b6 0x1f843948ce2885f 0x24246e28689033a)) (q (w 0x10bc2fe85770846 0x20e414e88ae885f 0x23d400480131b8a 0x242405c842f09ee) (w 0x10be2fe85770846 0xe440f387a91775 0x22bc21784231212 0x131427043918bfa))) (q (q (w 0x71425f88ed08b6 0x35221c8c39104d6 0x175c2c18585075a 0xa1c1c544238cda) (w 0x11c0d183d906ce 0xd7a143c46b0b26 0x2532120c3b50482 0x9021afc065084e)) (q (w 0x1fc58c8d4f0bf2 0x90628882c30a5a 0x177c73282c502fd 0xe7429380af001e) (w 0x25340d28bed0482 0x36428780610262 0x39c02c802d1a22 0x29cc29f844d01ca))))) (q (q (q (q (w 0x279433586690cce 0x2fac074854106be 0x164c2358685050e 0x1845f6894c815f) (w 0x3c30d85230a1e 0xd7c05783891a9e 0x14fc22689e50cce 0x29cc5f580e90a82)) (q (w 0x164c342846b00b2 0xafc6a740af850e 0x12d429f82410106 0x68c06c80e501d2) (w 0x11b41a68367005a 0x11ac02c86690cd6 0x2bc2c98685050e 0x327c0d1408393ca))) (q (q (w 0x1a140418bc901d2 0x20e05782870b26 0x20c03284251299 0x20e2c9846b015e) (w 0x2be1ec8c9f07ad 0x150442383cf0091 0x83c033813b0272 0x5d41aa83511af2)) (q (w 0x38c2072c7a9054a 0x1741cf83d908da 0x35cc4f981df008e 0x1762c8808308d6) (w 0x1372073c6750ffd 0x3444d640e982de 0x68e2c681f88277 0x1ada0d2c1af0741)))) (q (q (q (w 0x6be631849b0136 0x6bc200837d07c9 0x181c0a489190ec2 0x1dcc35286a9045e) (w 0x1a243ed89950fc2 0x1a220d7c4d30ba2 0x83e11485d11af6 0x144c117c22911f5)) (q (w 0x1a9a120ca87086a 0x22f20d2c6a5034a 0xbc20c9c8ab0326 0x1b5c3a486d1032a) (w 0x2ea40cc41958db6 0xa7c0ca8acb03fa 0x1fe40074195833a 0x7f657789ea8333))) (q (q (w 0x143a143c4d70935 0x1fda030c06500c2 0x1964f788630512 0x9aa161c9b1184d) (w 0x27bc16f8927055e 0x27bc16a42af9362 0xb562aa8378858b 0xb7c01382c5005a)) (q (w 0xabc01b832f1362 0xc342e18e2503a2 0xabe39f89b1124a 0x27a40ce8b9304ed) (w 0x15143b386bb13de 0x2f9453342c585be 0x15242b18b5f03b6 0x27bc16f876706fe)))))) (q (q (w 0x176c2ee80650e7e 0x9c47942f18b96 0xb164d882df058a 0x23da1a6c385112d) (w 0xd343d4858d184e 0x721a6c9ef1362 0xd7e3d4858d184e 0x214c27b82f10d1d)) (w 0x26c416f84731042 0xb141a68c2717e2 0x2f19362 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1966139),(3,14942159955973048942596),(4,16711901371),(5,1720571877149917263),(6,11807303351597632258093),(7,13825851550),(8,563009331076202537),(9,16711630906),(10,981874339568910491),(11,13087506581),(13,27716763739),(14,136905305038960),(15,13020651699),(19,208915598630972),(20,136905305538672),(21,1400997),(22,16711991515),(23,139104597401787),(27,15704498285),(28,9335151508813493272732),(29,72846340961481333786484887),(30,8671010170415783207082),(31,126941823290525780845576196),(33,8486484168586524573732),(34,1513254010252525640),(35,1245321),(36,1638537),(41,1121514518876848280),(42,15089778950057228369924),(43,139104932937947),(44,16980582641),(45,11806208974138999431207),(46,136905372786889),(47,1387141674337361955),(48,138553297944749),(50,229256563482641),(51,13691617436),(57,14942214005766452543494),(58,1612349146651181097),(59,8892402629447102455981),(60,873801142919995547),(61,109961363890200),(62,13893107903),(65,136905372541120),(66,176480005750844),(71,25636356155),(72,136352864600151),(73,8855306453475109732512),(74,139104932593816),(75,13020446739),(81,563000535117422634),(82,1044962122311000235),(83,16443195450),(84,119857237680279),(85,1085498367919390769),(86,1612350795918622761),(87,1044949476451098760),(91,11363757330147246841881),(94,986394983572717723),(95,68725651283988),(98,170428060655641),(99,1387163117297377336),(102,10256777031044749778962),(103,74055598840513036239192235),(105,89620802109591),(106,136904701452472),(107,1135043461243666541),(108,1135028616763637949),(111,1044962122311393487),(112,37782916783066031587999818),(113,1103509467558502601),(114,9298280515572453556377),(115,139104932946113),(116,918840439406461087),(119,138551351017535),(122,210012828344351),(124,75264155684704446713413688),(132,1139547611298750651),(134,873801142920011931),(136,127558852731075),(137,76169447934720286024532124),(138,981891931754954907),(144,11806208975238511067165),(145,208915598630977),(146,229253744885796),(148,900825486979858504),(149,105563922063512),(150,1044962122311016623),(151,9039976580387846873251),(153,8437759724820096112087541150416902),(157,118211594150041),(160,170428060672031),(161,199019188805706),(162,53175285961234361156103573687935238173),(163,126457260212326),(166,210027525644319),(170,128656283467882),(174,7084396503850697474218),(176,1053952271551447112),(179,117660629778495),(180,59380205240361),(181,1297054836638056472),(187,999913479371735192),(188,136903627792584),(189,1441187619047669777),(191,74055377348943474150629534),(192,38365811911278547362642190542568020891131992653828),(193,131954818351216),(194,13209003790334295916614),(196,19864682513),(197,169328549068819),(198,1044949476249747608),(200,34156213174248283660886057),(201,131956026589274),(202,17879000309900521844904865505223543398335342331548489241116676),(204,8707921675710759395486),(205,118779765975004035110010884),(208,131405465510039),(209,1121528814138876070),(210,1720494918785826926),(212,115460939186895265759281303),(213,136352864600133),(215,3858199079306753881357870767482481529132728324),(220,10847144907794660253730),(221,66527030894648),(222,11678310562),(223,11678343335),(224,15436603559),(226,131957100691567),(229,139103053553853),(230,1040453574143393999),(237,777516413555760094552778883098),(238,37781330218932461910409220),(239,9187523498183606452417),(240,9039976582587138564269),(243,68727060570153),(244,1058459173606678686),(248,9187334330504501502013),(249,15786103801519406409080031750452805638),(250,1342130966160039973),(252,1085496718383702182),(253,210012828524606),(254,986406528914571417),(255,8191322758109472342174),(256,52177918696913520918079102287735914514),(260,12027664488512367419458),(262,1032535693296722424225302298680),(263,14020660529583824543857),(265,3568273052356039435875325288355337578727211014),(266,208915598811213),(267,73753146006656748663357627),(268,8855491117554519834696),(273,14463967762934093062150),(274,9187577558972260483225),(276,8389533799),(277,14094645568593279131684),(278,105565801291950),(279,1135026960448938074),(281,1085497268139057319),(283,441397847418929190),(288,76171182108824794016129119),(290,1135039055815073874),(292,69787005273050157903673820261415698436),(295,127008291610825),(298,11215908654132681343016),(299,11216124826914795126824),(300,252224121671434248),(301,1067459227310989472),(302,8892402629447505428653),(305,105564995961004),(306,1080978823360118984),(307,72241435226221363374456989),(308,1135044011402723440),(309,136905304703000),(310,169328549060628),(311,1135026965750456384),(317,3547433),(321,16712073402),(323,57496007535188843879516166207763333148),(330,53881573179417),(332,1387177409069219865),(337,13355929156956256428111),(339,17780270328602092265278209970992627716),(340,195717969240100),(343,1878137942200295483),(346,37782326356623241108307972),(348,71939609631197679930515607),(349,210014305050689),(350,1486237360290619461),(351,16040714400),(352,196819762864175),(353,229256563925051),(354,1878127503081447483),(362,1085497268340842666),(363,563009331076202532),(364,1049465722005807257),(365,122060556214425),(366,136904835915962),(368,139104597409979),(372,139104932954299),(373,126452226728001),(376,126039704155264632807727163),(377,139104597401788),(384,14315182367881767813124),(385,846779545894019226),(386,1135037411111706780),(389,1414166021081915418),(391,562999987039379518),(397,210014304690223),(400,210027525111839),(403,12886466746),(404,441397847821615145),(408,1616848895236046889),(413,1441187618913452049),(416,544997683426353208),(417,62129588224062),(420,35738154827812),(423,1116998823212187824),(428,8191322758108666937497),(429,932356736383549611),(430,9334921800491271078058),(431,114857140382376106017136699),(432,508963388849315878),(433,8892402627248079364297),(434,14967038126),(436,12544276913064916590612),(437,13578415989046484197455),(439,8560329705973794463902),(440,7971868420185698236551158334275588),(441,139104932945945),(442,195719646961700),(445,14905428604010761609250),(447,27985068067),(451,9298023808744224604309),(452,8892375605650315149487),(454,1135012665455501376),(456,136905305702511),(457,1040455772025512107),(458,1612349146651091011),(459,1612345298024849487),(460,1085496718316355754),(461,596757225156450583332099997888),(464,119859653066815),(467,1720503715952590942),(468,138551887888453),(471,963883583378350274),(472,210014304739375),(473,1135035763588440154),(474,12886425663),(475,864794494494916671),(477,25502392365),(478,118210789138584),(479,169328549068829),(480,14352066847730554765318),(481,544996034964373545),(483,169329153212461),(485,139104932946107),(486,1035933475800924201),(488,4650225384835778486597034837215122237404790788),(490,56628607320105),(495,27985272923),(499,1085489569477435545),(500,563012081935786025),(502,1040449724912754841),(505,1135039062928752751),(506,8892402629444485013660),(511,9298280541413929984111),(514,1135026961187070039),(518,195721459228713),(519,8389484589),(521,131404525985950),(523,27984855075),(525,16712073435),(526,138552223989949),(527,1080992568060010586),(529,8781695141207319666846),(532,72846304045475188969119897),(537,25636249679),(546,1044962122311188642),(547,279802861660815670518015377412),(548,8560329705974398599366),(557,136904701567177),(560,169329421647908),(563,1139540462862434491),(580,9335124487216131694765),(584,202318529044497),(586,136904835915835),(593,231454781825065),(594,25502392349),(595,623979815249778179757571276954),(598,495452588020793385),(604,131953275027627),(619,7018411948854286449054533474811925),(621,132507192058014),(622,7527140879617729233055),(623,1085498367852478669),(625,8744815164409612288203),(626,1117024657037189227),(627,14698569890),(632,16644636824),(644,767553957406875633023348506628),(654,927847638929727662),(660,7600927858111322349730),(661,131407411994782),(663,7121289991998116544671),(664,8892199941622730186912),(679,229255087349827),(680,1612349146650714147),(681,28253708355),(686,4464621033075925188664),(687,27716763730),(696,23891640325),(700,4169459615997910065193),(701,229256563843149),(707,1058449279075770522),(722,14362288168),(723,169328549068825),(724,66524480471060),(728,59152897414923709469208707304750366724),(730,121510666264775),(734,1135039062929375304),(735,1062978719843999914),(739,13577366650333441122352),(747,14430134434),(748,208915598811181),(751,8892375593003649589406),(754,53882378666049),(758,9335137999663073337517),(759,71939757254718455763452074),(760,71939757254703061325463722),(763,8671010170416655884454),(765,13355951675504417628234),(769,132507192090782),(770,1914091971288031279),(773,8892393622246639665310),(775,15906611389),(788,13422100505),(789,23891632173),(790,59380540620841),(791,14094393464880009584680),(794,1135039062928982040),(801,616564265748123183981583212737),(813,1720489419818082366),(815,126452226727976),(818,28991832146),(827,8458235278461229534261077261115474),(843,1139547607875961019),(853,13423018024),(854,1080982121492258975),(856,14351864145614343290884),(857,846779546229620799),(858,14499438098204019703812),(859,1769969080590188548),(860,14647012050793696116740),(861,14630412328),(862,14794631044877875544068),(864,4612194985665668808784),(865,981890284366020671),(867,195719982514217),(868,3547457),(869,1085496718383702214),(870,119860190445658),(871,11474127041817504694308),(873,14315015698961427202052),(874,1751945887061426180),(875,14610163604140780027908),(876,14794640053176776130566),(877,14942204997467551956996),(878,28454961234),(879,14351918195407746891782),(880,579387977797812130688010534940),(881,14610172612439680614406),(882,28253634642),(883,28723396690),(884,15089787958356128956422),(885,3514715),(888,421968579764885573702909603804893692428294),(890,3186971),(891,3219739),(897,132506051117261),(898,14647174186978827886626),(902,3449129),(903,3481897),(905,3186987),(906,3219755),(907,29231214808626033813761762493379106538569716686866),(910,9039990092833245061295),(912,3285297),(916,3449141),(919,3547445),(922,3449143),(924,1414166021283471386),(925,3547447),(926,3383611),(927,3416379),(929,3547451),(938,126458467762259),(939,3383643),(940,3416411),(942,3514697),(943,3187019),(946,74962256307206961366515768),(947,27985199186),(952,3416405),(953,3449173),(955,3514709),(961,945813394018091088325082480646),(962,9039990093386020774063),(963,8191322758108130017435),(966,3449191),(967,3449189),(974,3481959),(975,3383659),(976,3416427),(978,3481963),(979,1139540462862344379),(980,136904768495769),(983,238048629973024),(985,139104932815041),(988,3481969),(989,170430141284377),(990,441392899683713065),(996,1085495069049020611),(999,563016481458847800),(1004,1071985919098699949),(1006,132505916776608),(1012,1441214007528087593),(1017,169329153237033),(1018,8892393622248183578826),(1019,1387177408666730537),(1020,1062978720179380399),(1023,139104597401793),(1027,1071985919434211494),(1031,14462675240287337824262),(1035,9335137998014611415233),(1043,138554169589859),(1046,76171182144862937689981130),(1047,1603450798711701540),(1052,563009331009093652),(1057,563000534983180308),(1058,8855509141299683270830),(1059,869295893421129864),(1060,981868287690989591),(1064,195720318378052),(1066,210019607330910),(1068,105565599539261),(1072,1040455772024987687),(1081,3080313),(1089,1612350796187099177),(1091,1053904441520455720),(1093,170428060786710),(1160,8892389112048935887009),(1163,1387175210046152740),(1164,14462598659850004201478),(1165,1582191371073917402547305542893572),(1168,138548666663033),(1169,1040453574143393993),(1170,208915598770241),(1171,208915598811201),(1172,25636487227),(1173,139104127639708),(1174,210014103625815),(1175,3383607),(1176,3088695),(1178,18776927656597554358921924727409786884),(1181,8781695141208057561250),(1182,169334991757371),(1183,14499483139698522718212),(1185,8781708649255677542556),(1187,139103053766828),(1189,1396172513494892585),(1191,3481957),(1192,59380205314116),(1193,7121289991998116454554),(1203,846779546229661850),(1204,131404995747998),(1208,1630365194897940522),(1209,1071985917487964323),(1211,195720318345252),(1212,195719647010852),(1213,3383655),(1214,3800470670433308672020),(1218,139101912703165),(1219,20669988869),(1220,1391646373744959530),(1221,195719982514212),(1222,136352327729215),(1223,4464621033075992297528),(1224,544996034964029478),(1226,3383679),(1227,3137913),(1228,544997684231520312),(1230,463908148772937748),(1231,66524211871764),(1232,139104396091548),(1233,132506050961568),(1234,1873615656579481656),(1236,170978420678697),(1238,118211594150038),(1239,169329153245220),(1240,3416445),(1241,208915598811228),(1243,20737441874),(1245,7181492265),(1247,117661166936150),(1248,25300811838),(1250,131954818097264),(1251,25636233278),(1252,134705074331798),(1253,68727597834305),(1254,230905831366748),(1255,27649843256),(1256,60480052412457),(1257,25703686200),(1258,66527835988030),(1259,132507057873052),(1260,3449209),(1264,1040453574143320214),(1266,136905574195401),(1267,16980353196),(1268,3416421),(1269,14698602646),(1270,66527836225592),(1271,3416373),(1272,37480500743609351833518086),(1273,136905574195431),(1274,113262516822174),(1278,196820165517350),(1279,196819494158374),(1280,196819964190790),(1281,441397847486038036),(1283,23891599365),(1287,23892639749),(1288,71939794188723605458084010),(1289,1414199006632304666),(1290,208915598811196),(1293,23958765630),(1297,34156102471254296716836886),(1300,71335294344894647226482863),(1303,25636487233),(1305,115463853794978558131003448),(1306,8892375605650315206863),(1307,118211393167510),(1308,1121528814205739183),(1309,1121502420356219016),(1310,869298093987979415),(1311,1387159818091331640),(1314,162731479343121),(1318,195720653922345),(1321,1004408832393609375),(1323,470968576149796767899684002923542193684484),(1324,7748157799204035661956604951134214),(1326,169328817668121),(1327,208915598639169),(1329,195720318304329),(1330,169329153212445),(1332,60477300736038),(1333,208915598762044),(1334,23891632205),(1336,1396151622572638230),(1338,59380205240388),(1340,15238762559017488269316),(1344,544994935116857380),(1345,139104597270716),(1346,62129319854121),(1347,1135039062929490006),(1348,210014305083486),(1350,169337474711588),(1354,23958667346),(1355,53881573285924),(1356,563016480049299512),(1357,563016481123303480),(1358,25569378398),(1362,563000534983180329),(1363,25233924161),(1364,208915598639163),(1365,1085497267535339696),(1367,1711436585461702748),(1368,20669866009),(1369,210014103412795),(1370,10403119255),(1371,127008492937411),(1375,1139540461050355891),(1377,1657393389933281360),(1380,66527702040617),(1382,170428664889382),(1384,3984802997685031608356),(1385,15705358435),(1387,486445388631834665),(1388,16712106041),(1389,16980582632),(1390,1396151622572638246),(1393,13577366650333441122384),(1394,112712828297402),(1395,544997684500004920),(1397,172627352576026),(1398,132506051117257),(1399,968380583385440407),(1400,1085498367650898096),(1403,1058450378654703779),(1406,169878304899094),(1408,1269909),(1409,62129588289577),(1411,1541621601013594069809542570573828),(1412,869299194305052829),(1414,1711436585461702716),(1415,1387159816480686109),(1416,170431751847983),(1418,9335110951675620638893),(1419,1548453),(1420,1004406083547447455),(1421,231451224637476),(1426,13577312605488510902349),(1428,1139544862318485692),(1429,8634040102377027911766),(1430,120960239280281),(1434,229255355883602),(1438,1085488469965807769),(1439,139104597450939),(1440,1044957722989633672),(1441,170432422985750),(1442,3137657),(1443,12885893177),(1445,126458199302230),(1446,1878127502812692562),(1447,27985240146),(1449,25703497810),(1451,136905573802137),(1453,14647124667723489001476),(1454,136905574113481),(1456,25233924137),(1458,210019607330926),(1460,170428262187030),(1462,231451224637481),(1463,13577312605486631624745),(1464,196819762864169),(1466,1387141124581597225),(1468,1747441190875791432),(1471,210014305083454),(1472,569483248557709473859642834972),(1474,170430141308959),(1475,111229366749794497649819756),(1476,25234505849),(1478,229255489929253),(1479,10200875029),(1480,196266583949332),(1482,12212032834112997130280),(1484,1657421977235603536),(1485,60477502087194),(1486,210014305083451),(1489,210014304608303),(1490,195720318058537),(1491,195720653922377),(1492,1751954682080706564),(1493,1297054836503805975),(1496,169328750559261),(1498,1711563579859771433),(1500,128657222557782),(1501,1080992566315180096),(1502,1080990367291924544),(1503,195720318099492),(1505,1396221450083827734),(1506,1414234197245542459),(1507,136355146301539),(1508,132505916743840),(1512,102266125508775),(1513,1769960285570908164),(1517,170428664889366),(1520,869298094524989593),(1521,3615931169354604281878),(1523,90069069184355891866329122),(1525,9187564030580252770440),(1526,138554371817629),(1528,136905372786872),(1529,8892393620597372362925),(1530,999920077515530397),(1531,14499546182396724600850),(1532,1270064574820999191),(1535,1080978823360110792),(1536,25569280082),(1538,170849024859902946555495235588),(1545,12765570287405265166362),(1547,1053954476615459010),(1550,210013029670971),(1552,1053947873505157184),(1553,14462634706242028232770),(1555,208915598811195),(1557,169328817545241),(1558,7464679435843839488376080238477352),(1561,1342132618984276011),(1562,68727597391913),(1563,72543777415646953178988704),(1564,855787295844188327),(1565,195720653676585),(1569,138551887888505),(1571,109964048670784),(1573,202317723713553),(1577,27716837458),(1578,195720318099497),(1580,208915598770267),(1582,122060556337185),(1586,136905574121529),(1588,89464679908407982143356964),(1590,195721459228708),(1593,93700901641088210332770345),(1594,170428664840230),(1595,210027525111855),(1597,74962256325246109491986630),(1600,1657386792527847503),(1601,138552827641980),(1603,25636511791),(1604,11437526296993122795542),(1607,8121073729),(1608,1139544862318485724),(1609,126457461932231),(1611,8191322758109472342169),(1612,7121289991998519263407),(1614,11216124833512066236456),(1619,860288694569083016),(1620,139104932954332),(1621,963883583378350243),(1622,10940022933),(1625,20804280358),(1626,208915598770235),(1627,20670021657),(1630,170428262187046),(1635,508942496182009897),(1637,138548666662999),(1638,1103503968926556361),(1639,9187347847901661626521),(1641,9039976582034362949807),(1642,195720318345284),(1647,563009333626634322),(1649,20669825049),(1652,6287802019077125185725624383307780),(1653,1121528813266215105),(1655,138554573168797),(1657,195720653889581),(1659,495449841389420606),(1660,495449841389420603),(1663,105564995961003),(1668,9335137999664952705217),(1669,122059750908057),(1671,1103508917198708943),(1672,119860459299015),(1675,71335294344902343740719266),(1676,495452590168326182),(1678,9335124487216131555484),(1680,1080985970185666720),(1681,131954281152575),(1685,31132902365895150459289604),(1688,544996032413917240),(1690,170428664717347),(1691,122060555935897),(1693,139101912670395),(1694,112163139592379),(1695,139104060408019),(1696,13959954525),(1698,1053959968133062742),(1706,14362935417),(1708,1085497266528575663),(1709,1139540462862434497),(1710,13423018071),(1712,8781690634858913095846),(1717,207265526013993),(1718,508967238213574697),(1721,1121528811856863385),(1727,62129588289604),(1728,105565935427742),(1731,8523323606392395554974),(1733,13893099706),(1735,9187442425141090525320),(1736,16644751512),(1737,1117024664687607916),(1739,8154402239017366552752),(1744,16644571193),(1748,1135035764393869423),(1754,206722548891769),(1755,60479716868158),(1756,1062978719843868847),(1757,563010433809350718),(1760,25703686209),(1761,963880284305956928),(1766,128653061988458),(1767,195728774103108),(1770,128656283213930),(1771,138552827412601),(1772,1720507014755860574),(1773,1711499815500619836),(1782,94909827262544455701856282),(1783,138554572750972),(1785,136355549495416),(1791,131957100331114),(1793,138552827412563),(1794,1121530463741853896),(1796,9187555037125228961966),(1798,128657222738026),(1806,8707921672961711890605),(1808,1720507014487474270),(1809,16107651184),(1810,1414199006632304682),(1811,1135039062929309760),(1813,1414199006430838810),(1814,8781713157804248031390),(1815,117660630065216),(1832,126458199482470),(1838,16912449573),(1840,131955757621360),(1848,1720507014756221022),(1853,138551888117884),(1857,109964048924736),(1860,1873615656579506238),(1863,999917328870367384),(1864,12886147129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2194786 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7c13987f7171d 0xd7c1788285069b 0xb1616289ef1362 0x1a1c162826f1551) (w 0x2292162c2af1362 0x163434282850fee 0x27bc4d88c2711a6 0xabe162802d055e)) (q (w 0xbc614282a50699 0x16341358c2b1161 0xb7c1788c270d0a 0xb1401689ef1362) (w 0x1bc081426b855e 0xa24145888c855f 0x2d6c0be8e2a858b 0x32ac0de42f18996))) (q (q (w 0x160c231846b025a 0x4b632b86590b0a 0xd3642b88251235 0x38921afc4bd11cd) (w 0xbc45c641f583ea 0xb7c3468cb50e7e 0xabc61942f19362 0x40c0a48e251426)) (q (w 0x1cfc24780b50ece 0x129416f868d196a 0x1c640ed84f71362 0xdfc35e86db0df6) (w 0x84032873f0776 0x1a340938cb50822 0xb7c13b89b105be 0x32d401b859f13de)))) (q (q (q (w 0x26c4346848f1362 0x49e4f782df04ee 0x19427d82f10dad 0xb7c34684110046) (w 0x49c4d88cb50406 0x1d9c4f78a3e855f 0xb7c3468cb50ac6 0xd9e14681271362)) (q (w 0xd9c4f78a5d113d 0x227c14582df04d6 0x7d2145c26b06ce 0x284081806f0292) (w 0x1bec39f8a6b03b6 0x8c36d87190d7a 0xb7c346841100ca 0x49c4d88cb50406))) (q (q (w 0x5d4183811280df 0x47458782b3050a 0xb7c34382ad022e 0x1d9a050c73f13de) (w 0x215c2b182f100de 0x8c03286d704d6 0x1a3420881270406 0x5f44d88cb505be)) (q (w 0x1a3405083191c4a 0x49c39f89b105be 0x1ba050c3670516 0x3894509817d0996) (w 0xb7c34681270e7e 0x410041139362 0xc3441d82af00de 0x1bec3b38113063a))))) (q (q (q (q (w 0x19439f86bd0ac6 0x104409382030046 0x28465a82df0d1a 0x8e4d884a51362) (w 0x1be0b785350c15 0x2912050cba304a9 0x44e33d87d30e1e 0x32a408ec20b13cd)) (q (w 0x19042fc85c30b76 0xbcc045808d1896 0x1c343db84911112 0x163444085550312) (w 0x2b64093c113110a 0x52414988848293 0xe3c4304127824e 0x1ed41e281c90c76))) (q (q (w 0x1e544f4875d04f6 0x17441c08ba50f26 0x674440886d1112 0x2342c685910cea) (w 0x44a0a4c08b010e 0x76e4428113853e 0x49e2aa81270292 0x4c43358953019d)) (q (w 0x26140338b290d3e 0x10fc20a8263001e 0x196432b825d0462 0x186c2f085bb0b72) (w 0x69c0fc41498aaa 0x806093814883eb 0x160c2dc89470b69 0x170c2fc84890d42)))) (q (q (q (w 0x1904625886705a2 0x1d4c3db87f30676 0x1c2c387870d13de 0x1554045808d0312) (w 0x21a433a82011102 0x49c089888501ce 0x44c442867518ca 0x49c0fc40e7824e)) (q (w 0x22c04381c88227 0x42c2714087833a 0xb341cc85bb13ae 0x21c385806510ce) (w 0x22242aa8113034e 0x44e093861b01ce 0x21c43380230e15 0xe641b681a7003e))) (q (q (w 0x39c44486cb03f2 0xa5c19941c9824e 0x250c18382f510d2 0x1943a988670be2) (w 0x22c044870b0e1e 0x7d4043406585a2 0x15540e4811300ca 0x186c0738889024e)) (q (w 0x7e405281be80cb 0x19603281270aaa 0x1edc38682891489 0x19444085d10c82) (w 0x39c444808b011a 0x21e189817a80cb 0x22c04685c50c79 0x1a437086330722)))))) (q (q (q (q (q (w 0x1b4027806b0096 0x21419d4089809a 0x21b2042c2e7052e 0x1ea402e885f098a) (w 0x128c3db40e78b1a 0x22041c8863d0227 0x21a4045808d01ce 0x19437085cb010a)) (q (w 0x13c035804b00d2 0x222042c04d00da 0x12c03486e10226 0x134036804f00d6) (w 0x222402c888100ca 0xef2032c1db010a 0x1c3452240858756 0x21e14780870ea2))) (q (q (w 0x1ddc24d80b1108d 0x12442f8793054a 0xee41c084c512f2 0x1945c08545033a) (w 0x134036804b009e 0x338a044c06900d6 0xa740c4870b13de 0x2244368d7310be)) (q (w 0x67443a847309ee 0x1940438869005a 0x1941148b80810f 0x134036804b009e) (w 0x21c440806900d6 0x1e342a28074810f 0x22043008c4b0f6e 0x2e04043888900b2)))) (q (q (q (w 0x1b4025804f00ca 0x76c034806b009a 0x13603c80668097 0x2d92025c04b10c5) (w 0x9ba027c1a50012 0x23c2032c9b3124e 0x16447c4069880a 0x163c0a4406b91ee)) (q (w 0x151c480890700db 0x205a03cc0590a8a 0xa2413840878a0e 0x11cc168855f0e4a) (w 0x18cc4c2808700d6 0x164459819d00f2 0x22cc3c586c680f3 0x21c03584730abe))) (q (q (w 0x24042a28633130a 0x22ca043c0590702 0x157c3c5856d033a 0x238c48083810a8a) (w 0x164319806b08e6 0x1784043869f0a06 0x3aa043c05911c6 0x3c44f8cad01a2)) (q (w 0xd2c26283af03de 0x19742c5825f068e 0x2f441f783eb082a 0xbdc4c282fd05fe) (w 0x12402c85bb11c6 0x186c2f085550b72 0x8e40de406d80da 0x34442c58089830e))))) (q (q (q (q (w 0x1b434f84190b76 0x15542f0861b0b72 0x1784036869f0a06 0x180c0b289a280db) (w 0x1bc235865d06a6 0x21c03c869f04c2 0x1a7c4f385e100da 0x1b42f0808700f2)) (q (w 0x1e603f815c80db 0x43408283ef00cd 0x96203fc1ed03ca 0xc401988330512) (w 0x14940e64031806a 0xd5c10880928067 0x21e2328b2c806b 0x26543ab8a89035d))) (q (q (w 0x174407086890fb6 0x12c01884f708e6 0x23611884b88117 0x2bac15b81f717cd) (w 0x27c04e87190ece 0xc8421e86f100e6 0x23c18c8b6918ee 0x12c018873f1252)) (q (w 0x12d42ac8aee811f 0x24e21483a50f92 0x1aa400781eb0d65 0x144429385251ce2) (w 0x209c1d4856c813b 0xf34481409f98da 0xad446440e1915a 0xc4472880d114e)))) (q (q (q (w 0xad447840e78096 0xc440888a91196 0x35cc04140eb8096 0x49e15280f08227) (w 0x526018804b14ad 0x24fa0b2c04b0da5 0x12c36b417b8096 0x1560258054830f)) (q (w 0x1ca0c4c04b0d79 0x1b62039c0310096 0x1ba20d2c0310096 0x1b7a0d7c0310096) (w 0x1b8a0dfc04b0062 0x24620e4c0310096 0x1ac20e6c0310096 0xc435c41db8062))) (q (q (w 0x7d601886b483df 0x1bc2003c031000d 0x16c20fbc0310096 0x1ada100c04b0062) (w 0xc436a420b8062 0x8c60188bd28423 0x88a12ac031101d 0x12c69542238062)) (q (w 0x12c01889f084b3 0xc402583c084c7 0x9ee0188ba884df 0xa2e025803114b1) (w 0x926018804b0491 0x24d2147c03114f1 0x1422149c0310096 0x12c58342978096))))))) (q (q (q (q (q (q (w 0xbc60258ce8855f 0x84e02580310425 0xbd60258031088d 0xbf6018804b1809) (w 0x606018804b0301 0x66a180c04b0601 0x12c0f9419b8096 0xc40ee41f38062)) (q (w 0xc41e841dd8096 0xc4099431d8096 0x12c01883708267 0x12c01882a68677) (w 0x12c01882b4854f 0xc40258782856b 0xc4025803e86cf 0x12c0188194807f))) (q (q (w 0x12e025834c8063 0x2a1c289824111ed 0x61c05981ee832b 0x26c44f78bb504ea) (w 0x592059c19d13d2 0x23416741db83b6 0x5d401a408d86aa 0xa244594035854a)) (q (w 0x13944834241851a 0xdc601b8688869b 0x34821a6c3910699 0x18e21bcc4b1075a) (w 0x6fc5bc43859746 0x8240618a228717 0x5ec0c3875b03de 0x8261988882830f)))) (q (q (q (w 0xa9e0ea81d3054d 0x1b321ccc5eb0d3d 0x116c1cec58d0f52 0x23d41c88d6c8757) (w 0x7321d7c6331156 0xe840ee43bd8c0e 0xe8646688ab102a 0x2ce14e854b0165)) (q (w 0xbdc01a8ce3112d 0x1e5439783af119a 0xf2c47a819d149a 0x1ac33a805905c2) (w 0xf8a01ac8ab0cf2 0x1c4c3af81d9000a 0xbbc125842d02ca 0x2c342e38ac30806))) (q (q (w 0x1ed44b88143155e 0x253c4f4879f0fc6 0x17f4526840f0f16 0x23ec15688ab102a) (w 0x1741ce4005806a 0x92c5b888f28497 0x23dc206878b12f6 0xd447d88ab000a)) (q (w 0x1449288cc800b 0x22ac206894f0fc6 0xd41d988f511f6 0x15ac2a480b2800b) (w 0x6743dd873313d2 0x1241928d8e8167 0x5d4152859106a2 0x239c05988970f52))))) (q (q (q (q (w 0x233411488f3102a 0xb5c17682ef03ce 0x67447b85d10512 0x2ce01a88fb1156) (w 0x5e44d289e9177d 0x155405980f911b6 0xa24002822911e6 0x22ac0ce88f70ba2)) (q (w 0x333a059c03511f6 0x43400740f982ea 0xb241d1839f014a 0x1644335844503e2) (w 0x2bdc07c86cd16ba 0xa2416b80b3060e 0x23cc2aa85d1033a 0x79c46680050452))) (q (q (w 0x22ac01a88fb11ee 0x163430d86588167 0x11a4074800e81f3 0xf52074c65d08c6) (w 0x4b2086c8ab0512 0x23cc2c685550756 0xe840748247021a 0x14059803511f6)) (q (w 0xd4c123810c86a3 0x186c192816f11e6 0xe8405980050c06 0x28421cec03511f6) (w 0xe741a8832303d6 0xd447d83a1000a 0xe760fc88f286a3 0xd4c1238651021a)))) (q (q (q (w 0x275c0b985311872 0xe84059800506a2 0x23ca086c03511f6 0xc1c316824b8496) (w 0xe841a885c3021a 0xd447d88ab0166 0xcf430180e88167 0x34f42f183250646)) (q (w 0xd541528042821b 0x1984301859302de 0x22ac0ce865d01f2 0x1a12021c5e308d2) (w 0x177409943518c96 0xa241388ad713de 0x1634479839f833a 0x10c1a3835109be))) (q (q (w 0x23ec4558633021a 0xcbc1688005006a 0xb5a002c0b31a7a 0x1447b85d10512) (w 0x22ac0ce803511f6 0x23ec1d080b305a2 0x18cc0c98005806a 0x22ac197839e806b)) (q (w 0xd403588fb05be 0x92c00280130cf2 0x772021c03511ee 0x23ec02188cd0d86) (w 0x19e440a803500d6 0x236a002c0051156 0x56c07940358986 0x6744cf404382a6)))))) (q (q (q (q (q (w 0x2ce24f8a0080d7 0x234a035c29f00d5 0x24bc178410d8522 0x54e3e687cb0a9e) (w 0x76a003c00706f5 0x7320adc0b50176 0x7d4611424b8e2a 0x93e127802c85af)) (q (w 0x15602280550ed9 0x15b2178c1a50e01 0x9bc0b2434784f6 0xdee10581cc86a3) (w 0x6b630481ad14d1 0x1514144823704c5 0x1423988b50362 0x8de1d48903005a))) (q (q (w 0x49a131c2f102d5 0x2da405888d70182 0x1cbc00982750fe6 0x23ec39987950012) (w 0x198c23981250ada 0x68a092c19d0512 0x1fa465e890d034e 0x1c944138751125e)) (q (w 0xb4c3f987bd1636 0x49e0ce828911ca 0xa9400984950d09 0x39ec009812711ae) (w 0x6a41bc4127846e 0x12ec39288f1132a 0x5d405880f304ea 0x67402488e5108e)))) (q (q (q (w 0x155415286810cd2 0x9d40608afc8347 0x211c0ba80b101e6 0x24240d181a7054a) (w 0x6741448237048a 0xea473d8049024a 0x8dc73d82a517e2 0x170c12380f88347)) (q (w 0x1c3c5d28827038e 0x1ccc39b89e90ece 0x3e60ce828918ea 0x24244138a95013d) (w 0x7e40d380f8813f 0x30ec0bd40f98b1a 0x5e44d281cd13d2 0x145c28a82e305ca))) (q (q (w 0xbd40d6834900d2 0x27c07c890d04a6 0x140d188d701de 0x67409281270012) (w 0xea441480490512 0x27e45a82371cf6 0x243441482f51169 0x1a603488d71c06)) (q (w 0x22d406a81b11205 0x35604f8069054a 0x3e604f85910f51 0x23c407c83611205) (w 0x354034890d000a 0x37ba034c8f11996 0x27a034c0690012 0xfcc4e840d588b6))))) (q (q (q (q (w 0x11cc45a80d51206 0x1a404f824f000a 0x3562928ccc80d3 0x177c67b871d1b51) (w 0x12cc4d68511001e 0x231c5ed80c1146e 0x320c3b382d30e66 0x151446b80ef052a)) (q (w 0xb400284731206 0x164c08988a108d6 0x1a404f89e50cd2 0x39741c7897c81f3) (w 0x2e407c81df116a 0x1514089846b1142 0x27c03485931206 0x44c22d8c8281f3))) (q (q (w 0x1a604f806901f2 0x23fc47e87551605 0x1ffc104809f915a 0x2d740168681050a) (w 0x50a07cc0590cea 0x4963cf855f099a 0x50c4b882c103e5 0x61c3d187991762)) (q (w 0x29b41be86e50ece 0x373c4bb81970d76 0x4943c587250c56 0x141dc85130a2a) (w 0xa1404f839115a6 0x19d45ae802d0d02 0x4962e2880100b2 0x7d406282a30399)))) (q (q (q (w 0x6dc0da87350f42 0x1fb43f5847b08fa 0x4943578cf71a32 0x3e4400888d0b8a) (w 0x27c1c88ad3000a 0x1a0414280950ffe 0x16433a8b5d005a 0x31425688ae818b)) (q (w 0x2543ff809f0722 0x2d740168681050a 0x2dc2062c0590cea 0x31448288b10662) (w 0xa1404a87ff013e 0x19d45ae802d0d02 0xc6400940c580b2 0x25406283070d2e))) (q (q (w 0x154415182d6812b 0x11f44bd879f1402 0x2c0c3c5847908f6 0x1a2062c5c5149a) (w 0x1aec3724095812a 0x151430086a70fda 0xb445288ad0626 0x27c2e1857881f3)) (q (w 0x4c1e582e90722 0x27e01680590006 0x23444f78a8d05e5 0x6c44fe80c50f32) (w 0x27c4048bbd119e 0x1a041428005033a 0x16401680f90cea 0x1a0404a82a5003a)))))))) (q (q (q (q (q (q (q (w 0x19d402c83b916ba 0x144c443409580d2 0x170c59581910702 0xf2c17483910432) (w 0x89456d800505ba 0x19d47028681054a 0x14ea04fc059003a 0x2b944958171186e)) (q (w 0x15c0848a831952 0x1a0415280590a06 0x3241bd40c58cea 0x2f0c30486070196) (w 0x2654497855f0d5e 0xb441da82710e4a 0x2c0c46882f30796 0x232c0ce84790a26))) (q (q (w 0x1404f8809114a 0x1a0414282a5018a 0x19d402c8225003a 0x2382062ce83013f) (w 0x19d43ff84c502c2 0x1ecc002847300b2 0x227403d8d7e81f3 0x16423980f91136)) (q (w 0x1433a87ff013e 0x1a404a80c50f66 0x5541ef87ea818b 0xe4400283130d4e) (w 0x27c02c83cb0012 0x3e60628069012a 0x14c18689ef1349 0x19d43408285013e)))) (q (q (q (w 0x2252029c09f127a 0x14c04f83731aba 0x125456d40538026 0x42623986e4813f) (w 0x2b4c092cab30fda 0xe4402b8005013e 0x254009805900a6 0x14e06280f900d2)) (q (w 0x22a02bc28f0ed1 0x4ca02cc2291032 0x2294144819d0ece 0x1a62a282e705da) (w 0xdc204ac6f70399 0x40204fc391153a 0x2232062c09b0232 0x8424d40f996da))) (q (q (w 0x26dc6714101804a 0x2274458819d0a8a 0x18d2093c8ff003a 0x1f845ab872919c6) (w 0x8a4070820f033a 0x1423981270cbe 0x4ce5ae86870012 0x11cc569803719bd)) (q (w 0x556004800509ee 0x382400788451479 0xb4455241619932 0x5844d6800e830f) (w 0x19da0b0c6851932 0x3c3f5832303d6 0x12cc4d68511013a 0x2400284f708e6))))) (q (q (q (q (w 0xb340f28528813b 0x27455a85870592 0xa240c38161054a 0x11cc0aa81270cbe) (w 0x199c004800509ee 0x4cc06a866b0cd2 0x208415a88b0813b 0x1a1c04e8e2705d6)) (q (w 0x276004800509ee 0x4cc04e859101c5 0x38e1898e88813b 0x2bc00784251471) (w 0x11c057c52717d6 0x164c06a808319d6 0x274089846b13ca 0x77c2268642813b))) (q (q (w 0x164c235805d19d6 0x5dc0238b4080bb 0x2f22040c46b0102 0x2c640ac841d01b2) (w 0x279433580090a5a 0x20608985930102 0x4ac09b8157094d 0x14dc29f817700c2)) (q (w 0x2794335805d0102 0x186004811308d6 0x12fc14c819d1151 0xb9c3f0872901f2) (w 0x144c045408194be 0x1dcc080868701d6 0x13dc23989b30fc2 0x22a40f388ca81b3)))) (q (q (q (w 0x1406c801c81d7 0x1a1c04e80610012 0xb24677830481f3 0x15541ed80f70b72) (w 0x134426983070bf2 0x144c0fd892d013e 0x1f6c4ca875701d6 0x13dc23986871366)) (q (w 0x234a075c009000a 0x3e406c8e910102 0x184004800509ee 0x162040c687013a) (w 0x1ea400e8591032a 0x2740308009000a 0x22a202cc0810d0e 0x22c28988951562))) (q (q (w 0x11cc3b987290202 0x13dc01489cd09ee 0x18402c8029800a 0xa0c3438009013a) (w 0x11c29280ae80b3 0x11ac0898ceb00ba 0x11e02c80830b26 0x2e405f84bf1195)) (q (w 0xc4c187405989ee 0x16602c88951122 0x26c40bc80e31d05 0x1a1c002806500b2) (w 0x1a1c134841b008e 0x2406c800480b3 0x9a402c82250506 0x1a3202cc0470d0e)))))) (q (q (q (q (q (w 0x17627b80691802 0x384002854508e6 0x18cc34389f3005a 0x27cc016405980b2) (w 0x27cc2a2814680c3 0x1d2040c04700d3 0x1aac0a38a070402 0x1e2c3ce873b0642)) (q (w 0x157c36e86650fda 0x27cc041c4a50dca 0x316401382050102 0x11c030800508e6) (w 0x1f840348108804f 0x1840028047004e 0x25c1054027858a 0xc7c2b880d304aa))) (q (q (w 0x36ec66f878f0966 0xffc36087e10a22 0x85c01b8371013e 0x1ab40c18599010a) (w 0x11cc27b81790cfe 0x4c00480050052 0x16402386870006 0x9e02c8b57004e)) (q (w 0xdc2c680cf05a9 0x309c65a8e230b86 0x24009802d004e 0x11c61586288053) (w 0x1ca4004801305be 0x56a02cc0290fc2 0x1862ee85db0a96 0x2e944bc82a904ee)))) (q (q (q (w 0x224c446807b033a 0x1e3c39480590ffa 0x4c16f80290fc2 0x182014c0470012) (w 0x2e9424d89790552 0x674080889300f6 0x2dc17682fc80b3 0x126c13682790316)) (q (w 0x67402c80b9053a 0x1dcc39481010d56 0x158424d40598f1e 0x1c94396855f0eee) (w 0x169c0ce862880c3 0x9d2034c0b900c2 0x1fd4041406180c2 0x2d426b827b07b6))) (q (q (w 0x5940ce86f500c2 0xb1403487fd111a 0x170c2e885db0306 0xeec5548c5906e2) (w 0x1643bf87e1094a 0xa4002847309ee 0xa60138667008e 0x1665d380e311a1)) (q (w 0x197c2de83e90009 0x740238687005a 0x10c04640698052 0x363c0ba82a5194e) (w 0x9c335828301d6 0xa400e80470092 0xb3c072404380d2 0x6844fa858a80f7))))) (q (q (q (q (w 0x12bc007839300f6 0xde40798b010a4a 0x1240ba86ad108e 0x2063c7805880f7) (w 0x13dc3f089b101ce 0x8ec00280650bde 0xc9c1958d610012 0x329c03e84131b02)) (q (w 0x10c03d801d0092 0x19a4335802900d2 0x1a1c02380270cce 0x1f844d8808080cb) (w 0x189c01b8ddb0252 0x7433480588103 0x11c09480430052 0x1f843c789b1004e))) (q (q (w 0x334c14140598d16 0x1ec040806500b2 0x1a402186670cd6 0x9c3348029003a) (w 0xda041c687008e 0x20404185c30b76 0x1a4021807b003a 0x11c33386690052)) (q (w 0x19ac03281f10d0e 0xdc02c4083804e 0x1ec6c3817f10b2 0x1a1c02386670cd6) (w 0x3c04182390056 0x10c09d80690066 0xae01386690052 0x4c1da84f70145)))) (q (q (q (w 0x3c44f58387000a 0x8e411e802b0572 0x1ec032808303a2 0x12433586670d0e) (w 0x1a4019800f008e 0x19a401480430276 0x7f42f7402b804e 0x17440408059025e)) (q (w 0x4441b780a503e2 0x3c01582a50cfa 0x1a4021813b0066 0x19a43338047003a) (w 0x7601480270cd6 0x2c41c388390025 0x12cc29985c301da 0xa1401d83890466))) (q (q (w 0x11241b7800f0b0a 0x28d426d87a90d0a 0x19ac33386870b1a 0x4ec00e80470092) (w 0xae01386690052 0x1a1c070854500b9 0x12451d803388e6 0xa400e8633008e)) (q (w 0xee015802d000a 0x8ec0c7801715dd 0xd5458b81390382 0x5e0ba825f17c2) (w 0x3c23185251a15 0xcc1528847002e 0xac01680050076 0x19ac33486670276))))))) (q (q (q (q (q (q (w 0x11c0248029004e 0x342a00bc01d0c66 0x329c0b183550caa 0x5d415280f31b1e) (w 0x33fc32e402b8f52 0xcc002403b8b76 0x5c0158633005a 0x11c0148049003a)) (q (w 0x6f400c839a805b 0x1200cc5850b06 0x9ac62c80130012 0x13c01b87eb1362) (w 0x12401585f90c36 0xa400e802d008e 0xedc13e4009802e 0x1f845f68735060a))) (q (q (w 0x7c41b6868b0b82 0x69c11f82390736 0x16142c180190b86 0x1a141428009025a) (w 0x5c015802d0b1a 0x19ac0148049003a 0x11c34380270cce 0x5e05c889a8013)) (q (w 0x2f2400cc5ed13cd 0x13d4268401d88d6 0x1cc391402787ba 0xae16187cc8053) (w 0x6c433d89311911 0x131c47c402d8542 0x50419b4033800a 0x1b243e5892f0622)))) (q (q (q (w 0x11cc59a40438faa 0x13e4d48c72808f 0x3a004c00900a5 0x1c84379405383d6) (w 0x307202cc0cd04ae 0x17645e87cb132a 0x47c111809b17ed 0x146c19a83370e72)) (q (w 0x265439f832f0d86 0x9cc3ea86c90f96 0x22f416987cd13de 0x17400288f90536) (w 0x1425e88f880bb 0x19ec3d787d480cb 0x1a600288f90536 0x1ee0028aa711f1))) (q (q (w 0x70c04c80dd00b1 0x29c4006833500b6 0x1b2448b827315ba 0x17402189ef125e) (w 0x1ec3e687cb0faa 0x23e414d80690612 0x10e16982ad000a 0x69422b85ff0ab9)) (q (w 0x1c5c08186fb0312 0x5f409f809b043a 0x1cfc40a82b10e72 0x10c19a800d122e) (w 0x1f344f78273023e 0x1ec3ea86c9066e 0xb4c00288f90536 0x10e03288e6801b))))) (q (q (q (q (w 0xcbc15686c30019 0x16638281c8801b 0x16e002828d11f1 0x1762a2800b0639) (w 0x196002867b11f1 0x298a034c17313ad 0x19ec3e689e9006e 0x151c00288f900b6)) (q (w 0x2061a2853e80f7 0x1447c89c116c1 0xc1c45580810a22 0x16ec10389e68103) (w 0x23ec479869f0aaa 0x170c2e88601083e 0x1f4c3dc86410c7e 0x1447c88f70cf6))) (q (q (w 0x30d445e4083848e 0x3c684832511f6 0x118c32a86531156 0x8d400288f90106) (w 0x2060408455067a 0x1447c845f0069 0x16141e4858a810b 0x1f2c497827d034e)) (q (w 0x23e447a85550cf6 0x17f42ae408b800a 0x1447c84550116 0x236191851c8117) (w 0x2664132808b11e5 0x22e00288f90c66 0x1447c846b0069 0x142c210869e812f)))) (q (q (q (w 0x22c04b88f68133 0x2545fc408b8132 0xc6c4e38b430232 0x26544978aeb0642) (w 0x19ec3e687cb0e7e 0x261423488f70b52 0x23445e808b05a2 0xc1c00288f9010a)) (q (w 0xcfc2858540810b 0x274c5bf408b930a 0x142c34f892b11ea 0x18e00288f900c6) (w 0x1a7c29e81731255 0x22f46888a32812b 0x2544f384890fb2 0x1aa447a85110aaa))) (q (q (w 0x18c4ca892f16fe 0x1447c899911e6 0x22c00288f9139e 0x1502031c085060e) (w 0x64045c9a102e6 0x21403188f70cba 0x21241b340638102 0xc845a18b1102ea)) (q (w 0x1a9c35485110a7a 0x13cc3e58995125e 0x19742e18a9b0cf6 0x18c47d8081060e) (w 0x2122040c00511f2 0xc845a183670cb6 0x265449786a70c12 0x1447c83070f96)))))) (q (q (q (q (q (w 0x20604088f700ca 0x10fc22e85551059 0x22f4353808d083e 0x1943e5802b132a) (w 0xc1c319899911e6 0x1447c806311f6 0x13041b340858102 0x1ccc3f5814d18ee)) (q (w 0x23446d88bd0046 0x21447b846308d6 0x23e403188fb0102 0x18e02d8307000a) (w 0x64c17b8083069d 0x1447c828d00c6 0x192040c63308aa 0x204117408580b6))) (q (q (w 0x18c0418352812f 0xb4402d84550c66 0x23ec3e689b10d16 0x45416540838102) (w 0x1f640f2843f07f6 0x10840cc409980ce 0x5cc0b7809908ba 0x174434582d10106)) (q (w 0x1f344d880630aaa 0x20447d802b117a 0x2b8a015c09711e6 0x1ee401588f5083e) (w 0x23ec22a86330fa6 0x263a015c0850102 0x2c941c2817b04aa 0x16c40a86a50d4e)))) (q (q (q (w 0x225a040c00511f2 0x5340df40338066 0x23e440a808382ca 0x2ed46164097800a) (w 0x10240a680730e46 0x2043038609012e 0x1447c832f0d12 0x13204bc9b113d2)) (q (w 0x1fc00783eb06b6 0x25a026c1eb03ca 0x1ee44ca892f0ba2 0x2143e687d30f96) (w 0x25e1778a1480ff 0x26c404b85d900fd 0xd7a03fc0850f9a 0x12244f3809506ca))) (q (q (w 0xac03182f719a6 0x1fc47d87ff0cce 0x18cc0c9800511f2 0x22ac6b5867a8057) (w 0xac47a800511f2 0x25e14f88aa8057 0x2682015c05b0055 0x26600c869f17ea)) (q (w 0x34246ad86551b2d 0x194c584409b88d2 0x27604c809b1342 0x17ac29e834b0cb9) (w 0x2744c2850b08d2 0x19741a58540813b 0x261428584690bd6 0x1a7a04fc02b11ee))))) (q (q (q (q (w 0xac47b80190116 0x194c1a9408b813e 0x27c045809b0a66 0x18c01588f7013a) (w 0xd2c6a08a988117 0x16c00288f90cba 0xac47b808b11f6 0x16c008409b85a2)) (q (w 0x170c455808b11f6 0x212008c2d10136 0x34f445e80230f9a 0xac47b801108d2) (w 0x23e2008c08b11f6 0x197204dc00516c2 0x1a612f853100d2 0x3c05b842b0105))) (q (q (w 0x20540ba816f112e 0x23e404588fb00b6 0x6c44794083800a 0x1a2204ec6570b1e) (w 0x170c2b58ba5018e 0xd4c12381c7013a 0x2ed41dd80690106 0x103445e88f50456)) (q (w 0x8c3878995125e 0x1f2c4f489b113de 0x67404d87cd0fa6 0x16c031846b1156) (w 0xac47b808b11f6 0x315445540698022 0x2143e689e90b86 0x162a041c06911b6)))) (q (q (q (w 0x134164801f06da 0x71c2aa81a70b72 0x91c455859b033a 0x2bdc00286570cba) (w 0x6c41ce404d9422 0x22ac0ce81c70112 0x7ac07482470caa 0x16c0418a11009a)) (q (w 0x22f43e9870f0022 0x1a404287cd0046 0x23ec031802b11ee 0x1ec47a40118116) (w 0x23ec03488db0022 0x130c47c40118116 0x14444f64023800a 0xa7c00885f907ce))) (q (q (w 0x23e401188db1156 0x99a011c033000a 0x17ac4d089850a1a 0x202015c6450c8e) (w 0x26542ec868b05de 0x1f4c3e589b10f72 0x23e454d867b0f9a 0x442fc805b000a)) (q (w 0x2dfa019c02311ee 0x24ac12d88f5060e 0x8c47b850d13ce 0x1f2c3dc8995170e) (w 0x23dc00885f90fa6 0x170c01988fb0046 0x88401480a0809b 0x18ac31c8c8102a2))))))))) (q (q (q (q (q (q (q (q (w 0x23d45268a8916fe 0x1ee44ca81731256 0x1f4c3e5804d13d2 0x442fc832f0f9a) (w 0xcc47d802311ee 0x25c03240298b86 0xa600288f90052 0x2c5470e844b0119)) (q (w 0x27a44f38a4d11ea 0x2afc3e6869f0cce 0x64c33d82f705c2 0x23e4008805b1156) (w 0xa401188f7000a 0xa403f88fa8053 0xaf2011c02311ee 0x18e41b58605172a))) (q (q (w 0x29342e28ae70b5a 0x1f4c3ce87b90f42 0x19ec3e689e919e6 0x144402d89ec8053) (w 0x23e400885f90046 0x27640424011800a 0xc4c28886a90fda 0xe82011c011119a)) (q (w 0x2a44b340338022 0x1a5406a84b303fe 0x239c44b817102da 0x12f4263853f0a6e) (w 0x19a4011800511f2 0x22f42358b3f0cd6 0xd400888cd001a 0x23e447b803311f6)))) (q (q (q (w 0x12244f34033800a 0x18cc20f8c8e806b 0x23e400888cd0066 0xbc47d4033800a) (w 0x22f44ec8815007e 0xa6c33d8033001a 0x1447c8011119a 0x30402180231392)) (q (w 0x19ec3e5892f04fe 0x44466829b0626 0x24a2002c00511f2 0x40fb400d84de) (w 0x572000c9c7011e 0xf740ed40119452 0x4c462402387c2 0x229452688d08027))) (q (q (w 0xce12581d8805f 0x98a01fcad319ed 0x48419c89c701ea 0x16b2021c7510fda) (w 0x1ec2026c5af054e 0x244477405b835e 0x54c5a640638012 0x1672032c7cd0ae6)) (q (w 0x2448040698012 0x1fe004889e80f7 0x238a040c00911dd 0x2448740838012) (w 0x22e004890a810b 0x241a047c0090555 0x2446a40918012 0x26e0048824812f))))) (q (q (q (q (w 0x31ea04ec0091165 0x246f9409f8012 0x28e0048d908143 0x37b2052c0090ec9) (w 0x246d040a98012 0x2de004898c815f 0x364a05fc00901ad 0x240d540c78012)) (q (w 0x34e00484f0819f 0x12a06bc009178d 0x24120404b8012 0x26004804e81b3) (w 0x272027c4ed0009 0x375404840dd851a 0x38e6eb808481c3 0x22a072ce2f012d))) (q (q (w 0x155401e40e7821a 0x3ae2aa85f6807b 0xbf2078c62106c5 0x14bc03c4025804a) (w 0x86010815a80f3 0xf1a013c473004d 0x17f46b640f38536 0x4062b8833a81f3)) (q (w 0x31da081c31f0359 0x11fc0024109851a 0x44e2738004821b 0x1208ac3f10009) (w 0xfdc002411987f2 0x49e2808004823f 0x12094c5030009 0x147c002412d8a0a)))) (q (q (q (w 0x4ce2908004825f 0x1209bc5230009 0x43c00241398a0e 0x42e0858004821f) (w 0x12083c1070009 0x13ac00240bd817a 0x4fe27480048277 0x52002c4ef0009)) (q (w 0x132428740158992 0x18e4205863e8283 0x2442e2808a828f 0x55661088d282a7) (w 0xadc0cd80fd0399 0x2bc13941578562 0x1a6409c898482b3 0x163c049415b8d36))) (q (q (w 0x57669d86a08127 0x4fa019c2270065 0x2f1409d41618226 0x5c607b813a82c7) (w 0x5943578515037d 0x3f407d85a303aa 0x80c2e682b30562 0x1fac3928741135e)) (q (w 0x35c3b3855f0dca 0xb4c18480910136 0x3ee2398013012e 0x1d045f18bf90151) (w 0x5942a984750dea 0xc2404d80bb0042 0x5c20bbc01305a6 0x1cf404080a9025e)))))) (q (q (q (q (q (w 0x9cc501872508e2 0x75c4c489ae8153 0x173c0548177032e 0x1a6433480d70b9a) (w 0x2442e180fb0252 0x25c16980af0612 0x24a2054c0bf0026 0x3ee37287ed0b46)) (q (w 0x46c07e800d02c9 0x26c07d82b70562 0x19943a185cf0b9a 0xc6423986e50fda) (w 0x33dc288813a801b 0xac457585a301ee 0x4ea07dc6650e86 0x11c4040812f0f0e))) (q (q (w 0x1a7c16882ff01f6 0x340ad81290cd2 0x2442e180d70632 0x305a006c0a90026) (w 0x3405f40a986da 0x8e01184d6801b 0x33dc25885130101 0xc1c4b48aab0bf2)) (q (w 0xd4c26e800f01d2 0xda467140e98a62 0x3a40ba807f0172 0x9842af876f0e4a) (w 0x13cc4f3850b0cd2 0x1a7c34d80d702a6 0x21423985c305ee 0x95a05cc00d006e)))) (q (q (q (w 0x3a61948333043e 0x34d4030818b0045 0x59437a8473033a 0x2742e685cf14ca) (w 0x26c2e1869f09e6 0x157c39280af055a 0x1d9c39986e70dd6 0x3a2011c09708e6)) (q (w 0xb44074ccb71756 0x5ec37f871f0046 0x1c946598bdb14ca 0x1d9c2af87330e9e) (w 0x2dc05785cd0b9e 0x24404d863301ae 0x3401b808508e6 0x8e0a980b9012e))) (q (q (w 0x95c0978c5d0665 0x34d423881b30102 0x24bc2af874f04fa 0x65c4d7872513de) (w 0x9f4074827e806f 0x157c3a887330e4a 0xdc10886e50ece 0x5940bd86ff0e3e)) (q (w 0x4bc25940378136 0x9fc23880c10102 0x2994392892f0abe 0xb4469d8469006e) (w 0x173c59f869f0cd2 0x54c09485c50b9a 0x2dc05780bf01ae 0x8c00685c3012e))))) (q (q (q (q (w 0x4a43d340378122 0x8c00685c3017e 0x4bc29d400d806e 0x118c099853c8047) (w 0x49c0968066806f 0x11ac116865c8173 0x3a605e813a817f 0x37207dc12902c1)) (q (w 0x279c2a040dd853e 0x49e2888dd88237 0x4fa096c115027d 0x16e20a9c11f0266) (w 0x65c0f9415b823e 0x18ac2d781431746 0x18e454489290ad6 0x1ed43f5878b0f4a))) (q (q (w 0x1d9c2af86dd14ea 0x32c064804a82c3 0x3c0f4803c8197 0x5c6094869e807b) (w 0x19a0bbc365192d 0x2ffa0bcc5b9022a 0x12c409f8539075a 0x1a24086812f09e6)) (q (w 0x18940ad417d98b2 0x18241de415b8aaa 0x175c088835882ff 0x57c01e418386ca) (w 0x45468b8005027e 0x156c2dc403d82b6 0xfd405e415b8232 0x4fa0adc10b02b6)))) (q (q (q (w 0xacc45d411f823e 0x61e0b4809c82bf 0x33e40094189801a 0x30745dd86a4831f) (w 0xc0c03c80148323 0xc34461401583c6 0xce019897080f3 0x4bc03e83fd027d)) (q (w 0x34ec0f18015058e 0x57a00ac067003e 0xb4c186855f099e 0x144c46588bb1772) (w 0x56c087860280fb 0x1a002c115000a 0x3f418540078a92 0x3a608980e882b7))) (q (q (w 0x17f464081510065 0x18a019ca8916fe 0x323c46441139aaa 0x57e4e285fd0986) (w 0x1e843dc89950065 0x1f4c3e5819f032e 0x2bc33d8a810f9a 0x57e0af8dd48327)) (q (w 0x4bc094810d027d 0x50c1ed8951027f 0x35c428878b0f3e 0x2440068113019e) (w 0x4fa089c15f0116 0x11c2fd815f87b6 0x16c30c40478f42 0xe40f0806680b7))))))) (q (q (q (q (q (q (w 0x42c0078d3b1256 0x4fc09d811f022a 0x3d40978129021a 0x25cc07d4039827a) (w 0x3a4085858681f7 0x45408c8d3b00ce 0x832074c12901f6 0x24ac0bc40fb80d2)) (q (w 0x5e61488320827b 0x24bc1b3847301f5 0x130c3e687cb11ba 0x17e4148849d0cf6) (w 0x190207dc6090c02 0xc040cac0450526 0x130c5b488b88333 0x24bc42a814f01b2))) (q (q (w 0x1f2c4ca85f90072 0x2a9c3e5899501f6 0x3ee4e281131aaa 0x4542d9866902b9) (w 0x3c087804f0276 0x3a2027c6270c4a 0x4a42aa804f0912 0x15602a863e829f)) (q (w 0x3a07dc0fb13a9 0x1894027815d826e 0x42c033404f8c4e 0x43409f813b022a) (w 0x3ea0cdc9e7025e 0x53a07dcc470626 0x46400f41a1825e 0x42c0f589670b82)))) (q (q (q (w 0x122409e800f05f6 0x53c02781370266 0x18a027c5550252 0x164659406381f6) (w 0x24bc4e383b101ea 0x1e3c0214059932a 0x2741298ba50206 0x10e0d0808b0b86)) (q (w 0x7b41a482d10021 0x60c129819d003e 0x1fe4034809d0222 0x36406984c50086) (w 0x33c0458083012e 0x44c2aa806301f6 0x22c663809c8023 0x44009809705a6))) (q (q (w 0x286c66a401181f6 0x38b2021c6010b86 0x2f400f82c70486 0xbe40f2810f001e) (w 0x4bc09d811f0232 0x4a4086813f0336 0x18042398db6803f 0x10c00f410f8a8a)) (q (w 0x4ec07b8b9b0026 0x43c094810d025e 0x44c008807b0c02 0x3ec067808b012e) (w 0x4607d80b700c6 0x323a021c7690331 0x323c0724063838a 0x23b45dc819281ef))))) (q (q (q (q (w 0xca07dc4bd11d6 0xdfc3dc89950c56 0x1f4c3e589e90f42 0x584045410f8f9a) (w 0xd3406b808108e2 0x3ee15680fb0122 0x44607d84bd0019 0x3ec0888d4511d9)) (q (w 0x94420b803281f7 0x27a42fe8639005e 0x8413a402f8f42 0x30ec1be854b0067) (w 0x373c0798ac9033a 0x265401788d1115e 0x1f2c4f489ef0f72 0x2e245a387cd0fa6))) (q (q (w 0x24407c809c805f 0xbe063802f012e 0x62c2b683bf0049 0x173c2a3819d082e) (w 0x27bc4f489051162 0xb6400b8274818f 0x8200bc5890b16 0x15b413a854b0a92)) (q (w 0x2dbc22a83d306ee 0x69c02080170bf2 0x94c0ce8c69039e 0x171445785d50ba6) (w 0x27bc3dc870f018e 0x2d1c3e687d313d2 0xbc00681551712 0x234a00bc2ad074a)))) (q (q (q (w 0xbe0e2808b191e 0x2b9c21983830715 0xec418b80af131e 0x2d140e280418d4e) (w 0x19ec239810e818f 0x31c46780af0052 0xaea014cad3038a 0x23f455387cb132a)) (q (w 0x1a9a014c02911a2 0x1faa063c1c5016e 0x24403d80c7008e 0xab41dc802f0052) (w 0xa600880fb002e 0xa40aa80630019 0x5e00880fb002e 0x398470685fd01ed))) (q (q (w 0x11c45a98ab28053 0xd3406b80810026 0xa600b8029012e 0x30431782a117c5) (w 0x144449189e108de 0xbe0e288c30322 0x1fb44ec80e70cf5 0xbe4828547005e)) (q (w 0xbc023c0af1a61 0x17f46ff402f9186 0x2d142e2804080c7 0x10601780630772) (w 0x18c02080471181 0x15c022402f805e 0x65c21887cb080e 0x263c33d89ed15ce)))))) (q (q (q (q (q (w 0x55405785471502 0x20245dd88d111a6 0x248a017c3b9005e 0x4940af4041821a) (w 0x35c009830d0686 0x25c048808b069a 0x4400b8029005e 0xa60dc8cb2802f)) (q (w 0x62c105837503e9 0x27bc1bf88a9033a 0x2bc33d87cd13d2 0x3d40bf84bd1022) (w 0x1804728804f08e6 0x5c55387cb132a 0x1d9a017cc8f1cc2 0xbc072404588e6))) (q (q (w 0x82c1ba804a805f 0x27a44f7837f0316 0x2dc0fd40478136 0x304c062849a8097) (w 0x1bdc021838309ea 0x1824303817f037e 0xb9405d81588087 0x25c04d83b90086)) (q (w 0x204289808b08e2 0x1d643f687290ee6 0x2e143f787b90fd6 0x2043f68735012e) (w 0x180403d804f0096 0x22c15680170022 0x1d9a021c02f0102 0x2ca025c54508e2)))) (q (q (q (w 0x12e352804b0f32 0x1ea02ac14700a9 0x5c496804f0096 0x1c1c0ce80288097) (w 0x25c0e68073008e 0x152014c37f0ae6 0x93409086390baa 0x11c40144047862a)) (q (w 0x2043f687350fd6 0x1ee43f886c9008e 0x26c04b808b0fde 0x20404b8b850772) (w 0x1a014c7ed0e6a 0x2b3417a85e50192 0x25c04d80b717b6 0x22c014807108e2))) (q (q (w 0x144c2b987ed0e6a 0x11c43f5837f015e 0x5c008804f0102 0xbc04080430096) (w 0xe541cb8296800f 0x1e34003807b0a8a 0x10c02587ed0e6a 0xbc04d80970102)) (q (w 0x62638000800f 0x1f343e5892f02f2 0x265c45d830d0cf6 0x1c25e82910cf6) (w 0x3704559402981ca 0xa407284bd1176 0x1c0504029800e 0x9643b340078052))))) (q (q (q (q (w 0x15cc084805a8053 0x12da017c0170b3e 0x27fc710838f0a22 0xb601681b10182) (w 0x10e19c8c9d066d 0x10c0b580510289 0x1c8c37e802d098e 0x23fc30b8073037e)) (q (w 0x24bc3648039005e 0x1f2c3ea879d132a 0x1c00b867b0fa6 0x7a016cd230bf2) (w 0x1a9a00fc19b0bd2 0x19ec3e589951a46 0x348c354402d805a 0xb43e58515132a))) (q (q (w 0x1c00b801f0cf6 0xe942aa8a32805b 0x9f41908028805f 0xbc47f85451042) (w 0x1f343e58995125e 0x26544e388c30cf6 0x19ec01687cb00f2 0x234c0088017000e)) (q (w 0x13d4143402d81ce 0x15c40ca84730706 0x17042e1811707b6 0x162c04485bb1a3a) (w 0x17e4517402f8aaa 0x1dc44f483b9005e 0x1f4c3dc87cd0eb2 0x1da40e686f7055a)))) (q (q (q (w 0xec41a080f5037e 0x19ec3e58995003e 0x5c00383a5005a 0x30c109402f8022) (w 0x2f6c65980590416 0x1a8c20b804514ca 0x1b2449789ef0c02 0xec407a81cd0faa)) (q (w 0x283c1a087cb132a 0x28bc33d87cd13d2 0x19ec3e589951c42 0x1c00f802d005e) (w 0x69c644402f802e 0x15544f0858b0182 0x201cc5f9074a 0x127401c88bf0642))) (q (q (w 0x1f2c4ca892f0f9a 0x2d9428889990cf6 0x1f2c4ca83b510aa 0x5c003802d0cf6) (w 0x201a000c02f0022 0x4bc258402f874a 0x62c1054039821a 0x674564817f0087)) (q (w 0x2242dd85c3029a 0x2ef42aa802f114a 0x1f344f7802d0bf2 0x19ec3e5892f132a) (w 0x20240088017000e 0x10c02240478002 0x20244f788a5033a 0x1a940a881cd003e)))))))) (q (q (q (q (q (w 0x7c1a08c870d4e 0xb40238929116e 0x19ec3e589950f9a 0x2bc0008017000e) (w 0x6743678cb28003 0xbc04e81a704a6 0x25c2fc860100f6 0x145428b8212805b)) (q (w 0xbd45328cb319c6 0x25c04d809d033a 0x1fb439a872908e6 0xb435387f10d92) (w 0x1c00f80110116 0x28400080b7002e 0x2aa000c0d90002 0xb4469d833508d2))) (q (q (w 0x1a5458c40078d3e 0x28c0b6853f0a82 0xe240078b3f0cd6 0x11ac59f866701e2) (w 0x466aa80010b1e 0x1cfc4ca807d10a9 0x150200bc7cd0f96 0x1a7434c89a1026a)) (q (w 0x4ea00fc12908d6 0x4dc69b853d0256 0x19a40788389001e 0x11ac094801f0cce) (w 0x5c6da401f8b1e 0x35540008011003e 0x11cc18980648023 0x144c28a881111d2)))) (q (q (q (w 0x3643e58995074e 0x14dc28883a6802f 0x26540008d5508d6 0x19ec00b81290f96) (w 0x46717801101b2 0x1a7c69d84690075 0x17843fc807713ce 0x16a00bc5550c36)) (q (w 0x3640bc801f98ee 0x24bc5b289c71c5e 0xed433d87cb132a 0x167c3198573002e) (w 0xb6000801101b2 0x1a7c0fd80bf137d 0x17e403b89e701d2 0x199c35486a70a22))) (q (q (w 0x442f08b3f0f0a 0xc4c6e1402f8002 0x17e449681668077 0x34ec002803b017e) (w 0xc1c58a89e70d3e 0x19ec3e58995005e 0x1e14335866901b2 0x400885e1167e)) (q (w 0x4a40028466805f 0x1659f86690bc2 0x34fc34f8163014d 0xee2f081291922) (w 0x7ec474847300c9 0x271c35485110076 0xed43e589950e7e 0x1f344f780d9130e))))) (q (q (q (q (w 0xb433d802f0002 0x52008c01101b2 0x2adc08580bd0e06 0x19a4094812f0276) (w 0xa2a00ac001167e 0x11cc3b38c770a8e 0x1f2c4ca892f01ea 0x15cc06c86330f9a)) (q (w 0xf7c468402d8626 0x36433d87cd005a 0xb60008011002a 0x4fc5768c930071) (w 0x6ea017c129025e 0xee0178ad301b2 0xb60008011005a 0x12c2021cae50731))) (q (q (w 0x4bc09f80430152 0x314a021c129021a 0xc8463b828b08e6 0x18cc3e58995125e) (w 0x36433d80d90ae6 0xed400880010086 0xec008402d805a 0xa2a016c02d0002)) (q (w 0x265449780f518ee 0x324408e82f28077 0x271c0a5801e808b 0x24bc15b8b6510aa) (w 0x1f343e5873f132a 0x15cc06c86330cf6 0xed40e88045014e 0x186c2aa80170b76)))) (q (q (w 0x401685e10b3e 0x1dc4f38006803f 0x265436486a70bf2 0x199c2f087cb0faa) (w 0x364189867b167e 0x9f42ba801a800f 0x2654497803b16ca 0x6c06c89ce8037)) (w 0x167c3198007076a 0x7c017802d01b2 0x3c0010022 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980508864),(1,1966139),(2,1139543212647997530),(3,139101106806849),(4,1035893889355440169),(5,1720571877149917263),(6,15704457325),(7,13825851550),(8,139102583783545),(9,12483231802),(10,76473192207301515679326298),(11,9335137998015349391547),(12,9335137999663945875649),(14,9335137999662603575456),(15,139103724634233),(16,342309858516942869),(17,120960708771930),(18,310772565826306066),(19,1558304301251256397),(20,126034317165499922684035076),(21,1139543212916842689),(22,139103925960825),(23,1139543212312682586),(24,266417865602679876162184260863416543578138088159985668),(25,93090092312694014989336610),(26,9335124487216131973307),(27,1085488470368190554),(28,14430027866),(30,39216992813908486969379110500464689242),(31,8634112114889813803070),(32,1040453574143320154),(33,76473450475229346495152218),(36,1638537),(38,60149798141751235799932432834730622980),(41,1058459174680486046),(46,8458710699116233602738718129750020),(47,1387141674337361955),(48,4021804584318135468052),(51,13691617436),(52,16108036296),(53,8120508436),(54,1139543212648046712),(55,72846488553451620104798369),(57,222656339492894),(58,1612349146651181097),(61,15436021862),(63,10201530392),(64,14362280022),(65,13422755912),(66,16912449656),(67,990904631453819033),(69,16107110512),(70,113262651236539),(71,1515672),(72,15704457322),(73,8892371093253520957593),(74,76473229060260016304955580),(75,12885884992),(76,76473450493247594369130684),(77,983045),(78,983080),(79,8855509139100660203718),(81,1753240),(82,8855491099952534732856),(83,16443195450),(84,128656552321223),(86,1612350795918622761),(87,1572921),(91,12885884991),(92,14832468058),(101,36270984673224758609068055),(102,10256777031044749778962),(103,13422755909),(105,1638552),(106,134704604504265),(107,15704457315),(108,57),(110,991289),(111,1044962122311393487),(112,15705112682),(113,16913186940),(114,14362869824),(117,1058472920455176358),(119,138551351017535),(121,169332911382573),(128,14500744182779632386066),(129,62126165450793),(131,87421711769690),(135,13909353997715704004666),(138,129206375243866),(141,139102180966560),(145,208915598630977),(147,1720507014756163770),(148,16980353114),(150,8670969634721139105882),(151,14967038042),(155,14966579290),(156,139103053652058),(157,999920077649428570),(159,139102650974298),(160,1135028615823720539),(161,199019188805706),(164,7017978670445036409790575547867140),(166,210027525644319),(169,1058466872805679194),(171,52174044726973498430930992352272400388),(173,1414180315135959071),(174,122609372348506),(178,1747438439814627332),(180,59380205240361),(184,139104060145754),(187,968389382431424665),(189,1769956437951479812),(190,940906973929430032609415503980),(191,215511863255070),(192,571695147622802069226536013820290876792836),(194,13209003790334295916614),(195,65977946226770),(196,128650914316370),(197,169328549068819),(198,1044949476249747608),(199,6862729287854954627154),(220,10847144907794660253730),(223,213860246470686),(226,131957100691567),(228,217708537167902),(229,139103053553853),(230,215509513912350),(238,562985691710300164),(240,9039976582587138564269),(247,1787965338231652356),(251,6287821825815522278888666686488594),(266,208915598811213),(280,216059605172228),(292,1039907414809616772885230485508),(301,1067459227310989472),(302,8892402629447505428653),(306,1080978823360118984),(343,188186230592479744849797677060),(351,16040714400),(365,122060556214425),(398,69293758047160185673788709002958569476),(400,210027525111839),(416,544997683426353208),(419,14353170208199186464772),(424,33551639439835496391606276),(430,9334921800491271078058),(434,14967038126),(454,1135012665455501376),(472,210014304739375),(474,12886425663),(477,25502392365),(481,544996034964373545),(499,1085489569477435545),(502,1040449724912754841),(505,1135039062928752751),(523,27984855075),(529,8781695141207319666846),(537,25636249679),(560,169329421647908),(580,9335124487216131694765),(594,25502392349),(621,132507192058014),(623,1085498367852478669),(661,131407411994782),(664,8892199941622730186912),(687,27716763730),(701,229256563843149),(707,1058449279075770522),(722,14362288168),(723,169328549068825),(735,1062978719843999914),(775,15906611389),(818,28991832146),(882,28253634642),(883,28723396690),(885,3514715),(898,14647174186978827886626),(903,3481897),(916,3449141),(919,3547445),(924,1414166021283471386),(925,3547447),(929,3547451),(947,27985199186),(953,3449173),(955,3514709),(962,9039990093386020774063),(967,3449189),(974,3481959),(975,3383659),(979,1139540462862344379),(988,3481969),(999,563016481458847800),(1006,132505916776608),(1017,169329153237033),(1019,1387177408666730537),(1023,139104597401793),(1047,1603450798711701540),(1057,563000534983180308),(1081,3080313),(1093,170428060786710),(1160,8892389112048935887009),(1168,138548666663033),(1169,1040453574143393993),(1173,139104127639708),(1175,3383607),(1181,8781695141208057561250),(1189,1396172513494892585),(1212,195719647010852),(1218,139101912703165),(1221,195719982514212),(1224,544996034964029478),(1226,3383679),(1230,463908148772937748),(1232,139104396091548),(1240,3416445),(1245,7181492265),(1250,131954818097264),(1251,25636233278),(1253,68727597834305),(1260,3449209),(1267,16980353196),(1268,3416421),(1270,66527836225592),(1271,3416373),(1287,23892639749),(1318,195720653922345),(1321,1004408832393609375),(1330,169329153212445),(1346,62129319854121),(1348,210014305083486),(1355,53881573285924),(1365,1085497267535339696),(1377,1657393389933281360),(1384,3984802997685031608356),(1385,15705358435),(1400,1085498367650898096),(1418,9335110951675620638893),(1421,231451224637476),(1430,120960239280281),(1438,1085488469965807769),(1439,139104597450939),(1445,126458199302230),(1447,27985240146),(1456,25233924137),(1460,170428262187030),(1462,231451224637481),(1466,1387141124581597225),(1471,210014305083454),(1480,196266583949332),(1484,1657421977235603536),(1486,210014305083451),(1490,195720318058537),(1496,169328750559261),(1498,1711563579859771433),(1500,128657222557782),(1517,170428664889366),(1529,8892393620597372362925),(1530,999920077515530397),(1532,1270064574820999191),(1565,195720653676585),(1569,138551887888505),(1595,210027525111855),(1603,25636511791),(1625,20804280358),(1627,20670021657),(1671,1103508917198708943),(1706,14362935417),(1708,1085497266528575663),(1709,1139540462862434497),(1733,13893099706),(1756,1062978719843868847),(1766,128653061988458),(1791,131957100331114),(1798,128657222738026),(1811,1135039062929309760),(1838,16912449573),(1840,131955757621360),(1863,999917328870367384)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2194786 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1e1433480d502ed 0x229200dc5e1167e 0x224400d83b51296 0x1d9c4648733098e) (w 0x233c23985450986 0xbc01680d9000e 0x1e0008011003e 0x35c0068471030d)) (q (w 0x5423981868023 0x35c00680110102 0x3f41a84011800e 0x16ac0a484d909f2) (w 0x1844309815703a6 0x26c289818f004e 0x1be200ac4710026 0x17c5fc81d50e0a))) (q (q (w 0x2ec43f987390562 0x3641698bdb1966 0x1c943a186eb002a 0x157c33286e70e66) (w 0x5600984710ece 0x13407f861103ed 0x2ec439c815b196e 0x1d0c3d180d905a6)) (q (w 0x199437287330e4a 0x10c23987670abe 0x4400980150102 0x25c04d80010ae6) (w 0x35c048800d016e 0x26ec04e4011800e 0x44003807b000e 0x272008c0070122)))) (q (q (q (w 0xb4c158874116da 0x5c2dd801303a2 0x178404b861b0aaa 0x1cec4a5809c802b) (w 0x151400284730cca 0x4c004809c800b 0x25c00a807b000a 0x1c05b801101b2)) (q (w 0x1c9441740018002 0x4e409640058f16 0x734066888a800f 0x15240f740098dde) (w 0x356c083892a8023 0x1e09b80070276 0x1a7c16481051255 0x5600082f7064a))) (q (q (w 0x43ff8669000d 0x5e2e2810e800f 0x1ffc334812902a5 0x261404a401b8002) (w 0x6c08a892304ca 0x19a4094813f025e 0x3a3a00fc0010ffe 0x4a4097813b05b6)) (q (w 0x9e00087ff0cd2 0x226a00ac01500a5 0x1054054402d802e 0x4fc09780390a6e) (w 0x122c00b402f8252 0x5e46080a50cf6 0x2c541ae89e70029 0x43ff866b011a))))) (q (q (q (q (w 0x117c046825a802b 0x5c40438b2d0be6 0x417b81750252 0x12f45dc87668077) (w 0x49c29d404388e6 0x265402181290076 0x5d443987cd0f96 0xee0008d550146)) (q (w 0x11cc002c55f0009 0x130c47083a50072 0x24144588547033a 0x11545cc403981b2) (w 0x1444183853f06a6 0x10e2fe8a8916fe 0x1d9c0e4818b0021 0x105c0a68103033a))) (q (q (w 0x5d4021881d115e 0xd042638473005a 0x415682f7005e 0x1f4c3dc87cd13de) (w 0x19ec3e5892f132a 0x2e746ff401181b2 0x1f2c4ca8011002e 0xec06c80390cf6)) (q (w 0x117c244811a8023 0x5e2aa80150c4a 0x5c016c003014d 0x1ffc6aa80a302ea) (w 0x149468740398002 0xec00a802c8077 0x400887ff0072 0x23a405688a88023)))) (q (q (q (w 0x1f4c3ce84bd1696 0x4406c8e610cf6 0x23fc4dd88b08073 0xf0c446403b920a) (w 0x11656984c71132 0x11e457807511f9 0x10c28881cb0a75 0x1140ba804713da)) (q (w 0x1f2c3dc879d132a 0x36401d867b0fa6 0x440008ad3038a 0x10e5a788988077) (w 0x149415f80350a75 0x43ff8667002a 0x11cc0218175005a 0x36433d87cd098e))) (q (q (w 0xe401d87ff004e 0x12008c0110002 0x16239819d0a8e 0xd66e6802d81b2) (w 0x744f3802b17e5 0x5d459e846b0b1e 0x17e401f402b8002 0xf9c00e802b0a22)) (q (w 0x2304239831901c2 0x401a8175005a 0x118c15f8098803b 0x40ba817706ca) (w 0xb40028e0c805b 0xbdc59f85310cd2 0x401a8175003a 0x35641a9400581b2)))))) (q (q (q (q (q (w 0x268413082bf0c62 0x72c28689e70032 0x22340ba8b3d0056 0x130c453846b098e) (w 0x3552002c001000a 0x401780a3167a 0x1fa002c0050252 0x25e42d38083167a)) (q (w 0x6742af878b0e4a 0x7623981888033 0x64238802f0101 0x364094809d0002) (w 0x1600280d7003a 0x24441a58aab001d 0x11a43ee853702de 0x1784000869f1ab6))) (q (q (w 0x294c1f38d548033 0x362c196808f02ee 0x1bc1ab83531b72 0x640e589e704c2) (w 0x279c30e84888033 0x199c2f087a7002a 0x6200ec0010ffe 0x7433486670bc2)) (q (w 0x14000806d0ffe 0x11cc09f8080800b 0x50c1ed818708e2 0x29343c5879f001a) (w 0x44045809d0122 0x66002801101ae 0x2da430486070195 0xc644ca892f0d5e)))) (q (q (q (w 0xae0028002803b 0x27c06f84410129 0xbdc3ff866700d2 0x5c00a86250002) (w 0x24ac542817300f6 0x4404e808b0d3e 0x16fa00bc00105ee 0x5c4f3869303ca)) (q (w 0x11cc0158013002a 0x1ffc33380050022 0xf200bc0010032 0x19a43338d5b03c2) (w 0x3c00a80010ffe 0x4a4003852b0036 0x30ec5ba80328003 0x152c0ce878b0e4a))) (q (q (w 0x1464065402b8a92 0xac497801d16d2 0x170c0b4854b0a92 0x1ec00f80810002) (w 0x86c04e808b150a 0x4c0948007001e 0x6008801b002a 0x423880270101)) (q (w 0x640028011002e 0xdc0ae400181b2 0x19c05c817317ea 0x2bc426f825d04be) (w 0x186c2aa858f08d6 0x1e0978040800b 0x632008c0011241 0x34c2c783a508d6))))) (q (q (q (q (w 0x136c21140158146 0x5e1f6858f0126 0x62c0b28025068d 0x105c1dd84a5176a) (w 0x1f344f489b113de 0x22a400cc19d16c2 0x36400dc0e31022 0x229a00ec001097a)) (q (w 0x5c472880d0032 0x5406c84c3003a 0x4621401d8002 0x2dc0ee8096803f) (w 0x17741768ad0804b 0x11842b74027833a 0x1c9404e819d0057 0x3406b855f0f16))) (q (q (w 0x1e2c392802a801b 0x1ca40c0402b8abe 0xb616f87f70632 0xb400985871275) (w 0x170c30781310056 0x13cc288825f0282 0x1457884df0cae 0x21404d8b3d07ce)) (q (w 0x186c2aa846b0b1e 0x16000809d033a 0x1407280b703b9 0x11c4042809b013a) (w 0x404084bb0106 0x20423880d9001a 0x182002c01d002a 0x3aa006c5db0042)))) (q (q (q (w 0x344140800f034e 0x4c07685310182 0x9c43fb80b105a2 0x24bc3bb872f0936) (w 0x2e943c587930f2a 0x214013819d001a 0x3600085490a96 0x3427984f70045)) (q (w 0x2a5c024808502ea 0x5c041809d033a 0x26c012400d8002 0x35a007c001010a) (w 0x5c0418a97001a 0x25e2006c09d033a 0x34331848d1722 0x20c04e819d001e))) (q (q (w 0x5c06780d9002e 0x1600e8015000a 0x534263805d1131 0x24bc50783bb094a) (w 0x27a44d8879d132a 0x19ec3e687d30f96 0x3600280d90022 0x1692007c00101c5)) (q (w 0x1f344f48a0f0032 0x374002800f0cf6 0x8c40a68008801f 0x24bc005876708ee) (w 0x1f2c20b879d132a 0x36c33d87cd0fa6 0x1514414849d01ba 0x2600089030002))))))) (q (q (q (q (q (w 0x1514005814d0639 0xeec2528019115a 0x1e744ca892f141e 0x1f4c3e589e91362) (w 0x374002867b0f9a 0x14006800f0012 0x13fc05d88428013 0x12342af400d85de)) (q (w 0x6744c5899d0f16 0x2403d809d0a8a 0x67404e400f800a 0x125c2af872504ea) (w 0x1ec2a2800f0916 0x1606c8009000a 0x2600084bd0035 0x1ac0c580bb0061))) (q (q (w 0x27bc38782711876 0x22d472e800313d2 0x243433d87cd0fa6 0xe00083b91052) (w 0x1f3c41080191161 0x24003800309ee 0xe06c8005098e 0x34c2e8817502f9)) (q (w 0x26c46aa801f138a 0x14001867b0f9a 0x10e4014400381b2 0x614352854502a2) (w 0xfcc48189910d4e 0x1f2c4ca87d30f3a 0x19ec3e689e9141e 0x5fc31c40098002)))) (q (q (q (w 0x174410a817b055e 0x53463b805d11fe 0x1f4c3ce87b90032 0xeec3e5892f132a) (w 0x19ec3e689b1094a 0x1f344f48a0f0012 0xc06c832f0cf6 0x30ec0dc4003800a)) (q (w 0x6fc03981650e0e 0x32cc0a689c714ca 0x24bc07983b101de 0x27a44f78417132a) (w 0x235c33d87cd0f96 0x15cc0028829121a 0x3e0008003015e 0x23b44e28123000d))) (q (q (w 0x1a008c4bd11a6 0x1f3c46480e5071a 0x1f344d880111396 0x4057867b0986) (w 0x1e0028003001e 0x922004c0af0011 0x23fc2bd85450016 0x2e4d883bb11a6)) (q (w 0x2400589cb1c4d 0x27a43ce8995141e 0x1f343e987cb13b2 0x1c00080af0cf6) (w 0x272001c0050006 0x26c43448493174a 0x1404585d113d2 0x1e0008003010a))))) (q (q (w 0x7340bf84331585 0xeec10a817a8013 0xbb40cf8b1a8017 0xc846438008801f) (w 0x21404d84a50016 0x2d424d400b8002 0x40427e838308ee 0x321c006800902f6)) (q (w 0x1e3c3b9800f0642 0x174404d800b0fc2 0xc04280050116 0x1c3f587b50e66) (w 0xd90002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h26 h27 h42 h44 h50 h52 h58 h59 h61 h63 h64 h84 h90 h91 h106 h112 h114 h123 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1220 26) 27) 57)
  have good : Claims4 f s2194786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3905 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1074 6),(R u6 Z1912 6),(R u63 Z2811 63)⟩,⟨⟨(R u71 Z312 71),Z4007,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R u121 Z2104 121),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z601 u5 5),Z4155,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1528 u90 90),(R u112 Z2357 112),Z3472⟩,⟨(R u1 Z811 1),(R u50 (R u42 Z1707 42) 50),Z2626,Z3739⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3931,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1118 7),(R u70 Z1947 70),Z2838⟩,⟨⟨(R u1 Z386 1),Z4030,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1393,(R u44 Z2177 44),(R Z3209 u125 125)⟩,⟨(R u6 Z647 6),(R u63 (R u27 Z1553 27) 63),(R u112 Z2410 112),Z3548⟩,⟨(R (R (R Z895 u84 84) u90 90) u114 114),Z1777,Z2703,Z3803⟩⟩,⟨⟨⟨Z141,Z3956,Z141,Z141⟩,(R u71 Z1155 71),(R u71 Z1991 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z474,Z4085,Z474,Z474⟩,Z1466,(R u44 Z2231 44),Z3331⟩,⟨(R u7 Z691 7),Z1618,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3593⟩,⟨(R (R Z949 u84 84) u91 91),Z1812,(R Z2752 u125 125),Z3837⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3980,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1204,Z2043,(R Z2911 u128 128)⟩,⟨⟨(R u44 Z537 44),Z4109,(R u44 Z537 44),(R u44 Z537 44)⟩,Z1490,Z2311,Z3384⟩,⟨(R u71 Z729 71),(R u1 Z1658 1),(R u50 Z2547 50),Z3663⟩,⟨Z1034,Z1869,Z2781,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3913,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1089 70),(R u6 Z1920 6),(R u63 Z2815 63)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4011,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u27 (R u26 Z1377 26) 27),(R Z2112 u106 106),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z612,Z4160,Z612,Z612⟩,(R u27 Z1535 27),Z2365,Z3508⟩,⟨(R u65 Z832 65),(R (R Z1743 u106 106) u114 114),(R Z2645 u123 123),Z3763⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3935,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1126 7),Z1952,(R Z2853 u127 127)⟩,⟨⟨(R u65 Z405 65),(R Z4038 u84 84),(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R Z1423 u84 84) u90 90) u91 91),Z2207,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R u6 Z653 6),(R (R Z1583 u91 91) u127 127),Z2419,Z3566⟩,⟨(R u27 Z900 27),Z1784,Z2713,Z3816⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3962,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1168,(R u71 Z1999 71),Z2891⟩,⟨⟨(R u27 Z490 27),Z4090,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1477 u125 125),Z2276,Z3339⟩,⟨(R u7 Z700 7),Z1625,(R u57 (R u50 Z2496 50) 57),Z3603⟩,⟨(R Z974 u52 52),Z1831,Z2756,Z3854⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3989,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u121 Z1260 121),(R u112 Z2051 112),(R u121 Z2933 121)⟩,⟨⟨Z570,Z4126,Z570,Z570⟩,Z1496,(R Z2323 u125 125),Z3390⟩,⟨Z739,(R u65 Z1673 65),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3689⟩,⟨Z1043,Z1880,Z2788,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3919,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1099 70),(R u6 Z1925 6),(R u63 Z2820 63)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4019,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u27 Z1382 27),(R u42 Z2126 42),(R (R Z3184 u58 58) u64 64)⟩,⟨Z625,(R u27 Z1540 27),Z2382,Z3515⟩,⟨Z845,Z1749,Z2681,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3944,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1139 71),(R u7 Z1967 7),(R Z2858 u127 127)⟩,⟨⟨Z421,(R Z4044 u84 84),Z421,Z421⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2217 u108 108) u123 123),Z3317⟩,⟨(R u70 Z668 70),Z1589,(R u112 Z2465 112),Z3572⟩,⟨(R u27 Z907 27),Z1795,(R Z2726 u61 61),Z3825⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3970,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1178,(R u71 Z2004 71),Z2898⟩,⟨⟨Z507,Z4097,Z507,Z507⟩,Z1481,(R Z2297 u61 61),Z3353⟩,⟨(R u7 Z706 7),(R Z1636 u128 128),(R u57 Z2503 57),Z3616⟩,⟨Z1004,(R Z1846 u108 108),(R u50 Z2764 50),Z3861⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3995,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),(R u57 (R u42 Z2067 42) 57),(R u121 Z2944 121)⟩,⟨⟨(R Z577 u108 108),Z4130,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1505,(R Z2328 u125 125),Z3425⟩,⟨(R u112 Z778 112),(R u65 Z1684 65),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3708⟩,⟨(R Z1053 u69 69),Z1886,(R Z2801 u114 114),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3927,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1105,(R u70 Z1940 70),Z2829⟩,⟨⟨(R u1 Z370 1),Z4026,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u26 Z1387 26),(R u42 Z2135 42),(R (R Z3205 u125 125) u128 128)⟩,⟨(R u6 Z638 6),(R u63 (R u27 Z1547 27) 63),(R u63 Z2399 63),Z3524⟩,⟨(R u26 Z856 26),Z1768,(R (R Z2696 u84 84) u114 114),Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3952,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1148 71),(R u7 Z1976 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z4078,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,Z1457,(R Z2222 u123 123),Z3321⟩,⟨(R u70 Z676 70),(R Z1612 u64 64),(R u112 (R Z2483 u108 108) 112),Z3578⟩,⟨Z921,Z1799,(R Z2747 u125 125),Z3829⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3974,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1187,Z2023,(R Z2907 u128 128)⟩,⟨⟨(R Z526 u91 91),Z4103,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1485,(R Z2302 u61 61),Z3376⟩,⟨(R u71 Z721 71),(R u1 Z1644 1),(R u121 Z2529 121),Z3629⟩,⟨(R Z1025 u5 5),(R Z1851 u108 108),Z2768,Z3868⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4003,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R u26 Z1295 26) u58 58),(R u57 Z2076 57),Z3052⟩,⟨⟨Z586,Z4137,Z586,Z586⟩,Z1516,(R u42 Z2336 42),Z3445⟩,⟨Z792,(R u50 Z1696 50),(R (R Z2616 u52 52) u59 59),Z3722⟩,⟨(R u6 Z1067 6),Z1895,Z2806,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3906 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1076 6),(R u6 Z1914 6),Z2812⟩,⟨⟨(R u71 Z313 71),Z4008,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R u27 Z1347 27) u59 59),(R u121 Z2106 121),(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R Z602 u5 5),Z4156,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1532 u90 90),(R u112 Z2358 112),Z3498⟩,⟨(R u65 Z821 65),(R u50 (R u42 Z1710 42) 50),(R Z2641 u123 123),Z3754⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3932,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1120 7),(R u70 Z1949 70),Z2839⟩,⟨⟨(R Z391 u25 25),(R Z4034 u84 84),(R Z391 u25 25),(R Z391 u25 25)⟩,Z1395,Z2183,(R u63 Z3231 63)⟩,⟨(R u6 Z648 6),Z1562,(R u112 Z2412 112),Z3550⟩,⟨(R (R Z896 u90 90) u114 114),Z1778,Z2704,Z3805⟩⟩,⟨⟨⟨Z161,Z3959,Z161,Z161⟩,(R u71 Z1156 71),(R u71 Z1993 71),Z2886⟩,⟨⟨(R u27 Z477 27),Z4086,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1468,(R u44 (R u42 Z2237 42) 44),Z3333⟩,⟨(R u7 Z694 7),Z1619,Z2488,Z3596⟩,⟨Z952,(R u44 Z1817 44),Z2753,Z3839⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3981 u84 84),(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1210 u84 84),(R u112 Z2045 112),(R u57 Z2926 57)⟩,⟨⟨Z559,Z4110,Z559,Z559⟩,(R u26 Z1492 26),Z2315,Z3385⟩,⟨(R u71 Z730 71),(R u1 Z1659 1),(R u50 Z2548 50),Z3668⟩,⟨Z1035,(R Z1874 u5 5),Z2782,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3914,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1091 70),(R u6 Z1921 6),(R u63 Z2817 63)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4012,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u27 (R u26 Z1378 26) 27),(R u44 (R u42 Z2119 42) 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z616,Z4162,Z616,Z616⟩,Z1537,(R u112 Z2369 112),Z3509⟩,⟨(R u65 Z834 65),(R (R Z1744 u106 106) u114 114),(R Z2646 u123 123),Z3775⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3936,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1127 7),Z1958,(R Z2854 u127 127)⟩,⟨⟨(R u65 Z411 65),(R Z4039 u84 84),(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R (R Z1425 u84 84) u90 90) u91 91),Z2209,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨(R u70 Z661 70),(R (R Z1585 u91 91) u127 127),Z2421,Z3568⟩,⟨Z902,Z1786,Z2716,Z3817⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3967,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1170,(R u71 Z2000 71),Z2892⟩,⟨⟨(R u27 Z493 27),Z4092,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1478 u125 125),Z2283,Z3341⟩,⟨(R u7 Z701 7),Z1627,(R u57 (R u50 Z2497 50) 57),Z3613⟩,⟨(R Z975 u52 52),Z1837,(R u50 Z2758 50),Z3858⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3990,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u121 Z1261 121),(R u112 Z2054 112),(R u121 Z2934 121)⟩,⟨⟨Z574,Z4127,Z574,Z574⟩,Z1497,(R Z2325 u125 125),Z3408⟩,⟨(R Z761 u48 48),(R u65 Z1676 65),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3690⟩,⟨Z1045,Z1881,Z2793,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3920,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1100 70),Z1926,(R u63 Z2821 63)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4020,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u27 Z1384 27),(R u44 (R u42 Z2128 42) 44),Z3201⟩,⟨(R Z627 u69 69),(R u63 (R u27 Z1541 27) 63),(R u63 Z2394 63),Z3517⟩,⟨(R u26 Z847 26),Z1754,Z2690,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3945 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1142 71),(R u7 Z1968 7),Z2859⟩,⟨⟨(R u26 Z424 26),(R Z4045 u84 84),(R u26 Z424 26),(R u26 Z424 26)⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2219 u108 108) u123 123),Z3318⟩,⟨(R u70 Z670 70),Z1608,(R u112 Z2470 112),Z3574⟩,⟨(R u27 Z909 27),Z1796,Z2729,Z3826⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3971,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1181,Z2005,Z2901⟩,⟨⟨(R Z521 u91 91),Z4098,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u26 Z1482 26),(R Z2299 u61 61),Z3372⟩,⟨(R u71 Z714 71),(R Z1637 u128 128),(R u57 Z2505 57),Z3617⟩,⟨Z1013,(R Z1847 u108 108),(R u50 Z2765 50),Z3862⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3996,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),(R u57 (R u42 Z2070 42) 57),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨(R Z578 u108 108),Z4134,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1509,Z2329,Z3427⟩,⟨(R u112 Z781 112),(R u65 Z1685 65),Z2594,Z3710⟩,⟨Z1057,Z1889,(R Z2802 u114 114),Z3896⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3928,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1110,(R u70 Z1941 70),Z2833⟩,⟨⟨(R u1 Z373 1),Z4027,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u26 Z1388 26),(R (R u42 Z2142 42) u58 58),(R (R Z3206 u125 125) u128 128)⟩,⟨(R u6 Z641 6),(R u63 Z1549 63),(R u63 Z2401 63),Z3525⟩,⟨(R u50 Z858 50),Z1773,(R (R Z2697 u84 84) u114 114),Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3953,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1150 71),(R u7 Z1977 7),(R Z2882 u52 52)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z4080,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,Z1459,(R u44 (R u42 Z2225 42) 44),Z3323⟩,⟨(R u70 Z679 70),(R Z1613 u64 64),(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3579⟩,⟨Z937,Z1800,(R Z2748 u125 125),Z3830⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3975,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1191,(R Z2033 u48 48),Z2908⟩,⟨⟨Z527,Z4104,Z527,Z527⟩,(R u26 Z1486 26),Z2304,Z3378⟩,⟨(R u71 Z723 71),(R u1 Z1647 1),(R u121 Z2531 121),Z3644⟩,⟨(R Z1027 u5 5),Z1852,(R u50 Z2770 50),Z3873⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4004,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u27 Z1339 27),(R u57 Z2081 57),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z590,Z4138,Z590,Z590⟩,Z1517,Z2339,Z3446⟩,⟨(R u1 Z795 1),(R u50 Z1699 50),(R (R Z2618 u52 52) u59 59),Z3733⟩,⟨(R u6 Z1069 6),(R Z1900 u69 69),Z2807,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3911,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1077 6),(R u6 Z1915 6),Z2813⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4009,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1375,(R u121 Z2107 121),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨⟨Z609,Z4158,Z609,Z609⟩,(R Z1533 u90 90),(R u112 Z2359 112),Z3501⟩,⟨(R u65 Z824 65),Z1720,(R Z2642 u123 123),Z3756⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3933,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1122 7),(R u70 Z1950 70),Z2844⟩,⟨⟨(R u65 Z396 65),(R Z4035 u84 84),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1420,Z2188,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨(R u6 Z650 6),Z1563,(R u112 Z2413 112),Z3563⟩,⟨(R (R (R Z897 u84 84) u90 90) u114 114),Z1780,Z2707,Z3806⟩⟩,⟨⟨⟨Z163,Z3960,Z163,Z163⟩,Z1158,(R u71 Z1994 71),Z2888⟩,⟨⟨(R u27 Z480 27),Z4087,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1471,(R u44 (R u42 Z2238 42) 44),Z3335⟩,⟨(R u7 Z695 7),Z1621,(R u57 (R u50 Z2490 50) 57),Z3598⟩,⟨Z953,(R Z1822 u52 52),(R u50 Z2754 50),Z3840⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3982 u84 84),(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1212 u84 84),(R u112 Z2048 112),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z561,Z4111,Z561,Z561⟩,(R u26 Z1493 26),Z2317,Z3386⟩,⟨(R u71 Z732 71),Z1661,(R u50 Z2551 50),Z3670⟩,⟨Z1039,(R Z1875 u5 5),Z2783,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3915,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1093 70),(R u6 Z1923 6),Z2818⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4015 u84 84),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u27 (R u26 Z1379 26) 27),(R u44 (R u42 Z2121 42) 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,(R u63 Z1538 63),(R u112 Z2371 112),Z3510⟩,⟨(R u65 Z837 65),(R (R Z1745 u106 106) u114 114),Z2678,Z3776⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3941,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1129 7),(R u7 Z1962 7),(R Z2856 u127 127)⟩,⟨⟨(R u65 Z412 65),(R Z4042 u84 84),(R u65 Z412 65),(R u65 Z412 65)⟩,Z1428,Z2211,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u70 Z664 70),(R (R Z1586 u91 91) u127 127),(R Z2434 u127 127),Z3569⟩,⟨(R u27 Z903 27),Z1789,(R Z2721 u61 61),Z3823⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3968,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1172,(R u71 Z2002 71),Z2895⟩,⟨⟨Z496,Z4093,Z496,Z496⟩,(R Z1479 u125 125),Z2287,Z3351⟩,⟨(R u7 Z703 7),Z1630,(R u57 Z2499 57),Z3614⟩,⟨(R Z976 u52 52),Z1841,(R u50 Z2759 50),Z3859⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3991,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R Z1263 u90 90) u91 91),Z2060,(R u121 Z2942 121)⟩,⟨⟨(R Z575 u108 108),Z4128,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u26 Z1499 26),(R Z2326 u125 125),Z3422⟩,⟨(R u112 Z772 112),(R u65 Z1679 65),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3696⟩,⟨Z1048,Z1883,Z2794,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1102 70),(R u70 Z1935 70),(R u63 Z2823 63)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4022,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u27 Z1385 27),(R u44 (R u42 Z2130 42) 44),Z3203⟩,⟨(R Z628 u69 69),(R u63 Z1543 63),(R u63 Z2396 63),Z3519⟩,⟨(R u50 Z849 50),Z1760,(R Z2694 u114 114),Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3946 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1144 71),(R u7 Z1973 7),Z2863⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R Z4046 u84 84),(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R (R Z1453 u25 25) u61 61),(R (R Z2220 u108 108) u123 123),Z3319⟩,⟨(R u70 Z673 70),(R Z1609 u64 64),(R u112 Z2476 112),Z3575⟩,⟨(R u27 Z913 27),Z1797,Z2736,Z3827⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3972,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1184,Z2011,Z2904⟩,⟨⟨(R Z524 u91 91),Z4099,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1483,(R Z2300 u61 61),Z3373⟩,⟨(R u71 Z717 71),(R Z1638 u128 128),(R u121 Z2525 121),Z3619⟩,⟨Z1019,(R Z1849 u108 108),(R u50 Z2766 50),Z3864⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3997,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),(R u57 (R u42 Z2072 42) 57),(R u121 Z2973 121)⟩,⟨⟨(R Z579 u108 108),Z4135,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1510,(R u42 Z2334 42),Z3441⟩,⟨(R u112 Z784 112),Z1687,Z2607,Z3712⟩,⟨(R u6 Z1063 6),Z1890,(R Z2804 u114 114),Z3897⟩⟩⟩,⟨⟨⟨⟨Z35,Z3929,Z35,Z35⟩,(R u7 Z1113 7),(R u70 Z1944 70),Z2835⟩,⟨⟨(R u1 Z379 1),Z4028,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u26 Z1389 26),Z2170,(R (R Z3207 u125 125) u128 128)⟩,⟨(R u6 Z642 6),(R u63 Z1550 63),(R Z2404 u48 48),Z3545⟩,⟨(R u50 (R u26 Z860 26) 50),Z1774,(R (R Z2699 u84 84) u114 114),Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3954,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1152 71),(R u7 Z1978 7),(R Z2883 u64 64)⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z4081,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1460,(R u44 (R u42 Z2226 42) 44),Z3325⟩,⟨Z686,Z1615,(R (R u112 Z2485 112) u128 128),Z3589⟩,⟨(R (R Z945 u84 84) u91 91),Z1803,(R Z2750 u125 125),Z3833⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3976,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1193,(R u112 Z2039 112),(R Z2909 u128 128)⟩,⟨⟨Z528,Z4107,Z528,Z528⟩,(R u26 Z1487 26),Z2306,Z3380⟩,⟨(R u71 Z726 71),(R u1 Z1649 1),(R u121 Z2532 121),Z3658⟩,⟨Z1031,Z1860,(R u50 Z2771 50),Z3874⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4005,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),(R u57 Z2083 57),Z3093⟩,⟨⟨Z596,Z4153,Z596,Z596⟩,Z1522,(R u42 Z2346 42),Z3469⟩,⟨(R u1 Z798 1),(R u50 (R u42 Z1701 42) 50),(R (R Z2619 u52 52) u59 59),Z3735⟩,⟨(R u6 Z1071 6),(R Z1901 u69 69),(R u63 Z2808 63),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3912,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1086 70),(R u6 Z1918 6),(R u63 Z2814 63)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4010,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u27 (R u26 Z1376 26) 27),(R u121 Z2109 121),Z3158⟩,⟨⟨Z610,Z4159,Z610,Z610⟩,Z1534,Z2363,Z3505⟩,⟨(R u65 Z830 65),(R Z1742 u114 114),(R Z2644 u123 123),Z3757⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3934,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1124 7),(R u70 Z1951 70),Z2845⟩,⟨⟨(R u65 Z399 65),(R Z4036 u84 84),(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R (R Z1422 u84 84) u90 90) u91 91),(R Z2196 u59 59),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u6 Z651 6),(R (R Z1582 u91 91) u127 127),(R u112 Z2415 112),Z3564⟩,⟨Z898,Z1783,Z2712,Z3810⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3961,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1163,(R u71 Z1997 71),Z2889⟩,⟨⟨(R u27 Z484 27),Z4088,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1476 u125 125),(R u44 (R u42 Z2239 42) 44),Z3337⟩,⟨(R u7 Z697 7),Z1624,(R u57 (R u50 Z2493 50) 57),Z3602⟩,⟨(R Z973 u52 52),Z1828,Z2755,Z3841⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3987,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1214 u84 84),Z2049,(R u121 Z2932 121)⟩,⟨⟨Z567,Z4123,Z567,Z567⟩,(R u26 Z1494 26),Z2320,Z3388⟩,⟨Z735,(R u65 Z1670 65),(R u50 Z2560 50),Z3677⟩,⟨Z1041,(R Z1878 u5 5),Z2787,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1097 70),(R u6 Z1924 6),Z2819⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4018,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u27 Z1380 27),(R u42 Z2124 42),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z622,Z4165,Z622,Z622⟩,(R u27 Z1539 27),(R Z2380 u106 106),Z3512⟩,⟨Z840,Z1746,Z2679,Z3778⟩⟩,⟨⟨⟨Z88,Z3942,Z88,Z88⟩,(R u7 Z1130 7),(R u7 Z1965 7),(R Z2857 u127 127)⟩,⟨⟨Z417,(R Z4043 u84 84),Z417,Z417⟩,Z1430,Z2214,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R u70 Z667 70),Z1587,(R u112 Z2463 112),Z3570⟩,⟨Z905,Z1794,(R Z2722 u61 61),Z3824⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3969,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1174,(R u71 Z2003 71),Z2897⟩,⟨⟨Z504,Z4096,Z504,Z504⟩,(R Z1480 u125 125),Z2289,Z3352⟩,⟨(R u7 Z704 7),(R Z1635 u128 128),(R u57 Z2502 57),Z3615⟩,⟨(R Z977 u52 52),Z1844,(R u50 Z2760 50),Z3860⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3992,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u26 Z1280 26),Z2064,(R u121 Z2943 121)⟩,⟨⟨(R Z576 u108 108),Z4129,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u26 Z1500 26),(R Z2327 u125 125),Z3424⟩,⟨(R u112 Z775 112),(R u65 Z1682 65),(R (R u50 Z2566 50) u58 58),Z3707⟩,⟨(R Z1051 u69 69),Z1884,(R Z2800 u114 114),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3922,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1103 70),(R u70 Z1938 70),(R u63 Z2824 63)⟩,⟨⟨Z368,Z4023,Z368,Z368⟩,(R u26 Z1386 26),(R u44 (R u42 Z2132 42) 44),Z3204⟩,⟨Z633,(R u63 Z1544 63),(R u63 Z2398 63),Z3522⟩,⟨(R u50 (R u26 Z854 26) 50),Z1763,(R (R Z2695 u84 84) u114 114),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3951,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1146 71),(R u7 Z1974 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u26 Z433 26),Z4077,(R u26 Z433 26),(R u26 Z433 26)⟩,(R (R Z1454 u25 25) u61 61),(R (R Z2221 u108 108) u123 123),Z3320⟩,⟨(R u70 Z674 70),(R Z1610 u64 64),(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3577⟩,⟨(R u27 Z916 27),Z1798,Z2745,Z3828⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3973,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1186,Z2014,(R Z2906 u128 128)⟩,⟨⟨(R Z525 u91 91),Z4100,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1484,(R Z2301 u61 61),Z3375⟩,⟨(R u71 Z720 71),(R Z1639 u128 128),(R u121 Z2528 121),Z3620⟩,⟨Z1022,(R Z1850 u108 108),Z2767,Z3866⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3998,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),(R u57 (R u42 Z2074 42) 57),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩,⟨⟨Z580,Z4136,Z580,Z580⟩,Z1511,(R u42 Z2335 42),Z3443⟩,⟨Z786,Z1693,(R (R Z2615 u52 52) u59 59),Z3713⟩,⟨(R u6 Z1065 6),Z1892,(R Z2805 u114 114),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3930,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1116 7),(R u70 Z1946 70),Z2836⟩,⟨⟨(R u1 Z383 1),Z4029,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u26 Z1390 26),(R u44 Z2175 44),(R (R Z3208 u125 125) u128 128)⟩,⟨(R u6 Z644 6),(R u63 (R u27 Z1552 27) 63),(R u112 Z2409 112),Z3546⟩,⟨(R u50 (R u26 Z863 26) 50),Z1775,Z2700,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3955,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1153 71),(R u71 Z1988 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z4084,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,Z1462,(R u44 (R u42 Z2227 42) 44),Z3328⟩,⟨(R u7 Z688 7),Z1616,(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3591⟩,⟨(R (R Z948 u84 84) u91 91),(R u44 Z1804 44),(R Z2751 u125 125),Z3835⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3979,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1198,(R u112 Z2042 112),(R Z2910 u128 128)⟩,⟨⟨(R u44 Z531 44),Z4108,(R u44 Z531 44),(R u44 Z531 44)⟩,(R u26 Z1488 26),Z2309,Z3382⟩,⟨(R u71 Z727 71),(R u1 Z1655 1),(R Z2537 u114 114),Z3661⟩,⟨Z1032,Z1866,Z2777,Z3875⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4006,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R u121 Z2102 121),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨⟨Z599,Z4154,Z599,Z599⟩,Z1523,(R u42 Z2348 42),Z3470⟩,⟨(R u1 Z804 1),(R u50 Z1705 50),Z2623,Z3737⟩,⟨(R u6 Z1073 6),(R Z1902 u69 69),Z2809,Z3904⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
