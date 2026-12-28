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
private def s2195390 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 105563317338136) (lf 286739) (lf 286739)) (lf 7315267629) (lf 1695823) (lf 132507192107217)) (node (lf 1187977) (lf 170428463513638) (lf 122060220711062) (lf 3195149)) (node (lf 120409073868947) (lf 1564735) (lf 14966988961) (lf 3490135)) (node (lf 12013838499) (lf 98530627489893313900199942) (lf 129207851638955) (lf 10201636888))) (node (node (node (lf 565253) (lf 136351925076026) (lf 565253) (lf 565253)) (lf 3288719403) (lf 16040714439) (lf 1859763)) (node (lf 12013756563) (lf 16711688377) (lf 52232909905947) (lf 3375385)) (node (lf 12684861595) (lf 105565935583406) (lf 15772475619) (lf 3457383)) (node (lf 11745419427) (lf 44535120453701) (lf 68727060930605) (lf 16107217008))) (node (node (node (lf 7379382255801213173892) (lf 138551887888456) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452267) (lf 8855378520966094717072) (lf 1711436585126035516)) (node (lf 5838659603) (lf 855787295844221098) (lf 1810525) (lf 3260721)) (node (lf 6375596055) (lf 869299194305118384) (lf 1612349146651181126) (lf 3424627)) (node (lf 15637815433) (lf 58829979623499) (lf 62129856929895) (lf 14362001415))) (node (node (node (lf 385055) (lf 131957099724906) (lf 385055) (lf 385055)) (lf 132504104607919) (lf 679957) (lf 210014103650366)) (node (lf 828750302635278472) (lf 68723839311917) (lf 1826911) (lf 3375425)) (node (lf 106113677910169) (lf 5167947843) (lf 16712081641) (lf 3441021)) (node (lf 102815948431523) (lf 6241787981) (lf 132507192090831) (lf 12885426193)))) (node (node (node (node (lf 1597573) (lf 126454038577176) (lf 1597573) (lf 1597573)) (lf 11879686315) (lf 5302214727) (lf 1085498367919587536)) (node (lf 1204243) (lf 170428463366166) (lf 712729) (lf 3326221)) (node (lf 2214830107) (lf 4362592303) (lf 14899970208) (lf 3490139)) (node (lf 15235113123) (lf 118211393167559) (lf 1062978719843958954) (lf 12885991488))) (node (node (node (lf 1613957) (lf 119859653066816) (lf 1613957) (lf 1613957)) (lf 3154468903) (lf 62127843434573) (lf 16913465589)) (node (lf 1677893651) (lf 1531963) (lf 122610379350219) (lf 3277083)) (node (lf 14832378013) (lf 1581121) (lf 15772442787) (lf 3441003)) (node (lf 1035923583015338118) (lf 128106595147973) (lf 132507057873101) (lf 16912523388))) (node (node (node (lf 368669) (lf 131955757547606) (lf 368669) (lf 368669)) (lf 8781505959783715651750) (lf 680003) (lf 139104127525053)) (node (lf 118207768879251) (lf 855786745484361882) (lf 68725718605901) (lf 3424565)) (node (lf 12819112095) (lf 869298094524989600) (lf 1071984270166999238) (lf 3252619)) (node (lf 1044936279761125512) (lf 12175328513094859710530) (lf 62129856897103) (lf 15436144742))) (node (node (node (lf 1695889) (lf 138554572243056) (lf 1695889) (lf 1695889)) (lf 16174817457) (lf 761925) (lf 3219847)) (node (lf 50031738724379) (lf 106115557187757) (lf 6376054863) (lf 3547567)) (node (lf 10805813401) (lf 630853) (lf 1925227) (lf 3383707)) (node (lf 129204361715875) (lf 7315628109) (lf 131407411994831) (lf 14362001425)))) (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 14027448523) (lf 1085498367650955440)) (node (lf 5570224147) (lf 991289) (lf 991305) (lf 3260687)) (node (lf 2214830101) (lf 4362592287) (lf 1859683) (lf 3514795)) (node (lf 368677) (lf 127007486173379) (lf 68727060930667) (lf 14362386518))) (node (node (node (lf 319495) (lf 136352327729216) (lf 319495) (lf 319495)) (lf 7449468967) (lf 14027448525) (lf 136905574121656)) (node (lf 237589) (lf 1414164371814563866) (lf 122610245066907) (lf 3227943)) (node (lf 1302559) (lf 11806208975238511067168) (lf 7315431461) (lf 3342703)) (node (lf 12416589991) (lf 128107132035269) (lf 139104396091597) (lf 10200743943))) (node (node (node (lf 1679505) (lf 128657491050586) (lf 1679505) (lf 1679505)) (lf 11215908654132681342992) (lf 6107586579) (lf 139104060407996)) (node (lf 963857191810515078) (lf 35738222026781) (lf 14832853197) (lf 3424567)) (node (lf 14966579355) (lf 13356277955) (lf 1071983720075411622) (lf 3449251)) (node (lf 58827831877675) (lf 129207314800843) (lf 7449960551) (lf 16107233392))) (node (node (lf 1433759) (lf 4094107685) (lf 6376054855) (lf 3416479)) (node (lf 10404368998033204142098) (lf 139100906021021) (lf 14967070927) (lf 3244363)) (node (lf 1335331) (lf 112163408068740) (lf 61030076801099) (lf 3539327)) (node (lf 1053937981860438178) (lf 15906480331) (lf 1080995317913600174) (lf 15435874321)))) (node (node (node (node (lf 1089541) (lf 119859250413626) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 13893198023) (lf 2007267)) (node (lf 10403094675) (lf 4362543129) (lf 1794139) (lf 3162391)) (node (lf 6241361941) (lf 516143) (lf 811043) (lf 3457381)) (node (lf 3154436131) (lf 8486430125394151096454) (lf 8389533805) (lf 15436128358))) (node (node (node (lf 1368199) (lf 126457259802696) (lf 1368199) (lf 1368199)) (lf 12819243183) (lf 14027432137) (lf 2072701)) (node (lf 1237015) (lf 103916399583387) (lf 999920078253867162) (lf 3244331)) (node (lf 6375612447) (lf 106115691389089) (lf 1603340847549022244) (lf 3457393)) (node (lf 12416491657) (lf 1044945627757707400) (lf 1080994218401956012) (lf 12885426183))) (node (node (node (lf 918828892453732484) (lf 128658296356966) (lf 918828892453732484) (lf 918828892453732484)) (lf 106114751783085) (lf 14698569923) (lf 25636487230)) (node (lf 101715631349897) (lf 68723570860077) (lf 139103053766813) (lf 3391803)) (node (lf 8191210140627843104918) (lf 15235342531) (lf 136904835915977) (lf 3219847)) (node (lf 10994736874783114616866) (lf 1679437) (lf 7449927759) (lf 16912539772))) (node (node (lf 139273) (lf 169328817504276) (lf 122609976533143) (lf 3547567)) (node (lf 120409073885339) (lf 1135012671898730668) (lf 122610245099727) (lf 3342673)) (node (lf 6644097059) (lf 56630151028807) (lf 13355938164705535475754) (lf 139269)) (node (lf 4094009387) (lf 14832738501) (lf 1657386792662171728) (lf 16643981329))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109961363914776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 5436465223) (lf 132507192107185)) (node (lf 1319057) (lf 170428463513622) (lf 999917328870719638) (lf 3244301)) (node (lf 837756402579759250) (lf 4362592315) (lf 14832771233) (lf 3359067)) (node (lf 15235063971) (lf 113812943986883) (lf 1071986469458690250) (lf 12482723845))) (node (node (node (lf 1122437) (lf 138550948364346) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 16040845519) (lf 1728691)) (node (lf 14161240211) (lf 136902151184537) (lf 12765570287955625001034) (lf 3162395)) (node (lf 14832345243) (lf 105565935583390) (lf 15504007363) (lf 3539303)) (node (lf 15503515811) (lf 4899528773) (lf 8389501005) (lf 16643981317))) (node (node (node (lf 237585) (lf 119861129461846) (lf 237585) (lf 237585)) (lf 12819226791) (lf 1728595) (lf 1711436585126035516)) (node (lf 5838725143) (lf 855787295844221082) (lf 6241869901) (lf 3309873)) (node (lf 6375858207) (lf 869299194305118368) (lf 1612349146651181094) (lf 3473779)) (node (lf 828759099600830600) (lf 58829979639883) (lf 7584211051) (lf 14362402902))) (node (node (node (lf 647215) (lf 136355146301546) (lf 647215) (lf 647215)) (lf 12953460909) (lf 6241804357) (lf 3162371)) (node (lf 828750302635262088) (lf 68723839311901) (lf 6376087639) (lf 3408193)) (node (lf 10805829785) (lf 565315) (lf 16175145161) (lf 3473789)) (node (lf 129204227498147) (lf 7315529805) (lf 132507192090799) (lf 12886089792)))) (node (node (node (node (lf 1204359) (lf 128653061865496) (lf 1204359) (lf 1204359)) (lf 11611234469) (lf 6375989323) (lf 1085498367919587504)) (node (lf 1543675923) (lf 1515577) (lf 8120885321) (lf 3162383)) (node (lf 1946378261) (lf 4362592287) (lf 122060556337312) (lf 3277151)) (node (lf 8338730055520019054755) (lf 127007486189767) (lf 1071985919098699946) (lf 13422362629))) (node (node (node (lf 1105927) (lf 126456722931776) (lf 1105927) (lf 1105927)) (lf 4228243499) (lf 62127843434569) (lf 2039929)) (node (lf 172051) (lf 1414164371881812010) (lf 122610379350171) (lf 3178785)) (node (lf 12684861589) (lf 96716463925156082222497824) (lf 1053968771877191842) (lf 3457387)) (node (lf 11879637157) (lf 110514274869385) (lf 132507057873069) (lf 139271))) (node (node (node (lf 630813) (lf 136353804124246) (lf 630813) (lf 630813)) (lf 1450033) (lf 679955) (lf 139104597410012)) (node (lf 118208171548823) (lf 1548349) (lf 68725718605853) (lf 3522869)) (node (lf 14966595743) (lf 1597507) (lf 1071984270166999206) (lf 3375481)) (node (lf 1044936280432230536) (lf 120410282221763) (lf 62129856897071) (lf 15704342535))) (node (node (node (lf 1302663) (lf 138555109113976) (lf 1302663) (lf 1302663)) (lf 8855301943827497320592) (lf 761877) (lf 3227907)) (node (lf 50031738740763) (lf 106115557187741) (lf 6376054815) (lf 3211591)) (node (lf 12953329821) (lf 112713432342723) (lf 61030211084363) (lf 3408255)) (node (lf 129205167055019) (lf 14027432139) (lf 131407411994799) (lf 14362484822)))) (node (node (node (node (lf 1597587) (lf 105565599039546) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 14027448519) (lf 1085497268139327664)) (node (lf 5570256915) (lf 4362543129) (lf 598041) (lf 3293455)) (node (lf 4093911069) (lf 516155) (lf 843875) (lf 3375461)) (node (lf 11611185315) (lf 127008023044291) (lf 8389501035) (lf 14630469637))) (node (node (node (lf 581639) (lf 138551351017536) (lf 581639) (lf 581639)) (lf 7449600047) (lf 14027448521) (lf 16712106168)) (node (lf 86321931657363) (lf 105016045559963) (lf 122610245001371) (lf 3309863)) (node (lf 2214846491) (lf 11806208974138999439392) (lf 195720318304324) (lf 3375473)) (node (lf 15637815463) (lf 128106595131529) (lf 139104396091565) (lf 10201653272))) (node (node (node (lf 1417373) (lf 131956025983066) (lf 1417373) (lf 1417373)) (lf 11216124826914795126800) (lf 14698602707) (lf 1139544861982818492)) (node (lf 1253401) (lf 68723839311931) (lf 16980353243) (lf 3506487)) (node (lf 12819095703) (lf 13624713411) (lf 136905372803303) (lf 3473785)) (node (lf 58827831894059) (lf 129207314768067) (lf 61030076833871) (lf 16643981319))) (node (node (lf 1695903) (lf 169328817668132) (lf 6376054807) (lf 3449251)) (node (lf 10404369013426501156891) (lf 139101174472877) (lf 14967070879) (lf 3293515)) (node (lf 2617548835) (lf 112163609419908) (lf 61030076801067) (lf 1105925)) (node (lf 1053944579064422562) (lf 14027432133) (lf 1080995317645164718) (lf 15704342545)))) (node (node (node (node (lf 73733) (lf 126456320278586) (lf 73733) (lf 73733)) (lf 15906349229) (lf 14966972619) (lf 2007251)) (node (lf 14161191059) (lf 8120705081) (lf 52233044189259) (lf 3211543)) (node (lf 6241624093) (lf 516127) (lf 7181492323) (lf 3359079)) (node (lf 6912532515) (lf 8486466157489772093574) (lf 7584194637) (lf 15704342533))) (node (node (node (lf 1630343) (lf 128656283091016) (lf 1630343) (lf 1630343)) (lf 16040468655) (lf 132505178579145) (lf 208915598770268)) (node (lf 1677910035) (lf 105015911276699) (lf 999920078253801626) (lf 3260715)) (node (lf 2080595991) (lf 106115691323553) (lf 195720318058532) (lf 3482023)) (node (lf 15637880997) (lf 1044949476249747592) (lf 1135037413930401964) (lf 12886007872))) (node (node (node (lf 253969) (lf 131956831289446) (lf 253969) (lf 253969)) (lf 132503030849709) (lf 14698569875) (lf 25636356158)) (node (lf 720660063086346376) (lf 4362575917) (lf 16980353229) (lf 3440955)) (node (lf 1318945) (lf 14161633475) (lf 16712016103) (lf 3375485)) (node (lf 96218878664867) (lf 5167996997) (lf 7449927727) (lf 10200743953))) (node (node (lf 270353) (lf 1387141674337337364) (lf 122060220809414) (lf 3383707)) (node (lf 102815008776339) (lf 1135012671898730652) (lf 122610245099679) (lf 3375445)) (node (lf 6644129827) (lf 56630687899719) (lf 131407546245323) (lf 1089553)) (node (lf 7315234859) (lf 15906480325) (lf 1657386792662171696) (lf 16644186232))))) (node (node (node (node (node (lf 1204357) (lf 117657945423896) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 6376005711) (lf 132507192074449)) (node (lf 1450129) (lf 170428060712982) (lf 712777) (lf 3260685)) (node (lf 981871590655615122) (lf 35738356244511) (lf 14899970256) (lf 3391835)) (node (lf 11476983971) (lf 118210990497987) (lf 1071986469458690218) (lf 12483338298))) (node (node (node (lf 1220741) (lf 109964048269376) (lf 1220741) (lf 1220741)) (lf 4228259887) (lf 8781650092566125297862) (lf 134155586912434)) (node (lf 7748434236364146507923) (lf 16711622809) (lf 12765570287955625000986) (lf 3195163)) (node (lf 10805813397) (lf 105565935485086) (lf 15504007331) (lf 3359083)) (node (lf 15503581351) (lf 5436416071) (lf 8389500973) (lf 16644087928))) (node (node (node (lf 368657) (lf 126458199326806) (lf 368657) (lf 368657)) (lf 16040452263) (lf 712787) (lf 139104664527069)) (node (lf 84023517438318590189256710) (lf 855787295844155546) (lf 8389369947) (lf 3375413)) (node (lf 10805829787) (lf 869299194305052832) (lf 1612345298024710182) (lf 3506547)) (node (lf 1044936280432230564) (lf 58829979607107) (lf 62129856929871) (lf 14630838362))) (node (node (node (lf 9961593105864873607174) (lf 138554169589866) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16174686381) (lf 6241804309) (lf 3187075)) (node (lf 1269787) (lf 8389107757) (lf 6376087631) (lf 3440961)) (node (lf 12953329823) (lf 5167980613) (lf 16712016073) (lf 3539325)) (node (lf 129205167038635) (lf 6241755205) (lf 132507192058063) (lf 13422362641)))) (node (node (node (node (lf 1335431) (lf 131951596797976) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 6375989319) (lf 8892402629997261095088)) (node (lf 1812111379) (lf 532537) (lf 5839069209) (lf 3211535)) (node (lf 4093878299) (lf 532543) (lf 14899871904) (lf 3318163)) (node (lf 1351717) (lf 127008023060679) (lf 1941613) (lf 13422862408))) (node (node (node (lf 73735) (lf 128655746220096) (lf 73735) (lf 73735)) (lf 7449468971) (lf 62127843418185) (lf 25233924152)) (node (lf 1946361877) (lf 1414164371881811994) (lf 121510733439179) (lf 3211553)) (node (lf 14832607389) (lf 11806208975238779568176) (lf 7315677221) (lf 3285391)) (node (lf 12416508069) (lf 128107132035271) (lf 139104127639757) (lf 1105937))) (node (node (node (lf 9887797121271134814212) (lf 138552827412566) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62126769446959) (lf 6107619411) (lf 139104597409980)) (node (lf 118208171532435) (lf 4362575931) (lf 8389369933) (lf 3359031)) (node (lf 10671579287) (lf 5033730115) (lf 1044962122311188646) (lf 3408249)) (node (lf 1044936280432214152) (lf 129207314784459) (lf 7584211023) (lf 15704580202))) (node (node (lf 1433735) (lf 12550824099) (lf 1531274456344330260) (lf 3293443)) (node (lf 50031738707987) (lf 139101174472891) (lf 12913148743045081579550) (lf 3162443)) (node (lf 12953329817) (lf 918844288368394372) (lf 61030211084331) (lf 3441023)) (node (lf 129205167022243) (lf 13758980293) (lf 1080995317913796814) (lf 14630469649)))) (node (node (node (node (lf 1597603) (lf 109963645616186) (lf 1597603) (lf 1597603)) (lf 15906250925) (lf 14966989007) (lf 811091)) (node (lf 10109185061857406386195) (lf 8120705081) (lf 991257) (lf 3326223)) (node (lf 6241394717) (lf 4228341807) (lf 876643) (lf 3391845)) (node (lf 94569074278532) (lf 127008023109831) (lf 7315742797) (lf 14630821978))) (node (node (node (lf 1122439) (lf 117661166649416) (lf 1122439) (lf 1122439)) (lf 11879702699) (lf 132505178595529) (lf 136905574121656)) (node (lf 85771907383428) (lf 103916399648939) (lf 120410684874907) (lf 3162411)) (node (lf 2214846487) (lf 106115691421873) (lf 195720318304292) (lf 3408241)) (node (lf 12416508041) (lf 1044949476249747652) (lf 1135039063399416012) (lf 12482723847))) (node (node (node (lf 1679517) (lf 136354072559706) (lf 1679517) (lf 1679517)) (lf 11216124835161333661712) (lf 14430134467) (lf 7449862207)) (node (lf 18143619768341) (lf 4094124061) (lf 14832853149) (lf 3522871)) (node (lf 14966579351) (lf 15235326147) (lf 132506789404873) (lf 3539321)) (node (lf 58827831861283) (lf 981897982156300482) (lf 7449960527) (lf 16644104312))) (node (node (lf 1695919) (lf 169328817668116) (lf 12617996332616565440534) (lf 3482023)) (node (lf 102815008792731) (lf 139101174472861) (lf 14967038159) (lf 3178833)) (node (lf 2885984291) (lf 1630279) (lf 61030076604459) (lf 1089543)) (node (lf 1417261) (lf 14832771277) (lf 1076488969238724782) (lf 15704662122)))) (node (node (node (node (lf 172037) (lf 128655343566906) (lf 172037) (lf 172037)) (lf 8707709976289488486564) (lf 16040714443) (lf 2007219)) (node (lf 10403111059) (lf 8120639513) (lf 51133398278171) (lf 3227927)) (node (lf 10805813403) (lf 106115691405487) (lf 6913024067) (lf 3408231)) (node (lf 6912598055) (lf 8486466157489704943750) (lf 7584194605) (lf 15704563818))) (node (node (node (lf 9740205138888510980100) (lf 131954818023496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11745452199) (lf 16174948557) (lf 208915598770236)) (node (lf 2080579607) (lf 105015911211163) (lf 990912328639266970) (lf 3309867)) (node (lf 4228112411) (lf 106115557171361) (lf 1892455) (lf 3359091)) (node (lf 12416589961) (lf 1044949476249731208) (lf 1135039063399170220) (lf 13422362631))) (node (node (node (lf 385041) (lf 136354877866086) (lf 385041) (lf 385041)) (lf 12953460911) (lf 761939) (lf 210014103650366)) (node (lf 828750302635278484) (lf 4362575901) (lf 16980353181) (lf 3522875)) (node (lf 10625473221738958618640) (lf 8338874188302428700867) (lf 15638257865) (lf 3391869)) (node (lf 102816082665643) (lf 6241755211) (lf 110620845065368920025317422) (lf 10201735192))) (node (node (lf 401425) (lf 4228325415) (lf 122060220809366) (lf 3227913)) (node (lf 120407194820755) (lf 1135011022429847708) (lf 1004422578034032798) (lf 3424597)) (node (lf 11208532131) (lf 56630687883331) (lf 130307900137643) (lf 1187973)) (node (lf 3288703013) (lf 15906611405) (lf 1657386792661942320) (lf 16912449553))))) (node (node (node (node (node (lf 1335429) (lf 119856968712216) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 7449747535) (lf 132507057856721)) (node (lf 1712273) (lf 1396149973103722518) (lf 991319) (lf 3293453)) (node (lf 1286173) (lf 4362592315) (lf 122060556337312) (lf 3440987)) (node (lf 12013854883) (lf 127007083520195) (lf 1071986469458493610) (lf 12885426181))) (node (node (node (lf 1351813) (lf 117660629778496) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 1712209) (lf 16980582645)) (node (lf 1220629) (lf 136352328261784) (lf 12765570287405265141786) (lf 3244315)) (node (lf 12684894365) (lf 105015844126878) (lf 15772442819) (lf 3391851)) (node (lf 127005338427555) (lf 5436416069) (lf 139104396091627) (lf 16912449541))) (node (node (node (lf 630801) (lf 128657222615126) (lf 630801) (lf 630801)) (lf 16040583343) (lf 745555) (lf 139104664395965)) (node (lf 87421443301523) (lf 846779546229620890) (lf 6241869853) (lf 3391797)) (node (lf 10805829783) (lf 869299194036617376) (lf 131407143297191) (lf 3539315)) (node (lf 1044931881714614408) (lf 12175256455500821782594) (lf 7584211047) (lf 15435874311))) (node (node (node (lf 1302673) (lf 136355548954736) (lf 1302673) (lf 1302673)) (lf 132504104607917) (lf 5570600981) (lf 3195139)) (node (lf 32437539397651) (lf 8389107741) (lf 6376087583) (lf 3522881)) (node (lf 106113677893785) (lf 598085) (lf 1117024664621465800) (lf 3359103)) (node (lf 102816082649251) (lf 7315497029) (lf 132507192058031) (lf 13422960712)))) (node (node (node (node (lf 1597575) (lf 136349643374616) (lf 1597575) (lf 1597575)) (lf 15906218155) (lf 7449862223) (lf 1085498367919390896)) (node (lf 1812127763) (lf 466969) (lf 8120885273) (lf 3244303)) (node (lf 6241361947) (lf 4362592303) (lf 14765654176) (lf 3342687)) (node (lf 303139) (lf 118211393151171) (lf 7584194667) (lf 14362001413))) (node (node (node (lf 188423) (lf 131954281152576) (lf 188423) (lf 188423)) (lf 4228243495) (lf 12396576851988690042896) (lf 16712106216)) (node (lf 204821) (lf 1414163272302936090) (lf 121510733439131) (lf 3277089)) (node (lf 8117414157133615939732) (lf 11806208975238779568160) (lf 6644342821) (lf 3309935)) (node (lf 15637733541) (lf 114912455614601) (lf 139104127639725) (lf 1187975))) (node (node (node (lf 1286289) (lf 126458467762266) (lf 1286289) (lf 1286289)) (lf 62126769446957) (lf 6107586627) (lf 139104597278908)) (node (lf 711652314142883974) (lf 35738222026797) (lf 8389369885) (lf 3408183)) (node (lf 12819095707) (lf 5570617411) (lf 1071984270166769830) (lf 3424633)) (node (lf 1400875) (lf 120410416439491) (lf 7584210991) (lf 16107044871))) (node (node (lf 1695879) (lf 12550824083) (lf 1761367) (lf 3350935)) (node (lf 10404224882845128286226) (lf 139100906021037) (lf 14967070935) (lf 3195211)) (node (lf 7084274890716363292816) (lf 109964384813188) (lf 59930565173291) (lf 3473791)) (node (lf 837765199746654370) (lf 14832738507) (lf 1080995317913796782) (lf 14630920282)))) (node (node (node (node (lf 873787397950718084) (lf 117660227125306) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 16040730831) (lf 24831082578)) (node (lf 10134659219) (lf 8120639513) (lf 8120770585) (lf 3358995)) (node (lf 4093878293) (lf 4228341791) (lf 811075) (lf 3424613)) (node (lf 1368103) (lf 7896134315035445444742) (lf 7315742765) (lf 15435874309))) (node (node (node (lf 1237127) (lf 119860189937736) (lf 1237127) (lf 1237127)) (lf 11879702695) (lf 16174948559) (lf 16712007864)) (node (lf 85772108734596) (lf 103916399648923) (lf 999920078253867210) (lf 3195179)) (node (lf 4228128799) (lf 106115691421857) (lf 195719646969892) (lf 3441009)) (node (lf 15637815461) (lf 936859236700815496) (lf 1135039063399415980) (lf 12483354682))) (node (node (node (lf 1679533) (lf 138553095848026) (lf 1679533) (lf 1679533)) (lf 11879702701) (lf 14430134419) (lf 25636487262)) (node (lf 84626873552489231146975240) (lf 8389107771) (lf 139103053766861) (lf 3359035)) (node (lf 14966841503) (lf 13624729795) (lf 16175145191) (lf 3187075)) (node (lf 10994520702001000833058) (lf 1053955576194228418) (lf 7449960495) (lf 16912449543))) (node (node (lf 927837191354318982) (lf 169328549068820) (lf 122609976631495) (lf 3514795)) (node (lf 120407194837147) (lf 864795044787617948) (lf 14967038111) (lf 3211601)) (node (lf 2886000675) (lf 56629748359235) (lf 13355938164705535475786) (lf 1106053)) (node (lf 3020251173) (lf 15906513101) (lf 1974385) (lf 16107044881)))) (node (node (node (node (lf 303109) (lf 131953878499386) (lf 303109) (lf 303109)) (lf 1433647) (lf 14966972615) (lf 1859795)) (node (lf 12013723795) (lf 12953526425) (lf 52232909905995) (lf 3277079)) (node (lf 10537361557) (lf 106115691405471) (lf 7181459523) (lf 3424615)) (node (lf 10847144907794593103878) (lf 1646665) (lf 68727060930637) (lf 16107044869))) (node (node (node (lf 13490135177) (lf 136352864600136) (lf 13490135177) (lf 13490135177)) (lf 12819226795) (lf 16174948553) (lf 208915598639164)) (node (lf 5838675991) (lf 102816351084699) (lf 999919527894007962) (lf 3211569)) (node (lf 6375596059) (lf 7121298999747529801888) (lf 61029808365607) (lf 3391859)) (node (lf 15637881009) (lf 1663051) (lf 1957999) (lf 13422878792))) (node (node (node (lf 647185) (lf 138553901154406) (lf 647185) (lf 647185)) (lf 16174686383) (lf 680005) (lf 210014103650366)) (node (lf 828746454143238280) (lf 8389140541) (lf 1135028616763637916) (lf 3350935)) (node (lf 10625612834976808796176) (lf 1613893) (lf 136905372803273) (lf 3416479)) (node (lf 129204361732267) (lf 5436448837) (lf 132507192090855) (lf 12482723857))) (node (node (lf 663569) (lf 4228325399) (lf 118211594469526) (lf 3178765)) (node (lf 120409073901723) (lf 1135012671898615964) (lf 14967087265) (lf 3359063)) (node (lf 11476967587) (lf 56630687948871) (lf 131407411962027) (lf 10200743941)) (node (lf 4094042157) (lf 8707854109071898132676) (lf 1657386792527724592) (lf 102264782405656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1532436c03f0391 0xd4c2c1486f8346 0x1da43a5487186aa 0x21ce30b862d0e7a) (w 0x18ec43ac6730ec1 0x21e6346806490ef 0x19433387590d19 0x66c0ce887b8006)) (q (w 0x21fe1e7835c90fb 0x18f2440c38d08f5 0x22162cc888385be 0x162443c3130cb1) (w 0x1b32444c5af0b5a 0x1d5c33f488b8ed2 0xc446c04d0cc6 0x149c1e98588911f))) (q (q (w 0x198e33180029123 0x134340c6690d01 0x62a44ac68d1127 0xfc402c48978486) (w 0x22662c2858b0436 0x16244dc2f11111 0x644446489d89ae 0x1b1c13a488d8006)) (q (w 0x2fc141489f8ce2 0x228e33a87189143 0x40425c48a58a66 0x1c8639d8720914f) (w 0x22a606180c110f9 0x1c54455c75f0e99 0x188c15b84b8915b 0x22c61f8864a915f)))) (q (q (q (w 0x193c459c61d0581 0x22de1f884bc916b 0x1c9245cc24700ed 0x22ee3ad87258ed2) (w 0x22f628a85930aed 0x22fe0d1855b0a99 0x230628a858f0af1 0x22e2461c1ed0b15)) (q (w 0x145c00148b98842 0x22c2334c6690cce 0x111c30b48b187de 0x231e2898534918b) (w 0x1c6a464c3670a6d 0x1cb435d48cb8ed2 0x1b1a466c6a90d77 0xe342a648ab9156))) (q (q (w 0x23463a8876c919f 0x234e00f801d04ed 0xaac36bc67b0dad 0x1ac63a486b091ab) (w 0x150246bc5130a6d 0x1d4439b48d986f2 0x232c3a548db8e9e 0x237e3b4876691bb)) (q (w 0x238e32c88e18e96 0x1b2a472c2f300b1 0xf4c25f46cb8cf2 0x19ec3b3865891cf) (w 0x23ae134834891d3 0x11f2476c43f0a19 0x19c438e48ef89c2 0x23ce270865a91e3))))) (q (q (q (q (w 0x1d7247ac4f708f9 0xa8431848f78ebe 0xf4425f46318ab6 0x1da439e44f989f2) (w 0x18fa47cc6170d8a 0x9a41a348fb85a6 0x19ec3b3865a91fb 0x24062e6865691ff)) (q (w 0x1a34352c7590d49 0x1962346c06501e2 0x11f2481c65b081e 0x1d3c31649058c36) (w 0x1d4437249078ce6 0x1d2c31649098e9e 0x1d9c486c67b1217 0x1a8a488c659121f))) (q (q (w 0x19cc3a746a38eae 0x245630d862e9227 0x1b3636687690dc1 0xa0248bc38d0901) (w 0x19ce3b686730da2 0x196248cc55f0c5d 0x171c47148d191a2 0x16cc02c48e38c5a)) (q (w 0x24763af87149237 0x195a48fc4ef08f9 0x1d7c3634921921e 0x248e20386568d8f) (w 0x1502492c6c70dc5 0x154c317492786ea 0x24ae12180769253 0x150a496c38d0a91)))) (q (q (q (w 0x1512497c5130b8e 0x144c2a049318a26 0x1b2249ac5c71267 0x16c448d493790ea) (w 0x24ee2d886129273 0x235e010801f11ad 0x195a49ec8df0e25 0x404164493f8bb2)) (q (w 0x250e2cc863a9283 0x247a4a2c8d70f2d 0x18842c2491f88a6 0x252616b82ac928f) (w 0x19be032866f0d29 0x101449146958e1e 0x248e2cc863c8e1f 0x146c4a5c37b0a81))) (q (q (w 0x196433a876e929b 0x232c38946758e32 0x1bfe3b486fe8e33 0x1d6a4a7c30d0cb5) (w 0x254e31d895191be 0x14842a449558cb6 0x2566186865892af 0x15424adc5930f35)) (q (w 0x16fc490495d832e 0x25862f2854892bf 0x258e27a83890901 0x2596309823b0c11) (w 0x246e09483fd1235 0x23aa4b3c5bf0cad 0xe2c2a4496982da 0xa7c0b680e092d7)))))) (q (q (q (q (q (w 0x227626c889c92db 0x25be0a381530689 0x192c32682f31139 0x25ce17a864e92e3) (w 0x16cc2d8889d00b2 0x21c286497592e2 0x179c30849778106 0x25ee1fc837092f3)) (q (w 0xff402c84dd0b75 0x25861ca896092fb 0x25fe0b584dd0a11 0x26062f381a70a95) (w 0x23924c1c45309bd 0x27c06748e585ea 0xbec02982f8813f 0xd4c1f6837085f3))) (q (q (w 0x1bb63ab86ec85f7 0x223a32ec3070cb9 0x3a407683c50782 0x7440ea84a50946) (w 0x1a4c386872e878b 0x13e2397c0650bba 0x21dc38b44f988a6 0x2bc13a49858a66)) (q (w 0x262616f863e930f 0x198a4c5c5930c75 0xd9c29946638cca 0x1d3e43b874e8ccb) (w 0x9ca33fc67f0099 0xcba43bc29b059a 0x2b413a498d859a 0x263e2e88958815b)))) (q (q (q (w 0x199a44ac89500c9 0x163c29946678eb2 0x1b424c9c5151323 0x18f2468c28111a2) (w 0xc0c14149958b26 0x14ca4ccc0bf132f 0x17442a1499b86ca 0x21d643a8716933b)) (q (w 0x17442a0499f932a 0x19e633c86e69343 0x14d2373c3d7097d 0x1c5429a49a38a2a) (w 0x193a38ac74d0ce2 0xc0432d49a589a6 0x26a622d8102934f 0x1fea4d5c5c30cad))) (q (q (w 0x12243ee49ad890e 0x26c624287e6935f 0xeda4d9c30d0505 0x12141ba87e706e2) (w 0x1b4c33b870108ea 0xa2c15187e31366 0x344009809701c6 0x19c3d780510efa)) (q (w 0x111404380830102 0x1fac4d780b90fd6 0x19e3f589ad09c2 0x1f9c2ac839d076d) (w 0x1443be8371090a 0x21c04080690f5e 0xef44d840698fd6 0x204028877d06e2))))) (q (q (q (q (w 0x2d40098069010e 0x1df424487dd01b6 0x1fac0418081009e 0x19e3f589ad00ce) (w 0x1a600880130a55 0x20633d873d0c2d 0x150a295c2cd0559 0x137a0cdc5130336)) (q (w 0x19c028804f09de 0x19ec3b3894e809f 0x146270829b1216 0x15c42df85830fe9) (w 0x185c32b83bf0a22 0x1c0c39e87670946 0x15c622384e1121a 0xd1233bc2910c59))) (q (q (w 0x20c2b88649134e 0x13c27084c1010a 0x1d9c03384ef0fde 0xa4433b874b0cf6) (w 0x18ba028c0510fc6 0x15c631380678ab6 0x1db4324c7510e3d 0x1c0624987e68da7)) (q (w 0x253a368c7510da1 0x1cfa339c30d0ce6 0x204389471f91e2 0x159438087dc8e7b) (w 0x189c319862f054a 0x13e02780510ff6 0x14ca028c0af04ed 0x1a431247018b1a)))) (q (q (q (w 0x1f8e29488c28f5f 0x1f9e2e0851b0a81 0x18fc3f5c9070ec1 0x1fd63a7862c8fdf) (w 0x18ec3fdc9510cad 0x23c64a8863e9187 0x1cca483c5f30b05 0x17e43b3890d8ed2)) (q (w 0x1d9436582728ecf 0x18b42cc874e934f 0x19c43ae863a8e9f 0x19ec3ad863a8ce3) (w 0x1584317467b8e36 0x26b614d862c8ebb 0x190a4d7c2d70c7d 0x166429949b18b32))) (q (q (w 0x22ee45d85789367 0x26d600981010dcd 0x1962347c68f00c9 0x1cec39c49b7860e) (w 0x26e61c9847a8e73 0x195a4ddc1a30a95 0x16fc2c249bd91c2 0x144c2cc8664937f)) (q (w 0xe4c06784828ccb 0x28408149c18026 0x27162c082c89387 0x1b9a4e3c5990bf1) (w 0x1b52373c013013a 0x16fc49946d58dd2 0x166433d89349393 0x272e2c084be8cf7))))))) (q (q (q (q (q (q (w 0x1cd238bc7510e2d 0x1bf2338c5f90ce2 0x144c4d946fd8ea2 0x150438c85329367) (w 0x27361a983d68e33 0x1a2a452c8a50e85 0x1c7c2a0468b8eae 0x216238fc37b0c2e)) (q (w 0x23124e7c5130a2a 0x23161b388a5914a 0x185a495c0391255 0x189c317473f8e7e) (w 0x274e181828093a3 0xbda4eac5910bf1 0x1624ebc05500ae 0x221a4ecc4db09ba))) (q (q (w 0x13ac32d47678ece 0xc824eec31b13b7 0x16e2190c32300e2 0xab2191c05500a6) (w 0x28c3d749df8626 0x16d402b85b68147 0xb0409088988b6b 0x23dc39a45b78592)) (q (w 0x27862fd87af8c7a 0x160a4f1c5130a85 0x10fc30849e58b52 0x27a62b2863693cf) (w 0xeda38dc90d0e35 0xfc4b6490d884e 0x59407f815892db 0x24361ba890c82b3)))) (q (q (q (w 0x195a4f5c4530c49 0x7b416049ed89c2 0x27c62e8865693df 0x3824f9c9510c79) (w 0x61416049f5807e 0xdd41dd4187830e 0x27e60bf819493ef 0x27ee04c811f0169)) (q (w 0xb024fec1eb0581 0x1a0435f4947928e 0xa340c251009a 0x158c4f346678cce) (w 0x156c31b49e784d2 0x1ebe3d785f893ff 0x1842500c5610c6d 0x18da501c60b07ee))) (q (q (w 0x164431e4a058542 0x1343868686940f 0x282608c82748d0f 0x8c611982310501) (w 0xb02119c68b00c9 0x16ac02c468b83ca 0x246c3274a0b8b52 0x10f4285491b8c9a)) (q (w 0x283e0a882c2941b 0x1b22393c75f0e4d 0x284613986c98ea2 0x26aa509c57d0979) (w 0xfc0714a1591be 0x28661c683b4942f 0x2282395c73b0e55 0x114c23d473b851e))))) (q (q (q (q (w 0x14842f485829437 0xf842fc4a1d87a2 0xe861d085f8943f 0x288630584170c25) (w 0x288e21184150c21 0x19320b3c1670691 0xa845004a258b4e 0x289e0b6850e9403)) (q (w 0xbfa514c3950aa1 0x8241354a2b80ae 0xbee01482fa945b 0x27ea4e6c3ed1399) (w 0x9c0ca49fb804a 0xdce0148372832b 0xdc21b6c02906d9 0xe40d443718052))) (q (q (w 0x9ae042826a8353 0x34205bc025016d 0xdc06740d1806e 0x22e601d88b8819f) (w 0x5ba020c0350081 0x9405a416f8106 0x11060438440816b 0xe621b7c02906dd)) (q (w 0xec1cd43998076 0xe5e01d83968737 0x27a1cec03b0739 0xa44bd409f806e) (w 0x2160428a2c92f7 0xf24fcc20b13f1 0x149445f403d8036 0x10be03f842e917f)))) (q (q (q (w 0x67a1c0c0330701 0x1f4128419f8062 0x57603d815c84a3 0x9520afc07b02bd) (w 0x1f4129425580fa 0x31601780c484a7 0x27d24c0c5251301 0xa944f44a2d854a)) (q (w 0x25362e0894c945f 0x27024dac45b1369 0x116c37349c1801e 0x28605080a28dcf) (w 0x21f2051c0831235 0xbc454487d8062 0x1c6628987189153 0xa48dc5151189))) (q (q (w 0x19b4001466b8cd6 0x19b6342804c8007 0x132341c6830099 0x1a44032404d8d12) (w 0x19634980648d0b 0x185a04ac6970129 0x1d0430b46898e86 0x1a4e3a286168d23)) (q (w 0x1c2230bc7470c2d 0x1ba436e46978e22 0x1ba63b487028dbb 0x1b6204ac7690129) (w 0x1d7c38246d98ebe 0x1c163af873e8e07 0x1a62348c7510d21 0x1d5c35a46998eae)))))) (q (q (q (q (q (w 0x1ade3ac86b68d6b 0x19f2377c7590ddd 0x1d2434e467d8e92 0x19ae3a4866a8d3b) (w 0x19b2360c72d0d81 0x1cb4342466d8e5a 0x1bce38686f28d0b 0x192001c70d0005)) (q (w 0x1b7c02640658e1a 0xde01b8016809b 0x5a037c06f002d 0xac00b46df8ee6) (w 0xd601a80168057 0x5a01cc039002d 0x1ac00b403b8076 0x1b6036801680d7))) (q (q (w 0x5a384c7ad002d 0x1edc00b470d8f8a 0x1cb63e480168e23 0x5a39fc7b3002d) (w 0x1f3400b47418f7e 0x1d163ea80168e87 0x5a3a3c7d9002d 0x1f0c00b47498f76)) (q (w 0x5e3e880168ea3 0x1da005c00b00ed 0x3c03b400d801a 0x1de3bb8076801f) (w 0xb603c802d0079 0x21201ec0230081 0x9c4fc4041846a 0x1e600c86de804f)))) (q (q (q (w 0xd2015c7750055 0x1dec38440358046 0x1de3be8076810b 0x1c4211ac7950e19) (w 0x1e6439646df8f0a 0x1c363c0873e8e13 0x1d0a388c78d0e81 0x1e943a2472d8f3a)) (q (w 0x1d063d487468e7f 0x1d423a1c7890e91 0x1e8400b47458f22 0x1d1e22a89c0802f) (w 0x162a366c6cd0659 0xd723a4c583041e 0x1d242de475187a6 0xe42a847578b06))) (q (q (w 0x15408147598076 0x1da649b863c8ebf 0x201a3b9c2090b09 0x148c2a44777817e) (w 0x1e16189865a8efb 0x1e562cc859310c1 0x204a3ccc5150a65 0x164c299479d929e)) (q (w 0x40a3d6c9cf0f53 0x17042bb47b382a2 0x1e763c2879c8b83 0x1ffa3dbc51b1339) (w 0xdc23f47bb8f0a 0x1d240f747bf8076 0x1f0e03a841b0b16 0x16123e2ca0b0b05))))) (q (q (q (q (w 0x20823e4c1ed1416 0x69c2a847cd8f0a 0x904122818a8fa3 0x1f660f685b68fab) (w 0x267620a841f0775 0x19da4e0c1df0b0d 0x28c63b689f99226 0x1c14519c5131089)) (q (w 0x28de2898704946b 0x18ca51cc7050ed5 0x1a743474a3b8546 0x193c17a8888947b) (w 0x15643174a3f8c96 0x290e076888e9483 0x291618b83151129 0xa0a523c76b0cad))) (q (q (w 0x1bb433f4a498626 0x29362e889209497 0x2252527c44f0e09 0x19aa528c7f10f8e) (w 0x112c3314a5388a2 0x171c4434a558892 0x1854233853694af 0x1b743b84a5984ee)) (q (w 0x29762e1888694b7 0x273252fc5df0a91 0x22243264a618836 0x8b6116868c94c7) (w 0x1a36007800b0071 0x9d2532c14b0689 0x29a616a8a678162 0x1612535c4450d21)))) (q (q (q (w 0x9d2536c52903c6 0x147c3484925924a 0x13644b9451f8892 0x29be28a884692e7) (w 0x29c641685c3105d 0x233607888cd03b1 0x14ea539c5c71055 0x28f40624a7586ce)) (q (w 0x1b6a51ec2830462 0x3941564a779226 0x12e453dc2cb14f3 0x39425c4a7d8ca2) (w 0x2a0628a886294ff 0xa0c32d80b911dd 0x7ba477c6cf0ed6 0x112c3334a83830a))) (q (q (w 0x14643344a858892 0x2a1e2aa892c8cd3 0x2a12544c3691129 0x1c843444a8b831e) (w 0x2a3e0588278951b 0x1b122b9c57303b1 0x154c31b48d591aa 0x15be2b781d89523)) (q (w 0x18f2549c5d110b9 0x3439f487590ea 0x2a5e35280f0952b 0x4ee09d808f01e1) (w 0x18f254cc9510cb5 0xc5443c4a9b8b4a 0x7ec1554a9d862e 0x161216cc2d90c7a)))))))) (q (q (q (q (q (q (q (w 0xb540564a9f839e 0x2a861f48892815b 0x8b2551c2d51411 0xab415580ab027e) (w 0x1a14357422d84ea 0x2a960a884bc8d5f 0xf7625283dd094d 0x2282553c5290c49)) (q (w 0x2a9425b4aa98626 0x2aae20c83d6954b 0x2ab61a883a906d9 0x196a557c7b30979) (w 0x144c3484ab1860e 0x2ad62c7882c9567 0x248a1c0c6eb0701 0x24dc13a46eb85ae))) (q (q (w 0x2ade12885fe926f 0x15ba55cc6c904e9 0x1abc0ae417b82f6 0x19f633e86828adf) (w 0x1abe1a983ed06d9 0xa022d0c5a10c79 0xf342204abb832e 0x2afe2488840957b)) (q (w 0x2a3a560c4911049 0x13bc28442d585aa 0x146c3824a8f89a6 0x2b162e186589587) (w 0x247a563c61b08f5 0x2b260b28103013a 0x28fc53182f313b1 0x2b3628a80809597)))) (q (q (q (w 0x114c5478ac90971 0x20f2564c97f09a6 0x13c2874acf8922 0x13e4bb8083010e) (w 0x264a041c485107d 0x173c32c408786ce 0x17f218ac31512ef 0x26aa568c07f00fa)) (q (w 0x2b564c98ad3927a 0x28fe51f84dd1595 0x2162565c6f5085d 0x2b5e32b89ab0b8e) (w 0x142428784150881 0xd5c20c839695b3 0x1a5634a84ec95b7 0xbda56ec4851081))) (q (q (w 0x23a43704adf8436 0x2b8e14c898695c3 0x1d92572c16d0a11 0x1ba425147658dba) (w 0x18e431446e98eb6 0xaac2b6865895cf 0x10ba574c6db0eda 0x224c38783670dee)) (q (w 0x23a6474875a8def 0x7de0ba81f703b1 0x9d2455c8ab04e9 0x13bc5644aeb88d6) (w 0x2bb6133860e9593 0x1292577c43d0a09 0x10f428744a5888e 0x143c19e863295e3))))) (q (q (q (q (w 0x125c246884a867b 0x2bce2ef854a891b 0xda57ac16d01c5 0x9d257bc00d001e) (w 0x8bc14240a98152 0x50c43c4af98506 0x1cb257ec40d15f7 0x33a57fc5230a4a)) (q (w 0x1c6c2fd4b01829a 0x16641178225125e 0x1c5c332471b8b8e 0x2bf2581cad10e6e) (w 0xd9408d871b1126 0x18ec31e86590406 0x237c463853311ae 0x1cd4399871711ee))) (q (q (w 0x171c28985990e6e 0xe942fc43658066 0x2c0c2e3859906ca 0xe8429943658b8e) (w 0x1db43b787170e72 0x144c2cc83650cae 0x220c12843658b8e 0x88c08d88930d7e)) (q (w 0x2b442fd820307ca 0x235c497863b0c7a 0x23dc39c88c70a66 0x1dac3b787170c92) (w 0x171c28985990eda 0x10341ef842e8743 0x18ec1f0842e874b 0xe9429988a30ec6)))) (q (q (q (w 0x2b442fc82330dea 0x1c6c0a185130b32 0x10341b280330cb2 0xd962e383a10cae) (w 0x23dc29984690c75 0xd9439b87350e2e 0x1bda1b2c5130b32 0x2b442fc811b0406)) (q (w 0x23dc39b88c70c7a 0x192401083e5123a 0x150438c867b0e3a 0x144c2e383a106ca) (w 0x146438243658b32 0xe961728a9a8743 0x223233dc52114bd 0x146434846f7831e))) (q (q (w 0x4b41f780588e37 0x223630d84b9097e 0x141a39ec73d0a65 0x236c3164a5f828a) (w 0xb2254dc5f911b7 0x1b3a57ec2c3041a 0x1c14367489f913e 0x2c1638b85329607)) (q (w 0xe72583c43f0a1d 0x10fc1dd439d86a2 0xc0c58182829613 0x2c362af83bc9617) (w 0x2c3e02a80530b75 0x1d6a4d1c1911345 0x53c25f4b118102 0x2c562ac83969627)))))) (q (q (q (q (q (w 0x253a58bc54b0aa2 0xd943844b1989c6 0x2c7624487909637 0x141a3b4c76904e9) (w 0x18743174b1f82b6 0x12e4580891e9643 0x8d6262823509de 0x18ca58dcb1b002d)) (q (w 0x14643314b23854a 0x124c3c64b258a2e 0x1c2c24384ec964f 0x1c5431644ed8d0a) (w 0x1c5621f83bc8e17 0x1c12594c16d0691 0x18b439f4b2b88c6 0x2cbe1868280965b))) (q (q (w 0x1962598c1eb0b09 0x2bd2599c3190462 0x1cfa57ac0250046 0x121c39f4b35892a) (w 0xcc4089832c966f 0x2ce617682c08227 0x18ea1a6c34d078d 0xa8c57a4b3b899a)) (q (w 0x2cfe1508632967b 0x2d0e3a08b418c4e 0x1c3257ac29f15e9 0x1c0028af5092a) (w 0x8c38a4af58012 0x2f414147158052 0xb942d040bd8636 0x2d161f2863a8b43)))) (q (q (q (w 0xc6c14181410cb5 0x2d262ea8232968f 0x1e025a5c55f0c6d 0x2d362498b3d967a) (w 0x157c5a7c5591635 0x2d460048007000a 0xee438a838d1635 0x1c44014802316a2)) (q (w 0x240028007169a 0x1e442448b3c8053 0x2d0c57a87a50052 0x1c0028af50f4a) (w 0x159459340298012 0x2bd631387918c5e 0x26c43d0855f0e29 0x1c00284930e22))) (q (q (w 0x9d436487610012 0x1d0416f828d015e 0x14003800915ea 0x1d0238ac0290f12) (w 0x1e4430d8627046a 0x1c00287150982 0x8d658e80d30012 0xb0a38ac2410591)) (q (w 0x8d459a479185fe 0x8d60048007000a 0x1e8632d89030d29 0x3424d8c55b0c69) (w 0x1406f80e3028e 0x263257ac0250046 0x299a4c6c28d0606 0x30c1414a6785ba))))) (q (q (q (q (w 0x2cda58dc28d0616 0x2c760048007000a 0x19ca593c2df0659 0xa9457a4b3589c6) (w 0x8d43c08b1d08de 0x138c54c898895eb 0x91c1924a99898a 0x2cde33c898c963b)) (q (w 0x5e459ec6b1033d 0xa045a3853f0d1e 0x237c44586591206 0x1dd43a6874b0e0a) (w 0xa9439f862d0ef6 0x8d43c0828d043e 0x1c0148789061a 0x1cfa5a1c0050012))) (q (q (w 0x1c00282a50922 0x1e3411a87810012 0x110c5a180770712 0x37c23e848102c6) (w 0x1d14012802301b6 0x14004800715ea 0x2c8a03bc2350f02 0x1d54596878d8c4e)) (q (w 0x1dc05c82830daa 0x140048007051a 0x1e2418682350f02 0x189c3d240778052) (w 0xcbc165864f0c5a 0x2e406d815b09fe 0x1b4448986790506 0x8c4a7876d0ee2)))) (q (q (q (w 0x8d43c0828d004a 0x13840148789061a 0x4e444a407780ee 0x8141f48115044e) (w 0xcbc32d86591206 0x220c4c48273164e 0x23dc36386e50eda 0x1dd400c86cf0da2)) (q (w 0x28f200cc2df0ef6 0x19644818b470116 0x1b8436488df04ea 0x36c0ad832f0dca) (w 0xc3400c82830172 0x1dec3ba80250046 0x8d43c08af5051a 0x2403b874105be))) (q (q (w 0xa43c48005000e 0x1e2068540800b 0xb6c13981fd0659 0x66262863e8013) (w 0x1c12011c08b111d 0x88c19640258896 0x1de0b982728053 0x141a014c22f0051)) (q (w 0x23dc37140db82ca 0x196a0fec63d02b7 0x160a11ac1370272 0x196a16dc4b70846) (w 0xc4444a477589c6 0x1e062e886588ef7 0x120a3c4c365002d 0x180428547a58732))))))) (q (q (q (q (q (q (w 0x1694170863c911f 0x14842f58b3085c3 0xda41b186f695eb 0x190e16f86428def) (w 0x2cb627583110cbd 0x154251fc005147d 0x1d643844b438a42 0x2bea5a6c5bf0b8e)) (q (w 0x145a64afb880a 0x2d460908102969b 0x1c425a9c4e30cad 0x1444d4b558916) (w 0x222600288889137 0x16244cc0051131 0x1444e4059800a 0x25d60028974913b))) (q (q (w 0x24e2472c00511c9 0x144be4939800a 0x282e0028a0a92fb 0x27622dbc0050b6d) (w 0x1405149d9800a 0x1d6600287588147 0x1efa01dc0050075 0x1401c47bf800a)) (q (w 0x1be002806e8073 0x1aa01bc005006d 0x143e2406b800a 0x1b6002806c8f8b) (w 0x1f223ecc0050fb1 0x1434647c9800a 0x25c600289708d1b 0x2bda531c00514c5)))) (q (q (q (w 0x144464af7800a 0x93e1278894800b 0x1c32446c28d0501 0x1f74006800f0016) (w 0xa042df895c8e1b 0x264a3eec313110e 0x9ca4aec62d115a 0x7c29d4b578a5a)) (q (w 0x89c43c4b598042 0x89e32c8903046a 0x152a5adc2690c25 0x10fc2824b5d834a) (w 0x192c178893896bf 0xbbc3264b618c9e 0x2d8426e89d91272 0x294e2278a5296c7))) (q (q (w 0x2d961fe812d00b1 0x91c19380730be1 0x2da6296870496cf 0x16da112c22512ed) (w 0x14a42bd8219112e 0x25de0f68588912f 0x22225b5c58f0aed 0x9a43054b6d85ea)) (q (w 0xeec1ce83bc96df 0x38404b80d096e3 0x173c32f4b7381c6 0x40425e4b758632) (w 0x2de61aa837096ef 0x26125bdc4c50c75 0x164c29a49858b32 0x2dfe08082c696fb))))) (q (q (q (q (w 0xcb25c0c8ad0a6d 0xf4c25b4b838402 0x2e1e18688a0970b 0x2e26202840f0bf1) (w 0x19625c5c2d30c79 0x229a5c6c30f0bb6 0x2bc13d48a788b6 0x173c18c865884f7)) (q (w 0xb7c44f8b86971f 0x93a5c8c293015e 0xa54143424f849a 0x2e4e267863e850f) (w 0x17cc2c24b9585c6 0x2e6616f8274972f 0x24425cdc115065d 0x2e761868911852a))) (q (q (w 0xe625cfc5a70c95 0x5f40ca4ba186ae 0x19fa5d1c1cd0396 0xc4432d4ba58b3a) (w 0x2ea60ff8252974f 0xe76586839d0775 0x19ea478c8f10cb1 0x278a5d5c38d0aaa)) (q (w 0x2eb62ed8659045e 0x2d25d7c6270c95 0x29543824bb18022 0x7b42c24bb38cfe) (w 0xede49383b6976b 0x18f2493c30d1119 0xa3c13a4bb785ae 0xb5c3b44bb9815e)))) (q (q (q (w 0x2ef64498afa9777 0xa025dfc28d04e5 0xbb43274bc18626 0x1a36006868c9787) (w 0x1d62495c04f1255 0x13c005800f001a 0x1d0a4b5c96b178b 0x13c006800b001e)) (q (w 0x2c0078708978f 0x2bfa5e4c04f001a 0x2745804aff8a42 0x2e8620c8ba09603) (w 0x5ea541c23d1505 0x14a44bb417b83f6 0x1f4629287d083f7 0x26824bbc07f15f5))) (q (q (w 0x108c3e149a18a36 0x2bee28a8b6a8f87 0x1bda528c79714a1 0x1d42f746f7803e) (w 0x165c4d145ed8bda 0x1eb62b487ac8bdf 0x1a324d1c293170d 0x2dae122868d809e)) (q (w 0x7325c3c03f0395 0xfcc1b84bcb807e 0x1d021dcc3b90776 0x13c006800f0016) (w 0x227e44f88a0979b 0x16da5e7c389158d 0x13c30e861903d6 0x1f9e54687e68b6f)))))) (q (q (q (q (q (w 0xeae1d583af07fd 0xebe06480b501c5 0x2bda546c5130a65 0x40a57bc04f0016) (w 0x48c0814bd1813a 0x2f4e30d84bf096e 0x265a5eacb110c75 0xfbc1eb4bd7851a)) (q (w 0x2f6e2af83b497b3 0xd9c5eec37b0e31 0xeec1a8897a97bf 0xa845a54b0d961a) (w 0x1ea628a87a89697 0x2e2c5f0c9511561 0x16444b806c97c7 0xf4c1e680f90202))) (q (q (w 0x174438c4be5809e 0x107c4954be786f6 0x1fee3fd898a97d3 0x2fae382876b0cc1) (w 0xd9c38c4bed8626 0x26dc4a88b8a97df 0x31e063806a97e3 0x221a144c3130511)) (q (w 0xa9450b4bf38ed6 0x2fde26a84b897eb 0x2921cec1bd0739 0x3dc5fb4bf982a6) (w 0x336066806a97f7 0x19fa5fec5630c25 0x5b428646b58d6a 0x30062b18b8697ff)))) (q (q (q (w 0xb1a601c4e1158d 0x2f42602c61d01f2 0x15744674bd1829a 0x301e2ad854a919f) (w 0x13c1e68bfb00b1 0x2fde30d8bf697f7 0x302620c835707a9 0x161c294823f03dd)) (q (w 0x3c36f4c0b8b06 0x1b7e027800d0016 0x16242c1824103dd 0x283e0ab8a0e981b) (w 0x303e02788890b09 0x142428683f50881 0x3046186882e87eb 0x2a56027800f1529))) (q (q (w 0x652054c2990151 0x14545be4c13842e 0x3401d854e96fb 0x13c346800b001e) (w 0x45c1f38682982b 0x45e13982770a6e 0xb0c0f280f900b1 0x9de027861d0582)) (q (w 0xf9e224844b10f9 0x222244dc04f1135 0x13c44c4889809e 0x16602780589133) (w 0xf245cc04f1171 0x13c44e403d809e 0x25d60278974913b 0x24e2472c04f11c9))))) (q (q (q (q (w 0x13c4be4939809e 0x282e0278a0a92fb 0x3a4ecc04f13b1 0x13c005400f809e) (w 0x36027800c8017 0x1f623e2c04f0f89 0x13c3e447d9809e 0x25c602789708f93)) (q (w 0x12531c04f14c5 0x13c51f4005809e 0x2d860278b60947f 0x2d925b1c04f16c5) (w 0x13c44b4b65809e 0x13e0278b6c912f 0x26da5b6c61f1101 0xb0260bc62d11c2))) (q (q (w 0x81c5c14c1983c2 0x1964481872e840f 0x26542c988ba8e5f 0xfc42de48bb8a2a) (w 0x1f8c2c2889b0436 0xf0444a4b838c3e 0xbc417780589837 0xbac1748058983b)) (q (w 0x18b453b82aa85d7 0x192a60fc30714ef 0x7a40064c218c36 0x30962c788469847) (w 0x189254fca9f0555 0xfa40114c278c4e 0x2413a80770232 0xa0414189891106)))) (q (q (q (w 0x1b2436888f70cf2 0x19643b6876b0ee2 0x2002011c2df051a 0x1a2a614c297052a) (w 0x454550468b85de 0x220c4c48201044e 0x1d843b68b27065e 0x8a08ac2df0dca)) (q (w 0x8e186853f0a3a 0x12dc07c83cd00b1 0x175c5a442018972 0x160c0c481ee9543) (w 0x4a402c41ef8b0e 0xa841a0834304c6 0xa7c0b680dc9693 0x178c12f860c9857))) (q (q (w 0x2fee2798bfa985b 0x153a617c7390bfd 0x148c01b4c318aba 0x8441354c338a4a) (w 0x1d12135c1cb0392 0x30d6007800b001a 0xe4c1ca800b0075 0x17ac2f48af6986f)) (q (w 0x55c123800c9873 0x8e43074c3b8846 0x30fe4728650987b 0x1532620c4410a1d) (w 0xb7c1974c4396d6 0x12542488802988b 0x31261c9803a988f 0xab2625c3d30b05))))))))) (q (q (q (q (q (q (q (q (w 0xb5c5db8c4d8eca 0x30c61c68c30989f 0x120a521c0e91485 0x32c57b4c518192) (w 0xa6c3f5888498a7 0x9a42ab81ca8fd7 0x1f9e28d87e698ab 0x18b25c2c4591709)) (q (w 0xbf246ec9e311ba 0x34262bc05500ae 0xc9262cc14d013a 0x5341644c5b8486) (w 0xf343e24c5d82a6 0xff42c14c5f80b2 0x318e43e828098c3 0x319607c812b058d))) (q (q (w 0x171c2e18aff0e11 0xec42824aff969a 0x264c4234b4d8ace 0x2b544324c679092) (w 0x13c425b4c6990d2 0xdc41f9850498d7 0x14ca636c4f1002a 0x31c632d8c6f927a)) (q (w 0x31ce42d837b1079 0x218a63ac5250c49 0x24f43d64a939526 0x218c42e886b0f02) (w 0x218c3d4886a98ef 0x31ee222881698f3 0x150a63ec4451091 0x49405a4c7f8a36)))) (q (q (q (w 0x2192092c0df01c2 0x1e5429949939326 0x32044c988689903 0x320608f81029327) (w 0x62a641c365103d 0x40c11f84bd0c46 0x3216008800d1256 0x321e0ab814f0975)) (q (w 0x541b74c85990a 0x23fe47f87129913 0x322e4e784e10a6e 0x160c3e8818d0602) (w 0x3408182470976 0x321c02a8c850022 0x541af837105f6 0x32166368c890752))) (q (q (w 0x3226123823f0b09 0xbec02a8aaf096d 0x44642861f06e2 0x28c432d4aaf802a) (w 0xc040fd8c7709c2 0x323615984bc990b 0x323e30c861f0ca6 0x18b25c0c9cf1701)) (q (w 0x12244074c299852 0x30a4649c84b1923 0x13bc06880df1702 0x323c0c5818d0376) (w 0x9b40088c85016a 0xc740f3892b03f6 0x21a25c0c157001a 0x30a63ca88650b1e))))) (q (q (q (q (w 0x196c3b687171325 0x2e02642c9cf1327 0x30ec00687d10aca 0xecc1d4850502ae) (w 0xbec1b7805507e6 0x31b400a835f06e2 0x79c0c54aaf955e 0x30ee14a890e9703)) (q (w 0x264e4e785611325 0xea61d4835106dd 0xdca636c3f30c1d 0x1d7a647c3b107e6) (w 0x32561b783730026 0x213264bc4911075 0xd944334c99890e 0x32763ca863c9937))) (q (q (w 0x327e432899110d1 0x1b219cc3390a1d 0x183a650c45908b6 0x328e11c8247191e) (w 0x228c63d87631715 0x185a652c5330e7a 0x31c2653c9490dba 0x31c6180835f0a22)) (q (w 0x154204cc0991901 0x90c12383a918e2 0x31c61af8c690f2a 0x31c4645818d0385) (w 0x323c180835f0672 0xecc27082390486 0x321219cc071192a 0xce41904c718ab2)))) (q (q (q (w 0x328425e84b71946 0x2f42190c2fb155e 0x264443343398242 0x1c5c633848710c6) (w 0x273c4c8c65b0eda 0xd7c307855d09de 0x8e41238c8f0602 0x12f425b8c9509c2)) (q (w 0x1c417d8aaf1942 0x2845a886529903 0x325464085590c4e 0x328425e832100e2) (w 0xdc2050c2fb155e 0xc86007800b0ebe 0x1d7e22c845b00dd 0x28417d8c87064d))) (q (q (w 0x244c3168c788143 0x23fe47f865b0eda 0x121c5a8c4911069 0x319c2438a8098f3) (w 0x264432d876d0e2e 0x32042a889929903 0xd7c270860f09de 0x264e1aa8c8f0752)) (q (w 0x3206148828d1061 0xacc03686511325 0x328425e84b70202 0xc0412382430472) (w 0x90e05082fb155e 0x1cfc159c4871869 0x12dc22c84530ebe 0x321617d8993914e)))))) (q (q (q (q (q (w 0x2c3968ad5002d 0x322e27084f1001e 0x3c650c56306dd 0x264a642cc8509e2) (w 0x321c1af8c851916 0x90c2b0899385f6 0x1d02642caaf0142 0x11645a7c36f169e)) (q (w 0x322e17d88a7096e 0x5a651c4f1001d 0x31c41b74ca98016 0x322c65184e106be) (w 0x2abc1808993190a 0x90c05082fb190e 0x194430d8c8c8487 0x28412189938c96))) (q (q (w 0x257440f40a185f6 0x217a121c81d1042 0x2092638c8650ba2 0x2f9a642c8270916) (w 0x20fc425885d0b26 0x1ba5f3c86310d6 0x1982645c9cd06a6 0x25344174c8d8ba2)) (q (w 0x32ae41388251056 0x1e041bd86d31341 0x218c41f884b10ba 0x32be1568820995b) (w 0x2dda658c5f11789 0x2c20d8b7788b6 0x229c64584b68837 0x1cfc24387449917)))) (q (q (q (w 0x91c4e08c0a8e8b 0x187c02b8c0c9383 0xc8400784bd06e2 0x15c605432185f6) (w 0x12dc3e1842316f2 0x321c4e083210ebe 0x326c42e432185f6 0x22ac3164c0b90d6)) (q (w 0x2abc19080a09157 0x1ac22d84b88643 0xaf42c44c9b829e 0x32ce25b84bb0c3e) (w 0x32d6123887100d9 0x161c30f82bd0979 0x15642f94cb78b06 0x13bc3a24cb98abe))) (q (q (w 0x3c1b7806f1972 0x32cc65a8cb70846 0x2abc17d8c8716ee 0x40a050c3210142) (w 0x327a190c123029e 0x1d1648e88f70c76 0x11640098321097d 0xc8617d80a112f6)) (q (w 0x2abe426848710d5 0x2552659c487108d 0x1304180860f1852 0x255611c824709c2) (w 0x13844aa856318d1 0xc844aac1571946 0xdcc4bd8c8f06be 0x28426980a107f2))))) (q (q (q (q (w 0x21ac4c288669947 0x1d166148744996b 0x30f265bc075064d 0x1f0c0074c3d848e) (w 0xfe44bd8b79002a 0xc8425489c102ae 0x3a190cca30142 0x121c40247c38846)) (q (w 0x62c0364ca3892a 0x217c4a688689977 0x25364328841109a 0x213265bc073196d) (w 0x135402c4cbd888a 0x33060a98af6997f 0x16142c483d10be5 0x282661cc8903ca))) (q (q (w 0x1cec4084cc592f6 0x9b43df473b909a 0xdb2663c62504de 0x7942c4436d8ac6) (w 0x218c28a8cb49993 0xaec3148624996b 0xd7c4aa8459097e 0xdcc647835506a6)) (q (w 0xc8466280a107f2 0x1f0a15dc0a109a6 0x21c415e84bf02ae 0xd4c22c85891912) (w 0xc8466282bb06aa 0xaf62c8882e8577 0xdca190c4f10849 0xaec05083f90aca)))) (q (q (q (w 0x216c2e888608143 0x171c2e188588577 0x2c08142bb8576 0x164617d84b6884b) (w 0x1ea440e47c392f6 0x21c62e888868f53 0x208a3d4c3130f51 0x122c40149558626)) (q (w 0x5b45834cc5900a 0x2660a880989997 0x40a649cca31925 0x1aa666c4bb14be) (w 0x26425e4ccf94da 0x1b4c4db4099896e 0x3f4667805899a3 0x308c2c240f781ee))) (q (q (w 0xb5c15740fd8a52 0x334e1868812999f 0x31be15d8c6f0cad 0x1ea266ac25d068d) (w 0xd9441747a9927a 0x335e4158833127b 0x195a66cc4e11435 0x273c15d89910f52)) (q (w 0xd7c634836f0aba 0x32843e184e109de 0x33342708c6e8f53 0xbec02a855d139e) (w 0x25ec1b8836f191e 0xd7c61487a908b6 0x308c60647a99942 0xbec02b8589154a))))))) (q (q (q (q (q (q (w 0x148450e897b06e2 0x33764d7881e99b7 0x3de03885f301ed 0x2f2400689b3002d) (w 0x9d24d9c00b179a 0x343c44cdf8522 0x1e260058bcd1792 0x207a670c7851035)) (q (w 0x338667085c70f0a 0x338e3a589bd11be 0x162266dccdb0f51 0x328a672c5830482) (w 0x338c316828b01be 0x15425e809917a2 0xecc270837105f6 0x13bc66d85671816))) (q (q (w 0x266650897b0f86 0x40c61184230975 0x37c2798ccc81bf 0x15c2c18589181a) (w 0xdc464782fb00aa 0x26430f845b12f6 0x15741b740998f52 0x207456a881e81bf)) (q (w 0x37c4e789910626 0xd7c2c884e109de 0xda3d4c97b1942 0x18643254097812e) (w 0x12f40818011181a 0xdc417d805500ae 0x1ea63d4809912f6 0xec42798a5f0971)))) (q (q (q (w 0x25ec3d48aa50d5e 0x2f143e887588f53 0x1ea44bd8c208eb3 0xb7c40940998132) (w 0xab411581d88f53 0xa9c0e147c3855e 0x32ec2f941c3807a 0x31aa4c8c58516d6)) (q (w 0x3dc25c4bc587a2 0x120207bcbc509e6 0x13bc22984b90672 0x270e09089c28673) (w 0x1b7a17ec21305f9 0x20ba635cbc71562 0x96410e4a7394e6 0xb6e1e882da9947))) (q (q (w 0x195a65dc6050a15 0x297c25d4ccd99c2 0xc1c4154a5f89e6 0x27401b4cdb9036) (w 0x339e243882699c7 0x33a60b58bd10971 0x3314246848f1069 0x2ac45398656891b)) (q (w 0x114c27784b6998b 0x33b616b87a899d7 0x23ea677c5c7136d 0xb6c4834be197c2) (w 0x15941b7490799ca 0x1c5c3cc40998132 0x1bc035878899e3 0x33942f94cf380da))))) (q (q (q (q (w 0x7ec0378cf58b06 0x20c41868cac99ef 0x2e065c0800c995b 0x12ea67cc4871089) (w 0x31da67dc0ff09e6 0x225267ec831061a 0x267c3d64cff975a 0x340d08b80933f)) (q (w 0x340e2c9882c9a03 0x3402682c1ed0591 0x281a680c6230c3e 0xc344154a0785be) (w 0x1bc0358cb09a0f 0x6dc1244d0980da 0x1e2468081e70342 0x33dc2f68cfb0642))) (q (q (w 0x187c04c80a119e6 0xea417d8c8f08b6 0x186c3258ca101be 0x342e2ac836e8753) (w 0x32686c1e10315 0x9b42928b81034e 0x344657f89209a1f 0xea425b83ed06e1)) (q (w 0x345607f82c89a27 0x16268bc30d1059 0x12dc25c83ed01f2 0x1cb41488a4c9a33) (w 0x29845bb873f0e12 0xea404c8c8b09c2 0x267c435472d81be 0xaec32b499f90c6)))) (q (q (q (w 0x346e3ad88df149b 0xb040f384f10019 0x346c64e82cb1a3b 0x1384136835f18d2) (w 0x6fc0928c9298d3 0x340d08c590492 0x17b400884f109de 0x159c55282b90766)) (q (w 0x1cb45a68a61097a 0x2641d480a101be 0x9c2788b80837f 0x194c16081870c32) (w 0x29845528c69037e 0x9b41d480a1169a 0x6fe06f80990e5a 0xa2c1a3816d0919))) (q (q (w 0xece30785bf1242 0x2920dfcca1037d 0x9b4682472d82aa 0x12f415c8588969b) (w 0x5c1488d109703 0x12cc161826f0e7e 0x2e5a62cc4e119ea 0xad613782b500da)) (q (w 0x5c14885c71241 0x106a384c73f0e12 0x16409587090e5a 0xad416481e503d6) (w 0x12cc5a682db09c2 0x9b44f742b59702 0x1cb64b38c5e8837 0x253c3a182690c1d)))))) (q (q (q (q (q (w 0x1cb431082c10afe 0xa44316874b11be 0xfb41f98b770e7e 0x106c1b6805500ae) (w 0x13840df80990142 0x12cc4e2457f9a26 0x12cc5a6472d8c42 0x257c2c3496783f6)) (q (w 0x12f439f82b90522 0x15fc1b683ed16ee 0x344c4b384e10752 0xae60508099037e) (w 0x264689896718b1 0xb6c06f82b90142 0x1c221b6c1bf0752 0x13841b6872d16ee))) (q (q (w 0x2640df8d1312ce 0xdb606f82b90142 0xad65c083ed0569 0x1d3448e864b1365) (w 0x1b403782910c5a 0x1cb45bb8aa50e7e 0xae41b682b50c32 0x2841af8d1312ce)) (q (w 0x6fc06f83a90132 0x37c2af836e81bf 0x15641378cf2837f 0xad625986af0586) (w 0xad415ccb77169d 0x28404c841b01be 0x189c32942b5837e 0x251c65c86ae86db)))) (q (q (q (w 0x804036806f03ca 0xdb415a88a7096e 0xea404c80a10836 0x148467942b581be) (w 0xea417d8b771702 0xad4050809912ce 0x344c06f8baf037e 0xdbe1368d1c856b)) (q (w 0x15841b78a610571 0x306215cca61154a 0xae46458d1904da 0xea404c80a106da) (w 0x202a15cc2b501be 0x327a1b6c8470912 0x1dac38b88f7193a 0x273c15d86570eda))) (q (q (w 0x342c270835f037e 0x37c15c82b50596 0xea42c880df175e 0xb6c672800e81bf) (w 0x24820dfc459154a 0x16fc67e82b58522 0x6bc0dd82490682 0x16fc15a8be6835f)) (q (w 0x87402c83f30c1e 0xd7c15b82bf035e 0x31b402c41af84be 0x20b215cc1dd0482) (w 0x174446f82bf929e 0x23fc490874b1a0e 0xdbe4cf82910c5a 0xdbc1d983f305d5))))) (q (q (q (q (w 0xae416082cb133e 0x2841af825f035e 0x6fc22c84bd01f2 0x158c06f835306aa) (w 0x138427884ef001e 0x37c1a98459154a 0x1054211860e835f 0x6be2ab81ae8573)) (q (w 0x31ba1b7c30d1061 0xd7c1d4c9cf1852 0xd4c1aa81bf09c2 0x328a1d9c1af01be) (w 0x26ac60843ed83ba 0xfb21f9c65b057e 0x2b4c3cc43ed85d2 0xdca20ac86310ce))) (q (q (w 0x33ac63c457f8aba 0x30a42bf836b082a 0x13841af81af0766 0x37c1a98355037e) (w 0x1641778650835f 0x116425e80f9035e 0x341a1d9c0df06a6 0x237c490865b0ba2)) (q (w 0x6ba2bfc62d0e96 0x15fc64b45918ca2 0x13842778cad0522 0xecc1b5859105da) (w 0xd4c0d78355037e 0x163c20a457f81be 0x15fa20ac86310ce 0x9042a8457f8aae)))) (q (q (q (w 0x187416081f1047a 0x32044af45918ca6 0x3c0d284150aa2 0xd7c2708aa509e2) (w 0x15fc2b3859105da 0xecc02b845906d6 0xd441aa8353037e 0x6bc05080df002a)) (q (w 0x1ecc02a83728143 0x11641a984bd0026 0x6be2b180df0142 0x143a1b5c4f11881) (w 0x1540d7836b0762 0x28400987b3023a 0x37c1a98459097a 0x37c1a98459096e))) (q (q (w 0x6be28a88648143 0xdae32b85d1057d 0x200a1d8c5610141 0x105624283b38912) (w 0x211a2bfc2610689 0xd946084591882a 0xd7c2ad83a88d5f 0x6fc05083b109c2)) (q (w 0xea606f835306aa 0xec642484891019 0x3a384ccab1059 0x17c2396c4f109e6) (w 0x273c58247b38846 0x2ebc1d484b691ff 0x37c22c83530142 0x1cb206fc97b0143)))))))) (q (q (q (q (q (q (q (w 0xd5405084a919ca 0x158c1b940df81be 0x21221d4c0a107f2 0x32d4243884715aa) (w 0x13041af84ef0752 0x37e06f84e10142 0x37a1d4c4911071 0xdca06fc0a109a6)) (q (w 0x37c05083f90abe 0x29343a2876a92bf 0xdcc6728559139e 0xd7c4bd83550e5a) (w 0x12a427083f90982 0x37e4af80df0142 0x37a1aac62712e1 0xdca06fc0a109a6))) (q (q (w 0x15641b9495f87f2 0xec01b848092cf 0x267e243886292e3 0x211a4d9c9891059) (w 0x12bc57e499f933e 0x51c1fa44af8c46 0x19da4f7c073138b 0x158c60587450e9a)) (q (w 0x273c1b984c106be 0xbec26a80591992 0x1d1605083f916f2 0x324a530c2df1061) (w 0x5142864ad397fe 0x4c64787450206 0x37c26a82fb097e 0x2841fc837108b2)))) (q (q (q (w 0x2841fc83730aca 0x1d823a2c0a109a6 0x267c614863b19e2 0x2abc26a80591992) (w 0xdc42aa845908f6 0xd7c17d8b7906e6 0x2ab43a280df0982 0x14324cfc0a107f2)) (q (w 0x4c0818145191e 0x11641a984bf0246 0x37c050899f0132 0x12fa04cc0a109a6) (w 0x37e22c800f01fe 0x26405083f912cd 0x268443140998e8a 0xe3c06f40a190ba))) (q (q (w 0x4040f081dd0076 0xbfa081c453097e 0xf3c0074123842e 0xe3e18e857e86a7) (w 0xf3e1e885e10b05 0xfe60078af70f49 0x32242bfc5e30b6d 0x259e2688cbe8f4b)) (q (w 0x2cc24cfcc8913f9 0xe6423d49fd8bc6 0x2c5aa8c34955b 0x2a52557c00d001e) (w 0x141614a958016 0x61c68640058c3a 0x2bf4002418785d2 0x2bf44b340058c3a))))) (q (q (q (q (w 0x16256ac101114e 0x12e425b80f90796 0xe141ae4b0588b2 0x254e4a986589663) (w 0xf442c282450be5 0x2d3e0fd81ed0316 0xd742c1842119e9 0x55c54a4b5587a6)) (q (w 0x11645aa4b799912 0x2dfe1378b7e96ab 0xb2412480ff0019 0xbbc44e424984da) (w 0x2f9e07c82fe972f 0x341a60cc2bb0cb1 0x196c32b8c110b8e 0x188c2be82c698b3))) (q (q (w 0x212a62fc2010976 0xb5c1554c69890a 0x19640e789be98db 0x26fe36d876d0556) (w 0x12dc25f84d517a1 0x286c23e8ba118df 0x323e2778c8b88a6 0x103439b86491341)) (q (w 0x14742a049a19712 0x32862438848993f 0x2052651c72b0edd 0x10fc5ff4cab8922) (w 0x32d64b38504995b 0x5ba65cc7530ced 0x194265fc145023a 0xbb43284ceb89a6)))) (q (q (q (w 0x1d2c46f898e99e3 0x292c1a6498f8c5a 0xf94101811b0812 0x2df43d68995117a) (w 0x23dc3b687170ff6 0x80e32b876b0e4e 0x14ca1f2c40b0699 0x1dea3fdc3690b46)) (q (w 0x1c043a2477b972a 0x16ac4b3470186be 0xb9c5c947458a0a 0x2df61e683fe9497) (w 0x13b25c9c89d0401 0x278c2a08031081a 0x1c845d686550286 0x144c3a588df0ea6))) (q (q (w 0xcc01885449a0b 0x168c5a28a8c9a17 0x18fa5a2c8f7123a 0x1d3447b82e31736) (w 0xffa171c7550cf2 0xffe2d483cd09a2 0x20425cdc1e500b1 0x149c3a84d0d892a)) (q (w 0x94c09c83308ea3 0x224c48186c310f2 0x2e541708d050d0e 0x19e43a68b4511ee) (w 0x1d4c3908bad0eaa 0x4e6316874b11be 0xffa170cd050cb1 0x44a5cac5a90132)))))) (q (q (q (q (q (w 0x3e45cd4d0584a6 0x1fa25cdc2c30582 0x291432d4d11890e 0x100c2a04d13927e) (w 0x3466683865a8807 0x346e03d807d0661 0x2cc629383d31661 0x150268ecbd108f9)) (q (w 0x1dea1bfc5d906fe 0x1dee3b08115061e 0xbaa68fc26f15a9 0x34860fd841b079a) (w 0x1f66294826d0fb1 0xb2427d81eb0015 0x4041378ad509f2 0x1cfc2938c4a89f3))) (q (q (w 0x1b4c0504c4b8fb2 0x1fe43d182030cae 0x80e42e88630ba2 0x29b416380ff1639) (w 0x2dfc39f841b04da 0x348e5c982ef03ca 0x2d8407c861b0971 0x1d0c14d81389a4b)) (q (w 0xac03c80850e82 0x1e621e83fe8057 0x2dfc0c984910e21 0x27e43b04085843a) (w 0x2afc04282cb0c7e 0xffe17580848273 0x79444884c10271 0x65c14888dc8273)))) (q (q (q (w 0x9b4536818b0b7e 0x229c01585290326 0x99444883ff0272 0x13842fb849903ca) (w 0x114c63c402b80f2 0x158c01589670402 0x158c1d4809909c2 0x4e607c84be8057)) (q (w 0xf4c1e789fd01bd 0x2fe400543ff8a4e 0x7ea3a0c26f15aa 0x49c2854743879a) (w 0x282c07c896718be 0x138401586070b56 0x25c4064847c8057 0x158c6478c7893f3))) (q (q (w 0xa7c594402b8056 0x64c0f1821c95ab 0x77c30c858497f3 0x342f180fc991f) (w 0x325a693c529079e 0x325a694c8f71316 0x2cac2994d2b8b26 0x1d3448e8d291a56)) (q (w 0x158c55f89cf0cee 0x2fe439f402b8056 0x2bf2595c1e516fe 0x181407f850b0292) (w 0x22bc39f8a6d1a4e 0x22be1ff84c1114e 0x212c1b78c8111dd 0x212c229883f090a))))) (q (q (q (q (w 0x22bc4c488f7090a 0x99459582e91062 0xba61ff8563107e 0x349c0a48cbb0b09) (w 0x187c39f8b4d03da 0x16410088a701f2 0xffc04c807912ce 0x181c3a2407985d2)) (q (w 0xac43584e100f2 0x20fc6458c6880f3 0x1202174c56309c2 0x1e4174473f9742) (w 0x8bc3db40798056 0x50c38986951196 0x31dc3d68bdd081a 0x1fe43e9836717de))) (q (q (w 0x218c2e8886b0b26 0xac41f807910ba 0x31e2015c5630932 0x10f45ca407989de) (w 0x19fc18d8232845f 0x23dc5a283a51496 0x12443f287bd0f16 0x237c5d6893f0cb6)) (q (w 0x1d343a9874b0e42 0x158c55f85630cee 0xba601585630752 0xe94525818f1765) (w 0x247447b88c90ff6 0x181c5ff47458a26 0x13e4277836f1896 0x124c242880f1096)))) (q (q (q (w 0x16fc3e6883f0602 0x1d143b586570cb6 0x1fe442e883f10d6 0x158c17487a30fa6) (w 0xbac5cd47458056 0xba4101886a8f17 0xae24c802b0e8a 0x2e7c5c28399158d)) (q (w 0x80e22984d3178a 0xbbc13281e50109 0x2162d383ff1726 0x303a174c4e10405) (w 0x10dc02c8aaf03be 0x5a40b186190c0a 0x8bc2848b9f0a0a 0x10921ffc48d09a6))) (q (q (w 0x18142f1850b028a 0x48402c820d1132 0x186c1e780850972 0x8bc5cf86510c32) (w 0x2162d3856309a6 0x13842b182e907fd 0x2a2c29b41458056 0x2f42174c91d0e0a)) (q (w 0x239409084831a46 0x12e45c285a70ca2 0x2e8422984b7079a 0x158c22984d3096e) (w 0xffe0a2802b09c2 0x20841838691137d 0xb2c47288311a46 0x2e7c32886190c36))))))) (q (q (q (q (q (q (w 0x134c1178445170a 0x217428983ff1096 0xac2d384e1028a 0x216042802a828b) (w 0x7946648621058d 0x3074328422f85de 0x1e62b1807887ff 0x227425484ab045d)) (q (w 0x21603c8084845f 0x20fc24282031095 0x80e2b180850056 0x186413b83cf16f1) (w 0x169c1178c1d0ca6 0x18144c98c4a8907 0x120c1e68b7d16ee 0x1f342d38099045e))) (q (q (w 0x120e277884a845f 0x8bc3b68691088a 0x21442e85130406 0x3072042c02b028a) (w 0x349449c865115de 0x31e20a2c02b09a6 0x1e40a285631916 0xde454e8a7c80f3)) (q (w 0x1e6405084430b1a 0x192434886d905d2 0x21c43b6876b0e2e 0x21743fc87d30f46) (w 0x208441f836710c6 0x1e426989cf028a 0xae2b1802b010a 0x1db4324894b0905)))) (q (q (q (w 0x273c01584e113e2 0x21742e88563107e 0xae042807910c6 0x1a6034826f0c49) (w 0x24743638a590e09 0xbac18e834480f3 0x169c1e68c3e810b 0x339417a84248143)) (q (w 0x194425e8aa51702 0x18642d383cf0142 0xb02050c9750c36 0x26a425d414583ba) (w 0xefc25d4203896e 0xba611f82c2845f 0x109630e8c0501f2 0xb1a241c15714c9))) (q (q (w 0x2954040448d84da 0x1d1630c87a48953 0x1e9642483651099 0x1eb626884390a09) (w 0x11ea3e6cb1d0ead 0x1fee2298505075a 0x208a438c4870f49 0x2276434883319de)) (q (w 0xb82457c4951019 0xa0a170c74b11be 0x25d60a0894b8522 0xb842ec865509da) (w 0x1c8446f888b175a 0x302c24c87530e96 0xac1b287cf0fee 0xb860158c0b0cee))))) (q (q (q (q (w 0x13b63ec84f919e5 0x16fc2298b3119c2 0x293432d830110e2 0x247446f87010cae) (w 0x19dc289874d0e96 0xac605856705c2 0xdf4012887c85c3 0x103466c87a509d6)) (q (w 0x1c8449a892f06ea 0x1e9c289874d0ea6 0xac17088690ffa 0x960158c0b0cee) (w 0x19dc43485c71379 0xac60582e1004a 0x8941f08bbc804b 0x17ec2fc865903fe))) (q (q (w 0x25d434a411b8236 0x2e2408d85cf0caa 0x237c445863b0c7a 0x1d4c3a588f70e72) (w 0x1f1c3f884990e9a 0x217c42d85990f2e 0x46e67c867708de 0x16fc5c2830109d9)) (q (w 0x2b5c32d84c11036 0x237c31d8bb70cae 0x216c3a6874b11ee 0x33e4277867710be) (w 0x217c42d85990236 0x9601580251816 0x9208dc43916f9 0xb344df41ff89a6)))) (q (q (q (w 0xb3460f42e1860e 0x162420e85f289db 0x16bc0208257181e 0x2fe43a180588083) (w 0x194c4488017180a 0x231c40f858d16fe 0x63401381b710ee 0x794020821c836f)) (q (w 0xb841e6881f00b2 0x194c30c861b120e 0x32a212bc82f1112 0x3dc40f8b4f133e) (w 0x18745aa82db05c2 0x1a5632986190c36 0x3e462f84ef1941 0x240c116474380a6))) (q (q (w 0xb344db8cc5045b 0x1a543a1881f060e 0x6dc12b8055020e 0x1b1c36c88df0e02) (w 0x1d343a58913123a 0x20bc289829b0c5a 0x12643fb87cf10b6 0xd8c0cd866a836f)) (q (w 0x144c46381170a6e 0x2b4444387b51036 0x1ce439088df11a6 0x1d4c3a5891d0d8e) (w 0xa44044862d0e9a 0x267c0fa819300da 0xf342df85f300b2 0x187448382db181e)))))) (q (q (q (q (q (w 0x194c44886190c36 0x2dca044c18d1112 0x186c5fb8bfb09de 0x14a402986530b12) (w 0x45e0b480e3023e 0x1cd42a0890d0bf1 0x231c389891d1196 0x22aa08fc5130b8e)) (q (w 0x20ac40d829b059a 0xdc408b858d023e 0x540c080a718ca 0x14c0b4819501c6) (w 0x9c0dd808900aa 0x6dc2b3803f031a 0x226015802503fe 0x1b7c5e3829b09d9))) (q (q (w 0x8740e781e503be 0xf3402c80f70082 0x186c5aa8bc5120e 0x222404c86530c32) (w 0x109419282768083 0x7a44c8411780aa 0x38c57b80b3012e 0x256440940e381c2)) (q (w 0x6062e3811f910e 0x60441582e11035 0x18b43a5891311be 0x3dc08b80e30516) (w 0x186c30e8b55178a 0xfc04c86530c32 0x38e020816900aa 0x144c2e38701076d)))) (q (q (q (w 0x1d2c46f8c5881ef 0x13cc5b9828b0c5a 0x3e462f84e109de 0x45e0b48053007e) (w 0x6062fc842701ed 0x1d4c48e87390e42 0xfc33b85c70e9a 0x4ba0c9c02b0ace)) (q (w 0x1d3405386d914f2 0xa6c166862d1156 0x64c4158cdb1036 0x5a4071858d022e) (w 0x159c0db80890082 0x1060ff80250056 0x186c07c8a131809 0x187c2708a7e8113))) (q (q (w 0xb841838cc5055a 0xb2c08d8c1d103e 0x138466240e3905e 0x226c0b4881f0a12) (w 0x237c38080e31112 0x1d2c489891d0db2 0x144c14d862d0e9a 0xac2b3885b105e)) (q (w 0x38e02081ff004a 0xdf418688a91295 0x221c409881706fe 0x24bc49a83750672) (w 0x237c44588d715a2 0x1d2c48e87390e42 0x171c289874d0ea6 0x8b432d41178cee))))) (q (q (q (q (w 0x1b1c36c88df136e 0x22ac3a6874b0162 0x336c40d829b0c5a 0x6de3f887c71056) (w 0x26408d8c1d022e 0xb2c0ff80250932 0xac2b380e30082 0x226c0c981b6822f)) (q (w 0x9424c81170b1a 0x10607180410596 0x1b2071cceb0049 0x188c13684bd07a6) (w 0x2cc54a81eb058e 0x317c09784f109e6 0x60208bc16901f2 0x1dbc38b86490e72))) (q (q (w 0x20844db81818eda 0x163444485af022e 0xfc01284d301c6 0x219c42e85c70ace) (w 0x45e02088310056 0x11141ba83391095 0x1db43248691126a 0x46c60e8821136e)) (q (w 0x134c2e385130132 0x143c21387668133 0x222444d81691042 0x171c26980990b1a) (w 0x1af40fb8bbe8133 0x24c0bb82290006 0x24d41a78caf0556 0x192434886d9125e)))) (q (q (q (w 0x26dc3b6876b0d92 0x1f4c3d18821060e 0x45a08dc5c70a26 0x217443388310132) (w 0x9401585670082 0x218414d898e8083 0x64c04cc85b105e 0x45e2c6802b0082)) (q (w 0x15dc37a86ed0699 0xf7c2028727085e 0x18b454d89210e9a 0x216414d817792ba) (w 0x38c2c681171056 0x273c04c82bb0932 0xac2b3839f0082 0x10e460e881c81c7))) (q (q (w 0x1c8446f80f7136e 0x1d343a9874b123a 0x64c2c7882d135a 0x26415d803f004a) (w 0xac2b380e30082 0xa6c2c7817681c7 0x1264071882b10b2 0x1044e780990576)) (q (w 0x2660158567073e 0xfc0c0836f0f01 0x163c42e82bb0ace 0x264433804110c6) (w 0x13cc5b940418056 0x134c0b68509151e 0x291a04cc29f007e 0x6140d440e38e0a)))))))))) (q (q (q (q (q (w 0x26402040f7847a 0x106012802b0ace 0x1fea04cc1e516fd 0x1042698c9309de) (w 0x960158567004a 0x193a015c0ad0ded 0x222426c889b0112 0xae054802a8083)) (q (w 0x572044c6f30d85 0x2ac37b40a9826a 0x278c11185fa815b 0x45e39087390b96) (w 0x1d420bbc0c9006d 0x272c5bf418188b2 0x6fa0c9c61f0202 0x142a0dbc52707a6))) (q (q (w 0x2e8423d41bf82d6 0x2b4a0efc453096e 0x282c1e741e9887e 0x8b61f784be83ff) (w 0xcfa12bc4891099 0xf34630427784c6 0xb86629847c85b7 0x382044c08904a1)) (q (w 0x2dcc19cc14902a6 0xede4d68bc6869f 0x1d221e7c3d10ead 0x146c2e0442587a2) (w 0x12e22b3c3bf09db 0x27437384bf07de 0x259c5fd84b6813b 0x10741ae806e87df)))) (q (q (q (w 0xdc23e45c18842 0x88409988cc8d2b 0x162373c32d065e 0x10741eb41218242) (w 0x1c0602888008ddb 0x31323a1ca6b1095 0x1d461698b8b0606 0x187c25682db0ead)) (q (w 0x12b636d82ac85b7 0x8ba056c0b10159 0x1cac29584ed01ca 0x8be30b86890dba) (w 0x20e23b3c5d11075 0x17444234781890a 0x1fee56e884c8ba3 0x92430c4851029))) (q (q (w 0x121442248718ac2 0x20f2454c8391916 0x166433848cb890a 0x233646588488ce3) (w 0x16f246bc3eb0881 0x95c40843fd87fa 0x241e2e3886884af 0x1cf2486c36518f9)) (q (w 0xd94466497586ce 0x31cc5f748cd8ff6 0x263e3d28365107a 0x942b28c8b1199) (w 0x2c092487190e2 0x1b3444648cd95ee 0x942b288a88d9b 0x297c101487190e2))))) (q (q (q (q (w 0x25cc47288b107ee 0x1422101c9a509a6 0x86c10182f7024e 0x189c26989a5175e) (w 0x18dc101c02510e2 0x2094249880090e3 0x25ce00a81949153 0x2c424c8c2a50c69)) (q (w 0x28e455849938a26 0xa3447749a9888a 0x1c1436789a2937b 0x272e55c8114937f) (w 0x452509c299015e 0x2c0423e4a478d22 0xa3c0578936949b 0x29664068cdd05ae))) (q (q (w 0x297e41384891001 0x1a443b484671309 0x26bc52c87610b32 0x2002233c51305ae) (w 0x17d252cc28d051e 0xe7430986110b56 0x259c0b7807300e2 0x10fc28685050252)) (q (w 0x17d61018415073b 0x23b428280d91619 0xa942fa40d9887e 0xe7424988348beb) (w 0x17d41528203100a 0x12243ff45f590e2 0x29b6244880894cb 0x1414094814702dd)))) (q (q (q (w 0x10fc0a3c0d90a1a 0x17d4229847d1916 0x21c415088710406 0x20bc5c8880c8beb) (w 0x1a443b08bb70b32 0x21c628985f5088a 0x1d84364802b1421 0xb4c149863d194a)) (q (w 0x1f0441388050b32 0x17d443888490fd2 0xa4c4cc402b8a26 0x21c61698a128527) (w 0x18f43b086d10525 0x2114404859905a6 0x17d4015885b1056 0xa4e15286368057))) (w 0x15c02b0406 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(2,9039904515644231999642),(3,13208364209366475989071),(4,11807303351597632258093),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,208915598630972),(17,309516143313948227437850574852),(18,136355080093915),(19,1400997),(20,11806208974138999431207),(21,5050889510830800836881409003987003),(22,17717329929),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(30,13423018121),(32,1139541013625004219),(38,15089778950057228369924),(39,1139541013624791229),(40,169328549068825),(44,13691617436),(50,14942214005766452543494),(51,16712106215),(52,9003065076740997472403),(53,106663500832914),(54,106664373272722),(55,113812473921682),(59,1387141674337361955),(60,229254751518756),(64,27716763730),(65,136352864600151),(66,7527140879617729355936),(67,195720653922377),(68,1490726664320434220),(74,15237379914348661735443),(75,106663500767381),(76,8670956106328527184019),(78,70730351788228314701947027),(79,98416895131799),(80,9335137998014611415233),(81,1139544862318100641),(84,1297054836503805975),(86,310768716663095302),(90,10470203538),(91,10470228117),(94,170428060655641),(98,10256777031044749778962),(99,873787398823288983),(102,968380583385489559),(103,86871620378770),(104,117658348609682),(108,75264524646611366960373913),(109,999920077515530399),(111,67103463590368790980288686),(113,60479716966482),(123,15436439719),(126,8781713157804248031390),(129,549711574064342531236320092331),(137,11806208975238511067165),(138,1039907414329938371623511965700),(139,1914091971288031279),(141,614074478963888239335803723836),(143,210019607330926),(144,112162871017627),(145,1135012671898558620),(146,828746454143221896),(156,8191340772507713495197),(157,1270064574820999191),(162,7010609527555859275949),(163,5050916748534090317731822420041879),(172,67103463531815398217605270),(173,3121473),(174,1297054836638056472),(175,1297071879269629980),(179,7121289990348714778777),(183,864779649745649816),(187,968380583385440407),(189,1342132618984276011),(192,1058466322244468931),(195,559607235438393309120177668259),(201,71032767724088454567911571),(202,11544076450),(205,196819964190755),(207,1324114368627269666),(212,126455515504802),(215,138554169589859),(219,1062978719441445059),(223,999920077515530397),(225,74960780378524389272223896),(239,8486502193984647651528),(244,9150670550130287517889),(247,71939794188730202393526444),(251,1342130966160039973),(253,1062978718233223331),(254,176480005750844),(255,8892389113699948421276),(256,71032583247640519694049452),(257,1049465171914481850),(259,11806407135271785529389),(274,210014304608303),(275,118488823913956090365214726),(278,8191349784655307579546),(279,2475682201909698158882988209205640138383147067),(280,170431751847983),(281,14351918195407746891782),(282,25635856415),(289,74962256307206961366515768),(292,4827755765672994872631162500858019),(295,18776927656597554358921924727409786884),(296,1369129474381430828),(297,1369155862660497452),(298,1369155863667154988),(299,138552827641980),(309,72544109330920246917513352),(315,7121298999747529777312),(317,1387141674337337369),(323,11437526296993122795542),(324,170428262039574),(329,16712007833),(345,963883581633183865),(346,8121073758),(348,1085497267535339696),(349,131957100691567),(350,8855301915235832389696),(351,1720503713401749598),(362,169328750395421),(364,14020939695025891532845),(365,76171182144862937354559699),(368,8191322758109472342169),(369,13909408017268712341533),(372,6936818042713390014618),(373,112163139592379),(380,138551351550138),(381,1663173),(382,1135011022429888668),(394,210014304690223),(400,8781636581767243186374),(401,131957302050973),(412,860288694569083016),(414,9187577547976674386109),(422,12175256455500821782597),(423,7896066752242324283528),(425,986399931912011934),(426,1139547610761879745),(434,8389533799),(437,1720503713401725022),(438,128657222991978),(439,136352327729215),(440,13691822274),(441,13691846853),(447,1612345298024849487),(448,14462634706242028232770),(455,8892199941622730186912),(459,963883583378350274),(460,1035941177416278210),(461,1035945575865450695),(462,338961285152716277768914775868986021585048),(464,27985068067),(466,25502392365),(468,126457259958374),(469,71334740848004541286244489),(471,64986551926767155810590856),(472,131955757875312),(473,109961364037704),(475,13872879390517615640697),(476,1044945627757691016),(482,470968576149796767899684002923542193684484),(487,623994324130717185557332091084),(494,12765570287405265166362),(498,12175278980096028401733),(499,31132902365895150459289604),(502,8707732500335073534116),(503,8670969634171383021727),(505,1720507014755909726),(506,1080985970185666720),(508,569519521387309359252769194142),(510,1135039063399309484),(511,1139540462862434491),(513,13208364209366475874383),(522,13423018071),(525,1058450378654703779),(530,8781708649257691111597),(535,1513254010252525640),(544,1080978823360118984),(563,594267439515967817200351797304),(577,1004408832393609375),(582,846779545692692634),(594,1558297154291458074),(596,15238762559017488269316),(598,1891545932383084570),(599,8154447284909244899501),(630,13355951675504417628234),(636,8670956121172135600275),(655,28253708355),(661,1414166021283471386),(691,13356357002219727183975),(695,193132549993065123368197554182),(696,16980582631),(697,90069069184355891866329122),(703,9039990092833245061295),(712,1053959973971886186),(720,208915598811181),(730,138554573168874),(731,9039976582034362949807),(736,72241656596165144261968018),(744,1053959967998795862),(758,131957436268774),(759,23891632173),(762,9187564042676290150586),(779,28991832146),(792,136905574113473),(801,1711436585126035521),(804,3449191),(814,1720435537103822907),(817,14351864145614343290884),(818,1603350194404778057),(819,14499438098204019703812),(820,1769969080590188548),(821,14647012050793696116740),(822,14794631044877875544068),(823,15089787958356128956422),(824,563012083211010128),(825,51681409040422),(826,23958765630),(827,3080313),(828,3547457),(829,1085496718383702214),(830,9777116656828877504516),(831,14315015698961427202052),(832,188186230592479744848992272388),(833,14610163604140780027908),(834,14794640053176776130566),(835,14942204997467551956996),(836,28454961234),(837,9335110951675620638893),(838,113261375971486),(839,14610172612439680614406),(840,28253634642),(841,28723396690),(842,8191322758108666937490),(843,3514715),(844,3186967),(846,3252503),(849,3186971),(850,3219739),(855,1080969472074637375),(856,3252519),(858,11031495253841127014404),(859,3219755),(861,3285291),(864,3285297),(867,3416373),(868,3449141),(869,3547445),(870,2398355985748246003750),(872,3449143),(873,3137895),(874,3547447),(875,3383611),(876,3416379),(878,3547451),(879,927843789497942074),(883,29231214808626033813761762493379106538569716686866),(884,14056842373115293614154),(885,208915598811195),(886,1076488967493869762),(887,3219787),(889,3318091),(891,2545817330752501710854),(894,3449173),(895,3383639),(896,11364059124100718067748),(897,3416411),(898,27985199186),(900,886437612311621326649788203072),(901,544994935116857380),(902,927837191354384408),(903,25636249679),(904,900826588974825544),(906,8818399453978650075290),(907,3449189),(908,495455339551440964),(909,28253503523),(911,4058747620859629420617),(912,3481959),(914,3383659),(915,3416427),(917,3481963),(918,122610244935854),(919,7748157799204035661956604951134214),(924,3481969),(925,11438116350463965102142),(926,59380205240388),(927,8486502191234794717334),(928,4503237213224084261271893775122579),(929,1896151796927103074),(930,9039990093386020774063),(931,8523395679381676605592),(932,1071985919098699949),(935,563016481458847800),(936,563009331411771418),(939,76171182144862937689981130),(940,589329282504779927391449628818),(942,16712106225),(943,120410684907682),(946,3121467),(947,1053952271417401416),(948,563009331076202516),(953,8781713157805590323373),(954,210012828524606),(955,981868287690989591),(957,69787005273050157903673820261415698436),(958,1071984270166769859),(960,126457259802711),(962,25636356155),(964,76171182108818195604684958),(965,71032472495104188405473458),(966,16980582553),(968,623979815249778179757571276954),(970,131957099831405),(972,195720318378052),(974,210019607330910),(976,945813394018091088325082480646),(978,1135039061854838870),(980,864793391425626170),(982,122060489203913),(983,4612194985665668710460),(985,1080995317913739438),(987,196819762864166),(989,1720477322438230040),(991,968389381626019986),(993,777516413555760094552778883098),(994,8892402629447102578844),(996,72846562340430663319314588),(998,5111761502371808678892827179475102),(1000,1071983718196175011),(1002,8818561578617231671459),(1004,1071985916682657955),(1006,115463853794978558131003448),(1009,1071985917487964323),(1011,508965588677836870),(1013,68727597834305),(1015,563016480049299512),(1018,563016481123303480),(1021,138552828035196),(1072,109963645739066),(1078,8560194574892544589977),(1079,1044962122311188643),(1080,309504657153575797711838429188),(1081,66527030820920),(1082,196271215050812),(1083,1387175210046152740),(1084,14462598659850004201478),(1085,1582191371073917402547305542893572),(1086,255039224581416696507137130500),(1087,68312389428000567644946627),(1088,1040453574143393993),(1089,208915598770241),(1090,208915598811201),(1091,25636487227),(1092,139104127639708),(1093,3383607),(1094,170428664889382),(1095,8892407134145973289120),(1096,1062978719374139562),(1097,14499483139698522718212),(1098,1582216129875072045039775274549252),(1099,4807512969243795248667651682418851),(1100,8781708649255677542556),(1101,1139541013624758459),(1102,115461714013179711966904423),(1103,3210012724991466086420),(1104,1396163717401870361),(1105,3481957),(1106,59380205314116),(1107,999920078253678739),(1108,109964048924736),(1109,66524480471060),(1110,3088741),(1111,131951596871792),(1112,139104597156043),(1113,1103486374928408746),(1114,9335043397681277264042),(1115,8744747603266966757530),(1116,131404995747998),(1117,563010433741979690),(1118,1630371791967707210),(1119,136904701427875),(1120,1630365194897940522),(1121,563010433809367132),(1122,59380205314121),(1123,195720318345252),(1124,195719647010852),(1125,131954818023511),(1126,7600887316367887507592),(1127,1040455773166575782),(1128,60477300736038),(1129,20669988869),(1130,1391646373744959530),(1131,1080978823360110792),(1132,13208364209366475857993),(1133,24764162104),(1134,544996034964029478),(1135,3383679),(1136,3137913),(1137,544997684231520312),(1138,139101912703165),(1139,8670969634171383210138),(1140,25569378366),(1141,1085473625686343840),(1142,132506050961568),(1143,1873615656579481656),(1144,563010432735363132),(1145,25637412926),(1146,118211594150038),(1147,3416445),(1148,20737441874),(1149,1711436584052072507),(1150,1085473625820561568),(1151,1896144101419352132),(1152,210014304976975),(1153,25636233278),(1154,134705074331798),(1155,1135039055815106663),(1156,3088705),(1157,27649843256),(1158,1080981566702542931),(1159,25703686200),(1160,66527835988030),(1161,3449209),(1162,16712007891),(1163,1040453574143320214),(1164,136905574195401),(1165,59380809293897),(1166,3416421),(1167,14698602646),(1168,66527836225592),(1169,208915598811196),(1170,176475643248660),(1171,20804280358),(1172,136905574195431),(1173,113262516822174),(1174,8781695141208057897161),(1175,196820165517350),(1176,196819494158374),(1177,196819964190790),(1178,196820165517382),(1179,209460992081940),(1180,139104396091548),(1181,9335137996364538552496),(1182,1080969472074637376),(1183,210013633888335),(1184,8080529691030267969683),(1185,208915598811228),(1186,23892639749),(1187,71939794188723605458084010),(1188,1414199006632304666),(1189,170432422985750),(1190,886441239310459122617369034876),(1191,25636356161),(1192,3137917),(1193,563010433809350718),(1194,138550948364351),(1195,1071985919501590726),(1196,25636487233),(1197,128651249950725),(1198,544997684500004920),(1199,14832697541),(1200,8892375605650315206863),(1201,118211393167510),(1202,1085497268139327663),(1203,14832853164),(1204,1085473625686343833),(1205,71939646596776409353797790),(1206,110513871855766),(1207,869298093987979415),(1208,999917327796682898),(1209,13087637669),(1210,59380205240393),(1211,14462675240287337824262),(1212,8892375605649106927791),(1213,14832672962),(1214,130307833176236),(1215,139103120662685),(1216,1085495069048692899),(1217,9298154426878924521628),(1218,563012082405703748),(1219,169328817668121),(1220,208915598639169),(1221,208915598762076),(1222,175926223003680),(1223,5111761500860208664460036471095399),(1224,136905574121625),(1225,25569321042),(1226,208915598762044),(1227,1396151622572638230),(1229,1603340847549096009),(1230,1044957722989633672),(1231,71335294344894647226482863),(1232,4169450608248899756111),(1233,170430141308953),(1234,139104597270716),(1235,209460992081956),(1236,441404446367817787),(1237,210014305083486),(1238,25233924161),(1239,208915598639163),(1240,136905574113464),(1241,14020579443893569667164),(1242,70730351788226115544768659),(1243,210014103412795),(1244,1040453574143393987),(1245,1071984270166999203),(1246,1873615656579506238),(1247,441400597741576217),(1248,8707921659766834151599),(1249,851282596168188059),(1250,8855437067760981762199),(1251,1657393389933281360),(1252,196828621234246),(1253,2535462151402129967957315973857284),(1254,128656686538949),(1255,15705358435),(1256,16980582632),(1257,1396151622572638246),(1258,13577366650333441122384),(1259,112712828297402),(1260,16980353196),(1261,210012559884319),(1262,25636298783),(1263,172627352576026),(1264,4612194985665668546608),(1265,196819964190758),(1266,8892402629447102603466),(1267,132507124703425),(1268,16711753912),(1269,1099002568590942386),(1270,25637412974),(1271,1080985969782677655),(1272,210013902397534),(1273,210564866211900),(1274,905324690909896854),(1275,1044949476249239623),(1276,8191322758108666937497),(1277,1269909),(1278,8892393622247847714991),(1279,16711999672),(1280,16712081601),(1281,1085498367650930864),(1282,16712007873),(1283,1711436585461702721),(1284,1387159816547794973),(1285,132507057873052),(1286,1085489570752602272),(1287,1004406083547447455),(1288,231451224637476),(1289,309504657153580301311465799684),(1290,227056735314014),(1291,905324690909896852),(1292,8560329699926614810820),(1293,122060489285830),(1294,1062978720179642575),(1295,13577312605488510902349),(1296,1085497268139319472),(1297,1085495068512084144),(1298,1139544862318485692),(1299,120960239280281),(1300,8781690634858913194150),(1301,1135019818925662364),(1302,1121506818872516758),(1303,16711753881),(1304,3137657),(1305,126458199302230),(1306,1878127502812692562),(1307,27985240146),(1308,25703497810),(1309,136905573802137),(1310,421968579764885573702909603804893692428294),(1311,139104597401793),(1312,136905574113481),(1313,15121510078609214046209153087049875460),(1314,1582216135013560243774555336785924),(1315,2535543861489536395610731258626052),(1316,170428262187030),(1317,25502392349),(1318,999917328870367384),(1319,229254751805507),(1320,569483248557709473859642834972),(1321,14647124667723489001476),(1322,1751945887061426180),(1323,210014305050683),(1324,12886147129),(1325,3137851),(1326,210014305083451),(1327,117660630319168),(1328,1116998269093740605),(1329,1139544861915447452),(1330,102264782643258),(1331,169329153212445),(1332,169328750559261),(1333,28253634647),(1334,126454038577239),(1335,128657222557782),(1336,1080992566315180096),(1337,1080990367291924544),(1338,195720318099492),(1339,4464391322003917176874),(1341,1414234197245542459),(1344,136355146301539),(1345,102266125508775),(1346,1769960285570908164),(1347,8892402627248079429833),(1348,1582198798714522049715926686810116),(1350,195720318345284),(1352,136905372786872),(1353,1117021365884354671),(1354,1117005968963780728),(1355,14499546182396724600850),(1356,562999987039379518),(1357,4464621033075992297528),(1358,14462598669197799194630),(1359,777498284465407556024860639291),(1360,14352066847730554765318),(1361,1387159816480686109),(1363,1099007515788984483),(1364,1396163717200543769),(1365,1053954476615459010),(1366,69521425950599287018160322),(1368,210013029670971),(1369,28253675602),(1370,1053947873505157184),(1371,911215751445781187545908232236),(1373,170435509993528),(1374,72544220132995625156960456),(1375,138551887888505),(1376,109964048670784),(1377,229255355883602),(1378,210014305083454),(1379,134705074331846),(1380,1139531116677963962),(1381,1747441190875791432),(1382,27716837458),(1383,131954818097264),(1384,202317723713553),(1386,106115489988761),(1388,1080984870539821216),(1389,117661368910023),(1390,138551887888471),(1391,1067458677488173212),(1392,21542846526),(1393,169329153245209),(1394,122060556214425),(1395,16645005437),(1396,15495755973103440068667),(1397,169331032293432),(1398,8892402629995650359469),(1399,132506051117261),(1400,132505916776608),(1401,8892389116999288766630),(1402,1062978720179380399),(1403,113261375897751),(1404,170428060786710),(1405,1630365194897940554),(1406,855786745484386458),(1407,873787397950546031),(1408,10403119255),(1409,20871659602),(1410,8191345281054673428652),(1411,132505916743840),(1412,1085495067035615368),(1413,3615931169354604281878),(1415,138554371817629),(1416,25569280082),(1417,8191340772507713527967),(1418,75264229494198190269325506),(1419,616566079173800140566827647142),(1420,210012828524609),(1421,170430141308959),(1422,131404525985950),(1423,122060556337185),(1424,16712007859),(1425,16712106137),(1426,1751954682080706564),(1427,11806479192865823457328),(1428,869298094524989593),(1430,1720435536634060831),(1431,170428664840230),(1433,210027525111855),(1434,409875399209058342),(1435,238048629973024),(1436,9334921800491271078058),(1437,208915598770253),(1438,1787985130246430754),(1439,16712106177),(1440,16980582593),(1441,1071985919434211494),(1442,229256563843149),(1443,210027525111839),(1444,9187473956388145184956),(1445,136905372541121),(1446,1058450378587398298),(1447,39881627104115278019005546191243215011),(1448,117661166936150),(1449,210014103625815),(1451,1387168615258095672),(1452,23891640325),(1453,1085497268139327681),(1454,1071984270166999215),(1455,132506051117257),(1456,1139544862318362811),(1457,139104597450939),(1458,130306960498860),(1459,1080995317913477306),(1460,229255489929253),(1461,131405465313438),(1462,1040456323392266441),(1463,1085498367919587521),(1464,70126184003807081819349128),(1465,7896035213850658939016),(1466,210014304976943),(1467,990912328102273171),(1469,208915598770267),(1471,986391685037899923),(1473,594283158614169680468738654371),(1474,1058467972988494019),(1475,8560194574893215695001),(1476,1657386792527847503),(1477,1711436585125814331),(1478,210013633650735),(1479,25636511791),(1480,68725315739673),(1483,1139532216457994427),(1484,1387177409069383700),(1485,71032472495102539003814066),(1486,8121073729),(1487,1139544862318485724),(1488,126457461932231),(1489,1044936280432279688),(1490,117269973957713831009583108),(1491,210013029670943),(1492,1369155863465828398),(1493,1085496718316462281),(1495,139104932954332),(1496,10940022933),(1498,8781713157805590405283),(1499,208915598770235),(1500,20670021657),(1501,563009331009093652),(1503,169329153245220),(1504,170428262187046),(1505,1139544860908855483),(1506,1058466873409683663),(1507,927847088032825408),(1508,1035941175671111782),(1509,8560194574893215678617),(1510,1135020367473262716),(1511,1103503968926556361),(1512,102265051635863),(1513,74054897792164145543757970),(1514,563009333626634322),(1515,170428664864790),(1516,1053963822665654466),(1517,9187564030580252786884),(1519,495455339551580233),(1520,563001636642365499),(1521,563009333357977659),(1522,4807512974080088863470573134889115),(1523,76170407174420967644823707),(1524,1004412131129745566),(1525,495449841389420606),(1526,495449841389420603),(1527,495455339551465542),(1528,563010433809129531),(1529,27918188603),(1530,1121506818872516756),(1534,1085497266528657584),(1535,122059750908057),(1536,8892235968219987624089),(1537,134704604430431),(1538,9039890987802718191773),(1539,1121527164602957990),(1540,119860459299015),(1541,1135043461647220856),(1542,71335294344902343740719266),(1543,9335124487216131555484),(1544,131954281152575),(1545,12684927138),(1546,8781695141206715383966),(1547,544996032413917240),(1548,1720507014756220990),(1549,145655974592827369775372087065332959723524),(1550,139101912670395),(1552,139104060408019),(1553,1058459173606678686),(1554,1053959968133062742),(1555,1139547610090717362),(1556,138554573144173),(1557,106113140965524),(1558,8892393622248250540207),(1559,1914091971287842864),(1560,1071983719337238694),(1561,127008827957394),(1562,963883581633183830),(1563,8523364145386782736542),(1564,1076489519061254295),(1565,25703686209),(1566,1085497266528575663),(1567,1139540462862434497),(1568,8855428060561995792544),(1569,72241878051680066983215262),(1570,11806479192865823457312),(1571,13423018105),(1572,1040449724778561682),(1575,563009331210444826),(1576,8191322758108935299219),(1578,8892371081157147934856),(1579,138552223965370),(1580,1720507014487474270),(1581,105565935427742),(1582,842270998262964375),(1585,51509674117993261889267637631391498244),(1587,13135162773048992120900),(1589,115460016696548849234460766),(1590,1414199006632304682),(1591,8191340772507713486999),(1592,1135035764393869423),(1594,1099005316765728931),(1596,14362935417),(1597,117660227100730),(1598,131955757547603),(1599,1612349146919657510),(1600,16644571193),(1601,1080966173539754042),(1602,963880284305956928),(1603,990912328102305951),(1604,1062978719843868847),(1605,8486502193434623279290),(1606,1720433888440598590),(1607,9039976582587138564269),(1608,136349643374679),(1609,16644751512),(1610,900828239852978331),(1611,128656283213930),(1612,138552827412601),(1613,67103500542399335240056991),(1614,1711499815500619836),(1615,1612349146650951747),(1616,131955757621360),(1617,3137899),(1619,4612127416275008184346),(1621,109963646017594),(1622,1085489569477435545),(1623,94909827262544455701856282),(1624,72544183293560019114901662),(1625,128657222738026),(1626,122060489228460),(1627,13893099706),(1628,3473529),(1630,138552827412563),(1631,105563922063512),(1632,113262516879511),(1633,4868362683607822023804388231307437),(1634,14094393462681389219899),(1635,9003029039697641357499),(1636,8707921672961711890605),(1637,1085488469965807769),(1638,1720507014487425118),(1639,1414199006430838810),(1640,197369719693371),(1641,105565599031354),(1642,869299194036609184),(1643,1135039062929309760),(1645,1035933479894564927),(1647,169332911341588),(1649,106663500800151),(1650,1062978719843958959),(1651,117660630065216),(1652,549711876443407412981707055255),(1654,105565599539261),(1656,1139540462862344379),(1657,9298240003517040574610),(1658,72544257098552912828285130),(1659,4868362683607822023795042583797906),(1660,126458199482470),(1661,990912328102273183),(1662,76171477274750967471865924),(1663,520010941697286677950813439790964336017412),(1664,7785453843444013490334),(1665,1053947874310463552),(1666,6491123774564741352063424522453021),(1667,126456722931775),(1668,72544183293560018309496978),(1669,196819494387719),(1670,138548666663033),(1671,8523323606392395554974),(1672,14362288145),(1673,63472726119674608206348597806191656964),(1674,8080529691030267969695),(1675,128655746220095),(1676,1720501514378461278),(1677,1441187619047669777),(1678,8191322758108130017435),(1679,999919526551707795),(1680,71335294313372198815359139),(1685,1053952272357073005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2195390,get4 s2195390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2195390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18dc24482a50ffd 0xae101802b102e 0xae01582031409 0x206a169c2a30c6d) (w 0x130423349999906 0xa2c5178b010972 0x11f42fa82030c6e 0x20aa233c02b08a6)) (q (w 0x2e2c3b086d117ae 0x119c42d882b0b32 0x114c23e80b90bea 0x26640158c8b0056) (w 0xae1018a050bea 0x36631b80d90739 0x22721cec84d15ba 0x144c101839d1472))) (q (q (w 0xac426844510be 0x18da1cec203140a 0x24d20a3c43f028e 0x20cc434890719a2) (w 0x119c0a38c8a88cf 0x11f442f88230406 0x2814229847b06ea 0xae101802b073a)) (q (w 0x227a1cec30710e1 0x2092233c0af051e 0x9d22fac827090a 0x296c295487191f2) (w 0xaa44ec307136e 0xcca015c20313a2 0x2f2a199c07b00fa 0x86c5b2489f853e)))) (q (q (q (w 0xade15b89c29333 0xf921a6c3db0699 0xca452c43db87b6 0x1f2629487c887cb) (w 0x2bb24e1c43f17b5 0x55c64d4a5b8b66 0x225e0f6889694f3 0x2e0a2bec57d17c9)) (q (w 0x3c3c44a7d83da 0x61e13681868f13 0x89a366c28d0d99 0xc4011422780fa) (w 0x1d0608087408047 0xa0c06180c118c5 0x225e136889694ff 0x284a4dcc4551371))) (q (q (w 0x6444634a1385be 0x10ec49d48c78b3a 0xc16182852a9277 0x219c2a2843f13ed) (w 0xfc0e481970b32 0x9e441f828b031a 0x23ec235848504ea 0x1c84571880f0c7a)) (q (w 0x204344875b0d8a 0x212c222885d0406 0x20844358831059a 0xac42e85130056) (w 0x12145af883e8407 0xc1c117454589a6 0x134c410885d0b1e 0xb3408d422f90ce))))) (q (q (q (q (w 0x142208dc8671042 0x8bc08d48fb82c6 0x212c222885d0a8a 0x144c101802b1062) (w 0x20fa08dc02b10ba 0x7a6425848503d2 0x166429984690c81 0x1c4c3ad81e910ce)) (q (w 0x111443582d70102 0x1cac34441e99096 0x134c5728c908407 0xac410884b03d2) (w 0xac42e85130236 0x7a62b0860a8237 0x8be41989a91099 0x2c007800d0e21))) (q (q (w 0x1c4623282748a8b 0x7a24d4ca391989 0x2ac441241e984be 0x157c21f896493ef) (w 0x16344fb89a912cb 0x1dac2428bb718d6 0x8bc04087050eb6 0x5d4335422f888a)) (q (w 0xb6415582790d06 0x1b64225844908ca 0x1dac364869111ee 0x13342678ab10eda) (w 0x21345f08307059a 0x1fa43c787c1104e 0x1584169422f845e 0x27de500822e9353)))) (q (q (q (w 0x1f3c3cf87f71a25 0x2edc1d284cd0b32 0x1d6c3b589af1496 0x27dc48680810e0a) (w 0x243627984f109c2 0x280448389550cc1 0x213422287050ed6 0x13cc270822f121a)) (q (w 0x1972117c11b09e2 0x1dac24288250ece 0x1db2486c4450e0a 0xc1c1b3866111fe) (w 0x243441388350ba2 0x49c2c685a7160e 0x193c5d7821b05ee 0x19822e8c62709a6))) (q (q (w 0x2fd418983b10b8e 0x201247fc7050ed6 0x1db45fa86c915c6 0x31f441385c70cba) (w 0x174462088ff088a 0x275c17b81270256 0x189c327821b0596 0xcf22e8c4d3175e)) (q (w 0x174419ec8e507ee 0x189c2698baf0c9e 0x46c27884e1045e 0x16345888882845f) (w 0x320c409882312ca 0x2a222e8c8611046 0x14cc463837f165a 0x1ccc38b864911be)))))) (q (q (q (q (q (w 0x109c2e385f90e6e 0x1ed4583850f103e 0x21842c687df0f06 0x86c17b8107024e) (w 0x189c2698baf0c9e 0x174610f88130ba2 0x19764118a011905 0x134c1aa833d1349)) (q (w 0x174432e833d8c4e 0x8bc40b8c7b0dbe 0x8be08d84f109e6 0x20aa1aac5610525) (w 0x173452245d19562 0x292c2d0865b07d2 0x216c5db80e30c7e 0x1dac3f887970f8e))) (q (q (w 0xb5c040875b0e0a 0x26a453640e39036 0x38e422844501c6 0x1744071833d10bd) (w 0x206c22287050ed6 0x46c270822f108a 0x8e0118b2e81c7 0x31b434386bd02f5)) (q (w 0x1dac47b86d905b2 0x2f8c32d84cd099e 0x217c10f8cdb17c2 0x1e5c3f88bc91056) (w 0x13c427984e10a26 0x189c5cf89ce845f 0x20245178c4085b3 0x33143b686c915c6)))) (q (q (q (w 0x49c16c85131056 0xb2c10d89d705ee 0x189c26989a5175e 0x49e27884e1045e) (w 0x1e04117c2a113d1 0x49e0938513108a 0x38c09385131035 0x7b403540e38236)) (q (w 0x4e40ff411b87a6 0xa34523412787a2 0x24e43264139861a 0x2d8426b84d9183a) (w 0xb661e980de83ff 0x193217bc5651321 0x29fa19ec64b172e 0x4e226cc30d051a))) (q (q (w 0xb22011c28d0046 0xdf464f45d181f2 0xc24126833086fb 0x1e0657e81f08613) (w 0x1e5e2de83fd116d 0x18fa32fc2bb0cbd 0x10419e48b7926e 0x23fe1fd83728083)) (q (w 0xbfa3cbc21b0f2d 0x8ec0e542ff8436 0x259658084be921b 0x114c23d847d06ae) (w 0x197c4f88d169323 0xa0a32fc65f1a0e 0x2f6425c49f1851a 0x291658089f7897e))))) (q (q (q (q (w 0x9d2523c68d04d5 0x29246694a6d88c2 0x2e844b24a898506 0x2596229847b08fa) (w 0x11f44c883891489 0x34624c8c45308f6 0x9b4553436b86d6 0x1c14388863e948b)) (q (w 0xa3447788f70d8e 0x286a545c2df061a 0xba4163435986b2 0x286e147805085d3) (w 0x1e6c3e587f31129 0x2a3e14788d0912b 0x3074552c3f70a09 0xcf626989a5067a))) (q (q (w 0xb66038807305b1 0x3fc68f8b4d00d5 0xa3445b4aa785b2 0x141a55cc5f5155f) (w 0x5240398c87157a 0xb2c0538ab8957b 0x7946798b7f0e82 0x130416d8967148a)) (q (w 0x1cc03885f3157a 0xcf455382d90ff6 0x2af653e82c685b7 0x12e453c811b0c46) (w 0xb6407f88a7190e 0x2b4e15d89588237 0x1d6c32488df0e12 0x28e432c4ad78ec2)))) (q (q (q (w 0x188c161830115bb 0xb2c26084b90886 0xaec56b8c9d0c76 0x1fec16d8795139e) (w 0xb1a16dc33d01fe 0x2b5e66181e51332 0x23dc38488831299 0x19643b6876b0c92)) (q (w 0x24f441547098576 0x19643b588f71106 0x6042e0839a927b 0x2e1426883730eae) (w 0x606679852707a6 0x237c4f88a730cb1 0x18fc3b0875b0da2 0x2ae405380a50172))) (q (q (w 0xc0426081930596 0x40468f88a70c4a 0x1fec522818104de 0x64e3578d06814b) (w 0x18f43ad88df0cb2 0x16fc1658cf70b1a 0x2d343ec841b096a 0xe6e22d84590c3e)) (q (w 0x162c53e84b505d1 0x7b41cd8b1d064a 0x188c22c845b19e6 0x2963fd80a50c3e) (w 0x29461481930e11 0x29616d833d0ff6 0x2e144b389991991 0x259c10042db87a6))))))) (q (q (q (q (q (q (w 0x267c10b8b4e8737 0x8040c0800d112e 0x12d645384b7178a 0x170640483651019) (w 0x9b43c58aa51a41 0x1abe4538b8519e6 0x1224384c7a51089 0x105c285816d0b82)) (q (w 0xc743c483d10fc6 0x2e1467986af063e 0xcf43fd80a5114e 0x106c25781808d5f) (w 0x254a257c9670132 0x330c1e7858d0b7e 0x14a40c043cf8602 0xc743c483cf0c3e))) (q (q (w 0xbac04c84af063e 0x1fec26084d112ce 0x29419e86af0303 0xaec614898e814b) (w 0xf3c4ba8838879f 0x1c2422289cf1852 0xcf43fd80a5079f 0x12be242883a814b)) (q (w 0x144c415888510b5 0x1dac22288f70d22 0x1fec62c87090eda 0x1abe05284e10082) (w 0xec404383b31069 0x197a1d9c71706da 0x1abc59183b30eda 0xd1a1d9c0a509c2)))) (q (q (q (w 0xa8c0b68b730382 0x12242e041c185a6 0x7063fd87090382 0xecc5e18789063a) (w 0x197e05284f109e6 0x259c3c482590109 0x197c27f84d109a6 0x29427884f30766)) (q (w 0x1c32052c62b01c6 0x2f1c5e68c351722 0xece11c861084b3 0x213427fc4671021) (w 0x2963ae80a48cbf 0xb040e380f90245 0x1d41208b6b0592 0xbfc0a246af80e2))) (q (q (w 0xa1405f8800828b 0x111438286cf165e 0x1e964b38b04817f 0x20ac4138bdf1049) (w 0x21042498810906b 0x23c416f8834912f 0x25362c98d16906b 0xb2c4bac9f30cb5)) (q (w 0x17462e88122931f 0x2a9a4a0c26f1281 0x220c52f499f89e6 0x29f651c8c1893e7) (w 0x10cc1c183530641 0x20cc186865e8643 0xe0e2b2862e86a7 0x28e456940a5814a))))) (q (q (q (q (w 0x9b4036465f9066 0xaf2552c2e916fe 0x23dc4d9863b1312 0x80215ecc190ed6) (w 0x330c192896709e6 0x2b5c1f749b39912 0x13cc07f85f30236 0x33da08dc32500e6)) (q (w 0x162a0dbcb77036e 0x1f8c11f8cf30a4e 0x33ec5bb8b1d064a 0x18422f9c4d1079a) (w 0x28bc0de82590bc6 0xecc1924ab98abe 0xbfc16043b3963a 0x18443098241161e))) (q (q (w 0x157c51781bd04b2 0x17062e0881095a7 0xfb467983210f11 0x9e0138059030e) (w 0x61e4208bef10bd 0x16fc0c381931279 0xd64448858b0b1a 0xcf41ba8a4519e6)) (q (w 0x4040ef89670206 0x114c23d8ba1097e 0xc8605284ef0056 0xaf20c3cc71030d) (w 0x61e61481870326 0xdd40ef84c10642 0xac19e845308f6 0x170215ec0a509de)))) (q (q (q (w 0x1b3c36383219772 0xc0417482830596 0x404064874114b2 0x33cc04b84f904de) (w 0xd6605c8453148a 0xb04164821317cd 0x33a124c26d0492 0x18940c48c5d05ee)) (q (w 0xd64034803b04da 0x11ec15e8389070a 0xac19e845308fa 0x1432034c0a509de) (w 0x1d740344189886e 0x18bc2b2896480d3 0x29427780691476 0xfc152812480d3))) (q (q (w 0x15c2688200814b 0x48c5a78cf2824b 0x3e45cd82db05fe 0x187430c80051a3e) (w 0xba2100c61b024a 0x86c3ab82bd8afa 0x26cc12382db8b7a 0x186409282010236)) (q (w 0x1a4313861d0c36 0x64c3b68c188237 0x1c24222865f0d22 0x189c08d8193939e) (w 0xbfc0db411b80d2 0xb2407c84ab0966 0x2c7416d41b78582 0x7ac0db85f31366)))))) (q (q (q (q (q (w 0x1e2430e861b0c32 0x64c279862709e2 0x46e03486270236 0x161416585bf11e1) (w 0x16ac2608257058e 0xfbc25c830103ca 0x49c12c80ff154e 0xe6c2d5874506aa)) (q (w 0x189c30e861b0c32 0x362093c11b00d2 0xb7c41640d98abe 0x64e41a88f10b26) (w 0x16ea0dbc7671071 0x1abc3058a03028a 0x62412c414584be 0x3fc07c8cbf028a))) (q (q (w 0x1584313861d000a 0x32fc284418986aa 0xb6e1aa861b0972 0x71c16380ff18b5) (w 0x182c10c82ff041e 0x259c13281930b7e 0xc0416d84c109aa 0xd5401e87fb0312)) (q (w 0x189c093861d0ac2 0x366034811b01b2 0x282c12b898f1809 0x1d140f583010b1a) (w 0x2c3c0f441278afe 0x189c30e86af028a 0x16ea0a2c25f0ac2 0x10f40e381e90432)))) (q (q (q (w 0x5141d98c5b163a 0xf412c825f024e 0x1a4313856106aa 0x13cc27884e10236) (w 0x2ae4569412781b2 0x18dc5b8855f0766 0x13cc093855f087e 0x187408d80d909e2)) (q (w 0xf3a06cc0690c4e 0x98c1a0411b824a 0x3e408d82eb00b2 0x1fec150861b000a) (w 0x36403486271402 0x49e0c084b48237 0x273c384844514f9 0x46c180831f024e))) (q (q (w 0x187430d86191402 0x46e03480d90c4e 0x187430d81250f15 0x17b42da8026824f) (w 0x49c16080ff01f2 0x187430c80051a3e 0x8bc08d402785d6 0x28040e0411b81b2)) (q (w 0x26a420a41278c4e 0x49c18e8789186a 0x13c4279822f0c4e 0x36603480d90236) (w 0x18640c387cd0401 0xd5430d84bf01fe 0x2e8426084d112ca 0x11ec1ba862703be))))) (q (q (q (q (w 0x364034861b09de 0x3fc0a980048237 0x79c0d08248824f 0x347c10086950bda) (w 0x186c23e812715ee 0xbfc15e414589de 0xe6c661875700a6 0xa945c34181824a)) (q (w 0x8e40c089910aca 0x18640a28c5b163a 0x11ec1c286270c3a 0x186c23e812715ee) (w 0x1a4277811b179e 0x157c0a3414581b2 0x186c23e811b028a 0x46e03480d909de))) (q (q (w 0xfe40b684130a19 0x40c160831d12ca 0x2e84268896705d6 0x11f4093861d03be) (w 0x9a081c4ef0c36 0x2d2c3d68af7063a 0x49c08d8103179e 0x364277847b08fa)) (q (w 0x9e03486270c36 0x9c07184ef0055 0xe42a640278c56 0x10842a6402b872e) (w 0x10642a440698a96 0x22fc01540d9883a 0x1522015c55b072e 0x3452071c54d16d6)))) (q (q (q (w 0x40e2a88759030a 0x69c0c28d151829 0x310c3ac411b8a96 0x1f642f5800c824f) (w 0x156c0d2854c828b 0x152412285f0828f 0xec09341818a9a 0x2a9c57a800f001a)) (q (w 0x312423d41279a3e 0x148c2928694830f 0x64e0918d0e8313 0x1a520e0c39508f5) (w 0x18c20efc00f001a 0xe4443f41e98c4e 0x7fe31381fe8403 0x3fc07183570075))) (q (q (w 0x1532107c4b70972 0x309a01cc0390076 0x196211cc45b04de 0x163c28a85771946) (w 0x91c2f842458b86 0x24ac45c854a8493 0x116c01c425981c6 0x8b44da42bd88b2)) (q (w 0xb6e0f082c6845b 0xd661e885e90fc5 0x229a1c4c0551455 0xcf2116c101045a) (w 0x23c43fd433d8c4e 0xb2c44c85bf145a 0x52404c84c1016e 0x29e43a0830102a6)))))))) (q (q (q (q (q (q (q (w 0x1c416c899f00d6 0xaf41cd805303ca 0x1d5a04cc027067a 0xe41e9800f0bd6) (w 0x26205bc2591a3e 0x2dc4cf8153123e 0xcf401382bd024a 0x343a04cc0270ab6)) (q (w 0x2de55381270432 0xb1c10b81a30315 0xe6c05b825901fe 0x2640f6826d004e) (w 0x4965538144816f 0x49412c80ff1579 0x9a093c1ed04da 0x28443b641538056))) (q (q (w 0x68c0c5818d0cb2 0x9c18086350516 0xb1c16581270b7e 0x2dc30d825901fe) (w 0x26409281ed04da 0x86457a40b7804e 0xfd40a4800d1a1e 0x4962ac81250736)) (q (w 0x156400a801102a5 0x26405b812508a6 0x170c41d4099804e 0xa9401e40b7907a) (w 0x48c11d86af038a 0x9c2a58071056e 0x1b2418687008247 0xd4c31f88f10ec2)))) (q (q (q (w 0x1b2416f8700824b 0x49412b863b0ec2 0x2c8c01e81cb0516 0xb0410e861d031a) (w 0x77426a84c10246 0x152c11d85bf12ce 0xcf42da8c29004e 0x48c1758b488247)) (q (w 0x12fc0388259034a 0xd5c1c384d101be 0x8b4624803b041e 0x26401382bd0302) (w 0x64a091c0270ab6 0x12dc25f84d501fe 0x281400a838907ae 0x9b419e82590582))) (q (q (w 0x27dc07f800d03ce 0x264013855b002a 0x6e435741258246 0x17c411d87d50492) (w 0xcf413681a3180e 0x9c09180990c6a 0xb0204cc1250c36 0x5f40bf854b0492)) (q (w 0x156c04c412384da 0x49430d8631004e 0x16ac2c24099804e 0x24541cd412583ca) (w 0x49e2a985df024a 0xc041aa88f104ad 0x3c31780ff000a 0x266430585bf0bce))))) (q (q (q (q (w 0x61c19e82cb0426 0x83c26080390f4a 0x154c15e8127045a 0x22a2002c0270132) (w 0xd5412b88f105be 0x3fc59082c30602 0xcf42a480e30b7e 0x8b410784c1030e)) (q (w 0x2642a982bd024e 0xb020a9c005004e 0x77412c817d9642 0x54a0bfc55300e2) (w 0x37c4e683571386 0xe43d2800502fe 0x154c09382bd045a 0x562002c0270132))) (q (q (w 0x5fc007831f12de 0x134400282eb04ce 0x8b401c820f0f4a 0x2640938553057a) (w 0x24544fb4005804e 0x544c0800d01fe 0x2642a98127000a 0x259c25b4005804e)) (q (w 0x17a4212875f0133 0x21e2093c35907a2 0xf1c023830d0f72 0x75c35e86b70de6) (w 0x23c41f9822b0286 0x145445d8539031e 0x1cac46f836d117a 0x1d843b1875b0e2e)))) (q (q (q (w 0x30a401f82570c7e 0x145452c80be82a7 0x95c16f8827105a 0xdcc1dd80a502a6) (w 0x18d2052c35f032e 0x29205fc3bb036a 0x16fc0fa84c101a2 0xd742a484170a92)) (q (w 0x1bc0c3834b0722 0x12fc26889670202 0x126403480d9096e 0x49c20080730552) (w 0xcf401380050ebe 0x2942ad8026814b 0xd741178372814b 0x1344080806f0722))) (q (q (w 0x9c06c84b7097e 0x14052855b0ebe 0x68c03440a5804e 0x9c00280a5024f) (w 0x20f2052c0270ab6 0x85465a41538926 0x179421b86110c12 0x9c00280a50aa6)) (q (w 0x1bc1928d1e800b 0x1494291807300ea 0x3052052c027000a 0x1b403585f10ab6) (w 0x148c30f80a5045a 0x9c00285210a4a 0x9c00286190c62 0x9c00286191252)))))) (q (q (q (q (q (w 0x27ca052c4f1000b 0x95c1f9876b11ee 0x13bc61484e10526 0x9042a54159800a) (w 0x8dc2a5417f847a 0x2c01c41818476 0xea0c9c4f30e5a 0x7ac2c5894107a6)) (q (w 0x64c0ac81b58bd6 0x1427980e304b2 0xb220acc027014a 0x1e5c55241b98f02) (w 0x7ac2c584b307a6 0x5620eecaf50bd6 0x48a0acc0270ab6 0x343c0f381dd0ba2))) (q (q (w 0x48e1368259001a 0x55c5a685f10235 0x9b4091807101fe 0x1401381590ab6) (w 0xe5c3e84123814a 0xb2412c82470ab2 0x2c5a0eec00d03ce 0xb245a681850be2)) (q (w 0x5640ee807102ae 0x188c22c84530962 0x29400280270246 0xadc1e584bc8247) (w 0x189c26989a5183a 0x9c11c8c271a12 0x1427986270082 0x10468441598246)))) (q (q (q (w 0x8e4313815908b2 0x40a020c0270246 0x2d342f8811b162a 0x12c40ee807102ae) (w 0x541368c7513d6 0x48c31382390082 0x1060028027014a 0x29620f84230a91)) (q (w 0x2c3c31782ff1165 0x179c0bf81810c16 0x154c0528259001e 0x2c0bf89408207) (w 0x7fc12c81030072 0x142798553014a 0x305201cc0270082 0x20ca081c259036a))) (q (q (w 0x13cc081411b861a 0x29401c85df0cf6 0x9c00280410aa6 0x2604279800c8073) (w 0x1042a980a50072 0x164201cc005004e 0x225c64e875b142a 0xb4c27082cb0762)) (q (w 0xe1c0be80050072 0x2504071803b1892 0x29412c8cb102fe 0xaa020c027000a) (w 0xa840e583ab09de 0x12ac25982eb0b6a 0x9b40d382c90582 0x38c01c8041002a))))) (q (q (q (q (w 0x32c40bf89410302 0x9c00280a504b2 0x9c0f480270ab6 0x6d40c940418072) (w 0x964071814509e2 0x104013855b09e2 0x10600284f3000a 0x25e450185010109)) (q (w 0x64a042c5e704c2 0x2160528085001a 0xe2081c9810019 0x140208553010a) (w 0x9bc0dc4039804e 0xe2020c07100d6 0x18ba002c00509e6 0x9c2ad80050c32))) (q (q (w 0xe636889f0800b 0x38a042c5eb0b15 0x211a091c0d906ae 0x1ffa0a2c5c3095e) (w 0x2fa0acc8131722 0x2fe034838b0866 0x24c20bec5eb16b9 0x2dac486417f8e42)) (q (w 0x24dc3214185948e 0x6d616f8aae8327 0x1df20c9c2df0325 0x6942a741b986ae) (w 0x27dc02a8bd083bb 0x21aa0f3cc6f07ae 0x3a0f4c8630b26 0x20ca0ffc5230402)))) (q (q (q (w 0x1aa107c8230a56 0x872109c5230a4a 0x8b6131833f035a 0x2b7a0f3c1e708f9) (w 0xbf41a342378646 0x149403642398686 0xa7c4fa423b8a46 0x92615381c4847b)) (q (w 0x2dc2153c93310bd 0xfc0e342b7807e 0x193c11b864a857b 0x7762ae81dc846f) (w 0xb66290855b02f9 0xcb217ec2cf1125 0x346c1278893059e 0xbfe0438824859f))) (q (q (w 0x49a191c367107d 0x121c3e041278a4a 0x172c0ce89e2867b 0x3c40ba82ae86a7) (w 0x77e00581de855f 0x20b445085151605 0xd5c1cb4359904e 0xdce2cf8b3a86db)) (q (w 0x15ba1c8cbb90ffd 0x182a084c1330212 0x21a1cdc5ab0ee6 0xd6440043ab8e2e) (w 0x4dc09a828286b3 0x4de2e18afa826b 0x14321e3c6d10229 0x72a1e7c4170846))))))) (q (q (q (q (q (q (w 0x210a1f6c1a504ba 0x6521f7c447088a 0xa7c62a889f0346 0x8b20cac03f04d2) (w 0x86410582170672 0x227c3468161032a 0xa7c1f6826918aa 0x3641eb4195807e)) (q (w 0x205c3a888268417 0xfb616f89ca845b 0x193432582ef13b1 0x21ea1fcc62707e7) (w 0x27621bcc37706f2 0x2e92200c64f0b5e 0x9b416d44178b36 0x207c49a881a85b7))) (q (q (w 0xb34492898c8833 0x2eec3d48768883f 0x8b6116884c8843 0x20a2212c4c51065) (w 0x164c42844ab861a 0xc4c66944af90ae 0x209c22283588963 0x8ec0378c1486b3)) (q (w 0xbf2109c5250426 0x174c2bb42d185a2 0x189c31942fd8786 0x1434094816e8967) (w 0x55423f416f8a0a 0x186c25ac0a501c6 0x290427ccac70c32 0x38a280c38d0ab2)))) (q (q (q (w 0x62223cc47902aa 0x6262a4861f18a2 0x32c0648103006d 0x4b609684de806f) (w 0x153e02981e5181d 0x2c01d80351611 0x151201dc00d001e 0xee54a803b0922)) (q (w 0xec24885630a89 0xacc54a403b952a 0x3840b683b68567 0x24843b6828b1226) (w 0x12543868aff0cae 0x5c159897109c2 0xd457b8a950076 0x5e007800d0016))) (q (q (w 0x5c3df861b0c65 0xee007800b001a 0x5c3df861b0705 0xace007800b001a) (w 0x124c1dbc2a50e19 0x5c01d82b30a8a 0x30d424483b68077 0x1c3446680170076)) (q (w 0xd401d8c350912 0x2e006800f0016 0x36186828d07d9 0x1002007c4470101) (w 0x158c1dd40179136 0x22243294035887e 0xace14d81148077 0x2a00bc01707e5))))) (q (q (q (q (w 0x1ae037806d00d6 0xc92036c3671005 0x124c40a406f80ea 0x193c26e8a62876f) (w 0xfce289800e87db 0x20e2200c6270705 0x156c013883707e6 0x2ee436289d10926)) (q (w 0x100431383ed0596 0x15163b0801887e7 0x1adc33380ed0f85 0x15f614f88fc8adf) (w 0xbe01780310509 0x2f522c8c6e916f5 0xfc01a459f888e 0x15340cb88d0806b))) (q (q (w 0xaf412445ab8b7e 0xaf629087c48493 0xd0a2ddc52115e5 0x138c42b45cb91ca) (w 0x179c2f2800a8ba3 0xbac18f83448ba7 0x16a421e86088bcf 0x18341f582bc8bdb)) (q (w 0xaf62ef80550b52 0x219a2f9c3eb0b05 0x1164035460d8b86 0x124c41f464388b6) (w 0x152a32fcc47101e 0xd241a181ab16ce 0x52465b82588d1b 0x152c03485f08d2b)))) (q (q (q (w 0x1a541a0825d0356 0x98c56a40698d1a 0xc7c00541ab80b2 0x17a42f5800a8d1b) (w 0x1abe18f82c08d2b 0x38a374c15516e5 0x163c54d40a5814a 0x1c362e1880a81c7)) (q (w 0x11e623f847908f5 0x148c1c984b508f5 0x36e27b80da896b 0x61613580710309) (w 0x1232135c51d149d 0x1164473448d83da 0x1d061d0866a8a3b 0x26c23acc5c716a5))) (q (q (w 0x53c192475f854a 0x20e20a7c2c70582 0xc9641e884106ca 0x2a13dc2df04f5) (w 0x1154035476782ae 0x28e44a7477388ae 0x162c1f883d48f03 0x187c22a84530b0a)) (q (w 0x1e2e2f48a288f13 0x2eda3cbc999111d 0xa023d2c65912a2 0x158c12447a99606) (w 0x199c1b088928493 0x1be039806e86c3 0x131447b892310a5 0x1eb632c88f10ed6)))))) (q (q (q (q (q (w 0x1efe2898519033d 0x100e2e484030bf1 0x17262f085e30015 0x2ffa137c26f00d5) (w 0xf6a2f1c65b09c2 0x1af4379806509ce 0x11e21edc40b03ae 0x15641c688810846)) (q (w 0x2114271884e8817 0x1f161898c8c8de7 0x20623e6c4931049 0x183a3e8c829060e) (w 0x111c40347d58b92 0x20d62b089d09007 0x23923d4c3030f51 0xf0c60d483989b6))) (q (q (w 0x17c403987468787 0x68c46747478f66 0x21fe30d80668f67 0x1e263b98c230f11) (w 0xe64209807302dd 0x17042498324911f 0x2246123800a8b83 0x223c24089ef019d)) (q (w 0x21fc22b84550ac2 0x276411b4457922a 0x62c6808c2303b6 0x6842e086330376) (w 0x186c30f855b0ac2 0x13dc00587730c46 0x186c317845709ea 0x59427b83f48343)))) (q (q (q (w 0x2cfc0d041bb80e6 0x83424141a18c36 0x124c40541db84ce 0xede1db87fe88af) (w 0x2c8a2e0c61b1361 0x48a317c1a10c36 0x17c437680710476 0xe4c3be4123883a)) (q (w 0x6e4109820a8477 0x149403541238246 0x189c11b41b98a46 0x189c3188835000a) (w 0x48a105c4d3004e 0x56440b41238796 0x23dc39d8bb70427 0x19643b6876b0da2))) (q (q (w 0x14015822f0962 0x68c2a585bf024e 0x9c2ad81b900d6 0xac067891e8057) (w 0x68c2a585f100e2 0x30a42ad806b024e 0xae01381b90416 0x312411d81470e8d)) (q (w 0x33e00a81b90ab6 0x2fc4af8c950975 0x17c4039820117a6 0x11640dc80050e5a) (w 0x2fe013855b0246 0x23dc38088830e75 0x1db43b586c90da2 0xa840c684b1023e))))) (q (q (q (q (w 0xf40e581c70516 0x51c0d28181070e 0x30a42ad85bf017e 0x33c00281b90416) (w 0x56205fc0270056 0x12ec072822d189e 0xbe4258821d12ce 0x82c15081ad0362)) (q (w 0xf944d34147800a 0x29c20acc88305be 0x634609815900d2 0x98c04c40698ab6) (w 0xf940ad8b268133 0x2642588a711106 0x116403481cd0496 0x1cb40f98147007a))) (q (q (w 0x143be8387034a 0x540dc80bf180e 0x156c0158123019e 0x82c61485b5004e) (w 0x12c43d28212807b 0x264589834680d3 0x51c01e806902ca 0x48c10585b51852)) (q (w 0x1df422c835103fe 0x7cc067872d0ab6 0x6e405f8c07034a 0x140158015004e) (w 0x25542e18a8e8057 0xac432881110d2 0x6e460381970416 0xae0028027017e)))) (q (q (q (w 0xf615089ff004d 0x247c04cc1c10139 0xac22d802709de 0x1ffc5f888008057) (w 0x27640688110e1a 0x2bc53882990841 0x26fc419406980d2 0x2fe0d78cbd109a)) (q (w 0xac614809d00d2 0xae002820b007a 0xd62034c0bf1021 0x2ba440b409d94b2) (w 0x2e4421086c9108e 0x2fe16f80af15c6 0x201408a851514d5 0x1ec43ed877f1016))) (q (q (w 0x1a404e83e5017e 0x1a6002820b0962 0x13bc48f8099030d 0x79a04cc453004e) (w 0x40c27d8453000a 0x156c04c8015024e 0x280401380690056 0x102c496402b8056)) (q (w 0x2662ad82d280d3 0x9c04ec55b0525 0x18643af402b8056 0x14ea05fc1a5180e) (w 0x16ac49640cf90ea 0x18ba081c559071a 0x2842091c61b1482 0x1d7a093c11505be))))))))) (q (q (q (q (q (q (q (q (w 0x2d5c54541478c4e 0x23bc36488f70c7a 0x51c434811505be 0x1e7c4178c11051a) (w 0x26409187f70f9e 0x3260648c328133 0x212446585590c6d 0x223204cc2a50132)) (q (w 0x1b440114123878e 0x1f3c3cf89890ec2 0x1314223885b0fee 0x264013885310d2) (w 0x9c44644147905e 0x1d8438988ef0032 0x144c34880810e0a 0x216c24288490c5e))) (q (q (w 0x214c2238a2f107a 0x5664348099004e 0xd0c16589930031 0x214c223885b02da) (w 0xa8c4348099004e 0x1e340a381590602 0x18ec2318532828f 0x17a44b541598c2a)) (q (w 0x9b4137415b8016 0x61e0a383b08303 0x138c0d6c30d104d 0x6e622388288363) (w 0x20346088a13105d 0x1f3c3fb8869028e 0x5ac56c41c18f3e 0x79e0a3880c838f)))) (q (q (q (w 0x7ce483811b0cb1 0x2042100c4251051 0x342109c8070032 0x4408240d18022) (w 0x41600981048023 0x1aa009c0130169 0x404035409b8136 0x2ce059806a816b)) (q (w 0x7fa035c0fb00d5 0x115425a40fb88b2 0x10603580408203 0x9ea0ffc51b05f9) (w 0xa3420f421d8532 0x8de2898402845b 0x2b8a091c28d0245 0x1d94636426d8d92))) (q (q (w 0x63c1b0426f976e 0x9ee33485350a66 0x1e2149c6b3033d 0x121c41040798c2a) (w 0x173c187865885f3 0xd6618889da85fb 0x245a1b0cb4519fd 0x6221d8c4f70196)) (q (w 0xe3448b8c390aba 0xe340ee41898762 0xf1c2df82b4878f 0xec427a800b09c2) (w 0x233a15ac4950ffe 0x2ffc40941a7834e 0x2a1a1e3c5c3173a 0x10cc1e3881f0ba6))))) (q (q (q (q (w 0x1dcc40e81a70dbe 0xad44408b6d0312 0x62624a87ff0762 0x108c24188910689) (w 0x25f40d3c1bf02d6 0x184c2d385b31272 0x9a421f856313ce 0xad62e38958837f)) (q (w 0x1c121d8c489102d 0xe821e3c4470a2a 0x205203cc18f00f2 0x22143b087170cca) (w 0xf2e40d8823103e 0xf2c1f2ca2f0721 0xb7c44287610d92 0x18cc313881f1046))) (q (q (w 0xf2e4098355054a 0xf2c15184b30cb9 0x274441143cb9036 0x8bc2b28ced0807) (w 0x205404086c50722 0x206422385130926 0xf2c3ff80271036 0x1ffc152886c8723)) (q (w 0x49c5098197031a 0x1ed4258828d0246 0x48e19487830fbe 0xe3422984ef08f5) (w 0xf2e2748900824f 0x48e4e881231045 0x48c40982d314c9 0x131440c8127102e)))) (q (q (q (w 0x48e1c889d11046 0x33a4284440b90c2 0xe408a441d89de 0x107440984b1051a) (w 0x131440c891f0172 0x205c4e8862f1046 0x1f7c3da81230816 0xe442ad84c10f06)) (q (w 0x205428083b08073 0x18dc15187ff0926 0x6d208ac3910aa6 0x2bc41a88230072) (w 0x1ffa01cc1151026 0x23ba01cc03906aa 0xa341c885c10962 0x205208ac2a51026))) (q (q (w 0x45440b848507ca 0x22143b088f70d92 0x207c169881319da 0xedc01cc4030072) (w 0x1ffc1d883910a02 0xe61c8855b0072 0x208208ac81705f2 0x13e2091c0390522)) (q (w 0xbe608a82a3871a 0x2b9a1c8c2df0031 0x111c43943b18072 0x208c5648819076f) (w 0xe441085130762 0xbe609182f91036 0x2a221d8c16d0af9 0x1e74270847d0172)))))) (q (q (q (q (q (w 0x26b43a588df1116 0x208409182f91026 0xbe608a861b0072 0x195a1f2c4e7174d) (w 0x171c40b83751806 0x9440c87590832 0x158c40f80390a7a 0x237c3a9872105f2)) (q (w 0x48c31640258e96 0x9601c8821004a 0xe441081890229 0xaca012c0251036) (w 0x155c5b74115861a 0x16ec1cd8a828247 0x1fba0c4c5df0c32 0xace14882e71412))) (q (q (w 0x2d1a17cc5d911b1 0x94655439b8522 0x1a012c0391042 0x14ea003c93f0bb2) (w 0x100e33f84170322 0x2142132c26517f9 0x534082440b96f6 0x534008441999c6)) (q (w 0x164c405414d8832 0x10762c9883a8833 0x225220fc593108d 0xda210c5930b4a) (w 0x1dca01bc393072a 0x292211c61f10de 0x11fc23d80cb0192 0x108c23f40a58846)))) (q (q (q (w 0x11562c988588193 0x107a1ddc4350775 0x124c20c441f890e 0x13d427b800a886b) (w 0x1e542aa8c9688b3 0x10fc695445b8b26 0x116c2c682690c26 0x2db4543445b8f2a)) (q (w 0x1e54248841d083e 0x16fc681894f09c2 0x118e22d894d0cb2 0x118a241c2530661) (w 0x116e22d8d031876 0x152c16f81970d99 0xb4c30c8d03129a 0x7a43ca85531252))) (q (q (w 0x107421a863908b6 0x182c1258609087e 0x7a43ca85530b1a 0xe4220ec63908b6) (w 0xc3432c876b11ee 0x340a21ac41d0b7e 0x154c257843505a6 0x18e422d81e90f2a)) (q (w 0x118e298846c886b 0x2bc262844700a2 0x14636486fd051e 0x139418c8a4b0841) (w 0x1d843b686570cb2 0x12bc21a841900a2 0x174c09885bf0b46 0x14631c8795083a))))) (q (q (q (q (w 0x14220ec0050071 0x18e422d81e90056 0x10d647c8bb880a3 0x116e3ca8cad1a55) (w 0x279a20fc4ef083d 0x1e5446f86570b7e 0xb2c14588ea8967 0x1d6c3a580190c5a)) (q (w 0x107c2578d2b0966 0x13840b687950c72 0x14422a441f88b6 0x116e21f8bfc88ab) (w 0x106620f84950831 0x1e5220fc26908b5 0x18e420c81e91402 0x106414a8d028833))) (q (q (w 0x253225ac62d0967 0x8d424144f98832 0x81c44984210d7e 0x1e542fb8d1b05c6) (w 0x1d5433c895b0b46 0x12d43a588df171a 0x13e422a84191a06 0x1c8402889cf000e)) (q (w 0x12d43a588df0ea6 0x183a103c4b308aa 0x111c09c42358496 0x273c4ad8027095e) (w 0x7a42c987f30f96 0x340c31c8051040e 0x2bc40340518832 0xb8e1668466840f)))) (q (q (q (w 0x331a20cc2471981 0x1b4c49744218a42 0x177c2c244558eb2 0x120e16b8bb888cf) (w 0x217a257c627002d 0x156c15d44b3920e 0x115e22b883a896b 0x13e642985c310a1)) (q (w 0x29c227dc4b513a1 0x1e6c3e582a1001a 0x170c27d88650fe6 0x1c3405784b50c6e) (w 0x51411782be8afb 0x13e43ad84e311be 0x211c614802b0816 0x5162e184fb10ca))) (q (q (w 0x3360d180cd11e9 0x2fc1ca854b0016 0x18d42e080a50c32 0x16fc15281450476) (w 0x2fe2be82bb096a 0x21242808493016d 0x2fc0f382bb0912 0xc344748a06816f)) (q (w 0x5160b285e6817f 0x12aa11dc0cb11e9 0xd9442b41b18362 0x1c2437984e3057f) (w 0x195c0d886588817 0x85c09580588363 0x12d628c8080842f 0x137a27dcaf50015))))))) (q (q (q (q (q (q (w 0x30f2029c05700a6 0x5b459483471332 0x145c3a0426184c2 0x137e38287ab0ef2) (w 0x1ae4078817b199d 0x10c36c84df0d4e 0x23dc5db805d00b6 0x14b413c44df8e0a)) (q (w 0x1b1c38284df0156 0xb5c26288f7176e 0x137c2328cde89bf 0x1f8226fc6c705ae) (w 0x1f6c2ad82d3045a 0x15f6013807b0906 0x2661aa86eb0131 0x15f405787db11ee))) (q (q (w 0x1fb426f87f9004e 0x23dc4d786c7098a 0x15f647b86ea89bf 0xb5c4428ae303cd) (w 0x84a0f3c8f70d8e 0x23dc16b863906aa 0x9c29084668427 0x1b1c16b8ae30426)) (q (w 0x31b40e781e700a2 0x23dc44183070b1a 0x280442941e78db2 0x144c38281b9088e) (w 0x1ad20dcc1e706ca 0x14b452187c305aa 0xb5c38283a10a2e 0x169426f86d90d8e)))) (q (q (q (w 0x213a109c5930b46 0x23dc16b81b90032 0xb5624188068373 0xb4c2a986eb10a5) (w 0xb5636388f705aa 0x1f3c26282130c81 0x23dc16b84470f3e 0x6e416a86eb1522)) (q (w 0x26ba0dcc2a111ee 0x23dc31c81b90402 0x26440041b983ce 0x18dc1458275015e) (w 0xb5c375882f0aa6 0x9c0f386c711ee 0xf40dc40998372 0x184078403d8132))) (q (q (w 0x294c0ba8cce8133 0x1e8c43d41b9893a 0x121c42142138fa6 0xb560fb8c6c8543) (w 0x2edc36c81b916d1 0x6e647b82d70c7e 0x31b44a4809902f5 0x2ac38280f1027a)) (q (w 0x18fc5db86d908ca 0x131447b8a4b05ae 0x1a1c35486bd0f86 0x1b641d283a10cda) (w 0x2edc1f4801d09be 0x23dc16b863f0232 0x15a436382d704f2 0x26647b8bb700a2))))) (q (q (q (q (w 0x26208cc5c90b09 0x9e447b863f08ca 0x1e5a04cc6c705ae 0x10dc51086111446) (w 0x1a0a0bdc16d1652 0x7c26f84cb0372 0x81416b863f07d2 0x119604c88f7176e)) (q (w 0x14b438286c70e21 0x23dc16b863f176e 0x203a233c2910132 0xf423386c7130e) (w 0x119c407828f05ae 0x4f416a4483807a 0x1f0c04980f100c2 0x19b435486d9132a))) (q (q (w 0x137c00f86870d7a 0x81416b863f07d2 0x24e04c88f7176e 0xa2c0b683010471) (w 0x41c0878aa3055a 0x1b1c16b86390552 0x24c38241078db2 0xf43e9852d0372)) (q (w 0x81400f84df0d06 0xb5c31f83e90132 0x31b40ba88f7176e 0xb5c31f81070626) (w 0x120c04c86d911ee 0x1274049410788ce 0x1b64636894902ea 0x23dc16b863f0132)))) (q (q (q (w 0x24c00082ae821f 0xc5c18387b908ca 0x14b43548705021e 0x7c26f86d90cda) (w 0x18fc1f48099040a 0x23dc0838bb705ae 0x16200fc8f71496 0xbac163409384c6)) (q (w 0x2d43108581079a 0x2a04cc5270a52 0x2661e8809913fa 0x41e0b285030fa9) (w 0x2762087c22504a1 0x12443f241b9841a 0xabe00c87ec8473 0x2872163c30d1a35))) (q (q (w 0x3fc07d800b07f6 0x7ac20d8b9b016a 0x7f419940fb8582 0xb5600287ec83fb) (w 0xc5e3ed84930fc9 0x29421f4c2df0665 0x236c568446586ca 0x120e24a87da88cf)) (q (w 0x12764d689091a35 0x127226fc29f1801 0x16c4472449d8522 0x17f20dfc41f037e) (w 0x9a426f45038b8e 0x140a241c48309bf 0x1fdc31687530e72 0xa4403e807f0906)))))) (q (q (q (q (q (w 0x1f84186849c8907 0x58c28744838906 0x1fa44be848f0fb6 0x18443048c31042a) (w 0x1fc421f855d0b76 0x2b8468d42158906 0x1fa2281c291061a 0x123e247850d09ee)) (q (w 0x1f6a296c0b9122d 0x1f8426f8165091e 0x10fc10a85bf0a06 0x174c6188d10842b) (w 0x85624187f1042a 0x22543a9858f185d 0x1142a585210c5a 0x16c023804300fe))) (q (q (w 0xa4403e805f00ba 0x120e24187f10aba 0x16fc233c29108cd 0x85610a87f70906) (w 0x8e2163c291058d 0x10dc0054215842a 0x8540cb892e8473 0x123e18082808907)) (q (w 0x140e10a81970522 0x154e1488abb0429 0x3ec3f68447094d 0x28fa07dc2c301ca) (w 0x154c32a80fb0c3a 0x14842c183bf0a06 0x2f043ef82ed0b7e 0x1f841488215032e)))) (q (q (q (w 0x1ff424187f1058e 0x16342c785990fe6 0x1f403f84670bfe 0x1c8439c874d0e06) (w 0x19e43a5888b0ea6 0x1f6148862d0eaa 0x5ac30885e70471 0x8540d2812500b2)) (q (w 0x9a415e85df0a42 0x2f043ef407f8aae 0x65c148807f01f7 0xb1c3f0407f842a) (w 0x19e43a5888b00fe 0x1fdc148862d0eaa 0xfa43fe407f80fa 0xb2c18089470b4e))) (q (q (w 0x274c199849d0fbe 0x1d5433c874b1116 0x3dc03e87f70c5a 0x1fc52888dd0b7e) (w 0x10c1488215032e 0x11c02d805d00be 0x56438242bd808a 0x23dc48e89470b1a)) (q (w 0x144c07b862d0e9a 0x1fc52888dd0b7e 0x10c1488215032e 0x11c02d805d00be) (w 0x2641574333808a 0xb2c17585a90b0e 0x18b43a688f70666 0x1f8407b807d0fee))))) (q (q (q (q (w 0x1f640d48071057a 0x1fc52888dd0b7e 0x10c1488215032e 0x11c02d805d00be) (w 0xbb45124099808a 0x3dc04c87fc81ef 0x1fdc3ec81a90b6e 0x294446e85bf00fa)) (q (w 0xa4410a819700fe 0x16c02e805f0086 0xaf43f08045008e 0x18b43a5888b091e) (w 0x3ec1488215032e 0x1d2c4458215032e 0x3ea03fc2910c5a 0x26610a81970522))) (q (q (w 0xd1430881650471 0x155c10a81a504d2 0x1fb207bc9950596 0x13841df849b01be) (w 0x174c32b88bd0082 0x262c07b85bf0bca 0x26446f872711ee 0x1d2c445807d0fee)) (q (w 0x19e416387e10e9a 0x1fc40d181a50eaa 0x1c8403f88950f6e 0x17c021862d0ea6) (w 0x114023805b00ba 0x10610a81970522 0x11f400581db03e1 0x1fa405c89610582)))) (q (q (q (w 0xa1430c861b0c3a 0xbb41a280a3090e 0x222c04c80410ffa 0xb1c3f082690e96) (w 0x68c0d287550cf2 0x22543db87f10aae 0x18b43a9872100fe 0x16c02e805f0086)) (q (w 0x65c1488045008e 0x123c03e87f7042a 0xa44316874b1116 0x1fe2020c215032e) (w 0x1fe203ec0410ae2 0x7f2033c04100ce 0x1f842cc82df051a 0x1fe41aa82d30fee))) (q (q (w 0xa8c18b407f8082 0x1f43fe806700fe 0x19e02087f90ab6 0x237c3ef877505a9) (w 0x311437186e103ce 0x1fe403d830d051a 0x1fa403e87fd0082 0xb4c3ed407d80ce)) (q (w 0x1043fc855b0912 0x19c3f4807d0fc2 0x1045a087f880cf 0x11c033846480fb) (w 0x174022805f0086 0x28043fb407f80b6 0x1ff402087f900fe 0xd943fe407d80fa)))))))) (q (q (q (q (q (q (w 0x18cc2b086270fee 0x11c0338a510c6e 0x174022805f0086 0x1fe02087f900b6) (w 0xb7c1f4826d0dc9 0x1f6c145807d0fc2 0x1043fc807f054a 0xe0c48d87e48133)) (q (w 0x12bc1fc88950b1a 0x2bc3f6822d0fbe 0x2643fe8627004e 0x1f8403f82a50fb6) (w 0x1043fc807b00fa 0x17c021804700ce 0x10602d805d008a 0x10400d867d0059))) (q (q (w 0x31c0b18a2c8037 0x14840ad854b0346 0x612016c55b05b2 0xe2c01685df0a8e) (w 0xa942ad803f070e 0x10e30d823a805b 0x1160d88005023d 0x11e4a188850401)) (q (w 0x39428e405b8ff6 0x12c401e820f0e5a 0x1b6402d80050072 0xe5c022876b11ee) (w 0x17a40e0800b0086 0x16e31385bf0bbe 0x2cd2021c043186d 0x215c419884d051a)))) (q (q (q (w 0x1bac3fd405d808e 0x189c02e80050072 0x1b4449385f480bf 0x704021805f0ec2) (w 0x65c0d183550c4e 0x156c016805b0a96 0x16ea016c52105b2 0x2c30d855b019a)) (q (w 0x271447a404385b2 0x1a4005804309ee 0xb642ad8393072a 0x11a021c61b0a42) (w 0x1dac47b803d083a 0x16e0e08257008a 0x19e01e86cf1781 0x20cc40882e31099))) (q (q (w 0x19e01c84b100ce 0x1d84368892714bd 0x65c033800500ba 0x70402d85bf0a96) (w 0x2d5c31e405b94b2 0x1b3c47b86c70e0a 0x297c52c82df124e 0x19c002825707de)) (q (w 0x10c02d85bb032e 0x14842ad802d14b2 0x28bc02f402d8c4e 0x16c022876b11ee) (w 0x65c313867b0382 0xb42a485bf0a9a 0x17a423c85210ab6 0x14842ad802d0a92))))) (q (q (q (q (w 0x1744426402d8c36 0x156c502802c8087 0x214c41a885480b7 0x17e26b80a080bb) (w 0x169c21d856316b5 0x2a74156406791ca 0x5cc0c88a430ade 0x15042a1853706ee)) (q (w 0x1c7438986dd05f2 0x16fc38280810c2e 0x15a43d187d30c1e 0xb2c42e83670a26) (w 0x17422385a707b2 0x20842fb88e500be 0x17e020883505da 0x17a034c43d11c9))) (q (q (w 0x6aa02fc06904d2 0x194432f84db09ba 0x20d42d3883f00be 0x177c2d3812280bf) (w 0x17240ab88ec80d3 0x41c21f860f068a 0x17c033865104ce 0x19444ec85a700d2)) (q (w 0x1a42d3805f00ce 0x19e038814e80bf 0xce018803302fd 0x32e2034c4950f61) (w 0x18cc019c7d30066 0xbe145802e80f7 0x18dc33285610f9d 0x1ef403d86270fae)))) (q (q (q (w 0x2474019802f13d2 0x342c39186d50e3a 0x2743e3402f8a26 0x124c3de4033805e) (w 0x1ec401787c70a02 0x12143e040338066 0xb7c575407b8066 0x1b143ad8989051a)) (q (w 0x1ef42ac89d10fae 0x1f601787c700f6 0x1ee416984890f61 0x156401987c100fa) (w 0xbc3e3807b0f7a 0xb4c49387b880fb 0x222c01884890f62 0x1ec3de855900fa))) (q (q (w 0xcc3e0802f0f8e 0x15741c680a48063 0x157421188808067 0xcc19e407b871a) (w 0xbc3e384910f7a 0x1f4c03480310fa6 0x98422c402f8062 0x15ca018c43f17fe)) (q (w 0x1c144ef82b103f2 0x194048808f0d7a 0x2ccc5a3840f147a 0x221c3c283131492) (w 0x1a6020802f0db2 0x1f60b080cb01b9 0xc60b68031160d 0x2faa03fc5630769)))))) (q (q (q (q (q (w 0x10443e408f89c2 0xbc02083c48123 0x286020867e8133 0x132051c0411125) (w 0x104336404d8082 0xbc0208064818f 0xbc020868480cb 0xbc020866e8197)) (q (w 0x1040178232819b 0xbc020868e81bf 0xbc020887881ef 0x41e017866281f7) (w 0x199a091c02f0cd5 0xbc001415b805e 0xbc0208a3c8007 0x5ce017866882c3))) (q (q (w 0x2a120bfc02f14a9 0xbc4bb4185805e 0xbc02086f6834b 0x76e01782268363) (w 0x2a820f3c04107cd 0x2c920f8c02f0082 0xbc39741fd805e 0x1043bd42018082)) (q (w 0xbc056420f805e 0xbc25440ad8082 0xbc020839c842b 0xbc020824e844f) (w 0xbc0208022845b 0x10401781388047 0x8ce02084d88273 0x29fa11cc0410d01)))) (q (q (q (w 0xbc167423b8082 0xbc0208108849f 0xbc020800c8213 0xbc0208378801b) (w 0x9b6020841684c3 0xf6a142c04105a1 0xd82157c02f0082 0x9ea15ec041005e)) (q (w 0xf0a13dc041005e 0x1e82163c041005e 0x100a167c02f0082 0x10408a42d18082) (w 0x104109402f805e 0x138c20588528083 0x3442641158e12 0x37c05042138f1e))) (q (q (w 0x41e08380a085ab 0x218a16cc60d10c5 0x2dc16c42e38522 0xc5e11285fa85b3) (w 0x1c9c2a0840909d9 0x195c3b6876b0c92 0xcce28d85c71342 0x2b2a19ec155013d)) (q (w 0x1bbc07d436181be 0x55c5f443798792 0xe6400a81a88707 0xb1a0d4c07300e2) (w 0x19421cbc1d303a2 0x81c00643998b62 0x3441442078f26 0xd5440380af1402))))) (q (q (q (q (w 0x215c3c9836510a6 0x2804103882886cb 0x201a103c35510ae 0x1d8436482df1772) (w 0x81c4298857110a 0x12ac05b87ac873b 0xe74152863500b6 0x213c2ad885705be)) (q (w 0x2814414820706ca 0x81e1b2884f0ab6 0xeac42843659682 0x12ac32c83f30eda) (w 0x17459188070b8e 0xd9410386270c56 0x27444278565106e 0x2744103405d840e))) (q (q (w 0x3ea02ec05d0ab6 0x51400542078b9a 0x5163078437087a 0x72a1b2c491106d) (w 0xeea0e5c1c90422 0x22b429d42118716 0x11c4499438b8c5a 0xeae14a882e873b)) (q (w 0x1d2c135888b0475 0xc149423b8e9a 0x2ac05881068007 0x9ae35b80fa820f) (w 0x66c11b815b0701 0x56e38e87351266 0x1be2093c127004d 0x282026c42f009a)))) (q (q (q (w 0xc0466a429383e2 0x138427a86610016 0x5b41ba81bb158e 0x1db438e81f3126a) (w 0x12cc59186910e0a 0x225c152835510d2 0x174223885f0a26 0x2104242884d004e)) (q (w 0x2da04ec897013a 0x95a1c0c5bf12ae 0xb604e802d05ee 0x20ca035c06b0585) (w 0x6bc3c043b5929e 0x10c4198cbd005a 0x72c4b983b8805b 0x159401f82a50392))) (q (q (w 0x115449a819706ea 0x1224408802d10be 0x2741da876d0c92 0x10c02e884d10d2) (w 0x13fa016c09d045e 0x16c41982f7059a 0xe4013802b045e 0x21340028955013a)) (q (w 0x28e40f9402d805a 0x144404740438a26 0xe34081807b0702 0x46c146804310be) (w 0x1594093805d088e 0x274016822f1066 0x5b 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,30830043577577799233454084),(2,16711901371),(3,1720571877149917263),(4,11807303351597632258093),(5,13825851550),(6,68723838976004),(7,27716763739),(8,981874339568910491),(9,13087506581),(11,139104597401787),(12,208915598630972),(13,342313157051777033),(15,27985420347),(17,11437544332283695603716),(18,16443195450),(19,16711991515),(20,11806208974138999431207),(21,16712024283),(22,138555177173116),(23,1891580571093049348),(24,8892299027961760645273),(25,127008023060633),(26,132504641650841),(27,72846340961481333786484887),(28,16711630906),(29,9335151508813493272732),(30,229264885522491),(32,614054530138126393590352691218),(34,1720511961216057454),(35,14020660522985009946737),(38,24483625881584896529629188),(39,1139541013624791229),(40,15704498285),(41,138553297944749),(44,13691617436),(45,136905641255143),(46,16711893082),(47,1139543212648046712),(50,222656339492894),(51,7084396503850697441439),(52,1032557456617149014059281301528),(53,58639912860837070832418975),(54,109961363890200),(55,13893107903),(59,1387141674337361955),(60,27984855075),(61,127008492937417),(62,7932969247588931018900),(63,1085481872896082116),(64,27716763730),(65,136352864600151),(66,8671010170415783207082),(67,195720653922377),(68,1490726664320434220),(72,31132717844411217835343876),(73,112163139494044),(74,15237379914348661735443),(75,106663500767381),(76,7017978670445036409790575547867140),(77,116011497177237),(78,138555176845436),(79,98416895131799),(80,1747438439814627332),(81,1769956437951479812),(82,1044962121572991129),(84,1297054836503805975),(86,4630814741),(89,873787398689071253),(90,986394983572717723),(91,136905305702511),(94,170428060655641),(95,563012083211132993),(98,10256777031044749778962),(99,1805985234970443780),(100,1044962121572991126),(101,220457316237342),(102,224855362748446),(103,563009331613106212),(104,117658684211351),(108,1044962122311262411),(109,990910129481719967),(111,213860246470686),(113,4464621033075925188664),(123,217708537167902),(125,215509513912350),(126,8781713157804248031390),(128,127558852731075),(130,981891931754954907),(131,2804202360970795982852),(132,351306061917151256),(135,14094681628727520403500),(137,11806208975238511067165),(138,9298240003518651613279),(139,1914091971288031279),(140,8892393622247847575710),(141,138551351017535),(143,210019607330926),(144,112162871017627),(145,1787965338231652356),(146,8892402629447102455981),(147,136903896260809),(150,1135028616763637949),(154,170428060672031),(155,199019188805706),(156,563003834994532356),(157,1270064574820999191),(162,72846562344916121004933294),(163,136905305038960),(166,119857237680279),(167,7084396503850697474218),(169,131954818023449),(172,1711563579860025427),(173,69122147965480291470085756978467061764),(174,1297054836638056472),(175,1297071879269629980),(176,6287821825815522278888666686488594),(179,7121289990348714778777),(183,999913479371735192),(185,216060678782980),(187,968380583385440407),(189,72846340853382847095242905),(190,1058473471284887727),(191,213860581916676),(192,13020651699),(194,216059605172228),(195,136905305538672),(196,74055598840513036239192235),(201,4612172457769041330196),(202,72846340961476386118705305),(205,196819964190755),(207,1324114368627269666),(208,1121514518876848280),(210,1765463286167887918),(211,72241435226221363374456989),(212,1035937878814023839),(213,918840439473406105),(214,117660629778495),(216,37935634415634),(218,68725651283988),(219,1053968770064572488),(220,139103053521067),(221,1080982121492258975),(223,139104395796673),(224,1135044011402723440),(225,74960780378524389272223896),(227,8855428059462215671965),(237,1765621064811290657),(238,1071983718397690031),(239,8191322758109472342174),(243,3800403120836810358788),(244,1135043461243666541),(247,71939794188730202393526444),(248,213862461562910),(251,1342130966160039973),(253,1062978718233223331),(254,213861655527428),(255,13355929156956256428111),(256,115456548321307236879417374),(257,24361320530),(259,1765473183785664542),(261,139104932937947),(263,1039907414809616772885230485508),(264,8892375605649040023688),(265,1135024759613431828),(266,1860200507692564484),(267,112162870960277),(270,1387177409069219865),(274,210014304608303),(275,562985691508842500),(278,279798025736176287515788148740),(279,16711753921),(280,170431751847983),(281,93695551441268998171795460),(282,1085498367919390769),(283,13578415989046484197455),(284,22971951976621062603636740),(285,933437922818731081443022667780),(286,905329638712221846),(289,74962256307206961366515768),(290,62129588224062),(292,74962293052079626865918116),(295,4382532011717853905142556598740806126390181892),(296,1369129474381430828),(297,1369155862660497452),(298,1369155863667154988),(299,138552827641980),(300,8560329705973794463902),(304,255037713608641146354984435716),(306,1085497266528657581),(309,164382223220766),(310,1747458785141817348),(311,563009331210444842),(315,7121298999747529777312),(317,118790096345330748506652676),(322,14499483151245609754628),(323,11437526296993122795542),(324,170428262039574),(329,33551639439835496391606276),(336,119861129715802),(337,1103509467558502601),(339,13209003790334295916614),(343,235231277369251942769885536290),(345,169333180276765),(346,210014305050689),(347,70126184003807081819349145),(348,1085497267535339696),(349,131957100691567),(350,69293758047160185673788709002958569476),(351,1135026960448938074),(355,264946674236686412472698241028),(359,14093717843563721900062),(360,117278939093348055045603332),(361,136904768495769),(362,23576857594774246886965252),(364,131957099790447),(365,846779545894019226),(368,8191322758109472342169),(369,136355146186809),(372,846779546229661850),(373,112163139592379),(379,136905573867673),(380,1612345298024783945),(381,1663173),(382,210014304739375),(383,13134982605967375294528),(386,1414166021081915418),(388,11806425149669892284448),(394,210014304690223),(395,14094969859106759606319),(400,11364329388468012777532),(401,136352864600133),(402,1135039062929375304),(409,508966138702258255),(412,860288694569083016),(414,122607560229015),(422,1486237360290619461),(423,7896066752242324283528),(425,196820165517359),(426,16712081561),(428,210012559908895),(432,2988723862498156331038),(434,119860190191706),(437,1720503715952590942),(438,963883583579685063),(439,136352327729215),(440,13691822274),(441,208915598811213),(444,32039412254177979615526942),(446,1612349146651091011),(447,1612345298024849487),(449,122608902725799),(452,138552223989949),(453,544994933103591460),(455,8892199941622730186912),(456,208915598630977),(459,264946674236744958718098243588),(460,1139543211641512124),(461,210027525644319),(462,1612349146651156567),(464,27985068067),(466,25502392365),(468,126457259958374),(469,1080969471806275641),(471,64986551926767155810590856),(472,132504104714393),(473,8892375593003649589406),(475,66527030894648),(483,27985272923),(485,210014304919631),(487,16040714400),(494,12765570287405265166362),(498,210012828344351),(502,139104597401788),(505,139104932945945),(506,1080985970185666720),(510,1135039063399309484),(511,1139540462862434491),(512,16980582601),(522,13423018071),(524,131405465510039),(525,1058450378654703779),(527,132506990485697),(528,73753146006656748663357627),(530,1135012665455501376),(535,1513254010252525640),(538,53881573179417),(544,1080978823360118984),(555,128656283467882),(556,14967038126),(557,132506990485680),(561,12544276913064916590612),(582,1058449279075770522),(594,1558297154291458074),(598,1891545932383084570),(599,139104932946107),(600,12886425663),(601,1135039062928752751),(602,27716632611),(623,1085478024068251801),(630,13355951675504417628234),(636,1080992568060010586),(637,8707921675710759395486),(640,136904701567177),(655,28253708355),(661,1414166021283471386),(662,1040453574143320087),(674,230905831186492),(679,9335124487216131694765),(691,13356357002219727183975),(696,16980582631),(702,229256563925051),(703,9039990092833245061295),(712,37782916783066031587999818),(719,563009333626634331),(720,208915598811181),(730,138554573168874),(731,9039976582034362949807),(740,132507192090782),(741,9334971341736640970912),(745,132507192058014),(753,1720489419818082366),(755,7527140879617729233055),(758,1085498367852478669),(759,23891632173),(761,8781713157805590585549),(779,28991832146),(791,136903627792584),(801,14698569890),(804,3449191),(815,16644636824),(824,563012083211010128),(825,51681409040422),(826,23958765630),(827,3080313),(828,3547457),(836,28454961234),(837,9335110951675620638893),(838,927847638929727662),(840,28253634642),(841,28723396690),(842,131407411994782),(843,3514715),(844,3186967),(846,3252503),(849,3186971),(850,3219739),(855,7121289991998116544671),(856,3252519),(861,3285291),(864,3285297),(867,3416373),(868,3449141),(869,3547445),(872,3449143),(874,3547447),(875,3383611),(876,3416379),(878,3547451),(883,29231214808626033813761762493379106538569716686866),(884,67405510478729426813247624),(885,208915598811195),(894,3449173),(895,3383639),(896,11364059124100718067748),(897,3416411),(898,27985199186),(901,544994935116857380),(903,25636249679),(906,8818399453978650075290),(907,3449189),(908,495455339551440964),(909,28253503523),(911,4058747620859629420617),(912,3481959),(914,3383659),(915,3416427),(917,3481963),(924,3481969),(926,59380205240388),(927,8486502191234794717334),(929,1896151796927103074),(930,9039990093386020774063),(932,1071985919098699949),(935,563016481458847800),(936,563009331411771418),(939,76171182144862937689981130),(942,16712106225),(947,122609372487854),(948,563009331076202516),(953,14430134434),(954,210012828524606),(955,981868287690989591),(960,53882378666049),(962,25636356155),(964,8781708643209840279710),(965,8671010170416655884454),(966,16980582553),(968,623979815249778179757571276954),(972,195720318378052),(974,210019607330910),(980,3615931169354604281894),(983,4612194985665668710460),(985,1040455773166575779),(989,1720477322438230040),(991,161634853437479),(994,1720433888440598587),(996,8892402629444485013660),(998,109964048203801),(1000,981890284366020671),(1006,115463853794978558131003448),(1009,1071985917487964323),(1011,508965588677836870),(1013,68727597834305),(1015,563016480049299512),(1018,563016481123303480),(1025,119856968654872),(1050,16980582641),(1052,139103053553853),(1080,441397847486038036),(1083,1387175210046152740),(1088,1040453574143393993),(1089,208915598770241),(1090,208915598811201),(1091,25636487227),(1092,139104127639708),(1093,3383607),(1094,170428664889382),(1102,60477502087194),(1103,8560194579841018003609),(1105,3481957),(1106,59380205314116),(1108,109964048924736),(1109,66524480471060),(1111,131951596871792),(1112,139104597156043),(1114,9335043397681277264042),(1115,563000534983180308),(1116,131404995747998),(1120,1630365194897940522),(1121,563010433809367132),(1122,59380205314121),(1123,195720653889581),(1124,195719647010852),(1128,60477300736038),(1129,20669988869),(1130,1391646373744959530),(1131,1080978823360110792),(1134,544996034964029478),(1135,3383679),(1136,3137913),(1137,544997684231520312),(1138,139101912703165),(1143,1873615656579481656),(1145,25637412926),(1146,118211594150038),(1147,3416445),(1149,122060555935897),(1151,15906439365),(1153,25636233278),(1154,134705074331798),(1157,27649843256),(1159,25703686200),(1160,66527835988030),(1161,3449209),(1163,1040453574143320214),(1164,136905574195401),(1165,59380809293897),(1166,3416421),(1168,66527836225592),(1169,208915598811196),(1171,20804280358),(1173,113262516822174),(1175,196820165517350),(1178,196820165517382),(1180,139104396091548),(1181,9335137996364337193136),(1185,208915598811228),(1186,23892639749),(1189,170432422985750),(1193,563010433809350718),(1196,25636487233),(1198,544997684500004920),(1201,118211393167510),(1204,1085473625686343833),(1206,110513871855766),(1210,563009333357953084),(1213,14832672962),(1215,139103120662685),(1217,9298154426878924521628),(1218,563012082405703748),(1220,208915598639169),(1222,175926223003680),(1227,1396151622572638230),(1228,15906611389),(1229,1603340847549096009),(1230,1044957722989633672),(1233,170430141308953),(1237,210014305083486),(1238,25233924161),(1243,210014103412795),(1244,127008492937411),(1245,1071984270166999203),(1246,1873615656579506238),(1248,8707921659766834151599),(1251,1657393389933281360),(1252,196828621234246),(1255,15705358435),(1256,16980582632),(1257,1396151622572638246),(1258,13577366650333441122384),(1259,112712828297402),(1260,16980353196),(1262,25636298783),(1263,172627352576026),(1264,4612194985665668546608),(1266,8892402629447102603466),(1267,132507124703425),(1270,25637412974),(1272,170428664889366),(1276,8191322758108666937497),(1277,1269909),(1280,16712081601),(1286,1085489570752602272),(1287,1004406083547447455),(1288,231451224637476),(1291,905324690909896852),(1292,8560329699926614810820),(1293,20669825049),(1295,13577312605488510902349),(1297,1085495068512084144),(1299,120960239280281),(1304,3137657),(1305,126458199302230),(1306,1878127502812692562),(1307,27985240146),(1308,25703497810),(1311,139104597401793),(1316,170428262187030),(1317,25502392349),(1318,999917328870367384),(1323,210014305050683),(1324,12886147129),(1325,9335137999663073337517),(1326,210014305083451),(1327,117660630319168),(1328,1116998269093740605),(1331,169329153212445),(1332,169328750559261),(1334,169330361204792),(1335,128657222557782),(1336,1080992566315180096),(1337,1080990367291924544),(1338,195720318099492),(1339,4464391322003917176874),(1341,1414234197245542459),(1344,136355146301539),(1348,1396221450083827734),(1350,195720318345284),(1353,1117021365884354671),(1355,14499546182396724600850),(1356,562999987039379518),(1357,4464621033075992297528),(1359,777498284465407556024860639291),(1364,1396163717200543769),(1365,1053954476615459010),(1366,69521425950599287018160322),(1368,210013029670971),(1369,28253675602),(1370,1053947873505157184),(1371,911215751445781187545908232236),(1375,138551887888505),(1376,109964048670784),(1377,229255355883602),(1378,210014305083454),(1379,134705074331846),(1382,27716837458),(1383,131954818097264),(1386,106115489988761),(1389,117661368910023),(1390,60479716868158),(1393,169329153245209),(1394,122060556214425),(1399,132506051117261),(1400,132505916776608),(1402,1062978720179380399),(1404,170428060786710),(1405,1630365194897940554),(1408,10403119255),(1411,132505916743840),(1413,3615931169354604281878),(1416,25569280082),(1420,210012828524609),(1421,170430141308959),(1422,131404525985950),(1423,122060556337185),(1425,16712106137),(1428,869298094524989593),(1431,170428664840230),(1433,210027525111855),(1435,238048629973024),(1436,9334921800491271078058),(1438,1787985130246430754),(1439,16712106177),(1440,16980582593),(1441,1071985919434211494),(1442,229256563843149),(1443,210027525111839),(1445,136905372541121),(1448,117661166936150),(1449,210014103625815),(1452,23891640325),(1455,132506051117257),(1457,139104597450939),(1463,1085498367919587521),(1465,7896035213850658939016),(1466,210014304976943),(1469,208915598770267),(1476,1657386792527847503),(1479,25636511791),(1484,1387177409069383700),(1486,8121073729),(1487,1139544862318485724),(1488,126457461932231),(1489,1044936280432279688),(1492,1369155863465828398),(1493,1085496718316462281),(1496,10940022933),(1498,8781713157805590405283),(1500,20670021657),(1503,169329153245220),(1511,1103503968926556361),(1514,563009333626634322),(1525,495449841389420606),(1526,495449841389420603),(1529,27918188603),(1535,122059750908057),(1539,1121527164602957990),(1540,119860459299015),(1541,1135043461647220856),(1542,71335294344902343740719266),(1543,9335124487216131555484),(1544,131954281152575),(1545,12684927138),(1547,544996032413917240),(1550,139101912670395),(1552,139104060408019),(1553,1058459173606678686),(1554,1053959968133062742),(1557,106113140965524),(1558,8892393622248250540207),(1565,25703686209),(1566,1085497266528575663),(1567,1139540462862434497),(1570,11806479192865823457312),(1575,563009331210444826),(1579,138552223965370),(1580,1720507014487474270),(1587,13135162773048992120900),(1590,1414199006632304682),(1592,1135035764393869423),(1596,14362935417),(1599,1612349146919657510),(1600,16644571193),(1602,963880284305956928),(1607,9039976582587138564269),(1609,16644751512),(1611,128656283213930),(1612,138552827412601),(1616,131955757621360),(1619,4612127416275008184346),(1622,1085489569477435545),(1623,94909827262544455701856282),(1625,128657222738026),(1627,13893099706),(1631,105563922063512),(1634,14094393462681389219899),(1635,9003029039697641357499),(1637,1085488469965807769),(1638,1720507014487425118),(1643,1135039062929309760),(1649,106663500800151),(1650,1062978719843958959),(1651,117660630065216),(1654,105565599539261),(1656,1139540462862344379),(1658,72544257098552912828285130),(1660,126458199482470),(1662,76171477274750967471865924),(1666,6491123774564741352063424522453021),(1670,138548666663033),(1675,128655746220095),(1678,8191322758108130017435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2195390 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c2021c4f5179d 0x2c1d98beb0afe 0x258c23e88f509c2 0x1b3c41189f10172) (w 0x10d412b8705059a 0x217c28988330236 0x10fc013805d088e 0x186c2af83551022)) (q (w 0x2804016809d1232 0x140412b408f805a 0x274016808f06aa 0x20424f8136805b) (w 0x1004016408f8e4a 0x2d043c688a8813b 0x1daa081c02d013a 0xc3432c8457078e))) (q (q (w 0x12bc00280b700ba 0xb404e878d106a 0x1b1c47741af8206 0xa2c3c681a1060e) (w 0x28da0e4c6270c66 0x9c40488ef1006 0xc1c0e48ae30ab6 0x1e340d089d1059a)) (q (w 0x68631386330516 0x1e341f984151009 0x1a420d0c0390342 0x7264db876d088e) (w 0x82c02e8571139e 0xe441a81a1016e 0x40c0d7802d013a 0x27610a86f4805b)))) (q (q (q (w 0x3ba081c6a501f5 0x26220d0c08d0216 0x7423641af9622 0xbdc19040218042) (w 0x7ce18689bc8397 0x1b240e5c1cb0c36 0x262416f876111ee 0x1314117850119ae)) (q (w 0x82e31c800500ba 0x13144c488f703e5 0x1ab40af80d6842b 0x6c4051801b0176) (w 0x11b438080bd06d2 0x1bec36286a10d9e 0x20438282e505ce 0x200428980af086a))) (q (q (w 0xe7c10a882b0f0e 0x186c1aa84c5088e 0x157c31b828b1232 0x82c117801b8a02) (w 0x267206bc00500ba 0x1cc0b78a23037a 0x4b45834073887e 0x13f4507814b0712)) (q (w 0x1cc48c861d000a 0x1ce1aa855f0c6e 0x32fc09481490f21 0x1414286816f00a6) (w 0x246430e8b4b00e6 0x14e0028355087e 0xb7c58c8bb91009 0x112039c05d14be))))) (q (q (q (q (w 0x3162022c05b016e 0x1cc17b8045022a 0x1d843ad86c911be 0x17426281871286) (w 0x18e406b8053000a 0x89c4174053845e 0x1ce3cf8147101a 0x35e11384890f1d)) (q (w 0x2bc2cc8a590ed1 0x424622412980e6 0x296418a87511206 0x4a44008599060e) (w 0x1cc01e876b0dc6 0x9c08a8cc480e7 0x1dac03982f7008a 0x8bc6768039007a))) (q (q (w 0x1eea039c63900a6 0x1ec01984e11772 0x4240e58cd68213 0x237c3b086c911ee) (w 0x18e467680190eb6 0x14c039812700ba 0x6c02e4019845e 0x6e00c822f024e)) (q (w 0x1ce013805b0055 0x297c54c80d71009 0xc4c00d807300ba 0x641aa8919045e) (w 0x209a00cc0530072 0x131405781b50912 0x20041868a988037 0xbfa00dc01b100a)))) (q (q (q (w 0x1444a98d1703e6 0x23dc05b80190c5e 0x7044a187610e2e 0xac02e40538c72) (w 0x1d7402984c50057 0x14c00d802a80a7 0x65c603402b9646 0x7cc45440538b7e)) (q (w 0x11c00d88f70c5e 0x6e00c863900ba 0x1dac1408053110d 0xe4258803d0d9e) (w 0x6c01380050a42 0x2c8c31c81c114b2 0x1659f875d0056 0x200434887610721))) (q (q (w 0x20340508a0103fa 0x111c2cc85a50b46 0x2c400e807300ba 0x6e00280ab015e) (w 0x144c405805b1011 0x2dec3b086910a2a 0x17422380af0036 0x203200dc00500e6)) (q (w 0x2dec40085991402 0x11b437e87610722 0x1314223801900da 0x6c002807300ba) (w 0x54c50087cc804f 0x1cc02e80190722 0x2092015c0050b32 0x20f42988a01043a)))))) (q (q (q (q (q (w 0x1bf4364849308da 0x642cc802b0ec2 0x1cc02e84c5088e 0xa640c9402b800a) (w 0x131400c8a01104a 0x14039805d0926 0x230c28a808e807b 0xc9402d80b71076)) (q (w 0x1d6c249803d107a 0x6c013802b16f6 0x17426280190c72 0x20b200dc00500e6) (w 0x2092013c08703e6 0x114013883b017e 0x16c2ad80b705a6 0x1c5c47b861b0032))) (q (q (w 0x2dec3ad88df0ec2 0x6c1aa81470b32 0x9e002807300ba 0x10b40f9810f0bfd) (w 0x64413d81070d7e 0x2c4055871b0a2e 0x11b43488a751466 0x9c1928367090a)) (q (w 0x1bf439c88df0042 0x1d8c3ad88f70e2e 0x13142cc8b7b0ec2 0xd5402e8147088e) (w 0x186c00c863900e6 0x1512002c01b000a 0x4c0bb40198d22 0x8606c836c8037)))) (q (q (q (w 0x2b52013c1230de1 0x296c4ec402b84d2 0x11621f8b07007b 0x5b40228491036d) (w 0xaec2df88351526 0x11e14f8166808b 0x14e1e084c30945 0xb3a02dc0650d85)) (q (w 0xa5c5548313017a 0x1d32036c8071032 0x4d419740738afa 0x19e43a5888b0616) (w 0x111c561408f8eaa 0x16002802c816f 0x201a016c1eb0015 0x118401140bf892a))) (q (q (w 0xbc36486d11732 0x94c360869e8047 0x237c55840d7818a 0x2a5a06cc8190e96) (w 0x14ac08881db011a 0x1f44275832d065e 0x1d2c46f86d90652 0x1b1c13a87550cf2)) (q (w 0xa6c40c82cd0e9a 0x36606c805d10aa 0x42602e848710a9 0xa6c3168b370ea9) (w 0x215208ac05d10aa 0x35a091c05d135a 0xcb4014808b01aa 0x9d44e989970012))))) (q (q (q (q (w 0x23c363888b0cf2 0x1d343a5875501b2 0xa6c08a83030246 0xb34154805d10aa) (w 0x10a42e280e28053 0x3c435480c70196 0x4cc04682210dce 0x1e4c155852b02ea)) (q (w 0xcb400488770db2 0x1b1c13a81110052 0x1d5433c832f0e9a 0x17442a829b0246) (w 0x4244214009859a 0xaa43e880088053 0x2cf407b40098652 0x17414888548117))) (q (q (w 0x31e138863c811f 0x1c15e40cb8a6a 0x125c41b40d58a26 0x2154599806c81af) (w 0x1b644588df00ba 0x36602e862d10a9 0x98c4ec88f30a15 0x2154316874b11be)) (q (w 0xf8416a40f180ba 0x16841cd82b31666 0x17ec2ff84070e9e 0x1b1c39c88df1116) (w 0x1d343a9874b11ee 0x3c442b85990c5a 0x21543c9826910a6 0xcec125830100ba)))) (q (q (q (w 0x161410489d881e3 0x215c42786510a42 0x16342cc85c709f2 0x1d4c39c85ff0bfa) (w 0x17442a88530c5a 0xcd413481098496 0xd92078c0f1084e 0x44602e88550866)) (q (w 0x65c2a583ad0aa1 0x18b43a5888b0502 0x17442a88510a42 0x4542e180e2822b) (w 0x38e02e8855084e 0x213a08ac31d0d19 0x17dc471844101c6 0xd92071c05d10aa))) (q (q (w 0x48e02e8855087e 0x49e26d83f70ca1 0x49c071812310a5 0x42c081813a81c7) (w 0x2d1c18a89031296 0x1b6446f888b13be 0x22ac316874d0e96 0xb2c472843d10a6)) (q (w 0x44408a881901c6 0x38e180805d10aa 0x239419b84db0a1d 0x21444878ac48207) (w 0x15426d86511112 0x2222085c05d10aa 0x446328850b02d6 0x1d2440c8c090fb9))))))) (q (q (q (q (q (q (w 0x148408889d90a9e 0x2b1432d885109c2 0x213c08588df1116 0x48e02e885511c6) (w 0x40c02e88551216 0x143a081c0e30602 0x183c01e893902d6 0x3c4071810310a6)) (q (w 0x5b43bb82ce807b 0x142c5a3894b0462 0x222c32c865b09c2 0x18b4260874b11be) (w 0xc04307858d0fea 0x215401e885701e2 0x178c3bb40e380ba 0x173c5a3894b059e))) (q (q (w 0x1d2c46f888b0cb2 0x36402e88550602 0x1d5a071c0e310a6 0x13e420884310a42) (w 0x237c40c8659022a 0x213c06c874b00e6 0x215c18085f711c6 0x38c02e8855007a)) (q (w 0x2ccc24582ce81e3 0x7c367876b0736 0x10fc08a88371032 0x38c0788853086e) (w 0x17442a803d10ae 0xbcc0d5403d8602 0x38e26e89d909b6 0x24a01ec08f0079)))) (q (q (q (w 0x23942e5834102d6 0x18b44708a5c8127 0xbb440c81ef10a2 0x97413183f707d6) (w 0xa7c1a380930686 0x2154148803d02da 0x17442a80bf00ba 0x36604780d881e3)) (q (w 0xd12081c0f1057d 0x109c2fb803d0212 0x23dc31e82cb011e 0x42607888570e9a) (w 0x10441ea81050589 0x41602c874903ca 0x41421883f709f5 0xb2c084816b02ca))) (q (q (w 0xf429085990c7a 0x1cc40c874d11ee 0x40c42780f110ae 0x214427c89d480e7) (w 0x17dc3a9873900e6 0x1ce0788857084e 0x362078c3f70be5 0x69454d407380e6)) (q (w 0x196450f83170146 0x215404787930cae 0xe6c06f410380ba 0x17442a87930142) (w 0x1943618ab6820b 0x173c08283e10736 0xca431d81030b9a 0x166447b805d10aa))))) (q (q (q (q (w 0x1d2c39c88df1116 0x40e06c874d0ea6 0x40a082c2e71245 0x1d3447b81050b42) (w 0x1164150410381b2 0x16dc2a789d90222 0x1864039803d05da 0x21540818857147e)) (q (w 0x1b43a5410580ba 0x2154145829f0c5a 0xc4c53b406d80ba 0x19440e782cb0522) (w 0x15426d85ad181e 0x41440c806d0126 0x17442a8a3f0c32 0x4160818857007a))) (q (q (w 0x257445580ad0e15 0x17442a85150b1e 0xc4c08540ad90a2 0xf404980ad0596) (w 0x2064082810310ae 0x38c513406d80da 0x17442a829d100e 0x24e081885700e6)) (q (w 0x8ac157406d80da 0x1c9c0918afb1182 0x63c0c8874d0e96 0x1c2c4ae862d1242) (w 0x14542c784f90126 0x214403682a905da 0x1cc0818857020a 0x1b602e88550bee)))) (q (q (q (w 0xec44f380d7100d 0x214c01e805d10aa 0x2ec048403d80da 0x30fa036ca49017a) (w 0x124442a4073941a 0x107c41b409380ba 0x1fd442a40938126 0x23c049858d00ba)) (q (w 0x239426e81a6815b 0x180430185b11272 0x17449088548177 0x138401e808f0b7e) (w 0x215c05684c10a0a 0xf404986010176 0x142407180be8127 0x2fa056c05d10aa))) (q (q (w 0x17442a80ad02da 0x2b40818856815b 0xd32049c09310a6 0x17ec11b81170112) (w 0x1c9c2c7895d0aee 0x231c3a987210e72 0x226316874d123a 0x24c270808f1241)) (q (w 0x17442a803d0b7e 0x1db448980d8807b 0x20a418684e10cb6 0x14b44f8408f807a) (w 0xbc01186d1109e 0x12444218837061a 0xa540478793090e 0xf4414805d10aa)))))) (q (q (q (q (q (w 0x77c0a682e88047 0x58c323804308fa 0x1414421880702d2 0x215424384950a1a) (w 0x187430d808f00ba 0x2440c843f16c6 0x215c1b2803d1052 0x17442a88530046)) (q (w 0x17dc27c8b9c8047 0x215401e88290046 0x5c42b402380ba 0x20644898793005e) (w 0xa6c31680230012 0x17442a803d1052 0x2e4014808f120a 0x18b43a5888b0506))) (q (q (w 0xf4414829b061a 0x221a004c05d10aa 0x2e44cb401783e2 0x1a400081608047) (w 0x14a45da40019206 0xe601c88208053 0xf607586910959 0xb1a02ec213104d)) (q (w 0x9ac0eb408f8452 0x15e41cb85768127 0x11ec19e847e815b 0x2fe06687308177) (w 0x33f2035c18100d5 0x20c42540cd800a 0x8ec51a4083800a 0xada06bc74d0a7a)))) (q (q (q (w 0x842a440d98ac6 0x38e002885c8043 0x212a081c005101d 0x1441f4105800a) (w 0x42e002886a8213 0x219a08bc0050c51 0x144314123800a 0x4a60028830824f)) (q (w 0x70a096c0050f45 0x146494133800a 0x51e0028242826b 0x302a0a4c005195d) (w 0x14640414b800a 0x54e0028a60829b 0x1d0a0afc00506dd 0x140f44165800a))) (q (q (w 0x5ae002832282cf 0x197a0b7c0050491 0x145404175800a 0x1060028040830f) (w 0x2a4a0c9c00505c5 0x12fc0044005800a 0x6ae25d8008834f 0x49a0d8c3bf026d)) (q (w 0x326408541b5992e 0x6f66738128836f 0x1eca0e0c8af0245 0xeac09141c38a4a) (w 0x21629080848397 0x1e2a0bec52102f9 0x155410841d78a42 0x6562ae819483b7))))) (q (q (q (q (w 0x41a033c6af00cd 0x111c029401d803a 0x15602a81c680a7 0x2cca083cb5904f5) (w 0x114c00441c78522 0x7a6321800883bf 0x220f8c3cd0011 0xf4400441fd87a6)) (q (w 0x84626880088417 0x22109c4d30011 0x13bc004421589aa 0x8862788008843b) (w 0x22113c4f30011 0x3fc004422989ae 0x3e607c800881ff 0x2205ac0b50011))) (q (q (w 0x12dc004422f8972 0x2625e80088463 0x4211bc49907a9 0x43c12a40118932) (w 0x17ec1f185fc821f 0x11428d8bea8477 0x372022c12701c6 0x90e14f83490256)) (q (w 0x161200cc4470031 0x48a124c2370a4e 0x20ba125c1270b1e 0x3ac07d4255956a) (w 0x95e15582b1050a 0x9d213dc525198d 0x8a4472428d829a 0x1982114c64d0c96)))) (q (q (q (w 0x15ac04680ef027a 0x1c1c3b684a3094a 0x194a046c4470d22 0x8ac04940ef983a) (w 0x4f60f482308127 0x8ba115ca7b045d 0x139406f429781ca 0x15b40e980a10cc2)) (q (w 0xab415580eb01d2 0x1b6c5df82050b2a 0x204348876b0d8a 0x49c09681870e0a) (w 0xe409482cd0606 0x4ec0a440e9888e 0x112435186db1616 0x2c400e80a10a3e))) (q (q (w 0xe41668303025a 0x52410e8296840b 0x1b1422286d7020a 0x2efa14bc27510e2) (w 0x8140c781d511aa 0x61c2ca8597052e 0x3a4109864b0c36 0x53418181270b1a)) (q (w 0x59c01c8129059a 0x1db42b6888681d3 0x5c05041d58d22 0xac4155810d01d6) (w 0x165c2ca812d03aa 0x1a443b686170dba 0x8ba00bc313088e 0x15b40728beb09c2)))))))) (q (q (q (q (q (q (q (w 0x185c36e82ab13be 0x87468e822e83ab 0xbd40ea8445020a 0x84c30d86510596) (w 0x61c18980170452 0x3a401c81270b1a 0x3a61ab8aaa802f 0x59a0eac28f0205)) (q (w 0x138c0824017802e 0xae42df8beb08f6 0x2c0a283011172 0x5161c783450bce) (w 0x40c05784631435 0x1bec362814502da 0x136c30d82670102 0x61c12584c113b2))) (q (q (w 0x163417686510c9a 0x5c028810b088e 0xcac1118252828b 0x82412d814e840b) (w 0x23427380c4829f 0x11b406984850156 0x5bc084816b0266 0x1a8c49381970df6)) (q (w 0x165c53380a10d32 0x1b3c04086c50b2a 0x4a40a684470e0a 0x2324084408d825a) (w 0x53c046845b031a 0x163432884c113b2 0x1c4c5b1861d0552 0x1c1436789f10102)))) (q (q (q (w 0x2360af8129088e 0x4ce5dc80a90409 0x1ab435f808d0596 0x249c4f88a670146) (w 0x20436786e30d8a 0x5342ca85970e0a 0x4b42fb818702be 0x1440858447024e)) (q (w 0x92c0a28129002e 0x87458f832a811b 0x11140cc810504a6 0x222c04086e30502) (w 0x63c5df86c50d8e 0xa040998282828b 0x20437286cf0d8a 0x5140bf86910e0a))) (q (q (w 0x28405186ad0d7e 0x87423e4133825a 0xa0c22280b9020a 0x299c362888b0102) (w 0xb2c60e843d0266 0x165c5b186510c36 0x92c109858f0b2a 0x57c0a68167030e)) (q (w 0x23400b858d0252 0x84c6784133824e 0x23400b858d02ce 0x87428440178266) (w 0x162046c445020a 0xd72099c211042a 0x5429183930ee6 0x5162428104802b))))) (q (q (q (q (w 0x53e21f85630c11 0x4f20b3c0b5045d 0x2764287413d8426 0x6e5d8801a82df) (w 0x38607086e90a11 0x142412188e51305 0x9a45ff843d08fa 0x1c403a825882ff)) (q (w 0x1d61d389c680e3 0x32dc61e876700e5 0xbb449c8839087a 0x8c2039c8e505ea) (w 0x160a0ccc20b0442 0xbac01c42058416 0x8261808313067e 0x2b52108c2f5008d))) (q (q (w 0x110210ac2630436 0x92e285822387ee 0x5bc02a83f700b1 0x5b410a805593b2) (w 0x2cc0fe800884a7 0x3e4246812f03d2 0x16e41fb816e8167 0x9dc1fe412f842a)) (q (w 0xce40aa85091332 0xfc0b6896d16e6 0x23dc06542598066 0x63c15740cb923a) (w 0x17bc2bc8137044a 0x17ec4d588870a6a 0x1cd43b587130e56 0x1c1404086890e7a)))) (q (q (q (w 0x63c013834c844b 0x1c9c5468535026e 0x38c199815b123a 0x112c22481050066) (w 0x9e1cf812d088a 0x4be0b6812f0b69 0x25fc12e845901c1 0x222402780470c8a)) (q (w 0x52a023c16d147e 0xa2c097804704b2 0x13e01f8291029a 0x38602782910105) (w 0x1d5c4ee83d906f1 0x173428b83bf11be 0x16443ad85bf0b9e 0x48c31d88c317aa))) (q (q (w 0x138c22685690216 0xb940c880ce82b7 0x37c23a80a10746 0x27741e58b7504fe) (w 0x113446f86ff0eea 0xe9c2ff40a189c6 0x14ec03a85cf0472 0x1ccc1d2863d04e2)) (q (w 0x132c05087130eb6 0x48c096815b0992 0x30402040758216 0x16bc02a40418186) (w 0x1c6c13581d880ab 0x1d845c78903027e 0x313c137876b12ea 0xe400f82d70dd6)))))) (q (q (q (q (q (w 0x86c19f8209022a 0x16340fa805704c6 0x2c61180848143 0x8c42088222810b) (w 0x261410e84c10a0e 0xa44091816b088e 0x5b430a8443009e 0x42c39e80e1029a)) (q (w 0xa442c6814d04a6 0x108401c40c3809e 0x542f587850f12 0x141c1f8800b09c2) (w 0x2841fe85bd01b6 0x5b42b481230446 0x5647f82530216 0x75c23d81a30ee5))) (q (q (w 0x872067c4f5072a 0x1dac28388f716f6 0x88c050801507fa 0x94c0858117019e) (w 0x16340a6828b02da 0x38402782910246 0x31c29d40158ad2 0x1db43b5871711ee)) (q (w 0x144c00a80e28143 0x5ac14880c30c2a 0x534097804f0522 0x13e14881d4802b) (w 0x158c5d182190399 0x84449c40c3807e 0x30c0b540c784d2 0x13c00a814d04d2)))) (q (q (q (w 0x144c39e40c38516 0x1c410e80e3088e 0x714609818301a2 0x181c12183271256) (w 0x1641758157086e 0x163457885090a1e 0x266410a83b102da 0x5414582691652)) (q (w 0xa44061814d009e 0x1c61098650802b 0x141a061c0f102dd 0xb82068c8df13da) (w 0x5cc34840db88b2 0x3ec16780ed0942 0x7c402c40e1827e 0x31fc13e865881e3))) (q (q (w 0x194413189d882af 0x736165818395aa 0x75601f8033069d 0x235a078c0f10b05) (w 0x11ec1188507072a 0x18ec0ef821d0982 0x17a410241d996f6 0x173c10341f58a42)) (q (w 0x2c175806a840b 0x82c0fe81f1022a 0x2bd429080290b06 0x7a4113823080d7) (w 0x7ee67281fb0016 0x7c417580b300b1 0x4ce0b6813303f6 0x11643b9810113f1))))) (q (q (q (q (w 0x42c338812283f7 0x5ac16842078522 0x17ec36182510092 0x1c5c39c806501be) (w 0x1d843b183190636 0x10b42cc863b12a6 0x53419482070856 0x42c0848123025a)) (q (w 0x3443ad42078522 0x16a068c10b0b42 0x2e3c32c810f0636 0x18f44f0875b11be) (w 0x195c0d2865880b7 0xe9c050410f971e 0x16c17380a3021e 0x109c215842d01a2))) (q (q (w 0x16642608109025a 0x1c5c53a405b8216 0x1ebc2fc82710e6e 0x48c194859900b6) (w 0x5b4148810b0212 0x16e103804f029a 0x842a581a303f5 0x14842c1852102fa)) (q (w 0x8240e7826e8043 0x7c40d985850072 0x2b6c03a855100d6 0x160c194828b020a) (w 0x42c29081230b32 0x1dcc06d40758212 0x1d82050c02915ea 0x313c3b5897501c2)))) (q (q (q (w 0xc4c00f82d70dd6 0x11bc06780a10072 0x38c2cc802100ea 0xb642e385cf0b9a) (w 0x5340b6805b0b7e 0x48c0968015009e 0x982010c2910216 0x66c2a18541033a)) (q (w 0x1d648d810880b7 0x3460c980170522 0x13c00a81830041 0x5b40b740e1829a) (w 0xd1c4e08044821f 0x116410e825d088e 0x1160b683f509c2 0x1c7c093851119e9))) (q (q (w 0x4141bd84450fce 0x43c1f58431008a 0x48c07185c70212 0xbcc17680390626) (w 0x53414580e111ca 0xa440108015009e 0x8c40a88084808b 0x7d40f88c0d0012)) (q (w 0x61c046873c810b 0x186c0b58085002e 0x5b414882290c32 0xbb417988e51072) (w 0x53402780150306 0x23614880d0810b 0x2c5d8815501b9 0x2342908ce5181a))))))) (q (q (q (q (q (q (w 0x14240b783eb0862 0xbb417982f50516 0x5b40c1883911ca 0x2140278015029a) (w 0x2392022c021008a 0x60c41c8a270872 0xfc1d7823c810b 0x61c51c89aa811b)) (q (w 0x9a068c2910326 0x532013c123088e 0x13c0228015010a 0xe40ad806a81bb) (w 0x237c07187850a42 0x230c3ad85bf0b8e 0x48c00a814d0c76 0xa4408280dd0216))) (q (q (w 0x37408581230b32 0x130447d406b8522 0x25b45b9815500d6 0xfc0a6828b02da) (w 0x52a035c04f008a 0x114027806b0066 0x3ca035c29101ba 0x2541448279021a)) (q (w 0x11b40b987bf0a5e 0x1bf43ad844517aa 0x18ec3b086d10d92 0x3ec07b86b10d4a) (w 0x285c05c8b8f014e 0x13ac0b6896d11be 0x4143ad84e309d2 0x52c2cc80330c76)))) (q (q (q (w 0x4b4027814d0516 0x3740858123008a 0x53204ac06b0522 0x1ac270804f15ca) (w 0x2b92035c0950982 0x3445ea84e10982 0x42c091814d004e 0x61c16c80170326)) (q (w 0x13c02280dd00d6 0x7c5f940278522 0x13c1458030808b 0x55a018c14d004e) (w 0x146c065871d0ed6 0x1407180170326 0xbb40c1406b8522 0x54027806b0216))) (q (q (w 0xec2035c291029a 0x5b4039c18300e6 0x54027814d0216 0xe402280270522) (w 0x116148800500d6 0x174c20c84f702fd 0x25a41d88b6f02f6 0x1ae2ab826902da)) (q (w 0x11204ac5251375 0x13c0a6828b00d6 0x160a022c027002a 0x712065c1fd0a4e) (w 0x315c10b81a90c0a 0xc7c03e848117fe 0x17242f0841909ee 0x1f61d8896904d2))))) (q (q (q (q (w 0x34622880ed194d 0x1a7404880c50511 0x176c11b80f70696 0x3ac0e7805b0b0e) (w 0x1b3c096814918da 0xe400f871d05f2 0xa2434e80c481bb 0x161a048c09101ee)) (q (w 0x4c4005823f0492 0x113c23780d30122 0x1842ed805a8123 0x37436d86910122) (w 0x11bc09680d301a2 0x1c7417c86cf0602 0x4242898039003e 0x8740ef8aac80b7))) (q (q (w 0x10dc175805b0196 0xb2c03e860f087a 0x1ac07189690762 0xa2c022805f0216) (w 0x9a41488015009e 0xc6018814d004e 0x54013841f0105 0x561488031029a)) (q (w 0x3e406587c90169 0x116262859e804f 0x482027c20b0461 0x86c118822f1162) (w 0x1cf202dc64b0c9e 0x15a400b851b02d6 0x15a400b807480bf 0x10fc13240618426)))) (q (q (q (w 0x18603089d90b66 0x1f14035c4e116bd 0xe203ac06100be 0x29c432b407d97da) (w 0x19c00840919562 0x207a008c1e105b6 0x24c4604067860e 0x1bc1eb82308197)) (q (w 0x78400882c1043a 0x1be02c8181183a 0x2401380ff0b91 0x9ec0bb400983e2) (w 0x9e23d847d0726 0xa068c59b1335 0xdd44e440dd8a2e 0x3ce075830481c3))) (q (q (w 0x59a086c6d9153d 0x50c065410f83d2 0x26ac56285c31712 0x48663c80828197) (w 0x170c2488b9d1049 0x237c0654151959e 0x6440c787270e72 0x1c2c3a687530e96)) (q (w 0x420aac14d0c5a 0x4632989d909ba 0x8c20a8c151192d 0x55e10e821303be) (w 0x1c9409b83bf114a 0x5ac0c387990e26 0x48c09380170242 0xefc0ab412182a2)))))) (q (q (q (q (q (w 0x1c9c05b84ed026f 0x2fe05f85dc82a3 0x222401d8c8f00b1 0x7c407c800b183a) (w 0x77c0ab822f009e 0x4c41f2821d0426 0x4f63f1813c8077 0x16408780f90919)) (q (w 0x4f40f881fd183a 0x1efc382410f8426 0x39c156413d8502 0x3c2073c285049e) (w 0xa545a340f19112 0xb3c223813c82b7 0x18b43a6874b1116 0x3dc358829508de))) (q (q (w 0x17fa09ec5cd0b9e 0x59e136842f045a 0x542488a491029 0xec445879d0282) (w 0x4f43a588df0b7e 0x31e44d6874b11be 0x3ba09ecacf0242 0x8bc0f8857b0c36)) (q (w 0x17a400580ff0356 0x153c08740ef8bd6 0x506109852101de 0x2442026c04d0bf9) (w 0x89c005413d827a 0x3be2f585e901de 0x8bc0f880f900b1 0x276410e81df02ae)))) (q (q (q (w 0x2b04186813c82df 0x5de10e8140827b 0xba42c581fd0301 0x2c17880f903d6) (w 0x89c110854f01e2 0x1484109814101de 0x1ac43df828881df 0xd6417e80f70082)) (q (w 0x146401c88df1116 0x4f404140f18a2e 0x3de04589268107 0x222c48182fd07ca) (w 0x88c287414191be 0x5a42d789d9019e 0x634508417b9112 0x68c3b6818b0596))) (q (q (w 0x1dcc32c81ed0022 0x36c2df861b0c46 0x5dc29080cf0142 0x540ba817b15ea) (w 0x92a008c1210106 0x874117804f023a 0x16bc4ec888903be 0x2ac14640a18242)) (q (w 0x87c0a080030d8a 0x116428c85170ce6 0x5428388c509c2 0x5d406781690446) (w 0x16bc44489d90142 0x42409681210b1a 0xb3429e80830246 0x4f400880390252))))) (q (q (q (q (w 0x14ac36c81f28143 0x77c10e822f01ca 0xd6c06d411d8426 0x16242c282370bd6) (w 0x11dc3ee41778a42 0x1b443b581f30a0e 0x16436d86d902d2 0x5dc0e7820d0556)) (q (w 0xb3429089d70882 0x7cc2f5810c80b3 0x36e166852101b6 0x78c4ec80590ca5) (w 0x1b145df818d0316 0x1dcc0b881a30282 0x5406d861b0c46 0x28408e8175019e))) (q (q (w 0x14840088039059a 0x48c09481210a7a 0x2a32008c083027a 0x1662e3858d0cea) (w 0x604160824701f9 0x79407f800b016a 0x8bc02781fd05de 0x77c0ab816f043a)) (q (w 0x111c56e404f8426 0x13a050c5130b8e 0x39444e803900b2 0x84c0ef821d045e) (w 0x4407185c70142 0x5ac09181290242 0x4f40af8083027a 0x16637a81668023)))) (q (q (q (w 0x6f2041c2bb1739 0x29bc0aa40a1973a 0x36e24388471092 0x1ce446f85ef0195) (w 0x1d2c48e87270742 0x48a065c74d0ea6 0x61c0828445044a 0xaa406d812705b2)) (q (w 0x36c243801681b7 0x394612884881cb 0x2c7416440db81b6 0x7740c08ce30482) (w 0x13dc22c81010192 0xe3403d81c30aba 0x48c5ce882e81cb 0xda41b040fd8576))) (q (q (w 0x53454d895d0e1e 0x43632c82fd0622 0x32a08eca310576 0x534044862d088e) (w 0x273c15d811d1056 0x1d2c46f82b48113 0x2244168859135a 0xaec0af86588113)) (q (w 0x4740a8876a823b 0x3f4044812701c6 0x36c07282a9073e 0x20c00b40898022) (w 0x36c072808904aa 0x170c05040838022 0x26da044cca11966 0x41401c84451472))))))))) (q (q (q (q (q (q (q (q (w 0x22409482d9030e 0x138403d40898106 0x24615d881f0122 0x1db448981cb0c59) (w 0x53460b40918122 0x24640f80910143 0xe340ee845900f5 0x3f62df82bb01b7)) (q (w 0xe7c518858f0219 0x2072048c09101fa 0x24607e80910142 0x1d2c1ef809d085d) (w 0x24844ae818f080a 0x14543858a9b0c5a 0x20b44178255029a 0xe7c048878714e2))) (q (q (w 0x2760ef88808123 0xc1c12281c9026d 0x48c16c81870072 0x2240488129024e) (w 0x249a041c0110106 0x1d2c1d0888b033e 0x1acc0a6862d0e9a 0x3bc22383e500ca)) (q (w 0x33e42e785cd0b8e 0x26b43a588df0b8e 0x6f45ce8ca10106 0x2460af87748113) (w 0x130c1ee81a108d9 0x37c352805906d2 0x1662e785cd040a 0x16416e80b10519)))) (q (q (q (w 0x1114094812d073e 0x1bf408284e30246 0x1dac381876d0d92 0x4a458d876f0e72) (w 0x244082876d0da2 0x442e380e301de 0x41409182a90106 0x111438240598112)) (q (w 0x1c741ce40918a26 0x132048c6570122 0x244071404d8476 0x2460418b5301de) (w 0xe8429e80f70251 0x17ec2ce804c8143 0x136187824d0226 0x1b443b584450141))) (q (q (w 0x19e402681050eda 0x48c3b787390ee2 0x2c6c1cf812d0252 0x1db436881050252) (w 0x1e0406080dc809b 0x4b40af89f1111a 0x13403184450252 0x138c29e876d0da2)) (q (w 0x11143b583a1029a 0x20c00880ef020a 0x22408280590122 0xdf41bf8232809b) (w 0x192402680e30a26 0x164048876d0da2 0x2240968129020a 0x624a8000809b))))) (q (q (q (q (w 0x1d343a5888b02b6 0x238440b83070c5a 0x13424382950c5a 0x30ec4db4059837a) (w 0x1640de8487102e 0x3c40404059809a 0x12c0ae898c80c7 0x1b3c0b986d901ce)) (q (w 0x12242398a491616 0x111409680630dc2 0x12e3558039060e 0x2ac2020c5170081) (w 0x37c01c82050096 0x173c2e6812906b2 0x102025c14d0246 0x1b443488a890a32))) (q (q (w 0x1db40a68105088a 0x1342e685cf0096 0x10602c81050246 0x93418481130151) (w 0x3040b986ad0006 0x268c0bc85130a2e 0x4b446886911512 0x19e43b686d1060e)) (q (w 0x4a401c89b70ee2 0x1340208105088a 0xe00a80590246 0x2fa020c1e70e09) (w 0x20c2b4853d038e 0xcc45d4832e8097 0x5740248d04809b 0x1b0c3558495009a)))) (q (q (q (w 0x216c2ed806501be 0x222c33c803b0096 0x18b43a5875511be 0x30442df80030106) (w 0x5bc2d7804e8077 0x237c60886588093 0xee01d862d0e96 0x139446f8c110cb5)) (q (w 0x124316803b0e96 0x1f7201dc0030106 0x102025c38d0a42 0x144c3cf8281168e) (w 0x237c445804b10b6 0x207c316874d0e96 0x1d2c03388df1206 0x20c001862d0076))) (q (q (w 0xee0e5882f0022 0x12e00880e50005 0x171c32a80790281 0x2564316874d0e96) (w 0x18b43a588df18b2 0xc024803b0096 0x65c143404d8106 0x148448b85510172)) (q (w 0x2027c5bf071a 0x11bc027881b168e 0x1d2c46f888b0e9a 0x47c27088e30c5a) (w 0x1d2c46f84b10f3a 0x20c001803b0c5a 0x2d0a000c04d0022 0x17ac22c403b871a)))))) (q (q (q (q (q (w 0x11ea01dc9170076 0x29ca026c1df043a 0x4400185bf01b6 0x28dc415404f8002) (w 0x204c024844701ca 0x237c3a6804f110e 0x20c001862d0e96 0x60a680010022)) (q (w 0x13e2e380e501c5 0x1db40258ab301c5 0x124223804f0cb2 0x48c00880830006) (w 0x36a024c00102be 0x8c01d404b8b7e 0x23443b681970da2 0x8e01c804b0cb2))) (q (q (w 0x2e41ba821d0901 0x1a444cb8935088e 0x295c3b686d10c92 0xe401180e30a26) (w 0xc041815f0092 0x409181290022 0x401880028003 0xcb421e82348003)) (q (w 0xe32882cb183a 0x84c07f8227045d 0xe1c4bd850e8023 0xfc01a8163077a) (w 0x8e2aa843f026a 0xe1c30485b106e1 0xfc01a85d3077a 0x155421f81350046)))) (q (q (q (w 0x22d2011cc790002 0x24ec3088c1d0482 0x1414110800b04be 0x10fc10980110766) (w 0x42b18b630c36 0x111c18680d68017 0x138c272878f108a 0x543a588df06d6)) (q (w 0x1414270836a8063 0x237c0008c79087e 0x18b401882130e96 0xc66738023002a) (w 0x194460e85570bd9 0x177c2d3812513b2 0x2ccc05f403b8a42 0x1dd40a78b508093))) (q (q (w 0x13842df8125021e 0x2d8c30c865b0cb2 0x12e00080310b4e 0x6b2027c30d1909) (w 0x13c0a785bf16a6 0x27643288c1d0012 0x237c02583010d16 0x186c00a862d0e96)) (q (w 0xc42d38b630c3a 0x241ff404b8002 0x2d8c30d85a70426 0x19441158024809f) (w 0x169c1098b9f1842 0x211422380d680b3 0x196c27080590eea 0x1d2c46f86d91206))))) (q (q (q (q (w 0x1b1c00a88d30962 0x18b402580010e9a 0x8e01880150046 0x3e405a8aef00dd) (w 0x84c10e822f1372 0xc60008b630c36 0x1c1459985150401 0x237c44583e5088e)) (q (w 0x542fb874d0e96 0x20b2025c30d0a7a 0x18b43a6804b078e 0x40118031002a) (w 0x2d7c5d0804c8097 0x18e109821d02ae 0x18c4e78015076d 0x4011804b00cb))) (q (q (w 0x19e4eb83988097 0x55c03380e908f5 0x19e10981df043a 0x2ccc10084471599) (w 0x1d2c46f888b168e 0x18b400a853d0bee 0x8c0008067002a 0x8a025c04b0962)) (q (w 0x12e025800100ca 0x222c1f28b330401 0x6e41f6406591be 0x4fc024406f973e) (w 0xac408f879d1206 0x1d2c36c88df1116 0x542fb862d0e9a 0x73c03780250a7a)))) (q (q (q (w 0x148401d85850962 0x12c2d385690bbe 0x276400140498002 0x19e432c85bf024a) (w 0x169c3a5875511be 0xc343168b630c32 0x14fc0074003802a 0x222c032811f0502)) (q (w 0x54485400f91be 0x17dc00184b1001e 0x18c02580150ad2 0xe00080230092) (w 0x30b44ec845916bd 0x209421f856304ca 0x12c2d380030922 0x42001c0010046))) (q (q (w 0x16fc2e98beb09c6 0x1b3c59781970a96 0x61c22285570e0a 0x3e5b1861b0c32) (w 0x15dc2bc8131011d 0x6442a585bf0ba6 0x2cbc5338539032e 0x1c4c362872902d6)) (q (w 0x20434882a30d9e 0xc422385570e0a 0x186400a800f020a 0x4a4096800116c6) (w 0x61c093801702be 0x3ac149400f8006 0x15d404c84a7098e 0x17542eb825703a2))))))) (q (q (q (q (q (q (w 0x4b4271807d00a6 0x1a9a008c4450072 0x1dc09d81d3167a 0x249c534852b0556) (w 0x4400a82cd13e2 0x1b3c36286dd0d2e 0x1c1404086170d26 0x582008c039088a)) (q (w 0x2ee405680ed0baa 0xb34534852b01e6 0x1b1436e8729002a 0x20430b86910d9e) (w 0x41403384470e0a 0x14f400780390022 0x57c094812d0002 0xc0c38127002e))) (q (q (w 0x2fac271800a801f 0xc0af844500be 0x17c0358bea8017 0x2c0828063088e) (w 0x38c000806102be 0x1ac02f400b8006 0x46030844500fa 0x111c05b876b00e9)) (q (w 0xe4008810500c6 0x3c07180050016 0xc0938001030e 0x1bc2ab8188800b) (w 0x177c290803b0b0a 0x16fc0a7400b8b4e 0x138c24286610212 0x41422c847c801f)))) (q (q (q (w 0x1b5414180b9001e 0x111c34886170eda 0x2d8c02787450c36 0x462008c5130b4e) (w 0xaac02c81cf044e 0x2e7c0b286190db6 0xe42d3821300c6 0x7dc35d869e8047)) (q (w 0x3c13980ed018a 0x1b2c0ce81490556 0x10d401e86db0eda 0x1a4430b87a91616) (w 0xe41668023088e 0x2c07185130022 0x542d385690252 0x4001815f000a))) (q (q (w 0x1b1c53687048003 0x3ec0628af88007 0x80c2bc40058d36 0xb0c07a88888017) (w 0x4176831f0ca2 0x462c780ca801f 0x662011c12f0109 0x451f861b0426)) (q (w 0x110447281108063 0x87401881f11102 0x28fc30d821302ae 0x157415140318002) (w 0x8bc5728a4c8077 0x28fc30d8213043a 0x3c016403d8002 0x1244019883c801f))))) (q (q (q (q (w 0x126650802d8382 0x463c80230269 0x1c41f880e88047 0x60a025c157009a) (w 0x202a027c001025e 0x111c027862d0022 0xaa417684950096 0x3a2025c0230002)) (q (w 0x874026850507d6 0x42029c21302ae 0x20740a3862d08be 0x16625a80688023) (w 0x1d343a588df1116 0x4424a84470c5a 0x12400a804b00a6 0x11a008c02308de))) (q (q (w 0x4d401f8085053e 0x3a024c00118f2 0x4543458b3913b2 0x3e0008a3f0c3a) (w 0x9424a844700b1 0x1d2c46f888b001e 0x33c018862d0e9a 0x4451f804908de)) (q (w 0x8a008c001002a 0x297440540238092 0x1d2c24a88df0ffe 0x21441e40258c5a) (w 0x40e08491025e 0xc402580248063 0xb2c0014025802a 0x18b43a68025009e)))) (q (q (q (w 0x9600889cf002a 0x152018ca371011 0xbb400781830086 0x126000816d147e) (w 0x2345d0841319e9 0x25fc23d850d1112 0xa7c0248ccd09c2 0x1254223803102da)) (q (w 0x18b43a6874b11be 0x540118011007a 0x9451f861b0c32 0x11c09740118002) (w 0x414f803f010a 0x18941c980ba8047 0x452012c5210842 0x1dcc20d81a303ae))) (q (q (w 0x1c942b34025804a 0x21c48d871302ae 0x77c563805a8063 0x2faa023c213043a) (w 0x13b403682af0126 0x1ca41b181f903fe 0x2c348873d086a 0x40c05e8047088e)) (q (w 0xdd401881090046 0xd4c49a892f0336 0x540a886cf0e3a 0xb6400b8123025a) (w 0x440718127030e 0x106438a807c8017 0x13d427b8b01013e 0x32422384e108b2)))))) (q (q (q (q (q (w 0x11c03d80db0aba 0x6c2018c033071a 0x231438981570e4a 0x48c0188109010e) (w 0x49c0c382d9002e 0x1f2005c00b0022 0x2b1c02184e1001e 0x5d2007c001147e)) (q (w 0x163400e8275039a 0x42446280d106ee 0x66c4638375001e 0x1c7445186cb126a) (w 0x111c38286890c2e 0x40058015007a 0x38c28981230b8e 0x1a54061400f8022))) (q (q (w 0x60c0dd88e505e6 0xec30c816d04a6 0xec0ba8001147e 0x40058a3f001e) (w 0x40df81748017 0x31c039400f8016 0x3c000801d82da 0x3e09a800b8016)) (q (w 0x44084800b0289 0x40a007c00f0046 0x2c0828489003a 0x31e2008c001001e) (w 0x4007800b037e 0x87404e40018022 0x3e0008d0c8017 0x202c02685150089)))) (q (q (q (w 0x1440ba8495071a 0x5d2008c135001e 0x4609a80111756 0x28641b883fb083d) (w 0x5d42aa843f0202 0x4b409a800d0252 0x4408180af0216 0x77c23e400d8002)) (q (w 0x1141674011843a 0x237c1cd81c7061a 0x220c3b0875b0da2 0xfc0ed8195037a) (w 0x32cc0db8a6f0b26 0x76000848718f2 0xdc008c0450021 0x14428a8557014a))) (q (q (w 0x740198841036a 0x76000800d0922 0x155c0be809503f5 0x11ac3f740238bbe) (w 0x279c0de805d05be 0x742ef8c79036e 0x8c0008487002a 0x2afa00ec00d003a)) (q (w 0xb2c01540318002 0x1d6c66584c10c82 0x61c09c80810252 0x4085812d002e) (w 0xbec4f283708077 0xfc01a83bd070e 0x10fc01d85210bbe 0x111424281090aaa))))) (q (q (q (q (w 0xee00e800d020a 0xdc00b81870021 0xec2ab80a50046 0x400e810b001a) (w 0x125406a8808801b 0x25141d28a4b0736 0x23dc39088df1116 0x1d343a9874b123a)) (q (w 0x3400a800f0c5a 0x4600081b6801f 0x5b44f383cf01b1 0x2d14003820f037a) (w 0x25141d28cf90a26 0x247447b872111be 0x1d343a9874b1226 0xec200bc43f0c5a))) (q (q (w 0x32b401a84df0706 0x42011c14d003b 0x3c011800d002e 0x6141cd80048023) (w 0x222c00387050896 0x1d2c03c872111be 0x34c316874d0ea6 0x144c3d3846f0046)) (q (w 0x16000885f0002 0x25ec0178ccb1055 0xfc01a83bd070a 0xaf200bc43f0ac6) (w 0xbe28980070736 0x25141d28a4b002e 0x23dc39088df1116 0x1d4c3a58913123a)))) (q (q (q (w 0x8c006862d0e9a 0x340078011000a 0x24744a2802e800b 0x222c47b8a4b074a) (w 0x1d4c3a5872111be 0xc41d486770e9a 0x2d7a002c00d000a 0x3e26084c5043a)) (q (w 0xb9c26780b1116d 0x111c1ba804c8023 0x16342df873d0e32 0x5e289841f13ce) (w 0x5c0a9800f116d 0x42c09a8103015e 0x4002800d01c6 0xa40f48008801f))) (q (q (w 0x150461685bf03de 0xdc438e805707f6 0x64066800312f6 0xdd40a982fb06a2) (w 0xfc01a801d077a 0x144c085800f0ac6 0x10fc006800501c6 0x38403f40098002)) (q (w 0x1d6c4c4812913ce 0x11a438280810e3a 0x42c004835f08be 0x1400680e30a26) (w 0x6ba004c001087e 0x202007c46b08c2 0x9d445b86c508ba 0x42c0948153001e)))))))) (q (q (q (q (q (w 0x2e4141400f8002 0x1cfc0d340179856 0x26c0408447043a 0x6c0098bb10d8a) (w 0x29c4fd812b04ea 0xb2c00186cf002e 0x144c1d8802b0602 0x121408280e302ea)) (q (w 0x144c004800f0212 0x54002800d01c6 0x7d413181328007 0x634288889f04b2) (w 0x319c2ae829f102e 0x247400f838b0a66 0x1d3c3a684c508d2 0x4d465085990c5a))) (q (q (w 0x42438003036e 0x40198810800b 0x13143a7802c8013 0x1254002800b0012) (w 0x762002c0150006 0x2b3c0ba859902da 0x1d3447b8c790062 0x8400180050c5a)) (q (w 0x1600080050006 0x144c0a1840d0081 0x237432c82a70cae 0x1d4c39084b310be) (w 0x24744a2874b11be 0x26000862d0e9a 0x28c11c82050bf5 0x35442d859906e6)))) (q (q (q (w 0x1c8439c839b1666 0x1d2c44588df0ea6 0x1d3447b8a4b074a 0x24744a280090c5a) (w 0x54194862d0e9a 0x22a002c003000a 0x46c493839b1206 0x1e446f888b05fa)) (q (w 0x20cc316874d0e96 0x53429e800310d2 0x2a006c001000a 0x20bc4248acf0722) (w 0x1094005400f890e 0x1fac3a78825037a 0x12443a688f7001e 0x34000814d0c5a))) (q (q (w 0x22005c003000a 0x1c1074009829a 0x20bc42d8b450a26 0x335a003c8f7074a) (w 0x251400480070fd6 0x244c48e872111be 0x18b43a687530e96 0x140058001029a)) (q (w 0x4c04b40058006 0x285c059823d0836 0x5b414f810903aa 0x1e0828135090a) (w 0x77c10e80270049 0xb2c3828187000e 0x2dec01c81290982 0x564442863b0c7a))))) (q (q (q (w 0x45c48e88f7003e 0x42c00181230b32 0x271a003c001000a 0x2607d82050e1e) (w 0x2e1d283730145 0x3617281911421 0x2c5a38b8f0011 0x4085812d1496)) (q (w 0x112c055846c8017 0x28c08384cd06d2 0x2d1c5c780110012 0x1d8438b86fd001a) (w 0x48c2cc812d0016 0x1b3c002810b0006 0x4003876b0e6a 0xc002814b002a))) (w 0x2 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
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
  have u20 := (R u84 Z951 84)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1220 26) 27) 57)
  have good : Claims4 f s2195390 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4019,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),Z1958,Z2888⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R u27 (R Z1344 u25 25) 27) u59 59),(R (R Z2221 u108 108) u123 123),Z3373⟩,⟨Z625,Z1534,(R u112 Z2470 112),Z3722⟩,⟨(R u65 Z826 65),Z1768,Z2745,Z3904⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4087,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1113 7),(R u71 Z2003 71),(R u121 Z2943 121)⟩,⟨(R u65 Z411 65),(R u84 Z1419 84),Z2289,Z3432⟩,⟨(R u70 Z667 70),(R (R Z1582 u91 91) u127 127),(R u121 Z2525 121),Z3789⟩,⟨(R u84 Z925 84),Z1800,Z2768,Z3932⟩⟩,⟨⟨⟨Z189,Z4111,Z189,Z189⟩,(R u71 Z1152 71),Z2060,(R (R Z3183 u58 58) u61 61)⟩,⟨(R u27 Z490 27),(R Z1476 u125 125),Z2329,Z3548⟩,⟨(R u7 Z704 7),(R Z1635 u128 128),(R (R Z2615 u52 52) u59 59),Z3837⟩,⟨(R u84 Z996 84),Z1860,Z2807,Z3959⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4158,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1198,(R u44 (R u42 Z2121 42) 44),(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨(R Z578 u108 108),Z1496,Z2382,Z3614⟩,⟨Z771,(R u50 Z1699 50),(R u84 Z2691 84),Z3876⟩,⟨Z1035,(R u6 Z1920 6),Z2835,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1086 70),(R u7 Z1971 7),(R Z2906 u128 128)⟩,⟨Z368,(R (R u27 (R Z1348 u25 25) 27) u59 59),(R u44 (R u42 Z2227 42) 44),Z3380⟩,⟨(R u6 Z635 6),(R u27 Z1539 27),(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3739⟩,⟨(R u65 Z837 65),Z1777,(R Z2751 u125 125),Z3914⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4093,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1122 7),Z2014,(R (R (R Z2998 u90 90) u106 106) u114 114)⟩,⟨(R u26 Z424 26),Z1428,Z2304,Z3446⟩,⟨(R u70 Z674 70),Z1587,(R u121 Z2532 121),Z3805⟩,⟨(R Z950 u91 91),Z1828,Z2782,Z3936⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4128,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1158,(R u57 (R u42 Z2072 42) 57),Z3204⟩,⟨Z504,(R Z1480 u125 125),Z2337,Z3566⟩,⟨(R u71 Z720 71),(R Z1639 u128 128),(R Z2641 u123 123),Z3854⟩,⟨(R u84 Z1001 84),(R Z1875 u5 5),Z2812,Z3968⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4163,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u84 Z1207 84),(R u44 (R u42 Z2128 42) 44),Z3320⟩,⟨Z590,Z1509,(R u63 Z2399 63),Z3620⟩,⟨(R u112 Z778 112),(R u50 (R u42 Z1710 42) 50),Z2700,Z3881⟩,⟨Z1043,(R u6 Z1925 6),Z2844,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),(R u71 Z1988 71),(R Z2910 u128 128)⟩,⟨(R u1 Z383 1),(R u27 (R u26 Z1379 26) 27),(R u44 (R u42 Z2237 42) 44),Z3386⟩,⟨(R u6 Z644 6),(R u63 Z1544 63),Z2488,Z3763⟩,⟨(R u50 (R u26 Z863 26) 50),Z1784,Z2755,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4099,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1129 7),(R u112 Z2039 112),(R (R Z3100 u123 123) u128 128)⟩,⟨(R u42 (R u26 Z440 26) 42),(R (R Z1454 u25 25) u61 61),Z2315,Z3501⟩,⟨Z686,(R Z1612 u64 64),(R u50 Z2560 50),Z3825⟩,⟨(R u84 Z982 84),Z1837,Z2793,Z3943⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4135,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1184 u20 20),(R u57 Z2083 57),(R (R Z3208 u125 125) u128 128)⟩,⟨(R Z526 u91 91),Z1484,(R u112 Z2357 112),Z3575⟩,⟨(R u71 Z727 71),(R u65 Z1670 65),(R Z2646 u123 123),Z3861⟩,⟨Z1013,Z1892,(R u63 Z2817 63),Z3972⟩⟩,⟨⟨(R u71 Z311 71),(R u26 Z1280 26),(R u44 Z2175 44),Z3331⟩,⟨(R Z602 u5 5),Z1517,(R u112 Z2410 112),Z3665⟩,⟨Z792,(R (R Z1744 u106 106) u114 114),Z2712,Z3886⟩,⟨(R Z1053 u69 69),(R u70 Z1941 70),(R Z2856 u127 127),Z4003⟩⟩⟩,⟨⟨⟨⟨Z35,Z4081,Z35,Z35⟩,(R u70 Z1102 70),(R u71 Z1997 71),(R u121 Z2932 121)⟩,⟨(R u65 Z399 65),(R u26 Z1387 26),Z2276,Z3422⟩,⟨(R u6 Z651 6),(R u63 (R u27 Z1552 27) 63),(R u57 (R u50 Z2497 50) 57),Z3780⟩,⟨(R u27 Z909 27),Z1795,(R u50 Z2764 50),Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4107,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1144 71),(R u112 Z2048 112),Z3158⟩,⟨Z474,Z1462,(R Z2325 u125 125),Z3521⟩,⟨(R u7 Z695 7),Z1619,(R (R u50 Z2566 50) u58 58),Z3829⟩,⟨(R u84 Z991 84),(R Z1849 u108 108),(R Z2802 u114 114),Z3953⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4153,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1191,(R u121 Z2107 121),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z570,Z1490,Z2365,Z3591⟩,⟨Z735,(R u65 Z1682 65),Z2681,Z3868⟩,⟨(R Z1027 u5 5),Z1905,(R u63 Z2823 63),Z3976⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R u26 (R Z1294 u25 25) 26) u58 58),Z2214,Z3339⟩,⟨Z616,(R Z1529 u90 90),Z2419,Z3696⟩,⟨(R u1 Z808 1),Z1752,(R Z2722 u61 61),Z3899⟩,⟨(R u6 Z1065 6),(R u70 Z1949 70),(R (R Z2880 u52 52) u64 64),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4020,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1074 6),(R u7 Z1965 7),Z2889⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R u27 (R Z1345 u25 25) 27) u59 59),(R Z2222 u123 123),Z3375⟩,⟨(R Z627 u69 69),(R u27 Z1535 27),(R u112 Z2476 112),Z3733⟩,⟨(R u65 Z828 65),Z1773,(R Z2747 u125 125),Z3911⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4088,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1116 7),(R u71 Z2004 71),(R u121 Z2944 121)⟩,⟨(R u65 Z412 65),Z1420,(R Z2297 u61 61),Z3441⟩,⟨(R u70 Z668 70),(R (R Z1583 u91 91) u127 127),(R u121 Z2528 121),Z3792⟩,⟨(R u84 Z928 84),(R u44 Z1801 44),(R u50 Z2770 50),Z3933⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4123,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1153 71),Z2064,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u27 Z493 27),(R Z1477 u125 125),(R u42 Z2334 42),Z3550⟩,⟨(R u7 Z706 7),(R Z1636 u128 128),(R (R Z2616 u52 52) u59 59),Z3839⟩,⟨(R u84 Z998 84),Z1866,(R u63 Z2808 63),Z3960⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4159,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u84 Z1200 84),(R u42 Z2122 42),Z3317⟩,⟨(R Z579 u108 108),Z1497,(R u63 Z2394 63),Z3615⟩,⟨(R u112 Z772 112),(R u50 (R u42 Z1701 42) 50),(R u84 Z2692 84),Z3877⟩,⟨Z1037,(R u6 Z1921 6),Z2836,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1089 70),(R u7 Z1973 7),(R Z2907 u128 128)⟩,⟨(R u1 Z370 1),Z1375,(R u44 Z2231 44),Z3382⟩,⟨(R u6 Z638 6),(R u27 Z1540 27),(R (R u112 Z2485 112) u128 128),Z3754⟩,⟨Z840,Z1778,(R Z2752 u125 125),Z3915⟩⟩,⟨⟨⟨Z88,Z4096,Z88,Z88⟩,(R u7 Z1124 7),Z2017,Z3052⟩,⟨(R u42 (R u26 Z431 26) 42),(R (R Z1450 u25 25) u61 61),Z2306,Z3469⟩,⟨(R u70 Z676 70),Z1608,(R Z2537 u114 114),Z3806⟩,⟨(R u84 Z978 84),Z1829,Z2783,Z3939⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4129,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1163,(R u57 (R u42 Z2074 42) 57),(R (R Z3205 u125 125) u128 128)⟩,⟨Z507,Z1481,Z2339,Z3570⟩,⟨(R u71 Z721 71),Z1640,(R Z2642 u123 123),Z3858⟩,⟨(R u84 Z1002 84),Z1883,Z2813,Z3969⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4165,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1213,(R u44 (R u42 Z2130 42) 44),Z3321⟩,⟨Z596,Z1510,(R u63 Z2401 63),Z3644⟩,⟨(R u112 Z781 112),Z1720,Z2703,Z3882⟩,⟨Z1045,(R u70 Z1935 70),Z2845,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4077,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1097 70),(R u71 Z1991 71),(R Z2911 u128 128)⟩,⟨(R u1 Z386 1),(R u27 Z1381 27),(R u44 (R u42 Z2238 42) 44),Z3388⟩,⟨(R u6 Z647 6),(R u63 (R u27 Z1547 27) 63),(R u57 (R u50 Z2490 50) 57),Z3775⟩,⟨(R u84 Z872 84),Z1786,(R u50 Z2758 50),Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4100,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1130 7),(R u112 Z2042 112),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩,⟨Z448,Z1457,Z2317,Z3505⟩,⟨(R u7 Z688 7),(R Z1613 u64 64),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3826⟩,⟨(R u84 Z984 84),Z1841,Z2794,Z3944⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4136,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1186 u20 20),(R u121 Z2102 121),(R Z3209 u125 125)⟩,⟨Z527,Z1485,(R u112 Z2358 112),Z3578⟩,⟨(R u71 Z729 71),(R u65 Z1673 65),Z2678,Z3862⟩,⟨Z1019,Z1895,Z2818,Z3973⟩⟩,⟨⟨(R u71 Z312 71),(R (R u26 (R Z1291 u25 25) 26) u58 58),(R u44 Z2177 44),Z3333⟩,⟨(R Z604 u5 5),Z1522,(R u112 Z2412 112),Z3668⟩,⟨(R u1 Z795 1),(R (R Z1745 u106 106) u114 114),Z2713,Z3896⟩,⟨(R Z1056 u69 69),(R u70 Z1944 70),(R Z2857 u127 127),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4084,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1103 70),(R u71 Z1999 71),(R u121 Z2933 121)⟩,⟨(R u65 Z403 65),(R u26 Z1388 26),Z2278,Z3424⟩,⟨(R u6 Z653 6),(R u63 (R u27 Z1553 27) 63),(R u57 Z2499 57),Z3784⟩,⟨(R u27 Z913 27),Z1797,(R u50 Z2765 50),Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4108,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1146 71),Z2049,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u27 Z477 27),Z1466,(R Z2326 u125 125),Z3522⟩,⟨(R u7 Z697 7),Z1621,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3830⟩,⟨(R u84 Z992 84),(R Z1850 u108 108),(R Z2804 u114 114),Z3954⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4154,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1193,(R u121 Z2109 121),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z575 u108 108),(R u26 Z1492 26),(R u112 Z2369 112),Z3593⟩,⟨Z739,(R u65 Z1684 65),(R u84 Z2682 84),Z3873⟩,⟨Z1031,(R u6 Z1912 6),(R u63 Z2824 63),Z3979⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R u26 Z1295 26) u58 58),(R (R Z2217 u108 108) u123 123),Z3341⟩,⟨Z618,(R Z1530 u90 90),Z2421,Z3707⟩,⟨(R u1 Z811 1),Z1754,Z2729,Z3901⟩,⟨(R u6 Z1067 6),(R u70 Z1950 70),(R (R Z2881 u52 52) u64 64),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4022,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1076 6),(R u7 Z1967 7),Z2891⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R u27 (R Z1346 u25 25) 27) u59 59),(R u44 (R u42 Z2225 42) 44),Z3376⟩,⟨(R Z628 u69 69),Z1537,(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3735⟩,⟨(R u65 Z830 65),Z1774,(R Z2748 u125 125),Z3912⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4090,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1118 7),Z2005,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨Z417,(R u84 Z1421 84),(R Z2299 u61 61),Z3443⟩,⟨(R u70 Z670 70),(R (R Z1585 u91 91) u127 127),(R u121 Z2529 121),Z3801⟩,⟨(R u84 Z931 84),(R u44 Z1804 44),(R u50 Z2771 50),Z3934⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4126,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1155 71),(R u57 (R u42 Z2067 42) 57),Z3201⟩,⟨Z496,(R Z1478 u125 125),(R u42 Z2335 42),Z3563⟩,⟨(R u71 Z714 71),(R Z1637 u128 128),(R (R Z2618 u52 52) u59 59),Z3840⟩,⟨(R u84 Z999 84),Z1869,Z2809,Z3962⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4160,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u84 Z1202 84),(R u42 Z2124 42),Z3318⟩,⟨Z580,(R u26 Z1499 26),(R u63 Z2396 63),Z3616⟩,⟨(R u112 Z775 112),(R u50 Z1705 50),(R u84 Z2693 84),Z3879⟩,⟨Z1039,(R u6 Z1923 6),Z2838,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1091 70),(R u7 Z1976 7),Z2908⟩,⟨(R u1 Z373 1),(R u27 (R u26 Z1376 26) 27),(R u44 Z2232 44),Z3384⟩,⟨(R u6 Z641 6),(R u63 (R u27 Z1541 27) 63),(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3756⟩,⟨Z845,Z1780,Z2753,Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4097,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1126 7),Z2023,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u26 Z433 26),(R (R Z1451 u25 25) u61 61),Z2307,Z3470⟩,⟨(R u70 Z679 70),(R Z1609 u64 64),(R u50 Z2548 50),Z3823⟩,⟨(R u84 Z979 84),Z1831,Z2787,Z3941⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4130,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1172,(R u57 Z2076 57),(R (R Z3206 u125 125) u128 128)⟩,⟨Z513,(R u26 Z1482 26),(R u42 Z2346 42),Z3572⟩,⟨(R u71 Z723 71),(R u1 Z1647 1),(R Z2644 u123 123),Z3859⟩,⟨(R u84 Z1003 84),Z1886,(R u63 Z2814 63),Z3970⟩⟩,⟨⟨(R u71 Z309 71),(R u121 Z1260 121),(R (R u42 Z2142 42) u58 58),Z3325⟩,⟨Z599,Z1511,(R Z2404 u48 48),Z3661⟩,⟨(R u112 Z784 112),(R Z1742 u114 114),Z2704,Z3883⟩,⟨Z1048,(R u70 Z1938 70),(R Z2853 u127 127),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4078,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1099 70),(R u71 Z1993 71),(R u57 Z2926 57)⟩,⟨(R Z391 u25 25),(R u27 Z1382 27),(R u44 (R u42 Z2239 42) 44),Z3390⟩,⟨(R u6 Z648 6),(R u63 Z1549 63),(R u57 (R u50 Z2493 50) 57),Z3776⟩,⟨(R (R Z896 u90 90) u114 114),Z1789,(R u50 Z2759 50),Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4103,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1139 71),Z2043,(R (R Z3102 u108 108) u123 123)⟩,⟨(R (R Z472 u90 90) u106 106),Z1459,Z2320,Z3517⟩,⟨(R u7 Z691 7),Z1615,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3827⟩,⟨(R u84 Z985 84),(R Z1846 u108 108),(R Z2800 u114 114),Z3951⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4137,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1189 u20 20),(R u121 Z2104 121),(R u63 Z3231 63)⟩,⟨Z528,(R u26 Z1487 26),(R u112 Z2359 112),Z3579⟩,⟨(R u71 Z730 71),(R u65 Z1676 65),Z2679,Z3864⟩,⟨Z1022,(R Z1900 u69 69),(R u63 Z2820 63),Z3974⟩⟩,⟨⟨(R u71 Z313 71),(R (R u26 (R Z1292 u25 25) 26) u58 58),(R Z2196 u59 59),Z3335⟩,⟨Z609,Z1523,(R u112 Z2413 112),Z3689⟩,⟨(R u1 Z798 1),Z1746,Z2716,Z3897⟩,⟨Z1057,(R u70 Z1946 70),(R Z2858 u127 127),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4085,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1105,(R u71 Z2000 71),(R u121 Z2934 121)⟩,⟨(R u65 Z405 65),(R u26 Z1391 26),Z2283,Z3425⟩,⟨(R u70 Z661 70),Z1562,(R u57 Z2502 57),Z3786⟩,⟨(R u27 Z916 27),Z1798,(R u50 Z2766 50),Z3930⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4109,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1148 71),(R u112 Z2051 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u27 Z480 27),Z1468,(R Z2327 u125 125),Z3524⟩,⟨(R u7 Z700 7),Z1625,Z2594,Z3833⟩,⟨(R u84 Z994 84),(R Z1851 u108 108),(R Z2805 u114 114),Z3955⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4155,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u84 Z1194 84),(R u44 (R u42 Z2118 42) 44),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨(R Z576 u108 108),(R u26 Z1493 26),(R u112 Z2371 112),Z3596⟩,⟨(R Z761 u48 48),Z1687,(R u84 Z2683 84),Z3874⟩,⟨Z1032,(R u6 Z1914 6),Z2829,Z3980⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u27 Z1327 27),(R (R Z2219 u108 108) u123 123),Z3353⟩,⟨Z619,(R Z1532 u90 90),(R Z2434 u127 127),Z3710⟩,⟨(R u65 Z821 65),Z1760,Z2736,Z3902⟩,⟨(R u6 Z1069 6),(R u70 Z1951 70),(R (R Z2884 u52 52) u64 64),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4023,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1077 6),(R u7 Z1968 7),Z2897⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R u27 Z1347 27) u59 59),(R u44 (R u42 Z2226 42) 44),Z3378⟩,⟨Z633,(R u63 Z1538 63),(R u112 (R Z2483 u108 108) 112),Z3737⟩,⟨(R u65 Z832 65),Z1775,(R Z2750 u125 125),Z3913⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4092,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1120 7),Z2011,(R u121 Z2973 121)⟩,⟨Z421,(R (R Z1424 u90 90) u91 91),(R Z2302 u61 61),Z3445⟩,⟨(R u70 Z673 70),(R (R Z1586 u91 91) u127 127),(R u121 Z2531 121),Z3803⟩,⟨Z937,(R u44 Z1810 44),Z2781,Z3935⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4127,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1156 71),(R u57 (R u42 Z2070 42) 57),Z3203⟩,⟨Z501,(R Z1479 u125 125),(R u42 Z2336 42),Z3564⟩,⟨(R u71 Z717 71),(R Z1638 u128 128),Z2639,Z3841⟩,⟨(R u84 Z1000 84),(R Z1874 u5 5),(R u63 Z2811 63),Z3967⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4162,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1204,(R u42 Z2126 42),Z3319⟩,⟨Z586,(R u26 Z1500 26),(R u63 Z2398 63),Z3619⟩,⟨Z777,(R u50 (R u42 Z1707 42) 50),(R Z2694 u114 114),Z3880⟩,⟨Z1041,(R u6 Z1924 6),Z2839,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1093 70),(R u7 Z1978 7),(R Z2909 u128 128)⟩,⟨(R u1 Z379 1),(R u27 (R u26 Z1378 26) 27),(R u44 Z2233 44),Z3385⟩,⟨(R u6 Z642 6),(R u63 Z1543 63),(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3757⟩,⟨(R u50 (R u26 Z854 26) 50),Z1783,(R u50 Z2754 50),Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4098,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1127 7),(R Z2033 u48 48),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩,⟨(R u42 (R u26 Z437 26) 42),(R (R Z1453 u25 25) u61 61),Z2309,Z3472⟩,⟨Z682,(R Z1610 u64 64),(R u50 Z2551 50),Z3824⟩,⟨(R u84 Z981 84),Z1832,Z2788,Z3942⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4134,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1178,(R u57 Z2081 57),(R (R Z3207 u125 125) u128 128)⟩,⟨(R Z521 u91 91),Z1483,(R u42 Z2348 42),Z3574⟩,⟨(R u71 Z726 71),(R u1 Z1655 1),(R Z2645 u123 123),Z3860⟩,⟨Z1004,Z1889,(R u63 Z2815 63),Z3971⟩⟩,⟨⟨(R u71 Z310 71),(R u121 Z1261 121),Z2170,Z3328⟩,⟨(R Z601 u5 5),Z1516,(R u112 Z2409 112),Z3663⟩,⟨Z786,(R (R Z1743 u106 106) u114 114),Z2707,Z3884⟩,⟨(R Z1051 u69 69),(R u70 Z1940 70),(R Z2854 u127 127),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4080,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1100 70),(R u71 Z1994 71),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨(R u65 Z396 65),(R u27 Z1385 27),(R u44 Z2243 44),Z3401⟩,⟨(R u6 Z650 6),(R u63 Z1550 63),(R u57 (R u50 Z2496 50) 57),Z3778⟩,⟨Z898,Z1794,(R u50 Z2760 50),Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4104,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1142 71),(R u112 Z2045 112),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩,⟨(R (R Z473 u90 90) u106 106),Z1460,(R Z2323 u125 125),Z3519⟩,⟨(R u7 Z694 7),Z1616,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3828⟩,⟨(R u84 Z990 84),(R Z1847 u108 108),(R Z2801 u114 114),Z3952⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4138,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u84 Z1190 84),(R u121 Z2106 121),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z548,(R u26 Z1488 26),Z2363,Z3589⟩,⟨(R u71 Z732 71),(R u65 Z1679 65),(R u84 Z2680 84),Z3866⟩,⟨(R Z1025 u5 5),(R Z1901 u69 69),(R u63 Z2821 63),Z3975⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R u26 (R Z1293 u25 25) 26) u58 58),Z2207,Z3337⟩,⟨Z610,(R Z1528 u90 90),(R u112 Z2415 112),Z3690⟩,⟨(R u1 Z804 1),Z1749,(R Z2721 u61 61),Z3898⟩,⟨(R u6 Z1063 6),(R u70 Z1947 70),Z2859,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4086,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1110,(R u71 Z2002 71),(R u121 Z2942 121)⟩,⟨(R u65 Z408 65),(R u84 Z1418 84),Z2287,Z3427⟩,⟨(R u70 Z664 70),Z1563,(R u57 Z2505 57),Z3787⟩,⟨(R Z921 u20 20),Z1799,Z2767,Z3931⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4110,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1150 71),(R u112 Z2054 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u27 Z484 27),Z1471,(R Z2328 u125 125),Z3546⟩,⟨(R u7 Z701 7),Z1634,Z2607,Z3835⟩,⟨(R u84 Z995 84),Z1852,Z2806,Z3956⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4156,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u84 Z1196 84),(R u44 (R u42 Z2119 42) 44),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R Z577 u108 108),(R u26 Z1494 26),(R Z2380 u106 106),Z3613⟩,⟨(R Z763 u48 48),Z1693,Z2690,Z3875⟩,⟨Z1034,(R u6 Z1918 6),Z2833,Z3987⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u27 Z1328 27),(R (R Z2220 u108 108) u123 123),Z3372⟩,⟨Z622,(R Z1533 u90 90),(R u112 Z2465 112),Z3716⟩,⟨(R u65 Z824 65),Z1763,Z2739,Z3903⟩,⟨(R u6 Z1071 6),Z1952,(R (R Z2885 u52 52) u64 64),Z4018⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
