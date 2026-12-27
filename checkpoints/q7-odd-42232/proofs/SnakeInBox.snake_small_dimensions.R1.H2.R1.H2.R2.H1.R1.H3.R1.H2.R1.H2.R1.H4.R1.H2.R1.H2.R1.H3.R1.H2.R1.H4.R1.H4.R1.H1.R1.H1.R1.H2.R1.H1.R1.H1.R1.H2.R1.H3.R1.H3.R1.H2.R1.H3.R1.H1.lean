import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 548883) (lf 12416524441) (lf 140202699612375) (lf 3391851)) (node (lf 101715094446217) (lf 5033730115) (lf 129207851638955) (lf 1736788)) (node (lf 2617548835) (lf 120410416439491) (lf 208915598770236) (lf 2617548835)) (node (lf 15906218155) (lf 118761551593620) (lf 3277083) (lf 15906218155))) (node (node (lf 148439304618014) (lf 105015911211163) (lf 876643) (lf 3506553)) (node (lf 120407194820755) (lf 14295802051) (lf 138554371817644) (lf 128658296356966)) (node (lf 1368103) (lf 14027432133) (lf 141304358887647) (lf 1368103)) (node (lf 12819226795) (lf 136903762043093) (lf 3522875) (lf 12819226795))) (node (node (lf 12013756563) (lf 16980091067) (lf 195720318304292) (lf 3539327)) (node (lf 14832345243) (lf 127008023044291) (lf 140203773485263) (lf 14832345243)) (node (lf 101716168335497) (lf 7449862223) (lf 3260675) (lf 101716168335497)) (node (lf 417811) (lf 121510733373595) (lf 3244369) (lf 417811))) (node (node (lf 5838659603) (lf 140200551866527) (lf 16712016103) (lf 1376296)) (node (lf 14966595743) (lf 1044949476048404616) (lf 25233924152) (lf 14966595743)) (node (lf 129204361715875) (lf 6107603027) (lf 3293453) (lf 129204361715875)) (node (lf 103366039732372) (lf 1135028616360984732) (lf 3375457) (lf 103366039732372)))) (node (node (node (lf 1597603) (lf 136351858360472) (lf 140202699579599) (lf 3342703)) (node (lf 7969822190145161576584) (lf 13624713411) (lf 1062978719843958954) (lf 119861129461846)) (node (lf 12013854883) (lf 1053955576194228418) (lf 208915598770236) (lf 12013854883)) (node (lf 15906218149) (lf 52232641372183) (lf 3309863) (lf 15906218149))) (node (node (lf 13825851550) (lf 855787295844155546) (lf 6913024067) (lf 3375485)) (node (lf 981871590655615122) (lf 1630279) (lf 69826438324327) (lf 139653412798566)) (node (lf 6912598055) (lf 15906480325) (lf 140754603065534) (lf 6912598055)) (node (lf 16040583343) (lf 136903762043033) (lf 3408193) (lf 16040583343))) (node (node (lf 1243008891927830546) (lf 16980091037) (lf 61029808136231) (lf 117657945423896)) (node (lf 14832345237) (lf 15637995717) (lf 1144045712696983758) (lf 14832345237)) (node (lf 6789194545579406164104) (lf 16040730831) (lf 3416479) (lf 6789194545579406164104)) (node (lf 1466531) (lf 999920078253801626) (lf 3391829) (lf 1466531))) (node (node (lf 118207768879251) (lf 1144019321196232862) (lf 136355080093864) (lf 116560715481146)) (node (lf 12819095703) (lf 1663051) (lf 25233924152) (lf 12819095703)) (node (lf 1053937981860438178) (lf 5839151171) (lf 3244303) (lf 1053937981860438178)) (node (lf 1396149973103820822) (lf 8523604059) (lf 3514795) (lf 1396149973103820822)))) (node (node (node (lf 17717067785) (lf 11584834534455804051498) (lf 1144036915261587614) (lf 3424627)) (node (lf 50031738707987) (lf 15235375299) (lf 7315742797) (lf 136353804124246)) (node (lf 2751766563) (lf 7315497035) (lf 140754468831420) (lf 2751766563)) (node (lf 4228259887) (lf 122610110881991) (lf 3359031) (lf 4228259887))) (node (node (lf 3422724115) (lf 4094124077) (lf 15772475619) (lf 3473789)) (node (lf 1946378261) (lf 1468229558850871362) (lf 69826438324271) (lf 139653681234026)) (node (lf 127005338443943) (lf 5436465227) (lf 17249059068) (lf 127005338443943)) (node (lf 1369121227842879528) (lf 16711884953) (lf 3490115) (lf 1369121227842879528))) (node (node (lf 14295408787) (lf 8523341883) (lf 13208364209366475784230) (lf 136349643374616)) (node (lf 2214846487) (lf 14564253833) (lf 1144045712428351662) (lf 2214846487)) (node (lf 58827831861283) (lf 14966972615) (lf 3547567) (lf 58827831861283)) (node (lf 12416606357) (lf 139103053766869) (lf 3359063) (lf 12416606357))) (node (node (lf 117657945956498) (lf 4228325409) (lf 13355929156955920744490) (lf 1523770)) (node (lf 270367) (lf 12175256455500821782594) (lf 136904835801273) (lf 270367)) (node (lf 3288703019) (lf 1744981) (lf 3178773) (lf 3288703019)) (node (lf 466985) (lf 6376054815) (lf 3457381) (lf 466985)))) (node (node (node (lf 1417373) (lf 105016045559963) (lf 193520355377184) (lf 3408249)) (node (lf 102814874558611) (lf 5704818755) (lf 8389500973) (lf 128657491050586)) (node (lf 11342749859) (lf 14027432139) (lf 210015244632158) (lf 11342749859)) (node (lf 7449468967) (lf 118761685827734) (lf 3506487) (lf 7449468967))) (node (node (lf 10403094675) (lf 8389107741) (lf 15772442787) (lf 3383707)) (node (lf 4093878293) (lf 14430101703) (lf 13503584176538181550126) (lf 138555109113976)) (node (lf 1384489) (lf 5302214727) (lf 3187075) (lf 1384489)) (node (lf 11879678120) (lf 1558297154224275482) (lf 3244363) (lf 11879678120))) (node (node (lf 954848893111279762) (lf 8523341855) (lf 1071984270166999206) (lf 116559507521576)) (node (lf 4228112411) (lf 15637979273) (lf 1859763) (lf 4228112411)) (node (lf 102815948431523) (lf 1712209) (lf 3178765) (lf 102815948431523)) (node (lf 12684927125) (lf 139103053717709) (lf 3359067) (lf 12684927125))) (node (node (lf 10330428900450345598996) (lf 1441185969377509408) (lf 130307900334251) (lf 117661971955796)) (node (lf 10805821596) (lf 129206509478091) (lf 136904768684216) (lf 10805821596)) (node (lf 4094009381) (lf 121510599237781) (lf 3227927) (lf 4094009381)) (node (lf 8120639529) (lf 69825364451415) (lf 3424615) (lf 8120639529))))) (node (node (node (node (lf 141841429446674) (lf 16711622825) (lf 122610245099679) (lf 3457387)) (node (lf 119309428007061) (lf 6644392003) (lf 1071986469458690250) (lf 136353669906516)) (node (lf 11476967587) (lf 129207314800843) (lf 25502392380) (lf 11476967587)) (node (lf 11879686309) (lf 120960574849172) (lf 3178789) (lf 11879686309))) (node (node (lf 1433759) (lf 102816351084699) (lf 811075) (lf 3539321)) (node (lf 120409073901723) (lf 117111747289283) (lf 130307833036972) (lf 1884262)) (node (lf 56628003282983) (lf 14832771277) (lf 141304358756543) (lf 56628003282983)) (node (lf 16040452267) (lf 119311441764505) (lf 3277117) (lf 16040452267))) (node (node (lf 801725406134829203) (lf 139100906021037) (lf 195719646969892) (lf 92369177608216)) (node (lf 10805813397) (lf 127008023109831) (lf 140203773485231) (lf 10805813397)) (node (lf 101716705222793) (lf 14027448523) (lf 3293443) (lf 101716705222793)) (node (lf 3959840803) (lf 122610245001371) (lf 3260753) (lf 3959840803))) (node (node (lf 5838725143) (lf 105015844126878) (lf 136904835915945) (lf 136350717116456)) (node (lf 10671579287) (lf 1044953874094915720) (lf 25233924152) (lf 10671579287)) (node (lf 129205167055019) (lf 5704933443) (lf 3326221) (lf 129205167055019)) (node (lf 103366442385556) (lf 1826911) (lf 3408225) (lf 103366442385556)))) (node (node (node (lf 13020446866) (lf 1531963) (lf 140202699579551) (lf 3482023)) (node (lf 7969822190145161560200) (lf 15235326147) (lf 1071985919098699946) (lf 126458199326806)) (node (lf 15235113123) (lf 1053962173398221003) (lf 141304224653533) (lf 15235113123)) (node (lf 15906349229) (lf 1540282755446358086) (lf 3457321) (lf 15906349229))) (node (node (lf 1204243) (lf 846779546229620890) (lf 6913024035) (lf 3391869)) (node (lf 981886983818403986) (lf 56630687883331) (lf 61030076833871) (lf 1917034)) (node (lf 10847144907794660253730) (lf 15906611405) (lf 140754602934462) (lf 10847144907794660253730)) (node (lf 8781505959783715651750) (lf 16711885013) (lf 3440961) (lf 8781505959783715651750))) (node (node (lf 10268876947) (lf 1135011022429847708) (lf 1612349146651181126) (lf 126454038577176)) (node (lf 14832607389) (lf 13356277897) (lf 1144045712696983726) (lf 14832607389)) (node (lf 8560081976655523119240) (lf 13893198023) (lf 3449251) (lf 8560081976655523119240)) (node (lf 1466515) (lf 120960977551514) (lf 3424597) (lf 1466515))) (node (node (lf 118208171548823) (lf 139650795946142) (lf 1925227) (lf 117660227125306)) (node (lf 14966579351) (lf 58829979623499) (lf 141303956185305) (lf 14966579351)) (node (lf 1053944578930204834) (lf 5839151123) (lf 3260687) (lf 1053944578930204834)) (node (lf 1396146674166186006) (lf 6376087583) (lf 3375461) (lf 1396146674166186006)))) (node (node (node (lf 11342651529) (lf 11584834534455804051482) (lf 23623090256) (lf 3473779)) (node (lf 10404224882845128286226) (lf 1017924579749298371) (lf 7315742765) (lf 138552827412566)) (node (lf 3020234789) (lf 5436448837) (lf 140754468700348) (lf 3020234789)) (node (lf 7449485359) (lf 122609976533143) (lf 3408183) (lf 7449485359))) (node (node (lf 1812127763) (lf 4094124061) (lf 15504007363) (lf 3506557)) (node (lf 4093878299) (lf 13893165251) (lf 69826438291535) (lf 2031736)) (node (lf 127005338427555) (lf 5436465223) (lf 17249059064) (lf 127005338427555)) (node (lf 97318524526761) (lf 1117012018962530456) (lf 3293509) (lf 97318524526761))) (node (node (lf 10537345173) (lf 516143) (lf 128108608643239) (lf 138548666662936)) (node (lf 4228128799) (lf 15637995657) (lf 811059) (lf 4228128799)) (node (lf 96218878664867) (lf 16040714439) (lf 3383707) (lf 96218878664867)) (node (lf 12685041813) (lf 121510733455517) (lf 3408215) (lf 12685041813))) (node (node (lf 117658348617879) (lf 4094107681) (lf 131407546245347) (lf 136351925076026)) (node (lf 270365) (lf 12175328513094859710530) (lf 140754200363224) (lf 270365)) (node (lf 3288703013) (lf 186922681647172) (lf 3227925) (lf 3288703013)) (node (lf 466969) (lf 8523604047) (lf 3506533) (lf 466969)))) (node (node (node (lf 1679517) (lf 103916399648923) (lf 23622975520) (lf 3424633)) (node (lf 120407060603027) (lf 5704884293) (lf 139104127639757) (lf 1785946)) (node (lf 11611185315) (lf 13758980293) (lf 210015244632126) (lf 11611185315)) (node (lf 7449600047) (lf 999917878962077846) (lf 3359035) (lf 7449600047))) (node (node (lf 12013707411) (lf 11658900734477227884572) (lf 1053968771877191842) (lf 3408255)) (node (lf 10805813403) (lf 15503843527) (lf 140203773485287) (lf 139654620758136)) (node (lf 26940786647049) (lf 7449731147) (lf 3195139) (lf 26940786647049)) (node (lf 1466419) (lf 1558295504352788506) (lf 3260747) (lf 1466419))) (node (node (lf 1237015) (lf 8523341883) (lf 1044962122311188646) (lf 117659019165736)) (node (lf 10805829787) (lf 15638143113) (lf 1851570) (lf 10805829787)) (node (lf 129204227498147) (lf 184723389923404) (lf 3195149) (lf 129204227498147)) (node (lf 103366442500260) (lf 139103053717661) (lf 3391835) (lf 103366442500260))) (node (node (lf 10330428896601853558792) (lf 1441184869865881632) (lf 130307900137643) (lf 119860995244116)) (node (lf 10805821592) (lf 120410282221763) (lf 1153058409375531192) (lf 10805821592)) (node (lf 7315365933) (lf 121510330671253) (lf 3490073) (lf 7315365933)) (node (lf 8120639513) (lf 52232909938719) (lf 3457383) (lf 8120639513))))) (node (node (node (node (lf 1335443) (lf 16711622809) (lf 140202699612367) (lf 3285391)) (node (lf 7969714099905612644488) (lf 97322144410151951708749891) (lf 1071986469458690218) (lf 138552693194836)) (node (lf 15235063971) (lf 129207314768067) (lf 208915598770236) (lf 15235063971)) (node (lf 12685025453) (lf 990910679573102740) (lf 3227941) (lf 12685025453))) (node (node (lf 1695903) (lf 855787295844221098) (lf 811043) (lf 3187075)) (node (lf 120409073868947) (lf 14295867589) (lf 138554371571884) (lf 136354877866086)) (node (lf 6912548903) (lf 15906513101) (lf 140203773386943) (lf 6912548903)) (node (lf 12819226791) (lf 16711885015) (lf 3350935) (lf 12819226791))) (node (node (lf 1220629) (lf 139100906021021) (lf 195720318058532) (lf 102264782405656)) (node (lf 14832378013) (lf 1035945575865442498) (lf 140203773452495) (lf 14832378013)) (node (lf 128105521225897) (lf 14027448519) (lf 3326211) (lf 128105521225897)) (node (lf 3959840787) (lf 122060556427466) (lf 3342673) (lf 3959840787))) (node (node (lf 10256777031044749778962) (lf 139650796044462) (lf 15638257833) (lf 138549740404776)) (node (lf 12819095707) (lf 1044953874766020744) (lf 25233924152) (lf 12819095707)) (node (lf 129205167022243) (lf 5704933395) (lf 3162383) (lf 129205167022243)) (node (lf 3422871575) (lf 6376087639) (lf 3440993) (lf 3422871575)))) (node (node (node (lf 1122313) (lf 33539064487963) (lf 1004422578034032798) (lf 3359091)) (node (lf 1269787) (lf 13624729795) (lf 1941613) (lf 128657222615126)) (node (lf 8338730055520019054755) (lf 1679437) (lf 141304224522429) (lf 8338730055520019054755)) (node (lf 8707709976289488486564) (lf 1540282755446358038) (lf 3178801) (lf 8707709976289488486564))) (node (node (lf 1543675923) (lf 855786745484361882) (lf 7181459523) (lf 3416479)) (node (lf 1286173) (lf 56630687948871) (lf 61030076833839) (lf 136355146301546)) (node (lf 96218610196643) (lf 8707854109071898132676) (lf 140203706269886) (lf 96218610196643)) (node (lf 3288719401) (lf 14564368537) (lf 3522881) (lf 3288719401))) (node (node (lf 117108257235091) (lf 1564735) (lf 1612349146651181094) (lf 128653061865496)) (node (lf 8117414157133615939732) (lf 14564335815) (lf 1076488969238724782) (lf 8117414157133615939732)) (node (lf 1400875) (lf 14966972619) (lf 3482023) (lf 1400875)) (node (lf 12550824099) (lf 122060489179290) (lf 3473749) (lf 12550824099))) (node (node (lf 118208171532435) (lf 4228358201) (lf 61030211084331) (lf 126456320278586)) (node (lf 14966841503) (lf 58829979639883) (lf 141303956185273) (lf 14966841503)) (node (lf 1053944579064422562) (lf 6107586627) (lf 3293455) (lf 1053944579064422562)) (node (lf 1396149973103722518) (lf 6376054863) (lf 3391845) (lf 1396149973103722518)))) (node (node (node (lf 11275534473) (lf 11584834533905444192282) (lf 23623090208) (lf 3252619)) (node (lf 10404368998033204142098) (lf 1613893) (lf 68726792478797) (lf 139652339056726)) (node (lf 1315075283132653602) (lf 7315529805) (lf 139104060407996) (lf 1315075283132653602)) (node (lf 7449468971) (lf 122060287959238) (lf 3424567) (lf 7449468971))) (node (node (lf 3422740499) (lf 8389107771) (lf 15504007331) (lf 3539325)) (node (lf 2214830101) (lf 14430036163) (lf 69826438291503) (lf 2064508)) (node (lf 95668787273890) (lf 6376005711) (lf 17249042680) (lf 95668787273890)) (node (lf 11879694508) (lf 1794139) (lf 3342663) (lf 11879694508))) (node (node (lf 14295441557) (lf 516127) (lf 131407143526599) (lf 139648178307096)) (node (lf 6375612447) (lf 15638077637) (lf 679987) (lf 6375612447)) (node (lf 102816082665643) (lf 16040845519) (lf 3227913) (lf 102816082665643)) (node (lf 12685090965) (lf 139103053766861) (lf 3424599) (lf 12685090965))) (node (node (lf 117658348609682) (lf 1441185969646010416) (lf 131407546245323) (lf 138550948364346)) (node (lf 270361) (lf 12175328519692063703115) (lf 140754200363192) (lf 270361)) (node (lf 4094042157) (lf 186922681647124) (lf 3277077) (lf 4094042157)) (node (lf 991289) (lf 8523603999) (lf 3359079) (lf 991289)))) (node (node (node (lf 1679533) (lf 103916399583387) (lf 1859683) (lf 3449251)) (node (lf 120409073885339) (lf 1459212463857246274) (lf 139104127639725) (lf 138553095848026)) (node (lf 11611218085) (lf 14832738507) (lf 210015244501054) (lf 11611218085)) (node (lf 12819243183) (lf 122060220711062) (lf 3391803) (lf 12819243183))) (node (node (lf 10403111059) (lf 12685107373) (lf 7315677253) (lf 3441023)) (node (lf 10537361557) (lf 15503909063) (lf 131407411994831) (lf 139654889193596)) (node (lf 10920724719606218129416) (lf 6375989319) (lf 3219847) (lf 10920724719606218129416)) (node (lf 483379) (lf 122610379350219) (lf 3342667) (lf 483379))) (node (node (lf 5838675991) (lf 8523341855) (lf 1071984270166769830) (lf 119858042454056)) (node (lf 10805829783) (lf 1044953874766020804) (lf 2039929) (lf 10805829783)) (node (lf 129205167038635) (lf 14027440332) (lf 3244301) (lf 129205167038635)) (node (lf 103366442500244) (lf 995415378645057692) (lf 3440987) (lf 103366442500244))) (node (node (lf 10330428900450345598984) (lf 1597507) (lf 131407411962059) (lf 126458065109076)) (node (lf 10805805208) (lf 129206375243971) (lf 2072701) (lf 10805805208)) (node (lf 11611234469) (lf 120960776315076) (lf 3162395) (lf 11611234469)) (node (lf 8120639529) (lf 69825364451359) (lf 3506535) (lf 8120639529))))) (node (node (node (node (lf 1597587) (lf 136901614182553) (lf 140202699612319) (lf 3309935)) (node (lf 7969822186296669536392) (lf 13356277955) (lf 1071986469458493610) (lf 139652204838996)) (node (lf 11476983971) (lf 981897982156300482) (lf 208915598770236) (lf 11476983971)) (node (lf 12684992677) (lf 1761367) (lf 3309861) (lf 12684992677))) (node (node (lf 1695919) (lf 855787295844221082) (lf 7181492323) (lf 3219847)) (node (lf 837756402579759250) (lf 116561924366530) (lf 1957999) (lf 138553901154406)) (node (lf 6912532515) (lf 14832738501) (lf 140754603065566) (lf 6912532515)) (node (lf 16040452263) (lf 14564384921) (lf 3375425) (lf 16040452263))) (node (node (lf 46731190509587) (lf 16980091053) (lf 1892455) (lf 116558433779736)) (node (lf 12684861589) (lf 14564253893) (lf 140203773452463) (lf 12684861589)) (node (lf 128105521160329) (lf 14966989007) (lf 3350935) (lf 128105521160329)) (node (lf 1532083) (lf 122060556427418) (lf 3375445) (lf 1532083))) (node (node (lf 87421443301523) (lf 139650796044446) (lf 16712016041) (lf 139649252048936)) (node (lf 14966579355) (lf 1044953874766004360) (lf 25233924152) (lf 14966579355)) (node (lf 837765199746654370) (lf 6107619411) (lf 3211535) (lf 837765199746654370)) (node (lf 1396149973103820838) (lf 6376087631) (lf 3490145) (lf 1396149973103820838)))) (node (node (node (lf 17716936713) (lf 94902964506261946789871642) (lf 1144036915530023070) (lf 3391859)) (node (lf 50031738724379) (lf 15235342531) (lf 8389501035) (lf 1753174)) (node (lf 1351717) (lf 5167996997) (lf 140754468831452) (lf 1351717)) (node (lf 1433647) (lf 1540278906820018198) (lf 3309873) (lf 1433647))) (node (node (lf 1812111379) (lf 1548349) (lf 7181459491) (lf 3441021)) (node (lf 2214830107) (lf 1468220762757849154) (lf 69826438324303) (lf 138554169589866)) (node (lf 127004935774371) (lf 1695823) (lf 141304359002361) (lf 127004935774371)) (node (lf 3288703017) (lf 136903762026649) (lf 3547567) (lf 3288703017))) (node (node (lf 10537312403) (lf 516155) (lf 1612345298024710182) (lf 1245208)) (node (lf 1302559) (lf 15638143175) (lf 1144045712696787118) (lf 1302559)) (node (lf 58827831877675) (lf 16040714443) (lf 3514795) (lf 58827831877675)) (node (lf 12550824083) (lf 121510733455565) (lf 3490133) (lf 12550824083))) (node (node (lf 86871620378770) (lf 4228358177) (lf 13355938164705535475786) (lf 128655343566906)) (node (lf 8191210140627843104918) (lf 58829979607107) (lf 141303956054201) (lf 8191210140627843104918)) (node (lf 1417261) (lf 6107586579) (lf 3326223) (lf 1417261)) (node (lf 1515577) (lf 8523604055) (lf 3424613) (lf 1515577)))) (node (node (node (lf 147339658756124) (lf 105016045559979) (lf 193520355377184) (lf 3375481)) (node (lf 120407194837147) (lf 46734412128323) (lf 8389501005) (lf 126458467762266)) (node (lf 95119098552483) (lf 7315497029) (lf 2089087) (lf 95119098552483)) (node (lf 4228243495) (lf 122060287959190) (lf 3473719) (lf 4228243495))) (node (node (lf 10134659219) (lf 8389107757) (lf 15772442819) (lf 3359103)) (node (lf 4093911069) (lf 15503777987) (lf 13503584176538449985582) (lf 2080894)) (node (lf 126455112851618) (lf 7449747535) (lf 3162371) (lf 126455112851618)) (node (lf 11879694504) (lf 1558297154224275530) (lf 3195211) (lf 11879694504))) (node (node (lf 14295474325) (lf 1040447) (lf 1071984270166999238) (lf 102265856147496)) (node (lf 2080595991) (lf 15638143173) (lf 203416228479026) (lf 2080595991)) (node (lf 129204361732267) (lf 8781650092566125297862) (lf 3293449) (lf 129204361732267)) (node (lf 12416491669) (lf 139103053766813) (lf 3490135) (lf 12416491669))) (node (node (lf 1253401) (lf 1441185969646010400) (lf 130307900334283) (lf 139650460008506)) (node (lf 88521290514584) (lf 120410416455883) (lf 140754200232120) (lf 88521290514584)) (node (lf 7315267629) (lf 121510599237829) (lf 3162391) (lf 7315267629)) (node (lf 3825541145) (lf 52232909938767) (lf 3408231) (lf 3825541145)))) (node (node (node (lf 13691617436) (lf 105015911276699) (lf 843875) (lf 3473785)) (node (lf 102815008776339) (lf 13758931139) (lf 138554371817676) (lf 139652607492186)) (node (lf 94569275629730) (lf 15906480331) (lf 1720444884026638398) (lf 94569275629730)) (node (lf 11745452199) (lf 14564384981) (lf 3440955) (lf 11745452199))) (node (node (lf 12013723795) (lf 12685107357) (lf 195720318304324) (lf 3506559)) (node (lf 12684861595) (lf 127007486173379) (lf 131407411994799) (lf 12684861595)) (node (lf 128104447402149) (lf 7449731143) (lf 3227907) (lf 128104447402149)) (node (lf 417827) (lf 122610379350171) (lf 3211601) (lf 417827))) (node (node (lf 47830836371475) (lf 140200551866543) (lf 1071983720075411622) (lf 126455112319016)) (node (lf 12819112095) (lf 972891882010476680) (lf 3080313) (lf 12819112095)) (node (lf 102816082649251) (lf 5839167571) (lf 3260685) (lf 102816082649251)) (node (lf 101167016476820) (lf 1135028616763637916) (lf 3318163) (lf 101167016476820))) (node (node (lf 101715094462601) (lf 4765294659) (lf 131407411962027) (lf 128657088397396)) (node (lf 1335331) (lf 129207314784459) (lf 25502392428) (lf 1335331)) (node (lf 12684992683) (lf 120960776315028) (lf 3195163) (lf 12684992683)) (node (lf 8120639513) (lf 122610245099727) (lf 3359083) (lf 8120639513))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x139a35fc1ef03b5 0x1541c044e783ea 0xa2c14484828d83 0x183431c86168d87) (w 0x18ba362c4d709c2 0x1b2627f86c78a96 0x159a365c5670041 0xc010853b0c4e)) (q (w 0x1b3e09381290d9b 0xacc368c3010525 0x1b4e15e83948567 0xf1236ac25b0a35) (w 0x1b6618186d7880a 0x1b6e24e849b003d 0x154c36ec61709bd 0x1b8631c85908dbf))) (q (q (w 0x1b8e27281e70c2e 0x5c29b86250ab1 0xc1424446e58006 0x14dc00146e7886e) (w 0x5c29e855a8a6f 0x14aa2b3c5670ab7 0xc7c00f46e98a5e 0x1bae242848b0316)) (q (w 0x7a376c2450db5 0x10c426d46ef87aa 0x1bce23c84da8de3 0x7a237ac12503cd) (w 0x15342f846f780ba 0x1bee05283c68df3 0x1bf6130840b0a59 0x17ea37fc04506e9)))) (q (q (q (w 0x1c062cb85fb8c16 0x1c0e03180610d9d 0x1c162f6862d0c31 0x143a383c1550451) (w 0xc7c1e54709863e 0x1c360d480288e17 0x11ba2ffc6390bfd 0x122a387c421091e)) (q (w 0xd4c014471182ca 0xd4c3864713898e 0x1c561d083968e1b 0x14f429d84230005) (w 0x14f618e87088847 0x1102384c05106fd 0xc9c00f4717883e 0x1c6e31c85f48e33))) (q (q (w 0x18f238ec39f0731 0x1c862ea871f8c3a 0xab41c583410895 0x166e2a9859a8e47) (w 0x18da392c4010739 0x1ca630b87278c72 0x1722395c20309f1 0x153c2e7472d8c5a)) (q (w 0x173e39484e28a9f 0xe72394c61909c5 0xf8c1cb472f8806 0x1cce1f4851c8e63) (w 0x140a39ac3a109f1 0x18aa39bc5490c56 0x140c30c87398c5a 0xc0c1e6473b89d2))))) (q (q (q (q (w 0x15342c5473d87fe 0x1cfe11a85028b17 0x14723a0c241044d 0x15fa3a1c5530c6e) (w 0x71c113457f8c4e 0x1d1e233872a8e8b 0x186a2bec6250af9 0x18e42d347498a96)) (q (w 0x146a2c8c5910b4f 0xe843a3471f8e3e 0x15ee2f4857a8e97 0x14622f6c62d0bd9) (w 0xcdc28c45cf8b9e 0x1d3e2a585e48e9b 0x17823a8c1a50051 0x1b7c31b47538e4e))) (q (q (w 0x149a3aac51b0dbf 0xfbc28e4757898a 0x1d6e20f844e8eb3 0x10523aec41f0895) (w 0x1b1c2e5475f87ca 0x1d8620e84da8d8f 0x17aa3b1c46709e9 0x12cc28c47658e4e)) (q (w 0x1da6052822c8ecf 0x17262e4862d0bc5 0xee23b5c0a50799 0x15ba3b6c36707ca) (w 0x7822a3c0210a8e 0xcd43a6456f86f6 0x8141d884f88e9b 0x1dc61d884f68edf)))) (q (q (q (w 0x17523b9c6390ba1 0x95c28e45d58c3a 0x13e23bbc3ef0eeb 0x1c9c31447798752) (w 0x115a3bec4ff0ef7 0x17c4221477f8862 0x13da2a6c5cd0a9a 0x95c28d45f1840a)) (q (w 0x1e0e39686188f03 0x117a3c2c25b0eb1 0x137a3c3c41d0242 0x137a3c4c5490c32) (w 0xaec22b478b8e0a 0x1bbe1eb86ee8f1b 0x116a3c7c327054d 0xfc03747918266))) (q (q (w 0xa2418d82a68f27 0xbbc17586e48f2b 0xee41db808f0122 0x18aa047c14f02a2) (w 0x53e27f80918f12 0x1e2621f86c90bdd 0x1e5e310854f06e9 0x18ac3ccc48f09fd)) (q (w 0x14e429b479b8a92 0x14e6364861a8a6f 0x1e22acc559002d 0x3d403e46c981ea) (w 0x1e7e02d839c8f3b 0x1e023d0c37903c1 0x1741c747a38952 0x5e40b982748f4b)))))) (q (q (q (q (q (w 0x159e2b3802082e7 0x135a29dc6270a75 0xa4426d47a7837a 0x1ea624785008523) (w 0x1084248829b087d 0x93c2d582768f57 0x3d4274861b0a96 0x1ebe12781e88f5b)) (q (w 0x12a422647b180ba 0x1b2602e86c88f67 0xd7c1ba86c70a0d 0x1b1e1f785188a0f) (w 0x18bc2a585ef0881 0x1ede092844c8f6b 0x18dc2a985eb0881 0x15462a885ac8f73))) (q (q (w 0x1c2d6c43b09b5 0x7fc27247bb800a 0x1efe07a82768f7b 0x94439947c184a2) (w 0x1f1618483cc8f87 0x1102362c35f0d89 0xd7c1ba478b8f16 0x1f2610184f48f8f)) (q (w 0x136a3e5c2a905c1 0xf9420947cd820a 0x1f461af83728f9f 0xe323e9c10b09b5) (w 0x1dcc30b47d580ba 0x1f6607a84148faf 0x17442a985e10829 0x1f6e02e80f5071a)))) (q (q (q (w 0x138c20a874f0c35 0x183a30dc1ff01ea 0x10ea3a7c5d30c5a 0x135a3eec005000e) (w 0x16623efc5530c1a 0x1dd22ccc5d70bd2 0x139231bc5530c6e 0x18742fc44e58f2e)) (q (w 0x16523f1c63d0fc3 0x1f9631e85958c3a 0x14623f3c3a509f1 0x152e2fc854b0c7a) (w 0x8b23f4c3a90be1 0x15410447eb88fe 0x9be13784148fdb 0x1c423f7c05103c1))) (q (q (w 0x14c427947118872 0x140c39c85e28fe3 0x14c427b47f3882a 0x14e629c84e08feb) (w 0x18a23fbc77b0a05 0x18ac27f471b8e36 0x18a427f45498a92 0x154e2fa848f0aa6)) (q (w 0x8922f8c3ab0be1 0x71c26d45f5838e 0x1c05287c48c57 0x179e2f485e68ff3) (w 0x13a23a9c7530829 0x9c620a875904e2 0x79a2b4c5690041 0x136a3fdc1e90e06))))) (q (q (q (q (w 0x1e0c1b947fd8396 0x118427c478389be 0x200623084f28fff 0x29a401c1c909b5) (w 0xf43e248058082 0xaa43cf4807800e 0x1d5612b87548f3f 0x1b4a05bc0b70829)) (q (w 0x12041e64809873e 0x17be30e85ee9017 0x149a2e5c61d0b95 0x1c040f3480d8a5e) (w 0x15362a683728e03 0xc22407c5350a4d 0x18942b248118512 0x1e9c3a787d48acb))) (q (q (w 0x107c21086a08e9f 0x204e1d0837e8d43 0x1c0609287010895 0x183631c860d0f4d) (w 0x79a307c60f09ad 0x20560de87a7849e 0x8d4337481783e2 0x1064199838a9033)) (q (w 0xf6400f433387da 0x1c7c2fc481b87b6 0x179405b85028bf3 0x169c2e8471f8c5e) (w 0x7cc07a87d504ee 0x99c01182648b4f 0x3a4076871484cb 0x2fc29e801e84cf)))) (q (q (q (w 0x17461e383c50316 0x128a40ec3d10a26 0x128240fc01b0032 0x1baa24fc49f003a) (w 0x12861168225017e 0x19ea410c41f0899 0x2ec07b482386ce 0x100429640bb81b6)) (q (w 0x3de15a839481b7 0x14b2412c1650449 0x5f411248278976 0x4c1d880889053) (w 0x20b626a87d49057 0x16ca417c1630449 0x14ec00145b38bbe 0xfe41b3838a8a77))) (q (q (w 0x5c2ef85609063 0x20ce218845e8ac3 0x97612e83f50a39 0x20d60cd819903cd) (w 0x5a241bc3e30a55 0x159401048398302 0x20ee0ae82248acb 0x180241ec0e7044d)) (q (w 0x11ec1e546018c5a 0x2106009808a907f 0x120a301c60b0c05 0x182e1818431097a) (w 0x2042421c3030789 0x10d43c848118636 0x1d060e387408f23 0x1eea415c2071055))))))) (q (q (q (q (q (q (w 0x14fc00140418082 0x15062a080028a7f 0xa2a1c5430005 0x157c00b40038a8a) (w 0x15762ae80168a8b 0x8200bc563002d 0x15b4010455f8ad6 0xa162d882848043)) (q (w 0x135a2b1c61309ad 0x17a42eb44d78c22 0xa162f482848ad7 0x17622b6c5af0b41) (w 0x18b42ce45a18c72 0x16be31685da8b3b 0x135a2d8c62d0c1d 0x18942bb44d78c3a))) (q (q (w 0x16de31385b68aef 0x15ca2aac6150aa9 0x18542bc45738c2a 0x161630a85848af3) (w 0x16ea29fc6150a7d 0x18142e145bb8c0a 0x150630285408b87 0x157a2a2c6050a89)) (q (w 0x177c2ab455f8c0a 0x150e2ef85428aaf 0xa010c5df0041 0x169400b40038b4a) (w 0x16960898716802f 0x175e24181810915 0x1ffa2ecc3050525 0x61c08f45db8756)))) (q (q (q (w 0x1442efc1df03ba 0xf4c2eb801e8bd3 0x175c2524605877a 0xb3c22f460f8906) (w 0x72c2f4461188b2 0xa8c30745e9800a 0xf3c30242a38512 0xe04064837c8c0b)) (q (w 0x184e05383ca8c1f 0x18560f881f30c85 0x72426d810503b5 0x189621984568c3b) (w 0x136a313c2a105bd 0x10e4401462d886e 0x1eee01184108c73 0x1472422c35509a2))) (q (q (w 0x123c355484784b6 0x212e210843e9093 0x1ac2426c48f087d 0x39c053484f9096) (w 0x213c24786b090a3 0x1ece21387b2909f 0x1ca429c3510589 0x175c0b3485581d6)) (q (w 0x9c1a688578916 0x216e099845e90b3 0x7ee0fd81f90c85 0xe62250c1650941) (w 0xb9242ec00b051e 0x121a42fc34706a2 0x6f40f3486182ae 0x1a541f2869e90c7))))) (q (q (q (q (w 0xfa41f786888d3f 0xf9433c469f8d3e 0x107c34548658cf6 0x186420f85b090cf) (w 0x21ae14d837290d3 0xce415880030b69 0xac62d8863a8007 0xa19cc5790ad1)) (q (w 0x24a001c41f084a 0x2be0688033015e 0x108433e84bb0cfd 0x12ec3374579883e) (w 0x21b620f84210cda 0x1572437c3ab1001 0x6f415845738ae6 0x21ce2a0857490e3))) (q (q (w 0x110436584910ab5 0x21d612d81e88923 0x167c2ee808f0421 0x167e09287b2811f) (w 0x14da2eec3a109e5 0xdfa43bc36306ca 0x21ee1e888798756 0x14f41e5803910a1)) (q (w 0x207443d80c7003e 0xf44289850f0316 0x21f61a68810903b 0x143a43fc6db0a21) (w 0x12422e8c5130ba2 0x1052248c4210962 0x174321488181e6 0x221607882769107)))) (q (q (q (w 0x1212443c35f0719 0x135a444c43902b6 0xb9a216c363085a 0xe94400488b874a) (w 0x1d363a684129003 0x7a441a833900c9 0xd8c14b83728673 0x20d61af8694852f)) (q (w 0x7a428e805b0e61 0x59a398c5930c76 0xa5c2ac488d820e 0xa5e2b285690a7e) (w 0x108a443c3ef110d 0xfcc3a64423884a 0xb41b5838c8e9b 0x18cc2f38414911f))) (q (q (w 0x35c01980949123 0x35e062808a8067 0x1cfa449c2350f7d 0x49437148958e72) (w 0x94612888928dc7 0x169243ac1bd10e9 0x39c1e545a58932 0x226621c84da912f)) (q (w 0x135a44bc8970789 0xe94369489b883e 0x227628583c48da7 0xe2a3ffc3b10ffd) (w 0x2286154889f86be 0x164a1b4c3690715 0xf441bf48a38e72 0x229e1d1837e914b)))))) (q (q (q (q (q (w 0xdf2032c02d00c9 0x6b436548a9873e 0x218a455c55b01e2 0x3d413c48ad824a) (w 0x5e00b85c4915f 0x18d22b1c6f90ac5 0x16841db456d8ada 0xd841dc45c58c52)) (q (w 0x22ce15288a89163 0x7aa42bc4d910ad 0x2a45ac1e9032e 0x22e621988b7886a) (w 0xe5245dc0e300dd 0x158c21f48bd8742 0xa76187829c8ac7 0x1d1411581a11071))) (q (q (w 0x89c0bf822c917f 0x230e2d885929183 0x1c62462c2870589 0x144428782470492) (w 0x91c124801e8e33 0xaac15686cc918f 0x232602a81dc8d9b 0x232e24c82370a11)) (q (w 0x98a466c2050ee1 0xd341e548cf81ca 0x234e3ef862891a3 0x98a46ac46709f1) (w 0x12ec29448d7804e 0x17262e4841491b3 0x22c04380dd01f1 0x3761fc8774810f)))) (q (q (q (w 0x9dc2d587490f79 0x39c11445ab81ea 0x10f41b947bd81da 0x1ce427f872d0b62) (w 0x237612b81e691b7 0x140246fc3d10705 0x3c420a48e1846a 0x23961d3839691c7)) (q (w 0x1f1a473c0b90f8d 0x239e4738277016a 0xbc2474c0630719 0x125c27f42f18502) (w 0x168e2a285a291d7 0x138c3ebc7d7071d 0x23be257856491db 0x1f52478c13508bd))) (q (q (w 0xa6429f48f387ca 0x58c12f822c91eb 0x23e60d4826a91ef 0x117247dc33d0895) (w 0x97c11248fd8262 0x240631e877691ff 0x16a2481c36106e9 0x9040f047378e6e)) (q (w 0x241e39b8276920b 0xcd620d833506b5 0x24260e083650b61 0x1472485c7390b51) (w 0x14b2069c0d301aa 0x120a06ac4c1080a 0x243e1e2890d86aa 0x24461b383e50719))))) (q (q (q (q (w 0x159a489c3f90a39 0xfe41c6491584b2 0x8e4281491786ce 0x185c39387329233) (w 0x17403c491b89be 0x44c08886e480f3 0xe3c19e838c8223 0xcf61ae82de8227)) (q (w 0x7740f08203023d 0x10c425d845e8dcb 0x247e06080a8923b 0x29a490c17d02cd) (w 0x7fc2d54923817e 0x6d60c281b48b57 0x1462492c31b060d 0x15c1bf43f987f2))) (q (q (w 0x32c0608228924f 0xda613f83689253 0x22b634588ad0cd5 0x7a4092805d0c95) (w 0x1602495c8ad03ce 0xf1a179c2f30b76 0x15c05445bb91a2 0x6fc29f48d180a2)) (q (w 0x4c422c492d9212 0x1b6c1248512925f 0x24c0e185b09263 0x1b2c2c0853f0846) (w 0x2c40cd855f0ad2 0x147419d80d9005e 0x3662d783b71162 0x7a19dc1c71191)))) (q (q (q (w 0xdf2211c32b0196 0x81400a49338742 0x130c29649358406 0x24e62a38608926f) (w 0x8fe11e823f003d 0x122249dc1c703b6 0x9042fa493d82ca 0xa3c14684828beb)) (q (w 0x1541bf493f858a 0x22401b80749283 0xac4489408b8116 0x13541ba42b186ce) (w 0x251605283ca9287 0xe5a4a3c28b054d 0x1441c1440f881e 0x252e2df835a9293))) (q (q (w 0x5e05a801706b5 0x8aa05ac48f0881 0x1c14221494d814a 0x1143e3494f89be) (w 0x254e14782c492a3 0x1bda4aac3050789 0xd7c3c1495784ae 0x256e0fa81ec92b3)) (q (w 0x1d1a4aec5490ba5 0x1754480495f8756 0x119c1d2872a9203 0x25861d487468e57) (w 0x15924b1c3e90ee9 0x17e42264965835a 0x17e612b841f024a 0x14720fec1fd09c1)))))))) (q (q (q (q (q (q (q (w 0x5d40d8496784b2 0x5dc0bd827a82eb 0x25a6087878a82ef 0x12d428d81971041) (w 0x10940808440832f 0x10960e386f08203 0xb9a3b1c2030ec5 0x154420496b88ce)) (q (w 0x782420c201075a 0x47c0f0496d80aa 0x25c61d6837e92df 0x145211dc5a30475) (w 0x40c08f45a38482 0x25d6084813492e7 0x25de02a820103bd 0xe2a4bcc72d0fa1))) (q (q (w 0x1e34014497b87da 0xb8c1a282e68f1b 0x22ee01e88ba868b 0x2232490c1031241) (w 0xa0414e488d833e 0x24f621c893c853b 0x216242dc43510b5 0xa0c001485986aa)) (q (w 0xa0e14582a28007 0x132a151c4d31259 0x7a264c4c9004e 0x7cc4ab44cb817a) (w 0x24b60d3802889a7 0xa9a4abc0e90e19 0x25f617182e50642 0x1332381c7030719)))) (q (q (q (w 0x1304293497f8352 0xc9c1f049818812 0x1e541e683c50182 0xd0c18c835c9307) (w 0x30419183e08633 0xd0e18c83cd078a 0x224a4c2c41f087d 0x149a4c3c1f3049e)) (q (w 0x29a4abc52b12ae 0x641f04989807a 0xf1406080a69317 0x3a4131498d879a) (w 0x234e46984fe931f 0xc74184499186be 0x2136210884c9327 0x23824cac4a90bf1))) (q (q (w 0x1dec42349978e72 0x1dee3bd88e09333 0x18de27f86370c51 0x524cdc0670015) (w 0x3a402141438286 0x267e00983b2933b 0x45244ac8950c31 0x137a4d0c125024e)) (q (w 0x21cc024486990d2 0x268e07283c690e7 0x8aa4d2c2b90729 0x3b44d149a7813a) (w 0x262607189889347 0xc1a4d4c4c70a59 0x143a4d5c34b051a 0x231c43f49319262))))) (q (q (q (q (w 0x26be1ea83d7135b 0x26c621c81a102cd 0x93c4d9c1f50ff5 0x120c4d88486936b) (w 0x120c0d181669363 0x69c09a49b78912 0x20f6076883c9373 0x97c11281a30a59)) (q (w 0x26f601b806e9377 0x3044c449bf872e 0xf3439283c51383 0x1ba4e2c34f1387) (w 0x271e1ca839d074e 0x524e4c6db0909 0x118417082dd0762 0x62c0c481e29397))) (q (q (w 0x273e065824a939b 0x23240ef89d1830e 0x7d444a84e093a7 0x27561c98854912b) (w 0xe0a4ebc2570d6d 0xa24ecc3290656 0x277620289db880e 0x14444efc18903c1)) (q (w 0x108405a49e1918e 0x274e02a89d2816b 0xe02062c0c506fd 0xf3c00f49e38746) (w 0xaec22e49e587a6 0x894072891e93cf 0x1344b8491f8456 0x90c0ac822492e3)))) (q (q (q (w 0x27a6054801f01ca 0x19f432f88410c95 0x76c3f681e08cbf 0xbae17585669083) (w 0x9161228243003d 0x89411582610151 0x8ac07280a893d7 0x27be263852893db)) (q (w 0x76a0b0c1610051 0x152c3d949f18232 0xf64463454b8952 0x20ea3d9c5110a1e) (w 0xbfc00f483b8486 0x27ce1e383c5013a 0x24cc0638329003d 0xd8427249f59026))) (q (q (w 0x6dc24f818c93ef 0x9400f80a90606 0x179c13849f9804e 0x18a431987490e4e) (w 0x1d62138c3ef0c5e 0xfbc13682730ea6 0x179c137875884db 0x138c30b86210e4e)) (q (w 0xfbc138850304da 0x9be02981dc84db 0x9c61af87d709bd 0x2a139c4b111dd) (w 0x32402c47d78866 0x8d439b889291df 0x27ee29a852a8e6f 0x12f625f84bd0051)))))) (q (q (q (q (q (w 0x4f60b981af0279 0x279a0d7c5c906e9 0x42c41c45c9898a 0x26961cf89a49073) (w 0x84a2bec57d0125 0x1e54170456d8ada 0x27f60d2813493cf 0x78a4ffc05513c5)) (q (w 0xc9c40d88c7023a 0xe8c4ff805506fe 0xe8e1d189409403 0xf2a501c4d903bd) (w 0x2412502c5bb1022 0x12b42264905838e 0x10842b141238246 0x38c01e8074940f))) (q (q (w 0x269e11f89a680eb 0x24ec00f81450319 0x16ec1528221013a 0x149a504c1191306) (w 0x14d420283c5069e 0x283621a84da9417 0x283e1e482190a29 0x283c17b82450a29)) (q (w 0x41423389f8941f 0x2741e284db05ee 0x142dd82210432 0x10145078a0b039a) (w 0x1be428e884e93f3 0x17362e385cd0e4e 0x143a505c421129d 0x1d9421f4a0f8a66)))) (q (q (q (w 0x1aac2108a118a3a 0x9341f188490d6e 0xa5449e83c50d6a 0x16ec10c851513f2) (w 0x283450484689427 0x284c1e18515039a 0xd5a504c5bb0432 0x1a1a509c93d0992)) (q (w 0x173450886950fa2 0x1a841f18849049a 0x17342d186b48b9b 0xb242308a1307fe) (w 0xa9c3ca8321127a 0x28244fc8009052a 0x1a8c2a586aa8b9b 0x6dc0c6454b8d6e))) (q (q (w 0xfbc34749f9804e 0xfbc3494a118d6e 0x1f344fc4a138d7a 0x27e610181da8f9b) (w 0x7a4f8c20313e1 0x88423382a50f9a 0x17342dd8219013a 0x1a1a2e6c1cd1412)) (q (w 0x213a3e6c6bb0f06 0x1aec35e84df0e0a 0x9a420283c8909f 0xa9c3ca801b014e) (w 0x9c0128009000a 0xb241ca4a098b9a 0xd7c3344a1585ae 0x109c33e4a178cd6))))) (q (q (q (q (w 0xd7c347467f8cfe 0x109c2264a198d02 0x117c08484da889b 0x1ad4424843e9437) (w 0xdfa50fc5ed143b 0x29c05e8a2185ae 0x9400285bb1447 0x4322e6ca090b9a)) (q (w 0x2f405341198232 0x184e00286129413 0xf2607680e50791 0x6f42b146138c26) (w 0x1e5400d8612944b 0x1212309c009054e 0x1472513c1a90342 0x1f8c2cf4a299422))) (q (q (w 0x1ac450586ba9457 0x1d2426f86b28d77 0x43c35d851d0c7a 0x7342308435021a) (w 0x1ad235dc15f07c6 0x17bc50e4a0b9092 0x1a8435b851d0c7a 0x1aec2d183e3143b)) (q (w 0x3b4014875104be 0xa543ca893d078a 0x184e30985cd049a 0x97c35dc2610051) (w 0x145118a04945b 0x289a511c0230c26 0xa45118a2f8872 0x2832511c5cd1346)))) (q (q (q (w 0x13b430e4a31839a 0x7c08d818c9467 0x2740ce81a1054a 0x268c0148a050432) (w 0x28bc51185cd0c26 0x17362e689a30052 0x92e00d801d0495 0x25ba309c8490a01)) (q (w 0x2c00e824b0072 0x119426c8433128e 0x18624b7c2c908be 0x1acc50fc4df143e) (w 0x25bc517c6a11447 0x18c4470496f852a 0x10fc2b186f9142e 0x2a2b1c4db0376))) (q (q (w 0x212402085630516 0x118435a86a1052a 0x6940d4840112de 0x28d614584da92df) (w 0xf2c1e2896f04c9 0xe4504496f8f2a 0x25be2e6896e9413 0x145251bc5230a1d)) (q (w 0x10441cc8989017e 0x28dc16b80270592 0x1e541e5896f078a 0x248c28a496f8046) (w 0x1ab43cc86b8946f 0x18ec3a4873909be 0xf8c427851d0c7a 0x1e5436b8028909f))))))) (q (q (q (q (q (q (w 0x25bc3ca83c904d2 0x87c51a800a84d3 0x17341e5896f814a 0x9a61348a358f2a) (w 0x2882478c46311e1 0x28140728a219412 0x8040ee426984d2 0x1abc25486a69473)) (q (w 0x28f6028800a9477 0x2a51fc2d71149 0x25bc5024a418512 0x1b12134c2690b9a) (w 0x1f54322496f884e 0x196a521ca170cd6 0x167c33248ad915a 0x842522c6af0d4e))) (q (q (w 0x72c3f7446d88da 0xa41a689448fdf 0x1bec52083c4948f 0x6a443089b09483) (w 0x251c00e89b09493 0xa41e2885906aa 0xf263ca83c91492 0x1b0c00582d70e11)) (q (w 0x173413483c90352 0x1c2651083c68793 0xf264d183c904c5 0x2a421c8430051) (w 0xf224d8c1a90d86 0x25540054a21946a 0x173413483c90df6 0x292e37d800a946b)))) (q (q (q (w 0xdfc4de871d0821 0x26c416b82c912e2 0x9a42e6802704be 0x28d451089a30792) (w 0x26c6202802884d3 0x1734526c2a10015 0xf2451a8269148e 0x782134ca211346)) (q (w 0x39405343c9847e 0xd7c51245cd8182 0x158c33a86850d26 0x1d4422f86a11416) (w 0x3b42928401080a 0x158e00385cd079a 0x1e22510ca0b0f11 0xf323c4ca0b0d42))) (q (q (w 0x1e3c0038a258b9a 0x291e1348a358f2a 0x213c23087890d69 0x93414a8563148e) (w 0x251c3c782c90f2a 0x1a422b1c269064e 0x1e2626f86830fa2 0x99429188c70a21)) (q (w 0x1c2e68563079a 0x9a419387950f1e 0x10423085348ac7 0x20441e680a70a4e) (w 0xf4c01380230352 0x213e134856307a2 0x9407288110799 0x293e02080a6948f))))) (q (q (q (q (w 0x213e523884f04c5 0x294620e845f0d41 0x294414a8a210d69 0x149420282c90ea2) (w 0x158c1e8884f01da 0x26241e6456384d2 0x158c132439b8736 0x60c0c281e08ac7)) (q (w 0x6162f4800a8307 0x2a2f4c0430015 0x28863fe884f8c72 0x98c07283cd08fa) (w 0x14d42938a538352 0x13b40c24a5587a2 0x294c4f288890a4e 0x28d41508a5508ce))) (q (q (w 0x61613282690ac6 0xef452480ed04c5 0x6162b18269030a 0x158e06480cb03c1) (w 0x28d60e481cb0015 0x289600383051449 0x1620fcc1f90dc5 0x1b1c33546e38396)) (q (w 0x120c1aa84d08d8f 0x3a40144a53877a 0x295e3c7826894ab 0xe521e4c1c70791) (w 0x2940054a598802 0x5f408d822b14b7 0x27940e3823f0792 0x136421c85e894bb)))) (q (q (q (w 0x73c0e6800a94bf 0x291a531c4db14c3 0x29740c24a4781da 0x9a452b832706f6) (w 0x295e0ae848884d3 0x1a0434789590d65 0x632532ca5914bb 0x2a533c1a1033a)) (q (w 0xa2c315476b8ed6 0x6160c2826914d3 0x9a635184a90d55 0x29ae28187991031) (w 0x5ac0d5845309b5 0xf2c00d8a4e82d7 0x293e012881088a7 0x1e3a536c3c50e12))) (q (q (w 0x10842214a6f87a2 0x2136426866e94e3 0x1a9c35784a90da9 0x96c42644a98cea) (w 0xf14536879484b7 0x29ce0208850909b 0x39c5044a758796 0x29e650288a514ef)) (q (w 0xe453dc8890015 0x78253ec3c70996 0x29dc1e5417f82fe 0x29ec00f4a7f878a) (w 0x122253dc0970142 0x1212540c43902b6 0x231a541c43902c2 0x14d42944a85854a)))))) (q (q (q (q (q (w 0x281453b837e950f 0x7245064a6d94da 0x2c20e87fc94ef 0xa542348a771446) (w 0x2a262328a2e9447 0x288a12dc76504b5 0x26da3b2c2951512 0x74244889702c2)) (q (w 0x182c3c782a70f2a 0x55c44649b78862 0xa425e848508be 0x10c430583950806) (w 0x12140cf8028897b 0x23642038521123a 0x2882511c4310c16 0x1ff40054a898862))) (q (q (w 0x2a3654484689517 0x1d92511ca23104d 0x6144fd4a8d951a 0x2a46050800a951f) (w 0x140c33a87ad0ca5 0x80427386190e72 0x7840ef822f03de 0x8c26847ad823a)) (q (w 0xc0c1bf870914fa 0x45c0864a7d878a 0x279451a87ac822f 0xa9416b8a7d06f6) (w 0x119454786b31306 0x21823d6c765151a 0x130c5434a7d8986 0x1eb43b2818513ba)))) (q (q (q (w 0x121c01381668ecb 0x141cc88450822 0xf2c44b898910a2 0xa9c3ca801b003a) (w 0x211c33841678f1e 0x185c39386b7151b 0x1d943598a8f89be 0x12223b2c7ad07c6)) (q (w 0x5aa3d6c4830346 0x131c40281b910b6 0xa400d801d08ca 0x29fc51f82c9054e) (w 0x61420288110796 0x5ae3b28a6f109a 0x5ac3b28a6f141d 0xa9c3ca845282d7))) (q (q (w 0x21340b582d714f2 0x177a0b5c76514de 0x288c20844538412 0x1c2416b82c9097a) (w 0x29bc0c2860b136e 0x83a25ec16b0eca 0x167452181bd049e 0x137c30b87730c32)) (q (w 0xd7c12785a68c17 0x19cc34886830ca2 0x8bc07c80850c16 0x130c2438515029a) (w 0x23420284010052 0x29fc4c483e302ce 0x1e5400d83c50796 0x2a2d3ca6f054e))))) (q (q (q (q (w 0x2a1428a460b806e 0xb5c16c82c90b4e 0x5ac3b28a6f097a 0xb66463851482d7) (w 0x225c012881105fe 0x5ae3b28a6f02d6 0x22b225ec1bd0b61 0x7a2d3c66b049e)) (q (w 0x1f543264765812e 0x1f54325485b8d1a 0x101440849b78d16 0x2432507c3c70796) (w 0xc0c487490d8606 0x1b1e36a86c6921f 0x1f3441ac8350d0d 0x288e12786768f9b))) (q (q (w 0x12a251fc03d0015 0x19c2254ca450fc6 0x49440b47e38e7e 0x26664cc873e902f) (w 0x25e640b89790b25 0x290e1e588971009 0x7840ed820500b1 0x15361af854c948b)) (q (w 0x198440b88a30e7d 0x1ad423386710d46 0x1e3c28748a382d6 0x2a160b5852f103a) (w 0x5ac54284611145 0x20440128a089147 0x29ca542ca7f140a 0x228c1e283cb02ce)))) (q (q (q (w 0x6c16487950f1e 0x5ac23082d7054e 0x29ce1f18a1482cf 0x18ec549c7390fc5) (w 0x284454ac6b70eea 0x228c35a8a9514e6 0x1eee01387ba94e7 0xc6c0b38a7f1149)) (q (w 0x143c2758515118e 0x59e0b58a7314de 0x5ae24187ad09a1 0x1a2c32d89950d19) (w 0x159e0cb856689a3 0xa54005893d145d 0x59c2d18795128a 0x2654518800a932b))) (q (q (w 0x26560b38795128a 0x71c11281031489 0x18c430986b4945f 0x1a84505843f0df2) (w 0x2c49e8a2f045e 0xa9c00d899508c2 0x1e544a285a3052a 0x1e3e3c78167030a)) (q (w 0x7c11281590015 0x1440e382a5047e 0x1e3c0c2837f00ae 0xf224cac2d702ce) (w 0xdec4f2823f1052 0x71c3c78995064e 0x8b23c7c167030a 0x4fc0d5482982ca))))))))) (q (q (q (q (q (q (q (q (w 0x26560e784da827f 0x7a517c0a30459 0xf141e3831b013a 0x29ce134851894df) (w 0x20a254ac12d0355 0x7344124829839a 0x2a5e1118488904b 0x225c48787ad0051)) (q (w 0x55409f818c921f 0x2a6611f8224827f 0x117a534ca690f1d 0x206254dc19f0346) (w 0x17b439c85011096 0x282c35984df0c32 0xa2c48782950d6a 0x212e3c7828914d2))) (q (q (w 0x212c1e58897146d 0x1e3c144800714d2 0x1abe21086ae9097 0x281e3558a19140d) (w 0x17bc50586a1087d 0x1adc14a8a730c7a 0xa2c143800911e2 0x2a761aa84ce946f)) (q (w 0x2a7e1ff84030051 0x2874254825b14e5 0xa5423384610d6e 0xa24145890f1096) (w 0x96e53483e30f1e 0x282c0f081bb140d 0x641508467023e 0x100453f88511246)))) (q (q (q (w 0x29a412d8a0f080e 0x212c0048007052a 0x1e3c144828b121e 0x136c10d892284b7) (w 0x12a628a83cb112e 0xa2c254825b0789 0x96e3c780070512 0x12a60e681590459)) (q (w 0x1e22425c2a10f1d 0x146431e85cb0e92 0x1e2620383e30f9a 0x1e223e6c5330e31) (w 0x129c54f80291096 0xa54361890d0f5a 0x1e3c145825b077a 0x1e260e388c08d87))) (q (q (w 0x282c35a814f0d65 0x243630d86528f1f 0x1c1a361c6c30f1d 0xa5452e47078486) (w 0xf8c547478f9096 0x1bbc54f87070d66 0x61412d83bf0d86 0x2a361c78f0802)) (q (w 0x59c25488c1039e 0x59e12d83bf030a 0x12a612d89e50542 0x11844228a53146d) (w 0x1eec25482a7128e 0x1b0c12d83e3064e 0x1a042a684d08f1f 0x25e433b44d18d42))))) (q (q (q (q (w 0x134434a86870cce 0x231c0c6810f0d46 0x294c3a0816d036e 0x24145846708c2) (w 0x1bbc1e881670f76 0xc9c0c282950f1e 0x59e361825b077e 0xefc3c482a11145)) (q (w 0x59c12d89e5030a 0x1a143e886928a9b 0x153c318874514d6 0x282c21f85f30df2) (w 0x118401487ad0d42 0x15341f080cb128e 0xefc1de8327052a 0x10140c286c304b6))) (q (q (w 0x1c622a6c167080e 0x1b0c0b3854d0a5e 0x1a8c092854a82cf 0x251c0b5854b8cc2) (w 0xffc254846708c2 0xf8c19381670802 0x59e361825b077a 0x2a6208bc12d022d)) (q (w 0x12a61e481c702fa 0x29122a6c1250cb1 0x19b22a7c23f038e 0x17ce33786770f46) (w 0x196642581671305 0xd5c01481b3027d 0x295c05184690992 0x251c16481850486)))) (q (q (q (w 0x19641e686ef05aa 0x1e5412d832702ce 0xe6c52e413f9096 0xb5c1648295027e) (w 0x96c0b3865907ae 0xa54532884b0f2a 0x4fe42582d70592 0x17ac3ef84d11069)) (q (w 0x6ec08786a10886 0x5b446384db031a 0x94011816b036e 0x251c14a8a69014e) (w 0xf5c3778009000e 0x28542338795079a 0x212c12d8327054e 0x1ba432c813f02ce))) (q (q (w 0x59c0c28659027e 0x5ae3e68658827f 0x5b601480a30799 0x6140b389fb02d5) (w 0xf4450a8a5c82d7 0x59c12d829502d6 0x5a20b3c13f08c2 0x5ae3a2822b0342)) (q (w 0x6161e6831d047e 0xa212dc01d1315 0x23044f242a78602 0xe6e513882e85ab) (w 0xf82159c2b30015 0xf344f280cb063a 0x29437d88c1044e 0x27417d801e8993)))))) (q (q (q (q (q (w 0xa4a268c3c7078a 0x61437d45eb856a 0xe0a0c2c1c7014a 0x73c4a6465993ca) (w 0x19be4f283c68ccf 0xf1a33bc2690a35 0x15c32c46878136 0xe7416783968cb3)) (q (w 0x10a6214844a8d87 0x17ca374c3ad0d81 0x1b5433845f38daa 0x1c6648c89148df3) (w 0x1b2a3c4c17d12e5 0x1e3e2ad823b110a 0x27ca196c2ff0659 0x1ce447547a38dde))) (q (q (w 0x186439c89188f5b 0x1b2c48c855a8f9b 0x176241ac3f307ea 0xd6c20d45d9886e) (w 0x65c24c8834908b 0x1eb42fd872709fe 0x186430f86170e72 0x1ce43d68718906b)) (q (w 0x104c0b780168e33 0x5e3778375082a 0x17ae21b83050bd5 0x1322425c9e513e5) (w 0x7342504885839e 0x58c01444a18872 0x132439e822d0806 0x167a451c0a5039e)))) (q (q (q (w 0x269c00f45538aa6 0x2674014459f838e 0x175a264c1cf0992 0x76a475c437060a) (w 0x243e11e811d038e 0x140248ac0d30829 0x251e24c878b02f2 0x1624a6c7dd1329)) (q (w 0x5541124973800a 0x262e0d0822692f3 0x21124cac2ff047d 0x156c2b285bf01e2) (w 0xaa43ad40f18ab2 0x4fe4e6813e8b7f 0x194a422c3ad1281 0x28d24cec6450e7e))) (q (q (w 0x251c38c40f781ee 0x146428e84b50d6a 0x1c9c3b38739083e 0x137c30c8617106a) (w 0x1c6635986a30d6a 0x154374813f13c9 0x27344f2413f908a 0x1c6638c86b6906b)) (q (w 0x7aa2ebc5d71095 0x23b647682ab0d9e 0x17d24a3c9af1261 0x1c9c33b85f3049a) (w 0x14440c084e70c2e 0x9a41ea86ef118e 0x14f453a45f3928e 0x144c40f8241118e))))) (q (q (q (q (w 0x251c2f985d10a1e 0x1b6a29ec7190a66 0x17ce28a8a3900a6 0x167e04e883f0b3d) (w 0x1e2a29ec53d0d65 0x9142884677883e 0x574333471987aa 0x1b0c01e8922907f)) (q (w 0x1bb428949a7878e 0xe0a4d7c6db07ae 0x231c194831f14fe 0xf44289850f0482) (w 0x14f629e86b693e7 0x19aa1d9c3b305bd 0x1962503c6930e7e 0x202c33346598032))) (q (q (w 0x28241c1480b814a 0x97c250800a941f 0x28de364864c943b 0x294e20080e90d85) (w 0x194a51bca370d19 0x61252ec6930d92 0xb520c2c6fb04b6 0x18c36642d5877e)) (q (w 0x18361af860c94cb 0xf1a2ebc3030bad 0x3945044a0f941e 0x218a504c3c70706) (w 0xf322a6c6690a9a 0x22140054a69863a 0x18343494a7584c2 0x283a306c6750d0a)))) (q (q (q (w 0x39429647098e12 0x262415a87c4951f 0x12f23e2c6c314b2 0x72408c44bd9432) (w 0x2a4e54986188233 0x22c06f80e90111 0x22e0de89b48113 0x294c38689c50051)) (q (w 0x2a4c26f49b58352 0xab4155808a9533 0x26d64da852a953f 0x208254cca990d69) (w 0x23410a4aa18e36 0x27161a989c4842b 0x2a061e68a811521 0x2a8e01280230999))) (q (q (w 0x29ea552c24b0611 0xf1404b82ff0db6 0xf441e3870912aa 0x143408e8a6694f7) (w 0xf1c1e684770dde 0x2c0e5803d09b6 0x1b0c06d8639131e 0x2a9e4a38a150bd6)) (q (w 0x14b4554ca6704c5 0x51c1d94aab823a 0x72c0f081db0096 0xd7449f85d90016) (w 0x59c4448aab004a 0xf54285850d023a 0xece4a3853d0dde 0x2c014812d0231))))))) (q (q (q (q (q (q (w 0x11dc23d80970136 0xf1417f82d90db6 0xecc1e389550db2 0x107c3624119954e) (w 0x4b633686690cd6 0x29ec08c43b3849e 0x2a08cc53d1532 0x1b4014447b8bd6)) (q (w 0x2a0223dc6c308f6 0x24fe0148a2108fa 0xf340a6c14d0429 0xecc49f83050dce) (w 0x18642ce81f5037a 0x18e4338847b09be 0xf44377849d02ce 0x46426184c11532))) (q (q (w 0x11d416c42158a7a 0x2a6410a83c505fe 0x2fc00f41198232 0x46423440bf830e) (w 0xc0405383cc8233 0x36a053c025000e 0x201c037421594a6 0xc0636187c5074e)) (q (w 0x14521d9c02511ad 0x26244d38475903e 0x1f161e386c3042a 0x36c10a850b1551) (w 0x19c210ac6ef0a4e 0x18643508807897a 0x14f410a88d789be 0x91c08e83d10232)))) (q (q (q (w 0x8562348a990dde 0x24fe33586c90c89 0x1a3c35184ab0115 0xc7c237830904fa) (w 0x193a13ec2e9091a 0x48440a49a78b56 0x7640ea81b50292 0x28dc49f827d0a2a)) (q (w 0x8c16d804503ea 0xdf41c18845004a 0xf1442686a10e12 0x1804370857b11ae) (w 0x137c30c86170c42 0x2a6429e82150f8a 0xc220a4c4690232 0xf400d89c7056a))) (q (q (w 0xc020dac6c31312 0xf541eb88d7138a 0x2a8c54c853d07a2 0x235a0ecc1190292) (w 0xf141a781b50e12 0x52455181d9078e 0xf4450741198232 0x6d640b86608293)) (q (w 0xd3c18441d98d46 0x2384127856c842b 0x1aca13ec1bd046a 0x2a441e341198232) (w 0x27041e642db92aa 0xf442e84301878a 0x12f42c988168a7b 0x6f426b456d8cc2))))) (q (q (q (q (w 0x15b22e8c41f06be 0x119c384c671083e 0x141c34047c58232 0x60c0dc45078d1e) (w 0x11f424082650356 0xc0423d81370c16 0x1b0c50a863909b6 0xe5415a82b901ee)) (q (w 0x198209bc119074a 0x4dc35586b70aa6 0x60e08c84670f8a 0x28ca0d5c60b0bbd) (w 0x13b40d58439154a 0xae415a895709b6 0x1b0c1ca80f70602 0x4642338119074a))) (q (q (w 0x1ad43e281830357 0x198451586f88307 0x7443fa41b98d56 0x14431c800b0c5a) (w 0x99608c83ab0702 0x62c0c487ef109d 0x59c15282a1094a 0x9a40dc426584ca)) (q (w 0x60c13281b98d6e 0x1d7438d87e284cb 0x7dc127870088f7 0x19d43328653083e) (w 0x14b415484a708f6 0x18b451285d90376 0xdf41c080510016 0x7de31c83ab0dd2)))) (q (q (q (w 0x62c0c487ef0015 0x59c15282a1094a 0x19c20fbc63903ee 0x14143178595036a) (w 0x14b223dca0b0d6a 0xf342e688051546 0xb7c4a9828d09b6 0x25fa2a9c0a706ba)) (q (w 0x173629585270766 0x8bc2a9800b1466 0x541e7805108f6 0x1964374837d0702) (w 0x6ac0fb849f02ce 0x60c08c83ab04ca 0x12920c1c11908ce 0x60c35141ab8656))) (q (q (w 0x4de09b87088307 0x6244e686e303b5 0x4de09b81b883ef 0x4da0dcc32d05b1) (w 0x4de08c86a308ce 0x1bbc46381890a21 0x251c2e6426587aa 0x46409b832d8a5e)) (q (w 0x13c416f41378306 0x59c36d8a8488f7 0xdfc1e3837d017a 0x4dc40e83d109d6) (w 0x77208cc1190306 0x4de0dd84d50dfe 0x1620c1c20709f1 0x2fa103c039017a)))))) (q (q (q (q (q (w 0x81c0ee81df0496 0x16c42c984d2817f 0x15444c3424b837a 0x261c32444eb8c6a) (w 0x107c26b835f09e3 0x1f8c31a85510c5e 0x273c1e345538d02 0xdd402281df030e)) (q (w 0x6ec26a8137017e 0x1f8c31785cb0aa6 0x19c408c87e70d02 0x46427c83b10d46) (w 0x16542e885a6817f 0x19c434087e30c5e 0x260c1a1888a826f 0x24d40f78119026e))) (q (q (w 0x1ad435180bf0406 0xaa41ac82dc817f 0x6f40f987b0826f 0x224c2e8c5910aa7) (w 0x191c0f986790c8e 0xecc29646c3849e 0x1cfc48582508dc7 0x2fe19680be84a3)) (q (w 0x191a196c31f0945 0x1f5237cc6790aa6 0x2864347864f1422 0x1c0625e863a8dff) (w 0x1ada384c2050ef1 0x14ec4a5471b817e 0x71420c83330556 0x179c435838b0386)))) (q (q (q (w 0x18fc2e585d509ae 0x107c07a88470c7a 0x2864347864f1422 0x2fc33886a30d02) (w 0x2fe08c876f0e36 0x24d418c879505cd 0xe941cb84f90602 0x113205fc119017e)) (q (w 0xbd2199c4ad0252 0x15ac142838b07da 0xbd61f888e2850b 0x249220cc18b0845) (w 0xc3c17844238512 0xc3e1e8837c85e3 0x27c2226c18b13e9 0x28944aa453b8392))) (q (q (w 0x1dbe2618a1c8e37 0x48a3bcc4011385 0xdec5424123884e 0x12a600e84a88f63) (w 0x27823e2c1c7117d 0x10d450d47e7803a 0x213653c830e902b 0x2aa0b5c1c702d5)) (q (w 0x1b9c54040ab93d2 0x132605284c89117 0xdf22cfc59f003d 0x12bc248489394da) (w 0x113620c844c8923 0x297a257c2011401 0xf4442648bf886e 0x2ae00280aa909b))))) (q (q (q (q (w 0x36246bc5171451 0xc941ae40d986c2 0x3ac070882a864b 0x4c233885f0822) (w 0x1f5432a40e18762 0x33604d80cc91c3 0x211a485c3b10e8d 0x18a439f487190e2)) (q (w 0x1f7e1af81bd0fbe 0x18d41d8855109e1 0x15b43ef8a070e8e 0xbd436644f18d6a) (w 0x3d42b880488fbf 0x70c44084150a6e 0x1f443e38369038a 0x172c2ea84d70bce))) (q (q (w 0xd7c39f862f0c66 0x1f542cc85528387 0x14bc3b1856c838b 0x1c043ba44f189e2) (w 0x1a0427883e30d6e 0x2332278c671017e 0x70c32586a70a5e 0xf8c345835f038a)) (q (w 0x70e33e866d017e 0xd7c0e188710d51 0x13c433e868b0cda 0x1a8c20f80bf07c6) (w 0x3d407980488387 0x15b61ac841a89e3 0x6aa0e1c1c30d65 0x884243459984b6)))) (q (q (q (w 0xf3412d81ab0e03 0x35418184c10dae 0xc1424547d5880a 0x58c3b78437124b) (w 0xc140b6476f8986 0x60e233818282db 0x8c203816d14e9 0x252e0518829127f)) (q (w 0x1dbc0e780a511ed 0x23de130894a8edf 0x25fe3ea876f0052 0x14aa38cc7190a1d) (w 0x10a24e0c40704c2 0x23040b444298556 0xcdc49c84b69387 0x252c01443378826))) (q (q (w 0x8a249cc76f01aa 0x2740b543c18782 0x29d24e6c23f003e 0x126c2cf49e1880e) (w 0x1c2a24dc6ef0b46 0x70a0d5c4a50356 0x2a2cfc4dd0c56 0x126e120849b107e)) (q (w 0x1e2408f81870ccd 0x1dcc3ba88e0830f 0xf342e383e30e4e 0x24ec02282ff0f8e) (w 0xf32385c35f1406 0x75417f804310aa 0x20fe05281c7047e 0x1d143dd883d04d5)))))))) (q (q (q (q (q (q (q (w 0x61c385883f1016 0x1a040528763119a 0x10e424d85310016 0x70c0e3859f086e) (w 0x14bc4a3470b89ba 0x13740e1870b12fe 0x12c03380428e17 0x1af42fc866480cf)) (q (w 0x26541e647bb8d4e 0x153a41fc0a51016 0x8ac00e80190f12 0x147a2a7c1c702d6) (w 0x384103451f84d2 0x474377816b09a2 0x71c10189f903ba 0x10ec26e81c30482))) (q (q (w 0xb92070c70b0b3e 0x238649a84ef09da 0x1adc28fc3ef0a3d 0x1143e385c70e4e) (w 0x9c1ae88e10bbe 0x934288868104d6 0x47c2fa801d0312 0x28c04e8a450f12)) (q (w 0x10ec14780e10a9e 0x71c120859f0fba 0x38638584dd0386 0x18a439387770d6d) (w 0x167e50586b509fe 0x147a070c70b01c2 0x40c2fa824d0f72 0x123440f8a45021e)))) (q (q (q (w 0x1435081c70b46 0x13740e182410e16 0x46c522451f81c2 0x171e00283d70dde) (w 0x9042e3851f0d6d 0x38426e81c3038e 0x2912070c70b0b3e 0x1bbc13281810cce)) (q (w 0x14bc2888513103e 0x2a132c1c70482 0x64436644d189a2 0xbd41c7827b04ee) (w 0x6fc0f9805d01ea 0x17542f385510382 0x18cc31a89910c9e 0x14243a383b10c5e))) (q (q (w 0x8bc1af86a30d6a 0x1a8407082651416 0x64626e81c30e16 0x1d410380f91055) (w 0x27340b5801b0146 0x6444fc81dd023a 0x1c2c26e81c3038e 0x64429d40758406)) (q (w 0x1ad203ac68100ea 0x1f7c22741918a0e 0x179c0e081bf0246 0x18bc31989910fc2) (w 0x1aac3308799024a 0x282c35086a30d6a 0x13740e180e104ca 0x1d634080750e16))))) (q (q (q (q (w 0x38635e8a3b0f75 0xdcc0e081bf11e9 0x9ee2e584d704cb 0x89203ac0750d1d) (w 0xf0452b44dd8f12 0x91417f89448783 0x26bc38c45078a1a 0x14ee23384f28a3f)) (q (w 0x121a2cfc7f70ee9 0x8fc11e82ff0356 0xa447c81630cce 0x29441f873d0806) (w 0x18b424d800b1146 0x1d40e3863909b6 0xa3445d83cc8357 0x1d22e3c395072e))) (q (q (w 0x90430e470b92c2 0xad400582050e33 0x6242d1473d872a 0x76c2a7811f077e) (w 0x8140e382410e32 0x6ac03a870b0e7a 0xb8c145897c8a9f 0xf1c01289928517)) (q (w 0x171c45d806f079a 0x1d74351470b872e 0x29cc31e87e10e33 0xaa439ec6b704d2) (w 0xf8c201806f0732 0x6ac03a854f0e16 0x6ac03a894d074a 0x1c2e298853a8a9f)))) (q (q (q (w 0x264c1e347b98a9e 0x1f7645d87bb879a 0xe5c15c82b5119a 0x18dc35b47df872a) (w 0x1ee407087df07c6 0x14c40d580751416 0x6ae03a83a50a9e 0x6e22a7c1f30c8d)) (q (w 0x1c5c221848d052a 0x1cac03a41b9883e 0x7660ec86708887 0xf8c546863d0b2a) (w 0x1adc22181ab017e 0xb8c190835c8357 0xae43ee42e585ca 0xc861ca83970b8e))) (q (q (w 0x8aa221c1cd1131 0x10c0ea85c79316 0x20fc20189d50052 0x136c221800b014a) (w 0x205c3324403838e 0x1f943ba46378cea 0x1ee635e86370e2f 0x2a8a3eec3a511a9)) (q (w 0x9437e82611296 0x1ce428486b48dfb 0x8bc351875d0bee 0x2c0e689bb1416) (w 0x1dbc06d8885094e 0x14bc37e802904be 0xaa415c82b512ae 0x2fc1d28a59072e)))))) (q (q (q (q (q (w 0x1d603a81ab0802 0x2fe011802502d9 0x28c44288290015 0x9a43c041ab817e) (w 0x57c0aa84d08ebb 0x73c3b444d18df6 0x1a843da85088ed3 0xd4c22d45099416)) (q (w 0xd2c22b478188b2 0x24b422b47b5869e 0x5741e047df88b6 0x91437783d70db6) (w 0x28bc01443c187aa 0x41e22c8133020e 0x1d421a84331495 0x115c0d384ce8267))) (q (q (w 0x230437741a788b6 0x2c05288850df6 0x18ac26c8433086a 0x22e403a482b80ea) (w 0x1b4615f86d0910b 0x116244cc1a9099d 0x228e3ef87510e1a 0x2943fcca690ff1)) (q (w 0x18ac21888850266 0x564115413380ea 0x94135882a910b 0x199a099c133004e) (w 0x96c1f081690196 0x2943fc86fa8ccf 0x20ae4e1822c8ff3 0x23563478a190715)))) (q (q (q (w 0x23861a8835508ad 0x20aa3fbc7f70a31 0x23d6011800b039e 0x2a740d187690015) (w 0x2c0cf8768925b 0x67e496802908ba 0x67c3a8889908b9 0x294135882a833f)) (q (w 0x4cc0cf80270016 0x10c421a843309b2 0x13e20cfc0750c56 0xe442e3804303aa) (w 0xa420880a50726 0x4cc0cf83510016 0x18ac21a843309b2 0x67e03a846100ea))) (q (q (w 0x521c9c46100e9 0xa2c1cc84f900fe 0x23d203fc2bd074a 0x10c40cf80a301da) (w 0x4cc3158433086a 0xafc22b413380ea 0x26a4014419f898a 0xa2e005819f1146)) (q (w 0xa2a15fc32306b9 0xa2e09980750fae 0xa2e1458a3100e9 0x199a3b4c25f1351) (w 0x131418182f7101a 0x29437d8029079a 0x1d40998769000a 0x199c1c9828a8ccf))))) (q (q (q (q (w 0x2c15b86248517 0x1d40148393898e 0x199e099828b080a 0xa451684c7020d) (w 0x642083c435039a 0x73c0398043008a 0x1ffa0c8ca0b014a 0x14bc0c887d7840a)) (q (w 0x97c3b789ef045e 0x73c05280290b8e 0x100403a81070cce 0x1184099828b080a) (w 0x71c415410780ea 0x64605182610046 0x101c13088271462 0x41e03a8133020e))) (q (q (w 0xf341e280c1014d 0x3064318670814f 0x2632145c4bf0915 0xa343ef4667860a) (w 0x12fc49747ff8f6a 0x226624f8166897f 0xdf229dc3ab0a75 0xb940b382df057e)) (q (w 0x254c00a849f0756 0x27cc29584010a76 0x7441c042bf8352 0x13cc27b849f02ce) (w 0x27cc15f84db0756 0x229444c8380857f 0x17c415f453b89e6 0x75c53389e4857f)))) (q (q (q (w 0x13dc29d889303aa 0x207424f83ab09e6 0x75615f852904be 0x75426689db0a4d) (w 0x75420285cc83ab 0x541d5862683af 0x634082843b119a 0xafe29e849f036e)) (q (w 0xafc21dc203121d 0x87c10c822109b6 0xf141e689e503ae 0x149c3868349069e) (w 0x9401384050a56 0x6242b741d583aa 0x13644a982df0832 0xef4302835d090e))) (q (q (w 0x28f20ebc9e5079e 0x75c1be837f0506 0x101c29282630342 0xecc1d584f30232) (w 0x75e0ea8639103a 0x101c15fc4c30051 0x13de295852901aa 0x177420089b50a4d)) (q (w 0x24d43b880148a4b 0x14940ea84f703ae 0x13de2608a2c83af 0x270427b89b10a4d) (w 0x75c28f89390ede 0x261a0eac76303aa 0x193c33881d90b22 0x17444c341d78d6a))))))) (q (q (q (q (q (q (w 0x193c347867109ef 0x1b040b384f88a4b 0x81441a83af040a 0x14ee1d7894100aa) (w 0x257c0ea852f03ad 0x20fc00541d78a76 0x9449f453d880a 0x3e406180c48adf)) (q (w 0xf3421b8a5a818b 0x101426083030bae 0x9540df86cc81f3 0x7b4091844f0382) (w 0x1e6c2c985f703d6 0x1aac330805d024a 0x1a84351864f0d1e 0x48e29d895f0c2a))) (q (q (w 0x136c316853d0051 0x110c2b7876f038e 0x75429781d70246 0x7ae07c80288247) (w 0xc8229ec76f0886 0xe8437e853d0a76 0x75429781230802 0x15bc0f5412383ae)) (q (w 0x1ad20ebc76f0886 0x48e0ea852f0246 0x136a0eac8c505c9 0x149435a41eb8866) (w 0x149626286e28643 0x24219828d11e1 0x14b407287bb079a 0xa34312453b8046)))) (q (q (q (w 0x3943dd83cd0a7b 0x5f4115456f8a5a 0x16460e383c9047a 0x5b22e6c0f304ed) (w 0x73c07c800b13ba 0x48c37884430ede 0x1eec00d898882db 0xdf2180c3010612)) (q (w 0x73c05282d5140a 0x101c29180290726 0xeac23084f3080a 0x73e0b681231462) (w 0x2c1ae82b705b9 0x1746526837d079e 0xdec02145d78ff2 0x504052807305c6))) (q (q (w 0x1364525800b0306 0x17243c68625026a 0x175c01284c50576 0x28c40b681cf0ed2) (w 0xeac09184610bb6 0xd7449a82e6826b 0x5b61d5837d079e 0x136402187d710a9)) (q (w 0x1ec41bf83bf0ffa 0xeac23085db02da 0x283408484588307 0xa840c1800b086a) (w 0x176c202852102da 0xeac23084f3026a 0x29dc2e841838246 0xc820e7c3ab08c2))))) (q (q (q (q (w 0x1d4422e82cb010a 0xa406284c71352 0x1eec18081cf0142 0x176c0b682a10f62) (w 0x1184279852f026a 0x14940c181230756 0x31609a81230306 0x116415b81091515)) (q (w 0x10c425d86f108ae 0x3160918461018a 0x48c06284011011 0x1ab424786b8818b) (w 0x4d6219819e8247 0xa20b6c3d10a69 0x16420c1c4330da2 0x1084237419f80a2))) (q (q (w 0x184c3878818839f 0xb2e39c86010d6a 0x1a4a171c4c7101d 0x29ac4ce848f8aa6) (w 0x149c062816c8b93 0x200c00545d18976 0x1fba2edc2c10baf 0x21422f8c1890316)) (q (w 0x106020892308ea 0x89223ac8950d4d 0x734014815f145a 0x17de12a86ce82bf) (w 0x2772309caa3151d 0x11d433646c18ede 0xc0c38880f888eb 0x16144d040f98982)))) (q (q (q (w 0x1bf605083cc8da3 0x215c028892102fd 0xc0c053800b090e 0x1a2a053c889004e) (w 0x193a0bfc65f0d92 0x18842bd868f0d92 0x197e02281f509d2 0x17d40aa801f13b2)) (q (w 0x100424f881f108a 0x2a1a0aac5a304be 0x556062815504be 0x28da364c8b909b5) (w 0xa2386ca5d0f36 0x556203840502aa 0x1c46234801505c1 0xa4a3b8c6a1143d))) (q (q (w 0xc4c209478d856e 0xe4c21a84588ff3 0x214a098c4650262 0x211432f4393851a) (w 0x10232fc4010706 0xb5c163800b0f22 0x213432f82a1140a 0xc82020c155080e)) (q (w 0x104200884502aa 0xb6446389de8083 0x26c00f8a1f02ab 0x1d8414a82a5140a) (w 0x1040e5894900a2 0x10620384050052 0x31412f816d0a51 0x1ce427f86b482db)))))) (q (q (q (q (q (w 0x243216bc619058f 0x137c30c873909fe 0xf4450583e30dd2 0xb5c270465f8082) (w 0x72408d81df03de 0x197c15087b10016 0xf440b68a0b13ca 0x282c16342d78082)) (q (w 0x274c0f78729058f 0x72c028804310aa 0xefc200816d05ae 0x1014014804107a2) (w 0xb1c30c4041880e 0x14844f9816d89be 0x20140aa40418082 0xb1e16c881f0946))) (q (q (w 0x10606280410d65 0x1e203dc05d00f5 0x230203cc0f503e6 0x2a16bc2610146) (w 0xa232fc3d11292 0x203c4f08729898a 0x136c21a84330cbe 0x1e460e380c50ed2)) (q (w 0x44347807b0c9d 0x3fc08a85870aae 0x15ec153865f0f16 0x2104310825f0272) (w 0x114274816f044a 0x123419681810312 0x237c1e280a303ea 0xf1c12085a31152)))) (q (q (q (w 0x1ba40e3876107a2 0x27ea008c0c50082 0x31426582f7145a 0x1ee1e383c50706) (w 0x203a17bc4d111fd 0xbdc153832d842a 0x28c03d801d047a 0x1040e383c5078e)) (q (w 0x25e203dc011018a 0x11438642a784be 0x47448783c903de 0x18841a4857b0e22) (w 0xa3c26f880f0c32 0xa44d282b30016 0x4402087910dd2 0xa9c16b83cf018a))) (q (q (w 0x71c03d89e5047a 0xde40a283448567 0x24ec1e481b70286 0x56408d8029031a) (w 0x50e0e3823d054e 0x50c15980a5033d 0x1ec4f283cf05ae 0x71c3748011093e)) (q (w 0x15ec4c2817e8023 0x13a430c86210bda 0x269440a80450272 0xd2c0aa88410d7e) (w 0x12340c48309069e 0x21145208a6f0176 0xf441e385a3078a 0x71c02080c506e2))))) (q (q (q (q (w 0xa9411f82a1052a 0xcb41e2407b8022 0x2ee15282a1018a 0x2ec1bd89690791) (w 0x44152807b1416 0x1acc0e387610082 0xa343dd4011818a 0x73c51b407b8696)) (q (w 0x186431086010af6 0x7d428a848d09c6 0x14b426d84a703a6 0x28244a486e91172) (w 0xba446f80451152 0x52430983d1078a 0x4402083d1078e 0x293c16340bb82da))) (q (q (w 0x1ec41e883c7078a 0x51629280288287 0x2840a4c8b90bad 0x5161e6814502db) (w 0xa840a285251021 0x314152814305c6 0x50c14a8770828b 0x1040088145054a)) (q (w 0x4606286b30176 0x42430840418d82 0x29fc01d83050016 0x10c41be83830de2) (w 0x2ee02080110976 0x55c21c81c9022d 0x31438889dd0016 0xe4c00f81178022)))) (q (q (q (w 0x29fc18282ff0632 0x211432c89490706 0x10420080110176 0x254c3f781168083) (w 0x10640c48431086e 0x10042618a7d0c0a 0x441de89e5080a 0xf3c1ae80290dd2)) (q (w 0x10620284070082 0x444aa8949109d 0x130c40740bb8082 0xc0c4c64117818a) (w 0x75c0084143804a 0x1bac3d0414587a2 0x72408d815b05ba 0x23ac00582c50872))) (q (q (w 0x4320abc9e507a6 0x7240ad81df0282 0x1c44005811d0872 0x1c62086c5d905c2) (w 0x1acc26f861f0bf6 0xde408641418552 0x55c253814105ba 0x51408c814306ba)) (q (w 0x17441e789e5018a 0x1ba400880410176 0x4342f5884e821b 0x3e4264410d8022) (w 0x10644ef40f98ede 0x267424786748283 0x185c39c86e10a06 0x13ac28141438c32)))))))))) (q (q (q (q (w 0x137c33986b90ca2 0x4743f7822f0286 0xd7416287108287 0x51426080a6828b) (w 0xe7c07c81410286 0x1c0e580510702 0xf442e886e9021a 0x10405d89e5079e)) (q (w 0x19ba020c011018a 0xb2422f40bb8eca 0x1b644d187511146 0x174441384310976) (w 0xa8442740f98022 0x1b6a086c0110082 0x231c4b880fb019a 0x33602883d105b2))) (q (q (w 0x27941de814110c1 0x7c2f8886081f7 0x215402183c30136 0xa426180fb12e2) (w 0x101c08681cb00a2 0xa940088401080a 0xb6c066409b8082 0x1292066c00507a2)) (q (w 0x33408b40fb8be2 0xa9408680110136 0x29c4f241178082 0x29e01488430982) (w 0x1b40ea81430029 0xf1c033804306ee 0x29c01280a10176 0x75c08c80fb022e)))) (q (w 0x4340e58051019a 0x104152809b01f2 0x14b2008c011018a 0x1ec1e6404184c2) (w 0x209c21888a28087 0x14b2033c023004e 0xefc383406d81d2 0x7b8dde))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,54430859321362),(8,17114554581),(11,58492928460266001085745069463135961164),(16,222656339492894),(25,1270064574820999191),(32,1148548761762881695),(33,1053964373293850778),(50,10256777031044749778965),(51,9408897951063156179119),(54,1148548761762652311),(58,136904634491092),(60,153937466564628),(61,76472786333898096684523695),(63,75264192600717190279889064),(67,7969822187946138304648),(68,65289890325942217758417032),(69,93696215596118194361221179),(71,8518876981115223087131133028556850),(72,3121273),(85,76472601789873624123146395),(87,1270046982970499095),(90,195721459228708),(91,193520355221533),(95,8670969634170376511647),(96,1396218143227445286),(105,210015244001311),(106,1148547112294277310),(107,66801121355896757796634760),(108,8458710629300250970653264991240213),(109,1148548761561784510),(110,210015244476503),(112,9372081025208846450812),(120,12986859150446988460060),(123,122060287959219),(128,195720317820963),(131,136903896236219),(136,2804202359321729925138),(137,1540278906820091926),(140,1049465171914481850),(145,1135043461243666541),(150,569517103424881532422330974258),(152,9408911461308523946130),(153,1144051209248342203),(154,1148545463832142019),(155,1044953873959755847),(158,96724986320915936273833992),(159,8597218686673765204121),(160,1067474619668471956),(164,15503736978),(166,11585325479042191155250),(167,8389599340),(170,9335043405377187455124),(175,9408767322481753350302),(176,1058459173606678686),(179,129758010237125),(181,8633923006041897058458),(182,1040451923466248347),(185,1441185969377484837),(186,1369127825113989160),(187,1441211807900737568),(193,8523382158137434161310),(194,623992510151619887962097205395),(195,8080516169785152913555),(200,9408893440313749946527),(203,1720571878760570927),(207,7859231812540200861843),(211,76775423666717570975252678),(213,76170997605355808047456415),(215,423385099720196116),(218,170435577438267),(220,881489781200242007995470110756),(225,8486488679886760657016),(226,423386199232045081),(234,70126184012817579608940680),(236,170439738867880),(245,15503745202),(251,71636677078431928077746328),(252,544992183921819689),(253,92369178271801),(254,25233924137),(259,116558635663509),(266,1076488967493869762),(285,4575134837390646280220),(287,13691756731),(290,139101912670395),(293,4685914395319967637529),(296,572025876112670745),(301,138553297895597),(302,25636626463),(306,1788115974747734067),(307,1121514519010992287),(308,128658296529007),(310,69827377963095),(311,846777896962072729),(312,544983389372465174),(313,1751970081485447198),(317,1896233702758457426),(318,68726724976666),(321,9298230999067840258243),(322,583979374441334612521726152001377157021763),(325,8671010170415783207082),(328,13624697010),(331,6896229738623997239905925789351954),(334,178126521458757),(337,1878219303376404531),(339,9408686257138100986029),(344,4685914397519326462002),(351,1148549312391266462),(357,15385719593235207012426),(362,67405768890801585246396594),(364,139104060408012),(370,1044953874631803016),(373,264946674347497482404600463388),(376,1486237360290619461),(377,10441334570166161858626),(378,23623032863),(384,70730351788226114873671831),(391,1139531116745236676),(396,1712331),(400,138552827920536),(402,15906513102),(409,196819762864175),(410,1585451793163845664),(411,106390121205551781244157982),(412,51509836397080758508655968491233542162),(413,959370087273791641),(414,7969921293529239814280),(417,1135029166586626257),(436,1540282755446251587),(461,71335294344894647226482863),(465,120960709206169),(473,13893099706),(480,76473229078274965308424379),(484,112162736734356),(508,1720444884026613847),(513,4766908539582713305355687369842840),(519,76774833298840820796080278),(524,15906611389),(529,119860593516741),(530,15772475579),(532,1612349146651091011),(534,1896074272699867186),(541,136901748433065),(545,15772115107),(550,1121526613773295805),(553,9150386793663459164308),(566,777459896384585245913946480690),(570,1135033562417799270),(573,75264229390606602075578504),(584,881451695461622613919794446364),(589,9335110967619009077410),(592,1071985916682657955),(596,104466155413652),(599,1139528917520294041),(606,1878118706585550907),(607,8671014676765800259753),(613,112161730027669),(617,1396185709312098329),(619,231453774987314),(622,7010609527555859218597),(626,544982289659396116),(627,3080313),(632,151734819397650),(635,68725315690521),(643,77682819021207543148404883),(644,9298212981914645004324),(655,1153060608600137915),(658,1148544913472348346),(667,213859441066002),(668,68727597793336),(669,42374193274965692172256071493772492959),(670,1071984270166810819),(671,218257487577106),(672,220456510832658),(673,222655534088210),(674,220457182003228),(675,224855362748446),(676,27985420396),(677,1144042963648970846),(678,767586904288320802571554373688),(679,116558433779769),(680,3547457),(681,170430141259801),(682,3252489),(684,213310356422684),(685,216059135492124),(686,217708402933788),(687,220457316237342),(688,222656205258780),(689,121507981590685),(690,213860246470686),(691,7748766872050261587590893558546460),(692,217708537167902),(693,3514711),(694,23624032288),(695,5172603779120596576276983425122463),(697,152287461081116),(699,3186967),(700,1148549310846885972),(701,3514649),(702,14351828114618972332050),(703,3219739),(706,3252517),(709,3481897),(712,918837139931873428),(714,3449143),(716,138554371711188),(717,3383611),(718,3416379),(719,69827377741884),(720,3383643),(721,139104060407995),(722,1603350193733214249),(723,93700237486280253547135032),(725,66524614721561),(726,1053968769662468258),(727,3416411),(728,229254751731762),(729,3318085),(731,3219787),(733,120960977592474),(735,196825936879654),(737,3285329),(738,1715923141182242890),(739,846779546229661850),(740,940928130906122115807020515387),(741,3449173),(742,1441185969646010397),(743,572023680512278584),(746,3449175),(749,1040455773166559378),(750,1153058409375523029),(751,828760199246659732),(755,3514721),(756,7158138430403755819156),(758,3416421),(759,3449189),(761,76473229051235222850707609),(762,139100973129898),(763,3800380596243214426130),(764,69826371182633),(765,3481959),(767,3383659),(769,3481963),(773,106663500767381),(774,124830888998110492875522146),(775,118761551593629),(777,9408893446363412684955),(778,11275534393),(781,8120942617),(782,12617973923),(786,1071984270166769859),(787,7969952820925654655112),(789,1851579),(790,15772180658),(795,11438116335071876055143),(796,1925283),(819,71032583243123724316295314),(823,999919528095088794),(827,66527702081572),(831,1053968770869780564),(835,999920078253432979),(847,139652608213087),(848,15705358435),(855,138554169589859),(861,1148531167496462510),(865,7896161310239963643963),(866,4464553466435654320178),(867,1720492717882990702),(868,15503605906),(869,215509513912350),(870,31133049908326391303356434),(871,3800380596241603739666),(872,1787985679868026917),(873,136904701624535),(874,210015244632123),(875,1148538865957069002),(877,139104127639708),(878,3375225),(879,3137657),(880,3383607),(881,1148548761763045562),(882,9187325323305381281940),(883,1062978719374139562),(886,1139541013624758459),(887,139103053766828),(888,15772475570),(889,130307899932843),(890,11437445230550160130089),(891,11437373172956122202137),(892,11437945212578613067835),(893,999920078253678739),(894,999919527356784787),(895,1540370724900470936),(896,71939794188730202729177243),(897,846782120179434928842438361127),(898,3088741),(900,136904768675993),(901,1144052860529082537),(903,1630371791967707210),(904,74961887255238502524453016),(905,1148549312122773662),(906,1121518367436087446),(907,20871897182),(909,8670969634170376544442),(910,118211795796118),(911,230905831211037),(912,3137879),(913,108211478892380371997573199),(914,1148538315932745878),(915,3383679),(916,1148549312122568862),(917,16711868585),(918,3416405),(919,986406529182982294),(920,125736255201705019729969202),(921,210015244476478),(922,1121523864994226360),(923,562984042241654809),(924,3416445),(925,68727597400120),(926,1144042963648364614),(927,25502392379),(928,139100973129882),(929,227057674731582),(930,104466222637210),(931,16711876777),(932,3449209),(933,136903627808937),(934,210030344265807),(935,3615985224646304161817),(937,25703464992),(938,8523817070),(939,1153061707843354831),(940,210015244443710),(941,196819494158374),(942,210022426263679),(943,193520154107936),(944,1458275),(945,17181909161),(947,1720444883556876367),(948,1148544913472184495),(949,8191340768109130113186),(950,190221619224602),(951,1148547112294113455),(953,3383639),(954,25636626526),(955,25636626519),(956,9408825884121323061434),(957,210564866211899),(958,25703719020),(959,1071985919501590726),(960,1044962122311262374),(961,66526158405700),(962,210015244443707),(963,1071983718195552295),(964,11476992165),(965,66527702040612),(966,1040455772294119619),(967,53171635043329105730034357416740880412),(969,98416895131799),(970,14228742341),(971,207263646760980),(972,25502392427),(973,27985420395),(974,1261038683667218440),(975,122060219670551),(977,9335110969269954240684),(978,1540278906820018201),(979,1396148323836379174),(980,208915598762044),(981,195720251088973),(982,27985420365),(983,1396148323836379158),(984,8634062631925674623125),(985,140754468831445),(986,1044962122311262411),(987,1612349146651181097),(988,76776087542304000197845086),(989,8634076146023695663258),(990,1004406083547381919),(991,1441185969646010393),(992,11806488197316097802265),(993,210015244476475),(994,8744810636617775857818),(995,186922815889428),(996,140754200363177),(997,1044949475913695303),(998,25301065757),(999,193520154107984),(1000,186922815889476),(1001,11946778787),(1002,77078319217912082685616315),(1003,16711999641),(1004,23623090201),(1005,51682885648409),(1006,136903627571369),(1007,8560329705973794521246),(1008,3449191),(1009,25502892157),(1010,3137847),(1011,1153060604774555796),(1012,140754200223897),(1013,72241988714110318246510746),(1014,1117009817992757397),(1015,117110606168211),(1016,1144052860529213656),(1017,68725785460768),(1018,1144052860529082552),(1019,572025879535534140),(1020,193520355352645),(1021,767553957406875633023147507762),(1022,1851539),(1023,8560329705973593170078),(1024,140754200355031),(1027,1878118706586271842),(1028,127008492937429),(1029,71032767724088454567911571),(1030,1148557009912447198),(1031,1148556460089524446),(1033,1121517267924459668),(1034,130857387475107),(1035,170431215001641),(1037,139103053717676),(1039,15906717853),(1040,196819964190758),(1041,981901272838471763),(1042,1058450378654703779),(1043,1148547113099706558),(1044,1058450378587398298),(1045,70729171052474814881349786),(1046,1540282755446104089),(1047,8670825501939333480623),(1048,1540300897656692806),(1049,1071985919434211494),(1051,140754602672223),(1052,1067481769782395051),(1053,9335110951675620638893),(1054,1004406083547447455),(1056,9150544430646607282340),(1058,14765695129),(1059,210015244501051),(1060,15704498285),(1061,8670969634171584471212),(1063,15772172434),(1068,8670987650768714547362),(1069,103371791617131180762841170),(1070,8375794705192021311634),(1071,1044957723593662600),(1072,8781713157803979694253),(1073,1396149973305196582),(1074,981902380738797652),(1075,126458199302230),(1076,66527366365234),(1077,186922681647181),(1078,1148549309102055482),(1079,140754200355029),(1080,572011035054719035),(1081,2435123355511764983826),(1082,1396185707433099286),(1083,213860716535842),(1084,136903963353236),(1085,1139547609620979860),(1086,128657827389637),(1087,1153060608599883932),(1088,23623090205),(1089,756688306120753175),(1090,6936818042713255731354),(1091,1540300897388240918),(1092,1071986469458256035),(1093,584378731125942617324121309343),(1094,102266125508775),(1095,1540282755445858323),(1096,25569247264),(1098,8389599291),(1099,120960977551519),(1101,231454110531634),(1102,9482765994899462119626),(1103,1540282755446382662),(1104,1540340480276619349),(1105,8560329705973794463902),(1107,990910129816936596),(1108,120960709206212),(1109,23576857608285046507315228),(1110,767592345487607837058130231352),(1111,1441185969377509401),(1112,1558297154224300058),(1113,120960709206221),(1114,1396146674166259734),(1115,127008828309650),(1116,15504007314),(1117,10403119255),(1118,1121518367436087494),(1119,1058470717337813140),(1120,855786745484386458),(1121,170980635459634),(1123,16980213949),(1124,959370087072415897),(1125,25502392365),(1126,17181909145),(1127,105015844126875),(1128,981901827359596693),(1129,563009333626552370),(1130,1540348734532730950),(1131,210021083242558),(1132,1153061708111863998),(1133,1878069769795158066),(1134,1396185707231723558),(1136,1044962122311393487),(1137,23623090207),(1138,122060220342422),(1139,102770500975310554949681181),(1140,1540282755446358047),(1142,421970241644703557075977139536044360908818),(1143,995412076083191954),(1145,1540281106178916377),(1146,70729318639943150436868250),(1147,77078319217912082282799263),(1148,139654017310878),(1149,13208364209366475989071),(1150,8781695141206178521257),(1152,23019380823),(1153,186923084324884),(1154,139100771614868),(1155,562984042308763680),(1156,229254751756307),(1157,16711491737),(1160,188022595969046),(1161,1720444882751512638),(1162,1720568580225613855),(1163,1540300897656692758),(1164,25502392349),(1165,69827109281854),(1166,1148547113099509926),(1167,66801195160903945496641682),(1170,8781708649257691013290),(1171,120960776315037),(1172,995399983804268701),(1173,6288116494234483329109414275072041),(1176,140754468823260),(1177,1121517267924459716),(1178,16711622793),(1179,1148547112495464623),(1181,112162736898212),(1182,1062978718233223331),(1185,186922681393172),(1186,990912328102273171),(1187,140754468823259),(1188,120960574849171),(1190,128658297020563),(1191,66527030706212),(1192,186926976655445),(1194,1058467972988494019),(1195,1153061707239186583),(1196,66526292648004),(1197,1396182409099395094),(1198,23019364460),(1199,16711852201),(1200,136903627448473),(1201,25636626523),(1202,1751943139289276446),(1203,210015244501023),(1205,9187451440589232742536),(1206,959370086669648025),(1207,36573954110492902458589234),(1209,954852741670437013),(1210,98417969004711),(1211,959364588507529369),(1213,1540278906820091974),(1216,1153061708111732943),(1217,1135029166586626245),(1218,195720318345284),(1219,175930249535513),(1222,8191340768108593004690),(1223,105015844126871),(1224,4612172461069052846130),(1227,229256563884091),(1228,69827377741883),(1229,873787398823288983),(1231,9150562459341049634953),(1233,120960977461407),(1234,122060220833999),(1235,83571004391484),(1236,1148544913472209071),(1237,119860459299015),(1238,1153060608600015004),(1241,767559398163400248207123922994),(1243,103371644043178590817992786),(1244,131402915176610),(1245,9408839380075791401135),(1246,86871620378773),(1247,8191327264454657376405),(1248,1153061707037761695),(1250,77077839544019371282784442),(1251,999917328065085586),(1252,9335124487216131555484),(1253,9187518994583777738920),(1254,8634062626977201094818),(1255,1135028614817333420),(1256,1135028614817333413),(1259,2080831),(1260,130306423758996),(1262,140202699612334),(1263,1067456477726613652),(1265,968391031027605652),(1266,121510733455532),(1267,8560244127685068505224),(1269,631415313429530980201629188242),(1270,539799590273130441112164728978),(1275,544985588395606036),(1276,1121499673255026852),(1277,1148556460089393342),(1278,105014636109986),(1279,118211795779737),(1283,1711506411228708950),(1285,16913350765),(1286,15503605923),(1288,17047404639),(1289,1144052858179518559),(1291,963886880972759098),(1292,14363033683),(1296,15772434626),(1297,139650460008511),(1299,1062978719843868847),(1302,140201558532283),(1304,15503679651),(1306,1589427),(1308,846774597823176852),(1310,117111008805013),(1311,106663500800151),(1313,8117553791813754970268),(1314,75263454537272516463001746),(1315,1053962722549948575),(1316,8707921659766834151599),(1320,1071985367463542883),(1322,113262516879511),(1323,8707921672961711890605),(1325,986394983572717723),(1328,13020651699),(1329,15168192699),(1330,31133049908326391303299090),(1333,208922914275453),(1336,195720250949668),(1339,1892515),(1342,9408902456310104449197),(1343,990912328102264981),(1344,584378731125942617325530620063),(1345,8781713157804248031390),(1348,15772475586),(1349,15168192674),(1350,210019204194398),(1353,25301565565),(1354,71938096822548198619160739),(1355,71335294344902343807885467),(1357,1040455772025512107),(1359,11437526317885521715259),(1360,209464347910182),(1361,131407344877727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2458785 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2204dc46511f9 0x14a429a8741014a 0x29e263825f038e 0x7d40de878703cd) (w 0x227c154824f097a 0xf8c340868f0ce2 0x1dcc3708619098e 0x100405384df0c2e)) (q (w 0xb7a053c6b30022 0x1640418081064a 0x25340ed8515013a 0x9043a0807b120a) (w 0x97c0e384050022 0x2c3c5829f021e 0xa9c052848d139a 0x9043a085a302be))) (q (q (w 0x101c202825f038e 0x1ad400b88070d42 0x1a8c3cc87230f56 0x17ec39c85ed0d42) (w 0xd7c31085e70c3e 0x227c15486190e5a 0x185c3b983e30d02 0x29c008840109be)) (q (w 0x5e200868f0d56 0x13540fa85f70ff5 0x5c359407b86d6 0x1f5c3a7864e802f) (w 0x1a3c35586710842 0x1d420083e31432 0x5e00b8011020e 0x1a12040c4210d89)))) (q (q (q (w 0x281a041c6690d86 0x44405a40918122 0x7d4431409d8532 0x4434040a5849e) (w 0x10ac0df86c4816b 0x7d403080630d9a 0x19b4335838b071a 0x1dcc46a4063942e)) (q (w 0x1dbc0e184df0c2e 0x441f18401002e 0x1a3c54f86a28177 0x185c3b980630dc2) (w 0x5c3b781c309be 0x441f18401031e 0x18e05380b50176 0x101c20284611145))) (q (q (w 0x29e00880750862 0x2ee2188463097d 0x29c46c852f0d69 0x5c031801100ea) (w 0xd6445089ca814f 0x179c3e88413052a 0x18bc31985cb0baa 0x4403a80bb0e7e)) (q (w 0x1dbc03180b50ce2 0x1a3c05383e3002e 0x7d404040178802 0xc4c11b857280c7) (w 0x1ea444784130092 0x1dcc2f3871f0fa2 0x18843a4872d0e72 0x139c27286190c2e))))) (q (q (q (q (w 0x2061af81f50c36 0x263200bc01713b9 0x142c34340a7851a 0x10c424280bb9392) (w 0x24745288806818b 0x185c3b9889f0552 0xe1c0fa84e30c32 0x1da400886b3098e)) (q (w 0x2d400b89a9034a 0x10cc053845e819b 0x4f42ad40f9800e 0xa5a07dc65710d6) (w 0x3ec431812b027a 0x15a42c48555001e 0x17447380210d96 0x1cb41af81f500c2))) (q (q (w 0x1b8430f858b0c32 0x137c31185510c2e 0x3fc154813104e2 0x63c45c800b08be) (w 0x131c0d2824d088e 0x15d402484e4801f 0x5c410740fb8abe 0x3ea086c23104ea)) (q (w 0x154447386710aa6 0x185c311872d0dc2 0xd7c0fa84e30c32 0xac07dc3ed07e2) (w 0xfc4126818f001e 0x2d406686b307da 0x694011876901f2 0x3e26380171352)))) (q (q (q (w 0xaac156807b0e05 0x33618c89e680f7 0x17ec37084290115 0x7d4274861f0c2e) (w 0x45e00b852c8223 0x68c2fa412b84be 0xa12095c25f0256 0xa8c36681318532)) (q (w 0x7d40968909037e 0xd7c1c3841f10d6 0x407d412d8e5a 0x61f6824f0116) (w 0x1e9c000807b0715 0x1a8c33881f5037a 0x137c30b86e10ee6 0x4ac0e1835f031e))) (q (q (w 0x2d400783870022 0x113c09886ce80f7 0x107c1af838900c2 0x1abc306408b87e2) (w 0x186430b873914d6 0x4c61f888e881f7 0x27ea09ec1e5089d 0x1ec0a1c01704be)) (q (w 0x1a1444a8668828b 0xe1c20f880682af 0x4435184df0c32 0x137a0a2c00f028a) (w 0x22c47640fb81f6 0x7d402385bd0546 0x232c07885470ad2 0x1b8430f85fb0e72)))))) (q (q (q (q (q (w 0xfc41f686210bce 0xa6c3e3835f0c2e 0x186439687d10532 0xcc086404789be) (w 0x15a4366897a8067 0x6fc2ea827b0262 0x1e644c8862f0382 0x1ab4213835f0246)) (q (w 0x1a0c3b7808b8d72 0x3c0a286a50386 0x63c008838700f6 0x1ee0958142801f) (w 0x1c92078c00f0d1d 0x69407c8301057a 0x9c00b89a9098e 0x4ae078807b0046))) (q (q (w 0x22ba053c007014d 0xe9c086864f0362 0x163405387bb011a 0x16c43b8725072e) (w 0x154406081e9024e 0x188c2ce85b10dc2 0x137c0fc86190c2e 0x93c21381bd03ea)) (q (w 0x1a0435186710d56 0x4ac0c780230022 0x5c013807b01e2 0x1c6c062884e8183) (w 0x1ec4d485270342 0x31600b80c10986 0x8c01380a70589 0x5cc368855c814f)))) (q (q (q (w 0x2b44c2878b0536 0x58454189c9091a 0x7d401180270872 0x2a056c24f083e) (w 0x289a078c0230cce 0x14b429381a10176 0x11dc44e40bb8986 0x3344cf82dc8257)) (q (w 0x29240a1c7950632 0x24dc05d85270256 0x3c405381f90cb6 0x185c37081e7015a) (w 0x15440fa824f037a 0x137c30c85ed0c46 0x46433c866b0d16 0x3c2618011018a))) (q (q (w 0x3e00b807b0182 0x43c08e86ef0371 0xe5c16682d10296 0x1b840f4805b0e4a) (w 0x1bbc16c40a78bda 0x2b6168814b023a 0x1a4006879d0c89 0x2b41cb82e700b6)) (q (w 0xaa422781250cae 0x782006c66d0232 0x1c4428686ef023a 0xf43058069078e) (w 0xbfc3ca800d0e4a 0x13640958a490632 0x15ec31c80f10176 0x107c30f86210bf6))))) (q (q (q (q (w 0x4433684df03ea 0x6940ce871b0a4e 0x130c062800f01b6 0x3600b807b0182) (w 0x186430b80a70cc1 0x137c0de81f903ea 0x6940ce800d0d46 0x46400780db049a)) (q (w 0x5c06084c3018a 0x304261880f00f6 0x1912006c6b3002e 0x18bc3eb85d50f4a) (w 0x285c335867514d6 0x3c13e86b4801f 0x234230845d0552 0x3e44068a0b0f76))) (q (q (w 0x26a40d28023020e 0x3403a84c7002e 0x19a007c0270022 0x3403a800f08c2) (w 0x1d2007c0170022 0x5c00780110da6 0x28c3a0400d801a 0x5c296800d0e52)) (q (w 0x10d40978780801f 0x19c0a1876a80cf 0x119401481350576 0x19e00680170022) (w 0x1e3c11d81ad04e9 0x124c0b9878a80d3 0x15443d588e700d2 0x186431185ed0e5a)))) (q (q (q (w 0x7d421081fd065e 0x1acc35586610d76 0x82c27e80670d1e 0x3c12682610d02) (w 0x227a007c011001a 0x6f4031406787da 0x1a3c35986710d56 0x3e00780110d02)) (q (w 0x159429b80610225 0x19e156806680c7 0x6fc366813d071d 0x17ec213896f0382) (w 0x185c3b981310c3e 0x17ec199835f09c6 0xa8a034c4e30c3e 0x1ee22881e70556))) (q (q (w 0x3c35180690169 0x1acc355868f03ea 0x344e08728801f 0x3c29a80170a4e) (w 0x3c00880fb00d3 0x1bdc0308048814f 0x15742ba82a303d2 0x21ac46582990a8a)) (q (w 0x239c39c872d06be 0x94c256807a815b 0xa5c24a855d0252 0x140c48c84ff046e) (w 0x1cb439c85fb0dc2 0xfb41f881c1037e 0x1b1430c861f0c2e 0x109c26f81f50102))))))) (q (q (q (q (q (q (w 0x1a3c35586a30d6a 0x29c008800f0d02 0x28c00487ba80f7 0x48c27f40818322) (w 0x21ca053c6b90e72 0x10b4058802f02a2 0x154c0de82130422 0x172c2cd87c70d22)) (q (w 0x8d439f862f0c52 0x27ec12680690ce6 0x164c35c86ad0d06 0x3c03d8691014e) (w 0x1c3a034c0170022 0x180c3e885b905e2 0x18bc31885cb04f6 0xd7c0458799095a))) (q (q (w 0xed435684270d72 0x29c2e986a500ce 0x1ec341800f0d22 0x22d2007c01100d2) (w 0x156429f806300c2 0x142c38040638aba 0xa418186d7079a 0x34020852d0a4e)) (q (w 0x202c1e04041802e 0x147c00586fb0a0e 0xa405f80a31052 0x1042608069945a) (w 0x121a020c00d002e 0x1b5c3d1850b02ba 0x3435d407b8606 0x106020800e8117)))) (q (q (q (w 0x1ee260807b0a4d 0x6ac00680d50051 0x22c0208017001e 0x29e260880e8117) (w 0x10400780170116 0x160404a810c8083 0x7a4030854100c6 0xa643e84063837a)) (q (w 0x16741af886b00c6 0x93c0fa872d11ce 0x16dc09640638cda 0x93c12986cb0ad2) (w 0x1124000889e8117 0x22c43181110252 0x19c30c86e10c42 0x7d426f86170ee6))) (q (q (w 0x2240e886f08003 0x116416782d3010a 0x1be43d3812108be 0x7d427186170dc2) (w 0x10c40088669037a 0x21613180df131e 0x185c37081430a99 0x464162867d09d2)) (q (w 0x93400881f5010a 0x10446783cd0e36 0x5c0078117001a 0x1c6c544800e810b) (w 0x45c00b800f0082 0x25638d8a208113 0xed403180ff1515 0x18e0068263019e))))) (q (q (q (q (w 0x18a05dc951117d 0x1c6c23586710002 0x185c3b986e1019e 0x1cb405d86230aa2) (w 0x233c4c784df0c32 0x3c00b800d04c6 0x2241da80110082 0x442031c117010a)) (q (w 0x19f42bc844b055a 0x17ec25d84a70cd2 0x21600884df0c3e 0x22c36781c11365) (w 0x19b403384291042 0x187c2fd86210c32 0x185c3b981310dc2 0x1a8a044c35f09be))) (q (q (w 0x185c3b981310002 0xed426f808906be 0x10404284a708d6 0x3c03184bb0022) (w 0x18e54086ee8003 0x21641384310129 0xf3424e814d1115 0x2264aa83050dde)) (q (w 0x28840958063112d 0x2241628143128e 0x6f40fa824f115a 0x46430c859d0cd6) (w 0x137c30b86e1010a 0x10400680290022 0x60008017001e 0x4031c4c10dc5)))) (q (q (q (w 0x600b800f0082 0x1b842a880ad0fa1 0x185c31184e50e5a 0x19d427381f50c32) (w 0x12ec407408986be 0x22e000800f002e 0x1b2c2ad80471101 0x232c033808904a6)) (q (w 0x1ce43b985e70536 0x186430b862112b2 0x19d401484e7019e 0x15fc0198296808f) (w 0x4a409386cb00c2 0x93c3d388e703d2 0x15440338131037a 0x1cb42ce86e10ee6))) (q (q (w 0x138c30c86170c46 0x55c02381f506be 0x11e0de88688067 0x22c048803308e9) (w 0x3c235800d076a 0x29c00880010082 0x600780170002 0x4400080850385)) (q (w 0x60078041002e 0x3400b80810051 0x6ec3d78670801f 0x139c30b84db0dc2) (w 0x10cc397805b03ea 0x133400780290582 0xce006800101b6 0x1c9405084550bb5)))))) (q (q (q (q (q (w 0xa401983010f76 0x36c00b84cd001e 0x1c92007c00d0002 0x3c07480e50086) (w 0x5c000800d0052 0x3c0348084801f 0x2392019c017001a 0x1bf4005404180d6)) (q (w 0x19e510863908fa 0x36c0068029056a 0x20600780170002 0x2043bc830500cd) (w 0x36c00680690052 0x20600780170002 0x1b3a019c0330d45 0x113c0cc83370682))) (q (q (w 0x187c2fd846b0066 0xac27386210bce 0x13941b1841d0016 0xaa451088bf008a) (w 0x7d40728517019e 0x1a438d80e90e4a 0x1bbc24e8889016a 0xa4040800f1346)) (q (w 0xae00b800d0002 0x1074015844b0065 0x187c2fd82a91442 0x1a438d872509ce) (w 0xa404080e9001e 0x19c0008017001a 0x3c03480810e36 0xae00b800d0052)))) (q (q (q (w 0x39407488bf0129 0xf3417f83e10192 0x23dc00880e5078e 0xa4007802b13f6) (w 0xe52007c017001a 0xce161802b874e 0x1bec37783d50b21 0xcc03788bb137a)) (q (w 0xb0c39280250a4a 0xce0008017001e 0xae4033c94d138d 0x3c0128001002e) (w 0x98c06d40338066 0x940068033138a 0xce0078001002e 0x5c019807b00c5))) (q (q (w 0xecc06d4033801e 0x6140054063938a 0x60c40a80170022 0x9400682c3098a) (w 0xcc00b8983001e 0x203a034c0110002 0xcc007801706a6 0x3c012806680f7)) (q (w 0x400b807b00d2 0xcc00780110faa 0x5c000800f00c6 0x3e05187ba8003) (w 0x10a000c0010d65 0x203425d871301ca 0x5c297852b00ea 0xa2019c0110002))))) (q (q (q (q (w 0x5c2978757001a 0x10e008800100ea 0xf3418c87631395 0x1d440684bb148e) (w 0x10c07280330022 0x5c000852f0a56 0x5c394852c8067 0x40088075001a)) (q (w 0x18e4e786e48087 0x98a033c0c90dc9 0x40088107001a 0x14ec2b740438086) (w 0x5c012801100ea 0x2912034c0010086 0x21b44c8407b8ac6 0x1932040c66b0cea))) (q (q (w 0x180c35a89870e1e 0x6ec04085c90c62 0x136c04185930b52 0xb7417483b10596) (w 0x282c15b84330526 0x1eea040c4a708c2 0x41c03a808102da 0x260c0348043004a)) (q (w 0x5c00880330686 0x1d400b86d30002 0x1212021c0110002 0xf1c12d8599111a) (w 0x233c218846108b2 0x10c41384bb0066 0x41c006801700ea 0x1942000c0110002)))) (q (q (q (w 0xaf40d3400d83e6 0x23ca008c00107fe 0x62400f401786ce 0x71c0ee893b00ae) (w 0xd841af86888067 0x1a619583dc8087 0x20620680010821 0x202041c89109fd)) (q (w 0x1ed4184408581d6 0x22e20c87b28113 0x2212048c42f0b61 0xa944ff4095839a) (w 0x1f6432440a1847e 0x2b60218822814f 0x19e205ac2571445 0x23e2021c0ad0086))) (q (q (w 0x2b6115822501ca 0x3d41f4875312c5 0x2ee32986bd0d3a 0xfd42ac89650cb9) (w 0xc540bb83e907e6 0x13fc20a841b04f2 0x1ce42f385511232 0x30631d863f0c82)) (q (w 0x16542ea882d09a5 0xfbc062c7770c7a 0x1af450980c4819f 0x61c3f740c58ca6) (w 0x36e00c83de81ab 0xe041bf86e5064e 0x71c002805101aa 0x12401888da81ab)))))))) (q (q (q (q (q (q (q (w 0x2e418b85450aea 0x140c27f837302f6 0x37e39c872d06c2 0x7842b1837b07b9) (w 0x11e441c40f1864e 0xf24265822b0b8e 0x116a07cc4d9047e 0x36428c40fb9372)) (q (w 0x1f7c075839881b3 0x314349410d91c2 0x110c06a800a818b 0x16fa06ac3a1047e) (w 0xf8c2cb88bd0bf6 0x199409287b90c6e 0xe0419388128223 0x35400580510227))) (q (q (w 0x4440e384430c5a 0x31435383a101c2 0x386298880081ab 0x356062870b01aa) (w 0x2ec03a80e10189 0x5744e440bb81aa 0x240444340c58032 0xf943ed40d580ba)) (q (w 0x44636d851481c3 0x202408bc85f05c9 0x48e1d082bd08c2 0x25aa093c9ed0be9) (w 0xc9c19183b10026 0x5f40b485f3003e 0x8ac2e387890206 0x14c0ed83b9011a)))) (q (q (q (w 0x71c120820503ba 0x1a22094c63b0b5e 0x114094867b0f8e 0x14bc35b41298d3e) (w 0x71c12081268257 0x1ac054816a824f 0x71c26d885d086e 0xcec08383a90016)) (q (w 0x8140ee804b00a6 0x9ac3a2406b838e 0x4b60e380a90b8e 0x14bc03580430251) (w 0x49c0ed810302fa 0x14c19d81070096 0x71c120820503ba 0x129c28c863d0b96))) (q (q (w 0x1b6c17e84370906 0x1a7c096802302d2 0x7c297812b00d6 0x49c081800b02fa) (w 0x76c19d810700a6 0x90410281dd0096 0xcac289406b838e 0x5f400f806b0a22)) (q (w 0x41c029804b024e 0x81419d81db03ba 0x1b92035c1c70482 0x7c03d80c90206) (w 0x71c48f81811036 0x90428885130656 0x19e00c80668193 0x7c3e280390fcd))))) (q (q (q (q (w 0x71c002806710fe 0x90428885130656 0x4ae1e881328253 0x144c09480c90002) (w 0x16437240c98482 0x1ec081817d00ce 0x94147833c80cf 0x2c277812d09b6)) (q (w 0x56400a81db01e2 0xf6c21d83d902fa 0x4ac48f80671036 0x14bc03581c70482) (w 0xf8c39e40678192 0x75417287150552 0x9ac26d80271172 0x13bc05188bb061e))) (q (q (w 0x8ac093801509da 0x60421d80330bea 0x90400e8019093a 0x324297806b038e) (w 0xc3a019c0670b46 0x249c36d407b8756 0x4a6194837c8207 0xeac2d181030946)) (q (w 0xc1a019c03300ce 0x207c135848b004e 0x2408280e50036 0x17d411580ad024e) (w 0x9040c48789023e 0x3e426d40ad838e 0x2b4522801b0032 0x14bc0e382410406)))) (q (q (q (w 0xcc08380670b46 0x35432740ad8192 0x1f6c32a40d58d02 0x35634f804301aa) (w 0x81c40f86f30455 0xcc05681dd00b2 0x71c12080670b46 0xd9c3ed403380d6)) (q (w 0x19e326869900b3 0x1a7c34d80590c9d 0xe425486e480b3 0x140e382410e82) (w 0x126c43e40ad8066 0x4ac37d89451292 0x14064852f0266 0x16207cc033000e))) (q (q (w 0x32429780f900d6 0x29c3a185e080b3 0x934081c6950d3e 0x14bc0358059015a) (w 0x103a02cc0f90192 0x9ac1158027007a 0xe843a582670f12 0x14bc0e382410fde)) (q (w 0x2b401980f90192 0x641ee8154807b 0x71c12086e5003a 0x6607c8033000a) (w 0x740c083dd0b45 0xd841f481ae820b 0x1aa433e869701ea 0x4140b584310c96)))))) (q (q (q (q (q (w 0x114103804f0456 0x1ac120803d0032 0x3e400280c90a5e 0x1640e3803309b6) (w 0x16606a8102809f 0x20f406ac3a5072d 0xdc2e3805904d6 0x71c1208019040e)) (q (w 0x3e4019852f00d6 0x66056824d0192 0x75401bc02704d5 0x741c0819f013e) (w 0x1b9449a84ed09de 0x64028803d03ba 0x140278447015a 0x71c064852f0066))) (q (q (w 0x4a428a40198482 0x14aa019c81b003e 0xf61d9852906aa 0x13e28c819b0a39) (w 0x245a028c89b0c79 0xeda02cc9130e42 0x6fc0e0853f05de 0x3260e38a7e815b)) (q (w 0x102c15e809b0051 0x20c35a409b8812 0x192a041c0f51416 0xf2a081c66d0aa6) (w 0x62408f4097812e 0x49e15082dc820b 0xa2094c5c509fd 0x207c288412b8816)))) (q (q (q (w 0x4c62b58910825f 0x104c049833105e5 0x394135413d85ea 0x1d3a0a1c22b044a) (w 0xc9c1c04145883e 0xe841ff89be8297 0xe405e82070152 0x26042778396817b)) (q (w 0x22ec014814d8812 0x894115814301ca 0x940a6826a82a3 0xa407680d4829b) (w 0x182c01c8227029a 0x78426d84370016 0x71c0a8878902ca 0x39405e8028829b))) (q (q (w 0x7743c482250456 0x2f60e3814d03b6 0xe431684430015 0x21820a6c1c70b8e) (w 0x10dc201801d060e 0x136c1cc811f020a 0x54601381c70886 0x744308107060d)) (q (w 0x47c08284370742 0x77422184db02a2 0x6a445d814d03c2 0x9c0b185c7044a) (w 0x218a05ec0bd038e 0x8aa082c1bd1186 0x9401b411f838e 0x1a3c02e8058806f))))) (q (q (q (q (w 0xf940e240598c9e 0x546102826e829b 0x35a08bc1170729 0x424506405380a6) (w 0x426124812e81af 0x1a628980690a21 0x178a07dc0fb08ad 0x19fc3a7412f8f36)) (q (w 0x149a0aac6690cf2 0x4120abc52901da 0xbb41754105849e 0x57e26082be82b3) (w 0x1ec07c87b110f5 0x8c45c87fe80f7 0x3e61a784cf042a 0x2220b0c2c10c49))) (q (q (w 0x22607c853d116e 0x62c28984ed03ed 0xc7c04484a3103e 0x22603d80750002) (w 0x1d416c82fb0291 0x1d2044c08900f6 0x1ec0998a43141a 0x2a07cc0890002)) (q (w 0x4cc52180f903d6 0x22403d80750002 0x6c40f82d88113 0x286412540898112) (w 0x3e6338868f0c9e 0x118403f81498d6e 0x1ec099841d00ea 0x59604487fd0002)))) (q (q (q (w 0x59410187dd0291 0x4cc04487fd083a 0x42044c07b0002 0x1d423086d300fe) (w 0x1f5c03a401180f6 0x226044807f80f6 0x3ea0b2c0f50c9d 0x13640e48a35056e)) (q (w 0x107403f814881f7 0x4cc00880fb09b6 0x118403d80750002 0x23ba008c07b00ea) (w 0x80c4fc81e30396 0x1fc1238011023a 0x4603d80890dde 0x1fd203dc5310f91))) (q (q (w 0x154043407f8756 0x22607688a2810f 0x21fa07dc52f09e5 0x143a099c51307b6) (w 0x4cc12186ed1036 0x1a8c48581b48293 0x211c31e85950fae 0x19c429786b71422)) (q (w 0x1ad41c3806b119a 0x1dd43f286f482d3 0x5ae35b86a313ae 0xf8c1f481190d35) (w 0x1adc0de81f102d6 0x1c24035852f0ce2 0x1a3c4b086610fd2 0x1ae3eb86b502d2))))))) (q (q (q (q (q (q (w 0x1aa08cc13f00e9 0x7642c987390fc6 0x29943ad413f8fae 0x7042ca87e103da) (w 0x244c158863d037e 0x14c427d4169883e 0x5ae03584fd0762 0x2860e380a11191)) (q (w 0x18bc0b6c27b0ad1 0xd842cf850307fa 0x5de011814282e3 0x5440258789025a) (w 0x5c411781dd03b6 0x5a434780a10d02 0x8140b581190d36 0x17e425984b5038e))) (q (q (w 0x4940f8813f083e 0x1adc33087d70d46 0x1422050c9d700d6 0xcac18e810f127a) (w 0x8bc11f85df03be 0x13f44648055108a 0x22aa08cc205038e 0x9dc13a833f01e6)) (q (w 0x15442d287b70eb6 0x18bc31a85ef0fc2 0x107c09281f10a06 0x12c3c489ea825b) (w 0x8bc0ee81db02d3 0x400d830d025a 0x5440b4401b838e 0x6c11f893b03ba)))) (q (q (q (w 0x1f5c3518205038e 0x284000813f0cc2 0x2b425b401b80d6 0x151c2b483e30c12) (w 0x1d6c253833f0a5a 0x1f8426b85a11042 0x1a6c28b862f0c52 0x2b620f824d0002)) (q (w 0x140c11784dd03b5 0x4643408361015a 0x4fc0928205038e 0x93405080010d36) (w 0x1ac00d825304aa 0x242c33087d70d46 0x1ae000869a8037 0x2861c383e51422))) (q (q (w 0x1a6a056ca9b0515 0x191a02cc6b700b2 0x46634286690e6e 0x19c4327824f0e6d) (w 0x6c327412d8d6a 0x3861b380e0827f 0x54634e83e50d25 0x2a2037c00500dd)) (q (w 0x1c0384005800a 0x1e00380a880e3 0x2a01cc0390015 0xec005403f807e) (w 0x12e025800a8077 0x2a026c04d0015 0x264005409f813e 0x26604f88f48017))))) (q (q (q (q (w 0x14a2054c0e70c25 0x37c48140e78a5e 0xfd448a40df8e5a 0x5ae3d6856682d3) (w 0x118408bc2bd022d 0x5c61d28747002a 0x2a320bec62f0fc5 0x3d420a85e10e4e)) (q (w 0x4cc045893082ff 0x4ce31c8a3c8117 0x23ea0c0c3fd12cd 0x1a0c1c7670966) (w 0x12003ca3f01c6 0x253a002c00701c6 0x6fc0484007852a 0x38e3f287848123))) (q (q (w 0x15f20c2ca5b0bd1 0x34401a8559041a 0x2dc20a85b10772 0xd62d78367071a) (w 0xd205bc4090255 0x1dcc2f3850302f6 0x186430b86210e72 0x255c1ca403587ca)) (q (w 0x49e15a812681a3 0x21a095c2390e75 0x10401440878402 0x412020c0b7134a) (w 0xd9c0e24105824a 0x6360d48a54830f 0x1d720c7c5950de9 0x97c05b41918efa)))) (q (q (q (w 0x15a20cdc5270a52 0x105a0cec3f707f6 0x16d41ac854707d6 0x9fc15783a505be) (w 0x1d6c14a868f0552 0x1f842f3843f002e 0x18bc31985ef0baa 0x49409f84ff01ea)) (q (w 0x12b425580010d36 0x1adc33086a3002a 0x1ad4505801b0d56 0x118423382690d42) (w 0x1a6c1b08104833f 0x185434086a30cc2 0x3c4037803e8343 0xaa416f871d0c4e))) (q (q (w 0x4942cb85fb0eb6 0x624351866103b2 0xc9422685130066 0x5408481a10f66) (w 0x55c0088467074a 0x14bc0cd86710812 0x1adc0cf84a7101a 0x14bc3f484610d42)) (q (w 0xeca019c6b7033e 0xcc04080e70032 0x67c2978157101a 0x9a2019c6b7094e) (w 0x5fa019c03308c2 0x1a6c1f4813f0032 0x10d451e403f8022 0x33c347406f8866)))))) (q (q (q (q (q (w 0xcc3f8813f0742 0x9a2078c4fd0a2e 0x3e2084c01b02e2 0x3e635584210036) (w 0x41c34d895d122d 0x3c427e8a0b01f2 0x4fc084868f00ba 0x3c401f86b481e3)) (q (w 0x1a8c2138104807f 0xe44340845d06c2 0x19840d280810bba 0x80c3388263007a) (w 0x13cc27a81ef0032 0x14bc40680e702ae 0x4b2078c0010d36 0x11b428240f983e6))) (q (q (w 0x261c2d487390b3a 0x4260de824f046a 0x3c435a879b0b51 0xfc35b84a70066) (w 0x3c4041412d8d56 0xfc35b84a70d56 0x234a041c13f0066 0x181c24a84b9084e)) (q (w 0xfac2b280210ab2 0x434d808307ce 0x64c13b8239046e 0x1ad40f9812d04f2) (w 0x3d425386ab01e2 0xcc01f86b7027e 0x18bc0c786a28043 0x282c33084ff0246)))) (q (q (q (w 0x1a0439a8203126a 0x1a3c0f9802106c2 0x1aac07886b501c2 0x434d84a70066) (w 0x8609f803f0d6e 0x5642c080930775 0xfac20a40838abe 0x18a42d080f50106)) (q (w 0x20e27f86330bce 0x20c1f382ed0251 0x9e411b82390326 0x13fc31a855104ee) (w 0x13540e08a0b01ea 0x1ad408481f30042 0x129c01986ab01e2 0xfc35b80010d36))) (q (q (w 0x1f6409f4021827e 0x14b41f1812f0107 0x3c435a8021049a 0xfc35b84a70d56) (w 0xd4440640218066 0x203404480e68067 0x12241a783068113 0x1341bf40e7890a)) (q (w 0x3c619182de809b 0x227a084c7d702e1 0x1f4414a8413026e 0x1664eb80588247) (w 0x4a632785530d1d 0x1982096c3e90d35 0x4be35b86a30bf2 0x16603a801b00b1))))) (q (q (q (q (w 0x16405e822f0b3d 0x2664338812f007e 0xfe35b801b0d6a 0x41c3eb88010641) (w 0x48a02cc53100ea 0x172c2ea85e70762 0x33c31e863f0c9e 0x1adc340868f0eea)) (q (w 0xfa083c0590d3e 0x16434f810708c2 0x95c07a80c0807f 0x4b432786150eea) (w 0xfc1d287e90176 0xfe35b853100b2 0x166004843901cd 0x31c04b83050bd1))) (q (q (w 0xfac47140978196 0x7c15a80f08177 0xe043078015147a 0x3061cf89ff1152) (w 0x227a073c62d1479 0xe72001c3b70006 0xcd420a40f1947e 0x48e1508380820f)) (q (w 0x4b626f83610f2d 0x2882097c2a106f9 0x4de21884bb02c2 0xce22b80330111) (w 0x118c09b80e10d1d 0x18ac3384089827e 0x22434484f702af 0x118c21881370002)))) (q (q (q (w 0x7140ab4089827e 0x1a4c34e815106ce 0x4dc000813f0112 0x118c21884bb0066) (w 0x2094316809e8113 0x48a09bc261044e 0x48e51a83ad00aa 0x1a3a002c0050731)) (q (w 0x193a0a6c13f029a 0x1a8a067c68f019e 0x40c3454151883e 0x55e52d83ca8207) (w 0xbfc4148097003d 0x25e05182271182 0x28c11687d30131 0x2984012800f01da))) (q (q (w 0xb5404b8896801f 0x3c53080ed01d6 0x57411e8176812f 0x19bc0008a61001e) (w 0x13fa007c0a3012e 0x62c3de40979092 0x225c4f2815d14ae 0x3c05f8305086e)) (q (w 0x3b414883cc8133 0x2404c81c71056 0x2601180a3001e 0x14da007c3ad0709) (w 0x3ac3c9405f80be 0x258c3f288dc8133 0x1a3c070869a8147 0x10cc3c640bf8c9e))))))))) (q (q (q (q (q (q (q (q (w 0x3b6050868e81c3 0x36a0acca3d06fd 0x49405140db803a 0x58620489a48147) (w 0xa3c09381470c4d 0x8c0404177873e 0x14c44374023804e 0x2060ae86e4804f)) (q (w 0x1a6288881f00d1 0x21a0bfc5610b1d 0x4e009820100a6 0x43c27087050889) (w 0xf440ad805880a7 0x25202cc3d91036 0x206c1e882450156 0x284345408787b2))) (q (q (w 0x8e011852c812b 0x121a055c4370c55 0x38c43a415b860e 0x60402786ca81c7) (w 0x129c3bf8020809f 0xdd414c80d88303 0x1754396863d0fa2 0x30c07e40d98ba6)) (q (w 0x119c27e807a8187 0x13f41b8803e80f7 0x2c4049403f80f6 0x35c4fe407b805e) (w 0x11644ba84da8127 0xe9408b40238046 0x2c63eb801508c2 0xaf41ca85210135)))) (q (q (q (w 0xfc0588801074a 0x18cc2f380828163 0x2c406bc0ed012e 0x1162044c03f0112) (w 0x12ec21880230126 0x19c04e86428047 0x1f64440802f0ff2 0xdd41b983b9014e)) (q (w 0x17bc2e585a10bce 0x25c31786290c66 0x434d83610046 0x1f5c05880ed007e) (w 0x20a011c4610112 0xbe076872d0bc6 0x29c1ac87cb113d 0x1c430540678826))) (q (q (w 0x1c6061820701de 0x220444782810279 0xdcc1db83b9014e 0x17542d085e706ea) (w 0x18bc31486330b96 0x8bc11f8503061a 0x202044c20b06c2 0x22441e822500e2)) (q (w 0x71c076869b0036 0xdc4000863908d6 0x130c260802904c2 0x332038c03f01ae) (w 0x121c18c89ab08f6 0x24d400e815d0312 0xa540ee86e503c2 0xbc1ba8373008a))))) (q (q (q (q (w 0x11ac31c801b0112 0x434d836106e2 0x1c401f81c701da 0x514327402f81ae) (w 0xd84351868f0036 0xbc33880010d36 0xbe01f802301da 0x1c60108aa1012d)) (q (w 0x95412983e702d9 0x140c48387f30c5e 0x107c03880bd045e 0x3e430a812501ea) (w 0x193c1d287470cc2 0x8c01786a30036 0xfc000869b06c2 0xb40f4402389fa))) (q (q (w 0x185c3938168805b 0x2da017c6210bce 0x15fc03d403f8986 0xa1c056802880e3) (w 0x10c44aa838310b2 0x1bc26d407b860a 0x1ee064807a8103 0x22608081bf03cd)) (q (w 0x4e1d680131089 0x24e20f818302d5 0x21a04ec12f02b1 0x3c408f408787b6) (w 0x10dc240834d0696 0x15451c40ad8872 0x250c1b283388163 0x6640f640bd89ca)))) (q (q (q (w 0x1962bb856500ca 0x1732016c0310059 0x15c401680490172 0xe6c0a1403180ca) (w 0x2e600c86b480cb 0xa5403340c38046 0x172c2ea85e70fa2 0x19e1fc863d0c7e)) (q (w 0x1464064c2a90301 0x17842ea87271062 0x12ec01940cd8bca 0x19c05340338862) (w 0x179c48b80a680cf 0x35e31786330baa 0x17542f38911014d 0x132053c63d0c7e))) (q (q (w 0xc6c1c1404d875e 0x120408f823f063a 0x3c60af88f881df 0x47c24389d9047d) (w 0x57410b86e481f3 0x3a407780f101f2 0x110c31581330bd2 0x44a074c1c70c5a)) (q (w 0x52c02640ef8742 0x3e60778073075e 0xe0a07ec52f0291 0x4061838423063a) (w 0x121c4ec89df003d 0x39407882190202 0x110c52d80390016 0x3a4110821f0c5a)))))) (q (q (q (q (q (w 0xbe44ec84868203 0x2c52d810107be 0xe407280f110f2 0x884221821f0c5a) (w 0xdc0ad410181d2 0x40407e86db07b2 0xe400580f110f2 0x394316844314b6)) (q (w 0xde074821f0442 0x136441d83df10f1 0xe0a072c037003e 0x298c4e4828307be) (w 0xdc43c892901ca 0xcac18e848681cb 0x8b2072c87901ca 0x71c074c62d0072))) (q (q (w 0x39601b84a101ca 0x3c63168a5b0459 0x3c426c892514c1 0x39601b84a101ca) (w 0x16ec0ab82230c59 0x212c4f28029069a 0x3f60b1815d0012 0x57401c821d0dc9)) (q (w 0x39401b84a10c5a 0x4cc07c85e88203 0x32c00f862d004a 0x3940ae8101044e) (w 0x39a012c0370942 0x140a073c0370942 0x3b429686b701ae 0x3bc02d899b010a)))) (q (q (q (w 0x9401480e70bd2 0x32c40d801f0d6a 0x3f434d816302ba 0x8bc250862d01ca) (w 0x9601b8101044e 0x14b435b80a70ee9 0x13402d807301d6 0x3f434d862d004a)) (q (w 0x3b401b84a101ca 0x4cc2f440858742 0x12843168101010a 0x18b40128159006e) (w 0x960e380370942 0x21601284730c55 0x295c373828d0009 0x89411484d914c2))) (q (q (w 0x3c41ef400582ba 0x57400e84430436 0xe8404280050486 0x1b9c1ef40a7806e) (w 0x7405388c114c2 0x214002824302ba 0x295a002c0370742 0x3a426c8a610512)) (q (w 0x574002837d1026 0x21422183a1006e 0x10dc17e8a96800b 0x298a00ec0390c5a) (w 0x2ac01cca610fd6 0x7c077801d014f 0x110c0128037000a 0xa843074005810a))))) (q (q (q (q (w 0x2c01c401d8742 0xdc2218005003a 0xdc0534005804a 0x134067401d804a) (w 0x27c0af86b7000a 0x94221801d0156 0x13612283de8073 0x1341ec87f70d69)) (q (w 0xe411786b70d3e 0x27c23f815f044a 0x2984531800b14b6 0xdc221801d0156) (w 0x1a040028025094e 0x1600c86b50046 0x6435a80230d01 0x135c210885a8017))) (q (q (w 0x5c32d401d8baa 0x5c405f40258c86 0x152201bc0010fae 0xfa43ba863b1092) (w 0xdc35a86b7000a 0x1cc0c240398032 0x28c42ee806f0866 0x1a6c004846109b6)) (q (w 0x71c01b85310072 0x2600c800b0fae 0x6611680a911a1 0x212400481910d6d) (w 0x42c00c4037800a 0x40e384db0182 0xe0406d8161145a 0x17bc21f82951266)))) (q (q (q (w 0x13f41d084ff0c5e 0x1cac42480370002 0x1400486a10016 0x24351400b8172) (w 0x1a6c09885fc8033 0x152c3db805d0002 0x1a3c0768661027e 0x8400c86a10016)) (q (w 0x1a044af8009000a 0x220c2d340058186 0x19c40de892b10ea 0x5343384009800a) (w 0x1a6c1b38387000a 0x1ad43bd86c68017 0x19c40088a0b0042 0x6600086b7000a))) (q (q (w 0xde182889700f5 0x28d401b83d1004d 0x642188a7709b6 0x2c0008005070e) (w 0x38c02e813e8017 0x1adc002867103de 0x18f42ea86fe8033 0xe1c0028671108e)) (q (w 0x2c00086b70142 0x3ec00c40278fae 0x3241c5401989f2 0xe1c06c80cd00ce) (w 0x23a01bc4610142 0x61c00e864d049e 0xcc034822f037a 0x28401b86b70a5e))))))) (q (q (q (q (q (q (w 0x1f5c00286710086 0x1a6c23083870016 0x16bc001401d804e 0x1464030863b10e2) (w 0x14bc35b80d9122e 0x24d416884f50302 0x1a6c02180a1003a 0xe1c0028671004e)) (q (w 0x6600584610032 0x19c400c81c50c8d 0x9c02180a1000a 0x661c3800b0fae) (w 0x18bc2ca87d70df1 0x6435a80230e7e 0x1433883870016 0x177412886468017))) (q (q (w 0x1433886b70a62 0x46200cc6b50046 0x8c0028671049e 0x2c347401d8d6a) (w 0x1c5c004400b8212 0x263f28008804f 0x1405a8615004d 0x28c33040278d6e)) (q (w 0x14bc34d86b70d46 0x1854005808b07a2 0x19c40de801b12be 0x140314033800a) (w 0x40b38018806f 0xcc01b80db0282 0x185431681330702 0x18e404e801b12be)))) (q (q (q (w 0x26438e40198756 0xce51a80f7056a 0x6600d83ab0032 0x92013c0ed004d) (w 0x16542ea8103102e 0x1a6c0be80050ce2 0x1435a80270002 0x2d400488d6804b)) (q (w 0x14045852f0d6e 0x257c30a80190016 0x257c00c80250036 0x153a004c00b0036) (w 0x6635a801d0046 0x760a881050cc1 0x219c06c841f136d 0x14bc35b869f10e2))) (q (q (w 0x18541b087dd0ec6 0x1433881ef0a9e 0x1d400d80190d36 0x21c2013c00b0012) (w 0x14bc35b83e902a2 0xde1b080050ce2 0xfa428e80510d45 0x6f434d86b7016a)) (q (w 0x20a01cc0050ce2 0x19c40de889b0bca 0x1363518361000a 0x741f180d50129) (w 0xf8c41b8527031a 0x19c401c803d009a 0x1a6c01b8361000a 0xdc3b180750032))))) (q (q (q (q (w 0x1a6c013801b0032 0x1a04005800900ea 0x843db40098012 0x1bd42cb85fb0d42) (w 0x19c40de80090016 0x19c41278615000a 0x55200cc661000a 0x1f74323804310ca)) (q (w 0x1400c820312be 0x761da80090016 0x940de89970e61 0x1fc42481ef016a) (w 0x1adc4af83ab0d6a 0x19c400080750022 0x6004800b000a 0x1d8c29786d50d6d))) (q (q (w 0x6f426b863d0032 0x2c35080050ce2 0x8c35a802106c2 0x24000869b003a) (w 0x600d800b0d46 0x2742002c3670b4d 0x2c44bb84af047e 0x14d2004c9ff064e)) (q (w 0x7d4006400b8002 0x241d1400d8002 0x2dc291882e8013 0x6615c802a8023) (w 0x6e30c80350a91 0x1aca00ec00108d1 0x429940218002 0x9600086628047)))) (q (q (q (w 0x1fb2013c0010411 0x4420402b8002 0xde00089fa806b 0x21a000c00108a5) (w 0xf644594039839a 0x10e0fa8020807b 0x62026c39f024d 0x48c01940198812)) (q (w 0x1461ea869a8067 0x1a6a02ec3d10d35 0x296c34d406187ae 0x19e1da830680c7) (w 0xca034c3b50615 0x7c40124033873e 0xda402f402583ea 0x16142b2819d071a))) (q (q (w 0x8202fc3670b06 0x1ce32780ed0c36 0x1d612e82730a35 0xb7c191834706b9) (w 0x27fc15e8809002a 0x8aa00ac39f1152 0x18e26c843700c6 0x38203dc10d0729)) (q (w 0x31c28a407f8542 0x20e00f881b06fe 0x26c01dc03b0b59 0x2dc2918521152a) (w 0x2140a9803a810b 0x148405b81b30136 0x231c08d80348077 0xad4305803d01ee)))))) (q (q (q (q (q (w 0x2161cf8397072a 0x4c4df8aa300d9 0xe7c4048397010a 0x189c0a381da80db) (w 0x474019804d056a 0xf41cf803b118e 0x28f4463861c8077 0xec00e802b009a)) (q (w 0x760b0803d06ba 0x1b2015c4a30105 0x4740f0801d803a 0xf4019802b118e) (w 0xfa42e7402b873e 0x3400980248077 0x4e0118512801b 0x1952007c2a5001d))) (q (q (w 0x29dc01540259236 0x1872015c39f013a 0xe7c04e802b004e 0x3441cb402b8a26) (w 0x3e02a800e809b 0x1c9c3998a710d61 0x13a430c86170bda 0x20e094867080db)) (q (w 0x1a52042c0dd0d1d 0x2d43998025002e 0x138c30b87270ee6 0x608e8000804b) (w 0x782043c1c70792 0xe404340018002 0x201cc3d91036 0x22a000c1e10236)))) (q (q (q (w 0x21435b408f8046 0x4c30b872700ba 0x1ea042c02109ce 0xaf400a806f08ca) (w 0x9a401d4015873e 0x8400686b7002a 0x214009805d06f6 0x3401c8024802b)) (q (w 0x4c00a805d0042 0xee51a8000804b 0x941cf83810542 0x5600a80131036) (w 0x17d405a4025908a 0xe0414a806d049a 0x1e24087802500ba 0xeb409180b112da))) (q (q (w 0x84006801500aa 0x16843b6868e802b 0x193403c868c804b 0x1d14046802480bb) (w 0x11bc0ca805e804b 0x16cc14e868f08e2 0xcbc0b981150b0e 0x941268a2d0112)) (q (w 0x17421f86e10bfe 0x1a8424685ed0ee6 0x1e2c041806b008a 0x1884311857b0aa2) (w 0x123435084e90c32 0x1a2012c6dd0dc2 0x28d403f8135063e 0x4e401284650102))))) (q (q (q (q (w 0x84035800d06e2 0xd3c3714025802a 0xc7c02ec069069a 0x2040e38a3500fe) (w 0x16c202fc01500d6 0x76c0dd81c7000a 0x17c350878b021e 0x9401384e90c32)) (q (w 0x8400686dd0dc2 0x145400a848d00d6 0x1fa002c0150056 0x136c51e81c700ba) (w 0x96035806f14ee 0xedc1b7836d0a85 0x4542c385b3053a 0x16bc07f8441087e))) (q (q (w 0x5dc30c8a3d0bda 0xd40ed84e10272 0x1ecc1f1848d0312 0xd7401984db009a) (w 0x1cc3508161003a 0xf641bc816f004a 0x341b880051036 0x1600a806b0042)) (q (w 0xa94150803b0945 0x20a00ac5150706 0x13a430b801d8dc2 0xe4000c0010066) (w 0x8400680151036 0x1c1c04005800a 0x48c4b6810f0ec2 0x840028055075a)))) (q (q (q (w 0x28d402981e0800b 0x341c182950542 0x15c28a848d0042 0x12003c0050222) (w 0x57c0624015811e 0x1b72012c1c7026e 0xcc26d401d803a 0x10dc00a8025003a)) (q (w 0x16440d8021147a 0x14003808b0a16 0x191400b866a803b 0x740438000804f) (w 0xf6440d8021001a 0x1c045850b00b2 0x10744a74001800a 0x2343b6401d804a))) (q (q (w 0x169c488805b0bd2 0x16bc3708773003a 0x1ac27486190c2e 0x1040338a7c803b) (w 0xa54150801d0032 0x142c08d83810de2 0x1ac003881b07b2 0x784058810f002a)) (q (w 0x402a83ad0246 0x8400680050116 0x162d586548003 0x143ac87bf0c91) (w 0x185c31187270aa2 0x84006803d09c6 0x90405a88c7045e 0x93c01340058002)))))))) (q (q (q (q (q (q (w 0x269c27386170ee6 0x84002806b007a 0x44638241045e 0x446383d9001e) (w 0x16079875e8003 0x1e4b982070f89 0x9da006c36110d5 0x20ca007c27902ea)) (q (w 0x9040094015857a 0x7612085108027 0x136c00384330095 0xcac00f814114ee) (w 0x207c12081c70026 0x1e011801d0002 0x1b7c35b80ed1519 0x8c409d84908027))) (q (q (w 0x9e4007807d0466 0x193c0b281ff0f82 0xe541ce83a700b6 0x17b42bd8551057a) (w 0x12c430c86210c46 0x146c03a83e30b1a 0x185c393825d0a3a 0x1aac05a867109be)) (q (w 0x1e00386b70026 0x1adc00382690ea9 0x48400a40078042 0x18402889ac8027) (w 0x1c402740159262 0x1f0c1f4812d1162 0x18642d7801504ba 0x1c9c2f3874d09be)))) (q (q (q (w 0x1a0426f86170c42 0x1c01186b70002 0xc405e40078042 0x762e1835a802b) (w 0x13c200fc4d504c9 0x17042a081070aea 0x341b9801f0532 0x24448485b10bce)) (q (w 0x27dc30c86210e5a 0x10c27383610842 0x1c03586810d56 0x4340401f8002) (w 0x9633b86a28047 0x223c024801d0ae9 0x5c3e780050e46 0x1a3c3b9836107ca))) (q (q (w 0x34012843d0d46 0x10941b0837306ea 0xdd40228905021e 0x188439685fb0bce) (w 0x137c30c861f0c2e 0x1c00f806b06c2 0x3d42b640058046 0x64056864b06ae)) (q (w 0x66c00882b90c56 0x1e7c4ad400d838e 0x3420f86cf089e 0xcbc0cd8011005a) (w 0x71c02281dd03de 0x1b842f383750176 0x188414c872d0bf6 0x1e0c30c861f0c2e))))) (q (q (q (q (w 0x14b4014824d09be 0x66c00884251376 0x71c09b815f000a 0x7c03583610482) (w 0x1b12002c023000e 0x1a3c0de888f0006 0x16bc1b0867101da 0x7d41b0872d06ea)) (q (w 0x137c30c86170ee6 0x19c400980a48007 0x1a8a006c0070976 0xc0068671008e) (w 0xd8426f86170dc2 0x4340800700d6 0x60108005003e 0xe26f80df0c31))) (q (q (w 0x126428081790881 0x1e0958092800b 0x9643e6817f001d 0x188c2a8800701a6) (w 0x107c2f68739000a 0x17ec0cb86190f5a 0x138430b87270c3e 0x1e00086b4800b)) (q (w 0x282a005c0010015 0x401b400d8002 0x26040cd8a2d007e 0x2444057875e8003) (w 0x2c000400f8eda 0x4e54984e08023 0x1a001c0030d01 0x193a009c1f50026)))) (q (q (q (w 0x5428d401783fe 0x258c21c8062802b 0x1e2435b872700ca 0x8fc1e480010c2e) (w 0xc9c246800d09c2 0x229c4f1814f03ea 0x4c0e380550012 0x95c00a40018016)) (q (w 0x15443a6807703ea 0x1cb439386e10bce 0x186430b86210c46 0x1adc34084df005e) (w 0x26000838700d6 0x400480770005 0xedc18885448003 0xd9c059858102f6))) (q (q (w 0x1db4007850307ca 0x4c105868f09fe 0x4136868e8007 0xa004c06b0d6e) (w 0x1ce42d787730bce 0x137c30c86170c42 0x5aa000c0090002 0x1a001c6a30932)) (q (w 0x5c00240018002 0x4e400086a30d6e 0x260088012800b 0x24347801b09bd) (w 0x1ac3518497083e 0x53c42480050013 0xfd41f98002800b 0x1ce435b87751232)))))) (q (w 0x187c2fd873909fe 0x138430c86170e4e 0x14e2001c001002e 0xa005c84903f6) (w 0x40fd85390012 0x14000800b000a 0x3 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15436062841),(3,124),(9,1523833),(16,120),(75,25503285373),(530,15772475579),(924,3416445)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2458785 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (w 0x25c00084250025 0x1c26f86190e72 0x42 0x0)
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h32 h44 h46 h48 h50 h52 h56 h58 h59 h61 h64 h90 h100 h105 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u91 := (R u27 Z1322 27)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u90 Z1415 90),Z2420,Z3803⟩,⟨Z567,(R u1 Z1647 1),Z2745,(R (R Z4119 u56 56) u120 120)⟩,⟨(R u1 Z795 1),Z1889,(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z795 1)⟩,⟨(R u70 Z1093 70),(R (R Z2167 u105 105) u122 122),Z3446,(R u70 Z1093 70)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1468,(R u57 (R u50 Z2493 50) 57),Z3863⟩,⟨Z619,(R u100 Z1721 100),(R (R Z2801 u114 114) u120 120),Z4153⟩,⟨Z898,(R u70 Z1944 70),Z3245,Z898⟩,⟨(R u71 Z1150 71),Z2252,Z3596,(R u71 Z1150 71)⟩⟩,⟨⟨(R u65 Z411 65),(R u90 Z1514 90),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3886⟩,⟨(R u70 Z668 70),Z1786,Z2846,(R u70 Z668 70)⟩,⟨Z985,(R u7 Z1978 7),Z3323,Z985⟩,⟨(R u57 (R u27 Z1232 27) 57),Z2311,Z3691,(R u57 (R u27 Z1232 27) 57)⟩⟩,⟨⟨(R u27 Z490 27),Z1576,(R u100 Z2681 100),(R (R Z4044 u56 56) u120 120)⟩,⟨(R u71 Z721 71),(R u100 Z1848 100),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u71 Z721 71)⟩,⟨Z1043,(R u57 Z2070 57),Z3378,Z1043⟩,⟨(R (R u90 Z1320 90) u122 122),(R Z2381 u112 112),Z3758,(R (R u90 Z1320 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1426 u91 91) u96 96),Z2425,Z3825⟩,⟨Z578,(R u65 Z1673 65),(R Z2751 u125 125),Z4123⟩,⟨(R u65 Z832 65),(R Z1901 u69 69),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u65 Z832 65)⟩,⟨(R u70 Z1102 70),Z2188,Z3505,(R u70 Z1102 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1478 u125 125),(R u57 Z2502 57),Z3873⟩,⟨(R Z628 u69 69),Z1746,Z2817,Z4157⟩,⟨(R u27 Z916 27),(R u70 Z1950 70),(R (R Z3259 u123 123) u125 125),(R u27 Z916 27)⟩,⟨(R u71 Z1156 71),Z2259,Z3615,(R u71 Z1156 71)⟩⟩,⟨⟨(R (R Z442 u2 2) u26 26),(R u90 Z1526 90),Z2613,Z4022⟩,⟨(R u70 Z677 70),(R u100 Z1828 100),(R Z2853 u120 120),(R u70 Z677 70)⟩,⟨Z998,(R u71 Z1994 71),Z3331,Z998⟩,⟨(R u121 (R u90 Z1251 90) 121),(R Z2326 u125 125),Z3708,(R u121 (R u90 Z1251 90) 121)⟩⟩,⟨⟨Z504,(R Z1584 u96 96),(R (R Z2695 u114 114) u120 120),Z4079⟩,⟨(R u71 Z729 71),Z1852,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u71 Z729 71)⟩,⟨(R Z1053 u69 69),(R u57 Z2078 57),Z3385,(R Z1053 u69 69)⟩,⟨(R (R u27 Z1345 27) u59 59),(R u48 Z2385 48),Z3763,(R (R u27 Z1345 27) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R Z1450 u61 61),(R Z2433 u112 112),Z3837⟩,⟨Z599,(R u65 Z1685 65),(R u50 Z2759 50),Z4129⟩,⟨(R u50 Z849 50),(R u6 Z1915 6),(R (R Z3206 u122 122) u125 125),(R u50 Z849 50)⟩,⟨(R u7 Z1118 7),Z2201,Z3572,(R u7 Z1118 7)⟩⟩,⟨⟨(R u1 Z376 1),(R u32 Z1483 32),(R u121 Z2525 121),Z3877⟩,⟨(R u6 Z638 6),(R (R Z1769 u3 3) u36 36),Z2821,Z4161⟩,⟨Z931,(R u7 Z1962 7),(R (R (R Z3314 u96 96) u112 112) u120 120),Z931⟩,⟨(R (R Z1186 u8 8) u56 56),(R u100 Z2269 100),Z3629,(R (R Z1186 u8 8) u56 56)⟩⟩,⟨⟨(R u90 Z457 90),(R u32 Z1538 32),(R Z2620 u59 59),Z4029⟩,⟨(R u7 Z691 7),(R u100 Z1834 100),(R Z2857 u120 120),(R u7 Z691 7)⟩,⟨Z1022,(R u71 Z2002 71),Z3339,Z1022⟩,⟨(R u90 Z1298 90),Z2361,Z3716,(R u90 Z1298 90)⟩⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R u32 Z1593 32),(R Z2725 u61 61),(R (R Z4086 u56 56) u120 120)⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1874 u5 5),Z3098,(R u48 (R u32 Z749 32) 48)⟩,⟨(R u6 Z1060 6),Z2117,Z3412,(R u6 Z1060 6)⟩,⟨(R u32 (R u27 Z1380 27) 32),(R u48 Z2389 48),Z3780,(R u32 (R u27 Z1380 27) 32)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1457,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3859⟩,⟨Z612,(R u50 Z1701 50),(R u50 Z2771 50),Z4135⟩,⟨(R u90 Z873 90),(R u70 Z1935 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u90 Z873 90)⟩,⟨(R u7 Z1129 7),(R (R Z2220 u105 105) u123 123),Z3578,(R u7 Z1129 7)⟩⟩,⟨⟨(R u65 Z399 65),(R u32 Z1497 32),(R u121 Z2532 121),Z3881⟩,⟨(R u6 Z650 6),(R u100 Z1777 100),(R Z2831 u56 56),Z4165⟩,⟨Z951,(R u7 Z1971 7),Z3318,Z951⟩,⟨(R (R (R Z1215 u72 72) u96 96) u120 120),(R (R Z2299 u46 46) u61 61),Z3665,(R (R (R Z1215 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R Z469 u66 66),(R u32 Z1544 32),(R Z2642 u123 123),Z4037⟩,⟨(R u7 Z700 7),(R u100 Z1841 100),(R u121 Z2943 121),(R u7 Z700 7)⟩,⟨Z1035,Z2011,Z3372,Z1035⟩,⟨(R u90 Z1312 90),Z2372,Z3733,(R u90 Z1312 90)⟩⟩,⟨⟨(R Z550 u44 44),(R (R u32 Z1612 32) u64 64),Z2733,Z4113⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1881,(R (R Z3102 u122 122) u123 123),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,⟨(R u6 Z1074 6),Z2156,Z3425,(R u6 Z1074 6)⟩,⟨(R u27 Z1384 27),Z2394,Z3787,(R u27 Z1384 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u90 Z1416 90),Z2421,Z3806⟩,⟨Z569,(R u1 Z1659 1),(R Z2747 u125 125),Z4120⟩,⟨(R u65 Z824 65),Z1892,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R u65 Z824 65)⟩,⟨(R u70 Z1095 70),(R (R Z2168 u105 105) u122 122),Z3488,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1471,(R u57 (R u50 Z2496 50) 57),Z3864⟩,⟨Z622,Z1724,(R (R Z2802 u114 114) u120 120),(R (R Z4154 u56 56) u120 120)⟩,⟨Z905,(R u70 Z1946 70),Z3247,Z905⟩,⟨(R u71 Z1152 71),Z2253,Z3602,(R u71 Z1152 71)⟩⟩,⟨⟨(R Z417 u105 105),Z1516,(R (R (R u50 Z2565 50) u52 52) u58 58),Z4015⟩,⟨(R u70 Z670 70),Z1789,Z2847,(R u70 Z670 70)⟩,⟨Z994,(R u71 Z1988 71),Z3325,Z994⟩,⟨(R u57 Z1234 57),Z2317,Z3692,(R u57 Z1234 57)⟩⟩,⟨⟨(R u27 Z493 27),(R (R Z1581 u91 91) u96 96),Z2682,Z4045⟩,⟨(R u71 Z723 71),(R u100 Z1849 100),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u71 Z723 71)⟩,⟨Z1045,(R u57 Z2072 57),Z3380,Z1045⟩,⟨(R (R u90 Z1321 90) u122 122),Z2382,Z3759,(R (R u90 Z1321 90) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1428,Z2427,Z3830⟩,⟨Z579,(R u65 Z1676 65),(R Z2752 u125 125),Z4126⟩,⟨(R u65 Z837 65),(R Z1902 u69 69),Z3198,(R u65 Z837 65)⟩,⟨(R u70 Z1103 70),(R (R Z2191 u44 44) u59 59),Z3512,(R u70 Z1103 70)⟩⟩,⟨⟨Z368,(R Z1479 u125 125),(R u57 Z2503 57),Z3874⟩,⟨(R Z631 u69 69),Z1760,Z2818,(R (R Z4158 u56 56) u120 120)⟩,⟨(R Z921 u3 3),(R u70 Z1951 70),(R (R Z3260 u123 123) u125 125),(R Z921 u3 3)⟩,⟨Z1158,(R u100 Z2263 100),Z3616,Z1158⟩⟩,⟨⟨(R u90 Z450 90),(R Z1531 u96 96),(R (R Z2615 u52 52) u59 59),Z4026⟩,⟨(R u70 Z679 70),(R u100 Z1829 100),(R Z2854 u120 120),(R u70 Z679 70)⟩,⟨Z1000,(R u71 Z1997 71),Z3333,Z1000⟩,⟨(R u121 (R u90 Z1252 90) 121),(R (R Z2327 u105 105) u125 125),Z3710,(R u121 (R u90 Z1252 90) 121)⟩⟩,⟨⟨Z507,(R (R Z1585 u91 91) u96 96),Z2700,Z4080⟩,⟨(R u71 Z730 71),Z1860,Z3095,(R u71 Z730 71)⟩,⟨(R Z1055 u69 69),(R u57 Z2080 57),Z3386,(R Z1055 u69 69)⟩,⟨(R (R u27 Z1346 27) u59 59),(R u48 Z2386 48),Z3775,(R (R u27 Z1346 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z1451 u61 61),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3839⟩,⟨(R Z601 u5 5),(R Z1687 u105 105),(R u50 Z2760 50),Z4130⟩,⟨(R u50 Z858 50),(R u6 Z1918 6),(R (R Z3207 u122 122) u125 125),(R u50 Z858 50)⟩,⟨(R u7 Z1120 7),Z2214,Z3574,(R u7 Z1120 7)⟩⟩,⟨⟨(R u1 Z379 1),(R u32 Z1484 32),(R u121 Z2528 121),Z3878⟩,⟨(R u6 Z641 6),(R u100 Z1773 100),Z2823,(R (R Z4162 u56 56) u120 120)⟩,⟨Z937,(R u7 Z1965 7),(R (R (R Z3315 u96 96) u112 112) u120 120),Z937⟩,⟨Z1190,(R Z2272 u112 112),Z3639,Z1190⟩⟩,⟨⟨(R u90 Z459 90),(R u32 (R u27 Z1539 27) 32),Z2624,Z4030⟩,⟨(R u7 Z694 7),(R u100 Z1835 100),(R u57 Z2927 57),(R u7 Z694 7)⟩,⟨Z1031,(R u71 Z2003 71),Z3341,Z1031⟩,⟨(R u90 Z1301 90),Z2362,Z3718,(R u90 Z1301 90)⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R u32 Z1599 32),Z2727,Z4087⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z1875 u5 5),(R (R Z3099 u122 122) u123 123),(R u48 (R u32 Z755 32) 48)⟩,⟨(R u6 Z1069 6),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3415,(R u6 Z1069 6)⟩,⟨(R u32 (R u27 Z1381 27) 32),(R u48 Z2390 48),Z3782,(R u32 (R u27 Z1381 27) 32)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1460,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3860⟩,⟨Z613,(R u50 Z1710 50),Z2787,(R (R Z4136 u56 56) u120 120)⟩,⟨(R u90 Z876 90),(R u70 Z1938 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u90 Z876 90)⟩,⟨(R u7 Z1130 7),(R Z2221 u123 123),Z3589,(R u7 Z1130 7)⟩⟩,⟨⟨(R u65 Z402 65),(R Z1506 u26 26),(R Z2537 u114 114),Z3882⟩,⟨(R u70 Z661 70),(R u100 Z1778 100),Z2843,Z4166⟩,⟨Z963,(R u7 Z1974 7),Z3319,Z963⟩,⟨Z1216,(R (R Z2301 u46 46) u61 61),Z3666,Z1216⟩⟩,⟨⟨Z474,(R u27 Z1547 27),(R Z2644 u123 123),Z4038⟩,⟨(R u71 Z714 71),(R u100 Z1845 100),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 Z714 71)⟩,⟨Z1037,(R (R (R Z2034 u8 8) u36 36) u56 56),Z3373,Z1037⟩,⟨(R (R u90 Z1317 90) u122 122),Z2374,Z3735,(R (R u90 Z1317 90) u122 122)⟩⟩,⟨⟨(R Z551 u44 44),(R (R u32 Z1613 32) u64 64),Z2736,Z4114⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1883,(R Z3103 u123 123),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,⟨(R u6 Z1077 6),Z2161,Z3437,(R u6 Z1077 6)⟩,⟨(R u27 Z1385 27),Z2395,Z3789,(R u27 Z1385 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u90 Z1417 90),Z2422,Z3823⟩,⟨Z575,Z1661,(R Z2748 u125 125),Z4121⟩,⟨(R u65 Z828 65),Z1895,(R (R (R Z3182 u46 46) u61 61) u64 64),(R u65 Z828 65)⟩,⟨(R u70 Z1097 70),(R Z2169 u122 122),Z3491,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1476 u125 125),(R u57 (R u50 Z2497 50) 57),Z3866⟩,⟨Z625,(R u100 Z1730 100),(R (R Z2805 u114 114) u120 120),Z4155⟩,⟨(R u27 Z907 27),(R u70 Z1947 70),Z3257,(R u27 Z907 27)⟩,⟨(R u71 Z1153 71),(R u100 Z2257 100),Z3613,(R u71 Z1153 71)⟩⟩,⟨⟨Z421,Z1517,(R (R (R u50 Z2567 50) u52 52) u58 58),Z4018⟩,⟨(R u70 Z674 70),(R Z1798 u67 67),Z2849,(R u70 Z674 70)⟩,⟨Z995,(R u71 Z1991 71),Z3327,Z995⟩,⟨(R u57 Z1235 57),(R (R Z2323 u105 105) u125 125),Z3696,(R u57 Z1235 57)⟩⟩,⟨⟨(R Z496 u3 3),(R (R Z1582 u91 91) u96 96),(R u100 Z2683 100),Z4046⟩,⟨(R u71 Z726 71),(R u100 Z1850 100),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u71 Z726 71)⟩,⟨Z1048,(R u57 Z2074 57),Z3382,Z1048⟩,⟨(R u27 Z1336 27),(R u48 Z2383 48),Z3760,(R u27 Z1336 27)⟩⟩⟩,⟨⟨⟨Z141,Z1434,(R Z2430 u112 112),Z3833⟩,⟨Z580,(R u65 Z1679 65),Z2753,Z4127⟩,⟨Z840,Z1905,Z3200,Z840⟩,⟨Z1105,(R (R Z2193 u44 44) u59 59),Z3545,Z1105⟩⟩,⟨⟨(R u1 Z370 1),(R Z1480 u125 125),(R u57 Z2505 57),Z3875⟩,⟨Z633,Z1763,Z2819,Z4159⟩,⟨Z925,Z1952,(R (R Z3263 u123 123) u125 125),Z925⟩,⟨(R u32 Z1168 32),(R u100 Z2264 100),Z3619,(R u32 Z1168 32)⟩⟩,⟨⟨Z451,Z1534,(R (R Z2616 u52 52) u59 59),Z4027⟩,⟨Z682,(R u100 Z1830 100),(R Z2855 u120 120),Z682⟩,⟨Z1004,(R u71 Z1999 71),Z3335,Z1004⟩,⟨(R u121 Z1260 121),(R (R Z2328 u105 105) u125 125),Z3712,(R u121 Z1260 121)⟩⟩,⟨⟨Z513,(R u32 Z1588 32),Z2704,Z4084⟩,⟨(R u71 Z732 71),Z1866,Z3096,(R u71 Z732 71)⟩,⟨(R Z1056 u69 69),(R u57 Z2081 57),Z3388,(R Z1056 u69 69)⟩,⟨(R (R u27 Z1347 27) u59 59),(R u48 Z2387 48),Z3776,(R (R u27 Z1347 27) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1454 u61 61),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3854⟩,⟨(R Z602 u5 5),Z1693,Z2761,Z4131⟩,⟨(R (R Z866 u2 2) u26 26),(R u6 Z1921 6),(R (R Z3209 u122 122) u125 125),(R (R Z866 u2 2) u26 26)⟩,⟨(R u7 Z1126 7),(R (R Z2217 u105 105) u123 123),Z3575,(R u7 Z1126 7)⟩⟩,⟨⟨(R u1 Z382 1),(R u32 Z1485 32),(R u121 Z2529 121),Z3879⟩,⟨(R u6 Z644 6),(R u100 Z1774 100),Z2824,(R (R Z4163 u56 56) u120 120)⟩,⟨(R (R Z945 u67 67) u91 91),(R u7 Z1967 7),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z945 u67 67) u91 91)⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),Z2276,Z3651,(R (R (R Z1213 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u90 Z463 90),(R u32 (R u27 Z1540 27) 32),Z2632,Z4031⟩,⟨(R u7 Z695 7),(R u100 Z1837 100),(R u57 Z2928 57),(R u7 Z695 7)⟩,⟨Z1032,(R u71 Z2004 71),Z3353,Z1032⟩,⟨(R u90 Z1307 90),Z2363,Z3719,(R u90 Z1307 90)⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R (R u32 Z1609 32) u64 64),Z2729,Z4088⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z1876 u5 5),(R (R Z3100 u122 122) u123 123),(R u48 (R u32 Z758 32) 48)⟩,⟨(R u6 Z1071 6),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3417,(R u6 Z1071 6)⟩,⟨(R u32 (R u27 Z1382 27) 32),(R u48 Z2392 48),Z3784,(R u32 (R u27 Z1382 27) 32)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1462,Z2488,Z3861⟩,⟨Z616,(R (R Z1715 u2 2) u36 36),Z2788,Z4138⟩,⟨(R u90 Z882 90),(R u70 Z1940 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u90 Z882 90)⟩,⟨(R u71 Z1144 71),(R (R Z2222 u105 105) u123 123),Z3591,(R u71 Z1144 71)⟩⟩,⟨⟨(R u65 Z405 65),(R u90 Z1512 90),(R u50 Z2547 50),Z3883⟩,⟨(R u70 Z664 70),(R u100 Z1780 100),Z2844,Z4167⟩,⟨(R Z977 u52 52),(R u7 Z1976 7),Z3320,(R Z977 u52 52)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2304,Z3670,(R u57 (R u27 Z1229 27) 57)⟩⟩,⟨⟨(R u27 Z484 27),(R u27 Z1553 27),(R Z2645 u123 123),Z4039⟩,⟨(R u71 Z717 71),(R u100 Z1846 100),Z3052,(R u71 Z717 71)⟩,⟨Z1039,(R (R (R Z2061 u72 72) u112 112) u120 120),Z3375,Z1039⟩,⟨(R (R u90 Z1318 90) u122 122),(R Z2377 u112 112),Z3737,(R (R u90 Z1318 90) u122 122)⟩⟩,⟨⟨(R Z552 u44 44),Z1640,Z2738,Z4117⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1884,Z3158,(R (R (R Z791 u72 72) u96 96) u112 112)⟩,⟨(R u70 Z1089 70),(R (R Z2164 u105 105) u122 122),Z3441,(R u70 Z1089 70)⟩,⟨(R u32 Z1393 32),Z2398,Z3791,(R u32 Z1393 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1421,Z2424,Z3824⟩,⟨Z577,(R u65 Z1670 65),(R Z2750 u125 125),Z4122⟩,⟨(R u65 Z830 65),(R Z1900 u69 69),(R (R (R Z3183 u46 46) u58 58) u61 61),(R u65 Z830 65)⟩,⟨(R u70 Z1100 70),Z2170,Z3495,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1477 u125 125),(R u57 Z2499 57),Z3868⟩,⟨(R Z627 u69 69),(R (R Z1744 u66 66) u114 114),Z2806,Z4156⟩,⟨(R u27 Z913 27),(R u70 Z1949 70),(R (R Z3258 u123 123) u125 125),(R u27 Z913 27)⟩,⟨(R u71 Z1155 71),(R u100 Z2258 100),Z3614,(R u71 Z1155 71)⟩⟩,⟨⟨Z428,(R u90 Z1525 90),Z2594,Z4021⟩,⟨(R u70 Z676 70),(R u100 Z1827 100),Z2850,(R u70 Z676 70)⟩,⟨Z997,(R u71 Z1993 71),Z3328,Z997⟩,⟨(R u121 (R u90 Z1249 90) 121),(R (R Z2325 u105 105) u125 125),Z3707,(R u121 (R u90 Z1249 90) 121)⟩⟩,⟨⟨Z501,(R (R Z1583 u91 91) u96 96),(R u100 Z2693 100),Z4047⟩,⟨(R u71 Z727 71),(R u100 Z1851 100),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R u71 Z727 71)⟩,⟨(R Z1051 u69 69),(R u57 Z2076 57),Z3384,(R Z1051 u69 69)⟩,⟨(R (R u27 Z1344 27) u59 59),(R u48 Z2384 48),Z3762,(R (R u27 Z1344 27) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z1449,(R Z2432 u112 112),Z3835⟩,⟨Z590,(R u65 Z1682 65),(R u50 Z2758 50),(R (R Z4128 u56 56) u120 120)⟩,⟨Z845,(R u6 Z1912 6),(R (R Z3205 u122 122) u125 125),Z845⟩,⟨Z1110,(R (R Z2194 u44 44) u59 59),Z3550,Z1110⟩⟩,⟨⟨(R u1 Z373 1),Z1481,(R u57 Z2506 57),Z3876⟩,⟨(R u6 Z635 6),(R (R Z1768 u3 3) u36 36),Z2820,Z4160⟩,⟨Z928,Z1958,Z3291,Z928⟩,⟨(R u32 Z1174 32),Z2265,Z3620,(R u32 Z1174 32)⟩⟩,⟨⟨(R u90 Z453 90),(R u32 (R u27 Z1535 27) 32),(R (R Z2618 u52 52) u59 59),(R (R Z4028 u56 56) u120 120)⟩,⟨Z686,(R u100 Z1833 100),(R Z2856 u120 120),Z686⟩,⟨Z1013,(R u71 Z2000 71),Z3337,Z1013⟩,⟨(R u121 Z1261 121),Z2360,Z3713,(R u121 Z1261 121)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R u32 Z1590 32),(R Z2721 u61 61),Z4085⟩,⟨Z735,Z1869,Z3097,Z735⟩,⟨Z1057,(R u57 Z2083 57),Z3390,Z1057⟩,⟨Z1375,(R u48 Z2388 48),Z3778,Z1375⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1456,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3858⟩,⟨Z610,Z1698,(R u50 Z2770 50),Z4134⟩,⟨Z872,(R u6 Z1924 6),Z3211,Z872⟩,⟨(R u7 Z1127 7),(R (R Z2219 u105 105) u123 123),Z3577,(R u7 Z1127 7)⟩⟩,⟨⟨(R u65 Z396 65),(R u32 Z1496 32),(R u121 Z2531 121),Z3880⟩,⟨(R u6 Z647 6),(R u100 Z1775 100),(R Z2830 u56 56),(R (R Z4164 u56 56) u120 120)⟩,⟨(R (R Z948 u67 67) u91 91),(R u7 Z1968 7),Z3317,(R (R Z948 u67 67) u91 91)⟩,⟨(R (R (R Z1214 u72 72) u96 96) u120 120),(R (R Z2297 u46 46) u61 61),Z3663,(R (R (R Z1214 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u90 Z466 90),(R u32 (R u27 Z1541 27) 32),(R Z2641 u123 123),Z4034⟩,⟨(R u7 Z697 7),(R u100 Z1839 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u7 Z697 7)⟩,⟨Z1034,Z2005,Z3357,Z1034⟩,⟨(R u90 Z1309 90),Z2365,Z3722,(R u90 Z1309 90)⟩⟩,⟨⟨Z527,(R (R u32 Z1610 32) u64 64),Z2732,Z4089⟩,⟨(R (R Z787 u72 72) u112 112),Z1880,(R (R Z3101 u122 122) u123 123),(R (R Z787 u72 72) u112 112)⟩,⟨(R u6 Z1073 6),Z2154,Z3422,(R u6 Z1073 6)⟩,⟨(R u27 Z1383 27),Z2393,Z3786,(R u27 Z1383 27)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1466,(R u57 (R u50 Z2490 50) 57),Z3862⟩,⟨Z618,(R u100 Z1720 100),(R (R Z2800 u114 114) u120 120),Z4139⟩,⟨(R (R Z894 u66 66) u114 114),(R u70 Z1941 70),(R (R Z3236 u59 59) u64 64),(R (R Z894 u66 66) u114 114)⟩,⟨(R u71 Z1148 71),(R u100 Z2251 100),Z3593,(R u71 Z1148 71)⟩⟩,⟨⟨(R u65 Z408 65),(R u90 Z1513 90),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3885⟩,⟨(R u70 Z667 70),Z1784,Z2845,(R u70 Z667 70)⟩,⟨Z981,(R u7 Z1977 7),Z3321,Z981⟩,⟨(R u57 (R u27 Z1231 27) 57),Z2306,Z3690,(R u57 (R u27 Z1231 27) 57)⟩⟩,⟨⟨Z487,Z1575,(R Z2646 u123 123),Z4042⟩,⟨(R u71 Z720 71),(R u100 Z1847 100),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u71 Z720 71)⟩,⟨Z1041,(R u57 Z2067 57),Z3376,Z1041⟩,⟨(R (R u90 Z1319 90) u122 122),(R Z2379 u112 112),Z3756,(R (R u90 Z1319 90) u122 122)⟩⟩,⟨⟨Z561,(R u1 Z1644 1),Z2739,Z4118⟩,⟨Z792,Z1886,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z792⟩,⟨(R u70 Z1091 70),(R (R Z2166 u105 105) u122 122),Z3443,(R u70 Z1091 70)⟩,⟨(R u32 Z1394 32),Z2419,Z3801,(R u32 Z1394 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
