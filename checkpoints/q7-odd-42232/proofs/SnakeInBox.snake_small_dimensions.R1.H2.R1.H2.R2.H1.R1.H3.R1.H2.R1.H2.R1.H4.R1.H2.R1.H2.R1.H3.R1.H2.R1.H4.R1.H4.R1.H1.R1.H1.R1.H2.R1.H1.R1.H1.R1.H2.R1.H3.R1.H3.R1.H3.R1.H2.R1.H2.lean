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
private def s2467371 : Store4 := (node (node (node (node (node (lf 286739) (lf 1396149973103861798) (lf 811075) (lf 3440993)) (node (lf 401425) (lf 1441185969646010400) (lf 7449927759) (lf 1187973)) (node (lf 10537361557) (lf 1679437) (lf 17249059068) (lf 589841)) (node (lf 128105521160359) (lf 119311441764505) (lf 3424553) (lf 15704342600))) (node (node (lf 73735) (lf 12416524441) (lf 131407277777095) (lf 3359083)) (node (lf 117108525703317) (lf 46734143692867) (lf 1144045712696787118) (lf 14630821978)) (node (lf 14966595743) (lf 7449731143) (lf 3482023) (lf 17046683665)) (node (lf 4094009387) (lf 14899962010) (lf 3391803) (lf 139652339056726))) (node (node (lf 368657) (lf 8389107757) (lf 13355938164705535279146) (lf 3391859)) (node (lf 117658348609670) (lf 56630687899719) (lf 25233924152) (lf 11274616839)) (node (lf 88521290481808) (lf 6107603027) (lf 3293455) (lf 11274879016)) (node (lf 3288719403) (lf 1826911) (lf 3342661) (lf 3288719403))) (node (node (lf 385055) (lf 69823216705583) (lf 893005) (lf 3391869)) (node (lf 50031738724379) (lf 1477224663142154248) (lf 17181941948) (lf 15704342535)) (node (lf 56628540153895) (lf 14295793812) (lf 3162395) (lf 16643981366)) (node (lf 1450033) (lf 122610245099679) (lf 3375445) (lf 1450033)))) (node (node (node (lf 1597575) (lf 1396149973036613654) (lf 6913024035) (lf 3539297)) (node (lf 1450129) (lf 1597507) (lf 69826438324327) (lf 11275378728)) (node (lf 1302559) (lf 630853) (lf 3187075) (lf 14362001425)) (node (lf 8560118005452542083208) (lf 119311374647448) (lf 3162411) (lf 117661971955796))) (node (node (lf 1122439) (lf 136351858360472) (lf 127558852591782) (lf 3539307)) (node (lf 1237015) (lf 5704851525) (lf 7315529777) (lf 15704563818)) (node (lf 12819095703) (lf 14966972619) (lf 3178761) (lf 10201022488)) (node (lf 7315267629) (lf 745557) (lf 3350935) (lf 138553095848026))) (node (node (lf 1286289) (lf 16980091037) (lf 130857723322538) (lf 3539315)) (node (lf 10330428900450345598984) (lf 98530627489893313900199942) (lf 141303956185273) (lf 475143)) (node (lf 6644129827) (lf 5839151171) (lf 3195157) (lf 126455112319016)) (node (lf 4228243495) (lf 6376087583) (lf 3342663) (lf 4228243495))) (node (node (lf 1433745) (lf 12819218590) (lf 139104127639757) (lf 3539325)) (node (lf 10604478619) (lf 58829979639883) (lf 210015244632158) (lf 16912449543)) (node (lf 56628540203047) (lf 47834326425623) (lf 3359007) (lf 14227767354)) (node (lf 3288703017) (lf 140202699579551) (lf 3359063) (lf 3288703017)))) (node (node (node (lf 172037) (lf 8120639543) (lf 195720318304292) (lf 3457381)) (node (lf 5570224147) (lf 6644342851) (lf 140203773485287) (lf 1089594)) (node (lf 6375612447) (lf 15906480325) (lf 3252619) (lf 15435874321)) (node (lf 32438747504683) (lf 6376087635) (lf 3457325) (lf 136353669906516))) (node (node (lf 1122313) (lf 1414164371881811994) (lf 16644907238) (lf 3375473)) (node (lf 47830836387863) (lf 112163408068740) (lf 202317522141232) (lf 16912523388)) (node (lf 1318945) (lf 16040845519) (lf 3195149) (lf 119856968712216)) (node (lf 90673421238059478307651620) (lf 6107603021) (lf 3473729) (lf 138553901154406))) (node (node (lf 1417349) (lf 4228341807) (lf 1941613) (lf 3424633)) (node (lf 7969714099905612644488) (lf 127008023044291) (lf 140754200363192) (lf 14227767303)) (node (lf 3020234789) (lf 102157552558725185994768402) (lf 3227927) (lf 139649252048936)) (node (lf 12819243183) (lf 8523604047) (lf 3457353) (lf 12819243183))) (node (node (lf 1695879) (lf 4228358193) (lf 130307833036972) (lf 3441023)) (node (lf 4093878299) (lf 120410282221763) (lf 1720444884026638398) (lf 10200743953)) (node (lf 95668787273862) (lf 1540278906820018198) (lf 3309861) (lf 15704342586)) (node (lf 1548473) (lf 1144036915261587614) (lf 3490135) (lf 1548473)))) (node (node (node (lf 1220741) (lf 3825541145) (lf 61029808136231) (lf 3424615)) (node (lf 46731190509587) (lf 13624713411) (lf 140203773485231) (lf 14228168788)) (node (lf 86441664369572614550798358) (lf 5436465223) (lf 3326211) (lf 16643981329)) (node (lf 10994736874783114616866) (lf 52232909905947) (lf 3424567) (lf 126458199326806))) (node (node (lf 79791760605864921497911300) (lf 4094124077) (lf 61030211084331) (lf 3482023)) (node (lf 84022336846697872777953286) (lf 1630279) (lf 2039929) (lf 1105937)) (node (lf 2214830105) (lf 663629) (lf 3162383) (lf 138548666662936)) (node (lf 15906250925) (lf 696349) (lf 3391811) (lf 139653681234026))) (node (node (lf 918828892453732484) (lf 8523341879) (lf 8389501035) (lf 3539321)) (node (lf 1269787) (lf 44535120453701) (lf 8389500989) (lf 14630469639)) (node (lf 1368103) (lf 119311307415701) (lf 3424537) (lf 14362001462)) (node (lf 16040452267) (lf 52232909938719) (lf 3195211) (lf 16040452267))) (node (node (lf 927837191354318982) (lf 4094042145) (lf 8523735147) (lf 1105925)) (node (lf 4093878293) (lf 129207314768067) (lf 140754603065534) (lf 442385)) (node (lf 22542605918217) (lf 122060287959190) (lf 3227943) (lf 14227767368)) (node (lf 12684927125) (lf 663585) (lf 3342685) (lf 12684927125))))) (node (node (node (node (lf 548883) (lf 1396149973103861782) (lf 811043) (lf 3473761)) (node (lf 663569) (lf 1441185969645944864) (lf 7449927727) (lf 10200743941)) (node (lf 12684861595) (lf 5167996997) (lf 17249059064) (lf 1187912)) (node (lf 128104447385737) (lf 136903762043033) (lf 3457321) (lf 16643981384))) (node (node (lf 188423) (lf 16711622825) (lf 128108608413863) (lf 3391851)) (node (lf 14295441557) (lf 4899512387) (lf 1144045712428351662) (lf 15435874309)) (node (lf 10671579287) (lf 7449862223) (lf 3514795) (lf 17046839422)) (node (lf 7315234859) (lf 122060489179290) (lf 3440955) (lf 126458467762266))) (node (node (lf 630801) (lf 8389107741) (lf 13355929156955920744490) (lf 3424627)) (node (lf 1253401) (lf 47834057990211) (lf 25233924152) (lf 11275395112)) (node (lf 2617548835) (lf 5704933443) (lf 3326223) (lf 116559507521576)) (node (lf 3288719399) (lf 6376087639) (lf 3162439) (lf 3288719399))) (node (node (lf 647215) (lf 69823216705567) (lf 892973) (lf 3416479)) (node (lf 50031738740763) (lf 1477224663142137864) (lf 16980476092) (lf 15704580202)) (node (lf 30239724199971) (lf 1761367) (lf 3195163) (lf 16912449590)) (node (lf 3288719401) (lf 140202699612367) (lf 3391829) (lf 3288719401)))) (node (node (node (lf 13020217476) (lf 1515577) (lf 7181459523) (lf 3375461)) (node (lf 1712273) (lf 4765294659) (lf 69826438291535) (lf 442373)) (node (lf 2214846491) (lf 893005) (lf 3195139) (lf 14362484822)) (node (lf 8560118009301034123400) (lf 136354006220952) (lf 3195179) (lf 119860995244116))) (node (node (lf 1237127) (lf 34638710399019) (lf 1071984270166769830) (lf 3211631)) (node (lf 30238247673875) (lf 5704884293) (lf 202317522370640) (lf 16643981317)) (node (lf 14966579351) (lf 16040714443) (lf 3211529) (lf 10201137176)) (node (lf 4094009381) (lf 745549) (lf 3375425) (lf 139652607492186))) (node (node (lf 1417361) (lf 138551150084252) (lf 1071986469458493610) (lf 3252619)) (node (lf 10330428900450345582600) (lf 98531217785703672605851654) (lf 141303956054201) (lf 1105978)) (node (lf 1351717) (lf 5839151123) (lf 3227925) (lf 128654135607336)) (node (lf 7449468967) (lf 6376054863) (lf 3375433) (lf 7449468967))) (node (node (lf 1695889) (lf 17047216302) (lf 139104127639725) (lf 3359103)) (node (lf 14631010459) (lf 12175256455500821782594) (lf 210015244632126) (lf 16912539772)) (node (lf 88858040197222780681601030) (lf 1540282755446358086) (lf 3178789) (lf 14362001466)) (node (lf 401453) (lf 1144036915530088654) (lf 3408215) (lf 401453)))) (node (node (node (lf 303109) (lf 31339772715033) (lf 195719646969892) (lf 3506533)) (node (lf 10109185061857406386195) (lf 6644359235) (lf 131407411994831) (lf 589829)) (node (lf 2080595991) (lf 1062963875027697860) (lf 3260675) (lf 15436226662)) (node (lf 58827831877675) (lf 6376087627) (lf 3522861) (lf 138552693194836))) (node (node (lf 40134926082057) (lf 11584834534455803985946) (lf 15638249640) (lf 3408241)) (node (lf 47832447000599) (lf 116561454579844) (lf 202317387923504) (lf 17046683653)) (node (lf 2214846489) (lf 5436465225) (lf 3244301) (lf 126454038577176)) (node (lf 12684992683) (lf 6107602973) (lf 3506497) (lf 139653412798566))) (node (node (lf 1417373) (lf 8523341883) (lf 893035) (lf 3449251)) (node (lf 7969822186296669536392) (lf 963883583311200390) (lf 140754200232120) (lf 14228185172)) (node (lf 10773096719422698307588) (lf 1744981) (lf 3277079) (lf 475190)) (node (lf 16040468655) (lf 8523603999) (lf 3490121) (lf 16040468655))) (node (node (lf 1433759) (lf 4228259873) (lf 138554371571884) (lf 3473791)) (node (lf 237595) (lf 129207314784459) (lf 141304358887647) (lf 10201735192)) (node (lf 126455515504774) (lf 1540282755446259734) (lf 3326245) (lf 16643981370)) (node (lf 1515669) (lf 778321) (lf 3539287) (lf 1515669)))) (node (node (node (lf 1351813) (lf 8120639529) (lf 1612349146651181126) (lf 3457383)) (node (lf 10182728842672787832836) (lf 13624729795) (lf 140203773452495) (lf 14362001413)) (node (lf 10805829787) (lf 6376005711) (lf 3350935) (lf 16644186232)) (node (lf 11678351531) (lf 52232909840411) (lf 3473719) (lf 128657222615126))) (node (node (lf 684626317392527492) (lf 4094124061) (lf 61030076801067) (lf 3506545)) (node (lf 84023517438318590189256710) (lf 47833655337027) (lf 3080313) (lf 1187975)) (node (lf 270365) (lf 663625) (lf 3211535) (lf 139648178307096)) (node (lf 15906218149) (lf 1024077) (lf 3178821) (lf 138555109113976))) (node (node (lf 253969) (lf 8523341871) (lf 7315742797) (lf 3187075)) (node (lf 17044376608787) (lf 40136939708425) (lf 208915598770236) (lf 14630838362)) (node (lf 30239321546787) (lf 14497259716) (lf 3473689) (lf 14630469686)) (node (lf 12819226791) (lf 69825364418639) (lf 3244363) (lf 12819226791))) (node (node (lf 1187857) (lf 3825606689) (lf 7449960527) (lf 1089543)) (node (lf 237589) (lf 981897982156300482) (lf 140754602934462) (lf 1187894)) (node (lf 10920724719606218145800) (lf 118761685827734) (lf 3309863) (lf 14362001480)) (node (lf 103366442385556) (lf 193520355377184) (lf 3318163) (lf 103366442385556))))) (node (node (node (node (lf 9518817198302440767492) (lf 1396146674501730326) (lf 7181492323) (lf 3490145)) (node (lf 1187977) (lf 1441185969377509408) (lf 8523735119) (lf 10201636888)) (node (lf 12684861589) (lf 5436448837) (lf 17249042680) (lf 14227767313)) (node (lf 6789194545579406164104) (lf 136903762026649) (lf 3506473) (lf 16912449608))) (node (node (lf 319495) (lf 16711622809) (lf 130857454854342) (lf 3441003)) (node (lf 14295474325) (lf 5704818755) (lf 7449976881) (lf 15436128358)) (node (lf 12819095707) (lf 14966989007) (lf 3547567) (lf 92369177608216)) (node (lf 3288703013) (lf 14698496154) (lf 3522875) (lf 128657491050586))) (node (node (lf 368669) (lf 11658900734477227884572) (lf 131407546245323) (lf 3473779)) (node (lf 10330428900450345598996) (lf 56630687883331) (lf 25233924152) (lf 442375)) (node (lf 2885984291) (lf 5704933395) (lf 3522835) (lf 117659019165736)) (node (lf 4228259887) (lf 6376087631) (lf 3211591) (lf 4228259887))) (node (node (lf 9961593105864873607174) (lf 69823216672815) (lf 8389501005) (lf 3441021)) (node (lf 50031738707987) (lf 1663051) (lf 2089087) (lf 16643981319)) (node (lf 56628003266595) (lf 52232641470535) (lf 3244315) (lf 17046683702)) (node (lf 3288719401) (lf 140202699612319) (lf 3424597) (lf 3288719401)))) (node (node (node (lf 1089541) (lf 3825655849) (lf 7315431461) (lf 3391845)) (node (lf 1543675923) (lf 5033730115) (lf 69826438291503) (lf 1089590)) (node (lf 2214846487) (lf 13758980293) (lf 3219847) (lf 14630469649)) (node (lf 8560118009301034107016) (lf 136354006204568) (lf 3260715) (lf 126458065109076))) (node (node (lf 1368199) (lf 11584834534455803985946) (lf 130857387475110) (lf 3285391)) (node (lf 47830433718291) (lf 97926090784102505085681668) (lf 202317522370608) (lf 16644087928)) (node (lf 14966841503) (lf 14966972615) (lf 3227913) (lf 116558433779736)) (node (lf 7315234853) (lf 1024091) (lf 3408193) (lf 128658296356966))) (node (node (lf 1679505) (lf 1564735) (lf 129758144315562) (lf 3375481)) (node (lf 119307817394325) (lf 98531217821735768159698950) (lf 136904835801273) (lf 589831)) (node (lf 2751766563) (lf 6107586627) (lf 3326229) (lf 136350717116456)) (node (lf 7449600047) (lf 8523604055) (lf 3408201) (lf 7449600047))) (node (node (lf 1302663) (lf 17047216286) (lf 138554371817676) (lf 3383707)) (node (lf 14631026843) (lf 12175328513094859710530) (lf 210015244501054) (lf 17046683655)) (node (lf 88859811084653856798556166) (lf 12617996332616565440534) (lf 3195173) (lf 14630469690)) (node (lf 401449) (lf 1004422578034032798) (lf 3424599) (lf 401449)))) (node (node (node (lf 565253) (lf 66524279136297) (lf 195720318058532) (lf 3359079)) (node (lf 1220629) (lf 97322144410151951708749891) (lf 131407411994799) (lf 1089608)) (node (lf 6375596055) (lf 1695823) (lf 3293443) (lf 15704342545)) (node (lf 58827831894059) (lf 6376087579) (lf 3359031) (lf 139652204838996))) (node (node (lf 79790579942186610048679940) (lf 1414164371814563866) (lf 16644907176) (lf 3441009)) (node (lf 47832446984211) (lf 954875284410613892) (lf 811091) (lf 17046741118)) (node (lf 270367) (lf 663631) (lf 3260685) (lf 128653061865496)) (node (lf 15906218155) (lf 696397) (lf 3522881) (lf 136355146301546))) (node (node (lf 1679517) (lf 4228309039) (lf 8389501035) (lf 3473785)) (node (lf 7969822190145161576584) (lf 1035941177349128326) (lf 136904768684216) (lf 14362001415)) (node (lf 11611218085) (lf 5704933445) (lf 3375385) (lf 589878)) (node (lf 11745452199) (lf 52232909938767) (lf 3539273) (lf 11745452199))) (node (node (lf 1695903) (lf 4094107697) (lf 1957999) (lf 3506559)) (node (lf 4093911069) (lf 120410416439491) (lf 140203773386943) (lf 11274616849)) (node (lf 1384489) (lf 122610110881991) (lf 3162407) (lf 16912449594)) (node (lf 1548437) (lf 778273) (lf 3391835) (lf 1548437)))) (node (node (node (lf 1613957) (lf 8120639513) (lf 1612349146651181094) (lf 3506535)) (node (lf 10182981046450943836164) (lf 111063963566275) (lf 140203773452463) (lf 14362386518)) (node (lf 10805829783) (lf 5302214727) (lf 3416479) (lf 16912449553)) (node (lf 3288703019) (lf 12765570287405265141786) (lf 3506487) (lf 136353804124246))) (node (node (lf 756683911430455428) (lf 8389107771) (lf 13355938164705535475786) (lf 3539313)) (node (lf 118208171548823) (lf 47834058006599) (lf 25233924152) (lf 10200743943)) (node (lf 270361) (lf 14027440272) (lf 3244303) (lf 11274731560)) (node (lf 15906349229) (lf 1024029) (lf 3195205) (lf 139654620758136))) (node (node (lf 385041) (lf 8523341855) (lf 7315742765) (lf 3219847)) (node (lf 32437673631771) (lf 1477224663142154308) (lf 141304224653501) (lf 15435874311)) (node (lf 30239724216359) (lf 14497259668) (lf 3490073) (lf 15435874358)) (node (lf 16040452263) (lf 122610245099727) (lf 3342667) (lf 16040452263))) (node (node (lf 139273) (lf 11806195463340117327904) (lf 7449960495) (lf 1187845)) (node (lf 499741) (lf 1053955576194228418) (lf 140203706269886) (lf 475153)) (node (lf 10920724719606218129416) (lf 122060220711062) (lf 3375401) (lf 14630469704)) (node (lf 31339772698647) (lf 843875) (lf 3375457) (lf 31339772698647))))) (node (node (node (node (lf 1597573) (lf 11437260579666835849238) (lf 6913024067) (lf 3514795)) (node (lf 1319057) (lf 1441184869865881632) (lf 8523735087) (lf 11274616837)) (node (lf 846764701413228692) (lf 663629) (lf 3162371) (lf 14228267092)) (node (lf 8560081976655523119240) (lf 136354006221012) (lf 3522857) (lf 17046683720))) (node (node (lf 581639) (lf 136901614182553) (lf 130857454854310) (lf 3457387)) (node (lf 954848893111279748) (lf 5167980613) (lf 7449747505) (lf 15704342533)) (node (lf 14966579355) (lf 13893198023) (lf 3383707) (lf 10200989720)) (node (lf 4094042157) (lf 122060489179290) (lf 3277117) (lf 136354072559706))) (node (node (lf 9887797121271134814212) (lf 16980091053) (lf 130857723322570) (lf 3506547)) (node (lf 10330428896601853558792) (lf 56630687948871) (lf 141303956185305) (lf 1105974)) (node (lf 2886000675) (lf 6107619411) (lf 3178773) (lf 119858042454056)) (node (lf 7449485359) (lf 8523604059) (lf 3227975) (lf 7449485359))) (node (node (lf 1302673) (lf 69823216672799) (lf 8389500973) (lf 3473789)) (node (lf 10404368998033204142098) (lf 58829979623499) (lf 69826438225983) (lf 16644104312)) (node (lf 56628540137507) (lf 52232641470487) (lf 3277083) (lf 589882)) (node (lf 401455) (lf 140202699579599) (lf 3473749) (lf 401455)))) (node (node (node (lf 73733) (lf 3825655833) (lf 195720318304324) (lf 3424613)) (node (lf 1812127763) (lf 5570601027) (lf 110621361574202983892762670) (lf 475141)) (node (lf 4228128799) (lf 15906480331) (lf 3227907) (lf 14630920282)) (node (lf 1400875) (lf 1794139) (lf 3309867) (lf 128657088397396))) (node (node (lf 1630343) (lf 1414164371881812010) (lf 136904835915945) (lf 3342703)) (node (lf 30238650343447) (lf 117111747289283) (lf 1657385143260282928) (lf 16912449541)) (node (lf 8191210140627843104918) (lf 16040714439) (lf 3178765) (lf 117657945423896)) (node (lf 7315365933) (lf 745501) (lf 3440961) (lf 136354877866086))) (node (node (lf 1286277) (lf 4228341815) (lf 130857655943338) (lf 3408249)) (node (lf 6789122479188201341064) (lf 127007486173379) (lf 140754200363224) (lf 1105992)) (node (lf 3020202019) (lf 6107586579) (lf 3211543) (lf 138549740404776)) (node (lf 11879702695) (lf 6376054815) (lf 3424585) (lf 11879702695))) (node (node (lf 1433735) (lf 139650795946142) (lf 138554371817644) (lf 3408255)) (node (lf 1286173) (lf 12175328519692063703115) (lf 1720444884026638398) (lf 17046757502)) (node (lf 127005338443943) (lf 1540282755446358038) (lf 3227941) (lf 15435874362)) (node (lf 97318457409680) (lf 1144036915530088606) (lf 3473751) (lf 97318457409680)))) (node (node (node (lf 1122437) (lf 66524279136281) (lf 1892455) (lf 3408231)) (node (lf 46730922074131) (lf 13356277955) (lf 140203773485263) (lf 14227767301)) (node (lf 6375858207) (lf 5436465227) (lf 3318163) (lf 15704662122)) (node (lf 58827831861283) (lf 6107586635) (lf 3408183) (lf 119861129461846))) (node (node (lf 79791760533807327459983364) (lf 1548349) (lf 1925227) (lf 3457393)) (node (lf 47832447049751) (lf 116561924366468) (lf 24831082578) (lf 1187847)) (node (lf 2214830105) (lf 5436448841) (lf 3293453) (lf 136349643374616)) (node (lf 11879686309) (lf 1024085) (lf 3547567) (lf 138554169589866))) (node (node (lf 1679533) (lf 4228309023) (lf 7315742797) (lf 3506553)) (node (lf 7969822190145161560200) (lf 1035945575865442438) (lf 2072701) (lf 14362402902)) (node (lf 94569275629700) (lf 1531270608053633044) (lf 3408153) (lf 14227767350)) (node (lf 12819226795) (lf 69825364451415) (lf 3162443) (lf 12819226795))) (node (node (lf 1695919) (lf 4094107681) (lf 7449960551) (lf 3539327)) (node (lf 270365) (lf 129207314800843) (lf 140754603065566) (lf 11275477032)) (node (lf 26940786663461) (lf 122060287959238) (lf 3211559) (lf 17046683706)) (node (lf 1351829) (lf 6376005665) (lf 3277149) (lf 1351829)))) (node (node (node (lf 1105927) (lf 66524279021593) (lf 1612345298024710182) (lf 3539303)) (node (lf 10537345173) (lf 1613893) (lf 1076488969238724782) (lf 14630469637)) (node (lf 12819112095) (lf 6375989319) (lf 3449251) (lf 16912621692)) (node (lf 3020251173) (lf 14899962058) (lf 3522871) (lf 138552827412566))) (node (node (lf 237585) (lf 68723570860077) (lf 13355938164705535475754) (lf 3359091)) (node (lf 86871620378758) (lf 56630151028807) (lf 25233924152) (lf 10201653272)) (node (lf 88521290514576) (lf 5839167571) (lf 3260687) (lf 11274764328)) (node (lf 1433647) (lf 12839492371139302883356) (lf 3293509) (lf 139654889193596))) (node (node (lf 647185) (lf 69823216705591) (lf 1024109) (lf 3375485)) (node (lf 32437539397651) (lf 1477220814650114056) (lf 17181941996) (lf 15436144742)) (node (lf 56628003282983) (lf 118761551593620) (lf 3522841) (lf 15704342582)) (node (lf 16040583343) (lf 140202699612375) (lf 3342675) (lf 16040583343))) (node (node (lf 270353) (lf 1441185969646010416) (lf 8523735143) (lf 1089553)) (node (lf 10805813403) (lf 1053962173398221003) (lf 141304359002361) (lf 1187898)) (node (lf 92919941079177) (lf 136903762043093) (lf 3408169) (lf 15435874376)) (node (lf 34638307581975) (lf 876643) (lf 3408225) (lf 34638307581975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x130a3e0c21b0e79 0xa6422344c38422 0x18fc336864c8f87 0x19923e2c4b7097a) (w 0x14ec03247c78a3e 0x142c32e853a8f93 0x5a43e5c00500ca 0xbd414e47cd82ce)) (q (w 0x1f4612f84ea8f9f 0xbdc3e9c3e3073d 0x11ac23480588fab 0x1f6630a841a8faf) (w 0x1f6e293864d0975 0x19b42ca47dd8bd2 0x8043f0c64d0fbf 0x196c29747e38982))) (q (q (w 0x1402385070fcb 0x1fa628380048fcf 0x14c23f5c4770839 0x14ec298c0470a1a) (w 0x1f6629387d88a77 0x8023f6c5270bc1 0x2cc10147ef82c2 0x1fce29086108fe3)) (q (w 0x166c3fac6390c35 0x1fe6100841d0fef 0x1fee05b80b50f99 0x1ff630686630c9d) (w 0x137a3ffc29f0825 0x77c03c4801861e 0x188633686209007 0x116421e48058cbe)))) (q (q (q (w 0x114c21f480787fe 0xcbc401480987fe 0x202e1bf83789007 0x143428584010009) (w 0x203e1fe8410901b 0x1852408c2a90825 0x18b42c648138cda 0x192c2e3458d8ace)) (q (w 0x205632986708b8f 0xc8c20d48178bda 0x174a40cc2c706d6 0x192c2bc45d38a46) (w 0x20761fe84129037 0xdf240fc2bf0835 0x194c31a482187be 0x204c32648238ca2))) (q (q (w 0x209e336866a904b 0x131427588298c9a 0x88c26a482b88fe 0x13ac41385ca905b) (w 0x20be19d847f05c6 0x179a418c6630bc5 0x18461ab86110c72 0x173416f82b906f5)) (q (w 0x3c209860d0a3a 0x12fa419c0150026 0x11d421348359052 0x20e61f0837c906f) (w 0x13b241dc3c106f1 0xff4419483d878e 0x147430b48338d26 0x13b241fc60d083a))))) (q (q (q (q (w 0xdfc26948418782 0x21161bf84d49087 0xd6a423c6630cc1 0x14842c14849855e) (w 0x4419f83568b07 0x18c4256484b802a 0x13b2426c66b0a4e 0x13a2427c5270cd6)) (q (w 0x20a42764851890a 0x117c4074853897e 0x158e32e856290ab 0x215e276832309d5) (w 0x16bc28f86510979 0x194432985ae90b3 0x158632d856090b7 0x16aa42ec51f0ca1))) (q (q (w 0x17f242fc5950cda 0x205427548619026 0x218e303855c902b 0x1832432c7df0af9) (w 0x21a62e688678cc6 0x3c435c33b05c5 0x195c25f486d802a 0x19aa437c55d0a46)) (q (w 0x76c03c47ed8fda 0x21ce41385fc90e3 0x13da3edc7db0cd5 0x21de1f388758936) (w 0x107243cc3cd09d9 0x107a43dc3fd08fe 0xff420d487d87fa 0x2072440c47f10ff)))) (q (q (q (w 0x204240ec0150026 0x209c30546118c22 0x221632985809107 0x161a443c48b09d1) (w 0x4f406545878a4a 0x222e1e083fa9113 0x14842e8886b0d25 0x3c09e80cb0ab6)) (q (w 0x1a2a446c0150022 0xedc34b488f84b2 0x224e14b82d49123 0x20ba44ac5cd10d9) (w 0x134a417c015001e 0x21a417148978416 0x2266107868a90d3 0x223244dc81d0d45))) (q (q (w 0x19b42e5488d9132 0x20bc34948998c2a 0x227619d83fa905f 0x13c414284a707f5) (w 0x19428d8542913f 0x150e22f84da8a37 0xb0420d48a1847a 0x1a8a452c4051147)) (q (w 0xd72417c42f105e 0x22a61c188a78146 0x2072455c8130c15 0x7fc1fe847f107e) (w 0x7fe217882f0d46 0x16bc27683f50509 0x1604293851f0cd6 0x1a1c0f6817d0afa)))))) (q (q (q (q (q (w 0x4c007825903fe 0x8941c184d50d16 0x7fe34d888d0d06 0x1aba2bec1ed02f9) (w 0x1acc27f88a91122 0x8941c184d303fe 0x7fe34d888d0d06 0x1a5c42587ed10f1)) (q (w 0x89444784d5070a 0x22422c0c88d0d06 0x13fc35784d5070a 0x1a0c11285810d66) (w 0xf40694581911a 0x207443388948fdb 0x20be21786a30d26 0x212c34b80a30fd9))) (q (q (w 0x5f42bf851d0bc6 0x34417868703da 0x19f433c8013001e 0x223434182250152) (w 0x15fe0ff8581098e 0x212c2f1851d1129 0x134c1c286970d26 0x223434182250afe)) (q (w 0x19b42f441ff83fe 0x17a632985ec8aff 0x21e42f6c81706d5 0x13b23f6c2c1079a) (w 0x7fc355482f84b2 0x20fe1e6882e83ff 0x21aa257c451095d 0x21ae2f1851d0b9a)))) (q (q (q (w 0x13541c185810d35 0x1a8a2c0c88d0d06 0x834343842f1066 0x1604263868b0152) (w 0x1a6c35581ff0416 0x2074455841e9067 0x1a8c34983fd0582 0x7f41068687085e)) (q (w 0x20cc10585810d16 0x13522c0c1ff0d56 0x209c32f46878706 0x1a6c435884a9067) (w 0xe141c186970d26 0x1a0c44b8015001e 0x1aac0ff8581111a 0x160611284d083ff))) (q (q (w 0x109a435c22509a5 0x964275488f82b2 0x225612f88789123 0x12ea44bc6390ba1) (w 0x1f6c27648a990ba 0x147432784ba9157 0x22be1ab85e3115b 0x1e52458c7fd0975)) (q (w 0xad2459c7a106fe 0x175a45ac299061a 0x94c27745d78cb6 0x22e6160836a916f) (w 0x103a3f4c5090fd1 0xaa420748bb9162 0x61e0c386f6917b 0x22f245fc52f008d))))) (q (q (q (q (w 0x4f406248c188a6 0x2316111818c9187 0x1ec05580af0f99 0xdf2463c6b70cfa) (w 0x15ac0a948c98152 0x95c14248cb8a12 0x1f6431848cd826a 0x1f66160833b0956)) (q (w 0xaa4383837f0e16 0x25c06348cf8e06 0x16fc0028039055a 0x145c46385070a56) (w 0x1bcc37d85090a1a 0x8842b5856d0ae2 0x6940c2820b02a6 0xa2c18282d90632))) (q (q (w 0x12ac25681590286 0x18d42ae841d0836 0x149c28f85230c2a 0x12ec32686510cae) (w 0x1ec20788cf0e36 0x1adc33e8089010a 0x11dc0ba860d0296 0x25e38b83ff08a6)) (q (w 0x142409b85470139 0x69414341378192 0x2cc1b843058356 0x11c3f285748633) (w 0x151e10882048a2f 0x16fe0d581a504fd 0x21406780a3070d 0x14ec03247e5810e)))) (q (q (q (w 0x129c44584fc8a77 0x8843f244a788ea 0x2cc37980a90972 0x193429385950a8e) (w 0x4622a3c70b0976 0x2d406d83cf04ae 0x11c00280650276 0x1444297850b0a7a)) (q (w 0x15dc2bc85090a1a 0x71c23d816d0aea 0xcec25984ab034a 0x50c38182a70546) (w 0x19f403d870b0a8e 0x15a420681750d6e 0x147c31a864d0a4e 0x15d206dc4bb0ca2))) (q (q (w 0x6940e3816d1196 0x1c0c19d84b30956 0x5d435b867d0286 0x85c1024119881a) (w 0x22f438383810de6 0x18341ff81190e06 0x19342938595081a 0x12ec328851f0c6a)) (q (w 0x71c23d853a8233 0x12ac08680f7034a 0xa9c19d83fb0966 0x108c1be87030782) (w 0x21403d8185031a 0x52c35b867d0112 0x129a10bc0a9081a 0x142429780470272))))))) (q (q (q (q (q (q (w 0x2bc12680650a72 0x11f437987230402 0x12ac1c0847b08f2 0x22f4153833b0e0e) (w 0xffc35b867d00f6 0x19342938595081a 0x194428f86350c02 0x142a253c1a50976)) (q (w 0x142bb850b8cba 0x1bcc0a1816d0156 0x12ac1c084a708fa 0xa8c19d87070966) (w 0x85c1058703117a 0x180431a80db0232 0x19f425d86510a3e 0x5d430683ff0d6e))) (q (q (w 0x1c5c37d840d0e26 0x114c20740db812e 0x183410bc3ff0233 0x166206dc0db0e2e) (w 0x1c1a253c201102a 0x14361bf87030552 0x36c38d842f1189 0x22404280970e26)) (q (w 0x5dc25940978296 0x147c2ca8635040a 0x3242aa85590a4e 0x4e437d82130166) (w 0x141c284852f008e 0x19f403d834b000a 0xe14379870b0d6e 0x4e627f84de81b7)))) (q (q (q (w 0xffc19d80db096d 0x5340a886410e2e 0xa8c153850d081a 0x1c1c1c286f30066) (w 0x1c0c04b86f70552 0x144622c84da81b7 0x151e2ca866d0aa9 0x1c5c1ff80db0231)) (q (w 0xaac20740db8c1a 0x138a22dc3ff08b6 0x1556026804b08e2 0x147c12785af0501) (w 0x4f426286510df6 0x155411b86ff0ad3 0x1bdc06d871b043e 0x1f841014575812e))) (q (q (w 0x1bfc10a824f0982 0x21406780a90df6 0xd143f34579810e 0xd5c1dc86518686) (w 0xaa422d8579012a 0x1bcc1c087030e0e 0x1adc33e807b0aea 0x54430685e30e2e)) (q (w 0x1bdc06d871b029a 0x22f43834575812e 0x178e1c085798e06 0x123f0c3b70e0d) (w 0x141c06386fb0156 0xd84284855d012a 0x11c32b852f0a46 0xa9c15183bd098a))))) (q (q (q (q (w 0x87c3f087030066 0x103c14f85e30de6 0x1ec2ba871f08b2 0x1c5c1ff86b70cfa) (w 0x1c6c0a681510c1a 0x15d604b86f701b6 0xd823f2c161083d 0x8a42ba488b853e)) (q (w 0x8a606d80970e16 0x178a2bac45109c5 0xffc385822908a6 0x12da114c60d0e2e) (w 0x1c5c38383ff067e 0x33a2f1c2290c82 0x19c35d80a30182 0x1bea462c087010a))) (q (q (w 0x86c2b448c7849e 0x1bcc06d871b0dfe 0x8a41b185e3118a 0x15a611b80970dee) (w 0x2cc465c24f0405 0x31a468c6fb119f 0x1bec059820502f2 0x15742b481fb012a)) (q (w 0x195c29385230b2a 0x1bcc10f84c10c9a 0x25c37b814b118a 0x36c38d822906c6) (w 0x82c461421f8bc6 0x230e1a487e88ad3 0x234e15182bb05bd 0x15a40bc81370a0d)))) (q (q (q (w 0xd2c0598205000a 0x19f425b86fb0692 0x190438b83ff0d6e 0x16542f18353029a) (w 0x148c2ae864d0a4e 0x87c10584c10cae 0x1c6c11480970dee 0x222c16f413781b6)) (q (w 0x80c100836902f2 0x1c0c25b86ff049e 0x4dc37980a30df6 0x178c320871707fe) (w 0x174432685270b2a 0x82c26086550a42 0x8a404b86f7043e 0x107204bc0db0e36))) (q (q (w 0xb0420f40db8912 0x87e4568096826f 0x12aa114c33b0965 0x1f1c30745078676) (w 0x10bc3f587128a43 0x2140c2818d02b2 0x5dc25645238112 0x15a629085108abb)) (q (w 0x7b42cac2290e05 0x1bdc22986330ba3 0x1c5c04b851d0446 0x1bca2f1c21f0e36) (w 0x5dc067827d027a 0x93c10182010152 0x7ec11b86fb041a 0x1f1e0a58087010a)))))) (q (q (q (q (q (w 0x4f401982190195 0x22b61c187030de6 0x22b4385821911a1 0x1bdc37f87c7012a) (w 0x149c31f84b691a3 0xaa41ab85e10c7f 0xe143838703067e 0x22b438588d10de6)) (q (w 0x1bdc37f87c7012a 0x178c1ff814b0a46 0x16b430b821f0e36 0x25c28e85570b2e) (w 0xf3427440978e2e 0x147c3078410843f 0x1c7c22c85110cca 0x148e04b871707fe))) (q (q (w 0x1c8c2f0c479043d 0x122420d45e389fe 0x12c23884de8f8f 0x22b611b8523009a) (w 0x19ac293860b0821 0x1c5c1ff88ad0bc6 0x148e11b8523012e 0x148a292c5250b69)) (q (w 0x29a291c71708a6 0x1a04291870b06fe 0x1302291c0c30092 0x14743278527843a) (w 0x1c5c1ff84110c1a 0x148e291871b012e 0x94c2dac13d0501 0x1c5c22985228bc7)))) (q (q (q (w 0x22b6129883c8a47 0x114422c84e30e3d 0x1552468c5230e2e 0x183420845238a46) (w 0x155625f864f0a3a 0x1f1246ac13d1139 0x22c420848d7867e 0x31408a83fa91b3)) (q (w 0x14e409e827500ca 0x11ec023852f0a12 0x8a425581c7034e 0x1adc33e807b0676) (w 0x144407e83bb0e06 0x155c2ff86330cca 0x1834307851d0a3e 0xffc04b871f0822))) (q (q (w 0x88c26845098e2e 0x234429185088a3b 0x8dc2714509812a 0xe1e1b183868a47) (w 0x1c0c297c8b11021 0x1bcc051870707fe 0x1c6c38b80970a12 0xcfc15486108c1b)) (q (w 0x18341c1870b0e06 0x142437980a30e0e 0x25c38b83ff012a 0xf0423a84f68a13) (w 0x184623c84e88c1b 0xdba468c1ed0959 0x15fc32648db8166 0x237e0f6817a91bb))))) (q (q (q (q (w 0x23862f586630c81 0x238e2f886070b39 0x23961fe81670839 0x239e23c84470e2d) (w 0x19c4474c6530c31 0x1666329859891d7 0x58420e48ed8ce2 0x23c6228840e91df)) (q (w 0x186428f867109d1 0x23ce23f84e88a3f 0x35a47ac38310d5 0x101420d48f78146) (w 0x10bc37b48f988ee 0x23f642385fe91f7 0x19ac336c66d0c61 0x17f247fc4ab0cd7))) (q (q (w 0xe1447b49018afe 0x23de0438085044a 0x1042481c45f081d 0x28c05f490588a6) (w 0x1812483c0670d76 0x186c20d46058c0e 0xdac2f7861b8c72 0x192485c2c11213)) (q (w 0x1fec100453d8a7a 0x238c101490d8406 0x2cc10788db04b2 0x24462f684e8921f) (w 0x13aa43fc2c110fd 0xcec16e491384a6 0x18e431b49158582 0x239e23a88e6922f)))) (q (q (q (w 0x246644088eb09d9 0x17ba48dc9170b61 0xaa416e491d8fea 0x11d4255491f8676) (w 0xff422f88bc9243 0x249624884f69247 0x126033804901d1 0x173a2cfc5b70b3d)) (q (w 0x217c10145cf8ca6 0x186c33949278502 0x156632985588c37 0x1792494c6530c1d) (w 0x1aec00545e58ca6 0x183c20746bb8d02 0x240a307c653053e 0x7b4259492b87fa))) (q (q (w 0x13da497c451125b 0x52c407493189fe 0x14fc31685529267 0x13da05cc0650172) (w 0x741b045538a0a 0x23841b549358032 0xa6417e48e1896e 0x14e632d8538926f)) (q (w 0x1eb249cc1030749 0x1e249dc3fd07fe 0xdfc1ae493d8dce 0x6400e835e927f) (w 0x21c601688709283 0x1fe24a1c1250741 0x92427047f9880a 0x190632084b6928b)))))))) (q (q (q (q (q (q (q (w 0x8344a3c24f0401 0x252e11e87709293 0xcec23b84550955 0x186640a8618929b) (w 0x9aa40ac8ff0fa1 0x202a135c26d00e6 0x162136c129025a 0xe7c0de81031002)) (q (w 0x2546270894f8742 0x254e02a805308e1 0x170a4aac25f0461 0x15c23745c38cb6) (w 0x14e4294405788da 0x211c319446d80ca 0x255e25684db08df 0xdc24acc3fd0839))) (q (q (w 0xd1c3c5495b896a 0x1856336861492bb 0x256c20d466d8956 0x7840ac818492b7) (w 0x25861ef84fc92bf 0x13a24b1c4550f1d 0x13f24b2c3c70912 0x124427e496788ea)) (q (w 0x11d415c842492d3 0x25b6229878e92d7 0x8022dec65d0b79 0x124b7c1c50386) (w 0x2324102450b8a16 0x25c642385ea9193 0x18de31b86390c05 0x23fc10f497387f6)))) (q (q (q (w 0xeb43c548ff8676 0x198c330854292eb 0xd1c1b546618c9e 0x11c2fd853692ef) (w 0x25e61e984ec8a6f 0x72c100497b84ce 0xb044ad497d839a 0x14e629c806492b7)) (q (w 0x189a311c6630c45 0x21cc1fd46278c72 0x25fe16c84aa90e7 0x22d24c0c66b09d5) (w 0xc3449b48b5803a 0x55e00d8156926f 0xac215bc01d056d 0x7415a42b1803a))) (q (q (w 0x5ce0168172856b 0x7ba09fc087027d 0xac06041ef8112 0x5c601681708183) (w 0x200a05fc02b017d 0xa401d4803805e 0x50604381408077 0xf2053c019014d)) (q (w 0x74159403d8052 0xace01782d4803b 0xb4a16ac02f05ad 0x22c19e42d3805e) (w 0xb5e01788928117 0xe204dc0110135 0x3c01a4039801e 0xde0078036806b))))) (q (q (q (q (w 0xb2a156c0150559 0x9c16642cb804e 0xb2601382c8859b 0x5b20b5c02502d5) (w 0x4c0a9416d804a 0x46008809c82a7 0x229204ec0230175 0x943e640bb88ee)) (q (w 0x1f3601187fa867b 0x12287c50f0009 0x145400245138a26 0x1628c80048a2b) (w 0x11a28cc535008d 0x14fc03240478a66 0x1962a080648a67 0x6c2049c5450125))) (q (q (w 0x164c0d845358b22 0xa562dc82948363 0x12da1a8c5df06a1 0x190c25b453f8c8a) (w 0x151632384b68a83 0x14d225bc649096d 0x181c2f845358c72 0x157e2db855e8b23)) (q (w 0x24a2c9c5b70b49 0x16dc0d840938b6e 0x168633185a08363 0xa522d2c6630be9) (w 0x198c32042958cc6 0x150632985408b6f 0x15222c4c65b0b11 0x19742b645498cba)))) (q (q (q (w 0x162e32e858a8adb 0x14b22dcc65d0bb1 0x192c2a5452d8c96 0x154632585508a97) (w 0x143a2b7c64b0add 0x18b4289450f8c96 0x146631685188a27 0x1452299c62d0a65)) (q (w 0x17ec03245158bf6 0x15362d4854c80cb 0x122b9c5a90ae5 0xac00540058b52) (w 0x1c6038800a8057 0x2a2d4c6790015 0xa4005401f803e 0xb6016800a8053))) (q (q (w 0x2a017c02f0015 0x1bc005406d80da 0x176635c800a80df 0x2a2efc6db0015) (w 0x1b0c00545f18d96 0x17ee36f800a8beb 0x2a303c6bf0015 0x1b8c005462d8d9e)) (q (w 0x1906377800a8c73 0x2a321c6e70015 0x1b1c00546458dd6 0x1926369800a8c8f) (w 0x1e2005c6d70015 0x8401c40098012 0xd601080348073 0xe201bc021006d)))))) (q (q (q (q (q (w 0x1f401a403980fa 0xde03e8036806b 0xf201dc0170075 0x342d4403d802e) (w 0x7e33d801e80f3 0x1762014c0170051 0x1a842ef45a98cfe 0x177e34885f08bb3)) (q (w 0x17ea2f8c6890be9 0x1a1430345f58d4a 0x181e34a862c8bf7 0x1902316c6a90c71) (w 0x1ab432146398d6a 0x190e35886448c83 0x1922322c68d0c8d 0x1a7400546478d32))) (q (q (w 0x5ec46d80368017 0x9fa01bc20d02c2 0x8340b0820110be 0x8641434649849e) (w 0x6d4227464b827a 0xbe414e41b5888e 0x93c106827e8ca7 0x111c0da84728cb7)) (q (w 0xbc016842c8cbb 0x6c00c81fa8cc7 0x1a8602a80e88cf3 0x1972352c435084d) (w 0x176232ec299055e 0x2cc3ad46a9875a 0x83439346ad8e62 0x83c39246b18432)))) (q (q (q (w 0xf2358c6b10e7a 0x55c0fd403d810a 0x1ae609580c082af 0xfae1f7807507d5) (w 0xcc4251807307e1 0xcec01982e087df 0x1b0e12f84ec8d7f 0x1d4a363c3ff081d)) (q (w 0x8f428846cb905e 0x24ec22c840e8d9f 0x1b5e36387b88da7 0x10f236dc12701d1) (w 0x11643dc46df88ee 0x13b236bc6d70dc7 0x1b2e36586e784a6 0x36a375c3ad0f49))) (q (q (w 0x24b439240db880a 0x22e192808a8ddf 0xc96399894d0e55 0x1fee017802b06f5) (w 0x224e22781b50335 0xdca452c0770652 0x93c11849838166 0xcd429d49858ee2)) (q (w 0xfa400449878672 0xf0c3d5498987ce 0xf343cb498b8f42 0x262e4c5898d878e) (w 0x1e224c7c34706dd 0x1e324c8c78b0786 0x142e4499387fa 0x26562db866e8b93))))) (q (q (q (q (w 0x154429e49978d86 0x14d622e85349333 0xffc3d184910f49 0x12443c7499b87fa) (w 0x26761fe83ff0f1a 0x17624cfc1ed0c91 0xfea387c70f0012 0x1d924d0c08300fe)) (q (w 0xcec17049a3849e 0x269e2a58046934b 0x14d24d4c0e50fcd 0x54411c81e90326) (w 0x7960f284b08a6b 0x80a4d5c1ed0451 0x83410049ad84be 0x26c62928676935f))) (q (q (w 0x1e022ebc5d7117d 0x7b425849b38676 0xd3407187ca936b 0x7b413f49b7869e) (w 0x26ee1a685b69373 0x1b7429d440b8816 0xdfc26749bd8e22 0xcec23c84aa937f)) (q (w 0x270e14582cc9383 0x202a4e2c34f0a1d 0x1fa24e3c3c10152 0x14c24e4c343068a) (w 0x1f424e5c3b9076a 0xa6449c49cd88f2 0xd8418882b100b2 0xe9249cc1bd126a)))) (q (q (q (w 0x16440089cf8db6 0x24d44a88939020a 0x24e627084df037a 0x253e270894f09bd) (w 0x254623083390955 0xb24e8c03305c5 0x2cc39249d38012 0x275e19f836e93ab)) (q (w 0x6624ecc3ff0f35 0x10522c6c0e70b1a 0x266404e49db8552 0x1f224ccc20312fa) (w 0xa442db49dd9396 0x277e1ff87b48523 0x278603e808102f9 0x20ea4f1c33f0f41))) (q (q (w 0x19bc10184ed0152 0xf34479483b8b2e 0x279e1e689d693cb 0xb7a406c4031019) (w 0xae416e49e98552 0x27b6190836a93d7 0x6624f7c7f50a7d 0x23c1b7443b8876)) (q (w 0xe1439749f18696 0xccc1fd49f386fe 0x2341a5836e8667 0x27de1c284d293eb) (w 0x39a2fbc5190bed 0x25d2089c113011e 0x8f42da4975876e 0x1f8e0b087e28b6b))))))) (q (q (q (q (q (q (w 0x27e611f846709b5 0x7924fdc2530b69 0x44c4aa41e5890e 0x136c0d1822e93fb) (w 0x63c22441a3847e 0x27fe01a82e0847f 0x1b32500c2b905c1 0x26960138021134a)) (q (w 0xcc17089c305c5 0x280e2d085ac9387 0xfea502c29f13a1 0x49c1d24a07860e) (w 0xcdc22b84aa9413 0x282e07b83fa88af 0x16240cc4a0d8676 0x2826504839e941f))) (q (q (w 0xb32099c1330a75 0xcc4e882e10542 0x284619f836a8543 0x284e2f788971349) (w 0x15fc2e54a1586e6 0x28660418986942f 0x221a50dc34906d5 0x186e24582bf0c36)) (q (w 0x12aa50ec33b0e81 0xe041ae4a1f8616 0x288e04a83609443 0xb72512c2bb1435) (w 0x14b40234a17942e 0x28a616082dc944f 0xa64515c30d0561 0x28be09e8284945b)))) (q (q (q (w 0x11842594a318432 0x28ce3e48a190a62 0x21ec22f855d101d 0xfec1de81328abb) (w 0xdaa099c33b0776 0xb0451ac41b096a 0x28e623c84ea946f 0x28ee013802306e1)) (q (w 0x85a51ec6330955 0x121c2754a3f8552 0x2042584a4184c2 0x245c2554a438106) (w 0x291e3f9853e948b 0x85c524c8830c21 0x184423f87ac9497 0x17a451b4a4d89d2))) (q (q (w 0xcfc3a14a4f91d2 0x294e0f3827e94a3 0x12ca2c9c5930cd1 0x20c0408a5588be) (w 0x121415e891094af 0x5140cf81989223 0x1f41718700833f 0xa7c1ad4a598106)) (q (w 0xdec19682d694b7 0x297e004802a94bb 0xdc23f5c4050fd5 0x812530c3490576) (w 0x1f22531c2030392 0x2fa08bc31f022e 0x126c27e4a658246 0x18542564a6787ce))))) (q (q (q (q (w 0x117c0e481c510f6 0x69c29841c588fe 0x136c0e2811701fa 0x1fcc413866709d6) (w 0xcdc16c840f0c16 0xff422f84ab095a 0x45a16cc02708fe 0x3f40e281178a62)) (q (w 0x136c27581ab054e 0x209c407840f103a 0x18cc3188929108e 0x11fc1fe845f0c6a) (w 0x9c426d41c5804e 0x1fcc413866709d6 0x12b416c881d0c16 0x71623f845f038a))) (q (q (w 0x1c6416cc37f06ed 0x217449187050976 0x290c38486351252 0xae423f83c1038a) (w 0x25fc20741c58582 0x19c43398929122e 0xff422f81c509d2 0x15c40a941c588fe)) (q (w 0xc2407e83378a6e 0x136c52181ab0286 0x103c40e887b0aba 0x23a44238917101e) (w 0x19c433786731252 0x14de23f83fd08be 0x13a422f83f30955 0x45a2aec47f0a6e)))) (q (q (q (w 0xd142a04117804e 0x50c2de850b055a 0xd942a045718612 0xa2c2b885c50592) (w 0x203c207881d10f6 0x157431a892911d2 0x117c01381c5063e 0x11fc29b84e907fa)) (q (w 0x136c13884ac838b 0x185c47488470c6a 0x14dc27581c50836 0x71622f83fd08fe) (w 0x2342138ca47081d 0x18ca1b2c8b70cd6 0x296c207453790ce 0x15c641184bc8abb))) (q (q (w 0x8f44cf45bd8956 0x91c12480588b8b 0xb1416387ca8c2b 0x22de48e841e9047) (w 0xf34365497f86e2 0x4a408f80ce948f 0x24c427d81df04d2 0x486090813e823f)) (q (w 0x47c1c186b9019e 0x13fc2698019002e 0x83c0598926823f 0x108415946b9827a) (w 0x4a435c800b06fa 0x13ec0ef826900ea 0x13fc26880071262 0x19e4348824f046e)))))) (q (q (q (q (q (w 0xea434c44218d1a 0x1c1ef837f0bb2 0x191c49c85d88d73 0x164446d89d7068e) (w 0x1c05982030b3a 0x1ae400546818d02 0x83c21083c10d02 0x1a3400384d3049e)) (q (w 0x2502210c4ff0d22 0x93c2ef468186fe 0x49413446b98406 0x47c21085fa924f) (w 0x47e027800703e2 0xe920f8c4ff09c2 0x124c44943298652 0x46c09083a08843))) (q (q (w 0xea42ec411b827e 0x275c05480cf0236 0x89436586710bd2 0x13c00c8017000e) (w 0xcfc1e6890f0d0a 0x1a7449a86990d1a 0x190a090c1f10d6a 0x1a640038121076e)) (q (w 0x124427c4121926a 0x196e0f6865a83e3 0x134a34ec4b506ad 0x73c0f74a5b844e) (w 0x5c00d8189031a 0xaa434a401b80a2 0x100420187e894d3 0x29b62e985b294d7)))) (q (q (q (w 0x7b419d8a3113a2 0x17c412786950552 0x1c11282230bf6 0x1a4409086810d32) (w 0xcec1504a6f8d1a 0x266429e85c70d2a 0x215c4bd8a41011e 0x209c10182310fa2)) (q (w 0x16ac2cc85cf0b42 0x9fc32485af0b5a 0x19fc33d820d03da 0x484340869906c6) (w 0x1ad4348824f046e 0x13c028824b023e 0xa863468a6f0cf2 0x2724538c56b02a5))) (q (q (w 0x150420988e514e7 0x19c4231892911d2 0xaa419d87d1102a 0x1a541fe847f14eb) (w 0x1a2400d842f0bea 0x1a6433d800d0542 0x1a4400381210d02 0x144125811f0d6a)) (q (w 0x1a345378679009e 0x146159837c8037 0xa042d7885d0a4d 0x4c4067411f827a) (w 0x12ec32041218152 0x1902125c0070036 0xa86003801b097e 0x802340c3470f89))))) (q (q (q (q (w 0x24d4323468984b2 0x9944be84ea8d1b 0x190410886448d2b 0x14ea35ac0070036) (w 0x1ae23e2c1cb035a 0x1c150864d0fbe 0x1a4612786908d73 0x193c4188a6906ad)) (q (w 0x1ae404680910542 0x191c1c0894094d3 0x2ac005868514d2 0x84400386b9016a) (w 0x1914003801b0c82 0x8dc33c46b9800e 0x92c327884709b6 0x136a125c45f0416))) (q (q (w 0x21741504679847a 0x92e12588a10cca 0x177a488c3db1221 0x92e00386430496) (w 0x1a3600383a90d19 0x25060f3897d0959 0x29a600382390bbd 0x29be24283d109d1)) (q (w 0x14940f58a6904fd 0x1a4435a82a10cb2 0x8dc2ba85bc94d3 0xfd43e482810646) (w 0x1494125867b022a 0x1f7c34882030cb2 0x3453489cb0c9a 0xa8449a86990cfe)))) (q (q (q (w 0x1c00d86410d6a 0x2741c380d08aeb 0xfec09a813d0d0a 0x6400b896f0aea) (w 0x1a4410180a90d72 0x272c2a7864d0fbe 0x1a6433f800d14d2 0xa8432b8605126a)) (q (w 0x176408d801b0d6a 0x3602780070d1a 0x12cc13f84510a45 0x195448b824b001a) (w 0x1ad415086590a4a 0xcec303400d8d22 0xa02006c007001a 0x6607e801781ee))) (q (q (w 0x6e14280f504fd 0x1912027c26312f1 0x1932003c007001a 0x2dc1b7400d8c7e) (w 0x3d62cf820481a3 0x169a07bc28d05d5 0x23741b8424b8a32 0xa9c18382dc84c7)) (q (w 0x99c0578202851b 0x80c08a84ec8543 0x5c4216426784ce 0x14661e58332870f) (w 0x13522bac3c311b5 0x47406045a7885e 0xf6c15e836a8cf7 0x12fc42d82808cff))))))))) (q (q (q (q (q (q (q (q (w 0x1a3618f841a8d0b 0x10aa348ca270069 0xcec258469982de 0xa1a35cc1ed0d6b) (w 0x1a7445e44a98952 0xd142db469d8552 0x24d60e1827e90b7 0x24d20b5c51702d5)) (q (w 0x211c2d645178392 0x25e613f84db126b 0x289e087811109d9 0x29a624b83e309f9) (w 0x29de1cf8331088d 0xdba53cc33f06e1 0x13b253dc3470786 0xf5c1b74a7d87ae))) (q (q (w 0xa8c200841294ff 0x2a0624484ea8547 0x20f253fc34714fd 0xde2541c64d104e) (w 0xf0c1b54a8587c2 0x2a261608a87868e 0x906233824109b5 0x1f9a545c0b30189)) (q (w 0xdba3f3c151029a 0x17d218fc371063e 0x2a3623a847f0cc6 0x2a32547c4910859) (w 0x9643224a8d800e 0x2a4e08180e89523 0x87408f4a958742 0x2a5e1bf87fa823f)))) (q (q (q (w 0x1b4038850307e2 0xc344e74a99800e 0x7d41b086150492 0x1b42718a950d76) (w 0x6cc0cd49cf800e 0xc3618682fa8367 0xc3422682170c59 0xa7c25d864f10ce)) (q (w 0x1c432081f506c2 0x1bc27181b3139e 0x3542fd430d800e 0x4c409e84c70992) (w 0xcec2fa83fb0852 0xac01780290582 0x181c1b58007005a 0x19d41a385e90c0a))) (q (q (w 0xf1c277800b0ce2 0x2a645468a9106fa 0x176418684ff0c72 0xac01784df139e) (w 0x1c54b430d800e 0x273e00684ba89df 0x273a548c1f506c1 0xf5c2744a9587fe)) (q (w 0x2a6618882b0952f 0x10b254dc30d06b6 0x181c218833b1242 0xbc25d8655122e) (w 0x19041868451005a 0x291432a4921800e 0x2a6454884e0953b 0x2a6c1868921098e))))) (q (q (q (q (w 0xc3454c8a909243 0x18b423b8506953f 0xc3422886bb0fae 0x12ec32a89170c0e) (w 0xbc49084290bea 0xd840528007005a 0xfea186c30d1532 0x4f41e6888110c2)) (q (w 0x17ec31c82c10676 0x13bc1c284ff0016 0x2a7c270830d0c82 0x10a42fa8a9b0c0e) (w 0x1c016802f1242 0x1f5e00387d6861b 0x198a02cc00700b1 0x1c0174663800e))) (q (q (w 0x1fee00387fa805f 0x1c2016c0070059 0x1c0154071800e 0x1b6003806c8057) (w 0x274a037c00700dd 0x1c4a74861800e 0x253e0038a5e9243 0xa1a003c0070c29)) (q (w 0x114425284e3046e 0x32c16d87028c2b 0x274e14f8361012a 0x14ea50dc28b1435) (w 0x148c1404a5f83d6 0x131432c85250a47 0x141a54dc21d027a 0x1e6254fc8e90c6a)))) (q (q (q (w 0x2cc3994aa18fde 0x2a84100820302c2 0x1bcc00485fa9547 0xca619483a08bf7) (w 0x2a9625e87fd042d 0x5600a80130829 0x2a9e3ba89470ec5 0x215c51381c70f91)) (q (w 0xfd43424a2789d6 0x1bec00486448d0b 0x2aae0b784269553 0x27124a2c9450fad) (w 0xdfc1ad49c5869a 0x204c2bf8a34955b 0x2abe217882c946b 0x28aa558c51b0c5d))) (q (q (w 0x114c21e47c38f86 0x2ace06080d49457 0x1934413882f0df5 0x214255ac3cd0976) (w 0x19c5594851904e 0x103a559c087010a 0xcec15484ab0a6e 0x2ae649a8280956f)) (q (w 0x25e38b80971209 0x241626584c70319 0x62a55dc1390e3d 0xcfc4854abd8446) (w 0x1f861ad87e0957f 0x1042560c0a30715 0x1ff4209445988b2 0x8dc13f47fd8976)))))) (q (q (q (q (q (w 0x2b0e22884a509c6 0x1c3a562c1a904fd 0x12a41fd4ac78752 0x2b2622988d88953) (w 0x10d2565c27b0451 0x60621684250302 0x2b36034806704d1 0xe7a567c19b089d)) (q (w 0x9643f84ad185f2 0xc6c19184aa95a7 0x12602483a08637 0x15f601982190af9) (w 0x297a4f6c32313d9 0x1ec33e8a5f83ce 0x8441034ad58d6e 0xd1c1eb88b8840f))) (q (q (w 0x10bc0b9818495af 0xa5c483837a95b3 0x2ab41bf893f0562 0x17f41fd4907809a) (w 0x96409e884f15b7 0x89c5594add879a 0x1c2c56e86f3070a 0x1bec381833b120e)) (q (w 0x14e424384b09567 0xd415e852915aa 0xed417182dd026a 0x16ac2e5801907f6) (w 0x1adc03d85fd0c62 0x109256ec33b079a 0x11d438982b9085e 0x15fc27888b906d6)))) (q (q (q (w 0x14aa56fc3cd104e 0x2b2c01a84631396 0x172c56e83fb05c6 0xaa456f85fd0c62) (w 0x19f406187030676 0x5d437d825900f6 0x1c1c385833f079a 0x243c3794add9566)) (q (w 0x1c2c1e6833f15ba 0x243e55987070df6 0xce419a82a115a9 0x14941dc83fb050a) (w 0x19d433b85990c0a 0x4f412c882f0ce2 0x2fc1be4339841e 0xcec15482dd0572))) (q (q (w 0x30c03385cf0e06 0x69c0f389dc95ab 0x2b542d78281050a 0xce41e083d107a6) (w 0x1ec33e813d041e 0x1c1c37d82590d6e 0x11220d3c90f1566 0x114c38b83398336)) (q (w 0x11fc1fe8ab708a2 0x10bc38187130946 0x69c3798383105a 0x1ac5598707121e) (w 0x69e27280690096 0xa8c45e81ad1395 0xa8e03d867d0802 0x170c151882b0599))))) (q (q (q (q (w 0xb7401a85290a56 0x219c19d82a905c6 0x215c32a88970c9e 0xa8e25e864d104e) (w 0x9641e98135113d 0xd8c15187028947 0x2ad438542a382ea 0x2802151c71b0546)) (q (w 0xf042948377006a 0x25ec417833b0a72 0x20fc38583810e06 0x5d435b807b090e) (w 0x13ac379825910ae 0x225c12c82a30e0e 0x12f432688270caa 0x1bea151c71b0422))) (q (q (w 0x50c46c452b9122 0x1a24055816d101a 0x14ac23f84a50406 0x79c29e87c91036) (w 0xa8c09e84a3050a 0x1f7c302852510ae 0x193432b8659104e 0x69c38d8211097a)) (q (w 0x96435b807b0cfa 0xaca0d3c1750df6 0xf1c41742a38536 0x2240428abc8947) (w 0x20bc1e080488a57 0x12c02684728093 0x20ae4c088d09037 0x20ac47382f90d75)))) (q (q (q (w 0x206c0d386f704b2 0x1bec38f83ad0e1e 0x206e033806900d6 0x1c5c44fc4791055) (w 0x1bdc37d82591036 0x206e38f845f034e 0x1ac25180490e1d 0x12637d806700d2)) (q (w 0x9640f68ac30b29 0x19dc2928673122e 0x69c37b820d0092 0x20aa024c81b0df6) (w 0x9fc11b84e308a2 0x206c37d820d04b2 0x69c37b81ed0092 0x206e19d87028b2b))) (q (q (w 0x16542d889170962 0x1240d386f703da 0x58430c841c8093 0x22fa0d3c25907fa) (w 0x86c25e459588c6 0x20ae07e85308c33 0x239e1e9825d09d9 0xa1a199c3d10665)) (q (w 0x8a2487c1a9035e 0x245c0be89d1081a 0x180430188850b9e 0x4f40f6833b07f6) (w 0x13c20bec0330432 0x14241b0497b91d6 0x13ac0e489589303 0xffc5644a01891a))))))) (q (q (q (q (q (q (w 0x2ad62db85ea9567 0x1c2c0598a23018d 0x1c1c14f871b155a 0x217446089d1097e) (w 0xcec49485590b9e 0x14aa063c03307fe 0x12fc37b871b085e 0x12ac31a885d018e)) (q (w 0x124438b833b08a6 0x83c381815908ea 0x31e02487230df6 0x12fc01988fb0e35) (w 0x83c2e7885d05c2 0x10b415c84270df6 0x1c0c19d8159018e 0x10bc2e886f68a57))) (q (q (w 0x2aea2e8c159084e 0x124391845108be 0x18d406385d111f7 0x20ac14045d18a56) (w 0x13f4247824d0c56 0x7ac1fd83c10636 0x105c03d867d027a 0x18ae2598723086e)) (q (w 0x18aa415cab1091d 0x72c2d782dd054e 0x12fc32a88970b7a 0x31c21682b9041e) (w 0x18d42e8871b02b2 0x1bec19d852b0c02 0x1042315c0490e06 0x1aea511c4030286)))) (q (q (q (w 0x18ac22884470536 0x18ae0ac80c7085a 0x5b42bb856d02a5 0x12cc51181a50396) (w 0x1c5c2298ab30b7a 0x5d432788670c56 0x174438d8435097e 0x105c19d852b0c6a)) (q (w 0x109c37d820f0e06 0xfea063c159018e 0x181425581cb8c1a 0x131432a8657122e) (w 0x117c282813d043a 0xcec02487230e3e 0x80437d452b8972 0x12ac23a84fd049a))) (q (q (w 0x245c0248723018e 0xf0432687df0caa 0x131432b860507f6 0x15b619d813d043a) (w 0x124427e824d0a45 0x15b422884530e2e 0x181429283fb0782 0x87426286570cb2)) (q (w 0x1c8c295833b027a 0x73408b452b8092 0x12c407c82a7035e 0xb843258a310966) (w 0x16c431a80cb13a2 0x160c44288630ba6 0x7b40be817b0b0a 0x1ec33e82190066))))) (q (q (q (q (w 0x7c22b6c13d0676 0x13fc26f8471159a 0x124391804b009a 0xce22e8c52b0e36) (w 0x1836034804b0922 0xb4c14b898106b5 0x2541ae406b80d6 0x24a42ac8097018a)) (q (w 0x109423a84ab0c6a 0x241c38580b300d6 0x1c5c1ff83b70e0e 0x174438f84730c1a) (w 0x10bc37d820f11f6 0x1c6c09e856d0dee 0x12c026833b0a56 0x1c0c06380490e46))) (q (q (w 0x1c5c228833880d7 0x12c38188c1117a 0x1ac38983fd00d2 0xff42bc40978e0e) (w 0x45a063c06b0e26 0x12a428b8a9b0772 0x118c2718237027a 0x1ec33e80c708a2)) (q (w 0x196429286570c0a 0xff420d89590e0e 0x25c23a89510fea 0x1c4c25d8655122e) (w 0x4f44e9409780d6 0x5e42188186818f 0x5641b080950196 0x52c14f80c7083e)))) (q (q (q (w 0x4f430a880f081e 0x12e41fe8089010a 0x195c43186550fea 0x1c4c25d86590a4a) (w 0x103a0bcc09700d6 0x1ac38983fd018e 0xa0446386fe818f 0x31c22884e3046e)) (q (w 0x25c09e81790836 0x218c32a87f507fa 0x12ec32c85250cae 0x25e10e806b0e26) (w 0x12aa063c20f0df5 0x11d42d889171036 0x9a412784f90502 0x1a403386ff0df6))) (q (q (w 0x1384063823708a2 0x12439184ff09be 0x25c063c71b027a 0x2a7c30281ca812f) (w 0xcec160841f0c3a 0x56428687030e16 0x214111818509a6 0x12439183fd0112)) (q (w 0x5842b6870282f3 0x4f40bc86f70df6 0x117c20788550296 0x1c4c1fe80970e3e) (w 0x72c2de417980d6 0x117c02487230676 0x1c0c25d86570c0a 0x25c38f813d043a)))))) (q (q (q (q (q (w 0x19220bcc1790e36 0x7b437d86ff047a 0x2240428904830f 0x14140c386f70fc2) (w 0xa7c42a814b02f2 0x25c38f845f081e 0x1ae035871307fa 0x83c1278ab909b5)) (q (w 0x4f437f86fb047a 0x31a04bc71f08be 0x1ac3f986550976 0x9a40f8406b812e) (w 0x19c45e83fd0e26 0x12c026847100d2 0x12439184df08a2 0xe04462404b9162))) (q (q (w 0x21411080a301ae 0x1c1c03586f3010e 0x24b2025c71b0096 0x12c37b821b0ae2) (w 0x1c6c19d84df08a2 0x19e437f404b8e06 0x131422f864f108e 0x13410886fa809b)) (q (w 0x25e0548820809b 0x1c6c025804d0e3d 0x13605183608097 0x912025c5050095) (w 0x261c49740c78496 0x8e411d88cd09c6 0x196c0f6815d046e 0x245c35b807b0cfa)))) (q (q (q (w 0x82c32c85250caa 0x88437b407b8df6 0x1bec127820100f6 0x1ac379820b0dfe) (w 0x12c25d864d0fbe 0x1a74381407b8e36 0x7e4271870708a2 0x61406780950146)) (q (w 0x80410181590152 0x2240438085049e 0x20c4433806b0de6 0x12ec32687df0c9e) (w 0x12c38d821100f6 0xfe4496407b8dfe 0x195448b84e308a2 0x7b413f8237050a))) (q (q (w 0x1964292807b0dee 0x12c38d82110976 0x12c12786fe8097 0x2b640c6404b8df6) (w 0x2240428069044e 0x1ee025806b0de6 0x33c06b83830181 0x894043808500ce)) (q (w 0x19e03586f30096 0x1244547829b1125 0x1fcc20783fd0e26 0xcfc15483570bce) (w 0xe0c284870b0e06 0x1c1c35d80490e46 0x1ac379804b11ee 0x7dc03d8171012a))))) (q (q (q (q (w 0x196a034c06900ce 0x21611e8679126a 0x1a443584ff0e3e 0x1c8c025806b0de6) (w 0x1bdc37f86fb0092 0x12603381f700f6 0x1144271845f0e3d 0x12603381f50092)) (q (w 0x12e2e78a051559 0x20da033c0f50c3d 0xf44443406982b2 0x1ee11e865a80d7) (w 0xfea043c48313b9 0x97c100408984f6 0x3d602488708183 0x5e602480090cc5))) (q (q (w 0x61e02480090be9 0x66a0e5c3270545 0x10143e341f983aa 0x92e19888a4848b) (w 0x26f213dc3ff1455 0x9c41142a38d46 0x12a600987e68673 0x2b4a284c4370da5)) (q (w 0x124430450d841e 0x62a2b6c1dd0a57 0x24321457983a2 0x77c24f45d18092) (w 0xcec50b88b88bcf 0x17d619f82c10552 0x125e1f3849709ed 0x103a306c9ef11f1)))) (q (q (q (w 0x1244a7461587fa 0x83c12785b48c57 0x19f609482688c93 0x1b9a34ec2f905a5) (w 0x201a35bc6791066 0x20cc33c46bb85ca 0x2862379c9130da7 0x97c10446f7826a)) (q (w 0x1bee19f800c8413 0x22fc28b8147141d 0x8bc18580f308aa 0x19e44fc82010462) (w 0x193c2d08847047a 0x1964292864d0fbe 0x145e42388a081e7 0x250a006c3ff0019))) (q (q (w 0x48c07446ff825a 0x1c1e24e84fc8e07 0x142c04c80df0125 0x10bc21340938a62) (w 0xc9c14d82fa8133 0x2ec48e837281bf 0x19cc4f242fb8582 0x251426f470b8fea)) (q (w 0x84448647138092 0x177a38dc24f0e2f 0x66a38fc0490012 0x66e226844703b2) (w 0x21ea391c25909e1 0x1f8623f87c792f6 0x28ca3f3c8eb12b1 0x107c20e83210906)))))))) (q (q (q (q (q (q (q (w 0x8e42cd89170fea 0x233413f801b0402 0x1abc0b0877507fa 0x206e0f6871d0dd2) (w 0x5c2411ca1706e1 0xcac1cf483383ba 0x12400485f0906f 0x1243eb844890c3)) (q (w 0x27ec49a867890e3 0x6f40dd81fa9127 0x84407984bc914b 0x22c6188836081e7) (w 0x1241f183e51279 0x2316024893c9183 0x14f222cc3ff08b1 0xd7a06ec04701ba))) (q (q (w 0x1243eb435f8702 0x16602480588faf 0xea401c0491005 0x1244c4403b8092) (w 0x260248008918f 0x248247bc0491271 0x12400348fb8092 0x19bc2d08954800f)) (q (w 0x8340ad86888093 0x6be0d78ac48d13 0x13e2173c2e70a75 0x93c1174905893a) (w 0x3ce12780f2920f 0x36a486c1ed1461 0x286206dc4890a3e 0x11bc33c451f919a)))) (q (q (q (w 0x844393446f8452 0xc4402c491d843a 0x248649f8aad020a 0x98e19f82630975) (w 0x3fe06780ff027d 0x35209fc8c706f9 0x6dc0f740d5807a 0x2a0dbc18b0312)) (q (w 0xb44017400b8012 0x231e0f6895683df 0x24d624a84930c55 0x10b249cc0090c71) (w 0x171c023493d85a2 0x164e2c98230928b 0x253e3a786bf0e71 0x26a24bdc21b1371))) (q (q (w 0x15c4114498181c2 0x1bde37b82848ae3 0x1a421afc0a306bd 0x7ea348c13b027a) (w 0xe04453415582aa 0x26261688644930f 0x86e10d81ed0ae1 0xca619489370749)) (q (w 0x9c22b8c4050c19 0x13da306c45307fe 0x26a61f1839f0656 0x1d543af894d0eb9) (w 0x26f610b879a9373 0x274e3df8a4b0f6d 0x1e72441c883081d 0xedc3c849e5879a))))) (q (q (q (q (w 0xc96192873493df 0x1edc3d8870b0175 0x24324fcc7bf0f3e 0x1eb439985e11362) (w 0x17863d987990e92 0x7144fdc3cd0f31 0x1efc1e6879e940b 0x1b5c29b894c941f)) (q (w 0x285e3c387b90f66 0x117c50b88831499 0x27e43c248839276 0x1dac19f876893f3) (w 0x1e3c202878c9457 0x292e202841c9467 0x240e48182170f6d 0x1e843d981370f0d))) (q (q (w 0x2a6e08080e8826f 0xe8e09681250745 0x112254fc5251219 0x27ea558c1df03ae) (w 0x2ae627684eb08fe 0x58430588130fd5 0x1ecc3dc87650dae 0x12f236bc7510f7e)) (q (w 0x114c3db4abb923a 0x24a44814abd88be 0xac2481c4ed0ce2 0x21a2562c0e900aa) (w 0x140426948698066 0x2b361ba82d29593 0x1d8c17dc0b305f5 0x1edc3d8879f0e72)))) (q (q (q (w 0x1a8415b4ad38f0a 0x1e541db87be95ab 0x1486290867895b3 0x2b6208cc1190f6d) (w 0x1eea481c93b1206 0x199c33c49ef93de 0x2b5656a83a495bb 0x1ee256fc073116a)) (q (w 0x2a4c2714ae1842e 0x2435082b495c7 0x9bc45a87d3074a 0xad656f88b50746) (w 0xe1a1d1c1610fd5 0x28b41cf4387885e 0x1dc455287728d43 0x1dbc05d87668fa7))) (q (q (w 0x150c33c894b0ed6 0x182c3f988130cce 0x1fce22f893b081e 0x10c41ae838515a6) (w 0xa7c0378297085a 0x2b1245ac1251536 0xf7c07a88b50012 0x1a841e083e309ea)) (q (w 0xad615a8329024a 0x9aa45ac29705a5 0x285c3df42b5856a 0x138c5498328942f) (w 0x9a215ac6ff056a 0x253c3c24ac580ee 0x22364468682929f 0x1d12122c8eb0489)))))) (q (q (q (q (q (w 0x2992475c7591542 0x2a861be83770706 0x77c3e181df088d 0x1f0c2234adf856a) (w 0x9bc15a86a109ea 0x13da137cadf0dfe 0x2ec3d842b583be 0x1f0e3db87850f3e)) (q (w 0x2b7e3b580b30e51 0x2b963c9833f0f3d 0x1daa10ac2150fc5 0x11e43d6421f843e) (w 0xedc3c747e388fe 0x2ba6129877095cf 0x34a575c2530ee9 0x2a6a33dc0d70cf6))) (q (q (w 0xca41ae8127824e 0x2bbe12f875695db 0x2bc63cd8ae910f1 0x1e12579c24f0ec5) (w 0x2bd63cf87b11172 0x49e1cf81270749 0x2a6a57bc2590ea5 0x1a84194835d07ca)) (q (w 0x2bee57686a095f3 0x2bf624e816f0859 0x1a841d280550db5 0x61a57fca2d0562) (w 0x24e2495c5d11256 0x2c062e88187038a 0x2c0e3b786c30eb9 0x7642264b0588fe)))) (q (q (q (w 0x1c271444d888e 0x1d5a584c2f3160f 0xedc3c44b0b849e 0x1d54514875c961b) (w 0x1d5445c875c9453 0x1d6412788ea961f 0xcec51448eb8ed6 0x12aa514c7550eb2)) (q (w 0x1cca0d4c4b10352 0x24da588c79911b6 0x2c4e1d083a507c6 0x24e258ac0f30ec9) (w 0x29da58bc71f0dce 0x244c10f4a7785ee 0x2c1658284e8843f 0x19e24f1c9e30f29))) (q (q (w 0x2c663bb87bf0dc6 0x1dba4f2c9e50f79 0xedc3b44b1b84a6 0x268c3bb4b1d8eea) (w 0x2c7e2e9863a9347 0x1efa381c7030741 0x1c843598777162a 0x2b9c3db4b158f7a)) (q (w 0x2c8e12987669643 0x1ec43cf89150f09 0x25260b08948964b 0x3a2593c47f1225) (w 0x1ec2594c3a51412 0x2c343cf4b2b876e 0x2cbe595878c965b 0x1dc2598c24f0eb9))))) (q (q (q (q (w 0x1dac394875305f6 0x21217dc7670ede 0x267c3a5408588be 0x2a6a599c75f0f5a) (w 0x49c194893700ea 0x1d444cf8764926f 0x2c0259ac7770f66 0x2cde037807100da)) (q (w 0x220a59cc12706b9 0x220e50b89f9140a 0x1422500ca010a75 0x52c20a45698ad2) (w 0x285e5878758940b 0x1f0e59288990f85 0x213630884791099 0x15a63dc85690f7d))) (q (q (w 0x24a442385430231 0x1f8c27486710cde 0x228a08cc93b0ad2 0x1e043cd87e30e16) (w 0x1c8a2b4c7ad0f72 0x26cc3f184b10cd6 0x2244cc7b90ebe 0x11365048a77089a)) (q (w 0x1f02417c82f0ebd 0xcfc45c47c18422 0x1e3c3d6879b14ef 0x20be308882e9677) (w 0x29263da8a490d8d 0x1e0259ecafd0869 0x114c5244b3b9676 0x7642164a498f6a)))) (q (q (q (w 0x11e455b41d983aa 0x2d062298b3f87fe 0x211c26d86c71295 0x292425d864f10ce) (w 0xf044e98abd162a 0x2bfc14c844d053e 0x1414482843093a7 0x28244e983e30012)) (q (w 0x274e57f829904de 0x29261d28a0915c5 0x274e57f829913a6 0xe7a571c3ff0f6d) (w 0x274e57f829913a6 0x24a455e893b081d 0x1b5c14f8a4d0ce2 0x1b5e14b829f070e))) (q (q (w 0x1e4a441c42f1105 0x2c563db8785167e 0x55a59fc3b70ead 0x24fc26680531106) (w 0x49c57d86db1526 0x220e14f83a51412 0x220a57dc3310941 0xf8400448838532)) (q (w 0x188c4044b4387ba 0x15a4481866f0456 0x1f8c5268119163a 0x1b5c2178ad91276) (w 0xa7c57d88831686 0x1cc56a41198782 0x1b5e55e8b148457 0x274c08c88830455))))))) (q (q (q (q (q (q (w 0x46657f8299089a 0x131c48287f30f85 0xf7c14f82b715f2 0x2458986db00aa) (w 0x9bc08c83e307ca 0x2bfc14c844d13a6 0x8ae1c288a68233 0xa645248119073d)) (q (w 0x25243aa411995fe 0x9be3b387410efe 0x252214cc17d0e71 0x1d943bb83a30fee) (w 0xe8e3d987510f72 0x1d5a3e1caf30ee9 0x1de23f9c74302c2 0x58452547f78676))) (q (q (w 0x1d143cc879b0eb2 0x229e12989a29107 0xd82481c9290c01 0x1424e9c35b1582) (w 0xdf2028c0090c56 0xcec522462b8396 0x45408880c8948b 0x292605283608223)) (q (w 0x106a4ffc52d13fd 0x8f44634a4b880e 0x2b063138672918f 0x1da256ac9b30955) (w 0x1aec1cf4af39226 0x175c07b46bb8c46 0xc240d580fd063a 0x11642848511100e)))) (q (q (q (w 0x188c42386711252 0x277222cc4e90cde 0x217430c450987a6 0xa7c47881188a23) (w 0xc4e17983128c33 0x201e0138025083d 0x219c23283090c29 0x1494121801688cb)) (q (w 0xc2c20740178cb2 0x57c24689588487 0x14261e8850882bf 0xa12478c301160d) (w 0x191a57cc07f0102 0x28b41b04afb876e 0x1c2416082e095ff 0x912589c08300fa))) (q (q (w 0x1e0424484e908b2 0x1dea122c6930e02 0x2c242234459879a 0x2c5619f87568913) (w 0x18fa5a1c2b910f9 0x7143cf49c99392 0x2d1e0e28792968b 0x1d4a593cb270e51)) (q (w 0x2362448c9131122 0xbe40374b4987fa 0x24a449981849697 0x2134338815903c2) (w 0x36e2298a4d01b6 0x12b2426c12706c1 0x245c24189590386 0xc8c4ee41c38fea))))) (q (q (q (q (w 0x2d361ef84f69267 0x7ea5a7c6791639 0x60e11080d70306 0xd82226c2f90899) (w 0x4f45454b519536 0x2c743678ae696a7 0x49431583a68d9f 0x1de2094c3df0252)) (q (w 0x18ae3c6878910fe 0x1c025aac6a113a5 0x8fa589c7111626 0x168433c822f08a2) (w 0x274a11fc23d108e 0x2d441d04b57853e 0xd840928a9a96a3 0xedc3c641258742))) (q (q (w 0x1e7c19f863e96b3 0x1a845a84b5b8f26 0xb1c16287cc96bb 0x1b7e20286de96bf) (w 0x2d8603a8073093d 0xcbc195829d00e1 0x2cce4a58b3296c7 0x1da43b583fd11ad)) (q (w 0xc241214b658ede 0x704085858c8487 0x162085c27f0502 0x3a41d341c18206) (w 0x2b12074c07505ea 0x254c27142f580ea 0x1dac5a98728874f 0x11dc3cc458d8ea6)))) (q (q (q (w 0x1d7a5a9c27b158b 0x4f439a4b678422 0x2dae19582fc96d3 0x164a5b6c8d10e7d) (w 0x164e11e8679049e 0x18c22d1c5a30461 0x20dc2f346218c42 0x2dc627b84fb16df)) (q (w 0x5a43e680930f91 0x106c20e88e5058e 0x9c43fa82ab054a 0xff419f853f096e) (w 0x23a4451826e8127 0x72c1cf4b738b32 0x1da25bbc37716eb 0x11641224aef95de))) (q (q (w 0x2de65ba82d8848b 0x228e45186bb0c2d 0x2dd45bdcaa10741 0x2946528874496eb) (w 0x28c11283850cf5 0x2df642f89488cf7 0x2dfe3a185c50ead 0x8a40a5803112bd)) (q (w 0x245c42a82e110fa 0x199c49485cf11d2 0x117c16086790cca 0x248a42ac7790676) (w 0xedc42a45218a42 0x10cc58e8223161a 0x6b404349238862 0x204c408840f10fe)))))) (q (q (q (q (q (w 0xf3c2e685cb10ce 0xaa42fa8b250796 0x1c7437486af0f0a 0x1e4c043c79f07fa) (w 0x7143bb49239246 0x2c96463874292bf 0x7143ca85210f0d 0xaa43c3452188be)) (q (w 0x71456c4b818f2a 0x125c0ef80509707 0x13ec5b884f70252 0x1462188b77098e) (w 0x1d8a094c9231706 0x1ba4357877514ea 0xff402887bf08fe 0x1e4c219878502ea))) (q (q (w 0x28da094c9230252 0x23a42f48789079a 0x1d5c3fb8814892f 0x28de5bf87689247) (w 0x29d63f184770f71 0x13ec27b82f50bcd 0x194c07482d4970b 0x2de45248b3701d3)) (q (w 0x228a59bc6a10862 0x2e1e3c387a114ea 0x1f8c12288a31689 0xe3c2b489f9170e) (w 0x4a459b8b791276 0x1b45a842458862 0x1460288a4901d2 0xd6c09284c709f5)))) (q (q (q (w 0x4a421882450d42 0x23a45b9888281d3 0x2b645c186d68253 0x9c61548270848b) (w 0x22022b4c8550ed1 0xb8242ac2c10e16 0x258c5924881963e 0x228e0748b2e9107)) (q (w 0x28f2463c8c70e91 0x1eb43f1833b0d76 0x1ecc4518b370efe 0x3a607487b108be) (w 0x228c07486a100a1 0x2dc4263835a80a3 0x228c07484310d42 0xff44ca405180a2))) (q (q (w 0x1d44528847f1226 0x11fc1e6836481d3 0x16bc28f892c86cb 0x166c2cc89170386) (w 0x252410682390476 0x1acc3768765166a 0x114c44f41c383da 0x29e05388a48a3f)) (q (w 0x1c0e17e80550e05 0x2c1a385c70b10fd 0xf342fa43138626 0x227e3b587690ece) (w 0x1502451cb750861 0x103c0d6814314e6 0x258e49482a91022 0x1dec3aa8b5f13ad))))) (q (q (q (q (w 0x107440e896308b2 0x2c4c403862b0836 0x24a42e785e911d2 0x11fc1fe89130ce2) (w 0x1dac385876688b3 0x2b0a315c47f08b2 0x103c09b841b03fa 0x175443388130a4a)) (q (w 0x247c41185cd0b96 0x268c15482c10676 0x1e1c4f187950eca 0x18ae1fe862b0f42) (w 0xc4090470b82ea 0x4864f383fb012a 0x18141ab82e31622 0x19d42f285cf0bd2))) (q (q (w 0xcec19f88790ce2 0x1e644fd825f0552 0x1e343d9875d0efe 0x88c451870b0ede) (w 0x228e02884310866 0x18141ab812105c5 0x4862f285cf0bd2 0x13ec498871316dd)) (q (w 0x228c028843109fe 0x4643eb89369147 0xd741d0835b0202 0x14445188f7098e) (w 0x83c2da40518862 0xe0c11384d48203 0x2c2c08087569147 0x117c26d86690a4a)))) (q (q (q (w 0xedc3b4872d047a 0x1e242b48a368203 0x14426a83830f1a 0x1e32080c101076e) (w 0x40411183b7146e 0x19a429286488203 0x2dd404387b0926f 0x2432043c1010f26)) (q (w 0x83c467410196fa 0x258e5a38794919f 0x233a4fcc22509a9 0x16d62da885f90be) (w 0x83c3c487570e5a 0x28de58587570e5a 0x13f251ec24f0e4d 0x11442554a5185ea))) (q (q (w 0x125e23f8496963f 0x39a461c34b1185 0x1c4c5c24b258ac2 0x2ada59ac08709fe) (w 0x233c3ab4b3788a6 0x178a5a3c7890e5a 0x2d7e3ac872f041e 0x1dfa5b7c93b0b6d)) (q (w 0x1e345b8c7ad166e 0x2df6112868696e7 0x103c09b87c510fd 0x172c43388131022) (w 0x247c1e583cf0b9a 0xed416085f50552 0x1c841fe87870772 0x1e543d986b30dda)))))))))) (q (q (w 0x150209bcb350f42 0x244c338833f07fa 0x19442a047c588fe 0x25441fe82390476) (w 0x1b543ac8b5f11ca 0x2d1c3e2869b0e12 0x166447489170a4a 0x244c33886730cee)) (w 0x17a4588465188fe 0x27ec3ae8671067e 0x194455c878d0f32 0x194659a8137114e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,16980213949),(4,113262785314974),(5,963883581633183830),(6,25300918354),(8,1243039678521843730),(10,23891640325),(11,1697925783156621341),(12,175926021652509),(13,1441185969377509405),(14,14228693186),(15,1589255),(20,1589385),(21,1589399),(22,1589415),(23,1630402),(26,145138219417609),(27,465555464738499039330294547833959467057193),(28,145140367032329),(29,1245321),(30,1376393),(35,14610163604140780027908),(36,14130777950603501297690),(37,1042420776643620464532289560601),(38,14295793817),(39,210015244214303),(40,128108541493467),(43,16913375466),(44,13691617436),(50,14942214005766452543494),(51,1616823056242884630),(52,127558851878951),(53,210015244574799),(54,1589407),(55,1589423),(56,1695938),(60,1589253),(61,1441220604195168297),(66,68723436609577),(67,9298280535915566424276),(68,1585318751250096177),(69,1827025),(73,1226688005017269344034630605483455217248813060),(75,1148538315932745751),(76,1121527164602491046),(77,1243008891927830546),(78,10256777031044749778962),(83,8744711555226010878104),(92,1582161660512826952449269436645382),(93,1612347497383649353),(95,10604445847),(96,11437553315291949621286),(99,307032101584110996091390001156),(104,12617996332616565317663),(106,7969822194543677874326),(109,4746653355289385468459341755244638),(110,65798368007487139863547262943834980356),(111,119860459299015),(116,76774685706847987173908520),(121,4612230986421583872004),(122,113262516822174),(123,12175256455500821782597),(127,55616417571542299204288648),(128,3800308534800348946457),(133,3568263526443546791099684667418792828747341842),(136,10330604554030355259400),(137,1270064574820999191),(139,1927017100693637863179502787624964),(140,129758010237125),(141,14698160284),(143,66524614721561),(144,4784082911166060950419490620048268445713244228),(146,999919528095285439),(147,14698496149),(148,1042416243725203783864793489506),(153,479138343718855139320924615017064696954884),(155,75264118773204100681728126),(156,140204713124076),(159,9408807860376494784662),(160,10805821592),(169,1315075283132653602),(170,846777896626626708),(171,846777896559509652),(175,1612358492499599401),(181,12628761323979081256974991411682344964),(182,10847144907794660253730),(184,11678318759),(185,15436464295),(188,1071983718733037726),(190,51681945788441),(192,1117023564975358137),(193,70427898832761641369804948),(195,1035941175671111782),(205,129758144315564),(207,1342130966160039973),(209,14020939695025891532845),(211,572017632728244265),(212,202317522141229),(215,1441211808303480877),(216,130870204740245898366631972),(217,12685000875),(218,130857655943341),(219,8560118008201522495624),(224,112162871017627),(225,628943059390274542526299332649),(226,8523849831),(229,15436701895),(236,127006881996971),(242,1657394487229800489),(247,15503909063),(248,1153061708111863998),(252,11544125607),(255,8053252101),(259,11437526295343385591830),(260,11437553315291882373142),(266,544992183921860649),(267,23891632196),(269,66527701835817),(271,210021083242606),(276,202317387866160),(277,16711852185),(287,15385656543386085605435),(288,25502392365),(289,23891558477),(290,1144052859522416743),(293,15772410063),(305,544983389372465174),(307,14094708658021329199135),(309,2080959),(310,1121514519010992287),(311,170439738720328),(312,486442641530699849),(317,199018987479114),(326,180325074935878),(328,229253677883459),(330,126034132625999394608021571),(332,9297843628469004083241),(336,11437553313642614874137),(337,569483248557709473859642834972),(342,11953868503918762827842),(344,13691822274),(345,126457663250626),(346,1153061707239121071),(347,14228750533),(356,12027664488512367419458),(357,12027736546106405347394),(358,12027736550504854511682),(361,117661570228418),(362,126458200178887),(363,126457663250629),(364,1121518367436087494),(371,145655974592827369775372087065332959723524),(378,1695935),(381,8634112172068310859834),(386,1441182670104338464),(390,16980287682),(393,9335115480016407363780),(396,12617964804669589348377),(397,202317388046415),(399,1540278906820091926),(402,13577857607017073451032),(404,128657558904986),(409,1585336893124976672),(411,188180185631299740482142339076),(412,2089303612203088261587729672962052),(414,2089281327771555914135819929124868),(424,123313754401981196552126482),(431,118211795779737),(434,4685959440112669909033),(451,9187550533527279288494),(465,1144042963648970878),(467,139103925928093),(501,139652943790294),(503,1144045712428490966),(517,229255355785283),(528,1058472919918264494),(541,90069069184355891866329122),(550,129758144454851),(555,1657385143193149513),(556,69521130789137672137302056),(557,195720251088973),(562,229256563843149),(566,9777125665127778091014),(567,563009331948642352),(580,1139541563448058075),(587,127247338675736215229726793),(593,210015244476471),(595,4685968424769855873062),(596,188186834760201105790816354310),(599,1657454962382864432),(603,28991832146),(609,25233924151),(631,136903627808962),(643,202317522370633),(644,314465485102856119571089244164),(645,14499438098204019703812),(646,1396185709312139289),(647,14647012050793696116740),(648,28253823017),(649,14794586003383372529668),(650,14942159955973048942596),(651,27985420347),(652,1585314902892421152),(653,15089787958356128956422),(654,140754200363177),(655,69826169520169),(656,1144030861974102075),(657,11807055747626371055648),(658,3547457),(659,25233924121),(661,113261375971486),(662,3252489),(663,544989436686442532),(664,14499483139698522718212),(665,14794640053176776130566),(666,1914088669464338473),(667,3023205),(668,14351918195407746891782),(669,1582216129875072045039775274549252),(670,14610172612439680614406),(671,28454961234),(672,28253634642),(673,25502392380),(674,28723396690),(675,2547993),(676,3219733),(677,3252501),(678,3350805),(680,3252503),(681,1148556460089524446),(682,544994935116857380),(684,3449113),(686,1603400228894769250),(687,3547417),(688,3186971),(689,3219739),(692,64079857602571534789697620),(694,131405465313438),(695,3252517),(696,58830784970822),(697,3350821),(698,12617982821817683206169),(700,70124745022643199228035208),(702,1333105624627839001),(703,3383639),(704,140754200363161),(705,3481897),(707,3547433),(708,3186987),(709,3219755),(710,10331140535164382674964),(712,3514711),(713,563009331009085466),(714,14315164335341316472836),(716,3449143),(719,3547447),(720,3416379),(721,1891545932383084570),(722,3416411),(723,1121523315305283753),(724,1589265),(730,37782141875681603420086297),(731,27985199186),(732,3219787),(734,544996035299770424),(735,1441185969377484837),(737,3187015),(738,563006582230016041),(739,3252551),(740,12064467880474358890500),(743,3449161),(744,1135020367473262716),(745,3514697),(747,12212086874558538317828),(748,14631321690),(751,1589306),(752,628944270603886772051304562750),(753,11806488197316097802265),(754,3449173),(755,1076488969238724799),(756,3449175),(758,1724930340168548422),(760,13020495912),(762,463922444504834121),(763,12876169661212082176004),(765,927837191354384408),(770,3514721),(771,1589320),(774,7181320260),(775,231460418977890),(776,210015244607582),(778,195720318345284),(780,1603409575146987618),(781,4685936919366223913033),(784,3023211),(785,3416427),(787,3481963),(789,76776124633975825894268968),(790,15705063530),(795,3023201),(796,17047240830),(799,27716763730),(800,16644587640),(801,16913023100),(802,1589302),(803,14228668500),(804,1441220604195168281),(805,1441184869328953369),(808,616563660990087992784717021243),(809,1058466322244468931),(813,1441184870067265577),(814,9298230999067840258243),(816,25301065788),(817,15973802178),(821,3137905),(822,197369720045648),(828,208915598770235),(829,1121513969254867080),(830,12819218583),(831,12618144951404268740681),(832,544989437089210424),(834,544987785875390520),(835,1121523864993988761),(836,1396185707164540963),(838,13208364209366475989071),(840,22971214066318568870453252),(842,14094708658021329199151),(844,8781695141206178521257),(846,8670956120623453659335),(848,14899962053),(850,1117023564975112358),(852,14631321725),(854,981868287690989591),(856,11275534393),(858,202317522083888),(859,572025879401316411),(860,202317522083881),(861,15385584476995955048555),(863,1477220814649892889),(865,1720444882952609847),(867,195720318378052),(869,25636626526),(871,1711506412571099261),(873,210564866211899),(875,1135035763185934460),(877,14966554779),(879,1630362445917511754),(881,1144042956669296749),(883,210015244501051),(885,128657491206250),(887,13577560326557760356376),(889,572025879535648827),(891,53170762860096022305413001884616146948),(893,207264519217237),(895,14698406047),(897,70730351788226115477717143),(899,1148544913472209071),(901,76776124633975825894809703),(903,981897980142665818),(905,17181941995),(907,421970241644703555866608625087991760601092),(909,421970241644703555866608611577192878489604),(911,113261375897658),(913,1720444884026638391),(992,11275280441),(993,16912449599),(995,4685968447312394436646),(996,14462598659850004201478),(997,1582191371073917402547305542893572),(998,2089303614319446410256819423412228),(999,986402131136774339),(1000,1720444884026351671),(1001,1117021355012210744),(1002,140203504918735),(1003,139104127639708),(1004,4058770141607283581001),(1005,3137657),(1006,2809977),(1007,3383607),(1008,572013783833624614),(1009,128658296529007),(1010,13208332681418425950249),(1011,210563859537958),(1012,14351864145614343290884),(1013,196819762864166),(1014,4685936913318104604734),(1015,11437445230550160171049),(1016,11437373172956122243097),(1017,954855486892179495),(1018,3481959),(1019,14227767377),(1020,33249408106538926386634790),(1021,14497276098),(1022,66527030706212),(1023,195726290993188),(1024,140754468577483),(1025,131404995747998),(1026,3121515),(1027,196819494387719),(1028,199018987479082),(1029,1121518367436087446),(1030,1769969080590188548),(1031,195720318345252),(1032,1603335349118509092),(1033,3383655),(1034,4685968450060233957431),(1035,3137879),(1036,108211478892380371997573199),(1037,792357792044535532703652962345),(1038,23891599365),(1039,13208364209366475857993),(1040,1148538315932745878),(1041,26297162202974379978555414),(1042,3088743),(1043,3383679),(1044,3137913),(1045,2555858464789129534723152861593606),(1046,136904768684201),(1047,210022425419870),(1048,3416405),(1049,16040394919),(1050,25703686200),(1051,131406539481295),(1052,986406529182982294),(1053,125736255201705019729969207),(1054,210015244476478),(1055,210015244443703),(1056,210021687222334),(1057,1153058408234655928),(1058,1121523864994226360),(1059,3416445),(1060,118761551667395),(1061,186922815889413),(1062,120410819084484),(1063,227057674731582),(1064,227057674731599),(1065,572023679438274616),(1066,69825901289545),(1067,210015244378174),(1068,21542936632),(1069,229254751756307),(1070,3449209),(1071,1445703313101611033),(1072,927837192025522216),(1073,3514649),(1074,2548009),(1075,3416421),(1076,13171335596735547645977),(1077,140754200232089),(1078,22012305413),(1079,18858582072),(1080,1139541563380416668),(1081,210562785607712),(1082,1153061707843354831),(1083,1153061707843297487),(1084,210015244443710),(1085,196821105041446),(1086,196819494158374),(1087,1612349146651091017),(1088,1661872247864344584),(1089,70729982623616523827839035),(1090,3449129),(1091,1720444883556876367),(1092,1261038683667202056),(1093,14295400517),(1094,1245189),(1095,130857454854183),(1096,25636626542),(1097,4686036004053235204121),(1098,1720444882482847799),(1099,3481929),(1100,9371999958208208420912),(1101,23892639749),(1102,193520355319840),(1103,963886877013499962),(1104,25502392379),(1105,1121523864993865881),(1106,130304477339796),(1107,17046167611),(1108,3448953),(1109,69827109306430),(1110,210015244476475),(1111,544982289659494420),(1112,130306423758996),(1113,9372067505057135509588),(1114,117661570228421),(1115,1544791303614152742),(1116,12618036868861838114889),(1117,66527702040644),(1118,1603340847549161545),(1119,14315015698961427202052),(1120,9408956492909703970936),(1121,14351958748145626693636),(1122,1117005968963780728),(1123,69519433296860377764380731),(1124,93699942342885263374999590),(1125,1396148323836420118),(1126,1441182670775517215),(1127,1396163717200535577),(1128,202317522370601),(1129,1477228511432826888),(1130,193520355319833),(1131,544989436820758584),(1132,66527702040612),(1133,12617996332616565317657),(1134,3088727),(1135,1333096278779019272),(1136,441404446367957062),(1137,2810167),(1138,1612349146650828835),(1139,25636626463),(1140,3449191),(1141,11438017271273236381752),(1142,3137847),(1143,13208364209366475661353),(1144,16980475981),(1145,210015244574814),(1146,140754200223897),(1147,140754468692181),(1148,196819762864198),(1149,140754468716763),(1150,3121505),(1151,572017633064050761),(1152,2892119),(1153,2924897),(1154,1153061707843092655),(1155,1414163272303042602),(1156,33249260510085932840009798),(1157,33249260510085932840009801),(1158,175926021529625),(1159,1441211807900737568),(1160,572004986935435337),(1161,210015244632123),(1162,1477237308465422404),(1163,3481969),(1164,572013783833690174),(1165,3023169),(1166,10201538617),(1167,180325611806790),(1168,9187546020030839234732),(1169,7821991504885913911355),(1170,1153061708111864030),(1171,12819218587),(1172,3449189),(1173,107603696140656321833975876),(1174,202317387923497),(1175,202326044966953),(1176,1148557009912447198),(1177,2251582700304170604750904320114692),(1178,1076489519061254295),(1179,1715940181464768537),(1180,1144027566728003710),(1181,15705358435),(1182,1071983719337189542),(1183,136903627808916),(1184,13578199813512101290031),(1185,122060489089183),(1186,12064512921968861904900),(1187,1396148323836420134),(1188,1396172513293557801),(1189,128651249926205),(1190,1657393389530570825),(1191,12102199111828741521478),(1192,24696963149),(1193,15906717853),(1194,11585127268431583174682),(1195,563010433809088560),(1196,196819964190758),(1197,108211478923908318168162326),(1198,981901272838471763),(1199,139646366179386),(1200,1148548761561784510),(1201,1144052858045128788),(1202,1720444883825385563),(1203,140202632265839),(1204,1148547113099706558),(1205,127558851878983),(1206,128657088421972),(1207,1396146674501820463),(1208,3121495),(1209,202866204213280),(1210,14631469181),(1211,1540282755714834502),(1212,4612172441276031369264),(1213,1441218405373280297),(1214,1396176911138742319),(1215,31133455808773400576704534),(1216,15121510078609214046209153087049875460),(1217,12617996332615760011289),(1218,11585609178880546365466),(1219,14430150809),(1220,127008023044150),(1221,139652608213087),(1222,119861129764959),(1223,1540282755714834454),(1224,981902380738797652),(1225,126458065084500),(1226,25703497810),(1227,4685914399168258334775),(1228,3456766605433942619774236396733917710283571206),(1229,1148549311249539162),(1230,1148549310846885972),(1231,463903750927867945),(1232,23623090193),(1233,17046683711),(1234,2686983),(1235,10219838514597906743300),(1236,140754602909903),(1237,202317387866153),(1238,11437553315291949621270),(1239,1396149973036638246),(1240,3137857),(1241,15704342609),(1242,202317522141225),(1243,15121652085187000624538223610226065412),(1244,1657453321168855094),(1245,229254751805507),(1246,1603410124566347844),(1247,1153058409375523029),(1248,1657394489109340233),(1249,6653437517734143567478510691098649),(1250,14647124667723489001476),(1251,1121514519010205719),(1252,124835942883499303327809540),(1253,1769961385753706500),(1254,1720444883825025079),(1255,8120975442),(1256,12101424440460393652249),(1257,136353804886212),(1258,6198790603742216781847),(1259,1540282755446382614),(1260,128657222557782),(1261,1603340846676647972),(1262,210473382429295761660389146628),(1263,136355146301539),(1264,1333096278779002897),(1265,1144031967324389459),(1266,1144050659156230239),(1267,1540300897388240918),(1268,1477227411921223688),(1269,1477290084553793604),(1270,1540292101295194191),(1271,138555109834872),(1272,1540282755445907475),(1273,1121515618521759768),(1274,1540282755445858323),(1275,1153058408100200601),(1276,136904768684185),(1277,1035945570563047519),(1278,6369374852115496924540640952549399),(1279,119997989021192406117449752),(1280,4259929638372363518329334689455885696635027460),(1281,2629947),(1282,195724143591492),(1283,193520355352608),(1284,14698496159),(1285,193520355377181),(1286,193520355319837),(1287,1144052858179518559),(1288,1540282755446382662),(1289,2809863),(1290,423386198426435591),(1291,12618608891985681596470),(1292,24482445145825900224364548),(1293,1540282755446251587),(1294,11274952744),(1295,202317522141261),(1296,118211795427476),(1297,195720317820963),(1298,1540282755446284355),(1299,970660447901263577446470516742),(1300,1477307135976570934),(1301,117661971931194),(1302,1663173),(1303,1441185969377509401),(1304,1441185968840581145),(1305,1053968770869780564),(1306,15237506057474258165830),(1307,7896161310239963643963),(1308,210015244607550),(1309,188022327492615),(1310,83567112052760),(1311,195720251088969),(1312,210015244214319),(1313,24696963089),(1314,233653603762249),(1315,25636626519),(1316,14295793821),(1317,1612349146650951747),(1318,1720503715952058462),(1319,15532653962653610991689),(1320,140203706269903),(1321,1441185969646010415),(1322,202318528774192),(1323,24697085969),(1324,22012264465),(1325,1153058408301404313),(1326,8486506695384983183510),(1327,193141617527008043445176549380),(1328,1540278906216013846),(1329,1396146674501804054),(1330,10403119255),(1331,1148544913002586302),(1332,1148547112294277310),(1333,1751954682080706564),(1334,2695489),(1335,25636626511),(1336,1747420847360221218),(1337,210474893512765293103008497668),(1338,1144042963648503911),(1339,12618036868861838139465),(1340,1540278907021344790),(1341,188022595969046),(1342,1720444882751512638),(1343,1540300897656692758),(1344,1720444883825385534),(1345,207266465407038),(1346,986407080079646870),(1347,188022595969094),(1348,1540287703517159497),(1349,84628017358724685541613588),(1350,13020160111),(1351,1148547113099509926),(1352,14295793853),(1353,12684869787),(1354,8121049170),(1355,1720444884026613847),(1356,15906414786),(1357,10604470421),(1358,207265324695632),(1359,238048428498969),(1360,1121518367435964571),(1361,767592345487454656394670039081),(1362,66527634686008),(1363,1396254431271911462),(1364,113261375897654),(1365,1071984270166581417),(1366,136903627808964),(1367,136904701575337),(1368,129758144225455),(1369,8121049124),(1370,23019143250),(1371,495455339216019529),(1372,1720501515855061054),(1373,25234178169),(1374,16913350765),(1375,33249260510085932840034377),(1376,3137899),(1377,11807055678910048485432),(1378,1035945569489346646),(1379,981897980142665813),(1380,1144052860529082552),(1381,1657384041399656481),(1382,1004422027741290690),(1383,1071985917487857836),(1384,129207516225731),(1385,76170960747893706317594718),(1386,1657453313115652202),(1387,12618144960200965808201),(1388,139654889898110),(1389,226505704210464),(1390,233104854581307),(1391,963853887033761815),(1392,1603421121025130564),(1393,138554169589859),(1394,1135024768069632083),(1395,128657088553066),(1396,128651384143935),(1397,138546988941375),(1398,8634080649623994278085),(1399,116556756058175),(1400,1720503714878316650),(1401,1720491614411800660),(1402,103372455772009514413047890),(1403,8523341882),(1404,175926021652497),(1405,14228668541),(1406,1148544911861473449),(1407,14295851156),(1408,9372081023008212631710),(1409,1720501510016385118),(1410,210022156984414),(1411,16980476108),(1412,1139540463869190347),(1413,116553870204987),(1414,117661972275286),(1415,12618608826014514167862),(1417,180335343747089),(1418,116554071695414),(1419,14094456499880825438302),(1420,1711507513290866814),(1421,126452360855615),(1422,16913170490),(1423,202326045212752),(1424,138554170310762),(1425,8523415615),(1426,14351972229807048187922),(1427,1720458629062909976),(1428,14698496156),(1429,138553900974165),(1430,138552828133462),(1431,138553901875302),(1432,126450682814523),(1433,8634112146777731579963),(1434,9408961000357823733972),(1435,495454789460205641),(1436,120411020501194),(1437,103371791689222866774868062),(1438,9408956498408067612847),(1439,14228103222),(1440,69826169708617),(1441,196825936879654),(1442,1135024762365206614),(1444,66527702081572),(1445,129207314768047),(1446,1153061708313092311),(1447,1711506411093991532),(1448,999919528095285406),(1449,13356478654934936109130),(1450,1117014768077160661),(1451,136353804886085),(1452,126458065297510),(1453,15238145629652159266914),(1454,122060489269406),(1456,131407344877727),(1457,16040714436),(1458,8486466160783004221496),(1459,128650981490745),(1460,128653061865505),(1461,1076488967493869762),(1462,1657417029231935546),(1463,229263879749714),(1464,8634112114890350805077),(1465,8634112170965980725346),(1466,1121522765952409815),(1467,1035949974784508119),(1468,9187514498682141204693),(1469,1121518367704539334),(1470,136904768675993),(1471,7822176160716637765691),(1472,139652204838981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2467371,get4 s2467371 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2467371 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fc3aa81a708b1 0xaa44778a2888b3 0x116424b862b07fa 0x244c33885cf11d2) (w 0x2cd409b889f08fe 0x48433a4087810e 0x2ae415482250ce2 0x1dfc328833b067e)) (q (w 0x1e343cc8b1b13f6 0x2dd409b80870ede 0x120c0b2841c810f 0x1fc04082868243) (w 0xc141fb84b2826f 0x1fa20b2c1a5035a 0x14c445f87c90242 0x3de18180f68243))) (q (q (w 0x2482181c32d1599 0x105c53a4305837a 0x10761ef839e87ef 0xd6a22cc00f0d21) (w 0x4c539462b95da 0xf6e1ed88508027 0x3fa328c081144d 0x22e401b40ff9536)) (q (w 0x2ac418780de806f 0x10b40bc81d7089e 0x21dc27b83e901ea 0x1a462488b4d03e2) (w 0x206a22cc07f08b1 0xb1447047c5841a 0x23f433c481b8692 0x11dc3c7485187f6)))) (q (q (q (w 0x12ac51a8630913f 0x1d52470c47708a6 0x2430348fd8bea 0x1d544cf87408c0f) (w 0x267e23b8b369243 0x1dd24fdc0090c8d 0x1b9c3c3495f92be 0x16dc2c8866f14ee)) (q (w 0xbaa2a2c33f0a8a 0x15a2175c27b08b6 0x1e2451b8b7f0442 0x1fdc16088e08ad3) (w 0x1c4c3c787890ef2 0xf042b4879309fe 0x125c3bc4569810e 0x1e541e086e70ce2))) (q (q (w 0x2c3224bc0870ad2 0xcfc3f645458a8a 0x15143cf87bf0f0a 0x1d122a2c3c1114e) (w 0x233423645698b8a 0x16442d78819006e 0x16742cc85830fea 0x7b44a4820d0b36)) (q (w 0xd409a846c806f 0xb841fd88cf0902 0x225c2cf86011212 0x17cc2f482c10676) (w 0xdc57a87850bde 0x17443b1833f037e 0xedc3cf871d0dd2 0x21c1f283e30782))))) (q (q (q (q (w 0x236c47188ce806f 0x275c3e687ea88db 0x206c16385eb0c2e 0x1a4c3c085710b6e) (w 0xcfc2fa88fd0e02 0x267c3bd45718e26 0x13fc2b887130f36 0xde04383c1006e)) (q (w 0x151601b8545010d 0x15c624b80370e16 0xfdc28f81a70ebd 0xd940e145eb8746) (w 0xd9622884888387 0xfbc07485eb0386 0x125c01b8545114e 0x1d12074c571010e))) (q (q (w 0x19c42cc89490e16 0x3a43d08759160a 0xdc04383c10a8a 0x17d43b34037892e) (w 0x21c1e0876b0ed2 0x9c43bf4037806e 0x13fc38987ad08a6 0x1e6419f83b70f62)) (q (w 0x265437340e98f1a 0x1dbc19f80e90f66 0xf0401b878d0f32 0x1c4c49d4037810e) (w 0x13fc38940e989fe 0xfbe1fe80368387 0x27f2074c0e91655 0x143c45f85650472)))) (q (q (q (w 0x2d424bc40314d6 0xed41dc82930eba 0x17a42d089e706d6 0x1ecc37386710cde) (w 0x1c443cc876f01d2 0xfbc36e878d0d46 0xf041c78037096a 0x17d43c14037810e)) (q (w 0xdc3c887af0f3a 0x20240c9809281d3 0x1902049c47708a6 0x24c3da83ef95a2) (w 0x1aac3b0853f0c4e 0x1dcc3d786e50e32 0x3a41e783c1067e 0x24e01b87910f3a))) (q (q (w 0x83c46785471515 0x73c0b940e9827a 0x24a0c4c18d0312 0x24e01b87af07fa) (w 0x12b20e7c1c50ec5 0x19b405d454583ce 0x247a2a3c4770676 0x9cc25845658582)) (q (w 0x118c114427389e2 0x4d41fd457183d6 0x180413983fa8bd7 0x1424139c6710c6a) (w 0x142631a84b103ce 0x17d6256891b050d 0x1afa320c3cf07f5 0xb14525466d8582)))))) (q (q (q (q (q (w 0xcec52f84b08d7f 0x9540f382848e17 0x225c4ff853c84ab 0xfe425784e28fdb) (w 0xfe613f8285046e 0x1cea257c9630f19 0x2bec2e8481b827a 0xade18882b691c3)) (q (w 0x166a0c5c1d30315 0x267c3dc48e3922e 0x23f649d87b30f0e 0x1d524b1c4530ebd) (w 0x24ec3af875d133e 0x1cd40be874a93cf 0x29941d049ff8f02 0x24ec20d8b72944f))) (q (q (w 0x23f647e87949453 0xfea4f3c9e70ead 0x36a51bcb691366 0x36e01d8a370446) (w 0x36a525c93b16e5 0x1f8c5b840db8c0a 0x12bc49d8ad9048a 0x12be29581b6848b)) (q (w 0x29ce3b386b90e7d 0xfea53ac25d1431 0x118c30282e308b2 0x2adc33a85cf08c2) (w 0xcec1fe872304e6 0x11fc3b387530552 0xac30c865294ef 0xff448c82b906f6)))) (q (q (q (w 0x1b9c12986711252 0x194c3234a8b94ee 0x114448c81190572 0x1fdc3b4847f102a) (w 0x2a2e5458aef0eae 0xb8c1da857108b1 0x173c48b860507f6 0x19cc33a82a90676)) (q (w 0x1e34581877f0ce2 0x4c20945719516 0x59c23189971252 0x1f1c40a83fd0ce2) (w 0xc4a3e3c2a90676 0x27c0c14a8b8232 0x4c454587d709ba 0x18e20c1c33b07f6))) (q (q (w 0x186448f82b90ca6 0x60c30089290b9e 0x1ecc3ca878707fa 0x22620c1c1750ae2) (w 0x16da044c9b30112 0x202440781930026 0x2242b8c62308a6 0x24a43378a77135a)) (q (w 0x201c33a86050b32 0x19c447488e51276 0x248a044c7e3149a 0x2243c7876908a6) (w 0x28a415c837b0152 0x1f8c3388a4b11d2 0x60c47e8a4d13ce 0xe0c113868714b6))))) (q (q (q (q (w 0x22c0ba83c1006e 0x28f43e34089810e 0x2c9c35e87270e56 0x21ca0c1c47f0e52) (w 0xdea31cc13d0676 0x94c48c82b9017e 0x18e4399468794ee 0x1a1e3438b030efe)) (q (w 0x1da409e88730d85 0x1a1c39687570fee 0xafc11d8a5e8d0f 0xa041428461015e) (w 0x14942078203123e 0x182449485990b9e 0xcec1fe83fb0c02 0x1e1c09e820f0552))) (q (q (w 0x1bb439087650e76 0x268c3d987950d66 0xf841e086870eee 0x2240438175006e) (w 0x1cb41078756815f 0x60e0c18732857f 0x104c228829f0625 0x29da343c3fd101e)) (q (w 0x1a1c30588270dce 0x2c0c31c877e8d0f 0x21ca0c1c1830d0e 0x1fdc23f84f1027a) (w 0x60c3c68aef0e5a 0x204448183fa8307 0x1e1c1fe813d0676 0x60c3d987950e76)))) (q (q (q (w 0x88c26381890296 0xec04581750e26 0x21c1e08089015e 0x19d406d8a4a815f) (w 0x2bc47e86cb0fc6 0x22604383c10112 0x1ddc3d985210f7d 0x36e329806e815f)) (q (w 0xdd459783fd0c32 0x24a411184d309a2 0x2c042808b050ce2 0xf0412283dd07c2) (w 0x2bc0448037010e 0x96410140898112 0x60e2198b7c815f 0x1d4a122c089006e))) (q (q (w 0x1f820d3c73f034e 0x1cca290caef0fe6 0x186658d8749121a 0xb8c1fd817708b1) (w 0x1ad415488110352 0x9bc4a883fd0676 0x14840d382530fc2 0x1814292861908fe)) (q (w 0x24a42cc85cf122e 0x19c433986750cee 0x91404383c1160a 0x40439d40878112) (w 0x268c3d987650ea2 0x22412280870eee 0x1d3c4a48762810f 0x23b436540898eea))))))) (q (q (q (q (q (q (w 0x9163df808902ef 0xae017802b06f9 0x11ce02a805308e5 0xdc04383df16e9) (w 0x1d940e7875c806f 0x73e0e28732810f 0x1d62290cb450f31 0x10cc2674619962a)) (q (w 0x1a1e4af876e8c73 0x10a20e7c1cf0e71 0x10a235ac2d3005a 0x1092197c427065e) (w 0x1ad2193c32b064e 0x15b421246b5885e 0x247c3c047c78852 0x1fce1ff8ab68fc3))) (q (q (w 0x20263ab87550ebe 0x128244cc4790f1d 0x776214842503ba 0x1f3a47ec0090055) (w 0xbc21442cf859e 0x2b04275402d805a 0x114c1ff87cf887a 0x200c213490388f2)) (q (w 0x1f3a401c7c701ea 0x1e1a3e7c3ff08f2 0x1f843c74919947e 0x1d6430c836a8fc3) (w 0x257e1ff8b369247 0x14dc49649e78c5a 0x28a62298a3f0a6f 0x1d0c3bc817d0e59)))) (q (q (q (w 0x1d3c14c87849497 0x29de24a844e8533 0x1f1a545c2b70231 0x1f1a54dc3270536) (w 0x12545554ac185a6 0x2cc03387e4892b 0x19e16081610426 0x21d23f2c0570231)) (q (w 0x2534490487587c6 0x4a659981290c6a 0x1d240f6813d0be9 0x2ccc22a81290e66) (w 0xbec569823d0d62 0x115420288c68253 0x2b4c17d81291666 0xd822fac3c10253))) (q (q (w 0x14740c2811903ee 0x23dc01d80570446 0x13ec1ef85f5118f 0x77c2b681d311ee) (w 0x21aa0e9c07308ea 0x74e0e981df870a 0x1ccc3ae86b10b69 0x4a45998477158a)) (q (w 0x23dc56988c705f6 0x77c0e8824d0782 0x13dc27c8b4d01ea 0x9a2094c07303a6) (w 0x127c27b84f907ca 0xe1452d41298252 0x4a64d4812883a7 0x1ca20efca2d089d))))) (q (q (q (q (w 0x1d4c39f876700ce 0x77c06d40678ed6 0xf9427a826903ae 0x13d4350812489eb) (w 0x16d617a82d50252 0x218438f85c51551 0xf9424c85d1030e 0x171627d84f914d2)) (q (w 0x17122fac3df16f1 0x23dc2fa81290b6a 0x17161fe87d88b6b 0x61c005860708be) (w 0x13e423a84990ba2 0xf8c1f282d509ea 0x16d4094851d00a2 0x1e7a094c5f511ee))) (q (q (w 0x1dd43b1873901d2 0x16d648083fa89eb 0x4f4160833b1306 0x231e49b86788beb) (w 0x1dbc3ae885f00f5 0x1ee39987490f32 0xc9249bc85f0c91 0x245c29289b90c92)) (q (w 0xbec33c86670cd2 0xf041ef8abd15a6 0x1cf217dc12909fe 0x23ac49686ef119e) (w 0x24842cc89170676 0x19e411e86650cce 0x1ec1fe845f00ce 0xcec42840678d62)))) (q (q (q (w 0x1ee463813d0eaa 0x36406d8a2d0749 0x1ec39385fb0b26 0x1d9c2fa872880f7) (w 0x1ec3b5876f0ea6 0x24a42ae407b85aa 0x1ee22f807a81b7 0xefc008854d0bf1)) (q (w 0xd2c3028a0701f6 0x233c23680e90b3a 0x1d8c39c879f027a 0xd4c1c7807b0eea) (w 0xf7c1e084ff05f6 0x1ee09483e507c6 0x1ea07dca2d1671 0x3d42bc407b8456))) (q (q (w 0x88c4a182f504d2 0x15b40c542d580a2 0x14441b818b895e 0x5cc0db42fb89fa) (w 0x14411182fb00e6 0x1ec033817385aa 0x5cc3a740678076 0x16bc06487c50062)) (q (w 0x2cc2ce859910c6 0x93c09e820f119e 0x1ec43b187390f3e 0x4a427f80670eea) (w 0x289c405406780f6 0x19e115807b00ce 0x2203dc24d12cd 0x181a094c3e307ca)))))) (q (q (q (q (q (w 0x5ce2fd886102fa 0x13cc257816f0131 0x5ca04cc42f09a2 0x5be1f283e30782) (w 0xe920b9ca9b0749 0x24140ed842d0536 0x19c24e8173098e 0x292436d816f00de)) (q (w 0xec1f183e50132 0x2661ad80670456 0x28720b7c49b14a1 0x24320b9c4ab11a2) (w 0x188413d42d590be 0x189c56e858c85f7 0xc9635d827b0aae 0x1e6c3b880e90e69))) (q (q (w 0x13d435883250ebe 0x13f427f8475157a 0x49404a82e509f6 0x2641158361073e) (w 0x12be4a184fc864b 0x12aa27ac29b0849 0x1ce419d88cf11c6 0x1d8c3cf87850eea)) (q (w 0x18cc35d894a8a9b 0x6340f084ad12ae 0x11d42a6836103ee 0x2d4427f8abd095e) (w 0x264192842f09a2 0x266033822b0076 0x134c26a84ff0fc9 0xc9626387c683c3)))) (q (q (q (w 0x13442a6c8f70fc9 0xe7c1f188b5064a 0x19c51681e11412 0xf9440140998132) (w 0x78643a84f709f2 0x2c2fd80e90e3d 0x49427d43259552 0xd8404a832507ca)) (q (w 0x133443a81e1093a 0x26403383850996 0x13242a641e186b6 0xf9445a87c6864b) (w 0x784192806707c6 0x2660f086a10132 0x7861f183e51581 0x5e41b08b4b024d))) (q (q (w 0x19c24883e307ca 0x76c1c343258132 0x2b441698a8f084a 0xe1e248896902de) (w 0x5e445a81d903bd 0xe1c1f183e5064a 0x26603380990922 0x1fea0efc703073d)) (q (w 0xf7c1bf82d905a2 0x1ca2033c0670132 0xb5439c4099947a 0x1d8c3cf874f0eea) (w 0xf8c1f2817885ab 0xa5c14d884c82f3 0x18ac59e83038606 0x2a7425d432580ce))))) (q (q (q (q (w 0x230423a838788a6 0x18b419d817900ce 0xf9419281290c0e 0xa5c426432587c6) (w 0xf8c0f087c71536 0x2aaa0f0c32507ca 0x7845aa4325893a 0x12742a941e180ce)) (q (w 0xa5c181835a899b 0x2cf43e342d385a6 0x5e403382d30607 0xf8c1f281e10922) (w 0x1a84092896882f3 0x20e2092c1e102f2 0x28b45a8812303de 0x4941ef839f0742))) (q (q (w 0x5e631084aa824b 0x1e743da85470f5d 0x78655e88bb0f06 0xb4e03383df13a5) (w 0xe9e54983a70db5 0xca41d3893b03c1 0x49403382d3053e 0x1ec20f0c3e507be)) (q (w 0xb4e351871101e6 0x11ec2a6c13514bd 0xe1c25983fb0486 0x1eb419d8453141a) (w 0x24ec35186dd0efe 0x181448b864f10ce 0x195444b8b130cae 0x7845aa45578976)))) (q (q (q (w 0xe04532455d80ce 0xe842ae8b7706fa 0x4940f0839f0396 0x78620c82dc8397) (w 0xcf22aecb5705b9 0x120420f87f104ae 0x29844ad84b50696 0xc6616080b30632)) (q (w 0x18bc1df848f143d 0xaf409a851b0bf2 0x181416e8a0d07f6 0x195432b8917112e) (w 0x61c0df833b0976 0x1b74388877f0f32 0x185422884468adb 0x15b425d864f10ce))) (q (q (w 0x13cc4e9829f145a 0x10dc1a984e5071e 0xf941f183c10396 0x135c03383df024a) (w 0x41457f83a489e7 0x137c27087d70206 0x1d72081c1cb09e6 0x112a082c76f05a6)) (q (w 0x13e40eb8a2d1532 0x24ac0e584990cba 0xf8c1f280670a0a 0x193c433829f024a) (w 0x19c4e981030976 0x1f3405c410387be 0xd2c086813d083e 0xdcc24083fb096a)))))))) (q (q (q (q (q (q (q (w 0x28d430188b9144a 0x172c44b88130afe 0x157405cc33b0582 0x1e740df82c10676) (w 0x1c643c188c10f5e 0xf0408186ab0dca 0x40e03383df024a 0x2082169c87f0ed5)) (q (w 0x2b441d082b30246 0x112e0818b5c883f 0x2d52169c2d30ecd 0x1d408181cb083e) (w 0x19e09280670896 0x40e21e88050a85 0x1e32092ca3f0ef5 0x2ee3c487790176))) (q (q (w 0x8a41df81eb0bed 0x288c00241cb941a 0x84412780b50402 0x1b4434b8757077f) (w 0x11ec18e8440883f 0xdcc46182cb032e 0x15fc327862306de 0x170420f85c30c9a)) (q (w 0x286c0e582ad0b76 0x114c10b86790612 0x193c4238867082e 0x15fc3ef8655122e) (w 0x12ec32b86050c9a 0x1e243b486d10d2e 0x195c30289a1071e 0x19c1e083df0976)))) (q (q (q (w 0xc7651f8766832f 0x15fc50882b90605 0xfea181c4bb0c9a 0xcec15e82290a9a) (w 0xf941f18302883f 0x4a181c1970782 0x8042df84a91446 0x844127885b0b6e)) (q (w 0xa943ac801390ce 0x26f42298ab308b6 0x1f7c327886713b2 0x12ec32c85250c9a) (w 0xc0c3b583b90daa 0x195c30289a1032e 0x65e1ef83c10976 0x93c10081590859))) (q (q (w 0x284415c8b670ebe 0x65c3c7879b0ee2 0x12ec32687df0afe 0x127403383df0782) (w 0x18cc20f836a832f 0xed41dc857f0c0a 0x28fc305861310ce 0xcfc38c86e50d56)) (q (w 0x1ed422987910f3a 0x65c1ef83c10f06 0x7ac0b5419780ce 0x23442568a230f9a) (w 0xb1422984770fd6 0x275c1dc845b1032 0x207405d833f1422 0x219c49d85571676))))) (q (q (q (q (w 0x19543fa89170c9e 0x18144d0864d0afe 0x236205dc4bb0cae 0x48419c8463029e) (w 0x48616280b7016a 0x65c1ef81bf0175 0x251205dc0670782 0xcd425682c903d6)) (q (w 0xe1c4a88453054a 0x26f44cf83b911f2 0x1a6c3c4879b158a 0x18144d080bb0f32) (w 0x195c43389170fea 0x24ec25d864f0caa 0xf7c0cb80670782 0xb2c50d88ae8177))) (q (q (w 0x14f42a485c70136 0x236c51d8a110f92 0x15fc1b780b5016e 0x53e19f84bb0c9a) (w 0x11dc2028abf0f05 0xf7c3ce87910f6a 0x2ec1e087af00ce 0x10bc19240bb832e)) (q (w 0xd2c18484a882d7 0x24a42a08411081e 0x17a43028a25141a 0x1d0c49686350c76) (w 0x1b44382833b02d6 0xffc22987790f12 0xdc1ef83c10f1e 0x28a20cbc0670176)))) (q (q (q (w 0xb2e39f82c98676 0xc0e19f845304e1 0x24b2165c2cb0ecd 0x83446683b91432) (w 0x149431a853503da 0x14fc34986cd0e82 0xcfc18184b70a82 0x14da181c45307fe)) (q (w 0x1d5439e8a3f0676 0x1f2a181c4530606 0x233405a815b057a 0x80c1008a251422) (w 0x18f42cc85e90a4a 0x1d120adc20d0c6a 0xb2c181877b0592 0xf7c0cb81bf02d6))) (q (q (w 0xb2e05d8067006e 0x8a422881391579 0x7b43af824f02b6 0xf043c0816b0e96) (w 0x1b843538037037e 0x1e6c03387710e2a 0x65c05d82cb07be 0x15fc5088b2c8177)) (q (w 0x72c156415b8c9a 0x103c1df83090b82 0x195448b864f10ce 0xdcc32b86050fbe) (w 0x15fc1b58349096a 0x1d5c1b2816b8c9a 0x1a5c26b83c1071e 0xf7c3c486d10e0a)))))) (q (q (q (q (q (w 0x2ec24c80670ed2 0x2c2c1088200832f 0x72e54781590eae 0x1f7c0e582b9032d) (w 0x2ec3b484bb0c9a 0xbe4331419780ce 0xae454781d5089e 0x15fc24c83c11422)) (q (w 0x1dea0e5c0bb0c9a 0x56454782b9123e 0x225c108824f0402 0xf7c32687df0caa) (w 0xf7c0e5876b0eb2 0x65e25d81970176 0x2bf40ac89af0e99 0xdac12782b9151e))) (q (q (w 0x15fc3ef879d0ec2 0x122450c892e8397 0x196c10688cd0472 0xb2e37286ab03da) (w 0xb2a181c91f0f05 0xb2e3b98499037e 0x1d3457e82b90605 0x16ac2e583b90596)) (q (w 0xf043b081cb0c62 0xf7c3ce833f0ee6 0x65c05d80670f22 0x1e4c33c8768832f) (w 0x72e327815b108e 0xdac11e897109b5 0x1e443b987bb067e 0xae40e584bb0f3a)))) (q (q (q (w 0x76c5588a8f08a2 0xf040cb850503e2 0x65e05d806707be 0xdac24083490e35) (w 0x2d405b8339146a 0x15fc100820302ce 0x844262864d0fbe 0x1c1434b87571616)) (q (w 0xb2e3b481cb8da2 0x6fc1e087890f1a 0xf7c03381970126 0xce420488d68607) (w 0xdbc10880b5016e 0x1dbc3b5875306d6 0xcda192ca2b0d1e 0x203c30a85bf0612))) (q (q (w 0xff420d8ac30673 0x252410083b902ce 0x1e6434d8211049e 0x193c4338a111246) (w 0x14943ef86550fea 0x18144d083250cb2 0x12ec326857f0cae 0xf041ef81bf0126)) (q (w 0xc842de434b80ce 0x114420f814f066a 0x1d741088489076a 0x195448b8499037e) (w 0x193c418884b004e 0x195c30283c10772 0x194c322414f8976 0xff4228840f053e))))) (q (q (q (q (w 0xb1c162871b0912 0x219c24c884b029e 0xc943ef864f1062 0x15fc32b86051342) (w 0x2ec04984bb0c9a 0x19c1e083df037e 0xce20a7c2b9004e 0x8040b3848908a2)) (q (w 0xee4108824f1292 0x53c3cc869b0eb2 0x1f7c32788670932 0x268419286590a4a) (w 0x19342bf86570c0a 0x6fc05d80930976 0xd2c03383c107be 0x2c3a0a7c1970606))) (q (q (w 0xc0e16382c50e36 0x1d8a165c2cb0f11 0x2c7438d8339967e 0xb1c162884b1342) (w 0x1f7c3028027165a 0x193432b815b1062 0x41416584bb0c9e 0x27c40854105837e)) (q (w 0x8bc1188201028e 0x1f7c2bf85250346 0x193432c88470b42 0x84426180170c9e) (w 0x1da43ab823d1616 0x41200bc7890f26 0xf7c0cb8093029e 0x113a082c0670782)))) (q (q (q (w 0x76c0eb8a8f0d3a 0xdc24c83e307be 0x10bc24a414f80ce 0x196c11f85ac82b7) (w 0x8f424c87571616 0x1d0c3b484ff0f26 0x2ec0a781f102b6 0x65e0338105006e)) (q (w 0x1f1c54586530cc5 0xdc24c83e507c6 0x131c06a41a380ce 0x4c4213822501ab) (w 0x80c14281590152 0x17cc2cf85250402 0xb540d182b91422 0x1d3c127820d03da))) (q (q (w 0xf043cf87750ec6 0x7c427f849907be 0x19c01b815b029e 0x2ee0cb80bb020a) (w 0x2ee05d83b7032d 0x2a3c3168a3f0c0d 0x219c094852b005e 0x27ec10884bf0c9e)) (q (w 0xf941f18aa900ce 0x2562082c0bb1182 0xff41da81210906 0xcf425d86550fea) (w 0x2d416382c5016e 0x275c508801f0772 0x2c1e0864d0afe 0x12ec2d4807907be))))))) (q (q (q (q (q (q (w 0xf941f1806713f6 0xf8c1f28aa90252 0x4141f183e5030e 0x181a00fc0bb1182) (w 0x9a427c847512be 0xdc547862d13f6 0xf8c295802f00ce 0x13fc05d812907ca)) (q (w 0x2ec09488e1003e 0x7e03383e307ca 0x1dc203cc29b073d 0x1e421640bb863a) (w 0x3f411c8530820b 0x59423188d88243 0x245c1da880d0a62 0x12fc32c85250caa))) (q (q (w 0x14c411c827e8253 0x8b20a7caf914be 0x59611c827f033a 0x6457c81290f91) (w 0x15fc292884b1476 0x193c32686591062 0xf3c19f8211097e 0x640a741298796)) (q (w 0x76c082806e832f 0x68e24e801f0e0e 0x1e341b181bf0595 0x75e0d180670f22) (w 0x1c6c01a88d30ef1 0x1f7c3ab8949119e 0x12ec32a864d112e 0x14f4296878d0d2e)))) (q (q (q (w 0x1c140df86d1079e 0x68c3b481d70796 0x8b6033879103af 0x1fd43ef86bf0e35) (w 0x84426286550c9a 0xb1600f84fc847f 0x193a165c4570e15 0xb5619f84bb16de)) (q (w 0x1f221a5c93b0df5 0x1dfa0cbc84b032e 0x4a41b58197057a 0x93c10180b7016a) (w 0x1dbc3ae83b50422 0x1f7c32788310e22 0x15fc51d86590a4a 0xd9619f84bb0c9a))) (q (q (w 0x1f7c1b583030649 0x28ec32788311096 0xcfc25d864d0afe 0xd8c0d1822d0126) (w 0x2d92181c1bf00ce 0xc961b187530422 0x93c38d80030251 0x15943aa40038796)) (q (w 0x225c18183250006 0x20c442587df0caa 0x19342bf8a3b0c9e 0x24c1b2833f0976) (w 0x19c1b181a3045a 0x93c5614129837e 0x1be437e84b30422 0x4a404180811486))))) (q (q (q (q (w 0x19642928655122e 0xd8c0d180930976 0x2b8c5ad412980ce 0x193c32688470d9e) (w 0x4a400f84cc837f 0x3461e780d0845b 0x1a120ebc06703ad 0xff45ad43038422)) (q (w 0xd8c25d864d165e 0x8b40338129076e 0x6fc25d41d783ae 0x8b60898164837f) (w 0x19c09481d713dd 0x8c411d88be8253 0xe8451180d91392 0x14942df82ab0402))) (q (q (w 0x2a9443385a10fbe 0x193432c84531566 0x84425f89d90c9e 0x1a6c383824d0eb2) (w 0x19c3c486d50e12 0xbaa0ebc76b0f36 0x2b145a98387062e 0x16dc1a1850f0bb6)) (q (w 0xe3c3ac88e510b6 0x101456286d50d36 0x1fd4327862310ce 0x19c3c484bb0caa) (w 0x7c0eb87990f36 0x10e449641d78252 0x3fc1108743136a 0x225c11a82e10062)))) (q (q (q (w 0x193c32a85a1122e 0x1de43fb8211098a 0x3643b4878f0eae 0x2a9415280128063) (w 0x8c411d87010422 0xffc2298ab308b6 0x28fc2d088670eaa 0x195444b80d9134a)) (q (w 0x1964292864d0fbe 0x12ec3278867063a 0x12ec32a88970fc2 0xde415c838d0062) (w 0x4140ef83a11042 0x1c1c24e824d03b6 0x1cc03b801f00ce 0xae404b401383ae))) (q (q (w 0x1fd43ef88f90406 0x84426286550c9a 0x1e343b48b0b0eae 0xb9413d403180ce) (w 0xd542db4097873e 0x193c3ae8211154a 0x3fc23b809681ff 0x188c00f80311276)) (q (w 0x12ec0eb80130c9e 0x208403c82b28063 0x19343ef82030152 0x2d9c3af84bb049e) (w 0x4c03b80310ee2 0x1ba009c1d7003e 0x4e00f801315a2 0x20842e982b9123d)))))) (q (q (q (q (q (w 0x41451f81df0c26 0x1c1c24e81db0f06 0x1ed4033879100ee 0x1ebc4cf87828063) (w 0x19c3c883ff0062 0x7c094879d0f6a 0x7c00983ef0026 0x4c0d180368027)) (q (w 0x279c303401380ce 0x2022018c9fb0012 0xaf44de407992c6 0x21b4154891f0e16) (w 0x126c01840979486 0x11ec1c3403188ea 0x8c13186d481ff 0x93c3af4105804e))) (q (q (w 0xda40b541298ee2 0x18fc3ef820306ce 0x12f41ff84530c9a 0x1e3c58587570422) (w 0x1c1436887890ed2 0x34316416b8d2e 0x2410884bf067e 0x12bc006caa90016)) (q (w 0x68e009801f02de 0x54c07b81450881 0x14f428d856f0bba 0x234419a81a503ce) (w 0xe1c5218105095a 0x188c2298ab3154a 0x12fc32a89170c9e 0x4241c781a308ea)))) (q (q (q (w 0x4c00f816f001a 0x219c45e8754828b 0x258c1ff84bb0c9e 0x65a0a2c1450422) (w 0x93c19f897d13da 0x65c04b8780832f 0x15fc29283b50032 0x20c448b88970fbe)) (q (w 0x1954326865910ce 0x2d9c12784bf0c9e 0x1c543cd87710ebe 0x3408481450dc2) (w 0x135c009838f02d6 0x36033801f02de 0x282204bc3cb1421 0x12bc23a843d05ca))) (q (q (w 0xffc22985410c4a 0x1e443ce87b5067e 0x5bc009800d118a 0xc7a006c067003e) (w 0x42629c87e9016a 0x9c0118a790da9 0x5ae0b48958828b 0x12b4255830714bd)) (q (w 0x72a0b7ca431096 0x11dc11f80630796 0x1b443c687690eae 0x68e16a86970e0a) (w 0x219c3fa88e50ae1 0x101410a864f0caa 0x2b143cc824f0976 0x1b543c4876b0eb2))))) (q (q (q (q (w 0x68e00680670346 0x19c3c7834b097d 0x25e16380968397 0x68c3cd8b670395) (w 0x340338093001a 0x24e00d86f6801b 0x68e0068067037d 0x27ba0dfc2a90f09)) (q (w 0x36033800d0346 0x143c08480b514c5 0x1e12084c047117e 0x39c0b241a392be) (w 0x2d428981090ace 0xb0c52f40e78406 0x1004152829507f2 0xcfc1da819701ce))) (q (q (w 0x84441880190b42 0x1c443b7875d1662 0xc92073c8311096 0xc5084109849e) (w 0x80411f81690832 0x20c442587df0212 0x19342bf80970c9e 0x1b2001c2110976)) (q (w 0x1bfc134416595a2 0x8fa0cbc2c50026 0x1e344ce841b058e 0x1c1436887690eae) (w 0x1fd424884750d2e 0x72e03384bb0caa 0x25c35f81090e2d 0x19543fa86fd0ede)))) (q (q (q (w 0x12ec326857f0fbe 0xbbc23185d68213 0x58c073884b02de 0xc1da836500c6) (w 0x93c4a38af90032 0x1f7c32a89170422 0x15fc06886590a4a 0x212c084833f0c9a)) (q (w 0xe25d864f1062 0xc3ae887f0ea9 0x1fd423a8437071e 0x72c08284bb0caa) (w 0x340cb849100ce 0x4c0b2800a8007 0x1f54001801f001a 0x12442a94003801a))) (q (q (w 0x18e001800d003e 0x1d5c585823d0605 0x5e3c980170ed2 0x1f242b1822d13b9) (w 0x2be400c820302d2 0x25c068824f128e 0x14944258339028a 0x20c42d087df0afe)) (q (w 0x12fc327864d0cb2 0x84419c4019867e 0x2cbc00b8b1d0032 0x120c0b54017965a) (w 0xe3c03180168033 0x19c001800d086e 0x4c0b288c48007 0x1f54006801f0006))))))))) (q (q (q (q (q (q (q (q (w 0x48c1d04003801a 0x127c47e82d11072 0x4c0018961003e 0x77c0f78820801b) (w 0x258400f849f001a 0x23f44a180130006 0x3600f80030026 0x23f420e82f900d9)) (q (w 0x3400f80030026 0x1dfc35c8748801b 0x20dc17a8960802f 0xe00f8003001a) (w 0x1e3c3fb817904f5 0xc27f88fa801b 0xc427e4063803e 0x19c01b8013003e))) (q (q (w 0xc600982690006 0x25e018801f095d 0x1e42c981a30f6d 0x364172800d157a) (w 0x7c58e83a11412 0x18c55e803100ce 0x1e4a006c09708ea 0x10bc28e40319106)) (q (w 0x25a449383a080c7 0x4c00f8037001a 0x12f2001c0670006 0x223c100400d8cc2) (w 0x7e004862c8027 0x1e12033c20f0e6d 0x1e4c55e8ae304e2 0x43c086820280f3)))) (q (q (q (w 0x39e23c827a812f 0x2ab2082c3470ae9 0x2812084c37f01f6 0xe40fd830b05b6) (w 0x3e42968223029e 0x14f43e48751046e 0xdc412a890d0502 0x218c2c885af0192)) (q (w 0x2541e583cf10ce 0x11b42cb859d0b32 0x268c3bb88cf01d2 0x2cc39086ed0d66) (w 0x1d9439d820f027a 0x3e61d487aa8073 0x1ea2086c5210f41 0x48e4ba810f8752))) (q (q (w 0x5161a0833f0f2d 0x58e1f6800307e1 0x59625d882510f9 0xd5a087c10f0f25) (w 0xbf20b5c79513c6 0x19ac489416f864e 0x65e21784d082f3 0x43a0d1c3a90f25)) (q (w 0x11b43b2410f92ea 0x172c2bf8a888397 0x17a42cc831883af 0x11842ca41df91d2) (w 0x4ac16b82d8842b 0x202a03ac0bf00ea 0x88c269422d94ba 0xdfc116423f86fe))))) (q (q (q (q (w 0x2ab4217807580ea 0x4ac05f422d930e 0x9c61bd837704c7 0x166436589c7015d) (w 0x2be2d588270b5e 0x8b61bf822d1059 0x257214ac8a70401 0x9643ad42a5828a)) (q (w 0xace35687968557 0xb0e4d188a715ed 0x51615281450f11 0x2842152c9e30006) (w 0xb161e68879102e 0x1db2163c3a90eb5 0x172216ac7690752 0x27444e180ab0516))) (q (q (w 0x173c064868905c2 0xcc09e85590b32 0x19c42cc850c8517 0x20fc47688ce85af) (w 0xb5e16b883e85b7 0xb5c3df42eb8ed6 0xbf61d6879685df 0xbbc3b143038f3e)) (q (w 0x75c33642ef8e72 0x1d94001875a83af 0x1c82183c3cd0786 0x10a218bc70d0006) (w 0x139c35c43199066 0x173c2928635121a 0xcec0be89d10baa 0xcec4348a3e863b)))) (q (q (q (w 0xbbc3cf431f8552 0xb643fa8b4285df 0x91404483c10b36 0x1ec43a7876302c2) (w 0x88c564408985de 0xcec1e8828a848b 0x24342d787850532 0x1efc12c86e90d5e)) (q (w 0x1d3c1b18739041e 0x1d8c1228089082e 0x6fc18e408985de 0x1e4c3df874f0f0a) (w 0xdc55780890e72 0x2a044c089021e 0xa433d402b8056 0x24e40018ac68053))) (q (q (w 0xa2e00487fa848b 0x13bc3238037158d 0x2401643258012 0xf04361402d864a) (w 0x23f42ef88271272 0x274400f85cb151e 0x10bc43082a9063e 0xcec554802d064a)) (q (w 0xa2c1c186070bf6 0xbc29584ef0c8e 0x245c35c401f8012 0xb654684e90ce6) (w 0x17640018939079a 0x2400f800b0752 0xb6004802c805f 0xa600f80090051)))))) (q (q (q (q (q (w 0x7c00583cd0059 0x191c01485fa805b 0x5f2014c009005e 0x24e4001870f0786) (w 0x7c0058029005a 0xa435a85f08053 0x2c7a014c009003e 0x13fc49884df08ea)) (q (w 0x17bc48b86a90c86 0x2c001870f1512 0x61c19d801f02c6 0x24e2016c0090052) (w 0xa40c3802d10aa 0x2e303801f0016 0x2e00584bb1189 0xaa00fc7d709c5))) (q (q (w 0x2c5a014c3c1079a 0xa4326882709ca 0x914005c00b0012 0xa418686468053) (w 0xeb42e840098012 0x24e4001870f0012 0x114c3c040098016 0xa607c87948017)) (q (w 0xae39988d50efd 0x1e22016c84f0bf9 0xcc427d402f8752 0x113a0c3c2f509f2) (w 0x17b453e41f983f2 0x205c53f424587ae 0x233c399428b94fa 0xe7a186c76f0eba)))) (q (q (q (w 0x1d9217bc2f707ba 0x111421243258422 0x1c40378008864f 0xd1c122406d80da) (w 0x2454d842080df 0x10945b181dc80e3 0xc3c06f8326848b 0x1dc2498ace81bf)) (q (w 0x12440fc8a8e864f 0x1cec23c873483f3 0x47608e81068697 0x13aa1b2c4071375) (w 0x22130c48d04c2 0x7143bf436987d2 0xe43d0436b8f0a 0x1a640044387854a))) (q (q (w 0xf741f083750316 0xe840f78aa08317 0x88c416803b0316 0x1eac1a98387085e) (w 0x100c0b6418b8752 0x1404268438787fa 0x32c0468010871b 0x10bc45140118192)) (q (w 0x5e60bc86b8877f 0xfea0cdca2d0335 0x58a1e5c13d0726 0x13ec27c8b610662) (w 0x2b0c35c433189fe 0x22b44d88a3087af 0xc6421243df84a6 0x1e045918a388633))))) (q (q (q (q (w 0x1d7c25187a487c7 0x13e409684f687cb 0x1ddc0e5873a87d3 0x1d1445c87488397) (w 0xd1c3d543ed8e82 0xd1c3ad43ef8f42 0xd043bc43f18eb2 0xd043c643f98efa)) (q (w 0x22dc45c44078f46 0x61c0b144098582 0x7c44928419825a 0xb9e17482e683e3) (w 0x1cea174c1ef0631 0x13fc34841cf839e 0xfec48088da8837 0x65e1138196883b))) (q (q (w 0xd84122829b024d 0x9ca122c06d0006 0x26cc3f183cd149e 0x1ee43cd87ad0f02) (w 0x28241d3839e8537 0x2a44194c329145a 0xe8c3e7829a874f 0x2ab400182450586)) (q (w 0x6e40c6845105ca 0xc3c23881bb0996 0xe9c2718361024e 0xe1401d88f7098e) (w 0x1eca0c6c32906b6 0x2a6a0dcc7870a8e 0xcac2508b6b00e6 0x91616884248377)))) (q (q (q (w 0x5be0dd84f502dd 0x6f427084c9014d 0xc3c0b7847112a6 0x29e0c680370006) (w 0x29c58382f100d9 0x22e045839e814f 0x2c1a053c0a71651 0x29c02ac05512a6)) (q (w 0x1d5c44c8814814f 0x1d420b7c7950fee 0x1ee439d8787063e 0x147c3a041bb8f2a) (w 0xaa418e429b8f02 0xc761e0817c85e3 0x2bc2141ca030505 0x2e0430643299472))) (q (q (w 0x125a195c7b9054a 0xed41ab836f13ea 0x17942f485a10772 0x19c433789970576) (w 0x1e6c1e682c50552 0x1d7c3c7878115e2 0x1b8438a86a70ee2 0xffc4ca83288577)) (q (w 0xe3c16182bb0586 0xaee0c680030656 0x5ba092c33f0249 0x4943cd42c592da) (w 0x19c449482c5067e 0xcac15d8a2b0652 0x4960c680030586 0x143c11b80dd1309))))))) (q (q (q (q (q (q (w 0x118c230814d09c6 0xd14207841308a2 0x1c5437084b50686 0x35a06ec7710d4e) (w 0x3741ab80950236 0x20c42d0822500aa 0x20ec242848710ce 0x1e0410681790552)) (q (w 0x1dc43af874b0f1e 0xc16183830f72 0xdc09283bf007a 0xa6a06bc0a7031a) (w 0x3761618919147e 0x46e3a889ab0f0d 0x209c31984531472 0x536161860b10ce))) (q (q (w 0x3744b6816f0ed1 0xdc1df80d7029a 0xc0c680a7024a 0x1dec5a0879a814f) (w 0x10bc280851c81af 0xc092c03701bb 0x2f4542414d814e 0x89c2d340bd8706)) (q (w 0x1d6214dc385031b 0xc06e42bb860e 0x6e43dc42c5814e 0x29c001838c8373) (w 0x23fc1b543078446 0x6e655e81b90fc6 0x29c0dc8aad0219 0x15c18381190006)))) (q (q (q (w 0x536162814d014e 0x56c00441b98866 0xdc05e814d05ee 0x4b60968802817b) (w 0x29a17bc4ff099d 0x28400f43078e26 0x2861c280a706ba 0x111a194c24902ad)) (q (w 0xcae516865d1532 0x18e21abc38509a9 0x6d40fc436b89fe 0x7e61aa840e836b) (w 0x1daa0ecc1d914ed 0x1d643cf87990ad2 0xe3609e873886ab 0xe9e49b83ad0ed9))) (q (q (w 0x10863d483c30f3d 0xc2213c66b0a0d 0xc63c68769113e 0x111a21cc0031335) (w 0x6e421844418922 0x6d624881b48373 0x1b3a222c3ff133d 0x83c0ef444b89ae)) (q (w 0x48e1a9812283bf 0x102222bc4d7169d 0x13fc27c448987fa 0x4ae09589348927) (w 0x24c29c82151259 0x24e0f688cd0036 0x1294466801b0a75 0x5b200dc46308c2))))) (q (q (q (q (w 0x96c27544978af6 0x1194500425b890e 0x24342318a7488cb 0x57c5b684b1075e) (w 0x19dc47489170a4a 0x1b2427486710ce6 0x11fc39f81ed0d1e 0x118c0a889da82bf)) (q (w 0xc4c179808a8933 0xb4414e408b960e 0xc9c50481630627 0xbe4568846b056e) (w 0x18543b7806d089a 0x1db43b382a906a6 0x22a15bc0bb0eea 0xadc228844d003a))) (q (q (w 0x1db405d877506a6 0x22e0e38538803b 0xcec28384b30636 0x22e191808a8177) (w 0xda15bc3c71609 0xb4c3b7431b8456 0x126e1d48768864f 0x23a423f8327045a)) (q (w 0xc6c3b682b70ce2 0x1dd215bc76f0eee 0xc6c3b68327875a 0x13fc4fb849a893f) (w 0x1db4113849f056e 0xdc16a42278636 0x11fc15b81a685ab 0xb4a15bc76f0eee)))) (q (q (q (w 0xadc394815f045a 0x13a433888e905aa 0x1ddc1e3876f08fe 0x8b4175872882bf) (w 0x1dbc3a981a70636 0x11fc0af876d05aa 0xc9a0afc7770ede 0x75c39441a789fe)) (q (w 0x133c4df83850ed6 0x1dbc3b38433034e 0x57c001876d05aa 0x106427c42b78e7e) (w 0x1fd4169847509ee 0xd1c16083710bde 0xc3b6876b15be 0x1d9c3a982270ede))) (q (q (w 0xb5411f815f056e 0xc3b681a7056e 0x14e410a415f82be 0x107c2438135034f) (w 0xf6c508827307f6 0x89e2bf833b079a 0x1c2c2598487034d 0x17aa0d3c33b14be)) (q (w 0x2f4394423f87a6 0xccc242813d14e6 0x89c3b5823f034e 0x219c49486050c66) (w 0xcec00e860b0c26 0x1db400187770ece 0xea41da83b9076e 0x1a3c37e86c906a6)))))) (q (q (q (q (q (w 0x4f41ed8ada803b 0xa6c11687290ed6 0x89e1e8833b02be 0x18c441387230ea5) (w 0x89c24283d114e6 0x741158768844f 0xb6414f89ea84e7 0xf041e6876b155a)) (q (w 0x9cc394813d07f6 0x18d431d85cf0c0a 0xade00e87690676 0x192c48784d9018d) (w 0x8640f6813d0a4a 0x182411f81a685a7 0x1b2439f892d05a6 0xb4e19d868f0dfa))) (q (q (w 0x8b43b582d70ea5 0x1da4113872905a6 0x1d9c13982b7003a 0x5f44358728844f) (w 0xf0c267842f0e7e 0x137c27083050ed6 0xeb43ba84ff0ece 0x743b480030eda)) (q (w 0x10743a9415f82be 0xe14394833b027a 0xd1c1e1876702be 0x137c27083050ed6) (w 0x1db41d6877509fe 0x57e00e87690006 0x29c3eb844d00d9 0xef41d787750eda)))) (q (q (q (w 0x23c43ba40ef81de 0x1ddc07782270776 0x4243b5427382be 0x1374050872905ae) (w 0xeec3ba88f704e6 0xeac3b6801d0ed2 0x57c3bb80ef044e 0x1a440f8401d8ea6)) (q (w 0x221c245868c8143 0xf841ee800881df 0x7c607a842a82bf 0xda2113c22506ad) (w 0xeb43ad427387ce 0x127421642b78006 0x3d617a826901ea 0x1efc3b280850ea1))) (q (q (w 0x9a619d841c810b 0xb4e1ea83d90a79 0xbe41688a8b0539 0x5ba14ec06d05d2) (w 0xdc14e8ae708aa 0x25d20b7c975003a 0x5ba092c4d7024a 0x4961bf8125076e)) (q (w 0x5be1b088b10561 0x29c042c0850039 0x1eda158c003029a 0x1e8a16ac7b108ee) (w 0x11dc3c042eb875a 0x11dc37543058efe 0xb52199c2eb064f 0x6e416a832705d6))))) (q (q (q (q (w 0xbae1fb87b28373 0x211c12089a70021 0xcc31a86330ab2 0xcec4968219027a) (w 0x1c3434f877d0e62 0xef41dd83b70456 0x253a008c975075a 0x5441d783ab022e)) (q (w 0xa6439c857d121a 0x8ac44285cf0a4a 0x24b43c986350c7a 0x1ea43c283a90676) (w 0x2af400886af0e3a 0x1d3c1d687468023 0x10bc008c47d0022 0x1bac3db41178372))) (q (q (w 0x27fa08bc1170483 0x1e6c1ad83cd070a 0x15c08c8ae7155a 0x1ee40dc87b7085e) (w 0xac423c81170006 0x18d408d4057822e 0xcc15c82e10b9e 0x1d44115873b04e2)) (q (w 0x114c1bf87870676 0xf0c0be8750822f 0x46c02586348233 0x8ac39d81190f42) (w 0x1eac19d83a90f2a 0x10bc3a88057014e 0x1ee417584530f0e 0x4661d487a48097)))) (q (q (q (w 0x1e2a0dcc477113e 0x1e943be87470592 0x58c27f81868563 0x61e27f83e91262) (w 0xb2602b84750096 0x3d2193c3a90e85 0xb2427f83e903de 0x15c23a804b0926)) (q (w 0xac23b8a3681eb 0x24ec40886130c0a 0x227c3c642c9860a 0x88c0c2814b0592) (w 0xf0401d8433045a 0x9cc0e881db01ea 0x11d402584931262 0x4043af40f580ae))) (q (q (w 0x40623b874b0e6a 0x15c27f88f501e9 0x23d408040f58096 0x58c17a84928203) (w 0x13fc1f4893101ea 0x12e025847500ae 0x12c05384790231 0xf1c4ff40f580ae)) (q (w 0x3d444c41198f4a 0x11e43d240f58096 0x29c1158118830b 0x1f8c21780f500ae) (w 0x12e02584790096 0x29c0c283a91131 0x3d6025822700af 0x1e6c486822d0e95)))))))) (q (q (q (q (q (q (w 0x2ba433b82d70a4a 0x3d41a583e50ebe 0x11e427280a700ae 0xb5c092879a80af) (w 0x12c28084cf0ebe 0x11e402b87b709ca 0x2c8207ac4e50696 0x15e1a9847900ae)) (q (w 0x22641c2804b13f1 0xcca02bc0f500ae 0x3d602b82eb0006 0x24342d986050055) (w 0x134439982230e92 0x124c12689310782 0x12c16a84ff08ea 0x160402b82eb01ea))) (q (q (w 0x3d416a804b09fe 0x6e208cc05705d6 0x13fc2678003070a 0xbac07a804b05aa) (w 0x1d7a0c2c11900ae 0x24c41e089b3083a 0x1cd423a80f505aa 0x2da400187a5068e)) (q (w 0xbac08c8477030a 0x46423b879b00ae 0x741118100830b 0x13441268119030a) (w 0x3d416a84ff0926 0x15c025847505d6 0x24c41e08a3681eb 0x40602b87b908ea)))) (q (q (q (w 0x181408083ad0f6d 0x1ee400187a50b66 0x124c120410180ae 0x7b40808a31049a) (w 0xc23a82230e96 0x89439a80570f72 0x21dc1ba81f08203 0x13fc498849307d2)) (q (w 0x45c0dd411985ee 0x12c23a82230232 0x89408080f500ae 0x14044df8ad8822f) (w 0x46608b804b00ae 0xc08b80110201 0x6ea008c2230232 0x211402b87950316))) (q (q (w 0xe0c02580f50022 0x45e122806c8203 0x44025810109a9 0xc27f810e8203) (w 0x4442284d10202 0xcb449840118096 0x40602b8ad88097 0x1e5408080a701f1)) (q (w 0x262c20e410180ae 0x53408cc7a107de 0xa6c39d813d0eca 0x1e1c008833b01ea) (w 0x8a207ac10100ae 0x156c3df89170dc6 0x2cc08c80c9014e 0x1e8419d813d0066))))) (q (q (q (q (w 0x8340f6801100ae 0x464115873a8233 0x3d43a881010eca 0x222a07ac0570f0e) (w 0x174c06589d1012a 0xcc09e833b10c6 0xc08740cb8432 0x1df446a87308203)) (q (w 0x1dec46a872e8233 0x62e1d38730830b 0xc0c1a387a90456 0xc02b82a507e2) (w 0x11d400880f5030e 0xeb40c5875a80af 0x9a20c5c0f50006 0x1d8c2108739071a))) (q (q (w 0x11d40c3818b0f0a 0x15c07a80030022 0x15c115810e80af 0x3d40018011030e) (w 0x61c001830308ea 0x4623a801101ea 0x15e498812d0925 0xedc00180a70f7d)) (q (w 0x8ac0e540f581f2 0x16ca07cc7a11316 0x24343c3812d8196 0x3e45be82c30e76) (w 0x32c31d40f98ea2 0x62e3c386b9030f 0x10743b241b98e76 0x262c39d833b027a)))) (q (q (q (w 0x8b414d87870f42 0x2df40dc40f981f2 0x3e41f7822d0ea2 0x6e207cc0a70022) (w 0x10bc3a880110456 0x2b43e540f981f2 0x3e43ca40ad8162 0xfbc4c5890a81f3)) (q (w 0xe8c11687870f42 0x4405387b9080a 0x3e63ca80f90f66 0x3d40dcc22b0f29) (w 0x5340c587508377 0x1e5400883ad0f56 0x1cec07a80f90f7e 0x157c44440f58376))) (q (q (w 0xb7c49f85d5012a 0xae43c3873b053e 0x84c3c38033155a 0x3e63a8873b0eca) (w 0x3e416c826306f5 0x72449940f986fe 0x44446f890d0d72 0x161c29286350932)) (q (w 0x17542e788670abe 0x2e040be89d10b9a 0x1c8435986ed0676 0x8643ca87870066) (w 0xce07c87510e76 0x3d4014829d006d 0xce01981b906a6 0x1ae40ae82bd0035)))))) (q (q (q (q (w 0x18cc14a891f0236 0x1bb42cb85ad0b9a 0x1d4410687210d66 0xf5c08d401b8f0e) (w 0x166c2cc89170b5e 0x152c04d808d1196 0x20c424c816b008e 0xed41dc801b10ce)) (q (w 0x2b645c0801d0586 0x1d4439086b3041a 0x1d9406187870f42 0x6e11587950066) (w 0x1e1c3a881870235 0xe7c2288b08811b 0x1d440be83c1011a 0xa9401c408d8f0e))) (q (q (w 0x3d40be898b011a 0x1e1c01987a10ea2 0x6e042801b0e76 0x1e844c583ef0395) (w 0xe619a80fe8067 0x22fa042c4030c7d 0x22741d783c90176 0x1c8435986ed027a)) (q (w 0x2363c3822903d6 0x1cec4c383ef1529 0x2b8422982a7011a 0x23dc38987ab0f72) (w 0x195448b864f10ce 0x140c25d86570c0a 0x2b82046c7bd0f0e 0x219c0468b810e26)))) (q (w 0x140c3de84bb0c9e 0x54c2b9862e811b 0x10541908403091e 0x85c16e840f0c2a) (w 0x195444b864f10ce 0x4dc45f0976 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2089179),(2,15089733908562725355524),(3,16980213949),(4,13825851550),(5,15704367176),(6,68727597400120),(8,16712024175),(9,93700532715274958090469431),(10,23891640325),(11,1657451117984727142),(12,196819494035503),(13,139654688211070),(14,2039866),(15,139103993036956),(20,139652608196734),(21,1585393522872991838),(22,194072325898302),(23,117661971996758),(24,9298212981920484360276),(25,1144034166482075774),(26,145138219417609),(27,136904634491092),(28,8121049167),(29,1245321),(30,1376393),(35,14610163604140780027908),(36,14130777950603501297690),(37,9408979025202767323335),(38,14295793817),(39,210015244214303),(40,128108541493467),(42,16980459677),(43,77078356174461071590744270),(44,13691617436),(49,140754200354985),(50,14942214005766452543494),(51,1116976278525124663),(52,127558851878951),(53,210015244574799),(54,194),(55,572007186294161470),(56,8671014676763719876766),(58,9187514494833447706776),(60,1135035763185909842),(61,140202631618623),(66,27716632611),(67,139654890045494),(68,9372081033454244003964),(69,117572131562575955409108998),(70,139654957301886),(73,4103772690920524066240070273324142393523486724),(75,1396146674501689375),(76,10201063448),(77,20937876534427921607402139043821355048),(78,10256777031044749778962),(80,140754603040999),(83,139104932937947),(86,14456936645532034035208933836733857796),(87,97025484471013725023174711),(92,6673167803662459181015948599541764),(93,963228575724355001775642771462),(94,9187464955237479293081),(95,10604445847),(96,11437553315291949621286),(99,307032101584110996091390001156),(101,1932161343029583897),(104,1540278906819895327),(106,636376444421967965014077939862),(107,1053959969072398421),(109,1896134204673851490),(110,1144052860529205417),(111,8744815164409612288203),(115,199020128329802),(116,391845606865444884),(119,14094924830806597451855),(121,4612230986421583872004),(122,139654688751742),(123,1486237360290619461),(125,120411020501189),(128,17114824916),(129,37782990633100968016298044),(130,1540281106178695193),(132,136903896260821),(133,3568263526443546791099684667418792828747341842),(134,1144052859253997654),(135,16913219796),(137,1270064574820999191),(139,130857454854359),(140,1585386925803159642),(142,6936691930377542099092),(143,66524614721561),(144,14499483149046451929092),(145,16913219669),(146,1144051209114148989),(147,14698496149),(148,15704342591),(149,1076489519061786775),(150,1445772583273570329),(153,479138343718855139320924615017064696954884),(155,175925887434769),(156,140204713124076),(159,9408807860376494784662),(160,10805821592),(162,119861130461267),(166,136904902926505),(167,534977051501762795910669878080344730681348),(169,1315075283132653602),(170,846777896626626708),(171,846777896559509652),(173,1121525515335098537),(175,122610245099694),(177,122609909481630),(178,66527366266918),(182,10847144907794660253730),(183,130306423668884),(184,11678318759),(185,202321414701164),(187,20871897182),(188,572017630715011113),(190,51681945788441),(192,1117023564975358137),(193,1121522765482229913),(194,1585384726779904086),(196,8560325179281939660936),(198,1121523315305160857),(203,1153058409308037273),(205,129758144274604),(207,1342130966160039973),(209,138552693194843),(211,61147063865267412328170725057044201476),(212,202317522141229),(215,1441211808303480877),(216,130870204740245898366631972),(217,12685000875),(218,1148547113099542726),(219,8560118008201522495624),(223,138546787295301),(224,112162871017627),(225,140204713124075),(226,8523849831),(231,1144052859253489688),(233,1153058408100077721),(235,3800439154583913439257),(236,1058472919582687407),(238,9371999959316109574342),(239,1042376646128207530002818924548),(240,99136012849498702830141479),(242,1657394487229800489),(247,15503909063),(252,1603340847549161555),(255,8053252101),(259,11437526295343385591830),(260,11437553315291882373142),(266,1747456580682645508),(269,66527701835817),(271,210021083242606),(276,202317387866160),(277,16711852185),(278,136903627808937),(287,193522569969695),(289,23891558477),(290,1071984270166909123),(293,15772410063),(298,1441182670775509024),(301,25636626479),(304,1720444883556589615),(307,14094708658021329199135),(309,2080959),(310,1121514519010992287),(311,170439738720328),(312,118761685827736),(313,140202699579566),(317,199018987479114),(321,1418667971509092384),(325,572007186294095894),(326,180325074935878),(328,229253677883459),(332,1134999475275661406),(333,1121523315103834265),(334,8671010166568365228200),(336,11437553313642614874137),(337,569483248557709473859642834972),(341,119855290990655),(342,11953868503918762827842),(344,1053962173800579162),(345,981902376712224791),(346,1153061707239121071),(347,17113784374),(349,14362075190),(351,116558433779769),(353,2080831),(354,1121524965579645097),(355,14630428726),(357,61146719136105276991235381212508897284),(358,12027736550504854511682),(359,1040451924338966723),(361,119687161433097691044380678),(363,69824827285529),(365,572004985391734809),(371,17780270328602092265278209970992627716),(372,127558852731048),(375,1144052858179747964),(376,572003886819516441),(378,1695935),(381,202867278176330),(382,119861129748566),(385,138553096585302),(387,140754468937947),(390,1396242338523430999),(393,1040449724980166851),(395,8456454161),(396,127558852591784),(397,136904634491033),(398,122600445779993),(399,481931894272106521),(402,139646433435705),(403,116559507578920),(404,9334881258197744853140),(405,1135037963753398469),(407,127558852665510),(408,77078356174458872433131710),(411,188180185631299740482142339076),(412,16913170486),(414,2089281327771555914135819929124868),(424,123313754401981196552126482),(426,1135033564297232470),(431,118211795779737),(434,229255087349827),(437,9408979025202230526120),(451,1324112719359836199),(454,138548666662945),(467,981853444082425881),(479,1121523315238051993),(485,1585317101982801945),(495,4685882854727131406361),(497,210022425419848),(500,140754603065503),(501,139652943790294),(502,103371644043187386374045736),(503,1144034166481862739),(504,119861129404470),(508,119860995186760),(515,1035947775290556499),(516,31133455840301347552960550),(517,229255355785283),(525,9408979025202566193367),(526,28412966863751764668317721),(527,4103816252048744044422775254609060318289117188),(528,1135026967227105375),(531,210563859578953),(540,140203772371034),(541,90069069184355891866329122),(544,1148547663124029642),(546,58830784995401),(549,208922914488445),(555,208921437380716),(556,342297763620593673),(557,195720251088973),(562,38094646352575030115476774174121510233378448785412),(566,3468379744108913549337),(567,563009331948642352),(569,16913375389),(580,3800452665383399792678),(586,1058473471284469929),(587,14905428604010761609250),(588,1603328201487392809),(593,210015244476471),(595,4685968424769855873062),(609,25233924151),(643,202317522370633),(644,8518926503552276410854663365115908),(645,14499438098204019703812),(647,14647012050793696116740),(648,28253823017),(650,14942159955973048942596),(651,27985420347),(652,1585314902892421152),(654,140754200363177),(655,69826169520169),(657,11807055747626371055648),(658,3547457),(659,25233924121),(662,3252489),(663,544989436686442532),(664,14499483139698522718212),(665,14794640053176776130566),(668,14351918195407746891782),(669,1582216129875072045039775274549252),(670,14610172612439680614406),(671,28454961234),(672,28253634642),(674,202317522370607),(675,486447590541025353),(680,3252503),(682,544994935116857380),(687,3547417),(688,3186971),(689,3219739),(702,1333105624627839001),(703,3383639),(705,3481897),(707,3547433),(708,3186987),(709,3219755),(713,563009331009085466),(716,3449143),(719,3547447),(720,3416379),(721,1891545932383084570),(722,3416411),(730,188572553052192),(731,27985199186),(732,3219787),(735,1441185969377484837),(738,495455339551580233),(739,3252551),(743,3449161),(745,3514697),(752,628944270603886772051304562750),(753,11806488197316097802265),(755,1076488969238724799),(756,3449175),(770,3514721),(775,231460418977890),(776,210015244607582),(778,195720318345284),(780,117661971931190),(781,4685936919366223913033),(784,3023211),(785,3416427),(795,3023201),(800,1585314902959194143),(804,1441220604195168281),(808,118488824206697214043758598),(813,1441184870067265577),(821,3137905),(828,208915598770235),(830,12819218583),(831,12618144951404268740681),(832,544989437089210424),(834,544987785875390520),(835,139654890045498),(840,1153061708111864023),(842,14094708658021329199151),(850,1117023564975112358),(856,11275534393),(859,572025879401316411),(860,202317522083881),(865,1720444882952609847),(867,195720318378052),(869,25636626526),(873,210564866211899),(875,1135035763185934460),(877,14966554779),(879,1630362445917511754),(883,210015244501051),(889,572025879535648827),(901,61146719064304150249773517953772339204),(905,17181941995),(992,11275280441),(993,16912449599),(996,14462598659850004201478),(998,2089303614319446410256819423412228),(1000,1720444884026351671),(1001,1117021355012210744),(1004,4058770141607283581001),(1005,3137657),(1006,2809977),(1007,3383607),(1011,210563859537958),(1012,14351864145614343290884),(1014,578493317627761946534930953163900851453958),(1015,11437445230550160171049),(1017,495455339819999305),(1018,3481959),(1019,14227767377),(1020,33249408106538926386634790),(1022,66527030706212),(1023,195726290993188),(1024,140754468577483),(1027,196819494387719),(1031,195720318345252),(1032,1603335349118509092),(1034,4685968450060233957431),(1037,139648178307105),(1039,13208364209366475857993),(1041,26297162202974379978555414),(1043,3383679),(1044,3137913),(1045,2555858464789129534723152861593606),(1047,210022425419870),(1050,25703686200),(1052,986406529182982294),(1054,210015244476478),(1056,210021687222334),(1057,1153058408234655928),(1058,1121523864994226360),(1059,3416445),(1060,118761551667395),(1065,572023679438274616),(1066,69825901289545),(1067,210015244378174),(1068,21542936632),(1070,3449209),(1073,3514649),(1074,2548009),(1075,3416421),(1079,18858582072),(1080,1139541563380416668),(1081,210562785607712),(1084,210015244443710),(1085,196821105041446),(1086,196819494158374),(1087,1612349146651091017),(1088,1661872247864344584),(1090,3449129),(1094,1245189),(1096,25636626542),(1097,4686036004053235204121),(1098,1720444882482847799),(1099,3481929),(1100,1053958869560975444),(1101,23892639749),(1102,193520355319840),(1104,25502392379),(1105,1121523864993865881),(1106,130304477339796),(1108,3448953),(1109,69827109306430),(1113,9372067505057135509588),(1116,12618036868861838114889),(1118,1603340847549161545),(1119,14315015698961427202052),(1121,14351958748145626693636),(1124,93699942342885263374999590),(1125,1396148323836420118),(1126,1441182670775517215),(1127,1396163717200535577),(1130,193520355319833),(1134,3088727),(1135,1333096278779019272),(1138,1612349146650828835),(1139,25636626463),(1140,3449191),(1141,11438017271273236381752),(1143,13208364209366475661353),(1145,210015244574814),(1146,140754200223897),(1152,2892119),(1153,69826169618494),(1155,1414163272303042602),(1156,33249260510085932840009798),(1157,33249260510085932840009801),(1158,175926021529625),(1160,572004986935435337),(1161,210015244632123),(1162,1477237308465422404),(1163,3481969),(1165,3023169),(1166,10201538617),(1167,180325611806790),(1170,1153061708111864030),(1172,3449189),(1174,202317387923497),(1176,1148557009912447198),(1179,562997786136993817),(1181,15705358435),(1182,1071983719337189542),(1183,136903627808916),(1184,13578199813512101290031),(1187,1396148323836420134),(1189,128651249926205),(1192,24696963149),(1193,15906717853),(1194,11585127268431583174682),(1199,60480320872521),(1201,15704367158),(1202,1720444883825385563),(1204,1148547113099706558),(1205,127558851878983),(1206,128657088421972),(1207,1396146674501820463),(1209,202866204213280),(1210,14631469181),(1211,1540282755714834502),(1212,4612172441276031369264),(1213,1441218405373280297),(1215,31133455808773400576704534),(1216,15121510078609214046209153087049875460),(1219,14430150809),(1220,127008023044150),(1221,139652608213087),(1222,119861129764959),(1223,1540282755714834454),(1224,981902380738797652),(1225,126458065084500),(1227,4685914399168258334775),(1228,3456766605433942619774236396733917710283571206),(1230,1148549310846885972),(1232,23623090193),(1234,2686983),(1238,11437553315291949621270),(1240,3137857),(1243,15121652085187000624538223610226065412),(1246,1603410124566347844),(1248,1657394489109340233),(1250,14647124667723489001476),(1251,1121514519010205719),(1252,124835942883499303327809540),(1253,1769961385753706500),(1254,1720444883825025079),(1255,8120975442),(1257,136353804886212),(1258,6198790603742216781847),(1261,1603340846676647972),(1263,136355146301539),(1264,1333096278779002897),(1266,1144050659156230239),(1268,1477227411921223688),(1273,1121515618521759768),(1278,6369374852115496924540640952549399),(1279,1053934681982845022),(1284,14698496159),(1285,193520355377181),(1286,193520355319837),(1287,1144052858179518559),(1288,1540282755446382662),(1289,2809863),(1290,423386198426435591),(1291,12618608891985681596470),(1292,24482445145825900224364548),(1296,118211795427476),(1297,195720317820963),(1302,1663173),(1303,1441185969377509401),(1304,1441185968840581145),(1305,1053968770869780564),(1307,1585395721896280158),(1308,210015244607550),(1309,188022327492615),(1311,195720251088969),(1312,210015244214319),(1313,24696963089),(1314,233653603762249),(1315,25636626519),(1317,954855490180595796),(1318,1720503715952058462),(1321,1441185969646010415),(1322,202318528774192),(1323,24697085969),(1324,22012264465),(1327,193141617527008043445176549380),(1330,10403119255),(1331,1148544913002586302),(1333,1751954682080706564),(1334,2695489),(1335,25636626511),(1336,1747420847360221218),(1341,188022595969046),(1344,1720444883825385534),(1345,207266465407038),(1347,188022595969094),(1348,1540287703517159497),(1349,128107803214021),(1351,1148547113099509926),(1352,14295793853),(1354,8121049170),(1355,1720444884026613847),(1356,15906414786),(1359,238048428498969),(1361,767592345487454656394670039081),(1362,66527634686008),(1363,1396254431271911462),(1366,136903627808964),(1367,136904701575337),(1370,23019143250),(1371,495455339216019529),(1372,1720501515855061054),(1373,25234178169),(1374,16913350765),(1377,11807055678910048485432),(1381,1657384041399656481),(1384,129207516225731),(1386,1657453313115652202),(1387,12618144960200965808201),(1388,139654889898110),(1393,138554169589859),(1394,1135024768069632083),(1396,128651384143935),(1397,138546988941375),(1401,1720491614411800660),(1404,175926021652497),(1406,1148544911861473449),(1410,210022156984414),(1417,180335343747089),(1420,1711507513290866814),(1421,126452360855615),(1422,16913170490),(1426,14351972229807048187922),(1432,126450682814523),(1444,66527702081572),(1452,126458065297510),(1459,128650981490745),(1460,128653061865505),(1469,1121518367704539334),(1470,136904768675993),(1472,139652204838981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2467371 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25408a80c50e75 0x274c1b080bb06be 0x3f413c88bf113a 0x1acc37684db04ea) (w 0x195c30288630e42 0x26c5c082a7053e 0x86c11481e703d6 0x195448b845f0a0e)) (q (w 0x193c42387bf0676 0x1e1c3de808d0976 0x28240b1839e811b 0x2ee14782908137) (w 0x1c82062c3cd0e11 0x282403840f9838a 0x3fe03680fd85f2 0xdc21780f5092a))) (q (q (w 0x1dda014c0290036 0x22cc3df8765126e 0xa41c2873b06a6 0xd8443387fe8223) (w 0x233c0a580950b2e 0x1cec3b2818901d2 0xff43bb801b0446 0xec1a988b30f66)) (q (w 0x3d438984c7070a 0x227204ac0290222 0x1eac4c58a891202 0x56c07f803281d3) (w 0xa41c2837f01ea 0xce00d8095085e 0x25600d822d0051 0x17bc24184810fd9)))) (q (q (q (w 0x2a244848135027a 0x1eac1f7898b01d2 0xb0419d86ed0e42 0x3ec1ad40e98f42) (w 0x5d41fe878701d2 0x1ecc01480330036 0x6c0198aaf012a 0xddc095837a8037)) (q (w 0x10d2014c2d1085a 0x9f2019c4b902ea 0x1494040807f049e 0x1c1204ac2370baa) (w 0x296414f82a906c2 0x1be40fa86fd012a 0x11d440a40958e02 0xae42168a8f0036))) (q (q (w 0x20c52c82e1081a 0x3a637e870100fa 0x268400d80290189 0x1c7427084ff098e) (w 0x173c301863514ae 0x25403680e9112e 0xcc38c89e10df2 0x10b423a8a42812b)) (q (w 0x174c31a82e10572 0x20c04a8585110a 0x6a04ac70100fa 0xa1452189a109ce) (w 0x20403f871309fe 0x31452a871c818b 0x221430285b10c6a 0x5640bd85850b06))))) (q (q (q (q (w 0x20403e8083012a 0x1be2019c0330e32 0xce0198095841a 0x1a6521806902f5) (w 0x1494142824f0df1 0x138c22884b30c7a 0x1bf4040807f0106 0x221448b8068818b)) (q (w 0x20403e85af0b62 0x8dc06240338066 0xce04a8033026e 0x18cc42388a10df9) (w 0x204041845f0966 0x4da019c0330e3a 0x14442d74069846e 0x20403f824f050a))) (q (q (w 0x1f637c86fd012a 0x290c062c91b0509 0x44040807f049e 0x1bf437c807d0e32) (w 0xc5a019c0950066 0x3e42728095875a 0xfc02180330546 0x16c02e804100be)) (q (w 0xff447786f881d3 0x11fc521863511d2 0xfc02180330546 0x16c02e804100be) (w 0x29400f801081eb 0x16cc49f84b100d2 0x86438480cb0c76 0x20c11586f103ae)))) (q (q (q (w 0xa8c074871d0102 0x17c01f80430066 0x1c0402d805d0082 0xfc07a8316807f) (w 0xdc1d4870c807f 0xcc01f80418e0a 0xcc03e87188067 0xfe10886f88067)) (q (w 0xc5a021c86f0191 0x2be202dc3c3079a 0x268202ec03f10b2 0x12c423a84fd0782) (w 0x195c39089170c0a 0x12f412682590caa 0xfc040808300ba 0x13fc28e403f8df2))) (q (q (w 0x10bc39080950e3a 0xcc37a803f0e32 0x1c2416b86f880bb 0x1c6414d822d0de2) (w 0x17401986f5007e 0x16c439887880bf 0xa12034c07f0106 0xaa41078a5914da)) (q (w 0xefc38086f90de2 0x1bf412980690e12 0x20403f805f0e0a 0xcc37a803f0e32) (w 0x10438c405d80ba 0x1bd4116805d007e 0xce01f87190066 0x268430085cf1625)))))) (q (q (q (q (q (w 0x174019870900b6 0x3c010853a8067 0x124408b400f8066 0x10940258056807f) (w 0x1ce41d687308083 0x10bc24880410006 0x1d6c49b801c8097 0xfc00183ad0f2e)) (q (w 0x7202bc04b085e 0x10843b1834708da 0x12c02b879f0f52 0x1244020803f0006) (w 0x104080403f885e 0xfc21784910536 0x113c06f8448807f 0x12e2ee82ec8083))) (q (q (w 0x15e26088dd1475 0x8c01383fd12fd 0x16e36c8347004a 0xf34011802706e5) (w 0x23ca02ec0030dda 0xf3402e85e90ce2 0x59202ec0030dda 0x17e3728025004e)) (q (w 0x1ba202dc05d00b5 0xc27f86d9075a 0x19cc48986c880bb 0x9423f887b0fea) (w 0x1b9202ec05d0dda 0x17402f40698976 0x8c09e804280bb 0x84c46f40438042)))) (q (q (q (w 0x1af42c380250042 0x16c36a805f11ea 0x187c36086c500ba 0x27a4368407d900e) (w 0x1f411186cd1086 0x17c02e8021004e 0x18742e9805b0daa 0x1b1202dc3fd100e)) (q (w 0x17542af80c9041e 0x8c35e813d134a 0x2194102405d8042 0x1b14360820d11be) (w 0x84011805d077e 0x16e02d86dd004a 0xd1c1e18a1306d9 0x8c01380030db2))) (q (q (w 0x285202ec05b0daa 0x1bb40118027079a 0x16e02d86d500ba 0x86010802713d1) (w 0x1b32013c05b00d1 0x1b4432a88970042 0x10c35e4021804e 0x16c02b86e4804f)) (q (w 0x19642614043868e 0x8c12c82070b3e 0x16c37286c5004a 0x10c4c386d48047) (w 0x1bb400186d90042 0x1b9436282110046 0x1b14108802700b6 0x44a010c05b0dca))))) (q (q (q (q (w 0x8e117823501e2 0x255411a81a10875 0x244047858f0b6e 0x99c191899900ca) (w 0x1b0c12f89ad0d2a 0xcc01085a10fa2 0x9e474887e804b 0x73a021c2d70e55)) (q (w 0xcf202bc10d05ae 0xcc3e6405b8066 0x17e01988be80bb 0x11a034c0330a61) (w 0xcc03240478066 0xcc29940658042 0x8429c407d8042 0xcc29e407f8066))) (q (q (w 0xcc3e440818042 0x843f440838042 0x326010850e812b 0x37e0108033136d) (w 0x12074c0210a15 0x8428a40058042 0x84019899881e3 0x3e60108a1881eb)) (q (w 0x4ca07dc0331395 0x1942086c0210066 0x844e241118042 0x31e01980c68227) (w 0x29aa079c03301e5 0xcc4c041158042 0x844e4411b8042 0x840198a5e8257)))) (q (q (q (w 0xcc01085088267 0x84019870a826f 0x59601088c28297 0x2e601080330171) (w 0x5ae01080330595 0x5ee0198021083d 0xcda0a7c021029d 0xcc0ef41878066)) (q (w 0xcc010882a8317 0x6ee01982148373 0x1192090c0330241 0x24a0e2c0330042) (w 0x22a049c0330042 0x69a045c0330042 0xb9a0d3c0210066 0x2b20e4c0330042))) (q (q (w 0xb4a056c0210066 0x17a010c0210066 0x6b40c3403380fe 0x6b61548811081e) (w 0x1dea0e5c7df0fdd 0xc343cc40438086 0x4d4592805e839f 0xebc02341d18276)) (q (w 0x1e9a0ebc39d0226 0x1e744f283c30006 0x4423c87b483b7 0x7c609a813283bf) (w 0x18d4300889d0452 0xf1c1cf87a6840f 0x48404142138782 0x2415a84fa8243))))))) (q (q (q (q (q (q (w 0x5f43aa416382c6 0x856393873d0576 0x1de03b8171065d 0xf2a0aac22102a9) (w 0x109c4b242178676 0x58c2f383e88433 0x141a0b1c33109fe 0x89e01582218c6e)) (q (w 0x1dec2838637042d 0x26b2120c79713e6 0x722131c6c3138e 0x22e20e4c1950326) (w 0x19ac52042698b6a 0x1f9c27541e583ca 0x9f642a877c84eb 0x13fc00e82db0035))) (q (q (w 0x21143cb83a70f52 0xa3e3ad8223085e 0xa4627f827d0035 0x146411486410265) (w 0xcec22f86010c6a 0xeec1de813d0316 0x1d6c34f82910f52 0x62e3be828f0f46)) (q (w 0x1e5c03ac0751559 0x62e061828f0316 0x137c3d4428f80c6 0x8a2148c45108be) (w 0x18d4407810d034a 0x187447488670c0a 0x2b41b9410d8c2e 0x24a42f483491446)))) (q (q (q (w 0x46409e860104d2 0x13dc1e0810d10fa 0x120c24087130f52 0xa442e284750022) (w 0xcec160827d0036 0x1e8c11188430f2e 0x30c0c5877d051e 0x36c30040ad8d3e)) (q (w 0x20206dc45f07fa 0xb8409a80350a5a 0xcec16083fb0172 0x4361958aac8173) (w 0x14a411480351101 0x2e41e7807f0266 0x36c08687970582 0x11d400884830902))) (q (q (w 0x1e8c1c281750d3e 0xeec3be833b0536 0x13fc3d4845f077a 0xd6056873103a6) (w 0x1e5c31a860f1559 0x117c01a87d90a0e 0x1df40e984ff0f52 0x1cc414d87a307fa)) (q (w 0x8b43cb4035815a 0x1df401a801b10aa 0x2b4398829b0f46 0x1e92056c10f006b) (w 0xd43c584450e26 0x50c0d640b9815a 0x24a4474881110f6 0x11fc55b8463026e))))) (q (q (q (q (w 0xed405c84ff0036 0x1a7c3be833b0772 0xff401a878b02ea 0x284205cc0ad0f46) (w 0x209c2bf84f112d6 0x8fc48881a681b7 0xaac06d85fd0c62 0x1a7c3cb81451316)) (q (w 0xed41dc80b9085e 0x6c01a878b0676 0x247c4b584f081b7 0x18042fe85cf104e) (w 0xd43c5833b07f6 0x36c4518731027a 0x6c15580b9085e 0x4cc06281a6821b))) (q (q (w 0x83c08683d107a6 0xee434f875b0556 0x6c01a878b076a 0x36c4518731027a) (w 0x1fca062c0b9085e 0xfc14887a50022 0xd43c580c509fe 0xd63be80ad0172)) (q (w 0xd43a3851f0f49 0x239c4d888cc815b 0x1fc0dd892c8173 0x1b0c12d885707e6) (w 0x16c42d58917104e 0x8340f680b904be 0x11ac04f815680ff 0x8dc11284e3003e)))) (q (q (q (w 0x1fc486865b0e62 0xee400e825f015a 0x1d1c34f875b0246 0x1cc203fc01b006a) (w 0x1df2056c90d0456 0x8ac398890d025a 0x1fc3c580350e8e 0x25e203fc01b0556)) (q (w 0x72062c45f03da 0x36e31988471142 0x117c06d82290ef9 0x36e01a874703da) (w 0x1fc06d81390f51 0x4342348006821b 0x13fc27080db0f52 0x36e03f80db0f52))) (q (q (w 0x14943ad824f0159 0x114c0f684ad0c7a 0xd43a38011003a 0x36c15880db0f4a) (w 0xc1d68035806a 0x1dec0f6846e815b 0x74028842f0e8a 0x6c1e6898b0782)) (q (w 0xd2028c0ad08be 0xf341e1801b0006 0xd5206dc79b015b 0x2b402884d70a3a) (w 0x1cbc0cb8744821b 0x13441058893018a 0xc00d8253047a 0x2b400e845f00a2)))))) (q (q (q (q (q (w 0x24944c54051821a 0xf0406d810d00a2 0x164c1cd810280a3 0x125a062c23d07fe) (w 0x31415d40db81e2 0x10dc008801d08be 0x316001803500a2 0x4400e845f0de5)) (q (w 0x31400d8051086e 0x135c001850080a3 0xf0c17e805180a2 0x402028c051006a) (w 0x2ab421040c58456 0xfc24882990656 0x1ec408080c50006 0x181410b827a81e3))) (q (q (w 0x40e319863b0c46 0x1edc0088abd0956 0xcec001803501e2 0x3c63c280c50e72) (w 0x43621082690f3d 0x43c078841700e9 0x43208cc003018a 0xe3408c879f068e)) (q (w 0x31419d8003006a 0x5c2062c0f10f0a 0x8ac03a40f183aa 0x8ac06282ee821b) (w 0x22606280888233 0x46608c837f0456 0x48e243815d094d 0x46401b81a300fd)))) (q (q (q (w 0xe3c087407f818a 0x2834007412d8232 0x12641da82e301a2 0x24a42e785e90c0a) (w 0x22540f286710cea 0x1e7c3df833b141e 0xa743cf800f9222 0x1e4c0df878500f2)) (q (w 0x7406281750f7e 0xa7436b40798232 0x1ea403c8ae5026f 0x46406287bf025a) (w 0x1e60ba807f0ec6 0x1fc03c818d0e9d 0x31406e40798112 0x464087407f80fe))) (q (q (w 0x22409b80368113 0x1e406287bf0712 0x72044c11900fe 0xe0c3cf8ae5001e) (w 0x1e403f874f0112 0x1e1406287bf0ec6 0x3e08c8793037e 0xa7203cc3a90e59)) (q (w 0x16fc5a4407f817a 0x25c1404089835e 0x149432687df04ae 0x76400440978cb2) (w 0x2b441b0824b052e 0x8ac3ab400985f2 0x18ec49640bd876e 0x1cf2062c33b0196))))) (q (q (q (q (w 0x2f439380c500c6 0xeb401a80030a02 0x117c1db875709ae 0xadc04340bd8eaa) (w 0xb1a043c4d7017a 0x3763ab80bd806e 0x245c302823f034d 0x19cc33a83b50772)) (q (w 0x1d6430c8a471222 0x1d943ab833b0d16 0x1d8c27f80a700fe 0xb1c3ab83b70eaa) (w 0x1fe3ab80bd0eae 0x1d8c1d483070069 0x8ac03f8757076e 0x1d641f8826880ff))) (q (q (w 0x1fc03a41198576 0x209c58240dd81ba 0xfec00185fd0eca 0x1d743aa833b0232) (w 0x1c9c06e82bb027a 0x26245bd40dd80fe 0xb1c053815b02be 0x8b43ab83b70ec6)) (q (w 0x291c3b2411981ba 0xfec2fe882709fe 0xcec0438763027a 0xaec03f87270eb2) (w 0x1d5406e80630232 0x1d7c20d876481bb 0x85408cc31f05e2 0x1cf403f87270eaa)))) (q (q (q (w 0x21e043876301ba 0xdfc1e080bf06f1 0x1c9c3aa821502fa 0x1d5c06e873d00fe) (w 0x49c0044087810e 0x37403f82148013 0x24344b482c2824f 0x5f42d989630782)) (q (w 0x1c9c13680cb018a 0x1cf4093808700fe 0x1d8a043c75501ba 0x21c3ab83b70232) (w 0x1fc39381270eaa 0x2f4043c0dd0e7a 0x1d409340bd8eae 0x1fe05e808700fe))) (q (q (w 0x124435280f10081 0xe0439340418006 0x1d7454487590196 0x1d6c3aa84350082) (w 0x19342bf86570006 0x1d840ba87c1097a 0x1ec142404180fe 0xf24099814b00f7)) (q (w 0xeac1d783c1078a 0x1a2c10e813d11aa 0x195448b80030eb6 0x196429286570c0a) (w 0x1d5403f87610976 0x22a43b040878e4e 0x6cc22440bd80fe 0x28340bd845109c6)))))))) (q (q (q (q (q (q (q (w 0x285c15c849115fa 0xfc43ac868b150e 0xeac31a82b70ec6 0xc3ad80bd0c02) (w 0xaec3ee80bd8eaa 0x10439e80870702 0x1d82020c07f0ec2 0xc1f8807f152a)) (q (w 0x21e020875f0702 0xf240b5813300f5 0xebc1d583c1078a 0x245c3028525113a) (w 0x131432a86570cb2 0x21c393821d027a 0x1d6c03f87610d16 0x1d54020875f0006))) (q (q (w 0x1ee51182008083 0xd43d380f30ed9 0x3bc0e240878d3e 0x8443ad40c587fa) (w 0x37601a87a70197 0x16a077c84900d9 0x16e4d682a10156 0x54c10d83090559)) (q (w 0x24404a856b0b76 0x93c46585bf00f6 0x155420780bb0eda 0x1f7c43383530d3e) (w 0x16dc32c85250c9a 0xd43d384bd0c9e 0x20c19a8a0a8157 0x2dc1b380e90376)))) (q (q (q (w 0x3ce048834902ca 0x95208cc00506a1 0x4640dd80f30276 0x50c0368289012a) (w 0x149432b860506a6 0x232c04889470cb2 0x3ce25e864d0fbe 0x6ec11a81470129)) (q (w 0x1184231813b03a2 0x3cc20980bb0a46 0x93c4a388cb0122 0x19343ef85a110ce) (w 0x193c2db86590a4a 0x2ac3b68451097a 0x1d6c01a87a70d3e 0x24601a87a70196))) (q (q (w 0x2a3c15982970099 0x8041018159127a 0x1db4326824f0fbe 0x1d6c10884c300da) (w 0xffc21c87a30f4a 0x1e9c3d5809107fa 0x21c3ad404d806a 0x61a026c04d0f52)) (q (w 0x276c10d84030356 0x6640114087917a 0x1d6c12788cb1282 0x168434f812b07fe) (w 0x1f7c32a89170c9e 0xd43d384bf0c9a 0x7e2048c5890ac2 0x17c04880850806))))) (q (q (q (q (w 0x219c326869f018e 0xed41dc84bf0c9e 0x138c228804d0f16 0xd43d387a9046e) (w 0x1144043877c8123 0x219c1dc83b509c6 0x1e2c34f84bf0c9e 0x1ea411b80350f4e)) (q (w 0x1e9c065804d12ea 0x273c3d34087806a 0x14bc3be40ab806a 0x32404e82050286) (w 0x25c23180470aa2 0xd43d3869f0eb6 0xd1432687df0186 0x2ac1dc8343067e))) (q (q (w 0xd43d384bb01ba 0x11e026878b010e 0x11243b6818f120d 0xffc21c87a50eb6) (w 0x12ec32785a1008e 0x114404380350f4e 0x742023c7ab08c2 0x23c0ce810b08b6)) (q (w 0x8c4117807b0276 0x93c465828104fe 0x219c34f875b0422 0x19343ef864f0b42) (w 0x11c25d86590a4a 0x1343c580350f4e 0x242023c76d010e 0x1db412782810472)))) (q (q (q (w 0x4f410e84d70eb6 0x1cc429386590a4a 0x11e01a87a7008e 0x11e023804d021d) (w 0x94c41a86850dcd 0xa3420082cc809b 0xc2430a877d0486 0x20402f85c70616)) (q (w 0x244c14281c70116 0x219c44b88270a4a 0x193c32a864d0cb2 0xf4c1e883f5097e) (w 0x8e4129869f079a 0xd43d3804d0476 0x1e9c023825310a6 0x407a4047806a))) (q (q (w 0x8ba000c857004a 0x44413c8069033a 0x32c023402584a6 0xd63b680350f4e) (w 0x1512023c159151d 0x28bc04e404d88fa 0x15dc0b6806112de 0x80446580e90a9e)) (q (w 0x1f7c2928347069e 0x193432c840b0b6e 0xa0c119405f8c9e 0x186128819503c6) (w 0x7a40d886290885 0x1a422e819302a2 0x1ef2030c0610106 0x743b940698036)))))) (q (q (q (q (q (w 0x4d412e8280810f 0x23e2a085a28117 0x1dea048c3ad0069 0xdba04bc7450d72) (w 0x14fa04ec347156a 0x1cac1ff8453148a 0x882055c0110e6a 0x1e6c3bd818508a6)) (q (w 0x31e1d6800e8187 0x37600180cb806a 0x58a074c0030121 0x24fa079c33105ea) (w 0x3cc18140f583e6 0x8b41b5410b8006 0x42e085837f01ba 0xc04881c3001d))) (q (q (w 0x2754475410b8216 0x7403f8aa3135a 0xdc25180348223 0x4662d580af104e) (w 0x46451881830e65 0x83400e8b3103da 0x1cca08cc74900fe 0x49e0f68a3116fa)) (q (w 0x11d4399831d1261 0x228400b8b7d001e 0x16b42d88847122e 0x4640348433024e) (w 0x1d2400e84b91662 0xa403640178efe 0x1ac4465402986fe 0x17cc2cf801d00fe)))) (q (q (q (w 0x31a08cc03514f6 0x4454b806909fe 0x17a4338811900c6 0x46601a84b914f6) (w 0xd1c03f80b30155 0x2ae1158119006a 0xeac33f80d1034d 0x4141d786830086)) (q (w 0x19c433985e9122e 0x1c4c27f801b112a 0x8ac1b1801d0196 0x1fc0558035068e) (w 0x3c369821e8157 0x740538abd0022 0x22059c0030036 0x2cc03682f91412))) (q (q (w 0x26a004c0ab06c6 0x29c17c8a8b059e 0xd8c03b809a8157 0x1dc0ad80fc80ef) (w 0xd8c03682f90156 0x115a03bc009014e 0x211c03b800f08be 0x7405686e70cde)) (q (w 0x1de00480030036 0x34c04f81f5003d 0x89401e8319098e 0x334075812e807b) (w 0xea43fb409b813e 0x9240fd40ab87f6 0x33c097817f01d6 0x56c21480710136))))) (q (q (q (q (w 0x1b401e8aaf085e 0x10bc06a403d844a 0x9ac1f5803c8137 0x2ac098806f0572) (w 0x7437386750c0a 0xb0c14580a9015a 0x13fc00d800906c6 0x20201ec077006a)) (q (w 0x524064811b0322 0x9dc1d58955045e 0x30401e81dd062a 0x4c404d842902b2) (w 0x16642d086050156 0x2a40ff80b5016e 0x19bc33a82930572 0x265c037828b0ce2))) (q (q (w 0x6c03f82c30dce 0x2b400e84b909fe 0x89403b8145006a 0x1c4c01ec00906c6) (w 0xffc2db863280df 0x1d0c3bc878f0d72 0xd403780110752 0x65c0048077028a)) (q (w 0x292a01ec363007a 0xe24557806f8752 0xf403b8035015a 0xd201ec3630012) (w 0xf4087409b8752 0x133a004c00900ee 0x3740078501024a 0x98c14e8010807b)))) (q (q (q (w 0x197c2cc88271226 0x1de03f801d0cca 0x1dc084829d0895 0x140447a86b10122) (w 0x10bc00780dd0036 0x145c2ff403d807a 0x1e24028822b030a 0x7400783b7007a)) (q (w 0x1b0c03f403d8012 0x740c285fd104e 0xb14568806c80ef 0x8ac03b83c1131a) (w 0x18c27f801b0012 0x3fc01a4077807a 0x10bc06b815b005e 0xf403184ff0036))) (q (q (w 0xbe00480770f12 0x4f412a81210bc5 0x67c2be4077841e 0x158c2c580230ef6) (w 0x26b451c88570106 0x22142cc85a1104e 0xf7c2d785ad0b56 0x48c0f680b9121a)) (q (w 0x7403f820d04a6 0x24a424c80fa8123 0x196c11c80928167 0x20c05985af0c6a) (w 0x1dec3c48179090a 0x48c048872f0456 0x1a6c03f820d0172 0x94c017874503da))))))) (q (q (q (q (q (q (w 0x10f2048c01d0012 0x1dea059c43f0392 0x243cd878912be 0x1a427f80a10022) (w 0x2de01e84b90122 0x1fc31e824f153d 0x2dc115872f012e 0x1a427f80a10022)) (q (w 0x12e401787450122 0x2601e8009003a 0x24017c0f51085 0x5cc22989fe8123) (w 0x18c4413882e812f 0x29c01a83c7012e 0x6c004822d0456 0x24601e809109fe))) (q (q (w 0xa4138842305d1 0x8b41bf822b0122 0xf1c52540298012 0x28600d80918752) (w 0x2414e80350d22 0x2dc27f80a0816f 0xf4014829d006a 0x20e404d40b98012)) (q (w 0x166415f82090152 0xb440388671094e 0x6dc03687d102b2 0x56c03f82c30036) (w 0x2e4111842f007e 0x2401d8029003a 0x2ac09e8078807f 0x1f441e386750c0a)))) (q (q (q (w 0x18c27f807f0036 0x29c01a8029003a 0x25a031c03d007e 0x94c1e384f10cd6) (w 0xd400e84ff0036 0x1843c74071814e 0xfd434b8743133a 0xea41d783950726)) (q (w 0x13dc01a83c9078a 0x1c180806f0782 0x24403484e1046e 0x29c01a806300e2) (w 0xf400e84b9007e 0x26c4b6403f8052 0x5e43a14061814e 0xd4031c3a90ef2))) (q (q (w 0x245c0b98061053a 0x1fc00d87d10ce6 0xfc47a83bf09fe 0x2401e801d0052) (w 0xfe14e80a68053 0x1861bf81ef04e1 0x72037c3ab03ad 0x45a031c03500c6)) (q (w 0x28401a407188ea 0x1c4030842f007e 0x13fc01e80090052 0x10bc0088061016e) (w 0xf4004802900e2 0x3c449e806c807f 0x14c04f832880c3 0xfc112806110e2))))) (q (q (q (q (w 0x11d40088071085e 0x2601e80090052 0x1ba014c3a91325 0x254406f80050096) (w 0x64472861b0352 0x101c34b87f708fe 0xd341a7834107f2 0x245c1158029132e)) (q (w 0x19bc33988e90b4a 0xf1c03f86cb0ce2 0x10dc004831b006a 0x7c2002c01d0036) (w 0x70c08040198276 0x442002c22b000a 0x6c16186b102ee 0xbc06e85008053))) (q (q (w 0x6c02b807e805f 0x37401780050012 0x1cbc4a88076805f 0x2b41e883d30d36) (w 0x9c0c2403d803a 0x14940e7847f007a 0x19dc2cc89170c0a 0x2ae433886730cea)) (q (w 0x2403f82c30086 0x1c4c27f80050036 0x9e004810d005e 0x2aa017c0510051) (w 0x1cb4129813d005a 0x7400d83c70752 0x43a016c037006a 0xdc002802d0386)))) (q (q (q (w 0xa2002c009004e 0x6c1e3806300ea 0x29c01a80090022 0xc9c01a4027800a) (w 0x1ae43c04029814e 0x5840e587f90c62 0x74008824f0052 0x3cc1b180170216)) (q (w 0x2403f86b1004e 0xa606e8027800a 0x2400b8b1b0bc1 0x5e014801b000a) (w 0xa4004802f001d 0x1924392402f804e 0xb0c25380af02c2 0xbc421820b00fe))) (q (q (w 0xa400d8501002e 0x2400e80110062 0x9c00783b7000a 0x9e0018034802f) (w 0x150405886250165 0x1e041d78347013a 0x2424160872b0d26 0x24ec00e80ad068e)) (q (w 0x90417d85068053 0xbe008877b0f36 0x2b401482270efd 0xe2426f8451005e) (w 0xd411184ff09a6 0x5c00880090006 0xc01a80c7000a 0x2634053800e8007)))))) (q (q (q (q (q (w 0x2b5c015400f80a2 0x2c014402f8186 0xd4017877f0ef6 0x19c42f48011029a) (w 0x3c52686750c0a 0x24001801b002e 0x8b40164003800a 0x18ec30280aa801f)) (q (w 0x1cb422884ab027a 0x441d484df0fee 0x53408784ff006a 0x24001800f000a) (w 0x1884059400f802e 0x1e3c34b845302d6 0xf241d483af0ef2 0x4400e800f078a))) (q (q (w 0x53401a80091276 0xc1168017000a 0x3e1158003802e 0x5143c489911215) (w 0x25b410c40178ef2 0x5c47a84ff0036 0x1e343bc878f1466 0xdc01a83a9021e)) (q (w 0x440018009001e 0x160468003800a 0x1d82004c0030a09 0x3e001891d00ce) (w 0x1fbc1a7809514e1 0x1eea008c5b706ca 0x10d200bc003075a 0xc218401b8006)))) (q (q (q (w 0xa600187ae803b 0x1e42016c0030e6d 0xc3ce402f8006 0xde001838a8063) (w 0x1eea01ec0030f05 0xc3b0403f8006 0x12e00187b48087 0x1aaa028c0030a05)) (q (w 0xc3a640538006 0x186001818080af 0x274a031c0030fa5 0xc4ef40678006) (w 0x1c6001821280df 0x5ba001c00303b5 0xe7c01a4075814a 0x1e65b3804a80ef))) (q (q (w 0xd203fc20d0125 0xbe401a408d85e6 0x24e1d080348123 0xbfa01ac3a50069) (w 0xe3c0764097871e 0x10c10680568137 0xebc09940578f82 0x59c2df8010813b)) (q (w 0xebc0dd40118402 0x59c04a8011101e 0x19343ef88670402 0xd3c1b286590a4a) (w 0x4625e864f0b6e 0x2b0a04ac3911139 0x5ec0a581b9039a 0x245c2728a87057a))))) (q (q (q (q (w 0x1494326857f0caa 0x282c01383ab0cb2 0x181444e81350676 0x27204fc4c50cae) (w 0x11ec283409d8756 0x28619d8a0b040e 0x2da2053c4530095 0x4d401940a988a6)) (q (w 0x12427640338276 0x12601a807101b2 0x1c61fd83950461 0x994246816904e9) (w 0x2b604884468157 0xd601a86db00ed 0x1dc04988010381 0x210426f84e1037a))) (q (q (w 0x2c62728051015f 0x2a05bc1f30311 0x103c4e780a9012a 0x193c43386570c0a) (w 0x1b7a005c93b098a 0x18ec3118605042e 0xf423b85070c66 0x12c0538029005a)) (q (w 0xff4240881e812b 0x2e6157806c8153 0x31e00380c386c2 0x31c065c05109c1) (w 0x31e272800f0146 0x33600182110575 0x1394067c2c31156 0x1e44b180a081a7)))) (q (q (q (w 0x181401380bd0756 0x1d5434589170afe 0x193432b885d0eca 0x33425d82110caa) (w 0x2860078057130e 0x28b422040bd818e 0x2b2c1b08451014e 0x35601e833b07f6)) (q (w 0xa206bc24702a9 0xd1c4a98489036a 0xc401e802703fa 0x2f402c80690086) (w 0x1b41888297018e 0xd8451680cd09c6 0x15c4c380a301ae 0x2e40034057801e))) (q (q (w 0x3c051836100ae 0x261c06980a080af 0x35401440a1801e 0x245c44b8601122a) (w 0x9c4c785ef0bd2 0x28c1b0829f019a 0x3c4c3803d0062 0x1a202bc0a100ae)) (q (w 0x15e0508057018e 0x122050c03706b9 0x22c043813b0166 0x96402982370502) (w 0x1bc02b805109c2 0x240c17280a709ca 0x19bc31186770a4a 0x12c02182591472))))))))) (q (q (q (q (q (q (q (w 0x25cc283404983be 0x141a045c03d0676 0x19f427e40b98206 0x6a05ec273027e) (w 0x91416880bd15fa 0x25405c847500da 0x12c01380a7007a 0x2560248069005a)) (q (w 0xd1c20e833b0079 0x4f404a80310006 0x1a40138043005a 0x2cc04340958092) (w 0xebc2f4862301a2 0x14c28386350c66 0x18445240b3868e 0xc4454c829700b2))) (q (q (w 0x28c271805986c2 0x53c48d84b280c3 0x38c07080830266 0x21c180824f011e) (w 0x11ec0308237000e 0xa4059847508fa 0x14c01e833b0a8e 0x261c01883470086)) (q (w 0x15c02a8095004e 0x1a403780a70096 0x78410040498092 0x22c30085990b9e) (w 0x18601e833b07f6 0x1be532811d017d 0xdc03083c106fa 0xa5c0da835d0052)))) (q (q (q (w 0xd8414f8a99145a 0x7c27180a508a2 0x181403840378086 0xa042d685b30b42) (w 0xf419d8037046e 0x10c127802d027a 0x14402b8027010e 0x208a016c0490e26)) (q (w 0xb04204848100ba 0x6d401483fd0fb2 0xa2414f8a2d052e 0xf419d806d06c2) (w 0xd1c001804300a6 0x9c0518a210062 0xd82001c4e308a2 0xc12384dd0336))) (q (q (w 0x14401680a30e26 0x7a001c0490e26 0x1c4a014c4e300ea 0xf0c51b402d80a2) (w 0x193c43386c7137a 0xc626286570c0a 0x1144018829f00cd 0x9bc10d83ec8063)) (q (w 0xd1c06b801b0632 0x26f423882970786 0x114414f83111532 0x15fc3ef864f10ce) (w 0x28c03384c50c9a 0x9c00180570062 0x299a018c0cb09c6 0xc4c187809705ea))))) (q (q (q (q (w 0x16da01bc02700da 0x188c01586df072e 0x131432b86050c9e 0x24ec32b8605146e) (w 0x7dc05b402b898a 0x1ec089403b8076 0x71c12689cf0102 0xcec23a84b309fa)) (q (w 0xf1401d826f02e6 0x7401583c10792 0xd6c02080371276 0x195448b802706c2) (w 0x219c00a864d0fbe 0x11444c384c50c9e 0x11d43638ad4803b 0x9c41ac800b00b2))) (q (q (w 0x7414f8a99052e 0x193c32a8867122e 0x15c0188987098a 0x114402a80270006) (w 0xb4005c0cb09c6 0x50404d8106803b 0xa5c037813f00e6 0x29401480a106c2)) (q (w 0x6d200fc027003e 0x138c54c8297145a 0x1e641e1809e8053 0xa7c01486150efe) (w 0x219c00a8027086e 0x744c384c50c9e 0x138c228800300ae 0x7c4c380670016)))) (q (q (q (w 0x20ba005c00b003a 0x13143268827078e 0x93c0084015800a 0x20a4058401d87fa) (w 0x560028015098a 0x5200fc11f0e75 0x5602b80030586 0x1dc1e088ab003d)) (q (w 0xb0c11b8003011a 0x5600a800b000e 0x7c1618a831575 0xb0c11b8003002a) (w 0xe401940158016 0xa040f581e716d2 0x223432c852504fe 0xa7c548401f898a))) (q (q (w 0x8dc00f8129154a 0x1c00180570602 0xae4023401f8016 0x2a417082010e66) (w 0x6422c872b01f2 0x7ac09e81350276 0x9fc140897b03ce 0x1f7c32a87f5112e)) (q (w 0x223432c85250c9a 0xc040778041098a 0x22741e2809c8033 0x10412b824f0ece) (w 0x9c09e828701de 0x223432c85250c0a 0x6404c84c50cae 0xc11b8007003e)))))) (q (q (q (q (q (w 0xe005801500ae 0x4f409d80250e51 0x223413f82811036 0x19642d088270a4a) (w 0x30a00ac64f0c9a 0x2c00380030146 0x1e1288a528007 0xf8c23c8a3f15e5)) (q (w 0x1934413864f10ce 0x663ed8af28017 0x4c1c381750035 0x53a009c2010b6e) (w 0x196429283b10766 0x8444a3401f897a 0xa623a80ac804b 0x39a00cc8990031))) (q (q (w 0x244c1e3806301ee 0x20c2dc84790c22 0x2ba015c8e704b6 0x1a9c5748771003e) (w 0x239c12d80830056 0x7e327862314de 0xc00f800b00f1 0x1400c80510976)) (q (w 0xf2005c7db0006 0x77c001802f12be 0xb400580050096 0x11742df84108017) (w 0x7e04480fa8033 0x36a015c3a9005d 0x1c32d823101ca 0x1ec03f805e800f)))) (q (q (q (w 0x1da412780110032 0xffc01c804d0422 0x1a5c3c7896d0eae 0x195448b864f10ce) (w 0x1964292864d0fbe 0xc00580270976 0x4600580270752 0xae454381ef0f11)) (q (w 0x1e340128159151e 0x193400e87df0afe 0x1d5c3b484bb0422 0xc1d480270d2e) (w 0xac0058011004e 0xe00580270006 0x2bf40ac82731191 0xc3ba400b951e))) (q (q (w 0x66001879e8023 0x1ec2012c0030f7d 0xc3c9402b8006 0x260018008805b) (w 0x1d8a017c003007d 0xc3db40318006 0xde00186ae8067 0x2baa01cc003154d)) (q (w 0xc58c403b8006 0xfe0018abc807b 0x283a020c0031639 0xc57140478006) (w 0x12e00183388093 0x11ca026c00315b1 0xc3e140518006 0x156001868680a7))))) (q (q (q (q (w 0x312001c003002d 0x15200bc3bd009e 0x12f432788471142 0x19e4185801480af) (w 0x12f43278847130e 0x5602a823d0586 0x2ec011819f0ff9 0x402d858f0ace)) (q (w 0x3044d6806500fa 0x13ac42b8a81009e 0x168441387df107a 0x2ac25e864f0c9a) (w 0x94018803b07fa 0x5401b802b0022 0x5c020400186c6 0x193441386550fea))) (q (q (w 0x193c423845708ce 0x219c44d8b59009a 0x5600084bd0c9e 0x1ac041803b003d) (w 0x209c2928261009e 0xb425d864d0cb2 0xdc0158011004a 0x1b9a000c001002a)) (q (w 0x12f43268827008e 0x402b8011004a 0xc200ac0e90003 0xac01b8027003a) (w 0x600a80010022 0x2242004c0090d21 0x9c002806d0052 0x1625e864d104e)))) (q (q (q (w 0xd200ac01b05d1 0x14028806d0122 0x27041f14005875a 0x245c413803d1296) (w 0x193c32a864d108e 0x1422f800d097a 0x1144fe400581d2 0x8c0a381990342)) (q (w 0x44c0a38234801b 0x163c00680130732 0x19404085670af6 0x99c42b847500fa) (w 0x1b0c3e880c1135a 0x2904018803b139a 0x19342d088270fbe 0xdc00084bd0c9e))) (q (q (w 0x3600280250022 0x122005c1ef0015 0x12f432785b70012 0xfc511805e8013) (w 0x2425a800b0066 0x105c0ba803900a6 0x440188027006e 0x193c433864d0fbe)) (q (w 0x4002800d097a 0x25da004c001002a 0xae40dd89410042 0x2a3c11d81150192) (w 0x232c0ac8007016a 0x124200803900a6 0x641a38681010a 0x1f7c2bf85250012))))))) (q (q (q (w 0x193432c85a1122e 0xc425e864f0caa 0x4401b8001082e 0x60068027000a) (w 0x160008987001d 0x1e00082110095 0x1a004c2110061 0x33c1924005800a)) (q (w 0x22002c0050002 0x140138001075a 0x9a002c02f0003 0x117c00240038006) (w 0xf0406c8092800f 0x21c00386b70b26 0x1a400280010086 0xc00283ad0002))) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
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
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u25 := (R u89 Z1216 89)
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1246 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1249 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1251 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1252 89) 90) 121)
  have good : Claims4 f s2467371 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1344 u25 25) u59 59),(R u57 (R u50 Z2496 50) 57),Z3760⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R u32 Z1610 32) u64 64),(R u56 Z2812 56),Z3902⟩,⟨(R u70 Z664 70),Z1905,(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z3991 u100 100)⟩,⟨Z986,Z2253,Z3510,(R Z4108 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u90 Z1415 90),Z2626,Z3801⟩,⟨Z460,Z1695,(R Z2856 u120 120),Z3922⟩,⟨(R u71 Z721 71),(R u7 Z1977 7),Z3335,Z4013⟩,⟨(R u6 Z1065 6),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3591,Z4131⟩⟩,⟨⟨(R u6 Z256 6),(R u32 Z1496 32),(R Z2724 u61 61),Z3835⟩,⟨(R (R Z526 u73 73) u91 91),Z1754,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3945⟩,⟨(R (R Z790 u96 96) u112 112),(R u57 Z2070 57),Z3388,(R Z4036 u100 100)⟩,⟨(R u7 Z1113 7),Z2382,Z3641,(R u7 Z1113 7)⟩⟩,⟨⟨(R u7 Z295 7),Z1549,(R u56 (R u50 Z2765 50) 56),Z3874⟩,⟨Z590,(R (R Z1824 u44 44) u52 52),(R (R (R Z3207 u110 110) u122 122) u125 125),Z3969⟩,⟨Z907,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3441,(R Z4074 u91 91)⟩,⟨Z1163,Z2421,Z3707,Z1163⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1348 u25 25) u59 59),(R u57 Z2503 57),Z3764⟩,⟨(R u71 (R u70 Z344 70) 71),Z1640,Z2817,Z3906⟩,⟨Z686,(R u46 (R u6 Z1923 6) 46),Z3318,Z3995⟩,⟨Z1001,(R (R Z2271 u100 100) u112 112),Z3517,Z4113⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1426 u91 91) u96 96),(R (R Z2644 u113 113) u123 123),Z3809⟩,⟨Z474,(R u50 Z1707 50),(R u56 Z2875 56),Z3930⟩,⟨(R u71 Z729 71),(R u71 Z1999 71),Z3351,(R Z4018 u93 93)⟩,⟨(R u6 Z1073 6),(R u48 (R u46 Z2330 46) 48),Z3613,Z4138⟩⟩,⟨⟨(R u70 Z271 70),(R u90 Z1526 90),(R (R Z2748 u113 113) u125 125),Z3841⟩,⟨(R Z552 u44 44),Z1768,Z3096,(R Z3951 u93 93)⟩,⟨(R u1 Z811 1),(R u57 Z2078 57),Z3413,Z4042⟩,⟨(R u7 Z1127 7),(R u48 Z2386 48),Z3651,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z302 71),(R (R (R Z1581 u91 91) u93 93) u96 96),Z2787,Z3879⟩,⟨(R (R (R Z627 u69 69) u73 73) u93 93),Z1866,(R (R (R Z3232 u59 59) u61 61) u64 64),Z3975⟩,⟨Z916,Z2185,Z3460,(R Z4079 u93 93)⟩,⟨(R u32 Z1174 32),Z2427,Z3716,(R u32 Z1174 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u32 Z1382 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3780⟩,⟨(R u1 Z383 1),(R u1 Z1650 1),Z2843,(R Z3912 u93 93)⟩,⟨(R u7 Z695 7),(R u70 Z1950 70),Z3322,Z4003⟩,⟨Z1006,(R u46 Z2277 46),Z3531,Z4120⟩⟩,⟨⟨Z141,(R (R Z1451 u25 25) u61 61),(R (R (R Z2694 u100 100) u114 114) u120 120),Z3826⟩,⟨Z481,(R (R Z1742 u100 100) u114 114),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3936⟩,⟨Z739,(R u71 Z2004 71),Z3373,Z4023⟩,⟨Z1079,(R u46 Z2334 46),Z3617,Z4156⟩⟩,⟨⟨(R u70 Z275 70),(R u32 Z1536 32),Z2753,Z3860⟩,⟨Z575,Z1786,(R (R Z3100 u122 122) u123 123),Z3957⟩,⟨(R u50 Z858 50),Z2086,Z3425,Z4047⟩,⟨(R u71 Z1144 71),(R u48 Z2390 48),Z3656,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z310 71),(R u32 Z1589 32),(R (R Z2802 u114 114) u120 120),Z3883⟩,⟨(R u6 Z641 6),Z1883,(R (R Z3236 u59 59) u64 64),Z3979⟩,⟨(R (R Z945 u81 81) u91 91),(R (R Z2194 u44 44) u59 59),Z3495,(R Z4085 u93 93)⟩,⟨(R u90 (R u89 Z1296 89) 90),(R Z2433 u112 112),Z3722,(R u90 (R u89 Z1296 89) 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u32 Z1392 32),Z2613,Z3787⟩,⟨Z428,(R u65 Z1673 65),Z2847,Z3918⟩,⟨Z709,(R u7 Z1965 7),Z3327,Z4009⟩,⟨(R Z1027 u5 5),Z2289,Z3575,Z4126⟩⟩,⟨⟨Z164,(R u32 Z1483 32),Z2704,Z3830⟩,⟨Z495,Z1746,Z3052,Z3941⟩,⟨(R u48 Z752 48),(R u56 (R u48 Z2025 48) 56),Z3382,Z4030⟩,⟨(R u70 Z1099 70),(R u48 (R u46 Z2342 46) 48),Z3623,Z4161⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 Z1541 32),(R u50 Z2758 50),Z3864⟩,⟨Z580,Z1800,(R u46 Z3178 46),Z3961⟩,⟨Z898,Z2158,Z3434,(R Z4067 u91 91)⟩,⟨(R u71 Z1152 71),Z2395,Z3663,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u32 Z1601 32),(R u56 Z2808 56),Z3896⟩,⟨(R u6 Z650 6),Z1895,(R (R Z3259 u123 123) u125 125),(R Z3985 u91 91)⟩,⟨Z954,(R (R Z2219 u105 105) u123 123),Z3501,(R Z4102 u100 100)⟩,⟨(R u90 Z1312 90),(R u48 (R u46 Z2450 46) 48),Z3749,(R u90 Z1312 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1345 u25 25) u59 59),(R u57 (R u50 Z2497 50) 57),Z3761⟩,⟨(R u7 (R u6 Z319 6) 7),(R (R u32 Z1611 32) u64 64),(R u56 Z2813 56),Z3903⟩,⟨(R u70 Z667 70),(R u6 Z1912 6),(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z3992 u100 100)⟩,⟨Z993,Z2259,Z3512,(R Z4110 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u90 Z1416 90),Z2630,Z3803⟩,⟨(R u90 Z463 90),(R u50 Z1696 50),(R Z2857 u120 120),Z3927⟩,⟨(R u71 Z723 71),(R u7 Z1978 7),Z3337,Z4014⟩,⟨(R u6 Z1067 6),(R (R Z2326 u110 110) u125 125),Z3593,Z4134⟩⟩,⟨⟨(R u6 Z257 6),(R u32 Z1497 32),(R Z2725 u61 61),Z3837⟩,⟨Z527,Z1757,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3946⟩,⟨(R u1 Z795 1),(R u57 Z2072 57),Z3390,Z4037⟩,⟨(R u7 Z1116 7),(R u48 Z2383 48),Z3642,(R u7 Z1116 7)⟩⟩,⟨⟨(R u7 Z297 7),Z1550,(R u56 (R u50 Z2766 50) 56),Z3875⟩,⟨Z596,(R (R Z1825 u44 44) u52 52),(R (R (R Z3209 u110 110) u122 122) u125 125),Z3970⟩,⟨Z909,Z2170,Z3443,(R Z4075 u91 91)⟩,⟨(R u32 Z1168 32),Z2422,Z3708,(R u32 Z1168 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z1375,(R u57 Z2505 57),Z3775⟩,⟨(R u71 (R u70 Z345 70) 71),(R u1 Z1644 1),Z2823,(R Z3909 u91 91)⟩,⟨(R u7 Z688 7),(R u46 (R u6 Z1925 6) 46),Z3319,Z3996⟩,⟨Z1002,(R (R Z2274 u100 100) u112 112),Z3519,Z4114⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1430,(R Z2645 u123 123),Z3820⟩,⟨Z477,(R u50 Z1710 50),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3933⟩,⟨(R u71 Z730 71),(R u71 Z2000 71),Z3352,(R Z4020 u100 100)⟩,⟨(R u6 Z1074 6),(R u48 (R u46 Z2331 46) 48),Z3614,Z4139⟩⟩,⟨⟨(R u70 Z272 70),(R (R Z1531 u93 93) u96 96),(R Z2750 u125 125),Z3854⟩,⟨(R Z553 u44 44),Z1769,Z3097,(R Z3952 u93 93)⟩,⟨Z845,(R u57 Z2080 57),Z3415,Z4043⟩,⟨(R u7 Z1129 7),(R u48 Z2387 48),Z3652,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 Z303 71),(R (R (R Z1582 u91 91) u93 93) u96 96),Z2788,Z3880⟩,⟨(R (R (R Z631 u69 69) u73 73) u93 93),(R Z1874 u5 5),(R (R (R Z3233 u59 59) u61 61) u64 64),Z3976⟩,⟨Z919,(R (R Z2191 u44 44) u59 59),Z3488,(R Z4080 u93 93)⟩,⟨(R u56 (R u32 Z1178 32) 56),(R Z2429 u112 112),Z3718,(R u56 (R u32 Z1178 32) 56)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1383,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3782⟩,⟨(R Z391 u25 25),(R u1 Z1656 1),Z2844,(R Z3915 u100 100)⟩,⟨(R u7 Z697 7),(R Z1952 u110 110),Z3323,Z4004⟩,⟨Z1013,(R u46 Z2278 46),Z3534,Z4121⟩⟩,⟨⟨Z161,(R Z1452 u61 61),(R (R (R Z2696 u100 100) u114 114) u120 120),Z3827⟩,⟨Z484,(R (R Z1743 u100 100) u114 114),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3937⟩,⟨(R u48 Z746 48),(R u48 Z2016 48),Z3375,Z4026⟩,⟨(R u70 Z1091 70),(R u46 Z2336 46),Z3618,Z4157⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1538 32),(R u56 (R u50 Z2754 50) 56),Z3861⟩,⟨Z577,(R Z1794 u100 100),(R (R Z3101 u122 122) u123 123),Z3958⟩,⟨(R Z866 u26 26),Z2117,Z3427,(R (R Z4063 u91 91) u93 93)⟩,⟨(R u71 Z1146 71),(R u48 Z2392 48),Z3658,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 Z311 71),(R u32 Z1595 32),(R (R Z2805 u114 114) u120 120),Z3884⟩,⟨(R u46 (R u6 Z642 6) 46),Z1886,Z3245,Z3980⟩,⟨(R (R Z950 u81 81) u91 91),(R (R Z2195 u44 44) u59 59),Z3496,(R Z4087 u93 93)⟩,⟨(R u90 (R u89 Z1298 89) 90),(R u48 (R u46 Z2437 46) 48),Z3724,(R u90 (R u89 Z1298 89) 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u32 Z1393 32),(R (R Z2615 u52 52) u59 59),Z3789⟩,⟨(R Z442 u26 26),(R u65 Z1679 65),Z2849,Z3919⟩,⟨(R u71 Z714 71),(R u7 Z1967 7),Z3328,Z4010⟩,⟨(R (R (R Z1051 u69 69) u81 81) u93 93),Z2291,Z3577,Z4127⟩⟩,⟨⟨(R Z189 u100 100),(R u32 Z1484 32),Z2713,Z3831⟩,⟨Z496,Z1748,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3942⟩,⟨(R u48 (R u32 Z755 32) 48),(R u56 (R u48 Z2028 48) 56),Z3384,Z4031⟩,⟨(R u70 Z1102 70),(R u48 (R u46 Z2343 46) 48),Z3632,Z4165⟩⟩,⟨⟨(R u7 Z285 7),(R u32 Z1543 32),(R u50 Z2759 50),Z3866⟩,⟨Z581,Z1803,(R (R (R Z3180 u58 58) u61 61) u64 64),Z3962⟩,⟨Z900,(R (R (R Z2164 u105 105) u110 110) u122 122),Z3436,(R Z4068 u91 91)⟩,⟨(R u71 Z1153 71),Z2399,Z3665,(R u71 Z1153 71)⟩⟩,⟨⟨Z315,(R u32 Z1604 32),(R u56 Z2809 56),Z3897⟩,⟨(R u46 (R u6 Z651 6) 46),(R Z1900 u69 69),(R (R Z3260 u123 123) u125 125),(R Z3986 u91 91)⟩,⟨(R Z976 u52 52),(R (R Z2220 u105 105) u123 123),Z3505,(R Z4103 u100 100)⟩,⟨(R (R u90 Z1321 90) u122 122),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3756,(R (R u90 Z1321 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1346 u25 25) u59 59),(R u57 Z2499 57),Z3762⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R u32 Z1612 32) u64 64),(R u56 Z2814 56),Z3904⟩,⟨(R u70 Z676 70),(R u6 Z1918 6),(R (R (R Z3316 u96 96) u112 112) u120 120),Z3993⟩,⟨Z998,Z2265,Z3514,(R Z4111 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u90 Z1417 90),(R (R Z2641 u113 113) u123 123),Z3805⟩,⟨(R u90 Z466 90),(R u50 Z1701 50),(R u56 Z2863 56),Z3928⟩,⟨(R u71 Z726 71),(R u71 Z1993 71),Z3339,Z4015⟩,⟨(R u6 Z1069 6),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3596,Z4135⟩⟩,⟨⟨(R u6 Z261 6),(R Z1506 u26 26),Z2729,Z3839⟩,⟨(R Z550 u44 44),Z1760,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z3949 u91 91)⟩,⟨(R u1 Z798 1),(R u57 Z2074 57),Z3410,Z4038⟩,⟨(R u7 Z1118 7),(R u48 Z2384 48),Z3644,(R u7 Z1118 7)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1552,(R u50 Z2770 50),Z3876⟩,⟨Z599,Z1852,Z3211,Z3973⟩,⟨Z911,Z2181,Z3445,(R Z4076 u91 91)⟩,⟨(R u56 Z1170 56),Z2424,Z3710,(R u56 Z1170 56)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1380 32),(R u50 Z2560 50),Z3776⟩,⟨(R u1 Z370 1),(R u1 Z1647 1),Z2824,(R Z3910 u91 91)⟩,⟨(R u7 Z691 7),(R u70 Z1938 70),Z3320,Z3997⟩,⟨Z1003,(R (R Z2275 u100 100) u112 112),Z3522,Z4117⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1449 u25 25),(R (R Z2646 u113 113) u123 123),Z3823⟩,⟨Z478,Z1715,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3934⟩,⟨(R u71 Z732 71),(R u71 Z2002 71),Z3353,Z4021⟩,⟨(R u6 Z1076 6),(R u48 (R u46 Z2332 46) 48),Z3615,Z4153⟩⟩,⟨⟨(R u70 Z273 70),Z1534,(R (R Z2751 u113 113) u125 125),Z3858⟩,⟨Z566,Z1772,Z3098,(R Z3955 u100 100)⟩,⟨(R u50 Z849 50),(R u57 Z2081 57),Z3420,Z4045⟩,⟨(R u7 Z1130 7),(R u48 Z2388 48),Z3653,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 Z308 71),(R (R (R Z1583 u91 91) u93 93) u96 96),(R (R Z2800 u114 114) u120 120),Z3881⟩,⟨(R (R (R Z632 u69 69) u73 73) u93 93),(R Z1875 u5 5),(R (R (R Z3234 u59 59) u61 61) u64 64),Z3977⟩,⟨Z921,(R Z2192 u44 44),Z3489,(R Z4081 u93 93)⟩,⟨(R u56 (R u32 Z1181 32) 56),(R Z2430 u112 112),Z3719,(R u56 (R u32 Z1181 32) 56)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1384,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3784⟩,⟨Z421,Z1661,Z2845,(R Z3916 u100 100)⟩,⟨(R u7 Z704 7),Z1958,Z3325,Z4005⟩,⟨Z1019,(R u46 Z2280 46),Z3572,Z4122⟩⟩,⟨⟨Z162,(R (R Z1454 u25 25) u61 61),(R (R (R Z2699 u100 100) u114 114) u120 120),Z3828⟩,⟨Z490,(R Z1744 u114 114),(R u57 Z2926 57),Z3938⟩,⟨(R u48 (R u32 Z749 32) 48),(R u56 (R u48 Z2019 48) 56),Z3376,Z4027⟩,⟨(R u70 Z1093 70),(R u48 (R u46 Z2340 46) 48),Z3619,Z4159⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1539 32),(R u56 Z2755 56),Z3862⟩,⟨Z578,(R Z1795 u100 100),(R (R Z3102 u122 122) u123 123),Z3959⟩,⟨(R u90 Z882 90),(R u46 Z2122 46),Z3432,(R (R Z4065 u91 91) u100 100)⟩,⟨(R u71 Z1148 71),Z2393,Z3660,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1598 32),Z2806,Z3885⟩,⟨(R u6 Z647 6),Z1889,Z3257,Z3981⟩,⟨Z951,Z2201,Z3498,(R Z4088 u93 93)⟩,⟨(R u90 (R u89 Z1301 89) 90),(R u48 (R u46 Z2439 46) 48),Z3735,(R u90 (R u89 Z1301 89) 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u32 Z1394 32),(R (R Z2616 u52 52) u59 59),Z3791⟩,⟨(R Z446 u26 26),(R (R Z1687 u105 105) u113 113),Z2850,Z3920⟩,⟨(R u71 Z717 71),(R u7 Z1971 7),Z3331,Z4011⟩,⟨(R u6 Z1060 6),(R Z2302 u61 61),Z3578,Z4129⟩⟩,⟨⟨(R Z190 u100 100),(R u32 Z1485 32),(R Z2721 u61 61),Z3832⟩,⟨Z507,Z1751,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3943⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3385,(R Z4033 u91 91)⟩,⟨(R u70 Z1103 70),(R u48 (R u46 Z2345 46) 48),Z3633,Z4166⟩⟩,⟨⟨(R u7 Z286 7),(R u32 Z1544 32),(R u50 Z2760 50),Z3868⟩,⟨Z583,(R (R Z1820 u44 44) u52 52),Z3199,Z3967⟩,⟨Z903,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3437,(R Z4071 u91 91)⟩,⟨(R u71 Z1155 71),Z2419,Z3670,(R u71 Z1155 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u32 Z1608 32),(R u56 Z2810 56),Z3900⟩,⟨(R u46 (R u6 Z653 6) 46),(R Z1901 u69 69),(R (R Z3263 u123 123) u125 125),(R Z3987 u93 93)⟩,⟨(R Z977 u52 52),(R (R Z2222 u105 105) u123 123),Z3508,(R Z4104 u100 100)⟩,⟨Z1330,(R u57 (R u50 Z2490 50) 57),Z3758,Z1330⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1347 u59 59),(R u57 Z2502 57),Z3763⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R u32 Z1613 32) u64 64),(R u56 Z2815 56),Z3905⟩,⟨(R Z682 u110 110),(R u46 (R u6 Z1920 6) 46),Z3317,Z3994⟩,⟨Z1000,(R (R Z2270 u100 100) u112 112),Z3515,(R Z4112 u100 100)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1421,(R (R Z2642 u113 113) u123 123),Z3806⟩,⟨(R Z469 u73 73),(R u50 Z1705 50),(R u56 Z2869 56),Z3929⟩,⟨(R u71 Z727 71),(R u71 Z1997 71),Z3341,(R Z4017 u91 91)⟩,⟨(R u6 Z1071 6),(R (R Z2328 u105 105) u125 125),Z3602,Z4137⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u90 Z1525 90),(R (R Z2747 u113 113) u125 125),Z3840⟩,⟨(R Z551 u44 44),Z1763,Z3095,(R Z3950 u91 91)⟩,⟨(R u1 Z804 1),(R u57 Z2076 57),Z3412,Z4039⟩,⟨(R u7 Z1120 7),(R u48 Z2385 48),Z3645,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 Z301 71),Z1553,(R u50 Z2771 50),Z3877⟩,⟨(R Z602 u5 5),Z1860,Z3231,Z3974⟩,⟨Z913,Z2183,Z3446,(R (R Z4078 u93 93) u100 100)⟩,⟨(R u56 (R u32 Z1172 32) 56),Z2425,Z3712,(R u56 (R u32 Z1172 32) 56)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u32 Z1381 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3778⟩,⟨(R u1 Z379 1),(R u1 Z1649 1),Z2832,(R Z3911 u93 93)⟩,⟨(R u7 Z694 7),(R u70 Z1941 70),Z3321,Z3998⟩,⟨Z1004,Z2276,Z3524,Z4118⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1450 u25 25) u61 61),Z2682,Z3825⟩,⟨Z480,Z1724,(R (R u56 Z2883 56) u64 64),Z3935⟩,⟨Z735,(R u71 Z2003 71),Z3372,Z4022⟩,⟨(R u6 Z1077 6),(R u48 (R u46 Z2333 46) 48),Z3616,Z4155⟩⟩,⟨⟨(R u70 Z274 70),(R u32 Z1535 32),(R (R Z2752 u113 113) u125 125),Z3859⟩,⟨Z574,Z1784,(R (R Z3099 u122 122) u123 123),(R Z3956 u100 100)⟩,⟨(R u50 Z852 50),(R u57 Z2083 57),Z3424,Z4046⟩,⟨(R u71 Z1142 71),(R u48 Z2389 48),Z3654,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1584 u93 93) u96 96),(R (R Z2801 u114 114) u120 120),Z3882⟩,⟨Z633,(R Z1876 u5 5),(R (R Z3235 u61 61) u64 64),Z3978⟩,⟨Z931,(R (R Z2193 u44 44) u59 59),Z3491,(R Z4084 u93 93)⟩,⟨(R (R Z1213 u96 96) u120 120),(R Z2431 u112 112),Z3721,(R (R Z1213 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1385,Z2594,Z3786⟩,⟨Z425,(R u65 Z1670 65),Z2846,Z3917⟩,⟨(R u7 Z706 7),(R u7 Z1962 7),Z3326,Z4006⟩,⟨Z1022,(R u46 Z2281 46),Z3574,Z4123⟩⟩,⟨⟨Z163,Z1481,Z2700,Z3829⟩,⟨Z493,(R (R Z1745 u100 100) u114 114),(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z3940⟩,⟨(R u32 Z751 32),(R u56 Z2023 56),Z3378,Z4029⟩,⟨(R u70 Z1095 70),(R u48 (R u46 Z2341 46) 48),Z3620,Z4160⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1540 32),(R u56 Z2756 56),Z3863⟩,⟨Z579,(R Z1797 u100 100),Z3158,Z3960⟩,⟨(R (R Z894 u81 81) u114 114),(R (R Z2141 u44 44) u58 58),Z3433,(R Z4066 u91 91)⟩,⟨(R u71 Z1150 71),Z2394,Z3661,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1599 32),(R u56 Z2807 56),Z3886⟩,⟨(R u46 (R u6 Z648 6) 46),Z1892,(R (R Z3258 u123 123) u125 125),Z3982⟩,⟨Z952,(R (R Z2217 u105 105) u123 123),Z3500,(R Z4089 u93 93)⟩,⟨(R u90 (R u89 Z1303 89) 90),(R u48 Z2444 48),Z3746,(R u90 (R u89 Z1303 89) 90)⟩⟩⟩,⟨⟨⟨Z88,Z1395,(R (R Z2618 u52 52) u59 59),Z3792⟩,⟨(R u90 Z459 90),Z1693,(R Z2855 u120 120),Z3921⟩,⟨(R u71 Z720 71),(R u7 Z1976 7),Z3333,Z4012⟩,⟨(R u6 Z1063 6),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3579,Z4130⟩⟩,⟨⟨(R u6 Z255 6),Z1490,(R Z2722 u61 61),Z3833⟩,⟨(R (R Z521 u73 73) u91 91),Z1752,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3944⟩,⟨(R (R Z789 u96 96) u112 112),(R u57 Z2067 57),Z3386,(R Z4034 u93 93)⟩,⟨Z1110,(R u46 Z2354 46),Z3639,Z4167⟩⟩,⟨⟨(R u7 Z287 7),Z1547,(R u56 (R u50 Z2764 50) 56),Z3873⟩,⟨Z586,(R (R Z1823 u44 44) u52 52),(R (R (R Z3205 u110 110) u122 122) u125 125),Z3968⟩,⟨Z905,(R (R Z2167 u105 105) u122 122),Z3439,(R Z4072 u91 91)⟩,⟨(R u71 Z1156 71),Z2420,Z3706,(R u71 Z1156 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R u32 Z1609 32) u64 64),(R u56 Z2811 56),Z3901⟩,⟨(R u70 Z661 70),(R Z1902 u69 69),Z3291,(R Z3988 u93 93)⟩,⟨Z980,Z2252,Z3509,(R Z4107 u100 100)⟩,⟨Z1339,(R u57 (R u50 Z2493 50) 57),Z3759,Z1339⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
