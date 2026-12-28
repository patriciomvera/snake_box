import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2464545 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 0x6b02e80ac03a) (lf 286739) (lf 286739)) (lf 58827831861283) (lf 7449862223) (lf 3326221)) (node (lf 1695919) (lf 0x26403a01b00cc044012) (lf 0x6e836c19609b) (lf 3375433)) (node (lf 0x230038010006402c014) (lf 1548349) (lf 1908904) (lf 3449251)) (node (lf 14966841503) (lf 1663171) (lf 25233924152) (lf 1106022))) (node (node (node (lf 303109) (lf 0x7503580d4056) (lf 303109) (lf 303109)) (lf 7315267629) (lf 5839151171) (lf 3408153)) (node (lf 3422773267) (lf 0x26c03801b80c804c016) (lf 0xfc06e835019809c) (lf 3359063)) (node (lf 0x23403a00f0070036012) (lf 0xfc05e82e815809c) (lf 893035) (lf 3441023)) (node (lf 1351843) (lf 5839052867) (lf 0xbe01f40d803c) (lf 12483436602))) (node (node (node (lf 2751668233) (lf 0x7e03e00f8078) (lf 2751668233) (lf 2751668233)) (lf 3288719403) (lf 0x6e03601aa0c4) (lf 3408169)) (node (lf 10537345173) (lf 66524279136297) (lf 0x6f836c1ae0cf) (lf 3375461)) (node (lf 1946378261) (lf 0x4f80fc03f01d00d805c01e) (lf 0x7683a81980ac) (lf 14362001413)) (node (lf 56628003282983) (lf 58829979639883) (lf 0x8083fc1de0bf) (lf 17046839422))) (node (node (lf 1679533) (lf 16040452263) (lf 0x6c035c18c096) (lf 3359035)) (node (lf 87421443301523) (lf 1531963) (lf 2883616) (lf 3408241)) (node (lf 4228128799) (lf 0x28003e01e00e0060020) (lf 0x7f83bc1d60cf) (lf 1187975)) (node (lf 26940786647049) (lf 5167996997) (lf 3260675) (lf 0x6d02a00b4028)))) (node (node (node (node (lf 1335429) (lf 0x7c02e80f003a) (lf 1335429) (lf 1335429)) (lf 0x7582bc15a0ab) (lf 16040714443) (lf 3260687)) (node (lf 401425) (lf 12617973924) (lf 0xde06e036c19409a) (lf 3490121)) (node (lf 0x6c82e4132097) (lf 68723570860077) (lf 0x16a03701b00d602a) (lf 3187075)) (node (lf 2214830105) (lf 46734412128323) (lf 0x8083e41d20b9) (lf 16644104312))) (node (node (node (lf 1351813) (lf 14630568026) (lf 1351813) (lf 1351813)) (lf 11879686315) (lf 0x5480b405602a014c084012) (lf 3162395)) (node (lf 10403111059) (lf 0x5c82dc14e097) (lf 8523604059) (lf 3490135)) (node (lf 0x6d8274136093) (lf 4228341791) (lf 8389501035) (lf 1105925)) (node (lf 1351717) (lf 6912925767) (lf 0x8003f41d80dc) (lf 14362484822))) (node (node (lf 237585) (lf 4228243499) (lf 1761367) (lf 3162411)) (node (lf 0x1a809c04c0254124084) (lf 0x27007801c80d8050018) (lf 0x7f837c1b609f) (lf 3506533)) (node (lf 4093878293) (lf 0x7f82fc1760af) (lf 8523735147) (lf 835589)) (node (lf 56628540137507) (lf 0x29406a02d013809804b) (lf 0x8003fc1dc0be) (lf 0x6a02600a8018))) (node (node (lf 647185) (lf 3288719401) (lf 0x7c83641ae099) (lf 3277117)) (node (lf 0x6b827c132097) (lf 0x27403e01e00ec06401a) (lf 7315431461) (lf 3506545)) (node (lf 6375596055) (lf 0x14001e00e0060020) (lf 0x7783a819c0ae) (lf 11275395112)) (node (lf 92919941079177) (lf 14832738507) (lf 3449251) (lf 0x7e02a00f8028)))) (node (node (node (node (lf 1597575) (lf 0x6d03500b4054) (lf 1597575) (lf 1597575)) (lf 0x7582ec15e0ab) (lf 0x1dc0de068033c1940c6) (lf 3178773)) (node (lf 1712273) (lf 0x5e02e0148094) (lf 0x7e83741b60d5) (lf 3342667)) (node (lf 0x1b00b804c8258128088) (lf 0x27807c01e80e805801c) (lf 15906726059) (lf 3416479)) (node (lf 88521290514576) (lf 630853) (lf 0x8003e41d00b8) (lf 17046757502))) (node (node (node (lf 188423) (lf 0x7f03680fc05a) (lf 188423) (lf 188423)) (lf 11879686309) (lf 0xaa01540a4014) (lf 3178789)) (node (lf 46731190509587) (lf 0x5c02dc14c096) (lf 6376054815) (lf 3318163)) (node (lf 0x6d82ec13e09b) (lf 8523341879) (lf 892973) (lf 10200743941)) (node (lf 0x24802c0140094044004) (lf 0x67031c184086) (lf 2089087) (lf 1187942))) (node (node (lf 368669) (lf 11879702699) (lf 0x15602f015c0a4016) (lf 3277107)) (node (lf 30238650343447) (lf 0x5c82dc152099) (lf 0xdf06d035819c09e) (lf 3457383)) (node (lf 10805813397) (lf 0xbf05d02d815c09e) (lf 7449927759) (lf 16643981317)) (node (lf 0x5b82a414e0a3) (lf 0x75836c19a0cb) (lf 17249059068) (lf 0x7502600d4018))) (node (node (lf 1302673) (lf 97318457409680) (lf 0x7c03641a8098) (lf 3408193)) (node (lf 0x6b82dc12e093) (lf 0x5f82f417609b) (lf 0xb201b0088024) (lf 3424627)) (node (lf 10805829783) (lf 5570601027) (lf 24696963120) (lf 12483354682)) (node (lf 0x1d00b805802a414c0a4) (lf 14832738501) (lf 3383707) (lf 0x6b02d80ac036)))) (node (node (node (node (lf 0xc2051024810c084) (lf 0x7e03500f8054) (lf 0xc2051024810c084) (lf 0xc2051024810c084)) (lf 1417261) (lf 6107603027) (lf 3211543)) (node (lf 3422724115) (lf 34638307680279) (lf 0x7e83741aa0cd) (lf 3391829)) (node (lf 32437539397651) (lf 0x7e82f41760ad) (lf 0x7783ac1960ab) (lf 3539325)) (node (lf 2886000675) (lf 0x660314184084) (lf 25502392428) (lf 11275477032))) (node (node (node (lf 1237127) (lf 17046683750) (lf 1237127) (lf 1237127)) (lf 15906218149) (lf 0x6e83641aa0c5) (lf 3211559)) (node (lf 10268876947) (lf 3825655849) (lf 69825364451415) (lf 3473761)) (node (lf 0xda05d027813809b) (lf 69823216705583) (lf 0x7e83b41d60cd) (lf 12482723845)) (node (lf 0xac0540294144084) (lf 22012280840) (lf 0xbf01fc0bc03e) (lf 16644186232))) (node (node (lf 1417361) (lf 11745452199) (lf 0x6c835c18e097) (lf 3473719)) (node (lf 47832447049751) (lf 16711622825) (lf 2883678) (lf 3391851)) (node (lf 14832345237) (lf 0xfe05f82d815c09e) (lf 69826438324327) (lf 17046683653)) (node (lf 0xb6057029c144086) (lf 0xda06703301960c2) (lf 3187075) (lf 0x5b02a006c028))) (node (node (lf 1433735) (lf 3691405347) (lf 0x15a02f016c09401a) (lf 3522881)) (node (lf 0x1ac0b604f026012e086) (lf 0x5f02f017609a) (lf 0xb301b80ce026) (lf 3252619)) (node (lf 12819095707) (lf 13624713411) (lf 2039929) (lf 14362402902)) (node (lf 0x1d00b805802a4148088) (lf 1695823) (lf 3195149) (lf 0x7c02d80f0036))))) (node (node (node (node (node (lf 548899) (lf 0x6d02e80b403a) (lf 548899) (lf 548899)) (lf 0x25403a01700b0056022) (lf 16040730831) (lf 3162383)) (node (lf 0xce0570278120086) (lf 12685090965) (lf 0x6f836c19609b) (lf 3408201)) (node (lf 0x230038010006402c008) (lf 4094124077) (lf 16644907176) (lf 3473785)) (node (lf 1318945) (lf 1613893) (lf 25233924152) (lf 15704342535))) (node (node (node (lf 565253) (lf 0x7c03580f0056) (lf 565253) (lf 565253)) (lf 4094009381) (lf 5839151123) (lf 3424537)) (node (lf 0x4480a403200d0058028013) (lf 0x26c03e01c00dc04c016) (lf 1826911) (lf 3408215)) (node (lf 0x23405a00f0070036012) (lf 1564735) (lf 8389501035) (lf 3473791)) (node (lf 11476983971) (lf 6912794691) (lf 0x8083f41da0dd) (lf 14227767313))) (node (node (node (lf 0x420050018008002400c004) (lf 0x7f03e00fc078) (lf 0x420050018008002400c004) (lf 0x420050018008002400c004)) (lf 3288719399) (lf 0x6e03601aa094) (lf 3424553)) (node (lf 0x6a8274132095) (lf 3825541145) (lf 0x7f837c1b60d7) (lf 3391845)) (node (lf 4093878299) (lf 0x5f82ec16e0af) (lf 0x7e03b41980ac) (lf 14362386518)) (node (lf 56628540153895) (lf 58829979607107) (lf 0x8083fc1be0bf) (lf 92369177608216))) (node (node (lf 0xcc0560270120084) (lf 16040583343) (lf 0x6f035c18c096) (lf 3391803)) (node (lf 0x5b826412e093) (lf 33539064487979) (lf 1925315) (lf 3441009)) (node (lf 6375612447) (lf 0x14001f00f0070030) (lf 0x7f83bc1d60af) (lf 10200743943)) (node (lf 0x25003801800a404c024) (lf 7315497035) (lf 3326211) (lf 11275124776)))) (node (node (node (node (lf 1597573) (lf 0x7e02e80f803a) (lf 1597573) (lf 1597573)) (lf 0x5d82b41560a3) (lf 14966972615) (lf 3293455)) (node (lf 1187977) (lf 12617973908) (lf 0x6e036c19409a) (lf 3539273)) (node (lf 0x1700a004c8258128088) (lf 68723570860061) (lf 0x16a03701ac09402a) (lf 3219847)) (node (lf 2214830105) (lf 5167947843) (lf 0x8083e41b20b9) (lf 16912449543))) (node (node (node (lf 1613957) (lf 0x7503680d405a) (lf 1613957) (lf 1613957)) (lf 11611234469) (lf 1744981) (lf 3195163)) (node (lf 84672462880915) (lf 0x5f82dc14e097) (lf 6376087583) (lf 3539287)) (node (lf 0x6d82ec13a09b) (lf 8523341883) (lf 7315742797) (lf 1089543)) (node (lf 2751766563) (lf 56630687883331) (lf 0x8003f41d80bc) (lf 14630469649))) (node (node (lf 368657) (lf 4228243495) (lf 52232641470487) (lf 3195179)) (node (lf 1237015) (lf 12416639145) (lf 0x7f837c1ae0cf) (lf 3359079)) (node (lf 10537361557) (lf 0x7f82fc17609f) (lf 7449960527) (lf 1089638)) (node (lf 56628540203047) (lf 0x6d833c19a0cb) (lf 0x8003fc1bc0be) (lf 0x6b02600ac018))) (node (node (lf 385055) (lf 401455) (lf 0x7c83641aa099) (lf 3277119)) (node (lf 0x6b82dc132097) (lf 0x27403e01e00ec05401a) (lf 23891640388) (lf 3539313)) (node (lf 6375858207) (lf 1597507) (lf 0x7f03bc19c0ae) (lf 12214255623)) (node (lf 0x7482a414e0a5) (lf 15906480331) (lf 3482023) (lf 0x7f02a00fc028)))) (node (node (node (node (lf 1335443) (lf 14227914836) (lf 1335443) (lf 1335443)) (lf 0x7582ec1560a3) (lf 14027440272) (lf 3227925)) (node (lf 1204243) (lf 1499191) (lf 0x6e836c1aa09d) (lf 3195219)) (node (lf 0x1b00b8050026412c088) (lf 12685107373) (lf 0x7683ac1960ab) (lf 3441021)) (node (lf 2617548835) (lf 696389) (lf 0x8003e41b00b8) (lf 10200743953))) (node (node (node (lf 319495) (lf 15704342630) (lf 319495) (lf 319495)) (lf 12685025453) (lf 0x15402a8148088014) (lf 3195173)) (node (lf 46731190542357) (lf 0xbe05c02dc14c096) (lf 8523604047) (lf 3375457)) (node (lf 0x6d82ec136093) (lf 8523341871) (lf 8389500973) (lf 10201636888)) (node (lf 11342749859) (lf 0x6b031c184086) (lf 69826438225983) (lf 15704342545))) (node (node (lf 630829) (lf 11879702695) (lf 0x15602b814808c016) (lf 3359031)) (node (lf 47830836387863) (lf 0x7c82e416e0a9) (lf 0xfe06f83681ac09e) (lf 3506535)) (node (lf 12684894365) (lf 0xfe05f82e816c0ae) (lf 7449927727) (lf 16644087928)) (node (lf 0x5b82bc1520a7) (lf 0x6d833c1960c3) (lf 17249059064) (lf 0x7c02600f0018))) (node (node (lf 1433745) (lf 97318457376912) (lf 1794139) (lf 3440961)) (node (lf 0x6b82dc13e097) (lf 0x5e82ec15609b) (lf 0xb201b0088024) (lf 3473779)) (node (lf 12819112095) (lf 5033746499) (lf 24696946736) (lf 14227767303)) (node (lf 0x1d00b00548298148088) (lf 15906480325) (lf 3178761) (lf 0x6d02d80b4036)))) (node (node (node (node (lf 1089541) (lf 0x7f03500fc054) (lf 1089541) (lf 1089541)) (lf 3288703019) (lf 5704933443) (lf 3227927)) (node (lf 1812127763) (lf 30239992635415) (lf 0x7e83741aa09d) (lf 3424597)) (node (lf 50031738724379) (lf 0x7e82f417609d) (lf 15772246187) (lf 3359103)) (node (lf 3422871587) (lf 0x6a0314184084) (lf 0xbe01f40d803c) (lf 12214255633))) (node (node (node (lf 1368199) (lf 0x7c03a80f006a) (lf 1368199) (lf 1368199)) (lf 15906349229) (lf 0x6e83641aa095) (lf 3227943)) (node (lf 0x6a826412a093) (lf 3825655833) (lf 69825364451407) (lf 3490145)) (node (lf 0xda05d0270136092) (lf 69823216705567) (lf 0x7e83b41d60ad) (lf 12483338298)) (node (lf 1368103) (lf 22012264456) (lf 0x17e03f81b80bc03e) (lf 16912449553))) (node (node (lf 1679505) (lf 12819226795) (lf 0x6f835c18e097) (lf 3506487)) (node (lf 0x45806c01e00c005c024006) (lf 16711622809) (lf 23623090208) (lf 3457387)) (node (lf 14832607389) (lf 4228325425) (lf 61030076833839) (lf 17046741118)) (node (lf 1384489) (lf 0xea06703301960c2) (lf 3195139) (lf 0x5d02a0074028))) (node (node (lf 1695879) (lf 3691405331) (lf 0x15a02d814809401a) (lf 3547567)) (node (lf 0x1ac0b604f025c124086) (lf 0xbe05e02ec15409a) (lf 0xb3019c08c026) (lf 3375481)) (node (lf 14966579355) (lf 1614019) (lf 3080313) (lf 14630469639)) (node (lf 1400875) (lf 5302214727) (lf 3244301) (lf 0x7e02d80f8036))))) (node (node (node (node (node (lf 0x204042011004800c004) (lf 12483084346) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 0x25406a01700b0056022) (lf 13893198023) (lf 3211535)) (node (lf 139273) (lf 12416491669) (lf 0x6f03701b60ca) (lf 3424585)) (node (lf 0x2300380100064028008) (lf 4094124061) (lf 1925227) (lf 3506553)) (node (lf 2214846489) (lf 5704818755) (lf 25233924152) (lf 15704580202))) (node (node (node (lf 1122437) (lf 0x7e03580f8056) (lf 1122437) (lf 1122437)) (lf 7315234853) (lf 6107586627) (lf 3490073)) (node (lf 10134659219) (lf 0x26c03e01b80c804c016) (lf 6376087639) (lf 3424599)) (node (lf 0x6d827c13a09b) (lf 4228341815) (lf 7315742797) (lf 3506559)) (node (lf 1368227) (lf 5839118407) (lf 0x8083f41da0bd) (lf 14228267092))) (node (node (node (lf 0x98048022410c084) (lf 0x7f03f00fc07c) (lf 0x98048022410c084) (lf 0x98048022410c084)) (lf 4228259887) (lf 0x6c0354188094) (lf 3457321)) (node (lf 14295441557) (lf 8120639529) (lf 0x6f836c1ae09f) (lf 3424613)) (node (lf 2214830101) (lf 0x5f82ec16e09f) (lf 1957999) (lf 14630469637)) (node (lf 30239724199971) (lf 0x29405a0270130096042) (lf 0x7f83bc1be0bf) (lf 0x5b026006c018))) (node (node (lf 253969) (lf 0x1dc0be05802bc1540a6) (lf 0x7c83641ae0d5) (lf 3506491)) (node (lf 0x6b826412e093) (lf 0x4e807c03c01d80c805401a) (lf 1925283) (lf 3457393)) (node (lf 2080595991) (lf 0x14001f00f0070020) (lf 0x7f03bc1d40ce) (lf 10201653272)) (node (lf 0x25003801800a404c008) (lf 7315497029) (lf 3350935) (lf 0x7502a00d4028)))) (node (node (node (node (lf 1204359) (lf 0x7f02e80fc03a) (lf 1204359) (lf 1204359)) (lf 0x7582ec15a0ab) (lf 16040714439) (lf 3326223)) (node (lf 1319057) (lf 12349374612) (lf 0x6f036c19409a) (lf 3195211)) (node (lf 0x1b00a004c8258128088) (lf 8389107757) (lf 16040960235) (lf 3375485)) (node (lf 270365) (lf 5704818755) (lf 0x7c83a41b20b9) (lf 16912539772))) (node (node (node (lf 1105927) (lf 0x7c03680f005a) (lf 1105927) (lf 1105927)) (lf 12684992683) (lf 46734814781461) (lf 3277083)) (node (lf 1220629) (lf 0x5f02e016e0a6) (lf 6376054863) (lf 3391835)) (node (lf 0x5d827c136093) (lf 4228309039) (lf 1024109) (lf 1089553)) (node (lf 3020202019) (lf 56630687948871) (lf 0x8003f41b80bc) (lf 14630920282))) (node (node (lf 630801) (lf 7449468967) (lf 52232641372183) (lf 3244331)) (node (lf 30238247673875) (lf 12416639129) (lf 0x7f837c1ae09f) (lf 3408231)) (node (lf 12684861595) (lf 0x7f82fc16e0af) (lf 7449960495) (lf 15704342533)) (node (lf 0x49806c02e014009c044006) (lf 0x75833c19a0cb) (lf 0x7f83b81bc0be) (lf 0x6d02600b4018))) (node (node (lf 647215) (lf 401453) (lf 0x6c83581a8098) (lf 3350935)) (node (lf 0x5b827c12e093) (lf 0x27403e01d80c805401a) (lf 23891640356) (lf 3359091)) (node (lf 0x4780bc03e010007c034016) (lf 4765294659) (lf 24696963180) (lf 12214919222)) (node (lf 0x7482a414a089) (lf 14832771277) (lf 3514795) (lf 0x5d02d8074036)))) (node (node (node (node (lf 1597587) (lf 0x7503500d4054) (lf 1597587) (lf 1597587)) (lf 0xba05702b01560a2) (lf 14027423888) (lf 3277077)) (node (lf 1543675923) (lf 34638441930775) (lf 0x7e83741b60cd) (lf 3342675)) (node (lf 0x1b00b80500264128088) (lf 12685107357) (lf 16040943819) (lf 3473789)) (node (lf 2885984291) (lf 5704884293) (lf 0x7c83a01b00b8) (lf 10201735192))) (node (node (node (lf 581639) (lf 16643981414) (lf 581639) (lf 581639)) (lf 15906250925) (lf 0x15402a8148088014) (lf 3227941)) (node (lf 0x22801c00c0054024004) (lf 0x5f02dc14c096) (lf 8523603999) (lf 3408225)) (node (lf 0xba04f0270136092) (lf 8523341855) (lf 8389501005) (lf 11275378728)) (node (lf 11611185315) (lf 22012280900) (lf 0xbf01fc0dc05e) (lf 15704662122))) (node (node (lf 0x21804c0160070020004) (lf 12819243183) (lf 0x15602f015c08c016) (lf 3408183)) (node (lf 47832447000599) (lf 0x7c82e416e099) (lf 0xfe06f836819c09e) (lf 3539303)) (node (lf 14832378013) (lf 0xfe05f82e816c09e) (lf 8523735119) (lf 16912449541)) (node (lf 0x5b82bc14e0a3) (lf 0x75836c19e0cb) (lf 17249042680) (lf 0x7e02600f8018))) (node (node (lf 1695889) (lf 97318323159184) (lf 0x15a02f016c0a404a) (lf 3473729)) (node (lf 0x16c09e04c025c124086) (lf 0x5f82ec15609b) (lf 61029808136231) (lf 3506547)) (node (lf 14966595743) (lf 0x2840520250118088043) (lf 679987) (lf 14228185172)) (node (lf 0x1d00b80548298148088) (lf 15906611405) (lf 3227913) (lf 12214648886)))) (node (node (node (node (lf 73733) (lf 0x6d03580b4056) (lf 73733) (lf 73733)) (lf 3020251173) (lf 5704933395) (lf 3277079)) (node (lf 3422740499) (lf 0x26c03e01c00dc064026) (lf 0xdd06d035019809c) (lf 3473749)) (node (lf 50031738740763) (lf 16980091053) (lf 0xee07603ac1940aa) (lf 3383707)) (node (lf 11208532131) (lf 0xd40660314184084) (lf 25502392380) (lf 12215001142))) (node (node (node (lf 1630343) (lf 0x7e03a80f806a) (lf 1630343) (lf 1630343)) (lf 0x1d80bc05802b41540a4) (lf 0x6c835418a095) (lf 3309863)) (node (lf 10537312403) (lf 8120639543) (lf 69825364451359) (lf 3514795)) (node (lf 1286173) (lf 69823216672815) (lf 0x7e03b41d40cc) (lf 14227767301)) (node (lf 30239321546787) (lf 1663051) (lf 0x17e03f81b80bc03e) (lf 16912621692))) (node (node (lf 1417373) (lf 16040452267) (lf 0x6f03601ae0c6) (lf 3522871)) (node (lf 0x4580ac01e00c005c024006) (lf 0x7c82e4152099) (lf 23623090208) (lf 3285391)) (node (lf 1302559) (lf 4228259873) (lf 69826438291535) (lf 139271)) (node (lf 26940786663461) (lf 0xea06d03301960c2) (lf 3219847) (lf 0x6a02a00a8028))) (node (node (lf 1433759) (lf 3959840803) (lf 0x6f83741b60cb) (lf 3391811)) (node (lf 1253401) (lf 0x5e02ec15409a) (lf 0x166037019c08c026) (lf 3408249)) (node (lf 12819095703) (lf 13624729795) (lf 25233924152) (lf 14630838362)) (node (lf 58827831877675) (lf 6375989323) (lf 3260685) (lf 0x7f02d80fc036))))) (node (node (node (node (node (lf 1204357) (lf 0x7502e80d403a) (lf 1204357) (lf 1204357)) (lf 0x5d82bc15a0ab) (lf 14966972619) (lf 3244303)) (node (lf 270353) (lf 12684927125) (lf 0x6f03701b609a) (lf 3457353)) (node (lf 0x6c826412e095) (lf 8389107771) (lf 0x16a03701b00d604a) (lf 3539321)) (node (lf 270367) (lf 565315) (lf 0x8083e41d20d9) (lf 16643981319))) (node (node (node (lf 1220741) (lf 0x7f03580fc056) (lf 1220741) (lf 1220741)) (lf 7315365933) (lf 6107586579) (lf 3522841)) (node (lf 10403094675) (lf 0x5f82e416e097) (lf 6376087631) (lf 3473751)) (node (lf 0x5d8274136093) (lf 4228341807) (lf 7315742765) (lf 3539327)) (node (lf 1400995) (lf 6912860231) (lf 0x8083f41ba0bd) (lf 14362001425))) (node (node (lf 0xa8048022410c084) (lf 7449485359) (lf 0x6e0354188094) (lf 3522857)) (node (lf 14295474325) (lf 8120639513) (lf 0x7f837c1b60cf) (lf 3457381)) (node (lf 4093911069) (lf 0x7f82fc1760b7) (lf 7449960551) (lf 14630821978)) (node (lf 56628003266595) (lf 0x29406a0270130096042) (lf 0x8003fc1dc0de) (lf 0x5d0260074018))) (node (node (lf 385041) (lf 1450033) (lf 0x6c835c1aa099) (lf 3522875)) (node (lf 0x5b827c132097) (lf 0x27403e01e00ec06402a) (lf 15705063586) (lf 3482023)) (node (lf 4228112407) (lf 0x14001f00e0060020) (lf 0x7f03bc1d40ae) (lf 11274616839)) (node (lf 0x25003801800a4048008) (lf 13758980293) (lf 3416479) (lf 0x7c02a00f0028)))) (node (node (node (node (lf 1335431) (lf 0x6b03500ac054) (lf 1335431) (lf 1335431)) (lf 0x5d82bc1560a3) (lf 16040845519) (lf 3522835)) (node (lf 1450129) (lf 12617810068) (lf 0x6e836c1aa0cd) (lf 3244363)) (node (lf 0x1b00b8050026412c094) (lf 8389107741) (lf 15906726091) (lf 3391869)) (node (lf 270361) (lf 5704884293) (lf 0x8003e41d00d8) (lf 17046683655))) (node (node (node (lf 73735) (lf 0x7e03680f805a) (lf 73735) (lf 73735)) (lf 15906218155) (lf 0xaa01540a4044) (lf 3522847)) (node (lf 46730922074131) (lf 0x5f02e016e096) (lf 8523604055) (lf 3490139)) (node (lf 0x6d827c136093) (lf 4228309023) (lf 893005) (lf 1187973)) (node (lf 3020234789) (lf 0x6b833c18e0c3) (lf 0x7e83b01b80bc) (lf 835601))) (node (node (lf 368645) (lf 7449600047) (lf 0x15602f015c0a4046) (lf 3309867)) (node (lf 47830433718291) (lf 16711622839) (lf 0xfe06f83681ac0ce) (lf 3424615)) (node (lf 14832345243) (lf 0x7f82fc16e09f) (lf 8523735143) (lf 15704563818)) (node (lf 0x4980cc02e014009c044006) (lf 0x6d83341960c3) (lf 0x8083fc1fa0f9) (lf 10201382936))) (node (node (lf 0x21c04e0170078020006) (lf 401449) (lf 0x7c03641ac098) (lf 3375425)) (node (lf 0x6b827c12e093) (lf 0x5f82f41760ab) (lf 23891312676) (lf 3391859)) (node (lf 10805829787) (lf 5033730115) (lf 0xb801b80d8030) (lf 12482723847)) (node (lf 0x1700b00548298148088) (lf 15906513101) (lf 3547567) (lf 0x6a02d80a8036)))) (node (node (node (node (lf 1597603) (lf 0x7c03500f0054) (lf 1597603) (lf 1597603)) (lf 0xea05702b01560a2) (lf 5839167571) (lf 3162391)) (node (lf 1812111379) (lf 34638307680295) (lf 0x7e83741b609d) (lf 3375445)) (node (lf 1269787) (lf 16980091067) (lf 16040943787) (lf 3506557)) (node (lf 3422855203) (lf 0x6a833418a0c3) (lf 2072701) (lf 11274616849))) (node (node (node (lf 1122439) (lf 16912449638) (lf 1122439) (lf 1122439)) (lf 12684992677) (lf 0xaa0154088014) (lf 3309861)) (node (lf 0x22805400e0054024004) (lf 1515577) (lf 52232909938767) (lf 3440993)) (node (lf 0xda04f0270136092) (lf 69823216705591) (lf 8389500973) (lf 12214902838)) (node (lf 11611218085) (lf 0xa40118088008) (lf 0xbf01fc0dc03e) (lf 16643981329))) (node (node (lf 1286289) (lf 16040468655) (lf 0x6f83641ae097) (lf 3424567)) (node (lf 47832446984211) (lf 12416524441) (lf 0xfe06f835819c09e) (lf 3359083)) (node (lf 12684861589) (lf 0xfe05f82e815c09e) (lf 8523735087) (lf 16912523388)) (node (lf 0xae054029c144086) (lf 0x75836c1960c3) (lf 3162371) (lf 0x7f02600fc018))) (node (node (lf 1302663) (lf 3959873587) (lf 0x15a02f016c0a401a) (lf 3506497)) (node (lf 0x1ac09e04c025c124086) (lf 0x5f02f01760aa) (lf 0xb301b80ce046) (lf 3539315)) (node (lf 10671579287) (lf 13356277955) (lf 24830951474) (lf 14362001415)) (node (lf 0x1d00b805802a414c088) (lf 0x1d80dc06803341940c4) (lf 3178765) (lf 0x7502d80d4036)))) (node (node (node (node (lf 172037) (lf 14362132566) (lf 172037) (lf 172037)) (lf 3288703013) (lf 6107619411) (lf 3375385)) (node (lf 5570224147) (lf 0x26c03e01c00dc064016) (lf 0xfc06e836819809c) (lf 3490133)) (node (lf 50031738707987) (lf 16980091037) (lf 1941613) (lf 3408255)) (node (lf 11476967587) (lf 1630279) (lf 0xbe01f40d803c) (lf 12482723857))) (node (node (node (lf 1122313) (lf 0x7f03a80fc06a) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 0x6e835418a095) (lf 3375401)) (node (lf 14295408787) (lf 31339772715033) (lf 69825364418591) (lf 3539297)) (node (lf 2214830107) (lf 69823216672799) (lf 0x7e03b41d40ac) (lf 14228168788)) (node (lf 56627600613411) (lf 58829979623499) (lf 0x17e03f81b80bc03e) (lf 17046683665))) (node (node (lf 1679517) (lf 12819226791) (lf 0x6f03601ae096) (lf 3178809)) (node (lf 0x4580ac03600f005c024006) (lf 0xf805c82d8150098) (lf 23623090208) (lf 3375473)) (node (lf 2214846487) (lf 3825606689) (lf 69826438291503) (lf 1105937)) (node (lf 31338833174537) (lf 1679437) (lf 3227907) (lf 0x6b02a00ac028))) (node (node (lf 1695903) (lf 3959840787) (lf 0x6f83741b609b) (lf 3490115)) (node (lf 0xc805c02a009) (lf 0x5f02ec15409a) (lf 2031849) (lf 3424633)) (node (lf 14966579351) (lf 1630403) (lf 25233924152) (lf 835591)) (node (lf 58827831894059) (lf 6375989319) (lf 3293453) (lf 0x6a02e80a803a))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f62423c2b70511 0xaf42c14849858a 0x212e06284448b07 0x1bea426c39f09f5) (w 0x15dc2be86ed0e3a 0x21462f48712909f 0x181403748538b32 0x176c385860490ab)) (q (w 0x72c42bc00500de 0xcdc2db48598392 0x2176263848490b7 0x14e4031485f87aa) (w 0x1b2c27b48618a76 0x17c437d857a90c7 0x219e38e865290cb 0x21a62c0829d0df6))) (q (q (w 0x1542eb87090bed 0x139400c486b800a 0x175c002486d89c6 0x21be2a384f88baf) (w 0x177602a85dd0bf1 0xc6c43045f98c0a 0x21c624a80628c0b 0x1a5a431c5f110c5)) (q (w 0x21d635088738be2 0xa7a43bc1c30539 0x17ac363487981aa 0x21f6099848690f7) (w 0x21fe1a584cd0b99 0x1b42440c0ad0861 0x221632c88838dce 0x221e06c80d710b1)))) (q (q (q (w 0x222636187110df9 0x16a2445c38309dd 0xfac245488d87d6 0xfac1178062911f) (w 0x224e13180829123 0x142236bc71d0dad 0x103444948958a42 0x90612082029127)) (q (w 0x223244bc46508bd 0xe4c277488d87d2 0x226e38e86ca9133 0x10ca44ec2cf0561) (w 0xeb4227489f8832 0x12de20f84b71143 0x1a94451c7010e41 0x113c20084f6914b))) (q (q (w 0x17b434448a7875a 0x17c437d85848d13 0x19862f886609153 0x1c0a31dc6f90c75) (w 0x13ba455c6870dce 0x22b637e85e70d86 0x22be01180210b02 0x118a458c3a709ed)) (q (w 0x1c0437148b38986 0x1bea45bc6ff116b 0x1c7438d48b99136 0x165245ec6fb1177) (w 0x1c4434c48bf85b2 0x1a72461c6831183 0x10cc462c6c70dce 0x1a7e2f6869e918f))))) (q (q (q (q (w 0x15fa464c2cb0561 0x1bf42bf48cb917a 0x194a466c6990bce 0x128c22f48a99152) (w 0x234625485b8919f 0x227a469c4a30b71 0x164a44fc023003e 0x11942ca48d588ca)) (q (w 0x179c387859c91af 0x236e388870e91b3 0x123246ec3970881 0x191246fc4c107aa) (w 0xc1c2ce46458bd6 0x238e16782ae91c3 0x13e2472c4170865 0x2392473c7031106))) (q (q (w 0x15ba472c023003e 0x23a638d85f10dbe 0x16e2475c31705f1 0x16e2476c5f10e36) (w 0x23c62bf88ef917a 0x14b427648f3895e 0x23de25184da91eb 0x16da315c70b0c55)) (q (w 0x15f247cc5b90802 0x23ee33985e90dfe 0x23f637f87010ce5 0x1bfa314c7090c51) (w 0x1c7433748ff8bd2 0x226c35949018ca6 0x241645185b69207 0x1b0a312c6bd0c49)))) (q (q (q (w 0x242634189078e22 0x164a465c8cb0b69 0xe7c27b490b859e 0x243e3388364921b) (w 0x1ada439c8730e35 0x1a6c27089118bd2 0x245612f80829227 0x16d448bc8bb0d65)) (q (w 0x246e432871a9233 0x12bc2dc491d8b6e 0x24861a382f8923f 0x13ea491c54f09f1) (w 0x153c27b49258752 0x8c01084ee924f 0x231e46388989253 0x24ae0c0825f06ad))) (q (q (w 0x190a496c8bb0d81 0x15742da46438e02 0x191e2f78646925f 0x1652498c18f0209) (w 0x14b42cc4933859e 0xec249bc713126b 0x1c4435a493986ee 0x244c21b493b8d32)) (q (w 0x24a448483ba9227 0x1a02484c023003a 0x183249ec6cb0e3a 0x166a2f2c06f0bca) (w 0xea427b460d8a5a 0x182436e866a927f 0x250644d86c08cd7 0x13624a1c26f03cd)))))) (q (q (q (q (q (w 0x1c7435049459222 0x252638086a4928f 0x247c4a5c8a5089d 0x16e24a6c3a9095e) (w 0x2546257894f8662 0x1c324a9c4690b29 0x1b1c27749559176 0x16424abc69d0bd6)) (q (w 0xb6c2c9495985b6 0x257619885b692b7 0x1a1a4afc8c10df9 0x23fc2bd49618dce) (w 0x259648d85b892c7 0x259e2f386fd0af5 0x11824b4c8890af5 0x125c438496b88ce))) (q (q (w 0x2a424b813490e3 0x25b6246848508c6 0x25be41384651035 0xe724b8c3f10739) (w 0x16ea1cec37907ce 0xefc43545bb8656 0x11d408d811f0786 0x25ce0fe820108ee)) (q (w 0x231627588c5085d 0x259c38749758726 0x25e642986c492ef 0x25f61c9897b89d6) (w 0x25fe382869f0861 0x1c3c4c0c5290b31 0x261637e89838bce 0x175a4c3c3a9089d)))) (q (q (q (w 0x25a427545d78bb2 0x13aa4c4c3930bb3 0x214c37f498b8726 0x263e2bd87b8931b) (w 0x10ba2fbc5f700a9 0x14844c549918832 0x26560c781009327 0x128c4cbc18f09bd)) (q (w 0x219436549998b8e 0x61c197836690cb 0x14241f183c49337 0x218c36f450b8a16) (w 0x267e1d4899d8ada 0xe4c3d284650f52 0x17a4371856c9343 0x1ee44d1c57b0dfe))) (q (q (w 0x268636184eb1342 0x26824d2c49109a1 0x26863da85210a8e 0x269e111821f06d1) (w 0xd8a4d4c0d508a5 0x1ba4d5c223043e 0x23dc2e645f98bf2 0x176e38585da935b)) (q (w 0x13aa4d7c3230569 0x241432b49b18a42 0xe4c3d249b3853a 0x26843d849b588ca) (w 0x15cc45a86229343 0xc0414448b58206 0x26e613b8576936f 0x187a4ddc5290b35))))) (q (q (q (q (w 0x13aa30fc6530e3a 0xa32295c52b072a 0x107443549bd815a 0x70c27d49bf8836) (w 0x270e0c784e09383 0x270a4e2c383088d 0x27262f489c78d6e 0x63427049cb8dfe)) (q (w 0x354192829e939b 0x274621085d6939f 0x274e1c383a1076d 0xa3a1c8c39109d5) (w 0x9bc1b449d5818a 0x27662ac84f893af 0xa224b3c9671341 0x214436249db859e))) (q (q (w 0x6ec43787b090a3 0x2776047808b03de 0x26ea4efc277053d 0x9bc2b949e190a2) (w 0x1e6429086e113c7 0x1ed44d085e705b2 0xa324f2c9670f72 0xb0c08249e78352)) (q (w 0x11a43ca818f0082 0x4140f0836093d3 0xabc191818f0586 0x354144879d0602) (w 0x6a416189950196 0x279c05689e90f52 0x1b1c4d843618f32 0xe4c219869d0bd6)))) (q (q (q (w 0x1e5423587a5082e 0x2b44f487a906c2 0x6a44ee879913ce 0x1b344b387b913ca) (w 0x26842f386210ce2 0x12bc2da43618f6a 0x17a436284ec8c43 0x1ef429489bb0e26)) (q (w 0x18824d0c3610f6a 0x173c3e086218a92 0x27962ac84f693bb 0x11b421d85410b51) (w 0x2684224805b00b2 0x1b0427649e78602 0x27b638d85f113d7 0xd843da89e713ba))) (q (q (w 0x268618089a101fa 0xd942f7c5ef0cf1 0x5427349dd8e4e 0x14844d049e78026) (w 0x14843da49a18f6a 0x17ac34e843693df 0x1e944f784f10d8e 0x26843d48465136a)) (q (w 0x16024d0c0ad06c2 0x179c37e89f1858e 0xd844f9c4ed0d86 0xd924d0c9a10f72) (w 0x27de19589f5831e 0x26863da85211341 0x12324fcc32b11a1 0x245c2dd49fb87b6))))))) (q (q (q (q (q (q (w 0x12343d084a309b6 0x29c10b83db05fa 0x10ec0648013002a 0x15042a485af031e) (w 0x16c02c80570e5e 0x268407e807500e6 0x13b24fec7b50f82 0x15fc37e85e70d86)) (q (w 0x27ce4f987b893ff 0x16bc500c43b0939 0x16402b89fd0a82 0x16aa4fec9a100b6) (w 0x15c5004a038a82 0x173c5014a0180b6 0x213a501c05b00b2 0x280c4f94a05882e))) (q (q (w 0x27bc4d0836113fa 0x27ce4b484ec9343 0x1ef44bcc97909d9 0x105c21849fd86c2) (w 0x281e16c85909407 0x26864f789a113f9 0x1e944f7c9691131 0xd844d08795018a)) (q (w 0xe4c46349fd8f72 0x27f423487a9082e 0x26843ca80c50f4a 0xac24d0c361015a) (w 0x15142e349fd85a6 0x12442424a098946 0x28362a485b49417 0x1362507c393085d)))) (q (q (q (w 0x105c2174a11894a 0x285629084ec9427 0xd4250bc26f0add 0x1cc03883171216) (w 0x11f41c083d89433 0x286e03a805b0a3a 0xbbc50ec1a70429 0x171c2d585a91436)) (q (w 0x286e03980590b92 0x262a50fc0d508a1 0x2886290870310f6 0x1ec2511c9470df5) (w 0x136a512c2a10386 0x1a842f88a278d66 0x3540c784511453 0x28b613781e49457))) (q (q (w 0x1bfa517c3010b39 0x15fc26d89119222 0x10ba518c2c7031e 0xea41c9844f10ea) (w 0x1e943d48875882e 0x1c443774a338f62 0x1bb42bb4a358d46 0x128c51946ed8be2)) (q (w 0x15cc2f686e89467 0x28de0e484f88bdb 0x28e602d80570941 0x1b3a51dc97f0b01) (w 0x28fe3908a3d8e02 0x1c8432bc7010cad 0x290e0e184f89483 0x1362522c9970f29))))) (q (q (q (q (w 0x291e38d85f10d66 0x24442bd4a498b6a 0x283a526c4d91497 0x1ec234cc5e70d32) (w 0x29462da8a4f8a9e 0x136435985f10e36 0x295639085b494a7 0x16d22f4c6cf0bd2)) (q (w 0x128c5294a578a9e 0xbe43d04a538f82 0x246e48d85b494b3 0xbfa52dc46912b5) (w 0x130c24e4a5d8a2e 0x16c02b8a3314a6 0x294e1bf83b09467 0x45252fc0c505bd))) (q (q (w 0x119c0894a61818a 0xb1c3ce879501d6 0x23404582b7057a 0x299605f828e94c7) (w 0x1aea50dca1b0f69 0x151450d45ed8bda 0x15cc2b8851f0a42 0x1ae426c4a1b8b9e)) (q (w 0x286c2f5c6e50bd6 0x1e6250dc4a304de 0x11942c98a1b05b2 0xc943d04a1b8b9e) (w 0x29a62a384f694cf 0x128c50d8a4d0f71 0x16c261849f1466 0x124426a4a1b80ae)))) (q (q (q (w 0x29ae519807500e2 0x163a536c2d50225 0x1c3c49a4a6f8ba2 0x236c35a4a718bce) (w 0xc8c06588e294e7 0x29de2e8859294eb 0x29ee2328a79859e 0x29f650d8a6b1466)) (q (w 0x1bf453fca630af9 0x28cc49a870f0bce 0x29ac3de8a7d0f72 0x25542ce4a7d9436) (w 0xc041838a5892ab 0x1c6c2f8870d0b3a 0x1cc0388359129e 0x2a063de879d0f82))) (q (q (w 0x1c6c541c71d0dbd 0x2a02543c56d150b 0x1d403884d508fe 0x29f450d8a6b0946) (w 0x29ae44d870c9437 0x15f44c6c52d1319 0x1d403889a494fb 0x16624d2ca1b1466)) (q (w 0x166250dc5e70e1e 0x1b2c29485f10e1a 0x28ce4a386b28be3 0x2a0627681a913b5) (w 0x2a260628a2f0515 0x2a2e02d8057093d 0x1c3c2f386b509b1 0x1ef449a84a3151b)))))) (q (q (q (q (q (w 0x11ac53049a5934a 0x2986046808b05b6 0x15a2547c517042d 0x1cc3b0872f10da) (w 0x14641ed4a9180ea 0x54099848d05fe 0x15c24f85cd1522 0x169c4d2807500b6)) (q (w 0x2a4e29684ea8a33 0x2a3a548c1331521 0xbe454881370026 0x16402b85cd05ee) (w 0x14644d2807300e2 0xaf44c2857e8a33 0x2a3e1c184ea930b 0x179c548c6e10ad9))) (q (q (w 0x2a5e2cc8a958e1e 0x1ed454cc5470a46 0x63c4874a9b8f62 0x1c3c3ca85e70576) (w 0xbf418085a114c2 0x4cc246852d0a36 0x1cbc2ea8a9b10da 0x12843de89a50ec2)) (q (w 0x1e74191805700b6 0x15c24f8519068e 0x1294526490f80b6 0x31405f80f494c3) (w 0x13ba54dc0710ec2 0x2a7e1c18a9d8352 0x117c54d8445051e 0x179c3618a610f52)))) (q (q (q (w 0xaf44d2857d0dfa 0x1af435d45e78f3a 0x1c1454dc4e10d87 0x146628c85ca9543) (w 0x291437d846b131d 0x1144350871d0d66 0x107c25287a90196 0x24442c2498f8f52)) (q (w 0x29164e585849223 0x11943ca87b914c6 0x136a4c7c98f08ce 0x1acc4cb4aa3922e) (w 0x11ba350c6a10e3a 0x1e544e5857914fe 0x1b9c36884f694ff 0x2a9e22786a7154b))) (q (q (w 0xea43d84aa98752 0x1adc38086a5089e 0x1ea4252841f09b2 0x1a9653f87b908ca) (w 0x1362488c91109b1 0x251437f4a7f8d6e 0x2aae2528910928b 0x11ac15b87a90f72)) (q (w 0x263c352810b08ce 0x15c02d849d1402 0x1a963d6808d0116 0x1ba4c6c98d0af5) (w 0x221c14e46078c0e 0x1a6437e498f853e 0x252c2da4a018af6 0x10ba556c54f0752))))) (q (q (q (q (w 0x16da466c393119a 0x257c2174aaf8656 0x28642e5495f8af6 0xed250cc5cf0b56) (w 0x1b9c3724ab18752 0x283255ac5711567 0x117a55bc549150e 0x1e8417c81370152)) (q (w 0xc8c03880570656 0xc8c1958a589573 0x2aee19182ac94b3 0x1ec255ec98d0f79) (w 0x1c8438086cf124e 0xe7c3d684a90b72 0x296255ccab908ba 0x1c9423b891f022e))) (q (q (w 0x1aec38886bd0d5a 0x169c20f84d90d6a 0x1eb42e787c10952 0x28fc2dc46bb9516) (w 0x2ae43d44a59924e 0x169c2e787c10d76 0x1aee54586a5134a 0x1ec42a78a870b71)) (q (w 0x1e8428882f69573 0x150455c83230656 0x16402d85ab0a3e 0x136a55cc7ad0952) (w 0x19e633c867b0d7e 0x1e640c7826f06d2 0xadc16a82d30f2a 0xb743cc4abf8b26)))) (q (q (q (w 0xd8c0c7826f0f2a 0x164c560c2b706ca 0x253c38d871d0cde 0xc0455f879d0662) (w 0x1c6e3d684a91572 0x15dc2da88a30de1 0x1a9438d48a38a9e 0x19d238dca8b0d76)) (q (w 0x1ae42704ab99566 0x2afe372818f0dce 0x140416e856d0f2a 0x2862561c58f0b26) (w 0x171c2a28ac30a3e 0x269435d871b0f82 0xd4235dca8b0d4a 0x220c353471b862e))) (q (q (w 0x2b0e2548a4c9433 0x169c2f380f110d9 0x15142a385c70f6a 0x1c0c37386d109ee) (w 0x298c39787610afa 0x1f0422e839f08be 0x2a2c35d87b91586 0x1ec44d286a50f5a)) (q (w 0x179c53087a88bcf 0x12743d686bb0f72 0x16da2f3c05700b6 0xe4c1da46a58646) (w 0x1174530c39f0d77 0x15ec38186e70d0e 0x26942f384910f4a 0x2a2e53886cc94c7)))))))) (q (q (q (q (q (q (q (w 0x15b2561c393086d 0x298c55e4ac58a8a 0x2b1e296898a94c7 0x2b26531857908e1) (w 0xe4c2bd88ab0769 0x2b240758463073e 0x1aea455c7a5134a 0x1462343c6e70d0e)) (q (w 0xcc43e04519934a 0xc8c28c8a669593 0x146c17f4a679592 0x2b2e52785b69593) (w 0x14543d8890d12d9 0x173428c854512ce 0x26940388acb0f82 0x1c0c37386d114ce))) (q (q (w 0x15ec37f87010e42 0x179c55e88ab0f3a 0x169c17e451994c6 0xd4428a851b0b8e) (w 0x1cc03880a9091a 0x1d8443685e7134a 0xec423146d18e5e 0x138c4d280750da2)) (q (w 0x1cc03883590ec2 0x259c28c8abd1156 0x14b42b6451994c6 0x14642488abc8da3) (w 0x243c3d045198bce 0x2a44fd46ff91c2 0x14643d448ab802a 0x197633d865c8a33)))) (q (q (q (w 0x1a12454c8a90545 0xee4389890d8e02 0x1d8403a8a5292cf 0x12842328a5388ba) (w 0x1ee44d2805700b6 0x1232531c7a90a32 0x2a943914abd8a36 0x188e3808622954b)) (q (w 0x26945294acb8e42 0x27243424a538f52 0x11a43ca89b5076a 0x14643dc839f14a6) (w 0xc5c14549c98f52 0x25b64b682cf159b 0x22ac1ed80f50192 0x1cbc3b0807500b6))) (q (q (w 0x118c234807100ae 0x15d415d829e959f 0x1b9c329869d085e 0x194e36086c70e3a) (w 0xd9413b89011449 0xb643d08799031e 0xa341808317056e 0x11a43ca8a63051e)) (q (w 0x272423180cb14a6 0x1ea44d285190f72 0x299c32988990352 0x3c4052879d136a) (w 0x1e94397876110da 0x294c23487950922 0x1ee44e484630196 0x179c3d48a630a32))))) (q (q (q (q (w 0xe044b64653934a 0x22ac56780f50192 0x1d8403a805b0ca6 0x124403880570e5e) (w 0x118c529846914c6 0x14643dc85e71392 0x16d202bc7a9134a 0x146635486bd0e4a)) (q (w 0x1e62329c7010d89 0x105c4ba46c783ee 0x22ae25784d88e3b 0x2a5a4b6ca1b0dc1) (w 0x214c34d49c98a8a 0x28961c98853885e 0x289234dc7010d35 0x171c3e04a258a5a))) (q (q (w 0x1b1a529c5450a9e 0xee427d80410376 0x1c4c38086850d9e 0x22c2c58587126a) (w 0x2a2c27b4685811e 0xea43428a530d8f 0x1ec44d2846b0f2a 0x1a163de8a3900ae)) (q (w 0x2a4a531c9350f79 0x1c3c5314a678706 0x1ec427b86cd0e22 0x298e02b87b10752) (w 0x294c2a786ff0f81 0x1ef44d287b114c6 0xea40dd84fa8dff 0x21b422280a50562)))) (q (q (q (w 0x1b3c3388ac114ce 0x1c3c38087110d8a 0xd4418386ff0e26 0x243c2e687a10646) (w 0x153c52987b50f82 0x1a1453185450a8e 0x1cc038872f0ec2 0x1ef402b87b1134a)) (q (w 0x12bc43a46859472 0x15c3d887c10d8b 0x179c34284910f4a 0x1c3e2e785c68dff) (w 0x15a436c1a909d9 0x26943d88a53127e 0x1bfe34286ff0b9e 0x105c37f86990d99))) (q (q (w 0x179c02b84910f4a 0x230c21746858d0a 0x1a661d48393076a 0x280237fc3470569) (w 0x26963d2890f882e 0x15ca4abc957085d 0x1ee251cc53104da 0x179c2488685134a)) (q (w 0x1b7430e405780ae 0x179e03780db0c12 0x111a30ec5d50b8d 0x13aa4d2c0270056) (w 0xf6a529c4f71282 0x1c243014a6386f2 0x26e451a8a1e8c07 0x28d60a6848a9373)))))) (q (q (q (q (q (w 0x20a533c17d08c5 0x13342e54a8b8f12 0x11942214a93869e 0x2b3e1c989569583) (w 0x2452568c419141d 0x6a456749158076 0x1bbe3778576959f 0x23161c984191189)) (q (w 0x9dc569c3250539 0x201a56bc2b915ab 0x55c0644ad9860e 0x15b256dc28d0512) (w 0x2b7e2a38add8a46 0x137a570c18106ad 0x12640314ae3895a 0x97410b4ae58936))) (q (q (w 0x1b3e48286ce95cf 0x1152482ca8710b5 0x2ba61d4857b1446 0xd4e1aa807d06a5) (w 0xd560be8181112d 0x8ec0a6888d00c5 0x16b4575c487090a 0x1742a04aed8922)) (q (w 0xcdc1744aef80be 0x18429f4af184ee 0x180c2f9453d8a7a 0x236c370453f80de) (w 0x2bce2b7859b0be7 0x1b2a57ac41f1021 0x2a0e2b686cb9506 0x7ba57bc52d15e5)))) (q (q (q (w 0x173257cc2670376 0x128c22e4afb8986 0x2bfe291881495fb 0x246a580c21305ed) (w 0x15642da491b8952 0x1732582c4a91607 0x8ac17b4b078a8a 0x2c2e4528a1e9613)) (q (w 0x1f220f8c1bb03e1 0x85c17b4b0d81aa 0x2c460d182f6961f 0x287a589c5211029) (w 0x84417b4b158aea 0x914121829c962f 0x176e2ed8004848b 0xee2335c66b00dd))) (q (q (w 0x1b9c35c4b1992c2 0x1ac42ff46e58dca 0x12d42dc45ff80aa 0x93c126829c9637) (w 0x2c7e25185ca963b 0x1ba590c22f042d 0x83417b46038c06 0x2c960bd82f89647)) (q (w 0x122a36cc7110db1 0x1b9c36d45138a26 0x1b9e1ea84108db7 0x9c2593ca850b6d) (w 0x6c427642298452 0x6dc10b4b2984f2 0xac1ce4b2b8366 0x298e1f38a62873b))))) (q (q (q (q (w 0xe620dcc0290371 0xec0eb43998056 0x76601d81d883af 0x9c20c8c08d0321) (w 0xe407d4271811e 0x3e601c80f881f7 0x3d207bc03901ed 0xf444940f58072)) (q (w 0x90610d82409127 0x9d2022c0370089 0x23c1394275811e 0x32601380c884e7) (w 0x11a20ac0910829 0xac1cd4047806e 0xec601e83b08737 0x104a1d9c03d0765))) (q (q (w 0xac4b840918122 0x104e01e89388057 0x2d2114c08f0451 0x7402140b5803e) (w 0x73601981cc8087 0x36a0e7c033039d 0xc406f40db8062 0x6c601081b081bf)) (q (w 0x37200fc01f016d 0x151c49f40b78062 0x2166019885881bb 0x25e2443c031110d) (w 0x177c00249398a5a 0x17862f080048bbf 0x152002c5e30009 0x17ec02a45e38bfa)))) (q (q (q (w 0x15630080548bf7 0x1ba2fec60900dd 0x183c051406f8c16 0x5b6317816c8147) (w 0xdd2140c6510501 0x19f41ba46018cfe 0x182634a842886eb 0x15da214c6930851)) (q (w 0x1bc42bb460b8de6 0x18be37a85768c1f 0x1aa22bbc6f70aed 0x1af435746518d7a) (w 0x180635e86008cfb 0x199a313c67b0c4d 0x19ec05146678cf6 0x5b633d816c8147))) (q (q (w 0x1ab2331c7110cc5 0x1c441ba467b8e22 0x19fe38886ee86eb 0x185a307c7010c1d) (w 0x1c2432446178e12 0x18ce38586328c93 0x1a32325c70b0c95 0x1c2c214468d8e16)) (q (w 0x17d637c85f48853 0x186a309c6f90c25 0x1be431a461b8df2 0x177e37c85de8c6b) (w 0x178a2f0c6dd0bc1 0x1b742fe45e38dba 0x1be358806e8bfb 0x152002c66d0009))))))) (q (q (q (q (q (q (w 0xe400c40558cda 0x1ee03d80188073 0x62336c7290031 0xdc00c402d805a) (w 0xee01d8018806f 0x6201ec03d0031 0x1e400c407780ee 0x1a4e3af801880f3)) (q (w 0x6234ac7610031 0x1dc400c46a98efa 0x1abe3b480188d5b 0x62358c7810031) (w 0x1e1400c46bd8eca 0x1bbe3c880188dbb 0x62378c7890031 0x1db400c46f38f1a))) (q (q (w 0x1bde3ba80188deb 0x20a00cc7790031 0x3c041400d801a 0x460088082801f) (w 0x10e042802f0085 0x11a022c0250089 0x9441144047804a 0x6e00d866c8107)) (q (w 0xda016c72b0059 0x1cb43494037804a 0x94639786948453 0x1ab2336c7470d51) (w 0x1cd435746938e76 0x1aa63a586b08d2b 0x1b72356c7330d79 0x1d6c37746af8e9e)))) (q (q (q (w 0x1af63a986f08d63 0x1bd236ec7570de5 0x1cfc37b46ef8e6e 0x663a180188de3) (w 0x13b2379c5ed09b9 0x24041b146f5835e 0xc9415c81c3053a 0xb0c1b446f784ee)) (q (w 0xae41b146f9831e 0x8dc0dc4701864a 0x2fc384c28d0516 0x3c4157470b8026) (w 0x11140ac84408e23 0xb0c15c87c48e53 0x1f6415d87c28e57 0x22c023472b8e56))) (q (q (w 0x1cb60d08288808f 0x135a397c17f01ed 0x133a39dc07b00ee 0xa32267c4d300fe) (w 0x135a269c029004e 0x103c2b5873f80fa 0x20e44e087fc8e87 0x1041dc47478fd6)) (q (w 0x1d3e19b85b88e97 0x13aa3abc94f0fd9 0x5ec09a475f8a52 0x1d962a385068ec3) (w 0x13ac3b4c529107d 0x1dc619585b88edb 0x278c3e147578eae 0x1de60bf80f88eeb))))) (q (q (q (q (w 0x11823becadf0f9d 0x1fda3c0c03d0072 0x35422a47858a52 0x132c26680108f13) (w 0x826104851c8f1b 0x20c23c8c2770539 0x20724b8c827094a 0x25c44bcc4a9095e)) (q (w 0x2cb620f845092e3 0x2cbe40884a5101d 0x1c7a598c395085d 0x2cd63a78b338cfe) (w 0x1bda59bc61b0c0d 0x3c3364b3984de 0x19b63d68011001a 0x1ff23d6c08709bd))) (q (q (w 0x47c4354b3b864a 0x11ac16a8592967b 0x2d0619b829e967f 0x13625a1c5ef0e4d) (w 0x56c24e4b459466 0x29262a78a48968f 0x15c25a4c93b085d 0x47442b4b4b84de)) (q (w 0x1be25a6c427084a 0x3ac15746f984de 0x2d461378362969f 0x6fe0e081bf10ad) (w 0x117a0e0c4250cfd 0x2d562338b5381d6 0x17e25abc547142d 0x163a5acc7af0efe)))) (q (q (q (w 0x148455b4b5b88ca 0x128c0658896956f 0x106c20e85d696bb 0x10b621684ee96bf) (w 0xe6403183791469 0x12444d2844707e6 0x29c3b04a358476 0x55c031888d0916)) (q (w 0x8ec4d28aed146a 0x269624885ad0b52 0x16aa51ac40714c5 0x2bac2d44aed90c2) (w 0x14bc2b64aeb8b5a 0x2d8e02083ba96c3 0x2d96008800d0075 0x1f0a5b3c18d09b5))) (q (q (w 0x105c2284b6981aa 0x2db61c984f296d7 0xa7c58e8b37016d 0x106c1c4842e966f) (w 0x17dc1ca84368713 0x45c1744b6f8c06 0x2240f34b718602 0x105c4134b73810a)) (q (w 0x233e06588ce96eb 0x181c2ef83890bed 0x12bc52b43898c06 0x2dde2578b6a94af) (w 0x4125bcc393076d 0x12cc26c4b7b8166 0x2d4e2348b5296fb 0x11425bfc62d0245)))))) (q (q (q (q (q (w 0x1f2a5c0c4230136 0x20d25c1c46508d6 0x27c06d4b858ab2 0x136a5c3c455089e) (w 0x3c35e4b898d86 0x2e3600786949717 0x48a5c7c46b0b25 0x1204dc1650136)) (q (w 0xf1c34880550eba 0x5962a7881280ab 0x21a23aec30713e9 0x9dc5a048698386) (w 0x1bd629b86f49683 0xab25c8c0430771 0x5ec2454b9383aa 0x2e5e08d8476972b))) (q (q (w 0x12125ccc5250ad9 0xddc1cc4b95972a 0x2e76298856e9737 0x29b25cfc5a30909) (w 0x113a536c0eb08d2 0x251c3404ba1882e 0x2e96210844e9747 0x15741d38aa5125d)) (q (w 0x2e9e2488442954b 0x2da5d4c4670885 0xe845d24bab812a 0x2ebe1f2856c975b) (w 0x2ec626c816309c1 0x1afa5d9cba30769 0xca442b4bb58bde 0x17d42fd4bb7864e)))) (q (q (q (w 0xde41f383989773 0x2ef60e187909777 0xb0c5dfc18f06cd 0x2f0e53985989783) (w 0x16da5e2c51f0b5d 0xc42294bc78a92 0x155c2db4bc9806a 0x2242b84bcb8672)) (q (w 0x2f3e43d860a979b 0x16d4506854f1065 0x2f4e51e893e97a3 0x1c6234fc69f0c5d) (w 0x87410246678cce 0x106423b4205832a 0x2f5e1c1844097ab 0x102e230840b0825))) (q (q (w 0x2f6600780110071 0xe8621083a108a5 0x2f6e14f824b0541 0x1b425eec17701e9) (w 0x14b44b64bdf8a9e 0x119422e4bdf97be 0x17fc31b81b097c3 0x2f8e16782ac8bff)) (q (w 0x13aa5f2c34f01ed 0xd1c17b4bcf979e 0x2941a280f697cf 0x2fa6167889d055a) (w 0x13aa5f5c9070dc1 0x96c5904bd797ae 0x15f25f6c2f905fa 0x2fc62b68bef916e))))) (q (q (q (q (w 0xbfa5f9c3071671 0x19525fac2f9045a 0xc7c0314bf78cfe 0xeb442b4bf9863a) (w 0xd741514bfb8756 0x189c32e81e50206 0x26a435386ab0c8a 0x70c06a83a90082)) (q (w 0x24f649e83b88d57 0x114c5feca1909f5 0x3006180828e97ff 0x1682601c0c50515) (w 0x1d5a29bc537061a 0x5d40c845a1895e 0x2ed65da836482eb 0x122a602c17906a1))) (q (q (w 0x1bb43864c07880e 0xe541c6886a9813 0x2f0e5e184d89817 0x303638b86c3132d) (w 0x1c5c607c6c31385 0x14b4609c5991823 0x1a863508986982b 0x64260bc93b09b5)) (q (w 0x306608a811102e2 0x15ca380c26f0e01 0xb742c94c1b9566 0x64260fc469183b) (w 0x3a608a811101d2 0x6c246cc8d90ce1 0x2d7e5af8c218c62 0x28f430784ef146e)))) (q (q (q (w 0x241439085310ca6 0x118a611c39310b6 0x23fc4f84c258762 0x27c60c783650ce6) (w 0x309e06581830215 0xa72614c57f0d79 0x63c3564c2b8662 0x30be2488446985b)) (q (w 0x15ba618c3070b35 0x136a58ec26b163a 0x12cc2da4c33830e 0x52450145558aaa) (w 0xd940a28a02986b 0x51c1b14145986a 0xcec58d4c3586ce 0x239e473857c8677))) (q (q (w 0x114258dc6ed0df5 0x19741504c3781b2 0x25de4bb859c9873 0x19a261dc36f0789) (w 0x288c22946698bc6 0xcfc068829e9447 0xa7c0b485b8987b 0x129450f433f867e)) (q (w 0x5c60b880fa987f 0x3106108834905fd 0x13da621c26306b1 0x2ee40214c4587fe) (w 0x311e10882fe9773 0x10c2624c72112a1 0x4346164c4b8832 0xa3c18083650306))))))))) (q (q (q (q (q (q (q (q (w 0x2c00480070052 0xa7c0658027004a 0x27d43564c2d8e6e 0xa3414782db0602) (w 0x303c33b4c4d8ea6 0xa414682db0d5a 0x9c0058009000e 0x19cc47f8c29185a)) (q (w 0x2c0048007185a 0x1c1c2be8c4c981f 0x303c32b865d0ce6 0x2c00480070052) (w 0xadc269465d804e 0x1ab232ec65d181f 0xb6c614c6950df2 0x17bc2be875305b2))) (q (q (w 0x303c389871911fe 0xa41478301051a 0x1c0058009004e 0xa3c18b86dd145e) (w 0xa432e83250d26 0x9c0058009000e 0xe34217465d8e6e 0xa4600859c985b)) (q (w 0xc046144c4d804e 0xa3414782d905b6 0x23fc2f7857d0ea6 0xa462687130e32) (w 0x2c0048c0f004e 0xc5c1474753800e 0x313e01380291853 0x1a4c62787530db9)))) (q (q (q (w 0x2c39b865d04ee 0xd9232ec0070012 0x2a6c33b475391b2 0xc04607818f06ca) (w 0xa3416d86ad051e 0x2400380270052 0x128c33c4a9b8016 0x1d6c0c785cb06d2)) (q (w 0x9bc54d83230662 0x162c18086950d5a 0xa3414782d905b6 0x2c00480070052) (w 0x19746078737004e 0x1bf446d8c4c8cbb 0x197435e86dd0b06 0x1cdc1928693189e))) (q (q (w 0x19e6003800b0012 0x1d6e0138029051d 0x7bc06581bb0545 0x1cd439982d70216) (w 0x99c1378183031e 0x1d6c180836306ca 0x1bec38388670bde 0x9c01280290b06)) (q (w 0x1af433c8737181e 0x2c00480070cba 0x9c0148c00804b 0x9ec20e867e804f) (w 0x92c12183628053 0x19e612f81d68cbb 0x9c239ac3470b99 0xaac231473784aa))))) (q (q (q (q (w 0x158426385cc8eb7 0x30061d48bfe9537 0x313620f84a508a1 0x16e2627c323055d) (w 0x32c6274c518972 0x314e25c8450989f 0x16da62ac38709dd 0x107c6294c578ab2)) (q (w 0x316607982b498a7 0x257a62dc30f0b39 0xca40b64c5d8832 0x12944c3411d823a) (w 0x19ac1a0416d883e 0x107c252844e8653 0x19ae0bb80f68683 0x161438385ef13ad))) (q (q (w 0xb3c35e82cb0d2a 0x303c0058009000e 0x63c2698025004e 0x1c1668732800f) (w 0x402003c02509a6 0xffc228400981aa 0x306c33a400b88a6 0x1ab434a826f1782)) (q (w 0x2412012c2db05b2 0x23ac34986a90a9e 0xcc4012828b0296 0x1dc03c86b106b2) (w 0x944430831f0a3e 0xe401d889d0dde 0xb640dc4025800e 0x564013c28b051e)))) (q (q (q (w 0x942e785ad09a7 0x944430831f0a76 0xaf45f84025800e 0x4040688b6e8e67) (w 0x1bc40c789a70aa6 0x2b406080c70d5a 0x13b42a881a9051e 0xb4114801b0d52)) (q (w 0x2304483831f027a 0x17bc38286250dfa 0x147c15e857d0e0e 0x9435e825110c2) (w 0x30435649a7800e 0x2fc615b82c70516 0xb341378bc10d59 0xad415886950646))) (q (q (w 0x1c01d80391192 0x1bbc4d387328d2b 0x9435e851f0d2a 0x2fc42c287070bde) (w 0x1af41288861063e 0x4da012c007004a 0x8ac10a4695829e 0x269e0a681348e67)) (q (w 0x1e024f8c2c713e1 0x8cc1384bf188ca 0x306e1f383d8981f 0x15ea5f8c00717e1) (w 0x31c2214b1b9636 0x25a64b489b098bf 0x372630c3f30731 0x151c2b6486590ca)))))) (q (q (q (q (q (w 0x56c0a782fa98c7 0x1816003860485f7 0x18a430c00710c1 0x1c4484063800e) (w 0x21c600388709123 0x2b9256dc00715b5 0x1c01e4ae5800e 0x1e060038780807b)) (q (w 0x1ea01dc0070075 0x1c01c407b800e 0x1de00380768073 0x1e239dc0070e75) (w 0x1c5b24079800e 0x2bae0038aea96cb 0x2f62576c00715d9 0x1c5fc4bd9800e))) (q (q (w 0x2e961b68ba4800f 0x20025fcc26d0bf1 0x1f3a5dec81f177a 0xa7414f81c301aa) (w 0x1cbc15a4c65977a 0x5f407b4c678b96 0x4400686ac98d3 0x121a635c795001e)) (q (w 0x31c09b4c07980e 0x22244d84c6d817e 0x9e42ef4c6f8afa 0x842794c718052) (w 0x4437744f38046 0x31ce3ce800f001a 0x16b263ac5350721 0x48263bc861063e)))) (q (q (q (w 0x56c0314c798c5a 0x11942204c7b87ea 0x15f445b856e98fb 0x19f43924c7f84de) (w 0x320e2b185cc9903 0x18a642c23b00c5 0xa24643c313062a 0xa240ab8c849913)) (q (w 0x540644c85851a 0xac433c82ae9917 0x323e2908506991b 0x1fb2648c31705ed) (w 0x3142214c93860e 0x325e0b38ae8992b 0x3142140c5e10501 0x3182599c41f1666))) (q (q (w 0xb642804c6186f6 0x326e2c9858f1933 0x13aa64ec37b0731 0x327e1c9856d17d6) (w 0x16f2650c1330915 0xcc415d818f13ba 0x3c4072879d0f2a 0x1ea422e84610946)) (q (w 0x19b23cec39f0752 0x16d425184a910fa 0x220c3918aaf0f42 0x944527879d124e) (w 0x138c3e083010f62 0x1ed42e785af09ca 0x147c29685210f7a 0x1a14039807100ea))))) (q (q (q (q (w 0x6a44db479d9936 0x153c2e787c08f6b 0x26de4be8c9f0f7a 0x1e7664d879d0f62) (w 0x117a4eec18f1545 0x32742204c9b89aa 0x16c342879d0f4a 0x328e64e84468f3b)) (q (w 0x293c5578acb13d1 0x1f043d080ad0f32 0x173c18b828d03f2 0x16a42d7858b0b0e) (w 0x2b1c28f81a90f7a 0x23c04584eb09de 0x11943d289b50d0a 0x293c557408f8f3a))) (q (q (w 0x173c18b87c10f42 0x14b43de85a90b5e 0x1f023ccc6850a3e 0x327c2a2854f1332) (w 0x22ec3618799136e 0x1e5404786c10d92 0x1e7423287a508d2 0x2f4c390408f8f62)) (q (w 0x293c2578a510f2b 0x1ea43d885cf0f82 0xea44934799811e 0x293c5578721147a) (w 0x1e8404787a90f62 0x1a143cc85ad062e 0x42c651846c8f43 0x134424580a9014e)))) (q (q (q (w 0x1c3c2e48351059e 0x138c01287a10f82 0x143c286831709ca 0x1e642d485ad0a82) (w 0x1c402c807500b6 0x1a14046808b00e6 0x25f202cc08f0f3a 0x1643de80718a5a)) (q (w 0x1394271825080b3 0x1ce22389a1017e 0x16c64e80590f4a 0x214a02cc79d0d0a) (w 0x14b44bd408b8a46 0x23e05f8446811b 0x143602c898d0f71 0x11ba039c0730881))) (q (q (w 0x3946124685818a 0x1e7609982fc8f33 0x14343de805700e5 0x15ea02bc05b193a) (w 0x2b4501405b915a 0x886110836280e7 0x15c3d2890f0f51 0x27d2286c0590f72)) (q (w 0x1e6412847a1858e 0xd8423884e509c6 0x143402b805900ea 0xd861bf83b084a3) (w 0x22641b0825108b9 0x1d42bd86fd120e 0x1643dc80570f4a 0x2b6a02bc4a30a1a))))))) (q (q (q (q (q (q (w 0x293203ac28d014a 0x15e02c87b900ae 0x262202cc52113e5 0xc5c5e242518a42) (w 0x1e661eb84848a1b 0x15b23d2c33110f1 0xb0c4a147a98802 0x157c2db47b18082)) (q (w 0x12fc22847b98666 0x22741ac47bd81a6 0x14cc136856e8f83 0x214e1358bf88a67) (w 0x261a456c0ad1475 0x289a4a1c41f0972 0x12bc198818f11da 0x26664a48c4892f7))) (q (q (w 0x253a4d0c37d0761 0x2c9c50b49b58952 0x1b3c27c49b78a92 0x27a619881c30d9f) (w 0x15f2513c5310bed 0x6740dc4a4f858a 0x26ec3da84ec94a3 0xcd42dc47b58a52)) (q (w 0xaba4ddc4b5066b 0xe544af4acb859a 0x2d8c2748572964f 0x190c4868ab303ce) (w 0x9bc26f86b70d72 0x79e02082c3031e 0x27ca5e2ca3f0b79 0x31262908bf98352)))) (q (q (q (w 0x157c2db824b09f1 0x32960c984ec9947 0x63c1638aa10b09 0x329e28085909543) (w 0x32a61628bef13c5 0xab24efc32513bd 0x241c2754cab83a2 0x32be06588b2995b)) (q (w 0xc4229fc53f0085 0xc5c2d743118cd2 0x32c60cf81b88cd3 0x1b52512c4171449) (w 0xb5c1464c399872 0x24ba65ac0c51967 0xc1c3804cb78966 0x1d40098c8c8e03))) (q (q (w 0xb341584cb995b6 0xd1c1564cbb81d6 0x32fe25484d8997b 0x1e421afc35f09bd) (w 0x3c5b24cc1866e 0x245602b891496cb 0x1aa2335c0a90cd5 0x15c007800d0022)) (q (w 0x2f760548bdc9987 0x2682399c19f0e65 0x1d245ac49a1880a 0x33162a38aa896b3) (w 0x2fea0dfc033037d 0xae43554bfb806a 0x159404085668d57 0x15c0a580628acb))))) (q (q (q (q (w 0x1e9615d87a48acf 0x9845b2c05716c9 0x33260d488f4998f 0x1b72665c25503ed) (w 0x15c0078011001a 0x333e4438450999b 0x1722668c2630ad1 0x15842e34cd38ac6)) (q (w 0xd346694cd58996 0xbfc0d181d699a7 0x74c1564cd785a6 0x15c0068bd899b3) (w 0xaec192875c97b3 0x3376054813499b7 0x4d266fc05d0941 0x33862468485029e))) (q (q (w 0xf6a671c17d06a1 0x15644f443db87d2 0x339e0fd850899cb 0x1662070c0e100ed) (w 0x7240d84c0d981a 0x5e42434ce98386 0x33b609582fc99d7 0x3372675c18119d5)) (q (w 0x10645004cdd82ee 0x33c600a80f699df 0x28a679c0f10569 0x17742ed80b10232) (w 0x37450c84548147 0x1c8c52b40b18752 0x31dc2d441199106 0x1c5764a1980ae)))) (q (q (q (w 0x295e02b8495092e 0x31de272825b0429 0xc944c7c2bd131d 0x31de63b851c99eb) (w 0x3c00680110d25 0x9b45ce4cf780ae 0x340088024973b 0xcc42de4cf980ae)) (q (w 0x33f6247848a99f7 0x153c5e2cbc51245 0xdb463885fa99ff 0x13ec14e852f0a62) (w 0x226c43384ed09de 0x78c320863f120e 0x300c14488190352 0x1eec3c587550386))) (q (q (w 0xb6c1b18301186a 0x78e1378bc10faa 0x2c9231fcbb308a5 0x29407a46418302) (w 0x1fe25d9c45f164b 0x53c66e4d018af6 0x123445984851a07 0x2e32683c4091a0b)) (q (w 0x12225c6c0570022 0xbc4031887107a2 0x342602b831b0632 0x18c43883cf0909) (w 0x8e41484d0b80ae 0x56c1904d0d8476 0x321a688c2371a1f 0x116c3bc4c8780ae)))))) (q (q (q (q (q (w 0xfcc1fa844688b7 0x345666382b49a27 0x14a44be4d178b92 0x131c2648a8a9a33) (w 0x445c54a8b80ae 0x8e41474b8b80ae 0x15c00385ab1a37 0x5560aa84429a3b)) (q (w 0x119c2224d1f818a 0x124c24780629a43 0x107442c449380ae 0x5e434a4d238836) (w 0x181234ac2fd05ee 0x15c430460580ae 0x18e02b806290c3 0x112449c0571125))) (q (q (w 0x15c448404580ae 0x21c602b88709123 0x1e32572c05715c9 0x15c008478d80ae) (w 0x3602b800c8023 0x2692007c057001d 0x15c57549a580ae 0x2bb602b8aec95d7)) (q (w 0x3222003c057000d 0x15c6424c8980ae 0x15e02b8c7a990b 0x5e418c820b05ed) (w 0x30aa63dc13700c6 0x6f615c8279037a 0xa3a110c2270441 0x17e252fc28914be)))) (q (q (q (w 0xc640314d25877e 0x4da694c31b1a4f 0x34ae17b82fd0696 0x34b617e8179026d) (w 0x2f02697c1b30511 0x14844104d3184de 0x15642f489d89a67 0xc2c184886a8bd3)) (q (w 0xbb4175827d04fe 0xe4c5a48a1085d7 0x16a424c80068613 0xb1c3e8430b8b56) (w 0xb1c15e87c49693 0x34de1658c849a6b 0x256269cc3191645 0xf440314d3b8a02))) (q (q (w 0x34f624384850256 0x15ea69fc4191475 0x1472511c4171446 0x246426e4a1d943a) (w 0x35063c684629233 0x6e26a1c34d0559 0x351656d80c900ba 0x9c26a3c2cb19b1)) (q (w 0x8c60fb81f50462 0x236618388d90eb9 0x172a47dc8fb1a61 0x25406f4d498baa) (w 0x34007801881bf 0x9bc5794d4b8022 0x339e67382f69a9b 0x2dea6a7c0f108c5))))) (q (q (q (q (w 0x98c00741898312 0x1ac25bdc40f0302 0x98c6a8c00d0022 0x1f5a6a9c181081e) (w 0x10c26aac4a31462 0x2dec6a94c17982e 0x31661a78c5896f7 0x354e6a784cb0019)) (q (w 0x350600883af1a81 0x354e6a784cd1aa5 0x11026abc1a71641 0x426acc447020e) (w 0xba26adc34d069e 0x8b410b46678cce 0x35760bd82ff0c82 0x161445bc8b71695))) (q (q (w 0x13342658b649abf 0x358e0a681389ac3 0x2cf25a8c2c516a1 0x2fbc2b94b3d8236) (w 0x34860628d2097df 0x2ee60c6818f1771 0x1c6b2c1b70521 0x31422183f115ca)) (q (w 0x32526b3c4671a42 0x3bc2314d6988ce 0x301c531848a81df 0x35460078d509ad7) (w 0x3ee0bb80a901f5 0x35b60be817705fd 0xa72676cc8719d9 0xc6c0314d6f90b2)))) (q (q (q (w 0x12141e58c9c9ae3 0x26c44104d73898e 0xa3c16b80c89aeb 0x5c1cd4d778512) (w 0x35ee49684ea9af3 0xe626bec4af1045 0x22c40b4d7f8796 0x1df43e84d819076)) (q (w 0x20dc08c80dc8efb 0x360e4228825107a 0x1f3c3108b431a61 0x20e440f87e31066) (w 0x361e257881e9b0b 0x362642284af1049 0x362e00b8d7f0909 0x20e43b68beb15bd))) (q (q (w 0xb641444d8d907e 0x35ee6bd8bd09b1f 0x34ba6c8c52d1b1a 0x36446c14d9385b2) (w 0x362c25184c109ca 0xbc42d78d730706 0x35fc42e4d73980e 0x2e1441d4d7f802e)) (q (w 0x15ec444876c970b 0x1d7a6c5c843108a 0x20d44208c57125a 0x105c3ff492d9076) (w 0x1b2c56f4d919002 0x249441c4d9581ba 0x52c09a4925904e 0x1fc04083569b2f)))))))) (q (q (q (q (q (q (q (w 0x12226b9cd731afe 0x210a6bfc18102f2 0x22ec38185b90afa 0x210a6ccc6c110f6) (w 0x153c6c3492d925a 0x1f726cdc5b90b6e 0x20543f7881319ca 0x367e69a857c9b3b)) (q (w 0x368629685211079 0x368e1a4834b001d 0x369609a805f0731 0x1f400b80131ad6) (w 0x3540584da789ca 0x20943ea87fb0163 0x3a6d4c83d106e 0x369e6b98ceb1b4e))) (q (q (w 0x1db2477c8ef1b3d 0x367c6cc86fb11da 0x23bc422476d9a6a 0xb5c281476d8eda) (w 0xe0c496876d1806 0x3c1a183490646 0x298c24284a319d6 0x35ac17885af1ae6)) (q (w 0x1402281cda71af2 0x35ac17885031b26 0xc82281c4e51b4e 0x30c23b6c05f00c2) (w 0x105c6c0485190a2 0x23be40b88411046 0x20fa496c0a71b2d 0x26044204d739362)))) (q (q (q (w 0x23fc46d857b1076 0x362c2dc87210e3e 0x206c03888449af3 0x362e1bd80789b03) (w 0xe6a6cbc1c310dd 0xdec1cd4d998022 0x369e3c0873a9b3f 0xa2a6d5cbbb0909)) (q (w 0x31bc4044dad85ae 0x279c03c4c6f900e 0x346d24daf86f6 0x36ac2638daf0022) (w 0x36962818d6b02f2 0x36be41e8559106d 0x36c60408a630909 0x140423282d30b25))) (q (q (w 0x2042e884d709fe 0x33ac1ab83531b62 0xf26d2cda51b3e 0x36ce0788db1875e) (w 0x1304008800d0f01 0x36366c688449b6b 0x1f4a6aacd551085 0x23fc2f7858513ea)) (q (w 0x35542dc87210e4e 0x135c23382b1056e 0xd5c1a9808104be 0x2eec24284a30b86) (w 0x5345d38cdd0b0e 0x35ac2d48301125a 0x33ac1918da50b5e 0xde403d43539b3e))))) (q (q (q (q (w 0xe0c6bc49f594c6 0x1cea5d3c4a30646 0xd1c5d3837b17e2 0x217400884e6974f) (w 0x362c1ac4cdd8692 0x16bc6758ba719ba 0x4cc4fa848505e2 0x367c1a985031ad6)) (q (w 0x27d60db8d8e86a7 0xac25d3c08106a1 0x151c5534cdd80ea 0x209c41c83a9082e) (w 0x2ef43ef4d55907e 0x153c4024bbd8fe2 0x117c6d9845c9af3 0x11742348bdc9b3f))) (q (q (w 0x2a6441c4da588c6 0x32826d9c83f108a 0x315a6dbc00d080e 0x259435e4a3f947e) (w 0x31da6dcc6b10946 0x31da6ddc2630412 0x2f7c41a4dbd80c2 0x36ea6dfc8431082)) (q (w 0xe626ddc3531776 0x36ac2e28bbb1b7a 0x33ac6dd885f0022 0x36ec675835706a6) (w 0x36e60068db89b77 0x36f628e82f50915 0x362c6de840f1b31 0xe746bf8ca1090a)))) (q (q (q (w 0xe766dd83530a06 0x98c6bfcbbb1b79 0x35fa6c5cdbb06a6 0x36ec6d583530b8a) (w 0x24fc5f88d4a9aff 0x330c2df8721147a 0x103c5bd80111b72 0xc8c5dd8dbd0a8a)) (q (w 0x140c6758db70946 0x36ec6d58d8b06a6 0xa3a1a9cd7f073a 0x5e409a439d990e) (w 0x279c281c48d029e 0x2dee1f883988b7f 0xd4c6bfc3f11939 0x362e055807686a7))) (q (q (w 0xa326ccc17d02f2 0xb1c47d4db7859a 0x36e613185c691f7 0x20f441280dd106d) (w 0x200406a87c69b77 0x3706165828c9b7b 0x370e0ac815b051d 0x3226e2cc571025)) (q (w 0x371e1478289059a 0x206a6e4c25503dd 0x20926e2c8151b8a 0x140a6e5c819082e) (w 0x21a2281c01507ae 0x130c22e48698582 0x131c2b086e69b9b 0x373444985c69b9f)))))) (q (q (q (q (q (w 0x3c6da4dd18986 0x362e2728d8a9b6b 0x20826e9c4c117b1 0x131c0084dd5895e) (w 0x374c2304dd78692 0x15244194dd397c2 0x260456c4dd98a9e 0x3409a4ddb8b3a)) (q (w 0x377e19588069bbb 0x12126f0c32b1015 0x378e5dd839907e2 0x45438581710221) (w 0x202c19b87fa8223 0x1c2e0bd892c82e3 0x2f626f2c3370fdd 0xabc156803903aa))) (q (q (w 0x1214385848a9bcf 0x37ae19887ec9bd3 0xa226f6c5d50b91 0x4bc03b4def836e) (w 0x15ae03e856a9be3 0x8226f9c52d17ad 0x20410a4df58ac6 0x2f7c6a84df78a3a)) (q (w 0x1fd26fccccd1986 0x1c226fdc8050e9e 0x29401c4dfd85be 0x16ba700c4e51bff) (w 0x38161e88e03800e 0x1fe2703c2770cfd 0xc943f74e0984ee 0x20d45f987f89c17)))) (q (q (q (w 0x203a706c8090fce 0x1fd2707c813130e 0xc945de4e119562 0x1fc25dec8010fe2) (w 0x230c1da4e119c22 0x1f72461c3a91426 0x1f3a37cc7c90df2 0xa22709c81f143e)) (q (w 0x12bc4004e158596 0x2dd65ba881a9c2f 0x210a70cc1770911 0x5fc70c4d7d9afa) (w 0x386e19588049c33 0x1ba259dcb3b1019 0x2a401c4e1d8d12 0x38862ac8e1a9c3f))) (q (q (w 0x388e5b28bd90565 0x38862dc8e211bbd 0x373457d840d0761 0x2b5e0e18ad69c4b) (w 0x322713c54f155d 0x38a6147828905b6 0x20143ff88c31001 0x38ae19287f49187)) (q (w 0x1f1c3f680b1100d 0x1c22716c8051002 0xb3c1468e2f8342 0xb646f4828a9c63) (w 0xe6428083f10eda 0x16a2719c4ff1776 0x13fc2e789a50056 0x2ce43f2402b9c66))))) (q (q (q (q (w 0x24b259cc7f71066 0x37a46b58a6300fe 0x35566aa881a9c67 0x1fa43fd854f13d1) (w 0x1dc6fc4e35906e 0x110a71bc07900f6 0x85428e4e399bd2 0x4c6fb89e6842b)) (q (w 0x2e543a1876109ae 0x38e423284850916 0xe6402f806107e2 0x13fc1cd802b1776) (w 0x1cfe040873e8057 0x238c1678e191bcd 0x18fe1d4863e9bcf 0x1f7c4108ce50fe1))) (q (q (w 0x27843af4ce5903e 0x21ec38a860c8ebf 0x36a46d0830117ae 0x19a427281a705ee) (w 0x1a8c4838df293c3 0x6437783a90f12 0x278436e86a90d5a 0x19a471284c71bce)) (q (w 0x128c22180bf192a 0x36346d08d7a8d5b 0x128c5dd86ad09ca 0xe6c33483531bc6) (w 0x278627f83830056 0xec46f38bdd08c1 0x278439d4bd78982 0x378c67e86ad17ae)))) (q (q (q (w 0x13fc1a98bbb0732 0x110c05f8c950056 0x14b452946ad8736 0x330c2e483a90a8a) (w 0x1b7403d80190e76 0x32845ca81a100f2 0x16345dd8de3051a 0x1ab421e84650b0e)) (q (w 0xd4c1c1866909fe 0xe722c6c39b0056 0x124c356cc871612 0xe6c2c683f1087e) (w 0xbfa015c02b06a6 0x275c3f243538426 0x1cee19887f48b1b 0x23a24ebc8391b0a))) (q (q (w 0x16ba474ca0d0a92 0xcc43fb49e18632 0x20ec3af884094a7 0x2b262418ac89613) (w 0x37645ebc119127d 0x33f6419883f1042 0x33ea6bdc52111d1 0x1fdc6ec8571150a)) (q (w 0x253c3fb4d85907e 0x212615e88489b1b 0x349a6c6ca0d1b19 0x327a693c5af072e) (w 0x38842da4de78a92 0x20f46f388189be7 0x374e2328dd29bcf 0x1fa26f3cda11bcd))))))) (q (q (q (q (q (q (w 0x11ac64a4df7942e 0x269c02e80269c33 0xaa710c135125a 0x28c43ea402b86f6) (w 0x365c4428ad69c77 0x1fac41f87fd101a 0x6dc14648859072 0x1f740e187ee9c7b)) (q (w 0x39066438e289c7f 0x1f7c40f8a430fe1 0x39161958b3a9c87 0x1ada723c0071b8d) (w 0x4c42464e498ca6 0x38745b14e4b8022 0xbf412d82169c3b 0x18466f4e4d85f2))) (q (q (w 0x393e1e9807a99bf 0x111a728cbf50925 0x3092342c4410d0a 0x118a612c01117b2) (w 0x345c54e539342 0x56c1f484a09717 0x2fd417c848d0926 0x29a272ac13310fa)) (q (w 0xf3c0314e57873e 0x396624384850256 0x375272dc493088d 0x22ec4768d8718ae) (w 0xd141a1800e9bab 0x397e1d488249cbb 0x121a727ce4f10b9 0x37642db4e618926)))) (q (q (q (w 0x16d42a7873a9cc7 0x58c081473b8b72 0x31c72d416382d2 0x2e462fa8b909cb7) (w 0x3532071c0e30071 0xb1c3e14d4d860e 0x236c3da4e65858a 0xff461d47b5920e)) (q (w 0xe5429a84ea9ccf 0x32c61158cb09cd3 0x34f2735c3d107ed 0xcc27d4e6d90e2) (w 0x8340314e6f806a 0x39ce04384e09ce3 0xbe417b812b1ce1 0x39c469c8d709ce3))) (q (q (w 0x2e360068b8c9ae3 0x39d6043808906cd 0x1dc273bc4931a79 0x8440064b439686) (w 0x395446f82ff098a 0x33b40314e798266 0x39ee470869299db 0x2dfa73ec0430775)) (q (w 0xbb417385fd0286 0x65427c85b30abe 0x15d420e8b5f0326 0x39fe1898dee96ff) (w 0xee2740c1d316c9 0x3a0e04287a70752 0x198c2778b7f085d 0x1c7c329869b147a))))) (q (q (q (q (w 0x3225bfc5b70e42 0x81c17b4e858026 0x3a2601583f69d0f 0x321a745c25b05f1) (w 0x107405a4e8d87a2 0x3a465ef88249d1f 0x1f1a749cbdf1031 0x54c1454e279c4e)) (q (w 0xa442c4e9582a2 0x3a6673f84929d2f 0x2b6a74dcd0d0925 0x279c1bf84e70342) (w 0x286274ec2cb08ba 0xc8c6484a5794ae 0x36b406088609d3f 0x2abc70b4ea18b5e))) (q (q (w 0x4ac2898cec9c2f 0x33b636c8c8e8a27 0x2576557895d0fd9 0x8ce11b823303dd) (w 0x16aa751c13300f5 0x1e72752c4951a52 0x18142d64ea7841a 0x111a754c861092e)) (q (w 0x1c1f983eb1bd2 0x12442d685a9062e 0x154c5d888549d57 0x13e4121856e9763) (w 0x90e4418ab30aa6 0x31aa756c0e50071 0x1bc2757c4a31462 0xd2c6d18011001a)))) (q (q (q (w 0x209447088009d63 0x3ad626185c69d67 0x1e7272dc05d1cb5 0x111a55ec133157a) (w 0x139403c4eb7925a 0x5e4729848c9d73 0x376a75dc4c302fa 0x376e2bd86fd11b6)) (q (w 0x27ea75ec34d0b91 0x203a4fdcddd0022 0x3afe4098ddd927e 0x3b0627d829b0dd9) (w 0x1cd2728c47f1ca1 0x36ac3424ec38a8a 0x3a0e74187ae9b57 0x24b275bceb7090d))) (q (q (w 0x3b16243844702f2 0x1da763c14d0641 0x1212764c34b1caa 0x5e42e64ecb87ea) (w 0x5cc0be81129d9b 0x33d613b8cf48227 0x37c2683c40d1a0d 0xa3a767c48d09ca)) (q (w 0x10246684ed18476 0x1fc03e85689da7 0x2b6656c8b389dab 0x385259cc2cd01ed) (w 0x21c42d38ed7836e 0x1ffc50288009db3 0x3b6e1928c72940b 0x18a76ec3d10909)))))) (q (q (q (q (q (w 0x4d42464edf829a 0xf4e03f801507a6 0x1732770c34f0b99 0x1fc5d34ee3869a) (w 0x3b9657785ae974f 0x1fda773c547103d 0xc7476b4ee9857a 0x3bb666885ca9dd7)) (q (w 0x1f42777c4911d6d 0x285c3ed4ef1831e 0x9ac2a98af69de7 0x30c419286669deb) (w 0x121a333c277060e 0x12326f8c7991be2 0x3342681c4851a06 0x3bde2e385cb1a0e))) (q (q (w 0x215277cc49115d5 0xeb40e588870146 0xe3427b84f9146e 0x15dc5e78883072a) (w 0x28e13b84170c16 0x15de40a85591035 0x156641385591041 0x1174305c9a11a05)) (q (w 0x37966f287fe9df7 0x2f8277ec01501e9 0x24fa305c8970c16 0x138c6ff4eff8be2) (w 0xb3c2728e31191a 0x3bee77d845e9e03 0xa2405681a9118d 0x442463c3930516)))) (q (q (q (w 0x44606282db08d6 0x26f2781c90115ad 0x2fcc3f749bd8352 0xfc57c4f058fba) (w 0xee427d85730352 0x243451e8ab311ea 0x30c438987150ca6 0x2b1a57cc52d0752)) (q (w 0x1c4407485190a2 0x3c1e16c8af9158f 0x3c1c3ff83931185 0x1a62461c4ff0a02) (w 0x3c264128f07882e 0x2032461c8c31032 0x35343ee4f0b97be 0x285c3658a429a9b))) (q (q (w 0x2f7c428881a9e1b 0x2f6444e48518a5a 0x1212787c34f198e 0x24b46e045bf8b7e) (w 0x2274246807f03d6 0x353c07889a10762 0x13fc27284e31c6e 0x3c4e1c9881a9e23)) (q (w 0x3c566d9897d1d25 0x3092428c8511e15 0x171c75d8cd504c6 0x3bec2c385cb1dee) (w 0x230c4288ebb89fe 0x1fec13b8c2290a3 0x1e2c3aa880b1e22 0x76c75d88450a9e))))) (q (q (q (q (w 0x211440c85011bce 0x21464618ebb10a2 0x13da461ca3d1bb9 0x24143f7493d927a) (w 0x37766ca880e9847 0x2052788cf050ffd 0x38f42494ddd9bba 0x38dc71ec08f017e)) (q (w 0x139478084e31bc6 0x36544134f17859e 0x365653d8cfd17be 0x3c5c6ca8a7b1b05) (w 0x334c2b08f0e9b2b 0x2272787c5cb0b8e 0x111405f8dff0076 0x138c6f18f0f0b0e))) (q (q (w 0x3b4c2df4f0f89ca 0x238a2dfc5cb0b8e 0xf4c1c08d5b1a06 0xd3c06280f69a07) (w 0x68444e8be3051a 0x396c68184e7034a 0x3c3c29e89e70056 0xb3c4288d951d76)) (q (w 0x139471b4d5b89fe 0x37642a3883e9b2b 0x171c5d38cd09da7 0x38f46ca4f0f8b96) (w 0x365627f82d909c6 0xe5c2a1843f1a19 0x2eec6f1802b090a 0x13fc16c8d95087f)))) (q (q (q (w 0x209c7698efe9a1b 0x376477f8e909b2b 0x182c67e8d831b2a 0x13fc28088511a1a) (w 0x124c1198dee9b07 0x1dc01d80371d6e 0x139416c8e3d09c6 0x6941194d9589fe)) (q (w 0x1e44fd4eff8e5a 0x4d24fdc07700f6 0x8cc24681d900fa 0x27ec77f8def0702) (w 0x161c42580451dfe 0x396c24784931e1e 0xb6421f8d951c7a 0x356c2808d8309fe))) (q (q (w 0x161c2e5413590a2 0x10fc09a84411d8a 0x13fc28082d91b06 0x2f4c721413590a2) (w 0xfd42a14851947a 0x15ae03f856a93f7 0x379a5e9c54f1089 0x356e6d08db31e2a)) (q (w 0x13942318d4f0071 0x360e3cc84851342 0x121c24289a11b49 0x2f3e1c98bce9b67) (w 0x249a57ccaf90ffd 0x20946f3c3a90232 0x2bfc6a64f15908a 0x20dc038881295ff)))))))))) (q (q (q (q (q (q (w 0x2a4278bc1351a9b 0x34344198dd91306 0x14b441c8f170a02 0x3652548c135106e) (w 0x13fc28082d9087e 0x8cc2494d0d9e2e 0x212c220872d008a 0x340c2c386a9034a)) (q (w 0x10fc72d8e3d0b7e 0x13fc09a850105b2 0x8ce6868f171522 0x195c3e782bb10f1) (w 0xc942c387131096 0x1fd413b8f0f1862 0xb6421f8d0d0466 0x201475d881f0a02))) (q (q (w 0x13fc78b852d1522 0x1f4209ac135106e 0x17bc50b8d310a42 0x2abc39187271566) (w 0x2fac27642338656 0x10fe41f8521142e 0x10fa2dfc521136d 0x14844f642338466)) (q (w 0x8cc3f587e5155e 0x12bc1378d7a8467 0x200440687db100e 0x32e40d482328d53) (w 0x148450b42338d52 0x21c40db8e46936f 0x2bac4f38495092e 0x4d477d858714ae)))) (q (q (q (w 0x39ac7014a9189fe 0x14e44368d369a1b 0x2040488d0d0a3e 0x22745f1817d06ae) (w 0x194c51e84f90376 0x3b642a78aaf0e42 0x3b74003486d94ae 0x2dd440d88c71a1b)) (q (w 0x200436287fe918f 0xb64463886d0d8b 0x4d427f8a571db2 0x295c76c87990736) (w 0xe6e2808a91026a 0x3afa436cc9f1035 0x1c843298a3d1326 0x148443686c5155e))) (q (q (w 0xe6c463ced319fa 0x37ba1cdc5011522 0x36cc24a8871000e 0x33f627f82d9026a) (w 0x64c13b8b5f0c1d 0x226470884eb044a 0x24a448686530726 0x28f47378ebf09f2)) (q (w 0x153c55787210ca6 0x35ec5eb88009af7 0x1a6440d4bd78a9e 0x2f5e5eb882716ea) (w 0x3fc0c1810b0f9d 0x137c056803f0196 0x1b0c21983bb16ee 0x1c9434d890d1292))))) (q (q (q (q (w 0x366c1c984170e42 0x1404548881f1b0e 0x201440988390656 0x3fe27f82cf0736) (w 0x309a0c1c1db17ad 0x2ddc26f80ad007e 0x10cc1dd8e130737 0x1a6c48689490d86)) (q (w 0x105c48f87210e4a 0x207c6c383370726 0x201440988390fea 0x140416c8cfd0306) (w 0x10ba07fc4ff01fe 0x46475f469f8d3e 0xe6c1dd4119901e 0x24344a486c30866))) (q (q (w 0x385c6c6439b8d36 0x10ce6ec88510e42 0x21c400382390b55 0xb3c65c4a91892a) (w 0x2a4469d8f0f184f 0x172c6688409090a 0x3fc2e78a570e1e 0x3c3a67ec13509fe)) (q (w 0x2a440038cfd1c2a 0x33442048485092a 0x173c2e5870f14ae 0x3fe07f813509fe) (w 0x38ca67ec3930d3d 0x11040a5802b10c2 0x12442c38443090e 0x13fc09a80ff134a)))) (q (q (q (w 0x4d615d875c81ff 0x227412f807f06ad 0x353c07887110762 0xa2c0ac80c9002a) (w 0x2206440828a9a9f 0x3226a7c2cf1a9d 0x3b1a6bdc0a70296 0xa341458e31036e)) (q (w 0x36cc6cac4871af6 0x385e07f859508d2 0x1fba719c20116bd 0x365209ace0b026a) (w 0x2b6c3b680bd0942 0x6a409a8e151b82 0x194c2f788f50df2 0x14b42cd87130e32))) (q (q (w 0x1c43ff87c9060e 0x2be47808f10826b 0x11a4409880f1bba 0x2b1a37cc0ff0b2a) (w 0x4d423486f9144a 0x204a09ac0ff0b2a 0xb3c16c80711e22 0x11a47844135826a)) (q (w 0x3c2441b46f9906e 0xa440d48898944b 0x244c35b80ad0ca6 0xe4c6878ac789c2) (w 0x1f540c78e1719be 0x3fc2ca88190df2 0x4d440c8a25026a 0x2b6e7818d30944b)))))) (q (q (q (q (w 0x1fec3f487d5064a 0x289416782d905b6 0x4d609a880b106e 0x273e13b82bb139d) (w 0x206a512c2cf0b21 0xb6c2ca4d0f9d26 0x385e48089ce9b2b 0x203c3f787c90eba)) (q (w 0x382c3f787c90576 0x391e19287c48ebb 0x230a735c1a90521 0x108c4e848c38a9e) (w 0x2c36586880e93a3 0x3c3a314c6290245 0x173c2c88a57059e 0x327a749c13501fe))) (q (q (w 0x367440d4ebb8a42 0x22146ec8c9e9b3b 0x1c2d5851f1b3a 0x125474980ff140e) (w 0x15dc08c4d9d826a 0x1a6208cc8131036 0x1a66413883916ea 0x28946ce8aeb0269)) (q (w 0x1a6440d4d9d81fe 0x28c25889b88d33 0x3b6416782328147 0x3b4c29080a30ffa) (w 0x1efc3eb883f16ea 0x20e440687590f1e 0x21c410c88271036 0x1c9436188aa8147)))) (q (q (q (w 0xdbc42b4233955e 0x3340e58cad07f6 0xaec0e4829f01a2 0x249c2908c8f04ee) (w 0x20843f887cb09f2 0x207c3a087a70eee 0x195c51e86d90466 0x391455787210e3e)) (q (w 0x215e4f380c886df 0xdba4dcc2cf0516 0x27d4354436f9bb2 0x125c05189b906de) (w 0x21b2051c5a710e2 0x20e441f8ed30a42 0x21b62908c2286df 0x13b24dccdd9102a))) (q (q (w 0x148444a860f1c66 0x1d8c3e8827713d2 0x270c32987c50e62 0x1c7c36c87210432) (w 0x1cc655787250d86 0x1cc44fac9931065 0x2abc39086531372 0x201a398c36f1bb2)) (w 0x376439887ff1d76 0x3a4c0518d4f06de 0x367409a85a710e2 0x147))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,0x332042011004800c004),(3,16980213949),(4,0x4600ae03801b8080032014),(5,0x15602b814809e016),(6,0x6702b813c093),(7,0x6702b814609e),(8,0x67030c15c09e),(12,0xd60610288124056),(13,0x610288124005),(15,0x11402a007002a012),(18,0x1fa0ed0758308144092),(19,0xf905e02b0144094),(20,0xd0815406e013),(21,0x7603a41b60c5),(22,0x610288124007),(27,0x610288124089),(28,0x61028812e092),(29,0x61029c144092),(30,0x638308144092),(33,0x8400a0030009),(34,1245321),(35,1376393),(42,0xd404e026012c08402c0110070024004),(43,0x76837417a0ac),(44,8121049124),(45,8120729636),(49,13691617436),(55,0x32a04e0170078020006),(56,1024085),(57,0xaa02540ae055),(58,0xd405c0290130097),(59,0x61028813e092),(60,0x6102bc144092),(61,0x678308144092),(65,1450155),(69,0x7d03581540a4044),(70,1024068),(71,0x6e0354188093),(72,1712334),(77,0x11a02d0070036017),(81,0x7c83a81bc0dd06d8350174098),(88,0xd606702f015c06e019),(90,0x11400e006002a012),(91,0x22c05600f006002e012),(100,0xd404e026012a092),(109,0x22c03600f006002e012),(110,0xb301ac0ce057),(111,0x22c05601b007802e015),(112,0xc2051027c132097),(113,0xc205b8288132097),(116,0x3601ae0b804e0264128088),(119,0xde06b831813e093),(122,0xb604f026012e092),(123,0xd604f026012e092),(124,0xd605b0278130097),(125,0x6b02d8136097),(127,0x7483781b60ba),(136,0x3e41ac0d505b02a0132088),(137,0x1b00bf05c027c132088),(140,0xfe07503581a8054),(142,0x6c40bc05b01d808003e016),(154,0x1f80f906f036c1a80ba),(162,0x55028005702a80f807001d),(170,0xd806a828413a094),(177,0x23005f01c007c032008),(178,0x6a01fc0de054),(182,0xab019c0b6057),(184,0x1f80ba05b01fc0f803f),(186,14966595740),(193,0x3f81ac0d405d02d8152067),(196,0x23005501c0074032008),(200,10805821596),(216,0x12401600a004a022),(220,94569275629730),(222,0x13603f80dc052023),(223,0x67027010805202700f0048020004),(224,0xd0816c086032),(230,0x24c03601700a004e022),(231,0x24c06601700a004e022),(235,95668787273890),(236,0x5b02b814e0a2),(241,0x14007e03e40f806701f00e006e029),(243,6308569113),(248,0x1d00b805802a4148027),(258,0x12a03500b8056025),(260,0x1dc0ec075832815e0ad),(266,0x7703b01d60ca05d02b81580a2),(272,0x14003680f807002d),(276,0x610288124011),(280,0x1d00b805702a414c088),(281,69826371051579),(288,0x12a01d00c4056022),(289,0xd481b00ce02f),(290,0x26c03801b80c806202f),(296,8121049173),(312,11879694508),(313,11879694504),(314,11879678120),(320,0x2100e806c033011004800c004),(373,0x4e80fa04c02100f807602a00d004000c004),(381,0xdd05f02ec15409d),(388,50033618231378),(389,0x8003f41d80d5),(392,0x3e013007a03a0160070020004),(404,0x7e02700fc0740360170078020006),(410,0xbf01fc0bc01f),(413,0xbf01fc07601f),(415,0x5f826c07f01c00dc06401f),(416,0xab016c0ae046),(425,0xeb05f02ec14609a),(426,0xf906b835417e09f),(431,0xb00178072031),(432,1687751),(439,0x7f03a81a807e),(442,0x3420520250118088043),(452,0xaa015409c02e016008803c01c009004000c004),(456,23891640397),(460,13691822274),(461,0x35a1a505c02640fe05e02b81540a4044),(462,0x6602ec148094),(464,0xab015c086016),(472,13826056386),(473,14362927298),(489,0x1bc0db067830c17409c),(493,0xea06e83381960c2),(517,0xdf06c035c18a096),(521,13826056389),(522,1712332),(532,0x6240b405602a014c084012),(534,0x16402a814c048015),(537,0x3a81ac0ba05b02a00fe067),(543,0x1fc0ea03f01b8052024),(557,0xdf06382d8130097),(585,0x6e836c1aa0ac),(603,0x156033816c0ae04f),(615,0x7f037c1b40d6),(617,0x1f20dd05e02b014409d),(633,23891640325),(641,0x3ac1bc0dd06d830c17e0ba),(645,0xb505280dc06b02d013808402a),(646,0x7e837017606d),(649,0x7683ac1b80db06602ec15809d),(652,0xab81fc0dc05e),(661,0xb201ac0aa04d),(665,0xb801f40dc02d),(667,25502392365),(670,16913375466),(671,0x2700b805001e00c0040012006),(682,25636626511),(684,0x1fc0ea06b01bc0ce056),(690,17047609578),(691,0x6602b0136095),(693,17047609503),(699,0x1fc0ea06a01bc0ce054),(705,25233924151),(710,0x5001d40a803500f0070020),(720,0x17e05d02d80fe057),(733,0x17e03f81b80bc03b),(735,69826169520169),(747,0x30a042011004800c004),(748,8121057348),(749,0x312042011004800c004),(750,0x31204c0160070020004),(751,0x31a042011004800c004),(752,0x322042011004800c004),(753,0x32204c0160070020004),(754,0x33204e0170078020006),(755,0x4e01b00b803c01800b8048020006),(756,0x7f035819c0bc026),(757,3022942),(758,23690313776),(759,3547457),(760,24093106283),(761,3121521),(762,3252489),(763,0x30804c0160070020004),(764,0x4e02600b805801e00e004000c004),(765,0x31804c0160070020004),(766,0x32204e0170078020006),(767,0x2600b00500250110070020004),(768,0x35a0520250118088043),(769,0x30a04e0170078020006),(770,0xfd07683ac17a0bb),(771,0x31804e0170078020006),(772,0x6600b405602a014c084012),(773,0x1f20de06d835c1aa0ba),(774,25502392380),(775,28253503538),(777,3252501),(779,3186967),(781,3252503),(782,0xff07e03e01dc0de),(783,2547993),(784,0xbf01fc0d6057),(785,3449113),(786,3514649),(787,3547417),(788,0x30a05a00f0070036012),(789,3219739),(791,28723265586),(793,3219749),(794,3252517),(797,3252519),(799,0x6702b8148088016),(800,0x6f82f017609f),(801,3449129),(802,3481897),(803,3547433),(804,3186987),(805,3219755),(808,3514711),(809,3449189),(811,3449143),(814,0x14001e00e005e027),(816,3383611),(817,3416379),(819,0x7d03600ec06e01a),(820,0x7e83b01b80bb),(821,0x6b026c130097),(822,0xda06702b813c05a),(828,0x5f82a014e0a2),(829,3416411),(830,3514715),(831,27985068082),(834,0xf806e03581aa0c4),(835,28521963590),(836,3514697),(838,3219787),(841,0xc205d028812403a),(842,0x1ba0da05e02ec154092),(844,0x7f03581a807e),(845,3449173),(847,46734747664434),(848,0x6702f015c0a4019),(850,0xbf02fc0fe06e),(852,0x1fc0ea06b02e815003a),(853,0xce05702900dc052019),(854,0xcc05f02ec15a094),(855,0xea061028812406a),(856,0xfe061028812407e),(861,22012403782),(862,0xf80610288124078),(865,3514721),(866,0x1ac0d405d01fc0ce03a),(867,68726859554886),(869,3023207),(871,0x7f037019c07c026),(872,24697086062),(875,3383659),(876,3416427),(877,3481963),(878,0xfc061028812407c),(882,3023201),(883,0x3b81d60de06d834019e0c6),(886,27716632626),(887,0xc205b0288124036),(888,0xd40610288124054),(889,59379936526368),(890,0xb201f405a029),(891,0xce03c01d80dc060029),(892,0x1f80f906c82640f8055),(895,0xff05d82dc14c096),(896,0x14003e80ec06e029),(900,0x5c02a0144094),(901,0x6f82e8136095),(903,0xff07e83e41dc0de),(904,0xd705f02e016e093),(909,0x1fa0bf05e82d815c09e),(910,7248470101),(916,0x6c035418809d),(917,0x5b02a0130039),(918,12617973923),(919,0xdf06b026012e092),(921,0x5d02b81560a5),(922,0xff07703781760b7),(923,12819243180),(925,0xbf02d80fe05e),(927,0x7f037c1ac0af),(929,0x7f03bc1be0d6),(931,0x2cc0fe05b02a00fc046),(933,0xa40118052019),(935,0x17e03f8178076037),(937,0x7d01f00f0070020),(939,0x17e05d02d80fe05e),(941,0x1bc0d706302fc16e0a7),(942,0x3581a80b604c01f40a803b),(943,68726657941564),(944,0xdf05d0270136092),(946,0x16a03601ac0ce04a),(948,0xfe07501f80fa06d),(950,0x7e033417a0ba),(952,0xbf01fc0bc03b),(954,0x17005402600d8018),(956,0xdf06b02d8130097),(958,0x17007502600fa018),(960,0xd806b8308144092),(962,0xea05b01f40da036),(964,0x2ac05e02b811806e019),(966,0xff06f835c1860ae),(968,0x26c03e01d80e006e026),(970,0xbf81b80ce057),(972,0xeb06f03701b60c3),(974,0xdb05e02ec154093),(976,0x14003c80f8078019),(978,0x26c07f02b80dc064019),(980,0xb801b00be04f),(982,23623090193),(984,0x9400a4048019),(986,0xd082e00fa06b),(988,0xbf01fc0ce02f),(990,0x2ac07f02b814803e019),(992,0x3f81f20bf057029813c096),(1059,12617809977),(1060,0x5b02a00f2039),(1061,0x6c0354188099),(1062,0xb3031c0ce026),(1063,66525956866098),(1064,0x34a0d605b02a00dc067),(1065,0x27013006201e00e004000c004),(1066,0x31004e0170078020006),(1067,0xea06a0270130095),(1068,0x67027010806e02700f0048020004),(1069,0x17e03f81b8076037),(1070,0xff06e036c19e0ca),(1071,0xff07583701b60cf),(1072,0x7e83b41d609c),(1073,0xce81b80ce046),(1074,66527634972759),(1075,3383607),(1076,0xf206701f00dc064029),(1077,0x4c02100b004401c009004000c004),(1078,0x35016c07f03701ac0a803b),(1079,0xb301ac0ce026),(1080,0x7e83741b60ac),(1081,3137877),(1082,56631157776469),(1083,0x4d80ce03e01c00dc064029),(1084,0x4d80ae03e01c00dc064019),(1085,3481957),(1086,0xde06e036c176093),(1087,0xff077035c17609f),(1088,0x15405e02e00aa052),(1089,3481959),(1090,0x1fc0ea05d02d815007e),(1091,0x6702b8138084037013805c020004),(1092,3088741),(1093,23892369444),(1094,0x8003f419a0cb),(1095,0xed06e036c19a09a),(1096,0x76832c15609c),(1097,0x77831c17e09e),(1098,0xb501b80d602a),(1099,0xf906f035c1aa096),(1100,23891451940),(1101,3383655),(1102,0x7c82dc14c096),(1103,0xaa016c0aa005),(1104,0x2ac06702f015c0a404f),(1105,0x7f03381780a4032),(1106,3137879),(1107,0x2cc156033815c0a404f),(1108,0xf203e01c00dc04c016),(1109,23623360599),(1110,0x9503c81540a4038),(1111,8120631301),(1112,0xb301b80ce04f),(1113,0xff06d835c18c096),(1114,0x1b0070030010006402c008),(1115,25300942889),(1116,3088743),(1117,3383679),(1118,3137913),(1119,0x7c83a01b00a9),(1120,3416405),(1121,0x34a0d606a01fc0ce054),(1122,7248502869),(1123,0x1fc0ea06b0350174067),(1124,0x5b82a414c096),(1125,0x7f03c81b80bc038),(1126,66526158405688),(1127,0x6c035c0be017),(1128,0xbf01fc0b603e),(1129,0xbf037c0fe03e),(1130,0x10007c835c1aa0b8),(1131,0xf9074035c1aa0b8),(1132,0x7d01f00ec070019),(1133,3416445),(1134,0xdc06c035419a0c3),(1135,0xeb06d835c19e09a),(1136,25502392379),(1137,0x7c82f816e096),(1138,0xaa015c0aa005),(1139,0x79037019c070026),(1140,0x7f03601ac0bc030),(1141,0x7e82f817609a),(1142,0xce81fc0bc03e),(1143,0x3f01f00ea06b03500f0044),(1144,0x7f03c817807c038),(1145,0x7f03c815c07c038),(1146,23891779620),(1147,23624146976),(1148,0xbf01fc09e03e),(1149,66524614565913),(1150,3088705),(1151,3449209),(1152,2629943),(1153,2941281),(1154,0x7f03701b0076037),(1155,3416421),(1156,5),(1157,0x8003e41b00b7),(1158,3449161),(1159,8120885333),(1160,8120942648),(1161,46733807845396),(1162,0x6702fc14e09e),(1163,3137889),(1164,69826371108896),(1165,69827109437531),(1166,69827109437502),(1167,0xbf01fc0ae03e),(1168,0xff05e02ec16e09a),(1169,0xb301fc0ce026),(1170,0x16607f03580fc026),(1171,0xb301fc0ce046),(1172,2916357),(1173,0xfe06f82fc1740a7),(1174,0x5d0278136095),(1175,0x17e03f819c0bc04f),(1176,0x11801c0064028008),(1177,0x7c83a01b00b7),(1178,3113085),(1179,3440765),(1180,1024036),(1181,2892117),(1182,60480052314120),(1183,0xb301b80ce057),(1184,2941285),(1185,0x15603f819c0b6057),(1186,3088478),(1187,3383639),(1188,3449175),(1189,0x17f02f015c0a4046),(1190,0x7f033815c0a403e),(1191,0xbf01fc0bc037),(1192,0xbf01fc0ae037),(1193,0xf9074035c170099),(1194,25703718972),(1195,46734747664420),(1196,0x8003e41d0099),(1197,0x8003e41b0099),(1198,0x17e05d02d80fe06e),(1199,66526158405700),(1200,3481929),(1201,3448953),(1202,69827109306430),(1203,25569050632),(1204,8121049156),(1205,0xd706a8318132096),(1206,24764194924),(1207,0x1fc0f906c81f80ac054),(1208,0x7f03681ac05f),(1209,0x2b406b02f016c0a403b015804000c004),(1210,7248453714),(1211,8389599292),(1212,0x6d03580fe05f),(1213,69824827285529),(1214,8389492821),(1215,0xbc81540a4014),(1216,25502392427),(1217,27985420395),(1218,68727597785143),(1219,0x15603381780ae052),(1220,8121057365),(1221,23891640405),(1222,1024121),(1223,0x9b01e40ce057027010807c037019004000c004),(1224,0xaa016c0aa044),(1225,23891632213),(1226,0x11801c006402c014),(1227,23623090201),(1228,0xab81fc0ae037),(1229,0x14001c00dc06001f),(1230,60480388128838),(1231,60480388128855),(1232,1663175),(1233,8121073772),(1234,0x10007e836c1aa0ba),(1235,0xbd05d0278136092),(1236,0x2ac057029011806e019),(1237,0x14001f00e005a025),(1238,0x16007f83b817c020),(1239,0x5b829812c03f),(1240,23891632196),(1241,0x1fc0dc03e01c00dc064026),(1242,0xbf01fc0b6037),(1243,0xb801b80d6029),(1245,25636626463),(1246,12348334101),(1247,0x55029813005802200e004000c004),(1248,0x166033811806e029),(1249,2883609),(1250,0x6e0354128045),(1251,3440665),(1252,16040042604),(1253,3088409),(1254,2883613),(1255,0x13602b80ec06e019),(1256,0x30a057029808800c004),(1257,0xa4015c086008),(1258,0x6a82f0148099),(1259,0x3f81d40d605b02a0130066),(1260,0x16603f81ac0ce026),(1261,0x7c82f016e0a4),(1262,25703464985),(1263,0x13601d80e006e016),(1264,0xfd07603701760ad),(1265,24696946729),(1266,0x16603f81ac0ce046),(1267,1917075),(1268,0x7f037019c06e029),(1269,27649736740),(1270,25703579684),(1271,8120868900),(1272,66524614721561),(1273,8121057316),(1274,0xb203a80cc055),(1275,0x28007f01e00ec070019),(1276,0xbf01fc0b603b),(1277,0x7e03b41ba0ac),(1278,0xf905b82a414c096),(1279,66527701696548),(1280,8120868946),(1281,0xaa015c0aa014),(1282,0x3581a80ba03c80e8070032),(1283,0x8003e41d00a9),(1284,0x8003fc0de05f),(1285,0xfd06f036c1aa0ca),(1286,0xbf01fc0d605e),(1287,22817710162),(1288,23623065687),(1289,0xaa015c0aa044),(1290,23891632164),(1291,0xb801b80d8029),(1292,0x8003f41d60dc),(1293,27985420396),(1294,0x3b81d80eb06502e815c0ac),(1295,0x2ac05e02b814806e019),(1296,25300918357),(1297,0x7902b815408c016),(1298,0x8003e41d00b7),(1299,0x30806d0260070020004),(1300,23019110432),(1301,0x5e02b814806e019),(1302,0x12801c00a404c008),(1303,25502916733),(1304,8120942617),(1305,2892119),(1306,0x75037c1960c5),(1307,0x166037019c06e023),(1308,3014701),(1309,0x7902a8148070014),(1310,3449191),(1311,0x16703f81ac0ce03e),(1312,3137847),(1313,0x166037019c06e029),(1314,8120631321),(1315,3137630),(1316,8523669598),(1317,2891897),(1318,991326),(1319,25233924137),(1320,94569275646117),(1321,0xea05b01fc0d403f),(1322,0xd201fc0dc05e),(1323,0x8003f41d60db),(1324,0x7f033817808c03e),(1325,0x8003e41ae099),(1326,0xef07582f817609a),(1327,0x1f00d505e02d81500a4),(1328,22013337685),(1329,0x7503381960c5),(1330,0x6a82f0148093),(1331,0xde06b831817e09f),(1332,0xb301ac0ce046),(1333,3121511),(1334,0x1f20d705b8280132088),(1335,0xfe07e03e41d00d8),(1336,3416189),(1337,3121505),(1338,0x7c82dc07e017),(1339,0xfe07e03e41b00b8),(1340,0xfe07e03e41b00b7),(1341,0x1fc0fc07c835c1aa0b7),(1342,8389599288),(1343,3440734),(1344,0x16407c82f016e06c),(1345,24092983404),(1346,3137905),(1347,25703596140),(1348,0x17c06a82e013207d),(1349,0x1fe0f806f836c15c078),(1350,3121246),(1351,23892369516),(1352,0x10007e83741b60a5),(1353,0x10007f835c16e09f),(1354,25569378412),(1355,8389509228),(1356,8389484647),(1357,0xff075836c19e0be),(1358,23892107332),(1359,23892369573),(1360,991257),(1361,25703464992),(1362,69825901346895),(1363,0xdc06702f015c0a4046),(1364,0x6e03381780ae052),(1365,66526561099832),(1366,0x7f03381780ae052),(1367,0xbf01fc0dc03b),(1368,0xa4019c0ae044),(1369,3481969),(1370,28522168368),(1371,8523702366),(1372,3023169),(1373,0x5c02dc14c03f),(1374,0x1d60de06d82f0176093),(1375,3022873),(1376,0xf906e035c1aa094),(1377,22817710100),(1378,24698019948),(1379,0xbc05c0154088020),(1380,0x1d60df06d832c17c0bb),(1381,0x5f02dc132096),(1382,0x7e82ec170094),(1383,11073658962),(1384,22817759317),(1385,0x26c03b01c00dc064026),(1386,0x13601d80e006e026),(1387,0x13603380ec06e029),(1388,0x3a81740b605401f40d403b),(1389,0xce03e01d80dc052019),(1390,0xb801f40dc06b),(1391,0xb801f40d6067),(1392,0xfe06f82fc1740ae),(1393,0xb0015c09e020),(1394,0x7e83741aa0ac),(1395,0xef07502b01560a2),(1396,0x7903381780ae016),(1397,0x10007e83781b80db),(1398,0x10007e83ac17809c),(1399,15906717853),(1400,0x27407f01e00ec06e01a),(1401,0x7d03701b0078030),(1402,0xda06a015c0a8053),(1403,68726859202608),(1404,0x6a02e81700a903e819c0ae054),(1405,0xff077036c1ae0be),(1406,0x6c035c18c05f),(1407,0x3a81a80a803e81b80a803b),(1408,0xeb05f02f01760a3),(1409,0x17e03f81ac0ce05e),(1410,0x17e03f81ac0ce05b),(1411,0x7f837817c06f),(1412,0x1f80f807501e008803c),(1413,0x2fe05e02b814806e019),(1414,0x1ac0d404c015006e017),(1415,0x3a817c0bc05d82b81580a2),(1416,0xbe05e02ec14e0a3),(1417,0x7503500da054),(1418,0x2ac05e02b80dc066019),(1419,0xeb05f02f01760af),(1420,28521840648),(1421,8120844338),(1422,0x5c026c06c01c00dc06402f),(1423,0x8003fc17c05f),(1424,0xed07502b81560a2),(1425,0xeb05f02f01760ad),(1426,0xb604f026012e095),(1427,66526158405709),(1428,0xb204900d803701980b0050004),(1429,0xea05702ac1520a5),(1430,0x15602f016c0ae016),(1431,0xda06b03500be054),(1432,0xaa01540a404d),(1433,0x7f02d815c07c032),(1434,0xfe05e02900ec06e032),(1435,0x136037815809c03e01c00dc06401e00c0048020006),(1436,0x1ac0b905b827812e092),(1437,0xfe05d02d80fc03f),(1438,0xb604c02100ec05802200d804000c004),(1439,0x10007c835416e099),(1440,0x26c07f01d80e006e016),(1441,0xa081fc0bc03b),(1442,2809950),(1443,0xdd06d03501980bd),(1444,0xea04c01e40d4039),(1445,24696963113),(1446,0xb605302700ec05c02200d804000c004),(1447,0xd705f02e016e099),(1448,0x14003c80f8078029),(1449,0xf906f035c16e099),(1450,0xde06b835416e099),(1451,0x17003601ac0ce029),(1452,0x19809c04c01700b003c01c),(1453,0x10007c83a01ae0d5),(1454,0xf906b83540be017),(1455,0x2a814c058028012808800c004),(1456,24696963149),(1457,0xa40110052019),(1458,0x6702b814e09e),(1459,23623090205),(1460,0x15009802b80dc050017),(1461,0x15602f015c0aa016),(1462,0xb201b00aa024),(1463,0x5500aa04e01700b003c01c00a004000c004),(1464,0x2740bd04d80f8076032),(1465,0x12801c00a4048011),(1466,0xfe06b03500fc053),(1467,0x15603f815c0aa016),(1468,0xa4015408c008),(1469,14832672962),(1470,23623360591),(1471,0x3f81b80ce05f02d015409c04401f00ec05802800f004000c004),(1472,0x15602f015c036013),(1473,0xf906c83540ac018),(1474,0xf807501fc0f006f),(1475,0xab04580bc05702300d803c018),(1476,28790472736),(1477,0xf806702b813c078),(1478,0xce05702a013c028),(1479,0x10007c8354170099),(1480,0x18d0a40118050018),(1481,0xbe05c02dc15e0a3),(1482,0x6e036c19409f),(1483,0x2b405e02d814807601d),(1484,0xb801b80d604d),(1485,13691838661),(1486,24696963117),(1487,0x2020fd07683781b60ca),(1488,0x15602f015c0aa046),(1489,2810185),(1490,0x15602f015c08a043),(1491,0x6782fc1740b6),(1492,0xdc06b8354132094),(1493,0x22c05600f006002e015),(1494,0xab01780ae043),(1495,0xb801b809a045),(1496,0x6202c006f0338138020006),(1497,0x3781b00d705b0278130095),(1498,0x16101f00f0070020),(1499,0x4e02100fc076022009004000c004),(1500,0x1300580280108040012004),(1501,1663173),(1502,0x4d81ac0ba05b02a00ac038),(1503,0x14001f00e0060019),(1504,0x14001f00c0052019),(1505,8389492830),(1506,0xfe06e033817807c026),(1507,0xbf01fc0d603e),(1508,0xab015c0a4007),(1509,0xbf01fc07602f),(1510,24696963089),(1511,59379332825138),(1512,0xbf03a80fe05e),(1513,0xfe07e01f00de067),(1514,0x15a02f016c0aa01a),(1515,0x3f81ac0d405d02d80ce028),(1516,0x6702b813c097),(1517,0x26c03801b80c805e016),(1518,0x5b026c130097),(1519,8523849831),(1520,0xf906f035c1aa0c6),(1521,0x7c82f816e0a6),(1522,0x3fc1ac0bf05b826012e092),(1523,0xff05e02ec16e0aa),(1524,0x3e41ac0bb05b8298130095),(1525,3023205),(1526,0x1da0ea05e02ec14409a),(1527,66527701696560),(1528,0x1f20d706a8308144092),(1529,0x7d03380ec06e029),(1530,0x5f02ec15a09a),(1531,20871528498),(1532,11073953900),(1533,0x6702b811c05c02200f0048020004),(1534,0xab819c08c026),(1535,0xce057029011804c016),(1536,0x6702b814804c016),(1537,0x6a82f0170099),(1538,0xbf05d02d815c09b),(1539,0x6e036c19e09a),(1540,25569148978),(1541,0x5502280b004401c009004000c004),(1542,68726725263385),(1543,12685025454),(1544,3121177),(1545,8389492761),(1546,1024025),(1547,0x5e02a8148040014),(1548,0x1b00b804e0264128088),(1549,0xda067032c18a0c2),(1550,0x10007c8360152099),(1551,0x10007c835c152099),(1552,0x18401600a004a022),(1554,0xde06b833815c09e),(1555,0x1f20d405b82a0148098),(1556,0x7e82ec148094),(1557,0x26c07f01c00dc064026),(1558,0xaa01540a4043),(1559,0xfd06d8354188094),(1560,0xbe01f40d803b),(1561,23623090207),(1562,0x14001f00e006001d),(1563,0x2ac05e02b814806e01f),(1564,0x2ce03801b80c804c016),(1565,0x29405a0270130096045),(1566,0x4d80fe03801b80c803e019),(1567,0x2ac05b02b814806e019),(1568,0xff07582ec15e09a),(1569,0xfe07782fc16c09e),(1570,0x166037019c0be04f),(1571,0xeb05f02ec15e09a),(1572,11073953899),(1573,0xaa016c0aa014),(1574,0xab016c0ae016),(1575,0x5c02dc07e017),(1576,0x17e03f816c0ae03e),(1577,0x15603f816c0ae016),(1578,23891304484),(1579,0x17e03f81ac0ce03e),(1580,0xff06b82dc14c09f),(1581,25502392349),(1582,66526561083460),(1583,0x6e03601aa09d),(1584,1941701),(1585,0xb801b00d6067),(1586,0x13606b02e813003e01c00dc064029),(1587,0x8003fc1ac0be05b8298130092),(1588,0xd605f826012e092),(1589,0xce0570278130018),(1590,0xda06a8278136095),(1591,0x1f00ea05d0110074038),(1592,0xd086340aa04201b80cc00c004),(1593,0xce05b02b813c036),(1594,23891779661),(1595,0x3b81d80eb06502fc1740ac),(1596,0x32003a00f0070036012),(1597,0x7e83681980bb0518270136092),(1598,0xf906e035c1aa0c4),(1599,0x7903701b0070029),(1600,3137883),(1601,0xff075837817c0af),(1602,0x7683301700a4),(1603,13691756731),(1604,0x6602ec1700a4),(1605,0xd40618270130095),(1606,0xb805b82a0144096),(1607,0xb501b80d604a),(1608,0x7e82f81760aa),(1609,0xba05b01f407a036),(1610,0x6e03601aa099),(1611,0xf206702f015c07e01f),(1612,16712016057),(1613,0x3f81b40d806b833813c096),(1614,1671365),(1615,7382859861),(1616,0xdc06d8328176093),(1617,0x17e0b301fc0ce02f),(1618,0xb201b004e023),(1619,0x8003e41700a8),(1620,8121057321),(1621,0xbe05c02dc1520a3),(1622,27985281092),(1623,0xff06d835c18c017),(1624,11476992165),(1625,92919739654292),(1626,0x6a82a4148099),(1627,0xbf01fc0ce04f),(1628,0x1a80b805b82a0148098),(1629,0x6b82dc14c099),(1630,0xff05d82e016e0a6),(1631,23623360603),(1632,0x26c07f01d80e006e026),(1633,0x6702b813c066),(1634,0x6b03381780ae052),(1635,0x77833814e09e),(1636,23892107389),(1637,0x3a017e0b805782a414c088),(1638,0xfc06702b813c07c),(1639,0x5580ce05e02b814809c04201b809c020004),(1640,0x7783a819c0bf),(1641,0x10007f83ac16e0af),(1642,0x10007f83ac1ae0cf),(1643,0x7c82f81760b905b82b814e09a),(1644,0xbe05c02dc15e0a9),(1645,0x14003e80ec06e019),(1646,0x1a80b805b8298148098),(1647,0x7e03741a80ad),(1648,0x1bc0db06502e813c092),(1649,0xbf05d02d815c097),(1650,0x1d40d605b02a00fe056),(1651,0x5a817c0bc05d81b80d806b),(1652,0x24806701b80b004e025),(1653,0x6e036c17e09f),(1654,0xd081b80d604a),(1655,8120918101),(1656,0xd60618278130097),(1657,0xd705f02dc14c093),(1658,0x4d80f206702b813808403b01b804000c004),(1659,0xce05d02b813c03a),(1660,0x3f41da0eb06702b814409e),(1661,0x17e03f81b80bc037),(1662,5704925234),(1663,0x7f033817807c026),(1664,0xbc03e016c036),(1665,0x7f83e41bc0db06182e816e09c),(1666,0x3fc1bc0db06b832818c0ba),(1667,0x3fc1de0de06d835c19e0ba),(1668,0x3f41d60de06d82fc17a0bb),(1669,0x1fa0de06d830c15809c),(1670,0x1fa0eb06f03701b60bd),(1671,0xfe07e03500ce054),(1672,0xfc06e82f41740a5),(1673,0x76835419a094),(1674,0x1de0ce05f02dc13c096),(1675,0x4001fe0ce05f02dc13c096),(1676,8389484629),(1677,0x7682f015a094),(1678,0x10007e833015a094),(1679,0xd806a828413a099),(1680,0x6b8354188099),(1681,0x6702a814c09c0370138078020004),(1682,0x1ac0b604e02580b805801e00e004000c004),(1683,0x7e83b01b80d5062830c17609c),(1684,0x7e833017a0bb),(1685,0x3fc1b40bc05d82a8138092),(1686,0x36817e0bc05d82a8138092),(1687,0x5e02e01520a3),(1688,0xa000f8052019),(1689,0x7503580da056),(1690,0x5b02600f2039),(1691,0xed06602dc1520a4),(1692,0xfd07582f81760ad),(1693,0x8003e4150099),(1694,0x1d60de06e036c1760ac),(1695,0x7902d8154070014),(1696,0x1fe0d706182b813c096),(1697,0xff05c02dc15e0a6),(1698,0x3501700a8051026012a092),(1699,0x5f02dc15e0a9),(1700,0xff07e03e01bc0be),(1701,0xd606702b813c056),(1702,16913170534),(1704,0xfe06702b813c07e),(1705,0x1fe0d706302dc15c093),(1706,0x1fc0ea06b03500fc05e),(1707,0x7683a815c0ab),(1708,0xdc06a8310132097),(1709,0xfe07e03a81a8067),(1710,0x3a81be0be05d82b814409f),(1711,66527835914281),(1712,0xff06f835c15c0a7),(1713,0xda05e82e813c09b),(1714,0xbc05c02b4152094),(1715,0x1fa0d706a82e0152099),(1716,0x6e035c1aa099),(1717,0xea06e036c18a09a),(1718,0x5d82a813e097),(1719,0x9b019c09c04201f00e006e03200f0048020004),(1720,0x1fa0eb06d833017c0bb),(1721,0x16407f03a80fc044),(1722,0x16407503580ac044),(1723,0x1a80bc0548290138092),(1724,0x5d01fc0de03a),(1725,0x6a026c130095),(1726,0xfe07c03580f005f),(1727,1810629),(1728,0x7f03f01a807e),(1729,0x1d60de06e036c1ae0b7),(1730,0x1fc0ea05b01a80bc030),(1731,0x6b01fc0cc05f),(1732,0xfe07e03580f805f),(1733,0x1d60c204f826812c094),(1734,0x17e07502d80fe05e),(1735,0x7c82f01520a4),(1736,0xd606a02e80a603a),(1737,0x7c82f01520a3),(1738,0x7c83a01b0099),(1739,0x166035819c06e029),(1740,0xc205f828813e094),(1741,0xbf03580fe03e),(1742,0x4001f20ea06f036c1a80ba),(1743,0x1bc0d806b833c16e0a2),(1744,16913350765),(1745,0xff06702fc1760a3),(1746,0x1f20de06b831816c09b),(1747,0x1fc0df06c0308144092),(1748,0x3f01d40d605b02600f805e),(1749,0x1f00de06e036c1ac0d5),(1750,0x5e02a4132094),(1751,0xfc07501fc0f806f),(1752,0xd7067831c144092),(1753,0x1f20de06e036c1ae0b6),(1754,0x37c1b60d806b833815c09e),(1755,0x5b8290132094),(1756,0x10007f837817e0af),(1757,0x16607e03a81ac07c),(1758,0x1ac0ba04c00e806e017),(1759,0x7f03f01f0078),(1760,0x5b82a4148094),(1761,14832402589),(1762,0x2fc0fe07503500a803e),(1763,0x1a80bc05b8290138092),(1764,0x2fc1700af0548298148088),(1765,0xfc06b03500f8053),(1766,0xff06d83601ae0c6),(1767,0x1fe0eb06d834019e0c6),(1768,0x4001fe0db06c035c17e09e),(1769,0x3e41b60d706a831815c09e),(1770,0x19d07503580fe03e),(1771,0x3fc1be0db06182fc17609e),(1772,15704514671),(1773,0x7502e80fa079),(1774,0x1d40d606a01f40ce054),(1775,0xea05d01fc0d403f),(1776,0xfc05d01fc0f803f),(1777,0x6f036c18a0c2),(1778,0x1a80ba05b01fc0a803f),(1779,8523669591),(1780,0xdc06d8328174095),(1781,0xba05b01fc07e03a),(1782,0xff07e03e01dc0be),(1783,0x5e02e015a0a9),(1784,0x1d60de06e036c14409f),(1785,0x17e07502e80fe05e),(1786,0x1fe0ec075832815e0ad),(1787,0x2e00fc05401f00dc06c),(1788,0xfe07e033815c09e),(1789,0x2fc0ba05b01fc0cc05e),(1790,0x1f00b60540288130094),(1791,0x61028812e095),(1792,0x75830812e095),(1793,0x7e83b01b80cc),(1794,0x1fa0ec07583701b60cb),(1795,0xd08148076037),(1796,0xf805b01e0076033),(1797,0xd405b015007e03b),(1798,0x1f00ba05b02a00fa078),(1799,0x2ac0d606a01780a8052),(1800,0x14806b02d8088036),(1801,0x5581ac09803301780a4037),(1802,0x5e02dc1520a4),(1803,0x14102b80ec06e019),(1804,0x7c83701aa099),(1805,0x5d01fc0cc03f),(1806,0xb88110052019),(1807,0x610288136097),(1808,0x1f20ba0510278136092),(1809,0x19c0be05c02dc15c09e),(1810,0x1fe0db06c035c1840be),(1811,0x2fc0ba04c01fc0ce018),(1812,0x1f20d405e0290138092),(1813,0x5b019807e03b),(1814,0x3a81ac0ba05b02600bc03a),(1815,0x5c02a014a094),(1816,0x7c82dc150094),(1818,0xfc05b02a00fe07c),(1819,0xfe07e0308144092),(1820,0x1b80db06c03541940ba),(1821,0xfc04c01f00f205e),(1822,0x1b60d506202e0152093),(1823,0x1a80b6054019c0a8027),(1824,0x3e41a80cc05d8290138092),(1825,0x2cc0d605b02a00dc056),(1826,0xfe05d02d807e03b),(1827,0xb604c00fc076018),(1828,2924897),(1829,0x3781b60ce065030c1760ae),(1830,0x1d40bc05d82b014409a),(1831,0x1fe0dc06d833c144092),(1832,0x1be0dd06d835417c0bb),(1833,0x6f035c196096),(1834,0x1f80de06d82f8176093),(1835,0xb3031c0d6067),(1836,0x1bc0dc06d830c1760ac),(1837,0x6d835418809d),(1838,0xce05f82ec16e0a3),(1839,0xfc06b01f00ce047),(1840,0xde06d835415809a),(1841,0xbf03a80fe03e),(1842,92369178271801),(1843,0x29405f02d0130096045),(1844,0xb201f40aa04d),(1845,0x5e02e0128025),(1846,0x1fa0eb06f036c1760ac),(1847,24025817095),(1848,0x1d60db06602f81780bb),(1849,2883601),(1850,0xa000f8070011),(1851,0x1d60de06d83541760ac),(1852,0x3f01d60db06b82f8176093),(1853,0x2f80c205d028812407d),(1854,0x1480840110050018),(1855,0x5d82e015a0a9),(1856,0xce05b82a414e09e),(1857,22013460497),(1858,0xd40518270130095),(1859,0xbe05e02ec15e0ad),(1860,0x3b01d20dc06d834019a0ca),(1861,0xbc05d82bc15609a),(1862,0xeb06d832c17a0bb),(1863,0x2280550298070030015),(1864,0xfc06b01fc0ce056),(1865,0x1fe0f906f036c1a80ba),(1866,12349350045),(1867,0x34206702a81380840370138078020004),(1868,0x1ba0db06a82ec1700a9),(1869,0x1da0dd06d8354170094),(1870,0x7503781b00d706a02dc152098),(1871,0x7e82ec15403f),(1872,0x1fa0eb06e02f0152099),(1873,0x1b60cf06102ec14409b),(1874,0x2000fd07603741b60bb),(1875,0x1d60db05e02ec15a093),(1876,0x2000fd07683ac1b60bb),(1877,0x8003f41b60d5),(1878,0xd70610288132097),(1879,0x1be0ce0570278130079),(1880,0x3fc1a80ce05f82ec15c054),(1881,0x17c07e0358174056),(1882,0x10007f83b81b60d7),(1883,0x3781b80db06a831017409e),(1884,0x75830815e092),(1885,7382851669),(1886,0x10007f83b816e0af),(1887,0x16606b03500dc054),(1888,0x6742cc067029011806e017),(1889,0xff06f02ec16e06f),(1890,0x3781b80db06a831017e0ba),(1892,0x7f83f01bc0db06102ec14409f),(1893,0xed06f036c19a0ca),(1894,0xff077037813e09b),(1895,0x1d60de06d832818409f),(1896,0x7682b4148094),(1897,0x7f03a80de067),(1898,16040935583),(1899,0x5e02dc15a0a9),(1900,0x2020fd06e836c16e0a9),(1901,0x19c0b6057027807e03b),(1903,0x6602f415809b),(1904,0xff077037816e09f),(1905,0xff077037816e0af),(1906,0xfd075037017809d),(1907,0x6b01bc0d6056),(1908,0xea05b01e40d4039),(1909,0x7e82dc15a0a9),(1910,0x2000ff07783a81bc0ce),(1911,0x3f41bc0db06a831017409e),(1912,0x7502600d4021),(1913,0x2e00ba05401b80d803a),(1914,68726389440559),(1915,0x4001fe0ea06f036c1ae0ba),(1916,0x10007e83781b60d5),(1917,0xde06d83601ae0ba),(1918,0xc305b0278130097),(1919,0xb805682a4146088),(1920,0x7c83ac16e0a8),(1922,0x35016c0a803e819c0a803b),(1923,6912925781),(1925,0xfe05d01f40ce03a),(1926,0x6e036019c06e029),(1927,0x2000ff07503781740b6),(1929,0x7f03500fc045),(1930,0xfe07e03580f8067)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2464545,get4 s2464545 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2464545 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc634c81830865 0x1fd420b82770c1d 0x1c8408c8731103e 0x46634c8dd9155e) (w 0xa2c0da81071919 0x21c476c85950512 0x1aa2398c2db0b4e 0x254c16d81191bde)) (q (w 0x169c05182db0e62 0x367474980ff10e2 0xfac2a040a3826a 0x9dc5fb89ce8233) (w 0x20343eb8b750ffa 0x46424246a9904e 0x46609a80a30b5e 0x203c3e489cf0fdd))) (q (q (w 0x148412188549373 0x1f143fb85db0f7a 0x183c13b827d04fe 0x252420b83ad0756) (w 0x249c01a86531252 0xaec4fb4243947a 0x90a3dec7f10f96 0x1fd2121cab3179a)) (q (w 0x105c1218d871c26 0xc044dc87bd0487 0x195c4a485ef0232 0x2abc39087230e4e) (w 0x46674986a91bb2 0x201c2578b0b0c41 0x20046c887c70fda 0x90e4a482429617)))) (q (q (q (w 0x339449182d903e1 0x28f43918243103e 0x8e411a8aaf0e42 0x18432b8e031372) (w 0x2c2c55781190e42 0x28c07f86a91bb2 0xa3208cc1351d26 0x35ec1c084e70342)) (q (w 0x4641678487090a 0xe0427341198146 0x38c414681b303e3 0x12146bd8db3059e) (w 0x28e0518119090e 0x15c4137826b0a7d 0x28f425684b10dc6 0xea406e8d55127a))) (q (q (w 0x1e3c3df883f0a8e 0x20ca08cc8271072 0x14fe40982439d76 0x3a4c08c8dd9118e) (w 0x254a354c0a301fa 0x28c35488c785b6 0x3a4c34c40a381fe 0x8ce2a782328d53)) (q (w 0xc0c18289bf0c1d 0x1ef413b8a3716c2 0x1d043d387770fe2 0x2acc2f789b90466) (w 0x1c8c3938657147a 0x8ce2a78aaf0e42 0x35ec1e880070515 0x3c0476c8487090a))))) (q (q (q (q (w 0x4d40518a57059e 0x105c4a48e128f7b 0x207c6c387f50e42 0x39141198d9b1026) (w 0x8ce74986a90f7a 0x2f5c1c98a431c21 0x1c844868a3d1186 0x1ef6362854f155e)) (q (w 0x1cc47808d0d1d41 0x295c36282330f7a 0x28c74986a901fe 0xe6c39246c5826a) (w 0x366c1c982db0e42 0x386c6c38233082e 0x1b144028813103e 0x169c56342338d52))) (q (q (w 0x2a4729439b94ae 0x1e6424284870d62 0xe4c3eb818f0736 0x11a42728e931036) (w 0x295c1198efb0b16 0x360a1cdc1350146 0x1aa652b8f011db2 0x63c2708917155d)) (q (w 0x204c3e486c58a9e 0x12d40f08b7e8e63 0x13641d383bb0ae2 0x39bc5e683931132) (w 0x8642398929124e 0x1c8451e890d0ca6 0x1c9436187231566 0x2b1a0f0c54f155e)))) (q (q (q (w 0x1f3c3dec393031e 0x3bec2c5846903c2 0xe6c2348e450e62 0x1aa46d988710b4e) (w 0x28c1198a571df6 0x1f1a0f0c1351d26 0x169c0f087ff0f7a 0x11a42c586a91b66)) (q (w 0x28c1198a571df6 0x12bc58140a3826a 0x7860e584f8826b 0x12b41e442338ab6) (w 0xe6e3288601089e 0x13e21e4c55110a9 0x8c20e3c553038e 0x156e65581d1069a))) (q (q (w 0x1806043808906d1 0x1aa610f82250ae5 0x17dc42a81c70bad 0x8ec02b41c78bba) (w 0xde61bc8c1a80af 0x399a398c3e11875 0x124422043e187c2 0x24f61708e448f7b)) (q (w 0x1e624a9c1811bad 0xb842d045038a06 0x26e62618d048b43 0x1ab24dfc00f19f1) (w 0x18468e46ad80c2 0x2c2e03e8d5c958f 0x2d7a00ec01d1771 0x13cc59440218042)))))) (q (q (q (q (q (w 0x4ee63d813a89e7 0x357a184c4170611 0x144c0314b29858a 0x36406b8d6e8a27) (w 0x106423d4b5f853e 0x2dfe16b8d6696eb 0x2c2a5dcc4e31b15 0x21c00e4b0b8302)) (q (w 0x2f5e1628c7e803b 0x78a09dc0130275 0x151c40a41e38572 0x151c290899c97ef) (w 0x308e00786f09837 0x308a61dc5471d75 0x1ff2611c00d0022 0x202a50fc7d7143e))) (q (q (w 0x14ac1e24c7b9e16 0x351c7804c7f991e 0x3c1416b8af899f3 0x33e23aec80f0eba) (w 0x308c6ee875d069a 0x1d7605184c9098e 0x203c57cc3a91835 0x20642e78a57102a)) (q (w 0x230c390475d8eba 0x1d7440d84a30ee2 0x2d9444e475d8146 0x2fcc3ef48c397b2) (w 0x21d45468eb29837 0x63c30880b499f3 0x9f45b384db0bae 0x280c5e48ba504fe)))) (q (q (q (w 0x183c36188e51426 0x1c4c38b869b1292 0x33e25d2c41711c2 0x21ba67cc0a30946) (w 0x30ec4104d05910e 0x173c43a8a571a1b 0x33e605184a319f2 0x1d7468ec4a310e9)) (q (w 0x60c3ef4d4f8146 0x1cec390865715ae 0x128c6a788270fe2 0x60e3ae8cf90146) (w 0x24926a7c1bb19fd 0x252444187210ee2 0x105c25184510d4e 0x2f8c47181bb0196))) (q (q (w 0x33e4051873f15c2 0x2f8c1958d4e924b 0x2b840c18925104e 0x128c3ae8cf90e7e) (w 0x347405141838146 0x60e0c188010ffe 0x295c4198521179d 0x9dc5d288370b9e)) (q (w 0x1d7640f84170fea 0x1a6c50180ad0e11 0x173c41b88e10e26 0x2e4c5f182610b92) (w 0x1d74167834d1a8e 0x128c26384c91986 0x207c40988050146 0x249670387f48ebb))))) (q (q (q (q (w 0x25245bb80cb11c6 0x2b843b887210e3e 0x105c3ae873f1072 0x60c409881f100a) (w 0x205a0c1c0a30946 0x60c41a88231e0e 0x273c30f80088307 0x76230fc18f0576)) (q (w 0x94e0fc81f504a6 0x1fea3aec2771669 0x335c15a4b3597be 0x1adc4554b93855e) (w 0x2e961a48eb09157 0x27ec5e7c2f50a39 0x158442e848d19be 0x335e2638a9b07aa))) (q (q (w 0x392a67cc4e31d71 0x13247648d1d87ae 0x4c41a98d4f80fa 0x33e40998c409aab) (w 0x33e61a58d549883 0x357666b8c41199a 0x15ba6afcea50b51 0x2a0c06e4d6784d6)) (q (w 0xea435d4d6f8a8e 0x362e4e685dc9b07 0x12d425989cd10a5 0x1adc371857114aa) (w 0x62e0c584da8967 0x2ae62b78ab906d1 0x3646264834b0b95 0xb4c65e81bb09f1)))) (q (q (q (w 0x1d2e1d4874a9b3b 0x15c26ebc3ab09ed 0x2fd410b4e1190a6 0x25845c886069c27) (w 0x2f6437f8c729723 0x355466146ff96ca 0x141a719cc411536 0x12c42f286910e62)) (q (w 0x24041514507895a 0x365c3658a169203 0x1ff43f587691da6 0x20623b4c845107e) (w 0x20f26eec8131bba 0x13247644e459ade 0x19a429c85129c97 0x27ec447451390e2))) (q (q (w 0x38d442245438a86 0x27ee6878812911f 0x1e403b80390f81 0x144c7538d390076) (w 0x1c437c4513862e 0x27ec16c859308da 0x6e411b879c8df3 0x1cec50f47c19962)) (q (w 0x1a5c25188bb128e 0x2b41e88a03091a 0x287e20b828d1912 0xf4405587790919) (w 0x1de60998c870506 0xbe439f864106b1 0x1f0450f8779157a 0x4cc37c8f011a76))))))) (q (q (q (q (q (q (w 0x144c2e88e3713f6 0x15e40c184e309ca 0x287e2e78a568ef3 0x31040078da31aa9) (w 0x14b44be8c229a1f 0x357466b8d0f1a9e 0x60c3bc8c41143e 0x27a43fd47798af2)) (q (w 0x357641b88450fd2 0x3b61a280ed11c5 0x4cc55e8e8d0919 0x1746588e409c6b) (w 0x390672682fd00c2 0x27aa2decdd90b79 0x46464883231baa 0x147c39f80fd1656))) (q (q (w 0x39343348e591af6 0xa2c0d481b710e2 0x60c18b82d91b1e 0x4663bc84e70af2) (w 0x20fa4f5c8bb1cc5 0x1a7443d89eb142a 0x1f7243dca030d2e 0x16fe40d88150b7e)) (q (w 0x6a471880ad10f5 0x32c464883230b7e 0xc5c720812b1c52 0x4642bc818313ce) (w 0x253434c487b8ef2 0x16fc20b82db13ae 0x253625785bc8d33 0x20fc3fe8d970fd5)))) (q (q (q (w 0x22ec44d894d1072 0x1c240568a030d2e 0xc8c2df887b0d32 0x4ac7148cb11922) (w 0xc5c4f381191c82 0x4663bc85790306 0x1be234bc4af0e75 0xa1c17e46998ba2)) (q (w 0x1d43358cb10df3 0xb3c64687091a76 0x1a5c3b4883880eb 0x223c2cc870d1176) (w 0x36842e8869900ea 0x1de42bc81830232 0xc5c167872c80eb 0x46603a85790306))) (q (q (w 0x324419189ed1299 0x2bbc71481a9033e 0x1de400986690a3e 0x1d42bc8183062e) (w 0x21c40da8e288d2f 0x3c323b4c013092e 0x20e43fe87eb1da6 0x1da433486970a3e)) (q (w 0x60c18b8d930232 0x1d603a87790af2 0x236c55985991bed 0x12bc2da871f0e46) (w 0x285a08ccda11bb2 0x1fac76989810be6 0x46441c8845107e 0x1de403a8da10d32))))) (q (q (q (q (w 0x8bc3ce8e2880eb 0x16b457788711522 0x46618b85cf0b56 0x122a34bc27b0bbd) (w 0x1aba0f8c2f303e2 0x1c7234cc87d1cb2 0x1de403a81191b42 0x377238ec5790306)) (q (w 0x15e40c180750232 0xd1c65540758ef2 0x1d638e80748ed3 0x1c762a38f0d0fd1) (w 0x1fea2c6cef10b19 0x228238ec83d0e3a 0x35721e2c3c507c2 0x144a1f0c8451b5e))) (q (q (w 0x2da3bcc4e509c6 0x1de4748487b8576 0x209c40f85790306 0x7ec648477980ea) (w 0x1b5c4f588950646 0xa240d484ed0d82 0x7ee2908317059e 0x363c62b81a913d9)) (q (w 0x7ec3f88ce50662 0x15e40c183170a42 0x1de44108559104e 0x20920fdc075103e) (w 0x1de441081fb1a32 0x352a0fdc075101e 0x335c2accd0f1a9e 0x2092360cc41143e)))) (q (q (q (w 0x4646d08ee7152e 0x1d40fd86c11042 0x280a03ac5790306 0x2cac658411990e6) (w 0x13041b0846083f7 0x1b062348b5301d6 0x1b5e01c803b0561 0xd1446f89150561)) (q (w 0x1b5c388813301e2 0x1de616984e309ca 0x169c69483d11941 0x223e7548d5e90e7) (w 0x2d3c2608e5d1919 0x22865a980eb05aa 0x12124a6c25703ed 0x37e24f5c45d1342))) (q (q (w 0x1472501c343068a 0x321c18983d10a86 0x3462182110f3a 0x38d446f84c51406) (w 0x144c71b8e790266 0x150e03a84e509c6 0xdf4501cbdd0919 0x2c0a50fc45d08be)) (q (w 0x363248bc4df122e 0x20fa548cdd9150e 0x1fda581c8391876 0x30ec3fa4d198a42) (w 0x169c10382fc9abb 0x2a4223fc87108fe 0x342c33484a30a3e 0x1e0406081b710e2)))))) (q (q (q (q (q (w 0xc5c3968dad1b1e 0x1d416e86c11606 0x35743fb4a918a86 0x2a442808d949607) (w 0xcc45438dc49523 0x15dc29086c10fde 0x2a44409881b102a 0x27922bbc54300ea)) (q (w 0xd0c66c49e5947e 0x13042628db4947f 0xb4c51f8e9d1523 0x342e03a85770a86) (w 0x16542d382a705ed 0x117c28089eb0b1e 0x11741bf8781034e 0x1f440f387e49abb))) (q (q (w 0x147c2d28ce69abf 0x9940d381f099cf 0x339c2d7831904ea 0x357c2da871f0db2) (w 0x1654230847f0552 0x128c28083610b1e 0x1d454883430982 0x6a461341f19bb2)) (q (w 0x20e43f58ed3087e 0x1d46858d5d03e2 0x7c62bb85430aca 0x1234243807f07b5) (w 0x117c50f8bdd01ea 0x9d627b853e84cb 0x37646c68721147a 0x3d4230839f06de)))) (q (q (q (w 0x7c413284a3098a 0x7c62a180750aee 0x121420884950829 0x161c2408aea84cb) (w 0x7440d3823105fa 0xf2c1c08d2900f6 0x118c0798bd904ca 0xb4c51f8469008a)) (q (w 0x27f40e8807a84cb 0xaa622c836106fe 0x131422b8b6513f9 0xaa413283cb8982) (w 0x1ab2132c2d3147e 0x11a423180f502fa 0x10fe77884e08553 0x279222ccb030fdd))) (q (q (w 0x13dc481843f0662 0x11fe22c8dd90a7e 0x11fc064839f0551 0x279c6d9849710e2) (w 0x137a154c07508d2 0x894435447f9de2 0xe4c44c83a309d6 0xa4295892916ce)) (q (w 0x63c48b44818f5a 0x28dc23f84810f92 0x12066ec84f71cde 0x1f941c98e1d1695) (w 0x15de6ec8c3b0fa2 0xc5c7188d7b05f1 0x14fa2dfc5bf0646 0x9942df8dd90aee))))) (q (q (q (q (w 0x7c41b784690aca 0x9962a1807513ce 0x194c51e86c30901 0x3634390871f0e4a) (w 0x14fc23482a90946 0x99403a84591bb2 0x150c4f381f106de 0x356c6ec824283e3)) (q (w 0x121a121c9fb1b02 0x90a132c48d07b6 0x1b5a0f8c1f10a86 0x139446484e301e2) (w 0x7c40518a9103a6 0xac2154c2d300ea 0xb4c15484571d02 0x7c405184c50982))) (q (q (w 0x122a154cf0100ea 0x139c71083db8702 0x3ac76c8cdd0366 0x13dc1cf846101e2) (w 0x14fc5e88721147a 0x164c0e9836f1bb2 0x28c26284a31522 0xb4c0f882a900ea)) (q (w 0x150e5b282308903 0x23242b2c91511c5 0x130424084570aef 0x1d40f880a3098a) (w 0xb3c28085948903 0x159444e44818902 0x130424084570acb 0x1d40f880a3098a)))) (q (q (q (w 0x120415482428903 0xeec00e84de8487 0x243429785310d86 0x33ec52a8c9f0e4a) (w 0xaa62a787ed0726 0x118407284e30071 0xaa41958a59073e 0x138c07286f08903)) (q (w 0x379452c839f08c2 0x291c6fd44818902 0x8427744818902 0x724298875d0ca6) (w 0xe4c5e289050e42 0x138c07286b08b7f 0x243435d839f08c2 0x120440d84d90d6e))) (q (q (w 0x3612240c1db09ca 0x8433f435f86be 0x148444a84ed03fa 0x2d041af81fd8db2) (w 0x194c38f82a904ee 0x39bc39286c30cae 0x36343908a3d146e 0x21b43ff435f9bb2)) (q (w 0x1184065835f102a 0x14fc51e8275073e 0x363422c8dd90e42 0x1d4234848106de) (w 0x28c0ed82430946 0x391c2df427583e2 0x1f1c71387630f8a 0x2a8c3b8435f8a9e)))))))) (q (q (q (q (q (q (q (w 0xaa61af818f0552 0x1f3a1afc9dd0ee1 0xaa61548dfb13ba 0x1ffc0c78aa30e9d) (w 0xaa615487c90fde 0x3441d3830510a5 0x1aec1b283670a5e 0x24342f784eb053e)) (q (w 0x1adc35f86530cae 0xaec13b839309be 0x1efc3fe87d7031e 0x20e440d87590f1e) (w 0x128c154880d1676 0x9d405181db0486 0xaec3f7427583e2 0x24d441b42a98f92))) (q (q (w 0x1166198829e86df 0x1d4240c501118d 0x27a43f645bf84ea 0x38fc67f46b18fb6) (w 0x34c43e7486d9bca 0x72481ce1b0fc6 0x2e741dd84df03ba 0x2d842b883931132)) (q (w 0x21b4358832b19fe 0x1b0c2f789030a9e 0x1c9c329890d1566 0x1d5c39087230e4a) (w 0x16fc0f880a30946 0x1f5a436c2750486 0x20e43fe87eb15b6 0x16fc436880d1676)))) (q (q (q (w 0x7c60f8824304ea 0x117422f89a11405 0xb4c51f83ca8487 0x9d61698a3f1522) (w 0xd1448a81331b61 0x394c15781d1091a 0x9d416989fd08c6 0xf2e6d2848c84eb)) (q (w 0x38c46588d7b0df1 0x16fe45082cf1972 0x1be61c0837f0795 0xa0c436ce8b05f9) (w 0x131422d800d0156 0x139401e81331c6a 0x1fa456b87fa88b7 0x29043ab48a19016))) (q (q (w 0x241642288a11207 0x245e01e803908c5 0x90c22f83af1d59 0xf2a494c4c31b9a) (w 0xd1c66888930812 0x1c3c44785cb1b22 0x36724f2c4c30b9e 0x7e40d484ed1282)) (q (w 0x367c66f858704e2 0x2f646d0853f1c9e 0x1de46558a3f01e6 0x39542e582d304ea) (w 0x1cd42a289e5068e 0x130c05186c1008a 0x28c2df807503e2 0x9d603a81f10986))))) (q (q (q (q (w 0x21fc1a58d551da9 0xe7c4ce45bf80fe 0xbec25083e90796 0x36842a2825d0a7e) (w 0x30941a48c4115f6 0x27942df82751b66 0x1d40f884c30146 0x3ad420688b28797)) (q (w 0x14fe234858701ea 0x1cb424682f11c49 0x24a44d083af05b6 0x16fc29f8dcd0486) (w 0xf2c66b827513ce 0x7c426180a313ca 0x35ec14743af80ea 0x12340d08afb05e2))) (q (q (w 0x22cc7298917081a 0xebc46380f50df2 0x16fc1e58cd713ce 0x130c05189e504ea) (w 0x347203ac07503e2 0x1da051c07d00fe 0x28c0988e5506a6 0x1ff459a87f483e3)) (q (w 0xebe5ef87ce84eb 0x163a1e5ce91103d 0x31ec402453f8a02 0x81c72c80788d83) (w 0x1b82103c87d041e 0xebc3ea46f98f6a 0x24a61698a3e8ef3 0x15de4948bd90aed)))) (q (q (q (w 0x33345c6852d1e19 0xd2437f8cc31283 0x81c648499d8696 0x279610582fc840f) (w 0x1fea4f4ce1305fd 0x25542da4a1f8662 0x28fe03e89e892ab 0x642045c4170115)) (q (w 0x2fac4f14a419d2a 0xf4a52ac5211326 0xf4e2468485029e 0x1c2252cc3d719c1) (w 0x3c2734a919a8a 0x35461c89c095d7 0x27061d481c3057e 0x2b6442886e315bd))) (q (q (w 0x9bc0c78ab890a3 0x148c42887cf0fc6 0x36a4183872b15b2 0x1d7c6af48519c5a) (w 0x321c24183f70706 0xbdc17f853d0602 0x128c4288da91ca2 0x124c1ed475f8122)) (q (w 0x6840db80791c42 0x11403e82d903de 0x281c7448c8687b7 0x394417b82ff0906) (w 0x319c3af809107b6 0x3aac29e85cb0986 0x331c12b825d13ce 0x24603e854504c6)))))) (q (q (q (q (q (w 0x24412bc46b12b5 0x1f3c0f387e28123 0x214456c85470907 0x128c6d48e2d07b6) (w 0xd3412a89e7134a 0x3ad448a82570692 0x1f404885c70b92 0xf6e630802a8123)) (q (w 0x1aae4e085750d55 0x2f6448a889d06a1 0x330c0588c6a8ebf 0x1abc3af82570dfe) (w 0x44006800f1a96 0x172475a84a30992 0x24604885690b8e 0x2892058c6cb1695))) (q (q (w 0x2442638f0f01fe 0x390c2f888208d97 0x368438e85f1933e 0x1c7449c88368e3b) (w 0x14f4139823d0352 0xb6473f423d9df2 0x14f62358c1c84e7 0xbc417a82730479)) (q (w 0x123424986cb068e 0x15142048dd3090a 0x131c2e585c71126 0x246048807f0102) (w 0x1fb43ed86ab0f8d 0x1aac635423d9002 0x3b42365cb8d0222 0x11f421d851d0472)))) (q (q (q (w 0x23c03c471d8926 0x318428e475f89c6 0x1c743af88519776 0x13242e2835104b6) (w 0x10ec5dc425b89ca 0xd446718ec502f2 0x171c28185631bc6 0x244280858f04b6)) (q (w 0x33dc5f98c728b8b 0x158c6668cc3171a 0x172c2e48a9b0992 0x1d7e261860a8e3b) (w 0x269404885c50e39 0x70c48083668b8b 0x1cac0c780d504de 0x31ac6a58cc3171a))) (q (q (w 0xc8c26184c70dfe 0x15142b0899c86cf 0x1c741b385c68e3b 0x1bfa1b3cc411b22) (w 0x2a6c71985451282 0x364469d83670b92 0x2442e28c41111e 0x267a1b3c0911e02)) (q (w 0x33346618d4b0a5a 0x96c2e485450ac6 0x164c07f84c70992 0xd9c04882d9140e) (w 0x1e2212dc75f134a 0x17160c783a91452 0x1bfc6618c6b1a96 0x1c7625184c3098e))))) (q (q (q (q (w 0x14f438e82731ced 0x2446208d9106ce 0x131c26488c28e3b 0x334c169859101fe) (w 0x2441b3871d04b6 0x1fd470b87008123 0x1f3c3f1881f100a 0xd9e70b8cda84b7)) (q (w 0x278c3ba89cf0fb1 0x1c5432b8ab3177a 0x14b411e8c310e26 0x30c211ec72b04b6) (w 0x17143e3425b951a 0x96c40088050fda 0x2e2432d425b8a5a 0x1f54412818f139e))) (q (q (w 0x173c12d880b0ff6 0x96e04884c30946 0x17163c28d6f0fed 0xb6c425802b0b29) (w 0x31416d8e9b08d6 0x96c380c46b192a 0xd4448a8cca84b7 0x3bfc0ec471d974e)) (q (w 0x1f40bc82311cc2 0x1c7607f82d90e3a 0x150e2a18cc71299 0x10243afc9e719c1) (w 0x173407f85431536 0x8c427281d88a87 0xb642a1807d1daa 0x150e38e85cd01fe)))) (q (q (q (w 0x8f6022825b047a 0x1fa238ecedb19ed 0x40c0f1803f0a86 0x196c32b86250ce6) (w 0x63c15d89cf01aa 0x1fec3ea8825064a 0x173c11e880b106e 0x96c305825b0122)) (q (w 0x1aac3f241e38e02 0x8f63e887f71042 0x368411e85470be1 0x10406a88b4847b) (w 0x207c3fa818f04de 0x368411e87cf0fc6 0x8f6048872b0b9e 0x96e37f86cb1a95))) (q (q (w 0x150e2638e3500f5 0x392c2a1825b1985 0x8f462084e509c6 0x1140f180910b9e) (w 0x96e2e287f0847b 0x150e23f8a330f11 0x39842e682f11b25 0x15142a184a30d32)) (q (w 0x124c1d48d6f133e 0x1be456f454384e6 0x150c3e845c59042 0x173c6d085c51ade) (w 0x96c11e81e305b2 0x1ad4270425b8122 0x150c16c87b48a87 0x96c3e78833031e))))))) (q (q (q (q (q (q (w 0xf6c220425b847a 0xb6424982310b0e 0x353c37f45c584e6 0x13940ec85c48be3) (w 0x11411e825b1882 0x353a11ec1e30122 0x5440aa425b80fe 0x1c0411e41518322)) (q (w 0x12342718ea282ab 0x90a11ec4c707aa 0x55426184650e02 0x20946d08e4482ab) (w 0x2442e78155106e 0x96c11e8ccc8b8b 0x171412dcc4109ca 0x2442e781e302aa))) (q (q (w 0x1b8c6d0856c8b8b 0x20f42a38a69147a 0x130c5f0839f106e 0x78c0aa825b0b8a) (w 0xab20aac0910b9e 0x78e167889d17ca 0x19e4646872f0b99 0x4212dc1d704c2)) (q (w 0x12122e2c4c70992 0x396c2e28d031d32 0xe0412d81d306f6 0x279c0f181a50076) (w 0x388a01dc155059e 0x131c26485c319b2 0xee380803a83c7 0x31042728a9b0be1)))) (q (q (q (w 0x3fa12dc293068e 0x1e622f8c50103c6 0x1b5a21ccde30872 0x10e42728e3d09c6) (w 0x173c12d85f10b2a 0xec780809102aa 0x78c780425b82aa 0xec0aa809104b6)) (q (w 0x389201dc155059e 0x554305834706fe 0xec2618be108ca 0xc4c11582fc8077) (w 0x260c2a14091873a 0x6341b24155831e 0x31ac30f8cf683c7 0x1f1a12dcc731a96))) (q (q (w 0x32a43f244399c8e 0x20ec29488408be3 0x182e29089a28a53 0x36845268bc31081) (w 0x323c41e465b8922 0x171c01d85d48d33 0x20ec6b788348d57 0x36842ec86cb9046)) (q (w 0x3443286ae8df3 0x368c5458cc31a96 0x131c26189530692 0x130c34247858992) (w 0x171457547898076 0x32422e2c4c9098e 0x1e241bd84e7041e 0x1ed601d87850b8a))))) (q (q (q (q (w 0x1ed46d085d91611 0x139c10782f70602 0x17143c4838306f6 0x128c32d803b0f0a) (w 0x3b943b0420f8076 0x1be42e2c9e7134e 0xec3c483831ad6 0x196c10784c90986)) (q (w 0x1b2a107c4a30076 0x176641d88410a46 0x1f475b8349040d 0x204107848514c6) (w 0x175477685c6840f 0x204107803b040e 0xbcc44885ae840f 0xec1078daa8cb7))) (q (q (w 0x1be65dd8eee8d97 0x2f74204861d0e6a 0x118c233817717b2 0x121c01d86cb13d6) (w 0x81c10784851342 0x1b2e49f8824840f 0x236c44185991b75 0x36842bd86fd0e06)) (q (w 0x280a3b0c2070922 0x3744204846308ce 0x172c1a38cd11126 0xec2ea861d0b7e) (w 0x16fe1038491041e 0x175477b47858ec2 0x81c248803b0f13 0x81e3b0820f0f0a)))) (q (q (q (w 0x1a241da83830d09 0x208c1d480dd0da6 0x1d8641a883b0922 0x4ac32d83471921) (w 0x1be42488485090e 0x118c2338bdd02ee 0x12144d0876113d6 0x83c01d8491090e)) (q (w 0xec2ec865b840e 0x1e242df8207840e 0x81c01d865b041e 0x83e1978858840f) (w 0x108c2a884fb10f2 0x26a41d0893f0aea 0x3b321d0c3a901aa 0x128c52645bf9daa))) (q (q (w 0x11bc05d8eb88bb3 0x196e61787bd09c6 0x63c27d88870bcd 0x154426f842302be) (w 0x1ae44c38bad08aa 0x258444d894710c6 0x1af22f3c3a90d02 0x6dc272805714ca)) (q (w 0x1a14249847d0412 0x17544208cd31c1a 0xed41c184e30cb6 0x31042b183a90bce) (w 0x2a2c41a8823047e 0x17643a887870f6e 0xec26184a3040e 0x3bbc3cc8de288fb)))))) (q (q (q (q (q (w 0x196e30e85e78922 0x81c620856300fa 0x278237cc03b08fa 0x1aac3b0c4910a76) (w 0x1aae103847d1cee 0x1aac2b08cf91985 0x81c23e8e770ec2 0xecc20a8dce8d57)) (q (w 0x217c1ea83d3091e 0x1b2a1e9c47d040e 0x24fc40046cb9106 0xec40bb88b28f0b) (w 0x8f23c4c799090e 0x3324147423d89ca 0x352c1d08c6b018a 0x220c43389471d06))) (q (q (w 0x1c0c37d890712c2 0x6c666857b0dfa 0x3a9c00887611a1e 0xd2c11e86ff057a) (w 0x39dc18980611ce2 0x8f4612820708fa 0xc4c738834b0d56 0x11f41038e7700c2)) (q (w 0x378c34246ab8df2 0x1ed624887990df3 0x1b2c425c5450c39 0x1ed441b857b0e06) (w 0x263401d820708fa 0x4be097848c8d97 0x179e2488df10bcd 0x1f523dac5d519a9)))) (q (q (q (w 0x3bec23388659386 0x81c23e84e50bce 0xec3da8c249123 0x81c23e84e50bce) (w 0x1c0c55986d08f6b 0x224430e85450af6 0x179c2bd87050d86 0xec35586cb09ca)) (q (w 0x2e2a2f3c47d040e 0x8f43b086ab99f2 0x81c01d8e771882 0x196a11ec5e708fa) (w 0x11f41038b8b0ac6 0x196e01d85e7047a 0x196c04087b507a5 0x1e2437c423d847a))) (q (q (w 0x1fc23e82070f32 0x2a5a103c03b047a 0x1244420852d1096 0xec2f3847d040e) (w 0x15bc10f8ce88077 0xa3a103c54710de 0x1c68d423d97f2 0xaec00443d39c06)) (q (w 0xd247434009831e 0x10141be826488fb 0x1fc1ea8ce08bcf 0x1b2e53584fa8cb7) (w 0xad2363c6c71069 0x17320eac34d03aa 0x85c5f346f98696 0x179e2f3848c8ec3))))) (q (q (q (q (w 0x7e40dd82b711cd 0x374409478983e6 0x136472489928f6b 0x1fe2425c83b102e) (w 0x32c0dd8887056a 0x1a8c3668b6b10de 0xeac1d687b70ea2 0x22462a38417154e)) (q (w 0xec2ec84a31095 0x220c3da88148bb3 0x34123dac57b0e06 0x212e40287ed114e) (w 0x1fd434883c50ec9 0x9fc13b827d000a 0x2f2436c884b0cfe 0x14c40d689f2878b))) (q (q (w 0x36406b81c717f6 0x83c5af41ad8756 0x83e2118575057a 0x6ec4378a310f9d) (w 0xd3415782b5059a 0x114406587031106 0x105c2bd86fb128e 0xec03a85d89097)) (q (w 0x224e01d80748bb3 0x25f2045c3930115 0x224245ac8410a52 0x205c411898111b6) (w 0x33d2448c83b1082 0x218c22785510842 0x72406b80d917f6 0x219c4a38791053e)))) (q (q (q (w 0xaf413b85850df6 0x1e8c39e87ef1c16 0x29340c144218ee6 0x128c26185d91882) (w 0x10843ff45d98076 0x6b45b54901901e 0x105c3818883114e 0x15ec37d89471742)) (q (w 0x23264648b8c835b 0x330c01d88751845 0x17642618d4b0946 0x3382261c4c9098e) (w 0x14c44f9437d86fa 0x230459885dd0d52 0x15fc3818ab30dfa 0x17741818362898f))) (q (q (w 0xb92264ce7510a6 0x86e18183630436 0x51473a84c710a9 0x251c2f788e51792) (w 0x1bf437d87071182 0x12c420b82bd0afe 0x51426442e5895a 0x132662487f6898f)) (q (w 0x23042f78b31098d 0x176620b86fd0e0e 0x333a354c7b5102d 0x83e1d583ad041e) (w 0x245601d8c410d51 0x240477185630f69 0x130c4098449047e 0x250648a803b102e))))))))) (q (q (q (q (q (q (q (q (w 0x273c67a804313a5 0x219c77187ef15ae 0x1c0c37d856312c2 0x204c39e857b0d52) (w 0x1dcc25886070bea 0x250425687a3047e 0x10e48a87ff0986 0x33d2354c03b102e)) (q (w 0x1bec44188671bae 0x245615e85850e06 0xd244a0c4c30b99 0x253412e8c90929b) (w 0x2e64708494d8692 0x212c2a2850692a7 0x19fc13b87f51dc6 0x20cc40289b10a42))) (q (q (w 0x1b64483823f0f5e 0x1bec4a38bc90dfa 0xf12283c4170af6 0x83c68c84eb0a56) (w 0x241c20b84511096 0x239437d894710ce 0xeac43786fd1182 0x151c5e6888314d2)) (q (w 0x83e2bd87031566 0x32945eb82070399 0x18dc31e80590a42 0x2f3410784b100de) (w 0x241c11f854710de 0x229c5e486fd1566 0x251c23984c30a0e 0x15ec38188830df6)))) (q (q (q (w 0xec224894d0306 0x3452107c6a9082e 0x32c3fb8ee3069a 0x2042288b67035a) (w 0x1c14361823f00fa 0x2f2437e88c111ca 0x1ecc20b86fb128e 0x1fdc19285d8835b)) (q (w 0x1bf446088e51dd2 0xab459c82b4878b 0x279c663834d08a3 0x12c442a83c51dc6) (w 0x1ecc4038b31035a 0x11cc28388a7041e 0x8fc03e80810986 0x1c0c44186fd1182))) (q (q (w 0x15ec37d89471792 0x1aa420b894d0306 0x21520d6c03b0892 0x113c1d288e5098e) (w 0x9dc14f80d905ca 0x1fd459882bd064a 0x1bf446087af100a 0x2f2438385ef10ce)) (q (w 0x105c2bd86fb128e 0x2fec1c6839a81b3 0xa4107c27918e2 0x1fb459882bd140a) (w 0x230447284170892 0xb9619282e48737 0x15ec38189611b05 0x158c77180d9074b))))) (q (q (q (q (w 0x25342618183035a 0x8fc01d84490d52 0xf162588c36835b 0x131e26183491a91) (w 0x10e487803b0085 0x1b6c34887310ec9 0x12b425887150bca 0x224447789810a46)) (q (w 0x20ec3db87870892 0x60c62083491082 0x11240d68043106a 0x10e11f803b08e6) (w 0x182a0d6c94d098d 0x131e02188211dce 0x29a414f839f195d 0x1c0c37d888310ce))) (q (q (w 0x1fbc13b82bd0b0a 0xec40987ff1c16 0x541be45079442 0x6b428384c686fb) (w 0xdf41d845078af6 0x219c14f80cb1166 0x9dc2bd83250df6 0x141c4038ee90fee)) (q (w 0x131c261807d0102 0x33b437e437d835a 0x33cc67083bd0a8a 0xdf41a68ee3198e) (w 0x1f426181ad098e 0x3ac23845078102 0xe7c295c8b308ba 0x3b8c2a2803b09ee)))) (q (q (q (w 0x1c0c28388831066 0x130c263837d0af6 0x1f452c807886fb 0x141e2878b9e898f) (w 0x13d401f81a90f11 0x1aec1c983bb13de 0x1f7c4b08c8304aa 0x1bec433829d10d2)) (q (w 0x1c0c15e832504ee 0x3b8c3f8881f0af6 0xec07f880f1002 0x6b41be80430ac6) (w 0xec4459450f8986 0x117407284708bb3 0x139426383b11166 0x143c57d85030076))) (q (q (w 0x2040d6837d0ac6 0x30ec41a41ad8986 0xdf641d803b102e 0x139401c44c7835a) (w 0xec423888b301ca 0x2bec28180811df6 0x2534263803b0ac6 0x6b426180431046)) (q (w 0x3524131861c8073 0xec03a80390986 0x205c30588148073 0x3962a5860a8087) (w 0xd40188a230eed 0x201c19287f6835b 0x143e2568ba0898f 0x180c2eb80d70015)))))) (q (q (q (q (q (w 0x182e4f187dc8017 0x30a2073c0e71595 0x105c02c81a9115a 0xaf426488468c6f) (w 0xec3da83170c6e 0x9b4293856e8993 0x1324128880e8c6f 0x12b421042518076)) (q (w 0x1fbc2a3891500da 0x1e8c3b988130ffe 0x2494402406d8e7a 0x10862bd86fd082e) (w 0x18cc290820700b1 0x21bc1e281cb10aa 0x1bec4a38883114e 0x2acc2a38bcd082e))) (q (q (w 0x31fa103c57b0e06 0x9fc13e85df0d1e 0x229c10387ed0cfe 0x239421085471bae) (w 0x230436c8883128e 0x1bf438186fb120e 0x1b420b857b035a 0x220c51b81fc80db)) (q (w 0x21a437e8703120e 0x207c13b83250af6 0x203c40087f11dce 0x11cc128806d0eee) (w 0x2cc4107406d8076 0x1e0c3a6867f0052 0x230420b88330f66 0x7f642a86070d1a)))) (q (q (q (w 0x1ecc3c184730aa6 0xf1437e87051066 0x105c2bf86fb128e 0x7f2103c03b102a) (w 0x1c1437e87b30f06 0x105c37d8947078a 0x20cc239820703c2 0x20542bf87031106)) (q (w 0xeb428741fd8076 0x1bec4a381fd040f 0x1fdc77488330afe 0xec03688151042) (w 0x15a437c8b8a80db 0x6a40398c2883fb 0xec40b852109da 0x60c41189071182))) (q (q (w 0x14942ee420f8076 0x18dc11988550ada 0x2cac74f42518a8e 0x24c13d8d7716be) (w 0x375c1288bfb027a 0x151c5348233146e 0xf146cb87e7062e 0x195435186cd0dc2)) (q (w 0x1edc3c38751041e 0x105c41a87f91076 0x7f41fc8823102e 0xe4036803b0306) (w 0x21c4727413d8986 0x2e414481b70366 0x1f4c3f383171b5a 0x4f415b82bb0572))))) (q (q (q (q (w 0x1fe401c84c303fa 0x1b601d806d0306 0x371c0d1822b042d 0x23ac095813308a2) (w 0xd1c76a83171922 0x130c01d813d8e6a 0x27d20fec06d0072 0x204c2bd86fd120e)) (q (w 0x2d440e6420f8076 0x1a4428581ff05c6 0x9f42ed80050c72 0xec3da41ff84fe) (w 0x9f45db81fe8467 0x8ca0ffc6ed04fe 0x352a107c20f074a 0x7fa119c5691dc2))) (q (q (w 0xe3450b8ca50042 0x1d046ba852100b2 0x208431b87770f4e 0x17bc437823307f2) (w 0x241c36c8ab31106 0x1bf438186fb0e0e 0x3b9c40f88010af6 0x7f4107880f1042)) (q (w 0xec01c84c308e6 0x4f2010c06d0526 0xe403681830986 0x2062010c0210076) (w 0x236c01d88151302 0xec3f785830dfa 0x35c05a406d921e 0x1854638829f10f2)))) (q (q (q (w 0x14dc1c685e30bf6 0x236c46084171662 0x1b6010806c827b 0x20943f889851041) (w 0x3522036c02100da 0x1b401084c3068e 0xec6ed881880db 0x7f6487802100da)) (q (w 0x840fe8ddb1049 0x22c41d406d80da 0x1b441188171082 0x2f6a010c0210076) (w 0x17dc2ef800b01ae 0x168c5e7400b8bf6 0x308c1ea885d091a 0xec37c85cd0b8e))) (q (q (w 0x2af2036c4c30072 0x223c045c07710e6 0x28c0fec13106a6 0x15845d28c2303ff) (w 0xe4261803b00da 0x168c106851c80db 0x83e1ea885d1cda 0x21c2119c6f91986)) (q (w 0x26fc18885af0432 0x8a40a2885306c6 0x2cc410382bd078a 0x31cc6d1800d0022) (w 0x105c2cb82e10072 0x342419188e5128e 0x171c119820f0986 0x17bc37d81ad0b9a))))))) (q (q (q (q (q (q (w 0x15ec37e88c10e0e 0x1be4010806d0072 0xd4c04542338986 0x330c045c0a30262) (w 0x8a474b84f884a3 0x440078207078a 0x239420b8c73001a 0x22c171cdd71182)) (q (w 0x130c01c85cb04a2 0xd2c1718cc28117 0x1bec44189470116 0xe42bd86fd0e06) (w 0x8cc2b0854500da 0x4c4244406d8042 0x35c437f887107a2 0xa4c1a38a9b1a72))) (q (q (w 0x2a6c0ff8d4a8117 0x158410785c683ff 0x352c1a581fe841f 0x130c045820f00da) (w 0x3332036c0210072 0x7c401c8a9b131a 0x22e03684c30042 0x8a4016801b0279)) (q (w 0x28ec006800f0022 0x51437d8867082e 0xaf419187070bde 0x160c37e88c11426) (w 0xd2c666803b174a 0xd2c036803918e6 0x158430e408b8116 0x84261808b027b)))) (q (q (q (w 0x7c437f408b80da 0x7c614983471536 0x123409984e30031 0x22c2ac83d509ca) (w 0xe4261806d03e2 0xd2c0fe40198042 0x1b61078b8b0146 0x123409984e30d79)) (q (w 0x1b435583d509ca 0x8401c84c30032 0x22e1c383748033 0x2c31681230435) (w 0x9dc14f80d70bc2 0x2c1c68a128017 0x51433184171662 0x1fd471582bd1182))) (q (q (w 0x230447287af100a 0x181c346839a8017 0x28e192832d10aa 0x72c27a82e51741) (w 0x1c140518791122a 0x1bf446088e510ce 0x15ec37d8947040e 0x22c4434123857a)) (q (w 0x24045fd84ad0896 0xa7c0e581c901ae 0x1bf437d886715a6 0xaf413b88130b0a) (w 0x1cf43d187ff0fde 0xef40ae83230076 0x641a88c05091a 0x22e26189410072))))) (q (q (q (q (w 0x1bf446080731771 0xd446028ce30af6 0x22c00c80210072 0xeb448a40739282) (w 0x1ffc3f7881309ee 0x151439e87a30ee6 0xec2bd87031106 0x216413d898e8117)) (q (w 0x81c6eb84f90146 0x1c1437e879f100a 0xf1443387031106 0x105c2bd86fb128e) (w 0x3640e2800a8147 0xc945698e750246 0x1c1c2f78867057a 0x105c37d8947078a))) (q (q (w 0x230447280a304ee 0x1fd2005c57b0dfa 0x1414239800b127e 0x15ec38188830a8a) (w 0xec00c808b035a 0x308a005c02100e6 0x15ec38189611b06 0xec2e6834f1986)) (q (w 0x3afa039c4c30072 0x1c0c44180730a8a 0x22e01d800b0af6 0x330c27185151d9d) (w 0x1cc6c184c30072 0x15ec045870312c2 0x257a005c0210016 0x1aec1c983a71a46)))) (q (q (q (w 0x1e9c3a082bd15a6 0x200413b815d101e 0x1bec433881f12c2 0x1fc401d857b0e06) (w 0x2c00c80391a96 0x2ca416587de80e7 0x151427c81bb055a 0x220c6a5834f0b9a)) (q (w 0x1cc40f857b0e06 0x2e00584c30072 0x169c4968733051d 0x141c42f848d0a3a) (w 0x15841ea85c700fe 0x8400c800b00e7 0x782045c4c30072 0x4f400540a38aa6))) (q (q (w 0x60c01084c30116 0x245a005c03b0032 0x661a58da30022 0x138c00c8b01122d) (w 0x39b410683190f3a 0x2c2b48afa8033 0x179c45940218072 0x268a045c17d02f2)) (q (w 0x22c01040d79b42 0x130c0058039184a 0x1a1c27b88128043 0x15141cf87031106) (w 0x15ec01d800b15f6 0x145409789168117 0x26e41eb80d989ca 0xe400c8c250116)))))) (q (q (q (q (q (w 0x84261800b15f6 0x6428185d88117 0x3094045817d0042 0x6600584c30072) (w 0x5640bc817d1771 0x121c24683d10942 0x646a4803b02f2 0x130c01c8c250042)) (q (w 0x151c02140198016 0x2b32021c8151026 0x22cc22e8109020e 0x1c0c4b0804314c2) (w 0x130c005803b0af6 0xec23882428087 0x10e00584c30086 0x10c683835115f5))) (q (q (w 0x2c261807f0072 0x32435640438032 0x354c438849701d6 0x102420684851166) (w 0xec01c83470e6a 0x130c02180190016 0x1d7c202852a8117 0x1fc021808b020f)) (q (w 0xec00c800b0986 0x10c10780728087 0x10e00c84c30072 0x2bea045cb4b0fc5) (w 0x1872084cd07174e 0x4be26181238086 0x10c097854501ad 0x10c00c803b19ae)))) (q (q (q (w 0x6468381228087 0x6602184c30016 0xdf2021c13104c9 0x2c4521406d80da) (w 0xe4261806c8163 0x205c45a806d8032 0x1aaa06bc0190076 0xe401d80d719ae)) (q (w 0x422036c06d0032 0x130c010807f020e 0x86036803b0016 0x35e57d85030761) (w 0x13dc36986890d75 0xec40b80d70a8a 0x2bea06bc39f106a 0x26e40be83d701b2))) (q (q (w 0x130c5c580d71166 0x1b400c800b0072 0x130c01080730042 0x1b1a039c06d0072) (w 0x2104261861d0a8a 0x35e1cf801900e6 0x337c2508ecb18ed 0x237c42f865b0252)) (q (w 0xec54d856107aa 0x22cc0be8d488077 0x1b401d8b8b01ae 0x1cc01080390032) (w 0x38a2005c00b0986 0x2bfc40c40199b86 0x2e449800a8043 0x44006800f0d5d))))) (q (q (q (q (w 0xee1a385ca8073 0x1b65ec8b651191 0xa7a039c2bb0fa5 0x323a06bc16102be) (w 0x107c61f40d98a92 0x31c11c8062820f 0x1382084c28b1912 0x1ad41dd801d803a)) (q (w 0x48e34e88c112c2 0x21d2094c4191061 0x452097c82712e2 0x31c16d846b1a3e) (w 0x2640a4886a827b 0x9a41938bc08307 0x6cc0e881f4835b 0x7861e58826838b))) (q (q (w 0x7c620c84171039 0x135a0fec3f50939 0x13ea0ffc4d10016 0x7fa103c57b1172) (w 0x2a14557420f82fe 0x4540898a408437 0x16540f581ed055a 0xb54062846b196a)) (q (w 0x15e02b830a8227 0x329410f81dd0bfd 0x5b208ac4ed0ade 0xe820eec681128e) (w 0x8ce51e89490cae 0xe62128c52f144d 0x3d422180150932 0x104c5f040f5964a)))) (q (q (q (w 0x3d4132c07f02fe 0x102c44b426988ca 0x119416c859285c7 0xb8e23282e285cb) (w 0x204655866906ad 0x104c01e849907e6 0x2b82193cb9b06ee 0x1b5c26a8cab0102)) (q (w 0xfcc1cb802b0cd2 0x1c6f780628057 0x117456080c70056 0xb8c07880f3064e) (w 0x119417285cf0b12 0x2b942d38dee8057 0xb8c134802b064f 0x20a2015c2e50b12))) (q (q (w 0xc9c63e42698952 0xae17285890056 0x12a4474835d1231 0xcc452987f31a32) (w 0x20cc290856c864f 0x1c8c51e8ab309ee 0xc9c2db43518e42 0xaa193cdd906a2)) (q (w 0x994592402b96fe 0x11740bf80f484cb 0x2d7422c40f588c2 0x22ec33986570eae) (w 0xac45f43518cde 0x12a43f9402b88ca 0x54c0b7819086bb 0x5be21e8d9882a7)))))))) (q (q (q (q (q (q (w 0x1f2a1bac93d0f21 0x7c457a437d932e 0xe8619887f28737 0xe9659d893d1bd5) (w 0x7c61cd81f1101d 0x26d21cdcc930ff5 0x63c25483ad9546 0x1f543fd8845105e)) (q (w 0xeee4868b628763 0x195c4a48b150f49 0x20021e2c9510e42 0x36241e243d592f6) (w 0x29454843c5908a 0xf143fd440b8e12 0x104e4de8104878b 0x20ba1e2c3c50fa9))) (q (q (w 0x2992210c8450952 0x17424f44518f82 0x1114221802707e2 0x114600980bf08a2) (w 0x15c222cc3f1093d 0x2acc51683b909ea 0x1adc35c8643121a 0x9bc020818f09c2)) (q (w 0x7760ee874a8913 0x12943fe800b0fe5 0x2c3df44a1895e 0x14446ab44ad8f56) (w 0xe742b382fd10da 0x23441744c3990e 0x134640884c98726 0x23e419d8bcb0bf1)))) (q (q (q (w 0x32b445d85310a5e 0x138405986b50d66 0x2b3226ac3931226 0x13544898803015a) (w 0xe4c3d5877b0e8a 0x5cc52044d5831e 0x5ce16d8a6d169e 0xb6c09e80c501d1)) (q (w 0x32fc3f540e988ca 0x264441744d796c6 0xf1441244f58726 0x13de5bd8444878b) (w 0x321c27284510db9 0x220c426445188ca 0x2284251865917c2 0x1fa43fd81c3120a))) (q (q (w 0x11141f88ac08a07 0x114436e80bf0a0f 0xf8428184e509c6 0xf161e2883708ca) (w 0x29da1f0c5d11839 0xf161e2845185b2 0xec61e280750761 0x128c1e2c9171a95)) (q (w 0x3c00685b9123e 0x26645bb45038022 0x129451540d581aa 0x3c00887808a1f) (w 0xafc2444515801a 0x31cc661846918d6 0x48a28ac5151186 0x10bc298852b8a5e))))) (q (q (q (q (w 0x106428a839312ea 0x2fc437880750cda 0x1456007800d0022 0x5b229bcab31695) (w 0x16262528559968a 0x14546a5800b0cda 0x379c6a845d99986 0x14546a58cc30bb2)) (q (w 0x107c25c8aac8a2b 0x314c25c85188bb3 0x14542bd8b8a8a33 0x17e603686ee8bcf) (w 0xf1230ec8610b5d 0x1bba1e2c4a3095e 0x2d944a785b9135e 0x44007800d17b2))) (q (q (w 0x341e286fb1176 0xf162f38011001e 0x179e28a89771715 0x45c23d83e30b31) (w 0xc3418782f90bee 0x12dc30185e70602 0x8a400d802d1986 0x107c0078011001a)) (q (w 0x19ec46d800b0cda 0x15ec37d89470dfa 0x14545c583c51aa2 0x17418a8b0e87c7) (w 0x3c00689e9026e 0xcb419783e2862b 0xf146a883230dfe 0x1b6036871c87c7)))) (q (q (q (w 0x19a21f1c1db07c6 0x23ac0128137029e 0x44007800d062a 0xf8c36e806d004b) (w 0x76c008800f001a 0xc8c1e28d510016 0x1b60ed806c862b 0x1b4191800b0049)) (q (w 0x3092012c3c51aa2 0x2f64036c96b1d5e 0x3c008800d007a 0x14545c583151a96) (w 0x2f541fe8b74862b 0xcb419781170c06 0x1bfc1f282f90bee 0x16642178301061a))) (q (q (w 0x10642ce8c5b1cf6 0x236c33d83150de2 0x33342bd86fd1182 0x6c0168323004a) (w 0x44007800d0452 0x2c33685151716 0x2332012c3c51aa2 0x3544005866d0832)) (q (w 0x14545c582bd078a 0x44007800d0bf2 0x1e046a5431583b6 0x31ac21d8c73020e) (w 0xc7465a828f1c2a 0x2c3368ae5036e 0x1bec4a383150de2 0x441e28d510af6)))))) (q (q (q (w 0x14545c5800f001a 0x96c47b8916820f 0x26fc6358bed031e 0x4dc65a8e15015a) (w 0x6dc18e83d31c06 0x1bc4005806100ba 0x15ec38286c3062a 0x3400883c51aa2)) (q (w 0x41c28a8b8b001e 0x329418285fe84b7 0x63c4d5879106ca 0x385463582b718e6) (w 0x6a43498cb503de 0x150402c8d2b07be 0x26fc01c8b2115de 0x6c5b285af0a3e))) (q (q (w 0x2c0ed8229006e 0x241c18a86f1004a 0x17bc37d88670dfa 0xf146a8857b0e0e) (w 0x2e2c007800d0022 0x96c13881070a2a 0x2e2c01287a0820f 0x290408540258a2a)) (q (w 0x9463582d7018a 0xdc5ec81070602 0x1c1c2f783150de2 0x3c00680110af6) (w 0x12c5151716 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,0x332042011004800c004),(3,16980213949),(4,0x11802b80dc032014),(5,2089179),(6,0x6702b813c093),(7,0x6702b814609e),(8,0x67030c15c09e),(12,0x1f20dd06a02f0148092),(13,0x610288124005),(14,0x16002600b0050009),(15,0x11402a007002a012),(16,0x3f01d40d405401b80a803b),(18,0xfd06702b815209e),(19,0xf905e02b0144094),(20,0xd0815406e013),(21,0xfd07c835c1aa0a9),(22,0x610288124007),(28,0xea06702b813c06a),(29,0x10007f83781760b7),(30,0x638308144092),(33,0x3a81bc0db067030817609f),(34,1245321),(35,1376393),(42,0xd404e026012c08402c0110070024004),(43,0x10007e83741aa0bd),(44,8121049124),(45,8120729636),(49,13691617436),(54,0x6b835419c0c6057027812c079),(55,0x32a04e0170078020006),(56,1024085),(57,0xf804c01e0072037),(58,16711901396),(59,0x61028813e092),(60,0x6102bc144092),(61,0x678308144092),(65,1450155),(69,0xb802a00dc066),(70,1024068),(71,0x6e0354188093),(72,0xcc05d82b4134094),(77,0x11a02d0070036017),(81,0xb3019c06e02f),(88,60480052191273),(90,0x11400e006002a012),(91,0x22c05600f006002e012),(100,0xd404e026012a092),(106,0x7f02b815406e019),(107,0x26c03801b80c804201f),(108,0xb501fc0d604a),(109,0x22c03600f006002e012),(110,0xb301ac0ce057),(111,0x22c05601b007802e015),(112,0xc2051027c132097),(113,0xc205b8288132097),(114,8121049167),(115,0x5f02dc13e099),(116,0xf906b8354132088),(118,0xf905d82dc13e093),(119,0xde06b831813e093),(122,0x7e83601ae0d5063031416c098),(123,0xd604f026012e092),(124,0xd605b0278130097),(125,0x6b02d8136097),(127,0x7483781b60ba),(132,0x1da0d506602f01760b8),(136,0x3e41ac0d505b02a0132088),(137,0xf906a82dc152099),(138,0x1700b201b80d804c0138070020004),(140,0xbf815c0aa014),(142,0x6c40bc05b01d808003e016),(145,0x1550260110058028),(148,0xfe06d01f80aa053),(151,0x1fc0da06b01f80ce055),(154,0x17e03f81ac0ce057),(157,0x1fa0da066028c13809b),(158,0xf906a8274132088),(162,0x55028005702a80f807001d),(168,0x6c035414209e),(169,12684894363),(170,8389484569),(177,0x23005f01c007c032008),(178,0x6a01fc0de054),(182,0xab019c0b6057),(183,0x3641aa0c506102fc14409f),(184,0x1f80ba05b01fc0f803f),(185,0xf906b82dc132088),(186,14966595740),(193,0x9804201e80cc05802200a804000c004),(196,0x23005501c0074032008),(197,0xb0017803a019),(200,10805821596),(214,0x14001d80bc052019),(216,0x12401600a004a022),(220,94569275629730),(222,0x13603f80dc052023),(223,0x67027010805202700f0048020004),(224,0xd0816c086032),(226,0x1d00b805b82a4146088),(227,0xb3019c09c04c02100b003c01c009004000c004),(230,0x24c03601700a004e022),(231,0x24c06601700a004e022),(234,0xff05b82bc146096),(235,95668787273890),(236,0x5b02b814e0a2),(238,0x6702d815c052019),(240,0x7f03f01ac056),(241,0x14001f00f007001d),(243,6308569113),(248,0x6d03581a8053),(253,0x7502b81560a5),(254,0xed06e83681a809c),(255,0x6f835819c09e),(258,0x12a03500b8056025),(259,66527366266918),(260,0x1dc0ec075832815e0ad),(263,0x6f835819c097),(266,0x7703b01d60ca05d02b81580a2),(269,0xb881fc0dc03b),(272,0x14003680f807002d),(276,0x610288124011),(280,0x1d00b805702a414c088),(281,0xd2819c0ae03801b8064020004),(286,0x5e02500f206c),(288,0x12a01d00c4056022),(289,0x1bc0db06c035c16c098),(290,0x26c03801b80c806202f),(296,0x1840368070020004),(297,0x3a01700b60548290144088),(299,0x8003e41aa099),(306,0x7c835c1aa0c505b026012e095),(308,0x6d01fc0cc05f),(312,11879694508),(313,0x7c82ec15a0a9),(314,0x7f03f016c036),(320,0x2100e806c033011004800c004),(340,0xd405b02600a8039),(369,0xf906b835418a096),(370,0x10007c835c1aa0a9),(373,0x4e80fa04c02100f807602a00d004000c004),(381,0xdd05f02ec15409d),(388,6107619413),(389,0x8003f41d80d5),(392,0x3e013007a03a0160070020004),(403,0xea06d02d80fe046),(404,0x7e02700fc0740360170078020006),(410,0xbf01fc0bc01f),(413,0xbf01fc07601f),(415,0x5f826c07f01c00dc06401f),(416,0xab016c0ae046),(424,0x2820f906b83541740b603f80e006e032),(425,0xeb05f02ec14609a),(426,0xf906b835417e09f),(430,0xda05b01fc0be036),(431,69825297080345),(432,1687751),(435,0x7d02b80ec06e019),(439,25503432806),(442,0x4d81fc0b601d80e006e026),(444,0x6d03381960c5),(446,0x16006b02600bc056),(452,0xaa015409c02e016008803c01c009004000c004),(456,23891640397),(460,13691822274),(461,0xfc05d02d807a036),(462,0x6602ec148094),(464,0xda05b01fc0b403f),(466,0x7f02e816c03f),(470,0x7f02f016c06e020),(471,83571407560728),(472,0x3f81f80f906c02d813007c),(473,14362927298),(477,0xd28110052019),(484,0x6200de0670170078020006),(485,0x7e03580fe056),(489,0xfd06e033015a094),(490,0x1ac0ba03f80e806e019),(493,15638159557),(496,0x1fc0fc07c8360152099),(517,0x1a80b80540288130097),(521,0x4601700380128080032008),(522,1712332),(528,0xfe07e03680f805f),(532,0x6240b405602a014c084012),(534,0x16402a814c048015),(537,0x3a81ac0ba05b02a00fe067),(540,0xba05b026007e018),(543,0xb003a813006a),(552,0xfe07e03e41b00a9),(556,0xfc06e836818a09c),(557,0x1d60db06b833818e0c205d82e416c098),(574,0xff05e02ec15e0ad),(575,0x16007502600d405e),(576,0x7c835c150099),(577,92369178116190),(580,56628607262745),(585,0x6e836c1aa0ac),(592,0x5b017c0ae036),(598,8456454161),(601,0x6900fe06e026004000c004),(609,0xed06602ec1580a4),(611,0xea05d02d80d403f),(612,0x7e03680b4055),(615,0x7f037c1b40d6),(616,0x7e03681a805a),(617,0x1f20dd05e02b014409d),(618,0x7e836817007f02d015407c019),(619,0x5802900fe054016c088019),(633,0x59024806c01b80cc058028),(634,0x15407e03680f8055),(635,0xdd06c0354184094),(641,0x2fc0ce05702780fe03e),(643,0x1f20d806b835419a094),(645,0xb505280dc06b02d013808402a),(646,0x7e837017606d),(647,0x5b02b814806e019),(649,0x7f03f41f20eb06d83081760a2),(650,0x7c833815c09e),(652,0x7f037016c0ae016),(660,0xfc07c03a80f006d),(661,0x1550368110058028),(665,0xb801f40dc02d),(667,28522168361),(670,0x10007c8354152099),(671,0x8003e41b00a8),(673,3407904),(682,25636626511),(684,56631157809239),(685,0x3fc1d00b805b82a4146088),(690,0xf906702dc13c096),(691,0x6602b0136095),(693,17047609503),(699,0x1f20ce05d82dc15209e),(705,25233924151),(708,6912958551),(710,0x5001d40a804c01a8078038),(720,0x17e05b01fc0ae03b),(733,0x17e03f81b80bc03b),(734,0x17e07501fc0bc03e),(735,0xff075037813e09b),(738,0x3f41d40df06e02e813c09b),(747,0x30a042011004800c004),(748,69825901322327),(749,0x312042011004800c004),(750,0x31204c0160070020004),(751,0x31a042011004800c004),(752,0x322042011004800c004),(753,0x32204c0160070020004),(754,0x33204e0170078020006),(756,0x7f035819c0bc026),(757,3022942),(758,23690313776),(759,3547457),(760,0xea05401e40d806a),(761,3121521),(762,3252489),(763,0x30804c0160070020004),(765,0x31804c0160070020004),(766,0x32204e0170078020006),(767,0x2600b00500250110070020004),(768,0xa000f0070011),(769,0x30a04e0170078020006),(770,0xfd07683ac17a0bb),(771,0x31804e0170078020006),(772,0x6600b405602a014c084012),(773,0x17006a02a00d8054),(774,25502392380),(775,28253503538),(777,3252501),(779,3186967),(781,3252503),(782,0xfd075837017809c),(783,0x5701d80dc032014),(784,0xbf01fc0d6057),(785,3449113),(786,3514649),(787,3547417),(788,0x30a05a00f0070036012),(789,3219739),(791,28723265586),(794,3252517),(795,0xb801b80d602d),(797,3252519),(799,0x6702b8148088016),(800,0x6f82f017609f),(801,3449129),(802,3481897),(803,3547433),(804,3186987),(805,3219755),(808,3514711),(809,3449189),(811,3449143),(814,0x14001e00e005e027),(816,3383611),(817,3416379),(819,0x7d03600ec06e01a),(820,0x7e83b01b80bb),(821,0x6b026c130097),(822,0xda06702b813c05a),(828,0x5f82a014e0a2),(829,3416411),(830,3514715),(831,27985068082),(834,0xf806e03581aa0c4),(836,3514697),(838,3219787),(841,0xc205d028812403a),(842,0x1ba0da05e02ec154092),(843,0x634084037019808800c004),(844,0x2d40fc07501f00dc04a),(845,3449173),(847,46734747664434),(848,0x6702f015c0a4019),(850,0xbf02fc0fe06e),(854,0x5f02ec15a094),(856,0x2e816c0a803f81b80ce03a),(861,22012403782),(864,0x7f03f017403a),(865,3514721),(866,69825901060121),(869,0xbe819c08c026),(871,0x7f037019c07c026),(872,24697086062),(875,0xc205c02dc144092),(876,3416427),(882,3023201),(883,0x3b81d60de06d834019e0c6),(886,27716632626),(887,0xc205b0288124036),(888,0xd40610288124054),(889,59379936526368),(890,0xb201f405a029),(891,0xce03c01d80dc060029),(895,0x1fe0ce05d82b813c036),(896,0x7c836c1aa099),(900,0x5c02a0144094),(901,0x6f82e8136095),(903,0xff07e83e41dc0de),(904,0xd705f02e016e093),(909,0x1fa0bf05e82d815c09e),(916,0x6c035418809d),(917,0x5b02a0130039),(918,12617973923),(919,0xdf06b026012e092),(920,0x14a02d0138096045),(922,0xff07703781760b7),(923,12819243180),(925,0xbf02d80fe05e),(927,0x7f037c1ac0af),(929,0x7f03bc1be0d6),(931,0x2cc0fe05b02a00fc046),(935,0x17e03f8178076037),(937,0x7d01f00f0070020),(939,0x17e05d02d80fe05e),(941,0x1bc0d706302fc16e0a7),(942,0x7f02f0148076037),(944,0x7f83a81780bb05b82b81580a2),(948,0x1fe0bb05c02dc1520a3),(950,0x7e033417a0ba),(952,0xbf01fc0bc03b),(954,0x17005402600d8018),(956,0x7e02600fe018),(958,0x17007502600fa018),(962,0x2cc0d605d01b80ce03a),(966,0xff06f835c1860ae),(968,0x26c03e01d80e006e026),(970,0xbf81b80ce057),(972,0xeb06f03701b60c3),(980,0xb801b00be04f),(982,23623090193),(984,0x9400a4048019),(988,0xbf01fc0ce02f),(990,0xfd06d83601aa0c4),(1059,12617809977),(1060,0x5b02a00f2039),(1062,0xb3031c0ce026),(1063,66525956866098),(1064,0x7703ac18a0aa),(1065,0x27013006201e00e004000c004),(1066,0x31004e0170078020006),(1067,0xea06a0270130095),(1068,0x67027010806e02700f0048020004),(1069,0x17e03f81b8076037),(1072,0x7e83b41d609c),(1073,0xce81b80ce046),(1074,0xb003f013007c),(1075,3383607),(1076,0xf206701f00dc064029),(1078,0x5e02ec15e09a),(1079,0xb301ac0ce026),(1083,0x4d80ce03e01c00dc064029),(1085,0x4580ac03901b807802e012),(1086,0xde06e036c176093),(1087,0xff077035c17609f),(1088,0x15405e02e00aa052),(1089,3481959),(1090,0x1fc0ea05d02d815007e),(1092,3088741),(1093,23892369444),(1094,0x8003f419a0cb),(1098,0xb501b80d602a),(1099,0xf906f035c1aa096),(1100,23891451940),(1101,3383655),(1102,0x7c82dc14c096),(1103,0xaa016c0aa005),(1105,0x7f03381780a4032),(1106,3137879),(1107,0x2cc156033815c0a404f),(1108,0xf203e01c00dc04c016),(1109,28186763351),(1111,8120631301),(1112,0xb301b80ce04f),(1115,25300942889),(1117,3383679),(1118,3137913),(1119,0x7c83a01b00a9),(1120,3416405),(1122,7248502869),(1123,0x7c83a01ae099),(1125,0x7f03c81b80bc038),(1127,0x6c035c0be017),(1128,0xbf01fc0b603e),(1129,0xbf037c0fe03e),(1130,0x10007c835c1aa0b8),(1131,0xf9074035c1aa0b8),(1132,0x7d01f00ec070019),(1133,3416445),(1134,0xdc06c035419a0c3),(1136,25502392379),(1137,0x7c82f816e096),(1139,0x79037019c070026),(1140,0x7f03601ac0bc030),(1141,0x7e82f817609a),(1142,0xce81fc0bc03e),(1144,0x7f03c817807c038),(1145,0x7f03c815c07c038),(1146,23891779620),(1147,23624146976),(1148,0xbf01fc09e03e),(1149,66524614565913),(1150,3088705),(1151,3449209),(1153,0x13705d02d80fe05e),(1155,3416421),(1156,5),(1157,0x8003e41b00b7),(1158,3449161),(1160,8120942648),(1161,46733807845396),(1165,69827109437531),(1166,69827109437502),(1167,0xbf01fc0ae03e),(1168,0xff05e02ec16e09a),(1169,0xb301fc0ce026),(1171,0xb301fc0ce046),(1172,0xf905d82dc15e0a9),(1173,0xfe06f82fc1740a7),(1175,0x17e03f819c0bc04f),(1176,0x11801c0064028008),(1177,0x7c83a01b00b7),(1178,3113085),(1179,3440765),(1180,1024036),(1181,2892117),(1185,0x15603f819c0b6057),(1186,3088478),(1187,3383639),(1188,3449175),(1189,0x17f02f015c0a4046),(1191,0xbf01fc0bc037),(1192,0xbf01fc0ae037),(1193,0x17003701ac09c01e00e004000c004),(1194,0x7f03e81b80bc03c),(1195,46734747664420),(1196,0x8003e41d0099),(1198,0x17e05d02d80fe06e),(1199,66526158405700),(1200,3481929),(1201,3448953),(1202,69827109306430),(1203,25569050632),(1204,8121049156),(1206,24764194924),(1207,0x1fc0f906c81f80ac054),(1208,0x7f03681ac05f),(1209,0x2b406b02f016c0a403b015804000c004),(1210,7248453714),(1211,8389599292),(1212,0x6d03580fe05f),(1213,69824827285529),(1215,0xbc81540a4014),(1216,25502392427),(1219,0x15603381780ae052),(1220,8121057365),(1221,23891640405),(1222,1024121),(1225,23891632213),(1226,0x11801c006402c014),(1227,23623090201),(1229,0x14001c00dc06001f),(1231,60480388128855),(1233,8121073772),(1234,0x10007e836c1aa0ba),(1237,0x14001f00e005a025),(1238,0x16007f83b817c020),(1239,0x5b829812c03f),(1240,23891632196),(1241,0x1fc0dc03e01c00dc064026),(1242,0xbf01fc0b6037),(1243,0xb801b80d6029),(1245,25636626463),(1246,12348334101),(1247,0x1fa0ed075833815c09e),(1249,2883609),(1250,0x6e0354128045),(1251,3440665),(1252,16040042604),(1253,3088409),(1254,2883613),(1255,0x13602b80ec06e019),(1256,0x30a057029808800c004),(1258,0x6a82f0148099),(1259,0x3f81d40d605b02a0130066),(1260,0x16603f81ac0ce026),(1261,0x7c82f016e0a4),(1262,25703464985),(1263,0x13601d80e006e016),(1265,24696946729),(1266,0xbc05d82b414609a),(1268,0x1d40be05d82b814409a),(1270,25703579684),(1271,8120868900),(1272,66524614721561),(1273,8121057316),(1275,0x28007f01e00ec070019),(1276,0xbf01fc0b603b),(1277,0x7f03f01a8054),(1278,0xf905b82a414c096),(1279,66527701696548),(1280,8120868946),(1284,0x8003fc0de05f),(1285,0xfd06f036c1aa0ca),(1286,0xbf01fc0d605e),(1287,22817710162),(1288,23623065687),(1290,23891632164),(1292,0x8003f41d60dc),(1293,27985420396),(1294,0x3b81d80eb06502e815c0ac),(1295,0xfc05b01fc0f803f),(1298,0x8003e41d00b7),(1300,23019110432),(1301,0x5e02b814806e019),(1302,0x12801c00a404c008),(1303,25502916733),(1304,8120942617),(1305,2892119),(1306,0x75037c1960c5),(1307,0x166037019c06e023),(1308,3014701),(1309,0x7902a8148070014),(1310,3449191),(1311,0x1d40be05d828813e09a),(1312,12349350046),(1313,0x166037019c06e029),(1314,8120631321),(1315,3137630),(1316,8523669598),(1317,2891897),(1319,25233924137),(1320,94569275646117),(1321,0xea05b01fc0d403f),(1322,7181344809),(1323,0x8003f41d60db),(1325,0x8003e41ae099),(1326,0xef07582f817609a),(1327,0x1f00d505e02d81500a4),(1330,0x6a82f0148093),(1331,0xde06b831817e09f),(1332,0xb301ac0ce046),(1334,0x1f20d705b8280132088),(1335,0xfe07e03e41d00d8),(1336,3416189),(1337,3121505),(1338,0x7c82dc07e017),(1339,0xfe07e03e41b00b8),(1340,0xfe07e03e41b00b7),(1341,0x1fc0fc07c835c1aa0b7),(1342,8389599288),(1343,3440734),(1344,0x16407c82f016e06c),(1345,24092983404),(1347,25703596140),(1348,0x17c06a82e013207d),(1351,23892369516),(1353,0x10007f835c16e09f),(1354,25569378412),(1355,8389509228),(1356,8389484647),(1358,23892107332),(1359,23892369573),(1360,991257),(1362,69825901346895),(1363,0xdc06702f015c0a4046),(1364,0x6e03381780ae052),(1365,66526561099832),(1367,0xbf01fc0dc03b),(1368,0xa4019c0ae044),(1369,3481969),(1370,28522168368),(1371,8523702366),(1372,0xdc06c01e00e0060020),(1373,0x5c02dc14c03f),(1375,3022873),(1376,0xf906e035c1aa094),(1377,22817710100),(1378,24698019948),(1379,0x8003f415a094),(1380,0x1d60df06d832c17c0bb),(1383,11073658962),(1384,22817759317),(1386,0x13601d80e006e026),(1387,0x13603380ec06e029),(1389,0xce03e01d80dc052019),(1390,0xb801f40dc06b),(1392,0xfe06f82fc1740ae),(1393,0xb0015c09e020),(1394,0x7e83741aa0ac),(1395,0xef07502b01560a2),(1396,0x7903381780ae016),(1398,0x10007e83ac17809c),(1399,15906717853),(1400,0x27407f01e00ec06e01a),(1401,0x7d03701b0078030),(1403,68726859202608),(1404,7181492311),(1406,0x6c035c18c05f),(1408,0xeb05f02f01760a3),(1410,0x17e03f81ac0ce05b),(1411,0x7f837817c06f),(1413,0xea06f82ec14409f),(1414,0x1ac0d404c015006e017),(1416,0xbe05e02ec14e0a3),(1417,0x7503500da054),(1419,0xeb05f02f01760af),(1420,28521840648),(1421,8120844338),(1422,0x5c026c06c01c00dc06402f),(1423,0x8003fc17c05f),(1425,0xeb05f02f01760ad),(1426,0xb604f026012e095),(1427,66526158405709),(1430,0x15602f016c0ae016),(1431,0xda06b03500be054),(1432,0xaa01540a404d),(1433,0x7f02d815c07c032),(1435,0x136037815809c03e01c00dc06401e00c0048020006),(1438,0xb604c02100ec05802200d804000c004),(1439,0x10007c835416e099),(1440,0x26c07f01d80e006e016),(1441,0xa081fc0bc03b),(1443,0xdd06d03501980bd),(1444,0xea04c01e40d4039),(1445,24696963113),(1446,0xb605302700ec05c02200d804000c004),(1447,0xd705f02e016e099),(1448,0x14003c80f8078029),(1449,0xf906f035c16e099),(1450,0xde06b835416e099),(1451,0x17003601ac0ce029),(1452,0x19809c04c01700b003c01c),(1453,0x10007c83a01ae0d5),(1456,24696963149),(1457,0xa40110052019),(1458,0x6702b814e09e),(1459,23623090205),(1460,0x15009802b80dc050017),(1461,0x15602f015c0aa016),(1462,0xb201b00aa024),(1463,0x5500aa04e01700b003c01c00a004000c004),(1464,0x2740bd04d80f8076032),(1465,0x12801c00a4048011),(1468,0xa4015408c008),(1470,23623360591),(1471,0xfd06b8354152099),(1472,0x15602f015c036013),(1473,0xf906c83540ac018),(1474,0xf807501fc0f006f),(1475,0xab04580bc05702300d803c018),(1477,0xf806702b813c078),(1478,0xce05702a013c028),(1479,0x10007c8354170099),(1480,0x1a9027011805c02800f0060020006),(1481,0x3e417c0bb05b82b8134096),(1482,0x6e036c19409f),(1483,0x2b405e02d814807601d),(1486,24696963117),(1489,2810185),(1491,0x6782fc1740b6),(1492,0xdc06b8354132094),(1493,0x22c05600f006002e015),(1494,0xab01780ae043),(1495,0xb801b809a045),(1496,0x6202c006f0338138020006),(1497,0x3781b00d705b0278130095),(1498,0x16101f00f0070020),(1501,1663173),(1502,0x4d81ac0ba05b02a00ac038),(1503,0x14001f00e0060019),(1504,0x14001f00c0052019),(1505,8389492830),(1507,0xbf01fc0d603e),(1510,24696963089),(1512,0xbf03a80fe05e),(1513,0xfe07e01f00de067),(1514,0x15a02f016c0aa01a),(1516,0x6702b813c097),(1518,0x5b026c130097),(1519,8523849831),(1520,0xf906f035c1aa0c6),(1521,0x7c82f816e0a6),(1523,0xff05e02ec16e0aa),(1524,0x3e41ac0bb05b8298130095),(1526,0x1da0ea05e02ec14409a),(1527,66527701696560),(1530,0x5f02ec15a09a),(1531,0xea06a01bc0ce054),(1532,11073953900),(1534,0xab819c08c026),(1535,0xce057029011804c016),(1536,0x6702b814804c016),(1537,0x6a82f0170099),(1539,0x6e036c19e09a),(1540,25569148978),(1541,0x5502280b004401c009004000c004),(1542,68726725263385),(1543,12685025454),(1544,3121177),(1545,8389492761),(1546,1024025),(1547,0x5e02a8148040014),(1548,0x1b00b804e0264128088),(1549,0x35815007d0338158076037),(1551,0x10007c835c152099),(1552,0x18401600a004a022),(1556,0x7e82ec148094),(1557,0x26c07f01c00dc064026),(1558,0xaa01540a4043),(1559,0xfd06d8354188094),(1560,0xbe01f40d803b),(1561,23623090207),(1562,0x14001f00e006001d),(1565,7181492309),(1566,0x4d80fe03801b80c803e019),(1569,0xfe07782fc16c09e),(1570,0x166037019c0be04f),(1571,0xeb05f02ec15e09a),(1573,0xaa016c0aa014),(1574,0xab016c0ae016),(1575,0x5c02dc07e017),(1576,0x17e03f816c0ae03e),(1577,0x15603f816c0ae016),(1578,23891304484),(1579,0x17e03f81ac0ce03e),(1580,0xff06b82dc14c09f),(1582,66526561083460),(1583,0x6e03601aa09d),(1584,1941701),(1585,0xb801b00d6067),(1586,0x13606b02e813003e01c00dc064029),(1588,0xd605f826012e092),(1589,0xce0570278130018),(1590,0xda06a8278136095),(1591,0x1f00ea05d0110074038),(1593,0xce05b02b813c036),(1594,23891779661),(1595,0x3b81d80eb06502fc1740ac),(1596,0x32003a00f0070036012),(1598,0xf906e035c1aa0c4),(1600,3137883),(1602,0x7683301700a4),(1603,13691756731),(1605,0xd40618270130095),(1606,0xb805b82a0144096),(1608,0x7e82f81760aa),(1610,0x6e03601aa099),(1611,0xf206702f015c07e01f),(1612,16712016057),(1613,0x3f81b40d806b833813c096),(1614,1671365),(1615,7382859861),(1616,0xdc06d8328176093),(1617,0x17e0b301fc0ce02f),(1618,0xb201b004e023),(1619,0x8003e41700a8),(1620,8121057321),(1621,0xbe05c02dc1520a3),(1622,27985281092),(1624,11476992165),(1625,92919739654292),(1626,0x6a82a4148099),(1627,0xbf01fc0ce04f),(1628,0x1a80b805b82a0148098),(1629,0x6b82dc14c099),(1630,0xff05d82e016e0a6),(1631,23623360603),(1632,0x26c07f01d80e006e026),(1633,0x6702b813c066),(1634,0x6b03381780ae052),(1636,23892107389),(1638,0xfc06702b813c07c),(1640,0x7783a819c0bf),(1641,0x10007f83ac16e0af),(1642,0x10007f83ac1ae0cf),(1645,0x14003e80ec06e019),(1650,0x1d40d605b02a00fe056),(1652,0x24806701b80b004e025),(1653,0x6e036c17e09f),(1655,8120918101),(1656,0xd60618278130097),(1662,5704925234),(1663,0x7f033817807c026),(1664,0xbc03e016c036),(1670,0xea06b019c0ac055),(1672,0xfc06e82f41740a5),(1673,0x76835419a094),(1675,0x4001fe0ce05f02dc13c096),(1677,0x7682f015a094),(1680,0x6b8354188099),(1682,0x1ac0b604e02580b805801e00e004000c004),(1683,0x7e83b01b80d5062830c17609c),(1684,0x7e833017a0bb),(1686,0x36817e0bc05d82a8138092),(1687,0x5e02e01520a3),(1688,0xa000f8052019),(1689,0x7503580da056),(1690,0x5b02600f2039),(1691,0xed06602dc1520a4),(1692,0xfd07582f81760ad),(1694,0x1d60de06e036c1760ac),(1695,0x7902d8154070014),(1696,0x1fe0d706182b813c096),(1697,0xff05c02dc15e0a6),(1699,0x5f02dc15e0a9),(1700,0xff07e03e01bc0be),(1701,0xd606702b813c056),(1702,16913170534),(1704,0xfe06702b813c07e),(1708,0xdc06a8310132097),(1711,0xea05402600d405e),(1712,0xff06f835c15c0a7),(1713,0xda05e82e813c09b),(1714,0xbc05c02b4152094),(1715,0xb801b80d802f),(1716,0x6e035c1aa099),(1717,0xea06e036c18a09a),(1718,0x5d82a813e097),(1719,59380809392215),(1721,0x16407f03a80fc044),(1724,0x5d01fc0de03a),(1725,0x6a026c130095),(1726,0xfe07c03580f005f),(1727,1810629),(1731,0x6b01fc0cc05f),(1732,0xfe07e03580f805f),(1733,0x31216002600b0020004),(1734,0x17e07502d80fe05e),(1735,0x7c82f01520a4),(1739,0x166035819c06e029),(1741,0xbf03580fe03e),(1744,16913350765),(1747,0x1fc0df06c0308144092),(1750,0x5e02a4132094),(1751,0xfc07501fc0f806f),(1755,0x5b8290132094),(1756,0x10007f837817e0af),(1758,0x1ac0ba04c00e806e017),(1759,0x7f03f01f0078),(1760,0x5b82a4148094),(1761,14832402589),(1764,0x2fc1700af0548298148088),(1765,0xfc06b03500f8053),(1770,0x19d07503580fe03e),(1772,15704514671),(1775,0xea05d01fc0d403f),(1776,0xfc05d01fc0f803f),(1777,0x6f036c18a0c2),(1779,8523669591),(1780,0xdc06d8328174095),(1782,0xff07e03e01dc0be),(1785,0x17e07502e80fe05e),(1786,0x1fe0ec075832815e0ad),(1790,0x1f00b60540288130094),(1791,0x61028812e095),(1792,0x75830812e095),(1793,0x7e83b01b80cc),(1794,0x1fa0ec07583701b60cb),(1795,0xd08148076037),(1796,0xf805b01e0076033),(1797,0xd405b015007e03b),(1799,0x2ac0d606a01780a8052),(1802,0x5e02dc1520a4),(1804,0x7c83701aa099),(1807,0x610288136097),(1812,0x1f20d405e0290138092),(1813,0x5b019807e03b),(1815,0x5c02a014a094),(1816,0x7c82dc150094),(1820,0x1b80db06c03541940ba),(1821,0xfc04c01f00f205e),(1830,0x1d40bc05d82b014409a),(1832,0x1be0dd06d835417c0bb),(1835,0xb3031c0d6067),(1839,0xfc06b01f00ce047),(1840,0xde06d835415809a),(1841,0xbf03a80fe03e),(1842,92369178271801),(1844,0xb201f40aa04d),(1845,0x5e02e0128025),(1847,24025817095),(1849,2883601),(1851,0x1d60de06d83541760ac),(1853,0x2f80c205d028812407d),(1854,0x1480840110050018),(1855,0x5d82e015a0a9),(1857,22013460497),(1858,0xd40518270130095),(1863,0x2280550298070030015),(1878,0xd70610288132097),(1885,7382851669),(1886,0x10007f83b816e0af),(1888,0x6742cc067029011806e017),(1889,0xff06f02ec16e06f),(1897,0x7f03a80de067),(1898,16040935583),(1899,0x5e02dc15a0a9),(1903,0x6602f415809b),(1909,0x7e82dc15a0a9),(1912,0x7502600d4021),(1913,0x2e00ba05401b80d803a),(1914,68726389440559),(1918,0xc305b0278130097),(1920,0x7c83ac16e0a8),(1923,6912925781),(1925,0xfe05d01f40ce03a),(1929,0x7f03500fc045),(1930,0xfe07e03580f8067)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2464545 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x333201bc23504e1 0x236c2cc80250a5a 0x14545c5857b0dfa 0x39ea012c025199a) (w 0x236c008800f001a 0x14545c5857b0dfa 0x14742a28b4a820f 0x1841ec85210072)) (q (w 0x6a465881b909da 0x293c3818ab30016 0x945c685151716 0x31aa11ac011001e) (w 0x323419182cd11f6 0x2f640078b65056a 0x945c685151716 0x2b451d86f084b7))) (q (q (w 0x1a4c18b8c2914be 0x3c1628c7315ae 0x945c6800d0022 0x8d412d85151716) (w 0x2e2c52786fb10ce 0x8d60128b8d0a2a 0x147c4df8b570071 0x293c3818ab3046a)) (q (w 0x14545c58025171a 0x60c2cf4039920e 0x39a4217838d09d2 0x1bfc08341839896) (w 0xa4c5178a5e820f 0x6ac0c186f1020e 0x8a400d802d0352 0x2e3437a88db1182)))) (q (q (q (w 0x333433f8907004a 0x1454005866d0072 0x23d4008800f001a 0xe601c8ccd120e) (w 0x2e3428a82c51715 0xf40364107804a 0x107c6a584190de2 0x41c2c086fd0072)) (q (w 0x2e2c008800f001a 0x2f64005866d0a2a 0x290c2d988688073 0xffc27e403d8aea) (w 0x176a036c92f0aba 0x5a42af88550746 0x253c03685b709f6 0x6f41518c2b04f6))) (q (q (w 0x6c01681c30662 0x3c008800d0452 0x219c45d87031106 0xe46a885850df6) (w 0x2e2c0128b8d058a 0x22ec281401b8a2a 0xe46a885850df6 0x2e2c0128b8d058a)) (q (w 0x6c37789af0a2a 0x3c0068bd916ca 0x2b42006ccc30022 0x4626c800f9276) (w 0x291a00dcd2d1921 0xd1409b402592e2 0xb618b8c9105fa 0x24a401cc4e3042d))))) (q (q (q (q (w 0x8ac0cf86d71962 0x300c03a80b9005a 0xb6c14580c10512 0xc5c00d402d862e) (w 0x1e403b85148037 0xd6417c406d80f6 0xe2083c13710da 0x173c016810700fa)) (q (w 0x6c0cf806d0456 0xa2460180750182 0xc5c16d828b0172 0x16ac1fa85ac805b) (w 0x6c1158063005a 0xa2c03a80c10172 0xc5c16d8c030512 0x5640cf8026805b))) (q (q (w 0x8bc57280630032 0x16ac2d683f50d2a 0x1742694039862e 0x2fb40538ac682d3) (w 0x4c0b48aed00c6 0xc5c2d585ad07ea 0x6f624880748307 0xc5c2d681830072)) (q (w 0x5a406480268073 0x6600c819f0456 0x5a619383a919c9 0x357c0b48af9104d) (w 0xdfc5f0897113ae 0x1b416781070c82 0x834115820b0512 0x64572849b04e6)))) (q (q (q (w 0xb418b81bd0d2a 0x1ef200cc0390b9e 0x42400d858b193a 0xc5c030805d045e) (w 0x1b600c86690072 0x110422183f30acd 0x5a617e858b020f 0x13e40c1c9970f9d)) (q (w 0x375439086b3147a 0x209a105cdd90b7a 0x82c41f88391ade 0x1cfc1ac8be90376) (w 0xfcc2428c7d0946 0x424636853907d6 0xc8c0bc81690516 0xb418b8c9105fa))) (q (q (w 0x64334851f0b9e 0x7da0b4c03900da 0x32c429c821704b2 0xa240848045033e) (w 0xb418b858b0b0e 0x2182041c0390106 0xfcc220419f98be 0x20c334819f0a82)) (q (w 0x1b400c866902d2 0x8e40d081b880db 0x204c06a87f48107 0x1742614169903e) (w 0xb640418e2900be 0x1b400c8669062e 0x1f3c0b488388107 0x153c14d851882d3)))))) (q (q (q (q (q (w 0x3543e68cff1666 0x1fcc08c8c5081ab 0x153c28c40d581aa 0x35440887ef161a) (w 0x1ff451587d681ab 0x5a44b881f101aa 0x2bbc28882fc81ab 0x20c14580c91af6)) (q (w 0xc5c00c866900da 0x1b0c5084019805a 0x20a4628872500db 0x1fdc20f8a2a8107) (w 0x11da064c7d11056 0x1ab40134119883e 0x4c18b88eb014e 0x144c51a41698032))) (q (q (w 0x6f443e8ca1011e 0x4c01c85cf00ea 0x1ff20cfc019002a 0x2fc14582cf1456) (w 0xb3c34d8880837b 0x28ac26d87fd0d6e 0x107c0c781bd1036 0xc8c04188310fae)) (q (w 0x64016831702d2 0xe42e7819f12e2 0x6f6167828a8107 0x25c41be88ed0d65) (w 0x5a419181f7904e 0xe42e7802d0106 0x2a464d4083833e 0x32c41ac82fd0102)))) (q (q (q (w 0x119401583551c62 0x173c18b80bf14ca 0x5a400c819f0072 0x17424e83d28417) (w 0x4c18b802700c2 0x19a2114c19f0032 0x8be030822f093a 0x63c20c84a9182d)) (q (w 0x1f3c41c88131052 0xb41058229015a 0x20c0cf80390b9e 0x393402e822e8107) (w 0x113a105c31705fa 0x10441cf823597fa 0x3b444e85650376 0x133c0f881f701aa))) (q (q (w 0x291c2dc40d592e2 0x1f3426a881081db 0x255a076c0ed0952 0x20c44b78f130832) (w 0x7ac45f81a901da 0xb3c44e8f010512 0xfb428b80d50892 0xbf4117806307d2)) (q (w 0x82c05e88610cd2 0x2b405280131af6 0x20c0b483230452 0xe42e78019033e) (w 0x3ba076c317005a 0xd6403f864106c2 0xfb428b80d501da 0x18c430866907d2))))) (q (q (q (q (w 0xbf4436820b045e 0x2b46bd80bd014a 0x173c01683170452 0x20c0cf80190026) (w 0xb60b483230072 0x1112041c08106b1 0x162c03080a58732 0xb405f828b004e)) (q (w 0xe400c8013002a 0x103c2e54019862e 0x32016cba70b92 0x93c2dc4039869e) (w 0x2b9433440bd8b6a 0x314206ac2cb1cfe 0x314a076c4b91296 0x2d3a077cc51114a))) (q (q (w 0x9dc3f84169859a 0x31dc2e641f79002 0x1fd44e787ce8417 0x4942454229900a) (w 0x1ec03c800c824b 0x164415407780ee 0x1ee20f80ec80f3 0x13d2076c18114cd)) (q (w 0x8e40dc422f8d36 0x157c19c85b6849f 0x206c65f881084b7 0x1e6443e80768537) (w 0x28445198986862b 0xc9e408880f03e2 0x3219cc4cd0019 0xd621aac34b0692)))) (q (q (q (w 0xe8e17e82f702f2 0x4521e2c69b15a1 0x25cc12041158a62 0xf1c29088e9112a) (w 0xfec2ef864d0d1e 0x2f5423a8bcd0142 0x1c8c33d86d91566 0x39bc2da819b0e3e)) (q (w 0x248c2a789270c1e 0xe540118a3d0832 0x1d40974023871a 0x30c0ad8442825f) (w 0x9061a18c468187 0x2eca1cac3f10889 0x4dc23284c11e02 0xf8e053814b1af6))) (q (q (w 0x132c66a858b08bd 0x5e45ee800d07cb 0xfb617b82fd0746 0xd6603f83e506b1) (w 0xd64006836101d9 0x1dc6ff80a705f2 0x32c4109828f09c6 0x32076c2cf07da)) (q (w 0xbdc17e817907c6 0x3b4144828b1962 0x225c2728da681db 0x29c6bd846509c6) (w 0xbdc1a18bdd0692 0x822109c86d0422 0x138c22d806107b2 0x139423081b9049e))))))) (q (q (q (q (q (q (w 0x1d41ec43598102 0x138c23280610412 0x13941ac81b9049e 0x2f74109828f0516) (w 0x21b417b834304c6 0x3b607680810422 0x6e62ed838b0bb9 0x15b2041c07f0105)) (q (w 0x17442c842098aa2 0x32ec4958b528427 0x7a1acc2d5169e 0x7e0818105012a) (w 0xe2e2cc8a731421 0x1ada1f1c8451062 0x2ed44e143bb8776 0x86e10d8b4a87cb))) (q (q (w 0x3b541f6c40f03fd 0xff62e785cb0b92 0x203a1ffc51f0a11 0x2c24e444f9422) (w 0x304166828a88b7 0x16a45a385aa8183 0x12de0c081fe893b 0x122225ccad71051)) (q (w 0x130e3e387db0e56 0x11da266c8770fc1 0x2a4c00644cf9902 0x1dc2269ccd519a6) (w 0x7f42d544d5948e 0xaec1f241fd8b5a 0x17b44e143e5831e 0x2f8c634889c89d3)))) (q (q (q (w 0x29c0a5801a89fb 0x140e18b8c2905fa 0x171a094c1291035 0x1da284c5c90302) (w 0x261c3f140ab8156 0x107c41845138fbe 0x107c3f94565904e 0x2c9422245678fe2)) (q (w 0x117423080f502fe 0x1f2420c87cc81eb 0x20a420c88128b3f 0x16f625488108b67) (w 0x75a2f3c46d1215 0xabc156872f0026 0x8d61d482348bdb 0x270a1e0c3c11a49))) (q (q (w 0x158c00645f99276 0x1de43eb46338ac2 0xc6c05481368c7b 0x345c12e8be705fe) (w 0x17242078ed50ad2 0x1212054c3470076 0x35ac5dd8b950b8a 0x275a18dc19f0922)) (q (w 0x7d427e88850866 0x380c1e78077034a 0x2c2d28287011e 0x26942c5858718fa) (w 0x12440cf8c2f1bd2 0xc6c3de846b008a 0x8e42c58c84811f 0x30bc6f483eb0a82))))) (q (q (q (q (w 0x2694248808f0b5e 0x23e18d87bd033e 0x1d20cfc4a303cd 0x278c3f5408f811e) (w 0xc6e25087f08473 0x249a207c46514ed 0x128c5f0839f1506 0x20dc00588451b5e)) (q (w 0x2a1c5e84433811e 0x10cc6c444a19b5e 0x23c00588450942 0x12862e88b5a8867) (w 0x10ce0478da10865 0x13f66d08dd90ad9 0x13f441f8c631071 0x10cc2cc87151566))) (q (q (w 0x1d4005808f1b42 0x13f652b808e8867 0x15062d6849b15d9 0xc643028ae50b51) (w 0x11ac2ca458b8a82 0x181607582e28b8b 0x442320c0c51b6d 0x14fa088c04701d2)) (q (w 0x694646453f8b9e 0x8ac00d464d8562 0x5645728491017e 0x1c4465580768037) (w 0x21145e9891c8cb3 0x1a1e25487cc8cb7 0x1f22349c4a90fc1 0x1a5640c87ff11b2)))) (q (q (q (w 0x209440f8c1b1001 0x261c11446a98fe2 0x1cac32b8949177a 0x1aae0c787d48453) (w 0x1172357c5f30ae5 0x287c42246bd8f1a 0x1a1e34384d88d8f 0x1b5e2da87711af1)) (q (w 0x20dc41785d91049 0x107c28746db908a 0x1b7634387d68a1f 0x1bbe41784a51049) (w 0x1bc65e985451bd9 0x82244c2c30911 0x8640987ff17ee 0x1bd63f187b10f9d))) (q (q (w 0x4da07bc01301ed 0x5409b40138026 0x24e0498076802b 0x1da053c0a700ed) (w 0x2e403b41338266 0x2ee05d80768173 0x1da078c0f100ed 0x49c03b412d825a)) (q (w 0x1de05f8076824f 0x13fa05fc12d147d 0x5ec2df41378866 0xdd614983748b7f) (w 0x2a2119c2bb0465 0xa4c1a840a98016 0x14e02981148577 0x172208ace6f038d)))))) (q (q (q (q (q (w 0x1dc22341c78b9e 0x180c12889e286a3 0x1be6137899b186a 0xcce2ab83330b6d) (w 0x3c022abcf01011d 0x1bfe2a3880703b6 0x2d441b481610651 0x26b20b0c2c504de)) (q (w 0x23ec0c783298646 0x6a414482cd0f8e 0x58418087050d86 0x16c452787070bde) (w 0xda63b7879f0526 0xc440a383291869 0xda44ff852f0a62 0x15141378739126a))) (q (q (w 0x1b0c37e88db058a 0x1c1c2f781610e0a 0xa4c2d88809149e 0x154c37f876f0f3e) (w 0x2ad438141478aa2 0x9bc2e78809149e 0x6a44ed880882c3 0x194c47f88f5149e)) (q (w 0x3bcc57986e30602 0x51c0b0880b0a5a 0x2db20a3c1db04de 0x15ca0b0c531035e) (w 0x14c41368cad0dc2 0x12a436b41af8726 0xda638080748653 0x1ffa37fc7851009)))) (q (q (q (w 0x153c37f802b078a 0x200c1948721147a 0xca6402880d06d2 0x2b444008d210ffd) (w 0x14b4275838302da 0x2014329869b1292 0x24dc1b488031016 0xc243ff43c59016)) (q (w 0x173c60f8b8f1002 0x200c16e83c50652 0x2004240832986d2 0xf163ff88051e0e) (w 0xe4c20c85f9085d 0xf143e387ff0bf3 0x29221e2c0751006 0x1bfe402880d0952))) (q (q (w 0xda401583d50f8d 0xf1440287ed0d62 0x1ac66f3880487ab 0x1ac4400802b0aad) (w 0x202c37f880307aa 0xf144028f0b0a9e 0xb4c53b43d5901a 0x1cfc57085ec8aaf)) (q (w 0x150402b8a188bdb 0x20040ee87c680af 0x7762c78b5b08d6 0x7740a381110985) (w 0x200c1e288050a02 0x51e3ed83d50016 0x12940eeca2902d9 0x172401684b68987))))) (q (q (q (q (w 0x220c3c285450b8e 0x107c1d484530d4e 0x2c40188011b7a 0x51c3f68329100a) (w 0x51c1e282e507aa 0x173c60a880a805b 0xf5419487c7005a 0x15c405402d828e)) (q (w 0x1a8c40388db126a 0x107c252816d198a 0x200c2c984651002 0x1f1a172c2d30016) (w 0x173c194880b182a 0xf540a3802d05ca 0xb8a016c805078a 0x139403b414781e2))) (q (q (w 0xca60be80f685cb 0xab444e817d19e1 0x12f419a43c5859e 0x24bc2ae8c44866b) (w 0x15446c58bb087ab 0x387c0bb8014896f 0x12f40bb8012897b 0x16e4254882c82ef)) (q (w 0x1c3447f88bb0afe 0xb0442744bd8e26 0x4f460c42c184ee 0xce209ec0c508d6) (w 0x119449943398996 0x15061668c028997 0xf22351c52316ad 0x3bf405243c98aa6)))) (q (q (q (w 0xd2419c40a5964a 0x1b721a4c5c70b92 0x23044b086b509ae 0x135e20c842f0d3a) (w 0x1f243ee83bb0535 0x29c435a429b89ae 0xa6c7898cbf0777 0x134214dc46508d2)) (q (w 0xa6e14d859708ca 0x301c0068ceb1591 0xc5409982410916 0x2f4c41b424189ca) (w 0x9062718240862b 0x1843a1873f0429 0x2eec1cc8de3028e 0xe620a3c4e50016))) (q (q (w 0xbf210ac4471a26 0x124c099820d0626 0x20dc2a3883c89a3 0x8d620f823489af) (w 0xe0c5088d21103d 0x166438b808d0d86 0x304c41487cf1a9a 0x20822e4c4d71b42)) (q (w 0xe0c4a4816d1a42 0x1c4046871317ee 0x151c41587d10b32 0x368426b8c130b92) (w 0x3b4c41c4137826e 0x4f616d813c8b93 0x9bc357c6af0b31 0x1b7613784e88d63)))))))) (q (q (q (q (q (q (q (w 0x139a2f3c5cf0bcd 0x3de4fe83c501ee 0x151c41582351041 0x214c069811c846b) (w 0x19ec5598b970ae6 0x60c35a86b90d7e 0x207c3e7841f031e 0x1d243d7877f1052)) (q (w 0x7ac69b83df046a 0xc2c28f80f70376 0x128c04785010bce 0xd1c016870f0672) (w 0x3af400683f9038e 0x151409b85cf0a12 0x207c184881281a7 0x3c1c41040f79052))) (q (q (w 0x3dc08ec54717ee 0x204207bc137011e 0x7ae41587e114aa 0xce40698b3f01ed) (w 0x4dc2e7870f1d7a 0x11fa069c5450b92 0x1b2436181830a8e 0x2fdc40940f79132)) (q (w 0xb640f781a901ee 0x128c02285010056 0x1c3c19c825504be 0x4dc2a285c9038e) (w 0x1f4456d87f681ef 0x3da11ac5470fca 0x172409b85cf14b6 0x8d652d823481ef)))) (q (q (q (w 0x34c0e38019174d 0x142438780f703fe 0x17242a281370b9e 0x20ac25484d481a7) (w 0xb4069808f0a92 0x1f3a069c1370032 0x207a07bc54702aa 0x20a406988c70716)) (q (w 0x148c6ec85c90016 0x3de41980f71066 0xb6c46385c50239 0x151c0698c150fa2) (w 0x1b0c0c140f781ee 0xb643f18d310cee 0x1c3c25185910f9e 0x173c2a281c70646))) (q (q (w 0x172407b80d309ae 0x34c2e789591bb2 0x37642e480f709ae 0x11a4235811c826f) (w 0x34c26b85cf0b1e 0x4dc6ec85c901ee 0x164416780c8823b 0x1c3c25180d30b9e)) (q (w 0x2c2a280f709ae 0x151c08e8dd90b92 0x4dc2a38821026e 0x3af416c82348193) (w 0x3241a48339005a 0x71c2c88323026e 0x3dc26b85cf0e1e 0x376406985450b92))))) (q (q (q (q (w 0x2b046bf84448193 0x1dc14540d388ca 0x20fc0648eba81ef 0x15944b88aa8823b) (w 0x5560158137904e 0x1b8c18086531501 0x63c290856f1572 0x32400c88850586)) (q (w 0x1fac13787eb107e 0x32404787d702aa 0x5d211ac81b1072 0x18145aa8a6d0e52) (w 0x11ac02380b10ffa 0x32409b883903b6 0x1faa09bc839011e 0x20e411a813702aa))) (q (q (w 0x4de40d80c9011e 0x20fc09b89811089 0x37441c411d823a 0x4743898a3d104e) (w 0x2a5c42240dd907e 0x3744c9881b0056 0x194c41f80c90a42 0x1faa06ec11d0e26)) (q (w 0x20fc06480dd136e 0x37608e87151566 0xbdc1a283430019 0x4de116851c823b) (w 0x1d1a0aac0bb0885 0xe7c1dc86811136 0x5d63f587d70082 0x2f84230817f0149)))) (q (q (q (w 0x5d60ba80a588ca 0x1a2c05686271261 0xe0c1f883b71582 0x24d2116c39f0fae) (w 0x31f424c884512ce 0xafc020839f045a 0x5d43f587d70ffa 0x5fc5928506845b)) (q (w 0x5d41168be108c2 0x1404265417588ca 0xb0c081417582ea 0x140446b4103831e) (w 0x6ac2008388845b 0x34c45a580950496 0x4140b18a2d0f62 0x1b8c0b081890206))) (q (q (w 0x230431386470bde 0x1a0c345890d120e 0x1e3c78981e716c6 0x206c02087bf0eb2) (w 0x1fac3eb82c3031e 0x12dc41c416182ea 0x1ad45a582390a5e 0x1e3c34e88c11566)) (q (w 0x6bc3f587bf0eb2 0x10bc03a812882c7 0x58e789816302eb 0x3a440d41898856) (w 0x3a602381610312 0x20e20b0c0470279 0x58c40d412f825e 0x4bc40d416382c2)))))) (q (q (q (q (q (w 0x6264308d26825f 0x38120d5cabf0471 0x12440d584850a3e 0x4bc3f581e70946) (w 0x1fac06e81e712e2 0x3a60b187d701d2 0x58c3eb852d0355 0x20a2074c0e9108a)) (q (w 0x12a4210812f97be 0x4941eb80aa82c7 0xe62092c15b02ae 0x1bb20d5c44509c6) (w 0x12ac61941e784fa 0x270c65a87d6846b 0x148402c82390352 0x1c0c5598057107e))) (q (q (w 0x174c2bd87050d86 0x295c41842399086 0x206c7898d7318ba 0x15ec37e89070472) (w 0x211211cc5d31086 0x8e64218239131a 0x33e0c580cf0229 0x84a08ac4a709b1)) (q (w 0x2c07482d30922 0x138c03b418b80ea 0x92e0db828d0427 0x1d4248843b14ed) (w 0x9f600580e905a6 0x4cc2bb8d6d0155 0x128c07f86e7041a 0xecc4cf8bc30a8a)))) (q (q (q (w 0x9f422280d312de 0x10ac41c84e30732 0x105421984e50926 0x1244422852d091e) (w 0x2c074818b00ea 0xd9c139880c8317 0x25bc228427d81d2 0x10ac3fe80e904fa)) (q (w 0x124c0c587d7108a 0x1c0400580750922 0x19e45a7418b80ea 0xdc433f427d9976) (w 0xd1670f84628687 0x20c21b8c9c30fad 0x11a441380751422 0x5d440d437186e2))) (q (q (w 0xdc435b869b1e26 0x1dc1ed844682eb 0xdc651284e509c6 0x1adc13988f71a79) (w 0x1ff41b38233101a 0x62c06e85d106e2 0x1efc42284c31062 0x10ac4b780e90eb2)) (q (w 0x11ac3eb818f1072 0x241c445423382ea 0x6a40568655088e 0x1ff4129861f139e) (w 0x203407482d90fae 0x51a129c0190316 0x1dc0de84470b4a 0x62c272825309c6))))) (q (q (q (q (w 0x11ac022842b12de 0x37402b85870032 0x7720a3c1750466 0x51c0eec83112e2) (w 0x20e4215896f08ca 0x5d423587d7031e 0x5d61f087d6828f 0x1c0422280c308b1)) (q (w 0xb740628c03192a 0x25d40d7852a8187 0x20c40948f1315a2 0x3a40ed881b00ea) (w 0x1ad44e181748467 0x211429681471436 0x5d607482330056 0x13ac36486891561))) (q (q (w 0x51c0c584410706 0x20e40ba88270466 0x14b41f188450a5a 0x94e0ba8827108a) (w 0x1a9c2a985511721 0x5b45538187031e 0x20c42b2897103ba 0x209c1d4878f0f7e)) (q (w 0x13940c4813283bb 0x2eec2458e390256 0x94c0ee818b0f7a 0x3740a380e903b6) (w 0x3760ba88390466 0x3a62be88fd0c01 0x25fa095c1050f25 0x1aba0a3c57b0832)))) (q (q (q (w 0x62604481758a5a 0x2f8a0c5c1c30f35 0x290c0dd879b0d4a 0x22ec3718a3d1246) (w 0x2d642a78bcd0dbe 0x12c0348049009a 0x39ca0eec06500ce 0x8ce5e686e90d86)) (q (w 0x324129c5cf00ad 0x1eec0ee87bf0466 0xbbc63b42738312 0x1274030888d0a3a) (w 0x9cc379851f0b56 0x3240e3870f0946 0x22404382330a8a 0x7743df85cf0016))) (q (q (w 0x4aa0c4c1890f76 0xa3c14480ad059a 0x3a438283010c4a 0xb1404280870afa) (w 0x2dcc0d481890f6e 0x21e0c487b7058a 0x1edc3228703149d 0x21c0c540e98312)) (q (w 0x21416280e903ca 0x1240268b590112 0x194033804b00d2 0x39ca024c1890f6e) (w 0x12bc25640659496 0x48c5684067894a 0xe4c025804d0092 0x1edc3d180750f56))))))) (q (q (q (q (q (q (w 0x5d43dd404b80ca 0x1e5c044804b0056 0x12603287b70092 0x1eb435b890d1d05) (w 0x12602487a700ce 0xe8a025c691078d 0x13603e807f023a 0xbe458084e30259)) (q (w 0x102c64640658696 0x1a613c869680cf 0xcc018803517fd 0x12bc22a4085883e) (w 0x2143bd800b0f1e 0xd427d86d30ca2 0x81a018c0330062 0x2163c38033006a))) (q (q (w 0x173c3c586cb1269 0x1dba043c033006a 0x220c00c8723155e 0x2f7c2a789230f16) (w 0x214043878f0066 0xb3c46a8cb8810f 0xafc516408994b6 0x1d8c3238033005e)) (q (w 0xc43bb808514b6 0x22643b94033810e 0xb3c04488d50352 0x1ddc3b380330ed6) (w 0x241c36a80870062 0xce0428e6f0d9a 0xb6446a8b790ee5 0x21c01780350066)))) (q (q (q (w 0x1a240188777010a 0x1ac2017ce6f0da6 0xbc3bf40318a5a 0xbb40a1809a805f) (w 0x27c33f403385ce 0x2d0419f8401166e 0x9dc42d874f066e 0x43a01ac049005e)) (q (w 0x2022042c0b91d5a 0xca415640879c12 0xbc14040898562 0x7844bd863c8137) (w 0x43e024885881d3 0x17da095c049037d 0x1242ee41438092 0x62602485fa82eb))) (q (q (w 0x1ba0c5c0490bc5 0x17f2037c02f0092 0x17920dfc02f0092 0x180a0e3c02f0092) (w 0x181a0eec049005e 0x21520f2c02f0092 0x175a103c02f0092 0xbc2ef4233805e)) (q (w 0xbc0248b4c84e7 0xafe01785da8503 0x1216ec02f0bc1 0x12459b4005805e) (w 0xbc5b74329805e 0x12418843378092 0xbc0248b3c8623 0x12401782ea867f))))) (q (q (q (q (w 0xbc024885285d7 0x12401784b286cf 0xe2601789d086e3 0xe2e017804912a5) (w 0x302a1d1c0490bfd 0x6e21d9c02f0092 0x9420dcc049005e 0x12402942518092)) (q (w 0x12401786f880a7 0x12401783c0876f 0xbc02483c88783 0x12401784b6878b) (w 0x12602480ce8793 0x1f8a017c02f00d1 0x1a63ef87e10bb2 0xe8a067c1dd0285))) (q (q (w 0xe4c44c84eb044a 0xe8e0ec8230844b 0x7e21ebc9c30f95 0x20a21edc2870506) (w 0x3b0422943e1930e 0x1bec4a387031106 0x61c314814287c7 0x2c4164401831a)) (q (w 0x102e4118d7d094a 0x359a228c1330915 0x49403144558aa6 0xbe45fa83d106a6) (w 0x69c05f41258262 0x10c0c0813105fe 0x4945ca404380fe 0x10c0c0817f1ca2)))) (q (q (q (w 0x834189804c817f 0x2fc730800b0086 0x2fe27180438262 0x27a40c083810919) (w 0x4c40218017017e 0x3245c2401780fa 0xad416581d68087 0x61c1b340bf855e)) (q (w 0x1adc26f8573024b 0x27e43ed41318dc6 0x39942c241818fd6 0xe61a680388627) (w 0x128c2548a0b1059 0x346dc85ca86a7 0x17ac2b6438183fe 0x116603b844287a3))) (q (q (w 0x3702246c2d71ac9 0x169c246449d8366 0xe2a256c0c515ca 0xf021c5c18d030e) (w 0x14221e0c18d030e 0xff42e7838119a2 0x12ce372856c8703 0x2afc2b644b78306)) (q (w 0xd5a265cb830987 0x4dc63b44d78ad6 0x17042e18410826f 0x3c464645098072) (w 0x135c2b080388a57 0x99613282e289af 0xb0c08180df0209 0xc7c14540df831e)))))) (q (q (q (q (q (w 0x1f40ff410382b2 0x28a44c341058102 0x171c26b85ca83ff 0x32456e44d799a6) (w 0xec26b45619056 0x15ae2cb84c88077 0x1a6c44c89bd1585 0x15de53f82d90ca6)) (q (w 0x89427c81c90fe5 0x14bc3298a3d09ae 0x327c35b80b31056 0x63c4e189131876) (w 0x15141c988290e8a 0x640ed85cf0e1e 0x15dc251856b105e 0x2cc36280dc8167))) (q (q (w 0x20bc00c802d1052 0x3c1c40e40b38ad6 0x2cc3e68c1f1052 0x29241cf8afc844b) (w 0x14bc1b8890d0d76 0x153c40e8c9f08d2 0x37441487451e0e 0x2cc3e682250b9e)) (q (w 0x28244cf40b38992 0x379c06e852d1786 0x324290899e844b 0x89441780571056) (w 0xb6446a881d1052 0x7e2112c0b31022 0x150c13389071992 0x1f34022818f09d2)))) (q (q (q (w 0x14b416c846b0b0e 0x379c06e85cf105e 0x99e11280b31022 0x31d4306830f02e9) (w 0x150c136890711b6 0xdc6296818f09d2 0x4f406281ed1965 0x99c2ca83710f9a)) (q (w 0x2f0c4cf84b1078a 0x3742e7882f0a5a 0x89416c87451bce 0x207441480b31022) (w 0x127c0ad8290844b 0x31470c81ed07e2 0x270c3e6813d1a42 0xac46b882f0776))) (q (q (w 0x2cc40882d9044a 0x31f4394849e8167 0x994560422588ca 0xdec700426598fa) (w 0x99e63e8ac105c6 0x1f3214dc29b14f1 0x1c8a171cd310222 0x20a42a78aaf156a)) (q (w 0xb405987e104de 0x15821b8c01901ba 0x20ba1ddc52d12da 0x4be06e8371025e) (w 0x138c03b820d004d 0xc0419184e505ee 0x23842cd8bc1005a 0x1b8437588db0bde))))) (q (q (q (q (w 0x1f342b9826f0a5a 0x1f8413783bb0a5a 0xdc605981610166 0xdc61b880711021) (w 0xeee2d58aef03f9 0xb437b8f010fe5 0xdc441788290032 0xc0405987e104de)) (q (w 0x19cc32b84b8878b 0xb6c19287cd1782 0x6f4145802d0fe6 0x16b40fe81590032) (w 0xdc441785cf078a 0x2cc3f0826f025e 0xdc441785cf00ae 0x14045124159825e))) (q (q (w 0x1fcc19282e2837b 0x1bac2f785cf037a 0xb4290826f0ade 0x1f8409780c90032) (w 0x20bc0ac882b0166 0x2cc0ac81eb06e2 0x2cc2bd882c8167 0x1f345aa87f282b3)) (q (w 0x12a425189791022 0x7ae30d81e4837b 0xac20fec9351049 0x2792168c2d101c6) (w 0x2b942488d290276 0x153c134413b8932 0xb8e54a8c3084d3 0x1040d681eb01bd)))) (q (q (q (w 0x12bc2cb81e081bf 0x2c05941ad81ba 0x78625784a501ba 0x1f7a0d6c00b0359) (w 0x78440f437183c2 0x13e42998ce8878b 0xa9443d829c895f 0x6c42798ce90002)) (q (w 0x410f85728003 0x12bc2a285cd0646 0x194c49c81db0946 0x186c3898a3d0cae) (w 0x2acc22a81e50c6a 0xf142cb81fd0e2a 0x129c25589710a5a 0xc82000c1ad0166))) (q (q (w 0x165c10c85331d86 0xb419182e6843f 0x6544e487350b9a 0x55c10f81b1032e) (w 0xc6c4ed8dc10602 0x11540f286350002 0x1c543868ab30cc2 0x129c0fe852d1272)) (q (w 0x25c42cb84a30956 0xf140ed81ad0166 0x60d680b3094a 0x600081a91271) (w 0x81a0cbc14d02ed 0xc41b841ad8c96 0x4142e640318002 0x87e11786b683fb))))))))) (q (q (q (q (q (q (q (q (w 0x25841dc803f0279 0x209472f816d0d4e 0xfe41b800b0166 0x34c27184e50175) (w 0x2f8201fc03f0177 0x8fc1e040d39cae 0x34c251833909ba 0x1a6444a84ed043a)) (q (w 0x194c51e86d90d86 0x15b437186e10dd2 0x2c05987551b42 0x20dc01f883d0192) (w 0x397c20f8aa681a7 0x32406986ef104a 0x20dc00580b3007e 0x2acc5a58122807f))) (q (q (w 0x25d40d7869d0a5e 0x206420c84f50726 0x34e00580b3007e 0x230429786b50791) (w 0x13d44ba8123835e 0xfc40c841901a6 0x2c0598755106e 0x1bbc0ff8824807f)) (q (w 0x2c64e822481a7 0x7fe2728212835f 0x99c0d783f1088a 0x87606481af88ca) (w 0x87e40c821f10c9 0x130c0d7c1af1b41 0xfc10f87d5043a 0x107c069421f8016)))) (q (q (q (w 0x2cc355821f104a 0xfe41b803f0016 0x212069c19d03ad 0xf6428e408589c6) (w 0x89621084d8843f 0x44459f803f0ba1 0xfc2e8853c845f 0x128c121422f845e)) (q (w 0x249c36986c309b2 0x99424780a5073e 0x3c54232822f108a 0x155a11fc03f106e) (w 0x1404537424388ca 0x3c54232823f0486 0xec211fc837007e 0xfc36d84650aae))) (q (q (w 0x1282117c23f045e 0x8fc01f86db0a02 0x3c112422f845e 0x1d2007c12f1032) (w 0x2b4440c412f845e 0x8fe64584e6844b 0x37044ed815710ad 0xcd405e820682af)) (q (w 0x8bc097800e817b 0x167c67e400f807e 0x16f41d6403f8f92 0x16ac10083fe825f) (w 0x3740c485cf04e6 0xe141c780af0fca 0x10c444f8b4b136a 0x1b6455988bb085e))))) (q (q (q (q (w 0xc0418183050d36 0x1adc35a86b90d66 0xc9420c89c307ca 0x50409040af8192) (w 0xcfc04d4097812e 0x24d42f986d08137 0x25414f41218192 0x8844d589f2812b)) (q (w 0x8be2b183388403 0x1c441b85cf14b5 0xf1400842439026 0x2c41488130486) (w 0xb140e188a88487 0x3b0422680b684cb 0xf40f2827b0c36 0x220c3dc826510d2))) (q (q (w 0xcc447c894f0e06 0xd9201ec6fb1176 0x1bec433832f01ae 0xa72132c7070bde) (w 0x25a133c1cb065a 0x2ec3e240978c56 0x1b0c0b689c30fe2 0x1c4c38b80c91292)) (q (w 0x2c3f98935152e 0x165c29687f504ea 0x292213ac0710fde 0x1ff43fa807506ba) (w 0x1fbc03887fb0b9e 0xc2427e80b2854b 0x1fbc03887fb0fe2 0xb6c152859308d2)))) (q (q (q (w 0x1fea12bc257054b 0x11142568383011a 0x31412b846b192a 0x4461528111054a) (w 0x1fcc08885f90f89 0x1fd212bc7ef00ea 0xac3f8831b0d42 0xa9608887c504ae)) (q (w 0x2c3fe89dd0e75 0xac18d82a50ace 0x95e12b81110f8a 0x95e12b82750ff5) (w 0x1f6408884890f89 0x3404088c7f504ae 0x4444b187f884af 0x1adc50887f084eb))) (q (q (w 0x9d600587f304ea 0x119c18d894504ad 0x95c55087c484af 0x81a12bc1110ff2) (w 0xbc37642a58a9a 0x65c17b432d871a 0x329413c829c8663 0xb1c54487cc866b)) (q (w 0xadc2bd86fd11b6 0x10b21aec0b3105a 0x10bc21b80ad1cd6 0x167415b83010726) (w 0x1bf448388c111b6 0x20b41ae88110af6 0x237422c435d8166 0x2cc2be882c86e3)))))) (q (q (q (q (q (w 0xe3e1f18580870b 0x43a1c2c35d0709 0x3365a08c3d019a 0xeb605988f11059) (w 0x4740cbc19705fd 0xacc16587e0823b 0x32c27d81bb0256 0x2ba41d4892f0846)) (q (w 0x2eb43a2882907c2 0x2daa095c0b3105a 0x402159c16702d6 0x4a0c2c18501a2) (w 0x23cc40e43b1829a 0xf061ae80b3105a 0xbf209dc49b0275 0x146c2038405068a))) (q (q (w 0x20a21a2c4e509c6 0x27c21482070412 0x63c0c280090202 0x30a405680c50f9a) (w 0x18943818ab30856 0x2cc416857d0e0a 0x18c465481b08013 0x26ac19a809f0466)) (q (w 0x24401832513be 0x27fc27581a90686 0x2acc4838745163a 0x17bc37d88670e06) (w 0x15f437e867f0e0e 0x942004c0b3105a 0x4061c4844b16ce 0x2aa0c2c0050c11)))) (q (q (q (w 0xe2603b828f16e2 0xe241b581010309 0x198c21581a90326 0xc9438286c30dfa) (w 0x277c04f80cb15aa 0x4062be86fb10ce 0x94417681990465 0x14bc298818d0802)) (q (w 0x404277834309c2 0xc9456a89df013e 0x1bec4338663120e 0x1bf433f87050d86) (w 0x6dc266409f8afa 0x83469c85030646 0x200c334882915ca 0x148441584e5013e))) (q (q (w 0x219c3a280090a3e 0x2cc416857d0df6 0xfe41db87e08013 0x11f4281866d036e) (w 0x2b9403280a3041a 0x1484334882b1052 0x220c55987450a3e 0x15f438385ef0e06)) (q (w 0x27e18b80b3105a 0x6c431883870465 0x6a44d58a5f03b6 0x1d1404f89ff09d6) (w 0x1c1c2f786fd120e 0xa4c059882d0afa 0x26543e6409f862e 0x27fa080c0ad018a))))) (q (q (q (q (w 0x1ab40d48ae50a1a 0xc8c14c81011852 0x9dc13d8803013e 0x1c14312800904f2) (w 0x2cc41688310afa 0x3141668e2e8013 0x27e4e187cd0c82 0x6dc2778ae51389)) (q (w 0x61632080c50352 0x2b941c184e306a1 0x6840db84ef00f2 0x1e6059882d0352) (w 0xc040808c4f06c9 0x63c03c82891b82 0x27c16581850f9a 0x1b0c2f780090fe6))) (q (q (w 0x1c1438389070c4a 0x2cc416857d0dfa 0x61444481588013 0xb1c3f987e10f9a) (w 0x20b400482bd058a 0x24d441740098166 0x15ec37e88db0012 0x36b2004c0b3105a)) (q (w 0x3a3c21b4079818a 0x6243098393085e 0x230446d85990a6a 0x15fc186830f0dfa) (w 0x20b4408874506ba 0x13c204fc0fd0166 0x18540c58223044e 0x10bc21b841d016a)))) (q (q (q (w 0x1d141c988c1120e 0x20b42bf86fd01fa 0x40600488110166 0x230440881491585) (w 0x14bc4c541858dfa 0x1bf448381850202 0x2044059882d0afe 0x6a44f741018012)) (q (w 0xb143f987e11c2a 0x20441808101057a 0x406059882d0012 0x35840c2c84d08c5) (w 0x32ec07581bb03a6 0x1f844148a0f03e2 0x20c415e82c50fe6 0x1c0c44186fd1182))) (q (q (w 0x2cc41688110af6 0xacc1b241a18012 0x91c4734223830e 0x5140a181dd0cba) (w 0x2c1a0a2c3630442 0x6ec5b588e70946 0xc8c15782ad0196 0x1d144538223028a)) (q (w 0x20a4059882d1662 0x63412380ce828b 0xd8c11083f9030e 0xc8c01c88e706ca) (w 0x207465d81690376 0x1d141668829028a 0x516059882d1662 0x14c44e683b312bd))))))) (q (q (q (q (q (q (w 0x5143f9802904f2 0x40441887450cfe 0x1c0c44186fd1182 0x1c1436186fb128e) (w 0x20442bd87070bde 0x68400480b3105a 0xa840c989ee8053 0x62430d8273016e)) (q (w 0x5a43f982650a62 0x2cc41687450646 0x51637d886701fa 0xa7c3f9834702d1) (w 0xba430d8803016e 0x8840c384010312 0x3f43a2814506ca 0x15d437d88670cc6))) (q (q (w 0x273420d8417083a 0x17bc0d0802903e2 0x1bf438286c30e0e 0x404059882d0af6) (w 0x14bc41880091022 0x2044059882d1312 0x2a843e640098012 0x2cc41680090053)) (q (w 0x1dc41348aae8013 0x20b42bf86fb1176 0x20a2080c0090166 0x118c0dd839f09f6) (w 0x128c4b880eb1976 0x1bec44188bb0ee2 0x1f340ac85b10e06 0x40415e82c70fe6)))) (q (q (q (w 0x40600480b3105a 0x2b0a04fc09f0b39 0x20440ac86fd1182 0xc5c1458541015a) (w 0x51616681011006 0x207204fc09f105d 0x16e419181690256 0x26ec04f842b037a)) (q (w 0x236c44188bb128e 0x15fc37e87030df6 0x20b40a2882f06ba 0xa4c07e80090166) (w 0xf601e88288257 0x1f841c283ad096a 0x34841f88c8700f2 0x3f408088031ad2))) (q (q (w 0x20bc1e087f3057a 0x20b4004812b0742 0x12f404f41458166 0xaf400483a1028a) (w 0x2cc416812b0fe6 0x15d420e8328813f 0x2eac12682a2828b 0x2520acc61703ba)) (q (w 0x5240f140958132 0x5643088095016a 0x16dc47c81451476 0x17bc4dd809592a2) (w 0x1bec38388bb10ce 0xaf400488110b06 0xf204cc0b3105a 0x293c37d88bb1376))))) (q (q (q (q (w 0xc5c04c80790fc2 0x4ac3f983a1013e 0x24059882d01fa 0x20b401481011006) (w 0xc28540098166 0x359a001c1cd0332 0x2efc05b40298a9a 0x18e40e7806b048a)) (q (w 0xa744ef82bf0c32 0x219c2f7841f084e 0x1bec38381c10cfe 0x54201ec2770dfa) (w 0x314233810d02ba 0x1ae06587d7016e 0x63c4f88305003d 0x1854023806b0082))) (q (q (w 0x4a415f82dd0c32 0x106420f84270aca 0x9dc4ef81c10cfe 0x219c37e87eb08e6) (w 0x7e38286250df6 0x2022035c0dd1085 0x173c0544099805a 0x2a600c800e813f)) (q (w 0x1cd419c8c4d101d 0x1d400484f90a8a 0x204c65e81bb1252 0xb4c1a382af0196) (w 0x28f44fd800f00e2 0x14b42cc87131292 0x383a059c00f00e2 0x6405940b583e2)))) (q (q (q (w 0x144409382fc8167 0x12243e4410189c6 0x4440741298fba 0x260429b87148257) (w 0x205405987dd0192 0x51600c800f00e2 0x38a0a4c29b001d 0x13940598c8d09c6)) (q (w 0x19a0a8c2d5028a 0x51427280b3059e 0x314c1be406782a2 0x1c4c38b89490d86) (w 0x1b0c626837c8167 0x1c8439281459292 0x2acc351806882a3 0x242548bd10e46))) (q (q (w 0x10fc2cb814901ba 0x2cfc5e887250d86 0x2425485970ba2 0x321c084406981ba) (w 0x19c2cb8a7a8213 0x314c53a8d9a8293 0x1adc35989491176 0x63c0a483cb09b6)) (q (w 0x58c2e88b3f075e 0x165c00480dd00ce 0x138c27280f08293 0x58e5a587de82b3) (w 0x2a20aac46b02a9 0x65c58841498292 0xd1c5f181898346 0x16fc00941978292)))))) (q (q (q (q (q (w 0x7545888b93029a 0x5241a38197056a 0x5241a388e28027 0x27a457381fc832f) (w 0x35620d0c2ff17ea 0x68470f866b06f6 0x3c41bd8c7c8343 0x19c00981970342)) (q (w 0x4e7808149068e 0xd1c5f1818911c5 0x9640eb41898292 0x53c0bb82b5032f) (w 0x53e1a38be71242 0x238c0bb819705fd 0xd1c0a7815b17c6 0x4e0c480130292))) (q (q (w 0x19c2e7858b013d 0x51438b409f8292 0x2484180859d0e26 0x56470f80e30062) (w 0xabc065876909c6 0x5241a3801305a6 0x27e004809f001e 0x5dc02e814d0ec1)) (q (w 0x1da4157809f13d2 0xd1c00982d31252 0x27e21980138292 0x138c12084e509a1) (w 0x4e0338013013e 0x321c1f483e7088d 0x310a033c51b05fa 0x344c643409f8c66)))) (q (q (q (w 0x9a0a2c2fd0a3a 0x27c0a2820d05de 0xb94055817d00ce 0x19e271801309ca) (w 0x5520a2c4650a0d 0x51407c846b072a 0x53e2e7858a8293 0xf641bc83e9088d)) (q (w 0x344c68d806282b3 0x27c17881590a3a 0x4cc053812702f2 0x19c17a84e309ca) (w 0x214422341598026 0xf34689851c8313 0x49c0998159093e 0x4c0bc809f0312))) (q (q (w 0xbd427284e3014e 0x20c10f415980ce 0x5640a788610932 0x29c093809f0312) (w 0x5e427184e50266 0x19e009806705ea 0x18c69c849f0311 0x19c0c482fb00ce)) (q (w 0xfd41f4851c8107 0xbfa041c1890106 0x20c04fc4e3014e 0xbfa041c06709ca) (w 0x20c0a7c4e30266 0x1142041c06709ca 0x124c006840709c6 0x84410680171cee))))) (q (q (q (q (w 0x29c1798026802f 0x20c27284e3041a 0xb940a480aa804f 0x18c271801300fe) (w 0x83401382f902b6 0x52603384e50106 0x173406e80b30b39 0x32c070820f0062)) (q (w 0x14540ff80ab028a 0x2b94031800f0292 0x24108820d02b6 0x13942718083002e) (w 0x19c01382f90602 0x4440a8894e8167 0x5fc2e680dd0026 0x2cc0aa80cb01f2))) (q (q (w 0x5c004801309c6 0xc403384e50106 0x2aa00bc465001e 0x138c013801705ca) (w 0x2cc22c801909ca 0x127a00bc4e509c6 0x83403084e5029e 0x9e0338b230632)) (q (w 0x834013809f1581 0x29a013c4e500ce 0x18c0a28a5d09c6 0x139400b8067004e) (w 0x138c0938a5c804f 0x5c03384e5004e 0x5c0338a5c804f 0x55400c80e88107)))) (q (q (q (w 0x37401380130222 0x20c271812d0c66 0x127a04fc01709ca 0x255400740a79a52) (w 0x3744b880a70932 0x18cc17b809f0602 0x49c099812d0a2e 0x19c272808309c6)) (q (w 0x5e01380170a8a 0x1c7c46d8935001d 0x44406e85bd129e 0x1c400b80750026) (w 0x2e2013c019001e 0x1394145806789c6 0x203c51587c905b6 0x7c401880130222))) (q (q (w 0x64007807100ea 0x25247074083802e 0x20c180859d0e26 0x1c403a81f10062) (w 0x20e00b8019001e 0x27e06b832f0ea5 0x186c15089c3016d 0x109421381e5021e)) (q (w 0x27c296860f0412 0x1cf4009811104ce 0x1c4c32b80830892 0x1c5c36187151566) (w 0x6400780710b3a 0x27e00b80750012 0x634053c1b9040d 0x17bc3a989ab030e)))))))) (q (q (q (q (q (q (w 0xba059c59d0e32 0xa5c0f284fb06da 0x9e413d80b3065e 0x24e4051873d013e) (w 0x14b4104865309d6 0x1c545598713147a 0x4c40981110b3a 0x640078071002e)) (q (w 0x13945208084813f 0x11a42b6854510fe 0x14b404f82b70552 0x4c2ce87151566) (w 0x3c03880270106 0x3b2009c0170032 0x6a41448d8f05b6 0x6400780831272))) (q (q (w 0x12ca009c0130602 0x20841be80178a42 0xe641bb80a48033 0x9e2328145088a) (w 0x20e29680311785 0x27e007808588ca 0x3c03881291025 0x2a40098120814b)) (q (w 0x2a60d682028027 0x2ce1fe8ba70701 0x2de05d81ff004d 0xb8a059c0130165) (w 0x324059800f0a46 0x20841498013005a 0x4c171802c8177 0x35e00780c91b42)))) (q (q (q (w 0x119406b802b0a7d 0x94c00740bb8176 0xa4c05d80b70106 0x1ee1d4807a8177) (w 0x31945a08b691779 0x4c016811104ee 0x1d44da800881c3 0x9dc33782bb1176)) (q (w 0x1f3a074c013005a 0x9bc0748bc10902 0xae4009802d1c56 0x1f3a074c7e30222) (w 0x3b61378bc1118e 0x15143e7819f0e1d 0x238404588c7001e 0x19c433a88db1566))) (q (q (w 0x3a4035850101da 0x4c01685791c56 0x104209408b8fc6 0x1f3c37a82c3031e) (w 0x1f8c0238173059e 0x10632186230116 0x5cc02089c70f9d 0x329a020c0470116)) (q (w 0x86a045c2cf0b9e 0x22c00740e98a9e 0x3b6009802d060e 0x29410e826f15ed) (w 0x1ac076808b001e 0x4c016857901d2 0x3a602381730082 0xb3c045822d0149))))) (q (q (q (q (w 0x235a052c04702e6 0x128c349807501fe 0x2abc39286c309be 0x63c05280dd0a9e) (w 0x4c01680e90f86 0xb3c02381730082 0x3a660488e0814b 0xb2076c02b081d)) (q (w 0x382c34a40f989aa 0x3c0388013005a 0x4862908d5e821f 0x49e0478cbf0011) (w 0x1c94361835f0d0d 0x12a4009802d0b6a 0x1d401241298012 0x120406e81611b36))) (q (q (w 0x967808013074a 0x1c844a480111c1d 0x37425480130dae 0x4c1ac811303e2) (w 0x2d2089c3690012 0x29dc038846908d6 0x2425482db001e 0x386205ac0dd06d2)) (q (w 0x11e2096c53d095a 0x2d8414080050096 0x153c0518a37154a 0x109c20c85b30e7a) (w 0x2d4096875d084a 0x252451e867b1566 0x1d5c390871f0e46 0x2425481130222)))) (q (q (q (w 0x374282802506d2 0x492002c013005a 0x8141754025831a 0xd9c191864b0236) (w 0x128c25585cd040e 0x15cc1c3802509ba 0x23463a85450aa2 0x23d477a86d10a5a)) (q (w 0x194c55986610d86 0x1c4c38a870d0e2e 0x204c39e830711c2 0x2c004800f00e2) (w 0xc9a025c013005a 0x4aa046c813165e 0x2c00482430ab2 0x1402585cf14b6))) (q (q (w 0x7dc34f40b58a0a 0x128c0f0803b0726 0x296c0f8808d016a 0x2c282804b0b9e) (w 0x6aa01dc013000a 0x7b4025c2910eda 0x3145c785cf008e 0xec09e85c508d6)) (q (w 0x1600982db000a 0x21400981ff0095 0x20c007403b801e 0x11146bf84428097) (w 0x165428081b30426 0x1ada01dc03b013e 0xc4508841f0452 0xb6416780b70d52)))))) (q (q (q (q (w 0x4c00580090076 0x38201dc00f000a 0x4c1d2872b1206 0xec2e8408381ba) (w 0x235464c8b5a8077 0xc42ac403b8076 0xee01d804a810b 0x25e46f182e5185d)) (q (w 0x291c36b404b8946 0x4c06e84e30096 0x12e01d80570b9e 0x13947808213004d) (w 0x1401d804b0056 0xee0188082804f 0x374254801301f1 0x11b2025c0750012))) (q (q (w 0x1f22041c59309a6 0x3c03889351822 0x1402580830b9e 0xaa2041c2cf004e) (w 0x27e007810f00e2 0x329427580d1014d 0x1e4413384270412 0x2acc376851f13be)) (q (w 0x1acc2d586530cae 0xc0c18286b70d72 0x173c1f289c30602 0xaa40c7812f00d6) (w 0x204c39e87c91c16 0x44413b80090af2 0x20c04f8013005a 0x17e4013800500ea)))) (q (q (w 0x20c0888277007e 0x1d4009802d0012 0x372002c005004e 0x23c04580278252) (w 0x9a01fc0050192 0x9e002808f0192 0xb43ee80af0f85 0x2c404780090026)) (w 0x112402080bb0192 0xfc08880270166 0x27800a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,0xf906b02a40fa05f),(1,0x5a829412603701ac0b404e01b00b8050027),(2,2040043),(3,16980213949),(4,1785946),(5,2089179),(6,13825851550),(7,16913473660),(8,6308978773),(9,2039995),(10,0xda061827813809b),(11,23690330219),(12,0x1d40d604c01b80bc056),(13,0x1fa0dd06a82ec14a095),(14,0x16002600b0050009),(15,0xbc83f815007e03c816c07c03b01c00dc044004),(16,0x1f80ea06a02e8150054),(17,0x6940fe06702f016c0aa045),(18,0x4e02600c4042004),(19,0x7e83e4150098),(20,0xb801b00d602f),(21,0xfd07c835c1aa0a9),(22,16711630906),(23,0x18d02100dc066004),(24,0x7c83580fa05f),(25,0x9d04680b403e01d80c8054017),(26,0x1a10bf04d80fe05601d80e006e018),(27,15906250926),(28,0x7f833817e0b7),(29,0x3f81f20d605b02a013007d),(30,0x2f206602d80f807603801b80a0044004),(32,0x7c835c150066),(33,0x7501fc0f006f),(34,1245321),(35,1376393),(36,0x1660b0019c0bc057027013008402c00f006402e004),(37,17047691476),(38,0xfe05e02ec15409f),(41,0x5c02c806e016809c038004),(42,0xd404e026012c08402c0110070024004),(43,0x8003f41d60d5),(44,8121049124),(45,8120729636),(49,13691617436),(50,0xff07582f017609f),(51,0x758288132095),(52,0xfe07c83a81b40d505b82a00fa067),(53,17046683768),(54,28790448215),(55,0xca813805c01e),(56,1024085),(57,0xf804c01e0072037),(58,16711901396),(59,0x6a8308144095),(60,0x6a82f0152099),(61,0x7f033816c0ae03e),(66,0x1f20d603e819c0b6057),(67,0xf805d02d80f0033),(68,0x1ac0b805b8298146098),(70,0x6d03581a8054),(71,0x7e83e41d40db),(72,0xcc05d82b4134094),(73,13020446739),(74,0x5f828013603f81e40aa03e01c00dc03c018),(75,0x18901d0078036015),(76,12483231802),(77,0xb604c02100d806602c011006c024004),(81,0xb3019c06e02f),(82,0x7c835c16e0a8),(84,0x13807402e01600ac04401e),(85,0xc2051026812c094),(88,60480052191273),(92,0x610288132095),(93,0xff07c83540ac037),(94,0x31017e03f81780b604e),(95,0xbe05b82b8144096),(96,0x5e02dc13a099),(97,0x1f80f906c0354152099),(100,16712024175),(102,0x9b01fc0ce04e02100ec070037019009c032004),(103,0x13809802e0160078038004),(105,95668787273893),(106,0x1fa0ec06a82ec16e0a9),(107,16913473770),(108,0xb501fc0d604a),(109,0x22c03600f006002e012),(110,17047691390),(111,0x14008c015809c03b01b00a403c019),(113,0xc205b8288132097),(114,8121049167),(115,0x5f02dc13e099),(116,68724980146226),(118,0x1fc0f906b83541700a9),(119,0x7f02d815c07c016),(120,0xd706102dc144097),(122,0x3f41b00d706a831816c098),(123,0xd506102f01700a2),(125,0x6b02d8136097),(127,0x7483781b60ba),(128,0x1da0eb05e02ec14409d),(129,0x7e837417009d),(130,14967029935),(131,0x1da0dc06c035415809b),(132,0xed06a83301760b8),(136,16711598134),(138,23623065679),(140,0x15a02f016c0ae01a),(142,0x36819c0be05d82dc154097),(144,0xea05402600da05e),(145,0x2aa06f036819c0aa004),(147,0x16007e83e41d407f),(150,0xfd07c8354152099),(152,0x6900d805e0270130038004),(154,0x17e03f81ac0ce057),(155,0x3b81d80eb06502fc17a0ba),(157,0xfd06e83541760a3),(158,0x7c8354132088),(161,0x18402600b0038004),(163,66526561083412),(169,12684894363),(171,0x3e41d40d405b82a4148098),(177,0x17006b02a00dc056),(178,0x6a01fc0de054),(180,0x6b82f816e099),(182,0xab019c0b6057),(183,0x3641aa0c506102fc14409f),(184,0x1f80ba05b01fc0f803f),(186,0x18902600b0038004),(187,0x6d0270136097),(192,0x2fc0fe05d02a00b6028),(193,0xb002600cc05e),(194,0x2cc0de06b82580ce026),(197,0x19102600b0038004),(200,10805821596),(215,0x1fe0fc07c835c1aa06d),(216,0x12401600a004a022),(223,0xc8813805c01e),(224,0xd0816c086032),(226,0x1d00b805b82a4146088),(227,0xcc813805c01e),(234,0xff05b82bc146096),(235,95668787273890),(236,0x5b02b814e0a2),(238,0xc2813805c01e),(240,16710885463),(242,0xc6013805c01e),(243,0xce8148076023),(245,0x8b813805c01e),(251,0xd605d02d80ac033),(253,0x7502b81560a5),(255,15772328085),(256,0x14003c80f807002d),(258,0x12a03500b8056025),(259,0xc4013805c01e),(260,0xb801b00ce04f),(261,0x7f83b81d80eb06f03281740ac),(266,0xed06e0354184094),(274,0x15407e03500f805b),(279,0xff07783ac1be0d7),(280,0x1d00b805702a414c088),(281,0x1850210088024004),(282,23623065631),(284,17047683198),(286,0x5e02500f206c),(287,0x1d40d40510270130095),(289,0xff07c8350132066),(290,0x26c03801b80c806202f),(293,0x1d60d505c02b41520a2),(295,0x7682a014a0a2),(296,0xc201b4038004),(299,0x6c835416c036),(301,0x17e03f819c07602f),(312,11879694508),(313,0x18d0210088024004),(314,0x7f835816c036),(318,0x1ae0b805b82a0144099),(320,0x2d814c09c03b0170088036004),(338,0x18803781ac09c01e),(349,0x14107c835c1aa0ba03f80e006e032),(352,0x7902900ec06e029),(360,0x1840b70548298144099),(369,68726859595835),(370,0x758354184095),(388,6107619413),(389,0x8003f41d80d5),(392,0x1f009803d01d00b0038004),(393,0xbc02a0130079),(394,0x7f03f00f806f),(397,0x6b02d80be036),(404,0x4d80de05602700f80700370190078030012),(406,0x67431a055029011406e004),(408,0x1b40be05d82a8136097),(409,25636626479),(410,0x59026c06c01f00e006e023),(411,0x15402a813805c02c00f0070028004),(412,0x7f837c1ae0ae),(413,0xbf01fc07601f),(415,0x2d813008403b0160088036004),(416,0xab016c0ae046),(417,0xd08114086032),(418,0x1d60d7067832c1780bb),(420,0x10007f83b81ae0bb),(425,0x3f41f00d506501fc0f005f),(426,0x7f833817e0bb),(432,1687751),(439,25503432806),(440,0xdc06c035419a0a2),(442,0x26c0fe01d80e006e026),(446,0x16006b02600bc056),(453,0x2e006e0358138042004),(455,0x1e40ce0570290118070037),(456,23891640397),(460,13691822274),(461,0xfc05d02d807a036),(462,0x6602ec148094),(465,0x3a01700b605702a4144088),(466,0x7f02e816c03f),(472,0xda05e828c13c09b),(475,0x1700a0013807c03801b80b8052004),(477,0x2000fd07503681a80bc),(482,0x7c83580cc05f),(488,7382859870),(489,0xfd06e033015a094),(490,0x17e0b301fc0ce04f),(491,0xb00358130056),(493,0x1d00bd05802a412a088),(498,34088887443481),(502,0x77837c1ac09e),(517,0x7c03580f005f),(522,1712332),(537,16712024283),(540,0xba05b026007e018),(543,0xb003a813006a),(551,0x16006b03500b6054),(556,0xdc06c03541840a2),(557,0xff06e835019809c),(574,0xff05e02ec15e0ad),(575,0x16007502600d405e),(577,92369178116190),(580,6912548889),(582,0xbc05682a4132094),(590,0x5b82a4146094),(603,0x9803701b00cc05e),(609,7382859801),(611,0xea05d02d80d403f),(613,0x1f20d906a81b80d8056),(615,0x17f02f016c0a401a),(617,0x10007f83ac1ae0b7),(635,0xdd06c0354184094),(644,0x4041fe0d0065031817e0b7),(647,50033617985561),(649,0x2ac0d605401780a4028),(652,0x7f037016c0ae016),(660,0xfc07c03a80f006d),(661,0x1ae0c205c02dc1500a2),(672,0x6a82f016e099),(682,25636626511),(684,56631157809239),(685,0x3fc1d00b805b82a4146088),(708,6912958551),(710,0x5001d40a804c01a8078038),(720,0x17e05b01fc0ae03b),(733,0x17e03f81b80bc03b),(756,0x7f035819c0bc026),(758,0x7f037c1ac0ba05c02dc150098),(759,3547457),(760,0xea05401e40d806a),(762,3252489),(764,6107602969),(773,0x17006a02a00d8054),(779,3186967),(782,0xfd075837017809c),(784,0xbf01fc0d6057),(786,3514649),(791,28723265586),(793,0x7f83bc1d609e),(795,0xb801b80d602d),(797,3252519),(798,0x7f03f0130018),(799,0x6702b8148088016),(800,0x6a82dc148099),(804,3186987),(806,0x5c02dc150096),(809,3449189),(812,0x1ae0c205f02e016e0a9),(813,0x1fc0fc03e01e40ce03e),(816,3383611),(817,3416379),(819,0x7d03600ec06e01a),(820,0x7e83b01b80bb),(829,3416411),(830,3514715),(831,27985068082),(834,0xf806e03581aa0c4),(838,3219787),(845,3449173),(854,0x5f02ec15a094),(862,0x1fe0d806b83181860ae),(864,0x7f03f017403a),(865,3514721),(867,0xfe07e02d80f803f),(871,0x7f037019c07c026),(876,3416427),(878,7248093209),(888,0x1f80f805f01f00de067),(900,0x5c02a0144094),(901,0x6f82e8136095),(903,0xff07e83e41dc0de),(909,0x1fa0bf05e82d815c09e),(918,12617973923),(920,0x14a02d0138096045),(922,0xff07703781760b7),(923,12819243180),(941,0x1bc0d706302fc16e0a7),(950,0x7e033417a0ba),(952,0xbf01fc0bc03b),(954,0x17005402600d8018),(958,0x17007502600fa018),(968,0x26c03e01d80e006e026),(970,0xbf81b80ce057),(980,0xb801b00be04f),(1059,12617809977),(1060,0x5b02a00f2039),(1063,66525956866098),(1072,0x7e83b41d609c),(1073,0xce81b80ce046),(1075,3383607),(1078,0x5e02ec15e09a),(1079,0xb301ac0ce026),(1083,0x4d80ce03e01c00dc064029),(1089,3481959),(1094,0x8003f419a0cb),(1098,0xb501b80d602a),(1103,0xaa016c0aa005),(1105,0x7f03381780a4032),(1109,28186763351),(1111,8120631301),(1112,0xb301b80ce04f),(1115,25300942889),(1117,3383679),(1118,3137913),(1120,3416405),(1122,7248502869),(1125,0x7f03c81b80bc038),(1127,0x6c035c0be017),(1128,0xbf01fc0b603e),(1129,0xbf037c0fe03e),(1130,0x10007c835c1aa0b8),(1133,3416445),(1136,25502392379),(1141,0x7e82f817609a),(1148,0xbf01fc09e03e),(1149,66524614565913),(1151,3449209),(1155,3416421),(1156,5),(1157,0x8003e41b00b7),(1160,8120942648),(1165,69827109437531),(1167,0xbf01fc0ae03e),(1169,0xb301fc0ce026),(1171,0xb301fc0ce046),(1178,3113085),(1185,0x15603f819c0b6057),(1187,3383639),(1188,3449175),(1191,0xbf01fc0bc037),(1198,0x17e05d02d80fe06e),(1199,66526158405700),(1200,3481929),(1202,69827109306430),(1204,8121049156),(1210,7248453714),(1211,8389599292),(1212,0x6d03580fe05f),(1222,1024121),(1226,0x11801c006402c014),(1227,23623090201),(1233,8121073772),(1237,0x14001f00e005a025),(1240,23891632196),(1241,0x1fc0dc03e01c00dc064026),(1245,25636626463),(1249,2883609),(1253,3088409),(1254,2883613),(1258,0x6a82f0148099),(1260,0x16603f81ac0ce026),(1265,24696946729),(1268,0x1d40be05d82b814409a),(1270,25703579684),(1273,8121057316),(1275,0x28007f01e00ec070019),(1276,0xbf01fc0b603b),(1280,8120868946),(1286,0xbf01fc0d605e),(1288,23623065687),(1290,23891632164),(1292,0x8003f41d60dc),(1293,27985420396),(1294,0x3b81d80eb06502e815c0ac),(1298,0x8003e41d00b7),(1304,8120942617),(1308,3014701),(1310,3449191),(1313,0x166037019c06e029),(1314,8120631321),(1320,94569275646117),(1321,0xea05b01fc0d403f),(1325,0x8003e41ae099),(1327,0x1f00d505e02d81500a4),(1332,0xb301ac0ce046),(1342,8389599288),(1351,23892369516),(1356,8389484647),(1358,23892107332),(1359,23892369573),(1360,991257),(1364,0x6e03381780ae052),(1365,66526561099832),(1367,0xbf01fc0dc03b),(1368,0xa4019c0ae044),(1369,3481969),(1371,8523702366),(1373,0x5c02dc14c03f),(1378,24698019948),(1379,0x8003f415a094),(1383,11073658962),(1384,22817759317),(1393,0xb0015c09e020),(1394,0x7e83741aa0ac),(1398,0x10007e83ac17809c),(1399,15906717853),(1400,0x27407f01e00ec06e01a),(1410,0x17e03f81ac0ce05b),(1413,0xea06f82ec14409f),(1417,0x7503500da054),(1419,0xeb05f02f01760af),(1420,28521840648),(1421,8120844338),(1423,0x8003fc17c05f),(1426,0xb604f026012e095),(1427,66526158405709),(1430,0x15602f016c0ae016),(1432,0xaa01540a404d),(1440,0x26c07f01d80e006e016),(1441,0xa081fc0bc03b),(1444,0xea04c01e40d4039),(1445,24696963113),(1447,0xd705f02e016e099),(1448,0x14003c80f8078029),(1450,0xde06b835416e099),(1456,24696963149),(1459,23623090205),(1470,23623360591),(1471,0xfd06b8354152099),(1472,0x15602f015c036013),(1475,0xab04580bc05702300d803c018),(1483,0x2b405e02d814807601d),(1486,24696963117),(1489,2810185),(1492,0xdc06b8354132094),(1495,0xb801b809a045),(1501,1663173),(1502,0x4d81ac0ba05b02a00ac038),(1505,8389492830),(1507,0xbf01fc0d603e),(1514,0x15a02f016c0aa01a),(1526,0x1da0ea05e02ec14409a),(1527,66527701696560),(1532,11073953900),(1535,0xce057029011804c016),(1536,0x6702b814804c016),(1537,0x6a82f0170099),(1542,68726725263385),(1543,12685025454),(1552,0x18401600a004a022),(1556,0x7e82ec148094),(1558,0xaa01540a4043),(1562,0x14001f00e006001d),(1574,0xab016c0ae016),(1578,23891304484),(1579,0x17e03f81ac0ce03e),(1580,0xff06b82dc14c09f),(1584,1941701),(1591,0x1f00ea05d0110074038),(1596,0x32003a00f0070036012),(1603,13691756731),(1608,0x7e82f81760aa),(1610,0x6e03601aa099),(1611,0xf206702f015c07e01f),(1614,1671365),(1617,0x17e0b301fc0ce02f),(1618,0xb201b004e023),(1620,8121057321),(1621,0xbe05c02dc1520a3),(1622,27985281092),(1624,11476992165),(1625,92919739654292),(1626,0x6a82a4148099),(1627,0xbf01fc0ce04f),(1629,0x6b82dc14c099),(1630,0xff05d82e016e0a6),(1631,23623360603),(1632,0x26c07f01d80e006e026),(1642,0x10007f83ac1ae0cf),(1645,0x14003e80ec06e019),(1655,8120918101),(1656,0xd60618278130097),(1662,5704925234),(1670,0xea06b019c0ac055),(1672,0xfc06e82f41740a5),(1673,0x76835419a094),(1680,0x6b8354188099),(1687,0x5e02e01520a3),(1688,0xa000f8052019),(1689,0x7503580da056),(1690,0x5b02600f2039),(1692,0xfd07582f81760ad),(1695,0x7902d8154070014),(1696,0x1fe0d706182b813c096),(1697,0xff05c02dc15e0a6),(1699,0x5f02dc15e0a9),(1700,0xff07e03e01bc0be),(1713,0xda05e82e813c09b),(1716,0x6e035c1aa099),(1718,0x5d82a813e097),(1719,59380809392215),(1725,0x6a026c130095),(1731,0x6b01fc0cc05f),(1732,0xfe07e03580f805f),(1734,0x17e07502d80fe05e),(1739,0x166035819c06e029),(1741,0xbf03580fe03e),(1744,16913350765),(1750,0x5e02a4132094),(1751,0xfc07501fc0f806f),(1759,0x7f03f01f0078),(1761,14832402589),(1764,0x2fc1700af0548298148088),(1765,0xfc06b03500f8053),(1772,15704514671),(1775,0xea05d01fc0d403f),(1776,0xfc05d01fc0f803f),(1782,0xff07e03e01dc0be),(1785,0x17e07502e80fe05e),(1786,0x1fe0ec075832815e0ad),(1790,0x1f00b60540288130094),(1793,0x7e83b01b80cc),(1795,0xd08148076037),(1802,0x5e02dc1520a4),(1815,0x5c02a014a094),(1821,0xfc04c01f00f205e),(1841,0xbf03a80fe03e),(1842,92369178271801),(1854,0x1480840110050018),(1855,0x5d82e015a0a9),(1858,0xd40518270130095),(1863,0x2280550298070030015),(1885,7382851669),(1886,0x10007f83b816e0af),(1898,16040935583),(1899,0x5e02dc15a0a9),(1903,0x6602f415809b),(1909,0x7e82dc15a0a9),(1912,0x7502600d4021),(1914,68726389440559),(1923,6912925781)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2464545 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x44405d81e10ab1 0x21201fc00b0012 0x20e013800f0892 0x2943ef84890f95) (w 0x14010803f0106 0x2c004801300e2 0x120a01fc027001e 0xfc020c041078a)) (q (w 0x28942f680fe807f 0x8401d82cf00d2 0x4c0078071000a 0x104013803f0ba2) (w 0x70c66d87c28077 0xe9413b89b30576 0x235448582b70222 0x1744020803b08ca))) (q (q (w 0x324010803f01ba 0x1c40028013005a 0x22010c027001e 0x107c55440278016) (w 0x324265403b83c2 0x78401d84b6807f 0x11b4185851f007e 0x2416c85cf0b26)) (q (w 0x1401080c90016 0x1b844cb877c8077 0xc46d08a1b0d6a 0xc6002803b001e) (w 0x44bc808f001d 0x644a181828003 0x252406484330012 0x37cc39286c30e42)))) (q (q (q (w 0x4c06e80210002 0x12a000c0050062 0x14841e8401981da 0x440044031902a) (w 0x1406484330062 0x1c6c56781568023 0x2c7c1dd8ed504c6 0x106400785cf0e1e)) (q (w 0xb64000801900e2 0x10cc00480110946 0x270a008c021000a 0x4440a87c9002e) (w 0xb8a008c0050192 0x44015800f035e 0xb6400080c90032 0x14009802d0042))) (q (q (w 0x11c09680c28003 0x3e000813d08d6 0x296c0468f071a19 0x400285cf0486) (w 0x49a000c00f00ea 0x12a42dd87250d86 0x4c016800101ba 0x1d400480d70192)) (q (w 0x11e2000c005001e 0x3af419c4005867e 0x411c400f8b8e 0x2dfc6438d108023) (w 0x34841f88079196a 0xf0c1df809a8027 0x46f640178142 0xbdc1d882fe8033))))) (q (q (q (q (w 0x1740bb40219ada 0x75a015c9e9042e 0xb61a382b5034a 0xb41a382cb055d) (w 0x27a40158330805b 0xac0d380208057 0x861a3802d0016 0x47412e81050e69)) (q (w 0x840058081068e 0x14a460687d28057 0x1cd407584a31082 0xd1c08e802b04ba) (w 0x4010800b0102 0xb453e8e3a805b 0xadc251802b01d6 0x96412e8cbd0e6a))) (q (q (w 0x2041a3800b023a 0x53400a402b8042 0x96417b82ff09ce 0x1f401582b503aa) (w 0x861a3800b0042 0x1fe2015c0010ba9 0xb60008d3500e6 0x3152018c3a9071d)) (q (w 0xee3248233040a 0x2c5a009c0131ad1 0x308201fc3390b86 0x70443b84270466) (w 0x1d6c2e640418cfe 0x5e46b1404b8672 0xb9405582af0516 0x2c16584e301e2)))) (q (q (q (w 0x13dc22c400b89ca 0x19f423b406980ee 0x107c04e8b810c5e 0x427f4071965a) (w 0x1d6000883480e7 0x205a03cc0010fa5 0x423840838002 0x22e0008822810b)) (q (w 0x2102046c00108dd 0x43fc408f8002 0x27e000883a8137 0x1d42052c0010ba5) (w 0x43f340a78002 0x2ce00082de815f 0x31ba05ac00114bd 0x46df40b78002))) (q (q (w 0x30e00086848177 0x1bc2064c0011a91 0x404340d18002 0x35e0008dfc810f) (w 0x102a06ec00106a5 0x31c10a40018002 0x15742af81ea81c3 0x1bec4a38863170e)) (q (w 0x22076c57b0752 0x22bc05340f9890a 0x43e5a4809e81ff 0x242088c2cb0389) (w 0xb3413e409180c2 0x46e32d808e8227 0xeda027c04f00a5 0x130400440538572)))))) (q (q (q (q (q (w 0x4962628008823b 0x22093c4950011 0x12440044129879e 0x4b624b80088257) (w 0x22097c4870011 0x11cc09c40098916 0x4e623983d88267 0x5209ec47307b9)) (q (w 0x1841e9401588e6 0x526087858c828b 0x13a0a7c2cb0495 0x97c0b4404f80a2) (w 0xae405740519976 0x13820a8c8490136 0x2ebc00e4155804a 0x2e745a583b9076a))) (q (q (w 0x63c5d78e7c803b 0x7942fa84e1004a 0x741d384d90956 0x765a5857104d6) (w 0xa740e489ab0081 0x13b44e682508083 0xa740e482330082 0x1b0c37d8867120e)) (q (w 0x70438385ef0e0a 0x15f437e867f084e 0x5560aa8bee8083 0x6341c581750549) (w 0x15b20abc5270a4a 0x4c65b381310a96 0x12320acc521013d 0x4dc10581130172)))) (q (q (q (w 0x118c22f8405010a 0x1cd427284e301e2 0x2e619c85cd0072 0xabc16584e503ad) (w 0x18cc2e08c5901e6 0x82a05cc4d30172 0x1704202813300ba 0x118c0bc8039068e)) (q (w 0xb9407880ab017e 0x134c05c84e309ca 0x1f9202ec339004e 0x2e629087d111f6) (w 0x2fe2e6832302b2 0x43a089c5211de1 0x2b9411f410f8a42 0xa2c08181b3036e))) (q (q (w 0x40e16585af1c2a 0x139c1bf80850d79 0x214742849c810b 0x12c1bb84e6810b) (w 0xf6c1188111088e 0x303c0428073008a 0xb2c08185a7063e 0x3c28f805d017e)) (q (w 0x33bc589400f8672 0x9c0078b550097 0x147c02e81590672 0x10340758462801f) (w 0x12e0258158810b 0x1b0c05fc11309c1 0xc7408183130e0a 0x522081c1590a3e))))) (q (q (q (q (w 0xc4c38385ef0a42 0xe5c21e84e7093a 0x380c2d783f70602 0x12c22e810315ca) (w 0x10342018409010a 0x1740ac800f0ad2 0x3e19c851f004e 0x12e6d0802b09a5)) (q (w 0xa0c055400f801e 0x17c1f481330b5e 0x964648851d0272 0x138c078852b056a) (w 0x204013856309ca 0x17e1a68d4700fa 0x173425180510241 0x12c02f834d1a8e))) (q (q (w 0x22dc3f240858a3e 0xadc0ac85210afa 0x2142a282611a86 0xd346a3804b00be) (w 0x12007c51f001e 0xeac0f38b9700aa 0x19fc4198807013a 0x107c29085310a5e)) (q (w 0xd04626867b094a 0xe41a383f9128e 0x31340658909055e 0x9c37e86fb128e) (w 0x564166857b000b 0x56408785848073 0x2b8c1d580488097 0x44c41987d102ce)))) (q (q (q (w 0x1484298852f0172 0xb2c62683411212 0x1444189470d86 0x12c38186fb0e0a) (w 0x56469984a50072 0x33f2002c00f004e 0x61c0674039810e 0xc5c2a04049831a)) (q (w 0x10c3ca81348097 0x22042c09f00ea 0x4ca04ec0f90e16 0x47400640b982f6) (w 0xb2c65840cf824a 0x23ac6bd828b051e 0x132081c3171922 0x7ea026c07d03f6))) (q (q (w 0x16d2087c2fd10da 0x44e2ba84a9099e 0x2f0a054c2490151 0x1b3a08ec08f0002) (w 0x48619e855f0396 0x3de27284e301ed 0x20a092cd2f00ed 0xfa409e413593e6)) (q (w 0x4bc4468ede826f 0x16a42d6823b01f2 0x4ac2d880a511a6 0x2fc275412f91a2) (w 0x1bf448387050d86 0x151c26140bf8b0a 0x27c0ac807500f2 0x742a3843e8273))))))) (q (q (q (q (q (q (w 0x1c1448486c31566 0x4f62c2870312c2 0x9c09e89691065 0x5262a888b0827b) (w 0x2aa0adc3171805 0x111c1cb828d0366 0x1c5788499022e 0x2942d641618602)) (q (w 0x5842468ae502cf 0x253c38f86630132 0x3142bd809b0002 0xb40ad815116fe) (w 0xc6a0b0c5b1056e 0x2594000c001057a 0x5820b9c5b1074a 0x22c04c85a1117a))) (q (q (w 0xb40ad815116fe 0xadc0ad8173056e 0x586016815116fe 0x2dfc15e82750ff9) (w 0x9a0bac02d02a2 0xc7424641779422 0xb415b8c0282f3 0xba4036866482ff)) (q (w 0xa540b0806b004e 0x26c04580870132 0x45c1808b7f02b6 0xadc14681b30156) (w 0x5fc00383970196 0x3140bc8ae5088e 0x5d2036c02d02a2 0x2dfc15b815b02e6)))) (q (q (q (w 0x5da0b9c02d02a2 0x9c59689490d6e 0x5445bf808b0002 0x60b9806d005a) (w 0x58407780fb0011 0x1b4192800100d6 0x5cc04d808b0132 0x5e457284471776)) (q (w 0x3140a88b7f02b6 0x212000c2b7005a 0x5ec1f68105143a 0x2eec1f9800901f2) (w 0x5142238317000e 0x112403582b70516 0x41c334402d8256 0x2eec04e80091cfe))) (q (q (w 0x314095808d0186 0x31403c82c3015e 0x2622482b7005a 0x52c00d861d0085) (w 0xc5c17c828b0512 0x3bc191832b0132 0x1ac15b80090a32 0x5bc09980aa805b)) (q (w 0x2bc24e865901e2 0x111c03c83970586 0xc7c5728ba90886 0xa2c11b8317000e) (w 0xd5a036c2b7051a 0xac40f7817d04aa 0xd5a042c1d11956 0x27a077c2ab1b92))))) (q (q (q (q (w 0x6ec03a85e909c6 0x3cc07782ad020b 0xac2077c0af00d6 0x21403b80ef020a) (w 0x1ac15b82870952 0x31403c82c3015e 0x37ca077c00100da 0x6a40ac84a913da)) (q (w 0xadc07782890c3a 0x1ac000806d018e 0x3ce026801481df 0xa2430e812517da) (w 0x3bc18b80d50e5a 0xb0c0578eeb15ca 0x31c0628079008a 0x35600082b700da))) (q (q (w 0x274042812900ed 0x74c0674085850e 0xe5c07880f90562 0x214223849d1776) (w 0x1140b38317000e 0x4ac00082b716fe 0xb0c0758078810b 0x35404280af0c9a)) (q (w 0x415b802d0116 0x77c58c86a6805b 0x107c1d48bff08a6 0x314036808b00ea) (w 0x9c00082c300f2 0x2260e8808881df 0x5f4678808d08b1 0x3bac57282b1055a)))) (q (q (q (w 0x3e615b80010112 0x3e40dd8c0100e9 0x2bc013808b083e 0x138c09c40f981de) (w 0x1b4039855b00ee 0x9c15b804501f2 0x401680ef015e 0xe0c20f863e81f3)) (q (w 0x2dfc223808b00ea 0x3bac57280f9018a 0xb401380ef015e 0xc5c04e402d8002) (w 0x2204ec5ad111a 0x1ee035807500f6 0x1ec04580d50109 0xb0c057806b0656))) (q (q (w 0x11403981f880f7 0x32c1578737010b 0xb0c057802d1dd6 0xa1c15b800100f2) (w 0xabc1bf850881ab 0xfac1f781670b5a 0x32c06a81250b5e 0x2bc7758ae5005a)) (q (w 0xadc00080790586 0x9c036808c81ab 0x110c18b809900f6 0x3bac57280d50516) (w 0x403c82c3015e 0x31c145406d856e 0x3bac036800700c6 0xadc03c82c3015e)))))) (q (q (q (q (q (w 0x9c004406d8002 0x2ac06d815d0266 0x197c1cb86170126 0x76c0d982c9088e) (w 0x3f401680cb0526 0x22c18f80070096 0x190411b8ae51752 0x1b406280010a82)) (q (w 0x2452882b08013 0x1b43208541046e 0x415b802d0196 0x18c0db8e648013) (w 0x15041458289018e 0x2400082b7000e 0x7d40e98c0e805b 0x12e0228073010a))) (q (q (w 0x190406282b71c5d 0x7a416840638002 0x38c05581530216 0x18c0d98447072e) (w 0xadc32080c50a82 0x18e01684990002 0x1264046808906e1 0x344c143804a80db)) (q (w 0x39940b380a50b52 0xadc000800900c6 0x350203dc02d0932 0x2c11884e70556) (w 0x4441a3834f069a 0x11403d82b700e6 0x240318e650002 0x9c45fc80848017)))) (q (q (q (w 0x184007800b1a8e 0x240318e6500f6 0x1b401682b70002 0x2401680631cca) (w 0xf92000c2b70002 0x35bc03a40098602 0x27c09c8d690116 0x365c03a400b82b2)) (q (w 0x26c2b986e3147a 0x3140bc80af04de 0x27c0058ae50272 0x6cc080402d82b2) (w 0x42406380b3073a 0xc5c334861d0a72 0x31c630844680c3 0x24031c61d0b5e))) (q (q (w 0x26404d832500f2 0x1472004c02d00c2 0x834319800d068a 0xa3a030c06508fa) (w 0x2bc0db84e305ca 0x270c35f85ef1a62 0x22c0308099064a 0x26c01380790a1e)) (q (w 0x2457285a70b46 0x260168057014a 0x1d40b68ba31561 0x22c01384470706) (w 0x1af2030c0c51752 0x2eec1cc83771bea 0x1d2036cd2108ce 0x1b403dc08b0b12))))) (q (q (q (q (w 0x2b9424c85a3004e 0x15c052800900c2 0x1b7403c4009805a 0xc7476b8541015e) (w 0x240ac800b15ca 0x16bc070861c8017 0x2bc2448074805b 0x138c0168ae51dae)) (q (w 0x24005854100f2 0x17602f805c805b 0x2eec4fb80dd1685 0x138c172844700f2) (w 0x111a02fc06b1ad2 0x1c843298061953e 0x1e432080c5123e 0x247c39385ef13ee))) (q (q (w 0x1ac195805f0116 0x17403d405f8132 0x169c2d2805f004e 0x15c0168301062e) (w 0x2600080090016 0x4bc2548ab71bbd 0x161437d88bb0017 0x30a016c0090002)) (q (w 0x1bf4483851f151e 0x16bc00480010b0a 0x7cc0d281d880bf 0x542734037806e) (w 0xa140d983a280d7 0x1cb41274037806e 0x1bf203dc0b3016a 0x30a042c585195a)))) (q (q (q (w 0x21604280898706 0x118a059cc610185 0x20403e8361164a 0x128c03d8045006e) (w 0x35a422380731222 0xdc1c180be806f 0x24000805f1ad2 0x2fe470a40378b5e)) (q (w 0xa9c56285cc808b 0x29a465487e280bf 0x1cb4127828880e7 0x1cc1cf846300be) (w 0x2acc25180450be2 0x147c2c287031106 0x118c1cf8072808b 0x220c23f8ab300be))) (q (q (w 0x161438286c30e06 0x60a02fc0090002 0x115c15a81bb10de 0x3854144805f0b86) (w 0x11423f89f30352 0x1b0c0598c610882 0x161438187051106 0x16bc28f80370a82)) (q (w 0x2400081670b5a 0x1160528056806f 0x209a01bc063006d 0x35a02fc4a50952) (w 0x3632031c28f036e 0x161437d88bb0952 0x2401b812b0022 0x6d403140738002)))))))) (q (q (q (q (q (q (q (w 0x79c63c4063851e 0xefc00b813f0316 0x213c038847508ee 0x107c6268ef102be) (w 0xa4c02f837d09b6 0x1bec4a386fd0cf6 0x161438289090d86 0x4200bc0010012)) (q (w 0xb601b812b005a 0x2c2c153801505f1 0xa241bf845d08c2 0x4ac09d801b00ee) (w 0x5c016843b0936 0x2b9403982190256 0x1b0c65f4017806e 0x129c06f401b8e0a))) (q (q (w 0x1f5c4068a310956 0x1bec45d81810036 0x1c1c2f787050c4a 0x244026806a8037) (w 0x2340da84490036 0x4ac00b8445051e 0x3b5c2c282930936 0xdc0048ae500e6)) (q (w 0xdc24c8c9d0002 0x209c02f8118802f 0x1ab408b832311a2 0x107c160401b8122) (w 0x1ff4413880d0fd6 0x22ec00d83a511a2 0x161437e86fb0cf6 0xe7407980908037)))) (q (q (q (w 0x7c0c9805a805b 0x1d643fe880d06ea 0x1bec45d886711a2 0xe64016857d074a) (w 0x5e400d8d210706 0x400b80c50a82 0x126c572812b0012 0xf5a00bc0370932)) (q (w 0x1b0c09584d9094a 0x401b85850e0a 0x270c3e7401b8012 0x3d41cf843f14d2) (w 0x1c1436187031106 0x10ec00480010b0a 0x265200fc01b006e 0x2acc3ba8a31119e))) (q (q (w 0x161438286250e06 0x6c00f80051dae 0x5c57280ad0876 0x6e0048001006e) (w 0x7e01b806315c9 0x1411e402d8036 0x5c004801b005a 0xd0450a88208037)) (q (w 0x5409b8411073e 0xd541a585c10b86 0x2443568ac70352 0x28445de402d873a) (w 0x251c361802d009b 0x1bec382890710ce 0x2400085850dfa 0x126420a849b0256))))) (q (q (q (q (w 0x31457281790a82 0x5e01b80170036 0xddc22e84a31221 0x5c69084670732) (w 0x126400480010036 0x1fc1b04017806e 0x6e05c813308c6 0x5a016c045002d)) (q (w 0x1a200fc01f03fe 0x7c02e84e3011a 0xdc572853b09ca 0x11ea00fc02d002e) (w 0xca40b140458aea 0x11426c84a50956 0x43404983bd04ae 0x3ec00a851d07f2))) (q (q (w 0x18cc0068323022e 0x34e423e80910322 0x139424d812b00ca 0x5e4023854101fa) (w 0x2acc37e867b018a 0x1b0c37d88670e06 0x126403685850e0a 0x5c00480010a76)) (q (w 0x7c4ea822b005a 0x4ac026803715ca 0x219c06281790a82 0x161438286c30df6) (w 0x14ec24c801f00da 0xdc016801715ca 0x102006c0090002 0x66401d4015864a)))) (q (q (q (w 0x940a487ce802f 0x220c1b18365031e 0x242438385ef0e06 0x10e200fc3df0b0a) (w 0xc04003801f148a 0x3418b80010012 0x274689830a803f 0x1bec45d800b0932)) (q (w 0x44052858500ae 0x1c18b80090002 0x6c055400b801a 0x139427182e501e2) (w 0x21200dc31f062e 0x2341b884e5000a 0x1c24c80090002 0xb6006801f0016))) (q (q (w 0x193406589950ee9 0x2b414382830096 0x189409e8383088e 0x15fc38187051566) (w 0x9c016800f0036 0x24000801f0016 0x6e00680070932 0x201c07281570261)) (q (w 0x2c6a00fc1870e72 0x107c64a825704ee 0xf7c252801f004e 0x1c0c55988ff004e) (w 0x17bc1b287050d86 0x9200fc5850e0e 0x7c3a0882101ca 0x17bc1ef836306ca)))))) (q (q (q (q (q (w 0x7e6b485850e0e 0x7c26380891361 0x35a42c286fd120e 0x2a746598512803f) (w 0x241c06280c30706 0x251c252841f0dfa 0x9c6b485850df6 0x161438385ef16a2)) (q (w 0x1c24c801b0016 0x400683010012 0x50c08f8016804b 0x91413682e905ce) (w 0x20040fb818d0f22 0xd9401287410fe2 0x241c01383df06c6 0x1bec43386fd0cc6))) (q (q (w 0x35a42c287070bde 0x6c005801f0a0a 0xc0418b80070932 0x5e0008009001a) (w 0x200200fcaab004d 0x5c00f87f1064a 0x6c0058d69062e 0x400680070932)) (q (w 0x184320400b8012 0x161437e89070016 0x1c24c801b018a 0x60008009001a) (w 0xe42004c0a91129 0x124270400b8a5e 0x154c0058149001b 0x35ec5f6400b803a)))) (q (q (q (w 0x5ac00440179d0a 0x28345e385490f52 0x6e0b481028013 0x5a00ec4191661) (w 0xc5c614828905ae 0xc8c00d8a52802f 0xfec23a401b8002 0x1cc406c401f8976)) (q (w 0x2abc25480b7004b 0x81c3468549141a 0x1f1a016c9bb0666 0x257419182c702d2) (w 0x15245e3802d155e 0x3294004402d8aaa 0x18846c38d3309f2 0x1b6448388cb0c6e))) (q (q (w 0x1c0c4418ab30dfa 0x376437d88bb155e 0xde45588208013 0x24699835b0add) (w 0x376401b85b70c42 0x22ec3818ab311fe 0x26c2004c0110df6 0x1a3436c8907004a)) (q (w 0x26ec1998555040e 0x9637d88bb0dfa 0x246c012801b1cc5 0x376400486fb1176) (w 0xb4403401b8022 0x376455780090036 0x22ec37e86d90022 0x20a004c57b0df6))))) (q (q (q (q (w 0x27c02180011d76 0x2bb2004c0090022 0x28640968127000e 0x2f5404b80bc800f) (w 0x26ec4fc84a9028e 0x15ec37e867b000e 0x1c1445d86c316fa 0x246a00dc57b0df6)) (q (w 0x4003801b02ca 0x6e00480a50022 0x6c008854f00e9 0x442548006804b) (w 0x1a016c009014a 0x152003c009014a 0x66c00f814106e6 0x10d423a8b61009e))) (q (q (w 0x19ec5598923124e 0x194c34d8a3d0046 0x1c7c39181130142 0x10642da88a30e42) (w 0x1414008802d000e 0x404180a70012 0x1e00d8075004a 0x32ec07581bb0309)) (q (w 0x2402880ce8013 0x15d4616802e8037 0x6341828364803f 0x2c9c4e58e8e8047) (w 0x230407f83370286 0x774308857f0dfa 0x2bbc00b860a804b 0x55200bc0011626)))) (q (q (q (w 0x19a46e1845b07be 0x2c4c39e8007002e 0xf200bc001057a 0x9dc020833500a6) (w 0x6a400b87ff064a 0x1640728029057a 0x1cf440a8b130fde 0x1c0c55986fd120e)) (q (w 0x1c1436186fb10ce 0x9c2bd87070bde 0x34fa00bc001000e 0xc5c6148847015a) (w 0x9c00b80590352 0x8d40f2402d800e 0x39419680298052 0x14844d8802d0fda))) (q (q (w 0x1c0c55989070df6 0x227c20c87050d86 0x15ec37e88c1002e 0x19fa016c007004e) (w 0x11ec1e3868f003e 0x30a41c6810f022e 0xc5c056895f022a 0xb43fb8807028e)) (q (w 0x106438286c30cf6 0x230400b889f003a 0x1c013857b0dfa 0x9fc1398028803b) (w 0xe3408a85211636 0x1fda00fc41912be 0x740f3801f1c0e 0x230400b8419113e))))))) (q (q (q (q (q (q (w 0x1bec3818ab30dfa 0x9c2bd87050d86 0x33bc0134017800e 0x268a00fc007003b) (w 0x1440a88130a8e 0x5c0008007003a 0x1b0c2278026800b 0x6c200bc57b0e0a)) (q (w 0x3200ec135066a 0x774318801d0a5e 0x80426c80530956 0x173419188130146) (w 0x1943198349007e 0x241c15e873d062e 0x1c0c4418ab30dfa 0x1c1c2f786fb10ce))) (q (q (w 0x1c143618027022a 0x400380050af6 0x1c00087ef002e 0x54409400d803e) (w 0x1fbc3ff82bd04ee 0x400f80270e7a 0x1f22006c00d000e 0x169443080c11396)) (q (w 0x1b0c22784d300ba 0x9c000857b0e0a 0x7c0068007000a 0x20c184808a800b) (w 0x1400380270002 0xa240d98066801b 0x5616b83171b5a 0x1c01381591189)))) (q (q (q (w 0x5e00280010106 0x20c00a85f900f1 0x5c00280270002 0x48c0584015800e) (w 0x2bc20c8ad112ea 0x404180a7002a 0x1403a809b004e 0x20c20c8039000e)) (q (w 0x1c0138001000a 0x3c4628026802b 0x40028083002a 0x32ea000c00d000e) (w 0x2592002c05101a6 0x2762003c4bf192e 0x20f46d78b050006 0x79431d81c70d22))) (q (q (w 0xe000883707aa 0x1fa2006c0011015 0x4190400f8002 0x5e0008824802b) (w 0x20da00ec0011089 0x440c401f8002 0xb600087d48053 0x23a015c0010055)) (q (w 0x43fd402f8002 0xe60008754806f 0x378201dc0010ed9 0x40b8403d8002) (w 0x1060008da0807f 0x3622021c0010175 0x41b740458002 0x12600080c8808f))))) (q (q (q (q (w 0x372a025c0010735 0x4363404d8002 0x146000811a809f 0x18f2029c00101a1) (w 0x418a40558002 0x1660008d1080af 0x6202ec0010449 0x401040198002)) (q (w 0x17e00086c08043 0x122000c0010239 0x33541a48355045e 0x7c00380ec8093) (w 0x122003c045002e 0x53400a40498056 0x3dc078814f0156 0xb2c27184e505ca))) (q (q (w 0x236c470805e802b 0x1902030c57d0dfa 0x540014005800a 0x1bf436c829303b6) (w 0x22ec19d87031106 0x74006857d0df6 0x144e5802c8007 0x220c45d8ca30006)) (q (w 0x742be87030df6 0x16a001c061003e 0x18b41a18033040a 0x6fc01a80cd0c9e) (w 0xcec6608b4100de 0x219c46888f918ae 0x1bf437d86631176 0xfc13b81210afa)))) (q (q (q (w 0x7c006801d006e 0x112400180610072 0x8c10080248007 0x96c19d8cb7007a) (w 0x1bec38388bb0bde 0x3400e80290af6 0xe0018061003e 0x1bec45d80450ee1)) (q (w 0x184006801d0afa 0x28e400540038006 0x2acc4b088830d86 0x1bf43818705120e) (w 0xe400180270afa 0x3a001ca7d003e 0x12c4bb4005858a 0xda005c003057a))) (q (q (w 0x2e005800d857a 0x2402340158006 0x220c45d84a31b36 0x1c0c37d896511b6) (w 0x442bd832b0dfa 0x152004c01500be 0x260018009058e 0xec02c8c9d0185)) (q (w 0x4632085410026 0x230446d893500b9 0x4400ac57b0dfa 0xc0058009004e) (w 0xc4c680048013 0xb1c01640098012 0xe4c680090006 0x26003801b003d)))))) (q (q (q (q (w 0x32ec00b8abb123d 0xb343208709033a 0x15f437d88bb003a 0x22002c0c5000a) (w 0x26149801d01fa 0x240278095006d 0x7407e805d1376 0x2601488671176)) (q (w 0xd1c07386330031 0x4c003400b8042 0x263400e829301fa 0x1c2728708800f) (w 0xc16680c50016 0x7c19180508023 0x9c166898d169e 0x640268a008033))) (q (q (w 0x263402080110052 0x6e67780288033 0x440148cef0031 0x268a008c98d0082) (w 0x66013898d00ae 0x164c680070009 0x12003c0110031 0x1c00a80030016)) (q (w 0x23040098008800b 0x1c1c2f787031106 0x15f437e86fb004e 0x1144c68005001a) (w 0xdc013801d129e 0x342be86fb1176 0x6a003c98d000a 0x264c680070026)))) (q (q (q (w 0x140068031006d 0x1c4c68017083e 0x1e4c68009003e 0xb845a88c350621) (w 0x263413780390006 0x7c0298a428007 0x14bc29880030646 0x17bc3818883006e)) (q (w 0x14006857d0e0e 0x278c4c68007001e 0x1c0c5598007001e 0x2634002800d0afa) (w 0xc550802c8007 0x160178003931a 0x454c84d3013d 0x10c29680750056))) (q (q (w 0xa02003c0050006 0x13b410482e7032a 0x3bd43298ab30cc2 0x3a438987150e1a) (w 0x238418383250cce 0x26c03a8099010e 0x10c013852d000e 0x12400180051212)) (q (w 0x2003c0030086 0x1c00280030a5a 0x1454c80748003 0xc000809f0006) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def yy_s2475463 : Store4 := (node (node (node (node (node (lf 548883) (lf 1499191) (lf 1958121) (lf 16912523388)) (node (lf 3422724115) (lf 16980091053) (lf 0x8003e41d00b8) (lf 11275157544)) (node (lf 0x6d827c136093) (lf 0x6d833c19a0cb) (lf 3490073) (lf 0x6d827c136093)) (node (lf 0x7482c41520a5) (lf 0x6c035c18c096) (lf 3457381) (lf 0x7482c41520a5))) (node (node (lf 319495) (lf 0x5f02dc14c096) (lf 0x16a03701b00d602a) (lf 14362402902)) (node (lf 14295474325) (lf 69823216672799) (lf 0xbf01fc0dc03e) (lf 0x7c02e80f003a)) (node (lf 12684861589) (lf 6375989323) (lf 3522871) (lf 12684861589)) (node (lf 4094009381) (lf 0x6f83741b609b) (lf 3391859) (lf 4094009381))) (node (node (lf 1679505) (lf 0x5c82dc152099) (lf 16913375404) (lf 12215001142)) (node (lf 0x6b82dc132097) (lf 0x14001f00f0060020) (lf 3162371) (lf 0x7e03680f805a)) (node (lf 14966841503) (lf 6107619411) (lf 3408201) (lf 14966841503)) (node (lf 4228243499) (lf 6376087639) (lf 3441021) (lf 4228243499))) (node (node (lf 1695879) (lf 0x5f02f01760aa) (lf 24696963120) (lf 17046839422)) (node (lf 0x6c82e4132095) (lf 0x6a033018a084) (lf 3293453) (lf 0x6c82e4132095)) (node (lf 1368103) (lf 0x6e03601aa094) (lf 3424599) (lf 1368103)) (node (lf 401455) (lf 0x7f837c1b60cf) (lf 11275378728) (lf 401455)))) (node (node (node (lf 9798992004) (lf 34638307581975) (lf 15637995687) (lf 1187975)) (node (lf 10403094675) (lf 4228341815) (lf 25502392428) (lf 0x5d02d8074036)) (node (lf 0xda04f0270136092) (lf 5167996997) (lf 3309861) (lf 0xda04f0270136092)) (node (lf 0x1d00b80548298148088) (lf 0x7c83641ae099) (lf 3391851) (lf 0x1d00b80548298148088))) (node (node (lf 1368199) (lf 8120639543) (lf 8389501035) (lf 1106026)) (node (lf 30238650343447) (lf 0x7f82fc1760af) (lf 0x8083fc1de0df) (lf 0x6d03500b4054)) (node (lf 2214846487) (lf 13893198023) (lf 3506491) (lf 2214846487)) (node (lf 11611234469) (lf 0x6f036c19409a) (lf 3375481) (lf 11611234469))) (node (node (lf 0xcc0560270120084) (lf 16711622825) (lf 7449960527) (lf 14228267092)) (node (lf 0x1ac09e04c025c124086) (lf 5033730115) (lf 3227907) (lf 17046683754)) (node (lf 2214830105) (lf 6107586579) (lf 3539273) (lf 2214830105)) (node (lf 7449600047) (lf 6376054863) (lf 3359103) (lf 7449600047))) (node (node (lf 0xce0570278120086) (lf 0x5f02ec15409a) (lf 2039929) (lf 0x6a02600a8018)) (node (lf 0x1b00b8050026412c088) (lf 0x28c056027011c084006) (lf 3260687) (lf 0x1b00b8050026412c088)) (node (lf 11745435815) (lf 52232641470487) (lf 3391835) (lf 11745435815)) (node (lf 97318457409680) (lf 0xdf06d035819c09e) (lf 12483338298) (lf 97318457409680)))) (node (node (node (lf 303109) (lf 0x26c03e01c00dc04c016) (lf 16040648871) (lf 11275395112)) (node (lf 46730922074131) (lf 8523341879) (lf 0x8083f41ba0bd) (lf 12214681654)) (node (lf 4093878293) (lf 13758980293) (lf 3424553) (lf 4093878293)) (node (lf 58827831894059) (lf 0xf806c83581a8098) (lf 3375473) (lf 58827831894059))) (node (node (lf 0x98048022410c084) (lf 3825541145) (lf 7315742797) (lf 16912539772)) (node (lf 47832447049751) (lf 0xbf05d02d815c09e) (lf 0x8003fc1dc0de) (lf 0x7f03500fc054)) (node (lf 10805829787) (lf 16040845519) (lf 3408193) (lf 10805829787)) (node (lf 12685025453) (lf 0x7e83741b60cd) (lf 3473785) (lf 12685025453))) (node (node (lf 385055) (lf 1531963) (lf 17114718415) (lf 14630920282)) (node (lf 0x230038010006402c014) (lf 565315) (lf 3482023) (lf 0x230038010006402c014)) (node (lf 2617548835) (lf 0xaa01540a4014) (lf 3457357) (lf 2617548835)) (node (lf 12819226795) (lf 8523603999) (lf 3473791) (lf 12819226795))) (node (node (lf 401425) (lf 8389107771) (lf 25233924152) (lf 0x7c02600f0018)) (node (lf 50031738724379) (lf 22012280840) (lf 3162391) (lf 50031738724379)) (node (lf 1384489) (lf 0x15602f015c0a4016) (lf 3440993) (lf 1384489)) (node (lf 3959840803) (lf 23623090208) (lf 14362386518) (lf 3959840803)))) (node (node (node (lf 1351813) (lf 0x5f02e016e0a6) (lf 61030211084363) (lf 12483354682)) (node (lf 0x6a826412a093) (lf 34638576148511) (lf 0x7e83b01b80bc) (lf 0x6a02e80a803a)) (node (lf 14832345243) (lf 14832738501) (lf 3359031) (lf 14832345243)) (node (lf 12483657899) (lf 0x15a02f016c0a404a) (lf 3482023) (lf 12483657899))) (node (node (lf 630801) (lf 0x27007801c80d8050018) (lf 893005) (lf 10201735192)) (node (lf 0x5b826412e093) (lf 0xfe05f82d815c09e) (lf 0x8083fc1fa0f9) (lf 0x7e03580f8056)) (node (lf 12819095707) (lf 5839167571) (lf 3522881) (lf 12819095707)) (node (lf 1433647) (lf 0xdd06d035019809c) (lf 3219847) (lf 1433647))) (node (node (lf 1433745) (lf 0x27403e01e00ec06402a) (lf 24696963180) (lf 16644186232)) (node (lf 84122774184073) (lf 696389) (lf 3178765) (lf 84122774184073)) (node (lf 3020234789) (lf 0x6e83641aa095) (lf 3473749) (lf 3020234789)) (node (lf 16040583343) (lf 69825364418639) (lf 1187845) (lf 16040583343))) (node (node (lf 1712273) (lf 12685107357) (lf 0x8083e41d20b9) (lf 0x5d02a0074028)) (node (lf 0x23405a00f0070036012) (lf 58829979639883) (lf 3375385) (lf 0x23405a00f0070036012)) (node (lf 0x25003801800a404c024) (lf 0x6f83641ae097) (lf 3539297) (lf 0x25003801800a404c024)) (node (lf 12617973908) (lf 23891640388) (lf 1089642) (lf 12617973908))))) (node (node (node (node (lf 0x204042011004800c004) (lf 34638441930775) (lf 1908935) (lf 17046741118)) (node (lf 5570207763) (lf 16980091037) (lf 0x8003e41b00b8) (lf 0x7c02a00f0028)) (node (lf 0x6d82ec13e09b) (lf 13826097355) (lf 3522841) (lf 0x6d82ec13e09b)) (node (lf 0x7482e41520a5) (lf 0x6f035c18c096) (lf 3506533) (lf 0x7482e41520a5))) (node (node (lf 581639) (lf 1515577) (lf 0x16a03601ac09402a) (lf 14630469639)) (node (lf 0x1a809c04c0254124084) (lf 0x5f82ec16e0af) (lf 0xbf01fc0bc03e) (lf 0x7e02e80f803a)) (node (lf 14832345237) (lf 7449731143) (lf 3178809) (lf 14832345237)) (node (lf 7315234853) (lf 0x6f03701b60ca) (lf 3424627) (lf 7315234853))) (node (node (lf 1417373) (lf 0x7c82e416e0a9) (lf 15906472108) (lf 12482723857)) (node (lf 0x6b82dc12e093) (lf 0x14001f00e0060020) (lf 3187075) (lf 0x7f03680fc05a)) (node (lf 1318945) (lf 5839151171) (lf 3424585) (lf 1318945)) (node (lf 7449468971) (lf 6376087631) (lf 3473789) (lf 7449468971))) (node (node (lf 1433759) (lf 0x5f02f017609a) (lf 24696946736) (lf 92369177608216)) (node (lf 0x1700a004c8258128088) (lf 1630279) (lf 3162383) (lf 0x1700a004c8258128088)) (node (lf 30239321546787) (lf 0x6c0354188094) (lf 3473751) (lf 30239321546787)) (node (lf 3288703017) (lf 0x7f837c1b609f) (lf 12214255621) (lf 3288703017)))) (node (node (node (lf 1089541) (lf 0x26c03e01c00dc064026) (lf 1958087) (lf 10200743943)) (node (lf 10403111059) (lf 4228341807) (lf 0xbe01f40d803c) (lf 0x6a02d80a8036)) (node (lf 0xda05d027813809b) (lf 7315497029) (lf 3162407) (lf 0xda05d027813809b)) (node (lf 0x1d00b805802a414c088) (lf 0x7c83641aa099) (lf 3441003) (lf 0x1d00b805802a414c088))) (node (node (lf 1630343) (lf 31339772715033) (lf 7315742797) (lf 16643981319)) (node (lf 47830836387863) (lf 0x7f82fc17609f) (lf 0x8083fc1de0bf) (lf 14227947604)) (node (lf 4228128799) (lf 14966972619) (lf 3522875) (lf 4228128799)) (node (lf 12684992683) (lf 0x6e836c1aa0cd) (lf 3408249) (lf 12684992683))) (node (node (lf 253969) (lf 16711622809) (lf 7449960495) (lf 14362001425)) (node (lf 0x1ac0b604f026012e086) (lf 5570601027) (lf 3326211) (lf 0x7e03e00f8078)) (node (lf 270365) (lf 1744981) (lf 3162443) (lf 270365)) (node (lf 12819243183) (lf 8523604055) (lf 3383707) (lf 12819243183))) (node (node (lf 1187857) (lf 1548349) (lf 3080313) (lf 0x6b02600ac018)) (node (lf 0x1b00b80500264128088) (lf 14430101703) (lf 3178773) (lf 0x1b00b80500264128088)) (node (lf 12282306727) (lf 52232641372183) (lf 3318163) (lf 12282306727)) (node (lf 3959873587) (lf 0xfe06f836819c09e) (lf 14227767301) (lf 3959873587)))) (node (node (node (lf 565253) (lf 0x5f82e416e0a7) (lf 0x7703a018c0a6) (lf 12214255623)) (node (lf 46731190542357) (lf 8523341871) (lf 0x8003f41d80dc) (lf 0x7c02d80f0036)) (node (lf 10805813403) (lf 14832738507) (lf 3457321) (lf 10805813403)) (node (lf 58827831861283) (lf 0x7c03641ac098) (lf 3408241) (lf 58827831861283))) (node (node (lf 0xa8048022410c084) (lf 8120639529) (lf 7315742765) (lf 17046683655)) (node (lf 0x45806c01e00c005c024006) (lf 0xfe05f82e816c0ae) (lf 0x8003fc1dc0be) (lf 0x6d03580b4056)) (node (lf 10805829783) (lf 0x1dc0de068033c1940c6) (lf 3440961) (lf 10805829783)) (node (lf 12684992677) (lf 0x7e83741b609d) (lf 3506553) (lf 12684992677))) (node (node (lf 647199) (lf 34638710399019) (lf 17114718383) (lf 868369)) (node (lf 0x23003800c8058028008) (lf 5704818755) (lf 3514795) (lf 0x23003800c8058028008)) (node (lf 3422855203) (lf 0x15402a8148088014) (lf 3375445) (lf 3422855203)) (node (lf 16040452267) (lf 52232909938767) (lf 3506559) (lf 16040452267))) (node (node (lf 1187977) (lf 8389107757) (lf 25233924152) (lf 0x7e02600f8018)) (node (lf 50031738740763) (lf 22012264456) (lf 3211543) (lf 50031738740763)) (node (lf 26940786663461) (lf 0x15602b814808c016) (lf 3473761) (lf 26940786663461)) (node (lf 3959840787) (lf 23623090208) (lf 14630469637) (lf 3959840787)))) (node (node (node (lf 1613957) (lf 0x5f02e016e096) (lf 61030211084331) (lf 14227767303)) (node (lf 10537312403) (lf 69823216705591) (lf 2089087) (lf 0x6b02e80ac03a)) (node (lf 10805813397) (lf 15906480325) (lf 3408183) (lf 10805813397)) (node (lf 1417261) (lf 0x15a02f016c0a401a) (lf 3506545) (lf 1417261))) (node (node (lf 0x21804c0160070020004) (lf 12416639145) (lf 892973) (lf 11274616849)) (node (lf 0x6b826412e093) (lf 0x28003e01e00e0060020) (lf 17249059068) (lf 0x7f03580fc056)) (node (lf 14966579355) (lf 6107603027) (lf 3547567) (lf 14966579355)) (node (lf 3288719399) (lf 0xfc06e836819809c) (lf 3375485) (lf 3288719399))) (node (node (lf 1695889) (lf 0x27403e01e00ec06401a) (lf 0xb801b80d8030) (lf 16912449553)) (node (lf 0x5c826412e095) (lf 5704884293) (lf 3195149) (lf 0x5c826412e095)) (node (lf 0x24802c0140094044004) (lf 0x6c835418a095) (lf 3490133) (lf 0x24802c0140094044004)) (node (lf 0x1dc0be05802bc1540a6) (lf 0x6f836c1ae0cf) (lf 1089553) (lf 0x1dc0be05802bc1540a6))) (node (node (lf 1204243) (lf 16980091067) (lf 0x8083e41b20b9) (lf 0x6a02a00a8028)) (node (lf 0x6d8274136093) (lf 58829979607107) (lf 3408153) (lf 0x6d8274136093)) (node (lf 0x25003801800a404c008) (lf 0x6f835c18e097) (lf 3375461) (lf 0x25003801800a404c008)) (node (lf 12349374612) (lf 23891640356) (lf 16643981317) (lf 12349374612))))) (node (node (node (node (lf 1204357) (lf 34638307680295) (lf 1908903) (lf 1187847)) (node (lf 5570224147) (lf 0xfc05e82e815809c) (lf 0x7c83a01b00b8) (lf 0x7e02a00f8028)) (node (lf 0x6d82ec136093) (lf 14631403723) (lf 3162395) (lf 0x6d82ec136093)) (node (lf 0x7482a414a089) (lf 0x7c83641ae0d5) (lf 3539301) (lf 0x7482a414a089))) (node (node (lf 1122439) (lf 3825655849) (lf 1941613) (lf 14630838362)) (node (lf 1237015) (lf 0x5f82ec16e09f) (lf 0x17e03f81b80bc03e) (lf 0x7f02e80fc03a)) (node (lf 14832607389) (lf 7449862223) (lf 3391803) (lf 14832607389)) (node (lf 7315365933) (lf 0x6f03701b609a) (lf 3473779) (lf 7315365933))) (node (node (lf 1679517) (lf 0x7c82e416e099) (lf 1957999) (lf 12483436602)) (node (lf 0x6b82dc13e097) (lf 0x14001e00e0060020) (lf 3195139) (lf 16643981418)) (node (lf 2214846489) (lf 5839151123) (lf 3457353) (lf 2214846489)) (node (lf 4228243495) (lf 8523604059) (lf 3506557) (lf 4228243495))) (node (node (lf 1695903) (lf 0xbe05e02ec15409a) (lf 679987) (lf 0x5b026006c018)) (node (lf 0x1b00a004c8258128088) (lf 5839052867) (lf 3211535) (lf 0x1b00a004c8258128088)) (node (lf 0x24c02e014009c044006) (lf 0x6e0354188094) (lf 3490135) (lf 0x24c02e014009c044006)) (node (lf 401453) (lf 0x7f837c1ae0cf) (lf 12214902838) (lf 401453)))) (node (node (node (lf 73733) (lf 0x26c03e01c00dc064016) (lf 1958055) (lf 10201653272)) (node (lf 84672462880915) (lf 8523341883) (lf 25502392380) (lf 0x6b02d80ac036)) (node (lf 2214830101) (lf 0x14c0360134094044) (lf 3211559) (lf 2214830101)) (node (lf 0x1d00b805802a4148088) (lf 0x7c03641ac0d4) (lf 3457387) (lf 0x1d00b805802a4148088))) (node (node (lf 1122313) (lf 66524279136297) (lf 7315742765) (lf 16644104312)) (node (lf 47832447000599) (lf 0x7f82fc16e0af) (lf 0x8083fc1be0bf) (lf 0x7c03500f0054)) (node (lf 6375596055) (lf 16040714443) (lf 3350935) (lf 6375596055)) (node (lf 15906218155) (lf 0x7e83741b60d5) (lf 3424633) (lf 15906218155))) (node (node (lf 385041) (lf 0x7c82e4152099) (lf 8523735119) (lf 14362484822)) (node (lf 0x1ac0b604f025c124086) (lf 1613893) (lf 3416479) (lf 0x7f03e00fc078)) (node (lf 270361) (lf 46734814781461) (lf 3195211) (lf 270361)) (node (lf 16040468655) (lf 6376054815) (lf 3408255) (lf 16040468655))) (node (node (lf 139273) (lf 4094124077) (lf 25233924152) (lf 0x6d02600b4018)) (node (lf 1269787) (lf 0x6b033818e086) (lf 3227925) (lf 1269787)) (node (lf 12282355879) (lf 0x15602f015c0a4046) (lf 3375457) (lf 12282355879)) (node (lf 3691405347) (lf 0xfe06f835819c09e) (lf 14228168788) (lf 3691405347)))) (node (node (node (lf 1122437) (lf 0x5f82e416e097) (lf 16712016041) (lf 12214919222)) (node (lf 0x22801c00c0054024004) (lf 8523341855) (lf 0x8003f41d80bc) (lf 0x7e02d80f8036)) (node (lf 10537361557) (lf 15906480331) (lf 3162411) (lf 10537361557)) (node (lf 0x25403a01700b0056022) (lf 0x7c03641a8098) (lf 3441009) (lf 0x25403a01700b0056022))) (node (node (lf 237585) (lf 8120639513) (lf 68726792478797) (lf 17046757502)) (node (lf 0x4580ac01e00c005c024006) (lf 0xfe05f82e816c09e) (lf 0x8003fc1bc0be) (lf 14362165334)) (node (lf 14966595743) (lf 0x688338198090) (lf 3473729) (lf 14966595743)) (node (lf 15906218149) (lf 0x7e83741aa0cd) (lf 3539321) (lf 15906218149))) (node (node (lf 0x21c04e0170078020006) (lf 34638576115755) (lf 0x7f03bc19c0ae) (lf 1187946)) (node (lf 0x230038010006402c008) (lf 5704884293) (lf 3547567) (lf 0x230038010006402c008)) (node (lf 1351717) (lf 0xaa0154088014) (lf 3391829) (lf 1351717)) (node (lf 12819226791) (lf 69825364451415) (lf 3539327) (lf 12819226791))) (node (node (lf 1319057) (lf 8389107741) (lf 25233924152) (lf 0x7f02600fc018)) (node (lf 50031738707987) (lf 1663051) (lf 3227927) (lf 50031738707987)) (node (lf 31339370061861) (lf 0x15602f015c08c016) (lf 3490145) (lf 31339370061861)) (node (lf 12685090965) (lf 2883616) (lf 14630821978) (lf 12685090965)))) (node (node (node (lf 73735) (lf 0x5c02dc14c096) (lf 61030076604459) (lf 14228185172)) (node (lf 14295408787) (lf 69823216705583) (lf 69826438225983) (lf 0x6d02e80b403a)) (node (lf 12684894365) (lf 15906611405) (lf 3424567) (lf 12684894365)) (node (lf 3288703013) (lf 0x15a02f016c09401a) (lf 3539313) (lf 3288703013))) (node (node (lf 1286289) (lf 12416639129) (lf 8389501005) (lf 11275477032)) (node (lf 0x5b827c132097) (lf 0x14001f00f0070030) (lf 17249059064) (lf 14630600794)) (node (lf 12819095703) (lf 5704933443) (lf 3227975) (lf 12819095703)) (node (lf 4228259887) (lf 0xfc06e835019809c) (lf 3391869) (lf 4228259887))) (node (node (lf 1302663) (lf 0x27403e01d80c805401a) (lf 0xb801b80d8030) (lf 16912621692)) (node (lf 0x6c826412e089) (lf 13691822212) (lf 3244301) (lf 0x6c826412e089)) (node (lf 11611218085) (lf 0x6e835418a095) (lf 3359063) (lf 11611218085)) (node (lf 1450033) (lf 0x7f837c1b60d7) (lf 1187973) (lf 1450033))) (node (node (lf 1543675923) (lf 0x7e82f41760ad) (lf 0x7c83a41b20b9) (lf 0x6b02a00ac028)) (node (lf 0x6d82ec13a09b) (lf 0x29405a0270130096042) (lf 3424537) (lf 0x6d82ec13a09b)) (node (lf 0x25003801800a4048008) (lf 0x6f03601ae0c6) (lf 3391845) (lf 0x25003801800a4048008)) (node (lf 12617810068) (lf 23891312676) (lf 16644087928) (lf 12617810068))))) (node (node (node (node (lf 1204359) (lf 34638307680279) (lf 16040927431) (lf 1105937)) (node (lf 10134659219) (lf 1564735) (lf 2072701) (lf 0x7f02a00fc028)) (node (lf 0xba04f0270136092) (lf 1679437) (lf 3178789) (lf 0xba04f0270136092)) (node (lf 0x1700b00548298148088) (lf 0x6c835c1aa099) (lf 3359083) (lf 0x1700b00548298148088))) (node (node (lf 1237127) (lf 3825655833) (lf 893035) (lf 868359)) (node (lf 30238247673875) (lf 0x7f82fc1760b7) (lf 0x17e03f81b80bc03e) (lf 0x6b03500ac054)) (node (lf 1302559) (lf 14027448523) (lf 3440955) (lf 1302559)) (node (lf 0x4b00d803c01800b4054024) (lf 0x6e036c19409a) (lf 3252619) (lf 0x4b00d803c01800b4054024))) (node (node (lf 1679533) (lf 12416524441) (lf 8523735147) (lf 14227767313)) (node (lf 0x16c09e04c025c124086) (lf 4765294659) (lf 3219847) (lf 16912449642)) (node (lf 270367) (lf 6107586627) (lf 3490121) (lf 270367)) (node (lf 7449468967) (lf 6376087583) (lf 3539325) (lf 7449468967))) (node (node (lf 1695919) (lf 0x5e02ec15409a) (lf 24830951474) (lf 0x5d0260074018)) (node (lf 0x1b00b804c8258128088) (lf 5839118407) (lf 3244303) (lf 0x1b00b804c8258128088)) (node (lf 0x5b82bc1520a7) (lf 1761367) (lf 3539287) (lf 0x5b82bc1520a7)) (node (lf 401449) (lf 0x7f837c1ae09f) (lf 12482723845) (lf 401449)))) (node (node (node (lf 172037) (lf 0x26c03801b80c804c016) (lf 1630375) (lf 11274616839)) (node (lf 1220629) (lf 4228309023) (lf 0xbe01f40d803c) (lf 0x6d02d80b4036)) (node (lf 4093911069) (lf 14027432139) (lf 3375401) (lf 4093911069)) (node (lf 58827831877675) (lf 0x6c83581a8098) (lf 3285391) (lf 58827831877675))) (node (node (lf 2751668233) (lf 66524279136281) (lf 8389501035) (lf 16912449543)) (node (lf 47832446984211) (lf 0x7f82fc16e09f) (lf 0x7f83bc1be0bf) (lf 0x7e03500f8054)) (node (lf 6375858207) (lf 14966972615) (lf 3375425) (lf 6375858207)) (node (lf 11879686309) (lf 0x6e836c1aa09d) (lf 3449251) (lf 11879686309))) (node (node (lf 647185) (lf 0xf805c82d8150098) (lf 8523735087) (lf 14630469649)) (node (lf 1253401) (lf 5704818755) (lf 3449251) (lf 0x7f03f00fc07c)) (node (lf 88521290514576) (lf 0xaa01540a4044) (lf 3244363) (lf 88521290514576)) (node (lf 11745452199) (lf 8523604047) (lf 3441023) (lf 11745452199))) (node (node (lf 270353) (lf 4094124061) (lf 25233924152) (lf 10201415704)) (node (lf 32437673631771) (lf 22012280900) (lf 3277077) (lf 32437673631771)) (node (lf 0xb605702a014e086) (lf 0x2ac05e02b814808c016) (lf 3408225) (lf 0xb605702a014e086)) (node (lf 3691405331) (lf 2883678) (lf 14362001413) (lf 3691405331)))) (node (node (node (lf 1220741) (lf 0x5f82dc14e097) (lf 16644907176) (lf 12482723847)) (node (lf 10268876947) (lf 34638576148527) (lf 0x8003f41b80bc) (lf 0x7f02d80fc036)) (node (lf 12684861595) (lf 14832771277) (lf 3457325) (lf 12684861595)) (node (lf 11678351531) (lf 1794139) (lf 3457393) (lf 11678351531))) (node (node (lf 368657) (lf 66524279021593) (lf 1024109) (lf 10200743953)) (node (lf 0x4580ac03600f005c024006) (lf 0xfe05f82e815c09e) (lf 0x7f83b81bc0be) (lf 0x7c03580f0056)) (node (lf 10671579287) (lf 14027423888) (lf 3506497) (lf 10671579287)) (node (lf 15906349229) (lf 0x7e83741aa09d) (lf 3187075) (lf 15906349229))) (node (node (lf 1302673) (lf 32439015923739) (lf 7449976881) (lf 16643981329)) (node (lf 0x2300380100064028008) (lf 630853) (lf 3383707) (lf 0x2300380100064028008)) (node (lf 2751766563) (lf 0x6e83641aa0c5) (lf 3424597) (lf 2751766563)) (node (lf 16040452263) (lf 52232909938719) (lf 1105925) (lf 16040452263))) (node (node (lf 1450129) (lf 12685107373) (lf 0x8083e41d20d9) (lf 0x5b02a006c028)) (node (lf 0x23403a00f0070036012) (lf 58829979623499) (lf 3277079) (lf 0x23403a00f0070036012)) (node (lf 26940786647049) (lf 0x6f83641ae0c7) (lf 3514795) (lf 26940786647049)) (node (lf 12617973924) (lf 7315431461) (lf 868357) (lf 12617973924)))) (node (node (node (lf 188423) (lf 0xbe05c02dc14c096) (lf 0x16a03701b00d604a) (lf 14362001415)) (node (lf 14295441557) (lf 69823216705567) (lf 0xbf01fc0dc05e) (lf 12483117114)) (node (lf 14832378013) (lf 1695823) (lf 3473719) (lf 14832378013)) (node (lf 7315267629) (lf 0x15a02d814809401a) (lf 3359091) (lf 7315267629))) (node (node (lf 1417361) (lf 16711622839) (lf 16913375436) (lf 12214255633)) (node (lf 0x6b827c132097) (lf 0x14001f00f0070020) (lf 17249042680) (lf 0x7c03680f005a)) (node (lf 14966579351) (lf 5704933395) (lf 3342663) (lf 14966579351)) (node (lf 7449485359) (lf 1826911) (lf 3416479) (lf 7449485359))) (node (node (lf 1433735) (lf 0x5f82f417609b) (lf 0xb801b80d8030) (lf 17046683665)) (node (lf 0x6c82e4132097) (lf 14228693124) (lf 3260685) (lf 0x6c82e4132097)) (node (lf 94569275629700) (lf 0x6e03601aa0c4) (lf 3408215) (lf 94569275629700)) (node (lf 3288719401) (lf 0x6f836c1ae09f) (lf 10201636888) (lf 3288719401))) (node (node (lf 1812111379) (lf 0x7e82f417609d) (lf 0x8003e41d00d8) (lf 0x6d02a00b4028)) (node (lf 0x5d827c136093) (lf 0x29406a0270130096042) (lf 3473689) (lf 0x5d827c136093)) (node (lf 92919941079177) (lf 0x6f03601ae096) (lf 3424613) (lf 92919941079177)) (node (lf 0x5e02e0148094) (lf 0xb201b0088024) (lf 16912449541) (lf 0x5e02e0148094))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19da368c22303ed 0x8a423946d38466 0x1b5604f836288e7 0x16a236bc0c10701) (w 0x119c236859f0b96 0x122426785c08db3 0x1b7627280548db7 0x15426285b909c9)) (q (w 0xa6c25046df8006 0x1b8e1f083a28dc3 0x1b9626b85a908d5 0x172c28c46e78aba) (w 0x13042db84d88dd3 0xa375c0030076 0x131c26d46ed8982 0x136e27284c78076))) (q (q (w 0x1602272c3b10091 0x4141d246ef89a2 0xaac1f384b68de3 0x1bd604783508de7) (w 0x1bde2be85bf0b55 0x143a37cc3150925 0x172c2c3450f8b96 0x1bee217841e8b0f)) (q (w 0xdfa37ec4270841 0xc4c37c46ff870a 0x1c0616c83fc8df3 0xd4a381c23f0439) (w 0x169c29e47058676 0x15842d785ce8a7b 0x151e26985468e0f 0x1514384c5990b61)))) (q (q (q (w 0x1c361ee83828e17 0x16b4387c5af0b29 0x1c4e2e585c88e23 0x92424247158b52) (w 0x1c662df85548e2f 0x1c6e2c085990ab1 0x134c2ad471d86a6 0x1c7e11d821c8ab7)) (q (w 0x155426685ab08dd 0x1c2638485128e43 0x128a391c3bf06fd 0xefc2514725878a) (w 0x4c00787048e4f 0x1ca60b5821c8e0b 0x1212287c50f0b91 0x16f4246472b870a))) (q (q (w 0x16fc2de472d899a 0x1234398c5ab0e5f 0x1344289473388ea 0x1cd6138848c8a27) (w 0xd4a39bc23f0435 0x1ce6009800f0672 0x128a39dc27b04c5 0x127a39ec4d70b92)) (q (w 0xc8c24f473f889a 0x1c54251474186da 0x1d161e5874388de 0x12823a3c3bf07e1) (w 0x11b23a4c4a3064a 0x1d2e29984cf0b5a 0x1d362d685af0a65 0x16b2282c5b70a09))))) (q (q (q (q (w 0x15dc280474f899e 0x1d4e2df857c8ea3 0x3417947558a82 0x16cc23747578026) (w 0x8fc241475989a6 0x1d7626785708eb7 0x1a23afc55707ea 0x1c4c2b6476183aa)) (q (w 0x1d960b5871e8ec7 0x12c2372c6e50b91 0x1da61f2876788a2 0x98a3b5c3cb0945) (w 0xf041f8476d854e 0x4c00883fc8edf 0x1dce38e87008ee3 0x14423bac1d5056d))) (q (q (w 0x41413445118b5e 0x1de611f84848eef 0x15ba3bdc4370911 0xd523bec5550b7e) (w 0x1d54179475f8ebe 0x4c00687710eab 0xd041e0839a801b 0x82610482c28027)) (q (w 0x155c3b8c75d07dd 0x1e062e5855c8eff 0x128a2b0c5af0ac1 0x1e161e587838522) (w 0x16ea3c3c3890909 0x12023c4c4890e26 0x92c241478b8496 0x1e3e14884a08f1b)))) (q (q (q (w 0x15123c8c7190b55 0x1d3c23547938b32 0x1e5e37284a28f2b 0x13343ccc5ab08d5) (w 0x1e761a985550f37 0x13923cfc6f708d5 0xecc08344e58766 0xea41d183830116)) (q (w 0x1aec1c286b08767 0xb8618c82e08f43 0x152a3d1c16b0315 0xa34252454b8b6e) (w 0xfe438d834e894b 0x16f23d3c2d90f4b 0x10a424487a98f36 0x1eb636d857e8f57))) (q (q (w 0x1ec616c87af87f2 0x156e2d9855b06a1 0x16f43d9c42f0911 0x1ede2d587b5899a) (w 0x652376c4c30dd9 0x1e7c1fc41958386 0xfe23dcc2d90387 0x1b6c2d647bb85b2)) (q (w 0x1efe23586588f7b 0xd3a3e0c4d90075 0x109c3dd47c38676 0x1f1e0a680d08f8b) (w 0x1b7a3e4c2490319 0x8440a981ef0152 0x18142ec806b0416 0x1f360a683f28f97)))))) (q (q (q (q (q (w 0x1f3e261850702b5 0xb0a3e8c7b30cb9 0x11623e9c147051e 0x11ac2d684cf0b2a) (w 0x1f5e1d683e88fab 0x108a3ecc4b10926 0xc164841f032a 0x141c26184c10a2a)) (q (w 0x54c0f581ef02b6 0x14561718372832b 0x1f6e23480cf0725 0x6323eec48b0cb9) (w 0x1dc0398187080a 0x1f6e3ed8639048e 0x1f7e0d0819d0579 0x12da26dc4db00a9))) (q (q (w 0x1f8e22287e18e8e 0x142a3edc1550fb5 0x6740df81650f9e 0x17640a8846308b2) (w 0x142e1fb81710c0a 0x18e41178195041d 0x19242318387033a 0x18142ec850b0f76)) (q (w 0xfdc0b885890afa 0x16542d484d70a32 0x65623585ad099e 0x10241c183bf07dd) (w 0x1dc0398187031a 0x1f8a117c0a502aa 0x130c26c803b0292 0x2a4143805509c6)))) (q (q (q (w 0x112c31c86610f96 0x11641c38449088e 0x1eec16b82d10c92 0xfdc30285d900d6) (w 0x15c42d484d70a32 0x11ac2d684cf0b2a 0x16e426240a9833a 0x29c001850d0813)) (q (w 0x112c31c815102ca 0x118c22c83870152 0x88c3dd82d10c92 0x16543ed8195045e) (w 0x11ac2d684cf0ae2 0x5c42be86050bb2 0xa1c11040a987ee 0x5ac11d8186832b))) (q (q (w 0x1dc03980a90c82 0xfe2054c1550caa 0x19542be822f884e 0xb6432440a98152) (w 0x10543e444c5870a 0x1dc03980a90cb2 0x1c3c27e40a982aa 0x79c06a84630a17)) (q (w 0x88c11f8641015a 0x83c0b984628e1f 0x135c26785190b2a 0x2b406a84f909fa) (w 0x9ec15b47c98456 0x122c39b865d0972 0x7dc04e826b0192 0x18243e4864103f6))))) (q (q (q (q (w 0x19340aa805900ae 0x124c32e47c98c72 0x7dc1ac826b0916 0x52438787c903f6) (w 0x130426184d90076 0x1ac23283450006 0x19340aa86050bb2 0x124a0a4c38b0c72)) (q (w 0x9ec15b83458972 0x1cdc3ee805900ae 0xd6404e826b0192 0x182411f81fb03ee) (w 0x7da3e4c38b00ae 0x1f3e24587cb84d6 0x119a387c14d0e1d 0x9ec32287db83d6))) (q (q (w 0x1f3c0fb865d0fc7 0x5243e486410e1e 0x554020803f0886 0x55c0ac85bd0b42) (w 0xb5c262864d07ee 0xe2c31c802f05a2 0x2a431e82d90c92 0x1c3e217848a8293)) (q (w 0x8bc32a47c98cba 0x14642e584f88f9f 0x15f40a487ce89f3 0xb140bb80d68293) (w 0x133c26985330a02 0x53423a85ad0b66 0xb6c1fc4237846e 0x23c0fd45018862)))) (q (q (q (w 0x7dc11bc26b046e 0x110c24c47cf82aa 0x5243e786588fcb 0xd523e7c0a90c7a) (w 0x192416c81fb011e 0x5543e78639070e 0x1eec32447cf8aaa 0x88c23a47e7870e)) (q (w 0x1fae0a683f48fd3 0x1faa3f6c2cd06c9 0x16b43f7c4cf0ae2 0x18e432c87e90fe3) (w 0x1fce0a4864d0f9e 0xec3fac14b07e9 0xc26084c309b2 0xd541a78083067a))) (q (q (w 0x15c430285d900d6 0xfdc3f485ad099e 0xe1c3f386490862 0x195432687cf0fe6) (w 0x55c0ac857d0aaa 0x2a431e81490cb2 0x7f43f1864080d7 0x1f72041c0e1047a)) (q (w 0x7ec0fe808304d6 0xd3c1a883f7011e 0xce41b381550722 0x16f42d085550c92) (w 0x7ea035c14900d6 0x8dc32c4391813e 0x1ac1c886390292 0x8de0aa80a90c7a))))))) (q (q (q (q (q (q (w 0xe4605682890419 0x8de0aa823703ed 0x1f44020803f0fc9 0x195403583590b7a) (w 0x10c616b83f880d7 0x1ae0aa806b03f9 0xa2410581730579 0x20c13d84650c8a)) (q (w 0x1904135822302aa 0x135c28c87c9047a 0x16b426785330b52 0x20e135822308e2) (w 0x5340b9c1e70589 0x16b426785330983 0x18e4135822308e2 0x196411b806b0106))) (q (q (w 0x16f4054863d0292 0x1e6c035c6550b42 0x1cc20a818c8107 0x7ac10640a980ee) (w 0x109c22384588293 0x8de0f38462831b 0x92431e84270b26 0x196432a806b099a)) (q (w 0x5540fd44c38106 0x146611880d689b3 0xe2431c814d005e 0x35c0bb82ba8bb3) (w 0x86c143814d0462 0x2b40fb864104d6 0x55411887c7014a 0x136404785d90c9a)))) (q (q (q (w 0x160411741778c7a 0xb641a9855909a2 0x1924302c3390577 0x19340bb86390716) (w 0x18f426c808f0bb2 0x196426181550152 0x133427d85310106 0x127a035c65500d6)) (q (w 0x15fc1fd40a98796 0x10bc38785c1099e 0x5de03586550cba 0x1984054c4470151) (w 0x63433044c38972 0x133e2218492831b 0x10401f838f06b2 0x1766135817706ce))) (q (q (w 0x172426b857b07f5 0x19542ec84c30f37 0x9ac0bb80cf00d6 0x135626a853882ef) (w 0x5de32a842702ed 0xd522ecc4270ca9 0xffc2c084d10ab2 0xe1426286490bb2)) (q (w 0x23c03581770c9a 0x1eec16c871c82ef 0x16ac11a84708e3b 0x1f261fd857d099a) (w 0x5de0bb865900d6 0xa343e7c14d057d 0x195421381768fbb 0x1f8e146872482ef))))) (q (q (q (q (w 0x12923f2c3030751 0x19141df83f10ec6 0x65c18182670752 0x5341ac80a30112) (w 0x177422184470932 0x164020803f007a 0x19840bb80cf00b6 0x15f41fd47e78caa)) (q (w 0x1fa623785ab099a 0xee23e4c7c90cb1 0x110c24c87f386b2 0x10401f803d0fce) (w 0x1e6c24f47e782ee 0x110c24a479b888e 0x10401e87f28fef 0xfc25c87f68fe7))) (q (q (w 0xce436c47f98082 0x1f9c3fc87c88ff7 0x5de2ec817700d6 0xfea3e4c79f07f5) (w 0x1ac32e87ad8f5a 0x1fe619c83508fcf 0x1f9a3fec2490901 0x1c020bbc5d902ee)) (q (w 0x27c324879f8f3e 0x196403581770c72 0xce416c87728fff 0x1ffc1c4864d0ee7) (w 0x5dc31c809f0c92 0x8720bbc06b011e 0x11143ec47ff8486 0x15c3f384590986)))) (q (q (q (w 0x1954213836700b6 0x13342e48593031a 0xfec2bd857d09ae 0x10401f8443084e) (w 0x195403587730c92 0x130e213879a831b 0x130a3b9c3ad0745 0x111c24f44c38796)) (q (w 0x1cc12187a28f37 0x10bc3f347d980ee 0xb641a747e78cba 0x13442ac83391003) (w 0xf041f745818b02 0x19241d686511007 0x15f4266856f0b02 0xfc02084430926))) (q (q (w 0xce41a7480588ee 0x202621383fa900f 0x20160358655100a 0x20143f3c7e70ca9) (w 0x195403584c2900b 0x79c22d44c38cc2 0xdc43ac85649017 0x1d6605683708acb)) (q (w 0x1eea406c23f0c81 0x11bc21385b10dde 0x204604781f8901f 0x16a2390c7210ff1) (w 0x154c40048138f02 0xce41b8855d09ae 0x19241df80a50c9a 0x20562b683f08aa7)))))) (q (q (q (q (q (w 0x5341b8855d09ae 0x206631c8817815a 0x12e43ad824b0c82 0x10401e83ed077a) (w 0xce41df805b00ae 0x5ea40dc6490c9a 0x9ac246481d83ce 0x206e40d8482903f)) (q (w 0x206c1f684b90779 0x16c02b8041007a 0x1d763ae85ac9037 0x534237882187e2) (w 0x23c3904823846a 0x18e407480e50446 0xefc03a80731046 0x193440d86590aa6))) (q (q (w 0x177400445538c92 0x20c38047218c12 0x11ac2d584cd0afa 0x8fc06547018c92) (w 0x234402848101be 0x196425c872102ee 0x193402b86090e02 0x157c2df85a08e03)) (q (w 0x135c2cf84669037 0xe8438085528b3f 0x154e02b805b07d2 0x134e23184d30b35) (w 0x10401e85530779 0x154e02d805707da 0x1c06020803d0779 0x177406080c30145)))) (q (q (q (w 0x156c2384825807a 0x14762d7851c904f 0x1f3431c48298b9e 0x135c2b683ee9057) (w 0x20be24f882d8b92 0xfbc418c75d08d5 0x13342aa88009067 0x17243cd86548aab)) (q (w 0x20d61f7856d09ae 0x191241bc661077e 0xe243c6483984c6 0x20dc1ee83b89077) (w 0x154e020803d0aa6 0x3aa41bc09f049d 0xe1c074483d813e 0x8d432086390182))) (q (q (w 0x1d403982230452 0x210604e81fc907f 0x118a269c4d30ae9 0x15cc1f748438bb2) (w 0x210c268c59709a2 0x18f2421c3bf03ce 0xe1424188430492 0x20cc32c48438972)) (q (w 0xeec2a983bf1086 0x210e01e804107ba 0x16c02b83ad07d5 0x16f43bd48458aa6) (w 0x1cbc2b74847899a 0x8fc25d84829093 0x210c4228553070a 0x213641f846c9097))))) (q (q (q (q (w 0x1dec2de84cd0b56 0x197442586590aa6 0x20e2425c843108a 0x16ec246826b04e2) (w 0xae43c185c909ae 0x1904330805900ae 0x172c2c844d78cba 0x214622c884f8b92)) (q (w 0x15c1f583a109ad 0x210c42283bf00b6 0x21c06344d79096 0x210e02b860901b6) (w 0x11b43dec4370f79 0x16c02b87d6908b 0x122226bc4d70aa6 0x15b22a9c4cd0b7a))) (q (q (w 0x207c0fc47d78f02 0xf41dd484b813e 0xe2c40c48538082 0x21562b783ee9033) (w 0xefc42bc5bd099a 0x135e26b865d0ef6 0x1cc125838b1079 0x4143f2485980ea)) (q (w 0xf41dd872110b7 0x217626b805b0082 0x98242fc43707f1 0x1edc2374861832e) (w 0x164c22c48638452 0x1224266c5bd099a 0x219e1e0883290cb 0x21a6166815507f9)))) (q (q (q (w 0xfd4435c5770ae9 0x1efa437c5b310db 0x15b441585a90716 0x2941b8855d0b96) (w 0x19341a083c10c9a 0x1d763ae84748abb 0x196441f87f108e9 0x15741c383850c72)) (q (w 0x1d8e3b183f08abb 0x1fc4234884d0725 0x206440647bf8c72 0x12023f8c3850c9a) (w 0x19343f884b9100a 0xf0441a47f1870a 0xd041e087f10cc2 0x1efc32c83850c9a))) (q (q (w 0x1d763ae83ee8f7f 0x1d722d6c7710b59 0x88c32686590782 0x1efc07183870716) (w 0xee41dd87f30aba 0x1d4039803d0082 0x1ef423543bb8ca2 0x139e27380548abb)) (q (w 0x1954213808307f5 0x11ac2aa85aa8107 0x1dc614684a08aab 0x1e462358791069d) (w 0x1e6a3dec5990b2d 0x20e23dfc44710a2 0x19723f8c287051a 0x100c24247f38aba)))))))) (q (q (q (q (q (q (q (w 0x1fc240cc37d101b 0x174c1cd876b01da 0x15d42df85770ad2 0x12441a083ef0ade) (w 0x194425c8661078a 0x8fc421457590a6 0x1bfc40c82dd06c6 0x177402085750c9a)) (q (w 0x11622bac3bb09ae 0x1fda2bbc5990b2e 0xfc23f8c03f0082 0x14e629c853b0af2) (w 0x18f40a681e7058a 0x88c12282430c72 0x93431e47f78906 0xaf40a681e70c72))) (q (q (w 0x120c40cc223057e 0x1e0c2e485cb0a5e 0x9ac3fb86410522 0xeec32883c50fe2) (w 0x14d22e4c8530aea 0x206422c85cb8f7a 0x110c213849504d6 0xa1c01f80410caa)) (q (w 0x15cc1fa47f1888a 0x1fde2cb814d0b32 0x12c425a87f10905 0x135c2ba85c90cc2) (w 0x1c822bac8530776 0xdfc16e8363010e 0x135c1dd85dd0082 0xeec433864c8777)))) (q (q (q (w 0xee432885750cb2 0x98a1ddc03d0082 0x15c30480c70116 0x172616c82ee8aeb) (w 0x15141be87f185c6 0x192423585b10b32 0x20ae26b83bb075a 0x1fca41ac2d906a9)) (q (w 0x15142e447f39056 0x111c32a45458b32 0x16fc2be80829057 0x20e3f9846b0b56) (w 0x1f922bec43708b1 0x20c32647f38116 0x148629d85208107 0x65a41cc09d03f1))) (q (q (w 0x150a41fc059007e 0x30c39048438b5e 0xf402083bd0dfe 0x1934041865909ae) (w 0x21643f980c68e43 0x15c304805b0082 0x135c326837f0e42 0xeec38080830cb2)) (q (w 0x1041c283bc8e03 0x20c32c864d007a 0x100c23f47018e02 0x1934041865906fa) (w 0x151428f472189ae 0x191412585748a8b 0x19222bac64103d6 0x15d410682e30a8a))))) (q (q (q (q (w 0x203432080a50446 0xae414887210922 0xeb402c80570c82 0x1964380837d06fe) (w 0x135c1dd864d0106 0x98408345458cc2 0x16c020883f0fca 0x13f22bac057007a)) (q (w 0x8540fc47218b5e 0xeb441284910aea 0xdfc2a280c30e02 0x1d6c32684d70776) (w 0x85604186590a8a 0x12c41be840708fd 0x85425c864d09ae 0x85638080830cb2))) (q (q (w 0x131417787ef0a85 0xb8c10a83890c72 0xbbe32680830cb2 0xecc11f827b03f1) (w 0x1fcc18180c70146 0x1774304805b0082 0xe0c1c48057007a 0xbbc10a8701075a)) (q (w 0x135c04186590776 0x12d4261403d8c9a 0x15c11f827b0562 0x104221849500b2) (w 0x15fa02bc481007e 0x201401e40598b5e 0x124423d881080b7 0x16c3f3818d00ae)))) (q (q (q (w 0x20ba02bc03d09ae 0x12e433084470796 0x18e202dc03d08fe 0x1f64122863d0982) (w 0x14c440c82890c82 0x9c424785bd0b7e 0x1214111885d0c8a 0x15c02d865d0852)) (q (w 0xdac178405b8caa 0x23c017817501a6 0xd8c31c83ef08c6 0xb3416c864910b2) (w 0x165c2b783f907f6 0x16fc2bf84fd0a86 0x170c2de85af0b32 0x197401e84890b82))) (q (q (w 0xce43d34083884e 0x109c04183ad0c92 0x15c02d84150c7a 0x15e01e83bb0caa) (w 0x164a02dc3cb07dd 0x1b6c2ab40838aa6 0x63616c8175869e 0x63210ac5af0aad)) (q (w 0x12e4258418d886e 0xdae153822085df 0x19241d9c3390aa9 0x130614384b6891f) (w 0xeb402b848f0cb1 0x13da01ec03d0776 0x15405984e90b1e 0x123e25f84b08777)))))) (q (q (q (q (q (w 0x131600b801b06c9 0x1d6226bc5b709c5 0x1a2271c7db1036 0xe141b044e98c5a) (w 0x13f619d880089ef 0x1d822a1c2a90965 0x168423345458052 0xb6419d87a48aa7)) (q (w 0x15d6144820a8aaf 0x28a2bfc2710d3d 0x165e0fd81f70242 0x1222d0c42908b1) (w 0x1b822dec3b7076a 0x18c15945dd90a2 0x50437f42b3856a 0x1be402442b5827a))) (q (q (w 0xe941d181b7022e 0x19161d684970c13 0x1b6e02280430885 0x1c060f5829b04b5) (w 0x11023b0c16b0431 0x164a21fc43f008e 0xd0435444418e5e 0x1e9e1ee84b68f4b)) (q (w 0x1aaa3ecc1a904c1 0x6ec10547db884e 0x102400141bb837a 0xec2b584e08813) (w 0x15ae1e884a289c3 0x1f9e0e481c70415 0x1523f7c1ad032d 0x16fc2c4405589ae)))) (q (q (q (w 0x16262cc858c89af 0x65a2c6c84f0941 0x145420947f382ba 0x844106816108ca) (w 0x200618883028a2b 0xb720afc01902bd 0x1d40a742dd8036 0x1de03b81e880eb)) (q (w 0x5ba066c0270199 0x9c065414f8052 0x32601380c88197 0xc2063c027018d) (w 0x5c0514031804a 0x5be03c83348147 0xca03cc079066d 0x6c16f4033804a))) (q (q (w 0xb7e01582ec83d3 0x25200dc01b05c1 0x8c174400f801e 0x5960108164812b) (w 0x2da059c01f0165 0x440ad40b7803e 0x2d600f80b482b7 0xa170c4370f59)) (q (w 0x132c00142e98992 0xbb626f803a8007 0x69a01dc4dd0075 0x154418641a78a2e) (w 0xcd62d28466861b 0x69a19bc5a308cd 0x166418641a78b32 0x119e29d8502861b))))) (q (q (q (q (w 0x1492264c53b0a55 0x16fc2b444cb8b7e 0x137e2df855289bb 0x13c219bc5af066d) (w 0x16e42a644f18b6e 0x13b62d384ec8a07 0xba227ac5a709e9 0x163c17642e98b4e)) (q (w 0xe296800285db 0x22013c0270011 0x175c004406180c2 0x9601280088a2f) (w 0x22014c0290011 0x174004402b8056 0x17e02f800880bb 0x22292c6070011))) (q (q (w 0x1864004452b8c4a 0x14ee30880088a5b 0x222a6c60d0011 0x18d400445518c52) (w 0x15a631680088aa7 0x222c7c6310011 0x187400445998c2a 0x2631080088b47)) (q (w 0xc2003c00700d1 0x540194031802a 0x2e00585168067 0x1492012c0150049) (w 0x17d429540698bb6 0x14962f4852c8a2f 0x1532295c5e10a75 0x17e42a8452d8bbe)))) (q (q (q (w 0x153630185528a77 0x163a2a8c5fd0ad1 0x17942cc45538c02 0x163e2f685a28ad3) (w 0xfea004c5f10011 0x8c4162459982b2 0x89415e45a3829a 0x6cc0af45a58512)) (q (w 0x16be0fd81f90b4f 0x30c10d45b7813a 0xd8c091835e8b73 0x19b4056868e8b7f) (w 0x8c411286648baf 0x19dc11386628bb7 0x1cc01945db8bb6 0x18402e83ec8067))) (q (q (w 0x6400b81fa80e7 0x17b614d84a28bd3 0x41a2f8c7830d11 0x10bc36445f58276) (w 0x128a300c3f90bf3 0x17c62f88607851a 0xe02306c13f0195 0x1c3a308c02b004e)) (q (w 0x15a429d84730e62 0xa2412d46158aa2 0x82a30ec69f0c33 0xf04361462183d6) (w 0xf2c35946258d76 0x18963128629878a 0xd3a316c34106e1 0xc29f463185b6))))))) (q (q (q (q (q (q (w 0x14fe26f85cc8007 0x69a31ac4f509cd 0x1c28b41a78866 0xa2434b46518ca2) (w 0x3d607a86ea8e63 0x1eb61c582450905 0x9b40f1818f034d 0xa6c10641a782b2)) (q (w 0x20163be834e83c7 0x168a406c1e708c1 0x30410d481183ce 0x206e0f382bc9033) (w 0xdfa412c34709bd 0x20fe1c3882f8182 0x2523dfc4270f7d 0xbcc29e8095858e))) (q (q (w 0x14f601784e705e2 0x213619e833f0dd9 0xb721a6c34d07f9 0xeb41b288518636) (w 0xe9c04485f490a7 0x214c09080490df2 0x124c0db84c50c8a 0x2002090c3ad092e)) (q (w 0x182424944c58656 0xbc17945f5892e 0x191600380288c13 0xdc2429c14b07e1) (w 0x18d405a48598672 0x5e231ac20d0fce 0x5f20dfc1bf038e 0x191242ec06d00e2)))) (q (q (q (w 0xce435d486785d6 0x128c052872290e3 0x146e28d85cd041a 0xdb2391c3cb10b1) (w 0xf643a043238646 0x78e0f581e28e83 0x2166011801d05e1 0xbc178809505e5)) (q (w 0x21ce09d83a6812b 0x116243ac0f10735 0x21cc1d148778856 0x21e619c836c90e7) (w 0x158e2b1879310b1 0xd0c1b6437586ea 0x21ee1d683608687 0x2d243ec38706c1))) (q (q (w 0xb941a1487f80fa 0xd0e26a857885cb 0xb0a440c31105b9 0x22161188883829a) (w 0x1262443c8490911 0x111c2504889884a 0x8c00f83729117 0xa7422784a0911b)) (q (w 0x223e0388460853b 0x171a448c6ef0669 0xce42b244c98992 0x224e19d839a8acb) (w 0x622179c06d05e5 0x31a44ac16b0486 0x114425b4897826e 0xe141be489987ca))))) (q (q (q (q (w 0x1384284815a9137 0x142644883f889c3 0x86404382a50191 0x164a448c23f0e06) (w 0x7443f7489d8ea6 0x11b244fc26304ce 0x6ac13448a18e22 0xc6c02441ab84c6)) (q (w 0x125c249827d04fe 0x122451c121075a 0x7f2452c2810506 0x27c0fc48a784d6) (w 0x17c2455c24b1153 0x4d403a48ad8796 0xd0e1a182be826b 0xe92457c32b074d))) (q (q (w 0x22c603a8131026a 0x1baa459c59f0b75 0xfba45ac2db05a6 0x21ac3e64887910e) (w 0x21ac3f548b78b8a 0x10dc24485c51173 0xb6440283ee9177 0x4cc03a48bd8672)) (q (w 0x169245fc0eb01ce 0x1ef423145a583ce 0x39c05f80749183 0x1cb429840bf81d6) (w 0x230e2a385368e5b 0x9960a0813b04c9 0x1b62462c46f0aa1 0xa4410548c78682)))) (q (q (q (w 0x232e0a6852c9193 0x122a466c3ad06c9 0x51c1f848cf84e2 0x11341e7849e91a3) (w 0x235608887f891a7 0x235415f810d0ff1 0xb0c08782bc91ab 0xa7e14f856a91af)) (q (w 0x12322b5c59f0b51 0xb2417e47a98f52 0xdce409837285fb 0xa84106812d0945) (w 0xa8622386fc825b 0x1212409c3c10eb1 0x4cc06648d9882a 0x236e0b484128267))) (q (q (w 0x1e1246ec7130f09 0x39446548df8b9e 0x7f413582bf0286 0x5c00a80050032) (w 0x3962f2820d014a 0x92c13587cf0a59 0x232e2fe81fb03fa 0x14b4470c8b90a6d)) (q (w 0x1400c81fb0496 0x1d3c46280e5002e 0x39600280e50a66 0x14cc2da846d1195) (w 0x64072851d0a42 0x17a2072c017000a 0x39607288c58446 0x232e29588110a59)))))) (q (q (q (q (q (w 0x11b42fe82490496 0x17042e3874f09aa 0x7f413581fb118a 0x207c00280170032) (w 0x14940fe827b0aa6 0x1400c80e50512 0xd3a072c5e5002e 0x229c246481f85a6)) (q (w 0x232a471c0170032 0x7f4124824b04d6 0x135423685fd03f6 0x238c2e085c70e9e) (w 0x1446280170032 0x232e13d81fc8bfb 0x154a472c0170032 0x7ac29288e50bfa))) (q (q (w 0x39600285e501ca 0x145628e85610a29 0x53415f886d0a6d 0x14b40fe826b118a) (w 0x5c00c81fb0496 0xefc29c45fd800a 0x180c0a684b5058a 0x79c2fe82870522)) (q (w 0x11ec135852b0a5a 0x7ec0fe82490496 0x179400b80050032 0x238a072c0e5118a) (w 0x154c23985ab0e5e 0x149447280e50aa2 0x14e600285e50512 0x17f600b801903f9)))) (q (q (q (w 0x61c05281610421 0x17842ef824701c6 0x7740f38143029a 0x17f413582bd057e) (w 0x16a42da86e909aa 0x5c00a801908e6 0x154429c85e5118a 0x229a00ac00501ca)) (q (w 0x137a00bc0170032 0x12da00cc1ef067e 0x72c03b40e5854e 0x178620a88948a73) (w 0x17961a083c106e1 0x128a2fec2870435 0x2942fe460387aa 0xd041ea83708bfb))) (q (q (w 0x2256062822090db 0xdb2453c2750919 0x3221b6c3410782 0x13540b948e3826e) (w 0x8ec29584750b6a 0x2314002823f0aa2 0x5342f48015002e 0x1411e85de800b)) (q (w 0x342002c0150bd2 0x55c3754015815a 0x230429a401782b2 0x7f4124815e81a3) (w 0x5ce091815983f2 0x18422efc1190211 0x6c403b45e9870a 0x17a600285e88363))))) (q (q (q (q (w 0x127a375c56b08d5 0x1402443d587aa 0x139600284e48093 0x16f22cbc0050b2d) (w 0x1401545bd800a 0x184600286108057 0x182014c0050051 0x140134061800a)) (q (w 0x176002805c804f 0x17a039c00500e5 0x14322405f800a 0x219e00288668c8b) (w 0x22922fac0050be9 0x1445148a5800a 0x228e0f284da800b 0x230631c80070a59))) (q (q (w 0x8ba457c8af0749 0x1a52462c46d0dee 0x15a22bac6a30aea 0x122320c641000e) (w 0xe92472c31d024a 0x116a080c3df0202 0x1c460f3846d0e22 0x122473c4150e2d)) (q (w 0x7dc474c27704f2 0x23b6213841e91d7 0x1a22477c27b04c1 0x27c1b048f184e2) (w 0x3a404380cc91e7 0x1c4c39f40e981d6 0xfc02084ce8e7f 0x1cb444248f580ae)))) (q (q (q (w 0x92c31e863903ce 0x197424182870492 0x1004259472d84d6 0x1cb647a847f0e5a) (w 0x564390808f01ad 0xfc01784630b2a 0x79c0a6863d086e 0x924125863d0c72)) (q (w 0x23d432e84830446 0x22743e246398e5a 0xd7c32484590c7b 0x10421b865505ba) (w 0x18e4330882b00ae 0x116444e83f88c73 0x133c32e472d85b2 0x15c01f80410c72))) (q (q (w 0x18e608283a6899f 0x1f4247ac1550f95 0x1cb441586610972 0xfe437785c30caa) (w 0x133e26785d905b2 0xd7a2ecc3eb06fd 0x15c267864905ba 0x1ac40444cf8082)) (q (w 0xd1432e406b8caa 0x20ac3878661068b 0x1bbc396826b0b86 0x5dc035842702b2) (w 0xe1432486550886 0x133c02b803f0082 0x170c38783448cc3 0x9ac261806b0dde))))))))) (q (q (q (q (q (q (q (q (w 0x1954221817702b2 0x133c02b803f0082 0x1ec201fc6610c9a 0x5dc1b24057886e) (w 0x5d6214817480d7 0xd920bbc4370f5d 0x157432c4345813a 0x1ac1af44c3807e)) (q (w 0x133e04f839280d7 0x99a326c42f07f5 0xf40354661820a 0x10416e84c30cba) (w 0x1060cf82bc807b 0x1f3a035c08b0749 0x5141f8419f846a 0x7ec0438596828b))) (q (q (w 0x197621387c88987 0x19543d7c4270f71 0xfc32c803d0c92 0xfe13d8888807b) (w 0x1d02324c4470ee1 0xc8a32ac7810e26 0x7844514323864a 0x53439e88148cb3)) (q (w 0x237a3a0c3cb0522 0xf143c147d18ac2 0x111c2c6880a9057 0x222621d87c08b1b) (w 0x7da451c23308d9 0x23d41fd48df82aa 0x128a47ac42f0e1e 0x86a47bc3d1052a)))) (q (q (q (w 0xfdc23148f9847a 0x210c3de817d0c12 0xfcc2b885730a22 0xbc118814d03ce) (w 0xfde0aa87c882fb 0x5441fd48fb884e 0x8d4437847491fb 0x228411b486f829a)) (q (w 0x522480c23311ff 0x1d4c1fc41498512 0x241613d84989207 0x7ea483c3390319) (w 0x3aa484c09f048e 0x8f410e490b8712 0xa9c10c490d8182 0x24461e283ee921f))) (q (q (w 0x1abc36787230d71 0x151601e85449227 0x225a471c08b11c5 0x4400b48978116) (w 0xf408a80488023 0x191601e8644802f 0x72c0c541d783ae 0xf400385528397)) (q (w 0xc9c187816e922b 0x46418b83bc82df 0x5be0b783a90746 0xc3e01e8007004d) (w 0xef218bc08b020d 0x46408343278086 0xc0a48bc3a90746 0x22dc24449198626))))) (q (q (q (q (w 0xce40f5856a916f 0x4e41d2447188e2 0x4dc18b456b8282 0x155619d8554862f) (w 0x88248dc453096d 0x1c292491d8186 0xa44253491f807a 0x8fc04385ae9243)) (q (w 0x21c06349238e06 0x249e2358692924b 0xe8c08cc119062d 0x7fa494c3a90e1a) (w 0xa12495c1b7036a 0x24be0d9892d824a 0xd92474c03d11d1 0x1ec2498c31b063a))) (q (q (w 0xf8c27447b1885e 0x7f2274c03d07c2 0x229424a8933836a 0x3bc2734935807a) (w 0x47c1b040ef8076 0xe1c1b1411f813e 0xebc1d58048926f 0xac2094939807a)) (q (w 0x24ee01e8645000e 0x99c13081390bbd 0x12601e80488bbf 0x1392018c03d0061) (w 0xf42de44e5807a 0x1e01e80068b7b 0x482433c03d10cd 0xf42fa4121807a)))) (q (q (q (w 0x229601e88a48beb 0x23aa002c03d0009 0xf447248eb807a 0x17342658700807b) (w 0x7b40b188c891cb 0x69402048c9844a 0x7dc41b81fc8083 0x24f617b84da906f)) (q (w 0x9f613f827d0091 0x98413382ab0211 0x24fe22984b284ff 0x250633e88110cd5) (w 0x1ad24a1c1e71109 0xab448d4945884e 0xb644028802928f 0x124c1da88a4900b))) (q (q (w 0x8d43374949892a 0x8d411486649297 0x253e19d8826929b 0x11aa4a8c7630ed5) (w 0x1d21b9c33906e6 0xc3a089c0e30226 0x8624a9c45108a6 0x57a4aac16d055a)) (q (w 0x165e2cb80a30086 0x62c0c481af00ed 0x1d2e3a58942835f 0x2da4abc4bf0969) (w 0x219c1c140b780fa 0x100c1c1486782da 0x1c00449599276 0xbac003802a92b7)))))) (q (q (q (q (q (w 0x257e11d876092bb 0xf9c06284110705 0x258606183828823 0x19d24b1c0070a99) (w 0x259e1df89659046 0x2252061c0c3004d 0x24740134895855e 0xf9400349698442)) (q (w 0x3144a9496b92c2 0x25841f3896a818b 0x1326264825a92a7 0x1c324b4c16d12d1) (w 0x8cc40d496b804e 0x3d607880f49037 0x118a4b6c4170825 0x27c49b48a19142))) (q (q (w 0x25be0ae81fe926f 0xd8418c85bd114a 0x25c61c38937013e 0x167a4b9c38711e5) (w 0xcec359497583e6 0xe9a403c807069e 0x1b72457c8af1002 0x142214bc2970532)) (q (w 0x22c0664299884e 0x111c29d40cd826e 0x25e612f849892ef 0x28a4bdc22f0d69) (w 0x25f60fb81fd048e 0x124a4bfc65d0d8d 0xf2c35b4981897a 0x1b3c1e586b89307)))) (q (q (q (w 0x261e12481f6930b 0x1b3c23586f70c01 0xce434c46018d9a 0x8bc36349898d36) (w 0x217e3a9885f1317 0xada4c6c115020d 0x250a4c7c06500ce 0x109c363499189aa)) (q (w 0xbc3aa4993886e 0x26561bb82de8eab 0xa1602280470509 0x217e235885f0b55) (w 0x26324cbc5c3119d 0x1ecc365498d8112 0x1d3c397846b0d8a 0x180425185cf0b9a))) (q (q (w 0x1ac402b86ce8c03 0x266e44083a29333 0x1a824cec24703f1 0x26724cfc69f118a) (w 0xe4c4b682dd050a 0x16ba142c3610806 0xa141b0847d082a 0xf742a28139131a)) (q (w 0x4e44cd83e1095e 0xe8a142c1e9115e 0xd824d0c0671002 0x25b24d1c8af131a) (w 0x268c1bb83790eca 0x25b41c2875a92db 0x268403383ed0976 0xadc15981d903aa))))) (q (q (q (q (w 0xa1614281e90ad6 0x19c24b3c9670d99 0x1d3c26a84750f9e 0x259c25185cf0baa) (w 0xfb41c3821d0446 0xadc159806703aa 0x22041d183bf095a 0x45c43d831708ee)) (q (w 0x22bc249826b131a 0x15ac14382850932 0x184400428583d2 0xa1c16686008567) (w 0x17a403942b7877e 0x14aa039c2a7056e 0x22ac20a88c11286 0x13542d8846b09d2))) (q (q (w 0x10bc1fc85850dde 0xaa437189150a76 0xae215bc3a3050e 0xb3403982b700be) (w 0xe8c12f84990ad6 0xa1445781050566 0x5744c3407383d2 0xa1603382b084bf)) (q (w 0xade003832b0c71 0xace37882b30745 0x1b2a2c2c8e903f9 0xb72300c85f02ee) (w 0x10bc0e147cf8632 0x245427480070a76 0x1ce3e780728387 0x4f409c808d00b9)))) (q (q (q (w 0x22ae11e81fa90bf 0x7ea3a5c2350e95 0x4940fe49678476 0xce435c41238246) (w 0x1ecc2bf496d8d5e 0x1c083457f891a 0xf841f181c2930f 0x6e1d6801a8387)) (q (w 0xe8a4d0c28d0d3d 0x268e44082dd0632 0x39a1b4c36909bd 0x4ce07585b70266) (w 0x26324d2c4050441 0x22bc43d89a78276 0x26ae14d868a9353 0x26b635a89a10ed5))) (q (q (w 0xe9a4d7c2890d29 0x1a224d8c3a3134e 0x12fc25949b38522 0x18061668600936b) (w 0x7ea4dbc15d03ed 0x66412381db0302 0xb7420b8169008e 0x45c1c984a9130e)) (q (w 0x7a424c887b0926 0xf7440083a71362 0x6c4cd807307c2 0x6c4c041818c02) (w 0x16ba0c0c1810c02 0x21c0134199849e 0x93e452849883b7 0x60443980651001))))))) (q (q (q (q (q (q (w 0x137a00dc6010036 0x7ac349418183d6 0x2606144868a8c03 0x204633488110cf5) (w 0xe941d383e11001 0x26ee11d81f69373 0xe0a438c8710d61 0x260c36649bd826e)) (q (w 0x1cc639886a49307 0x87a4dfc08b004d 0x16ba10fc645061e 0x1944c649c1847e) (w 0x20064d888af1002 0xd824e1c16d0431 0x11f42d749c59362 0xc6420a89c506b6))) (q (q (w 0x6c0f4888105ba 0x271e14886928037 0x2694130826b0c29 0x9c02f8553032e) (w 0x220416e8639008e 0x185600d890500e6 0x14b421b875507f1 0x27420a852b0aa6)) (q (w 0x2414166836111e6 0x269600d81e90c2a 0x7ec023841502bd 0x26941ad847d05ba) (w 0x161230ac1e90c2a 0x24e43ecc8e90fb2 0x7a430a831906ba 0x1a4200dc01b00e6)))) (q (q (q (w 0x1e0c34840738522 0x185611486d283d3 0x1cb2369c79b03d1 0x11524d2c427088e) (w 0x208c33949c98662 0x1a140be86729397 0x1eae3d5853a939b 0x1cc24d7c9af0d45)) (q (w 0x1642b849cf851a 0x99c0e8819693a3 0xc4c47489d384c6 0x11c19349d58752) (w 0x275e0d58938864f 0x133e1af84cf06c9 0xef24ecc0070aa1 0xea449c81250626))) (q (q (w 0x41437881ab04c6 0x4144ea86f093b7 0x1e263c484a093ab 0xe9215bc2b70de1) (w 0x271c36649dd9272 0x277e05c8026938f 0x1a624f0c5890ba1 0x8d433149e38ee2)) (q (w 0x1cbc47a49e58466 0xc8417e48f58ea6 0x27a60d4815e93cf 0xf4436e88a7098d) (w 0x1bc1fa48a7879e 0x6f40e2817893d7 0x14aa0dec1bf0942 0x1c416141c5800e))))) (q (q (q (q (w 0x6ac4ee49ed80de 0x18418149dd8206 0x26de13b89b693df 0x22920e8c1d104c5) (w 0x25d437649f18762 0x25d63e0884d909a 0x7e24f9c33f001d 0x24e208dc11b023a)) (q (w 0x1e3c344492b9256 0x26c41b2478f8ee2 0x9ec452831b062a 0x26c61d684970926) (w 0xd922c5c7950b15 0x53400a49f5931a 0x27e6337869113ef 0x11ac2d5872f0afd))) (q (q (w 0x27f615684b293f7 0x1ad23f2c9870fc9 0xe844eb49f993f2 0x27fe4cd84ce93af) (w 0xe8a500c1f112e9 0x27d41d24a038602 0xd9409c898c93eb 0xc4c1d44a05874a)) (q (w 0xaac4ed805c940f 0x266e4cd89f49413 0x1a02064c23d0191 0x5744dd4a0b901a) (w 0x283e2728491141b 0x1902500c2d31401 0x45c0244a118512 0xa1603282849427)))) (q (q (q (w 0x1a2434d89f70ccd 0x2856114869093ef 0x19ba50bc2811419 0x202c33c4a19829a) (w 0x233c14484c89437 0x96a138c1eb04e2 0x161c2c844c98a4e 0xe8c08c83a8919f)) (q (w 0x17d61d685f48233 0x19324d5c9ab0d31 0xe2c0994a1d82aa 0x1c0a099c09f0496) (w 0x287e15781d7061e 0x1f92510c2d90d61 0x288e02e806100be 0xfea284c2d90a11))) (q (q (w 0x109c2c643fb913a 0x2896213880a8b1b 0x7e20dac1b503ed 0x93424246f58dea) (w 0x4540514a278712 0x89c1c840a38112 0x8fc240411583d6 0x28a612584848723)) (q (w 0x7e2515c285096d 0x5540ff4a2d812e 0x3e628280f883ff 0x16a517c4270e59) (w 0x1a7a518c5d310d6 0x92c3c34a33945e 0x28de1e688d0946b 0xb1603780710589)))))) (q (q (q (q (q (w 0x6760ce81a308c5 0xbf201ec1b70079 0xcbc4ca41a38612 0xc2618489e685fb) (w 0x273a4cac3ad06bd 0x94445649cf84a2 0x22b61ee892884a3 0x1f621aec35d1001)) (q (w 0x76450f47d9808e 0x24a602389349003 0x265249ac30f12b1 0xf6439f49599352) (w 0x1cfe19c880487b3 0x1862089c98d0225 0xcec1cf461988ca 0x25c61238970900b))) (q (q (w 0x25624b4c2ad12d1 0x8cc3884959875a 0x26a6003858e8e23 0x279e18786450e05) (w 0x181a284c4270a11 0x13e400a4a1f9462 0x13e60a68227022a 0x12d2518c1e108b5)) (q (w 0x118251cc3e30556 0x6ac0cb4a3b8cb2 0xc3c1b58640947b 0x6cc330436b8c8a) (w 0x19ea51fc9e902be 0x290635886ab0b1a 0x28da521c1ef05d1 0x1fcc4f44a3790d6)))) (q (q (q (w 0x9c014821c8fe7 0x291e2a2821c948b 0x147a0e6c1cd0315 0x109c348451f8f7a) (w 0x19bc0be86809493 0x293650c83f29497 0x24661d489190749 0x19e2527c645035d)) (q (w 0x7441334a51901a 0x914523881883a3 0x9c1c14a478182 0x194c26d4a538056) (w 0x1b1a26dc5f70c4e 0x295636786850b1a 0x1a2a52bc0a304cd 0x26942c74a598e5a))) (q (q (w 0x1bc22a6c53b0a9a 0x296e2a6885b0762 0x153252ec4470d55 0x276c2a64a5f8de2) (w 0x6ac2724a5b94b6 0x18408289db0de2 0x278425041ab94b6 0x276e2238427083e)) (q (w 0x216a4f0c1d908a9 0x297c082885b940e 0x84c0fb4a078a9a 0x10144914a5b8826) (w 0x296c530c41514bf 0x9f433081a90572 0x19c03281ab09ca 0xca419686f10626))))) (q (q (q (q (w 0x281c03081050752 0x65c09286608357 0x6ac092c327077a 0x41437883a90626) (w 0x65e503806700c2 0x6ae082885b0de1 0x1b3c34a829114a9 0xcb63e286c884fb)) (q (w 0x1c4c36986618d62 0x216e2e085bb00b2 0x122a503ca3d04d1 0x1aaa13ec27d10b6) (w 0xa4434a448b8b92 0x28f60318a0690b7 0x27240e9877700bd 0x17c0e787769393))) (q (q (w 0x27264e4893b0826 0x27242a289e10825 0x12ec2488a5a9393 0x5ac1098a3f0902) (w 0x41415b8a070572 0x19c19880610826 0x121215bc1971392 0xddc0e8808d03ea)) (q (w 0x24ec1f6810506f6 0xadc205832f0056 0x264c13e41f5832e 0xade15c8a0684fb) (w 0x65c1df827b04f9 0xadc0e8826b082a 0x9f60fa854d020a 0x153215bc9a50cdd)))) (q (q (q (w 0x7d60fa827d14c2 0x7d408181411479 0x11145174197832e 0xa42c7841303eb) (w 0x246a13ec53b0056 0xbbc092437b8552 0x1c1d484510602 0x65c1bd81050de2)) (q (w 0x1536517853a824b 0x24540bac33902e9 0x184177800905b2 0x100429d8a530b1e) (w 0x2726092819706f6 0x9f208dc11b00e9 0x1532092c1251392 0x9f64d4893b088a))) (q (q (w 0x65c09283e100be 0x13543fc89409393 0x1c3c2e085c7042a 0x1fe616f84128b8f) (w 0x114c1548777039e 0xf841ee89c9000e 0x8da3bbc197024a 0x109c44ec7c5113a)) (q (w 0x26a40e2853b1283 0x19ec0be86689393 0xf8402f89c893c3 0x65c0928777082a) (w 0x27342e38a4a9393 0x7ec047809713c2 0x24fc13584b908f2 0x1c51f81d10552)))))))) (q (q (q (q (q (q (q (w 0x1ddc20a89c9020a 0x4941df83dd07c2 0xaac51e4125832e 0x4960cb81250206) (w 0xa402f84550825 0x165c2d744558056 0x171e21f801a8b2f 0xd923bbc3e10ecd)) (q (w 0xe2c3c649b99372 0x2726428801a8f1b 0x1a5433984f90d71 0x6c2424a3f8d46) (w 0x24ac1c5824b0daa 0xe2c479809f0496 0xac42a281ca8dab 0x75c0e641cb850a))) (q (q (w 0x284448f41cd949e 0x24ae2b783f483af 0x24aa508c0070049 0x238c5034a55829a) (w 0x296e153821b12aa 0x291404384050439 0x12c2202c48506c6 0x11dc3bb84b51002)) (q (w 0x29860b581ae9003 0x2912531c9ef122d 0x251c4008a610b6e 0x251e156893e9003) (w 0x2916460817d0389 0xefc20a8477128e 0x87a530c3e307c2 0x298424084ad1386)))) (q (q (q (w 0x101440083e107c6 0x171a202c6d50062 0x86a400c48510f6 0x238c5308481095a) (w 0x20041ab88af0746 0x296c202888106ba 0x154a202c23f0daa 0x23ac2db815505c2)) (q (w 0x23644ca835f0756 0x1bc41ac808c85c3 0xa40828a090196 0x105424084b9035e) (w 0x142c06940cb86f6 0xbc056842708c6 0x14b40f38225011e 0x14ac2b485af0012))) (q (q (w 0xb8406585b70a76 0x2620286d50062 0x5a4065c2fd0825 0x236424084a9149e) (w 0xefc52240d3882a 0x17c0d7c3e307c2 0xf841f180d30b6e 0x2636a80090062)) (q (w 0xb864e688570afd 0x2417084b91361 0xf841f180d3077e 0x1fe217ec6d50062) (w 0x246c25881d508ee 0x28aa285c7e508a6 0xeac28547e588a2 0x10143f289f5075e))))) (q (q (q (q (w 0x1336266857e875f 0x27da285c3590b5d 0x23b427d8589132e 0x13e433744fb8f6a) (w 0x13ec34886b50d3e 0x11144c98a3f0bb6 0xbd425a84b70972 0xd941d18a05011e)) (q (w 0x1b5400484050a16 0x4e448c44fb85fa 0x16dc511450b896e 0x13ec1af85bf0756) (w 0x116227dc2fd0012 0x1a8c33981150a3e 0x111426686950d72 0x12e44c9850b099b))) (q (q (w 0x105446c8481075e 0x1b5417e87e509f6 0x171a004c009080a 0xbf624184850972) (w 0xf8401880d30b5d 0xd5c1ad88730746 0x2444082fd0716 0x9dc0d482668013)) (q (w 0x150c49d40d38b0a 0x114c12481ae8353 0x11ec23e82fd8352 0xebe1f183e10716) (w 0x92413b81d1035d 0x1b541af83a11272 0x24aa0d7c009075e 0x14ec13bc14d0f6a)))) (q (q (q (w 0x17d40d588c1122a 0xe2c23d87771472 0x154a1d0c37b0012 0x27429d852d04ee) (w 0x13ee0a582be875f 0xe841b18995075d 0x32a0d7c6d5035e 0x12cc1f182b103aa)) (q (w 0x13e448f40cb8962 0xe86320895b1182 0x4844c984cd0195 0x10141c5847b08fa) (w 0xb821d7c1af0012 0x6bc00483bf0492 0x288a170c3af132a 0x16fc0d782e1013a))) (q (q (w 0xebc1af83ab06c6 0xbf415941af8daa 0x11f41ab87771472 0x6bc004838b08f6) (w 0xb861d582dc8567 0x11fc25480290825 0x6c002843e8053 0x18e4014400588f2)) (q (w 0x22041f082df05c2 0x240d780050566 0x32a00dc1af1346 0x11423d898708a6) (w 0xb8416e88af138a 0x220420283e107c6 0x240d780050036 0x1842002c1af1346)))))) (q (q (q (q (q (w 0x226c17583850356 0x11418b400987ba 0x6e08c83031232 0x1bfc44d82eb0012) (w 0x14aa002c00507ba 0x1c5088a4f0e22 0x6a4222845309d2 0xf841f184bf1326)) (q (w 0xa61d684ce8013 0x275a004c0050012 0x12fc0d484cf095e 0x32e00283e307c2) (w 0x23341c980e10011 0x2600280cb132a 0x32e362842f0d95 0x245423987b70a75))) (q (q (w 0x12fc51c864113b2 0x123c22881ab06f6 0x1eac48a40e1800a 0x264c43286ca8233) (w 0xa400480e08353 0x162c37d4029800a 0xdaa070c9d9122a 0x394153845113ba)) (q (w 0x24014837b0402 0xa637880608013 0x24ec25484930385 0x2144170863900be) (w 0x141f083e3098a 0x244d18009059a 0x133c1d684be8013 0x6be00282a9127e)))) (q (q (q (w 0xefc0d7883309d1 0x6be00489c9000a 0x27bc25b831512f1 0x38429d41c38802) (w 0x70c247844508a2 0xe9437882f50206 0x6bc1bd80090746 0x40c08c4009800a)) (q (w 0x11440d481ab1232 0x241d6848f088a 0x2600281af06f6 0x1f52070c9c9099d) (w 0x13a42228119884e 0x1407041af800a 0x20cc44386ca81c3 0x3840e1c3ad1326))) (q (q (w 0x1692070c005077e 0x1a4c21382370b96 0x267c3ae86c50d06 0x4d413580e30446) (w 0xb3442880fb0932 0x23344dc8033019a 0x104c04c816902da 0x3841df845300be)) (q (w 0x25641c983e105be 0x14ea004c0050012 0xf8449d8007035e 0x15144da409987c6) (w 0x26422980090826 0x141f083e305be 0x5a43fc400981c2 0x70c004409988a6))))) (q (q (q (q (w 0x27fc004c005077e 0x281425b40e1800a 0x3841d6848e81f7 0x6a2004c0050012) (w 0x2409ac4450faa 0x1407083ad1326 0xac43f280988013 0x24ec194841281c3)) (q (w 0x12dc07082ad02d6 0x1f940ea87f881c3 0x294a0b4c4b70562 0x3ea0d4c3dd0de2) (w 0x26f44cd40fb87ba 0x22040d480fb080e 0x241ee83a3074a 0x264c09a848e81f7))) (q (q (w 0xeb409ac00907ba 0xa207dc00501f6 0x1bcc247893b075a 0x6a61ee837b000a) (w 0x11440d7c1ab14a5 0x2407d83dd0352 0x27d40808a5281f7 0x241ee83a31102)) (q (w 0x1409a400981f6 0x298a002c009075a 0xf7417587e512c2 0x3ee46784588013) (w 0x20ca080c1470cb1 0x1fac3394135877e 0x70e1fb81fc8353 0xace12788a51265)))) (q (q (q (w 0x560a682270029 0x41e022805d020d 0x24ca170c3291231 0xb841d4403d807a) (w 0xfbc4e887c485fb 0xfca18ac6c50d5a 0x40617384630202 0x1409a83bf0629)) (q (w 0x26620a8098826b 0x26433d84d1046d 0xeae11f895486af 0xefc355842706ad) (w 0x1409a83e107ba 0xebe4a0867886af 0xfde0f583390a11 0x109c1fb889d0ced))) (q (q (w 0x58c17386de8803 0xb9443c87d3015e 0x158426a820d0416 0x8942ca859d0a3a) (w 0x10044a0867c82c7 0xd5c1d58099075e 0x141ee83e1024a 0x27c424a42e5826a)) (q (w 0x10944c984b90926 0xa240f5816308c6 0x1a040f383ab0d22 0x6e41f083bf0132) (w 0x1a7c32986270bee 0xf7435a8005024a 0x58e1ab813505ca 0x5d2172c2d90f39))))))) (q (q (q (q (q (q (w 0x7c1dd417585b2 0x1c3e2853a86af 0x8a423785ab0ea6 0xeee38f81c4875f) (w 0x26a415881f50965 0x1c002853b024a 0x12e40b183e307c2 0x19141878703026a)) (q (w 0x4d41f083e302c6 0x4d44838914826b 0xf8c0b189a912b6 0x4d600283dd07c2) (w 0x16a437483690419 0x8a423788330b56 0x1a640b1c68b03d6 0xa1c1bd80050d5a))) (q (q (w 0x7d609a891b055a 0x11c41b4c7c50d3d 0x8a423785ab0ea6 0xf863d7869087bb) (w 0xdec002831507ba 0x7d409a891b055a 0xf7613684c6862b 0x131c0ce843b0f91)) (q (w 0x1ef42d587190c62 0xaf20cec46f0b62 0x27b432c84c704da 0x27b40ce86dc87c7) (w 0x135439c888d11aa 0x16a42da87190f02 0xce4114846f0b56 0xf8a0cec3c9079a)))) (q (q (q (w 0x23ec348440191aa 0x88c4a6809703f6 0x1c6426a86310802 0x1b7423585ab0b6a) (w 0x1a2430985e30c7e 0xa1c0dc805f033a 0xf241e68339055a 0x7ac28486c4833b)) (q (w 0xc540ce86a10d26 0xdec0fa8339055a 0x12da0cec1351236 0x23ba0dcc2a9026a) (w 0x6e615481b903a6 0x8820fac8771475 0x1b72064c2190192 0x255a18ac7390802))) (q (q (w 0xdee0dc81350552 0x213412d826f0f81 0x188448c88fd01da 0x13543ef82db05a6) (w 0x23143a984cb0dd2 0x16a42da84270cba 0x8a40f5846f0b56 0x246c14382ad0d1a)) (q (w 0x187c32585ef00ce 0x1a6c35a80050d4e 0xf261bd819d026a 0x19ec406841b046d) (w 0xbc40168113048e 0x132c3de879304ba 0x7ac23a85ab0b62 0x1a64355868b0452))))) (q (q (q (q (w 0x1ebc245402d81da 0xb423585b10f26 0x1c341bf82e3072a 0xa1c156801b1232) (w 0x19c09a80051236 0xb61e4837b00c6 0x160c38685470fe1 0x1ab403387c50036)) (q (w 0x67435b86c5000a 0xb601681b9026a 0x4d44ab81d9091d 0x11e42d7402d805a) (w 0x12c4156809902d2 0x263403384531236 0x4d4092891900c6 0x2660338005005a))) (q (q (w 0x11ec01881cb0b5d 0xdfc4c684770712 0xab4033801b1232 0x114c092891b0962) (w 0x4d404c800500c6 0x15344d4402d805a 0x44e08c86aa8133 0x1cea0b4ca4914b1)) (q (w 0x1404c81038206 0x111409a81ab005a 0x67609a84b708a2 0x172451d82e712f5) (w 0x6ae447875705b2 0x23c12380150cd1 0x5543a888cb03ee 0x1a2c235865d0b66)))) (q (q (q (w 0x9ec35686a70d56 0x7e407480a2802b 0x1d44be8183030a 0x27e2074c0fd020a) (w 0x16cc3a987510f8a 0x181436240fd8b56 0x3f607e846b0d6e 0x7dc0478223048e)) (q (w 0x3a413387f31196 0xb420b827b002a 0x141c6819d0556 0x54480867a81d3) (w 0x5635686ab084e 0x1b44123808f01f9 0xec40ae88eb01a6 0x18401489d5020a))) (q (q (w 0x1409a801504f6 0xea41708412802b 0x540308105029e 0xb40ce82ab1276) (w 0x26200ac13501d2 0x11142288029800e 0xb400280150133 0xdaa00ac19d0556)) (q (w 0x39415384510206 0x4d401680150402 0x3a62248118802b 0x8c00f83730c3d) (w 0x1a7c144869081fb 0x1a644c081628207 0x8a43fd41058d4e 0x19044ad891f03d6)))))) (q (q (q (q (q (w 0x203c11483e0829f 0x1f9c191831482c7 0x6ac0f582890672 0x1e0426a863111aa) (w 0x1c643de87930dd2 0x16c42d485b50ea6 0xce4144846f0b56 0x1ad434f8691142a)) (q (w 0x49c0b186270ca6 0x1f940168105029e 0x4160028015026a 0x1b1434983f70d41) (w 0x5408286ad0d6e 0x235c4ba4105800a 0x55c1698287029f 0x32431881e7034e))) (q (q (w 0x14ec295865d118a 0x1ce4446871f00d2 0x1c187891f0672 0x16c44d4895b0c8a) (w 0x16a43c085ab0e32 0x32623785b509aa 0x16ac3a983690d31 0x6c40c3416388de)) (q (w 0x26ec11d84c301b2 0x3663b2816b12ce 0x3640c1c2370cf5 0x1aac213865d02aa) (w 0x61623785b10f7a 0x1d94507806b00c1 0x1f7c500406b8eee 0x197446285010ff6)))) (q (q (q (w 0x1ce44f687530b52 0x1c642da84d511aa 0x53a0cec46f0b56 0xb4c0f381a702ae) (w 0x25ec33e865d0a02 0x16a42d8819d0bde 0x13544f685ab0ea6 0x53e07e846f0b6a)) (q (w 0x7dc0aa81bf1475 0x1f040a3823d00aa 0xb0c135826d0cde 0x1d2c19c88d50c62) (w 0x17dc35a81e71036 0x1ac07e814f0d02 0xa1c4f68163030a 0xb418f8451096e))) (q (q (w 0x1c640828015026a 0x16c428987bd0b56 0x1423785b509aa 0x109c4af8a1a81fb) (w 0x9543fd414f8d3e 0x11bc2d584d70dfa 0x58c512867c82c7 0x11142d887bd12be)) (q (w 0x282a0b1c46f096e 0x16c43de816312be 0x11bc15784b7088a 0x61605e88f882c7) (w 0x257c340874b0cde 0x53c08981630232 0x32415784b7088a 0x11bc2d887bd01fa))))) (q (q (q (q (w 0x41400a8135005a 0x55406c40c9800a 0x198a06cc67b0cba 0x87c4af821b017a) (w 0x3f611184b708a2 0x1ae3b2806b061d 0x36600287af01b1 0xabc06c806b0d01)) (q (w 0x32411a823301fa 0x326082802d026a 0x1ae4af82af00d5 0x51c1618a370a6d) (w 0x18c438d850081b3 0x250c12985a281fb 0x135437e81850ce2 0x202c2c9859d09ae))) (q (q (w 0x109c15784b7088a 0x235c1f1411383ce 0x14cc02c87c48233 0xce407e86dd0232) (w 0x1bf206cc1e701b2 0x112c0c8880b119e 0x25c2a840fd884e 0x1244501411983f2)) (q (w 0x8c43388119114a 0x130407e80d90446 0x276418f84510eee 0xb403586830226) (w 0x195c31585fb026a 0x1b1400286ad0d42 0x41400a80c90d6e 0x1aac3d986ae802b)))) (q (q (q (w 0x11cc2d5872f000a 0x541d980050d16 0x1a3443186b480d7 0x1ae00a806b0d72) (w 0x5409a82a712ad 0x27ec357406b80d6 0x32600a806b000a 0x12dc15780e10dc5)) (q (w 0x3261d980c881b3 0x5406489fb0d71 0x5d4362406b80d6 0x1ac35b86ad0d96) (w 0x1a7a00ac015000a 0x6ba035c69103d6 0x294a064c015026a 0x102c38640e1800e))) (q (q (w 0x1e9c09a80c90036 0x2474015401b802a 0x31606284110e1a 0x4f409c82fd0e19) (w 0x3f64c987d48193 0xb407080c90035 0x18200dc135002a 0x386175870d0176)) (q (w 0x1bc427283b101a5 0x3840638897124a 0xbac38680650fca 0x31e00a81350036) (w 0xbac063895312d5 0x5600d8015005a 0x3f200dc135091e 0x6e00a801b088a)))))))))) (w 0xbac00483011159 0x980ca 0x0 0x0))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(1,0x28e042011004800c004),(2,17114554581),(3,0x6702b813c093),(4,0xff06d835c19e0ba),(5,1196037),(6,5),(7,0x11400e006002a012),(8,0x26010805202500e0048020006),(9,0xad016c0ae01a),(10,0x7f83f41f00db),(11,0x6602b0136095),(12,0xd0815406e013),(13,0x7f83e01b6079),(18,1196169),(19,1237138),(20,0xd406702b813c06e),(21,1630354),(22,17114554543),(24,1245321),(25,1376393),(29,0x31804c0160070020004),(30,0x76837415a094),(31,0x7e837017606d),(32,0x14003680f807002d),(36,13691617436),(42,0x30a04e0170078020006),(43,1024085),(44,3449189),(45,23623360599),(46,1302674),(47,1433746),(48,1695890),(52,1196049),(53,0x5d02d80d4033),(57,0x5b01fc0d403f),(58,10805821596),(59,11879694508),(60,1712332),(65,24764194924),(74,0x29014602b0138052019),(76,0xff077835015c09e),(81,0x6a026c130095),(84,0xbf01fc0d6057),(89,0x22c03600f006002e012),(90,0x22c05600f006002e012),(91,0x22c05601b007802e015),(95,0x3601ae0b804e0264128088),(97,14429905047),(98,0x3fc1de0db06b82f816e09f),(100,0x1fe0de06d835c17e09f),(101,0x7e03e00f006d),(102,0x6b02d8136097),(104,21542830128),(105,0xcc05d82b4134094),(108,0x3fc1dc0e806f03701b60d606782e816e0a9),(114,0xff07703781760b7),(116,8121049167),(119,0x31804e02600ec05c02c00d804000c004),(122,0xb604c02100ec05802200d804000c004),(124,0x30a05a00f0070036012),(125,24361418860),(128,0x5c02c006c02f015c09804700e004000c004),(129,0x5d02d80d403f),(131,0x6682e8136092),(138,0x13602b80ec06e019),(141,12349350046),(143,0xd806a828413a099),(144,0x10007e836c1aa0ba),(145,14832402589),(146,0x7c836c1a80bb),(150,0x5f826c07f01c00dc06401f),(153,0x3e41ac0d505b02a0132088),(154,17114587355),(162,0xb0017803e019),(164,0x13601d80e006e016),(172,0x7c82f0158094),(173,0x12401600a004a022),(175,11544101029),(178,0x12601700a004e022),(180,0x6a02d80dc036),(183,0xfc06f036c1a80d1),(185,0xf906e82f015809d),(187,1024068),(190,6308569113),(192,0xd08148076037),(193,0x17006a02a00d8054),(198,8389304402),(202,0x5b829812c03f),(203,0xfe07c836c1a80bb),(204,0xf805b02a0130094),(207,0x14003c80f8078019),(209,0x14a02d0138096045),(212,0xb003f013007c),(218,0x7682f01700ad),(221,0x26c03801b80c806202f),(222,0x5f825007f01c00bc052024),(225,0x5e02500f206c),(226,0xce05702a013c028),(230,0x3bc1d00ce05c02a413c088),(232,0x5e02ec15e09a),(235,0x19c0ba05b02b813c03f),(237,1237141),(241,0x26c07f01d80e006e016),(244,0x17e05b01fc0d405e),(250,0x17003701ac09c01e00e004000c004),(255,0x5e02e0128025),(260,0x500070037018009c040017),(266,3449173),(279,23891632196),(283,24696946729),(295,0x7e83b01b80cc),(296,0x17e05b01fc0ae03b),(303,0x7c82f015a0a9),(306,0xdf05e02ec15409f),(312,0x7d03600ec06e01a),(315,8389484569),(318,0x1d00d406702b813c092),(319,0x3fc1b40bc05d82a8138092),(322,0x6782fc1740b6),(331,0x62009c03f01d80dc020006),(332,58829375569970),(334,0xbf01fc07602f),(335,0xbf01fc07601f),(336,0xb501fc0d602a),(345,0xfd06e033015a094),(346,0xf906b835417e09f),(347,83571407233048),(349,58829577011220),(354,0xa000f0070011),(366,1671365),(367,14362984647),(370,66526158405652),(372,0x31a042011004800c004),(374,0x32204c0160070020004),(375,0xff07e83e41dc0de),(377,22012264465),(382,0x6f036c18e09a),(388,0x14a02f8168096045),(390,0x1a90360134094044),(391,0x6702b813c097),(395,0x5d0270136097),(403,0x7e03741a80ad),(406,0xb203f80fc055),(410,28454830130),(411,28253503538),(417,0x16101f00f0070020),(418,0x6e0354188093),(422,0x16402a814c048015),(427,0x2700d805c01e00c005c024010),(430,0xdb06a8314174095),(438,0xab016c0ae046),(442,0x5e02b811802c007),(456,0x8003e41d00b7),(464,0x6b03381740b60570278130014),(469,0x7f83e416e0af),(471,0x19c0ae04f01e40aa037),(477,0x33816e0ae053027812c028),(490,0x17e03f81b80b6057),(492,0xce81fc0ae04f),(494,0x62409803d01d8070020004),(497,0x62428004e02600f807603800f007000c004),(509,24764055588),(516,0x312042011004800c004),(520,0x1fe0ef06b82dc14e09f),(536,23891640397),(544,3121521),(554,0x7f03a019c092),(563,3547417),(569,25233924151),(594,0x17e03f81b80bc03b),(610,14966939845),(611,0x31204c0160070020004),(612,0x34803e01e00ec06401a),(613,3416379),(615,0xf806e03581aa0c4),(616,3022942),(617,23690313776),(618,3547457),(619,3416427),(620,12349243429),(621,0x1a809c04c01700b003c01c),(622,3416411),(623,27985068082),(624,0x2600b00500250110070020004),(625,0xbc05702900ec06e019),(626,0x7e83741b60ac),(627,0x31804e0170078020006),(630,3252501),(632,3186967),(634,3252503),(635,0xf906e035c1aa094),(637,0x14001f00f007001d),(638,22817759317),(641,3219787),(642,3186971),(645,0x1fe0ee06f036c19c09f),(647,3137833),(648,3449129),(649,3481897),(650,0xd283b81d005701f00e006e016),(651,14630928474),(652,0x2300290100064028008),(653,0xd003601ae07f01f00e006e032),(654,3449143),(656,3547447),(658,12483444794),(661,11275485224),(668,12819243180),(669,1196138),(670,0x14802b013805c02900f0064020006),(671,25703366706),(674,0x6702fc14e09e),(677,3187019),(682,8120918101),(683,7248502869),(685,0xbc81540a4014),(686,1024121),(688,3449175),(689,2809863),(690,0xf205e02b8154070016),(692,12215009334),(693,0x6e036c17e09f),(698,0x9b03f01740b603e00e0064026),(699,28522168428),(702,24697086062),(704,23958577237),(706,0x6602ec148094),(707,3383659),(710,69826169520169),(711,14228275284),(715,0xd405c02a0130092),(716,0xb201b005a029),(719,27716632626),(720,0xb801f40dc06b),(723,12684951717),(726,3088478),(727,12349407380),(732,0xd705f02e016e093),(734,0x7e83741aa0ac),(740,22012403782),(747,0x1b40b604c01680ae017),(748,0x3f81b40d806b833813c096),(749,0x5b02a0130039),(750,0x7f03701b0076037),(751,0x1ba0da05e02ec154092),(752,0xf905b82a4148088),(754,0xab016c0ae016),(756,0x7c835c1aa092),(758,0x17e03f8178076037),(760,0x17e05d02d80fe05e),(764,0x7f01f80fa06d),(766,0x5c02dc07e017),(768,0xf805b01e0076033),(769,0x17e03f816c0ae03e),(771,0xbf01fc0bc03b),(772,0xa40110052019),(774,0xdf06b02d8130097),(776,14497276050),(778,0x5b02a00f2039),(780,0x27405301e00ec06e01a),(782,0x4e817406a01e00dc06401a),(784,0x26c03e01d80e006e026),(786,0x7f03681ac05f),(788,0x6d03580fe05f),(790,0x15602f016c0ae016),(792,0xaa01540a404d),(794,0x136037815809c03e01c00dc06401e00c0048020006),(796,0xdc06d8328176093),(798,24764047445),(800,0xce05b02b813c036),(802,0x6702b814e09e),(804,0xbf01fc0d603b),(806,0xb201f40d6024),(808,0xda06702b813c05a),(810,0x19d03f815c0a404f),(812,0x27013006201e00e004000c004),(814,8121049124),(816,0xb203f81a807e),(872,12617809977),(873,0xbf02d80fe05e),(874,0x7c836c1aa099),(875,0xd806b831816e099),(876,66525956866098),(877,1941661),(878,0x31004e0170078020006),(879,0x4e02100b804401e009004000c004),(880,0x17e03f81b8076037),(882,3137657),(883,2809977),(884,3383607),(885,8120844338),(886,0x30a042011004800c004),(887,3481957),(888,0xde06e036c176093),(890,0x15405e02e00aa052),(891,3088741),(892,0x8003f419a0cb),(896,0x27407f01e00ec06e01a),(897,0x7c82dc14c096),(898,0xaa016c0aa005),(899,3137879),(900,3088681),(901,3088713),(903,0xbe01f40d603c),(905,3383679),(906,3137913),(907,0x7c83a01b00a9),(908,3416405),(910,59379332825108),(912,3449113),(913,0x15603f815c0aa016),(914,0xbf01fc0b603e),(915,0xbf037c0fe03e),(916,0x5c02dc152096),(917,0xf9074035c1aa0b8),(918,7382859861),(919,3416445),(920,0xfe05d02d80fc03f),(921,68727597400120),(922,25502392379),(923,0x7c82f816e096),(925,0x7e82f817609a),(926,0xce81fc0bc03e),(927,6107619413),(928,69824827285529),(929,0x7f03c817807c038),(930,0x7f03c815c07c038),(931,23624146976),(932,0xbf01fc09e03e),(934,3088705),(935,3449209),(936,3514649),(937,3416421),(938,0xb28110052019),(940,0x2ac05e02b814806e019),(941,0x8003e41b00b7),(942,8120942648),(943,46733807845396),(944,0x5f02e016e0a9),(945,25703464992),(946,12282306710),(947,0x8003fc1bc0cf),(948,0x8003fc1ae0cf),(949,0xbf01fc0ae03e),(950,0xff05e02ec16e09a),(951,0xb0016c0ae020),(952,0xbf01fc0dc03b),(953,0xfd06f036c1aa0ca),(954,0xfe05f82e814e09e),(956,0x7c83a01b00b7),(957,3113085),(958,2892117),(959,2793566),(960,3383639),(961,0xbf01fc0bc037),(962,0xbf01fc0ae037),(963,0xf9074035c170099),(964,0x7f03e81b80d803e),(965,0x8003e41d0099),(966,0x8003e41aa099),(967,0x17e05d02d80fe06e),(968,66526158405700),(969,3481929),(970,3448953),(971,69827109306430),(972,3407993),(973,0xbf01fc0d605e),(975,8120868900),(976,0x1fc0f906c81f80ac054),(977,0x1d00b805b82c0152088),(978,0xda06a015c0a8053),(980,8389599292),(982,0x10007c835416e099),(984,8389484629),(985,25502392427),(988,8121057365),(989,23891640405),(990,3481969),(991,8523702366),(992,0x30804c0160070020004),(993,0xaa016c0aa044),(994,23891632213),(995,0x11801c006402c014),(997,12349374525),(998,23623090201),(999,1810629),(1000,0xab81fc0ae037),(1001,0x14001c00dc06001f),(1003,2892119),(1004,0x5f02ec15a094),(1005,14227972180),(1006,0x28007f01e00ec070019),(1007,0x14001f00e005a025),(1008,0x16007f83b817c020),(1009,0xbf01fc0b603b),(1012,66527701696548),(1013,2883609),(1014,0x6e0354128045),(1015,15906226347),(1017,11678343333),(1018,2883613),(1019,3022873),(1022,0x8003e41d00a9),(1023,0xf905b82a414c096),(1025,23623065687),(1026,0x15a02d815409401a),(1027,0x15406d03580aa044),(1028,23891632164),(1030,24696963113),(1032,0x2800d405402600a803c),(1033,0x2ac05b02b814806e019),(1034,27649622048),(1035,0x5e02b814806e019),(1036,0xd705f02e016e099),(1037,0x14003c80f8078029),(1038,0x12801c00a404c008),(1039,0xaa01540a4043),(1040,25300811808),(1041,8120942617),(1042,0xd0816c086032),(1043,0x7902a8148070014),(1044,3137847),(1045,0xbf01fc0b6037),(1046,3137630),(1047,0xde06c035c16e099),(1048,2891897),(1050,22817710100),(1051,0x1f00d505e02d81500a4),(1052,0x6a82f0170093),(1053,0x8003e41ae099),(1054,0x1b00d505c0280132088),(1055,0xde06b835416e099),(1056,0x6a82f0148093),(1057,3449161),(1058,8389599288),(1059,3416189),(1060,3121505),(1061,0x17c06a82e013207d),(1063,3137905),(1064,1941701),(1065,23623090205),(1066,3407966),(1068,2686983),(1069,0xfc05b01fc0f803f),(1070,0x12801c00a4048011),(1071,12819095700),(1072,0xbe05e02ec15c0ac),(1074,8389509228),(1075,0x1bc0d705b829c13c096),(1076,23892369573),(1077,3514721),(1078,0x15603f816c0ae016),(1079,991257),(1080,0xfe06b03500fc053),(1081,0x6e036c19409f),(1082,0x2b405e02d814807601d),(1085,0xfd06d83601aa094),(1086,0xdc06b8354132094),(1087,0x22c05600f006002e015),(1088,1663173),(1089,0x14001f00e0060019),(1090,0x14001f00c0052019),(1092,0x30806d0260070020004),(1093,0xbf01fc0d603e),(1096,0x3e41ac0bb05b8298130095),(1097,0x15a02f016c0aa01a),(1098,0xff06b82dc14c09f),(1099,0x5b026c130097),(1100,0x7f835c19e0be),(1103,0x7682f017609a),(1104,66527701696560),(1105,25233924137),(1106,16980213949),(1107,0x2f807f03e817c09802e016004000c004),(1108,0x6a82f0170099),(1109,0x5b8290132094),(1111,0x6e036c18a09a),(1112,0x6e036c14209c),(1113,25569148978),(1114,0x5502280b004401c009004000c004),(1115,68726725263385),(1116,3514393),(1117,1024025),(1118,6308946005),(1119,0x1b00b804e0264128088),(1120,0xce0570278130018),(1121,2695489),(1122,66527634686008),(1123,0x7902d815c070032),(1124,0x13603f80dc052023),(1125,0x7e82ec148094),(1128,23623090207),(1129,25636626511),(1131,0x14001f00e006001d),(1132,0x7c83601700a9),(1133,0xee074031815e0a9),(1134,0xce81fc0ae037),(1135,12617973797),(1136,2629657),(1137,0x6b026c130097),(1138,0x2fe07f01e00ec06e01a),(1139,16711876777),(1140,13691756731),(1142,0xb501b80d604a),(1143,0x7e82f81760aa),(1144,0xba05b01f407a036),(1145,0x6e03601aa099),(1146,0xd082e00fa06b),(1147,25636626463),(1150,0xb201b004e023),(1151,66527701696553),(1152,8121057321),(1153,27985281092),(1154,0x7e83b01b80bb),(1156,0x6a82a4148099),(1157,0x3e41ae0b80500264128088),(1158,0x6b82dc14c099),(1159,0xff05d82e016e0a6),(1160,23623360603),(1161,0x5581fc0fc06b03500f8016),(1162,0xfc06702b813c07c),(1163,0x1bc0db06502e813c092),(1164,0x6f036c19c09a),(1165,0x7f837817c0af),(1167,0xce05d02b813c03a),(1168,0x17e03f81b80bc037),(1169,0xf905b82a014c093),(1170,0xb604f026012e095),(1171,0xbc03e016c036),(1172,0x8003f415a094),(1173,3407904),(1174,0xfc06e82f41740ac),(1175,0xfc06e82f41740a5),(1176,0x76835419a094),(1178,0x1dc0de06b833815c09e),(1179,0x6b8354188099),(1182,0x1ac0b604e02580b805801e00e004000c004),(1183,0x8003fc17c0af),(1184,7181344809),(1185,0xa000f8052019),(1186,14362189910),(1187,0x8003fc16e0af),(1188,0x8003f41d80d5),(1189,83571004751929),(1190,0x5b02600f2039),(1191,0x7902d8154070014),(1192,0x7f02f015c07c020),(1197,0xd606702b813c056),(1198,0x6b831c15c09e),(1199,12752183465),(1201,0xfe06702b813c07e),(1202,0xfe04c01f80f205e),(1203,0x5b82a4148094),(1204,0x7f835c16e0af),(1206,0xfc06b03500f8053),(1207,0xbc05c02b4152094),(1208,0xfd06b8354152099),(1209,0x6e035c1aa099),(1211,9798934639),(1215,0x7e01f00f2024),(1217,0xfe07c03580f005f),(1218,0xfe07e03580f805f),(1220,0xd606a02e80a603a),(1221,0xb203f00f8044),(1222,0x5d0278136095),(1223,0x7f033c17e0ba),(1224,0xd880f8052019),(1225,2064493),(1228,0x7f03f01a807e),(1230,0x5e02a4132094),(1231,0xf805d0110074038),(1232,0x5d01fc0d403f),(1234,8523702357),(1235,0x6f82e8136095),(1237,0x1a80ba05b01fc0a803f),(1238,0x17e06b02e80fe06a),(1239,0xfc05d02d80f803f),(1241,0xba05b01fc07e03a),(1242,0xff07e03e01dc0be),(1243,0x5d82e015a0a9),(1245,0x5e02dc1520a4),(1247,1269911),(1248,0x7c82dc150094),(1251,0xfe07c02d80f003f),(1253,0xfc04c01f00f205e),(1255,0x7f02d807e03b),(1257,0x5e02ec15809a),(1260,0xf806702b813c078),(1261,69826169618494),(1263,12282175639),(1264,0xd405402600bc054),(1265,0x2fc0d405d01fc0dc054),(1266,92369178271801),(1267,0xf906702dc15c09e),(1268,11476992165),(1269,2883601),(1270,0xa000f8070011),(1273,0x2280550298070030015),(1278,0x10007f83b816e0af),(1283,0x5f02ec15c09a),(1286,0x5e02dc15a0a9),(1289,0x6602f415809b),(1290,0x5b01e40d4039),(1291,0x7e82dc15a0a9),(1292,10201415713),(1294,0xb202940fa06b),(1295,69825297309755),(1296,0x7f03500fc045),(1298,0xb801b80d6029),(1299,0xf9074035c152099),(1300,0x7c83a01b0099),(1302,0x5e02e0132093),(1303,7382851669),(1304,0xb801b80d802f),(1305,0x5d01b80aa03a),(1306,0x7c83a01ae099),(1310,0x5f02ec13e09a),(1312,0xfe06a02a00a803e),(1313,0x634084037019808800c004),(1315,0x1f20d706702dc13c099),(1316,12214706230),(1317,92369178148958),(1318,0xb002600d405e),(1319,0x3a019c0b805702a413c088),(1320,0x17005d02a00dc03a),(1321,14899929234),(1322,3407897),(1323,0x1a80bc05d82a8130095),(1326,0x6a01fc0de054),(1327,0xf907482dc150093)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2475463,get4 yy_s2475463 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2475463 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b2a063c4111129 0x1435680150f62 0xa200ac01b0d8a 0x111425c8767005a) (w 0x1400a813505de 0x1aac07d88ec8037 0x2462070c72d0053 0x12d400d81390ece)) (q (w 0x6e09a80150972 0xb409a8099096d 0x6343514099800a 0x24b40ac40fb9312) (w 0xca44c683a3064e 0x6c09a82df05fa 0x3f60028015024a 0x41600381070605))) (q (q (w 0x14092841501b1 0xe8c4c681051382 0x3660028125074a 0x1c48c8105122d) (w 0xc040b983bc820b 0xc9c49681050666 0xac425580fd01b2 0x4d40b781250132)) (q (w 0x1400a802d0036 0x4d43b3810481b3 0x540028125005a 0x364004893481fb) (w 0x4d404c80fd0956 0x1400a8125005a 0xb6032850a8013 0x1aba04cc009026a)))) (q (q (q (w 0x28bc36340d990ca 0x3f64c9816904e2 0x3f607e80ed1231 0x49409a80d901f6) (w 0x264222800900ca 0x1400a801b1326 0x246409b873681f7 0x4d400a800900ca)) (q (w 0x26604c84ab01f6 0x38207dc4150ff9 0xbd42588993088a 0x12d409c801b0752) (w 0x1400481350132 0x36407e8a328133 0x264c2228065024a 0x4d4004802d0036))) (q (q (w 0xb40628005002a 0x4d400480990192 0x26003853a800b 0x5618786450775) (w 0x83200dc2270ce1 0x23b2016c12b0252 0xd044094099888e 0x9e05d8026818b)) (q (w 0x23c43881431215 0x1ac41aa834f07ea 0x3aa05dc5730ab2 0x284125838b023e) (w 0x77c14588848193 0xcec19c86b281b3 0x3f618e83b881c3 0x4161f4800507d9))))) (q (q (q (q (w 0x26ac5204107827e 0x213c3b841138d62 0x47e16c88068233 0x1a5a092c4150901) (w 0x10e4444412989c6 0xd841da82dc8257 0xe041be813f124a 0x4de1c288e6826b)) (q (w 0x1d209ec3c50d1d 0x217a08ec11d0262 0x1f34335413186b6 0x53e07087a48287) (w 0x1aca0b1c2910d1d 0x273c4d941698bae 0x384353416f8e62 0x23c434a40e1829e))) (q (q (w 0x21c400280e0829f 0x1a5c3b1825082eb 0x29c1638002830b 0x23241788609012a) (w 0x1c8428e884301aa 0x452001c02f029a 0x41a04ac7851052 0xe941d383790656)) (q (w 0x21c2cb40a78e52 0x9bc1ee41078b5e 0x6763d986bc822b 0xf0434b80050d1d) (w 0xc8417f41a78796 0x403f88051126 0x193c002865e8003 0xb640bb86c080ff)))) (q (q (q (w 0x10ec06882c08357 0x196402a87c104da 0xa343a4829f053a 0x6c60618764835f) (w 0x16544a1849d1019 0x18242a4884309aa 0x27c05f41b982fa 0x2fe1c2824b0192)) (q (w 0x6fe16c87550f89 0x15bc30489110d0d 0xd3c2ac87190f26 0x21520e5c33b05b2) (w 0xd3c33a8719078a 0xcec41d82d90396 0x7ac34a41cb81f6 0x1b020ecc5750d46))) (q (q (w 0xd8a0efc2d90f86 0xc6427b421f8f9e 0xb640dc425386c6 0x9c6529895a84ab) (w 0xa2e4f380250265 0xa7605687d10e45 0x184214fc3c1102d 0x17a413e42b1800e)) (q (w 0xac423e827d800e 0x9f420a8596858f 0x17a41588389058e 0x1ef4406427d800e) (w 0x25dc24f85d10563 0x144b183cb058f 0x9f44ad873f0a2e 0x1c16342df800e)))))) (q (q (q (q (q (w 0x9f4003828a858f 0x256c1e582c68517 0x5c414542c784fa 0x1c16f858f1182) (w 0x19441e0817c8517 0xa2c1638963000a 0x2302145c27d12b6 0x9342b08641018a)) (q (w 0x116452785950486 0x1422284270ca2 0x105422a84130a76 0x94322828b0a56) (w 0x1c13e895b0056 0x9f423589d884fb 0xb1e00a85688517 0x9c61df83cb04e1))) (q (q (w 0x1e0c25181950ad1 0x1c4c003830f0c8a 0xa2c00382710b52 0x10c13c8860832b) (w 0xa1c0038a070212 0x9c60ca8963000a 0x5c4138801503ad 0x9f41d789d8802b)) (q (w 0x75e0b88007058e 0x1904062861112b5 0x7f44dd88c106b2 0x16f40ae82811212) (w 0x75c2c780050ca2 0x258c23585a90f02 0x9f44ec8007032a 0xe843a38a52818b)))) (q (q (q (w 0x23c460889f029a 0x93c08489091376 0x10c0ae82810566 0x75c2c78005008e) (w 0x258c23585b310d6 0x9f44ec8007032a 0x9bc2704109818a 0x1f7c31082bf11fa)) (q (w 0x23041118641029a 0x149448481871376 0x197413f830702aa 0x243f786db0886) (w 0x2c3228499084a 0x140b88069004a 0x1d4c0eb858f002a 0x13542d486e90b56))) (q (q (w 0x6544b1846b0b6a 0x31413e89d9000e 0x67a005c10900ee 0x5613e89d9002a) (w 0x91c04f811b01c5 0x2c13580151182 0x75c2c78025061e 0x1c23585b509aa)) (q (w 0x2452003c27d13b2 0x1cbc2448007086e 0x9f44ec846b0b56 0x2762003c007122a) (w 0x1c0e2827d0466 0x5621a84888017 0x9f44ec800b11fd 0x1c0e28009084e))))) (q (q (q (q (w 0x261408494800f 0x13f2005c7c50d21 0x1b0a012c3ef0efa 0x17413e40698e7e) (w 0x25c03bc06100be 0x31613d824b03f2 0x177c0d681730091 0x9ec24a8497063a)) (q (w 0x46e02181728213 0x12444f80891251 0x125424b831d0236 0xeb40cb411b84f6) (w 0x46c084800502e7 0x5a084c27b092e 0x5e1af83610636 0x174c08dc86b1005))) (q (q (w 0x27a452b41878c06 0x85c3b281f703f2 0x1aa414e868f047e 0x205a0cac1870cda) (w 0x19bc35e86910682 0x7161a0839a833f 0x173426e858d0cfe 0x34c076819f0152)) (q (w 0x564124823f008e 0x1a3a0ebc09d03f2 0x61c33686a9053a 0x7e40ca8890830f) (w 0x18940eb8187047e 0x2243ec8158830f 0x65603b827b0e76 0x1bc431c84c50689)))) (q (q (q (w 0x42425c819702e6 0x205c34b417380ee 0x75e04e81f9047e 0x15c411f82150de9) (w 0x1ac440b83f10d2e 0x19d41a0814d03ae 0x65414381870d86 0x189403b80c504f6)) (q (w 0x61e08484b902e6 0x18940a1873d0ad9 0x61c0ca82870d76 0x5cc08484b9018a) (w 0x19c04585d8830f 0x27044f482b904ce 0x21041c28137056a 0x42425c827b013a))) (q (q (w 0x4260ca807702e6 0x11c02183b90565 0x10e0b9827b02b2 0x11c0d683b91209) (w 0x28c04d826713a6 0x31413d81090086 0x10e0c3807702e6 0xd8a03bc0670571)) (q (w 0xcc425a409b85ba 0x1a062c2850966 0x7242514109855e 0x1c1c4364187893e) (w 0xcec37541958c06 0x75e11e88188393 0x174030805f000d 0x17e32e86bc80bb))))))) (q (q (q (q (q (q (w 0x18633a84470cdd 0x24fc10bc3e7000d 0x1a138c769096a 0xae213cc2ab0552) (w 0x9f613382610272 0x2213fc33b0355 0x1641964009836a 0x6d633a87eb0ae2)) (q (w 0x288405d86ef0659 0x92c51a84150066 0x1a05dc34b036a 0xf7c1bb81cd11b6) (w 0x19403b41b587b6 0x736424880280ef 0x289a142c3430fd5 0x464406428b882a))) (q (q (w 0xa7621284208233 0x20ec14389430cd1 0x200c35342ab84e2 0xaae00286a90556) (w 0x181a159c0050771 0x3f424a42b5905a 0x89c14240fd892e 0x134c3f54285829a)) (q (w 0x19e432486808573 0x6e60dc8678858f 0x1af216fc24903f1 0x12c2170c6911056) (w 0x172173c4b30282 0x4a433a408d811a 0xd0436141298d4a 0xd0434743018d76)))) (q (q (q (w 0x24941b1430f8d1a 0xdf41c08135027e 0x19a419d866c826b 0x19fc19d867a827f) (w 0xc7e1c7875a862b 0x1a9a191c3850269 0xbe449e43279076 0x15043a4853c85f3)) (q (w 0x1f5c3ac43298b9a 0x934092432d87e6 0x16421383fe8687 0x149a1acc6d30b9e) (w 0x186411380ad0a2a 0x1e8409486750d2e 0x140b783590d4a 0x19bc04a869086b3))) (q (q (w 0xd64364869f0d6a 0x126413581fb02aa 0xb341a588510436 0x238c23d847701da) (w 0x263c1df88af0716 0x21cc0828331000a 0x22041d1812109ee 0xeb40b9835d10f6)) (q (w 0x4861a2805c812b 0x93a04ac095075a 0x19e2022c0450db6 0x1a7c34c8667037e) (w 0x1a2c52e85dc82e7 0x6fc34343318d62 0x23620dfc6c90cea 0x15ac3ba43458486))))) (q (q (q (q (w 0x1439b870306b3 0x1054053871686b7 0x8fc1ad81070116 0x1ac2053c005032e) (w 0x2c4084107837e 0x16428e84d503c6 0x41c36985cf0baa 0x239c0b985af0446)) (q (w 0xc0c023815904d6 0xefc306832b06f2 0x22c04383a7074a 0x140538197014a) (w 0x1a02005c09500ba 0x44c15b8255134a 0x254043c197020e 0x25402e80a7000a))) (q (q (w 0x6fe42185c88117 0x6fc299814d0581 0x297401441bf856e 0x1ac2014c1bf0fb6) (w 0x5bc01480bb8176 0xb7c0c5826b03ba 0xbd404482e3081e 0x6d41d183a50706)) (q (w 0x1740538031071e 0x10540058005032e 0x25404588e70492 0xa644589ac8017) (w 0x1a5c0f58a210531 0x22636486a502ea 0x22e34f858d0cf1 0x1a62053c9a50d15)))) (q (q (q (w 0x1ac05381eb134a 0x5bc29f802880d7 0x65c044806b014f 0xcc20dac095000a) (w 0x1f1435a41bf8fb6 0x173c02c81bf0672 0x2240da89890052 0x254002819702de)) (q (w 0x9ac077861c8053 0x10e40ab849905d2 0xfe41fe84250876 0x194c313833d067e) (w 0x3aa044c69f0bee 0x2241a9808f1162 0x1c64265824b008a 0x146c226844f0ea6))) (q (q (w 0x1ac112811905b2 0x1a7c34886810d56 0x65c0b783890d92 0xa41458033000a) (w 0x1a1a044c00b012a 0x109c44580eb846e 0x15ec3a987130b26 0xcc434c40ef82de)) (q (w 0x3be07787c50fb6 0x2c014828b0112 0xa60028095032e 0x2e410d83590439) (w 0x65c122800500ba 0xa40058095000a 0xa64d286b48017 0x140148339014d)))))) (q (q (q (q (q (w 0xa04516805c8113 0x29e125800b09ca 0x174c43580ef1499 0x165a05cc1070da6) (w 0x2e411f816d1246 0xefc1ef83db000e 0x2540538005032e 0x28c4c789188173)) (q (w 0x8fc4e085970b72 0x2540538005032e 0x29c04340ef8172 0x2540778087800a) (w 0x41c035808881df 0x21a035c0050226 0xe3c3bc4087812a 0x29c04a80ef010e))) (q (q (w 0x8fc52f8596810f 0x11f423b80088113 0x225c17e40098502 0x2e4004837f06fa) (w 0x65c043808900d6 0x2c27280a7000a 0x1394140825f012a 0x12ec3fe40098016)) (q (w 0x2362035c4150017 0x1a32043c38b049a 0x20e402e4089834e 0x24002806a812b) (w 0x6c42dc8596814f 0x16e401540b9847e 0xac0a08a468057 0xe2441786d705d6)))) (q (q (q (w 0x12e423f402b848a 0x44e1c5848481df 0x4ca08cc09f1155 0x172099c033017e) (w 0x53433941978b72 0x6d62208462834f 0xa7a0dfc85b0d9d 0xf0435c41dd8682)) (q (w 0x1ec02e424d8d82 0x25e04b805c80f7 0x17207fc0ff00b9 0x3fc51e405d813a) (w 0x3fe25c84b2813b 0x235c02a812b046d 0x512095c1e70fa6 0xa4c250414587a2))) (q (q (w 0x14c17f4255889e 0xe6c1cc800101ee 0xe64164842f0676 0x6943e0854b0a0a) (w 0xd3c244830b0c86 0xcec1a8848d0222 0xa1c3f040018bce 0x3de2c087c480a7)) (q (w 0x85439784dd0001 0x61f785710ade 0x1a6c0a683d91029 0xf3c04381370cce) (w 0xac1ec869a84bf 0x199c38989210d12 0xf3c528817d0b22 0x97e12f8679089a))))) (q (q (q (q (w 0x1d2149c0870265 0x39c064883d017a 0x21c1c5809f0066 0x14e43d14075847e) (w 0x6cc2d3841512be 0x1d401881f903f6 0xca203ac05d047e 0x14ca05ec05b093a)) (q (w 0x1d044a1825f0006 0x8ac2f3861702de 0x1d4001c6a50d12 0x79c21b82b881cf) (w 0x199c07384b90d46 0x140ee869c81cf 0x15b438985f083bb 0x774352805b0796))) (q (q (w 0x19e447383850d36 0x199c03a868901ce 0x1a6c0ee800281cf 0x120c09283850cf2) (w 0x199c03a868901ce 0x354104881c8007 0x15e4390851109aa 0x79c01787eb0ae2)) (q (w 0x1a24333814d0cf2 0xc124822300ea 0x2001c0750526 0x12ec002869d0782) (w 0x600186990d46 0x1a9402d88dd0ad9 0x1e2c34d80010972 0x222c34f4001946a)))) (q (q (q (w 0x5bc3f5856d0e26 0x80424084b90d4a 0x19e202dc0010cce 0x8040b789430492) (w 0x199c3f5857909aa 0x12e407d817280eb 0xc000805b00ea 0xc02b86988003)) (q (w 0x22a000c0010d46 0x61488001082a 0x1a742ab84270d3d 0x1a6400086a5000a) (w 0x3dc34d40018006 0xc34c876900b7 0xabc138805a80eb 0x251c34f8075123e))) (q (q (w 0x1a2400186990972 0x15c351405b8002 0x16e001869900b6 0x1a6434d83cb1179) (w 0x1d602d86a50006 0x1d401581b90ccd 0x16c35280010d12 0x6c4001869905b2)) (q (w 0x6000868900ea 0x11bc25183c50d7d 0x17042dd874f0e26 0x7ac11686d88007) (w 0xe2c06488be80b7 0x15142094075813e 0x32612581128117 0x22a2073c3e5042d)))))))) (q (q (q (q (q (q (q (w 0x2ac1b840f7847a 0x1b1a055c34107ae 0xaa407341258542 0x139a0b9c4b10966) (w 0x15ba0dcc3d307ae 0x1744e041dd908e 0x170c3de80ea8413 0x1b2400486cf0f66)) (q (w 0x244c980a7000a 0x1d61258074842f 0x79c115c1b50911 0x1d443581a8845b) (w 0x155c11b86af0b36 0x264c019822d0d82 0x21ac3f58662845b 0x1dec33d85c500ea))) (q (q (w 0xcc116868500ae 0x1eca12fc415045b 0xc9c33441b5836a 0x15c36a86aa8533) (w 0xfbc0a280bc853f 0x1cbc435829f00c2 0x194c31384890b8a 0x14364844f0d02)) (q (w 0x97c36384151326 0x2f612f8217088e 0xbc4421859501d5 0x19d409a802f05c6) (w 0xe143438033017e 0x5f434340bf884e 0x79c15c41458782 0x1ac403a8675042f)))) (q (q (q (w 0x2f400486c30aae 0x109c20a86870066 0x12e418f425f8d92 0x12e44fe80e70412) (w 0x105405e844505de 0x21ac26a82aa853f 0x19ec11b859b0b3a 0x2f425c873f0fb6)) (q (w 0x250435442a1882a 0x155a154c6bd0cfe 0xa8435a86a7084e 0xa7c3d684150552) (w 0xbbc00489fd01ce 0x111412f80bd0972 0x12e402180c4853f 0x12e417382ef020a))) (q (q (w 0x2f4222825f018b 0x100c1c042a1853e 0x118a155c47d124a 0x21ac12c8a4d0836) (w 0x14d429b84cb0f7a 0x19ea157c2bd0a62 0x79c22b83150e3a 0x24a40ac826b055e)) (q (w 0x2423e82ab026a 0x176c0008287077e 0xb9c20184151076 0xa8425c8173053e) (w 0x111412f80ff05de 0xaec5254159817a 0x20ec4f084b91076 0x5f409f42ab8972))))) (q (q (q (q (w 0x16bc02e82ab062a 0x20ec1df800902b2 0xbbc15084b9082a 0x4fe05e844504be) (w 0x56633f817d0cd9 0xa660be85570531 0x109c14c80250cf5 0x4d441d83671496)) (q (w 0x4fc04785af08fa 0x105441d83bf02b2 0x12e414f84030012 0x111412f82ef0542) (w 0x155c3454135817a 0x56409a81eb1492 0x2441d84030646 0x420a829f077e))) (q (q (w 0xbbc15084b902e6 0x4d605e844504be 0x111c35e83c50569 0x10c00081350012) (w 0x111c35e40bd817a 0x6c44a18680826b 0x10c0f489a1135a 0x15b42bc871309aa)) (q (w 0x18450c83c507e2 0x2409a84470936 0xac41682e0827f 0x4d409f83c5088e) (w 0x1cfc35a413f8012 0x4d42238a5d027e 0x2f4064813f8012 0x250c09b86808193)))) (q (q (q (w 0x17543a084d50d6a 0x566170869100e6 0x4d41e284471495 0x14e209ac0090192) (w 0x5ce0c5821902ba 0x90c0b580310312 0x3240308159026a 0x126c05e8009027e)) (q (w 0x126c03580c9888e 0x4fe4708942826b 0x4d4340839100e6 0x32424d80bd0976) (w 0x18624d8061088e 0x324039c0570d8d 0x2f451440c9888e 0x1840648a5d0716))) (q (q (w 0xbbc1df8a4c80c3 0x32603086c9088a 0x21ac064877b0d8d 0x32629885370e5e) (w 0xa1c07f88bb0d8d 0x1a040f380c9110a 0x18436484450492 0x22a064c24b0cde)) (q (w 0x3fc173876906ee 0x22e07784b905de 0x92404580bf020d 0x18405e8445047e) (w 0x1b3a045c24b0192 0x324030867504ee 0x8b205fc08b0496 0x92405f80050116)))))) (q (q (q (q (q (w 0x2fe24481a88117 0x1c6410a856f0b82 0x1cac03080ba8193 0x7ea05dc0bd0116) (w 0x77c1a8808f143a 0x2952064c0c904fe 0x324357866911ea 0x32403986aa8193)) (q (w 0x2ec00284b91326 0x22c39587870902 0x170c05f4073817a 0x1cc2c186ef10d6) (w 0x120405d84b91326 0x1ce05e808b0f0e 0x2662045c05d0b5d 0x2403440bb80c2))) (q (q (w 0x1cc35d86b10176 0x90c0b9406980c2 0xcb205dc5e102d6 0x2fe35d83010c4a) (w 0x53405d8697014e 0x2f404380310cea 0x326034806100e6 0x1b3c3de85f908c5)) (q (w 0x2fc06a800909fe 0x1aec0a6802f015a 0x8940f3807300c2 0x2fc03a8674817f) (w 0x1a1c01980690d2e 0x44a05fc0610192 0x51436140ef848a 0x19d41c884bb0012)))) (q (q (q (w 0x1a406480bf01de 0x1cc03080bd0d76 0x264c14380fe80d3 0x166c29b8237110a) (w 0x2fe22281e71172 0x3bc01880bb0411 0xcbc20940c9817a 0x50424080070426)) (q (w 0xbbc07f84b9055a 0x41e21481b481ff 0x1ef41cc8419046d 0x200c2b7857309ba) (w 0x41c35c86c1049a 0x7343d9410783ce 0x41c33e867f0d0a 0x1aac0c686c6820f))) (q (q (w 0x3743ff4107820e 0xd140b580bb071e 0x1a4002810681bb 0x32406e806102ea) (w 0x111407f80bd00e6 0x19aa064c069017a 0x8dc3f5867d010e 0x170c2e287bd10d6)) (q (w 0x1ad435c84290f66 0x9ac124809481bb 0x21ac02940958e1e 0x2542e085c50a2a) (w 0x89c05f814d0cfe 0x1af4149866d02d2 0xc3c06e83410d82 0x314002806102ea))))) (q (q (q (q (w 0x2f403980690192 0x29543364053888a 0x171443588030e5e 0x1ecc0cf4061800a) (w 0x32400280610782 0x25433f40ff80d2 0x3fc35e866d017e 0x186034800500c2)) (q (w 0x93433981a70659 0x92408340958d2a 0x254030838f090a 0x1cc22280bd018a) (w 0x14c03480050192 0x2560ee880280c3 0x254149818d0d51 0x14064805300c2))) (q (q (w 0x1cfc357409580d2 0x254360824b0226 0x324062800500c2 0x111405e807300d2) (w 0x3740c686a680c3 0x31402980610d72 0x111403980690192 0x1b24030ca2f00a7)) (q (w 0x10c099812880d3 0x19d204ac6bb0c4a 0x10c51a816f027e 0x203204ac687012a) (w 0x3bc05ec6750fee 0x1a5a04ac687012a 0x19d40a6832d0176 0x21c01886bb0c4a)))) (q (q (q (w 0x2f204ac095026e 0xc0409b8687146a 0x2560048053012a 0x1a1c02980750179) (w 0x1ac404a84150066 0x2543d986ce812b 0x1aa05ec0690d92 0x1a404a406b890e)) (q (w 0x1a1a034c06b0d9e 0x1b240298069144a 0x1a605e85c30f7a 0x98415282a3000d) (w 0x53411880d480d7 0xce0198074812b 0x1d6087811101ad 0x234205ec1f10b3d))) (q (q (w 0x242433a40bf878e 0x197407581550fd6 0x16c43de86c9084e 0x1b3423585b310d6) (w 0x11ac2d587530cc2 0xf0c1f740c58d9a 0x37616584de8193 0x3ae31585fb0dbd)) (q (w 0x9ac236874d0589 0x1c2442e40ef83fa 0x8cc07740ff88da 0x41e13582c481df) (w 0x81414881c900fd 0x7dc11e863f13da 0x18dc04f8647020e 0x1d4426a817b01ae))))))) (q (q (q (q (q (q (w 0x16c42d985b50a26 0x1c4036806f08d6 0x3be11980ef011e 0x191c029863d08c1) (w 0x12c26d8071013e 0x13c01c804d006a 0x41e0778657006e 0x43e038842708bd)) (q (w 0x1bc2ca87210a31 0x41c31b808f00da 0x136c029810e80db 0xe402680350096) (w 0x1b4083c037009e 0x41a036c0ef0cae 0x9ac16285350f7a 0x1b40fd81fd0446))) (q (q (w 0x1172036c0ef0cae 0x1c4029842707f6 0x12c26d806d02aa 0x13c01c804d006a) (w 0xcec2ad4035806e 0x8cc07f403788d6 0xd432b806d02aa 0x1c421b822a806b)) (q (w 0x12e41889ea8073 0x1361e083cb00fd 0xe432d84b90ff9 0x12c32b84150cbe) (w 0x18fa01cc0350c76 0x192c01887410176 0x105404381370c6e 0xd431d804b0cae)))) (q (q (q (w 0x1344a8404f8072 0x230c161404d80de 0x18dc16c822705e6 0x192c0d8828b0c7e) (w 0x10c321828d009a 0x1c4037804f0c8e 0xd431d804b0cae 0x195c20a800b0072)) (q (w 0x126c01a863b0096 0x1ac13e400b8072 0x290a01ac06300ca 0x1c2c42c403983da) (w 0x1cc432404b88d6 0x186a026c62f086e 0x5f4012860f026e 0x13425c8633078a))) (q (q (w 0x20ac287881c809f 0xa2c309860f044a 0x74027860b0056 0x13425c86330042) (w 0x89c0d886128043 0x119c04a80d50c1e 0x182c0a688590a92 0x188a00ec01d003e)) (q (w 0x20ec02680210012 0x158c1b7401d803a 0x1431183410782 0x7430f801f0046) (w 0x8c1e583748043 0x187c0108633003e 0x12c315401d803a 0x21426f401d803a))))) (q (q (q (q (w 0x78c09683250c6a 0x7ac37085ed0536 0x1a8200fc00b003a 0x2c3e040218c02) (w 0x12e00584c68047 0xbb201dc00b0075 0x7402a404d8016 0x2c273404f8016)) (q (w 0x2c36e4055803a 0x743764065803a 0x1b600e82e880d7 0x18d2037c01d0811) (w 0x42038c01d0016 0x3d2008c01d0016 0xa5a039c01d0016 0x229a03fc00b003a))) (q (q (w 0x196206ac00b003a 0xd5a077c01d0016 0x2c0fa40f58016 0x7408040ff803a) (w 0x741f141018016 0x7400588b4820f 0x2c00e81ae821f 0x45600581148227)) (q (w 0x4a6005801d0255 0x4ae005801d05f1 0x4b600e800b0371 0xe2005c00b01d5) (w 0x13c011401d803a 0x3ae03580228073 0x52c0a380f90045 0xf0400286be8047)))) (q (q (q (w 0x1b1207cc6b71306 0x36c1b14135888e 0x14c09a40db81be 0x4d6477869c81bf) (w 0x118c09fc14701dd 0x5062ca857107e6 0x51634387e30cf1 0x192084c2ad0211)) (q (w 0x1dcc35f41598a06 0x11620b4c3bf078a 0x1741b0417389a2 0x5f6123896e82f7) (w 0x62604f85bd0922 0x3fe0a5814701fd 0x11620c5c26507d5 0x63c095418d8fee))) (q (q (w 0x2dc06b41918322 0x2560a68231012a 0x19e03380630209 0x2de35e80530b41) (w 0x44a06bc4870355 0x24c48187130872 0x1fac3af856f0ada 0x12e4034814d05b2)) (q (w 0x10c00085f301f6 0x19b2049c0d70d82 0x1dfa06bc0930686 0x12e414588070c4a) (w 0x24c33682d901ae 0x1cbc0ce40938356 0x21c336814d1256 0xad206bc0930d52)))))) (q (q (q (q (q (w 0x12e400080690c4a 0x3ec06b86c10086 0x24e04986a9026e 0x35e4a181330cd9) (w 0x20e21b8083016d 0x27a413380970145 0x3f205bc1f903ee 0x35a07ec4950db6)) (q (w 0x1354104868f0512 0x109c0f3845b0b3a 0x19fc02980430002 0x20c36086bd0126) (w 0x1afa041c0930552 0x1a3a049c08308d6 0x18a4354866d107e 0x15206bc3c5077e))) (q (q (w 0x277c10e410589ea 0x2520cec2410227 0x25601780d9020a 0xf0403480050105) (w 0x18436340d98796 0x21c01940618d5e 0x6a2030c0610067 0x264c2bb80610ae6)) (q (w 0x1f407a406180a6 0x3d627e86ae810f 0xbec17b818f01d5 0x167c20f842103e2) (w 0x64c14e40eb8b0e 0xec25c806d092a 0xb54048868100d2 0x1c14406882b059e)))) (q (q (q (w 0x1ef4389834f06a2 0x9b4137821509ae 0x15bc2b9856d04d6 0xcec3f582850ae2) (w 0xe0a048c0530512 0x424082c2eb0186 0xeac07380b9031f 0x31e06380068173)) (q (w 0x12da0c9c45108a6 0x39a0c7c193031e 0x11042be40e792d2 0x8320c9c0530ef6) (w 0x25c2d7407d80fa 0xa3c01682be833f 0x16d426a85a90dd2 0x15c0048694805b))) (q (q (w 0x4f401241a78d16 0x12e434b81a70d1e 0x9634580570d2a 0x1a3439f80090105) (w 0xe2434580570d2a 0x9612580250906 0x5dc34a413d8f1a 0x23cc1b18189059a)) (q (w 0x9404f813d0716 0x1a2a012c0250266 0x14c3488137145e 0x12e40c286888267) (w 0x1a3404480fb0086 0x64c34a814d0266 0x85a099c0250cca 0x19dc01286651492))))) (q (q (q (q (w 0x4ce49380258266 0x4de01287950d25 0x4dc2b888030d19 0x4ca09bc0050d1e) (w 0x4ce1c380890b5a 0x1a4c099886f0cc9 0x112c0324133804a 0x137c0f980ea827b)) (q (w 0xb4c00e859e81d7 0x626411866c830b 0x69e47e81ed0415 0x1cbc11a884b0cd9) (w 0x1afc111846b0b56 0x7fc1a641a98106 0xb641a78355011e 0x1cbc246822304d6))) (q (q (w 0x11ac2d587530e32 0x20c35f81a90d52 0x20c23686be8353 0x1afa0d7c1a90357) (w 0x9a20dac0830e86 0x203433f41b9937e 0x1114228810912be 0x17a0e4c5b10f7a)) (q (w 0x9ac4dd805f82aa 0x5344a182bf0cfe 0x44a0eec0830d7e 0xa1c0ee866d047a) (w 0x16d426a81c9096e 0x67433641df8356 0x8cc11a867f03c7 0x77e04186bf03be)))) (q (q (q (w 0x84c0aa87cb1035 0x135425b8179050e 0x16c42da81c90a26 0x20c35f81e70356) (w 0x77c0b5867f02c2 0x77c0b5867f0466 0x1afa0e4c0830d7e 0x78a0efc0830466)) (q (w 0x77c33f816b046a 0x5e20efc0830d7e 0x206c0f3826b11be 0x44c0b0816b0cfe) (w 0x13540ee866d047a 0x6ac2d885b50a26 0x20c35f81df050e 0x159404586a88227))) (q (q (w 0x1acc1df821b014a 0x1afc0ef81c901ce 0x5860b581130106 0x7241df88210355) (w 0x8f4336814d03be 0x8f40c4416182c2 0x1afc0e483bf0432 0x44e0b081130106)) (q (w 0x20c35f87450d65 0x109c35e41618352 0x5e602e88ca82d7 0x1ac283890102b5) (w 0x5243ef81a7010a 0x3740bc869d0512 0x17cc3f483f902aa 0x13542d486e90ea6))))))))) (q (q (q (q (q (q (q (q (w 0x11b42d584df0b6a 0x2160b580830d7e 0x56c28382d100d5 0x5543ef883702e2) (w 0x17cc0b587e907f2 0x16d426a85ab0ea6 0x80404186bf08da 0x1f1c336406b84f6)) (q (w 0x1fa206ec08f013e 0x1f640aa85bd007e 0xa1c10380dd1196 0x7ac0f7869d00d6) (w 0x16cc3a8808503da 0xfe04186bf08da 0x1ae04f823d0b5d 0x1fb2042c7eb0cda))) (q (q (w 0x5540ae83fd0b7a 0x1afa0adc119013e 0xafa02fc08300be 0x259c13580dd0bfa) (w 0x19b40a6805f03ee 0x1a3c042823b02b6 0x1d4443584d5007e 0x16ac2d985b50ea6)) (q (w 0xfe04186bf08da 0x19b40ad86f70125 0x8cc11a868f0cfe 0x20c35f803f0452) (w 0xfc3bd86c0807f 0x1afc23585ab0e5e 0x27c4ce403f8106 0xd3c4f9835480bf)))) (q (q (q (w 0x10f401d84ed05b2 0x16ac38c872f0912 0x6a4237827304ea 0x20c35f86a90be6) (w 0x6941ff4085819e 0x3c277804d0342 0x1d4c1a78355067e 0x33c2f982d90e32)) (q (w 0x20c35f846f0b56 0x20d2026c03f0d52 0x16ac38c86a90222 0x13421c87ba81bb) (w 0x11bc2d5875301ba 0xfc35480830d7e 0x26ec0aa879e809b 0x8a4119868f0cfe))) (q (q (w 0xfc354826b009a 0x1a3a026c0830d7e 0x1afc36182290226 0x43c3c840dd8106) (w 0x640f6843b0fea 0x17cc26f81130d1e 0x16cc43585ab0d86 0x20c35f86a908d6)) (q (w 0x5443cf4019807e 0x13d403680b5041e 0x1a3c016843b0076 0x1afc2f9828703ae) (w 0x16a437480cf0106 0x1a3c15381d6805b 0x13d434e80b5041a 0x51c011803b04b6))))) (q (q (q (q (w 0x17cc01682bf0082 0x16a437484cb019e 0xcf419c833f08ca 0x37400c80e10fea) (w 0x16cc43585b509aa 0x20c35f846b0b56 0x1b0c01f86a9009a 0x20c35f87b90872)) (q (w 0x86a00cc03f0d52 0x8f4153876d137e 0xb6437866c8047 0x6604186bf0032) (w 0x67a01dc0c10ec9 0x7c347803b047a 0x1dac37485ab0cda 0x1c4c3038625051a))) (q (q (w 0x20c35f846f0b52 0x21ac3f580190936 0x20c35f846f0b66 0x181c01d8624803f) (w 0x24c24d85a90e26 0x8d4347867f0cda 0x1afc00f82290466 0x123200fc0190106)) (q (w 0x1c6441a403f810a 0x23c35480930b56 0x1a7413d81f901ee 0x1b02020c23d003e) (w 0xa1c3b0403f807e 0xfc1a580d70946 0x16ac2d4872f0e26 0x10436081a908de)))) (q (q (q (w 0x33c00c80830d7e 0x16ba020c23d0402 0x1cbc11e803f013e 0x20c35f88a30b56) (w 0x2da026c0410cfe 0x1a74026827b01ee 0x106020823d003e 0x6f406a80150d79)) (q (w 0x9cc39785130e26 0x1ccc2d585b10b52 0x55433f81af036a 0xc64474858500be) (w 0x17cc04f8973126e 0x1a3c114801f0d3a 0x1040b186c102c2 0x5604186bf0032))) (q (q (w 0x58c00a8003007d 0x10434782290032 0x1c2001c0830d7e 0x84200ac465067e) (w 0x13c4027887f038e 0x136040807c807f 0x134007811109f5 0x54413803f09d6)) (q (w 0x3e3c284a10e92 0x1c4c37484d511ee 0x1aa423985a90b6a 0x20c35f82290032) (w 0xe1c013837e802b 0x1c4c0c587830c4a 0x228c09a85a900ee 0x17c41b89e90cfe)))))) (q (q (q (q (q (w 0x58c001827b002a 0x1afc06780410d1e 0x1a7400c849b0106 0x20c35f802d003e) (w 0x30c43382208007 0x112c5184015813a 0x6ec44180b48033 0x13cc286816500a2)) (q (w 0xd24105814900de 0x137c37484d50682 0x16ac2d485b5104a 0x1a4366401f83d6) (w 0xb600086a0804f 0xfe0a38295057d 0x182020c3370991 0xac42e140438086))) (q (q (w 0x203433e404d8f66 0x1461c28252809f 0x19bc21385770669 0x14404d407180a6) (w 0x64c0214051870a 0x1de45987348087 0x401285db0291 0x17942b385210086)) (q (w 0x18203ec2090006 0xf5401384b90f66 0x1f407d8053149a 0x158439785710b9e) (w 0x36423485e50abe 0x7ac038407d8006 0x2b40218001004a 0x1f40018341004a)))) (q (q (q (w 0x1c43b2820880e3 0x1c6019807d014a 0x10c06c82b50001 0x1c403ec00500d2) (w 0x12e450f806880e3 0x20606c80430002 0x20342c980eb0b21 0x17ac33d86ab0fb6)) (q (w 0x10c00080530e7e 0x384001814b0107 0x2041a1807100fa 0x21d4041408586ce) (w 0x2141f8856f09ba 0xc06c80430002 0xd0c038807d01c2 0x47a040c3670102))) (q (q (w 0x27841f78571042a 0x1f406c838f11ce 0x1c61b380710102 0x1c403081cd0e69) (w 0x10c000807d0006 0x1860c9806080e3 0x1c4c2f680bb0049 0x10c00081430ada)) (q (w 0x18a2018c031082a 0x1c40198031014e 0x18407d84b900d2 0x12e401480688063) (w 0xc4353806101f6 0x64420f402980e2 0x28bc35340318842 0x1f602980710d6a))))) (q (q (q (q (w 0x942ce82891321 0xcc104866b009e 0xa433e805300fa 0xa603880430002) (w 0xce014805d00a1 0x14622c84271495 0x1c60e583c513c1 0x1a437083c51059)) (q (w 0x3ec0d884b9004a 0xc01480430002 0x14203ec0610012 0xa341e284a7109e) (w 0x10c00084b900d2 0x1c2028c0090006 0x19a2038c0290936 0x28bc3374081850a))) (q (q (w 0xc02180010122 0xa1c13580810012 0x2e413880fd004a 0x1f40288071004e) (w 0x18423480090006 0xa019c0330052 0x174c43580091222 0x12e401280690dc2)) (q (w 0x4019883b0056 0x14c01480610086 0x260a5813e8003 0x63a002c0050005) (w 0x4062402581ce 0x25c4474892e8053 0x24dc18c805f1212 0xce00089b48057)))) (q (q (q (w 0xca021c9bf140d 0x10c1538221081a 0x19c0724033854e 0xcc15381b903a6) (w 0x32c45b86708087 0x39406083bf0d96 0xa9c0dc804303a6 0x272a028c0010066)) (q (w 0x10c0608051108a 0x243c0728223077e 0xa9c0dc81cf03a6 0x5b411040438066) (w 0xce15380330086 0x44a6801b0d25 0xae01589728037 0x10e35c86e706d9))) (q (q (w 0x14602e821f02f5 0x1ab2029c0010ce1 0x435b405f8002 0x19e000839280c3) (w 0x1a4a034c0010d95 0x436240718002 0x20600084bc80fb 0x1a0a041c0010bf5)) (q (w 0x44cf40858002 0x24e00084ce8123 0x2a04dc001138d 0x4010400b8002) (w 0x27600081988043 0x3e2053c00102d1 0xe8c00140018002 0x2d64a5807c815b))))))) (q (q (q (q (q (q (w 0x34a05bca1500f9 0x25fc0344047808e 0x10e02180688173 0xa05dc2250251) (w 0xf7c00140c187b6 0x32e1d88002818b 0xa069c3ad0005 0xe9c00140d5874a)) (q (w 0x35e1cb810a8007 0x75a06cc3970609 0x21206ec90d03aa 0x38630a8071044a) (w 0xe7a072c00907e9 0x1374232842304ae 0x39445040eb89ae 0x3fc025813c81cb))) (q (q (w 0x12e216842b0296 0x214c0a0844908b1 0x12dc48d80c681f3 0x67a063c0e71132) (w 0x3ee11e89df0e52 0x16cc43588031289 0x31e063800508d6 0x31c07ec42700f9)) (q (w 0x4240738104818f 0x1a04119875c81cf 0x1e042f280a50eca 0x251423583c10b52) (w 0x109c07e80e7000a 0x3cc03240c7818e 0x39e12c825d022a 0xe60a581470071)))) (q (q (q (w 0xafa07fc27b01ed 0x239425141058072 0x34c00180a701da 0x42e188824e8213) (w 0x22c02982230fb9 0x175426a876501f6 0xa3408484a300e2 0x45c18b80a7005a)) (q (w 0x9ac1b2810b0006 0x29e01380d30932 0x42e05689a70005 0x1a087c13b01ad) (w 0x27a2003c0c50182 0x28c0fc81fd0476 0x30613d88ef0e76 0xd603187f30069))) (q (q (w 0x18e13381d10fe5 0x2be05880af0015 0x284a058c31301b1 0x6dc05680d50df2) (w 0x1c9c062c493092e 0x1c94069849b0102 0xefc04080c481ab 0x22a206cc0d30936)) (q (w 0x3b4046411184f6 0x125a089c26b0e02 0x5f42de81178102 0x1734265802d0226) (w 0x11ac03880010f06 0x4440708971013e 0x44e24d82230036 0x22600082290111))))) (q (q (q (q (w 0x47e24d816f0f2e 0xb412887150225 0x444070897100c2 0x44408f82230036) (w 0x6c07089710446 0x8a409b86968227 0x4a600d80e112e2 0x5f209ac8030009)) (q (w 0x88c45441378502 0x46c294413b8036 0x44c013800504b6 0x184010802d0406) (w 0x9ac4b8811100e2 0x294111808d01da 0x6c070809f0276 0x44408f81288237))) (q (q (w 0x6c07089710446 0x15842b88134823f 0x18404480050c5a 0x46c00d80e112e2) (w 0x3340014089823e 0x2240138113032a 0x184016811b0512 0xd94440811f00e2)) (q (w 0x25c408881370b7a 0x88c00d809f01c2 0x229418d80a68037 0x88c0fc836504f6) (w 0x5c482408981a6 0x22040858003136e 0x27c06980670126 0x27c0298231010a)))) (q (q (q (w 0xe1b382230112 0x7dc471876513d1 0x9ec07f826311de 0x654143828d005a) (w 0x6c111800306ce 0x35c0464017804e 0xd940cb80c30262 0x9ec14185bd06c2)) (q (w 0x88c0fd81f90366 0x1a044c01b00ba 0x30c056821d02ce 0x88c02e83651102) (w 0x22404580d30036 0x5e111801700c2 0x5c4118806b00a5 0x19c0bd406b8036))) (q (q (w 0x6c50b85bd0113 0x5c012806b010a 0x5e00d80fb0036 0x125c37c827b0215) (w 0x8c43b2808480d7 0x6c0298017014a 0x35c00280028117 0x1ec04680b3024e)) (q (w 0x5c411c852309e2 0x33c00b80a50402 0x21f4030828301fe 0x3dc08c81b30b7a) (w 0x57c045809f0036 0x22c08c80f70366 0x5744f240038036 0x7e40fb80a10092)))))) (q (q (q (q (q (w 0x6c11188a501ee 0x88c2d740038006 0x5fc0ce4017813e 0x277c046811d01c6) (w 0x46404f80f7002e 0x22200bc01b0446 0x9ec08b407b876a 0x28602e89308117)) (q (w 0xc1da80810926 0x5c03d801b004a 0xc408440038006 0xafc01f802d0296) (w 0xa44041826b04f6 0x14c04f817c802f 0x5c24b85bd0fd6 0x3f424d80030102))) (q (q (w 0x163404289db05ea 0x175426a85d310d6 0xa4444585cd09ae 0x5e06f807d00e2) (w 0x9840d680a10091 0xa24016827b120a 0x6e0228071050e 0xc624c88510241)) (q (w 0x6c018826b0509 0x41a00dc05300e2 0x3c403280ef01a2 0xa24020803f81e6) (w 0x2294010802d060e 0x1124018826b04f6 0x1c404181730896 0x25cc03083410002)))) (q (q (q (w 0x1f4001801b000a 0x600b802701fa 0x39c01f841d0739 0x112422583f905ae) (w 0x3bc16b830c8037 0x6c13783c70256 0x840168289050a 0x1374042815d02f2)) (q (w 0x11240f380590996 0x15c42b785730896 0xc3f5818d0572 0x1407e80710106) (w 0x66c00b802700fa 0x6e02980010b7a 0x200c030838700a1 0x14231859b10d6))) (q (q (w 0x27c09b808503ce 0x3f400085bd0036 0x362000c017004e 0x14bc38984a5078a) (w 0xb413580df0fba 0x9c0128088802f 0xc018827b002e 0x407d80530002)) (q (w 0x21410b8052802f 0x16f41408a0d01ee 0x600080fd002e 0x1a6a00bc86906c9) (w 0x1efc4d0401b8c92 0x24a01fc0d5078a 0xf1435d4041859a 0x57404e40458782))))) (q (q (q (q (w 0xf14369405183fa 0xa423a85a90e26 0xc000803101a6 0xefc39289648107) (w 0xa1c151895d0706 0x11c3ec8035137e 0x21ac488403583fa 0xf0c04a40898b66)) (q (w 0x19d43528823078e 0x16a438981450112 0x16d426a85b30ea2 0xd8c0338367006a) (w 0x1c4c10080d300ba 0x20c50684750b52 0xc01880010b7a 0xd601883b505ba))) (q (q (w 0x1c9435d80450389 0x11c3ec80ed050e 0x1a1c1a0805a808b 0x1c9434b86bb0d4a) (w 0x1374389804502de 0x11623a85ab0b52 0x114023c2dd126d 0xd404f80f7026e)) (q (w 0x16f406980010006 0x16f201ac031076a 0x11602e803100a2 0x17402280c70385) (w 0x1ad2022c0350002 0xccc171836d1012 0x9e425584ad0162 0x16143ec892902aa)))) (q (q (q (w 0x1114009804e80a3 0x43c06b8139096e 0xb7406d808d01da 0x1e04028809f1152) (w 0x16a43a984dd0f7a 0xc23a85ab0b62 0x1e41db80d30002 0x27c2de8137076a)) (q (w 0x11c0188035008a 0x4e01883b5008a 0x78450c80e90071 0x135415e82bf03ca) (w 0xc623a800d0b6a 0x40c46282cd0241 0xc183826b0062 0x22941da827b0002))) (q (q (w 0x24c44a440318026 0x1c4c01f83b500d6 0xa404084750b52 0x229413d80010006) (w 0x1ec45240358026 0xc401a80250026 0x3a402580f88063 0xe60a385e70d3e)) (q (w 0x23cc09981eb0dd5 0xf0401c80050682 0x1ef43a78005060e 0xafc2d9886b0b62) (w 0xe623a85b509aa 0x17bc35a80e90011 0xc1c15e82bf0072 0x25cc23a85b509aa)))))))) (q (q (q (q (q (q (w 0x40c020822e8013 0x11d42d587530012 0xed4018803512e6 0x4c135827b114a) (w 0x462004c0030002 0x16ac3a98009002e 0xed4018809f08ea 0xc0008013114a)) (q (w 0x30c4ae83828003 0xe00a82a3054a 0x10c2004c14b0edd 0x28c44f40138872) (w 0x111c3e289e2802b 0x16a438985ab0ea6 0xc637289e2802f 0x209a01ac33b0c61))) (q (q (w 0x45408382bf021a 0x13542d58719006a 0xe619d846d0b6a 0x232c0fb82470029) (w 0x9ec24a403f84f6 0xf404b80148083 0x9ec045831d0092 0x20402080010db6)) (q (w 0x26b4054801a802b 0xc200dc6e50052 0x68c04c403194ba 0x1e6c3b883c50122) (w 0x9540328503088e 0x454082403d91ee 0x240c02482db0336 0x128c1df80c5063a)))) (q (q (q (w 0x17dc4d0869f0072 0x19436d8425007a 0x135c46988f704aa 0xe62da84d50b56) (w 0x5c05b803b0169 0x401c8233058e 0xc400d808108d6 0x1b9400080150052)) (q (w 0x8d40eb8666802f 0xf43b8878f050e 0xc646984471116 0x125424980cb1149) (w 0x135c01889a10e4a 0x6c3cc80290102 0x563728015002e 0x37c0008a2f00bd))) (q (q (w 0x5600a802900fa 0x7200bc4330b31 0x60a00dc465103e 0xa600087db007e) (w 0x48c159830701c9 0x17ac00a8029120a 0xa600082290fb6 0xa240d380bb003d)) (q (w 0x8a40aa80290d32 0x1a2c32e80e90032 0x1d4c2f586ab0fb6 0x1ba42d887bd0b56) (w 0x13542d9886b0b52 0x54002846b0b6a 0x23c4a740298002 0x55413d88cb0da2))))) (q (q (q (q (w 0x5400280290cba 0x6405f80548063 0x1a2407481850073 0x16a4213822f0062) (w 0x21ac2d887bd0ea6 0xa4382833b0b66 0x1423585ab0e32 0x6c26f4031802a)) (q (w 0x3b41cf82ff0a9e 0x32446582d300c6 0xdc13d808f0f22 0x137401886910d3e) (w 0xd419d85b310d6 0x16ac38c80290e0a 0x6e00a800508d6 0x1bac0f9806d0071))) (q (q (w 0x1e4416980c9084e 0x60434840318676 0x1c1400d80bd0062 0x16ac38c80290676) (w 0x21ac2d485b10f7a 0x54002846b0b66 0xa62aa80048037 0x9ec15380230181)) (q (w 0x192011c0150002 0x3ac17d806f017e 0x1437580bd03e6 0x21ac2d480e90bd6) (w 0x1ef400c85ab0b66 0x5d200cc46b0b62 0x1aac34c8019004a 0x5401480c70936)))) (q (q (q (w 0x6600d80230002 0x5400280fd0aad 0x600c800100be 0xc84184812f02b1) (w 0x2643cd888b0382 0x4363898b024a 0x6600086a2802b 0x1ae200dc0010d09)) (q (w 0x436740238002 0xa600086ae804b 0x1a2018c0010ce5 0x434a40358002) (w 0xe600086c6806f 0x76201dc0010bfd 0x4489403d8002 0x1060008992807f))) (q (q (w 0x2612022c0011315 0x405c40478002 0x12e000814e8093 0x6fa027c00112d9) (w 0x407a40518002 0xce000803280ab 0x26ba021c0010085 0x2ac02940018002)) (q (w 0x1d4c00a405b80c2 0x135c01285a90e26 0x1f8c422846d0b56 0x6423685a90e26) (w 0x12200ac845004a 0x8ec3b281db09b2 0x174480801a80bb 0x23f400f405d818e)))))) (q (q (q (q (w 0x5c401e80010082 0x17401b80050076 0x1d4c2d486e90032 0x211400a846d0b56) (w 0x112403f825a8003 0xc4017845900ea 0xb340378073126e 0x11400b81570022)) (q (w 0xa401c80410092 0xcec1a483470026 0xec000801b09be 0x17401b81eb000a) (w 0x132c3a98019002a 0x1d442d887bd0b56 0x6422846d0b66 0x7ac00088c70045))) (q (q (w 0x211400c805d006e 0x1ea2000c015000a 0x4600082290096 0x44009c229006d) (w 0xc2008c0fb0002 0x15740088001046a 0x37400380028003 0x19540c380868007)) (q (w 0x8c023803f05ca 0x41008003009e 0x23dc0148781019e 0xda001c0250e26) (w 0x23dc0018051001e 0x1c4c01280cf00aa 0xa2001c0290dd2 0xac00140078aaa)))) (q (q (q (w 0x142da84d50e32 0x4c23685ab0b52 0x1e0c023855d01f6 0x1c4c01b8005004a) (w 0x3ec009846d0b52 0xac00340038aba 0x402003c55d0006 0x10c18383c10012)) (q (w 0xec00088a911d2 0x16cc43585b10f7a 0x91c07d801308da 0x1c01180410006) (w 0x1c6400180550aba 0x3ec009846d0b56 0x10411b40018aba 0x16c43de80010036))) (q (w 0x157407d801308da 0x443780308003 0xe01a80018aba 0xc016802100ed) (w 0x78002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def yy_delta1 : List (Nat × Nat) := [(0,121),(1,124),(2,2089050),(3,12483739730),(5,0x1e009c042017008803c012),(6,5),(14,0x18d02100dc066004),(19,17046683768),(22,12483231802),(25,17114292407),(32,109),(38,68726859587625),(41,10201530392),(43,1024085),(44,3449189),(45,0x2ac0d604c01e00b601f),(47,14228062292),(48,14362280022),(56,12214796342),(62,983146),(66,11275272232),(77,0x7f02d80f003f),(87,0x3c015c09c04201b80b8044017),(111,8523808879),(140,0x6a82dc148099),(150,0x18c02f816c0ae02e),(187,1024068),(411,28253503538),(688,3449175),(806,0xb201f40d6024),(957,3113085),(964,0x7f03e81b80d803e),(985,25502392427),(1013,2883609),(1074,8389509228),(1077,3514721),(1179,0x6b8354188099),(1199,12752183465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : fits4 (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).1 yy_delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank1 : Store4 := carry4 6 yy_s2475463 yy_delta1
set_option maxRecDepth 65536 in
private def yy_prog2 : Prog := (q (q (q (w 0x17a004c77b0005 0x403e400f80ae 0x9c06f804c8023 0x4e00180110002) (w 0x2144af82870f11 0xc01380df0026 0x1e22009c0410002 0x4c01380df0136)) (q (w 0x4e00080030082 0x24dc0294005800a 0x5dc43582cd0fd6 0xc00087b30b8a) (w 0x16c00540158022 0xb400381f30232 0x1841a0844b0892 0x1e0088001000a))) (q (q (w 0x74057812d06e1 0xb44003803300e2 0x19341fc815502a6 0x170402c8561066e) (w 0x5403083410012 0x4002844b0892 0x1040088013001a 0xc000800f0006)) (w 0x20800310ca 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready2 : (runProg 6 (evenMask 217) (yy_bank1,get4 yy_bank1 0) yy_prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  intro h32 h36 h44 h46 h48 h50 h52 h56 h58 h59 h61 h64 h89 h90 h100 h105 h114 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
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
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h115 : occ 115
  · have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
    have u51 := (R u115 Z2594 115)
    have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
    have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
    have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
    have good : Claims4 f yy_s2475463 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1322,(R u115 (R u113 Z2621 113) 115),Z3936⟩,⟨(R u1 Z376 1),(R u90 Z1525 90),(R (R Z3100 u122 122) u123 123),(R Z4043 u117 117)⟩,⟨Z619,Z1880,Z3437,Z619⟩,⟨Z990,(R (R Z2220 u105 105) u123 123),Z3780,Z990⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1374 u89 89) u123 123),(R (R Z2722 u49 49) u61 61),Z3960⟩,⟨(R u90 Z466 90),Z1553,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4087⟩,⟨(R u70 Z676 70),(R u7 Z1973 7),Z3579,(R u70 Z676 70)⟩,⟨(R u6 Z1074 6),Z2306,Z3835,(R u6 Z1074 6)⟩⟩,⟨⟨(R u70 Z273 70),Z1409,(R (R (R Z2801 u114 114) u117 117) u120 120),Z3986⟩,⟨Z510,(R (R u32 Z1611 32) u64 64),Z3317,Z4138⟩,⟨(R u71 Z732 71),(R u57 Z2076 57),Z3653,(R u71 Z732 71)⟩,⟨(R u7 Z1124 7),(R u48 Z2383 48),Z3876,(R u7 Z1124 7)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1476 u89 89) u125 125),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z4014⟩,⟨Z569,(R (R Z1744 u97 97) u114 114),Z3378,Z569⟩,⟨Z898,(R (R Z2166 u105 105) u122 122),Z3719,Z898⟩,⟨(R u56 (R u32 Z1172 32) 56),Z2422,Z3906,(R u56 (R u32 Z1172 32) 56)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1339,(R u115 Z2630 115),Z3942⟩,⟨(R u65 Z399 65),(R u32 Z1535 32),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4063⟩,⟨(R Z628 u69 69),(R u6 Z1912 6),Z3495,(R Z628 u69 69)⟩,⟨Z1001,Z2259,Z3803,Z1001⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u32 Z1382 32),(R u56 Z2755 56),(R Z3970 u117 117)⟩,⟨Z480,Z1575,Z3245,Z4114⟩,⟨(R u7 Z691 7),(R u71 Z1997 71),Z3595,(R u7 Z691 7)⟩,⟨(R u70 Z1089 70),(R (R Z2328 u105 105) u125 125),Z3858,(R u70 Z1089 70)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u90 Z1416 90),(R u56 Z2809 56),Z3994⟩,⟨Z522,(R u1 Z1647 1),Z3321,(R Z4161 u117 117)⟩,⟨(R u48 Z752 48),(R u57 Z2083 57),Z3660,(R u48 Z752 48)⟩,⟨(R u7 Z1130 7),(R u48 Z2387 48),Z3880,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1480 u89 89) u125 125),Z3052,Z4021⟩,⟨Z578,(R Z1772 u51 51),Z3386,Z578⟩,⟨(R u115 Z931 115),Z2183,Z3735,(R u115 Z931 115)⟩,⟨(R (R Z1213 u96 96) u120 120),(R Z2430 u112 112),Z3912,(R (R Z1213 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1347 u59 59),(R u115 Z2639 115),Z3946⟩,⟨Z425,(R u32 Z1541 32),Z3200,(R Z4072 u117 117)⟩,⟨(R u6 Z650 6),(R u70 Z1938 70),Z3510,(R u6 Z650 6)⟩,⟨Z1019,(R Z2272 u112 112),Z3826,Z1019⟩⟩,⟨⟨(R Z189 u100 100),(R u32 Z1392 32),(R u50 Z2759 50),Z3976⟩,⟨Z493,(R Z1581 u96 96),(R (R Z3258 u123 123) u125 125),Z4122⟩,⟨(R u71 Z714 71),(R u71 Z2004 71),Z3615,(R u71 Z714 71)⟩,⟨(R u70 Z1097 70),Z2363,Z3862,(R u70 Z1097 70)⟩⟩,⟨⟨(R u7 Z295 7),Z1428,(R u115 Z2849 115),Z3998⟩,⟨(R Z550 u44 44),(R u50 (R u36 Z1696 36) 50),Z3335,(R Z550 u44 44)⟩,⟨(R u1 Z795 1),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3675,(R u1 Z795 1)⟩,⟨(R u71 Z1150 71),(R u48 Z2392 48),Z3884,(R u71 Z1150 71)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1485 32),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4029⟩,⟨Z590,(R (R (R (R u36 Z1824 36) u40 40) u44 44) u52 52),Z3422,Z590⟩,⟨Z951,(R (R Z2193 u44 44) u59 59),Z3760,Z951⟩,⟨(R u57 Z1234 57),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3920,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1370 u89 89) u123 123),Z2703,Z3952⟩,⟨Z451,Z1546,(R (R Z3209 u122 122) u125 125),Z4079⟩,⟨(R u70 Z668 70),(R u70 Z1949 70),Z3572,(R u70 Z668 70)⟩,⟨(R (R (R Z1055 u69 69) u81 81) u117 117),(R (R Z2297 u46 46) u61 61),Z3830,(R (R (R Z1055 u69 69) u81 81) u117 117)⟩⟩,⟨⟨(R u6 Z257 6),(R Z1399 u26 26),(R u56 (R u50 Z2765 50) 56),Z3980⟩,⟨Z503,(R Z1585 u96 96),Z3291,Z4130⟩,⟨(R u71 Z726 71),(R u57 Z2067 57),Z3619,(R u71 Z726 71)⟩,⟨Z1110,(R Z2377 u112 112),Z3868,Z1110⟩⟩,⟨⟨(R u71 Z302 71),(R Z1450 u61 61),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z4010⟩,⟨Z555,(R u50 (R u36 Z1707 36) 50),Z3372,Z555⟩,⟨(R u50 Z858 50),Z2156,Z3712,(R u50 Z858 50)⟩,⟨(R u71 Z1156 71),Z2399,Z3900,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u90 Z1513 90),Z3096,Z4034⟩,⟨(R Z602 u5 5),Z1866,Z3432,(R Z602 u5 5)⟩,⟨(R Z973 u52 52),Z2203,Z3764,(R Z973 u52 52)⟩,⟨(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),(R Z3930 u117 117),(R (R u90 (R Z1318 u89 89) 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1328,(R u115 (R u113 Z2623 113) 115),Z3938⟩,⟨(R u1 Z377 1),(R u90 Z1526 90),(R (R Z3101 u122 122) u123 123),Z4045⟩,⟨Z622,(R (R (R Z1901 u69 69) u97 97) u117 117),Z3439,Z622⟩,⟨Z992,(R (R Z2222 u105 105) u123 123),Z3782,Z992⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1375,(R (R Z2725 u49 49) u61 61),Z3961⟩,⟨Z469,Z1571,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4088⟩,⟨(R u70 Z677 70),(R u7 Z1977 7),Z3581,(R u70 Z677 70)⟩,⟨(R u6 Z1076 6),(R (R Z2323 u105 105) u125 125),Z3837,(R u6 Z1076 6)⟩⟩,⟨⟨(R u70 Z277 70),Z1410,(R (R (R Z2802 u114 114) u117 117) u120 120),Z3987⟩,⟨Z516,(R (R u32 Z1612 32) u64 64),Z3318,Z4139⟩,⟨Z739,(R u57 Z2078 57),Z3654,Z739⟩,⟨(R u7 Z1126 7),(R u48 Z2384 48),Z3877,(R u7 Z1126 7)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1477 u89 89) u125 125),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z4015⟩,⟨Z574,Z1746,Z3382,Z574⟩,⟨Z900,(R (R Z2167 u105 105) u122 122),Z3721,Z900⟩,⟨(R u32 Z1174 32),Z2424,Z3909,(R u32 Z1174 32)⟩⟩⟩,⟨⟨⟨Z35,(R Z1344 u59 59),(R u115 (R u113 Z2632 113) 115),Z3943⟩,⟨(R u65 Z405 65),(R u32 Z1536 32),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4066⟩,⟨(R Z630 u69 69),(R u6 Z1924 6),Z3498,(R Z630 u69 69)⟩,⟨Z1002,Z2265,Z3805,Z1002⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1383,(R u56 Z2756 56),Z3973⟩,⟨Z481,Z1576,Z3246,(R Z4118 u117 117)⟩,⟨(R u7 Z694 7),(R u71 Z1999 71),Z3596,(R u7 Z694 7)⟩,⟨(R u70 Z1091 70),Z2360,Z3859,(R u70 Z1091 70)⟩⟩,⟨⟨(R u7 Z285 7),(R u90 Z1417 90),(R u56 Z2810 56),Z3995⟩,⟨Z525,(R u1 Z1649 1),Z3327,Z4165⟩,⟨(R u48 (R u32 Z755 32) 48),Z2117,Z3661,(R u48 (R u32 Z755 32) 48)⟩,⟨(R u71 Z1144 71),(R u48 Z2388 48),Z3881,(R u71 Z1144 71)⟩⟩,⟨⟨Z315,Z1481,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4022⟩,⟨Z579,(R u115 Z1789 115),Z3412,Z579⟩,⟨(R u115 Z933 115),Z2188,Z3756,(R u115 Z933 115)⟩,⟨(R u57 Z1229 57),(R Z2432 u112 112),Z3917,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1353,(R (R u115 Z2645 115) u123 123),Z3949⟩,⟨Z434,(R u32 Z1543 32),(R (R Z3205 u122 122) u125 125),Z4074⟩,⟨(R u70 Z661 70),(R u70 Z1940 70),Z3512,(R u70 Z661 70)⟩,⟨Z1022,(R (R Z2274 u100 100) u112 112),Z3827,Z1022⟩⟩,⟨⟨(R Z190 u100 100),(R u32 Z1393 32),(R u50 Z2760 50),Z3977⟩,⟨Z495,(R Z1582 u96 96),(R (R Z3259 u123 123) u125 125),Z4123⟩,⟨(R u71 Z717 71),Z2005,Z3616,(R u71 Z717 71)⟩,⟨(R u70 Z1100 70),Z2365,Z3863,(R u70 Z1100 70)⟩⟩,⟨⟨(R u7 Z296 7),Z1430,(R u115 Z2850 115),(R Z4005 u117 117)⟩,⟨(R Z551 u44 44),(R u50 Z1701 50),Z3337,(R Z551 u44 44)⟩,⟨(R u1 Z800 1),(R (R Z2141 u44 44) u58 58),Z3707,(R u1 Z800 1)⟩,⟨(R u71 Z1152 71),Z2393,Z3885,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u32 Z1496 32),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4030⟩,⟨Z596,(R (R (R (R u36 Z1825 36) u40 40) u44 44) u52 52),Z3424,Z596⟩,⟨Z952,(R (R Z2194 u44 44) u59 59),Z3761,Z952⟩,⟨(R u57 Z1235 57),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3921,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1371 u89 89) u123 123),Z2704,Z3957⟩,⟨(R u90 Z453 90),Z1547,Z3211,Z4080⟩,⟨(R u70 Z670 70),(R u70 Z1950 70),Z3574,(R u70 Z670 70)⟩,⟨Z1057,(R (R Z2299 u46 46) u61 61),Z3831,Z1057⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u90 Z1403 90),(R u56 (R u50 Z2766 50) 56),Z3981⟩,⟨Z504,(R u32 Z1608 32),(R (R (R Z3314 u96 96) u112 112) u120 120),Z4131⟩,⟨(R u71 Z727 71),(R u57 Z2070 57),Z3620,(R u71 Z727 71)⟩,⟨(R u7 Z1116 7),(R Z2379 u112 112),Z3873,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1451 u61 61),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4011⟩,⟨Z556,(R u50 Z1710 50),Z3373,Z556⟩,⟨(R Z866 u26 26),Z2158,Z3713,(R Z866 u26 26)⟩,⟨Z1158,Z2419,Z3901,Z1158⟩⟩,⟨⟨Z368,(R u90 Z1514 90),Z3097,Z4037⟩,⟨Z613,Z1869,Z3433,Z613⟩,⟨(R Z976 u52 52),Z2214,Z3775,(R Z976 u52 52)⟩,⟨(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3933,(R (R u90 (R Z1319 u89 89) 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1333,(R u115 (R u113 Z2624 113) 115),Z3940⟩,⟨(R u1 Z383 1),(R Z1531 u96 96),(R (R Z3102 u122 122) u123 123),Z4046⟩,⟨Z625,(R (R (R Z1903 u69 69) u97 97) u117 117),Z3441,Z625⟩,⟨Z993,Z2252,Z3783,Z993⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1380 32),Z2753,Z3962⟩,⟨Z474,Z1572,(R (R Z3235 u61 61) u64 64),Z4089⟩,⟨(R u70 Z679 70),(R u7 Z1978 7),Z3591,(R u70 Z679 70)⟩,⟨(R u6 Z1077 6),(R (R Z2325 u105 105) u125 125),Z3839,(R u6 Z1077 6)⟩⟩,⟨⟨(R u70 Z278 70),Z1411,Z2806,Z3988⟩,⟨Z519,(R (R u32 Z1613 32) u64 64),Z3319,(R Z4159 u117 117)⟩,⟨(R u48 Z746 48),(R u57 Z2080 57),Z3656,(R u48 Z746 48)⟩,⟨(R u7 Z1127 7),(R u48 Z2385 48),Z3878,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1478 u125 125),(R u57 Z2928 57),Z4017⟩,⟨Z575,(R u36 Z1748 36),Z3384,Z575⟩,⟨(R Z921 u51 51),(R (R Z2168 u105 105) u122 122),Z3722,(R Z921 u51 51)⟩,⟨(R u56 (R u32 Z1178 32) 56),Z2425,Z3910,(R u56 (R u32 Z1178 32) 56)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1345 u59 59),(R u115 (R u113 Z2633 113) 115),Z3944⟩,⟨(R (R Z417 u89 89) u105 105),(R u32 Z1538 32),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z4067⟩,⟨(R u6 Z644 6),(R (R Z1926 u40 40) u46 46),Z3500,(R u6 Z644 6)⟩,⟨Z1003,(R (R Z2270 u100 100) u112 112),Z3806,Z1003⟩⟩,⟨⟨Z141,Z1384,(R u56 Z2757 56),Z3974⟩,⟨Z484,Z1578,Z3247,Z4120⟩,⟨(R u7 Z704 7),(R u71 Z2000 71),Z3613,(R u7 Z704 7)⟩,⟨(R u70 Z1093 70),Z2361,Z3860,(R u70 Z1093 70)⟩⟩,⟨⟨(R u7 Z286 7),Z1421,(R u56 Z2814 56),Z3996⟩,⟨Z526,Z1693,Z3331,Z4166⟩,⟨(R u48 (R u32 Z758 32) 48),Z2126,Z3663,(R u48 (R u32 Z758 32) 48)⟩,⟨(R u71 Z1146 71),(R u48 Z2389 48),Z3882,(R u71 Z1146 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u32 Z1483 32),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4023⟩,⟨Z580,(R (R Z1794 u97 97) u100 100),Z3415,Z580⟩,⟨(R u115 Z942 115),(R (R Z2191 u44 44) u59 59),Z3758,(R u115 Z942 115)⟩,⟨(R u57 Z1231 57),(R Z2433 u112 112),Z3918,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1354,(R u115 Z2682 115),Z3950⟩,⟨(R Z442 u26 26),(R u32 Z1544 32),(R (R Z3206 u122 122) u125 125),Z4075⟩,⟨(R u70 Z664 70),(R u70 Z1941 70),Z3517,(R u70 Z664 70)⟩,⟨(R Z1025 u5 5),(R (R Z2275 u100 100) u112 112),Z3828,(R Z1025 u5 5)⟩⟩,⟨⟨(R u6 Z255 6),(R u32 Z1394 32),Z2761,Z3978⟩,⟨Z496,(R Z1583 u96 96),(R (R Z3260 u123 123) u125 125),(R Z4127 u117 117)⟩,⟨(R u71 Z721 71),(R (R Z2061 u112 112) u120 120),Z3617,(R u71 Z721 71)⟩,⟨(R u70 Z1102 70),Z2372,Z3864,(R u70 Z1102 70)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1439,(R (R Z2856 u117 117) u120 120),(R Z4006 u117 117)⟩,⟨(R Z552 u44 44),(R u36 Z1704 36),Z3339,(R Z552 u44 44)⟩,⟨Z845,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3708,Z845⟩,⟨(R u71 Z1153 71),Z2394,Z3886,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u32 Z1497 32),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4031⟩,⟨Z599,Z1852,Z3425,Z599⟩,⟨Z962,(R (R Z2195 u44 44) u59 59),Z3762,Z962⟩,⟨(R u90 Z1307 90),(R (R u48 (R (R (R Z2461 u40 40) u44 44) u46 46) 48) u64 64),Z3922,(R u90 Z1307 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1372 u89 89) u123 123),Z2716,Z3958⟩,⟨(R u90 Z457 90),Z1549,Z3231,Z4081⟩,⟨(R u70 Z673 70),(R u70 Z1951 70),Z3575,(R u70 Z673 70)⟩,⟨(R u6 Z1069 6),(R (R Z2300 u46 46) u61 61),Z3832,(R u6 Z1069 6)⟩⟩,⟨⟨(R u70 Z271 70),(R u90 Z1404 90),(R u50 Z2770 50),Z3982⟩,⟨Z506,(R (R u32 Z1609 32) u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z4135 u117 117)⟩,⟨(R u71 Z729 71),(R u57 Z2072 57),Z3645,(R u71 Z729 71)⟩,⟨(R u7 Z1118 7),(R Z2381 u112 112),Z3874,(R u7 Z1118 7)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1454 u61 61),(R u56 (R (R Z2882 u40 40) u52 52) 56),Z4012⟩,⟨Z562,(R (R (R Z1742 u97 97) u100 100) u114 114),Z3375,Z562⟩,⟨(R u90 Z882 90),Z2161,Z3716,(R u90 Z882 90)⟩,⟨Z1163,Z2420,Z3902,Z1163⟩⟩,⟨⟨(R u1 Z370 1),Z1516,Z3098,Z4038⟩,⟨Z616,(R Z1874 u5 5),Z3434,Z616⟩,⟨(R Z977 u52 52),(R (R Z2217 u105 105) u123 123),Z3776,(R Z977 u52 52)⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3934,(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1334,(R u115 Z2626 115),Z3941⟩,⟨(R u65 Z396 65),Z1534,Z3158,Z4047⟩,⟨(R Z627 u69 69),Z1905,Z3488,(R Z627 u69 69)⟩,⟨Z998,Z2253,Z3801,Z998⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u32 Z1381 32),(R u56 (R u50 Z2754 50) 56),(R Z3969 u117 117)⟩,⟨Z477,Z1573,(R (R Z3236 u59 59) u64 64),Z4113⟩,⟨Z686,(R u71 Z1988 71),Z3593,Z686⟩,⟨Z1079,(R (R Z2327 u105 105) u125 125),Z3854,Z1079⟩⟩,⟨⟨(R u70 Z279 70),(R u90 Z1415 90),(R u56 Z2808 56),Z3993⟩,⟨Z521,(R u1 Z1644 1),Z3320,(R Z4160 u117 117)⟩,⟨(R u48 (R u32 Z749 32) 48),(R u57 Z2081 57),Z3658,(R u48 (R u32 Z749 32) 48)⟩,⟨(R u7 Z1129 7),(R u48 Z2386 48),Z3879,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1479 u89 89) u125 125),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4018⟩,⟨Z577,(R u36 Z1751 36),Z3385,Z577⟩,⟨Z929,Z2170,Z3724,Z929⟩,⟨(R u56 (R u32 Z1181 32) 56),Z2427,Z3911,(R u56 (R u32 Z1181 32) 56)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1346 u59 59),(R u115 (R u113 Z2636 113) 115),Z3945⟩,⟨Z421,(R u32 Z1540 32),(R (R (R Z3182 u46 46) u61 61) u64 64),Z4068⟩,⟨(R u6 Z647 6),(R u70 Z1935 70),Z3508,(R u6 Z647 6)⟩,⟨Z1013,(R (R Z2271 u100 100) u112 112),Z3823,Z1013⟩⟩,⟨⟨(R u36 Z161 36),Z1385,(R u50 Z2758 50),Z3975⟩,⟨Z490,Z1579,Z3257,Z4121⟩,⟨(R u7 Z706 7),(R u71 Z2002 71),Z3614,(R u7 Z706 7)⟩,⟨(R u70 Z1095 70),Z2362,Z3861,(R u70 Z1095 70)⟩⟩,⟨⟨(R u7 Z287 7),(R Z1426 u96 96),(R u56 Z2815 56),Z3997⟩,⟨Z527,(R u36 Z1695 36),Z3333,Z4167⟩,⟨(R (R Z789 u96 96) u112 112),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3665,(R (R Z789 u96 96) u112 112)⟩,⟨(R u71 Z1148 71),(R u48 Z2390 48),Z3883,(R u71 Z1148 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u32 Z1484 32),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z4027 u117 117)⟩,⟨Z583,(R (R (R (R u36 Z1820 36) u40 40) u44 44) u52 52),Z3417,Z583⟩,⟨(R Z945 u81 81),(R Z2192 u44 44),Z3759,(R Z945 u81 81)⟩,⟨(R u57 Z1232 57),(R (R u48 (R (R (R Z2456 u40 40) u44 44) u46 46) 48) u64 64),Z3919,(R u57 Z1232 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1365,(R (R (R Z2699 u100 100) u114 114) u120 120),Z3951⟩,⟨(R u90 Z450 90),Z1545,(R (R Z3207 u122 122) u125 125),Z4076⟩,⟨(R u70 Z667 70),(R u70 Z1946 70),Z3531,(R u70 Z667 70)⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),Z2276,Z3829,(R (R (R Z1053 u69 69) u81 81) u117 117)⟩⟩,⟨⟨(R u6 Z256 6),Z1395,(R u56 (R u50 Z2764 50) 56),Z3979⟩,⟨Z500,(R Z1584 u96 96),(R (R Z3263 u123 123) u125 125),Z4129⟩,⟨(R u71 Z723 71),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3618,(R u71 Z723 71)⟩,⟨(R u70 Z1103 70),Z2374,Z3866,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z301 71),Z1445,(R u56 Z2863 56),Z4009⟩,⟨(R Z553 u44 44),(R u50 (R u36 Z1705 36) 50),Z3341,(R Z553 u44 44)⟩,⟨(R u50 Z849 50),Z2154,Z3710,(R u50 Z849 50)⟩,⟨(R u71 Z1155 71),Z2395,Z3896,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u90 Z1512 90),Z3095,Z4033⟩,⟨(R Z601 u5 5),Z1860,Z3427,(R Z601 u5 5)⟩,⟨Z963,Z2201,Z3763,Z963⟩,⟨(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u50 Z2560 50),(R Z3929 u117 117),(R (R u90 (R Z1317 u89 89) 90) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1373 u123 123),(R (R Z2721 u49 49) u61 61),Z3959⟩,⟨(R u90 Z463 90),Z1550,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4085 u117 117)⟩,⟨(R u70 Z674 70),Z1958,Z3577,(R u70 Z674 70)⟩,⟨(R u6 Z1073 6),(R (R Z2301 u46 46) u61 61),Z3833,(R u6 Z1073 6)⟩⟩,⟨⟨(R u70 Z272 70),(R u90 Z1405 90),(R (R (R Z2800 u114 114) u117 117) u120 120),Z3985⟩,⟨Z507,(R (R u32 Z1610 32) u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),Z4137⟩,⟨(R u71 Z730 71),(R u57 Z2074 57),Z3651,(R u71 Z730 71)⟩,⟨(R u7 Z1120 7),Z2382,Z3875,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 Z309 71),Z1457,(R (R u56 (R Z2883 u40 40) 56) u64 64),Z4013⟩,⟨Z563,(R (R (R Z1743 u97 97) u100 100) u114 114),Z3376,Z563⟩,⟨(R (R Z894 u81 81) u114 114),(R (R Z2164 u105 105) u122 122),Z3718,(R (R Z894 u81 81) u114 114)⟩,⟨(R u32 Z1168 32),Z2421,Z3904,(R u32 Z1168 32)⟩⟩,⟨⟨(R u1 Z373 1),Z1517,(R (R Z3099 u122 122) u123 123),Z4039⟩,⟨Z618,(R Z1875 u5 5),Z3436,Z618⟩,⟨Z980,(R (R Z2219 u105 105) u123 123),Z3778,Z980⟩,⟨(R (R u90 Z1321 90) u122 122),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3935,(R (R u90 Z1321 90) u122 122)⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    have checked1 : Good4 f yy_bank1 := spliceBase (depth:=6) (n:=217) (p:=yy_prog1) (a:=yy_delta1) baseGood checked0 yy_ready1
    exact refute (finish_target 6 217 checked1 yy_prog2 yy_ready2)
  · have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
    have good : Claims4 f s2464545 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4080,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1022,(R u7 Z1978 7),Z3380⟩,⟨(R u71 Z313 71),(R Z1237 u26 26),Z2311,Z3652⟩,⟨(R Z550 u44 44),Z1481,(R (R (R (R Z2696 u100 100) u114 114) u115 115) u120 120),Z3861⟩,⟨(R u71 Z732 71),(R u113 (R u65 Z1685 65) 113),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z3968 u115 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4127,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1073 6),(R u57 Z2078 57),Z3433⟩,⟨(R u1 Z385 1),(R Z1346 u59 59),(R Z2381 u112 112),Z3716⟩,⟨(R Z601 u5 5),(R Z1531 u96 96),(R u56 (R u50 Z2754 50) 56),Z3883⟩,⟨(R u113 (R u65 Z828 65) 113),(R u36 Z1748 36),(R (R (R Z3184 u46 46) u58 58) u64 64),Z3988⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4165,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u7 Z1113 7),(R (R Z2164 u105 105) u122 122),Z3509⟩,⟨(R u90 Z459 90),Z1384,Z2419,Z3775⟩,⟨(R u6 Z638 6),Z1560,(R (R Z2802 u114 114) u120 120),Z3919⟩,⟨Z905,Z1866,Z3246,Z4014⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1155 71),(R (R Z2220 u105 105) u123 123),Z3589⟩,⟨Z501,Z1428,(R (R u48 (R (R (R Z2461 u40 40) u44 44) u46 46) 48) u64 64),Z3827⟩,⟨(R u7 Z694 7),(R u32 Z1608 32),Z2846,Z3942⟩,⟨Z963,(R u6 Z1912 6),Z3323,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4087,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1034,(R u71 Z2000 71),Z3386⟩,⟨(R u7 (R u6 Z318 6) 7),(R (R u90 (R Z1317 u89 89) 90) u122 122),(R Z2326 u125 125),Z3658⟩,⟨Z563,Z1490,(R (R Z2722 u49 49) u61 61),Z3866⟩,⟨(R u32 Z751 32),Z1698,Z3096,Z3974⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4134 u115 115),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1086 70),Z2086,Z3441⟩,⟨(R u65 Z405 65),Z1356,(R u48 Z2385 48),Z3722⟩,⟨Z613,(R u32 Z1537 32),(R u50 Z2758 50),Z3896⟩,⟨Z845,(R u36 Z1754 36),(R (R Z3205 u122 122) u125 125),Z3996⟩⟩,⟨⟨(R u6 Z255 6),(R u7 Z1124 7),Z2170,Z3517⟩,⟨Z469,(R Z1399 u26 26),Z2424,Z3782⟩,⟨(R u6 Z650 6),Z1575,(R u56 Z2808 56),(R Z3927 u115 115)⟩,⟨Z913,(R Z1876 u5 5),(R (R Z3259 u123 123) u125 125),Z4021⟩⟩,⟨⟨(R u7 Z287 7),(R u32 Z1168 32),Z2259,Z3602⟩,⟨Z507,(R Z1451 u61 61),(R u50 Z2560 50),Z3831⟩,⟨(R u7 Z704 7),(R (R u32 Z1613 32) u64 64),(R (R Z2855 u115 115) u120 120),Z3946⟩,⟨Z980,(R u70 Z1940 70),Z3333,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4114,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1045,Z2005,Z3412⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R u90 Z1321 90) u122 122),Z2361,Z3670⟩,⟨Z577,(R Z1506 u26 26),(R u113 Z2733 113),Z3875⟩,⟨(R (R Z789 u96 96) u112 112),(R u50 (R u36 Z1705 36) 50),(R (R Z3100 u122 122) u123 123),Z3978⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4139,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1095 70),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3488⟩,⟨Z428,(R (R Z1372 u89 89) u123 123),(R u48 Z2389 48),Z3756⟩,⟨Z622,(R u32 Z1541 32),(R u56 (R u50 Z2766 50) 56),Z3903⟩,⟨(R Z866 u26 26),(R (R Z1795 u100 100) u115 115),Z3211,(R Z4004 u115 115)⟩⟩,⟨⟨(R u6 Z261 6),(R u71 Z1139 71),(R (R Z2193 u44 44) u59 59),Z3559⟩,⟨Z480,Z1409,(R Z2430 u112 112),Z3789⟩,⟨(R u70 Z670 70),(R Z1581 u96 96),(R u56 Z2812 56),Z3933⟩,⟨Z926,Z1886,(R (R (R Z3314 u96 96) u112 112) u120 120),Z4027⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1213 u96 96) u120 120),(R (R Z2275 u100 100) u112 112),Z3615⟩,⟨Z516,Z1457,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3837⟩,⟨(R u71 Z717 71),(R u1 Z1649 1),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z3952⟩,⟨Z999,(R u70 Z1949 70),Z3341,Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4121,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1057,(R u57 Z2070 57),Z3424⟩,⟨(R u1 Z376 1),Z1334,Z2372,Z3708⟩,⟨Z586,Z1516,Z2742,Z3879⟩,⟨(R u1 Z804 1),(R (R Z1742 u100 100) u114 114),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4157 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1102 70),Z2154,Z3500⟩,⟨(R u90 Z450 90),(R u32 Z1380 32),Z2394,Z3761⟩,⟨(R Z630 u69 69),Z1549,Z2787,Z3911⟩,⟨(R Z894 u114 114),(R (R (R (R u36 Z1824 36) u40 40) u44 44) u52 52),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4010⟩⟩,⟨⟨(R u70 Z272 70),(R u71 Z1148 71),Z2205,Z3577⟩,⟨Z493,(R u90 Z1416 90),(R (R u48 (R (R (R Z2456 u40 40) u44 44) u46 46) 48) u64 64),Z3803⟩,⟨(R u70 Z677 70),(R Z1585 u96 96),Z2817,Z3937⟩,⟨(R Z950 u115 115),(R Z1900 u69 69),Z3318,Z4033⟩⟩,⟨⟨(R u71 Z309 71),(R u57 Z1231 57),(R (R Z2300 u46 46) u61 61),Z3619⟩,⟨Z525,(R (R Z1477 u89 89) u125 125),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3854⟩,⟨(R u71 Z726 71),(R u65 Z1673 65),Z3052,Z3960⟩,⟨Z1003,Z1958,Z3373,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4081,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1025 u5 5),(R u71 Z1994 71),Z3382⟩,⟨(R u71 (R Z314 u69 69) 71),(R u90 Z1307 90),Z2317,Z3653⟩,⟨(R Z552 u44 44),(R u32 Z1483 32),(R (R (R Z2697 u100 100) u114 114) u115 115),Z3862⟩,⟨Z739,Z1693,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3969⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4129,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1074 6),(R u57 Z2080 57),Z3434⟩,⟨Z391,(R Z1347 u59 59),Z2382,Z3718⟩,⟨(R Z602 u5 5),Z1534,(R u56 Z2755 56),Z3884⟩,⟨(R u65 Z830 65),(R u36 Z1749 36),Z3198,Z3993⟩⟩,⟨⟨⟨Z162,Z4166,Z162,Z162⟩,(R u7 Z1116 7),(R (R Z2166 u105 105) u122 122),Z3510⟩,⟨Z460,(R u32 Z1392 32),Z2420,Z3776⟩,⟨(R u6 Z641 6),Z1571,(R (R Z2805 u114 114) u120 120),Z3920⟩,⟨Z907,Z1869,Z3247,Z4015⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u71 Z1156 71),(R (R Z2222 u105 105) u123 123),Z3591⟩,⟨Z503,Z1433,(R u121 (R u113 Z2531 113) 121),Z3828⟩,⟨(R u7 Z695 7),(R (R u32 Z1609 32) u64 64),Z2847,Z3943⟩,⟨(R Z973 u52 52),(R u6 Z1915 6),Z3327,(R Z4042 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1035,(R u71 Z2002 71),Z3388⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R Z2327 u105 105) u125 125),Z3660⟩,⟨Z574,Z1491,(R (R Z2726 u49 49) u61 61),Z3868⟩,⟨(R u48 Z752 48),(R u50 Z1699 50),Z3097,Z3975⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4135,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1089 70),Z2117,Z3443⟩,⟨(R (R Z417 u89 89) u105 105),Z1365,(R u48 Z2386 48),Z3724⟩,⟨Z616,(R u32 Z1538 32),(R u50 Z2759 50),Z3897⟩,⟨(R u50 Z849 50),Z1760,(R (R Z3206 u122 122) u125 125),Z3997⟩⟩,⟨⟨(R u6 Z256 6),(R u7 Z1127 7),Z2183,Z3519⟩,⟨Z474,(R u90 Z1403 90),Z2425,Z3784⟩,⟨(R u70 Z664 70),Z1576,(R u56 Z2809 56),(R Z3928 u115 115)⟩,⟨Z916,Z1880,(R (R Z3260 u123 123) u125 125),Z4022⟩⟩,⟨⟨(R u7 Z295 7),(R u56 (R u32 Z1172 32) 56),Z2265,Z3610⟩,⟨Z510,(R Z1452 u61 61),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3832⟩,⟨(R u7 Z706 7),Z1640,(R (R Z2857 u115 115) u120 120),Z3949⟩,⟨Z981,(R u70 Z1941 70),Z3335,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4117 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,(R (R (R Z2062 u100 100) u112 112) u120 120),Z3415⟩,⟨Z368,Z1322,Z2362,Z3699⟩,⟨Z578,(R u90 Z1512 90),Z2736,Z3876⟩,⟨(R u1 Z795 1),(R u50 (R u36 Z1707 36) 50),(R (R Z3101 u122 122) u123 123),Z3979⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4153 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1097 70),(R (R Z2141 u44 44) u58 58),Z3489⟩,⟨Z434,(R Z1373 u123 123),(R u48 Z2390 48),Z3758⟩,⟨Z625,(R u32 Z1543 32),(R u56 Z2768 56),Z3904⟩,⟨(R u90 Z873 90),(R (R Z1796 u100 100) u115 115),Z3231,Z4005⟩⟩,⟨⟨(R u6 Z263 6),(R u71 Z1142 71),(R (R Z2194 u44 44) u59 59),Z3572⟩,⟨Z481,Z1410,(R Z2431 u112 112),Z3791⟩,⟨(R u70 Z673 70),(R Z1582 u96 96),(R u56 Z2813 56),Z3934⟩,⟨Z929,Z1889,(R (R (R Z3315 u96 96) u112 112) u120 120),Z4029⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1214 u96 96) u120 120),Z2276,Z3616⟩,⟨Z519,Z1462,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3839⟩,⟨(R u71 Z720 71),(R u1 Z1653 1),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z3957⟩,⟨Z1000,(R u70 Z1950 70),Z3351,Z4068⟩⟩⟩,⟨⟨⟨⟨Z35,Z4122,Z35,Z35⟩,(R u6 Z1060 6),(R u57 Z2072 57),Z3425⟩,⟨(R u1 Z379 1),Z1336,Z2374,Z3710⟩,⟨Z590,Z1517,(R u113 Z2745 113),Z3880⟩,⟨(R u1 Z806 1),(R (R Z1743 u100 100) u114 114),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3985⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4159,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1103 70),Z2156,Z3501⟩,⟨Z451,(R u32 Z1381 32),Z2396,Z3762⟩,⟨(R Z631 u69 69),Z1550,Z2788,Z3912⟩,⟨Z898,(R (R (R (R u36 Z1825 36) u40 40) u44 44) u52 52),(R (R Z3235 u61 61) u64 64),Z4011⟩⟩,⟨⟨(R u70 Z273 70),(R u71 Z1150 71),Z2214,Z3578⟩,⟨Z495,(R u90 Z1417 90),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3806⟩,⟨(R u70 Z679 70),(R u32 Z1592 32),Z2819,Z3938⟩,⟨Z951,(R Z1901 u69 69),Z3319,Z4034⟩⟩,⟨⟨(R u71 Z310 71),(R u57 Z1232 57),(R (R Z2301 u46 46) u61 61),Z3620⟩,⟨Z526,(R Z1478 u125 125),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3858⟩,⟨(R u71 Z727 71),(R u113 (R u65 Z1676 65) 113),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3961⟩,⟨Z1004,(R u7 Z1971 7),Z3375,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4084 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1027 u5 5),(R u71 Z1997 71),Z3384⟩,⟨(R u7 (R u6 Z316 6) 7),(R u90 Z1309 90),(R (R Z2323 u105 105) u125 125),Z3654⟩,⟨(R Z553 u44 44),(R u32 Z1484 32),Z2700,Z3863⟩,⟨(R u32 Z745 32),(R u36 Z1695 36),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3970⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4130,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1076 6),(R u57 Z2081 57),Z3437⟩,⟨(R u65 Z396 65),(R Z1348 u59 59),(R u48 Z2383 48),Z3719⟩,⟨Z610,(R u32 Z1535 32),(R u56 Z2756 56),Z3885⟩,⟨(R u113 (R u65 Z834 65) 113),(R u36 Z1751 36),Z3199,Z3994⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4167,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1118 7),(R (R Z2167 u105 105) u122 122),Z3512⟩,⟨(R u90 Z463 90),(R u32 Z1393 32),Z2421,Z3778⟩,⟨(R u6 Z644 6),Z1572,Z2806,Z3921⟩,⟨Z909,(R Z1874 u5 5),Z3257,Z4017⟩⟩,⟨⟨(R u7 Z285 7),Z1158,Z2252,Z3595⟩,⟨Z504,Z1449,(R u121 (R u113 Z2532 113) 121),Z3829⟩,⟨(R u7 Z697 7),(R (R u32 Z1610 32) u64 64),(R (R Z2853 u115 115) u120 120),Z3944⟩,⟨(R Z976 u52 52),(R u6 Z1924 6),Z3328,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4089,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u71 Z2003 71),Z3390⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R u90 (R Z1319 u89 89) 90) u122 122),(R (R Z2328 u105 105) u125 125),Z3663⟩,⟨Z575,(R u32 Z1496 32),(R u113 Z2727 113),Z3873⟩,⟨(R u48 (R u32 Z755 32) 48),(R u50 Z1701 50),Z3098,Z3976⟩⟩,⟨⟨⟨Z88,Z4137,Z88,Z88⟩,(R u70 Z1091 70),Z2126,Z3446⟩,⟨Z421,(R (R Z1370 u89 89) u123 123),(R u48 Z2387 48),Z3735⟩,⟨Z618,(R u32 Z1539 32),(R u56 (R u50 Z2764 50) 56),Z3901⟩,⟨(R u50 Z852 50),Z1763,(R (R Z3207 u122 122) u125 125),Z3998⟩⟩,⟨⟨(R u6 Z257 6),(R u7 Z1129 7),Z2188,Z3521⟩,⟨Z477,(R u90 Z1404 90),Z2427,Z3786⟩,⟨(R u70 Z667 70),Z1578,(R u56 Z2810 56),Z3929⟩,⟨Z919,Z1881,(R (R Z3263 u123 123) u125 125),Z4023⟩⟩,⟨⟨(R u7 Z297 7),(R u56 (R u32 Z1178 32) 56),(R (R Z2271 u100 100) u112 112),Z3613⟩,⟨Z512,(R Z1454 u61 61),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3833⟩,⟨Z709,(R u1 Z1644 1),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z3950⟩,⟨Z993,(R u70 Z1946 70),Z3337,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1051 u69 69),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3417⟩,⟨(R u1 Z370 1),Z1328,Z2363,Z3706⟩,⟨Z579,(R u90 Z1513 90),(R u113 Z2738 113),Z3877⟩,⟨(R u1 Z798 1),(R u50 Z1710 50),(R (R Z3102 u122 122) u123 123),Z3980⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4155 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1099 70),(R (R Z2142 u46 46) u58 58),Z3491⟩,⟨(R Z442 u26 26),(R (R Z1374 u89 89) u123 123),(R u48 Z2392 48),Z3759⟩,⟨(R Z627 u69 69),(R u32 Z1544 32),(R u50 Z2770 50),Z3906⟩,⟨(R u90 Z876 90),(R (R (R (R u36 Z1820 36) u40 40) u44 44) u52 52),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4006⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u71 Z1144 71),(R (R Z2195 u44 44) u59 59),Z3574⟩,⟨Z484,Z1411,(R Z2432 u112 112),Z3792⟩,⟨(R u70 Z674 70),(R Z1583 u96 96),(R u56 Z2814 56),Z3935⟩,⟨Z935,Z1892,(R (R (R Z3316 u96 96) u112 112) u120 120),Z4030⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1215 u96 96) u120 120),(R (R Z2297 u46 46) u61 61),Z3617⟩,⟨Z521,Z1468,Z2613,Z3840⟩,⟨(R u71 Z721 71),(R Z1661 u49 49),(R u57 Z2928 57),Z3958⟩,⟨Z1001,(R u70 Z1951 70),Z3353,(R Z4071 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4123,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1063 6),(R u57 Z2074 57),Z3427⟩,⟨(R u1 Z382 1),(R Z1344 u59 59),(R Z2377 u112 112),Z3712⟩,⟨Z596,(R u90 Z1525 90),(R Z2750 u125 125),Z3881⟩,⟨(R u65 Z821 65),(R Z1744 u114 114),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4160,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1105,Z2158,Z3505⟩,⟨(R u90 Z453 90),(R u32 Z1382 32),Z2398,Z3763⟩,⟨Z633,Z1552,(R (R Z2800 u114 114) u120 120),Z3917⟩,⟨Z900,Z1852,(R (R Z3236 u59 59) u64 64),Z4012⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1152 71),(R (R Z2217 u105 105) u123 123),Z3579⟩,⟨Z496,Z1421,(R (R u48 (R (R Z2459 u40 40) u46 46) 48) u64 64),Z3823⟩,⟨Z686,(R u32 Z1595 32),Z2823,Z3939⟩,⟨Z952,(R Z1903 u69 69),Z3320,Z4037⟩⟩,⟨⟨(R u71 Z311 71),(R u57 Z1234 57),Z2304,Z3623⟩,⟨Z527,(R (R Z1479 u89 89) u125 125),(R (R Z2619 u52 52) u59 59),Z3859⟩,⟨(R u71 Z729 71),(R u65 Z1679 65),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3962⟩,⟨Z1013,(R u7 Z1973 7),Z3376,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4085,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1032,(R u71 Z1999 71),Z3385⟩,⟨(R u7 (R u6 Z317 6) 7),(R u90 Z1312 90),(R (R Z2325 u105 105) u125 125),Z3656⟩,⟨Z557,(R u32 Z1485 32),(R (R Z2721 u49 49) u61 61),Z3864⟩,⟨(R u48 (R u32 Z749 32) 48),(R u50 (R u36 Z1696 36) 50),Z3095,Z3973⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4131,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1077 6),(R u57 Z2083 57),Z3439⟩,⟨(R u65 Z399 65),Z1354,(R u48 Z2384 48),Z3721⟩,⟨Z612,(R u32 Z1536 32),(R u56 Z2757 56),Z3886⟩,⟨(R u113 (R u65 Z837 65) 113),(R u36 Z1752 36),Z3200,Z3995⟩⟩,⟨⟨(R Z190 u100 100),(R u7 Z1120 7),(R (R Z2168 u105 105) u122 122),Z3515⟩,⟨(R u90 Z466 90),(R u32 Z1394 32),Z2422,Z3780⟩,⟨(R u6 Z647 6),Z1573,(R u56 Z2807 56),Z3922⟩,⟨Z911,(R Z1875 u5 5),(R (R Z3258 u123 123) u125 125),Z4018⟩⟩,⟨⟨(R u7 Z286 7),Z1163,Z2253,Z3596⟩,⟨Z506,(R Z1450 u61 61),(R (R (R u113 Z2537 113) u114 114) u115 115),Z3830⟩,⟨(R u7 Z703 7),(R (R u32 Z1612 32) u64 64),(R (R Z2854 u115 115) u120 120),Z3945⟩,⟨(R Z977 u52 52),(R u70 Z1938 70),Z3331,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4113,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1041,(R u71 Z2004 71),Z3410⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2360,Z3665⟩,⟨Z576,(R u32 Z1497 32),(R u113 Z2732 113),Z3874⟩,⟨(R u48 (R u32 Z758 32) 48),(R u36 Z1704 36),(R (R Z3099 u122 122) u123 123),Z3977⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4138,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1093 70),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3467⟩,⟨Z425,(R (R Z1371 u89 89) u123 123),(R u48 Z2388 48),Z3739⟩,⟨Z619,(R u32 Z1540 32),(R u56 (R u50 Z2765 50) 56),Z3902⟩,⟨(R u50 Z858 50),Z1783,(R (R Z3209 u122 122) u125 125),(R Z4003 u115 115)⟩⟩,⟨⟨(R u6 Z259 6),(R u7 Z1130 7),(R (R Z2191 u44 44) u59 59),Z3524⟩,⟨Z478,(R u90 Z1405 90),(R Z2429 u112 112),Z3787⟩,⟨(R u70 Z668 70),Z1579,(R u56 Z2811 56),Z3930⟩,⟨Z921,Z1883,Z3291,(R Z4026 u115 115)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u56 (R u32 Z1181 32) 56),(R (R Z2274 u100 100) u112 112),Z3614⟩,⟨Z513,Z1456,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3835⟩,⟨(R u71 Z714 71),(R u1 Z1647 1),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3951⟩,⟨Z998,(R u70 Z1947 70),Z3339,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4120,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1053 u69 69),(R u57 Z2067 57),Z3422⟩,⟨(R u1 Z373 1),Z1333,Z2365,Z3707⟩,⟨Z580,(R u90 Z1514 90),(R u113 Z2739 113),Z3878⟩,⟨(R u1 Z800 1),Z1724,Z3158,Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4156 u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1100 70),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3495⟩,⟨(R Z446 u26 26),Z1375,Z2393,Z3760⟩,⟨(R Z628 u69 69),Z1547,(R u50 Z2771 50),Z3910⟩,⟨(R u90 Z882 90),(R (R (R u36 Z1823 36) u44 44) u52 52),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4009⟩⟩,⟨⟨(R u70 Z271 70),(R u71 Z1146 71),Z2203,Z3575⟩,⟨Z490,(R u90 Z1415 90),(R Z2433 u112 112),Z3801⟩,⟨(R u70 Z676 70),(R Z1584 u96 96),(R u56 Z2815 56),Z3936⟩,⟨(R Z947 u115 115),Z1895,Z3317,Z4031⟩⟩,⟨⟨(R u71 Z308 71),(R u57 Z1229 57),(R (R Z2299 u46 46) u61 61),Z3618⟩,⟨Z522,(R (R Z1476 u89 89) u125 125),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3841⟩,⟨(R u71 Z723 71),(R u65 Z1670 65),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3959⟩,⟨Z1002,Z1952,Z3372,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4126 u115 115),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1069 6),(R u57 Z2076 57),Z3432⟩,⟨(R u1 Z383 1),(R Z1345 u59 59),(R Z2379 u112 112),Z3713⟩,⟨Z599,(R u90 Z1526 90),Z2753,Z3882⟩,⟨(R u65 Z824 65),Z1746,(R (R (R Z3183 u46 46) u58 58) u61 61),Z3987⟩⟩,⟨⟨⟨Z141,Z4161,Z141,Z141⟩,Z1110,Z2161,Z3508⟩,⟨(R u90 Z457 90),Z1383,Z2401,Z3764⟩,⟨(R u6 Z635 6),Z1553,(R (R Z2801 u114 114) u120 120),Z3918⟩,⟨Z902,Z1860,(R (R Z3237 u59 59) u61 61),Z4013⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1153 71),(R (R Z2219 u105 105) u123 123),Z3581⟩,⟨Z500,(R Z1426 u96 96),(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3826⟩,⟨(R u7 Z691 7),(R u32 Z1604 32),Z2824,Z3941⟩,⟨Z959,Z1905,Z3321,Z4038⟩⟩,⟨⟨(R u71 Z312 71),(R u57 Z1235 57),Z2306,Z3629⟩,⟨Z529,(R (R Z1480 u89 89) u125 125),(R (R (R (R Z2694 u100 100) u114 114) u115 115) u120 120),Z3860⟩,⟨(R u71 Z730 71),(R u113 (R u65 Z1682 65) 113),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z3967 u115 115)⟩,⟨Z1019,(R u7 Z1976 7),Z3378,Z4079⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
    have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
    exact refute (finish_target 6 217 checked2 prog3 ready3)
