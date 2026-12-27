import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s2420326 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16912621692) (lf 286739) (lf 286739)) (lf 128105521160359) (lf 11953832472922519257092) (lf 129207851638955)) (node (node (lf 1695879) (lf 16912449648) (lf 1695879) (lf 1695879)) (lf 12819226791) (lf 14832738507) (lf 2007267)) (node (lf 7969822190145161576596) (lf 279253966913847318) (lf 5503500310) (lf 3178785)) (node (lf 2885984291) (lf 103916399665325) (lf 122060556402896) (lf 12214255621))) (node (node (node (lf 303109) (lf 119858042454056) (lf 303109) (lf 303109)) (lf 129204361732267) (lf 1035941177349128326) (lf 68727060930637)) (node (lf 1812111379) (lf 3691421747) (lf 14027448519) (lf 139104597410012)) (node (lf 981871590655615122) (lf 31339638497305) (lf 122610245001371) (lf 3277107)) (node (lf 29139809902627) (lf 69823216705567) (lf 15772475619) (lf 17046741118))) (node (node (node (lf 40134926082057) (lf 109963377180726) (lf 40134926082057) (lf 40134926082057)) (lf 4094042157) (lf 8560262142083443753096) (lf 62129856897103)) (node (lf 10182836931262867980292) (lf 12282388627) (lf 14027448521) (lf 140203706269886)) (node (lf 8117414157133615939732) (lf 34638710399019) (lf 16980353243) (lf 3293515)) (node (lf 30239321546787) (lf 140200551866551) (lf 60480052543558) (lf 14630469639))) (node (node (node (lf 1679493) (lf 128656283091016) (lf 1679493) (lf 1679493)) (lf 1433647) (lf 129207314768067) (lf 131407411994799)) (node (lf 3691175955) (lf 6936804533563976614036) (lf 14564237461) (lf 3244301)) (node (lf 14966579355) (lf 846779546229620890) (lf 69825364451359) (lf 3187075)) (node (lf 127005875298467) (lf 103366442483872) (lf 15638249672) (lf 12080783412)))) (node (node (node (node (lf 1335429) (lf 98966247473176) (lf 1335429) (lf 1335429)) (lf 6789194545579406164104) (lf 918844288368394372) (lf 1062978719843958954)) (node (lf 927837191354318982) (lf 1450033) (lf 15906480325) (lf 1859763)) (node (lf 1269787) (lf 105015642742935) (lf 1777817) (lf 3195173)) (node (lf 3422871587) (lf 139100906021021) (lf 122060287901856) (lf 13422862408))) (node (node (node (lf 1351813) (lf 138549740404776) (lf 1351813) (lf 1351813)) (lf 102816082649251) (lf 44535120437257) (lf 110016824881924623630434348)) (node (lf 3422773267) (lf 3959873587) (lf 14966972619) (lf 1139544861982818492)) (node (lf 4093911069) (lf 12416639157) (lf 990912328639266970) (lf 3309885)) (node (lf 3020234789) (lf 11732696719070832476190) (lf 15772442787) (lf 10200743943))) (node (node (node (lf 6198790635083801870468) (lf 12214730806) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315365933) (lf 58829979607107) (lf 69826438324327)) (node (lf 12147925139) (lf 31339638579237) (lf 745555) (lf 3195139)) (node (lf 6375612447) (lf 279256166205636650) (lf 1810637) (lf 3178845)) (node (lf 56628540137507) (lf 140200551833759) (lf 131407277777123) (lf 15704342535))) (node (node (node (lf 918828892453732484) (lf 126458467762266) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243499) (lf 1679437) (lf 140203773452463)) (node (lf 100615985504407) (lf 9002857884217955877012) (lf 1098999269854691524) (lf 3162383)) (node (lf 8191210140627843104918) (lf 33539064504349) (lf 17114587355) (lf 1089543)) (node (lf 1384489) (lf 5033746499) (lf 1925227) (lf 12483436602)))) (node (node (node (node (lf 1597575) (lf 126454038577176) (lf 1597575) (lf 1597575)) (lf 8560118009301034123400) (lf 6912811079) (lf 68727060930667)) (node (lf 401425) (lf 11216124826914795126800) (lf 5436465223) (lf 16980549813)) (node (lf 10404368998033204142098) (lf 855785096552431766) (lf 52233044189211) (lf 3227943)) (node (lf 11476967587) (lf 16980091053) (lf 876643) (lf 15436128358))) (node (node (node (lf 188423) (lf 109963242962996) (lf 188423) (lf 188423)) (lf 837765199746654370) (lf 43985364615176) (lf 138554371817644)) (node (lf 10403111059) (lf 3959840787) (lf 16040845519) (lf 8523726910)) (node (lf 6241624093) (lf 12416639129) (lf 68725718605853) (lf 3178821)) (node (lf 99517145063587) (lf 17114325179) (lf 7248560196) (lf 12080021511))) (node (node (node (lf 368657) (lf 119859250413626) (lf 368657) (lf 368657)) (lf 15906218155) (lf 113813212455107) (lf 69826438324271)) (node (lf 12147990677) (lf 270246767524986900) (lf 6107586579) (lf 3293443)) (node (lf 4228112407) (lf 105016045559963) (lf 16980353181) (lf 3342685)) (node (lf 88859811120685952352403462) (lf 12685090993) (lf 128108608413863) (lf 16912449543))) (node (node (node (lf 253959) (lf 139652607492186) (lf 253959) (lf 253959)) (lf 7449600047) (lf 5436448837) (lf 62129789829200)) (node (lf 1253401) (lf 34638441930775) (lf 1098999269451923604) (lf 3293455)) (node (lf 10805829785) (lf 68723570810925) (lf 140202699612367) (lf 1089553)) (node (lf 2066251531580122365960) (lf 13624713411) (lf 495455339820105802) (lf 14630920282)))) (node (node (node (node (lf 873787397950718084) (lf 139648178307096) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831894059) (lf 127007083520195) (lf 68726792478765)) (node (lf 1450129) (lf 11879702697) (lf 6375989319) (lf 8389492828)) (node (lf 120407194820755) (lf 3825655861) (lf 423388948615282714) (lf 3309867)) (node (lf 12013854883) (lf 34638576148527) (lf 6913024067) (lf 1089648))) (node (node (node (lf 1237127) (lf 12080513076) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 128107668906181) (lf 62129856929895)) (node (lf 1220629) (lf 12148170915) (lf 12396576851988690042896) (lf 140203773386943)) (node (lf 14832345243) (lf 101716973658265) (lf 1810651) (lf 3227975)) (node (lf 810740302977712260) (lf 17114325167) (lf 7248314404) (lf 12482723847))) (node (node (node (lf 9887797121271134814212) (lf 138550948364346) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992677) (lf 129207314784459) (lf 110621361578709332567638062)) (node (lf 1677910035) (lf 103915996995733) (lf 14698569923) (lf 3178761)) (node (lf 10805829787) (lf 105015911211163) (lf 6376087631) (lf 3285391)) (node (lf 127005338443943) (lf 104466222612656) (lf 1044962122311188646) (lf 10201735192))) (node (node (node (lf 1433745) (lf 139653412798566) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 7315628109) (lf 811091)) (node (lf 252219172996694024) (lf 34638307581975) (lf 5570617367) (lf 3277077)) (node (lf 1319069) (lf 12685107381) (lf 14967087265) (lf 11274616837)) (node (lf 252227970163572744) (lf 8338874188302428700867) (lf 131407546245323) (lf 15704662122))))) (node (node (node (node (node (lf 548899) (lf 17046683665) (lf 548899) (lf 548899)) (lf 128104984289445) (lf 13490495683) (lf 1071986469458690250)) (node (node (lf 1433759) (lf 17046683760) (lf 1433759) (lf 1433759)) (lf 16040452263) (lf 15906480331) (lf 2007251)) (node (lf 7969822186296669536392) (lf 279253416822489110) (lf 6308806678) (lf 3211553)) (node (lf 3422855203) (lf 103916399665309) (lf 999920078052524192) (lf 12214902838))) (node (node (node (lf 565253) (lf 126455112319016) (lf 565253) (lf 565253)) (lf 102815948431523) (lf 1646665) (lf 68727060930605)) (node (lf 5570207763) (lf 3959857203) (lf 14966989007) (lf 139104597409980)) (node (lf 4093878299) (lf 3825639465) (lf 999920078253867210) (lf 3178813)) (node (lf 2751766563) (lf 69823216672815) (lf 15504007363) (lf 1187847))) (node (node (node (lf 79790579942186610048679940) (lf 119858981978166) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315267629) (lf 1663051) (lf 62129856897071)) (node (lf 10268876947) (lf 12550824099) (lf 14027432137) (lf 140203706269886)) (node (lf 1302559) (lf 34638710399003) (lf 14832853149) (lf 3178833)) (node (lf 56627600613411) (lf 140200551866543) (lf 60480052543526) (lf 14630838362))) (node (node (node (lf 1417373) (lf 13422690376) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 981897982156300482) (lf 140203773485263)) (node (lf 3691241495) (lf 9002857885867424759972) (lf 16443482309) (lf 3260685)) (node (lf 12819095703) (lf 855786745484361882) (lf 8523604047) (lf 3219847)) (node (lf 127005875364007) (lf 4765294659) (lf 15638249640) (lf 12214255633)))) (node (node (node (node (lf 1597573) (lf 100065759117336) (lf 1597573) (lf 1597573)) (lf 8560118009301034123428) (lf 1630279) (lf 1071985919098699946)) (node (lf 1187857) (lf 62125695688745) (lf 15906611405) (lf 1728691)) (node (lf 50031738724379) (lf 855785096552530086) (lf 14564270233) (lf 3227941)) (node (lf 6644097059) (lf 12685058221) (lf 120960776274080) (lf 14630469637))) (node (node (node (lf 1613957) (lf 139649252048936) (lf 1613957) (lf 1613957)) (lf 129204361715875) (lf 360328107062231048) (lf 139104127639757)) (node (lf 3025491222364862709779) (lf 3691405347) (lf 16040714443) (lf 2089087)) (node (lf 6241394717) (lf 101717107974313) (lf 999919527894007962) (lf 3162431)) (node (lf 3557105701) (lf 12819325111) (lf 1053968771877191842) (lf 10201653272))) (node (node (node (lf 7379382255801213173892) (lf 138550679928886) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686315) (lf 12175256455500821782594) (lf 61030076833871)) (node (lf 99516339658901) (lf 33538661834789) (lf 680003) (lf 3219847)) (node (lf 2080595991) (lf 279256166205636634) (lf 2072797) (lf 3195229)) (node (lf 56628540203047) (lf 9371806279240076607646) (lf 128108608643239) (lf 15704580202))) (node (node (node (lf 253969) (lf 128657491050586) (lf 253969) (lf 253969)) (lf 7449468971) (lf 5167996997) (lf 1076488969238724782)) (node (lf 100615985488019) (lf 9002857885867424645268) (lf 990910679371776148) (lf 3211535)) (node (lf 1318945) (lf 68723570860085) (lf 14967070879) (lf 1106053)) (node (lf 26940786663461) (lf 6644359235) (lf 61030211084331) (lf 13422362641)))) (node (node (node (node (lf 1335443) (lf 128653061865496) (lf 1335443) (lf 1335443)) (lf 8560118009301034107016) (lf 6912794691) (lf 8389501035)) (node (lf 663569) (lf 11216124826914660876304) (lf 6376005711) (lf 2007221)) (node (lf 120407060603027) (lf 855784546461073558) (lf 51133398278219) (lf 3309863)) (node (lf 12013838499) (lf 16980091037) (lf 811075) (lf 15704342533))) (node (node (node (lf 319495) (lf 119858847760436) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 114912455614661) (lf 130307833036972)) (node (lf 14161207443) (lf 92484965266054652776169490) (lf 1712209) (lf 8523595838)) (node (lf 10805813403) (lf 101717107875993) (lf 1567303803656044572) (lf 3195205)) (node (lf 99517413499043) (lf 12819292335) (lf 7248560164) (lf 12080701492))) (node (node (node (lf 630801) (lf 126456320278586) (lf 630801) (lf 630801)) (lf 11879686309) (lf 120410416455883) (lf 69826438291535)) (node (lf 6641530511650192507012) (lf 252230719546621972) (lf 1794259) (lf 3318163)) (node (lf 6375596055) (lf 103916399648939) (lf 16980353229) (lf 3318163)) (node (lf 100616656707747) (lf 12685090977) (lf 131407143297191) (lf 16912539772))) (node (node (node (lf 647175) (lf 128658296356966) (lf 647175) (lf 647175)) (lf 11879702699) (lf 6241787981) (lf 62129789829168)) (node (lf 144128933447761928) (lf 34638307680295) (lf 1098999269854576788) (lf 3326223)) (node (lf 10805829785) (lf 68723570810909) (lf 140202699612319) (lf 1187973)) (node (lf 252227970163589156) (lf 15235326147) (lf 495455339820105770) (lf 15435874321)))) (node (node (node (node (lf 1089541) (lf 98967321215016) (lf 1089541) (lf 1089541)) (lf 10994520702001000833058) (lf 127007486189767) (lf 8389533805)) (node (lf 1712273) (lf 11879686313) (lf 7449731143) (lf 8389492796)) (node (lf 120409073901723) (lf 31339772715033) (lf 423388948615217178) (lf 3178801)) (node (lf 15235113123) (lf 34638576148511) (lf 6913024035) (lf 16912449541))) (node (node (node (lf 1368199) (lf 138550545711156) (lf 1368199) (lf 1368199)) (lf 3020251173) (lf 128106595131529) (lf 69826572574827)) (node (lf 29138736029715) (lf 12148170899) (lf 12396716465226540220432) (lf 17114710238)) (node (lf 14832378013) (lf 12416524441) (lf 14832853197) (lf 3162443)) (node (lf 810742502000967812) (lf 17114325151) (lf 1892455) (lf 12483354682))) (node (node (node (lf 1679505) (lf 139650460008506) (lf 1679505) (lf 1679505)) (lf 15906218149) (lf 120410416439491) (lf 110621361574202983892762670)) (node (lf 30238650343447) (lf 99517816152213) (lf 14698569875) (lf 3227913)) (node (lf 12819112095) (lf 855787295844221098) (lf 8523604059) (lf 3309935)) (node (lf 127005875314855) (lf 104466222612640) (lf 1071984270166769830) (lf 11274616849))) (node (node (node (lf 1695889) (lf 15704391786) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 3984911095072614334532) (lf 811059)) (node (lf 252219172996677640) (lf 279253966913945638) (lf 6375923735) (lf 3277079)) (node (lf 1319065) (lf 12685107373) (lf 14967054545) (lf 11275378728)) (node (lf 97318121824421) (lf 1613893) (lf 131407546245291) (lf 917521))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17046839422) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521160357) (lf 13758931139) (lf 1071986469458690218)) (node (node (lf 1695903) (lf 139654889193596) (lf 1695903) (lf 1695903)) (lf 16040583343) (lf 15906513101) (lf 2007219)) (node (lf 7969822190145161576584) (lf 105015777091735) (lf 51682550005782) (lf 3277089)) (node (lf 6644080675) (lf 139100906021045) (lf 122060556402848) (lf 12482723845))) (node (node (node (lf 1122437) (lf 128654135607336) (lf 1122437) (lf 1122437)) (lf 129204227498147) (lf 44535120453701) (lf 8389501005)) (node (lf 1812127763) (lf 3557187619) (lf 16040730831) (lf 139104597278908)) (node (lf 6241361947) (lf 3825639449) (lf 999920078253867162) (lf 3195197)) (node (lf 3557072931) (lf 69823216672799) (lf 15504007331) (lf 1105937))) (node (node (node (lf 79791760533807327459983364) (lf 126456051843126) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094009381) (lf 58829979623499) (lf 69826572574799)) (node (lf 99516339626131) (lf 12550824083) (lf 941365585509941392) (lf 3162371)) (node (lf 2214846487) (lf 33539064487979) (lf 139103053766861) (lf 3211601)) (node (lf 56628003282983) (lf 140200551866527) (lf 56631426072614) (lf 15435874311))) (node (node (node (lf 1679517) (lf 138551887888456) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 1053955576194228418) (lf 140203773485231)) (node (lf 84022336846697872777953286) (lf 9002857885867424759956) (lf 14832672917) (lf 3293453)) (node (lf 14966579351) (lf 1548349) (lf 8523603999) (lf 57349)) (node (lf 8486285992611741450374) (lf 5033730115) (lf 128108541313192) (lf 12215001142)))) (node (node (node (node (lf 1204359) (lf 102264782405656) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 4899528771) (lf 1941613)) (node (lf 139273) (lf 62125695672361) (lf 8707854109071898132676) (lf 134155586912434)) (node (lf 50031738707987) (lf 855785096552530070) (lf 14564270233) (lf 3162407)) (node (lf 3422904355) (lf 12685058205) (lf 1859683) (lf 14630821978))) (node (node (node (lf 1105927) (lf 100067638165556) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 40136872591368) (lf 139104127639725)) (node (lf 10134659219) (lf 3691405331) (lf 14966972615) (lf 69826438225983)) (node (lf 4093878293) (lf 101717107974297) (lf 1810525) (lf 3277119)) (node (lf 3557138469) (lf 12819325103) (lf 7315677221) (lf 11274616839))) (node (node (node (lf 7379454313395251101828) (lf 139650191573046) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611234469) (lf 12175328513094859710530) (lf 61030076833839)) (node (lf 10537345173) (lf 33538930286629) (lf 679955) (lf 3227907)) (node (lf 4228112411) (lf 270248416591036442) (lf 1810589) (lf 3244381)) (node (lf 88858040197222780681601030) (lf 12819341489) (lf 131407277777095) (lf 917511))) (node (node (node (lf 385041) (lf 14630649946) (lf 385041) (lf 385041)) (lf 4228243495) (lf 6241755211) (lf 1144045712696787118)) (node (lf 711652314142883974) (lf 1499191) (lf 1098999269854691476) (lf 3244303)) (node (lf 1297054836638056464) (lf 68723570860077) (lf 17114587343) (lf 139269)) (node (lf 22542605918217) (lf 6644392003) (lf 59930565173323) (lf 13422960712)))) (node (node (node (node (lf 1597587) (lf 10201464856) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 6912860231) (lf 7315742765)) (node (lf 1187977) (lf 97318524526761) (lf 7449747535) (lf 2072701)) (node (lf 120409073885339) (lf 1515577) (lf 51133398278171) (lf 3162411)) (node (lf 15235063971) (lf 9298010295745849426076) (lf 811043) (lf 15704563818))) (node (node (node (lf 581639) (lf 126455917625396) (lf 581639) (lf 581639)) (lf 1053944579064430763) (lf 128106595147973) (lf 138554371571884)) (node (lf 12013756563) (lf 12282405043) (lf 62127843434569) (lf 69826371108926)) (node (lf 10537361557) (lf 12416622761) (lf 1567320846287716380) (lf 3227973)) (node (lf 99517413531813) (lf 12819292319) (lf 6577225764) (lf 12214255623))) (node (node (node (lf 237573) (lf 128655343566906) (lf 237573) (lf 237573)) (lf 12685025453) (lf 129206509478091) (lf 69826438291503)) (node (lf 1237015) (lf 270245118056103956) (lf 1728707) (lf 3326211)) (node (lf 6375858207) (lf 103916399583387) (lf 16980353181) (lf 3195245)) (node (lf 127004935774371) (lf 12685025441) (lf 1071984270166999238) (lf 17046757502))) (node (node (node (lf 9961593105864873607174) (lf 15435956326) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 6241755205) (lf 62129789599792)) (node (lf 252219172996694036) (lf 34638307680279) (lf 6376022087) (lf 3178773)) (node (lf 1319071) (lf 11658617006051033448476) (lf 1144036915530023070) (lf 10200743941)) (node (lf 252224121671548936) (lf 13624729795) (lf 495455339819909162) (lf 15436226662)))) (node (node (node (node (lf 73733) (lf 100066832859176) (lf 73733) (lf 73733)) (lf 10994736874783114616866) (lf 127007486173379) (lf 7584194637)) (node (lf 1204243) (lf 797232803100295312) (lf 7449862223) (lf 8389361724)) (node (lf 120409073868947) (lf 3825655849) (lf 414381199000682522) (lf 3211569)) (node (lf 8338730055520019054755) (lf 69823216705591) (lf 7181459523) (lf 16912523388))) (node (node (node (lf 1630343) (lf 139650057355316) (lf 1630343) (lf 1630343)) (lf 7315234859) (lf 7969930299079227113608) (lf 62129856929839)) (node (lf 29139004497941) (lf 12550856883) (lf 114912858317001) (lf 17114710206)) (node (lf 12684861589) (lf 833265998702641304) (lf 16980353243) (lf 3195211)) (node (lf 810742502202318980) (lf 105015911309487) (lf 61029808365639) (lf 13422362631))) (node (node (node (lf 1286277) (lf 119860189937736) (lf 1286277) (lf 1286277)) (lf 15906349229) (lf 129206509461699) (lf 140203773485287)) (node (lf 2080579607) (lf 103916265447589) (lf 16443482329) (lf 3178765)) (node (lf 10671579287) (lf 855787295844221082) (lf 6376087583) (lf 3342703)) (node (lf 100617059360931) (lf 104466222547104) (lf 1071983720075411622) (lf 11275477032))) (node (node (node (lf 1302663) (lf 138554169589866) (lf 1302663) (lf 1302663)) (lf 12819226795) (lf 14027432139) (lf 679987)) (node (lf 6789122479188201341064) (lf 279253966913945622) (lf 6308905030) (lf 3162395)) (node (lf 1335331) (lf 12685107357) (lf 14967054497) (lf 12080021509)) (node (lf 128104447402149) (lf 4899512387) (lf 130307900334283) (lf 1187952))))) (node (node (node (node (node (lf 1204357) (lf 92369177608216) (lf 1204357) (lf 1204357)) (lf 128104984289417) (lf 13758963909) (lf 1071986469458493610)) (node (lf 1695919) (lf 8781505959783715651750) (lf 14832738501) (lf 1859795)) (node (lf 7969822190145161560200) (lf 105015642841239) (lf 1777865) (lf 3178789)) (node (lf 2886000675) (lf 139100906021037) (lf 122060556337312) (lf 12483338298))) (node (node (node (lf 1220741) (lf 11275206696) (lf 1220741) (lf 1220741)) (lf 129205167038635) (lf 40136939708425) (lf 8389500973)) (node (lf 5570224147) (lf 3557187603) (lf 13893198023) (lf 139104060407996)) (node (lf 2214830101) (lf 3825541145) (lf 999920078253801626) (lf 3277117)) (node (lf 29140078370853) (lf 11732412989545260630046) (lf 15772442819) (lf 1187975))) (node (node (node (lf 110512261243017) (lf 128655075131446) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 58829979639883) (lf 69826572574767)) (node (lf 10537312403) (lf 1482805) (lf 1728595) (lf 3187075)) (node (lf 4228128799) (lf 34638576115755) (lf 139103053766813) (lf 3342673)) (node (lf 56628540153895) (lf 140200551833775) (lf 60480052314150) (lf 15436144742))) (node (node (node (lf 1679533) (lf 139651399532616) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 1053962173398221003) (lf 140203773452495)) (node (lf 100615582834835) (lf 9002839869819446395028) (lf 16443285653) (lf 3326221)) (node (lf 14966841503) (lf 33539064504365) (lf 14967070927) (lf 1105925)) (node (lf 8486322024707295297670) (lf 5570601027) (lf 15638003880) (lf 12482723857)))) (node (node (node (node (lf 1335431) (lf 119856968712216) (lf 1335431) (lf 1335431)) (lf 8560118005452542083208) (lf 5302198343) (lf 7584194667)) (node (lf 270353) (lf 11215841098488869093392) (lf 1695823) (lf 2072821)) (node (lf 10404224882845128286226) (lf 828762948696850582) (lf 1794139) (lf 3211559)) (node (lf 11208532131) (lf 16980091061) (lf 843875) (lf 15435874309))) (node (node (node (lf 73735) (lf 102266661453876) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 43985364631560) (lf 138554371817676)) (node (lf 10403094675) (lf 3959840803) (lf 16040714439) (lf 8523726942)) (node (lf 6241361941) (lf 12416639145) (lf 68725718605901) (lf 3350935)) (node (lf 88253503491431971867082756) (lf 12819325087) (lf 7315431461) (lf 11275395112))) (node (node (node (lf 237585) (lf 109963645616186) (lf 237585) (lf 237585)) (lf 12684992683) (lf 12175328519692063694914) (lf 69826438324303)) (node (lf 12147957909) (lf 270246767524986916) (lf 6107586627) (lf 3260675)) (node (lf 6375596059) (lf 279255615845777434) (lf 16980353229) (lf 3277149)) (node (lf 88859811084653856798556166) (lf 12819308705) (lf 131407277777063) (lf 1106032))) (node (node (node (lf 647185) (lf 138553095848026) (lf 647185) (lf 647185)) (lf 7449468967) (lf 7315497035) (lf 1144045712428351662)) (node (lf 819742003734659206) (lf 34638441930791) (lf 1098997070428668052) (lf 3260687)) (node (lf 10805829789) (lf 68723570860061) (lf 17114587295) (lf 1187845)) (node (lf 26940786647049) (lf 13356277955) (lf 59930565173291) (lf 14630469649)))) (node (node (node (node (lf 1597603) (lf 138548666662936) (lf 1597603) (lf 1597603)) (lf 58827831877675) (lf 98531217785703672605851654) (lf 68726792478797)) (node (lf 1319057) (lf 11879702701) (lf 6375989323) (lf 68726792364093)) (node (lf 102815008776339) (lf 31339772813337) (lf 423388948615282762) (lf 3195179)) (node (lf 11476983971) (lf 1564735) (lf 7181492323) (lf 917509))) (node (node (node (lf 1122439) (lf 128654940913716) (lf 1122439) (lf 1122439)) (lf 1053944578930204834) (lf 128107132035269) (lf 1957999)) (node (lf 7748434236364146507923) (lf 12550840499) (lf 62127843418185) (lf 69826371108926)) (node (lf 12684861595) (lf 12416622745) (lf 1567320846287601692) (lf 3342661)) (node (lf 774711505958748292) (lf 17114325175) (lf 59380205125668) (lf 12214919222))) (node (node (node (lf 630829) (lf 12483166266) (lf 630829) (lf 630829)) (lf 15906250925) (lf 120410282221763) (lf 110620845065368920025317422)) (node (lf 30238247673875) (lf 270246767524872212) (lf 1728659) (lf 3350935)) (node (lf 3468267126628559306774) (lf 105015911276715) (lf 1826911) (lf 3244399)) (node (lf 100617059377319) (lf 855787295642878112) (lf 1071984270166999206) (lf 10200743953))) (node (node (node (lf 1302673) (lf 138553901154406) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 7315497029) (lf 62129655382064)) (node (lf 252215324504653832) (lf 30239992635415) (lf 6376022039) (lf 3227925)) (node (lf 10805813401) (lf 11658900734477227884572) (lf 14967087313) (lf 10201636888)) (node (lf 252227970163589128) (lf 14161600707) (lf 486447590205374506) (lf 15704342545)))) (node (node (node (node (lf 172037) (lf 102265856147496) (lf 172037) (lf 172037)) (lf 102816082665643) (lf 927851487757353094) (lf 7584194605)) (node (lf 1543675923) (lf 1466419) (lf 14027448523) (lf 68726725247036)) (node (lf 837756402579759250) (lf 3825655833) (lf 423388398255423514) (lf 3309873)) (node (lf 1351717) (lf 69823216705583) (lf 7181459491) (lf 17046683653))) (node (node (node (lf 1122313) (lf 102266795671606) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 8560262138234951729288) (lf 69826572574823)) (node (lf 10182728842672787832836) (lf 12282388643) (lf 14027448525) (lf 17114579134)) (node (lf 14832607389) (lf 1531963) (lf 14832853197) (lf 3244363)) (node (lf 1368103) (lf 105015911309471) (lf 56631493189671) (lf 13422878792))) (node (node (node (lf 1417349) (lf 126457259802696) (lf 1417349) (lf 1417349)) (lf 8707709976289488486564) (lf 129207314800843) (lf 131407411994831)) (node (lf 3691192343) (lf 103916265447573) (lf 16443449541) (lf 3195149)) (node (lf 12819095707) (lf 855787295844155546) (lf 69825364451407) (lf 3252619)) (node (lf 127005338427555) (lf 104465954111648) (lf 128108608430249) (lf 12080021521))) (node (node (node (lf 1433735) (lf 139653681234026) (lf 1433735) (lf 1433735)) (lf 16040452267) (lf 13758980293) (lf 6577340466)) (node (lf 7969714099905612644488) (lf 252231819058266134) (lf 6308904982) (lf 3195163)) (node (lf 2617548835) (lf 16980091067) (lf 14832771233) (lf 12080685108)) (node (lf 97318121824393) (lf 5167980613) (lf 131407411962059) (lf 16912449553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x221e08f800700d1 0x412444c1db0bb1 0xfc4301488b8666 0x1bac03a488d87e6) (w 0x1b243b186ea911f 0x72c448c00500ea 0x116c1fc48938392 0x225e1ce86b0912b)) (q (w 0xd72444c6891111 0x1aa244cc2b706f2 0x15c4291489b8d1e 0x18ac034489d88be) (w 0x10442e0489f8c5a 0x1ba43b087429143 0x22963b086dc9147 0x229e00280590d8a))) (q (q (w 0x170a454c6c50009 0x1b2c36f48ab8c72 0x1bac456c0590dbf 0x22be3b187028dd7) (w 0x1a2458c2810339 0x1814305825d0906 0x22d62a280689167 0xbf245bc5a10d19)) (q (w 0x47429248b981be 0x38c07088929177 0x22fe24186a0917b 0x2306241825100d1) (w 0x17c2461c2850111 0x17ca462c5910c26 0x182a463c5910c1e 0x12bc46148c9845e)))) (q (q (q (w 0x1cec3b087309187 0x1b242c980048e63 0x120445f48cb8d96 0x23362c785b2917f) (w 0x233e151836b059d 0xca4468c38f07c1 0x235620a84fc91a7 0x1ce22acc4c90ab2)) (q (w 0xb4a39cc6ed0ebe 0xa8c46bc021003e 0x236e14f867e91b3 0x16d2388c75f0e21) (w 0x18fc35848dd8b1e 0xad4195830e91bf 0x238e1c8806891c3 0x1492472c65500e9))) (q (q (w 0x154403448e78a72 0x23ae26988e691d3 0x1acc358849d11c9 0x7d2472c76d0eca) (w 0x1de4476c021003a 0xad4194830c91df 0x23ce1d8889891e3 0x1de247ac5570d65)) (q (w 0x101427448f783ea 0x23ee22f852a91f3 0xc32477c32b11dd 0x7c43bc48fd857a) (w 0xe3c19483da83e3 0x240632286ae91ff 0x240e27e849b0d5d 0x2332482c37f06b9))))) (q (q (q (q (w 0xaf448249078c36 0x1bfe3b186fe920b 0x2426359849d0d61 0x13a237ec7610df9) (w 0x1254357490b880e 0x243e1408088921b 0x1aea488c1db11c1 0x76c2eb49138cce)) (q (w 0x23f61d588fc922b 0x245e2c7863f0b85 0x170248cc58f0b89 0x247631f891b8b1e) (w 0x237248fc3b711e1 0x24863c780230042 0x1a92491c6530d5d 0xa841694925871e))) (q (q (w 0x24a630d8698924f 0x1bca495c6890c09 0xb8a36bc0750dae 0x23ba379c2b706f2) (w 0xe5c189830d037e 0x2432472c2b511ca 0x76c49048ef8926 0x8400f8926921b)) (q (w 0x1de40df88ec924f 0x23f41d5832f0626 0x23641698785053e 0x23b630d869a91b3) (w 0x7c2450c5971141 0x1d43c7826703b6 0x1c0436386e911ca 0x1ac40df856302da)))) (q (q (q (w 0xca41cb830f0d66 0x743b282b511e2 0x15602a876d0042 0x3ec02a88d90ef9) (w 0x156010801f003a 0x1c920f8c8af0e95 0x6fc47b47018ec6 0xa7c1868313065e)) (q (w 0x8400f801d05a6 0x1e7c1db88f10efa 0x1e0406e80d500aa 0x1d64396405581be) (w 0x1d41d387258dde 0x1df448688e0874f 0x15419383250ef2 0x15606a80df0f02))) (q (q (w 0x1772396c1bf061d 0x18dc357476d837e 0x23660bd8104915f 0x249a470c29b0425) (w 0x142408048e58632 0x106c2ea48f7819e 0x249e1c782e4921b 0x1afa46cc33b11b1)) (q (w 0x151c45a492d876e 0x22d602080fa8a8f 0x238a497c32f0615 0x134c29248e38726) (w 0x1cee3b0873a9263 0x24ce297853100b1 0x195c37887530eb5 0x184434c493580ea)))))) (q (q (q (q (q (w 0x24e61db83de926f 0x184c34c493b8fca 0x24fe20884fc927b 0x25061cb836507b9) (w 0x26404b86b30d36 0x22a636388a89287 0x24cc27f86dd01b2 0x20142b487f10992)) (q (w 0xff40d281ad1286 0x184c2d885b30d32 0x1f843ec87ed0b22 0x22c34985090a0e) (w 0x1fe440087a30ede 0x26c04b85870aae 0x9ac10d44dd89ba 0x24ce28387ec84d7))) (q (q (w 0x137236ec6dd00b1 0xcd43f044dd8d1e 0x251619787e49287 0xb424a3c3b70d79) (w 0xc6449d4949817a 0xbf249dc099012e 0x1c74147494b8542 0x10024a6c2630116)) (q (w 0x10944a686cb0e66 0x19c433983e308e2 0x7a43b785c30b82 0x18e42d88673047e) (w 0x1fe42c887fd0c1e 0x1bd637a80c08d97 0x37c17f82a11285 0x250e18a85090fb2)))) (q (q (q (w 0xf942f8826b0bed 0x1b1c3628715000a 0xaa415681af0e0e 0x37c28041838306) (w 0x84c0df894284d7 0x67c04c8095041a 0x73c36987128e2b 0xbf4002826d0da2)) (q (w 0x1e8c3b7867d099a 0x164452870c8da7 0x8fc1338127039e 0x19dc33880f701f2) (w 0x1b4c2808425084e 0x1e8c3b7808b02fe 0x8fc33b442781be 0xa842808183084a))) (q (q (w 0x37c21382ff0cfa 0xff428487d9063e 0x1c542ef87ed07fe 0x7a42c887a30ede) (w 0x1d20c1c5af0fea 0x1d8c36444258dd6 0x76c1978208884f 0x2543fe81830fca)) (q (w 0x1fd40cf87f90132 0x183c2d841838d96 0x1ff4364c5910b5f 0x19fa0c1c1830ff2) (w 0x184c34d46cb8552 0x1f92375c8010da7 0xe3c17447158652 0x14b41fd84f0914b))))) (q (q (q (q (w 0x1bae37587f89287 0x3f415d82b501dd 0x1dc3d380cf05ce 0x1baa07ec097012a) (w 0x1f740d587e1071e 0x1f82375c3650306 0x7b407b494d871e 0x2e43f280df05fe)) (q (w 0xb8c175829f056a 0x3f43ec83270dd6 0x6ac3f0819f09ba 0x24ca07ec1830fba) (w 0x1bae18a80f70082 0x10b24a7c4cb1151 0x16c24a8c3fd081a 0x37c38a495387fe))) (q (q (w 0x6ac3f080b90dd6 0x1c560c187dd01fa 0x3e436381270de9 0x1437581ed0d8a) (w 0x132c26680df05fe 0xa7c15a88db0fca 0x1e8c3b7871505d2 0x67c3fc859109ba)) (q (w 0xc540d587e10346 0x7b60c187dd01fa 0x1f840f683370fb1 0x60c3ee80fd0356) (w 0x1a7c263894283db 0x1fa430986cb0b62 0xe3c1bc87e51002 0x7b41b282df0652)))) (q (q (q (w 0x1f740d587e101fa 0x1fe42c884dd0306 0x60e32485c281fb 0x17020f6c37f0fd1) (w 0x16442d942df8c92 0xb5a362c7f90d3f 0x1b12363c7e1064a 0x3f436346cb81fa)) (q (w 0x20041c783650172 0x1b1e3fc86cb0c26 0x1fe430986a31001 0x137626e86c70c1a) (w 0x1b12363c1e10bb9 0x1f6226ec0fd09ba 0x137626e86c58a12 0x161a375c63b0d5d))) (q (q (w 0x14b42c346f58ad2 0x41406a84fe8e2b 0x255606f84fe9287 0x1a724abc1ab05a5) (w 0x7242e1495986ca 0x25c469495b8b1e 0xc5446848d38132 0x170a468c099012e)) (q (w 0x1ce403a495d838e 0x257e0d588cc8e73 0xd6a4b0c3970d79 0x16a44644963857a) (w 0x259631f86ae9193 0x41a4b3c39707bd 0x24a43fe4969819e 0x25b61b5869c92d7))))))) (q (q (q (q (q (q (w 0x14b42a5896b1001 0x25be264895492d7 0x16c24b8c52d0d39 0x192435749738c36) (w 0x24ec46887e092eb 0x234c3f048d1862a 0x234e18f83250fca 0x1d249dc4110a01)) (q (w 0xbe42e346ed8dda 0x25de307869e85f3 0x19743fe87f901fa 0x25ee208891a92f3) (w 0x180a4bec6370d61 0xe5c358497f8c6e 0x260e32e86ba9303 0xd8a05ac0b5023d))) (q (q (w 0x186c33849858c02 0x262606482e4930f 0x25ca27dc4fb085d 0xf04189498b8b1e) (w 0x263e15182ce931b 0x39437787590df5 0xac278499180ea 0xfc42324993804e)) (q (w 0x1ba63b086e8932b 0x265e2c7859110e5 0x20fa4ccc37f0d49 0x1af24cdc2a30542) (w 0xec487499d8772 0xed4074830c921f 0x26863088670933f 0x23a24d1c49109f9)))) (q (q (q (w 0x159435948e98a9e 0x104428149a5874a 0x4dc45f8068934f 0x26a6498852304ba) (w 0x26ae03280630c65 0x26b6154839d0695 0x10024d7c1db0615 0x26c62d985b90b26)) (q (w 0x18be31780670c61 0xd8c1ad81371165 0x22ce2c785c28c63 0x1a6a4d9c6790a01) (w 0x26cc2e049b586ca 0x26de117835a9367 0xea2451c8a300e9 0x190432180750e4a))) (q (q (w 0x26e626185828e4b 0xd6a4ddc65d0d85 0x102c2ea49bd849a 0x6640cb835a937f) (w 0x125624a86768333 0x1a8a4e0c1910375 0x1d8c39949c386fe 0x271605c82d08e67)) (q (w 0x8b41ad49c786ca 0x99413182fa9393 0x1cd63af87349397 0x1c72495c92b06b5) (w 0x1b7e14780590dbe 0x1a6a213c4270009 0x132427e49cd8c22 0x1d4c37249cf8ab6))))) (q (q (q (q (w 0xbbc48b46e580b2 0x4bc16842ef8d62 0x2f41b982d093a3 0x27562d085dc93a7) (w 0x275e138826f05f5 0x1b024ecc3730d39 0x10444d949db8ada 0x27762ab86be9367)) (q (w 0x1d24efc5690d7d 0x1a4435146e98dd2 0x278e097869c93c3 0xd724f2c22706b5) (w 0x4cc1ed49e782c2 0x27ae023810693d3 0x180a18bc3171171 0x27b622f85a10cbe))) (q (q (w 0x1aca4f7c4730ce1 0x117c29149f18ab6 0x27d6023810493e7 0x26524fbc2bd135d) (w 0xa40dc499588fe 0x6de01481b68373 0x10220ddc0290375 0xec0f244098056)) (q (w 0x79e01d81e683cb 0x3ba0dec0290379 0xe407640ef8072 0x230e01e88c281db) (w 0x122025c0370095 0x26414e4049806e 0x34e01380d2853b 0x132262c09b0989)))) (q (q (q (w 0xf420f404d806e 0x108601e8420883f 0x12ea4e0c24d1381 0x7402144bb8126) (w 0x11600e80448087 0x100225cc0930971 0xd420b44018046 0x74601981d0882f)) (q (w 0x73a0e6c0330399 0xc407241cf8066 0x6be01081ae81cb 0x302147c091051d) (w 0x7c05f40c1803e 0x5b6047816c817f 0xa42149c0910525 0xcc44cf42918122))) (q (q (w 0x24963488924933f 0x224a450c6391141 0xc445e48938066 0x1c9631f8724917b) (w 0x12366c6cd0009 0x1b4400246cf8d9e 0x1636a80048da3 0x16236ac6e300b1)) (q (w 0x1b9c02c46e18dc2 0x1b8e377807480b3 0xaca03ac6f100e9 0x1d8438642b38e42) (w 0x1bbe3b0872a8dcf 0x1c5a378c7630e11 0x1d8c39e47098ec6 0x1c5e3b1874a8e1b)))))) (q (q (q (q (q (w 0x1b6a390c7630ea9 0x1d7c37b46db8ebe 0x1c2e3af870a8def 0x1b3a366c75f0d99) (w 0x1d6436a46cf8eb2 0x1b8e3ac86e28dab 0x1b42395c7530e81 0x1d4c03a46d18ea6)) (q (w 0x16397800480eb 0x6202cc72f00b1 0x20400c40398072 0x1cbe3b380188103) (w 0x62016c02d0031 0xec00c4037806e 0xf601e80188077 0x6203ec07d0031))) (q (q (w 0x1e9400c407f80fe 0x1d063d380188e7b 0x623a5c7c30031 0x1ebc00c47538f76) (w 0x1d663e380188eab 0x623afc7ab0031 0x1efc00c47618f66 0x1d9e3e580188ec7)) (q (w 0x623d2c7d50031 0x1edc00c47a78fa6 0x663e780188f57 0x222006c00d0111) (w 0x44044400f801e 0x2263b580888023 0x112021c02f0085 0x2340214045805e)))) (q (q (q (w 0x11604680448087 0x122025c0250095 0x940264049804a 0x1dae01489c0809b) (w 0xb2397c01b0e5d 0x9401b402d8ed2 0x1cf63b8873c806f 0x2223a0c7730e81)) (q (w 0xeac48240898ee6 0x1d2e3c6874a8f5f 0x1d523a9c7870ea5 0x1e443ac47558ef6) (w 0x1d7e3bb875e8eb3 0x1d8a3b0c77f0ec1 0x1e543b347638f12 0x1e963d087a48ecf))) (q (q (w 0x1eaa3cec79d0f4d 0x1e6400c47a78f06 0x1eae0d488cc8033 0x1ece30182510c15) (w 0x6da3dbc46107f1 0x1eee17382e504b2 0x1efe30187b30c69 0x17143e1c4f905fd)) (q (w 0xec2ee47c78cfe 0xac27547cb807a 0x10143df47cf804e 0x33c08047d387e2) (w 0xaec26b868c8fab 0x203c06f8842920b 0x13604a804c9383 0xb9417582b9036d))))) (q (q (q (q (w 0x27e6201843c812b 0x3b24fdc4070879 0x169c34649fd82ca 0xae434649ff89aa) (w 0x9c1734a018b52 0xe743594a038052 0x186c309887a940b 0x28262c885b0940f)) (q (w 0x21fa505c6130b61 0x58408f4a0d9412 0x21243758846941f 0x184c43f4a11940a) (w 0x165c0c14a0d941a 0x108625684208307 0x284e25684a907f1 0x285630587b30461))) (q (q (w 0x177250bc0870952 0xa0c0ce4a1983be 0x1040fc4a1b84fe 0x184c4234a1d864e) (w 0xc7c18e8806943f 0x2074193880a9443 0x37c2814a219442 0x3441c682e49447)) (q (w 0x8bc3184a258d26 0x28a61108606944f 0x2072515c2a905f5 0x20b2516c81b0632) (w 0x28b6516831d0646 0x19fa517c6ff111d 0xe4c44f4a318b1e 0x43a519c6a10d4a)))) (q (q (q (w 0xa8c33f4a2f945e 0x21a432e886a946b 0x1d2a51bc58f0b22 0x1fc4008800d001e) (w 0x227c47186a29473 0x28ce51985550aa6 0x1abc24d8739082d 0x21fa20bc035073e)) (q (w 0x1ce63d088051466 0x229a51dc0a50a3d 0x164433f410d821a 0x1ce63478738947b) (w 0x109251fc6890619 0x19d2520c3a1073e 0x12bc20f4a438516 0x291e1ce82fc948b))) (q (q (w 0x2926226873b0db9 0x7e40fb817f03a1 0xd9c0d382ce83a3 0x7140e18890834f) (w 0x2936267867e9497 0x1f142124a4f8b3a 0xe843594a518fe6 0x29563478a3294a7)) (q (w 0x16d444784771159 0x296626886cc94af 0xc8c0d3c2a3034d 0x297631d889694b7) (w 0x283a52fc59b1121 0x12a44ca4a61815e 0x299644f86a294c7 0x26a635289a90d41)))))))) (q (q (q (q (q (q (q (w 0x12242948a6109e1 0x26a41c988e3117e 0x299e0d585b894c3 0x295a534c1ab131d) (w 0x6ac2c7895f0caa 0x1a941b28a6894af 0x10c6020843094d7 0x29b6008800d0075)) (q (w 0x7ca537c4c70cfd 0x7e2538c26704de 0x8c2539c08d0122 0xa241ef4a75832e) (w 0x232e2ca88ca94ef 0x20e253cc49b09f9 0x29f641b8a7b8c76 0x29fe41c863f1069))) (q (q (w 0x2982540c591106d 0x150435086a509a6 0x158c4814a618d1e 0x2a0e1918a689207) (w 0x3da542c1870699 0x7600f801d00aa 0x140c27e80a701c9 0x3960078754814f)) (q (w 0x2a1e29986d50e9d 0x442544c26503ed 0x1aca052c14b014a 0x1d82088c34b0a22) (w 0x1f840068011001e 0x1f86313869a8297 0xaa45234a8b86da 0x23bc24d842e948f)))) (q (q (q (w 0xe841cf888e951b 0x290e3238a42951f 0xdb434d823d0691 0xa8c1b48948847b) (w 0x8740c381f49293 0x2a4621787ea830f 0x2742549c8cb0cfd 0x226a54ac2a306d2)) (q (w 0x1dc1b28465113e 0xfc423f82d1010a 0x2e409a80af023e 0x13a427689310a46) (w 0x1a3c26985411326 0x4d405780d2952f 0x164c2de84169533 0x13f220bc67f09fa))) (q (q (w 0x109c265867f07d6 0x6ac0fa43eb81b2 0x14a22dec02f0066 0xe7445c4a9b82c2) (w 0x2a7e2648a30953b 0x102254dca9b0a45 0x22b2550c3ef086a 0xc861908949034e)) (q (w 0x23b2551c4c90cfd 0x188c3394aa586d6 0x132c27e4aa7851a 0x2aae296896c9553) (w 0x21e2556c28f0ced 0x10345544aaf8b1e 0x2a0e1b58a829553 0x2ac62928a9909e1))))) (q (q (q (q (w 0x1ccc45681a91361 0x2ace23f84088e67 0x70c2e14ab587e2 0x188c34d4ab78b36) (w 0x1b8255dc36d1573 0x2ec4654abd8e6a 0x6ac30e82d30b66 0xa8c560c321157f)) (q (w 0xc8c3cd87ff0fa2 0x2a3c55f8a409587 0x1ffc3e882a30ac6 0xc8c4a48a5b0f36) (w 0xd9414483d6951f 0x12cc5348abf8cea 0x156c43785390b06 0x1ab41cb83230aae))) (q (q (w 0x205c198850d02f6 0x29a6547839d1096 0xa8c2b28ac1111d 0xc8c3cd87ff0fa2) (w 0x6ac0c3834e951f 0x11429c89310212 0x223c43786db0e12 0xa8c2b2855b0dda)) (q (w 0x1ffc3e885570846 0x191c5478a5b0646 0x29a448486b10c76 0x29a62838a96830f) (w 0x68433f818b03e9 0x3e421783eb09f2 0x2524190816d096e 0x62e19182a30082)))) (q (q (q (w 0x102c1f5c5e70ba9 0x1bec43e85a1014e 0xe7c3e883a10dc6 0x1c140c588770ffe) (w 0x18fc32286e3111e 0x1bac1d0839f0c6e 0x1f443598a050d5e 0x2194440879b0ffe)) (q (w 0x19c423b8430814f 0x62e3568a41096e 0x5b425b84fb01f1 0x1b8c44787050642) (w 0x158c0c586b10c8e 0x252402081a70aca 0xc86382816c8317 0x1e6c3ff87d10315))) (q (q (w 0x2afc168418b8646 0x41c2c180b90966 0x212c19885090a72 0xa8c1cb839d0d5a) (w 0x21bc40b817b0aae 0x116426244f98ab6 0x14e4291858308be 0x18ec43e850909a6)) (q (w 0x156c43784f90d62 0x5ec2ab83231102 0x2194053818b102e 0x62e530886c814f) (w 0x13e63cc87fd0992 0xa8c19f86af082e 0x1acc21183a10ff6 0x152c53544179102)))))) (q (q (q (q (q (w 0x132451e44fb8d1e 0x13ee19184fa8df7 0x5ec1988a7703a1 0x1c445618817008a) (w 0x1914376888f0db6 0xe841cf884b0c7e 0x1acc50286af072e 0x13ec3e887ff0646)) (q (w 0x62a0e8c423082e 0x1e643fe833f0ab6 0x105e2cb867e8317 0x1a9236dc18b1101) (w 0x1e343f884c311c6 0x141c2a58a690b02 0xc8c151833f0d1e 0x11636c80448f1b))) (q (q (w 0x14023f8c63b0d61 0x1e32534c0350062 0x1a923c6c5570ab6 0x29de3478a6b8a96) (w 0x74436d878d030d 0x16341f58874830f 0x13f433f840b0822 0x18dc431833f09f2)) (q (w 0x22040c582a30d5e 0x26c4b5858a8317 0x152c27941d1812e 0x29ca1f5c0270056) (w 0x191c35844f98356 0x19d23c6c39f0db7 0x29a547c0930122 0x61c026818b09f6)))) (q (q (q (w 0x29543758824814f 0x61e413877b0fba 0xcfc2ad8a611041 0x61c3bd87dd1052) (w 0x25da053c0a71052 0x128c26241878356 0x107a0c5c5850b16 0x161227dc3f5094e)) (q (w 0x14c45204a9782f6 0x2a0c0534abf8a5e 0xd242f586b09507 0x11ee25b847a8bd7) (w 0x872560caa5104d 0x2b02561c1810476 0xf6a053c0a71506 0x2b40694a8382f6))) (q (q (w 0x5ec19881069583 0x2b1e2af86ae958b 0x2b26013802b09e5 0xe2565c17b020d) (w 0x2852566c00f0022 0x165c4554a158d12 0x2ec15382d09157 0xbf413682fe959f)) (q (w 0x2b4e0aa888e95a3 0x16943b34ad58932 0x9b448b4ad78b46 0x2b564568ad495b3) (w 0x16c424c84710971 0x2a3c33886e90e86 0x2b640aa858f0c36 0x126420880350d62))))) (q (q (q (q (w 0x2b5256cc63f0d5e 0x2b642e04ad5806a 0x19fa56cc58f0c7e 0x1f8256dc595054a) (w 0x11bc52447e186e2 0x14741f685ed0abe 0x270a1f6c67f0a32 0x11ac200446f8d0a)) (q (w 0x17b61e0835a8abf 0x29262d9867b059d 0x1cce25c87330e89 0xd8a56ec1590b05) (w 0x224256fc35d049e 0x1b32570c413082a 0x71c2cc82ff01c2 0x2b960d6869e95c7))) (q (q (w 0x62573c4a90a51 0xec435f4ae98c36 0x2bb632e86bc95d7 0x1e82577cad90eb1) (w 0x16544544af1925a 0xc7c17e4af38b26 0x14b44c94af581be 0x9c2a584f09327)) (q (w 0x1a2c3428af78056 0x2bee0d585b295f3 0x264a57ec17b07bd 0x18124c9c68b0d0a) (w 0x275c3584aff845a 0x1c5744b018746 0xc42581c00b0012 0x1a6a582c1d70766)))) (q (q (q (w 0x19a40444b0786d6 0x2c0c4c986989613 0x277e1d889de9327 0x1e72585c299050d) (w 0x2c00480071326 0x5ec28680fe9327 0x1ad2586c027004a 0x264a35ac6450ac6)) (q (w 0x9e414e499395f2 0x14ac264874a95f3 0x131c0058009000e 0x1e1c44382a9082e) (w 0x1e0c3b9805d0762 0x1c3ac84ab0962 0x199c00580090f2a 0x224331806100be))) (q (q (w 0x1861bc835a80bf 0xaa415087530efe 0x264c0058009000e 0x12c402f86be8ee7) (w 0xec43a9405f8112 0x2400382a90ee6 0x280c3bf47738016 0x221e4c983150632)) (q (w 0x280e1d8837f06b5 0x24a429685070f9d 0x25743bd820d0bc2 0x1d6401280290f3a) (w 0x2c00480070032 0x264c263868d0d1e 0x105c3ac47cf8c6e 0x1dcc00580070012))))))) (q (q (q (q (q (q (w 0x1d642cb85ab0f9e 0x19943ca80070012 0x19a413c82830016 0x17e3c1805f04fe) (w 0x16ae1dd856f0d7d 0x1c9c1ba405f80be 0xf3c2c247738daa 0x1f3e02f86ba8f2b)) (q (w 0xee41dd856d0111 0x17e02f86bc961f 0x112a4acc95906b9 0x2c3c02f4b1187ca) (w 0x94565405f8f9e 0x11e454347cf804e 0x25b411e8111152a 0xaa43b8801b0d36))) (q (q (w 0x13aa088c36b073a 0x442564cac90d06 0x872088c7a10632 0x1a6c1a481c10bd6) (w 0xba419a83650eaa 0x24003802905ce 0x8f44c980270016 0x1c6434982a9073a)) (q (w 0xbec4eb815300ea 0x1ac4502890905fa 0xe7415487710ed2 0x70434988868383) (w 0x17c088877f0f42 0x2bd2088c7870f06 0x1e840e0c39d0552 0x1a3c28483ea847b)))) (q (q (q (w 0x1e7411e83eb8eee 0x44400380090016 0x4463c1805f0f0e 0x8f61bb86d50e4d) (w 0x240058a770f39 0x134c27845eb800e 0xac01385410e4f 0xdfc2f548878d1e)) (q (w 0x1c004800b0f3a 0x24a400c45eb8222 0x17ac0058009000e 0x9c26384ea9597) (w 0x2c343bb4af58056 0x1f3a586c0d501be 0x2c342804b0f8676 0x9421f840b15ea))) (q (q (w 0x177c5774af58056 0x1c00c850715ea 0x2bbe296800b0012 0xe8c25a84b70849) (w 0x1abc358867102aa 0x2bd63b887690036 0xe94586c0db05f9 0x1c6c2398aac9627)) (q (w 0x275c44786e9115a 0x186c3f08af50c8a 0x274c3b887690036 0x2bd615083191626) (w 0x2b221b8c3711571 0x2ae6296802b004e 0x14243af8af50f31 0x7a40058009000e))))) (q (q (q (q (w 0x1e0c55c8aef0f12 0x2b2c02f87a10bd6 0x35c05d80aa8bd7 0x19fc56d85931152) (w 0x1e2615087690036 0x1424044815d01fd 0xd74247822d02f6 0x2b441cb888f06b6)) (q (w 0x22a4456809f05fa 0x16542c984750ece 0x1a5c57d8a670b22 0x2c004801b000e) (w 0x1dc43b48027004a 0xd9416987e11326 0x6ac15082cf06e6 0x13aa012c7770632))) (q (q (w 0xfb43a5853909a6 0x1c05f85090146 0x9c00580090036 0xb4c3bb87710056) (w 0x1a6431286e10dee 0xa8416783730ee2 0xae18c87e10036 0xac044c0a1021d)) (q (w 0xb4c19f86fd004a 0x6ac15082cf06e6 0x11d434c40258632 0x28e3128a670057) (w 0xe9417e81530d65 0x28744e5829081ff 0x16d430d83e70802 0x43c3c4867915f6)))) (q (q (q (w 0x1cd407f80250176 0x1b74370871d0dfa 0xb3c1b980a3115a 0x1dc400d87e105a6) (w 0x6ac18c82a1067e 0x1e242638af6804b 0x1bf405d810f0d1e 0xb4c167812d01fe)) (q (w 0xfac18c82a10356 0x1c004800b0f3a 0x54e25385dc821f 0x19dc47784290971) (w 0x2c00480070032 0x90412481f914ce 0xb3c096837700ae 0x6ac18c82a105a6))) (q (q (w 0x9408787430e46 0x193c3744025867e 0x17ac0128754821f 0x1e840058009000e) (w 0x96088878300be 0xba202fc63b118d 0x943bf83790d26 0x4444c980270052)) (q (w 0x158c20784fc804b 0x8b41e183628223 0xfb613d860487d7 0x1a622f5c6671611) (w 0x5ec1eb464f8a5a 0xa0c0f246978662 0x51c0a486b28e87 0x148c25886028f07)))))) (q (q (q (q (q (w 0x242f587428f13 0x1d0e1db89dc8bd7 0x9c014869305cd 0x142458740279326) (w 0xc8c3bd83250eee 0x2418a80270ec2 0x2a1a014c0070016 0xf0435e477b8c4a)) (q (w 0x27762ad84fe8f33 0x19da396c0d50e59 0xd943514ab98852 0x1c004800b0f3a) (w 0xff42c985b49593 0x2bbe32486b09597 0xc2c18783b501d9 0x944c9800715eb))) (q (q (w 0x1a743bd8b0695ef 0x221c3ce87e106d6 0x25243d089f10e96 0xc343c38397076e) (w 0x264c3b8801b11fa 0x9c3b08029004a 0x1dee0058009000e 0x1e724a4c4c913b9)) (q (w 0x1d2c44389311556 0x2c00480071292 0x1d84012878715e2 0x24003800b004e) (w 0x24c42968958804f 0x1afc3d089490e96 0x57401387af0f3a 0x35407689fd0612)))) (q (q (q (w 0x264c3af8af70ef6 0x2c0048007004a 0x9c28487ce804f 0x79414183ec804f) (w 0x1dee39b840087db 0x248a3c3cad90031 0x29c3b047cf8ac6 0x25660058009000e)) (q (w 0x27761b980bd05ad 0x11dc00d8a570c52 0x1c8432481ab11ba 0x1dc43b48655111e) (w 0x1f84443879c8c53 0x1c860058009000e 0xe9a314c63f0c51 0x18a42e186b1038a))) (q (q (w 0x1dc43b489590e42 0x1d5457d802505da 0x24003858f0ec2 0x15943a586298016) (w 0xcc43af85630ab6 0x941948029065e 0x2c0048007004e 0x100405e8abc92b3)) (q (w 0x269c28180f50826 0x18a439080dd0f06 0x237423b87710036 0xa457d87cf12b2) (w 0xcbc3aa81ab0b1e 0xca43b083310ebe 0x240038027004a 0x36457046298016))))) (q (q (q (q (w 0x252456d84fd01ba 0x9c4314874b0992 0x6c4ac86b30d5e 0xcc43af87710ed2) (w 0x9c01283290ec2 0x18a60058009000e 0x2b84189826103c9 0x6c27f84fd01aa)) (q (w 0x264c3b887690012 0x920f2c5bb004a 0x3740f247218e86 0x19fc153872109fe) (w 0xedc2c784c915b6 0x17ac35e41e5804a 0x1c4c980ed0626 0x1afa2f5c025076e))) (q (q (w 0x941db85eb0ae6 0x17ac0f2874a8bd7 0xcc43af86290f42 0x941948761065e) (w 0x2c0048007004e 0x17ae2b086b283cb 0x1aea314c5310d39 0x1a3c35147218ad2)) (q (w 0x2400580070f3a 0x16cc3068b030e87 0xcbc3aa81ab0cf6 0x240038027004a) (w 0x229a3c1c3650016 0x16cc2ca85930146 0x1dc43b4801b1606 0x9419787550356)))) (q (q (q (w 0x2c0048007004e 0x155c4f88af08f43 0x11ac28e85170686 0x1ca4370837708ea) (w 0x16542c986d10d9a 0x1da400d8a670b66 0x1d2c0d580250ee2 0x2c004879d110e)) (q (w 0x18345644343800e 0x1e843ce868f0686 0x9c012832f0eaa 0xd0e0058009000e) (w 0x16843b4c68f0d19 0x61c30d87670f3a 0x28740fa82630522 0x1c7439a84010082))) (q (q (w 0x11dc1f388ad0dc2 0x131c33c85b30b6a 0xb4c05e80bb0686 0x264c3b8801b0f06) (w 0x1d540d581e50f22 0x1c0138025065e 0x6e014800b0012 0x1c3ce837f0e85)) (q (w 0x183458180090016 0x263c33d87530b66 0x1d540d5801b059e 0x940138029065e) (w 0x6e003800b0012 0x3b20f2c55b0dd5 0xa241ee429182ba 0x56418981bf03e6))))))))) (q (q (q (q (q (q (q (q (w 0xdfc3d7812102ba 0x264c02e8007110e 0x1e7202ec0250756 0x296c3a9805d0fc2) (w 0x24003832f0eaa 0x9401380290016 0x1dfa003c01b035a 0x9401380070652)) (q (w 0x16843308afe800f 0x1c19887768013 0xc42003c025004e 0x6e1db800b865e) (w 0xa8c3d3898d0ea5 0xec01c829f0542 0xeac4fb4025800e 0x52407a4027865e))) (q (q (w 0x170a014c0dd09fe 0x13fa02ec1c514e2 0x13c20a4c5010932 0x1504269889b138e) (w 0xf9e0038a328687 0x18dc31f87cb0eb1 0x168432e85dc88ef 0x1dc62498ad28e87)) (q (w 0x1dde18c82a1059d 0x29aa3bfc55b0d5d 0x11da3c1c691071e 0x9341184477800e) (w 0x1e8609b811e8f23 0x1ebe2a586850d41 0x142c443c2d901a5 0x26ac20384e909e2)))) (q (q (q (w 0x97434586850c66 0x1d043528a55114f 0x1c2a587af0d0a 0x264e2ef85d892b3) (w 0x152c276813d0d49 0x1a924e3c68b0d0a 0x10244e3889f114e 0x1a143a084e90912)) (q (w 0x1c2a587af0d16 0x271e2448408914f 0x271c278813d110d 0x229c3d7868b0a12) (w 0x2564342854b0d4a 0x26c04b86f48f5f 0x221e003889e8deb 0x2302034c00700d1))) (q (q (w 0x1c2a3489f800e 0x229e00388e28a8f 0x23a2318c0070c61 0x1c3e548c1800e) (w 0xf6003803c8f97 0x20201dc0070075 0x1c01c4081800e 0x1f6003807c8073)) (q (w 0x289a03fc00700fd 0x1c53048e3800e 0x25660038a6c91d3 0x29524d4c0071351) (w 0x1c53249fd800e 0x1e0038acc944f 0x2bd2519c639106d 0x343af4a558d16))))) (q (q (q (q (w 0x295e3ec800f0022 0x296e2698ae71261 0x298606480d10241 0x225c17d86370ed9) (w 0x842dc476d873a 0x1a4c1724a658046 0x1a141704a6b819e 0x120c31a42e185d6)) (q (w 0xbae15c82b7142a 0x3c00680110f4d 0x19a44ce4a6d8fca 0x254e31289529557) (w 0x28ba55ec1d90bad 0x147c28b814d024a 0x133e2678a58829b 0x28be245813f00d1))) (q (q (w 0x1b7252cc5ad0cfd 0x1a6434e862106de 0x1b6e13286da9593 0x2b3616182c50f4d) (w 0x17e412d88b10c61 0x1b5c3ae48b18b52 0xe041c1806895a7 0x2b9e15b82e30703)) (q (w 0x2aca578c22f0c11 0x19f43e1488d911a 0x2ace30785f08f87 0xf5a57ac393110d) (w 0x65c09981b703f6 0xb84185835b06ba 0x2bde03183ab0652 0xeac57b81351131)))) (q (q (q (w 0x16d433d82d295ef 0x1a4c06784ec95ff 0x41405680ee9607 0x1b3c1594b09820e) (w 0x1b3e06a88f08567 0x1022478c3f3138d 0x4742944b0f87e6 0xfec2c689729627)) (q (w 0x168426e4b158ffa 0x132449f87f509e2 0x141c3f685691472 0x1a0403c807700f6) (w 0x1a0427485570d0e 0x1ff258bcb150d0e 0x2c5c40287f515b2 0x2c6630985b2962f))) (q (q (w 0x16843fcc7f901fa 0x2c5e2c681d1162e 0xb5a3fcc58d0ff1 0x2c3a4f1c37313c6) (w 0x3242788b1b8a0e 0x1d04343868100b6 0x2c763fc85a70b52 0x2012499c4111265)) (q (w 0x6fc2ad83130782 0x1f9449985c509fa 0x1634264867f0542 0x19fc15187e90d12) (w 0x2b44988a390992 0x1a042c684f1015e 0x169c3a08b170d0e 0x16a458a85a10fea)))))) (q (q (q (q (q (w 0x1dc58e814b0ff2 0x13b23f4c07b00f2 0x13a23fcc6870d02 0x1a1c3f48681162a) (w 0xa8c0f647e992d6 0x14a42fe83430d52 0x3240a58325015e 0x1f6403d807900ee)) (q (w 0x16a42d387410186 0x1a1c27884e909ba 0x1a043f488010a96 0xc4c1db880483db) (w 0x9ac0df855b0fca 0x104426485c509fa 0x1a242c685070fda 0x1d0406187d9015a))) (q (q (w 0x16843fa85a90b4e 0x152c27484f109ba 0x1a1c34087e91002 0x1e403d81ed1472) (w 0x74402d8b1b00ee 0x7b634786a080b7 0x24fc3f643438a96 0x161c2ab81d10a0e)) (q (w 0x28e4264809b012e 0x1e403d854b0dea 0x52a26ec7f500ee 0x1f941c782fb0542) (w 0xe5c03c807700f6 0x19744ea81bf076e 0x13f420586cb15da 0x74426e88d10aae)))) (q (q (q (w 0x25c2c383430c1a 0x1bd451c84c90136 0x1dc03c807b0a96 0x137434786a489bb) (w 0xfec23d44dd8a96 0x2f427886e10a6a 0x1d34045876f0172 0xa4323888e817b)) (q (w 0x2f4168867d0d5e 0x1ff439f8901089e 0x6b42f484270d9a 0x22c3b780fd034a) (w 0x2aa430686950f46 0x1f643f68a49159e 0x744284850709a6 0x20141a1860d0aae))) (q (q (w 0x1a3c35283650a1e 0x137403d80770aea 0x26c04b854b0b0e 0x152c34786a5129a) (w 0xa446986c48053 0x1184291402983a2 0x124c24e8670817b 0x113e26d88ba81fb)) (q (w 0x26ba23dc49d14f1 0x90433944dd865e 0x1ac229ac6230d36 0x25f21d1c6470746) (w 0x25e42ee45fd872e 0x1a744a086b28d8b 0x13fa365c099012e 0x1cfe35986f582a2))))) (q (q (q (q (w 0x24fc3fa805b0d89 0x13f420585070fda 0x1e451c84c90aae 0x161c03d80770aea) (w 0x74404d809712d6 0x52c0d0842680b7 0x7dc145891f111e 0x1f74193804103ea)) (q (w 0x103c02d81bf03b6 0x35406e80d90fea 0x24fc27e8aa90fca 0x13243fe895509fe) (w 0x1dbc03d8a390aea 0x1e8c045807900ee 0x25c4b585870aae 0x1fb428487d90136))) (q (q (w 0x1f7202dc1d10a0e 0x3d402080df128a 0x2a1c097812b01f6 0xd9434d86210c46) (w 0x1b2c1ef83dd062a 0x1fb404c808b0ede 0x1acc1cb850f0a0e 0x7442ab85090fb2)) (q (w 0x161c02d8569100a 0x200404d809712d6 0x1812014c7fd0052 0x14bc456405b8cde) (w 0x156c49f40778a62 0x14244b440798992 0x22e0c781b680f7 0x16cc1b2819f05c5)))) (q (q (q (w 0x25e30985910da6 0x2660f081bd0339 0xc5a04dc01501a5 0x67c2d940d38542) (w 0x22ca0e8c5910c1e 0x7de32a86b104da 0x196a145c3b7125d 0x5fc2d9431795a6)) (q (w 0x1c6c147440f8b2a 0xbfa27ec1cf0dce 0xec435e45758542 0x1b1630d895e8c27) (w 0xce428580cf13d5 0x1b9e0e9830a8d97 0x1aa23a0c22f0c09 0x6da1c2c691070a))) (q (q (w 0xfd450a474d8322 0x1e8e1db830a8edf 0x1f66067833905cd 0x28aa3eec015023d) (w 0xca43d147e5873a 0x1fa615482fe8f47 0x243a3f6c00f12b1 0x3c3e547f58052)) (q (w 0x1ff6014800d0022 0x1ff2148c0b10521 0x443ac4801921a 0x2016014800f001a) (w 0x22ee21f84a10881 0x1e42468c5a115ad 0x9ec53a41918322 0x17b615e85ec8f23))))))) (q (q (q (q (q (q (w 0x2c122afc3e50abd 0x16a457848d3865e 0x24163498904921b 0x1dc2487c5a51431) (w 0x165c16f47718126 0x24ce2588a1685bf 0x29424a0c5911565 0xfcc3e949458f1e)) (q (w 0x25360198a4a8fa7 0x29a4acc03515c1 0x24c399496b83d2 0x185630a8ae48e67) (w 0x1fb23b6c2a90ed9 0xa0e14187ed8052 0x1e724bcc1631185 0xa40078011001a))) (q (q (w 0x285e0bd858892fb 0x267250cc6650d79 0xf1c50c499d8cca 0x1a0411686309433) (w 0xc2a525c0290d0a 0x28cc41a4a5183ae 0x163c2d84a339072 0xa4006800694eb)) (q (w 0x29e6058811e800f 0x47a559c61b10ad 0x4e629585230272 0x1192569c1ab103d) (w 0xaa441644818902 0x16445054ad7905e 0x2b861dc814a9417 0x47403488b100fd)))) (q (q (q (w 0xa42308459022a 0x1acc0a885049163 0x9641ad45058aca 0x22c430282851436) (w 0x52c03487610456 0x1a0422f845908c2 0x47408a811b0d0a 0x2c2c0de48b18052)) (q (w 0x148c41941bd831e 0x2b960eb892e9437 0xc0a578cad91071 0x19c2582c39d0552) (w 0xeec5704b158966 0x145c0a7808895c3 0x14b450d40898a3a 0x105c49b85f10a26))) (q (q (w 0x20d42cb86110d06 0x199c25582a9106e 0xec40a5882f0cc6 0x20ec31b82850776) (w 0x53e41686bb1072 0x105e0e381c9035d 0x53e34783b7029d 0x20bc1548a311069)) (q (w 0x15c441984c90762 0x20b2289c14f15c2 0x144e289851d876e 0x144c2ee83b10f21) (w 0x1ae4340860b0f66 0x53c57084a9095a 0x1e461548a3c8a27 0x20cc26483b1105e))))) (q (q (q (q (w 0x20dc0a78ae10ae2 0x20b20a7c51d0a26 0x192441b4513863e 0x53c2fe883c8a3b) (w 0x20f41cb88f49437 0x2c5e3418525029e 0x87456185950b6d 0xecc41682a9069e)) (q (w 0x18bc2f488b1105e 0x4c4299805708ea 0x424306869b0d32 0x1c2434185570a46) (w 0x1acc2b2888f0e2e 0x20ec48487b10fbe 0x57c0a582610d1e 0x27c44198539162e))) (q (q (w 0x9860a7883d072e 0x9f4130860514f9 0x2c5c358815f0296 0x27c44198a1b0a72) (w 0x53c41e83970d02 0x16de34188e684c3 0x27c2458c9f11065 0x239e0a7883d072e)) (q (w 0x20f41cb8a7b0d61 0x117c4584a1b829e 0x1a0450d88370c06 0xe5c358863704c2) (w 0x20ca458c14f107a 0x98434188e713e6 0x14b41cb86b30aae 0x20f4458860d0d32)))) (q (q (q (w 0x1ac453e883b029e 0x1a3c0a7883d072e 0x9860ae8a78829f 0x3b2458c6690d85) (w 0x21c20f88e7802a 0xb0c3b049f38106 0xfd42314a1b858a 0x9f411843f5894e)) (q (w 0x180c30385a914f3 0x34008875294f7 0x8c2561c029001e 0x2c5e304860304fe) (w 0x1a258dc53f0a51 0x2c7601485490a9a 0x13b427885070811 0x279e0b389e6963f))) (q (q (w 0xc3c2ec89790bad 0x4407249798052 0x221c30240e58052 0xcdc04a4b218052) (w 0x96c17040958196 0xa41c040cb84ba 0x122424584f08703 0x1af414183129647)) (q (w 0x2c9e12c81ba964b 0xe258cc5911631 0x135426b82e70362 0x1a2594c6930d16) (w 0x14fe01485430a7e 0xd74113811500d1 0x150e014868506b6 0x1a2443c029110d)))))) (q (q (q (q (q (w 0xa446140698052 0x12e014804a9187 0x227a024c0290091 0xa42a3489f8052) (w 0x229e01488a68a8f 0x2302318c0290c61 0xa400848c18052 0x36014800c8023)) (q (w 0x238a007c029001d 0xa447448e38052 0x26a601489a891d3 0x289a4fec02913f9) (w 0xa41f34a278052 0x2b9e0148ae687cf 0x2bd2517c029145d 0x88c1ad40298052))) (q (q (w 0x1ac4484893495eb 0x298653082e8926b 0x1a2595c4450849 0x1a2596c389070e) (w 0x3a1bec37d06f6 0x1dc564422b8456 0x24242b086e9111e 0x1de3c68abb0d66)) (q (w 0x2aec55f86e91591 0x191456343a18742 0x1e3403b83a1157f 0x175c52285d880ef) (w 0x29160d882e28743 0x5cc1e480e902d1 0x8d6127823482d3 0x93e52a81d30075)))) (q (q (q (w 0x1a252ac38713c9 0x24c4291811508b2 0x1a2564c4d3158f 0xc3a597c38d0716) (w 0x19440874b3183b6 0x180c0cd8230821f 0x9d414e419b8c0e 0x249e34889268ca3)) (q (w 0x2cce2848b1d09d9 0x7d259ac2530539 0x3da59bc3270082 0x276a59cc3270082) (w 0x276e0f187ed0cce 0x26be15a832b135d 0x1a385c70b0dc1 0xc3a59dc6610cbe))) (q (q (w 0xad419483b3000e 0x3a59ec3b50fea 0x2cfe2588167050a 0x2d0600680110f49) (w 0x2d0e0b384b1050a 0xd725a2c97909b9 0xcbc5984b478756 0x2cfe59f8b429663)) (q (w 0x22225a1c0e90621 0x2732444c5df0832 0x42c0864b4986d6 0x4360da82e08217) (w 0x14a24e2c9c509e1 0x2d2e2698a5b132a 0x2d3614c83b307bd 0x2d025a7c61b0b65))))) (q (q (q (q (w 0xe6c4474b41801e 0x136405e4b518732 0x2d4e44982fa817b 0x2a1a5aac473150d) (w 0x1a6425b81310482 0x186c33986710d36 0x18dc39e872f0a1e 0x18ec468875896af)) (q (w 0x148a23bc4770c7e 0x1b2443e4b5989a6 0x25dc43e4b5b9102 0x2d7e3598a0c96bb) (w 0x2d7a5b0c19f0b71 0x148c5ad8557072e 0x134c1d883fb121a 0x2d7e52d83511136))) (q (q (w 0x127c20484390b01 0x296c5af84530a42 0x10444314453802e 0x67c2da4b5f90ea) (w 0x2d96506888496c7 0xb8a5b3c33714d5 0xca41714b698d26 0x165c2e14b6b965e)) (q (w 0x20dc450883096db 0x281c2d84b6f906a 0x47c52d4b7196b6 0x5c009840900ca) (w 0x47a5b9c08508a6 0x6cc0344135826a 0x2dd615f8b6b01a2 0x2625bbcad910ad)))) (q (q (q (w 0x160a04cc2bf0bbe 0x296c08f81330ace 0x10e421b80850026 0x1812229c45316e6) (w 0x3a5b9c28504fa 0x183c4404b79875a 0x3a5bdca0710fa 0x6725bec3c3078a)) (q (w 0x2d8c0ce4b7f8452 0x243c3408685132e 0x102421c843509da 0x2d2c08f813500ca) (w 0x134c00b801307f6 0x9f414082850106 0x2e042d48b729703 0x21fc36488829703))) (q (q (w 0x59c0af89309707 0x21dc4508880970b 0x3a5c3c86510fa 0x2e062298b851702) (w 0x2e042298b8516f1 0x2de6503869a88a7 0x16be43e85af1101 0x4d21e7c3cf0b15)) (q (w 0xca43dd40af815e 0x136426d8080826b 0x249a3ddc5710a46 0x1acc5b24b81856a) (w 0x1d9c36480189713 0x2e36008800d1717 0x1aea5c7c00d0031 0x148c5c8c9950956)))))))) (q (q (q (q (q (q (q (w 0x1b2442b4b9389a6 0x282c3b34b9590aa 0x44006897d172f 0x57c5c985710772) (w 0x2e4e22983fb1696 0x2de25ccc3ef083d 0xcd41728b9b86ca 0x21c4ca8522973b)) (q (w 0x10d45cc4b9f89a6 0x10e455a85229743 0x213418c883c9747 0x2e9e1fd8b88974b) (w 0x160228ec51d1069 0x2e8c5ac8995093e 0xad41734ba389a6 0x2e8c2b38b8c9753))) (q (q (w 0x2e365c283fb0766 0xfec2ab86b31705 0x2e4c5c683cb173e 0x7b45c28453072e) (w 0x26541f88080971b 0xec42ab8ba69727 0xd4444d8b930a46 0x134c5c68b4b023a)) (q (w 0x215a5c6c453072e 0x1dd25cfc8550c22 0x2cbc174401d803a 0x220c5a4883c9747) (w 0x25ac41d4b4990fe 0x29f441e4ba79052 0x2e9e5d3885894fb 0x22125d5c66d0ff9)))) (q (q (q (w 0x2d26359885b1692 0x219c44188a110f1 0x136c5894bad90fe 0x12a600684a91627) (w 0x2e4e2278b930a45 0x29ea5d7c6b30f49 0x29ea514c2851452 0x2d8c1044a7b80ce)) (q (w 0x9dc14083cf0bc6 0x168421c843b086e 0x2dcc514888d0b1a 0xa165c683fb050a) (w 0x2bc1e7c43909d9 0x134c2918525156a 0x223453d84088877 0x3457485b0911b))) (q (q (w 0x15a421d4a298022 0x4241a54a7b970a 0x8541a44b638a4a 0xdac5b186b90c0a) (w 0x1a04349814f004a 0x44006897d14f6 0x134c1cb889d1586 0xa142298b8d170a)) (q (w 0x18c5878b168d73 0x2ad4294811f00ca 0x29ec2018bae94f7 0x2e1435c84d3072e) (w 0x29ee2ab8453171a 0x12c405783cf1119 0x29ec00a800d14b6 0x2e345c284d30876))))) (q (q (q (q (w 0x1e5418743cf850a 0x148c22f87f5000e 0x32446c3cb09a6 0x137c4468a7b1266) (w 0x1ae41e786810d0a 0xa142298b8d170a 0xd64294428583da 0xd6630186070d0e)) (q (w 0x1e921e7c3b10509 0x163451444df8bfa 0x25f41e784df0c0a 0x20411383511136) (w 0x113c564893100fe 0x2e3422983fb017a 0xa121a8cb85050a 0x1adc59f44df875a))) (q (q (w 0xe5c55a83590c6e 0x23d43d243598aae 0xe5c1ac84030bfb 0x137c2548b8d08a6) (w 0xf3c5c2828506a2 0xd461c082e8850b 0xd665bd86990b5d 0x44007800d172d)) (q (w 0x21c1e543cf92fa 0x137e19482e488a7 0x1f22d7cb2f05c9 0xad409a46b79402) (w 0x1ae61968ba8826b 0x20e2446c2b516d5 0x37c406493396de 0x296e1958ba89453)))) (q (q (q (w 0x20da229c08508a5 0x25b453dc839126e 0x2c3c5cf8698961f 0x280415d807c961f) (w 0xadc1a84b3f8d1a 0xd664cb835886a3 0x20ec42580d3102d 0x220c4b9888481a7)) (q (w 0x2d8e113860892e7 0x21ea142c5390509 0x21ca324c8750c92 0x1926324863f0c76) (w 0x148c21d80851329 0x2dbe006811e96d7 0xf3e2b88573079d 0x20ea5c2c54103d9))) (q (q (w 0x121c2914b8d8356 0x28225cbcab50812 0x215250fc847143e 0x10dc2c04a0b9416) (w 0x2e5c29c8b9f8872 0x287c1ce8a0a975f 0x21641ce884a9417 0x2ece0f183129763)) (q (w 0x2e265c48a0b1761 0x172e34685cb0625 0xcac52d81fd0621 0x2ba0fec5cb0bca) (w 0x7740034bb582c2 0x776186830b0072 0x14a24cdc99b15ad 0x1fa56bc523176a)))))) (q (q (q (q (q (w 0x2ede0348231018e 0x2ee62d4822b0c09 0xd325ddc5570d5d 0x15cc0574bbd86d6) (w 0x2efe5b58b4b09da 0x2e0a5e0c4ab1329 0x2ed42764b899712 0x14e45e1cb6b1696)) (q (w 0x2c2a5e2c5e70872 0x764033890f046e 0xf3c20485e10cd2 0x2efc2b88439083e) (w 0xd6211bc3fb16d6 0x14b424384090bbe 0x8de1fd823706b3 0x2d22585c6490d5d))) (q (q (w 0x282e5ad8b9d1416 0x2d925a4cad91091 0x7642ee86370d5e 0x15ac2b38bab1742) (w 0x2ad41fd8b590aae 0x6d45b44b598bc2 0x172c5058b64973b 0x17840328261016a)) (q (w 0x58421c84e10812 0x2dac5a58bc30aae 0x2f141ac823707f6 0x148a11bc28507f6) (w 0x2d6a1acc6c31782 0x97c1b28b7b0d36 0x1fc0dc811300d2 0x1774487827b04ea)))) (q (q (q (w 0xd6434083cf0cd2 0xfec34984071696 0x282e3428bb28373 0xe25b2cb9f0bcd) (w 0x2c413f80630132 0x78c50585dd04c2 0x5842b38b891756 0x1a4c5a58b650aae)) (q (w 0x1a0414283fb0372 0x179c21a85e3046e 0x19a40ec85dc8133 0x10d64cb8b708373) (w 0x15c41e78ba10372 0x138c34083fb06b2 0x2e5c2ef84348373 0x2c2c5c1435987f6))) (q (q (w 0xd642ab8b590bbe 0x1a0427180990372 0x134c14283fb046e 0x19840b08b6e8133) (w 0x2e5c3018b1b00ca 0x27b42d08ab50812 0x88430241b98bbe 0x25b441c42378cca)) (q (w 0x262c00c435990ae 0x10d64be8805001e 0x10d2271cbb900fd 0x1e1c5a04435801a) (w 0x1e1e4be8805001e 0x1e1a4b9caaf12e5 0x1abc4b94787801a 0x5de0bb89ea9317))))) (q (q (q (q (w 0x282e4298a051089 0x18fc4248a0510ad 0x25ce4c589731416 0x282e2768685016d) (w 0x2dbc0348681046d 0x160c0ac81330876 0x149421c843708b2 0x15a444e8b970a46)) (q (w 0xc9440542378a72 0x9ec2ee443b8632 0x2abe2d086610c0a 0x1e9c34982b50b95) (w 0x17f4053839d0ec2 0x1c0078ac31682 0xa140dc8aaf001a 0x8dc5d785671742))) (q (q (w 0x9fc30441b98132 0x8845db45cb8c06 0x172c22c8bb90c0a 0x17f631b898a8443) (w 0x8863c384ed0442 0x24be13d892f12e5 0x1a1449785fd0c09 0x1e1c29c83fb0442)) (q (w 0xa1c0eb89728443 0x17fc3008069052a 0x101c2768ad7018e 0x88434085a900fe) (w 0x17842f187870872 0x2ebc2ab85670372 0x8dc29c828507f6 0x10dc56e40998132)))) (q (q (q (w 0x15ac5cb85250872 0xb9a04cc5390132 0x134c04c40c7866a 0x2b401c4099970a) (w 0x6e6453889a815b 0x8863fe890f0f95 0x27a211bc70b035d 0x22844234295826e)) (q (w 0x10de4208849108a 0xd341a582690439 0x21245af826a8bfb 0x2554408426b902a) (w 0x180654a8a868bff 0x2a385c2550729 0x97a497c0390076 0x117c3c4425f852e))) (q (q (w 0x1e263758856852f 0x149e0b2815d0a4d 0x20da4b9c0b10071 0x20e24c5c855014e) (w 0x18024f4c857014e 0x1e2442a4601803a 0xcd45b447899422 0x1c1884a11965e)) (q (w 0x14245814aaf8fda 0x2c6e4a685c495bb 0x20b25acc0e9000d 0xc2a5b2c81b12ba) (w 0x1f43c341e383c6 0x3b23c3c07f0102 0x67c5b445278a4e 0x172c3374b6b86ca))))))) (q (q (q (q (q (q (w 0x2dfc007466f8c06 0x2dfe0fb842496e3 0x1fc040807d0869 0x1e1c2b48b92970b) (w 0x1a41ad82270446 0xadc2f084070702 0x13b406480d109a6 0x2e2a5cfc69309a6)) (q (w 0x1a41ad82270446 0xadc1fd84070702 0x134c27680c901a2 0x7545b84ba18d26) (w 0x2eae15b85a50362 0x1b243b388d10c05 0x1d8c3ce801916ae 0x2e5c54d85671756))) (q (q (w 0xfec5d08ab50bce 0x1a4c26984ed0192 0xa1404c8385173e 0x1e9c06f89a6870b) (w 0x155c3b1875f0eb2 0x1d7c0d880c68ebf 0x149c0fe8b970bca 0xadc56e8ab51626)) (q (w 0x2641c2843909c2 0x7f614284d30d26 0x1abc3b388d112fd 0x2eac00c87a50d92) (w 0x159c0fe85690bce 0x2ad454d8b1307f6 0x10e404c8b970aae 0x2d9a0fec4d3070a)))) (q (q (q (w 0xd421c2c2b706f2 0x139429f8381137a 0xadc34981fd090e 0xd8a0fec099050a) (w 0xdec57a4351845e 0x299a2f2c0690a4f 0x1e7400c87550c36 0x2e3441447558ec2)) (q (w 0x25fe111819c8ebf 0x16945b881df001d 0xfec5c549bd8586 0x179c20385e495eb) (w 0x17961618b4b022a 0x2d5e25684b10bb9 0x3c1148b9b06b5 0x1a343478b5b16ae))) (q (q (w 0x2e5c0ea85a50586 0x47457a85e50bbe 0xa141fd8b4b0236 0x2bb2114c4d30132) (w 0x113c3aa45e5850a 0x1e9423b86ae8eab 0x139c50544778032 0x474254868d02ca)) (q (w 0x1d542ab8477058a 0x7f41fd85e70872 0x26400485a109a6 0x1e920fec2290bca) (w 0x2c4c3018557115e 0x7f42ef8ab5172e 0x179404c85a109a6 0xe1c44d41fd8452))))) (q (q (q (q (w 0x10e62698099158e 0x1da223bc2c50ed1 0x2640fe84770f5e 0x7f611485a109a6) (w 0x8bc007811b06c5 0x27b400481fd0586 0x7f604c82850452 0x149423f811500d1)) (q (w 0xdfc35342298a46 0x2c4c03f83fb079e 0x2642698b9314c6 0xf3c4ba87a4879f) (w 0x298c58987590ece 0x134c04c8b930aae 0x149c11443cf83fa 0x101c03442298586))) (q (q (w 0x2de41b2835b0446 0x88e16183fb16b6 0x14a408a85e106fe 0x7f41e7822914c6) (w 0x226c04c84d3050a 0x298c29481150446 0xf3c26982850452 0x88e0fe85e10132)) (q (w 0xd6c161807f0869 0x117c08d822706f6 0x148c2928ac70872 0x26414283fb089e) (w 0x8a611181fd09a6 0xb1408e83eb0951 0x59405b43cf8ae6 0xd461618350816f)))) (q (q (q (w 0xd5629483550c11 0xb141a9807f00b5 0x644b287a480b7 0x2dc25443538eb2) (w 0x8b4034813d06a6 0x155c02d8363044e 0xd542908351052e 0x2de16189b680b7)) (q (w 0xd4e34485211309 0x10e6486852106a1 0x226c1ae82c51709 0x8a421c83fb0a42) (w 0x88c0fe82850132 0x2c4c3538b8488ef 0x8a421c83fb08ee 0x7f414280990446))) (q (q (w 0x16c1e78b8488ef 0xd5423f8b2d0872 0x1a8421a405b87f6 0x2c4c54d807f0102) (w 0x11dc02d868106a6 0xa141fd82290872 0x88c0fe84d30132 0xa5c2e5801080b7)) (q (w 0xf6204cc4d91536 0x87c12f41fd840a 0x81210fc37b040b 0xa6c2b3801103fa) (w 0x1a420185e7050a 0x10141be8115080a 0xfc426c85291536 0x1bac4c541fd80b6)))))) (q (q (q (q (q (w 0xcbc5c4420593d2 0x159c008829907ae 0xca417042238aae 0x6dc5c182050f12) (w 0x155c00b83fb0446 0x283c09980630f42 0x2b5c54d8285002a 0x14a40fe83f30132)) (q (w 0x15a402d83f109b2 0x2a6c3d086a68133 0x540fe80990a52 0x26602d83f109b2) (w 0x148a0fec59110f9 0x16c1f884d90132 0x2824533882480b7 0x26450488368133))) (q (q (w 0x16e29c805a8133 0x1d9a102c37d06bd 0x5ec19e4223926e 0x14aa114c3dd07b2) (w 0x97e26c80110236 0x202142c45b0021 0x2dcc4e4429788b6 0xd4e15e8acc867b)) (q (w 0x6661bd819912fd 0x4742278adf0a7d 0xfc6208886486ab 0x2d1a14bc2970f75) (w 0x9441ad43f3857a 0x14e456e443986f6 0x11c425d447789a6 0x2a2223fc42d085e)))) (q (q (q (w 0xc9c40444a9838a 0x1d1c23f44e78646 0xca4557447f8dae 0x2102290c07d00fe) (w 0x26ca293c8310632 0x170217cc41105f2 0x39c01c45e58b32 0x215c44b884881cf)) (q (w 0x1d5659e830c8e8f 0xc2a3acc1ab1631 0x2c423b4c2b50652 0x9343a647a1892e) (w 0x151e2a38ac6849b 0xae312802b14e9 0x16c2312c22700d1 0x169c3db474d88f2))) (q (q (w 0x99413681f28f4b 0x18920f9ca710d62 0x4561ae835b022a 0x17021c0c381056e) (w 0x3407244918922 0x189631b8bba81cb 0x17023dbc53f1591 0xd523ddc653082a)) (q (w 0xb0c4714355858a 0x5ec1f048af8b52 0xadc50848e38676 0x452486c067036a) (w 0x1044217497f86fa 0x1b9a4c2c093011a 0x91434d46e7857e 0x19fa313c6270b66))))) (q (q (q (q (w 0x6d410449b7899a 0x142454b49c9866a 0x283e13e835c9417 0x672508c50b1605) (w 0xc644a54a63845e 0x16dc0bd8a989297 0x2a264b288768b6f 0x20254bc7b30f6d)) (q (w 0x65c0f34a9b823a 0xc94406419784f6 0x13d4357427b905e 0x2b26395871e955f) (w 0x23a6347899911d1 0x190c45982630ce5 0x1e9626c87a4959b 0x2b5e1dd85730d81))) (q (q (w 0x1fa1c0c3b10701 0xf7a1e1c3c3115e 0xf1c35e4adf8676 0x171417b867e95eb) (w 0x1fcc4c287ea85ef 0x71c15487c6930b 0x117c54b47c7863a 0x24c40578726952f)) (q (w 0x1c9c0af80ae9607 0xdac56149319262 0x4cc5b74b138296 0x4ce292858702b2) (w 0xd561e2835500f9 0x2202596c92906b1 0xa6c1eb4b4796ba 0x2d5e0af86c29697)))) (q (q (q (w 0xb822d7c3350b5d 0x2ba25aec3350362 0xa3a574c00d001e 0x58c0824ac99592) (w 0x2dec34c415b82b6 0x2e2622f87b296e3 0xd3a5c5c7e70ee5 0x228442a4b8d8212)) (q (w 0x2e4e4298857109e 0x2e7e04280830cd5 0x1d325d0c58f1069 0x8545c6474d88ea) (w 0x2eae2cc86cc971b 0x26a256bcb9f15ad 0x26a626985410d1e 0x77615a8b3d03b9))) (q (q (w 0x2e3a5bbcb7710b5 0x18e443f4b8f801e 0x122c31a4baf8c92 0x220431f88849767) (w 0x79e14081e6976f 0x20da140c9e91105 0x64430449e98c1e 0x13344a745cb8b96)) (q (w 0x2ee62418632929f 0x19fa2ffc5ff1089 0x2842fe4bbb932e 0x19340e58b6c977f) (w 0x193612e8a2e8397 0x2c4250dc2b71435 0xca45c04a2f88d6 0x1e8623587a09623)))))))))) (q (q (q (q (w 0x2d3257bc2b515ed 0x16943634b4d865e 0x5a62b781688d8f 0x113a5c0c2a31779) (w 0x16ec5d743cf879e 0x272614d89c8889f 0x2dd21e1c6650785 0x2042904b758d26)) (q (w 0x2ba60088ae88a43 0x66204ac0630129 0x1e145c541998586 0x77619481dc9717) (w 0x6f2480c5631201 0x29944d841bd8ed6 0x10d600884348ed7 0x2d4a399ca650e65))) (q (q (w 0x38e17e80e301c2 0x182c5b9848307e9 0x1fd42ee87fd04fa 0x16842b686bd02ce) (w 0x26c632e86bb0ad2 0x2521c1c38315ed 0x6f40dd4095871a 0x166e2cd8ae2837b)) (q (w 0x2b8e30f81ad1199 0x34008800f0ec5 0x2bde5bb88588ec7 0x3b25a9c61b1105) (w 0x2dde1858b738582 0x22ba5a4cb491095 0x1acc35783970c6e 0x169c230860a975f)))) (w 0xf0e332822d0786 0x15cc1aa846104bd 0x97e08d83510106 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,113261375897751),(4,1062978720179380399),(5,855784545857093782),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,106663500726384),(13,1148518521636176022),(14,10201006085),(18,9408713264989821378611),(19,127006143865001),(20,139104127639741),(21,8389451853),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,145138219417609),(34,213310087823369),(36,11275534473),(37,13423018121),(38,13423149193),(42,1677910021),(44,15089778950057228369924),(45,129758010237125),(46,3800470662737129971748),(47,69826572541994),(48,855786745685754026),(52,13691617436),(58,14942214005766452543494),(59,314474553079723567647203311620),(60,69825901322313),(61,828761847977156744),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,698225990808482368784529850389),(69,94569275646117),(74,1098977826156290201),(75,9002839869819446075499),(76,1053941280126369860),(77,878300893853974677),(81,68724644552745),(82,1270064574820999191),(83,92367500042293),(86,106663500767381),(87,102265185853589),(90,837767947586076827),(91,1058450378654703779),(94,1058467972988494019),(95,1243008891927830546),(96,1243022086335799314),(99,9002826357370692862100),(101,1067454278904684692),(105,9297978767248043507774),(113,2089281327771814245127791570976772),(114,927837192025522216),(115,873798943896707223),(118,86871620378770),(119,100066162565266),(126,62129655504975),(127,571987942693027871),(133,15121510078609214046209153087049875460),(134,6936804533563641110676),(135,117572721930475793989894150),(136,69824491937865),(138,71032472495102539003814066),(153,549711876443407421229386645678),(154,9002835366219147919508),(156,67103463608383188885553298),(164,5503574038),(165,927840490963058740),(166,127961291594075644193300841144209903845382),(167,134702993670196),(169,8781690634858376290470),(173,7969853728537095381128),(180,1148518520964989081),(182,158331889238044),(187,65289410679062857379946644),(193,69826169856038),(195,62129588052009),(197,990910678969155744),(200,102266259726501),(203,126456052408487),(204,8338784108061866098851),(205,71939794188730202393526444),(211,265743167897575465),(215,10773132750418941878306),(219,94569275629730),(220,139104060408012),(221,98967590576290),(222,8781505961982738923685),(224,69822948237337),(229,58830784749615),(230,10846928735012546469922),(231,10847144907794660253730),(232,11073888363),(238,7600932357313507082386),(241,8523251547150365376687),(242,69826572542043),(243,1035932929870848162),(246,16980476124),(248,2859297),(249,571987942156083236),(251,8523669551),(254,138554169589859),(258,918838790138970266),(271,1062952328142102692),(272,589329282504779927391449628818),(273,70729318513819818398720092),(276,7010609524807214432424),(277,1058459173606678686),(282,1053946229137195179),(283,1541591888941272553707278082113540),(286,307032101584110996091390001156),(294,11476992165),(295,63777995150135236364533906),(303,77077691956548834220794015),(304,102265051635863),(309,8486403093897627435090),(317,837768496938434617),(320,1144016572014461040),(321,131405465313438),(322,986399931912011934),(325,1148518522240180390),(327,1369121227842879528),(328,10403119255),(329,1369155862660481064),(330,104465953955995),(331,9408830389920308936850),(334,97318457409704),(345,1338782651207984607975840436764676),(367,69826169856070),(368,846777897163456660),(373,623993719630913865353629384876),(375,4685981961960171184183),(379,3800470677032324751383),(380,495452588759048247),(395,2555858464789129534723152861593606),(400,219904540393500),(414,71335294344894647226482863),(417,2072812),(425,106665178718262),(426,77077212341196320501153951),(428,837768495126937692),(440,68727060471853),(446,13691756731),(448,9408897943914518372533),(449,102816619602077),(450,12550840473),(464,8560329705973391835302),(465,69826572116015),(467,193137688850243785514731831302),(481,9408897943913377423506),(487,9408897944465280819347),(499,16980541675),(501,9408897926320587399322),(502,71335294362929935181734050),(504,1135017065582485575),(505,103366643867802),(506,119860459299015),(512,1459208065542299714),(516,112163609419970),(519,7248076835),(523,88255385108873683681992741),(527,113263121064130),(528,126458804101314),(530,1582216129875072045039775274549252),(531,14499438098204019703812),(536,360328106927792153),(538,9298194954325285126212),(539,1053968770065154102),(540,1067457577842262189),(541,100065759141941),(551,1144042955796766823),(553,1144028117624897718),(567,139104060137651),(571,14698324121),(573,7449755727),(575,2271823016320594566124354790293510),(576,1053963822665654466),(584,495452590436917327),(586,508967788036612144),(596,3800313036750172004360),(604,1513254010252525640),(605,1513271052884099148),(610,114912791199944),(615,14647124667723489001476),(622,1040435979809603753),(623,9002857885317668946068),(625,589330793994095836804391616658),(627,98966247514153),(636,30789882683409),(637,13624737991),(638,30829416388282042290593826),(642,69824491864095),(649,819754092053561369),(654,8634112153374935605300),(656,7158192485145968394386),(659,900819993112412217),(666,68727060938797),(671,14832853164),(673,74055377407511161772409019),(675,76473229060259466683310252),(684,6912958543),(687,178125917454405),(698,252231819259592726),(717,8052371658220786265167485571481604),(725,2089119),(727,9002929941811993845908),(731,9039904515643560698005),(734,30789882683399),(741,8707921672961711882405),(754,60480052314179),(757,69825095778335),(758,1148521271623344298),(766,737844302162181460226912567322),(767,8486322012608304758866),(768,3083156543805996097342641612881936),(777,17114710203),(778,7181082669),(786,16040845439),(787,8389410861),(788,68725584134173),(791,16913375466),(792,71939757254703061325463722),(804,128658296529007),(806,15906611389),(807,14832083052),(808,97318323159207),(823,76775497467204114939756746),(843,855787295575769241),(847,7248633892),(858,69826572312638),(859,73753145912069609670041746),(860,9002835366218879410324),(866,563012082740928553),(867,1071983718196240547),(868,7584178244),(869,905323042246492313),(870,14647012050793696116740),(871,104465887043607),(872,14942159955973048942596),(873,8389484604),(874,14794631044877875544068),(875,15089787958356128956422),(877,69826572066863),(878,14315015698961427202052),(879,188181697009966716149051817988),(880,14610163604140780027908),(881,14794640053176776130566),(882,14942204997467551956996),(883,855785096552456355),(884,14351918195407746891782),(885,69826572542046),(886,14610172612439680614406),(887,3187007),(888,3219749),(889,1098981125765111972),(890,51682549948447),(891,3252501),(893,7181393970),(894,3186971),(895,3219739),(896,3219773),(900,3219755),(901,9298010295745849467036),(902,3219787),(904,3252519),(906,122059750637661),(907,3219805),(912,17114710235),(914,279808000370303285935342747654),(915,1098999270055903380),(917,3318091),(918,828762948695810071),(919,106663500726277),(920,2711877),(921,32643985853457485873356828),(922,3252549),(924,139654956302442),(925,3187019),(926,106663500726289),(927,69825297268767),(928,8781713157805590405283),(929,1148547113099509926),(931,837769594772783214),(933,981891382267494490),(934,6577430605),(937,873800593164091450),(938,7600887321317233541270),(940,68726657818665),(943,1135006073419169829),(944,873797294629208116),(945,927851486079336520),(947,1053948976305422442),(948,104465887043750),(949,1459225657996804132),(950,69823804902848700724215863),(951,589330490434425815846331203746),(952,14462675240287337824262),(953,188185324230183448801647394820),(955,32989040255012),(957,1837510434241421378),(959,8523726939),(961,2072757),(963,9372081023007407227026),(964,1053944579600932958),(966,69826572148783),(968,58829375496247),(970,999920078052384953),(972,140203705983159),(974,1135013769598091388),(976,1486240109874995269),(977,1148518522441580710),(978,1058466322244468931),(979,873798394140835894),(981,59380540481577),(983,1139517370366443666),(985,1071985919098699949),(987,1058467972921122988),(989,69825901379663),(991,9298230999068712730826),(993,373837805493084198),(995,463924641648795689),(997,8781690634857503539346),(999,8523669583),(1001,1135037963753267395),(1002,7969822201690503454870),(1004,9002826357370692862105),(1006,878304192523108507),(1008,8389042221),(1010,571989592027619366),(1012,265743168031735830),(1014,113261375971486),(1016,69826572542014),(1018,113262516822174),(1020,124809335472276),(1022,8781690634858308944030),(1024,71939646596776409353797790),(1026,1035941175671111782),(1091,139104127639708),(1092,8523301092793580413097),(1093,65288746528717261354745992),(1094,1098990471546839204),(1095,14462598659850004201478),(1096,1582191371073917402547305542893572),(1097,2089281327771555914135819929124868),(1098,68312389428000567644946627),(1099,69826370822199),(1100,104466155479194),(1101,139104060407996),(1102,9408897944465281007823),(1103,130305752391836),(1104,62129588461641),(1105,12433456811741953523718),(1106,9335151479123860553876),(1107,16980213949),(1108,14351864145614343290884),(1109,62129588461606),(1110,14499483139698522718212),(1111,1071985916682657955),(1112,1148544913472209071),(1113,7382818854),(1114,2693476858882863341588),(1115,1099007517198532786),(1116,279253966913945625),(1117,8560262141533687939208),(1118,255039224581488759049312927748),(1119,139104597156043),(1120,16980353196),(1121,131404995747998),(1122,68726859587658),(1123,62129789820970),(1124,1071985917487964323),(1125,1769969080590188548),(1126,7248601124),(1127,562982392772861988),(1128,127008827916394),(1129,100617059377302),(1130,56631157735503),(1131,30789882757125),(1132,972870438513459336),(1133,12013289554),(1134,6912770084),(1135,69826572509246),(1136,8560118007651766665352),(1137,103365905555609),(1138,3691421701),(1139,107212988154007),(1140,16980345051),(1141,14899962010),(1142,8389533756),(1143,8523489359),(1144,130307363242181),(1145,140200283381914),(1146,14966317118),(1147,828761847977156758),(1148,9003002018649633038531),(1149,8670969634171383308442),(1150,102816686727318),(1151,1139515171611779232),(1152,8523751503),(1153,8523497551),(1154,15168086163),(1155,68727060881444),(1156,8523472958),(1157,9003002018649633038537),(1158,102816485318825),(1159,1071983718196175011),(1160,1040432131384615062),(1161,140203236507855),(1162,8781695141208057634985),(1163,69826572509222),(1164,6912786470),(1165,7382818886),(1166,69826572509254),(1167,140200014946454),(1168,1884165),(1169,69825901346895),(1170,16980345013),(1171,1139511872942653588),(1172,8389533788),(1173,71939794188723605458084010),(1174,17114579127),(1175,7158192485145163088018),(1176,73752666341773434397647034),(1177,1053968770065137716),(1178,2576143350272859703850055873200134),(1179,68727060914268),(1180,1148519072331595936),(1181,56630352355350),(1182,8389484636),(1183,56631157735497),(1184,62129789821002),(1185,65288783381669162695508050),(1186,569483248557709473859642834972),(1187,17114710199),(1188,8523571222),(1189,34088551882774),(1190,2089281327771039405301756061679620),(1191,1751945887061426180),(1192,4899495944),(1193,68726054035529),(1194,51682549882905),(1195,252230719546662932),(1196,255037108223340089959562477572),(1197,60480052191267),(1198,495452590436704297),(1199,59380540547113),(1200,17114710079),(1201,855787295844262058),(1202,69826572509278),(1203,101166882226239),(1204,7969822201690503454856),(1205,69822948220969),(1206,68725651234869),(1207,51683153862681),(1208,14832083004),(1209,106663500800151),(1210,69826169856094),(1211,7584178212),(1212,574474002033287802400930152614),(1213,7382818889),(1214,1135020367473262716),(1215,8670956115124821647538),(1216,12818833518),(1217,140203505017054),(1218,15436677137),(1219,68727060938832),(1220,9002857885867424759955),(1221,8633913994994082898026),(1222,9408681751339450286230),(1223,270248416993779748),(1224,1582161660512826952449269436645382),(1225,8523413686083806109862),(1226,128656686538949),(1227,15705358435),(1228,139104597278907),(1229,102266796671027),(1230,17114685615),(1231,100617260621977),(1232,563012083211133008),(1233,51682550095951),(1234,8523276319),(1235,56631157661718),(1236,16980361435),(1237,15906717853),(1238,571990141984759834),(1239,1040435979809628329),(1240,17114685671),(1241,60480052338710),(1242,12684599404),(1243,6577078291),(1244,8191345279406077190304),(1245,1148547113099706558),(1246,8523323606392395554974),(1247,1071984270166999111),(1248,981884784526180375),(1249,139104597409979),(1250,604181237839859628229465120818),(1251,130305551278274),(1252,815246651652620424),(1253,252231819058356271),(1254,68727060914236),(1255,8523571270),(1256,3431364644477501587485),(1257,4611938249146934468633),(1258,1071985919434211494),(1259,499930348655099951),(1260,68725651185693),(1261,9408879913571680837790),(1262,4611938249145994944537),(1263,17114554555),(1264,139104060145845),(1265,562980743303954461),(1266,8670825501939333480621),(1267,1004406083547447455),(1268,1053941276435390516),(1269,65289410679062857581273236),(1270,1062978720179642575),(1271,508967238280912973),(1272,8523571262),(1273,900829338626359447),(1274,65289410679062857581273238),(1275,8523251548799699968169),(1276,7969930299079227105416),(1277,7969930301278451712136),(1278,2072811),(1279,134156190769330),(1280,1099007515789009059),(1281,1148557005751206058),(1282,69825297080375),(1283,15704498285),(1284,7248633924),(1285,14899970201),(1286,1144042956669296708),(1287,6936818042713390014618),(1288,990907380232790169),(1289,8338932739496235008195),(1290,71939757146614470708412578),(1291,122060287901849),(1292,140203504623791),(1293,106665178718260),(1294,328789163828871193),(1295,1053942376751988790),(1296,100066833662009),(1297,51681744576537),(1298,101167217918109),(1299,1139544861915447452),(1300,837753097467387927),(1301,279255616248537126),(1302,100067639099449),(1303,1486237360290619461),(1304,6912884786),(1305,1053968768722395188),(1306,53881573171253),(1307,1148549311249539162),(1308,981897980142665818),(1309,3468397758508429402131),(1310,7181320242),(1311,1022421581367271574),(1312,21103076649220553042591711637287256068),(1313,572019280452116521),(1314,73751411801025943633731747),(1315,571989592027619350),(1316,486421748863377444),(1317,9039976582034362949807),(1318,53882177216562),(1319,58829979541554),(1320,7010591510958326538409),(1321,69825297080351),(1322,9335110951675620638893),(1323,927837191354384408),(1324,59928887050277),(1325,9002835366219215044756),(1326,572019282264154167),(1327,17115818597420148480787023611411087364),(1328,604180632565225592555681595547),(1329,71032730672951778725888163),(1330,884741),(1331,59378191736873),(1332,671751),(1333,846777897163571353),(1334,927841590474686518),(1335,14160773170),(1336,499930348118155300),(1337,30789077336081),(1338,7248601156),(1339,2072764),(1340,860289794953273506),(1341,1053941277240557620),(1342,1144042960293060660),(1343,1035926878865449012),(1344,128654940856372),(1345,104466222612633),(1346,2213875028713569280026),(1347,28110846062271158846357508),(1348,9298194910891220017246),(1349,8389091373),(1350,572018180873592840),(1351,7584202769),(1352,900763910636969992),(1353,14499510164594150653956),(1354,418867204697006109),(1355,71939757254720655659229371),(1356,98966449619093),(1357,8080606256072827879579),(1358,4685738737890257944601),(1359,6912958514),(1360,128106796474565),(1361,6577414194),(1362,68727060521013),(1363,563012083210625065),(1364,6308831299),(1365,17114652847),(1366,91882531741305218944827432),(1367,69826371018823),(1368,604181842671807982282441392280),(1369,102262970884154),(1370,13624737989),(1371,60480052076579),(1372,4169450589554919997449),(1373,68727060521005),(1374,8781695141208057569449),(1375,69826572410959),(1376,810733705035440277),(1377,927843789497942074),(1378,972878135094837384),(1379,71032583247640519694049452),(1380,1490718417781882920),(1381,4899495972),(1382,62129655570479),(1383,270246767524782099),(1384,252231819058339862),(1385,837761893560393765),(1386,1927017100693637863179502787624964),(1387,1148546563276759199),(1388,69827377897575),(1389,5503361059),(1390,120960373399705),(1391,855780697566347417),(1392,1148531167496405044),(1393,62129319616557),(1394,855784546461147305),(1395,9002929945110931480740),(1396,927837191354163309),(1397,17114579131),(1398,140203505017022),(1399,69826169856062),(1400,810717760304504884),(1401,1751954682080706564),(1402,140203705950383),(1403,1144052856300298298),(1404,131403519197352),(1405,59380205002793),(1406,104465954111641),(1407,306275564543836180),(1408,571987942693027887),(1409,73752666341773434397606046),(1410,571989591960371222),(1411,68726724976693),(1412,65288783480752204265234568),(1413,128658296528990),(1414,2287648496959042609177),(1415,1053944579466698844),(1416,139100503318676),(1417,62266542709692423493099581),(1418,114906549305452),(1419,71335294344902343740719266),(1420,8389484580),(1421,17115798315011754492855523434821713924),(1422,1810604),(1423,9003002015350695411860),(1424,9335124487216131555484),(1425,1099008615300833428),(1426,77076621914775524683792534),(1427,103915929772194),(1428,7785354760954011902100),(1429,145655974592827369775372087065332959723524),(1430,102266662002780),(1431,13691756725),(1432,1040432131183288470),(1433,1098993769343295636),(1434,97318457376933),(1435,328785315336847385),(1436,328785314464317460),(1437,1076489519061254295),(1438,113262516953269),(1439,73753145984136000673587359),(1440,1144027566728003710),(1441,7010591510957521100953),(1442,574474002033256276653447127206),(1443,138554169589796),(1444,1135007170179162166),(1445,7010609525906256240800),(1446,100617059377312),(1447,68727060840484),(1448,118477608298068373619736582),(1449,139646433468525),(1450,28110846084789156983209988),(1451,1148548761762652315),(1452,927842140230459543),(1453,138554169589828),(1454,846776247090700436),(1455,126457259884615),(1456,11073847364),(1457,8707921672961711890605),(1458,55012766376997380338499636),(1459,103366241173657),(1460,846777897163571364),(1461,828761849184362533),(1462,60480321019942),(1463,7600896323567142273179),(1464,138554169598044),(1465,824257148703932567),(1466,918834941445562517),(1467,57430765657764012791890071),(1468,15704498236),(1469,16913350765),(1470,1148531167496462499),(1471,21103583714416332946942206356913963012),(1472,562982392571445274),(1473,139653681233988),(1474,9298194947727409954884),(1475,1135035764394492028),(1476,8781708649257691111597),(1477,56217854791930927072509980),(1478,770200752592740402),(1479,927848187544453232),(1480,1148546562739757253),(1481,1053968770065186874),(1482,128655343255610),(1483,8191340772507579359426),(1484,113263121064133),(1485,15705022589),(1486,6936804533563976687785),(1487,131407344877727),(1488,126455917600820),(1489,9002929941811993804948),(1490,1144014372990861369),(1491,9297996781647626756220),(1492,9002839870919159349396),(1493,119989688071906185772580868),(1494,1144042963649233022),(1495,1058448727709048926),(1496,9297996782744386895935),(1497,138554371711148),(1498,122608030015637),(1499,1144052852139614311),(1500,130307833028780),(1501,128658296160306),(1503,6044420523312590522178867751460883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2420326,get4 s2420326 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2420326 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0c162811d07d5 0xf0e1e2825e86a3 0x104c2f243c592fa 0x179615e830a87d7) (w 0x1c53683531319 0xd524c6c7ed0022 0x2df412f43558ae6 0x212212fc351001e)) (q (w 0x29425bec8470c1e 0x1492528c2bd077a 0xd82240c52b0902 0x1fdc2124a0f941e) (w 0x18d2212c7930f92 0x20ea3c9c06500c6 0x2bc641a883d15e2 0x2d264268b491089))) (q (q (w 0x2ef64088ad91029 0x18c257bcaf710a5 0x2ef440b4631845a 0x9ce139835a9783) (w 0x25fc033853b158d 0x175c25785d8958f 0x12ac25385d4895f 0x176414185d49787)) (q (w 0x107620e8894978b 0x225601d803d0bb1 0x2f143fa88c30bad 0x12ac25386c68feb) (w 0x218c31d8860894f 0x9e413a85d69187 0x107c334890e978b 0x182a487c017001e)))) (q (q (q (w 0x198455e4bc78cc2 0x23ee2b888fa957b 0x182a5e4c5711225 0x23ea478cab511e2) (w 0xd543b0814b023a 0x4401b435586a2 0x169c54d4761801a 0x198c22f8a970a56)) (q (w 0x1a3247dc4d30ae2 0xdf41ad4a978b46 0x18dc462897c9537 0xa5e14b87670f96) (w 0x243c0ea866702a5 0x54e1428443052e 0xa162d1841d0021 0xa5e2b885730ff9))) (q (q (w 0x54a20ec3b91161 0x1afc2e4815f001a 0x10742f38bc90d76 0x134c29185251352) (w 0x1fd20a9c5390ad2 0x1494498815f0d02 0x1a045e1457189a6 0x134c29189310ae2)) (q (w 0x14e42918ab50d7e 0x54c2b489df09a6 0x1684555829682a7 0x1ff214bc1530cba) (w 0x2274292841d02be 0x26ec32e85a109a6 0x10741dd87fc8ae3 0x26ec2d0853f1712))))) (q (q (q (q (w 0x54c14b85710cba 0x20ec57d882882a7 0x107606782e0852f 0x14e42698ab509d5) (w 0x15c65cf8b568a7f 0x23ac0a9853f015e 0x134c2b485390a46 0x91c30b8a868a7f)) (q (w 0x1ddc58388e5152a 0x2614499831906d6 0x15ce5c38b93161e 0x91c3108601161d) (w 0xc641b58777160e 0x15cc3fb887b106e 0x10de5c38b93086e 0x10dc3498b911605))) (q (q (w 0x2b5c575853f0a12 0x148c4d481530a1e 0x15a449684d30a72 0x19941dc86c2886f) (w 0x18b41c386a88a7f 0x2c1a1c3c5410d1e 0x2b0c4be814b15d2 0x15ce2698ab08a83)) (q (w 0x198c22f88c911f5 0x17241c383c48b93 0x15a421b87b706a2 0x2f45cb8b02870f) (w 0xe5c07143c589a6 0xff431b86411256 0x10d44bd825504ae 0x16cc072819f041a)))) (q (q (q (w 0x942c783190d8a 0x2ba439e872f0032 0x1fb440287630ec2 0x97c1aa898d044e) (w 0x1edc1a88387079e 0x2f4269889d1352 0x178421b85690a72 0x19942a0415382a6)) (q (w 0x10dc44e81530e42 0x15a44d484d30a72 0x1a4c1c083c482a7 0x14e4291845902a6) (w 0x54e2698569086e 0x54c1e180830265 0x22742918459098a 0x15a426984370a72))) (q (q (w 0x54e20c83f88267 0x8362af8731145d 0x220441c836b10ad 0x115c03e811e84bf) (w 0xcec4fa435580ca 0x277c2d580ae870f 0x4cc475850709d6 0xf0e26985690a72)) (q (w 0xf0c4ca84c10b01 0x14e42b485070a46 0x20221e1c13309a6 0x138a1e2c43b0a26) (w 0x18c3df863508c2 0x75c145443780ca 0x20c1a8811e898b 0xd4648d8876823f)))))) (q (q (q (q (q (w 0x10da271c6930fb1 0x199408f807f0b52 0x23642f1411f8106 0xdc01e8743087e) (w 0x16ac00387ed001e 0x47c28384eb1532 0x134c29c889d017a 0x15a447581331352)) (q (w 0x1d0c5c244378786 0x144e3f6800f007a 0xfec28981590b09 0x2f408f8507086e) (w 0x26a42698539113a 0xf0c2b488eb0266 0x1adc1c080ae823f 0x2f408f8693163e))) (q (q (w 0x14e4291845911d6 0x2be1e184d30ad2 0xf3c08c853f16dd 0x23ac44e80af0226) (w 0xf0c26985690a72 0x44e3668756815f 0x88a08cc0311321 0x177208fc00d001e)) (q (w 0x1bc40d74133883e 0x47e008811e82b3 0x6be42483191071 0x1192111cb6d10f9) (w 0x120409c800d06aa 0x5c456f4139801a 0xe0634a8b7086ab 0x44006800f0ecd)))) (q (q (q (w 0xf3e1e086be8787 0x10de30b86190dc1 0xf72232c011171d 0x23a2240c25704ba) (w 0x51417e45138a7a 0x18ec4a04147828e 0x20fc583882c8a7f 0x98c11f84fc8a83)) (q (w 0x96c034417f82fe 0xadc1728ae701a2 0x12942588588847f 0x1a84242858a84c7) (w 0x1b842678a8689fb 0x1d3416583730cfe 0x18542c8893d0da6 0xb4a2afcb19034a))) (q (q (w 0x15a619282a70176 0x83a2c4c01501dd 0x1a22e4c1b103a6 0x8422f1cb2f021a) (w 0x16ba300c1d90532 0x284407784870576 0x1a4c594817109de 0x143419d86cb019e)) (q (w 0x16bc2438a108c2f 0x33c3498b2909de 0x185c15a850d0676 0x121c02388d8890f) (w 0x1a2434583f8890f 0x121e28684868b5f 0x844107829b0375 0x1cd400184008c2f))))) (q (q (q (q (w 0x1a2001c6e1046e 0x15244dc465d973a 0x17143218a5e8d53 0x1ade07088bd0b8e) (w 0x18e03182271641 0xbd607082f51525 0x52a361c4c313f5 0xc42362c67f004a)) (q (w 0x247c3d346cb876e 0xe5c49787a68de3 0xfac35885650d6e 0xb431f89651366) (w 0x1f3c208873d0e5e 0x44007800d08ca 0x29b2390c763100a 0x9c4497888f05ea))) (q (q (w 0x1abc4a4839702a2 0x1cbc016890313e2 0x3c008800d0e7a 0x1192398c55b0992) (w 0x234411047578dd6 0xf435787570c6e 0x1d5e006800f0022 0x14cc02b84b71559)) (q (w 0x223c37487170e36 0x4c439e802d0746 0x3c00680191252 0x1d86574869b0022) (w 0x1e9c48880271625 0x34574869b0ec2 0x7a40038011001e 0x1d5c2b285630ec3)))) (q (q (q (w 0x1cc43a5851312fa 0x4400687630e42 0x2b1c3a94721801e 0x12e436d88a28eaf) (w 0x24a4338867308e6 0x1cf4016801915d2 0x158c008800f001a 0x176c31b86af0aca)) (q (w 0x1fb434a87870bbe 0x3c008800d007a 0x1d9e39084230d56 0x1fb42ef866d0bb5) (w 0xf9c39086ab007a 0x4400687670f3a 0x144c3a54721801e 0x201400c89650ab6))) (q (q (w 0x343b3879d0e42 0x29b2390c011001e 0xe5c33f892f05e6 0x60c16f8aef09ea) (w 0x3c00685970dd6 0x225c3ab42df8022 0xe5c3a5892f14da 0x259435885570ab6)) (q (w 0x1a0c008800f001a 0xb7c1e1863f0d0a 0x3c00680190e42 0x264c16fc8050022) (w 0x44006803d0fda 0xbce3908681001e 0x1cc639889a50ec1 0x2404398868f0f39))))))) (q (q (q (q (q (q (w 0x1c5988a6d0032 0x1a140078011001a 0xb7c17987630e42 0x20143a183c285bf) (w 0xbce0cf890712ee 0xf401b87ed0412 0x3c3c1897d066a 0xbca390c00d0022)) (q (w 0x44006803d0fda 0x91411b42f3801e 0x4c429789770556 0xf0c08f8b79147a) (w 0x1cf439787ed0e86 0x2bc51c81e9007a 0x3c00680110032 0x4c41228002823f))) (q (q (w 0x1a6c33b842308e2 0x178421a8929120e 0x6439e872f15d2 0x25f4007800d0022) (w 0xbcc107811f100a 0xcd44be87210512 0x7a401b82c70f06 0x1c3f6801b14da)) (q (w 0x640578a390992 0xe007800d0022 0x104449d855d0d6d 0x6e2ac84c9127e) (w 0x1fb43a185910785 0x3c008800d007a 0x2bc54f8a38806f 0x34001814b004a)))) (q (q (q (w 0xb7c5a08011001e 0x9433f8037100a 0x28e426480030296 0x3416f8b41015e) (w 0x1d4a001c011001e 0x94154814b11e6 0xde008800f001a 0x3401e85a10441)) (q (w 0xc4a08fc011001e 0x1b2c3d342df86a6 0x12a2179c315063a 0x3844ac88a9008a) (w 0x171c55b82f901be 0xbfc17d81510b32 0x71c18e85c30cf6 0x1f1c2cd86ec808b))) (q (q (w 0xe641cd82a90ab2 0xb418e81c71456 0xc072873d0e5e 0x3c3a980af1472) (w 0x52a17cc011001a 0x1d4c003896d123e 0xc4e008800d001e 0x1b840d080bb1755)) (q (w 0x233c1688a570cfe 0x2c4c1988025034e 0xbcc48f86cb0296 0x1cbc01680070fda) (w 0x1d4c00180e50e7a 0x14bc008800d001e 0x2bc51c83130a62 0x3417c87a70992))))) (q (q (q (q (w 0x2bc51c8011001e 0x163c3c186c48343 0x69e008800f001a 0x19fc01286930295) (w 0x44007800d0b1e 0x6864c681a085e7 0x2bc01b837914c1 0x1d4c012814b053e)) (q (w 0x44006800f0552 0x19fc0cf81a1006f 0xbcc2c781a712fa 0xf8c08986588343) (w 0xaac02e89190936 0xc740e3895d055a 0x237448386f10b1e 0xb400381a11632))) (q (q (w 0x1aac00180e50e5e 0x25f433f80250296 0x3c006858f034e 0x2bc51c84c90022) (w 0x2d044b28464804b 0x13d458d405d804a 0x1334265805d0aca 0x3439e872f0f9e)) (q (w 0x945a08011001e 0x17633c800301ca 0x1d4a089c3ab05bd 0x52c08981a192d6) (w 0x2d0400387ed03ba 0x1e9c00180e5004a 0x44e008800d001e 0x248c32984990b8d)))) (q (q (q (w 0x17602e8a30834f 0x71c33d84130b89 0x44c02e800301ca 0xe9406d830083bb) (w 0x295c0ee86cd0dda 0x52c3a98655070a 0xaa415682ab12ba 0x69c02e867b0542)) (q (w 0xb4089831d038e 0x3c006873d0e5e 0x3940128b410022 0x47c40240258006) (w 0x119202ec637004a 0x36e02e83c30c76 0x1e0c0a5818708c9 0x8f2089c00301ca))) (q (q (w 0xb4c167812d0492 0x151c3bf8a38823f 0xf9c341868514aa 0x1ac435783970aae) (w 0x68408983c301b6 0x3c00687830296 0x36e00180e50022 0x3c34385a10271)) (q (w 0x88401288050022 0x18dc2ab855b0e96 0x201401e86b10d66 0x44006800f004a) (w 0x52c29087a68227 0x44c1cb896b073a 0x44007800d0ea6 0x1dca089c00301ca)))))) (q (q (q (q (q (w 0x24f411c81310e9a 0x16841ad82330da6 0x1cbc3fe858d11a2 0x25f401288050e7a) (w 0xde450d833f01b6 0x3c00883970226 0x1dca09cc00d0296 0x1a6c338813108e6)) (q (w 0x1cf43978ae91252 0x44c00c8aa7067e 0x3940078011001a 0x25f409c86370006) (w 0x6a41ba413981b6 0x1b4c49e8b190262 0x1cf4016810f0e46 0x44c19f800301ca))) (q (q (w 0x15940078011001a 0x25f409c86b30d62 0x23443fe410f81b6 0x4e43588637021e) (w 0x43e0128805001a 0x13a209cc0670f6d 0x17e402d85730a12 0x150c34585390a46)) (q (w 0x1d2c09c837d12fe 0x155c1cb82c70efe 0x17435881130d5e 0x1ff43f6803d0bb2) (w 0x4401288050b42 0x16e087800f001a 0x43c02d87590785 0x36c4be800301ca)))) (q (q (q (w 0x61c3c1814a80b7 0x2d043a183c30032 0x9440287ed00b6 0x3c008800d007a) (w 0x29b202ec00301ca 0x1a4c33f891f006e 0x4c43a686e1099e 0x1744be893d0da6)) (q (w 0x52c0cf81a90346 0x164430781870b66 0x1cf4397802d000e 0x1d0c1e1800301ca) (w 0xf401288050fda 0x4400c80af1472 0x16c5a0800f001a 0xe841fb85d88007))) (q (q (w 0x360688886800f 0x3e3528551144d 0x2132008c3c90005 0xe3c1ed40198efe) (w 0x9c43594025866e 0x15d43da402d8d5e 0x223a01bc0310066 0x12d44e58b51161a)) (q (w 0xf615486710ce6 0xf6c1ef82950e15 0xb417a888e80b7 0x13242ad89f11292) (w 0x1a0c279405d934a 0x229c1ed40db89d6 0x5ec286838681cb 0x135c26a87ca821f))))) (q (q (q (q (w 0x122406384f10362 0x1a4c5d9863505d6 0x44e19a80cb0b42 0x1a2c2ee8aa109e1) (w 0x1a4c31588c1124e 0x4ca09cc0cb0b42 0x18d424484f109aa 0x19840ec81391766)) (q (w 0x32c2d08693010e 0x1f2099c5df066a 0x1a2c26a80c70362 0x197c2788003120a) (w 0x2ecc31a81130912 0xcd406585a10d26 0xf5a089c9fd0266 0xa0c0b7814102be))) (q (q (w 0x23c42ec865f03f6 0x644278840307de 0x8fc34582bb0f5e 0x230449382e116ba) (w 0x1a4c44380290c56 0x44c19a80cb0b42 0xcd406586348267 0x31c0d888948273)) (q (w 0x1a4c34584d709aa 0x50624484f0818f 0x2af40998b230271 0x16843498113018e) (w 0x174c025820e818f 0x120c17583f902a6 0x168455e868b00ce 0x1a402588e08227)))) (q (q (q (w 0x1752099c4890806 0x12c20c81530bf2 0x44c034829b0426 0x168419a88950266) (w 0x34444380cf0192 0x31c16d82b90d16 0x210c58288508227 0xc0a09cc9f11382)) (q (w 0x4e440c884d01be 0xa7c0ba83d7072e 0xc2d582b5056e 0xec3d285af08ba) (w 0x27240df81d90ba2 0x33c034804b0536 0xae419a80c701a2 0xee59785df0576))) (q (q (w 0x2bc2338a130d75 0xf6209cc68b0d12 0x144c233414b88a6 0x173c2d781390296) (w 0x33c02589c90ba2 0x18cc3d785e30536 0x2cbc01d862f1356 0xad415b82b9066a)) (q (w 0xbaa01dc5df0576 0x17442e682090532 0xa09cc62f066a 0x2cfc03fc08100fe) (w 0x249431781390b5e 0x13c406782db0096 0xec03384830916 0xae434586890d26)))))))) (q (q (q (q (q (q (q (w 0x272201dc5df0576 0x31c2e780cf0096 0x102431786350fa6 0x31a040c5df0912) (w 0x1394492400d801a 0x20400689ab0bc6 0x3619a803b0912 0x178c12d80cf0265)) (q (w 0xcd424489ab0c66 0x19b405784668077 0x10640a985d51786 0x84c105804b03b2) (w 0x2492040c6330536 0x33c04040c78916 0x31c31985e304b6 0x1a2c19a803b1356))) (q (q (w 0xaec15c8689112a 0x18ba01dc00d0226 0x3601d800d0226 0xcd45128b2f0cb9) (w 0x1a4c26a8a968077 0x1f403f4081801a 0x3240d8808100fb 0x1a4c19a82e516d2)) (q (w 0x1ad402e407f801a 0x212c43788851762 0x1e6c3ff87d11102 0x2cf44d7405d8d36) (w 0x135445b862e8103 0x31e006869300fa 0x1a4c06484d709e1 0xf34576805c8227)))) (q (q (q (w 0x175c2ef804b0412 0x17ec34684d3049e 0x1694271819d0c5e 0x31c00b81d50362) (w 0x183403f836506f2 0x122c0898693066a 0x2494006803b0912 0x36006803b0916)) (q (w 0x176424831f1029 0x1fe26d84d900f9 0x31e40c831f1099 0x44e2eb84af0cd9) (w 0x4ce034829b11c5 0x2c2209cc20307c1 0xebc001414b82c6 0x5be53c827d02bf))) (q (q (w 0x68632f86610005 0x220a0d3c1651611 0x96c0db41dd8e8e 0x80e242863283f7) (w 0x204a110c60f0ce1 0x13b2119c8190c76 0x8f634980d10a9a 0x77c1158661050d)) (q (w 0x166452641df8006 0x19541cf86b0847f 0x93e31f877e8493 0x218c4328ad910bd) (w 0x163c2ca81ce84b7 0x1904248867084fb 0x3ec04f80c0850f 0x16941d0409f81f2))))) (q (q (q (q (w 0xccc5a140c1802e 0xb16162807c852b 0xb3e2b6856f0005 0x1f2062c0c500f9) (w 0x1a9a15cc2b90576 0x14342c542bb871e 0x9e400142d382f6 0x24b42d586bd0ada)) (q (w 0xb3c4964279876e 0x20ac053881e85bf 0x207a175c3b70756 0xbce17580a70bca) (w 0x194417986bd1055 0xf6c175825515f2 0x5ec40d82eb07be 0x9cc14e42eb900e))) (q (q (w 0x92c1ad4273857a 0x9ce15e83d704e6 0xc54516832505d5 0xeec00142eb9036) (w 0x15843d042f38d7e 0x86c38c872b00ea 0x3ac01c42f5892e 0x216c151883c8073)) (q (w 0xbe62238b2a81d7 0xc0e33186650005 0x482189cbc11031 0x17b41b183890162) (w 0x2e7c3358b2504fe 0xf041e786bd0962 0x169403e40b1857a 0xd4e34489890b46)))) (q (q (q (w 0x180a1c3c2a10cfd 0xe2655a87d3138e 0x2cd21ccc0cf0d71 0x95c034439f84ee) (w 0x122c1ed83d90276 0xc2c13a82de8277 0xc32f880084af 0x5ec286858284eb)) (q (w 0xb1616182c48743 0xf6a13acabd04e9 0x1f21cfc3e1073e 0x62a1d2c90513fe) (w 0x11c445418b82f2 0xeee50c82de875f 0x3b2077c01301dd 0x4c09040ed8026))) (q (q (w 0x5600a81208027 0x1f204ec09d00f9 0xb0403e40b38166 0xb0626b807c8243) (w 0x1f208ec11d00f9 0x45c03e40c38186 0x1f6064807c822f 0xb02064c2bf0241)) (q (w 0x2bc51b412189aa 0xf0e44480c88583 0x2a72142c4d90509 0x5842b843c98552) (w 0xa1e2c78286879b 0x2b2058c0af0161 0x2dfa1e7c5a30b4a 0xcbc1ec43e38056)))))) (q (q (q (q (q (w 0x1a441f343f7876e 0x104e2d58ac28813 0x224a21ac2cf1226 0x22ac1f5896f0aba) (w 0x1e143f38bbb055a 0x132442988550c72 0x152c2c2445390a2 0x114c406850902f6)) (q (w 0x104c42b848f015e 0xb7c167883f086a 0x941c3882e8827 0x524229402582f6) (w 0x20fc012880d1452 0xee442a8591125a 0x2bc42884c910ae 0x114a0a4c4131556))) (q (q (w 0x2144264885311aa 0xe1c012880c870f 0x215c1dc88550b22 0x2aac05788510992) (w 0x960a485570826 0xe1e0bd833107bd 0x23fc40f895f105d 0x2ddc3654435969a)) (q (w 0x10d42bc86a507a6 0x9e457a8283070e 0x183c0a48025107e 0xee4041808710aa) (w 0x215c2098aab10a6 0x16fc17f40258d1e 0x280403e41498cf6 0xf4e0b180ec8507)))) (q (q (q (w 0x19fc48382cb0d35 0x131416f44138b1e 0x114e28480da886b 0x11961b989d10d39) (w 0x119e18c82a101fd 0x2e62245c9790615 0x10ce2bb84e90866 0x12464b9815d0029)) (q (w 0x4e248815d0025 0xca41d588fd1132 0xb3c36043838706 0x126615a87548923) (w 0x126e1d983b50005 0xa254c5650e7d 0x4ac07d427784ee 0x12d62848a16895f))) (q (q (w 0x13561cb86cf1291 0x276226bcb1d1415 0x30c08144d98a62 0x1acc0a889a68207) (w 0xcb61968a6a89b7 0x9be2e2826f0b81 0x13242ae80dd09fd 0x13ce15a809689d7)) (q (w 0xa72290c3ab0bc9 0x5d41ed83df0716 0x1aec1dc82ce8a87 0x4822a6c6bd0a8f) (w 0xb122acc687033a 0xae4346455d802a 0x220402f887c8adb 0x2ce43968b3680bf))))) (q (q (q (q (w 0x2fc0008bbe8adf 0x2fe19b87d48003 0x95414e8af915e9 0xcc40bd838707b6) (w 0x1a2c2744255876e 0x27c4441429d8d0a 0x137414583970ae3 0x132449f887503b6)) (q (w 0x1abc441428b90c6 0x177414d86371272 0x10141f780cd00d2 0x76c198829d09da) (w 0x32434586850d12 0xd6444043ef82f6 0x9c1f7852d0a96 0x21d41458509056a))) (q (q (w 0xa2e43184c9127e 0x1340bd85091285 0xa2e19884c90516 0x13fc1b2867d05a1) (w 0x2e41d582730646 0x41c140883901aa 0x5ec2848477020a 0x2bc1988827009a)) (q (w 0x2de21acc28b10da 0x76c357863713aa 0xfbc205850287df 0x269c43a802704be) (w 0x2d7a12fc88110c6 0x544188847f03b6 0xb43598a8d072e 0x35446c803f0d5e)))) (q (q (q (w 0x1424289847704be 0x218c3fd87cd0662 0xa2c43680af1106 0x2edc43b403f86b2) (w 0x220431c887c84bf 0x113c43c428b90ee 0xfbe06f894886b3 0x18ec435444f908e)) (q (w 0x1f4172447790da 0x37406c889089ff 0xefc1de80028ae7 0xb1434643bd86b6) (w 0x15e656c886e8aef 0x2084419896b10a1 0x4a409680fa8b37 0x78c5ac830c8253))) (q (q (w 0x16be53789c4861b 0x16fe2ca82af0cfd 0x170e15a832916d1 0x2d1205fc50b017d) (w 0x177c2e3c1db0786 0x173e00480028b9b 0x19da2e9c9ff00f9 0x24c3fd85d58c36)) (q (w 0x42c1a645e58122 0x8544b08348869b 0x6045c045ed8c0e 0xd3228ac515099e) (w 0x10ca1a6ca4f0bde 0x18641a644338af6 0x145433f434d8b3e 0x17941b582a3069a))))))) (q (q (q (q (q (q (w 0x1a74298843708f2 0x233c2f2836b160e 0x273443687cd0f2e 0x161a1a6c0af06d6) (w 0x124409fc13f094a 0x5a41ca82cf0006 0x16c1ed8b4d0536 0x20541db817b070e)) (q (w 0xc6419288271092 0x27341a683150646 0xdac34a82c7067e 0x24b4505843a80b7) (w 0x286421d41698a5a 0xa641ef817b1026 0x1a740b482cf0772 0xc54191832505d6))) (q (q (w 0x26745bc4169858e 0xdac5bc434d86d6 0x166428885fe886f 0x19fc0c286cd0bfa) (w 0x1b8446780370a2a 0x1c640008acf01e2 0x1b5437c82d10dca 0x235c58384790bca)) (q (w 0xdc434e8a950546 0x1643a8853306d6 0x1a745838479152a 0x235c1b885e506d6) (w 0x16ac00140f18546 0x16ac3318002830b 0x2a7c43a42d18a9a 0x24b44c180f110da)))) (q (q (q (w 0x5a41a682cf086e 0x2bc1b582a300b6 0x3c64ce82d080b7 0x2c1c151851514b1) (w 0x20b4c36b0d3a 0x1b5437286f90e32 0x4bc50387e10bd2 0x2c1c34e832508f2)) (q (w 0xb5400f898f0bca 0x1b82000c2a306d6 0x842f2853102d2 0x91c1b5869d08f2) (w 0x1b420b4c001160e 0x19fc38c84cd0996 0x8436985ad0bfa 0x4945c08181048e))) (q (q (w 0x842f282a3150e 0x1a7423c8001048e 0x2a943e68b0706d6 0x655287cd02d2) (w 0xea0b4c5391415 0x2f429182b908b2 0x2c7448540bd89a6 0xa6c034418180d2)) (q (w 0xde415b8b68848f 0xae401d42d1866a 0xd3615a84de85ab 0xc3a21bc6db051d) (w 0x10ee2d085dd1676 0x137e07d83370fad 0x1ffa277c40309dd 0x244049838f0baa))))) (q (q (q (q (w 0x13e619184f88a23 0x1ffa28ac32314e5 0x167e4fe857b8bca 0xa14001848913d9) (w 0x2dc08a811d0236 0x3e208ac35b045a 0x24c2ea428581be 0x1a4445245ad8122)) (q (w 0x2e6c17445d58ffe 0x17562ea859f0d26 0x1a4418a838f05c5 0xe3c19b82e28bcb) (w 0x23404780fb0fae 0x179434885d50172 0x23c18a84de8bcb 0xd945b480b9011a))) (q (q (w 0x1ffc2ea84250da6 0x1bc027859f0bca 0x144029806b00da 0x13e627c87de89bf) (w 0x2c6421244df89be 0x13c26f819f0b3e 0x14c035806d00de 0x33c58845d580a2)) (q (w 0xc7419387e30fae 0x1ffc26f819f14e6 0x14543ef45d58baa 0x137e26f819f0baa) (w 0xc743ef82b50fc5 0xa1228ac4df0646 0xad43f1808d011e 0xa163eb84df0a2a)))) (q (q (q (w 0x1fea26fc40309d1 0x27842eac60d0cee 0xe3e0488093071e 0x67c36983650839) (w 0x13c035842514e6 0x144037805300da 0x1456142859f0a2a 0xcdc28a838f0ffd)) (q (w 0x1e8a142c4f9050a 0x1a4c1cc438f856a 0x324201829c89f3 0x138c0da8b328a2b) (w 0xad40dac0cf0d26 0x4822cfc2850fb6 0x167c271c4e30362 0x167e14287db056a))) (q (q (w 0x1374373876f0191 0x16840ed85dd004e 0x102c2ef8a908bcb 0x76c2d085dd122a) (w 0x18ec31f87f70fe6 0xa143ed808d0126 0x2d3424845ef8c6e 0x18dc2f78803076e)) (q (w 0x1f6c0bd87fb151e 0x131424845fb850a 0x17bc40145fd876e 0x1f6c15a86370bfa) (w 0x1fea2fec7fb050a 0xc943ef85fd0cea 0x24404985fb0fae 0x183c20487f68bf7)))))) (q (q (q (q (q (w 0x24c2d686770ffe 0x161a2d6c7fb0122 0x16b43ef45fd91ea 0x16b62fd87e30632) (w 0x6d22f7c5ef151d 0x35407c41b589c6 0x144628887fa8bf7 0x67c3ff8b4f0ff5)) (q (w 0x144417282e10d22 0x25142c780fb0172 0x23c02780511222 0x1bc036806b00a6) (w 0x1f6c19585ad011a 0x17ec3eb82b5050a 0x1f5c2d6808d011e 0x10d43ed408f8b3e))) (q (q (w 0x17bc3fd4435850a 0x1fba21ac4351006 0x164451a84c90a26 0x43ff83e7084a) (w 0x10d434282bd0fce 0x1ac029804f00a2 0x23c3ef806f00da 0x10d619d8a82811f)) (q (w 0x58c26b829b06a9 0x5ec0878b0902ca 0x1a8a0b1c0470676 0xd5604880930baa) (w 0x18e440185ed0fed 0x2a3c30686370c7e 0xaa404880930cee 0x22fc3fd808f0fc6)))) (q (q (q (w 0x1a3c1aa8365114e 0x184c40143558af6 0x1fec33a86370c7e 0x24404983550fce) (w 0x1094307867686ab 0x24c02885d70b42 0x1b40358053009e 0x1fcc2ef809100de)) (q (w 0x13e14287db06aa 0x1fec0278637151d 0x17742d087f6809f 0x2a3c33b86370c1e) (w 0x2614217840b0ff6 0x1fac048808d0126 0x1a1c003404f809e 0x16a40f386bc800f))) (q (q (w 0x245c40181970c0a 0x13c0df808f0b76 0x1f9a028ca8f0c6e 0x1af41cb8a2b0762) (w 0x6fc04787e30b5a 0x3144934053809e 0xa8410080690fbe 0xbec22e8bc308aa)) (q (w 0x16b41cb816f06ae 0x7540df808f0fc6 0x168402782850fb6 0x10243ef406b844e) (w 0x13c0df82fb0542 0x1b62d6808f0fc6 0x1fbc28d852d1135 0x1be1ae8109022a))))) (q (q (q (q (w 0x1ab4037868507cd 0x180c221806b00da 0xdfc31b85a10c0a 0x6fc40187e50fce) (w 0x16b404787e3009e 0x1ffc02887f300a6 0x1834307861b0fee 0x24c54786770c6e)) (q (w 0x2c9a027c7fb0122 0x146108821303aa 0x24444bc83cf05c9 0xad40ed89af0656) (w 0xcc01a891880a7 0x1b636a832080d7 0x29a2037c5a512f1 0x32c101408d898e))) (q (q (w 0x27f415d80cf066e 0x152c284817b0b16 0x1ec419185bc811f 0xc9c2de408f811e) (w 0x24449287b08123 0x23e2a5808f0f52 0x1ac3e2800d0575 0x23e04787ad0a96)) (q (w 0x1f044fe86fb0f91 0x23c3d882a30a26 0x1a3c2a589990f72 0x1ea40b580f2811f) (w 0x1c9c0b485870172 0x13242ab87c10a72 0x140428184b307f6 0xc401a842f085a)))) (q (q (q (w 0x274a048c7bd005e 0x22b40b487a9064a 0x155c3a287e10f82 0x11c425d867d0992) (w 0x10bc21685010a06 0xbc0188765006a 0x13c04787d100e6 0x1ef404886930f62)) (q (w 0x1ee4013803680e7 0xfec21640378002 0x1a4c017803509d2 0x36c2db85828123) (w 0x24629c84e90122 0xc944e9806d01f1 0x1c4018876506e2 0x13c04787d1005e))) (q (q (w 0x1ed427987c880db 0x1eb418a831f017a 0x1c9c05c8b3901ee 0x1ea403687b10d26) (w 0x1f0429c80910a12 0x131c33e84c90aae 0x140c1fd84b3096e 0x1cc216842f0a02)) (q (w 0x1f440178031006a 0x1f12036c7bd011e 0x23c3e8806b006e 0x2e435485e2806f) (w 0x3e407b855702d6 0x1ea4046823d0a06 0xdc3d88487066a 0x141c0178031006a))))))))) (q (q (q (q (q (q (q (q (w 0x1d34543403580da 0x19e426481270d32 0x1d9453480f901ee 0x23c3e8802f0062) (w 0xcc0fa81a9009e 0xc601a87ad005e 0xc43d4864f1421 0x1ec4036808f0fa2)) (q (w 0xde01a87ad0b7a 0x23c3e8861b0f99 0x33c19b82e680e3 0xdc018868b0f52) (w 0x7d4349819f00e2 0xcc01785bd0f62 0x185a017c0350f5a 0xf0c0ed84dd00de))) (q (q (w 0x1ed43d485df008e 0xc8c18c83250f5a 0x1b403587c50f62 0x36a018c02f062a) (w 0xcb459784070a92 0xad4036850b019e 0x1b4c3e440338062 0x21420d83650876)) (q (w 0x177c04081db00a6 0xcc3d483270f5a 0x1f4403587c5056a 0xbc18a806d011e) (w 0x1ea2019c0310d26 0xc7418f87ad090e 0xbc01880330f6a 0xbc44f8402f80da)))) (q (q (q (w 0x9dc1ed40319292 0x13ba019c5ab07c2 0x16ac2c44035819e 0x14e2ad8a04806f) (w 0x1a2c342850b0069 0xb6401940358572 0xdc2a6810104c6 0xce0bd82b9066e)) (q (w 0x162459980ef0165 0x2d9c05f838b02ca 0xd40bd8693019e 0x2d9c3548b2e806f) (w 0xd40bd850d006e 0xd601a8b66806f 0xd241a781230149 0x1a6430d81dc80d7))) (q (q (w 0x177c2d0827480db 0xc3c1e9830a80df 0x1ce01782b280e3 0x2364118ad9104d) (w 0x1c92047c04f1125 0x2532048c02f009e 0x13c36e4093809e 0x2ce02788ac814b)) (q (w 0x16205ec04f0dc1 0x13c3724059809e 0x31602786d4817f 0x1d6017804f00e9) (w 0x32e017804f0dc5 0x3be017804f0dad 0x3ce027802f0dd1 0x406017804f0dd9))))) (q (q (q (q (w 0x426017804f111d 0x1b3208ac02f1151 0xbc2134123805e 0x160178004824f) (w 0x29020b4c04f150d 0x232a0b5c04f005e 0x13c56a416f805e 0x6a60278958832f)) (q (w 0x133a0f3c02f0ee1 0x13c0a641f5805e 0xbc03b414d805e 0xbc5794077809e) (w 0xbc027810a8403 0x13c01789348217 0x13c017847e8407 0x98e02787728427))) (q (q (w 0x253a13ac04f0dbd 0x13c08c4277805e 0x38e02780e28233 0x47a11bc04f046d) (w 0xbc2af411f809e 0xbc18b4285809e 0xbc00d42b3809e 0x13c022401b809e)) (q (w 0xbc01e4045805e 0x13c17a403d809e 0xbc1f142bb805e 0x13c1d342d9809e) (w 0xbc17c42e7805e 0x13c2b942f1809e 0x13c5aa402f805e 0x37c18d8300809f)))) (q (q (q (w 0xbe608a80a485eb 0x1402112c22500d1 0xc6442342f785ee 0x4c40b44301906e) (w 0xc5e0d882d08617 0x36a18dc6db0ce5 0xf1c00843218a16 0x4840ea80c08023)) (q (w 0x4840f080068183 0xd263868108800f 0x54a1a7c68b09c5 0x42c1a541538b46) (w 0x168432f860a8697 0xd5e03e84ec86ab 0xcb2086c3390219 0x1cec052432d856a))) (q (q (w 0x1c615f80708673 0x4bc257418f831e 0xe9e33e82f6857f 0xf0e08087110399) (w 0x8141ad83cd0ab9 0x18f41784205815e 0x18615b806085e3 0x2921adc9cb04e9)) (q (w 0x191408443c784ee 0xf4e19989ea879b 0xf8620384bd0881 0x83e10782530421) (w 0x83c0e980e70205 0xf8403488bb0806 0xeba081c0470666 0x39c187420f81d2)))))) (q (q (q (q (q (w 0xcec0bb42118666 0x94e191895682ef 0x1dea187ca130005 0xa9415385b5000a) (w 0xcbc2e340058cf6 0x3360668176854b 0x38a0bbc3370839 0x72c0d440e3847e)) (q (w 0x8fe08a87068397 0x422009c1370025 0x32c38241378e12 0x45c1ae40cb82da) (w 0x111410b82f8822f 0x17c42f982af0892 0x42c03942af8cfe 0x5cc074810480e7))) (q (q (w 0xbe601682e682e7 0x2142199c0750e3d 0x20ca0e0c80f0382 0x20aa1d7caa500ee) (w 0x22da1f0c821015e 0x2e406d43e3856a 0x246413783c28813 0x19a40c2426f8b1e)) (q (w 0xaba0c2c54d0cce 0xd5a157c67f0562 0x25e21abc1210d26 0xb0c53143098612) (w 0x3f44d186708587 0x103c0e743c388f6 0x103c15582fa883b 0xe9634983a4881f)))) (q (q (q (w 0x11dc31f85e510d1 0x1acc31b839710da 0x155c16788710d5e 0x16cc166869a884b) (w 0x21b4213c58f0c36 0x21441d589f710d2 0xc5419188210002 0x83a216c3191086)) (q (w 0x10b4419417182e2 0x48447c8356841f 0x186c436442d8d26 0x23340138868885f) (w 0xc2c122836d10a2 0x11a421786990d36 0xc7c42182b50076 0x83c3c58509101e))) (q (q (w 0x6c44da8b688887 0x110c2a4842d062a 0x83c15a842f0076 0x2ccc1c5810c8363) (w 0x43606781b50d16 0x6c4421831f101e 0xb4a0d8c20f0d26 0x1345978b1d0986)) (q (w 0xe644b4834d04b2 0x210c0bd80cf0a12 0x2084193831d101e 0xc5410786930362) (w 0x36c203804c8363 0x5ec067850912d2 0x83e1c58b1d165e 0x2ea40c7c18f0859))))) (q (q (q (q (w 0xafc0b442598d26 0x287434d869d0486 0x964283885d0082 0x6c43c58ba9033e) (w 0x11a458e86930652 0x7c40b64243901e 0x37434e812b0a66 0x217402080fb01ee)) (q (w 0x5a206ec1b10a0e 0x21b455d869d0256 0x6c43c5804101f6 0x174421041f188d2) (w 0x1b0c220858100e2 0x7c442e84070986 0x5c1bc88510652 0x90c05c80dd085a))) (q (q (w 0x2c741b28469101e 0x83c0248b2f0716 0x63a0f8c3291042 0x1c120c7c5490652) (w 0x9040a2816d018a 0x287407b812901f6 0x141c06e885d0082 0x6c43c58469031e)) (q (w 0x182206ec19f101e 0x354188849b08ba 0x169c0df80fb81ee 0x21744358041166e) (w 0xca40d885071632 0x21ac2d380fa8253 0x10459b8b19037e 0x21b207dc3290362)))) (q (q (q (w 0x100c274852d1252 0x93409480fb10ba 0x2dd4090807d03f6 0x203c05c819f01ba) (w 0x7c4535834d05c6 0xca415a86931042 0x3ee3c1886e81bb 0x4a6122874d02d1)) (q (w 0x2c6449e81458262 0x63e3c589cd0b22 0x1e2c49481450d35 0x21a4483858f0c36) (w 0x3ec0c7886b1362 0x51e0a3816c828b 0x3ec0a28ad910e1 0xe5c4d780dc82db))) (q (q (w 0x19c53c8606831f 0x6d41da845501da 0x20400689110076 0xcfc15a80dd135e) (w 0x63c35884770c6e 0x21c407d816d10d2 0xe0c42840dd828a 0x15c29940dd81ba)) (q (w 0x1a6434d813106ea 0x1c8c3a4861b058e 0xe8c48089a501e6 0x51443880dd1086) (w 0x5ec47b40ed81f6 0x291c0e080d5066e 0x51443881b1067e 0x3b406e884301f6))))))) (q (q (q (q (q (q (w 0x153443840dd90da 0x181412588c081db 0x21bc43486a70b42 0x183430d863f08ee) (w 0xa2443686770cea 0x1fc44fe886a81f7 0xeb40af414590da 0x153c24286a682bf)) (q (w 0x21c41cb814482db 0x1fc443541458a8e 0x1942a786a7110e 0x161c0bc8886831f) (w 0x76c42141b18d4e 0x166c1fa85dd0eda 0x230403187b310a2 0x21ac2ab85a10362))) (q (q (w 0x21a40c787f10d66 0x2702031c0dd11be 0x155c421894b096a 0xebc42886b30756) (w 0xe5c06e88330f16 0x514438886d10de 0x16843df41b18a8e 0x57c23b849f097e)) (q (w 0x21a41d788510d62 0xe5c06e878b11be 0x151c438814510de 0x161a0a2c86d0362) (w 0x4ca0d8c17b084a 0x1544460854f0722 0x76c45088688267 0xc0cd829510d6)))) (q (q (q (w 0x214442e80a70532 0x130c242847d10e2 0x9e41bf8391097e 0x5ec1c383db01ca) (w 0x51406e88330662 0x11dc144867483e3 0xdfc0ba819b07be 0x121423e816d0006)) (q (w 0x12cc0a28067097e 0xf640bc8246841f 0x822072c8a701ca 0x19c14c81d7037a) (w 0x21c20dec32f01ca 0x12c0de8491041e 0x37419780e50986 0x1a20dec1f1028a))) (q (q (w 0xf74435817914aa 0xaf40b680fb030e 0x251c438859b06fe 0x37441981bd1042) (w 0x8a20dec4b3028a 0x5142cd837f01f6 0x297443541d781ba 0x11f41bf88510336)) (q (w 0xf6c14c829b090a 0x5ec19d83df01ca 0x6f40eb8843028a 0xf44107419b8966) (w 0x6f40eb8299114e 0x75e25980fb0966 0x18b443584770441 0x5e42bf80690d4e))))) (q (q (q (q (w 0x5b6259816d07ba 0x75c0b6837f0381 0x210c0a288710336 0x21420b6c54d037a) (w 0x374419805b0c26 0x15e202dc16d10de 0x66e02d887102da 0x12cc0a280fb07b9)) (q (w 0x16c34d836510e2 0xd7a07dc16d10de 0x89c24f8463002a 0x173a0dec0690f66) (w 0x5d40de84bf090a 0x1a6c1b280fb02f2 0x21440a285a10c36 0x21bc06e878b075e))) (q (q (w 0x21a402d887102da 0x11dc4d040fb8336 0x21bc25980fb10d6 0x16e0b6805b10e2) (w 0x112a07dc6bd10e1 0x167423684970672 0x19c20b6c5f30bea 0x27bc0bac0b303ce)) (q (w 0x1bac1b9816d04d2 0xdc44e689370fe2 0x21ac30880ed08ee 0x5b606e88330f16) (w 0x1ac44f7831b02e9 0xc2a0bac78b0d5e 0x28c410419b8f16 0x28c55641bd804e)))) (q (q (q (w 0x210c23380750e3e 0x21a40cd8473037a 0x5d431f86450c8e 0x374419869b0d32) (w 0x1e2c1d788510c36 0x3c40b6419b81ba 0x6f61b988ec82db 0x21c40de83710335)) (q (w 0x5b606e883302da 0x66e0b689fd10dd 0xcbc19d81c11085 0xfec34785ae837b) (w 0x70643585910d92 0xda4249816b031d 0x884357836506ce 0x153c07684770382))) (q (q (w 0x5143c580e508d2 0x66c435816d10de 0x37441988510546 0x3b60a280fb037a) (w 0x20cc07681871041 0x3b60cd886b01ba 0x5ec0998b4d0361 0xc944218821101e)) (q (w 0x20cc18a83190646 0x5b4437805b01ba 0xaea076c0ed01f7 0x18c4a088c704d2) (w 0x1b2435781a5035a 0x183c23b80fb0b66 0xdfc2a688710b22 0x66c43580ed067e)))))) (q (q (q (q (q (w 0x20cc02d816d10de 0x1a6202dc86d01ba 0x18e3068a490616 0x5d2076c15505cd) (w 0x1a641b8869b06e6 0x16c31b80dd1066 0xe5c3f840fb90da 0x2304443848110d6)) (q (w 0x161a099c86d0aa2 0x16c31b8133162a 0x183407d886f10da 0x99419984368267) (w 0x185433980fd02aa 0x21ac0c386eb0fe2 0x20cc0998179110e 0x21b402d863701ba))) (q (q (w 0x4ce30680fb10de 0x19d4358828912cd 0x161c1bf84b3037a 0x21b402d86370d4e) (w 0x26041ee41458266 0x51446083910536 0x57a0a2c05b0c6e 0x21ac52a8b630956)) (q (w 0x1a9c34088c1030e 0x166c1bf89c308de 0x37441981451042 0x516099886d00b6) (w 0x214415189fd0381 0x152c353836506fe 0x5140bd880f064a 0x4cc43680dd1066)))) (q (q (q (w 0xcc415e830c8267 0x21bc30d80fa828b 0x21c207dc86d0266 0x28ba099c0fb030a) (w 0x19cc1438acd1592 0x61c30786c90be2 0x26dc047416d95c6 0x50c1f584150542)) (q (w 0x21ac1dd83031086 0xb04459891b02da 0x18dc06e88330f16 0x21a407d887100b6) (w 0x5b207dc86d0266 0x1994434886b0b2e 0x37441982cf0cd2 0x3ec436805b0c6e))) (q (q (w 0x16c31280fa81bb 0xd8a02dc0dd10e2 0x4e15e83bd0026 0x48434984df06ad) (w 0x3ee158812281bb 0xba41728335036d 0xb9a099c379056e 0x944102416d84da)) (q (w 0x1a8c46085530aaa 0xdfc4fe83b11332 0x244c17941758d1e 0x52428041799556) (w 0x63e1fd8a748293 0x66e0d482a7136d 0xaca0d6c5a90e81 0x2ebc58541b194e2))))) (q (q (q (q (w 0x7062d482c2837b 0x75e25884a50b05 0xe7a09bc1370435 0xb6c2e941398272) (w 0x7c6057805a83cf 0x170a0bfc1eb02fd 0x1ca0f5c365033e 0x1ce0548449088a)) (q (w 0x1964054c0ef0eb9 0x45e162811681df 0x17cc4128afb106d 0x9fc0094205932e) (w 0xaf40578799164a 0x4e04180870782 0x104417b40af85be 0x63e0c784e88413))) (q (q (w 0x16a107ca891101 0x148c02d421b8a56 0x89e2d08bc68443 0x3a114c68106a5) (w 0x193409d400f8d1e 0x90e19585c88277 0xef2123c3290931 0x177c152424b857a)) (q (w 0x33628580cc84b3 0x2b920a2c49b0289 0x8411b42658766 0xbe02a802e846f) (w 0x22d2108c0c90421 0xc1c184426d864e 0x606283818084ff 0x13f2008c0111649)))) (q (q (q (w 0x1940c542958a9e 0x62e251843280cb 0xca152c33f1659 0x142c0814033856a) (w 0xa0e34982828207 0x150a139c33104e5 0x142c0b142b38106 0x95e15a825682c7)) (q (w 0x16a15fc4d300b5 0x116402d407f80fe 0xb0e230805a8583 0x16a169c45f00b5) (w 0x14ec02d42db8a72 0xbce29e805a85c7 0x16a17bc56700b5 0x151402d43038ad6))) (q (q (w 0xc2622b805a860f 0x16a08dc11b00b5 0x47402d431b88b6 0xc76292805a823b) (w 0x5202dc52900b5 0xc1413f40158a1e 0x9ce1d5827284ff 0x95a182c67b074d)) (q (w 0x10dc14942578652 0xcc616d82208527 0xce62d281e10915 0xc9413d8001102d) (w 0x2bf41e2427b858e 0x25544044353862a 0x155c1ef817b06af 0xb3c1dc81f10992)))))))) (q (q (q (q (q (q (w 0xd8c19d835686c7 0x7c426485570532 0x15321abc82d059e 0xd5c41a8b650c6e) (w 0xd5e35f81851742 0x134410b823f082d 0x17cc45588cd12b6 0x27a45198a4f0cfe)) (q (w 0xf9c417899b106e 0x53c1d88ba1106a 0x1df40f88357030a 0x2a045514217905a) (w 0x4211fc1f113fa 0x4040ab814301aa 0xd1c10c81230256 0x146441782b1055e))) (q (q (w 0x111c22480731406 0x16cc10a818d0476 0x7c430785f31282 0x19f433d829f0efa) (w 0x12c431b855705da 0x4649683b70d7a 0x85c00883bb106d 0xa641a94011847e)) (q (w 0x1c52039ca2d0772 0x199c2ee8a7b0942 0x202441a817b1362 0x22e407181bf0b1a) (w 0x266c2478a2b0cfe 0xec457082cf105e 0xd5c41d83970772 0x20b43be88390022)))) (q (q (q (w 0x285a071c1f10992 0x55e26081238a1a 0x19fc00dc5990035 0x2b844cd81571062) (w 0xf14416877d0762 0x13240718073059e 0x5e441a415783e2 0x1cc167835702ae)) (q (w 0x24b4039c83901c6 0xabc298838081c7 0x1df4008883b13d2 0x20d42cb8a331072) (w 0x7c426483bb106e 0x38c1678013105e 0x49a008c18500e6 0x7d405e401381c2))) (q (q (w 0x8845da805a80e7 0x1a8418388a681c7 0x9a409b41578d46 0x5e603f8220826f) (w 0xc0c1ae868b0639 0x76c005418d8236 0x5e617981788017 0x216210bc3591105)) (q (w 0xbaa10cc84b015e 0x236211dc2c70646 0x28b4023817b0296 0x162a0a5c50d062a) (w 0x69c091423f9182 0x11c28688d902f6 0x48e1e28a2d062a 0xa6c09e837d0729))))) (q (q (q (q (w 0x130c072835307b6 0x143409181070296 0x28b4023831502f6 0x23b442540e5878a) (w 0x4140d385848247 0xf1418a854b0a12 0x4f61b281af0246 0x52e4bb89fd0601)) (q (w 0xc5402883d50279 0xf9c0894051945a 0x8d2089c1850d0a 0x67c089819d13fa) (w 0x28b40ea85a50296 0x1762089c37f035e 0xa6014860909f6 0xc045be863b0ce5))) (q (q (w 0xc5410582890052 0x2e940d780e5145a 0xb040bc4029830a 0x1fc44f881670602) (w 0x4f65d283970796 0xa434085090529 0xd4c0ff88a7078a 0x44c0dd8231027a)) (q (w 0x229c1c8837f030a 0x48c0d78051145a 0x1fd2014c1af06ca 0x6541a98083010e) (w 0xa640ec820b164e 0x5ec51683150052 0x22841804029878a 0x2114072852713fa)))) (q (q (q (w 0xd9401481af0246 0x1461b281228053 0x27f450585570f11 0xdfc2a58185174a) (w 0x3942f083c500a2 0x20fa014c8490052 0xf6c1d8812306d6 0x20b418a869502f6)) (q (w 0x1460d78029078a 0x694164834b107d 0xec41ff83fd059a 0x1b244bb8615072e) (w 0xd0c18086a50276 0x144425800f0d1e 0x20b43c0831503e2 0x6bc01480e50a4e))) (q (q (w 0x2cc1b9869a801f 0x186c1498677096e 0x2424079871b0212 0x28b40f486b10c8e) (w 0x149c42587e10f02 0x3c5d2882d01ca 0x3c5d28565035e 0x1460078ba50d66)) (q (w 0x183433b84b30bf9 0xa2414d88c10d4e 0xa4516805111c6 0x5ec0d7800f174a) (w 0xe5c1ed400f878a 0xc54014817b001e 0xbdc110400f878a 0x180a028c2d30053)))))) (q (q (q (q (q (w 0x974471408385a6 0x5642dc40878536 0x254c1ff871d0b2a 0x44e12082750526) (w 0x98c3a780770a65 0x20ec41e877d018a 0xc3a091c4730262 0xa742c180c313ce)) (q (w 0x1424116812101b6 0x120c244860b1192 0x8e455d8069105e 0x16843c984b30246) (w 0x18dc0bd8af10c5e 0x1a6c1b286990a5a 0xc6400881af1076 0x44c33b860d001e))) (q (q (w 0x7a434c869b0262 0x191c41d877d0c1a 0x3c18c8011107a 0x48e29381af145a) (w 0x2ecc35883971695 0xdf45a5413b8c9a 0x20bc2c184850c6a 0x1ac444b8557072e)) (q (w 0x5ec091813b0d5e 0x3c18c8011107a 0x48e2848315145a 0x8fc032848500d1) (w 0x5ec04385091182 0x16a032c123145a 0x33444341238586 0x8fa09dc065145a)))) (q (q (q (w 0x21e0438633090a 0x28b409d817b0a1a 0x2d2c5d9413b80ca 0x56c0b285850c9a) (w 0x5ec286810f1612 0xc54032813b008e 0x21c3174065945a 0x191c147408782f6)) (q (w 0x4f605c84528277 0x52e001822b044d 0x8da032c0650789 0x16c42dc8595048a) (w 0x56e34789c282b3 0x160c2598987035d 0x20ec35789710aae 0x19444b882f02b6))) (q (q (w 0x3c18c8011107a 0x56e1e2850902f6 0x29f44fe88ed1075 0x3c18c8011035e) (w 0x29fc177415b82b6 0x4441e8835035e 0x18120b3c00f0632 0xafc16d831d171a)) (q (w 0x29f42ab85a113e2 0x1943588a050c6e 0x4441e839d02ce 0x19600782a90632) (w 0x1ac411082d314f9 0x155c2ad82bf05b6 0x20f41cb815f0d66 0x12b44e7822082f3))))) (q (q (q (w 0x3042ed840b09f6 0x75c584820703fe 0x6340018509010a 0xf5c14c883d0062) (w 0x3940bc8b4b163a 0x440b38065105e 0xd940bd800f0632 0xc5451683c502b6)) (q (w 0x168432f8082801f 0x19632383cc8063 0x57c001837d022d 0x180c16982c30582) (w 0x20e00485a1035a 0x16c11081610295 0x21601882c1162e 0x1a242d3811d06c1))) (q (q (w 0x396160866e8183 0x45e16185a70c05 0x16c11081610169 0x1a2c5228120816b) (w 0x1a2c56e414b8d26 0x38c170415b96ce 0x169c27f41618b96 0x59e34986890b52)) (w 0x1a4c15c8a4500f9 0x2f3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8389091381),(1,13825851550),(2,22972247201091284382285828),(3,1044962121304572087),(4,1062978720179380399),(5,1040435979809530006),(6,130307631521961),(7,12215287865),(8,17114234932),(9,14499438109749965676548),(10,878288799226093659),(12,1144014368292954166),(13,34155954879298854141222916),(14,10201006085),(18,1148557008905388090),(19,127006143865001),(20,990907380635615322),(21,8389451853),(22,8523595823),(23,2877989338365145849879),(24,1062978720179544154),(25,1148536664383447193),(26,110513536540825),(27,110513133887641),(28,873798943896756375),(29,112162334195881),(30,7950984372329778167046885423374361),(31,900820541056614494),(33,145138219417609),(34,495452587550908420),(36,11275534473),(37,13423018121),(38,13423149193),(39,3431499766209613889540),(40,1058466872805679194),(41,69825095753783),(42,1677910021),(44,1842014031989407748),(45,990907380299677786),(46,100065759592505),(47,1135035757481656362),(48,104466155479210),(49,4807240588278902334203302762545156),(50,1765480880501809182),(52,13691617436),(53,85232590976020240381853719),(54,9371783759039090770012),(55,1058472919515340958),(56,828762947891519640),(57,27506124898046812728033284),(58,222656339492894),(59,4686036006804161781764),(60,69825901322313),(61,828761847977156744),(62,106664775925909),(63,14161297498),(64,1040444775902650537),(65,8781713157805925949530),(66,39216992813908486969379110500464689242),(67,1067481769044156569),(68,698225990808482368784529850389),(69,94569275646117),(70,1035920281795797032),(71,255039224581488759049782706180),(72,4169464116846073954334),(73,255039224581425708654999519236),(74,1098977826156290201),(75,9002839869819446075499),(76,1053941280126369860),(77,878300893853974677),(78,13020446739),(79,83417947822950443213070344),(81,68724644552745),(82,1747438439814627332),(83,92367500042293),(84,201765618565150),(86,106663500767381),(87,17114292407),(88,9408979016955893080247),(89,1769956437951479812),(90,66498668621144953944506458),(91,1058450378654703779),(94,1783467236833591300),(95,1823999633479925764),(96,71032767570948473843105882),(97,106663500783765),(98,1805985234970443780),(99,1144014371111813177),(100,13020618931),(101,351306061917175836),(102,110512261275801),(105,9297978767248043507774),(109,120960776175764),(110,990910678767673506),(113,8117513259417108389978),(114,628944875251336109586487287898),(115,873798943896707223),(117,1144016572014116915),(118,3505232689414258737198),(119,38085295888491167932071966),(120,2089195),(121,213860246470686),(125,14647012064539806285828),(126,62129655504975),(127,571987942693027871),(128,217708537167902),(129,70125335395019149645414553),(132,215509513912350),(133,225328059175747842285173432324),(134,134152566677657),(135,110512261243030),(136,69824491937865),(137,172884213773951873628061925075527443644420),(138,1751936541212688388),(139,1071986469458436186),(140,23576045938027306682605586),(141,102815008776282),(142,873801142919979098),(143,2515288684753101992690611342573572),(144,1728674),(145,8670960622023319175258),(147,1769950939722170372),(148,29622114080313628808151044),(153,9002853380617925836948),(154,9002835366219147919508),(155,23576378033471526839533598),(156,1049442079619719328),(157,91883048272674323580682280),(158,120959433646101),(159,8818543580162580283549),(160,9003078582042321592468),(162,1040444776171102361),(163,10625576818275759955996),(164,3800475180631012597782),(165,950362887817699497),(166,1906771832616264286537480967405586),(167,134702993670196),(169,8523341629039725543619),(171,139104597409882),(172,32643801340972504824741916),(173,120958897004697),(175,13825990843),(176,321265605030111418931814123033826539511898),(177,110513133789337),(179,1058470719619793077),(180,3431499763460834820100),(181,314460346836157933512206548996),(182,2877975834164675797022),(183,216060678782980),(184,7969898763984284410009),(185,7969822202789947973768),(186,140204712968379),(187,103366241058969),(188,7158183478496469524629),(191,56078381670437),(192,1098993771289608348),(193,69826169856038),(194,2089191),(195,62129588052009),(197,1099000918719471815),(198,8117423179728046776410),(199,9003002018649632243815),(200,102266259726501),(203,235231579674516340720154148868),(204,8338784108061866098851),(205,255045269395045269582056243204),(208,131407411994782),(212,31132459499919444575141892),(216,2555858464789129534728651158093854),(218,99517749076121),(219,94569275629730),(220,139104060408012),(222,1035930729572196446),(224,1058448727910678691),(229,264950300866611830669634060292),(230,10846928735012546469922),(231,10847144907794660253730),(232,11073888363),(238,1144016572148220014),(239,71032915225967506482290846),(241,8523251547150365376687),(242,69826572542043),(243,9003069553399569858709),(245,100617461145637),(246,16980476124),(248,2089050),(249,571987942156083236),(250,1787979085415464964),(251,8523669551),(253,130303403532450),(254,138554169589859),(256,213861655527428),(257,38387527320874626991898654),(258,70730646760470012400336938),(260,463924643192447031),(262,405366852450582597),(263,1135033558458400862),(264,7158160952250988773529),(265,33852800970086374374096904),(267,1144042963648626799),(268,1148556451766550582),(269,999914579554418778),(271,1062952328142102692),(272,999920077649821786),(273,9298212923639522451494),(274,1058458074095050908),(275,1058472919582498986),(276,1040456321110311093),(281,9371999915327724838936),(285,11274756149),(286,118761350144157),(287,1139529466940588192),(289,8560113508450185797768),(291,113261980065942),(292,69825901060143),(293,927844889882189994),(294,11476992165),(295,69826572509275),(297,29140413915156),(298,140200014839961),(299,1148522370866520241),(300,1040455772226904233),(301,1135033563357372488),(303,1144052859253260399),(304,102265051635863),(305,22971841336692315527544836),(306,100617260753065),(309,8486403093897627435090),(310,328785314934104084),(311,31132717862433863353253918),(313,6936818045461699231897),(314,22971398560786952654913540),(315,213860581916676),(316,17114259633),(317,1135009370879762485),(318,1324112719359836199),(319,8560329705972787765399),(320,1144016572014461040),(321,1058461374173585557),(322,68726657818628),(323,62129655570511),(325,1135035764393869423),(327,1369121227842879528),(328,10403119255),(329,1369164108997689384),(331,9297969753449839820898),(334,120960776175795),(338,98964435861563),(345,855785096418230431),(348,13020602547),(349,2576101250941131395784070798860322),(351,1728602),(352,129206375243866),(353,129206240960602),(354,13020651699),(359,17114587310),(360,102816485286052),(361,129206509461594),(362,112163206635689),(364,314474552710730131132458958852),(365,1810522),(367,17114259630),(369,14832738394),(371,2877975834164675854366),(373,98967321255976),(376,2292187140243483432233975884775428),(378,279253416218509337),(379,14966972506),(380,38386863111965743136555038),(385,14966579290),(386,56629546901555),(388,112713566543962),(389,3431499763461975801860),(390,69823066997088299727077529),(393,1144052859253489688),(395,102816485286051),(397,113813078171738),(398,999920077649428570),(400,990902432094691476),(406,103366375415961),(408,122059885199450),(409,167680758104094),(412,8560329682882506670243),(414,71335294344894647226482863),(417,2072812),(420,181974409265182),(422,1098981675453816980),(423,116010624819353),(424,1135033558256959558),(426,1058472919918264490),(429,1541601795786501829619875588571140),(440,68727060471853),(446,13691756731),(448,15704498268),(450,12550840473),(451,104465887002777),(452,9298230999068712698053),(455,140200014946470),(463,846777896291049632),(464,999920077515595929),(465,69826572116015),(466,1058470169394167970),(477,17114685623),(481,62129655398479),(483,3062501813999003467780),(484,571989592027619353),(487,127008827957397),(489,65289410674559257953902740),(496,92367433187368),(497,9003069580890380624053),(501,7382818883),(502,71335294362929935181734050),(503,69825095720985),(504,1135017065582485575),(505,103366643867802),(507,1148521271354851497),(512,1459208065542299714),(516,120960776175637),(519,486422848375021603),(521,4612194984565821554741),(523,88255385108873683681992741),(526,10847171960179152715815),(527,113263121064130),(531,563012082740961333),(534,990910679036108962),(536,360328106927792153),(538,104466222489753),(540,1067457577842262189),(541,581901641235950890175106957470),(551,8633895951454354235417),(562,562980743304069149),(563,69822679785503),(573,7449755727),(579,110513066680473),(584,140203706007726),(586,508967788036612144),(589,13825990839),(595,1040445327000658083),(596,8523497503),(604,1513254010252525640),(610,1148518522240229545),(618,824258246134685759),(619,14899576985),(620,68725584076829),(621,572013783833714719),(622,1040435979809603753),(627,98966247514153),(629,6107160601),(636,100617461989529),(637,13624737991),(642,69824491864095),(650,990910678767689907),(654,8634112153374935605300),(656,102816686727334),(666,68727060938797),(671,69826572542026),(672,6863008549516570624054),(684,950357389319913636),(692,29139474259987),(694,1099002567986790581),(695,455617249380636986003423436820),(696,139645493665854),(698,252231819259592726),(699,1099002567986790587),(725,2089119),(727,604181237322909441402115366962),(735,5503410211),(737,103366375415972),(742,8523413686082866700457),(743,8707921675710759395486),(757,69825095778335),(768,8560329682881969725576),(778,7181082669),(787,8389410861),(788,68725584134173),(791,16913375466),(792,71939757254703061325463727),(804,128658296529007),(823,76775497467204114939756746),(843,855787295575769241),(847,7248633892),(867,1071983718196240547),(868,7584178244),(885,69826572542046),(887,3187007),(889,1098981125765111972),(890,51682549948447),(891,3252501),(893,7181393970),(894,3186971),(895,3219739),(896,3219773),(900,3219755),(902,3219787),(904,3252519),(907,3219805),(921,32643985853457485873356828),(922,3252549),(924,139654956302442),(925,3187019),(934,6577430605),(943,1135006073419169829),(948,104465887043750),(949,1459225657996804132),(950,69823804902848700724215863),(959,8523726939),(961,2072757),(964,1053944579600932958),(966,69826572148783),(968,58829375496247),(969,16913375389),(970,999920078052384953),(976,1486240109874995269),(981,59380540481577),(989,69825901379663),(991,9298230999068712730826),(993,373837805493084198),(1006,878304192523108507),(1008,8389042221),(1010,571989592027619366),(1012,265743168031735830),(1016,69826572542014),(1020,124809335472276),(1094,1098990471546839204),(1099,69826370822199),(1103,130305752391836),(1107,16980213949),(1109,62129588461606),(1111,1071985916682657955),(1113,7382818854),(1115,1099007517198532786),(1116,279253966913945625),(1121,1053952272491208776),(1122,68726859587658),(1123,62129789820970),(1129,100617059377302),(1133,12013289554),(1135,69826572509246),(1139,107212988154007),(1143,8523489359),(1150,102816686727318),(1152,8523751503),(1153,8523497551),(1155,68727060881444),(1158,102816485318825),(1160,1040432131384615062),(1164,6912786470),(1166,69826572509254),(1168,1884165),(1172,8389533788),(1180,1148519072331595936),(1188,8523571222),(1192,4899495944),(1198,495452590436704297),(1201,855787295844262058),(1205,69822948220969),(1207,51683153862681),(1210,69826169856094),(1211,7584178212),(1213,7382818889),(1219,68727060938832),(1221,8633913994994082898026),(1227,15705358435),(1228,139104597278907),(1229,102266796671027),(1231,100617260621977),(1237,15906717853),(1238,571990141984759834),(1239,1040435979809628329),(1240,17114685671),(1242,12684599404),(1246,8523323606392395554974),(1247,1071984270166999111),(1255,8523571270),(1258,1071985919434211494),(1259,499930348655099951),(1261,9408879913571680837790),(1262,4611938249145994944537),(1265,562980743303954461),(1266,8670825501939333480621),(1272,8523571262),(1273,900829338626359447),(1276,7969930299079227105416),(1278,2072811),(1279,134156190769330),(1280,1099007515789009059),(1282,69825297080375),(1283,15704498285),(1284,7248633924),(1286,1144042956669296708),(1287,846779546229661850),(1289,8338932739496235008195),(1290,71939757146614470708412578),(1294,328789163828871193),(1295,1053942376751988790),(1296,100066833662009),(1297,51681744576537),(1298,101167217918109),(1304,6912884786),(1306,53881573171253),(1309,3468397758508429402131),(1310,7181320242),(1311,1022421581367271574),(1313,572019280452116521),(1315,571989592027619350),(1316,486421748863377444),(1317,9039976582034362949807),(1320,842274297670394025),(1321,69825297080351),(1325,9002835366219215044756),(1326,572019282264154167),(1330,884741),(1331,59378191736873),(1335,14160773170),(1338,7248601156),(1339,2072764),(1344,128654940856372),(1346,2213875028713569280026),(1349,8389091373),(1357,918838790139035818),(1359,6912958514),(1361,6577414194),(1363,563012083210625065),(1364,6308831299),(1367,69826371018823),(1369,102262970884154),(1370,13624737989),(1372,4169450589554919997449),(1373,68727060521005),(1375,69826572410959),(1376,810733705035440277),(1378,972878135094837384),(1381,4899495972),(1382,62129655570479),(1384,252231819058339862),(1385,837761893560393765),(1388,69827377897575),(1389,5503361059),(1390,120960373399705),(1399,69826169856062),(1400,1144052859253719092),(1403,1144052859253768250),(1405,59380205002793),(1407,306275564543836180),(1408,571987942693027887),(1413,128658296528990),(1420,8389484580),(1422,1810604),(1431,13691756725),(1432,1040432131183288470),(1436,328785314464317460),(1443,138554169589796),(1444,1144052859253735478),(1446,100617059377312),(1449,139646433468525),(1453,138554169589828),(1454,846776247090700436),(1456,11073847364),(1459,103366241173657),(1460,846777897163571364),(1461,828761849184362533),(1465,824257148703932567),(1468,15704498236),(1469,16913350765),(1473,139653681233988),(1477,56217854791930927072509980),(1481,1053968770065186874),(1482,128655343255610),(1485,15705022589),(1489,9002929941811993804948),(1491,9297996781647626756220),(1494,1144042963649233022),(1496,9297996782744386895935),(1500,130307833028780),(1502,1035911485702774808),(1506,1044962122311016623)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2420326 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3a0cac2d30441 0x227c1af40c5818a 0x100c0a9419d80b6 0x8fc24281ec834f) (w 0x6b62a9850902f6 0x6be40a86c91025 0x1bd20ddc1e100e1 0x74c03841d582aa)) (q (w 0x74e090834f00e3 0xba20ebc4070641 0x75a0ecc9ff0506 0xc6c01441d7819e) (w 0x7b625383548053 0x216c43f82a90df5 0x4dc46341ff909a 0x20dc0f28838826f))) (q (q (w 0xbc0d74207907a 0x230c23d840d15b6 0x25244e784c9005a 0x6be5c1855b0efe) (w 0x82e41880791069 0x69a0cdcadb0335 0x6942da41a78586 0x3f40aa81368457)) (q (w 0x3f637587f10c76 0x195a09bc16f0cfd 0xc0c00140a98152 0x12dc23c8676846b) (w 0x1a2c09180c8846f 0x2b6c30a80fc8247 0x66e27a819a81fb 0x17320c4c1890399)))) (q (q (q (w 0x5540b641cd8b42 0x46c181831c82db 0xa0e5808202847f 0x7c0108aff0ef9) (w 0x1274077401f8046 0x17cc17885f68043 0x229c07181408047 0x55c53b825d1772)) (q (w 0x152c4cc89fd057e 0x297400c40e38d1e 0x211a00cc1ff0c76 0x28d2077c87f00a6) (w 0x20e42c881418992 0x21520abc87b10ae 0x266c00c81ff8df6 0x266c0ab81ff01de))) (q (q (w 0x152c4cc89fd0f06 0x21ea00cc0e30d1e 0x28f443d40ef9412 0x266442b82a313fa) (w 0x20e4264868f0a96 0x25da0abc78301c6 0x7fe053898b15a6 0x2b0404d80c91661)) (q (w 0xfec038812109e2 0x26e1978207035e 0x26ac04d8509010d 0xe4c0d6809a810f) (w 0x21c35381b90722 0x26644fe820703fe 0x64071868f0a96 0x1bea043c1570f06))))) (q (q (q (q (w 0x2664043873901d6 0x1e0c071868f0a96 0x2cc41e787f8810f 0x81a04dc51504b2) (w 0x61c41e41ad83fe 0x26c0d6882b0e72 0x26640ab80870a0e 0x38c4fe868f0a96)) (q (w 0x2e4a043c7830032 0x26e4cb820b0282 0x265c04d80eb1545 0x3ae324877e8137) (w 0x13a40cf81bf0ab1 0xfec10a869f1156 0x85c30785b10be6 0x1454075873910f2))) (q (q (w 0x265c0ab809b0a0e 0x152c4cc8783010e 0x6407189fd0d1e 0x21e2ad87888033) (w 0x1db42ab84fb0441 0x13dc09b409b940a 0x225c523806501c2 0x3f2071c0ff140a)) (q (w 0x80405240eb8c1e 0x21d41508a3081fb 0xbaa09bc8491072 0xafc0d3414189ce) (w 0xc7408d800282af 0xb0c10d411b832a 0x13ec4f98a14834f 0xe5c2ee84dd0016)))) (q (q (q (w 0x76c35786b30c6e 0x1c40e685a1004e 0x126c18641ad865e 0x2d9c0c981fa835f) (w 0x61400c417782ee 0x265c55181f08327 0x27f40c981751336 0x12242d741758032)) (q (w 0x29dc2a58365114e 0x2dca0dcc68f0686 0x16ac26288d3070e 0x5d41db82df04f2) (w 0xeec0ba41cd8032 0x8ec0dc41fb8032 0x9415181cd132e 0x7ec0c981750162))) (q (q (w 0x663c180190022 0x324363807f116d 0x960188117083e 0x4640d5832313b9) (w 0x6a416c850104de 0x2b6c25482a1054e 0x7dc3dd87e10cfe 0x454200822a8163)) (q (w 0x133402c80a50e6e 0xfa428240598996 0x29416c814d022a 0x42ad84d913e2) (w 0x2b6c0fb87e10056 0x4562b284da8193 0x119436c83250085 0xb6407982130126)))))) (q (q (q (q (q (w 0x133448c867d022a 0x1f8420880b10996 0x9ea049c1f70f76 0x76c2d285a30422) (w 0x3c11d802704b2 0x4fc33541158032 0x2842b0851e8233 0x261a050c253089a)) (q (w 0x4fe084806511de 0x12a408882710151 0x44626489f10efe 0x4a609881290b65) (w 0x19dc0fc84290e65 0x536122828d0b72 0x2afc03b852f04c6 0x24a430d869b0262))) (q (q (w 0x12a406580f882eb 0x7bc34b8809005e 0x290c33b85b90512 0x1df4185804f08ea) (w 0x24a409883650c36 0x32e00c89011076 0x53c06580570299 0x141c28a88b71202)) (q (w 0x19e415f81310a5a 0x24a409485930b2a 0x1df40ba861b0d36 0x10aa065c0191076) (w 0x16e40f78637137e 0x13c23a8237130e 0x24a4098861b0616 0x2a9c322814c81f3)))) (q (q (q (w 0x20c42f380f900ae 0x4a42c68a810196 0x24a430d869b0262 0x20ec3be881b02ea) (w 0x32e41e88390032 0x20ec03b8027105d 0x20c207cc0190efa 0x163433b82590226)) (q (w 0x186c3be8129009e 0x20ec1b681e90262 0x64013882f0f1a 0x6441d861b0d36) (w 0x24a406580f9029f 0x6441e883b1072 0xe7407f82828197 0xe740358a4681f3))) (q (q (w 0x14cc02b821d06ea 0x1bfc38487010e2e 0x16442ca80ff027e 0x4c430d81290cf6) (w 0x20f40ba80578746 0x206c30d869b0efa 0x20e400c883b1252 0x73a035c0cb105a)) (q (w 0xe743f28b01081e 0x2cc131870f0552 0xbfc3568a3a8327 0x1c44226827d05f6) (w 0x4fc080870d02de 0x19e433d859301fe 0x90458c85b30ce6 0x14bc1d1861b048a))))) (q (q (q (q (w 0x2afc29781931252 0x24a430d869b0262 0x186c02b869a827f 0x7a441c813f1252) (w 0x20f4065882d00d6 0x642dd883b0efa 0x316062853680d7 0x32e097813105ad)) (q (w 0x145a0c9c0191101 0x32c06241b98ab6 0xdda062c0190f36 0x1e6c05f872912d6) (w 0x20620e6c019025a 0xb4054413d827a 0x156c3bf89030952 0xa142dd80a98992))) (q (q (w 0x7e0c9806b003e 0x180407481030005 0x334087804702c6 0x7c44140478676) (w 0x684181811a803f 0x18c004c0830012 0xa143f080a310f6 0x1e5c14088270356)) (q (w 0xb6c15f806b1102 0x281a031c019003e 0x182a041c60d0012 0x9440d0811d0586) (w 0x18d40c680b7033a 0x163400483970f26 0xa14094887b0406 0xc2c23483650b76)))) (q (q (q (w 0x215c04186990d36 0x643f087970002 0x21241508b0108ce 0xafc0008857004e) (w 0x7c035819305b6 0xc42e7401f80c6 0x7e00f888280c7 0x142da83e50371)) (q (w 0x47c062867b0cfa 0x1e6c211861d0c3e 0x1bf404440058032 0xddc0e6872308d6) (w 0x36c2968b1d0472 0xfec12980b9025a 0x299c52486790cf6 0x29c2838005052e))) (q (q (w 0x7c03588290ebe 0x6ac09d40058032 0x12e43b589870cee 0x2f438f87450e6a) (w 0x299429780bf0166 0x136455f861b1252 0x1ac002808386e2 0x212a002c423003e)) (q (w 0x11c40b825907de 0x21f42d080050bbe 0x20c00c801f03ca 0x1600f806b0846) (w 0x2524032801305cd 0x27c456d81d5005a 0x4e264855b0efe 0x1d7c56580190f36))))))) (q (q (q (q (q (q (w 0x7c55f806b014e 0xb600c800510ca 0x35419f800b1761 0x2aa44a483970026) (w 0x643cd855b13e2 0xb455f806b00cb 0x6400f800510ca 0x156c5548012800b)) (q (w 0x80405080f28027 0x7cc56586790cf6 0x1cec53281ab15f6 0x20c5328012805b) (w 0x2260008abf0c36 0x286310852f0d31 0x1400f808900d5 0x21540138846800b))) (q (q (w 0xfec20482528113 0x20a414b8a670cf6 0x53407e40c58032 0x219409680bb07fe) (w 0x141c1298903102e 0x31433c867b0a12 0x183414b8a671492 0x61c11f887d00c6)) (q (w 0x1ac414875f174e 0xb6c00f879b057e 0x14fa031c019000a 0x6443e8b5b041a) (w 0x2ec411f806e8177 0xafc12c804701a6 0x642d085df05b6 0x7c43289010176)))) (q (q (q (w 0x11e00c8063000a 0x125c3d081550691 0x14fc37587f104d2 0x6443e8b5b00be) (w 0x940ae81a080bf 0x137400586850246 0x1372012c0310936 0xe5c2848389053a)) (q (w 0x1abc35981ad0c6e 0x2752037c0190b42 0x155c11085f909f6 0xafc0ed802500de) (w 0x49a037c2db00be 0x5bc2d981a512a2 0x15d406f80e10086 0x1b64004860d083a))) (q (q (w 0x42407988590e26 0xe8c07f80e300ea 0x16ec037884b0542 0xb6c02f879b057e) (w 0x240400c842303d2 0x140358063008e 0x11d404c4043803e 0x2de41c08a650616)) (q (w 0x11e00c837116f6 0x18d4169815f0871 0x18dc00482c50f7e 0x11cc0518671103e) (w 0x299434d830b08d2 0xdc4053861b1252 0x1f72004c0190b42 0x180c3058793045a))))) (q (q (q (q (w 0x16c18181a10006 0x2416180290442 0x1ac16d80470b42 0x10c00282bf003e) (w 0x3fc19940098032 0x22432386450526 0x19ec23989870cee 0x2de4094830b050a)) (q (w 0x24a40008a6506e2 0x1ac00c8b7b03d2 0x240218005003e 0x77c1d98540808f) (w 0x119c04e8003137a 0xb4c07982010286 0x67c3df871b0586 0x191c32282890526))) (q (q (w 0x261c33b85b90c6e 0xc2c027846908ea 0xdc434d812906e6 0x1ac30d892914ca) (w 0x240f48043003e 0x6400280470b42 0x94c2b4813c800b 0x2bec1fd867b0402)) (q (w 0x263cf81ab14ce 0x275c13a84950cb5 0x19ca021c0bf0eb6 0x2134150804306b6) (w 0x294004882b004e 0x24a4296861b0b76 0x216c1b8879f050a 0x2600c88850002)))) (q (q (q (w 0x15d437781510751 0xa3c426871b05f6 0x19ec133817f004e 0x261c33b85b91056) (w 0x11cc23a80a30e9a 0x1a6c42d83730012 0x186c494800106e2 0x1ac00f8005110a)) (q (w 0x862002c0190b76 0x6433f8a350542 0x61400240098992 0x257407686ae800b) (w 0x22044b5825f11be 0x20a441d81f70f76 0x1443b858f110a 0xd0415d401f8032))) (q (q (w 0x1eac34d88c50d62 0x8140e281c314ea 0x206c28e88b30d5e 0x1441e8835106e) (w 0xa144124043940e 0x281c4cb8afb0ef2 0x10e00f80050086 0x11e00c800515e1)) (q (w 0x132433f82a70191 0x164058405b8b1e 0x20a02cc58f0126 0x5a40528abf005a) (w 0x24a40d580a30196 0x1f8443a88230c36 0x24844f18058805b 0x6ac0158ad90fc2)))))) (q (q (q (q (q (w 0x24840168ad9104e 0x7c02185e9008e 0x241c441402d800a 0x21e441581ab0087) (w 0x11c00f8005005a 0x1abc0aa819a803f 0x220412f891d11be 0x163c44281f70f36)) (q (w 0x1441d801910ee 0xa14439402d8032 0xb640b585ea808f 0x2a2c2c787bb0056) (w 0x1ae1b7862880c7 0x4c041406380c6 0x21e40008921157e 0x22bc04e406f90ea))) (q (q (w 0xb0c169820102be 0x18dc14987bf0e36 0x11a42c689870cee 0x1bc0b48129009e) (w 0x186c494869b0262 0x7a443a887910e6 0xa140008af70fc2 0x16a037c0191242)) (q (w 0x16e2c787bb1242 0x2b6401587e100b1 0x119433e80b080b3 0x166490858f00b2) (w 0x1ba03ac2c51535 0x1cc185405980b2 0x1a6c3a681a50262 0x186c4948413120e)))) (q (q (q (w 0x220a039c58f0fc2 0x2484037807300b2 0x1400f802d15e2 0x3c4439401f8032) (w 0x6443b878f050a 0x163c00481f0805b 0x7c0028011005a 0x4dc30d84128013)) (q (w 0x19fc1658b7880b3 0x163c5bd85b30022 0x132402c83bb0032 0x14008802d03e2) (w 0x2462002c009003e 0x30c3fc40098f86 0xb615f8330803f 0xb0c160822d00e9))) (q (q (w 0x16616d802d0236 0x20a2037c01910b1 0x6431740738032 0x20e00c839480eb) (w 0x2212044c01910c9 0x6443b40938032 0x27600c88168133 0x212a051c0191075)) (q (w 0x6443e40a78032 0x2ee00c879a8163 0x2ec205fc0190f7d 0x645bd40c58032) (w 0x32e00c8af08193 0x2d1a069c0191691 0x641a840db8032 0x3a600c81fc81c3))))) (q (q (q (q (w 0x96a076c0190445 0x6418940fd8032 0x40e00c838881ff 0x97a084c0190515) (w 0x641f8410f8032 0x49e00c8792823f 0x83a096c01915ed 0xb0c2bb40198032)) (q (w 0x4de1168a4b044e 0x137400582610245 0x96424d8025024e 0xafc16d80510b42) (w 0xc0af81368017 0xb6c11f80510342 0x258a012c5a1057e 0x169c00f41238756))) (q (q (w 0x15602a8774803f 0x60a079c4eb01e5 0x49e577897502da 0x4de4308b391025) (w 0x1209dc23b0009 0x294a09ec09d064a 0x18c400141438aca 0x1abc028801f0c6e)) (q (w 0xb6c15f8b0b037a 0xafc02c887a803f 0x155c2b18079024e 0x215c17683ab007e) (w 0xb3c26b403f90c6 0x1642ab801e824f 0x16c01f82bf02e2 0xeec15e83ab1106)))) (q (q (q (w 0xa14000887b10ae 0x3c3cb88750a12 0x20e40028325102a 0xfe0288002803f) (w 0x7c09d4059847e 0x442d401f9072 0x166528805880b7 0x7a0a6c2db057e)) (q (w 0x32a0a8c005084e 0x214a008c1510022 0x32e00888350002 0xb6c02c878f008d) (w 0x540614047857e 0x21cc1b280b707e6 0x3340b882850d36 0x5ec41a878f07a6))) (q (q (w 0x4a00ac3ab0a12 0x11c00a885f1202 0x7c30d80cb067e 0xc94408878f062a) (w 0x1400788350476 0x46404140158022 0x2d3414d82cf0922 0xedc49c80af086a)) (q (w 0x5ec00a88790776 0x20d411d83251022 0x1418a800f0022 0x5655780e08023) (w 0xa8c08780930cfe 0x7e04c858f0146 0x24e45a6829b024d 0x5ec002800f003e)))))))) (q (q (q (q (q (q (q (w 0x4403780110676 0x2c4127814c803f 0x2bc049833f01d6 0x24c00a833b0132) (w 0x7c00780af021e 0x440c980a3000a 0x4f400880a30276 0x2a8a008c0110146)) (q (w 0x11d4218401b8036 0x7e31084b70d32 0xa3434d82451439 0xfbc42440478c46) (w 0x240c17c4059902a 0x13242ad84eb07de 0x215a041c8150ae2 0xb344bb40c38002))) (q (q (w 0x32e0008b7910aa 0x3360138001109d 0x240c00087850025 0x32c00584c9019a) (w 0x45411d80270186 0x6002800f0022 0x1df403b814f1251 0x44013882f1072)) (q (w 0xbdc26083a08027 0x142416d8515035e 0x123c0b589f08187 0x14c42978515035e) (w 0x142454582a50a5a 0x4418a800f0186 0x101c22881528187 0x7841be812101ce)))) (q (q (q (w 0x23f4290814504e6 0x3c18a80c3105e 0x5040bd877d0022 0x2a045e2803e8187) (w 0x25241b281290d2e 0x9fc494852d0d36 0x41400383cf01aa 0x1342f38173158a)) (q (w 0x3c18a861b0186 0x20e40bd877d0022 0x400981410a12 0x16a000c005001e) (w 0x441e823b004e 0x60088005001e 0x2404032800b00bd 0x45411d80270112))) (q (q (w 0x64c0498005001e 0x61400880010146 0xdec4f240018022 0x1e1db84dc800b) (w 0x63a005c2c70001 0x1a4c494861b0a5a 0xc2c34d400f8002 0x462c786270d32)) (q (w 0xfb448c817d0351 0x155c0ca4013837e 0x9e1cb849b0d66 0x4c33782c10075) (w 0x35406c8311147e 0x1a74097812b01ea 0x3fc0a182d906de 0xb6c56e8051004e))))) (q (q (q (q (w 0x7dc19482b5057e 0x44503860d0f76 0x18c015858f0c4e 0x4e09680011242) (w 0x186c48381eb0d35 0x4e00080131106 0xc2c2e1847516c1 0x24a430d869b06ca)) (q (w 0x43c78a8b10ea 0x1dc04b80a8804f 0x1a4c3c78329056a 0x4c43c80270002) (w 0x141c06e4013825a 0x62454240278002 0x104413685c504de 0x4ac4d6880b1082))) (q (q (w 0x1c4434e812f024a 0x50c16c810106de 0x445038a01004e 0x189c0fb87bb025a) (w 0x4c2c7802b1242 0xafc16d8add0d26 0xf2440840118002 0x2b740088853108a)) (q (w 0x400982bf05b6 0x2484031812c8023 0x14c422402b8022 0x4c008802b10a6) (w 0x1c1c20b80428023 0x189c00481c904ee 0x21342c782a90cfe 0x4443c879f10b6)))) (q (q (q (w 0x82004c00b0026 0x6a42e08a230c96 0x2b441cd81c9011e 0x133426588b90fd2) (w 0x4615480df0cfe 0x5433f85bf01f5 0x40405d810f07d6 0x1eec03782490286)) (q (w 0x2404c80930b1e 0x4e09b88248013 0x563c080771091 0x8600082c302c1) (w 0x2c015c62704c5 0x6fc08480ec807f 0x95c5cd83d88087 0xca41db80518776))) (q (q (w 0x163c008405b8002 0x21d442b8849102a 0xdc49080090d56 0x14c401f40118002) (w 0x2acc2c789290d36 0x7c4050892110a6 0xaa453740638012 0x3e405858f001e)) (q (w 0xd1442384eb0045 0x5f40fa867f0552 0xdbc29680bd004e 0x3244cb8b790702) (w 0xdc490800f01e2 0x2aec0f880a10a0e 0x2402d801100c6 0x2e4055400f8002)))))) (q (q (q (q (q (w 0x804174810b01ae 0x1dac33f819f0b26 0x5f439a82b903ea 0x9c05280bd002e) (w 0x1a6c296853106ca 0x211430d89290552 0x18c55d800f1022 0x108c01b80110142)) (q (w 0x2402d869303e2 0x2a7a007c0011242 0x215c42480118552 0x132011c1f110ea) (w 0x5ec0198107036a 0x428480cf066e 0x46008880a8067 0x14c4032c0f30149))) (q (q (w 0x186c4948287159a 0x7c405089210022 0x16c01180631576 0x46004800f0066) (w 0x1040ac82751571 0x1bdc0a389d7013e 0x2cc05e8703007a 0x24a4154869b0a62)) (q (w 0x2044422885f0c36 0x18c55d80330022 0x248400780230142 0x2c004805b03e2) (w 0x41958070801f 0x6e154801a8023 0x401b848704a9 0xedc12b89388047)))) (q (q (q (w 0xf6000817b066e 0xf4044801b014d 0x64c05d81f10046 0x24007809900de) (w 0xe3c1dd80428037 0x19fa011c0010132 0x37c154803d8292 0x132404c8023014e)) (q (w 0x24037809d03e2 0x1a2004c00f0036 0x3e0008b1d03ae 0xe2c045843b16f1) (w 0x121c01a84f906ca 0xad40d7841b133e 0x2401b8001066e 0x106421f401b8002))) (q (q (w 0x9c09a807d09ca 0x1a4c19482b50672 0x4e2020c0010a0e 0x223420c843d0afe) (w 0x152403e84e50716 0x6ec0138135163a 0xca434985070082 0x242d082590092)) (q (w 0x5940d340418002 0x784001807f0072 0x91c3b481e30522 0xca415a80310936) (w 0x6c02040398002 0x19c17180848083 0x15b2021c2bf0b42 0x168434982bf02ae))))) (q (q (q (q (w 0x212202dc0010012 0x20fa031c8150792 0x65a034c80d07de 0x14c456882fd1576) (w 0x37c154896f0a02 0x213426489290142 0x1e7c42d88831032 0x1dc02a8a4680ff)) (q (w 0x1fc02c8069002a 0x16c020801b00ab 0x16e03b80688083 0x6ec34c852d004d) (w 0x24503801b0652 0x211a034c0010082 0x3bc36488130792 0x13a41fd8b83172a))) (q (q (w 0xafc034850705b6 0x10450386930036 0x26d411440698002 0xca40dd81210d1a) (w 0x2160008693056a 0x1a4042808700fd 0x10400d8009140e 0x215c02b883e8037)) (q (w 0xbc07b40418016 0x4a42dc859303de 0x202c40e86770f1a 0x1043f280631202) (w 0xbe34d8a650d32 0x6e00481850035 0x220a02bc3e30001 0x1a630d80638152)))) (q (q (q (w 0xad401c8031035d 0x3e2018c0010652 0x89403e40398552 0x93415c8ba301a2) (w 0x16840218605022e 0x1b2042c0010d26 0x45c01086370a5a 0x7c42d0833505aa)) (q (w 0x10c59782bf0062 0xc2a021c0010012 0x14d4532869b08e6 0x774494861b130e) (w 0x7c402180850c6e 0x2d2018c0090062 0xae41618021071a 0xe442440218002))) (q (q (w 0x1b615480e28087 0x4018800d0011 0x7c4020885a810b 0x5f40df802e8083) (w 0x13ec05c807d0bb6 0x40c05f84f10586 0x16ec02186710c6e 0x179c29685a10bd2)) (q (w 0x11d42348131009e 0x2994020836d0616 0x2415f869300ae 0x21434d836502ee) (w 0x6c018860d0d32 0x7c40c402f8002 0xbc44188671056 0x15c020836d0616))))))) (q (q (q (q (q (q (w 0x2434982bf02ee 0x1a6c1b2869914ca 0x7c400d80310c1a 0x206200fc001010a) (w 0xbe433882b0ade 0x16ec441804310ad 0x13e400840318012 0x115430381910462)) (q (w 0x99401d865f00ce 0x400682b50102 0x1e1409f883e8083 0x10e00580090b76) (w 0x5602180530029 0x24a41a7852d15b9 0x17a4018801500fe 0x2402081e9003e))) (q (q (w 0x5600489b10002 0x8e41318077005d 0xd945b4819f036e 0x186c34c869b0a62) (w 0x33c00e80630142 0xca419c81350172 0x7c2f485bb056a 0x6c00a85e70012)) (q (w 0x56000800b0d26 0x16a00ec61b14c9 0xd9434c852d02b6 0x400e861b0d36) (w 0xbc0ad807e805f 0x1a6434d852d06ca 0x17a400a80310c36 0x244d88001003e)))) (q (q (q (w 0x7e0888862802b 0x21542c8874d007d 0x29941c0869b0262 0x15bc412402f940e) (w 0x415a88611026 0xd340cf80b91632 0x434983290b86 0xe601c88468063)) (q (w 0xe4021c5910251 0x281c53280090b76 0xcb40184039802a 0xe434c40538002) (w 0xf1a01cc015140e 0x2c643c884750346 0x21fc42683e1141a 0x4c41b680530072))) (q (q (w 0x1a6c34c802f06ca 0x6c00a8a0714ca 0xad404d8a1e8073 0x14b419a803b0452) (w 0x415f8a070d32 0xe40368a1e80b7 0x11d45c1805b00a6 0x1a64004830b08d2)) (q (w 0xdb45038a6506ca 0x5400d8b79005e 0x1f41da88e6805f 0x1c41a689af1662) (w 0x15415a832900a6 0x24349802f02b6 0x1a642968b7906ca 0x400d8015140e))))) (q (q (q (q (w 0x540c28008802b 0xe3c15989da802b 0x220a00dc329076e 0x6c000402f80b2) (w 0x207c0238b8a8037 0x15a01cc00b109e 0x11e0008693057e 0x240c9809300be)) (q (w 0x1b40534053802a 0x24c03780bb00a6 0x27c2029c0150326 0x14c00a809309aa) (w 0x3144f840558002 0x54049805300aa 0xad4003801a80a7 0x26c4074401b8002))) (q (q (w 0xaa40f884c90cfe 0x24029801b014e 0x20fa004c01500de 0x206200ac80d063e) (w 0x211200dc82b064e 0x8d2029c811063e 0xc9c04e405585ee 0x26d4018405780e6)) (q (w 0x272018c0570192 0x3fa02cc0a7063e 0x38202dc0d3063e 0x18e04c810f023e) (w 0x1b600082b50369 0xb402a857d1699 0x415a803b0582 0x1e403b80a8805b)))) (q (q (q (w 0x4a2037c5e9005a 0x3241c08b790efe 0x3f40378649132e 0x12c121842d1242) (w 0x6042f0812d00da 0x28940e9869300ce 0xec2a48009062a 0x192037c001056a)) (q (w 0x2aec321864100d6 0x219c441802d12f6 0x3fc0378879175a 0x90c216892108d2) (w 0x1784096806d0096 0x74c34980670302 0x15240048315144a 0x18c00082b50076))) (q (q (w 0x289401d80670302 0xad418a869303a6 0x432016c0010012 0x16c025c0010d26) (w 0x22016c02d0012 0x1a6c06d4015802a 0xb9452d8365033e 0x1c447380c9015a)) (q (w 0xc54349804b0082 0xed415a8b310012 0x106000802d135e 0x9c5ae801702f1) (w 0x1a6434d852d06ca 0x17430d83150002 0x24020804b00b2 0x44c0108860802f)))))) (q (q (q (q (q (w 0x13c23486770076 0x52c03b81690086 0xdb4532878d0452 0x1a6c296836506de) (w 0x17430d80171252 0x12c0638059002a 0x7a40048315001a 0x40058041005a)) (q (w 0x2541c5800e801b 0x3e0008693006a 0x134000817b00f5 0x340048315001e) (w 0x2ef4193808c801f 0x15fc1cf401580ae 0xe2c446841913f2 0x141c01381810a92))) (q (q (w 0x48415a8a250d26 0xe440640178002 0x1a6c298852f00ee 0x7c30d8929003a) (w 0x5c04b8031008e 0x16ec0dd813500fa 0x6c3498315002a 0x288415a80570092)) (q (w 0x40068009001e 0x3e02a831c801b 0x95c06489b507ed 0x3400083b70776) (w 0x3415a80070046 0x2dac2d940078002 0x236c00ac0010d36 0x340f883150992)))) (q (q (q (w 0x163c30d800900b2 0x12c029805900ba 0x340c280070012 0x95401b8032800f) (w 0x5e0008007001a 0xedc02b831500a1 0x1c00480171442 0xaa003c001001a)) (q (w 0x265c34d874d0262 0x1c19f8a070702 0x1e5a004c00b1242 0xe14003400d803a) (w 0x1a4c00040178002 0x7619580008037 0x200fc3350001 0xb7400040218366))) (q (q (w 0xae1bc80008047 0x2016c2b70001 0xba4000403185ca 0xd637980008067) (w 0x201bca250001 0x24440004039935e 0x11e04b80008083 0x2024c00b04c5)) (q (w 0xec000404b921a 0x13611e80008077 0x2027c2290001 0x170c000405180fa) (w 0x15e168800080a7 0x202dc0610001 0x4cc000405d862e 0x18e216800080c3))))) (q (q (q (q (w 0x2032c1e70001 0x5e40004067874a 0x1b60b3800080d7 0x2037c1d90001) (w 0x2c09f40018296 0x2e005817480e3 0x1a3203bc5a90181 0x1e600d802d057e)) (q (w 0xcf408d84051425 0x1b4171806b01ca 0x17401d804b00c2 0x6c016802b003e) (w 0x281c3068007057e 0x1b40418b5280db 0x1b600b8007067e 0x18600d804b00c1))) (q (q (w 0x2bc000818104d5 0xac00f804b006e 0x6c00b8007005a 0x186c03681f10992) (w 0x1c01680148003 0x15c0328060802b 0xde003801b00ba 0x7c00089970029)) (q (w 0x8b402d4001806e 0x9340294015875a 0x1da01bc02b0246 0xac03c806f049a) (w 0x415f801b005a 0x24417a404b800e 0x20ac43c8045038e 0x248401783ef09d6)))) (q (q (q (w 0x419f803701a6 0x12c00b80ff000e 0x600480f10012 0x204c42380df0025) (w 0x265328043002e 0x16c11083ad00a9 0xcc278824d156a 0xb415f80090172)) (q (w 0x14b400d80070056 0x401280068013 0x42dd80688027 0xb402e80668067) (w 0x1c00080438b42 0x2c038881c808b 0x3401780171442 0x2e00085bb002e))) (q (q (w 0x7b40e080230495 0x19c11781e10376 0x1c01685a1002e 0x9140d885348047) (w 0x1a6c1e184eb0092 0x220c298852f0992 0x1a64415879f1032 0xcc0118a210016)) (q (w 0xcfc2f48013008a 0x42dd8017000e 0xfe40c582208027 0x1ac2708309091a) (w 0x18402782e300c6 0xac00f805d0076 0x1c15f801b005a 0x8e000801300ea))))))))) (q (q (q (q (w 0x1e52019c037000d 0x87c0cc803500aa 0x1342d281810042 0x6c0048507004e) (w 0x1d429682bf000e 0x2de450386990002 0x2600980230066 0x239c02889b50061)) (q (w 0x10401c8011077e 0x5c003802d003a 0x113c43f40118036 0x12429a8233008e) (w 0x341c0802f0a62 0x7c01d84690d36 0x5c003802d067e 0x281c00880090036))) (q (q (w 0xfa006c0010026 0x21fc298852f0b22 0x2c34c8b790f3e 0x281c004800d0066) (w 0x26003833f0026 0x2e0168a0f001d 0x600481850001 0xc1415684eb0395)) (q (w 0x132406f803d0556 0x400b809d0176 0xcc1f780a68013 0x36c00a8002801b) (w 0x15c08e819f0052 0xb6c005823f00ba 0x29a001c02b057e 0xc039803712ba)))) (q (q (w 0x1c04c810f0b1e 0x9402f400383e2 0x1c0f880930006 0x62001c0010326) (w 0x400180930ab6 0x2dc58e80268017 0x8240588089000a 0x29c02c84c90012)) (q (w 0x163c00583b1015e 0x400b802d0132 0x1600180070056 0x10c02b81d10161) (w 0x274049800d000e 0xc0008193002e 0x28185000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h42 h43 h44 h50 h52 h58 h59 h60 h61 h64 h96 h106 h107 h112 h114 h120 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2420326 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4012,(R u1 Z15 1),(R u1 Z15 1)⟩,Z986,(R Z1715 u42 42),Z2745⟩,⟨⟨(R u71 Z310 71),(R Z4163 u120 120),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1153 71),(R u70 Z1940 70),(R u121 Z2932 121)⟩,⟨Z576,(R (R Z1347 u59 59) u155 155),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3469⟩,⟨(R u1 Z798 1),Z1512,(R (R u112 Z2482 112) u128 128),Z3909⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4039,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1034,(R Z1798 u107 107),Z2767⟩,⟨(R u1 Z373 1),(R u57 Z1220 57),(R u71 Z1991 71),(R (R Z3205 u125 125) u128 128)⟩,⟨(R Z628 u69 69),Z1389,Z2317,Z3559⟩,⟨Z847,Z1550,(R u121 Z2525 121),Z3938⟩⟩,⟨⟨⟨Z161,Z4065,Z161,Z161⟩,(R u6 Z1071 6),Z1851,Z2812⟩,⟨(R Z446 u42 42),(R u121 Z1258 121),(R u112 Z2042 112),(R (R Z3261 u125 125) u128 128)⟩,⟨Z682,Z1430,(R u106 Z2361 106),Z3668⟩,⟨Z900,Z1573,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3961⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4108,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1110,Z1895,Z2845⟩,⟨(R u43 Z490 43),Z1316,(R u106 Z2158 106),Z3375⟩,⟨(R u71 Z727 71),(R Z1479 u125 125),Z2398,Z3866⟩,⟨Z939,(R (R u96 Z1639 96) u128 128),(R (R (R Z2694 u114 114) u120 120) u124 124),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4016,(R u65 Z22 65),(R u65 Z22 65)⟩,Z998,(R Z1742 u114 114),(R Z2751 u125 125)⟩,⟨(R u71 (R Z314 u69 69) 71),Z1163,(R u70 Z1950 70),(R u121 Z2943 121)⟩,⟨Z580,Z1365,(R u112 (R u106 Z2262 106) 112),Z3489⟩,⟨(R u1 Z806 1),Z1517,(R (R u112 Z2486 112) u128 128),Z3916⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4046,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1041,Z1812,Z2777⟩,⟨(R u1 Z385 1),(R u57 Z1229 57),(R u71 Z1999 71),(R Z3209 u125 125)⟩,⟨(R u6 Z647 6),(R u96 Z1402 96),(R Z2327 u125 125),Z3603⟩,⟨(R u50 Z858 50),(R Z1558 u32 32),(R u121 Z2532 121),Z3943⟩⟩,⟨⟨⟨Z188,(R Z4073 u120 120),Z188,Z188⟩,(R u6 Z1077 6),Z1869,Z2817⟩,⟨(R u106 Z457 106),Z1271,(R u57 (R u43 Z2076 43) 57),Z3319⟩,⟨(R u7 Z695 7),(R (R Z1450 u61 61) u157 157),(R u112 (R u106 Z2366 106) 112),Z3742⟩,⟨Z913,Z1579,Z2621,Z3969⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4134,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1124 7),Z1905,Z2850⟩,⟨Z506,Z1320,(R u106 Z2164 106),Z3382⟩,⟨Z735,Z1487,(R u112 Z2411 112),Z3897⟩,⟨Z951,(R u1 Z1653 1),Z2700,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4026,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1002,(R u43 Z1754 43),Z2755⟩,⟨(R u7 (R u6 Z318 6) 7),(R Z1187 u32 32),(R u7 Z1965 7),(R u121 Z2979 121)⟩,⟨(R Z602 u5 5),(R Z1373 u123 123),Z2280,Z3501⟩,⟨(R u65 Z824 65),(R u96 Z1522 96),(R u57 (R u50 Z2493 50) 57),Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4051,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1051 u69 69),(R (R (R Z1825 u44 44) u52 52) u164 164),(R (R Z2801 u114 114) u120 120)⟩,⟨(R u65 Z405 65),(R u57 Z1235 57),(R u71 Z2004 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u6 Z653 6),(R u96 Z1407 96),Z2339,Z3632⟩,⟨Z873,(R u96 Z1564 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3947⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4081,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),Z1879,Z2821⟩,⟨(R u106 Z466 106),(R (R Z1292 u58 58) u154 154),(R u57 Z2083 57),Z3325⟩,⟨(R u7 Z703 7),Z1457,(R u112 Z2371 112),Z3749⟩,⟨Z924,(R u96 Z1624 96),Z2630,Z3975⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4139,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u7 Z1130 7),(R u6 Z1918 6),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z527,Z1328,(R u106 Z2168 106),Z3388⟩,⟨(R u96 Z771 96),Z1499,Z2422,Z3901⟩,⟨(R Z972 u148 148),(R u65 Z1673 65),(R (R Z2721 u61 61) u181 181),Z3998⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4031,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1019,Z1775,Z2762⟩,⟨(R u71 (R u70 Z344 70) 71),(R u96 Z1194 96),(R u7 Z1976 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z619,(R u60 Z1379 60),(R (R Z2299 u61 61) u173 173),Z3524⟩,⟨(R u65 Z832 65),Z1545,(R u57 Z2502 57),(R Z3932 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4059 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1057,Z1839,Z2807⟩,⟨Z421,(R u121 Z1251 121),(R Z2033 u48 48),Z3257⟩,⟨(R u70 Z668 70),Z1415,(R u112 (R u106 Z2356 106) 112),Z3645⟩,⟨(R Z895 u114 114),(R u96 Z1569 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3951⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4088,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1100 70),Z1886,Z2830⟩,⟨(R u43 Z478 43),Z1301,(R u121 Z2107 121),Z3351⟩,⟨(R u71 Z714 71),Z1468,(R u43 Z2393 43),Z3823⟩,⟨Z931,(R (R u96 Z1635 96) u128 128),(R Z2644 u123 123),Z3980⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4157,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1146 71),(R u6 Z1925 6),(R u57 Z2926 57)⟩,⟨(R (R Z552 u44 44) u140 140),Z1339,(R u43 Z2185 43),Z3417⟩,⟨(R u112 (R u96 Z781 96) 112),(R u96 Z1508 96),(R u112 Z2465 112),Z3905⟩,⟨(R (R Z977 u52 52) u148 148),Z1687,Z2729,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4013,(R u1 Z17 1),(R u1 Z17 1)⟩,Z990,(R u106 Z1721 106),(R Z2747 u125 125)⟩,⟨⟨(R u71 Z311 71),(R Z4164 u120 120),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1155 71),(R u70 Z1941 70),(R u121 Z2933 121)⟩,⟨Z577,(R (R Z1348 u59 59) u155 155),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3470⟩,⟨(R u1 Z800 1),Z1513,(R u112 Z2483 112),Z3910⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4042,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1035,Z1799,Z2768⟩,⟨(R u1 Z377 1),(R u57 Z1223 57),(R u71 Z1993 71),(R (R Z3206 u125 125) u128 128)⟩,⟨(R u6 Z641 6),(R u60 Z1390 60),(R Z2323 u125 125),Z3598⟩,⟨(R u50 Z849 50),Z1552,(R u121 Z2528 121),Z3940⟩⟩,⟨⟨⟨Z162,Z4068,Z162,Z162⟩,(R u6 Z1073 6),Z1852,Z2813⟩,⟨(R u106 Z451 106),(R u121 Z1260 121),(R u112 Z2048 112),(R (R Z3263 u123 123) u125 125)⟩,⟨Z686,Z1431,(R u106 Z2362 106),Z3689⟩,⟨Z902,Z1575,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3962⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4109 u120 120),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),(R Z1900 u69 69),Z2846⟩,⟨(R u43 Z493 43),Z1317,(R u106 Z2160 106),Z3376⟩,⟨(R u71 Z729 71),(R Z1480 u125 125),(R u43 Z2399 43),Z3868⟩,⟨Z942,(R u1 Z1644 1),(R (R (R Z2695 u114 114) u120 120) u124 124),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4017,(R u65 Z23 65),(R u65 Z23 65)⟩,Z999,Z1746,(R Z2752 u125 125)⟩,⟨Z315,Z1170,(R u70 Z1951 70),(R u121 Z2944 121)⟩,⟨Z590,(R Z1370 u123 123),(R u106 Z2264 106),Z3491⟩,⟨(R u1 Z808 1),(R u96 Z1518 96),(R (R u112 Z2487 112) u128 128),Z3921⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4047,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1043,(R (R Z1822 u52 52) u164 164),Z2787⟩,⟨(R Z391 u137 137),(R u57 Z1231 57),(R u71 Z2000 71),Z3211⟩,⟨(R u6 Z648 6),Z1403,(R Z2328 u125 125),Z3606⟩,⟨(R u50 Z860 50),(R u96 Z1561 96),(R Z2537 u114 114),Z3944⟩⟩,⟨⟨⟨Z189,Z4075,Z189,Z189⟩,(R u70 Z1086 70),(R Z1874 u5 5),Z2818⟩,⟨Z459,Z1274,(R u57 (R u43 Z2078 43) 57),Z3320⟩,⟨(R u7 Z697 7),(R (R Z1451 u61 61) u157 157),(R u112 (R u106 Z2367 106) 112),Z3743⟩,⟨Z916,Z1586,Z2624,Z3970⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4135,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1126 7),(R u6 Z1912 6),(R Z2855 u120 120)⟩,⟨Z512,Z1321,(R u106 Z2165 106),Z3384⟩,⟨Z739,Z1488,(R u112 Z2412 112),Z3898⟩,⟨Z952,(R u1 Z1656 1),Z2704,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1003,(R u43 Z1760 43),(R u50 Z2758 50)⟩,⟨(R u7 (R u6 Z319 6) 7),(R Z1189 u32 32),(R u7 Z1967 7),(R u121 (R u106 Z2982 106) 121)⟩,⟨Z613,(R Z1374 u123 123),Z2281,Z3505⟩,⟨(R u65 Z826 65),(R u96 Z1523 96),(R u57 (R u50 Z2496 50) 57),Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4054,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1053 u69 69),Z1826,(R (R Z2802 u114 114) u120 120)⟩,⟨(R u65 Z409 65),Z1237,Z2011,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u70 Z661 70),Z1409,(R (R Z2351 u42 42) u48 48),Z3633⟩,⟨Z876,(R u96 Z1565 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3948⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4084,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1095 70),Z1880,Z2823⟩,⟨Z468,(R (R Z1293 u58 58) u154 154),(R u121 (R u106 Z2096 106) 121),Z3326⟩,⟨(R u7 Z704 7),Z1459,(R u106 Z2372 106),Z3756⟩,⟨Z926,(R u96 Z1625 96),Z2639,Z3976⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4153,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1139 71),(R u6 Z1920 6),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R (R Z549 u44 44) u140 140),Z1333,(R u106 Z2169 106),Z3390⟩,⟨(R u112 Z772 112),Z1500,Z2424,Z3902⟩,⟨(R (R Z973 u52 52) u148 148),(R u65 Z1676 65),(R (R Z2722 u61 61) u181 181),Z4003⟩⟩⟩,⟨⟨⟨⟨Z35,Z4032,Z35,Z35⟩,(R Z1025 u5 5),Z1778,(R u50 Z2764 50)⟩,⟨(R u71 (R u70 Z345 70) 71),(R u96 Z1200 96),(R u7 Z1977 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z622,Z1383,(R (R Z2300 u61 61) u173 173),Z3545⟩,⟨(R u65 Z837 65),Z1546,(R u57 Z2503 57),Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4061,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1063 6),Z1841,Z2808⟩,⟨Z424,(R u121 Z1252 121),(R Z2035 u48 48),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z674 70),(R u96 Z1418 96),(R u112 Z2357 112),Z3661⟩,⟨(R Z896 u114 114),(R u96 Z1570 96),Z2594,Z3952⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4089,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1102 70),Z1889,Z2832⟩,⟨Z480,Z1303,(R u121 Z2109 121),Z3353⟩,⟨(R u71 Z720 71),(R Z1476 u125 125),(R u43 Z2394 43),Z3824⟩,⟨Z933,(R (R u96 Z1636 96) u128 128),(R Z2645 u123 123),Z3981⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4158 u120 120),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1148 71),(R Z1926 u166 166),(R u57 Z2927 57)⟩,⟨(R (R Z553 u44 44) u140 140),(R (R Z1344 u59 59) u155 155),(R u43 Z2188 43),Z3427⟩,⟨(R u112 (R u96 Z784 96) 112),(R u96 Z1509 96),(R u112 Z2466 112),Z3906⟩,⟨Z978,Z1693,Z2730,(R Z4007 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4014,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,(R u106 Z1724 106),(R Z2748 u125 125)⟩,⟨⟨(R u71 Z312 71),Z4167,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1156 71),(R u70 Z1947 70),(R u121 Z2934 121)⟩,⟨Z578,Z1354,(R (R (R u43 Z2196 43) u59 59) u171 171),Z3472⟩,⟨(R u1 Z802 1),Z1514,(R (R u112 Z2484 112) u128 128),Z3911⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4043,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1037,Z1800,(R u50 Z2770 50)⟩,⟨(R u1 Z379 1),(R u57 Z1225 57),(R u71 Z1994 71),(R (R Z3207 u125 125) u128 128)⟩,⟨(R u6 Z642 6),(R u60 Z1391 60),(R Z2325 u125 125),Z3599⟩,⟨(R u50 Z854 50),Z1553,(R u121 Z2529 121),Z3941⟩⟩,⟨⟨⟨Z163,Z4071,Z163,Z163⟩,(R u6 Z1074 6),Z1860,Z2814⟩,⟨Z453,(R u121 Z1261 121),(R Z2060 u120 120),Z3317⟩,⟨(R u7 Z691 7),Z1433,Z2363,Z3690⟩,⟨Z905,Z1576,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3967⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4111,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),(R Z1901 u69 69),Z2847⟩,⟨Z495,Z1318,(R u106 Z2161 106),Z3378⟩,⟨(R u71 Z730 71),Z1481,(R u43 Z2401 43),Z3895⟩,⟨Z947,(R u1 Z1647 1),(R (R Z2697 u114 114) u124 124),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1000,(R u43 Z1748 43),Z2753⟩,⟨(R u7 (R u6 Z316 6) 7),Z1176,Z1952,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨Z599,(R Z1371 u123 123),(R u112 Z2267 112),Z3498⟩,⟨(R u1 Z809 1),(R u96 Z1519 96),Z2488,Z3922⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,Z1045,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2788⟩,⟨(R u65 Z396 65),(R u57 Z1232 57),(R u71 Z2002 71),Z3231⟩,⟨(R u6 Z650 6),Z1404,Z2329,Z3610⟩,⟨(R u50 Z863 50),(R u96 Z1562 96),(R u50 Z2548 50),Z3945⟩⟩,⟨⟨⟨Z190,Z4076,Z190,Z190⟩,(R u70 Z1089 70),(R Z1875 u5 5),Z2819⟩,⟨(R u106 Z460 106),Z1280,(R u57 (R u43 Z2080 43) 57),Z3321⟩,⟨(R u7 Z700 7),(R (R Z1453 u61 61) u157 157),(R u112 (R u106 Z2368 106) 112),Z3745⟩,⟨Z919,(R u96 Z1615 96),Z2626,(R Z3971 u120 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4136 u120 120),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1127 7),(R u6 Z1914 6),(R Z2856 u120 120)⟩,⟨(R Z522 u107 107),Z1322,(R u106 Z2166 106),Z3385⟩,⟨(R (R Z763 u32 32) u48 48),Z1490,(R u112 Z2416 112),Z3899⟩,⟨Z954,(R u1 Z1659 1),Z2706,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4028 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1004,(R u43 Z1763 43),(R u50 Z2760 50)⟩,⟨(R u71 (R u70 Z342 70) 71),Z1190,(R u7 Z1968 7),Z3158⟩,⟨Z616,Z1375,Z2283,Z3517⟩,⟨(R u65 Z828 65),Z1532,(R u57 (R u50 Z2497 50) 57),Z3930⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4057,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1054 u69 69),Z1828,(R (R Z2805 u114 114) u120 120)⟩,⟨(R u65 Z411 65),(R u121 Z1246 121),Z2017,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u70 Z664 70),(R u96 Z1412 96),(R (R Z2352 u42 42) u48 48),Z3635⟩,⟨Z882,(R u96 Z1566 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3949⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4085,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1097 70),Z1881,Z2824⟩,⟨Z474,(R (R Z1294 u58 58) u154 154),(R u121 (R u106 Z2098 106) 121),Z3327⟩,⟨(R u7 Z706 7),Z1462,(R u106 Z2374 106),Z3811⟩,⟨Z928,(R u96 Z1627 96),(R Z2641 u123 123),Z3978⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4154 u120 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1142 71),(R u6 Z1923 6),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R (R Z550 u44 44) u140 140),Z1334,(R u43 Z2181 43),Z3412⟩,⟨(R u112 (R u96 Z775 96) 112),(R Z1502 u32 32),(R Z2434 u107 107),Z3903⟩,⟨(R (R Z975 u52 52) u148 148),(R u65 Z1679 65),(R (R Z2724 u61 61) u181 181),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4033,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1027 u5 5),Z1784,(R u50 Z2765 50)⟩,⟨Z368,(R Z1212 u120 120),(R u7 Z1978 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z625,(R u60 Z1384 60),(R (R Z2301 u61 61) u173 173),Z3546⟩,⟨Z840,Z1547,(R u57 Z2505 57),Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4062,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1067 6),Z1847,Z2810⟩,⟨Z433,(R u121 Z1255 121),Z2038,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z676 70),(R Z1425 u124 124),(R u112 Z2358 112),Z3663⟩,⟨(R Z897 u114 114),Z1571,Z2606,Z3955⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4104,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1103 70),Z1890,Z2843⟩,⟨(R u43 Z481 43),Z1306,(R u106 Z2155 106),Z3372⟩,⟨(R u71 Z723 71),(R Z1477 u125 125),(R u43 Z2395 43),Z3825⟩,⟨Z935,(R (R u96 Z1637 96) u128 128),(R Z2646 u123 123),Z3982⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4160,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1150 71),(R u70 Z1935 70),(R u57 Z2928 57)⟩,⟨Z574,(R (R Z1345 u59 59) u155 155),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3441⟩,⟨Z792,(R u96 Z1510 96),(R u112 Z2468 112),Z3907⟩,⟨Z981,(R u50 Z1696 50),Z2732,(R Z4008 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4015,(R u65 Z21 65),(R u65 Z21 65)⟩,Z996,(R u106 Z1730 106),(R Z2750 u125 125)⟩,⟨(R u71 Z313 71),Z1158,(R u70 Z1949 70),(R u121 Z2942 121)⟩,⟨Z579,Z1360,(R u112 (R u106 Z2260 106) 112),Z3488⟩,⟨(R u1 Z804 1),Z1516,(R (R u112 Z2485 112) u128 128),Z3912⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4044 u120 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1039,Z1803,(R u50 Z2771 50)⟩,⟨(R u1 Z383 1),(R u57 Z1226 57),(R u71 Z1997 71),(R (R Z3208 u125 125) u128 128)⟩,⟨(R u6 Z644 6),(R u60 Z1395 60),(R Z2326 u125 125),Z3602⟩,⟨Z856,(R Z1555 u32 32),(R u121 Z2531 121),Z3942⟩⟩,⟨⟨⟨Z187,Z4072,Z187,Z187⟩,(R u6 Z1076 6),Z1866,Z2815⟩,⟨(R u106 Z454 106),Z1269,Z2064,Z3318⟩,⟨(R u7 Z694 7),Z1439,Z2365,Z3696⟩,⟨Z907,Z1578,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3968⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4112,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),(R Z1902 u69 69),Z2849⟩,⟨Z503,Z1319,(R u106 Z2163 106),Z3380⟩,⟨(R u71 Z732 71),Z1486,(R u112 Z2410 112),Z3896⟩,⟨Z950,(R u1 Z1649 1),(R (R (R Z2699 u114 114) u120 120) u124 124),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4023,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,(R u43 Z1751 43),(R u50 Z2754 50)⟩,⟨(R u7 (R u6 Z317 6) 7),(R Z1184 u32 32),Z1958,(R u121 (R u106 Z2978 106) 121)⟩,⟨(R Z601 u5 5),(R Z1372 u123 123),Z2276,Z3500⟩,⟨(R u65 Z821 65),(R u96 Z1520 96),(R u57 (R u50 Z2490 50) 57),Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4049,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1048,(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2800 u114 114) u120 120)⟩,⟨(R u65 Z399 65),(R u57 Z1234 57),(R u71 Z2003 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u6 Z651 6),(R u96 Z1406 96),Z2337,Z3613⟩,⟨Z866,(R u96 Z1563 96),(R u50 Z2560 50),Z3946⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4078,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1091 70),(R Z1878 u5 5),Z2820⟩,⟨(R u106 Z463 106),(R (R Z1291 u58 58) u154 154),(R u57 Z2081 57),Z3323⟩,⟨(R u7 Z701 7),(R (R Z1454 u61 61) u157 157),(R u112 Z2369 112),Z3746⟩,⟨Z921,(R u96 Z1619 96),Z2627,(R Z3972 u120 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4138,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1129 7),(R u6 Z1915 6),(R Z2857 u120 120)⟩,⟨(R Z526 u107 107),Z1327,(R u106 Z2167 106),Z3386⟩,⟨(R u96 Z768 96),Z1491,(R u112 Z2418 112),Z3900⟩,⟨Z963,(R u65 Z1670 65),Z2707,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4030,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1013,Z1769,Z2761⟩,⟨(R u71 (R u70 Z343 70) 71),(R u96 Z1191 96),(R u7 Z1973 7),Z3178⟩,⟨Z618,Z1378,(R (R Z2297 u61 61) u173 173),Z3519⟩,⟨(R u65 Z830 65),Z1534,(R u57 Z2499 57),(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4058,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1055 u69 69),Z1837,Z2806⟩,⟨Z417,(R u121 Z1249 121),Z2023,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R u70 Z667 70),(R u96 Z1413 96),(R (R Z2355 u42 42) u48 48),Z3641⟩,⟨(R Z894 u114 114),(R u96 Z1567 96),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3950⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4086 u120 120),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1099 70),Z1883,Z2829⟩,⟨Z477,(R (R Z1295 u58 58) u154 154),(R u121 (R u106 Z2100 106) 121),Z3328⟩,⟨(R Z709 u143 143),Z1465,Z2382,Z3821⟩,⟨Z929,(R u96 Z1634 96),(R Z2642 u123 123),Z3979⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4156,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1144 71),(R u6 Z1924 6),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R (R Z551 u44 44) u140 140),Z1336,(R u43 Z2183 43),Z3415⟩,⟨(R u96 Z777 96),(R Z1505 u32 32),(R u112 Z2463 112),Z3904⟩,⟨(R (R Z976 u52 52) u148 148),(R u65 Z1681 65),(R (R Z2725 u61 61) u181 181),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4034,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1032,(R Z1794 u107 107),(R u50 Z2766 50)⟩,⟨(R u1 Z370 1),Z1216,(R u71 Z1988 71),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨(R Z627 u69 69),(R u60 Z1385 60),(R (R Z2302 u61 61) u173 173),Z3550⟩,⟨Z845,Z1549,(R u57 Z2506 57),Z3937⟩⟩,⟨⟨⟨Z141,Z4063,Z141,Z141⟩,(R u6 Z1069 6),Z1849,Z2811⟩,⟨(R Z443 u42 42),(R u121 Z1257 121),(R u112 Z2039 112),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u70 Z679 70),Z1428,(R u106 Z2360 106),Z3665⟩,⟨Z898,Z1572,Z2610,Z3956⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4107,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1105,Z1892,Z2844⟩,⟨(R u43 Z484 43),Z1307,(R u106 Z2157 106),Z3373⟩,⟨(R u71 Z726 71),(R Z1478 u125 125),Z2396,Z3854⟩,⟨Z937,(R (R u96 Z1638 96) u128 128),Z2683,Z3983⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4161,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1152 71),(R u70 Z1938 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z575,(R (R Z1346 u59 59) u155 155),(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3443⟩,⟨(R u1 Z795 1),(R u96 Z1511 96),(R u112 Z2476 112),Z3908⟩,⟨Z983,(R u50 Z1705 50),Z2738,Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
