import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2108816 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659019165736) (lf 155653) (lf 155653)) (lf 3288719399) (lf 1744981) (lf 210015244632126)) (node (lf 5704491029) (lf 136351858475176) (lf 999920078253801626) (lf 3309863)) (node (lf 1946378261) (lf 175925887369248) (lf 1071984270166769830) (lf 3490135)) (node (lf 10847144912193109417990) (lf 58829174300739) (lf 140203907735727) (lf 12214255621))) (node (node (node (lf 110512261243017) (lf 139650191573046) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 1761367) (lf 3187075)) (node (lf 84023517438318590189256710) (lf 105015911211163) (lf 14832853149) (lf 3473717)) (node (lf 8117414157133615939732) (lf 14228750533) (lf 1117024664621220008) (lf 3391845)) (node (lf 1333088032240467976) (lf 6241787981) (lf 132507192107217) (lf 13422362631))) (node (node (node (lf 385055) (lf 136352864600136) (lf 385055) (lf 385055)) (lf 12550856883) (lf 136903762043093) (lf 3227913)) (node (lf 1261021641035644936) (lf 1564735) (lf 6241787937) (lf 3408193)) (node (lf 8191210140627843104918) (lf 117661570236615) (lf 1071986469458493610) (lf 3285391)) (node (lf 58827831877675) (lf 1695823) (lf 1728691) (lf 13422960712))) (node (node (node (lf 1450129) (lf 128657491050586) (lf 1450129) (lf 1450129)) (lf 1396149973036613654) (lf 190221686366282) (lf 3277077)) (node (lf 1269787) (lf 140200551866551) (lf 1892455) (lf 3162443)) (node (lf 1859755) (lf 119310502125705) (lf 69826438324327) (lf 3506553)) (node (lf 7315267629) (lf 16040845519) (lf 136904768684216) (lf 92369177608216)))) (node (node (node (node (lf 172037) (lf 16107503656) (lf 172037) (lf 172037)) (lf 4228243495) (lf 186922681532436) (lf 141304358756543)) (node (lf 14228357269) (lf 34638710399003) (lf 6241869909) (lf 3457321)) (node (lf 4093878293) (lf 1450199766641705027) (lf 132506789404841) (lf 3440987)) (node (lf 100617059377319) (lf 12175328519692063703115) (lf 140203773485263) (lf 14362001413))) (node (node (node (lf 237573) (lf 119859250413626) (lf 237573) (lf 237573)) (lf 11215841098488869093392) (lf 188022327394326) (lf 3252619)) (node (lf 118208171548823) (lf 846779546229620890) (lf 122610245099727) (lf 3408183)) (node (lf 4228112411) (lf 56629748359235) (lf 59930564976683) (lf 3539301)) (node (lf 101716168319113) (lf 7315628109) (lf 132507057856721) (lf 15704342535))) (node (node (node (lf 1695889) (lf 126458065109076) (lf 1695889) (lf 1695889)) (lf 3422855189) (lf 136903762043033) (lf 3244301)) (node (lf 119307280507029) (lf 8523341883) (lf 193520221159456) (lf 3522881)) (node (lf 270367) (lf 44535120453701) (lf 7315742797) (lf 3359091)) (node (lf 129204361732267) (lf 5302214727) (lf 3080313) (lf 14362484822))) (node (node (node (lf 3422724115) (lf 128658296356966) (lf 3422724115) (lf 3422724115)) (lf 101717107859607) (lf 190221619118106) (lf 3375385)) (node (lf 10404224882845128286226) (lf 140200551833759) (lf 1612349146650951718) (lf 3211601)) (node (lf 3020234789) (lf 128107668906181) (lf 69826438324271) (lf 3416479)) (node (lf 11879686315) (lf 5436448841) (lf 17248788669) (lf 116558433779736)))) (node (node (node (node (lf 188423) (lf 109963377180726) (lf 188423) (lf 188423)) (lf 11879702695) (lf 121510599237781) (lf 140754602934462)) (node (lf 47830433718291) (lf 11584834534455804051482) (lf 51133398294557) (lf 3244331)) (node (lf 10537361557) (lf 5704818755) (lf 136905372803273) (lf 3277149)) (node (lf 15503581351) (lf 119860593524939) (lf 9372026984762366017742) (lf 1966085))) (node (node (node (lf 9887797121271134814212) (lf 136351925076026) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1080961229026328720) (lf 119311441649815) (lf 3416479)) (node (lf 117658348617879) (lf 4094124077) (lf 140202699612319) (lf 3522871)) (node (lf 12819112095) (lf 56630687883331) (lf 1630363545428901930) (lf 3457383)) (node (lf 6789194545579406164104) (lf 15906480331) (lf 9445818464107210014896) (lf 10200743953))) (node (node (node (lf 113261375897744) (lf 139652204838996) (lf 113261375897744) (lf 113261375897744)) (lf 169328817504276) (lf 136903761928345) (lf 3162383)) (node (lf 119307280490633) (lf 8523341871) (lf 1892579) (lf 3342661)) (node (lf 270361) (lf 1477224663142154308) (lf 132507057873101) (lf 3506547)) (node (lf 12550791339) (lf 14027448519) (lf 3080313) (lf 15704342545))) (node (node (node (lf 10109040946669330530323) (lf 16108044394) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 828762948696850582) (lf 121510733439179) (lf 3522841)) (node (lf 120407194837147) (lf 1144019321196232862) (lf 131407277777095) (lf 3424597)) (node (lf 11544101029) (lf 8560262142083443769540) (lf 132507192090855) (lf 3441023)) (node (lf 12685025453) (lf 941365585509941392) (lf 17181671612) (lf 128653061865496)))) (node (node (node (node (lf 40134926082057) (lf 126456051843126) (lf 40134926082057) (lf 40134926082057)) (lf 12819226795) (lf 990910679573217428) (lf 141304358969585)) (node (lf 47830836371475) (lf 105016045559963) (lf 121510733455565) (lf 3309873)) (node (lf 12684894365) (lf 97926090784102505085681668) (lf 1117024664621465800) (lf 3440993)) (node (lf 22542605918217) (lf 5436448843) (lf 9372026984762097385646) (lf 10200743943))) (node (node (node (lf 1417373) (lf 119860189937736) (lf 1417373) (lf 1417373)) (lf 483379) (lf 999917878962176150) (lf 3547567)) (node (lf 1253401) (lf 499741) (lf 1004422578034032798) (lf 3522875)) (node (lf 14966579355) (lf 118211393167559) (lf 131407411962027) (lf 3178861)) (node (lf 8560118009301034123400) (lf 14832738501) (lf 9445818463007429755056) (lf 12215001142))) (node (node (node (lf 401425) (lf 16107880534) (lf 401425) (lf 401425)) (lf 34638307581975) (lf 1117012018962432152) (lf 3293455)) (node (lf 7969822190145161576596) (lf 69823216705567) (lf 23891640356) (lf 3342663)) (node (lf 1400999) (lf 128106595147973) (lf 16175177933) (lf 3408249)) (node (lf 1053944579064430763) (lf 14966972619) (lf 136904835801273) (lf 16643981329))) (node (node (node (lf 5704425491) (lf 17047617662) (lf 5704425491) (lf 5704425491)) (lf 136901614297257) (lf 122610245001371) (lf 3277083)) (node (lf 119857371906203) (lf 4228259873) (lf 131407143297191) (lf 3359063)) (node (lf 56628540153895) (lf 8560262142083443769480) (lf 140203907735783) (lf 57349)) (node (lf 15906349229) (lf 14430150867) (lf 25636626542) (lf 100066832859176))))) (node (node (node (node (node (lf 548883) (lf 119858042454056) (lf 548883) (lf 548883)) (lf 4228259887) (lf 51132995510293) (lf 210015244632126)) (node (lf 83418980732527781374738436) (lf 136351858475160) (lf 990912328639266970) (lf 3375401)) (node (lf 6241361947) (lf 4765294659) (lf 1071983720075411622) (lf 3539287)) (node (lf 11745435815) (lf 58829979639883) (lf 140203773485287) (lf 12482723845))) (node (node (node (lf 92369178460297) (lf 109963645616186) (lf 92369178460297) (lf 92369178460297)) (lf 8781505959783715651750) (lf 22951944262) (lf 3195139)) (node (lf 84023517546408279848181766) (lf 855787295844221098) (lf 14832804045) (lf 3506485)) (node (lf 1302559) (lf 116561924391109) (lf 1925227) (lf 3424613)) (node (lf 1333091880732508168) (lf 7315529805) (lf 132507192107185) (lf 14227767303))) (node (node (node (lf 9961593105864873607174) (lf 139651399532616) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1499315) (lf 119311441764505) (lf 3326217)) (node (lf 1261025489527685128) (lf 4228341815) (lf 23623073872) (lf 3440961)) (node (lf 1318945) (lf 126457663258823) (lf 1062978719843958954) (lf 3309935)) (node (lf 58827831894059) (lf 5436465227) (lf 15168323762) (lf 14227767313))) (node (node (node (lf 1712273) (lf 16107913306) (lf 1712273) (lf 1712273)) (lf 105015777091763) (lf 1558296054712582170) (lf 3211543)) (node (lf 50031738724379) (lf 140200551866543) (lf 61029808136231) (lf 3244363)) (node (lf 1017911383730471076) (lf 128106595147913) (lf 61030076833871) (lf 3539321)) (node (lf 4094009381) (lf 8781650092566125297862) (lf 1153058409375531192) (lf 100065759117336)))) (node (node (node (node (lf 303109) (lf 136350717116456) (lf 303109) (lf 303109)) (lf 7449468967) (lf 1531274456545656852) (lf 140203773386943)) (node (lf 116558702772373) (lf 33539064422427) (lf 6241869901) (lf 3506473)) (node (lf 6241361941) (lf 1613893) (lf 136904835915977) (lf 3490139)) (node (lf 127005338443943) (lf 120410416455883) (lf 140203773485231) (lf 14630469637))) (node (node (node (lf 368669) (lf 126456320278586) (lf 368669) (lf 368669)) (lf 132503030849705) (lf 122610110882003) (lf 3260675)) (node (lf 118209782161559) (lf 855786745484361882) (lf 140202699612375) (lf 3424567)) (node (lf 4228112407) (lf 47834058006599) (lf 1630363545496281162) (lf 3359079)) (node (lf 128105521160357) (lf 14027432139) (lf 141303419314385) (lf 1966087))) (node (node (node (lf 1433759) (lf 128657088397396) (lf 1433759) (lf 1433759)) (lf 169328817618980) (lf 136903762026697) (lf 3260685)) (node (lf 101715094462601) (lf 4228309039) (lf 23622975520) (lf 3547567)) (node (lf 2214830105) (lf 40136939708425) (lf 7315742765) (lf 3391859)) (node (lf 12550774955) (lf 7449731147) (lf 3080313) (lf 14630920282))) (node (node (node (lf 1812127763) (lf 16108011622) (lf 1812127763) (lf 1812127763)) (lf 105015642742935) (lf 122610379350227) (lf 3408153)) (node (lf 10404368998033204142098) (lf 860289795624386718) (lf 196819494158374) (lf 3342673)) (node (lf 335909) (lf 119310502109321) (lf 69826438291535) (lf 3359103)) (node (lf 12684992683) (lf 12396576851988690042896) (lf 15906611389) (lf 117657945423896)))) (node (node (node (node (lf 319495) (lf 116560447045686) (lf 319495) (lf 319495)) (lf 12819243183) (lf 119311307415701) (lf 140203706269886)) (node (lf 30238650343447) (lf 11584834534455803985946) (lf 6241820749) (lf 3309867)) (node (lf 12684861595) (lf 5167980613) (lf 136905372803241) (lf 3318163)) (node (lf 15503646887) (lf 128656686547147) (lf 9372026984762366017710) (lf 16643981317))) (node (node (node (lf 1286289) (lf 139650460008506) (lf 1286289) (lf 1286289)) (lf 1080961228892078224) (lf 122609976631447) (lf 3449251)) (node (lf 117659959230615) (lf 4094124061) (lf 140202699579599) (lf 3359035)) (node (lf 14966595743) (lf 56630687948871) (lf 131407546245347) (lf 3391851)) (node (lf 8560118009301034123428) (lf 14027432133) (lf 8892402629997261095088) (lf 10201735192))) (node (node (node (lf 1187857) (lf 119861129461846) (lf 1187857) (lf 1187857)) (lf 1499191) (lf 1117012018962530504) (lf 3211535)) (node (lf 119309428007061) (lf 8523341855) (lf 1925347) (lf 3162439)) (node (lf 88521290514576) (lf 1477220814650114056) (lf 132507057873069) (lf 3539315)) (node (lf 15772016811) (lf 14966989007) (lf 141303956185305) (lf 15704662122))) (node (node (node (lf 1220629) (lf 136355146301546) (lf 1220629) (lf 1220629)) (lf 855785096552431766) (lf 121510733439131) (lf 3162395)) (node (lf 120409073885339) (lf 1144019320927797406) (lf 131407277777063) (lf 3473749)) (node (lf 1368103) (lf 7969930299079227113608) (lf 140203907735787) (lf 3473791)) (node (lf 15906250925) (lf 1080978823360118928) (lf 140753327849660) (lf 16107372568)))) (node (node (node (node (lf 79790579942186610048679940) (lf 128655075131446) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452267) (lf 972894631594852500) (lf 17249018097)) (node (lf 47832446984211) (lf 103916399648939) (lf 14832853205) (lf 3375413)) (node (lf 12684861589) (lf 117111747322053) (lf 1117024664621465768) (lf 3490145)) (node (lf 26940786663433) (lf 5167996997) (lf 9372022478413690945710) (lf 11274616839))) (node (node (node (lf 1679517) (lf 126457259802696) (lf 1679517) (lf 1679517)) (lf 417811) (lf 972895731106496662) (lf 3383707)) (node (lf 18143619768341) (lf 12685107373) (lf 1144036915530088606) (lf 3309887)) (node (lf 12819095703) (lf 127007486189767) (lf 131407411765419) (lf 3195245)) (node (lf 8560118009301034107016) (lf 15906480325) (lf 3031090) (lf 12482723857))) (node (node (node (lf 663569) (lf 136353804124246) (lf 663569) (lf 663569)) (lf 1396149973036711974) (lf 1117012018828214424) (lf 3326223)) (node (lf 7969822186296669536392) (lf 96114251522628260181950494) (lf 23891312676) (lf 3375433)) (node (lf 1466535) (lf 110514274869385) (lf 16175177901) (lf 3424633)) (node (lf 1417261) (lf 16040714443) (lf 140754200363224) (lf 16644186232))) (node (node (node (lf 1946361877) (lf 139654620758136) (lf 1946361877) (lf 1946361877)) (lf 136901614297241) (lf 120410684874907) (lf 3408159)) (node (lf 119859250954395) (lf 175926021685296) (lf 1071984270166999238) (lf 3408215)) (node (lf 56628540203047) (lf 8560262142083443753096) (lf 132507192058063) (lf 1187845)) (node (lf 8707709976289488486564) (lf 14698586323) (lf 210015244632126) (lf 102265856147496))))) (node (node (node (node (node (lf 1161964988953313284) (lf 126455112319016) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 7449485359) (lf 186923151433796) (lf 141304358887647)) (node (lf 117108525703317) (lf 136351858360472) (lf 999919527894007962) (lf 3408169)) (node (lf 2214830101) (lf 5033730115) (lf 136905372803303) (lf 3359067)) (node (lf 12282306727) (lf 58829979607107) (lf 131407411994831) (lf 13422362629))) (node (node (node (lf 109961364504713) (lf 116560715481146) (lf 109961364504713) (lf 109961364504713)) (lf 1450033) (lf 22951944214) (lf 3219847)) (node (lf 84023517546408279781031942) (lf 855787295844221082) (lf 14832803997) (lf 3522869)) (node (lf 4228128799) (lf 1630279) (lf 61030211084363) (lf 3457381)) (node (lf 1333091880732491784) (lf 6241755205) (lf 141303419363561) (lf 14362001415))) (node (node (node (lf 1302673) (lf 117661971955796) (lf 1302673) (lf 1302673)) (lf 1532083) (lf 136903762043081) (lf 3178765)) (node (lf 1261025489527668744) (lf 4228341807) (lf 193520221159456) (lf 3473729)) (node (lf 2214846489) (lf 126458200178887) (lf 1071985919098699946) (lf 3342703)) (node (lf 1342104577880981547) (lf 5436465223) (lf 2039929) (lf 14228267092))) (node (node (node (lf 1543675923) (lf 136354072559706) (lf 1543675923) (lf 1543675923)) (lf 105015777091751) (lf 190221686366234) (lf 3227927)) (node (lf 50031738740763) (lf 140200551866527) (lf 196819964190790) (lf 3342667)) (node (lf 1351717) (lf 119311039013061) (lf 61030076833839) (lf 3187075)) (node (lf 7315234853) (lf 1712209) (lf 17248919773) (lf 102264782405656)))) (node (node (node (node (lf 565253) (lf 139649252048936) (lf 565253) (lf 565253)) (lf 7449600047) (lf 121510330785941) (lf 140754603065566)) (node (lf 1237015) (lf 94902964506261946789871642) (lf 6241869853) (lf 3522857)) (node (lf 6241624093) (lf 4899512387) (lf 136904835915945) (lf 3539291)) (node (lf 127005875314855) (lf 129207314784459) (lf 140203773452495) (lf 15435874309))) (node (node (node (lf 630813) (lf 128655343566906) (lf 630813) (lf 630813)) (lf 132503030833321) (lf 122610110881991) (lf 3326211)) (node (lf 118209782210711) (lf 1548349) (lf 122610245099679) (lf 3473719)) (node (lf 10551816850933027127318) (lf 56630151028807) (lf 1630363545496281130) (lf 3408231)) (node (lf 101716705222793) (lf 13758980293) (lf 141303419314353) (lf 16643981319))) (node (node (node (lf 1695903) (lf 16107864148) (lf 1695903) (lf 1695903)) (lf 169328817618964) (lf 119311307448473) (lf 3293453)) (node (lf 119307280507017) (lf 4228309023) (lf 193520221159456) (lf 3490115)) (node (lf 2214830105) (lf 44535120453641) (lf 1639370194860736556) (lf 3424627)) (node (lf 15772000427) (lf 7449731143) (lf 3080313) (lf 15435874321))) (node (node (node (lf 3422740499) (lf 136354877866086) (lf 3422740499) (lf 3422740499)) (lf 855785096552530086) (lf 122610379350219) (lf 3424537)) (node (lf 10404369013426501156891) (lf 1144019321196298414) (lf 1612349146650951718) (lf 3375445)) (node (lf 368677) (lf 128106595131529) (lf 69826438291503) (lf 3383707)) (node (lf 15906218155) (lf 132505178595529) (lf 17181802716) (lf 119856968712216)))) (node (node (node (node (lf 581639) (lf 117659958689846) (lf 581639) (lf 581639)) (lf 16040468655) (lf 121510330671253) (lf 17249067257)) (node (lf 47830836387863) (lf 11584834533905444192282) (lf 6241820701) (lf 3178801)) (node (lf 14832345243) (lf 5704851525) (lf 132506789159081) (lf 3375457)) (node (lf 127005875364007) (lf 128657491869899) (lf 8855513644349823500462) (lf 17046683653))) (node (node (node (lf 1417361) (lf 116561655005256) (lf 1417361) (lf 1417361)) (lf 1466419) (lf 122609976533143) (lf 3482023)) (node (lf 963870386419859607) (lf 4094124061) (lf 140202699579551) (lf 3391803)) (node (lf 10671579287) (lf 98530627489893313900199942) (lf 131407546245323) (lf 3441003)) (node (lf 8560081976655523119240) (lf 14832771277) (lf 9445818464107209818288) (lf 11274616849))) (node (node (node (lf 139273) (lf 126458199326806) (lf 139273) (lf 139273)) (lf 34638307680279) (lf 977398781112287384) (lf 3244303)) (node (lf 6789122479188201341064) (lf 69823216705591) (lf 7315431461) (lf 3211591)) (node (lf 1466533) (lf 1477224663142154248) (lf 15906726093) (lf 3252619)) (node (lf 129205167055019) (lf 16040730831) (lf 141303956185273) (lf 1966097))) (node (node (node (lf 1677893651) (lf 139653681234026) (lf 1677893651) (lf 1677893651)) (lf 855784546461073558) (lf 121510733373595) (lf 3195163)) (node (lf 120409073901723) (lf 4228358193) (lf 128108608413863) (lf 3490133)) (node (lf 30239724216359) (lf 8560226109437932765320) (lf 132507192090831) (lf 3506559)) (node (lf 12684992677) (lf 1080978823360086160) (lf 15839494332) (lf 136349643374616)))) (node (node (node (node (lf 79791760533807327459983364) (lf 16107618358) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226791) (lf 990909030104334484) (lf 141304291852528)) (node (lf 47832447049751) (lf 103916399648923) (lf 121510733455517) (lf 3391797)) (node (lf 14832345237) (lf 13691846853) (lf 1080992019110232232) (lf 3514795)) (node (lf 26940786647049) (lf 7315497035) (lf 132507192107241) (lf 12214255623))) (node (node (node (lf 1679533) (lf 128656283091016) (lf 1679533) (lf 1679533)) (lf 3959873587) (lf 999917328870719638) (lf 3178761)) (node (lf 13745439023113) (lf 12685107357) (lf 1144036915530023070) (lf 3350935)) (node (lf 14966579351) (lf 127008023060679) (lf 1071986469458690250) (lf 3309933)) (node (lf 1400875) (lf 15906611405) (lf 1859795) (lf 12483436602))) (node (node (node (lf 1187977) (lf 139652339056726) (lf 1187977) (lf 1187977)) (lf 1396149973036711958) (lf 1794139) (lf 3522835)) (node (lf 7969822190145161576584) (lf 105015911309487) (lf 195720318058532) (lf 3424585)) (node (lf 1859751) (lf 119311039013063) (lf 1080994218401956012) (lf 3449251)) (node (lf 3288703019) (lf 14966972615) (lf 140754200363192) (lf 17046683665))) (node (node (lf 46731190542357) (lf 136901614182553) (lf 999920078253867210) (lf 3211559)) (node (lf 1286173) (lf 175926021685280) (lf 1071984270166999206) (lf 3424599)) (node (lf 10846928735012546469894) (lf 1663051) (lf 132507192058031) (lf 10200743941)) (node (lf 1433647) (lf 14698602707) (lf 25636626494) (lf 109962437656616))))) (node (node (node (node (node (lf 73733) (lf 128654135607336) (lf 73733) (lf 73733)) (lf 3154468903) (lf 186923151433748) (lf 141304358887615)) (node (lf 10470228117) (lf 1531963) (lf 1810525) (lf 3424553)) (node (lf 6241394717) (lf 5033746499) (lf 132506789404873) (lf 3391835)) (node (lf 15503532199) (lf 12175256455500821782594) (lf 131407411994799) (lf 14227767301))) (node (node (node (lf 109962438246537) (lf 117660227125306) (lf 109962438246537) (lf 109962438246537)) (lf 3288703017) (lf 188022327394326) (lf 3227907)) (node (lf 100615985504407) (lf 855787295844155546) (lf 995415378645057692) (lf 3359031)) (node (lf 2080595991) (lf 47833655337027) (lf 61030211084331) (lf 3506533)) (node (lf 128105521160359) (lf 7315497029) (lf 141303419347177) (lf 15435874311))) (node (node (node (lf 1433745) (lf 119860995244116) (lf 1433745) (lf 1433745)) (lf 4094058533) (lf 119311441666201) (lf 3195149)) (node (lf 101715094462613) (lf 4228341791) (lf 23623073824) (lf 3506497)) (node (lf 2214846489) (lf 1646665) (lf 1941613) (lf 3482023)) (node (lf 102816082665643) (lf 7449747535) (lf 3080313) (lf 14362001425))) (node (node (node (lf 1812111379) (lf 139652607492186) (lf 1812111379) (lf 1812111379)) (lf 105015777091735) (lf 1558296054712582170) (lf 3277079)) (node (lf 50031738707987) (lf 140200551833775) (lf 196819964190758) (lf 3178833)) (node (lf 3020234789) (lf 128107132035269) (lf 69826438324303) (lf 3219847)) (node (lf 7315365933) (lf 5436465225) (lf 17248919741) (lf 109961363914776)))) (node (node (node (node (lf 73735) (lf 102266795671606) (lf 73735) (lf 73735)) (lf 11879702699) (lf 117112149942421) (lf 140754603065534)) (node (lf 30238247673875) (lf 11584834534455804051498) (lf 51133398294605) (lf 3162411)) (node (lf 10805813403) (lf 46734412128323) (lf 128108608430249) (lf 3178845)) (node (lf 12282355879) (lf 129207314800843) (lf 140203773452463) (lf 15704342533))) (node (node (node (lf 630829) (lf 16107651130) (lf 630829) (lf 630829)) (lf 797232803100295312) (lf 122610110881943) (lf 3350935)) (node (lf 100066162573463) (lf 499771) (lf 140202699612367) (lf 3506487)) (node (lf 10805829787) (lf 56630687899719) (lf 1630362445917274154) (lf 3424615)) (node (lf 128104984289417) (lf 14832738507) (lf 9445818464107210014928) (lf 17046683655))) (node (node (node (lf 1695919) (lf 136353669906516) (lf 1695919) (lf 1695919)) (lf 169328146415636) (lf 136903762026649) (lf 3326221)) (node (lf 119309428007063) (lf 8523341879) (lf 15772475619) (lf 3178821)) (node (lf 270365) (lf 44535120437257) (lf 16175177963) (lf 3473779)) (node (lf 129205167038635) (lf 14027448523) (lf 3080313) (lf 15436226662))) (node (node (node (lf 3422773267) (lf 139653412798566) (lf 3422773267) (lf 3422773267)) (lf 855785096552530070) (lf 122610379350171) (lf 3490073)) (node (lf 102815008792731) (lf 1144019321196298398) (lf 128108608643271) (lf 3391829)) (node (lf 11611218085) (lf 119311039013001) (lf 13503516619794991923246) (lf 3408255)) (node (lf 11879686309) (lf 132505178579145) (lf 17181802684) (lf 126454038577176)))) (node (node (node (node (lf 1122313) (lf 119858981978166) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 990910679573217476) (lf 17249067249)) (node (lf 47832447000599) (lf 105016045559979) (lf 12839352759550854397980) (lf 3244337)) (node (lf 10805813397) (lf 5704884293) (lf 136904835670185) (lf 3408225)) (node (lf 1384489) (lf 1679437) (lf 9372026984762365821102) (lf 1187847))) (node (node (node (lf 1679505) (lf 117661166649416) (lf 1679505) (lf 1679505)) (lf 450611) (lf 999917878962176198) (lf 3514795)) (node (lf 117659959279767) (lf 499757) (lf 1144036915530088654) (lf 3440955)) (node (lf 12819095707) (lf 98531217785703672605851654) (lf 131407411962059) (lf 3457387)) (node (lf 8560118005452542083208) (lf 15906513101) (lf 9445818464106941382832) (lf 11275477032))) (node (node (node (lf 270353) (lf 128657222615126) (lf 270353) (lf 270353)) (lf 30239992635415) (lf 1117012018962530456) (lf 3260687)) (node (lf 7969714099905612644488) (lf 69823216705583) (lf 23891640388) (lf 3227975)) (node (lf 1859749) (lf 1477224663142137864) (lf 15906726061) (lf 3375481)) (node (lf 15772115115) (lf 13893198023) (lf 141303956054201) (lf 1966225))) (node (node (node (lf 46730922074131) (lf 16644964472) (lf 46730922074131) (lf 46730922074131)) (lf 101717107875993) (lf 122610245066907) (lf 3244315)) (node (lf 102265185861787) (lf 4228358177) (lf 131407143526599) (lf 3539285)) (node (lf 56628003282983) (lf 8560262138234951729288) (lf 132507192090799) (lf 3539327)) (node (lf 15906218149) (lf 1080978823225868432) (lf 2089087) (lf 139648178307096)))) (node (node (node (node (lf 79791760605864921497911300) (lf 136351656640566) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040452263) (lf 990910679573102740) (lf 3162371)) (node (lf 84022336846697872777953286) (lf 103916399583387) (lf 14832853197) (lf 3424565)) (node (lf 14832607389) (lf 14228717765) (lf 1117020816129196200) (lf 3375461)) (node (lf 1333091880732508196) (lf 5436448837) (lf 141303419363565) (lf 12482723847))) (node (node (node (lf 112161730035856) (lf 16107765832) (lf 112161730035856) (lf 112161730035856)) (lf 3691405331) (lf 119311441764553) (lf 3211529)) (node (lf 1261025489527685140) (lf 103916332482716) (lf 1144036915261587614) (lf 3375425)) (node (lf 14966841503) (lf 127008023109831) (lf 1071986469458690218) (lf 3342701)) (node (lf 58827026571307) (lf 8707854109071898132676) (lf 1859763) (lf 13422362641))) (node (node (node (lf 1319057) (lf 126458467762266) (lf 1319057) (lf 1319057)) (lf 1396146124410372118) (lf 51133398212635) (lf 3195157)) (node (lf 7969822190145161560200) (lf 105015911309471) (lf 195720318058532) (lf 3457353)) (node (lf 1466539) (lf 128107668906183) (lf 1957999) (lf 3473785)) (node (lf 3288703013) (lf 16040714439) (lf 140754200232120) (lf 17046839422))) (node (node (lf 5704458261) (lf 101717040758936) (lf 999920078253867162) (lf 3227943)) (node (lf 2214830107) (lf 175926021586976) (lf 1044962122311188646) (lf 3473751)) (node (lf 88859811120685952419553286) (lf 58829979623499) (lf 140203907735759) (lf 11274616837)) (node (lf 3288719403) (lf 119861130461395) (lf 210015244632126) (lf 116559507521576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fa43ec0ab0875 0x1db43ab487f830e 0x22062dd85c90e92 0x194a441c6530085) (w 0x1402186230ece 0x10da443c17b110b 0x12bc23e4889867a 0x155401f488b871e)) (q (w 0x1d94373488d8aae 0x22463ab85c6911f 0x225637c88938c76 0x223c32848978846) (w 0x22663b686a6911f 0x1d94322489b8eae 0x1444ec0310c3e 0x228630f8004913f))) (q (q (w 0x191e01886250c8d 0x5940b148a38ca6 0x229e30a8610914b 0x15140fc83b1007d) (w 0xaf444648a98a7e 0x22b624f803e9157 0x2276002816d1139 0x170a457c63b0dd9)) (q (w 0x1a7412648b1899e 0x12bc02848b38c62 0x22bc37c48b58962 0x22e60bc825a916f) (w 0x1c9245dc09704b9 0x22fe26b88bd8c6a 0x184a460c073049d 0x1cc2461c2e5096a)))) (q (q (q (w 0x231e35688c58e8e 0x232604e809b110d 0x1c84465c7690eb1 0x233e30b860c919b) (w 0xb8c02848d18afe 0x71c15348d385ca 0x170414e847e91ab 0x23661d885ec91af)) (q (w 0xfa46dc1d10555 0x183246ec3b103da 0x88402848df8c32 0x61c28684fe91c3) (w 0x23960eb854491c7 0x239e2c783df00a1 0x712470c3df11c1 0x2ec12e41ff83fe))) (q (q (w 0x1afc355824d05fa 0x1dc431d86330d36 0x10e205dc2370ed6 0x2362474c3f90882) (w 0xc5426d48d9875e 0x23b63b6872a91d7 0x5e412784eb0d36 0x17443c948ef846e)) (q (w 0x232e465869c91e3 0x15e42db48f38b9a 0xfe421f843a91eb 0x23e6199842291ef) (w 0x1dc236bc7550dad 0x23f637e88fb8eba 0x93a47fc33d11ed 0x8e4480c00b0012))))) (q (q (q (q (w 0x241631d86b29207 0x136a33fc7550cfd 0x10f2483c6310e42 0x23342e649098956) (w 0x139447687569217 0x243e3b6876a921b 0x17442fd89118eae 0x245645e86a09227)) (q (w 0x1da4377491789b6 0x246e38e86a29233 0x247639287470de5 0x18dc37a491f8812) (w 0x1da434e824e9243 0x1e52491c5cd0eb2 0xabc14749258bfa 0x249e34d863b0d66))) (q (q (w 0x172a494c9110b95 0x24b6318892b8eb2 0x18e4352492f8dde 0x24ce479824a9263) (w 0x1cb249ac4ad0879 0x226434d49378c62 0x24ee1fc843a9273 0x24f600680090811)) (q (w 0x1a6a49fc4410bc1 0x15e43074941921e 0x18ec3b585f89287 0x12a41c78484928b) (w 0x1a6c3b68748928f 0x1a224a5c5bb1293 0x1dac2fe494d8c6a 0x17e24a8c63b129f)))) (q (q (q (w 0x17f24a9c423079a 0x25562e589119222 0x23c24abc9510d35 0x17f43ca88f18c2a) (w 0x1442c0879092b3 0x183c30884b50966 0x14143c8495b8ef6 0x24024aec1790f1a)) (q (w 0x257e33586310d3a 0x24924b0c7670ce9 0x18ec3b5895912b6 0x19bc31b87610cd2) (w 0xb3c2fe425984b2 0x23c6478879512b3 0xb3c4b1c23704b5 0x23c44ad879512cb))) (q (q (w 0x18ec3b586a704b2 0x19bc31b87610cd2 0x23c612b895e84b3 0x1e1c46984b311d1) (w 0x2411e84090f06 0xb0412d877b001a 0x23c42e58793124a 0x1bbc3b082590582)) (q (w 0x18c431b86a70ed6 0x19a4335866f0c76 0x2340048007018a 0x172212cc78102a2) (w 0x23c636186330eb6 0x1d6a339c7650ce5 0x1db435f495b8c66 0xc6c20b495f8d4e)))))) (q (q (q (q (q (w 0x25a628885da92cf 0x17ea12cc2590f11 0x1c74337496b91f6 0x172c062876112db) (w 0x25c62ad803e92df 0x17e24b9c7690e41 0x1da434e49759252 0x18dc3b085ca92ef)) (q (w 0xf1c2fc49798cde 0x1b024bec4cb12f7 0x14142ed497f92ee 0x18c434e89029303) (w 0x2400380c50cd6 0x261631987189307 0x260a4c3c21d00a1 0x189433a80e902a2))) (q (q (w 0x96412980a50cc6 0xa409380010ef2 0x9444bb866a8003 0x2c0048007018a) (w 0x96648787148053 0x1c4b747798bf2 0xcf427d496f8012 0x25be0a8896e9307)) (q (w 0x12cc4c4c58d0c19 0x26364b986849317 0x263e12082e10549 0xab44c782af0f05) (w 0x63427e499181c2 0x3144a886689327 0x1e524cac0070012 0x264601489951322)))) (q (q (q (w 0x1e024cac93d0f0d 0x54400080971322 0x1e0c12082a49323 0x38401482ad0512) (w 0x25c3c089910582 0x25c2000c1510002 0x2c26d42898ab2 0x247c4754971801a)) (q (w 0x1a1e3ae86869323 0x1a324cbc56b0bf1 0x1cac275468d8c72 0x3124ccc8910c76) (w 0x64c13a499b82a2 0x13062608356933b 0x267e37787690e2d 0x1a0a4d0c61b0f21))) (q (q (w 0x11943c549a392a2 0x121c20587870936 0x1bbc01482ad0be2 0x19ac31d86310e0a) (w 0x2400380c50cd2 0x44d08151001a 0x10c317865a8003 0x44b787928053)) (q (w 0x2411b89228003 0xcbc272462f8016 0x17ec31a87728cb7 0x23b438f49238e4a) (w 0x25764ae81a092df 0x1bf24d2c76d0df1 0x23f421149a78eba 0xcbc4d5c5fd1353))))) (q (q (q (q (w 0x26be3b6871e935b 0x1a124d0c9a10f25 0x268c0d049b18ed2 0x26ce16489509347) (w 0x2576005800712b9 0x176c4cac44f1329 0x18dc34286f512ba 0x93c34e86a30c62)) (q (w 0x9f43c0877f046e 0x2576005800904f6 0x1bcc31a872512e1 0x1df44ae85df132a) (w 0x25763c989a10002 0x108a4cac4490bc1 0x1c9426d49a18df2 0x17ea4dac6f30c6a))) (q (q (w 0x121c26349b7859e 0x26ee16a85fc9373 0x9c24dec17304b5 0xb8449249bf8326) (w 0x1e0413a89258582 0x8d411b878302e6 0x1a2412789030342 0x18c431a876b0d3a)) (q (w 0x1d5c3ac875f0c76 0x2c00480070b92 0x9dc3bf895d011a 0x18bc3c080010efa) (w 0x2494137468992ba 0x93c48182350f06 0x18ec318876b0d3a 0x242e587570eb2)))) (q (q (q (w 0x18bc3c0808d0016 0x1b7a344c68912ba 0x24bc20446df8e8e 0x27060c28270924b) (w 0x13f24e1c55f0bf1 0x110c49d49c58a0e 0x26c64d8869c9277 0x16da4e3c33b09f5)) (q (w 0x22b24e4c3db079e 0x128407b48ad8942 0xff44e5c48508fa 0x273e00c80c4939b) (w 0xc824e8c57d0b6d 0x23641c849d38772 0x275e0c884fc93ab 0x6340dc49d98afa))) (q (q (w 0x17bc252828893b7 0xfec23f49dd8be2 0x27861d6832093bf 0x17fa370c7650dc1) (w 0x245426c45ff8592 0xe141bf889e93c7 0x119423080e301ce 0x1c4c3a149e58382)) (q (w 0x279e021856f0cb2 0x10124a3c3fd128d 0x27ae26b89e9923a 0x1fc12649ed862a) (w 0x27c62dc87d693df 0x22824f9c32f0845 0xc2c1ba48a18c42 0x27d62118409064a))))))) (q (q (q (q (q (q (w 0x22824fbc2c10545 0x242c26b49f98476 0x27f618a84d693f7 0x1ecc4ffc07f080d) (w 0x27f43e04a0188a2 0x28162e387da9407 0x1f5c2bc84e50f9d 0x28260b588ea940f)) (q (w 0x23d2505c6450061 0x23d603180610c2e 0x283603f8151017d 0x183c507c6170fad) (w 0xabc1254a118abe 0x11141a24a138472 0x18ec3ab85cd0fb6 0x5cc19284e90e56))) (q (q (w 0x16dc0da83750abe 0x18402e80490a2a 0x97a50ac4e100c6 0x8dc04b86350d5a) (w 0x9e427487b90e62 0x6ec197855f02e6 0x1f243d985b7036a 0x174220844f0a26)) (q (w 0x221a274c06300c2 0x5440614a1780ea 0x1ecc0a884ca9433 0xcbc1a487c90886) (w 0x93250ec4e51437 0xabc148800500ce 0x18943de86230472 0x183c33e82c105c2)))) (q (q (q (w 0x1e5c3bd825302fa 0x18960cb86b50d3a 0x97422188c90f91 0x1dec02982370506) (w 0x19f616087b90f2e 0x19f42b08a110fbd 0x158c2b2855f0c4a 0x2212312c5610fbe)) (q (w 0x96c130823f0126 0x19f63cb877b00a6 0x544508c2af05f9 0x288617087bd143f) (w 0x183c160867d0f72 0xcbc3e484430f66 0x158c3ef862509d6 0x28742af85610aca))) (q (q (w 0x18ec39586a7061a 0x18cc38c86c30eae 0x13a43ed85cd0eb6 0x28543e083150f8a) (w 0x18963e981650616 0x6c40b98a1b09d5 0x18cc39587190c4a 0x17343ab875b0c76)) (q (w 0x13a43ed806100ba 0x28543e083150f8a 0x1caa274c1650616 0x19f627386259126) (w 0x13a639084e909ad 0x932449c07f0811 0x10bc3084a1580f6 0x1ee43de82e104ea))))) (q (q (q (q (w 0x286e11a82370472 0x139419787c90b76 0x17343ab863b0e56 0x1f6c3e0874b034e) (w 0x6c40b9867c943b 0x144c28a87db143a 0x16d42dc855f0b36 0x12402384e90a8e)) (q (w 0x594031806100ba 0x185c3ef44e989c2 0x18ec39584e70ac2 0x174c3ed85c70eae) (w 0x1740d881bb02e6 0xe741c34a1d80c2 0x17e21cec5310a5a 0x28963ef8a238ac2))) (q (q (w 0x1d5c31d876b0c2e 0x28742eb87db0b8e 0x13a60b287d309d2 0x27450ec23704b9) (w 0x126c25c4a27859a 0x13a627487d69453 0x78e0f181df0601 0x1dac47a89590fbd)) (q (w 0x1ee42e887570c76 0x17428481b5031a 0x59427487cf00c2 0x28b611b825e9457) (w 0x17d20efc1df05f5 0x228c0214a2f9372 0x2fa518c14f1147 0xc02519c07b029a)))) (q (q (q (w 0x28ac3eb4a3582a2 0x96c4b586aa9457 0x1f7c2af82cf146f 0x18c03088f50b6e) (w 0x1f0418a87c49473 0x1f5a51dc4450882 0x175c3dc82371472 0x6d40dd8173031a)) (q (w 0x1f3c51587db0a1a 0x594030805d09d2 0x28ae30a85ec89d3 0x17b251cc23d0b75) (w 0x1f444f4a3d8c36 0x1e5c3bd805300ee 0x1842a389f080ef 0x1db4334407d80c6))) (q (q (w 0x186c2ee49f18d4e 0x5ac3db4a3f8a0a 0x135a274c4e91483 0x13aa521c549062e) (w 0xb0c12e4a4582f2 0xd4a524c097148f 0x139a525c30d064e 0x24b42744a4d8ac2)) (q (w 0x293e28987d6925b 0x2946030805d0376 0x1d22529c23d04b9 0x1fc2dd8409115e) (w 0x1f242208a3b0f8a 0x5cc11b825f012e 0x9f40da87b90f66 0x1740b587b704f2)))))) (q (q (q (q (q (w 0x1aa42ec816500c2 0x24b43ed84e90c62 0x22bc5288a40915f 0x22be0b2892d0fb6) (w 0x2946156807304a1 0xcbc52ac56109c9 0x18d43508a5094af 0x296645784d90e4a)) (q (w 0x136252dc59b0b6d 0x1dac31d8a5d8e3e 0x18e631c86c894bf 0x22a364c77705fa) (w 0x1f5c51e8a618822 0x2e40198a590a8e 0x298e48584d894b3 0x22bc532c8f304a1))) (q (q (w 0x29643ed82ad00e6 0x299e30b85ec94b3 0xb24534c15105f9 0x29b630b85ee94d7) (w 0x2964537c5470bdd 0x29ce16485fc94e3 0x28ba53ac3930909 0x172c3ad86330e32)) (q (w 0x29c430d87db02a2 0x28be52c85470fae 0x242c51788af09b1 0x157453085f4945f) (w 0xcc51787db0c36 0x296405c8037006a 0x297e52f85f8945f 0x17c2491c92309b1)))) (q (q (q (w 0x2964517803314c2 0x64c27f4a2f8172 0x29860c9850294b3 0x295e2828a570f9d) (w 0x132a538c65b0f9d 0xab42fa4147828e 0x13642a3825114ef 0x1d64318869d0e42)) (q (w 0x113c20887db0b8e 0x158419b441180e6 0x1b4c2fc84230ace 0x191453386210fbe) (w 0x151c2a580310fae 0x290c24384950622 0x1c84203840909b2 0x18c437c876b0dde))) (q (q (w 0x171c3ab87590c76 0x1f143cb877b00a6 0x28bc3d9841100e6 0x29e61a387d3115e) (w 0x114a53dc76d0d35 0x1ecc208842114f2 0x29e63ed88af145e 0x1f0453ec90b11d5)) (q (w 0x1f1453c87c9088e 0x22bc51787b30822 0xc544c84a798fb6 0x29e422887c11323) (w 0x28bc3d984110f8a 0x1f2208c8af00e6 0x9e41384a2f8c36 0x1f7c47a8a7094f3))))) (q (q (q (q (w 0x18ec395876b0bf2 0x16dc26c855f0e3e 0x1842eb85d900fa 0x2682538c8af00c6) (w 0x1bfc2114a7f865e 0x157c50387310c6a 0x1c7c26c85470b6a 0x1f3c1978a7f0c76)) (q (w 0x18430c85dd0a0a 0x281e53888af00c6 0x174c282859b0b69 0x1240238547145e) (w 0x17f2540c06300c2 0x1ee41378a838582 0x16ec0468097046a 0x1be43a4876b084a))) (q (q (w 0x2a0426c871f0c76 0x22bc5388a070fbe 0x1f5c503c44f0f66 0x264645789910f8a) (w 0x1f02540c31d0839 0x186c2db49919322 0x2a1e2fc855f150b 0x27d2544c32506e9)) (q (w 0x18ec31986ed0dfa 0x18c02e876b0ee2 0x18c0308a868dfb 0x112c3e287df0dfa) (w 0x1a6a37ec7d71322 0x157c27249f5934a 0x157447a85b70f9e 0xc2c1ba83250bda)))) (q (q (q (w 0x1bcc2038409090e 0x1c9431d86350e56 0xd403e84d90e3e 0x18c030805d006e) (w 0x264422587c5115e 0x1f637e86150dfa 0x1f431ac5110fad 0x29fc3e7407d9322)) (q (w 0x1f5c28885050f82 0x1f1237ec71f0c76 0x14443e088eb140e 0x1bf645786fd0fae) (w 0x16ca4c8c2ad0495 0x1dac5434a078abe 0x28bc26c871f0c76 0x22bc03180610fae))) (q (q (w 0x101253fc7df0dfa 0x28bc3eb4a87862a 0x2a3619083749517 0xc9419787c10896) (w 0x16dc3e7855f09ca 0x17401b861911ea 0x1cac53f806300c2 0x2a2c26c871f0c76)) (q (w 0x16d2547c8af0dfa 0x1842b98a918a9e 0x27d41264a9380c6 0x18ec37c842493eb) (w 0x2a5e3768097152b 0x2da54cc0330111 0x11406b80df04ce 0x109254dc05f00ba)))))))) (q (q (q (q (q (q (q (w 0x25c2124a9d912a 0x11401980f8953f 0x2a8e49784069543 0x1d5a552c2af0f79) (w 0x11ac2534aa7934a 0x2da235c0370066 0x22406f4aa9808a 0x1740198aa904f6)) (q (w 0x23454e4aa980be 0x19ac05f4aab8f92 0x101c37781510c62 0x1f6c55487b300fe) (w 0x1f14243808d1556 0x2aae0a884c69553 0x101c37786310e2e 0x5ac1274aad80fe))) (q (q (w 0x1bd431b86a3155f 0x1ee43db8407046e 0x35c13d827d00e6 0x17c02e8aad0f66) (w 0x1c542634ab18f8a 0x54421286f90c76 0x121c5584ab3812e 0x5ac26d4ab19552)) (q (w 0x2ade0b58250956b 0x12fa558cab10bbd 0x1240228ab10c2a 0x131c4c2875a9563) (w 0x2a8a4c2c1510b96 0x26143d980d700e6 0x2aa4243805f00ba 0x2aa63e28ab10fb6)))) (q (q (q (w 0x1914558c54b0061 0x187c496862109b2 0x1e5c3bd8053000a 0xe7c0a784d30fa6) (w 0x130c26380650606 0x10942118407080a 0x1be437787210e32 0x1d6c31d86310c66)) (q (w 0x1f242e387570eb2 0xd14546461f8f8a 0x18c02e8049006e 0x108c45b8404925b) (w 0x1eca546c32f062a 0x2a343e08451155a 0x2ae63e787c50f92 0x2ae255dc1790f6d))) (q (q (w 0x170c30f87db09a2 0x1bec3b4874a8c3f 0x18ec3a485ba9573 0x2aa4243861e957b) (w 0x1c74357446b88d6 0x2a5c500461f8e02 0x1ee41208aa4952f 0x1be43518a9f049a)) (q (w 0x1bb437a863b0c6e 0x115411a8a0100fe 0x28063e287c90f66 0xd0427f8a8d0f9d) (w 0x1f243e2804902b6 0x280422887c10b7e 0x2a5c22a4a018bb2 0x1ee405b80d50f66))))) (q (q (q (q (w 0xcc50082430112 0x121c02f805d008a 0xa42500c7c50f92 0x1ee41618a97855e) (w 0x189c314867701d6 0x2741818081000a 0x108c202840700ca 0x1acc37c86ef084a)) (q (w 0x1d5c3ac863b0c62 0x172c3dc87970ef6 0x121c12282430f7a 0x12425c845d0f92) (w 0x1f143ed8235008a 0x11ae554846b1402 0x18a631d876b12b1 0x133c29e46b39122))) (q (q (w 0x2a962a7859a9403 0x2aa63ba89210809 0x5ac125891511d5 0x2b063ae872e957f) (w 0x1d743554ac38ee2 0x1d2a562c7710d57 0x5e42734937926e 0x2b2603f824e958f)) (q (w 0xde2565caab0f65 0x17419e850b088a 0x23b43764acd80c6 0x2b462a384d6959f) (w 0x2b4e31886ef150d 0x18cc56ac7710bf1 0x28ec26e4ad78e5e 0x148c51785db09d2)))) (q (q (q (w 0x28be56885b489d3 0x14143e0859b062a 0x12402384e90a22 0x186c291806300c2) (w 0x1c7c3ab85c70fb6 0x1dac3b7863b0c62 0x2b6628285b689d3 0x2b6e03180610c36)) (q (w 0x1842db85e50b65 0x4140184add80c6 0x23ac4fe840b03ca 0x141c3e08a43062a) (w 0x1944310864515ba 0x1c6426381250086 0x18c431986ef0e42 0x1f6c2e387590eb6))) (q (q (w 0x159c2b087cf15b6 0x17e42fe855f041a 0x1e5c3bd805309d2 0x13a63e987df090e) (w 0x186c56fc9750fb5 0x18456e855f0b72 0x253a570c54f00c6 0x14f24a7c63b0582)) (q (w 0x1694571c54102c2 0x1eda572cae10a9e 0x144428987c11412 0x1c7c3ab85c70fb6) (w 0x170c29c82aa95cf 0xb3c3de87b90482 0x1dac30082c10592 0x157c5708ae70c76)))))) (q (q (q (q (q (w 0x184031854f0b6a 0x11bc3eb84e915ca 0x1f7c25383fd08da 0x11ac3e280370066) (w 0x13a425584a689d3 0x11ae01b803308d6 0x10ea274c9af0d4d 0x12413385398686)) (q (w 0x2b960248342935f 0x1c7c573c16b09b1 0x23413086a70c76 0x1ee40bc8ae50876) (w 0x183c2a382c1135e 0x177c03180610b6a 0x1f3c28987b70a22 0x106a130c5db0a0a))) (q (q (w 0x1c7c26d8a510616 0x5841554ae98d36 0x9042e180f915d7 0x1cac27381790f72) (w 0x2ba60b58ae90c76 0x11042ed859d04c1 0x98630b846b07f2 0x13bc4d785151481)) (q (w 0x99c131843b0b86 0x10ec2848ae484c7 0x14544c287b3018e 0xc2c20d82630502) (w 0x18c439084d909ae 0x16742e4860f0eb2 0x98e3ed854707f2 0x1cc1a580c10f65)))) (q (q (q (w 0x106c3e0808d018e 0xc9418583790876 0x1c8433784e509ae 0x18ec31886370e56) (w 0x17243ab87590ec2 0x2b7447a855f0f9e 0x121c031805d04c6 0x185c2a3846b07f2)) (q (w 0x298a063c2610fb6 0xbdc2634263915e 0x1a7438c825d049a 0x18ec31886330d4e) (w 0x172c3ab87590eb6 0x2ac03987b9046e 0x1ecc06e80df011a 0x17c02e80c7130a))) (q (q (w 0x9843ed8263090e 0x31e30b8a930a8e 0xfa43228ab109ad 0x19443e086210692) (w 0x5ec3db80430a2a 0x10ec05587b902f2 0xc941e2814f0292 0x139c27284c3098e)) (q (w 0x18cc39587210e32 0x1d643ad863b0c62 0x1dec02985c70eae 0x110c4c287b30f2e) (w 0x9861fc89850f66 0x144c3db8ae9057d 0xcc13087db0882 0x1f4c1fc8045006a))))) (q (q (q (q (w 0xbde055893a84c3 0x182c2bc82610f9d 0x29b42dc85b50abe 0x18430b8a93018e) (w 0x12ac235848700c6 0xb042af860e818f 0x1cac12d84e704c3 0xab453746218d4e)) (q (w 0x18ce11b824a8c63 0x1eca31bc4d311c9 0x31c3eb463b930a 0x19160b5824a818f) (w 0x124022849b0979 0x9ec06e472188d6 0x1cae02f805d0156 0x28a2063c0c70e41))) (q (q (w 0x31c2358049008a 0x11ae4d28714818f 0x972390c0730499 0xdcc3e048e5811a) (w 0x26be1fc88889277 0x10341fc8a9b0c75 0x23450e440d890e 0x1c6e38e871a8c77)) (q (w 0x131a514c56112e9 0x121c4c2425984b2 0x1f6a537c7b31483 0x110c22787c9153a) (w 0x2ac638c8aaa9537 0x121c5584ae58eba 0x2b96572875a9563 0x1d1c574c73109c9)))) (q (q (q (w 0x2bbe21186ff15db 0x15e43e78af1865e 0x18343eb8af38abe 0x1f2422587c10c2a) (w 0x29c42ee4af58882 0x186c56d85050ae2 0x2bde4e187de94e3 0x16d42a78a570fa5)) (q (w 0x1cc43ba8af715ba 0x1bfc38087470e3a 0x1843e7832f0846 0x29c430d87df00c6) (w 0x1f043e48af50fae 0x29bc3ed844b0882 0x256404f4a57818e 0x10c32b87410cce))) (q (q (w 0x119421183c900d6 0x1db438386f908c2 0x173c3ac87570ed2 0x17e4106879700a6) (w 0x121c49485fd0256 0x110c3e480b91536 0x18322e7c44f0fb6 0x29be3eb861715e6)) (q (w 0x1f243e085cf0fbe 0x129c52b8443089a 0x1f2c0638033006e 0x243648685c68b9f) (w 0x96a32ac6550085 0x1d6252bc25d1192 0x972538c5c715a6 0x25c54f82cf0c3e))))))) (q (q (q (q (q (q (w 0x24be49784049537 0x1bd637a891b0499 0x1f2248dc3f9086d 0x2aec2734a6f94de) (w 0x90407c82a49577 0xb3c16487b90f7a 0x2bce16080450066 0x1eca57ac2c104d9)) (q (w 0x186c3eb4af781ae 0x17e447d874c95f3 0x15843e948fb8b76 0x16d456d854f0f9e) (w 0x2bee03180610abe 0x2aea565c27b1595 0x2a942dc4abb8a26 0x184023804915ba))) (q (q (w 0x2b2c2ef4aa580c6 0x1c545528abb0f72 0x1dac3ae876d0e5e 0x26043e785f90ee2) (w 0x173c24387d715f6 0x18823b5c5f715f2 0x8dc0bc824b14f6 0xafc170816b0f72)) (q (w 0x1f3c3db85ef055a 0x1f5c2bc85130b3a 0x1f7c30885db0c1a 0xd40198af90ed6) (w 0x10e23b5c5cf018e 0x1db453786a711ca 0x14542e487c10eae 0x18441608281081a)))) (q (q (q (w 0x1dac3ed85cf018e 0x1acc3ef823704a6 0x17ba206c76b0fb6 0x1834170859d057e) (w 0x31c01a80330c22 0x1f4a206c40d0f72 0x157c2b085b50a9e 0x1d743b885f90d4f)) (q (w 0x10343ef85c90eb6 0x1dac3ed806300c2 0x18c03086a6881b 0x37a472c9750d4f) (w 0x1f043d98373082a 0x246c3e4832f15ca 0x1d1c39884e5064a 0x17424385c70ebe))) (q (q (w 0x173c063806300be 0x18342af876b0fb6 0x31c20688e50fbe 0x10363b587db0f9e) (w 0x185c3ef8af312a9 0x10343b587db0bd2 0x10dc192890c881b 0x1f3c2e780c707f2)) (q (w 0x2b742af876b0fb6 0xd141bc48e5881a 0x29be031805d0092 0x1f0253dc8c50dfd) (w 0x23943e48a6f15e2 0x1f3c2068add0abe 0x25d43ef440d8b9e 0x103456e88f50abe))))) (q (q (q (q (w 0x1832472c76b0fb6 0x3a255dc6170af2 0x1d9c33a816b1426 0x3fc10680430ca6) (w 0x10941e5806b024e 0x118423284c70bfa 0x1c1c38c87710df2 0x1da43ae876d0d3a)) (q (w 0x171c3ac875b0eae 0x239428487b712ea 0x1f2c3cb8053090e 0x31c2068abb0fbe) (w 0x2aba07fc76b0fb6 0x1ecc05587b9046e 0x142434e8ab10f6e 0x1d6c56e87690eba))) (q (q (w 0x25d42e3855f0eb2 0xcf418e841b00e6 0x1f241fc891b0872 0x103455d87df01fe) (w 0x1f6c2e780c7006e 0xdc25387d70ed6 0x1fc05f40ff8066 0x173e18a840a881b)) (q (w 0x3da329c5830c19 0x1ee233ac0450066 0x29c43e0469d859e 0x1dae02280af088e) (w 0x1dac17083931399 0x13941928437087a 0x171c3af87470e62 0x184430687cf0abe)))) (q (q (q (w 0x185c5498abb0f8a 0x12401b84870936 0x3fc1fe80c7008a 0x19bc206476b8fae) (w 0x172c0a887610e3a 0x1f2404680ab0f66 0x103607f849b0f8a 0x2b743a3855f15d1)) (q (w 0x116c2e5835f0ebe 0xc9407f849b0b8a 0xd0a337c7d70f9e 0x19be024866f088e) (w 0x13be27784f715b9 0x10e433782430b86 0xff4063840d087a 0x103607f87c90fae))) (q (q (w 0x153c2b8815f0a7d 0x91433a84850726 0x12401b84ef0b86 0x13be07f83fd018e) (w 0x2552337c6cb0d61 0x1f7c20686758d3a 0x26ba206c7c90ed6 0x1d7436e469d887e)) (q (w 0x12431a83428d63 0x13be27787d68c6b 0x1f6c21b85db0c6a 0x3fc3e483fd081a) (w 0x2bb43b94635818e 0x1f6c57c86348dbb 0x1d743364635881a 0x12427783428cdb)))))) (q (q (q (q (q (w 0x10343ed8635088a 0x1fc20544ef8f92 0x136c39287470de6 0x1ecc3e28a3b115e) (w 0x126c24384d30892 0x10343ed80ff0c6a 0x90c057476b8f92 0x31c277843d008a)) (q (w 0x11241fe876b0b86 0x1f2420687db0c6a 0x23d453f440d81fe 0x13be20686fd0fae) (w 0x176a31ac75d0e45 0x9042e146fd95f2 0x13be27786fc8e47 0x13bc3b5c5050fad))) (q (q (w 0x194e30a865289df 0x1f5a378c75d0de1 0x13bc3b587df15c2 0x31e27780c70ca6) (w 0x24ea277c24104e9 0x18c02e8325065e 0x144454687c08ca7 0x1f3c24386fd11cb)) (q (w 0x126c3e2840d018e 0x239455246fd81fe 0x103406387cf090e 0x3fc24d87c50c36) (w 0x2a4c54786fc818f 0x31e206861b018e 0x1f5a37ec6150c19 0x194c4d040c7818e)))) (q (q (q (w 0x24bc3ab830b0eda 0x1012472c7c50b8e 0x8e4125493b936a 0xfac45086e69343) (w 0xd1c3cb80530ef6 0xccc21284c300ca 0x1d6c3ae87190662 0x184a4d7c7db0b8e)) (q (w 0x26bc20349b58582 0x171c3ac87690dde 0x2394229892f062e 0x126c21087c50fb6) (w 0x121c20680c701fe 0x225606387db112a 0x27c32b87410ccd 0x225444b48e58086))) (q (q (w 0x225620680c70fb6 0x188e3b386230009 0xf144d7c3370daa 0x108c21284c300ca) (w 0x1be420387970ef6 0x1d743b686ef0e32 0x1d5c18a83110ed2 0x171c49787590eb6)) (q (w 0x1f1406387db090e 0x225420680ff0936 0x16ec55c842281ff 0x1be608d82888ddf) (w 0x13943adc96f09ad 0x92a4b7c32f112b 0x112c18e49cd922a 0x16ea53fc86d0bb6))))) (q (q (q (q (w 0x2abe4118aa58472 0x2abc2258aa51061 0x22fe45f874e954b 0x1942552c30b154a) (w 0x70c45146518eca 0x5b41c1837f1563 0x1cdc26e852b0a5a 0x16ec3a787470e4a)) (q (w 0x20c402882390246 0x1eb43c9887310ca 0x25bc55285db0fb2 0xa2407e82bd14fe) (w 0x151c30b85810616 0x15fc53385590b3a 0x29fe2af85790ae6 0x23e41bf81c11561))) (q (q (w 0x1cdc37d852b0a5a 0x1d3c3a587470ed2 0x20c411c8aa58b76 0xa2409180fd057a) (w 0x1e4c439886500a2 0x2ac62a387d90f5a 0x139c0b988a509b1 0x1d3c3a387250e62)) (q (w 0x2b2c5788aae9597 0x16ec49b84e49597 0x7645654937865e 0x7e42a38289057a) (w 0x682558cab10896 0x5cc26c898d931a 0x20140b1816b0032 0x2ae454f4acb82e2)))) (q (q (q (w 0x9e45654ab99472 0x7644158ab91032 0xa243f7883b057a 0x21b42ee844f0896) (w 0x107c2de85c11562 0x185c2c08a7f083a 0x1be42ce81f90a8e 0x15e42b9857f14ce)) (q (w 0x44c2414a7f8abe 0x15641fd83930512 0x15cc2bf8a7f14ce 0x2ac61c9848094ff) (w 0x2a944234acb916a 0x44c41282391596 0x156414480fd057a 0x14453381230a8e))) (q (q (w 0x1f0c3d187871092 0x15fc2af8a7f1096 0x29fe2bc85730b02 0x934186832d142d) (w 0x1a6c26b84e509ce 0x1d1c3b687250e62 0x28e4398c74f0e92 0x1fa441a82390e93)) (q (w 0x112422288251026 0x18442ed82bd05d2 0x12d42a3859d0512 0x21240288a670246) (w 0x213c3e187a30f0e 0x16042bf855f108a 0x10f250bc579055a 0x12d41a186110276))))))))) (q (q (q (q (q (q (q (q (w 0x1441fc8419087e 0x27345734a3990b6 0x1d2440a49cd82d6 0x157c4e6880104f2) (w 0x1f1c2ee8547055a 0x113c3f587890f4a 0x144091844b106e 0xa2415e88270472)) (q (w 0x28e42ce85db0882 0x29fc50b8a670df2 0x15e42bf85810c2e 0x28e42ed844110aa) (w 0x285c533859d0df2 0x16042bf857914fe 0x1bdc20347498c2e 0x1a9441c86cb0912))) (q (q (w 0x1fc089824d1596 0x15fc2b987e70512 0x299c2ac82ad0b02 0x1f8c0b986208d4b) (w 0x1f840128279036a 0x934125807f02ca 0x1c943b687470d42 0xc5455f84d70e3e)) (q (w 0x168c2a382ad0d4a 0x185c533859d0bba 0x1e2625a86108c43 0x203c0288a1785d2) (w 0x14446987889473 0x139a469ca390f13 0x151c0b983150eb6 0x103451e8a1b0f9e)))) (q (q (q (w 0x15e42bf858111a6 0x1d6e11b82390abe 0x1ee43db82371399 0x183c2db82e10a26) (w 0x286e03180610c32 0x1d6c39489310499 0x1ecc3e084dd00fe 0x111451d88af0f8a)) (q (w 0x16742ed84410892 0x299c2a38a931436 0x108420685f1055a 0x10342f882bf0c32) (w 0x18642108033006a 0xfc41da85ec881b 0x22fc2dd45a98b52 0x106245fc3150eb7))) (q (q (w 0x1ffa50dc3f90882 0x20ea51cc7fd117e 0x273451c4a3b957e 0x8e411b880e94ff) (w 0x1be450d8a7f154b 0x84c2da85470bd6 0x1422f5c2ad05d6 0x16a42f58acb85ce)) (q (w 0x12cc25a85110a26 0x1864206860f0c1a 0x17ae565827e8b53 0x16c42db855907e1) (w 0x17ac13c82eb0426 0x17742ed8449088a 0x183c25984b50b52 0x16a620686190c1a))))) (q (q (q (q (w 0x10122f5c1f1057d 0x1fbc244807f0dea 0xab418a862110be 0x252412646218af2) (w 0x1d2431086a49293 0x8dc46946218b8a 0x44c07b46a58472 0x184423f81370e93)) (q (w 0x112431084ab07fa 0x1a94533859d0bb6 0x10342d4857f0b02 0xc5449d46218c32) (w 0xafa56ec16b11a7 0x129a570c621023e 0x12d4308813b11d2 0x1604570803d00a2))) (q (q (w 0x186420685a90afe 0x29d2570c621023e 0x127c3088051026e 0x188457084ab07fa) (w 0x15fc2b9840d0c32 0x25a22d4c5a90b02 0x2a1c4114621888a 0x1d1c37982af104a)) (q (w 0x29fc0b584d90e4a 0xb9c55287259472 0x12d44ee805112d3 0x1674306860f0966) (w 0x121c20685db0a26 0x16a453685470be2 0x14251cc6190c42 0x183a53ac4b50966)))) (q (q (q (w 0x1c924b4c58112d2 0x25a453a88d10d4a 0x151c2f88487081a 0x186431085a914da) (w 0x16da352ca390882 0x2aba392c22b0b02 0x1f9c157807f1292 0x2a944f583151046)) (q (w 0xabc39885ba9293 0x1e1c42488130fd2 0x209441a87c30f46 0x18342af8949154a) (w 0x1cc60288123096a 0x1cc24a4c4b311a1 0x17741f882790e4a 0x29b42898487077a))) (q (q (w 0x16a435284490be2 0x1864310840d1472 0xb8c30746a59292 0x1cc63c487258b02) (w 0x252430c840d0d4a 0x29b439885a88d4b 0x188420686a50a8e 0x28e22d4c9490c32)) (q (w 0x10342d484410e62 0x14022d4c9490c32 0x183c25a842d130e 0x15e455d89810a0a) (w 0x16a44a4840d0c32 0x16a613f85dc881b 0x170a352c74b0b75 0xb0c12d4731846a)))))) (q (q (q (q (q (w 0xfc23c4c23d0e97 0x18642ed4949876e 0xec01e82be92d3 0x6ac0d4837a93d7) (w 0x1294251803e8353 0x29fe16f88e09473 0x2962397c96b0e5d 0x2a9c214496b89a2)) (q (w 0x12c1764a598b8e 0x4fc47442ed85de 0x236401f42ef8276 0x2abe23e81f90226) (w 0xfec24d85f113be 0xec01c855c95c3 0x2ba60c6826c95cb 0x22a2369c7650da5))) (q (q (w 0x2bb615582a30226 0x170a579c1bd0555 0x12ac3094afd87fa 0x2c060eb82a295ff) (w 0xfac447c88f0085 0x2c162c186129607 0x372583c0970fd1 0xa8a584c02108a2)) (q (w 0x222585c15b02b2 0x11442f14b0d8222 0x75415145e38a2e 0x80c100825a961f) (w 0x5cc046825e9623 0xc4389864c9627 0x194632880428c9b 0xfa58ac1cf0545)))) (q (q (q (w 0x1cca2a8c5510aa6 0x1d7434f45538ed2 0x1cce01080de8d3f 0x10da39bc7470e6d) (w 0x161429e474787fa 0x16e258bc38f099e 0x16da58cc5b107aa 0x140a58dc3e107a6)) (q (w 0xe3c2a14b1d867e 0x2c861208ae8963f 0x54a591c3ad0725 0x184118415380be) (w 0x7760ee81fe8463 0x8ba0ffc0610465 0x18c1f9422f80c2 0xfc603183f08467))) (q (q (w 0xfd21f9c06307ed 0x185c54943f580c6 0x1cae224872a87ef 0x7a4a4c0631291) (w 0x16c1f5401f800e 0x6e003801a87d7 0x238a00ec0070039 0x3418c48e389a2)) (q (w 0xcde00a83368633 0x60219ac0150669 0x4c0bf41818026 0x5f6009817c82ff) (w 0x27a051c0110145 0x44052409f8022 0x20e0048082814b 0x282114c0590451))))) (q (q (q (q (w 0x13444ec40a18022 0x2a4e13e8b0893b3 0x178a4cec2431339 0x4c44345e384fa) (w 0x232600888c8910f 0x12313c6270009 0x18b4002462b8c56 0x18b63258030800b)) (q (w 0xc2324c6490061 0x195c02140318c9e 0x10e32c80428c97 0x4b2038c65d00e1) (w 0x1b34184412d8cf6 0x193e3a785ba8613 0x16ea32bc74d0b75 0x1d4c2dd46598ea2))) (q (q (w 0x197638e87008b77 0xc2233dc71d0e15 0x1b2c33843098e3a 0x1ae636586b88ce3) (w 0x1c12038c6cb00e1 0x1da435a46cb8eda 0x1b363b487068d6b 0x195a352c7690d49)) (q (w 0x1d9434746578eba 0x197e3b3865e8d1f 0x1902380c7670e75 0x1d5433246418eaa) (w 0x189e3aa86268ccb 0x18b2315c7410c55 0x1d04325462d8e82 0x10e38980428c97)))) (q (q (q (w 0x12321c6bd0c85 0x1af401840058d7a 0x7e007801e8063 0x7200dc00f0035) (w 0x15400f401d801e 0x6e02a801a803f 0x28f200ec0550039 0x5a426c46bd818e)) (q (w 0x14f40f685448e0b 0x1c2e11c86448e0f 0x3da389c50b0bc1 0x47420b471d8076) (w 0x25c40b411d8836 0x174013473b8fda 0x1d0609e80b0804f 0x1d362d285a70a79))) (q (q (w 0x12de25d804d096d 0xf842cc804b097d 0x1d3e4ac880e8977 0x1d3a3a8c13901ed) (w 0xf4c1fa474f94e6 0x2d609e80b48ea7 0x14f23aac50709f5 0x154429f475d8aa2)) (q (w 0x644281476583ae 0x86c10f81628ecf 0x1db604b84288ed3 0xd961b283690b65) (w 0xde251ec1d715d9 0x1502576c3d307ba 0x8f412d41c98392 0x1c2e157870a9613))))))) (q (q (q (q (q (q (w 0x2c962e589b30ead 0x131c4be84931145 0x2ca63528758964f 0x1c2a595c9611105) (w 0x20c4596c2c912ae 0x2cc618b8404965f 0x8e43524b338926 0x541e489ae966b)) (q (w 0x16ec498870a935f 0x151c2f64b378472 0x2cee352876e9673 0x1dbc5394b3d9376) (w 0x20345a0c6a5167f 0x1c125a1c239166e 0x9ec2ee4b458a96 0x3a43138676968f))) (q (q (w 0x3a25a4c425024e 0x8e459d4b2b9656 0x2d362e488649697 0x1bb25a7c69b0e15) (w 0x2cdc3ff4b51957a 0x2d5659a875896a7 0x2d664328b578b96 0x1425adcb57109d)) (q (w 0x11442ef47cb8f96 0x2d242324b5d84f6 0x15c2654b498d9a 0x142c2ed4b5f80b6) (w 0x20825b1c44b16c3 0x39c44f4b658586 0x2da613d85de96cf 0x23cc3854b6b889e)))) (q (q (q (w 0x2dbe2df826e96db 0xb5e16c82d71145 0x136444185490c8d 0x2dc6226837085b3) (w 0x20725b9c12708d1 0xf7c1a04b75953e 0x23ee2b088fa96ef 0x29a45bcc6390eed)) (q (w 0x12242034b7b8bfa 0x129a5bfc07f16fb 0x27941474b81823e 0x1b3a5c1c6b70e12) (w 0x6040d146d38da6 0x68e0b3824a8303 0x130a5c2c0ab04dd 0x2e262458b8787d2))) (q (q (w 0x110c20b4b8b9416 0x2e3e32886ce971b 0x130a5c8c3e50b69 0xabc1264b9387ca) (w 0x2e5e0bb8884972b 0x110c5ccc0ab0871 0x6450c4b9b87f2 0x1f343d388a2973b)) (q (w 0x2e8622085da973f 0x1cfe2a680310e7d 0x2d025d1cb3b0bf9 0x12245434ba58472) (w 0x2e1e2498b86974f 0x1dc45d4c69f0e15 0x24e649c870a9757 0x2eb624a84930c8d))))) (q (q (q (q (w 0x2cc25d7c39f0999 0xeec18e4b31891e 0x106420e844b1763 0x120a5d9c3fb0936) (w 0x46c01f88d90ea2 0x7e41fd8ae11766 0x2b8624d85f10bda 0x17ba5d9c3d91645)) (q (w 0x2abc23f4bb5911a 0x137a557c5f10bda 0x15a416c44df82d6 0x2ede040824c85b3) (w 0x131a5dcc239056a 0xbf25ddc495029e 0x14fa5dec2af0292 0x9325dfc4d3039a))) (q (q (w 0x1fc534897f92fe 0x2f0e222837a9783 0x173a5e2c45116c1 0x11145b04bc780fe) (w 0x2f261a484ca96c3 0x1ee43d9872b0f91 0x2f2e4bd84c28e57 0x2a8a187c30f0809)) (q (w 0xc3c3138bcd80f2 0x19544418a0b175a 0xc5c205430f8ca2 0x19444418a0b175a) (w 0x1d6448c830e979f 0x82c0cf430f8b96 0x1640d24205840a 0xcf421d4bd180aa)))) (q (q (q (w 0x2f560558bd3888e 0x29725ebc44916d1 0x1bd42034a5d957a 0x2f6e1138a0a97b3) (w 0x17f25e0c2af1781 0x13044e74bdd8ede 0x1fc00c8315150e 0x25b449086a10dbe)) (q (w 0x2eb44ff44c18d46 0x2f86283898297bf 0x265a5f1c31506a5 0xf3421149a99352) (w 0x2f9e03c840697cb 0x2fa61fe84491731 0x1092075c67901d5 0x25b40604beb80d6))) (q (q (w 0x40604bed8d46 0x286a060c009000e 0x90c1374bef80e6 0xf9c2654bf18156) (w 0x2fd62b0886c97e7 0x1eb25fbc0650849 0x18bc3c04bf98b96 0xf9c195835497f7)) (q (w 0x2ffe11c8bc097fb 0xad450a4c018592 0x5ac16c42b58472 0xd461e68350942b) (w 0x9b2601c111010d 0x5ac0d04c05831e 0x30260078013180f 0x131a605c1950a05)))))) (q (q (q (q (q (w 0x120a1d0c4cb0742 0x300c2414c0d8272 0x28562b38a14981f 0x1192608c6cd08d1) (w 0x134c2e14c1381c6 0x12f260bc243182b 0xb2450f4c1987ba 0x1ddc60ec6391837)) (q (w 0x304e2468c12983f 0x1254610c081080d 0x3036606847c9847 0x309650d8c0313bd) (w 0x29ca613c3590639 0x11144444c1f983e 0x2ea43618c1a9113 0x1c4e22887129753))) (q (q (w 0x30a602d80570991 0x15ac19686dd132d 0x218c5f488588dbb 0x1062615c81d0fe6) (w 0x1062616c3fb0936 0x5944604c2f8886 0xfe421f84169183 0x53c08584c69863)) (q (w 0x30d619384229867 0x21e261bc6410c91 0x300c20e4c398c36 0xc7261ec47f1877) (w 0x310620b8c3f875a 0x29da621c1791611 0xc343114c45890e 0x30161218c04988f)))) (q (q (q (w 0x109a624c0310dd5 0x2f42625c0150022 0x7e415f4bd182d6 0x30c3388702989b) (w 0x24045f6877c989f 0x1e004800712ba 0x232e2e588cb0499 0x1efa480c54709b1)) (q (w 0xd5e02d805506ae 0xd0a5f6c30b082d 0x314e21d8c5187ba 0x30c262ac57109f9) (w 0x8ec1264c578636 0x82412f4c5980ea 0x4d4057425f84ba 0x12cc2c6861298b7))) (q (q (w 0xe6e1cd831898bb 0x136262fc2e10545 0xb343284c618c6a 0x3182631c25d04be) (w 0x81c0e24c6582d6 0xa940f582aa840f 0x97445986a898cf 0x31a635286a89167)) (q (w 0x31ae03f86f50811 0xaec15e83bb007d 0x2b8424d85f10bda 0xfc1dd85ec98db) (w 0x31a412e4c6f9472 0x31ba639c2c318e3 0x2212637c2bb057a 0x13aa63ac3310666))))) (q (q (q (q (w 0x5b426c4a7b94f6 0x31e6099815298ef 0x27fa63dc3d90905 0x227a45bca9f116e) (w 0x178263ec3170622 0x142c1a04c7f8a2e 0x320e2c1860e9903 0x131a642c55f15dd)) (q (w 0x27d454f4c87933e 0x22f426f49f580fe 0x322613e85de89bf 0x1c6c2654c8b8892) (w 0x5ac260824e991b 0x23c647882fc8983 0x24a43a74c8f82a2 0x324e0b58a629923))) (q (q (w 0x14fa64ac2cf04b5 0xadc1254c9783aa 0xae417e4c9982da 0x10e264ec14f1937) (w 0x4242034c9f888e 0x4142034109821a 0x41e08482fd020e 0x10925dec2c71779)) (q (w 0xcbc3774ca1813a 0xb0407082a49947 0x1072652c5fd08ca 0x32a624d8ca787f6) (w 0x32ae062834f07d5 0x1302656c5670ca1 0x2ce426b44c180fe 0x1fc37a89fe9673)))) (q (q (q (w 0x2fc54a86688deb 0x189a54ac15100fe 0x14342f04caf8622 0x28461618a109963) (w 0x2eda195c32b0845 0x59c44f4bb78572 0x32d611082f29967 0x191a65bc6470cc5)) (q (w 0x12242634cb9970e 0x30de61b801a9977 0x23c2639c23718e5 0x1092478c2b9029e) (w 0x1e40384cbd8136 0x32fe0c5850080e3 0x77e15b81df0495 0x25620d1c2b70345))) (q (q (w 0x186c4c04cc18ee2 0x331619783ea9987 0x109a663c23f0d49 0x80417d4cc98c3e) (w 0x2ac14242018412 0x333611d86a49997 0x184a667c17304e9 0x16943084cd185c2)) (q (w 0x84c1184cd38c26 0x49609285fc99ab 0x335e1c785750a79 0x228a66cc6170c21) (w 0x121c59c4cdb85a6 0x6c19483529673 0xc3426d401b9142 0x337e2b085fa99bb)))))))) (q (q (q (q (q (q (q (w 0x183a670c9a70849 0x8e44e64ce38ae6 0x5a40cf4ce5855e 0x23413a4ce7844e) (w 0x33ae256843899d3 0x33b615b816d04a1 0x247e18a891f1411 0x183a677c5091325)) (q (w 0x185c4a14cf18c2e 0x133c2c38c9699e7 0x33d603f891e992f 0x192267bc097017d) (w 0x42426c862703ce 0xc4412782510476 0x1092084c40902d6 0x8142734cf9812a))) (q (q (w 0x7843234cfb82ee 0x33f65cb8883033e 0x33f267fc705113d 0x33f66598cff19f6) (w 0x23e419883890611 0xc5c188889c8613 0x133c2c185028713 0x24ce11b8932913b)) (q (w 0x35a67fc55f0a05 0x11340434d01889a 0x341620b841d1a07 0x1074683c11b010d) (w 0x47c08a82a69a13 0x2f7c31f801e854f 0x1fc0a88ced018a 0x342e029877b17bf)))) (q (q (q (w 0x209a686c3030845 0x2c2621c8551886 0x343e13682710276 0x101a688c2370ddd) (w 0x267e0408bbb133e 0x31ee1fd8c7b13bd 0x2ba689c19309f9 0x1a7447f8d15827a)) (q (w 0x34663dc80509a2f 0x136a68dc18b09f9 0xaf41444d1d8c6a 0x2caa68fc5f10bda) (w 0x11a423081290206 0x4a41068b028207 0x11942fe8bcb0986 0x243c38d8317062a))) (q (q (w 0x1d844ba892f0d9a 0x2c0e2e387590eae 0x4a4033820d1109 0x118423285fd0796) (w 0x13445f041298d9a 0xef408f803e9657 0xfe422084169a43 0x349633d87749a47)) (q (w 0xcda693c9a50845 0xf362fc8423079a 0x1772694c1d70a85 0x34b62898d2b84f2) (w 0x1f04697c5150fad 0x5f2698c999065e 0x31d2699c0430d02 0x2442fe8975041a))))) (q (q (q (q (w 0x1dec2118425012a 0x2694487879700a6 0x1f2a69ac5c70eae 0x194a69bc48908fa) (w 0x34e601b84230642 0x187269dc3eb0995 0xcbc3e08a6f0a2a 0x10840b587b71a4e)) (q (w 0x2fb426d84e10bee 0x2342078d0097db 0x27cc21286530f82 0x103e02f805d0846) (w 0x157c1858a2f0fad 0x18421489750ca6 0x26943ac897300c6 0x1ee2214c5c70eae))) (q (q (w 0x1edc13b8d311192 0xc2c53784db02d6 0xcbc19986530f82 0x23406e8d270662) (w 0x34e42078bed0852 0x1dec2e28d350f66 0x138402f805d00a6 0x26943ac89730842)) (q (w 0x103e07f85c70eae 0xde4214c325112d 0x1f5a329c06300ba 0x1f3c3298a2f8a0e) (w 0x1fc57b4653881e 0x17c02e840900e6 0x1f143ac83151232 0x3fc18e84170b8e)))) (q (q (q (w 0x194c3e080370b7a 0x2af257bca9d011a 0x8ec127425584aa 0x1edc313816b00ca) (w 0x9543dc8503031a 0x108c32a8325064e 0x1e5c029877b0656 0x8342af812b12ee)) (q (w 0x2a744d285fd0bf2 0x194c3ac8af70f82 0x1f3c2e38757121e 0x2c4c06b4255881e) (w 0x9340b28073036a 0x18402f805d1266 0x22643ac8977046e 0x1bea207c5c90eae))) (q (q (w 0x2a3c3e4465392e6 0x1cc0624af7881a 0x2fb64d289f29627 0x151c3e484d70e3e) (w 0x1f1418a85ed081a 0x1f3c3e0831d082e 0xdc3eb89810a22 0x34c62ed80c70b7a)) (q (w 0x151c26b89450e3d 0x1f7c06385ed15f6 0x105c3e283151a62 0xdc28887c1063a) (w 0x1f5c2ed80c70b7a 0x2bee3648600928b 0x962698cae70f6d 0x2be44a24d3d82a2)))))) (q (q (q (q (q (w 0x16f42258a80928b 0x1f7c2af8a5e9503 0x22bc47a8adb1516 0x1f5c4a284cf0a0a) (w 0x186c2068a5a94bf 0x18c03080470092 0x16e252dca5f0fae 0x18c03085330c36)) (q (w 0x153c2d945338fae 0x18452d85331517 0x2a2a299c7d700c6 0x321452dc06300c2) (w 0x14cc3e48a8f065e 0x297c3e787d7128a 0x31c2ce85ec8a67 0x1f5c29989450ba6))) (q (q (w 0x174c03180611522 0x14ce3eb8533128a 0x1f3c3eb840d1449 0x1c7c48787d314be) (w 0x22bc54788eb0f92 0x14ce3eb89450a66 0x1f0422285111259 0x1f5c4a287c50a66)) (q (w 0x134c208453394be 0xdc2998a81125b 0x2ad2299c945018e 0x25162e3875912e6) (w 0xfaa512c6e907d5 0x24b420b4a5f9892 0x24b607f85bd083a 0xd12540c3f70fad)))) (q (q (q (w 0x34d43ef4a8b9862 0x1ecc26787cf1502 0xc7421f87c9089a 0x14cc3ed8037125a) (w 0x233646684da9503 0x2a044578a918b8e 0x24b418585330fb6 0x2be62a389fa9503)) (q (w 0x9543ef87d714ce 0xc2c29987db01fe 0x2ad2624ca81125a 0x1edc485892d0616) (w 0x14cc3ed87d70a2a 0x34d601b892d063a 0x1f7c2af86170b6d 0x18c0308a5509ca))) (q (q (w 0xcf43e783250c4a 0x2a04031805d06f2 0x1f6c01b892d063a 0x1f2469a87d70a66) (w 0x189626987d31892 0x24b626c84d3115d 0x2a062e3875912e6 0xc22624c5330fb6)) (q (w 0x282c31386e10912 0xea404080790c92 0x79429184050812 0x14c3bd88af09aa) (w 0x1d6448c87610f2e 0x1f142e38757134a 0x135629987db0c4a 0xb0469ac1e105f5))))) (q (q (q (q (w 0x1e431382750c92 0xc5c18887b90102 0x1354548893304a2 0x16fc3cb80530ef6) (w 0x1d8c31c875912ee 0x1f6c31287c50b8e 0x151c2fa82ad0a66 0x1f240ae8c4901fe)) (q (w 0x3126046842489ab 0x18c02e837309aa 0x1d5c4d280370642 0x1f6c31287c90b8e) (w 0x12427083450a66 0x13544f987c089ab 0x1f242e38757134a 0x261226ac5330fb6))) (q (q (w 0xdc26983931a6e 0x16f402380450092 0x14cc3ed86250f8a 0x1eda69bc7b301fe) (w 0x2e643dc81791a5e 0x124270834306f6 0x13ac01b832100ba 0x18c2e3875f118a)) (q (w 0x16f421b83250c4a 0x34dc29987db09aa 0x1f2c03b8b7c9a5f 0x1f7c3db84ab02d2) (w 0x1f4c2ae85610a2a 0xd4024803709a6 0x246426a8047008a 0x136426b8311062e)))) (q (q (q (w 0x171c3ac89730a8e 0x14cc3ed86250f8a 0x35c3128a9882d3 0xdec02f81690f66) (w 0x139469784d5086a 0x18c02e8373064a 0x1d7c46280370642 0x14cc3ed86250b8e)) (q (w 0xcc04480d682d3 0x2df6312805f00ba 0xbf416082750505 0xab429985bf02a2) (w 0x5944994d378f66 0x1ee40bc87b70362 0xab45be8d3704e2 0x13ac0b981690bea))) (q (q (w 0x1741b98325086a 0x3fc2df806300c2 0x34bc26a80370642 0x1d8c31c875f118a) (w 0x14cc3ed86250b8e 0x246444987b282d3 0x18943e285c70eb2 0x1f7a0d8c5330fb6)) (q (w 0x103c28c82cf14ce 0x5ac11b87b704ba 0xab40d880ab0f72 0x10ec2a3808d0bea) (w 0xd0c47589fd062a 0x25cc44c81690f82 0x1242e387590eae 0x18943e280ff0b7a))))))) (q (q (q (q (q (q (w 0x135429987db09c2 0x794291873e82d3 0x23ac4fe8b87115e 0x1d644b980530ef6) (w 0x5a42e387610e36 0x14cc3ed86250f8a 0xb4c0f08b268363 0xab417e830105a2)) (q (w 0x14c3bd85470bea 0x5443b186390f2e 0x6c43e084470f66 0x243c3b0871b1776) (w 0x18943e285c70eae 0x1f6c0b484d501fe 0x1d644b9892d0a66 0x14cc3ed81690b8e))) (q (q (w 0x1f6c54081688363 0x299c3eb41698a66 0x6c43ef81690a8e 0x13443e7416981fe) (w 0x15b42fd416982d2 0xb4c44141b185a2 0x103e3cb805305a2 0x13564d2890f12a5)) (q (w 0xbcc299c1590555 0x1842bc8ad88c4b 0x5cc4b1492d80c6 0x2a06095842492a7) (w 0xe4431b4ad98bfa 0x2c9e024803707f6 0x1c8a5bec2370499 0x269c6604d2f82d2)))) (q (q (q (w 0x26dc3dc4cc1953e 0x9f456487b29a6f 0x5cc0da81b902ca 0x18402e823712c6) (w 0x6e2564c6ab0d3e 0x22ec0b987b304fa 0x18402e823712c6 0x6d44608a1a9a7f)) (q (w 0x34fc0b987c50f92 0x17411b89631592 0x1aac34f80c700c2 0x144c3dc82cf0ee2) (w 0x153c2f648c18fae 0xb3c46085fa9593 0x24a469b48c18f72 0x23064608d378fb6))) (q (q (w 0x2a1269fc9590f71 0x157c33a87db0a26 0x18c03087d71182 0x230656d87d68ceb) (w 0x256c2e487db0abe 0x1a9a542cd3f0ee2 0x1f3a353c7d70c36 0x17243ed86a7150a)) (q (w 0x2a1669f877112b6 0x16e445785471245 0x141430d8cc30ae2 0x1f5c031806115b6) (w 0x2a143dc82cf1247 0x330e670877095b7 0x5e4397c72f09cd 0x2b6c69b4ce1859e))))) (q (q (q (q (w 0x1edc5428ce10f9e 0x1ef233ac7b90cea 0x1f6a542c2411686 0x1dc44ad85c91246) (w 0x32ec3e249238bf6 0x1241fe83f90f96 0x1ef2023c047008a 0x18e40238d2f1836)) (q (w 0x17ec3ba87770e36 0x94c210872b02a2 0x1f2e48987db0cea 0x2442498cfd1a15) (w 0x11443d98aad19f2 0x10042128bbb1a72 0x1f043cb80530ef6 0xc2c55a87b692b7))) (q (q (w 0x112c53783730a2e 0x18c02e895b0f8a 0xcc43e087c90f9e 0x27cc27283250666) (w 0x1a7c4d38ac10e36 0x18d4378866d0d0e 0x1f2430087710eea 0x1f3c48987db0f96)) (q (w 0x9ec05847cb9246 0xaac0ac826d04ea 0x90402283fb1542 0x9040b485c31227) (w 0xfe469749238cea 0x248e33a892312b7 0x1f243958151008d 0x1cae0b88162808f)))) (q (q (q (w 0x2ab403f84930211 0x9ec13c87b30f6e 0x11c212808d04de 0x1bc434f89a70e36) (w 0x17e43b887750c6a 0x1dec49187c50b86 0x94c0b4879700a6 0x1ef433a82410582)) (q (w 0x11e56f87cb0592 0x16cc52d854704c5 0x98e3ed806300c2 0xb64211814f1791) (w 0x159c54884d90a96 0x14c3bd87d3115e 0x1d644b980470f2e 0x1d8438d8757134a))) (q (q (w 0x1f2e16982550b8e 0x1ef43e58b270b85 0x243c0b48a730bfa 0x11c2af85c70eae) (w 0x141c54287c108a6 0x157c2fb82630a12 0x9542108675008e 0x17f2131c7d70fb6)) (q (w 0x5ac10247cb85a6 0x14fa102c5090f6e 0x25cc475492383ae 0x2a165f087d694df) (w 0x29be0b48a6f0f82 0x11c2af81691509 0xd461f38350950b 0x194450581e513f9)))))) (q (w 0x1f0418a8b8706a2 0x1dec5dd8a6f150a 0x1d644b9879700a6 0x1d8438d875f0dbe) (w 0xb4c023855f0b8e 0x6a3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(2,1842008532686258180),(3,83570937184261),(13,529533866631618603777338870830193770020868),(14,145140366901257),(15,145140367032329),(19,13423149193),(20,15089787958356128956422),(24,15089778950057228369924),(33,14942214005766452543494),(35,9731825774),(56,15975263201290333896723),(59,43826697249832696723742741),(62,9187532510326904512532),(65,10182981046451145187346),(79,10256632915856673923090),(80,10256777031044749778962),(81,10256777044239291973655),(82,10256777044239291965458),(90,1004420376862851223),(93,1724912746170343449),(96,18790686725),(99,16711917713),(117,14757800599428658323474),(127,1810577),(129,57490956710112557385831415436753895430),(131,1531399800871174173),(132,59157542594290754589714374240499712004),(142,972894631594852509),(146,210015244001311),(148,567654461237064956950974956052653791035396),(150,15347970310097510547478),(163,193519415451673),(169,10805821596),(180,1859729),(190,1324087980348211239),(191,10847144912193109426215),(192,732949363068065809792615391240),(209,169328146489385),(212,65289669010055928265121957),(216,210015244574767),(228,8781713157803979694253),(238,163831125254187),(239,1441321209710395437),(241,175924880646176),(255,131953275011240),(256,175925887361063),(258,89469403031591803434164271),(259,1342104577746755623),(276,1369121227842879528),(279,97318457409704),(280,131953275027628),(281,131955422773452),(298,972857242628857943),(300,25703448608),(303,1396146124410445846),(304,140754602025023),(305,1117019710912716887),(324,132507057225872),(339,995399983804268701),(346,169328750338073),(363,21103076649220553042591711637287256068),(364,3969705527226055608408041352943449498923876356),(374,139650796044470),(375,1121514519010992287),(379,968391031162069145),(388,71286788675123028818757063658512613443),(391,20106297634195713368549610292370259972),(396,11953868503918762827842),(405,188022327468105),(410,12027664488512367419458),(411,12027736546106405347394),(424,571993283262777778376140120110),(427,180333329285137),(434,72846562344929316084162736),(452,210470662014088171226866434052),(461,11953868503369007013954),(462,896368328881499156793367478314),(464,23622950944),(486,945889565199456730109604069442),(501,1513254010252525640),(504,114912791199944),(505,131955422757064),(506,131955422773448),(507,140203907702929),(518,140204444623063),(519,1765490777045712959),(520,128657424294033),(532,13355655255),(565,2892119),(603,139652943790294),(605,9372026984762097524950),(608,382846103856685081),(618,227057674674255),(623,233653469216809),(628,2924855),(631,855786745819873430),(665,855786745484337306),(668,69521204589670402503540886),(680,1085497818096042128),(681,3416427),(724,9445854489602069692568),(733,3538994),(743,1531274456545697812),(753,1153058407294771353),(757,103916332523676),(767,210015244632123),(783,2810167),(784,1153058409979502793),(785,1769950938648330244),(786,628930063954456742795341447322),(787,1787965337157812228),(788,27717001271),(789,1805979735667294212),(790,14794631044877875544068),(791,8120623109),(792,17180762173),(793,169328817659940),(794,3449189),(795,130857655943355),(796,3547457),(797,170434436251703),(800,3252489),(801,3350793),(802,169328817618985),(803,14499483139698522718212),(804,14610163604140780027908),(805,14794640053176776130566),(806,14942204997467551956996),(807,3473458),(808,14351918195407746891782),(809,2924887),(810,14610172612439680614406),(811,3448882),(812,3506226),(813,1612349146651091017),(814,3514711),(815,3219733),(818,3252503),(822,3449113),(823,3547447),(824,3547417),(825,3186971),(826,12215001215),(829,3514715),(830,66527836299302),(831,3252519),(835,3449129),(836,188421),(838,3547433),(839,3186987),(846,1040453574143418569),(847,3449141),(850,3416114),(851,1121476030332002407),(853,3449143),(856,3449161),(857,8523817015),(858,3416379),(860,3547451),(862,136905372827793),(868,210560637960224),(869,3383643),(870,3416411),(873,2679109),(875,3252551),(878,69825901224009),(879,3481929),(880,3187019),(887,5839044658),(888,3449173),(890,414377898989207577),(892,1085497815008977040),(894,140204444598494),(896,3219821),(898,195720317870121),(899,1071985919098699949),(901,20670013481),(905,1121523314298650777),(909,3514721),(910,112712425390235),(912,169334790389810),(913,124258908332215),(914,1153061708514156719),(917,8338730056619799150758),(919,572017632728301606),(920,15168323635),(921,65289410679062857581273236),(923,3481963),(925,8043600154838470156311),(927,32947139636540034250833924),(928,122609909039255),(931,999919528296767686),(932,103916332368027),(933,1396148323769270310),(934,9482711950605160300746),(935,210019204644991),(936,122608030023835),(937,131956362322120),(938,8892402627248079315142),(941,7248314418),(942,72846562340430664325890192),(946,72846562340430663319257232),(947,1071983720075411631),(948,1076484567702298788),(949,136904835915921),(950,1540278906014588953),(956,23690469486),(964,170428262178854),(997,25636626463),(1086,7969961829224420925593),(1087,1044962122311188649),(1088,991282),(1089,14462598659850004201478),(1090,193138595101778536932424335364),(1091,2089281327771555914135819929124868),(1092,9187519002281500098761),(1093,9408897944465281007823),(1094,130307899752592),(1095,12433456811741953523718),(1096,3375225),(1097,186922681532441),(1098,495455339551440964),(1099,8120885318),(1100,3383607),(1101,3088695),(1102,1148547113099509926),(1103,188186834870841032338734891012),(1104,1751936540138848260),(1105,1582216129875072045039775274549252),(1106,1017911383730470949),(1107,140204444467390),(1108,71939757254702510428618896),(1109,1067482316988178576),(1110,121510733119632),(1111,128657424261157),(1112,129208120131762),(1113,2287666511357552017428),(1114,1148540515224240272),(1115,414379000178597913),(1116,11437445230550093021225),(1117,11437373172956055093273),(1118,3481957),(1119,59379332751410),(1120,136905171460241),(1121,1148548761293119647),(1122,3481959),(1123,2941239),(1124,2089303614319446410256819423412228),(1125,66524480421908),(1126,25300598820),(1127,140203907727582),(1128,140203907596495),(1129,50583239729188),(1130,7010609527555657932954),(1131,8191345281054270775475),(1132,17181548747),(1133,855786745484402842),(1134,1067464723593920656),(1135,1148554810352320734),(1136,1076469725167599760),(1137,136904701427881),(1138,1582161660512826952449269436645382),(1139,9408915964909761839248),(1140,1121518367436087446),(1141,195718774595620),(1142,3383655),(1143,3800344561397405089812),(1144,8120680477),(1145,2531449),(1146,1148550411701772433),(1147,968391031363518614),(1148,188023401275471),(1149,69826169856050),(1150,3137879),(1151,1040449725718405270),(1152,23892697124),(1153,20670013445),(1154,3383611),(1155,27984953380),(1156,9408825884121859932310),(1157,2924665),(1158,66527836299334),(1159,3383679),(1160,25301082174),(1161,616558824954732098948410302609),(1162,2924853),(1163,20737196068),(1164,3416405),(1165,999917878962200774),(1166,2924885),(1167,46734143463444),(1168,3514709),(1169,1071986469458690235),(1170,66526158290964),(1171,1391646373677776938),(1172,3137657),(1173,3407993),(1174,9445881520549642690705),(1175,66526628192324),(1176,3547445),(1177,66524480462884),(1178,8080642293666678038678),(1179,495452589698654258),(1180,20871340073),(1181,50583239688228),(1182,22817710085),(1183,1121523864994226360),(1184,3137845),(1185,1153061708514517182),(1186,8120729641),(1187,1058466323385409690),(1188,130306155331784),(1189,2531378),(1190,3481897),(1191,27717525631),(1192,27717001278),(1193,170435509993527),(1194,8523817022),(1195,20737679422),(1196,25636626487),(1197,968391030423871633),(1198,8053252101),(1199,2629943),(1200,3219739),(1201,170428463505446),(1202,170432825581606),(1203,8117540287063797637321),(1204,1148554810352271576),(1205,127558852591799),(1206,3514649),(1207,4058770141606545268804),(1208,2916357),(1209,3416421),(1210,8523817070),(1211,3416373),(1212,2302073),(1213,210015244394575),(1214,1720568580225490976),(1215,176475643199508),(1216,1153058409979633880),(1217,8781695141208057897161),(1218,8120926233),(1219,927846537807249552),(1220,1153061707843354831),(1221,1153061707843297487),(1222,1607807609510068232),(1223,1148521271623344282),(1224,169337474662436),(1225,8781695141208057634985),(1226,1121523864993988761),(1227,210015244574799),(1228,66527366266918),(1229,153933305774088),(1230,127006345191574),(1231,6174711837),(1232,169328817692708),(1233,4685752240441661882376),(1234,3383639),(1235,3449175),(1236,572013783364001862),(1237,69824827408446),(1238,572013783363952702),(1239,30830375736082310650544132),(1240,2531625),(1241,27717001275),(1242,140203706269759),(1243,210015244632119),(1244,23624130592),(1245,210015244214327),(1246,1396207697866973234),(1247,1040432681274720406),(1248,828762948696875158),(1249,25637544063),(1250,8892402627248079315110),(1251,8781695141208057831625),(1252,9445818460806728736944),(1253,8191340772507713487006),(1254,59377654841385),(1255,10330505466592283009044),(1256,77380144830941916288123055),(1257,14832795845),(1258,140752119775435),(1259,1071984270166999215),(1260,132506722295983),(1261,70126220762173494508462216),(1262,1153054010053722256),(1263,999920078253891738),(1264,14228742341),(1265,20737523748),(1266,7017978669840536462358482102829060),(1267,274854729019061305799199555590),(1268,196269000269892),(1269,13758865594),(1270,59379802611785),(1271,1387155418501234713),(1272,2547993),(1273,188023401275465),(1274,3210116307782828703769),(1275,846779546229620799),(1276,1751936542353440772),(1277,8121057348),(1278,195720318197833),(1279,186923151433753),(1280,1071986469458731210),(1281,1603391428238344277),(1282,25234964625),(1283,8892393620597372223599),(1284,195718774595625),(1285,14315015698961427202052),(1286,153937332346902),(1287,17249067153),(1288,175925820317728),(1289,20670013476),(1290,484583194241461855984767061255241351610372),(1291,1153061706769293471),(1292,153933305790472),(1293,1121517267924459668),(1294,170428463505430),(1295,175926021677081),(1296,96723474268936069720817689),(1297,210015244607591),(1298,1765455589385273416),(1299,170430141227039),(1300,69827109412967),(1301,140204444582108),(1302,170427993604118),(1303,128108608430225),(1304,1582216129875072058551673668288516),(1305,153933574250518),(1306,175925887369241),(1307,4685968424769788723238),(1308,121510330466448),(1309,69520613784884556629164073),(1310,71939757254703061325463696),(1311,136905372786872),(1312,14832050201),(1313,195720251088973),(1314,1612345296145539113),(1315,1396148323769270294),(1316,11437373171306787651609),(1317,1477228511432826888),(1318,1612358492768493606),(1319,136904835408017),(1320,169337475473444),(1321,1396149973305188374),(1322,1612358492768493638),(1323,421967250557172199599835663569578553819140),(1324,66526292525078),(1325,1085498367852478609),(1326,7248166948),(1327,200569863221943472370722406404),(1328,1071983720075411639),(1329,8121057316),(1330,66524480307220),(1331,140203907711196),(1332,175926021685273),(1333,1441221703773937689),(1334,140203907711164),(1336,66526628192329),(1337,25636626491),(1338,1148540514955804816),(1339,15839494205),(1340,9187302805307043135638),(1341,188573156950054),(1342,66526158331940),(1343,8818439988574923710608),(1344,188022327336991),(1345,25637150847),(1347,186923151433801),(1348,8560226109437798056007),(1349,69521352154613593566404804),(1350,463921344993206345),(1351,9187564044874977255511),(1352,8120729636),(1353,9187383865151929393302),(1354,47834460266518),(1355,1414164371814629402),(1356,14228299921),(1357,572004985123258393),(1358,8120885270),(1359,188022327271449),(1361,66526628192276),(1362,12483739699),(1363,3088727),(1364,210562651430980),(1365,23623073817),(1366,6174711833),(1367,9445732885817544294544),(1368,70730351792736862132076698),(1369,50583373799449),(1370,23891312681),(1371,169328817545236),(1372,47832715681817),(1373,140203907670238),(1374,3383346),(1375,382846104527847465),(1376,3449191),(1377,3137895),(1378,3137847),(1379,1612349146650828841),(1380,140753663516892),(1381,9408767324130752315536),(1382,1121523315238314129),(1383,2941269),(1384,23892697156),(1385,229254349103177),(1386,28186763374),(1387,24093122670),(1388,1720563082667417631),(1390,50583239729193),(1392,9445854482457324634256),(1393,130857723322570),(1394,131957302050973),(1395,23891640361),(1396,8523251547150365376681),(1397,1022421581568557210),(1398,8560293671679284551816),(1399,60480052453446),(1400,60480052453449),(1401,855786745484230699),(1402,828762948696850495),(1403,9408961006405942976657),(1404,15905792068),(1405,572017629976821792),(1406,124259512541362),(1407,1148548761561784510),(1408,1058450378654703794),(1409,38387859299211513209946118),(1410,1148547113099706558),(1411,7822104082230603603991),(1412,1396149973305188390),(1413,104466222637223),(1414,14228349077),(1415,8670825501939333480623),(1416,1396146124410462255),(1417,1261089811427696648),(1418,8670825501939333480621),(1419,1062978720179642575),(1420,9445818463007429746864),(1421,9445818460807802511536),(1422,8781690634858913194150),(1423,8707921672962852905130),(1424,8523251548799699968169),(1425,128656686538949),(1426,8523817019),(1428,3088434),(1429,1085498367583903945),(1430,8523309097),(1431,1116994970693074985),(1432,186923084324941),(1433,22817710157),(1434,3416123),(1435,483369),(1436,195730250375236),(1437,3137586),(1438,69822948237362),(1439,27918327867),(1440,8523309106),(1441,17047027771),(1442,195720250761257),(1443,1153058409375260825),(1444,567647814387152177130150909221282089320452),(1445,3137595),(1446,206724830806106),(1447,27649335337),(1448,2793522),(1449,116559507521595),(1450,3088443),(1451,991291),(1452,136354072313915),(1453,136353669611579),(1454,1153058407294886041),(1455,2883601),(1456,1153058409308414153),(1457,1153058409308397769),(1458,1144014369366466619),(1459,15121510078609214046182131489285652484),(1460,1153058408301519001),(1461,1153058408100192409),(1462,8120655913),(1463,1022421581367271574),(1464,70125556787483129102762137),(1465,1558295503815565335),(1466,1540363026170568729),(1467,131406002454727),(1468,3137857),(1469,69823149604889),(1470,169328817659924),(1471,186923084324889),(1472,995415378645057725),(1473,571692156717827249231937126173444837261316),(1474,7932955736791659724953),(1475,193519751372873),(1476,193520154026057),(1477,960747859315217389068165971972),(1478,8117535783464170193049),(1479,11990734953972924284934),(1480,9445818464107209556049),(1481,23624032348),(1482,169328750510100),(1483,17115392637100354808231985657279463428),(1484,8191327264458147291289),(1485,999917329071923353),(1486,1261048030589820950),(1487,4665206772184756009858194104090628),(1488,1153058409375523029),(1489,8523333682),(1490,1040443),(1491,186923084324937),(1492,69822948122649),(1493,25703178281),(1494,14499559723433250127876),(1495,1585317651537240096),(1496,15906439365),(1497,128657827389637),(1498,1153050709840855184),(1499,169330495340573),(1500,169330495414301),(1501,23623016477),(1502,21475319839),(1503,130857723322541),(1504,382840057146785817),(1505,75264192528649149941842056),(1506,1153058409308299417),(1507,1531274456545697817),(1509,1720568580225597519),(1510,66526628192275),(1511,462798143642073377909074563627525817286660),(1512,19864559633),(1513,8523364151435908554902),(1514,8523364151435908800665),(1515,1153058408234410137),(1516,414377898989207572),(1517,117268608628417157407047684),(1518,27918327870),(1519,6896781920933711382189141232058372),(1520,8892402627248079429833),(1521,1477227411921223688),(1522,188023938146383),(1523,186923151433747),(1524,9187478468235586101401),(1525,188022327042067),(1526,227056064061513),(1527,1121517267924459541),(1528,968378385838825625),(1529,193519348686880),(1530,9150620958301275152491),(1531,188022326992915),(1532,25234964487),(1533,12214804485),(1534,1477228511835529224),(1535,46733405413401),(1536,69824693100569),(1537,10403119253),(1538,104465954169007),(1539,162730472685576),(1540,19864559623),(1541,8781690634857772146863),(1542,990912328639266975),(1543,8117553796212875002005),(1544,229254281904154),(1545,190221618995229),(1546,15772303538),(1547,15772303543),(1548,1144036915529965726),(1549,175930383753241),(1550,238052790722585),(1551,8523309081),(1552,186923151433757),(1553,22817710109),(1554,75263823616291722141278360),(1555,128106796474565),(1556,23623073809),(1557,75264487708014647781539864),(1558,120411020501140),(1559,8117535783464169840788),(1560,990910129817329860),(1561,23622557717),(1562,188022327418947),(1563,188180185631259202587132502020),(1564,141304291860606),(1565,8117526774614708150424),(1566,67103500542409781875867800),(1567,13624737989),(1568,8117540287063797620936),(1569,767592345487607791976542822441),(1570,15838453821),(1571,14499469642642864783364),(1572,22952468567),(1573,22951944199),(1574,130304812990620),(1575,1544752266052026376),(1576,126458804109511),(1577,69521462848593783112138902),(1578,8892389116999288766630),(1579,990910129817362633),(1580,169328817414163),(1581,100065961246871),(1582,1148544913002586302),(1583,9408686257138436554922),(1584,28253716516),(1585,963211045192985788600021024774),(1586,28253716521),(1587,855786745484386458),(1588,2547762),(1589,382843355748778009),(1590,9445854482457324724368),(1591,9445692340774500786320),(1592,34088551858198),(1593,3959873558),(1594,2089303612203088243566733959413764),(1595,23891640365),(1596,14966595740),(1597,990912328840634522),(1598,210470662272342588258800156676),(1599,1121515067961442473),(1600,9187528014428490023111),(1601,1153061708111863998),(1602,131398552444998),(1603,22884876320),(1604,1153058408301404313),(1605,1153058408234295449),(1606,28790358048),(1607,66524614721561),(1608,102266796236921),(1609,8121057321),(1610,1396185707164614694),(1611,1062978720179380399),(1612,20669939757),(1613,175926021455901),(1614,21475344413),(1615,8191322758109136625814),(1616,188022327271455),(1617,56630687899698),(1618,945890769034245238156711133275),(1619,990912328840544404),(1620,120410819035284),(1621,6815582897732586956983466398523412),(1622,963155738054457713162245505030),(1623,14647097638428069642244),(1624,1121523315305283753),(1625,1541626550355567458638367574507524),(1626,1144045709810909342),(1627,10293625490892744949764),(1628,973127259486710262932642594820),(1630,188022327271443),(1631,8781695141206178521257),(1632,69824827285529),(1633,25703407638),(1634,101553569268765737880223815),(1635,27984846867),(1636,170979897163798),(1637,9150553436196930125975),(1638,3416083),(1639,855784546460942375),(1640,1148548761762881719),(1641,1148550411768807614),(1642,131954214576300),(1643,8892393622247847977167),(1644,140203907596478),(1645,21103076649220552562976365720838914052),(1646,195717969240100),(1647,1720444883825385534),(1648,572017632728244265),(1649,1153061708514549950),(1650,7248240681),(1651,162730741145638),(1652,855784546461073431),(1653,8080646800015889784982),(1654,20669898772),(1655,8892402627248079167657),(1656,140203907727550),(1657,140203907670206),(1658,46734143463449),(1659,10330568524683647590420),(1660,188022327074841),(1661,13209201878893743906852),(1662,267919925828286292564210884132610034374600720658776068),(1663,1040455772025438319),(1664,64382716206256697879199880),(1665,977398230617915541),(1666,8117526774615044030620),(1667,12684820629),(1668,8117526774614708428952),(1670,188022327386179),(1671,7896035226496384942232),(1672,5839044663),(1673,1071984270166999223),(1674,122607761555607),(1675,8523364153085176234136),(1676,927841590474686518),(1677,8781695141208057569449),(1678,28253388836),(1679,1153054010523476112),(1680,1067474620406661264),(1681,1121517267924459716),(1682,3137883),(1683,27716673606),(1684,1062978719843958971),(1685,1153058409375260841),(1686,1153058409979240617),(1687,115461271773329),(1688,195724345221228),(1689,193134968324364740586985619462),(1690,1441211808303513645),(1693,12988021080252375171104),(1694,25703448601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108816,get4 s2108816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef41a8895b0f89 0x1f243ed86750592 0x1d5c48785fd04c6 0x296a131c7db0b8e) (w 0x15a43eb87d3040a 0x171c3af894d04c6 0x8163ed80470abe 0x9441d382b90e7d)) (q (w 0x1edc0b58c9309b6 0x374039827719da 0x174029877b01ae 0x1d644bb897300be) (w 0x2eec65c42638b8e 0x27f44aa81e5081e 0x110c3e087c514fa 0x15ac029877b088e))) (q (q (w 0x1c6c3ac8973008e 0x8143e785c70ec2 0x19d405582630fb6 0x8143e785610fb6) (w 0xe8c2664263808e 0x79c18043518752 0x1f2c32841e183c2 0x7842a68739081f)) (q (w 0x15843cb805306a2 0x243c023856d0ad6 0x5443b186390eae 0x1d8438d82630f66) (w 0x1f6c10287cf0b8e 0x1d5c48787ca8ceb 0x32aa4adc7db0b8e 0x223c0a884cb1866)))) (q (q (q (w 0x15ac3cb805312b6 0x1c6c4b680470ada 0x135c13187b30ec2 0x171c3ac89730cea) (w 0x223e10287cf0fb6 0x1dec447840f1415 0x15b42b5879700a6 0x78c3ab890f008e)) (q (w 0x1d644b9867509b2 0x18e413187b302a2 0x8143e785c70ec6 0xe945d741e38fb6) (w 0x54433a84d703c6 0x1d644b982630f66 0x1f6c2e387610e36 0x124c18b892e83c7))) (q (q (w 0xcbc3e0844d0f8a 0xe840a887b30846 0x1d8438d8757134a 0x339c3db42638b8e) (w 0x138c19787c10a2a 0x5243288a0b0846 0x1e5c029877b029e 0x1bac6628422881f)) (q (w 0x1f2c3cb80530052 0x98c20784cb121e 0x25343ab89a504aa 0x15843e98a5b0ebe) (w 0x15ac2b687d70abe 0x171c3b0871b008e 0x1f243ed82050f9e 0x1a9c02341e383c6))))) (q (q (q (q (w 0x23043e7420583c6 0x11c2af81e3040a 0x78e11b88ba808f 0x1072102c97309ad) (w 0x23fc3e442558822 0x2712131c08d012e 0x18542ed440f8af2 0x1f7c225850b0ceb)) (q (w 0x1a9437d46a7808e 0x230620787d6911f 0x11c3ef816902e6 0x11c46087de91ff) (w 0xb0451048c182d2 0x2c41fe8d2e92b7 0x1ef415682a501f2 0x1140198a1f05fa))) (q (q (w 0x1f7c4ad81510172 0x5b426d49c5808e 0x132c1d0834f0c92 0x5fc33f80530ef6) (w 0x30c51989c50412 0x18e44ad8275011a 0x1d8c4b9896d0e36 0x5442e887590ec2)) (q (w 0x1f04129817309c2 0x90c02387df11fe 0x90438587bc82ff 0x1f5c30b85f08413) (w 0x9d416082fd055a 0x18e4061808d0412 0x1d843b1897712da 0x3fc0a885d10eb2)))) (q (q (q (w 0x6402387df02e6 0x5fe47f87c102fe 0x5cc0b4876b09f9 0x1f5a0bfc17f0fb6) (w 0x1f7c0bf82098af2 0x8243ef417f808e 0x108c3e44209808e 0x23c442476b87f2)) (q (w 0x1e5c029877b0126 0xd4c1f3830d1432 0x1d8436f896d06aa 0x5d400c85cd0ebe) (w 0x142428287b70fb6 0x140c27e83250fae 0x1f040b981690412 0x23e0bf87b911fe))) (q (q (w 0x22ba0bac6191259 0x2534603417f9162 0x6404785cd0ebe 0x3fc0bf84168413) (w 0x1ef625c860c82ff 0x1240bf83f907f6 0x5fe02387df008a 0x16dc28482090f6d)) (q (w 0x1f6c2bc806300c2 0x185c02387df02ea 0x1d82104c0470fbe 0x1f5a47fc5d1191a) (w 0x95420b42098412 0x82435387c084ab 0x22641318a2c8d4f 0x23c3dc85d10eae)))))) (q (q (q (q (q (w 0x1a9c3ed82090f82 0x15e428385b2811f 0x18426c87d70a8e 0x5ac02387df00c6) (w 0x6343db82639216 0x1a9c3ed808f1182 0x1f02047c2090f82 0xdea131c20904c6)) (q (w 0x1f2403e86a78642 0x17401b8acd0a16 0x23d43eb407d80c6 0x1f6c13187b70a1e) (w 0x1f0402387df00fa 0x23c3e2807f0412 0x260c22b86a680fb 0x5a4031805d006e))) (q (q (w 0x1f0405c85c5145e 0x1f42c1808f0412 0x1f5a01bc0470fbe 0x1f7c01b87db02ea) (w 0x293c2ee4037808e 0x25a42888a0280fb 0xfdc35e8af70a8e 0x299a047c0470fbe)) (q (w 0x1f7c4fe81758a8e 0x8263e287d7008e 0x5d602381750fbd 0x1c140cc80771335) (w 0x145419287b709d6 0xc2c188837b06e6 0x5d426c84d7115e 0x18c02e82090f82)))) (q (q (q (w 0x23141fb87d31486 0x17343b0896d0ebe 0xdc3e7808f0fb6 0x1f143eb80470fbe) (w 0x2a2c1b9407781fe 0x136426b88af0616 0x151c031805d0092 0x1f7c1fb86170bda)) (q (w 0x2bc2047c0ff008e 0x1f2425c860d0abe 0xc2c12a83f907f6 0x151c04787c109ae) (w 0x3fc1fb86170bda 0x11c3ef80450092 0x1dc3eb80370f9e 0xc04101822880ef))) (q (q (w 0x1854502408f85fa 0x22f43af80470fbe 0x31d43b6417580ee 0x1fc3e28a1b0f92) (w 0x8dc166824d00e6 0x1dec03e82790f72 0xdc3e7879700a6 0x31640ba871f134a)) (q (w 0xde03b87291262 0x1ee43e283f91225 0x8d411b807f0b86 0x14e0b4824b04a2) (w 0x14c0b580370f6d 0x24c401a8033057e 0xbf416083010406 0x54407f85f1055a))))) (q (q (q (q (w 0x171c3ed87290c72 0x5d403b88bd0ebe 0xfe419787c8806f 0xc2c3e282550ed6) (w 0x17b42a384d713fa 0x26943ac897301fe 0x1f7c1fb85c70eae 0x14546984053808e)) (q (w 0x136418588af06f6 0x1f042f6854709ae 0x171c3ac897300a6 0xfdc07f806300ba) (w 0x5fa029c0470fbe 0x1f1445784170b82 0x135c4fe84d90616 0x3fc2e4875912e6))) (q (q (w 0x15e42da854707ee 0x141c3e0806100c6 0x1f3c02387df11ea 0x25cc26c405380a6) (w 0x1f6c02987d680c3 0x18e1618a5280a7 0x242203bc18504d9 0x113420c407d87fa)) (q (w 0x1f7c507805281ff 0x5945094053808e 0xcc12282be82eb 0x1f7c30a85f1006a) (w 0xce02980c7008e 0x176c1fd859d0f79 0x11402484111532 0x17b401981690b86)))) (q (q (q (w 0x1f5c20683f7018e 0xce02980470fbe 0x2a3c5b480b701ad 0x17c02e80450066) (w 0x1f241fb80370f66 0x11c3ef87d7081a 0x1f7c029861500a6 0xb841364033808e)) (q (w 0x640d240358482 0x1161fc85c2806f 0x220a023c1491461 0x1cc4e740498e02) (w 0x176019898680a7 0x271c02fc03300a1 0x5a61eb8342818f 0xe6a0bfc24118bd))) (q (q (w 0x134c6944209860a 0x95626887668453 0x2e7a131c307135d 0x4c5cb437b8f1a) (w 0xfde2fb8b428737 0xe22208c01518e9 0x2c65943898016 0x1644027859288af)) (q (w 0xcc088803e8b23 0x1a9e2a58c768b27 0xaaa35ec23713e9 0x12d4028470181c2) (w 0x87c02f40518066 0x1dae01081b88ecf 0xc823b6c13b11c1 0x1dee1bb83790766))))))) (q (q (q (q (q (q (w 0x2fa3cbcacf0809 0x1fc0a888bb13e2 0x16523d9c237012e 0x162c30747b78442) (w 0x12cc2c4860c8f73 0x1ee617387b88f7b 0xccc198866f14ad 0x9b23e0c6ef0b76)) (q (w 0xeac11947c58312 0x4ec17547c9879e 0x1f4e0b587fa8f9f 0x25ba3ebc3af0725) (w 0xf2c4f347db862a 0x17f42fc8461041a 0x33821e5c90f0d96 0x1dbc30147df8ac2))) (q (q (w 0xc5444a48af8d4a 0x23060de852c912b 0x6b601981ad0045 0x183247ac1bd03f5) (w 0x4dc23f49098afe 0x244e19c84369217 0x3da485c13f1215 0x1224581492d826a)) (q (w 0x25be2c7861292b7 0x198a4c3c3d70721 0xb0c52b46638cbe 0x26be24c84829337) (w 0x96c0cf82f50495 0x1ca444c868d1262 0x5e40b584db0e3e 0x271608a892c85eb)))) (q (q (q (w 0xff4242807d08fa 0x1db427e49c787b6 0x1db6019827109fe 0xfc456838d0901) (w 0xcc15e82bb0532 0x10f422380ae939f 0x223429f49e7886e 0x4fc56549f58066)) (q (w 0xcc307860d1316 0xdc422880229407 0xdc6019850b06ea 0x28162618c3314bd) (w 0x29d2507c2cf10f1 0xcc45a4a198066 0x288613b8b84916b 0xcc24e8499007d))) (q (q (w 0x28be2a785408933 0x103c27d833b00b9 0x79c125440f8af2 0x22aa518c16d09b2) (w 0xcc44648ab8066 0x22a601988a8911b 0x238201fc033007d 0xcc01248e18066)) (q (w 0x8e0198022804b 0x239a46ec03311b9 0xcc45648e78066 0xa260198288915b) (w 0x1be24eec03313b9 0xcc2a846f98066 0x293e0198a7e8aa3 0x1d7251cc0331471))))) (q (q (q (q (w 0xcc51e475d8066 0x1d960198764947b 0x2aba529c03315c1 0xcc5da4a5b8066) (w 0x29be0198c6e94bf 0x347a53ac03318d9 0xcc6904a7f8066 0xaec0e582a28067)) (q (w 0x3e401f8137150b 0x2a3e0f38d349517 0x163430983dd0a05 0x14940814a998b7a) (w 0x20042fe8c930476 0x215442c84fd0a12 0x157c2b385610ad2 0x1e942de8abd0bf2))) (q (q (w 0x1d6436682870f8e 0x5642e58757121e 0x75c42b83fb10a6 0x185c53f4aa187f2) (w 0x72c51c8859155f 0x2a861fc8aa110ba 0x28e2565c3f910b1 0x2abc4ee8acd8576)) (q (w 0x2b2e5658acf8c2e 0x158409a899d10a9 0x28f415e885701f2 0xb042af82a30556) (w 0x25642fe85f9102a 0x21741fd85c10b7a 0x172c3ab890f07f2 0x228a550cacb1542)))) (q (q (q (w 0xaec01f48a386fe 0x158442a4acb857a 0x2b6e1ee85f90a06 0x284a56fc58f0c1d) (w 0x2d5c4134ae191e6 0x2a861fc8aa115ef 0x17a581c1ed0bdd 0x2ddc27f41d383a6)) (q (w 0x2de44ac4b2789fa 0x9642fe4b7794d6 0x158456b8a4c84b3 0x2de60f581d895af) (w 0x2e5e225851112d1 0x145c22582790bc1 0x2c5615d8b14973f 0x8a48dc4411235))) (q (q (w 0xfa5d7c27b04f2 0x2ed623e80f3071a 0x11fa5e4c3fb13be 0xeec01f4bb5976a) (w 0x317e50d8d230236 0x9c2636c4891545 0x15fc02f4c6f831a 0x32b263ac7250c1e)) (q (w 0x25c5064c778ad2 0x56c0aa81b4991b 0x16342c7805e82ab 0xf461e883409957) (w 0x6e40db81ef0461 0x17c2c68b1c995b 0xa8a58ec19309a2 0x7cc11748c19182)))))) (q (q (q (q (q (w 0x17a0f9c5b70b5e 0x17a2bec57b0afa 0x17a659c5870b0a 0x84c2da4cb98442) (w 0x9dc01380d69977 0x32ae0568caa998b 0x342e17480a704e5 0x342a68fc4891559)) (q (w 0x32420b4d0b84ee 0x62413940c9883a 0x106c08e80869a43 0x244e21f8912823b) (w 0x17a694c58119e1 0xba458e4d2f81ea 0x32ac4ce4d3185ce 0x34c669886131957))) (q (q (w 0x34c425a858f1639 0x34c6173805e963b 0x952501cb1d1405 0x90c0ca8275086a) (w 0x182430280511a6b 0x140a501c4b31406 0x286434e4d3789a2 0x2d9e0718b669a73)) (q (w 0x17a16dc6bb05b5 0x10dc21c833f0152 0x107403988ca8d77 0x31ec59184829a7f) (w 0x15942734d4187f6 0x2da6a2c1771a87 0x4d41554d47826a 0x221c12d4d498276)))) (q (q (q (w 0x353615e803e9a97 0xc7c1d9835907c5 0x353e23e83fb0642 0x207c3fa81e310b5) (w 0x354635487590b8e 0x12046a9c2990be9 0x355e56585f49aab 0x35662578d550716)) (q (w 0x120c14c861d0be5 0x357630e85ec9ab7 0x13442e14d5f9ab2 0x358e6a98c7a9ac3) (w 0x35964048c9310ed 0x1cba6b3cd530905 0x21e443588710ac2 0x5c414b816302e6))) (q (q (w 0x145c6b385bd0bea 0xc7c01e82290a16 0x914160832113c2 0x20fa6accd5f1ab2) (w 0x21c26afc86b065e 0x21e46b4c86b15ae 0x35b62b08aee9ad7 0x35be43588711abe)) (q (w 0xbd26b8c85910f2 0x358c6ac42f5846e 0x21ec4a2880c9ab3 0x21b44a288049ae7) (w 0x12bc2bf8d4e928b 0x21cc56b886c9a9f 0x5cc6b989110b8e 0x914160829702c6))))) (q (q (q (q (w 0x16f46a781710bea 0x8a428385151ace 0xc844f0831f007a 0xc7a6a7cd590616) (w 0x353e6ac8d4f0a22 0x353a5facbf510e5 0x5ac4034d4f9ac6 0x358e25784809ab3)) (q (w 0x278401d80f705e2 0x353c027804d0642 0x213444987f29aeb 0x20bc5ff87f29aef) (w 0x20ac50f87ee9af3 0x37408b80889af7 0x56c2e1411781b6 0x35fe1b484189afb))) (q (q (w 0x3dc0888d81863a 0x12bc23e8c7b0716 0x35d41fd8d4f009a 0x360e08880f69aeb) (w 0x35d4026804f05e1 0xba469842f19a9e 0x4fc09b84809a63 0x120430485ec9a9f)) (q (w 0xff425f460981ee 0x3dc24086090906 0xc844f08d4f0076 0x86429f460985e2) (w 0x16f46b34d758442 0x356e1fe8d5a9acf 0x216c40f8cc10fe9 0x36c43c88cd0b92)))) (q (q (q (w 0x6ac28a8d5b016e 0x359c0b1816502e2 0x74402e82450112 0x4fc02f82dd05c6) (w 0x145c6b3872a919b 0x17c02e81d1119a 0xda41b68d55027e 0x278418f803b007a)) (q (w 0x914178830b0642 0xb9402f46098c12 0x58a6aac2e3119b 0xec6c04d5b83a2) (w 0xfec6a080f71b06 0x35d26b3c04b0c12 0x359e6b38d8189a6 0x361609f813713bd))) (q (q (w 0x17a6c3c42d0681 0xbc43048d851ace 0x36261228d609acf 0x359c3048d531a81) (w 0x18246c2805f1b02 0xd6418f42f185e2 0xd9c1d983228c13 0xd9e5a188248647)) (q (w 0xc726a9c71d0641 0x30b41b48d6793d6 0x362e02782ea9b03 0x2a5a6c6c9030f05) (w 0x2a7c3f24a978472 0x3043be4d8f904e 0xcbc5618a548183 0x210442d886d19be)))))))) (q (q (q (q (q (q (q (w 0x209a3bec87b10e6 0x8e41484d9187ee 0x310c4004d939062 0x112462d4c43902a) (w 0x337a6cac43d086e 0x8845714d979586 0x30fc6c18d7e9b33 0x35fe1fd847d08fe)) (q (w 0x15042de82a10905 0x4dc07b4d9b8a7a 0x8f43ad4d9d822a 0x36864e982f09b3f) (w 0x36826d1c0d704fd 0x32ea178c2f10936 0x134c58f4cbb8442 0x2d4258fc1cd00be))) (q (q (w 0x213c41884050472 0x369655687f69b43 0x2d0c4194da790a2 0x36ae09d805e9b53) (w 0x1d1a6d6c2a10909 0x9142e14daf8956 0x36ce28a831c9b63 0x7ea6dac1cf0a85)) (q (w 0xc826dbc2190426 0x21c26dcc3b90936 0x120a6ddc86b0ac2 0x134591471d8e3a) (w 0x20b26dec47d1afe 0xee423e4dbf8592 0x136a6e0cc3f063a 0x301402f4dc38fa6)))) (q (q (q (w 0x27826e2c4a9095a 0x17d26e3c47d1b7a 0x372e18e8dc993d6 0xcc42114dcd9b72) (w 0x374609c8d829b9f 0x1d426e9cd41185a 0x27842418dd58076 0x37341b48dd30642)) (q (w 0x17f26e6cdb91b8e 0x37241904dd39b7e 0x37346ebc3fb13a6 0x11fc5df85929b9b) (w 0x147c2b88a009bb3 0x37442414a01987e 0x56413a4ddb88fa 0x2efc01f4ddd826a))) (q (q (w 0x7342a14ddf81e2 0x74c29f4de189a6 0x27845714de389a6 0x379e167880e9bcb) (w 0x30b408d8bbf057d 0x2b242fa85a51bca 0x373450083691b72 0x2b244f0874c9403)) (q (w 0xa323a6c5bd07f6 0x36ca146c7590d6a 0x28066dc8a011b92 0x10626e6c3db1645) (w 0x36f66de8d411ba2 0x37963098dcd08f9 0x37a62c7818b0a05 0x9b413a82770161))))) (q (q (q (q (w 0x74a6f5c05f0312 0x274c4f08543181a 0x140a0e9c4cf162e 0x12b4659853f02b2) (w 0x17a659c4cf086e 0x181444e853f042e 0x133c58b8c830962 0x37544d74ded960a)) (q (w 0x74c61f831d1b82 0x12c2cc49af8a1e 0x10646bf8dd91bab 0x58a6f7c47d071e) (w 0x26ec4174df182de 0x163c12a49bb903a 0x354c6c085f49be7 0x12bc59184831bb6))) (q (q (w 0x35726a9cdb91b8e 0x354e6a98db91402 0x1c7619089e10e39 0xd646598ded097d) (w 0x26bc2908d7f06d2 0x28041788b1703a6 0x1c720e9cd531b72 0x18146f1471d9b72)) (q (w 0x360c30e8c7b135f 0x1c7461685ed1afe 0x28040e9851906d2 0x203a0e9cd531b72) (w 0x26c208471d9b1e 0x139c2728a4702f6 0x1a8434d88c51132 0x21b442d881f049a)))) (q (q (q (w 0x232c3c987d91062 0x3742e18277046a 0x4d4601855f0a6e 0x11fc6ec851b025e) (w 0xbc42588ded1b5e 0xdb461381231402 0x2c8c1c685f5055a 0xda46168073009a)) (q (w 0x74c60689e1187e 0x28042f6861d1b72 0x95402f41d39b72 0x280611e86a48a6f) (w 0x74a659c23d103d 0x42c49741d39bae 0xb0c4094d53924a 0x363e161881c9b03))) (q (q (w 0x20d26e3c5c10ed1 0x375e424884513e6 0x37662e0818f04e9 0x37d640889f31031) (w 0x3526fbc9f31055 0x18b407542818502 0x1204078803e81d7 0x12026fcc53b039a)) (q (w 0x17a6fdc6131b9a 0x2a7c3f84dfd9bb2 0x2a7c3f74dff90ae 0x12bc5914e0190aa) (w 0x1202701c47f0906 0x21420c4e05827a 0x377470282749c0f 0x381609a84809bbb)))))) (q (q (q (q (q (w 0x3812704c1350879 0xb244154e05827a 0x24d61fe89349c17 0x383641882c90ef9) (w 0x20ba5b2cb651065 0x15847054e0f87ee 0x208a708c5fd1b7e 0x90c2e14e138592)) (q (w 0x1e260bc87889c2b 0x245e0b589170e15 0x206270bc16b1275 0x245c4044e198586) (w 0x386e3858804922f 0x185452989d30bd9 0x1346c14e1d83a6 0x376c6a08b231c3f))) (q (q (w 0x357c42c4e2187f6 0x389670280b09c47 0x12ee6e284bb177d 0x1fec41582f5101d) (w 0x37bc01f84bb1686 0x36f428b850b0236 0xc8418e83fb185a 0x174c2ea861b13d6)) (q (w 0x38746dc85ed0bea 0x74e178830b03a6 0x12ee40f82cf0ef9 0x17a5dfc4b100bd) (w 0x358c5df4d5b9ab6 0x2efe14f81d11bf6 0x204a6dec2cf103d 0x21243ff884b0fbe)))) (q (q (q (w 0x215c3ef88149b8b 0x37ea6f7c8551002 0xaaa6fdc0f50962 0x37d440a4e1d83ae) (w 0x215c56d885c9beb 0x2b6e48789a5084a 0x58c23b84f30c25 0x17042de8bbf0556)) (q (w 0x2c2c54c8d5a9c4f 0x17042de8dfb1c4e 0x389e16788189533 0x2a62714ca0f1039) (w 0x27840e982f11bda 0xc7c28781710c12 0x35741fd8321007a 0x2a661fd831f0a0e))) (q (q (w 0x171c3ac89191aed 0x207c11b8c6a9bdb 0x37b4635c84f0fea 0x69c0c287331bdb) (w 0x2a4463541a78a36 0x5940d580350e66 0x37ec0a981a702c6 0x27842de82f1177e)) (q (w 0xec044831f06d2 0x17d415683fb0642 0x170454c81d30a36 0x27841148d5d0616) (w 0x35620d3c1d307f6 0x356c0b98a91149a 0x1f82399c5c10b7a 0x3714548889302d6))))) (q (q (q (q (w 0x2b6c046827501ae 0xf8c23b82ab02b2 0x17042de89450e66 0x23143ac89190eae) (w 0xfec1fe85c70ebe 0x347456a47339ae6 0x21b4439816b0ac2 0x29366b989459016)) (q (w 0x293404481530e65 0xcc444f473387f6 0x108c21281e500ca 0x135c6a989251896) (w 0x37147138def1522 0x35c6ee80c11222 0xaac63c815916be 0x1ccc07a8e050902))) (q (q (w 0x25cc4d2896d0e36 0x171c3ac87570ec2 0x16940b88d73149a 0x69c533874d0a2a) (w 0xdb40448a990bda 0xec01e839706d2 0xc7c19189e10c12 0x74c178830b0642)) (q (w 0x69e1fe83fb0b82 0x69a191c50b063d 0xbd441046099456 0x8dc40e4733901a) (w 0x1dc43788d768e9b 0x21ac3998dbb0bf2 0x37c058826f1457 0x28aa526c08902a6)))) (q (q (q (w 0x2934702826f022e 0xc2c30485ed0baa 0xc8c1fe85c105e2 0xdb41b4803b13c2) (w 0x69c18f85170a22 0x278411483fb0642 0x17a0d3c1d307f6 0x9142688d5b0322)) (q (w 0xf741f085028647 0x69c6c481d28c13 0x2a6615d85f4949b 0x2b560d381d3176a) (w 0x17c56dc0f50555 0x31ae12281d7177f 0xfa6a9c2cf1035 0x11f423f83ad01e6))) (q (q (w 0x351c06b8dec9ab3 0x54c18d80891bd6 0xa8c15682bb007e 0x3794257805f03a2) (w 0xda41b683591b5e 0xbc4185851b0a32 0x3cc07a8245149a 0x356e0e981a71c06)) (q (w 0x35de0d382f11bc9 0x35dc2578d2900bd 0x69c70180f505e2 0x35626adcd5b03a6) (w 0x36ec2fc4a85950a 0x9b40d581629aef 0x356c6ae4ddd830a 0x69c1788a849bcb))))))) (q (q (q (q (q (q (w 0x201a542c1d3048a 0x5ac6f6c8050ac2 0x1d644b9897509b6 0xc2c6b989450b96) (w 0x21724a2ca4d1ab6 0x2694421886f13e6 0x88a6f7c5c90eae 0x37bc43d41838306)) (q (w 0x1a540a7808e9bdf 0x1e9c169865106f6 0x153416980489bf7 0x8346fd85610f52) (w 0x135c0f285f90093 0x254431c83571522 0x1d8c4b986df121e 0x171c3ac875f0eae))) (q (q (w 0xb3c6998ad686af 0x21b43be82d105a6 0xd5c3d687d910e6 0x17c1e084a91bde) (w 0xa7c2d285ad0306 0xe5c2fa8a6f055a 0x65c28a8db3063e 0x2ecc2418c0d128a)) (q (w 0x74c178830b150a 0x37945268d5b034e 0x38722d6cad506af 0xa7c2a1477d848a) (w 0x29361228b00928b 0x2a1611484790ef9 0xd5c0e982f10b5a 0x74c1788a8486af)))) (q (q (q (w 0xc6c6b845ad95aa 0x145c06d8a2a950b 0x2a1418f808906da 0xaec01f830b016e) (w 0x18e471482fa86db 0x21e46dd85f90eee 0x12a402f8223044a 0x5742c8826d06da)) (q (w 0x175430d85c31ac2 0xa7c2f686150ba6 0x120c60680f3053a 0x69c0e982f11766) (w 0x17d415685ad06ae 0xbc415d8d5885e3 0x69e0d381d30bea 0x16d20e9c9591035))) (q (q (w 0x17f2178c3d307c2 0x37a429043579c52 0x16b60b587fe86db 0x24a4515ce110bf1) (w 0x17e42b081d2950b 0x212c67a87f095ab 0x1fca580c83d100e 0x213442c881d0d7a)) (q (w 0x303613d8e248d7b 0x22b20d3cdb9034d 0xbd440f4d33839e 0x23526acc86d1016) (w 0x1e2440848d58576 0x356e41187fd1076 0x21326d9ce0f1b51 0x35aa6f2c8091c2e))))) (q (q (q (q (w 0x2024435881d02f2 0x1ffc0bc88129bd3 0x17042398c669bdf 0x215456388149c07) (w 0x9c1404e119002 0x38761648b648503 0x21ca715cab51015 0x10f2716c86d14aa)) (q (w 0x35d45874e2f82d2 0x38c62e082aa961f 0x34161fd84991a09 0x91415582231a5d) (w 0xb7c16e805e9c67 0x38de25789089c6b 0x21ea71cc49913bd 0x36ec2fd4dbd9b7a))) (q (q (w 0x38e424c8c3a9c77 0x10f41af84389877 0x38f639b877286bf 0x38fe41585611059) (w 0x300a368c6d10631 0x942720cca7089a 0xb64721c0810572 0x25d42b385fd05a6)) (q (w 0x25cc3c687a70f9a 0x1d5c487875912ee 0x29442fa42d98b92 0xb62528c49b194e) (w 0x2944424880502d6 0x17240d3875912ee 0x324c0b585470a96 0x326a16cca29100a)))) (q (q (q (w 0x1cf4328864d024a 0x326e547854d0e72 0xac518823b19f9 0xae32887390a9a) (w 0x15ac01582d31935 0x1d5c487897712ea 0x253467d87630c72 0x324c1d3875f118a)) (q (w 0x1d644b984db0622 0x93a015c16b0b92 0x193404089f993f2 0x1ce62a687390e7a) (w 0x25dc528802b1095 0x151c2e481a70eb2 0x21a44038c9302d6 0xb643e887a90f1e))) (q (q (w 0x1c16547870485b3 0x1ea61858ad1034d 0x220c1f581250995 0x201e01886470dd6) (w 0x2ed2547c38d077d 0x4c2754ad1915a 0x73c01f4bb5802a 0xea61d484d69937)) (q (w 0x18e43ac89730e09 0x15b427347058ec6 0x135a722c17719f7 0x5441a884cd073e) (w 0x1d8438d875912e6 0x90458a8ad086a3 0xb2416788251026 0x34bc15444cd8582)))))) (q (q (q (q (q (w 0x134c1228cd7161e 0x153c56881cf0576 0xa8c0798c9a961f 0x1b9c1f54c9b854a) (w 0x326c58a8d4c9a5f 0xefa723c2411a9b 0x148c0154e4987de 0xc5c1d184d68057)) (q (w 0x49432886e707d6 0xefa725c4c70986 0x153c1c683ef093e 0x2ed45af802a87df) (w 0x25cc462871b12e2 0x17243ac875f0ec2 0xb0472388128057 0x209448785fd12b2))) (q (q (w 0xac2e48b250eae 0xae2a781a707de 0x1fec01f82bd0be9 0x12544038b4303b6) (w 0x15b472584870926 0x1e6c3bf85f9132e 0x25cc487871b0f6a 0x171c3ac87570ec2)) (q (w 0xfbc1a3802b0ffe 0xb6428f854f034e 0x35341208e268057 0x17f41608b431056) (w 0xfbc2e38757121e 0x147c015854f034e 0x16417f402b85b2 0x28d4041405980ae)))) (q (q (q (w 0x201e64987fa8eff 0x105c653844d1a0d 0x126c2a781a70bea 0x147c16c802b07f6) (w 0xb6624c8bc88057 0x220c1f581490991 0x2f261f584c28993 0x51e44183eb028d)) (q (w 0x391e2b5833309c9 0xc432386eb028d 0x134c1228a3c828f 0x15d46d68540947b) (w 0xb7c16e805f071e 0x68c2018a049b5b 0x1abc4bb871b049e 0x258c18b856b0d52))) (q (q (w 0x35640bc823719c2 0x1f643c9881f1b7a 0x202c0b5884f10da 0x16f466b805e92c7) (w 0x35346d682dd05be 0xfbc1a389630482 0x2816015851f034e 0x15d45178d331b35)) (q (w 0x4fc16e805f071e 0x28144b182411a9a 0xac0d383ef068e 0xac4058b2f0a3e) (w 0xfc15d883092c7 0x17d4653811b165a 0x147c1f789630936 0x258e0d3802b1016))))) (q (q (q (q (w 0xf14264c6e90991 0x2eec502c4c30c8e 0x282c20189f8965f 0x1a9c1888bbb165e) (w 0x1e4c1a38e2b02d6 0x290c40587d90f5a 0x2b0438d8e2d109e 0x1dc43ba86350d3e)) (q (w 0x147c56b85f902ee 0x258c43985611016 0x29420bbc02b10da 0x5dc0b585f91282) (w 0x21cc2b081a71016 0x5de015886d12c6 0x21cc2b08bab0bfd 0x29fc418880b10da))) (q (q (w 0x22b42a785a70056 0x36d2015c1770ab6 0x8a20bbc5bd08e2 0x7340fd4941871a) (w 0x29cc412416f82de 0x7ee70585fc839b 0x258e2e38757121e 0x17a4fcc2490811)) (q (w 0x29cc41841898312 0x2eae1fd841694a3 0x1543e3832f06a9 0x90c03b405580b6) (w 0xaec116816e80ef 0x153c0bb854f15a2 0x8e44134177915a 0x377c15d8d828f8f)))) (q (q (q (w 0x329c1c685a50b26 0x277c23e85f50bda 0x153c0d383fb0936 0x335e15782fa8b27) (w 0x8b42a782bb02dd 0x2e1c5dd8cda9a67 0x29cc66dcb5f104a 0x17f44cb856d1c26)) (q (w 0x356645681db0bf2 0x25cc4b88bb502ee 0x243c3af88c50eb2 0x171c3b0871b0eae) (w 0x20ec538884882ef 0x336a0bbc48702ee 0x208c4fe8a7d03ca 0x1d644b9897114e6))) (q (q (w 0x1c6c3af88c5176a 0x17e42b689970ec2 0x171c3ab890f0bfa 0xb0451e84cd0adb) (w 0x243c2fc855f0bfa 0x2492266c5c70eae 0x29c618a8a7d0492 0xff46eb86a51c26)) (q (w 0x157c1608a3d099a 0x243c3ac85f90bfa 0x164c2e38757134a 0x169429f44cd8a2a) (w 0x336e2de85ed03ae 0x243c0fd854f161e 0x5dc26685c70eae 0x5de01585930a2a))))))))) (q (q (q (q (q (q (q (q (w 0x73c6da85bf0551 0x2ed46ac41fb8576 0x7ec2fe8e0b12e2 0x25cc462890f0e36) (w 0x1d643af87570ec2 0x126c236846f0b8e 0x17d2266c54f115a 0xa6e2df853f0536)) (q (w 0xe341df85ab0bd9 0xb0414d8d4d161f 0x69c2fc85fd0abe 0x171c3ab890f0a9e) (w 0x7326acc4cd0537 0x171c3ab890f0ada 0x30520e6c5151ab2 0xfc0f5853f0b7e))) (q (q (w 0x16ac2d2811b151e 0xfec2fa85ed194e 0x13342a781a7039a 0xa6c4b141cd8a2a) (w 0x73628a84cd039a 0x22b4236846f03f5 0xac0e6817683f7 0x22b466d8ad082ef)) (q (w 0x29ca0e6c54f1a66 0xa6e18a84871552 0x11fc07082c9152d 0x1ad44f9885b07fa) (w 0x29443b8876f134e 0x213c0e688310536 0x5dc420886d0b26 0x355a0e6c02b0a2a)))) (q (q (q (w 0x7ec587854f03f6 0x29440fdc54f034e 0x7340fd88311696 0x81c1ce417782ee) (w 0x1cf424a864c839b 0x7945c3854d15a6 0xb4c1bd41fb93fa 0x15a42b38ad3092a)) (q (w 0x27f42fc85fd0a96 0x288c41e42079486 0x7ec53e429b9076 0x288c4b887d11096) (w 0x1d8438d875912e6 0x7ee3ab890f0536 0x7ec43482071091 0x1d5c4b9890f0536))) (q (q (w 0x135a0fdc5c70eb2 0xb440248883188e 0x17f42fc899705a6 0x2ed469f8ced0476) (w 0x1d644bb897312e2 0x1d5c487875f118a 0x1c6c5af87630c72 0x37ea024c5c70ec2)) (q (w 0x17f42fc82d10ace 0x2d7c02488690d4e 0x243c38d86390536 0x1d5c3b0876312e6) (w 0x1cc1cb85c70eb2 0x17d465382ad1596 0x126c53f85a7034e 0x14540cb81fb07f6))))) (q (q (q (q (w 0x1260bb802b150a 0x282c34786e10399 0x1e4c1438405092a 0x2cd441841cd8fb2) (w 0x38b42a58329039a 0x2b042a98a4309ae 0x1dc43b786350de2 0xc545118ad70dba)) (q (w 0x1454420845d109e 0x21cc43685610056 0x12ea0e6c1770092 0x324069805f1a42) (w 0xa64601838b0886 0x105c23e80f51596 0x277c65385f507f6 0x24b421e41fb8936))) (q (q (w 0x329c08881fb1c1a 0x296c61f81690b4e 0xac28a89df08fa 0x126c1fd81770092) (w 0x110c04341fb839a 0x17d420b8ca7057a 0xfec53f85a7034e 0x306c3fa42078936)) (q (w 0xa6e1fd84170886 0x35042d3874913b9 0x81c418829b034e 0x18e432d885b095a) (w 0x288c3b887771582 0x15840e6849b03f6 0x124436884110e6 0xae015851502ee)))) (q (q (q (w 0x1262a885770391 0x1be40898d41194d 0x5de56485ed0512 0xa8a0e4c49b13ba) (w 0x247457341cd838e 0xa6e07b848083f7 0xa921bdc2391579 0x2454319439d8432)) (q (w 0x91415444bb89b6 0x158c59784e4899b 0x15b632384c88aa3 0x5ac6a285511c86) (w 0x2b4c4218515101a 0x25dc3d787950fba 0x1d8438d875f118a 0x1d644b98a430d4e))) (q (q (w 0x154643d88750b92 0x100c127823b0c4d 0x20346b9816b0622 0x17d22c9c7af0f2a) (w 0x1a922d5c5f10b4e 0x1d64410868f846e 0xfbe1f78d4c8dc3 0x154435385930c91)) (q (w 0x25cc3ca87dd10ea 0xe9c2e4875912ee 0x21ec4068c931ae6 0x1ce416087048aa3) (w 0x9042a8852307de 0x324c37083a70622 0x1e543ee8d7302d6 0x25cc3d489770f5e)))))) (q (q (q (q (q (w 0x21445dd886f0eb2 0x20342e487610e36 0x36a4015887b0a3e 0x2e3c18c43ef8056) (w 0x136c2738d0d078e 0x4ac101819d0336 0xe8426580c5017e 0x1fdc0a88c8f146a)) (q (w 0x1cc156885d089a 0x10742d58c31082e 0xfbc20083fb0936 0x25b438d86390f52) (w 0x1d8c4b988c5134a 0x1d643af87570ec2 0x21bc3d787dd0b92 0x21ec28f8347101a))) (q (q (w 0x1fc00d419b8056 0x1924320892500f2 0x2eec5c381e51416 0x25cc36f871b13fa) (w 0x171c3ac875f0ec2 0x1f74428831514fa 0x21bc43d87af0f2a 0x66c28a8843032e)) (q (w 0x126c0bb401b8056 0x20cc103885c82ef 0x269469f823913e6 0x169c0d385c70eae) (w 0x126c2d582ad02ee 0x21ec437801b07f6 0xac0cd85151086 0xae26981628037)))) (q (q (q (w 0xb620bbc1d702c5 0x36ec4ba419b8e0e 0x80e30e85f0833b 0x6c30e84a114bd) (w 0xf1e592882e840f 0x6c45682070576 0x81c00d8202840f 0x17b445583c68407)) (q (w 0x80c103801b0c3a 0x3fe1fd80fe8407 0x67400d820310ed 0x113420b419d8036) (w 0x6c0ce88768407 0x127c56585ee833b 0xf1e6018d40840f 0x2eaa1f7cc030831))) (q (q (w 0x135a1e3c419078e 0x17c22a8c4d90712 0x223425085939156 0x1b263648cde8b57) (w 0x21e2370c0790711 0x228200dc19d0036 0x21407f419d8612 0x1c16255860c8613)) (q (w 0x299a383cd9900bd 0x183c258870708da 0x15cc30b8e370c1a 0x185c00d47078036) (w 0x1ea62b9860c8e73 0x1c1a48acd83194d 0xb8c51e47078a9e 0x258e1af8e2e925b))))) (q (q (q (q (w 0x1212528c15119ed 0x12ac09d813712c6 0x2a3e173860e92c7 0x258c02f4ad38b02) (w 0x1c1471b8cd30b02 0x299a587c3fd0956 0x17a2cec60d0b3a 0x27cc4114b2f8b02)) (q (w 0x2d5c5a5c82b104e 0x2c3c2e38757134a 0x36aa5c7c01b0e72 0xd7c71b8cd30b02) (w 0xc3a1afc3fd0e0a 0x41c09188f91a8a 0x209c02f88250ff6 0x1e7c41587bb105a))) (q (q (w 0x23143ac89190f06 0x18e43ab89a50ebe 0xb045aa85c70ec6 0x171c3068cd30b02) (w 0x22b40ed85150392 0x2e3c1af87070b3a 0xd7e00d873911a2 0x351408484030ad9)) (q (w 0x2eec52188f90a96 0x209440387fb1b86 0x1e7c415882d104e 0x25dc48c89730f06) (w 0x26943af88c50eb2 0x1d8438d8b5f0eae 0x12ac0e48b570b8e 0x2e3c1a3851506be)))) (q (q (q (w 0xd7e00d87390e0e 0xb9471b8b2f0c19 0x6c39c835f19a6 0x1c1e71b805e8adb) (w 0x17a403c2e305ca 0x12c4257835f0e4a 0xd7e00d87390ada 0x1563e680550f7d)) (q (w 0x15b617482e70e0d 0x183a383c789103d 0x185c3d447398b02 0x28bc2368ac88f53) (w 0x8f43e04b558432 0x1e4c160856d103e 0x20c443687d90f5a 0x6c30b8b0f10b6))) (q (q (w 0x34a445a435f86be 0xd7e00d835f19a6 0x18420cdc38f0335 0x34a2403c617100e) (w 0x201c45a8b8f85c6 0x6e00d835f100f 0x360a1afc91513bd 0x24564ef8ca7026e)) (q (w 0x20946f78b091025 0x1e244638a44988f 0x1c1c43648c7865e 0x323e2b6860e8e0f) (w 0x184a669cd7f06bd 0x280440e4cdb8b2a 0x4c409d80dc9403 0x266e11e899a9a67))))))) (q (q (q (q (q (q (w 0x36ba6acc2af1195 0xf7c4e34d738672 0x1340258594938f 0x36662698afc9aff) (w 0x23d26cdc5470aa1 0x335c0b2828f044a 0x23d611c8a13055e 0xea26d5caa51101)) (q (w 0x27fc3f143a9874a 0x39045d54dad9026 0x11c42ab8de09b5f 0x37e46ee4471915a) (w 0x17d430389eb00be 0x36d62c585890bda 0x44c6f586070be1 0x223429a848101e2))) (q (q (w 0x184a303c5891b6a 0x28043ac4db585ce 0x362a500c82f0b92 0x2b942fa4d8b809a) (w 0x209c52887e49bbb 0x28343f94ddf901e 0x1d844b68df9909a 0x2ac0468dfb8b8e)) (q (w 0x38ae1bd882e9c1b 0x6c716c5c70eae 0x390e24d835e9c83 0x1fc642b88bb0fe1) (w 0x22ee40e87891011 0x1f92725c3db0725 0x22ca726c825141a 0x1b82459c09b00f2)))) (q (q (q (w 0x6c43b4e4f8102 0x2de45814e419c82 0x1212581c1851be2 0x1eda4e2c47d138a) (w 0x234402f4b79938e 0x18345bc86109be3 0xfec24d8a5a96f3 0x204c46387fe9ca3)) (q (w 0x196c6ad48c7906a 0x193c2dd88c50cde 0x212c2b088509ca7 0x20f42b088429cab) (w 0x21742b088569caf 0x10dc0b489c49cb3 0x2afa72dc3fd0872 0x397e4008e5d8472))) (q (q (w 0x367a730c58900bd 0xc544214d9f862a 0x1ef465c4e6390a2 0x18445bc860d12c6) (w 0x1eda4b1ce5b0ba6 0x32e6308860d1b16 0x399642686f50fe5 0x399e42886f50fed)) (q (w 0x20fa6eac04d1ba9 0x2022734c84d13da 0x3902735c82f166e 0x39824b1c3fd12c6) (w 0x184430687b905d2 0x39b621288569cc3 0x208a14dcd4f0535 0x2d0c4138825151a))))) (q (q (q (q (w 0x210c56e880c9cdf 0xcbc71f8aee9ce3 0x121c41388231592 0x39be6d48e6f1686) (w 0x39ba739cce50ff9 0x39be720851d0c36 0x390473785111cd5 0x208c3e988d29cd7)) (q (w 0x101273acb43104a 0x121c73a4b5196a2 0xff428e861b14b6 0x14446d94e759c82) (w 0x39d67208e6b1cea 0x20ec73bc2af157d 0x212440282390a22 0x390473a882b10d6))) (q (q (w 0x21646af86ee9ceb 0x173c60e86f69cf3 0x174c03f8a5b090e 0x10841fe8e5b1856) (w 0x3904129845d1cf2 0x20bc43c8239107e 0x39d428b8513109a 0x2d0c41545cf9c82)) (q (w 0x384c5ff87e6983b 0x39bc60e4c2b9046 0x1444735886a983b 0x39e260ece41183a) (w 0x390460e85170a26 0x1fda60ec5cf154a 0x39ae421880d0982 0x11244268e291af1)))) (q (q (q (w 0x39d428b85131cb6 0x173e2e78e41183a 0x18442f68ae50535 0x35422a429b8c2a) (w 0x17646d14c1d8bbe 0x1f3c0988089183a 0x16742508d3105d6 0x144420688d1004e)) (q (w 0x1bf430a86110442 0x21322cece410b9e 0x35e616087cf9af2 0x18442ce851d16ba) (w 0x368e2e78e410c2a 0x20bc15782391cc9 0x21ac49c88ba9ccb 0x368c45dc809105e))) (q (q (w 0x14d4240459d8b3a 0x368e30a86fd0bda 0x2c7a737c31516a1 0x22b42508221111a) (w 0x16f42e08b02963f 0x1edc1ed8d9d090a 0x1bf411088ad163e 0x185430882e90a26)) (q (w 0x181c2ae4b039c82 0x16f42e089eb03f2 0x2c0c52d85ed0be2 0x145c4b186150dfa) (w 0x196a303ce410a26 0x20fc42683150f2e 0x18e450f479790b2 0x121c3cb886a9607)))))) (q (q (q (q (q (w 0x32e417581371b46 0x145c28989630c0e 0x1844110855f0b3a 0x39042e786fd0c2a) (w 0x21145ff87ea8b3b 0x223471045cf904e 0x277c20b8111034e 0x294c24d85d30832)) (q (w 0x1676720859d07f6 0x181e41288c71089 0x1e5e4088a8d1029 0x2d0c4128aad0fc9) (w 0x258e5ff87f6918f 0x11244efc27d0bc1 0x2c7e22885e094a7 0x121265cc2e900bd))) (q (q (w 0x17c09b813b1c5e 0x1e226cec3fd088a 0x20ea6d1c23d18d2 0x38be40287ef19ea) (w 0x1f8a524c23d1491 0x362c3094e418586 0x39ee13e85dc9ceb 0x109c18580171511)) (q (w 0x25b432e84050186 0x292435486af1232 0x20b2544c151012e 0x16046ce4e7d91f6) (w 0x39fe30686111c6e 0x18443de858b1b39 0x21125bcc60d16f2 0x3ac54b4b07960e)))) (q (q (q (w 0x1adc599810703be 0x195c37686bf0d36 0x1fac3d888b306f6 0x3ae58382af17fe) (w 0x2f064098bc10fc5 0x2f04638895d01d5 0x1f943d9880e81d7 0x3ac412895d904e)) (q (w 0x181c4244c71954a 0x310c7298e1a8c0f 0xdec2dd869b0cde 0xc544114c43954a) (w 0x20ac40787fb05ea 0x11443038c431b3b 0xbac0918c7104fa 0xb042af85c508ba))) (q (q (w 0x177437e86110442 0x10342ce86150bb6 0x310e1bd869a8c0f 0x184471b8d310c0d) (w 0x257c0f146078c2a 0x204c42287e9143e 0x1f3c13e88ba92bf 0x181c2ee86110582)) (q (w 0xa6a638c59d0c2a 0xdd437e83db13a6 0x2de43db845507aa 0x2ebc5a385db0c0e) (w 0xba4470859d0bba 0x185430886fd18e2 0xa6e30a8c711cc2 0x20cc3f28a9b101d))))) (q (q (q (q (w 0x22bc7334607904e 0x17bc2d882ad0abe 0x12844568289045a 0x6b41ba49d3890e) (w 0x11544e483d7079e 0x176c19084811562 0xa242ac81130bba 0xdd630d85ed0be2)) (q (w 0x186c1ba89d31685 0xa6c2ce86071c3a 0x2c641f84607954a 0x8b414489c98b72) (w 0x9fc24f84a1115a 0xff431085dd14b6 0x8b630d859d0c0e 0x2722303c5e31685))) (q (q (w 0x22b414485ef03e2 0x7ca4e9c49f0942 0x9f4725804f079e 0x44c2ee84811562) (w 0x17b42f882890ab2 0xb3c3e043cf8c36 0x1e7c4138833101e 0x181c3c187bb1056)) (q (w 0x274c3108607954a 0xa6c2ce822d079e 0x1bd43f2422d8c36 0x9d411a8b43104a) (w 0x12c110821f0162 0x7c42d88b190b36 0x22b414485ef055a 0x34b41ba84870942)))) (q (q (q (w 0x186c2ce822d168e 0x274c52d40b18536 0x167405883fd0c42 0x134c6be40b18c36) (w 0x9fc1b781b508e2 0x16e40fa85dd0bb6 0x17bc45689d303e2 0x8b630d8ac90a9e)) (q (w 0x274c11684510bb5 0x231a116c61b1592 0x121c1168d2d168e 0x167430d80b11592) (w 0x130440440b18536 0x356a1b7c7f3107e 0xb243e74375862a 0x130659d85fe879f))) (q (q (w 0x8e473c459b8472 0x157237ac82f0bff 0x44c15f48c78762 0x20aa54dc8c70bea) (w 0x2ae44104ab19cfa 0x2c6642e88330fee 0x21143f48a491025 0x31c6700881896f3)) (q (w 0x2dd642c8b750fe5 0x20bc11c88fb10e1 0x3806058829b10f2 0x36ec700859b1055) (w 0x166e058829b10f2 0x21e258fc27d163d 0x20ba700c29b0162 0x380405883cf879e)))))))) (q (q (q (q (q (q (q (w 0x38dc58f8db29c6f 0x1bd414d80b10b3a 0x17940b7429b8162 0x6b423f88ad0bd2) (w 0x2ebc065827f18b6 0x27143e489e11786 0x111421c85e10bb6 0x306c3f3416f87fa)) (q (w 0x11241e78e00835b 0x166c14d816f1cb6 0x1542058c59d0162 0x5be5998a310e7e) (w 0xe2214dc0b116b5 0x22822cdc7d90f5a 0x26840b68a0b1b9e 0xabc1268079176e))) (q (q (w 0x166c6d084930472 0x9344d08bb700f2 0xabc3ec87ad0f26 0x1a9437d837b0d36) (w 0x124e436823910b6 0x15b630b856d19b1 0xa6c5ab80b10925 0x33642c08cb88537)) (q (w 0x124e30b88d10c1a 0x166e2b2817b09cd 0x28c447c8a0b0ca2 0x203c5db8a271666) (w 0x288c4198493154a 0x23144878899134a 0x1d5c4b9891912ee 0x20b42e587590ebe)))) (q (q (q (w 0x20c4412879f104e 0xa6c3c187bb1056 0x2e9443d429b8162 0x278659288508deb) (w 0x29cc3d787dd02dd 0x240c1268bb900f2 0x25cc48c8977121e 0xabc2e587590eae)) (q (w 0x1bd44f085230472 0x1f76058829b0f52 0x5bc5188099061d 0x1e7c3dd87830a46) (w 0x17f416984108133 0xccc0d880990476 0x1c6c21284231776 0x24644bb890f134a))) (q (q (w 0x1d643ab876112e6 0x209441388330b96 0x1e0c3dd882b1062 0x2c414d87a90fba) (w 0x282c372819c8133 0x2ccc51886e10062 0x2c443b416f80f2 0xa6e32e8422833b)) (q (w 0x672370c149098d 0x7e401940998132 0x67621987408067 0x371a219c3dd1b0d) (w 0x126c5d546e58b7a 0x1f761438e1c8e83 0x244a3b2c4d30ec9 0x1344530490387f2))))) (q (q (q (q (w 0x27860fc8c5e9227 0x122496c58b1259 0x127418440498072 0x103e283840e8613) (w 0x36224ec4890985 0x105471040d9998a 0x267e24a899e882b 0x36ba518c58f1a69)) (q (w 0xccc4d44a618936 0x3ee54580fa9353 0x51a545c5f706ad 0x24f4084414796be) (w 0x4a600481288213 0x97404e809b1a95 0x35d41d8898696b7 0x140c02f82190a8a))) (q (q (w 0x262c30684b500ba 0x160c38284cf1906 0x1c1601989e08433 0x28c2038c23b00e1) (w 0xb1c54b49e185ce 0x2eae19886ee9463 0x257a5d7c3b70465 0x1c6c4dc495f9b02)) (q (w 0x1c2c2a386a30bda 0x257c69687ff139a 0xabc11c87e902a2 0x11444b4495f8c36) (w 0x144c73d49698a22 0x349c34d49b98c36 0xcbc4dc87ff0e16 0x21144af8969106a)))) (q (q (q (w 0x8b472a865a9773 0x144c2f18d2d106a 0x29ca116c61b1686 0x257c428822d1586) (w 0x2e42116c8451772 0x3904075495f844a 0x1afc34d8bbd13de 0x34b4157823906f6)) (q (w 0x1f82075c61908ba 0xabc11c89ef0e16 0x3ac561cc430d7f 0x1c7c4fe8e7281d7) (w 0x2e462f6837b0a8e 0x29b40f88b2f0b69 0x128445683f10512 0x12c430c8b91093e))) (q (q (w 0x397a597c22d095e 0x2cba5c8c837055e 0x8b407589691372 0x2cec3a740eb8132) (w 0x186c6968b19045b 0x2d0c4dc82391686 0x2d7430340eb81d6 0x25a44dc8d9c8c0f)) (q (w 0xb9c40787b30fca 0x12c402f8d290582 0x2d145e74b2f895e 0xb4431a86f10ff6) (w 0x1b243b88d2d05a6 0xab42fc8aa51352 0x17c471f8ab1105a 0x2ab40a884871592)))))) (q (q (q (q (q (w 0x1eec3c1879f00fe 0x209c419899f0c36 0x25cc59c46c9904a 0x1bec18a8a8d1563) (w 0x1f943038b4b1046 0x209430d8b2f0d92 0x3ae04c80eb104e 0x177a303c5171a55)) (q (w 0x1b2613c860708aa 0x2b0a597c2af0d79 0x213430a8b2f0d92 0x366c2f646c981d6) (w 0x2a3437d848712e6 0x267c2f1883f13e6 0x1f546c788bb1166 0xabc11c87ab103a))) (q (q (w 0x2ac437d48b38c2a 0x20fc18a89f3151a 0x22cc30a8b5d1563 0x3ac42686c910b2) (w 0x4f40998a928d93 0x8428b8aed097e 0x2e9443c413388a2 0x3ac41780eb0d92)) (q (w 0x1b2630c873881d7 0x1ce63fb8a9f1041 0x2012459c9ff0fed 0x1fbc4dc89691476) (w 0xb0417388190f66 0x8e443588490d92 0x12bc02f882b055e 0x21ba3d9c8550962)))) (q (q (q (w 0x3ac41587b3174a 0x25242d840eb8132 0x187c0f145b18b6e 0x1ece5aa8d288c3f) (w 0x323c40f82c30f81 0x1f643c985810c2e 0x21dc45a82390f5a 0x20c404c886d0dea)) (q (w 0x348204cc0eb10b6 0x104421140eb84ee 0x1bd644c89a5144e 0x33da3e0c2e70d91) (w 0x25260a88a4913e2 0x92a4f8c23d1679 0x157c51e4a3b9c9e 0x29262fe85f90582))) (q (q (w 0x128456582890bdd 0x2a4e30d8a7f093e 0x277a561c5c50132 0x17b24efc4510a2e) (w 0x178c3f94207840e 0x2ce64ff8e69165f 0xc5462c8b2f107d 0x1f543d584d70aa2)) (q (w 0x17c41568ae71012 0x2b9c4048b39090e 0x1bc4611869f0c6a 0x19c46464b2f8c2a) (w 0x178c37b881d0fe6 0x2ce67348b390c0e 0x23e46a286230991 0x1e446f283170622))))) (q (q (q (q (w 0x2f9c40487d50f56 0x1c9c47689a51242 0x2ce44048ae70e3e 0x178c35e44c993da) (w 0x18545584b398c0e 0x2d7403f87f29563 0x8dc498881d04a2 0x5ac57389cd0e52)) (q (w 0xab45588b391012 0x21c426484870be2 0x2cbc38c861510d6 0x1a7c5ef44c9909a) (w 0x21624e6c6f10cda 0x16ac2a38ac30992 0x171404c8615040e 0x8dc1678b5a8993))) (q (q (w 0x2cbe561884c9563 0x273428b8b1f0fe5 0x1e444d389f3107e 0x38924e6c1970faa) (w 0x9bc22888ad071a 0x9e42f08b151a9a 0x145c1608e290482 0xe8415b8146962b)) (q (w 0x277c3f9815114d2 0xd1c58a86010ad6 0x1eac3c885c50132 0x132443588790362) (w 0x79461b456b9586 0x135c475889306a6 0x1bfc4b989190dbe 0x108c18a8b870df6)))) (q (q (q (w 0x21c42b58d5f107e 0x1b0c38c87711446 0x1e4443c8197139a 0x2cbc4cf886b0faa) (w 0x301a2b5cac30992 0x90400e827102e6 0x1fcc40e863f04f6 0x1fc0468ab10c46)) (q (w 0x1094723831100f2 0x2b0426d8b330212 0x1a1c34f86ab134e 0x1eac3c886350de2) (w 0x250231fc16b0faa 0x38a41208d4d0aaa 0x288c43885fd0582 0x21e4435863f0ee2))) (q (q (w 0x27cc32988ea8c7f 0x15ac404816b0c7e 0x2b0c2e2809910d6 0x29e2264cb2f0992) (w 0x2f443da456b8482 0x194e0a484ca8c7f 0x1ed618a816b1a39 0x132656184c910b1)) (q (w 0x25920a6c14d098d 0x18424a0c8131bde 0x13924e6c4b105ca 0x9041364a798662) (w 0x2b0e10484dc9563 0x195c202823f195d 0x330c5114b158de2 0x1cbe160872e963f))))))) (q (q (q (w 0x2fa405584a90a71 0x3662597c44907fa 0x1741384b39848a 0x2d161fe8db0967b) (w 0x81a59ccb390991 0x145c2ed45ab8b56 0x38d25aac4451697 0x2fa413d8b850952)) (q (w 0x2ac4e04bb98482 0x2f0e10a81b89383 0xff421b816908f9 0x7de0fb8170979f) (w 0x12125e8c1f502e1 0x288c6a94be998b6 0x30de71d8e271c76 0x132262fca0d0fc5))) (q (q (w 0xbcc1514b45968a 0xd0c05485e9009e 0xff421b8439179e 0x20741608a1c991b) (w 0x1aac23c82ab191f 0x2072657cc370ee2 0x323c0c14cc5943a 0x3cc0a980df035e)) (q (w 0x319a0c1c483161a 0x11bc2f485e51b6e 0x2346578183115a 0xd0c3b8843b0d56) (w 0x12a42568c3700be 0xff40ab8161191a 0x60e2df88790b22 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(2,1842008532686258180),(3,83570937184261),(13,1117025214377279707),(14,145140366901257),(15,145140367032329),(17,11275534473),(18,13423018121),(19,13423149193),(20,15089787958356128956422),(21,1058443780376805540),(24,15089778950057228369924),(25,15906611389),(26,1148520721666203814),(27,10920801280799883427865),(31,13691617436),(33,14942214005766452543494),(34,124259244089522),(35,193141617416390632146481496068),(36,1085496716369977517),(40,1148540514956066990),(41,10330847757756753248281),(42,1477307135977652241),(44,21475344401),(46,113262516822174),(47,13825851550),(48,27985281060),(49,170428262178838),(56,1950105369640615955),(59,104465954169001),(62,1148538315932745878),(65,10182981046451145187346),(71,11807285334449135616032),(76,8486488679886760657016),(79,10256632915856673923090),(80,10256777031044749778962),(81,10256777044239291973655),(82,10256777044239291965458),(88,9187514498682141180090),(90,1004420376862851223),(93,1724912746170343449),(96,18791727109),(99,71939646596776409353797790),(100,8117526774614708134039),(108,65289373781066162262687892),(117,7010587002960048496790),(125,981896880899457179),(127,8117553797862075342996),(129,57490956710112557385831415436753895430),(131,1531399800871174173),(132,7221379711217133128627242949279750),(139,7969948304128867483784),(142,972894631594852504),(146,210015244001311),(148,69293757475227655877804560065021214726),(150,15347970310097510547478),(153,76775977028498038088605849),(163,58487614030674031571490072207470673924),(166,193520220741657),(169,10805821596),(170,1044933531653185672),(180,126457461932231),(183,176498243055150075532586969298466817297415805485180567450271399940),(186,20670881851),(187,8670987630975558926500),(190,1324087980348211239),(191,1148521271623344298),(192,732949363068065809792615391240),(193,105736424349984634048870017486140951192059754961845023974645637273),(196,927842139895029918),(205,589330491430671611160809824443),(206,122609707712663),(209,169328146489385),(211,129758010237125),(212,65289669010055928265121957),(214,11806817010670994260027),(216,210015244574767),(228,140753663385813),(230,7010609527555859275949),(233,1720503712730833002),(238,163831125254187),(239,1441321209710395437),(240,175929175679008),(241,1396163717401862169),(249,77380144857964063808143528),(251,15906177189),(253,22885007401),(255,131953275011240),(256,175925887361063),(257,8117526774615044030617),(258,27985281092),(259,140753327841467),(260,1459212463790161989),(268,1153061708111864023),(276,129758144315579),(278,102266796236850),(279,97318457409704),(280,131953275027628),(281,131955422773452),(298,130857387475119),(300,69825162887200),(303,1396146124410445846),(304,140754602025023),(305,3763473600595984793604),(320,614078712491900883347575062676),(324,16175177884),(326,113943546165192356291493914),(333,28790415430),(339,995399983804268701),(346,169328750338073),(363,21103076649220553042591711637287256068),(364,8670969634171584471212),(365,122106156644342787438133278),(374,139650796044470),(375,1121514519010992287),(376,9445818463006825767088),(378,56629412683817),(379,968391031162069145),(388,986405429872664729),(391,20106297634195713368549610292370259972),(396,11953868503918762827842),(401,1040444776170946718),(405,188022327468105),(410,12027664488512367419458),(411,12027736546106405347394),(424,207264116482073),(427,1720514711739875455),(431,67103500542409780936261790),(434,72846562344929316084162736),(435,1144030866068275284),(438,5172628539734807906794770336891055),(439,8855337967675236851762),(440,75264155603631956639121576),(442,767592344971099010696347295813),(445,3383355),(452,25692219484141622464217094),(461,2089281327771039405301756061679620),(462,6936818042713390014618),(464,23622950944),(468,23891517517),(483,70730278001255318868869272),(485,8376949635118416141639944547467270),(486,945889565199456730109604069442),(487,1080980471284957311),(488,117661771563207),(501,1513254010252525640),(503,8117540287063797227672),(504,114912791199944),(505,131955422757064),(506,131955422773448),(507,11275329595),(518,140204444623063),(519,77077913371531910118367390),(520,255041944849009795357267329028),(522,8634062631925674623125),(532,13355655255),(537,122610110759111),(555,188186834760201105790816354310),(565,2892119),(568,129207449116883),(585,140203907596471),(588,121510733455532),(590,193520154091600),(603,139652943790294),(605,37387422326820),(608,69826370822194),(612,1121522765751042260),(614,103366643761306),(618,227057674674255),(623,233653469216809),(628,2924855),(631,855786745819873430),(665,855786745484337306),(667,1071983718733234334),(668,69521204589670402503540886),(680,107598382825243280509370374),(681,3416427),(693,9187320822454331687062),(694,1148550411030585527),(702,132507192058014),(712,1144046262788374758),(713,1153051812507123899),(717,1612347497383387183),(718,1049465171914481850),(724,9445854489602069692568),(725,140753260732603),(726,116559507521573),(728,77380144857964063674138800),(733,3538994),(743,7896161328933473271870),(753,1153058407294771353),(757,103916332523676),(767,1080990368769048635),(771,1153058407294886057),(772,1040455773703495846),(783,1544782505105088537),(784,1153058409979502793),(785,1769950938648330244),(786,628930063954456742795341447322),(787,1787965337157812228),(788,27717001271),(789,1805979735667294212),(790,14794631044877875544068),(791,8120623109),(792,17180762173),(793,169328817659940),(794,3449189),(795,130857655943355),(796,3547457),(797,170434436251703),(799,19865600017),(800,3252489),(801,3350793),(802,169328817618985),(803,14499483139698522718212),(804,14610163604140780027908),(805,14794640053176776130566),(806,14942204997467551956996),(807,3473458),(808,14351918195407746891782),(809,23622975519),(810,14610172612439680614406),(811,3448882),(812,3506226),(813,1612349146651091017),(814,3514711),(815,3219733),(817,2285845),(818,3252503),(822,3449113),(823,3547447),(824,3547417),(825,3186971),(826,140204444549336),(829,3514715),(830,66527836299302),(831,3252519),(835,3449129),(836,188421),(838,3547433),(839,3416119),(846,1040453574143418569),(847,3449141),(850,3416114),(851,23891632173),(853,3449143),(856,3449161),(857,8523817015),(858,3416379),(860,3547451),(861,69823657410009292986499225),(862,8855401042261289664572),(863,1387201054408089659),(868,1148554810351927471),(869,3383643),(870,3416411),(872,15052921508301967499330),(873,2679109),(875,3252551),(878,69825901224009),(879,3481929),(880,23623073823),(882,131405800923300),(887,5839044658),(888,3449173),(890,1022569605499560375862868180996),(892,132507057496213),(894,140204444598494),(896,855786745484361755),(898,1121526613773295805),(899,93700901641122298884218921),(901,20670013481),(905,1121523314298650777),(909,3514721),(910,12618536819004387033146),(912,169334790389810),(913,124258908332215),(914,1153061708514156719),(917,8338730056619799150758),(919,860257355198947366),(920,15168323635),(921,9371765736944066945092),(923,3481963),(924,12618716960788445118551),(925,8043600154838470156311),(927,32947139636540034250833924),(928,120411020501188),(931,999919528296767686),(932,103916332368027),(933,1396148323769270310),(934,16107618355),(935,210019204644991),(936,122608030023835),(937,131956362322120),(938,8892402627248079315142),(941,7248314418),(942,8892402629447102578844),(946,1085498367852109980),(947,131405465313438),(948,1076484567702298788),(949,70125113957525223174881433),(950,574474002033287802400930152614),(956,23690469486),(957,8560262144282467025032),(958,129205368479898),(959,792365044123520032099499417618),(964,1396172513293557801),(971,64684910866723907872399414),(980,140203907703006),(985,633902378027517762805140512943),(986,231452902498345),(987,8855513644349823500479),(988,1153061708111470767),(990,1153061708111732943),(992,1148554810351870127),(994,7010591510958326538409),(995,117660227125299),(996,16107839691),(997,25636626463),(999,1080980471284957246),(1001,102265856147493),(1003,128657693196491),(1005,4058770141606545367113),(1006,139650191056955),(1007,572015983460802601),(1016,767593554413274295213503209522),(1027,140203907571899),(1086,7969961829224420925593),(1087,1044962122311188649),(1088,991282),(1089,14462598659850004201478),(1090,193138595101778536932424335364),(1091,2089281327771555914135819929124868),(1092,9187519002281500098761),(1093,9408897944465281007823),(1094,15906726044),(1095,2809906),(1096,3375225),(1097,186922681532441),(1098,4058770141606411051078),(1099,8120885318),(1100,3383607),(1101,3088695),(1102,1148547113099509926),(1103,188186834870841032338734891012),(1104,1751936540138848260),(1105,145655974592827369775372087065332959723524),(1106,1017911383730470949),(1107,140204444467390),(1108,8781708649255677542556),(1109,130307900022971),(1110,14832853164),(1111,69826370846770),(1112,129208120131762),(1113,12544929967999187386453),(1114,140202699612334),(1115,414379000178597913),(1116,11437445230550093021225),(1117,1080990366889853096),(1118,3481957),(1119,59379332751410),(1120,896326019355865056621791903851),(1121,1148548761293119647),(1122,3481959),(1123,1080994218401947820),(1124,2089303614319446410256819423412228),(1125,66524480421908),(1126,1148531167496462510),(1127,140203907727582),(1128,140203907596495),(1129,50583239729188),(1130,855786745283059866),(1131,8191345281054270775475),(1132,17181548747),(1133,855786745484402842),(1134,130305752391836),(1135,1148554810352320734),(1136,131404995747998),(1137,136904701427881),(1138,1582161660512826952449269436645382),(1139,1148549312122773662),(1140,1121518367436087446),(1141,195718774595620),(1142,3383655),(1143,3800344561397405089812),(1144,8120680477),(1145,2531449),(1146,792376537183740426608500523067),(1147,968391031363518614),(1148,188023401275471),(1149,69826169856050),(1150,3137879),(1151,8120827936),(1152,23892697124),(1153,999917329072120009),(1154,3383611),(1155,27984953380),(1156,1153061708514443471),(1157,990912328639176863),(1158,66527836299334),(1159,3383679),(1160,25301082174),(1161,130857387475127),(1162,67103500542409780936302778),(1163,131952670179387),(1164,3416405),(1165,1121518367436087494),(1166,2924885),(1167,46734143463444),(1168,3514709),(1169,1071986469458690235),(1170,66526158290964),(1171,1391646373677776938),(1172,3137657),(1173,3407993),(1174,140203504656559),(1175,66526628192324),(1176,3547445),(1177,66524480462884),(1178,986406529182982294),(1179,495452589698654258),(1180,20871340073),(1181,50583239688228),(1182,22817710085),(1183,1121523864994226360),(1184,93699573259368513571446868),(1185,1153061708514517182),(1186,71335294344902343942168731),(1187,1058466323385409690),(1188,391845606865444884),(1189,2531378),(1190,3481897),(1191,27717525631),(1192,27717001278),(1193,170435509993527),(1194,8523817022),(1195,20737679422),(1196,25636626487),(1197,4686017980310621388806),(1198,64684394357916781569884218),(1199,9445818464107208777777),(1200,3219739),(1201,9371630605862749847611),(1202,170432825581606),(1203,8117540287063797637321),(1204,1148554810352017561),(1205,127558852591799),(1206,3514649),(1207,1148544913472209071),(1208,2916357),(1209,3416421),(1210,8523817070),(1211,3416373),(1212,2302073),(1213,210015244394575),(1214,1720568580225490976),(1215,176475643199508),(1216,1153058409979633880),(1217,8781695141208057897161),(1218,8120926233),(1219,119860459299015),(1220,1153061707843354831),(1221,1153061707843297487),(1222,1607807609510068232),(1223,1148521271623344282),(1224,169337474662436),(1225,8781695141208057634985),(1226,1121523864993988761),(1227,210015244574799),(1228,66527366266918),(1229,51509674140279809521450803599419424772),(1230,127006345191574),(1231,696349),(1232,169328817692708),(1233,4685752240441661882376),(1234,3383639),(1235,3449175),(1236,69825901289551),(1237,69824827408446),(1238,572013783363952702),(1239,77682892812696235988861086),(1240,2531625),(1241,27717001275),(1242,140203706269759),(1243,210015244632119),(1244,136905372278937),(1245,1720507011534602367),(1246,1396207697866973234),(1247,1040432681274720406),(1248,7932928714643804070041),(1249,25637544063),(1250,8191340772507713486999),(1251,77077839544019371282784442),(1252,77380144848956864285180080),(1253,8191340772507713487006),(1254,1153061707037761695),(1255,8670969634170108092603),(1256,77380144830941916288123055),(1257,9445818460807668392136),(1258,140752119775435),(1259,1071984270166999215),(1260,132506722295983),(1261,70126220762173494508462216),(1262,140753663336636),(1263,136902687924377),(1264,9408879931715770310831),(1265,20737523748),(1266,7017978669840536462358482102829060),(1267,67103316034430050258829470),(1268,196269000269892),(1269,13758865594),(1270,59379802611785),(1271,1387155418501234713),(1272,8523309111),(1273,188023401275465),(1274,1071985919098437788),(1275,846779546229620799),(1276,1531270607113969701),(1277,8121057348),(1278,195720318197833),(1279,186923151433753),(1280,131953879072889),(1281,1148544913539522743),(1282,479132860288274297792284484812926407983108),(1283,8892393620597372223599),(1284,195718774595625),(1285,14315015698961427202052),(1286,153937332346902),(1287,139654083371063),(1288,175925820317728),(1289,20670013476),(1290,484583194241461855984767061255241351610372),(1291,1153061706769293471),(1292,140202699579566),(1293,1121517267924459668),(1294,170428463505430),(1295,175926021677081),(1296,7932955736241568293017),(1297,210015244607591),(1298,1765455589385273416),(1299,170430141227039),(1300,69827109412967),(1301,1720503715952541823),(1302,170427993604118),(1303,1085498367852232874),(1304,172627285237786),(1305,153933574250518),(1306,175925887369241),(1307,4685968424769788723238),(1308,14832804012),(1309,762596756419381985846583492614),(1310,130857655845051),(1311,136905372786872),(1312,14832050201),(1313,195720251088973),(1314,1612345296145539113),(1315,1396148323769270294),(1316,210022493020287),(1317,1477228511432826888),(1318,129205368488123),(1319,1076469725167837367),(1320,1261055728110739476),(1321,1121523864993865881),(1322,1612358492768493638),(1323,421967250557172199599835663569578553819140),(1324,66526292525078),(1325,1153043565163274450),(1326,7248166948),(1327,140753260478620),(1328,986405429872984219),(1329,8121057316),(1330,66524480307220),(1331,140203907711196),(1332,175926021685273),(1333,1441221703773937689),(1334,140203907711164),(1335,1153038615817199803),(1336,66526158331955),(1337,25636626491),(1338,1153058408503091397),(1339,15839494205),(1340,1612349146651091011),(1341,188573156950054),(1342,66526158331940),(1343,140753663393979),(1344,188022327336991),(1345,25637150847),(1346,1053968769125179513),(1347,186923151433801),(1348,4706034071855447284954699705802777),(1349,210022828523647),(1350,463921344993206345),(1351,1153061708312797359),(1352,8120729636),(1353,136905372688571),(1354,47834460266518),(1355,172627486793754),(1356,129757137559725),(1357,72544183244007777487913115),(1358,8120885270),(1359,188022327271449),(1360,117112149319766),(1361,66526628192276),(1362,12483739699),(1363,3088727),(1364,210562651430980),(1365,23623073817),(1366,6174711833),(1367,140203907580091),(1368,855786745887121574),(1369,50583373799449),(1370,23891312681),(1371,169328817545236),(1372,47832715681817),(1373,140203907670238),(1374,3383346),(1375,382846104527847465),(1376,3449191),(1377,107606351922296704616431652),(1378,3137847),(1379,1612349146650828841),(1380,140753663516892),(1381,13691756731),(1382,121510330605755),(1383,140203907522747),(1384,8670969634171383144620),(1385,1153061708514123951),(1386,1720503712730832999),(1387,69826169856038),(1388,1720563082667417631),(1389,8080529691030267969695),(1390,50583239729193),(1391,1153061707843092655),(1392,8120655908),(1393,130857723322570),(1394,131957302050973),(1395,23891640361),(1396,8523251547150365376681),(1397,1022421581568557210),(1398,8560293671679284551816),(1399,60480052453446),(1400,60480052453449),(1401,855786745484230699),(1402,828762948696850495),(1403,117660227412054),(1404,15905792068),(1405,572017629976821792),(1406,124259512541362),(1407,1148548761561784510),(1408,8634031099579511013482),(1409,238048428646425),(1410,1148547113099706558),(1411,7896161310237211942935),(1412,1396149973305188390),(1413,104466222637223),(1414,14228349077),(1415,77380661380309477790277847),(1416,1396146124410462255),(1417,1261089811427696648),(1418,127254089643612144675110916),(1419,1062978720179642575),(1420,9371909862031505948798),(1421,9445818460807802511536),(1422,1148549312122904759),(1423,572015983461064726),(1424,8523251548799699968169),(1425,128656686538949),(1426,8523817019),(1427,8560329705974331408550),(1428,3088434),(1429,1085498367583903945),(1430,8523309097),(1431,75264118759691101836599449),(1432,186923084324941),(1433,22817710157),(1434,3416123),(1435,483369),(1436,9187537021078324543675),(1437,3137586),(1438,62266727195152508242870422),(1439,27918327867),(1440,8523309106),(1441,17047027771),(1442,9187514500881164435643),(1443,1153058409375260825),(1444,567647814387152177130150909221282089320452),(1445,1153058408301666473),(1446,206724830806106),(1447,27649335337),(1448,50583239688242),(1449,116559507521595),(1450,1153058408234557609),(1451,991291),(1452,136354072313915),(1453,51509674140279809521464314400583319556),(1454,1153058407294886041),(1455,2883601),(1456,1153058409308414153),(1457,1153058409308397769),(1458,1144016572148334655),(1459,1845887460767726323996291728719876),(1460,1153058408301519001),(1461,1153058408100192409),(1462,8120655913),(1463,1022421581367271574),(1464,70125556787483129102762137),(1465,1558295503815565335),(1466,1540363028318830744),(1467,571990141984759833),(1468,93699647181460495489728571),(1469,69823149604889),(1470,169328817659924),(1471,186923084324889),(1472,995415378645057725),(1473,571692156717827249231937126173444837261316),(1474,7932955736791659724953),(1475,193519751372873),(1476,193520154026057),(1477,960747859315217389068165971972),(1478,8117535783464170193049),(1479,140203907309743),(1480,7896107275837910982715),(1481,23624032348),(1482,169328750510100),(1483,1148554810352115913),(1484,8191327264458147291289),(1485,999917329071923353),(1486,1261048030589820950),(1487,1121513418693992617),(1488,1153058409375523029),(1489,8523333682),(1490,1040443),(1491,186923084324937),(1492,69822948122649),(1493,56630687850546),(1494,14499559723433250127876),(1495,131957301846222),(1496,15906439365),(1497,128657827389637),(1498,24025817095),(1499,169330495340573),(1500,9187464955235801686169),(1501,23623016477),(1502,21475319839),(1503,66196289538246061134823594),(1504,64079783738999408716857394),(1505,72241877839982844467003528),(1506,1153058409308299417),(1507,1531274456545697817),(1508,12988021087949090816072),(1509,1720568580225597519),(1510,66526628192275),(1511,69521425973122233628549320),(1512,12684951717),(1513,8523364151435908554902),(1514,8523364151435908800665),(1515,1153058408234410137),(1516,414377898989207572),(1517,117268608628417157407047684),(1518,27918327870),(1519,6896781920933711382189141232058372),(1520,8892402627248079429833),(1521,1477227411921223688),(1522,188023938146383),(1523,186923151433747),(1524,67103463608383188617068695),(1525,188022327042067),(1526,227056064061513),(1527,1121517267924459541),(1528,968378385838825625),(1529,193519348686880),(1530,9150639029325103300719),(1531,188022326992915),(1532,25234964487),(1533,12214804485),(1534,1477228511835529224),(1535,46733405413401),(1536,69824693100569),(1537,10403119253),(1538,104465954169007),(1539,162730472685576),(1540,19864559623),(1541,8781690634857772146863),(1542,616560638564835967172504641687),(1543,8117553796212875002005),(1544,229254281904154),(1545,190221618995229),(1546,15772303538),(1547,15772303543),(1548,1144036915529965726),(1549,175930383753241),(1550,42540346715011034460966101583880421512),(1551,8523309081),(1552,186923151433757),(1553,22817710109),(1554,75263823616291722141278360),(1555,128106796474565),(1556,23623073809),(1557,7379535382585918791752),(1558,120411020501140),(1559,8117535783464169840788),(1560,990910129817329860),(1561,23622557717),(1562,188022327418947),(1563,14094393464882963333247),(1564,141304291860606),(1565,67103463621898386485379224),(1566,67103500542409781875867800),(1567,13624737989),(1568,8117540287063797620936),(1569,2531387),(1570,15838453821),(1571,767586904288383888701740711998),(1572,22952468567),(1573,22951944199),(1574,130304812990620),(1575,1544752266052026376),(1576,126458804109511),(1577,69521462848593783112138902),(1578,8892389116999288766630),(1579,990910129817362633),(1580,169328817414163),(1581,100065961246871),(1582,1148544913002586302),(1583,10330996419978118742038),(1584,28253716516),(1585,963211045192985788600021024774),(1586,28253716521),(1588,2547762),(1589,8670956116224333275310),(1590,66526561083412),(1591,8523224525002509721750),(1592,12618608891991587749990),(1593,3959873558),(1594,9445881516148173267102),(1595,117572721930475793989894150),(1596,14966595740),(1597,990912328840634522),(1598,210470662272342588258800156676),(1599,1121515067961442473),(1600,9187528014428490023111),(1601,1153061708111863998),(1602,131398552444998),(1603,22884876320),(1604,1153058408301404313),(1605,1153058408234295449),(1608,102266796236921),(1609,8121057321),(1610,1396185707164614694),(1611,1062978720179380399),(1612,20669939757),(1613,71032472495102539003814066),(1614,21475344413),(1615,8191322758109136625814),(1616,188022327271455),(1617,56630687899698),(1618,945890769034245238156711133275),(1619,990912328840544404),(1620,120410819035284),(1621,9408915964910835843255),(1622,72544109294885952004866184),(1624,1121523315305283753),(1625,1116992771199557683),(1626,1144045709810909342),(1627,10293625490892744949764),(1628,1148531167496429742),(1629,9445818463005819003055),(1630,188022327271443),(1631,8781695141206178521257),(1632,69824827285529),(1633,25703407638),(1634,1396247838094508054),(1635,27984846867),(1636,170979897163798),(1637,9150553436196930125975),(1638,3416083),(1639,855784546460942375),(1640,1148548761762881719),(1641,70428120337833205308014750),(1642,131954214576300),(1643,175926021677104),(1644,140203907596478),(1645,631421964218832994419017760942),(1646,195717969240100),(1647,1720444883825385534),(1648,572017632728244265),(1649,1153061708514549950),(1650,7248240681),(1651,162730741145638),(1652,855784546461073431),(1653,8080646800015889784982),(1654,20669898772),(1655,8892402627248079167657),(1656,140203907727550),(1657,140203907670206),(1658,46734143463449),(1659,10330568524683647590420),(1660,188022327074841),(1661,1612358492499599398),(1662,267919925828286292564210884132610034374600720658776068),(1663,1040455772025438319),(1664,64382716206256697879199880),(1665,977398230617915541),(1666,8080633281519486861468),(1667,12684820629),(1668,8117526774614708428952),(1669,9408663729243554046105),(1670,188022327386179),(1671,7896035226496384942232),(1672,5839044663),(1673,1071984270166999223),(1674,122607761555607),(1675,8523364153085176234136),(1676,927841590474686518),(1677,8781695141208057569449),(1678,28253388836),(1679,6107602969),(1681,1121517267924459716),(1682,3137883),(1683,27716673606),(1684,140203907334319),(1686,1153058409979240617),(1687,1747441190875791432),(1688,140201558532279),(1689,7969853728537095381128),(1691,130857387475110),(1692,9408879927317589729454),(1693,12988021080252375171104),(1694,25703448601),(1695,66498779337643686885818418),(1696,8634067138824910708890),(1697,1612347497383321638),(1698,1612347497383321641),(1699,117659959255191),(1700,842270998262964375),(1702,8670956115124821647538),(1703,990912328102305951),(1704,15348808079693894058046),(1706,140201558532283),(1707,129757137699003),(1708,66524413313044),(1709,93700237423229859704143944),(1710,1144050660902011100),(1711,1080990367828598855),(1712,15503868082),(1713,9408830389920309264538),(1714,136355549347948),(1715,109964384772282),(1716,1080992568865447974),(1717,1144046262452797478),(1718,572015983461064774),(1719,8855491124150649479255),(1720,9372026982013318381768),(1721,9408825884671951364297),(1722,1062978719843868847),(1723,1720507014756221055),(1724,1080980471620780184),(1725,11806952137353191014462),(1726,15168323751),(1727,1080995317913796767),(1728,954863182198333499),(1729,102265185853589),(1730,990912328840503455),(1732,15503868091),(1733,113812272791734),(1734,20671053829),(1735,131953609662523),(1736,963872586113998934),(1737,94909827262544455701856282),(1738,75263823593768775060996251),(1739,1616862092395864126),(1743,486435493899624503),(1745,56628808704041),(1746,1143997876692287573),(1747,1144030863786229852),(1748,139650460352638),(1749,12483739769),(1750,12544740833309257072694),(1752,15168323771),(1754,1148548761762848943),(1756,14832853189),(1757,1080992568865448047),(1758,1144050657008746559),(1759,1053944575909773375),(1760,999919527893991621),(1761,1603383733200126010),(1762,70730646904592900950057044),(1764,129757137707194),(1765,1062970471761879226),(1766,131407344656581),(1768,122608030015637),(1769,1720503712999268458),(1770,1144046262788341919),(1771,12618608891993601409108),(1772,950363987262169238),(1773,8117553796212875280533),(1774,1080992568194859165),(1775,84632703417257186367586324),(1776,129758144315565),(1777,1071986469458526366),(1779,837769594772381754),(1780,9372026982013318119592),(1781,64685132263725575643144350),(1782,8634112146777865838632),(1784,1148550411030216862),(1785,140203236311215),(1786,12618608891992795955254),(1787,12618608876592048971834),(1788,1261139851287396374),(1789,1080980469003001878),(1790,7785453845094555959446),(1791,12618626906388083589175),(1793,8154447284909244899501),(1794,990912328102043799),(1795,8117540287063797244057),(1796,8191322758108935348379),(1797,1035930177400258623),(1798,8855405545860984135801),(1799,131953878958207),(1800,108207347321653604620550230),(1801,900822188578897983),(1802,15168323767),(1803,50583239688233),(1804,1035927976698961979),(1805,1387235140342431803),(1807,113811936993429),(1809,1080990368769048647),(1811,1035927978377003071),(1812,139654084345919),(1813,27717927098),(1814,16107651193),(1815,8486403086201045958741),(1816,950363987530563738),(1817,589325654989379256912983703718),(1818,113262516986039),(1820,999919528095088794),(1822,3137899),(1824,819738699293483032),(1825,8191340774156578275486),(1826,1612358492499599401),(1828,72846488485888830205403332),(1829,131407344664779),(1830,10331131546663133855766),(1831,3136257261247286870022),(1832,140752388317397),(1834,9371999948312939389012),(1835,9371999941715869622344),(1836,9371999949412451016790),(1838,382846104527921193),(1841,1144030867007455301),(1842,1080980471284957276),(1845,76774168999846745152856114),(1846,1540359729783324694),(1847,50583239729202),(1848,9371846801737359523925),(1850,9408911456362869244086),(1851,382846104460738601),(1855,5192928283219387810074863796429015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108816 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6be2fa83bf1595 0x11bc2f481c70551 0x60c5a241c7915a 0x265428b8b2f1912) (w 0x60e59c84c904fa 0x13240c18bb91bd1 0x365c52a41839672 0x1dc160887110d6)) (q (w 0x1f121dfc747064a 0x17a3e2c24105ba 0x21e252ac4a9095a 0x9e43e28a55077e) (w 0xa8a1dfc4c91672 0x176c2f085e904ce 0x10e4120851d179e 0x7c40ff426787fa))) (q (q (w 0xce471a8e330546 0x1d1c0ae816104ce 0x99e1fe87230482 0x1d1e2a385e71181) (w 0xaec0ff81610445 0x1dbc2a987470bea 0x71c13488710bf2 0xd0c2ed85e10876)) (q (w 0xff439182410a3a 0x132452a82dd0952 0x5cc6b441c79b76 0x9d2111c2dd1562) (w 0xeec190426982ba 0x17541038baf06e6 0x8c0e382230ef6 0x21e42648a550952)))) (q (q (q (w 0x295416e8269086a 0x90439183bf04ce 0x2ce42c884c907fa 0x1343eb41c78306) (w 0x316c057848508fe 0x21aa103c3fd0872 0x2f7c3f7422389ca 0x88a133c78d0f9a)) (q (w 0x30dc3b88ac11b76 0x2bc21d832510f2 0x60c0e38207095a 0x60e59c84c907fa) (w 0x11f41f1849f07e5 0x174c23a8a5a838f 0x6140b08cad0552 0x17c0e3838b1596))) (q (q (w 0x1114012843d015a 0xff439182410892 0x15aa0e3c2790f8a 0x71a103c431030a) (w 0x9e43e2820714aa 0x135c0f2889e838f 0x20fc18a88eb0652 0x331c52189711776)) (q (w 0x2ed4438884d16be 0x2822103cdbb09ca 0x64061866b12e6 0x20fc3f9880902a2) (w 0x21c41608cde8447 0x23140ae877304ea 0x23421e832509ca 0x9046dd886b0446))))) (q (q (q (q (w 0x88e26483fd0e46 0x5cc134ce3504e9 0x12a4217887115ae 0x9040e3884d0446) (w 0x21e443584490b22 0x2ce42648183088a 0x2b0438d8206838f 0x1dc43b787750c6a)) (q (w 0x111440e886b186e 0x60c43c81c70992 0x1f5c23f41839672 0x2ac29c41c7890a) (w 0x88e1e78878840f 0x2c425483fd040e 0x9c2103c4c90306 0x10bc0c483bf8486))) (q (q (w 0x12b42548279040e 0x62626481830162 0x20cc42882391cd5 0x26521f9c3cf040f) (w 0x62428e83f304f6 0x31fa0c4c1830992 0x63c1df43f384f2 0x29541e780ab04f6)) (q (w 0x36a426481830162 0x60c0c4844507e6 0x2d0441741898992 0x60c0c48879154a) (w 0x2d944b188508307 0x145c52941899066 0x1fec670880e877f 0xddc1d98232879f)))) (q (q (q (w 0x5a45f4437786f2 0x10c61fe84370872 0x11d656a8e270bf9 0x305229cc61b1a59) (w 0x3654242456b848a 0x243c23a459187fa 0x1f3654981828ee7 0x16e42d78215045d)) (q (w 0xe761ce82a88faf 0x17a460c5bf04e9 0x2b24456846d0092 0x12b425481830c36) (w 0x12626487cd0162 0x209441187b50ff5 0x81c5158b430ee2 0x186c29c862117ae))) (q (q (w 0x1243e681830992 0x44c1c9848288db 0x17c42f689eb0512 0xf3c41547b587fa) (w 0x16d42af8da91686 0xa2428985ef03e2 0x128445689d307e2 0x12431087b5093e)) (q (w 0x12a40c1846d0c36 0x12626487cd0162 0x2ac13d8b3d1709 0xf3e2228c7e8307) (w 0x1edc47083db0b21 0x16ac30889cd05c2 0x2c425586150dfa 0x2c626480490956)))))) (q (q (q (q (q (w 0x18645878e7f0bb5 0x132402484ab0162 0x11b611b89ee8163 0x38ba264c69b0c65) (w 0x14742ed459195e2 0x38c423f45ab9912 0x7c4151462183a2 0x2cea0f4c22f03d2)) (q (w 0x9e43e247b5846e 0x1f1672b883a8f6f 0x1daa3e6c32f1a21 0x13fa3b5c51704fa) (w 0x2c2a4b1c4fd07be 0x13ea4e9c49f1596 0x238a504c3db07ae 0x1d9c27d4a558682))) (q (q (w 0x380c6d84a5b89fe 0x29540584b0f915a 0x2c8613c8b2094ab 0x235c597c5570be9) (w 0x120246bc5c315a2 0x15541c685f5128a 0x155646b85c11a9a 0xd862f083610371)) (q (w 0xa8c3b582ad0d79 0x13f42cb81d1042a 0x15546d885c1030e 0x2c45908a550a1a) (w 0x1dae05884d1161e 0x2b6a46bc36f1099 0x2516281853702b2 0x1b9423d81f7035d)))) (q (q (q (w 0xc7c4a285970c42 0xfd46d885c10682 0xfd605885550ed6 0x13f40c88159177d) (w 0xa8c15d81708323 0x6442cb81d10dca 0xfd42858db10b82 0x2c3c3b580b10aaa)) (q (w 0x11ee26880b087eb 0x87c2cb43f587ea 0x28f210fc4ff09f6 0x8dc51b45558b0a) (w 0x157c43c881d059e 0x258c27d896b02e6 0x30322c2c0b107ea 0x244c4ce826d07b6))) (q (q (w 0x33d43fb46218326 0x1b964288843101a 0x1af62e980d70d79 0x2241f183b70bda) (w 0x2b2c15e838b02a6 0x9c2818b0b055a 0x188405b858511c6 0xfd402680b1048a)) (q (w 0xaec14f872a876f 0x1cd44d38b7487c7 0x174c06b8b010e8e 0x2c340a983e30be2) (w 0xf5424081af01e6 0xedc2af84f307b6 0x16144718027063e 0x15541228621016e))))) (q (q (q (q (w 0x2de1fa804d0162 0x216421188fd1515 0xc540b584ba876f 0x21444218821101a) (w 0x2c2c0c982ad076e 0x235a1dbc963030e 0x175406f8ab10e9a 0x9c1f185f10ba6)) (q (w 0x2c341db850d09ea 0x1345728153064a 0xf441eb81af0902 0x1554122831f016e) (w 0x2de58780b107ea 0x8dc352876f136d 0x188443c881d01bf 0x31c2af833b048a))) (q (q (w 0x13c02680b70a16 0x258a063c3f50162 0xfd405b850b13a6 0x2c426880c70162) (w 0x31e1fe8d88816f 0x204a05bc0b1016e 0x2a4c05b43b792b2 0xaa4079888c816f)) (q (w 0x273c23881d70bea 0x1bbc42c43d1848a 0xc9471a881d046e 0x2bf46b083d1043e) (w 0x87e05880b7048a 0x23621f1c2210b2d 0x22424f84810d7a 0xaa415682bd1596)))) (q (q (q (w 0x3d409d813102b2 0x9c1a085370a06 0xf8c10f850d0a16 0x38d46b08afd07a2) (w 0x11ec05b80b1048a 0x17447084fc843f 0x72c15443d194b6 0x127c4568acb0397)) (q (w 0xf5c48943e3848a 0xf8c24043f587b6 0x58c0fb85f487c7 0xf8c150829908e6) (w 0x64c4b1850d07ea 0x87c027804d05e6 0x2dc05882450b86 0x7de0b58808816f))) (q (q (w 0x2de549847b016d 0x20fa10fc8b310a1 0xf8e3f9880919ea 0x1fda239ce7110a1) (w 0x78e42e882103c6 0x170423b81930c49 0x18246be804f009a 0x13f223dc0b70162)) (q (w 0x13f2240c2170436 0x952108c2150422 0xf44110850b0682 0x85602f81d10556) (w 0x2512110c42310b1 0x1df42cb81911902 0x11dc10a804b027e 0x11ec1228d6115fa))))))) (q (q (q (q (q (q (w 0x13ea05bc0b70162 0x2da10ac3dd07c2 0x1aac50e40b79526 0x32c01142558ee2) (w 0x11143bd843b0bc2 0x2da23dc5bd067a 0x1bf205bc0b109a2 0xb8c4b744f58b1a)) (q (w 0x155427a805e8aab 0x64227ac0b70162 0x91402f8d550b1e 0x12bc058819189a2) (w 0x37ca2c2c0b709ea 0x142c2e9c05f0682 0x13d425584af0b0a 0x273227ac0b70162))) (q (q (w 0x13d605b84f50c2a 0x16164178b091039 0x182641288bf1045 0x63413c876d15d1) (w 0x18961a08a5a8c43 0x2d2a2c3c5871a35 0x29d468446bd8896 0x1d1e1fd849b0be2)) (q (w 0x1d1c2278a750e81 0x1d3670d882a8e8f 0x182c3b5c137038d 0x113c644460b85d6) (w 0x11ae23584ca8ef7 0x22ce02f87671785 0xfec71c849907dd 0x12661fd8c3a87df)))) (q (q (q (w 0x35823a3c6150e8d 0xb9c56f48d78486 0x251630a860e91c3 0x184a4dbc58d1ce9) (w 0x12c4312476b8ed6 0xfec2b549cf895e 0x174e25885d293a7 0xadc3164a55895e)) (q (w 0x28262688a0894eb 0x11f2549c3fb1b11 0xab469f4a099412 0x16166c7858495b7) (w 0x163c0c583410a01 0x2bf630b81c88317 0x2a6c026803d0725 0x2c3648a86129603))) (q (q (w 0x390a587c8cb10ed 0x30fc23f8abb1602 0x295454983fb08fa 0x1dae026876a94ab) (w 0x296a52ac49b14a9 0x22d43a3834106da 0x12bc2588a55099e 0x320c2d3853e86db)) (q (w 0xd0444e805d042e 0xdb44e78583099e 0x133c25784b1116a 0x126c48a421794aa) (w 0x85c1b6cdc1160a 0x85e52a8a9307f6 0x334a2d3c4ab1619 0x2a4c2d384f11c12))))) (q (q (q (q (w 0xfec23e847f187e 0x169e24d82170956 0x230c02f849b1411 0x2456255855507f6) (w 0x126c23f80f50321 0x12ac1fd89150b1a 0x390a0c8c2170b4e 0xfec3b585a79b82)) (q (w 0x1dae0c882170956 0x110c725803d0931 0x30fc1af81350872 0x12ac1fd847d08fe) (w 0x126c3b58191042e 0x66c461805e8323 0x160c26784ab0aaa 0x66c1fd836c8337))) (q (q (w 0x6460c882170956 0x35520cdc3fb1b61 0x29bc2f84217895e 0x12660b082a286db) (w 0x25dc11b824d055a 0x16fc2e3881d0eb2 0x3242df826f10ee 0x1164069841708b2)) (q (w 0xfec653841700e6 0x66c3a382170956 0x19840b6862c8ed7 0x106422c80b90106) (w 0x232c0398bf7020a 0x8dc31789330602 0x18e440e885900aa 0x1d8c6f586df134a)))) (q (q (q (w 0x8940ff875f0eae 0x181443b8e330b8e 0x12bc1fd840114de 0xe5c01e84ab0962) (w 0xa8c156815d063a 0x16fc45a876b03a2 0x1d1c0c882170336 0xabc69f40558936)) (q (w 0x21dc41781058472 0x7e60fc88c68337 0x1543a383fb0335 0x1d246ee875083ff) (w 0x17c45728c4c842f 0x85c6a046058bda 0x15425881ff042f 0x355415140558936))) (q (q (w 0x746122805f03a2 0x139202acafd00a9 0x184c2af81ff9c46 0x171c3af88c510d6) (w 0x444043844305c6 0x644654874106be 0x11f4591804b08fe 0x44602783fb00aa)) (q (w 0xd7c2c082e30c25 0x11f40278b230096 0x44608883fb00aa 0xa7e14f88dd0be9) (w 0xa8c565838b00bd 0x3446568d6486bf 0x1464601815d01a6 0x2ec42a38ca90e82)))))) (q (q (q (q (q (w 0xd7c14c85c30bea 0x3cc07a8245053e 0xfec23f847d0322 0x44602a87470222) (w 0x11f40888c3f0335 0x2bf43a383fb00aa 0x35601380d48223 0x4420cdc3e5140d)) (q (w 0x185c43b41118936 0x44402a87471ca2 0x171c5f6875680ab 0x44641f886b10b2) (w 0x1d1c43b81910956 0xfec2d3419195fa 0x126c2ab8a98853f 0x1540c882d906bf))) (q (q (w 0x170c11a8d3e85b3 0x134c2fa82ad187e 0x11f414f80f1111a 0x1541fd849b08fe) (w 0x30f214fc2d90322 0xa7c43b42d987f6 0x1540c887a90e8e 0xec4530848280ab)) (q (w 0x7420c8c3fb0636 0x12bc02a81911596 0xc6c68241918962 0x17d456582bb057a) (w 0x329a0c8c19100aa 0x7461fd84171a06 0x377214fc03b0636 0x15465381d10236)))) (q (q (q (w 0x64425882170717 0xe941cf84c28323 0xe7e26889d6842f 0x13ba0c8c49b0321) (w 0x33dc05f881d011a 0x172c0a8876112da 0x17d205fc8590fe6 0xc2c14f8acb15f2)) (q (w 0x15423f80f303a2 0x74624d819107f6 0x7460e8874710ed 0xb620e6c2e30399) (w 0x71a101c3fb0406 0x126c1c542d987ae 0x13401c80f68717 0x11fc23e8b231536))) (q (q (w 0x7440c883fb0936 0x4146ef41918716 0x4162e3876112da 0x207c42d89490fe9) (w 0x305c08281d19062 0x32a422689d300e6 0x1d1c1fd849b0e82 0x416255819100aa)) (q (w 0x416082820300a9 0x412101c2830365 0xd641cf41058936 0x12bc2c18537116a) (w 0x26bc2f643598962 0x12c42578309111a 0xe2e24d80550322 0x305c0e8c9fb03a1))))) (q (q (q (q (w 0xda42a38c2d00e6 0x15418583fb034e 0x4141c5819113a6 0x378a1b4c7470956) (w 0x8146a8439f95f2 0x378c1618547040b 0xc2c1cf8831103e 0x17d42a381d0873f)) (q (w 0x22ea0e8c0731a0e 0x10641b5839f1166 0xda460b828303a2 0xfec24d89d30716) (w 0xd6425884af0616 0x12ac02a8191020a 0x309c29b41d18e8e 0x160c4458d8507a2))) (q (q (w 0xfec24d8b05099e 0xd6602a831b0322 0x3de01f835f01ed 0x10fc60b89b50409) (w 0xfbc2fa85470a6a 0x3dc01c83090226 0xc6c18581910e8e 0x11f423f810500aa)) (q (w 0x3de1fd81d10936 0x126c07f8073161d 0xa0c0d988ba81ff 0x7d42e1815b01fe) (w 0x17d455282ad03e2 0xfc44684d3182e 0x3dc07a80f10b3a 0x6441fd849b08fe)))) (q (q (q (w 0x4140e883590636 0x9d202ac74700aa 0xb9c0c780f18486 0x15657e805481ef) (w 0x6d207fc5070035 0xb9430941058042 0x64616c8484831f 0x8820e8c0211a01)) (q (w 0x8162e38757134a 0xa0e25784ab0ba5 0x151c184c9fd107d 0x11e446d43598bea) (w 0xd642f3831f035e 0x171c3ac8973109a 0x1d4c02a85bf10ee 0x236a0d7c2e30c1e))) (q (q (w 0x235218fc5c108ee 0x36c21acc8ad08de 0xb8c1ac831f035e 0x1d7c46281fe835f) (w 0x163c43b85c710d6 0x6be25581af0abe 0xa0c0ffce2d0131 0x6be02a84ab035e)) (q (w 0x2a4218fc50f197d 0x4260b581090806 0x2814084831f1011 0x2ccc61186a7064a) (w 0x1eac3c888710442 0x269438d8b5f109a 0x1d844b9891912ee 0x7f42e387590eae)))))))) (q (q (q (q (q (q (q (w 0x163c0d783470956 0x20721acc87700aa 0x194440480eb144e 0x23450581090fe6) (w 0x23e43538a05028e 0x8846118b33084a 0x1e4442c887110d6 0x7f4171884d0f56)) (q (w 0x1d644bb891912e6 0x2d7c3ab89a51132 0x3ae2e387610e36 0x38aa084c16f1195) (w 0x1542e3875701d6 0x12ac1ac81af068e 0x357c211414790ee 0x5be2e38757134a))) (q (q (w 0x23820c5c50d0315 0x26f428041af8c2a 0x1bbc2dd83250cde 0xabc72e43598586) (w 0x20fc0c5880906bf 0xd640d7881c8317 0x142c42c858f0472 0x12ac426882f0316)) (q (w 0x15427a80b1095e 0x2db43ff4147828e 0x29f20c5c84f104a 0x209a0d7c8230fa6) (w 0x27621acc831112e 0x3fe0a3828301fe 0x34a2141cb8f028d 0x12bc30b85b10426)))) (q (q (q (w 0x51c07f801b0b02 0x220c1f586528037 0x1a9c01886470dd6 0x2d5c41240319486) (w 0x1d6459a882a86d3 0x7f45dd803086d7 0x312c48c893d12e6 0xdac4d284230666)) (q (w 0x1d5c3b0871b16be 0xda400d83470eb2 0x12ac07f82830132 0x26c37a401b80aa) (w 0x1f44434881b084a 0x1d5c00d89a50f1e 0x7f430b8a8f0b96 0xa0c04c81470b02))) (q (q (w 0x2bdc07f84ab00aa 0x15407f82830132 0xd744e8401b8956 0x84c4c085010b62) (w 0x1b2430c8505043a 0x51c2c0801b0162 0x213200dc4af00aa 0x5cc2c2403180aa)) (q (w 0x884192889d1816 0x1d5c44c89a5105e 0x133c255858b125a 0x3fe43b85c70036) (w 0x51e2c586170f65 0x104207fc01b01fe 0x108c212809b013a 0x1e0c4158827101e))))) (q (q (q (q (w 0x24b410280988443 0x81602a84ab0036 0xccc198823d16b5 0x2164435881d1b1e) (w 0x2d7c11088990f22 0x1d5c4d287610e36 0x6c49680990b8e 0x81402a84ab03fa)) (q (w 0x109404680f6840b 0x21642e38757134a 0x15449684ab0132 0x51c07f801b040a) (w 0x320444e40ff8036 0x12bc255821d07a2 0x15405884cf0962 0x133c2868586828f))) (q (q (w 0x51c30a8c82840b 0x6c07f80550162 0x3fe00888e48037 0x21da00dc01b1169) (w 0xb9c55d85551402 0x191a0a3c01b12de 0x29e44cd421d8562 0x1d7c3ab88c51132)) (q (w 0x160446742218ba2 0x5bc1a380ea8507 0x6c30940eb8842 0x51c02a80ea8563) (w 0x171a075c877125a 0x3ac0ff436986d6 0x3ae02a8421028e 0x203c66384110535)))) (q (q (q (w 0x3aa0a3c919127a 0x13aa075c01b0506 0xa0c43541ff84ae 0x216212bc01b0aaa) (w 0xa6e00d80eb0506 0x33c56388b31011 0x2bc40e8519019a 0xc9403e843713ce)) (q (w 0xff42aa804b09ca 0x2bfc2af804f0036 0x1d7c462829b05c6 0x95c00d82830b96) (w 0xa6e0558df884af 0x172c3b0896d10b2 0x9043b38275011a 0x154141825719a2))) (q (q (w 0x6c075804b009e 0x3ac42c425785c6 0xdae35a8a9681d7 0x6c4b782e71401) (w 0x95c50042e784ae 0x1f4046829a84af 0x157c02a84e5064a 0x1d7c462886b1b6a)) (q (w 0x95c2e3876112da 0xa0c00d80eb05ce 0x2ffc3f140eb8036 0x6c141887684af) (w 0x2ffc3fa40eb81d6 0x2c42c786fc8507 0x3ae00d805501d6 0x220214dc3151081)))))) (q (q (q (q (q (w 0xe2e40e82e7846e 0xe7e00d8abb10ee 0x258a1f7c3151249 0x2fa237c4d1030e) (w 0x213443b87f300fe 0xaac0ac899d014e 0x9042c6805f01ea 0x3ac1cf8cd105c2)) (q (w 0x2fe00d8abb00aa 0x540088a590f49 0x11de65e88a0873f 0x5400884270f49) (w 0x2fc716887688f3 0x355205fc01b1576 0x2092255ccd911a2 0x1d5c25584af86f6))) (q (q (w 0x6c02a884d0b96 0x185c4e68df08957 0x109a277c86b0963 0x220411f841103fe) (w 0x24f43af88c50faa 0x269465087591232 0x157c46785cb0eae 0x308c076807083ff)) (q (w 0x220c464888712c2 0x2464143845d0faa 0x7fc2738a79100e 0x24f43b1875f118a) (w 0x23e465087591232 0x166c2e58757134a 0x11e42e5875f118a 0x12ac2e58757134a)))) (q (q (q (w 0x6c07580bf09de 0x27344688d1883ff 0x6c0ff881d0c2e 0x209a0ffcdab01d6) (w 0x172c3ab84b106f6 0x3ac00d81ff10b2 0x7fc173881a83ff 0xdee258887683ff)) (q (w 0x6c02a81ff0132 0xda204cc0bf01d6 0x7fe075801b09de 0xda666c88d11971) (w 0x3362255cd3119b5 0x6c07584ab1972 0x33c28d83788957 0x2346fc82770196))) (q (q (w 0x20fc0b9803504ea 0xb8402a865b09ce 0x1d84462896d0482 0xf7c1ea85cb0ebe) (w 0x23440ff8cd10abe 0x26400d80bf0956 0x6c25588d11c5a 0x216205fc0bf0132)) (q (w 0x3ac00d80bf06d2 0x15b443b40bf8132 0x26605f80990036 0x18da05fc4771415) (w 0x3ac0c7805f071e 0x355463540cb8036 0x26407580cb0b12 0xb0c16581468197))))) (q (q (q (q (w 0x8842718422828f 0x22643b081471612 0x23e43ac8919127a 0x63e2e38757134a) (w 0x6c04c87a90061 0x10a44a9889c8063 0x7fe2e587571132 0x26400d87a91039)) (q (w 0x26415882c103fe 0x63e0c7886a83ff 0x48c1608059105e 0x171c3b18639073e) (w 0x6c3d480eb05d6 0x1ea440e80cb0132 0xc40ff801b0132 0xccc11040318562))) (q (q (w 0x2094409884909ca 0x157c3c387c30f46 0x171c3af88c50b06 0x8fc52b41ff80aa) (w 0x29e42738147110e 0x1d643dd882b11f2 0x22643af88c50ec2 0x171c3ab89a51942)) (q (w 0xb0c02c818e828f 0x269465087630c72 0x246449e81470eae 0x157c40e85c70eb2) (w 0x160c06581ff073e 0x26400d87a90062 0x16665c8b048063 0x51e00d8d310c25)))) (q (q (q (w 0x3ac02c87a910d5 0x3ac02f40598036 0x27142388e04831f 0x14ec0ba816283ff) (w 0x29c2698e4d03fe 0x139c0b98275011a 0x63c121855f00aa 0x25dc065814700b2)) (q (w 0x1d844b6875f118a 0x6c01885c70eb2 0xc60188d310132 0x216202ccae11049) (w 0xc400d80990f52 0x29e50f87e88063 0x109c04680d90f9d 0x114c2e38757134a))) (q (q (w 0x360c08783250676 0x22342f28d631226 0xb0402687a9162e 0xe3c3098d8b0c1a) (w 0xc42c4801b0196 0x362087c0550132 0x50c135802108a6 0x8940d981bb00e6)) (q (w 0x59413b824d05fa 0x29c11c82af19ae 0x25dc160818b00b2 0x171c3b186390eb2) (w 0x3841464059904a 0x358c11c85cd055e 0x15142f28827037a 0xb042678b17021e))))))) (q (q (q (q (q (q (w 0x16241c786130c1a 0x6c04c80cb0062 0x308c0848a1281b3 0x21ac3ea82af0472) (w 0x6c3d4852308ba 0x26944bb89730ec2 0x1d6448c893d0eae 0x6c3d4882f0b8e)) (q (w 0x167402c8859073e 0x362c3d4805501b2 0x32c01885890c26 0x1012018c01b0132) (w 0x16648c89771476 0xc4065c7a910ed 0x37ea018c0990036 0x24d4054808d00aa))) (q (q (w 0x3d41fe848505b2 0x3ac0188cd900be 0x293204ccd550036 0xff456882bb1aaa) (w 0x20bc6c78a9681b3 0x3842e587590d6a 0x336404c83fd038e 0x165465580310036)) (q (w 0x3ac0188aff19b2 0x64403e40998036 0x4261fe813b026e 0xc4075805f0132) (w 0x23d441740998036 0x1d8c4bb86b50c72 0x17a42f285cb0eb2 0x864160890b115a)))) (q (q (q (w 0x1ea41fe805f160a 0x3ac018809901b2 0x1394424410f8036 0x5d60878342828f) (w 0x35ea0c5c90d1055 0x62c48681919c32 0x6ce0548c9e8317 0x17243b186390315)) (q (w 0x17c19281750366 0x157c07580d907fa 0x26400d803115fe 0x36040534175821e) (w 0x29c5238c5e814f 0x22644b686391c9a 0x2a943ab87610ec6 0x24d404680a90b92))) (q (q (w 0x3ac06c805f02ea 0x26400d80550062 0x2b41a1807c814f 0xc4087805f014e) (w 0x13b4133417581d6 0x9d41428173032e 0xd1c0d9824304de 0x23144b6814702ea)) (q (w 0x1d7c3b0891912ee 0x1f419285c70eb2 0x17c02a80a7015a 0x6c08780eb07fa) (w 0x29e0188aff0abe 0x6cc02a87a91af1 0x364087807d0686 0x17c053813b0132))))) (q (q (q (q (w 0xc400d83fd01d6 0x26406389b68133 0x34da053c0310036 0x163403e80a704d6) (w 0x2640188c5d067e 0x33c6568808814f 0x10dc5638173019a 0xf7c43584e700fa)) (q (w 0xff40758aff0abe 0x171c3af88c50a32 0xc400d88d1014e 0x2a1c41f40c78132) (w 0xf5c23e8487019f 0x36600d88d107fa 0xb0406c863b00f9 0x246444c884d018e))) (q (q (w 0x20742e387590eae 0x26401888d100aa 0x111c6b940c78036 0x31e04c8031018e) (w 0x36602a845b0861 0x31c06c833913cd 0x13401883fd0036 0x1f2053c0a70132)) (q (w 0x15466883df1c1a 0x29c04c803111a2 0x2ac3e740c78036 0xb044e583d700fa) (w 0x29c06389c715fe 0x6c468804d07fa 0x26602a80990062 0x29e4e38d8b15fd)))) (q (q (q (w 0xdea063c3d71395 0x36604c80eb0036 0x17c0848cd910ed 0x26400d803101d6) (w 0x1341fe80c6821f 0x1f40558282818f 0x2bfc16080a7018e 0xc400d810f138e)) (q (w 0x3644188055109e 0x26400d80cb0132 0x2c1c6648b788063 0x1f642288251026) (w 0x2663f98a890b9d 0x17b42f881f91a9d 0x95c04c8487014f 0xd741608abb12ba))) (q (q (w 0x26241a08bc500fa 0x42417484f10bb6 0x2c437e858311ce 0xc9400d86150c22) (w 0x1f602a803109ea 0x6c30a8989031d 0x26602a80310162 0x262427a80eb0c15)) (q (w 0x15405886fd0b06 0x1854308809905d2 0x2282063c01b0062 0x41c505831117ce) (w 0x2ccc202863f08f2 0x253432e86c3127a 0x1ab435786ab1232 0x5cc40e874b0d52)))))) (q (q (q (q (q (w 0x9fc06b85d909fe 0x12840ed8089183a 0xb045528605115a 0x9c2de81310276) (w 0x238c42684f5105e 0xba455d80c700fa 0x160c30a86110132 0xc4058801b0dfa)) (q (w 0x36e4119837100aa 0x238c0538487093e 0x18544c486111576 0x2c400d86fd0b06) (w 0x26403e80550062 0x18442c180990212 0x2c400d86150dfa 0x183200dc0550062))) (q (q (w 0xb8430840318b1e 0x1f623687e480ab 0x213a044c6b31039 0x5cc28040998536) (w 0x31e221887c814f 0x32e4ee859f0be9 0x35e0588a3f10f1 0x36642884891b4d)) (q (w 0x219a075c0b70311 0x3aa06cc27d01b2 0x36613c80d904fa 0x8bc10782130545) (w 0x41e212885881d7 0x12fa084c3bd094d 0xcda087c4b90036 0x109421188e50006)))) (q (q (q (w 0x43a098c0290db2 0x2e9c426413b827a 0x51e228844f107e 0x31bc28680cd1959) (w 0x1882066ccb1031a 0x62626781758a1a 0x21ac54689df107d 0x14342ee418b8912)) (q (w 0x228415c8a0a831f 0x25dc35282510476 0x71e1b180268367 0x22120a6c48d0299) (w 0x45a0fcc329065a 0x314c47441ff8156 0x8961fc811c8443 0x8ce289861b1741))) (q (q (w 0x8fe20c84a30639 0x13409e83431235 0x9e41108257815e 0x2e842ef877b0a1a) (w 0x99e22083f90d7a 0x88622083f90441 0xa0e616849b181d 0xee043803b0639)) (q (w 0xfe42208517047e 0x206211fc441044a 0x2b042728e27143a 0xa362fc87710d56) (w 0xd0c1ee88e9011a 0x185443c8de11b76 0x348c2f28169064a 0x72a0b4c03d184e))))) (q (q (q (q (w 0xf646f041cb848a 0xa6e01c888d097a 0x223414d81a70e81 0x38a466241a78072) (w 0x21e461b87710d56 0x23405481a70537 0xfe40b4843b086e 0x37220b4c6150882)) (q (w 0xfc1dd829b0ad6 0x286c1108085011a 0xfe40b48a391a46 0x2ac11041698c2a) (w 0x143411f8169034f 0x5a613382330a2e 0xa32110c2570441 0x17946f088791b76))) (q (q (w 0x11041fc80870832 0xc9401f808d0c2a 0xc6c68a891b130e 0x134c572423f8442) (w 0x55425285f50b86 0x341c057804b0462 0x8fc01c84a51436 0xfe468a891b06b6)) (q (w 0x9e411082670466 0x5a452984410bc2 0x126c68a8c248073 0x178413c8a530072) (w 0xbca01cc44102d2 0x9145658c9b073a 0x1a7c5528b94815f 0x21e441789bb0ee2)))) (q (q (q (w 0x300c5d980af02ab 0x30b414184ad00e6 0xc6c30a844107f2 0x179429e40af8442) (w 0xa92118c41909a6 0x55411fcacb048a 0x11041fc823100e6 0x4e4177831b130e)) (q (w 0x2bc25e804b0b32 0x23dc19c861511d2 0x13940c841558442 0x1ddc5608639105e) (w 0x21e43a78dbb0ee2 0xbbc09c8155047e 0xc9419c80af097a 0xc6c01c88f711d2))) (q (q (w 0x88413386150466 0x294c22085e104f2 0x25fc508403982d2 0xe408e40af855e) (w 0x11040b48a5307f2 0x348c01d8a1a8073 0x178413c80391a2e 0xee0b48a530882)) (q (w 0x11041fc831d0239 0xe468b803b0946 0x5a42f08a5304f2 0xb3c12a40398882) (w 0x4bc0a9403b92b2 0x8dc057411d8232 0xf741778b3c815f 0x2fc405580c70486))))))))) (q (q (q (q (q (q (q (q (w 0x1faa063c27b1736 0xb3c40b412f9556 0x5a639d885282ab 0x6465b287dd1bcd) (w 0x88640a8d9f106d 0x2092118c9591029 0x204c3f4885116ee 0x876159821c847f)) (q (w 0x9561f8803d045d 0x95e1c185630a55 0x2f4c5f080a90af9 0x4a609485f884cf) (w 0x20e2141cae50211 0x30ac05b828d9a3e 0xa6e42184010fce 0xac621a813d14b5))) (q (q (w 0xa32159c981107d 0x11243f3829b0036 0x9540f9428d8566 0x30d444242558b62) (w 0xace35889a717fa 0x256216cc4891519 0xdac09642e99552 0x3940a282c7012a)) (q (w 0x5160a5808e825b 0x189c1cd8cfb0ca9 0x243c652414b8476 0xb1e38b87150d9a) (w 0xbbe48786cb1949 0x142c34e8aed06ed 0x1fca194c441067a 0x1224263832d82a2)))) (q (q (q (w 0xbce02782f28673 0x362c30783e10c21 0xd8e385880286b7 0xabc12586bf0b59) (w 0xdae55e869b06d3 0x20fc3f985e31011 0x17e410685fc86ef 0x4c516879c86f3)) (q (w 0xc0c204437b8022 0x330c2fe439d8c46 0x13fc0b98a368777 0x41410143bd8abe) (w 0xcf418f805e820b 0x1d72101c4b3096a 0x33d4422431f899e 0xf563f58801106e))) (q (q (w 0x3152116caa50459 0xcec3aa43d7899e 0x4544468b168677 0xe3c25483fd08fa) (w 0x14241eb438f928e 0xfe422c43d7831a 0x116a1f8c41f083a 0x109e21e8439067a)) (q (w 0x10da10ac21514b5 0x1332158c43b0562 0x1e24419442983ae 0x10c64378821101a) (w 0x262c3088adf00a1 0x10e64c58d5500a3 0x1dc437889ff0fe5 0x10e46d382cf0bfa))))) (q (q (q (q (w 0x63c13e884d090e 0x1dd438d833888a7 0xffe1ff8d608673 0x114e27a8453048a) (w 0x121c22dcaad0fe5 0x27cc4354471909a 0x101437689a510b2 0x178c645883f062a)) (q (w 0x2134243845308e2 0x20fc546885888a7 0x11de435884d090e 0x181c242caad0fc5) (w 0x9f422a44a78bc6 0x11dc286818f0bb6 0x114c4268487094e 0x544643840a88a7))) (q (q (w 0xc543f9840b80fe 0x322c23844778536 0x32dc050445388a6 0x8dc50e8be703be) (w 0x2d7c26381510292 0x18e40608bbb170e 0x19b434f86ab0e36 0x1dc43ba87770de2)) (q (w 0xa6c6d382cf12b2 0x2d542108539090a 0x2562238c40d1916 0x204c3f488511a7a) (w 0x14e4645840d08e2 0x3a41e1846288e3 0x7c31e86730ca2 0x97c262834700ea)))) (q (q (q (w 0x29440618a33144e 0x19c4337871908aa 0x1c0c4d385db0d9a 0x2c1c54f81510df6) (w 0x8dc3e187a30fd2 0x211c40989b9108a 0x144c29c8197050e 0x13d4243845308e2)) (q (w 0x1d64dc8452803f 0xc4404d89a71691 0x267c01d87710ede 0x19e212fc95905d2) (w 0x393c074824b14ea 0x1a6c2038c2308ca 0x2af4490867b062e 0x2f9c650865916a2))) (q (q (w 0x1e6432c89210cba 0x22dc00387ed0f62 0x121c14385c5046e 0x2ab43f5400789ea) (w 0x1d42428487000e 0x121c22984710a72 0x256443c4007803e 0x185400fc68f0ede)) (q (w 0x207400380758c36 0x3321e1c0070c36 0x62c42c40cd84fa 0x13d4003861b10c6) (w 0x9043db884d019a 0x336003861b0786 0x62e51188fd13e5 0x1eac431825f10f1)))))) (q (q (q (q (q (w 0x904163425f8f22 0x2acc0a88813098e 0x116c42388450fd2 0x186c24380cd1b4e) (w 0x13d400385e90c2a 0x1c30d884c819b 0x1dc437880ce858f 0x114e5248d768787)) (q (w 0x32c41e1c8790786 0x121c13e83bf0892 0x33400386150c36 0x186c243845b058e) (w 0x20ba003c2c7000e 0x33654386ed1366 0x219a12cc2c104b1 0x1c4c6d3848901ae))) (q (q (w 0x12246d240d78802 0x35c05889df10ce 0x35e20080d90802 0x145c2258c390bb5) (w 0x219a06bc0d710a2 0x128c53f40d98912 0x2562163cacb0c36 0xec41c8445b8f6a)) (q (w 0x150a231c53f0a8a 0x16f4242c53f07b6 0x8f46348b08894f 0x2b9c27488b8847b) (w 0x145408244ab846e 0x13602682f2820b 0x25ac68983df0b2d 0xe9c18881b285e7)))) (q (q (q (w 0x25dc57384db19da 0x31f20d9c16b12e6 0x93c128823b0572 0x2c406c43df99da) (w 0x100449d85cd10f6 0x36626d88bd0ebe 0x12c62ba857700bd 0x1db225cc4d1164d)) (q (w 0x6342848ae909a2 0x284c0de88a4897b 0x2af435b869b051e 0xabc11c82c10cae) (w 0x13fc27e8a4f1066 0x90c0c6850909a2 0x2b452c885c897f 0x13fc27e83250afa))) (q (q (w 0x90c13a808d10f6 0x12f413c84bf09a2 0x12fe284818d0486 0x43a262c50d14a5) (w 0x5c1b944e987c2 0x17b45c085ee86e7 0x13be09f810e89db 0x17a27fcd2508c9)) (q (w 0x14663de87b9142e 0x4262f881090bdd 0xcf444483e10561 0xafa158c4450a16) (w 0x128c1da87d7000e 0x14d630d811f007a 0x124471896b04fd 0x112c1ae84ed0036))))) (q (q (q (q (w 0x7c42dc89c908a2 0x17742ed8535007e 0x186c2f685ef023e 0x14d632287f88093) (w 0x337a06ac0d508a9 0x38f429642d585aa 0x2c9a29bc5610c06 0x2f141ff85bf02b6)) (q (w 0x21420adc5db0892 0x56c13f43ff9cd6 0x1242ad8a39115a 0x20920adc61b0bba) (w 0x24844988369150e 0x5ac26c87270e52 0xa36146883486d3 0x1fec3f08c010ffd))) (q (q (w 0xa341ff83690a73 0x58427e4369888a 0xb7c15482650afa 0xda21ffc241054a) (w 0x121c2a3861b081a 0xdc21b4c55b1472 0x1d52190c5a10642 0x58a190c32109a2)) (q (w 0x13dc27c81d90486 0xc841ae85b713a2 0x15641b4845502e2 0xffc5a385db1472) (w 0x45430d85dd02b6 0x153c2ad80330512 0x8e441943698092 0x13dc0ec816286e3)))) (q (q (q (w 0xd742db89d109f2 0x28e42ac84550642 0xffc5a381710bb6 0x45430d85dd02b6) (w 0x153c2ad80330512 0x7661b482350092 0x8e44128cf50fc9 0x1034372828d0a72)) (q (w 0xffc1b481d9088a 0x28e4019815b168e 0x12414481150ab6 0x56e30d85db0bba) (w 0x2d0c41189ed1049 0xa3655687ee83b3 0x212a190c9ed0535 0x6f419088490a6e))) (q (q (w 0x90415282a90582 0x87a0ecc6e503b2 0x1fb20fdc80d03f6 0x104467c812708ca) (w 0x4bc31f8423084a 0x1a34722823b0182 0x1b2c55e896d0e36 0x1c9c39488ed134a)) (q (w 0x2122097cae70e3e 0x2ab43ff421f851a 0x7ec10f812f0fc2 0x151c5a381d9088a) (w 0x4544568033090e 0x176c2ad8a390512 0x4be024854f0c36 0x176c2ee845104fd))))))) (q (q (q (q (q (q (w 0xc543e241d98c36 0x20620fdc8af16a2 0xb3c0fd421f8f2e 0x11cc6e2821f046e) (w 0x4bc0ec85a90892 0x176c2ad8a39090e 0x1242a7815b0c36 0xa9c0af82a483b3)) (q (w 0xb0c304815f822a 0x1d320fdca390582 0x24c41108d5b13e6 0x16ec30486a90df6) (w 0x2c6c468421f8d4a 0x4fc0af821e8443 0x2d44354837482bf 0x57c30882e50d4a))) (q (q (w 0x12ac3ff415f890e 0x8dc0fd815f1092 0x57e2068a390c36 0x57c40989ed1021) (w 0x9ec2d8858100be 0x121c144854708aa 0x1242ad8a390066 0x10340ad85db0bba)) (q (w 0x56e30d81d90442 0x2dfa0afc23906d5 0x20a43f28ae7123a 0x57c412815f0ff6) (w 0x151c13f898f03f7 0xa2408a88ad0066 0x237a10fc55b1472 0xa3602f810f0b02)))) (q (q (q (w 0x7640ad8969043d 0x56e30d85dd0092 0x766307813f0c19 0x440b48c2913c9) (w 0x1c746ff80630a5a 0x1c2449080c11b5a 0x1aa437d87170e6e 0x193c32b86590cd6)) (q (w 0x7642af80638d4a 0x151c2068221051a 0x9e455289b9090e 0x56c003861b0bba) (w 0x153c2ad88ad1472 0x8b458c421f8092 0x9e410f8471045b 0x17740ad89b9000e))) (q (q (w 0x156c51c84870c36 0x1344108415b8092 0x8bc13f812f0423 0x17740ad80490ab6) (w 0x11c430d85db0892 0x1242ad8a39090e 0x844117421f8c36 0x4bc024855b02b6)) (q (w 0x8d40758aa4825f 0x1f8422887fc81d7 0x27fc5a8831515ce 0x1964490864f117a) (w 0x8442d684d88423 0x3ac2ed864f117a 0x151c30d812f090e 0x156c51c815b0066))))) (q (q (q (q (w 0x26e411640eb8092 0x87c07580071a5a 0x1242ad8a390c36 0x1c696835a81d7) (w 0x764109810f045e 0x3ac206860f0c1a 0x186c51c815b0b46 0x18a075c0490ab6)) (q (w 0x1f44124063954a 0x5a450e407d901e 0x19bc0318489102e 0x3902031caa50b76) (w 0x1f45bc806313de 0x157c2dd89310cde 0xd6c552828d03b2 0x18e206801b0c36))) (q (q (w 0x5cc0da81651341 0x2a942dd823d1262 0x56e5d8841c825f 0x206440a8ca31021) (w 0x20ac3e6882282d3 0xb0c09741b5904e 0x15e40128169036a 0x18c0ec8b970b46)) (q (w 0x151c206835b051a 0x1242f882ad0a9e 0x3ac53f8d2d154a 0x31c2012c61b1372) (w 0x78c3f884b905aa 0x1dc4337865d02e6 0x195c2dd8659047a 0x4be237862480c7)))) (q (q (q (w 0x4bc0b480630369 0x12dc2de80b30282 0x1be40e4823302b6 0x26e455281190226) (w 0x940c882ed0a9e 0x3ac2f88a7f1a5a 0x18e02482890c36 0x22fc3f387bf17bd)) (q (w 0x24c449080c1047e 0x2a942dd86590ce2 0x2a945e0880e8167 0x151c03180b2825f) (w 0x944dc8197055a 0x3ac2f88a7f1a5a 0x2af2031c0490c36 0x27c403e40b3954a))) (q (q (w 0x35c09780b30d36 0x176c15680630896 0x34b401281911372 0x186c07585f114fe) (w 0x11fc1ec8392804b 0xc345b340638906 0x6b41b1879b0626 0x5ac26b82390522)) (q (w 0x18d463087d302da 0x304343863f0d3e 0x1ddc33686b50c72 0x1f62fe87710ede) (w 0x9544f985791055 0x8bc38f8221134a 0x209c4118ad309b2 0x278c4d040b39066)))))) (q (q (q (q (q (w 0xab453f816b0166 0x2bc440240b38be2 0x88412a855f0af2 0x1ff44008ad3045e) (w 0x156c2a380b3101a 0x113c13f844b0882 0x3ac2ee80490bb6 0x20a2059c0250c36)) (q (w 0x31dc5ed412f8592 0x1dc42fc8a351712 0x1f9463286c30e32 0x1eec3cf87830ff6) (w 0x36fc70982c905a6 0x113c059807d025e 0x153c2a381c90896 0x17c41568a7f01fa))) (q (q (w 0x94024828901d6 0x1f9203ec61b0bb6 0x2ce16488251a3e 0x2cc09783fd00c5) (w 0x8e43fd406388aa 0x6445a380628167 0x44c53f85590a9e 0x12414480eb0be2)) (q (w 0x17dc03e861b0bb6 0x1f422a85da80c7 0x22fc1db412f8c36 0x1ff20a0c6a50ede) (w 0x50455e8823169e 0x151c097827b154a 0x94024807d14fe 0x4be30d85dd01d6)))) (q (q (q (w 0x1f920a0cc2b1069 0x24c431c8a690d7e 0x56e18a84d70e52 0x14e40ad8ce51049) (w 0x18c09784490282 0x17c41568a7f0a8e 0x176c012804901d6 0x81a031c07d0c36)) (q (w 0x311a097c455081a 0x1d347088d5b0fb6 0x1a6c46286a90586 0x193c35281690c12) (w 0x7642af8579157a 0x2a9430d835b051a 0x20cc672880c8283 0x4bc224827b0282))) (q (q (w 0x3ac53f854700c6 0x176c2ee80250092 0x20ca031c07d0c36 0x6c0fd412f82be) (w 0x1f453f8547025e 0x1242ed806308a2 0x126012861b01d6 0xde4211839d1105)) (q (w 0x243c4d284d51242 0x254128869b0d46 0x1f9454a807f0122 0x1f4c3dd879f0f06) (w 0x36442fb8b43104a 0x18c22284510092 0xab401285db00fa 0x186c0758a7f0be2))))) (q (q (q (q (w 0x12624482e8804b 0x18e3fc8b2d1041 0x1f630d82c713b9 0x141430d81c90161) (w 0x2d4c41240eb804a 0x208c59b87fc825f 0x209c59b88008283 0x2a9473b880482b7)) (q (w 0x57c6518b9082bf 0x57e0978141154a 0x209c4118ca31055 0x14442898aa502be) (w 0x20120afc0250a0a 0xc5428285131c2e 0xbd44004169804a 0x26946fa816913e6))) (q (q (w 0x144c18a84050dda 0x121c01285110a0a 0x57e30d815f14fe 0x2edc127807918f9) (w 0x1cfa0b4c16b0346 0x252c0b441ad9846 0x204441d823705ea 0x1e843c287fd0f7e)) (q (w 0x1444282851302be 0xcbc53d415f804a 0x21244098dd702f2 0x57c42288350ffe) (w 0x9428285110a26 0x1fe459b880e82bf 0x1f401285130f9a 0x252c3a641b582be)))) (q (q (q (w 0x942828513036a 0x6d60af807d154a 0x20544008da310a9 0x141428981b5104e) (w 0x6d60af807d004a 0x2a940da8c691ab5 0x1414289815f00fa 0x17ba0afc0250a22)) (q (w 0x1aa42a389771322 0x5e41678c950956 0x20ec421823702d6 0x136a0dac7fd1022) (w 0x29140b58c070696 0x2534354897302f2 0x20320e4c6ad118a 0x9428981c912b2))) (q (q (w 0x7263558771081a 0x1fe429a863115cd 0x57c20681b50392 0x9428985050a22) (w 0x1aa44bb89730c36 0x1f4475881283c7 0x78c3fc8aa502d6 0x57c20681b50392)) (q (w 0x9428985050a22 0x72635489730c36 0x1cca0f1c3150091 0x116c218807d1cc6) (w 0x14140af840d0a22 0x25020fdc0250a26 0x29fc03e848711a6 0x144c3fc816b0c36)))))))) (q (q (q (q (q (q (w 0x18c4074207804a 0x6d40fd8821040e 0x9428985050a22 0x57c20681c90c36) (w 0x1f40f1884880c7 0x9428280eb10be 0x78e596882a8393 0x2064402886f0392)) (q (w 0x57c20681b500c6 0x9428985050a22 0x27cc40240638c36 0xe6a0afc7fd1002) (w 0x215a0e4c0c3012a 0x27720fdc85515ae 0x1ec39f42079ace 0x3140d18a230626))) (q (q (w 0x1a7c4878ae709b6 0x1c6438a86350cda 0xd9c53f8487098e 0x1e1c0b5801902a2) (w 0x664059407b8f86 0x328c275835311d6 0x1bec4b9832f062a 0x27cc37f88c50dbe)) (q (w 0x2012108ce2f0333 0x144c0ad819903c6 0x57a0f1c0250a0a 0x1bcc4d288bd156a) (w 0x121c18a84050dda 0x144c30d81e314fe 0x57e01285050a22 0x2034731816b01b1)))) (q (q (q (w 0x1444282851302be 0x2a1a06cc401004a 0x1c9c53f8921090e 0x5ac59b84db0fca) (w 0x3645eb831519ea 0x102a0afc61b00c6 0x2af40598a7f090e 0x1f8403f84090dda)) (q (w 0x3645eb831502be 0x94289861b00c6 0x24645f3862281b3 0x89c00e81a50d0a) (w 0x1ba437586470c86 0x269c5f38b4882bf 0x127438c87170de2 0xc4418b815f07d6))) (q (q (w 0x20dc49d89a9133e 0xa1c0da8bd702d6 0x1e8430d84890282 0x1efc28987fd0f0a) (w 0x20e442185051076 0x9428880eb01b2 0x144406c829b0172 0x144c0a040d9804a)) (q (w 0xf7a0d2c0250a22 0x1fc49d86f71262 0x29fc243816b16fe 0x1e8430d87e7034a) (w 0x1efc28987fd0f0a 0x9428880eb1072 0x9bc09e8c74836b 0x15413d824105c2))))) (q (q (q (q (w 0x78e30d813d80c6 0x50210fc2c30479 0x144428981b503c6 0x20aa0dac0d9004a) (w 0x56c0cc880506be 0x17bc4f584ec8333 0x1414289819883c7 0x6d406c840d004a)) (q (w 0x4f606c861b027a 0xb84307855f0b21 0x11541ea85df04fe 0x144428285130c36) (w 0x3642068401004a 0xf520ccc13d036a 0x144428285130422 0x6d42068401004a))) (q (q (w 0x36606c8199027a 0x4f61978a7b13e5 0x6661978c8503b1 0x19740dac2390cb1) (w 0x144c0d2815b13e6 0x310c70d415b804a 0x94282851302b6 0xdc4af835482b7)) (q (w 0x157c34186db0a9e 0x35b45788d27105a 0x72201bc019065e 0x25dc3388cdd18b2) (w 0x4f437d870312e6 0xab41e0815113e6 0x36a40cc89dd051a 0x1f9400c87d3006e)))) (q (q (q (w 0x20ac412882716d6 0x56c3dd87830ff6 0x1414289861b034a 0xde03180d9004a) (w 0x83c3e085411ca9 0x23641da85b5045e 0x25cc48084ed007a 0xcbc57786fb0abe)) (q (w 0x212442289f302d6 0x29fc03e88350ffe 0x1414289861b006e 0x36407580250a22) (w 0x49c0a5403780c6 0x1b3466e80c308ca 0x1c5c31a866d1582 0x54436e84c70e32))) (q (q (w 0x1fa42d6807b0032 0x211c3ff884910a2 0x121c3c387c30f46 0x14142898a7f00fa) (w 0x103406c80eb004a 0x186c031803717ae 0x1104103822480f7 0x942888513025e)) (q (w 0x18c01b8bd701b2 0x50201bc07b0c36 0x144c01b883500fa 0x9606c80250a22) (w 0x10e201bc3831145 0x185406b40638c2a 0x1224067407b96aa 0x181414181e280fb)))))) (q (w 0x16242c5805e81af 0x12cc0ce8dfc81b3 0x9fa075c8a7096a 0x176c2ef87690356) (w 0x12d402f86150c1e 0x3ac2e085bd0856 0xeb914e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1677910021),(2,1842008532686258180),(3,1121517817478733993),(13,2089179),(14,145140366901257),(15,17047617591),(17,11275534473),(18,2040049),(19,13423149193),(20,15089787958356128956422),(21,1058443780376805540),(24,1153061707843354799),(25,15906611389),(26,1148520721666203814),(27,17780270328602092265278209970992627716),(28,136903627808937),(29,8523276310),(31,13691617436),(33,14942214005766452543494),(34,124259244089522),(35,193141617416390632146481496068),(36,572007186159927351),(38,139651869827254),(40,1153061707843297470),(41,10330847757756753248281),(42,1153061707239088311),(44,1032469801194075021734353960966),(46,113262516822174),(47,13825851550),(48,27985281060),(49,1148554809681043643),(56,1950105369640615955),(58,17249017911),(59,104465954169001),(61,1121514518205505662),(62,1531355828123820117),(65,10182981046451145187346),(68,131953610186873),(71,11807285334449135616032),(76,1117009269243183173),(79,10256632915856673923090),(80,10256777031044749778962),(81,10256777044239291973655),(82,10256777044239291965458),(83,1071984270166769703),(87,32439284269076),(88,136904634491092),(89,102265856090152),(90,1004420376862851223),(91,1144051209248342203),(93,1724912746170343449),(95,56826261577627506538706100289787707396),(96,18791727109),(99,9187446939739324080281),(100,8117526774614708134039),(101,1085498916601503932),(102,8855274894736438763593),(103,1531355828123828309),(106,4401812786409674590713741585858708),(107,9445813958307351265466),(108,140203773485214),(111,8523726903),(117,77078208447371249431593112),(120,104465886920854),(123,140200014897302),(125,981896880899457179),(127,193134968324319696343904960528),(129,57490956710112557385831415436753895430),(130,614091104682591267289528844452),(131,188032596230166),(132,1153041365602893980),(135,122609909481630),(136,1080990368769048697),(139,7969948304128867483784),(142,12684894363),(146,210015244001311),(148,8458710629299549980853916955443206),(150,409875398806200345),(152,465523227369552851621757041318335533416454),(153,76775977028498038088605849),(157,122609909481623),(158,56630687899686),(162,96725281459807318966509593),(163,12544907498385669562459),(166,193520153632793),(169,10805821596),(170,981884782848458815),(175,30783904186269909002905568651391089077735894597636),(180,762596756419336944902171836420),(183,1080990367828877399),(186,9187519004478375608489),(187,8670987630975558926500),(190,1324087980348211239),(191,1148521271623344298),(192,732949363068065809792615391240),(193,75263565298804501731590297),(196,9187537021625664159913),(197,572015983461064777),(199,1153058409308160169),(200,139650460467263),(205,8892393620595224207441),(209,169328146489385),(211,75264118741675603815489689),(212,65289669010055928265121957),(214,841832173853735676955561426948),(215,7379535391381609160762),(216,210015244574767),(217,126033652825976202999152644),(218,3506235),(227,128106460676233),(229,103366643785882),(230,9408686257138100986029),(232,64382716246792943017574548),(233,1720503712730833002),(236,140754603065503),(238,163831125254187),(239,1441321209710395437),(240,175929175679008),(244,7010605019008362463400),(249,77380144857964063808143528),(251,16107503653),(252,2089268949881988252919036783935492),(253,8634112172066633072678),(255,65289927314005958895804552),(256,175925887361063),(257,77077802691065819533222057),(258,1121525515335098537),(260,1459212463790161989),(266,8560329705974935371934),(267,23622950981),(268,1153061708111864023),(270,14499483149046451929092),(271,3959873574),(273,1144046260976042136),(276,129758144315579),(280,1720492717614555222),(299,13355929156956256428111),(300,105011884032032),(303,628946083549344852536780603447),(304,140754602025023),(305,3763473600595984793604),(307,72846304045475188969119897),(308,7600900832115914227862),(320,614078712491900883347575062676),(324,16175177884),(335,990912328840618185),(344,75264450855133672457781449),(345,69952388028569864996366536341391982596),(346,169328750338073),(363,21103076649220553042591711637287256068),(364,463920795237392457),(365,122106156644342787438133278),(371,991287),(375,124828527693253172456554587),(376,9445818463006825767088),(377,628946084140271246017618698414),(378,56629412683817),(379,968391031162069145),(388,1603413422161887317),(391,20106297634195713368549610292370259972),(396,11953868503918762827842),(399,8892402629447438123164),(401,1040444776170946718),(404,75264487748615772428640392),(405,188022327468105),(406,16107372577),(410,12027664488512367419458),(411,12027736546106405347394),(412,1725010608879525973),(413,8892402627248079364297),(424,207264116482073),(427,1720514711739875455),(428,1117010367814877242),(429,1153061706232447158),(432,616564264678144460515865600166),(434,72846562344929316084162736),(438,1153042465181704379),(439,8855337967675236851762),(440,139650460008499),(441,7969930299079227113481),(443,9445854493992733179928),(444,25636626479),(445,20805238791),(452,25692219484141622464217094),(453,16107618425),(455,1058472920723677391),(461,2089281327771039405301756061679620),(463,14362288135),(464,23622950944),(468,23891517517),(475,1720491618102927444),(477,69824827342870),(478,4848070369274782550619647176532018),(479,1121514518205505689),(481,76775645018622211186720853),(483,70730278001255318868869272),(485,8376949635118416141639944547467270),(486,945889565199456730109604069442),(487,1121514518205628585),(488,8560329705973794463902),(491,1085496718316200105),(495,762596756419273882962516557828),(497,1080973873007231061),(501,1513254010252525640),(503,66526158331924),(504,74961518342876125981769876),(505,1121515067961434281),(506,127007486206135),(507,11275329595),(519,77077913371531910118367390),(520,255041944849009795357267329028),(522,8634062631925674623125),(531,614088083142954120394057121942),(532,129205234262170),(537,122610110759111),(553,1720507014487433343),(555,188186834760201105790816354310),(557,1040439),(561,8781708649257623994538),(565,23018995744),(566,1387155418501275673),(570,1720503715952509055),(571,76775977105051531883544661),(572,22952984583),(573,616564265785075222772851482792),(576,1044962122311000235),(578,1062978719843999914),(585,140203907596471),(588,1022421581635739826),(590,193520154091600),(595,1062978718837366954),(599,227063379738708),(600,132507192090782),(603,139652943790294),(604,1044962121505898662),(605,37387422326820),(606,8892371076209278599337),(607,9372031483960523825278),(608,69826370822194),(610,1121523315238051993),(612,226503422304292),(614,103366643761306),(618,227057674674255),(623,233653469216809),(628,131406606549150),(630,1153051261610393804),(631,122609909481663),(634,136903896236219),(639,210562651480090),(652,1153061708111732919),(665,855786745484337306),(680,107598382825243280509370374),(681,3416427),(682,1148544913472184495),(693,15772303547),(702,132507192058014),(713,1153051812507123899),(725,77380440014875343441166489),(726,116559507521573),(728,77380144857964063674138800),(733,3538994),(753,1153058407294771353),(757,103916332523676),(767,1080990368769048635),(770,1153053461707456698),(771,1153058407294886057),(783,1544782505105088537),(785,1769950938648330244),(787,1787965337157812228),(788,27717001271),(789,1805979735667294212),(790,14794631044877875544068),(793,169328817659940),(794,3449189),(795,130857655943355),(796,3547457),(800,3252489),(803,14499483139698522718212),(804,14610163604140780027908),(805,14794640053176776130566),(806,14942204997467551956996),(807,3473458),(808,14351918195407746891782),(810,14610172612439680614406),(811,3448882),(812,3506226),(813,1612349146651091017),(814,3514711),(815,3219733),(817,2285845),(818,3252503),(822,3449113),(825,3186971),(826,140204444549336),(829,3514715),(830,66527836299302),(831,3252519),(835,3449129),(836,188421),(839,3416119),(847,3449141),(850,3416114),(851,23891632173),(853,3449143),(857,8523817015),(858,3416379),(860,3547451),(861,69823657410009292986499225),(869,3383643),(870,3416411),(872,15052921508301967499330),(873,2679109),(875,3252551),(878,69825901224009),(879,3481929),(880,23623073823),(888,3449173),(892,132507057496213),(894,140204444598494),(896,855786745484361755),(898,1121526613773295805),(899,93700901641122298884218921),(901,20670013481),(905,1121523314298650777),(909,3514721),(912,169334790389810),(913,124258908332215),(914,1153061708514156719),(917,8338730056619799150758),(919,860257355198947366),(920,15168323635),(923,3481963),(924,12618716960788445118551),(927,32947139636540034250833924),(928,120411020501188),(932,103916332368027),(934,1387235141550932070),(935,210019204644991),(941,7248314418),(946,1085498367852109980),(947,131405465313438),(953,1860115304400994431),(956,23690469486),(958,129205368479898),(959,792365044123520032099499417618),(986,3137591),(994,9371999958214516793416),(995,117660227125299),(996,16107839691),(997,25636626463),(999,1080980471284957246),(1001,102265856147493),(1007,572015983460802601),(1086,7969961829224420925593),(1087,1044962122311188649),(1088,991282),(1089,14462598659850004201478),(1090,193138595101778536932424335364),(1094,15906726044),(1095,2809906),(1096,3375225),(1097,186922681532441),(1098,4058770141606411051078),(1100,3383607),(1101,3088695),(1102,1148547113099509926),(1103,188186834870841032338734891012),(1104,1751936540138848260),(1107,140204444467390),(1108,8781708649255677542556),(1109,130307900022971),(1111,69826370846770),(1112,129208120131762),(1116,11437445230550093021225),(1117,1080990366889853096),(1118,3481957),(1120,1022421581300023446),(1122,3481959),(1124,2089303614319446410256819423412228),(1125,66524480421908),(1126,1148531167496462510),(1128,140203907596495),(1131,15503868087),(1137,136904701427881),(1138,1582161660512826952449269436645382),(1141,195718774595620),(1143,3800344561397405089812),(1144,8120680477),(1145,2531449),(1148,188023401275471),(1149,69826169856050),(1150,3137879),(1151,8120827936),(1153,999917329072120009),(1154,3383611),(1155,27984953380),(1156,1153061708514443471),(1159,3383679),(1160,25301082174),(1161,130857387475127),(1163,131952670179387),(1164,3416405),(1165,1121518367436087494),(1167,46734143463444),(1168,3514709),(1169,1071986469458690235),(1171,1391646373677776938),(1172,3137657),(1173,3407993),(1175,66526628192324),(1176,3547445),(1177,66524480462884),(1179,495452589698654258),(1180,20871340073),(1181,50583239688228),(1182,22817710085),(1183,1121523864994226360),(1185,1153061708514517182),(1186,140204444598462),(1189,2531378),(1190,3481897),(1191,27717525631),(1192,27717001278),(1194,8523817022),(1195,20737679422),(1196,25636626487),(1197,4686017980310621388806),(1200,3219739),(1201,1044962122311262374),(1202,170432825581606),(1203,8117540287063797637321),(1205,127558852591799),(1206,3514649),(1208,2916357),(1209,3416421),(1210,8523817070),(1211,3416373),(1212,2302073),(1213,210015244394575),(1214,1720568580225490976),(1217,8781695141208057897161),(1218,8120926233),(1220,1153061707843354831),(1221,1153061707843297487),(1222,1607807609510068232),(1225,8781695141208057634985),(1226,1121523864993988761),(1227,210015244574799),(1228,66527366266918),(1230,127006345191574),(1231,696349),(1232,169328817692708),(1233,4685752240441661882376),(1234,3383639),(1235,3449175),(1236,69825901289551),(1237,69824827408446),(1238,572013783363952702),(1240,2531625),(1247,1040432681274720406),(1248,7932928714643804070041),(1249,25637544063),(1256,77380144830941916288123055),(1257,129207314849979),(1258,140752119775435),(1261,70126220762173494508462216),(1262,140753663336636),(1263,136902687924377),(1264,9408879931715770310831),(1268,196269000269892),(1269,13758865594),(1270,59379802611785),(1271,1387155418501234713),(1272,8523309111),(1273,188023401275465),(1274,1071985919098437788),(1275,846779546229620799),(1276,1531270607113969701),(1277,8121057348),(1278,195720318197833),(1281,1148544913539522743),(1285,14315015698961427202052),(1286,153937332346902),(1287,139654083371063),(1289,20670013476),(1290,484583194241461855984767061255241351610372),(1292,140202699579566),(1293,1121517267924459668),(1296,7932955736241568293017),(1297,210015244607591),(1298,1765455589385273416),(1300,69827109412967),(1301,1720503715952541823),(1303,1085498367852232874),(1304,172627285237786),(1305,153933574250518),(1306,175925887369241),(1308,14832804012),(1310,130857655845051),(1312,14832050201),(1313,195720251088973),(1316,210022493020287),(1317,1477228511432826888),(1318,129205368488123),(1321,1121523864993865881),(1326,7248166948),(1327,140753260478620),(1329,8121057316),(1330,66524480307220),(1331,140203907711196),(1332,175926021685273),(1333,1441221703773937689),(1334,140203907711164),(1336,66526158331955),(1337,25636626491),(1339,15839494205),(1340,1612349146651091011),(1342,66526158331940),(1343,140753663393979),(1344,188022327336991),(1345,25637150847),(1346,1053968769125179513),(1349,210022828523647),(1350,463921344993206345),(1351,1153061708312797359),(1352,8120729636),(1355,172627486793754),(1358,8120885270),(1359,188022327271449),(1360,117112149319766),(1361,66526628192276),(1362,12483739699),(1363,3088727),(1365,23623073817),(1366,6174711833),(1367,140203907580091),(1368,855786745887121574),(1371,169328817545236),(1372,47832715681817),(1373,140203907670238),(1374,3383346),(1375,382846104527847465),(1376,3449191),(1377,107606351922296704616431652),(1378,3137847),(1380,140753663516892),(1381,13691756731),(1382,121510330605755),(1383,140203907522747),(1385,1153061708514123951),(1386,1720503712730832999),(1388,1720563082667417631),(1389,66498779337643691449720882),(1390,50583239729193),(1393,130857723322570),(1394,131957302050973),(1395,23891640361),(1396,8523251547150365376681),(1397,1022421581568557210),(1400,60480052453449),(1401,855786745484230699),(1402,828762948696850495),(1404,15905792068),(1405,572017629976821792),(1409,238048428646425),(1413,104466222637223),(1416,1396146124410462255),(1417,1261089811427696648),(1418,127254089643612144675110916),(1422,1148549312122904759),(1423,572015983461064726),(1424,9187518984687434784937),(1425,128656686538949),(1426,8523817019),(1427,8560329705974331408550),(1428,3088434),(1429,1085498367583903945),(1430,8523309097),(1431,129207381754029),(1432,186923084324941),(1433,22817710157),(1434,3416123),(1435,483369),(1437,3137586),(1439,27918327867),(1441,17047027771),(1443,1153058409375260825),(1444,567647814387152177130150909221282089320452),(1446,206724830806106),(1448,50583239688242),(1451,991291),(1452,136354072313915),(1454,1153058407294886041),(1456,1153058409308414153),(1457,1153058409308397769),(1459,1845887460767726323996291728719876),(1460,1153058408301519001),(1461,1153058408100192409),(1463,1022421581367271574),(1464,70125556787483129102762137),(1465,1558295503815565335),(1469,69823149604889),(1470,169328817659924),(1471,186923084324889),(1473,571692156717827249231937126173444837261316),(1476,193520154026057),(1477,960747859315217389068165971972),(1478,8117535783464170193049),(1481,23624032348),(1484,8191327264458147291289),(1485,999917329071923353),(1486,1261048030589820950),(1487,1121513418693992617),(1488,1153058409375523029),(1489,8523333682),(1490,1040443),(1491,186923084324937),(1492,69822948122649),(1493,56630687850546),(1494,14499559723433250127876),(1496,15906439365),(1497,128657827389637),(1499,169330495340573),(1501,23623016477),(1502,21475319839),(1506,1153058409308299417),(1507,1531274456545697817),(1508,12988021087949090816072),(1509,1720568580225597519),(1510,66526628192275),(1512,12684951717),(1514,8523364151435908800665),(1516,414377898989207572),(1518,27918327870),(1519,6896781920933711382189141232058372),(1521,1477227411921223688),(1522,188023938146383),(1523,186923151433747),(1525,188022327042067),(1527,1121517267924459541),(1529,193519348686880),(1530,9150639029325103300719),(1531,188022326992915),(1532,25234964487),(1533,12214804485),(1535,46733405413401),(1537,10403119253),(1538,104465954169007),(1539,162730472685576),(1540,19864559623),(1541,8781690634857772146863),(1544,229254281904154),(1545,190221618995229),(1547,15772303543),(1548,1144036915529965726),(1549,175930383753241),(1551,8523309081),(1552,186923151433757),(1553,22817710109),(1558,120411020501140),(1559,8117535783464169840788),(1560,990910129817329860),(1561,23622557717),(1562,188022327418947),(1567,13624737989),(1568,8117540287063797620936),(1570,15838453821),(1572,22952468567),(1573,22951944199),(1575,1544752266052026376),(1576,126458804109511),(1579,990910129817362633),(1580,169328817414163),(1584,28253716516),(1585,963211045192985788600021024774),(1590,66526561083412),(1591,8523224525002509721750),(1593,3959873558),(1595,117572721930475793989894150),(1596,14966595740),(1597,990912328840634522),(1598,210470662272342588258800156676),(1604,1153058408301404313),(1605,1153058408234295449),(1608,102266796236921),(1609,8121057321),(1611,1062978720179380399),(1612,20669939757),(1614,21475344413),(1616,188022327271455),(1617,56630687899698),(1620,120410819035284),(1624,1121523315305283753),(1625,1116992771199557683),(1626,1144045709810909342),(1628,1148531167496429742),(1629,9445818463005819003055),(1632,69824827285529),(1637,9150553436196930125975),(1638,3416083),(1639,855784546460942375),(1642,131954214576300),(1644,140203907596478),(1645,631421964218832994419017760942),(1647,1720444883825385534),(1649,1153061708514549950),(1650,7248240681),(1651,162730741145638),(1652,855784546461073431),(1653,8080646800015889784982),(1654,20669898772),(1655,8892402627248079167657),(1656,140203907727550),(1657,140203907670206),(1660,188022327074841),(1662,267919925828286292564210884132610034374600720658776068),(1663,1040455772025438319),(1669,9408663729243554046105),(1670,188022327386179),(1671,7896035226496384942232),(1672,5839044663),(1678,28253388836),(1679,6107602969),(1683,27716673606),(1687,1747441190875791432),(1688,140201558532279),(1689,7969853728537095381128),(1692,9408879927317589729454),(1693,12988021080252375171104),(1695,66498779337643686885818418),(1697,1612347497383321638),(1698,1612347497383321641),(1699,117659959255191),(1700,842270998262964375),(1706,140201558532283),(1707,129757137699003),(1708,66524413313044),(1710,1144050660902011100),(1711,1080990367828598855),(1712,15503868082),(1714,136355549347948),(1717,1144046262452797478),(1719,8855491124150649479255),(1720,9372026982013318381768),(1722,1062978719843868847),(1723,1720507014756221055),(1727,1080995317913796767),(1732,15503868091),(1733,113812272791734),(1734,20671053829),(1735,131953609662523),(1737,94909827262544455701856282),(1749,12483739769),(1752,15168323771),(1757,1080992568865448047),(1758,1144050657008746559),(1761,1603383733200126010),(1765,1062970471761879226),(1766,131407344656581),(1768,122608030015637),(1769,1720503712999268458),(1770,1144046262788341919),(1772,950363987262169238),(1773,8117553796212875280533),(1782,8634112146777865838632),(1787,12618608876592048971834),(1795,8117540287063797244057),(1797,1035930177400258623),(1799,131953878958207),(1801,900822188578897983),(1802,15168323767),(1807,113811936993429),(1811,1035927978377003071),(1812,139654084345919),(1818,113262516986039),(1828,72846488485888830205403332),(1830,10331131546663133855766),(1831,3136257261247286870022),(1836,9371999949412451016790),(1842,1080980471284957276),(1846,1540359729783324694),(1847,50583239729202)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108816 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ae07584b3114d 0x2132097c4b31211 0x218a0a0c02507f2 0x8dc55e86ed00fa) (w 0xff40128141103a 0xb8428c80d680fb 0x3ac30a802500fa 0x5d203ec3fd07f2)) (q (w 0x11da075c5c10b7a 0x213443181418912 0x9403e83f907fa 0x52e30a821880fb) (w 0x11241fc827b03fd 0x56c4e0802682b7 0x1f603e85c104f6 0x22e4273861504c1))) (q (q (w 0x1f7c354872d10f2 0x21c411b86a502f2 0x3e20adc0251012 0x86c0bf82ab057a) (w 0x183c1f08d7f0b2a 0x5d612082e100aa 0x18444c480311199 0x63e13e818e8063)) (q (w 0x66624d83fb078d 0x20241be813308f9 0x17d42a38ae70a56 0x196c41f829f1596) (w 0x1dbc31a8ac10aa6 0x35dc4358dbb0ee2 0x126c1fd88591b12 0x4ce012801b10f2)))) (q (q (q (w 0x31c43582f51039 0x113c20b830b1b12 0xfec09980391012 0x35ba063c0250936) (w 0x110422588591b12 0x6c43c80c70332 0x21c2063c3fb004a 0x372a063c0c7004a)) (q (w 0x1054616844b1762 0xe4a099c49b018e 0x300c4f5819998f6 0x32a424d83fb1bb6) (w 0x4cc3a0844f018e 0x113c6018198833b 0x6742fa83b10e82 0x31c0998ca91bb6))) (q (q (w 0x32c2063c49b07f6 0x2e94417413384f2 0x2dc0cec8790333 0x31e01280c70036) (w 0x33aa0d2c2b11305 0x6ae1fe84490152 0x726227827d1961 0x132a0f1c57d0a01)) (q (w 0x330442c41ff829e 0x218a107c879040f 0x213411184f51a3e 0x1fcc40e820f0072) (w 0x502107c27d04f2 0x88c27a8863079e 0x17a0a0c20f109a 0x6ac063838f040a))))) (q (q (q (q (w 0xb7c60c41ab8162 0x288403e887d1732 0x8d411b882f103a 0x1bb44908abd036a) (w 0x218c2448449019e 0x5041df884d0356 0x33e19e896a80fb 0x26720a0c13f07a1)) (q (w 0x90c0c141ab886a 0x21f419f8b99027e 0x2e6443e81ab0892 0x17044df41838892) (w 0x60e13d80ab0306 0x21341fe804910c5 0xef44c1404987f2 0x1220d5c50b067a))) (q (q (w 0x283c0d5883f062a 0xfe442685bd10f2 0x18545b04049846e 0xc54244893a8357) (w 0x5ac02481ab107e 0x21341fe8863103a 0x60c262880907f2 0x6ae2438bee8093)) (q (w 0x1314102cd891c1d 0x692107c8790092 0x19d20d2c50b09a2 0x86e10782118892) (w 0x152c4828b67152d 0x339434d8313061a 0xabc0b5870b0976 0x14441788710582)))) (q (q (q (w 0x1e4430a80630432 0x60c40e87d50f56 0x83c00d8863107e 0x14344048049034a) (w 0x5ac52e40498436 0x202440e8051846e 0x1bca0c1c615031e 0x21340a3831509be)) (q (w 0x218c0c18b6b16d2 0x63c41f88090036 0x183a0a3c615178a 0x27ac01a82e109e6) (w 0x9ec5b58b4709da 0xd630a85ef0036 0x8dc0b58abd0991 0x17bc1568035103a))) (q (q (w 0x63c40481470a8e 0x2dc0cc40358c2a 0x21e4202848910c6 0x97a0a3c401006a) (w 0x207405b88630912 0x277c13d8e0f07ee 0x21e402488590e26 0x20fc0c1c401006a)) (q (w 0x1a6a0a3c147062a 0xd400f418f8c52 0x34cc0428152803f 0x36e13780dd01b6) (w 0x1dc42fe819315e9 0x36c0468425134e 0x9ec1208713004e 0x724707801f103a)))))) (q (q (q (q (q (w 0x21640a3884d089e 0x37601a88790092 0xde43708beb11c9 0x218c244895908ca) (w 0x29cc195882f016e 0x21342128183107e 0x216405c87d50f56 0x1b2c4d2890f10f2)) (q (w 0x37448c87170dda 0x41a05bc049006a 0x1c4c01380db011a 0x7c40e827b0482) (w 0x243c43c8a73105e 0xd406e86ed134a 0x2dc0e4844f0092 0x21e47148ba2803f))) (q (q (w 0x9e40e82370c2a 0xd62f884a514bd 0xaec4558a390bd9 0x22ec0ad8035806a) (w 0x21ac40e80270bc6 0x143684027803e 0x136426d8a79074e 0x1dc411d86351582)) (q (w 0x21c46dd8d7711f6 0xd1c43587ab0f22 0x3012024c16b10f2 0x129c29f85991c6a) (w 0x90426985c303ae 0xa8c4a7871e816f 0x75c2a385e709b2 0x90430a8879016e)))) (q (q (q (w 0x21e40b58e0f0092 0x2dac1f986151012 0x7c200802704f6 0x243c094402788a2) (w 0x127438b87150366 0xc5c188815f07d6 0xfcc404816b1276 0x2e43ea87ab0f22)) (q (w 0x267c2448451068e 0x20743da83568093 0x185443c89a90092 0x2c4431884d10d6) (w 0x6b2024c01f004e 0x25344908ae719ce 0x5a435086a3117a 0x56c29182f5062e))) (q (q (w 0x2d7440e823702f2 0x213402485e306ee 0x1f543d58791004e 0xd1c00f886b0172) (w 0x68c4d88ce6804f 0x136400e898c8093 0x1e44324873f0c82 0xdcc603401d8faa)) (q (w 0x17b44a68325076a 0x223435088ef1596 0x3f45db808114be 0xd44268317003a) (w 0xc2c0b583470a46 0x8dc0bc804905ea 0x2d7440e88bb02b6 0x114400f886b0172))))) (q (q (q (q (w 0x9c42c83bf1012 0x36c0e38994803b 0x2ac13d824110fa 0x2b1445c404987f2) (w 0x21ac40e8e2906ae 0xb045d140b790f2 0x2ac13d824104de 0x21641df8809016e)) (q (w 0x185443c801f004e 0x5ac4d140db803a 0x45c1608173002e 0x9ec024826f04e2) (w 0x8d411b881d0156 0xefc404845101b6 0x185443c802710b2 0x185443c8e0f003a))) (q (q (w 0x9c42c83bf003a 0x404182889e802f 0x20ba00ec46508c2 0x2e9416081731562) (w 0x21e443589ad027a 0x9ec5b5883f0c2a 0x7c00b81a710b2 0x12630a80b6804f)) (q (w 0x207205bc2371745 0x147206dc02708b6 0x322206ec017003e 0x36c43c80dd0c2a) (w 0x19d443c40db889e 0x3764d3877112b2 0x294c5d080491011 0x21ac06e89f310b2)))) (q (q (q (w 0x113c00b883f003e 0x36c013881d046e 0x5c30a85aa804f 0xf0c0664049803e) (w 0x20fc02488790912 0x2c4431884d002e 0x2162024c01f004e 0x218c024844905b2)) (q (w 0x20fc013884d0162 0x5e00f886b002e 0x29cc417401f8fe6 0x12624486e0804f) (w 0x2702066c571063d 0x6c0ba40db8486 0x45e012887881bb 0x43a00ec0090039))) (q (q (w 0x9441741478882 0x8ec03c824e82a7 0x31f40f38c9282b7 0x494263415f84a2) (w 0x10d467f85f8824b 0x5d61ad84ee82d3 0x1c4a0bcc2430311 0xe8c023418384f6)) (q (w 0x3e2023c4c3098e 0xfb42d74199826a 0x16f443f41a38a0e 0x2a42688214834b) (w 0x2a60d2843b086e 0x302a0d2cb4302a5 0x14020d3c1951182 0x11b20d6c509031a))))))) (q (q (q (q (q (q (w 0x13920e3c2371296 0xc720e4c4eb0416 0x233430841e78772 0x17c6a4899c841f) (w 0x8a40eb83f51c6a 0x106a10ac241192e 0x2dfc00f4219863a 0xb8c50c421b90c6)) (q (w 0x32e2110c60d0c1e 0x89628182750b1a 0x8b63e58c770bf1 0x136a117c50f13b5) (w 0xfec60b42338622 0x185406380d6847b 0x8e434f8b82847f 0x1f5443182af0e16))) (q (q (w 0x21c440487ab0f22 0xb040638605090e 0x18544a282e102a6 0x2c0c381424f8abe) (w 0x17fc0a9425593e6 0x1bf430a8a8f1432 0x97e2af894505c2 0x20fc435813d10b1)) (q (w 0x181c286825e84c3 0x93e43c8615049e 0x216440e861f153d 0x2514160825f803e) (w 0x93c2af887904fb 0x21340a385de8507 0x2a9400b836f04fe 0x142c286824f03b2)))) (q (q (q (w 0xa0c30a82210966 0x51e2af88790dfa 0x51c28e8039047d 0x157c43c86150442) (w 0x111413f85de828f 0x185412781470a2e 0x9f20a3c01710f2 0x21e42af8147049e)) (q (w 0x213400b83e2828f 0x36ec286850b047f 0x5345c5424f828e 0x81213ec227045a) (w 0x36ec286824f07f2 0x313c2124205828e 0x1c643b8827c8507 0x13840c082b304fb))) (q (q (w 0x1a0404882530f22 0x54414180950086 0x2024285883f0032 0x31c4318dbb0a1a) (w 0x1eac2b387d5003e 0xa360a388710ad2 0x2e2451a82b71415 0x1c6c362827d029a)) (q (w 0xa34345894d0d0e 0x216414180950ca2 0x1eac2b38569040a 0x202400c87d50f22) (w 0x20fc06388630a1a 0x7c0a88dbb0a16 0x131a102c14710e2 0x1c6c42c80c50356))))) (q (q (q (q (w 0x1dc43ba8cc10cda 0x5441028a8b103a 0x142c41f8019049e 0x36ec2868809003e) (w 0x23f467c4147828e 0x347c00f41ab8f96 0x31c102c863109a 0x2441a682b2849f)) (q (w 0x41c41f842319f2 0x110422584cb10b2 0x15a43ea87910f56 0x93c00f815110e2) (w 0x1dd438d8771134e 0x19443538a0a84fb 0x1f543c887ab19f2 0x21c42b38569003e))) (q (q (w 0x286c029883e8507 0x54414188590652 0x122c2468487003e 0x18d412780c710c6) (w 0x8c3b889a70cda 0x9f40998809002e 0x2f40c040239b76 0x1cc50d8859084a)) (q (w 0x1a1c34f89a704a2 0x89c0b38a350d86 0xadc3408b211012 0x17f450580430582) (w 0x122c011822d0f96 0x1eac2708487091a 0x159c2b487d50f22 0x307c417825310e2)))) (q (q (q (w 0x31c4318dbb049e 0x2344ce4023803e 0x358205ec10700a7 0x2f2083c24107f2) (w 0x41c2638719134e 0x93c60f882f02a2 0x964011801f1b76 0x8e00f81510046)) (q (w 0x5c49f803904fd 0x8fc05ec1470046 0x41c23d8982820f 0x2f46dd81470abe) (w 0x81c2fb80bd00fa 0x8e00f8023103a 0x5c1108ba10f9d 0x1f64a282c10c2a))) (q (q (w 0x2f642684891cc9 0x2f42258255107d 0x9940a9850110d6 0x43c12f83dd05c2) (w 0x7c00b807d10b2 0x17740ec801b10c6 0x176c4a282c10dfa 0x8c43c855f0c2a)) (q (w 0x79c20d4023828e 0x1f61fc84411436 0x2512083c3dd0df9 0x15520a0c6fd0282) (w 0x51e027804b021e 0x59e04a80911109 0xa8a0c0c26308c1 0xf6c1c841e79c6a)))))) (q (q (q (q (q (w 0x3e2103c53f0a86 0x134c10340f9826e 0x8fe2c985ec840f 0x93e19a83c908c1) (w 0x95619b86d30631 0x9663d687931109 0x15e02b805b11fd 0x2c9a02dc9790185)) (q (w 0x943ea40c38b7a 0x62202bc0570fb2 0x286435d41898482 0x13ec083814084fb) (w 0x41e28684cf0b06 0x506431802510c9 0x141c4e882131285 0x17345538c4a8427))) (q (q (w 0x4c00a89988507 0x943d540138f5a 0x36a009c013051b 0x54402d40db84ee) (w 0x2862008c00f0022 0x111c054405b95a6 0xdea054c50f067a 0x2f8a14dc5cd1136)) (q (w 0x3022007c00f002a 0x1eb42e4875f129a 0xa345fc4015851a 0x2a400787a0853f) (w 0x1d5c36f89a508f2 0x1e8c00987a70ebe 0x3e14f80150f36 0x3c14fc0110f31)))) (q (q (q (w 0xe7a007c28d0f5a 0xa7c14687ad0156 0x1eb2153c28d0f5a 0x1e7a008c28d0022) (w 0x9dc637824114e6 0x1d5c48780110f32 0x4c3d382a70b92 0x1e6a008c28d0f5a)) (q (w 0x9f2008c011002a 0x3c2218b9b13c2 0x1eb414f80130f4e 0x4600887af051a) (w 0x1e9414682830f59 0xa0c55040118022 0x3c008828d0f5a 0x3e14687ad0536))) (q (q (w 0x1472008c4d104cd 0x4e2ee85df088a 0x81a00accb31061 0x2072133c229075e) (w 0x15c464427d804a 0xa3602b839a8507 0x282a14dc00f1691 0x15c323429f80ae)) (q (w 0xac602b8648854f 0x18b2159c0570c99 0x15c02142bb80ae 0x15c3254043801e) (w 0x15c01442c3801e 0x3c3284029801e 0x15c32a42c780ae 0x15c44142d5801e))))) (q (q (q (q (w 0x3c45042d9801e 0xba6007862685bf 0xbb602b800f1705 0x18aa17ac00f0c45) (w 0x3c0024305801e 0x15c0078a14800b 0x15c00782d6861b 0x3c02b830e85af)) (q (w 0xc4e02b8bac861f 0x318a18fc0570821 0x33f2190c057001e 0xe22194c057001e) (w 0x115a195c00f00ae 0x40a19ac00f00ae 0x256a081c00f00ae 0xf2a19bc057001e))) (q (q (w 0x31da19fc00f00ae 0x2d9a1a5c00f00ae 0x2f7a1a6c00f00ae 0x3c2a8435380ae) (w 0x3c727435580ae 0x3c58a435780ae 0xd7602b873e86b7 0x16207fc05701fd)) (q (w 0x2fa02cc057001e 0x31f205fc00f00ae 0x4c21afc00f00ae 0x4a2098c00f00ae) (w 0xf7a094c00f00ae 0x7e21b1c057001e 0x6ca0fcc00f00ae 0x8720d9c00f00ae)))) (q (q (q (w 0x15c00e421d80ae 0x3c0af401d801e 0x3c01b415f80ae 0x15c116403780ae) (w 0x15c023422d801e 0x15c0b34047801e 0x15c12c400f801e 0x59e163829e80af)) (q (w 0x19e212cc2df053d 0x75c0154305860a 0x9bc0b9872e8057 0x19f4437436784e2) (w 0x15843c7436990f6 0x4821b5c7950f1a 0x61c25c4121810a 0xfe40c980c286df))) (q (q (w 0x156418d8e488187 0x363c12f43738946 0xdde0618e1486eb 0xdee2f28e071119) (w 0x30ba10ec21d0521 0x12cc481429187f2 0xb1616280368713 0xb521c7c2431a1d)) (q (w 0x70401b43918dae 0x19fc0be40378386 0x12c087417d85aa 0x11ac4f9404b809e) (w 0x5062e28140809f 0x1caa075c0eb11ad 0x8542ab819303ae 0x4220e0c241099e)))))))) (q (q (q (q (q (q (q (w 0x2d32084c5ef15ca 0x84c0f941c38282 0x6e20f9c5070af2 0x72a0dbc1b703de) (w 0x28e424d8acb01f6 0x129414440fb8946 0x136c00286d08373 0x8ec55e40058476)) (q (w 0x2864278891a8397 0x28f20f7c58f1742 0x134231421585c2 0x17609f805c8727) (w 0xe6e4bd82c71a5d 0x6821cec34b053d 0x254619828d066a 0x2e740628a4b0122))) (q (q (w 0x1a0c33486db0742 0x54400c8d270e2a 0xae0c2802a8033 0x1094232806b01fd) (w 0x269436587cb06f2 0x1ae20286ed121e 0x2463e5837905b1 0x1244203810108c9)) (q (w 0x1dbc36687710de2 0x101c1888128812b 0x269c48c8771080a 0x252c4f741298df6) (w 0xabc1438aa5109a 0x1fa42448e6e8343 0x2a940d083358fce 0x256440841a1850e)))) (q (q (q (w 0x19c08080e8873f 0x56c611832880cf 0x24c437683171942 0x1a1437d872d117a) (w 0x16ec55e8b510666 0x34440b586a50c9e 0x83a194c2371756 0x4be392812f1432)) (q (w 0x3a207cc0f90551 0x1354048846512c2 0x972107c90f0d96 0xba4371425d80ca) (w 0xe8e11d80e88667 0xe9e4cb856710d1 0x1c6c3ab890f0249 0x123c23041258ec2))) (q (q (w 0x324c43643af86fe 0x21aa1d8c86b004a 0x3c07f43b5804a 0x10945f283791a1a) (w 0xc2c20e8aa112ea 0x8ec26d80730f96 0xab4125893304a2 0x1e3455785f510de)) (q (w 0x136c201815e8497 0x21240ad816b092a 0x25cc48789a50496 0x1d342e487590eae) (w 0x21ac0b584870f1a 0x23cc0cb83b10a8e 0x92e1da886c82bf 0xb2c12d415f82be))))) (q (q (q (q (w 0xf74698417b82f6 0x2aec2bc8943035a 0xee629982748763 0xf642a082970bdd) (w 0x17c2bf854f11a2 0x2aba171c2e505c6 0x195c17642e5959a 0x6c4328793077b)) (q (w 0xb0424388310472 0xbc446843c390e6 0x2b8a1e3cd3105e3 0x362c1e1857313aa) (w 0xb94156801b078e 0xf0e51c81f10372 0x87a1e3c9390e0d 0xf1c405810502e6))) (q (q (w 0x286466c4105903e 0x414420893710b6 0x8e4678855f0b02 0x1182082c94310da) (w 0x19ec1768c13058a 0x8e43c981b50cae 0x414569805f0246 0xf0c671887305e2)) (q (w 0x28e40ed81f103ea 0x219415684870372 0x41617288310036 0x6e627581c902f9) (w 0x10c16d41c9918a 0x37541ed8766843f 0x5da162c5430a7e 0x4e41dc4177848a)))) (q (q (q (w 0x9042bf84e90276 0x2d5c41442db85c2 0x2d62176c14110ca 0xaf40cc43b98282) (w 0xb3416c43c38556 0xf2604d831e859b 0x79e12083c303cd 0xa7c174823b176d)) (q (w 0x33b420483a50622 0xd417643a5880e 0xf0c30b88628787 0xf2e0eb82ec8787) (w 0x218c2a789c30a7d 0xf2c1e1886709a6 0xf0e0e18757121e 0xbb21e5c9110385))) (q (q (w 0xb9630b89dd05ca 0x218a07dc4a501f5 0x14c0aa42e585ca 0x17f4212885f0582) (w 0x224448789a51446 0xf0c43082e510ce 0xb960a088651542 0x183a176c23b05d1)) (q (w 0xb8e2b9861705c6 0xf0e0a0888110c9 0x4bc16dc2db0c1d 0x218c170861719b2) (w 0x20a41e18237102e 0xb6c02a43c38772 0xccc1c342db85c2 0xe1e1e188668667)))))) (q (q (q (q (q (w 0xc621e1cadb0be9 0x1a412e4319842e 0xf2e1e5838684bb 0x31621e7c4d10e45) (w 0x283418980a5056e 0x28cc62c80a48627 0xe8424b43d18572 0xf44163870f130a)) (q (w 0x5444be82d50cca 0xb3c21082d10e36 0x1d5c48787cb0796 0x25dc3b0896d070e) (w 0x50443281c30eb2 0xc4c5e680a487ab 0xb5433283d5141a 0x1e2c0a8897d05b2))) (q (q (w 0x1c6c4b6875912ee 0x1d5c48787cb0ec2 0xb440a088650386 0x10841c383cb059e) (w 0x1fb4055899c814b 0xf2c0aa82c1014a 0x30d417a40a5870e 0x130c0ff849687ab)) (q (w 0xb941e743d987d6 0x20a41e58155108e 0x27a1edc3870772 0xe94332807900fe) (w 0x2a7426a82c705aa 0x25dc48c878b07b6 0x1d5c48787cb0eb2 0xb440a088650386)))) (q (q (q (w 0x29442983cb059e 0x288c43040a5870e 0xe1c0e18757121e 0x332a1d2c0a510be) (w 0x5f413a826d032e 0xb040aa82cf0482 0x265c3e583b91052 0xe1c052885f0362)) (q (w 0x70c3ab890f0282 0x108c429415582e6 0x17f42fc84e302aa 0x70c3ab890f134a) (w 0x556052885f070e 0x248a0e1cccd063d 0x218c2a7838789a6 0xe940aa867d0abe))) (q (q (w 0xee441480a510be 0x11a052c14110ca 0x5062618423078a 0xa7a0aac2a71449) (w 0x2b2c1808397029e 0xea414f4301855a 0x9320ffc4c303fe 0x131c14f810b0572)) (q (w 0x2fcc021410b8742 0x53c39e82d305a2 0xe961ae854d193a 0xdfe1c2837f04b1) (w 0x20c21d4c11710f5 0x94c12f43b982a6 0x97e2e283a9059e 0xb3e2258087083d))))) (q (q (q (q (w 0x1dc463080eb03ed 0x17141d485f91ae2 0x9f45b582cf0046 0x151c572870504be) (w 0x8fc2f685f106da 0x7020fbc025090e 0x246c42c41898312 0x5f20e0c3251abe)) (q (w 0x2bc400c820b0356 0x1b740e0885904c2 0x1e4441f801f10d6 0x662e283a9004a) (w 0x376012861501b9 0xdb457282cf0031 0x2dac25b82530bda 0x3ec06380dd004a))) (q (q (w 0x90407d41ab8482 0x3e607c82a28383 0x3e40de852d10e1 0x31c12085f50a8e) (w 0x6207cc0250046 0x9ec043841f0636 0x56414b826d0bae 0x3e456584b704a6)) (q (w 0x1dbc2a981c10482 0x942e283a91aee 0x660d580c701ba 0x26004800b04a1) (w 0x2e0a482d305f9 0x21320d5c9970121 0x8fc06e420b804a 0x86c42640dd8c2a)))) (q (q (q (w 0x81210dc7710de2 0x152102c4f5004a 0x90445840558c2a 0x9861fc856a84bf) (w 0xed2136c0251ad5 0xdf42a2855f06ce 0x9ac13280e108d2 0x22ac3668a4d0852)) (q (w 0x9b452482c50ede 0x5cc0c9815d02b2 0x9405281170482 0x17d457280f882b3) (w 0x81412080fb004a 0x584022801881f3 0x7a00cc2050482 0x6415582c114d2))) (q (q (w 0x18e407c82ad057a 0x35dc3b787770aa6 0x6601281170482 0x134c2148bd102ed) (w 0x9d200cc1590032 0x90415e82990332 0x134c0b88176808b 0x3ec2fa80f90aae)) (q (w 0x1dbc2a982050482 0x5de269817681f3 0x114c07c80450031 0x660ac8117004a) (w 0x5dc5e88b2f02e1 0x9e400b838e808b 0x81401280190072 0x79c6ec401982b2))))))) (q (q (q (q (q (q (w 0xbcc4b182dd0902 0x6240ac80250a16 0x3e600c8d8909a2 0x175438d81f7098d) (w 0x17e41c781510eea 0x3e41bb8017003e 0x13446c4802307f2 0x9408b80190312)) (q (w 0xa7a00cc159040a 0x4ec4ce40f98ce6 0x15406e81ef0b1a 0xb841028615128a) (w 0x70410240198032 0x8f406380198032 0x32d200cc2050032 0x185401a405581b2))) (q (q (w 0x75c019826681bb 0x56645584288277 0xd840bb844b0351 0x238c0c3850d0682) (w 0x25920b8c56b07f2 0x1aac0b8804502e6 0x33542cc86030ee2 0x157c6aa8117004a)) (q (w 0x129c01e83ad0756 0x81c11483871aea 0x75c214813b02b2 0x9f44e9856b09a6) (w 0x13201ec2c10032 0x6402a846301ba 0x15ac1fd84d3026e 0x109201ec03d0542)))) (q (q (q (w 0xf451e4045911e 0xdf4608876e809b 0x223408b82290bf2 0x1df408980e101ba) (w 0x15ac1fd82e5149a 0xf601e804d0abe 0x45c012821b1491 0x75c13385ed0c2a)) (q (w 0xe4a026c03d09ea 0x3bc11f861500aa 0x22345268429022a 0x134c0eb804d1156) (w 0xf601e84f50032 0x6408b821b1515 0x282026c02509ea 0x116c08b40558cc6))) (q (q (w 0x352050c01904fa 0x22c2ee85df0a16 0x5c63c827f016a 0x13d400c8109057a) (w 0xc4031803d004a 0x1362018c04d0c2a 0x193c5a888bd06ae 0x294244823717b2)) (q (w 0x151c27a801904fa 0x1c2f885ed055a 0x82c02686150062 0xe4286836e8063) (w 0x1360188b630062 0xf4012802301bd 0x6413e8615022e 0x202201ec04d0047))))) (q (q (q (q (w 0xf400c827d00a2 0x25c022403d804a 0x128c01185ec808b 0xf42a380311596) (w 0x9f403a85ee8063 0xc401e85470032 0x8dc0e383348063 0x322c2f882ad014a)) (q (w 0x2842fb861500f6 0x1c27a801904fa 0x4a003c0390416 0x6400b827f0046) (w 0x1e01280070062 0x8dc42c8045003d 0x9400c800704fa 0x14aa00cc1a5000f))) (q (q (w 0x9a011c52d006e 0x45c003884d0672 0x292018c0b1014a 0x2cdc0a940378036) (w 0xf60128809000e 0x11601e80eb0769 0x722026c2c916f5 0x27cc02786ff07ce)) (q (w 0xea400d80a5025a 0x21646af8151009a 0x171400f82af107e 0x94c012800702a6) (w 0xf40758b9f032e 0x9405e403d808a 0x60c01e8045800e 0x31c0bc8018809f)))) (q (q (q (w 0x13e02780a50036 0x6400d80bd0149 0x11540998025000e 0x5a027c04f007a) (w 0x292027c04f004a 0xf402780b1008a 0x54a01ec025002e 0xc2c0128007122e)) (q (w 0x181425280870836 0x1c30a8b6b0a32 0xe41fc8441004a 0xf401c8019007a) (w 0x2c7437e40458416 0x45a01ec03d1406 0x3ac404803d1752 0x8e45ec403d803e))) (q (q (w 0x13e00f82af00fe 0x1c0a980250079 0x1c0278152807b 0x2c40528489004a) (w 0xf60228401007a 0xefc01280070445 0xe400381531686 0xe600381531686)) (q (w 0x11601c85f700f5 0xf400380251175 0x11401c861516c2 0x54403980ae8073) (w 0x1c0a9801f00fa 0xe401e827d004a 0x1c30a80d6803f 0x11600d801f004a)))))) (q (q (q (q (q (w 0x94111404f820e 0x1c00f804f098a 0x640a58044809f 0x66012886b009e) (w 0x138401280170061 0x322a00bc01f0032 0x940d040318c2a 0x138405880a50072)) (q (w 0xf40a9801f0032 0x7e00b8031000e 0x4c28e821104fd 0x9400b8615003e) (w 0x642708039007a 0x54c01e83748027 0x1e0128013000e 0x2ca4009c5c90751))) (q (q (w 0x5741344017846e 0x7e1ee80198482 0x2e6c17b80ab0e46 0xfe43fb80171042) (w 0x6600c8722802f 0x38c1bf402587f2 0x1e4c418887301ce 0xa43a24031800e)) (q (w 0xe611d837e8053 0x7ac17889d5145d 0x6c08f82bf03e2 0x2b242a782e30ae6) (w 0x6e2a78a6d0c2e 0x106420e843f1761 0x11607c80e8807b 0x2fac32c867b08c9)))) (q (q (q (w 0xb1a027c42500da 0xd0a031c7cb06f2 0x1c28f4075899e 0x1f6003851a80f7) (w 0x1fd2045c0070a41 0x1c42740a1800e 0x2c6003885a815f 0x210205ac00708b1)) (q (w 0x1c43b40bd800e 0x356003881e818f 0x187206bc00710e5 0x1c3c940dd800e) (w 0x39e003880a81bf 0x3572074c0070509 0x1c6c940eb800e 0x3e60038dbc81df))) (q (q (w 0x3592083c0070501 0x1c04c4109800e 0x45600383588133 0x109a02bc00700ad) (w 0x1c00a4117800e 0x47e00383f0802b 0x412096c00706d1 0x1c1e34105800e)) (q (w 0x1e0038bf48267 0x4de055827704e1 0x14244c985bf0979 0x6dc66a8ae88277) (w 0x52e0c68243045e 0x2920a9c24318dd 0x17409b415988fa 0x143c0a5405d9442))))) (q (q (q (q (w 0x2ac0a940218042 0x3ee12280fa826f 0x37a0a5c4a318ad 0x9dc09b415397f6) (w 0x5762bd833a826f 0xdba0b8c57b0345 0x914015417787f2 0x5e6006835e8057)) (q (w 0x952000c001001d 0x2741e4400f8606 0x360068362813b 0x29202cc05917b1) (w 0xff4052418387f6 0x6361c680a48313 0x2920ccc4a90149 0x127c05241a1895a))) (q (q (w 0x69624d80a48347 0x29207ac0f50149 0x128405240f381e6 0x6de23f80a48353) (w 0xe52052c4830149 0x185c1d841c188ba 0x7261008d42838f 0x16e30b805b0925)) (q (w 0x11920f3caa10ad5 0x11820f7c6cd069a 0x7be36681ef070a 0x16bc56e850901cd) (w 0x17c0b883d3017a 0x33cc2bc804b027e 0xdc24486171576 0x1bec06f8140827f)))) (q (q (q (w 0x1cb42a58d450e2e 0x2820a0c0370912 0xa0c06a8d0b155a 0x122406f84e702e6) (w 0x16042bf805f0abe 0xcc421288f90e5a 0x92c01b86fb0846 0x720b8c0c70af2)) (q (w 0x1a94203840500d2 0x7601b89190d9a 0x39c198828d09cd 0x5c4211804f11f2) (w 0x48c00e86fb0e5a 0x15e42bf824b00be 0x152406f855f0b02 0x122406b80c70a96))) (q (q (w 0xb841dc401d806e 0xca40a080d503de 0x2a3405e851501ce 0xf4c2d7813f0496) (w 0x18340ec804b00be 0x37c2a384210c1e 0x122430b854b0a92 0x1c5c5c94069806e)) (q (w 0xee417581ef1976 0x16c110860f03b2 0x37c2a380690162 0x122430b854b0a92) (w 0x87436a4069806e 0x1c24272824f069a 0x39bc39683110d72 0x1a945a885bb0cae))))))))) (q (q (q (q (q (q (q (q (w 0x33641dc80150582 0x2c425a805b025e 0x15fc00e824b00be 0x1a42af85810af2) (w 0x185c2a5854901be 0xdc24480d7018e 0x27740828a66802b 0x151c30b8015015e)) (q (w 0x2cfc1dc4015818e 0x149c457401d8752 0x8e400e86b5051e 0x761d483b90592) (w 0x59a034c6cd1825 0x149423380e501c6 0x1192071c5670ad2 0x39423440318062))) (q (q (w 0x38c24682a705b2 0x1b342b385690a4a 0x11a4145801c81c7 0x154c36682870a62) (w 0x35c2a4854b01c6 0x7600a83a901be 0x117c2fa82ad0525 0x742948031090e)) (q (w 0x152c2a386b50d9a 0xea4164828701ae 0x541d48b3f002a 0x2c6228460803b) (w 0x37c64e82a705b2 0x1dbc3bb86cd0c72 0xc61d485470bfa 0x1a7c31c8ab7011d)))) (q (q (q (w 0x40423087090e1a 0xa7c246814f0572 0xc4169834b0d2a 0x159c2a5854901be) (w 0x149400a83a90ad2 0x1c5c023403181ae 0xa7c24684670d9a 0x159c06f82d30696)) (q (w 0x38e29283a90ad2 0x2a080c6cd17b9 0x1ddc15682d90c72 0x12342fe85f5054e) (w 0x38c0808467090e 0x159c2b485250062 0x152c2a480df0a8e 0xc600a83a901ae))) (q (q (w 0xb64169814915f5 0x12342fa82a7055a 0x11a071c0df090e 0x37c2a380e30ef2) (w 0xea406b854b0a92 0x2c16c40e3802a 0x12342fa82a7055a 0x59a005c0df090e)) (q (w 0x38a080c14f0292 0xe0c23040e38062 0x35c2fc876f0d9a 0xacc34981c4827f) (w 0x154c298813f091a 0x38c1c185f90ede 0x35c2a5854901be 0xc400e80150752))))) (q (q (q (q (w 0x11a41d1865681c7 0xe432b40418082 0x4fe22d80d48073 0xaec33c80390081) (w 0x1dc406b80df193a 0x1dbc36687770c72 0x38c1d482d10c02 0x152c2a4801d0062)) (q (w 0xea200ec0d7002a 0x7e4272403196f6 0x2f41e7824b000e 0xe60c180df0296) (w 0x10742988c0315e5 0x154c1b9831b06fa 0x288c32d876f017a 0xf3c06b824b000e))) (q (q (w 0x2b0462c80390162 0x2e40d281830d3e 0xf3c12540398482 0x38e06b8a230083) (w 0xe43b841418306 0xb4c16880f90282 0xc61d480310582 0x3e431c810105f9)) (q (w 0x288c17b87770dba 0x7f46c4824b0686 0x5640cc81a100be 0x52c20b80bd187e) (w 0x60c1d480df0886 0x11344b34039834a 0x35c0c5824a8283 0x59e5be80d48293)))) (q (q (q (w 0x134439180f912ae 0x78a0b8c3a900e6 0x351c0838509030e 0x10cc07a857d1226) (w 0x30fc0ac80a518f2 0x5240b8841d0832 0xe40588141017a 0x2b2c15e80310142)) (q (w 0xab40c183a901ae 0x17aa018c1a50bea 0x37340db83650226 0x3ba0b8cbb3187e) (w 0xb242fe876f0d6a 0x60c05280e10772 0x107420c8171034a 0x6942fa82ad0306))) (q (q (w 0x387c0db418b8752 0x2920f1cbb31646 0x2820f7c1591ba2 0x276a026c2ad009a) (w 0x17ac5a181670a12 0x1a7c02680d101a6 0xb2415685fd0ee2 0x46c03983a90772)) (q (w 0x62c0f781e3082e 0x1360d285f50306 0x2f42268a6b0141 0x1ddc31c80b10292) (w 0xb2406b824b19be 0x306c050418b8752 0x78c20b818b0886 0x18e4156818303de)))))) (q (q (q (q (q (w 0x35c1258cdf0eee 0x62e1d483b90592 0x56405281390e91 0x62c20e841902e2) (w 0x6942fa8031009a 0x15242a3801d0306 0x35c00a80c70a96 0x2cec515401d815e)) (q (w 0x5411c83a9050e 0xea44f880d48063 0x28409b80e682e3 0x33a0c5cbff0e16) (w 0x2b7405e80cf8a0e 0xea20f8c13701ce 0xea41648527115e 0x7e626083a883ef))) (q (q (w 0x62e16489270315 0xb5c16c81270529 0x19746118425054e 0x195c0da86b71242) (w 0x159c2b4818b0162 0x152406f81f703f2 0x5c60b883a90a96 0x62e0d0819900bd)) (q (w 0x7411c81710061 0x3e2018c0d7002a 0xe742fc4171879e 0x1c643b887cb1776) (w 0x152c2a480df0cae 0x7406b80150752 0x7141c08530836b 0xacc14f869305be)))) (q (q (q (w 0x1dbc37885531846 0x7162b385f90ee2 0x714163899f053d 0x37c11d82d305a2) (w 0x10220e2c3a901ae 0x7de203849502f2 0x92404081791a39 0x17f43b886f103ee)) (q (w 0x152c2a481c50476 0x7406b80150752 0x17e200ac1b50062 0x1354031401d89fe) (w 0x185c16d4031921e 0x7161fc8b8c836b 0x7de17b8c511735 0x7e605e8ca30161))) (q (q (w 0x39a102c0e10551 0xe42103c0bd157e 0xde456c83cd17ca 0x3cc052420b8bf2) (w 0x48607981208423 0x66e2fc819b0985 0x27f210dc0f30ec9 0x2f4057809913d2)) (q (w 0xaec388421d802a 0x8e41dc4221892e 0x142402880e68447 0x106408d85f480a3) (w 0xfe2ae803f1472 0x1a6455e8247011d 0x5ac0a6822f8566 0x18e43b0871b0f22))))) (q (q (q (q (w 0x152c0a885490ec6 0xdc2e8875710e2 0x8f63f989fb1522 0x93e2f68acd0bdd) (w 0x20a12ac2cb0599 0x1e3c1d2408384ba 0xac410425d907a 0xdc411b8165101a)) (q (w 0xea44658251156e 0x3f414488788057 0x17d42a3852f06fe 0x9960c1879501f6) (w 0x99414b8c4904e9 0x17042de8163037a 0x61435383a91542 0x34344f9800484cb))) (q (q (w 0x152443c84bf10de 0x9940b284d909b6 0xea455084010f2a 0xdc411b88210476) (w 0x3434619825884cb 0x136c2fa82ad04a2 0x324c0b585470a92 0x1e5407d8265101a)) (q (w 0x26942a989771542 0x1a9c3b0871b0eae 0x1a9411d837112e6 0x9461d485c90eb2) (w 0x28ba132c0dd0be1 0x34e466d42678962 0xe240e68d551432 0x28455c80b0839b)))) (q (q (q (w 0xf61fc803c84d3 0x1d5c487802710f1 0x40426340278ba2 0x78c20b426b9712) (w 0x17d20f1c18303de 0x6da132c2650512 0x1062136c0a51766 0x1fda0f1c18303c6)) (q (w 0x1072138c7e514e6 0x31040ac427984da 0xdec6ab427b8306 0x21d213ec0350282) (w 0x14c229425184a2 0x9442fe84250582 0xaf404340539542 0x107461f80a484ff))) (q (q (w 0x209a089c11b0226 0x8208dc7c71ab2 0xde4000402184ee 0x109426a8e13186a) (w 0x269448782710bfa 0x2202000c5cb0eae 0x2e941dc40b38166 0x17b2140c3a904e3)) (q (w 0x2d406e84171762 0x86460184cc8507 0x374565824f03da 0xa0c2518a39016a) (w 0x6000811a850b 0xa1410c8073018e 0x21e405a82830946 0x2a2c5b787228237))))))) (q (q (q (q (q (q (w 0x32443c85fd0582 0x107408d841701a6 0x1d5c48780dd06da 0x9044fb411b8b96) (w 0x243c04485fd03da 0x46c3ab8a390066 0x21e412780c70b96 0x2d2019c19d01ba)) (q (w 0x9b420e8417010a 0x9b420b408981e6 0x109208dc0b51806 0x2054169819d81fe) (w 0x159c12682370476 0x74c4aa897506f2 0x2694487875912ee 0x14020f6c5cb0eae))) (q (q (w 0x1cc0f64219830e 0x8ec1ea424f8172 0x1f2c3e282d91a7e 0x7ec4ba8379074e) (w 0x243c3ac897312e2 0x5cc2e58757134a 0xf3c4a882c104e6 0x105c06480d3049e)) (q (w 0x46c064c5cb0eae 0x215456c819c83f7 0x9741268a230476 0x136c1bc84d703ca) (w 0x243c3ac897712e6 0x1d8438d8757134a 0x6762e587630c72 0xf040f68253079e)))) (q (q (q (w 0x56407a804b00be 0x7ec1858c3f04da 0xab4039811b0172 0x2241328acb072e) (w 0x11d428482188237 0x41e4878d47020e 0x16ca03bc27700ed 0x244c03b81e900f6)) (q (w 0x10cc02584e9020e 0x47414c829d01ea 0x30fc13683b302b2 0x46c20c841d016a) (w 0x22414482651596 0x12e2e587570066 0x27ec14f848d008d 0x8b41cf8b890ace))) (q (q (w 0x1d644bb81d319da 0x17f42fc820d0e36 0x25b40608757121e 0xa92023c5cb0ec2) (w 0xc2c023824104fe 0xb0405a8c03082e 0x1d5c487804b0bfa 0x672023c0730b96)) (q (w 0x7b412983cf074e 0x2b2c1cb80c90616 0x2e40428265055a 0x243c2fc8073008e) (w 0x2202023c5cb0eae 0xab40f6804b8492 0x136c26b85470bea 0x1de2e5875912e6))))) (q (q (q (q (w 0xe9c0ce804b09b5 0xab45658397079e 0x1dc1298bb10bea 0x107405a830b0172) (w 0x25cc2fc80470832 0x172c3ab890f0eb2 0x12fc4f9886e808f 0x2adc11b880d1042)) (q (w 0x2fdc12c4077849a 0xe5c03b8c351866 0x22413282ad1596 0x1d5c4d289770066) (w 0x21743ca87610e36 0x1d644b988430d4e 0x22602388750b96 0xac415c8c3300ed))) (q (q (w 0x220461a806d05d2 0x1a9c0448b89084a 0x1e5443a884310ba 0x25dc4d2871b008e) (w 0x1d643ab876112e6 0x352023c0330b96 0x2c40a4845b079e 0x11e02380bd0752)) (q (w 0x1de10d80f50961 0x2922044c18d014a 0x2962e58757121e 0x21bc064c571070d) (w 0x294421885d13e6 0x3d62e58757134a 0x41e0b3818f01a9 0xb440be8977156d)))) (q (q (q (w 0x26a409e86fb05a6 0x22c412589f3135a 0x2f408382530482 0x924483411b8162) (w 0x92c4f981f90df6 0x10741858c3f019a 0xea4058811b00e6 0xab415e80f5017a)) (q (w 0xcc023854f0bea 0x1cc41e1404781f6 0x2141448a2b09a2 0x3360d281e30826) (w 0xf740d68b431b85 0x43c2748a2b0e9e 0x30fc13681590272 0x243c066841d0616))) (q (q (w 0x172c3ac875712e6 0x6940f180b50066 0x38413c40cd808e 0x1ad414480ef010a) (w 0x29cc0a4876f009a 0x2c41dc82af0592 0x78c05a80cd017a 0x1360d280470066)) (q (w 0x2d0c3e98a650771 0x134c45485a50376 0x1cc05a80d101a6 0x7d418e841d082e) (w 0x44c15f85eb03d6 0x153c2fa82ad13d6 0x69402380331592 0xea41b88880819b)))))) (q (q (q (q (q (w 0x11c066804d01a3 0xab411a88ca809b 0x21426882650b86 0xa0454280730002) (w 0x9dc09d4001808e 0xc2c26d816b0166 0x420c841d016a 0x157c3a78a850066)) (q (w 0x243c3ac89730bf2 0x11c14085cb0eae 0x4243826a8003 0xde42b38e130d4e) (w 0x36342fc85fd1ba6 0x25cc4bb890f0e36 0x172c3ac87570ec2 0x602680470502))) (q (q (w 0x1f1c11c88b11bed 0x17f47098881046a 0x172c3ab890f134a 0x11c1388001008e) (w 0x47a000c04701a2 0x5642218c03187e 0x125a019c27b036e 0x19944c283e907a2)) (q (w 0xb543f1870f03fe 0x1a9c3e5895900c6 0x1d644bb89730802 0x1d844b680c10e36) (w 0x1d5c48785f90ace 0x243c0e9839f0b96 0x10bc00c85cb0eae 0x1084601826d082e)))) (q (q (q (w 0xcc0c581fd0332 0x7dc23a4019834a 0x243c00c80479b12 0x6600085cb0eae) (w 0x940ab832308e9 0x844132829d0b86 0x10742178c3f04da 0x1d5c48780190832)) (q (w 0xcc0cc81a10b96 0x88200cc001034a 0x355a012c4c70742 0x374133854f031a) (w 0x1360d2803503aa 0x17e42fe8171000d 0x2d61a784d68167 0x94185816d09b9))) (q (q (w 0x3140398c33083a 0x10040a884cb016a 0x5b41cb8038819b 0x99426e82ad1596) (w 0xa440e280850616 0x3340504039834a 0x18d4336871b0072 0x35c05987710eea)) (q (w 0x6406f80bd002a 0xcc0d0818b009a 0x87a00cc001034a 0x43409588cb046e) (w 0xf9c6198a33193a 0x18e435384cb004a 0x1d8c4b9896d0e36 0x26140a887590ec2))))) (q (q (q (q (w 0x1e5400b88430b96 0x13400c88750752 0xcc0d0818b03fa 0xa1c0008401034a) (w 0x1f8c0a6829e8033 0x2e243538959045a 0x1d644b981d3073e 0x3043ab890f0e36)) (q (w 0xe62e5876112da 0x1361208c0315d5 0x14940b0870108d1 0x2a4426b816d04ba) (w 0x1b344b9841d0616 0x18e43b0871b0eb2 0x17e42fe82c10ec6 0x3362e58757121e))) (q (q (w 0x28e426381db0201 0x2e2402680cd090e 0x1c6c1e783a70f8a 0x1d844b680c106f2) (w 0xb0401c87230482 0x1d5c48785f90bfa 0x402380190b96 0x2c4416340399252)) (q (w 0x2fcc085804785fe 0x1a7c355871b0c72 0x1dc43ba8777056e 0x8dc01d80930176) (w 0x37c06a80f912b2 0xb44005404d82a2 0x137453b816d14d2 0x1cc20e830b1762)))) (q (q (q (w 0x2fcc24380b5018a 0x18e45c484c70996 0x1ddc31a866d0e36 0x13407187710eea) (w 0x5405e80a102a2 0x7a005c0190072 0x1c8c5cd887d0156 0xe40058443027e)) (q (w 0x784531400b8002 0x2fcc031829f02da 0x2a00fc14d02a2 0x134c3914039814a) (w 0x13605e80a1009a 0x7da039c039027d 0xe4026807304be 0x11a005c0010016))) (q (q (w 0xa9c19082550126 0x8dc0a68b890216 0x22644bb87951042 0x2fcc3b186390eae) (w 0x1a9c0a887610e36 0x172c3ac89731086 0x122c1a840398752 0x324c1178a62808f)) (q (w 0xb640958b9c809b 0xab453481c9011e 0x21bc02685470bea 0xacc153869909a2) (w 0x26140a68b89090e 0x1e5435380390e46 0x23143ac89730eae 0x1d8c31c896d0ebe)))))))) (q (q (q (q (q (q (w 0x172c3b0871b17e6 0x5c00c884302a2 0x6600583a90002 0x21d201cc4cf1b61) (w 0x4005801904c2 0x2c0c889548017 0x1a7c39082908033 0x29cc05d87710142)) (q (w 0x641dc80d5055e 0x6940058aa50322 0x157c0d340198002 0x28ac2fe85f90582) (w 0x10b42e58757121e 0x62c0d281e3085e 0x71461f81ee809b 0x132039c1a50522))) (q (q (w 0x6940198019182e 0x9200cc0010016 0x1c6c15a89a102da 0x306c36186c70d3e) (w 0x37c1dc8151055e 0x100403980190142 0x131a00cc00b0002 0xa7c0808033891a)) (q (w 0x17e411686a70ace 0x18e400f404d86f2 0x1d8438d8b890ec6 0x1d5c4878a730f06) (w 0x1d470a401f8b96 0x110c43e8b9907ba 0x134416801f0fca 0x1c6c5398b890f06)))) (q (q (q (w 0x1d5c3b08973121e 0x6464885cb0eb2 0x208a00fc0010016 0x7e005801f164a) (w 0x1940418bbd00a9 0xec35580690c72 0x307c3b8876f0eee 0xabc3a780d5020e)) (q (w 0x6e201dc3b90592 0xc941258bbd0dba 0x21f409b8ac10c72 0x2843b887770886) (w 0x2cb460f8a731686 0x108401d83b904a6 0x6400f80bd0802 0x2c068800b0002))) (q (q (w 0xe7c0e583d48003 0x269456c837905b2 0x172c3ab84d5121e 0x4f40af819a8017) (w 0x179c03d8ded03d2 0x5cc58581850f8a 0x376413a891314fe 0x3ec2e0800b00a6)) (q (w 0x17e42af87610e36 0x2343448423064a 0xb0455089a5084a 0x1d5c4878a490bfa) (w 0xac2005c0010b96 0xba40ef8b89193a 0xc9c34f871b0c72 0x26c3b887750eee))))) (q (q (q (q (w 0x17f41dd89ab046e 0x6606f80f901aa 0x10940b580610df5 0x2674677808d01ce) (w 0x157c1608015000e 0x16f42fc85fd1492 0x244a00fc3f90162 0xc9412580c30b4a)) (q (w 0x1dc44d3842313e6 0x640638a7f003e 0x2c405e80fb0306 0x2e005800107f2) (w 0x27cc29f857110dd 0x9444d281d70a9e 0x210c42e85cb0eae 0x16f400583a910f2))) (q (q (w 0x382a005c00107f2 0x384c192832f1226 0x17e42fe84230abe 0x32443ab890f134a) (w 0x31a00ccaa10b96 0x26b412581770a12 0x2c41dc82c91686 0x3441fc8019017a)) (q (w 0x2b2a000c0010016 0x3742a785f50112 0x1f8a005c1a5006a 0x50c0a882650242) (w 0xf641cb83a11596 0x256403186e70e1e 0x74c2b381a50802 0x243c00083470bf2)))) (q (q (q (w 0x172c3b0871b0eae 0x99407982a48033 0x21c20e401f834a 0x2b2c15e831b0282) (w 0x99200fc1a5003e 0x50420c8acb010a 0xadc012403b889a 0x904541801e80a7)) (q (w 0x172c3ab890f0032 0x40a00cc0010016 0x74c1058003070a 0x70c2b7405595aa) (w 0x10c3a180550a46 0x8c42118a8109aa 0xa1c000834702a6 0x8344d287590d9a))) (q (q (w 0x1d5c48785fd0bf2 0xc1c08140438b96 0xdac0e140038006 0x1b5c00183cd09c2) (w 0x108c54084d505aa 0x8344d2890f0d9a 0x39641e7885480ab 0x1d5c3ac828700aa)) (q (w 0x17e40218a490b96 0x172c3ab890f0bfa 0x6600c8001068e 0x10e23a8b2b1515) (w 0x10c12084990e45 0x157c524814b1596 0x642fe85f90582 0x3a200cc9290002)))))) (q (q (q (w 0x27c0d6826f0172 0x108c2128325011a 0x29a464e80528087 0x354120801f0582) (w 0xec0508cc102a2 0x2c406f8401034a 0x1ddc31c87750e36 0x137412382fa80ab)) (q (w 0x1a4436781dd0412 0x14ac1c282e905be 0x10041e780070a5a 0x5406f8287068e) (w 0x18e43b785530c6a 0x8ec22d80d50eee 0x1dc406b80550cae 0x159c29540618166))) (q (q (w 0xe0c02b40698206 0xb441698069070a 0x15432b823b00c2 0x1dc43b786cd0aa6) (w 0x400a80d70166 0x81202ac019050e 0x28e42f48465039e 0x70a030c035090e)) (q (w 0x33e4534842305a2 0x18401d8a770142 0x354120825f0496 0x269c366863908b6) (w 0x29243b8876f0eee 0xd400580dd0a9e 0x37c00080b100aa 0xb8032)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17047396552),(1,856682013125891250954019749934),(2,881438698217632057605174362116),(3,1053968765165699183),(4,20670021637),(5,9371909876876792258687),(6,1387155419105099796),(7,30830707804499984368853061),(8,8892371093253520957593),(9,25235013758),(10,15704457325),(11,9371914380474875625496),(12,9371905371626353451129),(13,17114734827),(14,572017631990341658),(15,628937923005405497601576812634),(16,8855477597407708258457),(17,7342504655975492619816148031209476),(18,106388792918347195196080132),(19,139654084378745),(20,201765618565150),(21,11364338392911508373524),(24,227075257524311),(25,193520153657373),(26,140753260683451),(27,2089050),(28,129208120131771),(29,76774907072303567637799065),(30,1067474072396013716),(31,72544183225998878147444908),(32,945858738366906470),(33,3813805862988573799265967744561822513466949650),(34,188184417019210815777936654340),(35,207264049373209),(36,193520154091551),(37,8120475669),(38,945893797399056075893659762692),(39,1540281656203206675),(40,8892380109242828161079),(41,106388792918356541044916228),(43,4427569894748198256658),(44,1878051627853119538),(45,140203907539127),(46,67405547471309412096090265),(47,13825851550),(48,104580754361792695289397339),(49,213880648228942),(51,1270046982769172501),(53,2576093828137263166362375382548504),(56,1950105369640615955),(59,1085496715363180634),(62,131957033582760),(69,131957033337000),(72,215529915670606),(74,210562584322077),(76,116561655300165),(78,31133049908331339910930436),(79,10256632915856673923090),(80,10201530392),(81,10256777044239291973655),(83,1071984270166769703),(84,1040449724912836761),(87,14228062292),(88,14362280022),(91,8523333687),(94,13422755912),(95,846777283811979093234331910148),(99,1966200),(100,1085497268340842683),(101,1085498916601503932),(103,1085494518219350199),(104,17047175294),(106,12214796342),(107,15704457322),(108,140203773485214),(109,118209782292633),(110,17249059056),(111,983045),(115,11275272232),(116,12416516248),(117,139654084788444),(120,104465886920854),(123,140200014897302),(124,139650191523903),(125,14832804027),(127,23576045938027306682605586),(128,2878034374362090708996),(130,77380661380302879579414648),(132,16107503724),(135,122609909481630),(136,1080990368769048697),(138,117660226994234),(139,69823657405504044091506838),(146,207266465415199),(148,1544804497351204949),(150,1144040757645918246),(151,1153061708514386107),(152,6936836650513900095548585672949784),(153,1035927977906888745),(155,1040449723704877209),(159,12214853752),(162,96725281459807318966509593),(163,1148544912935313583),(165,118211795853513),(169,1490949),(170,24483625881584896529629188),(173,169330495225875),(174,1085494518957596873),(180,945856013819046017100032434303),(183,1080990367828877399),(186,77380661299234236519628982),(188,382843904430669842),(189,1396172513025081391),(191,1148521271623344298),(192,856685338188494099989980659716),(193,14295916634),(196,14430134362),(197,122609976328282),(198,129206375243866),(200,139650460467263),(204,122609976598618),(209,14832738394),(210,14832803930),(212,14832345178),(213,215529915670631),(214,8892402627246200119465),(215,7379535391381609160762),(216,210015244574767),(217,1878047776609304580),(218,1148550410493452471),(220,108202661236107752769912862),(224,128656686538843),(225,126034317115956478962024452),(227,1148550411634270377),(228,13209309967487582306351),(230,42374010723369995857291154649689505965),(232,64382716246792943017574548),(233,1720503712730833002),(236,140754603065503),(239,1441321209710395437),(241,8634067137175643177050),(243,1058463022970773590),(248,596756922334560231883826495573),(249,77380661380308376802107560),(251,8486470664937690030233),(252,963880279473971250),(255,14316276876185371508740),(256,175925887361063),(257,77077802691065819533222057),(259,7379454300197621301298),(261,115465033918156737125875778),(263,8376949630886769922082980747247634),(265,77380661380308376802107567),(266,1148548762635296951),(267,23622950981),(270,1053958874459996252),(273,12483231795),(274,5172586445540940346929889848639638),(276,129758144315579),(278,213880648228971),(280,1720492717614555222),(281,195718774546468),(286,9408920470155502231620),(287,140753260740795),(293,15436021862),(299,13355929156956256428111),(303,1058472920119468215),(304,129207046414523),(305,3763473600595984793604),(308,963853891194544183),(312,12483289208),(318,581898317354160355832564768921),(320,17047175288),(324,16175177884),(328,990910129816936596),(333,69292946092181662247332874660801036292),(335,1747438439814627332),(339,1769956437951479812),(353,220457316237342),(362,217708537167902),(364,215509513912350),(367,213859440934916),(371,991287),(372,218257487446020),(374,218257487716356),(375,124828527693253172456554587),(378,216058464190468),(384,117277611270109341191340036),(386,155585324662788),(388,1603413422161887317),(390,7220852289221612453233704883683332),(391,299607182058628102668368969732),(393,534975061757315995620540598449098203537412),(396,12987967040355113148482),(399,31133049908326391034822660),(405,382843903960907794),(406,16107372577),(409,27203708975719462916472836),(411,69827109281877),(415,124826276825642826283573278),(421,1751970081485447198),(425,841892324332728440208635404292),(426,1603340846676279314),(427,46733874995221),(429,15533946489698748129284),(430,4021867631413578399748),(440,139650460008499),(441,1085484621943619785),(444,25636626479),(447,32342123319906908749578244),(451,130857723322555),(453,16107618425),(461,115457101611025164501631006),(464,23622950944),(465,10404224894390134603803),(468,17046683768),(471,1558304301049880653),(475,1720491618102927444),(476,12483231802),(478,264946977058509192880774856708),(487,127007687401655),(491,1085496718316200105),(492,871614976599831573951188402248),(501,1513254010252525640),(503,66526158331924),(519,77077913371531910118367390),(532,129205234262170),(557,1040439),(578,1062978719843999914),(599,227063379738708),(600,132507192090782),(618,227057674674255),(681,3416427),(693,15772303547),(726,116559507521573),(728,77380144857964063674138800),(733,3538994),(793,169328817659940),(794,3449189),(795,130857655943355),(796,3547457),(807,3473458),(811,3448882),(815,3219733),(822,3449113),(836,188421),(839,3416119),(847,3449141),(850,3416114),(851,23891632173),(857,8523817015),(870,3416411),(888,3449173),(892,132507057496213),(901,20670013481),(909,3514721),(913,124258908332215),(923,3481963),(924,12618716960788445118551),(935,210019204644991),(941,7248314418),(953,1860115304400994431),(958,129205368479898),(959,792365044123520032099499417618),(986,3137591),(996,16107839691),(997,25636626463),(1088,991282),(1097,186922681532441),(1098,4058770141606411051078),(1100,3383607),(1102,1148547113099509926),(1109,130307900022971),(1112,129208120131762),(1118,3481957),(1122,3481959),(1141,195718774595620),(1144,8120680477),(1148,188023401275471),(1149,69826169856050),(1159,3383679),(1161,130857387475127),(1164,3416405),(1167,46734143463444),(1172,3137657),(1173,3407993),(1175,66526628192324),(1176,3547445),(1182,22817710085),(1185,1153061708514517182),(1190,3481897),(1194,8523817022),(1196,25636626487),(1200,3219739),(1206,3514649),(1208,2916357),(1209,3416421),(1211,3416373),(1214,1720568580225490976),(1218,8120926233),(1221,1153061707843297487),(1227,210015244574799),(1230,127006345191574),(1231,696349),(1234,3383639),(1235,3449175),(1236,69825901289551),(1262,140753663336636),(1270,59379802611785),(1272,8523309111),(1273,188023401275465),(1274,1071985919098437788),(1276,1531270607113969701),(1277,8121057348),(1278,195720318197833),(1289,20670013476),(1292,140202699579566),(1297,210015244607591),(1300,69827109412967),(1301,1720503715952541823),(1304,172627285237786),(1305,153933574250518),(1312,14832050201),(1313,195720251088973),(1316,210022493020287),(1327,140753260478620),(1329,8121057316),(1331,140203907711196),(1332,175926021685273),(1336,66526158331955),(1337,25636626491),(1342,66526158331940),(1352,8120729636),(1360,117112149319766),(1361,66526628192276),(1365,23623073817),(1366,6174711833),(1373,140203907670238),(1374,3383346),(1377,107606351922296704616431652),(1381,13691756731),(1383,140203907522747),(1388,1720563082667417631),(1395,23891640361),(1404,15905792068),(1417,1261089811427696648),(1423,572015983461064726),(1432,186923084324941),(1433,22817710157),(1434,3416123),(1441,17047027771),(1448,50583239688242),(1464,70125556787483129102762137),(1465,1558295503815565335),(1476,193520154026057),(1484,8191327264458147291289),(1491,186923084324937),(1499,169330495340573),(1501,23623016477),(1507,1531274456545697817),(1508,12988021087949090816072),(1509,1720568580225597519),(1510,66526628192275),(1514,8523364151435908800665),(1516,414377898989207572),(1522,188023938146383),(1523,186923151433747),(1531,188022326992915),(1537,10403119253),(1547,15772303543),(1552,186923151433757),(1553,22817710109),(1560,990910129817329860),(1562,188022327418947),(1590,66526561083412),(1593,3959873558),(1611,1062978720179380399),(1612,20669939757),(1638,3416083),(1639,855784546460942375),(1650,7248240681),(1652,855784546461073431),(1654,20669898772),(1657,140203907670206),(1693,12988021080252375171104),(1711,1080990367828598855),(1712,15503868082),(1723,1720507014756221055),(1734,20671053829),(1749,12483739769),(1769,1720503712999268458),(1797,1035930177400258623),(1802,15168323767),(1811,1035927978377003071),(1812,139654084345919),(1818,113262516986039),(1830,10331131546663133855766),(1846,1540359729783324694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2108816 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2564511804101a9 0x300c07d84188083 0x39c0de80db0552 0x13440038ae70a5a) (w 0x154c09f82410e46 0x1043b8876f0c6a 0x10fc00c801501ae 0x4005814b1596)) (q (w 0x92005c00b04c2 0x8dc04b8c991466 0x14c534401982a2 0x90400f82c111e2) (w 0x1fdc0a880191042 0x1e5420081a50076 0x11200cc85d0752 0x1a9c245848d024e))) (q (q (w 0x1384131846108d2 0x15244fd401f8f2a 0x1b3c0ff831907d6 0x1a9c17a82df0dd2) (w 0x7c43788f90662 0x25cc3ca86a50476 0xea421284230d9a 0x5541cc8460803f)) (q (w 0x131c261814f078a 0x113413e8c99090e 0xd1c4108739046e 0x9642e84230f2a) (w 0x1ba40a880471a75 0x8ec01d82f50fee 0x1e541a38abd00c2 0x1c6c3ac86cd0eae)))) (q (q (q (w 0x23e419880130ec2 0x94120825f10de 0x64211801f10ea 0x41a3840110ba) (w 0x1d643668977050e 0x1c6c4b68757134a 0x4c3b186390ec2 0xc2c57c40198016)) (q (w 0x52c5658c310bea 0x2c1d480190002 0xea400c80171482 0x1b4352400b8016) (w 0xb64001868905ea 0x17f456c8423084a 0x243c4d284d506f2 0x172c3ac87570d9a))) (q (q (w 0x32a00bc1831542 0x70427e83731596 0x64c063815d0a0e 0x116c06a80fb0b7a) (w 0xa1c00580170306 0x1b3c56140198002 0x6140b182df02ca 0x14ac07381bd070a)) (q (w 0x18d42a98ae70a5a 0x23ec3b8876f0476 0x6412580071446 0x5406b845b01aa) (w 0x60c2e085bd0802 0xa1c005801701be 0x1df200cc001068e 0xdf471a846901c2))))) (q (q (q (q (w 0x1b34114848501aa 0x3743b7854f08b6 0x6401a8a4903ae 0x60c2de8287002e) (w 0x80418f40198016 0x4b4437812317ee 0x157c2b884b10056 0x153c2fa8387055a)) (q (w 0x18e4211801f10ea 0x1d8c4bb89a50e36 0x172c3ac87570ec2 0xea43ca887910ba) (w 0x60c1fc80fb0032 0xd1c20082870016 0xe841ec400b8002 0x1f94373870f02a2))) (q (q (w 0x17e42b38a7300c6 0x10040f18dd3089a 0x22c200cc1a5068e 0x70c211401f8486) (w 0xde453982d3104e 0x1d3c00f8e0b0bfa 0x1d8438d80190bfa 0x243c6c68001134a)) (q (w 0x1d644bb800b0eae 0x70c10540198b96 0x209c2118be50006 0x8343668a730f96) (w 0x642fe85f91b1a 0x1d5c4bb890f134a 0x41a385cb0eb2 0xcf448940198016)))) (q (q (q (w 0x7c60b8a2a803f 0x642fc874f0abe 0x649480010016 0x6000800b0501) (w 0x1094160818519d1 0x243c4d285fd0e9e 0x5c2e58b430eae 0x414085c11542)) (q (w 0x600580d10016 0x30d45c486a7017d 0x54c41f8871103a 0x53c019400b806e) (w 0x5c01c800a802f 0x1d644b98acf006e 0x1d8438d8757134a 0x456788590b92))) (q (q (w 0x45678111079e 0x660008acf018e 0x9644082351ac1 0x122c14f816d0009) (w 0x220411d829b05be 0x1004012886b0662 0x108c4b98347050e 0x5c5678791006e)) (q (w 0x643b0871b0eb2 0x1d5c4d28001006e 0x456788590b96 0x6656780c6800b) (w 0x16002802b8002 0x121c1a78b130839 0x8f418589850996 0x17243b0871b12da)))))) (q (q (q (q (q (w 0x456787f3065a 0x4567883f0ad6 0xcc0fb838a8067 0x940028001159e) (w 0xfc12281cc804b 0x52c565843f159e 0x14210802503ce 0x132a002c02b0002)) (q (w 0xb844ce40258202 0x109400b808d0016 0x25cc0028aa1006e 0x1c6c3ab89a50eb2) (w 0x456785c90ec2 0x2e0008acf018e 0x4567816f1541 0x2b3c063800b000a))) (q (q (w 0x22c27d400b8002 0x357c44e8583030e 0x1d5c4d28423064a 0x2b3c2de8aa10b92) (w 0x31c002800b0002 0x892005c001159e 0x51c1c5802b8326 0x108c1928425011a)) (q (w 0xce2e58757134a 0xb7c14d848b053d 0x1a9c19886a50476 0x25cc438886b002e) (w 0x16f414380330846 0x1d8438d87590b82 0xdc56784250d12 0x1d5c4d28aa10002)))) (q (q (q (w 0x6400283f90b96 0x38423440198002 0x18dc15e837d0852 0x75c01b858313ea) (w 0x27411b817a8067 0x25c4435881d084a 0x22644d28033159e 0x1d644b986cd0eae)) (q (w 0x42de8aa10b96 0x269421180050032 0x1455085cb0eae 0x3a403e8b70806b) (w 0x9d413787c9030a 0x4d41a2831b0452 0x3642c48acb1156 0xb8410a817f0efa))) (q (q (w 0xcc01a81d7159e 0x42e587590d9a 0x141fc85c10b7a 0x2b3c06380190016) (w 0x5d455d40058002 0x36aa005c6171286 0x3dc0154019800a 0x108c2128325011a)) (q (w 0x3854550824309a2 0x1d5c4d2801909a2 0x70a015c0010b96 0x5c0e4837f16e6) (w 0x209c1568423084a 0x20bc30b805b13ba 0x231436680370476 0x1c6c3ab89a50ebe))))) (q (q (q (q (w 0x1a9c3b186390ec2 0x20b42e4875912e6 0x20ac2e487590d4a 0x1d644bb8d8d166a) (w 0x6c41740178b92 0x140158019002e 0x17243ac8b350002 0x80c11585b0802f)) (q (w 0x2c284898b1432 0x6630b8abb0af2 0x25dc38580e7018e 0x400b80050772) (w 0xac0e380c68057 0xee44bb870b01ce 0xae0008017000a 0x39a019c017018d))) (q (q (w 0xa4400581c719ca 0x29a453380a10df2 0x277400a82c1020a 0xcc30b801b1286) (w 0x5c00283b9055e 0x2e01586c10002 0x7e40e8808d18e5 0x1be408c803d04d2)) (q (w 0x27740828a670512 0x3541dc82390c2e 0xee409980e7018e 0x2c1258001000a) (w 0x394518402b802e 0x1a9c10b82a6806b 0x8c2b282d90eb6 0x22f407e88f9006a)))) (q (q (q (w 0x1bec38b86b70e6a 0x1a9432b864f0512 0x35c058810514ce 0x6c02d89dd002a) (w 0x92c01580330c2e 0x37c1dc82390016 0x401b8005002e 0x2204538883e8003)) (q (w 0x2edc14f4005909a 0x17ec11b834b03be 0x21e43c88e29103a 0x5e014856e8017) (w 0x91c19586970289 0xc440068ced05da 0x18e43f9889300fe 0x8ec010891912ee))) (q (q (w 0x220440e87590ec6 0x4240cb82e70b96 0x32010c791109a 0x56c26d81790102) (w 0x21c4404854b02d6 0x3082006c97712e6 0x1a9c14f40298922 0x6e400182ec8057)) (q (w 0xb5436689771932 0x1a944fc84dc8007 0x2132019c9731232 0x8400240398002) (w 0x861a987f2800b 0xee00085470009 0xc62a58031053d 0x1442c8c2310e2))))))) (q (q (q (q (q (q (w 0x1d644bb80091232 0xe5c2e5875710f2 0xec2f982ad1596 0x1601c80dd0002) (w 0x68c565803b0bdd 0x2162004c0dd000a 0x17f404082d3041e 0x24a45e68aa30eae)) (q (w 0xa1c00284870b96 0x1601c800910f2 0xc244fe80a90041 0x24644b981970f22) (w 0x1d844b6875912ee 0x26084884d0b96 0x3ac00280010a8e 0x1fcc5e383528043))) (q (q (w 0x65c3e5800b026e 0x1e44438800d0a92 0x243c3ac89771232 0x18e43b0896d0eae) (w 0x8424385cb0ec6 0x21e4000884d0012 0x35da002c027000a 0x21e40028757121e)) (q (w 0x3e42fd40058b8e 0x1600280c68013 0x6a40d18acb14bd 0xcdc539882f047e) (w 0x17243ab890f01ba 0x21e4000884d000a 0x4c418a806a800b 0x12240588aad0252)))) (q (q (q (w 0x14063400b815e 0x36521802a800b 0x8608b808d1c99 0x8409b8bd5035d) (w 0xd240074021879e 0x16b41868a91005a 0x108c19281ad0ffe 0x1e1c27086a703fe)) (q (w 0xd2c2b3855f1026 0x269438d85f90f96 0x1d5c3b08973121e 0x211435980050eb2) (w 0x2092007c5c70002 0x6240008a73079e 0x1acc409800f1252 0x132a007c0011096))) (q (q (w 0x3fc4fe81510736 0x1a94599806d0062 0x1f2c1188567084a 0x25cc2fc837912b2) (w 0x24f43ab89a5121e 0x1c6c5dd87591232 0x1d5c48781d30ec2 0xc4c55540278b8e)) (q (w 0x1c6c4b6875912ee 0x12c1f7402b8ec2 0x1f8c008881114fa 0xb0c16c86670056) (w 0xde43e587810ace 0x108400289590bf2 0x1d5c48780270312 0x171c3ab890f03a6))))) (q (q (q (q (w 0x9bc0d680e88023 0x1094211808d064a 0x361a5800c804f 0x243c4b985f90f96) (w 0x1d8438d8bbb0eae 0xb63ac8919127a 0xde43e584d5002d 0xb442b890f0bf2)) (q (w 0x3c2016c75709c2 0x62c0ca84d102d2 0x42fe82c10042 0x25b4539802d0312) (w 0x443ab8761121e 0x2122007c5c7001e 0x1d5a008c84b1452 0x32010c5c70ee6))) (q (q (w 0x288c2fc87cb0f1a 0x1d5c487875912e6 0x363b0871b1776 0x1b4265815101fd) (w 0x2ccc3e586a50736 0x215c73688f913e6 0x26943ac891904a6 0x21a40d887610e36)) (q (w 0x40088021001a 0xb63ab890f001e 0xba4018c3111521 0x28c187807102da) (w 0x19e4333802b01da 0x265c16182d505b2 0x29cc3b182530f96 0x1e3c3b0871b1776)))) (q (q (q (w 0x8400688690362 0x243c00780010022 0x171c01684210eae 0x21146668042801b) (w 0x2e24026400f9026 0x904007801f106a 0x1e1c42488251026 0x1d644b980050002)) (q (w 0x157c3b0871b134a 0x256453985fd0582 0x159c16186671446 0x243c3e583790bf2) (w 0x2e9c5e4400f8eae 0x1c6c3ac89190912 0x1b9c00783af0ec2 0x1d64366822d0ace))) (q (q (w 0x3e3ab890f0bf2 0x400783371095 0x1192006c5c7001a 0x3e366840700ce) (w 0x5e420482491521 0x1a9c008c6a50476 0x442888751846 0x343ac891912e6)) (q (w 0x1a9c48c8010801b 0x342e3401192e6 0x3e405b80d4801b 0xcac26c401f8752) (w 0x25cc35280330476 0x19448f4021933e 0x39c05c809f0262 0x6b412080270cce)))))) (q (q (q (q (q (w 0x159c1dc82c10586 0x17f41bc83250abe 0x109421185f914e6 0x8437d876f15b2) (w 0x14058801f08b6 0x13841d48001015e 0xcc06780988043 0xf3c1dc4027815e)) (q (w 0x7c013876f14e6 0x541d480210312 0x3406b80050002 0x14ac19883328043) (w 0x269c2a98b330846 0x1b43b8876f0de2 0x23ec58f8a231352 0x22013c0df0162))) (q (q (w 0x261d480d50f6a 0xcc0d9831506a5 0x1dbc378866d0d3e 0x37c03f8a230ee2) (w 0xc9444a80bc8057 0x2ac5cc843d088e 0x17457380e6805b 0x23ec3b882350c6a)) (q (w 0x28401681991446 0x9c0c480090056 0x35c0008015015e 0xea401080070496) (w 0x1240334009801a 0x1c6c203867708ca 0x1dd4378835b0d9a 0x17f44f887710ede)))) (q (q (q (w 0xea406f80f901aa 0x159c00540218912 0x2e3e585f906f2 0x1bc43668ba70301) (w 0x13c00587710ede 0x7c405881290846 0x142708aad0142 0x94c24483a901be)) (q (w 0x2e00080af0042 0xc440aa81bf00ad 0x95c29680490986 0x154c38d8b33080a) (w 0x1dd404a806f0de2 0x27b400e87710ede 0x92c0038a2311f6 0x2c24480d701be))) (q (q (w 0x241d480d7002a 0x1e0068001015e 0x24ac004c919001d 0x12240d587cb12c2) (w 0x3638d80488017 0x1c002854f0191 0x3c0c885fc801f 0x3e2e58757121e)) (q (w 0x172c3ab890f076d 0x5b401882ec803b 0xb54611830f0d4a 0x17f471382d1132e) (w 0x24640a987cb003a 0x172c3ab890f0eb2 0x2082007c00f0002 0x10a2007c00f05ce))))) (q (q (q (q (w 0x634114401d9596 0x762a78077003a 0x244a010c3d71685 0x22c40c48115064a) (w 0x742b880210486 0xbb40b682328043 0x265c44082d5061e 0x1d5c487875912e6)) (q (w 0x20ac48c8c230b96 0x20942e580210eb2 0xb2416882d30f06 0x3c00e800112aa) (w 0xd72007c005000e 0x93403c83551666 0xdc464c8bb7055e 0x1d644b9891912ee))) (q (q (w 0x1e5442888330b8e 0x742918001001e 0xa02007c005000e 0x1c002800f003a) (w 0x243c19b83b6801f 0x298a00ec5cb0eae 0xcac15b831706ba 0x20403c8059125e)) (q (w 0x31b424482370eb2 0x1e5442888210026 0x400f8523003a 0xcfa009c00f000e) (w 0x1d5c092890f0016 0x333c0cf400b8912 0x17c42282f9015a 0x16b41e084d512fa)))) (q (q (q (w 0xf5c64b80170ffe 0x1d7c4a6852309c2 0x1d8438d8757121e 0x5e12082c10b96) (w 0xadc00182270efd 0x197c153823b19da 0x21244cb81ab1102 0x1d644bb8253002e)) (q (w 0x1d8c31c875f118a 0x1f2c2fc83790bfa 0x148c00588250f0e 0x172c3ab890f14e6) (w 0x2202001c48b091a 0x53c4b084650746 0xc5e584c70122 0x1d6436687cb14e6))) (q (q (w 0x1d5c48787610e36 0x14003854f0b96 0xe0008013001e 0x101418883050011) (w 0xd5c50980059232 0x1c6c024879512ee 0x101463680790ec2 0x1d6448c88510912)) (q (w 0x3c00080030b96 0x4040b688ea8007 0xde45e584c71712 0x246448788bd0e2e) (w 0x12245d386ed0de6 0x24645f38004800f 0x1bb418082ee800b 0xbe41cd802f1662)))))))) (q (q (q (q (w 0x2f2c26384c300c6 0x17f400286c10e2e 0xa1c24487cb06f2 0x1dd400680048013) (w 0xa1c12080090ede 0x37c00382710912 0x4c00180af0752 0x4ba001c001001e)) (q (w 0xadc31940078c2e 0xa4011400982da 0x1adc39a86ed006a 0x8e406f8657157a) (w 0x417388128017 0x8dc008881a801b 0xa444085cb0eb2 0x342e587591232))) (q (q (w 0xe2a006c003006e 0x36001800d0036 0xe402d81b5095d 0x172c3ab800d0006) (w 0x24f4002400d8002 0xcac50989190912 0x12240248bcd080a 0xa43b0871b12ee)) (q (w 0xdc2e587591232 0x2f62002c00d0006 0x103a006c0810572 0x24645d380bd09a2) (w 0x144053400f806e 0x8dc08783dd04b6 0xabc103401181aa 0x28641dc80190426)))) (q (q (q (w 0x35411b8011000e 0x400a8abb015e 0xb042bc861703b2 0xc002801b19e6) (w 0x71c0f9821c800f 0x1c5c26183e5000e 0x15e40ec800f0d52 0x31c30b801b19e6)) (q (w 0x1400080af0912 0x31a003c003006e 0x1a3c06a400f800a 0x6d411186a48023) (w 0xc007801100b6 0x5540124011800a 0x24c418b82570012 0x16ec0068b510e6e))) (q (q (w 0x35411b817b0c9e 0x92c24489ed01be 0x2c10683bc8013 0xee407f8239055e) (w 0x2ab447c804f084a 0x94c02d80b1036a 0x1c125848901be 0x3c00d80d7002a)) (q (w 0x4438b80490df6 0x40578003006e 0x1aa438b8009000a 0x6c00a80d70022) (w 0xc01b8007001e 0x28001015e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h26 h28 h32 h41 h44 h47 h48 h49 h50 h52 h56 h58 h59 h61 h64 h81 h90 h97 h114 h122 h123 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108816 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4038,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1116 7),Z2117,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨(R u26 Z440 26),(R (R Z1423 u90 90) u96 96),(R Z2326 u125 125),Z3505⟩,⟨(R u6 Z638 6),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2645 u123 123),Z3722⟩,⟨(R Z924 u17 17),Z1864,Z2841,Z3909⟩⟩,⟨⟨⟨Z187,Z4076,Z187,Z187⟩,(R u71 Z1156 71),Z2170,Z3318⟩,⟨Z496,Z1468,(R u126 Z2365 126),Z3568⟩,⟨Z682,(R (R (R Z1744 u66 66) u97 97) u114 114),(R Z2699 u114 114),Z3776⟩,⟨(R (R Z975 u28 28) u52 52),(R u6 Z1920 6),Z2888,Z3955⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4110,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 Z1255 121),Z2252,Z3353⟩,⟨(R (R Z551 u28 28) u44 44),Z1534,(R u48 Z2450 48),Z3615⟩,⟨Z735,(R (R Z1794 u67 67) u97 97),(R Z2750 u125 125),Z3823⟩,⟨Z1013,Z1958,(R u121 Z2944 121),Z3992⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4135,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1347 u28 28) u59 59),(R (R (R Z2297 u41 41) u47 47) u61 61),Z3417⟩,⟨Z580,Z1573,Z2594,Z3661⟩,⟨(R u81 (R u65 Z837 65) 81),Z1834,Z2817,Z3863⟩,⟨(R u6 Z1073 6),(R u71 Z2004 71),(R (R Z3102 u122 122) u123 123),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4044 u56 56),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1127 7),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3247⟩,⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z1431,(R u48 Z2330 48),Z3512⟩,⟨(R u6 Z650 6),(R (R Z1661 u41 41) u49 49),Z2680,Z3737⟩,⟨Z929,(R Z1876 u5 5),Z2846,Z3919⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4081,(R u6 Z258 6),(R u6 Z258 6)⟩,(R Z1186 u56 56),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3322⟩,⟨Z507,(R Z1479 u125 125),Z2419,Z3574⟩,⟨(R u7 Z700 7),Z1749,Z2710,Z3783⟩,⟨Z991,(R u6 Z1925 6),Z2897,Z3969⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4117,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u26 Z1277 26),Z2259,Z3375⟩,⟨Z557,(R u32 Z1538 32),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3619⟩,⟨(R u48 (R u32 Z749 32) 48),Z1800,(R u50 Z2759 50),Z3833⟩,⟨Z1034,(R u7 Z1971 7),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3996⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4153,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1356,(R (R (R Z2302 u41 41) u47 47) u61 61),Z3432⟩,⟨(R Z601 u5 5),Z1579,(R (R Z2617 u49 49) u52 52),Z3690⟩,⟨(R u50 Z858 50),Z1839,Z2821,Z3875⟩,⟨(R u70 Z1086 70),(R u48 Z2022 48),(R u126 Z3200 126),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4065,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1142 71),Z2156,(R (R Z3260 u123 123) u125 125)⟩,⟨Z478,(R Z1451 u61 61),Z2336,Z3521⟩,⟨(R u70 Z664 70),(R u50 Z1701 50),Z2690,Z3746⟩,⟨(R u81 Z937 81),(R (R Z1900 u69 69) u97 97),Z2853,(R Z3931 u56 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4087,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1213 u96 96),Z2205,Z3331⟩,⟨(R (R Z522 u67 67) u73 73),(R u32 Z1483 32),Z2424,Z3579⟩,⟨(R u71 Z720 71),Z1760,(R (R Z2726 u49 49) u61 61),Z3789⟩,⟨Z998,(R u70 Z1941 70),Z2907,Z3979⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4122,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),Z2269,Z3382⟩,⟨Z568,(R u32 Z1543 32),(R u121 (R u81 Z2529 81) 121),Z3641⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R Z1820 u44 44) u52 52),Z2782,Z3840⟩,⟨(R u81 Z1041 81),(R u71 Z1991 71),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4005⟩⟩,⟨⟨⟨(R Z391 u41 41),(R Z4158 u56 56),(R Z391 u41 41),(R Z391 u41 41)⟩,(R Z1372 u123 123),Z2307,Z3439⟩,⟨Z610,(R Z1584 u96 96),Z2626,Z3710⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z1846,Z2833,Z3883⟩,⟨(R u70 Z1097 70),(R Z2059 u112 112),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4027⟩⟩⟩,⟨⟨⟨⟨Z161,Z4071,Z161,Z161⟩,(R u71 Z1150 71),(R Z2166 u122 122),Z3295⟩,⟨Z487,Z1457,Z2360,Z3550⟩,⟨(R u70 Z673 70),Z1715,(R Z2694 u114 114),Z3760⟩,⟨Z954,(R u6 Z1909 6),Z2857,Z3943⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4104,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 (R u26 Z1223 26) 57),(R Z2219 u123 123),Z3339⟩,⟨Z527,(R u32 (R u26 Z1493 26) 32),(R Z2430 u112 112),Z3596⟩,⟨(R u71 Z727 71),Z1777,Z2739,Z3810⟩,⟨Z1002,(R u70 Z1949 70),Z2911,Z3986⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4128 u56 56),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1339,(R Z2274 u112 112),Z3388⟩,⟨Z576,Z1550,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3651⟩,⟨(R u81 (R u65 Z830 65) 81),Z1828,(R u126 Z2793 126),Z3859⟩,⟨(R Z1054 u69 69),(R u71 Z1999 71),Z3098,Z4009⟩⟩,⟨⟨⟨(R u26 Z431 26),(R Z4164 u56 56),(R u26 Z431 26),(R u26 Z431 26)⟩,Z1410,Z2317,Z3446⟩,⟨(R (R Z628 u69 69) u73 73),(R u32 Z1595 32),Z2639,Z3716⟩,⟨Z907,Z1850,Z2837,Z3895⟩,⟨(R u70 Z1103 70),(R u121 Z2093 121),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4039,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1118 7),Z2135,(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨Z443,(R (R Z1424 u90 90) u96 96),(R Z2327 u125 125),Z3508⟩,⟨(R u6 Z642 6),(R u1 Z1644 1),(R Z2646 u123 123),Z3724⟩,⟨(R u81 Z925 81),Z1866,Z2843,Z3911⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4078,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1158,(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),Z3319⟩,⟨Z499,(R Z1476 u125 125),(R u126 Z2372 126),Z3569⟩,⟨Z686,(R (R Z1745 u66 66) u114 114),Z2700,Z3778⟩,⟨(R (R Z976 u28 28) u52 52),(R u6 Z1921 6),Z2889,Z3957⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4112,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 (R u81 Z1257 81) 121),Z2253,Z3359⟩,⟨(R (R Z552 u28 28) u44 44),(R u32 Z1535 32),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3616⟩,⟨Z739,(R (R Z1795 u67 67) u97 97),(R Z2751 u125 125),Z3824⟩,⟨Z1019,(R u7 Z1962 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3993⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4136 u56 56),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1349,(R (R Z2298 u41 41) u47 47),Z3424⟩,⟨Z590,Z1575,Z2613,Z3665⟩,⟨(R u81 Z840 81),Z1835,Z2818,Z3864⟩,⟨(R u6 Z1074 6),Z2005,(R Z3103 u123 123),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4045,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1129 7),(R (R Z2143 u44 44) u58 58),Z3257⟩,⟨(R (R Z473 u66 66) u90 90),Z1436,(R u48 Z2331 48),Z3514⟩,⟨(R u6 Z651 6),Z1693,Z2681,Z3739⟩,⟨Z931,Z1880,Z2847,Z3921⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4084,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1196,Z2197,Z3323⟩,⟨Z510,(R Z1480 u125 125),Z2420,Z3575⟩,⟨(R u7 Z703 7),Z1751,(R (R Z2721 u49 49) u61 61),Z3784⟩,⟨Z992,(R u70 Z1935 70),Z2902,(R Z3971 u56 56)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4118,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R (R u26 Z1291 26) u28 28) u58 58),Z2263,Z3376⟩,⟨Z561,(R u32 Z1539 32),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3620⟩,⟨(R u32 Z751 32),Z1803,(R u50 Z2760 50),Z3835⟩,⟨(R u81 Z1035 81),(R u7 Z1974 7),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3998⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z4154 u56 56),(R u1 Z379 1),(R u1 Z379 1)⟩,Z1365,Z2303,Z3433⟩,⟨(R Z602 u5 5),(R Z1581 u96 96),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3696⟩,⟨(R u50 (R u26 Z860 26) 50),Z1840,Z2823,Z3880⟩,⟨(R u70 Z1091 70),(R Z2034 u56 56),(R u126 Z3204 126),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4066,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1144 71),Z2158,(R (R Z3263 u123 123) u125 125)⟩,⟨Z480,(R Z1452 u61 61),(R u48 Z2340 48),Z3524⟩,⟨(R u70 Z667 70),(R u50 Z1705 50),Z2691,Z3756⟩,⟨(R u81 Z939 81),(R (R Z1901 u69 69) u97 97),Z2854,Z3933⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4089,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1215 u96 96),Z2209,Z3333⟩,⟨(R (R Z524 u67 67) u73 73),(R u32 Z1484 32),Z2425,Z3589⟩,⟨(R u71 Z721 71),Z1763,Z2727,Z3803⟩,⟨Z999,(R u70 Z1944 70),Z2908,Z3980⟩⟩,⟨⟨⟨Z315,Z4123,Z315,Z315⟩,Z1322,(R Z2270 u112 112),Z3384⟩,⟨Z569,(R u32 Z1544 32),(R u121 (R u81 Z2532 81) 121),Z3642⟩,⟨(R (R Z789 u96 96) u112 112),(R (R Z1823 u44 44) u52 52),Z2783,Z3841⟩,⟨(R u81 Z1043 81),(R u71 Z1993 71),Z3095,Z4006⟩⟩,⟨⟨⟨Z421,Z4159,Z421,Z421⟩,(R Z1373 u123 123),Z2309,Z3441⟩,⟨Z616,(R Z1585 u96 96),Z2627,Z3712⟩,⟨Z898,Z1847,Z2834,Z3884⟩,⟨(R u70 Z1099 70),(R Z2061 u112 112),(R u126 (R Z3208 u125 125) 126),(R Z4028 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z162,Z4072,Z162,Z162⟩,(R u71 Z1152 71),(R Z2167 u122 122),(R u126 Z3301 126)⟩,⟨Z490,Z1459,(R u126 Z2361 126),Z3563⟩,⟨(R u70 Z676 70),Z1730,(R Z2695 u114 114),Z3762⟩,⟨Z957,(R u6 Z1912 6),Z2858,Z3945⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4107,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 (R u26 Z1226 26) 57),(R Z2220 u123 123),Z3341⟩,⟨Z528,(R u126 Z1516 126),(R Z2431 u112 112),Z3611⟩,⟨(R u71 Z729 71),Z1778,Z2742,Z3811⟩,⟨Z1003,(R u70 Z1950 70),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u61 61),Z3987⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4129,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1344 u28 28) u59 59),(R Z2275 u112 112),Z3390⟩,⟨Z577,Z1560,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3652⟩,⟨(R u81 (R u65 Z832 65) 81),Z1829,(R u126 Z2794 126),Z3860⟩,⟨Z1057,(R u71 Z2000 71),(R (R Z3099 u122 122) u123 123),Z4010⟩⟩,⟨⟨⟨(R u26 Z433 26),Z4166,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1411,Z2320,Z3462⟩,⟨(R (R Z631 u69 69) u73 73),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2641 u123 123),Z3718⟩,⟨Z916,Z1851,Z2838,Z3900⟩,⟨Z1105,(R u121 Z2096 121),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4042,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u7 Z1120 7),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3245⟩,⟨Z460,(R (R Z1427 u90 90) u96 96),(R Z2328 u125 125),Z3509⟩,⟨(R u6 Z644 6),(R u1 Z1647 1),Z2678,Z3733⟩,⟨(R u81 Z926 81),Z1869,Z2844,Z3915⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4079,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1163,(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),Z3320⟩,⟨Z500,(R Z1477 u125 125),(R u126 Z2374 126),Z3570⟩,⟨(R u7 Z694 7),Z1746,Z2703,Z3780⟩,⟨(R (R Z977 u28 28) u52 52),(R u6 Z1923 6),Z2890,Z3959⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4113,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 (R u81 Z1260 81) 121),Z2257,Z3372⟩,⟨(R (R Z553 u28 28) u44 44),(R u32 Z1536 32),(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3617⟩,⟨(R u32 Z745 32),(R (R Z1798 u67 67) u97 97),(R Z2752 u125 125),Z3825⟩,⟨(R (R Z1025 u5 5) u17 17),(R u7 Z1965 7),Z3052,Z3994⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4137,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1353,(R (R (R Z2299 u41 41) u47 47) u61 61),Z3425⟩,⟨Z596,Z1576,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3670⟩,⟨Z845,Z1836,Z2819,Z3866⟩,⟨(R u6 Z1076 6),Z2011,(R u126 Z3198 126),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4047,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1130 7),Z2150,(R (R Z3258 u123 123) u125 125)⟩,⟨Z474,Z1449,(R u48 Z2333 48),Z3515⟩,⟨(R u6 Z653 6),(R u50 Z1696 50),Z2682,Z3741⟩,⟨Z933,Z1886,Z2849,Z3927⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4085,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1202,Z2201,Z3327⟩,⟨Z519,Z1481,Z2421,Z3577⟩,⟨(R Z709 u47 47),Z1752,(R (R Z2722 u49 49) u61 61),Z3786⟩,⟨Z994,(R u70 Z1938 70),Z2903,Z3973⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4119 u56 56),(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R u26 Z1292 26) u28 28) u58 58),Z2264,Z3378⟩,⟨Z562,(R u32 Z1540 32),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3629⟩,⟨(R u48 Z752 48),Z1806,(R (R Z2777 u56 56) u62 62),Z3837⟩,⟨(R u81 Z1037 81),(R u7 Z1977 7),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4003⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4155,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1370 u123 123),Z2304,Z3434⟩,⟨(R Z604 u5 5),(R Z1582 u96 96),(R (R Z2619 u52 52) u59 59),Z3707⟩,⟨(R u50 (R u26 Z863 26) 50),Z1841,Z2824,Z3881⟩,⟨(R u70 Z1093 70),Z2043,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4067,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1146 71),Z2161,(R u126 Z3291 126)⟩,⟨Z481,(R Z1454 u61 61),(R u48 Z2342 48),Z3545⟩,⟨(R u70 Z668 70),(R u50 Z1707 50),Z2692,Z3758⟩,⟨Z942,(R (R Z1904 u69 69) u97 97),Z2855,Z3937⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4102,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1216,Z2214,Z3335⟩,⟨(R Z525 u67 67),(R u26 Z1487 26),Z2427,Z3591⟩,⟨(R u71 Z723 71),Z1768,Z2729,Z3805⟩,⟨Z1000,(R u70 Z1946 70),Z2909,Z3981⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4126,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1334,(R Z2271 u112 112),Z3385⟩,⟨Z574,Z1547,(R u50 Z2560 50),Z3644⟩,⟨(R u81 (R u65 Z826 65) 81),(R (R Z1824 u44 44) u52 52),(R u126 Z2787 126),Z3854⟩,⟨Z1045,(R u71 Z1994 71),Z3096,(R Z4007 u56 56)⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4161,(R u26 Z424 26),(R u26 Z424 26)⟩,(R Z1374 u123 123),Z2311,Z3443⟩,⟨Z622,(R u32 Z1589 32),Z2630,Z3713⟩,⟨Z903,Z1848,Z2835,Z3885⟩,⟨(R u70 Z1100 70),(R Z2062 u112 112),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4029⟩⟩⟩,⟨⟨⟨⟨Z163,(R Z4073 u56 56),Z163,Z163⟩,(R u71 Z1153 71),(R Z2168 u122 122),(R (R Z3315 u96 96) u112 112)⟩,⟨Z493,Z1460,Z2362,Z3564⟩,⟨(R u70 Z677 70),(R (R (R Z1742 u66 66) u97 97) u114 114),(R Z2696 u114 114),Z3763⟩,⟨Z963,(R u6 Z1915 6),Z2886,Z3949⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4108,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1229 57),(R Z2222 u123 123),Z3351⟩,⟨Z529,(R u126 Z1517 126),(R Z2432 u112 112),Z3613⟩,⟨(R u71 Z730 71),Z1780,(R Z2747 u125 125),Z3816⟩,⟨Z1004,(R u70 Z1951 70),(R u121 Z2942 121),Z3988⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4131,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1345 u28 28) u59 59),Z2276,Z3410⟩,⟨Z578,Z1571,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3654⟩,⟨(R u81 (R u65 Z834 65) 81),Z1830,(R Z2802 u114 114),Z3861⟩,⟨(R u6 Z1060 6),(R u71 Z2002 71),(R (R Z3100 u122 122) u123 123),Z4013⟩⟩,⟨⟨Z434,Z1421,(R Z2323 u125 125),Z3500⟩,⟨Z633,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2642 u123 123),Z3719⟩,⟨(R Z919 u17 17),Z1852,Z2839,Z3903⟩,⟨Z1110,(R u121 Z2102 121),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4043,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1122 7),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3246⟩,⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z1428,Z2329,Z3510⟩,⟨(R u6 Z648 6),(R u1 Z1653 1),Z2679,Z3735⟩,⟨(R u81 Z928 81),(R Z1874 u5 5),Z2845,Z3917⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4080,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1174 32),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3321⟩,⟨Z506,(R Z1478 u125 125),(R Z2377 u112 112),Z3572⟩,⟨(R u7 Z697 7),Z1748,Z2704,Z3782⟩,⟨Z986,(R u6 Z1924 6),Z2896,Z3967⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4114,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u26 Z1274 26),Z2258,Z3373⟩,⟨Z556,(R u32 Z1537 32),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3618⟩,⟨(R u48 Z746 48),Z1799,Z2753,Z3830⟩,⟨Z1032,(R u7 Z1968 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3995⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4139,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1354,(R (R Z2300 u47 47) u61 61),Z3427⟩,⟨Z599,Z1578,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3689⟩,⟨(R u26 Z856 26),Z1837,Z2820,Z3868⟩,⟨(R u6 Z1077 6),(R u48 Z2016 48),(R u126 Z3199 126),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4063,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1139 71),Z2152,(R (R Z3259 u123 123) u125 125)⟩,⟨Z477,(R Z1450 u61 61),Z2334,Z3517⟩,⟨(R u70 Z661 70),Z1698,Z2683,Z3742⟩,⟨(R u81 Z935 81),Z1892,Z2850,Z3929⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4086 u56 56),(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1210 u96 96),Z2203,Z3328⟩,⟨(R (R Z521 u67 67) u73 73),(R u32 (R u26 Z1482 26) 32),Z2422,Z3578⟩,⟨(R u71 Z714 71),Z1754,(R (R Z2725 u49 49) u61 61),Z3787⟩,⟨Z996,(R u70 Z1940 70),Z2906,Z3977⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4120,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R u26 Z1293 26) u28 28) u58 58),Z2265,Z3380⟩,⟨Z563,(R u32 Z1541 32),(R u121 Z2525 121),Z3632⟩,⟨(R u48 (R u32 Z755 32) 48),Z1812,(R u126 Z2781 126),Z3839⟩,⟨Z1039,(R u71 Z1988 71),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4004⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4157,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1371 u123 123),Z2306,Z3437⟩,⟨Z609,(R Z1583 u96 96),Z2623,Z3708⟩,⟨(R u81 Z872 81),Z1843,(R Z2829 u56 56),Z3882⟩,⟨(R u70 Z1095 70),Z2049,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4026⟩⟩⟩,⟨⟨⟨⟨Z141,Z4068,Z141,Z141⟩,(R u71 Z1148 71),(R Z2164 u122 122),(R u126 Z3292 126)⟩,⟨Z484,Z1456,(R Z2354 u62 62),Z3547⟩,⟨(R u70 Z670 70),(R u50 Z1710 50),Z2693,Z3759⟩,⟨Z951,Z1905,Z2856,Z3940⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4103,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 (R u26 Z1220 26) 57),(R Z2217 u123 123),Z3337⟩,⟨(R (R Z526 u67 67) u73 73),(R u32 (R u26 Z1492 26) 32),(R Z2429 u112 112),Z3593⟩,⟨(R u71 Z726 71),Z1769,Z2738,Z3806⟩,⟨Z1001,(R u70 Z1947 70),Z2910,Z3982⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4127,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1336,(R Z2272 u112 112),Z3386⟩,⟨Z575,Z1549,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3645⟩,⟨(R u81 (R u65 Z828 65) 81),(R (R Z1825 u44 44) u52 52),(R u126 Z2788 126),Z3858⟩,⟨(R u81 Z1048 81),(R u71 Z1997 71),Z3097,(R Z4008 u56 56)⟩⟩,⟨⟨⟨Z425,(R Z4162 u56 56),Z425,Z425⟩,Z1409,Z2315,Z3445⟩,⟨(R (R Z627 u69 69) u73 73),(R u32 Z1590 32),Z2632,Z3715⟩,⟨Z905,Z1849,Z2836,Z3886⟩,⟨(R u70 Z1102 70),(R Z2063 u112 112),Z3211,Z4031⟩⟩⟩,⟨⟨⟨⟨Z164,Z4074,Z164,Z164⟩,(R u71 Z1155 71),(R Z2169 u122 122),Z3317⟩,⟨Z495,Z1462,(R u126 Z2363 126),Z3566⟩,⟨(R u70 Z679 70),(R (R (R Z1743 u66 66) u97 97) u114 114),(R Z2697 u114 114),Z3775⟩,⟨(R (R Z973 u28 28) u52 52),(R u6 Z1918 6),Z2887,Z3951⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R Z4109 u56 56),(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u57 Z1232 57),Z2251,Z3352⟩,⟨(R (R Z550 u28 28) u44 44),(R (R Z1528 u90 90) u96 96),(R Z2433 u112 112),Z3614⟩,⟨(R u71 Z732 71),Z1789,(R Z2748 u125 125),Z3817⟩,⟨Z1008,Z1952,(R u121 Z2943 121),Z3991⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4134,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1346 u28 28) u59 59),Z2285,Z3413⟩,⟨Z579,Z1572,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3656⟩,⟨(R u81 (R u65 Z835 65) 81),Z1833,Z2806,Z3862⟩,⟨(R u6 Z1069 6),(R u71 Z2003 71),(R (R Z3101 u122 122) u123 123),Z4014⟩⟩,⟨⟨(R u26 Z437 26),(R (R Z1422 u90 90) u96 96),(R Z2325 u125 125),Z3501⟩,⟨(R u6 Z635 6),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2644 u123 123),Z3721⟩,⟨Z923,Z1860,Z2840,Z3905⟩,⟨(R u7 Z1113 7),(R (R Z2112 u73 73) u97 97),(R (R (R Z3235 u47 47) u61 61) u64 64),Z4037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
