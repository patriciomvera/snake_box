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
private def s2108301 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12685107357) (lf 9372026984762365821102) (lf 139650460008506)) (node (lf 118208171548823) (lf 120410416455883) (lf 3449251) (lf 118208171548823)) (node (lf 1318945) (lf 122610110881991) (lf 3375445) (lf 1318945)) (node (lf 4228259887) (lf 23623073872) (lf 1966087) (lf 4228259887))) (node (node (lf 9887797121271134814212) (lf 140200551866551) (lf 2039929) (lf 15705227350)) (node (lf 7969714099905612644488) (lf 15906513101) (lf 3490067) (lf 7969714099905612644488)) (node (lf 1368103) (lf 1117012018962530504) (lf 3375457) (lf 1368103)) (node (lf 11215841098488869093392) (lf 132506789404841) (lf 1884177) (lf 11215841098488869093392))) (node (node (lf 1187857) (lf 5704851525) (lf 17248788669) (lf 16644964472)) (node (lf 119857371906203) (lf 14966972619) (lf 3424553) (lf 119857371906203)) (node (lf 1333091880732491784) (lf 999920078253801626) (lf 3506553) (lf 1333091880732491784)) (node (lf 855785096552530070) (lf 130857723322538) (lf 15436283928) (lf 855785096552530070))) (node (node (lf 1946361877) (lf 1477224663142154308) (lf 140754602934462) (lf 1946361877)) (node (lf 14832607389) (lf 14698586323) (lf 3359035) (lf 14832607389)) (node (lf 15772115115) (lf 14832804045) (lf 14362001413) (lf 15772115115)) (node (lf 103916399648939) (lf 140203907735787) (lf 116560447045686) (lf 103916399648939)))) (node (node (node (lf 565253) (lf 4228341807) (lf 141303419363561) (lf 16107765832)) (node (lf 117658348617879) (lf 128656686547147) (lf 3383707) (lf 117658348617879)) (node (lf 270361) (lf 972895731106496662) (lf 3490133) (lf 270361)) (node (lf 7449600047) (lf 565285) (lf 11274616849) (lf 7449600047))) (node (node (lf 1679517) (lf 140200551833759) (lf 3080313) (lf 15436824666)) (node (lf 7969822190145161560200) (lf 8707854109071898132676) (lf 3211543) (lf 7969822190145161560200)) (node (lf 15503532199) (lf 190221686366282) (lf 3514795) (lf 15503532199)) (node (lf 1499315) (lf 136905372803273) (lf 1966225) (lf 1499315))) (node (node (lf 663569) (lf 14228717765) (lf 15839494332) (lf 663569)) (node (lf 2214830101) (lf 16040845519) (lf 3375413) (lf 2214830101)) (node (lf 8560118005452542083208) (lf 6241869909) (lf 3416479) (lf 8560118005452542083208)) (node (lf 136901614297257) (lf 1941613) (lf 139648178307096) (lf 136901614297257))) (node (node (lf 117108525703317) (lf 110514274869385) (lf 141304358969585) (lf 117108525703317)) (node (lf 4228128799) (lf 186923151433796) (lf 3375425) (lf 4228128799)) (node (lf 11879686315) (lf 140202699612375) (lf 16643981317) (lf 11879686315)) (node (lf 855787295844221098) (lf 132507192058063) (lf 15704965174) (lf 855787295844221098)))) (node (node (node (lf 581639) (lf 8523341879) (lf 9445818464107210014928) (lf 119860995244116)) (node (lf 18143619768341) (lf 7315497035) (lf 3195149) (lf 18143619768341)) (node (lf 1466535) (lf 119311441764505) (lf 3424599) (lf 1466535)) (node (lf 12819226795) (lf 128108608413863) (lf 12483436602) (lf 12819226795))) (node (node (lf 9961593105864873607174) (lf 1144019321196232862) (lf 136904835801273) (lf 139652607492186)) (node (lf 50031738707987) (lf 7449747535) (lf 3408153) (lf 50031738707987)) (node (lf 12282355879) (lf 122610379350227) (lf 3309935) (lf 12282355879)) (node (lf 20669825044) (lf 1117024664621465800) (lf 17046839422) (lf 20669825044))) (node (node (lf 1712273) (lf 1468216364308684806) (lf 25636626494) (lf 1712273)) (node (lf 6241624093) (lf 5436448841) (lf 3506485) (lf 6241624093)) (node (lf 163830319906859) (lf 6241820749) (lf 3441023) (lf 163830319906859)) (node (lf 136351858360472) (lf 15906726093) (lf 117659019165736) (lf 136351858360472))) (node (node (lf 47830433718291) (lf 128107668906181) (lf 3187075) (lf 47830433718291)) (node (lf 12819112095) (lf 990910679573217428) (lf 3547567) (lf 12819112095)) (node (lf 12685025453) (lf 140202699579599) (lf 11274616839) (lf 12685025453)) (node (lf 1548349) (lf 140203773485287) (lf 109963645616186) (lf 1548349)))) (node (node (node (lf 110512261243017) (lf 69823216705583) (lf 9445818464106941382832) (lf 136353669906516)) (node (lf 119307280507017) (lf 13758980293) (lf 3244303) (lf 119307280507017)) (node (lf 3020234789) (lf 136903762026697) (lf 3391835) (lf 3020234789)) (node (lf 16040583343) (lf 1071984270166769830) (lf 14362001425) (lf 16040583343))) (node (node (lf 1433759) (lf 175926021685280) (lf 136904768684216) (lf 17047535742)) (node (lf 120407194837147) (lf 14027448519) (lf 3195163) (lf 120407194837147)) (node (lf 1384489) (lf 122610245066907) (lf 3408249) (lf 1384489)) (node (lf 170428463505430) (lf 1117024664621220008) (lf 109961363914776) (lf 170428463505430))) (node (node (lf 1234000593027235859) (lf 127008023109831) (lf 141304358756543) (lf 1234000593027235859)) (node (lf 14832345243) (lf 941365585509941392) (lf 3424567) (lf 14832345243)) (node (lf 129205167038635) (lf 14832853205) (lf 10200743941) (lf 129205167038635)) (node (lf 1414164371881811994) (lf 1080994218401956012) (lf 16107503656) (lf 1414164371881811994))) (node (node (lf 47832447049751) (lf 8560262142083443769480) (lf 3252619) (lf 47832447049751)) (node (lf 12819095703) (lf 22951944262) (lf 3244363) (lf 12819095703)) (node (lf 15906349229) (lf 1144036915530088606) (lf 14227767303) (lf 15906349229)) (node (lf 4094124061) (lf 140203773485231) (lf 15436562490) (lf 4094124061))))) (node (node (node (node (lf 73733) (lf 103916332482716) (lf 9372026984762097385646) (lf 119860189937736)) (node (lf 118209782161559) (lf 129207314784459) (lf 3482023) (lf 118209782161559)) (node (lf 270367) (lf 122609976533143) (lf 3391829) (lf 270367)) (node (lf 7449485359) (lf 193520221159456) (lf 16643981319) (lf 7449485359))) (node (node (lf 1286289) (lf 140200551866543) (lf 3080313) (lf 16107880534)) (node (lf 7969822190145161576596) (lf 14832738501) (lf 3178773) (lf 7969822190145161576596)) (node (lf 1324083581899038726) (lf 977398781112287384) (lf 3408225) (lf 1324083581899038726)) (node (lf 797232803100295312) (lf 136904835915977) (lf 1884305) (lf 797232803100295312))) (node (node (lf 139273) (lf 5704884293) (lf 17181802716) (lf 17047617662)) (node (lf 119859250954395) (lf 16040714443) (lf 3457321) (lf 119859250954395)) (node (lf 101716168319113) (lf 990912328639266970) (lf 3539321) (lf 101716168319113)) (node (lf 828762948696850582) (lf 1071986469458493610) (lf 15704719384) (lf 828762948696850582))) (node (node (lf 5704458261) (lf 1477220814650114056) (lf 140203706269886) (lf 5704458261)) (node (lf 8117414157133615939732) (lf 14698602707) (lf 3391803) (lf 8117414157133615939732)) (node (lf 1417261) (lf 14832803997) (lf 14630469637) (lf 1417261)) (node (lf 103916399648923) (lf 132507192090831) (lf 117659958689846) (lf 103916399648923)))) (node (node (node (lf 73735) (lf 4228341791) (lf 141303419347177) (lf 136352864600136)) (node (lf 117659959230615) (lf 1679437) (lf 3178761) (lf 117659959230615)) (node (lf 88521290514576) (lf 999917328870719638) (lf 3539285) (lf 88521290514576)) (node (lf 12819243183) (lf 195720318058532) (lf 11275477032) (lf 12819243183))) (node (node (lf 1679533) (lf 860289795624386718) (lf 3080313) (lf 15705260122)) (node (lf 1269787) (lf 1695823) (lf 3227927) (lf 1269787)) (node (lf 100617059377319) (lf 1558296054712582170) (lf 3424613) (lf 100617059377319)) (node (lf 1532083) (lf 136905372803241) (lf 16643981329) (lf 1532083))) (node (node (lf 1187977) (lf 14228750533) (lf 2089087) (lf 1187977)) (node (lf 6241394717) (lf 8781650092566125297862) (lf 3391797) (lf 6241394717)) (node (lf 8560118009301034123400) (lf 6241869901) (lf 3359103) (lf 8560118009301034123400)) (node (lf 136901614297241) (lf 16175177963) (lf 100066832859176) (lf 136901614297241))) (node (node (lf 10470228117) (lf 119311039013063) (lf 17249018097) (lf 10470228117)) (node (lf 2080595991) (lf 186923151433748) (lf 3408193) (lf 2080595991)) (node (lf 12684992683) (lf 122610245099679) (lf 17046683653) (lf 12684992683)) (node (lf 855787295844221082) (lf 132507192058031) (lf 16107618358) (lf 855787295844221082)))) (node (node (node (lf 1122313) (lf 8523341871) (lf 9445818464107210014896) (lf 15436775508)) (node (lf 1261025489527685140) (lf 6241787981) (lf 3244301) (lf 1261025489527685140)) (node (lf 1466539) (lf 136903762043081) (lf 3490135) (lf 1466539)) (node (lf 16040452267) (lf 130857454854342) (lf 13422960712) (lf 16040452267))) (node (node (lf 1302673) (lf 1144019320927797406) (lf 140754200363224) (lf 1917158)) (node (lf 10404224882845128286226) (lf 5302214727) (lf 3490073) (lf 10404224882845128286226)) (node (lf 15503581351) (lf 122610379350219) (lf 3482023) (lf 15503581351)) (node (lf 169328817504276) (lf 1117024664621465768) (lf 92369177608216) (lf 169328817504276))) (node (node (lf 1543675923) (lf 118211393167559) (lf 210015244632126) (lf 1543675923)) (node (lf 10805813403) (lf 12396576851988690042896) (lf 3522869) (lf 10805813403)) (node (lf 129204361732267) (lf 6241820701) (lf 3506559) (lf 129204361732267)) (node (lf 1531963) (lf 15906726061) (lf 119858042454056) (lf 1531963))) (node (node (lf 47830836387863) (lf 119311039013001) (lf 3195139) (lf 47830836387863)) (node (lf 10671579287) (lf 972894631594852500) (lf 3211591) (lf 10671579287)) (node (lf 15906250925) (lf 140202699579551) (lf 12214255623) (lf 15906250925)) (node (lf 499771) (lf 131407411994831) (lf 116560715481146) (lf 499771)))) (node (node (node (lf 92369178460297) (lf 69823216705567) (lf 9445818463007429755056) (lf 139652204838996)) (node (lf 119307280490633) (lf 14832738507) (lf 3260687) (lf 119307280490633)) (node (lf 335909) (lf 119311307448473) (lf 3440987) (lf 335909)) (node (lf 1450033) (lf 130857387475110) (lf 14362484822) (lf 1450033))) (node (node (lf 1695903) (lf 175925887369248) (lf 1153058409375531192) (lf 1966314)) (node (lf 120409073885339) (lf 14966989007) (lf 3244315) (lf 120409073885339)) (node (lf 26940786663461) (lf 120410684874907) (lf 3424633) (lf 26940786663461)) (node (lf 170427993604118) (lf 131407546245323) (lf 116558433779736) (lf 170427993604118))) (node (node (lf 1220629) (lf 117661570236615) (lf 140203773386943) (lf 1220629)) (node (lf 12684894365) (lf 1080978823360118928) (lf 3473719) (lf 12684894365)) (node (lf 12550791339) (lf 121510733455517) (lf 11274616837) (lf 12550791339)) (node (lf 1414164371814563866) (lf 1957999) (lf 136350717116456) (lf 1414164371814563866))) (node (node (lf 84022336846697872777953286) (lf 8560262142083443753096) (lf 3260675) (lf 84022336846697872777953286)) (node (lf 14966579351) (lf 22951944214) (lf 3260747) (lf 14966579351)) (node (lf 8707709976289488486564) (lf 1144036915530023070) (lf 14362001415) (lf 8707709976289488486564)) (node (lf 499757) (lf 140203773452495) (lf 15704997946) (lf 499757))))) (node (node (node (node (lf 172037) (lf 1564735) (lf 132507192107241) (lf 15436677192)) (node (lf 118209782210711) (lf 129207314800843) (lf 3514795) (lf 118209782210711)) (node (lf 2214830105) (lf 999917878962176198) (lf 3424597) (lf 2214830105)) (node (lf 4228243495) (lf 23623073824) (lf 17046683655) (lf 4228243495))) (node (node (lf 1679505) (lf 140200551866527) (lf 3080313) (lf 136353804124246)) (node (lf 7969822186296669536392) (lf 15906480325) (lf 3195157) (lf 7969822186296669536392)) (node (lf 1324087980348203014) (lf 1117012018962432152) (lf 3440993) (lf 1324087980348203014)) (node (lf 1080961229026328720) (lf 136904835915945) (lf 1917073) (lf 1080961229026328720))) (node (node (lf 270353) (lf 117111747322053) (lf 17181802684) (lf 139654620758136)) (node (lf 2214830107) (lf 14966972615) (lf 3260715) (lf 2214830107)) (node (lf 128105521160357) (lf 999919527894007962) (lf 3187075) (lf 128105521160357)) (node (lf 855784546461073558) (lf 129758144315562) (lf 16107372568) (lf 855784546461073558))) (node (node (lf 5704491029) (lf 1477224663142137864) (lf 17249067257) (lf 5704491029)) (node (lf 2214846491) (lf 119861130461395) (lf 3440955) (lf 2214846491)) (node (lf 3020251173) (lf 995415378645057692) (lf 1884165) (lf 3020251173)) (node (lf 103916399583387) (lf 132507192090799) (lf 119858981978166) (lf 103916399583387)))) (node (node (node (lf 188423) (lf 8523341883) (lf 132507057856721) (lf 139651399532616)) (node (lf 117659959279767) (lf 5436448843) (lf 3211529) (lf 117659959279767)) (node (lf 1466533) (lf 119311441764553) (lf 3359063) (lf 1466533)) (node (lf 16040468655) (lf 131407277777095) (lf 12215001142) (lf 16040468655))) (node (node (lf 112161730035856) (lf 1144019321196298414) (lf 141303956185305) (lf 16107913306)) (node (lf 50031738724379) (lf 5436465227) (lf 3277079) (lf 50031738724379)) (node (lf 127005338443943) (lf 190221686366234) (lf 3457381) (lf 127005338443943)) (node (lf 20670021668) (lf 132506789159081) (lf 16644186232) (lf 20670021668))) (node (node (lf 1319057) (lf 1630279) (lf 25636626542) (lf 1319057)) (node (lf 4093878293) (lf 1712209) (lf 3424565) (lf 4093878293)) (node (lf 8560118009301034107016) (lf 6241869853) (lf 3383707) (lf 8560118009301034107016)) (node (lf 136901614182553) (lf 132507057873101) (lf 102265856147496) (lf 136901614182553))) (node (node (lf 14228357269) (lf 128107668906183) (lf 141304291852528) (lf 14228357269)) (node (lf 4228112411) (lf 186922681532436) (lf 3440961) (lf 4228112411)) (node (lf 15906218155) (lf 140202699612367) (lf 1187847) (lf 15906218155)) (node (lf 846779546229620890) (lf 140203907735759) (lf 136351656640566) (lf 846779546229620890)))) (node (node (node (lf 40134926082057) (lf 8523341855) (lf 8892402629997261095088) (lf 15705210964)) (node (lf 1261025489527685128) (lf 6241755205) (lf 3162383) (lf 1261025489527685128)) (node (lf 97867944738980) (lf 119311441666201) (lf 3539287) (lf 97867944738980)) (node (lf 12819226791) (lf 130857454854310) (lf 14227767313) (lf 12819226791))) (node (node (lf 1433745) (lf 4228259873) (lf 140754200363192) (lf 1966310)) (node (lf 10404368998033204142098) (lf 7449731147) (lf 3522841) (lf 10404368998033204142098)) (node (lf 15503646887) (lf 121510733439179) (lf 3252619) (lf 15503646887)) (node (lf 1499191) (lf 1080992019110232232) (lf 100065759117336) (lf 1499191))) (node (node (lf 1812111379) (lf 127007486189767) (lf 141304358887647) (lf 1812111379)) (node (lf 10537361557) (lf 132505178595529) (lf 3359031) (lf 10537361557)) (node (lf 12550774955) (lf 12839352759550854397980) (lf 3539327) (lf 12550774955)) (node (lf 11584834534455803985946) (lf 16175177933) (lf 15436415016) (lf 11584834534455803985946))) (node (node (lf 47832447000599) (lf 8560262142083443769540) (lf 3219847) (lf 47832447000599)) (node (lf 12819095707) (lf 990909030104334484) (lf 3227975) (lf 12819095707)) (node (lf 12684992677) (lf 1144036915530088654) (lf 12482723847) (lf 12684992677)) (node (lf 4094124077) (lf 131407411994799) (lf 117660227125306) (lf 4094124077)))) (node (node (node (lf 109962438246537) (lf 105015911309487) (lf 1728691) (lf 119861129461846)) (node (lf 119309428007061) (lf 15906480331) (lf 3293455) (lf 119309428007061)) (node (lf 368677) (lf 136903762026649) (lf 3178845) (lf 368677)) (node (lf 3288719401) (lf 136905372803303) (lf 14630469649) (lf 3288719401))) (node (node (lf 1695919) (lf 1613893) (lf 17248919773) (lf 16644915320)) (node (lf 120409073901723) (lf 16040730831) (lf 3277083) (lf 120409073901723)) (node (lf 1333091880732508196) (lf 999920078253867210) (lf 3449251) (lf 1333091880732508196)) (node (lf 105015642742935) (lf 131407411765419) (lf 117657945423896) (lf 105015642742935))) (node (node (lf 1677893651) (lf 126457663258823) (lf 140754603065566) (lf 1677893651)) (node (lf 12684861589) (lf 1080978823360086160) (lf 3506487) (lf 12684861589)) (node (lf 15772016811) (lf 14832853197) (lf 12482723845) (lf 15772016811)) (node (lf 105016045559979) (lf 201218077605934) (lf 139649252048936) (lf 105016045559979))) (node (node (lf 84023517438318590189256710) (lf 1663051) (lf 3350935) (lf 84023517438318590189256710)) (node (lf 14966841503) (lf 188022327394326) (lf 3178833) (lf 14966841503)) (node (lf 3288719403) (lf 1144036915261587614) (lf 14630469639) (lf 3288719403)) (node (lf 499741) (lf 140203773452463) (lf 16107651130) (lf 499741))))) (node (node (node (node (lf 303109) (lf 4228341815) (lf 132507192107185) (lf 15705112648)) (node (lf 100066162573463) (lf 119860593524939) (lf 3547567) (lf 100066162573463)) (node (lf 270365) (lf 999917878962176150) (lf 3473749) (lf 270365)) (node (lf 7449468967) (lf 23622975520) (lf 10201735192) (lf 7449468967))) (node (node (lf 1417373) (lf 140200551833775) (lf 3080313) (lf 139652339056726)) (node (lf 7969822190145161576584) (lf 15906611405) (lf 3277077) (lf 7969822190145161576584)) (node (lf 12282306727) (lf 1794139) (lf 3490145) (lf 12282306727)) (node (lf 12550856883) (lf 128108608430249) (lf 1966097) (lf 12550856883))) (node (node (lf 401425) (lf 13691846853) (lf 17181671612) (lf 401425)) (node (lf 1946378261) (lf 16040714439) (lf 3260721) (lf 1946378261)) (node (lf 8560081976655523119240) (lf 1810525) (lf 3219847) (lf 8560081976655523119240)) (node (lf 101717107875993) (lf 130857655943338) (lf 136349643374616) (lf 101717107875993))) (node (node (lf 83418980732527781374738436) (lf 128106595147973) (lf 17249067249) (lf 83418980732527781374738436)) (node (lf 2214846487) (lf 1744981) (lf 3522875) (lf 2214846487)) (node (lf 3288703013) (lf 122610245099727) (lf 1966085) (lf 3288703013)) (node (lf 105015911211163) (lf 140203907735783) (lf 15436529718) (lf 105015911211163)))) (node (node (node (lf 319495) (lf 4228309023) (lf 141303419314385) (lf 117661971955796)) (node (lf 1253401) (lf 5167996997) (lf 3178765) (lf 1253401)) (node (lf 1400999) (lf 136903762043093) (lf 3408215) (lf 1400999)) (node (lf 11745452199) (lf 131407277777063) (lf 12482723857) (lf 11745452199))) (node (node (lf 647215) (lf 1144019321196298398) (lf 141303956185273) (lf 136354072559706)) (node (lf 50031738740763) (lf 5436465223) (lf 3375385) (lf 50031738740763)) (node (lf 127005875314855) (lf 190221619118106) (lf 3285391) (lf 127005875314855)) (node (lf 20670021652) (lf 136904835670185) (lf 17046683665) (lf 20670021652))) (node (node (lf 1450129) (lf 47834058006599) (lf 210015244632126) (lf 1450129)) (node (lf 6241361941) (lf 5436465225) (lf 3473717) (lf 6241361941)) (node (lf 1400875) (lf 51133398294605) (lf 3408255) (lf 1400875)) (node (lf 101717040758936) (lf 132507057873069) (lf 116559507521576) (lf 101717040758936))) (node (node (lf 1237015) (lf 119310502125705) (lf 3162371) (lf 1237015)) (node (lf 4228112407) (lf 990910679573217476) (lf 3522881) (lf 4228112407)) (node (lf 11879686309) (lf 140202699612319) (lf 10200743943) (lf 11879686309)) (node (lf 855786745484361882) (lf 140203907735727) (lf 139650191573046) (lf 855786745484361882)))) (node (node (node (lf 79791760605864921497911300) (lf 69823216705591) (lf 9445818464107209818288) (lf 16107864148)) (node (lf 1261025489527668744) (lf 14027432139) (lf 3211535) (lf 1261025489527668744)) (node (lf 1351717) (lf 136903762043033) (lf 3359067) (lf 1351717)) (node (lf 16040452263) (lf 127558852591782) (lf 14228267092) (lf 16040452263))) (node (node (lf 1695889) (lf 175926021685296) (lf 140754200232120) (lf 16644882552)) (node (lf 102815008792731) (lf 7449731143) (lf 3162395) (lf 102815008792731)) (node (lf 127005875364007) (lf 121510733439131) (lf 3375481) (lf 127005875364007)) (node (lf 170428463505446) (lf 1117020816129196200) (lf 102264782405656) (lf 170428463505446))) (node (node (lf 1812127763) (lf 127008023060679) (lf 141304358887615) (lf 1812127763)) (node (lf 12684861595) (lf 132505178579145) (lf 3408183) (lf 12684861595)) (node (lf 15772000427) (lf 121510733455565) (lf 1187845) (lf 15772000427)) (node (lf 1414164371881812010) (lf 16175177901) (lf 15704850472) (lf 1414164371881812010))) (node (node (lf 47832446984211) (lf 8560226109437932765320) (lf 3227907) (lf 47832446984211)) (node (lf 14966579355) (lf 1761367) (lf 3457353) (lf 14966579355)) (node (lf 15906218149) (lf 1004422578034032798) (lf 13422362631) (lf 15906218149)) (node (lf 4094124077) (lf 140203773485263) (lf 119859250413626) (lf 4094124077)))) (node (node (node (lf 630829) (lf 105015911309471) (lf 1720498) (lf 15436791894)) (node (lf 6789122479188201341064) (lf 14832771277) (lf 3326223) (lf 6789122479188201341064)) (node (lf 11544101029) (lf 136903761928345) (lf 3318163) (lf 11544101029)) (node (lf 3288703017) (lf 132506789404873) (lf 14630920282) (lf 3288703017))) (node (node (lf 113261375897744) (lf 5167980613) (lf 17248919741) (lf 17047568510)) (node (lf 102265185861787) (lf 13893198023) (lf 3211559) (lf 102265185861787)) (node (lf 1333088032240467976) (lf 999920078253867162) (lf 3473785) (lf 1333088032240467976)) (node (lf 855785096552530086) (lf 130857723322570) (lf 119856968712216) (lf 855785096552530086))) (node (node (lf 5704425491) (lf 1646665) (lf 140754603065534) (lf 5704425491)) (node (lf 14832345237) (lf 14430150867) (lf 3522871) (lf 14832345237)) (node (lf 129205167055019) (lf 14832853149) (lf 14227767301) (lf 129205167055019)) (node (lf 105016045559963) (lf 132507192090855) (lf 102266795671606) (lf 105016045559963))) (node (node (lf 84023517546408279781031942) (lf 181424653697099) (lf 3416479) (lf 84023517546408279781031942)) (node (lf 8191210140627843104918) (lf 188022327394326) (lf 3342673) (lf 8191210140627843104918)) (node (lf 3288719399) (lf 6241787937) (lf 1884167) (lf 3288719399)) (node (lf 12685107373) (lf 8855513644349823500462) (lf 136351925076026) (lf 12685107373))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe5a323c0830611 0x125c01846498252 0x11cc2a384968c97 0xc1224bc0010062) (w 0xdb419e464d84ae 0xf44016464f850a 0x151427e465187a6 0x122429b84228ca7)) (q (w 0x195e17c86558a1a 0x1352329c6530929 0x196e29b86598a9a 0x842378545091d) (w 0x232fc0010cbb 0x11d4248446f88de 0xa7401644918042 0x19861e083c702f2))) (q (q (w 0xb2331c2010ca1 0x47432e466586ba 0x1224280465d8002 0xdbc1b6803e8ccf) (w 0x19ae333850c8cd3 0x14b2336c0750371 0xdcc231452d8906 0x152429c466f844a)) (q (w 0x19ce233845c8ce3 0x88c01f467587da 0x78c19f4677844a 0xa7422141e3883a) (w 0x19ee234845c8cf3 0xe5a33ec199007d 0xf1a33fc129074a 0xb1c01f468182c2)))) (q (q (q (w 0xb1c33e468387fa 0x8e404881b88cfb 0x132427484d9035e 0x152c2a884890902) (w 0xb7c18783068123 0x11d4239800089d3 0x11d614d867888e7 0x12f4262c52f0989)) (q (w 0x19c633884ca8cf3 0xc3418446858852 0x14d427a468785be 0x1a2629e855089eb) (w 0x95c343468b8a22 0x1c00281b08d1b 0x1a4624484e08d1f 0x152a349c3690615))) (q (q (w 0x1a5e29b86958a9a 0x140a34cc52d099d 0x14a4268469b8a92 0x6c434fc5090d3b) (w 0x1a8e24285088d43 0x14e42a484cb0361 0x1a5c21346a58852 0x11fc29c84268d4f)) (q (w 0x121c26946a98a06 0x1aae1b5830a89a7 0x26004800505d9 0xd12356c3e708bd) (w 0x130a357c367050a 0x152c22844838906 0xadc22644c38912 0x1a5c22846b185f2))))) (q (q (q (q (w 0x1322359c4270d2f 0xe742b346b58986 0x132c34746b78aca 0x12e235cc4b108fe) (w 0x84422844b98a8e 0x1af610881b68d77 0x1400186b9012d 0x14ec21246b98212)) (q (w 0x1b0627686bf8902 0x14ea25bc545096d 0xea421946c38902 0x1a26344844e8d8b) (w 0xb2363c5290965 0x1a9c22646c987ae 0x132e2a484ca8d97 0x12cc2428541084d))) (q (q (w 0xac6158844c8967 0x132c27546cd870e 0x1b461ce84328d9f 0x1492333c6670a95) (w 0x65401f44818902 0x1b5634a85208da7 0x117236bc2570725 0x1b6e1b886d987f6)) (q (w 0x1b222afc0090abd 0x14f426046c987aa 0x1b7609a81c48983 0x148a132c37f04c9) (w 0x159a1bfc5030a92 0x11f424f46df88d6 0x14352447d8062 0xe742b2449f800e)))) (q (q (q (w 0x199e33384508d4b 0x1442370c54d0a19 0x1b7c2b445118a7a 0x130e10684c28dbf) (w 0x1adc219831d0abd 0x6c426884850a12 0x1ae42ac8007000a 0xe522afc5690dbe)) (q (w 0x84422745698242 0x2434d85388d6f 0x85c22846df884e 0x1b96126839a8dc7) (w 0x157a373c1350385 0xfa41c9449f893e 0x13de29984f687d3 0xe4a299c3db0899))) (q (q (w 0xb5420c46e984aa 0xd7c33242d587da 0xcf41af80be8ccb 0x5404b46eb868a) (w 0x1bbe1f584188ddb 0xfa2378c2a30495 0x11d414343e984b2 0x1bd609983948de7)) (q (w 0xf7c31e46f787d6 0xd8c36446f98c6e 0xcfa37dc447088a 0xa6412546fd85c2) (w 0x127428f85308dff 0x1aba380c03107ba 0x18c0d746af85c6 0x11be238846e8e07)))))) (q (q (q (q (q (w 0x161c238c06305d5 0x123c0104705863e 0x18c0848092891f 0x1c260f981ac8e0f) (w 0x424385c1f30471 0x83c03c81b88e1b 0x1c3e0b38236841f 0x18603081050125)) (q (w 0x1362082c1090475 0x844344c1b70d12 0x13542a684ae8e23 0x1c4e10381b889ab) (w 0x121c277471580ea 0x13be34281b2890f 0x8e238bc4670885 0x119c22247198212))) (q (q (w 0x1c7610684508e37 0xe6a38fc135072d 0x93413b4721826a 0x1c9637084c88e47) (w 0x1052393c3470885 0x904174472987b6 0xf841e584168e57 0x6ba396c051009e)) (q (w 0x143417d47258e4a 0x140403a872f8912 0x195632a82fa8e63 0x302399c07505f5) (w 0xbaa39ac0330046 0x7cc2c847378d52 0x1cee37085368e73 0x94011833106c9)))) (q (q (q (w 0x1cf6019808c8663 0x1cf40e5806d0151 0x1cf6026804b0046 0x1cfe2cd806f0ca9) (w 0x42423f84b10125 0x161c03182eb0a06 0x1bc39f85ad0e7a 0xe12258c597068e)) (q (w 0x140c23f85230212 0x6c239ec06305d6 0x1214268873f8236 0x16c2c582eb0a12) (w 0x1cf42c380a1039a 0x1d062cb804d0096 0x143424485210709 0x1d0e03a810905f6))) (q (q (w 0x10dc25883470e81 0x1d04232837c8e83 0x14ea3a0c0370066 0x42421383850902) (w 0x28402d87368903 0x13402584810b0e 0x1d042d684b1068e 0xcc420f44b18b2e)) (q (w 0x144c29484dc8663 0x1cc639887048a77 0x6bc2c681a70e71 0x121428684d10e66) (w 0x18c28085090912 0x166c2c383230e0a 0xe5c2d144858b2e 0xc7c01b811104b6))))) (q (q (q (q (w 0xc8a242c431090a 0x23404f85870e62 0x12140d4806d0b1a 0x13402580330046) (w 0x12162cb859b068e 0x81c382c1f303b1 0x11e425d80b50b1a 0x1e4032800108ee)) (q (w 0x140c17d82eb00a6 0x122423f84e10a1a 0x15b42ab85370a72 0x6a42c884270b1a) (w 0xc9c2cd83470356 0x16b4019803706ee 0x12c419884850b2e 0x12242a586ba80f3))) (q (q (w 0x154c35182e88663 0x121629e84d888f3 0x11fe23f85030e55 0x13c235839d0831) (w 0x10f420a448980a2 0x12c6028804f0832 0x11ac26cc6cb0b59 0x13c25883db0836)) (q (w 0xefa258c3cb00a2 0x138625883cb0812 0xf2c20b83df0b45 0x1694270804f00a2) (w 0x16c41b283330b52 0xd92270c0250046 0x8c03c84e106d2 0x1cb42d24079804a)))) (q (q (q (w 0x16a4281c46709c3 0x152e08d81ac8a1b 0xdc019835906f5 0x72c053407980f2) (w 0x1cb6026804b0106 0x6ba03cc50d00f1 0xb7c326450d80b6 0x149e29485268c9b)) (q (w 0x169236ac6d50709 0xc2398c48907be 0x11fc29c44998932 0x14ec0dc447f8846) (w 0x1ce603a87330422 0x15240a784e303ad 0x1aa635482e88e83 0x1426284869d035d))) (q (q (w 0x6fa34ec2df0609 0xf9c22e4745840a 0xfc422e474788ce 0x1d2e0d4841e8e93) (w 0x193226fc4f109bd 0x14f4295430d861a 0x19360d3841e8a57 0x1d223a6c39d0b51)) (q (w 0x14f4282474f88ca 0x16c425885a88a0b 0x1e43a785a50e9a 0x117203cc5a30b4a) (w 0x14bc25644b188ca 0x1d36018807b0936 0x13ce128847309e5 0x12523a7c0dd0d91))))))) (q (q (q (q (q (q (w 0xf8431944958a8a 0xdcc230454587ce 0x138233bc03f0cee 0xa7c22144e188d2) (w 0xbc2206c40d05b2 0x18ca3a8c2df061e 0x8ac0c584170796 0x1d56113803e8ea7)) (q (w 0xe741d4840d0ea6 0x117c22e837106e6 0x73a206c46909c2 0xf5416c47538eaa) (w 0x8ac0c584130832 0xc5c18987530392 0xdcc20684350866 0x11a422e845f06e2))) (q (q (w 0x5c410143d589c2 0x1d4e06b80be881b 0x1b121eac54507a9 0x1cac2f845458626) (w 0xdc401f46c58be6 0xdc433a475786e6 0xfbc111845e8eb3 0x11a427083d50cee)) (q (w 0x81c0db43d58eb2 0x19de15082d889c3 0x1d66014802b0405 0x1d6e1c382af05f1) (w 0x50e0a2814304f5 0x9ee1b183610059 0xbfe211873b05fd 0x8b611780390459)))) (q (q (q (w 0x8be07c80fd09d1 0x5e406b84750059 0xd6422386fd067a 0x9c1ec475d85c2) (w 0x85c0ec475f8052 0x1d8e09781be8ec3 0x7bc0f480d70cc1 0x1d9e171841e8ecb)) (q (w 0x7a23b4c36908c5 0x194c018476b82c2 0xfc4231465385a6 0x1dbe03a85ba8edb) (w 0x1dc6088810f03d1 0x10ea3b9c0d500d9 0x6da21dc3af063e 0xc20c0c18102fe))) (q (q (w 0x5640f44495892a 0xf341e7802c8eeb 0xf3e29e84cc879b 0x133614283f3077d) (w 0xaf620982bd0835 0x14f616482bb0831 0x1d8a3bbc2590735 0xa641444779834e)) (q (w 0x136026810a8ef7 0x68a085c04f0349 0x14416d41a3809e 0xb6602882d8834b) (w 0x1cb216dc05105b9 0x14433b42dd862e 0xe00180168cef 0x94200bc04905a5))))) (q (q (q (q (w 0x3c09242518022 0x48e0078122824b 0x1fa03dc00d00f5 0x14033407f801a) (w 0x68602381a080cf 0x1b7203ec00d00f9 0x73421d42d38352 0x11de23b80008877)) (q (w 0x82000c47b0001 0x126c01840218926 0xc624e803088f7 0x144a02cc4a100b1) (w 0x14a402c44938a52 0x126e27884b480b3 0x145a24ec4f109cd 0x152427144a18a9a))) (q (q (w 0x138e2a48518896b 0x12aa252c5470949 0x14d423b44ab8a6a 0x131e29784c688ef) (w 0x2273c52f09f5 0x14bc23d40018a5e 0xc628f803088f7 0xe021800b0005)) (q (w 0x5b61df816d078d 0x2fa278c3a30871 0x37c17744fb8052 0x12c00e40df85e6) (w 0xde401d8374803b 0xde635d85de86eb 0xde2289c0f7017d 0xf341df43798e3a)))) (q (q (q (w 0x5841e683c08a2f 0x147e099839a8a33 0x64e0c981970229 0xf0a294c1610ec9) (w 0x7cc2a5415382a6 0x109c26185368a5f 0x15415684968987 0xbac19683290702)) (q (w 0x150434d84e30a4e 0x86421183490a72 0x156c2c484510436 0x12e432542198ae2) (w 0x2cc15681890437 0x1ad429744b981d6 0x7dc32f4535841a 0xcb402a80c70a8f))) (q (q (w 0x138c12182eb035a 0x14e4354869b0996 0x18c408d84230692 0x16bc2ee86010c36) (w 0x1526322856b0b0a 0x17c25c454d8986 0xbec228838100ca 0x149c175832d0652)) (q (w 0x1a6c27186e10d2a 0x1b2c29c85370a82 0x17dc2fa83490846 0x15342f985750b1e) (w 0x14d42ff44b98a92 0x12e62a484b90bb6 0x153631083f10c3d 0x197a25cc4610971)))))) (q (q (q (q (q (w 0x17c0fb80110092 0x6b417c838100ca 0x132c370852705d6 0x14dc2a082430d36) (w 0x109c36f86a90a72 0x11dc27c46b58236 0x1b7612182e889f3 0x11bc24786df86a2)) (q (w 0x6b4032805f03ee 0x7de34d84cb0362 0x174a393c3c90e4d 0x7da396c6310a6a) (w 0x1d962bd85990ac2 0x13ca3bec5350c4d 0x14ba3bfc0110566 0x17c27947818996))) (q (q (w 0x4417482eb0482 0x2c4146854689e7 0xcb419481ad015a 0x140428584a109a6) (w 0xabc008811b09e6 0xbe41c0855f0092 0xd243c0850f0a46 0x151e393838a851b)) (q (w 0x1c9e210828d0ef9 0x7da3bec54f0e39 0x1df434d82e90712 0x16242ad85710692) (w 0xe2639687270bba 0x9fc11f82910715 0x173a148c2b30efe 0x1df630d87278a6a)))) (q (q (q (w 0x72c21a43898712 0x15c06280b28f07 0x90c00b478581ce 0x141436282e904be) (w 0x12f43c2832d0a36 0x62423e847b09fe 0x114422682af01ce 0xbe417d8381070a)) (q (w 0x15d428785230a9e 0x17cc2fb83490b1e 0x11ee23b84ba81cf 0xbec075847d8166) (w 0x62410d80b289ff 0x11341c280e9056a 0x1b842a9852108a2 0x19402f84ff0926))) (q (q (w 0x138c175832d0652 0x17d41a480e70d36 0x15742ba858f0bee 0x11841c485f30c02) (w 0xacc27943898972 0x2417c83490652 0x153c282851109c6 0xa342ee42b38aa2)) (q (w 0x1cb421082b308a2 0x46c3b2854e8567 0xacc31385d108a2 0x17c27f42b38efa) (w 0x1444175832d00ca 0x39c2a8869b09c6 0x17dc2fa834908a2 0x17cc300855d0aea))))) (q (q (q (q (w 0x12e6212862e81cf 0x1dfa279c4250c49 0xca417480530482 0x138c004834905d6) (w 0x146c21286188a37 0x12e427982f905f6 0x153c28285110d86 0xacc2a484510aa2)) (q (w 0xfc42eb40e781ce 0xa3425882b38baa 0xfc431544f38842 0x13ce27984b10c52) (w 0x13ce279854d0961 0x146e30983f10c29 0xa32279c4f30962 0x1172146c3490d6a))) (q (q (w 0x14e2146c28d0566 0x7de08d842703ee 0x15f42ce85d30c5e 0x7da146c28d0ac6) (w 0x17442b085990af6 0x1172146c28d0c4a 0xa36279828d0a36 0x17ea159c59f007d)) (q (w 0x13ce25885f907e2 0x13fe27184ff0659 0x1b84175806500be 0x109c29c85370d36) (w 0x17d41a484f30bfe 0x17cc2ae85750bee 0xe2410280e7051a 0x110c1e5864281cf)))) (q (q (q (w 0xd1c29a828d8c7e 0x12402283868713 0x146e1d1843289e7 0xcb22a4c2070bdd) (w 0x192c250847300ae 0xabc29782090992 0x3bc27983890702 0xbe417d80110abe)) (q (w 0x1e04210850f0a46 0x111c0f881ac855f 0x46c2288551079e 0xe261a3828d851a) (w 0x157c05884f90521 0xbe419683290022 0x153c295851109c6 0x9f41e242918aa2))) (q (q (w 0x1114250816b0652 0x9ec29786510992 0x1e414884510c7e 0x46c210828d06c6) (w 0x6ba03cc2af0712 0xa3623784a300ce 0x76438c80ad0162 0x15541e784b5090e)) (q (w 0x7cc22885510a9e 0x15c42ad82e7041a 0x197a03cc0790bba 0x72c21b42918162) (w 0x1cb21c4c31d055f 0x14d42e8407980f2 0x176a03cc0790c4e 0x13e629a84c38986)))))))) (q (q (q (q (q (q (q (w 0x15f62ee86850a5d 0x1e42ccc4f90c8a 0x1e61ba81d301ce 0x19a073c2c704b5) (w 0x121c2aa44a38946 0xbaa2cec4510e32 0x12b22cfc0630692 0x3841b246b58002)) (q (w 0x46608c81ac8d8b 0xe02396c0830381 0xd2e1a582d185a2 0xc1a3b2c1f3035d) (w 0xb7c188877d8106 0x190c36886388eff 0x15f4322830f0f03 0xc3c219457d80f2))) (q (q (w 0x54426284a68f0b 0x172c0b3818100ce 0x72c11b81ad035e 0x59e2d981f3086e) (w 0xc440b384270bb5 0x1c6405680b10b66 0x12d424381d903ae 0x15541e784850d86)) (q (w 0x7cc22885510a9e 0xb9c03c85d3041a 0x59e2be85350afa 0x1f40e581b90b95) (w 0x11cc18b84a9086e 0x1c6405880af0b66 0x121425a848703b2 0x11442a8854f0aaa)))) (q (q (q (w 0x156c17b820d03e6 0x862057c5d30ae2 0x174c05785db0d4e 0xd2439540af8b9e) (w 0x8661a882d08303 0x11c2168c3cf0a5d 0x1242253c0630d42 0x2ba262c35306a2)) (q (w 0x2be0b380790a6a 0x17242adc3170f01 0xd242ee811b094e 0x7dc322457d8c36) (w 0x177430d86310afa 0x2bc2b585850b5e 0x155203cc16700f2 0xd3c36e40af893a))) (q (q (w 0xc64152824682cf 0xb841ac82f105ea 0x11d42898342869f 0x1d741a780dd005a) (w 0x111c221817905c2 0x8c101434f86b2 0x111c221817903a6 0xb043bd402386b2)) (q (w 0x74c011834e88eb 0x127632884448047 0x186a011c0230e4d 0x74c01185b1069e) (w 0xf3c2a5402380f2 0xd6422381f10aa2 0xe2e08d838a8afb 0x16ce08d86850359))))) (q (q (q (q (w 0x1c9c261857d0e39 0x111c0f885b28987 0x177430d864506b2 0x8e03c80230986) (w 0x15405a817d0435 0x7640eb81af046e 0x15441e7820d03e6 0x1554243854f096a)) (q (w 0x130e03281ae8437 0x41c1c241f983f2 0x131c0d0457d86a6 0xbc02a80b5097a) (w 0x86c11b81d9035e 0x153c25a820d03e6 0xf3c0fc8555090e 0x40c11c402f8aa2))) (q (q (w 0x47401741f983e6 0x162419381ad03f2 0xf3c0f9820d0ae2 0x11442aa84870aa2) (w 0x55c1e0402f841a 0x176e36781ae8437 0x146a350c0630e32 0x19e40a846cf863e)) (q (w 0xc4c28d4151816a 0xbe29a802e8a37 0x16342c382dd0b35 0x19e6158838085bb) (w 0x1cda36ec6c309c9 0x61c09e472780be 0x11c0a041838306 0x15ac0fb40438086)))) (q (q (q (w 0xaba023c5af0b0a 0x15143214187862e 0x134436386ed0c1a 0x17240318109035e) (w 0x7cc10385ef030e 0x9042a3872a83ef 0x133c268852d0d46 0xbaa157c1f3035a)) (q (w 0x46c15745478a12 0x72c21b831f0c1a 0x191410385ef055f 0x123a3aec5dd008e) (w 0xd4c1a88495033e 0x13ac175875b020a 0x132c37086a30a4e 0x4240d784c909a2))) (q (q (w 0x18c0f982090416 0x7dc313875d0b92 0x19142d785850ad6 0x2d2082c5dd008e) (w 0x8e403b80c508f6 0x13ac0dc81d903f2 0x132426586590d22 0xabc2f7852f03e6)) (q (w 0x15ac193855b0c4e 0x177402386450b0a 0x7cc3504047820a 0x41402385c9018b) (w 0x8e0118079005e 0x90439582650dd9 0x133c27b8063002a 0xbe26886c70d46)))))) (q (q (q (q (q (w 0x1b5a023c4c508e1 0x9041314079873e 0x67e02f82ea820b 0xbea0fbc05705f5) (w 0x109c2c1420980a6 0x3ac02b80b484c7 0xf02132c761016b 0xadc13042af829e)) (q (w 0xade06a806a84c3 0x4fa1a8c27d077d 0x2c007813f8236 0x16be09b839a8ab7) (w 0xa4e1c382930709 0xd0a350c0f70685 0x48437246a3856e 0x1bb6271832e8dcb))) (q (q (w 0x75a3adc0ad0659 0x834386475d829e 0x1e062aa84870ec3 0xbaa1a6c34d0eb5) (w 0xcf23adc35300ca 0xadc37e46a18d42 0x99c12347878ea2 0x1e063c0871c8f13)) (q (w 0xb4616884ed0ec1 0x1762278c31f09e1 0x14d401184f908d6 0xb841ac82f089f3) (w 0x1e3618882f08f17 0x8c2cc846b0c85 0xadc17a402389f2 0x91a3c7c33f0b33)))) (q (q (q (w 0x3417e47918532 0x46c02147938022 0x1a7e34f82ec8087 0x6ba3cac1790405) (w 0x972338c4270ce2 0xe52184c309058a 0x1740d7479787be 0x6e40c281ba8f33)) (q (w 0x1e7607980868f37 0x1e7e1b883fb08c5 0x7ba3d0c3cf0359 0xb23d1c1eb02d6) (w 0x110c0ff8201054a 0xa961a78359088e 0x11c23d2c2c10685 0x96a3d3c7330cd6))) (q (q (w 0xfc422f47a98746 0x18c39287328f57 0x1eb60e684368e4b 0x1a7c0d847af862e) (w 0xe1a34fc11b0482 0x84433343878a4e 0x46c01781b08ccf 0x1b063608238805f)) (q (w 0xf023d8c6a706f1 0x7ec0d6415f82be 0x7f411c47b3823a 0xc5418347b5820e) (w 0x34406682ea8f6f 0x32c06482ea81a3 0x7e2064c0d10472 0x2ac0f540cb8416))))) (q (q (q (q (w 0x346228832d040a 0xd640fcc2e105e9 0xbe031802e8417 0x1426031850908e1) (w 0x18c049872f095d 0xe9421c44af8212 0x1c2e103870a8e5f 0x130a127c24f05f1)) (q (w 0x66411944c383fa 0x124624884a88f73 0x1b023ddc3490709 0x6b2360c1fd020e) (w 0x462387c1fb0e1e 0x14ec17e411983f6 0x6140bf82368f7b 0x61609081c482ff))) (q (q (w 0x1efe231840908c1 0x11423e0c18b0215 0xdb423140e981d2 0x119c23047c387ee) (w 0x1f1e28882fa8f8b 0x1f260fd811d0365 0x57a3e5c46708bd 0x1d4049415f87ea)) (q (w 0x1976121865c8f9b 0x1aa3e7c3f10735 0x37403547d18636 0x123400147d385ea) (w 0x4243e48097008e 0x139c25e404780c6 0xdfc175409784fe 0x1bf213fc0650afa)))) (q (q (q (w 0x21a1bfc2e10f4a 0xc34346848d81f6 0xe840968394861b 0x110c10086c889cf) (w 0x624329468d888e 0x114433c838101da 0x149c1218241065a 0x1b2c35484e30d2a)) (q (w 0x108c29c85370a82 0xa9c070802c81db 0xb7c18782ee8ca7 0x1e960b083c48d97) (w 0xeac3eac1c90869 0x1f6612686568faf 0x12e028804b04f2 0x168c025839f0b51))) (q (q (w 0x155c03b84728097 0x14c0d842798ada 0x4bc2c584770236 0x93413c858d0736) (w 0x93c17c864b0932 0x132c2b680410aae 0x11340c483db01de 0x164c32a86e108a2)) (q (w 0x14dc34a804b0a72 0x1b52025c5a30846 0xf2c20a42798212 0x1ac2027c051009e) (w 0x7ba028c6e10d2a 0x6da20ac233021e 0x3bc17d45578242 0xa1c34040ef88a2))))))) (q (q (q (q (q (q (w 0x9601b802505c2 0x110a358c6b70b19 0x1a9c35846b78796 0x1aec2c646a78b5a) (w 0x1ac632c81b68b1b 0xf6c244c4890b51 0x154436184250b5a 0x16a22c6c5a30b1a)) (q (w 0x1f1c2a847318e62 0x168c39886a68f8f 0x8c2c8458d8b1a 0x1cc42d646a7834e) (w 0x113c2a886c3084a 0xacc3dd8596889f 0xcc01b82e305be 0x113c2d14035806a))) (q (q (w 0x7140e58088806f 0x1cd40f7810f037e 0x107c0d3803305c2 0x1932019c58d034e) (w 0x163401982b385be 0xb7408480348067 0x47c08a40358b36 0x162c031873e85bb)) (q (w 0x7040e581c90b0e 0x149c01a82fb00de 0x15442a983cf0a22 0xcc2cb841f089a) (w 0x16340d38205036a 0x136401b820d0b22 0xd602785a48067 0x16442d28025083d)))) (q (q (q (w 0x108c29b86950e3a 0x1a9c190803307b6 0x112c01a83a1073e 0xbdc2c6803307b6) (w 0x962d485ad0096 0x60a01ac21508a1 0xde1d0858b0236 0x16a2025c1610781)) (q (w 0x1e601983db00f2 0x90438082cf04c1 0x15b402080790b26 0xcc211853f09ee) (w 0xacc2cb4041842a 0x163410685910082 0x1144012859b0b5a 0x16b421185370d2a))) (q (q (w 0x169401b804e804b 0x14fc24180250b52 0x16b401983db0846 0x12fc09240258b46) (w 0x9424485a2806f 0x10ca012c03307b6 0xce18c83a308ca 0x1502020c473097d)) (q (w 0x16c2027c42b070e 0x6b2012c0250a06 0x942d440798996 0x4961718692804b) (w 0x46c1c586990359 0x50600a81408307 0xfa10ac0250da5 0xace3748261804a))))) (q (q (q (q (w 0x139a167c2bf04b9 0x112c27c438787d6 0x1e003865c87d7 0x113e01280d50059) (w 0xfe0128373007d 0x52a0cbc19704c1 0x3e433e40198032 0x19b426a80928913)) (q (w 0x24e03a80630212 0x117225fc19907fd 0xf1a26cc37107ee 0x4ac0df44e7829e) (w 0x140e07c822a89f3 0xa222b6c11b0b99 0xad438045878536 0x114422683290312))) (q (q (w 0x5ea15ac6950942 0xfb422e417b829e 0x3f407a833e8b17 0x164607980be8b1b) (w 0x118a076c34901d9 0xafc143459387fa 0x129625284a88b2f 0x1642254c3570685)) (q (w 0xd14092833d01b2 0xe522c8c2c305c6 0x940e183970912 0x199414183408913) (w 0x8040ff81df005a 0x19441e0459b804a 0x3f43aa45a3804a 0x9422f845d0db6)))) (q (q (q (w 0x9d418f801a8b4b 0x6e01283a304ee 0x1d5a13ac2110c85 0x943344277804a) (w 0xd6c1ab802c8b53 0xf2c1e14357804a 0x16b6012866286b7 0x19822d8c0250ca1)) (q (w 0x940164651804a 0x1976012867c805b 0x1992330c0250d05 0x943644663804a) (w 0x19a601286fa8ccb 0xf3233ec0250e9d 0x9413d43cd804a 0x145e012851684f7))) (q (q (w 0x1462294c0250a51 0x941a74519804a 0x1276012849c869f 0x1a32152c0250549) (w 0x943294683804a 0x7fc0aa81e8804b 0x306060802d01ea 0xfec23182c50735)) (q (w 0x1a3623386828ca7 0x9ea349c2df0c45 0x119c346866903fe 0x1882349c6930d1b) (w 0x113410283db0a52 0xb7c313841d08a2 0x1a4c21385370d2a 0x8040ff802c8d27)))))) (q (q (q (q (q (w 0x14dc35885e28d33 0x8341f58425024e 0x1b740eb46a78242 0x117a358c20d084a) (w 0x4a430f46c987fa 0x1c22369c5b30ba2 0x1a4c2fa81170d0a 0xe9c12d468585be)) (q (w 0x153432987cf072a 0x75c102861f0c42 0x16cc35f85d109ca 0x7cc3698115029e) (w 0xb7c34985f5083a 0x53c08a44e58d0a 0x189c0f986a70d62 0x1a4c2fa841d09ca))) (q (q (w 0x982272c68505be 0x39c1cb415d82ba 0x7fc3ba40e7872a 0x1746187869c8a9b) (w 0xcf405d82830059 0x1a4e17086fd0d0b 0x1cda342c685067d 0x4bc0e1469d8692)) (q (w 0x44408681468d4f 0xfec1fe8260821b 0xae615c825a8d63 0x52c0a4816f0215) (w 0x9841fd87768293 0x5cc0d1416f826a 0x9820b9c4190822 0xca21fac3f507e6)))) (q (q (q (w 0x7405046bf84fa 0x21435846d3838e 0x1b761a4873c8d63 0x37e17980df00d5) (w 0x5ba374c3ef0f95 0xb4a37dc2270452 0x1bec23186b18d62 0xdcc1fe816e8df7)) (q (w 0x89c130416f8df6 0x16960b785a48e03 0x4dc0e283030a3d 0x115401f81378352) (w 0xdc61b885a508b2 0x2b414845a58df6 0x9640408260815b 0x19c2148c305060e))) (q (q (w 0xd0a37dc2f500b6 0x1cc6170837f0ef6 0x1cd607c80f303dd 0x112239bc2010059) (w 0x1cfe1a081df83be 0x1cfc14086990891 0x11b4221474f86da 0xdfa3a7c74f0eab)) (q (w 0xe8c31a475783be 0x1d5c3a787758492 0x1e941cf86328e9f 0x1d5c3a786ff0492) (w 0x1d5e1b683408e9f 0x1bfc01480bf0462 0x1d3c01e803b0496 0x17f406285c48eef))))) (q (q (q (q (w 0x17e438685c08f77 0x1f6e088841e8f97 0x9c417847dd8736 0x3543f0c2470fbf) (w 0xcf41bf8281017e 0xb843a7803b06da 0x35405f47778eee 0xec01e82308fc7)) (q (w 0x1c02118c74f0eee 0x3d41a047018452 0x1164221474f81fa 0xdf222cc0bf0682) (w 0xd0422c834305c6 0x1bfc3a78029017e 0xf0222cc2310496 0x19023bbc1990322))) (q (q (w 0x11442a886c30846 0x1b0e1cf83a30c7e 0x88c36187a50c65 0x1e9439f80fd04c2) (w 0x8c410286ff0492 0x894130445988b2 0x56c08a46c38446 0x1f8c01487e08e7f)) (q (w 0x11641708731017e 0x1bf23f0c7770072 0x9823f2c0fd01ea 0x8c422c87e50fc2) (w 0x1f9e0d5841e8fc3 0x1f8422c81df0e61 0x11643f282610eee 0x99c12441df8462)))) (q (q (q (w 0x116627d824a8463 0x9c43f0c759048d 0xf411547e98f16 0x17d439985b68fd7) (w 0x156635c85588fdb 0x17fa35cc3eb0be9 0xc5c3ce47ef83b2 0xefa3cec30b060a)) (q (w 0x1f8c3ef47f18332 0xb8419e833f0f22 0x1fce37881de8fbf 0x73a3fac39b0c65) (w 0xd643f947f78142 0x1cf42e441df83be 0x8c30047f38c36 0xccc22d83be8ff3))) (q (q (w 0x1fee1d6824688b7 0x1ff615183590495 0x1dea27dc4fb0685 0x1ffe19e87df0076) (w 0xcf2400c20d0bf5 0x200e3c882470546 0x1ffe19e87ff0dfd 0x91c402c7590891)) (q (w 0x3dc3f148078ffa 0x202e398878b1013 0xd0c406c0290a25 0x9c4405824b0dfe) (w 0x201e3fe87ff100e 0x92a405c80108a1 0x203e17086f1100a 0xf7c1df4807900e))))))))) (q (q (q (q (q (q (q (q (w 0xd0a408c791076e 0xb2404c33d1012 0xf12409c0b90436 0x5741e0481582ae) (w 0x2be05781d6902f 0x177a40cc6ff077d 0x86c101481b8422 0x102440c878b01ba)) (q (w 0x9c43fe86b70892 0x75210dc8071022 0x1fea403c539096a 0x86e3fe821b100a) (w 0xe6a3fdc2c30ef5 0x222096c3fd025a 0x4ac0df81c5038e 0x1a840ae412b84c2))) (q (q (w 0x133437886ff078a 0xf04087839a82bb 0xc16182836b07ea 0x1f3c1e0818f04c1) (w 0x13343d5836f08aa 0x203425443f58eda 0x5743c882471006 0x1b8c2fe44a9874e)) (q (w 0xff428f46e38bd6 0x11643f48448900b 0xdb43bd83431012 0x1d5222cc7fd0ffe) (w 0x116622c87fd0436 0x13ee12586ff09f5 0x99c18283f506f9 0x12a41dc87df04e2)))) (q (q (q (w 0x86c0ef84cd02ba 0x13ea0aec4590ffa 0x115440b43058ffa 0x1f7c3f1846d06fe) (w 0x9c4182878b0886 0x1ff410d815d0762 0x1fb42ef415d88b2 0xfd43388636860b)) (q (w 0x11240f8878903be 0x16c01d877b0506 0x1bfc3c882710f16 0x11b43fe815d0d42) (w 0x5763fe821b0886 0x57210dc51f04c1 0x81c2f0415d901e 0xdfe10385ea84e3))) (q (q (w 0x7120c9c41d0325 0xb21d8c41d0262 0xef40ab83410172 0x118c3fd834082af) (w 0x11560798340877b 0x115222cc0f30615 0x8342fc445581f6 0x13ee17186aa8953)) (q (w 0x17ea2a4c5490c01 0xfac2fe46a187d6 0x1fa610685f08d57 0x17523f6c2070bcd) (w 0x1bc422147fb8a5e 0x1bc60ae8465069e 0x1cc43bd803b0fc5 0x2223ffc2e11012))))) (q (q (q (q (w 0x8c2fc408988aa 0x91c1d783a308ab 0x1bc43fe84490eb2 0xdbc130415d82ba) (w 0x1cfe39f82608de3 0x56c1de87570de1 0x8442f646f183ca 0x2f41b783bc9013)) (q (w 0x20360b081ee877b 0x45419c838f08c5 0x1bc620e86f103de 0x1bc43b886530e7d) (w 0x179a1dec41d077a 0x9d42f546538422 0x77c1fa83bc8de3 0x47c11886ff02ba))) (q (q (w 0x92c0158249074e 0x9241cf875505c2 0x1bfc3d2863305c2 0x1dd20efc15d05c2) (w 0xb840ef82490752 0xb14164839a83bf 0x77c3f3815c8463 0x77e05e81ee82bb)) (q (w 0x6ac0b0824b84c2 0x6fc0a28114877b 0x6ac4064145824e 0x1bfe0f283c487eb) (w 0x17a239fc1ab0ed5 0xb2420b47558d76 0x1bc422842bb8576 0x4b609683b8882f)))) (q (q (q (w 0x170a1dcc11b0b9d 0x181c2eb8615005e 0x1bc61c585d68c0f 0x188c2f587250b89) (w 0x72c04447258c2e 0x5763fe815c8113 0xcde20e83370f45 0xc2a3b5c20d0a91)) (q (w 0x10740f742cf859e 0x87c10e82608eeb 0x162e1b6858a843f 0x19123d1c3570df9) (w 0xd5c2cc48099012 0x9b418345998f46 0x198c342426d8616 0x2ec0ac802c8617))) (q (q (w 0x5a0acc1eb03d2 0x153439b401789fa 0xd7415444fd82b2 0x15361e5828305ae) (w 0x17e427e81a70ca5 0x1a5422882050046 0x5742a684230a6e 0x153631983b70796)) (q (w 0x14a21abc3570d25 0x153431b45298356 0x1a1625484508a9b 0x1a4e21185370d2a) (w 0x1c1239bc2e105dd 0x1f8a3d1c33f0156 0x1024227881303fe 0x112422181f90506)))))) (q (q (q (q (q (w 0xb841ac86fd067a 0x8da227c3cb02ba 0x11fc309480d83e6 0xf0223fc3470c0a) (w 0xf2c22181610812 0x108c29b86950d0a 0x153422783ad08fe 0x11341ed816c875b)) (q (w 0xccc21185370d2a 0x784224444f8cc6 0x103c22141e18782 0x78427e82830552) (w 0x113422883db040a 0x14dc34a83cb02ba 0xeb422786930846 0x54a0f0c6330c6e))) (q (q (w 0x7e20a9c3cd07ca 0x199433e80d70e62 0xd6433486b70886 0xf360c881ea875b) (w 0x18e2207c1ab03d9 0x58408a41e183c2 0xd5e0b68356822b 0xbba0f0c1e10c69)) (q (w 0x1a64222444f8636 0x16b4223447f86ba 0x19f62d8835f0a9b 0x1172003c05f000d) (w 0x1fc4130469386d2 0x1fc419987168fe3 0x162c22e845f06de 0x1fc60f083e108ce)))) (q (q (q (w 0x7e2407c3e108b9 0xf2c3f848118fc6 0x205e11185288fe3 0x1f32136c26d059d) (w 0x9b41a248198212 0x9b61b480f901ea 0x20761f7822708bd 0x1efc1f7826d04c1)) (q (w 0xb8c1b486930b16 0x1174202871684db 0x1c5e3f88632880b 0x203a3dfc3ef08bd) (w 0xccc35b47f188ce 0xd5a407c19106b6 0x204437e4357850a 0x7e407a87e29023))) (q (q (w 0x1f7c408481f8dfa 0x3c407c80a68fbf 0x164616385909043 0x208e1dd80b90681) (w 0x2e414185b11025 0xd6419f87df067a 0x1b0432f481385c2 0x163c2f986df033e)) (q (w 0x1b0634d855d0aea 0x45c0eb819b02f5 0x45e38481f3101a 0x10f422081630d82) (w 0x12d426583470cc6 0x193c130417b840a 0x118c113822902f6 0x121c29c881308ba))))) (q (q (q (q (w 0x5ee0f084230a86 0x118c2208205022d 0x1fb42fc46c188ba 0x198c1e986c0901b) (w 0x5ec2fc880d0f46 0x121c29c84b50996 0x5ee0f084230a86 0x5b6331833502d9)) (q (w 0x2ac19d84e703a9 0x19c4080805b01c6 0x14e425a81f30472 0x38e2118543090e) (w 0x11241e081f10eb9 0x16c421f80e28203 0x12d410285f90202 0x118c0b684230a72))) (q (q (w 0x38e0f0817b08ba 0x121c2fe880d022d 0x14e42a184cb096a 0x1c5c220874b084a) (w 0x1182080c66307a6 0x3940a8416d8e02 0x31c11b823902fa 0x75c072c67100aa)) (q (w 0x5b42fc880d03b2 0x14e42a184b5090e 0x40424e842303e2 0x78407183f7064e) (w 0x406331816306be 0x12d42fc880d03b1 0x7c40d484250a72 0x2ac1dd841f0892)))) (q (q (q (w 0x38c080833f067a 0xcd41e988148203 0x55c0a241518cc6 0x112422b875904c2) (w 0x5161fc83f70886 0x35c0958457088d 0x16c41dd83410172 0x39205cc3f7028a)) (q (w 0x75c0d681d902ca 0x132c19381f1101a 0x150c2438539096a 0x208c2d840e58846) (w 0x2e413080e50892 0xb8c0a8841d0bf2 0x38c1fb83f90202 0x2e638b83b303c2))) (q (q (w 0x1faa071c22708c5 0x1d7c22440e58076 0x17d440c85b68203 0x1c1c2e2412b8bbe) (w 0x108c2a086c70c2e 0x2e605c8632828b 0x170a0abc3591021 0xa220b2c6210cda)) (q (w 0x1c1c2db416d8586 0x194003417b8be6 0x2e438b8640800f 0x5f633a82608173) (w 0x75630b85090b89 0x11540f0c3ab0c69 0x3142dc42398172 0x172219ac5f10fd2))))))) (q (q (q (q (q (q (w 0xece30685dd005e 0x27e21b809f0645 0x1b404f84310fed 0x1c04115850301e2) (w 0x19d400e840506be 0x11840cc83a907aa 0x2e411c84b108ca 0x8e63dd86168457)) (q (w 0x7cc0ea43bb840a 0x8ac31a41d58bfa 0x16f20f0c0b903c2 0x8ae2fa860f018a) (w 0x3540ae85b10ffd 0x10b417886fd05de 0x784170834f06b2 0x1cf42db40b98172))) (q (q (w 0x10e206ac0230be6 0x78618b815d839a 0xd121a7c22904c1 0x98407a80f9059e) (w 0x1812167c2e30626 0x10162ea85c1005e 0x10d222bc0e508c5 0x12b403d44e7839a)) (q (w 0x8f400987228a07 0x124c174809505fa 0x135c26e869b0d8e 0x4e08480750e2a) (w 0x11842c583ef059d 0x1dbc307407588ba 0xb3e06285b4847b 0x24c2ef45098bc2)))) (q (q (q (w 0x18ca049c5f50b6e 0xb622c5c6350fe2 0x5c415ec41b057a 0xd7c3318665088a) (w 0x5443ed45f186ba 0x10cc0e78273028e 0x5c420d8175086a 0xf2c22286630be2)) (q (w 0x10ca0a3c46b0d6e 0x1adc2f88147063e 0x1e0c06a414788d6 0x1adc1a381470fae) (w 0x162c05c846b0c66 0x182401785d88173 0x83411c40d58b8a 0x9ce14e83d8828f))) (q (q (w 0x9cc22480d70405 0x16ec38a85e087b3 0x51c2fe458b8c1e 0x2e605c8634828f) (w 0x18da338c7610b71 0x7dc23d46c18172 0x40c1c240b5816a 0x960bc802488f7)) (q (w 0x1daa37ec3590e6d 0xfe440b472383a6 0x54e01381528e6f 0x28a3aec1d306f1) (w 0xd4c13f40a38da6 0x4de1fe813684ff 0x105a060c0c10185 0xa742cb40c38896))))) (q (q (q (q (w 0x9840c883c70eee 0x11741b982150736 0xfc434987ab0db6 0x4de113813686a7) (w 0xdce23583ab09cd 0x1efa20bc3af0fa9 0x1ccc2f744e788d2 0x11c42e446938b92)) (q (w 0xf2c22d845e8da7 0x11a431983e10d6e 0x106433b841288b7 0x106629d866c8827) (w 0x76222dc45b0c69 0x144425a82fb016a 0x1c7413f85510a9e 0x7cc22d86390952))) (q (q (w 0x184c2b2861f0bf2 0x2d636083270afe 0x18da22dc80f0dd1 0x14ec38a40b5816a) (w 0x7d4132453b8e66 0x11bc23b848f0976 0x1c5426a87cc83eb 0x1c0d642658212)) (q (w 0x8141ed8528800f 0x111225dc451089a 0xd741af86990cca 0x2d426ac46b0d06) (w 0xebc0ae40b58842 0x11fc221415d863e 0x2d605a863488ff 0x1182021c0430b11)))) (q (q (q (w 0x1d9a2c4c36f044a 0x8540e1466d8356 0x11fe33e847e8387 0xc4c33bc3af0865) (w 0x5de0bb811e8cfb 0x16d2360c175023d 0xaa434c46e98e0e 0x87427c42a98892)) (q (w 0x11c2e0421d834e 0xcfa023c5650b42 0x134227cc3450b0e 0x51c32145878a4e) (w 0xece1d9861a828f 0x114238ac3af03c1 0x11ac3eb46538ca6 0xb8c3ce83448ec3))) (q (q (w 0x1dbe26a86348ed7 0x106c208818d0345 0xf361e681ec8f3b 0x198c199815304c1) (w 0xd9c31a846b0d6e 0x2d43b780b906d6 0x35c144834282a7 0x111c22187590cca)) (q (w 0xeac22a433385c6 0x54c2a283330be2 0x2e41b3863508d6 0x1cb20a9c0b50ede) (w 0x70e04181cb0386 0x12fc32e82c30ed5 0x11fc23085890442 0x2e41b484650962)))))) (q (q (q (q (q (w 0x2e605a815306d2 0x11a413680750865 0x2d40a983690172 0x56c3ba833e80eb) (w 0x5a40b881e8816b 0x72410e40b98346 0xebc0e6801882d3 0xe5416383968033)) (q (w 0xb0c15f8392843b 0x9b612d867e8443 0x65e1cb81970725 0xb1e33183370fcd) (w 0x1de2136c26d00e9 0xf4c22443338392 0x107c18581e3066f 0x112437f834083c7))) (q (q (w 0x107427e83d10506 0x9bc0a541e383c6 0x7c4392414b8872 0x56c0c681e90032) (w 0x107409483950802 0x9b41d281e30fce 0x6616380750666 0x77a06ac0d50c2d)) (q (w 0x6361cd821b021e 0x64c19d81770551 0x9240c68401016a 0xb6c3f3841d04b6) (w 0x2d603a81e30032 0xe54099810f0495 0x7a40ff811e821f 0x43c200815b0326)))) (q (q (q (w 0x2d41d187e7083a 0xb1c00c807503c6 0x2d61f985288033 0xf6c32187110bd5) (w 0x8741c9871f0242 0x222099c0750032 0x1c8416981bf0586 0x2843924089826a)) (q (w 0xb2c1508443085a 0x804140804d00da 0xe6c3b881f10d32 0x234099867f003a) (w 0xec03a81ab0112 0x79416e41778032 0x284303419383fe 0x1340c98447085a))) (q (q (w 0xb0c1a080bb0ee6 0x19fc00e8177071e 0x6ac044808d0266 0x6401d8075016a) (w 0xbe434580c28113 0x87409a863f0c46 0x10bc05480d4811b 0x740c98447085a)) (q (w 0x1dcc04683a50722 0xec3af804d049a 0xae415f82a90682 0x2d40d582490112) (w 0x22616380750032 0xe8c15983f30c75 0x1d401e803b0112 0x178200cc66d0032))))) (q (q (q (q (w 0x135400c40898d76 0x7b405d85b08033 0x166c0a881610892 0x6ac20f863b0356) (w 0x19741ca40198032 0x7b2046c197042a 0xafc39040a982aa 0x135400c40b58586)) (q (w 0x356369861a8033 0x107419c81350829 0x8c43ed803d0076 0x147a099c01900ea) (w 0x2340cc83a304b6 0x546130815b03de 0x6320aac2f90c45 0xfd4200810f0f52))) (q (q (w 0xce40a8803901fa 0x4cc0d5841f0ece 0xe4a00cc01900ea 0x62099c2c50592) (w 0x12140dc401989aa 0xfec25841518aa2 0x5de111859282b7 0x1d40bb815b04c1)) (q (w 0xff4087415b8032 0x43e0d582610d86 0x640ad836d00ea 0x98412d8804831b) (w 0xdb40c683a30327 0x6403a815b06d2 0x56c232858882b7 0x6dc2f5415b8032)))) (q (q (q (w 0x7242448762831b 0x96c0cb4199825e 0x77e18c8676837f 0xd6422382a50fa5) (w 0xa9437e41e385c2 0x17e20f1c1e3063a 0x3d427c41e58ff6 0x7b618e87ac83d3)) (q (w 0x78a0f7c2e10b31 0x119422f41e388ca 0x9261fd84568463 0x6fa0f4c1e908c5) (w 0x1f9a125c36d06de 0xdbc0c9426d85c2 0xcf2137c36d0327 0xdfc0c642218442))) (q (q (w 0xa0623383ac831b 0xf6401d802b0511 0xa8640f84628513 0xcfc3a3828902ad) (w 0x9b4170833d0f22 0xec0f4426f84de 0x9be1ac826e83d3 0x78c12d812d032d)) (q (w 0x4b61b6836f0b52 0x63c3d5840b0781 0xfc412d87cf042a 0xdbc2d4812d0496) (w 0x207a096c26f06da 0x63e401876d06b2 0x9bc13682e1025a 0x65e1b482a0825b)))))))) (q (q (q (q (q (q (q (w 0x65c1c684590fbd 0xcf419f879104da 0xd64096836905c2 0x9841ac8220832f) (w 0xda40bb82e10cde 0xcfc05e810e842b 0xb8410a83fb06b2 0x43e096819706d2)) (q (w 0xb840f4880302ad 0x55e087812d06d2 0xc440b6802b03dd 0x1e4440880f3060e) (w 0xda4170833d067e 0xd640ab810f025a 0xd5c337826081e7 0x43e1f8836902ee))) (q (q (w 0xda408782e1031d 0x1bea079c0f3025a 0x19042fe810f83e6 0x55e0bc8272825b) (w 0x9b40f182e10259 0x1d4c0808512825b 0x111c3af879482db 0x5b439841798886)) (q (w 0xd64136836f025a 0x5b61668728825b 0x3ce14080f30c69 0x7e20c7c2e10f1d) (w 0x65e17082ef0fa2 0x7e40cb80dd0201 0x113c0c7410181e6 0xafc27c418f85c2)))) (q (q (q (w 0x4061ac8100832f 0xf6401d8027017d 0xd6419f833d0ef6 0x404136812d05c2) (w 0x1b1c087812a817f 0x171a080c4230a82 0x17fc2f6862504ca 0x9b402d874b0202)) (q (w 0xd6437e820b0636 0xda407981e305c2 0x4040c780f28203 0x99c37a410186b2) (w 0xdb41f8821b0b52 0x2fc080863506de 0x1e2410d410f81e6 0xfc432787e5011a))) (q (q (w 0x2fc17083590eda 0x43c31a80f3048a 0x6a40e240bf8202 0x2fa079c2270262) (w 0xe7c38b40bf8502 0x43e11284628203 0x64a095c1970689 0xbe2096c36d06d2)) (q (w 0x121428881b70dca 0x17fc32b85f48263 0x4b408086f6831f 0x1bba080c6330c76) (w 0x1b441cc841304d6 0x11a41ce81950316 0xfbc080807509ce 0x4061b680bf0c76))))) (q (q (q (q (w 0x1f3c2d781210319 0x1b842fe8155049a 0xfe439b85370cb2 0x1904211810106d2) (w 0xfe4233845a825b 0x18d4080812d02ab 0x1f3a096c10102aa 0xda40ca808d0f52)) (q (w 0x2fc03a836f06da 0x55423287aa82ab 0x40409680bf00ea 0x1f3c3fa41018b52) (w 0x14dc37082f9049a 0x1d1c32083fd084e 0x4b60808593032a 0x118a0aac3ef0ce5))) (q (q (w 0x4b431a418d8202 0x18d2096c10102aa 0x5de080817702aa 0x40409681550c45) (w 0x12d438285fc8327 0xcfc21180ab0a72 0x168c1af862305c6 0x4b42c982050322)) (q (w 0x55431d83f902ee 0x2fc309412d8202 0x97418a87ba8323 0x6e40378125060e) (w 0x17ac21185370cb2 0xb8c3b482050322 0xfe4071812d0326 0xf408081550c76)))) (q (q (q (w 0x55432040e382ee 0x171a071c0e30202 0xff425840c5818a 0x40405f80e300ea) (w 0x4043a3863a81c7 0x556094821c825b 0x4400682ff0af5 0x17ec10385e882ef)) (q (w 0x3417e857a8323 0x16240be41938022 0x4b4319417d88ce 0x5f60be8640825b) (w 0x9840cac2850d01 0x43e08080e3021e 0x43c1fb86c30779 0x652087c12d01c6))) (q (q (w 0x155c3e7419587ee 0x109c29b86590fb2 0x4043f885ea83c7 0x63410281e3025a) (w 0x1fc431a418d825a 0x4b40f4c10103c7 0xfc431a418d831a 0x4b408087f1031a)) (q (w 0x78c1a7876c831b 0x9820f1c10101c6 0x78c0c641ef81c6 0x1fc4311418d825a) (w 0x6360c68101025a 0x8e20f1c70d0b75 0x1b8417e806f0146 0x95419084230a6e)))))) (q (q (q (q (q (w 0x1c843f180d3049a 0x13342d8843d0eae 0x1174102803b0fe2 0x43c142846301ca) (w 0x4b40c683f70202 0x2ac40340a3817e 0x53c3ab842903e6 0x28c1e3843d0bea)) (q (w 0x118c22e8205099a 0x43c0c683f7050a 0x4b40f48101025a 0x132c00382e88147) (w 0x1fc432040078d36 0x4b408080a301a7 0x1bc05f81448147 0xd140cb84fb0102))) (q (q (w 0x1f1413080bd05c6 0x1b0c08080e30146 0x7fc361873e821f 0x1c12096c2e30616) (w 0x14e425a85fd06fe 0xb8c27c80ab084e 0x28c08087c5021e 0x1da43e283ff0d62)) (q (w 0x43e08080e30146 0x3e407a812b0249 0x984087812b85c6 0x43e08080a301c6) (w 0x12d424381170bf9 0x109c29c85430996 0x16343318441087a 0x9843b68353040a)))) (q (q (q (w 0x43c09687f105c6 0x45e08080e30146 0x1fb43e5414584ba 0x2043db418d8bf2) (w 0x150c243818c832f 0x9840a28197084a 0x28c071812d05c6 0x51608b810f0202)) (q (w 0x1ba20c6c27103c5 0x121c0bd818d0e26 0x15042a186590d8e 0x1bc04084250a6e) (w 0x4b4130814509f6 0x40405f80a301c6 0x9740924081821e 0x45c1308081010a))) (q (q (w 0x11a0a2c0e30146 0x6a40e081d10272 0x184c0a2825f032e 0x150434d84cb0d8e) (w 0x20404284230a72 0x38c1718261017e 0x11e0518101022e 0x65c05f87f10775)) (q (w 0x4b408b812504ba 0x98402380f9021e 0x28c08082e301c6 0x11c3368248808f) (w 0xe6a040c0a30202 0xfec0928081037a 0x11c051879f04b2 0x1cac30440818c66))))) (q (q (q (q (w 0x12d40ed85fc821f 0xf0c0a784230a72 0x654055843d040a 0x1364357864f0f86) (w 0xb8c04083f7050a 0x11c05181010cea 0x16440728768808f 0x45e15f86ea8103)) (q (w 0x11c071810102f9 0x4ac3e28640825b 0x40405180e304c2 0xb8c08b40e3808e) (w 0x20c06241178076 0x8140408117024a 0x40407185910ed2 0x17fc05f86190146))) (q (q (w 0x4040698047025a 0x1ef42c54047808e 0x183c2f985e1047a 0x1714009822a8103) (w 0x111c0ab874e8027 0x4c1a380a38886 0x8143a38093059e 0x96c367808104d6)) (q (w 0x8a41c684330db2 0x12c41f886610256 0x404232846100ea 0x2fc023815b049a) (w 0x119436c81ee8027 0x2fc02380750202 0x123c0cf846e8103 0x1b7c02181930192)))) (q (q (q (w 0x120c24984ed0012 0x136c26e84850d36 0x4842f584e109ae 0x73c0508431072e) (w 0xd7c0b1806d013e 0x3e410281790cc6 0x56c2fe801d01e2 0x1d1c009867f0c2e)) (q (w 0x119423080810452 0x1d408084b107e2 0x69400d80bf008e 0x28c1a3835d0ffa) (w 0x1b6423087470cfe 0x40425883f108ca 0x4c05f804700ea 0xfc4040812b0102))) (q (q (w 0x40423284b108c2 0x4e05f804700ea 0x48a00dc569036d 0x19432f40418082) (w 0x188a023c69f00be 0xa9c1b2406d85f6 0xddc009837c8103 0xe9404c81488127)) (q (w 0x266397812f0d4e 0x10d204fc3a50331 0xc2427440a1874a 0x2fe16f80de8147) (w 0x3161d5846b0f09 0xec07d825d0ba1 0x72405180c9810e 0x1e1421b81ed074a))))))) (q (q (q (q (q (q (w 0x34e18782df03be 0x28e18782df0145 0x38e3c583590d45 0x3c60358029048d) (w 0x2a207cc8150c65 0xe9431a40a98356 0x32405140fb818a 0xbc421e80f88147)) (q (w 0xb418782df00d6 0x91424685d10b2e 0x43420f406b8146 0x9c04380390216) (w 0x12342e8826900d6 0x28c06980c505be 0x78418784390392 0x12343c3402781f6))) (q (q (w 0x7240f0802706b2 0x9e18780fb0872 0x1a640ac83cd0465 0xf3c3b2406b8356) (w 0x190c2fe86e30aa2 0xadc23a806b010f 0x1e2c071836b00b6 0x914232830f05be)) (q (w 0x10f41df406b8146 0x6ac0f540c985e2 0x32402d80870d32 0x9142cb830f05be) (w 0xe420180f7045e 0x1194274806b06f6 0x18cc051868704a6 0x72406980c5004e)))) (q (q (q (w 0x3ec0f0830f0872 0x7cc2ed870a804f 0xb7c01380de8073 0x9e18780fb03c2) (w 0xc3436580f10ea1 0xc3c21c81c9004e 0x37a035c0fb03c2 0xd8418782df048e)) (q (w 0x724013830d00d6 0xc3c07d843903c2 0x1aec1088150804f 0x21e10885e480d7) (w 0x28e2e4853b0c01 0x3262a487231035 0x154409883df0b85 0x16d42e485bd0d76))) (q (q (w 0xd2436a40d38192 0x14ec2f785e50eba 0x121400d40df8212 0x1aec310855107be) (w 0x178200dc6270bc6 0x6e00d853b01be 0x177c2fb83490e85 0x32400d85f50be6)) (q (w 0xac0d1401b81a6 0x28c31340d385b2 0x1d7c04040a38bde 0x6436e86028103) (w 0x183417385b9066a 0x104c069817281bf 0x38e23c86ba81a7 0x1743cc805909a1))))) (q (q (q (q (w 0x34202cc0b100e2 0x148c29084e30d2a 0x1a5425080d081e3 0x187c39c85e681a3) (w 0x8ca07bc5c10c72 0xb24230403d807a 0x174a072c0e508be 0xe941f540f98a5e)) (q (w 0x11340c4845081f7 0x3c0dd85728203 0x1f1c228400f801a 0xe5c09086888217) (w 0x3ec00d410d87b6 0x1544288830501ee 0x1a4a00dc44b06f2 0x35631380d50cd6))) (q (q (w 0x3de09783a10f2d 0x3ee1d081290f2d 0xfa08bc161081d 0x1b0c36d84610d92) (w 0x11c42e2403f8db6 0x84422885510a0a 0x185c1a3803f0fe6 0xcb201fc0a1039a)) (q (w 0x107a091c4e308fa 0xfc0d5812585ca 0x1cf42e2403f82b6 0x4b630b83470257) (w 0x16d201fc03f0c69 0x10ec20b81318e7a 0x10cc0e68322828b 0x51431a83a50142)))) (q (q (q (w 0xfe01f8617068e 0xfe01f87af0259 0x67c387849100f9 0xe1408481030372) (w 0x15642be821909e6 0xf3c2428527090e 0x15442a985550a0a 0x37c3f982110d76)) (q (w 0x19f417b87610262 0x1aea050c3d50f5e 0x17842dd861b04f2 0x1d843d783d50142) (w 0x2cc156832a8143 0xc24584b7092a 0x1e6c1c1825f00ba 0x206404a8061041e))) (q (q (w 0x126c26f85250646 0x1454288843309c6 0x8f439981090a1e 0x183c2ca85790b76) (w 0x74c30885e106e6 0x2841d587610272 0xe0ad8347007e 0x13fa02ec373007d)) (q (w 0x15442a780770a22 0x37e35d827f00d6 0x111420882d70d31 0xc8c2e183cb07c2) (w 0x15bc06f80d50866 0x10843d3855f0b7e 0x3560ad834703a6 0xd1c06a873d0b79)))))) (q (q (q (q (q (w 0xeac3b0805d0262 0xc1a3803f0142 0x2cc15680968007 0x48a01fc47b0702) (w 0x1494242820f001e 0xcb4194828f007e 0x67c174800909c6 0x74c1a3869b0eb6)) (q (w 0x3ac35a807c8013 0x189c035832d00ae 0x138c00485610af6 0x260018465068e) (w 0x242a786bb0c85 0xc2358465011e 0x56c001846b0c5a 0x185c001846b0bd6))) (q (q (w 0x262004c00308d6 0x11ac31a403f839a 0x69c0b4803f0006 0x26001846b0012) (w 0x160431680df0c85 0x69c078403f8ace 0x1d0c08485e1070a 0x4ac308860f0b76)) (q (w 0x11ac1a380090fe6 0x56c001844108ca 0xc23586168013 0xc5c397863480af) (w 0x24001846b039a 0xc23583470256 0xd84341400380ae 0xa1a004c69908d6)))) (q (q (q (w 0x15e1e083c7053a 0x1761e082c30789 0x98201dc03b0079 0x18fa01ec3e307ca) (w 0xe940f0409781ee 0x110c36284448133 0x37e07e809281ab 0x80a078c1010e99)) (q (w 0xd8414f879d0006 0x40e23580e10056 0x54c33f871f039d 0xc6413580d50026) (w 0x5c420d82bd063e 0x10d42198103005a 0x11ac221844501c2 0x49408880e6805b))) (q (q (w 0x40e21983170d9e 0x175c08d84a70b85 0x198c08181ce8223 0x10d401683d704f6) (w 0x44430a410388d6 0xf5c13d83cb068e 0x98407e845e8223 0x20741f3874705aa)) (q (w 0x40c3c181108247 0xf2c319802d08d6 0x14f433a4103805a 0x24c1f7867a8223) (w 0x3f422e412584c2 0xf9c319412b88be 0x444092c1250256 0xb41e5846b07aa))))) (q (q (w 0x6e00d80a28223 0xc0e481110142 0x11ac21a810306e6 0xf5c13d8663068e) (w 0x28408140a3805a 0xb41eb827b068e 0xdcc00d40a188d6 0x28408180030fae)) (q (w 0xf5c13d866308d6 0x1f5c072401b805a 0x62c04981a30006 0xf5422f845d0256) (w 0x9ec05184070036 0xe01683d708d6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(1,136905372795101),(3,126033911278573609105358854),(4,1121528812662137019),(7,20805238791),(9,2089179),(11,1747441190875791432),(12,1144051209248342203),(14,13423149193),(16,14610163604140780027908),(17,17047027771),(18,15906611389),(19,136903627808937),(22,136905372827880),(23,46734143463449),(24,14942214005766452543494),(25,1148554809681027273),(26,25636626463),(27,215507903299623),(28,32439284269076),(29,139651869827254),(30,132507192090782),(31,628946083549344852536780603447),(32,1697280620208058318852),(33,19865600017),(35,210472778962510140373431533572),(37,130857723322555),(38,10805821596),(39,8120827936),(40,227057674674255),(43,1071985918561861802),(44,3357699267572028088339),(46,129758144356522),(48,153933574250518),(51,10182981046451145187346),(53,8523276310),(54,188032596230166),(58,136904634491092),(60,27984887844),(61,10256632915856673923090),(62,10256777031044749778962),(63,10256777044239291965458),(64,8855504637149964878036),(67,981884782848458815),(68,1720491618102927444),(70,1044962120968954014),(72,1724912746170343449),(73,122609909481630),(75,9372031483960523825278),(76,1121523315238051993),(79,1121523313090642089),(84,103366643785882),(86,225328058917425861911772184580),(87,1724912746170376234),(90,127007486206135),(92,7010605019008362463400),(95,972895731307806872),(96,981896880899457179),(97,210022828523647),(98,1121528812796551337),(100,139650460467263),(101,21475319839),(104,124828527693253172456554587),(105,633898146676441609618545033384),(106,1153051261610393804),(111,122609909481663),(113,572007735915741239),(114,1153061706232447158),(115,1044962121505898662),(116,210015244001311),(118,4686017980310621388806),(119,1720563082667417631),(120,63473212857884364427297492266643488774),(121,140200014897302),(123,1085496718316200105),(124,1387228543272566843),(125,132506923622569),(128,25636626479),(130,1477227411921223688),(133,69824827342870),(134,72241878051664668517711927),(135,1531355828123828309),(138,1058448728716001444),(139,129205234262170),(140,20669898793),(145,633902378027490739006876344496),(146,77380661416342673124147406),(149,140754603065503),(153,127558852796623),(155,9408879931715770310831),(159,162730472685576),(160,10920801280799883427865),(161,65289669010055928265121957),(163,1144046260976042136),(165,616564264678144460515865600166),(170,127558852665513),(173,136903896236219),(174,136902687924377),(175,1062978720179380399),(178,11438035285670671925303),(179,186923084324941),(182,8892393620595224207441),(183,1148549312122904759),(187,14362288135),(188,1153053461707456698),(191,175925887361063),(192,186923084324937),(193,59378191794217),(194,855784546460942375),(195,1153058408234410137),(199,1117010367814877242),(200,128655344189503),(201,22952984583),(207,186923151433747),(208,1369121227842879528),(209,97318457409704),(223,8560329699376724770974),(225,75263565298804501731590297),(234,1080980471284957276),(242,169340227240104),(250,3501389874567060231764276659042251919033679876),(251,188022327042067),(260,188022326992915),(271,113262516986039),(278,139650796044470),(280,140204444598462),(295,188022327468105),(296,179225630408775),(304,13825851550),(305,25234964487),(310,14698586299),(314,139654083371063),(315,140202699579566),(317,14832804012),(326,762596453855741559380589461508),(328,69823657410009292986499225),(329,23622950944),(343,130857723322411),(344,210015244394575),(346,124826276762586380025069574),(349,9445818463006825767088),(360,69822948122649),(361,127006345191574),(366,801735303081820326),(408,27717001271),(411,129207381754029),(421,193520154026057),(422,190221618995229),(423,1148531167496429742),(424,130857723322443),(425,1153061708111864023),(429,1085498367852232874),(440,1148544913539522743),(441,136905372278937),(442,139652943790294),(444,210019204644991),(447,131953609662523),(451,132506654728361),(452,1153058408100192409),(453,195720318058537),(470,140753663385813),(472,950363987262169238),(473,9371900862527893078142),(476,116559507521573),(487,3449141),(490,140204444623063),(500,1085495069049020623),(501,11275329595),(506,129205368479898),(514,1035937876733526101),(518,103916332523676),(524,1544782505105088537),(567,213856219611140),(569,216055242866692),(571,218254266122244),(573,23623073823),(576,8120926233),(577,3481897),(578,3449143),(579,3547457),(583,14315015698961427202052),(586,14351918195407746891782),(587,23575750718057935685074948),(588,14610172612439680614406),(590,140753260478620),(591,5),(592,3383643),(593,14315051718962084749330),(594,2285845),(596,126456320483391),(597,3252503),(599,47834460266518),(600,140204444598494),(601,2302073),(602,3416379),(604,206724830806106),(605,210022493020287),(608,3449129),(609,20670226461),(610,14499559723433250127876),(611,3285297),(613,3416373),(617,3547445),(624,170428262178854),(625,3416411),(626,117112149319766),(631,66524480307220),(632,1121523314298650777),(634,3252551),(635,3481929),(641,14757638469841804517394),(642,3449173),(644,7822239225952076259382),(646,20670750780),(648,3449175),(651,1085498367852232860),(652,1085498367852109980),(653,1153058409308414153),(659,3514721),(660,130857655845051),(661,3449189),(662,3481957),(663,20670013481),(665,25637544063),(666,8523309097),(675,50583239622676),(677,20670021673),(678,1153051812507123899),(684,1245189),(685,19864559623),(687,983045),(694,102265856147493),(707,2892085),(718,69823149604889),(719,186923084324889),(721,130857655681180),(722,140203236450487),(726,130307900022971),(728,15906726044),(729,8120664105),(803,7969961829224420925593),(804,127558852591785),(805,14462598659850004201478),(806,14094393527),(808,1071985916615409820),(809,210022157435007),(810,8120885270),(812,3383607),(813,3088695),(818,16175177884),(819,22885163063),(820,140753663336636),(824,11806817010670994260027),(826,140203907596495),(828,1720568580225597519),(831,136904701427881),(832,130857655943355),(833,140753663393979),(834,210022157467775),(838,140203907522747),(839,2523141),(840,3383611),(842,3383679),(843,25301082174),(844,13691756731),(845,3416405),(846,66526561083412),(848,128655344074879),(850,136905372803077),(851,8523224525002509721750),(852,66526628192324),(853,131953878958207),(854,1153061708514517182),(857,8523817022),(859,140753663516892),(860,963872586113998934),(861,25636626487),(862,170432825581606),(863,190229135458395),(864,12684951717),(865,140201558532283),(867,3514649),(870,1720568580225490976),(875,1071984270166909129),(879,22817710157),(880,3383639),(883,1040432681274720406),(886,229254281904154),(888,1603410121479520324),(889,140752119775435),(892,136355617038456),(896,140201558532279),(897,169330495422489),(898,172627486793754),(899,153937332346902),(900,20670013476),(902,175926021677081),(903,175942530482221),(905,170428262178838),(906,1121514518205505689),(908,175926021685273),(909,140203907711164),(910,25636626491),(912,130857387475127),(915,66526628192275),(919,1121523315305283753),(921,188022327271449),(922,842270998262964375),(925,3088727),(927,129205368488123),(928,1878095057018912827),(930,828762948696850495),(931,140203907670238),(932,1153061708111864030),(933,1720503),(934,1582161660512826952449269436645382),(936,1121517267924459668),(938,210022425870463),(940,13758865594),(952,104466222637223),(955,129758144225455),(958,8191327264458147291289),(959,999917329071923353),(960,8523309081),(966,8117535783464169840788),(968,13624737989),(969,22951944199),(972,169328817414163),(976,28253323300),(978,129758144315579),(981,1153061708111863998),(984,102266796236921),(985,2523181),(986,21475344413),(988,1144045709810909342),(992,131954214576300),(996,20669898772),(999,1148547113099509926),(1003,1153058409979240617),(1006,130857387573446),(1008,109964384772282),(1011,1720507),(1012,900822188578897983),(1014,126456051523643),(1015,94909827262544455701856282),(1020,139650460352638),(1021,169340227092539),(1024,128655343738943),(1028,1144050657008746559),(1029,210022425903231),(1038,1153061708514123951),(1040,7969853728537095381128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108301,get4 s2108301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6e23580e50249 0x1f5c01683cb07aa 0x28623580030d06 0x3fc3198155037d) (w 0xeb406283750116 0xf2c1b980db01ae 0x1a0c3eb80a1045a 0x19942358003088e)) (q (w 0x14242ef408b805a 0x170c38186148147 0x3fc1808396818b 0x6e40db806f0242) (w 0x98406284c90cb2 0x28c31983e9070e 0x35c0f8808b0646 0xf2c219837301b6))) (q (q (w 0x1f5c05080c9045a 0x11ac00184470d06 0x592045c02d0cca 0x132406240db8cb2) (w 0xc4c18c80a301b6 0xdcc21981f10116 0x1f5c05080c90796 0x11ac00184470d06)) (q (w 0x8fc056408b805a 0x76433880f90ae2 0x15b408e811b0de2 0x10c1e7852b0f42) (w 0x12d424385590982 0x11442a8854f0aaa 0x1d1c09980d28087 0x18cc31f881d07ce)))) (q (q (q (w 0xc740e783190796 0x11ac21a802d0866 0x200402140a18116 0xeb418c831d0142) (w 0x7c434183cb0792 0x22c0168003088e 0x1a82021c46b0866 0x22c01683cb0d06)) (q (w 0xeca050c46b0006 0x18fa051c32307aa 0x28c18b81cb0036 0xc34183cb0142) (w 0x10cc21a808b005a 0x18ca00dc04308d6 0x18fc40e81a30246 0xc7c0e783d70796))) (q (q (w 0x10d401684330036 0x125a016c08b08d6 0x132434a80510202 0x18c03880730366) (w 0x15d42ae85b7095e 0x8c2f9856d0b1e 0xc7c01686b90896 0x10cc021801b0626)) (q (w 0x1a0c22381f10116 0x38a001c46b0006 0x14d42f7401b8692 0x24334402d8b96) (w 0xeb403a400988d6 0x10e001839d08d6 0x17e4016801b0c51 0x181431c86130482))))) (q (q (q (q (w 0xeac1ce80430752 0xf84157402d8006 0x1a4431983c903ae 0x1fb40f984c90306) (w 0x181412085d503ca 0xeac01685f90c26 0xb6001839d0752 0xf24023828b01a9)) (q (w 0x11ac2ea838b0232 0x904021839d0756 0x64c2d080030d4a 0x142c370852d09a6) (w 0x90417485010a0e 0x1a0c1a38003073a 0xe74302846b005a 0xe7430980030752))) (q (q (w 0xd1c35f402d8006 0x53c35b83cb078a 0x1a4425081d70c66 0x7943f681f30992) (w 0xeac23585f90c52 0x24001839d0086 0x90400d402d805a 0x10c31480090c26)) (q (w 0x17e2023c003073a 0x18e402380718a6a 0xf5430285e70baa 0xeac1ce83a9005a) (w 0x1f84334402d8006 0xeac03885d4808f 0x3c2038c003073a 0x93c17d81f701d6)))) (q (q (q (w 0x128419686e10d2a 0x1ce12082e90a02 0x187c039808f0809 0x140437081930b42) (w 0x1a0c1a3824105d2 0xea41d5846b00e2 0xc1ce802d036a 0xc1ce86290c72)) (q (w 0xbc2e040718086 0xc1ce83ab0baa 0x11ac0168071030e 0xbc1ce8604805f) (w 0x1812017c0030752 0x1c6001839d0752 0xf841df829b01a9 0x11ac31986b70796))) (q (q (w 0x1ce0218003073a 0x22e222875901a9 0xbe01782e700e5 0x504239819d006d) (w 0x7cc2418059027e 0x1fec00a811b099e 0x15942bf85d50b82 0xc1ce83ab0c3e)) (q (w 0x11ac0168389036a 0xc1ce862900e2 0xc1ce86130086 0xc1ce85f9005e) (w 0x260048612802b 0xbc001839d002a 0xc1ce8008802b 0x11c05f4009805e)))))) (q (q (q (q (q (w 0xea41ce8613061e 0x540c3802f0006 0xe004846b005a 0x24c07282c50e41) (w 0x1eac1f8874901fa 0x5e4040808a8013 0xfdc1fc8260802b 0xbe2328352805b)) (q (w 0xde2f58667021d 0x190c01b83490c59 0xc31d40378c2e 0x11e0e4872e8087) (w 0x16618e81cd0e5d 0xb4a038c0fd0119 0x6a40e140738606 0x191c12c877d01fa))) (q (q (w 0x1df43238073062e 0x10743734073862e 0x1ce0e5808300e6 0xb7c1718465006d) (w 0xb8c00d862c806f 0x1b5a00dc2df0c2e 0x2061d18257021a 0x20430482410035)) (q (w 0xb7c30b864304ea 0x206232851a8037 0xdc045c3530c75 0x1cc2f5801b0102) (w 0x2643f386aa8037 0x22a00dc6430036 0x1a0200dc01b08ca 0x2409580930582)))) (q (q (q (w 0x119431d83f10e92 0x7d428140378036 0xbec00081d901d6 0x15442a78511096a) (w 0x17f40f9820d0e3a 0x1b7c1a4862d0032 0xba417680cf00be 0x23c2d385810ace)) (q (w 0x188c17380370c86 0xd2401f40738036 0xfac2f580190c5a 0x13c40ae81cb0d56) (w 0xdc321801b0c46 0x904304803f85ce 0xcc4264407380e6 0x22e08d81ad0103))) (q (q (w 0xf3c23784a30361 0x1aec035855100ee 0x16042b3808b03fa 0x46c3218623011e) (w 0xdc30b80590bb2 0x1a4026408b8036 0x70405380a51042 0x114409a8744809b)) (q (w 0x1bc17d85110aa2 0x69c278801d009a 0x1aac04585eb0396 0x1cc30b831d00b2) (w 0xdc321801b0c46 0x11ec0fb874c80d3 0xd2435d832d0202 0x93c2fe80190c5a))))) (q (q (q (q (w 0xbec01f86090e3a 0x23c2d385810c2e 0x1b8434a86430c46 0x1a6c29185010942) (w 0x6600d803700d2 0x74026806f00d9 0x17ac0e581a709e2 0x190c38e85fd0116)) (q (w 0x1a428086e10d2a 0xc74173801b006e 0x127200cc01900b2 0x110a00dc44706c6) (w 0x6c0ff85ad04f6 0x6600c86348037 0x1c742fe401d8b8a 0xfe1a4847a806f))) (q (q (w 0x190a026c3df0a2d 0xc2fe40598006 0x1b6074838480d3 0x27a039c0e501bd) (w 0xd4c004408b8352 0x2360e584f08013 0x91a047c02300d1 0x1cd416940938546)) (q (w 0x58405a821f04c2 0x2860d3815f0f4a 0x28e316859f0039 0xe6c0e283fb069d) (w 0x17ac20c8732814b 0xb4a053c01d0c46 0xd240ea40ad80de 0x24c17940b58c2e)))) (q (q (q (w 0x24e16f830f0ea2 0x8c205fc2c50961 0xa1a062c4b100e2 0x33e1e083c50586) (w 0xbc2069c54d0885 0x4cc03840d58a1a 0x114024804e80e3 0x1262598094808b)) (q (w 0x1142d580030b4d 0x13e0d3809e808b 0x31204ac2770521 0xe941f88393017e) (w 0x18b4001862e813f 0x10a439d8792817f 0x36e0018580818b 0x2c00681090091))) (q (q (w 0xe9c12b8648801b 0x10a432d800e8093 0x2c0088104801f 0x14fc241855a8017) (w 0x4606d8583084a 0x15da06fc0db04c5 0x1b840c980490016 0x15fc29f853709ee)) (q (w 0x37c00885710af2 0x126006856e8017 0x36c2c1808302ed 0x37e06d85830092) (w 0x3606d800d0b05 0x1a9c0d3871d0ae9 0x1a54006856f038e 0x15fc06f84250a6e))))))) (q (q (q (q (q (q (w 0x15c2006c0db0b06 0x252006c00d0022 0x2c188877f026e 0x36c2c180490afe) (w 0x160a006c00d0b0a 0x342bd80db018a 0x160c06284e4801b 0x3c005800d01b6)) (q (w 0x33a005c0db0b06 0x17aa006c7a50536 0x114247400f8006 0x8602280208023) (w 0xc600580450061 0x126022800b0929 0x25600580450931 0x31600580450c95))) (q (q (w 0x11da06dc00b08dd 0x2c00040df8016 0x38e02284c48003 0x396022800b01d9) (w 0x3a600580450569 0x1a075c00b0519 0x102003c0450016 0x124008400b8016)) (q (w 0x11606d80108083 0x1732000c0010979 0x39a06dc5dd0e3a 0x4d407340ed8252) (w 0xdfc05340e785be 0x3c616f878c814f 0x1c63a480710f55 0xb7205fc421017d)))) (q (q (q (w 0x2841e9813502c2 0x2fc25c40a1834e 0x1a6406080a881f3 0x2a61b0827b06b2) (w 0x30602f80650089 0x5a07ec03b00ad 0x5e200bc2b10092 0x2ca004c3b50012)) (q (w 0x6e202ac055018e 0x1a5403640b380a6 0x1b62a085270a6e 0x7c431983cb0891) (w 0x109c0018636818f 0x31c2a584cb0a72 0x18d2063c635068e 0x40e31b80ff8006))) (q (q (w 0xb041e181dd0889 0x9841f683cb0cea 0x19d2082c2250446 0x6ac08a410d8576) (w 0x4341e5862a821f 0x150c24382370336 0x119c2fb81f3084e 0x1c0410280bf0c5e)) (q (w 0x44435686288223 0x5fc005411188ce 0x8dc104813b0017 0x121c38481af09c2) (w 0x150c26586590dc2 0x187421385390a6e 0x7cc2f282070ac6 0x12b208ac0bf0c5e))))) (q (q (q (q (w 0x14c03e81a1098e 0x8dc386813b02fe 0x81c27087130e1e 0x32c31881110bca) (w 0x121c38481af0e3a 0x150c26586950cb2 0x17dc0f985390a6e 0x2fc31782f7084a)) (q (w 0x1c7408886308233 0x45421385370d2a 0x17dc05f862f0232 0x17dc088c62d03a6) (w 0xa542618010822b 0x46617587c905da 0x18b208ec01b0229 0x45208ec11d08ce))) (q (q (w 0x14cc1e0411582c2 0x474318862d0796 0x3e429b8695022a 0x47634b80f8822b) (w 0x18aa054c3630151 0x41422f4115822a 0x18ac082c3e108ce 0x18c408885f70c5a)) (q (w 0x1e6208ec11d0223 0x1c1c071807f03f6 0x1843cc807e81c7 0xa4c1aa406183fa) (w 0x184024851d0902 0x42436680950956 0x84417b82130a4e 0x14dc34a8035023a)))) (q (q (q (w 0x132c2a086c70222 0x2fc31780f90a72 0x38c393807e80c3 0x25425580610e0e) (w 0x158c08486cd018a 0x149c36385390996 0x14dc34a80350a82 0x84c05f862f01f2)) (q (w 0xbdc088811d0422 0x16fc04182d280c3 0x474043820500c2 0x45430840618222) (w 0x17c031807a80ff 0x12404a81190956 0x158c03f865500a2 0xd429c84cb0d36))) (q (q (w 0x18bc07c85370d2a 0x4741088213017e 0x18a408880610c3a 0xa2c083801080c3) (w 0x460f886990476 0x25c22683db0729 0x14dc34a812f0742 0x1a54342863880c7)) (q (w 0x3ec31f407b8a6e 0x1ec03180c908a2 0x14dc34a811b01b6 0x1643224063884e) (w 0x1fe03485fe80f7 0x185a027c04f0141 0x21e2a885050146 0x43c3608337023d)))))) (q (q (q (q (q (w 0x3fc0278042812f 0xb601687b8809f 0x32050c4650035 0x45a012c161004a) (w 0xc640a140a38b5a 0xe9412d814b021e 0x1f9c16f867f0252 0x25c09086bc817f)) (q (w 0x114c2a88485017e 0x16400187c10806 0xa6414b83db0d86 0x12c3bb805d0056) (w 0x9405180cf0f4a 0x3c1368161022e 0xea012c205009e 0x13c01680570142))) (q (q (w 0x79c3f382e101ea 0xae2948025804a 0x113413e86ed0a9d 0x2842d880590f4a) (w 0x1cfc1fa80d70156 0xf6c3f382e1022a 0x12ea012c0250056 0x119402c8003010e)) (q (w 0x56c0b0800d0886 0xb407e400d804a 0x36405b80d308ca 0x16b42d8873f022e) (w 0x56c0278161001a 0x129403e400d804a 0x360068042804b 0x4c030402b811e)))) (q (q (q (w 0x14bc2c38384805b 0xc00e85d90212 0xee1a3800d00d2 0xc006807102f2) (w 0xec004404388ca 0x10c001800d08ca 0x2607f802b0066 0x26004808b01fd)) (q (w 0xce00680030169 0xaa01dc08d0012 0xec03080130116 0x4c05a80608077) (w 0x11c001800d0056 0xee01d80090646 0xee01d80030031 0xec03a803300c1))) (q (q (w 0x2600180190012 0x241b8816f0961 0x2416880588013 0x18d400e808b0bb2) (w 0x26001800d00d2 0x1c54001800d028d 0x9c00680690046 0x6600680690046)) (q (w 0x64232851b01fd 0x42402d80388033 0x34034801d0126 0x64004800f0006) (w 0x342328014801f 0x56009800f0006 0xc0a34019813e 0x3400780190132))))) (q (q (q (q (w 0xac0178014801f 0x3e0018635001e 0x340348009014d 0x1ea001c003001e) (w 0x1bcc1ad4009884a 0x80c0b8816b021a 0x4141f0801301c2 0x1c6c23386b70796)) (q (w 0x404024400d8796 0xc1db400f806a 0x5600185c68027 0x189200cc0030c31) (w 0xc192401d8006 0xae001860a804f 0x17b2017c0030c81 0xc31e40338006))) (q (q (w 0xee001846c8073 0x1fba021c0030df1 0xc40440478006 0xe001818e8093) (w 0x1a9a027c1f3015d 0x2a202bc0830352 0x71c02b40598356 0x17616f80ec80af)) (q (w 0x151a002c0050181 0xb840304007800e 0x1c6171806080d3 0x18203ac28300c1) (w 0xd64030407d86ba 0x21e05e80608107 0x182045c0bb00c1 0xd0c030408d86be)))) (q (q (q (w 0x23e193828680c3 0xde2049c4e30699 0xcc10b81d3009e 0x11340b68380809f) (w 0x22e0458518812f 0x19a04cc0430781 0xdc32140678166 0xde21585370d2a)) (q (w 0xbec10280ad0c69 0x27e272863f08a2 0x35c17a879100c1 0x1934061406181ba) (w 0x109c29b86950c86 0xdc01740a1805e 0x1a543aa40378142 0x1934050c4270a6e))) (q (q (w 0xf2051c0390c7e 0x12ea01ec08b010e 0x21e21385370d2a 0x18e4045c3df0095) (w 0x2040194087810e 0x29e3268081835e 0xbd43c8804d0205 0x21c03d80a700b6)) (q (w 0xf2c22481f10402 0x13602c80370146 0x109c29b86951015 0x1fa043c039009a) (w 0x534011856d09de 0x26c04e86510812 0xbd4177805b004e 0x10340b58175048e)))))))) (q (q (q (q (q (q (w 0x7c43ac80610406 0xdc35b83cb0892 0x18fa013c083009a 0x102013c027010e) (w 0x9ec33c806d02c6 0x7c40668449068e 0xd2c03181ad0362 0x113422887e90312)) (q (w 0x132c34a85270d1e 0x109c29c85370a82 0x21c1e58027009a 0x1d0404c4027806e) (w 0x7cc106871d0a9e 0x21c1e5802700fe 0x1e2013c04d006e 0x1060f9853900c6))) (q (q (w 0x9c03d8601084e 0x12a013c037009a 0x6c01d83cb0086 0x13406486b28037) (w 0xf3c28680f0806f 0x1c740488551002a 0xdc03f803303e6 0x9c041804d0192)) (q (w 0x1d2c3d840378e96 0x32c012404b809a 0x24c243805300ce 0x153c2aa806b090a) (w 0xcc04087810aa2 0x1fc10681f306f2 0x5402b8102804b 0x9403f87810046)))) (q (q (q (w 0xdc02582e705ee 0x22012c04d004e 0x1ec30086430082 0x960268025004f) (w 0x175405c80c7012d 0x1dc4093843f0026 0xec40e287210d06 0x16420e80a1013e)) (q (w 0x11341ed85410a4e 0xbec03782f9049a 0x114410284e50dc2 0x109c29b86950976) (w 0x1ed40104013804a 0x121c06f870f0696 0x154c2aa83cf0a4e 0x114408580770aa2))) (q (q (w 0x862af80490066 0x1c8201bc4bb0071 0x93408180e70812 0xdc2a8851105f2) (w 0x1a4010802f0d06 0xb7c00e802b00b2 0x18e2009c013004a 0x5841e583c107be)) (q (w 0x4c00ec6430c7e 0x93439084a88027 0x113422882f907b6 0x1ec429b86950dc2) (w 0xba010c4e5084e 0x8c081805d0742 0x4c013802100fe 0x14c41ee4013804a))))) (q (q (q (q (w 0x9602880218062 0xbe404a84f504a1 0x1b84028810101de 0x139421385370d2a) (w 0x97c3f380390057 0x97c015801b0026 0x6e00e87e70026 0x14dc34a874b06f1)) (q (w 0x35200ec4270036 0xc6c03f81f30106 0xde05880ea8063 0x12d402380310126) (w 0x15442a78015079e 0x4c173871d0b3a 0x1fc0f9820d0abe 0x1c1200ac01d0036))) (q (q (w 0x12d4049801d806e 0x1e042a8854f079e 0x1fc38e820d03e6 0x54034802b0abe) (w 0x6c009825f05ce 0x18ea009c01b004e 0x18d200ac0130d1a 0x4d4052401b8d1a)) (q (w 0x45c055832e804f 0x168c340820104fa 0x6c0b0802d07e2 0x4c213853909c6) (w 0x4c346802f002a 0xd340f980ea802b 0x17ec2f4873300ee 0x1b84271862305f6)))) (q (q (q (w 0x14e4265868f0a6e 0x1cc3a3401b884e 0xb9c00d84670d5a 0x6e0098015005a) (w 0x93403780f3004d 0x13940d482f905f6 0x14dc370801b0e96 0x7200dc013084e)) (q (w 0x6440f987b50e32 0x150c24384b50bf6 0x109c29c84cb0d1e 0x6c2d2802d05ce) (w 0x2a00dc0150026 0x7cc2d984e100ee 0x17f431185eb05f6 0x14dc3708659093e))) (q (q (w 0x2e2138543090e 0xf1c01482bf011d 0xb408987dd0b46 0x2a00ec41f07e2) (w 0x6c00a8013001a 0x2c16f801c8017 0x1f3a005c01b0026 0xbe42ec824d025e)) (q (w 0x342fe86230a5e 0x14e429b84cb0dc2 0x5400585a5084e 0x18d2005c0130036) (w 0x2c0098633001a 0xe4006802e8017 0x1272005c0130016 0x34c046807d0d32)))))) (q (q (q (q (q (w 0xec072871d0bfa 0x18ec21285370d2a 0xbc321800b0c2e 0x5632685fa8027) (w 0x9200dc00b0c29 0x1a542268101006a 0x5200ec5370c42 0x1a5438e801d00e2)) (q (w 0x5621180a10a6e 0x5400580e50c29 0xbac02a832c802b 0x5431f401d89c6) (w 0x1a6c00e40158072 0x96293803e803b 0x5400983cb0115 0x9c0648450804f))) (q (q (w 0xa621385370d2a 0x109c29b86950ca5 0x9c3fc40298052 0x18e400a801301f6) (w 0x1a6408b40278052 0xae03a87a48053 0xc61e5803d0052 0x1c8201bc0f70045)) (q (w 0x107c0388003049a 0xc41ef80370352 0xc4359820d0bf2 0xe0098015004e) (w 0xc30080370c71 0x4c00a80270062 0x4c01e80288007 0x541e5802b002a)))) (q (q (q (w 0x53c04c40278026 0xf2c013807f009e 0xc03d8013002a 0xc401b807e804f) (w 0x4c00180270206 0x3940444003802a 0x9e21385370d2a 0x1aa40fd82430089)) (q (w 0x14e4032805f000e 0x186c004869d0692 0x2601380078ad6 0x138c02183510651) (w 0xcc35d83490a9e 0x2c004807b0032 0xc00980150796 0x14dc03680e88013))) (q (q (w 0x61409e40278692 0x9843078235010a 0xee415580510d9a 0x3dc0af80210b9e) (w 0x14dc34a853f0906 0x81421385410a4e 0x4042288613034e 0x9c2f98035089a)) (q (w 0x109c29b86950e3a 0xc00980150796 0x72010c00b0012 0x8400340018002) (w 0x3a2003c0030016 0x6042808695006a 0x67c000401d8692 0x4406840018d36))))) (q (q (q (w 0x5c00f81670a02 0xe141c0800f046a 0x427585230cf2 0xd2401a810108a2) (w 0x94000400f83a6 0x69c007854f0aa6 0x40a000c34903a6 0x403f802301ee)) (q (w 0x6403d855f003a 0x540018009000e 0x1a72000c00b0026 0x1a6c0b387b3000a) (w 0xe21385390996 0x16000802d0036 0xb4001800d0c2d 0xe000800b000a))) (w 0x4001800d0071 0x3005e 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have u49 := posOk (f:=f) (i:=49) ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mpr h49)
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
  have u113 := (R u49 Z2488 49)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R u57 (R u49 Z2927 49) 57)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u51 := (R u57 (R u50 (R u49 Z2490 49) 50) 57)
  have u53 := (R u57 (R u50 (R u49 Z2493 49) 50) 57)
  have u33 := (R u57 (R u50 (R u49 Z2496 49) 50) 57)
  have good : Claims4 f s2108301 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u126 Z1517 126),Z2856,Z4089⟩,⟨Z507,Z1880,Z3333,Z507⟩,⟨Z739,Z2201,Z3707,Z739⟩,⟨(R u7 Z1118 7),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),(R Z3971 u56 56),(R u7 Z1118 7)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1573,Z3052,(R Z4127 u53 53)⟩,⟨Z575,(R u70 Z1947 70),Z3408,Z575⟩,⟨Z898,(R Z2270 u112 112),Z3758,Z898⟩,⟨(R Z1186 u56 56),Z2680,(R Z4003 u51 51),(R Z1186 u56 56)⟩⟩,⟨⟨Z315,(R u50 Z1707 50),(R u126 Z3200 126),(R Z4162 u56 56)⟩,⟨(R (R Z628 u69 69) u73 73),(R u71 Z1999 71),Z3510,(R (R Z628 u69 69) u73 73)⟩,⟨(R (R Z977 u28 28) u52 52),(R Z2326 u125 125),Z3863,(R (R Z977 u28 28) u52 52)⟩,⟨(R Z1371 u123 123),(R (R Z2748 u113 113) u125 125),(R Z4026 u51 51),(R Z1371 u123 123)⟩⟩,⟨⟨(R u26 Z433 26),(R (R Z1820 u44 44) u52 52),(R (R Z3260 u123 123) u125 125),(R u26 Z433 26)⟩,⟨(R u70 Z679 70),(R u121 Z2096 121),Z3589,(R u70 Z679 70)⟩,⟨(R u81 Z1048 81),(R u126 Z2372 126),Z3919,(R u81 Z1048 81)⟩,⟨Z1459,Z2834,Z4066,Z1459⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u32 Z1536 32),Z2890,(R Z4109 u56 56)⟩,⟨(R (R Z522 u67 67) u73 73),(R (R Z1901 u69 69) u97 97),Z3341,(R (R Z522 u67 67) u73 73)⟩,⟨(R u48 (R u32 Z758 32) 48),(R Z2220 u123 123),Z3713,(R u48 (R u32 Z758 32) 48)⟩,⟨(R u7 Z1130 7),(R u50 (R u49 Z2551 49) 50),Z3981,(R u7 Z1130 7)⟩⟩,⟨⟨(R u70 Z278 70),Z1579,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4134 u51 51)⟩,⟨Z579,Z1952,Z3424,Z579⟩,⟨(R u81 Z928 81),(R (R (R Z2297 u41 41) u47 47) u61 61),Z3763,(R u81 Z928 81)⟩,⟨(R u121 (R u81 Z1257 81) 121),Z2690,(R Z4008 u56 56),(R u121 (R u81 Z1257 81) 121)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z1743 u66 66) u97 97) u114 114),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z644 6),(R u71 Z2004 71),Z3563,(R u6 Z644 6)⟩,⟨Z1001,(R u48 Z2330 48),Z3875,Z1001⟩,⟨Z1410,Z2753,Z4031,Z1410⟩⟩,⟨⟨Z460,Z1829,Z3295,Z460⟩,⟨(R u7 Z694 7),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3614,(R u7 Z694 7)⟩,⟨(R u70 Z1086 70),Z2420,Z3933,(R u70 Z1086 70)⟩,⟨(R Z1476 u125 125),Z2838,(R Z4072 u53 53),(R Z1476 u125 125)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1541 32),Z2906,Z4114⟩,⟨Z528,(R u6 Z1915 6),Z3373,Z528⟩,⟨(R u81 (R u65 Z832 65) 81),Z2253,Z3719,(R u81 (R u65 Z832 65) 81)⟩,⟨(R u71 Z1150 71),Z2630,Z3988,(R u71 Z1150 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1584 u96 96),Z3098,Z4139⟩,⟨Z599,(R u7 Z1968 7),Z3433,Z599⟩,⟨(R u81 Z935 81),Z2303,Z3824,(R u81 Z935 81)⟩,⟨(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58),(R Z2694 u114 114),Z4014,(R (R (R u26 (R Z1293 u25 25) 26) u28 28) u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z1769 u33 33) u51 51),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z653 6),(R u48 Z2022 48),Z3569,(R u6 Z653 6)⟩,⟨(R (R (R Z1027 u5 5) u17 17) u53 53),(R u48 Z2340 48),Z3883,(R (R (R Z1027 u5 5) u17 17) u53 53)⟩,⟨(R (R Z1427 u90 90) u96 96),(R u126 Z2787 126),Z4038,(R (R Z1427 u90 90) u96 96)⟩⟩,⟨⟨Z478,Z1839,Z3318,Z478⟩,⟨(R u71 Z720 71),(R Z2166 u122 122),Z3620,(R u71 Z720 71)⟩,⟨(R u70 Z1097 70),Z2425,Z3945,(R u70 Z1097 70)⟩,⟨Z1481,Z2843,Z4078,Z1481⟩⟩⟩,⟨⟨⟨Z187,Z1549,Z2910,Z4120⟩,⟨Z562,(R u70 Z1938 70),Z3385,Z562⟩,⟨(R u26 Z856 26),Z2263,Z3735,(R u26 Z856 26)⟩,⟨(R u71 Z1156 71),(R Z2645 u123 123),Z3995,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z311 71),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R Z3102 u122 122) u123 123),(R Z4157 u51 51)⟩,⟨Z610,(R u71 Z1991 71),Z3443,Z610⟩,⟨Z951,Z2315,Z3859,Z951⟩,⟨(R (R (R Z1345 u25 25) u28 28) u59 59),(R Z2699 u114 114),Z4020,(R (R (R Z1345 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1789,Z3247,(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z668 70),(R Z2059 u112 112),Z3575,(R u70 Z668 70)⟩,⟨Z1039,(R u126 Z2361 126),Z3903,Z1039⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z2802 u114 114),(R Z4044 u56 56),(R (R Z1451 u25 25) u61 61)⟩⟩,⟨⟨Z493,Z1850,Z3322,Z493⟩,⟨(R u71 Z729 71),(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),Z3665,(R u71 Z729 71)⟩,⟨(R u70 Z1103 70),(R Z2431 u112 112),Z3957,(R u70 Z1103 70)⟩,⟨(R u26 Z1487 26),Z2847,(R Z4084 u51 51),(R u26 Z1487 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z1528 u90 90) u96 96),Z2857,Z4104⟩,⟨Z510,Z1886,Z3335,Z510⟩,⟨(R u48 (R u32 Z749 32) 48),Z2214,Z3708,(R u48 (R u32 Z749 32) 48)⟩,⟨(R u7 Z1120 7),(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3973,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 Z271 70),Z1575,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4128 u56 56)⟩,⟨Z576,(R u70 Z1949 70),Z3412,Z576⟩,⟨(R (R Z921 u17 17) u51 51),(R Z2271 u112 112),Z3759,(R (R Z921 u17 17) u51 51)⟩,⟨(R Z1210 u96 96),Z2681,(R Z4004 u51 51),(R Z1210 u96 96)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u50 Z1710 50),(R u126 (R (R Z3205 u122 122) u125 125) 126),(R Z4164 u56 56)⟩,⟨(R (R Z631 u69 69) u73 73),(R u71 Z2000 71),Z3512,(R (R Z631 u69 69) u73 73)⟩,⟨Z991,(R Z2327 u125 125),Z3864,Z991⟩,⟨(R Z1372 u123 123),(R Z2750 u125 125),(R Z4027 u53 53),(R Z1372 u123 123)⟩⟩,⟨⟨(R u26 Z437 26),(R (R Z1823 u44 44) u52 52),(R (R Z3263 u123 123) u125 125),(R u26 Z437 26)⟩,⟨Z682,(R u121 Z2102 121),Z3591,Z682⟩,⟨Z1057,(R u126 Z2374 126),Z3921,Z1057⟩,⟨Z1460,Z2835,Z4067,Z1460⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u32 Z1537 32),Z2896,Z4110⟩,⟨(R (R Z524 u67 67) u73 73),Z1905,Z3351,(R (R Z524 u67 67) u73 73)⟩,⟨(R (R Z789 u96 96) u112 112),(R Z2222 u123 123),Z3715,(R (R Z789 u96 96) u112 112)⟩,⟨(R u71 Z1144 71),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3982,(R u71 Z1144 71)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1581 u96 96),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4135 u53 53)⟩,⟨Z580,Z1958,Z3425,Z580⟩,⟨Z929,(R (R Z2298 u41 41) u47 47),Z3778,Z929⟩,⟨(R u121 (R u81 Z1260 81) 121),Z2691,Z4009,(R u121 (R u81 Z1260 81) 121)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z1744 u66 66) u97 97) u114 114),Z3211,(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z648 6),Z2005,Z3564,(R u6 Z648 6)⟩,⟨Z1002,(R u48 Z2331 48),Z3880,Z1002⟩,⟨Z1411,(R u126 Z2781 126),Z4033,Z1411⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z1830,(R u126 Z3301 126),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,⟨(R u7 Z697 7),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3615,(R u7 Z697 7)⟩,⟨(R u70 Z1091 70),Z2421,Z3937,(R u70 Z1091 70)⟩,⟨(R Z1477 u125 125),Z2839,(R Z4073 u56 56),(R Z1477 u125 125)⟩⟩⟩,⟨⟨⟨Z141,(R u32 Z1543 32),Z2907,(R Z4117 u51 51)⟩,⟨(R (R Z550 u28 28) u44 44),(R u6 Z1920 6),Z3375,(R (R Z550 u28 28) u44 44)⟩,⟨(R u81 (R u65 Z835 65) 81),Z2257,Z3722,(R u81 (R u65 Z835 65) 81)⟩,⟨(R u71 Z1152 71),(R (R Z2641 u113 113) u123 123),Z3992,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z301 71),(R Z1585 u96 96),(R (R Z3099 u122 122) u123 123),(R (R Z4153 u51 51) u53 53)⟩,⟨(R Z601 u5 5),(R u7 Z1971 7),Z3437,(R Z601 u5 5)⟩,⟨(R u81 Z937 81),Z2304,Z3830,(R u81 Z937 81)⟩,⟨(R (R (R u26 Z1295 26) u28 28) u58 58),(R Z2695 u114 114),Z4015,(R (R (R u26 Z1295 26) u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z370 1),Z1777,(R (R (R Z3237 u47 47) u59 59) u61 61),(R u1 Z370 1)⟩,⟨(R u70 Z661 70),(R Z2034 u56 56),Z3570,(R u70 Z661 70)⟩,⟨Z1034,(R u48 Z2342 48),Z3885,Z1034⟩,⟨Z1428,(R u126 Z2788 126),Z4039,Z1428⟩⟩,⟨⟨Z481,Z1843,Z3319,Z481⟩,⟨(R u71 Z723 71),(R Z2167 u122 122),Z3644,(R u71 Z723 71)⟩,⟨(R u70 Z1099 70),Z2427,Z3949,(R u70 Z1099 70)⟩,⟨(R u32 (R u26 Z1482 26) 32),Z2844,Z4079,(R u32 (R u26 Z1482 26) 32)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z1550,Z2911,Z4122⟩,⟨Z568,(R u70 Z1940 70),Z3386,Z568⟩,⟨(R u50 (R u26 Z860 26) 50),Z2264,Z3737,(R u50 (R u26 Z860 26) 50)⟩,⟨Z1163,(R (R Z2646 u113 113) u123 123),Z3996,Z1163⟩⟩,⟨⟨(R u71 Z312 71),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z3103 u123 123),(R (R Z4158 u53 53) u56 56)⟩,⟨Z616,(R u71 Z1993 71),Z3445,Z616⟩,⟨Z952,Z2320,Z3860,Z952⟩,⟨(R (R (R Z1346 u25 25) u28 28) u59 59),Z2729,Z4021,(R (R (R Z1346 u25 25) u28 28) u59 59)⟩⟩,⟨⟨Z421,(R (R Z1794 u67 67) u97 97),Z3257,Z421⟩,⟨(R u70 Z673 70),(R Z2061 u112 112),Z3577,(R u70 Z673 70)⟩,⟨(R u81 Z1041 81),Z2362,Z3905,(R u81 Z1041 81)⟩,⟨(R (R Z1454 u25 25) u61 61),Z2806,Z4045,(R (R Z1454 u25 25) u61 61)⟩⟩,⟨⟨Z495,Z1851,Z3323,Z495⟩,⟨(R u71 Z730 71),(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),Z3666,(R u71 Z730 71)⟩,⟨Z1105,(R Z2432 u112 112),Z3959,Z1105⟩,⟨(R u32 (R u26 Z1492 26) 32),Z2849,(R Z4085 u53 53),(R u32 (R u26 Z1492 26) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1534,Z2886,(R Z4107 u51 51)⟩,⟨Z519,Z1892,Z3337,Z519⟩,⟨(R u48 Z752 48),(R Z2217 u123 123),Z3710,(R u48 Z752 48)⟩,⟨(R u7 Z1127 7),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3977,(R u7 Z1127 7)⟩⟩,⟨⟨(R u70 Z273 70),Z1576,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4129⟩,⟨Z577,(R u70 Z1950 70),Z3413,Z577⟩,⟨(R (R Z924 u17 17) u51 51),(R Z2274 u112 112),Z3760,(R (R Z924 u17 17) u51 51)⟩,⟨(R Z1213 u96 96),Z2682,(R Z4006 u53 53),(R Z1213 u96 96)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1730,(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4166⟩,⟨(R u6 Z635 6),(R u71 Z2002 71),Z3522,(R u6 Z635 6)⟩,⟨Z992,(R Z2328 u125 125),Z3866,Z992⟩,⟨(R Z1374 u123 123),(R (R Z2751 u113 113) u125 125),(R Z4028 u56 56),(R Z1374 u123 123)⟩⟩,⟨⟨(R u26 Z440 26),(R (R Z1825 u44 44) u52 52),(R u126 Z3291 126),(R u26 Z440 26)⟩,⟨(R u7 Z688 7),(R (R Z2112 u73 73) u97 97),Z3593,(R u7 Z688 7)⟩,⟨(R u6 Z1063 6),(R Z2377 u112 112),(R Z3927 u51 51),(R u6 Z1063 6)⟩,⟨Z1462,Z2836,Z4068,Z1462⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u32 Z1538 32),Z2897,Z4112⟩,⟨(R (R Z526 u67 67) u73 73),(R u6 Z1909 6),Z3352,(R (R Z526 u67 67) u73 73)⟩,⟨(R u81 (R u65 Z826 65) 81),Z2251,Z3716,(R u81 (R u65 Z826 65) 81)⟩,⟨(R u71 Z1146 71),Z2626,Z3986,(R u71 Z1146 71)⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R Z1582 u96 96),Z3095,(R Z4136 u56 56)⟩,⟨Z590,(R u7 Z1962 7),Z3427,Z590⟩,⟨Z931,(R (R (R Z2299 u41 41) u47 47) u61 61),Z3780,Z931⟩,⟨(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58),Z2692,Z4010,(R (R (R u26 (R Z1291 u25 25) 26) u28 28) u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1746,(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z650 6),Z2011,Z3566,(R u6 Z650 6)⟩,⟨Z1003,(R u48 Z2333 48),Z3881,Z1003⟩,⟨Z1421,Z2782,Z4034,Z1421⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z1833,(R (R Z3315 u96 96) u112 112),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,⟨(R u7 Z700 7),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3616,(R u7 Z700 7)⟩,⟨(R u70 Z1093 70),Z2422,Z3940,(R u70 Z1093 70)⟩,⟨(R Z1479 u125 125),Z2840,Z4074,(R Z1479 u125 125)⟩⟩⟩,⟨⟨⟨Z161,(R u32 Z1544 32),Z2908,(R Z4118 u53 53)⟩,⟨(R (R Z552 u28 28) u44 44),(R u6 Z1923 6),Z3382,(R (R Z552 u28 28) u44 44)⟩,⟨(R (R u81 Z840 81) u113 113),Z2258,Z3724,(R (R u81 Z840 81) u113 113)⟩,⟨(R u71 Z1153 71),(R (R Z2642 u113 113) u123 123),Z3993,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z302 71),(R u32 Z1595 32),(R (R Z3100 u122 122) u123 123),(R (R Z4154 u51 51) u56 56)⟩,⟨(R Z602 u5 5),(R u7 Z1974 7),Z3439,(R Z602 u5 5)⟩,⟨(R u81 Z939 81),Z2307,Z3854,(R u81 Z939 81)⟩,⟨Z1322,(R Z2696 u114 114),Z4017,Z1322⟩⟩,⟨⟨(R u1 Z373 1),Z1778,Z3245,(R u1 Z373 1)⟩,⟨(R u70 Z664 70),Z2043,Z3572,(R u70 Z664 70)⟩,⟨(R u81 Z1035 81),(R Z2354 u62 62),Z3886,(R u81 Z1035 81)⟩,⟨(R Z1449 u25 25),(R u126 Z2793 126),(R Z4042 u51 51),(R Z1449 u25 25)⟩⟩,⟨⟨Z484,Z1846,Z3320,Z484⟩,⟨(R u71 Z726 71),(R Z2168 u122 122),Z3645,(R u71 Z726 71)⟩,⟨(R u70 Z1100 70),(R Z2429 u112 112),Z3951,(R u70 Z1100 70)⟩,⟨(R u32 Z1483 32),Z2845,Z4080,(R u32 Z1483 32)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1571,(R u121 Z2944 121),Z4123⟩,⟨Z569,(R u70 Z1941 70),Z3388,Z569⟩,⟨(R u50 (R u26 Z863 26) 50),Z2265,Z3742,(R u50 (R u26 Z863 26) 50)⟩,⟨(R u32 Z1168 32),Z2678,Z3997,(R u32 Z1168 32)⟩⟩,⟨⟨(R u71 Z313 71),Z1693,(R u126 Z3198 126),(R Z4159 u53 53)⟩,⟨Z622,(R u71 Z1994 71),Z3446,Z622⟩,⟨(R (R Z973 u28 28) u52 52),(R Z2323 u125 125),Z3861,(R (R Z973 u28 28) u52 52)⟩,⟨Z1365,Z2742,Z4022,Z1365⟩⟩,⟨⟨(R u26 Z424 26),(R (R Z1795 u67 67) u97 97),(R (R Z3258 u123 123) u125 125),(R u26 Z424 26)⟩,⟨(R u70 Z676 70),(R Z2062 u112 112),Z3578,(R u70 Z676 70)⟩,⟨(R u81 Z1043 81),(R u126 Z2363 126),Z3911,(R u81 Z1043 81)⟩,⟨Z1456,(R (R (R Z2829 u51 51) u53 53) u56 56),Z4047,Z1456⟩⟩,⟨⟨Z496,Z1852,Z3328,Z496⟩,⟨(R u71 Z732 71),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3689,(R u71 Z732 71)⟩,⟨(R u7 Z1113 7),(R Z2433 u112 112),Z3961,(R u7 Z1113 7)⟩,⟨(R u32 (R u26 Z1493 26) 32),Z2850,(R Z4086 u56 56),(R u32 (R u26 Z1493 26) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u32 Z1535 32),Z2889,(R Z4108 u53 53)⟩,⟨(R (R Z521 u67 67) u73 73),(R (R Z1900 u69 69) u97 97),Z3339,(R (R Z521 u67 67) u73 73)⟩,⟨(R u48 (R u32 Z755 32) 48),(R Z2219 u123 123),Z3712,(R u48 (R u32 Z755 32) 48)⟩,⟨(R u7 Z1129 7),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3980,(R u7 Z1129 7)⟩⟩,⟨⟨(R u70 Z277 70),Z1578,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4131⟩,⟨Z578,(R u70 Z1951 70),Z3417,Z578⟩,⟨(R u81 Z926 81),Z2276,Z3762,(R u81 Z926 81)⟩,⟨(R u121 Z1255 121),Z2683,(R Z4007 u56 56),(R u121 Z1255 121)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z1742 u66 66) u97 97) u114 114),(R u126 (R (R Z3207 u122 122) u125 125) 126),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z638 6),(R u71 Z2003 71),Z3548,(R u6 Z638 6)⟩,⟨Z1000,Z2329,Z3868,Z1000⟩,⟨Z1409,(R (R Z2752 u113 113) u125 125),Z4029,Z1409⟩⟩,⟨⟨Z443,Z1828,(R u126 Z3292 126),Z443⟩,⟨(R u7 Z691 7),Z2117,Z3596,(R u7 Z691 7)⟩,⟨(R u6 Z1069 6),Z2419,(R Z3931 u56 56),(R u6 Z1069 6)⟩,⟨Z1468,Z2837,(R Z4071 u51 51),Z1468⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u32 Z1540 32),Z2902,Z4113⟩,⟨Z527,(R u6 Z1912 6),Z3372,Z527⟩,⟨(R u81 (R u65 Z830 65) 81),Z2252,Z3718,(R u81 (R u65 Z830 65) 81)⟩,⟨(R u71 Z1148 71),Z2627,Z3987,(R u71 Z1148 71)⟩⟩,⟨⟨(R u7 Z297 7),(R Z1583 u96 96),Z3096,Z4137⟩,⟨Z596,(R u7 Z1965 7),Z3432,Z596⟩,⟨Z933,(R (R (R Z2302 u41 41) u47 47) u61 61),Z3823,Z933⟩,⟨(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58),Z2693,Z4013,(R (R (R u26 (R Z1292 u25 25) 26) u28 28) u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1751,(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z651 6),(R u48 Z2016 48),Z3568,(R u6 Z651 6)⟩,⟨Z1004,Z2334,Z3882,Z1004⟩,⟨(R (R Z1422 u90 90) u96 96),Z2783,Z4037,(R (R Z1422 u90 90) u96 96)⟩⟩,⟨⟨Z474,Z1834,Z3317,Z474⟩,⟨(R u7 Z703 7),(R Z2164 u122 122),Z3619,(R u7 Z703 7)⟩,⟨(R u70 Z1095 70),Z2424,Z3943,(R u70 Z1095 70)⟩,⟨(R Z1480 u125 125),Z2841,Z4076,(R Z1480 u125 125)⟩⟩⟩,⟨⟨⟨Z164,Z1547,Z2909,(R Z4119 u56 56)⟩,⟨(R (R Z553 u28 28) u44 44),(R u70 Z1935 70),Z3384,(R (R Z553 u28 28) u44 44)⟩,⟨Z845,Z2259,Z3733,Z845⟩,⟨(R u71 Z1155 71),(R (R Z2644 u113 113) u123 123),Z3994,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z303 71),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R Z3101 u122 122) u123 123),(R Z4155 u51 51)⟩,⟨Z609,(R u7 Z1977 7),Z3441,Z609⟩,⟨Z942,Z2309,Z3858,Z942⟩,⟨(R (R (R Z1344 u25 25) u28 28) u59 59),(R Z2697 u114 114),Z4018,(R (R (R Z1344 u25 25) u28 28) u59 59)⟩⟩,⟨⟨(R u1 Z379 1),Z1780,Z3246,(R u1 Z379 1)⟩,⟨(R u70 Z667 70),Z2049,Z3574,(R u70 Z667 70)⟩,⟨(R u81 Z1037 81),Z2360,Z3900,(R u81 Z1037 81)⟩,⟨(R (R Z1450 u25 25) u61 61),(R u126 Z2794 126),(R Z4043 u53 53),(R (R Z1450 u25 25) u61 61)⟩⟩,⟨⟨Z490,Z1848,Z3321,Z490⟩,⟨(R u71 Z727 71),Z2170,Z3656,(R u71 Z727 71)⟩,⟨(R u70 Z1102 70),(R Z2430 u112 112),Z3955,(R u70 Z1102 70)⟩,⟨(R u26 Z1486 26),Z2846,Z4081,(R u26 Z1486 26)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z1572,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R Z4126 u51 51)⟩,⟨Z574,(R u70 Z1946 70),Z3390,Z574⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z2269,Z3756,(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R u32 Z1174 32),Z2679,Z3998,(R u32 Z1174 32)⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R u50 Z1705 50),(R u126 Z3199 126),(R Z4161 u53 53)⟩,⟨(R (R Z627 u69 69) u73 73),(R u71 Z1997 71),Z3500,(R (R Z627 u69 69) u73 73)⟩,⟨(R (R Z975 u28 28) u52 52),(R Z2325 u125 125),Z3862,(R (R Z975 u28 28) u52 52)⟩,⟨(R Z1370 u123 123),(R (R Z2747 u113 113) u125 125),Z4023,(R Z1370 u123 123)⟩⟩,⟨⟨(R u26 Z431 26),Z1799,(R (R Z3259 u123 123) u125 125),(R u26 Z431 26)⟩,⟨(R u70 Z677 70),(R u121 Z2093 121),Z3579,(R u70 Z677 70)⟩,⟨Z1045,(R u126 Z2365 126),Z3917,Z1045⟩,⟨Z1457,Z2833,Z4063,Z1457⟩⟩,⟨⟨Z500,(R (R (R Z1875 u5 5) u33 33) u53 53),Z3331,Z500⟩,⟨Z735,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3696,Z735⟩,⟨(R u7 Z1116 7),(R u48 Z2450 48),(R Z3967 u51 51),(R u7 Z1116 7)⟩,⟨(R u126 Z1516 126),Z2855,Z4087,(R u126 Z1516 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
