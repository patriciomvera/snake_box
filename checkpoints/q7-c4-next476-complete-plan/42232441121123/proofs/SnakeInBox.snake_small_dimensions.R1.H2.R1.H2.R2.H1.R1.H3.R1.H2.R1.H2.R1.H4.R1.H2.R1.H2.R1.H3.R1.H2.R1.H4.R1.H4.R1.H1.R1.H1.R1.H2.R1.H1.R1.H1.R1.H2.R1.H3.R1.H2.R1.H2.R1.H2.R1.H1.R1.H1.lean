import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2108301 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12215001142) (lf 155653) (lf 155653)) (lf 100617059360931) (lf 7315497029) (lf 25636626542)) (node (node (lf 1695879) (lf 14363033686) (lf 1695879) (lf 1695879)) (lf 7449600047) (lf 122609976533143) (lf 3244315)) (node (lf 7895918115861830975622) (lf 34638710399003) (lf 23623073872) (lf 3359063)) (node (lf 4228112407) (lf 6644342851) (lf 130307833036972) (lf 3408255))) (node (node (node (lf 1122437) (lf 16644186232) (lf 1122437) (lf 1122437)) (lf 8560118009301034123428) (lf 7449747535) (lf 17249059064)) (node (node (lf 1812111379) (lf 16643981414) (lf 1812111379) (lf 1812111379)) (lf 401449) (lf 1117012018962530504) (lf 3162411)) (node (lf 6789122479188201341064) (lf 855786745484361882) (lf 7315677221) (lf 3440993)) (node (lf 2214830105) (lf 47834058006599) (lf 69826438291503) (lf 12214255621))) (node (node (node (lf 79791760533807327459983364) (lf 109962437656616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082649251) (lf 5436465229) (lf 3383707)) (node (lf 1677893651) (lf 837769598262853778) (lf 121510733373595) (lf 3522871)) (node (lf 102815008776339) (lf 4228309039) (lf 136904835670185) (lf 3539303)) (node (lf 11476983971) (lf 1477224663142154248) (lf 202317387923504) (lf 16643981317))) (node (node (node (lf 1417373) (lf 139650191573046) (lf 1417373) (lf 1417373)) (lf 12684992683) (lf 121510599237829) (lf 3326223)) (node (lf 47830836371475) (lf 105015642841239) (lf 14832804045) (lf 3227973)) (node (lf 6241624093) (lf 860289795624386718) (lf 129207851638955) (lf 3473779)) (node (lf 94569275629700) (lf 58829979623499) (lf 141303956054201) (lf 1736711)))) (node (node (node (node (lf 9518817198302440767492) (lf 13422960712) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663461) (lf 13758980293) (lf 210015244632126)) (node (node (lf 927837191354318982) (lf 16644735096) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819243183) (lf 999917878962077846) (lf 3408159)) (node (lf 13745439023113) (lf 11584825526706189451290) (lf 193520221159456) (lf 3490135)) (node (lf 12819112095) (lf 1613893) (lf 7449960527) (lf 3539327))) (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 8560118009301034107016) (lf 12322920481182758551622) (lf 3219847)) (node (node (lf 3422740499) (lf 139654620758136) (lf 3422740499) (lf 3422740499)) (lf 97318323159184) (lf 1117012018828214424) (lf 3440943)) (node (lf 7969822190145161576584) (lf 4094124061) (lf 195720318304292) (lf 3539297)) (node (lf 88521290481808) (lf 56630687948871) (lf 139654017663182) (lf 13422362629))) (node (node (node (lf 7379382255801213173892) (lf 11275124776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 837765199746654370) (lf 5436448841) (lf 3260681)) (node (lf 117108525670547) (lf 169328817618964) (lf 999920078253801626) (lf 3522875)) (node (lf 837756402579759250) (lf 8523341855) (lf 1925227) (lf 3457387)) (node (lf 15235113123) (lf 128107668906183) (lf 203416228479026) (lf 1187847))) (node (node (node (lf 253969) (lf 119859250413626) (lf 253969) (lf 253969)) (lf 12684992677) (lf 990910679573102740) (lf 3227925)) (node (lf 84023517438318590189256710) (lf 828762948696850582) (lf 140202699612375) (lf 3227975)) (node (lf 14832345243) (lf 1144019320927797406) (lf 1062978719843958954) (lf 3375481)) (node (lf 30239724216359) (lf 120410416455883) (lf 140754200232120) (lf 14630838362)))) (node (node (node (node (lf 1335431) (lf 14362484822) (lf 1335431) (lf 1335431)) (lf 1333091880732508168) (lf 14832771277) (lf 141304358756543)) (node (node (lf 401425) (lf 128657222615126) (lf 401425) (lf 401425)) (lf 16040452267) (lf 119311441764505) (lf 3227943)) (node (lf 1261025489527668744) (lf 103916399648939) (lf 811075) (lf 3440987)) (node (lf 14966579355) (lf 11953832472922519257092) (lf 7449927727) (lf 139269))) (node (node (node (lf 581639) (lf 117657945423896) (lf 581639) (lf 581639)) (lf 58827831861283) (lf 14966972619) (lf 3293443)) (node (lf 10134659219) (lf 417827) (lf 51133398212635) (lf 3473717)) (node (lf 50031738740763) (lf 12685107373) (lf 61029808365639) (lf 3457381)) (node (lf 2885984291) (lf 113263121064070) (lf 7449976913) (lf 14362001413))) (node (node (node (lf 630801) (lf 102266795671606) (lf 630801) (lf 630801)) (lf 3020251173) (lf 114912791167120) (lf 3260685)) (node (lf 954848893111279748) (lf 1499191) (lf 6241869901) (lf 3408193)) (node (lf 2214830107) (lf 96114251522628260181950494) (lf 13355929156955920744490) (lf 3408241)) (node (lf 303139) (lf 119310502109321) (lf 3080313) (lf 11274616839))) (node (node (node (lf 647199) (lf 139650460008506) (lf 647199) (lf 647199)) (lf 3288719403) (lf 990910679573102740) (lf 3277079)) (node (lf 100615985504407) (lf 136901614297257) (lf 140202699579599) (lf 3424585)) (node (lf 14832345237) (lf 4094042145) (lf 7315742797) (lf 3473785)) (node (lf 56628003266595) (lf 119860593524939) (lf 17248919741) (lf 15704580202)))) (node (node (node (node (lf 73733) (lf 1187942) (lf 73733) (lf 73733)) (lf 128105521160357) (lf 15906611405) (lf 140754602934462)) (node (node (lf 1450129) (lf 128657491050586) (lf 1450129) (lf 1450129)) (lf 8781505959783715651750) (lf 136903762026697) (lf 3424553)) (node (lf 101715094462601) (lf 855787295844221098) (lf 6913024035) (lf 3342685)) (node (lf 8191210140627843104918) (lf 116561924366468) (lf 61030076833871) (lf 10200743941))) (node (node (node (lf 1630343) (lf 136349643374616) (lf 1630343) (lf 1630343)) (lf 129204361732267) (lf 16040845519) (lf 3449251)) (node (lf 12013723795) (lf 12282388643) (lf 1558296054712582170) (lf 3408183)) (node (lf 120407194837147) (lf 4228341815) (lf 1612349146651181094) (lf 3408231)) (node (lf 11208532131) (lf 44535120453701) (lf 202317522370640) (lf 835589))) (node (node (node (lf 1417361) (lf 119858981978166) (lf 1417361) (lf 1417361)) (lf 7315234853) (lf 5839151123) (lf 3211535)) (node (lf 30238650343447) (lf 1396149973036711958) (lf 14832853205) (lf 3522881)) (node (lf 4093911069) (lf 140200551866543) (lf 130307900334283) (lf 3506545)) (node (lf 368677) (lf 8560262138234951729288) (lf 3080313) (lf 12482723847))) (node (node (node (lf 1433745) (lf 13422608456) (lf 1433745) (lf 1433745)) (lf 3154468903) (lf 1540278906820018198) (lf 3473689)) (node (lf 118208171532435) (lf 136351858475176) (lf 1144036915530088606) (lf 3244363)) (node (lf 2214846487) (lf 175925887369248) (lf 893005) (lf 3219847)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 17181802684) (lf 17046757502))))) (node (node (node (node (node (lf 286725) (lf 12482723857) (lf 286725) (lf 286725)) (lf 783718705347707014) (lf 7315628109) (lf 210015244632126)) (node (node (lf 1433759) (lf 14631469146) (lf 1433759) (lf 1433759)) (lf 91277957943850287122169894) (lf 122060287959238) (lf 3277083)) (node (lf 7896026205551422750854) (lf 94902964506261946789871642) (lf 23623073824) (lf 3408215)) (node (lf 10551816850933027127318) (lf 5033746499) (lf 1957999) (lf 3441023))) (node (node (node (lf 1220741) (lf 17046683665) (lf 1220741) (lf 1220741)) (lf 8560081976655523119240) (lf 5302214727) (lf 3162371)) (node (node (lf 3422724115) (lf 17046683750) (lf 3422724115) (lf 3422724115)) (lf 97318524526761) (lf 977398781112287384) (lf 3244331)) (node (lf 7969714099905612644488) (lf 1548349) (lf 6644342821) (lf 3473761)) (node (lf 270365) (lf 56630151028807) (lf 110621361574202983892762670) (lf 12214902838))) (node (node (node (lf 79791760605864921497911300) (lf 14228455464) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204361715875) (lf 5436465225) (lf 3178761)) (node (lf 1946361877) (lf 4094058533) (lf 122610245001371) (lf 3359035)) (node (lf 120407194820755) (lf 4228309023) (lf 16644907208) (lf 3359083)) (node (lf 12013854883) (lf 1477224663142137864) (lf 811091) (lf 16644087928))) (node (node (node (lf 1679517) (lf 109963645616186) (lf 1679517) (lf 1679517)) (lf 15906218155) (lf 121510599237781) (lf 3490067)) (node (lf 47832446984211) (lf 105015642742935) (lf 14832803997) (lf 3342661)) (node (lf 85837127663781805736280084) (lf 1144019321196298414) (lf 1071986469458690250) (lf 3506547)) (node (lf 1368103) (lf 58829979639883) (lf 136904835801273) (lf 1736839)))) (node (node (node (node (lf 1204357) (lf 1736721) (lf 1204357) (lf 1204357)) (lf 10920688686960707141640) (lf 14832738507) (lf 210015244632126)) (node (node (lf 1187857) (lf 17047388286) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 122060220711062) (lf 3522847)) (node (lf 1261025489527685140) (lf 11584834533905444192282) (lf 1859683) (lf 3539287)) (node (lf 14966595743) (lf 4899512387) (lf 7449960495) (lf 57349))) (node (node (node (lf 73735) (lf 102264782405656) (lf 73735) (lf 73735)) (lf 1400875) (lf 14027448523) (lf 3227907)) (node (lf 5570224147) (lf 1466419) (lf 1794139) (lf 3375413)) (node (lf 7969822190145161560200) (lf 4094124061) (lf 195719646969892) (lf 3375461)) (node (lf 88521156264080) (lf 98530627489893313900199942) (lf 139654017663150) (lf 13422862408))) (node (node (node (lf 7379454313395251101828) (lf 128654135607336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053937981860438178) (lf 663629) (lf 3178765)) (node (lf 117108525703317) (lf 169328146415636) (lf 120960977551514) (lf 3309887)) (node (lf 981871590655615122) (lf 69823216705591) (lf 13355938164705535475786) (lf 3285391)) (node (lf 8338730055520019054755) (lf 119310502125705) (lf 1859763) (lf 1105937))) (node (node (node (lf 385041) (lf 12483084346) (lf 385041) (lf 385041)) (lf 15906349229) (lf 120960776315028) (lf 3277077)) (node (lf 84023517546408279781031942) (lf 855785096552431766) (lf 122610245099679) (lf 3342663)) (node (lf 10805813397) (lf 4228358193) (lf 1071985919098699946) (lf 3408249)) (node (lf 56628003282983) (lf 129206509478091) (lf 136904768684216) (lf 835591)))) (node (node (node (node (lf 1335443) (lf 14630469649) (lf 1335443) (lf 1335443)) (lf 1333091880732491784) (lf 15906513101) (lf 140203773386943)) (node (node (lf 663569) (lf 136353804124246) (lf 663569) (lf 663569)) (lf 12819226791) (lf 136903762043081) (lf 3309863)) (node (lf 101715094462613) (lf 103916399648923) (lf 811043) (lf 3490139)) (node (lf 12819095703) (lf 117111747322053) (lf 8523735119) (lf 1187845))) (node (node (node (lf 1122439) (lf 119856968712216) (lf 1122439) (lf 1122439)) (lf 10994520702001000833058) (lf 16040714443) (lf 3326211)) (node (lf 10403094675) (lf 417811) (lf 50033349713947) (lf 3506485)) (node (lf 50031738707987) (lf 12685107357) (lf 61029808365607) (lf 3506533)) (node (lf 2886000675) (lf 117661167575174) (lf 7449976881) (lf 14362386518))) (node (node (node (lf 237573) (lf 109963377180726) (lf 237573) (lf 237573)) (lf 3288703013) (lf 114912656949392) (lf 3293453)) (node (lf 1237015) (lf 30239992635415) (lf 6241869853) (lf 3440961)) (node (lf 1946378261) (lf 105015911309487) (lf 131407546245347) (lf 3441009)) (node (lf 3020234789) (lf 128106595131529) (lf 3080313) (lf 11275395112))) (node (node (node (lf 647215) (lf 14228717640) (lf 647215) (lf 647215)) (lf 3288719399) (lf 1761367) (lf 3375385)) (node (lf 118208171548823) (lf 136901614297241) (lf 140202699579551) (lf 3457353)) (node (lf 14832607389) (lf 175926021685296) (lf 7315742765) (lf 3506553)) (node (lf 56628540137507) (lf 128656686547147) (lf 17248788669) (lf 16643981319)))) (node (node (node (node (lf 172037) (lf 15704342545) (lf 172037) (lf 172037)) (lf 101716705222793) (lf 8707854109071898132676) (lf 1153061708313116862)) (node (node (lf 1712273) (lf 136354072559706) (lf 1712273) (lf 1712273)) (lf 1450033) (lf 119311307448473) (lf 3457321)) (node (lf 119309428007063) (lf 855787295844221082) (lf 7181459523) (lf 3318163)) (node (lf 1318945) (lf 1630279) (lf 61030076833839) (lf 10201636888))) (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 8781650092566125297862) (lf 3482023)) (node (lf 12013756563) (lf 12282388627) (lf 1558295504352788506) (lf 3424567)) (node (lf 102814874558611) (lf 4228341807) (lf 1612345298024710182) (lf 3424615)) (node (lf 11476967587) (lf 44535120437257) (lf 202317522370608) (lf 1089638))) (node (node (node (lf 1679505) (lf 12214648886) (lf 1679505) (lf 1679505)) (lf 7315365933) (lf 6107586627) (lf 3244303)) (node (lf 47830836387863) (lf 1396146124410372118) (lf 121510733455517) (lf 3547567)) (node (lf 6241394717) (lf 140200551866527) (lf 130307900334251) (lf 3359091)) (node (lf 95119098552483) (lf 8560262142083443769480) (lf 3080313) (lf 12483354682))) (node (node (node (lf 1695889) (lf 128656283091016) (lf 1695889) (lf 1695889)) (lf 4228243499) (lf 188022327394326) (lf 3490073)) (node (lf 118209782145171) (lf 136351858475160) (lf 1144036915530023070) (lf 3457357)) (node (lf 4228128799) (lf 4765294659) (lf 892973) (lf 3416479)) (node (lf 96218610196643) (lf 6241787981) (lf 17181671612) (lf 10201735192))))) (node (node (node (node (node (lf 286739) (lf 12483436602) (lf 286739) (lf 286739)) (lf 819750800901554310) (lf 100344827939109294114947140) (lf 25636626494)) (node (node (lf 1695903) (lf 1736806) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 122060287959190) (lf 3490077)) (node (lf 1253401) (lf 11584834534455804051498) (lf 193520221159456) (lf 3424599)) (node (lf 10805829787) (lf 5570617411) (lf 7449960551) (lf 3473791))) (node (node (node (lf 1351813) (lf 17046839422) (lf 1351813) (lf 1351813)) (lf 8560118005452542083208) (lf 7449731147) (lf 3187075)) (node (node (lf 5570207763) (lf 136355146301546) (lf 5570207763) (lf 5570207763)) (lf 97318457409680) (lf 1117012018962530456) (lf 3260715)) (node (lf 7969822190145161576596) (lf 499771) (lf 7315431461) (lf 3490145)) (node (lf 270361) (lf 56630687899719) (lf 140203773485263) (lf 12482723845))) (node (node (node (lf 110512261243017) (lf 117659019165736) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 663631) (lf 3211529)) (node (lf 10182728842672787832836) (lf 3422855189) (lf 122060556427466) (lf 3391803)) (node (lf 120409073901723) (lf 8523341879) (lf 16644907176) (lf 3391851)) (node (lf 15235080355) (lf 128106595147973) (lf 811059) (lf 17046683653))) (node (node (node (lf 1679533) (lf 14228602938) (lf 1679533) (lf 1679533)) (lf 11879686309) (lf 121510330671253) (lf 3178773)) (node (lf 47832447049751) (lf 855785096552530086) (lf 995415378645057692) (lf 3162439)) (node (lf 10537361557) (lf 1144019321196298398) (lf 1071986469458690218) (lf 3539315)) (node (lf 30239321546787) (lf 58829979607107) (lf 140754200363224) (lf 14362001415)))) (node (node (node (node (lf 1335429) (lf 1736849) (lf 1335429) (lf 1335429)) (lf 1333091880732508196) (lf 15906480331) (lf 141304358887647)) (node (node (lf 139273) (lf 119861129461846) (lf 139273) (lf 139273)) (lf 11745452199) (lf 119311441764553) (lf 3162407)) (node (lf 1261021641035644936) (lf 105016045559979) (lf 843875) (lf 3359067)) (node (lf 10671579287) (lf 5167947843) (lf 8523735143) (lf 1105925))) (node (node (node (lf 188423) (lf 109961363914776) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 16040730831) (lf 3252619)) (node (lf 5570256915) (lf 450611) (lf 51133398278219) (lf 3391797)) (node (lf 1269787) (lf 499757) (lf 1603340847549022244) (lf 3391845)) (node (lf 1335331) (lf 98531217785703672605851654) (lf 131407344681134) (lf 1736709))) (node (node (node (lf 237585) (lf 136350717116456) (lf 237585) (lf 237585)) (lf 1417261) (lf 663625) (lf 3195149)) (node (lf 702645114753925252) (lf 1387141673934684180) (lf 122060489179290) (lf 3350935)) (node (lf 981886983818403986) (lf 69823216672815) (lf 13355938164705535475754) (lf 3342703)) (node (lf 1351717) (lf 128106595147913) (lf 1851570) (lf 1187975))) (node (node (node (lf 647185) (lf 128655343566906) (lf 647185) (lf 647185)) (lf 8707709976289488486564) (lf 118761551593620) (lf 3211543)) (node (lf 100615582834835) (lf 855784546461073558) (lf 140202699612367) (lf 3375433)) (node (lf 14832378013) (lf 4228358177) (lf 1941613) (lf 3424633)) (node (lf 56628540153895) (lf 129207314784459) (lf 1153058409375531192) (lf 1106022)))) (node (node (node (node (lf 89070240841860) (lf 14630920282) (lf 89070240841860) (lf 89070240841860)) (lf 128105521160359) (lf 14832738501) (lf 140754603065566)) (node (node (lf 1187977) (lf 139652339056726) (lf 1187977) (lf 1187977)) (lf 16040452263) (lf 119311441666201) (lf 3375401)) (node (lf 119307280507029) (lf 103916399583387) (lf 7181492323) (lf 3178845)) (node (lf 14966579351) (lf 112163609419908) (lf 8523735087) (lf 1089553))) (node (node (node (lf 1237127) (lf 10201382936) (lf 1237127) (lf 1237127)) (lf 10994736874783114616866) (lf 14966972615) (lf 3350935)) (node (lf 12013707411) (lf 3959873587) (lf 1558296054712647754) (lf 3522869)) (node (lf 10404224882845128286226) (lf 103916332482716) (lf 56631493189671) (lf 3539301)) (node (lf 3422871587) (lf 117661570228358) (lf 7449747505) (lf 14630469637))) (node (node (node (lf 9887797121271134814212) (lf 14228570166) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7315267629) (lf 6107619411) (lf 3326221)) (node (lf 30238247673875) (lf 34638307581975) (lf 1567303803656044572) (lf 3473729)) (node (lf 6241361947) (lf 105015911309471) (lf 131407546245323) (lf 3457393)) (node (lf 3020234789) (lf 7969930299079227113608) (lf 3080313) (lf 12214255623))) (node (node (node (lf 9961593105864873607174) (lf 117661166649416) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 188022327492678) (lf 3408153)) (node (lf 118209782161559) (lf 136901614182553) (lf 1144036915530088654) (lf 3490121)) (node (lf 1302559) (lf 175926021685280) (lf 7315742797) (lf 3539321)) (node (lf 56628540203047) (lf 1679437) (lf 15906611389) (lf 16644104312)))) (node (node (node (node (lf 303109) (lf 15704662122) (lf 303109) (lf 303109)) (lf 128105521225897) (lf 1695823) (lf 140203706269886)) (node (node (lf 1204243) (lf 139652607492186) (lf 1204243) (lf 1204243)) (lf 401455) (lf 136903762026649) (lf 3506473)) (node (lf 119307280490633) (lf 855787295844155546) (lf 15772442787) (lf 3375457)) (node (lf 2214846489) (lf 47833655337027) (lf 69826438324303) (lf 11274616837))) (node (node (node (lf 40134926082057) (lf 100066832859176) (lf 40134926082057) (lf 40134926082057)) (lf 129204227498147) (lf 1712209) (lf 3514795)) (node (lf 801725406134829203) (lf 12550824099) (lf 122610379350219) (lf 3473719)) (node (lf 120407060603027) (lf 4228341791) (lf 1612349146650951718) (lf 3457383)) (node (lf 12013838499) (lf 1477224663142154308) (lf 1657385143260282928) (lf 15704342533))) (node (node (node (lf 1286277) (lf 128655075131446) (lf 1286277) (lf 1286277)) (lf 11879686315) (lf 6107586579) (lf 3260687)) (node (lf 47832447000599) (lf 105015777091735) (lf 14832853197) (lf 3178821)) (node (lf 4093878293) (lf 140200551833775) (lf 131407411962059) (lf 3391859)) (node (lf 92370051022980) (lf 8560262142083443753096) (lf 141303956185305) (lf 13422362631))) (node (node (node (lf 1302663) (lf 136352864600136) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 122610110881943) (lf 3162395)) (node (lf 118209782210711) (lf 136351858360472) (lf 1144036915261587614) (lf 3490127)) (node (lf 2080595991) (lf 5033730115) (lf 15906726093) (lf 3359103)) (node (lf 100616656707747) (lf 7315529805) (lf 15839494332) (lf 11274616849))))) (node (node (node (node (node (lf 548883) (lf 13422362641) (lf 548883) (lf 548883)) (lf 1384489) (lf 14027432139) (lf 210015244632126)) (node (node (lf 1695919) (lf 15705210986) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 118761685827734) (lf 3359007)) (node (lf 18143619768341) (lf 11584834534455804051482) (lf 23622975520) (lf 3473751)) (node (lf 10805829783) (lf 6644392003) (lf 8523735147) (lf 3506559))) (node (node (node (lf 1613957) (lf 92369177608216) (lf 1613957) (lf 1613957)) (lf 8560118009301034123400) (lf 7449731143) (lf 3195139)) (node (node (lf 1812127763) (lf 139653681234026) (lf 1812127763) (lf 1812127763)) (lf 97318457376912) (lf 1117012018962432152) (lf 3309867)) (node (lf 7969822186296669536392) (lf 4094124077) (lf 195720318304324) (lf 3514795)) (node (lf 88521290514576) (lf 56630687883331) (lf 140203773485231) (lf 12483338298))) (node (node (node (lf 6198790635083801870468) (lf 119858042454056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167022243) (lf 5436448841) (lf 3227913)) (node (lf 117108257235091) (lf 169328817618980) (lf 122060556427418) (lf 3440955)) (node (lf 120409073868947) (lf 8523341871) (lf 15638003880) (lf 3441003)) (node (lf 12013887651) (lf 110514274869385) (lf 679987) (lf 17046741118))) (node (node (node (lf 918828892453732484) (lf 117660227125306) (lf 918828892453732484) (lf 918828892453732484)) (lf 12685025453) (lf 120960776315076) (lf 3195157)) (node (lf 84022336846697872777953286) (lf 855785096552530070) (lf 122610245099727) (lf 3211591)) (node (lf 12684861595) (lf 1144019321196232862) (lf 1071986469458493610) (lf 3252619)) (node (lf 56627600613411) (lf 12175256455500821782594) (lf 140754200363192) (lf 14362402902)))) (node (node (node (node (lf 1204359) (lf 14362001425) (lf 1204359) (lf 1204359)) (lf 1333088032240467976) (lf 14027432133) (lf 141304358887615)) (node (node (lf 270353) (lf 14362132566) (lf 270353) (lf 270353)) (lf 12819226795) (lf 136903762043093) (lf 3211559)) (node (lf 1261025489527685128) (lf 105016045559963) (lf 876643) (lf 3391835)) (node (lf 12819095707) (lf 5167980613) (lf 7449927759) (lf 1089543))) (node (node (node (lf 319495) (lf 14228324376) (lf 319495) (lf 319495)) (lf 58827831894059) (lf 13893198023) (lf 3260675)) (node (lf 82814444134824463330082835) (lf 483379) (lf 51133398278171) (lf 3424565)) (node (lf 50031738724379) (lf 499741) (lf 195720318058532) (lf 3424613)) (node (lf 2617548835) (lf 118211393167559) (lf 139654017433774) (lf 1736837))) (node (node (node (lf 368657) (lf 139649252048936) (lf 368657) (lf 368657)) (lf 3288703019) (lf 114912791199888) (lf 3244301)) (node (lf 954848892909928580) (lf 169328817504276) (lf 1810525) (lf 3375425)) (node (lf 1286173) (lf 69823216672799) (lf 13355938164705535279146) (lf 3375473)) (node (lf 2751766563) (lf 128107668906181) (lf 2039929) (lf 10201653272))) (node (node (node (lf 385055) (lf 136351925076026) (lf 385055) (lf 385055)) (lf 1433647) (lf 120960574849172) (lf 3227927)) (node (lf 118207768879251) (lf 101717107875993) (lf 140202699612319) (lf 3408201)) (node (lf 12684861589) (lf 4228259873) (lf 893035) (lf 3449251)) (node (lf 30239724199971) (lf 129207314800843) (lf 17248919773) (lf 15704342535)))) (node (node (node (node (lf 1089541) (lf 835601) (lf 1089541) (lf 1089541)) (lf 101716168319113) (lf 15906480325) (lf 140754603065534)) (node (node (lf 1319057) (lf 14630568026) (lf 1319057) (lf 1319057)) (lf 16040583343) (lf 136903762043033) (lf 3408169)) (node (lf 119307817394327) (lf 105015911211163) (lf 6913024067) (lf 3277149)) (node (lf 14966841503) (lf 116561655931012) (lf 69826438324327) (lf 1187973))) (node (node (node (lf 1368199) (lf 128653061865496) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 16040714439) (lf 3416479)) (node (lf 10403111059) (lf 12550856883) (lf 1558296054712647706) (lf 3359031)) (node (lf 10404368998033204142098) (lf 1564735) (lf 1612349146651181126) (lf 3359079)) (node (lf 6644097059) (lf 1646665) (lf 7315529777) (lf 14630821978))) (node (node (node (lf 1286289) (lf 117659958689846) (lf 1286289) (lf 1286289)) (lf 4094009381) (lf 5839151171) (lf 3162383)) (node (lf 47830433718291) (lf 1396149973036711974) (lf 121510733455565) (lf 3506497)) (node (lf 2214830101) (lf 140200551866551) (lf 131407546245291) (lf 3482023)) (node (lf 335909) (lf 8560226109437932765320) (lf 3080313) (lf 12214919222))) (node (node (node (lf 1302673) (lf 119860189937736) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 188022327492630) (lf 3424537)) (node (lf 100615985488019) (lf 101717040758936) (lf 1004422578034032798) (lf 3162443)) (node (lf 2214846491) (lf 175926021586976) (lf 7315742765) (lf 3187075)) (node (lf 88858040197222780681601030) (lf 5167996997) (lf 17181802716) (lf 17046683655)))) (node (node (node (node (lf 565253) (lf 16643981329) (lf 565253) (lf 565253)) (lf 6789194545579406164104) (lf 5436465223) (lf 17249067257)) (node (node (lf 1543675923) (lf 15704342630) (lf 1543675923) (lf 1543675923)) (lf 401453) (lf 136903761928345) (lf 3522857)) (node (lf 119309428007061) (lf 846779546229620890) (lf 15705333922) (lf 3408225)) (node (lf 270367) (lf 56629748359235) (lf 69826438291535) (lf 11275378728))) (node (node (node (lf 79790579942186610048679940) (lf 102265856147496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129205167038635) (lf 5436465229) (lf 3547567)) (node (lf 1220629) (lf 12550824083) (lf 122610379350171) (lf 3506487)) (node (lf 120409073885339) (lf 8523341883) (lf 13208364209366475784230) (lf 3506535)) (node (lf 15235063971) (lf 1477220814650114056) (lf 202317522141232) (lf 15704563818))) (node (node (node (lf 1417349) (lf 136351656640566) (lf 1417349) (lf 1417349)) (lf 11611234469) (lf 12470404365078690807826) (lf 3293455)) (node (lf 30238650327059) (lf 101717107859607) (lf 14832853149) (lf 3195205)) (node (lf 6241361941) (lf 140200551833759) (lf 131407411962027) (lf 3424627)) (node (lf 94569074278532) (lf 1663051) (lf 141303956185273) (lf 13422878792))) (node (node (node (lf 1433735) (lf 139651399532616) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 119311441649815) (lf 3195163)) (node (lf 6715326495144419672198) (lf 1531963) (lf 6241787937) (lf 3342675)) (node (lf 4228112411) (lf 5570601027) (lf 15906726061) (lf 3383707)) (node (lf 100617059377319) (lf 6241755205) (lf 2089087) (lf 11275477032))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a2455c0f5090d 0x1dfc3b448ad85de 0x22be2e485d30eb6 0x1962458c65900e9) (w 0x2403a86270ef2 0x22d60f981f51167 0xfbc45bc4ed0989 0x15fc2be80669173)) (q (w 0x22f639b85369177 0x190445fc7690ba1 0x1ada461c7011183 0xb5c3b488c58efe) (w 0x1ddc32548c78bae 0x2402a86231193 0x233628e80149197 0x14e2311c6230011))) (q (q (w 0x18a432648cf8b0a 0x234632c864d80aa 0x234e2d385a50111 0x19a46ac61f0c31) (w 0x15942b5826b081a 0xaf415f801491af 0x236e19988ba91b3 0x22f246ec4dd00cd)) (q (w 0x156c2e648bd8c82 0x23860f682d691bf 0x1cc2471c0dd05b1 0x51c26348e58c76) (w 0x23a605f82ca91cf 0x1af4475c7570e79 0x23be16b853911db 0x23c607280e31169)))) (q (q (q (w 0x1cb4479c77b0ed5 0x23de1c4852a91eb 0x23e61ad83590111 0x131a47dc2370639) (w 0x10342fb48fd8626 0x24063bf869491ff 0x240e206826300cd 0x1d0a482c2970111)) (q (w 0x15bc2a649078efe 0x91c2b549098a1e 0x241621b89049217 0xb62486c2710465) (w 0x1aec1648375020e 0x190431c86ab0d9e 0x41e156877d0f06 0x22487c48f0909))) (q (q (w 0x244631486270a22 0x14a247fc40b11fd 0x1dfc39b49138a1a 0x1a0c3a586a4922b) (w 0x245e2ed87c08d4b 0x175c479c8f30d59 0x246e24684869233 0x11d248ec4cf0969)) (q (w 0x1ba248fc4550752 0x248632d86e98ece 0x1c14491c76f0f05 0x1bd631e86f4924b) (w 0x246a493c72d0a55 0x6c16549298736 0x24b6157892b803a 0x1a42361c6410d85))))) (q (q (q (q (w 0x7e432d86918ece 0x1e44001878b00ea 0xaec15c801483f3 0x24c6286852a925f) (w 0x122a499c3a30a6d 0x1dbc3a9493589d2 0x23d42eb49378eda 0x24ee3bf877c9273)) (q (w 0x176c301893d8ed2 0x250647286b0927f 0x18dc49349438a56 0x1dec35682ca924f) (w 0x175e2eb876b128b 0x17524a3c6050f89 0x1dac2ea493d927a 0x18fc35a49498c6e))) (q (q (w 0x252e48c82c68d6b 0x1ce24a6c4eb0915 0x249c34b494f8c6e 0x254624785e8924f) (w 0x13324a9c20f0f39 0x1a6a4aac4e707de 0x1d3c2dd49578c76 0xb9a4acc77d0c82)) (q (w 0x82c3ce495b856e 0x1df4302495d85e2 0x109c300495f8c82 0x257c355496188ea) (w 0x245e30f891692c7 0x152a4b2c6050f8a 0x141c28185b70962 0x1ef43dc851506ee)))) (q (q (q (w 0x13cc27488d30f6a 0x1e3430b86190b06 0xa8410944b18f26 0x24aa469c01d0032) (w 0x259e33a86370d5a 0x251a4b4c7790cfd 0x1df43a189650962 0x1c8436986730c82)) (q (w 0x18f43b986770c72 0x18124b2c2d50cf6 0x245c3e2896b868a 0xc7419182ce922f) (w 0x13c43d280890522 0x185c30c833909e6 0x1e3400e801b0962 0xb5a258c12d0f26))) (q (q (w 0x25be1a2896d855a 0x259448b84b10f8a 0x19043be87430d6e 0x19d431b86ad0ce6) (w 0x19dc31c87210da6 0x12c633d863d0ee6 0x243a169c2d312cd 0x1e943d688f909e2)) (q (w 0xb5c3c9878d056a 0x17543e08947066e 0x1dcc258833705a6 0x190431e86b70efa) (w 0x6408886730cf6 0x1e840d280d30036 0x18e43b685d285a7 0x7b43ce44b18da6)))))) (q (q (q (q (q (w 0x19f231ec7b90a82 0x18e43b6467d8eee 0x23e63bf86ce8e87 0xe4c23349178d6e) (w 0x259648a871c928f 0x180a169c2d30f61 0x1c9c33d49239246 0x175408887730cf7)) (q (w 0x25c63bd872c92cf 0x18f6249863d0bc9 0x1ab24b9c93d0c01 0x15044a949758ef6) (w 0x1b424a9c01d0032 0xe6c29b497792ea 0x18dc356892c92f3 0x6c00c81110cea))) (q (q (w 0x25f631c872092f7 0x25ea4bfc2930111 0x18a433f8135034a 0xb4c16880eb0cda) (w 0x14c0be80010f16 0xb4e4ba867480a7 0x6c00c8111059e 0x24ec38e4675803a)) (q (w 0x259a4bdc6010cff 0x259e0d2801b0032 0x84a4c0c9710d2d 0x1ee4150850d124e) (w 0x642f482f10f3a 0xc6a493c01f003a 0x1e924c1c2b706ae 0x4b41918983064a)))) (q (q (q (w 0x4444af86729307 0x1f124c2c0190036 0x260e33a89851306 0x2616286858d0a71) (w 0x14da4c3c50d0a75 0x262e2c689898a1a 0x14c06e89830f41 0xadc18d4983834a)) (q (w 0xc8c18087a5131b 0x260c19b812d0cea 0x69402980dd0f42 0x7c00e893080a7) (w 0x82c1b582ce8603 0x6c00c86950d56 0x24ec395420b803a 0x1a663b786988d2b))) (q (q (w 0x1a7a4c1c59f0c01 0x1cdc4c3469f8c7e 0xc824c7c8bf0c82 0x6940884991828e) (w 0x1df432086731327 0x265600d80190c0a 0x26544cbc61f0f89 0x26662268506932b)) (q (w 0x19043be89830f71 0x1e7432d820b00ea 0xbb4178862d03c6 0x3ac15b82e70cde) (w 0xd141a387a50f42 0x1e44000878b067e 0x26540c0833701a6 0x18f43d04001932e))))) (q (q (q (q (w 0xefc3d4892712a6 0x7c00c869b0de6 0x82e2f284870736 0x82c31d86791325) (w 0xc6a105c01b0032 0x34c10543bf8646 0x1eb2000c0010f62 0x63d88001091e)) (q (w 0x2572105c3010f71 0x11142c682e703f2 0x180419b834706d6 0xadc3e286050a0e) (w 0x19d419287a50c3e 0x19043be87a1003a 0x19dc31c87210ce6 0x44433c863b0d36))) (q (q (w 0x15920fcc0190036 0x6940fc462d8b96 0x1ed422a84b683f3 0x17ec26787ad09b2) (w 0x190438686750646 0x6c00c81110ce6 0x14c06981f9034a 0x600080dd01b6)) (q (w 0x14e39b877f0dd9 0x7e61bb85b50a0d 0x18d603a86350cc1 0x600089670f81) (w 0x7400d82ad0bad 0x18f61d285368baf 0x66c09446618a2a 0x180c31d87848cf3)))) (q (q (q (w 0x1ee4180858d0e62 0x1e2e48a872a8d37 0x1c123c8c77f0e01 0x249423a49538ede) (w 0x265a4b3c60512bb 0x1aac320877d12d6 0x1e844cac2ad0596 0x1e6400e801b05e6)) (q (w 0x6c4ca49978002 0xcdc34d4995803a 0x257a34dc0d305ce 0x1e94355899b867e) (w 0x1a6c15582b70596 0x7400d861f0f8a 0x1a6e4ca87a1132e 0x1f024cac49d0f59))) (q (q (w 0x15b42de469b8d36 0x18dc34b88d28b7b 0x1e7415682cb0d5a 0x6c17982f50f42) (w 0x26542f448d3803a 0x1a6c000879911a6 0x125c2f5469b8f82 0x19043be860a91a7)) (q (w 0x26561a286028c17 0x18124cbc4cf0a05 0x1d5c379499d8696 0x7ee0fd82248de7) (w 0x23724cfc491090d 0x123c44548dd89be 0x10541cc49a1912a 0x269647f83f09347))))))) (q (q (q (q (q (q (w 0x1bda4d3c4090731 0xcfc30346f78eee 0x26ae1d284749353 0xc62311c6250c45) (w 0x24e42934625866e 0x26be2e88820935b 0x1524d8c2230ffd 0xc94163464b8c96)) (q (w 0x69428349b3855e 0x26de1928374936b 0x230439b49b9834a 0x26ee06182c89183) (w 0x26f60cf834306ed 0xb624dfc5970c01 0xd0c07289c1855a 0x1d40fb83ab1387))) (q (q (w 0x22c32c868f0dce 0xe4232cc2730f92 0x107c32c86290dbe 0x16ec1bd83f90772) (w 0x1d4c29c85370b72 0x190431c86b70e6e 0x1e4c2e887690eda 0xed41eb4629840e)) (q (w 0x1ec3e684930a82 0x1d3a32cc09b012a 0xe9422685b9117a 0x20342478811117b) (w 0x19661c486591012 0x1cdc29c81af0c51 0x20842e887690c82 0x18a639685270cb2)))) (q (q (q (w 0x18a232cc4d909ed 0x2074287856f0b0a 0x95c12983788c53 0x271606e847884af) (w 0x232602a88c90d19 0xdca4e3c2ad05b5 0x234403a425384a6 0x30c0d0810a91a3)) (q (w 0x272e0d283789393 0x26d2313c7790c4d 0xcdc17649cd889a 0x143c2b78526939f) (w 0xb5c49186ba93a3 0x2756247880c93a7 0x19ca314c6291031 0x1ffa4ebc6b70efe))) (q (q (w 0x18a631489d983ae 0x11ba4edc1ed0a75 0x133c2fe49dd8712 0xb624f0c56d13bf) (w 0x279606e89e38672 0x149a4f3c4570c45 0x133c23749e9871e 0x27b62cb853893d7)) (q (w 0x8a24a4c9490c51 0x27be04c809505e2 0x16e24f8c44d0b81 0x233c40c49f3889a) (w 0x26404a821f03c6 0x27de15a82d893eb 0x20424fcc5870c01 0xab416d80dd13aa))))) (q (q (q (q (w 0x88c40087fb03c6 0x75c3ff82f105ea 0x178c0e68099012a 0x208431486370d72) (w 0x6943fd49fb9292 0x27ec4fa89d893fb 0x73431486370e72 0x14a2314c81d0a1e)) (q (w 0xb3a4ecc6390e5e 0x14da4fac323017e 0x1ac44fa49fb8b2e 0x143c29487310c76) (w 0x14a24fac629103a 0x18fc36c49ff8e56 0x280623180d08c7f 0x27d640e856f13e9))) (q (q (w 0xdd2501c9390a51 0xcfc3024a05834a 0x28261f984cc940f 0x17f2505c50f0a51) (w 0x15c3cb85811402 0x27d4082805b00b2 0x280619185fc93eb 0x1cb4294856d059e)) (q (w 0x17443b586370d5a 0x143c24e84631042 0x15bc2944a0d817e 0x1dac31b872d141f) (w 0x2032508c50f0ba2 0x20744fa87fb141a 0xbc417449f58c52 0x284e19b8604941b)))) (q (q (q (w 0x14da50ac4d908dd 0x11342804a178b06 0x286e15085ba9433 0x16c2b384bd07e1) (w 0x7242e64a1d80f6 0xc3412481c7143f 0x18542fc85f7143a 0x287603c80590c2e)) (q (w 0x1da2510c0dd08ed 0x6942814a238f22 0x289e0eb82ca944b 0x1c04320871d0a05) (w 0x3740d284771453 0x84615082109457 0xb3a516c1d71261 0x25f43b64a2f83ae))) (q (q (w 0x6942ea850312fb 0xed41cc83d69463 0x1ec3e6805b0f2e 0x1d72519c09b012a) (w 0x147a51ac7030ef6 0x1d6c2e44a378026 0x1c9c35f475b8c82 0xc941834a398e12)) (q (w 0x14340f985389477 0x28fe07a8128947b 0x2906320877d12d5 0x1dbc39d48bf917e) (w 0x1aea522c7831487 0xb5c3c186bb8ede 0x1d72523c34512d6 0x172429c894f929e)))))) (q (q (q (q (q (w 0x7b429c4a4983da 0x15043ff850d1497 0x28644be85d0949b 0x293e45f882092fb) (w 0x149a490c92100e9 0x1e0c3004a518ada 0x295639d863914a7 0x200252bc58d0c01)) (q (w 0x14aa4c6c805131a 0x157c1904a5983ae 0x29760eb891294b7 0x11b252fca370b99) (w 0x3d44cf4a618712 0x29962c1861694c7 0x1cdc16b8539066e 0x1c8c2804a678d6e))) (q (q (w 0x2982534c7550c76 0xe6c50b4a61817e 0xe2440e83d5143a 0x2974295856d0ade) (w 0x187c04d809503ae 0x1aac32087370a1a 0x18ee358863b0e62 0x20142ab82b70631)) (q (w 0x1cc619183250bf2 0xc84386812d096d 0x173440286410abe 0xaac2e382af0d9e) (w 0xbdc39882c706f2 0x299a398c105034a 0x7b4156820d1202 0x1fec17988011203)))) (q (q (q (w 0x81c30f82a10e62 0x285e15682c68e63 0x1e430987310b59 0x2012309c81900f6) (w 0x240440083571366 0x75c30986170542 0x17a428685470c76 0x2064103861f0bca)) (q (w 0x184e24784e9102a 0x2c431dc39508d9 0x1f3402d879701fe 0xec4243473180ee) (w 0xbd42a082f10e62 0x17a42f286130ffe 0x1ec3e6861f091e 0x1cc628e890a8c27))) (q (q (w 0x1614192881d100a 0x206428685370b06 0x31c00a82ad0592 0x120409183f1017e) (w 0x1f3402d87970736 0x13a404b809500f6 0x1da432087371002 0x174c3b586370d5a)) (q (w 0xce440246ad9042 0x173415588d905b2 0x544e8881d0a3a 0xf5406980ef0712) (w 0x1f343cb86ad1236 0x1adc400809b012a 0x18dc39687690c82 0x1c8450c88090ed6))))) (q (q (q (q (w 0x20842e9876d0c72 0x1ab6267880d0c26 0x1ab446cca310ff5 0x133c40686131042) (w 0x1c8450c8809091a 0x20842e9876d0c72 0x1ab6267880d0c26 0x149c480c5b10a01)) (q (w 0x1cdc39687210a6e 0x1db432086370c72 0x174c28687690ed6 0xf6c1c4839b1032) (w 0x26c04a848d07ba 0x133c40686131042 0x1cb617788d88c6f 0x242e2c285150a6d))) (q (q (w 0x18dc356872d0a89 0x184c410897d1012 0xf5231bc80d099e 0x4ac24086ad88ca) (w 0x26c04b80950252 0x18dc46c880d091a 0x184c410897d1012 0xb1a309c80d099e)) (q (w 0x136427d463783ae 0x1cb6406807b00ee 0x3d446cc2f30251 0x206250ec097012a) (w 0x184c3964a678b1a 0x1cb62c689728c27 0x1dfc3a74a6b9032 0x16e4537c77d14db)))) (q (q (q (w 0x1ec03b865894e3 0x1c72309c613101a 0x1ab409146598f22 0x29ce05f82c88d5b) (w 0xb2253ac4d91019 0x18e631c80bf0d5e 0x202253bc1471411 0x1fec069839b0d5a)) (q (w 0x28c423b847512fa 0x26c04b809508aa 0x34c4e04a79899e 0x1c0453c8811090a) (w 0x174c3b486410d6e 0x190640083370c26 0x142435bc7270e49 0x29ee33f850294f3))) (q (q (w 0x29f63fd84cf1461 0x1db43b787211449 0x29fe0d285088edb 0x1cf429b4a81889a) (w 0x11d43838a838eae 0x2622543c3a5150b 0x2062544c7570e7a 0x1dbc3828475074a)) (q (w 0x115422685010e42 0x126424788091022 0x29f62678a7d1042 0x1274404897d1041) (w 0x133c2728a7d0936 0x29f640a805700b6 0xb5a32dc65b00e9 0x282a545c2d911e2)))))))) (q (q (q (q (q (q (q (w 0x252640e856f1292 0x28841a28a3905b1 0x15bc5054a8d81ba 0x2a461d28988951f) (w 0x2a4e1d2844d0779 0x16fc54ac7570ea9 0xe6c23a4a978f0a 0x161c53889f89533)) (q (w 0x52c05b848494e3 0x200440282b70636 0x1dc02b8345067e 0xcfc4c64a9b866e) (w 0x20624c6c337068a 0x1e0c3b7873b1316 0x2a6c241839b0c0a 0x2a7652a898a9537))) (q (q (w 0x4b44c64a9f8b1a 0x1c3c3c384b70c0a 0x1c7c392877b0e4e 0x299c300472588aa) (w 0x177c09589fc9543 0x15043ff82a106ee 0x2541ea83db08ca 0x202454c809b012e)) (q (w 0x12dc096898d1432 0x1dfc382870f0d9e 0x1e043be876f0ef6 0x11543928aa10f06) (w 0x20942f98a7d099e 0x1812382c8150c3e 0x2042392c98b148a 0x187c41287051536)))) (q (q (q (w 0x1c1653e86130be6 0x26363ff854107b5 0x16ec22682a11012 0x1e143ab87550b72) (w 0x163439286050736 0x27f604d80951032 0x201415b88df0631 0xcdc1a2833f1002)) (q (w 0x17e42b6858113fa 0x140a46fc05900b6 0xde436c86db0e52 0x1fec3ff81a50542) (w 0x1b662f482f305e2 0xa843fd82f50ffd 0x27f61ba8373034a 0x1df43bf86cf0bd2))) (q (q (w 0x1b64400834512d6 0x29f426788df0646 0x2a5436a46d98e0a 0x1d5c39185088dab) (w 0x16e43fd8755034a 0x20242a3844d05ea 0x1ffc3978a5c8efb 0x1d4c50d48df8a82)) (q (w 0x15043ff88df0ede 0x20642f285e90efa 0x293405f863a8efb 0xab4357873b0592) (w 0xd5c36988010ede 0x17e4191833513fa 0x1e5c02d877d0ada 0x160c19b805900ae))))) (q (q (q (q (w 0x18642f485e51032 0x1c1436c88250c2a 0x18ee53e8613099e 0x1f3403d83b507b5) (w 0x173236cc09b012a 0x190417080fb119a 0x160c2c2861d103a 0x1dc43ab873d0a6e)) (q (w 0x1e5c3e6850d0ba6 0x2094241839b090a 0x205431d882114d6 0x184e40c861314fa) (w 0x11dc1cd80d30d59 0x1fec3bf870108ea 0x17443b688090ed2 0x184c408845512fa))) (q (q (w 0x254267863b1042 0x29f440a809b012e 0x29d402b805b09ca 0x18ee05b831a8c27) (w 0x24ba320ca890ee1 0x89a356c7970f9a 0x2ec0a4470585f6 0x1db62b083208e7b)) (q (w 0x1b02320c6410ba1 0x1e0c30246c18db6 0x23362c189888efb 0x1332378c76f0de1) (w 0x2a0c3c248df8ac2 0x19de3b78676925f 0x1c2439387870c01 0x29363b7872e93fb)))) (q (q (q (w 0x173253ac2a11395 0x75c2944a7d856e 0x1702397c76f0e5e 0x2a262b68a838542) (w 0x244a54cc61f0c29 0xd5c1764a9b839a 0x2a9615782c69547 0x19c2553c3370c39)) (q (w 0x1d4073865d0e96 0x8c013846e81cf 0x172451a84748ce3 0x14dc3c58526946b) (w 0x226c24c88768f17 0x2aae4a082c69553 0x14da32bc7770cad 0x253e1d285c9129e))) (q (q (w 0x227a4c0c981041d 0x222556c50d0a1e 0x2aac52e4aaf8fea 0x13cc30c4aab83ae) (w 0x10442fb4ab186be 0x2ad6247846a9567 0x2ade15782ad10a1 0x11b2169c2d30591)) (q (w 0x25fa55cc023004e 0x1cfc29b497f806e 0x23be28a88ee9577 0x17221dcc3b90a01) (w 0xce416b475d8eba 0x121255fc2b5157b 0x2b060b581a70316 0x2b0409483cd090d)))))) (q (q (q (q (q (w 0xcd2560c2f301ea 0xf72561c06300ca 0x19a10bc219042e 0x241210cc4e309c2) (w 0x248c39d4ac586aa 0x1744511847a9247 0x23e43804ac7874a 0x1c060d28a2106ea)) (q (w 0xd8e1b2808306c5 0xd960c98197121d 0x9ac0b388ff00cd 0x17ec47cc4c7098a) (w 0x1842c04ac989b2 0x1cec29c4acb80c6 0x1ddc372473b8ede 0x2b362b685c08dcb))) (q (q (w 0x2b3e03a86570c85 0xc8418c816711ad 0x2b4e286853895a3 0x220a56ac5c308f1) (w 0x29b439b4ad788aa 0xf52536c5b90e6f 0x2b5429b4ad9887a 0x2b661cd8ad895ab)) (q (w 0x2b6e14d81e3043d 0x18ea56ec4e90c39 0x91c18c463b857e 0x2b8606e882e95bf) (w 0x2b8e022849f0251 0x17b20ddc1bb03bd 0x221a2f6c541093e 0x1de436f4ae58ade)))) (q (q (q (w 0x2b9e2e38a208dbf 0xc62574c32314e5 0x9cc16b4aeb8646 0x1d9c3704aed84ea) (w 0x18b631683188dc3 0x221a313c6270011 0x1c8a577c50d0a9a 0x8a23aac7550eae)) (q (w 0x115423a4af18536 0x15438d865295e7 0x2bd60af82c88ca7 0x2bde140827f05ad) (w 0x92a56ac3a515a9 0x195c03a4af984c6 0x2bee11f83188caf 0x1aba3a2c77b0e89))) (q (q (w 0x1d5c3a446af8ede 0x2bf653786028e93 0x131257fc3ef0ad1 0x9741524b0187de) (w 0x269e01389a684bb 0x772581c40907e5 0x940ef41dd804a 0xe56013839483bf)) (q (w 0x80a1ccc0270731 0xdc1024203806e 0x69e04b81a6840b 0xa920f0c02503c1) (w 0x8c06842a58132 0x40e01a810281a3 0x3fa080c0350201 0xe448240ff806a))))) (q (q (q (q (w 0x2436127890c920b 0x6aa024c0330091 0xcc02341ab812e 0x6a604b81a8808f) (w 0xa9a154c0990551 0x8c06742a78132 0x33601180cc819f 0x114a227c09b089d)) (q (w 0xcc02544538136 0xe5e01383968097 0xeca1d8c0390761 0xe41da43b38072) (w 0x114604d8450876b 0x28724d1c0271345 0x26412e4a1d892e 0x6ee12f81ba84bb))) (q (q (w 0xfa021c0190085 0x64020403f8032 0x97e00f83908083 0xeaa1c8c0310759) (w 0xbc0fb43ab8062 0x3ae01680ea83ef 0x3a2062c01b0189 0xbd457140e9805a)) (q (w 0x2b1601c8ac4875b 0x19822f6c2f50bd9 0x2ec52f46618b0a 0x22d601788b494bf) (w 0x1e2a478c02d11e1 0x18ac004478b8a1a 0x18be31780088c57 0x22318c6310011)))) (q (q (q (w 0x194402a40098c66 0x193e32780548c67 0x1d202ac65500a9 0x197c03a46518cba) (w 0x2be33180ae80eb 0x60a0b1c68502c5 0x1a1c0c146558d12 0x60e34581828cbb)) (q (w 0x1012141c6a90505 0x1bf421444058df6 0x117e37f845e8853 0x172232fc7610b91) (w 0x1d8c2e446638ebe 0x17263b285c88d0b 0x1c22202c7570809 0x1c9c38946878e4e))) (q (q (w 0x2be39380ae8d13 0x10a20b1c72702c5 0x1b6c36444298e4e 0x60e36d81828d17) (w 0x1972354c77f0e19 0x1dec362465d8efe 0x1b263bd870e8d8b 0x198a36dc77b0eb9)) (q (w 0x1ddc34646638ede 0x1a863bb86a08d1b 0x191a333c7790ccd 0x1d9c33446478ece) (w 0x19be3b3866e8cd3 0x1922315c7670c55 0x1d2c31746498e96 0x18ce3a586328c5f))))))) (q (q (q (q (q (q (w 0x18c2328c74b0ca1 0x1c6c03a46318e36 0x26366800880eb 0x5202ac6cd00a9) (w 0x20400a4035806a 0x1b363c680148103 0x52014c0290029 0xdc00a40338066)) (q (w 0xe601c8014806f 0x5203ec07d0029 0x1f2c00a407f80fe 0x1bf63e680148df7) (w 0x5237fc7e90029 0x1f4c00a47098fb6 0x1c3e3f680148e1b 0x52389c7cf0029))) (q (q (w 0x1fc400a471b8fbe 0x1d2e3fc80148e4f 0x523abc7f50029 0x1f8c00a475d8fae) (w 0x563f380148ebf 0x222007c00f0111 0xac02140118022 0xfe015803e8087)) (q (w 0x10a020c02b0081 0x23401f4043811a 0x1060468040807f 0x11a024c0210091) (w 0x8402540478042 0x226142825c8097 0x1b32012c0250375 0x1e3c01441bb802e)))) (q (q (q (w 0xce01080328053 0x1bf212ec7950df5 0x1edc37f42858f2e 0x1bee3d387088d9b) (w 0x1c3a37ec79f0e19 0x1e6c38946ff8f76 0x1c363d5871a8e13 0x1d2a387c7bf0e4d)) (q (w 0x1f0c3ab47138f8e 0x1c9e3d1875c8e37 0x523a5c7af0ebd 0x245c1b940158f66) (w 0xad419c81ed05ae 0x1d7619c83728eaf 0x246c09383c708d9 0x126c2f580f51582))) (q (q (w 0x18de15786368ebf 0x12f43b0c39508cd 0x18c0a4476387da 0xd401b82ea8ecb) (w 0x3ec17342c18582 0x11b40b884668ecf 0x71c1f8856a8edf 0x12e04a804a8eef)) (q (w 0x4023bcc1950205 0x1f427e477b832a 0x21427a477f8102 0x20c27e44f589f2) (w 0x1e3621c85af09f3 0x1e5e226803d0781 0x1c3c3d3c50f0a4d 0x1efe4b588508f6f))))) (q (q (q (q (w 0x152a3e1c1910291 0x281c3df47cb8b0a 0x1f3628a89ec8f7f 0x121a3e7c4350769) (w 0x13da3e9c039006a 0x52a3ebc07d0102 0x37423d47db8322 0x1f8e19c83068fbf)) (q (w 0x1f9e225844511a1 0x159a3f4c24715a1 0xad416b47ed8472 0x18de19286368fe3) (w 0x1fd62ea899b0ed1 0x22c23fcc45508ed 0x258c31b496992d2 0x14344474963867e))) (q (q (w 0x27b631586f89337 0x1b6c560c50d1109 0xe4400486ea95a3 0x18da571c0310846) (w 0xabc2e48b058d6a 0x2c262b685f6960f 0x2b8a585c6db0f01 0x179a586c50d0a26)) (q (w 0x25a409a4b0f85e6 0x2c462e9889a92d3 0x1d5a589c2af0db5 0x4436647578542) (w 0x17a240ac815001e 0x141a58ac2f3093e 0x218258bc093011e 0x19a43274b198672)))) (q (q (q (w 0x2c7615083729637 0x18dc19289750da2 0x2c8606282c8963f 0x17a2591c1331195) (w 0x19aa592c49d05e6 0x1b6a593c0c50c5e 0x1fd44264b298a1e 0x246431b4b2b92c6)) (q (w 0x2cac454884f165b 0x2cc62e582e6965f 0x1a02599c34b05b1 0x5dc09b80c50cd2) (w 0x28141ba81510142 0x2a1a0a8c2c9060e 0x18fc3c44b358a2a 0x2ce63028a05166f))) (q (q (w 0x139259dc6591431 0x113443d4b3d82e6 0x2d0615085be967f 0x117422d81311165) (w 0x2d1607a82e69687 0x13445a3c4470a01 0x2d2e24884669693 0x22ca5a6c3250591)) (q (w 0x1b6a5a7c1eb03ce 0x2d4e28d8b5188b6 0x12445aac0f50909 0x14ac53082ca96af) (w 0x1cd2530c97112ea 0xbcc4304b05960a 0x2d664e5875d1076 0x23425adc1d714c1)))))) (q (q (q (q (q (w 0x17925aec8170fd6 0x11345384b5f891e 0x11743154a718ade 0x2d8e50c887296c3) (w 0x22ca345c68b0f11 0x105c1ca4b658a32 0x11ac237849916cf 0x2cc3e14b6989b2)) (q (w 0x5bc03388ff0996 0x9ac3388ac916d2 0x2b2626c85fb0bee 0x17e25b4c4311605) (w 0x23e42fb4b6b9176 0x19a432d48f98bf6 0x1c6426a4669818a 0xc940a84b6d80aa))) (q (q (w 0x1e0c35782af067e 0x1e2431f87810d8a 0x75c48c8aa482a3 0x2dc633380c496df) (w 0x16e22bac5750a99 0xf0a5b9c5790896 0x3c01b4b75807a 0xc940cf837496ef)) (q (w 0x147411e856496f3 0x2df64bb82c896f7 0x22421eec49307b9 0x1a9411a4b7f8a1e) (w 0x287440846a5826e 0x1b6a50ec8010ff6 0x9fc10643818702 0x143c452427784ee)))) (q (q (q (w 0x23404882129703 0xae415d87129707 0x25d43688a74970b 0x27fe3ad89fe970f) (w 0x18125c4c6970419 0x29c0754b8b8f02 0x24462898910971b 0x197a4aec95d1305)) (q (w 0x125c5aa4b8f91d6 0x73e0e788ca9723 0x2e4e359867b0219 0x21544178b911101) (w 0x64000810c972b 0x1274418410d8036 0x110c2834b97891e 0x2e6e2cb88a09733))) (q (q (w 0x27c5cec45908ed 0x2e8658d80c4973f 0x1c6a5d1c5d70f41 0x4437e4ba58022) (w 0x2ea624e85e8974f 0x2eae0c0817b021d 0x2eb622183a10781 0xb025d7c58d1109)) (q (w 0x3d417382b90576 0x231e0f688c69763 0xf02599c2b51665 0x25d45134bb3807e) (w 0x192a513c5d50ed6 0xcac4dd4bb596e6 0xcac57a49bb855e 0x1b143684af5855e))))) (q (q (q (q (w 0x2ee621383bc976f 0x2eee0b280b30199 0x14025dec20105c9 0xfec2814bbf87fe) (w 0x64426543fb8a0e 0x2f0e5dd84ca9783 0x17325e2c12f096d 0x2f2615c8bc78a3a)) (q (w 0x2f2e22485710b71 0x113450c815b0a0d 0x2f3621a84fa82b7 0x18fc5e7c33f1371) (w 0x134c5e24bd18f12 0x2f4e15d85cc978b 0x131a5e0cbc10989 0xe525eacab51776))) (q (q (w 0x2f445034bd7878a 0x188c5a9823497b3 0x2f6e06286650d42 0x2c725eec50d0cc5) (w 0x1aa438e4bdf864a 0x141c06986788d53 0x236233cc45508ee 0x4a246cc0f5092e)) (q (w 0xeaa5f0c0f5092e 0x257c36746e78dce 0x546255815097c7 0x211428684550db5) (w 0x1ffc179875f1092 0x6cc1288bda8ebf 0x291c55282c904f2 0xc1c099812f060a)))) (q (q (q (w 0xabc192833f0d8a 0x121c1b28bcc97b7 0x21145ab8bb101ea 0x12c420844d0cf2) (w 0x2f6c41e82f30ebe 0x209c24e8151108e 0x254c35b863f179e 0x1e043c387890d5e)) (q (w 0xabc17f86050f06 0xcfc3e8879f0f3a 0x258c42189631656 0x19e604987e682a3) (w 0x260a3afc45708e9 0x1e7e2cf83a3125e 0x132a497c44d1081 0x2cae03389838812))) (q (q (w 0x11aa5d8c4d908d5 0x27c0744bcd8922 0x2f96246846697b7 0x2f9e0d1815f0a05) (w 0x18aa5f4c39d0ebd 0x10042dc451b8a36 0x18fc39444018896 0x2fb60d280c497d7)) (q (w 0xe245f7c4d908cd 0x115424e852b113a 0x2fc623b888b0b86 0x2fc25f9c6470c9d) (w 0x2f84175889501a6 0x218441d819b066e 0x2d641b9803b03c6 0x8343ae89cb06f2))))))))) (q (q (q (q (q (q (q (q (w 0x255c3c886d10426 0x1ac4355897511ca 0xa8419281d70c6e 0xe941de4b59909e) (w 0x5445ac8b2e97c3 0x131c5dd846e965f 0x2fc6204839496b3 0x79c29c4bf588ce)) (q (w 0x7b43f841e78a32 0x2fe60d2837697ef 0x11d25dec2b91779 0xe945fdc5370b86) (w 0x2ffe28a86da97fb 0x2e0a600c98b1109 0x2442df4b8383ae 0x239432f4c038126))) (q (q (w 0x1a5634a89f8980b 0x163444f4c0793a2 0x2a3a604c60113f2 0x254c5fe4a8f83ae) (w 0x23945474c0b9486 0x9ac19a4c0d8d62 0x304614e8372981f 0x304e099812f0189)) (q (w 0x1a6c4958b930f31 0x8d25c9c01b0032 0xb22128c1b104a2 0x30562ea88f391e6) (w 0x119a60bc2510609 0x10d41d84c198712 0x11c260ec4871837 0x189a60fc023004e)))) (q (q (q (w 0x4401a4c2188ae 0x30961c98be49847 0xb22467c515119d 0x11e2613c0c10566) (w 0xb6a614c457073a 0x3fa615c2d904fa 0xac436d4c2d831a 0xac43314c2f8a26)) (q (w 0x30142934c318a26 0x30d61fb825e9867 0x286a61bc3570631 0x30ee4d48c3994de) (w 0x14a461ec5c5058d 0x310652686af187f 0xb6461583430cad 0x143c6028a8e9887))) (q (q (w 0x31164b88750980b 0x30642934c479436 0x6cc1194c198a16 0x24dc2e94c4984f2) (w 0xc82626c5b91897 0xc7a627c31b04c2 0x1b6c35c4c5182d2 0xccc20b806698a7)) (q (w 0x13642fd85f70662 0x105c2fb4c559592 0xb6262bc21900ce 0x315a62cc33918a6) (w 0x22ca62bc3310666 0xf0262dc3a70752 0x764505405380a6 0x31760c581a69417))))) (q (q (q (q (w 0xdd262fc1890c31 0x123c55c4c6197d6 0x319633887ae98c7 0x140a633c4310995) (w 0x15042f54c698336 0x31b659d89aa98d7 0x31c622a8c6f8dfe 0x136424c86cd0f56)) (q (w 0x2c0068c65099e 0x69a632c7af0f66 0x61e0958127030e 0x8c632846d0f5d) (w 0x1b4c1b94c65804e 0x31060eb82a11882 0x8323aec2a10eb9 0x318c3d74c7383da))) (q (q (w 0x832632cc6518eb 0xbd42f44c778542 0x141a63dc49718f3 0x144c3114c7d8d6e) (w 0x12c41ba4c7f8a22 0x1efa640c1a50963 0x66c0904c83927a 0x840c34c8581a6)) (q (w 0x69a643c05d0046 0x280a62fcc5d18be 0x174438d4c8983ae 0x3196006800b18ca) (w 0x1c22645c34505ad 0x28543a54c8d834a 0x3400584550d9a 0x1d2a647c0270046)))) (q (q (q (w 0xadc37d4c918ce2 0xb1a649c727067e 0x2ae264ac1d9065a 0x11342844c978922) (w 0x2c2678c909933 0x2bdc2dd4c91801a 0xc441244c9b853a 0x327e28687ba993b)) (q (w 0x12443d58a810e11 0x1d6c6478015091a 0x2ae423784cf193e 0x1da415580270046) (w 0x2c63287730d6e 0x2802632c7af001a 0xcbc1ba4c8f8ada 0x12542424c9f8346))) (q (q (w 0xa7457b85be9943 0xddc0ac837295ef 0x2de619e8b7882b3 0xec2651c50b0b99) (w 0x22ba652c48b091a 0x4b418d4ca78a1e 0x32a630284b7066e 0x32ae01380231429)) (q (w 0xd3e1a780d905b1 0x92c2ab89970bed 0x1f6c27b83210106 0x186430b86fb0872) (w 0x1c8416c83370672 0x1c2c4a9861f0d82 0x115454684770f8e 0x3743a58cab0d9a)))))) (q (q (q (q (q (w 0x174006800b08e6 0x1e8c1568c6500be 0x31d400a4557834a 0x155e006800b0aae) (w 0x155c38d8c911461 0x1bfa2abc00b001a 0xc6c37d47db8a1a 0xb640c98339151b)) (q (w 0x2c0698103031a 0x11cc1568c65001a 0xce44db4c918f46 0x288e51189aa936f) (w 0x18620e7c1d3039d 0x48c08187790326 0x9141ac832083a7 0x32be14b8368995b))) (q (q (w 0x1eba5f9cbf3007d 0x325e2ab879b192e 0x3162658c2450641 0x31742424c59855a) (w 0x8c01084910246 0x2a32659c7af00ba 0x2c1ba89b70646 0x2a363d18c65001a)) (q (w 0x66c4628c910245 0x842ea84b10ed2 0x1ecc2ab879b0046 0xc943d18339192e) (w 0x17c02e82ff066a 0x187c62f81d280bf 0x17401180210016 0x74e64b85570f36)))) (q (q (q (w 0x340e9805f0e35 0xfc5d6405f8016 0x19ac32b864903a7 0x192657680c50cca) (w 0xb641b9809f0412 0x18fc55282c90fe2 0x67c4ba86f3118a 0x1dc43b487750346)) (q (w 0x1eac2ea84b10ed6 0x17c24e849b0e36 0x2c19c83250e96 0xab43ca878f001a) (w 0x325c3d985570f36 0x19241b9405f8f46 0x155c3ca878f0592 0x1dc4379876b12ea))) (q (q (w 0x38c4e187750c7e 0x17543b488c505b2 0x325c3d987a3055a 0x22c40f7862a8413) (w 0x193432783a1073a 0x1b3422a8b4908ea 0x2c104832d1956 0x1e543c7800d002e)) (q (w 0x270c3b986b70f22 0x231416c80e305ae 0x1e8c15685d50ed2 0x12c20f7cc970f66) (w 0x2a32104c32f0346 0x66c0d38189030a 0x81c17c8121073b 0xb64069820903de))))) (q (q (q (q (w 0xab402e80230042 0x1da446285570f36 0x1c6c2ea87750c7e 0x7be3d1800d0016) (w 0x69c0c283bf0591 0x34c0718121018a 0x319402e80230042 0x1bec2ab879b055a)) (q (w 0x25d4005800d00be 0x325c3d985d50ed6 0x32ac366405f8f46 0x7945ce86268413) (w 0x1e3c00b82db1852 0x1da43c888c5055a 0x325c3d9871b0baa 0x796005800d0f46))) (q (q (w 0x17c1978be70591 0x25d4156866703ca 0x17543b986b70ed6 0x7bc19b87a30e36) (w 0x81c17c800b001a 0x2e64642847a80bf 0xbe402f88b10742 0x1e3c0118021040e)) (q (w 0x1e442ab879b0f2a 0x23144e187730d6e 0x1ecc38d85d50ed2 0x340f78341192e) (w 0x326202fc7a30016 0x79619782c902be 0xcb432684470a0d 0x5c0f280c50592)))) (q (q (q (w 0x2c8200bc6670f2a 0x199c00b81a306da 0x19140e988b0802f 0x25d43ca878f002e) (w 0x1adc3b886f30ed6 0x11da00bc5d50ee6 0x17c00b845901c6 0x126c3d581ef0682)) (q (w 0x1e442ab879b055a 0x17543b488c51386 0x1ecc006800b0e36 0xb1a00bc7a3192e) (w 0x94c163405f83a2 0x5c3d741d3865a 0x34c1ce8122802f 0x174011802105b2))) (q (q (w 0x1e8c2ab879b055a 0x32442f9861883df 0x18fc0f783370ef2 0x17543b488c50eea) (w 0x307c38d8c970f66 0x5c005800d0e96 0x94c634812284a7 0x5c3a58c1f099e)) (q (w 0x1c6c2ea87730d6e 0x155c3cd80230042 0x317a00bc00b001a 0x2352129c05d0c3e) (w 0x325c08187790326 0x1eba1b6c0170016 0xdb4091839d893a 0x8c2ab879b0042))))))) (q (q (q (q (q (q (w 0x16fa00bc01704a6 0x22fc38d4253889a 0x1aec3c1896a86db 0x155c1ce879a877f) (w 0x1e8c006800b06da 0x1f1a1b6c0170f8e 0xe763d1801712d6 0x5c3e383bf0f45)) (q (w 0x1e2431f81ee877f 0xd141b683bf073a 0x5e3d180170f8e 0xdca0f7c5b706f1) (w 0x23240fb436d84e6 0x6d40d782c6873b 0x9f613e836c836b 0x28121b6c68f03ed))) (q (q (w 0xa5410143bf866e 0x192614982028aaf 0x18723bcc3570c39 0x61a3c7c5a509da) (w 0x1740118021093a 0x69c0c482e68f2b 0x5c632805d022e 0x34c3fc820880bb)) (q (w 0x1da43c8805d0242 0x321c24887b30baa 0x3400580230042 0x1adc4cb86708043) (w 0x1c240d285db0ee6 0x2c006802100bb 0x45e19b82e68043 0x2c00680210e35)))) (q (q (q (w 0x254c4d587ba8043 0x19c439089988ce3 0x1b3424c84550f56 0x69430f8cab0bd2) (w 0x1e543848c630f66 0x19c6005800d0042 0x11dc30280d3022d 0x1c8438e89531276)) (q (w 0x45e22a801718ca 0x113460f84990e19 0x45c2818507099e 0x1ecc0d28cab0d9a) (w 0x1f1c3ca870918c6 0x3400580210ce2 0x45e1918a048043 0x180a010c0210f5d))) (q (q (w 0x3f417646718b2e 0xc941578aaa8f2b 0x1e8e63a82fc8f37 0x5c3d180f51965) (w 0xcf40c147a38042 0x27ac51841838262 0x1c3455c849b0e12 0x9c01184551356)) (q (w 0x824006800b0e36 0x1c6c2e887690f22 0x343a587a30f66 0x28a423a42098016) (w 0xe9465586cd08aa 0x69426784990f56 0xbcc384846f1572 0x9c011874b0412))))) (q (q (q (q (w 0x340058021002e 0x122a011c7a30f66 0xbbc02e40278762 0x8401182f10e36) (w 0x2e006800b002e 0xb3a006c3a515e5 0x264a00bc32d03b2 0x2c3d740218086)) (q (w 0x8e0c681008017 0x42a005c00b0f75 0xac4165405d81ba 0x2a8c37d420983a2) (w 0xaac15682af0e4e 0x1e8e0058037006a 0x14e23d5c0db08ed 0x11ba13bc1eb04ee))) (q (q (w 0x1ebe26c85fd15d2 0x1bfa3d9c3490c11 0xab44a547bb8b1a 0x22fe0b4814a8f8f) (w 0x1394232846307a9 0xd14649446382e2 0x23560b381489193 0x1f4a47ec4c711fa)) (q (w 0x188427e894b891e 0x265e005807d0102 0x27ae19182ab14e5 0x88a546c49b0729) (w 0x6941e783790536 0x2a3438484a705fa 0xdc0198ac30582 0xb1c0e687750c7e)))) (q (q (q (w 0x17443b589750646 0xb0600582ab0e36 0xcc418983331655 0x11bc23582c10016) (w 0x17443b5897513d6 0x187c49a86110e36 0xd401c8285132e 0x1f42fe88fd0bee)) (q (w 0x24644f542c18016 0x27ae13382a491fb 0xfc2546c2611939 0x27443874aa38812) (w 0x1dac4b88aa30ad2 0x23f423783890ba2 0xb042e580810e36 0x2c03f85fd151a))) (q (q (w 0x2a361d286fe91fb 0xcc41d681510df5 0xe4c03381a7019a 0x1264235846702de) (w 0x1c4c03e8035050a 0x2a3423a4aa38016 0x11544a98aa30e1a 0x122c30380150f06)) (q (w 0x1c4c4cb87bb1192 0xb0436688fd0c3e 0xd401c85f70bfa 0x133c63742c18016) (w 0xb0426c86cd08aa 0x17e430f87128c0f 0xde45fc83231192 0x69428187290c7e)))))) (q (q (q (q (q (w 0x1bf415081230e12 0x118c24c83db0a82 0xe401986070e1a 0x113c26c84cf006a) (w 0x1f427081a70102 0x181e00582c109c6 0x5247ec00b1295 0x48a303c8fd0c0e)) (q (w 0x118c646894b8936 0x2864281870d0336 0x133c01a80390066 0x204270844f09b2) (w 0xb042e887730d6e 0xb0600586070e36 0x118e47e897d0e35 0x133c2318c710029))) (q (q (w 0x3022231c4d90d9a 0x161454c87131872 0x150437f85ad0dfa 0x1fc04084990bca) (w 0x138c5b5870f0ada 0x118c386891b0fae 0x17d426c80350072 0x2c16085ef050a)) (q (w 0x181c457871a8c0f 0x1c3448d801508aa 0x1b34387850f08c6 0x17d426c84e316d6) (w 0xd401c82850bde 0x118e00582c10556 0x119c237849b0199 0x2b2c303c3930beb)))) (q (q (q (w 0x149a4cbc26b0b02 0x2a361c487db8fb6 0x316c31185911769 0x11d406b86ff074e) (w 0x131c0ec86cd0ff2 0x5943d582090596 0x1e44546846f017e 0x1da44b88975152a)) (q (w 0x1744384876b0ee2 0xa412e81bb0936 0x54231856d0556 0x53c01a80390916) (w 0x2c14282c11176 0x1dac4b887da9547 0x119c55cc3890baa 0x118c160856d1546))) (q (q (w 0x2a8c653870e9547 0x2ca43874aa38556 0x32c2534ae98556 0xd401c848b0b9e) (w 0xe5423784670016 0x1dac57488bb0afa 0xb041428aa30ba2 0x11ba551c00b08c6)) (q (w 0xfcc45d81651572 0x1b3426384c5081a 0x2041428aa308aa 0x5423182c10ada) (w 0x2c01a80390916 0x2c040844e9547 0xa844648bf89573 0x187c2a087130dfa))))) (q (q (q (q (w 0x18fc3b885d10e36 0xf6c3ed873511ca 0x5bc38485fb1572 0x15b401c80330196) (w 0x105c1ca838908d6 0x2c160846308ce 0x69c09480cc8fb7 0x1f401a80330bbe)) (q (w 0x24e44e848c98016 0xf6c464871b1273 0x265c38785fb1572 0x105c1ca87db1176) (w 0xa1423584670712 0x118c16080390066 0x53c06647db8016 0x28c412b83ff16da))) (q (q (w 0x149c384846f034a 0x1434489849b079e 0x1f5c25586ff0a86 0x15b412e81bb08e6) (w 0x18fc3b5897108c6 0xb0455185d10eea 0x1f5e00587db0e36 0x1f5c00a891b0a85)) (q (w 0x1f5e00580350072 0x11bc464c16f0199 0x17745b385fb132f 0xb043eb8499093a) (w 0x19823ebc7db08c6 0x5438d8aa39182 0x334387899f093a 0xd4142816f1176)))) (q (q (q (w 0x1c3401c86ff0fb6 0x118c1608b6708de 0x16144f94ae98016 0x15b414288bb0e1e) (w 0x1dc454a870d0582 0x2bb600586ff0ba2 0x297437e82a50445 0x244c0e68aed00c2)) (q (w 0xcc2e8876b12e2 0x1f5c37f856d00fe 0x2bb600582c1006e 0x6944c589650a0d) (w 0x1c2438983a5089a 0x23f424e861f002a 0x2ba42fd8aed0e36 0x1bfc3ed84630e1a))) (q (q (w 0xf5c2098ab888c7 0x17443b58971151a 0x1c6c160856d0066 0x1f5c3ed84630932) (w 0xc72160c00b0072 0x236a231c17302d2 0x2c45d47d78016 0x22ee00588d68fb7)) (q (w 0x240a033c00b00cd 0x2c46e48d78016 0x866005821891b7 0xe23e9c00b0fa5) (w 0x2c01b40398016 0x2060058080806f 0x1f201ac00b0069 0x2c3bf407d8016)))))))) (q (q (q (q (q (q (q (w 0x1fe005807e8eff 0x2dda3f4c00b0fd1 0x2c47c48dd8016 0x240e0058b6a91f3) (w 0x315a4b2c00b1845 0x2c62a4a8d8016 0x17f419183788017 0x1d7a55cc56d0b66)) (q (w 0xa7c468475f86f6 0x88c2f1821e95d3 0x27ca576c099012a 0x160c29c8a430ea6) (w 0xcd2590c56d0a1a 0x2ca602c805706ae 0x2ca410281c3178d 0x16042fd80790c2e))) (q (q (w 0x184c2ee805900b6 0x20642a088091642 0x2fdc4334b2183c6 0x3c3844b29911e) (w 0x131a595c7fb0022 0x742974b6b98ce 0x3c3934b6d803e 0x14aa5bbc8010022)) (q (w 0x2e7652686af187a 0x12d40bf815512d1 0x116c5b041558976 0x10640b9806692d3) (w 0x2d86247846682e7 0x2eb648a879117f5 0x2ed615e82bf0e4d 0x180423a84270721)))) (q (q (q (w 0x1d3631a874c97ef 0xb9a5fdc2470ad1 0x152a324c2e90c92 0xbc42f34c1f8ade) (w 0x1dc447589849847 0x17141654c398ba6 0x1d844064c3d8a56 0x4a405881028ec3)) (q (w 0x2fc234412b8256 0x25403b812a88d3 0x2e42e64c55812e 0x1154585860498af) (w 0x1b6c35c88e298bf 0x3196622852698c7 0x150435a8a2f0ffd 0x30641ca80bf0e6a))) (q (q (w 0x15b4406846708d6 0x16c2fd85f70646 0x132a60cc5e50c26 0x69453d4c67828e) (w 0x75c1cd898c94f7 0x1abc5218c3d1316 0x20945508783149a 0x26c04a88190c3e)) (q (w 0x11ac05f83891832 0x184c4068467072a 0x1264068498d80b6 0x2bb43ff4aa1893e) (w 0x14ec1e081e3007a 0x20443fd83a5089a 0x2024406848f093a 0x147440c81df1542))))) (q (q (q (q (w 0x142c02c805713ea 0x1bd43958915131a 0xe542374aa18e66 0x2a8440684991833) (w 0x2a864c6861300b6 0x17743ff8b0914b9 0x184c24c8a330a82 0x2092519c819131a)) (q (w 0x2c8419b87850c0a 0x27bc17882e711d6 0x78c10280b10a76 0x1ffc4068aed08de) (w 0x142c03c856d14ba 0x77c4c686130b96 0xe9428e828500b2 0x299c54e49ef9032))) (q (q (w 0x184c2fb861f104a 0x20241ca83a513de 0x2064550805b1466 0x18a450749ef9022) (w 0x27544f74629903a 0x26342858aa10c52 0x115451185d08c53 0x27560a3831e931b)) (q (w 0xc8c40283bf0641 0x15843d785fd055e 0x2cc2e584cb0ab2 0x1dd431f876b12ea) (w 0x1fec31488210ba2 0x27d428e8285018e 0xefe309846f08ce 0x1ec27b8be50a85)))) (q (q (q (w 0xefc309862900ee 0x151410380208f5f 0x20842e887730cf6 0xe9c31186430c52) (w 0x129c22a83b708ea 0x1e4c3d78ca51022 0x1e44058809d0f92 0x1dac4ba82090ed2)) (q (w 0x208405f88190ba2 0xa1406387fb0c52 0x11bc23389f50a3a 0x1ec1df88150c26) (w 0x2022010c07700f2 0x17443b986b7139a 0x31c3fd86291042 0x119c4fa851d050a))) (q (q (w 0xed21dfc61308de 0x841df83d717ca 0x184c04d809500f6 0xa840f189b08043) (w 0x69455c83790a72 0x1fec1e78099012a 0x23ac02d83950936 0x7343ba863f0ee2)) (q (w 0x15b42fe83230a56 0x17443b589710a4e 0x206401083890a16 0xefe30986291042) (w 0x190e2e888f50a55 0x1ebe31489391041 0x1eba47ac56d1359 0x1ebe40e80210712)))))) (q (q (q (q (q (w 0x161440ec56f0f15 0x263c0f18222935b 0x26404a839b078a 0x1640ef805b072a) (w 0x25c429581d70ffe 0x20641c485d30ed6 0x147428586291042 0xb9a4d8c0210f5e)) (q (w 0xd5c10ac2ed042a 0x26c41ed8a6b104a 0xabc15688051002 0x17f43ff83230592) (w 0x149c295856d03ae 0x174c3b5897112ea 0x1ebc28e82850162 0xe541df846b017e))) (q (q (w 0x25402d80210712 0x184c2e5850b0136 0xdca010c6291042 0x15b42d985fd0646) (w 0xefe12a8372850b 0x6940f7c1ef0a0d 0x86010880c8c53 0x238a3d7c2a106f1)) (q (w 0x168430149b1868a 0x24ec4b049ef868e 0x78c4b649618f22 0x283e14e8ae893eb) (w 0x11da511c2f30bd5 0xf41084a338302 0x29ae15682c894cf 0x1f7a550c02114f9)))) (q (q (q (w 0x1732574c8e31472 0x2ad461ec0cd016a 0xbd43fd8ae91022 0xf6c2f582ad0736) (w 0x25402b84990a82 0x20041a280210136 0x81410f4ae98c26 0x16c1ca8b6098d3)) (q (w 0x1c742834c6f8c26 0xd140d2895f18e3 0x127417a8c5498eb 0x11346378c750ff6) (w 0x20344008ae91012 0x2002527c801149e 0x6e40ef4ae992d6 0x286a0dcc229044e))) (q (q (w 0x31562c38afd95fa 0x17ec2b683231881 0xcb433c4c418bee 0xdcc541819f18df) (w 0x1654142815906ee 0xd143e487930542 0x18fc3c28a950c26 0x293c3ff8ae90f12)) (q (w 0x15b457e4ae99002 0xd141b983230bfa 0xa8457486131002 0x1b3a527ca4f0ffe) (w 0x20041a28a4f0c16 0x248c29c460b95d2 0x293e1a2850d03da 0x2012574c57b0c95))))) (q (q (q (q (w 0x1e2431f8aa1179e 0xb442398a1d0c06 0x287649f88210c16 0x15041c48a590ffd) (w 0x203424c86d907aa 0x2064286809b012a 0x2ff429b839b1012 0x1e0c52689531486)) (q (w 0x208450e88110c12 0x26e40c850d127e 0x182a36cc0210b99 0x26c19f88051542) (w 0x182e1a486048137 0x142249fc4431771 0x26a1fec40307fa 0x27c204dc8190b1a))) (q (q (w 0x2a541098b750a4a 0x1c8439186990de2 0x694150844d0a0e 0xab4471403d807a) (w 0x14344b88526943b 0x3132550c76b14b3 0x17922c9c4450b26 0x1b6c3814afd8c3e)) (q (w 0x8435685cc96eb 0x1d342d14bb99002 0x1d363e4808b0b47 0x6be28981af0a51) (w 0x31d62ed8c7d0ee5 0x18a2642c44d034a 0x184c2b685fd0646 0x1dd431f87730d6e)))) (q (q (q (w 0x37c4e44c878ba2 0x188c32b805503ee 0x97c36e86e30d1a 0xdec226844504e6) (w 0x16e42dd81af03b2 0x321c52e89130a4e 0x1e4c569853716e6 0x2a5428687c90116)) (q (w 0x1dcc33d877111d6 0x11ba643c8190ba2 0x4140108057187a 0x143429383890c26) (w 0x2ae261ec80d1032 0x184c6438c3d034a 0x2ae62e887750c7e 0x179c2f48b21043d))) (q (q (w 0x1732590c099012a 0x8403c82050386 0x2bb42a08760987b 0x26404a805b0446) (w 0x1d841788c3c8ec3 0x244c3ff81cd1642 0x206404d882514ba 0x208430f85f70ada)) (q (w 0x26c41286131572 0x209430f89ae8ec3 0x1d8447287710136 0x204462d87de935f) (w 0xb2405f880d156a 0xbc440082ad0686 0x1e4c0e681d11642 0x26c41287c90116))))))) (q (q (q (q (q (q (w 0x26bc39587911032 0x1d8439a86b5184e 0xb1c15585cc9573 0x2ae43ff40218042) (w 0x9d435a802103ae 0x17ec191837506f2 0x18fc0d286130bee 0x1dc42e888210e6a)) (q (w 0x864d7876111ca 0xb9213ac33913ed 0x126c235476183fa 0x27de0698934935f) (w 0xe24293850d1031 0x17f42b6861308ce 0xaf41604ab98c26 0x24fc286874c95db))) (q (q (w 0x16e423783890a4e 0x204440489c3089a 0x1fec248849b023e 0x25c404d86130042) (w 0x1dc43798a950ed6 0x1d362a48769118a 0x15b42c08c9b1572 0x184c02c805b0bfa)) (q (w 0x1dc454a876b12e2 0x20842e88769118a 0x2b3c01f405b855a 0x14941de83c30742) (w 0x270c2268af70e9a 0x124424d88111012 0x1f1c539846b1292 0x1f24045805b0646)))) (q (q (q (w 0x25c430980210ff6 0x1bcc54a876b12ea 0x17443b488c50ee2 0xbe410382ad1042) (w 0x25e41ea405b85a2 0x16e02d880c85f3 0x1fe440a8bb11019 0x44c07a811b1022)) (q (w 0x8340f182ed01a6 0xd5c3ff81d70542 0x16c40082ef056e 0x1fec03c807700f6) (w 0x1e443b889570042 0x26c41285d10ed2 0x18dc3ff405b9042 0x1de01087fb05de))) (q (q (w 0x26f42fe87e71511 0x7a419183270652 0x22c3c9875d0542 0x18fc3b88a950f92) (w 0x150a03dc8010eea 0x843fd880d0936 0xb2411180bf0246 0x1ffc4d98325039a)) (q (w 0xb640f180d300f6 0x200415a833905ae 0x25402d880500ee 0x843fd8099012e) (w 0x23143b589750c26 0x16e41085d10ed2 0x78c10f81cd1365 0x25419c82b505ae))))) (q (q (q (q (w 0x23143b589750132 0x208402d85d10ed2 0x34c474812080ef 0x843fd809705b2) (w 0x1da4462876b12ea 0x87c0e688210ba2 0x1ee04a809900b6 0x943e382bd15d5)) (q (w 0xab403d833703be 0x25402c821f039a 0x201402d88210132 0x2b342fe407780ee) (w 0xc8c197836b0fce 0x48405f80170592 0x1e4c15682db01a6 0x1f2404b80950116))) (q (q (w 0x25d430980210ff6 0x23143b88a950ed6 0x208402d85d10ed2 0xd0c1a0807703c6) (w 0x231403b81e312da 0x5e41085d10ed2 0x75c10681ed1031 0x20842e8877112ae)) (q (w 0x2ee400b87ff0542 0x1e417a8c68802f 0x843fd8099012a 0x2aac40c4021802e) (w 0xaf40ef80210ffe 0xaac02c8057066a 0xc8c2fb856d0d5a 0x26c412861f0bf6)))) (q (q (q (w 0x5e36c80170c26 0x8655a80b1121d 0x15e1a2810712d5 0xb9202cc0130199) (w 0x140202dc2b706ae 0x4446e40778cfe 0x1ee00b897e80f3 0x1bfa011c0b70045)) (q (w 0x22e00b8011001e 0xec204ac0b71859 0x5f45c64097885e 0x26e15b8c368133) (w 0x2fea089c37d1869 0x14544fd411b8a3a 0x1ab61c38b0c8c27 0x307a36cc38315c5))) (q (q (w 0x1ee45ae474d8a1e 0x1dde2e587768ebb 0x2d3a3c9c5851669 0x17fc0a847c9805e) (w 0x1f9e0188c5a82a3 0x16a62d480870b55 0x16ae00b816500cd 0x282a3b3c2bb0ecd)) (q (w 0x5c03c45778aee 0x1fee07e848480f3 0x24123ffc29500f1 0x103c1cc48018326) (w 0x16b2402c3d907b6 0x169c30b4809852e 0x13c42d28614901b 0x20361ae880c9023)))))) (q (q (q (q (q (w 0xbc419081c10405 0x69c0b581268383 0x49a40cc3ad008a 0x69c0d4816b008a) (w 0x20860ff82e48353 0xeb2412cb8f1215 0x101c22743ad8336 0x143429344078856)) (q (w 0x5c00789648857 0x1864400861491bb 0x2dc0a44801802e 0x13140b4814891d3) (w 0x75c41f493f899a 0x255e20583f29293 0x293a4bcc95308e9 0x8ac2a6497f8b2e))) (q (q (w 0x282e0cf867893f7 0x86e00b821b008d 0x2b4a539c0f900f9 0x8ac1364a8983c6) (w 0x11241c783bc9557 0x27b611889ec8893 0x120a55cc18f098d 0x65c55c4acd875e)) (q (w 0x23a60c688e89573 0xfc2567c0fb05d9 0x1e1452b4ae3885e 0xa3c1244aeb91d6) (w 0x199c3364af78a3a 0x2c8619c8a8a961b 0x2bde2b18af70acd 0x5c008800f0df5)))) (q (q (q (w 0x2d3e26b84ca966b 0x1634491c9231309 0x8341b582c696bb 0x231434f86b505ae) (w 0x75c295872b0e6a 0xf02106c1ed0a1a 0x24c21b5c3a30886 0x2c407f44439302)) (q (w 0x2e362e8885e9303 0x13145c7c16911d1 0x2ee621984cd126a 0x3fa5d3c017174d) (w 0x2fee241848b092a 0x307e00b87db0ac9 0x30b630b87ff05d9 0x5c27984f11749))) (q (q (w 0x13cc278800e986b 0x2aba61ac017186a 0x2abe00b84ed09de 0x77a5d2c0171749) (w 0xabc4574c3784d2 0x136c26b8066987b 0xbbc51f44d7802e 0x22fe0c788be947f)) (q (w 0x1f6a3ebc0170fad 0x5c45d47db802e 0x19e00b80669177 0x122482c0171209) (w 0x5c0234049802e 0x235e00b88d6808f 0x2b1246dc01711b5 0x5c10c4ac5802e))))) (q (q (q (q (w 0x3e00b800e8433 0x1fa2008c0170021 0x5c56447e9802e 0x23e600b88f89593) (w 0x2592481c0171205 0x5c5464965802e 0x2e00b800a951b 0x26ba00bc01702e5)) (q (w 0x8ec18c4173818e 0x52c033818f0662 0x96e12d83be98b7 0x8621dfc3a51469) (w 0xf844684c698662 0xccc1988066990f 0x324628a88ae991b 0x4248cc9191365))) (q (q (w 0xa845fc42438486 0x324e2b7889097f3 0x1f362cb8a550f99 0x17aa52ac9bd0cf1) (w 0x325e2a0849905e2 0x120a57dc33115f5 0xbc40234c99891e 0x25dc1634c9d85e6)) (q (w 0xfb40334ca586e6 0x32ae26384c5027e 0x6f60e181bd0445 0x11ba111c97b0a09) (w 0x994152497b96ce 0x52659c227044a 0xc6200ac00f0022 0x3c38949fb93f6)))) (q (q (w 0x32de530876a996b 0x32e6177804b0245 0x2be23cac35f0f29 0x4542334af98392) (w 0x7fc175411588de 0x11b43b780cc9977 0x32f60ff82ec8edf 0xde2566c48d1599)) (q (w 0xae403e4cbf865e 0x2a3c2b78c469983 0x3b607682fc9987 0x27c2591c12f1645) (w 0x282c1bb4c4b9896 0x331636583509417 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(4,15089733908562725355524),(5,1153058408503091397),(6,1540287703517159497),(7,113261375897747),(8,113261375938718),(10,963883581633183830),(11,130306960498860),(16,9187478468785342161043),(17,117658147291287),(18,1400997),(19,999917328602300566),(20,10872832007),(25,10872832137),(26,10872873106),(27,11208507538),(28,13355991186),(30,4899282969),(31,145138219417609),(32,145140366901257),(33,145140367032329),(35,11275534473),(36,13423018121),(37,13423149193),(41,1616836251590639624),(42,15089778950057228369924),(43,69823015346201),(44,89620667891861),(45,1148520721666203814),(46,10330568524683647590420),(47,169328817618979),(51,13691617436),(58,14942214005766452543494),(59,25703448656),(60,113261375971486),(61,113262516822174),(62,10872938642),(63,11745378450),(64,13892862098),(68,1450155),(69,113261375897702),(74,100065961246871),(75,13624737991),(76,1252047979033092119),(77,1148521271623344298),(87,129660319644891343849947155),(98,1243008891927830546),(102,85772108734610),(103,116558702747794),(104,116558702772373),(115,1582161660512826952449269436645382),(116,10256777031044749778962),(117,10256777044239291965458),(118,9150418327107590611091),(127,819742003801809042),(128,963857191877664914),(129,963870386419851410),(131,1724912746170343449),(134,18790686725),(137,178125917454405),(138,990909029164458135),(139,175934544527385),(141,1062978718233223331),(149,534854781291855223646099546248),(168,11275329595),(170,470965917450381615364382445435432260993030),(172,175926021586973),(173,23622918173),(177,129660688624812113319378964),(185,990909029500002451),(193,15975290227836303171606),(195,7969822187946138304648),(211,10805821596),(212,65289410679062857648423062),(213,10805805208),(215,195720317820963),(218,169328817528867),(220,8560118009301235474568),(221,10872832005),(222,8560095491302897246344),(224,5050790465048302566615113711018138),(231,1541626550355567458638367574507524),(233,1441321209710395437),(238,11275640994),(239,11544076450),(240,11544101029),(242,12987894976712284569629),(243,1612349146650714147),(247,1585442998010216480),(251,10846928735012546469922),(252,1585442998144450592),(253,70124486727690471777525896),(257,95668787273890),(258,100067236438178),(260,20669816852),(261,2916357),(262,463908148705902633),(264,162730472685576),(266,8597038522895112151190),(267,65289669010055928265121957),(268,14832804012),(269,101716705083529),(273,572017631990251552),(289,1058459173606678686),(296,1342130966160039973),(297,202317522083888),(299,175924880646176),(301,175929175818285),(302,10872832017),(303,1459208065542299714),(314,170428262178838),(315,108209781791925588034134052),(318,175925887361063),(321,126941269622481847776002086),(322,1441272834487590974),(338,11879694508),(339,11879694504),(340,11879678120),(352,117110002172050),(361,154485410643988),(380,7261637491075828389910521844654178),(384,23891599365),(423,11437553313092523515929),(433,139650796044470),(434,1121514519010992287),(437,1477237307928551432),(438,14462490573459618586658),(448,1878046129221296178),(456,12027736546106405347394),(458,13691846853),(459,14228717765),(460,14228750533),(462,12628761323979081256974991411682344964),(469,12027664488512367419458),(470,9187383865151459606561),(472,13826064583),(473,14362935495),(474,14362984647),(476,1585317651268821061),(479,3800470679781909274674),(494,75264192528649149941842056),(509,23622950944),(510,193521361985568),(512,202317522116677),(514,128452353245149422426865732),(515,1712331),(532,15827801855187573358662),(533,195720318345284),(545,3800335546501367627784),(548,180325074935878),(551,14027440332),(552,14027440328),(553,14027423944),(559,15052948535398028034066),(561,995399983804268701),(564,990910679573102613),(600,66524614721568),(619,121510733455532),(634,139652943790294),(636,1144036915261587631),(653,119989835645858775448993796),(683,131402915176610),(698,13355938164155175510058),(699,23891632173),(713,69827109421135),(721,2555858464789129534723152861593606),(724,17047609578),(725,112161730027669),(734,1657454962382864432),(740,237501088940082),(747,8120623109),(758,1153058407294771353),(762,8117526769666905833618),(771,8117526771866264633490),(773,25636626463),(777,1612358492768493638),(785,14351864145614343290884),(786,846779546229620799),(787,14499438098204019703812),(788,1585442998010216473),(789,14647012050793696116740),(790,71939794188723605458084010),(791,14794586003383372529668),(792,14942159955973048942596),(793,14794631044877875544068),(794,15089787958356128956422),(795,20670013481),(796,231457197359154),(797,855787295843999891),(798,13208364209366475923529),(799,3547457),(800,66527836299334),(801,66527030706212),(803,3252489),(804,6789226075724734283926),(805,14315015698961427202052),(806,14499483139698522718212),(807,14610163604140780027908),(808,14794640053176776130566),(809,14942204997467551956996),(810,15347970310097510547478),(811,14351918195407746891782),(812,2892119),(813,14610172612439680614406),(814,15237289845655253237782),(815,233103042428978),(816,1612347497383649353),(817,231453774987314),(819,3219733),(820,1582141848636421320928960001998854),(823,3252503),(824,1720444883825385534),(826,32987496521733),(827,3449113),(828,24482445145825900224364548),(829,3514649),(830,3186971),(831,3137889),(834,235302065684530),(835,3514711),(836,3514715),(837,3137851),(838,3186983),(840,3252519),(842,23958904939),(844,3449129),(845,8053252101),(847,3547433),(848,3186987),(850,17614096474918247351157474233877225490),(852,2892123),(854,3652793136153727483908),(855,3449141),(858,3547445),(859,3514721),(861,3449143),(864,3547447),(865,3383611),(866,3416379),(868,3416411),(870,119857640259674),(874,3023169),(876,30830375736082308503060484),(877,229254751731762),(879,3219781),(880,3252549),(882,3187015),(883,14462634706242028232770),(884,3252551),(888,3449161),(889,3481929),(890,3514697),(891,3187019),(893,102265454215226),(894,92369849565224),(895,10872832102),(896,3210102798083793805337),(898,614088383898493834126666432648),(900,89070643593240),(902,109962035609672),(903,128653733281898),(905,139648849559678),(909,136350314676344),(914,69825901150270),(915,100066430959670),(918,8523817063),(919,231454446207017),(920,1071985917487964323),(923,3023207),(925,1896075923175522342),(926,837767947586076827),(929,3449209),(930,3416427),(932,3481963),(933,14228406418),(934,199018987479114),(938,3023201),(939,463903750927867945),(941,227055728476210),(942,30830486434547406045691932),(943,188022327386179),(944,7010591510958326489251),(945,71032620136623418419798216),(946,923340188796805266),(947,968378385838825619),(950,71032767638504118662086810),(951,972894630654967954),(955,71939757218683061540380835),(956,1148548761762881719),(957,1004420374849577106),(958,28186763326),(959,1144036915261227154),(965,495455339551440964),(966,139654017573078),(967,1148547112294277310),(968,3383639),(969,481941790816616521),(970,9408807852129016660127),(971,1477220814649892889),(973,59380540596265),(975,572013784102199369),(977,140198605373491),(979,195720318378052),(981,1540278906819698713),(983,175925887311904),(985,210015244632095),(987,13135135711864246075460),(989,89070240784495),(991,210019204644991),(993,1004404981955256466),(995,66524480462884),(996,2089281327771039405301756061679620),(997,13355929156956256485450),(998,69826169856038),(999,14967029959),(1001,118761685532818),(1003,130307900022971),(1005,15906726044),(1007,1540278906014588953),(1009,11584825526706525061146),(1011,2089303612203088261587729672962052),(1012,71939757254703061325463715),(1014,8781713157803979694253),(1016,1396149973305188390),(1018,8523817019),(1020,188022595969046),(1021,999917878961954975),(1023,131405465313438),(1024,1153061707239186583),(1026,8560262144282467025032),(1028,131407344681151),(1030,1153061708111470767),(1032,1153061708111732943),(1034,981897980142665818),(1036,616559428974798439757210919062),(1038,495454789795627076),(1040,7010591510958326538409),(1042,3948067156417036468274),(1109,972895730301067417),(1110,65288746528717261354745992),(1111,66527030820914),(1112,14462598659850004201478),(1113,1582191371073917402547305542893572),(1114,2089281327771555914135819929124868),(1115,1148538865957069002),(1116,1148547112361484495),(1117,8781708649255677542556),(1118,4058770141607283581001),(1119,995415377235370130),(1120,2941049),(1121,2809977),(1122,3383607),(1123,4464575970687882510377),(1124,103914050592914),(1125,1541626551262151142884897198227460),(1126,196828621234246),(1127,196819762864166),(1128,1582216129875072045039775274549252),(1129,1121523864993988761),(1130,851282594758877330),(1131,130305752391836),(1132,9187446923243293974664),(1133,14832853164),(1134,113261375897751),(1135,8670992153819391287450),(1136,11437445230550093021225),(1137,11437373172956055093273),(1138,3481957),(1139,999920078253678739),(1140,102265051635863),(1141,3481959),(1142,2941239),(1143,33249408106538926319484966),(1144,2089303614319446410256819423412228),(1145,207261968777236),(1146,130300248866884),(1147,195726290993188),(1148,140752388325595),(1149,7010609527555657932954),(1150,1121514519010754706),(1151,17181548747),(1152,193521496465500),(1153,140753260478620),(1154,131404995747998),(1155,3383659),(1156,199018987479082),(1157,196819762864198),(1158,1342104578082299938),(1159,1121518367436087446),(1160,1769969080590188548),(1161,195720318345252),(1162,3383655),(1163,2629943),(1164,8120655908),(1165,968391031363518614),(1166,1558366973212639306),(1167,1540287703517159503),(1168,12064521930267762491398),(1169,572017632728301606),(1170,3137879),(1171,1153058408301518853),(1172,968391031363125319),(1173,20669939717),(1174,20670013445),(1175,109962437730344),(1176,195719982514212),(1177,13208364209366475857993),(1178,1148538315932745878),(1179,3088753),(1180,8121049156),(1181,3383679),(1182,3137657),(1183,8191340768108593004690),(1184,2924853),(1185,169881123717156),(1186,229251530129428),(1187,990910679573176521),(1188,102265856147493),(1189,64382716206256697879199880),(1190,986406529182982294),(1191,33249260510082084213694514),(1192,1153058408234655928),(1193,3449175),(1194,1058466323385409690),(1195,128657693196491),(1196,210563859578928),(1197,855786745887121558),(1198,4685936913318104653894),(1199,27717001278),(1200,1860056470931521615),(1201,8523309097),(1202,927837191354376338),(1203,572004986935361598),(1204,14647124667723489001476),(1205,25636626487),(1206,170428463505446),(1207,170432825581606),(1208,3416421),(1209,8523817070),(1210,3416373),(1211,2629941),(1212,231453036789830),(1213,1067474072261689492),(1214,8120926281),(1215,572015983460802601),(1216,819742003801809045),(1217,990912328303681690),(1218,196821105041446),(1219,196819494158374),(1220,196819964190790),(1221,196821105041478),(1222,544992185868279881),(1223,66527366266918),(1224,8080529691030267969683),(1225,153933305774088),(1226,210015244632119),(1227,8117526766917656969362),(1228,23622918176),(1229,14362107990),(1230,210015244214327),(1231,968391031161823382),(1232,1144051209113419862),(1233,14832795845),(1234,140752119775435),(1235,14228742341),(1236,210015244632123),(1237,1540287703248683081),(1238,58830784872516),(1239,990909029500002452),(1240,11437553330685045260313),(1241,20670013476),(1242,23622975513),(1243,175925820317728),(1244,175926021677081),(1245,169328750338073),(1246,175925551824927),(1247,210015244607591),(1248,170428463505430),(1249,170430141227039),(1250,12617964804669589348377),(1251,170427993604118),(1252,153933574250518),(1253,175925887369241),(1254,23622918169),(1255,824256599484973119),(1256,23891632196),(1257,4685968424769788723238),(1258,8080520683831013228691),(1259,2547993),(1260,231454446207012),(1261,13208332681418425950249),(1262,120960574455877),(1263,15839232093),(1264,12617359453),(1265,1396148323769270294),(1266,11437373171306787651609),(1267,117571246064808974679588868),(1268,1603340847549096009),(1269,12685025454),(1270,819548647207832387062027304964),(1271,210015244574767),(1272,202317387866160),(1273,202317522370633),(1274,170435509993527),(1275,1148538315932745751),(1276,25636626539),(1277,7342702750563246543845719276347490),(1278,23019380846),(1279,486442641329111076),(1280,15839494205),(1281,66527702040612),(1282,175926021685273),(1283,25636626491),(1284,8634076146023695745178),(1285,6490571638195020065915256388501508),(1286,9187302805307043135638),(1287,193141617527008043445176549380),(1288,8121049124),(1289,25637150847),(1290,120410819035284),(1291,169328817659940),(1292,23623073865),(1293,202317522370601),(1294,1396163717401862169),(1295,11946778787),(1296,1540278906819895321),(1297,1121523865061089433),(1298,23623073817),(1299,66523809259540),(1300,23019094048),(1301,414378999977271321),(1302,195719982514217),(1303,169328817545236),(1304,8120926233),(1305,1540278906819960863),(1306,441400597741617202),(1307,15705333907),(1308,2810167),(1309,1414164371814629402),(1310,1612349146650828835),(1311,65289927183393321821347976),(1312,27717001271),(1313,3449191),(1314,3137895),(1315,69822679760934),(1316,33249260510079333622497321),(1317,13208364209366475661353),(1318,3449189),(1319,572017632728244265),(1320,195728975347780),(1321,28186763374),(1322,6490571636079399881589655332765700),(1323,25636626535),(1324,229255422992452),(1325,72241988714110318246510746),(1326,195720318345257),(1327,15704744083),(1328,15385557452097843511332),(1329,968391031162069145),(1330,140754602672239),(1331,1333105624627855385),(1332,24763924560),(1333,169328817659924),(1334,197369720045648),(1335,3137905),(1336,8523702345),(1337,118208372924567),(1338,175925887311897),(1339,70730351788226115544768659),(1340,235851418828832),(1341,25703448601),(1342,15168135351),(1343,193520221159449),(1344,193520221102105),(1345,202317387923497),(1346,4058747620859629420614),(1347,4058747620859629420617),(1348,196823789453415),(1349,421967250557172199599835663569578553819140),(1350,1153038615817199803),(1351,23891632169),(1352,1612349146651091017),(1353,1477237308465422404),(1354,3481969),(1355,210563859349552),(1356,140204444598494),(1357,195724143591527),(1358,69826371182662),(1359,8523669574),(1360,207265190436932),(1361,544994385696841801),(1362,169328817692708),(1363,140203706269759),(1364,8043757814362546061384),(1365,8707709976289488437291),(1366,1917027),(1367,9408956492909703970936),(1368,1153061706769293471),(1369,140753327759565),(1370,1121517267924459668),(1371,12483739699),(1372,120960977461407),(1373,1927601120567115846),(1374,1396148323769270310),(1375,170428262178854),(1376,1736803),(1377,13758865594),(1378,1076469725167837367),(1379,544992185599729686),(1380,1153058408503091386),(1381,15906717853),(1382,999917329072120009),(1383,7932955736241568268435),(1384,229262402142258),(1385,196819964190758),(1386,108211478923908318168162326),(1387,119860995219539),(1388,7969898771128894758983),(1389,6789163017631221293095),(1390,1148548761561784510),(1391,8670825501939333480611),(1392,954846689725177879),(1393,119860459299015),(1394,15705210989),(1395,1540278905007923225),(1396,14315164335341316472836),(1397,24093122663),(1398,117110539182226),(1399,109416420706174037771739178),(1400,8560118005452407636017),(1401,188022595969094),(1402,169331032285213),(1403,71939794188730202729169068),(1404,1067481769782395051),(1405,1058450378587521197),(1406,140204444549336),(1407,8707921672962852905130),(1408,1058467972988494031),(1409,128656686538949),(1410,23958347817),(1411,53881573171241),(1412,17181671533),(1413,210563054059570),(1414,2285845),(1415,1153058409375260825),(1416,206724830806106),(1417,229254751731771),(1418,1153058407294886041),(1419,2883601),(1420,1144014369366466619),(1421,10219838514597906743300),(1422,175926021685289),(1423,4161232937),(1424,421967250557172199599724983105136296509444),(1425,15121510078609214046209153087049875460),(1426,1153058408100192409),(1427,163418362088262686699541282820),(1428,93699647064314122579927081),(1429,927837191354384408),(1430,8120655913),(1431,17047027771),(1432,1022421581367271574),(1433,1396185707433091094),(1434,927843789497942074),(1435,3137857),(1436,69823149604889),(1437,23019094089),(1438,995415378645057725),(1439,128656283091025),(1440,202317522141225),(1441,15121652085187000624538223610226065412),(1442,7932955736791659724953),(1443,193520221134921),(1444,193520154026057),(1445,990910129817288857),(1446,169328750510100),(1447,986405430141468826),(1448,1878054926790713394),(1449,1878059874593038386),(1450,999917878961954969),(1451,999917329071923353),(1452,8191345281055881461912),(1453,15385557452097843511337),(1454,69825901084710),(1455,1153058409375523029),(1456,1121517267924459716),(1457,193528275206236),(1458,17115818597420148480787023611411087364),(1459,15906439365),(1460,128657827389637),(1461,120960977592474),(1462,23891640325),(1463,66524480495657),(1464,1769930048330178578),(1465,24696963149),(1466,188572821504050),(1467,927841590474686518),(1468,21475319839),(1469,1071986469458256035),(1470,176475643199508),(1471,128657222557782),(1472,136355146301539),(1473,19864559633),(1474,139650259116158),(1475,169878573359129),(1476,1873523836016967716),(1477,27918327870),(1478,206724830511158),(1479,121508518387863),(1480,1121518367435841689),(1481,83570937184261),(1482,9187478464378637303832),(1483,1121515618521759768),(1484,193519348686880),(1485,1116962534630219883),(1486,231451761541156),(1487,188022326992915),(1488,188180185188519328770460614660),(1489,12214804485),(1490,9150512897751291936888),(1491,7600842277073078861864),(1492,1153058408100200601),(1493,1261042532360593416),(1494,1860047126156468294),(1495,14228119663),(1496,120411020501140),(1497,99141657449598618031161368),(1498,102816552476726),(1499,2629947),(1500,631421661544606689548570247354),(1501,10403119253),(1502,855785096552505507),(1503,193519415828549),(1504,120960977551519),(1505,990912328101986453),(1506,1558295504352665629),(1507,15772041379),(1508,15772082339),(1509,1657385143193149513),(1510,990910129816936596),(1511,175930383753241),(1512,210565000028185),(1513,15168102547),(1514,75263823616291722141278360),(1515,128106796474565),(1516,8523309081),(1517,10256777031044749778965),(1518,231454110531634),(1519,175926021677097),(1520,12101528030949210136644),(1521,21542985790),(1522,990910129817329860),(1523,23622557717),(1524,188022327418947),(1525,2892097),(1526,1243011640975335442),(1527,120411020501188),(1528,13624737989),(1529,188180185631259202587132502020),(1530,990910679573160136),(1531,7748727318113949533057877208006722),(1532,175926021529625),(1533,67103315993896003271114898),(1534,13209409048328652120137),(1535,1878059875398467634),(1536,196826809491526),(1537,24696963089),(1538,58829375422505),(1539,8523702340),(1540,25637503103),(1541,1896075923175432265),(1542,20737515561),(1543,130304812990620),(1544,175926021685295),(1545,10183012588691168362517),(1546,66524480421908),(1547,6369414459848860486064506487029797),(1548,990909029701714068),(1549,14966915271),(1550,1004421478589464726),(1551,1071985919098437788),(1552,118780171884423603854295044),(1553,1153058409375260841),(1554,990910129817362633),(1555,169328817414163),(1556,1540278906216013846),(1557,1396146124410445846),(1558,633902376736029476273035395222),(1559,27985068067),(1560,28253503523),(1561,486442641329258546),(1562,9408956492909435535480),(1563,12684927138),(1564,69827109380134),(1565,572017633063821353),(1566,66527030820923),(1567,1603450799382822948),(1568,140752252813353),(1569,963211045192985788600021024774),(1570,3023205),(1571,196270208417833),(1572,1342104577746755623),(1573,66527701835824),(1574,66527836340304),(1575,855786745484386458),(1576,8154307660125851435165),(1577,170980635459634),(1578,572016533485109289),(1579,15167840403),(1580,441397847418920982),(1581,539803519245110159865640345746),(1582,14966595740),(1583,4685914397519326462002),(1584,194067963543584),(1585,29621892683356498238521369),(1586,202867143884868),(1587,990912328102273171),(1588,121510330605755),(1589,1121515067961442473),(1590,463921344993181769),(1591,24482998557155310765654020),(1592,27649507360),(1593,10920936392637465042980),(1594,8120827936),(1595,162730472685604),(1596,1153058408301404313),(1597,1153058408234295449),(1598,28790358048),(1599,1751954682080706564),(1600,66524614721561),(1601,102266796236921),(1602,8120770585),(1603,145655974592827369775372087065332959723524),(1604,66527702040617),(1605,1396185707164614694),(1606,13691756731),(1607,14764843069),(1608,544994385696800818),(1609,128657222639702),(1610,20669939757),(1611,1121513418693992617),(1612,1121518367436087494),(1613,13578199813512034140207),(1614,136901614297225),(1615,21475344413),(1616,999917328266371222),(1617,1458275),(1618,279256165601640484),(1619,66527634800690),(1620,7748737179928536990979777603788882),(1621,8670969634721742938284),(1622,9408897926320587399322),(1623,1144045709810909342),(1624,8670825501388973662362),(1625,8560118008201522495624),(1626,9371873826636075090046),(1627,13909817926201079382052),(1628,534850550088384564190698979476),(1629,7010591510958125162646),(1630,7010587004609718722710),(1631,175925081931805),(1632,100617327730834),(1633,7382851625),(1634,122106156644342787438133278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108301,get4 s2108301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fce0d181a517e5 0x3052663c2a11895 0x132a664c46f017e 0x229a665cb6b1606) (w 0x14544124ccd8ade 0x32d60088cb4904b 0x121c667cc1b0909 0x23064608ad299a3)) (q (w 0xb5a669c29306d1 0xccc0334cd5916a 0x20e450e889299af 0x1ae43b585d110be) (w 0x336e18785fc99b3 0x32342fe4cdd8992 0x33864e8889099bf 0x338e4458c07110d))) (q (q (w 0x2daa672c6210bed 0x336c2654ce799b6 0x2cdc5fc4ce9934e 0x212444f883513f2) (w 0xab41064ceb9146 0x2e6e5cd88a4841b 0x5241b384ed0991 0x4c1cc89a700c6)) (q (w 0x33b66738087010a 0x33be44385151109 0x33c643589b91069 0x33a679c5150a71) (w 0x33d6093812902d6 0xe5467bc3cf08d5 0xfa40a4816519f3 0x4c27684c516d6)))) (q (q (q (w 0x33b66768ce7010a 0xd9a67dc1650291 0x339c6768085010e 0xd7c1ae801099cf) (w 0x65c0c784c899db 0x33fe30885f699fb 0x5242654d018992 0x269c67e80630026)) (q (w 0xa3c2b24d038732 0x25fc4214d05852e 0x25fe4438855110a 0x441ac811b19c5) (w 0xe244d38cdd032e 0x4266ecd0319ce 0x33e2671c35906b6 0x332c0a48cfb00c6))) (q (q (w 0x33760418cdd0026 0x337467cc51d1a09 0x33766738ab90022 0x337466dccdb1995) (w 0x339c55c801119f2 0x339e1e2839699bb 0x17f267cc0b319f5 0x13f424388e902ce)) (q (w 0xe5c1e7808719ce 0x269c26584c519fe 0x2cbc4324ce78106 0x3c3b2839899f7) (w 0x33f445b8d010ecb 0x33f46738367134e 0x1f4c3bf4ce7934e 0x340626581470eff))))) (q (q (q (q (w 0x21ba673cce919cd 0x402674c86d1272 0x3c3e94d03816e 0x2b0c1ca4d0589ce) (w 0x332c67c8bb1079e 0x339e6738ab90bfa 0x339a683c0811605 0x21c1b04cdb99b6)) (q (w 0x24b649687a499cf 0x1e6251dc2af1475 0xabc183410d821a 0x2ca44224d0990de) (w 0x16344354b2990ae 0x120c24b80949a17 0x10c46334d0d8916 0x341c2624d0f801e))) (q (q (w 0x29143384d0791ce 0xa5c3f68af69a23 0x269c3b284ca9a27 0xe640328af68ecb) (w 0x344c3b284c50872 0x23ca57bc9a719fa 0x23ce43885d3055e 0x131c48d8cff09f9)) (q (w 0xf142358cf90162 0x344c5f8807f079e 0x336c57b8ab9010e 0x33e467b4cdd99ba) (w 0x33de26284c717e2 0x17dc67b861106cd 0x336c57b8ab919ba 0x2c06580800e95ef)))) (q (q (q (w 0xccc187898300cd 0x260e57b85fd0662 0x2bde0b4818f0291 0x23943b885d11111) (w 0x33764d1898299b7 0x20257bcaf70999 0x52267ec2b90576 0x136466e4cff94be)) (q (w 0x23a426649839306 0x344e05e807c99bb 0x8f4008851d15fd 0x345614b861495ff) (w 0x345e43380dd1055 0x221c44586711109 0x346659788708ce3 0x120a68dc033043d))) (q (q (w 0x14746894d1d89d2 0xaf43e94d138b96 0x8fc2b44d1f857e 0x336c4e888869a43) (w 0xa3c144826c99b7 0x105426c83989a47 0x16342c3889e9a4b 0x132c0318cfe9a4f)) (q (w 0x33dc0428b029a53 0x3c0a44d2b898a 0xe5420a84c49a5b 0x2ef43e94d2f97e2) (w 0x13ac243876711ba 0x1e41764bbd89ce 0x269a4b2c00f12ca 0x17f2698c4c51a56)))))) (q (q (q (q (q (w 0xe9c23a4d339586 0x34de0c88cf89a6b 0x215269ccccb1762 0x23a4176434b8696) (w 0x1d942b384cb051a 0x2dec03e4d3b934e 0x33dc2d580b31a7b 0x34dc26545ab898e)) (q (w 0x147401a4d3f898a 0x350624385cd01f6 0xbb417280ed0069 0x350e5278b7681db) (w 0x4e40a18d3d00cd 0x147411e85689a7b 0x147412185649a8b 0x121c05887d28487))) (q (q (w 0x35261a288509a8f 0x34aa6a5c4331605 0x352c2624d2b9a72 0xbbc6814d4d8c3a) (w 0x340e0ff82e505da 0x2dec033496592ca 0x330615d8cc09a9f 0x16ba6a8c14300f9)) (q (w 0x33dc2d58d538106 0x355626283ef08d6 0x9226abc5a70fd9 0x1e3427e8567010e) (w 0x23a43e18013090e 0x18c03284cb1782 0x9264d18399134e 0x34e41cc89a71a51)))) (q (q (q (w 0x34946988543079e 0x20a4314842a9a53 0xce4181462990b6 0x25c43148865056a) (w 0x18fc35b876b0d8a 0x22242e887730eea 0x8ac19181a70246 0x169c2b38d3b0bfa)) (q (w 0x92409684ed0eca 0x132c69f873d11d2 0xe644d38063098a 0xd2124cd250712) (w 0x25d466c46298162 0x1c6c0b983390592 0x2adc60a886f10be 0x307c2e58629042a))) (q (q (w 0x13a430682610486 0x5bc310833516d6 0x33dc19180bf19f2 0x9242fe8bb10bee) (w 0x15141e783d3078a 0x34a469289830a86 0x7d407187e68493 0x231429c853713c6)) (q (w 0xb2435886ab11d6 0x2284449885f0a1a 0x30543e0881f10de 0x17340d682ef0556) (w 0x160c2ae807d0252 0x6140c681431776 0x347426385ab0a8a 0xf4c5eb817509de))))) (q (q (q (q (w 0x2c0c1f685fd0646 0xf3c5d880bf010a 0x9245e089a717e2 0x34942fb86211a4a) (w 0x61615a885e8287 0x21ca124c33910a9 0xf1644288811356 0x16ae4298be110b5)) (q (w 0x1cf642989ab10b5 0x219c42b83391651 0x2ca61d289da8ecb 0x214c42b844d0b55) (w 0x217455188568b57 0x8d25f0c85310b6 0x8d6184830704f6 0x210a13dc7af1091))) (q (q (w 0x16e2184c82f14ea 0x20d212ac5bf04aa 0x217a694c88f1442 0x34ee42688a10eae) (w 0x27c1d1839f1169 0x132c2768b029ab3 0x34ec4374d5b898e 0x2cd45038cb49abb)) (q (w 0x3586065846a9abf 0x21c26b1c33f10d5 0x2dc01a4b199632 0x5460a8886c9acb) (w 0x2afa6b3c33f10c5 0x250c31b4abf83da 0x216a4a1c50d03ae 0x18dc4244d698672)))) (q (q (q (w 0x2b244d185f69ad7 0x212a6b6c1430c3e 0x35be42e889f0eae 0x2c0c6b8c08519f1) (w 0x21826b9cd3f1996 0x21c4451884f0eae 0x35de31486489aeb 0x11aa6bcc58d149d)) (q (w 0x21c27c4d7b9a7e 0x20fc2c38cc289f3 0x19220a8cb2f02a2 0x13f45bd8cc1032a) (w 0x21426becbbd0f1a 0x35fe41f886b041a 0x10c40338d7d165e 0x150469f816f1aaa))) (q (q (w 0xe641ca8bb11a56 0x17742ef8ac317ae 0x35b469285f70bfa 0x50e4c183890286) (w 0x217a695cbe110bd 0x91c1904d55868a 0x1ebe3d7884a9adb 0x216a6bec73d10ad)) (q (w 0x146c32d4d81868a 0x360e49c889e8a37 0x33ae4518d8119d5 0x836427820d10c1) (w 0x25664fc858712b1 0x308645884591841 0x17f26c2c2bf0b99 0x50c6558d878662))))))) (q (q (q (q (q (q (w 0x362e1a2885c9b13 0x131c204813f00cd 0xe2449c4d8d898a 0x2da4633871b0e1e) (w 0x336a6c7c1431a0e 0xc6419880670726 0x353427680110482 0xaf44c183890a86)) (q (w 0x356c09f81451b1e 0x36246a6cce50286 0x51c6568d0e9ab7 0x35b26c7c4ef057e) (w 0xc542b44d6d857a 0xaf456f4d918996 0x36442048c8c95bf 0x172c261876c9b23))) (q (q (w 0x46c2618d6c8edb 0x16bc30685f68237 0x1fc04083150ace 0x36443b68c670996) (w 0x260c6ad811b0bfa 0x3402261cd4d0286 0x19c30f85dd0812 0x46c19983310bee)) (q (w 0x17f426181431306 0x2bac31e411b9b12 0x229c43d88911a4e 0x29344e84d01913e) (w 0x353669386010f06 0x21fc44a83a51359 0x1bb41e149ad9a9a 0x21e46c0844d12be)))) (q (q (q (w 0xec68089ad1146 0x2ec41c988c90256 0x15bc42e412b8712 0x33ac4bf820c92bf) (w 0x33c1e98541024e 0xe24081812b072e 0x1802067c33100ce 0x2cfc6938103952e)) (q (w 0x15bc4ac412b914e 0x31942df420d8256 0x21fc226856f0b0a 0x1504095820d1146) (w 0x4414c829b0552 0x16a417280cf09ce 0x3174285877f038a 0x187c2ee85df0b9a))) (q (q (w 0xc4c18a83310bee 0x319c2658bc1027e 0x50c4c1838916d2 0x33e2fe811b0986) (w 0x17f406783311b19 0x25ac42e40cf8286 0x1e9a095c9f90237 0x271a0a1c8a50d2a)) (q (w 0x15bc0a1420d81ba 0x75c4214143914a 0x33e69280ce8627 0x3462261c33111f5) (w 0x330c443415182a2 0xd424446959086 0x7b442a44898072 0x443a5477f9086))))) (q (q (q (q (w 0x260e226887291f7 0x21324d6c33f1631 0x135a516c8a1145a 0x23740134a97989e) (w 0x317604b848a804f 0x2e925dac2b71769 0x135c2fa4ba5801e 0x33ae14a85ae98cb)) (q (w 0x424eac2bf13a9 0xaf41908299028a 0xd541a980109a03 0x343e68788e69a4b) (w 0x22a26a6c4d7098d 0x16346c04d559aaa 0x2eca6adc6050c02 0xf242424bb38c8e))) (q (q (w 0x2422f43c98916 0x362628b853688bf 0x16e26c6c7490f09 0x29c45a4d919306) (w 0xad451d89e302fa 0x365659f85b89b27 0x2eea6cbc0fb0071 0x33a6ccc46f0936)) (q (w 0x106a528c38914a2 0x236c6554d9b87da 0xc4017853a9b3b 0x368611f80669b3f) (w 0x2b4a6d1c4030a4d 0x42a0f5c1eb0b42 0xfe421545a181a6 0x25c40d283fd0a12)))) (q (q (q (w 0xff63b986b70ed6 0xc6c18c813f1b41 0x368457d8cd69b43 0x369620f853699af) (w 0xdda5d3c00f174d 0x32aa6d3c08f0122 0xd4c5d24cab89ae 0xea429b4da986aa)) (q (w 0xaf43f44dab8b3e 0x91400747e98a3a 0x3bc2424dad89d6 0x8f41364daf8912) (w 0x358c30241db83b6 0x36c62e887691276 0x1f7a6d9c1ff00f1 0xe941e047df874a))) (q (q (w 0x236049808d101e 0x28ea3b0c2b90ec1 0x219a6dac4c7025a 0xc941b94db7855e) (w 0x34842e5831e9b73 0x36126ddc331047e 0x8dc18c4d85946e 0x36fe157875a9b7b)) (q (w 0x285a6e0c28f0635 0xc7a4a0c52b1282 0x2940624dc3857a 0x72e12381ca9b8b) (w 0x25ca6e3c44f07a9 0x18842fd4dc99a4e 0x37363a2874c9b97 0x236c26f82691205)))))) (q (q (q (q (q (w 0x10cc2d74dcf8c42 0x2241518c1f0ad2 0x26544284dd18afe 0x137c4814dd39352) (w 0x78c61c4dd58c42 0x30e44d4886a9873 0x11410f893d175e 0x24ec5d78dd29873)) (q (w 0x30e417785d30ed2 0x373c6ea833104ce 0x150c2a284d911b6 0x163452882f89873) (w 0xbe62dc843d0a1a 0x21aa6e7c50d1405 0x373e0e68dcf1232 0x374a6eacc391b95))) (q (q (w 0xbbc2e987691276 0x99c10f4dd38b1a 0x30e42fb4dd784d2 0x374c56d4c398c42) (w 0x2a5447585bb130a 0x17442c680450ee2 0x36c42a185451b9e 0x375461c856d0fae)) (q (w 0x290c54a82f895b7 0xbe63c18785149a 0x17e43ed84df0bf5 0x13742fb4c398c42) (w 0x94450b4db1991a 0x18c434986a703ee 0xc1405681b304f2 0x26144c583851a12)))) (q (q (q (w 0x1abc52186630d8a 0xabc4d487830f02 0x1fcc3e0886f067e 0x36c2349c58d0a1a) (w 0xc8c31086930fae 0x152456d88a11872 0x372456dc545040e 0x373e24d84669873)) (q (w 0x151402282f9137d 0x15bc4508d270a86 0xbe661c8adb114a 0x30e417c849b1111) (w 0x51c04042f98a86 0x293454d821e95b7 0x25643c181e30536 0x2a6e2b78c090f9a))) (q (q (w 0x30e626e8c8d0bf1 0x131c1e480b711a9 0x339426c88849ba7 0x15fc6e44dd58e5a) (w 0x1b8c12f4dd991b6 0x262c0ec805506f6 0x244c2158c030802 0x25c454a88eb0602)) (q (w 0x17442c6876b0ee2 0x37542b687db029e 0x332a6edc543076e 0x2eec2354ddd9776) (w 0x11ac6ee84669bbf 0x376e6ed8dc89bbb 0x5d433c8bbf0eb9 0x2eec2638b6b09fa))))) (q (q (q (q (w 0x149c0ec8be508de 0x1ee43f58a0314a2 0x1dcc35b876b12e2 0x24825dfc5930ba6) (w 0x372a490cbf70f56 0x223c246846b02de 0x2efc2e185111242 0x1e443f588170b2a)) (q (w 0x164c44287db029e 0x174c3b4893b0ada 0xedc17c8dd9106a 0x18046ed8dd50a86) (w 0xbe62e987691276 0x24ec17c89f9113d 0xbe66ed85d30ed2 0x164e43783250d25))) (q (q (w 0x17e41918db10d25 0x22842a282070c42 0x17ea349c54905f2 0x1f6c26f89218fae) (w 0x15243108593177f 0x22842a282070d26 0x1364444459385f2 0xbe431085f70d27)) (q (w 0x10346338c649b63 0x50c03383350712 0x188444485fb04d6 0x164c6d886931596) (w 0x17da0a1c54305f2 0x222a17cc88b09b2 0xc9447980bf08de 0x1f6c5df84df10e2)))) (q (q (q (w 0x1dac4b88a5105f2 0xbe6451850d0baa 0x1a3432b89c303ed 0x2f9436e88950b27) (w 0xdec445825f09b2 0x23142dd890b053a 0x112c2228a9511d6 0x1dc43b4838903a2)) (q (w 0x24e450188c1189a 0x229c2b785850baa 0x1514103862105f2 0x1fdc4118543076e) (w 0x50c451850d1152 0x2b4c13985ba8287 0x9ce4758a950b22 0xd217cc0cb135d))) (q (q (w 0x3c3a5468d81de 0x36c61ad8ce311e7 0x237e0a388df13a9 0x1fa67cccf908dd) (w 0x31726e5c3590fd2 0x69402e4dd58792 0x63c6ea84cc9bb3 0x30826eac4e90326)) (q (w 0xc945bc86db036a 0x185a610c975055e 0x34b45044ddb86ba 0x220454888729a5b) (w 0x22d429d4de1910a 0x2a5e25f8a969bc7 0x23640b808d100d 0x131a6f2c3370c35)))))))) (q (q (q (q (q (q (q (w 0x1fc442a4cf999f2 0x276a6f3c8650efe 0x276e1d28abf11da 0x187267bccf719f1) (w 0x23a45044de9831e 0x16b430e4deb8792 0x6240c981289bdb 0x2c8615a8b208313)) (q (w 0xf244828bb911b9 0x30526f7c2971baa 0x37bc30c4df1864a 0x1f2e28a87ca9bdf) (w 0x214268ec3af1a39 0x2ee2639c83f18e6 0x2a8c4364437886e 0x2ee6435886310ce))) (q (q (w 0x37ce04280830b59 0x4e41f687db1a79 0x13642638cf7098a 0xc1414d8aaa9a7b) (w 0x26cc1928db9039a 0x17cc4328aab855e 0x1b144ba88db0bde 0x28ec59a4df5866e)) (q (w 0x37d426388b9025a 0x187419b835d06be 0x1dac3628d3d0c2a 0x50c2e887750c7e) (w 0x17cc19b8aaa9beb 0x2dda6fbc6150c3a 0x9244324df98672 0x236c2bf8df69bf7)))) (q (q (q (w 0x37d44328dfb1b6a 0x1dac36289751a7a 0x50c2e887750c7e 0x368e1ff8da29b6b) (w 0x172c2ae8cdd0429 0xaec66088fa842b 0x169c2d282150b9a 0x50c30784df09b2)) (q (w 0x21946fd8aaa842b 0x1dd44ba86c50c7e 0x854307c5d30ed6 0x15fc26c8db50be6) (w 0x3c47d421591b6 0x1864555c35f11f7 0x9c40bb86a499bb 0x54c352c37306ea))) (q (q (w 0xb1c60a81b10142 0x21946fd8307060a 0x1b1431f8cdd156e 0xc8c3b5877512ea) (w 0x12ac10a89030ba2 0x36d42d385a50a92 0x93426f84d90286 0x3664233421591b6)) (q (w 0x36666fd830699bb 0x1dac3628cdd10ca 0xc8c46a8cc10ba6 0x33c2fe82ab0176) (w 0x4b42ae85550b9a 0x150c10a84c7098a 0xa8463942159b6a 0x1512639c86b107e))))) (q (q (q (q (w 0x16143a64215842a 0x1dd431f8db89b6b 0x6fc136829b0ba2 0x33f42e6851f0392) (w 0xcdc30a85f311b6 0x136443281430c3a 0x17cc30741bf842a 0x2140df83610c36)) (q (w 0x6fe46d84d90286 0x2b7267ec35f0c39 0x63c5044df59baa 0x236c30785f30c36) (w 0x136426e84df1a5a 0x50c0df8d2d19fa 0x6fe26f84dd042a 0x242a30dc35d0c39))) (q (q (w 0x5dc44288810fce 0xc1418380a50462 0x2ab460a88871b7e 0x23ac3b586c50ed2) (w 0x18fc1ba8da70ee2 0x17cc6f285d30eea 0x2194495860f064a 0x2adc2e9876b12ea)) (q (w 0x21c137861b1bd6 0x8542a18143037e 0x137c26e88db09b2 0x183e0428ce6837f) (w 0x50c0df85ef0c29 0x282656585fc837f 0x33f452f88d50292 0x23a46e98a0899cf)))) (q (q (q (w 0xf2626383c91bea 0x1dac3628ab71b31 0x2192474c8650ba6 0x337467388e9064a) (w 0x6fc69884c7025a 0x6fe10a85430286 0x20aa474cdb51109 0x33f642888671bb2)) (q (w 0x34b63a68585111d 0x1dac3a288e9110d 0x28444434d318ba2 0xa44145826d039a) (w 0x10dc2f785f30b5a 0x366646d84d91bde 0x108c6d3c27d1841 0x22044748ad31216))) (q (q (w 0x2ab419288850fc2 0x23ac3b58745003e 0x2a5460187750c7e 0x219444385d10ee2) (w 0x50c26c8d9919b6 0x6fc2c18543042a 0xf7c67b8d308847 0x6fc6f98423098a)) (q (w 0x136467c41bf842a 0x108e0d28836842b 0x336e44888e3106d 0x20fa698c43307e5) (w 0x34f44444d999436 0x1b1c1834d3d837e 0x374e0df86929b7f 0x242c15a83a71515)))))) (q (q (q (q (q (w 0xf24673889310be 0x290c3a885b9088a 0x1f2c3a387450d76 0x374c26384c507be) (w 0x150c40f87f30f82 0x22942b788a10b0a 0x6fc4378d3d154e 0x245436741438286)) (q (w 0x2a2e66e88888793 0x2a2a673cd51098d 0x131c2628555019e 0x6fc0a185430d26) (w 0x374c67b88888d27 0x6fc34981431be6 0x13145c784cc8287 0x186421b8808837f))) (q (q (w 0x136447c46938c2a 0x21544ed88429517 0x165c44549db90e6 0x165c4484b8f910e) (w 0x25c0df4d3d912a 0xd2c4324d518906 0x35466a884848697 0x1cde50d87371495)) (q (w 0x37544088297004d 0x177430c86930c2a 0x2ff44404dd39aa2 0x14da5feca4312a6) (w 0x1614453405380a6 0x2046e34dd59a4e 0x183c4044dc78072 0x354a6f2c6190c2a)))) (q (q (q (w 0xa4c1024d53810a 0x374e6e981429bd7 0x364a54fc3a5153d 0x133c4804d938672) (w 0x23ac35b85fd1496 0x1d5c35e86bf0646 0x15b42868855157e 0x30ee2c68c3a9bdf)) (q (w 0x9cc3698a551505 0xca435e86bb152a 0x21846ba8abf064e 0x30ec15087c50fee) (w 0x2142193c8431bde 0xc9c438883f1af2 0xca62b78c54864f 0x2c1a35ec56f1435))) (q (q (w 0x2cbc4354a558a1a 0x2bae5758de0957f 0x22144458b078b1a 0x30ee0a18cfb0a82) (w 0x21945ca8bd11351 0x22145e8c58d172b 0x30ec2398c559116 0x2afa6bac14305a2)) (q (w 0x41a193cd75064e 0x92441789a9064a 0x222c2c68abf90ca 0x354424b888518aa) (w 0x30ec23983270a82 0x16fa193cd750286 0x192261dcbad0e9e 0x34c42664c5581f6))))) (q (q (q (q (w 0x169467688f29a63 0x33b630c835f052e 0x2242698ca5f1a61 0x1a526bac8451986) (w 0x2a642c1861f19da 0x21b26bcc143064e 0x32926f7c83f1986 0x210c6fac2a103ae)) (q (w 0x37ee4bb8d6a9bef 0x240c1918ab71bed 0x18646f2833709be 0x50c193861f1af2) (w 0x17dc2aa84c89bef 0x37dc264c61f1532 0x2a6414b8361031e 0x187c6bc8de50c32))) (q (q (w 0x346a6bcc143064e 0x1e400789eb04d2 0x16943ed890315fe 0x2bfe46d84df052e) (w 0x2024698843315ed 0xd7c54c84dd15fe 0x50c178861f0c32 0x2bde0a1861f11f2)) (q (w 0xec36089f51bad 0x37841d280530e82 0x21cc440898310aa 0x18fc4dc40538a1a) (w 0x21946f0882f0e82 0x240c442805305ea 0x63c26484df11b6 0x374c57b8de506c2)))) (q (q (q (w 0xcdc2c18d790a82 0x2a6430f8619052e 0x35ca029c143064e 0x119c0b280cf0fb6) (w 0x13642ee846b098e 0x14e0a180531592 0x2194440850d13b5 0xc9e17a85ea8287)) (q (w 0x2c4c3c044c9892e 0x127c2f549db940e 0x64c62e84cc93eb 0x9e2498027031e) (w 0x2792166c5250599 0x33b430a49e5856a 0x2bfe5f18bce95ef 0x2f8e4458bd9105d))) (q (q (w 0x2ff262ec56d0b71 0x11644f34bfd8b1a 0x20442d3802693cf 0x9e30a86930c32) (w 0x2212349cae11101 0x245c50e41438286 0x22044178ae19372 0x346e4328ced90aa)) (q (w 0x346c17a849f0285 0x9c2f38619066e 0x50e029861f0bca 0x2a6421989a30989) (w 0x2024251842d07ae 0x327458785e5004e 0xd7c48280530bce 0x187c30c8a990286))))))) (q (q (q (q (q (q (w 0x9e30f814315ee 0x2baa0a1cbe310c9 0x2bde442888b171e 0x221a0a1c0270285) (w 0x2bda68dc8851536 0x54417a8d1b008a 0x54417a88d31116 0x2bde01380530286)) (q (w 0x124c2428d970905 0x34c620685809a37 0x34c42fe81670669 0x365e694885a9af3) (w 0x26dc43980d30759 0x21546f38bfd13c6 0x1b6a1d6c6bb156e 0x1a2c51d49e3955a))) (q (q (w 0x27d2345c33f1352 0x9c44549a985ea 0x50c4d48cfa93eb 0x2212013c02700a6) (w 0x9e4fa8027160e 0x9b4244856118ad 0x236c2f985ef03b6 0x25410d8217098e)) (q (w 0xf7464e811905ee 0x17940df8407134e 0x46624984850bd6 0x20b20a1cabf1729) (w 0x16340a141bf979e 0x125c4fa8473110a 0x14c01381191aa2 0x11cc5e8411995ee)))) (q (q (q (w 0x464168802713ea 0x7d46794027910a 0x163c45841198b36 0x164413e85388287) (w 0x16440f8853883b7 0x85e013888883e3 0x242c46783a91b4d 0x1eb4442888719de)) (q (w 0x1dac19287e11016 0x1dd431f877111d6 0x67c258421b8baa 0x7c431143dd867a) (w 0x1226326864b1162 0x26b200bc26b002d 0x363c47344b185fe 0x269e2d38dca8b37))) (q (q (w 0x49217cc4db05f1 0x11946b941259972 0x7c628c81f09353 0x2fba00cc01917e5) (w 0x20c68145199a72 0x27d626c8cdc935b 0x257255fc2bb18a9 0x316c0a6495d8752)) (q (w 0x2bde0198dc6829b 0x7923f1c2b50fc5 0xbc61041e58346 0x3940718cd4960f) (w 0xaec5674b9585b2 0x2f462bf8dba959f 0x341200cc08f0031 0x136428c4bf389d6))))) (q (q (q (q (w 0x2afe0098abe8a33 0x120a0a6c0130299 0xc946fa4bbd977a 0x15ec0ec89129843) (w 0x315e19e8a3a98ab 0x316e22b83a71469 0x113a64ec6790a0d 0x92467644138826)) (q (w 0x308e2a08c229973 0x210c18489770c6d 0x128c2f44cd5864a 0x221a66ec2f11846) (w 0x337466a4ced8b0a 0x210a65cc61f1972 0x2c542f682491842 0x2eb43a74cdd855e))) (q (q (w 0x340e2c2856f0b72 0x1f6c6ab8d4511e5 0x13b426f84bd11b6 0x74459344bd89de) (w 0x364a479ca170592 0x1b0c5d6853b0b1e 0x1ac435588eb118a 0xabc22b845911e6)) (q (w 0xe2c5ca4b27864a 0x163c4b886c10a4e 0xf1454287030e16 0xabc1248855164e) (w 0xe943f087ad1016 0x23ea1c5c88110e6 0x1f6c0a7838b101a 0x221c25e85f70ada)))) (q (q (q (w 0x260c43983a51a06 0x13bc276888119ba 0xe2e65c81050c3e 0x127c1798c6b1085) (w 0x18fc43983ad17be 0x2f8c3c1878917fa 0xe2c445833f140e 0x3c008870c8717)) (q (w 0x21941c58216875b 0x28e450e4217910a 0x222456082168717 0x12f61778cba842f) (w 0x6944f289d700b9 0x89414382048e1b 0x160c3f442878452 0x2c9e3028601066e))) (q (q (w 0xb9c17682f10405 0xb9c0e082ec97c7 0xe9c12f41c1856e 0x143431e853716e6) (w 0x2ff61ac8db08c7b 0x18f41d485930db9 0x164e28685370a72 0xc9a31ec3170acd)) (q (w 0x32e624f83278a82 0x269c15f81471959 0x694060805c934f 0x215441789c3116a) (w 0xea41d38c230bda 0x242c46788730d2a 0x1eb444386610b0a 0x1aec33b88811016)))))) (q (q (q (q (q (w 0x30e42fb4cad9486 0x57c16989c89873 0xc8c50283430cf2 0xab451284cf0bf6) (w 0x17b442a882f0d26 0xa7c14e89831846 0x1c843a985bb0b72 0x161465686950da6)) (q (w 0x22143d687e1110e 0xa742dd46938c3e 0x16e42c2884a995b 0x28dc5e94cbb9506) (w 0x2efc2b68692946f 0x173c10b861f1872 0x113453686608d27 0x6bc2c946618b0a))) (q (q (w 0x1aec5218a950a4e 0x1e0c3c2829d149a 0x15bc4fc87cd12b2 0xd24fcc58d0a1a) (w 0x1d8446d83ed18ce 0xbc457d8cd705ce 0x182442a8337056e 0xd145ca4995932a)) (q (w 0xec0874cdd855a 0x20bc6598d03834a 0xba424f835301a6 0xadc17885eb05ca) (w 0xe9c0f18cdd10aa 0x290c4c58dab130a 0x26543c186770d76 0x81c2a089f9110e)))) (q (q (q (w 0x14343f0880b0f5a 0x311c52e49958b1a 0xacc1978ca493f3 0x195c31180550692) (w 0xdec12f86dd0dc6 0x9dc4c58dab03ce 0x293434c8a430a56 0x15ec2bc82a10a1a)) (q (w 0x32fa13bc58d13f2 0x1ecc4f786790346 0x1b4c3a987830b7e 0xa844fc857b04ee) (w 0xedc4ca88430626 0x1f84445858d15d6 0x220444287ad1016 0xc4e34985cf042e))) (q (q (w 0x1ff2349c2b71419 0xdbc2df47b39706 0x67c28349958c12 0x1c844ca850693df) (w 0x140a4cac7830ea6 0x38431541a18342 0x16ec36a837893f3 0x21543bf896e941b)) (q (w 0x13bc1ad86188eff 0x1e5e1d2879695d7 0x16fa5c1c3a71b11 0xadc1724c47941e) (w 0x311e2268c46997f 0x33761a0829d06ed 0x34162fe832303dd 0x196a125cc4f0495))))) (q (q (q (q (w 0x17f25d9c6f31766 0xddc19184ff0b7a 0xc722dec4cf06e6 0x147c2e6431d8982) (w 0x248e19b89229a73 0x121a18ec31d1a41 0x2e4407a84e70762 0xdc1744d51892e)) (q (w 0x1ec1744d73806a 0x51c07d835512aa 0xbc428e8d730ece 0x89a03dc2b714fa) (w 0x374460f83ef19d6 0x77c030857f1a42 0x124c0248287004a 0xaf468f85dd0bc2))) (q (q (w 0x32ca675c07b0b9a 0x1f4c01b807f0bba 0x32342f88d9a9a43 0x334c10f4d738be6) (w 0xc6c012808909d6 0x11446b989d511be 0x1ec690814712aa 0x2372012c51d0b96)) (q (w 0x120c4ea8195048a 0x11441d88d73090e 0x17843e9814712aa 0x14740248397004a) (w 0x319a012c31319d6 0x2262f98c8d07da 0xc6c12284eb06d1 0x51c04489d511be)))) (q (q (q (w 0x147401284930fa6 0xc4c03d8ceb0b96 0x1ee5df8c38804b 0x15042f24025804a) (w 0x2752228c493072f 0x22424289551b5a 0x14743e980ef028e 0x1ec24b8d1f0b9a)) (q (w 0x17841748d42977f 0xd403f807d0f76 0x1bf438986ff0102 0x14742e587d3006e) (w 0xc7c6d688de8dfb 0x1bf40a3808912aa 0x192237ec07b0b96 0xbcc5a284e71a4a))) (q (q (w 0x1bfe15b8b9101ea 0x1312145c28b044d 0x782389c483012e 0x29f442a47bb84d2) (w 0x9442186fd149e 0x2214445858d177e 0x25426640258626 0x141c33f89be8dfb)) (q (w 0x17cc11b831e8cff 0x270211bc8db097e 0x330c41e44bf868a 0x37546614b4590ba) (w 0x2efe451884f114e 0x334e44f8a4f1095 0x206235ec6bd1091 0x3d46a882f309d6))))))))) (q (q (q (q (q (q (q (q (w 0x364237fc6ff1722 0x234c3c28541152a 0x25fc1a282f50ce2 0x2e3c2b786ff10aa) (w 0xc4c442888b110e 0x34443094671804a 0xadc1a988208c27 0x13ac0088bf28dff)) (q (w 0x184c443481989ce 0x1d8419b88851116 0x2064241839b0fa6 0xc4c01282f10dfe) (w 0x17cc16e83188c27 0x151c38985e50bd6 0xaa216ec485056e 0x3494680831904ce))) (q (q (w 0x7140e482dd075e 0x29f415b84830fa6 0x20dc01e884a85bb 0x17c44fd482190f6) (w 0x72469c497f8ada 0x17f419882a90532 0x18043c0874512fe 0x121c11b82df1042)) (q (w 0x151c1d885e50bd6 0x139c53e82b7155a 0x349c189881906a6 0x14e41e487ae846f) (w 0xb7e693889f0846 0x1f341e4ccc31091 0xc641918d2705be 0x2ab465f81e3051a)))) (q (q (q (w 0xbb216fc353056e 0xe623d7c7d3038a 0x30e420983d5082e 0x8dc16f88050bbe) (w 0xc4c40c84e7008e 0xd4c3d78481177e 0x29f430982dd1032 0x942d48313056e)) (q (w 0x2144ab42378ce2 0x25407f84cd098e 0x290c60042dd890a 0xb7e445812b0f06) (w 0x2a544c486bd113d 0x4ac3c187851486 0xe6c16f43999a4e 0xb7427580ff090e))) (q (q (w 0x941898671046e 0x10ec26e8452846f 0x130447c42dd898a 0x724659831f0bba) (w 0xfa4646808103fa 0x122c07e88dd05ba 0xadc24b84930092 0xb7617886ff14fa)) (q (w 0xec434981fd0101 0x1a4a0fec49308fe 0x139c275847d00f2 0xbc437f81fd05ba) (w 0x108c59f850683fb 0x260c0d2867e85bb 0x1a5216fc2dd105e 0x222c69385a903fa))))) (q (q (q (q (w 0x941898d85046e 0x1e1c35b82de83fb 0x124c44284970256 0x8dc44581fd0626) (w 0x131a012c0251b0a 0x3420fec4cd12ae 0xb845de417182e2 0x14dc1cd84871a82)) (q (w 0x143430087831486 0xc4c44588850b1a 0x1fc1b3423785e2 0xba417582b90576) (w 0x8dc23e8db305bf 0x9c27584e705e2 0x20aa11bc313004a 0x2cbc431883f007a))) (q (q (w 0xb8417988d285c3 0x9418982370a8e 0xb861788c6a846f 0xb7c55f8201006d) (w 0x2192100c0f505e6 0x13ac40c820119aa 0x124c1708025004e 0xb72100c313046e)) (q (w 0x30243c386b71536 0x8de024888b110a 0x14dc1cd848701ea 0x221460487831486) (w 0xc4c556888b1a4e 0x32ca16fc2f10402 0x125c11b436780f2 0xbc4100831305be)))) (q (q (q (w 0x8dc24982e0846f 0x2afc67a42378626 0x104e1a4867885bf 0x94100823702a1) (w 0xe14056845e82a3 0x276c0f9868b0e4a 0x21942868b5d0b1a 0x1eb43f0834b10aa)) (q (w 0x11cc255888b110a 0x9601281510626 0x20ba056c5410991 0xd1416c4151940a) (w 0x20fc52788508403 0xf64207844e846f 0x25c37e434b87b6 0x2f1a1c2c483090a))) (q (q (w 0xc8c4a043d9857a 0x117e68684cc88a7 0x31aa23fcdc1063d 0xd424544818926) (w 0x10cc22f44c18072 0x2bac1ab8809120a 0x187c54c807b0c32 0x94274802709d2)) (q (w 0x1aac50b40258626 0xc4e2a385e4804f 0x117e0f6858d13a5 0x2c2a2d4c2bf1321) (w 0x14542a64613855a 0x19fe17886fe8ce3 0x1af653b84dd11cd 0xc7237ec57f0bf9)))))) (q (q (q (q (q (w 0x236c26f87db047e 0x213a18ec4dd191a 0x4426044dd9986 0x152c6c6860289bf) (w 0x1c9658e884e8dff 0xc823d7c23b063d 0x1f415f824b8496 0x1aec4e048198106)) (q (w 0x4428f48218f06 0x241662285b891f3 0x2b221cbc499072d 0x2c4cb49418b52) (w 0x25044abc4d90bf6 0x2fba14bc291052e 0xa5c005c49d0016 0x185c1ac8ac8852f))) (q (q (w 0x2d9c0674297852e 0x26466b5886a9283 0x223c435870d10b5 0x3c4ab4997906a) (w 0x16b430a84ef0016 0x127463c400b852e 0x2c2768a8a852f 0x2fc45b385668017)) (q (w 0xe942268c3a92af 0x2c03d8ac893b7 0x27ee32c85068017 0xa62527c0c708d9) (w 0xa2a11cc2390546 0x2cd2145c3670ffe 0xa8e5d38b770eae 0xd9e6a684d71bbd)))) (q (q (q (w 0x11aa53bcdf91669 0x5ae0d3816b02da 0x13b41f78adb0999 0x2d142c2885c82db) (w 0x2a6e4f3864a9517 0xd2a541ca831091 0x187c00543b5876a 0x16e4547892e8017)) (q (w 0x187c4064abf9b2a 0x2bae30f861695b7 0x2c2e2dc8a1b125d 0x18da5a2c9490a59) (w 0x1f744684b5d981a 0x1084225819f0346 0x14042818a1b13e2 0x1cbc3908753162e))) (q (q (w 0x25f44204b8f8542 0x2e3e5c78b91909a 0x7c00e86430f81 0x25f443d401f971e) (w 0x27c443e4b8f914a 0x1cbc0ea87531422 0x7c5c8829f0a1e 0x21f200fcb8f0a1e)) (q (w 0x1cbc3a989f11912 0xcb431941d58542 0xcbc1ff84d50e2e 0x1ff44258cc91272) (w 0x7560ea884d0f3a 0x229443d8cc71095 0x143c0ea801e8e5f 0x1364263401f8e5e))))) (q (q (q (q (w 0x1cbe2b78c4c83ab 0x1dc44b88a95157d 0x330c4264abf8ed6 0x2afe55f85d5114a) (w 0x2bb25c7cd2f0429 0x22825c8c5cd1b0a 0x21f444988a50cc2 0x2a8e551870e977b)) (q (w 0x22c00a800f075a 0x13a41ac8ce3155e 0x17ea5dfc4ef09da 0xa1c00f4bc7951a) (w 0x17f418c856d0392 0xb241658323039a 0x2f843b58975055a 0x7e2e585430ba2))) (q (q (w 0x2ef6452856f1779 0x23e627784ed11f1 0x172c173801f1779 0x47423384a7022a) (w 0x119c05f84a7023e 0x2efc27484ab08de 0x2e4447c826f0016 0x19ac0ec8632803f)) (q (w 0x11ac2538105018a 0x305405f8b9f02ae 0xab42eb87c706f2 0x18fc5f08ce1011a) (w 0x25944b886f30f22 0x1dac3b887690eea 0x34042e8829b0552 0x13b4546860d177a)))) (q (q (q (w 0x332c1c484e909de 0x7141ca83f500ca 0x147c12083190646 0x2e442e588f9003e) (w 0x7e26c800b177e 0xaa615783251991 0x2c2ebcbbd1772 0x1f0a3e3c01f09d2)) (q (w 0x297c3e1c8d51412 0x17ec5658c0e91ab 0x235466548f98bee 0x136400f84ef0f8e) (w 0x12f61ae84bc803f 0x441208ce30631 0x2ca44254241857a 0x1f1e44f889110f6))) (q (q (w 0x13b409f83f30995 0x297e55085d091ab 0x283a546c2a90df5 0x7345784aa1833e) (w 0x28442268c4b1506 0x2a0e43c889f0ade 0x2a2c55f856f0f8d 0x160c3ff828b00b6)) (q (w 0x2a544758a830c3a 0x2ab42a185d10ee2 0x4741ac8083010e 0x2cc0668491023e) (w 0x28545f78cf902ca 0x2c0c04184c70016 0x596043801f098a 0x235e18a88d70bf9))))))) (q (q (q (q (q (q (w 0x541d680111545 0xc6464683e90116 0x1f1c2c28a8287d3 0x32cc54a88eb157e) (w 0x71408f811d0ee2 0x147c5dd85d11a56 0x15b450a8bef0a86 0x17342fe850b16ce)) (q (w 0x235c1f4830f06ae 0x239c09f814515da 0x2c0b284c7098a 0x2fc42eb411d803e) (w 0x2c00f84c5023a 0x8565f88214823b 0x237404a84330ef2 0x1c4c2458491031a))) (q (q (w 0x131404b84c7023a 0x21ea08ec165003e 0x4720b2c8911522 0x2eec50a411d89b2) (w 0x131426387791a96 0x2540c6821509b2 0x2ef4389848b0922 0x136426384c5012e)) (q (w 0x7e08e801f0016 0x14ec47183431169 0x170c2e384590b1e 0x3744e28c2915aa) (w 0x59444f411d874a 0x132c18a85fc82cb 0x335c3b6857d0ace 0x343c1ec82c10b9a)))) (q (q (q (w 0x184426c84ef134e 0xe8433442158c1a 0x1bcc3c883bd173e 0x30543b8876902be) (w 0xabc137897d07ba 0x22c22683250baa 0x205c43c888f10d6 0x10846f143e98fd6)) (q (w 0x2eb405580e50b86 0x2b1c5f489ab077a 0x1dc447586f3074a 0x175e2e887690f22) (w 0xef44b68d591829 0x11345bc8339064a 0x16ac2eb886704ea 0x1dac4ba8ab71256))) (q (q (w 0x1dd431f8769118a 0x17443b886f3011a 0x8ac1858b448b57 0x6042b1856b0ada) (w 0xbac07385cb05de 0x14ec0f1827f05da 0x170c2e384590842 0xef45d680d3005a)) (q (w 0x4b41d28ac71356 0x34fc50a83890996 0x1b144b8810509b2 0x1dc447586f30ed6) (w 0xb442e887690f22 0xfc2018cc685d7 0x196c38c864709aa 0x2bd45bc83a30c6a))))) (q (q (q (q (w 0x11344be83bd0786 0x1f9400a886704de 0x18fc04685ab05d6 0x1dc43ba89750de6) (w 0xfa425585d10ed6 0x34fc50a8389020a 0xea45d6403f89b2 0x31433286570b1e)) (q (w 0x1e4435b8be7173e 0x1da43b983dd182a 0x174419282af04de 0x201c43a8863075a) (w 0x4141f4803f0fba 0x136469f8a150712 0xfe26c8d7b094e 0x1f6c0338b7b1519))) (q (q (w 0x136450a80c70196 0x85401f83ed17e2 0x13b427786110c1a 0x23600f800b09d2) (w 0xfc04684a70ec5 0x13bc27684e90016 0x7c10a860d0c22 0x132c5f88a14807f)) (q (w 0x17ec3ed816702de 0x7c26c803f0bee 0x1fc3ed8d4e807f 0x129c1f680c70196) (w 0x136450a8bef1a7e 0x14ec47880e6811b 0x170c22c8179034a 0x2fa423d858f0a0e)))) (q (q (q (w 0x1e445d687231356 0xe9437686f3122a 0xe2404640e7889a 0xe9422680e7077a) (w 0x224c13789a70b4e 0x207c43e8aaf1142 0x7c01f87c10fe6 0xc1a01fc00b09d2)) (q (w 0x145c62d408d8b8e 0x13642bf8d8681cf 0x7c01f8cab05d7 0x17341558cc887bb) (w 0x14742fe832317e2 0x2e3c09c8ce70fb6 0x7c26c84c7098a 0x219a1f4c3dd007e))) (q (q (w 0x63449a44219522 0x5b22d5c4c70762 0x5b62d283ef0e62 0x2e3a210c42110c5) (w 0x131a2ebc3dd007e 0xb3231ac03f1bd2 0x17f41de80bf0646 0x1cfc4ba86f5142a)) (q (w 0x155445e8a910e72 0xe9415786350b06 0x13142d58d2f1126 0xf74437803f003e) (w 0x175c042887d089a 0x2c1f488a10a1a 0x27d4265401f89b2 0x1fa01fc393081a)))))) (q (q (q (q (q (w 0xfcc6468c670482 0x13bc276801f007e 0xf764c98828859b 0xccc1c98d8518c9) (w 0x7c2fe8c8d0662 0x18c46a42cd859a 0x13b4007801f0bea 0x25c43db838909de)) (q (w 0x1c3c2b785d10ed6 0x13b4166800f0022 0x18c30342cd89de 0x151402383d687d3) (w 0x17d40b78a088b57 0x332a2ebc01f08de 0xb3427785d70f86 0xfcc2068d328baf))) (q (q (w 0x181e276846f1a7e 0x8a40f1820d104d 0x9843088b6f0532 0x17dc191826704d2) (w 0x8362b6895f0bfa 0x33841068ca30a4d 0x1da46748971118a 0x8362e982fb0ed6)) (q (w 0xd7417389ad05f9 0x13a4011800b041a 0x4f41e783d100ce 0x26a4665846b0176) (w 0x5cc30383890726 0x2ee166801f0bae 0x4f61ff83f90a01 0x16244f3839108e9)))) (q (q (q (w 0x15442a587cb0462 0x1b942378d3f07be 0x1d7c09e825f0dba 0x1e4435b85270712) (w 0x1da43b989710e8a 0x15bc28785d10ed6 0x2cd438781bb0052 0x2ec0078011002a)) (q (w 0x13a400f83b7059a 0x2ee26c84ef09da 0x17ec01f826b0b01 0x2ec30684d90bee) (w 0xb4c02e403f803e 0xa34176885f055a 0x23242d482bf0162 0x34c40d285fd0646))) (q (q (w 0x2fc26584c31072 0x2fbc50a89f50936 0xd642748893003e 0x17601f800b155e) (w 0x152c28385b506f1 0x25d43a486b70da2 0x69416486b10d66 0x34fc41c83df064a)) (q (w 0x146450a849b017e 0x229443782af003e 0x15bc287805d0016 0x1364005803f114a) (w 0x1c6c646824080bb 0x2ee27784ed18ce 0x19c45b989ed07cd 0xea448387510f96))))) (q (q (q (q (w 0x1cac4b8845908ae 0x149c61985850f16 0x2ec43782af1142 0x224c3f987c10956) (w 0x22942b7850f09d2 0xe4c1c4800b007e 0x136402e8b69003e 0x323447a85fc807f)) (q (w 0xaf4651838907d2 0x131c09f85f51a0e 0x136401f801f11ce 0x23141d38b9480bb) (w 0x149c2c2872b0f16 0x217c19b88a1055a 0x2b343bc83191126 0x235c6468aed083a))) (q (q (w 0x4fc1c48b031a96 0x27d426288e707d2 0x1f0400f84d9098e 0x22942b7850f103e) (w 0x17601f805d0016 0x2d6205dc3591b79 0x7c01f820d9b9e 0x90621781fc8463)) (q (w 0x33fa118c4d90461 0x2c0c6bc808500c2 0xfc26c84c7098a 0x1ea01fc23100ba) (w 0xaa467e405d842a 0x8562e887730cf6 0x8e2118c0b50581 0xcd4308800f03fe)))) (q (q (q (w 0x17f42fb816f1192 0x8c42e6855d0ab2 0x1c3441c42319792 0xa36437885f1126) (w 0x2fc2d58231042a 0x17469f87cf080e 0x13645f78a150936 0x13a401f801f0016)) (q (w 0x32f210ac4ef09da 0x83400f42a986ba 0xfbc49f420d842a 0x13641064215810a) (w 0xed41218032841b 0x1f6c2fb80cf0c1a 0x13b4274849b05f2 0x136400f803f09de))) (q (q (w 0xa3652f828c859b 0x35ec05f8231132e 0xf3c2a2856d1762 0x13bc2768389019e) (w 0xfc02e84d9003e 0x2c274820d059a 0x35fc52f8d6a8463 0x15b429781cd03f6)) (q (w 0x25d44b8807f0486 0x2dda0fdc5d10ed6 0x545958a7711c6 0x17443b488c503f6) (w 0x296466c41fb956e 0x90c19c856d05a7 0x21bc450871b10be 0x32020fdc2fb03f6)))))))) (q (q (q (q (q (q (w 0xb041768325066e 0x1bec01b871b0e12 0xf440fd40379792 0x15b414641fb8712) (w 0x2fc46489970bfa 0xa340fd846a851b 0xa8a0fdc4d90712 0xa2c2fd808b0646)) (q (w 0xf440fd860d0b4e 0xdc17d828d08d6 0x174166877b0462 0x13bc276838909b2) (w 0x13a400f803f041a 0xbac0a4405d8016 0x2794435414980ce 0x10ac447883510b6))) (q (q (w 0x1dac3b48971118a 0x2a9c16941fb8ba2 0x40401b81fb1142 0x17f42b68555091a) (w 0x4fc17c816706ce 0xfc005814900c2 0x83400f83930712 0x17426c84c5098e)) (q (w 0x30540228d5c806f 0x26bc24280bf076a 0x4fe02984d90936 0x75c41e89e5104d) (w 0x25d44628aa50eca 0x5262e8876b0ed2 0x8842468d7f1a76 0x4fc5dd82fb08d6)))) (q (q (q (w 0x99c13485cd0386 0x2f242fe8ab70646 0x14c03387db0a3a 0x51409c807d031a) (w 0xfc26c84c7006e 0x83402e83930712 0x85201bc00b003e 0xfc02e803702da)) (q (w 0xa1c0a48d7e806f 0x15b42fe8323186e 0xce4570405d83f6 0x21bc449883910be) (w 0x17617d805d0273 0x20aa09fc9cb1069 0x15e458d41499396 0x5dc181416d818a))) (q (q (w 0x944021810f1756 0x193c35086570c8e 0x9642bc858f0c96 0xb244e5816c8387) (w 0x14ac12c810d055e 0x1dac4ba897114be 0x1adc58b87750c7e 0x5242e887730cf6)) (q (w 0x53c14d8323027e 0x156403382990bfa 0x7fc26582390ac2 0x2741c9838912ca) (w 0x142c1ae82bb134e 0x17443ba863f17a6 0x169c27484d902e6 0xdc27684ef001e))))) (q (q (q (q (w 0x4fe00f820d007e 0x5b65a285b30291 0x75c15781c3104d 0x1b144b88a5f0a56) (w 0x43435b8b170ed6 0x70e2e887730cf6 0x70c0eb89bb104d 0x367c29c816d0a56)) (q (w 0x15642fe83231322 0x78c06980230996 0x4fc17e80ed05ce 0x25c44ba88eb0c7e) (w 0x17443b587710eea 0x4c1c48549076e 0x13640b989a704de 0x13a401f820d003e))) (q (q (w 0x3c1ae82bb0016 0x2f4c28584ed09de 0xfec54d40ed806e 0x1adc62a847703a2) (w 0x1b5c5268953173a 0x53c14d83790da6 0x8e42b080670532 0x25940ff80d30996)) (q (w 0x4fe1ae85a70552 0x4fc4268b051459 0x224c41c8325034a 0x1fcc40f886f1142) (w 0xaec5e980ed0f82 0x5cc4d383930712 0x13bc007801f09b2 0xfc106803709da)))) (q (q (q (w 0x2ec2076c00b09d2 0x1741e882c9017e 0x25d42fe80cf0646 0x174c0fd876b0ada) (w 0x4e455b84d90712 0x2c26c817301da 0x13a4009820d003e 0xdc277800f134e)) (q (w 0x172076c03f09da 0x169c24683d10c36 0x33dc0598b011762 0x131c673859b02e6) (w 0xe2401f800b09b2 0xdc009801f041a 0x7443f3400b81da 0xde1ad861c803f))) (q (q (w 0x252a01fc2410999 0x260c4da405d808a 0xc8c50b40ed905e 0x16140e885928273) (w 0x15bc52e8a111272 0x4fe3f08881110a 0x23ac54a876b12e2 0x2c5c3b488c50ee2)) (q (w 0x221c2e887730d6e 0x2d320b6c26f029f 0x7341434173855e 0x220410d88648387) (w 0x13a4005816c83f7 0x836005888882db 0x2a84283416d82da 0x85622683a113e2)))))) (q (q (q (q (q (w 0x5b2118c29f0739 0x20f20b6c00b004a 0x31144f8423996ba 0x219459688428483) (w 0x115c59042519112 0x1f9c5d684750b1e 0xb640f980e301ca 0x1da446287910fe2)) (q (w 0x215412482b50bb6 0xa2e3f0880b0f5a 0x163c2e18b070a75 0x202c3d68bad08ea) (w 0x1dc4475876b1102 0x1dd431f87690f22 0x2de45cf801e851b 0xc9415789b30592))) (q (q (w 0x1e4431f880b0f5a 0x1da43ba828d12ea 0x269c43285d10ed6 0x2c13784e91102) (w 0x13a40058217110a 0x219200fc16d134e 0x23ea0b6c8810516 0x7c27784ed0016)) (q (w 0x2224239814e803f 0x2c4d3826f029f 0x186c2d3821a842f 0x2194239826f02da) (w 0x2c444801f110a 0x2f2c6234217842e 0xd0c1d181e50437 0x2fec15682d910e6)))) (q (q (q (w 0x202c3d6808310aa 0x2a543b589750fc2 0x1dcc35b8769118a 0x1dc447585370736) (w 0xde2145c5850baa 0x81c0da83f50462 0xc8c64681a51392 0x16c04d882f05fa)) (q (w 0x34c14582d101ea 0x14dc679839b126a 0x25d4475867b0c7e 0x1dac3b887730eea) (w 0x161435e87ff0522 0x221c6778add0baa 0x1eb44058881110a 0x85c1378083010e))) (q (q (w 0x2c00f8359134e 0x8c60058880836b 0x1b1451d4217842e 0xb641cd89f68517) (w 0x1da447588c51216 0x215415a85db0ee2 0x2c44288650492 0x2c44381b5042e)) (q (w 0x160c6e6876a851b 0x1ffc567893f07be 0x85c146835d0c36 0x21c041801f036a) (w 0xa660058886851b 0x1c12146c5d1051a 0x12141d884950796 0x231416c80d3126a))))) (q (q (q (q (w 0x176446387691086 0x22144328855056a 0xa4c144800b00a6 0x186c10b8add066e) (w 0x21c0da828d0b4e 0x2c012820d003e 0x221c4c1872e836b 0x5140fe42179112)) (q (w 0xa262c4872e83fb 0x53a146c1f515a5 0x23ac44288550232 0x46600585d50ee2) (w 0x53e14f85730b75 0x83414c81190461 0x8c600588848233 0x2a5409f856f04e5))) (q (q (w 0x1dc43b5897111d6 0x2c2e88769118a 0x17443b88a951806 0x7c3bc82310b06) (w 0x7ec00588870232 0x56450541198016 0x46608c820c827f 0x22dc26685ef0c79)) (q (w 0x187430a88fb07de 0x7c0da800b006e 0x22446f831c806f 0x35b403d807d11ce) (w 0x16945fe88fb028a 0x6d400f800b006e 0x17bc11f8566806f 0x1ee1f788b71b3a)))) (q (q (w 0x185201bc0370231 0x31ca03dc5a500f6 0x7d40b640899292 0x176c3b488c5157a) (w 0x219442a82b5110a 0x18720b6c0370016 0x7c0da800b1556 0x20bc681880483f7)) (q (w 0xbb406980f1094a 0x78c29b839b1982 0xd7c5698ac11bc2 0x160c02988fb110a) (w 0x1dc4475803703f6 0x5b42e887730cf6 0x3c6005801f036a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(4,15089733908562725355524),(5,17114554581),(6,1540287703517159497),(7,113261375897747),(8,113261375938718),(10,963883581633183830),(11,15906611389),(12,342297763620593673),(15,17114587355),(16,9187478468785342161043),(17,117658147291287),(18,16711901396),(19,226503422304292),(20,10872832007),(25,10872832137),(26,10872873106),(27,1148554259119915195),(28,13355991186),(30,4899282969),(31,1053964373293850778),(32,145140366901257),(33,145140367032329),(35,11275534473),(36,13423018121),(37,13423149193),(41,128108004597946),(42,15089778950057228369924),(43,69823015346201),(44,89620667891861),(45,1148520721666203814),(46,64382716246792943017574548),(47,169328817618979),(51,13691617436),(58,14942214005766452543494),(59,25703448656),(60,113261375971486),(61,9408897945564792611003),(62,10872938642),(63,11745378450),(64,13892862098),(68,1333167756498239546),(69,113261375897702),(70,11584929111147557642266),(74,100065961246871),(75,13624737991),(76,1252047979033092119),(77,1148521271623344298),(86,1121514518205505689),(87,129660319644891343849947155),(93,9408686257138100986029),(98,1243008891927830546),(102,85772108734610),(103,129758010237125),(104,116558702772373),(115,56630687850546),(116,10256777031044749778962),(117,10256777044239291965458),(118,193528275206296),(120,9408956490710345433209),(127,819742003801809042),(128,963857191877664914),(129,69826370994224),(131,1724912746170343449),(134,18791727109),(137,178125917454405),(138,990909029164458135),(139,175934544527385),(140,1148554260126589142),(141,1720503712730833002),(142,59489890163013391590583464882698584068),(146,65289373781066162262687892),(149,210022425870463),(156,169337474703396),(158,23622950981),(159,792306108178103035390045765636),(161,118478825963314075041660934),(164,11806753960271714664496),(166,8043699248328822980763),(167,202317522362413),(168,1441268439192158268),(170,470965917450381615364382445435432260993030),(172,175926021586973),(173,23622918173),(177,129660688624812113319378964),(178,13208922716750010499178),(181,118761551306910),(184,121510263193749),(185,20670013460),(193,15975290227836303171606),(194,1116992771199557683),(195,7969822187946138304648),(196,7969853728537095381128),(208,193520220741657),(211,10805821596),(212,65289410679062857648423062),(213,10805805208),(215,195720317820963),(218,17114554543),(220,8560118009301235474568),(221,10872832005),(222,8560095491302897246344),(223,11806817010670994260027),(224,75262642876032423065501846),(225,70124486759215669034680357),(229,71032730672951778725888163),(231,1541626550355567458638367574507524),(233,1441321209710395437),(234,122060489269402),(237,13209309965288223506479),(238,11275640994),(239,11544076450),(240,11544101029),(242,1585436398524448797),(243,1612349146650714147),(245,1612358492499599401),(247,1585442998010216480),(248,196819493969955),(251,10846928735012546469922),(252,1585442998144450592),(254,8634076146023695605919),(256,1396185707164614678),(257,95668787273890),(258,100067236438178),(260,20669816852),(261,2916357),(262,140204377333880),(264,162730472685576),(266,500954132330151616249995368688034422767620),(267,1117021364677050478),(268,14832804012),(269,61146719136105276991235381212508897284),(273,572017631990251552),(282,6369414459848786694579663816376346),(283,56221765983597650670051386),(284,819747498339295286),(288,196270073913392),(289,8781713157804248031390),(292,116560446873659),(293,70729171052474814881349786),(296,136353670447272),(297,202317522083888),(298,202317522141229),(299,175924880646176),(301,175929175818285),(302,10872832017),(303,1459208065542299714),(313,233653469503535),(314,170428262178838),(315,69953199399242806459587456653116620804),(317,1441244246580887584),(318,175925887361063),(321,126941269622481847776002086),(322,1441272834487590974),(323,70124486759215669169111176),(324,66527634784335),(325,229252335624218),(326,1612349146650828847),(331,1153058408100077721),(338,11879694508),(339,11879694504),(340,9408663734191960432790),(366,1585395725117882474),(367,4381532852685511190736385330036872),(368,1121515067961434281),(384,23891599365),(388,1441268440266637372),(393,1153058408301658280),(403,1121515067961319577),(404,69826169520169),(421,8560262140983932141704),(423,11437553313092523515929),(433,139650796044470),(434,1121514519010992287),(437,1477237307928551432),(438,14462490573459618586658),(448,1878046129221296178),(450,67103463635411934415077528),(453,1544782505105088537),(458,13691846853),(459,1153058408100339881),(460,1053942379638153286),(469,12027664488512367419458),(470,927851486079336520),(472,13826064583),(473,14362935495),(474,8560262145382314221704),(476,1585317651268821061),(479,3800470679781909274674),(482,1540348734533599314),(484,92366359584870),(492,15772115107),(494,10330996419976038088712),(500,990909029768831122),(509,23622950944),(510,1697913690542153753),(512,202317522116677),(514,128452353245149422426865732),(515,1712331),(521,314461253050830729126562807812),(528,108206756962795046262595642),(529,128653061865505),(532,15827801855187573358662),(533,195720318345284),(539,77077839544019371282784442),(545,3800335546501367627784),(548,180325074935878),(551,14027440332),(552,1153058408234557609),(553,851234210206638116),(559,4685936899572397129769),(561,995399983804268701),(564,990910679573102613),(575,846779546229661850),(576,1121514518205628585),(580,32702247757060326469492569090925101119817442705412),(600,139650191056955),(606,9408663732542290206870),(607,170432825581590),(608,122060220416146),(612,1121523864993865881),(619,121510733455532),(622,1144006672785457259),(623,8191322755908301471890),(634,139652943790294),(636,139652943757487),(653,17780432595306561345418996226648489988),(683,131402915176610),(698,13355938164155175510058),(699,23891632173),(720,1261090910939324436),(721,2555858464789129534723152861593606),(734,13578244850610369708080),(740,237501088940082),(758,1153058407294771353),(773,25636626463),(775,113812272791734),(777,210563054059575),(781,1148548761762848943),(785,14351864145614343290884),(786,846779546229620799),(787,14499438098204019703812),(788,10872873109),(789,14647012050793696116740),(790,71939794188723605458084010),(791,14794586003383372529668),(792,14942159955973048942596),(793,14794631044877875544068),(795,20670013481),(796,231457197359154),(797,855787295843999891),(799,3547457),(800,66527836299334),(801,66527030706212),(804,6789226075724734283926),(805,14315015698961427202052),(806,14499483139698522718212),(807,14610163604140780027908),(808,14794640053176776130566),(809,14942204997467551956996),(810,15347970310097510547478),(811,14351918195407746891782),(812,2892119),(813,14610172612439680614406),(814,15237289845655253237782),(815,233103042428978),(816,486447590541025353),(817,231453774987314),(819,3219733),(823,3252503),(824,13355938164705535516714),(826,32987496521733),(827,3449113),(828,24482445145825900224364548),(829,3514649),(830,3186971),(831,1121499123834806441),(834,235302065684530),(835,3514711),(836,3514715),(837,69826370822170),(838,118208372875415),(840,3252519),(841,9187320822454331687062),(842,128657088905326),(844,3449129),(845,8053252101),(847,3547433),(848,3186987),(850,435579043755315770397467999636953747382290),(852,2892123),(854,3652793136153727483908),(855,3449141),(858,3547445),(859,3514721),(861,3449143),(864,3547447),(865,3383611),(866,3416379),(868,3416411),(870,119857640259674),(874,3023169),(876,30830375736082308503060484),(877,229254751731762),(879,3219781),(880,3252549),(883,14462634706242028232770),(884,3252551),(888,3449161),(889,3481929),(891,3187019),(893,102265454215226),(894,129207381754029),(895,38387453542908282603651134),(896,3210102798083793805337),(914,11807060213846898098236),(915,100066430959670),(918,8523817063),(920,1071985917487964323),(923,4058770141607283318825),(925,1896075923175522342),(926,12618473766404204675126),(929,3449209),(930,3416427),(932,3481963),(933,14228406418),(934,199018987479114),(938,3023201),(939,463903750927867945),(941,227055728476210),(942,30830486434547406045691932),(944,855785096552456355),(947,968378385838825619),(950,71032767728592055201939643),(951,972894630654967954),(955,71939757218683061540380835),(956,1148548761762881719),(958,28186763326),(959,11437936188887758004327),(965,495455339551440964),(966,139654017573078),(967,1148547112294277310),(968,3383639),(969,481941790816616521),(970,9408807852129016660127),(971,12101528030948740112409),(973,59380540596265),(975,572013784102199369),(977,140198605373491),(979,195720318378052),(981,1540278906819698713),(983,6936818042713255731354),(985,19865600017),(989,12684951717),(991,210019204644991),(996,2089281327771039405301756061679620),(997,1630362445917511754),(998,69826169856038),(1001,118761685532818),(1003,130307900022971),(1005,15906726044),(1007,12618036865012607672345),(1009,1414163272303042586),(1011,2089303612203088261587729672962052),(1012,1071985916682657955),(1014,8781713157803979694253),(1016,1396149973305188390),(1018,8523817019),(1020,188022595969046),(1021,999917878961954975),(1023,131405465313438),(1024,1153061707239186583),(1028,131407344681151),(1030,1153061708111470767),(1032,1153061708111732943),(1034,981897980142665818),(1036,8633932013240480686234),(1038,495454789795627076),(1040,210560637919254),(1042,481941790480973874),(1109,972895730301067417),(1110,65288746528717261354745992),(1111,66527030820914),(1112,14462598659850004201478),(1113,1582191371073917402547305542893572),(1114,2089281327771555914135819929124868),(1116,1148547112361484495),(1117,8781708649255677542556),(1118,4058770141607283581001),(1119,995415377235370130),(1120,66527836299302),(1121,2809977),(1122,3383607),(1124,103914050592914),(1125,1541626551262151142884897198227460),(1126,196828621234246),(1127,196819762864166),(1128,1582216129875072045039775274549252),(1129,1121523864993988761),(1132,9187446923243293974664),(1133,14832853164),(1134,113261375897751),(1136,11437445230550093021225),(1138,3481957),(1139,999920078253678739),(1140,199025832583242),(1141,3481959),(1142,2941239),(1143,33249408106538926319484966),(1144,2089303614319446410256819423412228),(1145,51176616625322531406110407834294337540),(1147,195726290993188),(1148,140753193631930),(1150,1121514519010754706),(1151,17181548747),(1152,193521496465500),(1153,140753260478620),(1154,196270208417872),(1155,3383659),(1156,199018987479082),(1157,196819762864198),(1158,1342104578082299938),(1159,1121518367436087446),(1160,1769969080590188548),(1161,195720318345252),(1162,3383655),(1163,2629943),(1164,8120655908),(1165,968391031363518614),(1166,1558366973212639306),(1167,1540287703517159503),(1168,1153051812507123899),(1169,860257355198947366),(1170,3137879),(1171,1153058408301518853),(1172,968391031363125319),(1173,20669939717),(1174,20671053829),(1175,109962437730344),(1176,195719982514212),(1177,13208364209366475857993),(1178,1148538315932745878),(1179,3088753),(1180,8121049156),(1181,3383679),(1182,3137657),(1183,8191340768108593004690),(1184,128107803115717),(1185,56629412716585),(1186,229251530129428),(1187,990910679573176521),(1188,102265856147493),(1189,64382716206256697879199880),(1190,986406529182982294),(1191,33249260510082084213694514),(1192,1153058408234655928),(1193,3449175),(1194,1058466323385409690),(1195,1071985917353828522),(1196,69826236997680),(1197,855786745887121558),(1198,572013783364026447),(1199,128655075156022),(1200,1860056470931521615),(1201,8523309097),(1203,572004986935361598),(1204,14647124667723489001476),(1205,25636626487),(1206,170428463505446),(1207,170432825581606),(1208,3416421),(1209,8523817070),(1210,3416373),(1211,2629941),(1212,231453036789830),(1213,1067474072261689492),(1214,8120926281),(1215,7342868649337962796115985582350434),(1216,819742003801809045),(1217,14228717649),(1218,196821105041446),(1219,196819494158374),(1220,196819964190790),(1221,196821105041478),(1222,544992185868279881),(1223,66527366266918),(1224,169337274302566),(1226,230905965559888),(1228,23622918176),(1229,14362107990),(1230,210015244214327),(1231,968391031161823382),(1232,1144051209113419862),(1233,14832795845),(1234,140752119775435),(1236,8634062631925674623125),(1237,1540287703248683081),(1240,11437553330685045260313),(1241,20670013476),(1243,175925820317728),(1244,175926021677081),(1245,169328750338073),(1246,175925551824927),(1247,210015244607591),(1248,170428463505430),(1249,170430141227039),(1251,170427993604118),(1252,153933574250518),(1253,175925887369241),(1254,23622918169),(1255,824256599484973119),(1256,23891632196),(1257,4685968424769788723238),(1258,986391685037899923),(1259,2547993),(1260,231454446207012),(1261,495452589698654256),(1262,120960574455877),(1263,15839232093),(1264,12617359453),(1265,229263878537266),(1268,1603340847549096009),(1269,12685025454),(1271,23622975519),(1272,202317387866160),(1273,202317522370633),(1276,982950687764291913615419686916),(1277,23018995744),(1278,23019380846),(1279,486442641329111076),(1280,15839494205),(1281,66527702040612),(1282,175926021685273),(1283,25636626491),(1284,128657625940125),(1286,495455336665579552),(1287,193141617527008043445176549380),(1288,8121049124),(1289,25637150847),(1290,120410819035284),(1291,169328817659940),(1292,23623073865),(1293,202317522370601),(1294,1396163717401862169),(1295,11946778787),(1296,1540278906819895321),(1297,1121523865061089433),(1298,23623073817),(1299,66523809259540),(1300,23019094048),(1301,414378999977271321),(1303,169328817545236),(1304,8120926233),(1305,1540278906819960863),(1306,441400597741617202),(1307,15704973459),(1308,2810167),(1309,172627486793754),(1310,1612349146650828835),(1311,65289927183393321821347976),(1312,27717001271),(1313,3449191),(1314,3137895),(1315,69822679760934),(1316,33249260510079333622497321),(1317,13208364209366475661353),(1318,3449189),(1319,972894630654976147),(1320,1603409575146987618),(1321,28186763374),(1322,56630352240681),(1323,25636626535),(1325,72241988714110318246510746),(1326,195720318345257),(1327,66527702081604),(1328,15385557452097843511332),(1329,968391031162069145),(1330,140754602672239),(1331,1333105624627855385),(1332,24763924560),(1333,169328817659924),(1334,197369720045648),(1335,3137905),(1336,8523702345),(1337,118208372924567),(1338,175925887311897),(1340,235851418828832),(1341,25703448601),(1342,15168135351),(1343,193520221159449),(1344,193520221102105),(1346,4058747620859629420614),(1347,4058747620859629420617),(1348,196823789453415),(1351,23891632169),(1352,1612349146651091017),(1353,1477237308465422404),(1354,3481969),(1355,67405768890801585246396594),(1356,140204444598494),(1358,69826371182662),(1359,69825901289545),(1362,169328817692708),(1364,8043757814362546061384),(1366,1917027),(1368,1153061706769293471),(1369,140753327759565),(1370,1121517267924459668),(1371,12483739699),(1372,120960977461407),(1373,1927601120567115846),(1376,1736803),(1377,13758865594),(1378,1076469725167837367),(1380,1153058408503091386),(1381,15906717853),(1382,999917329072120009),(1384,229262402142258),(1385,196819964190758),(1387,119860995219539),(1388,7969898771128894758983),(1389,1148554809949216943),(1390,1148548761561784510),(1391,1058450378654703779),(1393,119860459299015),(1394,15705210989),(1395,1540278905007923225),(1396,14315164335341316472836),(1397,140204444598462),(1398,117110539182226),(1399,109416420706174037771739178),(1401,188022595969094),(1403,7969912284680583135378),(1404,1067481769782395051),(1405,1058450378587521197),(1406,140204444549336),(1407,69823149596697),(1409,128656686538949),(1412,17181671533),(1413,1657434625310310508),(1414,2285845),(1415,1153058409375260825),(1416,206724830806106),(1417,229254751731771),(1418,1153058407294886041),(1419,2883601),(1420,1144016572148334655),(1422,175926021685289),(1423,4161232937),(1425,15121510078609214046209153087049875460),(1426,1153058408100192409),(1427,1720504262822486143),(1429,927837191354384408),(1431,17047027771),(1432,1022421581367271574),(1433,1396185707433091094),(1435,3137857),(1436,69823149604889),(1437,23019094089),(1438,995415378645057725),(1439,128656283091025),(1440,202317522141225),(1441,15121652085187000624538223610226065412),(1443,193520221134921),(1444,193520154026057),(1445,990910129817288857),(1446,169328750510100),(1447,986405430141468826),(1448,1878054926790713394),(1449,1878059874593038386),(1450,999917878961954969),(1451,999917329071923353),(1453,15385557452097843511337),(1454,7181131817),(1455,1153058409375523029),(1456,1121517267924459716),(1457,193528275206236),(1458,17115818597420148480787023611411087364),(1459,15906439365),(1460,128657827389637),(1461,120960977592474),(1462,23891640325),(1464,1769930048330178578),(1465,24696963149),(1466,188572821504050),(1468,21475319839),(1470,176475643199508),(1471,128657222557782),(1472,136355146301539),(1473,1612349146651091011),(1474,139650259116158),(1475,169878573359129),(1476,1873523836016967716),(1477,27918327870),(1478,206724830511158),(1481,83570937184261),(1482,51509674140279809521464314400583319556),(1483,1121515618521759768),(1484,193519348686880),(1485,1117021358972141679),(1486,231451761541156),(1487,188022326992915),(1488,188180185188519328770460614660),(1489,12214804485),(1490,1117005968963780728),(1491,927837192025522216),(1492,1153058408100200601),(1494,1860047126156468294),(1495,14228119663),(1496,120411020501140),(1497,578493317627761946534930953163900851453958),(1498,12550823990),(1499,2629947),(1501,10403119253),(1504,120960977551519),(1505,990912328101986453),(1506,1558295504352665629),(1507,1153042465181704379),(1508,15772082339),(1509,1657385143193149513),(1510,990910129816936596),(1511,175930383753241),(1512,1058456975657246874),(1514,75263823616291722141278360),(1515,128106796474565),(1516,8523309081),(1517,10256777031044749778965),(1518,231454110531634),(1519,175926021677097),(1521,75262642858015275777015958),(1522,990910129817329860),(1523,23622557717),(1524,188022327418947),(1525,2892097),(1526,1243011640975335442),(1527,120411020501188),(1528,13624737989),(1530,990910679573160136),(1531,7748727318113949533057877208006722),(1532,175926021529625),(1533,67103315993896003271114898),(1534,1148534467038011579),(1535,1878059875398467634),(1538,58829375422505),(1539,8523702340),(1540,25637503103),(1541,1896075923175432265),(1544,175926021685295),(1545,10183012588691168362517),(1546,66524480421908),(1547,6369414459848860486064506487029797),(1548,990909029701714068),(1549,14966915271),(1550,1004421478589464726),(1551,1071985919098437788),(1552,34088820293673),(1553,1153058407294886057),(1554,990910129817362633),(1555,169328817414163),(1557,1396146124410445846),(1558,633902376736029476273035395222),(1559,27985068067),(1560,28253503523),(1561,486442641329258546),(1562,9408956492909435535480),(1563,12684927138),(1566,66527030820923),(1567,1603450799382822948),(1568,140752252813353),(1569,963211045192985788600021024774),(1571,61146719064304150249773517953772339204),(1572,1342104577746755623),(1573,66527701835824),(1574,66527836340304),(1575,855786745484386458),(1576,8154307660125851435165),(1577,170980635459634),(1578,23891599405),(1579,172627285237786),(1580,441397847418920982),(1582,202326045212752),(1583,4685914397519326462002),(1584,194067963543584),(1585,29621892683356498238521369),(1588,121510330605755),(1589,1121515067961442473),(1590,463921344993181769),(1591,24482998557155310765654020),(1592,27649507360),(1594,8120827936),(1595,162730472685604),(1596,1153058408301404313),(1597,1153058408234295449),(1598,28790358048),(1599,1751954682080706564),(1601,102266796236921),(1602,8120770585),(1603,145655974592827369775372087065332959723524),(1604,66527702040617),(1605,1396185707164614694),(1606,13691756731),(1607,14764843069),(1608,544994385696800818),(1609,128657222639702),(1610,20669939757),(1611,1121513418693992617),(1612,1121518367436087494),(1613,13578199813512034140207),(1614,871523691927290891933562486788),(1615,21475344413),(1616,999917328266371222),(1618,279256165601640484),(1619,66527634800690),(1620,7748737179928536990979777603788882),(1621,8670969634171584471212),(1622,202317522370607),(1623,1144045709810909342),(1624,8670825501388973662362),(1625,8560118008201522495624),(1626,1144027566728003710),(1627,13909817926201079382052),(1628,136902687924377),(1629,13577857572929260019792),(1630,7010587004609718722710),(1631,855786745887121574),(1633,7382851625),(1634,122106156644342787438133278),(1636,8117526766913092812850),(1637,1053963273782206618),(1638,139653681234029),(1639,972895730435416214),(1640,118761685844118),(1641,8633832901059839606839),(1645,767593554413274295213503209522),(1646,175925551816736),(1647,129757137699003),(1648,1603410124566347844),(1649,1148531167496462499),(1650,139654621659356),(1652,1117021362931138618),(1654,128657088438375),(1655,15705210979),(1656,1441254145541324862),(1661,139652205330600),(1666,12987949109529419816992),(1668,94909827262544455701856282),(1669,102263105118266),(1673,8670992119180412764308),(1674,1153061707239121071),(1675,7896044216645155479575),(1676,139650460352638),(1677,9187478466035623321762),(1678,9408825884671951364297),(1679,118761685737651),(1681,8707723493685574607012),(1682,927846539149631651),(1683,15704514671),(1684,12618536800307320078391),(1686,1630420720033644618),(1688,130307833028780),(1689,129757137707194),(1690,1540287703248683075),(1691,122608030015637),(1692,15704932514),(1694,9371999949412451016790),(1695,990912328102264981),(1696,8670942610373790326962),(1698,1062978718233108643),(1699,972895730300895381),(1700,837769594772381754),(1705,17047609503),(1706,1144050657008746559),(1707,9408902456310104449197),(1709,25637077119),(1711,14094456499881630875806),(1712,990910679572783257),(1713,102263105044543),(1714,10872905879),(1715,900822188578897983),(1716,100062403747899),(1718,1058450378587398298),(1719,8633895973994342350907),(1720,113811936993429),(1722,1053959971824058454),(1723,6789226075724734283925),(1725,8117553799512148492474),(1726,12618536826700967854134),(1728,100064081788991),(1729,128650981457988),(1730,15705006227),(1733,1053942376886517823),(1737,52178486636574304610812633008891363332),(1738,13577857590521580322922),(1739,12618536816803350102098),(1740,13577641400147280494650),(1742,1058467972921122988),(1743,196819494387719),(1744,71032472495102539003814066),(1745,195719647174733),(1746,13208364209366475874383),(1748,9150512907099087233144),(1751,999917878961782937),(1754,199018786119754),(1755,117660227125299),(1756,175926021677104),(1758,7010609527555859275949),(1759,15495544278082228994074),(1761,846779545692692634),(1762,1243039128766054421),(1764,15704514681),(1768,76775460533154430259110044),(1770,139653681111143),(1772,1261055728110739476),(1773,1153061708312797359),(1774,8634067138825112166552),(1781,105015575634082),(1782,9408893441964292685998),(1783,1053944578661269562),(1784,66524413313044),(1785,16040935583),(1789,176482891382843)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ba0b6c91910c9 0xabc18541fb9372 0x17443b586c510ca 0x11425081248463) (w 0x8a405f819b05c6 0xb241ba829b0442 0xc946dc81cd05de 0x9440b681fb055e)) (q (w 0x18fc3b58975066e 0x14c43285d10eea 0x169430e860f0016 0x7c08c803701e2) (w 0x14e2c8828c806f 0x130201bc0370419 0x2b7c26040f199c6 0x8fc19889d501e2))) (q (q (w 0x3c26f40f19b3a 0xdc2d68adc8233 0xfc49a4125836a 0x4640928193031e) (w 0xfe00f8037036a 0x21aa092c9891109 0x35a4678416d8c82 0x5b60b686410443)) (q (w 0x5b2128c0f31941 0x9442e987750c7e 0x3c408c839b0762 0xdc56e8583036a) (w 0x7ea146c03f003e 0x18fc43282938492 0x253407985d30eea 0x6d40788119051a)))) (q (q (q (w 0xfc00f800b006e 0x1dc44758124851b 0x3f449a839b0ba2 0x6d408c800b051a) (w 0xdc56e8583003e 0x14042da813e81fb 0x5b42c8850d1b3e 0x1adc3b888eb19e2)) (q (w 0x19ec08687750c7e 0x133c19b85d30ee6 0x2ae446d824d0736 0x24d41d8825106be) (w 0x3f40c9803f01e2 0xdc00f81b50232 0x22142c28216807f 0x15bc42540f1910e))) (q (q (w 0x3c600580f081fb 0xdc07884951a39 0x12a41c240f1807e 0x36145fd41198016) (w 0x7c0788119075e 0x3c601f8085006e 0x3c421b836115b9 0xdc00f8085036a)) (q (w 0x8ec28f40f1807e 0x236c2f9809b14fa 0x1de430c8433098a 0x7c078803f06ae) (w 0x49651b893e8233 0x18fc4438db519e1 0x17443b587750e8a 0xf7c217893501ea))))) (q (q (q (q (w 0x10dc56e8337024a 0x7c04280f10232 0x3c6005803f006e 0xcdc2b3822b0461) (w 0x1e3c03d812d0bde 0xfbc40889551172 0x7c00580f10b4a 0x94106803f006e)) (q (w 0x8e442e400b8016 0xde1ab8618803f 0x186a01fc6a70465 0xec1e1407b8b4e) (w 0x466005888a81e3 0x4960bd817905b1 0x1d3209fc1e30a7d 0x16941d8416d8b0e))) (q (q (w 0x23742d38776836b 0x13c427980b9006a 0x2882106c483090e 0x233c452421788aa) (w 0x106427242319142 0x13dc00584fc8473 0x3762146c1950477 0x192a14cca1d13ae)) (q (w 0xb3c1598623065e 0xa8e4ba86db185e 0x682160c3cd0095 0x42416541a189a6) (w 0x1a7c35a89c7041e 0xab43958735118a 0xe7c1d188b2841f 0x325c50b8860859b)))) (q (q (q (w 0xb4e19682571116 0x20ea171c2bf15d9 0xc944dc87251972 0x3744666842a85d7) (w 0xc14115826d1146 0x8642f984e30bde 0x73442780bf08d6 0x1b1416386370592)) (q (w 0x1b4c3688a4d0d5e 0x179458c832505d6 0x2e1415588710712 0x31217cc4990b9a) (w 0xb2c333809f0656 0x1ad432289c7058e 0x298439a80410d72 0x14344988443041e))) (q (q (w 0x213c45181d703da 0xedc24c82f90a82 0x218415588710712 0x32020c5cd170a) (w 0x472107c6ed0f22 0x47652189530d76 0x293a165c57915d1 0x307448742f9893a)) (q (w 0x11b43b780b10607 0x11ac27083948163 0x326218ec9810617 0xd8604281950762) (w 0xc0c18ec48f063a 0xa5c17883678162 0xe1624783970bd2 0x2f0a181c48f0605)))))) (q (q (q (q (q (w 0x26e21c8cbb109b2 0x18c1ca439d966e 0xc7418580fb019a 0x2c424785410606) (w 0x1f4a031c541091e 0x270442d430b9a8a 0x1aec52185371b02 0x1eba18ec6010f06)) (q (w 0xdbc111439f857a 0x214c4af844d12b2 0x16e21e1c3451b16 0x21e444f844d0ade) (w 0x1e145218a950a6e 0xf0c30143cb8f06 0xf0e5568d270796 0x375429b856f14d9))) (q (q (w 0x21fc45188a7089a 0x17bc1858aad0786 0x2f5c17c8b61099e 0x187c247839b012e) (w 0x133c5b0406580ca 0x1e9c29b83890772 0x1d645268a430d6e 0x37542b785b90ea6)) (q (w 0x25e286844d114e 0x1f6c27d84310615 0x33c5f742f980c2 0xbe603087db05f2) (w 0x25e43f80971145 0x15bc4af8d8b1381 0xee625f88528617 0x2a541dc830b13e5)))) (q (q (q (w 0x4ac3c187850d76 0xbe404b830b9a4e 0x120c06980ef01e6 0x187c2478065090e) (w 0x25e1ec8d3280cb 0x37542b789050855 0x21fc45188a7089a 0x105c3e980970616)) (q (w 0x32c06380d300ce 0x2d8455a83890606 0x187c24780650432 0x19407a830280cb) (w 0x18e1c2854100c6 0xbaa032c48f06cd 0x21c458c8275122e 0x2f3c428409790c2))) (q (q (w 0x1aec31f82011052 0x25c3df87830f12 0x17cc1b4863b156e 0x3fc27d846b010e) (w 0x187c24781951302 0x160c18e40ef81a6 0x25c285851f0fda 0x3c2f78c4f0b9a)) (q (w 0x4c01080f90172 0xe6c56680d30c3e 0x349c18e40f39932 0x35141cf8aad012e) (w 0x33423585f30bde 0x19430f848f0fa6 0xd8a07fc09501a6 0x3c07985f308fe))))) (q (q (q (q (w 0x3fc01080f90172 0x2b3404a861f00ce 0x3bc64c8ae30736 0x2b2a04ac0650726) (w 0x138c2fe85cd0a3a 0x260404182a5037a 0x2ad401088c90c52 0xf1c04a806109c6)) (q (w 0x1941c280ef1932 0x132424785eb05e2 0x6544c0402180c6 0x845d884d917aa) (w 0x18c2f582f10992 0x11fc1b44021891e 0x25668f8c8d1b42 0x1e0c3578ab71699))) (q (q (w 0x262c43540b98f7e 0x1e0c52180b901df 0x2df417540b98f7e 0x2e44388b19064a) (w 0x2eec5b48095156e 0x2ec41c884eb017e 0x1941c9861f091e 0x344c31c86d2812b)) (q (w 0x2c64020832505d6 0x2adc487819110e2 0x344c2f785628083 0x2e402040f388d6) (w 0x106032891b0736 0x3e664682e30635 0x123c07980bf0082 0x6441b2839315c6)))) (q (q (q (w 0x25427d80830b5e 0xebc30f890f0736 0x2072020c0651236 0xe2445188a71baa) (w 0x3bc29b822081e7 0x1e0c3c48a430c7e 0x3e407987bf1a4e 0xd940c88041155a)) (q (w 0xe6c1d7809509f6 0xe4c010891b121e 0xbc403283850c3e 0x18c264848f0bd6) (w 0xc945be89b68043 0x218443881a50083 0x2f4455b80b91076 0x17341cd8ae30a3e))) (q (q (w 0x2eec00980b51a8e 0x1dbc2708219017e 0x845b0846d17de 0xbc426483850c3e) (w 0x8624780630bd6 0x2082031c3611301 0x102032c96b068a 0x28944184041855a)) (q (w 0x2d61a28858812b 0x2e658c84b11a91 0x2c079cad71101 0x2b9c4d840ff9116) (w 0x1e0c35d8953037b 0xa96433820192d6 0x2d7a107c20f0f2d 0x295c43042e38a8e))))))) (q (q (q (q (q (q (w 0x2c41142eb90b6 0x16642a542f99026 0x2b2c11c430b87c6 0x14ec2c88b64863b) (w 0xd8607188f10a7a 0xd8e23684151569 0x26f466e8c6f06f1 0x3c47e874a86cb)) (q (w 0x160c62e43678022 0x133c30f8a990bee 0x254c54a87210a02 0x2c40a800d0e0e) (w 0x11341b3823b002a 0x2a7c65a43858116 0xd9c00a808b070a 0xa8c0618b2a870b))) (q (q (w 0x2e9c179864b03ae 0x2a434982e90c46 0x2c4c36d86fb0556 0x1c9c5b98c2f18aa) (w 0x11dc286853911e2 0x1e145268953152a 0x18044ae87830f02 0x6ec01488dd00f2)) (q (w 0x2e0c008800f04ba 0x2fba014c367002a 0x1b3424c834b14a2 0xcc2e184550e96) (w 0x54008800f0072 0x290c01440a986ce 0x18043c18a4d0152 0x22c65a8385075a)))) (q (q (q (w 0xa665a808b0b1a 0x2bdc1ea857d1565 0x2d6a054c0390066 0xdcc37d86d1055e) (w 0x240c5e883230542 0x268c27188bf0432 0x16b419b80a91882 0x187c54c89a50c32)) (q (w 0xa400583670476 0xeb42868541174e 0xa6008800f070a 0xe141d684990e95) (w 0xa4054c011001e 0xa4054834a8053 0x4400780390066 0xa60458385075a))) (q (q (w 0x1aca019c9fd0ff1 0x35c0608c27015e 0x2a615784550266 0xcf406d828b0ca9) (w 0x2e92057c131033a 0x17f2061c0290ba2 0x273c393419d8fb6 0x357c4b58605176a)) (q (w 0x4400788dd00f2 0x30c3b4893b0bfe 0x1b6c286808a80f3 0x3c2e8876b0f46) (w 0x11540148ba50022 0x1e465a800b102a 0x2cac4e683ac80f3 0x1adc3a5899f1236))))) (q (q (q (q (w 0xe446e85d50ee6 0xa45d28011001e 0x21ea007c079002a 0x24ec65440118ade) (w 0x5638f871d0d92 0x21e201cc56f0cc1 0xda203cc835139a 0x10e430c408b810e)) (q (w 0x211a061c60f0c2e 0xd7c00741bb8c6e 0x212c178885c84bb 0xa8e30088608517) (w 0x18121a5c455129d 0x1f521afc6010502 0xd9e016802f138e 0xe1627984f1001d))) (q (q (w 0x3d451f818b0351 0x2e820d4c04516aa 0x1410482c702ba 0x2f743c1400583a2) (w 0x181449287f8875b 0x20403f800e8773 0x11544b3407d80fa 0x20cc019883080ff)) (q (w 0x25cc41d40819076 0xf1e28b8b508787 0x1f2123c2471b85 0x32403e43cb91ce) (w 0xf3e1978a0e8193 0x94c5e58a0501b2 0x1aec54a863f1382 0x2d8c39087230e52)))) (q (q (q (w 0x1eb440587e110e6 0x22040798a2a87a3 0x133c1e8845107f3 0x220407983be87a3) (w 0x20bc2f68c7b10e6 0x16e21dfc2ad07a2 0x308c4c18ae514d2 0x10a455d43d199da)) (q (w 0xfe441743ff8746 0xffc43985ed08a2 0x21541df83e3088a 0x221c44184cf07a2) (w 0xfe442a43bf99da 0x17b46118451105e 0x272450743f9899e 0x14dc12982d50746))) (q (q (w 0x19dc5218a950a72 0x1394390872307ea 0x31ec231882f16c6 0x37cc2d6823b0522) (w 0x222c30c86170872 0x1f8426783450686 0xfe443987ad1016 0x33bc1df833719da)) (q (w 0x2152129c025110a 0x2214267825307a2 0x1d843b3807c84a7 0xd5c302888a85ab) (w 0x3444082d5066e 0x1c8438e89531276 0x9444182f10a02 0xf462d38384877f)))))) (q (q (q (q (q (w 0x20445fe86190c2e 0x1c7449d896b1116 0x941fc84cf16c6 0x22040798c6c87ff) (w 0x21541ff842990e6 0x133c4428253077e 0x941fc898310e6 0xd6c1ac800e84a7)) (q (w 0x1c0c69a8b94877f 0x10a444243f98d72 0xffe01284cf1972 0xc7c18c818f06d1) (w 0x140c15b801486d3 0x20bc51581a510aa 0xffc44588831102 0x17cc30f84cf01e6))) (q (q (w 0xdda00ac02504a6 0x36431f8a05079e 0xd144b580650f12 0x112c22282e110aa) (w 0x1f845b18a7f0926 0x20bc0d287ad1016 0x24ec5d78600879f 0x5426783cf0e3a)) (q (w 0xf3e129861f1116 0x1e1454a8b73188d 0x88c300819f0346 0x2214286858d0f3e) (w 0xf3c05688731306 0x1f8440587ad1116 0x54129861f099e 0x270c1698c9c802b)))) (q (q (q (w 0x1b0431f87211856 0x1c2c4a984d312ea 0x115410b8a2b0e06 0xab43fb87c5113a) (w 0x88e0d2889501ba 0x2eec14c833701f1 0x2fbc5d88393017e 0x20ec06e80970446)) (q (w 0x1264010889505ea 0x17ac4458c9710c2 0x25e2a0888b0932 0x133c07ccb3b0019) (w 0x22545f78467113a 0x2944579889c8447 0x1bbc37689710f22 0x14341d28389077a))) (q (q (w 0x12742f582231146 0x21fc451844d05ea 0x88e4458895012e 0x25aa129c3531961) (w 0x314c3f842998c26 0xe3432642d3856a 0x21404543cf8c4e 0x163c6d285b88117)) (q (w 0x10a615f807c87ff 0x85a217cc611501 0x10e411d44379472 0x187c30c86171be6) (w 0x17dc59e85f88887 0x12860cb823a8907 0x20444068ab1001d 0x1de03b8a06894b))))) (q (q (q (q (w 0x8e62fd82390bf1 0x1d4a217c1a5085d 0x3dc01a44a993b2 0x3de1578870806b) (w 0x12c630b81970c29 0x21a205ec0bd00f9 0xe744b544bf867e 0x2e4433883110ae)) (q (w 0x13064b18860873b 0x2212261ca551069 0x1336432884314aa 0x137e44a84551139) (w 0x13a642b845510b1 0x120a276c33905a5 0x1a12277c5f91586 0x1a1c28684f7855e))) (q (q (w 0x14fe1d083bc8a33 0x16e45b98525188e 0x26e419b86170b06 0x2a5431f8aa51376) (w 0x1c8c39486af0de2 0xedc22680790e42 0xc943f588170f72 0x225c41a80af106a)) (q (w 0x321a2a2c2ff1592 0x25dc552455587c6 0xa4e43283250526 0x25a2accaef1109) (w 0x13ba228c4510c3e 0x3a2aec8f9063a 0x23e22b1c5a50b4e 0x24bc65d431d863a)))) (q (q (q (w 0x2dc0a5457d9436 0xa4404d83210666 0x10e46f985ad185a 0xadc1ab80370c2e) (w 0x15bc1208a8e816f 0x196451042418542 0x10dc66d45878a0e 0x92a21bc891106e)) (q (w 0x2dac27c84fd1572 0x2c0a382bf11ce 0x349c6058994857f 0x224444f887b167e) (w 0xe445144f9914e 0x2c24c89a110fe 0x88e01082228073 0x330c27ecdd51145))) (q (q (w 0x332c5dd8223109e 0x2c01c84671762 0xe24603403989b2 0x136423380398072) (w 0x4a41e989408447 0x28221e9c2f30bd6 0xafa066c0cd1192 0x285406684d90026)) (q (w 0x88c247849d0072 0x13646ee403989b2 0x123c24c84f8819b 0x33601c800b019a) (w 0x21ec2b683e919bd 0x1e0c54f8a4d0a4e 0x22445568c09113e 0x31c1c4800b114e)))))))) (q (q (q (q (q (q (q (w 0x33424e84671762 0xf4a111c03909b2 0x25145c542bf81ea 0xafc42e8d8b055a) (w 0x88c010884b03ae 0x2fc0658145034e 0x12742338bb11996 0x2c01c88a7019a)) (q (w 0x34cc1ca403989b2 0x26a45d8849916ce 0xcd2066c4d90072 0xfca111c16f04d2) (w 0x2eec561826996d6 0xe450a84d91a7e 0xafe0668bef093a 0x2fbc24e8bbb04d1))) (q (q (w 0x34fc15f85fd081a 0x136401c80cd142a 0x113403b4039804a 0x9a65f58a7e819b) (w 0x2f1215fc1a30a0d 0x188c02a890d08ba 0xf4e36e86e30d42 0x27fa1f4c49715f9)) (q (w 0x9a1f9c2ad03ae 0x9e15681d70eb6 0x672206ca410d55 0xe426c8bb10196) (w 0x32c0d344f9893a 0xb9c09481270312 0x17ec2718902824f 0x1f5c10c85f68253)))) (q (q (q (w 0x234a0c4c1290662 0xadc45581270582 0x2d6a093c0f505e6 0x17aa0d3c2ad0a1a) (w 0x187c1894593893a 0x32c26d846a8627 0x11541d686048197 0xbcc02582de875b)) (q (w 0x71432442df81ea 0x10a226dc5cb05d2 0x3744164429857a 0x365c39e84771356) (w 0x211c22f88968b33 0x18045038d0a88bf 0x169e02288ac8b37 0x21c041823b00f5))) (q (q (w 0x16a653789f280f7 0x16ae4138bdf1055 0x52a080c0130201 0x27403e40138026) (w 0x52e15d807c813b 0x1f2059c0b300f9 0x31c03e4147828e 0x3ee07d807c818f)) (q (w 0x1f20a0c14100f9 0xae40a5407d8276 0x52e15b82528277 0xc2a129c1411031) (w 0x4ec6a042bb8a2a 0x16b628687368617 0x16621ffc50d07fd 0x884435459988e6))))) (q (q (q (q (w 0x836005820c8443 0xe7205bc00b016d 0x3941b0439d8bfe 0x12266cf848886c3) (w 0x15442c585890a35 0x564468451b8a9e 0x15ec2bc85b3137a 0x149c0e883ce82b3)) (q (w 0x6a22a7c9110a52 0x30fa0d4c2ef092a 0x12562bd832d03b2 0x6845fc857b0825) (w 0x18fc0f58d990b7e 0x1e245218a950d6e 0x18043c187850f0e 0x20fc15087a50fb2))) (q (q (w 0x136467244138b1a 0xfce28683f28b5f 0xb6e2e2853505b5 0x99c114804517e1) (w 0x1f6c1118335019e 0x13645f78bb11af6 0x32c17a803909f2 0x33e01280cb893a)) (q (w 0x15041da80871965 0x21ac2108045093e 0x84432422385ea 0x16344c281e30446) (w 0x21c42cd87831486 0x2ea4432422390d6 0x8a617a82230c3e 0x99e43685851bdd)))) (q (q (q (w 0x20fc2bd81eb0cf1 0x20ac50782230b76 0x6940d1819f088a 0x200c3ec85030a02) (w 0x21c42c68b730f4a 0x2e0c4fc433590d6 0x219c33c864f0ff2 0x79c531857b0b7e)) (q (w 0x8dc6cc82a103d6 0x200c3ec8223107e 0x2dcc4a988650f4a 0xcd426980ef0736) (w 0x1e1454a87870d6e 0x163430087831486 0x21420f3c86b10e2 0x219c21081bd192e))) (q (q (w 0x79c41584130042 0x290c4a986bb10ca 0x21ac2c686010f06 0xa9441541bd90e2) (w 0x214411b80cf0042 0x272a067c86510d6 0x9dc41583230da6 0xa844a480c7033a)) (q (w 0x325c5d8883f0192 0x1f6454f88630932 0x2f2426c87a51006 0x163406788650072) (w 0x245407741e790d6 0x14ac185872b0736 0x123c5b083891292 0x33c0f388670042)))))) (q (q (q (q (q (w 0x6f4434803909b2 0x2194435850d0b1a 0x41417b40cf90e2 0x11da077c4990bd2) (w 0x254c10982cf0212 0x52436986990d5e 0x219c22a81290646 0x99c07784a51292)) (q (w 0x21ac067800b10d2 0x20fc08288650542 0x33a077c0cf0c3e 0x25d409c41498c3e) (w 0x252404486970252 0x524592826710a2 0x21ac43280ef1056 0x219c107882a8113))) (q (q (w 0x187c2f28b5f093a 0x21ac04488630a8e 0x33c005886910ca 0x28a40064089907e) (w 0x4e64008c9881df 0x185430b80c30941 0x1c1c47584210b06 0x345c22a83a508f2)) (q (w 0x21ac005886910ce 0xe5c43188510452 0x8443280cf0112 0x33c30f808910ca) (w 0xcdc08b81288293 0x21b431f8617022f 0x2a1c3c9870b0b06 0x123c4338455001a)))) (q (q (q (w 0x143414b85e91056 0x218c178800b10d2 0x2240a4861f192e 0x2264358865019e) (w 0x2362067c6590019 0x125c16f41498336 0x165432b82ca837b 0x11345078c470b82)) (q (w 0x4060c9810083cf 0x2fb2111c59f1265 0x7642974229814a 0x4a11bc64b0596) (w 0x2220c6cd65031a 0x9fc29b4267965e 0x944007427f8a76 0x1eaa128c385159a))) (q (q (w 0x34c49442a588aa 0x50e2c8814285bf 0x260419ac39508d9 0x185c1ac83848827) (w 0x10fc28044218c2a 0x29144c2443f89a2 0x2a0443f447994ae 0x3c55c876c8943)) (q (w 0x51c0a584cb16d6 0xf2e53e8bc90796 0x13e643c858510f5 0x14be30f80390ab9) (w 0x161429dcb5d1091 0x1574610884a8abb 0xd5c0448337055e 0x3ba2aec58315d6))))) (q (q (q (q (w 0x161444c88910846 0x3bc2a2888e81df 0x376c1c2803909f2 0xd5c0448a990c3e) (w 0x23e4267858315d6 0x2bac1ab861f0a5e 0x36c0c140ef8b06 0x157461180ee8a8b)) (q (w 0x33b444240ef8c3e 0x187c0778b250abb 0x31c09140ef89fa 0x85a091c49d02d6) (w 0x161416e438b8716 0x84297459580f2 0x13f430f84210a8e 0x16146b7452f8b06))) (q (q (w 0x124c17b85e88b3f 0x187c077852f0a82 0x167c29d452f89fa 0x14bc63d83251ade) (w 0x187c210808901de 0xfca297c4fd0b06 0x21ec2a0884b02b2 0x1aec34386d31356)) (q (w 0x1fbc2c8841d0d7e 0x226422a881b0f7a 0xcdc2c2885d1122 0x2a64297823b0072) (w 0x2bac077861f0962 0x15720acc58309fa 0x564470884b052e 0x226442e82ad086e)))) (q (q (q (w 0x2bac19b80390b0a 0x160c30f852f01de 0x11544f1415989fa 0xab44478039112e) (w 0x3bc0ac885b0a5e 0xa5c602884887e7 0x287441a855d113e 0x115415683f30d72)) (q (w 0x56444b888f10b6 0x2bac19b80ef0a5e 0xe42c184fd0c3e 0x56652688f681df) (w 0x1652077cd2701dd 0x1b5c44286b70932 0x1794575833719e2 0x13f42c180ef0c3e))) (q (q (w 0xe2c44743f39a4e 0xfcc05b842110b6 0x160c57583370c3e 0x349c27e800b112e) (w 0x12742ae438b906a 0x3bc30f85e50716 0x33b21c5cd2709fa 0x3bc30f85e5093a)) (q (w 0xfce1c58d2709fa 0x2cfc10785870515 0x3bc30f85e709f2 0x2c44c8455106e) (w 0xe2c2c283f30846 0x1572107cd2709fa 0x187c2f2820f0932 0x224469384fd01de))))))) (q (q (q (q (q (q (w 0x221a107c38b0b0a 0xe2c2c2820f16be 0x349c07784fd0c3e 0x83e179859281df) (w 0xbce55489cd1065 0xe2e43a89cd1061 0x35c45943f388aa 0x69c39c442381b6)) (q (w 0x225426f8a86886f 0x137404b802110fe 0x3bc01c88a70a2a 0x3a26ec88b1146) (w 0x13e618c835506a6 0x15942b4843307e1 0x4e0c780128867 0x104a27ec0c708d5))) (q (q (w 0x123c64c8487032a 0x20ec01e887e8827 0x75c0d38b88890f 0x14be45181a783da) (w 0x14ee4458547041d 0x14ba2aec4290b99 0x222c427849d0542 0x213c243853b10c2)) (q (w 0xc945c38636890f 0x2f24064846a8a5f 0xe4c234453b833a 0x14ec1918c8d059e) (w 0x48c41d44698932 0xd5428e8d6517f2 0x2bec53e831f066e 0x11a410c85f3047e)))) (q (q (q (w 0x2244308189056e 0x84c31b81ed0076 0x1a7c35a863f18ee 0x121c26e82a103ae) (w 0x11a642788a31116 0xc7c28e80b308d9 0xcc415b823f14fa 0x1596233853b8432)) (q (w 0x2242b281a710c1 0x1cd44988389165e 0x75c26e82a108d2 0x222c24c88a3109e) (w 0x147421941a7890e 0x11a6063846c8867 0x17da243c16f0179 0x162c11945699242))) (q (q (w 0xdf43a685878aa2 0x194c32786a70c56 0x266443f45938a1e 0x2fbc5a78bbb0936) (w 0x134c0d1889d142a 0x222c66482b30b26 0x1dac3b987450d6e 0x174c49c81d903a2)) (q (w 0x34c41fa84171406 0x9ac1918c8d0a1e 0x17dc2fd88a70ada 0x1f143fb84cf0ad2) (w 0x9ae17f88a91046 0x146c2a6842500e9 0xc841a8822b0d96 0xcdc14e812d02fe))))) (q (q (q (q (w 0x68c1ba837902c6 0x58e287856f05fe 0x162c318803f0aa1 0x164c200838d07ee) (w 0xacc16282c302c6 0x15bc17f82ab055a 0xfe0e881d90a1e 0x58e20083f70b0d)) (q (w 0x58c2c981e504bd 0x18c400486a70dc6 0x15bc50181d103b2 0x2a543b5874512ea) (w 0xdfc3b986b70ee2 0x143c2e987690eb6 0x13642fd41639272 0xb2444e888b0646))) (q (q (w 0x1d6c0b180a508ba 0xbfc41187c50fee 0x1dac4ba87690a1e 0x2a5431f803f0ba6) (w 0x1dc43b987750e8a 0x174c49c8a030ed6 0x15bc41187c50fee 0x188413588a90a1e)) (q (w 0x229c0c4888a807f 0xa0a01fc621007e 0x9f419d858b045e 0x1dd431f8743053a) (w 0x12842c483c282c7 0x137c24688b10922 0x2de4267846d0c4e 0x3324052837f142a)))) (q (q (q (w 0x1b6c05f86b70c7e 0x1dcc3ba81630712 0x24e42878c150ed6 0x1f143fb85d303a2) (w 0x222c43883251046 0x229c01f88a901ee 0xa7421385a282c7 0x15b42158c4b13e6)) (q (w 0xe2423083bd0bee 0x133c4be417f889a 0x1fdc19a817f08de 0x1bcc54a89711046) (w 0x1dd431f8b790ee2 0x152419282c9017e 0x26cc0b181291586 0x21c42e9876b12ea))) (q (q (w 0xfc45480f71116 0x8da0bfc87f0c42 0x31fc29184b509a2 0x2bcc5cf875b0d5a) (w 0x1720f2c79108aa 0x66c41d84330d1a 0x5c2818a3104c2 0x123423584cf0432)) (q (w 0x1fdc5f381e5112a 0xedc05f88230f8a 0x26cc19282c9113a 0x1b243b986b712ea) (w 0x174c3b4876b12e2 0x10ac451405d9152 0x28542d783890ada 0x4a4561817f00ba)))))) (q (q (q (q (q (w 0x26cc1648163017e 0x174c3b5897112ea 0x346407b83251116 0xfc43886211152) (w 0x1762228288807f 0x8d207bc3931991 0x111428041638656 0x796214831e82ff)) (q (w 0x31aa08cc4d90231 0xdfc1c042618932 0x1fcc3e088b284d7 0x1b6c22d81368507) (w 0x193c29086830c56 0x11c2195c01d0c66 0x1e443ef43518712 0xdfc38e89cc86ff))) (q (q (w 0x218424c89a110fe 0x26621c0c8a31076 0xe3644e800d0cb2 0x2fa42c78b790911) (w 0x31544dd8c270892 0x254c5218c0b0c7e 0x1ca452686af0de2 0x1f1441189990e42)) (q (w 0x143419281a5074a 0xe3408c83cb10e2 0x126443f88a3034a 0x20ec1c084dd1342) (w 0x69a1c0c88b093a 0x2eca1e1c88b0042 0x69438385910b1e 0xe340068a85033e)))) (q (q (q (w 0x1fdc411889d09be 0xe3644a83a5089a 0x35ec3c68731028d 0x2fbc5f884c50996) (w 0x25c43f838d0232 0xe040d382070a1a 0xf0c451888b09ba 0x1a7435b8b16812f)) (q (w 0x40a08cc2070f66 0x2462c680910126 0x2d5c46c818b02d5 0x24c63a4103893a) (w 0x1614626408f811e 0x1ff4010880a8127 0x69e047881f0232 0x13402880910eb9))) (q (q (w 0x1a4035804f00da 0x201c0678b168123 0x244411861f072e 0x23c40f81190ffa) (w 0x1b402680510eba 0x203c034806b009e 0xbe2026c80b034e 0x502026c04d0122)) (q (w 0x13e1ad831b15be 0x11ea028c2110fa1 0xc44c3873f0d0e 0x263a016c02f005a) (w 0xc63f9802f0062 0x8443e880210fc1 0x1fdc4c287410d3e 0x1f94017802b0c3e))))) (q (q (q (q (w 0x1f82034c031005a 0x1f94018806912a2 0xbc41b3402d805a 0x1d043608031005a) (w 0x1d0434f80511b3e 0x1434017802b1b3e 0x7d4424402b8fd6 0x124c2a3402d83d2)) (q (w 0x21ba017c5e70bd2 0x4041724031830a 0x2dcc465405185d2 0x2a5462a8b830566) (w 0x293452186631862 0x163452b87830f0a 0x1e84026802b0a1a 0x1ae02688b480d3))) (q (q (w 0x192a036c04d0f91 0x134326408f809a 0x33e026864e8123 0x18ca02ac04d00a9) (w 0x13403a4101809a 0x13432840758056 0xac32b41198056 0x13432d4185809a)) (q (w 0x13445841a78056 0xac31141e98056 0xb96015862a8423 0xbe6015804d1685) (w 0x18ba1b3c02b0c4d 0xac00443818056 0xe3601586308013 0x1f9a1e1c02b0cf1)))) (q (q (q (w 0xac6214417809a 0xac4b44425809a 0xac0268154884f 0x11260158c7e82ab) (w 0x1186015804d1645 0x283a250c04d1b25 0x9da26ec02b009a 0x122213bc04d0056)) (q (w 0xac4794489809a 0xac0268c4689bf 0xac026821a8a37 0x13401582148437) (w 0x476026811c842b 0xd86026802b06c1 0x168a1b2c02b06c9 0xb32291c04d0056))) (q (q (w 0x73a166c02b009a 0xfe20e7c04d0056 0x13400243f9809a 0x13401583ce800b) (w 0xb2e02682ca879f 0x153e026802b0a9d 0x79e015804d03cd 0x1556026802b0aa9)) (q (w 0xf4e015804d07a5 0x50e015804d0285 0x108a11bc04d046d 0x164a211c02b009a) (w 0xa0a2c3c04d0056 0x1341954283809a 0x354166402b8056 0x274c1a782db069a))))))))) (q (q (q (q (q (q (q (q (w 0x16643d888751062 0x28f429e85c30b8a 0x1aec4a98a430a72 0x1360f686010f06) (w 0x225c41a80dd0065 0x171439d40d5911e 0x61404742db8f06 0xd36108808e8657)) (q (w 0x198a026c58d0099 0x356c3c180f31582 0xb940d3453d812e 0x165620b89888b27) (w 0x134c067459f947a 0x168e25d84b9084e 0x132a018c0310eb5 0x164465645af828e))) (q (q (w 0x3d425e8c348b67 0xb9c0f18922897b 0x121c03342e985d2 0xc6c62783ed1ada) (w 0x287c12943ed828a 0x7f40cb81450642 0x2f02042c429010a 0x65c0ca8a9707da)) (q (w 0x5140ea80850852 0x1ee42cb87bc810b 0x3bc5cd41458f8a 0x6140708210832b) (w 0x65e0cf84dc81c3 0x1d4c390899913e2 0x7f61ae825c83ab 0x22419f8bcf0b55)))) (q (q (q (w 0x3c68a861884bb 0x13742de435d8476 0x121e6918dbc87db 0x20a441e803d10a5) (w 0x17f413682188b2f 0x17bc6b087da8b57 0x170e2788acc8b7b 0x26fa2ebc4f10909)) (q (w 0x67c10d45a98b52 0x4e4487421b8346 0xd7440484b08273 0x5922ecc4430c3e) (w 0x1d544e641658ade 0x2e5c43a85ed93e6 0x2bac04b45f58932 0x23a303c5830b1a))) (q (q (w 0x1684181460d8dee 0x104a2d0cab5017e 0x1922209c41517ae 0x14220ac13b01f6) (w 0x18c18140518572 0x8bc116855480c7 0x2f1435481a0845b 0x69c34881f6845f)) (q (w 0x21c041823a8573 0xc0e064897a810f 0x6ea308c9fb1355 0x6ee1928847170e) (w 0x7b422f82db0c05 0x16344238859016a 0x80442c40b5912e 0x21dc5548c6a85b7))))) (q (q (q (q (w 0x2a7c44b445f8b9e 0x2164178860388be 0x180a309c8830402 0x25c309883305ea) (w 0x220c010861f111a 0x1c8408e88968c07 0x223417888591502 0x20cc3da8b5f0bce)) (q (w 0x180c1cb8877052e 0x45c575411d9106 0x290c548858301de 0x2a04394863f0e42) (w 0x16841788412822f 0xe5c24789510162 0x45c04b40b1852e 0x19dc058888d153e))) (q (q (w 0x225c54081a50e42 0x20cc1cb8877023a 0x2c64418603052e 0x2a7c43b8c9705b5) (w 0x45c30f8096822f 0x47644b8021111a 0x31c2031c0631569 0x694226885906fe)) (q (w 0x2c42678063111a 0xe5c43b8897020a 0x1adc17942db823a 0xd5c04489b90dae) (w 0xbce08285cf066e 0xbcc5328b091179 0x17a44468117012e 0x133c16d82f112a2)))) (q (q (q (w 0x4741cb88770162 0xa5a058c8970a1a 0x2c441981178c3e 0x2a7c010888c823b) (w 0xbd422f811d012e 0x220c0588833112e 0x47619783c28163 0x2c404b82d10169)) (q (w 0x2c458f8846816b 0xb6e04b84bf0112 0x225c2c6827714a5 0x211c0eb87b5076e) (w 0x49c44685470162 0x220c058849d041e 0x5642b24127812e 0x330c30088990f06))) (q (q (w 0x75c04b88970b1a 0x330a0acc0b1108e 0xdfe44c82f381de 0x2aa444b850d02b1) (w 0xb6c0938833007a 0x211c2e780b510b2 0x8e205ac0b11106 0x2c3a093c5f91596)) (q (w 0x21620accb150a8e 0x32944198339164a 0xc8c0eb81bb055e 0x220c0c481290112) (w 0x211c15080b50c3e 0x2c4423837f0162 0x89a05acb110163 0x44a0ddc22504ca)))))) (q (q (q (q (q (w 0x19c45b985bb07a6 0x1b8a112c5850f96 0x74408982278012 0xb6e65b85d284cb) (w 0x86426c823d0865 0xe24234423d89c2 0x5341cf437f8a56 0x138410c84d9191a)) (q (w 0xd4605f8350829b 0x1b7202fc32300bd 0x9cc09e825f01c2 0x1dcc35b877114be) (w 0x13741bc40e18ba2 0x59e0b3818c84e7 0xe7e041835b0495 0x1a2451e814f0449))) (q (q (w 0x1ce43a8874906f6 0x197c41286851866 0x1b9a1bdc50d0db6 0x262451e83ff06ce) (w 0x288a209c7390ea2 0x245c13a4433893e 0xfc42b3445f936e 0x22ac1cd8a9c893f)) (q (w 0x143421b8a4a897f 0x15960a0831a886f 0x290c1e3836b0911 0x30408480d90de2) (w 0x117c36986d109a2 0x2814217850d0082 0x92442a81a503b2 0xbfc55b829310e6)))) (q (q (q (w 0x924269842e8083 0x2e4c192804110e6 0x10617f8ab7105e 0x4d2060c96b10a5) (w 0x2c2a084c0a102a6 0x4c18f4153952a 0xa4e04f82d88493 0x215216cc2e50df1)) (q (w 0x29fa02bc82f00ae 0xd921b5c44b09a2 0x58627f837902c2 0xde21b2c0d90849) (w 0xb5a0bdc37302f6 0x109a0fac1f50682 0xf9411242d78f5a 0x13022d0c7cb09ff))) (q (q (w 0x9da260c49715fa 0xbac3c1827783ae 0x21842c689db0f42 0x215c42d883d0542) (w 0x180e2f58afd05ea 0x330a309c49d0b79 0x180a30ac85d032a 0xe542344603893a)) (q (w 0xaac243836888d3 0x1e040448a61047e 0x216c17584c10a1a 0x86411e81dd0c06) (w 0x20f430a81d70bfa 0x2bf443085cf05ea 0xd441674369893a 0xa8c3c186af173a))))) (q (q (q (q (w 0x75c1b483230be6 0x2bf443086150c26 0x17942e782f5107a 0x163442d42a3893a) (w 0x127457e88610546 0x239411e837e8547 0x18dc2b686b10bee 0x75c428801f0f36)) (q (w 0x216c2868297107a 0x217200fc855093a 0x62400f423d85e6 0x215414b883d047a) (w 0xe2401d8ad8803f 0x14ac109898b0b7e 0x293434c8a43152a 0x14342c687830f0a))) (q (q (w 0x215424e885b05d6 0x75c150861f10c2 0x84e2a3801f107a 0x215424e82a30bd5) (w 0x215a109c213047b 0x187c0108861153e 0x84c130885310b6 0x7c11e85df10aa)) (q (w 0x215c2748610803f 0xe5c30f82ea8427 0x1c744a9893b0b32 0x215c0d285030e42) (w 0x7c41488550042 0x218453d8d5a847b 0x8411e84e90016 0x8f642a801f1052)))) (q (q (q (w 0x356a151c02110a9 0x2c38e88611276 0x214c22682130a0e 0x20a415181a510b6) (w 0x24ec3df4213803e 0x8ec1ee80850ce6 0x2eec1da84c70076 0xe445d883ef017e)) (q (w 0xee24c801f0072 0x216427484d300d1 0x216c30f88610076 0xe5c2a084cf10ae) (w 0x8f442a82a30426 0xec00f85968077 0x286c6478a7480d3 0xec41e801f1052))) (q (q (w 0x1e1454a885b0b1a 0x17fc17587890c7e 0x29fc1a4811c8427 0x8641268bf914ea) (w 0x20a43d08213099e 0x1e1c35b8855003e 0x290c0f587890c7e 0x20f42ff82eb0f06)) (q (w 0xbda08ec85b0076 0x12642f4803b003e 0x218430f885500d2 0xee5c6801f823a) (w 0xae2034c3c30a0d 0x476286898704fe 0x7c42f8c8510a5 0x244c12b848883d7))))))) (q (q (q (q (q (q (w 0x84e28687a10ada 0x84c2fe832304e5 0x69428183fb099e 0x247c0d080d7074e) (w 0x18fc3fc8af3054a 0x25c447587910d6e 0x1dc43b487730eea 0x21643d0803b0ed6)) (q (w 0x123400588571052 0xee41481eb10b6 0x230c00584e91af9 0x217c01d849b0922) (w 0x162c0f4403b803e 0x1d603a8cc483d7 0x11ac1c980c900cd 0xaf40e5421388ce))) (q (q (w 0x228c00588968397 0x93609e808e847b 0x40408c84410511 0x9c435281370d06) (w 0x28ec0d881770142 0x26cc36287b5060a 0xb240ab837303a6 0xdd4157876b12ea)) (q (w 0x226c05a87750c7e 0x1a2050c3250162 0x4663da806997ce 0x15bc11a80a50055) (w 0x15e429086a10db6 0xdbc1e185c10596 0x7440ec811902ae 0x1dc454a86c50f6a)))) (q (q (q (w 0xb244d987730d6e 0xc9405a876b12ea 0x28419d833d055e 0xc640b382ec8057) (w 0xadc14882950296 0xc84199818c8143 0xd0c0f440b58632 0x4de07184168233)) (q (w 0x1b6a0abc60d07cd 0x163c1b0416788b2 0x2fa41d28bad08f6 0x31c17e41778f22) (w 0x6460c8839e84af 0xe120a6c4e30299 0x26e04d8779048a 0x312c3b9837114f1))) (q (q (w 0x84a138c44d0ba2 0x91440a42898936 0x10a418d83190282 0xacc172429195be) (w 0x1c6426a897c8547 0x163c03a405580aa 0x9540bd8a170b22 0x15412d829f04b2)) (q (w 0x25d401587b5089a 0x18fc3b88a950ed6 0x2c444d85d50eea 0x1dcc35b815a80ab) (w 0x56e058889b0baa 0x56c02a8403168d 0x226c2ea87730d6e 0x278450c40558162))))) (q (q (q (q (w 0x1dcc35b80550646 0x156058889b0baa 0x67c4de85b70a09 0x1ed42bc809103d2) (w 0x205420e835710b2 0x7d44ef835906b6 0x21a41ab8859055a 0x1da4462856d0056)) (q (w 0x1dd431f87730d6e 0xc8c058889b0ba6 0x220a0adc32f065a 0x5ee316823f0432) (w 0xc8c01588690bfa 0x16fc1b8850884b7 0xadc42c81f50786 0x158c0ba804f0556))) (q (q (w 0x17f4267825b0b06 0xc8c196832f02b6 0x226401588690f6a 0x23143b88a950ada) (w 0x174c3b986b70ed2 0xa42027c0b11136 0x56e01588690b4a 0xac43485fd02f6)) (q (w 0x67c20b417b8ada 0x1ed4446847503de 0xa46612888284b7 0x76c30b85f304b6) (w 0x17142e382b10566 0x1da43c8877111d6 0x1dd431f87730d6e 0xac4348c8d0ba6)))) (q (q (q (w 0xa4212dc0b11136 0x21a464684210be6 0x74417242918056 0x39c5cf8be7019e) (w 0x1e443da8291111a 0xfd43b986b70ed2 0x30540158869191a 0x1dac4ba82c704b2)) (q (w 0x13c058889b0ba6 0x2264027817b04b6 0x220c10c80f684b3 0xac4348c8d0662) (w 0x223207bc0b11136 0x21640f184170f2a 0xab40ed85390a6e 0xaac2e282b10566))) (q (q (w 0x160c2b1817501ee 0x22643da817b04b2 0x1dd431f877111d6 0x13c058889b0ba6) (w 0x305404f8b7081ef 0x107415689c103d2 0x205442c829d033e 0x281464f837306ea)) (q (w 0xcdc1ac835b06ae 0x231431f804f01ee 0x21a42e987690eea 0x21dc058889b0056) (w 0x1732027c89d00aa 0xac43488bb0622 0x42c0c0807480ab 0x31c41981a5140a)))))) (q (q (q (q (q (w 0x332423782ad058a 0x14a41ff83891106 0x17cc02a850b0a4e 0x23ac3b589710c2e) (w 0x1dd431f87730cf6 0x174c3b88a950b66 0x1fa41998323113a 0x2c444d802b10d2)) (q (w 0x149c135825e80ab 0x1b7c03a82ad0a1a 0x111426e81e9193e 0x27cc2dc85bb02ea) (w 0xfd402a85830ac6 0x1dac4b887b5191a 0x2a542d987750c7e 0x226402785d30ee2))) (q (q (w 0x2c444d802b10d2 0x8fc10c4055913a 0x17f40bdc62d01ef 0x6242f7817a84b3) (w 0x33241c4842a82f7 0x226c015886902f6 0x1dac4b888830162 0x56c058889b0ba6)) (q (w 0x67c0c0837484b7 0x223423a8477082e 0xacc15688590136 0x1ed412d85c70562) (w 0x1dd431f87690f22 0x174c3b88a950b66 0x2c444d802b10d2 0x844126415b82b6)))) (q (q (q (w 0x143429481d10a4e 0xb0c135809d0303 0xcbc28685270a52 0x15456f815b065a) (w 0x1adc3b589710f6a 0x226402785d30ee6 0x2c444d802b10d2 0x14cc6264055913a)) (q (w 0x2ac06f875b0786 0x23a055c5d30ed2 0x14cc10885b90896 0x9ac0c040df8a2e) (w 0x2ac06f89710a4e 0x27044b681d303e6 0xd5c64f8859055a 0x18fc2d98055066e))) (q (q (w 0x25d454a88c50d6e 0x1dc43b487730eea 0x1ed402785d30ed6 0x226c0158869113a) (w 0x6cc16c402b8162 0x242c467838307ce 0x1d1447587cb0a9a 0x1dac3b8844b088a)) (q (w 0x14542e985850126 0x53c1978156809f 0x1d1454a8c150f96 0x112c2228007014a) (w 0x24c027876b0ee2 0x1ed42e98c910b0a 0x13a02ac0b11136 0x226c3da80550566))))) (q (q (q (q (w 0x225c015856f0162 0x13e09e825e8057 0xa4a02ac68d133d 0x309c07540938146) (w 0xaa051c32f1392 0x2c444d88970e5a 0x105c15981668057 0xafc6d1808e814b)) (q (w 0x57416540ab8a02 0x75c6448a27058e 0x37e19782c88163 0xfec281808f02be) (w 0x55e2c58cac81d7 0xd320adc2190425 0x22a20aec3e507c2 0x2edc51d415f812e))) (q (q (w 0x21ba0b3c339136e 0x16469c41818112 0x54e0a987848367 0x57a0ebc1b308dd) (w 0x93607785cf0c02 0xc7c23880130165 0x25fc603822b0712 0x57c24e8aad0a9a)) (q (w 0x2b2c07782b70b9e 0xe240eb40138be2 0x2a546ca8013180e 0x9343c087850e8a) (w 0x173c0af84ab1596 0x106a009c0ef056e 0x152c60383df0712 0x36542dc843d155a)))) (q (q (q (w 0x1e043c28745152a 0x323407785cf02be 0x4e009824d0bfa 0xc6205bc61f016d) (w 0x325c42541d78492 0x8ac2a68a1b1b2a 0xadc2fe856d03ae 0xb3a0ebc0ef0072)) (q (w 0xdd200dc01b003a 0x304200ec19f0692 0x254c23a80a5068e 0x2dc0af8c090f06) (w 0xab41588181003e 0x2ab42e786db055e 0x92601c802b08aa 0xabc09886631b7d))) (q (q (w 0x96e24b84be849b 0x1d1454a81af0b41 0x1e1414f8a4d0d92 0x256460387830f02) (w 0x2b944df85a90f9a 0x25c3d68887110a 0x2202135c0ef0056 0xa4e04b82918772)) (q (w 0xfec281833707d9 0x36c0d281a105ce 0x247c019882f01a6 0x3cc1e288811972) (w 0x1e0c4a987ad05e2 0x1e1c35b8785152a 0xac30087890c7e 0x3b206dc8850b1a)))))))) (q (q (q (q (q (q (w 0x177406d84810992 0x18043c386b705e2 0x54206dc8850b1a 0x17f407a83370646) (w 0x78c2b68881197e 0x2b4c17489f31522 0x18fc06d82e110e6 0x1e143c48a43152a)) (q (w 0x16342b486010f06 0x9415b809704d6 0x36e442801505e2 0x2de30f8569016d) (w 0xf6407d8ccf0615 0x5405b80da81db 0xcc44f581b881b7 0x6e61ec841482a3))) (q (q (w 0x2be2135c0ef0d29 0x2b2c0c6831f08fe 0x179c2f884db0372 0x29f406d8025056e) (w 0xb1606d826a8573 0xb142b485e101d9 0x8e42ad8c50859f 0xb3c2f78017024e)) (q (w 0x29f401282b70572 0xbb42ab8566824f 0x34405e830f062a 0x17e4241833311fe) (w 0xf640dc85e101f6 0x6f401282b701da 0x151c09340d181b6 0x34606d82c501a2)))) (q (q (q (w 0x3b62ad807d063d 0x49e0148adb09f5 0x20c1aa81410381 0x3ec18583af024e) (w 0x124c01283d91a36 0x34606d826b01a2 0x49e42182771101 0x2d465f82450405)) (q (w 0x6e606d8025056e 0xbb42b380a10405 0x1394187831511fe 0x2f40b487db1206) (w 0x14da05ec569056e 0x5a652188850c0e 0xe6c0b486d30611 0x151c0dc85e307aa))) (q (q (w 0x2f44d180470a16 0x29f428e815902e2 0x1044481832301b6 0x5a62b4802509ca) (w 0xac19b83570525 0x70606980d1004a 0x70418d833302d1 0x15a40b880bd1aca)) (q (w 0x36c01282b702b2 0xa4205eca7d0a3a 0x136c0dc80d3066e 0x2f430f85df012e) (w 0x36c0158a7d0a3a 0x173205ec02501a2 0xadc05ac0b50abe 0x56615b82ed004a))))) (q (q (q (q (w 0x18fc2fe83230611 0x18241eb87891346 0x2b140078097085a 0x56419b835506ae) (w 0x11c2c18bc90406 0x154c06d80bd0866 0x2861a980a0808f 0x28415b80470b99)) (q (w 0x254c1e24047804a 0xd5c04b86090f06 0x56601280f3066e 0x11c0ac80b505d9) (w 0xadc2c180a10406 0x940688bc901b6 0x78c23c8884808f 0x220401980d305da))) (q (q (w 0x2bac04b8baf0056 0x25a050c025056e 0x2841ab8159175e 0x221408681268143) (w 0x25c30287830cee 0x36c1db833706ae 0x49c3c18a56816b 0x25c1db87ad110a)) (q (w 0x28421980b515d6 0x34406d80bd008e 0xde30f8036808f 0x21d2023c0470589) (w 0x2040198845007a 0xf6407d40338056 0xadc0e285cc807b 0x17f456581d68103)))) (q (q (q (w 0x2ab402382b7029a 0x2d615b8a1e8143 0x2d419083371639 0x2a5431f80a10646) (w 0x1e043c287890e8a 0x2d604b82b71812 0x147412387bb0395 0x302205ac081016a)) (q (w 0x63417640bd964e 0x34615b8333061e 0x15fc28e81e10395 0xadc0a685fd0142) (w 0x2a543c08745008e 0x14740e540a18f0a 0x16a427f8c0681b7 0x3154425856f0e9a))) (q (q (w 0x6b405a879d0b1a 0x1e1454a87450d92 0x36c068878112e2 0xac05e80a10f76) (w 0x227a050c081012e 0x78205ac0ef1986 0x34606d87bb0dfa 0x34405080b51091)) (q (w 0x20402382b7029a 0x3bc0b280128143 0x1e0c5218bc9008e 0xbc402880bd164a) (w 0x25c0508021192e 0x11c15b814d0056 0x121c15340138102 0xcc42bf823f04da)))))) (q (q (q (w 0x7740ad851f00a3 0xadc2e68c970932 0xadc69c4081808e 0x28bc59c88268143) (w 0xcdc30287830d5e 0x52c0ce8be30646 0x2fc5dd80c90c52 0x284028821908d6)) (q (w 0xadc0ee8547041e 0x4c0408047012e 0x14e459c883480a3 0x255c3c185831486) (w 0xcdc18681e30c0a 0x6745f186930646 0x11ac23380c90c52 0x19fc04085cd0a16))) (q (q (w 0x14ea05ac047056e 0x2d205ec4e1072a 0x25c05e846b018e 0x11c02880130102) (w 0xadc00985cd0a3e 0x2d633f815080a3 0x160c1f5840f0875 0xcc0a5800f08de)) (q (w 0x34c01180350c52 0x25c64680b50c92 0x178424e804909ea 0x2841d981890bba) (w 0x123c0098081056e 0x17f2011c04700a2 0x204011819d0606 0x8e02380130142)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1677910021),(2,93090092240629823277563908),(4,1842008533760098308),(5,2089179),(6,1540287703517159497),(7,13825851550),(8,128656283115592),(9,9372067505610985758883),(10,1121517817478733993),(11,15906611389),(12,342297763620593673),(13,20670021637),(14,175930383761439),(15,16711598134),(16,136903627808937),(17,9372067506712577794231),(18,16711901396),(19,441397847486029865),(20,136903023509662),(21,1785946),(22,92362668105767),(23,1153058408234418344),(24,124830741298040616528920658),(27,1148554809076834487),(28,16712024283),(29,1148537216286769206),(30,1058464122482909335),(31,17047683198),(32,524947029663281423967211708475),(33,145140367032329),(35,136903426269367),(36,13423018121),(37,13423149193),(38,529898789820422948915098607657),(39,1585445194550517826),(40,9372067505612931948727),(41,196819494035503),(42,968391031161897113),(43,954863186762260540),(44,89620667891861),(45,1148520721666203814),(46,8121049167),(47,169337474662435),(49,75263749806794129624449176),(50,8523276310),(51,13691617436),(52,106387169424718126456676356),(53,255039224581488759049782706180),(54,255039224581425708654999519236),(58,38084041293694983679098910),(59,69825163034683),(60,193527469506662),(61,1148547111958536367),(62,102815210119323),(63,572007186294161470),(66,120410818961567),(67,14967029935),(68,16711630906),(69,139651869827254),(70,11584929111147557642266),(71,1747438439814627332),(72,1769956437951479812),(73,1396149973036474387),(74,1585384726779887702),(75,17047691390),(76,1252047979033092119),(77,77077802709075818184138935),(78,1327123),(80,128655411306658),(81,762655699263944317619381968921),(82,8458019849992731988930737840832516),(84,3357699267572028088339),(85,117278940169720461420494852),(86,1121514518205505689),(87,409875398806200345),(88,117277168241957869367664644),(89,10872905877),(91,1148554808942616759),(92,139650460467263),(93,9408686257138100986029),(96,1720485021033160776),(97,1153061706232447158),(98,1243008891927830546),(100,117108861280405),(101,9187464954136222834841),(102,69825162977339),(103,1783467236833591300),(106,65894353060077807441068087),(111,169328146358292),(112,20106764191525992065457193861674885124),(115,56630687850546),(116,10256777031044749778962),(117,117278792397583097444696068),(118,586854611388841198776564859037),(119,16712024175),(120,1477255999693332548),(121,119861130461267),(123,1058467422762655915),(124,463921345261658185),(125,118209782235287),(126,128654135631912),(127,117661972283475),(128,1805985234970443780),(129,9187446939737511895176),(131,1724912746170343449),(132,1270046982769172501),(134,18791727109),(137,178125917454405),(138,990909029164458135),(139,1148554808472707225),(140,1765453939111026734),(141,1720503712730833002),(142,886396200846194710691126198302),(145,75263491313656077715947656),(146,1396146124410331167),(148,140753260683452),(149,210022425870463),(155,2089303612203420357026451801956356),(156,9445881520548367491285),(157,1499315),(158,23622950981),(159,13208620918393862373446),(160,102815210135707),(161,215511728971806),(162,139653681111045),(163,120409073926299),(164,9187446923242824073249),(166,995412628188053667),(167,202317522362413),(169,1724988619720867948),(170,7017939052736485233372188291481618),(171,202317388144687),(173,972894630990676130),(174,264946674236677399775751061508),(175,17046683768),(176,11806335086473370796036),(177,6369414459848749760555820544925722),(179,32439284269082),(181,118761551306910),(182,199020128329802),(185,20670013460),(187,124834799207885833601736708),(189,71939757232197707773739195),(191,23623073871),(192,12483231802),(193,15975290227836303171606),(194,213860246470686),(195,7969822187946138304648),(196,140753260683451),(200,77077655081064639145197727),(202,128651384258671),(203,2878034376010619912196),(206,129207381754012),(208,193520153632793),(211,217708537167902),(212,968384433085554841),(213,10805805208),(215,195720317820963),(217,1053940179809796245),(218,1148549312391217351),(221,8560118007651766681736),(222,75263565325835445680275609),(223,11806817010670994260027),(225,70124486759215669034680357),(231,22972025727563611546730500),(233,1441321209710395437),(234,126941195907578541883228164),(237,13209309965288223506479),(239,11544076450),(242,103366643761306),(243,911162255186847036006610468868),(244,215509513912350),(245,1765472084005863454),(247,1585442998010216480),(248,196819493969955),(250,1396172513025081391),(251,10846928735012546469922),(252,1585442998144450592),(253,1441268439192158267),(254,140201558532279),(256,69824827285529),(257,95668787273890),(258,100067236438178),(260,20669816852),(261,2916357),(262,77077691943042984080621747),(263,1121523864859762841),(264,1751936541212688388),(265,8117540287063193387170),(266,7464798276575678829103639255285764),(267,1540281106178695193),(268,14832804012),(269,111225234170170146155667460),(272,1441254147555000422),(273,13208440770560141156425),(274,33618574564460443728468169659617078749474152792068),(275,1463706165060976644),(276,1243039129101631509),(278,264946674236744958718098243588),(279,409872650027114521),(280,1612425021744939046),(282,6369414459848786694579663816376346),(283,14316276724451961438212),(285,122609909481630),(286,8456552538),(288,7181246505),(289,8781713157804248031390),(291,1058449279075770522),(292,8458557161612155021317695823134724),(293,70729171052474814881349786),(294,29622040257309088250552351),(296,9408807868623234646169),(297,1053946778960019615),(298,202317522141229),(299,9150544428996668702869),(300,71939794188736249976029371),(301,75263565195205214204706919),(302,11807037705747185205375),(303,1459208065542299714),(304,1121513418694000809),(306,22670015759705571856629764),(307,139654688358568),(308,176477790928921),(309,136904902869160),(312,544994934714343485),(313,792305202000301193980039888900),(314,170428262178838),(317,1441244246580887584),(318,175925887361063),(319,1612345298024710191),(321,614054530138126393590352691218),(322,1441272834487590974),(323,70124486759215669169111176),(324,8117526769665295270041),(325,9187532492732100952104),(326,122609909481623),(331,1153058408100077721),(332,69825565704247),(337,1787965339372634116),(338,1540281106178498585),(340,9408663734191960432790),(349,13355929156956256428111),(351,23622975517),(352,128106460676233),(357,213312570884100),(358,255037713608641146354984435716),(361,3615931167705336832038),(362,968378385838825641),(363,1788045606406217762),(365,7969952773090186772516),(366,1585395725117882474),(367,968391031362478103),(368,1121515067961434281),(369,9445854480258301493416),(370,1787965338231652356),(380,225330175238654026754770034692),(384,23891599365),(388,1441268440266637372),(393,1148554808674287784),(398,9445800447508469153978),(403,1121515067961319577),(404,69826169520169),(405,23576857594774246886965252),(410,972894631192232084),(421,33249260510084283572494386),(423,11437553313092523515929),(430,1153061706702373022),(431,25636626479),(433,9187451444438664585364),(434,117579473290159398022537241),(435,1769950939722170372),(437,193520154026009),(438,14462490573459618586658),(445,18279075707230089237436345082347667460),(448,1805979736741134340),(450,140202699579566),(453,1585384730001604694),(454,1823994135250616324),(458,13691846853),(459,1153058408100339881),(460,1053942379638153286),(462,7896044233144138719318),(469,12027664488512367419458),(470,4685936915517463314482),(472,13826064583),(473,14362935495),(479,140201558532283),(481,2988579729715075710980),(483,1878057675569782834),(484,92366359584870),(485,1058466873409495223),(487,118779507625996565514174468),(488,1148549312391405783),(489,57495702826146857471680244503296622596),(492,15772115107),(500,1148554809748152473),(505,12987471708173145694291),(508,8437737437064349878659818157654020),(509,23622950944),(510,1697913690542153753),(511,1657521482702315599),(512,202317522116677),(514,128452353245149422426865732),(515,1712331),(518,20737679415),(521,69122087113298208573406093550467301380),(528,1153061708313059515),(529,215425143324316055107249823748),(530,14352963048115160891414),(531,1787979085415464964),(532,1532083),(533,195720318345284),(535,414371302053740569),(539,7969952767043208405033),(543,193520154042445),(545,1148554809882362046),(548,213861655527428),(551,14027440332),(552,1121514518205505662),(553,851234210206638116),(559,32439284269078),(560,225328059175747842285173432324),(561,995399983804268701),(564,7969952818726765346969),(575,846779546229661850),(586,23893278765),(591,71939794188738999828971690),(592,6369444169503699293312088990343172),(594,1153061708111732919),(596,202867143884836),(600,140754603065503),(606,631424381664576278618386407544),(609,684592227296813080),(614,116560716169298),(619,121510733455532),(622,2878034376010418585604),(623,6247145584145816822034961893834756),(630,441397847418920998),(631,1153051261610393786),(634,139652943790294),(635,235302065684539),(636,7600905337914900496554),(638,990910679572824217),(652,188573157048379),(653,911157117252113673832617967620),(657,38085258972482823352860702),(663,3959758873),(670,76775977005980040690057266),(671,12101455969506814402628),(674,130869577672550628622327833),(679,118790096345330748506652676),(682,264946674236686412472698241028),(684,13356496668234135470122),(686,1851579),(689,140203773485214),(690,7010609527555859169439),(692,140753260740795),(698,13355938164155175510058),(699,23891632173),(702,111229809381584671976816743),(707,492746814049868006792061154962635462164484),(713,23576488659887275137712132),(714,7261375016048990591163397048516612),(716,12618473766408566792274),(717,25637109887),(719,7261375016048990631702390764617732),(720,4103829902888237759822774616652475431808942084),(721,856682013052117772811733516292),(723,65289410674559257953902742),(725,8707822572877443842212),(726,495455339551318057),(727,990912328102273186),(729,202317388111919),(734,9482693936205509861529),(737,1148536116775346377),(740,237501088940082),(747,1148536666665377942),(748,1148554809882362062),(758,60480387883033),(762,75263639121826081699364950),(771,136901949251687),(773,25636626463),(775,113812272791734),(776,3800421137437094912032),(786,846779546229620799),(788,10872873109),(795,20670013481),(799,3547457),(801,66527030706212),(814,15237289845655253237782),(815,233103042428978),(817,231453774987314),(819,3219733),(823,3252503),(826,32987496521733),(827,3449113),(829,3514649),(830,3186971),(834,235302065684530),(836,3514715),(837,69826370822170),(838,118208372875415),(844,3449129),(845,8053252101),(854,3652793136153727483908),(855,3449141),(858,3547445),(859,3514721),(861,3449143),(864,3547447),(865,3383611),(866,3416379),(868,3416411),(874,3023169),(876,30830375736082308503060484),(877,229254751731762),(879,3219781),(880,3252549),(884,3252551),(888,3449161),(889,3481929),(895,38387453542908282603651134),(896,3210102798083793805337),(929,3449209),(930,3416427),(932,3481963),(934,199018987479114),(938,3023201),(939,463903750927867945),(941,227055728476210),(956,1148548761762881719),(958,28186763326),(959,11437936188887758004327),(965,495455339551440964),(968,3383639),(973,59380540596265),(975,572013784102199369),(979,195720318378052),(991,210019204644991),(997,1630362445917511754),(1003,130307900022971),(1005,15906726044),(1009,1414163272303042586),(1012,1071985916682657955),(1016,1396149973305188390),(1018,8523817019),(1020,188022595969046),(1021,999917878961954975),(1023,131405465313438),(1109,972895730301067417),(1111,66527030820914),(1118,4058770141607283581001),(1120,66527836299302),(1122,3383607),(1126,196828621234246),(1127,196819762864166),(1138,3481957),(1140,199025832583242),(1141,3481959),(1142,2941239),(1143,33249408106538926319484966),(1148,140753193631930),(1152,193521496465500),(1155,3383659),(1156,199018987479082),(1157,196819762864198),(1158,1342104578082299938),(1161,195720318345252),(1162,3383655),(1165,968391031363518614),(1166,1558366973212639306),(1167,1540287703517159503),(1171,1153058408301518853),(1173,20669939717),(1174,20671053829),(1177,13208364209366475857993),(1179,3088753),(1180,8121049156),(1181,3383679),(1182,3137657),(1185,56629412716585),(1187,990910679573176521),(1189,64382716206256697879199880),(1192,1153058408234655928),(1193,3449175),(1195,1071985917353828522),(1197,855786745887121558),(1199,128655075156022),(1200,1860056470931521615),(1201,8523309097),(1205,25636626487),(1207,170432825581606),(1208,3416421),(1209,8523817070),(1210,3416373),(1212,231453036789830),(1214,8120926281),(1217,14228717649),(1219,196819494158374),(1220,196819964190790),(1222,544992185868279881),(1223,66527366266918),(1224,169337274302566),(1228,23622918176),(1229,14362107990),(1230,210015244214327),(1231,968391031161823382),(1241,20670013476),(1243,175925820317728),(1244,175926021677081),(1245,169328750338073),(1247,210015244607591),(1248,170428463505430),(1249,170430141227039),(1254,23622918169),(1256,23891632196),(1262,120960574455877),(1268,1603340847549096009),(1271,23622975519),(1272,202317387866160),(1273,202317522370633),(1280,15839494205),(1282,175926021685273),(1283,25636626491),(1286,495455336665579552),(1288,8121049124),(1289,25637150847),(1291,169328817659940),(1294,1396163717401862169),(1296,1540278906819895321),(1301,414378999977271321),(1304,8120926233),(1305,1540278906819960863),(1306,441400597741617202),(1309,172627486793754),(1310,1612349146650828835),(1313,3449191),(1315,69822679760934),(1316,33249260510079333622497321),(1318,3449189),(1325,72241988714110318246510746),(1326,195720318345257),(1327,66527702081604),(1328,15385557452097843511332),(1329,968391031162069145),(1330,140754602672239),(1331,1333105624627855385),(1333,169328817659924),(1336,8523702345),(1337,118208372924567),(1338,175925887311897),(1342,15168135351),(1344,193520221102105),(1346,4058747620859629420614),(1348,196823789453415),(1353,1477237308465422404),(1354,3481969),(1362,169328817692708),(1366,1917027),(1371,12483739699),(1376,1736803),(1377,13758865594),(1384,229262402142258),(1385,196819964190758),(1394,15705210989),(1397,140204444598462),(1401,188022595969094),(1405,1058450378587521197),(1406,140204444549336),(1407,69823149596697),(1409,128656686538949),(1414,2285845),(1417,229254751731771),(1426,1153058408100192409),(1431,17047027771),(1432,1022421581367271574),(1433,1396185707433091094),(1435,3137857),(1436,69823149604889),(1440,202317522141225),(1444,193520154026057),(1445,990910129817288857),(1449,1878059874593038386),(1450,999917878961954969),(1451,999917329071923353),(1453,15385557452097843511337),(1455,1153058409375523029),(1459,15906439365),(1460,128657827389637),(1462,23891640325),(1465,24696963149),(1466,188572821504050),(1468,21475319839),(1471,128657222557782),(1472,136355146301539),(1484,193519348686880),(1487,188022326992915),(1489,12214804485),(1495,14228119663),(1501,10403119253),(1506,1558295504352665629),(1507,1153042465181704379),(1508,15772082339),(1510,990910129816936596),(1511,175930383753241),(1512,1058456975657246874),(1516,8523309081),(1517,10256777031044749778965),(1518,231454110531634),(1519,175926021677097),(1522,990910129817329860),(1523,23622557717),(1524,188022327418947),(1528,13624737989),(1530,990910679573160136),(1531,7748727318113949533057877208006722),(1535,1878059875398467634),(1540,25637503103),(1541,1896075923175432265),(1544,175926021685295),(1545,10183012588691168362517),(1546,66524480421908),(1547,6369414459848860486064506487029797),(1548,990909029701714068),(1549,14966915271),(1551,1071985919098437788),(1552,34088820293673),(1554,990910129817362633),(1555,169328817414163),(1559,27985068067),(1560,28253503523),(1561,486442641329258546),(1563,12684927138),(1566,66527030820923),(1572,1342104577746755623),(1578,23891599405),(1579,172627285237786),(1580,441397847418920982),(1583,4685914397519326462002),(1585,29621892683356498238521369),(1588,121510330605755),(1595,162730472685604),(1596,1153058408301404313),(1597,1153058408234295449),(1598,28790358048),(1601,102266796236921),(1602,8120770585),(1605,1396185707164614694),(1606,13691756731),(1609,128657222639702),(1610,20669939757),(1611,1121513418693992617),(1613,13578199813512034140207),(1615,21475344413),(1619,66527634800690),(1621,8670969634171584471212),(1623,1144045709810909342),(1628,136902687924377),(1630,7010587004609718722710),(1633,7382851625),(1640,118761685844118),(1641,8633832901059839606839),(1647,129757137699003),(1648,1603410124566347844),(1652,1117021362931138618),(1656,1441254145541324862),(1661,139652205330600),(1666,12987949109529419816992),(1668,94909827262544455701856282),(1673,8670992119180412764308),(1682,927846539149631651),(1684,12618536800307320078391),(1686,1630420720033644618),(1691,122608030015637),(1694,9371999949412451016790),(1705,17047609503),(1706,1144050657008746559),(1707,9408902456310104449197),(1709,25637077119),(1713,102263105044543),(1715,900822188578897983),(1716,100062403747899),(1720,113811936993429),(1722,1053959971824058454),(1723,6789226075724734283925),(1726,12618536826700967854134),(1729,128650981457988),(1748,9150512907099087233144),(1751,999917878961782937),(1755,117660227125299),(1762,1243039128766054421),(1764,15704514681),(1781,105015575634082),(1782,9408893441964292685998),(1784,66524413313044),(1789,176482891382843)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1adc25b84550129 0x18143c087870d92 0x2bec18f8337025a 0x133c2f98219047e) (w 0x127405081890046 0x11c15b8051091e 0x4e009802b012e 0x13f2011c67d011d)) (q (w 0x2dc0094033893a 0x11c15b814c806b 0x2ec0144051806a 0x62421c81910662) (w 0x187c57580370432 0x11c15b803500a2 0xe4009c01306ae 0xd426c83ca806b))) (q (q (w 0x32ba009c0470026 0x123c1b140358ac6 0xd41ad8d52806f 0x1f5c2b340478026) (w 0x159a028c28f08fe 0x3243ed819d061a 0x14400781931a26 0x4c0458bd10432)) (q (w 0x11e023855d0852 0x11c028c61f0311 0x2fc3578a6a808f 0x1024302846f0f06) (w 0x14464685f3012e 0xc8c009801f0312 0x15740238561063e 0xa2023c3370852)))) (q (q (q (w 0x11a040c35b06b2 0x12644ab404787b2 0x127a04ac46b08de 0x1443ed84e10116) (w 0x2cc03e8035012a 0xc5c0c783d9028e 0x2bea01ac013008e 0x307c01a80670b96)) (q (w 0x11e01a809508c6 0x11c20c840b0acd 0x2cc1904047812a 0xd43f480470852) (w 0x3c21885ae808f 0x8fc0428cab09ae 0x156c2fe4051848a 0x8642e68047062a))) (q (q (w 0x11da042c047047e 0x11a045c45516ea 0x1adc1f9409581ee 0x1e0c3c382ad0cc6) (w 0x126457580971ab6 0x144015801f091e 0x11c00985cd0a16 0xd43f480950066)) (q (w 0x10ec0cc80288143 0x91457584f50356 0x103c042856100a2 0x18a40648467072a) (w 0x84c03183b308d6 0xcc023823f0142 0x1fa42e68013012a 0xc62014c429006a))))) (q (q (q (q (w 0xd4198823f0852 0x10a452d855c808f 0x19c01b80b300a3 0xf640148035008e) (w 0xdc03e8050806f 0xde014803507b2 0x11e01a80510051 0x1bc44228a931081)) (q (w 0x3541438783009a 0x6242f085dd0c02 0x4c2c1801f186e 0xd4214855f0632) (w 0x158c2378389012e 0xdc0a380290282 0x157423584990092 0xf6401980470166))) (q (q (w 0x15742af831918d2 0xa601480350852 0x1f6c2e685cb01d9 0xce21483d90fae) (w 0x9a01ac5a50101 0x7c07988430a1a 0x14f430f85f90646 0xcc009801f055a)) (q (w 0x4d2013c029004a 0xb94340810901be 0x12d4053817d070e 0x6dc35786c9096e) (w 0x291c3c187810d36 0xab44b580650532 0xbfc2e78097006f 0x3cc0158013003e)))) (q (q (q (w 0x9c4424047804a 0x187c02340278052 0xa401380150ad2 0x7c156853c804f) (w 0xdcc1508842808f 0x15a430f8046809b 0x940098027099e 0xf4430c40278052)) (q (w 0xd630f8421006a 0x1e2431f83450099 0x4c6ad8013003e 0xa40138035012e) (w 0x2b466840478646 0x4c02b404d892e 0x144346804c80a3 0x25c1ec8323008e))) (q (q (w 0x11e0148027006a 0x1e0c35d877f1109 0x11c2fe80151ab6 0xd404b80130066) (w 0x3a200ac029004e 0x9e42aa4027961a 0xd140e98c9f069e 0x2244418890902da)) (q (w 0x20da014c2ad1256 0x115410b86630a1e 0x254c357802b0052 0x1e2431f87810e8a) (w 0x1e0c35d82ad1916 0x5407780390c02 0x4c00f861f012e 0xce15684de8053)))))) (q (q (q (q (q (w 0x15641c686a71891 0x31545698a3d08ba 0x290c331874516a6 0x16e43a98751149a) (w 0xbfc077898315ca 0x1eb4012802b155a 0xab44428015110e 0x23a201ac013003e)) (q (w 0x1d14215891304ca 0x116c22e841312e2 0xd41db82ad06f6 0x4c00f80ef15ca) (w 0x1eb4012802b08e6 0x11e4428015110e 0x28f42d0404d8042 0x149c132874c80a3))) (q (q (w 0x104c4b8874514c2 0xab41bd845b08ba 0x10dc3ce884b0ade 0x15c1e4889e80af) (w 0x7c57e8547076e 0x123c55684730026 0x13401c802b008e 0x54a02bc01501de)) (q (w 0xe64032856f05be 0x15c04b8cd312d6 0x1340238013003e 0x922023c01501de) (w 0x1a6c26785fd0646 0x173c4e089c3006e 0x1e043c186bb05fe 0xd1430287890c7e)))) (q (q (q (w 0xac22a8013003e 0xde2b680150072 0x2a5465c89f310f1 0xca43c288351092) (w 0x7c1a28c090402 0x15bc077888f0026 0x1360238015113e 0x187c4a982970b31)) (q (w 0x4c43c89f30ea6 0x11c00a80ef111e 0x57c30f839680af 0x15c2e7804d00c7) (w 0x57c00a889f0ade 0x13411e84550b9e 0x3bc1e48047111e 0xdea026c015113e))) (q (q (w 0xac22a8057855a 0x22f43ce884b0072 0x4c00f85ad108a 0x54556804d008e) (w 0x3f203ec01501de 0x35d422a82ad1492 0x7c03e80390056 0x1345568013008e)) (q (w 0x21ea03ec01501de 0x22441a5803700c6 0x2ab402385cf0ade 0xe401580ef009a) (w 0x4c00f82ad00fa 0x15dc0284037802a 0x23ac43d87a90856 0x25c43648745152a))))) (q (q (q (q (w 0xa43818707072e 0x11c00f8105042e 0x22f401c802b0026 0x14600a8aad01de) (w 0x11c01483971059 0x21ec3d4805680c7 0x22f402880631972 0x1345568013003e)) (q (w 0xac22a803701de 0x14600a807d0072 0xd0c32e80d91061 0x1ac30f8c79024a) (w 0x1174259815f0bea 0x2b4c15d8d2d08b6 0x241c462875b0c02 0x2ab42e7893b122a))) (q (q (w 0xe401b802b01de 0x54448804d00fa 0x11c02882ad0f62 0xa201cc013003e) (w 0x11c24c8397064e 0x27cc01c874e8053 0x11c028802910ea 0xdc00a807d01de)) (q (w 0xdec1db80350053 0x22140778ae5055a 0x4c00f87ad110e 0xac02380f3002a) (w 0xb8a009c029004a 0xa610380158c3e 0xd6221860f0bb1 0xa616880130052)))) (q (q (q (w 0x1d5c191861f0251 0xa600980890052 0xb4401ac0130069 0x123c0108312806f) (w 0x198a01bc0370073 0xdd40b386d3095e 0x187c0948323085e 0xac15a8831034a)) (q (w 0x22419c88750016 0x21144cd81170026 0xa601b80390052 0x37ec0098bdf0111) (w 0x212400980891ad2 0x1b4c3578990806f 0x20d2023c0130073 0xc9453a827b0292))) (q (q (w 0x11c42480130112 0xc2201bc04b006e 0x6f40098089064a 0x12e00984ee808f) (w 0x15b42be86d5008d 0x187c25280ef0096 0x5600a800b006e 0x152a023c01304cd)) (q (w 0x12e2026c54d045a 0x65a028c5a309a2 0x1adc1c540578346 0x166c3c187871816) (w 0x129425140638b1a 0x2c015406b8bd2 0x20c4297884480fb 0x31da040c0130112))))))) (q (q (q (q (q (q (w 0x11dc06b81cf00da 0x247c57983fb074e 0x1abc4a986b71322 0x8bc36986d70d32) (w 0x69453a80af0cea 0x11540098089064a 0x2c01584550986 0x1b604080130112)) (q (w 0x25c5038b3704b9 0x9ca042c0130112 0x1adc36983a907f6 0x13dc3318a35045e) (w 0x209c0d280af0a1a 0x1b422a879d1092 0xc94042800b0056 0x2040098089055e))) (q (q (w 0x2c9430f804680db 0xe840f3406d80da 0x1fc26884d313de 0x1e1c0158a950d6e) (w 0x281c03b80cb0f0a 0x113430f8097067e 0xa5c3dc888f10f2 0x2bfa03bc0130112)) (q (w 0x4c04488351ac6 0x149429f851a80ff 0x299416389f316e6 0x11541178cf1066e) (w 0x1bc454a863f0c3e 0x57c11e85450d5e 0x69439087230e52 0x1e403f8325089a)))) (q (q (q (w 0x1ee44478879106a 0x1b464b85cf00ee 0x1fe0098089055e 0x25c0318bd91059) (w 0x1b464b80130112 0xea4139406380fe 0x28d435b813d0da6 0x143427b8c330cc6)) (q (w 0x694057822f064a 0x1154157882d0f52 0x115428c800c8103 0xea40f881e8810b) (w 0x28d404882110e72 0x15ec16580a90db6 0xc94073850d0af2 0x1ea404080af045e))) (q (q (w 0xabc22a8085105a 0x181c166813e8103 0xcdc19d829b043e 0x2de41bc81cd03a2) (w 0x18fc61382c71372 0x1c8439486af1486 0x21d44cd8325034a 0x20441887b10716)) (q (w 0x124031800b0056 0x1fc0368c9705e2 0x18e0098089055e 0x79a040c06d022e) (w 0x88c5b98131025e 0x163443a899b0d16 0x346b383ac810b 0x290c54a8301010a))))) (q (q (q (q (w 0x1e0c3c28a4d12a6 0x25c065802b140e 0x1b464b80630102 0x4c04482af00fe) (w 0x1b619f8b3880c7 0xb240ed8c5500d1 0x18fc47288eb0e42 0x172432f86630d6a)) (q (w 0x20bc56081a5015e 0x3cc15787ad110a 0xc9403180250056 0x18c44080130112) (w 0xe945608a3480ff 0x32e42664081910a 0x1fc440808110e6 0x18c157802501e6))) (q (q (w 0x9aa031c0130112 0xb8467d861f094a 0x18c00988730926 0x60c4dd804c80ff) (w 0x1cac39a89070d6a 0xa2c0d2856f0f4e 0x4c0448943104e 0x11b41c48aad01de)) (q (w 0x4ec17681b301a6 0x185c49384e30ffe 0x4e40fe88f909e6 0x170c59284a50bd2) (w 0x4c005802b0c3e 0x18c010848f05a2 0x123c0238afd0a8e 0x298a040c0630042)))) (q (q (q (w 0x18c1078103079a 0x1fe040807e810b 0x1fc1db801500c5 0x560098089165e) (w 0x16345ec825b105d 0x4c04480970042 0x2d52040c01500c6 0x25624b88ab1836)) (q (w 0x4c025806b0639 0x20404a800b05e2 0x18c03f83b7002a 0x18a025c0810c3e) (w 0x54025806b8042 0x2140108546802b 0x9ea025c063041e 0x20d40d2806b0072))) (q (q (w 0x4c04483250096 0x5600a8885002a 0x1efc3c4863f03f5 0x5404b80890172) (w 0x22459780ad0026 0x22459780210026 0x17fc22840398026 0x1d5c421404b8072)) (q (w 0x4c0448885064a 0x12c031c015003e 0x1fe30f803880d7 0x1b6c1e3845d09bd) (w 0x117c35c81a312ea 0x143419283391382 0xc1c2c782f88103 0x23ac361875b1312)))))) (q (q (q (q (q (w 0x6b416486b10d56 0xb044a58123017e 0x204069899f0736 0xc943ab879d0a1a) (w 0xce4005802b156e 0x4145af80130112 0x944041816b04de 0x12c03f895105ee)) (q (w 0x7c03584930072 0x30844244039802a 0x22402583390072 0x4c00a8ab7003e) (w 0xe401080368073 0x11cc0148b2e806f 0x5400f80370072 0x8601080130112))) (q (q (w 0xc042504029910a 0x14e429b88730746 0x290c36283c71582 0x1e0c3c08a4d0d76) (w 0x2adc04b87bf0b1a 0xac00a801f0072 0x2240108029004a 0x187c63d40378026)) (q (w 0xe42e780408097 0x8401480250056 0x12c00980150112 0xfa417b4021806e) (w 0x187c010802f0a8e 0x8601c8015006e 0x1ce40f9802d0b29 0x20436d84ed01c6)))) (q (q (q (w 0x1e7422a87010a1a 0x160c19c8757108a 0xd7419181750962 0x187c01a80c30252) (w 0xac0108063156e 0x7c00980890016 0x37ec5ef4025802a 0x22400a8d691092)) (q (w 0x9602380250026 0x137c22b85111625 0x1e043c4863f193e 0x24c00d806d133a) (w 0xce435d8ab70592 0x4c04483250d5e 0x3c2014c015003e 0x19b40908875079e))) (q (q (w 0x2f6c1e1819b1972 0x2de464f89b704fa 0x1e2408382f50c7e 0x1bc4012899d073a) (w 0xb2404980bf0036 0x2a940e881d90672 0x2ccc06983250d5e 0x2adc35d8c8b0112)) (q (w 0xa400a801f0026 0x22419c877d0042 0x6e00a801f0026 0x9430f82971101) (w 0x8441880298042 0xea434d83f8805b 0x2b0454286db0116 0x9455b8297110a))))) (q (q (q (q (w 0x1b4c4dc802d08aa 0x12c42c1801f0672 0x5430f80c306ba 0x224005802b0042) (w 0x173c00d815f0026 0x1b6c39c859e805f 0xbc3cc82210a1a 0x28ec0998b79156e)) (q (w 0x11541b9829d0d8e 0xce436989b9005a 0xd742588583003e 0x8400a861f0186) (w 0x224192800b0056 0x173c00d815f0026 0x22141308076805b 0xbd44bc86630a6a))) (q (q (w 0x11540108025156e 0x6c0af800b0056 0xb435d87f10b9e 0x22400a801f0672) (w 0x2f7441a402f8026 0x2adc50e8455005e 0x57c005802b0672 0xb435d85cf0036)) (q (w 0x5400f80130112 0x187c1cb838a8017 0x220450286d70d6e 0x7c19c80251062) (w 0x173c00d815f064a 0x840098089002a 0x57c00580290016 0x27ca005c5cf0036)))) (q (q (q (w 0x2c01f40138952 0x71469282ec802b 0x14c2cf401b856e 0x862148564803f) (w 0x612011c0230269 0x21aa012c60b06be 0x2c2a14029931e 0xbe00588a0805b)) (q (w 0x222201ac00b1071 0x2c44940378016 0xfe00584a68073 0x217a020c00b10f9) (w 0x2c17d40478016 0x18e00588a48097 0x1f02035c00b0c41 0x2c426406d8016))) (q (q (w 0x1fe00582fc80ef 0x3422040c00b19d1 0x2c6aa40838016 0x2260058da8810b) (w 0x2e02045c00b0461 0x2c14140958016 0x28600584bc812f 0x95a018c00b0061)) (q (w 0x1314015400b8016 0x2a615e814c814f 0x1b2056c4e11849 0xadc27c40af9746) (w 0x600084228167 0x60205ac0e5026d 0x2db42a740298052 0xe0018004816f)))))))) (q (q (q (q (q (q (q (w 0xaa002c24f07a5 0xfbc01540b989ce 0x30e275802a817b 0xaa063c4d90055) (w 0x132c01540c9898e 0x32e25583f08057 0xa068c4ab09f5 0x6c400240038562)) (q (w 0x2dcc2dd83e50226 0x1d4c294854b1212 0x290c4b886c90e8a 0x16485878b0e72) (w 0x11342838b4900ad 0x100400c899880af 0x9545a083c1077a 0x134c26e4019889a))) (q (q (w 0x641d1805681ab 0x355a00cc44d0b7e 0x18742bf83850196 0x2b424681fd02b6) (w 0x27c206bc07d0b86 0x96206cc1850596 0xefc646815b0afe 0x170c056848d07b2)) (q (w 0x15ec2d880aa81b7 0x61436f804f0856 0x37e2c8858f0286 0x15c15f819f01b1) (w 0xa1202bc44d1332 0x85428d85230502 0x2a542ff8af30742 0x18fc3b487910ee2)))) (q (q (q (w 0xafc03e8b490eea 0x67c4be84cf089a 0x176c3b986b71332 0x86c04881ea81b3) (w 0x3962b985710346 0x27ca06ac4d101a9 0x113415f81d50b12 0x3a62b7806281cf)) (q (w 0x1b145e2812f0119 0x740f4408d8d92 0x134c2fe80910646 0xcaa00ec06d099e) (w 0x33a076c1a3033e 0xa640018c9f084e 0x322077c04700da 0xdd2043c24b010e))) (q (q (w 0x1e7c042863f01da 0xec44df8a630f12 0x30c007826f005e 0x1045f880a70172) (w 0x1b424880ad08ce 0x3c6063815f0a1e 0x11a079c49b128d 0x35c406440f794d6)) (q (w 0xaa07ecb691606 0x3a081c0a71a6e 0xc62061c0c30172 0xfd42ba822b191a) (w 0x298c60d8b56820f 0x2860508b568213 0x3ec15483850915 0x2c6bb41178276))))) (q (q (q (q (w 0x4b418f400b8276 0x1d1454a85a08243 0x1dc40e881d90d92 0x17445088a5f0ed6) (w 0xb2a092c85b0247 0x24dc4f941278422 0x40438b41378ba2 0x90c0ad410189aa)) (q (w 0x170c2468d5707a2 0x17f209cc4f3070a 0x19c10c846b02de 0xbc2c2800480cf) (w 0x2ab4036806301d2 0x19e2c08066800b 0xbc19c858511dd 0x17b209fc2b500c6))) (q (q (w 0xbc01a80410b0a 0x15a0a0c06301d2 0x641d181478b22 0x19ec08686b7152a) (w 0x1bcc22683bd0ee6 0x5266c185db0ee2 0x52443c80110855 0x1f42ed876b12e2)) (q (w 0x17dc63485f88293 0x4661a081188297 0x24ca049c0930189 0x17ea0a6c50d0b1e) (w 0xe146f6415180d6 0x2ee2e180bb077e 0x176c3b4893b0255 0x40c07e846682a7)))) (q (q (q (w 0xac5b480c881fb 0x101c2d2856682b3 0x3f4235415f889e 0x20ac503883a81fb) (w 0x218c0bb80d882cb 0x5620b3c7a510a2 0x1840ad41699776 0x56a0b5c19d048e)) (q (w 0x5ac0b7833100b2 0x5b6235816b9776 0x337a0b8cbf5014d 0x5de0c480f30b7a) (w 0x5f66db8df110cd 0x2fa41af82090001 0x18143fc89611ace 0x1dac4ba845502ca))) (q (q (w 0x17543b487911276 0x119c5b385f682cb 0x7920c1c03f00d6 0x29c4031418d9776) (w 0x63419a418f8082 0x1ac646814b04c6 0x60c2708219007e 0x5960b2817c831b)) (q (w 0x33602080cd0301 0x63419a80bf02ca 0x60c26780c709c2 0x4aa01fc015007e) (w 0x54302833712b6 0xfc233811f022a 0x1ac5e3846f0312 0xfe2ea87691276)))))) (q (q (q (q (q (w 0x181413182b70c49 0x86400b893b02a6 0x63c2ea803f0ed2 0x1ac00a814b0312) (w 0x1f6c0b78c18802f 0x23e409485f71586 0x166a01fc01700d6 0xfc26780cd127a)) (q (w 0x11a00bc015002e 0x11ba01fc0f7081a 0x29c2488bbb17e2 0x1352053c1710192) (w 0x19bc51884470146 0x69c41487150156 0x15dc305896b004a 0x1adc3b5897512e2))) (q (q (w 0x143c3b9867b021a 0x1da449d86010b3a 0x24ec08d80c10baa 0x2a012c5d50ed2) (w 0xadc53e8cbd0036 0x564233847d004a 0x9bc05c84731776 0x24ec30283370186)) (q (w 0x31c05385d50ed2 0x2c084812a8017 0x5c2ea87691276 0x11bc0358bc68017) (w 0x402005c0c70016 0x622012c50307f6 0x654300406b80d6 0x29e1dd87a68147)))) (q (q (q (w 0x941c481d90a59 0x44405f8be708de 0x2ae0d28507014e 0x32340ec83f501e1) (w 0xe240a8852d0646 0xd205cc0c71696 0x19dc35b80b90156 0x28c3c18787149a)) (q (w 0x1040748063012a 0x31c035800b00da 0x72005c015002e 0x28040ec8a05068e) (w 0x11bc1c48b670a5a 0x133c0538111017e 0x2d2428185071732 0x293433b86b70c7e))) (q (q (w 0x28c3c187870f12 0x3a40208035034a 0x2c6e4809500c6 0x111c2688404803b) (w 0x74c077838f07c2 0x1e143c486af0c7e 0x2144b582ad0f06 0x22412940a7808e)) (q (w 0x3d421a80d10036 0x29c53e8b571156 0x25400e81050922 0x372402080e900c6) (w 0x2e035800b002e 0x5200dc4d107f9 0x2fc4081400b8016 0x760638bcd1696))))) (q (q (q (q (w 0x745038c851055 0x2c2ea87691276 0x6fc4314089802e 0x17543ba863f0112) (w 0x22600b800b003a 0x26ec55281d90049 0x1b4c36b86af0d6e 0x6040d28325179e)) (q (w 0x74044803500da 0x140a00ec00b002e 0x424415408989a6 0x1da449d8a07190a) (w 0x5c0058c830baa 0x29c3fa8862814f 0x2de401340a78016 0x23431f809f0126))) (q (q (w 0x1e043c480650d76 0x11c01f8bd90f06 0x60419f83250f7e 0x1e7c001811c804f) (w 0x74c5a48b790a1a 0x1adc31f839b005e 0x124445586af1486 0xd43c187870f12)) (q (w 0xabc4b18bd9140e 0x9c0c082d1067e 0x74053804108e6 0xe00a800b002e) (w 0x21a005c0c702a1 0x3cc2378bbb00b2 0x2c64683330726 0x542005c06b018e)))) (q (q (q (w 0x9200bc0f3191a 0x284c005401d865a 0x1da449d8153056e 0x96001806b0baa) (w 0xfe5f2816908d5 0x1ac00b8025091a 0x552012c003018e 0x292003c0070706)) (q (w 0x2fdc2988145185e 0x25840d386e9000e 0x1b2422a8af31466 0x1e14087911276) (w 0xbfc0038d3d111d 0x1ac2ea87690ed6 0x1da449d86050c02 0x9400183b70baa))) (q (q (w 0xc640e4851e800f 0x323409582b714fa 0x5c0b64025815a 0xcdc2c1802502f6) (w 0x323424686050c02 0x24f40018007015a 0x281464f801c800f 0x11c15b800b066e)) (q (w 0x5c01a8201034a 0x1adc01c806d018e 0x2e3c4863f0f0e 0x44c29682c306e5) (w 0x84435186dd121a 0x15342a583e505ca 0x1b417f83b7032a 0x1e043a28a4d01d2))))))) (q (q (q (q (q (q (w 0xacc61887890c7e 0xe400584550cc6 0x76051878300c6 0x960aa859d0a95) (w 0x941f283e3012d 0xacc00e83470692 0x2c22a8c310cc6 0x1e0c3c086c90e8a)) (q (w 0x3a403180950146 0x1c01c82ff0006 0x12dc11f81208017 0x62426782190be6) (w 0x2e035800a803b 0x12340638017007d 0x964df802e802f 0x6540f9815d0dfd))) (q (q (w 0xa640e9845d005e 0x11c64f82ad12de 0x18c074806d010a 0x246c05480fa807f) (w 0x2cc5dd83af08d6 0x1dc11581a9063e 0xbc0ca8a5d0a9a 0x1d1431f803f056e)) (q (w 0x1e2452686af0d76 0x5c01287830f02 0x1c0748063012a 0x2c0568c8d091a) (w 0x1e00a806b0006 0x1c3b4893b0b35 0x169c07b400b8baa 0x8ec14680bf0316)))) (q (q (q (w 0xac064846b017a 0x60419280c701fa 0x143401740178936 0x20c096801718be) (w 0x1e0401a86af0d8a 0x2cbc5038b390f06 0xcfc15780030072 0x2c0038181064a)) (q (w 0x1e0c3578172802f 0x31c23580bf0c0a 0x2c0038181067e 0x960018017091a) (w 0x1dc01a81a9004d 0x1abc31f8637179e 0x9430287830f12 0x60419f801708e6))) (q (q (w 0x5400380030016 0x8540bc80e48007 0x2d244cc80d90742 0x68c044400780fa) (w 0x143406c88788017 0x35f415688af194e 0x1da43c8807d08aa 0x7d407640178ba6)) (q (w 0x266424a82ad029a 0x21d442b888f1692 0x25d44b8807d002e 0x23143b888eb0ed6) (w 0x174c3b986b70ed2 0x2a544c68006802f 0x1e443fc8af30ee2 0x1dcc35b800b0ed2))))) (q (q (q (q (w 0x382003c07d0ba6 0x9648f83a7024e 0x1b6c159800710f2 0x2bcc3fc800b185e) (w 0x1e443b5807d08aa 0x174c3b986b70ed2 0x642c880ec800f 0x2d244cc8495029a)) (q (w 0x142c0038875111e 0x82c00b82b70b9a 0x2a544ba897100fa 0x1adc3b888eb0de6) (w 0xc2e9876b0ee6 0x5e2bc89e8800f 0x270c07180df003d 0x163c62a80ec804f))) (q (q (w 0x2a1426889710b22 0x143407c86110e06 0x1154226800d074a 0x1b40208039005e) (w 0x1e001807d000e 0x326c22e81d10b25 0x324c4578a1116a6 0x2a543b58b7f1122)) (q (w 0x17543b488c50ee2 0x492015c2ad0f62 0x147a01fc85d12be 0xd5c2e682ed038a) (w 0x1b6c15582ad007e 0x1e443fc80d3155a 0x1dac4b8820b0ed2 0xc03e84550baa)))) (q (q (q (w 0x11ac0bb816a807f 0xaac156801d0076 0x24740bb406580fa 0x34a4071849b0d5a) (w 0x19436d850d10b6 0x1f422a86c9076e 0xa941b5802280cb 0x20d400584950976)) (q (w 0x8e22a84750db2 0x84448084d30595 0x247c1d380e11182 0x78c04e82890046) (w 0xbb45e4801d15f6 0xfc03282b706ae 0x25d41db82ff185e 0x11d43b986b70d92))) (q (q (w 0x1e443fc80d308aa 0x82c003807d0ed2 0xc2ea876b12e2 0x28cc0cf81f8803b) (w 0x1adc3b5897101be 0xe9c3ba863f0ee6 0x17543b4879108ea 0x35403a83768047)) (q (w 0x11740e88226807f 0x1b6c5088b53009e 0x25c45bf889119c2 0x2242c340658f62) (w 0x1940e880ed0566 0x284402e813d02ae 0x1d144488ce11926 0x25d44b884950f62)))))) (q (q (q (q (q (w 0xf0c20f836480cb 0x6940d0850701d6 0x112c076406b855a 0x1d6281850102fe) (w 0x2160e8804f0c85 0x12bc06780510dc2 0x1d426884d3095a 0xab40fa86db078e)) (q (w 0x1adc3b488c50d92 0x25d44b884950ee6 0x7ba028c5d50ed6 0x25c432185270586) (w 0x18fc3b986b70ed6 0x42a043c5d50eea 0x11bc25d80bf0132 0x171c04383890226))) (q (q (w 0x1dcc33d876b0d92 0x109a044c1a50baa 0x22436d83c7010a 0x6c067866f0dc2) (w 0x86414488310342 0xadc1ab8bc915f6 0xedc03e805110ae 0x12543d887730d6e)) (q (w 0x17543b5897512e2 0x26242da81608037 0x1d40d2806b0a0e 0x2162b68d0480d7) (w 0x194447899b0035 0x1dcc54a86b7003a 0x1f42ea876b0ee2 0x1c1db800305fe)))) (q (q (q (w 0x1e9c083825e8037 0x7da00ec9710e8a 0x1ce43a8808b02ae 0xd5c36e868f003a) (w 0xacc023821106ce 0x1b415582ad0562 0x161466180e90a1a 0x89200ec063005e)) (q (w 0x1c44045814f035e 0x1ce43a888e50e92 0x2ffc32f86631866 0x142c283a7003a) (w 0x115403680e900c6 0x16017850d00fa 0x13c0d083fb046d 0x2a24176401d8dba))) (q (q (w 0x1fe415280d30286 0x7439089531486 0xdb200ec21106ce 0x6841fd8a5d0122) (w 0x18fc3908987010a 0x1c2c4a9859111d6 0xe9c5798a850e0e 0x143422a8c55003a)) (q (w 0x16cc000401d834a 0x1fe448f8085074e 0x1adc31f875108ea 0x1ccc39a89710f22) (w 0xd40d2801d0e56 0x2f2457d82190512 0xac4159804706ae 0x1b41db82ab055a))))) (q (q (q (q (w 0x1092000c07d08aa 0x134c385808f0d82 0x28ac51080dd09a2 0x11940c3406588aa) (w 0x16ac1ed83d5043a 0x734022823f02be 0x86427184e10be6 0x2d6c0bb8a6100ee)) (q (w 0x19401a849b0b7a 0x1b403e839b0752 0x25c462a81890a1a 0x13442698090808b) (w 0x1c844e1807503d2 0x254c2c8858f0d82 0x1145798a850e16 0x143403e845500da))) (q (q (w 0x1164b88c550002 0x74405f89dd0a55 0xa2401a801d0412 0x2f2457d809d0432) (w 0x11402382b706ae 0x1b403e897112ea 0xe4002802f0a1a 0xc00383b70036)) (q (w 0x13c2298258803b 0x1b7c2c1849b0b7a 0x46400f803503a2 0x85c07180b5066e) (w 0xedc1fc89c303ea 0x1ae40c4850d00da 0x247c3fc87390e3e 0x11543818475074e)))) (q (q (q (w 0xa9401f8502803f 0x14e401a8591034a 0xb9c0f1820305de 0xd5c03d8bc905da) (w 0x34c00f8047056e 0x1c7c39c87f9123e 0x400e86d10e06 0x17fc017850d000a)) (q (w 0x1c1db82ff00fa 0x6c001803900da 0x162b780e68003 0x48c43c400785ba) (w 0x1e2008c87b0022 0x6e2e987730d6e 0x14c00b80ed1331 0x23ac00d850d029a))) (q (q (w 0x12543b986b70ee2 0x174c3b5897512e2 0x640a681468037 0x1f400d885b003b) (w 0x1dc447586f3152a 0x25c410587730d6e 0x1aa00dc5d30ed6 0x20b443c849500a6)) (q (w 0x25d403e801b10a6 0x1da4462877111d6 0x1dd431f87730d6e 0x174c3b589710416) (w 0x1d0c003401b8006 0x1dcc35b8771152a 0x174c3b589710416 0xe140da8778800f))))))))) (q (q (q (q (q (q (q (w 0xbb403f81ff022e 0xadc1ec803d1662 0x1a00fc35714fa 0x6c00f8149071e) (w 0x7c00880030002 0x82c000807d0036 0xc2e9876b12e2 0x74002889e800f)) (q (w 0x2a543a18aad002e 0x1adc3b888eb0de6 0x1dac4b8820b0ee6 0x138423440058ba6) (w 0x6e24883d909fa 0x25c410580050021 0x1c00d85d30ed6 0x16000800300fa))) (q (q (w 0x123403384290175 0x158a003c0ad191a 0x1c06d83d90042 0x2b42e18c8d077e) (w 0xc0008005000f 0x4663e8732800b 0x7d42a686a30465 0x197c35d8745084e)) (q (w 0x2a540ec81d1055a 0x4c02387530ea2 0x5042c280a113e6 0x2541208077005e) (w 0xbfc03e80e900c6 0x104001806d0002 0x70c03b4013800a 0xbc2868a5d0a52)))) (q (q (q (w 0x37ac14a82588037 0x30dc0ef81bb040a 0x7b4533401d850e 0x1c8434c801d00ee) (w 0xbc00d856d139a 0x12c0d28011008e 0x11340248035003e 0xb400283d90082)) (q (w 0x1600180010026 0x4602988ed03e9 0x36ba00dc0ed0a0d 0x124402a83b109e2) (w 0x400983d9000a 0xc00080070006 0x161d380268003 0x215c02e8b790055))) (q (q (w 0x1dd431f88671122 0xc9401940078baa 0x217451080e3178a 0x329c28887f910da) (w 0x1b240038455115e 0x25d449687690f22 0x1f455b85d50ed6 0xca003c0030002)) (q (w 0x13a009ca3b0266 0x55c10886dd00ae 0x17449c856f03a2 0x7622d845d1422) (w 0x154405f8df10465 0xe24089815708da 0x7440ec89390ade 0x2a543b5874505b6))))) (q (q (q (q (w 0x12ea00fc5d30ee2 0x270c1db86ad026a 0x21440b38af30016 0x1b242a4807d10ce) (w 0x1e44462877111d6 0x1a0c3b986b70ed2 0x14440578c2f0702 0x862ea876b0db6)) (q (w 0x9e230836b1825 0x8419282350592 0x11241c686650d4e 0x1b14057854900fa) (w 0x25d464a87730d6e 0x1dac36d8511185e 0x134413840218baa 0xae197808f0596))) (q (q (w 0x8d42578a311825 0x109c10886a30cca 0xc944d98c1503a2 0x1a9c0138234805b) (w 0x1444224838d0cca 0xedc2868004804f 0x59c4358af30ff2 0x231403e886710a2)) (q (w 0x2e7c4cd40058f22 0xb243c880210db6 0x1adc2a48005064a 0x25c43b888eb0ee6) (w 0x1dac4ba80af0ed2 0xce460b40218baa 0x223c42b86a30022 0x840e88455084e)))) (q (q (q (w 0x152400283251366 0x1b1447586b7000e 0x1da43b9897112ea 0x1754057876b0ee2) (w 0x455b800300fa 0x1e55688ae800b 0x161409b8a3d0449 0x214443589d10ade)) (q (w 0x25c403e845b10da 0x25d464a87450d92 0x863b888eb152a 0x7a01ec1a30451) (w 0x26dc01d885d1332 0x1a8c371866b007a 0x74421380090702 0x8419289b30592))) (q (q (w 0x1dcc3ba86b70c7e 0x25d403e845b08ba 0x174c3b58975125a 0x2adc0018aad000e) (w 0x53400d40078002 0x233200dc44d002e 0x71c106856b0736 0x32c246851d0b9a)) (q (w 0x7e2e1807d015a 0x355c2428a73001d 0x32c0ad857f0272 0x2b424685c3003e) (w 0x6c431400f80fa 0x860fa800f003f 0xc940828c9f0025 0x21ac42d82211ad2)))))) (q (q (q (q (q (w 0x21aa009c50d0a22 0x116c01688510042 0x325400986db08ba 0x231435b863f0416) (w 0x25c44ba86c511d6 0x1dc43b487730eea 0x1c2a485d30ed6 0x2adc001807d000a)) (q (w 0xbe43f140058002 0x16144f985a0800f 0x4e43680810ade 0x4c2b781af119d) (w 0x1d1454a88eb0aee 0x1dac3b889710d92 0x1f4436886b0ba6 0xdd419d80688027))) (q (q (w 0x1dd435b863f16f2 0xf42e983250ee6 0x116c0e883810cd6 0x32544d982c908ba) (w 0xabc03e89750db6 0x24b40098021864a 0x2ab42e9876b12ea 0x2c00680248027)) (q (w 0x364338af30ff2 0x6600c85910035 0xacc006800f10c6 0x36286807d0562) (w 0x50c1d5819f1331 0x21ac01488c10b1e 0xac1d5401b88aa 0x7dc039827f03b6)))) (q (q (q (w 0x1bac34780b10036 0x23ac00483670422 0x18fc3b986b70ee2 0x25d424a820b0eea) (w 0x115422e83c712e2 0x14342e9876b0db6 0x123400f400990d6 0x240e881f105b6)) (q (w 0x23ac36d845510ce 0x82c3b986b70ee2 0x25d424a886b0a1a 0x262e9876b12e2) (w 0x2200cc50d0031 0x25d44358495001a 0x1dc447586f3152a 0x1dcc35b87690f22))) (q (q (w 0x174c3b589710416 0x400282d10026 0x266a004c00300fa 0x1fe419b82ef05aa) (w 0x309c04f8a3b106a 0x14344c880270266 0x8464a82c90a26 0x82c00482af064a)) (q (w 0x25d436287910d6e 0x1dac3b4877312e2 0x1f400985490ba6 0x1600280010006) (w 0x11843518163019d 0x3712004c2af084e 0x6c451883810cd6 0xc1422e812f095e))))) (q (q (q (q (w 0x1b6c4d982c91476 0xabc4ba86c5078e 0x9a44dc400d864a 0x12bc23080330896) (w 0x4cc19c832508b6 0x2dc0f44013825e 0x7e19d8c108037 0x1d1436d82bb000d)) (q (w 0x2dcc26e40078d8a 0x2de41b98c9f07fe 0x1c36887390ea2 0x4fc008858503e6) (w 0x143419282af00da 0x18c0748339005e 0x3143338142800f 0x38c64f82c91312))) (q (q (w 0x1aac0f98739016a 0x1b6c62c824d0d9e 0x1154631803105a6 0xce4286832500da) (w 0x11c0c082af0022 0x7440094011805e 0x1b6c62a82c70106 0x1b44b889750d8a)) (q (w 0xce42868325055e 0x175c1d840138302 0x34c01a899f0922 0x1ce413a8a05001e) (w 0xe400986b90da2 0x11c19c80070022 0x40c0832500fa 0x1e002802f0006)))) (q (q (q (w 0x1d1c5bc8bc50099 0x1a1433186d10d12 0x1b401c845517fe 0x572008c02f055e) (w 0x1ad43e589bb184e 0x1e9c3958735120e 0x6b402c846d0712 0x18409d85cd0a3e)) (q (w 0x12345068067053e 0xd40a081a5015a 0x161403b80110142 0x1b407480630f36) (w 0x40c0832500fa 0x1c017850d0006 0xfdc25a4011800a 0xffc2e080d509ba))) (q (q (w 0x1b6c3a887391866 0x4e28686850d12 0x6140a183a91311 0x4c2bc82cb0122) (w 0x7c5e28c550786 0x1ce434488e516f2 0x1b6c342865f0da2 0xabc036803908aa)) (q (w 0x4e017850d064a 0x13445b987550a09 0x1b6c04b80090b1e 0x1434157806d078e) (w 0xf0c4b88c550d8a 0x31540368b79003e 0xabc16381d112e2 0x26ec1928c27034a))))))) (q (q (q (q (q (w 0x10200fc975006a 0x1b6c0078009002e 0xabc03e806d078e 0x315436285490a1a) (w 0x4c462b400f92e2 0x1b4c521800e802f 0x1dc0e880a1003e 0xabc4ba8637058e)) (q (w 0x4c2a4802f064a 0x1f400280010302 0x3e00380030022 0x69454080d506f1) (w 0x69403680411732 0x1fec2b1401f806a 0x2f2424680d707a2 0x84084801e8043))) (q (q (w 0x3c368871f16f2 0xc9403e80110026 0x1c00180010302 0xac41514001800a) (w 0x1600080368007 0x25cc0008baf0029 0x2192003c005002a 0x285a007cac1187a)) (q (w 0x142008c1d9065a 0x2b0444280110032 0x1dac4ba897110aa 0x1dc447586f3152a) (w 0x2bc2ea87730d6e 0x46003800100fa 0x1eb44438ae50245 0x33c0018ad08027)))) (q (q (q (w 0x2c01183a716e6 0x2b043d6807d15e6 0x25d44b88495110a 0x26241c184ba8007) (w 0x19f41088143026a 0x1dac364808f0122 0x6a00ac77111d6 0x542bc843f0b66)) (q (w 0x1adc3b88a9512e2 0x563b58c2f0ee6 0x8441ba837d02a9 0xfec04d808f0646) (w 0x1c40cf8563010e 0xacc00a817500de 0x30bc00786db187a 0x2b043ba863f0d92))) (q (q (w 0x6400188810026 0x1eb44428975092a 0x1adc03e89710de6 0x23ac3b487910ee6) (w 0xe3b58771152a 0x69408782070085 0x34c07a882f00fe 0x2b4c0f1805b05da)) (q (w 0xd5c15b86450286 0x32342c1809a801f 0x1752009c3f516e6 0x400380110006) (w 0x1adc003807d0016 0x3a001c5d50ee6 0x1c3d680130122 0x10fc0d3400f8002))))) (q (q (q (w 0xcec0e882d70012 0x3c43289b3001a 0x171c64a845b0d8a 0x3fc00e888712ea) (w 0x1c03e87ad0bfe 0x17c10840098002 0x158c07588650136 0x1f40ba819f002e)) (q (w 0x2c004400d8f5a 0x7400c8887001a 0x3fc22e845b192a 0x2b0444280030b8e) (w 0x1c03e85ff0f5a 0x1b144ba89710022 0x23ac3798a950ed6 0x1dcc35b867b0ee2))) (w 0x280010baa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h32 h42 h44 h47 h48 h50 h52 h56 h58 h59 h61 h64 h90 h97 h105 h114 h115 h122 h123 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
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
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108301 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3986,(R u1 Z5 1),(R u1 Z5 1)⟩,Z935,(R u6 Z1924 6),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z310 71),(R Z4113 u42 42),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1130 7),Z2214,Z3445⟩,⟨Z522,Z1431,(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3716⟩,⟨(R u7 Z703 7),(R u1 Z1650 1),(R (R Z2802 u114 114) u120 120),Z3882⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4010,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z999,(R u7 Z1968 7),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u1 Z373 1),(R Z4155 u115 115),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u56 (R u32 Z1181 32) 56),(R Z2270 u112 112),Z3517⟩,⟨Z574,(R Z1480 u125 125),(R u50 Z2548 50),Z3760⟩,⟨(R u48 Z752 48),Z1751,Z2824,Z3909⟩⟩,⟨⟨⟨Z163,Z4036,Z163,Z163⟩,Z1041,(R u56 Z2014 56),Z3341⟩,⟨(R u26 Z424 26),(R Z1263 u90 90),Z2311,Z3579⟩,⟨Z618,(R u32 Z1539 32),Z2693,Z3792⟩,⟨(R u65 Z830 65),(R (R Z1824 u44 44) u52 52),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3933⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4076,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1091 70),Z2154,Z3390⟩,⟨Z487,Z1360,(R u126 Z2372 126),Z3635⟩,⟨(R u6 Z653 6),(R Z1581 u96 96),Z2745,Z3839⟩,⟨(R (R Z897 u90 90) u114 114),Z1860,Z3097,(R Z3957 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3992,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z952,(R u70 Z1938 70),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4120 u42 42),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1144 71),(R Z2221 u123 123),Z3462⟩,⟨Z529,(R Z1453 u61 61),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3722⟩,⟨(R u71 Z720 71),Z1693,(R u56 Z2809 56),Z3886⟩⟩,⟨⟨⟨Z88,Z4017,Z88,Z88⟩,Z1003,(R Z1979 u47 47),Z3320⟩,⟨⟨(R u1 Z382 1),Z4166,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1215 u96 96) u120 120),(R Z2275 u112 112),Z3539⟩,⟨Z578,(R u32 Z1484 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3764⟩,⟨(R (R Z790 u96 96) u112 112),Z1763,(R (R Z2853 u115 115) u120 120),Z3915⟩⟩,⟨⟨⟨Z189,(R Z4042 u115 115),Z189,Z189⟩,(R Z1051 u69 69),(R u56 Z2023 56),Z3355⟩,⟨Z454,(R (R (R u26 Z1292 26) u28 28) u58 58),(R Z2326 u125 125),Z3596⟩,⟨(R Z627 u69 69),(R u32 Z1544 32),Z2700,Z3806⟩,⟨(R u65 Z837 65),Z1833,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3940⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4081,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1100 70),(R Z2165 u105 105),Z3415⟩,⟨Z496,(R Z1372 u123 123),Z2420,Z3645⟩,⟨(R u70 Z668 70),(R Z1585 u96 96),(R Z2751 u125 125),Z3858⟩,⟨Z903,Z1880,(R (R Z3101 u122 122) u123 123),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z976 u28 28) u52 52),(R u70 Z1946 70),Z3247⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4127,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1152 71),Z2253,Z3501⟩,⟨(R (R Z553 u28 28) u44 44),Z1459,(R u57 (R u50 Z2496 50) 57),Z3737⟩,⟨(R u71 Z727 71),(R Z1715 u42 42),(R u56 Z2813 56),Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4022,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1022,(R u71 Z1999 71),Z3325⟩,⟨(R u65 Z396 65),(R u57 (R u26 Z1225 26) 57),Z2285,Z3568⟩,⟨Z596,(R u126 Z1516 126),Z2606,Z3780⟩,⟨(R u1 Z798 1),(R (R Z1795 u97 97) u115 115),(R u56 Z2862 56),Z3919⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4063,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1063 6),(R (R Z2062 u112 112) u120 120),Z3376⟩,⟨(R Z473 u90 90),Z1322,(R u48 Z2331 48),Z3615⟩,⟨(R u6 Z635 6),Z1560,(R Z2725 u61 61),Z3827⟩,⟨(R u50 (R u26 Z854 26) 50),Z1840,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3945⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4089,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1113 7),(R Z2169 u122 122),Z3427⟩,⟨Z506,Z1410,Z2425,Z3654⟩,⟨(R u70 Z677 70),(R u32 Z1601 32),(R u56 Z2756 56),Z3862⟩,⟨Z911,(R (R Z1900 u69 69) u97 97),(R u126 Z3199 126),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4004 u115 115),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z992,(R u70 Z1951 70),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4135,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1158,Z2263,Z3510⟩,⟨Z561,(R Z1476 u125 125),(R u57 Z2503 57),Z3749⟩,⟨Z735,(R (R Z1744 u97 97) u114 114),Z2818,Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4029,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1034,(R u71 Z2004 71),Z3333⟩,⟨(R u65 Z408 65),(R u121 Z1257 121),(R (R Z2300 u47 47) u61 61),Z3574⟩,⟨Z610,(R u32 Z1535 32),(R (R Z2616 u52 52) u59 59),Z3786⟩,⟨(R u65 Z821 65),Z1800,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3927 u115 115)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4068,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1076 6),(R u57 Z2080 57),Z3384⟩,⟨Z480,(R (R Z1345 u28 28) u59 59),(R u126 Z2361 126),Z3619⟩,⟨(R u6 Z647 6),Z1575,Z2732,Z3831⟩,⟨(R u50 (R u26 Z863 26) 50),Z1849,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3951⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4107 u115 115),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1122 7),(R (R Z2194 u44 44) u59 59),Z3436⟩,⟨Z513,(R (R Z1423 u90 90) u96 96),(R Z2431 u112 112),Z3665⟩,⟨(R u7 Z691 7),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u56 (R u50 Z2765 50) 56),Z3868⟩,⟨Z924,(R u6 Z1918 6),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3987,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z947 u115 115),(R u6 Z1925 6),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z311 71),(R Z4114 u42 42),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1132,(R (R Z2217 u105 105) u123 123),Z3446⟩,⟨Z526,Z1449,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3718⟩,⟨(R Z709 u47 47),(R u1 Z1653 1),Z2806,Z3883⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4013,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1000,(R u7 Z1971 7),Z3317⟩,⟨⟨(R u1 Z376 1),(R Z4157 u115 115),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1190,(R Z2271 u112 112),Z3521⟩,⟨Z575,Z1481,(R u50 Z2551 50),Z3761⟩,⟨(R u48 (R u32 Z755 32) 48),Z1752,Z2832,Z3910⟩⟩,⟨⟨⟨Z164,(R Z4037 u42 42),Z164,Z164⟩,Z1043,(R u48 Z2016 48),Z3351⟩,⟨(R u26 Z433 26),(R u26 Z1274 26),Z2317,Z3589⟩,⟨Z619,(R u32 Z1540 32),(R (R (R Z2694 u114 114) u115 115) u120 120),Z3801⟩,⟨(R u65 Z832 65),(R (R Z1825 u44 44) u52 52),(R u57 Z2926 57),Z3934⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4078,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1093 70),Z2156,Z3408⟩,⟨Z490,Z1365,(R u126 Z2374 126),Z3641⟩,⟨Z656,(R Z1582 u96 96),(R Z2747 u125 125),Z3840⟩,⟨Z898,Z1866,Z3098,(R Z3958 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3993 u42 42),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z972 u28 28),(R u70 Z1940 70),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨⟨Z315,(R Z4122 u42 42),Z315,Z315⟩,(R u71 Z1146 71),(R (R Z2222 u105 105) u123 123),Z3467⟩,⟨(R (R Z550 u28 28) u44 44),(R Z1454 u61 61),Z2488,Z3724⟩,⟨(R u71 Z721 71),(R u50 Z1696 50),(R u56 Z2810 56),Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4018,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1004,(R u71 Z1988 71),Z3321⟩,⟨(R u1 Z383 1),Z1216,Z2276,Z3563⟩,⟨Z579,(R u26 Z1487 26),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3775⟩,⟨(R (R Z791 u96 96) u112 112),Z1768,(R (R Z2854 u115 115) u120 120),Z3916⟩⟩,⟨⟨⟨Z190,Z4043,Z190,Z190⟩,(R Z1053 u69 69),(R u56 (R u48 Z2025 48) 56),Z3372⟩,⟨Z460,(R (R (R u26 Z1293 26) u28 28) u58 58),(R (R Z2327 u105 105) u125 125),Z3611⟩,⟨(R Z628 u69 69),Z1547,(R Z2721 u61 61),Z3823⟩,⟨Z840,Z1834,(R u121 Z2943 121),Z3941⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4084 u115 115),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1103 70),(R (R Z2166 u105 105) u122 122),Z3417⟩,⟨Z500,(R Z1373 u123 123),Z2421,Z3651⟩,⟨(R u70 Z670 70),(R u32 Z1589 32),(R Z2752 u125 125),Z3859⟩,⟨Z905,Z1881,(R (R Z3102 u122 122) u123 123),(R Z3967 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z977 u28 28) u52 52),(R u70 Z1947 70),Z3257⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4129,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1153 71),Z2257,Z3505⟩,⟨Z556,Z1460,(R u57 (R u50 Z2497 50) 57),Z3739⟩,⟨(R u71 Z729 71),Z1730,(R u56 Z2814 56),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4023,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1025 u5 5),(R u71 Z2000 71),Z3327⟩,⟨(R u65 Z399 65),(R u57 (R u26 Z1226 26) 57),Z2294,Z3569⟩,⟨Z599,(R u126 Z1517 126),Z2607,Z3782⟩,⟨(R u1 Z804 1),(R (R Z1796 u97 97) u115 115),(R u56 Z2863 56),Z3920⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4065,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1069 6),(R (R Z2063 u112 112) u120 120),Z3378⟩,⟨Z474,Z1336,(R u48 Z2333 48),Z3616⟩,⟨(R u6 Z638 6),Z1571,Z2727,Z3828⟩,⟨(R u26 Z856 26),Z1841,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3946⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4102 u42 42),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1116 7),Z2170,Z3432⟩,⟨Z507,Z1411,Z2427,Z3656⟩,⟨(R u70 Z679 70),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u56 Z2757 56),Z3863⟩,⟨Z913,(R (R Z1901 u69 69) u97 97),(R u126 Z3200 126),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4005,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z994,Z1952,(R Z3261 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4137,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1163,Z2264,Z3512⟩,⟨Z563,(R Z1477 u125 125),(R u57 Z2505 57),Z3756⟩,⟨Z739,Z1746,Z2819,Z3904⟩⟩,⟨⟨⟨Z141,Z4031,Z141,Z141⟩,Z1035,Z2005,Z3335⟩,⟨(R u65 Z411 65),(R u121 Z1258 121),(R (R Z2302 u47 47) u61 61),Z3575⟩,⟨Z612,(R u32 Z1536 32),(R (R Z2618 u52 52) u59 59),Z3787⟩,⟨(R u65 Z824 65),Z1812,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3928 u115 115)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4071 u115 115),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1077 6),(R u57 Z2081 57),Z3385⟩,⟨Z481,(R (R Z1346 u28 28) u59 59),Z2362,Z3620⟩,⟨(R u6 Z648 6),Z1576,Z2733,Z3833⟩,⟨Z872,Z1850,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3952⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4108,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1124 7),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3437⟩,⟨Z516,(R (R Z1424 u90 90) u96 96),(R Z2432 u112 112),Z3675⟩,⟨(R u7 Z694 7),(R u1 Z1644 1),(R u56 (R u50 Z2766 50) 56),Z3875⟩,⟨Z925,(R u6 Z1920 6),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3988,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z950 u115 115),Z1926,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z312 71),(R (R Z4117 u42 42) u115 115),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1139 71),(R (R Z2219 u105 105) u123 123),Z3456⟩,⟨Z527,(R Z1450 u61 61),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3719⟩,⟨(R u71 Z714 71),(R u1 Z1655 1),(R u56 Z2807 56),Z3884⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4014,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1001,(R u7 Z1974 7),Z3318⟩,⟨⟨(R u1 Z377 1),Z4159,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1213 u96 96) u120 120),(R Z2272 u112 112),Z3522⟩,⟨Z576,(R u32 (R u26 Z1482 26) 32),(R u50 Z2560 50),Z3762⟩,⟨(R u48 (R u32 Z758 32) 48),Z1754,Z2846,Z3911⟩⟩,⟨⟨⟨Z187,Z4038,Z187,Z187⟩,Z1045,(R u56 (R u48 Z2019 48) 56),Z3352⟩,⟨(R Z443 u42 42),(R u26 Z1277 26),(R (R Z2323 u105 105) u125 125),Z3591⟩,⟨Z622,(R u32 Z1541 32),(R (R (R Z2695 u114 114) u115 115) u120 120),Z3803⟩,⟨(R u65 Z834 65),Z1828,(R u57 Z2927 57),Z3937⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4079 u42 42),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1095 70),Z2161,Z3412⟩,⟨Z493,(R Z1370 u123 123),(R Z2377 u112 112),Z3642⟩,⟨(R u70 Z664 70),(R Z1583 u96 96),(R Z2748 u125 125),Z3841⟩,⟨Z900,Z1869,(R (R Z3099 u122 122) u123 123),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3994 u42 42),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z973 u28 28) u52 52),(R u70 Z1941 70),Z3245⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4123,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1148 71),Z2251,Z3498⟩,⟨(R (R Z551 u28 28) u44 44),Z1456,(R u57 (R u50 Z2490 50) 57),Z3733⟩,⟨(R u71 Z723 71),(R u50 Z1699 50),(R u56 Z2811 56),Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4020,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1013,(R u71 Z1994 71),Z3322⟩,⟨(R u1 Z386 1),(R u57 (R u26 Z1220 26) 57),Z2281,Z3564⟩,⟨Z580,(R u32 (R u26 Z1492 26) 32),(R (R u50 Z2566 50) u58 58),Z3776⟩,⟨Z792,Z1769,(R (R Z2855 u115 115) u120 120),(R Z3917 u42 42)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4045,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1057,(R u56 (R u48 Z2028 48) 56),Z3373⟩,⟨(R Z468 u90 90),(R (R u26 Z1294 26) u58 58),(R (R Z2328 u105 105) u125 125),Z3613⟩,⟨(R Z631 u69 69),Z1552,(R Z2722 u61 61),Z3825⟩,⟨Z845,Z1835,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z3942⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4085,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1105,(R (R Z2167 u105 105) u122 122),Z3424⟩,⟨Z503,(R Z1374 u123 123),Z2422,Z3652⟩,⟨(R u70 Z674 70),(R u32 Z1590 32),Z2753,Z3860⟩,⟨Z907,Z1886,(R Z3103 u123 123),(R Z3968 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3998,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z986,(R u70 Z1949 70),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4131,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1155 71),Z2258,Z3508⟩,⟨Z557,Z1462,(R u57 Z2499 57),Z3742⟩,⟨(R u71 Z730 71),(R (R Z1742 u97 97) u114 114),(R u56 Z2815 56),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4026 u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1027 u5 5),(R u71 Z2002 71),Z3328⟩,⟨(R u65 Z402 65),(R u57 Z1229 57),(R (R Z2297 u47 47) u61 61),Z3570⟩,⟨(R Z601 u5 5),(R (R Z1528 u90 90) u96 96),Z2610,Z3783⟩,⟨(R u1 Z806 1),(R (R Z1798 u97 97) u115 115),(R u56 Z2869 56),Z3921⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4066 u42 42),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1073 6),(R u57 Z2076 57),Z3380⟩,⟨Z477,Z1339,(R (R Z2354 u42 42) u62 62),Z3617⟩,⟨(R u6 Z642 6),Z1572,Z2729,Z3829⟩,⟨(R u50 Z858 50),Z1847,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3949⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4103,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1118 7),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3433⟩,⟨Z510,Z1421,(R Z2429 u112 112),Z3658⟩,⟨Z686,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u50 Z2759 50),Z3864⟩,⟨Z916,Z1905,(R u126 Z3204 126),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4006,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z995,Z1958,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z368,Z4139,Z368,Z368⟩,(R u56 (R u32 Z1172 32) 56),Z2265,Z3514⟩,⟨Z568,(R Z1478 u125 125),(R u121 Z2532 121),Z3758⟩,⟨(R u32 Z745 32),Z1748,Z2820,Z3905⟩⟩,⟨⟨⟨Z161,Z4033,Z161,Z161⟩,Z1037,Z2011,Z3337⟩,⟨(R Z417 u105 105),(R u121 Z1260 121),Z2304,Z3577⟩,⟨Z613,(R u32 Z1537 32),(R (R Z2619 u52 52) u59 59),Z3789⟩,⟨(R u65 Z826 65),(R (R Z1820 u44 44) u52 52),(R (R u56 Z2883 56) u64 64),Z3929⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4072,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1086 70),(R u57 Z2083 57),Z3386⟩,⟨Z484,Z1354,(R u126 Z2363 126),Z3632⟩,⟨(R u6 Z650 6),Z1578,Z2738,Z3835⟩,⟨(R (R Z895 u90 90) u114 114),Z1851,Z3095,Z3955⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4110,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1127 7),Z2203,Z3441⟩,⟨Z519,(R (R Z1427 u90 90) u96 96),(R Z2433 u112 112),Z3686⟩,⟨(R u7 Z697 7),(R u1 Z1647 1),(R u126 Z2787 126),Z3880⟩,⟨Z926,(R u6 Z1921 6),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3991,(R u1 Z16 1),(R u1 Z16 1)⟩,Z951,(R u70 Z1935 70),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨(R u71 Z313 71),(R Z4118 u42 42),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1142 71),(R (R Z2220 u105 105) u123 123),Z3460⟩,⟨Z528,(R Z1451 u61 61),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3721⟩,⟨(R u71 Z717 71),(R u1 Z1659 1),(R u56 Z2808 56),Z3885⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4015,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1002,(R u7 Z1977 7),Z3319⟩,⟨⟨(R u1 Z379 1),Z4161,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1214 u96 96) u120 120),(R Z2274 u112 112),Z3524⟩,⟨Z577,(R u32 Z1483 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3763⟩,⟨(R (R Z789 u96 96) u112 112),Z1760,Z2847,Z3912⟩⟩,⟨⟨⟨Z188,Z4039,Z188,Z188⟩,Z1048,(R u48 Z2022 48),Z3353⟩,⟨Z451,(R (R (R u26 Z1291 26) u28 28) u58 58),(R (R Z2325 u105 105) u125 125),Z3593⟩,⟨Z625,(R u32 Z1543 32),(R (R (R Z2696 u114 114) u115 115) u120 120),Z3805⟩,⟨(R u65 Z835 65),Z1829,(R u57 Z2928 57),Z3938⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4080,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1097 70),(R (R Z2164 u105 105) u122 122),Z3413⟩,⟨Z495,(R Z1371 u123 123),Z2419,Z3644⟩,⟨(R u70 Z667 70),(R Z1584 u96 96),(R Z2750 u125 125),Z3854⟩,⟨Z902,(R Z1874 u5 5),(R (R Z3100 u122 122) u123 123),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z975 u28 28) u52 52),(R u70 Z1944 70),Z3246⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4126 u115 115),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1150 71),Z2252,Z3500⟩,⟨(R (R Z552 u28 28) u44 44),Z1457,(R u57 (R u50 Z2493 50) 57),Z3735⟩,⟨(R u71 Z726 71),(R u50 Z1705 50),(R u56 Z2812 56),Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4021 u42 42),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1019,(R u71 Z1997 71),Z3323⟩,⟨Z391,(R u57 (R u26 Z1223 26) 57),Z2283,Z3566⟩,⟨Z590,(R u32 (R u26 Z1493 26) 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3778⟩,⟨(R u1 Z795 1),Z1777,(R (R Z2857 u115 115) u120 120),(R Z3918 u42 42)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4047,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1060 6),(R (R Z2061 u112 112) u120 120),Z3375⟩,⟨(R Z472 u90 90),(R (R (R u26 Z1295 26) u28 28) u58 58),Z2329,Z3614⟩,⟨Z633,Z1553,(R Z2724 u61 61),Z3826⟩,⟨(R u26 Z847 26),Z1839,Z3052,Z3944⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4087,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1110,(R (R Z2168 u105 105) u122 122),Z3425⟩,⟨Z504,Z1409,Z2424,Z3653⟩,⟨(R u70 Z676 70),(R u32 Z1595 32),(R u56 (R u50 Z2754 50) 56),Z3861⟩,⟨Z909,Z1892,(R u126 Z3198 126),Z3969⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4003 u115 115),Z35,Z35⟩,Z991,(R u70 Z1950 70),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4134 u115 115),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1156 71),Z2259,Z3509⟩,⟨Z560,Z1468,(R u57 Z2502 57),Z3746⟩,⟨(R u71 Z732 71),(R (R Z1743 u97 97) u114 114),Z2817,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4027,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,(R u71 Z2003 71),Z3331⟩,⟨(R u65 Z405 65),(R u121 Z1255 121),(R (R Z2299 u47 47) u61 61),Z3572⟩,⟨(R Z602 u5 5),Z1534,(R (R Z2615 u52 52) u59 59),Z3784⟩,⟨(R u1 Z808 1),Z1799,(R u56 Z2875 56),Z3922⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4067,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1074 6),(R u57 Z2078 57),Z3382⟩,⟨Z478,(R (R Z1344 u28 28) u59 59),Z2360,Z3618⟩,⟨(R u6 Z644 6),Z1573,Z2730,Z3830⟩,⟨(R u50 (R u26 Z860 26) 50),Z1848,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3950⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4104,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1120 7),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3434⟩,⟨Z512,(R (R Z1422 u90 90) u96 96),(R Z2430 u112 112),Z3661⟩,⟨(R u7 Z688 7),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u50 Z2760 50),Z3866⟩,⟨Z919,(R u6 Z1912 6),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4009,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z998,(R u7 Z1965 7),(R u126 Z3291 126)⟩,⟨⟨(R u1 Z370 1),(R Z4153 u115 115),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u56 (R u32 Z1178 32) 56),Z2269,Z3515⟩,⟨Z569,(R Z1479 u125 125),(R (R (R Z2537 u97 97) u114 114) u115 115),Z3759⟩,⟨(R u48 (R u32 Z749 32) 48),Z1749,Z2823,Z3906⟩⟩,⟨⟨⟨Z162,Z4034,Z162,Z162⟩,Z1039,(R u48 Z2013 48),Z3339⟩,⟨Z421,(R u121 Z1261 121),Z2306,Z3578⟩,⟨Z616,(R u32 Z1538 32),(R Z2620 u59 59),Z3791⟩,⟨(R u65 Z828 65),(R (R Z1823 u44 44) u52 52),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3930⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4074,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1089 70),(R Z2086 u42 42),Z3388⟩,⟨Z486,Z1356,(R u126 Z2365 126),Z3633⟩,⟨(R u6 Z651 6),Z1579,Z2739,Z3837⟩,⟨(R (R Z896 u90 90) u114 114),Z1852,Z3096,Z3956⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4112,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1129 7),Z2205,Z3443⟩,⟨Z521,Z1428,(R u48 Z2450 48),Z3706⟩,⟨(R u7 Z700 7),(R u1 Z1649 1),(R u126 Z2788 126),Z3881⟩,⟨Z929,(R u6 Z1923 6),Z3211,Z3982⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
