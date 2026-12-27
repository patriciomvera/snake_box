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
private def s2108301 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14228570166) (lf 155653) (lf 155653)) (lf 12684992677) (lf 5839151123) (lf 3260675)) (node (lf 1220629) (lf 105015642742935) (lf 121510733455517) (lf 3457325)) (node (lf 1286173) (lf 140200551833759) (lf 136904835915977) (lf 3473761)) (node (lf 1368103) (lf 8560262138234951729288) (lf 1076488969238724782) (lf 15435874309))) (node (node (node (lf 79791760605864921497911300) (lf 117661166649416) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702695) (lf 188022327394326) (lf 3260685)) (node (lf 30238650327059) (lf 11584834534455804051498) (lf 1144036915530023070) (lf 3440955)) (node (lf 12684861589) (lf 1663173) (lf 130307900334251) (lf 3359083)) (node (lf 100067236446375) (lf 5436448843) (lf 1859763) (lf 17046683655))) (node (node (node (lf 112161730035856) (lf 139652339056726) (lf 112161730035856) (lf 112161730035856)) (lf 97318457376912) (lf 119311307448473) (lf 3277079)) (node (lf 18143619768341) (lf 855787295844155546) (lf 1892579) (lf 3211591)) (node (lf 10671579287) (lf 56630687899719) (lf 893005) (lf 3473779)) (node (lf 8560081976655523119240) (lf 15906611405) (lf 1153058409375531192) (lf 14630920282))) (node (node (lf 270353) (lf 169328817618980) (lf 1558295504352788506) (lf 3359011)) (node (lf 7969822186296669536392) (lf 4228341791) (lf 1612349146651181094) (lf 3408215)) (node (lf 2885984291) (lf 44535120453701) (lf 61030076833871) (lf 3408255)) (node (lf 1417261) (lf 16040845519) (lf 141304358887615) (lf 126454038577176)))) (node (node (node (node (lf 73733) (lf 128655075131446) (lf 73733) (lf 73733)) (lf 1433647) (lf 121510599237781) (lf 3416479)) (node (lf 10182728842672787832836) (lf 855785096552431766) (lf 14832803997) (lf 3424565)) (node (lf 2214830101) (lf 1144019321196232862) (lf 136355080093896) (lf 3375461)) (node (lf 56628540153895) (lf 58829979623499) (lf 7449976881) (lf 1187847))) (node (node (node (lf 109962438246537) (lf 136352864600136) (lf 109962438246537) (lf 109962438246537)) (lf 12819226795) (lf 122609976533143) (lf 3211535)) (node (lf 84022336846697872777953286) (lf 105016045559987) (lf 193520221159456) (lf 3375425)) (node (lf 1302559) (lf 1859787) (lf 131407411765419) (lf 3285391)) (node (lf 10920688686960707141640) (lf 7315529805) (lf 3080313) (lf 11275477032))) (node (node (node (lf 385055) (lf 139652607492186) (lf 385055) (lf 385055)) (lf 483379) (lf 977398781112287384) (lf 3473689)) (node (lf 1261025489527685128) (lf 499771) (lf 6644342821) (lf 3408201)) (node (lf 14966579351) (lf 13893181639) (lf 130307833036972) (lf 3375481)) (node (lf 1400875) (lf 7449747535) (lf 17181802716) (lf 15704662122))) (node (node (lf 1319057) (lf 1499191) (lf 122610245001371) (lf 3309863)) (node (lf 17044376608787) (lf 8523341879) (lf 131407277777123) (lf 3539287)) (node (lf 3422871587) (lf 1477220814650114056) (lf 69826438291535) (lf 3539327)) (node (lf 7315267629) (lf 5436465229) (lf 140754603065534) (lf 100066832859176)))) (node (node (node (node (lf 73735) (lf 14228602938) (lf 73735) (lf 73735)) (lf 7449485359) (lf 118761551593620) (lf 3547567)) (node (lf 14228357269) (lf 136901614297241) (lf 122610245099679) (lf 3359031)) (node (lf 6241361941) (lf 4228259873) (lf 1925227) (lf 3506533)) (node (lf 56628540203047) (lf 15772262603) (lf 202317522370608) (lf 12482723847))) (node (node (node (lf 237573) (lf 15436775526) (lf 237573) (lf 237573)) (lf 16040583343) (lf 122060220711062) (lf 3326223)) (node (lf 118208171548823) (lf 103916399648923) (lf 193520221159456) (lf 3506497)) (node (lf 2080595991) (lf 1459208065542299652) (lf 1062978719843958954) (lf 3441009)) (node (lf 1333091880732491784) (lf 100344827939109294114947140) (lf 141303956185305) (lf 12483436602))) (node (node (node (lf 1433745) (lf 136355146301546) (lf 1433745) (lf 1433745)) (lf 3691405347) (lf 1794139) (lf 3195163)) (node (lf 101715094462601) (lf 499757) (lf 195719646969892) (lf 3162443)) (node (lf 2214846489) (lf 127007486189767) (lf 7449960527) (lf 3473785)) (node (lf 10994520702001000833058) (lf 12322920481182758551622) (lf 2089087) (lf 17046839422))) (node (node (lf 1812111379) (lf 1396149973036711974) (lf 120960977551514) (lf 3457321)) (node (lf 50031738707987) (lf 69823216672799) (lf 128108608413863) (lf 3490139)) (node (lf 2751766563) (lf 110514274869385) (lf 131407411994831) (lf 10200743941)) (node (lf 90673421238059478307651620) (lf 5436448841) (lf 17249067257) (lf 117659019165736)))) (node (node (node (node (lf 1122313) (lf 128655343566906) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 47834326425623) (lf 3227913)) (node (lf 47830433718291) (lf 136351858475160) (lf 140202699579551) (lf 3506487)) (node (lf 12684861595) (lf 1441185969645944864) (lf 13355929156955920744490) (lf 3424615)) (node (lf 100617059377319) (lf 129207314800843) (lf 811091) (lf 14630469639))) (node (node (node (lf 1679505) (lf 119861129461846) (lf 1679505) (lf 1679505)) (lf 401453) (lf 136903762043081) (lf 3227925)) (node (lf 117658348617879) (lf 105015911211163) (lf 811043) (lf 3195205)) (node (lf 10805829787) (lf 116561924391109) (lf 7315742797) (lf 3539313)) (node (lf 128104447402121) (lf 14027432133) (lf 140754200363224) (lf 1736849))) (node (node (lf 1695919) (lf 12483739827) (lf 50033349713947) (lf 3490077)) (node (lf 119309428007061) (lf 103916332482716) (lf 61029808365639) (lf 3457357)) (node (lf 270361) (lf 15503909063) (lf 7449927727) (lf 3219847)) (node (lf 129205167038635) (lf 14966972619) (lf 210015244632126) (lf 109961363914776))) (node (node (lf 3422740499) (lf 105015777091751) (lf 6241869853) (lf 3244331)) (node (lf 120409073885339) (lf 140200551866551) (lf 1071984270166999206) (lf 3318163)) (node (lf 335909) (lf 128106595131529) (lf 140203773452495) (lf 13422362629)) (node (lf 15906218155) (lf 114912791199888) (lf 3195139) (lf 136350717116456))))) (node (node (node (node (node (lf 286725) (lf 117659958689846) (lf 286725) (lf 286725)) (lf 15906218149) (lf 6107586579) (lf 3293443)) (node (lf 1677893651) (lf 855785096552530086) (lf 14832853197) (lf 3440943)) (node (lf 2214830107) (lf 860289795624386718) (lf 136904835915945) (lf 3490145)) (node (lf 56627600613411) (lf 8560262142083443769480) (lf 1144045712696787118) (lf 15704342533))) (node (node (node (lf 110512261243017) (lf 119860189937736) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 122610110881991) (lf 3293453)) (node (lf 47830836371475) (lf 11584834534455804051482) (lf 1144036915261587614) (lf 3522875)) (node (lf 14832345237) (lf 1859781) (lf 130307900137643) (lf 3391851)) (node (lf 126455515512999) (lf 5167996997) (lf 1851570) (lf 10200743953))) (node (node (node (lf 253969) (lf 126458467762266) (lf 253969) (lf 253969)) (lf 97318323159184) (lf 136903762026649) (lf 3375385)) (node (lf 13745439023113) (lf 846779546229620890) (lf 1925347) (lf 3227975)) (node (lf 12819095707) (lf 56630687948871) (lf 892973) (lf 3506547)) (node (lf 8560118005452542083208) (lf 8707854109071898132676) (lf 17248919773) (lf 15435874321))) (node (node (lf 401425) (lf 169328817618964) (lf 122610379350219) (lf 3162407)) (node (lf 7969822190145161576584) (lf 8523341883) (lf 1612345298024710182) (lf 3424599)) (node (lf 3422855203) (lf 40136939708425) (lf 61030076833839) (lf 3441023)) (node (lf 3288703019) (lf 8781650092566125297862) (lf 141304358756543) (lf 128653061865496)))) (node (node (node (node (lf 172037) (lf 136351656640566) (lf 172037) (lf 172037)) (lf 3288719403) (lf 121510330671253) (lf 3449251)) (node (lf 117108525703317) (lf 855784546461073558) (lf 995415378645057692) (lf 3473717)) (node (lf 4093911069) (lf 1144019320927797406) (lf 136355080093864) (lf 3391845)) (node (lf 30239724199971) (lf 58829979639883) (lf 7449747505) (lf 10200743943))) (node (node (node (lf 237585) (lf 139651399532616) (lf 237585) (lf 237585)) (lf 16040452267) (lf 122060287959238) (lf 3244303)) (node (lf 84023517438318590189256710) (lf 105016045559979) (lf 23623073824) (lf 3408193)) (node (lf 2214846491) (lf 124258371551428) (lf 1071986469458690250) (lf 3342703)) (node (lf 1333091880732508196) (lf 6241755205) (lf 3080313) (lf 12214255633))) (node (node (node (lf 647215) (lf 128658296356966) (lf 647215) (lf 647215)) (lf 417827) (lf 1117012018962530456) (lf 3490073)) (node (lf 1261025489527668744) (lf 4094124077) (lf 7315431461) (lf 3424585)) (node (lf 14966841503) (lf 14430052551) (lf 1957999) (lf 3408249)) (node (lf 58827831877675) (lf 5302214727) (lf 17181802684) (lf 16643981329))) (node (node (lf 1450129) (lf 30239992635415) (lf 122060556427466) (lf 3375401)) (node (lf 32437673631771) (lf 8523341871) (lf 128108608643239) (lf 3359067)) (node (lf 6644097059) (lf 1477224663142154248) (lf 69826438291503) (lf 57349)) (node (lf 4094009381) (lf 5436465225) (lf 140754602934462) (lf 102265856147496)))) (node (node (node (node (lf 188423) (lf 117660227125306) (lf 188423) (lf 188423)) (lf 3154468903) (lf 120960574849172) (lf 3383707)) (node (lf 116558702772373) (lf 136901614182553) (lf 140202699612367) (lf 3408183)) (node (lf 6241624093) (lf 4094042145) (lf 13355938164705535475786) (lf 3539301)) (node (lf 88858040197222780681601030) (lf 129207314784459) (lf 1657385143260282928) (lf 13422362631))) (node (node (node (lf 9887797121271134814212) (lf 15705210986) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8781505959783715651750) (lf 119311441764553) (lf 3490067)) (node (lf 118209782161559) (lf 103916399583387) (lf 1859683) (lf 3522881)) (node (lf 4228112411) (lf 14295834821) (lf 1071985919098699946) (lf 3457393)) (node (lf 101716168335525) (lf 14027432139) (lf 141303956185273) (lf 13422362641))) (node (node (node (lf 1695889) (lf 139653681234026) (lf 1695889) (lf 1695889)) (lf 3959840803) (lf 51133398278219) (lf 3244315)) (node (lf 119307280507017) (lf 499741) (lf 1603340847549022244) (lf 3244363)) (node (lf 270367) (lf 127008023060679) (lf 7449960495) (lf 3506553)) (node (lf 10994736874783114616866) (lf 14027448523) (lf 25636626542) (lf 92369177608216))) (node (node (lf 3422724115) (lf 1396149973036711958) (lf 122060489179290) (lf 3506473)) (node (lf 10404224882845128286226) (lf 96114251522628260181950494) (lf 127008828350631) (lf 3178845)) (node (lf 303139) (lf 128107668906183) (lf 131407411994799) (lf 11274616837)) (node (lf 11879686315) (lf 5436448841) (lf 17249059064) (lf 119858042454056)))) (node (node (node (node (lf 40134926082057) (lf 136351925076026) (lf 40134926082057) (lf 40134926082057)) (lf 7449600047) (lf 188022327492678) (lf 3178765)) (node (lf 30238650343447) (lf 136351858360472) (lf 1144036915530088654) (lf 3522871)) (node (lf 14832345243) (lf 175926021586976) (lf 13355938164155175485482) (lf 3457383)) (node (lf 127005338443943) (lf 15772377291) (lf 811059) (lf 15435874311))) (node (node (node (lf 1417373) (lf 126458199326806) (lf 1417373) (lf 1417373)) (lf 401449) (lf 119311441666201) (lf 3277077)) (node (lf 117659959230615) (lf 102816351084699) (lf 7181492323) (lf 3227973)) (node (lf 10805829783) (lf 1630279) (lf 7315742765) (lf 3359091)) (node (lf 128105521225897) (lf 15906513101) (lf 140754200363192) (lf 14362001425))) (node (node (lf 113261375897744) (lf 4094058533) (lf 1558296054712647754) (lf 3359007)) (node (lf 6789122479188201341064) (lf 1564735) (lf 61029808365607) (lf 3490127)) (node (lf 88521290514576) (lf 127008023109831) (lf 8523735119) (lf 3416479)) (node (lf 129205167055019) (lf 16040714443) (lf 210015244632126) (lf 14228324376))) (node (node (lf 5570224147) (lf 101717107859607) (lf 1567303803656044572) (lf 3260715)) (node (lf 120409073901723) (lf 140200551866543) (lf 1044962122311188646) (lf 3375457)) (node (lf 368677) (lf 8560262142083443769540) (lf 140203773452463) (lf 1736709)) (node (lf 11879686309) (lf 114912791167120) (lf 3219847) (lf 139649252048936))))) (node (node (node (node (node (lf 286739) (lf 119858981978166) (lf 286739) (lf 286739)) (lf 15906349229) (lf 1522266157846519826) (lf 3326211)) (node (lf 1946329107) (lf 855785096552530070) (lf 14832853149) (lf 3375413)) (node (lf 1946378261) (lf 1144019321196298414) (lf 128108608430249) (lf 3514795)) (node (lf 30239724216359) (lf 8560262142083443753096) (lf 1144045712428351662) (lf 16643981317))) (node (node (node (lf 92369178460297) (lf 126457259802696) (lf 92369178460297) (lf 92369178460297)) (lf 16040468655) (lf 122610110881943) (lf 3326221)) (node (lf 47832446984211) (lf 11584825526706189451290) (lf 6241787937) (lf 3309887)) (node (lf 14832607389) (lf 1663175) (lf 131407411962059) (lf 3441003)) (node (lf 126456052433063) (lf 5436448837) (lf 2039929) (lf 10201735192))) (node (node (node (lf 385041) (lf 128657491050586) (lf 385041) (lf 385041)) (lf 1466419) (lf 136903761928345) (lf 3408153)) (node (lf 1261025489527685140) (lf 855786745484361882) (lf 7315677253) (lf 3342663)) (node (lf 14966579355) (lf 12027664488512367419398) (lf 15906726093) (lf 3539315)) (node (lf 8560118009301034123400) (lf 1695823) (lf 17248919741) (lf 15436226662))) (node (node (lf 663569) (lf 169328146415636) (lf 122610379350171) (lf 3211559)) (node (lf 7969822190145161560200) (lf 4228309039) (lf 1612349146650951718) (lf 3473751)) (node (lf 6644080675) (lf 44535120437257) (lf 69826438324303) (lf 3473791)) (node (lf 3020251173) (lf 1712209) (lf 140203773386943) (lf 136349643374616)))) (node (node (node (node (lf 303109) (lf 139650191573046) (lf 303109) (lf 303109)) (lf 3288719399) (lf 120960776315076) (lf 3482023)) (node (lf 10470228117) (lf 101717107875993) (lf 122610245099727) (lf 3506485)) (node (lf 6241394717) (lf 4228358193) (lf 128108541313192) (lf 3424613)) (node (lf 56628003266595) (lf 1486237360290627659) (lf 7315529777) (lf 11274616839))) (node (node (node (lf 368657) (lf 14363033686) (lf 368657) (lf 368657)) (lf 12819226791) (lf 122060287959190) (lf 3260687)) (node (lf 84023517546408279781031942) (lf 105016045559963) (lf 193520221159456) (lf 3440961)) (node (lf 2214846487) (lf 1613893) (lf 1071986469458690218) (lf 3375473)) (node (lf 1333088032240467976) (lf 7315497029) (lf 3080313) (lf 12215001142))) (node (node (node (lf 9961593105864873607174) (lf 136354877866086) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 417811) (lf 1117012018962432152) (lf 3522841)) (node (lf 101715094462613) (lf 4094124061) (lf 195720318304324) (lf 3457353)) (node (lf 8191210140627843104918) (lf 15503794375) (lf 7449960551) (lf 3424633)) (node (lf 58827831894059) (lf 7449731147) (lf 17181671612) (lf 16644186232))) (node (node (lf 1712273) (lf 34638307581975) (lf 122060556427418) (lf 3408169)) (node (lf 50031738724379) (lf 8523341855) (lf 131407277777095) (lf 3391835)) (node (lf 87650737709102135901454371) (lf 1477224663142137864) (lf 110621361574202983892762670) (lf 139269)) (node (lf 7315234853) (lf 5436465225) (lf 1153061708313116862) (lf 109962437656616)))) (node (node (node (node (lf 319495) (lf 119859250413626) (lf 319495) (lf 319495)) (lf 4228243499) (lf 990910679573102740) (lf 3178761)) (node (lf 1237015) (lf 101717040758936) (lf 140202699612319) (lf 3424567)) (node (lf 85837127663781805736280084) (lf 175926021685296) (lf 13355938164705535475754) (lf 3359079)) (node (lf 88859811084653856798556166) (lf 14698537163) (lf 202317522141232) (lf 1736711))) (node (node (node (lf 1286289) (lf 16644735096) (lf 1286289) (lf 1286289)) (lf 1450033) (lf 136903762043093) (lf 3178773)) (node (lf 118209782210711) (lf 105015911276715) (lf 843875) (lf 3547567)) (node (lf 4228112407) (lf 14295867589) (lf 1941613) (lf 3482023)) (node (lf 101716168335497) (lf 14832738507) (lf 141303956054201) (lf 13422960712))) (node (node (node (lf 1433759) (lf 139654620758136) (lf 1433759) (lf 1433759)) (lf 3959840787) (lf 51133398278171) (lf 3277083)) (node (lf 119309428007063) (lf 12685107373) (lf 195720318058532) (lf 3342667)) (node (lf 2214830105) (lf 14430101703) (lf 8523735143) (lf 3539321)) (node (lf 102816082665643) (lf 14966989007) (lf 210015244632126) (lf 100065759117336))) (node (node (lf 5570207763) (lf 1396146124410372118) (lf 1810525) (lf 3522857)) (node (lf 10404368998033204142098) (lf 105015911309487) (lf 131407143297191) (lf 3277149)) (node (lf 3020234789) (lf 128106595147913) (lf 140203773485263) (lf 12214255621)) (node (lf 11611234469) (lf 663629) (lf 3162371) (lf 126455112319016)))) (node (node (node (node (lf 79790579942186610048679940) (lf 139650460008506) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 91277957943850287122169894) (lf 188022327492630) (lf 3195149)) (node (lf 47830836387863) (lf 1531963) (lf 1004422578034032798) (lf 3359035)) (node (lf 10805813397) (lf 175925887369248) (lf 131407546245323) (lf 3506535)) (node (lf 127005875314855) (lf 1053962173398221003) (lf 679987) (lf 15704342535))) (node (node (node (lf 1679517) (lf 128657222615126) (lf 1679517) (lf 1679517)) (lf 97318524526761) (lf 136903762043033) (lf 3211543)) (node (lf 117659959279767) (lf 855787295844221098) (lf 6913024035) (lf 3342661)) (node (lf 12819112095) (lf 47834058006599) (lf 7315742797) (lf 3391859)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 140754200232120) (lf 14362484822))) (node (node (lf 1187857) (lf 3422855189) (lf 1558296054712647706) (lf 3408159)) (node (lf 7969714099905612644488) (lf 4228341815) (lf 56631493189671) (lf 3342675)) (node (lf 88521290481808) (lf 1035945575865450695) (lf 8523735087) (lf 3359103)) (node (lf 102266259734699) (lf 14966972615) (lf 210015244632126) (lf 117657945423896))) (node (node (lf 5570256915) (lf 105015642841239) (lf 121510733455565) (lf 3309867)) (node (lf 102265185861787) (lf 140200551866527) (lf 1071984270166769830) (lf 3408225)) (node (lf 1376421) (lf 7969930299079227113608) (lf 1144045712696983758) (lf 14362001413)) (node (lf 12685025453) (lf 114912656949392) (lf 3227907) (lf 102266795671606))))) (node (node (node (node (node (lf 1161947396767268868) (lf 126456051843126) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 8707709976289488486564) (lf 121510599237829) (lf 3350935)) (node (lf 1946361877) (lf 828762948696850582) (lf 14832804045) (lf 3391797)) (node (lf 6241361947) (lf 1144019321196298398) (lf 136904835670185) (lf 3539297)) (node (lf 56628003282983) (lf 1663051) (lf 7449976913) (lf 17046683653))) (node (node (node (lf 109961364504713) (lf 128656283091016) (lf 109961364504713) (lf 109961364504713)) (lf 11745452199) (lf 119311441649815) (lf 3162383)) (node (lf 47832447049751) (lf 11584834533905444192282) (lf 23623073872) (lf 3350935)) (node (lf 8117414157133615939732) (lf 1859783) (lf 131407411962027) (lf 3457387)) (node (lf 1384489) (lf 6241787981) (lf 3080313) (lf 11274616849))) (node (node (node (lf 647185) (lf 136354072559706) (lf 647185) (lf 647185)) (lf 450611) (lf 1117012018962530504) (lf 3424537)) (node (lf 1261021641035644936) (lf 1548349) (lf 7315677221) (lf 3375433)) (node (lf 12819095703) (lf 12027736546106405347334) (lf 15906726061) (lf 3252619)) (node (lf 8560118009301034107016) (lf 5436465223) (lf 17248788669) (lf 15704342545))) (node (node (lf 1187977) (lf 169328817504276) (lf 121510733373595) (lf 3227943)) (node (lf 1269787) (lf 4228309023) (lf 13208364209366475784230) (lf 3490135)) (node (lf 2886000675) (lf 1477224663142154308) (lf 69826438324271) (lf 3506559)) (node (lf 3288703013) (lf 5436465229) (lf 140754603065566) (lf 139648178307096)))) (node (node (node (node (lf 565253) (lf 109963645616186) (lf 565253) (lf 565253)) (lf 4228259887) (lf 120960776315028) (lf 3514795)) (node (lf 14228324501) (lf 136901614297257) (lf 140202699612375) (lf 3522869)) (node (lf 4093878293) (lf 4228358177) (lf 136355079848104) (lf 3457381)) (node (lf 56628540137507) (lf 14698520779) (lf 202317522370640) (lf 12214255623))) (node (node (node (lf 630801) (lf 14631469146) (lf 630801) (lf 630801)) (lf 16040452263) (lf 118761685827734) (lf 3293455)) (node (lf 100615985504407) (lf 103916399648939) (lf 23622975520) (lf 3473729)) (node (lf 4228128799) (lf 5167980613) (lf 1071986469458493610) (lf 3408241)) (node (lf 1333091880732508168) (lf 7315628109) (lf 3080313) (lf 12482723857))) (node (node (node (lf 1302673) (lf 139653412798566) (lf 1302673) (lf 1302673)) (lf 3959873587) (lf 1117012018828214424) (lf 3162395)) (node (lf 119307280507029) (lf 4094124061) (lf 195720318304292) (lf 3490121)) (node (lf 1318945) (lf 118211393167559) (lf 8523735147) (lf 3449251)) (node (lf 58827831861283) (lf 7449731143) (lf 15839494332) (lf 17046683665))) (node (node (lf 1543675923) (lf 11437260579116744491030) (lf 999920078253801626) (lf 3424553)) (node (lf 50031738740763) (lf 69823216705591) (lf 131407277777063) (lf 3440987)) (node (lf 1351717) (lf 128106595147973) (lf 140203773485287) (lf 1187845)) (node (lf 7315365933) (lf 663631) (lf 140203706269886) (lf 14228455464)))) (node (node (node (node (lf 581639) (lf 126456320278586) (lf 581639) (lf 581639)) (lf 4228243495) (lf 1761367) (lf 3211529)) (node (lf 30238247673875) (lf 136351858475176) (lf 140202699579599) (lf 3473719)) (node (lf 10537361557) (lf 175926021685280) (lf 13355938164705535279146) (lf 3408231)) (node (lf 88859811120685952352403462) (lf 15772278987) (lf 202317387923504) (lf 14362001415))) (node (node (node (lf 1417361) (lf 17047388286) (lf 1417361) (lf 1417361)) (lf 401455) (lf 119311441764505) (lf 3195157)) (node (lf 100066162573463) (lf 105015911276699) (lf 876643) (lf 3178821)) (node (lf 10551816850933027127318) (lf 117111747322053) (lf 893035) (lf 3506545)) (node (lf 128105521160359) (lf 15906480331) (lf 136904835801273) (lf 1736721))) (node (node (lf 1695903) (lf 12550856883) (lf 51133398212635) (lf 3391773)) (node (lf 119307280490633) (lf 12685107357) (lf 1892455) (lf 3391821)) (node (lf 270365) (lf 15503843527) (lf 7449927759) (lf 3187075)) (node (lf 129204361732267) (lf 13893198023) (lf 25636626494) (lf 102264782405656))) (node (node (lf 1812127763) (lf 101717107957927) (lf 6241869901) (lf 3162411)) (node (lf 102815008792731) (lf 105015911309471) (lf 1071984270166999238) (lf 3342685)) (node (lf 3020234789) (lf 128107668906181) (lf 140203773485231) (lf 12482723845)) (node (lf 12684992683) (lf 663625) (lf 3187075) (lf 128654135607336)))) (node (node (node (node (lf 79791760533807327459983364) (lf 14228717640) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879702699) (lf 1540278906820018198) (lf 3244301)) (node (lf 47832447000599) (lf 34638710399003) (lf 1144036915530088606) (lf 3391803)) (node (lf 14832378013) (lf 1630405) (lf 131407546245291) (lf 3539303)) (node (lf 127005875364007) (lf 1679437) (lf 203416228479026) (lf 16643981319))) (node (node (node (lf 1679533) (lf 136353804124246) (lf 1679533) (lf 1679533)) (lf 97318457409680) (lf 136903762026697) (lf 3227927)) (node (lf 1253401) (lf 855787295844221082) (lf 15772475619) (lf 3162439)) (node (lf 14966595743) (lf 56630151028807) (lf 7315742765) (lf 3424627)) (node (lf 8560118009301034123428) (lf 15906480325) (lf 136904768684216) (lf 14630469649))) (node (node (lf 139273) (lf 4093943829) (lf 1558296054712582170) (lf 3522847)) (node (lf 7969822190145161576596) (lf 4228341807) (lf 1612349146651181126) (lf 3359063)) (node (lf 2617548835) (lf 1646665) (lf 69826438324327) (lf 3383707)) (node (lf 128654538801323) (lf 16040714439) (lf 141304358887647) (lf 119856968712216))) (node (node (lf 82814444134824463330082835) (lf 100617327796375) (lf 14832853205) (lf 3326251)) (node (lf 119857371906203) (lf 140200551833775) (lf 1071983720075411622) (lf 3440993)) (node (lf 1409189) (lf 8560226109437932765320) (lf 1144045712696983726) (lf 14630469637)) (node (lf 15906250925) (lf 6107619411) (lf 3252619) (lf 109963377180726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10ba42bc19d09f5 0xc8429548598166 0x1d7c3a4485b8646 0x21762cf85a90e76) (w 0x18a242fc6290099 0x1c02685f90eb2 0x218e0c7819110c3 0x10aa432c3950655)) (q (w 0x168442b486786a6 0x21a6249846a90af 0x1514020486b8732 0x1c5426f486d8a8e) (w 0x21c63a485a690df 0x21d636f88738c26 0x1d2443bc75f0d21 0x21ee3ab861a90f3))) (q (q (w 0x21f600380330bea 0x21fe261839b0a61 0x1382440c5f5000d 0x17ec30e48838a9a) (w 0x2216314861d8066 0x221e2bb857500b5 0x102444c5f10bd5 0x14b42998205076e)) (q (w 0x223616b886c9117 0x21ba447c4830081 0x12fc2d1486f8c26 0x148629085a29123) (w 0x9ca449c18904e1 0x18343874895813e 0xbf424c85ee912f 0x226e39a871a9133)))) (q (q (q (w 0x9c4270889d8d2e 0x29c0528862913f 0x228e3ad874a9143 0xbec02d48a58e16) (w 0x75416048a785fa 0x22ae158846c9153 0x19aa456c3b70b91 0x12dc28d48af8ebe)) (q (w 0x22c6118805a8a37 0x1452459c75f0e41 0x22c245ac4b70a6e 0x82c0e848b187be) (w 0xc5c0608272916f 0x1a14354869504c6 0x1d743b186130c16 0x10d421640c1848e))) (q (q (w 0x17ec2fc80069173 0x22b61da88ac9177 0x1c5245ec4b5099d 0x138c34288bf8ebe) (w 0x2306123818904ca 0x19ee32a87290cf5 0x230e1a98439085d 0x1a1a462c5af0f09)) (q (w 0x231e2d688a39146 0x116a464c433085d 0xd0c20d48cb88ea 0x1d1c36148cd87fe) (w 0x1d8a468c62b119f 0x235637188d38e9e 0x1342367c60f0d9d 0xcec46448d78e16))))) (q (q (q (q (w 0x236e1a988c891b3 0x2376006800b04c9 0x184c34e48df8492 0x23863a386668d3b) (w 0x65e02681970c56 0x238e3b680030ed6 0x137a472c4b509a1 0x123c21848e7867e)) (q (w 0x1d343a7873091d3 0x23b645285ac91d7 0x1d24477c75f0eb9 0x23ce2d785d511e3) (w 0x235a47ac8970d15 0x1a1c13248d78c12 0x16b43a588f78eb6 0x23ee2eb878691f3))) (q (q (w 0x16aa47ec8f10b55 0x1a3a47fc6090e96 0x231c130468f8c22 0x240e24884309203) (w 0x6b2482c6090e2d 0x241e34886130cd6 0x1d7246bc8d70cd9 0x10d42de4909915e)) (q (w 0x24360d687729217 0x243e246839908e5 0x167c342875f0e75 0x244e30686709223) (w 0x1d74309872d0b21 0x245e12b8284922b 0x246614781a90ee5 0x246e309875d0bad)))) (q (q (q (w 0x174a48ec55b0ba5 0x175a48fc41b079e 0x24862d588f191e2 0x1a12491c39b08e1) (w 0x17c446249259236 0x249e2eb8787118b 0x12ac2c684570a25 0x1e0425d831b095e)) (q (w 0x16c3bf87830af6 0x126424b848f110e 0x1dbc2f485eb0a96 0x221e11d81b088af) (w 0x2372494c00d0012 0x24ae32286090d0e 0x23ea496c7590ca1 0x1d74390892708ae))) (q (q (w 0x1bfc35686430c26 0x183c3a986470c16 0x175a493c26d0c96 0x23143c3892f85d2) (w 0xb041638266918b 0x125c3bb805b0456 0x17a42f582dd0932 0x1dbc006800b08ae)) (q (w 0x91c138445781ce 0x1e1c499c2e91263 0x1a4449388c508ae 0x190c309875d0e42) (w 0x1ab432286090d0e 0x1d4c323860b0dfe 0x24aa22bc64b0c1e 0x125c45c426b84d6)))))) (q (q (q (q (q (w 0x93c3bb877b114e 0x23ec16d82710ede 0xb6c13585ab0f0a 0x1a443ae875308ae) (w 0x190c32586130c1e 0x25400580090196 0x16a2135c77502b2 0x1ab422bc60b0e9a)) (q (w 0x141c0c487728e43 0x1d5c32748a78f02 0x2316305874c8c9f 0x1aa2453c8c3114d) (w 0x24ae34889278ebe 0x1df249ac3370819 0x234c2ea426b84d6 0x24de382864a91a7))) (q (q (w 0x24e62d580cb0ea6 0x16e249dc75b0e15 0x174a453c439114e 0x1d6c343493d91fa) (w 0x183c3a985aa927f 0x141c48649418c96 0x1aaa486c00d0012 0xcec26f4943927e)) (q (w 0x182434388de928b 0x2c00480cb0c8a 0x252630586fe928f 0x251a4a5c22d00b5) (w 0x17ec32880f302b2 0x9ac13480ad0c7a 0xc409880010ed6 0x9ae49f86448063)))) (q (q (q (w 0x2c00480cb04ce 0x23bc37d4645801a 0x24e24a3c5d30ca3 0x13da49cc00b0012) (w 0x56449c494d86a6 0x253e2bc85e69273 0x235c0d84951892e 0x1dcc3c0823b096a)) (q (w 0x16f42dc828f0a02 0x235e007800d0012 0x254e12b82f9057d 0xb1c4a982c90eed) (w 0x67427c495381ce 0x32c48d864292ab 0x1e1a4abc0090016 0x254e322895712a6))) (q (q (w 0x255e25a855509c1 0x137a4acc4b509c5 0x25762aa895b896a 0xc404f89530ee9) (w 0x95c15f495382b2 0xb1c14f877712bf 0x254c16d80e70c8a 0x564018809f0eea)) (q (w 0x3c00688e48063 0x6a41868266853f 0x2c004866b0d0a 0x23bc38441a9801a) (w 0x19be3a7866e91cb 0x19d24a9c5690ba5 0x1c544ac46758c22 0x32a4b0c8710c26))))) (q (q (q (q (w 0x184c321896382b2 0x2c00485d70eba 0x259e2f8878692cb 0xfdc257496592ca) (w 0x25ae123826492d3 0x1e0421784f30b45 0x134309875d12a6 0x6043b9862b0352)) (q (w 0x18fc145828f0bfe 0x1dd40568257050a 0xb8c17482eb0eee 0x2543b680010ed6) (w 0x259409a82db0efa 0x245c3ba400192ce 0x1e1c17182e90eee 0x42da82db0be2))) (q (q (w 0x1dd2000c09512ca 0x1de446b890d114e 0x2433886cd06d2 0x16e4217833b001e) (w 0x183432489628353 0x25400580090352 0x1dea000c0010efa 0x63be8001086a)) (q (w 0x24620d4c29f0f01 0xfbc2aa828511c6 0x174c16d82eb061a 0x95c3c385d7095e) (w 0x191416487770be2 0x184c3ae8775001a 0x191c30586ff0c86 0x32c324860d0ce2)))) (q (q (q (w 0x14b21b4c0090016 0x5641b444f38b42 0x192648d866a86d3 0x11fc3bf83ff08b9) (w 0xb1c2e684750ef6 0x190c30986eb0c8a 0x56400580090196 0x274018809506d2)) (q (w 0x12ba000c001013e 0x181c31840318b16 0x9b418d4369809a 0x449c87848c0f) (w 0x2c12388f88003 0xd0426f4631801a 0x38a3b5c4bb0cd7 0x18343b2476d829e))) (q (q (w 0xa7c2aa870f0baa 0x1b7a453c5030f02 0x1d3c37148d78ebe 0x175c46a841a91c7) (w 0x1d74497896691f3 0x91c13286850c26 0x2c1488775121b 0x24660008771001a)) (q (w 0x2436006800b1219 0x229c3b986490359 0xa1414382db0302 0x192604a800d0012) (w 0x1a14453c2e31235 0x91412b82650eee 0x16fc2f887870c92 0x1dd448c800d0016))))))) (q (q (q (q (q (q (w 0x110c3bd4649921a 0x43b88649121b 0x14d42c946498f0a 0x182433689289233) (w 0x1dcc12382650d0e 0x2c14882930eea 0x24342de4929801a 0x192400087711252)) (q (w 0x14040d446498f0a 0x24a621e85be921b 0x24e630986df0835 0x2596309875d0bb9) (w 0x12aa4b3c2e90ba9 0xbbc2eb496d88ea 0xb6c17c88fa92df 0x6043ba828b11f7))) (q (q (w 0x6b412282470eee 0x1a1c338826511be 0x184c304860d0eba 0x16a43a4874b0ea2) (w 0x254006800b0012 0x1dc414687730c92 0x192431887750002 0x1ddc47d8284835b)) (q (w 0x1a1c13288df048a 0x1d2c30986090eba 0x3400585ab0e92 0x19243188775012a) (w 0x1cd436641ad835a 0x1b3621b842e8ce3 0x223a47dc35109ed 0x10d441b488f890a)))) (q (q (q (w 0x6740e249719082 0x1b463ab86d092e7 0x133a2ecc2e30bb1 0xe2443e497591ea) (w 0x117422d80ed01e2 0x106a4bbc1cb039e 0x17dc44049798682 0x25ee16d82bc9103)) (q (w 0x1f324bec8ed0999 0x186c019497f8b4e 0x260e28284f69303 0x261612482c904c1) (w 0x12ba4c3c1590191 0xb2418b498982b2 0x1c524c6c1591317 0x21c131487390e6))) (q (q (w 0x54c173831a931f 0x264e2af85d29323 0x29c4cac24704e5 0x64c1a2899785ce) (w 0x18a433286c1009a 0x18a6106878900ba 0x18a42fd86b90661 0x16441d28361078e)) (q (w 0x1cc427084df0b1e 0x184c30586910e2a 0x1dbc2d387490e9a 0xa3c0d24629834e) (w 0x14428381c1038e 0x1cb24ccc06b00ce 0xd041fb858f10de 0x1ee421a87bd10df))))) (q (q (q (q (w 0x266626b89990f6a 0x1c54270815f0c51 0x1f342d387490c26 0x1c2c0b784cd1332) (w 0x266623f849c8c53 0x12dc29b854d0c51 0x27c13a46298f92 0x7ac0f3831c9337)) (q (w 0x267e04f841e933b 0x21ee019887b0cc5 0xc524d0c24704e9 0x25b42e749a383ce) (w 0x1324b6c2c7061e 0xe940ab8885910a 0x16442cb831d0aa2 0x269e22087b8934b))) (q (q (w 0xc42c783f70f6a 0xb944b689a50622 0x174123827102f6 0x1bfc35687890ede) (w 0x29c3a6860b0e62 0x1a444d0809f0f4a 0x132c2d387490c26 0xb9c09b496d8f7a)) (q (w 0x1340ab80a501d2 0x17e43158033000e 0x17dc2fd85ff0c36 0x65433186650cce) (w 0x163c0f382110aa2 0x1ed419783f70b2e 0x6040af81c10a0a 0x19c02e87bd12da)))) (q (q (q (w 0x5bc3c4876f00d6 0x196c26587c5034e 0x182c39887490c26 0x312074c5a70e9a) (w 0xcc043c08702aa 0x65433185f70c36 0x10dc0f382110f4a 0xfdc3dc85970b1e)) (q (w 0x70428287b5065e 0x19c02e818102be 0x5bc3c4876f00d6 0x17ee26587c5034e) (w 0x26822ffc1590639 0x1d2430986910bf6 0x192c3a6860b0e62 0x17ee2d387530c1e))) (q (q (w 0x186c01981550061 0x26c02686270bee 0x10dc2a885530f4a 0xcbc1fb87b90b1e) (w 0x132c3c4876f00ba 0x1d3430587310dfe 0xdfa018c1e70b4e 0x1b4033850506a6)) (q (w 0x19943ac85f883cf 0xc42cb45f9800e 0x17ec0f387b507ee 0x1d34305873101d2) (w 0x132c19687c50b4e 0x3a61fb89888063 0x1d3430586ff0f4a 0x141414687b50b5e)))))) (q (q (q (q (q (w 0x1eb40ce81c1037a 0xe401b85490062 0x5bc3e4806b00ce 0x1332018c6290f8a) (w 0x1c2c0f3c4b70a6e 0x1a52018c0310f92 0xba42fdc27111a6 0x186e38584cc8c1f)) (q (w 0x2602325c4350f71 0x1ed42fb8087065e 0x184c21f85f50c86 0x100434887b9000e) (w 0x1ef404f859f04ea 0x91c29b861b0c96 0x1eb43d2817302f6 0x71c0c0819d0526))) (q (q (w 0xc43e685030382 0x19c02e86290f8a 0x12dc3c4876f00d6 0xc639e816f0f92) (w 0xc42fac1790f51 0x17de0c484e28063 0x186e23a832d0825 0x14d4314c4750b9d)) (q (w 0x25b616e82728ccf 0xcbc26649a5813e 0x26ae2af84e09353 0x165a47fc8ff0061) (w 0xfdc2c749ad87ee 0x140c44187c4935f 0x19c0de81c70302 0x93c13949b180d6)))) (q (q (q (w 0x26d62a785d29367 0x9d404f864b0f79 0x1eb43d28181048e 0x1ea414782930382) (w 0x5bc035806702f2 0xc430486930b6e 0x1e92325c8ff0f9a 0x26c42fa49b782b2)) (q (w 0x1c5c47f87cd0c96 0x12dc0b780310c12 0x1c3426740318f92 0x20413345f58c16) (w 0x157c26f464b858e 0x1834345864a9363 0x1f2425b84cf0e1e 0x1c24267464b8062))) (q (q (w 0x184630886b29373 0x192a049c4090125 0x133a325c7c90a6e 0x56418b49bb91da) (w 0x175a4dfc2e3137b 0x12dc26749c185c6 0x152404985ce9387 0x2fc01c8037006a)) (q (w 0xb1c2e740938c96 0x133c29a82670c97 0x1d2c30486870e16 0x110c20487cd0b4e) (w 0x133a204c081096e 0x1d2c304870b0a6e 0x1ee2304c4b70b4e 0x1f2404987a50812))))) (q (q (q (q (w 0xa3c14340318062 0x102616d85d68127 0x11aa343c47f0825 0xa3c4b9470b88fe) (w 0x137a4e2c06b00ce 0xfdc25349c78a96 0x272e11d85909393 0x273629783290a59)) (q (w 0x172c4e682ab03b9 0xaae02880370bd2 0x1ec24e7c09f0839 0x235c3a449d18592) (w 0x27560ac84aa93a7 0x12aa4ebc17904c9 0x276636f86130df6 0x276e04f8159083a))) (q (q (w 0x8ec0d749dd8f4a 0x25264a4874c93bf 0x27860ac85ab0956 0x278e370875b0e79) (w 0x1cee309873b0b3d 0x279637387050d31 0xa8a49cc33b1271 0x63c27049e78592)) (q (w 0x2cc07149e9896a 0x184c3ae892e93d7 0x14aa438c87113db 0x1d3c38c49ef897e) (w 0x1a524f9c76313e3 0x27d63b186958e9e 0x27de174892f04e2 0x1384482c9050e79)))) (q (q (q (w 0x13824fcc1890b3e 0x10e41c149fb8312 0x1b403383530a02 0x27244a485a693fb) (w 0x21c643887cc9293 0x1332468c8d10099 0x95c0ee49ff8a6a 0xdc26185330b46)) (q (w 0x1d8c2e94a0180a2 0x174a501c7190c16 0x257c3d64a058aaa 0x5e4268495f8f62) (w 0x28260bc88bc940f 0x1b32505c32d0821 0x152c2f44a0d8166 0x9c427082db141f))) (q (q (w 0x1f22508c6910e2a 0x14d429b854b0556 0x284e2f885970b2a 0x1ccc3068701094d) (w 0xfdc11d8a13142b 0x2045054a138f6a 0x27f64fe8a129417 0xdf4155833b138d)) (q (w 0x14d429b832d0f92 0x19c0bc8a0909a2 0x1c5425a85f100da 0x183438786850c26) (w 0x95c15e42ab8d16 0xb242e587b10a3e 0x39c22e460d858e 0x149c16286eb0e1f)))))))) (q (q (q (q (q (q (q (w 0x1aa42d187b10c26 0xc74122859d0492 0x56414a860d04c2 0x22bc5084527817e) (w 0x18360c482470356 0x149c3d282910f5a 0x149e0d385f10476 0x1602457c24704c1)) (q (w 0x14c02885e50a4e 0x26143d845278f8a 0x8ec30687ad05f2 0xaac0bc85270bd2) (w 0x16e42de84b50a1a 0x27f43e281a70be2 0xaae21a848f0f82 0x1042293c04f016d))) (q (q (w 0x10bc18f860d811a 0x1ea4149828f0a4e 0x17c421a85bd0556 0xccc1be42ab806a) (w 0x1ed403680670696 0x1d3430586ff1392 0x1ee415587cd0b52 0x27243da843308ea)) (q (w 0x16a43a6860b0dfe 0x11d43dc82ab0f9a 0x153425d84de8557 0x182e205837c8a4f) (w 0x12824e3c17904c1 0x1ee4029804f08fe 0x284614880e293fb 0x284e03480670166)))) (q (q (q (w 0x15543e488910f89 0xaac4fe4a17936a 0x27f62aa893c8557 0x1d7c3964a198f8a) (w 0x163c50ec75d1437 0x13c06680b6943f 0x14c02789989443 0x1bea155c2ab0f72)) (q (w 0x182c06e499991ae 0x288e15785308c17 0x98a4eec44313b9 0xaec2394a258102) (w 0x1ee2513c39b10fe 0x182c3da4a2988fe 0x25243d280950676 0xffc4f0841d0836))) (q (q (w 0x11d4036806900ce 0x10b404a89949457 0x1a4436f8a2b0f7a 0xaac2d487490c26) (w 0x1c0a309c7ad05b6 0x28ae25886918e0a 0x12aa4fac9f504e5 0x11d44f04a2d8ca2)) (q (w 0x1bfc4ea4a2f8f4a 0x12c2518c74d0e9e 0x28d61fb8a3382b2 0x28de39a871b09bd) (w 0xd0451cc41b0dca 0x1ac44c587b09477 0x1c0c3d6870505f2 0x1ef40ac84a913ba))))) (q (q (q (q (w 0x1ed41fb82db086a 0x12a62f885eb087e 0xe1c2a58a010f91 0x116c2e989b50f5a) (w 0x1b8c3768767139e 0x1c0c3a7875b0e0a 0xfdc25386ff0dfa 0xffc25487d107fe)) (q (w 0x10fc21a87b50f7a 0x11d43d28a2f0f9a 0x25243e644a98556 0x12a422084430f6a) (w 0xd401c84750916 0x18ac02644a98f82 0x9cc450827093bb 0x28be13684e49403))) (q (q (w 0x1f2429b88ff1385 0x28f629b89c291ff 0x168a51fc34112b5 0x172c2f582d90552) (w 0x290601b80350be2 0x1654521c7350e65 0x106a523c765148b 0x287c4da4a498676)) (q (w 0x3fc15f4a1f8a9e 0xb8c3d687b104ae 0xb6c027803505d2 0xba4171895e9497) (w 0xd643e2495f85b6 0x1d3c38c895d149b 0x10ac19d85d70ec6 0x280c4ae4a4b9496)))) (q (q (q (w 0x257a528c555149f 0x1d9c22e85d701ce 0x1c0c3ad87050dda 0x285a381c3ff0dfa) (w 0xb8c3d687b104ae 0x285e2eb892f0ba6 0xc6c2d980e5136d 0x102c28387a90476)) (q (w 0x1a4033837d0706 0x27243da8a4900da 0x1aa422e80e712be 0x1d6c3af86e30dda) (w 0x1d8c3b0875d0e9e 0x11d41ff8703142e 0x17c43e885c70952 0x27cc2eb46e38f82))) (q (q (w 0x292c3de470392ba 0x171c2f887d10dc6 0x1cb2371c4a90556 0x1ea411d89ad1236) (w 0x16e428085030f6a 0x1ea4283838292bf 0x16441fb823b0f6a 0x1d9439a87330b1e)) (q (w 0x155438185d70676 0x1b4033895f0f8a 0x95c29082bc8e07 0xba417187ad0f62) (w 0x14d42a4870305b6 0x148601b80390b96 0x1acc35a87070955 0x1ea40ac823b063a)))))) (q (q (q (q (q (w 0x16f4148828f0f4a 0x1e9414987a88d67 0xc5c18a81590476 0x1d7c35485bd0e07) (w 0x1eb4174892f0eba 0x11d429082c70d66 0x1aba290c6e30952 0x1c0c2c786af9486)) (q (w 0xfdc29b85cb058e 0x15bc3da87c90a92 0xb6c01b80390a02 0x1c0425846b38a96) (w 0x1e9439981590e6a 0x14341fb82930b1e 0x1c3450447038f6a 0x272a3aec5070f52))) (q (q (w 0x1ea43ae874f0e62 0x16e42de87030a0e 0x130c52047038f8a 0x16042a587030a6a) (w 0x17ac2de85b90d66 0x1f4402880530bce 0xaac23a86e30a42 0x9642d145218952)) (q (w 0xe12371c3270d67 0xe1603680670666 0x1d1c36183470835 0x175c097804d0c56) (w 0x1bfc3b186df0956 0x1d343a4874f0ebe 0x24f42d3855d0ab6 0xffc4a4878900ba)))) (q (q (q (w 0x1ed426b88670f7a 0x168a315ca191292 0x184c13e86c38986 0x152c2a685ef0f92) (w 0x1d4439a871b09be 0xcec21684b50b52 0x1f3431587d10856 0x12a423a87c10a42)) (q (w 0x12a42158a4d0556 0x25430546138556 0x1b7c20d841d0676 0x1ed43a487a50ebe) (w 0xffc4a485a71462 0x14843e686130f7a 0x1b4034806708ea 0xe424584a90f82))) (q (q (w 0x179a254ca29006a 0x2dc21845218ade 0x3f2309c3590c17 0x18ae027803504ae) (w 0x1c0e027803501f9 0x1a6a38dc27f0b45 0x1d8c2eb469b8d6a 0x1d7621988668e9b)) (q (w 0x2302365c74f0d95 0x28dc3b248c182f2 0x191e3a7864692bf 0x1b9c38287670ba5) (w 0x28663a7870c936f 0x168a514c23b0bfd 0x5e42674a3184ae 0x165a386c74f0e1a))))) (q (q (q (q (w 0x290629a8a378476 0x22f2525c5f10bcd 0x9241304a4d82de 0x295616d85ee94a7) (w 0x2a431687290c81 0x278c20d4641809a 0x10fc41149e38b3e 0x23d41304a57908e)) (q (w 0x189e3ab862694b3 0xd042cf890509bd 0x296e08c8470920b 0x297625a84b71095) (w 0x282252fc1470861 0x17aa52cc17914b2 0x103a530c3010932 0x91c3fe4a63886a))) (q (q (w 0x9ac1314a658492 0x299e17d85e884d7 0x227a534c71d09bd 0xd84253489f8976) (w 0x1cf639e859e86c3 0x29ae12782dd04e1 0x4740ad813f0859 0x38c1ba842e94db)) (q (w 0x29b614880b314da 0x29be01e803f05b1 0x102538c3c70835 0x1c62539c489090e) (w 0x274c21048d391a6 0x1b7a53ac3410b4e 0x5644e78317124e 0xc1c02a83048dbf)))) (q (q (q (w 0x51c0a588b8860b 0x4644568040860f 0x22e6236846b040a 0x1522493c47f0b9a) (w 0xa8a53bc03d0076 0x138253cc24f05de 0xa0a38cc74f0e32 0xcc426a4a7b833a)) (q (w 0x1afe3ab86be94fb 0x185253fc5350b2d 0x1382540c04d0c4e 0x166420f4a83896a) (w 0x2a1e1ff882e950b 0x1c52544c3970655 0x286e2c787159436 0x137a545c3e506f9))) (q (q (w 0xcec5454a85950a 0x8d40c081bc9517 0x2a3e24785ee951b 0x17ba548c1d90581) (w 0x27c3ed4a938ade 0x8c22280e2952b 0x2a6608b8090952f 0x2a6e28384450b81)) (q (w 0x1ae254ec5371065 0x16744e746b98eb2 0x83c1068270953f 0x1aee3a386ba9543) (w 0x20ca279c4f30579 0x9d2551c4b50a2a 0x1082552c181012a 0x91c04f827513ca))))))) (q (q (q (q (q (q (w 0x1ccc39a8700954f 0x2aa611a81c68e67 0x188a555c3ff0835 0x98a311c0330df2) (w 0x12fc27f4aad8222 0x86c10c8270955f 0x2a161a08a849563 0x132559c1f903bd)) (q (w 0x76415e46278c4e 0x2ade0a282be956b 0x1a22391c75b0e45 0x1cd439346898e9e) (w 0x12fc2b8852a8e4f 0x28742ea4ab98732 0x2af612b8a7a9577 0x56a0f9c1f3047d))) (q (q (w 0x1ac11f415b80d2 0x78e0f188b6847f 0x90a0aec06902b9 0x1ac120424380d6) (w 0xfe603683f88483 0xfea1fec06d07f9 0x140c4e243fb80da 0x271621e8a12916f)) (q (w 0x5fa0f9c06b03e5 0x240104a1383ea 0x76004801c8043 0xcc200fc009003d) (w 0x5c1a34331801e 0xd1600b8344868f 0x6520c9c0150325 0x4c0544195802a)))) (q (q (q (w 0x2b600980ac8153 0x2aa044c00b0111 0xa4c54b40ab8026 0x2a6e1498a9a952f) (w 0x218a3b5c54d0ed5 0x4c4504863802a 0x17f62fe80069143 0x1a300c601000d)) (q (w 0x181400346038c06 0x18163108032800f 0xca30fc61f0065 0x18b402640338c4a) (w 0x136317804c8c43 0x45203fc63300fd 0x195c08a46258cb2 0x18b632e8136822b))) (q (q (w 0x4da317c65b026d 0x19840b641378cbe 0x7c634081f082db 0xec210ec6830439) (w 0x1b641d846338dae 0xf4636d83d08763 0x167a202c6dd0809 0x1cfc2cf46578e82)) (q (w 0x196e3a1859e8cb3 0x7c22cfc7450b3d 0x1cd41d841f18e6a 0x197638286e68763) (w 0x1fa32fc7050de1 0x1c14312407f8e0a 0xf4638283d08c4b 0x1a8a326c6b50c99))))) (q (q (q (q (w 0x1ad409b46618d6a 0x1a063af86ea826f 0x5b2317c75f0c5d 0x1d6c34f416d8ebe) (w 0x1a7e3ad86ec8d07 0x18ca08ac75b0229 0x1d6c39e46338eb6 0x19663a786588d47)) (q (w 0x19da331c7570cc5 0x1d6431b46778eae 0x18663a386188c6f 0x18fa31cc7470c71) (w 0x1d1c2fe463f8e8e 0x180639486008bfb 0x1882302c7290c09 0x1be430146218e52))) (q (q (w 0x13637c804c8c07 0x1a33fc6a70cfd 0x1a9c01940078d4e 0x8600880208067) (w 0x7a00ec0110039 0x17c010401f8022 0x7602f801c8043 0x7ca00fc05f003d)) (q (w 0x24ac18a41f3843e 0x93c16e818904e2 0x14ac0fc8532843f 0x1ad61cd832a8d4f) (w 0x104236bc2dd0629 0x29b446480e106e2 0xdc622085bf0166 0x16fa36cc249138d)))) (q (q (q (w 0x1b7621f86db8a02 0x13e427f83730a1d 0x1044091840c8dcf 0x1f7c04f88048dd7) (w 0x1bc63e680408ddb 0x13da014c0670051 0x52405e46f98982 0x127c02b849a8e0b)) (q (w 0x127e02a84a28937 0x5242c284ed085d 0x126c1f084a100aa 0xfdc00d836a8e53) (w 0x1cf625b84cc8e6b 0x3f239fc92f0ff9 0x15342894741828a 0x1d164e0873e8e87))) (q (q (w 0xfea3a3c4bb1355 0xf6419543fb87aa 0x1a9c0ee474f87ba 0x1641ec87578a66) (w 0x1d6e0a280fe8eb3 0xa8a3afc09f0841 0xfbc44248c985ba 0xc9c21749ab87ea)) (q (w 0xf541ee8382938f 0x125c24c805a87ab 0x2afe18f842e94db 0x9c2560c1d70a5d) (w 0xb2436c4ac3849e 0x16ac45387488db3 0x2b161ff841c914f 0x1b62496c92d10bd)))))) (q (q (q (q (q (w 0x20ea492c2e3124a 0x12d44184ac7896a 0xd1c00386c49593 0x1b62565c0170796) (w 0x2b36124859f0d1e 0x1d82567c5350b91 0x12e45654ad18d46 0x40c0794ad3896a)) (q (w 0x194a56ac12d00ee 0x3cc1258ad78bfa 0x107456981310d46 0x24b40794ad98836) (w 0x2b6e2d48846925b 0x211256ec2490d45 0x12d425b88430ade 0x20c42b7883295bf))) (q (q (w 0x87a570c4b5096e 0x1f0402d421f8476 0xa4422285bc8f83 0x117456c845a95c7) (w 0x1842574ad98d3e 0x14042dc4ae580ca 0x2032574c43f15cf 0xfdc1b54aeb85ba)) (q (w 0x2bbe31c861e95db 0x1aac578c23b0629 0x2bce36c82c9127e 0x16f257ac0f110f9) (w 0x18ea57bc4430522 0x1fe257cc0890c02 0x1b6257dc925114e 0x21543fd8afd918e)))) (q (q (q (w 0x18d40444aff95f6 0x22431c86529603 0x40c038812b01ea 0x98c15189bd062e) (w 0x2c1625d8a3a9607 0x26f4583c6110ed1 0x26644e44b098bae 0x2c36092848a9617)) (q (w 0x1a8437789770541 0x16ac49c8748961f 0x2c461fb88269273 0x2182589c23b0b29) (w 0x1ada58ac40301de 0x5d41304b178d7e 0x2c6e1f884a69633 0x10dc2064b1d88ee))) (q (q (w 0x2c8631386b6963f 0x2182591c2c904c5 0x10b2592c1870306 0x2ca621b8b278166) (w 0x24fc2688a0b04c9 0xa444064a0b9276 0x2cae2ff86d70fce 0x2212596c1791415)) (q (w 0x16e2597c7c30f36 0xfdc50f4b31886a 0x100c2fe4a1f8a6e 0x2cd64e4881e9667) (w 0xd5425080550345 0x2cde217842d06b2 0x1da259cc2dd15e5 0xc8452d46618cc2))))) (q (q (q (q (w 0x11fc20983bf0082 0x1d042384b3b840a 0x2cec0908041115a 0x17342e48205124e) (w 0x21b42e5492788fe 0x173445c85c89677 0x22431c89dc9173 0xb8c1648b02967b)) (q (w 0x1a0c3b186890492 0x2c0e3b486110ec2 0x145259fc6370111 0xfd42c7453d8a7a) (w 0x6c1b64b418a82 0xb240a983169687 0x2d1e4a18262968b 0x20f25a4c44515cd))) (q (q (w 0x19ec0e94b4b896e 0x10e4573467b81ea 0x2d3625f852c95cf 0x1eb43d289c50f79) (w 0x84410c81aa938b 0x2d3e25b88508423 0x2d4602f80630361 0x2d4e49f86ab1451)) (q (w 0x6aa4dcc73b1371 0x1d842eb4b558cda 0x2d6603b80ac96af 0x106a5adc4b91175) (w 0x10f45934b5d879e 0x100403b841c96bf 0x5c60b8887c96c3 0x2d8e3468937018d)))) (q (q (q (w 0x20043ed8b5f1059 0x2400080c696bf 0x110c3ee40c78016 0xfac2574b65886a) (w 0x2da62af884c96cf 0x2dae03784010839 0x1dd2577caef0111 0x1c404446318c62)) (q (w 0x2dbe22185bc96db 0xdaa5b8c6050de9 0x6ba5b9c3eb067a 0x155441841af841e) (w 0x2cc59b828896eb 0x2dde00e836a966f 0x16ac3a5893f13ad 0x924167898e93af))) (q (q (w 0x2de61b587b2931f 0x2ab612482cf1559 0x5c0088aed0f25 0x2dee34186aa95db) (w 0xd9a5bec1170825 0x45c0464b7f879e 0x4400a89de9703 0x2e160cf84fe9707)) (q (w 0x12aa5c3c3ab094d 0x11c21d3c4af074e 0x2e042384b89828a 0x2e36076845c9717) (w 0x2e3e1f985390b1d 0xfdc4e4810d095d 0x2e461ee84a0821b 0x18445c9c2e31319))))))))) (q (q (q (q (q (q (q (q (w 0x11e45c64b958ed2 0x2e5e1fa84a6971b 0x11aa31cc6390111 0x2e544e04b899712) (w 0x2e6e23a89c89733 0x13ea5cec4b50cb1 0x2e7e32c84b31492 0x1bea5d0c2c915e1)) (q (w 0x2543b64ba38d02 0x1db61ff841d095e 0x2842433c43910cd 0x1b6a508c0b3087a) (w 0x10f407146db888a 0x1b041a24ba58166 0x2ea648d86a8974f 0x1a8a581c4511605))) (q (q (w 0x1fd43f884b507fe 0x1ea414886db06e2 0x98c0b38af886e3 0x3c407682a113ee) (w 0xb2417186830546 0xc1c5c84bab8492 0x2ca459b80b3085e 0x1fb41fb876d0fe2)) (q (w 0x1fa414883710052 0x110c58187f31756 0x1a443088b930fa6 0x1d9c3b4868911c6) (w 0x9242eb87630ec2 0x2bec171878d0ee6 0xdc649287ef124a 0x1084372867115d9)))) (q (q (q (w 0x2bb603289aa8edb 0x15a419f895f12a5 0x257e1fb87ec92a7 0x103a57dc47f081d) (w 0x10cc2064b03886e 0x55c08884aa966f 0x72407382a49723 0xfd41d6858e9757)) (q (w 0x2eb63088706875b 0x10325d7c1590111 0x21241968bb188fe 0x16641ff844309a2) (w 0x187a5d9c41d106e 0x2545d94bb58c32 0xb6c5d282891082 0x60440687e7029e))) (q (q (w 0xc7459583150032 0x6c40d586d70bfe 0x225c48988d70d56 0x1b643458685127e) (w 0x1fec11d82c902f2 0x2e961a083669657 0x2bfe1b88b2b15fd 0x2cae2368b810825)) (q (w 0x13825d9c3210819 0xc6a0c1c4bd0306 0x166420d4bb782b2 0x2eee1a08bb989be) (w 0x7a5dec4bb0d45 0x4c20f401f8c2a 0x25744184615802e 0x2d460bc8b50977f))))) (q (q (q (q (w 0x2f0603280630b29 0x195a5e1ca430b1d 0x23944da4bc5912e 0x212a5e3c1e711cb) (w 0x2f262e989b50aaa 0x2eea51ec1791479 0x14aa5e5c9f111c6 0x225c51e4bcd864a)) (q (w 0x81416c4bcf8d16 0x2f4e11b831497a3 0x2f5607880ed0111 0x192446e8b630ee1) (w 0x74a5b1c00b0012 0x98a0f2c16103ca 0x2f5e2d588a39146 0x1d5a5ecc337166d))) (q (q (w 0x12ec44147578b42 0x2f6e01183809107 0x2f76041824d04c5 0x2f7e0ce828f0385) (w 0x2f86139821704e9 0x17ba5f1c141016d 0x1a8a5f2c4970af2 0x19625f3c4b90496)) (q (w 0x13325f4c4b90496 0xe8c1984beb978a 0x2fbe17c82bc97db 0x133c5f8c59b04c1) (w 0x2f84173862697e7 0x2f1451e4bf584e6 0x24ec3974bc5896e 0x7425fcc9cb17ef)))) (q (q (q (w 0x16a25fdc21302ce 0x2ffe2c78bfd91d6 0x300615f81f70589 0x11c2601c6a30d25) (w 0xefc0204c0581f2 0x17342e482d505ae 0x1722603c92708fe 0xb5c5398041077e)) (q (w 0xd0c4304c0985aa 0x270e0bd89c29817 0xc5a606c13f02b5 0xf642384c0f975a) (w 0x304e28385be9823 0x25e260ac56f0bd1 0x4ec0ad4c179616 0x1b5a09dc0e501c2))) (q (q (w 0x6240d546d78476 0x306e11d81aa9833 0xa4c2de4c1d9226 0x12ba610c43d183f) (w 0x12e44404c238d22 0x1c863908316984b 0xb02613c8fd0e89 0x26ea614c14b028a)) (q (w 0xffc42e4c2b82f2 0x30be1748270985b 0x982618c1db0a59 0x98a619c17b05a2) (w 0x12c261ac5cd058e 0x2ac42c84c3787ee 0xabc0ee4c39846e 0x30f60b985fc9877)))))) (q (q (q (q (q (w 0xc5a325c5350c95 0x165261fc15705a6 0xc52558c2371562 0x176a620c31b0216) (w 0xb845a24c438ab6 0x311625985a2968b 0x2172623c0a70839 0x39c15f4c49896e)) (q (w 0x312e2eb845d05b6 0x3136178809b04e5 0x13fa627c5650c4d 0x153c45a4c518342) (w 0x315628185be98a7 0x25e24c5c2dd1315 0x5d40b84c5793a6 0x5d6118830a82e3))) (q (q (w 0x1c825dacbb50039 0x30da62cc2d302ae 0x30de16982630222 0x98262dc0a50839) (w 0x268c1304c5d82e6 0xb4458c49a385a2 0x317e1fb85949633 0x163418e4c618476)) (q (w 0x3196106831498c7 0x98243dc87b0325 0x31920b4c16902be 0x19940c94217842e) (w 0x319e17c85ee98cb 0x17ba634c223047d 0x14aa635c5750926 0x31be2358c6d87c2)))) (q (q (q (w 0x26f25efc50317bd 0x157c2ea4c71858e 0x31d605a828a98e7 0x31de164824914b1) (w 0x4de07782e1026d 0x99a63cc3411555 0x2e263dc2d102f6 0x15cc61840b98282)) (q (w 0x27c0624c31897e 0x5cc125826498fb 0x320604e841c98ff 0x8460c3821109c1) (w 0x13fa641c2ed0bb5 0x2402642c4bf0ade 0x7d40ee4901848e 0x321e08c80fc83eb))) (q (q (w 0x23261dc1f71875 0x322620684130882 0x23b40f34c8b866e 0x3236090808c91db) (w 0x21cc3b54c8f8826 0x49408d82c09923 0x8e41d588849927 0x165c1b38997021a)) (q (w 0x290c33888770d22 0x1d243a985530aa2 0xfdc3e48bff0ea2 0x1bc429989490b56) (w 0x173c2f885df0a6a 0xac415d87ad0b9a 0x1ef423887030c56 0xd341ac87b5093a))))) (q (q (q (q (w 0x1dbc02980390b42 0x1740278037006a 0xc9419d82ab0f12 0x11c415584728de3) (w 0x173c163831c8557 0x2212381c5350b12 0x16dc0de4c958472 0x16de03580670382)) (q (w 0x13844f88731135d 0x325e29a84b50a96 0xdc01a82f905b1 0x140c02885e9034a) (w 0x325c25485b10b9a 0x140c3e285070f6a 0x30442364c978302 0x32662638bf09823))) (q (q (w 0x326e007800d09a9 0x13ea64ec149016d 0x66c27c4c9f869a 0x1a245f884d09943) (w 0x41c4964bf19432 0x41e230845b0266 0x24b61e081250081 0x1d9a651c4350819)) (q (w 0x235c5dc4ca58cbe 0xf3c1a34bb9917e 0x1caa653c5d30836 0x2dec150472b86d2) (w 0x32ae29b85129953 0x1b62656c28f0b75 0x255a4bac17912ea 0x32be2d487511136)))) (q (q (q (w 0x32c6268859b04c9 0x2472659c0bd01c5 0x13c659491d91de 0x372659c06900ce) (w 0x5bc04081c1154a 0x1a4033890104c6 0x1d2c49f824700d6 0x2a962d4874910ee)) (q (w 0x32d61ff8ad10bad 0x28b265bc5f10fa1 0xc8c2064a2d82b2 0x32ee19184129973) (w 0x315e1ff8c570b4d 0x104c20684c30061 0x229426840318952 0x6dc14248a58b4e))) (q (q (w 0xc8c0184cbd8516 0x173c16383148063 0xc5265fc5350b12 0x318c2574cc183d2) (w 0x1ee2661c15918c7 0xcec55340318062 0x16dc27b87ad0302 0x2a9e0188503116e)) (q (w 0x14ca662c23b0639 0xe6c2354cc783ba 0x332e17488949993 0x1752443c01b110d) (w 0x247a666c2eb0ad6 0x325248fc8d711de 0x4d420e4c95846e 0x277a668c5d7199f))))))) (q (q (q (q (q (q (w 0x91c1314cd38036 0x335e0188a3099ab 0x336644a89e50ebd 0x33643de808d14c5) (w 0x91c19d82930f4a 0x10fc28383830b7e 0xba40368067006a 0x6f266cc4a90f5a)) (q (w 0x5fc66dc503034a 0xc7c2178a210b7e 0xdc651843514c6 0x12a4035806700a2) (w 0x337637d84ae9443 0x246e17481591236 0x1e9422182931965 0x1ed41fb8a211236))) (q (q (w 0x21c43dc87ad19b2 0x24bc3d648718f5a 0x288655d89ca9237 0xb445764abb8a9e) (w 0xc5451b81531967 0x157465f8c410636 0xba43c4876f0476 0x18443b28a430952)) (q (w 0x21c43d4891b0ed2 0x14d4510491b8f5a 0xba418a82c70b9e 0x8ec48d84a90f5a) (w 0x1aa2438c8710f52 0x1eb4174887112ca 0x234c27048719236 0x246e17484b50312)))) (q (q (q (w 0x1ec24b2c5431301 0x272a510c25715fe 0x2bc266cc5cf0a6a 0x290c2548cd9058e) (w 0x17543b486110eca 0x22dc47987cc95e3 0x2bc64388af10f52 0x184466b8b930f61)) (q (w 0x105c4e285d50ed2 0x23cc3e6887104d2 0xcb450387a8938b 0x10fc1c2837d0a0e) (w 0x12d403680670f72 0x137c19d87b50f8a 0x286447189f11776 0x27143de85db0ec6))) (q (q (w 0x1f1425a88f30f9a 0xc42d1406d95e2 0x1ec466b8870870b 0x175a036c06d05c6) (w 0xfac5bf48f385da 0x1d244778a16938b 0x12c2503c7cd0b4e 0x1b21d4c3af0752)) (q (w 0x28841c2406d8aaa 0x281c03687c5116e 0x26b2036c5d110e2 0x290c0d88b430996) (w 0x1bfc380866f0d96 0x56411d83f7095e 0x91c44a48718036 0x241e4838274916f))))) (q (q (q (q (w 0x1d2c25a893b0999 0xfbc2ad8bfe940f 0x28862f885b8942f 0x1b82578c43f0a02) (w 0x1cac2b64b7f8d46 0x1cae3c4805d0adb 0x335e25c815f099d 0x33662d78c230ea5)) (q (w 0x1ef266fc3f702b2 0x13dc21181b3154e 0x15242b785e709f2 0x17c42dc85bb0b92) (w 0x1f4401880370072 0x1ea428184a900da 0x6ce66f87cd10e2 0x104a211c43f1441))) (q (q (w 0xd41998aa7811a 0x6cc3da84a9017e 0xb1c66141b38f72 0x1a4425485350b9e) (w 0x169c3aa86110ea6 0x64c05080869987 0x198c44086270066 0x83419886b70d7a)) (q (w 0x335c0bd83f707de 0x22f4266858f0b22 0x2a0c5a08cc31412 0x12d43c4805d0ede) (w 0x24dc3a8889b1486 0x6cc3e285a70ea6 0x2fc01a8aa69987 0x12d4266832d0952)))) (q (q (q (w 0x33863dc81b30f8a 0x330c67081590e05 0x169c3aa86110952 0x16f464b81bc8e07) (w 0x325e03580670b76 0x330e0d980510349 0x16dc3dc808d081d 0xa3c66145b7806a)) (q (w 0x1ea40b78c970b6e 0x1b43e88a09117a 0x14d40d987c5017e 0x1c0c3e685f10b92) (w 0x16de03687d10952 0x1b43e885f112fd 0x1c0e2db88970ea2 0x298c3de8c0b0ebd))) (q (q (w 0xb9c13180810f72 0x325c14787ad048e 0x1743b7816f02e6 0x1f1403687d10f12) (w 0x1c0c38488d70366 0x16dc389868f17ba 0x98412285a28367 0x6cc3d4497f8062)) (q (w 0x83c347897f02f2 0x17341638317063a 0x18440ac84a90b92 0x1d442d387cd0e26) (w 0x6ce38185b7112e 0x305416c82a91121 0x12a42e68037006a 0x104a107c06d0fa2)))))) (q (q (q (q (q (w 0xa343d68247144a 0x13340b7832d038e 0x1f1428484b5117a 0x1d2c49d893f041e) (w 0x1ac03387b90b5e 0x14d41af81b30f4a 0xdc01c85c90a92 0x12a43e685cd058e)) (q (w 0x24ec49f8bf2841f 0x16de0bc85af0e96 0x83c3d48bfd146d 0x12a41fb85c90a6a) (w 0xb744d9420f8f9a 0x19c4d380e48e07 0x25fe0d987a500d2 0x16a43a5893f1869))) (q (q (w 0x269e04087ad048e 0xd42e68a3105b1 0x269c2548031006e 0x30d24bfc4a912fe) (w 0x103a4d3c4a90102 0x24fc4d387b90882 0x1eb412385a90e96 0x6cc3d2897f051a)) (q (w 0xb1c2db497f8952 0x12a42e485cd0a6a 0x83c3da897f0f52 0x254474420f8f9a) (w 0x13fc37885ee8b6f 0x12d43e2856f1122 0xc4206832d099a 0xe42a485350952)))) (q (q (q (w 0x173c01b806d0fa2 0xc8429946f18952 0x178420685a3056a 0x173c2a480310de2) (w 0x1b43e880390952 0x1caa107c037041e 0xcb426689c5096a 0x265c1fb858f0826)) (q (w 0x110406c87bd0f6a 0x12a40d987a5086e 0x290c3a5893b00da 0x1d2443b87510ce2) (w 0x2bb42cb46f18a22 0xb9c16882d3061a 0x6040db8931154a 0x152461c86f1041e))) (q (q (w 0x1dbc01c85cf0a6a 0x6cc3d28789006e 0x290c3a5893b0952 0x169c3a488770ea2) (w 0x9a414b82470f9a 0xcf4540801c836f 0x1bc4265836706da 0x1ed44cb83f71562)) (q (w 0x23fc21b84410f7a 0xb1c4808a25081e 0x1e943c4805d036e 0x24fc49d84a90366) (w 0x1d443388a430e96 0x1f342d3874910ee 0x9a414b81a7048e 0x83e4a2837c836f))))) (q (q (q (q (w 0x1ee20dbc1b70f71 0x1ef456287c115f6 0x25406680b301aa 0x8ec0d581810516) (w 0x95c17c87a902f2 0x14c0db87ad051a 0x6cc3d28051009e 0x1d2446b87511226)) (q (w 0x1f3403687d10b4e 0xa3436c87a8819b 0x290206ac1b30f4a 0xb344c885cf1356) (w 0x8ec0c282c70596 0x1e2402e876f0dae 0x1d5430887511486 0x135c0ca41b78f5a))) (q (q (w 0x110431a85090cc6 0x6cc3d287b90112 0x704040806f01ba 0x5cc131821702ae) (w 0x2614164898b02de 0x60404a81b70f52 0x93c16e827104e6 0x3343d880d50f5a)) (q (w 0x1e94035806900ce 0x1d2c49f84a90366 0x1d54308874910ee 0x6f2066c7cd0b4e) (w 0x1ac033803702fe 0x29fc2e740d5819a 0xb1c169830d1356 0x36c0408c7b04c6)))) (q (q (q (w 0x1dbc1238275012a 0x1e24034806700ba 0x24fc25481b30f4a 0x21dc3a88a430e96) (w 0x1f3406685a70e92 0xb9c17280d50302 0x21dc06a81811262 0x1763e685a70e92)) (q (w 0x15bc27f84270179 0x2043e280db01ca 0x9943e481810312 0x91c0bc8a3d0356) (w 0xc40348067009e 0x24fc49d81b30f4a 0x169c3a889130e96 0x8ec3e68269019a))) (q (q (w 0x1b43e8805d0f52 0x95c4e8826280bb 0xc404085a3048a 0x1eb42d3874b127e) (w 0xaaa06ac7cd00ba 0x1f042d1862b0736 0x2cc47f87bd158a 0x35406d80e5012a)) (q (w 0x19c028804f00a6 0x6cc3d2803100d2 0x1d2446b874b1276 0x1eb406687cd0b4e) (w 0x1b465b403180ba 0x95c16c85cd0062 0x13e2548037006a 0x1441498cdb038d)))))))) (q (q (q (q (q (q (q (w 0x6cc3d2806b00ce 0x30542a440518062 0x1443d48a590f8a 0xe416c82a902fe) (w 0x13c1228037006a 0x173416385c90a6a 0x12a403687d10be2 0xc943ab40318062)) (q (w 0xc60188384806b 0xde12b82f90505 0x252a01cc651094d 0x674426404f8062) (w 0xc402d40518ff2 0xafc05c828a80a7 0x19e47d805280bb 0x2fba034c13116b1))) (q (q (w 0x12ec4d8406b84ae 0x3361f0875880db 0x2cba06ac4b71955 0x153458240db8f02) (w 0x6de00a8b248367 0x302a14bc5d106e1 0xffc56c42ab802e 0x15f402c857e85b3)) (q (w 0xc408b804086e3 0x109e29f89c2870b 0x22c2254c22f00a5 0x8c42c0453f828e) (w 0x15fe2bb85e88afb 0x18ae24b85750bcd 0x3822bfc2ff0afd 0x56c0ae811d0046)))) (q (q (q (w 0x1cae0cc82828de3 0xfe23abc14f152d 0x13321d9c3d30766 0x46c07e43d3896a) (w 0x1faa3acc47308d6 0x238c20d476f82f2 0x1e962af891a8f13 0x2bb23d4c1c90a29)) (q (w 0x292427b47ad82a6 0x1ed60c08a828f63 0x112a3dcc1c9040d 0xcbc1b3444b8046) (w 0x50c23643f387e6 0x1f161a7842a8f7b 0x3f23dec14b0f79 0x15ec2f747c98282))) (q (q (w 0x226c3b28a048f9b 0x18de31b863c8fa3 0x11c247dc2dd1401 0x234c4ab48ff88fa) (w 0x682480c55511a7 0x251627d86f9045e 0xc34130494b8b42 0x19d434782710356)) (q (w 0x1344384871310ee 0xc360c484b502f2 0xfae19f83eb06d5 0x202a4bfc14b156d) (w 0x46c3e449a78b4e 0x11cc474846b1357 0x13e24d9c3db1363 0xc414384fb0a7e))))) (q (q (q (q (w 0x270e21d80b68a7f 0x14b24e2c42b0862 0x29b24e8c03110da 0x125402d4a258062) (w 0x5fa02dc0310926 0x10dc2084a418402 0x120423e80409493 0xa344f5447d8062)) (q (w 0xd461a884fc93d7 0x21b2446c0311119 0xc4445486d8062 0x10601880409117) (w 0x9a458c0311161 0xc401240278062 0x223e018888e804b 0x249a52cc03114e5))) (q (q (w 0xc445c49278062 0x29b60188b3a9173 0x301a539c0311811 0xc44964a7f8062) (w 0x7be0f78cc08063 0x26d2496c34113c5 0x2a062d5874911de 0x221254bc2d514b1)) (q (w 0xb540204aa58712 0x17a255bc2d71563 0x12ec42e4ad98af6 0x231e4638984960b) (w 0x2eda592cb07125d 0x14dc41e4b2f8476 0x157c50187469677 0x280e17f87cc8e8f)))) (q (q (q (w 0x141c21f828f0b7d 0x2ad616a8ab496b3 0x9825dbc4350855 0x1025f7c3151286) (w 0x11b423580f90726 0x4841df8040980f 0xa1a604ca631946 0x159c6274c0b833a)) (q (w 0x251e4a384ac8acf 0x30d62bc857b00a5 0x7140e181fb047d 0x1ea63d482bc989f) (w 0x126405a84f50861 0x15cc2b8805289eb 0xcac3a7839c98f7 0x325e1ac84fe8e9f))) (q (q (w 0x1d2a655c8cf0c3d 0xa406e4cb79416 0xc0463a4cc1851a 0x330e2608c9698eb) (w 0x30d266dcc75186a 0x2bc1444ce1816a 0x15e41a840af8602 0x215a671c50506a3)) (q (w 0x1032672c505069a 0xa22067c413019e 0x33a65128ce78332 0x33ae0598b29051a) (w 0x33b620886eb0119 0xbfc677c30100a5 0x1f1621987c499e3 0x336a679c2d30639)))))) (q (q (q (q (q (w 0x168464b4cdb833e 0x77a66dc19f19b6 0x95c162897f03ee 0x14dc5fc497f828a) (w 0x130427f4cf5947a 0x33e6512875c99ef 0x6821bfc32106fd 0x3b457a4cfb845a)) (q (w 0x2ff65fe89ac95eb 0xbca3d6c7ad0635 0x5645da4cfd8d4a 0x2c40294bb582ae) (w 0x33fe215842d06b6 0x2f5a680c23b17f9 0x11c2681c4130102 0x21cc5414d058642))) (q (q (w 0x341e0a080bc90e7 0x173a684c86304e1 0x2adc2e742ad855a 0x34360f3883c9a17) (w 0x11c2687c5f30b91 0x2cba156c321055a 0x212c3f089b5160e 0xc32688c84f0fea)) (q (w 0x2da4428430d848e 0x11be249846e96d3 0xdbe1bb836f0855 0x344e41984bb1061) (w 0x345640b898d0fc1 0x24268bc4bb09c1 0x346607080e3023a 0x14b268dc11701f9)))) (q (q (q (w 0x1fba68ec2310452 0x20cc40088310f4a 0x347e57f88108f4b 0x3142690c2b70b45) (w 0x23b440d4c518a06 0x12340294d239032 0x173c6438d049a4b 0xc0a156c2ad0f7a)) (q (w 0x237c3bb4d2780b2 0x279e12489e691bf 0xa8a063c0c70ee1 0x205a694c81b0492) (w 0xff41f14d2b8aaa 0x10ac21e8be29a5b 0xc842354d2f8862 0x27ce4f98c729a63))) (q (q (w 0x20742d482491145 0x46c0a180fc9147 0x1d442d388349a67 0x33c43594d35912e) (w 0x9f42d14d378926 0x52c02c84a3085e 0x34dc0a58309060a 0xce41bb8d3308e6)) (q (w 0xef4190831f0646 0xc84239427d855a 0x34cc23943058286 0x12cc27f8a5c9a67) (w 0xab423f827c9a6f 0x34e63e4847284fb 0x14a69dc19d09fd 0x8c42f34d3d87c2))))) (q (q (q (q (w 0x204c04f87d69a7f 0x20dc63988309a83 0x8c427f4c739066 0x52c246804f00a6) (w 0x351657f881c9a87 0x16126a3c39b1a65 0x3526231852b07c2 0xc126a5c48f0855)) (q (w 0x76429843058296 0x348669084729a9b 0x353e17d849300a5 0x34d669a81e71065) (w 0x52c69e4d51865a 0x216c15c84731a7b 0xc8c19085311a3a 0xab423f8d509aa7))) (q (q (w 0x81a6a9c27d1aa6 0x3482111c2290446 0x5f41114d219a9e 0x223c51882d50616) (w 0xef419c85071a42 0xc8c1908d53055a 0xab423f827d060a 0x15542a7884a84fb)) (q (w 0xc1627585a2855b 0x346a275c2e31031 0xbbc4004145828a 0x11ac0a2847085df) (w 0x354e17487fc9a43 0x35562bd819b09fd 0x2b026abc0550b09 0x25bc4034ac18aee)))) (q (q (q (w 0x14c26acc555102e 0x20026adc52b0456 0x25e440f4d5d85ba 0x201a6afc831105a) (w 0x201a5d2c7ff174a 0x17da6b0c7ff12f2 0xfdc5d24d638682 0x200a5d2c7ff1006)) (q (w 0x1ffc40388091922 0xa8c10a81d29acb 0x33143fa41d3854a 0x1f6c51487ee842b) (w 0x16540f4858e854b 0x20ec4e787e083d3 0x1bc19f88629acf 0x31b61cc8c6c9ad3))) (q (q (w 0x103a637c39918dd 0x35642e94d6b8116 0x35b60a084309ab3 0x20726b7c2e3102d) (w 0xa5c40c4aeb95d6 0x13ac2af8d6e9ae3 0xb8c4074d738bae 0x35de0c48a6a9aeb)) (q (w 0x35e62388b8901f9 0x1fd26bdc2dd100d 0x87c3fb4d7d8db2 0x34826bfc8091096) (w 0x34842074d818642 0x127e02c849e9b07 0x35c43f5854f19e9 0x356c2c24d8595fe))))))) (q (q (q (q (q (q (w 0xba44054d878a56 0x331666287f69b13 0x201a6c5cd611005 0x91c5e24d8d85d2) (w 0x3646476884a9b1f 0x34464278d8d1a21 0xc363fd830d1019 0x364e1238a3d0fd1)) (q (w 0x36561ee83e109fd 0x24564da854f1229 0x365e42f84011175 0x20226ccc2e91011) (w 0x1e941864d9b8a6e 0x3446070830d9a22 0x14a6ceca470ba5 0x31be5c48c6f1ab6))) (q (q (w 0x36526cfc92f1011 0x26d46cf4da18342 0x2144472873c9b47 0x36966aa850e91cb) (w 0x2ac62e783351561 0x2396428853711c9 0x13fa6d3c1790fdd 0x174a6d4c2270456)) (q (w 0x266c3ed4d739ae6 0x157c6cf499b9002 0xf842c14dab8ba6 0x168c1588c869b5b) (w 0xac62e784711712 0x11fc6d7c3210646 0x36ce0ec888e9b63 0x361c19c85051a3d)))) (q (q (q (w 0x14c24a8db11b66 0xef443f8c6d1ab6 0x31b61918daf08c6 0x3542454c2d51151) (w 0x14a636cdb118da 0x3546249849515b2 0x24438285b31a21 0xb5460082570b96)) (q (w 0x34466c28d448e0b 0x141c2808d490e0a 0xc8c19c837706f2 0x223c242847f093e) (w 0x11941de827d065a 0x1c02382cc6d1b5e 0x29161fb823b148a 0x35163f78cf51065))) (q (q (w 0x152c43f83390a0e 0x17c42e585e903ee 0x9f4382888f08fe 0x1c166368daf077a) (w 0x36c46d783bd0671 0x3444454888e9a93 0x140419180531b0e 0x12342488d490a0e)) (q (w 0x118c13e8705091e 0x1c166368daf08ca 0xce2636c1f70a61 0x6244004d498a02) (w 0xfdc40f4db38fde 0x36de1718aea9b6b 0x1f6a6dccd4d1a69 0x37441a8dbb93c2))))) (q (q (q (q (w 0x1f2407e81390122 0xc8c23a832d1b72 0x121419c837906ee 0xef43828473111e) (w 0x2466d883211b5e 0x341c2d980e30619 0x3ec51885cb02b6 0xc8c19682d51a9a)) (q (w 0x1214447837906ee 0xdbc283832108e6 0x36bc1de83390122 0x344209cc7051b62) (w 0x4e407e80571b0e 0xc8423984850646 0x36bc1de83390a0e 0x222404887051b62))) (q (q (w 0x4e6382827d0122 0x9f602980fb08e5 0x4e4048847f1a91 0x14a048cdaf077a) (w 0xc94218430d872a 0xdde23e8c8886df 0xde615b839508e5 0x2152382c39510d1)) (q (w 0xab42ea48899b12 0x174c2aa8d8c9a0f 0xfdc5e14d878bae 0x6be0c381ae9787) (w 0x28be1a08a2f1509 0x10b25bbc61916ed 0x10121b9c43106e6 0x1c9c3b24405800e)))) (q (q (q (w 0x36be6da858e9b13 0x25b4098807710c5 0x163a6d8c24f13ce 0x11045c04db99622) (w 0x27fc09c4dbd8826 0x223c6034139865a 0x5c00a84e293ff 0x37061d784cc9b7f)) (q (w 0x61e0c3856b1505 0xf4a2b5c4c30d69 0x5641d484b1074a 0x1d4c348874b1276) (w 0x1ad61e384de8753 0x370e03080630635 0x137a603c47d180d 0x175a6e2c5690686))) (q (q (w 0x169c3a488ef1ade 0x6660cc80529b8f 0xdaa3afc3410ebd 0x19402f87bb0682) (w 0x11b407389e69b93 0x373621b8b809b97 0xc526e7c2491025 0x16841614dd18592)) (q (w 0x374e16a81d91a9a 0x3756447846308ca 0x375e351869304e1 0x1cea6ecc1d50579) (w 0x8a415f4ddb8492 0x134447a88ae857f 0x377603a808891eb 0x301a590cb210661)))))) (q (q (q (q (q (w 0xab449e4c078d4e 0x37862f985cc9bbf 0x29b26f1c72301a9 0x17cc44784850402) (w 0x17644b387fc8403 0x17cc2428a6c9bcb 0x32be0c08cae9bcf 0x2dd465785d9102d)) (q (w 0x32be01181bd11fa 0x1d244778b751bc9 0x7f4657828d0b52 0x223c1008de705aa) (w 0x7f6284850b08fe 0x12d42aa8139041d 0x26ea100c58f07ca 0x231c40b420f896a))) (q (q (w 0x3782107c16f041e 0x23bc6f24caf83fa 0x155414685a90e92 0x17cc0fe85c89bcb) (w 0x255c6f28a8c83fb 0x1d44521889b0b22 0x83c2d385550046 0x22346e385090a16)) (q (w 0x7f665781fd0a6a 0x28644f88a430401 0x1732100c7630eca 0x17cc2e5886d090a) (w 0x2adc24185c8841f 0x64c0f288ae951b 0x84c30186690cfa 0x34a4150807d02ce)))) (q (q (q (w 0x27c432c868312ae 0x17643b187610d12 0x1e1440d82e30492 0x7962aa84b50f3e) (w 0x17cc0f2888d1519 0x7f4426820f058e 0x7f628581a70a22 0x377a107c2eb15d9)) (q (w 0x1104206466983fa 0x8c1008992995f 0x213415685090a16 0x19a40fe88510a6e) (w 0x7f4220883483fb 0x6920fec5090cd2 0x29340de4201844e 0x1d8c0c082351432))) (q (q (w 0x14dc5e48747122a 0x120c55b85ca8cd3 0x371e643846c949b 0x27f4687847f1061) (w 0x223c2a38dde9a1f 0xcc35e83309bcb 0xf4c5e083ad02f6 0x24ec521829f117a)) (q (w 0x169c2aa874b0ea2 0x343c29a886d0202 0x34126f3c50906be 0x37a6207840d1702) (w 0x36a6f3cde71bbd 0x128c0948aed170e 0x104c5c0846d1822 0x4e4266817b166e))))) (q (q (q (q (w 0x24ec3c0879b1376 0x16a43a986910e96 0x32044684b87942e 0x4846f048d1994e) (w 0x234441d8433081e 0x1f0c2ae8b870b32 0x21b408088d70f36 0x23bc29a8a171062)) (q (w 0x37943f085a90e92 0x343c284835f03fa 0x1d2447785d31bce 0x26d442541fd8b52) (w 0x16a43a488ef03fa 0xb240f241fd9bce 0x2a340f248d19036 0x69c2f985cb058e))) (q (q (w 0x14440fe884d0a16 0x285e44685cc83cb 0x2344546c86d090a 0x69c0f285110be6) (w 0x7960fe884d0a16 0x1724468c47f1069 0xdda5c3c1fd0be6 0x173410288e5065a)) (q (w 0x234453b85f3106a 0x14240fe81e5170e 0x20dc23f85c883cb 0x204209883683fb) (w 0x121440e82c91146 0x4e40fe886d151a 0x12d42d5874b1276 0x265c0c941fd909e)))) (q (q (q (w 0x2104331c6630c4e 0xcc423f8b370d6e 0x21dc2c88237106e 0x5cc1fa83ef1486) (w 0x2ffc3a88749065a 0x16ac47689bb10e6 0x7f442985370a9a 0xd7c28581a70be6)) (q (w 0x21543d087cf0a12 0x7960f2884f096a 0x1564541820d0b21 0x14a0fec89b1486) (w 0xe6c637420d85fa 0x346c20948a38986 0x2e1e0ac8c7c91cb 0x51c0a1836f08e5))) (q (q (w 0x5a46cb436f891e 0x9241648b450d46 0xbfc2f44c6f927e 0x365e19486b29a1f) (w 0x20c44168a3f103d 0x379643184e29bc3 0x37263e18dc90f65 0x301a6f3c2db0bd9)) (q (w 0x23942364c078732 0x104c0a18d1a91cb 0x2b0c4004d1b88da 0x17da6f5c8111b66) (w 0x17de1a08d77113a 0x23926bbca1907a5 0xd2c6a54ded9a62 0x37c62c085ee9bdf)))))))))) (q (q (q (q (w 0x37ce09e814701c5 0x14a47dc24f11f5 0x8c41b788b11366 0x37de1648bd69beb) (w 0x1d0a6facdf50bd5 0xd3c6a547438976 0x1fac60c87fc9a97 0x26ce1ef89b29833)) (q (w 0x203c4098c911031 0x1542c04c91902e 0xf6c1954df980ae 0x11fc6644dfb87be) (w 0xa8411a87b89bfb 0x26141648dd102de 0x37fe40887b98492 0x24fc44785c30b8e))) (q (q (w 0x14a700c2db0d06 0xbfc1808e0110d6 0x1d2c6fe85e70bde 0x7942d387550c22) (w 0x171c16d87b89c03 0x2042701c5e70bde 0x151c7014e059aba 0x20447028dcb111e)) (q (w 0x1a0c49f8dfd1c02 0x169c3aa86110e96 0xeac6e04dcb83ca 0x149469c8cbc9b83) (w 0x2eac23945258b42 0x914164839b10fe 0x20442d3874b0d06 0x121423f85250b46)))) (q (q (w 0x7942f0888f0a8e 0x204470287b88a4b 0x1d5449f86830c22 0x14942f0c5a90e96) (w 0x151c23f8dcb0b8e 0x4ac33d4525911e 0x19ee18a83170416 0x149453681f710fd)) (w 0x14964478547090a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1677910021),(3,1841990940500213764),(14,145138219417609),(15,213310087823369),(16,145140367032329),(18,11275534473),(19,13423018121),(20,13423149193),(24,130306960498860),(25,15089778950057228369924),(26,8781708634412069314734),(27,1148520721666203814),(28,25703448656),(32,13691617436),(38,14942214005766452543494),(39,113262516822174),(40,9150409311109021220904),(41,13825851550),(45,140202699612334),(46,529895767727392498004994080920),(51,71939646596776409353797790),(52,1252047979033092119),(53,1148521271623344298),(54,1612358492768493638),(63,129660319644891343849947155),(67,153933574250518),(68,1243008891927830546),(72,129758010237125),(73,9187302805307043135638),(84,10256632915856673923090),(85,10256777031044749778962),(86,10256777044239291965458),(87,9408668240539762811033),(92,117658147291287),(96,1724912746170343449),(99,18791727109),(102,1058470172212977850),(103,990909029164458135),(106,199018987479114),(109,569483248557709473859642834972),(116,23622918169),(131,470965917450381615364382445435432260993030),(134,23622918173),(138,126033911165968225795260436),(155,15975290227836303171606),(156,13135131245652913725538),(157,7969822187946138304648),(162,122608030015637),(173,10805821596),(174,10805821592),(180,169328817528867),(182,124825206662251983023669283),(184,188179278826214023874459254788),(186,1144045709810909342),(193,1612349146650714147),(195,1612358492499599401),(201,10846928735012546469922),(202,10847144907794660253730),(203,2068998914540794743476858210353158),(204,927842139895029918),(212,23892639749),(214,188421),(215,10920936397035444445192),(217,481941790816616521),(219,255039223659079492821659549700),(233,6369414459848786694579663816376346),(241,1342104578082299938),(242,1144050660432199899),(243,23891632196),(244,202317522141229),(247,175929175818285),(248,128452353101016640017219620),(249,1450155),(250,102266259726501),(254,233653469503535),(256,126456052408487),(262,1148531167496462510),(263,314461253050821714230726672388),(264,108209781791925588034134052),(266,11806952127454230577184),(267,175925887361063),(270,126941269622481847776002086),(271,463903750927867945),(273,8707723493685574607012),(287,11879694508),(288,11879694504),(289,11879678120),(309,154485410643988),(318,8191340770308690239662),(331,11275329595),(335,23891599365),(338,1441268440266637372),(341,2089303612203088261587729672962052),(342,128658296529007),(344,1062973771639120074),(351,6936818042713390014618),(364,567647814387152177130372270150166603939844),(375,954863185084014651),(386,128108608241831),(387,1121514519010992287),(390,120410147766430),(408,178125984563269),(418,1468220762757857351),(419,1468229558850879559),(424,9408884439712907468966),(432,1585317651268821061),(436,15089787958356128956422),(439,1148538315932688543),(440,139654017663206),(441,1049460773398061206),(443,8080633281519486861468),(444,8191340770857707856051),(447,8560226110537645736072),(450,112161730027669),(467,23622950944),(468,1697913690542153753),(470,202317522116677),(472,128452353245149422426865732),(473,1712331),(488,15827801855187573358662),(489,195720318345284),(490,8560293671679284551816),(501,1477237307928551432),(505,180325074935878),(508,14027440332),(509,14966989000),(510,14027423944),(514,27204004155127296451198980),(516,25637150847),(529,1148554809748136137),(531,23891632173),(549,74961407666921880757280905),(555,3448953),(567,9408830389920309264538),(574,121510733455532),(589,139652943790294),(591,139652943757487),(596,131405465313438),(629,1053944575909773375),(633,71939794188723605458084010),(634,77077839584549566758051999),(653,1630363545428901930),(656,1153061708111864030),(658,41210834812538829935532480406977060985),(659,196819762864198),(670,13355938164155175510058),(671,574474002033287802400930152614),(691,117572721930475793989894150),(693,129207314727108),(694,2555858464789129534723152861593606),(702,1076488969238724799),(703,1153061708111470767),(719,237501088940082),(731,1148538315932745751),(748,210015244632123),(752,71334445623529370899816569),(762,231454446207012),(763,31133455808768452036321321),(764,1328580582979977220),(765,4685968424769788723238),(766,1787947744971767812),(767,175925887369241),(768,1805962143481249796),(769,1823976541990731780),(770,14794631044877875544068),(771,11806163931544514986007),(772,8121049124),(773,8191322751510791831704),(774,972894630655000728),(775,572017629506977830),(776,3547457),(777,8523395679380804190360),(778,188022327492615),(780,3252489),(781,117107921231941),(782,14499483139698522718212),(783,14610163604140780027908),(784,14794640053176776130566),(785,14942204997467551956996),(786,129660688624812113319378964),(787,14351918195407746891782),(788,15839232093),(789,1153061708111732943),(790,15347970310097510547478),(791,15237289845655253237782),(792,12214804485),(793,126034501605920164077453380),(795,2285845),(796,1787944446839660562),(799,3252503),(800,1582161660512826952449269436645382),(802,32987496521733),(803,3449113),(804,8053252101),(805,14764843069),(806,3547417),(807,3186971),(808,3137889),(811,233103042428978),(812,231453774987314),(813,235302065684530),(814,3514711),(815,3514715),(816,3137851),(817,64639999057443808924198315264516947974),(819,12617359453),(820,579425458409348812067790741607),(821,13208364209366475923529),(823,3449129),(824,3481929),(826,3547433),(827,3186987),(829,435579043755315770397467999636953747382290),(831,3350827),(832,3383643),(833,3416379),(835,120410819035284),(836,3449141),(839,3547445),(840,3514721),(842,3449143),(845,3547447),(846,3383611),(847,3416411),(849,229254751731762),(851,1071985919098699949),(855,3023169),(857,15168127158),(858,13208364209366475874383),(860,3219781),(861,3252549),(863,3187015),(865,1925298),(869,3449161),(870,968391031161823382),(871,3514697),(872,3187019),(875,1441184870067265577),(876,20670013481),(877,1121523314298650777),(878,1121523315104096440),(879,3210102798083793805337),(881,13356187830),(883,74962182506741867878875302),(885,118761551593629),(886,8043600154838470156311),(888,65289410679062857648423062),(892,130857454854342),(897,170428262178838),(898,140202498285775),(901,122060489269450),(902,231454446207017),(903,1558330689396105298),(906,3023207),(908,1896075923175522342),(909,124257096229015),(912,66524614721568),(913,3416427),(915,3481963),(916,9372022477863465468120),(917,7010591510958326538409),(921,3023201),(922,1477220814649892889),(925,227055728476210),(926,195720318378052),(927,1720477324451766330),(928,122608030023835),(929,1630362445917511754),(930,210019204644991),(931,69826169856038),(934,28186763326),(935,70730499380199700800520388),(939,9187383865151459606561),(940,999919527357005982),(941,122610177507483),(942,1040453574143418569),(943,12618036865012607672345),(949,1612347497383649353),(950,900767758927708167),(951,102265856147493),(964,231453036789830),(978,8634112170970813104255),(980,7342702750563246543845719276347490),(982,6490571638195020065915256388501508),(984,103371939272192002494226514),(986,196823789453415),(990,120960977461407),(992,981897980142665818),(994,999917329072120009),(996,102265051635863),(998,1148544913472209071),(1000,24093122663),(1067,8560329690579088072873),(1068,972895730301067417),(1069,130857723322565),(1070,66527030820914),(1071,14462598659850004201478),(1072,193132550029958606017521565700),(1073,255039224175588326885526994948),(1074,1017933926202130628),(1075,1121523315708190921),(1076,1148538865957069002),(1077,1148547112361484495),(1078,15906726044),(1079,4058770141607283581001),(1080,4899282969),(1081,66527836299302),(1082,2809977),(1083,3383607),(1084,3088695),(1085,12628761323979081256974991411682344964),(1086,188180185409898270404082974724),(1087,129758144454826),(1088,1751918947952803844),(1089,196819762864166),(1090,1582216129875072045039775274549252),(1091,1333105624627839001),(1092,1144050657008746559),(1093,8781708649255677542556),(1094,130307900022971),(1095,14832853164),(1096,15772475570),(1097,11437445230550093021225),(1098,11437373172956055093273),(1099,3481957),(1100,1148548761293119647),(1101,3481959),(1102,2941239),(1103,33249408106538926319484966),(1104,255041945107304749733985255428),(1105,129758144463067),(1106,66527030706212),(1107,8523817019),(1108,855786745283059866),(1109,8191345281054270775475),(1110,17181548747),(1111,169328817659940),(1112,131404995747998),(1113,3383659),(1114,199018987479082),(1115,1396163717401862169),(1116,140752388325595),(1117,1769933346462285828),(1118,195720318345252),(1119,3383655),(1120,3800470670434248237076),(1121,1121523315238314134),(1122,3449209),(1123,8120655908),(1124,11584825526706525061146),(1125,1558366973212639306),(1126,1540287703517159503),(1127,3252551),(1128,136354274697336),(1129,572017632728301606),(1130,3137879),(1131,3383639),(1132,968391031363125319),(1133,1040449725718405270),(1134,20669939717),(1135,20671053829),(1136,3252519),(1137,3449175),(1138,67103500542409780936261790),(1139,13208364209366475857993),(1140,1148538315932745878),(1141,3088753),(1142,8121049156),(1143,3383679),(1144,25301082174),(1145,25636626463),(1146,441390150904635428),(1147,229251530129428),(1148,572004986935361598),(1149,6287802019077125154196576016580612),(1150,3137657),(1151,986405430141468826),(1152,69825901084710),(1153,986406529182982294),(1154,33249260510082084213694514),(1155,16624574878776999966588936),(1156,3137833),(1157,1153058408234655928),(1158,1603418372179566597),(1159,1058466323385409690),(1160,169881123831858),(1161,3481897),(1162,69826236997680),(1163,855786745887121558),(1164,1657454962382864432),(1165,572017632728244265),(1166,27717001295),(1167,1860056470931521615),(1168,8523817022),(1169,129207382007962),(1170,8523309097),(1171,140752186941626),(1172,1121523864993988761),(1173,2629943),(1174,3800470679781909274674),(1175,25636626487),(1176,170428463505446),(1177,170432825581606),(1178,990910679573176521),(1179,3514649),(1180,109409527849042),(1181,3416421),(1182,8523817070),(1183,3416373),(1184,2302073),(1185,2629941),(1186,8560329705973257519272),(1187,572017631990251552),(1188,8120926281),(1189,8560329690579020964008),(1190,8781695141208057897161),(1191,1153061707843354831),(1192,1153061707843297487),(1193,572013784102199369),(1194,8781695141208057634985),(1195,196821105041446),(1196,196819494158374),(1197,196819964190790),(1198,196821105041478),(1199,109962437730344),(1200,66527366266918),(1201,153933305774088),(1202,14315164335341316472836),(1203,210015244632119),(1204,23622918176),(1205,169328481959956),(1206,1396148323769270294),(1207,210015244214327),(1208,1144051209113419862),(1209,70126220762173494508462216),(1210,59380205051945),(1211,57491281263333675548262985215131041796),(1212,1540287703248683081),(1213,846779546229620799),(1214,66527702040644),(1215,70730388551099427000271007),(1216,14315015698961427202052),(1217,8781690634857973596329),(1218,20670013476),(1219,153933305790472),(1220,23622975513),(1221,175925820317728),(1222,175926021677081),(1223,169328750338073),(1224,175925551824927),(1225,210015244607591),(1226,170428463505430),(1227,170430141227039),(1228,2892119),(1229,93699573259359714793635878),(1230,175924880646176),(1231,12617964804669589348377),(1232,170427993604118),(1233,1441321209710395437),(1234,11437373171306787651609),(1235,206724830511158),(1236,1603340847549096009),(1237,121508518387863),(1238,202317387866160),(1239,202317522370633),(1240,77077212341207866380173498),(1241,77077839544019371282784442),(1242,25636626539),(1243,23019380846),(1244,486442641329111076),(1245,66527702040612),(1246,175926021685273),(1247,1441221703773937689),(1248,25636626491),(1249,8006855312422963757207),(1250,8191322753161133211806),(1251,124809067028630),(1252,23623073865),(1253,202317522370601),(1254,130857723322538),(1255,1540278906819895321),(1256,1071985919098437788),(1257,3088727),(1258,23623073817),(1259,66523809259540),(1260,23019094048),(1261,414378999977271321),(1262,14610172612439680614406),(1263,162730472685576),(1264,8120926233),(1265,441400597741617202),(1266,2810167),(1267,172627486793754),(1268,1612349146650828835),(1269,65289927183393321821347976),(1270,27717001271),(1271,1071986469458731210),(1272,3449191),(1273,1616862092395864126),(1274,1724912745834758166),(1275,69822679760934),(1276,33249260510079333622497321),(1277,13208364209366475661353),(1278,8523817063),(1279,1058467972921122988),(1280,51509674140279809373858833862454460420),(1281,1148544913472151727),(1282,25636626535),(1283,207265190436932),(1284,195720318345257),(1285,15385557452097843511332),(1286,968391031162069145),(1287,140754602672239),(1288,9187446923243293974664),(1289,1400997),(1290,24763924560),(1291,1153051812507123899),(1292,3449189),(1293,197369720045648),(1294,3137905),(1295,8523702345),(1296,140204444549336),(1297,71335294344902343942168755),(1298,140202699579566),(1299,8707921670763829485747),(1300,175925887311897),(1301,235851418828832),(1302,25703448601),(1303,886468435344656942433586110519),(1304,15168135351),(1305,193520221159449),(1306,193520221102105),(1307,202317387923497),(1308,4058747620859629420614),(1309,4058747620859629420617),(1310,23891632169),(1311,1612349146651091017),(1312,1548453),(1313,3481969),(1314,194071184875561),(1315,210563859349552),(1316,968391031027605652),(1317,140204444598494),(1318,1153051261811777723),(1319,69826371182662),(1320,8523669574),(1321,169328817692708),(1322,140203706269759),(1323,8043757814362546061384),(1324,14832804012),(1325,990912328102289565),(1326,15705358435),(1327,999917328065355935),(1328,1153061706769293471),(1329,1121517267924459668),(1330,12483739699),(1331,1153061708312830127),(1332,1927601120567115846),(1333,170428262178854),(1334,140753260478620),(1335,13758865594),(1336,1540278906820108367),(1337,1153038615817199803),(1338,544992185599729686),(1339,15906717853),(1340,11585127268431583174682),(1341,8523251547150365376681),(1342,107606351922292306368299012),(1343,140752186941637),(1344,8523817067),(1345,196819964190758),(1346,108211478923908318168162326),(1347,119860995219539),(1348,1058470171139162308),(1349,7969898771128894758983),(1350,1153051812507115707),(1351,1148548761561784510),(1352,8670825501939333439642),(1353,1148547113099706558),(1354,954846689725177879),(1355,121510330605755),(1356,14228349077),(1357,1153058407294771353),(1358,15705210989),(1359,1540278905007923225),(1360,1396146124410462255),(1361,109416420706174037771739178),(1362,145655974592827369775372087065332959723524),(1363,990909029164482712),(1364,8560118005452407636017),(1365,188022595969094),(1366,169331032285213),(1367,1071985919434211494),(1368,8707854111820140208284),(1369,130307832791211),(1370,1058450378587521197),(1371,13691756731),(1372,1062978720179642575),(1373,572016533485109289),(1374,8523251548799699968169),(1375,118761685819542),(1376,9408902456310104449197),(1377,1396149973305188390),(1378,188022595969046),(1379,126458199302230),(1380,15436775523),(1381,30830375736082308503060484),(1382,53881573171241),(1383,17181671533),(1384,210563054059570),(1385,3652793136153727483908),(1386,1270046982970499095),(1387,1274537387451531268),(1388,1153061707843092655),(1389,206724830806106),(1390,229254751731771),(1391,1148549311249539162),(1392,140203773296739),(1393,1153058407294886041),(1394,2883601),(1395,1153058409308414153),(1396,1153058409308397769),(1397,1144016572148334655),(1398,24482445145825900224364548),(1399,188180185188519328770460614660),(1400,1148554809681027273),(1401,4161232937),(1402,1845887458651552692312483112730628),(1403,1153058408100192409),(1404,10276902592490412856885252),(1405,120411020501140),(1406,8120655913),(1407,17047027771),(1408,1747412050193326098),(1409,990910129816936596),(1410,544994385696800818),(1411,3137857),(1412,69823149604889),(1413,23019094089),(1414,995415378645057725),(1415,4683302147832440875226235008871917653831237636),(1416,128656283091025),(1417,202317522141225),(1418,15121652085187000624538223610226065412),(1419,2679109),(1420,169328146489385),(1421,193520221134921),(1422,193520154026057),(1423,990910129817288857),(1424,193141618375733921117827629062),(1425,169328750510100),(1426,21542985783),(1427,999917878961954969),(1428,999917329071923353),(1429,8191345281055881461912),(1430,15385557452097843511337),(1431,175926021529625),(1432,1153058409375523029),(1433,14647124667723489001476),(1434,193528275206236),(1435,990910129817329860),(1436,3959873577),(1437,128657222639702),(1438,1582141848636421320928960001998854),(1439,1769930048330178578),(1440,24696963149),(1441,12101424440460393652249),(1442,21475319839),(1443,176475643199508),(1444,1153058409308299417),(1445,128657222557782),(1446,1071986469458731178),(1447,136355146301539),(1448,19864559633),(1449,169878573359129),(1450,1873523836016967716),(1451,27918327870),(1452,1121513418693992617),(1453,1769969080590188548),(1454,1540292101295194191),(1455,9187478464378637303832),(1456,188022327042067),(1457,83570937184261),(1458,1121515618521759768),(1459,193519348686880),(1460,9150639029325103300719),(1461,188022326992915),(1462,1243008892129181717),(1463,1153058408100200601),(1464,12876169661212082176004),(1465,1477228511835529224),(1466,126458065313903),(1467,119997989021192406117449752),(1468,12101964876264102830088),(1469,2629947),(1470,990909029164490907),(1471,188572821504050),(1472,10403119253),(1473,19864559623),(1474,8781690634857772146863),(1475,1261055728110739476),(1476,120960977551519),(1477,990912328101986453),(1478,1558295504352665629),(1479,1657385143193149513),(1480,23622557717),(1481,175930383753241),(1482,210565000028185),(1483,23623073869),(1484,8523309081),(1485,23624130633),(1486,231454110531634),(1487,1042448884796196915239958757426),(1488,175926021677097),(1489,2892123),(1490,99140403674553782354083894),(1491,1765458338164310087),(1492,21542985790),(1494,2892097),(1495,1243011640975335442),(1496,120411020501188),(1497,120960776315083),(1498,22971214066318568870453252),(1499,1121518367436087494),(1500,1860047126156468294),(1501,13209409048328652120137),(1502,1878059875398467634),(1503,1612415124663951430),(1504,24696963089),(1505,233653603762249),(1506,58829375422505),(1507,8523702340),(1508,210022426263679),(1509,1896075923175432265),(1510,1071986469458690247),(1511,20737515561),(1512,130304812990620),(1513,175926021685295),(1514,10183012588691168362517),(1515,66524480421908),(1516,990910129817362633),(1517,70125667436420724566597785),(1518,169328817414163),(1519,9187518980837935972488),(1520,1396146124410445846),(1521,100065961246871),(1522,1148544913002586302),(1523,27985068067),(1524,28253503523),(1525,486442641329258546),(1526,178125917454405),(1527,279256165601640484),(1528,231451761541156),(1529,1603450799382822948),(1530,963211045192985788600021024774),(1531,3023205),(1532,196270208417833),(1533,1342104577746755623),(1534,66527701835824),(1535,66527836340304),(1536,855786745484386458),(1537,170980635459634),(1538,990912328102273181),(1539,589330491430671611160809824443),(1540,75264377018611734270156972),(1541,8523224525002509721750),(1542,14966595740),(1543,194067963543584),(1544,120960977592474),(1545,1121515067961442473),(1546,1153061708111863998),(1547,463921344993181769),(1548,732916725022928707193321947172),(1549,162730472685604),(1550,233648972677156),(1551,1153058408301404313),(1552,1153058408234295449),(1553,28790358048),(1554,1751954682080706564),(1555,102266796236921),(1556,1004406083547381919),(1557,66527702040617),(1558,544989437089210418),(1559,1396185707164614694),(1560,1062978720179380399),(1561,20669939757),(1562,140203773452446),(1563,12987894976712284569629),(1564,13578199813512034140207),(1565,103915862737067),(1566,1787949394239209476),(1567,21475344413),(1568,175926021586973),(1569,210015244378174),(1570,1458275),(1571,1540278906819895327),(1572,66527634800690),(1573,7748737179928536990979777603788882),(1574,11437553313092523515929),(1575,8560118008201522495624),(1576,616566079247609641456335503534),(1577,199020128329770),(1578,1121523315305283753),(1579,544992185868279881),(1580,8120680477),(1581,1540278906819895315),(1582,169328817618979),(1583,202317522083888),(1584,202317522083881),(1585,1585442998010216480),(1586,14462490573459618586658),(1587,1148548761762881719),(1588,12819243180),(1589,1148547112294277310),(1590,8707921672961711906989),(1591,567644159131848319992754760666254707572740),(1592,175934544527385),(1593,14094456515277746765886),(1594,9408807852129016660127),(1595,59380540596265),(1596,1540287703517159497),(1597,131407411994782),(1598,10330568524683647590420),(1599,20669816852),(1600,1540278906819698713),(1601,210015244632095),(1602,1148547113099509926),(1603,103916332368027),(1604,990909029500354716),(1605,990909029768831132),(1606,12684820629),(1607,990909029164753048),(1608,70730646913609997017358394),(1609,995399983804268701),(1610,193141617527008043445176549380),(1611,1071983720075550886),(1612,169332106354748),(1613,23891640325),(1614,122607761555607),(1615,1044962122311213222),(1616,8781695141208057569449),(1617,1121517267924459716),(1618,3137883),(1619,945889565199456730109604151368),(1620,11843088951487737774122),(1621,12064512921968861904900),(1622,1153058409375260841),(1623,990909029500354713),(1624,1603450796698271764),(1625,24482998557155310765654020),(1626,4685914397519326462002),(1627,13909817926201079382052),(1628,124809335472341),(1629,124809335447700),(1631,1441272834487590974),(1632,534850550088384564190698979476),(1633,130857387614374),(1634,11806970141853008494624),(1635,71939757254709658328088748),(1636,129207516233947),(1637,11437553330685045260313),(1638,210015244574767),(1639,1540278906819960863),(1640,14094852773211485650975),(1641,1333105624627855385),(1642,169328817659924),(1643,195720317820963),(1644,8120827936),(1645,9408911461311208415407),(1646,27649507360),(1647,8120770585),(1648,9408915964910835785879),(1649,9408879922918737649830),(1650,1040442027123564713),(1651,7010591510958125162646),(1652,631416825582943192566702874774),(1653,77076954059755491511574681),(1654,118761551593624),(1655,1148531167496429742),(1656,140201558532279),(1657,175925081931805),(1658,7382851625),(1659,130857387475110),(1660,9408879927317589729454),(1661,105015575642279),(1662,122106156644342787438133278),(1663,8523395679932774727833),(1664,66527701835817),(1665,8117526766913092812850),(1666,120960977510554),(1667,1720503715952058430),(1668,51509674117992052705166584372518846468),(1669,129757137699003),(1670,1603410124566347844),(1671,1153061708312797359),(1672,139653681725608),(1673,128658297225315),(1674,11806952137353191014462),(1675,1612349146919657510),(1676,7969948304128867483784),(1677,67103500542409780936302778),(1678,1062978719843868847),(1679,139652205330600),(1680,990912328102264981),(1681,1117021362931138618),(1682,1004423127856693406),(1683,932350138709885086),(1684,94909827262544455701856282),(1685,1035930177400332346),(1686,71939277553796449545289926),(1687,9187478466035421986971),(1688,122060556427461),(1689,8191349784654770593978),(1690,136355147055172),(1691,1071985367463542883),(1693,8781690634857772146857),(1694,131406606360750),(1695,1153061707239121071),(1696,7896044216645155479575),(1697,69823805015489279413502143),(1698,128657088905326),(1699,8670969635271498784954),(1700,9187528014428355788997),(1701,9408825884671951364297),(1702,8707921672961711890605),(1703,9408843900718117511326),(1704,9445881510652829982910),(1705,837769594772381754),(1706,9408879933363896836265),(1707,1144045712428351647),(1708,1720501513976463487),(1709,1062978719843958959),(1710,116560446873659),(1711,12618608891993601409106),(1712,103371643980144687702491190),(1713,108202661326189092441350185),(1714,70730646913609996748922934),(1715,103371644043178590817894455),(1716,17115291237435968183102322621240442884),(1717,990910679572783257),(1718,999917328065093787),(1719,1035930177400258623),(1720,1053944578661408874),(1721,1720503715952541823),(1722,900822188578897983),(1723,231454446248004),(1724,990912328102264988),(1725,1035927976698961979),(1726,1387235140342431803),(1727,70730646769477211386249275),(1728,990912327766720661),(1729,8117553799512148492474),(1730,1144042960696180863),(1731,210022157435007),(1732,3137899),(1733,103371644043204984465670198),(1734,1035927978377003071),(1735,58829375463465),(1736,1053968764762898500),(1737,1603381534177189939),(1738,1040455773703495846),(1739,13624623286),(1740,1053942376886517823),(1741,128655075156022),(1742,69826370994224),(1743,1720503712730833002),(1744,69823805015482680128946344),(1745,210022425870463),(1746,631424382033583241328196108463),(1747,14228455461),(1748,1040455772025512107),(1749,1720503712730832999),(1750,1144045712696926382),(1751,1657441224527560812),(1752,52178486636574304463238680419214950404),(1753,954863187835805735),(1754,14228717649),(1755,1144016572147818555),(1756,13577857590521580322922),(1757,116558434082908),(1758,8117544790662820954267),(1759,196819494387719),(1760,195719647174733),(1761,21475344401),(1762,13208440770560141221967),(1763,8191345281054270767262),(1764,1477307135977652241),(1766,977399330934841493),(1767,117660227125299),(1768,175926021677104),(1769,8707921659766565609626),(1770,8707921671313719779515),(1771,3615931167705068355622),(1772,7010609527555859275949),(1773,227055728476219),(1774,1243039128766054421),(1775,128658296529017),(1776,13208904702352307060846),(1777,229255557242954),(1778,59485042142223985770707936456288108548),(1779,1153061708313116735),(1780,990912329042010264),(1781,93699573277390611413786686),(1782,8191345281055881379998),(1783,1148538315999994057),(1784,77077655112609079869554862),(1785,7969853728537095381128),(1786,77380661371296230483353786),(1787,66524413313044),(1788,131407344877727),(1789,131406807818436),(1790,129207516225749),(1791,6491148592609201682871482001498174),(1794,116560716283967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108301,get4 s2108301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8a3dccdbd0819 0x14946644bab9c0a 0x1fac11d8c188a4b 0x14942854c19902e) (w 0x14962a680d48a17 0x15c1ca80fd08e5 0xc042f74395890a 0x34e61b78a8e997b)) (q (w 0x73c07a879515ad 0x376c15082a300ea 0x29745eb81091066 0x24fc46e86830e92) (w 0xb6c18b8a650e96 0x17b42d487550c22 0x11442f082c70b8e 0x20440298129111e))) (q (q (w 0xe540298cbd08fe 0x17ba2f6c50b03ca 0x270c6f74ad785fe 0xaac29349c386e6) (w 0x73c0958831105a 0x376c15082a300ea 0x1d2452e8bd71066 0x1d4444d874b0d06)) (q (w 0x1d5430883171b86 0xb242e38de70b52 0x24fc40888dd0bc2 0x270c53285a90e96) (w 0x17b402a820915ae 0x11fc285850903ca 0x15c69345e1911e 0x17842e185e68bdb)))) (q (q (q (w 0x29dc2e745e183ca 0x32f464380fd1387 0x1f246e389c281fb 0xdce23683731a72) (w 0x1d2c3418a651755 0x20423e4c8110b52 0x1ee407e87c90592 0x1784698846d01ce)) (q (w 0x1786285850903ca 0x20ea3e4c5251061 0x20ca5d5c0d50a9a 0x169c3a587230f92) (w 0x5bc3048832997b 0x16041158225040e 0x37d44d985c30b8e 0x31ba693c88f08fe))) (q (q (w 0x149c1e58d39842e 0x1e5441687c91506 0x3c52e82c91062 0x184444d874b0e46) (w 0x1d445218bc10eaa 0x34d440888330b4e 0x142c0f2847f1a4e 0x32f2693c5e10a96)) (q (w 0x349c23583871bda 0x142e28585e11bf2 0x1f8a2f0c47f11c9 0x22543f14cbd82b2) (w 0x272c3f54d27907a 0x142c6fe88349a6b 0x234628588d09b7b 0x20fc405824f1401))))) (q (q (q (q (w 0x163c1f7837301fa 0x1c9439186950e5e 0x11b423583870e86 0x1f2c3cf878511a2) (w 0x14dc426854d0a12 0x206c6de8a5510a2 0x1aa207ec1e50a16 0x37b441a41e5917e)) (q (w 0x36f407e8df911a2 0x26ac23940fd8a16 0x26cc2be437388d6 0x1fba285c5e70bd6) (w 0x17de40f88010bee 0x2346419855f106d 0x26ae420855f1079 0xdce215832506e5))) (q (q (w 0x10b2177c2ef1021 0x1c544fd437386e6 0x8c402947159396 0x142c2f3836f0c56) (w 0x2eec416436f8bd6 0x214a285c9f111c6 0x355a500c2ad0a9a 0x8b40d24a5580ae)) (q (w 0x29461a08a509777 0x2aea6abc2dd1b61 0x14dc4e54abb8a6e 0x2b3625a8acc9b63) (w 0x15543e8c7d11bc1 0x141c41888371b7b 0x17626e1c0fd1a3e 0x2d7e4088b5f172a)))) (q (q (q (w 0x20dc4188b958aaa 0x9a46e184171b8f 0xb240604dcb81fa 0x20446ae87db0bb2) (w 0x371c41b85551bcf 0x105c1b9843d1062 0x370e6e580fd1b86 0x371e5dc872d0b29)) (q (w 0x33c26e5c6110549 0x20f26f7c5eb0aea 0x20626fac7f119ea 0x2fba700c7eb19ea) (w 0x35f2701c23b02f2 0xf6c6994e059286 0x17ac5258d470afa 0x17c445c80fd0be2))) (q (q (w 0x103245ccdc301fa 0x16c4699c40f1b02 0x3f445c892708fe 0x20b425a85f681fb) (w 0xa4c2df45f79022 0x1d826c0c43d1173 0x16fa56ec9c115ba 0x93c4d24dc3888a)) (q (w 0x37be6f785e6934b 0x1f6a703cba91725 0x2ed2704c8371732 0x1702705ca370472) (w 0x155428545c18526 0x383620088808a17 0x20c254aca951059 0x24ac45b45f78bee)))))) (q (q (q (q (q (w 0x200441687db131a 0x17da708c8111c1f 0xb6c7088293088a 0x16e41b785bb0bd6) (w 0x11aa1b7c0fd0be2 0x15f452583db072a 0x37bc2f885eb1496 0x20421b7c5f106de)) (q (w 0x15221cac36f1c12 0x359c40345f7876e 0x207c04a87569bdf 0x37ac285896d1316) (w 0x1d5e34a8a651002 0x279a4b6ca5d0d45 0x176617185d90cc2 0x20da330c2931b85))) (q (q (w 0x198468f4dc386de 0xdbe1b780fd072a 0x370c1b78dbd1061 0xe561a5842a86df) (w 0x1f62330cde716bd 0x15543304b5f9726 0x10f46e184171062 0x2e521b9c36f06e6)) (q (w 0x9a41b78dc3082e 0x345a1b7c83106e6 0x217a1b9c5630322 0x85c27045638aae) (w 0x63427046618ab2 0xdbc41a418d8ab2 0x220c1a18d38972b 0x20c44198d130a4e)))) (q (q (q (w 0xb243ca87b70ef6 0x18443a8889b0e96 0x1c8269cc5ab0eaa 0x2202390c2e102a6) (w 0x18744c0885f031a 0xc610280309b7b 0x36da6e1c3a30719 0x8146044db7853a)) (q (w 0x353e0a58d4e9813 0x28026a3cd471991 0xa743a24a0189ae 0x26c624789b09bcf) (w 0x350a06fccc101bd 0x12f40c64cc18982 0x12f602a897e831b 0x2ed24bfc57b19b5))) (q (q (w 0x11fc3dc4bb58012 0x29f664d8a7c8f73 0x382a464c24f1191 0x55c61b4cdb8012) (w 0x31be00a8c6e986f 0x9cc05380a51a11 0x8a419285329a13 0x126402784ff00a6)) (q (w 0x12fc60a89510bce 0xc46044d438ade 0x33061ac8cc09813 0x12f26e9c5471ba5) (w 0x1845da44bd8296 0x34962488d24976b 0x380a6c2c5d11b09 0x5ec45e4deb8592))))) (q (q (q (q (w 0xb844f34e038a86 0x384657684ae9c17 0x383a1ddc3bb07f1 0x141c6564e0f9aba) (w 0xa944a186d8995b 0x16f2709c2c90fde 0x38561478cad0892 0x384a70bc54d1065)) (q (w 0x383e2f88e0f1c2a 0x2a6c6ae8deb0fdd 0x1cb270ac24915c6 0x153429b858f1772) (w 0x386e19c856a9c33 0x5cc57c4e1d8906 0x386a57cc8af04c6 0x20cc70e85c90a8a))) (q (q (w 0x207c1ae83411c32 0x124c4168e151b6a 0x1fba707ce0f0be2 0x2e8422282911826) (w 0x142c308881f0eae 0x270470487630ed2 0x2e54707883705c6 0x22da285c8311022)) (q (w 0x142c41a475793ca 0x2e561468ce68a17 0x118c44785c31581 0x70c11081a488c7) (w 0x2d041984221838e 0x832335c4b50cd6 0x198c35b4ac185f6 0x137c270866b0686)))) (q (q (q (w 0xae42974663896a 0x19ae1cd85328573 0x339e2bb81db0986 0x22e2707c39b04f9) (w 0x385622288b98a0e 0x31f60ac808318f9 0x20043ed899710c6 0x35141a18cad1536)) (q (w 0x15342938883103e 0x1edc3bd88330ed6 0x27c434a8647105a 0x293652685c89c33) (w 0x2bb4088826b010d 0x173416389bd05ce 0x2a5412389d508ea 0x32b454d88010fb6))) (q (q (w 0x163c11c82371b6a 0x1ab437f87310b22 0x20cc2a68e191a8a 0x17c4418877b0f2a) (w 0x386611b859084d7 0x28dc2c7854d0fed 0x2a3429a826a9c37 0x169428585f1149a)) (q (w 0xfdc50d876a84d7 0x335c3314e1d8a9a 0x1a544f88a43099a 0x1d8c3b282371432) (w 0x14dc4da8747122a 0x1b0a70fc555096a 0x259c4008e2184ae 0x91c1748d089c47))))))) (q (q (q (q (q (q (w 0x56400c80c89c4b 0xbd404a87db189e 0x16fc1418287088a 0x38944008257051e) (w 0x27c46e289570302 0x388c3b186470d2a 0x69c2838e1f1066 0x12d43ca87b70ef6)) (q (w 0x2fe45044e1f8aaa 0x9341698bee97f3 0x189c440803305da 0x60c19886b70d7a) (w 0x27c426882111b8a 0x8ec25a8a190cde 0x15545fc85430a82 0x2bb40ab8cf28423))) (q (q (w 0x1d8c2ca8c83199a 0x150c10886ad0e62 0x1fbc6d3823b17f2 0x15543e8835f1c3e) (w 0x1dec3db8795106e 0x1694285882d1062 0x2d443d3426b84d6 0x176c18885948fa3)) (q (w 0x2fe60a984ae96a3 0x1cc437f8b51095d 0x5542554b518ec6 0x320e05185fc82ab) (w 0x33364008db31265 0x1bc2107c2ed041d 0xbf42f54cf380aa 0xd0439a4dc5892a)))) (q (q (q (w 0x387e64a85948e6b 0x387a711c2570505 0x8dc18d4e1f87ee 0xb1c6314e2585ca) (w 0x30040ef4e278b9e 0x19c45bb89dc83bf 0x129448c85ce96ef 0x11d418a831b058e)) (q (w 0x38a623382c09233 0xacc23883290b45 0x38ae16d88d28567 0x28c2714ce291a99) (w 0x10f4716c0b3138e 0x228c6ea8a269c5f 0x21b42e18c049bab 0x130c2d1839b1baa))) (q (q (w 0x2a365468a4c9bab 0x141c2dc4dd59baa 0xce2719c4391c63 0x8940e24e35877e) (w 0x10ac192846a844b 0xc945f184729c6f 0x2ada216c42b085a 0xac615885cf071e)) (q (w 0x363468389931b31 0x19444c94d079a0e 0xf0c55b4d8d895e 0x7541614e398b9e) (w 0x75644784650b8e 0x1fa271dc2e91329 0x33d271ec80919ea 0x213c3fd88531402))))) (q (q (q (q (w 0x212c48d87f69c7f 0x390e6d887f49c83 0x1d942838a431b5d 0xba41498c731252) (w 0x14dc71788010f4a 0x20c441b883311a2 0x1b23d2cdd504d6 0xbd4395406d93e6)) (q (w 0xc9c215472b84ae 0xa3c3958d2511a3 0x28c24f9c26b1462 0x21c43fb48d191a2) (w 0x1ea2639c8270fc6 0x8ca3d4c5350b8a 0x173c16a82430566 0x174c3b087230f52))) (q (q (w 0x10bc0ea827b18e6 0x143419385b90b7e 0xbd4518825714ba 0x756156826b1a4a) (w 0x32f427081e51989 0x1fd20f2c2ad1096 0x7943a3824399ea 0x89c15e82c7055a)) (q (w 0x95c52e8e230302 0xc8c1c041e585ea 0xeec191837c84f7 0x79413d85b3149a) (w 0x12340128a3103aa 0x10a471f826b1a4a 0x28c44f988d1138e 0x1e946ea837104d6)))) (q (q (q (w 0x1d8c4f88bbe83ab 0xace41b8d0703cb 0x290c4ad8e431095 0x341c3b1876513e2) (w 0xcec15943bb855a 0x10b424880b7085e 0x375413587a503aa 0xf8c24183fc83ab)) (q (w 0x14c19482b388d6 0x28c421c8431016a 0xc9c692828f0e56 0x1e96518828f0e56) (w 0x1ea665e8b11095d 0x1f6c6da81591b19 0x1e946a248d18f52 0x75441b82ad06e2))) (q (q (w 0x23423d2cdd504d6 0x10f468387670d22 0x1e9413584391062 0x7566ea81d5106e) (w 0x4e426f833b0ad5 0x174c3b18a1913e2 0x20dc4188555096a 0x19aa3d2c28f0b7e)) (q (w 0x168418482290462 0x10940cc82870512 0x1244246828f0f4a 0x66613581d506de) (w 0x203c3f588710fad 0xa44494430995fe 0x9ac0cc850d0612 0xa3c609419983aa)))))) (q (q (q (q (q (w 0x2cc1a5842e8613 0x20423d2c439084b 0xc240ea87a51c26 0x66613581990872) (w 0x1d9c34886690f51 0x9c41b88311792 0xcec21780b30cd3 0x2f243b189f109be)) (q (w 0x297441b82ad1062 0x1e96147819904d6 0x9ac3d2843d0cd1 0xc22334c28f0332) (w 0x19a613586690872 0x1e964078c610fd5 0x3442468c2ed15d9 0x6660ea81990cd2))) (q (q (w 0x1012334cbb5095d 0x2b740c785d900fa 0x204425a89010aaa 0x1dec3ca82ef1002) (w 0x105c22888371062 0x1f60ea819904d6 0x1f6a0ccc5071b01 0xba413941d5937a)) (q (w 0x1fac48d87fc85df 0xe041dc83f8880b 0x5fc11043b98706 0x23d616388f49203) (w 0xb0a48dcd2f08e5 0x10e460942bf857e 0x22c41ed891a938f 0x17ac6e282f90afa)))) (q (q (q (w 0x123c2f88a4b151a 0x9ac03e848f06de 0x15402b8e0e80fb 0xdbe34288ae84d7) (w 0x5fa48dc50d0b71 0x15542fd42038406 0x91c56849f38312 0xf0e1c783c2949b)) (q (w 0x1caa568c4bb0a29 0xf7c27d472b851e 0x28c40d04add89f2 0xf6c1eb84f6977f) (w 0x13ec25484f698c3 0x11b419280fb198b 0x36362818d2588d6 0x259a513c86d144d))) (q (q (w 0x200441b8db50072 0x9f40cd84f90a96 0x160a4b3c07d0a06 0xc9423384f71152) (w 0x289c4b38467911e 0x11d42428a310b46 0x130403e85031b1a 0xa3c55e496780fa)) (q (w 0x22ac2a385ce957b 0x1f2455c5a313fe 0x7647144d8d9b1a 0x2adc447848510da) (w 0x66c13e4daf8906 0x36bc1a6846709f6 0x259c03e85031b1a 0x20da233c07d0982))))) (q (q (q (q (w 0x119c6a288330a9e 0x20ca455c8ab08cf 0x36bc23349678a9e 0x160c62844679156) (w 0x3636260807c9157 0x8bc2c1446788ce 0x1fea6eac4fb09ee 0xc342354e1399ea)) (q (w 0x38a6233805900ae 0x37ec1ab830d0565 0x16402b84830672 0xace2338e2900fa) (w 0x91441b860f1001 0x6045df8abd0b46 0x1404033854b15ba 0x119c02c80570566))) (q (q (w 0xace03e84c100fa 0x3312233c35710c9 0xc946ea460f864a 0xadc2428473144e) (w 0x13fa432c5a31a4a 0xc944558231045a 0x11b42398485144e 0x21942d18a31056e)) (q (w 0x144c6c485d490cb 0x153c29b84b71157 0x12dc2a788aa944f 0xacc432807c95bb) (w 0x22c427c48659b1a 0x168a458ccc5009e 0x3634159886506f2 0xde64cd882c8567)))) (q (q (q (w 0xf8427b8503177d 0x1f402c8d9507ba 0x8ac27c48658566 0x77c162499b844e) (w 0x128c1ac8cc483bf 0x36261c78470977f 0xac419583bf1a91 0xac603e846508d2)) (q (w 0xb044478d89156d 0x33046d482b11152 0x2efc02984a306b2 0x20ca158c07d0566) (w 0x368c3b0872318a6 0x2adc61481c9106e 0x120e1928b890906 0x2194158807d1baa))) (q (q (w 0x248a5dfca310566 0x120c62849239b5e 0x52c4918583177e 0x28c4158805501f6) (w 0xac603e88650566 0xace1ee83e109ed 0x120e3b186951329 0x10bc2df80d10049)) (q (w 0x3461a9843904f6 0x9ee03e84c10561 0xac62bc835709ed 0x3e454c815b01b9) (w 0x9ec2bc8a4a81bb 0xbec3e6486580fa 0x248c43280529247 0x1be2432c07d04f6)))))))) (q (q (q (q (q (q (q (w 0x2b6254cc57b069a 0x1f42f8805305f6 0x219613d88650926 0x1fbc40f88710fb5) (w 0x21942f88dc4977f 0x3184307486584f6 0xa3c29f8a7a8c1f 0x15cc650453f833a)) (q (w 0x328621f8e3098a7 0x11fc2e68a7f191d 0x110c53f8bb0991f 0x35f440b4a7f991e) (w 0x50c6cb8472991f 0x307a181c3030bca 0xc8c2994cc18886 0xfdc6e34d7d8642))) (q (q (w 0x2a344934d898682 0x36364cc84ae951b 0x89602984a90449 0x38326cac2590d85) (w 0x47c2074d9782e6 0x301a6d4c15b023a 0x301e24985750986 0x36be71e854d1011)) (q (w 0xee26e2ca370fe9 0x17c453f4dc7863e 0x13bc05780529c1b 0x2bda057ca030af2) (w 0x67462744ef8be2 0x163c51e895e9407 0x13045184db99b72 0x38be2f885e89c53)))) (q (q (q (w 0x38c62c789cb12bd 0x11cc71ec3250df1 0x14a71fc5ef0286 0x13046624a6794ce) (w 0x390e2498495063e 0x9f626082b104f9 0x339c603805b1c1d 0x39161cd8d20980f)) (q (w 0x134a723cd471525 0x1b643f84e498ede 0x2f3e5e786d89c97 0x54c0ab87931109) (w 0x272c4d683c907ea 0x1cc457284a70956 0x393611d870d0dfe 0x393e3fc89490fd9))) (q (q (w 0x22943c24e4d9c9a 0x3e726800f001a 0x39364288949104d 0x1cc430489ad1051) (w 0x8e425b870d02ee 0x393425b800f1c9e 0x26b46158828801f 0x5de11d870d0e62)) (q (w 0x11ec37a82d10c09 0x340c47682d30756 0x1fe43b987a70fee 0x34043fb417782ee) (w 0x3a386c851104e 0x3e38684b702ee 0x38e4122819b0a6a 0x130430785a309f2))))) (q (q (q (q (w 0xfec2ef80530412 0x299c2f28d5082ef 0x1254706845102ee 0xc320bbc47f0926) (w 0x11b4235830d81f6 0x5dc491847f0bcb 0xac626082b082ef 0x9f2386ce4302ed)) (q (w 0x5dc38689230642 0x109c334836a82ef 0x1cdc50c86cb0d22 0x21441fb89ad0e62) (w 0x370c28c427d9052 0xcc40e8836b07da 0x1aec33e86d5003a 0x187c31180330c32))) (q (q (w 0xa7425b873d084e 0xfb44d6882687db 0x24ec6818c7f05a6 0x1d443388a430e46) (w 0x2b943a5893f11ba 0x9f42d387530d22 0x8d411e8549073e 0xaec29a80bf0466)) (q (w 0x38e42268081048a 0x11c45d886870b46 0x13046aa833b064a 0x8240d383fb08a2) (w 0x5dc287819b0af6 0x16c70682fb08fe 0xc8c6aa805a847b 0x3834287823d063e)))) (q (q (q (w 0x11fc236417782ee 0x1304233805301f6 0x1c2a11ec1771246 0x5de0bb823d0642) (w 0x11c427882bb0465 0x14a119c4c10656 0x5da11ec4c108ce 0x34843434177980e)) (q (w 0x369418f832507db 0x119e26081771c1a 0x16a311c53717fd 0xfb2233c47f08ce) (w 0x5dc662860f063e 0x130423384950926 0x66c26084f887db 0x11fc1f644678af6))) (q (q (w 0x13a405786b287db 0x346c22680d90bde 0xc840bb8bb10d0e 0x2be70683ed08d6) (w 0x2ba274cd1b0bdd 0x290c6dc40af88fe 0x19a63a587511276 0x16ac4288cf50ff1)) (q (w 0x14dc42846698cd2 0x14d42e782c717ae 0x91412c88570cd2 0x152c26083250b46) (w 0x1a1c2f080811c7e 0x5dc23583211c1a 0x2be23f80af07da 0x2bc0bb83ed1c8d)))))) (q (q (q (q (q (w 0x11ac491830c815f 0x13a20bbc48f08da 0x35b46f6430d891e 0xc840bb830d09da) (w 0x2bc247846b08da 0x11fc382417788fe 0x123c491889900a6 0x130423f8d24861b)) (q (w 0x5dc247830d0af2 0xd644814177815e 0x11b419088e50282 0x5dc057848f08d6) (w 0x22a402040af88fe 0x16c1958469071e 0x1a1c5d8844d0116 0x123c249835d1c1a))) (q (q (w 0x29744be4177815e 0x214470e884c861b 0xc341c7c829107e 0x2bc2478ab10a6a) (w 0x341407c832d1c1a 0x29cc2e6417782ee 0x5de6a78176861b 0x173c29a8221001d)) (q (w 0x98c13282c702de 0x35943a5893f048e 0xe3a007c5090b4e 0x3c1c7c8510a6e) (w 0x113406785a1050a 0x113406c80d7081a 0x1144209840d0102 0x8247068d4f091e)))) (q (q (q (w 0xc8c057817700b6 0x24fc66a400f82ee 0xe3c2d38d650e96 0x3a0bbc5cd058e) (w 0xb24681400f88fe 0xfb61c78c910492 0x3c24780af1c1a 0x321c4e1874089d3)) (q (w 0x173453b8bd089db 0x13b468247058b92 0x3c24a84e909db 0xbfc5ca400f88fe) (w 0x209c6b187f689d3 0x169a385c84b107a 0x54c64a470d940e 0x37140b78aa88e83))) (q (q (w 0x14dc30483f717fa 0x1c2a4bec8251096 0xdc6d786690a6e 0x17bc2a584a9044a) (w 0x1d44521889b12fa 0x16452e85090b4e 0x36406b82fb00aa 0x239408b808d086e)) (q (w 0x2bc70686871762 0x11ac190805508da 0x3c2f280d7801e 0x89419083ec844b) (w 0x3834007846b015e 0x319c19085e0844b 0x5040298be307b6 0x89471b8431086e))))) (q (q (q (q (w 0x3c235832508da 0x28fc41340d781ae 0x11fc06b4225907a 0xc845c0868681af) (w 0x10dc23f846b08da 0x383423f838f1c6e 0x3e06b800f015e 0x138c44a82e710c5)) (q (w 0x16642ce84010aae 0xd0404f899f150a 0xfb6673805a81af 0xd9c5b5833d1679) (w 0x1d24088867111ae 0x25243908bd70ea2 0xb242d582490412 0x20ec40b805307ee))) (q (q (w 0x17863cd87c3104a 0x29c2cc83c91bc9 0x25e41b38bb900f6 0x226c338834114ea) (w 0x169c3a488d70ea2 0x24c46b48bd68bcb 0x2d1416e82c906ce 0x1794409870307ee)) (q (w 0x24fc53288dd174a 0x18443a488770e96 0x1d443388dc90eaa 0xa9c72445e58b4e) (w 0x14ac29985350392 0x19042d0828d026a 0x60410c828b0512 0x167420083c909c6)))) (q (q (q (w 0x2ee404a80130b32 0xd0453a897906ce 0x1a1c196847101ce 0x24ec05f847f1a42) (w 0x226c338874b0d06 0x169c3a488d70ea2 0xebc68043c984d2 0x1bdc30c847b003a)) (q (w 0x2d1419f836913ba 0x25241b3836d155a 0x14c409820907ee 0x37242f283c90f2e) (w 0x1d5449f86710c22 0x11442d3874b0ea2 0x1a1c19680bf0bc2 0x2ee21e4c47f1a42))) (q (q (w 0x18d431385570686 0x1a445c88b6b0112 0x1d4c3908bd711ae 0xb2412482090e92) (w 0x208440780530b4e 0x17841e487930f66 0x3484343832d017e 0x11fc6c1844d08fe)) (q (w 0x178c2ef83ed0736 0x2bc2478493092a 0x1a1a1e4c00f1c1a 0x46409084710642) (w 0xf242e485cd10da 0x19021e4c00f08fe 0x4b40ac84e31142 0x155c25785990802))))))) (q (q (q (q (q (q (w 0x2ee438089790842 0x1b1c33888bf11ae 0x15aa2f0c3f70682 0xfdc2f08367065a) (w 0x213441f82090682 0x1e7c3e5882900b6 0xd7400783c90f0a 0x383424780af0926)) (q (w 0xd762ce82a2815f 0x3e0578dfd001d 0x2be4078a3f1025 0xccc1bb87b91151) (w 0xedc3dc84708793 0xf2400743b7866e 0x258c3ea43c985f6 0xf2653b83c88927))) (q (q (w 0xb5416b833706ed 0xf2400785cf156e 0xf2626085a286ef 0x322a1bbc37700b5) (w 0x4844e1403d807a 0x15ae00784131912 0x15aa2f0cc871385 0xdde1bb849509da)) (q (w 0x129a276c34d0655 0x2a621d2c3ab074a 0x365c6ed43ab8a0a 0x1304276456b896e) (w 0xdde23f83768bcb 0x17341db82050a91 0x30021dbc47f0b92 0x1ee2334c2fd01f6)))) (q (q (q (w 0x3c23f846d0666 0xbec6ec437786ee 0x1c866578b2a8e17 0x11fc34383ed1c89) (w 0x1c84007437786ee 0x3c199847f06ee 0xdde2ff87d6801f 0x7021f6c1730555)) (q (w 0x11045ed41c18046 0x1ee617e85ee8e43 0xd4244ac32508e5 0x36d42cb4351833a) (w 0x9f42d387511486 0xcac119833b046a 0xefc0d384c10792 0x143c28485f7073e))) (q (q (w 0x14d400782fb0082 0xce4234823284fb 0xfc45481ff0e16 0x3c53b827d0a12) (w 0xfe17d85e90b8a 0x8ce3ed8db51311 0x20b440f876b1061 0x2441e18d0a84fb)) (q (w 0xde201fc3fb007e 0xce62d3874910ee 0x20a43fc88710fc9 0x3741e482450672) (w 0x6040cf8471017a 0x111c26084f90c1e 0xfc2338029001e 0x20ca01fc48f092a))))) (q (q (q (q (w 0x169c3a8889b04fa 0xfc007838f017b 0x1194454403f891e 0xfe17d803f111e) (w 0x1d4444d827d0449 0x15ec1c785a71062 0x123c007803f0a96 0x3762f08d78807f)) (q (w 0x168427f832508e2 0x8940cf8258844b 0xfc1e484950af6 0x1d4c3488b34844b) (w 0x89423a88350b4e 0x2f42854225801e 0x3c247803f044a 0x28f41d587ee807f))) (q (q (w 0x169c3a5893b1066 0x89616388ae817b 0x20d401f800f0179 0x5cc331403f801e) (w 0x282430488ed0a9a 0x1e5441688310a6e 0x290c3a5893b017b 0x1d2443b87511136)) (q (w 0x169c3a9869115ca 0xce6104827d9066 0x8821bcc2491645 0x34e4408438f82de) (w 0x3c19c43ab905a 0x20d201fc48f007e 0xfe01f8339801e 0x26b423d823916e1)))) (q (q (q (w 0x1a1e1c949021a 0xb74052827119ae 0x1d0425743fb849e 0x11961fb833d135a) (w 0x119a234c23910f5 0x14dc4ba87ef0a06 0x1f44198811096e 0xfe007803f10ca)) (q (w 0x26b2233cbcf0fd1 0x2bf43f7449597ee 0xcc22f0c8351022 0xfec1d286bd0786) (w 0x290c3a5893b099a 0x1d4c34888770ea2 0x235c20d85990842 0x14d445143c38e92))) (q (q (w 0x1dec22888010786 0x123c41687950f6e 0x8ca1fdc00f1022 0xfec2f08505172a) (w 0x118c3a9869119ce 0x108404a803f182a 0x235c007848f105a 0xf0c40044638e92)) (q (w 0x13e4296819f0a6a 0x15dc22884631336 0x1e543db877b097e 0x339c408848f105a) (w 0x2b0a0cfc00f007e 0x2e140c088011aba 0x118e25f8577190a 0x8a44e8848507f5)))))) (q (q (q (q (q (w 0x118c19d819f05fe 0x15dc2d3874910ee 0xfc6738811097e 0x1dbc60d419f801e) (w 0x67c41a43fb8fd6 0x155c47d419f801e 0x29405382ab1772 0x21dc5618273031e)) (q (w 0x357412785af0e92 0x1e543db877b1002 0x166463784e288c7 0x1dec5dc841b0aae) (w 0x226c3a5882d0f6e 0x18443a488d70ea2 0x2dac1f644858eaa 0x9244c28263168a))) (q (q (w 0x18443db877b0592 0x1d54242893f11ae 0x20442d3874b0e92 0x824247882d19ce) (w 0x67c2858831001e 0xfc673848f001e 0x20b42318810833f 0x15dc114866a87db)) (q (w 0x118e007807d097e 0x121625f850318a5 0x1f423185f11829 0xfe01f819f001e) (w 0x16a0cfc0130c81 0x2d34419403f807e 0x1a8a02dc5350a6e 0xcec20c8c851a6e)))) (q (q (q (w 0x21dc139805b0786 0x1dec2d4874b0e92 0x200412787950f6e 0x3c22888351022) (w 0x8b416d857b1246 0xfc3e682ff0452 0x13fc192875880b7 0xb2c30e42298982)) (q (w 0x20d420b827c8597 0x3c673820904fb 0x15dc69c43c380b6 0x105c10483ed15ae) (w 0x20d401f88311022 0x16e1e1805b001e 0x23ea1bfc3b306fd 0xf0e2d7874910ee))) (q (q (w 0x387a1f6c03f0bdd 0xcfc61b8419971e 0x91c139881f05ce 0x1dec02a8801138a) (w 0x1d2c49f87950f6e 0x1a443a488771486 0x226c26f833b0ea6 0x118e2a685ab0ea2)) (q (w 0x5a41cf84690639 0x2adc0ac8087034e 0x1ac3ed829b058e 0x118c13480b3006e) (w 0x345c19d88e9012a 0x226c49b861109be 0x1d443a98755127e 0x1534254822b0e96))))) (q (q (q (q (w 0x20cc6898a8f0b56 0x1dec3db882d1062 0x16c104805500b2 0xfc49182fb19ce) (w 0x3c4164169801e 0x279a02dc05b08c7 0x8b411444698d06 0x15401f87cd0af6)) (q (w 0xcec2db422982d2 0x226c43b852704e6 0x93c2d787510e92 0x20c44088d5d1002) (w 0x5a402d8229001e 0x1d2a114c00f1066 0x1d641c3854b1bc6 0xfc0b4822915ae))) (q (q (w 0x3c419422980aa 0x8a62d38229091f 0xecc1bf844b06f5 0x351c547437f8642) (w 0x5a4114857700b6 0x292a02dc339007e 0x3c02d807d0af6 0x36d4311405b807e)) (q (w 0x3c0b4c8351066 0x8a601f85ef0a96 0x3512225c57900a5 0xdfc4a544a98a0a) (w 0x11cc19285a30952 0x16c22580fb0982 0xfc2f7854b001e 0x265c64a42298452)))) (q (q (q (w 0x1d245fe832f10ee 0xf1429b88ed18b2 0x20cc400881f0b4e 0x1edc3ca882d00a6) (w 0xb6c02d88350ef6 0xdfe007822905fa 0x338a225cbb506d9 0x21dc6d389310302)) (q (w 0x200430485a90e92 0xb6c41a80531066 0xbf41bf800f00b6 0x5643ec42298452) (w 0x19a4447846c86ff 0x95c2bc805301f6 0xfc02d822918ce 0x2945808bd68453))) (q (q (w 0x9cc30482c90ad6 0x357440089a518b2 0x1e5441688111066 0x24fc46e874910ee) (w 0x12a653285ab0e96 0x2022285c5510c45 0x12a2293c81905ba 0x3c41a8229001e)) (q (w 0x16de62d88808953 0x279c5eb863516d9 0x3164164898d0ad6 0x20b441986090492) (w 0x1a0c3a4877b0f2a 0x16ac3aa86110e96 0x17bc16d88110ad7 0x3c114803f0af2))))))))) (q (q (q (q (q (q (q (q (w 0xfbc1fb8b208c83 0x23b416f86231682 0x1edc3ca88330ad6 0x20442d587511486) (w 0x4a418085ef0a96 0xfc02d864100a6 0x8a600784a90452 0xb7c0e68ca91741)) (q (w 0xce2254c2c90492 0x64454142298452 0x20041b9827c8ad7 0x1d4444d82291062) (w 0x164213ec00f0b56 0x118a1b9c2390a76 0x9f619c848f04fa 0x7f2247c00f1061))) (q (q (w 0x226c52180bd0a6e 0x21dc3a8874b1276 0x2f0400785a70e92 0x152c2d387511486) (w 0x9f401f8c67091e 0xeac00788330452 0x1eb205ec00f0452 0x2f419c42299882)) (q (w 0x9f62db8980817b 0x21a423985c30571 0x17bc2f380530732 0xae601f805b0f72) (w 0xfc15c85751c1d 0x76429742b980b6 0xe6443489ff0b86 0xae615c80bc8757)))) (q (q (q (w 0xeae2ba83ab0bcd 0x351a247c76f1831 0xfc05e83ed0572 0x137c1a183c287db) (w 0x2044400883115c2 0x152c3bd87b70f2a 0x169c3a8889b0ade 0x2f41f682b9001e)) (q (w 0xfb66778a928787 0xfc02d8cef0bdd 0x17840e08dba8b6f 0x170c29881f503e6) (w 0x33241cd84c308ea 0x37840c085eb001e 0x14c41883011506 0xae42db854b01fa))) (q (q (w 0xfb42d387511136 0x2f401f805b0786 0x231c40841c1801e 0x7060e0846283e7) (w 0xa9a0fac98d0fb5 0x1d2c34188110492 0x11bc07382a78b4e 0x2ae429985c30392)) (q (w 0x17bc2f382db097e 0x15d401f82b90732 0xf0e00780bd0382 0xa04011844701bd) (w 0x6fc0e38081029e 0xa341318317046a 0x9241648dd102de 0xb6c2f081f303ea))))) (q (q (q (q (w 0x1d54308874b127e 0xf0c07e88110b4e 0x15d42f785ed001e 0xfc05e82b90382) (w 0x37e2ac856a817b 0x20ca05ec0bd0671 0x16a43a587230a36 0x7241c3800f0a96)) (q (w 0x11b423985c70582 0x2a3c02980fb0bd6 0x83401f805b017a 0x76443f40fd80b6) (w 0x1a4a0dfc9ff0a8e 0xe1c04a82731bc6 0x152c1ac89b11206 0x3c408824f1066))) (q (q (w 0x3c40888011aba 0x2a3c2c080fd00a6 0x23a207ec05b017a 0x160407e8ce106b2) (w 0x3f602d80bd151e 0x51c0a1889511d1 0x2f402d805301fa 0x18446ff40fd807e)) (q (w 0x1d2c3aa893f0d06 0x223c2e385c30b56 0x2a4c6a182db0f7a 0x3f40df8053001e) (w 0x51e01f805b017a 0x1b8a0e0c95b1061 0x7ce07e803f037e 0x7d2106cd7b1a29)))) (q (q (q (w 0x184440882b99aba 0x240c05885a90eaa 0x16c0df805303e6 0x3f401f800f017a) (w 0x1d4444d81c083e7 0x2d4474833b0b4e 0x16c029800f03e6 0x2f4547854b028e)) (q (w 0x3f40df8d46828f 0x200207ec03f028e 0x1d2443b8147932a 0x2f9416d800f0b52) (w 0x3f41ad88e9012a 0xa0467b41bf817a 0x15e447481bf03e7 0x3f405e8be506b6))) (q (q (w 0x20c42a68168837f 0x14dc3fb41699066 0x6fc00781688503 0x5a421d8d4a82d3) (w 0x10b20b4c0fd017a 0x27121e1c00f089e 0xfc0b483c3069e 0x5a607e8057017a)) (q (w 0xea41a280871955 0x1dec41887db0382 0x1d4c49b87511136 0xd7c3a88a431782) (w 0x2cc22781e10b4e 0x10ac23a888f012a 0xf6c1ef846b11d2 0xf1420b8c670a96)))))) (q (q (q (q (q (w 0x6fc07e80bd001e 0x34520e0c03f02d2 0x1c8c30888330a4a 0x2cc2d3874b0eaa) (w 0x1d641c383d711d2 0x7044d98a8f05b6 0xfc02b81bf02d2 0x5a600780fd017a)) (q (w 0xb6c29781c9054d 0x31ac1d580e70b86 0xe64315890f10d6 0xfc00781690aea) (w 0x2f619c80fd017a 0x14a07ec4f518e9 0xfc2f8894f00b6 0x5a600780bd00fa))) (q (q (w 0x292c432805b0605 0x17ac0b48301001e 0x3e01f80bd0be2 0x17aa01fc4671011) (w 0x19f40e8405b85f2 0x5a62bb8ad6817b 0x2e0421b849f0479 0x2adc4568b8908e2)) (q (w 0xc342e68bb10d0e 0x6fe00785f308fe 0x3c2f9847f0e09 0x20da0dfc1bf0383) (w 0x16a43a488ef136a 0x6fc0078833106a 0x23fc6e68176837f 0x2ec434388ad0102)))) (q (q (q (w 0xedc2e6830d156e 0x3c2f9847f0382 0x706007883682ef 0x5dc0e088fd1a0d) (w 0xb3453c4177837e 0xda40198bfb01d6 0xe841c686d50cfe 0x1c8c52188b50b1e)) (q (w 0x64411c83cb0d06 0x245456e87610eca 0x14dc683806d11a6 0x202c444884d0a9a) (w 0x1e7c3e5885110aa 0x3c22881770f0a 0x4b4139406d837e 0x60427340eb825e))) (q (q (w 0x6fe2a780d482ef 0x205211ec3ff139d 0x168469d42a7801e 0xce62fc81948607) (w 0xd3e426888310a1 0x128a1b4c3c10915 0xcaa1d5c49d001e 0x34c627432b8b42)) (q (w 0x31540ce8c0b0a06 0x12fc281853e876f 0xf2e28185ba8787 0x33a21ebc3750051) (w 0x11e40aa43ed8bc6 0x10b619f886082ab 0x20dc5ac88af1019 0x31e2223c2d1133a))))) (q (q (q (q (w 0x35a227c6c711ae 0x35e4f888e30d2a 0x2eda231c54112c9 0x2dc0a48467863e) (w 0x11ce6768abf08df 0x10d42de8cc1051e 0x128e21a8abe893b 0x139e57d847f1715)) (q (w 0x8fc0bf871b0379 0x9c046803b0646 0x2e4c4e4880e89eb 0x1d9c3b486910c22) (w 0x2f1c3f1451b9ae6 0x35dc37f451b8a36 0x213c42989c90a6e 0x216c518851b1056))) (q (q (w 0x103c23a85c30646 0x1ca4250805909ea 0xcb424e85b30be2 0x140c251846f016a) (w 0x10d4283832109ce 0x2d621a8ced08ce 0xfdc48a8311128d 0xba46cc87ff1b36)) (q (w 0xfdc29b858e88cf 0x290c26f88251096 0x11be3b1876513e2 0xab423784670ba9) (w 0xc9c6a6446794ba 0x137c29b8a1a88df 0x213c42983f71402 0x11bc52e84671056)))) (q (q (q (w 0x328c23a85c30dc6 0x17c419d8325063e 0xd8423a8ca288cf 0x1a4439e84df065a) (w 0x1cc439b8a1913e2 0x214c50085370b1e 0x36521b0c4b507ee 0x1d6c25083d91ba6)) (q (w 0x2445d8446f8076 0x24601d886d08de 0xd864158361109d 0x14dc6cd8d991329) (w 0x13d671d87fe88df 0x290c27a846f135d 0x341c3b187650d2a 0x2c40488361055a))) (q (q (w 0x119c217842b012a 0x102048c5f1086a 0x328c531808b066a 0xa22048c09114b2) (w 0x128450883070372 0xf743758bb1181a 0x2cc5948a0d0946 0x16cc28180b50122)) (q (w 0x12742f884350a0e 0x2d621a84728123 0x2d20dcc95d102d 0x360421a85bf051e) (w 0x2d1c4c540918122 0xba424140b58592 0x91c05a4361925e 0x119e4ea87dc816b))))))) (q (q (q (q (q (q (w 0x20e2237c2e91009 0x36dc6a944738dda 0x2a1c416448395d6 0x13d625b8d988947) (w 0x128a28dc4b71011 0x200a292c837001e 0x2a7c665453f925e 0x1d8c34a88e30ad7)) (q (w 0x178640985b7925e 0x1cd2165c2cd0595 0x143459842cd889e 0x201c502880c889f) (w 0x1efc00787ce8bc7 0xc8463680408bf3 0xc409284c3077a 0xe2c2b08512824b))) (q (q (w 0xda653b8368877b 0x10a621481491989 0xd822b0c2db165d 0x32cc18e4623812a) (w 0x2742320c9911c4a 0x2b12331c03b03b2 0x1fc3464669936e 0x3c404c808317ba)) (q (w 0x18b203fc24907fe 0x544170809d08d2 0x21b42e7446981de 0x7fe0ff823e8c5b) (w 0xaac440801f035d 0x244c517809f014a 0x4d4272818311ae 0x13842cd827504e2)))) (q (q (q (w 0x21dc0c487511136 0x14dc413401f8e92 0x1a7c4778c4a835f 0xee2272c6fd0df6) (w 0xd4c280875d07aa 0x14dc70e43d5886a 0x103c1df83848cd7 0x3a4412467f881a)) (q (w 0xffc4ed468d8fc2 0x1b8e02c830a8dab 0x17aa376c3bf0819 0x1c6e2f685e907c2) (w 0x982394c6d90fe5 0x202239ac2c91b4e 0x20323a0c7f7051e 0xffc48247598ba6))) (q (q (w 0x1d7628182968eb7 0x1dae2e9821b0bad 0x4c00a89a10f1d 0x27ac09f86f08f5b) (w 0x1bc60118b270166 0xbfc180835100a5 0x9840878aee8603 0x160b9800518fe)) (q (w 0x2b121a8cb9d0ec5 0x33e23dcc5d711aa 0x24e23dec3531aaa 0x147427b486987fe) (w 0x21ee1ff88f890d7 0x3752447c14b14bd 0x164a44ac4f71bf6 0xc9443545938e66))))) (q (q (q (q (w 0x15c4663486b897e 0x3312450c4bf00b2 0x368402948a98566 0x234e49e87e6918f) (w 0x23563f3854f0fc5 0x10a621784290855 0xdee1a6833306f5 0x26c472c2d31929)) (q (w 0x317c5c789bd11d3 0x1a545218611132a 0x2cd437f87010e0e 0x1dec3db8795103e) (w 0x20b425189da91f3 0x11d447c8e3311f7 0x20b4251892c91f3 0x1f6c54d8c21103e))) (q (q (w 0x163a47cc24711f2 0x32b46da8a9d142a 0xf4453449039c2e 0x23ec3ed43d1867e) (w 0xf4440f8a9b1c66 0x200447c838b07de 0x20cc41784751206 0x23ec40043d19c2e)) (q (w 0x2a6c6568e330fb6 0x21c64a48f988ea 0x137c62f826d067e 0x191c4f88a4309c2) (w 0x122c37f8701073e 0x308464987db166a 0x37e42c083ab0456 0x20dc2f585e907c2)))) (q (q (q (w 0x1e5423a82e905ce 0x23e440f877b0f6e 0x344c1e882db1c2e 0x2002136c8651062) (w 0x20c423a826d1206 0xf462bb8a2484db 0x18ac56085eb0bd2 0x23bc49788370917)) (q (w 0x23e423a8b350df6 0x128c60b48fb90ca 0x23ec481c81f105a 0x20c41368e211002) (w 0x9b643288f908ea 0x17ac56c849900a5 0x20dc24cc9511582 0x2cd437d88ef125e))) (q (q (w 0xa3c14988010892 0x9b428183cb0b72 0x9b6432847511f2 0x240247cc6931a11) (w 0x374c36d85070046 0x27241c380e7103e 0x1a7c348845b08ba 0x20cc49787610ece)) (q (w 0x11d44178801106e 0x2194251826d0be2 0xf0c41848fb8526 0x241641989031203) (w 0x24121dbc293076d 0x11d447d82571c2a 0x19444da48fb90ca 0x240c41846519392)))))) (q (q (q (q (q (w 0x95c3958e15076e 0x313a1dbc86508ea 0x60404a80e319e6 0xd842838023088a) (w 0x20c4123890313ee 0x1cae1498801106e 0xb0c15e81430615 0x17c423a872a8287)) (q (w 0xc2e1db886504da 0x1b6c41b8651103d 0x17c423a88fb0616 0x1392185c29304da) (w 0x56440084ab04ae 0x20bc41687db13b6 0x11d4251830b106e 0x219413685c70be2))) (q (q (w 0x26f4472831a8617 0xd843b4809b0c22 0xc2440082e9125e 0x28cc21c83f507de) (w 0x1dec3db8795166a 0x24021dbc7db02b2 0x20044b3855504ae 0x1bec477892f0ba6)) (q (w 0x20dc1858475076e 0x387a1dbc26d0be2 0x55c3b28a431682 0x254c4a385d302a6) (w 0x315441884b50aaa 0x66421e881f1b6a 0x1dec41b83b70526 0x17c423a87950f6e)))) (q (q (q (w 0x3842136c30b04da 0x1bfc5f08997088e 0x11e449f869b0c22 0x276c37086e911c6) (w 0x1e1c42483ff047a 0x210404f82470f42 0xccc5d8430b82b2 0xa4c3f3830b076f)) (q (w 0x2d64406843f0122 0x20dc21f85bf106e 0x2c2c63c430b8a0e 0x10344248475088f) (w 0x2122272c8411762 0x24ec46b81391556 0xcb41b386c90d8e 0x139442784b50682))) (q (q (w 0xfdc14984430b7e 0x2104185882b109e 0x29344974139906e 0x93c6018ac289cb) (w 0x1b1e02b86e28ca3 0x1ad62ab86b50b1d 0x1b261ee814900a5 0x3602371cc0f1469)) (q (w 0x279411e472b8a06 0x37e41f083aa91cb 0x23ee2f885eb0bd2 0x24062e48b0d0b95) (w 0x14a481c14b0755 0x15fe315857f14c2 0x272201cc0391381 0x564371462b948a))))) (q (q (q (q (w 0x17d62fa87308dc7 0xd4c43383e10851 0x2072214c4390a02 0x52c2f349058492) (w 0xb8c40a490f8bd2 0x24e6492880c925b 0x20c24a3cacd0fc1 0x253e40887ef159a)) (q (w 0x254642083ff1091 0x258e40183ff1009 0x24024b2c2dd0ca1 0x196a4bac5cb14de) (w 0x197425a897d8492 0x267e19e83669337 0x163c5a084cb1c3e 0x263416d85e90a96))) (q (q (w 0x290c3088a53131e 0x1c0438386890d96 0xd7c1fb868d0dfe 0xb243cd87c30f02) (w 0x210c3f084690fc2 0xeaa493c29d124e 0x3054290814b019a 0xe2c55240cd897e)) (q (w 0xae44a18a52934b 0x126215cc8110592 0x2a8c41844998be2 0x38cc2f8830a9287) (w 0x1c141b489749363 0x15d42bb80529367 0xda61b48704936f 0x27164c68ba10fa5)))) (q (q (q (w 0x257e4e5895f1c35 0x275612382e917dd 0x3fa4f2c5f11a85 0x8ac03582c505ae) (w 0x17a41f08df90b02 0x16e12b82f900b6 0x8ec29b84951479 0x1fcc5a488230457)) (q (w 0x152c2b085e8892b 0x17c424a87df19ea 0x1fcc51e87130c22 0x12bc4cc89ce892b) (w 0x1f8c4728d268ac3 0xa4c1e54581907a 0x27ae53f886491cb 0x1a1c44a83251715))) (q (q (w 0x22a244ac4c1001e 0xc7c1908d311712 0x2d4244ac4c1112a 0x209c58882ad1796) (w 0x27fe429883d1096 0x20ac3358895109d 0x110c2d8843f12e2 0x19ae00789eb08fe)) (q (w 0x2441498c550271 0x8ac199882a8273 0x34145c081390ff6 0x3c335840d15f6) (w 0xcb45e3413988fe 0x11fc20681398272 0x22561918a308cd7 0x27ae0468c8d1385)))))))) (q (q (q (q (q (q (w 0x19ac22181390d0e 0x11fc6f4413988fe 0x23bc5188d9e8cd7 0x12bc4ff86fb0982) (w 0x32f421a843f1622 0x4e400788530cd6 0x22a46d68c5093ff 0x34c4518831f093e)) (q (w 0x341407d800f0982 0x11fc4ff8443081a 0x14d401e8d0a893f 0x294450c84cd104e) (w 0x29745e4884b0ec6 0x3c429883d093e 0x27fc221840d065a 0x2d5a01ec13908fe))) (q (q (w 0x20246cc824711ee 0x2443fb8179112a 0x103457d8081007a 0x4e442989ff0886) (w 0x37201ec47f001e 0x11fc68283211712 0x11fc4f5403d807a 0xf45d884430d0e)) (q (w 0x154260860e807b 0x1be206ec3db0b06 0x37471e413986b2 0x3c13d8d1081bb) (w 0x3c06e8503007a 0x35e206ec03d00fa 0x37401e800f04f6 0x29dc52d85ce87b7)))) (q (q (q (w 0x315206ec0dd07b6 0x385468843db851e 0x127e01e800f04f6 0xe22c1c0291a31) (w 0xe4408460f87ee 0x3c13d88371b6a 0x37424f8475007a 0x127e5d68a3281bb)) (q (w 0x374007803d1c11 0x3c01e827b1022 0x25cc0fd817e807b 0x271c01380dd97be) (w 0x253213dc503051e 0xa4c62a44298852 0xa3c06e46f98886 0x12ba454c503112b))) (q (q (w 0x100c5c648f782ae 0x19dc440803303c6 0x10a233bc6b70d7a 0x52c45849eb81a2) (w 0x10f41ac88589163 0x1404260842893ff 0x281e21e8a208853 0x33448782fb118d)) (q (w 0x12fc2b78c150a42 0x91c0bc89b8918f 0xdba50dc4b71373 0xdbe12381790e76) (w 0x1a1250dc3ff1435 0x22c0ad49ed93da 0xa1407180e11be6 0x17342448a6c81c3))))) (q (q (q (q (w 0x223452c85c882b7 0x24a2517c15b05aa 0x95c42c80e107ae 0x2cb21ebc0b30522) (w 0x16fa494c247096a 0x17c448d4a458886 0x22c240840e9237 0xffc1a885d68903)) (q (w 0x2cc148858286a3 0x42c08984aa8b07 0x1afe35f83468217 0x314c029857100cd) (w 0x22861cc88a080cf 0x10744bc809f0fb1 0x10aa526cdef1ac2 0x27cc4214a5b944a))) (q (q (w 0x270469549f38fe6 0xeac0b44a5f8ba6 0x26ba0b4c05900aa 0x2e843eb4a61943a) (w 0x3c56f4a638fa6 0x27be2b789ee94cf 0xef227ac26909e9 0x12d438a43bd8976)) (q (w 0x1ad625a86b48e2b 0x205a526c4171499 0x3c02d420d841a 0x1256007849480b7) (w 0xeaa534cdbf1b79 0x52463d4a6d886a 0x154c2a8886094df 0x118c51b45178a2e)))) (q (q (q (w 0x264462082290c4e 0x310444242298476 0x150c2a085891322 0x133c0b988ba8b13) (w 0x10ec3784a7396b6 0x5ec5f9443b851a 0x2342378c54305a2 0x16540aa8b2f0a86)) (q (w 0x1a4430881871a6a 0x1d9c3b489f11486 0x1e442e987630eca 0x15543f5823b0eee) (w 0xa9e153881c91a3 0x9d253ac4b51371 0x34ca53cc59b09ba 0x313a53fc44308fe))) (q (q (w 0x141c1c08dc700b2 0x205c0578023088a 0x24440843818526 0x255c19d81810702) (w 0x1d8c4f885550372 0xe0640b881d14be 0xe042f88b6f1021 0x153470044458526)) (q (w 0x61c5764a859032 0xe042c887eb0a86 0x54c1f787d7192a 0x12ac253815902ae) (w 0x2d043bb87af0f22 0x2a1e40b881d0aaa 0x2bb430f8c831589 0x28342a185951026)))))) (q (q (q (q (q (w 0x34d411d81870306 0x1e441c087eb080a 0x238c40887770f5e 0x11e40dc833b1682) (w 0x290c3b38691150e 0x174c3b189f10eca 0x60e40b881d0aaa 0x2bc2b58b590ff9)) (q (w 0x1f5c46880911026 0x238c34a88110306 0x15542e9876313e2 0x1f5a0c1c81d102e) (w 0xeda0dcc0910bc2 0x2044528880f087e 0xe6c6c14381902e 0x11fc1c08813086a))) (q (q (w 0x20440c18815007a 0x2fc14a4183903a 0x10721c0c43f0b7a 0x238c0d882670186) (w 0xddc356866f0d12 0x204c1ff815b058e 0x2a141c0857f0ede 0x205c0c1800f102a)) (q (w 0x1fac05f88110476 0x60a1c0c1830be2 0x24fc11243b78be2 0x1dbc247866d02b6) (w 0xedc57b8a850ffa 0x205c40883810fae 0x204c16687d6844b 0x17c42dc8b310886)))) (q (q (q (w 0x205c112880f0a1a 0x60c00788151022 0x276463c42258fd6 0x17a438d89028703) (w 0x226c057854b0bce 0xffc1a0841f0dca 0x3c40a88131a82 0x203c3fe8445102e)) (q (w 0x20440c182251942 0x2be11288110122 0x2ba1dbca35101d 0x56a057c1830be2) (w 0x17a4202c2db18e2 0x1ba42a588190c22 0xffc63c8a3b0366 0x16f43eb84351026))) (q (q (w 0x3c40a84b51982 0x17c45ac880f051e 0x20440c18225015e 0x266463c40af902e) (w 0x6ce0a78a108307 0xf0a112c43d0b05 0x189c231444599ca 0x325470f85970aba)) (q (w 0x247466e448f87ee 0x2bc37c87d702b2 0x2474396456b87ee 0x15ac2ad835f0f4a) (w 0x32c41b184208ad7 0x1dbc04080950362 0x12bc0a780e501c6 0x1cfc14889ff1026))))) (q (q (q (q (w 0x1be422187eb0052 0x38e1af8811015e 0x325407189890fad 0x238c477869117f2) (w 0x1cdc50c866f0d12 0x1ebc3c887310e5a 0x20442b583f70eee 0x221c12f85fe81c7)) (q (w 0x193433a86110196 0x39600d823b02b2 0x3943838bf9091d 0x1ddc3d787910fd6) (w 0x121440c40e587ee 0xa3c4778a03136a 0x16dc25787fd0df6 0x39428180911026))) (q (q (w 0x2bc3eb802702b2 0x20442b583f706be 0xb1c18c40e581c6 0x123c2e782ed02a6) (w 0x1ebc3c887070c22 0x8ec2b584750eee 0xfdc3f58a370a6a 0x204407286f901c6)) (q (w 0x1e4424740e5815e 0x3945fc87770f5e 0x20441fb856b01c6 0x254461881281c7) (w 0x1ab434a82ef132e 0x27da072c0af1322 0xb4430e885f030a 0x1ebc3c88b25062a)))) (q (q (q (w 0x1be43f5823b0eee 0x310a0a7c0af1022 0x97e1f7855b148e 0x120c11d80e5029e) (w 0xa443f58a650ffa 0x204436e85d10df2 0xb4410740e5815e 0x184425785ff165e)) (q (w 0x56439b87390d22 0x14041bd414f8476 0x1ec2107c0af087e 0x238c40c83ff097e) (w 0x1bfc2a5854f102a 0xecc257859509ce 0x204c0a7820f07ca 0x69c11d802507aa))) (w 0x2bc28087770f22 0x53e3eb8159087e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1677910021),(2,762594035635239512289803632644),(3,1841990940500213764),(7,2089179),(14,145138219417609),(15,7646740798518372369754638820360196),(16,145140367032329),(18,11275534473),(19,13423018121),(20,13423149193),(24,15906611389),(25,15089778950057228369924),(26,8781708634412069314734),(27,1148520721666203814),(28,69825163034683),(30,16712024283),(31,1053942379637596214),(32,13691617436),(38,14942214005766452543494),(39,113262516822174),(40,9150409311109021220904),(41,13825851550),(45,9445881512302566924471),(46,529895767727392498004994080920),(51,71032952232065437472727198),(52,1252047979033092119),(53,1148521271623344298),(54,1117021365415403702),(62,136904634491092),(63,3357699267572028088339),(67,153933574250518),(68,1243008891927830546),(72,136903627808937),(73,9187302805307043135638),(84,10256632915856673923090),(85,10256777031044749778962),(86,10256777044239291965458),(87,136904634220602),(90,32439284269076),(92,117658147291287),(94,14905230445627425775650),(96,1724912746170343449),(99,18791727109),(102,9445881512852390068410),(103,990909029164458135),(104,75264192600717190279798952),(106,199018987479114),(107,1042376646128207530002818924548),(109,569483248557709473859642834972),(110,75264192600693548632055944),(111,196819494035503),(112,534854479060404833483702321288),(113,616550359300623328430300545052),(114,616554894949432928002822848540),(116,23622918169),(117,1396146124410331167),(126,77077839584549566758142111),(131,470965917450381615364382445435432260993030),(133,23622819869),(134,23622918173),(138,126033911165968225795260436),(146,129207448936637),(155,15975290227836303171606),(156,130857454854359),(157,7969822187946138304648),(161,76773726363573865208463530),(162,122608030015637),(163,1396232444931719190),(167,5050847414521386816607474820653084),(170,193520153632793),(173,140753260683452),(174,10805821592),(180,1148547111958536367),(182,124825206662251983023669283),(184,188179278826214023874459254788),(186,1144045709810909342),(187,13208620918393862373446),(193,1589827299418234953),(195,1612358492499599401),(198,196819493969955),(201,10846928735012546469922),(202,10847144907794660253730),(203,2068998914540794743476858210353158),(204,1121514518205505689),(207,193134968324319696343904960528),(212,23892639749),(214,188421),(215,128656283115592),(217,9187446923242824073249),(219,255039223659079492821659549700),(220,616558521726963843231702794295),(223,199020128329802),(224,14698578046),(233,6369414459848786694579663816376346),(234,1441268439192158268),(239,8633932013241554550938),(241,1342104578082299938),(242,1725005115348213830),(243,23891632196),(244,202317522141229),(247,175929175818285),(248,128452353101016640017219620),(249,8781690619464139595927),(250,1441268439192158267),(254,233653469503535),(255,15906250926),(256,126456052408487),(257,1941669),(262,11806952137355204690022),(264,69953199399242806459587456653116620804),(266,11806952127454230577184),(267,175925887361063),(270,126941269622481847776002086),(271,463903750927867945),(272,70126183868684796863742088),(273,8707723493685574607012),(274,75263565325835445680275609),(276,500948814809634285127132572980804210180100),(277,7181246505),(281,193528275206296),(286,1540281106178695193),(287,11879694508),(288,11879694504),(289,1035920280654798950),(303,69824290471984),(309,1058467972921122975),(310,1121517817478733993),(317,9187518998431061581976),(318,465520734965643749987776130751317894283268),(320,128654135631912),(331,11275329595),(335,23891599365),(338,1441268440266637372),(339,102263037837370),(341,2089303612203088261587729672962052),(342,128658296529007),(344,140203303690447),(345,1044962122311393487),(348,954865387798986788),(351,846779546229661850),(357,14499483149046451929092),(358,3800439154583913439257),(364,567647814387152177130372270150166603939844),(384,77077581330124838779936937),(385,8781690619463602692265),(386,128108608241831),(387,1121514519010992287),(388,1121515067961434281),(389,1144051208040030334),(390,1153042465181704379),(405,111063963566259),(408,178125984563269),(412,252553672137058329290067722244),(418,1468220762757857351),(419,1468229558850879559),(423,13208985778141923311654),(424,4685936915517463314482),(430,11584929111147557642266),(432,8523276310),(436,9445800447508469153978),(439,441397847486029865),(440,139654017663206),(441,202317522362413),(443,11806753960271714664496),(444,20670013460),(445,8560329700476706226377),(447,109961363914785),(448,3800443660383503851552),(450,112161730027669),(455,70126183868684796863512613),(458,122060287959241),(466,23622950981),(467,23622950944),(468,1697913690542153753),(469,122609909481630),(470,202317522116677),(472,128452353245149422426865732),(473,1712331),(475,12987408650077754310681),(476,8560262140983932141704),(477,8634112154477198827590),(478,13355929156956256428111),(481,9187537021625664159913),(484,1892530),(485,1153058409308160169),(488,1148549312391405783),(489,195720318345284),(490,9187518998433075110024),(491,616559429491437888107554603161),(493,1121523315305275561),(501,1477237307928551432),(502,636378257441902125869734109334),(505,180325074935878),(508,14027440332),(509,1333167755557814310),(510,14027423944),(514,11807069257885631897625),(516,25637150847),(524,61146719136105276991235381212508897284),(529,1148554809748136137),(530,972895730502394009),(531,23891632173),(532,136904701567177),(534,17115291237433247915540746219387142148),(541,968384433085554841),(546,9187537021626872160425),(547,463921345261658185),(549,812112847091835652280317968417),(551,77380439969831100628926632),(555,3448953),(561,1747456580682645508),(562,500954132330151616249995368688034422767620),(563,1585384726779887702),(564,409875398806200345),(567,981884782848458815),(569,8043744286523381202967),(574,121510733455532),(576,986407079945412761),(577,139650460467263),(578,1121525515335098537),(581,1153061708111732923),(583,61147063865267412328170725057044201476),(585,10330996419976038088712),(586,9408961000903954751578),(588,1148554809681043643),(589,139652943790294),(590,1153058408234655913),(591,176477790928921),(593,119861130461267),(596,58827831894057),(606,1053964920902049951),(626,69825565704247),(627,986407079945781400),(628,9408663732542290206870),(629,1053944575909773375),(630,1040455772294160580),(631,1148554808472821913),(633,71939794188723605458084010),(634,1053912138437353527),(645,66527634784335),(651,492746814049863046870769224268059196309508),(653,128655075074102),(656,1153061708111864030),(658,117661972283475),(659,1053944579600760895),(670,13355938164155175510058),(671,1720492717614555222),(688,3210102807979062722585),(689,118478825963314075041660934),(691,117572721930475793989894150),(693,75263491421725421375922234),(694,2555858464789129534723152861593606),(702,1076488969238724799),(703,1153061708111732919),(704,579420621525194981313782145074),(708,53171371448757145156908714162353389572),(713,1589831148849725488),(719,237501088940082),(731,69824827285529),(736,9445854489604351402137),(748,69826370822170),(752,7896044202901260132377),(753,1720514711068786742),(754,127007150645444),(758,113812272791734),(762,202867143884836),(763,130307833028780),(764,8456454161),(765,4685968424769788723238),(766,1787947744971767812),(767,175925887369241),(768,1805962143481249796),(769,1823976541990731780),(770,14794631044877875544068),(771,11806163931544514986007),(772,8121049124),(773,8191322751510791831704),(774,972894630655000728),(775,69825162977339),(776,3547457),(777,8523395679380804190360),(778,188022327492615),(780,3252489),(781,117107921231941),(782,14499483139698522718212),(783,14610163604140780027908),(784,14794640053176776130566),(785,10134478903),(786,129660688624812113319378964),(787,14351918195407746891782),(788,15839232093),(789,60479314141225),(790,129207381754012),(791,15237289845655253237782),(792,12214804485),(793,126034501605920164077453380),(795,2285845),(796,1787944446839660562),(799,3252503),(800,792306107919848610660456906756),(802,32987496521733),(803,3449113),(804,8053252101),(805,14764843069),(806,3547417),(807,3186971),(808,3615931167705336832038),(811,233103042428978),(812,231453774987314),(813,235302065684530),(814,3514711),(815,3514715),(816,13209309965288223506479),(817,1071985919098577069),(819,12617359453),(820,572017631923200022),(821,120411020501144),(823,3449129),(824,3481929),(826,3547433),(827,471004797551795051269885357659546206650372),(829,435579043755315770397467999636953747382290),(831,8744747601617900372123),(832,3383643),(833,3416379),(835,120410819035284),(836,3449141),(838,1585393526094626918),(839,3547445),(840,3514721),(842,3449143),(845,3547447),(846,3383611),(847,3416411),(849,229254751731762),(851,1071985919098699949),(855,3023169),(857,15168127158),(858,1657521482702315599),(860,3219781),(861,3252549),(863,1751956335375220807),(865,1925298),(867,139651869827254),(868,122608902586519),(869,3449161),(870,968391031161823382),(871,3514697),(872,3187019),(874,414381199336071193),(875,1441184870067265577),(876,20670013481),(877,1121523314298650777),(878,1121523315104096440),(879,3210102798083793805337),(881,414371302053740569),(883,74962182506741867878875302),(885,118761551593629),(886,1067474072463122637),(888,23893278765),(892,1121523315103834265),(897,170428262178838),(898,140753193631930),(901,9408686257138100986029),(902,66527702081604),(903,1558330689396105298),(906,495455339551318057),(908,1896075923175522342),(909,1153061706232447158),(912,70125556755956282309288089),(913,3416427),(915,3481963),(916,1387228543272566843),(917,1121523315238051993),(921,3023201),(922,1387225244737429554),(925,227055728476210),(926,195720318378052),(928,9187532492732100952104),(929,1630362445917511754),(930,210019204644991),(931,69826169856038),(934,28186763326),(935,70730499380199700800520388),(939,1544782505105088537),(940,1720514707846971446),(941,33249260510084283572494386),(942,1121524415823077435),(943,12618036865012607672345),(949,25636626479),(950,900767758927708167),(951,102265856147493),(964,231453036789830),(978,13577704460441560662074),(980,1585395725117882474),(982,20805238791),(986,196823789453415),(988,572007186294095894),(990,77077544414126391281918121),(992,981897980142665818),(994,999917329072120009),(996,1630429523173269578),(998,1148544913472209071),(1000,19865600017),(1067,8560329690579088072873),(1068,972895730301067417),(1069,130857723322565),(1070,66527030820914),(1071,14462598659850004201478),(1072,193132550029958606017521565700),(1073,255039224175588326885526994948),(1074,136903896236219),(1075,1121523315708190921),(1076,109409527881815),(1077,1067482319874220235),(1078,15906726044),(1079,4058770141607283581001),(1080,4899282969),(1081,66527836299302),(1082,2809977),(1083,3383607),(1084,3088695),(1085,572007186294161470),(1086,188180185409898270404082974724),(1087,129758144454826),(1088,1751918947952803844),(1089,196819762864166),(1090,1582216129875072045039775274549252),(1091,1333105624627839001),(1092,1144050657008746559),(1093,8781708649255677542556),(1094,130307900022971),(1095,118210789105823),(1096,15772475570),(1097,11437445230550093021225),(1098,9187523510826781974664),(1099,3481957),(1100,1148548761293119647),(1101,3481959),(1102,2941239),(1103,33249408106538926319484966),(1104,8671010166567828144300),(1105,129758144463067),(1106,66527030706212),(1107,8523817019),(1108,1121523313090568328),(1109,38387453542908282603651134),(1110,17181548747),(1111,169328817659940),(1112,8560329705974935437503),(1113,3383659),(1114,199018987479082),(1115,1396163717401862169),(1116,1121515067961319577),(1117,1769933346462285828),(1118,195720318345252),(1119,3383655),(1120,3800470670434248237076),(1122,3449209),(1123,77380661353286779440382120),(1124,1414163272303042586),(1125,1558366973212639306),(1126,1540287703517159503),(1127,3252551),(1129,1143997876356890648),(1130,1144042958414012440),(1131,3383639),(1132,968391031363125319),(1133,1040449725718405270),(1134,20669939717),(1135,20671053829),(1136,3252519),(1137,3449175),(1138,1153058409308037273),(1139,13208364209366475857993),(1140,12961514573078116618493955377354293252),(1141,3088753),(1142,8121049156),(1143,3383679),(1144,25301082174),(1145,25636626463),(1146,851234210206638116),(1147,23622975517),(1148,8437737437064202232645785816793092),(1149,9408961002557383819454),(1150,3137657),(1151,986405430141468826),(1152,1153051261610393804),(1154,139650460008499),(1155,16624574878776999966588936),(1156,3137833),(1157,1153058408234655928),(1158,1603418372179566597),(1159,140754603065503),(1160,169881123831858),(1161,3481897),(1162,69826236997680),(1163,855786745887121558),(1164,13578244850610369708080),(1165,9408961000357420925096),(1166,27717001295),(1167,1860056470931521615),(1168,8523817022),(1169,1148544913472184495),(1170,8523309097),(1171,5192928277475956797890496989569083),(1172,15385557452098179096617),(1173,2629943),(1174,981886981871714367),(1175,25636626487),(1176,170428463505446),(1177,170432825581606),(1178,990910679573176521),(1179,3514649),(1180,1144014364870098985),(1181,3416421),(1182,8523817070),(1183,3416373),(1184,2302073),(1185,109416420787294906291683370),(1186,8560329705973257519272),(1187,8486186866133690556440),(1188,8120926281),(1189,8560329690579020964008),(1190,8781695141208057897161),(1191,1035944475011383378),(1192,1144034166481862739),(1193,572013784102199369),(1194,8781695141208057634985),(1195,196821105041446),(1196,196819494158374),(1197,196819964190790),(1198,196821105041478),(1199,111229809381584671976816743),(1200,66527366266918),(1201,981902378725433398),(1202,441397847418920998),(1203,128657088569455),(1204,23622918176),(1205,169328481959956),(1206,1878129702909657138),(1207,210015244214327),(1208,1144051209113419862),(1209,70126220762173494508462216),(1210,1153051261610393786),(1211,57491281263333675548262985215131041796),(1212,1540287703248683081),(1213,846779546229620799),(1214,235302065684539),(1215,1148544913002389679),(1216,14315015698961427202052),(1217,8781690634857973596329),(1218,20670013476),(1219,153933305790472),(1221,175925820317728),(1222,175926021677081),(1223,169328750338073),(1224,175925551824927),(1225,210015244607591),(1226,170428463505430),(1227,170430141227039),(1228,2892119),(1229,188573157048379),(1230,175924880646176),(1231,12101455969506814402628),(1232,170427993604118),(1233,1441321209710395437),(1234,17780270328602092265278209970992627716),(1235,206724830511158),(1236,1603340847549096009),(1237,9371999949412451016790),(1238,202317387866160),(1239,202317522370633),(1240,1121514518205505662),(1241,1153050162098766010),(1242,25636626539),(1243,140203773485214),(1244,486442641329152041),(1245,66527702040612),(1246,175926021685273),(1247,1441221703773937689),(1248,25636626491),(1249,128657625940125),(1250,1441244249936347195),(1251,1121514518205628585),(1252,23623073865),(1253,202317522370601),(1254,130857723322538),(1255,1540278906819895321),(1256,1071985919098437788),(1257,3088727),(1258,571990141716267044),(1259,66523809259540),(1261,414378999977271321),(1262,14610172612439680614406),(1263,162730472685576),(1264,8120926233),(1265,441400597741617202),(1266,1148554809949610199),(1267,172627486793754),(1268,1612349146650828835),(1269,9187523510828929720488),(1270,20737679415),(1271,1148547663124029642),(1272,3449191),(1273,569518310727121939144888475698),(1274,1724912745834758166),(1275,69822679760934),(1276,33249260510079333622497321),(1277,13208364209366475661353),(1278,8523817063),(1279,1121523315238166681),(1280,139653681111143),(1281,70126220762173494374244488),(1282,25636626535),(1283,1148554809748152473),(1284,195720318345257),(1285,15385557452097843511332),(1286,968391031162069145),(1287,140754602672239),(1288,9187446923243293974664),(1289,1400997),(1290,24763924560),(1291,1153051812507123899),(1292,3449189),(1293,3984978655115009777705),(1294,3137905),(1295,8523702345),(1296,140204444549336),(1297,71335294344902343942168755),(1298,140202699579566),(1299,69826169618494),(1300,175925887311897),(1301,235851418828832),(1302,25703448601),(1303,140753260683451),(1304,15168135351),(1305,193520221159449),(1306,193520221102105),(1307,202317387923497),(1308,4058747620859629420614),(1309,4058747620859629420617),(1310,23891632169),(1311,1612349146651091017),(1312,1548453),(1313,3481969),(1314,1121523864859771033),(1316,968391031027605652),(1317,140204444598494),(1318,103371643980144692064608338),(1319,69826371182662),(1320,69825901289545),(1321,169328817692708),(1322,139654017630367),(1323,8043757814362546061384),(1324,14832804012),(1325,1148536666665304238),(1326,15705358435),(1327,210022157467775),(1328,210563859578953),(1329,11806753969073981734936),(1330,12483739699),(1331,140203772371034),(1332,487301465229098893246622316507732029603844),(1333,170428262178854),(1334,9187482970735567814814),(1335,1076489519061786775),(1336,1540278906820108367),(1337,14500744182777887375364),(1338,486445390108221481),(1339,15906717853),(1340,11437445250892131917846),(1341,8523251547150365376681),(1342,13135541006139197554724),(1343,1121516718034206873),(1344,8523817067),(1345,196819964190758),(1348,1058470171139162308),(1349,7969898771128894758983),(1350,140753260732629),(1352,8670825501939333439642),(1353,1148547113099706558),(1354,963886878690828311),(1355,121510330605755),(1358,15705210989),(1360,1396146124410462255),(1363,990909029164482712),(1365,188022595969094),(1367,1071985919434211494),(1368,8707854111820140208284),(1369,130307832791211),(1370,1058450378587521197),(1371,13691756731),(1373,69826169520169),(1374,9187518984687434784937),(1376,140201558532283),(1377,1396149973305188390),(1378,188022595969046),(1379,126458199302230),(1380,15436775523),(1381,30830375736082308503060484),(1383,17181671533),(1384,13355938164705535516714),(1385,3652793136153727483908),(1386,1270046982970499095),(1389,206724830806106),(1390,572016533485207614),(1393,1153058407294886041),(1394,2883601),(1395,1153058409308414153),(1396,1153058409308397769),(1398,24482445145825900224364548),(1400,1148554809681027273),(1401,4161232937),(1402,1845887458651552692312483112730628),(1403,1153058408100192409),(1404,6247130727354003556431248312287236),(1405,120411020501140),(1407,17047027771),(1409,990910129816936596),(1410,544994385696800818),(1411,3137857),(1412,69823149604889),(1415,4683302147832440875226235008871917653831237636),(1416,128656283091025),(1417,202317522141225),(1418,15121652085187000624538223610226065412),(1419,2679109),(1420,169328146489385),(1421,193520221134921),(1422,193520154026057),(1423,990910129817288857),(1427,999917878961954969),(1428,999917329071923353),(1430,15385557452097843511337),(1431,175926021529625),(1432,1153058409375523029),(1433,14647124667723489001476),(1435,990910129817329860),(1436,3959873577),(1437,128657222639702),(1439,1769930048330178578),(1440,24696963149),(1441,12101424440460393652249),(1442,21475319839),(1445,128657222557782),(1447,136355146301539),(1449,169878573359129),(1450,1873523836016967716),(1452,1121513418693992617),(1453,1769969080590188548),(1454,1540292101295194191),(1455,11806817010670994260027),(1456,188022327042067),(1457,83570937184261),(1458,1121515618521759768),(1459,193519348686880),(1460,9150639029325103300719),(1461,188022326992915),(1465,1477228511835529224),(1466,126458065313903),(1467,578493317627761946534930953163900851453958),(1468,12101964876264102830088),(1469,2629947),(1470,990909029164490907),(1471,188572821504050),(1472,10403119253),(1473,19864559623),(1474,8781690634857772146863),(1475,1261055728110739476),(1476,120960977551519),(1478,1558295504352665629),(1480,23622557717),(1481,175930383753241),(1483,23623073869),(1484,8523309081),(1485,23624130633),(1486,231454110531634),(1487,1042448884796196915239958757426),(1488,175926021677097),(1489,2892123),(1491,1765458338164310087),(1492,21542985790),(1493,13356478654934936109130),(1494,2892097),(1495,1243011640975335442),(1496,120411020501188),(1497,120960776315083),(1498,342297763620593673),(1499,1121518367436087494),(1501,126456656478375),(1502,1878059875398467634),(1503,116561655693464),(1504,24696963089),(1505,233653603762249),(1506,58829375422505),(1507,8523702340),(1508,210022426263679),(1509,1896075923175432265),(1510,1071986469458690247),(1511,7181131817),(1513,175926021685295),(1514,10183012588691168362517),(1515,66524480421908),(1516,990910129817362633),(1518,169328817414163),(1519,9187518980837935972488),(1520,1396146124410445846),(1522,1148544913002586302),(1523,27985068067),(1524,28253503523),(1525,486442641329258546),(1526,178125917454405),(1527,279256165601640484),(1528,231451761541156),(1530,963211045192985788600021024774),(1532,23622975519),(1533,1342104577746755623),(1534,66527701835824),(1535,66527836340304),(1538,990912328102273181),(1540,1121526613773295805),(1541,8523224525002509721750),(1544,120960977592474),(1545,1121515067961442473),(1546,1153061708111863998),(1549,162730472685604),(1550,233648972677156),(1551,1153058408301404313),(1552,1153058408234295449),(1553,28790358048),(1554,1751954682080706564),(1555,102266796236921),(1556,1004406083547381919),(1557,66527702040617),(1558,544989437089210418),(1559,1396185707164614694),(1560,1062978720179380399),(1561,20669939757),(1562,140203773452446),(1563,1585436398524448797),(1564,13578199813512034140207),(1565,103915862737067),(1566,1787949394239209476),(1567,21475344413),(1568,175926021586973),(1570,1458275),(1571,1540278906819895327),(1572,66527634800690),(1574,11437553313092523515929),(1575,8560118008201522495624),(1576,616566079247609641456335503534),(1578,1121523315305283753),(1579,544992185868279881),(1582,169328817618979),(1584,1044962122311262411),(1585,1585442998010216480),(1586,14462490573459618586658),(1587,1148548761762881719),(1588,12819243180),(1593,1053952275243008106),(1594,9408807852129016660127),(1595,59380540596265),(1596,1540287703517159497),(1598,1261055728110739475),(1599,20669816852),(1600,1540278906819698713),(1602,1148547113099509926),(1607,1387235141550932070),(1609,995399983804268701),(1610,193141617527008043445176549380),(1611,1071983720075550886),(1612,169332106354748),(1613,23891640325),(1614,122607761555607),(1615,1044962122311213222),(1616,1153058408100339881),(1617,1121517267924459716),(1618,3137883),(1619,945889565199456730109604151368),(1622,1153058407294886057),(1625,24482998557155310765654020),(1626,4685914397519326462002),(1627,13909817926201079382052),(1628,124809335472341),(1629,124809335447700),(1630,128653061865505),(1631,1441272834487590974),(1632,1153058408100077721),(1633,130857387614374),(1636,129207516233947),(1637,11437553330685045260313),(1638,11437936188887758004327),(1639,1540278906819960863),(1640,14094852773211485650975),(1641,1333105624627855385),(1642,169328817659924),(1643,195720317820963),(1644,8120827936),(1645,911156512862990829618930515977),(1646,27649507360),(1647,8120770585),(1648,9408915964910835785879),(1650,1040442027123564713),(1653,77076954059755491511574681),(1654,118761551593624),(1656,140201558532279),(1658,7382851625),(1659,130857387475110),(1660,9408879927317589729454),(1661,105015575642279),(1662,122106156644342787438133278),(1663,8523395679932774727833),(1665,8117526766913092812850),(1669,129757137699003),(1670,1603410124566347844),(1671,1153061708312797359),(1674,11806952137353191014462),(1678,1062978719843868847),(1679,139652205330600),(1681,1117021362931138618),(1684,94909827262544455701856282),(1686,71939277553796449545289926),(1687,9187478466035421986971),(1691,1071985367463542883),(1694,131406606360750),(1695,1153061707239121071),(1697,1153061708111864023),(1698,128657088905326),(1700,9187528014428355788997),(1702,8707921672961711890605),(1706,9408879933363896836265),(1707,6369444169503699261784691501563908),(1708,1720501513976463487),(1709,1062978719843958959),(1710,116560446873659),(1711,12618608891993601409106),(1715,103371644043178590817894455),(1717,990910679572783257),(1719,1035930177400258623),(1720,1053944578661408874),(1722,900822188578897983),(1725,1035927976698961979),(1726,130857655902378),(1727,70730646769477211386249275),(1728,1121523864993865881),(1729,8117553799512148492474),(1730,128655344074879),(1731,210022157435007),(1732,495452589698654256),(1733,103371644043204984465670198),(1734,23018995744),(1735,58829375463465),(1736,1053968764762898500),(1737,1603381534177189939),(1738,15772106934),(1740,1053942376886517823),(1741,128655075156022),(1742,69826370994224),(1743,1720503712730833002),(1745,210022425870463),(1747,14228455461),(1748,118761551306910),(1749,1720503712730832999),(1752,202317522362409),(1753,954863187835805735),(1754,14228717649),(1759,196819494387719),(1760,195719647174733),(1763,8560262140983932133512),(1765,1950175198159503420),(1767,117660227125299),(1771,3615931167705068355622),(1772,7010609527555859275949),(1773,227055728476219),(1774,1243039128766054421),(1775,128658296529017),(1779,210018935758907),(1781,34088820293673),(1784,77077655112609079869554862),(1786,1053959971824058454),(1787,66524413313044),(1793,23891599405),(1794,1445781935498248251),(1795,69823149596697),(1797,172627285237786),(1801,1144006672785457259),(1802,136902687924377),(1803,128657088438375),(1804,202317522370607),(1807,61146719064304150249773517953772339204),(1808,15772115127),(1809,855786745887121574),(1810,175925551816736),(1811,12987949109529419816992),(1812,15503679671),(1813,860257355198947366),(1814,972895729562869913),(1815,140204444598462),(1816,1657434625310310508),(1818,130306356609221),(1824,70730646706404276883505207),(1829,1387226344249278523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d6404885e10ff9 0x3943eb814f0fd6 0x38e40880e3101e 0x173460480cd0e09) (w 0x20442f884750b92 0x21b445140e5815e 0x40423c8815007a 0x1be40dc420f88ea)) (q (w 0x228a0dcc81d015e 0x11dc40a803d08ea 0x39440e820f01c6 0x360c5c48a6c85df) (w 0x151c4508cc90736 0x11dc40a803d05de 0x39440e820f01c6 0x38e4088475015e))) (q (q (w 0xa9a072c4430119 0x277a107c5b70daa 0x19bc30880c90c0e 0x28d437f87070c8e) (w 0x204c1ea880f0036 0x38c057823b041e 0xa9e3eb81590fd6 0x290c30881850451)) (q (w 0x24bc3b2876913ee 0x1e443b789d505a2 0x8ec53287770f5e 0xba405786f90fd6) (w 0x203c2b582ef8ffa 0x20646a188c68633 0xc6440e85f10456 0x203c05786f90fd6)))) (q (q (q (w 0x8ec12f82ee8633 0x1fac2f8881d0906 0x2bc18c8ae90df2 0x14d45e684fe84bf) (w 0x1e944d681810a96 0x1c043378a4307f6 0x361425384bf0dfe 0x8ec2f8881d07ee)) (q (w 0x203c3f580e3015e 0xa4457b86dd05df 0x97e05786f904be 0xddc40e82d3029d) (w 0x221c4078ae90be2 0x97c3eb80af0476 0xeda0a7c6110cea 0x97c3eb80e3087e))) (q (q (w 0x152c2e9881c8633 0x140457484f90be2 0x38c0578a35101e 0x206425f825f0fae) (w 0x1c4c3838769147a 0x16f21b1c0af029e 0x168c13b86dd05de 0x28f418c8819097e)) (q (w 0x2bc3f587130e0e 0x1dbc3f58363029e 0x53c15387fc829f 0x1ff20a7c25f004a) (w 0xf2c2f881b91152 0xa3c013814f015e 0x204c10787fd16b2 0x97c3eb80e30122))))) (q (q (q (q (w 0x332057c811029e 0xa4436d40cd9a86 0x53e2b488e681c7 0x13520dcc075175d) (w 0x83e4c0846302f6 0x2ba12fc14101fd 0x5e448342a795fe 0x138c10c84de85df)) (q (w 0xc661ff8c808433 0x28c21b1c09511b1 0x140c4aa4377897e 0x364c1238808876f) (w 0x158a1e5ca190cb2 0x48416044d58ab2 0x5641fb856089c7 0x17a417d8a248ac7))) (q (q (w 0xf9c25345698bce 0x14144aa43e788ee 0x23cc2b385d28ad7 0x160e28289728acf) (w 0x14ca2f0ca351055 0x153441343d987b2 0x280442745e7904a 0x140c11587fa8c0f)) (q (w 0x214c30385011056 0x17c401e89b28dab 0x28d45d689c48e73 0x1cfe6398bcf0fa6) (w 0x1cfc3b7cbcf0fd9 0xb6c382847518e6 0x17c471782f9015e 0x1e965e787f48e7f)))) (q (q (q (w 0xb245f747af8a9a 0x1ebc6f587f68f63 0xb6c39f85010492 0x152c71782f9015e) (w 0x20f465e83808e7f 0x20ea1c0c54d108a 0xf42f38381124e 0x292c2f88d0f144a)) (q (w 0x152c71782f9015e 0x17c439c870508ea 0xe062a58e2f05f2 0xe0209bc09d026d) (w 0x17c439f8cad0a06 0x1cfe70b88308703 0x140c419822b0fdd 0x1dbc41347af8e7e))) (q (q (w 0x2bdc39f85030f5e 0xbe4057838115c6 0x152c36a85f11c5e 0x20f411587f08703) (w 0xffc4dc476f9042 0x30f23d7c4b70a6e 0x107426789dd014a 0x1cec32e8709188e)) (q (w 0x1e9c3c682470cb6 0x14dc25b87af0ee6 0x17223d7c3ff0aa6 0xf2c29a86ff1736) (w 0xe0436a85f11372 0x9c460e86968797 0x91c1e58d370302 0xb6c3d787f702f2)))))) (q (q (q (q (q (w 0xf143b783ff07ba 0x292c28185010756 0x152c71785f1121e 0x8ac3f443cb8daa) (w 0xe0428183cb1012 0xf2c24a88448797 0xf2e36a8503007a 0x20840d78a1b0ffd)) (q (w 0x125641188270fda 0x12523abc7570479 0x140c1c0803d0796 0x8b466143cb8a02) (w 0x38bc52583cb144a 0x1ea2116c54b0daa 0x1ce21e5c68d0a9a 0x15a4116850d0122))) (q (q (w 0x1dbe2a586d50be2 0x16f23d7c54d1afd 0x1dbc2838439052a 0x1dbe36a85f10702) (w 0xb246bf87af0f49 0x2bc1c0876f1842 0x1b542a585f10ad2 0x162453a476f845a)) (q (w 0x25e441385070fee 0x1a6434a865d0d5a 0x1e0c3ce8559078a 0x20f442283ff0f8e) (w 0xf416d854d1012 0x243c525876f0756 0x1b5471783810be2 0x330439f45898a96)))) (q (q (q (w 0x16042c488930fee 0x15344228809048e 0xe0471782db007a 0x152c2f8876f045a) (w 0xffc4b645818daa 0x91c41d803d1086 0xe042c088070ede 0x2f143fa4589845a)) (q (w 0x1f8439f884b1982 0x91c2c48693116e 0x210c41d880707fe 0xe04116876f0b02) (w 0x1b542f88e2f05b6 0x259c116c03d0a96 0x16062a788448703 0xd841ac8095085d))) (q (q (w 0x162622189ff1012 0x290c30882d10451 0x36643b2876913aa 0x1e0c3ce8d9f1012) (w 0x8a60bc823b0f8e 0xa0c04a82db0f71 0xa4412b830501c2 0x35c42c4883d0452)) (q (w 0x14040148c730886 0x1fdc1c0803d0b02 0x156c2ae82ad0a06 0x386116854f045a) (w 0x1be414882290fed 0x156c2ae854f148a 0x8a615680e112ce 0x20f459780910fed))))) (q (q (q (q (w 0x36643b485b70c22 0x31ca116cd9f1012 0xc640cb43058a9e 0x19bc4718be90356) (w 0x32ca0cbc17907fe 0x17fc257815511e6 0x65c35686ff0ec6 0x8ec18283d5107a)) (q (w 0x157426b87f7004a 0x1f1c3c1879d0ab6 0x8b41348cbd0b02 0xab42e8822911aa) (w 0x65e2a7803d12ce 0x6ae5ac80271151 0x8a446a822d032e 0x153c15685d112ce))) (q (q (w 0x1a4421f83ca832f 0xb6c68a86b11062 0x3842f885b91c5e 0x8a60cb86070a96) (w 0x15a440387571075 0xb6c2f8822900b6 0x3c421854b1c5e 0x8a63f081970c0e)) (q (w 0x16e411484430e7d 0x65c30380e10be2 0x16e42218e168453 0x65c30380e10be2) (w 0x15843a0422d8452 0x16ec2f38b11059a 0xffc3f180e10be2 0x8b465e800f108a)))) (q (q (q (w 0x65c30382290a9a 0x8b421f873e845b 0x181c07085f10b72 0x8a42a6883d032e) (w 0x8b45988832845b 0x181c2f882290a9a 0x1ea2114c19701c2 0x214c11485f115ce)) (q (w 0x8b63588691032e 0x8b416d898d015d 0x152c3f18e2f0932 0x281c0cb88530452) (w 0x8b60cb80e110a6 0x8ac3fd8091106d 0x3444a642ad9056 0xab411640d19362))) (q (q (w 0x3840cb822901a2 0x10d439c40d18a96 0x8a40688a210932 0xc8c20840d181c2) (w 0xf74525422d886a 0xb360cb8836855b 0x168414181fb18d1 0xedc0ce828f12e6)) (q (w 0x25442b0430597be 0x203401e83819082 0x9c3f38159060a 0x8a4070854b0df2) (w 0x65c41580d107ee 0x8ac42942cd859a 0x20ac16683cb8ff6 0xa4452242cd832e))))))) (q (q (q (q (q (q (w 0x28d4040861a8523 0x1b3c34880cb1686 0x6c0ac83f7126e 0x9e41ee84fc8037) (w 0xbfc0a585bb00a6 0x9e65258e2f0be2 0x11242d080d30125 0xf6c1db819d060a)) (q (w 0x3842a582788127 0xb0a069c2cd0452 0x2acc23a869f0e1e 0x12bc2e585cd0dfa) (w 0x5644de83f7058e 0x184434d88b70ffe 0x8f407487fe85ff 0xbfe17f87070dd2))) (q (q (w 0xc163ea82471bad 0xbfc52b85631009 0xcbc47442ff860a 0x1cf41378597137a) (w 0x286434a8a430c22 0x12bc37f87010e0e 0x14dc1fb824702b2 0x1e5c41087dd1006)) (q (w 0xbfc41e87bb0efa 0x3a43ef426f8892 0x3a43ee42ff94ae 0xbfc1ff83059042) (w 0x258c13886990d22 0x2394224826f0b3a 0x12cc2d081810342 0xf74159871b09fa)))) (q (q (q (w 0x52c1d58059078a 0x288471785f105b6 0x34c00785a51496 0x38411480d1059a) (w 0x22c471740d38a96 0x363c3fd426f9496 0x65c429880d0616 0xac41d542cd81a6)) (q (w 0xb345258e2f0296 0x152c070822901a2 0x254421185248297 0x3440cb80e10296) (w 0xb6c02e414b81a6 0x17fc5978181058e 0x19d430882571836 0x5e45e78713015e))) (q (q (w 0x8ec42980d1147a 0xc2c3fd80e30fce 0x52c0cb822901a6 0xf40a58279007a) (w 0x17611480e10a96 0x16402a83ab1245 0x34e14a86dc81a3 0xc041478ce514f5)) (q (w 0x158444a880c81c3 0x21043f383f702b2 0x24437c882b004e 0x384a0a5ce130616) (w 0x1740a589510122 0xf2a0a5c03d10a6 0x52c280882b0a06 0x27404c88608297))))) (q (q (q (q (w 0x52e0a58836832f 0x28ea114c9290e2d 0x244415884112a2 0x214c25d8e130616) (w 0x52c427805d007a 0xbd4029414b906e 0x10ba13cc2bd05ee 0xac621a8bb7193a)) (q (w 0xb363f388711055 0x6240bc892916a9 0xa9a180c84f05eb 0x14340a584bf1462) (w 0x2ac21dbc8370522 0x103404583cb90da 0x152c3314423881e 0x108c23a8a590c56))) (q (q (w 0x20ac25f8aff015e 0x52c41b87fb0886 0x1fec221823b0602 0xb341db880d106e) (w 0x2d4c36c42cd8ff6 0x9dc64f43018592 0x9dc1a6894484ef 0x12fc41b86dd0b46)) (q (w 0x9de16685010296 0x2bc71082f51019 0x1fec0a5823b15fe 0x20dc21f8277109e) (w 0x249440a4277859a 0x285c2e442cd8fe6 0x14642a981d085eb 0x11044b4882a876f)))) (q (q (q (w 0x1a1c5d888ff1702 0x21f423c81571092 0x1a4441b8d03049a 0x16a40bd81730ea6) (w 0x17dc1cf83bf1376 0x8141638ab7096e 0x17242e688530a6a 0x1e1c3d0847505ea)) (q (w 0x1321dfc8550f9e 0x1a9428b8515079a 0x4cc16282f30392 0x189416d823701ce) (w 0xa740ab8317063a 0x1462099c4b70a6e 0xe8c2a98603017a 0x96c099887d075a))) (q (q (w 0x914123824d04ba 0x5ec25b8537053a 0xe8c1db40bd82e6 0x30dc1984133875a) (w 0x19f435e813310fa 0x5cc0bd8603000e 0x1c8c49f85371376 0x1a443a88a430e96)) (q (w 0x23b425b85a90ea6 0xb1c23f85cc8267 0x100c1318849106e 0x1e8439d813300ea) (w 0x12dc14e87cf0f0e 0x16a43a5893f0e92 0x1c8c5218611017a 0x1d2c3a887530eaa)))))) (q (q (q (q (q (w 0x1e842d488ed1376 0x12dc29b87cf0f0e 0x2f62f983bf10aa 0x2f44298a2f106d) (w 0x73410e40bd8be6 0x8dc10b82df0aa6 0x4ce3aa8611118a 0x10dc2f0855111a5)) (q (w 0x22ec4a8843310be 0x1a1c5a284750822 0x1a443088d0300ea 0x4cc19686a30102) (w 0x2f5c3a587530eaa 0x16a40b988ed096e 0xb243e787870f42 0x21544828837103a))) (q (q (w 0x104210ec853017a 0x15b2092c40f024a 0x2ff44d78237079e 0xd9c2e4853507a6) (w 0x9761fb832d080e 0x97420984751291 0x24ec3e787a1024a 0x2d143a886711486)) (q (w 0x98c04087550c22 0x8740ad85110592 0x16a43a5893f130a 0x21544828837103a) (w 0x97641585f3017a 0x132422d8477041d 0x2dac39d8ad3184a 0xb1646b83ff1556)))) (q (q (q (w 0xb1442084330249 0x1f3c3c387a11722 0x98c424835f0102 0x1a4449f89850592) (w 0x1d2c49d869f0ea6 0xb1642a85a90e92 0x97416283330d0d 0x98c10e808102b6)) (q (w 0x16a43a5893f130a 0x215448282c9106e 0x2f605e881d0be6 0x1cea10ec3ef0a15) (w 0xcc2129c4b904a6 0x340a12ec347162e 0xb3c0e942c5866e 0xbce1f784a6859f))) (q (q (w 0x70205cc28d0171 0xccc30641c188fe 0xefe21f8c12876f 0x1462159c2b31161) (w 0x1e1443043cf839e 0x3443e44fd8f3e 0x105619684148a2f 0x3a22b1c8d70ebd)) (q (w 0x25c441585630df6 0x213c3f3880d087e 0x31e44cc89688b03 0x2d1453445899092) (w 0x263c5ee83f30aae 0x27c45e586111c06 0x1c1c50c86890d96 0x1e1c3e789690dfe))))) (q (q (q (q (w 0x12d416481590682 0x20ac4278e21103a 0x16040a58971087e 0xfce41b84430fce) (w 0x268434c869112d1 0x313c4068181013e 0x140c01389711406 0x20ac22187e702b2)) (q (w 0x52c2428837087e 0xe021f9c3f304ee 0x16d4147880d151a 0x9dc0a583f707e6) (w 0x56421f882b086a 0xfce41b84430fce 0x121641b809104ed 0x1b942ac855716ed))) (q (q (w 0x31e451c815302b2 0x1f3c42489510b12 0x21041a083f70f42 0x360c07c83ca8b03) (w 0x7045d8832108e2 0x12d4185882b0b02 0x52c1f98277034e 0x52e242884f106e)) (q (w 0x20ac1fb866b0701 0x24440681590616 0x52c37c83db0fce 0x52e13b83f3106e) (w 0x13fc2158a6f085d 0x2b920e0c4bf06b2 0x69c3e886730d22 0xc2e199840c84ef)))) (q (q (q (w 0x155403180651b39 0x284409f8da88703 0x2de209fc4431652 0x13fc4aa833b0a0a) (w 0x1f1c3e1819d097e 0x17c032854f0aaa 0x17e2a582770f4e 0xf2e030806519b1)) (q (w 0x1b2c521805f1781 0x32202fc6ff0e02 0x2e414543f39282 0x15345ff40b98506) (w 0x1eec1ff85608507 0xa3c3db87ab1662 0x17c447285bb0f46 0x18403287cf0bf2))) (q (q (w 0x1e9c1e587cb0a06 0x2443db406584ee 0x1a5466587bb090b 0xba4123831b0d5a) (w 0xa4c14787a30f56 0xf2c3e5806300c2 0x18603282770f4e 0x9c2db80dd0f55)) (q (w 0x24436e87a30f76 0xf2c3e585030df2 0x1edc03282770f4e 0x12143d3406180c2) (w 0x18e1e587cb04ee 0xbc030838101b5 0x11401680470056 0x60c57240658086)))))))) (q (q (q (q (q (q (q (w 0x1f3c2f88ca10f66 0x1f2c13b87a700ca 0xbc03080db0796 0x11401680470056) (w 0x1edc03187bb0086 0x2b9402f87aa8057 0x1eec01585f90b6e 0x108c53f402d80c6)) (q (w 0x11fc01687a30886 0x1edc01587bf007a 0x2212015c3cb0f96 0x2601580090022) (w 0x33fa016c2570785 0xab4137402f944a 0x10e25f856f09ee 0x80c29640458a06))) (q (q (w 0x21ac29640479426 0x9e40a1405f8a66 0x1852030c05500ae 0x1e32031c5ad13a6) (w 0x1974210406593be 0x4c00b89590e3a 0x5c21040db802a 0x5c4b040dd8026)) (q (w 0x1e520c1c79f002a 0x9be3c682038122 0x255c38f867513be 0x5400885f10f42) (w 0x9de0c180db0f2e 0x44009815907e5 0x9dc485879484f3 0x36e06d87970306)))) (q (q (q (w 0x60c06d828f0f59 0x1946df871f0d36 0x446df871f0cea 0x1e52032c4b5002a) (w 0x21c413740db886a 0x24bc48489de8307 0x27fc395878f0f1a 0x5400881830f16)) (q (w 0x17c43d080650f36 0x1e3c1ed89ea8307 0x60c3c9850106c2 0x1943cd801301b6) (w 0x1e3206dc5f10f42 0x140c2e0418385de 0x10f43c782470306 0x54008801313fe))) (q (q (w 0x60e032879b01b6 0x444ef801b0ce5 0x36c5738793002a 0x80c3c680650f36) (w 0x36e3ca81830f16 0xd7c00980170ed9 0x1e2a00bc0db0f2e 0x440098291130e)) (q (w 0x1e6c00b87930a02 0x463ca864300ca 0x9d434c865d01b9 0x4c008878f048e) (w 0x4606d8797002a 0x235c06d80dd0f2d 0x21e43d640118022 0x244c5c140138b5a))))) (q (q (q (q (w 0x443cf85a90ea2 0x5e13c878a802b 0x169c3a488d701b9 0x443cf80b30f2e) (w 0x36e008879f002e 0x37600882790f3d 0x302c12b89c10f21 0x23bc06e878b051a)) (q (w 0x1e6c06d85a90e92 0x36e008879f00ca 0x5606d80150f19 0x1e5421b897f005d) (w 0x1e7c00b80650f36 0x5e00a87a10022 0xffc00880630f3d 0x543d0800f0f32))) (q (q (w 0x1e7c00980170f2e 0x6443fa40118022 0x97c2174013830a 0x141425f8066802b) (w 0x16f421c850c802f 0x2d0443e40638b76 0x2fa45218e03049a 0x1d8c3b28a190cb2)) (q (w 0x4425a8555140a 0x1f62032c7750056 0xac43140678b6e 0x44015897681b7) (w 0x60e01581b681bb 0x26020c2c01105b1 0xac30e41b78056 0x97e015861e8407)))) (q (q (q (w 0x1812019c02b0065 0xac026426f8056 0xac310404d8022 0x4431342758022) (w 0xac4ee42778056 0xac42f42798022 0x4444042ad8022 0xbbe00885fc85b3)) (q (w 0xe06008802b1629 0xf0e0158011161d 0x18021e5c0111175 0x4400343f38022) (w 0x10860088602800f 0x2d6a242c01115d9 0xac15545618022 0xac0088bf48557))) (q (q (w 0x16260088b328b03 0x41e008802b020d 0x2bd22d6c0111849 0x355a2e0c0110056) (w 0xac64a45e18056 0x4410845e78022 0xac53442118056 0x17e60088af88bef)) (q (w 0x17f6008802b1c3d 0x336a0cfc02b033d 0xac20c45ff8056 0x4423244198022) (w 0xac13e44658056 0xac06b427d8022 0xce6008833881af 0x15b2300c0110c81)))))) (q (q (q (q (q (w 0x7a2b6c02b0022 0x10b200fc0110056 0x5c2216c0110056 0x23e20b8c02b0022) (w 0xac00246038056 0x118e0158462800b 0x29ca165c02b0595 0xac24746058022)) (q (w 0x444d2448f8022 0xac33b46078056 0xac26a460d8022 0xac2b344d58022) (w 0xac10745678022 0x440158196841f 0xac008887c832f 0x13f601584fc8c2b))) (q (q (w 0x46008802b0a2d 0xae3b1859b0e31 0x173a28bc277036d 0x19c410461b94b2) (w 0x128c564865880cf 0x18760a58d870ec6 0x27a430fc2ab12b5 0x162423c825e8c43)) (q (w 0x3862312c46108be 0x13a451246278ab2 0x60471544e98166 0x2142143c287050a) (w 0xbdc0ef454f8a9e 0x35341028c2885ef 0x130c5c4847d03b2 0x1b2135c26b0736)))) (q (q (q (w 0x11fc01e846d097a 0x1e0a036c26b01f6 0x3ee3c387810abe 0x9ae12b82f700a5) (w 0xb6217bc05d0a9d 0x179a051c2770146 0x22c09344bd82a6 0x25a425e89ac8a9f)) (q (w 0xab22afc7310dfe 0x2e4c53142cb8596 0x12ba320c0af05c6 0x34fc2f545938b26) (w 0x24622f5c3ab00a6 0x88c6ec465d8bce 0x1fa443887fe8447 0x28544d7466b8faa))) (q (q (w 0x81c52c467387ee 0x35ac43646758b9e 0x125c3e246778b86 0x1a1e5308992892f) (w 0x10aa34cc2e10c0d 0x54c20c46a58866 0x15f4487441982ae 0x15f647d85f10bd6)) (q (w 0x26ba367cc290941 0x1ccc07446d58e66 0x2d9441086dd935e 0x38bc0a5470f887e) (w 0x6da38cc54b0aaa 0xc7c15846d18da2 0x1c7e46782788e3b 0x7360e681cb0c0d))))) (q (q (q (q (w 0x1ce65c68ba302a9 0x1cfe13c88e10325 0x1d0602c80550755 0x1ca23abcd8d12f1) (w 0x1ca616487f316a6 0xace29082b31829 0x6244f9802b0ba9 0x15543f9880508de)) (q (w 0x16dc402402b9086 0x208c52b8c128a43 0xb4057475f8b4a 0x26d44e08843108a) (w 0x1bec3af88ef14a2 0x56440284ab051e 0x210a016c82f0b6e 0xa4c37c875f14a2))) (q (q (w 0x20e40a5802d0fbe 0xb641780910be2 0xce4422853719ad 0x210c04182db182a) (w 0x2e1c45b8be11342 0x2864323869501ae 0x28d4123814b0dfe 0xa3c40284730b6e)) (q (w 0x1dfc59885bb1072 0x208c66087df034e 0x35e417802d1942 0x152c02e84051c5d) (w 0x184437f89f1147e 0x29440a58a350e0e 0x140c421849d1072 0x1f7c650882301ae)))) (q (q (q (w 0xb6417802d1982 0x29444118b590a41 0x10162f8814a81af 0x1276048883901ae) (w 0x20e440285b70809 0x127442181ab0122 0x1c746514405817e 0x2f845b38008893b)) (q (w 0x370404380c9132e 0x191c34a8691084e 0x26bc39887371432 0x91c0ac805d0a6e) (w 0x52c0228845096e 0x201441c84730b6e 0xb428181ab1662 0x10146508823017e))) (q (q (w 0x20142b18cdc8013 0x127441c815907ee 0x210c05f802d08ea 0x101465088230012) (w 0x1ac434882fe88e7 0xb6c17c80af131a 0x21ba17fc0bf0b4a 0x52c17f8a0f159e)) (q (w 0x242c2de883901ae 0xb423a8473051e 0x12d42028ca11046 0x3302004c0091086) (w 0x243ef802d8be2 0x2944048883881af 0xa4c3af80d70296 0x243ef86f91086))))))) (q (q (q (q (q (q (w 0xb4c2424009905e 0x110c6b5862c81af 0x2cbc18a87df058e 0x2aec422823b105e) (w 0x2ea400487f30296 0x2ba17fc14b05d2 0x17542a5896f0cc6 0x101617486a911de)) (q (w 0x30c4120817d0ce9 0xc5416382cd03b2 0xbfc52c8547080a 0x211425f823b105e) (w 0x1fcc01582e91576 0xae004814b04d2 0x2bc0048af30fe5 0x2112166c14b125a))) (q (q (w 0x210c2aa8cf51c42 0xbfe00487f30296 0x2114202c05d19e9 0x127600487f308e7) (w 0xb3424e837705fd 0x2012015c02b100a 0x2fbc3ef82dd15ee 0xb1c0bc87290492)) (q (w 0x20bc517815b015e 0x1fcc11d802b0be2 0x243f984730012 0x712015cadb0013) (w 0x2fb20e1c1c303f6 0x2b445a085910c1a 0x1af20e2c54d0e86 0x5cc5f681fb800e)))) (q (q (q (w 0xbfe65b85a8859b 0x32d2239c06d002d 0x20420a449d85c6 0x14861aa8a88882b) (w 0xc941cb86cf0855 0x31722b1c1d91a9a 0xe6c60245bb858e 0x1ada2eac47f0c5a)) (q (w 0x7f41d283310146 0x1d4c34887510e1a 0x179c18e40a38b4e 0x15417e81de83fb) (w 0x89e11381a08c1b 0x197c4f483730389 0x2fac38b872f0e4e 0x12d435186570cb6))) (q (q (w 0x1ad41e58ba68d53 0x1c5c397895b13d2 0x262c49587028e53 0x216419d8a4e8e07) (w 0x12d411489fa8e6f 0x1d7e19884d08453 0x1db61c481cb0c29 0x1dbe28680cd0e09)) (q (w 0x1b2c4f883eb0bed 0x11dc04180c30136 0x12d405a87030d5a 0x5640bd89bd0dc6) (w 0xae440f8d5d1002 0x11e43714083853a 0xb24041881f1aba 0xa7453287db16c6))))) (q (q (q (q (w 0x2d649787fe8107 0x30e038810501e5 0x10c2082c9ff04f5 0x33c40f9c35b03e6) (w 0x33841ac843084f7 0xae413d85ee8573 0xae64bf8a2484f7 0x179a1adca431c61)) (q (w 0x24343bc43eb82ae 0x14ac0ff81c68f07 0x1bc13941ff808e 0x1b4e17786d28f0f) (w 0x1e2e1fa84771465 0x31223c6c24717c1 0x44c300478f848e 0x1602089c4a5063a))) (q (q (w 0x1bc31c44a58136 0x268c4ca89bd04be 0x1d54308874910ee 0x91c3a5893f04c6) (w 0xc54097831c8c03 0xb9c0758316825f 0x1d54308874910ee 0x64417282708c73)) (q (w 0x1e463bd85888323 0x24e21e1c6590785 0x8423c9c43d1442 0x1dd42f1876302f2) (w 0x8ec40685551b12 0xa4c40188070fd2 0x228a108c5bf1442 0x1e56221803d0cee)))) (q (q (q (w 0x33d23cbc4430ced 0x1ffa3ccc80905ee 0x367431583e506f6 0xa4c3f4823b0422) (w 0x8462218a21101a 0x12fc2d1856304b1 0x173c52c84431442 0x914111814284b3)) (q (w 0x1d840578a0b03b2 0x201c2f18793096a 0x29640be821104b2 0x1e640bc85cf08ea) (w 0x20342d282930fd2 0x99a0a1c4431442 0x1d8c3448bf1082a 0x50c16385c70eb2))) (q (q (w 0x20343cc879702f2 0x169414987e91442 0x14b20a1c4430b72 0x201c25f84f9044e) (w 0x1e5c0a1854b0aaa 0x16e4510880d0f32 0x169414987e90886 0x50c23f87948287)) (q (w 0x1ec20a1c4430b72 0x8463fe848314ca 0xfa12cca2f1b29 0x200466087fd1b2a) (w 0xdee2028808807f 0x1fa41bd8a2f007d 0x2a2a01fc8011982 0x25742ca832d0032)))))) (q (q (q (q (q (w 0x27c452184d10362 0x1d8c3b28a190cde 0x201c2f184b50aaa 0x203440084430db6) (w 0x1fa40bc823b0be2 0x108a0d8c03f0b66 0x36742a5866314b2 0x1ffc28683f7097e)) (q (w 0x203440084430362 0x8ec2f881790422 0x6c63f4803f06f6 0x200422181430b7d) (w 0x200a0d8c1b10287 0x17c4048880d14a2 0xefc62a87ff100e 0x16cc40084430362))) (q (q (w 0x1d5a01fc03f0286 0x178a0a1c80312c6 0x23bc5268ca10be2 0x12ac37f86fb11c6) (w 0x2004048880302b2 0x361a0d8c03f0faa 0x258c007880d145a 0xfc3ea80910362)) (q (w 0x24440041b19002 0x20344778d868423 0x50c257800f0df6 0x56440387ff07ee) (w 0x50e01f87d50422 0x1b432188ef1ab1 0x11b400c83ab0926 0xe640408b811b8e)))) (q (q (q (w 0xf42738afb1762 0x1921bdc43f007e 0xdec402896308f2 0x11d440385f1101a) (w 0x8440a18ca10a0e 0x228a032c1b11002 0x50e23f85d50b8a 0x2b145f382eb032d)) (q (w 0x50c40289630bae 0x26d46f38809015e 0x1dd42f8880d123a 0x23bc37f88e30dfa) (w 0xfdc0ac84af0df6 0x84401f87d51006 0x1746cd89ae8363 0x56425787011486))) (q (q (w 0x96401f87d507ee 0x381a0d8c8010362 0x96640687fd0906 0x3521bdc4730079) (w 0x2fa43918aab1596 0x1d8c3b0809911c6 0x202402e8da30cd2 0x20144b184d70eea)) (q (w 0x844401825906f6 0x2034032803f0faa 0x1ffc4008ca10be2 0x6d427d42118362) (w 0x5c02b834d0772 0xefc21f8211097e 0x140c0d887ff1002 0xfc335406580ca))))) (q (q (q (q (w 0x34c33541b180ca 0x34e4008065007e 0x1f544e5864b1451 0x155403287e9007e) (w 0x18443b28a43100e 0x34c2e885e30ed2 0x28cc17680d6836b 0x29640f08b2f1452)) (q (w 0x1f543ba81b508ea 0x1d9c3488801007e 0x27c40c387690c22 0x1fa42e885e30ec6) (w 0x34e069880700ca 0x16f4032803f0529 0x17c440081b1087e 0x269c01fc0d3101a))) (q (q (w 0x34e25f82b280cb 0x12fc373822700bd 0x10dc3ea405f8ade 0x201c63c88030036) (w 0x20143ff850f00be 0x1d2446b8753001e 0xfc40581a70b52 0x86c37884848037)) (q (w 0x11d42e785351396 0x5544f082c7095e 0x28a40ac8b2f0632 0x110421987d51006) (w 0x235c34886110036 0x1d5449d893f1486 0x1d2c3a887490ea6 0xfc40587750b52)))) (q (q (q (w 0x12ba00dc00f100a 0x86439f405f890a 0x1ffa06bc4b512b2 0x61e01f880b19be) (w 0x21a427b41b18faa 0x6c43de85051006 0xfc405856f097e 0x6c3f4800f100a)) (q (w 0x22f44ce85f68363 0x6d625a87750a6a 0x6d42e782c703f9 0x56425583a708ea) (w 0xc6446681550132 0x235c3488611158a 0x1d4c3aa893b1136 0x1943a587510e92))) (q (q (w 0x200c3ea88050eea 0x6c44038433001e 0x202a0c3c7d5030e 0x14b20d8c03f08ae) (w 0x11d429a85cf1876 0x272408684651122 0xcec2b784bf1aaa 0x200c3ba8aab1b16)) (q (w 0x1bfc58e873112c6 0x1ffc00788050362 0x110421b88750363 0x202c00d87e9030e) (w 0x7a4101401b807e 0x2a40cf863d0aa6 0x2a403c8c488153 0xfdc0868969025a))))))))) (q (q (q (q (q (q (q (q (w 0x2c7401f880b0eea 0x1a445628aab067a 0x1d243a98a4311ae 0x1ffc40280650ea2) (w 0x2fc00789631006 0x1e600d8809086e 0x202c03c8cdf0fa9 0xab203cc7ff007e)) (q (w 0x28c12e40a98aa6 0x24ec34881e7074a 0x169c0b1874b0ea6 0x1cec6cd8609043a) (w 0xd7c40487750a36 0x201446b8aab158a 0x58e01f880b001e 0x200a026c04d19f9))) (q (q (w 0x58e007896302c6 0x10cc0b1874900c9 0x28ba00dc01b00f2 0x31841ce40658286) (w 0x3c421407989da 0x29c45ff4143909e 0x61e3a488d716ba 0x142a0cfc3a5036d)) (q (w 0x1954137827507d2 0x1c4105867b01ea 0xa844f381610256 0x268c4c286830efe) (w 0x24fc1318109062a 0x184418b82490e96 0x24423802b0eaa 0x25a441140718592)))) (q (q (q (w 0x6d65c8805e81eb 0x1d400841e18efe 0x165c2a084c70d46 0x7840848311090a) (w 0x290c3bf817302f6 0x26143a986910ea2 0xac3a5893f04c6 0xb7c17082490592)) (q (w 0x265c632401180e2 0x137c0af82ab0796 0x9c2038c4b509c2 0xab2084ccd704a2) (w 0x5cc4dd415f85ce 0x82e05282aa83c3 0x34f2108c6d10719 0x100435142518462))) (q (q (w 0x9c6008881484b3 0x179a13ac1791835 0x95417742b38206 0x26c062425584f2) (w 0x290c6d8415182a2 0x6743f985af0ea2 0xbe454988450a96 0xb86004884718ce)) (q (w 0xb8414581410c19 0x319c549857900a6 0x9c4491825705f2 0x9c617c82708283) (w 0x16ac3a8891304e9 0x1fcc0c08009108e 0x30d467b4275833a 0x95c14581490d92))))) (q (q (q (q (w 0x9c413a8011102a 0x5060a082b90e82 0x28920a4c8f10055 0x1ae0358c6703b6) (w 0x2ff43a983131455 0xc2a138c3f70b4e 0x11ec4a442758882 0x132019c0330dee)) (q (w 0x4bc45785590aae 0x7bc11c81ed03d2 0x443bf83f70066 0x1d44521874b127e) (w 0x211c2d587550c22 0x1a4408640338012 0x2442385ab0ea6 0xcc1d78b1a825f))) (q (q (w 0x16ac3a98691025e 0x2722019c009108e 0x1a4401982c70cce 0x2442385ab0ea6) (w 0x26442c684ac8067 0x150410182ad02a6 0xf1417c88050efe 0x18a417d82fd0f82)) (q (w 0xbe440282470322 0x21dc29a8011102a 0x18443a986910e92 0x2442385a90eaa) (w 0x4be16982d1058e 0x13cc0ec8a59105d 0x4440a85cf03df 0xc4c25842e1858e)))) (q (q (q (w 0x20140c884850b2a 0x4a4361824504ae 0x11d4170854b136e 0xb44169812f0b9e) (w 0x4440a877f058e 0x1d445218535108a 0x1d4c348874910ee 0x4be00488470b52)) (q (w 0xdee1a586a5105d 0x1bc42e8a79083d 0x20e400f80710802 0x984402819106f6) (w 0x1b0c122825717ae 0x24fc3bf854b0bbe 0x21dc3a8889b0e96 0x20542e5874911ae))) (q (q (w 0x14d400488470022 0x4440a85cf03de 0x2442385a90a6a 0x318c0a982aa803f) (w 0x1c63bf88390836 0x1c40f7cbd9105d 0x93433085e90b8e 0x226c2cd859d0496)) (q (w 0x1a443a488d70ea2 0x16a43aa86110ea6 0x211c0088815156e 0x171c0f740718012) (w 0x4440a8ab70ad2 0x97c0b982ee83df 0x7bc41c8b6b1722 0x1a443a488d70efe)))))) (q (q (q (q (q (w 0x205455b839f0ea6 0x9840f68bd70022 0x211c2d4874b127e 0x7c038812f0012) (w 0xb12038c845025e 0x2adc16a882f14b2 0x244238011102a 0xaac63a883883db)) (q (w 0x138426f88050302 0x92c12682470cc2 0x4a40f682450b36 0x7c038854b136e) (w 0x1d4444d88450efe 0x211c2d487550c22 0x2cfa00fc12f0012 0x26541568bd700de))) (q (q (w 0x8dc0a983c5048e 0xc5418b87c1100a 0xbf417c89bd187e 0x4bc00f82db05f6) (w 0x1d243aa88770c22 0x211c00888150b52 0x212401988230012 0x222c15785a2803f)) (q (w 0xb5c2618011102a 0x1332019c011102a 0xab435c84b50662 0x26bc2c7812907de) (w 0xe7c019854b136e 0x189c3a5893b156e 0x7c2d487511486 0x211c0088815108a)))) (q (q (q (w 0xf2a019c8490012 0x2f5c402808513d2 0xab4122825705a6 0x1b0c1fa83ef0bce) (w 0x26dc2c785910252 0x189c44d877f0a96 0x20542d487511486 0x1c600488470022)) (q (w 0x21627981d914b1 0x170c042412f8b9e 0xcb41e94085945e 0x4440a80851a06) (w 0x24ec4178009108e 0x2442385a90e96 0x4d418b41ed80e2 0x106c20e82ab02a6))) (q (q (w 0x91c402806b1072 0x7b42ce824b049a 0x18443a488d70efe 0x1d4452186270eaa) (w 0x211c00888150b52 0x67a09ac0710012 0x133c0b984cd05b2 0xe14160419f896a)) (q (w 0x2143e0841303b6 0x20bc26185211132 0x1a8c0cf84011072 0x1334267832d04b6) (w 0xb842a28547096a 0x1c409a82d105a6 0x1d2c49d877f0066 0x7c2d487530d22))))) (q (q (q (q (w 0x211c0088815108a 0x2ffa019c8490012 0x28439d848509b6 0x1c62d4874900f6) (w 0x268c038893b033d 0x201412389951262 0xcc16d82f9187e 0x21dc34886110c4e)) (q (w 0x1d4c3aa893f1486 0x16a43a587510e92 0x2054424877f003e 0x7e00488470022) (w 0x220c1c681670da5 0x1c8c44d87430a2a 0x1d2c3a883f507de 0x12ec2d4854d0506))) (q (q (w 0xdcc16982108067 0x1c8c5218bd70e86 0x1d441fa83ef00ea 0x153414180330e96) (w 0x211c3bf85a9160a 0x93401940718012 0x24423877f00e2 0x186a00fc01f0a6e)) (q (w 0x2244331852d055e 0x14dc42284bf0ade 0x54402f40338a6a 0x18b404587df02b2) (w 0x340c04082c705a6 0x198c52c805f8826 0x20543bf84bf0ade 0x1d4c34889370022)))) (q (q (q (w 0x21dc61c893f0de2 0x50440282470e92 0x133419687511486 0x211c2d4874b1276) (w 0xcbc30a40718012 0x110441c88230802 0x173c53b808d086e 0x103468182c705a6)) (q (w 0x1bc43bf882f0826 0x1664266832d127e 0x211c2d4874b1276 0x141403c40758012) (w 0x12c431c83ea80f3 0xfdc1978271043a 0x121c03c882317fa 0x91c417807508ea))) (q (q (w 0x1fcc3a986910efe 0x1664266832d1856 0x211c2d4874b1276 0x1c426088450012) (w 0x201441785990066 0x1c600888150282 0x24423877f00bd 0x210c0a08805048e)) (q (w 0x24c202fc8451092 0x2ff40c080f50622 0xccc18f8823190a 0x29640198c3900be) (w 0x12dc53388450cc6 0x91c00888150966 0x21244218141100a 0x1d2443b87511486))))))) (q (q (q (q (q (q (w 0x1bc43a98691126e 0x16a43a5893f1276 0x78202fc009108e 0x17c39d80710066) (w 0x91c2d4882f0e92 0x7c4218141100a 0x244238011102a 0xe94198401f9092)) (q (w 0x17e03987868067 0x2b2038c149003d 0x1ce169808717ba 0x95c44889b51089) (w 0x4440a807108de 0x7c015874911de 0x210c4fe801e8023 0x2600488470022))) (q (q (w 0x46155824d04b1 0x129c47b8dc1036d 0x9840878462803f 0xae0bc8c2b13ae) (w 0x444038c2d304c5 0x1d61d384ab036e 0xc2a03cc5531c31 0xe2430a407b94b2)) (q (w 0x2860a58854810f 0xb744c58b7b13cd 0x3d6057881a815b 0x174c087c35b0ec9) (w 0x4d639884648223 0x2a9a02dc5f100b5 0x2bdc2e4830d14ee 0xb0c03080fe8283)))) (q (q (q (w 0x122416a85cb03f2 0xf412b814114b2 0x22d441e414180b6 0x117403083ff0392) (w 0x18600480e701fe 0x11743c1812b0565 0x37d41ff84ad1682 0xc241db82910b2a)) (q (w 0xf941fe835f087e 0xafc13583c507c6 0x168c193832900c2 0x11d42e38489090e) (w 0xdc4004805d04ae 0x1a7c3b18a190936 0x1d9452187610e46 0x5045e487670d22))) (q (q (w 0xf402d85a50142 0x1034072841280c3 0x4ae2d1832301ff 0x2e005800d04cd) (w 0x106c00882eb17a5 0x2845e4876311c6 0x92c07a803f00b6 0x16943518249048e)) (q (w 0xf400483ff14ba 0x50621e8736801b 0x290c0a4ccd70389 0x8e450c869f0e46) (w 0x2f1c3b187610eca 0x264c3438747122a 0x1dec4198831153a 0x54602e80090296))))) (q (q (q (q (w 0x2540a587b91059 0x2af4605803705b6 0x2412b8105033a 0x19720cfc28f10ca) (w 0xa141d384ab05b6 0x25404e815902aa 0x385446686690fb6 0xa3c2518d5f105a)) (q (w 0x290c3b188e30ef6 0x18443b386910eca 0x155400485d30ed2 0x3604119409d9062) (w 0xa3c2d8809d138e 0x15542e987670d22 0xb1c0ea409d9062 0x388c2e780b305b6))) (q (q (w 0x28fc0c08535105a 0x207c5418287135e 0x290c308809d0612 0x1d8c3b2876913e2) (w 0x5442aa82f50ba6 0xa3c43282570296 0x2760cf883104da 0x2742f882f500b5)) (q (w 0x351202dc26d033e 0x388402d809d80ba 0x2234456852a80b7 0x21ec4164151956e) (w 0x88c120419f8676 0xb542a381d9040e 0xedc1eb806083ab 0x1ec01d81d50256)))) (q (q (q (w 0x95c5ac843f02fa 0xc8c676417d80b6 0xa4402d82570b46 0x5f60be805b0a1a) (w 0x24471080611971 0x16c12b85a302fa 0x4ac16b89c282fb 0x1b0c02d825700c2)) (q (w 0x16c12b817d086a 0x1861ff846680b7 0x2b541d0864f036d 0x31c25584a70206) (w 0x1a443b186470cd2 0x1d9c32f845b08ba 0x6aa081c3ff0ba6 0x130402d412b8df2))) (q (q (w 0x5d202dc2570b46 0x17c45174175936e 0x29404b87dc82fb 0x9940f5825f05de) (w 0x9cc23b826318fe 0x49c2a7808111ba 0x110c0ae40978202 0x116a0aec13d1b52)) (q (w 0x119a030c38700c2 0x184299854b0206 0x25c131826503d6 0x18b4093854f0102) (w 0x914261803f053a 0x1d8c34a86890d86 0x1d9c34887610d3e 0x5f40a5805b0bae)))))) (q (q (q (q (q (w 0x14042318e3080c3 0x3cc27d864f0a06 0x1df44fb8c3f0302 0x116c22f83ff0806) (w 0x16141c383250252 0x14b429880530a96 0x18423a85c31a3a 0x1a7c521861102ba)) (q (w 0x175c3b087650ed2 0x28bc0be814b0d8e 0xb6c02d803f053a 0x91426180650012) (w 0x18636182b50552 0xe5c5db8ac10941 0xc1c0ba8533064a 0x1b0c26182b500c2))) (q (q (w 0x104a030c06500b6 0xadc36140659afa 0x168455a406180c2 0x324c4e880610082) (w 0x14ba04bc06100ca 0x25c081c3c1076a 0x2adc279406580ca 0x184649810310da)) (q (w 0x2345c084e2812f 0x14cc190840d0886 0x25c03280610b42 0xaec36140658d86) (w 0x1b423e80531822 0x1072036c1db03b2 0x230204bc3ff16fe 0x2aac41d87f1158e)))) (q (q (q (w 0x16d43b181bd11c6 0x9c20682011b0e 0xcec1a4831f06ae 0xccc1fe4103807e) (w 0x22c081832b07c6 0x8fc24d814b008e 0x28bc042886d0a8a 0x76402d80811c5e)) (q (w 0x184036800903b6 0x148c36182af0b42 0x126c696404780ca 0xcac19983351c5e) (w 0x148c361806100da 0x2964209410380ca 0x1940ec8103063e 0x110c2114047808e))) (q (q (w 0xf4c2cc8d668207 0x1d8c50c88e3099a 0x16c40ff894b1b0e 0x53408e840f0b6a) (w 0x126c08180bb004e 0x38bc51780850296 0x184036805b007e 0x14d415d82af0b42)) (q (w 0xcb40ed804700a6 0xcac19a80410666 0x1b0c032852303b2 0x47405d814c82bb) (w 0x21b424d84130206 0x57418f8e2f010a 0x76c02d804700a6 0xaec157806100da))))) (q (q (q (q (w 0x18409780650d86 0x11e03286c3055e 0x216c1c886eb0081 0xf0437640858a56) (w 0x22c52c8b028207 0x104375831f0562 0x11c21a80850206 0x1940ec86c30b42)) (q (w 0x324c33f404780b6 0xb0443680658076 0x11c030851f1812 0xc9400a408b886a) (w 0xb042d08d4d10fe 0xb5400ac1d9057a 0x40e03084350116 0x4762d083211a99))) (q (q (w 0x10419a8a591945 0xf8425041038206 0x10ac2408a5b0162 0xc7c1588d5b085e) (w 0x10d437584c30642 0x11c02d808b0206 0xec52c840e8117 0x5341ef80528163)) (q (w 0x173c203811f0656 0x1b0c1578d5b0936 0x110c05d853100da 0x18402384c30162) (w 0x2c60be808b00b6 0xc842948c930825 0x2c603080470162 0x2c409081230b9d)))) (q (q (q (w 0x171c5488a588163 0x40e51784230177 0x40a036c06d10fd 0x184058808d0886) (w 0xcd408e80408207 0x104c05d8a2e823b 0x1b0c0588103023a 0x223416040b180c2)) (q (w 0x11c03080b10a3e 0x290c4d780668163 0x26dc0a585d30eca 0xfc03280f70886) (w 0x22c2a5806100b6 0x11c29a80b10576 0x196361833310da 0x104c206811701c9))) (q (q (w 0x21b2032c0b100ca 0x1b0c15d80651926 0x174a032c0610162 0x5f40a5845f194a) (w 0x24023854b08ea 0xe1c03680e701fe 0x130c03285310642 0x11e05886c30576)) (q (w 0xc840238c9316f9 0x130c15d80650a62 0x11e05880610d86 0x10ac218843d016d) (w 0x13fc032c61d00c3 0x13da027c245009e 0x223c30e806798a2 0x219402d804f00aa)))))))) (q (q (q (q (q (w 0x1d84497404f848a 0x34bc25184610d3e 0x168c02782c101ce 0x1b3c2998387064a) (w 0x52c02d803f111a 0x11c43280090be2 0x20b4174887a809f 0x1b601f80670676)) (q (w 0xfc03682470c39 0x163a036c14b0012 0x6447018555090a 0x1a54521877b1062) (w 0x361c3b187651432 0x19a045c14b007e 0x168c122808b06b2 0x17c4432805b00da))) (q (q (w 0x76c02981290163 0x40429a8047009e 0x15c4032404f90da 0x91402b83e107be) (w 0x352470a894480cb 0x20b205bc32b1c6a 0x23c05b833b1556 0x3dc160813d024e)) (q (w 0x15cc3b1805311c6 0x130c2a2861d0ba6 0x52c2e1888d10da 0x14742a582450012) (w 0x17c436180650a3e 0x23e02d804710ca 0xd644338e350655 0xcec0f285d28177)))) (q (q (q (w 0x23c05d8a5500c2 0x147428f80650d9e 0x52c02d888d0a96 0x1b0c02388650be2) (w 0x1a5404a814680cb 0x361c21c8763085e 0xd541788e3500ce 0x16403680b10a42)) (q (w 0x17c40a58065009e 0x11c432805b007e 0x21b426181010a6a 0x25417889f4809f) (w 0x10e4217808b1b0e 0x40429a85211c6a 0xfc122886d0986 0x166023814b00b6))) (q (q (w 0x22a032c4a100c1 0x16c02c80650252 0x40429a804710ca 0xa5202cc24510da) (w 0xd2c28685b9087a 0x9b402d806300b2 0x166023804f05ea 0x1961138cfb0581)) (q (w 0x130c2b48c9700b1 0x9b4436811b00ca 0x2234023804f05ea 0x38bc036405980b6) (w 0xc9429981db056a 0x194261886509fe 0xbd4136886d0236 0x16c4468047009e))))) (q (q (q (q (w 0xf64560406580b2 0x18742f48a4b056a 0x219402d805900ca 0x91402780470986) (w 0x1962ba8ac080b3 0x19e432805b0c39 0x2d8c4e48b610309 0x1b634f845d08ce)) (q (w 0x1a44036819f016d 0x1d8c3b0876711c6 0x169425180670bba 0x4042a2805b053a) (w 0x152c12284750986 0x1940a582db0a3a 0x46c446851f0582 0x164436804f05ea))) (q (q (w 0x19e02388650012 0x21942c286cf0175 0x1b628f851d008e 0x15c1f083df00c1) (w 0x8c4032806700da 0x16c02c851f0582 0x13c17a811b111a 0x13e26185a310da)) (q (w 0x187202bc4b506dd 0x15c3f7405989ae 0x172c163803f0946 0xfc12380590be2) (w 0x11c432804f00b6 0x30c03880f280af 0x1dc09882ef0ca6 0x5ac344869f08ba)))) (q (w 0x27dc3b187610c92 0x91c497836109ca 0xa742d2814b00c3 0x128c004805b007e) (w 0x19e023806590ca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1677910021),(2,93090092240629823277563908),(3,224852409729028),(4,1785946),(5,20670021637),(6,69292500267926778620179631344804151300),(7,2089179),(8,8458019849992731988930737840832516),(9,1035920276963319847),(10,4787230563570185563709720277393564),(11,1058472919515340958),(13,1148537216286769206),(14,145138219417609),(15,117278940169720461420494852),(16,145140367032329),(18,11275534473),(19,13423018121),(20,13423149193),(21,117277168241957869367664644),(22,1148554808472707225),(23,9408879927867479539865),(24,15906611389),(25,193535790350405),(26,8781708634412069314734),(27,1148520721666203814),(28,69825163034683),(30,16712024283),(31,16711598134),(32,13691617436),(33,1148554809949618407),(34,1148554809949610153),(35,136904969986235),(38,38084041293694983679098910),(39,136905104384187),(40,9150409311109021220904),(41,13825851550),(43,9187537012280083677287),(44,628948803632988493332949557298),(45,16711639223),(46,16712024175),(47,1396149973036474387),(48,38387822405723365589860407),(49,9445854488504772788392),(50,9372067503413640257628),(51,9372067514958646567004),(52,1252047979033092119),(53,77077802709075818184138935),(57,762655699263944317619381968921),(58,117278792397583097444696068),(60,202317388144687),(61,118761551634604),(62,136904634491092),(63,3357699267572028088339),(65,524947029663281423967211708475),(66,71939794188743398546645164),(67,264946674236677399775751061508),(68,1243008891927830546),(72,136903627808937),(73,5050909320894186673871145412255913),(75,441402797100253206),(78,136904902869160),(80,17046683768),(81,2454438988223387703302877962493956),(84,1765472084005863454),(85,10256777031044749778962),(86,32439284269082),(87,16711630906),(90,1720485021033160776),(92,64684541936387270162825371),(94,17047683198),(96,1724912746170343449),(97,1270046982769172501),(99,18791727109),(102,1153061708111863994),(103,990909029164458135),(104,1148544912935313583),(105,1153061708111872231),(106,199018987479114),(107,886396200846194710691126198302),(109,31132717794871621934268420),(110,856686849345768623773202079748),(111,196819494035503),(112,77078208523943437877567657),(113,1121523314298642585),(116,23622918169),(117,1396146124410331167),(122,12483231802),(125,1144042963648503813),(126,77077839584549566758142111),(130,1121523315238166697),(131,7017939052736485233372188291481618),(132,13135477955743474704419),(133,23622819869),(134,23622918173),(135,1724988619720867948),(136,900812292974559340),(137,11806335086473370796036),(138,126033911165968225795260436),(146,1058464673983602836),(149,1121523315103948969),(151,71939794188736249976029371),(153,1697915887417778223),(154,8519483575965565691148896322158596),(155,130869577672550628622327833),(156,130857454854359),(157,7969822187946138304648),(159,9187446939737511895176),(160,75263565195205214204706919),(161,126452293746778),(162,122608030015637),(164,33618574578111282958472626196815353404071302455300),(165,17047691390),(167,13208440770560141156425),(168,9445804951658389020859),(170,193520153632793),(173,140753260683452),(175,1765453939111026734),(177,124830999768648028198977590),(180,1148547111958536367),(182,124825206662251983023669283),(184,2804089767131418345476),(187,13208620918393862373446),(193,31132717731821227151081476),(195,13909390026511380791375),(198,196819493969955),(200,1396172513025081391),(201,10846928735012546469922),(202,10847144907794660253730),(203,26297014475877959474536452),(204,1121514518205505689),(212,23892639749),(214,188421),(215,128656283115592),(216,846828064563134135568013008950),(217,9187446923242824073249),(218,106387169424718126456676356),(219,1747438439814627332),(220,1243039129101631509),(223,199020128329802),(224,1058472920522350758),(225,8560118007651766681736),(226,4103829902888237759822774616652475431808942084),(230,264946674236744958718098243588),(233,6369414459848786694579663816376346),(239,8633932013241554550938),(241,1342104578082299938),(243,23891632196),(244,202317522141229),(248,128452353101016640017219620),(249,71939609662749818377199799),(250,1441268439192158267),(253,178672921362436),(254,792305202000301193980039888900),(257,1769956437951479812),(261,2089303612203420357026451801956356),(262,11806952137355204690022),(263,14316276724451961438212),(266,11806952127454230577184),(267,175925887361063),(268,1612345298024710191),(270,8121049167),(271,463903750927867945),(272,70126183868684796863742088),(274,75263565325835445680275609),(276,7969952767043208405033),(277,7181246505),(278,1121521116215156884),(286,1540281106178695193),(289,1035920280654798950),(296,16040845503),(297,227054654545955),(298,23576230427994838679142404),(302,3763487113593957703749),(303,1783467236833591300),(310,1121517817478733993),(311,1805985234970443780),(312,544994934714343485),(314,120960574890137),(315,213860246470686),(316,217708537167902),(317,1148544913472413879),(318,6936799510801490396079065363873796),(320,128654135631912),(328,1121523864859762841),(331,11275329595),(335,23891599365),(338,1441268440266637372),(339,139654688358568),(342,215509513912350),(348,1148544913539522743),(357,23576857662336488708489220),(358,2767335908165237751812),(359,6369414459848749760555820544925722),(364,213857293451268),(375,218255339962372),(377,23623073871),(378,140753260740795),(379,128651384258671),(383,7969952773090186772516),(384,3959758873),(385,8781690619463602692265),(386,1585384730001604694),(388,1121515067961434281),(390,1153042465181704379),(396,1540281106178498585),(405,111063963566259),(408,178125984563269),(412,30829305680793253087166468),(418,1468220762757857351),(419,1468229558850879559),(423,13208985778141923311654),(424,4685936915517463314482),(430,11584929111147557642266),(432,8523276310),(433,968391031362478103),(436,9445800447508469153978),(441,202317522362413),(443,129208119943351),(444,20670013460),(447,109961363914785),(448,225330175238654026754770034692),(455,70126183868684796863512613),(458,122060287959241),(466,23622950981),(467,23622950944),(468,1697913690542153753),(470,202317522116677),(472,128452353245149422426865732),(473,1712331),(475,972894630990545048),(477,8634112154477198827590),(478,13355929156956256428111),(479,1121513418694000809),(481,17780412347572880980241453911611162628),(484,1892530),(485,216056316706820),(487,109411771653782902739001379),(488,1148549312391405783),(489,195720318345284),(490,9187518998433075110024),(493,1121523315305275561),(499,193520154042445),(502,636378257441902125869734109334),(505,220454363217924),(508,14027440332),(509,1333167755557814310),(516,25637150847),(524,111225234170170146155667460),(528,222653386473476),(529,8670960625323062288537),(530,972895730502394009),(531,23891632173),(532,136904701567177),(534,255037713608641146354984435716),(541,968384433085554841),(546,9187537021626872160425),(547,463921345261658185),(549,812112847091835652280317968417),(551,77380439969831100628926632),(561,213312570884100),(562,7464798276575678829103639255285764),(564,409875398806200345),(577,139650460467263),(578,2988579729715075710980),(581,1153061708111732923),(583,911162255186847036006610468868),(586,70730204191752227720069192),(587,1148536116775346377),(588,1148554809681043643),(590,4685914397519326437426),(591,176477790928921),(593,119861130461267),(594,117579473290159398022537241),(596,58827831894057),(606,2878034376010619912196),(618,215511728971806),(626,69825565704247),(628,9408843898518557237401),(629,1053944575909773375),(631,1148554808472821913),(634,1053912138437353527),(638,74957828385990761108455442),(651,23576857594774246886965252),(656,1058470171676106948),(658,117661972283475),(659,1053944579600760895),(670,13355938164155175510058),(671,1720492717614555222),(687,126941195907578541883228164),(688,216060678782980),(691,213880648228971),(693,8781690634857973473449),(694,38085258972482823352860702),(702,9408961002557383819470),(703,1153061708111732919),(704,14352963048115160891414),(705,69822882502625414641688712),(708,1787979085415464964),(713,495455338007756832),(719,237501088940082),(726,213861655527428),(731,69824827285529),(733,169337474662435),(736,27505866567068587129004036),(748,69826370822170),(752,777520040222619538792076599300),(754,127007150645444),(755,2878034376010418585604),(757,1153061706702373022),(758,113812272791734),(762,202867143884836),(764,762589200116455512259673866244),(765,4685968424769788723238),(766,911157117252113673832617967620),(767,111225160261595560256217097),(768,113944062683034169504923652),(769,1029997245735376249102268776452),(770,1770110373874253828),(771,264946674236686412472698241028),(772,8121049124),(773,8191322751510791831704),(775,69825162977339),(776,3547457),(777,8523395679380804190360),(778,2804103276281033015300),(780,3252489),(783,7261375016048990591163397048516612),(784,7261375016048990631702390764617732),(785,10134478903),(786,856682013052117772811733516292),(787,202317388111919),(790,129207381754012),(791,15237289845655253237782),(792,12214804485),(793,126034501605920164077453380),(795,2285845),(799,3252503),(800,11807037705747185205375),(802,32987496521733),(803,3449113),(804,8053252101),(806,3547417),(807,3186971),(808,3615931167705336832038),(811,233103042428978),(812,231453774987314),(813,235302065684530),(815,3514715),(816,13209309965288223506479),(817,1071985919098577069),(823,3449129),(824,3481929),(825,60480388038729),(826,8707822572877443842212),(827,9482693936205509861529),(832,3383643),(833,3416379),(836,3449141),(838,1585393526094626918),(839,3547445),(840,3514721),(842,3449143),(844,2170443155347562347837641692774404),(845,3547447),(846,3383611),(847,3416411),(849,229254751731762),(851,1071985919098699949),(852,18279075707230089237436345082347667460),(855,3023169),(857,15168127158),(858,1657521482702315599),(860,3219781),(861,3252549),(863,1751956335375220807),(865,1925298),(869,3449161),(870,968391031161823382),(874,194071185162313),(875,1441184870067265577),(876,20670013481),(878,60480387883033),(879,3210102798083793805337),(881,414371302053740569),(888,23893278765),(892,1121523315103834265),(897,32439284269078),(898,140753193631930),(901,9408686257138100986029),(902,66527702081604),(903,75263639121826081699364950),(906,495455339551318057),(908,136901949251687),(909,1153061706232447158),(910,9187446939738451656856),(911,179775386009630),(912,70125556755956282309288089),(913,3416427),(915,3481963),(916,8437754774572535226245860290609156),(917,1121523315238051993),(921,3023201),(922,1387225244737429554),(924,409872650027114521),(925,227055728476210),(926,195720318378052),(928,14967029935),(930,210019204644991),(934,28186763326),(935,70730499380199700800520388),(939,3800421137437094912032),(941,33249260510084283572494386),(942,1121524415823077435),(943,13135541000641639415844),(949,25636626479),(950,2170443155347414701820859834843140),(951,77380661344273531932197032),(964,231453036789830),(965,193520154026009),(966,170427993677846),(967,66527634800695),(968,1788045606406217762),(980,1585395725117882474),(986,196823789453415),(996,1630429523173269578),(998,1148544913472209071),(1067,8560329690579088072873),(1068,972895730301067417),(1070,66527030820914),(1074,136903896236219),(1078,15906726044),(1079,4058770141607283581001),(1081,66527836299302),(1083,3383607),(1085,572007186294161470),(1089,196819762864166),(1092,1144050657008746559),(1096,15772475570),(1099,3481957),(1100,1148548761293119647),(1101,3481959),(1102,2941239),(1103,33249408106538926319484966),(1106,66527030706212),(1107,8523817019),(1108,1121523313090568328),(1109,38387453542908282603651134),(1110,17181548747),(1111,169328817659940),(1113,3383659),(1114,199018987479082),(1115,1396163717401862169),(1116,1121515067961319577),(1118,195720318345252),(1119,3383655),(1122,3449209),(1123,77380661353286779440382120),(1124,1414163272303042586),(1125,1558366973212639306),(1126,1540287703517159503),(1127,3252551),(1131,3383639),(1133,1040449725718405270),(1134,20669939717),(1135,20671053829),(1137,3449175),(1138,1153058409308037273),(1139,13208364209366475857993),(1141,3088753),(1142,8121049156),(1143,3383679),(1145,25636626463),(1146,851234210206638116),(1147,23622975517),(1149,9408961002557383819454),(1150,3137657),(1152,1153051261610393804),(1157,1153058408234655928),(1159,140754603065503),(1160,169881123831858),(1161,3481897),(1163,855786745887121558),(1165,9408961000357420925096),(1167,1860056470931521615),(1168,8523817022),(1170,8523309097),(1175,25636626487),(1176,170428463505446),(1177,170432825581606),(1178,990910679573176521),(1179,3514649),(1181,3416421),(1182,8523817070),(1183,3416373),(1185,109416420787294906291683370),(1186,8560329705973257519272),(1187,8486186866133690556440),(1188,8120926281),(1191,1035944475011383378),(1193,572013784102199369),(1197,196819964190790),(1199,111229809381584671976816743),(1200,66527366266918),(1202,441397847418920998),(1204,23622918176),(1205,169328481959956),(1207,210015244214327),(1210,1153051261610393786),(1213,846779546229620799),(1214,235302065684539),(1217,8781690634857973596329),(1218,20670013476),(1221,175925820317728),(1222,175926021677081),(1223,169328750338073),(1225,210015244607591),(1226,170428463505430),(1227,170430141227039),(1229,188573157048379),(1231,12101455969506814402628),(1232,170427993604118),(1233,1441321209710395437),(1236,1603340847549096009),(1237,9371999949412451016790),(1238,202317387866160),(1239,202317522370633),(1240,1121514518205505662),(1241,1153050162098766010),(1242,25636626539),(1243,140203773485214),(1246,175926021685273),(1247,1441221703773937689),(1248,25636626491),(1252,23623073865),(1254,130857723322538),(1255,1540278906819895321),(1256,1071985919098437788),(1259,66523809259540),(1261,414378999977271321),(1264,8120926233),(1265,441400597741617202),(1266,1148554809949610199),(1267,172627486793754),(1268,1612349146650828835),(1270,20737679415),(1271,1148547663124029642),(1272,3449191),(1275,69822679760934),(1276,33249260510079333622497321),(1279,1121523315238166681),(1283,1148554809748152473),(1284,195720318345257),(1285,15385557452097843511332),(1286,968391031162069145),(1287,140754602672239),(1292,3449189),(1294,3137905),(1295,8523702345),(1296,140204444549336),(1297,71335294344902343942168755),(1298,140202699579566),(1299,69826169618494),(1300,175925887311897),(1303,140753260683451),(1304,15168135351),(1306,193520221102105),(1307,202317387923497),(1308,4058747620859629420614),(1312,1548453),(1313,3481969),(1316,968391031027605652),(1318,103371643980144692064608338),(1321,169328817692708),(1324,14832804012),(1325,1148536666665304238),(1326,15705358435),(1327,210022157467775),(1330,12483739699),(1333,170428262178854),(1339,15906717853),(1341,8523251547150365376681),(1342,13135541006139197554724),(1343,1121516718034206873),(1344,8523817067),(1345,196819964190758),(1353,1148547113099706558),(1354,963886878690828311),(1355,121510330605755),(1358,15705210989),(1360,1396146124410462255),(1365,188022595969094),(1367,1071985919434211494),(1370,1058450378587521197),(1371,13691756731),(1373,69826169520169),(1376,140201558532283),(1377,1396149973305188390),(1378,188022595969046),(1379,126458199302230),(1380,15436775523),(1381,30830375736082308503060484),(1385,3652793136153727483908),(1390,572016533485207614),(1395,1153058409308414153),(1396,1153058409308397769),(1400,1148554809681027273),(1403,1153058408100192409),(1407,17047027771),(1409,990910129816936596),(1411,3137857),(1412,69823149604889),(1417,202317522141225),(1420,169328146489385),(1422,193520154026057),(1423,990910129817288857),(1427,999917878961954969),(1428,999917329071923353),(1430,15385557452097843511337),(1435,990910129817329860),(1436,3959873577),(1437,128657222639702),(1440,24696963149),(1442,21475319839),(1445,128657222557782),(1447,136355146301539),(1452,1121513418693992617),(1454,1540292101295194191),(1455,11806817010670994260027),(1456,188022327042067),(1457,83570937184261),(1459,193519348686880),(1460,9150639029325103300719),(1465,1477228511835529224),(1466,126458065313903),(1472,10403119253),(1474,8781690634857772146863),(1478,1558295504352665629),(1480,23622557717),(1481,175930383753241),(1483,23623073869),(1484,8523309081),(1486,231454110531634),(1487,1042448884796196915239958757426),(1488,175926021677097),(1493,13356478654934936109130),(1497,120960776315083),(1498,342297763620593673),(1501,126456656478375),(1502,1878059875398467634),(1503,116561655693464),(1505,233653603762249),(1506,58829375422505),(1508,210022426263679),(1509,1896075923175432265),(1513,175926021685295),(1514,10183012588691168362517),(1515,66524480421908),(1516,990910129817362633),(1518,169328817414163),(1522,1148544913002586302),(1523,27985068067),(1524,28253503523),(1525,486442641329258546),(1526,178125917454405),(1532,23622975519),(1533,1342104577746755623),(1534,66527701835824),(1541,8523224525002509721750),(1549,162730472685604),(1551,1153058408301404313),(1552,1153058408234295449),(1553,28790358048),(1555,102266796236921),(1558,544989437089210418),(1559,1396185707164614694),(1560,1062978720179380399),(1561,20669939757),(1564,13578199813512034140207),(1567,21475344413),(1568,175926021586973),(1570,1458275),(1572,66527634800690),(1574,11437553313092523515929),(1579,544992185868279881),(1584,1044962122311262411),(1585,1585442998010216480),(1588,12819243180),(1593,1053952275243008106),(1595,59380540596265),(1596,1540287703517159497),(1598,1261055728110739475),(1599,20669816852),(1602,1148547113099509926),(1607,1387235141550932070),(1611,1071983720075550886),(1612,169332106354748),(1613,23891640325),(1615,1044962122311213222),(1616,1153058408100339881),(1619,945889565199456730109604151368),(1626,4685914397519326462002),(1629,124809335447700),(1630,128653061865505),(1631,1441272834487590974),(1632,1153058408100077721),(1633,130857387614374),(1638,11437936188887758004327),(1639,1540278906819960863),(1640,14094852773211485650975),(1641,1333105624627855385),(1642,169328817659924),(1643,195720317820963),(1647,8120770585),(1650,1040442027123564713),(1653,77076954059755491511574681),(1656,140201558532279),(1658,7382851625),(1660,9408879927317589729454),(1669,129757137699003),(1670,1603410124566347844),(1674,11806952137353191014462),(1679,139652205330600),(1681,1117021362931138618),(1684,94909827262544455701856282),(1697,1153061708111864023),(1698,128657088905326),(1708,1720501513976463487),(1715,103371644043178590817894455),(1719,1035930177400258623),(1722,900822188578897983),(1725,1035927976698961979),(1726,130857655902378),(1731,210022157435007),(1733,103371644043204984465670198),(1736,1053968764762898500),(1738,15772106934),(1741,128655075156022),(1743,1720503712730833002),(1745,210022425870463),(1747,14228455461),(1749,1720503712730832999),(1753,954863187835805735),(1754,14228717649),(1760,195719647174733),(1765,1950175198159503420),(1767,117660227125299),(1773,227055728476219),(1774,1243039128766054421),(1775,128658296529017),(1781,34088820293673),(1784,77077655112609079869554862),(1786,1053959971824058454),(1787,66524413313044),(1793,23891599405),(1794,1445781935498248251),(1795,69823149596697),(1797,172627285237786),(1802,136902687924377),(1808,15772115127),(1810,175925551816736),(1811,12987949109529419816992),(1812,15503679671),(1814,972895729562869913),(1816,1657434625310310508),(1824,70730646706404276883505207),(1829,1387226344249278523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c44f788ad1201 0x219402b80670be2 0x19202bc04f008e 0x15c13682f50be2) (w 0x85c19c4057808e 0x1394499805902ca 0x18443448247115e 0x2942d286490ed2)) (q (w 0x1d8c4718695083a 0xfc251814b125e 0x1fba02cc1a7105a 0x164032c3150476) (w 0xba449787690c22 0xbd416385f10296 0xfc02b84750b9e 0x13c023886500b6))) (q (q (w 0x7042d8894480af 0x122a02cc1a106b2 0xba403240678be2 0x16c01f87690c22) (w 0x12fc2a5815080cb 0xb1c0328d870ba6 0x13c17a85cb04da 0x15c033814b00b6)) (q (w 0x68464b4065808e 0x174c25f8c310a96 0x288c2d1406d9b0e 0x13c55b84c30722) (w 0x12fc666883080e3 0x36cc41840778d2a 0x52c02d803f1266 0x30c402c408b8d2a)))) (q (q (q (w 0x1b43b180770116 0x19403885cf04da 0x19c0a5805b009e 0x2aa023c04700ae) (w 0x12dc04b404f8c6e 0x20cc00488e5152a 0x17c44328247008e 0x16c01f8499105a)) (q (w 0x15e023805d1a8a 0xe240b3879104bd 0x12dc56e88b509ca 0x18444d18c3f153a) (w 0x1d843b486890e46 0xba449789f70ec6 0x17412380570296 0x16c01f877b1066))) (q (q (w 0x15e4328009008e 0x12dc29b8bc30cad 0x16602e87e30fb2 0x6543328c7d0795) (w 0x1a6c3c689a102d6 0x8f404b86e90c9a 0x135c1ff8059013e 0x11c01e8009034e)) (q (w 0x16c01f824716c6 0x16602b86f90b4a 0x208418285370da9 0x1be45748059107a) (w 0x11c02e80570122 0x3134109860680b3 0x6fc17489a3187e 0x237441e87dd116a))))) (q (q (q (q (w 0x12dc3f14065848e 0x1941ff823d0cb2 0x1c8c47186890012 0x30bc3b486110ec2) (w 0x174c3b18695048e 0x52c023805d007a 0x19602d803f0be2 0x15c37c809100b2)) (q (w 0x12ac1fb837e80b3 0x1640884067894e 0x10a40a5804700ba 0x60464f406d8932) (w 0x16c01f85010bf6 0x43c0a5804700ba 0x91c32c84b309ea 0x16401f8df507fe))) (q (q (w 0x52c2e987630012 0x16c023803d00ba 0x26bc24a407180da 0x22e12385f880ef) (w 0x10742e680a5058e 0x11d423c8c9b047a 0x19cc50c868911c6 0x125403b83ff0e62)) (q (w 0x1c42f88ae91bea 0x174036803d0012 0x15c023805b007e 0x8ec140406d80b2) (w 0x184416382e9062a 0x17402c85d30ed2 0x16c01f85f10296 0x15c55b84870b92)))) (q (q (q (w 0x1c6023806d0a6a 0x13041ac874f0855 0x121c023803d0816 0x1c403685350b9e) (w 0x251203bc057086a 0x10d4208822d063e 0x1c74014813a811f 0x104404785010b66)) (q (w 0x16402d843500ee 0x14d42e784890b96 0x15e02b806d00e2 0x15c6fa83ff00c1) (w 0x2423a85f10296 0xf42e785cb00ba 0x16c01f829d0b4a 0x1b429a8059008e))) (q (q (w 0x19f45fd405780e2 0x27a420189430842 0x19643918e031506 0x1cc43978a1913e2) (w 0x1746da8a9d0b1e 0x21940048a5d053a 0x15c41880470ef6 0x16602d803f048e)) (q (w 0xf4c45e82cd0f91 0x100c394893b0e46 0x1641af82470d52 0x16c01f805d153a) (w 0x1dec4328009082e 0x15c41880471066 0x712038c09100db 0xb3406a407793d2)))))) (q (q (q (q (q (w 0x24ec3918a0b099a 0x91c35484030e52 0x8a43b987f70a6e 0x23c121884a811f) (w 0xfc510850d06be 0x10d452e841700b6 0xf4004805700da 0x23e023805d00e2)) (q (w 0xd8429b8363021d 0x52c720892f0776 0x1b402d803f011e 0x11c02e807100ae) (w 0x173c163800c80db 0x265c030864908ea 0x1a5414e85a5132a 0x1da430887610ec6))) (q (q (w 0x16c01f82e90bae 0xf400483ff00ae 0x2092006c535008e 0x1fd45218e15135e) (w 0x16dc55d87650fc2 0x16c01f82e91792 0x212c29b805d1076 0x18602b806d008e)) (q (w 0x17c44718cc11499 0x16c41289af0e62 0x1b4023805d1076 0x17c4650407180ae) (w 0x1694030808f8142 0x11c425853700e2 0x50c1ff85a50142 0x1b402b883b00c2)))) (q (q (q (w 0x11c425805d0486 0x91c354406180ae 0xf400483ff00e3 0x1fc443787730fee) (w 0x1b402d803f0e2a 0x11c02b8a5d00c2 0xa02055c04700ba 0x37d41ff824713f2)) (q (w 0xfc055803d0012 0x15c52e805b00da 0x2ae023805d00c2 0x1d6c006808f104d) (w 0x1b42d28537107a 0x174030805714ba 0x91c055803d0012 0x36023805b007e))) (q (q (w 0x1de41e9842700ed 0x1c8c521889b104e 0x1b94650893b0d3e 0x2fc11e80650dc2) (w 0x2402d806d007e 0x297402e886f007a 0x1f62047c04700ae 0x2c603680651942)) (q (w 0x3854413877900e1 0xfc437808f0162 0x18402b8a5d00b6 0x241ff800d00ba) (w 0x1c602380ab007a 0xb9c317809b0fb9 0x36c2f88c1f01d6 0x100c22c80a10e1e))))) (q (q (q (q (w 0x174c54183bd1756 0x22fc45988770e76 0x15c52e85a511de 0xf4006800900ba) (w 0x11c41e80610156 0x1b403882470efa 0x192030c05b007e 0x1b421f8ca11172)) (q (w 0x26bc030872c80cb 0x1b403880651042 0x3402380ab00ba 0x1aa41af8059001b) (w 0x20c402e8a9d048e 0x16c01f877b1066 0x1b42518057008e 0x3600688650012))) (q (q (w 0x69c023c5f1089d 0x23ec2f6857c80af 0x9a4006805700b3 0xb1c2f8815a80af) (w 0x340578057043e 0x166006805880af 0x24448d405b84d2 0x16e02d8061886a)) (q (w 0x2b435684550cb1 0x56c16386e3062e 0x93c3ee81590be2 0xb74410800f0012) (w 0x2b1c016800d015e 0x16c03080570fe2 0x345d080ae80af 0x340578d7b1c0a)))) (q (q (q (w 0x1a24647405b8fea 0x19600680618d5a 0x28a410a81b30fc1 0x1fd400680af0592) (w 0xa6014805b00ca 0x3405782c90549 0x344ba405b844a 0x257c357805a80cb)) (q (w 0x15fc02e80650a6a 0x11c00780290be2 0x16e00682a6808f 0x38944df83ef0595) (w 0x184462684af074e 0x1d9c3b486950d22 0x1b60ac892f0ec6 0x1c628a81cd0a25))) (q (q (w 0x23e718853718e5 0x2ae17185db143a 0x19e047873300cd 0x23e312847708bd) (w 0xc12056c1570979 0x1d8c3b38bcb0d22 0x1122058c55514be 0x2205bc5bd0afe)) (q (w 0x17403340bb801e 0x34c382806788ea 0x34e2f88291001a 0x342f880670edd) (w 0x19c2f880cc80cf 0x2bc427780d3001a 0xc043f8406780b6 0x34e00680af0fba))))))) (q (q (q (q (q (q (w 0x2640b881831835 0x323c46683a7083a 0x19bc34488e30d22 0x191439c86ad0d62) (w 0xb240ac8a2908d2 0x251c1ff800d015e 0x2bc007800907fe 0x2660698067001a)) (q (w 0x52c4e08b070c81 0x7f206ac00d015e 0x1a443568343074e 0x25f432c89e30e72) (w 0x1f4c0ac8469096a 0x2641ff87730fea 0xb2406a800f0012 0x19c00680af0492))) (q (q (w 0x1704047406781a6 0x2bdc2f8805a8133 0xcf4247406780ce 0x21ec23b847917f2) (w 0x1d9c0048a430d22 0x270401c8a7f0eca 0xfdc2f8814b05c6 0x1be43c0883b104a)) (q (w 0x34e00680af1982 0x2bc3f08d6f1c0d 0x267c2fe40d5801a 0x9844d78b410996) (w 0x1ce468a82db141e 0x290c30885f107fe 0x50c09b86890d96 0x1bfc38087070142)))) (q (q (q (w 0x35416483f702b2 0x20ec41287e10d1a 0x1694069812b0f02 0x2bc124806716b2) (w 0x2e643ec40d5801a 0x34057814b0162 0x354033812b16b2 0x1ab41a181fc8163)) (q (w 0x19644f18691074a 0xb2425a897d17d6 0x1de40ac84690e72 0x36e1ff82490fb2) (w 0x3961ff899b18f1 0x1c5c1a1818d0559 0x1a8c4f1820305b2 0x15042a1846300fe))) (q (q (w 0x11a439c82c9096a 0x3943ec877901b6 0x5da03fc24907fe 0x8d40de8719085a) (w 0x5bc0b982db05be 0x9844c68b45063a 0x1a244f8861117ba 0xb240ac86ff0e0e)) (q (w 0x1df41828821158e 0x3c004807f0fba 0x2d6414780270162 0x92406a80670256) (w 0xb403fc00d015e 0x3b4247402d80ce 0x17640a78b4101de 0x2c62aa8821158e))))) (q (q (q (q (w 0x2c463c8d7506a1 0x238c4f88a43053e 0x27043b187651432 0xb40a58a7f0012) (w 0x19c0958b5900fe 0x34057824901aa 0x19e1718b08805b 0x372a03fc6890e69)) (q (w 0x12ac050870701c2 0x1f6c164815900ce 0x140400680af0b4a 0x1212058c02d01c6) (w 0x164c25486891632 0x20cc29a823b0d5a 0x17243f782a500ba 0x2842f880e10086))) (q (q (w 0xb240ac846900ce 0x20b423c877b0fb6 0x169407180b108ea 0x340578249005a) (w 0x111402d40438a02 0x10c004800f007a 0x2d045b9848e807b 0x22a40868bf90032)) (q (w 0x152c3658a430d22 0x24c3b187650ece 0x52c14b875d1382 0x1dec6da800d015e) (w 0xb4416803d103e 0x8ac06688328033 0x642f888e50fde 0xb401e881f001a)))) (q (q (q (w 0x11241ed8bbe8033 0x66016803d0032 0x98c3308e030369 0x184444b889b0dfe) (w 0x167c32b86590d1e 0x1f6c564815908d2 0x128c124877b1062 0xb400c807d0012)) (q (w 0x20b400680af0592 0x2b244f1403d805a 0x253a021c8310682 0x20b4021881f1c2a) (w 0x6403e84a3007a 0x34057802d0492 0x17c42bf809c8033 0x207c21c83091a3e))) (q (q (w 0xeda016c019001a 0x2bdc2bf87050912 0x6421a800d0be2 0x135c02d8a210a1a) (w 0xf600c8091086a 0xa4409f83751419 0xf401640438032 0x135c0238018805b)) (q (w 0x2bc57f802d06be 0x5043ed403d801a 0x52c04885551732 0xf400c800d015e) (w 0x2c9c1f685bc808f 0x24e14780b3087a 0x3403280b706d1 0x11c049800f051e)))))) (q (q (q (q (q (w 0x64016835f007a 0x62016c0470be2 0xf401680478122 0x70413f842e805b) (w 0xf621a889106b2 0x2bc01e805d0155 0x941ea814b001a 0x9600c89ff0256)) (q (w 0x1ab43448091191d 0x143201ec00d1a2a 0xf414880430122 0x340a580251ade) (w 0x1432012c02d0032 0x6414880430126 0x11c0308214807b 0xb2401e87e102b2))) (q (q (w 0x94016800d015e 0x10e15c827a807b 0x9600c8025007a 0x414152807f0d59) (w 0x20c412482c913fe 0x34057802d004a 0x18440fa40198032 0x2bc2418d590ed2)) (q (w 0x9600680190296 0x10e41a98623085d 0x9400c803f0296 0x340578aff0332) (w 0x340578aff0122 0x942e889b0804b 0xb2410f87ee805b 0xfc00680af1062)))) (q (q (q (w 0x17c4573803d8032 0x92023c02d004a 0x100c2fc40618be2 0x1a4c0ab893f0d46) (w 0xb2416e89950e06 0xd2c366407f896a 0x87c3b9807f012a 0x3c0048a650592)) (q (w 0xa5405f800d015e 0x9401680611216 0x9600c803f008e 0xb740128deb0fe9) (w 0xfc057802d0852 0x96006801914ca 0xfc0068b39015d 0x8b4359402d8032))) (q (q (w 0x38c2023c019001a 0x350c02e87f70a6e 0x23bc4b780a10be2 0x169434586851486) (w 0x6401f800d015e 0x204023405d804a 0x244014805d04c6 0x299405782c9005a)) (q (w 0xa6012800d0032 0x105c26b805715fd 0x6401f8029004a 0xa6048800d015e) (w 0xa400685f11365 0x11e022802d801e 0x1cac3bd806d0fb5 0x299401480470296))))) (q (q (q (q (w 0x340578019007e 0x16c4f2802c808f 0xb60148831008e 0x207c19f829f0bc1) (w 0x1a0c56484e109be 0x1d8450c869513e2 0x52c3a285550ec6 0x135c00c803f004a)) (q (w 0x340578029005a 0x15e2f88c20808f 0x2401285a50105 0xa401684d700fa) (w 0x15c0068019015e 0x281c14a4029808e 0x17c401480630a1a 0x135c0128019008e))) (q (q (w 0x231c1b44025805a 0x6400685f100ca 0xf402d800f004a 0x63c009861e8053) (w 0x1a8c4b280a50e2e 0xffc36f84b500fe 0xb7410f87f10ee6 0xb1c094890f0a96)) (q (w 0x16438d815b0bd6 0x940148a650be2 0x34057800f0012 0x4e00c803f09ae) (w 0x35ec3fa8e051741 0x4c00680af0032 0x11d44e484948027 0x17c44638ae90e0a)))) (q (q (q (w 0x6401486b10d22 0x4c006800f004a 0x11d425b83c28053 0x17c446387050fee) (w 0x4c0068a65015e 0x1fc41ff80190ee6 0x1b5c0078009004a 0xfc16e82c90052)) (q (w 0x16c00680af0032 0x184461f85f88027 0x2c033896f0ed2 0x1a54532826300be) (w 0x2bc164868905ba 0x1d3400c803f001a 0xfc00680af05ba 0x3304416400b8032))) (q (q (w 0xa601280130be2 0x180a016c0250fba 0x1a8c04b83430c92 0x33044188ac91472) (w 0xb41ff801314ca 0xfc16e86ad131a 0x1c6c2f5890f0a96 0x2401280190be2)) (q (w 0x28400680af001e 0x188201ec5a50016 0x83425a86a30e2e 0x2d14532803d0ee2) (w 0x8dc35089e701e2 0x263401683ff062a 0x152c01f82dd0d5a 0x17c438d85eb121e)))))))) (q (q (q (q (q (q (q (w 0x3c00480250032 0x28400680af0592 0x26201ec5a50016 0x37430381cf08ee) (w 0x1144728cbd0ee2 0x17c401683ff007a 0x262c18a8239046e 0xa844c68b45187e)) (q (w 0x299435086ad0dde 0xfc16482dd0026 0x2c050800f0012 0x3405780190b4a) (w 0x29942818b9e805b 0x241ff88e30026 0x169400580a1001e 0xb434a8ac30302))) (q (q (w 0x2bc00c803f05ba 0xefc069403d801a 0x1e2432c84dd1062 0x940098a650526) (w 0x284007800907fe 0x1a5456185a50016 0x6401f82dd005a 0x11601e800d015e)) (q (w 0xf40228b9d0fc1 0xb7453288b707fe 0x2c050800f0012 0x2bc01686950b4a) (w 0x3e00c803f001a 0x1a442f88ca10609 0x1f7441689bd0d62 0xb2401f82dd0026)))) (q (q (q (w 0x642d2800b0142 0x3c012800d015e 0x2c050800f0052 0x17d44d7400b8b4a) (w 0x3e00580bc801b 0x9f2009c0df0c41 0x1dac13b40198972 0x258440b402591e6)) (q (w 0xb6005850e8053 0x213201ec00b0a11 0x2c3f2403f8016 0x11e0058834808b) (w 0x113202bc00b107d 0x2c41440598016 0x176005880a80b7 0x2142030c00b0531))) (q (q (w 0x2c2f940638016 0x19e005878480cb 0xa6a036c00b0ff1 0x2c028407d8016) (w 0x1fe0058d2280a3 0x2222041c00b1a51 0x2c1a740918016 0x2660058b4e8127)) (q (w 0x2da204ec00b09f9 0x31a453d400b8016 0x67467285830386 0x325c12884308157) (w 0x302c14485a106b2 0x11ac00440af833a 0x8c28280aa8163 0x2be05980ae8157))))) (q (q (q (q (w 0x19a05bc48717b1 0xa3405740bd8c62 0x3362618520815f 0x82a000c001032d) (w 0xa407a40a7814e 0x34e64d86048053 0x22001c0030009 0xe6c00440058726)) (q (w 0x36e246800881ab 0x2206ec4910011 0x3e400440e188fe 0x396236800881c7) (w 0xe72004c4710011 0x114425040eb88a2 0xe125800281e7 0x62042c4c30109))) (q (q (w 0xffc32840198b32 0x15c02e80f50132 0x12bc58e80ac81ef 0x2ed44b440ad87ee) (w 0x2c4c1b58367075a 0x179a07cc3f703d2 0xcfc05640ff88f2 0x3e61fb859501f2)) (q (w 0x151c51281d71399 0x10cc678807b0bde 0x118c4d64103892e 0x4ba087c277020b) (w 0x2adc088c07b0a8e 0x125c05b84331582 0x23dc0a9810e822f 0x43e1fb8969015a)))) (q (q (q (w 0x32fa082cc410209 0x11942fe856d0436 0x1744555833d0237 0x1d2446b87511486) (w 0x2ec58e87550c22 0x252423a83f711ee 0x1d4c348896902a6 0x80c054411d8b5e)) (q (w 0x14ec29c81570832 0x3fe23b80fe8153 0x23dc2af8551135d 0x42c08a411f87ee) (w 0x1bc5b0815708f2 0xd1c36083cb0406 0x2aac56283ef07ea 0x118c5ae86be8217))) (q (q (w 0x42c47b8a371626 0x14a085caab07fe 0x2f942f787cd01fa 0x14dc03140fd8572) (w 0x15e415c81f2822b 0x3b41ae412399e2 0x49e34f8683171a 0x145a095c0ef0559)) (q (w 0x97a098c15702a6 0x13940018c3f0b12 0x39209bc05d00ce 0x103209ec1df0e82) (w 0x4fe0708437066a 0x1720a0c4411269 0x514004414399aa 0x36c02941458162)))))) (q (q (q (q (q (w 0x2adc15e405381ba 0x36e1cf853d0392 0x2ca206ec12301f9 0xd2c50640fd89d2) (w 0x39e07382c2828f 0x33446538b5d0e3d 0x52e1ff85d30ed6 0x1a7c3918a430389)) (q (w 0x1d2c3a8817302f6 0x5362d386090e1a 0x26ba0a7c2d908c5 0x220a8c5a711d6) (w 0x102071c0e301aa 0x1bd2002c52b000a 0x9720aec47b04de 0xccc2f24165874a))) (q (q (w 0x144c3b6851482cf 0x5ae288811500ce 0x296420781210b9d 0x227a020c5490082) (w 0x18c01f82dd0a9a 0x153436e4171849e 0x45401f804500b6 0x1564087417580c6)) (q (w 0x290c07c833f02ef 0x1d4c49b80c70d22 0x1d4433883f706ce 0xf4a0becd910b5e) (w 0x24ec0be8825035e 0x5f605d85af0e96 0x60e2e48a970b95 0x1d543088c3f0c01)))) (q (q (q (w 0x57e172815e830b 0x239a044c05f0111 0x17320cac4b50aae 0x33e46f8419780ca) (w 0x125c3858ac1144a 0x1d244778da28333 0x26d4275419f8b5e 0x1e412a41ab8bae)) (q (w 0x14dc6248253030e 0x16bc3a88a430e92 0x207418c83ff10a6 0x6ac06387e71082) (w 0x1d4c47788d7126e 0x6aa0c3c5af0e92 0x2ecc0a241b391fa 0x7061908008837f))) (q (q (w 0x59c2828c6101d5 0xecc2ba852e839b 0x6fc20741cf87f2 0x1f5c4e087e6837f) (w 0x12dc1238c2c83ab 0x67c429880d1082 0x76e53b808c83af 0x1ea0f0cb810381)) (q (w 0x1ea0f2c62d0076 0x2c20f2c1e505aa 0xc8c29841e99766 0x19dc68541eb8642) (w 0x104a0f6ca2f0282 0x46609081190382 0x7066e78df71025 0x2055c28d0155))))) (q (q (q (q (w 0x2b1448f876b18fe 0x1d2c49f83ff03aa 0x16ac3a488d711de 0x264124849c83ab) (w 0x286050805701ea 0x76c436812102b5 0x61e0c380a083b7 0x19420781db0b91)) (q (w 0x28c40eb41db80b2 0x16c50f806283af 0x104419181d703df 0x1940078a2f011a) (w 0x76c24480e100b2 0x7060ea81c0811b 0x75602d860f01e9 0x56c09280810382))) (q (q (w 0x11d4070808d030e 0x194007805903b6 0xb6c48b8da280b3 0x364067800f0bae) (w 0x104c5178059081a 0x1d244778065061a 0x95c4bd40598b56 0x23bc0cf85d703f2)) (q (w 0x1643a48a590062 0x60c51781ef0b56 0x772018c065001e 0x23bc6be8a5f170a) (w 0x24f43a484830a96 0x16600785ab1242 0x290c348847708c9 0x21ec3b287670072)))) (q (q (q (w 0x3d417189c107ee 0x164033805b00ae 0x4842098323063e 0x14d443681010232) (w 0x1c140ad85c9040a 0xe60188065001e 0x297a02cc1b303dd 0x174c2a589d1097e)) (q (w 0x56c0fb81d511fa 0x11d452c848900b2 0x3c03280310072 0x50c4f6805c8063) (w 0x2e0419084128073 0x7a407280b1086e 0xfc4039847a80b3 0x1bcc00f863f13c2))) (q (q (w 0x24bc01282790faa 0x24fc49d842711e6 0x24dc06386910e96 0x174c2b284b70ea6) (w 0x2d42d5874911de 0x16ac3a488ef1b3e 0x7c1948a30803f 0x82420b8b810012)) (q (w 0x26070805900a6 0x7e0cb8335156d 0xc40708009163e 0x2400f84128013) (w 0xe9c0ae400981c2 0x194517401f8956 0x2c714809080a7 0x1cf202cc5d30bae))))))) (q (q (q (q (q (q (w 0x5ec269406586ca 0x2e44209801f065a 0x12bc03280cb0102 0x4fc55b407382b2) (w 0x112046c0e1032e 0x191c348808d00e6 0x1643b187671432 0x16c08a80630132)) (q (w 0x384029800900ce 0x6da004c00f0062 0x24bc2b387d502aa 0x367c05a8b1d084e) (w 0x23bc348874b1276 0x1d4c49b80c70e92 0x38a46ef40598b56 0x368a02cc00900b2))) (q (q (w 0xc402c84371c5a 0xbdc2e9405991fa 0xc6c550827680e7 0x1a443088b6700ea) (w 0x1da416886890d2a 0x26c06087630ece 0x244497824706c2 0x2360ac806700ba)) (q (w 0x19406580811975 0x1a4425584af08ea 0x1d8c3b38a190c8e 0x5640468a3100e6) (w 0x18c08a805b008a 0x11dc1d8406580b2 0x4dc197838907e2 0x1da434486111346)))) (q (q (q (w 0x24bc12387630eca 0x10dc716805d0122 0x18c04c8065017e 0xc402c805b022a) (w 0x5cc2c440098012 0x14c004405984f2 0x19623b83a88013 0x512004c009001d)) (q (w 0x3845818b1f0642 0x270466f87d6811b 0x16ac3a488ef011a 0x203a058c0310012) (w 0x1d5430880b116be 0xc4004808d0b56 0x294c0bd801e8163 0x1ac43448691131e))) (q (q (w 0x5641648b930d5a 0x2c4022806701ea 0x2360048031011a 0x4c4058c4790955) (w 0x159c2138565036e 0x168a05ac76b0ba6 0x3cc02a8035806a 0x216459383dd064e)) (q (w 0x206466f87d7086e 0x2c743bb854b016a 0x23bc34889c10ba6 0x1d2c3a487531276) (w 0x240468c270b56 0x229c40740558062 0x13a02ac00900aa 0x18440378089168a))))) (q (q (q (q (w 0x1da41b08695024e 0xe45cc87630ec2 0xb8c164874500ba 0xc06b403981ea) (w 0x2c745a284b512a6 0x184419d803f1346 0x2bc34489f10d22 0x1d9c3b4843710b2)) (q (w 0x270457f80450ec6 0xb8c12489251732 0x105c01c80f504d2 0xc4046805500b6) (w 0x65a004c00f0012 0x2e0409e403181c2 0x2adc19b81410826 0xc602980e10062))) (q (q (w 0x13e0a08ab7032d 0xc200fc2d1003d 0x23bc0cf82570812 0x2402985ab0e92) (w 0x2cdc0f0840e80ab 0x13c02a84330113 0x4202ac00901c2 0x36ac0a5408d896a)) (q (w 0x241af853f00a6 0x16ac3a488ef11ae 0x3ec5f38010815f 0x233c65384d709b2) (w 0x2aac667891f04f2 0x86c46b88ef07fe 0x26ac714883a8023 0x16ac3a4874b0022)))) (q (q (q (w 0x175c2e980af00a6 0xd7c2d5874911de 0xeda008c0550012 0x368c03d803b084a) (w 0xb6c2a581110866 0x2adc21985d70ba6 0x23f40048011016e 0x26f461f801e8023)) (q (w 0x17412b803105b6 0x13c02285b702b2 0x1a4402b806701c2 0x7e3b486110ece) (w 0x19c5558acb144d 0x238c1af84d700c6 0x15c00f83ff17d2 0xc52018c0730ec6))) (q (q (w 0x78c5f684d304b6 0xbbc16c86790d6e 0xc400585150a26 0x454033829d06be) (w 0x18443b087231432 0x19641268be90ed2 0x18c02b801f07fe 0x144a018c0730ec6)) (q (w 0x27202ac1070aca 0xbac17680550716 0x2fa432c824d0062 0x1a7c391801f07fe) (w 0x26403987630ec2 0xa74004811500c6 0x39a00fc01100ae 0x29642e3845d03b2)))))) (q (q (q (q (q (w 0x7a018ca2f08ea 0x13c044401f80a6 0xfa027c43301c2 0x24bc4c9805d1c52) (w 0x63c04388aa80ab 0x100c46d803f0016 0x24cc27289a3012a 0x17461f824706c2)) (q (w 0x18c08a80670122 0x2e04199841080e7 0x1b40e4843b0586 0xfc0058a090a2a) (w 0x1cc12b8a310982 0x1a2434a87230c22 0x1d8c3b087691432 0x18c04c804f00aa))) (q (q (w 0x2adc2198011022a 0x14c004801f016e 0x3540b3400b801e 0x23bc00481ab14be) (w 0x462d5800b0e92 0xffc5f3808d0295 0x270447988131556 0x175c2e988df0436)) (q (w 0x24fc47788d70022 0xd7c2d5874b0e92 0x2cda008c00b0012 0x51c3eb401f8666) (w 0x270400f847513c2 0x2400580110e8a 0x3840df401191fa 0x3394448401f8882)))) (q (q (q (w 0x12d401f808b00ba 0x28465a812701e2 0x1a243418083003e 0x2c243b18761008a) (w 0x2402b8aff1382 0xb24171824900ce 0x7e008800b01ea 0x175c3b1868906f1)) (q (w 0xb8c070840f0102 0x10cc008800b01ea 0xe2027c009003e 0x2e4c03680450876) (w 0x1da434486110db2 0x105c02785d70ec6 0x4407a82e3003e 0x26007800b0012))) (q (q (w 0xcf4232812d0151 0x2ec58e8969023a 0x1ffc3c788268017 0x2aac1ff80bd0016) (w 0x6c2008c0bb158a 0x32140c081a11262 0x2ec555833b0022 0x14d45fe401f89ae)) (q (w 0x11d416383130b9e 0x2c744a48969030a 0x30fc00f88211006 0x21dc3a88a430176) (w 0x1d4c348874911ae 0x2f42d487550c22 0xe60ab80b0803f 0x641e583e70559))))) (q (q (q (q (w 0x1a8c0d880a505ca 0x321412281a11866 0xcec01c80111122 0x2aac5628ccf17ce) (w 0x1d2c49f80bb07fe 0x1d2446b87511486 0x135c2d487530d22 0x1182008c01f017a)) (q (w 0xf3432785890186 0x6dc12f8bd70b2a 0x11e41878311021e 0x91c17382e50006) (w 0xfdc4b486f1017e 0xc144018b1d1292 0x2f400f80111042 0x24fc49d829d0176))) (q (q (w 0x1a443a88a430d3e 0x3442d4874b0ea6 0x2092008ce290012 0x217462484b5023a) (w 0x2ec1ff8d8b048e 0x7e2d4874911ae 0x91c0ca81910261 0x20ec58e89690de2)) (q (w 0x2ec00f88211006 0x226c3a5893f1276 0x1a443a488770ea2 0x2a00fc5a90ea6) (w 0x2aac3a88a4318ae 0xe43a488d7158a 0x2ec2d487530d22 0x23340a780a28017)))) (q (q (q (w 0x1a8c126800b104a 0xffc562803917ce 0x1d2446b874b0176 0x13e2d487530d22) (w 0x65407c85590261 0x20ec58e89690de2 0x168c259804f1042 0x440d4801f04ae)) (q (w 0x290c49f893b0176 0x1a443a8889b0ce2 0x242d4874b0ea6 0x7e2a089a88023) (w 0x26432c813513c5 0x13e0868067022a 0x2942b089110115 0x24c44d0815f061e))) (q (q (w 0xcec19e8c850302 0x14e12380bb07fe 0xdac26285ff1359 0x1b94521867106ce) (w 0xffc1fb8aab13c6 0x290c356811a80ab 0xcf402986970d2a 0x564027851100aa)) (q (w 0x434257847502a6 0x19c2e88b1d1392 0x135c05d83ff07ee 0x2a84082404f848e) (w 0x158416c809d02be 0x2b1420d80a5067a 0x2fa45218611132e 0x1c1c34a88e30cb2))))))))) (q (q (q (q (q (q (q (q (w 0x91c02786ff0e02 0x15c1ff806700ba 0x4c2027ce290176 0x24ec2ac85571c06) (w 0x1d5c3708a3908ee 0x31e41a084b5088e 0xfa029c3ff07ee 0x16c02b8053009e)) (q (w 0x2405d801100ce 0x182461c80588023 0x2d2c41e8b3b10ba 0x1d2443b87511486) (w 0x13e123877d0b56 0x12fc64289830341 0x14e06883770ade 0x16ac3a4824702c5))) (q (q (w 0x1fdc1cf81cc80ab 0x12cc404810b04fa 0xd7c02a885d1892 0x6b426b87511486) (w 0x2f9c3a488d7158a 0x1d4c348803907fe 0x24fc49d86f10176 0x14c71485ab0e96)) (q (w 0xffc20d833b0022 0x1d2446b80090176 0xe423140558b56 0xb6435b8033099a) (w 0x1a4452e86a3049a 0x2f9c49d81a90ea6 0x2ec1ff85ab0e96 0x6c0f240738012)))) (q (q (q (w 0x2ec12282470062 0x2b4c46581ec8063 0x201c6b380a50882 0xd7c01886a3096a) (w 0x388405d83ff0d3e 0xffc20d835f00e6 0x2ec3a488d7158a 0x1d2c49d81a90022)) (q (w 0xc600480550b56 0x13607f804d0635 0x156201817303f5 0x343435186090066) (w 0x1df449d8b4b107a 0x14e1a6805280e7 0x4c412680b10c29 0xe9403c807302e6))) (q (q (w 0x343459d8609043a 0x24ec378877d107a 0xf1c2524073927e 0x5542578075090a) (w 0x4c203dc24702b2 0x12ac25382f307ea 0x5cc01988a48113 0x97c04786bb011b)) (q (w 0x11dc23c845308aa 0x91c0c886a30112 0x1a443a488770d3e 0x24fc49d86f10ea6) (w 0x318a048c5ab0e96 0x24ec45284cd04b6 0x18443a986910e96 0x31204ec5ab0eaa))))) (q (q (q (q (w 0x104c230808100d2 0x167404e832d17da 0x1d4c49b874b0d3e 0x1622034c1590b56) (w 0x1aec03486a3011a 0x554032825f0c7e 0x2ad452c82750fba 0x244401825705f2)) (q (w 0x1d4c348835f0176 0x24fc49d86f10efa 0x44a032c5ab0e96 0x1ec257895b0b16) (w 0x389a034c08902b2 0x2b1c032407b8a6a 0xc403980531076 0x1d443a98a430d22))) (q (q (w 0x2405d85ab0e96 0xf22018c01106be 0xccc3904065848a 0xcec03680450a0a) (w 0x25c4f18bc5013e 0x2ec02b83ff00ba 0x18c04c80651c52 0x36c198405380a6)) (q (w 0x19649d87230e7a 0x1cbc04980790325 0x1adc33280650e2e 0x17416c83cb05f2) (w 0x914123824b049a 0x33d408a84b500ce 0x196031803f0a9a 0x1bbc04983730291)))) (q (q (q (w 0x1c5c39788970e4e 0x2ef432b865917d6 0x454031854d00ca 0x12d405d83ff00ce) (w 0xe9c1074065807e 0x1ce35b803302aa 0x25426a87b50515 0x238c4f88ac50632)) (q (w 0xb641e580730dfe 0x189c000407382b2 0x1cbc56288cd00f6 0x24ec46b86910c22) (w 0x1cc38487110e26 0x296413a804502b2 0x93402e82f9156a 0xd7c12282470496))) (q (q (w 0x1602000c0bb00ce 0x11e437481b70d36 0x276c4e7809f08ee 0x102c09d407387fe) (w 0x19d41c1837d0376 0x5bc01181d9039e 0x296424484870b8e 0x2cb40f68a0b00da)) (q (w 0x1cc02284410cee 0x19c05d833b0686 0x24ec7018a2f096a 0x11dc23c82028047) (w 0x1bfc4cb8089055a 0x238c2ac85570d36 0x8c5558a390dd2 0x12d405d83ff00ce)))))) (q (q (q (q (q (w 0x8e49d8e030002 0xfc0118e2100b9 0xc402b805300ca 0x8e004801106be) (w 0x19dc01988f5025d 0x5cc35c854b0882 0xb6c0af8013008a 0x64411e80a5014e)) (q (w 0x19c1af8603132e 0x1bf43498a2f096a 0x106c4668ac50e2e 0x12aa009c3ff0dc2) (w 0x15640ac8319009a 0x68c14684e1008a 0x5a414582850302 0x4c02e825705f2))) (q (q (w 0x1c5c56288cd012a 0x8c35586e10dfa 0xfc25a80650002 0xa7405d85d100a6) (w 0x15c033801106be 0x1852000c0310012 0x7c3788a3508f2 0x92c12687ff0faa)) (q (w 0x24fc49d859b048e 0x16a43a986910e96 0x4e29b811e8023 0x231400f80238f52) (w 0x1d44521874b1276 0x2f42d487530d22 0xc425b87a88063 0xc62d487530d22)))) (q (q (q (w 0x31243c580550661 0x209c3ec88ed0c12 0x1a4405d80110062 0x4605e85a90ea6) (w 0x20246cd8b1d023d 0x275c22540318ffe 0x2c0c58f8081065a 0x25244b48b1d08ea)) (q (w 0x1a443a8867107ee 0x24fc1238c330ea6 0x2c7a026c5a90e96 0x2244768475065a) (w 0x91c619804d104e 0x10dc01782090062 0x231400080bb0022 0x1d44521874b127e))) (q (q (w 0x2f42d487530d22 0x10dc30940118012 0xb40cd8a2514b6 0x22641ac81391986) (w 0x24008802d8ade 0x95c06e40118002 0x2400080110063 0x6bc0a688248023)) (q (w 0x1a44346404d904e 0x25a2029c5a90ea6 0x65406f801f0262 0x1d4444d8053096a) (w 0x24ec37887530d22 0x14e2d4874b127e 0x15607c819502ed 0x290c05d8053100e))))) (q (q (q (q (w 0x1a443a8889b0ce2 0x1d2c49d81a90ea6 0x37c03440538b52 0x1ffc3ec88250de2) (w 0x226c49f80bb00a6 0x1a443a488770ea2 0x6a43aa86110ea6 0x16a43a5893b0022)) (q (w 0x231401140538012 0x1d4c34887511486 0x16a43a5893b0352 0x14c710817d065e) (w 0x388402680110012 0x440d480bb00a6 0x242d4874b1276 0x154009884a8047))) (q (q (w 0x290c4628a5d003e 0x1a443a8889b0ce2 0x1d2c49d81a90ea6 0x33456040138b52) (w 0x171c0ec801503d6 0x19dc2118a590912 0x14e21b8a2f002b 0x24ec0d480130099)) (q (w 0x8c02985a90e96 0x4400080090176 0xccc1a5832a8023 0x2ec02080eb0332) (w 0x2dc55b84970866 0x45c2ef83948027 0x4e2198013145e 0x4600480010022)))) (q (q (q (w 0x66c2788a250c15 0x26b411a81bd038e 0x5bc25787011486 0x8e0ac83f7099e) (w 0x8c026cc230e21 0x56436e854b1132 0xfdc013804500c2 0xc402d822b00da)) (q (w 0x15ec0cd8cc28047 0x40118437005e 0x8ac0368099022a 0x44004805b00c6) (w 0x145433c81d08047 0x1a5439185890322 0x5ec0b982470cae 0x174398872f1486))) (q (q (w 0x153407e89af001a 0x1b4011803f02ea 0x45403180990456 0x19c000829d0176) (w 0x36008805b0012 0x1b2011c0310059 0x12d450484cf071e 0x8bc097402d807e)) (q (w 0x5fc0e181a51776 0x334a017c2211482 0x19bc017806d0312 0xb429a80e90dfe) (w 0x564026805d007e 0x9c0228e2100c2 0xf4008805b07ee 0x24000800d0046))))))) (q (q (q (q (q (q (w 0x37c44e81908023 0x9e09884ae8047 0x28bc00884370029 0x4c0048001001a) (w 0x592000c0090002 0x209c006c8ed043a 0x8745a2804e8023 0x1844409883d1006)) (q (w 0x22a009c5ab0eaa 0x273c0528b8d0592 0x312456288191012 0x235c34f801307fe) (w 0x1d2c49f88df0e92 0x405d8a650b56 0x141442b40138012 0x1b6442e87f7188a))) (q (q (w 0x4400688190492 0x1d4c34884d70016 0xffc3a5893f11be 0x235c05d8aab0676) (w 0x400485ab0e92 0x87402c400b8026 0x2d1416486a30266 0x373c5a5883d130a)) (q (w 0x237c3aa86111026 0x2c2d5874b127e 0x2e00080090176 0x26f44f380f10115) (w 0x202429382c9187e 0x18443418c491032 0x1d2c49f88df0eaa 0x26f4045400d8b56)))) (q (q (q (w 0xca008c2c9187e 0x1e416c86b7021e 0x874476853702e6 0x42009c4030c12) (w 0x4c40c88090a4e 0x1d4c34887511486 0x24fc46f87550c22 0x299400684030e96)) (q (w 0x37dc0e8400d8b56 0x1e420885190102 0x23b429b832d17da 0x1c8c17f817302f6) (w 0x16a43a88a430e96 0x10c00680ba8023 0x2e00080090016 0x362e0878b17a9))) (q (q (w 0x6dc231847704e1 0x46ca401585a6 0x6041fd402d8016 0xcec4488c850606) (w 0x15bc05d88131556 0x19f400681d2805f 0x362d684210c6a 0x1fc444880350605)) (q (w 0x98c006806f158a 0xb2412986d90d46 0x237c378802f0492 0x1a0c48988d70d22) (w 0x1d243a9893b127e 0x5a42d5874b0ea2 0x12fc2b785110176 0xc0c725402f8086))))) (q (q (q (q (w 0xffc44880351026 0x12fc2b780bb005e 0x16ac3a5893f02d2 0x2c000802d0086) (w 0x11dc5cb400b8012 0xbe52e885c805b 0x14dc2a6815100ed 0x20643fe881703ce)) (q (w 0x1c8c34f893b0176 0x226c521893f1866 0x55c0dc40318ea2 0x20244b480108067) (w 0x18ec019898b0036 0x1c1f986790d7a 0x261413181730b12 0x1a4430880310592))) (q (q (w 0x2ec20187530eaa 0x1d2c49f88df127e 0x2452e802f0b52 0x460008a650016) (w 0xfdc00f8195004d 0x42017c80f0037 0x2322008c0011b2a 0x26bc0e240318702)) (q (w 0x206403f85370a9a 0x14dc66b8882807b 0x290c44d8427007a 0x1d4449d869f0e46) (w 0x206440b85a90e96 0xb7c0da403d8176 0x1a443088b45062e 0x16a416487530eaa)))) (q (q (q (w 0x5cc1f9863b0066 0x30cc4c282630806 0x92405d893f0d46 0x237c01e80338592) (w 0x29742d4874b127e 0x3e42ac801a807b 0x13612286c28037 0x13541a2815312d1)) (q (w 0x205c01488730aae 0x541a2402987fe 0x64c02582190cc2 0x1b14332802b0052) (w 0x226c00383cb05b2 0x18443a986910ea2 0x24fc37881a90eaa 0x1a8c1ff84031276))) (q (q (w 0x205c25a85a90e96 0xbfc219802e800f 0x204c0038173031a 0x1d4444d86a307fe) (w 0x12d40d487530d22 0x24ec49f86f1102e 0x6a003c5a90e96 0x15dc52d4015896a)) (q (w 0x6e21981030696 0x9a401e804d000d 0x2ec000800b0022 0x33ac56340078012) (w 0x279c3f08ac505b6 0x340788bdd00de 0x98c25c84b5191e 0x92416480331866)))))) (q (q (q (q (q (w 0x235c34881a9000e 0x1d4c49d893f0d06 0x14442d4874b0e92 0x400480bb007a) (w 0x97a003c0110016 0x16242e08679059e 0x18ec6ee400b8492 0x11540b089e107e6)) (q (w 0x279c150840301da 0x1a0c351898504c6 0x361648249127e 0x22c1fa849f1319) (w 0xb7416484550b82 0x19c35180ed01e2 0x17416e8083127e 0x3d416480bb0492))) (q (q (w 0x1a0c00480070002 0xfd41c386328023 0x15bc2e0853308ee 0x12cc04c8c990992) (w 0x20c15081c90022 0x2ec033805d05ba 0x9840b9817b0d06 0x3d412482c9127e)) (q (w 0x4600480070002 0x34c2a8812b08c1 0x454033816b010e 0x1a64047402980c6) (w 0x19c01480f113ce 0x1c2014c063171a 0x18c01480490aa6 0xffc5c68067022a)))) (q (q (q (w 0x3212014c0bb00ae 0x12fc0b4802b806a 0xa2017c0430ade 0x10c028802f0132) (w 0x9840bd81730022 0x1a0c34f87230db2 0xb24124893b127e 0x24003800101ea)) (q (w 0x17c19c401189ae 0x17416e806701ee 0xc8c359403381ea 0x2040b980331492) (w 0xb24124826304c2 0xab2019c4d701ea 0x1544078803581a6 0x1c9c34e80710106))) (q (q (w 0xcc3458685112e 0xb24033811500c6 0x8dc07a805d05ba 0xc5461f80451b2a) (w 0x17416e86d7137a 0x2d1434982c90176 0x407a80110d56 0x2b2019c0070012)) (q (w 0x2ac2c7805b0aa2 0xc5461f8045090a 0x18c08a8067137a 0x154407f84ac807b) (w 0x1262cb858f0622 0x16c4c780ab0089 0x12e03383f7090a 0x45403380490079))))) (q (q (q (q (w 0x1b45a2804b00c6 0xb24130817b0db2 0xb7c5e9403d8492 0x144017803c8093) (w 0x12426b80bb0db2 0xf3a01ec0f50592 0x2e3403380290c0e 0x45405d805707fe)) (q (w 0x72c0f8402980c6 0x18c014817b0472 0x1c9c44b82c9022a 0x5e4028802e8053) (w 0x674017404b89ae 0x306c0c0802a805f 0x12c017806d0057 0xa42b784bf02d2))) (q (q (w 0x1a2c342869d0d02 0xcc0218049007a 0x1cbc37e866d0592 0x3d400886ab168a) (w 0xa600380090002 0x144642833b1555 0xbe02b84d70176 0x5a401781790055)) (q (w 0x2642b78d950086 0x19b437080290966 0x2400080070022 0x1a8c1de80308023) (w 0x179a014c6830e46 0xc5461f86b51682 0x1aac38b872f168a 0x8c2a6818f0052)))) (q (q (q (w 0xb24124806702e2 0x45416e803f096a 0x2ec02e8d9500c6 0x44004800101ea) (w 0x2e340384023800e 0x1aac32f8725168a 0xffc5de865b0cb2 0xfc124806700ae)) (q (w 0x10401d83b68053 0x3f40ba80b70866 0x31dc2a6806d0052 0x3d405d811500c6) (w 0xfc25a80090002 0xa600380110046 0x3fc2f383a308b5 0x1c5c5f586b50b2e))) (q (q (w 0x196c32f86a30e5e 0xd0c4ad402b896a 0x118c101827709aa 0x380c242802b0a82) (w 0x225c5a28049171a 0x195c35587170cbe 0x15c1ff86a30cb6 0x12d4164824900ce)) (q (w 0x7c02d402b807e 0x19c351801b0016 0x144425a82490176 0x7e49d8e030d06) (w 0x7a017c0ef1c15 0x92449f826102e6 0x44015803f0592 0x2ec003800101ea)))))))) (q (q (w 0x7e01180090052 0x56451a80ff0639 0x564033805b16ce 0x1a9c0424031808a) (w 0x19dc1e88327064a 0xc421b8b29141a 0x1aac37e8b450036 0xa4015857f003e)) (q (w 0x407a82c90176 0x1c00880230012 0x1643680048003 0x306a003ca811065) (w 0x2aba004c7ef1b4e 0x4003401186a6 0x7801e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,213),(1,1387150469625045016),(2,8781708649254536577114),(3,17047568505),(4,162741949366310),(5,6368939086341077911792775254523908),(6,126034981248293724597215236),(7,2080894),(8,8781708652006201696422),(9,111234162457368160488808452),(10,61151749790263942996431774132170227716),(11,1058472919515340958),(12,846780910995311342739739869188),(14,145138219417609),(16,145140367032329),(18,213880648228942),(19,106388423956461716366524420),(22,23623065677),(23,172629432950815),(26,13134568212124997500946),(27,1148520721666203814),(28,23623065629),(33,140203236450487),(35,1736824),(36,175925887459375),(53,77077802709075818184138935),(58,117278792397583097444696068),(62,12416516248),(71,104575441037377402713620484),(72,36573806514024512796155908),(92,64684541936387270162825371),(93,2089050),(94,1490949),(104,1148544912935313583),(110,1148544913002389682),(113,1058466871261765722),(116,23622918169),(132,13135477955743474704419),(135,111234162322244227540828164),(145,1148544913002455223),(175,215509514051639),(182,124825206662251983023669283),(219,1747438439814627332),(239,8633932013241554550938),(257,1769956437951479812),(303,1783467236833591300),(315,213860246470686),(316,217708537167902),(348,1148544913539522743),(364,213857293451268),(377,23623073871),(412,30829305680793253087166468),(467,23622950944),(499,193520154042445),(618,215511728971806),(658,117661972283475),(693,8781690634857973473449),(704,14352963048115160891414),(726,213861655527428),(733,169337474662435),(772,8121049124),(776,3547457),(778,2804103276281033015300),(780,3252489),(787,202317388111919),(817,1071985919098577069),(824,3481929),(833,3416379),(840,3514721),(847,3416411),(849,229254751731762),(861,3252549),(875,1441184870067265577),(888,23893278765),(943,13135541000641639415844),(967,66527634800695),(968,1788045606406217762),(1083,3383607),(1100,1148548761293119647),(1101,3481959),(1111,169328817659940),(1131,3383639),(1150,3137657),(1161,3481897),(1175,25636626487),(1179,3514649),(1181,3416421),(1182,8523817070),(1183,3416373),(1205,169328481959956),(1218,20670013476),(1232,170427993604118),(1243,140203773485214),(1248,25636626491),(1252,23623073865),(1259,66523809259540),(1307,202317387923497),(1313,3481969),(1333,170428262178854),(1342,13135541006139197554724),(1345,196819964190758),(1353,1148547113099706558),(1365,188022595969094),(1371,13691756731),(1380,15436775523),(1422,193520154026057),(1440,24696963149),(1466,126458065313903),(1483,23623073869),(1523,27985068067),(1561,20669939757),(1572,66527634800690),(1602,1148547113099509926),(1633,130857387614374),(1747,14228455461),(1754,14228717649),(1760,195719647174733),(1773,227055728476219)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2108301 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1c00dc001008d 0x11d40718004800f 0x156c3bd89c9021e 0x162a586630aba) (w 0xfd453e80250d6d 0x161c013401f946e 0x369c378801f0a82 0x1440f856b0fde)) (q (w 0x1a44408892f1002 0x270449d893f1486 0x169c3a587510ea6 0x156c2a5877b097e) (w 0x60400440058aba 0x3c0028006803f 0x1e00f8010800b 0x3c2e980010009))) (q (q (w 0x40078b7511fa 0x1600d800f127a 0x1b5c15180f10671 0xb74535824f0092) (w 0xb44457400f8592 0x1e3c400401182f6 0x1a44009401f9066 0x16ac3a887531486)) (q (w 0x43bd8833003e 0x6200fc0050176 0xdb200cc039005a 0x275c4b5801d0992) (w 0x604661401d848e 0x186400e806f1342 0x6dc12f80e90b5a 0x1a00ec2471866)))) (q (q (q (w 0x2c7400e4007802e 0x6441687510ce2 0x1d2c49f82471866 0x21dc46b87530d22) (w 0x207c6da85ab0e92 0x55c23c84b0802f 0x22640038db5002e 0x20b42b787511226)) (q (w 0x24fc1238c330032 0x235c3a986910e96 0x1e05d85ab0e92 0x2f9c003800f1021) (w 0x1d2c34180bb0d46 0x1d54308874910ee 0x200412384d70b56 0x62c0b64007817a))) (q (q (w 0x14b417981c904ee 0x3a43af400f8a6a 0x97c00181730d76 0x11542298dc1011e) (w 0x42200bc0110b32 0xc0b9809b001e 0x80c16c858102be 0x2e5c0088877036e)) (q (w 0x16742cc801705e6 0x1c40080390806 0x2f405d856f097e 0x1a7c49f893b0e92) (w 0x16ac3a986910e96 0x4400a80908007 0x24ec4008ac91062 0x19c4521874b127e))))) (q (q (q (q (w 0x1d4c34887511136 0x2ec05e80030b56 0xe0028001003e 0x67406880b903bd) (w 0x20446d380dd05f2 0x31246ed8609048a 0x22003c833096e 0x2a4a004c181033a)) (q (w 0x2aac41681230572 0x1c0048c850676 0x235c3a889130176 0x400285ab0e92) (w 0x17440218524800f 0x40028003000e 0xf9c3138034800f 0x290c49d86150a82))) (q (q (w 0x2f9c3a986910ea2 0xe9c30a40098e96 0x1a8c126800902a6 0x24fc3788ac917ce) (w 0x2ec49d877b1062 0x263a587530d22 0x56406481a70041 0x25405987db00fa)) (q (w 0x2a0c0c080370516 0xbe412b861709aa 0x2adc2a5806a801f 0x16aa008c39f1682) (w 0x400280070012 0x1a4400280bb0072 0x3a004c5ab0ea6 0x143bd80110406)))) (q (q (q (w 0xf9c13c400f8002 0xb7c0b987910016 0x3c4088985001a 0x24fc2ce8c330d06) (w 0x174429280131066 0x400280bb0ef6 0x1ac2dd82d88017 0xbc4db80751022)) (q (w 0x1dec05d812902a6 0x3401c800a801b 0x30cc00980151066 0x242ce85250806) (w 0x17443bd8ac91062 0x24ec00180050176 0x290c3a58683127e 0x24dc3a8889b0ce2))) (w 0x1c2d587530d22 0x1b0002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  intro h26 h28 h32 h42 h44 h47 h48 h50 h52 h56 h58 h59 h61 h64 h90 h97 h105 h114 h122 h123 h125 h126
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
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u33 := (R u97 Z1640 97)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108301 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4066 u42 42),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u70 Z1100 70),(R u57 Z2080 57),Z3323⟩,⟨Z421,Z1365,Z2362,Z3531⟩,⟨Z633,Z1579,Z2681,Z3761⟩,⟨Z898,Z1849,(R Z2855 u120 120),Z3927⟩⟩,⟨⟨⟨Z164,Z4103,Z164,Z164⟩,(R u71 Z1142 71),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3376⟩,⟨Z486,(R Z1450 u61 61),(R Z2432 u112 112),Z3593⟩,⟨(R u70 Z676 70),(R u97 (R u65 Z1673 65) 97),Z2733,Z3801⟩,⟨(R (R Z945 u67 67) u81 81),(R u6 Z1909 6),(R u121 Z2943 121),Z3977⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4131,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R (R Z1214 u96 96) u120 120),Z2264,Z3427⟩,⟨Z528,(R Z1478 u125 125),(R u121 (R u97 Z2528 97) 121),Z3644⟩,⟨(R u71 Z723 71),Z1754,(R u56 (R u50 Z2765 50) 56),Z3839⟩,⟨Z1000,(R u70 Z1951 70),(R Z3103 u123 123),Z3998⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R u26 Z1291 26) u28 28) u58 58),(R (R Z2302 u47 47) u61 61),Z3477⟩,⟨Z577,(R u32 Z1537 32),(R (R Z2616 u52 52) u59 59),Z3718⟩,⟨(R u1 Z798 1),Z1800,Z2818,Z3882⟩,⟨Z1057,(R u71 Z2004 71),Z3246,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4072,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1110,Z2156,Z3331⟩,⟨(R Z443 u42 42),(R Z1373 u123 123),(R u126 Z2374 126),Z3566⟩,⟨(R u6 Z644 6),(R Z1584 u96 96),(R (R Z2694 u114 114) u120 120),Z3775⟩,⟨Z907,Z1860,(R u56 Z2863 56),Z3940⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4110,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u71 Z1150 71),Z2214,Z3384⟩,⟨Z495,Z1455,(R u48 (R (R Z2457 u44 44) u47 47) 48),Z3614⟩,⟨Z686,(R u97 (R u65 Z1685 65) 97),Z2742,Z3823⟩,⟨(R Z972 u28 28),(R u6 Z1921 6),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3982⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4139,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 (R u26 Z1223 26) 57),(R Z2271 u112 112),Z3436⟩,⟨(R (R Z552 u28 28) u44 44),(R u32 (R u26 Z1482 26) 32),(R u50 Z2551 50),Z3653⟩,⟨(R u71 Z730 71),(R u97 Z1773 97),(R (R Z2802 u114 114) u120 120),Z3858⟩,⟨Z1004,(R u7 Z1968 7),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4006⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1322,Z2317,Z3505⟩,⟨Z581,(R u32 Z1541 32),Z2621,Z3724⟩,⟨(R u1 Z806 1),(R (R Z1823 u44 44) u52 52),Z2823,Z3886⟩,⟨(R u6 Z1073 6),(R u56 Z2014 56),(R (R Z3259 u123 123) u125 125),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4079 u42 42),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1120 7),(R (R Z2167 u105 105) u122 122),Z3339⟩,⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z1411,Z2421,Z3572⟩,⟨(R u6 Z651 6),(R u32 Z1595 32),Z2700,Z3782⟩,⟨Z916,(R u97 Z1884 97),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3951⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z4117 u42 42),(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1156 71),(R (R Z2222 u105 105) u123 123),Z3390⟩,⟨Z507,Z1460,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3618⟩,⟨(R u7 Z697 7),(R (R Z1715 u33 33) u42 42),(R Z2751 u125 125),Z3828⟩,⟨(R (R Z977 u28 28) u52 52),Z1926,Z3095,Z3988⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4159,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1231 57),Z2276,Z3443⟩,⟨Z561,(R u32 (R u26 Z1492 26) 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3661⟩,⟨(R u32 Z745 32),Z1778,(R u56 Z2809 56),Z3862⟩,⟨(R Z1025 u5 5),(R Z1979 u47 47),Z3211,Z4014⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1344 u28 28) u59 59),(R (R Z2327 u105 105) u125 125),Z3512⟩,⟨Z599,Z1553,Z2630,Z3739⟩,⟨(R u26 Z847 26),Z1829,Z2844,Z3903⟩,⟨Z1079,(R u48 Z2022 48),(R u126 Z3291 126),Z4038⟩⟩⟩,⟨⟨⟨⟨Z141,Z4085,Z141,Z141⟩,(R u7 Z1129 7),Z2185,Z3353⟩,⟨Z478,(R (R Z1424 u90 90) u96 96),Z2427,Z3578⟩,⟨(R u70 Z667 70),(R (R u32 Z1611 32) u64 64),(R Z2725 u61 61),Z3787⟩,⟨Z929,Z1892,(R u57 Z2926 57),Z3961⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4123,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u56 (R u32 Z1178 32) 56),Z2257,Z3415⟩,⟨(R (R Z522 u67 67) u73 73),Z1468,(R u57 (R u50 Z2497 50) 57),Z3633⟩,⟨(R u71 Z714 71),(R (R Z1745 u66 66) u114 114),(R u56 Z2756 56),Z3832⟩,⟨Z987,(R u70 Z1944 70),(R (R Z3099 u122 122) u123 123),(R Z3994 u42 42)⟩⟩,⟨⟨(R u71 Z313 71),(R (R (R Z1263 u73 73) u81 81) u90 90),Z2294,Z3456⟩,⟨Z569,(R (R Z1528 u90 90) u96 96),Z2606,Z3675⟩,⟨(R u48 (R u32 Z758 32) 48),(R u97 Z1786 97),(R u56 Z2813 56),Z3868⟩,⟨Z1039,(R u71 Z1999 71),(R (R (R Z3235 u47 47) u61 61) u64 64),Z4020⟩⟩,⟨⟨(R u1 Z382 1),Z1353,(R u48 Z2333 48),Z3521⟩,⟨Z616,Z1573,(R Z2642 u123 123),Z3756⟩,⟨(R u50 (R u26 Z860 26) 50),Z1841,Z2849,Z3915⟩,⟨(R u70 Z1093 70),(R (R Z2061 u112 112) u120 120),Z3319,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4067,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u70 Z1102 70),(R u57 Z2083 57),Z3325⟩,⟨(R u26 Z424 26),(R Z1370 u123 123),(R u126 Z2363 126),Z3539⟩,⟨(R u6 Z635 6),(R Z1581 u96 96),Z2682,Z3762⟩,⟨Z902,Z1850,(R Z2856 u120 120),Z3929⟩⟩,⟨⟨⟨Z187,Z4104,Z187,Z187⟩,(R u71 Z1144 71),Z2201,Z3378⟩,⟨Z487,(R Z1451 u61 61),(R Z2433 u112 112),Z3596⟩,⟨(R u70 Z677 70),(R u97 (R u65 Z1676 65) 97),Z2736,Z3803⟩,⟨(R (R Z947 u67 67) u81 81),(R u6 Z1912 6),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z3979⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4134,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1215 u96 96) u120 120),Z2265,Z3432⟩,⟨Z529,(R Z1479 u125 125),(R u121 (R u97 Z2531 97) 121),Z3645⟩,⟨(R u71 Z726 71),Z1763,(R u56 (R u50 Z2766 50) 56),Z3840⟩,⟨Z1001,Z1952,(R u126 Z3198 126),Z4003⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R u26 Z1292 26) u28 28) u58 58),Z2304,Z3498⟩,⟨Z578,(R u32 Z1538 32),(R (R Z2618 u52 52) u59 59),Z3719⟩,⟨(R u1 Z800 1),Z1803,Z2819,Z3883⟩,⟨(R u6 Z1060 6),Z2005,Z3247,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4074,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1113 7),Z2161,Z3333⟩,⟨Z460,(R Z1374 u123 123),(R Z2377 u112 112),Z3568⟩,⟨(R u6 Z647 6),(R Z1585 u96 96),(R (R Z2695 u114 114) u120 120),Z3776⟩,⟨Z909,Z1866,(R u56 Z2869 56),Z3943⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4112,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1152 71),(R (R Z2217 u105 105) u123 123),Z3385⟩,⟨Z496,Z1456,(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3615⟩,⟨(R u7 Z688 7),(R (R u97 Z1687 97) u105 105),(R Z2747 u125 125),Z3825⟩,⟨(R (R Z973 u28 28) u52 52),(R u6 Z1923 6),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3985⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4153,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u57 (R u26 Z1225 26) 57),(R Z2272 u112 112),Z3437⟩,⟨(R (R Z553 u28 28) u44 44),(R u32 Z1483 32),(R u50 Z2560 50),Z3654⟩,⟨(R u71 Z732 71),(R u97 Z1774 97),Z2806,Z3859⟩,⟨Z1013,(R u7 Z1971 7),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4009⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1336,(R (R Z2323 u105 105) u125 125),Z3508⟩,⟨Z583,(R u32 Z1543 32),Z2624,Z3733⟩,⟨(R u1 Z808 1),(R (R Z1824 u44 44) u52 52),Z2824,Z3895⟩,⟨(R u6 Z1074 6),(R u48 Z2016 48),(R (R Z3260 u123 123) u125 125),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4080,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1122 7),(R (R Z2168 u105 105) u122 122),Z3341⟩,⟨(R (R Z473 u66 66) u90 90),Z1421,Z2422,Z3574⟩,⟨(R u6 Z653 6),(R u32 Z1601 32),(R Z2721 u61 61),Z3783⟩,⟨Z919,Z1886,(R (R u56 Z2883 56) u64 64),Z3955⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4118 u42 42),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1158,Z2251,Z3408⟩,⟨Z510,Z1462,Z2488,Z3619⟩,⟨(R u7 Z700 7),(R u97 Z1721 97),(R Z2752 u125 125),Z3829⟩,⟨Z979,(R u70 Z1935 70),Z3096,Z3991⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4161,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 Z1234 57),Z2281,Z3445⟩,⟨Z562,(R u32 (R u26 Z1493 26) 32),(R (R u50 Z2566 50) u58 58),Z3665⟩,⟨(R u48 (R u32 Z749 32) 48),Z1780,(R u56 Z2810 56),Z3863⟩,⟨(R Z1027 u5 5),(R u71 Z1988 71),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4015⟩⟩,⟨⟨(R u1 Z376 1),(R (R Z1345 u28 28) u59 59),(R (R Z2328 u105 105) u125 125),Z3514⟩,⟨(R Z601 u5 5),Z1560,Z2636,Z3742⟩,⟨(R u50 (R u26 Z854 26) 50),Z1833,Z2845,Z3905⟩,⟨(R u70 Z1086 70),(R u56 Z2023 56),(R (R (R Z3315 u96 96) u112 112) u120 120),Z4039⟩⟩⟩,⟨⟨⟨⟨Z161,Z4087,Z161,Z161⟩,(R u7 Z1130 7),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3372⟩,⟨Z480,(R (R Z1427 u90 90) u96 96),(R Z2429 u112 112),Z3579⟩,⟨(R u70 Z668 70),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2726 u61 61),Z3789⟩,⟨Z931,(R u97 Z1895 97),(R u57 Z2927 57),Z3967⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4126,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u56 (R u32 Z1181 32) 56),Z2258,Z3417⟩,⟨(R (R Z524 u67 67) u73 73),Z1471,(R u57 Z2499 57),Z3635⟩,⟨(R u71 Z717 71),Z1746,(R u56 Z2757 56),Z3833⟩,⟨Z995,(R u70 Z1947 70),(R (R Z3100 u122 122) u123 123),Z3995⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R u26 Z1274 26),(R (R Z2297 u47 47) u61 61),Z3460⟩,⟨Z574,Z1534,Z2607,Z3686⟩,⟨(R (R Z789 u96 96) u112 112),Z1789,(R u56 Z2814 56),Z3875⟩,⟨Z1045,(R u71 Z2000 71),(R (R (R Z3236 u47 47) u59 59) u64 64),(R Z4021 u42 42)⟩⟩,⟨⟨(R u1 Z383 1),Z1356,(R (R Z2354 u42 42) u62 62),Z3522⟩,⟨Z622,Z1575,(R Z2644 u123 123),Z3758⟩,⟨(R u50 (R u26 Z863 26) 50),Z1846,Z2850,(R Z3917 u42 42)⟩,⟨(R u70 Z1095 70),(R (R Z2062 u112 112) u120 120),Z3320,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4068,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1103 70),(R (R Z2086 u33 33) u42 42),Z3327⟩,⟨(R u26 Z427 26),(R Z1371 u123 123),(R u126 Z2365 126),Z3563⟩,⟨(R u6 Z638 6),(R Z1582 u96 96),Z2683,Z3763⟩,⟨Z903,Z1851,(R Z2857 u120 120),Z3933⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4107,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u71 Z1146 71),Z2203,Z3380⟩,⟨Z490,(R Z1453 u61 61),(R u48 Z2450 48),Z3611⟩,⟨(R u70 Z679 70),(R u97 (R u65 Z1679 65) 97),Z2738,Z3805⟩,⟨(R (R Z950 u67 67) u81 81),(R u6 Z1918 6),Z3052,Z3980⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4135,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1216,Z2269,Z3433⟩,⟨(R (R Z550 u28 28) u44 44),(R Z1480 u125 125),(R u50 Z2547 50),Z3651⟩,⟨(R u71 Z727 71),(R Z1768 u33 33),(R u126 Z2787 126),Z3841⟩,⟨Z1002,Z1958,(R u126 Z3199 126),Z4004⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R u26 Z1293 26) u28 28) u58 58),Z2306,Z3500⟩,⟨Z579,(R u32 Z1539 32),(R (R Z2619 u52 52) u59 59),Z3721⟩,⟨(R u1 Z802 1),Z1812,Z2820,Z3884⟩,⟨(R u6 Z1063 6),Z2011,Z3257,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4076,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1116 7),(R (R Z2164 u105 105) u122 122),Z3335⟩,⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z1409,Z2419,Z3569⟩,⟨(R u6 Z648 6),(R u32 Z1589 32),(R (R Z2696 u114 114) u120 120),Z3778⟩,⟨Z911,(R (R Z1874 u5 5) u33 33),(R u56 Z2875 56),Z3945⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4113 u42 42),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1153 71),(R (R Z2219 u105 105) u123 123),Z3386⟩,⟨Z500,Z1457,(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3616⟩,⟨(R u7 Z691 7),Z1693,(R Z2748 u125 125),Z3826⟩,⟨(R (R Z975 u28 28) u52 52),(R u6 Z1924 6),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3986⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4155,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 (R u26 Z1226 26) 57),(R Z2274 u112 112),Z3439⟩,⟨Z556,(R u32 Z1484 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3656⟩,⟨Z735,(R u97 Z1775 97),(R u56 Z2807 56),Z3860⟩,⟨Z1019,(R u7 Z1974 7),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4010⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1339,(R (R Z2325 u105 105) u125 125),Z3509⟩,⟨Z590,(R u32 Z1544 32),Z2626,Z3735⟩,⟨Z814,(R (R Z1825 u44 44) u52 52),Z2832,Z3899⟩,⟨(R u6 Z1076 6),(R u56 Z2017 56),(R Z3261 u125 125),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4081,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1124 7),(R Z2169 u122 122),Z3351⟩,⟨Z474,(R (R Z1422 u90 90) u96 96),Z2424,Z3575⟩,⟨Z656,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2722 u61 61),Z3784⟩,⟨Z921,(R u97 Z1889 97),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3957 u42 42)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4120 u42 42),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1163,Z2252,Z3412⟩,⟨Z519,Z1465,(R u57 (R u50 Z2490 50) 57),Z3620⟩,⟨(R u7 Z703 7),(R u97 Z1724 97),Z2753,Z3830⟩,⟨Z985,(R u70 Z1940 70),Z3097,Z3992⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4166,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1235 57),Z2283,Z3446⟩,⟨Z563,(R u126 Z1516 126),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3670⟩,⟨(R u48 Z752 48),(R u97 Z1783 97),(R u56 Z2811 56),Z3864⟩,⟨Z1032,(R u71 Z1993 71),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4017⟩⟩,⟨⟨(R u1 Z377 1),(R (R Z1346 u28 28) u59 59),Z2329,Z3515⟩,⟨(R Z602 u5 5),Z1571,Z2639,Z3746⟩,⟨(R u26 Z856 26),Z1835,Z2846,Z3909⟩,⟨(R u70 Z1089 70),(R u56 (R u48 Z2025 48) 56),Z3317,Z4042⟩⟩⟩,⟨⟨⟨⟨Z162,Z4089,Z162,Z162⟩,Z1132,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3373⟩,⟨Z481,Z1428,(R Z2430 u112 112),Z3589⟩,⟨(R u70 Z670 70),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2729,Z3791⟩,⟨Z933,(R Z1902 u69 69),(R u57 Z2928 57),Z3969⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4127,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1190,Z2259,Z3424⟩,⟨(R (R Z526 u67 67) u73 73),(R Z1476 u125 125),(R u57 Z2503 57),Z3641⟩,⟨(R u71 Z720 71),Z1751,(R u50 Z2759 50),Z3835⟩,⟨Z998,(R u70 Z1949 70),(R (R Z3101 u122 122) u123 123),Z3996⟩⟩,⟨⟨Z315,(R u26 Z1277 26),(R (R Z2299 u47 47) u61 61),Z3462⟩,⟨Z575,(R u32 Z1535 32),Z2610,Z3706⟩,⟨(R (R Z790 u96 96) u112 112),(R Z1797 u67 67),(R u56 Z2815 56),Z3880⟩,⟨(R (R Z1051 u69 69) u81 81),(R u71 Z2002 71),(R (R (R Z3237 u47 47) u59 59) u61 61),Z4022⟩⟩,⟨⟨(R u1 Z386 1),Z1360,Z2360,Z3524⟩,⟨(R (R Z627 u69 69) u73 73),Z1576,(R Z2645 u123 123),Z3759⟩,⟨(R (R (R (R Z895 u66 66) u81 81) u90 90) u114 114),Z1847,(R Z2853 u120 120),Z3919⟩,⟨(R u70 Z1097 70),(R (R Z2063 u112 112) u120 120),Z3321,Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4071,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1105,Z2154,Z3328⟩,⟨(R u26 Z433 26),(R Z1372 u123 123),(R u126 Z2372 126),Z3564⟩,⟨(R u6 Z642 6),(R Z1583 u96 96),Z2693,Z3764⟩,⟨Z905,Z1852,(R u56 Z2862 56),Z3937⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4108,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u71 Z1148 71),Z2205,Z3382⟩,⟨Z493,(R Z1454 u61 61),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3613⟩,⟨Z682,(R u97 (R u65 Z1682 65) 97),Z2739,Z3806⟩,⟨Z951,(R u6 Z1920 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3981⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4137,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 (R u26 Z1220 26) 57),(R Z2270 u112 112),Z3434⟩,⟨(R (R Z551 u28 28) u44 44),Z1481,(R u50 Z2548 50),Z3652⟩,⟨(R u71 Z729 71),(R Z1769 u33 33),(R u126 Z2788 126),Z3854⟩,⟨Z1003,(R u7 Z1965 7),(R u126 Z3200 126),Z4005⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R u26 Z1295 26) u28 28) u58 58),Z2311,Z3501⟩,⟨Z580,(R u32 Z1540 32),(R Z2620 u59 59),Z3722⟩,⟨(R u1 Z804 1),(R (R Z1820 u44 44) u52 52),Z2821,Z3885⟩,⟨(R u6 Z1069 6),(R u48 Z2013 48),(R (R Z3258 u123 123) u125 125),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4078,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1118 7),(R (R Z2166 u105 105) u122 122),Z3337⟩,⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z1410,Z2420,Z3570⟩,⟨(R u6 Z650 6),(R u32 Z1590 32),(R (R Z2699 u114 114) u120 120),Z3780⟩,⟨Z913,(R u97 Z1883 97),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3949⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4114 u42 42),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1155 71),(R (R Z2220 u105 105) u123 123),Z3388⟩,⟨Z506,Z1459,(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3617⟩,⟨(R u7 Z694 7),(R u50 Z1705 50),(R Z2750 u125 125),Z3827⟩,⟨(R (R Z976 u28 28) u52 52),(R u6 Z1925 6),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3987⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4157,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1229 57),(R Z2275 u112 112),Z3441⟩,⟨Z557,(R u26 Z1487 26),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3658⟩,⟨Z739,Z1777,(R u56 Z2808 56),Z3861⟩,⟨Z1022,(R u7 Z1977 7),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4013⟩⟩,⟨⟨(R u1 Z370 1),(R Z1343 u28 28),(R Z2326 u125 125),Z3510⟩,⟨Z596,Z1547,Z2627,Z3737⟩,⟨Z845,Z1828,Z2843,Z3900⟩,⟨(R u6 Z1077 6),(R u56 (R u48 Z2019 48) 56),(R (R Z3263 u123 123) u125 125),(R Z4037 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4084,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1127 7),Z2170,Z3352⟩,⟨Z477,(R (R Z1423 u90 90) u96 96),Z2425,Z3577⟩,⟨(R u70 Z664 70),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2724 u61 61),Z3786⟩,⟨Z924,(R u97 Z1890 97),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3959⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4122 u42 42),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u56 (R u32 Z1172 32) 56),Z2253,Z3413⟩,⟨(R (R Z521 u67 67) u73 73),Z1466,(R u57 (R u50 Z2493 50) 57),Z3632⟩,⟨(R Z709 u47 47),Z1730,(R u56 (R u50 Z2754 50) 56),Z3831⟩,⟨Z986,(R u70 Z1941 70),Z3098,(R Z3993 u42 42)⟩⟩,⟨⟨(R u71 Z312 71),(R u121 Z1255 121),Z2285,Z3452⟩,⟨Z568,(R u126 Z1517 126),Z2594,Z3672⟩,⟨(R u48 (R u32 Z755 32) 48),(R u97 Z1784 97),(R u56 Z2812 56),Z3866⟩,⟨Z1034,(R u71 Z1997 71),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4018⟩⟩,⟨⟨(R u1 Z379 1),Z1350,(R u48 Z2331 48),Z3517⟩,⟨Z609,Z1572,(R Z2641 u123 123),Z3749⟩,⟨(R u50 Z858 50),Z1839,Z2847,Z3911⟩,⟨(R u70 Z1091 70),(R u56 (R u48 Z2028 48) 56),Z3318,Z4043⟩⟩⟩,⟨⟨⟨⟨Z163,(R Z4102 u42 42),Z163,Z163⟩,(R u71 Z1139 71),(R (R Z2194 u44 44) u59 59),Z3375⟩,⟨Z484,Z1431,(R Z2431 u112 112),Z3591⟩,⟨(R u70 Z674 70),(R u97 (R u65 Z1670 65) 97),Z2730,Z3792⟩,⟨Z942,Z1905,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3973⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4129,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1213 u96 96) u120 120),Z2263,Z3425⟩,⟨Z527,(R Z1477 u125 125),(R u121 Z2525 121),Z3642⟩,⟨(R u71 Z721 71),Z1752,(R u50 Z2760 50),Z3837⟩,⟨Z999,(R u70 Z1950 70),(R (R Z3102 u122 122) u123 123),Z3997⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u26 Z1286 26),(R (R Z2300 u47 47) u61 61),Z3467⟩,⟨Z576,(R u32 Z1536 32),(R (R Z2615 u52 52) u59 59),Z3716⟩,⟨(R u1 Z795 1),Z1799,Z2817,Z3881⟩,⟨(R (R Z1053 u69 69) u81 81),(R u71 Z2003 71),Z3245,Z4023⟩⟩,⟨⟨Z391,Z1362,(R u126 Z2361 126),Z3525⟩,⟨(R (R Z628 u69 69) u73 73),Z1578,(R Z2646 u123 123),Z3760⟩,⟨(R (R (R (R Z896 u66 66) u81 81) u90 90) u114 114),Z1848,(R Z2854 u120 120),Z3921⟩,⟨(R u70 Z1099 70),(R u57 Z2076 57),Z3322,Z4065⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
