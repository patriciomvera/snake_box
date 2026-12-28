import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2108574 : Store4 := (node (node (node (node (node (lf 141841429217284) (lf 105015777091735) (lf 1630362445917274154) (lf 17046683653)) (node (lf 1187977) (lf 47833655337027) (lf 141303956054201) (lf 126455112319016)) (node (lf 6241361941) (lf 16040714443) (lf 3522841) (lf 6241361941)) (node (lf 8560081976655523119240) (lf 1810525) (lf 3375461) (lf 8560081976655523119240))) (node (node (lf 319495) (lf 105016045559963) (lf 7315742765) (lf 14362001415)) (node (lf 85771907383428) (lf 1477224663142154248) (lf 210015244632126) (lf 15704997994)) (node (lf 4228112407) (lf 14430134419) (lf 3440941) (lf 4228112407)) (node (lf 7315267629) (lf 1004422578034032798) (lf 3408241) (lf 7315267629))) (node (node (lf 368657) (lf 8523341855) (lf 8523735119) (lf 1490961)) (node (lf 7896026205551422750854) (lf 129206509478091) (lf 3219847) (lf 136354072559706)) (node (lf 270361) (lf 119311441649815) (lf 3342663) (lf 270361)) (node (lf 3288719403) (lf 195720318058532) (lf 3383707) (lf 3288719403))) (node (node (lf 9961593105864873607174) (lf 1441185969645944864) (lf 7449747505) (lf 17046839422)) (node (lf 120407194837147) (lf 14832738501) (lf 3244301) (lf 120407194837147)) (node (lf 127005875364007) (lf 190221686366282) (lf 3539285) (lf 127005875364007)) (node (lf 8781505959783715651750) (lf 1044962122311188646) (lf 1490949) (lf 8781505959783715651750)))) (node (node (node (lf 1089541) (lf 101167352037526) (lf 131407546245291) (lf 1105937)) (node (lf 10134659219) (lf 56630687948871) (lf 140754200232120) (lf 1523894)) (node (lf 14832345243) (lf 8781650092566125297862) (lf 3490077) (lf 14832345243)) (node (lf 1400875) (lf 761885) (lf 3506533) (lf 1400875))) (node (node (lf 1368199) (lf 104466222637210) (lf 892973) (lf 15435874311)) (node (lf 1252017190694215686) (lf 128107668906181) (lf 141304358887615) (lf 119860189937736)) (node (lf 10671579287) (lf 22817767444) (lf 3522869) (lf 10671579287)) (node (lf 90673421238059478307651620) (lf 6241787937) (lf 3252619) (lf 90673421238059478307651620))) (node (node (lf 1417361) (lf 140200551866551) (lf 140203773485287) (lf 13422362641)) (node (lf 1261025489527668744) (lf 128656686547147) (lf 3326211) (lf 139653412798566)) (node (lf 1351717) (lf 972895731106496662) (lf 3457353) (lf 1351717)) (node (lf 4228243495) (lf 196819964190758) (lf 3506559) (lf 4228243495))) (node (node (lf 1302663) (lf 5033730115) (lf 202317522141232) (lf 109961363914776)) (node (lf 120407194820755) (lf 1695823) (lf 3211535) (lf 120407194820755)) (node (lf 1384489) (lf 122610379350219) (lf 3473751) (lf 1384489)) (node (lf 401455) (lf 136904835915945) (lf 13422362629) (lf 401455)))) (node (node (node (lf 565253) (lf 136901614297257) (lf 129207851638955) (lf 11274616839)) (node (lf 14161240211) (lf 127007486189767) (lf 17248919741) (lf 15436529766)) (node (lf 12684861589) (lf 5436448841) (lf 3408169) (lf 12684861589)) (node (lf 129205167055019) (lf 122610245099727) (lf 3424615) (lf 129205167055019))) (node (node (lf 79790579942186610048679940) (lf 1548349) (lf 1957999) (lf 16643981319)) (node (lf 100615985504407) (lf 8560226109437932765320) (lf 140754603065534) (lf 139651399532616)) (node (lf 14966579351) (lf 1761367) (lf 3408193) (lf 14966579351)) (node (lf 15906218155) (lf 23622975520) (lf 3449251) (lf 15906218155))) (node (node (lf 1679493) (lf 140200551833759) (lf 140203773485231) (lf 14630469649)) (node (lf 119309428007063) (lf 7315497029) (lf 3514795) (lf 119309428007063)) (node (lf 368677) (lf 119311441666201) (lf 3244363) (lf 368677)) (node (lf 11879702695) (lf 128108608643271) (lf 1106053) (lf 11879702695))) (node (node (lf 1695903) (lf 5167947843) (lf 2039929) (lf 128653061865496)) (node (lf 981871590655615122) (lf 5302214727) (lf 3211543) (lf 981871590655615122)) (node (lf 1333091880732491784) (lf 121510733373595) (lf 3318163) (lf 1333091880732491784)) (node (lf 97318524526761) (lf 136355080093864) (lf 14630469637) (lf 97318524526761)))) (node (node (node (lf 1613957) (lf 136351858475176) (lf 1062978719843958954) (lf 1523719)) (node (lf 1946361877) (lf 1035941177416278150) (lf 17181671612) (lf 13423296584)) (node (lf 1302559) (lf 114912791199888) (lf 3522857) (lf 1302559)) (node (lf 1417261) (lf 140202699612319) (lf 3391851) (lf 1417261))) (node (node (lf 6198790635083801870468) (lf 12685107357) (lf 7449960495) (lf 10200743953)) (node (lf 118209782145171) (lf 1663051) (lf 17249059064) (lf 136353804124246)) (node (lf 2214846489) (lf 188022327394326) (lf 3547567) (lf 2214846489)) (node (lf 12684992677) (lf 7315431461) (lf 3187075) (lf 12684992677))) (node (node (lf 918828892453732484) (lf 4228358177) (lf 1144045712696787118) (lf 15704662122)) (node (lf 7969822190145161576584) (lf 14832738507) (lf 3211529) (lf 7969822190145161576584)) (node (lf 1324083581899038726) (lf 119311374549144) (lf 3391829) (lf 1324083581899038726)) (node (lf 16040452267) (lf 131407143526599) (lf 10200743941) (lf 16040452267))) (node (node (lf 139273) (lf 630853) (lf 3080313) (lf 12483625000)) (node (lf 2214830101) (lf 14966989007) (lf 3408153) (lf 2214830101)) (node (lf 128105521160357) (lf 999920078253867162) (lf 3473761) (lf 128105521160357)) (node (lf 303125) (lf 1630363545496281162) (lf 15704342533) (lf 303125))))) (node (node (node (node (lf 1204357) (lf 105015642742935) (lf 1630363545428901930) (lf 17046741118)) (node (lf 1319057) (lf 56629748359235) (lf 136904835801273) (lf 128654135607336)) (node (lf 6241624093) (lf 14966972615) (lf 3195163) (lf 6241624093)) (node (lf 8560118005452542083208) (lf 761947) (lf 3391845) (lf 8560118005452542083208))) (node (node (lf 581639) (lf 103916399583387) (lf 7315742797) (lf 14362402902)) (node (lf 85772108734596) (lf 1477224663142137864) (lf 25636626494) (lf 16644522104)) (node (lf 10805829783) (lf 14698569875) (lf 3391797) (lf 10805829783)) (node (lf 4094009381) (lf 1144036915530088606) (lf 3441009) (lf 4094009381))) (node (node (lf 630801) (lf 1432213954964602910) (lf 8523735087) (lf 1491089)) (node (lf 1253401) (lf 129207314784459) (lf 3227907) (lf 139652607492186)) (node (lf 88521290514576) (lf 122609976533143) (lf 3375433) (lf 88521290514576)) (node (lf 3288719399) (lf 1892455) (lf 3408255) (lf 3288719399))) (node (node (lf 1302673) (lf 175926021586976) (lf 7315529777) (lf 92369177608216)) (node (lf 120407060603027) (lf 15906480325) (lf 3293453) (lf 120407060603027)) (node (lf 819750800968704134) (lf 190221686366234) (lf 3359063) (lf 819750800968704134)) (node (lf 1450033) (lf 1071984270166769830) (lf 1491077) (lf 1450033)))) (node (node (node (lf 73733) (lf 855785096552431766) (lf 130307900334251) (lf 1187975)) (node (lf 14161191059) (lf 98530627489893313900199942) (lf 136904768684216) (lf 13423263816)) (node (lf 10805813397) (lf 1712209) (lf 3162407) (lf 10805813397)) (node (lf 163830319906859) (lf 14832853197) (lf 3539301) (lf 163830319906859))) (node (node (lf 1630343) (lf 855787295844155546) (lf 15906726093) (lf 15436144742)) (node (lf 1252047977422446598) (lf 119310502109321) (lf 141304358756543) (lf 126457259802696)) (node (lf 12819095707) (lf 22817570836) (lf 3309887) (lf 12819095707)) (node (lf 11879686315) (lf 23623073872) (lf 3375481) (lf 11879686315))) (node (node (lf 1679505) (lf 140200551866543) (lf 131407411994831) (lf 13422960712)) (node (lf 119307817394327) (lf 1679437) (lf 3416479) (lf 136355146301546)) (node (lf 3020234789) (lf 999917878962077846) (lf 3490121) (lf 3020234789)) (node (lf 7449468967) (lf 196819494158374) (lf 3539327) (lf 7449468967))) (node (node (lf 1433735) (lf 5033746499) (lf 202317387923504) (lf 117657945423896)) (node (lf 120409073901723) (lf 5436465227) (lf 3244303) (lf 120409073901723)) (node (lf 1333091880732508196) (lf 122610379350171) (lf 3490135) (lf 1333091880732508196)) (node (lf 3288703017) (lf 128108608430249) (lf 13422862408) (lf 3288703017)))) (node (node (node (lf 1122437) (lf 136901614297241) (lf 1071986469458690250) (lf 11275395112)) (node (lf 945840594210685075) (lf 127008023060679) (lf 17248788669) (lf 15704965226)) (node (lf 14832345237) (lf 663629) (lf 3424553) (lf 14832345237)) (node (lf 102266259734699) (lf 140202699612375) (lf 3457383) (lf 102266259734699))) (node (node (lf 79791760533807327459983364) (lf 499757) (lf 7449960551) (lf 16644104312)) (node (lf 118208171548823) (lf 8560262138234951729288) (lf 140754602934462) (lf 119861129461846)) (node (lf 14966841503) (lf 22951944262) (lf 3440961) (lf 14966841503)) (node (lf 11879686309) (lf 193520221159456) (lf 3473785) (lf 11879686309))) (node (node (lf 1417373) (lf 860289795624386718) (lf 140203773452495) (lf 14630920282)) (node (lf 6789122479188201341064) (lf 7315628109) (lf 3547567) (lf 6789122479188201341064)) (node (lf 11544076420) (lf 136903762043033) (lf 3260747) (lf 11544076420)) (node (lf 12819243183) (lf 128108608643239) (lf 1187845) (lf 12819243183))) (node (node (lf 1695919) (lf 5167947843) (lf 3080313) (lf 136349643374616)) (node (lf 1286173) (lf 7449731147) (lf 3227927) (lf 1286173)) (node (lf 101716168335497) (lf 122610245066907) (lf 3375457) (lf 101716168335497)) (node (lf 97318457409680) (lf 128108541313192) (lf 14630821978) (lf 97318457409680)))) (node (node (node (lf 1105927) (lf 136351858475160) (lf 1071985919098699946) (lf 1523847)) (node (lf 204821) (lf 1035945575865442438) (lf 15839494332) (lf 14362820694)) (node (lf 4228128799) (lf 114912791167120) (lf 3162411) (lf 4228128799)) (node (lf 3288703019) (lf 140202699579599) (lf 3441003) (lf 3288703019))) (node (node (lf 7379382255801213173892) (lf 103916332482716) (lf 8523735143) (lf 10201735192)) (node (lf 118209782210711) (lf 12175256455500821782594) (lf 3162371) (lf 139652339056726)) (node (lf 270367) (lf 188022327394326) (lf 3490115) (lf 270367)) (node (lf 15906349229) (lf 23891640388) (lf 3219847) (lf 15906349229))) (node (node (lf 253969) (lf 4228259873) (lf 1144045712428351662) (lf 16643981329)) (node (lf 7969822190145161560200) (lf 15906480331) (lf 3227913) (lf 7969822190145161560200)) (node (lf 100617059377319) (lf 136354006220952) (lf 3424597) (lf 100617059377319)) (node (lf 12819226791) (lf 131407143297191) (lf 10201636888) (lf 12819226791))) (node (node (lf 270353) (lf 13423386756) (lf 3080313) (lf 109962437656616)) (node (lf 4093911069) (lf 16040730831) (lf 3424537) (lf 4093911069)) (node (lf 101716705222793) (lf 999920078253801626) (lf 3490145) (lf 101716705222793)) (node (lf 4093943829) (lf 1630363545496281130) (lf 15704563818) (lf 4093943829))))) (node (node (node (node (lf 1204359) (lf 104465954168998) (lf 131407546245347) (lf 139271)) (node (lf 1450129) (lf 56630687899719) (lf 140754200363224) (lf 136350717116456)) (node (lf 85837127663781805736280084) (lf 16040714439) (lf 3244315) (lf 85837127663781805736280084)) (node (lf 8560118009301034123400) (lf 6241869853) (lf 3424613) (lf 8560118009301034123400))) (node (node (lf 1122439) (lf 105015911211163) (lf 7315742765) (lf 14630469639)) (node (lf 1237015) (lf 128106595147973) (lf 210015244632126) (lf 17047175294)) (node (lf 12819112095) (lf 6241689621) (lf 3424565) (lf 12819112095)) (node (lf 7315234853) (lf 1144036915530023070) (lf 3457393) (lf 7315234853))) (node (node (lf 9887797121271134814212) (lf 105015911309487) (lf 69826438324327) (lf 1523729)) (node (lf 1261025489527685140) (lf 129207314800843) (lf 3260675) (lf 128658296356966)) (node (lf 88521290481808) (lf 999917878962176198) (lf 3408201) (lf 88521290481808)) (node (lf 7449485359) (lf 61029808136231) (lf 3441023) (lf 7449485359))) (node (node (lf 1433745) (lf 175925887369248) (lf 202317522370640) (lf 12215058456)) (node (lf 120409073885339) (lf 15906611405) (lf 3326221) (lf 120409073885339)) (node (lf 1035923583082487942) (lf 190221619118106) (lf 3408215) (lf 1035923583082487942)) (node (lf 3288719401) (lf 1071983720075411622) (lf 1523717) (lf 3288719401)))) (node (node (node (lf 172037) (lf 104465886920854) (lf 131407411962059) (lf 10200743943)) (node (lf 10403111059) (lf 98531217785703672605851654) (lf 1153058409375531192) (lf 14362787926)) (node (lf 12684894365) (lf 5436465225) (lf 3211559) (lf 12684894365)) (node (lf 102816082665643) (lf 14832853149) (lf 3359079) (lf 102816082665643))) (node (node (lf 1122313) (lf 103366643761306) (lf 15906726061) (lf 15704342535)) (node (lf 100615582834835) (lf 8560262142083443769540) (lf 140203773386943) (lf 128656283091016)) (node (lf 14966579355) (lf 186923151294484) (lf 3350935) (lf 14966579355)) (node (lf 11611234469) (lf 23623073824) (lf 3408249) (lf 11611234469))) (node (node (lf 1286277) (lf 140200551866527) (lf 131407411994799) (lf 14362001425)) (node (lf 101715094462601) (lf 5167996997) (lf 3449251) (lf 139653681234026)) (node (lf 3020234789) (lf 999917328870719638) (lf 3539273) (lf 3020234789)) (node (lf 7449600047) (lf 1612349146650951718) (lf 1105925) (lf 7449600047))) (node (node (lf 1695879) (lf 1450199766641705027) (lf 1859795) (lf 119856968712216)) (node (lf 120409073868947) (lf 5436465223) (lf 3260687) (lf 120409073868947)) (node (lf 1333088032240467976) (lf 121510733439179) (lf 3391835) (lf 1333088032240467976)) (node (lf 401453) (lf 136904835670185) (lf 14362001413) (lf 401453)))) (node (node (node (lf 1220741) (lf 136901614182553) (lf 1071986469458690218) (lf 1490951)) (node (lf 1220629) (lf 127008023109831) (lf 17181802716) (lf 16644489336)) (node (lf 14832607389) (lf 663625) (lf 3457321) (lf 14832607389)) (node (lf 128654538801323) (lf 122610245099679) (lf 3506535) (lf 128654538801323))) (node (node (lf 79791760605864921497911300) (lf 499741) (lf 8523735147) (lf 17046683655)) (node (lf 118209782161559) (lf 8560262142083443769480) (lf 140203706269886) (lf 126458199326806)) (node (lf 8191210140627843104918) (lf 22951944214) (lf 3473729) (lf 8191210140627843104918)) (node (lf 12685025453) (lf 15772475619) (lf 3506553) (lf 12685025453))) (node (node (lf 1679517) (lf 1144019321196232862) (lf 140203773452463) (lf 15435874321)) (node (lf 7969714099905612644488) (lf 14027432139) (lf 3383707) (lf 7969714099905612644488)) (node (lf 1368103) (lf 136903761928345) (lf 3342667) (lf 1368103)) (node (lf 11745452199) (lf 131407277777063) (lf 1089553) (lf 11745452199))) (node (node (lf 927837191354318982) (lf 565315) (lf 3080313) (lf 139648178307096)) (node (lf 1946378261) (lf 7449731143) (lf 3277079) (lf 1946378261)) (node (lf 128105521160359) (lf 122610245001371) (lf 3408225) (lf 128105521160359)) (node (lf 499749) (lf 136355079848104) (lf 15435874309) (lf 499749)))) (node (node (node (lf 73735) (lf 136351858360472) (lf 1941613) (lf 13422362631)) (node (lf 237589) (lf 1646665) (lf 2089087) (lf 14631256154)) (node (lf 2080595991) (lf 114912656949392) (lf 3244331) (lf 2080595991)) (node (lf 3288703013) (lf 140202699579551) (lf 3285391) (lf 3288703013))) (node (node (lf 7379454313395251101828) (lf 1564735) (lf 7449927759) (lf 11274616849)) (node (lf 6715326495144419672198) (lf 12175328513094859710530) (lf 3187075) (lf 126458467762266)) (node (lf 2214830105) (lf 122610110881991) (lf 3162439) (lf 2214830105)) (node (lf 8707709976289488486564) (lf 23891640356) (lf 3416479) (lf 8707709976289488486564))) (node (node (lf 385041) (lf 175926021685296) (lf 7449976913) (lf 16644186232)) (node (lf 1269787) (lf 14027432133) (lf 3178765) (lf 1269787)) (node (lf 127005338443943) (lf 136354006106264) (lf 3473749) (lf 127005338443943)) (node (lf 16040452263) (lf 1071984270166999238) (lf 11274616837) (lf 16040452263))) (node (node (lf 401425) (lf 13691822212) (lf 141303956185305) (lf 117659019165736)) (node (lf 6241394717) (lf 13893198023) (lf 3473689) (lf 6241394717)) (node (lf 128105521225897) (lf 990912328639266970) (lf 3514795) (lf 128105521225897)) (node (lf 169328817504276) (lf 13355938164705535279146) (lf 16643981317) (lf 169328817504276))))) (node (node (node (node (lf 9798992004) (lf 104465954168982) (lf 131407546245323) (lf 1187847)) (node (lf 1712273) (lf 56630687883331) (lf 140754200363192) (lf 139649252048936)) (node (lf 12684861595) (lf 16040845519) (lf 3277083) (lf 12684861595)) (node (lf 8560118009301034107016) (lf 761933) (lf 3457381) (lf 8560118009301034107016))) (node (node (lf 1237127) (lf 104466222637226) (lf 893005) (lf 14630838362)) (node (lf 47830836387863) (lf 128107668906183) (lf 141304358887647) (lf 117661166649416)) (node (lf 14966595743) (lf 22817767492) (lf 3506485) (lf 14966595743)) (node (lf 7315365933) (lf 1144036915261587614) (lf 3482023) (lf 7315365933))) (node (node (lf 1286289) (lf 105015911309471) (lf 69826438291503) (lf 1523857)) (node (lf 1261025489527685128) (lf 119860593524939) (lf 3293443) (lf 136354877866086)) (node (lf 88521156264080) (lf 999917878962176150) (lf 3424585) (lf 88521156264080)) (node (lf 7449468971) (lf 196819964190790) (lf 3473791) (lf 7449468971))) (node (node (lf 1695889) (lf 4765294659) (lf 202317522370608) (lf 12483493912)) (node (lf 102815008776339) (lf 8707854109071898132676) (lf 3162383) (lf 102815008776339)) (node (lf 1035927981531652230) (lf 122610379350227) (lf 3424599) (lf 1035927981531652230)) (node (lf 3288719401) (lf 136904835915977) (lf 1523845) (lf 3288719401)))) (node (node (node (lf 303109) (lf 101717107875993) (lf 131407411962027) (lf 10201653272)) (node (lf 14161207443) (lf 118211393167559) (lf 17248919773) (lf 14631223386)) (node (lf 14832378013) (lf 663631) (lf 3375401) (lf 14832378013)) (node (lf 129205167038635) (lf 121510666272924) (lf 3408231) (lf 129205167038635))) (node (node (lf 40134926082057) (lf 104466155389082) (lf 130307833036972) (lf 15704580202)) (node (lf 118207768879251) (lf 7969930299079227113608) (lf 140754603065566) (lf 136352864600136)) (node (lf 12819095703) (lf 186923151294484) (lf 3375425) (lf 12819095703)) (node (lf 12684992683) (lf 193520221159456) (lf 3424633) (lf 12684992683))) (node (node (lf 1417349) (lf 140200551833775) (lf 140203773485263) (lf 14362484822)) (node (lf 119307280507017) (lf 6241755205) (lf 3482023) (lf 139654620758136)) (node (lf 335909) (lf 136903762043081) (lf 3162443) (lf 335909)) (node (lf 11879702699) (lf 131407277777123) (lf 1089543) (lf 11879702699))) (node (node (lf 1433759) (lf 1613893) (lf 1851602) (lf 126454038577176)) (node (lf 837756402579759250) (lf 7449747535) (lf 3293455) (lf 837756402579759250)) (node (lf 1333091880732508168) (lf 121510733439131) (lf 3490139) (lf 1333091880732508168)) (node (lf 401449) (lf 136355080093896) (lf 14362386518) (lf 401449)))) (node (node (node (lf 1351813) (lf 101717040758936) (lf 1071986469458493610) (lf 1491079)) (node (lf 1946361877) (lf 963883583378350214) (lf 17181802684) (lf 17047142526)) (node (lf 8117414157133615939732) (lf 114912858317001) (lf 3506473) (lf 8117414157133615939732)) (node (lf 128655344107691) (lf 140202699612367) (lf 3539303) (lf 128655344107691))) (node (node (lf 110512261243017) (lf 12685107373) (lf 7449960527) (lf 17046757502)) (node (lf 100615985488019) (lf 8560262142083443753096) (lf 17249067257) (lf 128657222615126)) (node (lf 1318945) (lf 188022327394326) (lf 3522881) (lf 1318945)) (node (lf 15906250925) (lf 15705358563) (lf 3539321) (lf 15906250925))) (node (node (lf 1679533) (lf 1144019320927797406) (lf 1076488969238724782) (lf 15436226662)) (node (lf 7969822186296669536392) (lf 13758980293) (lf 3178761) (lf 7969822186296669536392)) (node (lf 56628003282983) (lf 136354006221000) (lf 3375445) (lf 56628003282983)) (node (lf 12819226795) (lf 128108608413863) (lf 1187973) (lf 12819226795))) (node (node (lf 1187857) (lf 598085) (lf 3080313) (lf 12215189544)) (node (lf 4093878299) (lf 14027448523) (lf 3375385) (lf 4093878299)) (node (lf 101716168319113) (lf 999920078253867210) (lf 3440993) (lf 101716168319113)) (node (lf 499733) (lf 1925227) (lf 15436128358) (lf 499733)))) (node (node (node (lf 188423) (lf 105016045559979) (lf 893035) (lf 13422878792)) (node (lf 83572884127876) (lf 1477224663142154308) (lf 25636626542) (lf 15436562534)) (node (lf 4228112411) (lf 14698602707) (lf 3309867) (lf 4228112411)) (node (lf 4094042157) (lf 1144036915530088654) (lf 3375473) (lf 4094042157))) (node (node (lf 237585) (lf 8523341871) (lf 7449927727) (lf 11275477032)) (node (lf 7895918115861830975622) (lf 12175328519692063703115) (lf 3195139) (lf 128657491050586)) (node (lf 270365) (lf 122610110881943) (lf 3211591) (lf 270365)) (node (lf 1433647) (lf 23891312676) (lf 3359103) (lf 1433647))) (node (node (lf 647185) (lf 175926021685280) (lf 7449976881) (lf 17046683665)) (node (lf 155033153011739) (lf 14832771277) (lf 3195149) (lf 155033153011739)) (node (lf 127005875314855) (lf 1794139) (lf 3490133) (lf 127005875314855)) (node (lf 16040583343) (lf 1071984270166999206) (lf 11275378728) (lf 16040583343))) (node (node (lf 663569) (lf 1630279) (lf 141303956185273) (lf 119858042454056)) (node (lf 4093878293) (lf 14966972619) (lf 3490073) (lf 4093878293)) (node (lf 6789194545579406164104) (lf 999919527894007962) (lf 3539297) (lf 6789194545579406164104)) (node (lf 105015777091751) (lf 13355938164705535279146) (lf 16644087928) (lf 105015777091751))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x182368c0b50691 0x16ec27446d389d2 0x1b560008061097e 0xdda36bc2930689) (w 0x16236cc2c5072e 0x11ca36dc42d0856 0x1b7e26a86dd8b56 0x1b8e19986e18ac6)) (q (w 0x12ec372c5b909b9 0x1ba600086e7808a 0xf2225dc4bb0001 0x130426f46eb8866) (w 0x13a627484df808a 0x162376c2390db5 0xc8c00346ef8716 0x40a886e68de3))) (q (q (w 0x1bce26a85568dcf 0x158a37ac3b508dd 0x133c2c346f78de6 0x1bee07683788df3) (w 0x16b237ec5a70b25 0x8aa37fc5830b7a 0xb6c24a418d831a 0x1c0e0ef80748e03)) (q (w 0x1d2382c41f07f5 0x1c0a383c455060a 0x7040c54703860a 0x1c0616c87008383) (w 0x1632384c277077d 0xa24199470b8b82 0x1c3e2d885c48e1b 0x13442a547118ace)))) (q (q (q (w 0x15242d385b28a97 0x1c561c9834c8e27 0x1c5e2d785b10b45 0x16fa23cc6ff08f1) (w 0x1c6e2d587198b82 0x156238ec47b0942 0x169c2ae471f8b7a 0x1c8e19587218b0e)) (q (w 0x11da392c4d10abd 0x16b423b47278e36 0x1cae2ac87298996 0xcaa294c4d30a51) (w 0xdfa396c011001a 0x1452397c391058a 0x167c2334515899e 0x128a398c5bf09aa))) (q (q (w 0x127a399c4d50b7e 0xbd424f47358882 0x1c6c25147378666 0x140a39cc4770e37) (w 0x8c40fe45038b76 0xe0411884988e77 0x13342d784748e7b 0x16ba3a0c5330e7f)) (q (w 0x1c3c2504743899a 0x1d162be84fe8e1f 0x127a3a3c5bd0b05 0x16f429147498e4e) (w 0x13442da84768a47 0xbbc24f474b89fe 0x1bcc2df42ef8762 0x1d3626685768de7))))) (q (q (q (q (w 0x1d462ad874f8766 0x13e23a9c1db00e9 0x2c06481fd0a46 0x15ca3aac00f001a) (w 0x1d6624f87578e32 0x12ba3adc29307b9 0x1d7e1cd875d88a6 0xf223b0c2490451)) (q (w 0x10ec1e347638876 0x4400783be8ecb 0x1da639187088ecf 0x144a3b5c7190b01) (w 0x134c28c45138b62 0x13542c683ca8a33 0x3b411746dd8dba 0x1dbe18a82a28edb))) (q (q (w 0xcaa3b8c2310451 0x1dd626587738ab2 0x2c0a080c909f2 0x15d23bbc011001a) (w 0xcba3bcc5590b7a 0x3b41bf47518ea2 0x1df6399850e8ef7 0xf1a3bfc5870ecd)) (q (w 0x133c2e34781850a 0x1d9c21d85870942 0x16023c1c3e90bea 0x1bcc25147858e16) (w 0x17042b146f38e5a 0x1574267877e8f0f 0x16c42b3477f8e5a 0x1c4638883328f13)))) (q (q (q (w 0x84c2f0478b8946 0x1e3e3bb85d90f1b 0x1dce008800d0ee5 0x1e0c2ee877d02d9) (w 0x81c104823d02aa 0x1804052800f0016 0x17843c7848b096e 0x1bcc12c83b082db)) (q (w 0x149c30081fd062a 0x132c2688575096e 0x17a439687730abe 0x3c006816d06aa) (w 0x5b62fe87770bb2 0x156426585450edd 0x12241aa872d0bd2 0x17643c680110016))) (q (q (w 0x5b62fe816d0eee 0xcca12cc3530915 0x1bce26a85458ac6 0xf723b7c1550411) (w 0x161c1df4773876a 0x16223bec55d099e 0x169c2a444d189a2 0x1e0e14883dc8a93)) (q (w 0x322377c38d0ddd 0xb8413e478d805e 0x1e460af81848f1f 0x153a3c9c2d704f9) (w 0xc7c397454f8b72 0x1c8639083268e5f 0xca23cac2770776 0xa1419947978e4a)))))) (q (q (q (q (q (w 0x12ee25e84ba8f33 0xcac13f826f0561 0x1c8c1dd44bd8666 0x1e7613b83ba8f37) (w 0x18ec3cfc09b0651 0x11cc32e47a186aa 0x1e960a787088f47 0xf7226ec4dd0089)) (q (w 0x107c3ce47a787d6 0x26c0a080c48f53 0x1eb60a083b08f57 0x16323d7c2490c8d) (w 0x26c19546df8dbe 0x1116222849e8f63 0x70c303850d02b1 0x130425f80008f67))) (q (q (w 0x119c13387b30983 0x16342d183c9078e 0x16ac2d784d5099a 0x5a430385d308e6) (w 0xfb414d82b08f67 0x204033860b069e 0x9dc32547b5810e 0x9bc1e187b50f6f)) (q (w 0x1ed43d9865c8f6b 0x107c21985830776 0x67413247b38cb2 0x1b9428547b98346) (w 0x67412e450b808a 0x13a403041a38346 0x1b960a0826489d3 0x428685bb097d)))) (q (q (q (w 0x18ec18a87ac897f 0x1eee11e820c8b77 0x16bc26685770b75 0xfac107864b08f6) (w 0x190c0af818102fe 0x195c0a480850102 0x107c1dd45bb8f66 0x1ede1a787b68f7b)) (q (w 0xfa40c0815f0c85 0x1ecc32b85bb0cba 0x16ee0a480850102 0x18fa3d9c4b70929) (w 0x16ee2dd87bf829e 0x108e21182790775 0x11aa394c7290b75 0xc5423247c1862a))) (q (q (w 0xfa437586568f87 0x2040bf818702aa 0x10d424f47c5810a 0x1f2610886428f8f) (w 0x1ca432e814f0c7e 0x1f2c3e287be8f97 0x132c2c787290cba 0x16ee32c81490b76)) (q (w 0x1efe118809503f9 0x16fc26a85810779 0x134e26985368f8b 0x14de3ce82770e45) (w 0x97a3e5c4790779 0xb241bf47cd8282 0x1f4620f86588f9f 0x1f463e885bb0779))))) (q (q (q (q (w 0x175c05147d388f2 0x127a3eac0c3008e 0x126a3e2c4350f8a 0x107c1de47d78462) (w 0x16b426585830fb3 0x1f4c32e458388e6 0x1da613b87688fa7 0x18ec3e983550c96)) (q (w 0x1f562dd80950faa 0x128a3edc2110411 0x16ec3b447dd847a 0x107c3e247698c96) (w 0x1f7e13f82b08f8b 0x13342ab85670979 0x2042df85c509aa 0xc8c07744bd810e))) (q (q (w 0x198425e87c68fc3 0x1e4225ec7690cb2 0x1da604280810422 0xca41c0842f0929) (w 0xef42c384cf0aba 0x12c02487e3883e 0x12f425b85bb0cb2 0x12f423e87e2897b)) (q (w 0x16ec32c804b0092 0x1f8e3d0864a897b 0x15743f2c32704ee 0x133e1c08587099e) (w 0x192c3f3c3150755 0x10bc26784948fd3 0x1f6423e80490096 0x1f12267c5bb0cb2)))) (q (q (q (w 0x1f1633086590b76 0x119a3f5c277064d 0xda416347ed83de 0xda6033804b082e) (w 0x12541b4821f0325 0x12425884af092e 0x158c19a436980ca 0x22c05047ef89aa)) (q (w 0xcd23f8c0470bae 0xad432547f38dc2 0x16cc37c879c8feb 0xca23fbc477083e) (w 0x1e1c2d547f98e56 0x11c1b3838e8ff7 0x28406d43678096 0x175c32180ad0426))) (q (q (w 0x1ff60418081008e 0x193c3ffc0a50fe5 0x132c27c80c49003 0x26c19485590282) (w 0x19743fe863b1007 0x1ff61c080a51002 0x15d4400c1410759 0x26c19485590996)) (q (w 0x18ec1098642900b 0x5ba403c381100a 0x53c1df480983de 0x192c157880b84de) (w 0x9fc0438081050a 0x201e4038488901b 0x18c40384b7074d 0x1d342d7480780ce))))))) (q (q (q (q (q (q (w 0x50423b83ad0e9b 0x35404a87f8901f 0x20c040880f0c76 0x201c32e87fd0702) (w 0x182c2eb80068ffb 0x29404a8093100f 0x158c2ac83350652 0x16ac2d684d50996)) (q (w 0xac2408c64f08e6 0x12c2eb829b04fa 0x21c04080670c16 0xccc37b83269027) (w 0x1e7a37bc28504ee 0x18ea40ac4cb0ab2 0x1bdc3258355100a 0x18ea40bc6570c9e))) (q (q (w 0x133c24380d10136 0x201c3ea84bd0126 0x197425b88170dea 0x1ff41c0864f1022) (w 0x18c03383a106d6 0x19c03183a706ce 0xd9e1da841281a3 0x133e13b87210781)) (q (w 0x17143eac5b10b21 0xf9c1a782b48ffb 0x204604380810526 0x1d363f3874d08e5) (w 0x15d426585590fd5 0x171424f44cb8fce 0x13361e38591099a 0x10ec13e82af04fe)))) (q (q (q (w 0x175c1a788110cae 0x198404380810096 0x206621d849e902f 0x196437a86610cae) (w 0x16ac26a85bf0f8e 0x192c40b865d08e6 0xe3c18f83810996 0x1984068804b008e)) (q (w 0x205e3a4865c89ab 0x34426a8393071d 0xaba068c04b008e 0x53c1de44d584de) (w 0xede1db846e9037 0x8f440ec4310961 0x8f440e8466903f 0x208621983c6903b))) (q (q (w 0x362411c3e90c7d 0x20c04080b50426 0x209e21d8748904b 0x16fc2cfc5c10b3d) (w 0x20ae157864a9053 0x15ea416c0ed0f9d 0x5043a7457b8afa 0xc540a083b28e9f)) (q (w 0x169c2c983c6905f 0x20ce19985691063 0x15dc3f34835850a 0x13ae2758060906f) (w 0x196420f87290779 0x20e622487d08e53 0x10c441c87810cad 0x1cac1934839895e))))) (q (q (q (q (w 0x20ee2d385a48e57 0x29441ec0d50c75 0x7bc20f87c0907f 0x210e21d84cc9083) (w 0x15a229ac83b0a69 0x12c1c748458dfa 0x2943d54847808e 0x2d432148498c76)) (q (w 0x13fc1a388491097 0xc7c23985b50afa 0x8a227fc0d1108e 0x9dc14f4849811a) (w 0x20c42d9484d862a 0x214613b832e909f 0xc7c1a680b9000d 0x175c305835d0526))) (q (q (w 0x211c27f847101a2 0x11cc389829e86bb 0xd3418a827f04ee 0xd741a880b50c96) (w 0x211c27f831f01a2 0xecc230826286bb 0x83431d823d0282 0xf1c14c815506a2)) (q (w 0x19c13f83410796 0x201a1a0c6570c16 0xd041a687138172 0x16c42c985330aee) (w 0x11cc2d985af0b4e 0xc7c068838106ba 0xd06321884709fe 0x19621aec31f08dd)))) (q (q (q (w 0x10ec21a8657076a 0x214e208822e89ff 0x11ca3e7c08d0f9d 0xd04327484f909e) (w 0x21562d885468683 0x171a42bc41106fd 0x16c427d48319062 0x1c4e389864289f7)) (q (w 0x193c18f80d1068e 0x1d3c2a34859908e 0xe0418a87b7053e 0xd3c32583530c76) (w 0xd0432e827f10b2 0x2e432143418c9e 0xd04389834c8a8f 0x344423864f063e))) (q (q (w 0xd54267864a8683 0x12f420f809b0c76 0xd041c086590b76 0x1c4613f8710899f) (w 0x15ac2be85c9093d 0x16162d885848ad7 0xccc3f3827f0fe9 0x16c42e085670ae6)) (q (w 0x10d424f85c50b7e 0xe0424284b70cc2 0x159e1a080870102 0x1962389c1ef0dc9) (w 0x1e52267c4cf0ace 0xf9c3258567883e 0x133e1c08659099e 0x133a3a7c5b10ab5)))))) (q (q (q (q (q (w 0x182c37844cf8dea 0x133e42384cf0bae 0x10c421d84af0cc1 0x9fc142882a8c17) (w 0x11aa378c0870102 0x12dc25747f583de 0x15cc3d087e89057 0x16fc2d885c10ab6)) (q (w 0x198421d849f0b8a 0x156e26786570702 0xd041e382850fc5 0x133c32b860b0702) (w 0x16fe2ad84b701a2 0x119c0f787b50c7d 0x8c424b841d0776 0x192c1aa863b0f9a))) (q (q (w 0x14c42d085871072 0x15642ae85bd0b4e 0x195c30583410b7e 0x344259823d099e) (w 0x1f922adc55b096e 0x156c2c785bd0ab2 0x1344406455b8702 0xfb4193863f0abe)) (q (w 0x9fc37882b504de 0x10ec37b864b1066 0x20fa268c0870102 0xca419b80950136) (w 0x16f42d385590ad2 0x1bc41e3858f0b26 0x198425b860b04fa 0x2042eb804b09a2)))) (q (q (q (w 0xd0406883810106 0x34626786570ab6 0x9bc2e086f10a89 0x133e239872b0b56) (w 0xc9a268c2490419 0x83c32145458efa 0xcd405280d307e2 0x2541e180830102)) (q (w 0x157e11e84b48ab7 0x16f42ac855b0651 0x9bc15884730b5a 0x9fc3958081010e) (w 0x1974267835b06ae 0xe041a080d10662 0x133e068865d0dc2 0x2a4276859d09e9))) (q (q (w 0x133c37144ed80c2 0x133e1a080d10cba 0xa3427ac4c10a7d 0xccc1d582ed0ab3) (w 0x15dc2b186070ba6 0x9dc13a85b10b82 0x11cc39585af0b56 0xd04068865d0702)) (q (w 0x16e42734341899e 0x139e16f8494899f 0x156e0a782770a89 0x8ea2b1c0290ea5) (w 0xada02bc05500ae 0x203a0bbc17902ee 0x91c38141798706 0x164638785908b0f))))) (q (q (q (q (w 0x1622c9c8310941 0xddc0dd81070e02 0x154029842e8b5f 0x17060af82048b7f) (w 0xeda29ec5b90a79 0x167c2c6460b8122 0xc2c157458d88ca 0x5540bf459f84fe)) (q (w 0xe4c25a46e183c6 0xfb41a7848c8e1f 0x1df60ea822e8ea7 0x3623d0c4490969) (w 0xf723dac03706aa 0x12323f1c43104fe 0x15e2246c3ed06aa 0x138a2bcc5a50b4e))) (q (q (w 0xf92271c0450ae2 0x6c40ca45a5876a 0x1f9616084128b4f 0x89a267c4cf00c1) (w 0x42411447e9831e 0x16662de8598901b 0x104a292c5b10a49 0x16c616283b50896)) (q (w 0x7ca414c8290941 0x643c941ab8356 0x20c616b82c88f27 0x9f241cc01702a5) (w 0xa40b2427d8032 0x59e014816682cb 0x7ca0a1c0830285 0x5405141f3810a)))) (q (q (q (w 0x30601380c08147 0x2fa0b1c02902c5 0x9c05e40bf804e 0x1c0e0158702817b) (w 0xea0cdc19b0381 0x20c0a3403b804a 0xe60128038828f 0x2820a2c0830289)) (q (w 0x5404f40a1802a 0xc660438318813f 0xf218ec0870639 0x6413d403d804a) (w 0xa66015829884f7 0xa6a14bc02b052d 0x21c18d429b8056 0x1e3e00c878e8637))) (q (q (w 0x20923b4c3e90ed1 0x2140d5482586a6 0x54e0d681528357 0xc201ac00b0069) (w 0x2c01940318016 0x6b6011828c8067 0x562145c0230515 0x7c05441598042)) (q (w 0x2ae00f80aa8153 0x1ed2146c02b0e0d 0xac2c34707842a 0x123610a848c8b0f) (w 0xda23dac4330f01 0xc8c4164369896e 0x1f3e19187ce905b 0x2261c4c30001)))))))) (q (q (q (q (q (q (q (w 0x131c00044c5898a 0x62648000898f 0x112264c4e10089 0x13bc030404589ca) (w 0x416284810480c3 0x9b20d4c5210351 0x15f42b7426d8a76 0x4162be810489c3)) (q (w 0x1402136c57d04d9 0x16f42b644e58a72 0x14062dc851a89df 0x13ca26dc5a909b5) (w 0x16a426144f38b52 0x14262ce85528987 0x131a262c59d0989 0x15c403044c78ae2))) (q (q (w 0x6296800080c3 0x1a022c52d0089 0x1b40034027804e 0x146e2e6800680db) (w 0x1a00dc01b000d 0xa40034025804a 0xae01580068053 0x1a034c069000d)) (q (w 0x1824003406b80d6 0x14b631380068a43 0x1a29cc61b000d 0x18ac003453b8c26) (w 0x15b630780068aa7 0x1a2b7c61f000d 0x18dc00345718c5e 0x167631980068afb)))) (q (q (q (w 0x1a2d4c617000d 0x1403a40078c46 0x1d62e88074800b 0xc201ac01d0069) (w 0x740194031803a 0xd603c80348067 0xca018c0790061 0x4c01d403380f2)) (q (w 0xe600980388077 0x6aa01ec0130079 0x5c0a941ab839e 0x73e004851a82a7) (w 0x9200dc5cf0035 0x175429040258026 0x1d62eb80748a37 0x14e2290c5f30a59))) (q (q (w 0x177c29d452d8bce 0x14ee2fb85528a73 0x15ba2a9c5db0ad9 0x17ec2b8456d8bd6) (w 0x15c6301857c8adf 0x16a22bec5ff0b39 0x17bc003459d8bc6 0xebc2bc846a800f)) (q (w 0x16a60a683bc875f 0x16e620981b10835 0xf922dec3e70915 0x3ba2e6c02b0052) (w 0x2e410345d180aa 0xf6040803c8baf 0xe9a2f9c131017d 0xe7a304c06d00d2))))) (q (q (q (q (w 0xe9a1cfc3a300e2 0xbc15043a380de 0x10cc1fc460f862a 0xc6e17c831a8c27) (w 0x185e01580270691 0x13a230dc12d01e1 0xad230fc313061e 0x13a2311c2f90606)) (q (w 0x189e1d682ef070e 0xc9a281c5030da5 0x1562315c38704f2 0x12522acc02305e2) (w 0x84c243462f883a 0x37c26185048c67 0x37a08ec335023a 0x11d436045038a06))) (q (q (w 0x194c00285208a0b 0x84c1aa84888c6f 0x1fc03d83b08ca7 0x211e18a82a0907f) (w 0xca242cc1ef04b9 0xe3a42dc09b0706 0x1d643f3485d822a 0x1de419347598876)) (q (w 0x218618a86ac90bf 0x81a431c1ef08d1 0xc441d54865816a 0x219e0ab86d48623) (w 0x13a2434c0b5068d 0x1faa435c6550c52 0xe1c188486d8706 0x21be2a484fc8623)))) (q (q (q (w 0x21c61c4838709bd 0x125a439c2ff1061 0x16bc1bc48758db6 0xf022d7c499092a) (w 0xc4c2324877829e 0xbc1514879884e 0x21f6002802890f7 0x21fe1c4813f0759)) (q (w 0x119c23281e70c3d 0x22061a782b683cf 0x190c31d88250c9d 0x9c61388326904b) (w 0x1b4c26e88710986 0xcba441c4cf09d6 0x1b4c26e887104f2 0x1c7c4414885899e))) (q (q (w 0x5aa441c4770b5a 0x5c20e2c1c50396 0xd22443c07900fa 0x2d4444c3510526) (w 0x223604e86e89117 0x1e7a447c5c30945 0x9c4260489190e2 0x21c43fc809909ba)) (q (w 0x130204cc4cf0da6 0x1b4c438832704ea 0xc7c1a9886884e3 0x224e05a80d68ff3) (w 0x244ac4770c61 0xaf42aa80450c0a 0x181618f88688003 0x187244bc4fb0aed)))))) (q (q (q (q (q (w 0x8c423c01d108e 0xbd617a829e9133 0xec219dc1ad0675 0x226e18a87e701fa) (w 0xca244ec32308dd 0x22861c4889f813a 0x1b5a451c42908cd 0xd542de46d7869e)) (q (w 0x22961f3875a8b7b 0x50a453c0a50669 0x22a606b80d90216 0xce42b485491131) (w 0x22b63c385429157 0x19ea30fc07f0c3d 0xa0419948af862a 0xc4c16884648503))) (q (q (w 0x22b6456829e9163 0xa7a459c4db0991 0x50413148b5850a 0x9e42138876916f) (w 0x8c00f83369173 0x221e0a788869177 0x22f603f807d08d1 0x1ef43b5c76b0f8d)) (q (w 0x1f1c21d86c4917f 0x53c3ec48c1893e 0x8ea461c5850fb3 0xa8c32448c58376) (w 0x60a463c07f00f2 0x2f2464c15f0422 0x114c25a48cb8252 0x92411348cd8736)))) (q (q (q (w 0x23462c283bc919f 0x1fb4469c7470b41 0x235e21a83bb11ab 0x2366232871708e9) (w 0x236e11481af045d 0x125246ec1090459 0xa2436a42e385c6 0x21141e548df850e)) (q (w 0x5441de48e1866e 0x2396093814291c7 0x9e4473c2750dd1 0x23ae1f6848a91d3) (w 0x12c2476c3e7052d 0x1d5c3f348ef8892 0x35c091814291e3 0x14cc12e412381b6))) (q (q (w 0x23ce0a781ef11a2 0x224e00a80131125 0x122247ac1ef02d5 0xec247bc353042a) (w 0x7440f948f98af6 0x4c00b8183030e 0x1d0412f41d1809e 0x23ee19a85ee8e83)) (q (w 0x15f247ec13701a5 0x4c09147398e72 0x1f2a091c04d002a 0xa4c2fb48ff829e) (w 0x240e239857c9203 0x1d2482c1910829 0x8cc12e490788aa 0x4fc11a825e9213))))) (q (q (q (q (w 0x24361a883469217 0x3fe08180ff0651 0x97c07e80f90651 0x3ec12e40f981fe) (w 0x110425240fb84c6 0x29405a88fa81fb 0x23ee13482ba8207 0xd8c11e80dd0451)) (q (w 0x1fec19b490f8946 0x26c01947fb88ee 0x18bc1dd491189ae 0x3143f784f69227) (w 0x245e0a0809b122b 0x122a48cc09b0191 0x52c374491b87d2 0x644125822e923b))) (q (q (w 0x24860ea8414923f 0xeb2483c453120d 0x22cc01849238706 0x24960c8822e9167) (w 0x14cc3a184b71205 0x4fc3a049278006 0x5741f14741846a 0x125420481949253)) (q (w 0xe64096838f045e 0x13c026805100de 0x241c41a853a8813 0x12c425984310812) (w 0xc5423444098006 0x992495c1ef106b 0x9dc195446388c6 0x24be0e1825c925b)))) (q (q (q (w 0x24ba285c50b02b1 0x14340ac492f8392 0x24c612485e68a1b 0x81410680b50439) (w 0x55449889338bc6 0x83249ac4710bc6 0x554106493782ca 0xc1b9861a9273)) (q (w 0x7740b24373809a 0x24ee0ed81648c37 0x24f6127825100e9 0x7ca49fc2490969) (w 0xe5c25a494183a6 0x25040bf4943889e 0x17ba4a2c15f0b82 0x29413f8295066e))) (q (q (w 0x251e2f1820907ca 0x8f410188fd04c1 0x9862f180150026 0x232247ec2070bc5) (w 0x4c00b88c987d2 0xe2426e49498bc6 0x241e483861a9297 0x5542f7828511c1)) (q (w 0x81c10280a5016a 0xd4c449494d8bc6 0x49410348938bc6 0x178c02680cb0286) (w 0x9fc421853a8197 0xd3c15b82af07ce 0xec418583150ada 0x154c0a080190026))))))) (q (q (q (q (q (q (w 0x177a4a7c0031126 0x1d8c0f785f71292 0x82411e815504c6 0x134c06280a5040e) (w 0x15dc2bf84fb0faa 0x154c04d8141129e 0x253e00185e31126 0x3f411981e91109)) (q (w 0x81c11e87cd04c6 0x134c06280a5014e 0x15fc3a784fb0e32 0x173c00485770ae6) (w 0x50404d85e30baa 0x253c2f788050712 0x15fe0f4861e81fb 0x243e682630466))) (q (q (w 0xac24a8c1410b9e 0x1d8c13f85f707ce 0x14cc3c487d50666 0x82411e815512a2) (w 0x4c05280a7040e 0x15b418585e30032 0xec448a8003062a 0x504402838901fa)) (q (w 0x3f64a785ef0136 0xcd42b287470f49 0x34c0e880a50a72 0xd54065847d0bd6) (w 0x17bc07e85db0246 0xc00a8013129e 0x110409d84e881fb 0x11941d881ed03d2)))) (q (q (q (w 0x125420e83150f82 0x15a43c4883b0aee 0xcd41c083870712 0x17ac06980a50996) (w 0x224c1aa80cb0bde 0x173c00a80130012 0x32e07e84890baa 0x9dc42883811225)) (q (w 0xcd4003834f0bd6 0x13dc3a3871f0f0e 0xc05280c509f2 0x1f32062c1410136) (w 0x1c7c29988510e7a 0x1cf604d84f909f6 0x134c24c82310f99 0x1d8c3a885970702))) (q (q (w 0x177c4a4853b062a 0x26c13b873d0f1a 0x24ea39ec0030282 0x1cf42b683ed07ce) (w 0x81c104823d02aa 0x121c0658553018a 0xc2f180fd0912 0x32e49885e2818b)) (q (w 0x12241a785f30965 0x12cc19f835881fb 0x81c25b80fd0912 0xc2f180c30196) (w 0x1022065c0c50c06 0x3f625b85e30492 0x126420e83810f29 0x12dc07e823b092e))))) (q (q (q (q (w 0x17bc2f5804f009a 0x176c449812306aa 0x31606286030196 0x13c00980171289) (w 0x24c430140cb8bc6 0x25040bf81550ec6 0x178c0278013002e 0x32c29d85b30dfa)) (q (w 0xe6c2f940fd8006 0x12d4098810300ea 0xf243b184310c06 0x178c001815502b6) (w 0x14ec07e88fd040a 0x16cc37e85e30196 0x15f423d85ab0f0e 0x251a065c003018a))) (q (q (w 0x91c12280750896 0x14b40aa83b5040a 0x7bc3ec816b0ade 0x32c29c83f1029e) (w 0x14542d687470bc6 0x11ec2d587870b66 0x32e00180c50afa 0x244444681a102e1)) (q (w 0x53c2ea85cf0012 0x154a07ec27504f2 0xc05280b50f56 0x2943b741238bc6) (w 0x10262f183370dba 0x7ec2ed82611299 0x78c38487750136 0x60c0af81870a76)))) (q (q (q (w 0x1d1c26987a50bbe 0x9dc23d85ad0b6e 0x15f42f18013002e 0x5e0658003018a) (w 0x178c123824500e9 0x98649e85e283f7 0xa4410381fb0bcd 0x1d9419b85f7014a)) (q (w 0x16ac3c385e304fe 0x15f423d85b30dfa 0x17da2f9c003018a 0x10c421d856f0ee6) (w 0xc2c2358863083e 0x6400980030562 0x2404003473d83de 0x1cf413f85f30eca))) (q (q (w 0x11ec2d9883b0dfa 0x15f406581d10a72 0x1b722f9c003018a 0x98429d820502aa) (w 0xc13f828f0526 0xbe42af473d8bc6 0xc642a98431116e 0xacc185835110c6)) (q (w 0x4c028873d0562 0x157e00181ef0032 0x12d420b82490325 0x13c03982f905ee) (w 0x10c42b783190bc6 0x11ac431841d083e 0x4c02882b10616 0x1cf600181ef0032)))))) (q (q (q (q (q (w 0x17dc103829104c1 0x9fc19b8409014a 0x180c2af85ef0e7a 0x16ac3c385e30be6) (w 0x16cc41d85b709a6 0x32c0e8853908f6 0x31600180c50afa 0x5e06280170bd5)) (q (w 0x3162e780090975 0x32e0b281dd1241 0x8320e8c7890669 0x2ec49b42618176) (w 0x592204c5e300de 0x157e1e189330efa 0x9d42f9c0c509b9 0x175400482d10e7b))) (q (q (w 0x26c3b881fc8edf 0x53c2af82130aa6 0xc29c80170bc6 0x84c42d85528abf) (w 0x1c942d6847b0bfe 0x178c2af85270a46 0x10240788521002e 0x157e001804d0786)) (q (w 0x17ca39cc0030e71 0xb4413a83850466 0x148c1df832903fa 0x175400487470e3e) (w 0x154c04d888f029e 0x5c2f187390426 0x16022f9c0030a72 0x53c2f983bd0e66)))) (q (q (q (w 0x157c11e82490c06 0xc29085390bc6 0x1c4c29c455f8bce 0x250c0ca45f38006) (w 0x8c446781d900ea 0x2d42a989270be6 0x12cc25a8907041a 0x13c12483930812)) (q (w 0x179c2f180030786 0x8d43b7404f8abe 0x206c1df81fd034e 0x10260a787470a46) (w 0x163c09189390791 0x154c04d840909f2 0x48e00185e30a72 0x18141a683510531))) (q (q (w 0x48c18f85e3016a 0x48a2f9c3c30abe 0x1cc0b2820d016a 0x17ce2f183c30be6) (w 0x8041a6827f0b25 0x178c00b85f3047a 0x13c301855f063e 0x164e3a387088403)) (q (w 0xd4423985eb0b5a 0x84c05a80d50afa 0x540098123029e 0xc29c80170bc6) (w 0xe440fd804d11ca 0x562f3855f0402 0x102413a80c501f9 0x180c21d801481fb))))) (q (q (q (q (w 0xa143074015809e 0x7ac0a6816a809f 0xefc38480fc8247 0x11cc47f814f0b5a) (w 0x5c2f182130afa 0x102207ec0030a72 0x17fc10985530136 0x144428a85b308f6)) (q (w 0x53600b85e30006 0xc2c15784830561 0x4c19983b104fe 0x1e342b680170032) (w 0x102427c85650aea 0x84c2a9809b0282 0xc29c80170bc6 0xec2100c0150bde))) (q (q (w 0x13c2b683330b3e 0x3f42a9835b0282 0x1d1c2a487870af6 0x16b42d985ab0b6a) (w 0x534100857d08e6 0xc29c80190026 0x832009c0150bde 0xa641a64015814a)) (q (w 0x8cc0a881fc8033 0xd409e80c8809f 0x9d406284d709ba 0x24195827904ee) (w 0x13c07ec09b0baa 0x16d43a285230136 0x5a423985ad0e3e 0x8442be820f0aa6)))) (q (q (q (w 0xc2f180170026 0x3f638f80fc8027 0x178c00b82111205 0x1d1407e413d8006) (w 0x177c09e85ad0b6a 0x53613c873c81fb 0x148c0fe82350656 0x8062ea80090e3e)) (q (w 0x24062894b0651 0x26c13c82750baa 0x9dc39187a4818b 0x26c062832a8813) (w 0x8d40a683be818b 0x158437c852903fa 0x3f40a780c50aba 0x31604d85d50012))) (q (q (w 0x4f429c81eb0dc9 0x13c29185310b5a 0x26c00180c50466 0x3f609480be818b) (w 0x7bc3f6881f04b9 0x9fc0528338827b 0x11241f2820d0bde 0x15bc0aa8935076a)) (q (w 0x17dc0f787d902d6 0x16cc28a87470026 0x14b412485ab0f0e 0x84c2be847b0b5a) (w 0x176c1078539029e 0xc2f18017018a 0x8a41b9846e829b 0x55409141eb876a))))))))) (q (q (q (q (q (q (q (q (w 0x40c04e876f041a 0x8c40fe88ff077e 0x1d1c00985f703d6 0x16ac3c385b30a2a) (w 0x11ec2d685230a5a 0x15f41078539029e 0x5c06285db0426 0x140a081c0030bc6)) (q (w 0xd841b282e90202 0x10c420982b9058e 0x128c24f8241047e 0x13bc2ea85cf00a2) (w 0x17dc1da85ab0e32 0x10740fe85210026 0x11ec2d6852311fe 0x180c1078539029e))) (q (q (w 0x176c109857d029a 0xc2f18017018a 0x55447a40518462 0x8a407880b1041a) (w 0x16cc28a804d00a2 0x84c2be847b0a5a 0x176c1078539029e 0xc2f18017018a)) (q (w 0x79404e8626809b 0x4dc091816b03fa 0x8a409a81550462 0x46405880eb041a) (w 0x14542ea85cf0012 0x15ec2d587190b66 0x180c0a7852d0b6a 0x11ec2d68523029a)))) (q (q (q (w 0x84c2be820f0a72 0x3142ed8003002e 0x113448240098bc6 0x2403a4051876a) (w 0x206c20e85b100a2 0x4c2fb8103009a 0x11ec2d6852d0e8e 0x83c29c82130afa)) (q (w 0x178c00b80c50bb6 0xa441fa40098006 0x7ec22583e507be 0x17dc1da800903fe) (w 0x83c109852d0026 0x178c00b80c50bb6 0x2743b740098006 0x10943a383bf0402))) (q (q (w 0x16b400485fb11fe 0x15f429c814f08f6 0x3142ed8213041e 0xe2f18003002e) (w 0x1322004c09b0811 0x3fc1de84c3034e 0xcac0a7827503fa 0x5e05383348027)) (q (w 0x1360ab81c50791 0x1b4c0b581a109bd 0x16a4374405190ce 0x1d4026805080eb) (w 0xafc136404d923a 0x1b9a028c70d050e 0x1292062c27904ea 0x173429d40ff8482))))) (q (q (q (q (w 0xf92080c4310876 0x402081c3b50892 0x6d40f941018006 0x69e23c87bc829b) (w 0x8aa0e2c6df0f69 0xd20f2c1150212 0x32444881eb89b2 0x7ee04d8141009e)) (q (w 0x1bb2100c0770ba6 0xc36d426d8006 0x1660018058857f 0x185a19cc0030ddd) (w 0xc2e643658006 0xae001802a86e7 0x1b2014c0030051 0xc013406d8006))) (q (q (w 0x1a60018068804f 0x1aa226c0030c11 0xc43e406b8006 0x148600185ae8a07) (w 0x193a001c00310e9 0x99c199455f8666 0x13a60f684e88b3f 0xf243ea85a30f85)) (q (w 0x8ea2d4c41d0862 0x11e02480470492 0xfa403284b102ce 0x16a4068847d0932) (w 0xfa432b83ed0c96 0x22c04f45a982aa 0x82409780be813f 0xe1c1d545af840a)))) (q (q (q (w 0x142a945cd8626 0x142428345538c76 0x1de41944509857a 0x175604e887f0b9f) (w 0xf022edc02b07b9 0x16721e0c011001e 0xefa2efc643000a 0x73436a45e38b0a)) (q (w 0xd8c25182f3023e 0x1622f3c4ef06c2 0x119a08ac2e5022a 0x17ae0f784750e2e) (w 0x81a270c4e10b91 0xfe22f7c2091276 0x84424343f9883e 0x16cc37e87628be7))) (q (q (w 0x9f437845f788ea 0xada2fdc04b0666 0x20402585ff84fa 0x202c31f4603810e) (w 0x1f74106460587d6 0x1814157460987ae 0x21c04086430c12 0x16b43a380a50cae)) (q (w 0x180c23985ab0e32 0x16ac3c38335104e 0x224060460388e6 0x20f2044c0db01b2) (w 0x20419580950136 0x16b413b871f0106 0x294301864b08e6 0x11c32140db8fe6)))))) (q (q (q (q (q (w 0x12c21784050962 0x34424c84950092 0x119446983ba880b 0x1d92301c31504ee) (w 0x18fc13f881b0f0a 0x180c32583ed055e 0x195c043808104fa 0x124025842f076a)) (q (w 0x1074202866109fe 0x101624280d1092a 0xd22302c0ed06f9 0x9fc378864f0a8e) (w 0x9f427f84cd08da 0xed43308657100e 0x12c20f8659096e 0x13fc24f4547880a))) (q (q (w 0x9fc3b286568c13 0x20415b82af07a2 0x171c304460f810e 0x1982307c60f0dfa) (w 0x10143078617896e 0x185a307c04b04fa 0x183c325860309fe 0x1ec2202c4050a8e)) (q (w 0x151e13b85890e4a 0xed43e2842f0f65 0xc5414f82850cae 0x151c31d83530c9e) (w 0x16242a5804904ee 0x151e02580d1080a 0x11f4062873b0931 0xcac25e83b51026)))) (q (q (q (w 0x18ec3cf809b0712 0x192c1a783550c9e 0x162c39285290a8e 0x181c03b85d30b12) (w 0x206a2a3c40501a2 0xfb423e863f0c5e 0x183e20280d11026 0x1332313c41d0f39)) (q (w 0x125425b866109fe 0x192c142862701a2 0x193c32b85470c1e 0x120423e8186899b) (w 0x10740a7863f092a 0x20e43db83bb077e 0x151c3e883b5099a 0x34404280810092))) (q (q (w 0x174c3744405880a 0x62266c60700ee 0x13fe2368351015e 0xefa2a3c0ed0459) (w 0x81a307c4730dfe 0x972313c20d02ea 0x107422f849b0462 0xef406283ba8dab)) (q (w 0x81c11e80f90daa 0xf240b2816702ea 0x1dc03285d302aa 0x1d1c1e183410c0e) (w 0x16dc26985ad0e3e 0x197423985b30dfa 0x3e40624167880a 0x8f430380770ba6))))) (q (q (q (q (w 0x5d4106864282eb 0x1c7c3a383bb077a 0x11cc2db84d30b5a 0x1420bac4050cba) (w 0x1374261854f0706 0xcac169809d0992 0xee40d283f7064e 0x181c03b85d30b76)) (q (w 0x1e1c2d6871f0b6a 0x101432e84730b56 0x8f40d0825c80a3 0x274261820d0992) (w 0x7f413c82750c86 0x1dc2e980510c1e 0x134c2d685230c0e 0x101432e84730b6e))) (q (q (w 0xd0420e849b0462 0x229c327816702ea 0x21c04082b1055e 0x16ac3c3804b04fa) (w 0x101432e864f08e6 0x14603383c30536 0x1e1c02887990c95 0x197432784730b56)) (q (w 0x5e431b4051880a 0x18c033808d06f2 0x101432e846d00ca 0xe0c31b41678682) (w 0x18ec0b3880682eb 0x11b4425834682cf 0x11b41a3816700a2 0x5a4286416780a2)))) (q (q (q (w 0x181c2e983f10982 0xeec13a81cb0786 0x11cc2d68747083a 0xf1c15b84050cba) (w 0x204157827f0796 0x1bf4025827d010e 0x101432e84730b66 0x21fc062832a82f3)) (q (w 0x174c06a80950f7e 0x181c041808100ee 0x8f4106821a81ab 0x8c4202814104be) (w 0x82432141a18c76 0x5e424d80d50342 0x9fc1a183cb02aa 0xd040438081055e))) (q (q (w 0x59c028804b04fa 0x1bf42d685230e3e 0x134c2da857b0b66 0x101432e84730b6e) (w 0x1c7c3d8863a81ab 0x101432e84730b5a 0xa6413b83491096 0x11b403380d50c96)) (q (w 0x182206ac0510786 0x197423985ab0e32 0x136c01a4167880a 0x1ee419284c90192) (w 0x21fc0a0880f00ea 0x9d432583510c76 0xeec3ce83bd04f2 0x14430380770ba6))))))) (q (q (q (q (q (q (w 0x15ec3a285ad0e8e 0x11cc2db84d30b6a 0x1d6202865d01aa 0x1d320bcc4630761) (w 0x13fc325839302ea 0x194031806706a2 0x198440380510786 0x354202865d02ce)) (q (w 0x18ec0a0817880a3 0x107424d823100a2 0x16dc2bd84d300ea 0x101432e84730b6a) (w 0x10143e940518682 0x1d60288657076a 0x20415b83d1055d 0x195c025827d010e))) (q (q (w 0x196203ac07500a2 0x14432b83b50fee 0x101432e80750c96 0x1d63b4864280a3) (w 0x99206ac09b0a6d 0x207412e416783de 0x68601a80c882eb 0x86e11f84470941)) (q (w 0x1cda202c3230df5 0x13a2231c7870e32 0x84c24544db83d2 0x13fe42480be89d3) (w 0xf941ee815f07e9 0x16ee028846e8a6f 0x64a304c1690401 0x194024880701da)))) (q (q (q (w 0x61e41c81868093 0x1b5621a88290fd9 0x126420e823111e5 0x7442e246db892a) (w 0x1b9e21484dc83a3 0x1bb624d841d0fd9 0xd04376823110b1 0x172c26985c71076)) (q (w 0x1c7432e46ed8942 0x190c376863f0ed2 0xc7c49186368ddb 0x1bbe032806300ce) (w 0x12842e4857b0b76 0x197419888250282 0x13410044a18e3a 0x18ec4028017070e))) (q (q (w 0x174c43f85fb06aa 0x195c325860700ee 0xf1c14482870c9e 0x1e243ea857b0f32) (w 0x1d3c27d85130a4a 0x12942e285c90b0a 0x1c7432e84a10c9e 0x1bba026c6ed0cae)) (q (w 0x128632788250282 0x201404d83870025 0x84c108863b0c7e 0x128419a80a5040e) (w 0x1d3c29287890af6 0x127c2e285c90b0a 0x181c03b85d308de 0x134321823d00a2))))) (q (q (q (q (w 0x9fc29b404d902e 0x1286028829d0666 0x137c29bc4d90065 0x18fc0f7812302de) (w 0xf741f283eb02aa 0x21fc2e6833304fe 0x145402880770ba6 0x15ec2d587870b66)) (q (w 0x13421884730b6a 0x30c1ad416f8c96 0xcc406d84a102de 0x10c423985ab0f0e) (w 0x36e32e8643009a 0x18fa0b7c2410945 0xf941f5815511ea 0x164c32582930eb6))) (q (q (w 0x48c13844a180a2 0xfac0aa863f0882 0x174c149875b07ca 0x1c7c028860700ee) (w 0x11cc2d985150b5a 0xbd2091c04d0862 0x6743e04271861a 0x9c426784dd034a)) (q (w 0x48c32582770622 0x1dc2e9887f0942 0x145441d85ad0c0e 0x16d42bd85b30a92) (w 0x904026843108e6 0x128c06d864f0cba 0x197423985ab0e32 0x13206dc04d0886)))) (q (q (q (w 0x36c32b81238876 0x67621d865681b7 0xcd42b28747077d 0x1fc40a780d3014a) (w 0x192c13b80830102 0x18fc02885bd08de 0x48c32b87690426 0x672091c64301b6)) (q (w 0xc8c2ed41a58ed2 0x10ec32b846f07ce 0x19c40283830c6e 0x10c4028806500c6) (w 0x48c31d804d01b6 0x18ec004863e80cb 0x196032864b0246 0x36c02681a50c85))) (q (q (w 0x139448c406580ca 0x19441281410a9a 0xc5443d412381b6 0x192c01782770246) (w 0x1342188051114a 0x36c03288250c9e 0x69431f804d033a 0x136321804d01b6)) (q (w 0xada032c4b70909 0xcdc32740db84de 0x69a091c27f0526 0x112432c872909aa) (w 0x230c2d1419d87ca 0x112432c841f08ce 0x18fc1ef81ef0862 0x134330876907ce)))))) (q (q (q (q (q (w 0x2040ce41a580a2 0x1440268661010e 0x2943d7820c833b 0x1d1c3c3819d0246) (w 0x197423b85ad0b56 0x190c0268661034a 0x12fc0ac412382aa 0x168c2c287a882b3)) (q (w 0x67618a841f08ca 0x192c21884490cb2 0x69602686610246 0x11dc01788230cb9) (w 0xf7c42a87430542 0x1440d283e504fe 0x48c325831502aa 0x198420e8368805f))) (q (q (w 0x15dc3d641a5809a 0x48c3258315005e 0x1260248378805f 0x48e23d88f90b69) (w 0x18fa138c3150282 0x1974004807580ea 0x11e43ec427184e2 0x193c25e85fe856f)) (q (w 0x204025881107ce 0x1ca406d42f5810e 0x107c2d687470776 0xadc31f83eb08ee) (w 0x20432c82f50cba 0x26c138864b010e 0x1d6c1ad85fe81b7 0x14404380810096)))) (q (q (q (w 0xca41c484cc856f 0x7f40b58275033e 0x148c28a88b9077e 0x16b42d987470e3e) (w 0xfac31f814f08ee 0xbc0618471056e 0x112404d82710c96 0x67e026866101b6)) (q (w 0xef42c5851911e9 0x19740d2802f029e 0x198406d8449033e 0x67c32e8075009a) (w 0x1d613f855e805f 0x68206dc0670531 0x224404c84d90272 0x174c40d83bd02a2))) (q (q (w 0x1d1438f860700ee 0x11cc2d6809b0b6a 0xe4c18f804880ef 0x107420a8413058e) (w 0x1d406d829d00ee 0x72c21e84330cb2 0x12c13f83cb078e 0x19841a0805100ce)) (q (w 0x1e1c2d986fd009a 0xbc32b84730b56 0xac430483f08093 0x107c32c84130f26) (w 0x1440438081083a 0x16b4291871f08e2 0xbc23985b50e8a 0x206c100404b853a))))) (q (q (q (q (w 0x1d1438f829d0096 0x16b429180490b6a 0x24b4325404988e6 0x16b438f809b0092) (w 0xee40fe404988e6 0xd043eb809b0f62 0x11cc2d685230e3e 0xc3c0e180768097)) (q (w 0x20ec3ce846508ce 0x11cc2d986fd0792 0x12a017c02f0cae 0x124218802f083a) (w 0x12242d4817e805f 0x1f240428081090e 0xef431f80498292 0x107402686611036))) (q (q (w 0xbc32e84b7092a 0xbe02686610682 0x13433084b70f45 0x12e01786f90b66) (w 0x12c02680490cc1 0x19e04d81fc8093 0x19c0a780490c7d 0x125424c82310a52)) (q (w 0x11cc32e858b0682 0x12c01786f90b66 0x12638f8326805f 0x193a025c31f0e29) (w 0x294033c0b5066a 0x7bc0b58155041a 0x83c124863f029e 0x1454017863b0c86)))) (q (q (q (w 0x11cc2d587870b66 0x191c32e804d0cc2 0x1443f8846e80eb 0x294033864280ef) (w 0x11cc2d5878701a6 0x20c04080770cba 0x19e017863b00ea 0x1254033804d0c2d)) (q (w 0x1d603380d1083a 0x23c06080470409 0x121c06983530b52 0x20403182150912) (w 0x1264017863b0106 0x34424a805108de 0xbe026866100ce 0x234429985a30279))) (q (q (w 0x1d4017863f029e 0x198406884990462 0x11bc3f88067009a 0x198403384b700a2) (w 0x924102402f809a 0xa7c3798542808f 0x13942b0404d850a 0x18e017856280a3)) (q (w 0x19e342815f0d8d 0x1d6017800506e5 0x8a4106812909fd 0x20604680fc80ef) (w 0x14ea041c78300e9 0x15ba042c02f000a 0x2344654087876a 0x30617e82988133)))))))) (q (q (q (q (q (q (q (w 0x21aa068c26b0ab1 0x8c46f40db8bea 0x31600780c481fb 0x235a09cc42511c5) (w 0x22ec08e413d883e 0x67e0178502823b 0x4bc38141a183ba 0xad416e827c834b)) (q (w 0x77c22b41cb8566 0xc5445687988403 0x12c2138c28504ee 0x113c257429f88a2) (w 0x93c14f42b78736 0xbd61088164853f 0x514085803701ad 0x56c102430d8286))) (q (q (w 0xbdc16a83188623 0xbc002802685ab 0xd0604680ee85ef 0xdfc1bb810901dd) (w 0xee60a7867886d3 0xf7a1f2c2d90591 0xd3c060442582c2 0x128609d861e88f3)) (q (w 0x5ee017817b0071 0xde21adc03706b5 0xd0225ec1330256 0x115425a41298252) (w 0x12fe05c820c8683 0x64a163c2fd058d 0x1429644cd83ae 0x7b445144d5805e)))) (q (q (q (w 0x10ec2c8876289cb 0x140e084812889ff 0xc7c1bf804b06ee 0xf7a2a6c3010a87) (w 0xbc10483e1034a 0xd341a880bc834b 0xafc20a40bd868a 0xd5401c4559805e)) (q (w 0xbc1f382b1055a 0x12c40d0820c8abf 0x158e10788648ac3 0x67c002802b07c5) (w 0xa441f14591805e 0x9b6017826c8b27 0x16215fc02f057d 0xbc3814059805e))) (q (q (w 0xee017803a8b53 0xa3201cc02f0071 0xbc19c428d805e 0x161e01785868673) (w 0x1482002c02f0009 0xbc0014521805e 0xbe01781148007 0x12cc0ec83070009)) (q (w 0x8dc02c41158962 0x115425845bb8472 0x176e0f788b68ba7 0xe0c13b885f0755) (w 0x16be01485ae8bf7 0xe22ffc2370fd1 0x162303c2130422 0xde41bb80e50586))))) (q (q (q (q (w 0x185e0af82088c13 0x18ee0b0824f0409 0x6140c181b303e5 0x1e00280068c7f) (w 0xf6c1a6832100d1 0xd32321c39d0176 0x15c2323c0b90642 0x944130464b800a)) (q (w 0x83425f802684c3 0x191c1cd80048c9f 0x944058820a8caf 0x82e22985928163) (w 0x164e12880b70419 0x195a32cc3831009 0x2c232bc647073a 0x56c10640b1841e))) (q (q (w 0x19860b0864e8cbb 0x1bb63ec841f11a9 0x12a377c0ad0439 0x1e4c15846f1804e) (w 0x1bee1fa83e28de7 0x90a250c4a104c5 0x50445946ff8a56 0x1b7c1e44703827e)) (q (w 0x10d4043853a8dbf 0x162080c1010876 0x88424d453b8472 0x16ec24d470d86f6) (w 0x1c5e3de86b68e2b 0x1a0a38ec4b90929 0x42c0504723829e 0x952050c0d701b2)))) (q (q (q (w 0xdea06bc07100e6 0x125206cc1330256 0x1ca61bd810b8956 0x1aa152c2a504f5) (w 0x41c24d47338646 0x1cde1d383490252 0x1cda39cc1070251 0x9ec1548073054a)) (q (w 0x1ccc1be83770216 0x9f2085c06f0f26 0x1b22e8c0050ba2 0xe5c1bb87378646) (w 0x1cec2e887288e77 0x42c12a879301b2 0x1132085c79301b2 0x17461be80ed06ca))) (q (q (w 0x174418f83230899 0x12ac3c9827b0552 0x42c3c9870d092a 0x1a840d386a28217) (w 0x2fe04680be8553 0x94a386c06d1061 0x1ddc2ec472980e6 0x1d0e21d869e8e7b)) (q (w 0x2623b4c45900e9 0x1dbe1a6834506a6 0xbfc302c3230c09 0x1c341bb4771800a) (w 0x4ac077470d880a 0x1e3c08547758212 0x1dde40286748217 0x10623bec02502fd)))))) (q (q (q (q (q (w 0x1ef43654783831e 0x1b2390c7210e56 0x10d4362477b8ef6 0x67c10647858876) (w 0x126a3cac005004e 0x1e763c7827d00ae 0xd243d1c0b9004d 0x81437780268f4b)) (q (w 0x83c05f46ef841a 0x1e540ad8205041a 0x10540ea8074817f 0x23bc1cc84a70206) (w 0x16c63d083b50b62 0x1062074c0e900d1 0x1a423d6c41303b2 0x1a3418a868b116a))) (q (q (w 0x59c34047af8d16 0x1d0e3a1849e8f67 0xde23dbc08d004d 0xc0c14c47b98252) (w 0x84c10347bf868e 0xe8e03983a28f87 0x1a8433c84350dd9 0x104c3d6845a8f8b)) (q (w 0x59c34147ad80da 0x1f26111837a82cf 0x1ac03680690ed1 0x15bc21886ec8ed3) (w 0x42c2d883730a72 0xfac152832308da 0x15ba13dc71d04f6 0xc8c152c57d034e)))) (q (q (q (w 0x129c3e445b184de 0x16c420984190f5a 0x9ec3c9832308da 0x9ee3ce849b092a) (w 0x1b403482050bbd 0x16c6191802900d6 0x16c23d6c7d90ced 0x9ec085849508fe)) (q (w 0x1e4c30282a484f7 0x1cc2152c79d04de 0x126a2d8c7c7086a 0x9ec3ce8609046e) (w 0xed413d846e8e63 0x39402c42a5854a 0x1f261bb837905ae 0x15f42b7826f034d))) (q (q (w 0x9ec38688730c0a 0x1cc639887cd8f3a 0xdf420cc2230831 0x1f4416b85ba8fa3) (w 0x1f4e1ba88528fa3 0x105c22d84a70929 0xdf4035806d0446 0x126c3e887d30c0a)) (q (w 0x9ec3ce810b0e62 0x1742085c7cd054a 0x16425b847d05ae 0x1e7411c8237092a) (w 0x42e24d810b04f6 0x1f22152c41f0d25 0x1e7424d810b046e 0x1e6435b410b84f6))))) (q (q (q (q (w 0x1f1c349427b8d8a 0x1b2c3b583ba85af 0x17463d5867088b7 0x1ab2398c7ab0cdd) (w 0x107c22d427b84f6 0x10d4301445b8d96 0x24338476b883e 0x11623cec6ad0d06)) (q (w 0x1e3c08547c9860e 0x63611b818c8217 0x7823e6c13b0da5 0x1c8c2a247d1835e) (w 0x1f163e286a48e47 0x236a3e9c06b08ad 0x20d4358436f86de 0x1f7612280048faf))) (q (q (w 0xd3200cc2f70031 0x142be47e98182 0x1dc63b884048afb 0x1fc624f843b0d21) (w 0xa9e1a682a7068d 0x7f2403c0ad004d 0x1822405c09d046a 0x841e546098672)) (q (w 0x63c02c43cb8046 0xb4e16983ba9023 0x55e0ab84470791 0x8a411380e51021) (w 0x89c2ff853a844f 0x111e0028538844f 0x98e03d807d04c5 0x14ee1ca81910009)))) (q (q (q (w 0xa820adc15b033d 0x1fc03c864d050a 0x1ec03e82648543 0xddc3f0837a80fb) (w 0x75e0eb82288fc3 0x16ba39fc73f0d9d 0xc6415745af8646 0x1d263c287489023)) (q (w 0xfe2409c4b90931 0xc7c2d748178b32 0xe340dc8002903b 0xa40fc4b90672) (w 0x17da411c4b9071a 0xdc0bf869f02aa 0x209610786888bef 0x208c11b81b50bee))) (q (q (w 0xfbc1f88339103e 0x207e0a487ca8bef 0x5fa411c5f71025 0x12520dac1b9036a) (w 0x1b822fbc4b90bee 0x1bf42338763104a 0x10ec01b85b31076 0xfbc1f8881f08e6)) (q (w 0x17dc20e826d0d3e 0xe3424c45f79046 0x1b8625c8497057e 0x207e2dd838b0929) (w 0x1b8425c86a304da 0x1b863a485f78bee 0x15ec1de887f0189 0x23042e285c90b0a))))))) (q (q (q (q (q (q (w 0x196c365841f08b6 0x116e2fb86e10c62 0x17de1c585bb092d 0x203a370c18f0a8d) (w 0x209c38e866f0702 0x10b43a4471d88b6 0x9b4409442d8672 0x132413384c2901f)) (q (w 0x22c41e5876502a2 0x1d9c1de83bb117a 0x16cc3a3883b0dfa 0x3cc239843b0b5a) (w 0x1d2438e841d057e 0x10b4407869e8e93 0x1b12216c7490e3a 0x16ac38c842d0f8e))) (q (q (w 0x24a216c74908ea 0xc7c05c82a706d6 0x125c40f86a28e3b 0xeea3a4c42d0972) (w 0x1262407c3bd018a 0xafc1c6881384da 0x1d2425c86a3103f 0x13d41454749885a)) (q (w 0x32443881ea89eb 0x170c0f684fb102a 0x26c22285b10b8a 0x50420f865b0bfa) (w 0x1d2436586c702d2 0xa74216845b0ce6 0x1a920f5c3f107de 0x1a92216c4950bee)))) (q (q (q (w 0x1a5a216c42d103e 0x19d401b817f041e 0x197c14e816903f6 0x1d1423381e30c02) (w 0x55438f85231076 0x16b42d985b50292 0x10cc23b87cb0dbe 0x12e421686cd083e)) (q (w 0x1b2436783ef07e2 0x70c233417f83d6 0x1bf441d843f0792 0x3b442b85468387) (w 0xa9c3f441e388da 0xe4c097812b06fe 0x1a6c3cc869883d7 0xa84324442d8d3e))) (q (q (w 0xb641bf42a18caa 0x1d2616285b888b7 0x1904349843303cd 0xde20f3c6770c2a) (w 0x2343e7837f05b2 0x1536182854c8f9f 0x1a82074c0e906fd 0x1a7c34c869b038a)) (q (w 0x1c40378456838b 0x208e32080c4902b 0x1cac315874111cd 0x1c7c2f286190c8a) (w 0x8f41c083390332 0x1d0436c84d48e83 0x16b425a824f04a2 0x1b66344817f08e6))))) (q (q (q (q (w 0x11b419c836d0b71 0x10540d7819286db 0x191440741938936 0x107415f80f30c32) (w 0x1d1c236824f0326 0x3ce1b684730b5a 0x1a220c9c2cf05a5 0x5fc36c84b501e6)) (q (w 0x6be3cf866481e7 0x199a167c25109a9 0x5540fd86890162 0x1a7c32284d50792) (w 0x1c7c21881690bca 0x9c31340b18a46 0x1262169c4950952 0x38408380bf0952))) (q (q (w 0xb4c15f840706f6 0xa7405840bf889e 0x16cc37e85ad07de 0x114423985b50e8a) (w 0xfc40bf80f3089e 0x1b7c13a81588163 0x16b42d981c30092 0x1a842198477083e)) (q (w 0x1262f286190d3e 0x1ca2070c24f0969 0x16fc24d40f380e2 0x5fe21986b482b3) (w 0x1bac43881c30a19 0x1a84024841f0272 0x1d1c2f2869f0c8a 0x11cc2d986fd0b5a)))) (q (q (q (w 0x1cdc3e9404982d2 0x2c402442d38646 0x1ed434d404987e2 0x2c634f86990d42) (w 0xb221b6c1410ce1 0x1fb433c43f18602 0x101e34f86a10866 0x312024c0490d45)) (q (w 0x19ca254c329013a 0x143605280b51006 0x140e1bb850306fd 0x12bc259854d0401) (w 0xd1406085028a9b 0x1352060c31f068e 0x9dc3584627889e 0xadc0ef80188db3))) (q (q (w 0x12cc2a684af03d6 0x1b320f5c0c108fa 0x204236fc7850866 0x9a394c02b00da) (w 0x122323c34d0c8e 0x210a0f5c31f03d6 0x9443134741850a 0x189e25984af053e)) (q (w 0x1fb236ac41f0da9 0xe2c3dc47d3883e 0x1f823dcc2c900aa 0x156c34340d981b2) (w 0x10a4468455b8d62 0x127c26185c50992 0x15142ea82790fc3 0xe1c3f048038876)))))) (q (q (q (q (w 0xa1c21d88030712 0x18641dc843b1066 0x1a942f286450d36 0xd12401c69f0fc3) (w 0xd3c408c0b90056 0xfcc401831f054e 0x13434d42a78092 0x13634c8277062a)) (q (w 0xa9c1f688258d3e 0x26c33348278092 0x1d8c2c7871f065e 0x107424b81b502aa) (w 0x1a6421d82770c06 0x5043a841b58076 0x19d413b83150136 0x6d434f432f8d62))) (q (q (w 0x14841c08339065e 0xc7c3fc80c108fa 0xa9c10883ed104e 0x17ba0dac6890092) (w 0x16fc06c40b98172 0x36625b84b3092a 0x182c19183f106fd 0x19f437686b6854f)) (q (w 0x19e437686a087e3 0x12dc41586270862 0x209e34481b50092 0x140a681b90ef9) (w 0x77c2278003033e 0xdfa0dcc339071a 0xa9c180877505a6 0x20ac1c581b90402)))) (q (w 0x84425b84b304a2 0x2fc21741b98092 0x126419180570376 0x20ac0dc8521092a) (w 0x1241f681eb096e 0x1260da88270d12 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,262466865186226009010262474756),(1,140753260478620),(2,113261375897747),(3,963883581633183830),(4,4899282969),(9,7221379711216800929596384078774276),(10,104465886920727),(11,188022327074841),(12,569519521387309359252769194142),(13,1196039),(18,1196169),(19,1237138),(20,1368210),(21,1630354),(23,130306960498860),(24,145138219417609),(25,145140366901257),(26,145140367032329),(28,11275534473),(29,13423018121),(30,13423149193),(34,15089778950057228369924),(35,1148520721666203814),(36,1049465171914481850),(37,1148538315932745878),(38,117661167468647),(39,20669898772),(40,2793753),(43,13758865594),(44,13691617436),(48,14942214005766452543494),(49,113262516822174),(50,140204444549336),(51,9150409311109021220904),(52,1302674),(53,1433746),(54,1695890),(58,8781690634858308944030),(59,64684541958910217041526936),(62,21475328017),(64,117658147291287),(65,71939646596776409353797790),(66,1035941175671111782),(67,127008827916394),(68,534854781291855223646099546248),(76,100065961246871),(79,14161215637),(80,7969822186296669520008),(81,10470228117),(84,152834129723415),(85,152837887868951),(88,13208922725547043782842),(92,8486470648993630453907),(94,549710364954050971720331018386),(96,69521425968616984666505402),(98,310768717132857350),(101,8707921675162345603239),(104,459408398510252036),(106,7248355353),(107,139651869827258),(108,631424684301891097439002771642),(109,569483248557709473859642834972),(112,1148548761762848943),(116,999919527894007967),(121,113812272791734),(124,186938452066333),(125,175926021586973),(126,31133049908326391034806276),(127,210015244632095),(128,9798934639),(129,1148547113099509926),(130,129660688624812113319378964),(133,129758010237125),(138,9445881488109351452819),(142,12617964795870677524484),(145,8120827936),(148,102265051635863),(156,23891632173),(158,69826169569321),(161,10805821596),(162,10805821592),(163,10805805208),(166,12685025454),(169,1400997),(171,1612358492499599401),(172,128657625940125),(173,927842139895029918),(177,100067236446375),(178,126455515512999),(179,11806970141853008494624),(182,8053252101),(183,25636626463),(186,111232982473814757773639728),(187,65289669010055928265121957),(188,1585442998010216480),(189,101716705083529),(191,1035945569489346646),(195,8560118009301235474568),(198,855786745283059866),(201,23891517517),(205,19998842923),(206,7382851657),(207,113261375971486),(208,131405465313438),(209,175926021562405),(210,70126220951329077441519782),(211,8121049156),(212,126941195826498353548836900),(213,1450155),(214,12027736546106405347394),(215,186929191780444),(224,163830521233451),(225,233653469503535),(226,8634112172071532839033),(229,1044953874296258696),(231,1196037),(232,25703407638),(235,846779546028302490),(241,71032767724088454567911571),(242,995399983804268701),(243,61149234340614337813717177792467271684),(249,11879694508),(253,841892324332669875820286836740),(256,1076488969238724799),(261,9408884439712907468966),(269,210015244574767),(275,1058466322647072955),(300,1121523864993988761),(304,1148536114761744543),(305,21475344401),(310,130307900022971),(312,6912925769),(317,12618626915188338131050),(318,1671365),(320,188022327418947),(325,12027664488512367419458),(326,1148549312122773662),(331,117661570236615),(332,126457663258823),(333,126458200178887),(335,1153061708111470767),(336,1477307135977652241),(338,15704965229),(340,136355146842180),(347,1153061708111732943),(351,15906726044),(355,119860459299015),(359,9408767324130953846958),(362,1712331),(363,210022425870463),(369,140752253984965),(375,1720568580225490976),(378,9187514478338759835815),(379,113261375897751),(390,65289410679062857648423062),(392,855785096552505513),(396,14027440332),(397,14966989000),(398,14027423944),(407,1144024266716463196),(412,14832853164),(413,846849518089026347398855147542),(416,1148544913472209071),(429,9150562459340311437449),(430,15168397527),(434,118761685926034),(435,1071986469458731210),(436,67103463608383188885553298),(438,128653061865505),(439,8154447284909244899501),(441,130857387704466),(463,139652943790294),(465,139652943757487),(471,486439342659993632),(475,15705358546),(476,12483624997),(480,23891640325),(485,24025817095),(498,128657693196491),(504,1053959971824058454),(508,199018987479114),(514,999920078253678739),(515,13577857607019355504748),(516,4899282964),(524,71335294344902343942168731),(529,23891632205),(530,8781695141208057634991),(534,1540357530760839354),(546,210015244607591),(547,927837192025522216),(550,139652943757458),(557,8191349784655307579546),(561,227057674674255),(572,9187514495933093601479),(582,1153058407294771353),(592,6490571638195020065915256388501508),(596,12544200339223847501830),(605,213859440836612),(606,990912328639176863),(607,968378385771577491),(608,216058464092164),(609,218257487347716),(610,220456510603268),(611,222655533858820),(612,14610163604140780027908),(613,753737),(614,105015844110507),(615,14351918195407746891782),(616,1148520721598955670),(617,3547457),(618,113262181335198),(621,193141617527008043445176549380),(622,14315015698961427202052),(623,14499483139698522718212),(624,3137883),(625,14942204997467551956996),(626,24696963117),(627,140753327759565),(628,1121523865061089433),(629,14610172612439680614406),(630,23575750718061234689802246),(631,3416411),(633,3252503),(634,25994783138088236208930820),(637,3449113),(639,69825901084710),(640,3186987),(641,8191340772507713486999),(642,206724830806106),(644,10441334570166161858626),(645,188180790241797013934067286020),(646,9150553435095270621276),(649,3449129),(650,3481897),(652,3547433),(653,1196049),(657,3416373),(658,3449141),(660,3547445),(662,1523858),(666,3023169),(667,215509111078921),(668,11275485224),(669,581899224159214536245994938515),(670,3187015),(673,77077212341207866380173498),(674,6174572580),(675,986391685037899923),(676,3481929),(677,3514697),(678,633902377769227309829093777594),(679,3187019),(681,927837191354384408),(684,1071985919098437788),(685,1144024267790205020),(687,75264155603631956639121576),(688,77380661222659848177696918),(689,968378385771602073),(691,7181402185),(693,23019380846),(694,13422968904),(695,15704670314),(696,17046847614),(700,3023201),(701,3514721),(702,1117005968963780728),(703,24482555826290342481674244),(705,8121049124),(706,3449189),(707,1076469725167837367),(710,197369720045648),(712,8781695141206715383966),(713,1148518521434792083),(716,3416427),(718,1491090),(719,188022327386179),(722,1071985919434211494),(723,130307832791211),(724,131404995747998),(727,8080637790615867154584),(728,69826236997680),(732,1071985919098699949),(733,13691756731),(734,1121523314298650777),(735,15906717853),(736,1040435979876753577),(742,2883661),(743,23690182676),(744,1261136548725604374),(745,1153061707843092655),(746,753693),(747,968378385838825619),(749,175926021529625),(751,113261912899742),(753,28253388836),(755,69293757475227655877804560064685588484),(757,66527836340265),(759,1035929081647267990),(761,1153058409375260841),(763,1153051261811777723),(765,6107562057),(767,129205368479917),(769,7382859849),(770,990912328102273171),(771,136901614297225),(772,8670969634171383144620),(773,128658296758419),(775,8120729636),(777,1630362445917511754),(779,1040432681274646678),(781,131407075934375),(783,24482445145825900224364548),(785,8560293671679284551816),(787,9445881512851785859255),(789,2785357),(791,17181671533),(793,1153058409375260825),(795,981897980142665818),(797,1148544910922014895),(799,8560118008201522495624),(801,77077839584549566758051999),(803,999917328870719671),(805,1144027566728003710),(807,118210252169382),(809,1153058407294886041),(811,9408807860375689478291),(812,745497),(814,855784546259771542),(816,1040449724174753967),(872,7969961829224420925593),(873,14462598659850004201478),(874,69826169520169),(875,9187519002281500098761),(876,139651399532613),(877,140752252813353),(878,66527366266918),(879,1144042963648503911),(880,8670956106328527184019),(881,8120885318),(882,175925887369241),(883,14315164335341316472836),(884,22972025741069461821112324),(885,196819762864166),(886,7382851625),(887,1116997173474820262),(888,1148538315932745874),(889,8560226110537645736072),(890,15772475602),(891,56631023558729),(892,3481957),(893,74962182506727572952645798),(894,3481959),(895,1819523522918465566),(896,17181548747),(897,22971214066318568870453252),(898,199018987479082),(899,9187383865151929393302),(900,23891353636),(901,3383655),(902,70730351792736862400454843),(903,1148548761561784510),(904,25704325207),(905,175925887311897),(906,129757137699003),(907,1603410124566347844),(908,3383679),(909,25301082174),(910,576946859539163205082763395219),(911,3416405),(912,136355146072132),(913,1053934678895722564),(914,3514709),(915,3137657),(916,7969912284680583004296),(917,8120926276),(918,2785285),(919,1058466323385409690),(920,1261134349702316054),(921,14698569903),(922,25636626511),(923,14698569935),(924,103916332343447),(925,1148538865957069002),(926,1245189),(927,231464245330046),(928,69825901289545),(929,210022157467775),(930,3514649),(931,3416421),(932,8781708649257691111597),(933,2302073),(934,8120926281),(935,3449173),(936,414375150746861588),(937,9445854480257496055977),(938,32987496521733),(939,3137889),(940,69825901330505),(941,8781695141208057897161),(942,1153061707843354831),(943,1153061707843297487),(944,1148521271623344282),(945,196821105041446),(946,196821105041478),(947,2916357),(948,1144042963716554898),(949,8523702345),(950,986392784549527699),(951,75263823593768775060996251),(952,8117553783566612283539),(953,1071985919501590726),(955,139648178307164),(956,2892117),(957,8191340772508049162427),(959,5),(960,1612349146651091017),(961,8707921672961711890605),(962,128658296529007),(963,3383639),(964,3449175),(965,69824827408446),(966,10330505466592283009044),(967,1810629),(968,70126220762173494508462216),(969,1663173),(970,927845989125308574),(971,28790456340),(972,188023401275465),(973,7248314388),(974,1053952275243008106),(975,22817767449),(976,1148547113099706558),(977,14429905047),(978,972895731106496695),(979,8781690634857973596329),(980,23891632201),(981,18790686742),(982,195725284933739),(983,12102100057928928510020),(984,22817570841),(985,11806952127454230577184),(986,1612347497383649353),(987,1269911),(988,579423041849166354041840025751),(989,100616455241791),(990,23891632196),(991,69521204589670402100879510),(992,202317387866160),(993,1121500773102067862),(994,139653681725608),(995,25636626539),(996,1144045712696926382),(997,8121057316),(998,14462598659850205528070),(999,70730351788228314701947027),(1000,71938096881095543866368166),(1001,202317522362409),(1002,3449191),(1003,13577947662515201490992),(1004,23891632169),(1005,1121496923871953046),(1006,7600918848713782444179),(1007,8560226109437798056007),(1008,1144031965579903079),(1009,1044962122310475847),(1010,8781713157805590569165),(1011,23623073865),(1012,69521425950599286816833686),(1013,22817767497),(1014,202317522370601),(1015,27716673558),(1016,210022157435007),(1017,8120885270),(1018,202317387923497),(1019,8121049161),(1020,9187478468235586101401),(1021,66526292525078),(1022,3137895),(1023,10134429783),(1024,23623073817),(1025,1144040763552121000),(1026,753689),(1027,12282175639),(1028,162730472685576),(1029,20669825053),(1030,995399983871516829),(1031,1603340842850975750),(1032,8191327264458147291287),(1033,1153051812507123899),(1034,131407344877727),(1035,229255557242954),(1036,25636626535),(1037,23891640361),(1038,986404329220399256),(1039,1153051812507115707),(1040,196819762864198),(1041,819693067815845894),(1042,126458200129722),(1045,140204444598494),(1046,70730351788226115544768659),(1047,193520221102105),(1049,60480052453446),(1051,28186476617),(1052,1409189),(1053,3481969),(1055,2883601),(1056,202317320757289),(1058,2941271),(1059,180333329301511),(1060,855787295843999891),(1062,22012305478),(1063,66527836299334),(1066,3449161),(1069,22817759257),(1070,121510666272957),(1072,128656283091025),(1073,202317522141225),(1074,968378385838825625),(1076,8191327264458147291289),(1078,22817759305),(1079,2695449),(1080,1769965783800217604),(1083,195720318058537),(1084,24696963149),(1087,2883613),(1088,75264192528649149941842056),(1089,2454364694592251014790606676344836),(1090,56493771962711792333906370367485689860),(1091,19864559633),(1092,8523364151435908554902),(1093,8523364151435908800665),(1098,25234964487),(1099,2892057),(1100,22013345799),(1101,23622918173),(1102,15168397459),(1103,22817767453),(1104,2785309),(1107,22952468567),(1108,7969822189045649948808),(1109,900767758927708167),(1111,109962437730344),(1112,202317522116677),(1116,23891386409),(1117,22951944199),(1118,24696963089),(1119,8523702340),(1120,210022426263679),(1122,130304812990620),(1123,180333329285137),(1124,9187518980837935972488),(1126,1148544913002586302),(1127,1148521271623344298),(1128,28253716516),(1129,3023205),(1130,196270208417833),(1132,66527836340304),(1133,104466155413658),(1134,995398884292640925),(1136,463918595072901142),(1137,23891640365),(1140,2545848855949759004676),(1141,1121515067961442473),(1142,9187528014428490023111),(1143,1153061708111863998),(1144,25703448649),(1146,162730472685604),(1147,1153058408234295449),(1149,12175256455500821782597),(1156,175926021586989),(1157,21475344413),(1158,8191322758109136625814),(1159,115465181766875636000587867),(1160,213310087798793),(1163,5838675990),(1165,1121523315305283753),(1167,1148547110146531482),(1170,1058450378587496602),(1172,8781695141206178521257),(1173,202317522083881),(1175,175925887361063),(1183,1148548761762881719),(1184,12819243180),(1185,1148547112294277310)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108574,get4 s2108574 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108574 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122a05fc8050ccd 0x6e61a981b5842a 0xdfa0f5c3550915 0x64095812f0fd2) (w 0x1c0a00cc31f069e 0x1192153c7f503da 0x114400c42d3883a 0x12bc2a684b3056e)) (q (w 0xc043c780d88033 0xd6417d82b11056 0x18cc24280190402 0x16a402484870c0e) (w 0x12cc415868904a2 0x12dc3448627096e 0x1a840ce86988033 0xade1c080be81b3))) (q (q (w 0x84c24583551049 0x1a2402482b70ff2 0xd3c4088346856f 0xb6e16d842e8a43) (w 0xb6c24d81070475 0x3bc0958206820f 0x182c08380530252 0x8442d7837906ee)) (q (w 0x6415b87c50d12 0x1c41a7829885b7 0x4a40778347069a 0xddc305810700a6) (w 0xadc16d831f06f2 0xd1c23c834c81df 0x122c1aa804c820f 0x3bc34482130092)))) (q (q (q (w 0x67435541298d3e 0x8543e242b78d8a 0x124077812904b2 0x8540f540ef8032) (w 0x7ae00c86a48253 0x3fc25281c91109 0x1bf438c804f0ec6 0x13f427b871f0a46)) (q (w 0xac401680c909f2 0xa241bb82d50f26 0x20cc1c0838904fe 0x199c0a0809b100a) (w 0x179432286190d36 0x10ec3f082110b5e 0x6402486890d3e 0x4a440141c983d6))) (q (q (w 0x209400c80490392 0x6f4208835c8033 0xde419c8493091e 0x85c04c817b02ee) (w 0x1e4c4408607019a 0x122c242850305aa 0x26618f834f068e 0xde424d8739020d)) (q (w 0x1d4420e838106ee 0x50404d82770c06 0x199c34c843b062a 0x3041a981eb0d3e) (w 0x3bc00c831f0132 0x107c40740198092 0x1b4a04cc65b0c62 0x24bc1e440c1887a))))) (q (q (q (q (w 0x4ec1d640ef887e 0xbe0dd802e820f 0x1b7a0bbc2cd11f5 0xe4c2a1417b8786) (w 0x6f61c183aa8377 0x1c0a0e4c3890ba9 0x9439441eb8016 0xa9e00582a6842f)) (q (w 0x179a009c72d0025 0x93c330400d801a 0x7ae03d81ea85b7 0x238a1a3c0190d45) (w 0x21c444f44118852 0x10be315841109be 0x122223cc3ed0be5 0x13f6108847906b2))) (q (q (w 0x6722a1c0050ad9 0x49c383454d8866 0xfb431183a70262 0x1ac2093c355006e) (w 0x14d437245af84e2 0xa7c33c81ef080e 0x1a2420e823109fa 0x12dc26a84950932)) (q (w 0x20141c083970732 0x4c410344078cce 0x20410344fd8266 0x135412a82ff06fa) (w 0xe8c108881d09fa 0xe0420386891006 0x2c212ac667100a 0x194c14f842d108a)))) (q (q (q (w 0xe6425b84d50d12 0x49c40140b1872e 0xd1c12a80b1009a 0x13fa026c6a30d3e) (w 0x832058c23d02aa 0x1372093c20705ea 0x86c07f84cf09ca 0x15dc2d185c50b9a)) (q (w 0x6d212ac8330512 0x247a0dac35507da 0x187a144c06b01da 0x62c1fe42f58392) (w 0xa1c28f85550576 0xbfe41984e3008a 0x208a1a3c5f70929 0x18f4407440788f2))) (q (q (w 0x203a203c81b080e 0x9dc1de84070c92 0x228425b83bb1176 0x101e2c2874f0f12) (w 0x11940f681e905e9 0x1834216c43308ce 0x1396396879f0ce2 0x13f621982f508c9)) (q (w 0x1d9c20888010ce2 0x1c2c37c81c30796 0x41c27285570aba 0x187421686ac8387) (w 0x41c0e1848d0bd2 0x29c3f7442d8dee 0xec406482f509ee 0x1d5426f84d9006a)))))) (q (q (q (q (q (w 0x1f4332809b0282 0x7c01088e0806b 0x7a401a407d8046 0x11e4246817503da) (w 0xbfa01ac169053a 0x119c23281ed061e 0xe1c32486ad0866 0x7a423340a78712)) (q (w 0x17a435680a70866 0xe2424c8231006a 0x12dc2168381070e 0x13f4341403580fa) (w 0x7b40f481ef0bba 0x10cc34140a782ea 0x79a17ac7f508ca 0x29c11982350bc2))) (q (q (w 0x1f408381c30ca6 0xaec0e083fc814f 0x11427185550a3e 0x20cc2ee81ed050e) (w 0x59c21986ed08ce 0xe041c484990462 0xc3c189807f0752 0x10cc376416785ea)) (q (w 0x59c053867b0d5a 0xd625b8271006a 0x29e25b84790d21 0x12c42a582490f5d) (w 0x9dc3d484310b12 0x12dc05386ab033a 0x36c1c08106814f 0x8c411982350932)))) (q (q (q (w 0x5d421c84370626 0x1a040f786ed0fea 0x168c01a86c5014e 0x101c29985770b36) (w 0x14940fd4035896e 0x1a32053c74f09f6 0x5fc35383f108f2 0xd435a86b70a9a)) (q (w 0x207c20e835f096e 0x11c402684b7068e 0xc542c687b4806b 0x235440d41678866) (w 0x197c05386748383 0x79e05386648387 0x79c41f85791179 0x5a41e481550fb6))) (q (q (w 0xcd421d80a50faa 0x1e243b381b50386 0x70e14e81690b0a 0x76c01482470ee1) (w 0x79e10887db040e 0xe0448b80a50d2e 0x10ba17ac6750eee 0x176217fc7470e3e)) (q (w 0x20fc12a816d122e 0x6d417a843b0392 0x11c402681c30aee 0x21320e1c07d006a) (w 0x1f6c3454285850a 0xcd43b180a502aa 0x1e243ea82850d62 0x17a412a42f590aa))))) (q (q (q (q (w 0x10ec0e48271107e 0x70c17a85770b5e 0x14da0e1c07d006a 0x4c21781710136) (w 0x1d3c28985251172 0xbd60a7807d0b0a 0x10a41fec2870dd1 0x1f40e088791066)) (q (w 0x7240f782f50b46 0xccc1e2816a880f 0x16042c587870a32 0x137c3e683b0878b) (w 0x206c45c841108ba 0x101c21f843d078a 0x15dc0a7807d0392 0x197c34381ef05ea))) (q (q (w 0x7bc17a43c58c02 0x198c109820885eb 0x29417a80a70cee 0x1d8c0aa8789066a) (w 0x221c31e42f58faa 0x144c3b382f5080f 0xa741e242f58b0a 0x20fc12a43c58b5e)) (q (w 0x9c417a82558aee 0x1dfc1e2843b0392 0x70e01a807d0386 0xe0405281e70d21) (w 0x6d43378805122e 0x79e238804d0d56 0xa0401884bb09ad 0x21543c487b10546)))) (q (q (q (w 0x11a2018c2770e9e 0x1f0212dc4a504b6 0x110406d81ed0852 0xec409d825b0886) (w 0x15dc2d185c50b9a 0x5a40f383150062 0x1b240e486290bea 0x130413383be8063)) (q (w 0xccc04d803309b2 0x1e2445c801302e2 0x16143a785130a4a 0x187a0f3c1ef029e) (w 0x11a43f6823f0852 0x168c0f780ff094a 0x4ec1d840ff8b8a 0x99e214845d01b6))) (q (q (w 0x137c09d82330f65 0x17d426b84d9099e 0x2212138c6550c52 0xcc04d8017009e) (w 0x1464294817104e2 0x16242c587870e4a 0x110413383bd0b02 0x15dc2e680ff0886)) (q (w 0x18a42fa81e70a66 0x53c36481c90caa 0x178a00bc68103de 0x99a0f3c277029e) (w 0x17343e084430882 0x79c2bb85a301fe 0xc434081ef002e 0x17d431486c90392))))))) (q (q (q (q (q (q (w 0x19aa00bc0350386 0x4a432685ed014e 0xc6353816907da 0x3fe13a880b0dd1) (w 0x19f40a788b9077e 0x161429284110062 0xc6310864d0bda 0x171435a88190d75)) (q (w 0xc600b80350062 0xa0c19383890dd1 0x9dc3a78855109a 0x15dc12d83b08253) (w 0x4a40e1c5c50b46 0xc5430184270852 0x1ad435d843b0062 0x5c2f6864d0c42))) (q (q (w 0x22843744017806a 0x16143a784111172 0x12ca018c833050e 0x5c201ac399049a) (w 0x135c26e80330296 0x52e14383c68253 0xea424d823102f1 0x10742bb85330702)) (q (w 0x65646d819483cf 0x67c17b84d10bbd 0x8ae1b8822a84b7 0x1e0a133c1d10889) (w 0xa4104422b8456 0x18c1044271804e 0x16ec16186048503 0x207c1a342878926)))) (q (q (q (w 0xd3c1f6848485eb 0x120410485de86e3 0x1b4013806b00d2 0x78a1dec3650052) (w 0xa1c397822d0a76 0xbd418f83bd01da 0xef600b831f08de 0x1a2a1e2c7ab0cc9)) (q (w 0x16ea216c6910a9a 0x1a4a217c49b05ce 0x1bb433b442d885a 0x914188443d8d26) (w 0x19540fd866e8623 0x21841d844458bea 0xc7c1db436d86da 0xef61de801709a3))) (q (q (w 0xf961bf83e506f1 0x1e92272c1130145 0x17143ea83c704fe 0x1a7c18f843b093e) (w 0x13ee00b83bd0d4a 0x13ec19f815b0411 0x641ca83910422 0x199a0adc017077a)) (q (w 0xcfe34c86790012 0xfcc19f821304b1 0x56e1de801702b6 0xa212cc21111d5) (w 0x2d410982090172 0x10ec0e08678867f 0x96405c8364872b 0x5c18f815b069e))))) (q (q (q (q (w 0x70c0f383ac89f7 0xf1c2ca87d50af6 0x199c0a081cb04fe 0xe434f843b072a) (w 0xd3c1de8259067e 0xd920f3c01702b6 0x12541c680a30e3a 0x1a7c23f8395083a)) (q (w 0x9641de833f03ce 0x5c18f815b069e 0x56e1de86a509f6 0x2820f3c19f0c7d) (w 0x56c34440a18172 0xfb40dc40b9877a 0xacc16e831882b7 0x1dbc1bf42b3856a))) (q (q (w 0x75c11642b5863e 0x84c140886483af 0xd3c4754281816a 0xac013834c85bb) (w 0x16a418082b4872b 0x12cc01a82490402 0xe4c25b882b05ea 0x5c05c83930032)) (q (w 0x1f6c0318206802f 0x84418840198422 0x2e417b80188173 0xa5c01483e08033) (w 0xf7c18283e08403 0xc0417e83dc856b 0x8061f48200877b 0x13ee1f081a107b9)))) (q (q (q (w 0x1ab2100c4050401 0xdbc23744fd909a 0x5c100836f8672 0x15c43b5856c8403) (w 0xe2c2024535810e 0x8041da8535105a 0x10641bd4201802e 0x89c21582c30936)) (q (w 0x106600b84050ed2 0xe3415f818f0455 0x8ae1c585bb0672 0xac21b7c36f0831) (w 0x1c34015802505aa 0xac220cc40506ee 0xc64416802b004a 0xed420c838b0f1e))) (q (q (w 0xfa4100836f08da 0xb542af4201802e 0xddc38685350056 0x5c1da846d080a) (w 0x14d4015855e8a6f 0xe2c3c78319105a 0x8041b783b50a6e 0x236c19c4201802e)) (q (w 0x80403680ed080a 0xc7c20283948403 0xed4416839486df 0x14ee1c5831f06ba) (w 0xa541a688490729 0xc7c1c585bb0a76 0x80600b820106de 0x14dc29a83e90831)))))) (q (q (q (q (q (w 0x101400b846d076a 0xdbe3e386ac869b 0x14de014802b07c1 0xbd412b847f0411) (w 0x9c3b4802900d2 0x227429b846f0e66 0x10f621a843c8a77 0x5a0efc1df08b1)) (q (w 0x14d229dc2010a76 0x20b4012802b0562 0xd341c5878f0632 0x155600b853b076a) (w 0xd3429a838b1059 0x15541f3853b076a 0x16a41ef434d802e 0x20b21efc4fb00c6))) (q (q (w 0x107c391445b88b6 0x1be41b782770776 0xca42ab855d0e32 0x157c04a855b06df) (w 0xf8c101815f0126 0x19c436a86628aab 0x2b4197836f0136 0xf4c056c47f0412)) (q (w 0x95c2aa83e907ce 0x16ec2a385a7068e 0x1cc0388201047a 0x1e3c16c8381076a) (w 0xbf418082d5080a 0x5c03680ed06fe 0x8061a6853b08da 0xcbe076845b0809)))) (q (q (q (w 0x8ba1a6c4350d59 0xc7c2264195832a 0xdbe44e820108de 0x1aa226c06f0329) (w 0x1f2422dc1d90eda 0x1ac0ea876c8a77 0x14ee29d859107c6 0x14ec03181df07c5)) (q (w 0x1e3c2aa825683bf 0x3b43b881950702 0x1cc17c830700da 0xed4236820103be) (w 0x13f20efc01706de 0x14ee2c288550f5a 0x1b3435888410d0d 0x14ec2d185c505ae))) (q (q (w 0x4440518281042a 0xcf40eb80930916 0xe9c07682930686 0xf64181802b0b22) (w 0x11b410081df04fe 0x44600b836f076a 0x1e720efc2570329 0xd240578697087a)) (q (w 0xce4302870108fa 0xed423685bb046e 0xdbc29a83d107d2 0xe8c0eb801707ce) (w 0x3b41da820103be 0x4441f3836f0a6a 0x1dac33841df802e 0x2b41a342578cd2))))) (q (q (q (q (w 0xce411b85470b4e 0x8f41c083e907a6 0x3b410083a3032a 0x5c1da83e70a6a) (w 0x8041d1877106de 0x4441f3853503be 0x12fa056c01706de 0x77c05683910fba)) (q (w 0x4441f383d30a6a 0x2b600b836f0402 0xd2424580cd0071 0x11b4149834f0396) (w 0x3ac099844c819b 0x8041b783b5015a 0xb7c18c40ad802e 0x15b420c878f0562))) (q (q (w 0x1b41f18431033a 0x21c0158029004a 0x5c29b846d076a 0x446229882a810f) (w 0xd020e5c017015a 0x44400241df8496 0x44600b80ad03be 0x11240cec19d0add)) (q (w 0x72c03a85430862 0x44400b80ad03be 0x72c1e7882a8397 0x72e00b83e7015a) (w 0x177a088c111010e 0x2b4088839700d6 0x92c25b85d28403 0xe5c00b8201000a)))) (q (q (q (w 0x1fd2088c0ad0222 0x80620f87a911a6 0x96a16bc14f0cf5 0x2b4043839700d6) (w 0x18ec23f85d2810f 0x21c0e5839704b6 0x2b40888249002e 0x1db425b8114810f)) (q (w 0x2b40888249010e 0x21c25b8034810f 0xed422c4035815a 0xa4035853707c6) (w 0x6942e040298056 0xf92043c15f0422 0x44612984ad0256 0x174a08ac0050049))) (q (q (w 0x12dc14f41a5849e 0x94e25b84b08397 0xa7e23287ed115d 0x236218cc7b90a05) (w 0xa9c235433d883e 0x57414b83e2854f 0x59c363434788aa 0x107c35786b90d96)) (q (w 0x16fc46241678d96 0x136a1b7c4950932 0xec40c984370276 0x1d3444d833d08d6) (w 0x1aac3628315083e 0x16b43a385f50c52 0xa842da857b1076 0x64e23985b30a92)))))))) (q (q (q (q (q (q (q (w 0xe4635b87810d59 0xf920bbc2f102ed 0x93c32e42fd85fa 0x57401b81808747) (w 0xf3e12684b48303 0x8a217ec2fd06fd 0x12c4248806b01da 0x117420143d18496)) (q (w 0xeac43083d98802 0x16d42bd85ad0b32 0x1854062440388e6 0xe2415281fd0f36) (w 0xa9623985ad0a46 0x29419283350e2d 0x100c15280950126 0x15ec41f85ab0f0e))) (q (q (w 0x11cc2d687470b6a 0xcd43d486a6854b 0x83410780a506da 0x1e1c2bd82a50622) (w 0x16b42d585b50e8e 0xa9c1d842a588e6 0x152c2bd85a10546 0x107c13b85890e8e)) (q (w 0x1abc36583150f52 0xfbc37d82a50cb6 0x6240ea81d70462 0xdd414b806b045e) (w 0x1c5416582e70572 0xe5c39983d10216 0x42e125831b0726 0x1d1c3d482d70b05)))) (q (q (q (w 0x19ca152c4730b5a 0xa9435786850012 0x7541f142a58f3a 0xe4c035876d052e) (w 0x42e085824b072e 0x63619c836b0319 0x1ccc0c6810b076d 0x5dc1dd410b8496)) (q (w 0x153c0c5841f07fe 0x4e443f84dd0a02 0xa841c883c70ece 0x16642a486fd0af6) (w 0x16b42d985b50e8e 0x59c23982b70596 0x6341af84990b76 0x42c21884a708aa))) (q (q (w 0x42e0df83930496 0xfd40be863b0d11 0x7840d8819682cf 0xfd40ae845502ce) (w 0x8ec0f887d082cf 0x15c164837d01c6 0x59c0ae806b0936 0x1ccc22a810b07ea)) (q (w 0x4340ac40e3872e 0x224152410d8286 0xf8c0b08219021a 0x115401e8357052e) (w 0xe4c1cb83470732 0x38c255836e8113 0x1b2a044c10b0112 0x1f2a071c6af0ace))))) (q (q (q (q (w 0x16b438f88990952 0x107c23985b30a92 0x15ec41f83ab10c2 0x38c23987210b6a) (w 0x22604480e38702 0x42c04481c50099 0xae41ec40898726 0x1ac3b686050312)) (q (w 0x1a4a085c5990496 0x11bc08583d30dde 0x63439983eb0756 0x11cc2da857b0b5a) (w 0x160a085c0890496 0x566310810d818a 0xeac1ec83330d6d 0x75415c83e304fe))) (q (q (w 0x1ac3b686050312 0x92c22a818d0216 0x16ac3c385ad0b32 0xe4c23985b50af6) (w 0xf4c37787ac8217 0x1d1c125873308de 0x5861f584730b5a 0x1c5a0acc33302b1)) (q (w 0xf8c13f81590666 0x584035876d03aa 0x16b43a3824b08aa 0xe2423985ab0f0e) (w 0xc9430741598726 0x24a20b0c14f0026 0x9fc0b0868307d6 0x56431686b70666)))) (q (q (q (w 0x1154044810b070e 0x16b4291871f0e8e 0x15ec41f85ab0f0e 0x42e1c984730b6a) (w 0x2940acc20d0d29 0x14640b58155066a 0x7bc2c0858b0f0e 0xffa0b0c7d9029e)) (q (w 0x166c1d8826508c2 0x29c0a085330aee 0xae411881810ce6 0x75c0c481ab02a6) (w 0x1ac076876d0c0a 0x92c14e868507d6 0x58420f865b0bfa 0x63408586cb0d72))) (q (q (w 0x42e04483930496 0x1a6a0a9c3b90b05 0x5741f1827f0666 0x16ac3c3815307d6) (w 0xe4c22a86a108e6 0x42c351810b0112 0x22ec45080c48217 0x16ac3c3871f02a7)) (q (w 0x11cc2d687470f7a 0x14f4145415d8b06 0xcf443f830f09ba 0x57435a817f1042) (w 0x4e421183c104ea 0x16b43a3841f0f7a 0x16d42bd85b30dfa 0x15ec41f813988e6)))))) (q (q (q (q (q (w 0xff20aec4730b6a 0xccc0b0c4110c56 0x1adc36281679142 0x1d1c0ae85f90c5a) (w 0x16ac3c385ad0e3e 0x11cc2da857b107e 0x1a6c3c3815282bb 0x1d1c2d585830f7a)) (q (w 0x20fc23985ad0e3e 0x1a8423985b50af6 0x5de14e815c82a7 0x2261c9810b0112) (w 0x56204cc7470131 0xcd437580a502aa 0x72404c85650b1e 0x1b1c1c986b90133))) (q (q (w 0x224365804d0496 0x142a044c3930216 0x1bac3f6846703da 0x21fc211841f0866) (w 0x1d1c0c9827b0ece 0x16cc37e883b0b5a 0x15ec41f85ab0f0e 0x802085c4730b6a)) (q (w 0x6943444159862a 0x22400b8035096e 0x1a8c371869a8113 0xed4399846e82fb) (w 0x18ac374417f8112 0x21fc0b041818822 0x186434f869b02fa 0x16b438f87470bca)))) (q (q (q (w 0x11cc2da857b107e 0xe4c0bf8289009a 0x23b408141618112 0xe5c1c981db07be) (w 0x5f600b83b50732 0x5c0be84b711dd 0xac2044c08902c2 0x96c26a416187d6)) (q (w 0x2241cc839702fb 0x93c0ef86888113 0x1bca0bfc0890682 0x5dc085418d85aa) (w 0xa240bf8331037e 0x26604c86c68217 0xa24125810b0d96 0xcc40ae410b82fe))) (q (q (w 0x16cc2a4869f050a 0xcc4085804d08e6 0x384344417782fe 0x2240bb817f88a2) (w 0x2d4398410b8216 0x1d14348820d014a 0x1c3c23b81a10b6a 0x42c03780730d6a)) (q (w 0x5de04481df0496 0x16b43a387a90271 0xa2432686b708ee 0x4e6044810b03be) (w 0xf1c13f80bd0859 0xc7c19781df00de 0x10c403980890512 0x1bf409c824b0e1e))))) (q (q (q (q (w 0x4e60bb84770b66 0x22409c845b127d 0x42c34d41398496 0x1ea434c41778272) (w 0x11dc2d687470327 0x11cc2d9854909fa 0xc64025827f0526 0xc7c09c80730112)) (q (w 0x1f3c05e419782ee 0x64c410827f0096 0xc7c03780730d3e 0x16cc37e85ad0e8e) (w 0x4e40bb81970112 0x2f609c86a108e6 0xae421888170b59 0x3840d084bf06d2))) (q (q (w 0x5dc18f80bd049e 0x1cc03780890272 0x29405a85d08327 0x10c41e3827f0096) (w 0x1bf43a286c501c2 0x11cc2d985b50326 0x2240bb80bd032e 0x3864268698817b)) (q (w 0xb540c6835b0559 0x5fc05e41778f26 0x1aa05ec0890272 0xa2418f8073065e) (w 0x2f4044810b0d72 0x4e605780268217 0x2f605e810b0d45 0x2f400b84551055)))) (q (q (q (w 0x6742a140bd8112 0x5fe13b86ae8217 0x42c07580e306f1 0x10c4044832f017a) (w 0x38e04484b508a6 0x9bc223830b02c1 0x107c0d385eb11b2 0x15f414681150ade)) (q (w 0xf920b0c4530862 0xcbc05e816101d6 0x38c04484b508a6 0x64e075844c81c7) (w 0xc8c21880bd0216 0x22425a845301c6 0x2f40c98160832f 0x38c1918089096a))) (q (q (w 0x1fdc2b740e3832e 0x1b42be824d0a86 0x4320c9c24d01da 0x9dc356864901f2) (w 0x1c7c2a484d31132 0x11cc2d685b30b6e 0xde41c0872102fe 0x224071823d0326)) (q (w 0xc8c1b9410d817a 0x42a086c10d08da 0x4342188453000a 0x436071824d017a) (w 0xa4423681770ef5 0x2241f585910106 0x1f642b74177817a 0x5fe1268005088e))))))) (q (q (q (q (q (q (w 0x8b415c81890801 0x1014076849306fe 0x12bc20f806d0646 0x1a4c23985ad0b32) (w 0x11cc2d6874702fe 0x9340868177017a 0x3b634a808901c6 0x3b4229800502c1)) (q (w 0x38c12680bd021a 0x96c075819481c7 0x38c49f824908a6 0x1882071c089017a) (w 0x3b6011801f0ff6 0x107c19e857f08cd 0x5860718688821b 0x1142a081ad0665))) (q (q (w 0x3e43d482750346 0x1a8415485830c56 0x1c7c3a385e50d36 0x98c2d587870b5a) (w 0x8f423b85b709a6 0xf0c1748453096a 0x136a022c0e30112 0xcf4233830f1142)) (q (w 0x1914350841f0846 0x188207cc5e50c32 0x5de011801f066e 0x94425a843101f1) (w 0x20ec02284d50232 0x16b42d987470e3e 0x38c04480bd08ee 0x11607186a302c2)))) (q (q (q (w 0x16b43a387a902b9 0x119a071c04508ee 0x1a4a07cc1ed0842 0x1cea0aec69501c6) (w 0x16d42bd81070702 0x3e4086416188ee 0x16cc41d86290bea 0x11dc2d6871f1142)) (q (w 0xc0421886c502c2 0x2f4044893f08ae 0x17e43a38180821b 0x16b438f88a10c5a) (w 0x20ec45e80e308e6 0x11cc2d986fd0296 0x22449f810d0862 0xfc2071c04502ba))) (q (q (w 0x2943d5866b041e 0xf240aa8047041a 0x16cc2da86fd0e8a 0x10c407186b508ee) (w 0x114044893f0492 0x1282071c15302ba 0x115c49f40fb81f6 0x1b2c04c86b8821b)) (q (w 0x574022804d0492 0x78c115404581c6 0xbd40348405050e 0x123c0c78416809b) (w 0x177a04cc73b0c12 0x1cdc04c40e3817a 0x12bc0718099858a 0x38e04483cf008a))))) (q (q (q (q (w 0xc8c30482870dc1 0x2f425985df00d2 0x9342ef41538112 0x38c22780bd02a6) (w 0x3ac1bd40e3808a 0x89c12d83390586 0x3ae12489430bfe 0x2662278099095d)) (q (w 0x2f404480eb01c5 0x93402640e3808a 0x1a22026c0990afa 0x94403a40eb81c6) (w 0x1d63d08449076a 0x11b420d85b90999 0xa142a1415386d2 0x15240a98115031a))) (q (q (w 0x1404284730b66 0x12425a82510536 0x12604480bd00ea 0x3a20a9c89d00d1) (w 0x2140a9846d081a 0x1d604480bd00ea 0x1a2074c0bd0f29 0x10c41e481550b26)) (q (w 0x38c024807501d2 0x3ac23985b30dfa 0x3ac05e82cf008a 0x38c34d404981c6) (w 0x152407040498092 0x106a03ac4730b66 0x12d41da8749099a 0x113c04480e3058a)))) (q (q (q (w 0x1a7a022c0450092 0x1d1c076864502ce 0x1c7c39685ab0f0e 0x11434d84730b5a) (w 0x11607186a301c6 0xc7c044832f0729 0x151c1ca4049808a 0xc7c304818f046e)) (q (w 0x38e002839481c3 0xc64025829301b1 0x115c2188049063e 0x2f4022870f0112) (w 0x4ac17e804a8093 0x38c024831f025e 0x22402280bd063e 0x9fc14980748093))) (q (q (w 0x38c3d0812f0096 0x11402480e1063e 0x1a7a06cc089017a 0x2cc48640e9909e) (w 0x11407086888167 0x12a075c0490112 0x38c07580bb0532 0x2f402280d9063e)) (q (w 0xf3422240ed8112 0x83410e815502d2 0x3b414e80b3040e 0x1c7c29186fd0e8a) (w 0x11cc2d685b30b6a 0x3ac05d804b04fe 0x36405e831f01c6 0x11438784310112)))))) (q (q (q (q (q (w 0xeac23080fa8177 0x1a7c074843f0796 0x134c2bd85b30dfa 0x11d42da873d0b6e) (w 0x66413f8381047a 0xa6405984bd0672 0x12407080d90096 0x2f407180bb025e)) (q (w 0x1260228089063e 0xa5402580af00d9 0x16d43a283c4815f 0x12c05280af08ea) (w 0x2be0228049052a 0xa5405786570de1 0x2be0248045017a 0x2be05784d10089))) (q (q (w 0x6ec13f828f00e9 0x22405782c50132 0x1a02024c049008a 0x1a5203ac6ab1256) (w 0x190c13040998092 0x24fc2be810d015f 0x12c1c0850c8167 0x2cc180830506ee)) (q (w 0x26449f831f009a 0x12402280bd0112 0x1a22022c0490d46 0x5c415828d04a2) (w 0xd404484b70966 0x11b41b44049808a 0x42c1f3818d07c2 0x2f4002819f022a)))) (q (q (q (w 0x10c425b875d006a 0x5c044882b0892 0x442024c049008a 0x11243ae8035017a) (w 0x12412880171056 0x22402284b70966 0x1141918068808b 0x92425940458092)) (q (w 0x12e28f818a8093 0x1dda026c8970761 0x2b435240898706 0x22604486c28133) (w 0xeca059c099042a 0x15242ba82a303d6 0xe3a05dc55d0e3e 0x1141d340bd85ca))) (q (q (w 0x13b419a40d98742 0x38e09880d881c3 0x18fa074c383064d 0x57c30b83e9019e) (w 0xfa404340eb9236 0x121a076c3b5010f 0x8d426e40fb87d2 0x42e29181fd0976)) (q (w 0xf0c00b80e90d85 0x232434b410d8e9e 0xb40a4814f0d0e 0x43415186c90e12) (w 0x1b642c28855062a 0x109c373402d853a 0xb6016873e821b 0x19aa028c0510191))))) (q (q (q (q (w 0x206434b41119002 0x3dc13241158d22 0x3424f40f7827e 0x4ae2df80bc801b) (w 0x1a6405686590d51 0x4c427d412f8cd2 0x12dc09741498686 0x14c0c7855882a7)) (q (w 0xd9418f83a482bb 0x1401582f70696 0x59e402855282c3 0x140b0825b0a59) (w 0x504026878c82c3 0x150c18a8211088e 0xd4c2a9809b069e 0x136002827102c2))) (q (q (w 0x5862bb874f10b5 0x136002804d0b39 0x127c2e3883b1255 0x5f432580050202) (w 0x79c10885de8203 0x94080853907d2 0x10c41694101800a 0xe0425b882b092a)) (q (w 0x1e2441d85770756 0x36400387990ad2 0x4040428315009a 0x5fc3a0864a82ff) (w 0x1340038101010a 0x42c04b85528203 0x111c10984dd029e 0x10443ed82090976)))) (q (q (q (w 0x161441d859d10f2 0x127c2e285c30b8e 0x73c00d82f7033e 0x1c0a580050a36) (w 0x127c2e287d5009a 0xf9c01440078c96 0x6c00380848037 0x10ec00281010a86)) (q (w 0x14325801b010a 0x139a003c1010a86 0x9410b82af0856 0x1e3c36d401b8056) (w 0x12cc22b823d0036 0x13406c84b71056 0xfb422383c3000e 0x6e00281010a86))) (q (q (w 0x150c1c1835502cd 0x1c02286370202 0xaca00dc01b000f 0x9400d8007800e) (w 0x4042a180050056 0x2141f380068037 0x9408085430036 0xcd2003c0050056)) (q (w 0x53c0b5401b8ad6 0x1c239857c804b 0x13615f849a8053 0x67c25187bb0b39) (w 0x16ac38c800505ee 0x5f432540058052 0x6dc0f94005800a 0x2161c184ca8053))))))))) (q (q (q (q (q (q (q (q (w 0x12ca04bc8190d69 0x3ce07984b1060e 0x1a5a080c2510009 0x734251414b893e) (w 0x7442514167893e 0x19f400486a682fb 0x1ac002417f8cd6 0x1a3a034c06900da)) (q (w 0x6c335406b8706 0x10d4338406d8cea 0x5241a241818cea 0x175c03441498692) (w 0x63e1ce8004831b 0x64e3af84b30ba6 0x64c126824b0009 0x201433641938ebe))) (q (q (w 0x20142658668832f 0x71c3c380e08333 0x8cc0d4858108ce 0x16142d184110852) (w 0x9d406286e90822 0x41c18984db064e 0x1f5a0cec1bd061e 0x81c21f821b0492)) (q (w 0xcd420880a50c3e 0x1c643c386f91076 0x136c0ce85570aba 0x41c0de8313061e) (w 0x1ac20cec1c9100a 0x29400682070492 0xca4193833504ea 0x15cc3a787890e32)))) (q (q (q (w 0x8440ce85770aea 0x17a4354868b0d4e 0xe0426586490c3a 0x214355419d806a) (w 0x67601a819d0d7a 0x11e40cfc8050cc9 0x8541ac41a1891a 0x6741f480fb090a)) (q (w 0x4ba0cec3810342 0xe040cc412f8996 0x6660ce88f706e2 0x14220cec8050cd5) (w 0x41c1d580df05d6 0x167c1b183610b9a 0x1e24277857b064e 0x17142e185c90e9e))) (q (q (w 0xb6416341a18392 0xed4218841307ba 0x68408a814b07d2 0xe04347868d0d26) (w 0xd40cc84b7091e 0x15d4277890e8297 0x1aac36487e70342 0x20620d1c6bd0d6a)) (q (w 0x68637b86b10342 0x6860d086f70d51 0x1a9c3f38757012d 0x25e0d181a10d76) (w 0x25c075c21501d5 0xe040a580b9036a 0xd40cc84b70926 0x1f6c0588206812f))))) (q (q (q (q (w 0x1bdc3588267014a 0x1f9c3ab87c68163 0x2c435586c90297 0x1a9c47888c08163) (w 0x2c40d0c3f70d76 0xe0405c81b501d6 0x25c10a8199096e 0x1a2c37b86908163)) (q (w 0x12dc1c081b50342 0x3ae05880970332 0xe0434b814b0d15 0x3ac2de8199096e) (w 0x25e10a80970162 0x8442e0843b0cdd 0x128c11e8805033e 0x167c08e40b1893e))) (q (q (w 0x2284075c32706c6 0x1d3c3c484ef0e5a 0x67405885c50b86 0xe0404b8777032e) (w 0x25e01a8199096e 0x1d94178826b09e9 0x1f9c30e85e90d56 0x17242bd85c50faa)) (q (w 0x2c62e184ef06c2 0x63208ec4cb0d55 0x2c425187f1047a 0x1d6435e40b18662) (w 0x20da058c0b10d52 0x2c4016c6b1005a 0x56c1a9891b006a 0x66425b8381042a)))) (q (q (q (w 0x9640cf40b1812e 0x15d43f38153069e 0x9640d7414b8e3e 0x12dc0a5812f069e) (w 0xe040cc80970162 0x16c40cd8704812f 0x14742a882bd083e 0x16641b082f10986)) (q (w 0xf2c24f85c309de 0x443ea843b0eca 0x1b0a058c27504f2 0x1ddc04cc3830132) (w 0xaca0a5c5bd025f 0x1c1c18680710536 0x1c61aa803707da 0x52c00b81b50111))) (q (q (w 0xe0c36140898166 0x52e12289248167 0x42a0a9c32100d1 0xefc02782d104ea) (w 0x53c3a385231036 0x7f411a88e88217 0x4c4002404f809e 0xfa40dc41318606)) (q (w 0x63618380d882b7 0x66e24a885d092d 0x1f1a0cfc4e106c5 0x2f424b41a183a2) (w 0xc1c0a440bd8932 0xd3c1f382930dae 0x9e05b80268293 0x1a205bc8050cdd)))))) (q (q (q (q (q (w 0x15c0cd40938126 0x12dc0c94057892e 0x19bc42d86bc8327 0xdc425b80888347) (w 0x6a63bc882e834b 0x61431f81d30c9d 0x6e410882dd0076 0x68c1c181a88357)) (q (w 0x6a633786bd0d56 0x15e1b7812b00ad 0x4ae22784510009 0x20ba043c46d010d) (w 0x234078416182c2 0x764467822f0472 0xc1c40a84570ac2 0x23612480490962))) (q (q (w 0x1f12078c21501f5 0x1a2207dc045015a 0x246a0d6c045015a 0x227403441af8422) (w 0x1a9c3b586b68363 0x35c07187ce836f 0x1a42e086170356 0x1a24108815f010e)) (q (w 0x11405680fb07d2 0x6cc41c4087802e 0xb7401d88c90f22 0x1d6a056c3e90422) (w 0x35e06681530292 0x4cc1ef40e387ce 0x21a4099828081f7 0x5261a986d1052a)))) (q (q (q (w 0x1b440a485d70055 0xae0a9821306a6 0x2820a4c1391111 0x28605a8213007a) (w 0x6ae002844b0105 0x19a2089c11301a5 0xe0c08341bb8fce 0x23e0478068820f)) (q (w 0x1a2045c08b00d1 0x39c03440918122 0x39e224836680d3 0x2320e2c1530a41) (w 0xac050408d808a 0x14602883288143 0xefc474809d009d 0x149420881b50772))) (q (q (w 0x179432286190b0a 0x12dc3298688838f 0x1d0c0e385c4839b 0x1a620e3c1cd0d4a) (w 0x5c34e81b5010a 0x7340508688839b 0x73e1c186f6839b 0x73c34d83530399)) (q (w 0x1a6400b869d0d3e 0xe0c0b08666839b 0x5c34e8699039a 0xe0c0e380be82c3) (w 0x2fe0b080170d3a 0x17143a780b1064d 0x2820b0c3831032 0xed40d840a186a6))))) (q (q (q (q (w 0xe0c34e80bf010e 0x71e34c84cb0363 0x16f20d8c1b11009 0x6c433341cd8426) (w 0x2fc34481c7039a 0x54c09c8348817f 0x14604d80508273 0x19b20c7c39b031d)) (q (w 0x10fc06041b18136 0x1d6c23681488183 0x1ff43b1414987ce 0xfac3c841c79032) (w 0x1aac21986ac83a3 0x5ee0bd86c883a7 0xfa40ebc1590d0d 0x1b340bd83e70d62))) (q (q (w 0x12dc043805683b3 0x10c4129824900af 0x1afc0e786b683b7 0x76c0ec41e18866) (w 0x1a4c0ac867683b3 0x76434581d907d2 0x10cc349415987ce 0x7640ac869103b2)) (q (w 0x76643085fa82b3 0x21c21a86bf0d5a 0x5660ac878507ce 0x6020f1c4350d7d) (w 0x21c0f1849d0cb2 0x7340ec834c8303 0x10d43c281810d26 0x1a420c0c08703c6)))) (q (q (q (w 0x5ec25b80bf011a 0x7840e941d98302 0x1214022835306aa 0x6040bd8159096e) (w 0x196435f41d383b2 0x19c40c0817b008a 0x5ee0ec843303a6 0x1b340bd8193017d)) (q (w 0x75c35841d38302 0x52410a835300ca 0x5ec0ac84310302 0x354358414983a6) (w 0x3343ad40d5883e 0x35433a40cd834a 0x52406681d301ab 0x10c40ac818102f6))) (q (q (w 0x3340c98056819b 0x354366405782f6 0x122c1a783530302 0x121c25b805702b2) (w 0x20aa02bc15900ae 0x17ec36140cd8606 0x6043588315010e 0x7fc18183e281ab)) (q (w 0x93c0998487000a 0x5264158253096e 0xd620d2c1db01a9 0xc0c1f1816301e2) (w 0x12dc09980d900e6 0x694415806504a6 0x5640bd805701aa 0x3ec12940658862))))))) (q (q (q (q (q (q (w 0x60434b40d59056 0x664171827c81e3 0x58c0b980f30562 0x1cc181820b05f2) (w 0x12dc099848701b2 0x194078882b04a6 0x10c40ac817b00ae 0x8c411e807681e3)) (q (w 0x23d437285db02aa 0x162c05f851909a6 0x1b3402b87d9029e 0x1a1c0e6867503de) (w 0x6040bd80650112 0x10c4078814901e2 0xb202bc17b02b2 0x73434b402d8132))) (q (q (w 0x3fa032c02d025e 0x148c1df88b90822 0x197c30086350e8e 0x12ec4884077829e) (w 0x1e5a027c275009e 0x13c25d85271222 0x7bc0b8854504ea 0xa7432f86010c6a)) (q (w 0x2cc03b8511029e 0x1a1c0168065002e 0x130c1348360809f 0x204c24a40658992) (w 0x2661c480c480ef 0xfe420084390315 0x132428f84c304d2 0x2640d340b389c6)))) (q (q (q (w 0x1254366841d0f96 0x197c31a838100ee 0xbcc03040998d9e 0x624295840107f6) (w 0x37408f822f0486 0x994082823d03d2 0x3c620f813f04be 0x10e4263804b0801)) (q (w 0x2cc4588273059a 0x107c0fc81f501e2 0x166441d84d302a2 0x16b42d985b50b6e) (w 0x18d423a81a70f96 0x1b3c20f865f0c02 0xc9a025c4b90132 0x104403240b391d2))) (q (q (w 0x1d1c38f84ef0c56 0x180431a84750b5a 0xbd439586c30cbe 0x16b438f8329013a) (w 0x1b3404c86cf08e6 0x12e35284b90096 0xeaa032c2f106c1 0x7dc1944099861e)) (q (w 0x3ce0a9888a81e3 0xb602780890059 0x101c28b857b107d 0xe0c028404f82d2) (w 0x48a028c07900f6 0x31a044c07b00fe 0x10cc46c40c78e96 0x196c108864081f7))))) (q (q (q (q (w 0x3fe027863d0112 0x26c463886f0191 0x56c324863904ee 0x196c03c807b05ba) (w 0x1e6027863d0112 0xcd405286170c81 0x19341d885770f12 0x3fc03d807f00f2)) (q (w 0x1faa03cc04f0c7a 0x13c03f83830176 0x1ee13b80410086 0x196c02782dd0c79) (w 0x1ec32440bb8112 0x196c00b86510176 0x194203dc0790112 0x85431c801700a2))) (q (q (w 0x196c027863d00f6 0x6f2028c0790112 0x194403f83830b9e 0x22432d8079002e) (w 0x1e24453807080f7 0x6f40e785770c92 0x1ec04d8639042a 0x1934027863d00fe)) (q (w 0xfc02180db00a2 0x16c02e804100be 0x196c03c80170ca2 0x33406a403f8112) (w 0x1061da844907ba 0x2024308404387d2 0x8401186dc809f 0xb7442340518c62)))) (q (q (q (w 0x202430886150422 0x16542cb854b0a32 0x8c25b86350ec6 0x1f43108021003a) (w 0x504063405b80a2 0x185202ec01d003e 0x1d4c44c405f8422 0x16c03e862100be)) (q (w 0xf2c2ca854b00a2 0xf2c2cb8519009e 0x13a028c021003a 0x21430e404f835e) (w 0x6bc06b405b869e 0x21430e83e70c2a 0x16e028862900b6 0x189404383b506b9))) (q (q (w 0x16e028862900b6 0xa7400f80231155 0x13a011c05b0c42 0x7c3d5860d06aa) (w 0x1443148021003a 0x13dc28780230c3a 0x16c0bb401d8c2a 0x4e200ec01d0f0e)) (q (w 0x225200fc29306a2 0x7c44c4021803a 0x16ac2a4878702ee 0x8402886290b66) (w 0x8402e860c8043 0x137200ec01d0c62 0xfc26f4021807e 0x7401f80608047)))))) (q (q (q (q (q (w 0xfc00e84ce809f 0x7401f84ea80a3 0x17600e84ba80b7 0x131202fc01d0985) (w 0x7430f4061803a 0x7401f888280e3 0x1ee01f80fc80f3 0x1f600e803f0189)) (q (w 0x4e00e803f0025 0x7ea03fc01d0981 0x744074085807e 0xfc26d4087807e) (w 0xfc0184089803a 0xfc0534031803a 0x2ee01f8128814f 0xbfa062c01d04a9))) (q (q (w 0xfc47440c7807e 0xfc07040c9803a 0xfc00640cd803a 0xfc085400d803a) (w 0xfc08640d5803a 0x7401f80c081b7 0xfc00e80b28183 0xfe0288020803b)) (q (w 0x141a059c05d0041 0x224484406180c2 0x15c21a86ca81c3 0x3fe09d808881fb) (w 0xb2080c24f0201 0x416218843b04a6 0x362085c7a30bdd 0x65a039c07300de)))) (q (q (q (w 0x132c35440d98186 0x36606c866d036a 0x153435f8077017d 0x172086c0d90702) (w 0x70c42a884d0506 0xb421d860301b6 0x17c418a810d096e 0x36e06c83890d7a)) (q (w 0x128c10d824100a1 0x17140e18021061e 0xe1c1c480a70822 0x3640b485f10876) (w 0xb435481b50cda 0x1d1429480848043 0x842c4858b0e4a 0x6d433681690be2))) (q (q (w 0x11e434740218d52 0x1aa40108085896e 0xcca010c6bd01b6 0x1c643c384a50fc6) (w 0x1a3c0768020814f 0xb413b88bf0d7e 0x18bc02b860281b7 0xe0406d84b70086)) (q (w 0x1aa2021c02101b2 0x682042c043010a 0x185c35f86b3014a 0x1a3c10880ed05ba) (w 0x10c3548085005a 0x245c35940218042 0xed405340438cda 0x176c36a852f0d7e))))) (q (q (q (q (w 0x4a042c0210cfe 0x14443a3871f0a46 0x8f4106815511ea 0x53c1c380a5010a) (w 0x19b40cb80430362 0x8433f83e7039a 0x312009c02d0d66 0x17c421d81c90062)) (q (w 0x4c35e80210cfe 0x126a009c6b3005a 0x49410f8143021e 0x105440380d3040e) (w 0x234c43b40318426 0x16140e140438fea 0x10740188431077e 0x19b420480950086))) (q (q (w 0xed434e814f0012 0xc5445f86bd0d7e 0x1aa401e82770e82 0x8433f86b30026) (w 0x2843364013805a 0x8433f829d0012 0x84015833e8013 0x48411a80708063)) (q (w 0x1c4c2ed815708d2 0x163c2d084290f56 0x3540e084f90a62 0x1af2021c1ef0876) (w 0x19b40d8804301c6 0x17c400486a90062 0xb401080130cfe 0x15c37640098d1e)))) (q (q (q (w 0x16fc05e40138d7e 0xfcc3194031892e 0x1a3c0cb80438ca6 0x39c24a83810042) (w 0x2425b819b0e02 0x14cc2d1817480e3 0x1c420e814f11a2 0x7bc00484b70462)) (q (w 0x1a3a038c0210cfe 0x2f408480bf0ec2 0x2425b80710932 0x26010867f0026) (w 0x6cc0c240138a0a 0x27405940218306 0x1bc126819480e3 0x2760ea8162810b))) (q (q (w 0xd8a053c35509d1 0x1d3c1c2832901ea 0x2ce2e184ef0b8a 0x316218877300ad) (w 0xc9c19482750019 0x15943c4871f0b8a 0x34e07a80de801b 0x366004885b0375)) (q (w 0x2b206dc00d0669 0x54c32340ad8056 0xb6c0c740df852a 0x39e41d829e81c7) (w 0x44418587df0665 0x17c2a8410d8756 0x2c0078170823f 0x97408d82648017)))))))) (q (q (q (q (q (q (w 0x1a3a007c45f0182 0x30618a81ad0bf6 0x1c208dc1ad00d5 0x9d43a380d50822) (w 0x17426b407184f2 0x1c428881710066 0x15140a781ef04ea 0x1ac06185e1053a)) (q (w 0x85433b814f035a 0x1c6060868a80bb 0x1ac3ac405d80ba 0x30634b8691002e) (w 0x30e02e85bd00e1 0xbb413580f70001 0xd8443c84690852 0x4f41dd876506c6))) (q (q (w 0x13bc41d84d303de 0x19dc2c287d50162 0x17142e185c70b96 0x1ac3458115036a) (w 0x5c060843b0d1e 0x12dc34b80c30d22 0xd5403840178bc2 0x5e02e80170912)) (q (w 0x5c332811b1009 0x13e02786fe802f 0x1edc106405d83d2 0x8ba035c1dd0296) (w 0x53c47a40718f6e 0xcac13a805e8183 0x16cc41d87d280bf 0x10c40af867f08f6)))) (q (q (q (w 0x24fc12487a10d7e 0x832061c0090d82 0x2bc35980c30ffe 0x92449f8453000a) (w 0x1a7400486c103be 0x356124869c8187 0x11dc2d985150181 0x19fc0aa80090d82)) (q (w 0x1edc0ca40f782be 0x1a7410681310206 0x38c03980d501ee 0x4b404240738186) (w 0x30e38d8012810b 0x3c206ac2490d1d 0xe0423a85ad0e3e 0x8c400486c10936))) (q (q (w 0x4ec03d40f1883a 0x17c4359833302f2 0x741d4886281ef 0x10a40bc867f001e) (w 0x1c445083a3018e 0x24fc07b818f0322 0x1c7c2f880ef0d1e 0x16cc37e883b0b5a)) (q (w 0x16d42bd85ab0f0e 0x1a7423a85b709a6 0x1afc07880090d82 0x1ec13086b2801f) (w 0xf241e3868f02aa 0x10c4095811901de 0x1bf435f85f1001e 0x11d42db84d30b66))))) (q (q (q (q (w 0x35407880090d82 0x21a007c6c30d3a 0x15ec2d6874710fe 0x2436084750b6a) (w 0x47c15d400f801e 0x1bf4309882104d6 0x16cc189830f0b32 0x17c423a80fb0b5a)) (q (w 0x3c20f80090d82 0x1af4039868e801f 0x30c007c6c3001e 0x13cc05587aa803b) (w 0x1d140a082ef00b6 0x1c640b785b50af6 0x7411f80130b56 0x302039c331001e))) (q (q (w 0x158c106867f02aa 0x1454039866d016a 0x1a3c11e80130b66 0x26c0544073803a) (w 0x118c02d805f09e6 0x16b438f85f10fe6 0x4c2d5871902de 0x7411f80090d82)) (q (w 0x2600780730d66 0x171a007c0bf0d45 0x12dc046401381ce 0x1bb40da8680803b) (w 0xe0c402866f023a 0x3aa02dc0570d8a 0x1d3c3c484ef0706 0x5b42e285c30166)))) (q (q (q (w 0x240db801b093e 0x2202fc05708e2 0x17c01582570cb2 0xf9c05680d68057) (w 0xc9c137810c80bf 0x17243a787890af6 0x1ce1c1849f0b8a 0x1b203dc0570072)) (q (w 0x185c036c0a50cb2 0xf9c02f807b0422 0x15c004802b039a 0x1ee0b0802c8057) (w 0x21e004805b80b6 0x11c046c02b0059 0x84401a80ed02be 0x12dc03b801c808f))) (q (q (w 0x1e8c3df87a48137 0x13fc08e40ab82a6 0x81c0aa823d0706 0x2b600482110fb6) (w 0x1d6421d801b0d4d 0x241c1811d0706 0x96405580ad014a 0x11c04d8035005a)) (q (w 0x7cc0c340b3812e 0x33c31f82030bfe 0x2e41088359015a 0x1dc059847d005a) (w 0x11c04d8035010e 0xaac21740ad812e 0x5340c383170582 0x2d624d82370b76)))))) (q (q (q (q (w 0x45a061c3830011 0xca41b1809501ba 0x2d415f826d0186 0x17142e1874f09de) (w 0x91c2518019028a 0x2e41088207047a 0x2cc23e8009005a 0x26c01a808700ee)) (q (w 0x2b40da8097008e 0x5f403d86b48033 0x9c003407b805a 0x8f4114826d016a) (w 0x2e4108800900f6 0x21c03b80b308fa 0x25c02380350136 0x6d400c8081014a))) (q (q (w 0x5340c34019815a 0xa40c34027846e 0x9c026849b00a6 0x6416e81b90076) (w 0x21c03b80b308fa 0x2e404b80470136 0xaa00cc0350422 0x12dc01680350dea)) (q (w 0x9e00c84870216 0x26c01680131181 0x232009c0570032 0xd400980298326) (w 0x1bd424080aa8027 0x4e0a9801300ee 0xc405e840b11b9 0x9c009848f005e)))) (q (q (w 0x54c2378035083a 0x83430d84168027 0x28c04982210446 0x125c0cd82390e02) (w 0x2ac08584810f46 0x6405080350dea 0xd4014402782a6 0x15ec1c180d88053)) (q (w 0x23042e285c90e9e 0x24014801d005a 0xa600c80a1006a 0x1bd401383f30025) (w 0x4e00c81530052 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,262466865186226009010262474756),(1,140753260478620),(2,13825851550),(3,136903023509662),(4,1785946),(5,162730942472197),(6,188574767743067),(7,1523832),(9,1121514518138544311),(10,104465886920727),(11,2039990),(12,136901748514985),(13,69826371051542),(14,9408961002557383598263),(15,127008023060633),(16,8560118007651766681736),(17,1769956437951479812),(18,162730942472230),(22,17047691390),(25,145140366901257),(26,16711901371),(28,11275534473),(30,13423149193),(31,23576857594774246886965252),(32,1148554809949618407),(33,9445854488502625173657),(34,2089179),(36,1153061707239088311),(37,17047683198),(39,567496438230401054),(40,213860246470686),(44,13691617436),(45,1144051210255122523),(46,567496438230425630),(47,1121523315238314167),(48,18992349188),(49,113262516822174),(50,1558296054712623175),(51,9150409311109021220904),(52,12550660251),(53,8818602117611753234607),(54,9371909843337727557723),(56,104466155389079),(57,574468863176041569763954901083),(58,13577839576126963171430),(59,140753260740795),(60,36572883942607805353263108),(62,4630814748),(63,26374324228),(65,71939646596776409353797790),(66,1148546562806735007),(68,2878034376010418585604),(69,1728661),(70,9372067514410031857847),(71,1728663),(72,1728667),(73,115459056910484),(76,23623073871),(78,100067035119783),(79,14161215637),(83,1121523864054456473),(84,152834129723415),(87,9408915964910835785887),(88,15532730523847142105157),(91,126454038577244),(93,7870307809692352189634166256762884),(94,140752119627932),(95,2039994),(96,19864559654),(98,1121523866067845231),(100,37936104177668),(101,8707921675162345603239),(102,12617964802468955275288),(104,459408398510252036),(105,155033153003541),(109,572007736318550038),(111,1040453574143369399),(112,792305202000310208326120210436),(113,1148544913539522743),(116,22817759300),(121,1040449724912951449),(124,202317522362413),(126,128651384258671),(127,2878034376010619912196),(128,140201558532279),(130,136901949251687),(131,23623065631),(136,1585384726779887702),(137,66799940656189649328455816),(147,9187514481087538905238),(149,140203773485214),(162,10805821592),(163,10805805208),(169,1761491),(174,1071985919098577069),(176,8523669595),(178,126455515512999),(179,25636626479),(183,25636626463),(190,69824827342870),(191,963880282695598166),(198,131406606549150),(199,140202699579566),(206,117657945473110),(207,210562651480090),(209,1531350331774140518),(212,1035947774485659750),(213,71032952232065437472768158),(221,1585377030198493208),(222,23623065680),(226,1121518367435989175),(227,8523669542),(228,29),(229,1148554809949216943),(230,1121523314298642585),(232,69822882502625414641688712),(242,995399983804268701),(297,140204444598462),(304,1148536114761744543),(310,130307900022971),(345,8560262140983932141704),(346,1044962122311262374),(351,15906726044),(398,14027423944),(413,846849518089026347398855147542),(416,1148544913472209071),(463,139652943790294),(471,486439342659993632),(475,15705358546),(478,1044962122311262411),(480,23891640325),(495,8560329705973794463902),(520,2916397),(530,8781695141208057634991),(613,753737),(626,14832304277),(631,3416411),(649,3449129),(687,75264155603631956639121576),(701,3514721),(706,3449189),(707,1076469725167837367),(722,1071985919434211494),(733,13691756731),(736,1040435979876753577),(759,1035929081647267990),(890,15772475602),(896,17181548747),(904,25704325207),(908,3383679),(911,3416405),(915,3137657),(918,2785285),(922,25636626511),(931,3416421),(935,3449173),(946,196821105041478),(947,2916357),(963,3383639),(964,3449175),(965,69824827408446),(967,1810629),(977,14429905047),(978,972895731106496695),(979,8781690634857973596329),(987,1269911),(993,1121500773102067862),(1002,3449191),(1010,8781713157805590569165),(1011,23623073865),(1026,753689),(1027,12282175639),(1030,995399983871516829),(1053,3481969),(1069,22817759257),(1078,22817759305),(1084,24696963149),(1087,2883613),(1093,8523364151435908800665),(1103,22817767453),(1104,2785309),(1108,7969822189045649948808),(1126,1148544913002586302),(1143,1153061708111863998),(1157,21475344413),(1175,175925887361063),(1183,1148548761762881719),(1184,12819243180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108574 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1e00381cb0749 0x1c0378247024d 0x7143d187a5051e 0xd3c02f803502a6) (w 0x54c1db40078026 0x1e009805f000e 0x1c4102819102c9 0x6440f240138032)) (q (w 0x8340658165057e 0x1d3c0b081a2804f 0x92401684a30b8a 0x11fc03b8027047a) (w 0x11bc04785ef0426 0x9e00c80350012 0x83420b806b02c9 0xe3c11082230e02))) (q (q (w 0x24c08482bf0006 0x4141e3402980ee 0xae3a787d50346 0xac2bb80db0221) (w 0x12c4157802d04fe 0x1c4009840f0906 0xe400383f30012 0xa4052878f0702)) (q (w 0x9c236804309ca 0xd41c782df0032 0x5f40ce402b80ee 0x1c11e8249005a) (w 0x8e4015402f814a 0xa43db802f0452 0x10c03b838109ca 0x9c2368019006a)))) (q (q (q (w 0x5f41c1819c804f 0x4c0528807047a 0x12dc23f802d0bde 0x1c00c8009004e) (w 0xe0408b4013806a 0xc2415c83610122 0x9e02a8239063a 0x9c15f87e500b1)) (q (w 0x51425185c309de 0x18c0ae88a9013e 0xf541eb823d048e 0xe7c0478209040e) (w 0x12dc23f847d005a 0xf401a83b50012 0x1692013c01907ce 0xb422584a30e22))) (q (q (w 0x91412481ff000a 0x104a014c23d048e 0xae2dd826d0e02 0x6a017c80d0179) (w 0xac21883d5002a 0xa4477802d005e 0x641ac817f0912 0x1dc1f383b5006a)) (q (w 0x1c00986f5004e 0xbc1ea802a802b 0xa603b83b5040a 0xac05e810f0225) (w 0x914002844b011e 0x541098029048e 0xf9c01e802700ee 0x6400986f5076a))))) (q (q (q (q (w 0xeba009c035000e 0x19f435381ef062a 0x45c09b878b0706 0x9b424782250116) (w 0x9fc243841d057e 0xf740ff84130836 0xb422582b5077a 0x91412483df0356)) (q (w 0x64004823d048e 0x1c37a83b50026 0x132c3534015806a 0x9fc06240278706) (w 0x1e2438c8333093e 0x1f0a014c5770ae6 0x201419a81bb014a 0xa41c18009001a))) (q (q (w 0xa601a8009004e 0x8a409a8239028d 0x10940418069011e 0xb7c170855e8057) (w 0x120403b802f0b76 0x81c10683db0566 0xac22580190072 0xe7c0168029039a)) (q (w 0xd400380150082 0x1b400986f5076a 0xa40e6802b0862 0x54020802d073e) (w 0x1c00486f5076a 0x11ba00ac013006a 0x834038840f011e 0x9bc3a780e88053)))) (q (q (q (w 0xbec25282b10b8a 0x9242c38005005a 0x594014823d048e 0x10c401a80150012) (w 0x6400980a70072 0xbe122806a8057 0x58403a402b8056 0xb425285c71076)) (q (w 0xd4004823d0492 0xac01480318032 0x64218802f02ca 0x71c0d44029802a) (w 0x81c106821302aa 0x24013801b014a 0x84c21d81a88037 0x64403882070057))) (q (q (w 0xbe00c803502ca 0x6c017802b0409 0x6e01a8253005a 0x5f4052802b0bdd) (w 0x924018802d004e 0xd4004801b047a 0x10ec039401b8032 0x128c2e2874f0346)) (q (w 0x2411e8249005a 0x9e00c8039006a 0xe0c039843b016d 0x9c129802d0072) (w 0x54014801b014e 0x1c00c80090026 0x12dc0244013806a 0x54042818c802b)))))) (q (q (q (q (q (w 0x23425b82490962 0x1e0098007006a 0x24003801d00b5 0x1e00b8013006a) (w 0x2fa009c09d0835 0x4fc07f4007800e 0x5e0228008802b 0x1b1a00cc0070095)) (q (w 0x1c339401b800e 0x9e00386b8803b 0x1a52014c0070d5d 0x1c365402b800e) (w 0xbe00384b8805b 0x1a12018c0070bf9 0x1c0334035800e 0x844a085c0800f))) (q (q (w 0xdc1f5815f03a2 0x4600880c88043 0x22005c00b0175 0xe2c00440378586) (w 0xee07280088073 0x12004c38d0011 0x233425a8341015e 0x107c016400581c6)) (q (w 0x40407180de807b 0x4fc09d803e8083 0x10e0cf849e807f 0x162002c0410009) (w 0x8201bc413006e 0x3f424f4021841e 0xee01d82288083 0xeac04c8313007d)))) (q (q (q (w 0xafc01b403f875a 0x11614985a4806f 0x1e2023c385113d 0x59c0b787351142) (w 0x1263a384110e3e 0x1c642d687470782 0x12e23b80190b56 0x16b420f85f90091)) (q (w 0x12c23b85ab0e32 0x10400c404b8032 0x21fc00840418096 0x20ec2bd83bb01f2) (w 0x17142e385c90b0a 0xb407e803d0082 0x62016c0190096 0x1242d64041893e))) (q (q (w 0x16b43a3876708e6 0x126393801908e6 0x2401c85bb0005 0xb4017800f00ee) (w 0x128c00c40038092 0xdc11c803a8013 0x34066402f82ba 0x361c18027100a)) (q (w 0x7444584cb0051 0xe0c006880502a6 0x8f4120800f005e 0x1104218802b0012) (w 0x10ec00d83b50886 0x2601680490032 0x16940aa80c1000d 0x9c3c5827f0056))))) (q (q (q (q (w 0x4a003c5130036 0xa4c02287a701e6 0xd84014801d0572 0xc1c1886d10b6) (w 0x12400d83b5000e 0x1e3a78019005a 0x54c014888b0039 0xbc006886d10b6)) (q (w 0x8f40158241001e 0x170c3a784ef000e 0x6c1da80090b8a 0x10c421d84410886) (w 0x1e024802d0032 0xc401380d10665 0x17143a7886d0f12 0x262e184ef06c2))) (q (q (w 0x72006c0070081 0x216c0048029003e 0xf0c001838310da 0x342e2874f0092) (w 0x3d413580008013 0xd8443c841100ca 0x13bc41d8765065a 0x16143a787d50162)) (q (w 0x17142e185c70086 0x640018383093e 0x1c018802d07ee 0x602480090036) (w 0x13bc19480d306c5 0xc9c13a80610e3e 0x1c7c1c1872d0e3e 0x16b42da857b020e)))) (q (q (q (w 0xe000801708ee 0x41c04c80a90675 0x143c28b87870af6 0x14019802702e2) (w 0x1fc26c84f10a7e 0xac010803503de 0x74014807d04ea 0x11c42d886d064e)) (q (w 0x5c1c180310e3e 0x8cc01140058786 0xcc028892f09b2 0x53c0b8800b02d6) (w 0xc4c00a8021006a 0x6f41d68029003a 0x41c01887e7100a 0xac0e483830132))) (q (q (w 0x1428885310aea 0x160008003002e 0x10440238011064d 0x5c1c187470e3e) (w 0x9401a40078002 0x834044820f02aa 0x2941898249040e 0xcd40de800f003a)) (q (w 0xc401388050392 0x5c1c18099020e 0x119c095803c8013 0x21e40aa808904c2) (w 0x2e01884310792 0xc4c02780e1007d 0x24fc0c783ab037e 0xc424e800f0016))))))) (q (q (w 0xe0c083801b0132 0x174132400b802e 0x2c09f890b046a 0x168408380990012) (w 0x14c42b285750b1e 0xe0c24e80070a22 0x5c00180050056 0x2)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h25 h26 h28 h32 h41 h42 h44 h47 h48 h50 h52 h56 h58 h59 h61 h64 h81 h90 h97 h114 h122 h123 h125 h126
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u89 := (R u25 Z1216 25)
  have u96 := (R u32 Z1587 32)
  have u106 := (R u42 Z2117 42)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u25 Z2927 25) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u27 := (R u57 (R u26 (R u25 Z1220 25) 26) 57)
  have u29 := (R u57 (R u26 (R u25 Z1223 25) 26) 57)
  have u17 := (R u57 (R u26 (R u25 Z1225 25) 26) 57)
  have u9 := (R u57 (R u26 (R u25 Z1226 25) 26) 57)
  have good : Claims4 f s2108574 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17),Z1354,(R (R Z2725 u49 49) u61 61),Z3937⟩,⟨(R u71 (R u70 Z342 70) 71),Z1748,Z3097,Z4042⟩,⟨(R u6 Z651 6),(R u71 Z2000 71),Z3439,(R u6 Z651 6)⟩,⟨Z1000,Z2329,Z3775,Z1000⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1457,(R u56 Z2757 56),Z3959⟩,⟨(R (R Z472 u90 90) u106 106),(R (R Z1824 u44 44) u52 52),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4085 u29 29)⟩,⟨(R u7 Z703 7),(R u121 Z2106 121),Z3530,(R u7 Z703 7)⟩,⟨(R u6 Z1073 6),(R Z2430 u112 112),Z3827,(R u6 Z1073 6)⟩⟩,⟨⟨(R u6 Z256 6),(R u32 Z1544 32),(R u56 Z2814 56),(R Z3985 u27 27)⟩,⟨Z526,Z1881,Z3320,Z4137⟩,⟨(R u48 (R u32 Z758 32) 48),Z2205,Z3651,(R u48 (R u32 Z758 32) 48)⟩,⟨(R u7 Z1113 7),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3881,(R u7 Z1113 7)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R u32 Z1611 32) u64 64),(R u56 Z2869 56),Z4014⟩,⟨Z610,(R u70 Z1949 70),Z3375,Z610⟩,⟨Z942,(R (R (R Z2297 u41 41) u47 47) u61 61),Z3715,Z942⟩,⟨Z1158,(R Z2644 u123 123),(R Z3909 u27 27),Z1158⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1372 u89 89) u123 123),Z2730,Z3941⟩,⟨(R u65 Z396 65),Z1763,(R (R Z3101 u122 122) u123 123),(R (R Z4063 u27 27) u29 29)⟩,⟨(R u70 Z668 70),Z2005,Z3456,(R u70 Z668 70)⟩,⟨Z1004,(R u48 (R u42 Z2342 42) 48),Z3782,Z1004⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1477 u89 89) u125 125),(R u56 (R u50 Z2766 50) 56),Z3967⟩,⟨(R (R Z495 u9 9) u27 27),Z1839,Z3246,Z4104⟩,⟨(R u71 Z723 71),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3570,(R u71 Z723 71)⟩,⟨Z1079,(R u48 Z2450 48),Z3854,Z1079⟩⟩,⟨⟨(R u70 Z272 70),Z1573,Z2843,Z3991⟩,⟨(R (R Z553 u28 28) u44 44),(R (R Z1901 u69 69) u97 97),Z3327,Z4157⟩,⟨Z845,(R Z2220 u123 123),Z3656,Z845⟩,⟨(R u7 Z1127 7),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3885,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 Z308 71),(R u1 Z1647 1),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4020⟩,⟨Z619,Z1958,Z3384,Z619⟩,⟨Z951,Z2304,Z3721,Z951⟩,⟨(R u56 (R u32 Z1172 32) 56),Z2682,Z3915,(R u56 (R u32 Z1172 32) 56)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1410,Z2745,Z3945⟩,⟨(R u65 Z412 65),Z1778,(R u126 Z3199 126),(R Z4071 u27 27)⟩,⟨(R u70 Z676 70),(R u48 Z2022 48),Z3509,(R u70 Z676 70)⟩,⟨Z1045,Z2419,Z3787,Z1045⟩⟩,⟨⟨Z162,Z1481,Z2806,Z3973⟩,⟨Z506,Z1848,(R (R Z3259 u123 123) u125 125),Z4112⟩,⟨(R u71 Z730 71),Z2170,Z3615,(R u71 Z730 71)⟩,⟨(R u70 Z1093 70),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3861,(R u70 Z1093 70)⟩⟩,⟨⟨(R u70 Z276 70),Z1579,Z2847,Z3997⟩,⟨Z563,(R u6 Z1924 6),Z3337,Z563⟩,⟨(R u50 (R u26 Z863 26) 50),Z2258,Z3665,(R u50 (R u26 Z863 26) 50)⟩,⟨(R u71 Z1142 71),Z2623,Z3898,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z312 71),(R u42 Z1698 42),Z3052,Z4027⟩,⟨(R Z628 u69 69),(R u7 Z1971 7),Z3424,(R Z628 u69 69)⟩,⟨(R (R Z977 u28 28) u52 52),Z2311,Z3756,(R (R Z977 u28 28) u52 52)⟩,⟨Z1190,(R (R Z2695 u114 114) u120 120),Z3921,Z1190⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1423 u90 90) u96 96),(R Z2751 u125 125),(R Z3951 u29 29)⟩,⟨(R u42 Z434 42),(R Z1795 u97 97),(R u126 (R (R Z3207 u122 122) u125 125) 126),(R Z4078 u29 29)⟩,⟨Z686,(R (R Z2061 u112 112) u120 120),Z3515,Z686⟩,⟨Z1057,Z2424,Z3803,Z1057⟩⟩,⟨⟨Z188,(R u126 Z1517 126),(R u56 Z2810 56),Z3979⟩,⟨Z516,Z1852,(R (R (R Z3315 u96 96) u112 112) u120 120),Z4129⟩,⟨(R u48 Z746 48),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3620,(R u48 Z746 48)⟩,⟨(R u70 Z1100 70),(R u50 Z2560 50),Z3866,(R u70 Z1100 70)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 Z1590 32),(R Z2856 u120 120),Z4006⟩,⟨Z578,(R u70 Z1940 70),Z3352,Z578⟩,⟨(R (R Z919 u17 17) u27 27),(R (R Z2271 u106 106) u112 112),Z3708,(R (R Z919 u17 17) u27 27)⟩,⟨(R u71 Z1152 71),Z2632,Z3903,(R u71 Z1152 71)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u50 (R u42 Z1710 42) 50),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4034 u29 29)⟩,⟨(R u6 Z644 6),(R u71 Z1993 71),Z3433,(R u6 Z644 6)⟩,⟨Z992,(R Z2325 u125 125),Z3761,Z992⟩,⟨(R u26 (R u25 Z1277 25) 26),(R (R Z2721 u49 49) u61 61),Z3929,(R u26 (R u25 Z1277 25) 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1365,(R (R Z2726 u49 49) u61 61),Z3938⟩,⟨(R u71 (R u70 Z343 70) 71),Z1749,Z3098,Z4043⟩,⟨(R u6 Z653 6),(R u71 Z2002 71),Z3443,(R u6 Z653 6)⟩,⟨Z1001,(R u48 (R u42 Z2330 42) 48),Z3776,Z1001⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1462,(R u50 Z2759 50),Z3960⟩,⟨(R (R Z473 u90 90) u106 106),(R (R Z1825 u44 44) u52 52),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),(R Z4087 u29 29)⟩,⟨(R u71 Z717 71),(R u121 Z2109 121),Z3564,(R u71 Z717 71)⟩,⟨(R u6 Z1074 6),(R Z2431 u112 112),Z3828,(R u6 Z1074 6)⟩⟩,⟨⟨(R u6 Z257 6),(R (R Z1560 u27 27) u29 29),(R u56 Z2815 56),(R Z3986 u27 27)⟩,⟨Z527,Z1886,Z3321,Z4139⟩,⟨(R (R Z789 u96 96) u112 112),Z2214,Z3652,(R (R Z789 u96 96) u112 112)⟩,⟨(R u7 Z1116 7),Z2594,Z3882,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 Z301 71),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u56 Z2875 56),Z4015⟩,⟨Z613,(R u70 Z1950 70),Z3378,Z613⟩,⟨(R Z945 u81 81),(R (R (R Z2299 u41 41) u47 47) u61 61),Z3716,(R Z945 u81 81)⟩,⟨Z1163,(R Z2645 u123 123),(R Z3910 u27 27),Z1163⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1373 u123 123),Z2733,Z3942⟩,⟨(R u65 Z403 65),Z1768,(R (R Z3102 u122 122) u123 123),(R Z4065 u27 27)⟩,⟨(R u70 Z670 70),Z2011,Z3498,(R u70 Z670 70)⟩,⟨(R (R (R Z1025 u5 5) u17 17) u29 29),(R u126 Z2363 126),Z3783,(R (R (R Z1025 u5 5) u17 17) u29 29)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1478 u125 125),(R u126 Z2787 126),Z3968⟩,⟨(R (R Z500 u9 9) u27 27),Z1840,Z3247,Z4107⟩,⟨(R u71 Z726 71),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3611,(R u71 Z726 71)⟩,⟨(R u70 Z1086 70),(R (R u48 (R (R Z2456 u44 44) u47 47) 48) u64 64),Z3858,(R u70 Z1086 70)⟩⟩,⟨⟨(R u70 Z273 70),Z1575,Z2844,Z3992⟩,⟨Z560,Z1905,Z3331,Z4159⟩,⟨(R u26 Z856 26),(R Z2221 u123 123),Z3658,(R u26 Z856 26)⟩,⟨(R u7 Z1129 7),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3886,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 Z309 71),(R u1 Z1653 1),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4022⟩,⟨Z622,(R u7 Z1962 7),Z3385,Z622⟩,⟨(R (R Z973 u28 28) u52 52),Z2306,Z3722,(R (R Z973 u28 28) u52 52)⟩,⟨(R u32 Z1174 32),Z2683,Z3916,(R u32 Z1174 32)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1411,(R Z2747 u125 125),Z3946⟩,⟨(R Z417 u89 89),Z1780,(R u126 Z3200 126),(R Z4072 u27 27)⟩,⟨(R u70 Z677 70),(R u56 (R u48 Z2025 48) 56),Z3510,(R u70 Z677 70)⟩,⟨(R (R Z1051 u69 69) u81 81),Z2420,Z3789,(R (R Z1051 u69 69) u81 81)⟩⟩,⟨⟨Z163,(R u32 (R u26 Z1492 26) 32),(R u56 Z2807 56),Z3974⟩,⟨Z507,Z1849,(R (R Z3260 u123 123) u125 125),Z4123⟩,⟨(R u71 Z732 71),(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),Z3616,(R u71 Z732 71)⟩,⟨(R u70 Z1095 70),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3862,(R u70 Z1095 70)⟩⟩,⟨⟨(R u70 Z277 70),(R Z1581 u96 96),Z2849,Z3998⟩,⟨Z574,(R u6 Z1925 6),Z3339,Z574⟩,⟨(R (R (R Z896 u81 81) u90 90) u114 114),Z2259,Z3666,(R (R (R Z896 u81 81) u90 90) u114 114)⟩,⟨(R u71 Z1144 71),Z2624,Z3900,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z313 71),(R u50 Z1699 50),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4029⟩,⟨Z633,(R u7 Z1974 7),Z3425,Z633⟩,⟨Z985,Z2315,Z3758,Z985⟩,⟨(R (R Z1213 u96 96) u120 120),(R (R Z2696 u114 114) u120 120),Z3922,(R (R Z1213 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1424 u90 90) u96 96),(R Z2752 u125 125),(R Z3952 u29 29)⟩,⟨(R u42 (R u26 Z437 26) 42),(R Z1798 u97 97),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R Z4080 u29 29)⟩,⟨(R u7 Z694 7),(R (R Z2062 u112 112) u120 120),Z3517,(R u7 Z694 7)⟩,⟨(R u6 Z1060 6),Z2425,Z3805,(R u6 Z1060 6)⟩⟩,⟨⟨Z189,(R (R Z1528 u90 90) u96 96),(R u56 Z2811 56),Z3980⟩,⟨Z519,(R Z1874 u5 5),Z3317,Z4131⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R (R Z2196 u41 41) u47 47) u59 59),Z3629,(R u48 (R u32 Z749 32) 48)⟩,⟨(R u70 Z1103 70),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3868,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 Z285 7),(R u32 Z1595 32),(R Z2857 u120 120),Z4009⟩,⟨Z579,(R u70 Z1941 70),Z3353,Z579⟩,⟨Z929,(R (R Z2272 u106 106) u112 112),Z3710,Z929⟩,⟨(R u71 Z1153 71),Z2639,Z3904,(R u71 Z1153 71)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z1743 u97 97) u106 106) u114 114),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4036⟩,⟨(R u6 Z647 6),(R u71 Z1994 71),Z3434,(R u6 Z647 6)⟩,⟨Z994,(R Z2326 u125 125),Z3762,Z994⟩,⟨(R u26 Z1286 26),(R (R Z2722 u49 49) u61 61),Z3930,(R u26 Z1286 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1370 u89 89) u123 123),Z2727,Z3939⟩,⟨(R u71 (R u70 Z344 70) 71),Z1754,(R (R Z3099 u122 122) u123 123),Z4045⟩,⟨Z656,(R u71 Z2003 71),Z3445,Z656⟩,⟨Z1002,(R u42 Z2336 42),Z3778,Z1002⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1468,(R u50 Z2760 50),Z3961⟩,⟨Z474,Z1828,(R (R (R Z3236 u47 47) u59 59) u64 64),(R Z4089 u29 29)⟩,⟨(R u71 Z720 71),(R u42 Z2135 42),Z3566,(R u71 Z720 71)⟩,⟨(R u6 Z1076 6),(R Z2432 u112 112),Z3829,(R u6 Z1076 6)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1571,Z2817,(R Z3987 u29 29)⟩,⟨(R (R Z550 u28 28) u44 44),Z1892,Z3323,Z4153⟩,⟨(R (R Z790 u96 96) u112 112),(R Z2217 u123 123),Z3653,(R (R Z790 u96 96) u112 112)⟩,⟨(R u7 Z1120 7),Z2613,Z3883,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 Z302 71),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z4017 u27 27)⟩,⟨Z616,(R u70 Z1951 70),Z3380,Z616⟩,⟨(R Z947 u81 81),(R (R (R Z2302 u41 41) u47 47) u61 61),Z3718,(R Z947 u81 81)⟩,⟨(R u32 Z1168 32),(R Z2646 u123 123),(R Z3911 u29 29),(R u32 Z1168 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z1374 u89 89) u123 123),Z2738,Z3943⟩,⟨(R u65 Z405 65),Z1769,(R Z3103 u123 123),(R Z4067 u27 27)⟩,⟨(R u70 Z673 70),(R u48 Z2016 48),Z3500,(R u70 Z673 70)⟩,⟨Z1032,(R u126 Z2365 126),Z3784,Z1032⟩⟩,⟨⟨Z141,(R (R Z1479 u89 89) u125 125),(R u126 Z2788 126),Z3969⟩,⟨Z503,Z1846,Z3257,Z4108⟩,⟨(R u71 Z727 71),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3613,(R u71 Z727 71)⟩,⟨(R u70 Z1089 70),(R (R u48 (R (R Z2458 u44 44) u47 47) 48) u64 64),Z3859,(R u70 Z1089 70)⟩⟩,⟨⟨(R u70 Z274 70),Z1576,Z2845,Z3995⟩,⟨Z561,(R u6 Z1912 6),Z3333,Z4161⟩,⟨(R u50 Z858 50),(R Z2222 u123 123),Z3660,(R u50 Z858 50)⟩,⟨(R u7 Z1130 7),(R (R Z2619 u52 52) u59 59),Z3896,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1661 u41 41) u49 49),(R u121 Z2942 121),Z4023⟩,⟨Z625,(R u7 Z1965 7),Z3386,Z625⟩,⟨(R (R Z975 u28 28) u52 52),Z2307,Z3735,(R (R Z975 u28 28) u52 52)⟩,⟨(R u56 (R u32 Z1178 32) 56),Z2693,Z3919,(R u56 (R u32 Z1178 32) 56)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1421,(R Z2748 u125 125),(R Z3949 u27 27)⟩,⟨Z421,Z1789,(R u126 (R (R Z3205 u122 122) u125 125) 126),(R Z4074 u27 27)⟩,⟨(R u70 Z679 70),(R u56 (R u48 Z2028 48) 56),Z3512,(R u70 Z679 70)⟩,⟨(R (R Z1053 u69 69) u81 81),Z2421,Z3791,(R (R Z1053 u69 69) u81 81)⟩⟩,⟨⟨Z164,(R u32 (R u26 Z1493 26) 32),(R u56 Z2808 56),Z3977⟩,⟨Z510,Z1850,(R (R Z3263 u123 123) u125 125),Z4126⟩,⟨Z735,(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),Z3617,Z735⟩,⟨(R u70 Z1097 70),(R u121 Z2525 121),Z3863,(R u70 Z1097 70)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1584 u96 96),Z2850,Z4003⟩,⟨Z575,(R u70 Z1935 70),Z3341,Z575⟩,⟨Z898,Z2269,Z3670,Z898⟩,⟨(R u71 Z1148 71),Z2627,Z3901,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u50 (R u42 Z1701 42) 50),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4031⟩,⟨(R u6 Z638 6),(R u7 Z1977 7),Z3427,(R u6 Z638 6)⟩,⟨Z986,Z2317,Z3759,Z986⟩,⟨(R u26 (R u25 Z1274 25) 26),(R (R Z2699 u114 114) u120 120),Z3927,(R u26 (R u25 Z1274 25) 26)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1427 u90 90) u96 96),Z2753,Z3955⟩,⟨(R u42 (R u26 Z440 26) 42),Z1799,Z3211,(R Z4081 u29 29)⟩,⟨(R u7 Z697 7),(R (R Z2063 u112 112) u120 120),Z3521,(R u7 Z697 7)⟩,⟨(R u6 Z1069 6),Z2427,Z3823,(R u6 Z1069 6)⟩⟩,⟨⟨Z190,Z1534,(R u56 Z2812 56),Z3981⟩,⟨Z521,(R Z1875 u5 5),Z3318,Z4134⟩,⟨(R u32 Z751 32),Z2201,Z3642,(R u32 Z751 32)⟩,⟨Z1105,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3875,Z1105⟩⟩,⟨⟨(R u7 Z286 7),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u56 Z2862 56),Z4010⟩,⟨Z580,(R u70 Z1944 70),Z3372,Z580⟩,⟨Z931,(R (R Z2275 u106 106) u112 112),Z3712,Z931⟩,⟨(R u71 Z1155 71),(R Z2641 u123 123),Z3905,(R u71 Z1155 71)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z1744 u97 97) u106 106) u114 114),Z3095,Z4038⟩,⟨(R u6 Z648 6),(R u71 Z1997 71),Z3436,(R u6 Z648 6)⟩,⟨Z995,(R Z2327 u125 125),Z3763,Z995⟩,⟨(R (R (R u26 Z1295 26) u28 28) u58 58),(R Z2723 u49 49),Z3933,(R (R (R u26 Z1295 26) u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1371 u89 89) u123 123),Z2729,Z3940⟩,⟨(R u71 (R u70 Z345 70) 71),Z1760,(R (R Z3100 u122 122) u123 123),Z4047⟩,⟨(R u70 Z667 70),(R u71 Z2004 71),Z3446,(R u70 Z667 70)⟩,⟨Z1003,(R u48 (R u42 Z2340 42) 48),Z3780,Z1003⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1476 u89 89) u125 125),(R u56 (R u50 Z2765 50) 56),Z3962⟩,⟨Z481,Z1833,Z3245,Z4103⟩,⟨(R u71 Z721 71),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3569,(R u71 Z721 71)⟩,⟨(R u6 Z1077 6),(R Z2433 u112 112),Z3830,(R u6 Z1077 6)⟩⟩,⟨⟨(R u70 Z271 70),Z1572,Z2824,(R Z3988 u29 29)⟩,⟨(R (R Z552 u28 28) u44 44),(R (R Z1900 u69 69) u97 97),Z3325,Z4155⟩,⟨(R (R Z791 u96 96) u112 112),(R Z2219 u123 123),Z3654,(R (R Z791 u96 96) u112 112)⟩,⟨(R u7 Z1126 7),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3884,(R u7 Z1126 7)⟩⟩,⟨⟨(R u71 Z303 71),(R u1 Z1644 1),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z4018 u29 29)⟩,⟨Z618,Z1952,Z3382,Z618⟩,⟨(R Z950 u81 81),Z2303,Z3719,(R Z950 u81 81)⟩,⟨(R u56 Z1170 56),Z2681,(R Z3912 u29 29),(R u56 Z1170 56)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1409,Z2739,Z3944⟩,⟨(R u65 Z409 65),Z1777,(R u126 Z3198 126),(R Z4068 u27 27)⟩,⟨(R u70 Z674 70),(R u56 (R u48 Z2019 48) 56),Z3508,(R u70 Z674 70)⟩,⟨Z1039,(R (R Z2377 u106 106) u112 112),Z3786,Z1039⟩⟩,⟨⟨Z161,(R (R Z1480 u89 89) u125 125),(R (R Z2802 u114 114) u120 120),Z3970⟩,⟨Z504,Z1847,(R (R Z3258 u123 123) u125 125),Z4110⟩,⟨(R u71 Z729 71),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3614,(R u71 Z729 71)⟩,⟨(R u70 Z1091 70),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3860,(R u70 Z1091 70)⟩⟩,⟨⟨(R u70 Z275 70),Z1578,Z2846,Z3996⟩,⟨Z562,(R u6 Z1923 6),Z3335,Z4166⟩,⟨(R u50 (R u26 Z860 26) 50),Z2257,Z3661,(R u50 (R u26 Z860 26) 50)⟩,⟨(R u71 Z1139 71),Z2621,Z3897,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1693,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125),Z4026⟩,⟨(R Z627 u69 69),(R u7 Z1968 7),Z3388,(R Z627 u69 69)⟩,⟨(R (R Z976 u28 28) u52 52),Z2309,Z3739,(R (R Z976 u28 28) u52 52)⟩,⟨(R u56 (R u32 Z1181 32) 56),(R (R Z2694 u114 114) u120 120),Z3920,(R u56 (R u32 Z1181 32) 56)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1422 u90 90) u96 96),(R Z2750 u125 125),(R Z3950 u27 27)⟩,⟨(R u26 Z433 26),(R Z1794 u97 97),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R Z4076 u27 27)⟩,⟨Z682,Z2038,Z3514,Z682⟩,⟨(R (R Z1055 u69 69) u81 81),Z2422,Z3792,(R (R Z1055 u69 69) u81 81)⟩⟩,⟨⟨Z187,(R u126 Z1516 126),(R u56 Z2809 56),Z3978⟩,⟨Z512,Z1851,(R u126 Z3291 126),Z4127⟩,⟨Z739,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3619,Z739⟩,⟨(R u70 Z1099 70),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3864,(R u70 Z1099 70)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1585 u96 96),(R Z2855 u120 120),Z4004⟩,⟨Z577,(R u70 Z1938 70),Z3351,Z577⟩,⟨Z905,(R (R Z2270 u106 106) u112 112),Z3707,Z905⟩,⟨(R u71 Z1150 71),Z2630,Z3902,(R u71 Z1150 71)⟩⟩,⟨⟨Z315,(R u50 (R u42 Z1707 42) 50),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4033 u27 27)⟩,⟨(R u6 Z641 6),(R u71 Z1988 71),Z3432,(R u6 Z641 6)⟩,⟨Z991,(R Z2323 u125 125),Z3760,Z991⟩,⟨(R u26 (R u25 Z1275 25) 26),Z2700,Z3928,(R u26 (R u25 Z1275 25) 26)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1456,(R u56 (R u50 Z2754 50) 56),Z3956⟩,⟨(R (R Z471 u90 90) u106 106),(R (R Z1820 u44 44) u52 52),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),(R Z4084 u29 29)⟩,⟨(R u7 Z700 7),(R u121 Z2102 121),Z3524,(R u7 Z700 7)⟩,⟨(R u6 Z1071 6),(R Z2429 u112 112),Z3826,(R u6 Z1071 6)⟩⟩,⟨⟨(R u6 Z255 6),(R u32 Z1543 32),(R u56 Z2813 56),Z3982⟩,⟨Z522,(R Z1876 u5 5),Z3319,Z4135⟩,⟨(R u48 (R u32 Z755 32) 48),Z2203,Z3644,(R u48 (R u32 Z755 32) 48)⟩,⟨Z1110,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3880,Z1110⟩⟩,⟨⟨(R u7 Z287 7),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u56 Z2863 56),Z4013⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),(R u70 Z1946 70),Z3373,(R (R (R Z601 u5 5) u9 9) u29 29)⟩,⟨Z933,Z2276,Z3713,Z933⟩,⟨(R u71 Z1156 71),(R Z2642 u123 123),Z3906,(R u71 Z1156 71)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1746,Z3096,Z4039⟩,⟨(R u6 Z650 6),(R u71 Z1999 71),Z3437,(R u6 Z650 6)⟩,⟨Z998,(R Z2328 u125 125),Z3764,Z998⟩,⟨Z1353,(R Z2724 u61 61),Z3934,Z1353⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
