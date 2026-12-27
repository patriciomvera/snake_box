import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s1885780 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 120960776290500) (lf 1966192) (lf 141838207991812)) (node (lf 414364153214615564) (lf 1013431976714764448) (lf 414364153214615564) (lf 414364153214615564)) (node (lf 11289668611578937106450) (lf 131957436235982) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 5436399625) (lf 3260675) (lf 5436399625) (lf 5436399625))) (node (node (lf 2751602697) (lf 16711885015) (lf 126455917625396) (lf 2751602697)) (node (lf 30239724216359) (lf 60480052543558) (lf 30239724216359) (lf 30239724216359)) (node (lf 34088551759894) (lf 1007715) (lf 34088551759894) (lf 34088551759894)) (node (lf 7315628109) (lf 3244331) (lf 7315628109) (lf 7315628109))) (node (node (lf 3025491222364862709779) (lf 15101305037) (lf 138553766936676) (lf 3025491222364862709779)) (node (lf 26391030824968) (lf 136905372803241) (lf 26391030824968) (lf 26391030824968)) (node (lf 1564735) (lf 8523833435) (lf 1564735) (lf 1564735)) (node (lf 7449731087) (lf 3260747) (lf 7449731087) (lf 7449731087))) (node (node (lf 47832446984211) (lf 140202833862863) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449468967) (lf 139104396091621) (lf 7449468967) (lf 7449468967)) (node (lf 6778560517) (lf 2089087) (lf 6778560517) (lf 6778560517)) (node (lf 6510223377) (lf 3309935) (lf 6510223377) (lf 6510223377)))) (node (node (node (lf 4630683653) (lf 120960776175764) (lf 98967321215016) (lf 4630683653)) (node (lf 794657) (lf 6913040483) (lf 794657) (lf 794657)) (node (lf 29140413874196) (lf 62129856716849) (lf 29140413874196) (lf 29140413874196)) (node (lf 5369266184) (lf 3244301) (lf 5369266184) (lf 5369266184))) (node (node (lf 9887797121270329483268) (lf 6241869907) (lf 139650057355316) (lf 9887797121270329483268)) (node (lf 56628540203047) (lf 15973810407) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228358203) (lf 811059) (lf 4228358203) (lf 4228358203)) (node (lf 15906480325) (lf 3178801) (lf 15906480325) (lf 15906480325))) (node (node (lf 3556941843) (lf 53332690034775) (lf 3556941843) (lf 3556941843)) (node (lf 483373) (lf 1941613) (lf 483373) (lf 483373)) (node (lf 1432213954964701230) (lf 17114816731) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 14966972615) (lf 3162451) (lf 14966972615) (lf 14966972615))) (node (node (lf 14362787991) (lf 17114587351) (lf 14362787991) (lf 14362787991)) (node (lf 62125695672361) (lf 1957999) (lf 62125695672361) (lf 62125695672361)) (node (lf 1630279) (lf 69827176415294) (lf 1630279) (lf 1630279)) (node (lf 132506252353743) (lf 3219847) (lf 132506252353743) (lf 132506252353743)))) (node (node (node (lf 2617434119) (lf 51682885648454) (lf 125355600674856) (lf 2617434119)) (node (lf 1843361) (lf 59380406698052) (lf 1843361) (lf 1843361)) (node (lf 12617949332) (lf 62129789599792) (lf 12617949332) (lf 12617949332)) (node (lf 1794255) (lf 3178789) (lf 1794255) (lf 1794255))) (node (node (lf 13825605775) (lf 68725987057755) (lf 125358687682646) (lf 13825605775)) (node (lf 10847144912193109417990) (lf 132506789404901) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1548349) (lf 2048210) (lf 1548349) (lf 1548349)) (node (lf 1695823) (lf 3277119) (lf 1695823) (lf 1695823))) (node (node (lf 3556941829) (lf 69825498701903) (lf 3556941829) (lf 3556941829)) (node (lf 7315267629) (lf 68727060930637) (lf 7315267629) (lf 7315267629)) (node (lf 17114325175) (lf 68727664902204) (lf 17114325175) (lf 17114325175)) (node (lf 1712209) (lf 3178861) (lf 1712209) (lf 1712209))) (node (node (lf 1476558856) (lf 53332690051105) (lf 1476558856) (lf 1476558856)) (node (lf 11879653521) (lf 69826572574767) (lf 11879653521) (lf 11879653521)) (node (lf 5839052807) (lf 140204511576254) (lf 5839052807) (lf 5839052807)) (node (lf 6107619411) (lf 125353990062096) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 2751537159) (lf 999917878962176198) (lf 138549740404776) (lf 2751537159)) (node (lf 29139809902597) (lf 15839592677) (lf 29139809902597) (lf 29139809902597)) (node (lf 34638307581975) (lf 132507057856689) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241787981) (lf 3309863) (lf 6241787981) (lf 6241787981))) (node (node (lf 7674638256168252833928) (lf 8389402717) (lf 126458870415456) (lf 7674638256168252833928)) (node (lf 26940786647049) (lf 136904835915945) (lf 26940786647049) (lf 26940786647049)) (node (lf 4094074925) (lf 2056315) (lf 4094074925) (lf 4094074925)) (node (lf 6375989319) (lf 3342663) (lf 6375989319) (lf 6375989319))) (node (node (lf 5838659603) (lf 123710025195735) (lf 5838659603) (lf 5838659603)) (node (lf 3288719399) (lf 68726792429613) (lf 3288719399) (lf 3288719399)) (node (lf 12752126112) (lf 139105000063196) (lf 12752126112) (lf 12752126112)) (node (lf 6510223437) (lf 3162479) (lf 6510223437) (lf 6510223437))) (node (node (lf 4093911067) (lf 53332488618016) (lf 4093911067) (lf 4093911067)) (node (lf 3691421747) (lf 13503584176538181550126) (lf 3691421747) (lf 3691421747)) (node (lf 127008023109831) (lf 3187075) (lf 127008023109831) (lf 127008023109831)) (node (lf 1794259) (lf 1753174) (lf 1794259) (lf 1794259))))) (node (node (node (node (lf 1409359877) (lf 120960776290452) (lf 2031736) (lf 1409359877)) (node (lf 999903581619536014) (lf 1013431976714698912) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1482805) (lf 139654084813006) (lf 1482805) (lf 1482805)) (node (lf 5369282628) (lf 3293443) (lf 5369282628) (lf 5369282628))) (node (node (lf 139273) (lf 16711950553) (lf 131953475846196) (lf 139273)) (node (lf 30239321546759) (lf 60480052543526) (lf 30239321546759) (lf 30239321546759)) (node (lf 1556663) (lf 1007699) (lf 1556663) (lf 1556663)) (node (lf 14027432133) (lf 3260715) (lf 14027432133) (lf 14027432133))) (node (node (lf 1220629) (lf 16980386013) (lf 139653278580836) (lf 1220629)) (node (lf 11812544648) (lf 1117020816129425576) (lf 11812544648) (lf 11812544648)) (node (lf 69823216705591) (lf 8523833403) (lf 69823216705591) (lf 69823216705591)) (node (lf 4058707078566841466894) (lf 3293515) (lf 4058707078566841466894) (lf 4058707078566841466894))) (node (node (lf 47832446984199) (lf 15101321423) (lf 47832446984199) (lf 47832446984199)) (node (lf 7449600047) (lf 139104396091597) (lf 7449600047) (lf 7449600047)) (node (lf 1459221259950268420) (lf 69826438225983) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 7583965201) (lf 3342703) (lf 7583965201) (lf 7583965201)))) (node (node (node (lf 2617319431) (lf 1761367) (lf 100066832859176) (lf 2617319431)) (node (lf 6509830161) (lf 194620404039779) (lf 6509830161) (lf 6509830161)) (node (lf 32988905898004) (lf 62129722499121) (lf 32988905898004) (lf 32988905898004)) (node (lf 181425459019852) (lf 3211535) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 1671309) (lf 6376087579) (lf 117659958689846) (lf 1671309)) (node (lf 56628540137479) (lf 15571148998) (lf 56628540137479) (lf 56628540137479)) (node (lf 8254890043) (lf 679987) (lf 8254890043) (lf 8254890043)) (node (lf 13758931085) (lf 3211569) (lf 13758931085) (lf 13758931085))) (node (node (lf 172037) (lf 69825498701915) (lf 172037) (lf 172037)) (node (lf 163831125229612) (lf 68727060930661) (lf 163831125229612) (lf 163831125229612)) (node (lf 1564855) (lf 139654890217690) (lf 1564855) (lf 1564855)) (node (lf 16040714439) (lf 3211615) (lf 16040714439) (lf 16040714439))) (node (node (lf 2214780937) (lf 17114587343) (lf 2214780937) (lf 2214780937)) (node (lf 62125695639569) (lf 69826572574823) (lf 62125695639569) (lf 62125695639569)) (node (lf 5839118407) (lf 69826371108926) (lf 5839118407) (lf 5839118407)) (node (lf 132505178579089) (lf 1179664) (lf 132505178579089) (lf 132505178579089)))) (node (node (node (lf 4764917767) (lf 51682885648406) (lf 126455112319016) (lf 4764917767)) (node (lf 15100813457) (lf 59380406698020) (lf 15100813457) (lf 15100813457)) (node (lf 12617949332) (lf 62129655382064) (lf 12617949332) (lf 12617949332)) (node (lf 14631420108) (lf 3227941) (lf 14631420108) (lf 14631420108))) (node (node (lf 2951623176328392572936) (lf 6510321755) (lf 138552827412566) (lf 2951623176328392572936)) (node (lf 1384489) (lf 136904835916005) (lf 1384489) (lf 1384489)) (node (lf 4094124085) (lf 2039929) (lf 4094124085) (lf 4094124085)) (node (lf 5436465223) (lf 3350935) (lf 5436465223) (lf 5436465223))) (node (node (lf 1474709) (lf 69825364451415) (lf 1474709) (lf 1474709)) (node (lf 4094009381) (lf 68727060930605) (lf 4094009381) (lf 4094009381)) (node (lf 104466222547104) (lf 68727664771132) (lf 104466222547104) (lf 104466222547104)) (node (lf 6510223439) (lf 3195245) (lf 6510223439) (lf 6510223439))) (node (node (lf 2147663880) (lf 53332622934096) (lf 2147663880) (lf 2147663880)) (node (lf 16174686377) (lf 69826438291535) (lf 16174686377) (lf 16174686377)) (node (lf 6912794631) (lf 140203706269886) (lf 6912794631) (lf 6912794631)) (node (lf 5839151123) (lf 1376296) (lf 5839151123) (lf 5839151123)))) (node (node (node (lf 73735) (lf 999917878962176150) (lf 139649252048936) (lf 73735)) (node (lf 55528894308389) (lf 15571132612) (lf 55528894308389) (lf 55528894308389)) (node (lf 34088551858214) (lf 1085498367919390896) (lf 34088551858214) (lf 34088551858214)) (node (lf 7315529805) (lf 3326247) (lf 7315529805) (lf 7315529805))) (node (node (lf 1543675923) (lf 8389369933) (lf 126459138850916) (lf 1543675923)) (node (lf 26391030841380) (lf 136905372803301) (lf 26391030841380) (lf 26391030841380)) (node (lf 68723570810925) (lf 8523849851) (lf 68723570810925) (lf 68723570810925)) (node (lf 7449731143) (lf 3162443) (lf 7449731143) (lf 7449731143))) (node (node (lf 3691175943) (lf 123710025162959) (lf 3691175943) (lf 3691175943)) (node (lf 4228259887) (lf 13429734148748914294828) (lf 4228259887) (lf 4228259887)) (node (lf 12617908384) (lf 139105000063164) (lf 12617908384) (lf 12617908384)) (node (lf 7583965261) (lf 3211631) (lf 7583965261) (lf 7583965261))) (node (node (lf 4093911061) (lf 123709890961569) (lf 4093911061) (lf 4093911061)) (node (lf 3959857203) (lf 140203907735783) (lf 3959857203) (lf 3959857203)) (node (lf 14362984647) (lf 3195139) (lf 14362984647) (lf 14362984647)) (node (lf 14698602707) (lf 1835104) (lf 14698602707) (lf 14698602707))))) (node (node (node (node (lf 2483101701) (lf 118761350267028) (lf 2064508) (lf 2483101701)) (node (lf 1318945) (lf 1013431976446263456) (lf 1318945) (lf 1318945)) (node (lf 32988906012708) (lf 139654017630414) (lf 32988906012708) (lf 32988906012708)) (node (lf 4698177544) (lf 3326211) (lf 4698177544) (lf 4698177544))) (node (node (lf 335881) (lf 136354476007638) (lf 136351522422836) (lf 335881)) (node (lf 56628540153895) (lf 56631426072614) (lf 56628540153895) (lf 56628540153895)) (node (lf 1499286) (lf 1007667) (lf 1499286) (lf 1499286)) (node (lf 14832771277) (lf 3309867) (lf 14832771277) (lf 14832771277))) (node (node (lf 172051) (lf 16980353229) (lf 139653412798566) (lf 172051)) (node (lf 15570698409) (lf 1117024664621465768) (lf 15570698409) (lf 15570698409)) (node (lf 69823216672815) (lf 17114833147) (lf 69823216672815) (lf 69823216672815)) (node (lf 14027448519) (lf 3342667) (lf 14027448519) (lf 14027448519))) (node (node (lf 10256777044238822162438) (lf 17114603743) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1450033) (lf 139104127590605) (lf 1450033) (lf 1450033)) (node (lf 15369609413) (lf 69827176546398) (lf 15369609413) (lf 15369609413)) (node (lf 62128917192721) (lf 3252619) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 4764803079) (lf 52232641470487) (lf 117659019165736) (lf 4764803079)) (node (lf 6509830161) (lf 1876069) (lf 6509830161) (lf 6509830161)) (node (lf 1540277) (lf 62129789829200) (lf 1540277) (lf 1540277)) (node (lf 1695949) (lf 3277079) (lf 1695949) (lf 1695949))) (node (node (lf 1216014783430647814) (lf 4501428942933745877018) (lf 125356540198966) (lf 1216014783430647814)) (node (lf 10846928735012546469894) (lf 130857454854342) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 4228341811) (lf 67076786634802) (lf 4228341811) (lf 4228341811)) (node (lf 14832738445) (lf 3326257) (lf 14832738445) (lf 14832738445))) (node (node (lf 434197) (lf 53332690001999) (lf 434197) (lf 434197)) (node (lf 3288703013) (lf 62129722662989) (lf 3288703013) (lf 3288703013)) (node (lf 17114325175) (lf 2072701) (lf 17114325175) (lf 17114325175)) (node (lf 16040845519) (lf 3318163) (lf 16040845519) (lf 16040845519))) (node (node (lf 2214764553) (lf 1843297) (lf 2214764553) (lf 2214764553)) (node (lf 11215841098488869093392) (lf 62129856897071) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6912860231) (lf 140204511707358) (lf 6912860231) (lf 6912860231)) (node (lf 132506252353681) (lf 98965710602256) (lf 132506252353681) (lf 132506252353681)))) (node (node (node (lf 4765048839) (lf 47834259308566) (lf 131952670539816) (lf 4765048839)) (node (lf 29140078370853) (lf 55531914428452) (lf 29140078370853) (lf 29140078370853)) (node (lf 1499191) (lf 132507192107241) (lf 1499191) (lf 1499191)) (node (lf 1679437) (lf 3211559) (lf 1679437) (lf 1679437))) (node (node (lf 7674638247921714299016) (lf 68725987057741) (lf 139652339056726) (lf 7674638247921714299016)) (node (lf 22542605918217) (lf 128108608659625) (lf 22542605918217) (lf 22542605918217)) (node (lf 68723570860085) (lf 2040040) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376005711) (lf 3342661) (lf 6376005711) (lf 6376005711))) (node (node (lf 1237015) (lf 69825364418639) (lf 1237015) (lf 1237015)) (node (lf 7315234853) (lf 62129722466349) (lf 7315234853) (lf 7315234853)) (node (lf 12752224432) (lf 563017030879117372) (lf 12752224432) (lf 12752224432)) (node (lf 7583965263) (lf 3309933) (lf 7583965263) (lf 7583965263))) (node (node (lf 2147647496) (lf 53332622934048) (lf 2147647496) (lf 2147647496)) (node (lf 132503030800529) (lf 13503521126143398363182) (lf 132503030800529) (lf 132503030800529)) (node (lf 56630687883271) (lf 1148555359906676926) (lf 56630687883271) (lf 56630687883271)) (node (lf 1522266157846519826) (lf 1474612) (lf 1522266157846519826) (lf 1522266157846519826)))) (node (node (node (lf 2751537157) (lf 999917328870719638) (lf 100067638165556) (lf 2751537157)) (node (lf 55528088969221) (lf 15839568068) (lf 55528088969221) (lf 55528088969221)) (node (lf 34088551858198) (lf 1085498367650955440) (lf 34088551858198) (lf 34088551858198)) (node (lf 6241755205) (lf 3162411) (lf 6241755205) (lf 6241755205))) (node (node (lf 3422724115) (lf 15101305051) (lf 131956697071716) (lf 3422724115)) (node (lf 22542538801160) (lf 132506789388457) (lf 22542538801160) (lf 22542538801160)) (node (lf 8389107765) (lf 8389615707) (lf 8389107765) (lf 8389107765)) (node (lf 5302181903) (lf 3195211) (lf 5302181903) (lf 5302181903))) (node (node (lf 5838659591) (lf 140202833862871) (lf 5838659591) (lf 5838659591)) (node (lf 7449485359) (lf 13429788193594314162220) (lf 7449485359) (lf 7449485359)) (node (lf 1613893) (lf 139104999932092) (lf 1613893) (lf 1613893)) (node (lf 62128917192781) (lf 3244399) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 6241394709) (lf 1013431976714764496) (lf 6241394709) (lf 6241394709)) (node (lf 3959873587) (lf 140203907735759) (lf 3959873587) (lf 3959873587)) (node (lf 15436726471) (lf 3227907) (lf 15436726471) (lf 15436726471)) (node (lf 14832836819) (lf 1867876) (lf 14832836819) (lf 14832836819))))) (node (node (node (node (lf 2483200005) (lf 120960373522580) (lf 2080894) (lf 2483200005)) (node (lf 270353) (lf 1013430876934635680) (lf 270353) (lf 270353)) (node (lf 32988906012692) (lf 1974385) (lf 32988906012692) (lf 32988906012692)) (node (lf 5369282568) (lf 3350935) (lf 5369282568) (lf 5369282568))) (node (node (lf 1376393) (lf 6376104027) (lf 138550545711156) (lf 1376393)) (node (lf 56627600613383) (lf 60480052314150) (lf 56627600613383) (lf 56627600613383)) (node (lf 12752183446) (lf 811091) (lf 12752183446) (lf 12752183446)) (node (lf 14832738501) (lf 3326251) (lf 14832738501) (lf 14832738501))) (node (node (lf 3556941843) (lf 1826911) (lf 3556941843) (lf 3556941843)) (node (lf 127555161366664) (lf 1117024664621449384) (lf 127555161366664) (lf 127555161366664)) (node (lf 1432179320012849198) (lf 16980599003) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 16040730831) (lf 3178833) (lf 16040730831) (lf 16040730831))) (node (node (lf 14429905047) (lf 17114587355) (lf 14429905047) (lf 14429905047)) (node (lf 62125695688745) (lf 138554573168844) (lf 62125695688745) (lf 62125695688745)) (node (lf 15302492357) (lf 69827176546366) (lf 15302492357) (lf 15302492357)) (node (lf 101553901350691461298487312) (lf 3187075) (lf 101553901350691461298487312) (lf 101553901350691461298487312)))) (node (node (node (lf 1543626759) (lf 52232641372183) (lf 123156577386536) (lf 1543626759)) (node (lf 1319057) (lf 59930162274341) (lf 1319057) (lf 1319057)) (node (lf 1482900) (lf 62129789829168) (lf 1482900) (lf 1482900)) (node (lf 1794253) (lf 3326231) (lf 1794253) (lf 1794253))) (node (node (lf 13892722831) (lf 1810525) (lf 131953610063926) (lf 13892722831)) (node (lf 10847144907794660253702) (lf 15973802182) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8254906427) (lf 2056403) (lf 8254906427) (lf 8254906427)) (node (lf 15906480269) (lf 3227955) (lf 15906480269) (lf 15906480269))) (node (node (lf 3556941829) (lf 69825498701911) (lf 3556941829) (lf 3556941829)) (node (lf 4094042157) (lf 62129722662957) (lf 4094042157) (lf 4094042157)) (node (lf 2089151) (lf 68727664902236) (lf 2089151) (lf 2089151)) (node (lf 16040714383) (lf 3228003) (lf 16040714383) (lf 16040714383))) (node (node (lf 2147663892) (lf 53332690051153) (lf 2147663892) (lf 2147663892)) (node (lf 11216124826914795126800) (lf 69826572574799) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6912925767) (lf 140204511707326) (lf 6912925767) (lf 6912925767)) (node (lf 1728595) (lf 117657408552976) (lf 1728595) (lf 1728595)))) (node (node (node (lf 1122313) (lf 51682885550102) (lf 136350717116456) (lf 1122313)) (node (lf 55528357437477) (lf 59380406452260) (lf 55528357437477) (lf 55528357437477)) (node (lf 34638307680279) (lf 132507057856721) (lf 34638307680279) (lf 34638307680279)) (node (lf 5436448837) (lf 3227943) (lf 5436448837) (lf 5436448837))) (node (node (lf 7674638256168252850316) (lf 6510321741) (lf 125359358771296) (lf 7674638256168252850316)) (node (lf 26940786663433) (lf 132506789404841) (lf 26940786663433) (lf 26940786663433)) (node (lf 8389107771) (lf 2040024) (lf 8389107771) (lf 8389107771)) (node (lf 7449747535) (lf 3211591) (lf 7449747535) (lf 7449747535))) (node (node (lf 3691175955) (lf 12913288357382577635406) (lf 3691175955) (lf 3691175955)) (node (lf 7315365933) (lf 68726792429645) (lf 7315365933) (lf 7315365933)) (node (lf 104466222547104) (lf 68726725247036) (lf 104466222547104) (lf 104466222547104)) (node (lf 62128917192783) (lf 3342701) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 2214813717) (lf 53332622835744) (lf 2214813717) (lf 2214813717)) (node (lf 16174686353) (lf 13503584177088541343790) (lf 16174686353) (lf 16174686353)) (node (lf 12027736550504854511622) (lf 3162371) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1761491) (lf 1490998) (lf 1761491) (lf 1761491)))) (node (node (node (lf 73733) (lf 15101272279) (lf 125356405981236) (lf 73733)) (node (lf 10773348923201055662084) (lf 1892455) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 30239925518358) (lf 1085497268139327664) (lf 30239925518358) (lf 30239925518358)) (node (lf 7315497029) (lf 3195179) (lf 7315497029) (lf 7315497029))) (node (node (lf 5570207763) (lf 16980353243) (lf 136354743648356) (lf 5570207763)) (node (lf 26391030841352) (lf 136904835899561) (lf 26391030841352) (lf 26391030841352)) (node (lf 16980091061) (lf 8389615675) (lf 16980091061) (lf 16980091061)) (node (lf 7449862223) (lf 3244363) (lf 7449862223) (lf 7449862223))) (node (node (lf 5838921751) (lf 15101321431) (lf 5838921751) (lf 5838921751)) (node (lf 4228243495) (lf 13429788191944442740780) (lf 4228243495) (lf 4228243495)) (node (lf 6778626117) (lf 139104060407996) (lf 6778626117) (lf 6778626117)) (node (lf 7584096337) (lf 3285391) (lf 7584096337) (lf 7584096337))) (node (node (lf 6241296397) (lf 8302034753247350751392) (lf 6241296397) (lf 6241296397)) (node (lf 3691405331) (lf 140203773452495) (lf 3691405331) (lf 3691405331)) (node (lf 15436792007) (lf 3252619) (lf 15436792007) (lf 15436792007)) (node (lf 14564237461) (lf 1884262) (lf 14564237461) (lf 14564237461))))))
set_option maxRecDepth 65536 in
private def p1885780 : Prog := (q (q (q (q (q (q (q (q (q (w 0xda2223c16f0421 0xc8c1b444498676 0x11360b782168897 0x32c0a280a10235) (w 0xdfc1c883a1013e 0x41bb837d06f2 0xde6175836686ef 0x84a1c8c3250239)) (q (w 0xd141ac444f8656 0x114e026810688a3 0xd7222ac2890541 0xfa41de4457868a) (w 0x116e09f845688b3 0x117604882650501 0x84422fc32306c9 0xd6e1a2835a88c3))) (q (q (w 0xd7a231c0f90211 0xf341e1446585c2 0x119e065818b074a 0x6f60de81c108c1) (w 0x7060658387074d 0xe3a1d3c3290529 0xb241af438f870e 0x11a61a0836888c3)) (q (w 0xfda1d2c3a50195 0x3e40834125824a 0x86e0fb821a88d7 0x412236c33b06a5) (w 0xc941a9446f8136 0x11ce0ef827688e3 0xbd40c5845907b5 0x11de0ae818288eb)))) (q (q (q (w 0xdf223cc0f90235 0x41d0847b87ca 0x11fe117820688fb 0x62c000847b077d) (w 0x120611c827888f7 0xa4a241c0f90209 0x26c14a44858642 0xe161c38384852b)) (q (w 0x9e21c3c3470661 0x940c3448783be 0xdfc1be80008913 0xc760e8831c86fb) (w 0x32a1bfc0250309 0xe84065447d88fa 0x122e194811a8743 0x62a246c3210521))) (q (q (w 0x52c0a943bf877e 0x123e044827482a7 0x1ca248c05f0429 0xd141b7449380b6) (w 0xfbe04783ee892b 0x125e021822f0405 0x126610a832b023d 0x94039449b80be)) (q (w 0x127e11c834e893b 0x41a250c09b0179 0x4f408344a388e2 0x129607c8107809a) (w 0x1d2253c1e104ed 0x93c20d44a9804a 0xb2c1a7440d881a 0x62c22c83ca8957))))) (q (q (q (q (w 0x6a414c425784ae 0xca414943cb8536 0x88c19b44598212 0x85419382a08447) (w 0x12be1758364895b 0xa8a258c2b30555 0x72c18144b38512 0x12de19382a4896b)) (q (w 0xa1225cc33b06c9 0xb2c1a844bb84be 0x12fe25b8214897b 0x48a260c24306bd) (w 0x87c10d44c3829a 0x6be0d7802a8437 0xd3a1c2c3850001 0x50409344c58676))) (q (q (w 0x44e0988112898f 0x5bc264c2890549 0x133612182028997 0xd9a093c14b024d) (w 0x5041b844cf8676 0x13461928339023a 0x20dec2550379 0xdec00043838706)) (q (w 0x61c0800086f7 0x32a1c0c39d0195 0xe8c065439d873e 0x4061d781008197) (w 0x62a1cfc3bb0315 0xf040c543a3877a 0xeee1e1818a875f 0x7d20c5c3c50315)))) (q (q (q (w 0xf3c14541f58792 0xef61f383d88517 0xe7a1c0c3e70701 0xf9c0fa439f87ce) (w 0xf061f483d283eb 0xe721bdc3e906f5 0xfa41d1439d87d2 0xe4e1f283928747)) (q (w 0x4021cbc3e5072d 0xf94145410187ca 0x61ef80008517 0xeba065c3df0195) (w 0xf341c143af87be 0xeee1e683ba8707 0xeb21cdc3b30735 0xca408443ad8766))) (q (q (w 0xf0e04d84588767 0xa5a1e2c2c90539 0xe9c08243c98136 0x5bc21043a78136) (w 0x7cc0b8837c879b 0x81a0b8c213042e 0x88419b43cf82ba 0xcde1a283708443)) (q (w 0x11a21e9c05706f9 0x7740c543d98496 0xd0411641d783ae 0xf7e1a08364845b) (w 0xf7a1f2c2cd0619 0xf7e18481d70496 0x92c1b183e50315 0x7041ef827704a2)))))) (q (q (q (q (q (w 0xd0c0e043e58286 0xf6418481d706ce 0xdf4025807487b3 0xfa605284b287cf) (w 0x11660398119017d 0xfc2234c05708f5 0x41c643f1811e 0xe36008800180ca)) (q (w 0xb7e1dd83d505bd 0xe121eac05b0709 0x47223dc01d0032 0x7041c280fd00ae) (w 0x27404b80a30142 0x472259c0c1017e 0x12ca269c05701fe 0x49a23dc4d308f6))) (q (q (w 0x92c13a406780ce 0x12ce195811c824f 0x9a426ac14f066d 0x49e119812684d3) (w 0x116226bc1ab0055 0x741c24459804a 0x35405d80c10146 0x6fc0c5847b05be)) (q (w 0x9e413b8233046e 0x134c0ef83130622 0xe3206ac34d08b2 0x1cc05f80450096) (w 0x354119c02500ea 0x11403740d58112 0x53c1b9438d80ae 0x11ee01280c088b3)))) (q (q (q (w 0x136614482eb0541 0x624060828f0625 0x46a26dc02503be 0x28c08f44dd864a) (w 0x1386164830c89bf 0x10b2271c14f02ad 0x16c1e944e580ce 0xd9409781c087a7)) (q (w 0x9dc18483df07b2 0x574021847e825f 0x77c0c4807504f2 0x28c1f34309804a) (w 0x70407e811b016e 0x46e11b818b077e 0xf7c1ec81430381 0xf7e0fb830887b3))) (q (q (w 0xf641f2811b04f1 0x9440a9842b071a 0x39c072812f024e 0x138c21a411b81d2) (w 0x3941ef84310236 0xfba08dc08901aa 0x3ac044811b07be 0xf5206ac13f01aa)) (q (w 0x1d41c680730096 0x4ac0e081d68097 0xd5c1a78279067a 0x52406583b081d7) (w 0x22418440cb8252 0xcf412b411b83ee 0x9e2095c46d06a6 0x22411c80eb0616))))) (q (q (q (q (w 0x4be07e832c81d7 0x4de09b833f06a5 0x136c07380e901d5 0x35408d84310866) (w 0x36c06e836681ab 0x36c06e836a81cf 0x3ae021807481d3 0x6403980110179)) (q (w 0xb741e083aa8237 0x526068819b01de 0x54e1cf83d105b9 0x1374073419b81a2) (w 0xea20e0c0db01b2 0xf1a16ec0ef0702 0x54419b4309873e 0x1cc05b811e82a3))) (q (q (w 0xc2e0048074816f 0x442033c06707ed 0x4fc01280750086 0x1941c7818a86d7) (w 0x4041d040658236 0x2241b54101825a 0xeb40c5412d880a 0x39c06782d701de)) (q (w 0x11b41258251069e 0x364090436b8676 0xa24196438181b6 0x7841b5438f85ea) (w 0xd5a1b5c27901aa 0xb721cfc2d9019e 0xdfa09bc39f026e 0x27414780010026)))) (q (q (q (w 0x1d403980bd0076 0xee40bb837e873f 0xa3c02d83e9070a 0x2f41cf8057013a) (w 0xcf41a7802500e6 0xa3e13c81b504ae 0xb5c0cb848d069d 0x37406c828e832f)) (q (w 0x22413c8197026e 0x22413c836b03c2 0x4b6247812d01aa 0xa4a009c0130549) (w 0x6fc15041378512 0x7418541b98372 0x4e0088012851f 0x2e419481490525))) (q (q (w 0xc2e03980b70702 0x2f21b5c2890521 0xefa058c0b1004a 0x4fc086438183a6) (w 0x49602a8124873f 0xa5a1dcc0b900e6 0xd9a0cec19d0342 0x3bc17a80c9028e)) (q (w 0xec41d683e101ce 0xebc0c583bb0642 0x6740cd81370526 0x94411382710772) (w 0xce03f80328193 0xec04e8001001e 0x40ce80648003 0x8403980750076))))))) (q (q (q (q (q (q (w 0x9bc11382510192 0xfc0fa400184e2 0x6dc1c7400f8452 0x3c1b483650202) (w 0xea41a1803b077a 0x3bc16e807300ea 0x3a408180cd0172 0xf8c1cd80b0801f)) (q (w 0xc841b281b705ea 0x3c08d81370526 0x3e13b80e90292 0xeac02d805706f5) (w 0x2e404e80ef00e6 0x11a405b4021819a 0xa4c14b8329051e 0xfe08d819d0336))) (q (q (w 0xdec1c5802d0065 0x1cc03a805b00ae 0xfc05c809d0042 0x9c4137822704a2) (w 0xf740db82f4805b 0xc84147837d06ca 0xa4c14b811b00ae 0x524010830b026e)) (q (w 0x70401640218382 0x8400740018002 0x413b81e104ee 0x6044812d01aa) (w 0x101409f8457080d 0x60968001045e 0xd42007c1f7040d 0x622010c2d9019e)))) (q (q (q (w 0x1214010402d83c2 0x8e4000402185b2 0x740254001825a 0x6600c84928067) (w 0x411c839f0881 0x6141478162807f 0x8740b4802503b2 0xe12025c3b503ee)) (q (w 0x12c02b80190066 0x9e424e824700aa 0xfc04484e504ea 0xb6c1a740018002) (w 0x27400e80c08067 0xfe05a811e803b 0x5da025c0010465 0x5740c4818503a6))) (q (q (w 0x2fc02180a5001e 0xdec1db802500ea 0x12c00c801d071a 0x3e044822f0002) (w 0xe2411580290101 0x7841be83850316 0xec04b81d903a6 0x2fc13c82750022)) (q (w 0x1cc03a801d0182 0xf7417a4011804a 0x761a183668033 0x1d402181130021) (w 0x2240078001004a 0x622000c3f907fa 0x5840c2400f804a 0x94412583ba8023))))) (q (q (q (q (w 0x94412583be8053 0x1540b4821c8097 0x16e08b832c80af 0x1142032c3870325) (w 0x120203fc2e3048a 0xb2040c08d03c2 0xb5c148402d8046 0x6cc150409d82be)) (q (w 0xf6c17b40b1836e 0x2de04684a6816b 0xaa01bc02b006d 0xb841ac402b835a) (w 0x2fe0f282788173 0xcd2064c4b7088d 0xacc15440d58576 0x16402e838481cf))) (q (q (w 0x5ac0de81c281d3 0x22413c40ef85de 0x44e09884528203 0xdca08bc2fb06d9) (w 0x114a08dc2fd04d6 0x3d4063412d81f2 0xb8414c40c7802e 0x52602f811c828f)) (q (w 0x2e20b1c2650505 0x38417b4177868a 0x676227811e8337 0x6b60a1814508cd) (w 0xa8415280e10159 0x61c03582768367 0x6f6227811c836f 0x27a0e0c13b06a5)))) (q (q (q (w 0xe0c1c9806309be 0xa4a04fc3a50742 0x117c10941c38592 0x556072815483c3) (w 0x796174824706e5 0x5ea0fac2c10669 0x72e15582a90396 0x11820cec05f0339)) (q (w 0xcbc103422b8262 0x8606680208467 0x65a066c25501dd 0x75406640ef8332) (w 0x65e04d8462819b 0x11f20eac2890529 0x36c094803b0026 0x47c05d8109020a))) (q (q (w 0xee05280f908f2 0xec05d80cf0209 0x42201dc0a501f2 0x2f407c803b0006) (w 0xee04d8289014a 0xf741d082cf05ed 0x2f60d4835e8177 0x852067c2e90639)) (q (w 0x1660b781f300b2 0x37406d848b0545 0x6a60b782a081b7 0x17c038426b8512) (w 0x9be1a2833080e3 0xd5a147c16f0429 0x34416f42918472 0xd92068c30d0622)))))) (q (q (q (q (q (w 0xd9a14ac34104a6 0x95423342a18722 0x66413a42a584a6 0xe64057419984ee) (w 0x73c01a42bb8706 0x47c19482a2806b 0x2f60d380bc839f 0xefa084c09b0211)) (q (w 0xde2160c24d0492 0x3e40a442d98676 0x9404d80c08293 0xb7e15882a885b7) (w 0x119a17ac02500e1 0x2940ce42f785a6 0xc2e1b1812085fb 0xab2143c093050d))) (q (q (w 0x21c039431d82d2 0x184109432d8046 0xd5e25984908683 0x35c149435f80be) (w 0x5bc06440d381a6 0x5d403184be8193 0xde619d835086db 0xe1e0d983830731)) (q (w 0x119a1c4c16f09b1 0x412166c2cf059a 0xbcc1b242cf81f6 0x87c13f436584a2) (w 0x94c108427f84be 0x79a108c16f03e2 0x5d426441e78612 0x89c1a740a7814e)))) (q (q (q (w 0x97c10d4309867a 0xe2e04484728437 0x17c006800b0931 0x27e04c809e801b) (w 0xdb21c6c06306f9 0x77c13940ab8156 0xe3e132815086db 0x3a41c281750429)) (q (w 0x3e404a83768723 0x4a41b443778136 0xe3c22143938686 0xc21cdc42d086e) (w 0xa0c04181e903da 0xb3e09a82ce8063 0xb7a020c0610081 0x5341b842df85f6))) (q (q (w 0x10a40a8841c829b 0xea626a842886e3 0x101c20082df07fd 0xcfc09743af87fa) (w 0xcfe26183f6825f 0x6ca1b8c371084d 0xba41b940138026 0x10641c7840a8367)) (q (w 0xec61788366871f 0xcd20f4c1e90505 0x17c03742b98572 0x7a613181e8866b) (w 0x98e17082bd0531 0xa8e17680a90545 0xab2176c2d105ed 0x23405f42ad85d2))))) (q (q (q (q (w 0xab60b482ac817f 0x12b2073c4b501cd 0xdda02ec05d02ea 0x73419b40998132) (w 0xf0a0bac34506de 0x48a0e6c10b0456 0xb8c18f422b8296 0xbde158829885c7)) (q (w 0x542180c3010929 0x264082431f848e 0x5d60ba83008133 0x10204ac0950209) (w 0x2a406d404181fe 0x1060f980408153 0x36e15982ff0551 0xea207fc09b0399))) (q (q (w 0xfca0e6c247049e 0xa72180c0890952 0x8b2172c2e502ca 0xe92116c25303e2) (w 0x59a099c1330272 0x8ac1fb43378346 0xba418e835e86df 0x10218ec05f0542)) (q (w 0x6c00f82bb00f2 0x1c4037846b01be 0x17c07c8149023e 0xdbc14f83f50083) (w 0xab40f040798166 0x118c01f8040855b 0x102201fc05f01f2 0x1e4038803f05ea)))) (q (q (q (w 0x85a01fc36f053e 0x56031811f002a 0x64a020c1c7055d 0x6ec00c407182ca) (w 0x6610b81e102e2 0xfe1fa804d007d 0x78410980e30895 0x7cc1a040198032)) (q (w 0x9dc093838080f3 0x1ec237411f8332 0x5140508478824f 0xdf4093811e8143) (w 0x3e4127801900c6 0x137a00cc04900a2 0x10c1e7406380c6 0xe0a093c0ff074e))) (q (q (w 0xbda0b8c04900a2 0x5c409941bb85c2 0x64c0fc826e8267 0x5c603f814f0236) (w 0x71e15781c902f5 0x72617d8345022e 0x786044804d0951 0x115c1fe8131024d)) (q (w 0x64c11f81f902ee 0x53c08d807f07e6 0xdcc18a80c482ef 0x64c11f826708a2) (w 0x1fc08d817701e6 0x4fc1fa4177829e 0x115c11f819284cf 0x53c03f811b04ce)))))))) (q (q (q (q (q (q (q (w 0xcc208dc40100ff 0xfca137c19303f2 0x5741e442bb83c2 0x81e19782c9040e) (w 0x28423180630265 0x70c1ac413381f2 0x49c237832f0652 0xd72093c09b0486)) (q (w 0x49c09884c1040e 0x49e12180ff0086 0x33c24441c387fa 0xb0c21083cd04d6) (w 0x55a067c41f0812 0x5240a080910226 0x3f423e411381f2 0xe3c04d839a840f))) (q (q (w 0xd34026846b0216 0x90c22b813106c2 0xb0e121845b07ea 0xbde052816f0935) (w 0x10f407fc04d01fd 0x4c409683f4862b 0xcfc121845b08ae 0x12b40a081b2825b)) (q (w 0xc6a0d9c05f06be 0x34c0a94341860a 0x754237813702be 0x85a069c2890136) (w 0x4de02f81b3048e 0x54e10581c907fd 0x111c07081b90175 0x241be826b0996)))) (q (q (q (w 0x42c195803d01f6 0xb241ad813108de 0x26c05381d50526 0x54c1fe83610512) (w 0x26183811b07e6 0x112a01ec14103c9 0x32422684470232 0x103c105841b081a)) (q (w 0x640cb403b8076 0x661838413088a 0x9cc0ec81d30315 0x47c03b807d045a) (w 0x414003838506fa 0x3e400a807908d6 0x40c01f8018800f 0x5401f8438802b))) (q (q (w 0x34a00ac1030076 0x9ac19581f105e6 0x7641d14019888e 0x7c41798395036e) (w 0x1134223826b0026 0x82c20d840d02de 0x93c00c403b8512 0xec183834d080e)) (q (w 0x78401f84128033 0x541fd80190206 0x4e404f40158012 0x1e400381330726) (w 0x1e12780f90142 0x111c02a84c70895 0x10b400cc24f089a 0xfc21d4007800e))))) (q (q (q (q (w 0x10dc2088443000e 0x1e0818009002a 0x33c05b80f707d9 0x93c199839f007e) (w 0xfec0048007080e 0x2611b8278800f 0x40c03f401583b2 0x3dc01780368077)) (q (w 0x5dc203403787d6 0x1dc03f842880ef 0x1dc01d840680ef 0x1e40a180988077) (w 0xfda03bc0f900c6 0x119409880770246 0x2e419c83690282 0x119203bc03b049e))) (q (q (w 0xda03bc07704ce 0x91411f81930116 0x9d413981d1010a 0xec1278077045e) (w 0x1e1fd800707e6 0xba422c40378802 0xe140eb4077861a 0x11ac03180510092)) (q (w 0x1dc1fb804981f2 0xd140a682490262 0xb2409f81cd048e 0xdc239840708a2) (w 0x4c4024405187e6 0x12613a824904f2 0x99a031c15107ed 0x9d412380630092)))) (q (q (q (w 0xdc028822f080e 0x91c1b6403787e6 0xde04480368093 0xdcc1748155061d) (w 0x8bc0244051829e 0xd741ad82c900a2 0xdc0038401068a 0x11cc2004037880e)) (q (w 0x1c01b8089049e 0x12bc1918446800f 0x12608683f4806f 0x672003c00707f5) (w 0x77400440518616 0x18e0f982148013 0x85a03bc26d000d 0x111c0b783270026))) (q (q (w 0x1fe07880c280f3 0x7c41cb8365077d 0x1e622380790646 0x2d2030c0610719) (w 0x9ac26583a301c2 0xdf403080628117 0x60c0b0815f0582 0x1002030c16f0156)) (q (w 0x60410b406382e2 0xdf400a82c104ee 0x1cc0068003008a 0xe044805f00de) (w 0x101a006c47300c5 0xc03b80b300f2 0xffa006c00d0332 0x10ba006c00d007e)))))) (q (q (q (q (q (w 0xecc0094045863e 0x1d410780e9000a 0x62c1cb804d00de 0x24124824d0582) (w 0x1dc0598177008a 0xd341b884070006 0x3412782470006 0x2241cf803f07fe)) (q (w 0xa740f480708007 0xb841ac83470122 0x5bc1bf40058486 0xfcc0e183f48013) (w 0xe7c0038005000e 0xb0c1c4841a800b 0x3620a80030822 0x4e1a68137071d))) (q (q (w 0xa0c0e884e10531 0xdc17582470122 0x5bc00680130836 0x141628413082a) (w 0x3600382430666 0x110a009c3150845 0xa0a022c429024e 0xdc1c4824707e2)) (q (w 0x74400981e3008a 0xc0b782c30912 0x3fc21d40138486 0x90c00280130842) (w 0xa6a003c00d000e 0x1c1ff800902ba 0x341998005058a 0xc1fd4005873e)))) (q (q (q (w 0xdbc07981128007 0x361cf83f4800f 0x1e0018005000e 0x4b42008389080d) (w 0x1e00383fd0006 0xe1a008c01f0021 0x101a009c16f00b2 0x12b2001c003025a)) (q (w 0x52401bc44d06c6 0x61a022c16f00be 0xe8c1bd81db003e 0xd9c06f80ad072a) (w 0xa540d482a70642 0x100417580cd00ba 0x5bc02c8003008a 0xd7a001c2630166))) (q (q (w 0x3201bc05f006e 0xffc00280070006 0xfea001c39f007e 0x105a002c3f50576) (w 0x10fa003c0030446 0x1c1118003024e 0x88c2124007800a 0xe7c0018005000e)) (q (w 0xd0c0a18368800b 0x7dc10f8218800f 0x1cc02b8186807f 0x15e00183f8808b) (w 0x17600182230805 0x7dc10f80530999 0x30203bc3f900c7 0x26c01284a101b2))))) (q (q (q (q (w 0x1741cf807680f3 0x1de0e2817c80bb 0x84a04ac13b0129 0xe84114828b00b6) (w 0x1c17780e305da 0xcec25c8449095e 0x83408e400785a6 0xa2c1d280fd025e)) (q (w 0xefc1dd83b105b2 0x1c12a8227035a 0x1e16981a10676 0x31202dc49d07e5) (w 0x39c258409981e6 0x2861a4826e813f 0xcc2053c46b07ed 0x7ec0c940ab8672))) (q (q (w 0x2d60be803e815b 0xb9a05bc2ed0619 0x19205cc2990796 0x1961578179015a) (w 0x5ea056c4e10539 0x1404f84b101b6 0x82c00184030572 0x5a423b829c813f)) (q (w 0xce411a84aa8177 0x53c1ed83750746 0x91c1b7806105f2 0xe2c0df82e90612) (w 0x77c189830d01ba 0x3b2030c3610596 0x62c0128023075a 0x91c1388235008a)))) (q (q (q (w 0xc8404e8256808b 0xfe40fb80450956 0x84184836100c2 0xc3406e838b037e) (w 0x18616581df0626 0x13141fc81f70089 0xc240308407049e 0x3741c581bf0042)) (q (w 0xb2c0ef8313061a 0x95a022c40507fa 0xe2c24f806185a2 0xfe40fb83310672) (w 0x1c405640c1880a 0x472056c1b1037e 0x6c03584d3040e 0xa740ae8189003e))) (q (q (w 0xd4c16482d30196 0x304118830904f2 0xdbc056833906c2 0xfe40fb83310692) (w 0x77c1c58405008a 0x30e11881008183 0x18418980dd0619 0x77c05680c10186)) (q (w 0xd241b084050716 0x1141fc81f70662 0x1c6038829c80c3 0xd3c1f582c9005e) (w 0x214138808d0106 0x125c19a402f848e 0xce41a4802f04f2 0xb24038402f8662))))))) (q (q (q (q (q (q (w 0xffc038c30d05fe 0x7e41ba828f05d2 0x17c017832f03de 0x77c136822500d2) (w 0x82c0228247022a 0x184199838b029e 0x282017c40506de 0x1c2041c191031e)) (q (w 0xbdc1f9407185d2 0x100c15982bf07fe 0x2e41b78061005e 0x2da017c307008a) (w 0xbac2678143028a 0x186203840507fe 0xc0c17380bb055d 0xcc41a58191031e))) (q (q (w 0x9441fc81f700c2 0xbc203824b049e 0xdbc0ef8307008a 0x22402d402f8716) (w 0xaac10e82b500aa 0x91c1838065096a 0xfe40fb802f05ca 0x1161c58407049e)) (q (w 0xa841d581290739 0x1ac076800d08d6 0x2fc0c4800f00da 0x68416a819f090e) (w 0xc44068830d0152 0xbc1a6836f03be 0xe2c128824b051a 0x101c02283ff05d6)))) (q (q (q (w 0x27c0a78174808b 0x7202dc26907f2 0xa8c18682cd0286 0x77c1ff828905d6) (w 0x101c128824b06de 0xbc02d804507fa 0xb3200ec3070716 0xd9c1868143028a)) (q (w 0x11e400580ae80c3 0x61c059800d0732 0x6540b482c70052 0xd8c03282af0552) (w 0xccc03082e905e2 0x944125836f03be 0xce414f804507fa 0xfe40fb801d0662))) (q (q (w 0xc1c02d8407049e 0x100a005c02f0716 0x93c1fc800b0442 0xc1c017805b080e) (w 0x88c1fd400b8716 0x11c23e401d8016 0x2540518135009e 0x1e425084830212)) (q (w 0xa607c80250136 0x1dc017c0910975 0x69414040458432 0x2140e8827e80b7) (w 0xad41f984a9001e 0x57425e83fd0172 0x8bc10182010086 0x87c098840506a6))))) (q (q (q (q (w 0xc1c1cf800b07f6 0x1860fb83310672 0x1960c882590169 0xd2c022c25d0089) (w 0x2c1fd821f00ca 0x7dc030833103ee 0x91c2684061873e 0xc8c19d8213080e)) (q (w 0x1e003836e80cb 0xd4c117845d080e 0x43c0ff800b07f6 0xb2425e83fd053a) (w 0x1841fc813106a2 0x192035c39f080a 0x101c26183f700be 0xe7c202806b0676))) (q (q (w 0x40c024806107f2 0xd4c00383508093 0x1014203833b097a 0x4f400e84030006) (w 0xc202804907ea 0xcfa003c01d0806 0x186003816f026e 0xb2c1fe808300e1)) (q (w 0x8f40c94065861a 0x2440b1406b8482 0xd4c0fe80aa80db 0x8bc0358261050a) (w 0xc202813d00da 0x714020406b8122 0xabc17480648083 0x1ac0e8804102f6)))) (q (q (q (w 0x2c1fd806107fe 0x1014105804907ea 0x1c00e84030006 0x12425283f4800f) (w 0x740318404803b 0xfe4024800b07f6 0x494037400b800e 0xfe40058066803b)) (q (w 0x1342514007800e 0xd4a005c22f027a 0x7b4143404180f6 0x7c00d80128093) (w 0x6e0f582e28027 0xa6a030c1ed005d 0x3dc01c40638562 0x12c08f4065811e))) (q (q (w 0x1c0dd84008097 0x1c2004067880a 0x13240cd845480d7 0x1de00383ae80e3) (w 0x5fa009c0250025 0x16c25d4045808a 0x1f4236405b84be 0x8bc020407b80f6)) (q (w 0x14602f80508083 0x41c09e823908e1 0x600083f480fb 0x81202dc09100b5) (w 0x5bc01b4083865e 0x21608783f4806f 0x14a046c11107e9 0x15410d40538206)))))) (q (q (q (q (q (w 0x256156821680ab 0x17c0528051039d 0x7c1e9804a80a3 0x5603a806f002a) (w 0x64a00fc08107d5 0x2025c25904b6 0x87c017406f83aa 0xa3403d8076805f)) (q (w 0xff4014808480eb 0x1cc17a804300ea 0x17c1f982f7004a 0x8c0c4402987f2) (w 0x12413e83eb03a2 0xa64164834f045e 0xcec0ae804b043e 0x126203816500d6))) (q (q (w 0x7dc10f8045007d 0x124202403f84ba 0xfa022c06b028e 0xfe022806b05be) (w 0x57400781d1005d 0x1ac01f82bd07e6 0x59c10f805a805f 0x7d4201402f805e)) (q (w 0xc2001c003000a 0x2540a082470122 0x1a41ff82b7063a 0xfdc035805f006e) (w 0x69c1fb802907f2 0xbc1fc8003080a 0xfca001c16500d6 0xa002c3ff0012)))) (q (q (q (w 0x1b420340038456 0x69c0d180030053 0xaf415880048007 0xffa002c15d00d6) (w 0xdfc0b4816f0556 0xfe4002815d07e6 0x140358099005e 0xc0b3802f07f2)) (q (w 0x16079806a8007 0x59c19b818d0681 0xdac164806b000a 0xfcc1fe815d07fe) (w 0xff40ae83ff00de 0xc1fd83f904d2 0xe9c1f94005880a 0x6c0988267056e))) (q (q (w 0xfac0ae80f7017a 0x1ac0028167005a 0xc1fd83fd02ba 0x31c0c24005880a) (w 0x5a41f5837f07e6 0x57403582ab005a 0xb7200dc00307f6 0xa5c167807901ae)) (q (w 0xb404d83a708f6 0x6c15b83f30002 0xff40ae800700d6 0xbe00183fb000a) (w 0x214044801701d5 0xc1fd807d00fe 0xfec0ae802d07d6 0xffc03783f30006))))) (q (q (q (q (w 0xfec0ae8005005e 0xfaa002c3fd0006 0x9c0d5802d00ca 0x1ac0598167066e) (w 0xbe00183fb02ba 0x5bc1ff82b70395 0x23c01c8017030a 0x1ac01783f301e6)) (q (w 0xb41f581ab066e 0x59c00183fb02ba 0x1aa002c0050416 0x6a017c00501aa) (w 0x6e002806b0562 0x13404681310521 0xc1fd80430592 0xc11c83fa8063))) (q (q (w 0xdc0558352806f 0xde0fb808d0262 0x8c419e81c10065 0x13c1c283d70316) (w 0x5cc0ec8037008e 0xdfc00783f902da 0xa6415e83f30012 0x10c00d83ff0062)) (q (w 0xfec0ae800700d6 0x26002828d0006 0x1ac18082bd0131 0x2400183fb000a) (w 0x135c01a83048013 0xfac0e880f70636 0x9a4013802d001e 0x98c170805707e6)))) (q (q (q (w 0x1ac004840500ce 0xc1fd800502ba 0x52001c02f0806 0x72002c089009a) (w 0x34002804d0112 0xec202805d07f6 0xfca002c40500d6 0xaf41f9400981e6)) (q (w 0x3e15b83f2801b 0x9a00ac0f507e5 0x23c00f401b8166 0x36006829a803b) (w 0x822013c07d0009 0x87c00180530016 0x2e002802707f6 0x4f42368265080d))) (q (q (w 0x14c104822f000a 0x534053402d8006 0x4f4117846d080e 0x14c1048083009a) (w 0xb60018005005a 0x26c0a5800902b1 0x1ac235810b07ee 0x52c0a483f6805f)) (q (w 0x2e00583f90282 0x55c07282db0011 0x2c035802f0262 0xa6c18c829c805f) (w 0xc5c1bc80288063 0x4c414d829d0592 0xbc1fe803102ae 0x1ac00280030016))))))))) (q (q (q (q (w 0xff2005c04d0122 0xc940178355078a 0x9ec026813d020e 0xc016800b045e) (w 0x9c1fd400b800a 0x154039400b8016 0xa0c0158038804f 0x540f680170126)) (q (w 0x9c012802307d6 0xfaa00ac25f00d6 0x5410f808700c2 0x2241fd401580d6) (w 0x740ad4017802a 0x2400a83fb000a 0x4c4095400980d6 0x341fe80ef0012))) (q (q (w 0x8e4105800300d6 0x6d4002801507f6 0xe40d7829c8013 0x7c00d80f7011e) (w 0x1ac00280090002 0x541fd820b0006 0x9d413c81d10016 0xfec0028239002e)) (q (w 0x3c0e58001802a 0x6e4045400980d6 0x124410b836303e2 0x6a40b7805f06ae) (w 0xe441f1400b8512 0x5bc045807103e2 0x3a4196400f80b2 0x6410881e70316)))) (q (q (q (w 0x4c0c380b1001e 0x274008800b07ee 0xffc144800702de 0x41fc80050012) (w 0xbf401e81208013 0x2e02f80a507d2 0x45c26880410465 0x17c001806b000a)) (q (w 0x71c021800107f2 0xbec01282f500e6 0x24035800b07fe 0x2e00083f900be) (w 0xca4007c09d08e9 0x47412a825301c2 0x1c0de82a10242 0x101c028805f000a))) (q (q (w 0x2400083f90016 0xc9c0f8800e8023 0xd8c10b821302d6 0xfe402f8005000e) (w 0x1312003c1450002 0x11ea007c2d70476 0x3c1528021012e 0x5140a180070972)) (q (w 0x2c20380510022 0xfe4002800906de 0xffa002c3fd0002 0x8ac1fb82f700c6) (w 0x41fc8005001a 0x6b0006 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885780 : (runProg 5 (evenMask 217) (s1885780,get4 s1885780 0) p1885780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h12 h14 h28 h36 h44 h52 h58 h59 h64 h78 h79 h81 h92 h96 h100 h106 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u93 := (R u85 (R u81 Z1069 81) 85)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1885780 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R u106 Z2164 106) u122 122),(R u81 Z4010 81),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R u14 Z695 14) u142 142),(R Z2484 u128 128),(R (R u14 Z695 14) u142 142),(R (R u14 Z695 14) u142 142)⟩,⟨(R Z1256 u17 17),(R (R Z2855 u87 87) u117 117),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R u36 Z1825 36),Z3323,(R u36 Z1825 36),(R u36 Z1825 36)⟩⟩,⟨⟨(R u12 Z158 12),(R u106 Z2252 106),Z4043,(R u12 Z158 12)⟩,⟨Z941,(R (R (R Z2615 u52 52) u59 59) u179 179),Z941,Z941⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2923 57),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1913 37),Z3521,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R Z429 u137 137),(R u106 Z2366 106),Z4146,(R Z429 u137 137)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2691,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1553,(R u57 Z3117 57),Z1553,Z1553⟩,⟨(R u37 Z1974 37),Z3666,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨Z528,Z2416,Z528,Z528⟩,⟨(R u21 Z1142 21),Z2790,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u36 Z1728 36),Z3211,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R u36 Z2029 36),Z3824,(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R u106 Z2169 106) u122 122),Z4017,(R u1 Z44 1)⟩,⟨(R u14 (R u12 Z790 12) 14),(R u57 Z2490 57),(R u14 (R u12 Z790 12) 14),(R u14 (R u12 Z790 12) 14)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2869,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3375,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164)⟩⟩,⟨⟨(R Z270 u5 5),(R u37 Z2281 37),Z4049,(R Z270 u5 5)⟩,⟨Z954,(R (R (R Z2642 u83 83) u113 113) u123 123),Z954,Z954⟩,⟨(R u21 Z1449 21),(R u57 Z2927 57),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u101 Z1937 101),Z3545,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u14 Z465 14),Z2383,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u21 Z1046 21),Z2753,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z1577 u15 15) u32 32),(R u121 Z3143 121),(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u101 Z1995 101),Z3697,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R u79 Z2427 79),(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨Z1195,Z2806,Z1195,Z1195⟩,⟨Z1765,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1765,Z1765⟩,⟨Z2045,Z3868,Z2045,Z2045⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4026,(R u1 Z102 1)⟩,⟨(R u96 (R u79 Z813 79) 96),(R (R (R Z2562 u52 52) u58 58) u178 178),(R u96 (R u79 Z813 79) 96),(R u96 (R u79 Z813 79) 96)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R u101 Z1895 101),Z3488,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u69 69) u87 87),Z2332,Z4125,(R (R (R Z349 u67 67) u69 69) u87 87)⟩,⟨(R Z962 u17 17),Z2674,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1500,(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123),Z1500,Z1500⟩,⟨Z1958,Z3610,Z1958,Z1958⟩⟩,⟨⟨(R u14 Z476 14),Z2390,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u21 Z1080 21),Z2767,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u79 Z1598 79),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2011,Z3810,Z2011,Z2011⟩⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2439,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R u96 Z1225 96),Z2815,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u36 Z1774 36),(R (R Z3260 u123 123) u128 128),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u57 Z2076 57),Z3910,(R u57 Z2076 57),(R u57 Z2076 57)⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z2217 u123 123),Z4032,(R u12 Z149 12)⟩,⟨Z897,(R (R (R Z2589 u82 82) u113 113) u122 122),Z897,Z897⟩,⟨Z1358,Z2898,Z1358,Z1358⟩,⟨(R u37 Z1907 37),Z3505,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z405,(R u14 Z2345 14),Z4134,Z405⟩,⟨Z1001,Z2682,Z1001,Z1001⟩,⟨(R u14 Z1517 14),Z3105,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u37 Z1969 37),Z3651,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u12 Z516 12),Z2409,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u21 Z1130 21),Z2771,(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z3205 u122 122) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R u36 Z2022 36),Z3818,(R u36 Z2022 36),(R u36 Z2022 36)⟩⟩,⟨⟨(R u14 Z674 14),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u57 Z1239 57),(R Z2832 u53 53),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1808,Z3318,Z1808,Z1808⟩,⟨(R u121 (R u106 Z2096 106) 121),(R u81 Z3998 81),(R u121 (R u106 Z2096 106) 121),(R u121 (R u106 Z2096 106) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R u106 Z2166 106) u122 122),(R u81 Z4012 81),(R u1 Z37 1)⟩,⟨(R u79 Z775 79),(R Z2485 u128 128),(R u79 Z775 79),(R u79 Z775 79)⟩,⟨Z1288,(R (R Z2856 u87 87) u117 117),Z1288,Z1288⟩,⟨(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3325,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u106 Z2261 106),Z4046,(R u36 (R u12 Z159 12) 36)⟩,⟨Z944,(R (R (R Z2616 u52 52) u59 59) u179 179),Z944,Z944⟩,⟨(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123),(R u57 Z2924 57),(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123),(R (R (R (R Z1389 u83 83) u89 89) u92 92) u123 123)⟩,⟨(R u101 Z1932 101),Z3522,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z459,(R u106 Z2367 106),Z4147,Z459⟩,⟨(R (R (R Z1036 u82 82) u83 83) u92 92),(R Z2697 u100 100),(R (R (R Z1036 u82 82) u83 83) u92 92),(R (R (R Z1036 u82 82) u83 83) u92 92)⟩,⟨Z1566,(R u57 Z3118 57),Z1566,Z1566⟩,⟨(R Z1983 u167 167),Z3668,(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩,⟨⟨Z532,(R u79 Z2417 79),Z532,Z532⟩,⟨(R u21 Z1144 21),Z2793,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R (R Z1737 u33 33) u42 42),Z3231,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R u36 Z2030 36),Z3825,(R u36 Z2030 36),(R u36 Z2030 36)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2170,Z4018,(R u1 Z91 1)⟩,⟨(R u14 Z792 14),(R (R (R Z2511 u17 17) u33 33) u53 53),(R u14 Z792 14),(R u14 Z792 14)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2875,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3384,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86),(R u37 Z2291 37),Z4055,(R (R (R (R Z298 u66 66) u69 69) u78 78) u86 86)⟩,⟨Z956,(R (R (R Z2644 u83 83) u113 113) u123 123),Z956,Z956⟩,⟨(R u21 Z1456 21),(R u57 Z2928 57),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u101 Z1938 101),Z3546,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z2385,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2764,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u96 (R u79 Z1585 79) 96),(R (R Z3155 u93 93) u117 117),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u101 Z1996 101),Z3752,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u12 Z570 12),(R u79 Z2428 79),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1201,Z2811,Z1201,Z1201⟩,⟨(R u36 Z1770 36),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2053,(R u81 Z3899 81),Z2053,Z2053⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4027,(R u1 Z103 1)⟩,⟨(R u96 Z823 96),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R (R Z1340 u82 82) u92 92) u122 122),(R (R (R Z1340 u82 82) u92 92) u122 122)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3491,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨(R Z375 u136 136),(R u14 Z2333 14),Z4131,(R Z375 u136 136)⟩,⟨Z989,Z2675,Z989,Z989⟩,⟨(R u14 Z1506 14),Z3052,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u37 Z1959 37),Z3613,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R (R (R (R Z506 u66 66) u73 73) u76 76) u78 78),Z2394,(R (R (R (R Z506 u66 66) u73 73) u76 76) u78 78),(R (R (R (R Z506 u66 66) u73 73) u76 76) u78 78)⟩,⟨(R u21 Z1081 21),Z2768,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u96 (R Z1653 u92 92) 96),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u96 (R Z1653 u92 92) 96),(R u96 (R Z1653 u92 92) 96)⟩,⟨(R u36 Z2016 36),Z3811,(R u36 Z2016 36),(R u36 Z2016 36)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R u96 Z1226 96),Z2823,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u36 Z1775 36),(R (R Z3262 u123 123) u128 128),(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R u57 Z2080 57),(R u81 Z3982 81),(R u57 Z2080 57),(R u57 Z2080 57)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R Z2219 u123 123),Z4033,(R u36 (R u12 Z150 12) 36)⟩,⟨Z898,(R (R (R Z2591 u82 82) u113 113) u122 122),Z898,Z898⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2909 u128 128),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1908 37),Z3506,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u1 Z408 1),(R u14 Z2349 14),Z4141,(R u1 Z408 1)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2684,(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1518,(R u57 Z3106 57),Z1518,Z1518⟩,⟨(R u37 Z1970 37),Z3661,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R u12 Z520 12),Z2413,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u21 Z1131 21),(R Z2776 u53 53),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R Z3206 u122 122) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨(R u36 Z2023 36),Z3820,(R u36 Z2023 36),(R u36 Z2023 36)⟩⟩,⟨⟨(R u14 Z683 14),Z2474,(R u14 Z683 14),(R u14 Z683 14)⟩,⟨(R u57 Z1242 57),Z2837,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),Z3319,(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩,⟨(R u121 Z2102 121),(R u81 Z4000 81),(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R u106 Z2167 106) u122 122),(R u81 Z4014 81),(R u1 Z38 1)⟩,⟨Z777,(R Z2486 u128 128),Z777,Z777⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2858 u87 87) u117 117),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3327,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z2274 u76 76) u100 100),Z4047,(R u36 (R u12 Z161 12) 36)⟩,⟨Z945,(R (R (R Z2618 u52 52) u59 59) u179 179),Z945,Z945⟩,⟨(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123),(R u57 Z2925 57),(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123),(R (R (R (R Z1391 u83 83) u89 89) u92 92) u123 123)⟩,⟨(R u101 Z1933 101),Z3524,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R u106 Z2372 106),Z4153,(R u14 (R u12 Z460 12) 14)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u92 92),(R Z2698 u100 100),(R (R (R Z1037 u82 82) u83 83) u92 92),(R (R (R Z1037 u82 82) u83 83) u92 92)⟩,⟨Z1571,(R u121 Z3132 121),Z1571,Z1571⟩,⟨(R u101 Z1985 101),Z3670,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R Z538 u15 15),(R u79 Z2418 79),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨Z1182,Z2796,Z1182,Z1182⟩,⟨(R u106 Z1755 106),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2031,Z3854,Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z2183,Z4024,(R u1 Z92 1)⟩,⟨(R u12 Z795 12),Z2541,(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1336 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u101 Z1889 101),Z3427,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z2299 u173 173),Z4057,(R (R Z326 u5 5) u15 15)⟩,⟨(R Z957 u17 17),(R (R Z2645 u83 83) u123 123),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u21 Z1458 21),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u101 Z1940 101),Z3551,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z2387,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u21 Z1077 21),Z2765,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u96 Z1586 96),Z3158,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u101 Z1998 101),Z3756,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R u12 Z576 12),Z2435,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R Z1203 u32 32),Z2813,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u36 Z1771 36),(R (R Z3258 u123 123) u128 128),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2057,Z3901,Z2057,Z2057⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4030,(R u1 Z104 1)⟩,⟨Z894,(R (R (R Z2565 u52 52) u58 58) u178 178),Z894,Z894⟩,⟨Z1341,Z2886,Z1341,Z1341⟩,⟨Z1905,Z3500,Z1905,Z1905⟩⟩,⟨⟨Z402,Z2343,Z4132,Z402⟩,⟨Z992,Z2677,Z992,Z992⟩,⟨Z1507,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z1507,Z1507⟩,⟨(R u37 Z1960 37),Z3641,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z512,Z2399,Z512,Z512⟩,⟨(R u21 Z1083 21),Z2769,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R Z3183 u58 58) u190 190),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨(R u36 Z2017 36),Z3816,(R u36 Z2017 36),(R u36 Z2017 36)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z1227,(R Z2829 u53 53),Z1227,Z1227⟩,⟨Z1785,(R Z3263 u123 123),Z1785,Z1785⟩,⟨(R (R Z2086 u33 33) u42 42),(R u81 Z3984 81),(R (R Z2086 u33 33) u42 42),(R (R Z2086 u33 33) u42 42)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z2222 u123 123),Z4034,(R u12 Z155 12)⟩,⟨Z899,(R (R (R Z2592 u82 82) u113 113) u122 122),Z899,Z899⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2910 u128 128),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1910 37),Z3517,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R u1 Z414 1),(R u106 Z2356 106),Z4144,(R u1 Z414 1)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2686,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u14 Z1519 14),(R u57 Z3111 57),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u37 Z1971 37),Z3663,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u12 Z521 12),Z2414,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u21 Z1133 21),(R Z2777 u53 53),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1712,(R (R Z3207 u122 122) u128 128),Z1712,Z1712⟩,⟨Z2025,Z3821,Z2025,Z2025⟩⟩,⟨⟨(R u14 Z684 14),(R Z2482 u128 128),(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u57 Z1248 57),Z2840,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),Z3321,(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩,⟨(R u106 Z2144 106),(R u81 Z4002 81),(R u106 Z2144 106),(R u106 Z2144 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R u106 Z2168 106) u122 122),(R u81 Z4016 81),(R u1 Z43 1)⟩,⟨(R u14 (R u12 Z788 12) 14),(R Z2487 u128 128),(R u14 (R u12 Z788 12) 14),(R u14 (R u12 Z788 12) 14)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2859,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3328,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164)⟩⟩,⟨⟨(R (R (R (R Z191 u66 66) u67 67) u76 76) u100 100),(R u37 Z2278 37),Z4048,(R (R (R (R Z191 u66 66) u67 67) u76 76) u100 100)⟩,⟨Z946,(R (R (R Z2619 u52 52) u59 59) u179 179),Z946,Z946⟩,⟨(R (R (R Z1392 u83 83) u92 92) u123 123),(R u57 Z2926 57),(R (R (R Z1392 u83 83) u92 92) u123 123),(R (R (R Z1392 u83 83) u92 92) u123 123)⟩,⟨(R u101 Z1936 101),Z3525,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u12 Z462 12),Z2382,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R (R Z1038 u82 82) u83 83),(R Z2699 u100 100),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R (R Z1574 u15 15) u32 32),(R u121 Z3137 121),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u101 Z1987 101),Z3689,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨(R u79 Z557 79),(R u79 Z2424 79),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1189,(R (R Z2803 u86 86) u117 117),Z1189,Z1189⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨Z2035,Z3866,Z2035,Z2035⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z2188,Z4025,(R u1 Z99 1)⟩,⟨(R u96 (R u79 Z811 79) 96),Z2560,(R u96 (R u79 Z811 79) 96),(R u96 (R u79 Z811 79) 96)⟩,⟨(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122),(R (R (R (R Z1338 u82 82) u89 89) u92 92) u122 122)⟩,⟨(R u101 Z1891 101),Z3430,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u79 Z335 79),Z2329,Z4061,(R u79 Z335 79)⟩,⟨(R Z959 u17 17),(R (R (R Z2646 u83 83) u113 113) u123 123),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u21 Z1462 21),(R u121 Z2940 121),(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R u101 Z1941 101),Z3557,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨(R u12 Z473 12),Z2388,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u21 Z1078 21),Z2766,(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u101 Z2000 101),Z3769,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2437,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R Z1206 u32 32),Z2814,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u36 Z1773 36),(R (R Z3259 u123 123) u128 128),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2064,Z3908,Z2064,Z2064⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z2195 u44 44) u59 59) u171 171),Z4031,Z141⟩,⟨Z896,(R (R (R Z2567 u52 52) u58 58) u178 178),Z896,Z896⟩,⟨Z1353,Z2897,Z1353,Z1353⟩,⟨(R u37 Z1906 37),Z3501,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z403,(R u14 Z2344 14),Z4133,Z403⟩,⟨Z995,Z2680,Z995,Z995⟩,⟨(R u14 Z1510 14),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u37 Z1961 37),Z3644,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R u12 Z515 12),(R Z2408 u15 15),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u21 Z1085 21),Z2770,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2019,Z3817,Z2019,Z2019⟩⟩,⟨⟨(R u14 Z672 14),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u96 Z1228 96),(R Z2830 u53 53),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z1791 u33 33),Z3317,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u121 (R u106 Z2093 106) 121),(R u81 Z3986 81),(R u121 (R u106 Z2093 106) 121),(R u121 (R u106 Z2093 106) 121)⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),(R u106 Z2250 106),Z4042,(R u36 (R u12 Z156 12) 36)⟩,⟨(R Z906 u17 17),Z2594,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2911 u128 128),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨(R u37 Z1911 37),Z3519,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R u1 Z415 1),(R u106 Z2361 106),Z4145,(R u1 Z415 1)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2688,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1539 96),(R u57 Z3112 57),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u37 Z1972 37),Z3665,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R u12 Z522 12),(R u79 Z2415 79),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u21 Z1140 21),(R Z2778 u53 53),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u36 Z1724 36),(R (R Z3210 u122 122) u128 128),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u36 Z2028 36),Z3823,(R u36 Z2028 36),(R u36 Z2028 36)⟩⟩,⟨⟨(R u14 Z689 14),Z2483,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u57 Z1251 57),Z2849,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z3322,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨(R u106 Z2158 106),(R u81 Z4004 81),(R u106 Z2158 106),(R u106 Z2158 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885780 ok1885780)
