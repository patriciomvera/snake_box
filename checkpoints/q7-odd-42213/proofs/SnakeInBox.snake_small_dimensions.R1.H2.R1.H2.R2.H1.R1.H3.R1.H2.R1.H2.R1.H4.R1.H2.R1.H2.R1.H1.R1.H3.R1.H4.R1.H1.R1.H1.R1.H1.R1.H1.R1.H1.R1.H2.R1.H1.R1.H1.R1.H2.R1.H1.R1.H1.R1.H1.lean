import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3342673) (lf 155655) (lf 155655)) (node (lf 10920940892388331929636) (lf 17046683755) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 8412670172896167502018) (lf 130307497435301)) (node (node (lf 11342585993) (lf 3391869) (lf 11342585993) (lf 11342585993)) (lf 35737416622097) (lf 5436448781) (lf 16040714415)) (node (node (lf 14429642899) (lf 15436374118) (lf 14429642899) (lf 14429642899)) (lf 1107989974220062870) (lf 22817710100) (lf 139105067180253)) (node (node (lf 303139) (lf 13423370312) (lf 303139) (lf 303139)) (lf 11732696719620923932718) (lf 139103053652125) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (lf 876591) (lf 127008023060679) (lf 1108016365720846534)) (node (node (lf 112711552835717) (lf 13087408144) (lf 112711552835717) (lf 112711552835717)) (lf 12953460909) (lf 6376005711) (lf 203417839222834)) (node (node (lf 1769622) (lf 116559507521576) (lf 1769622) (lf 1769622)) (lf 1548349) (lf 9076798002144061571270) (lf 1148555360443678910)) (node (node (lf 88253503491431971867082756) (lf 117661166649416) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 17114325175) (lf 15101321435) (lf 3227955))) (node (node (node (lf 2617434119) (lf 3506533) (lf 2617434119) (lf 2617434119)) (lf 11879686309) (lf 57729796874309) (lf 1941739)) (node (node (lf 82209907429036952849055752) (lf 13087506460) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12148170899) (lf 53331750412361) (lf 17114783975)) (node (node (lf 1286173) (lf 125356405981236) (lf 1286173) (lf 1286173)) (lf 95507501207548606221221916) (lf 136903762026697) (lf 3449251)) (node (node (lf 30239724216359) (lf 138552693194836) (lf 30239724216359) (lf 30239724216359)) (lf 106115624304816) (lf 53332689952801) (lf 3326269))) (node (node (node (lf 22541129293829) (lf 3244399) (lf 22541129293829) (lf 22541129293829)) (lf 7449468967) (lf 745549) (lf 15906480301)) (node (node (lf 29139004465171) (lf 12215148598) (lf 29139004465171) (lf 29139004465171)) (lf 12148162724) (lf 123709085556881) (lf 8523833403)) (node (node (lf 10403111055) (lf 15772074038) (lf 10403111055) (lf 10403111055)) (lf 139100905971869) (lf 9224371956933029675162) (lf 3277079)) (node (node (lf 100617059360903) (lf 139653010145376) (lf 100617059360903) (lf 100617059360903)) (lf 46734143692805) (lf 123709823844560) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 139654889193596) (lf 97318121824421) (lf 97318121824421)) (lf 1630279) (lf 1062975421309026468)) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (lf 35737416572945) (lf 14027432133) (lf 140203773255855)) (node (node (lf 12282159239) (lf 2031651) (lf 12282159239) (lf 12282159239)) (lf 8254890043) (lf 990910679573217476) (lf 139105000063164)) (node (node (lf 1351843) (lf 14362894422) (lf 1351843) (lf 1351843)) (lf 140200686117051) (lf 9298154428528259072156) (lf 3408169))) (node (node (node (lf 78582687194285503361908741) (lf 3440993) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1925293) (lf 118211393151111) (lf 1108016365720617126)) (node (node (lf 1171471) (lf 123154966773776) (lf 1171471) (lf 1171471)) (lf 11879653521) (lf 7449862223) (lf 2023603)) (node (node (lf 1269787) (lf 126455112319016) (lf 1269787) (lf 1269787)) (lf 33539064504349) (lf 9076798002144061472918) (lf 9408965512754617893054)) (node (node (lf 95119098552453) (lf 13422649416) (lf 95119098552453) (lf 95119098552453)) (lf 35738356260913) (lf 140202833862863) (lf 3424565))) (node (node (node (lf 10134560903) (lf 3424615) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 12101532526851584983048) (lf 1941613)) (node (node (lf 936845489248256140) (lf 123155772080156) (lf 936845489248256140) (lf 936845489248256140)) (lf 1482805) (lf 53331750395921) (lf 16577781943)) (node (node (lf 85835946946058649289785356) (lf 16644472884) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139101174472891) (lf 15101272265) (lf 3547567)) (node (node (lf 56627600613383) (lf 126458199326806) (lf 56627600613383) (lf 56627600613383)) (lf 12953551024) (lf 1585320401457250336) (lf 3408193))) (node (node (node (lf 9740205138888510980100) (lf 3482023) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702671) (lf 1679555) (lf 139104127393965)) (node (node (lf 46731190509573) (lf 1597603) (lf 46731190509573) (lf 46731190509573)) (lf 34638307680279) (lf 15101206673) (lf 16980599003)) (node (node (lf 104463940632718) (lf 13087801408) (lf 104463940632718) (lf 104463940632718)) (lf 9298023808194401697948) (lf 139103053766869) (lf 3326235)) (node (node (lf 6715398561535624495238) (lf 16644866148) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97926681079912863791333380) (lf 15504023779) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 47833655336967) (lf 57731273252903)) (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (lf 11879702697) (lf 15906480325) (lf 15973843120)) (node (node (lf 14429642899) (lf 17046683683) (lf 14429642899) (lf 14429642899)) (lf 94905178124558541550665754) (lf 120960776315076) (lf 2089087)) (node (node (lf 1351717) (lf 15436636262) (lf 1351717) (lf 1351717)) (lf 12953575599) (lf 53332690001999) (lf 3522857))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (lf 1053944579064430754) (lf 7896134315035445444742) (lf 57731273269289)) (node (node (lf 13892722831) (lf 138548129792016) (lf 13892722831) (lf 13892722831)) (lf 3691421747) (lf 14966972615) (lf 1859795)) (node (node (lf 10537361555) (lf 139649252048936) (lf 10537361555) (lf 10537361555)) (lf 35738221977629) (lf 14564384981) (lf 3227907)) (node (node (lf 125905424130181) (lf 139651399532616) (lf 125905424130181) (lf 125905424130181)) (lf 11806208975238779502624) (lf 14967070935) (lf 3359031))) (node (node (node (lf 13355835527) (lf 3178857) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 119311039013061) (lf 13429788191944845590572)) (node (node (lf 1543675923) (lf 16644276252) (lf 1543675923) (lf 1543675923)) (lf 11363464594523139899412) (lf 14027448521) (lf 16712122584)) (node (node (lf 103914386186381) (lf 13087719478) (lf 103914386186381) (lf 103914386186381)) (lf 106115557138605) (lf 1794139) (lf 3178765)) (node (node (lf 88859811084653856798556166) (lf 138552827412566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1614019) (lf 123710025212113) (lf 3522881))) (node (node (node (lf 110510650499207) (lf 3539315) (lf 110510650499207) (lf 110510650499207)) (lf 16040452263) (lf 1794255) (lf 69826438291503)) (node (node (lf 10182981046450943836164) (lf 14228414548) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1396149973036711958) (lf 14295916691) (lf 16846119099)) (node (node (lf 122058542596238) (lf 123158187999296) (lf 122058542596238) (lf 122058542596238)) (lf 1564735) (lf 139103322218709) (lf 3211553)) (node (node (lf 1384489) (lf 15772467302) (lf 1384489) (lf 1384489)) (lf 112713432342661) (lf 59930162520101) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3539287) (lf 1089541) (lf 1089541)) (lf 96768366002312) (lf 98531217785703672605851654) (lf 13208364209916567371814)) (node (node (lf 112710479126669) (lf 10939924496) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766697) (lf 15906480269) (lf 15839396016)) (node (node (lf 14429905047) (lf 105564391079976) (lf 14429905047) (lf 14429905047)) (lf 12819325083) (lf 188022797295638) (lf 1720444884831944766)) (node (node (lf 55528894308389) (lf 16913031292) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866551) (lf 69825364418639) (lf 3260715))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 44535120453701) (lf 893035)) (node (node (lf 927837190414786694) (lf 92369446043676) (lf 927837190414786694) (lf 927837190414786694)) (lf 3691405331) (lf 14966972559) (lf 17114800375)) (node (node (lf 12550627475) (lf 109963242962996) (lf 12550627475) (lf 12550627475)) (lf 68723839311901) (lf 14564384969) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 126458065109076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441187619047604256) (lf 17114587351) (lf 3506487))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 972888033719779464) (lf 15906676941)) (node (node (lf 12013723795) (lf 11275624488) (lf 12013723795) (lf 12013723795)) (lf 11363464594523139899412) (lf 14027448465) (lf 8523849851)) (node (node (lf 103364630364300) (lf 123157516910646) (lf 103364630364300) (lf 103364630364300)) (lf 139101174472877) (lf 16846135515) (lf 3178773)) (node (node (lf 127005338443943) (lf 15033262176) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 1013431976714764496) (lf 3342661))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (lf 8781505959783715618958) (lf 1053962173398220994) (lf 16040911055)) (node (node (lf 1252030384766599174) (lf 15033720928) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 855784546461073558) (lf 8043744303020015894674) (lf 1711436586065690684)) (node (node (lf 53330676293649) (lf 15772155968) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956087) (lf 139103322218653) (lf 3178789)) (node (node (lf 26940786647049) (lf 2031723) (lf 26940786647049) (lf 26940786647049)) (lf 125908377247941) (lf 13134568226422340206660) (lf 3342667))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375445) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 10920940888539839889416) (lf 17047576702) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7822338331541218279556) (lf 129757741859012)) (node (node (lf 13490069641) (lf 3416479) (lf 13490069641) (lf 13490069641)) (lf 35737416605737) (lf 7315497029) (lf 140203773452495)) (node (node (lf 1237127) (lf 1925155) (lf 1237127) (lf 1237127)) (lf 9076653868811560468630) (lf 186922681532436) (lf 139105067049149)) (node (node (lf 319523) (lf 14227767363) (lf 319523) (lf 319523)) (lf 11732696719070832541742) (lf 9298167940976811344076) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3342687) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609442) (lf 118210990497927) (lf 1108016365720846502)) (node (node (lf 112711552966797) (lf 109960827043856) (lf 112711552966797) (lf 112711552966797)) (lf 11879686289) (lf 6375989319) (lf 2056439)) (node (node (lf 14496743560) (lf 117659019165736) (lf 14496743560) (lf 14496743560)) (lf 35738222026805) (lf 8191327264458147414166) (lf 1148555360443547838)) (node (node (lf 88255274378863047984037892) (lf 123158724870216) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114325167) (lf 123710025162959) (lf 3309875))) (node (node (node (lf 4764917767) (lf 3539301) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 44535120437257) (lf 1958123)) (node (node (lf 792713258540826760) (lf 109961632350236) (lf 792713258540826760) (lf 792713258540826760)) (lf 12550856883) (lf 53331750412305) (lf 17114783959)) (node (node (lf 33537051025429) (lf 126455917625396) (lf 33537051025429) (lf 33537051025429)) (lf 95509714830349899919622172) (lf 14564368585) (lf 3482023)) (node (node (lf 56628003282983) (lf 139652204838996) (lf 56628003282983) (lf 56628003282983)) (lf 12953567420) (lf 193520556818512) (lf 3277119))) (node (node (node (lf 40134925950981) (lf 3285391) (lf 40134925950981) (lf 40134925950981)) (lf 7449600047) (lf 745551) (lf 139104127590605)) (node (node (lf 46731190509587) (lf 12885426211) (lf 46731190509587) (lf 46731190509587)) (lf 103366241173668) (lf 14027432081) (lf 8255135803)) (node (node (lf 14966546583) (lf 16644489270) (lf 14966546583) (lf 14966546583)) (lf 139100905906333) (lf 123709890978005) (lf 3293463)) (node (node (lf 127005875364007) (lf 126459138850916) (lf 127005875364007) (lf 127005875364007)) (lf 55530236715013) (lf 1859683) (lf 3375433)))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 1597573) (lf 1597573)) (lf 92919941079177) (lf 47834058006599) (lf 129757741613220)) (node (node (lf 15944059559941) (lf 3539325) (lf 15944059559941) (lf 15944059559941)) (lf 11215908654132681342992) (lf 14832771277) (lf 9372022478413690945710)) (node (node (lf 14429642887) (lf 2031779) (lf 14429642887) (lf 14429642887)) (lf 4228341811) (lf 120960776315090) (lf 139104999932092)) (node (node (lf 1368227) (lf 15033172035) (lf 1368227) (lf 1368227)) (lf 106115691372719) (lf 1826911) (lf 3424553))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (lf 1433763) (lf 127007486173319) (lf 9076870067985174806694)) (node (node (lf 9731956871) (lf 125353990062096) (lf 9731956871) (lf 9731956871)) (lf 12953460881) (lf 14027448519) (lf 2056419)) (node (node (lf 1270064574820999186) (lf 15771959336) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 68723570860085) (lf 9076798001593970114710) (lf 3162371)) (node (node (lf 125905692598437) (lf 15772221512) (lf 125905692598437) (lf 125905692598437)) (lf 35738356260897) (lf 15101321423) (lf 3473717))) (node (node (node (lf 11208302727) (lf 3457383) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 12101532530700077023240) (lf 68726792429645)) (node (node (lf 936845489248256136) (lf 125354795368476) (lf 936845489248256136) (lf 936845489248256136)) (lf 33538661834773) (lf 53331750363153) (lf 16577650871)) (node (node (lf 10478020867438799962132) (lf 138550545711156) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 103916399665309) (lf 16711950553) (lf 3383707)) (node (node (lf 56628540203047) (lf 14362173526) (lf 56628540203047) (lf 56628540203047)) (lf 565315) (lf 1585320401457250336) (lf 3440961))) (node (node (node (lf 9740205152082650513412) (lf 3359091) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 16040468655) (lf 1794253) (lf 9298226494919463764140)) (node (node (lf 46732801187861) (lf 13422362659) (lf 46732801187861) (lf 46732801187861)) (lf 30239992635415) (lf 8265082710607389065360) (lf 16980598971)) (node (node (lf 122056126677134) (lf 109964048269376) (lf 122056126677134) (lf 122056126677134)) (lf 9298023808194401632412) (lf 121510733455517) (lf 3391773)) (node (node (lf 8486322024707362447522) (lf 138553766936676) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 97926681115943859833552900) (lf 8634112179769926238370) (lf 3490121)))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (lf 96768366002340) (lf 56629748359175) (lf 61029808365607)) (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783057) (lf 13758931085) (lf 130857723101360)) (node (node (lf 118209782145171) (lf 17046986878) (lf 118209782145171) (lf 118209782145171)) (lf 12819341499) (lf 1761367) (lf 69826438225983)) (node (node (lf 29140078370853) (lf 2031683) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117039) (lf 69825498701911) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3228003) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 8486430125394151096454) (lf 57731139051561)) (node (node (lf 11745222791) (lf 139647641436176) (lf 11745222791) (lf 11745222791)) (lf 3959857203) (lf 16040714439) (lf 1859763)) (node (node (lf 12550643867) (lf 100067638165556) (lf 12550643867) (lf 12550643867)) (lf 68723839311925) (lf 123709622509769) (lf 3252619)) (node (node (lf 99517413499013) (lf 117661971955796) (lf 99517413499013) (lf 99517413499013)) (lf 1441187619047702576) (lf 17114587355) (lf 3408183))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 972891882211819716) (lf 13429720636300764741676)) (node (node (lf 1812111379) (lf 138548935098396) (lf 1812111379) (lf 1812111379)) (lf 1387141674136125476) (lf 114912858284177) (lf 16712122584)) (node (node (lf 121506572230797) (lf 109963377180726) (lf 121506572230797) (lf 121506572230797)) (lf 106115557138589) (lf 8255168603) (lf 3457297)) (node (node (lf 88859811120685952352403462) (lf 139652339056726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630403) (lf 123710025179345) (lf 3547567))) (node (node (node (lf 11342520455) (lf 3252619) (lf 11342520455) (lf 11342520455)) (lf 12819226767) (lf 1925327) (lf 13503516619794991923246)) (node (node (lf 1237015) (lf 14362001443) (lf 1237015) (lf 1237015)) (lf 1396146124410372118) (lf 14698602707) (lf 2072701)) (node (node (lf 35736342732817) (lf 125357211287616) (lf 35736342732817) (lf 35736342732817)) (lf 35738356244535) (lf 123709890928797) (lf 3244321)) (node (node (lf 26940786663461) (lf 16644882534) (lf 26940786663461) (lf 26940786663461)) (lf 125908377215173) (lf 59930430971973) (lf 3244363)))) (node (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (lf 96768365985928) (lf 98531217821735768159698950) (lf 13208337187768711561254)) (node (node (lf 112711552868493) (lf 98965710602256) (lf 112711552868493) (lf 112711552868493)) (lf 97318390276241) (lf 8707854109071898083468) (lf 1007715)) (node (node (lf 14563860617) (lf 11274838056) (lf 14563860617) (lf 14563860617)) (lf 12550824091) (lf 188022327394326) (lf 1720444884026638398)) (node (node (lf 55528088969221) (lf 17046683715) (lf 55528088969221) (lf 55528088969221)) (lf 17114325179) (lf 12913288357932669026382) (lf 3309867))) (node (node (node (lf 1543577607) (lf 3391845) (lf 1543577607) (lf 1543577607)) (lf 3020201997) (lf 57729259987013) (lf 909419)) (node (node (lf 1187857) (lf 98966515908636) (lf 1187857) (lf 1187857)) (lf 92484965266054652776169490) (lf 16040714383) (lf 16712130791)) (node (node (lf 14698111123) (lf 116560312827956) (lf 14698111123) (lf 14698111123)) (lf 33538661785629) (lf 16711885015) (lf 3326211)) (node (node (lf 8412490009117514285188) (lf 14227955796) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1441187618913386528) (lf 17114587343) (lf 3522871))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 972891882211819656) (lf 15906676909)) (node (node (lf 14161207443) (lf 12080021539) (lf 14161207443) (lf 14161207443)) (lf 1387141674136010772) (lf 123709085556937) (lf 8389615707)) (node (node (lf 120956816408716) (lf 125356540198966) (lf 120956816408716) (lf 120956816408716)) (lf 139101174472861) (lf 14832853147) (lf 3227925)) (node (node (lf 100616656707719) (lf 15772418144) (lf 100616656707719) (lf 100616656707719)) (lf 46734412161093) (lf 123709958095064) (lf 3162439))) (node (node (node (lf 110510650499205) (lf 3277179) (lf 110510650499205) (lf 110510650499205)) (lf 1450033) (lf 1679437) (lf 16040911023)) (node (node (lf 1252047976952643590) (lf 15301640227) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 1107989974220161190) (lf 1744981) (lf 208915598884924)) (node (node (lf 1297071879269613584) (lf 16644571200) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 69823350956079) (lf 139103053717709) (lf 3227941)) (node (node (lf 57727112224777) (lf 2031851) (lf 57727112224777) (lf 57727112224777)) (lf 117111747289221) (lf 13134568226422340206628) (lf 3391821))))) (node (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 10920940892388331929608) (lf 16913465468) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 8412634141899923931268) (lf 129757741858980)) (node (node (lf 13490266249) (lf 3441021) (lf 13490266249) (lf 13490266249)) (lf 26941055115281) (lf 7315496973) (lf 140203773452463)) (node (node (lf 1499287) (lf 1335403) (lf 1499287) (lf 1499287)) (lf 4228358203) (lf 186922681532436) (lf 139104127525053)) (node (node (lf 417827) (lf 14228676692) (lf 417827) (lf 417827)) (lf 106115691405495) (lf 8265136760400524181660) (lf 3326247))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 127007083520135) (lf 1071983720075411622)) (node (node (lf 918828891648401540) (lf 116557896908816) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751733905) (lf 7449731143) (lf 2023651)) (node (node (lf 14496743560) (lf 123156577386536) (lf 14496743560) (lf 14496743560)) (lf 35738222026781) (lf 9076798002144061571222) (lf 1148555359906676926)) (node (node (lf 88255274414894044026257412) (lf 125357748158536) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 9371810785588751548590) (lf 140202833862871) (lf 3375413))) (node (node (node (lf 4765048839) (lf 3359079) (lf 4765048839) (lf 4765048839)) (lf 11879686285) (lf 12101532530700077023300) (lf 1925347)) (node (node (lf 936828446616682632) (lf 116558702215196) (lf 936828446616682632) (lf 936828446616682632)) (lf 12282388627) (lf 53331750395977) (lf 17114783927)) (node (node (lf 33537319477269) (lf 12080472116) (lf 33537319477269) (lf 33537319477269)) (lf 106115557187765) (lf 16711885013) (lf 3514795)) (node (node (lf 30239321546759) (lf 123159664394326) (lf 30239321546759) (lf 30239321546759)) (lf 106115624304816) (lf 1585320401457250336) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3309935) (lf 40134926016521) (lf 40134926016521)) (lf 11879702695) (lf 12175328519692063703106) (lf 139104127590573)) (node (node (lf 46732801122323) (lf 12886237248) (lf 46732801122323) (lf 46732801122323)) (lf 12617949348) (lf 15101206729) (lf 114248139091603012690067514)) (node (node (lf 14966546575) (lf 138550679928886) (lf 14966546575) (lf 14966546575)) (lf 7084401006900703232156) (lf 139103322218715) (lf 3277083)) (node (node (lf 127005338427527) (lf 15301697636) (lf 127005338427527) (lf 127005338427527)) (lf 55531042086981) (lf 6913040483) (lf 3408201)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (lf 97318121824393) (lf 56630151028807) (lf 1892455)) (node (node (lf 42333143965709) (lf 3359103) (lf 42333143965709) (lf 42333143965709)) (lf 106114751783081) (lf 15906513101) (lf 16040730801)) (node (node (lf 14429905047) (lf 16912449571) (lf 14429905047) (lf 14429905047)) (lf 4228341787) (lf 118761551708356) (lf 1139548160517701820)) (node (node (lf 1466531) (lf 15033983072) (lf 1466531) (lf 1466531)) (lf 12953575607) (lf 53332690034775) (lf 3457321))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 127008023044231) (lf 57731273498697)) (node (node (lf 96216999387271) (lf 126453501706256) (lf 96216999387271) (lf 96216999387271)) (lf 7084346957107568115856) (lf 14966989007) (lf 2056403)) (node (node (lf 1270064576834273307) (lf 16644374568) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 68723570860061) (lf 123709622509781) (lf 3187075)) (node (node (lf 99517145063557) (lf 16644636744) (lf 99517145063557) (lf 99517145063557)) (lf 35738356162593) (lf 17114603743) (lf 3506485))) (node (node (node (lf 13355786375) (lf 3506535) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 12101532530700077006856) (lf 68726792429613)) (node (node (lf 936845489248239752) (lf 126454307012636) (lf 936845489248239752) (lf 936845489248239752)) (lf 29140480991253) (lf 12396576851988690042896) (lf 16712122584)) (node (node (lf 10478020867438799962124) (lf 139650057355316) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 139100906021045) (lf 16711885001) (lf 3178761)) (node (node (lf 56628540137479) (lf 15772336214) (lf 56628540137479) (lf 56628540137479)) (lf 581699) (lf 193520556703776) (lf 3473729))) (node (node (node (lf 9731907719) (lf 3391859) (lf 9731907719) (lf 9731907719)) (lf 12819226791) (lf 1925325) (lf 1957999)) (node (node (lf 46732801122309) (lf 13423108168) (lf 46732801122309) (lf 46732801122309)) (lf 34638307581975) (lf 14430150867) (lf 17114816731)) (node (node (lf 122058542629014) (lf 116561118134336) (lf 122058542629014) (lf 122058542629014)) (lf 9298010295745849426076) (lf 139103053766813) (lf 3440925)) (node (node (lf 8486285992611741450374) (lf 139653278580836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117111747322053) (lf 1876069) (lf 3539273)))) (node (node (node (node (lf 1597587) (lf 3473751) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 56630687948871) (lf 61029808136231)) (node (node (lf 112709673787525) (lf 3506559) (lf 112709673787525) (lf 112709673787525)) (lf 12953460911) (lf 15906611405) (lf 130857723101360)) (node (node (lf 12282159239) (lf 98967321215016) (lf 12282159239) (lf 12282159239)) (lf 12685107355) (lf 52232641372183) (lf 1720444884832075870)) (node (node (lf 55528357437477) (lf 2031811) (lf 55528357437477) (lf 55528357437477)) (lf 17114341567) (lf 69825498701903) (lf 3195179))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 8486466157489704943750) (lf 1621353597059760200)) (node (node (lf 13892706439) (lf 10469269532) (lf 13892706439) (lf 13892706439)) (lf 3557187603) (lf 13893165199) (lf 1728691)) (node (node (lf 14698127515) (lf 12080144436) (lf 14698127515) (lf 14698127515)) (lf 35738221912093) (lf 136904298930391) (lf 3260675)) (node (node (lf 125906229502117) (lf 123159530176596) (lf 125906229502117) (lf 125906229502117)) (lf 1441187619047702560) (lf 140202699579599) (lf 3424567))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488437388) (lf 7969930299079227113608) (lf 13429788191944845393964)) (node (node (lf 1812127763) (lf 139648446742556) (lf 1812127763) (lf 1812127763)) (lf 1387141674136125460) (lf 15101206735) (lf 2040024)) (node (node (lf 121508719730843) (lf 116560447045686) (lf 121508719730843) (lf 121508719730843)) (lf 139101174472885) (lf 1558312547588464666) (lf 3522833)) (node (node (lf 100617059377319) (lf 125359358771296) (lf 100617059377319) (lf 100617059377319)) (lf 1728707) (lf 123709890961617) (lf 3227973))) (node (node (node (lf 13490004103) (lf 3449251) (lf 13490004103) (lf 13490004103)) (lf 16040583343) (lf 1794243) (lf 13503584176538449985582)) (node (node (lf 47832446984211) (lf 14362632278) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036613654) (lf 14430134419) (lf 68727732019261)) (node (node (lf 53328528777233) (lf 126456722931776) (lf 53328528777233) (lf 53328528777233)) (lf 69823350956091) (lf 139103322218701) (lf 3293473)) (node (node (lf 22542605918217) (lf 138553901154406) (lf 22542605918217) (lf 22542605918217)) (lf 117111478853765) (lf 57731139018789) (lf 3260747)))) (node (node (node (node (lf 2483101701) (lf 3490139) (lf 2483101701) (lf 2483101701)) (lf 385069) (lf 118211393167559) (lf 13208364209916567142438)) (node (node (lf 95118293049477) (lf 100065222246416) (lf 95118293049477) (lf 95118293049477)) (lf 11879686313) (lf 1695823) (lf 1007667)) (node (node (lf 1228936) (lf 13087604776) (lf 1228936) (lf 1228936)) (lf 16845856923) (lf 1540282755446259734) (lf 14093884496544365527102)) (node (node (lf 55528894341157) (lf 17047249022) (lf 55528894341157) (lf 55528894341157)) (lf 12819292335) (lf 123710025195735) (lf 3326251))) (node (node (node (lf 2617319431) (lf 3424613) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 40136939708425) (lf 876643)) (node (node (lf 26940249612297) (lf 100066027552796) (lf 26940249612297) (lf 26940249612297)) (lf 12282405043) (lf 8781650092566125265038) (lf 16712130775)) (node (node (lf 14698373275) (lf 117659824472116) (lf 14698373275) (lf 14698373275)) (lf 68723570810925) (lf 136904298930389) (lf 3350935)) (node (node (lf 8412526040113556504708) (lf 15772319828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691421873) (lf 9371954918371161194702) (lf 3391803))) (node (node (node (lf 22541129293831) (lf 3342701) (lf 22541129293831) (lf 22541129293831)) (lf 7449485359) (lf 972891882211803272) (lf 16980484301)) (node (node (lf 14161240211) (lf 12080930868) (lf 14161240211) (lf 14161240211)) (lf 103366241173668) (lf 14027432137) (lf 8389615675)) (node (node (lf 120958896808090) (lf 126456051843126) (lf 120958896808090) (lf 120958896808090)) (lf 103915996946589) (lf 14967070875) (lf 3293461)) (node (node (lf 127005875314855) (lf 16644833376) (lf 127005875314855) (lf 127005875314855)) (lf 55530505183301) (lf 123709958095056) (lf 3211591))) (node (node (node (lf 11342520453) (lf 3309947) (lf 11342520453) (lf 11342520453)) (lf 35737416622121) (lf 5436448837) (lf 17114718415)) (node (node (lf 1237139) (lf 15302156388) (lf 1237139) (lf 1237139)) (lf 1107989974220161174) (lf 22817710148) (lf 1711436586065690684)) (node (node (lf 1297089471455658000) (lf 138551351017536) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 69823216705591) (lf 121510330736797) (lf 3309861)) (node (node (lf 57727649128457) (lf 16912449643) (lf 57727649128457) (lf 57727649128457)) (lf 125907840311429) (lf 13134550210374361710628) (lf 3178833))))) (node (node (node (node (node (lf 1204357) (lf 3424597) (lf 1204357) (lf 1204357)) (node (lf 10920940892388331913224) (lf 17047683198) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 8412670172895966150788) (lf 125909249589412)) (node (node (lf 7379454313395251101828) (lf 3473789) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 35737416605713) (lf 12249124497688531337228) (lf 131407143362735)) (node (node (lf 1761431) (lf 1925283) (lf 1761431) (lf 1761431)) (lf 4094124083) (lf 186922681532436) (lf 139105000063196)) (node (node (lf 811043) (lf 14362001475) (lf 811043) (lf 811043)) (lf 12953575611) (lf 9298167940976811278492) (lf 3375401))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 127008023109831) (lf 1108012517094375590)) (node (node (lf 918828892453707908) (lf 117657408552976) (lf 918828892453707908) (lf 918828892453707908)) (lf 12953460905) (lf 5302181903) (lf 2023635)) (node (node (lf 1769608) (lf 125355600674856) (lf 1769608) (lf 1769608)) (lf 68723839311931) (lf 9076770979996205891734) (lf 1148553160883421374)) (node (node (lf 99517413531813) (lf 126457259802696) (lf 99517413531813) (lf 99517413531813)) (lf 1581121) (lf 15101321431) (lf 3391797))) (node (node (node (lf 9597689991) (lf 3408231) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 12101424440460528091144) (lf 2056427)) (node (node (lf 7674638247921714299016) (lf 117658213859356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550824083) (lf 44535388905489) (lf 16577781975)) (node (node (lf 33537050976269) (lf 15772057652) (lf 33537050976269) (lf 33537050976269)) (lf 106115557187741) (lf 136904298930377) (lf 3522821)) (node (node (lf 56628540153895) (lf 125358687682646) (lf 56628540153895) (lf 56628540153895)) (lf 12953567408) (lf 193520556818464) (lf 3375425))) (node (node (node (lf 9740061023700435124228) (lf 3342703) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12819243183) (lf 1695949) (lf 130307497500845)) (node (node (lf 29139004465157) (lf 1335363) (lf 29139004465157) (lf 29139004465157)) (lf 1499191) (lf 14027399313) (lf 17114833147)) (node (node (lf 14966513807) (lf 139650191573046) (lf 14966513807) (lf 14966513807)) (lf 9298023808194401697964) (lf 123709890977949) (lf 3293467)) (node (node (lf 127005875298439) (lf 15772450916) (lf 127005875298439) (lf 127005875298439)) (lf 55531042021381) (lf 106993846205060452603936802) (lf 3424585)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (lf 97318121808009) (lf 56630687899719) (lf 61029942616135)) (node (node (lf 9887797121270329483268) (lf 3383707) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318524493969) (lf 14832738501) (lf 15973843152)) (node (node (lf 12282159251) (lf 16912769148) (lf 12282159251) (lf 12282159251)) (lf 8254906427) (lf 120960574963908) (lf 139104060407996)) (node (node (lf 1859747) (lf 15302418532) (lf 1859747) (lf 1859747)) (lf 140200686117047) (lf 69825498701915) (lf 3506473))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (lf 1925295) (lf 8486466157489772093634) (lf 57731273498665)) (node (node (lf 11745239183) (lf 16644177936) (lf 11745239183) (lf 11745239183)) (lf 1466419) (lf 16040730831) (lf 2056371)) (node (node (lf 1270064576834265106) (lf 138549740404776) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 35738221977645) (lf 119311441764553) (lf 3195139)) (node (node (lf 125906229469349) (lf 138551887888456) (lf 125906229469349) (lf 125906229469349)) (lf 35738221944865) (lf 140202699612375) (lf 3522869))) (node (node (node (lf 11208351879) (lf 3539303) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 114912455614661) (lf 68726792233005)) (node (node (lf 1204243) (lf 10469859356) (lf 1204243) (lf 1204243)) (lf 33538661720085) (lf 123709085573321) (lf 2040054)) (node (node (lf 10478020867438799912972) (lf 105565330604086) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 139100906021021) (lf 9150593986187843240136) (lf 3211529)) (node (node (lf 88858040197222780681601030) (lf 16644751446) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 811075) (lf 123710025212121) (lf 3506497))) (node (node (node (lf 92918464454791) (lf 3424627) (lf 92918464454791) (lf 92918464454791)) (lf 11745419407) (lf 1695939) (lf 69826438291535)) (node (node (lf 10182836931262867980292) (lf 14227767331) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1396149973036711974) (lf 14698586323) (lf 17114816699)) (node (node (lf 122058542629006) (lf 117660629778496) (lf 122058542629006) (lf 122058542629006)) (lf 9298023808193998979228) (lf 123709890928845) (lf 3522845)) (node (node (lf 8486322024707295297670) (lf 15435915366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907840344261) (lf 59930162520133) (lf 3162443)))) (node (node (node (node (lf 873787397950718084) (lf 3490135) (lf 873787397950718084) (lf 873787397950718084)) (lf 92919873962120) (lf 56630687883271) (lf 13208364209916567371846)) (node (node (lf 95118293082253) (lf 3539327) (lf 95118293082253) (lf 95118293082253)) (lf 11879702673) (lf 14832738445) (lf 15973613744)) (node (node (lf 14429642887) (lf 100066832859176) (lf 14429642887) (lf 14429642887)) (lf 16845873339) (lf 188022797295686) (lf 1720444884832075838)) (node (node (lf 29139809902597) (lf 16912449603) (lf 29139809902597) (lf 29139809902597)) (lf 12819325111) (lf 69825364451415) (lf 3244331))) (node (node (node (lf 882795696314450053) (lf 3342691) (lf 882795696314450053) (lf 882795696314450053)) (lf 4094042157) (lf 1646665) (lf 1621353597059760168)) (node (node (lf 13892968591) (lf 10940022812) (lf 13892968591) (lf 13892968591)) (lf 3959873587) (lf 16040845519) (lf 1126035161941164210)) (node (node (lf 102814874558611) (lf 13087703092) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311917) (lf 15101272279) (lf 3293443)) (node (node (lf 125906229436549) (lf 125358553464916) (lf 125906229436549) (lf 125906229436549)) (lf 11806208975238779502624) (lf 14967038159) (lf 3473719))) (node (node (node (lf 13356032135) (lf 3195245) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 936859236700815496) (lf 16980484325)) (node (node (lf 10109040946669330530323) (lf 11274616867) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 1387137825643986964) (lf 123709085573265) (lf 2056315)) (node (node (lf 121508719730829) (lf 117659958689846) (lf 121508719730829) (lf 121508719730829)) (lf 106115557073053) (lf 14967087323) (lf 3522835)) (node (node (lf 96218610196615) (lf 126458870415456) (lf 96218610196615) (lf 96218610196615)) (lf 1859779) (lf 1013431976714764496) (lf 3293509))) (node (node (node (lf 9731907717) (lf 3187075) (lf 9731907717) (lf 9731907717)) (lf 16040452239) (lf 1925339) (lf 17114718439)) (node (node (lf 47832446984199) (lf 15033172003) (lf 47832446984199) (lf 47832446984199)) (lf 11437260579116744491030) (lf 14698569875) (lf 208915598884972)) (node (node (lf 53330676293661) (lf 12885778496) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211759) (lf 123709890863261) (lf 3326241)) (node (node (lf 26940786663433) (lf 139653412798566) (lf 26940786663433) (lf 26940786663433)) (lf 125907571875973) (lf 59930162274341) (lf 3293515)))) (node (node (node (node (lf 4630585349) (lf 3211615) (lf 4630585349) (lf 4630585349)) (lf 483373) (lf 127007486189767) (lf 131407143297191)) (node (node (lf 112710479093893) (lf 105562780467216) (lf 112710479093893) (lf 112710479093893)) (lf 106114751766673) (lf 5436465223) (lf 811059)) (node (node (lf 14496743560) (lf 109962437656616) (lf 14496743560) (lf 14496743560)) (lf 9224227824150620029082) (lf 1540282755446259734) (lf 1148555360443678942)) (node (node (lf 55528894275589) (lf 116561655005256) (lf 55528894275589) (lf 55528894275589)) (lf 140200551833775) (lf 140202833862875) (lf 3178801))) (node (node (node (lf 4764803079) (lf 3457381) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 57729796874311) (lf 1007723)) (node (node (lf 82209907429036952849072136) (lf 105563585773596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12550840499) (lf 1712209) (lf 16712130743)) (node (node (lf 981886983818403986) (lf 123157382692916) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570810909) (lf 15101272277) (lf 3416479)) (node (node (lf 1368103) (lf 16644735060) (lf 1368103) (lf 1368103)) (lf 106115624304816) (lf 1843297) (lf 3178813))) (node (node (node (lf 40134925950983) (lf 3211631) (lf 40134925950983) (lf 40134925950983)) (lf 4228243495) (lf 647245) (lf 16980484269)) (node (node (lf 945853788618670227) (lf 12214255651) (lf 945853788618670227) (lf 945853788618670227)) (lf 12617949362) (lf 15101206733) (lf 8523833435)) (node (node (lf 120958896808076) (lf 12214689846) (lf 120958896808076) (lf 120958896808076)) (lf 139100905971885) (lf 14698569883) (lf 3211543)) (node (node (lf 127004935774343) (lf 138553498501216) (lf 127004935774343) (lf 127004935774343)) (lf 55531042054213) (lf 123709958062288) (lf 3293511))) (node (node (node (lf 13490004101) (lf 3375485) (lf 13490004101) (lf 13490004101)) (lf 26941189333009) (lf 7315529805) (lf 17114718383)) (node (node (lf 12282159251) (lf 15435874339) (lf 12282159251) (lf 12282159251)) (lf 1107986125593821334) (lf 186922681532436) (lf 208915598770236)) (node (node (lf 1335331) (lf 139650862661696) (lf 1335331) (lf 1335331)) (lf 69823216672815) (lf 139103053717661) (lf 3211559)) (node (node (lf 10920688686960707141640) (lf 16913358972) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 125908377182341) (lf 13134568226422339960868) (lf 3244369))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x145a372c63f0dc9 0x164428b4a0b881e 0x15fc4684a0d882a 0xbe43548300941f) (w 0xc0643a882885f3 0x6ce0d9835d05c9 0xb92508c2bd05f9 0x1b6438c4a13835a)) (q (w 0x9241258158942b 0xe241c98230942f 0x20ee441883a8713 0x286636185b50a41) (w 0x1f8c50dc88f101d 0x186c34f82f2943b 0x1d0c3a2884b0f72 0x71c28e8815102e))) (q (q (w 0x1ec23a1c40f0c62 0x220c4404a1f911e 0x1bdc511c8271443 0xbba513c5c7144b) (w 0x68c111837f0382 0x1cb439987790f2e 0x28a6001872b0e62 0x188a515c2770171)) (q (w 0x1c7a516c6a90d66 0x142a517c6a70d5a 0x1a741784a3189de 0x224c3dc8a338e32) (w 0x204c40b87410e8a 0x22bc144892c946b 0x11e251bc06d00e6 0x142a51cc5ab0b42)))) (q (q (q (w 0x28f63838a3b8d5a 0x149251fc6e70e0d 0x290e0838a418d86 0x21fc522c88f1119) (w 0x29260988158948f 0x292e07e8103002d 0x148e29186a70a51 0x1432294c5a3083a)) (q (w 0xb0c09f4a4d87ea 0x195c4a04a4f858a 0x1a8c3834a519296 0xe1c1c8823094a7) (w 0x295e2f2861694ab 0x29662a2854d133d 0x29644d68543137d 0x15342a589a294b7))) (q (q (w 0x27742a489ac94bb 0x220c3b54a5f94ba 0x1c2a531c82714c3 0x223c4014a658dce) (w 0x13fc534c80f14cf 0x1f22536c51714d7 0x1dae3b58a6f9106 0x5a2538c8790fe1)) (q (w 0x223c4124a73872a 0x172c53bc88d14eb 0x1d2c43586a094f3 0x29ee1d1823090d7) (w 0x1ea253ec6bb0d99 0x21a440a47a990ea 0x287c3d24a7f9096 0x2a0e1d082f89503))))) (q (q (q (q (w 0x2a1636283a105f9 0x209c543c8831009 0x13fe2e284ff1513 0x203a545c6570c05) (w 0x2a362e28a7594ea 0x20aa547ca750a2d 0x2a463e7882b905a 0x2a561db8a938b96)) (q (w 0xec454bca6f0f4d 0x2a6e36582fc9533 0x201a54ec4210a4d 0x14143b68a9f90ea) (w 0x169c292476d829e 0x2a8e3a288949543 0x148a552c6e70e11 0xde438c4aa78846))) (q (q (w 0x2aae44787c69553 0x3e2556c4e508b5 0x287c3e340f98ebe 0x2abe35482de8ebf) (w 0x2522558c2990461 0x1b3a559c9390a9a 0xfb42884ab58d72 0x2ae615383c8956f)) (q (w 0x178255dc7b105dd 0xac41684abd89ca 0x1ae435e89d285a3 0x2b0635f86d2957f) (w 0x1d8a561c6570e1d 0x1abc38447398e72 0x1e6c41087f68ec7 0x1b42562c22308ca)))) (q (q (q (w 0xb0416f4ac78d7a 0x2b2e21180169593 0xf1a566c1a705c9 0xc843854acf872a) (w 0x88c39e879c95a3 0x2b4e276850a8f3b 0x17f256ac6c505f9 0xd843854ad78d3e)) (q (w 0x290e2dc8a4295b3 0x116a56dc57f0a15 0x8c256ec4590912 0x220c3d34adf8482) (w 0x242c4ca801695c3 0x2b8e32e870e932b 0x20b43d64ae58b02 0x2ba616b8ae79016))) (q (q (w 0x2bb61588aeb8a06 0x2bbe29c854d139d 0x2bbc4d6853b1341 0x20fc434880895e3) (w 0x2bd62fe850315e7 0xb7a57bca890b99 0x75417c4af986c2 0x2bf61cc823095f7)) (q (w 0xee4555caab1119 0x2bde57b850695ff 0x2b2a580c82d1015 0xa9c10d4acb87a6) (w 0x6240c582169607 0x2a9e2ce8aa6960b 0xe441c382470461 0x2c1e2d38522870f)))))) (q (q (q (q (q (w 0x20e4584c88f1089 0x2c3636f87189617 0xbfa587c6570d1d 0x186a588c6a70d6a) (w 0x1ba42b04b0b9616 0x2c562ba85d69627 0x88a58bc6c505fd 0x1ae4368479b8f36)) (q (w 0x2c6e2d685de9633 0x11e258ec57915b1 0x17842588557091e 0xa9c1e34b1f8bbe) (w 0x197c14e86989643 0x23d44c48a4a9647 0x1b2c17f4a4b820e 0x2c960c5818d11c2))) (q (q (w 0x5a57cc2bd15f1 0x862593c10901fe 0x2c9c4b34b29854e 0xd6c1e44b27933a) (w 0x2cb63af83b49657 0x22123d4c7a91109 0x1ea437d4b2f90ea 0x1ada599c2db1663)) (q (w 0x15f455b4b358ab2 0x2ce6041811e966f 0x1bec1778a1f10fd 0xbba59dc6d906f2) (w 0x1f1c1da4b3d86f2 0xde459682ee967f 0x29be53788809683 0x220c3c44b43876a)))) (q (q (q (w 0x1f2a5a2c2010f4e 0x16f25a3c78b10ea 0x5a42588b498aba 0xfcc3034b4b82e2) (w 0x2d3e37886b6969b 0x2d461f684dd08b9 0x2d4e19f8b3105a5 0x29c62328a7110bd)) (q (w 0x205c28b4b558ce6 0x164c17787b90e8a 0x21d44094b5786f2 0x2d6e28b889316b3) (w 0x164c5ab869d1552 0x1f9e43a87e696af 0x2d7e2258b5d9052 0x1b9c38f4b618b96))) (q (q (w 0x224c43a87b496c7 0x2d9638c82ef0f6b 0x1cc25b3c2650d2d 0x2da6001879710e6) (w 0x8c25b5c24d0435 0x21d43c54b6d86be 0x2db61a68b6c96df 0x1bea512ca250b85)) (q (w 0x1bea5b8c73f1102 0x2dd62e68b739446 0x1fca5bbc2b105a5 0x1a6c2fd4b7990e6) (w 0x2df615e82e096f7 0x1f925bfc5930a2d 0x15825c0c8051106 0x180a5c1c1350ada))))) (q (q (q (q (w 0x198c3024b858cc6 0x2e2615882ee970f 0x2e2e1a783630461 0x1c625c6c1990bf9) (w 0xc641d24b8f94ee 0x1cea5c8c17102d6 0xb0406f473b8e7a 0x1cfc40284fc8e7b)) (q (w 0xe5c12482309727 0xaf450882e105be 0x2e5e41585c2972b 0x286c43f4b99912a) (w 0x2e7641688169737 0x6641004b9f8f72 0x2e8e16182309743 0x171c37d83ab1429))) (q (q (w 0x1d04412887f1126 0x145c40788130e96 0xde45c443ab8db2 0x2e9607585009027) (w 0x17325d3c6d90df5 0x18cc2fe4a239446 0xe141e14ba98332 0x2eb654883b49757)) (q (w 0x2a3c2e34baf8b8e 0x2d0e5a186fa951f 0xb545d8ca970769 0x12ac33084789767) (w 0x2ed61e986970d22 0x1a3a5dbcb730b8d 0x171a5dcc697048e 0x2ee43354bbb94ea)))) (q (q (q (w 0x1bbc1184bbd8d1e 0x29be53786f8977f 0x1faa5e0cb9f05e5 0x112c3c787eb905a) (w 0x16c42924bc3840a 0xf1c1ab8a54978b 0xf7c27e4bc78792 0x2f2e25f85cc9793)) (q (w 0x14025e6ca9f1109 0x1d163d687451016 0x1cc639987310005 0x1402399c74b1575) (w 0x22143a0c741100e 0x2dfa403c6fb0e97 0x2f3e2808abb94d2 0x1a3a275c4eb0d1d))) (q (q (w 0x12343354bd1897e 0x5b25e9c6910d2e 0xf7c4a04bd58266 0x1e744334bd79272) (w 0x256c1ef895297b3 0x2f7624186f697b7 0xbf25efc4bf0d25 0x2f860c581e31746)) (q (w 0x1e2a5f1c2bd05b9 0x1d243c843018602 0x1e463a487ba8f17 0x76411847bb85de) (w 0x1d263a487ae97cb 0x1ebe1f383e11349 0x17325b4cb690445 0x1d1416a4be796ba))))))) (q (q (q (q (q (q (w 0x88a5f5c69d17d3 0x1a7c17747978f2e 0x1d2e3a586f697db 0x11925f7c69b0bf1) (w 0xd1411847f38fe6 0xd741a5823097e3 0x17345ae844497e7 0x2fde09a856097eb)) (q (w 0x18125fcc6ed0b66 0x20ec3f24bfb8cae 0x2ffe402850297fb 0x2ffa600c83b0f11) (w 0x92416f4bff9106 0x1fa643487e89807 0x1812602cb810a05 0xf642814c078cca))) (q (q (w 0x302e35d86ce9813 0xa606c69d0e31 0x5b2395c72d0e56 0x21a43c6472d8262) (w 0x303e5e0851a8f1b 0x14721d5c5930755 0x191c5df4c1181e6 0x1bb42d98728977f)) (q (w 0x305609a84789827 0x2eee2c98bbb16fd 0x2f6260bc6e70e41 0x1c64131867306ea) (w 0xac41794bd98e2a 0x306e1ff86069833 0x307636c83791685 0x307e0cc86330405)))) (q (q (q (w 0x572596cb2d1711 0x1a7437d4c218262 0x2204612c2d51847 0x147239fc73f0f4e) (w 0xa8c06447a7951a 0x309e1ff85109103 0x30a627882c50d6d 0x1ca2615c13101bd)) (q (w 0x1eb46124c2d8736 0x2a442e64c259112 0x1f8a618c3b9185f 0x3ac5e74c33911e) (w 0x20b442085fe986b 0x30e6082811c986f 0x1b4a61dc0770189 0x15343694c3d8a8a))) (q (q (w 0x31064478786987f 0x14ec36647b18f62 0x311604080ca9887 0x2fa2623c13502b9) (w 0x112a624c33f01d6 0x2ec41694c4b80b6 0x313627685249763 0xc6e18e831b0d6d)) (q (w 0xd9a18ec0911875 0x1bbc6164c3b862a 0x313e13780b8985b 0x1534628c085024d) (w 0x315614483ba98a7 0xbdc62bcb9f0a35 0x2fc61a88bf085ef 0x311262cc24906d5))))) (q (q (q (q (w 0x89c1b74c458552 0x5d45db436986d2 0x316e2a586cc86df 0x31761dc875f05e9) (w 0x5c40b684b51829 0x144251cc3d31472 0x12ac2ec4c1587b2 0x31865e684fc98bf)) (q (w 0x31961ef8c638dfe 0x20e2633c4ed0a19 0x41417e488f911e 0x31ae34f85fa98d3) (w 0x3ac4034c6d85ae 0x12343484c6f867e 0x1a6c38e4c718d2e 0xa4c5f84c738c2e))) (q (q (w 0x2b1a63ac3c70786 0xa541e345358a6a 0x31de05780ca958f 0x285263cc8751125) (w 0x17a43134aa39546 0x2e042264c7b8d76 0x2cbe597883c9703 0x140263ecc41101d)) (q (w 0x320628c8c7f94d2 0x320e1aa89ff17e1 0xd1e1a383570461 0xf22642c2a10461) (w 0x29fc28d4c878542 0x322e44188469913 0x323602a805705fd 0x57a5fecbfd0891)))) (q (q (q (w 0x19c45624c8f8496 0x139422e4c918cde 0x32562a386d49927 0x146a64bca1d0891) (w 0x3266207850114d2 0x326e093802d05c1 0x1a7c416884d0c35 0xe2c1a34c9d902e)) (q (w 0x2eaa64fc3c70792 0xa8414a8231068e 0x327417b4bab993e 0xd4464342f78a36) (w 0x15d426d85e0990f 0x327e5e686fc993b 0x17e241ec8751079 0x19243844af395e6))) (q (q (w 0x31e663c88489943 0x2952446ca671119 0x299e1e183c90542 0x2012425c8691095) (w 0x13542ef48059916 0x328e2d385de9917 0x177a592c10d1649 0x1782652c4d50b46)) (q (w 0x31044224ca78aee 0x32a603f81269883 0x202a655c4090c55 0x3cc17f480b986e) (w 0x21a441f4c37837e 0xb7c1898c58907f 0x152c36a4c5985c2 0x295413283c6995b)))))) (q (q (q (q (q (w 0x2952657c35117e2 0x32c61e183c9053e 0xa4c659c0af04f1 0xd445f88caf14aa) (w 0x1abc16f4caf9962 0x1abc65085fe996b 0x32de17282df0322 0xf241c2838b1909)) (q (w 0x78c17d4c858786 0x32ee099831e9973 0xb9265ec52d1899 0x4cc0ae4cbf805a) (w 0x330e32b87089983 0x146c2fe888f101d 0x203e2f2840f07be 0x189a447c26715bd))) (q (q (w 0xafc4474adf809a 0x33161e482df05ca 0x2b1a663c58b02e1 0x1acc16e4cc98712) (w 0x333633b871e9997 0xa667c6b305c1 0x1b04311473b8e76 0x334e032844c99a3)) (q (w 0x5c266ac40f05ed 0x2ac0654cd7815e 0x2bf61cf8afc99b3 0xb8266dc22d06d5) (w 0x9c417d4cdd836e 0x284413682fe99bf 0x1bac1188ce1857a 0x179430c4ce38d46)))) (q (q (q (w 0x339e3648a1099cb 0x2902601cc0305c1 0x30142244ce98b4a 0x1f463e987d0980b) (w 0x9bc0b84ceb876e 0xbe2676c39d05f2 0x2bf45084cef84ca 0x33ce27480cc99e3)) (q (w 0x186a67ac03102bd 0x2e5267bc40f0bca 0xa244574b9599c2 0x33c63628cf099f3) (w 0x205a67dcbbf0e41 0x13c06148179546 0x29541e34aa38096 0x2114619844899fb))) (q (q (w 0x30ce67b83df108b 0x212267fc05305f5 0xb9c592484990ea 0x34062b8850a964b) (w 0xd24118838b158d 0xfbc3014d0386b2 0x162c2ed4d058cb2 0xd641a482309a0f)) (q (w 0x894116836c9a13 0x34362f486209a17 0x143250eca1d0895 0x4140904d0f805e) (w 0x202e40584fc9a23 0x2ab2689c6d90e2d 0x19fc5df4d15884a 0x1c8a68bc7270e46))))) (q (q (q (q (w 0x1a7436b82f106e2 0x11945bc87d49a33 0x41454247d587d2 0x29ec68b4b79857a) (w 0x29ee3608677185a 0x1c1c68dc6ab0c11 0x8c41cd87229a3b 0x19043844d1f977e)) (q (w 0xf0c16f8cc50d5e 0x1a8c3934cc586aa 0x92c0dd47258e4a 0x12ec51547278062) (w 0x313e0278c4e9457 0x7aa393c1890e4d 0x190c34541eb8316 0x10d61e984348d17))) (q (q (w 0x10ca217c3d3085d 0xf5c2f5443387a6 0x10c61e984308bd7 0x13e2200c3d10801) (w 0xf4420344f987aa 0x100e1e88402880f 0x14a2202c3d10809 0x62c0f445298a66)) (q (w 0x7be0c581ee83d3 0x19aa0f6c18b03d9 0x6240dd45338c82 0x6e60c481b88377) (w 0x28420dec1890379 0x1afc367466b8d7e 0x348e2988c669a43 0x1952447c189111d)))) (q (q (q (w 0x18e432946558c72 0x194631c86508ca7 0x74a0e7c183039d 0x60c0e841d38306) (w 0xaee0c282ba83a3 0xfa21f5c3cb07d5 0xf3420d43e98796 0x10661e684188837)) (q (w 0x19d20d0c1810341 0x18ec33946758c76 0x179e31e85e68ce7 0x6920d1c1810345) (w 0x244c59341a58302 0x31a635f8c68964f 0x2c7a67bc62d19ed 0x1b245f04b1f87a2))) (q (q (w 0x2ed61148bb497c3 0x28a2648c63b1921 0x1cdc00141818302 0x1cbe39780028e6f) (w 0xa2001c7350005 0x1d5c06b40298e8e 0x1cd63c9822281af 0x88a3a3c7950445)) (q (w 0x1e8415d42238f32 0xaee3d182ba8eaf 0x1192188c7bd0621 0x1fc423247938fde) (w 0x1e663fa84648f2b 0x11923d0c7f708c9 0x1fec24344658ff2 0x1e8e40d8554890f)))))))) (q (q (q (q (q (q (q (w 0x179a2aac81d0aa9 0x20dc2f347bd9066 0x1fc641885e68fdf 0x1a822f3c8350bcd) (w 0x21bc35047f590da 0x1a8643886a08fef 0x1b923fcc87b0dc9 0x220c18846e590fa)) (q (w 0x121e44184868623 0x1fd23d1c8830f45 0x21a43a947f59106 0x1fde43a87f68ea7) (w 0x1dba2aac82d0aa9 0x1f4c3aa476f8fa6 0xa63e980288eab 0x1f6a06bc7d301ad))) (q (q (w 0x21dc39a47d390ee 0x1e4e43b87928e6b 0x1cba3edc87910ad 0x21e43a3472f90f2) (w 0x1e5643c87948e8f 0x1d6a3f8c8790fe1 0x21cc3bd475b90e6 0x1e0643987808ef7)) (q (w 0x1ef23abc8730ead 0x218c00147bd90e6 0x88e43182228007 0x1d723ccc8630f31) (w 0x20843b3475d9042 0x1dd641087748ecf 0x1f7a3ebc8210fad 0x208439b47df9042)))) (q (q (q (w 0x1e8641087a08e6f 0x1e123b4c7c50ed1 0x1f143e047858f8a 0x1dde3e287768f83) (w 0x5a237c46f002d 0xf4400b43d587aa 0xf4e1e9801687a3 0x5a1ebc3d7002d)) (q (w 0x11d400b446988d2 0x1f1648e801688eb 0x5a3fdc98f002d 0x261400b481b9302) (w 0x20864b48016903b 0x5a416c999002d 0x262400b4831933a 0x20d64a880169067))) (q (q (w 0x5a41bc991002d 0x24dc00b4857931a 0x21a6450801690c7 0x11e200bc8c1002d) (w 0x23a423c4015802a 0x2e005847890db 0x21b2008c01108f1 0x63c2f54479920e)) (q (w 0xf5e0c783d68bd7 0x179a3f7c1870fdd 0x61c3f845e7830e 0x1ef60c387bc8fe3) (w 0x1fea3e2c8d90f89 0x23b440d47fb91fa 0x2076478881c9037 0x20b2410c8e51041))))) (q (q (q (q (w 0x244c418482d921e 0x20ce47a88329063 0x20da41ac8e11069 0x23e442b48379202) (w 0x218e46e886290af 0x5a434c89910d1 0x2f8417c4017916e 0x203e316880e90db)) (q (w 0x17fa437c19918d9 0x2b5c16948718332 0x1d468a48738332 0xad41598b6890eb) (w 0x21de16d82d5032e 0x6ea43cc3f308b9 0x21ee1708c03005a 0x21ce570883b10e5))) (q (q (w 0x2c00880151329 0xfdc22e487d93f6 0x3fc4ca488389ca 0x1b2431348998212) (w 0xbc245bc1dd1143 0x196c1b548c18f22 0xb84472c605057e 0x23a60d78ccf05ca)) (q (w 0x241e32c84df0d1d 0xb7a48ec2510e15 0x1abc3778c0306d6 0x6bc16082e08ddf) (w 0x254657e8ad4926f 0x18e411c84831589 0x121a4b4c5fb0bfa 0x192c1ee808d098e)))) (q (q (q (w 0x27b41ef89b09303 0xaf40d682e0930b 0x263626a85d69313 0x13c41e8498f8b52) (w 0x2666288850b1323 0x22e1f3808b0ed9 0x1c3a4ceca350a31 0xe4c1e34a298afe)) (q (w 0x2b561ec850e8727 0x201a56bcbe70899 0x7245b44be197d6 0x1b9c39141c38386) (w 0x2fae15f82de97cf 0xa4e14f82930461 0x2c32636c371077d 0x3540954b0d8b1e))) (q (q (w 0x4ae0e38ce481ab 0x2e0a68ac2bf1975 0x2e0e37485b109e6 0x349627a811101bd) (w 0x34a60988d278582 0x2c34695ca770b8d 0xae41784d2d8b1e 0x34c62c785c69a5f)) (q (w 0x1402699c6c317cd 0x34de4138d35950e 0x16bc43e4d398b8e 0x34f60e3861a9a77) (w 0x21f269fc41d1431 0x2a9438584950ad2 0x16c443e4d418dce 0x544104d438b6e)))))) (q (q (q (q (q (w 0xbba6a2c00b0022 0x7141794d478d3a 0x2c00888309a93 0x1ec0664d4b9406) (w 0x1c466c407b8122 0x33661ca83c480e3 0x20943c88a451465 0x1efc1a04a33905e)) (q (w 0xe0411187c28683 0xcc2024381860a 0x35360af850f0926 0x142a6a7c63f0ded) (w 0x16dc2914d518a5e 0x355636e86fa9aa7 0x1b0c3944d57865a 0x1ec03889949ab3))) (q (q (w 0x1ee2be887c80e3 0x356e08881171329 0x357612d825d0e2d 0x34ca6afc66d0d29) (w 0x215432a4d618742 0x8e423f8d638f26 0x18e46b14d658c72 0x9646a38d5c9ac7)) (q (w 0x1cd43cf4d4784b6 0x1e4c3fe428b8516 0xdf4177479f899a 0x359e11c86548ffb) (w 0xb7a3fec2b70ff9 0xe746594d69857a 0x35ae1d08be69967 0x1e5a6b6c63d0bf5)))) (q (q (q (w 0x186a185c30b0eae 0x96c17747578d3e 0x353e31c8d4e9adf 0x2e4a6b8c2370dfd) (w 0xc9c6aa4d7387ca 0x35de33b86929aeb 0x33926bcc0430c35 0x185a6bdc25d04b2)) (q (w 0x1046bc4d7d8952 0x35fe01285fc9af3 0x1a5a6c0c37105dd 0x17942fc4d838cee) (w 0x118c23084cc9b0b 0x1b2c08c83029b0f 0xb8c357870a9b13 0x359c3ce885c9b17))) (q (q (w 0x18ec38a4d8d8c72 0x1b8438c4d8f8c7e 0x19dc3924d9186ea 0x365621086209b27) (w 0x19243834d978cee 0x35b631c8d6c9b33 0x1be26a8c4ed1aa1 0xd41e84bef97de)) (q (w 0x367601182029b37 0x2c00a80110ff5 0x35c611c8d708ff7 0x320a6cfc6770e51) (w 0x1c62641c355121e 0x6246cd4da186e2 0x25e64bc8d449b37 0xb8a6a2c7ff0999))))) (q (q (q (q (w 0x18f42fc4da38d52 0x1b8438b4da58c72 0x143424785869b4f 0x36ae33e8b629b53) (w 0xd7c6d6c65f1549 0x2c426c80c89b5f 0x19e421384bc9b63 0x36ce2db80b109b2)) (q (w 0x345c6dac2a10789 0x216c3294db7872a 0x219c3394db98f42 0x25c32f82549b77) (w 0x9f4141879a9b7b 0x19ec0f186229b7f 0x2c00888329b83 0x11326e1c9cd002a))) (q (q (w 0x291438c4b5d96ba 0x1f0c1c14dc58f8e 0xee45a382048707 0x2d1e35587288f87) (w 0x21f426e83ed08a9 0x148429385af0092 0x108c27686c31a7e 0x2d7e5af85cc9b8f)) (q (w 0x2b126e2cdc50769 0x291438d4d919b22 0x16042b6887c9b93 0x3736375870c9b97) (w 0x148a6e7cc790e35 0x8126e8cd5b1a86 0xe2467d4dd39882 0x80a67dc2a1052a)))) (q (q (q (w 0x17940e385fd1802 0x219643286729803 0x186a6eac6e910f9 0x1794317812b094a) (w 0x19dc6384dd7838e 0x1e6a6ecc67719f6 0x19b438a4ddb86fe 0x188413882309bbb)) (q (w 0x197c35586eb0c4e 0x116a6efc70f0e16 0x137443e4de18842 0x123c2024de389a2) (w 0x1c6f2c50b0a1a 0x2c426c80c49bcf 0x37ae37587089bd3 0x37b627e85f30ded))) (q (q (w 0x347a695cd2b1429 0x36bc6998b6304ea 0x2db432f87089a67 0x1b645db4def8462) (w 0x37ce0088d9a9be3 0x123c6fac00b0809 0x18826fbc50b0a1a 0x213a6fcc71f0d56)) (q (w 0xce45a14dfb8f22 0x29be53783b49687 0x37f62ca858f0f41 0x352a6ffc7330f0d) (w 0x20926a5ca03002a 0x21ac4014dc99b92 0x380e44b871a9c03 0x186a702ca910b8d))))))) (q (q (q (q (q (q (w 0x18bc2f281c71ba6 0x381e08c8a849ba7 0x2fc2704c4b30e51 0x32c46578c7504ea) (w 0xa8414a823098eb 0x6340c482dc995f 0x383635e86ce9c17 0xb925aecb5d0b85)) (q (w 0x287c1784e0f86a6 0x13b45264e118f8e 0x385609a81589c27 0x2b7656e840708b1) (w 0x114a2f5c6450bd5 0x81270bc45b005e 0x71c3e14e198602 0x32861908ca09c37))) (q (q (w 0x1c5270ec4f507a9 0x1c5270fc5c714ee 0x19f45de4e218db2 0x389604c815e9c47) (w 0x389e32e857b147d 0x38a614b80af0191 0x38ae33f83a30e41 0xb7a65cc39d1971)) (q (w 0x2ac0614e2d97e6 0x111425185ca9c5f 0x6842fe4e318982 0x35f62068d7c9c67) (w 0x38d61ee864b0bf1 0x30b414e82910461 0x12442024e378d26 0x38de33b8e369c73)))) (q (q (q (w 0x194c1f487d710b5 0x210458084fc87d3 0xddc0e582ee8faf 0x38f60e682f29c77) (w 0x32271fc85f0ce9 0x1482720c0cb0056 0x19dc3104e438b5e 0x365e3618d969c8b)) (q (w 0x10ca723c3330df1 0x21543294e498966 0xac0534e4b8e6a 0x171a015c0c90196) (w 0x133c2ef4e4d82ee 0x9cc05c44cf8b56 0x1684727c16d02d6 0x1b1460b4e5188e2))) (q (q (w 0x39562a58ac09ca7 0x1c1a72bc5710a21 0x340c6424e598cae 0x340e5808504990b) (w 0x10c272dc10d0241 0x19dc67d4e5d8956 0x41c5504cfb8d82 0x12c56f4aa18a6e)) (q (w 0x397e32c860a95bf 0x2c62730c6590d31 0x29d428c4e638a96 0x17e2732c5c714eb) (w 0x43429245f98c92 0x2dc65b888909ccf 0xcfc734ca150db2 0x39b603b81269cd7))))) (q (q (q (q (w 0x1c22737c0af02d1 0x2f1c1ad83c3070e 0x39c603a83d4870f 0x1b4739c1030249) (w 0x39de07e87c49ceb 0x39e664383890785 0x39ee0908049024d 0x1bfa73ecccf0c0d)) (q (w 0x300c0dd4a239446 0x25c0664e7f85c2 0x3a0e5438ba49d03 0x1812742c4ef0a1d) (w 0x1462743c65b036a 0x302c4944e899436 0x202e1ef880a9d17 0x2f22746c39d18d1))) (q (q (w 0x1812747ca0b14d2 0x103c1d54e918bd2 0x1aec35c89291262 0x1a6c220861a9d27) (w 0x212c41286fb0b86 0x205450d8a211726 0x3a562078a0b1022 0x47274bc6af0e45)) (q (w 0x17a43014e9980ee 0x337e13a8cde9d37 0x19aa74ec4ed0a4d 0x19ae15e86bf19fe) (w 0x2f7a67fcb0919ed 0x103c28e4bdf8c92 0x3a860df82f89d3f 0x1b3a5c7cb8f0b8d)))) (q (q (q (w 0x2f9a529c65714a6 0x337c5df4ea38d72 0x337e57e87250e46 0x18b4752c3df15e9) (w 0xa4c1df4ea78bca 0x3aae2968ad29d53 0x112a756ca1b0a35 0x2bcc2814eaf8fc6)) (q (w 0x3ace1ef85069d63 0x39920b1c16302b5 0x35c41dd4eb58b1a 0x13942ef4d71866e) (w 0x3ae615882d49d6f 0x366a75dc07d024d 0x3af617282df0582 0x28d275fc4bf0bb9))) (q (q (w 0x2eea51ac59306f2 0x31845d34ec182ee 0x164c7264c618672 0x3b1657382d49d87) (w 0x5c2763c67f0e49 0x2dfa13bc72504ee 0x14fc2854ec99436 0x3b361fa85109d97)) (q (w 0x220a767c4e90bb9 0x1d44047488380fe 0x1d463608d9e811f 0x1a0c6cfc41f0c41) (w 0x2dc0b84ed18d82 0x3b560d782e49da7 0x290a666c6c11999 0x317a76bc4ed0a62)))))) (q (q (q (q (q (w 0x1b1c6ca4c5f8b46 0x38de3608e369b2b 0x3b6633e85a90e49 0x2b5a76dc0eb05a9) (w 0x1b1c2934edd8996 0x3b8612681b89dbf 0x2caa771c35b0e1d 0xa9c5674ee5854e)) (q (w 0x3ba604281229dcf 0x143254ec6c71539 0x16ac7694eeb87e6 0x3bb62d687249da7) (w 0x3bbe33e85bb0e49 0xbc2778c57f0e19 0x230440c4ef386e2 0x13f455d89869183))) (q (q (w 0x2aee1e583cd0a76 0x1b3a77ac6e71c55 0x1d244214ef78d52 0x149425885269df3) (w 0x3bf62a581209df7 0x3bfe43587a505a9 0x472780c4e30d31 0x123c2864f038102)) (q (w 0xaa410c4f058a16 0x36a66d4850a9e0f 0xee2708ce110769 0x1b645544f098512) (w 0x3c3665689929e17 0x1442787c2b10fe9 0x1542924f118ade 0x10a42914f138a42)))) (q (q (q (w 0x2b942014429822e 0x2e1c20186069e2b 0x3c5e0298526970f 0x2d5a78cc4df0bc1) (w 0x153436a4f1b838e 0x3c7e2c98f0a9e3b 0x5c2790c0730431 0x2b6a791c3710152)) (q (w 0xefa792c4ed0a62 0xcfc16a4f2794aa 0x101c268845c9e53 0x157c2ad850a9e57) (w 0x3cbe25f85c29e5b 0x3cc635186ad1e25 0x3ca2799c1030239 0xfbc22a4f298562))) (q (q (w 0xd5455c4f3589b6 0x85c14881ee9e6f 0x2a9c0084f398436 0x16942eb45298a52) (w 0x2a9e278850a8baf 0xa44109826d078d 0x37ae32b8dea9e77 0x14a279ec2670d29)) (q (w 0x1d408584231e6a 0x14a62788eea8847 0x18a2762cec50a05 0xbc279ac6c70842) (w 0x13cc7894f3f86f2 0x3d0636c8c6e9e27 0x380a7a1c7e70f95 0x13d454e4e038f22))))) (q (q (q (q (w 0x29e653c871a9e8b 0x330a7a3c08510f5 0x2aec4cd4f498dce 0x15144c186cf0d72) (w 0x266e786898b0daa 0x2aee27180990199 0x330a786c3611585 0x1a5a7a5c6e706c2)) (q (w 0x12bc3484f4d89a2 0x266c4c94f4f8d32 0x3d460c8860a9337 0xed27a9c6810d21) (w 0x1d408f4f5582ee 0x2b4e2988ad29eaf 0x14925e2c4f31789 0x3b843014f5989e6))) (q (q (w 0x3d6e3588ee18c0e 0x3afa7aec65b0c15 0x1b2c1814ebf8b16 0x3d863738e589ebf) (w 0x3a5e1d08e971509 0x14227b1c6b505f9 0x77417f45098ae2 0x3d9e35f8c3c9ecb)) (q (w 0x3da61b8827b0765 0x35aa626c6cb1899 0x15345604d6b8d8a 0x3db62a48ee89ed7) (w 0x36aa7a3cf470245 0x196c3024dab8b52 0x3dc60d78b7c9edf 0x101a7b9c3330769)))) (q (q (q (w 0x3dd62298e170922 0x388e23384d51c45 0x2fcc68ac39b1a29 0xa8c14b8231177e) (w 0x14942168e1c9eef 0x56a7bcc6c70a46 0x2da27bdc5770132 0x38ec179837301a2)) (q (w 0x1b2c6214f7d85de 0x6bc15f82dc9887 0x2ac61468ab09eff 0x2e2c33d82910d21) (w 0xa4410c4f818e1e 0x1b2417d4f8383b2 0x3e1e35d8c3e9f0b 0x11227c4c6c10c41))) (q (q (w 0x3e2e67b840f03ea 0x3e3633b86c10c51 0x289a7c7c53d0d99 0xd40dc4a278db2) (w 0x3e4e30182491f23 0x99410b4f958c0a 0x9840e74f978436 0x22da0e7c6170c36)) (q (w 0x1b6470f4f998bd2 0x8c45c58dcc9f37 0x394076873a9f3b 0x3e86278873c9f3f) (w 0x394a7d1c319027d 0xc4c1184e5395fa 0x1c2c38382511f4b 0x3ea608282f89f4f))))))))) (q (q (q (q (q (q (q (q (w 0x390e36184f31c85 0x1bea7d1cfa302d5 0x36ea7d5c6d9067e 0xcf437d4fad8f3a) (w 0x109c25c852a9f5f 0x20c2a74fb18172 0x148a7d9c11d0242 0x68a7dac10d0a6e)) (q (w 0x1cdc3bd80f71a92 0x1bfa7dbc79b0f2e 0x2b8419e82d3047a 0x127c20c423d9442) (w 0x23fc2078b569f73 0x60c35c86bb1222 0x2d5c2a588f696af 0x3eee3e383b296af))) (q (q (w 0x103c67b8a7f0a39 0x3efe19c8bb69f7b 0x186a7e0c4090a39 0x103c30d4c899912) (w 0x24227e1c1870306 0x14bc7094fc59a42 0x3f1e2d28fb49c27 0x32e27e4c3df0bf9)) (q (w 0x13a40654cb98d92 0x3f3632e8aa49f97 0x3a427e7c57115a5 0x1ad41704fd18cae) (w 0x3f5636a89089fa7 0x3f567ea854b1211 0x2fea5abcb5711d5 0x2f0428c4fd78d4a)))) (q (q (q (w 0x23ec0d78bfa9783 0x145c40a884b19ee 0x23fc4758593081e 0x1ae435d854d1222) (w 0x23cc36786d50d4a 0x3f5447b81831c1a 0x21345ce8b7e91f7 0x18c42078fc31fb3)) (q (w 0x3f0c2a688ea9f87 0x1aec48888f311fe 0x1b5436786b90d7a 0x23ec46b8fd511ee) (w 0x23ee3608c1691af 0x235c4844fc38cee 0x373e6e7861891af 0x1fd27eac7b50e2d))) (q (q (w 0xb827edc187030a 0x3f7e61e8fdd8d52 0x3f8636c85930e29 0x103c7ed88110a2d) (w 0x244447f86d90b26 0x243436786b90d76 0x23dc78e88eb11ae 0x235e70688f3195a)) (q (w 0x3dfa7f1c4cb0b99 0x33245f84fe5868a 0x19d2664ce79190e 0x235c4844a7194e2) (w 0x39e6039811c91af 0x151436a4fe78212 0x3d3633e8f4c9fd3 0x30f27f5c5451631))))) (q (q (q (q (w 0xc845334fed8d76 0x21ac471887f0df6 0x1ae448886d91026 0x5fc0c281830d9e) (w 0x235c46d81871206 0x2ad448841839212 0x1ecc7ed89090db2 0x3f1446f41838306)) (q (w 0x152455e41838306 0x61e2a48c50830b 0x48408e80850a9d 0x31461ec84fc957b) (w 0x103c61a83871169 0x152c2a688f711d6 0x1ae435d891111fe 0x5fc36786d50d46))) (q (q (w 0x242446b88db1206 0x2d5a0bfc183121a 0x242436786d50a9a 0x237a0bfc17f11c6) (w 0x5fe484817f1a42 0x23ba0c1c5790e15 0xb4a0bfc17f1fd2 0x1ab428743878642)) (q (w 0x235e1478c76916b 0x1fd246dc4ad0bc1 0x5fc48448df8dbe 0x238e24f8b7e82ff) (w 0x1b340bf853b11e5 0x5fe0bf88f30d7a 0x23ae36c888b0df5 0x1a2a477c1011e89)))) (q (q (q (w 0x23ce3488699095e 0x100a47bc05b0405 0x137c34c48ff806a 0x9ec59549038cba) (w 0x24461ad8cc2921b 0x2b925abc4e90bbd 0x9ec3484f4586b6 0x5fe0bf89089f8b)) (q (w 0x1ef22f3c3cf0bcd 0xf3c3f747bd879e 0xf3e1e787f08fdf 0x1b3a294c5430a51) (w 0x14e447747f18d82 0x21d62a4887491df 0x220a484c2ab19b1 0x15a451848838a92))) (q (q (w 0x1bbe37386ee9fb7 0x388a211c5390845 0x5dc5a14e2388e6 0x37663608dd89687) (w 0x3ec26e3c52f1b8d 0x3a40454fb18d8e 0x30063178c008117 0x18a266fc6c519bd)) (q (w 0x4aa312c6250d4a 0x13c46f3412b8c5e 0x37662368dd88c53 0x2e32699c6c31a65) (w 0x15e47864b8d8bca 0x37ce00a8df29bcf 0x15fc1b08cb515b1 0x3446bc8b6895b3)))))) (q (q (q (q (q (w 0xb5c169825b060a 0x1d245c482f30402 0x71c15887910f16 0x8dc1694b6982fe) (w 0x1e2c3a48b690402 0x8025b4c1c70562 0x18bc6bd82631bfe 0x1cda65ac12b038e)) (q (w 0xbcc0128d7901a2 0x20ec50f82d70bfa 0xac43c4878715c2 0x18bc0cc85e51336) (w 0xb5a6ffc17f038e 0xac43a48b690036 0x1b6c3504b699336 0x17ec4b484831ace))) (q (q (w 0x8045b488430bfa 0x1cd442a8dff0406 0x18bc6eb899b0f36 0xac465a85e5038e) (w 0x5fc095863b0332 0x32d637186a092d3 0x120c6b186dd0d41 0x17ec11c8969196a)) (q (w 0x266c5b488430bfa 0x804095863b1bae 0x17940e3862f0406 0x32d6430867496d3) (w 0xc143cb8c910f79 0x285438a823f04c6 0x1e8c44a8d4f0dee 0x20445ce8a210fea)))) (q (q (q (w 0xae407a80d30a32 0x1e5a069c17f1336 0x1c5411f8263060a 0x22546a786f7142a) (w 0x146c4088b9d1442 0x1d6c395841101ee 0x1e8e0bf899b0eb2 0x285411f83051bb5)) (q (w 0x288444a8d4f0dee 0x359e0bf8811173a 0x363c37b823f0f2d 0x1fd4435889110fe) (w 0x5fc174830506fe 0x3bc0a185549baf 0x1fd46a782cb08ca 0x1c6444888951442))) (q (q (w 0x102c20787ef1bae 0x1cdc39d8d670a2e 0x1e8c4cd80f70e62 0xdfc725414382fe) (w 0x1bdc50a823f060a 0x2e7451088951a9e 0x34c0a185191022 0x5fc1ed83e107be)) (q (w 0x1cec3f7886a81a7 0x104420780f505d2 0x291428b8519142a 0x50e0bf899b1436) (w 0x200c37d80d30a01 0xf7c1f0814310fe 0xdfc11f8fac81a7 0x1bec205840f060a))))) (q (q (q (q (w 0x285438a8d8f0dee 0x286c52288890a2e 0x34c27e88031602 0x67c16b40d382fe) (w 0xba65c084fc8287 0x2b9c16d47a387be 0x1c241908b818a02 0x1aa443d81269acf)) (q (w 0x376e2bc88be9baf 0x37fe1b08aaf0d9d 0x195c66186ab0c09 0x20164028cf69c97) (w 0x20fc786cf8b0bf9 0x200c4048b090fd2 0x1c3a7c5c5e51792 0x123c47f4fad8922))) (q (q (w 0x294c30186051fdf 0x2f244b98ff18cae 0x103c5bf8811150e 0x25fc4b8896d12d6) (w 0x152c2a2854d12ea 0x25bc35286bb0d72 0x3fce70686cf0daa 0xf525f6cbed0c31)) (q (w 0x1ad4016887b00e6 0x103c30b4ff58312 0x1fea7fcc5e51fef 0xd7c38747fb93ce) (w 0x15d43fd4ffb8cbe 0x3e9c68b4ffd8aca 0x167c5b1867f04a2 0x2994383865d0ff6)))) (q (q (q (w 0x23f44f38dab1ffa 0x14dc5ab4ffd8dce 0x207c2cd4fff8b4a 0x103c28d481f8f2a) (w 0x33dc6fd82f2a003 0x1b0c279852aa007 0x3d415c82f2a00b 0x2a1c5ee84fca00f)) (q (w 0x1d640774bdd9442 0x112a077c17f0e56 0x402620585170942 0x482805c2350349) (w 0x3cc7de500d8202 0x403e29f81269f7b 0xd4459089fb14a9 0x151400481ad05ca))) (q (q (w 0x161c28750119d76 0x11a6234847507a2 0x11a402982a70421 0xb840c686b50582) (w 0x11a2029c35306aa 0xd4c1aa810301fa 0x404408d80530312 0x13c408183d488eb)) (q (w 0x4044029818908ea 0x39e423440538236 0xb840c686b50582 0x11d61a983552022) (w 0x11a273cc54513f5 0x33f27fac1891fea 0x11d40c48e791562 0x14e1a8834500a6))))))) (q (q (q (q (q (q (w 0x3c9a23ac6850e51 0xb940d382a71cf2 0x842029c0531c16 0x3f442b4e7983ae) (w 0x3c847fa50138206 0xd4c1aa90110432 0x83c0934f21835e 0x3c8404286289feb)) (q (w 0x14c7fa81af0432 0x2ac473c82309e43 0x36a4234847700e6 0xd4c0c686b50582) (w 0xb841a88355068a 0x11a6029901105ca 0x11a4029820b024d 0xf440398b289cf3))) (q (q (w 0xb7c35a82c10a1a 0x11a40c480532022 0x11a473c8f211cf2 0xac41998b3a80a7) (w 0x236e46d85da88d3 0x39e607a80f701dd 0x3c8626f85770bb9 0x574139824f1f49)) (q (w 0x3e960b6816b02b6 0xbc4177804101f5 0x12402685229feb 0x40563f08418a023) (w 0x5fc2cb85991589 0x138426b800aa02f 0x2f660bf8bd889c3 0x21da648c17f1921)))) (q (q (q (w 0x5fc0e1487782fe 0x1cae0bf872a8387 0x1cba001c17f0005 0x5fc39d472f82fe) (w 0x1cc60bf87308e77 0x1e6a39bc17f0e6d 0x5fc3ce479b82fe 0x1e5e0bf87968f3b)) (q (w 0x1d1a39ac17f0e69 0x5fc111474782fe 0x36460bf8d908447 0xc2a562c17f1589) (w 0x5fc6df430b82fe 0xa2e0bf828a9b7f 0xe026c6c17f1b19 0x5fc7be438182fe))) (q (q (w 0x3e7e0bf8f9e9efb 0x273a0bfc17f1f6d 0x8627dbc5450a62 0x26ca80cc07303b6) (w 0x1e0c0e8501b8a76 0x1cdc3cd501d8e6e 0x1e7c1438ac4a03f 0x406e7db901aa043)) (q (w 0x22c2811ca2d05fd 0x1a4a812c9af0996 0x75411850278d16 0x1a8c35786eb05fe) (w 0x40ae395874ca053 0x40b60d187370ef9 0x348436786b912cd 0x40c62c98d38a05f))))) (q (q (q (q (w 0x27da752c5e51d49 0x215a819c6b90d76 0x276c00a800b0022 0x197426e868ea06b) (w 0x40e639d8464a06f 0xf940688043093e 0x145c28c85c3004a 0x2d64415850109fa)) (q (w 0x22444498895150e 0xdcc6df449f8b26 0x111281dc3b50776 0x186281ec4c10816) (w 0x40fe58482f30d3e 0x19c41bf8fd51711 0x44c2924fd58396 0x1a62820c4f50d96))) (q (q (w 0x123c7d650438cae 0x1c3c37485849f5b 0x66416b50458e12 0x41263258ac4a08f) (w 0x412e10c802d0425 0x3122826c5370bc1 0x57a827cc6f0d3a 0x2f92828c25304a2)) (q (w 0x4fa5f2c6250316 0x47a829c0dd0abe 0xbf2808c10b2022 0x415635a86a7021a) (w 0x148a626c10d1899 0x40b282bcf790866 0x40b616982d50046 0x416612882470789)))) (q (q (q (w 0x103c2088f9f0fdd 0x3e639780f8a0b7 0x2ce2111c2230705 0x34407743838a72) (w 0x16442c687f2a0bb 0xbf40ea8ba2a0bf 0x1ca25d1c6bf05f2 0xcc476d506195fa)) (q (w 0x418e1ed90389db7 0x14427b2c6c91ec9 0xc7a832c3f50a86 0x2ea2833c6ab0d66) (w 0x7a431550698d3e 0x19043238708a0d7 0x180c47f8604a0db 0x41be322864108da))) (q (q (w 0x81a838c04d0861 0x1ad428650738332 0x3af673d82df1d7a 0x41d631180570c41) (w 0x27ea83bc3951405 0x43417f50799816 0x41f629d89faa0f7 0x1b64069c59301a5)) (q (w 0x164c40b8b7ea0ff 0x26ac81a840f20ee 0x11b44fd854d0a96 0x27fc1b8847708e6) (w 0x41f44e683bd20da 0x27ec36a907913e2 0x205e0e38b88877b 0x41de07a80f72071)))))) (q (q (q (q (q (w 0x11b432182ab09d5 0x41ba83ec64108e6 0x1b54228907d0a7a 0x190432186030d1e) (w 0x11464f389fb0c8a 0xef44fd86b90e41 0xbea322c6470c86 0x8fc4b449e783da)) (q (w 0xac440b82d306fa 0x1e1c5848a1f15c2 0x6643c4883b0bf6 0xbe24b4c62f0bca) (w 0x38346e1506f821a 0x27ec236847308ee 0x19ac15e89e6a0fb 0x29fc505466b8d7e))) (q (q (w 0x42061ef8f8a93cf 0x8bc4ff8c8320d9 0x26f406989aa93ff 0x152c2a2854d206a) (w 0x25844ff86d90daa 0x11cc236822f0cd6 0x280c30683bd08ee 0x34e4fd907d0c8a)) (q (w 0x8021decd2113f5 0x25840e3847792d2 0x34c4a38199077a 0x24ac228862f04f6) (w 0x34e15386451406 0x34e0698c0b13e1 0x40521dec6c10e41 0x1e746dd44518e76)))) (q (q (q (w 0xc0c2048c108c8b 0x1812335c6c90c56 0x34c4fd492b8322 0x18147c8860281a7) (w 0x258607a8518928f 0x1a3a4dec5890bb5 0x30464ed89ff89d2 0x320e27e80251cf1)) (q (w 0x36ee2c98a350a39 0xbba7c8c2bd1cfd 0x149280aca45181a 0x41409250359622) (w 0x41f6042854920db 0x472841c0550869 0x152c4fd5085820e 0x153415484eaa10f))) (q (q (w 0x1904239846d0c86 0xc8c197879c88db 0x421c23689fa88e7 0x13ae50d8a0a88db) (w 0x1f24843ca21174d 0xde4845c3b32113 0x11b436a508d8666 0x66423b446d93f6)) (q (w 0x1a3a23bc62f038e 0x282c50d88251e5e 0x15344e689ab0b26 0x27c432086430a76) (w 0x190c60886d520f2 0x8a423682ad0c82 0x2e32608c22f01a6 0x30444fd4f2f87be))))) (q (q (q (q (w 0x190432189fe9823 0x282c2dc89cc93ff 0x40ae8158068939b 0x423e20b80f70a35) (w 0x41e44f8858b1399 0x162c2e188251436 0x190c32386b90e3e 0x190c320868f097e)) (q (w 0x27ec34784e71356 0x304450189ff13b6 0x190c114846d055a 0x34e0698641045e) (w 0xbba114c0fd1e05 0x1e44584822f8eae 0x191e083852288db 0x7b23abc0e501f1))) (q (q (w 0x3c5a4d5c04b041a 0x15c21949cd80ae 0x27c616783ba93b7 0x33924fdc6311f15) (w 0x1a424ffcba11882 0x34e06986410c86 0x19064498b591415 0x170a321c5931fc2)) (q (w 0x38141dd4a038b26 0x33965e68bc89823 0x2a041694e058dee 0x41e60cc82d29e2f) (w 0xeca70dc3791c35 0x14421950919556 0x42561c683c6a127 0x1c5284bc2b705dd)))) (q (q (q (w 0x145a84cc5950cde 0x215284dc40f0b2e 0x70c30d509d8e6a 0x428639b8dbea13f) (w 0x428e0ca8283040d 0x4296162810f1855 0xf9c2fe50a789e2 0xdd46d350a98336)) (q (w 0x1e5c0e287309b4f 0x42b61ee8444a157 0xed2857c7470efd 0x42bc0e850b186e2) (w 0xdec1ba879aa15f 0x42d6364862aa167 0x2ab285bc02f0a21 0x34c46b150b9810a))) (q (q (w 0x42f634d8618a177 0x47285fc0650895 0x3dc39850c180fa 0x43161b98796a187) (w 0x7ce1d981f31711 0xe7fa80030ec1 0x3ba23b0c02f0805 0x6441084ff58a72)) (q (w 0xb1461550c7837e 0x13f422185c2a193 0x3c260bc8f088887 0x1e6a865c0ed0e61) (w 0x16b46b550cd832a 0x43460a283b2a19f 0x1be2869c5ad1d9d 0x11410150d58c9a)))))))) (q (q (q (q (q (q (q (w 0x43661bc8716a1af 0x402e101900b0409 0x195286dc6150e35 0xaea86ec2db047e) (w 0xd5c68b42bb8e6e 0x2f742324db79b6e 0x437e2cb85990db2 0x4386197819d05b5)) (q (w 0x43523efc7df10c9 0xe8c60b4865866e 0x1e6a86ac6c10d0a 0x102c81c50e3856e) (w 0x152459c50e587c2 0xc26184886aa1cf 0x338a874c38f05f9 0x62c1184ce381a6))) (q (q (w 0xbf417f83850716 0x6c6ce50eb81a6 0x6c01182069b3b 0x18fc31e886aa1db) (w 0x43c61ed8464a1df 0x1d5a13fc27f0f2d 0x11923abc99b01da 0x1c6c38c84a50dbe)) (q (w 0x43d64cd80f8a1e7 0x1b7c43550f78086 0xf7c1ed90e520b6 0x4374437505b81ca) (w 0xe341e150dd8332 0xac40c98180a1f3 0x2ac02c50fb8332 0x1b84182871880b3)))) (q (q (q (w 0xd0c11b8200a1fb 0x3e2211bc37905da 0x43a287fc6770bd2 0xd6c4a750e98d8a) (w 0xa1413f5101917a 0x27542bc88ca84ff 0x440e32b860a850b 0x25c2882c5791ec1)) (q (w 0x40ac1014ddb9bb6 0x1cc43cb827f04b2 0xcb437e42599336 0x964100432d8dba) (w 0x43d212cc99b0386 0x1b8c435510781a2 0x1e140e946e38f2e 0x74e205840f08ca))) (q (q (w 0x13f2884c7050c11 0x120c37f50f1a1e2 0xbbc187886aa217 0x44360ca8796861f) (w 0x170a887c69d0ded 0x104487251119f72 0x152475b50e587b6 0x444e3748d4a9d6f)) (q (w 0x435a88ac5790309 0xec10150d7807e 0x435e86b851b0082 0x445e0c9833b05b5) (w 0x71c40b87130c39 0xef633b83bc8e27 0x1c2c466857913ad 0x1b9c39186c12233))))) (q (q (q (q (w 0x44762418652a237 0x19dc311511f8dfe 0x1122890c6c10bd2 0x1872891c41100be) (w 0x1aac3015125838e 0x1b043428b62a24f 0x34be07a8d2ea253 0x8c21c4c0d30711)) (q (w 0x34c58f423181a6 0x29560698a54963f 0x2e52436c0d310d9 0x34c5e34b9581a6) (w 0x2f4e0698bd2978f 0x2fca5c5c0d31715 0x34c5f84bf381a6 0xd1e069834697e3))) (q (q (w 0x2ef251cc0d31471 0x34c5334bbd81a6 0x29ee0698a7a94cf 0x2bf2447c0d3111d) (w 0x34c6584afd81a6 0x33f60698cfc9963 0x2db2684c0d31a11 0x34c68f4b6d81a6)) (q (w 0x33c60698cf09a3f 0x2a4a8c0d312a1 0x34c149400b81a6 0x4606980108527) (w 0x34ca00ac0d30029 0x34c6ef4d3381a6 0x37be0698dee9bbf 0x37d26fbc0d31bed)))) (q (q (q (w 0x34c7164df581a6 0x38de0698e369c5b 0x32ba63ac0d318e9 0x34c6644caf81a6) (w 0x33ee0698cfa9993 0x2eaa642c0d31909 0x34c66f4bab81a6 0x108e069842299bf)) (q (w 0x3e9a754c0d31d51 0x34c7294fa781a6 0x2ac60698ab09ca7 0x3dda7c0c0d31f01) (w 0x34c7ce4f7781a6 0x138606984e09f3b 0x3c9a7d2c0d31f49 0x34c6f94f2781a6))) (q (q (w 0x2e8e0698ba29be7 0x2f92830c0d320c1 0x34c8144be581a6 0x40a615b886a81a7) (w 0x40ac0fb87fd04fd 0xc3a0fbc99b0e62 0x11f42e6427f856e 0x3bc39d817708ca)) (q (w 0xc22187c0251336 0x3f44164309856e 0x40a636e90288ffb 0x40ae0c8827b0401) (w 0x218a750cea10405 0xddc3cd512b8016 0xd0639a8340a25b 0x44be00580151069)))))) (q (q (q (q (q (w 0x78c14b867b1965 0xaf443d8c38a263 0x44ce39b90cc90f7 0x2c00a8011106d) (w 0xf0c1a28ab0a26b 0x2f2289bc395078e 0x321c67e5139950e 0x29a4800513b854e)) (q (w 0x44fe0428c92a27b 0x2fc273ec1af1cf9 0x44895514183aa 0xa641c4512b802a) (w 0x3dba8a1c3c30792 0x8f48164f6f8356 0x451e03981eea28b 0x3a5a7aec1ab1eb9))) (q (q (w 0x207a74bc6c5020a 0x154e34d85531afa 0x35f6201807d0435 0x118622f84610b35) (w 0x166e52a8ab1077d 0x452600580150f89 0xd241c48ab1078d 0x347a8a1d14306b2)) (q (w 0xe8c763514b9c56 0xb7c8a6cb6d1d8f 0x1b9c6d7914b0d52 0x45462f285faa29f) (w 0x347a8a9c3a30461 0xb9435481a71dea 0x3e8c0b8515585be 0x73a8abc103016a)))) (q (q (q (w 0x24401b41cf9af2 0x456e19986fea2b3 0xeca8aec69d05a5 0x457e169902d046a) (w 0x4586191832f0f35 0x42e28aed15d0df5 0x19fc5b650b98a92 0x4596208851aa2c7)) (q (w 0x459e0c6818905c1 0x9da89fc549227d 0xe8c39242778746 0x45ae8a68cc2a2d3) (w 0x11d2625c4bf1895 0x2e2a23ac6c10746 0x1a940c787290746 0x3dc8b2516d8dce))) (q (q (w 0x45368a68a64a2cb 0x5845c5828f0185 0x45be048815b02be 0x42e28b8c0af0185) (w 0x2e2c53251738812 0x1b9c391839f22eb 0xa7411851778d8a 0x85610a91798522)) (q (w 0x57404b81330461 0x68a8bdcb8b02be 0x6bc5f1517d8ef2 0xe741cb8230a2ff) (w 0x8441338bf2872f 0x2c9c03e81ad1426 0x1b240ee8f6505f6 0x46064b382bd1226))))) (q (q (q (q (w 0x2db28c1c56d12f1 0x40dc384869904d6 0x1a528c2c65d09ba 0xd345b691790cfe) (w 0x197438387090916 0x4c47d251878dce 0x35ee6bd83b6a313 0x462e8b385ad229d)) (q (w 0xb4a8c6c3d9227d 0x45d28c7c32f033a 0x45d28c8c57904ee 0x16b48c85129a252) (w 0x44a62bc9128a323 0x45228c9c281017d 0x4489751498022 0xe161c28230a25f))) (q (q (w 0x22de7b286b3116d 0x145a8cac2bd1ec9 0x33041185173a2e6 0x39ec73b51979716) (w 0x74273bc1211952 0x97e8038d2f04be 0x5742cdc1330b35 0x466e33d8be4a333)) (q (w 0xefc24b82a50149 0x166c52a919902b2 0x46661b881708b37 0x2bee5b6839715f5) (w 0x414875519d86be 0xaf41728aaf034e 0x43c639d90f0a1d7 0x6bc7f28ab10435)))) (q (q (q (w 0x3cce0398f329fcb 0x43c28c4c0fd2311 0x2952878c0e901c6 0x467e1e183c90532) (w 0xd641a48ab119f9 0xe2c1c24ab1a33e 0xb9410783be870b 0xe2e13081d0841f)) (q (w 0x418a8d0c5491ead 0x45442b506387c2 0x35a46018afb021e 0x262615e88f91312) (w 0x462257dc07d1035 0xe5c7d451a38026 0x469e1318672a34b 0x17728d4c7ef11bd))) (q (q (w 0x2f5411851ab89aa 0x35741d951ad872e 0x46be1538bc69abb 0x103c8d8cc970a2d) (w 0x396432b9126a367 0x46d63c087f2a24f 0x46de5c4838b0e35 0xf7c831873b2351)) (q (w 0xe2c38e51a987c2 0x32bc1e2438b9712 0x45de2bc9176a373 0x327e5d2833f193d) (w 0x152c4a48bf31ad1 0x46ee0828ced0242 0x3dc45d38ce513d1 0x297c46889490672))))))) (q (q (q (q (q (q (w 0x23728decd110a96 0x46f28dfc18916fa 0x2e528ddd1bf2376 0x24fc35f91bd820a) (w 0x46ee8df91bb13ba 0x47068008a7f19ed 0x25228e1cc951271 0x162c8dd51c59a42)) (q (w 0x26244ef51bb8b26 0x33b45b64989927e 0xaf416f8a051132 0xb841cb81ad18d2) (w 0x25228e3c2bd1806 0x26248df91c71caa 0x26262c585932376 0x40028ddcab51299))) (q (q (w 0xf6422b4a7f94fe 0x47265bc8a06a38f 0x337c1738b271729 0x1afc5be8c03035a) (w 0x2c9e2c582bd2392 0x26245938e971299 0x4724c4d1bf0b16 0x26b41ef91b300b6)) (q (w 0x4148ca89f31eda 0x41455e8f7113d2 0x34844c4851309f6 0x22646784989a38a) (w 0x3ea48a090ea964f 0x208266fc97b071a 0xe5c08782fb2282 0x6b45ca82bd022a)))) (q (q (q (w 0x1afc5be82df1806 0x43e8df82bd19be 0xc14131823f0681 0x285471086fb0dee) (w 0xc841b743418db2 0x262408791c486df 0x262669b8ec2821f 0x337e16f8b6d18b1)) (q (w 0x301a678c54d1dd1 0x47044f94d378356 0xa4410881bf03b2 0x6b4509807d17e6) (w 0x242c07e8103132a 0x2e9a774c9ad01e6 0x3ea619c8f7199ca 0x43ae07e81031329))) (q (q (w 0xd028a0d13b12f5 0x225437d8f0b028a 0x39944088b9d1442 0x1b642c98c810a32) (w 0x3ea477488d0a32b 0x166a8dfc187135a 0x166e1a98a13159a 0x46544ee91bf2281)) (q (w 0x43c4b1890b01e6 0x450633d8622959b 0x17942078bfd0bf9 0x644105914113e6) (w 0x1ac416f82e117e6 0xb0409880df0d4e 0x47402d807d132a 0x21f25fec90b1e66))))) (q (q (q (q (w 0x3c8426a91bf8ace 0x2ff28e2c5df0bb6 0x2ff60c389ad07be 0x2b3428984fb157a) (w 0x20ac76189dca393 0x1bec4d688891eda 0x472446883391f52 0x44ea566cacd0db2)) (q (w 0xa9c636513b9216 0x44ee89d897a98db 0x2efc68a4acd959a 0x61c7744d158462) (w 0x472e2d691c4a393 0x3f8a5fed1c917f9 0x3ba455e4fe382f2 0x2fca774c51309f6))) (q (q (w 0x43ac0d68a131f2e 0x3ba6774890b010a 0x3e5e14881d70431 0x3ba428984fb1579) (w 0x1b6c40f4bfd97fa 0x146c28c86fb0946 0x2c0432588111112 0xf7c5e48c651726)) (q (w 0x297c65490ea903f 0x207c774c9ad0b7e 0x207e19c85bf01e6 0x27cc20785530a2d) (w 0x222437d86d7199a 0x2c043258811108e 0xf7c5e48c651726 0x472650385ad0b7e)))) (q (q (q (w 0x207c8e48f6d1359 0x25ea40fc8d10672 0x242c4cd881f226e 0x207e5fe8acd140e) (w 0x38dc1bb8d7b13e5 0x162c2c684bf158a 0x40f472685cd1aae 0x1f9441388471112)) (q (w 0x1924326864b0f92 0x2f246328b931602 0xce40bb890b07be 0x13f420491c69af7) (w 0x12fc50d8a9f0a36 0x1bfc511887f110a 0x38ca89bc1770672 0x1e7c37d808b0d36))) (q (q (w 0x2c042e6883f1112 0x2e4c27e88271012 0xeda045c33902ee 0x40a456283770502) (w 0x22bc41788250fa2 0x38ce25f84e70b9a 0x355c30d81cb1589 0x204440a8a211096)) (q (w 0x115c4f984090a36 0xf642f78e331c6e 0x192c82f877b0116 0x164489b86490c9a) (w 0x7c47328eb50b16 0x21419c81771216 0x207c4ee8d7b135a 0x266c5668a0711a2)))))) (q (q (q (q (q (w 0x38de087896317fa 0x1dec39883e70115 0x1634326864b20be 0xc3c27e408b8b22) (w 0x222454f882b0a02 0x164404586ff110a 0x464a045c3390b1a 0x1d3c3cd84a700d6)) (q (w 0x1cdc45784bf1c66 0x3c0c32684570e5e 0x2e4c37f83d907ce 0x10243aa8a211ae6) (w 0x209c34d86db0dba 0x171c5db8a8f105e 0xce40bb81f10116 0x27746bd89ad010a))) (q (q (w 0x2b3450388d1103e 0x3d40798bfd1336 0x43c4b18e3701ee 0x25ec4858cc880d7) (w 0x1ae5668a0700d6 0x2bc43e8b6d15c5 0x13a462285ab0b42 0x3db2045c90b1d9e)) (q (w 0x21f2187c9ad1dd2 0x431c8e044a78b56 0xa447c189f3101e 0x2f9472e8696903f) (w 0x64440789f30cf6 0x1cc4ca82c105c2 0xd34148881f00fa 0x26b4485851316da)))) (q (q (q (w 0x2b362d591aa903f 0x1c3c374865d10fa 0x6147fd881f0e16 0x2ff609d8e5095c7) (w 0x26545fe890310f9 0xa4408e807d00e6 0x240e502890b16da 0x1c3c374865d10f9)) (q (w 0x281456689030e16 0x82416e408b8116 0x1a5c312881f057e 0x27cc33c8b2317ca) (w 0x286c28d90010812 0x3adc4d68bc91006 0x15d443e85ab09aa 0x2812104cae30aca))) (q (q (w 0x1a0434a408b8116 0x207e5b687050522 0x15d443e84d5196e 0x2814485808b0aca) (w 0x202441f820901e6 0x281418783df1792 0x284c875490393ba 0x453a571c361157a)) (q (w 0x164c503858b1216 0x2b8c46881771cca 0x2b8e27d85130b7e 0x43ca5f2c0731329) (w 0x2eec4138c459ae6 0x3b0c6968593093e 0x21f26bdc17706f2 0x16fc55e4e338b66))))) (q (q (q (q (w 0x311271bc4fb0a26 0x2eec07488270e76 0x3b0c6968593093e 0x31160bb83791312) (w 0x2b8c728c0f31c6d 0x164c51a851895c7 0x28145718902946b 0x2b8e89e8bc89207)) (q (w 0x240c4bd8355233d 0x1ae485806b140a 0x181424882911af9 0xb946678e7d17e6) (w 0x842481c1af030e 0x1ca403e827104d6 0x35f679983a3132a 0x242c27d890311d1))) (q (q (w 0x333c47248e98de6 0x239637981af05c2 0x27744f483a711d1 0x47403e899491d3) (w 0xfbc73e49039e66 0x16ec2d9854f10fa 0x2af48758d7d1d76 0x242c1728bf3126e)) (q (w 0x6bc17086af0d52 0x6bc47282e49afb 0xe9c28984fb1afa 0x23968ca8a070b7e) (w 0x2af26bec3d91725 0x16fc4728e5d81e6 0x144c4b184fb11d2 0x44ec03589e9021e)))) (q (q (q (w 0x6bc6678bfa91cb 0x39f650289e911d3 0x5c2774c36105c9 0x301c1184f8384ce) (w 0x3fee2478402980f 0x1ae03588e51cf9 0x301a28fca1b0a3d 0x9945b68f7f1996)) (q (w 0x214472c2170436 0x3d48314c07835e 0x39f607e88349997 0x2bea672cce50df5) (w 0x29541e14afb8582 0x431e656806a9eff 0x1b6c36e864d2091 0x2fcc6728c6504ae))) (q (q (w 0x31b2824c2e50642 0x339450a894f0642 0x31b636c85931f52 0x46042c98bd90681) (w 0x1794326895d0fe2 0x6442fe85ff0d36 0x1ac4cd81412092 0x1f9481e889111c2)) (q (w 0x20fc58088891726 0xd060878bc91012 0xd0445e8c6d205d 0x2f6c4ac8b931122) (w 0x1ac087896512a6 0x33921a0d0c70bda 0x41261728c6d8642 0x164c37d8a471e15)))))))))) (q (q (q (q (q (q (q (w 0xd4c82489a312d6 0x412636c82e50642 0x3ccc42b8c6d1591 0x31b636c907f035a) (w 0xc844518179176d 0x206c4b58ac91e06 0x4654799859b01e6 0x6b463689a30b26)) (q (w 0xd0486386d92092 0x3bdc1704c6da2ce 0x2782824c06b1def 0x40cc3675137956a) (w 0x20fc2fe85e52277 0x44f61ef8bc91012 0x44f48c0cab51361 0x31b4824d0490322))) (q (q (w 0xc848cf4c6d80d6 0x23247d48ce512e2 0x3ea636c907f11f2 0xb847998afb0239) (w 0x228c1b7820e95f7 0x69c52a8f03023a 0x31144b58afb0312 0x465407980f501ee)) (q (w 0x3ea446189a30b26 0x1cea107c99b0db2 0xdbe5068465211e 0x1ac636820f2091) (w 0x27d2107c341218e 0x2ad450443419816 0x164c505834098db 0x2f244018a1b18da)))) (q (q (q (w 0x431c10789af13be 0x1924631420f80d6 0xc84303860507b2 0x256c0d78ed5199e) (w 0x318e0d78ef68683 0x6bc57d4fa993aa 0x41fc8ca89a501e6 0x2ad44f64afb9f52)) (q (w 0x32b457d8ef7035e 0x83c035810f0682 0x2bee5f982e48683 0x83c1a08c6313d5) (w 0x1cc482f420f80d6 0x3cae2338f2a8683 0x83a7d4cfdd187d 0x332a107c06b1e3a))) (q (q (w 0x283480084450b1a 0x332e8b2840f1416 0x2f2265bc7d7196d 0x431e42090499602) (w 0x44f61ef85e50bfa 0x1aa8c9c7d70bf9 0x19b431151c98d9e 0x473e5448bc8a39b)) (q (w 0x233465689d71d86 0x64489e903312ea 0xd841aa806b0d76 0x1b5289ec20f155e) (w 0x105c39d4a5d94ba 0x35ec54780e901c6 0x29742c981771312 0x269c4b589b11186))))) (q (q (q (q (w 0xd541b0913d12a6 0x472435c86bb155e 0x1ac1078ef71336 0x3b044ea4d7b821e) (w 0xd844b988cb195a 0x1ae44f68aaf06aa 0x1b3c35d89e3081e 0x83c0358d7b134a)) (q (w 0x6bc58288e49af7 0x1cc1eb8b8691cb 0x6bc49b88e500fa 0x3c7410784fb1af6) (w 0x1e44779406b80d6 0x11143368bd0841f 0x1142472c40f1ff2 0x1ecc1784b05808a))) (q (q (w 0x2f461b08cb6970f 0xbde20b81cd05ed 0x39926bdc2570461 0x38c0bb8c4501ee) (w 0x69c1184ef38b26 0x3bde16f82e5057e 0x286c1b7513d97e6 0x474620a87a6a393)) (q (w 0x24fa8e9cc0b13ad 0x475e4a491d5995a 0x475e8eb907f2375 0x24ca8eccc0b1285) (w 0x24e44a5810f23ae 0x25328ebc06b1292 0x4928edc6d30d72 0x13f28cad19501e6)))) (q (q (q (w 0x476c4a44af395e6 0x21464a893f232a 0x43c49989491566 0x475c21b806b1296) (w 0x1ac6568948821f 0x164c74791d8a32b 0x25048ca893f1292 0x25248dd806b1272)) (q (w 0x1ac4a48f1d00d6 0x180c0d88ffaa32b 0x294c36786a517f6 0x25242f686f314a2) (w 0x25248ca8f1d09f6 0x21f2035c06b021e 0x29a48b2410f826a 0x222437b4a699792))) (q (q (w 0x13f45798b010d36 0x21f27fdc64b07ca 0x18944f9519597f2 0x7e00f8502a377) (w 0x325e8b28411192d 0x475e5b182751f4d 0x2e2a8edc5790bb5 0x225463951dd9dea)) (q (w 0x145c40a8b9d1096 0x31ce20a85990cde 0x34848efccad12b1 0x207e26a881ea3c3) (w 0x1794472864915e5 0x1fa44018b0907be 0x2c7a8f1cbc91012 0x479689f90b909ca)))))) (q (q (q (q (q (w 0x162c8f3cccd13e5 0x46fe2bb91bea3d3 0x47ae32c83ef0c15 0x14628f6c58b1999) (w 0x200c50d8ae323d2 0x16ec71951e99792 0x47be14886969c67 0x19fc10c826d0e49)) (q (w 0x45541a68b6d22f2 0x47c61cd9178a2ab 0x3fca8f9c3df15e5 0x312c34b51f59e6e) (w 0x15942ba912a9897 0xf0c3328a54a3ef 0xb342fe51f98e12 0x2a1c41d87f50a06))) (q (q (w 0x40648258994859b 0x46947b2829d058a 0x40660ee890b020a 0xbc48d2cb930f65) (w 0x2bb28fdc2b106f2 0x2d6c78551fd833e 0x35728ffc5990816 0x43ac0924d5d86f6)) (q (w 0x297c0428ebb2403 0x48162048516a407 0x10d23fec1030ff9 0x10d622c845d0956) (w 0x240a903c66d0c49 0x182a904c90b2312 0x1ef2905c1b107ee 0x1fd45ce87f32002)))) (q (q (q (w 0x1ee41ed85990b2e 0xbc48fd899d0f66 0x1ef61bc86d90562 0x5fa8a2cae12289) (w 0xbc41698d7506ee 0x1e443a48a21047a 0xac419988191022 0x1f443a4915ea3f7)) (q (w 0x3dc07a88eb241b 0xac419983790f7a 0x179c8478f9e8f7b 0x2f745ce87a105aa) (w 0x165c57090df0fea 0x26743d987b90b32 0xccc36c837905e2 0xe5c5d145e78562))) (q (q (w 0x331e66385169747 0x119273ec1031cf9 0x1b6c7cf87e5207a 0xf7c6728a691726) (w 0x17dc8ad50df9ff6 0x2b845108b9305a6 0xd02907c2b10666 0xbcc28d8519008a)) (q (w 0x3b490787b31022 0x258c1588be101ca 0xccc4c980f3020a 0x77467b89f28683) (w 0x5e42665211837e 0x171c2e18801099b 0x423c506858d1f3e 0xdbe07680e506de))))) (q (q (q (q (w 0x146417984a31609 0x444428b44a38a36 0x1462888d05f160b 0x48565d392139736) (w 0x485e4ad8f7112cd 0x41fc5f090df13d9 0x485290bc333242e 0xac425152158b26)) (q (w 0x22143ab87408947 0xccc1d58ba70086 0xb4c2f886f88e83 0x48665708a210fea) (w 0x8640428ce51345 0xecc59e827b037e 0xde490c87c90f66 0x27544f082b10db2))) (q (q (w 0x26c290dc33312b2 0x2a441dd4cf199e2 0x1d0490a521d8b9a 0x3ac4c447418666) (w 0x48868798b7ea43f 0x104464b803d181d 0x2e945738edaa447 0x282a913c2b1244b)) (q (w 0x7ba535c3df14d6 0x1d044b3522984ca 0x48ae90688968e83 0x28d41bc8f1f0082) (w 0x2f8407282b108d2 0x10448a2522d8666 0x132c2e68b5f104e 0x474459805b02f2)))) (q (q (q (w 0x3949168cf11e06 0x7c43a082b117c2 0x13f2678c99b0666 0x2a1c44a8b0d20c6) (w 0x3d407b8811173a 0xde46dd8b7f18e6 0x1fa46654dbb881e 0x332e40188091436)) (q (w 0x265222ac4b508a9 0x42743295145858a 0x28ac7ae8bbca13b 0x46240b584030baa) (w 0x1a627aec1311e42 0x3d742e785d320a2 0x2c4417e820d072e 0x4c409080df0d4e))) (q (q (w 0x1cc0408995058a 0x430448584fb023a 0x3db463788d113ba 0x281436c89dd020a) (w 0x48643d9420d80d6 0x1b6419985e705e2 0x1ef22f3c3790562 0x462636c833319ca)) (q (w 0x7c41068963061e 0x27740358a051326 0x281c2d68e96841b 0x27744bd820d2433) (w 0x1aac2188620a45f 0x1b0466686771c46 0x144c2f68ae313e6 0xa7453d5231886e))))))) (q (q (q (q (w 0x27a40d88f390436 0x43ac081807d2462 0x2774079890b0b5a 0x48c64bd820d140e) (w 0x479652f91e51359 0x48c64ee922f2462 0x3d725eac39b17a9 0x43044818f031e66)) (q (w 0x277421b890b09f6 0x3d7626a887c9207 0x242c7d285dd026a 0x240c8e252339e42) (w 0x16b413b8bd50462 0x834503890b13ba 0x48bc4b1922711a2 0x4794918806b12f6))) (q (q (w 0x102487f420d93ba 0x47ec800851b13e6 0x281c07290df13d2 0x258c00c907f17c2) (w 0x264c079810521d6 0x240e71b806b0666 0xd060358ffb0681 0x196c2c58a7b1e71)) (q (w 0x47ec90581b10a32 0x214485834113d2 0x281c87580190206 0x2f8407289930bce) (w 0xccc079810512c6 0xd064d68a0500d6 0x179e5d38a471e3d 0x1cbc39887dd2221)))) (q (q (w 0x209c1b784a301ee 0x483c7fd87b31022 0xccc5f080ed01ca 0x240c1a08e3686df) (w 0x836502897b041a 0x16841a0c4df10f9 0x240e2f085db11b6 0x102420788b713e5)) (q (w 0x480c4d648b78a2e 0x31245e388d0948f 0x242c84a89630562 0x2a242e14e37854e) (w 0x38dc0354a898a02 0x106c20d140a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6287759922768338584462920419164164),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,1531270603892400133),(20,130868728892618215167950853),(21,62871669684270893469147278),(41,1008923427472842921),(44,7305658333200229924999),(53,6235476935654773530676),(56,74961075566961964667256977),(61,9150580475938649784477),(69,74961702841831613296459900),(71,14315015698960621871108),(105,76473819180403598646591638),(106,1270064574820999191),(107,15975105562108967944211),(119,19949194611137382822494212),(124,2435213424755130548228),(135,1117005970977038491),(149,13208364209366676987945),(161,11363649242107861958661),(177,1004423673720004748),(191,28317776298909169624835092882556359134184931999748),(192,28318010464902690997973752619012672195767316824068),(193,1139548159779242141),(194,15101296841),(195,15101141161),(208,10773132750418941878276),(209,10773348923201055662084),(210,10773348927599370608644),(217,99517413433477),(220,810742502202318980),(221,1026915284316102788),(222,1026919682631049348),(225,2150190453584585897409895756611588),(231,7261830578286269596025549368918039),(232,10847144907794660253702),(233,144294679154188313281223648958407906746374),(244,819750800968704134),(245,1035927981531660455),(246,1035923583082487942),(247,1035927981531652230),(249,6491138615640223706682639711019045),(251,421971238626510478211339006128324262019076),(260,5132063715992114001716446677868566),(262,76171476981948816066011221),(263,1950163645703274518),(266,6862949995027451101320),(273,38085074311363111413989420),(276,11342602385),(279,886458763716739087169086742566),(280,102266259734690),(283,28867958020458762706045726030857752341798705135639),(286,1878069767647412269),(300,3300654586388159914529773949965984495220867076),(303,767611684168205080125381959686),(315,140202632142998),(319,15238406774648604123174),(322,9335079443514820132892),(325,32038895664264827462058000),(329,869296994543485073),(349,163425616602537183589726994436),(358,1032478868838883080231423868981),(360,11363464595622852853780),(372,3837305617285277843464),(379,31435871731106798842855431),(380,104465886920854),(384,2892073),(388,1860040526267899959),(389,262462330902642123870004674578),(391,136354542723144),(392,126035017979635242799349786),(397,1108009767241474203),(398,936835043887792261),(406,1711436585125765149),(416,1117016417277452494),(419,869298643609600157),(436,1135012671898681500),(439,1393940871913751133015030923547563626890453045),(448,38085074315869460290191404),(449,118210990096529),(450,869299743725289634),(451,1387212592636117028),(452,1148524020670759074),(453,4259864331906035996931539528247902600201306118),(457,140200685994159),(459,105015642783906),(469,4686035998007800414273),(478,140204511649982),(487,216060880781411),(488,887298196832829572),(489,896305396087570564),(490,950348591616016516),(491,124804368744580),(500,32946918275626545650696196),(501,11953940565911115702276),(512,1026937276964864197),(513,954875284611965060),(514,1026932878649892996),(515,1026937276964839556),(524,12027736546106405347334),(525,12027736550504854511622),(529,1031448024156020871),(532,999917878962151559),(535,1035945575865450695),(536,963883583378350214),(537,1035941177416278150),(538,69521204585161854402232454),(545,106398016348958336475537417),(552,252563344724350999821138575364),(554,65289669037080275546398856),(560,1576329145255452749),(562,15053020595190753755202),(564,4686035980413466746918),(566,1072180899449401205105204060198),(567,932334193106534532),(569,15089914069593136472110),(570,1148555359436914863),(571,38387195256937462955900969),(572,119860593524899),(579,15385070990219155111948),(591,7768477347008829157950831796592706),(593,465557787601701686410377495908869700993028),(595,1117016417613070540),(614,831925025839625061987854589985),(615,123709555335369),(624,1013429776952729733),(629,1860043277261791305),(636,981902380739747986),(639,29319919496390568237596692),(644,9335065929974743187652),(655,1860038328989564950),(657,999917878962077846),(660,125908377215123),(665,1135037413527748780),(666,16711950551),(681,487305287266716348077906407224620857499714),(682,1932111316660215834),(717,869294245227544733),(747,9408852908468806017232),(755,38388006895679900658139191),(757,15436906723),(764,13135149190774271000644),(786,130857387475110),(788,1026939476592099475),(800,1724935288440676425),(801,38388006954235494054682697),(802,33551602663459632861003820),(803,122060287959238),(808,1639378441399468076),(809,1639370194458083372),(810,1639378441399271468),(821,56829324605287432133439569433671221335),(825,1648378493358686254),(826,1648386740299874350),(837,1144045712428351662),(848,237502699683890),(881,1022658160017017101776014655532),(882,14905536733288342437946),(887,1148555906575147164),(905,59489240672820323180530519413730222121),(914,140203706269886),(915,125355601207437),(917,1751936540138848260),(918,999903581418209427),(919,1769950938648330244),(920,1787965337157812228),(921,1860020734655873062),(922,1751958533056086060),(923,1823994134176776196),(924,3318039),(925,1842008532686258180),(926,945855437886111891),(927,1878069768117198868),(928,5152182687284335089270027658379317),(929,31133308234815862091358230),(930,20737335316),(931,1769972931565568044),(932,3547445),(933,563017030879059988),(936,1148555359436914878),(937,3481873),(938,3547409),(939,3136189716049103593478),(941,3252501),(942,3318037),(943,2629943),(944,954875284611965065),(945,139104060145843),(947,3318043),(948,3350811),(949,2629917),(950,25692182694238466236121100),(951,3547421),(954,3318049),(955,3350817),(957,3252517),(960,3252519),(962,3350823),(965,3547433),(966,3481897),(968,3547447),(969,14352044320389790793794),(970,14499618272979467206722),(971,1783483730447679532),(972,14794766178158820032578),(973,1819512527466643500),(974,1842030525603495980),(975,262470492148165809933201719312),(976,14942340130748496445506),(977,3837377677628564643848),(979,29319919505397767626555414),(980,3121461),(983,1026930671908069381),(984,2548009),(986,3137847),(989,1950092727203282982),(990,1416267478904454439257009483479611890809085992),(992,3350845),(993,257511175503540295367743766536),(994,756685010740740136),(1000,3547457),(1001,3187015),(1002,2150183033198643116711202311913476),(1003,23958560836),(1005,3219821),(1007,1472738107891236910),(1011,3449161),(1012,3481929),(1013,3514697),(1015,224307217989731),(1016,17114800359),(1017,14610298737421724516418),(1018,229256362475570),(1019,231455385731122),(1020,14757962780698666025018),(1021,1026940575633997924),(1022,138548599619708),(1026,12581143384562709635110),(1027,563017029335351316),(1029,3984965149813551734820),(1031,31133566489239492302766102),(1033,11437553318590417379366),(1035,11437445230550093045801),(1037,900800198816596040),(1038,954843394345042004),(1039,626465670110148971608518500514),(1040,864771401797632064),(1045,3514721),(1046,1134987379439861884),(1048,1143994578694602878),(1049,963850593599782998),(1050,819735405523927094),(1051,1035908187637710950),(1053,3416421),(1054,3449189),(1055,3481957),(1058,13245230659421577183240),(1060,3449191),(1061,3481959),(1067,1008886589873487968),(1073,810728206269186100),(1074,14020088513049668362285),(1076,657604719426961424),(1077,227057339220018),(1078,1040435979809554582),(1079,881506399244266231986032812052),(1080,107598382910851808959569961),(1081,126034354072493372836585513),(1082,127008694149255),(1083,51177427936563469212387987541813526534),(1084,8449581680390435315848),(1085,125356607971496),(1086,136354073264332),(1088,936843839980814476),(1089,125909182521477),(1094,3137877),(1095,105015844151461),(1100,136351724003460),(1104,1040455772025577638),(1114,138003474981060),(1115,846825947024285736824235286601),(1120,1544768760739938326),(1131,936844941103079560),(1133,123709823844559),(1135,1878070870179274802),(1137,12618144956902162440271),(1138,7261914798103529965190195475718212),(1140,139103590326441),(1141,237503035449404),(1143,127008023060627),(1145,1144044063160664238),(1147,10921089541962360733732),(1149,1148557009174192318),(1151,954875284611965093),(1153,136354543141080),(1155,130857253478605),(1156,140200686092433),(1158,139101174210609),(1160,1139548160047718557),(1166,1139548160584810669),(1173,129757741858853),(1179,125906229469331),(1187,8707894651362471149736),(1192,9408663734191759048854),(1200,1540282755446136851),(1204,89767428043307229095829545),(1212,981897982156210240),(1216,126035128835749417312296977),(1218,9371972920119111884869),(1220,38386973832974677137661972),(1222,1013431976714764495),(1223,1148541614803321039),(1224,7859263343234412232836),(1226,136349240836228),(1228,8117540287060575830148),(1229,67),(1230,4685896380920115945494),(1237,1035925232752582793),(1246,623989790068521253647528067228),(1254,9076770979996205637767),(1261,1035941177416278183),(1267,1616848897383784521),(1272,96716463884617087231197205),(1277,31133566489239492303028265),(1279,272378244514577812723161440294),(1281,1585336894333050960),(1285,1540287703718486089),(1286,1540287703919812687),(1287,1139547059999383580),(1288,1107989974220185750),(1289,103366241099909),(1290,1720444885033271358),(1291,95118830051482),(1292,9408812373322977894598),(1293,3383639),(1294,12654934852911363571720),(1295,3383607),(1296,3416445),(1297,4612172460518827065376),(1298,4612235516962065334352),(1299,4686036004055785652256),(1300,1139540462392541341),(1301,131401304367238),(1302,130857387319462),(1303,140203706269907),(1304,120960977666261),(1305,13023973324872827199510),(1306,4685909891719199383574),(1307,1116968033194614833),(1308,8301953676907440742550),(1309,138003475005653),(1310,1139540462862532821),(1311,140204713017564),(1312,9408839395470833500310),(1313,140202229817554),(1314,3383679),(1315,136350784028744),(1316,103364630306956),(1317,10134519894),(1318,972894631594893445),(1319,981885336094474395),(1320,1067452076055625780),(1321,139104932896988),(1322,106115691282594),(1323,13208364209916567396422),(1324,136903760969800),(1325,14563311688),(1326,16710893640),(1327,14563409992),(1328,3416349),(1329,2892061),(1330,140204712886460),(1331,12953551010),(1332,3726634162791054237703),(1333,31133566520765790011596820),(1334,3468379745758919294996),(1335,37783433354935644885319712),(1336,311994441502525245713119985710),(1337,1148524018187550862),(1338,194070111248406),(1339,3137889),(1340,38387453493361538668937248),(1341,1148544913472061602),(1342,16711999704),(1343,1616848896913907734),(1344,2548021),(1345,140200014823574),(1346,140200014921878),(1347,3416405),(1348,436900846606352404),(1349,139103590695108),(1350,1544788004810915872),(1351,436900846740488224),(1352,2892097),(1353,1445708813008764960),(1354,240188780329896536974230421536),(1355,2629941),(1356,11400380605617169367072),(1357,968378385771675798),(1358,8523368657784919367830),(1359,3449173),(1360,135255031472338),(1361,792725353370058887),(1362,140204713017532),(1363,120960776315027),(1364,14093884496543291547703),(1365,3137857),(1366,1013428676904665224),(1367,16577429685),(1368,139101174309026),(1369,119309091799092),(1370,2089209),(1371,990910679573176521),(1372,12953551017),(1373,923334691171475592),(1374,9150593984538441228438),(1375,136905774579798),(1376,16711876791),(1377,139103590645948),(1378,262470492037476332793191841836),(1379,12953567407),(1380,12617949331),(1381,7933005284632488460420),(1382,15101296847),(1383,17114341552),(1384,139104999931965),(1385,14765711573),(1386,120960574963781),(1387,31435650338658765123092488),(1388,139102516584605),(1389,1139529467276443805),(1390,68916741666347340694356100),(1391,1108012517093875847),(1392,3416373),(1393,3800484190580992712726),(1394,139101979771037),(1395,2793781),(1396,1535756613347213332),(1397,3136252766445698842644),(1398,3136252767545411797012),(1399,14564270166),(1400,14563328072),(1401,3984965149814424248388),(1402,31435797993682745161973780),(1403,3579051200253008281620),(1404,139100503318685),(1405,815247201072857245),(1406,1148522920622260386),(1407,1724914395571945504),(1408,3514709),(1409,106114214822024),(1410,7140255030003477060621624681234438),(1411,1013428677844189334),(1412,3383655),(1413,13171443699621292458022),(1414,1720444883154198590),(1415,139104194699472),(1416,116010759012502),(1417,9335052421375286984858),(1418,9335065933273479381197),(1419,1148518522240155798),(1420,17114800344),(1421,140202833805520),(1422,1139548159779184797),(1423,1013428677374435525),(1424,12953567401),(1425,139102180974761),(1426,14429905059),(1427,77078171409751418980286596),(1428,106114214838408),(1429,139101174366365),(1430,19647332235249081842450464),(1431,3121509),(1432,169882936098876),(1433,4612235490570833002516),(1434,9076816019291618558130),(1435,972894631259349149),(1436,118760745910417),(1437,38388006751549868504137766),(1438,11437553318590417354790),(1439,1855518784765788192),(1440,38385793119740276106379296),(1441,4612235510912603635741),(1442,11400556238304780271652),(1443,9408947493957323702462),(1444,9371954918370892693659),(1445,76775054650753708889129102),(1446,1031448573777617060),(1447,9076816018191502762162),(1448,972894631259349128),(1449,4612235486722340978717),(1450,274854729019115366590001463342),(1451,123709958062225),(1452,3449175),(1453,210562785665094),(1454,31435650401713008532815880),(1455,31435650338658765257310216),(1456,257520848090832965900962103304),(1457,1148557009711120606),(1458,38387896201690914952200230),(1459,130855843782823),(1460,7261835529744121302002566739337252),(1461,1067449880321269896),(1462,1139514621721690274),(1463,3449129),(1464,210564866326588),(1465,194072191909948),(1466,4612235510913610252320),(1467,1387141674270367780),(1468,17114259637),(1469,13134635782615975370788),(1470,12282405028),(1471,1540300898059345990),(1472,382838957232390164),(1473,139102919516317),(1474,1139536614974398660),(1475,1873531533537984534),(1476,1396149973036736550),(1477,1139514621251829917),(1478,107598235332395619655786537),(1479,4686022487209387999264),(1480,76774980764688875326193806),(1481,27985092676),(1482,1107986125795115158),(1483,235851754487888),(1484,210562987049040),(1485,3121495),(1486,3514711),(1487,2810167),(1488,89464348029142593159110694),(1489,9187302802008508219542),(1490,186922681409565),(1491,208915733127228),(1492,107598124629397786098835497),(1493,106115154329757),(1494,1589806406750928928),(1495,3579091724402914983968),(1496,19647332235247982129479712),(1497,19647332235247982129446932),(1498,1071976571437711533),(1499,4612235510914549776416),(1500,15973613741),(1501,572010484829044768),(1502,1135037963283595468),(1503,1148555905367113890),(1504,3468379729264902455318),(1505,257515709381291302889053274120),(1506,1108005919353659542),(1507,106114684567709),(1508,186923755413577),(1509,193528073035808),(1510,3121493),(1511,4685909891720541683732),(1512,76471236519102301038354500),(1513,1135037963283333292),(1514,1148539963320803478),(1515,8412616116498780954676),(1516,7748194942241065255946334895611948),(1517,8412616117598292582454),(1518,1878069772278210637),(1519,130853695758417),(1520,562996686692458516),(1521,103366375415972),(1522,1116985626119446660),(1523,1148557009710989502),(1524,382838957232504852),(1525,12617998517),(1526,886458763938104537795170590758),(1527,940942028867007175288410374204),(1528,869298644079460514),(1529,851279847053607069),(1530,31435650338658765257605152),(1531,9224371956933029675165),(1532,1148538865957093533),(1533,139103590695076),(1534,8302021203960930631814),(1535,229253879201812),(1536,31133566403654604560826376),(1537,12148162733),(1538,31435207585274149434720264),(1539,9335083936124767641762),(1540,186930197864468),(1541,2040039),(1542,1720444882952634419),(1543,3210048751039303434262),(1544,3579091724402780667936),(1545,1148553160883396798),(1546,120960776314949),(1547,1148557009711120574),(1548,1396146124611698710),(1549,1031448573777313925),(1550,4686035980413802307616),(1551,89464237222577360865640456),(1552,120958896808083),(1553,208915598377011),(1554,1927609364018274324),(1555,1031445275444158597),(1556,9224480046622218576019),(1557,945853788819996819),(1558,1148553160883421371),(1559,176478126473248),(1560,3579028674008131698720),(1561,2109625644956453574011460675485704),(1562,38386973832974677473402909),(1563,1107986125592780823),(1564,1499272),(1565,9298023808193998979227),(1566,16712122581),(1567,16712122569),(1568,2941225),(1569,16711868599),(1570,1416241616613740103339402633174369691131592710),(1571,120960977436829),(1572,562996686222671901),(1573,99140698651287536016105542),(1574,999917878962200759),(1575,113260906021007),(1576,22818627669),(1577,16711753897),(1578,11806208974137992675345),(1579,170979897163798),(1580,9298023809293577765020),(1581,16712122593),(1582,19647332212727234408218646),(1583,8302025743849005637831),(1584,4686035991409455538205),(1585,136904567070889),(1586,4612172462718185971772),(1587,118761685950660),(1588,136901949841586),(1589,13134568226422339821604),(1590,138555176239228),(1591,563017029335293981),(1592,15973589168),(1593,4685941425714160590910),(1594,106115020112017),(1595,936845491261546632),(1596,3137895),(1597,1121523316177813670),(1598,2810153),(1599,23019036692),(1600,423386199433068564),(1601,6896234692500512485065066195116053),(1602,139101174423714),(1603,12953493677),(1604,31435871780660139646042134),(1605,123709958062287),(1606,1107994922022486151),(1607,990895283725705373),(1608,314470321470415540720478142508),(1609,1013428676904648840),(1610,16711950537),(1611,31435281372249343888785415),(1612,3800421139085892173844),(1613,118759403962501),(1614,1139534415280054473),(1615,4612235516961259692061),(1616,139104999022653),(1617,123709555400912),(1618,123709555400911),(1619,1013428677374484637),(1620,14497161349),(1621,9076870067985174544455),(1622,2040033),(1623,106115355779234),(1624,106115489874065),(1625,8781474434586324025489),(1626,1783494729120989230),(1627,76471494881605724028969028),(1628,127005875388591),(1629,9224227824150620029085),(1630,9076811516241478590614),(1631,103366240837765),(1632,120958897053853),(1633,139105000005820),(1634,139101174407330),(1635,12618428712819435954246),(1636,140200686035106),(1637,464162762860729858046886694381160548024375),(1638,140204511650014),(1639,15235195044),(1640,1148548762367180966),(1641,99135754491495030840434705),(1642,257522661221276439567078309910),(1643,999903582626168977),(1644,140200686092464),(1645,9298023808193663434908),(1646,125906229543045),(1647,58035486812987758201815196),(1648,1107986125795221654),(1649,76473819180408546650243222),(1650,4612235513112969158716),(1651,1040435979809628310),(1652,9408852906269715611798),(1653,15975173135897138167840),(1654,122058073038998),(1655,855784546394038422),(1656,23204115183158946991589732658780749145432346075189),(1657,1013406682913538184),(1658,990895283188768901),(1659,13208332683068834390054),(1660,1116971876787560489),(1661,1148544911525945506),(1662,106114684649634),(1663,15237474531176885067814),(1664,1139534415280120018),(1665,235850948968468),(1666,125909249663177),(1667,123709823844447),(1668,1139516821281816738),(1669,1135011022027219100),(1670,1108016365720871110),(1671,972894631594369157),(1672,1769655),(1673,1720444885033402430),(1674,77075957791451526288654493),(1675,9408947485158747242658),(1676,93701159967618915289718806),(1677,1130533264211607716),(1678,9335115476717939490980),(1679,9408947485157673500834),(1680,2039991),(1681,14430150852),(1682,118209446625427),(1683,118209647952019),(1684,118209647976595),(1685,4686035998008270110752),(1686,572010485097414688),(1687,1396163717401862163),(1688,1585336894333083680),(1689,9408979010357816631458),(1690,27985092628),(1691,1139536614974136489),(1692,436900846605959188),(1693,9408956492909435797708),(1694,108202698242201285109932073),(1695,9408812373322977894601),(1696,9408979024651333779644),(1697,136354408882380),(1698,14610186140833836236816),(1699,14094708658021262041135),(1700,11437229051169969717255),(1701,1144034165945630846),(1702,68916889244808477935108253),(1703,25502392427),(1704,120960709206217),(1705,972895730905170070),(1706,208915598377019),(1707,208915598368797),(1708,9408965508355497582782),(1709,136353871487108),(1710,115464222261428487545389103),(1711,129756332163183),(1712,1148557008100319415),(1713,37480722203628425615786028),(1714,37480722203630075017445425),(1715,76473782525558394936655892),(1716,12617965749),(1717,140204712902839),(1718,1603340298196131876),(1719,11437229051170506792998),(1720,14020966716623856967712),(1721,229254953082957),(1722,208915598417979),(1723,1148547662855405744),(1724,13208337187768711176199),(1725,102266125434927),(1726,27986010197),(1727,107598235323386768985858053),(1728,1396220891536703526),(1729,140203236393136),(1730,13134568226422474448964),(1731,1513259508011958288),(1732,968378385771675814),(1733,1139531664621740196),(1734,37480722140567033904218156),(1735,210015244607582),(1736,519972560299795235629690440237428496515116),(1737,140203236507838),(1738,1071983720075550921),(1739,1148544913740849353),(1740,139104999932013),(1741,108312969494662),(1742,10920940888539839766533),(1743,9076870067985174880457),(1744,1720480069539807326),(1745,135802303979684),(1746,1603340298196131908),(1747,1720444884026400827),(1748,76170591758970140204089500),(1749,1148557009711014095),(1750,140204712624301),(1751,140204712566957),(1752,113811265822860),(1753,127008023109777),(1754,106115624304813),(1755,77078097798422107887255709),(1756,269902968788186869195566759980),(1757,172881056776406533322238030415718198550583),(1758,76471494859125663271723153),(1759,14905446628855839596585),(1760,1108012517094252719),(1761,981902380337037398),(1762,38387896201692564689485856),(1763,9408956488511255027847),(1764,1589840494832894014),(1765,1139547059999326365),(1766,1139540462862303419),(1767,314470019275912684102266372134),(1768,9150557956290641444996),(1769,31133566412661804285370376),(1770,1139548711078707404),(1771,1112514466783076520),(1772,1148544912331382946),(1773,9335047902374241239068),(1774,1720506457818873950),(1775,76473634929162033890295970),(1776,8523368657784785150088),(1777,136354073288905),(1778,8412688192243150422148),(1779,1139536614907093149),(1780,113809185407112),(1781,139103590383803),(1782,114860497212376924770050133),(1783,9335178503470605254818),(1784,4686035998008270094368),(1785,981897982156251301),(1786,8412697195593711812805),(1787,68916815471344631917691080),(1788,9408947493957592137926),(1789,2941239),(1790,122408425186410819356295234),(1791,139104932503709),(1792,187474920620082),(1793,1400689310483333182),(1794,4612235516962333696073),(1795,140202162446514),(1796,77078245480477032680317118),(1797,12617949347),(1798,2040023),(1799,106115020128413),(1800,19647332235249081641074710),(1801,118211795820677),(1802,120409140994188),(1803,972891882211819653),(1804,13023869716791220813832),(1805,2576123542324171682469133957726216),(1806,968389929234120836),(1807,4686022494356415168544),(1808,1720444885033402462),(1809,1148556458747240655),(1810,990904630581108881),(1811,140204712829133),(1812,114360954527884),(1813,140204511772847),(1814,815249400767201437),(1815,792713258406576263),(1816,871608923411475773052359835680),(1817,140204377366732),(1818,107599010100150317097787465),(1820,1067478469435760772),(1821,11437445232199360462895),(1822,11437445226701466550279),(1823,1765480330611507246),(1824,936845489248256133),(1825,1148538315999994054),(1826,1148553160413692102),(1827,14020088513050138124341),(1828,1076486768202145926),(1829,139103590383780),(1830,1585320401457127453),(1831,8191282194922742087814),(1832,9150346222229116330007),(1833,9408979019151762096290),(1834,16711950519),(1835,1139534415280120004),(1836,139105000005852),(1837,14497276087),(1838,9150593984538441228311),(1839,125907840303268),(1840,125908041703600),(1841,17114800353),(1842,436900846740176918),(1843,9076798002144061571255),(1844,572025878461530172),(1845,4686035996356855111709),(1846,14496702597),(1847,855780146803818641),(1848,7785431311700773118084),(1849,14496628871),(1850,14496702599),(1851,118760746057768),(1852,215421516141055859897210675204),(1853,1769607),(1854,100065692647478),(1855,1026920232789540996),(1856,7674638263315883761800),(1857,229253879078941),(1858,120960977641668),(1859,125909249466541),(1860,227055460081686),(1861,136900472782888),(1862,136901480038575),(1863,3800484194429417726025),(1864,129757876101284),(1865,5050931584468169460148515973373992),(1866,2535556245424471096730552237522982),(1867,17114579127),(1868,10067517573),(1869,129757876101316),(1870,9076770979996407218326),(1871,12618036868861838041110),(1872,732917933985560745725237952520),(1873,1148557009912316094),(1874,31435871794169839217836052),(1875,3800484189480675475476),(1876,7121298999747663904913),(1877,123709823836373),(1878,227054990180374),(1879,15200585535083281694728),(1880,32644834507279763442794516),(1881,1531279404348022804),(1882,436899197472735254),(1883,15101313225),(1884,1387141674270367764),(1885,14496899205),(1886,118761551528117),(1887,123709822853201),(1888,4685909891719535009821),(1889,12987079838376353341469),(1890,3136252770294190981140),(1891,17114579119),(1892,1860056471602651206),(1893,123709823819986),(1894,990910679573143685),(1895,123709958094993),(1896,1148544913740783817),(1897,1013423728363954326),(1898,125906699329705),(1899,17114521813),(1900,140202833731774),(1901,11363577191111095369757),(1902,31435650307130816536387592),(1903,8523368657784919343254),(1904,8449626707038980866180),(1905,1139540462862344349),(1906,139101174309021),(1907,17114341545),(1908,139100368961693),(1909,1031443076219551945),(1910,140203706294462),(1911,17114456254),(1912,9335178530960543547549),(1913,172881056715544446208423172994918175186965),(1914,140204713099439),(1915,846776247426293922),(1916,2924853),(1917,9076770979996205965462),(1918,16711950486),(1919,4501446939737518915604),(1920,129756130836625),(1921,11342626961),(1922,118761551708365),(1923,92919873806472),(1924,11806353092076256960529),(1925,14093884498192558989367),(1926,487343506729484181095382454188539709521961),(1927,1878068121399910453),(1928,1013428677710028996),(1929,9076798003793396162695),(1930,76472380410940788137238660),(1931,1400652473018236964),(1932,123709823844557),(1933,314467903397401868480129982505),(1934,2040009),(1935,115457101809195093984813111),(1936,123709957972125),(1937,122055857528847),(1938,139102651064477),(1939,869298093988085922),(1940,11363757329598631878676),(1941,68916741666350639430566020),(1942,120411020501147),(1943,881444743842984925567394422825),(1944,1130525566757953671),(1945,1384583),(1946,1071983719337238694),(1947,139101174407337),(1949,106114617516196),(1950,1071986467646464175),(1951,11437553318590417354774),(1952,572025877857476637),(1953,2695489),(1954,139101979811997),(1955,8412688185644134318230),(1956,140204712960188),(1957,1148557008569802909),(1958,140201625723056),(1959,15839387824),(1960,129757741613093),(1961,129756265054383),(1962,11806353092076257116189),(1963,118760745910407),(1964,9076798003793396162710),(1965,8449559153044570308740),(1966,1117016417277452492),(1967,7932955736241568268438),(1968,140204712960220),(1969,1108001519562055830),(1970,1040432131183288470),(1971,16711852215),(1972,1441256895997812796),(1973,16711753911),(1974,123708548391062),(1975,125909249401001),(1976,4686036000206689476668),(1977,11806479192865823432736),(1978,71637267500358471861739718),(1979,9408654726442077364369),(1980,69823657410009289765077124),(1981,1013422626637562001),(1982,3456759802610970310560007358970267057571020804),(1983,106115489956002),(1984,76473265994280557752893597),(1985,999896435800588430),(1986,1040435979809603750),(1987,16711999689),(1988,1148548762367180998),(1989,257522661737848336671320866857),(1990,140203236311206),(1991,136905708282069),(1992,1026921332502495364),(1993,71335072983966311997833381),(1994,8707894651363075195048),(1995,96218609942663),(1996,1040457421293019305),(1997,4686036005155297280032),(1998,76473265944715673285705885),(1999,15089819494550180372486),(2000,959366236768223379),(2001,67103426629301357362954382),(2002,8191345249716041629846),(2003,9335178522162974015650),(2004,136902688022692),(2005,1711437685778194461),(2006,139101979844796),(2007,1711436586065240109),(2008,571993285661066193087746924678),(2009,9150593984538441072785),(2010,1013431976379072695),(2011,14564368470),(2012,12027736547755672788998),(2013,1855518784765788208),(2014,45640750174646680762785830),(2015,37783433305411992103944221),(2016,1540340480276619286),(2017,140204712976574),(2018,15973842993),(2019,1148541614467629239),(2020,107598235323386772274618404),(2021,1013406682913554568),(2022,140204712763580),(2023,139103322169557),(2024,139103724937380),(2025,14161453220),(2026,4686022490505305563183),(2027,139104798679204),(2028,1616862091724644422),(2029,139102919524565),(2030,16577372324),(2031,136903493329060),(2032,14093884498193632993367),(2033,1585320400047841297),(2034,8449478080004202184840),(2035,12282306695),(2036,2040021),(2037,17114800341),(2038,16711999701),(2039,995412079304810661),(2040,9335174023513498091720),(2041,139104932593728),(2042,118210990252182),(2043,108202919607636519910301769),(2044,108202919607636520111628361),(2046,9408979023552828940388),(2047,140202833797265),(2048,1540287703248609302),(2049,255046176679795867854066466838),(2050,9408839397120100843670),(2051,1396163716931960851),(2052,103375259109585343207776264),(2053,6004316231099598000573751083728900),(2054,14497276051),(2055,15101239432),(2056,122060287959175),(2057,123155436830816),(2058,124833028428544996094173222),(2059,2576128491667288936085707345477676),(2060,136354945491113),(2061,136903760986196),(2062,252559716987521837668862312452),(2063,262463237744553761983627837444),(2064,144294679032498808326202026140991415001134),(2065,9076870067982288863382),(2066,9298059812248247607377),(2067,76775497444674020832575662),(2068,1860055372157902903),(2069,10921269719486788083750),(2070,51177306242105847302383458256748167174),(2071,16711139382),(2072,4685909891720541372436),(2073,136905774579814),(2074,74357129233564150579642518),(2075,139104194502857),(2076,262470492037476332790507159556),(2077,1000352269719158943043713048608),(2078,99135754568063921825587268),(2079,1022632168259496368033604354070),(2080,999917878961954963),(2081,139103590547632),(2082,76473265962750964663812252),(2083,11363649242107862130708),(2084,235852022849609),(2085,96768366002309),(2086,123709823836368),(2087,68725181423645),(2088,130306893258909),(2089,116010960257179),(2090,118211661512887),(2091,4503229787095005882048728666259588),(2092,130305081458861),(2093,37726427255218218923819748748294928732881879736326),(2094,19949194611138482535448580),(2095,119687567288493311217205314),(2096,631424986976139917556459077794),(2097,2150158272886700121074969509773318),(2098,120960574890117),(2099,1022421581635739802),(2100,107598124516805045628854313),(2101,4990062091780815668180820811907206),(2102,14497013896),(2103,118210252169382),(2104,963883583378350217),(2105,89464348029142593159110664),(2106,1108016365720846471),(2107,2150158273491163044391432973639684),(2108,11363649245956354228265),(2109,1108003718115508390),(2110,123708548505769),(2111,38388006895679902000422967),(2112,31435871794170939535073321),(2113,1035945575865442455),(2114,1761416),(2115,229256698241084),(2116,176480140107836),(2117,4686035980413936566320),(2118,4686035980413466746928),(2119,1540287703248461831),(2120,1724914395572043824),(2121,1035941177416278159),(2122,12953510064),(2123,1396149973305188390),(2124,14093884496543895789647),(2125,12618144960200965808201),(2126,32947139744644019507281964),(2127,3991977687542609296293890848450006720660520964),(2128,2150098845719447346883892655210500),(2129,89464348029149190027550728),(2130,115461003124883),(2131,117110270566547),(2132,107598235323386772274356229),(2133,17613609726801645310645872814238875652),(2134,99135754586074471910154310),(2135,262474118076930293647676858374),(2136,1441256888481579040),(2137,14905541226988472623148),(2138,8781690634857772146854),(2139,990910679572619397),(2140,123708548628649),(2141,58488607987598038720289831629701349408),(2142,13208422760010325221414),(2143,99135754491495030974652433),(2144,11342626949),(2145,119989097627488584571437060),(2146,119687567144360528807575596),(2147,196269604249673),(2148,945856537599066259),(2149,119989023840511190087385094),(2150,122105418945716624359235621),(2151,140204712927415),(2152,96716463925149483609071637),(2153,140202833838225),(2154,140204712976559),(2155,103374078517964623246032903),(2156,14093884496544365289527),(2157,115457101710114251841454119),(2158,60487095108641116949374121985440030740),(2159,11419163622717449281659133325738534716885231378453),(2160,11363649248705133256724),(2161,14905446623357811671084),(2162,2150158273491421285300415744196626),(2163,123708548235409),(2164,1148524020133937302),(2165,16644235396),(2166,10920940892388331790341),(2167,27716837426),(2168,56494339979131811298532873379673972742),(2169,8276168942867201469388755357417534),(2170,243207025469734916),(2171,319785261900906500),(2172,12953551031),(2173,3456788386828252150479121295447848218536230916),(2174,1720444882952626235),(2175,140203236565190),(2176,9334903781686459678748),(2177,139103590449316),(2178,1148557008570163357),(2179,243207025671061508),(2180,76473007717346079250292900),(2181,1711436583045472316),(2182,119687567306487366009823269),(2183,208915598770227),(2185,9372085538152712339582),(2186,139103322054813),(2187,11363433064927097757716),(2188,76473782498593425310089244),(2189,631425892784844721511033733148),(2190,1639370194458026028),(2191,114861382656080365784367148),(2192,140203236565158),(2193,99135754523020228232028167),(2194,108202919607636518030991401),(2195,139103590645956),(2196,77078356093389130800840861),(2197,981897982156111924),(2198,122105418783589787358388268),(2199,981897982156128310),(2200,127005875363985),(2201,17614319630945720442027993338986151940),(2202,1035947774888738918),(2203,136904231075936),(2204,229254953082953),(2205,16711139430),(2206,815247201408401565),(2207,123708548612265),(2208,1108012517094187174),(2209,1148557006153785506),(2210,1116993324915409028),(2211,8486322024707429556361),(2212,981897982156013608),(2213,9408965512753543741602),(2214,9408979010358152175778),(2215,1148557008100040866),(2216,13134568226422474448932),(2217,1148522920823586978),(2218,77078356052832541341925512),(2219,8191336267255731339399),(2220,7231862353554427674757),(2221,1711436585125814325),(2222,14020912673427993042980),(2223,3568538476257635046128936893837132156448686086),(2224,14905446628856040955950),(2225,9408979019701920637090),(2226,1540278906215915527),(2227,1482915),(2228,140203706269871),(2229,77078356178959722744291490),(2230,77078356124915427704283293),(2231,5131994374424251515525739073044613),(2232,792729751416569992),(2233,12618586366845752426583),(2234,9408979009255553384605),(2235,77078356066365881151930525),(2236,102266461036706),(2237,9335043388883439165585),(2238,14315123785353289572356),(2239,1031427681043259561),(2240,136902620463176),(2241,76472712479359561232523328),(2242,9335178513917307953314),(2243,9408979001009685995682),(2244,172884213733421723996188332385840998555688),(2245,140204712927413),(2246,123708548390981),(2247,11363649248705133297709),(2248,9408979012003527106710),(2249,3837377684775725727780),(2250,77078171576400550393643165),(2251,9335043388884110295197),(2252,122055858176063),(2253,8523287577046359048361),(2254,76471531784143406464516246),(2255,106115489931426),(2256,123708548235399),(2257,122060555919507),(2258,20871553092),(2259,1648378493358686271),(2260,4649878254950370722152727866038996305474371590),(2261,123709958095055),(2262,67102135280663800927461526),(2263,106114214805661),(2264,31435539689719520391888904),(2265,31435871762645741338132488),(2266,10884056434532395089986),(2267,520002970203373528736757681221962320642054),(2268,869299194305134754),(2269,1117023562760503398),(2270,135252212621474),(2271,1117016417478754461),(2272,3800484190580187119638),(2273,1121520014353563700),(2275,936859236700323909),(2276,562164084513662868524595261468568260329476),(2277,1148554259522584733),(2278,1108012517094113391),(2279,194070580994121),(2280,255044968012293734397450125334),(2281,136904230879328),(2282,136901278040116),(2283,631425893818114609917518667938),(2284,136901278089268),(2285,1139534415682797725),(2286,9408979023550211178653),(2287,136901412257846),(2288,16710893622),(2289,3837386693624382267465),(2291,1148555360577765478),(2292,631424987049309826478735171606),(2293,125907840344228),(2294,140204511649887),(2295,130855843782825),(2296,1148522920219582626),(2297,3984965149814424248393),(2298,1139547607070482496),(2299,9335065932723052249140),(2300,9335178527110910673058),(2301,3824747960345761738537124364085014070336569348),(2302,30528513198036932072996869),(2303,38388006850639506874834999),(2304,136353938473092),(2306,188029843783767),(2307,127006881923183),(2308,9150584980634835591318),(2310,589385676195812714953657517110199597547526),(2312,886440028281417914967325859913),(2313,209463274037270),(2314,4686035998007800332310),(2315,23203881025327050773591911338014577051169282596917),(2316,136354542837886),(2317,42207613810212861505757862568963612725),(2318,3579028674007997480992),(2319,38386973832974677137858589),(2320,555404300388668855364121599219730037096510),(2321,257517825001466625139748814855),(2322,382841706011574301),(2323,382841706145816605),(2324,1035927981732978822),(2325,521329202811625022260982595623845955256326),(2326,172884213611752025779969649112739089915944),(2329,9150598492536651882646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bdc2e1866d17bd 0x2f7e36c85931fc2 0x258a71bc4dd0d31 0x34841064f39820a) (w 0x3fee656820c9fc3 0x176a888c40908ad 0x4d40ad51c58b5a 0x73c71a91b4a3cb)) (q (w 0x154a0e7c5910b1a 0x1f8c23082cd1612 0x16c22491b30fca 0x3b147cf811d1046) (w 0x1794079918901ee 0xf7c571840f0562 0x7c44d1895913ae 0xb3603583331336))) (q (q (w 0x118619990df17c1 0x211c23088e512b9 0x31945c986490fca 0x1ac199899b07be) (w 0xdbe1b7895288c3 0x266c03582cd08c2 0x486a166c20d1e3a 0x11862f6806b0fe2)) (q (w 0x1ac4cd87f1242d 0x1ac230836f0bda 0x8341668f1d1336 0x1ae43de89e0859b) (w 0x256478e86cf1346 0x1d021b7c99b03e2 0x47ec8004461956a 0x48b44fb8cf101e6)))) (q (q (q (w 0x3b407281f11336 0x2ad4035833317c2 0x11849169181041a 0x834166836f1336) (w 0x83478e81f100d6 0x3f847fd820d1816 0x417c0cf8730859b 0x3a3c71a919301ea)) (q (w 0x29a41ef85e515c6 0xdbe5e48809107e 0x1b3c35c907f12fd 0x253c1068f1d12d6) (w 0x3fec16689711fc2 0x1ae46dd8a08859b 0x259460586cf13ea 0x83478e89af1fc2))) (q (q (w 0x25f44cb8ffb13be 0x32b44eb42cd859a 0x154e8f184619816 0x3bf23a0c27517a5) (w 0x1b5410647bd81e6 0x154e106855314be 0x44ea3f8c3470791 0x2c0444482a717be)) (q (w 0x200c5228a87104e 0x154c10682cd1792 0x2b8c0e78e8e9047 0x7c42f2836f081e) (w 0x20fc4018b0900d6 0x266c4118bc91012 0x302c4d341cf8aa6 0xa9c84a436f9e3a))))) (q (q (q (q (w 0x20944488bde9047 0x1b6443587f510fe 0x239456789b091cb 0xa9c41189530562) (w 0x154c78e836f0bca 0x83416681cf00d6 0x154e1128740839f 0x84a3a0cc0b1199)) (q (w 0x2752411c1890316 0x208c8d748e5995a 0xb62678c2a714d3 0x19243a486050322) (w 0x2e9419f8c9f101a 0x3ac5e388c89fc3 0x23227fdc2a71046 0xac47fd8a691fc2))) (q (q (w 0x34841538cad12b2 0x2782534c6cf0d4a 0x2ad453486d9195a 0x22545ef4a6991ca) (w 0x286c5ce8a21104a 0x282c4ae4bdf9022 0x230a7f0c59320fe 0x254c1588c49178e)) (q (w 0x302c5ef8fe11e3a 0x2f7e15388231a42 0x22cc0c880810435 0x332c3a484cb05b2) (w 0x3ac5d2833f101a 0x27dc1588cf111aa 0xa9c0358ab5205e 0x26c2665c20d059a)))) (q (q (q (w 0x3f8655a8cf19e3a 0x29a45ef8c0b1996 0x73c10682cd00d6 0x312c10c41cf9336) (w 0x1fc41e3826d04ea 0x30d440a88d30fd2 0x302c4fa840f1416 0x32b44ef8593054e)) (q (w 0xb340358f1d135e 0x31b40e7890f041a 0x40e20e7c1cf041a 0x3d92106c417082a) (w 0x27ca166d0c1228a 0x3aec8754a69a032 0x60400e844897bf 0xcbc19187910fd2))) (q (q (w 0x140c762880d1012 0x46da625c2b115da 0x1cbc50f8a450efe 0x2bb416b83e10f4a) (w 0x112a665c3790562 0x41455e403d807a 0x13f46f191c69ecb 0x3e7c16a4ffb8ada)) (q (w 0x1fe41b9832305ee 0x35cc3fa84650f32 0xac40e786f315c2 0xac45c385e500d6) (w 0x481c4f947f980d6 0x303c3f4803c970f 0xf68b28411102a 0xb5416b832f0345)))))) (q (q (q (q (q (w 0x425669a87b2a033 0x237c44850df85e2 0x46261f391fca28b 0x3b228dacf9f0e76) (w 0x1c6c8db88030c2a 0x7c4409849f09fa 0x3dc397877f06f2 0x1ac07280ed146a)) (q (w 0x2c3444684fca38f 0x22361bc91a5238e 0x43cc8db8b9f16fd 0x7c4232849f18e6) (w 0x230428c4b9f80d6 0x17940e586e29183 0x209c177918f160a 0x2a1c3c887491436))) (q (q (w 0x1b8e158880d1006 0x2dfc38d8615236d 0x204c3bf8a1b148a 0x200c0cf87910e5e) (w 0xde42818aed101a 0x2c1651a80f501ee 0x407a371c6e30a01 0x3b14576832f033e)) (q (w 0x3e644f951b78562 0x3e6628d90010812 0x48228e3c10f02d9 0x47ee2bc858b020a) (w 0x281c8948ae313e5 0x27742c5890b039e 0x44e43d951fd91a2 0xac48fe837905e2)))) (q (q (q (w 0x176c52f91fb12c6 0x1ac07588d10af2 0x47f64ee858b039e 0x200c50d900114d1) (w 0x41f44d683df0a06 0x2bd434f82d8a407 0x47f490189dca40f 0xac41bc90dea407)) (q (w 0x40041b8911aa1bf 0xc843c88a1b05e2 0x140c762880d1006 0x15e42ed8a5f07be) (w 0x3b6a88dc2b10282 0x446c904c8d10e8a 0x258c15890df140e 0x73c03591fd2406))) (q (q (w 0x21f288dc9dd0b16 0x25ea8fec5650aea 0x482e48592039562 0x3ac46885792465) (w 0x85a907c0f30b16 0x234419892070322 0x12fc02d85dd0af2 0x1fa490884450892)) (q (w 0x200c40487491612 0x26b41ef8503101a 0x1454079858b1eda 0x481e4ee920b241e) (w 0x177452f84bf0889 0x1fa4468857923b6 0x140c76288090662 0x159443e521193ba))))) (q (q (q (q (w 0x297c64e85db099e 0x48441ef9217935a 0x483c90389630562 0x2774905911b0a2a) (w 0x446e2c581cf00d6 0x164c50386e723d1 0x105c6075207839e 0x486e8f3920b839a)) (q (w 0x423c1b98377203d 0x286c178918f0946 0x203440187910e92 0x258c158899309fa) (w 0x3b407281cf1ad6 0x486c39844a380d6 0x481c25183e520be 0x1b9c4c980e501da))) (q (q (w 0x281c6b589630562 0x1ac2c581cf0b26 0x854094831e8947 0x2f9c8db86a901ae) (w 0xdc41bb81bf008a 0x286c17882f30a36 0x64419083230f22 0x2bb4762880d1006)) (q (w 0xac448589930a06 0x1b9c2c58d6b12c6 0x1ac2c98a07039e 0x4b406b86a0842b) (w 0x482c1b987310dca 0x73c37985e50ff2 0x1d948f3806b0562 0xf9c82f87a10f32)))) (q (q (q (w 0x26b4042821507ca 0x264c91384a323d2 0x258c373858d0b22 0x73c2c98a071ad6) (w 0x25ea06bc06b0b16 0x19d2096c90b2286 0x33344f98a571c76 0x200c3c88b09140e)) (q (w 0x11941f284fd101a 0x46d4158899310ce 0x35c28a80f701ea 0x1b9c6b58963025a) (w 0x164c2c8858d140e 0x73c035858b2236 0xac479f40d79326 0x85661c8962825b))) (q (q (w 0x1fa4226805b025a 0x146440c88150f22 0x177425f80d7140e 0x15e42ed8a5f07be) (w 0x1ac07588d1039e 0x67486244a393ba 0x488c40788c10e62 0x258c12b89f30562)) (q (w 0x128c8bb91752252 0x264c2ed8a5f07be 0x3b407280d71216 0x3ac46881cf0af2) (w 0x27ca251c9dd00d6 0xb3602d82cd2366 0x26b47f38c39020a 0x26b41ef89dd030e))))))) (q (q (q (q (q (q (w 0x1e440968963030e 0x1ac50385191032 0x35c25185ad13ba 0x44fc4d644a393ba) (w 0x140c372c3d907be 0x128c28c8811150e 0x3272251c0d713ba 0x1d964ee89ad14be)) (q (w 0x3ac3cccee511a1 0x140c1ef8a468ff3 0x14644088a870ff2 0x73c03584a312f6) (w 0xb3408e44a381ae 0x237c40842cd9fce 0x103c639851708ca 0x19747c089f30bca))) (q (q (w 0x48cc2d0887d08f6 0xde407b8f9f159a 0x281c16689630562 0x15e406b890b1326) (w 0xf7c07588d1039e 0x128c0798f6d135a 0x4642407c06b13ba 0x25ea46fc0f31216)) (q (w 0x234446f880f0ff2 0x27740e7806b01d6 0x286c45b47f98946 0x203e1ef85031006) (w 0x140c4018a1b22e5 0x3cc40789ad231a 0x3ac434d838a901f 0x1e6c3bf86491c76)))) (q (q (q (w 0x291439787370e1e 0x67c19083230f22 0x3b144068803033a 0xde4158850315da) (w 0x133c2d0887c8717 0x297c3b291db0a07 0x15e41c583df135a 0x3b121c5c9dd1326)) (q (w 0xe2c46883310dca 0x258c15880f701ea 0x1ac0f88a07101e 0x128c4ee80d7039e) (w 0x36ac43e438b8ff2 0x2772372c5650aea 0x1dfe0e7838b219e 0x1c3c407c65f0461))) (q (q (w 0xac446f9208916f 0x1ac1c5877f12c6 0x1fe425189dd039e 0xe2e48581cf2406) (w 0x128e28984fb1ec9 0x3d944b1477f8b7e 0x146440c8791025a 0x144c27d8a070ff3)) (q (w 0x27ca46fc5bf00d6 0x3b439b920b1f86 0x3204158899301ca 0xddc3a4918f0f36) (w 0x230440c837106e6 0x1dfc4b182b10a32 0x1dfe0e7806b11be 0x20445438ba50f31))))) (q (q (q (q (w 0x1ac3bf897b0a32 0x35e1c580d7039e 0x5e444a8d87172d 0xf945cf8d2d161a) (w 0x20041bc888d07be 0x3b439b87831f3e 0x38ca3bfc06b01ca 0x333433b8783a06e)) (q (w 0xdcc89647998dce 0x33345728e329003 0x29ac76289f30642 0x35a446c6e707be) (w 0x396206bc38b1ca2 0x119423d8acd1baa 0xe2e4c985990b2e 0x15e41c58f61140d))) (q (q (w 0x177425f803d1f3e 0x258c158858b0af2 0x3ac468899323f6 0x1ac0e780d713d2) (w 0x23442bc85db14be 0x27740e7806b01d6 0x4414904403d8b16 0x281c79c82b113ba)) (q (w 0xe2e4f48f3921be 0x3db44d68c7f1f31 0x237e06b89e912c6 0x9dc904857922e9) (w 0x237c15890df140e 0x242c035803d0716 0x162c4ee81cf01ae 0x396426f8dd4807b)))) (q (q (q (w 0x27a42ee838b959a 0xe5c25d817091bf 0x195c26a8b230d1e 0x15942ba8a4790fa) (w 0x162c4f4890b11be 0x277246fc0f312c6 0xf403581cf241e 0x2bb690b89dc94af)) (q (w 0x1cdc3be87452031 0x295c9088aed07c2 0x237c15880f701ea 0x7c42c5803d0a2a) (w 0x73c06b899300d6 0x1aac5fd403d93ba 0x23442bc88df9cb2 0x6c464089dd01d6))) (q (q (w 0x449a52bc9631132 0x26b42bc82cd07b2 0x258c0758f6d11a2 0xb364ee8a571902) (w 0x1c1c46f81ab01a5 0x103c4d648df8cae 0x286c85c89f30a2e 0x1a3c40184b30cf2)) (q (w 0x21f407584d50a02 0x15e42b2857511a2 0x3cc485865711be 0xb364ee8963059a) (w 0x396434c86eb22f1 0xe2e48586570716 0x297c57687650a05 0x2342281c9dd135a)))))) (q (q (q (q (q (w 0xe2c3b2c579244a 0x1ac01e82cd0562 0x27740e780d713d2 0xf648581cf2406) (w 0x1c9435386892329 0x198c5c583a30e46 0x1b9c48587070e16 0x330c8b68bfa859b)) (q (w 0x43ac0d886e70cfa 0x8c43328aa48d13 0x1a2413b8bd51716 0xb342c0856d10fa) (w 0x35ac4b1922711a2 0x1ac2c58593140e 0x35c4f4890b039e 0x144c7b24689807a))) (q (q (w 0xf42df84fb12c6 0xc849158aa891bf 0xac472c8ac30dae 0x264c0e781f106f2) (w 0x3dc34480d713d2 0xf40358a3501ea 0x45e47a9403d91be 0x3d3a1a7c34f1716)) (q (w 0x195c1a78deb22f2 0x16042b6887d069f 0x242c0e7803d0d13 0x489c46880d713d2) (w 0x38ca01ec06b11be 0x1b9c16687070cc6 0xf450382cd8d12 0x1ac46f922711a2)))) (q (q (q (w 0x35c4f4890b039e 0xf648581cf2406 0xb0c06bd1410461 0x1b241cb83030d66) (w 0x164c6b58a068d13 0x45bc73e48df8b16 0x208252bc08111c2 0x1e6a576c0fd0206)) (q (w 0x2c8e19783231c76 0x1ee45ce900108c1 0x2e5e69091df025a 0x152c45484c705d1) (w 0x474090805b0102 0x3cc07b8f9f08ca 0x165c2cc899b172e 0x1ac2c98d2123be))) (q (q (w 0x1e4409648a9807a 0x418c8b280f71032 0x16644cd80e51152 0x164c69091df0b2e) (w 0xf452e803d00d6 0x152c2ef48a98b26 0x1a9c35480de972f 0x215c46481310d9e)) (q (w 0x48403e80730a96 0x230407980eb023a 0x34848ef82b106f2 0x2e7e454806b007a) (w 0x20426c3cd2112b9 0x39465058dd59726 0x39441ec8a8b17b5 0x10dc69086cf0d4a))))) (q (q (q (q (w 0x180a545cc0b1b0e 0x430435285810806 0x23343678a530cae 0x3dc3bf8dbb13c6) (w 0x302c5458a3501e6 0x3ac0e7803d09f6 0x2e7c454806b1336 0xc845d74a8b886e)) (q (w 0x228c66181791ca3 0x3dc3bf8f03134a 0x1a8c1bc8a3501e6 0x3c7469086cf12a6) (w 0x22a44cd81cf007a 0x19a3bfca8b173e 0x11942248445098e 0x1cac39d87e50e9a))) (q (q (w 0x418c62591891a6a 0x3d428a874d9336 0x16642cb90df01ee 0x22a63bf806b03e2) (w 0x1fd438e86131025 0x2e7436f8791112a 0x145c3a688191022 0x3d4230840f18e6)) (q (w 0x297445488c101ee 0x7c48f082b106f2 0x184e3bf803d00d6 0xf7c3a6c73b0fdd) (w 0x22a67628eff07c2 0x302c6c3840f179d 0x2a2e309803d0efe 0x2e7e2c983df1609)))) (q (q (q (w 0x302c4f18fd70d9d 0x2e7c6dd8ccb0322 0x2a2c51a80f701ea 0x266c3bf806b03e2) (w 0x184c2c981cf007a 0x348478e89529517 0x332e01e8a8b1897 0xf943ee86e308c9)) (q (w 0x2c14397873b0e62 0x3dc1bc85932312 0x145a371ca3501ea 0x2044448881321b6) (w 0x164c3bf8d350f66 0x332c035861306f2 0x184e01e8a8b06de 0xf224fc49f21e5))) (q (q (w 0x23523bfc613205e 0x19b45b14a8b81d6 0x211c28b8ff90b16 0x1ae41ef8b931022) (w 0x297c3664ccb881e 0x36ee60589f69b0f 0x3d3e01e86132275 0xd3c2b685811a95)) (q (w 0x478c4f689131cb2 0x1b3c351922711aa 0x1dfc7a78f1d1362 0x1ac0e7803d0c26) (w 0x232a0e7c03d156a 0x460a309c9731dca 0x2ac4529834f0b02 0x1dfe0c48bfa869f)))))))) (q (q (q (q (q (q (q (w 0x184c36786a5069e 0x30d45bf88112272 0x22fa1a7c40f00d6 0x1a943bf834f1562) (w 0x204489c86130d9e 0x103c0358c3516fe 0x25fc4898ab0869f 0xd3e1a786cf0d72)) (q (w 0xd3c4ba89011561 0x23b4558434f9816 0xd3c6a5cf1d12d6 0x32b447c8ab0869f) (w 0x3b9465689709dcb 0x2ad44bf434f869e 0x3d3e69089589dcb 0x247a7a9c0050805))) (q (q (w 0x2c245b44f659e3a 0x2fa61588be89edb 0x8047ccc19721f5 0x2fa419083c104f6) (w 0x1e2440b837106fa 0x3d407b8d350f66 0x37ec0fb43c1838e 0x11dc4b4820316d2)) (q (w 0x2fa60e382b10332 0x230c7ebc54d0241 0x1b3c35189109fcf 0x8143d888169223) (w 0x9ec1e1805b06e2 0x3f9c1ad8b2b023a 0x2f0407983c101d6 0x266c2c98f65038e)))) (q (q (q (w 0x3dc90543c18562 0xd3c1e08a5c8f63 0x22e448889268783 0x3e6422182029223) (w 0x205c80387b106fa 0x44e44128911038e 0x286c3c8878b150e 0x30d45bf88191022)) (q (w 0x110e20782b10b26 0x145a488ccad1249 0x287c50d8b090e26 0x232448682048e27) (w 0x3ac08e8efd00b6 0x1c4c3c388030a02 0x24440e38c0f01e6 0xd3c1e0840f0886))) (q (q (w 0x2baa1e0c2b11336 0xf0a221c19907be 0x1404190880d041e 0xac43de874505aa) (w 0xd6c0c1420fa3a6 0x1a8c35d88cd121b 0x83c07591d318b6 0x286c8728b7e841f)) (q (w 0x3b1445487a50dbe 0xc247cc48a985aa 0xc2640688030f22 0x65c39d87ef0a02) (w 0x3dc454874505ae 0x3204158844301ea 0x416c27e48a98b26 0x1eb450d8b0116fe))))) (q (q (q (q (w 0x11327f3c2b10f4a 0x1b7c82d8465098a 0x21ac3f48b7f2012 0xac440188091436) (w 0x70433950099f3e 0x224436f82ef0e3a 0x13f48d490630f66 0x287428b501990ce)) (q (w 0xdc480c840b0982 0x47402d90090786 0x3cc07285930562 0x1d041ad80f71f3e) (w 0x3dc7cf80eb0fde 0x44e43c447419336 0xc841e4827b040e 0x47402d8fe705a6))) (q (q (w 0x3dc3a081990562 0xe1a3a0c99b01e6 0x1e443a483c31f32 0xdc41be8819038a) (w 0x1d0446085191782 0x164c74588a901ca 0xac44cd834f041e 0x2ba4280420f8782)) (q (w 0x275c64a89a6870f 0x1d0652f86d10d76 0x22a64948f87123d 0x28763d68b011749) (w 0xb5c0cb874d0611 0xac4406874905aa 0x3e1c46643098a02 0x6641c3474d9186)))) (q (q (q (w 0x3dc07a82b10612 0x299a184c5931902 0x3cc090854d11da 0xd6c1e183711182) (w 0x22a418480eb0e9a 0xf0410787410b26 0x83e158899b069e 0xc260e28411181d)) (q (w 0xdf47cc823705a5 0x1e443c58749102e 0x2c0400f42378562 0x80410187ad03ee) (w 0x205c1be8f9905ae 0x266c69a87b30f12 0x10c200fc1c70562 0x12ec5c841f780a2))) (q (q (w 0x25d21e0c687096e 0x1aa461547419816 0x1fc36688211eb6 0x25cc1ec811f00ea) (w 0x25ac5f484fd0a9a 0x8dc40688191416 0xb242c98bc101e6 0x1efc07588bf038e)) (q (w 0x1ec44cd80ed0e56 0x1d3607282b11232 0x25e420784db12d5 0x8dc40c85a10a2e) (w 0x236c2f0858b1782 0x25c46ed854b0bb6 0x39439587bf0e9a 0x1ec437980eb01da)))))) (q (q (q (q (q (w 0x266c3a081c70562 0x8de1a7820f1232 0x140226dd095200d 0x103c389874d9006) (w 0x71c11b84db003e 0x83c48c87410f62 0x3a9200fc34f0562 0x1afc4ae420f8332)) (q (w 0x136e36782379816 0x136a3a0c4cb19a5 0x3a3c62547bf803e 0x4404661895a9153) (w 0x230636786a30d7e 0x1efc00f85931152 0x44040c148a981d6 0x1a8c35f8959117a))) (q (q (w 0x23241ad90f892f3 0x22a44bc8c5b12b2 0x2302454c01f01d6 0x312c2078a6b186a) (w 0x22a43df801f0b26 0x253a3dfc01f23c2 0x7e00f87bf1a42 0x210c41c878b1ed9)) (q (w 0xac42f281990bf6 0x103c40c85168f7f 0x1c241238f7e9153 0x244c46a835b1656) (w 0x3ac36786a30d72 0x286c1348cc6848f 0xb5452a87a5078e 0x47e419083591a12)))) (q (q (q (w 0x71c4f68c0f01e6 0x259c207820f0562 0x1afc81989311226 0x3f8436786a30d72) (w 0x83e00f834f048e 0x2f9a123ca1f04fd 0x9fe3738721096e 0x3b92460c6b9187d)) (q (w 0x1b5200fc01f041e 0x25e61aa820f9566 0x25e43678aaf041d 0xf7c65b4979803e) (w 0x1fa44258f0c94d7 0x179440888151076 0x24fc4a08bd716fe 0x2ba62078437122a))) (q (q (w 0x10dc4a08bd71f15 0x2f5c2f68a5097af 0x2abc38489151286 0x1b3c35d86a30de6) (w 0x2ba43de91c097d3 0x29444a347bd9282 0x24cc0e387bd0bda 0xd5448a894d1286)) (q (w 0x1aec35f8be906b2 0x25e437986cf0d4a 0x7e55a801f069e 0x19b42c589e72249) (w 0x103c373872117ce 0x7e00f8ff2869f 0x1ef66548aed0241 0x25e6570883b21b9))))) (q (q (q (q (w 0x110c4f3c69f15e9 0x4522221c19907be 0xf2c8314a518aca 0x1d2441f886e95d3) (w 0xbe2437c80d1012 0x445c43b4be784e2 0x2fa61ef8eb090ef 0x146430c82ed0e39)) (q (w 0x186640888471122 0x3c3c4a28355155d 0x18fc31e86bf12be 0x18ec31f85930c32) (w 0x27bc35c8a010c7a 0x186635f895f0d76 0xac407590ef0e99 0x1c241268f7e8e9b))) (q (q (w 0x1d344a283551b46 0x18644ec890d119e 0x1b3c35186bf12be 0x7e00f890512ee) (w 0xb6a30cc6790c49 0x78c344474d943a 0x18cc5588928921b 0x240436a854d134e)) (q (w 0x153448f4c5b8d76 0x18bc36a8d4b196f 0x1b3c00f8c5b0c5a 0x331e78e8ff098b7) (w 0x1aec35284fb13c6 0x15347f889a49a97 0x376e36a86a50c62 0x3a2e493854d1fe1)))) (q (q (q (w 0x103c8fa8c351281 0x1ae44d289ed0c26 0x15347f886d50a9a 0x352c36a8ddb1d16) (w 0x1b3c352801f09f6 0x10dc7f8461398b6 0x184c47286d514be 0x1b3c35284fb18b6)) (q (w 0x30d68e1893e8c27 0x316e3168f1d12d5 0x13ec62d8cc712e5 0x1aec4ba86a5003e) (w 0x1a3a00fc6cf0c26 0x184e43e8de30cf2 0x43e0ae8acd021d 0x316e07687450285))) (q (q (w 0x21f2663c0b30461 0x7145e04d4b8aae 0x242c53341c581ee 0x3a2e4858c849bb7) (w 0x114422f8463093d 0x472228c0ed1f3e 0x18cc4f4446380ea 0x3a9603a8994893f)) (q (w 0x3ac61fb81b70c0d 0x1a62786c35914a9 0x32bc1f78df309a2 0x1aac30286030dd2) (w 0x37ce32b8cc31bd6 0x2da2342c68511f5 0x6643db878d1096 0x242c55848fb8562))))))) (q (q (q (q (q (q (w 0x411424586989e1f 0xf1a7adc6571586 0x242c52a4f6d84ea 0x3e2e00f8dda9eff) (w 0xd646848f7f158d 0x2b1e00f890b1f16 0x34241ac83890d09 0x21f426980708713)) (q (w 0x57c09a81310132 0x1394821468582ba 0x3e2e52a91b89eff 0x5400580111035) (w 0x402631984429fcf 0x4066348867b1a11 0x1862817cdeb195d 0x7c4bd4619883e))) (q (q (w 0xfbc5c2401f958e 0x1aac69b80d2958f 0x21f420f8dde81a7 0x1c0648586e90e02) (w 0x184e387856d0c25 0x21f4375856d0e15 0x242c33d86790462 0x1a8c3804b8595ca)) (q (w 0x101c058831c8e03 0x994156808308ae 0x21f434b8619083e 0x1c04385856d1bc6) (w 0xe9c27d865f170a 0x2344572861315ca 0x2524281801f243e 0x1e6450344079f0e)))) (q (q (q (w 0x101e2038f870c27 0x1aac3758dc1116d 0xe6c11847018e16 0x3f0c86a865f116f) (w 0x43f43cd4b85954a 0x204c169918f0382 0x2e743c88749112a 0xe1c2288b7f1032)) (q (w 0xde40cc8c5b0e6e 0x3d41588593038a 0x302c4d64451946a 0x27a2203c40718b7) (w 0x4144864d379f0e 0x487c4688b8b06c6 0x31da486c90b003e 0x20c2738c77852e))) (q (q (w 0x2ec40bc88af1bbf 0x258c5c582b106f2 0x140c90f890d11a2 0x25240cc8799140e) (w 0xc8400f8f871216 0x10c2203c4071a6e 0x2b343128689022a 0x316a08acb8b03c6)) (q (w 0x10247644407880e 0x243636490228d13 0x57c09a80a310f9 0x29149104c5b82ba) (w 0xb5c39d87a51436 0x267407a82b12312 0x3a9269bc59306f2 0x19e46cf4ea580fe))))) (q (q (q (q (w 0x408e13286909b3f 0x1a8c38486490f7d 0x259c317854d0d9a 0x40ce4d889ed13ee) (w 0x254c821c62f0f7d 0x19242a689a5134e 0x34848198b19154a 0x2acc58c5033880e)) (q (w 0x40ce819894d208b 0x435c28c91070a01 0x21043c58a1b1602 0x210e2c988431072) (w 0xde482dc8fb102d 0xac4317895ca0c7 0x664280838710de 0x27bc228895c90df))) (q (q (w 0x210c2fd44519336 0x114431785e50f7e 0x11460cc886f01da 0x1fec20484d11ee9) (w 0x256c2a6856d1e36 0x197422889e31196 0x13ec384870b0c92 0x30fa228c01f243e)) (q (w 0x254a228c4510d46 0x1fee4d289a720c6 0x423e45e911512b1 0x3ac88c862f0f7e) (w 0x1efe384864910de 0xde476d8a81102d 0x278c4ad82850562 0x361c351870b0f7e)))) (q (q (q (w 0x7c69087fb08a2 0x44aa228d033080e 0x1c2c7ba856d09a2 0x40dc45d86a30e12) (w 0x2acc3368c450d9a 0x373c07b80f50812 0x13ec2c98a351e36 0x17943178935128a)) (q (w 0x24cc0e3801f06f2 0x30d449c89411a42 0x101c81984511286 0xd8c33f8e5288a3) (w 0x18bc8a847bf9716 0x1eac324883f10df 0x2a060cc82db1ace 0x1a3a421c0ed1085))) (q (q (w 0x373e2688c358d02 0x286c3c690d701f1 0x1e943d583e7056a 0xb6c6408af51dfe) (w 0x3dd64cd81990b26 0x472138c2712045 0x23044fb48f791ee 0x1e341005023934e)) (q (w 0xb4c7be87ab0506 0x71c47d80ed0f62 0x28044b38a810562 0x7c3668b190d46) (w 0x40ce31781991336 0x1ae491391dd1185 0x153447689b112a6 0x40de00f83212066)))))) (q (q (q (q (q (w 0x40dc4d288c113d9 0x2ce445648c1a046 0x28d45d880f302f2 0x6644ae82b106f2) (w 0x15b46e7912ea047 0x21bc32487070b02 0x238445e88431716 0x2a043178199243e)) (q (w 0x408c8318321003e 0xc842a686cd0d46 0x2ce44554dcf803e 0x2d04079854d02f2) (w 0x256c15881c7146a 0x1fec1908dcf13c6 0x2e9446648ab803e 0xb4c3d691151602))) (q (q (w 0x6644ae89d70562 0x3ac831908e9b9f 0x2a0600f8dcf1502 0x44543d98e831195) (w 0x256c4ea8379102e 0x361c3518a8113c6 0x348446087fb1156 0x11441908407003e)) (q (w 0xed45558c0c8ff7 0x226a455c3791682 0x2e2c45581791bbe 0x3dc07a8c451176) (w 0xc8400f8a350b26 0x24d44a2893911ba 0x133c8fb489b9266 0x226c49f8547030a)))) (q (q (q (w 0x24cc0e39045129a 0x24e44a089431a42 0x114620384510ff6 0x2bf433e8d4b0e45) (w 0x1c2c32f865d1ca6 0x1b14373890b154a 0x226e7198d6a8ff7 0xcc445dc8d115ca)) (q (w 0x23060cc801f1702 0x252446080eb1175 0x1d3245dc45113d2 0xc843df88d101d6) (w 0x27a40cc890b1176 0x114450384511292 0x22ee15a83868e9b 0xf9c197832304b2))) (q (q (w 0x18bc2f2819915ea 0x3dd434e838684b3 0x1e244238d7904b2 0x18bc0cc8d351902) (w 0x9662c9801f0bca 0x441c0218fd91af1 0x54c1cb81689183 0x20c05880c5012e)) (q (w 0x23047328179115e 0x1c3c2b68de310fa 0x210c4378649020a 0x2344572825901da) (w 0x27e400f8593243e 0x18bc0cc89ad1216 0x54e28182e70bca 0x21546bc82b50e55))))) (q (q (q (q (w 0x1d244bc884b05ae 0x66440c8811102a 0x3e212cc5e50c5e 0x9645bf80431176) (w 0x2bd41f283e70de6 0x320431785e50332 0x20c63b40f98b26 0x5e42e188af097e)) (q (w 0x146450d8e65104a 0x234407688c11716 0x7c2c9921f01f2 0x18bc4d6890b1326) (w 0x1d340a985030bca 0x27a420389f305ce 0xe1a07cc4511292 0x2d148c741538562))) (q (q (w 0x54c0768f7d0506 0xac40e388fb0f62 0x66431780f912c6 0x264c4a489e913e6) (w 0x7c203845113f2 0x966120869881f3 0x1a8c3528f951985 0x114636784078cae)) (q (w 0xdcc0bf474d81f2 0x1e4440b8e3b200e 0xe1c4068193032e 0x210e0e382b10a02) (w 0x154415a84810419 0x3b143b68a6d09fe 0x182c8f583d90b0a 0x6440cb89f302ee)))) (q (q (q (w 0x359c190879911a2 0x1b9c7b08aa50f7e 0x264c4fc865709f6 0x237c2df801f1216) (w 0x251c12c86048903 0x1c242b686ab1bc6 0xc0a12cc6570e1e 0x1a943598397020a)) (q (w 0xd8c5c5894704e2 0x487c138c8d104b2 0x195c00f8481140e 0x1b92240c9491216) (w 0x181227fcf610d8a 0x2d5a372c9470482 0x90c25b82ad14be 0x1aac2f48cc30d16))) (q (q (w 0x1a3c13584ff0dca 0x195c4ee8f7f09ca 0x3ac13842ad935a 0x7c1d382ad0902) (w 0x26b44a4890b0cae 0x21f2138c0f90e9a 0x16042b68de3186a 0x2e2c4a386ab1cb2)) (q (w 0x242c32b825906c6 0x96491388d084b3 0x3e400f827112c6 0x3e63a68949135a) (w 0x966374856d0e19 0x9c635f8cb70d99 0x1fc03a8c2b0f89 0x24c451a80f3023e))))))))) (q (q (q (q (q (q (q (q (w 0x1b3458c86a70d52 0x245c9138cb71172 0x247c48a801f04e2 0x133c64e8a5084e3) (w 0x2492156c547030a 0x24b448f82ad04e2 0x1f5c79740f981f2 0x10dc4f689f7130a)) (q (w 0x233484088ca84e3 0x1c541ba8c90855b 0x66440544818e32 0x2e1442189e2899f) (w 0x489c4658e2b1716 0x27b44ad86e70d72 0x266c80489e511fa 0x18cc26744ff803e))) (q (q (w 0x151e1cd9152899f 0x278c35c8631069e 0x133c47e89ed12b6 0x9c21a7c6490cbe) (w 0xd3c55289ed0c66 0x477446542719816 0xb4a1a7c8fd13da 0x20343a491930d3e)) (q (w 0x18cc0cc83df1792 0x27b435c834e8d17 0x13fc07583210d16 0x2914554427184e2) (w 0x3a3c5e4895d1006 0x133c32487090dae 0xd3e00f85931816 0x278a27fc40f1e35)))) (q (q (q (w 0x256c27f874d9816 0x7c138834f0edb 0xc84345876c869f 0x9c600f8271069e) (w 0x2cf433681bf0c49 0x2dfc606871b0812 0x200c3c88a1b148a 0xd3e1bc8593101a)) (q (w 0x18cc345cbd71285 0x34841388c0b1282 0x19ec08a427181f2 0x133a08acb8b06c6) (w 0x1db655284cf8c92 0x60c57288db2225 0x278446a854b0af2 0xde482d91d28307))) (q (q (w 0x3ac3b6818312b2 0x60e00f86330886 0x1b3435191e32231 0x110c075854b14fa) (w 0xab20c1c1830c66 0x34840c142ad8af2 0x278466591d28307 0x29f481989f68edb)) (q (w 0xc843b6854b1632 0x18cc1388d210306 0x178c8a0476d81f2 0x275c41f86bb1752) (w 0xb4c5b481bf0f56 0x232415888131716 0x1ecc0cc88f912b2 0xc8443988470f12))))) (q (q (q (q (w 0x133c38347998c66 0x29f436682ad0d46 0x18cc22180eb0a96 0x3ac0c1876d0f32) (w 0x7c319844307be 0x60e07c82711a42 0x341a156c6b91ff9 0x2e7476d8517050a)) (q (w 0x205c38987b90f4a 0x29f44f18631081e 0xab44f683790a96 0x60c4ad89d50562) (w 0x9c407c801f1a42 0xa162a58a7c8307 0x250449f86330d16 0x60e07c82710306))) (q (q (w 0x180c3028fad11fd 0x9c632b8cc30d56 0x60a156c39702e1 0xd3c5e4418388a2) (w 0x7c46c8b851262 0x2cf2221cd21122e 0x28d407b901d234a 0x3bd407680e51262)) (q (w 0xc845c58ec504ae 0x236430686bb0886 0x22e415883df1236 0x348448b801f244e) (w 0x20445bf89308887 0x18b420791391996 0x133c2218928899f 0x12fc2c58b968887)))) (q (q (q (w 0x1f9440884450a2e 0x24a4316840f2272 0xf7c2218925050a 0x11444934285922a) (w 0x60e07c8183050a 0x11144b184092169 0x2e8426281bf0382 0x21743cb8dbf0caa)) (q (w 0x435c7cf87310e6e 0x21f450d87e90cf2 0x2f242b688031012 0x3b43798ae50e1e) (w 0x402407588d101ca 0x3cbc4f985e30f1e 0x463c31985ff0c92 0x1a7c16983230642))) (q (q (w 0x1eb41ef88411752 0x6644fc89932092 0x144c08a4285803e 0x242c38085791216) (w 0x277421b86c90af2 0x402407588d1050a 0xb4c82487ac822b 0x110e15881990642)) (q (w 0x258c2218ae5021d 0xa144ee8579022a 0x43e80480eb11a2 0x1fac28b8ebf0889) (w 0x3cbc41c88411436 0x15e408789f3081e 0x3ac468828513ba 0x43e31983df2012)))))) (q (q (q (q (q (w 0x92401a8f151eb5 0x251c30186050dca 0x26aa08ac6570bd2 0xdc434a8303052e) (w 0x1c6408f84d90cda 0x414457887d0e2a 0x2e740bc8ae5112a 0x2dfc54788d112c6)) (q (w 0x281c2c9921f09fe 0x1a8c35786d70dd2 0x195c00f8cc3154a 0x153c4ee810f13d2) (w 0x103c21b851309f6 0x38a4457428593e6 0x2a3c2e18179097e 0xb4836444382ae))) (q (q (w 0xf6432b8d1d0372 0xd8c5c584431baa 0x2a1c4128ba511a2 0x237c50588111436) (w 0x153c4ee801f1216 0xa144f9840f0a26 0x10dc08789e9022a 0x60c4a4892d09f6)) (q (w 0x3cc090428581f2 0x258c15881c7181e 0x4544f9840f050a 0x2524496810f13d2) (w 0x144c0c184fb0a9e 0xb6a08ac0f9086e 0x140440687491256 0x15e446880eb0662)))) (q (q (q (w 0x7c6618ac30d56 0xa1608789e90cae 0xd8c72c86ab128d 0x43c4f486570af2) (w 0x25244968115050a 0x427a221c0f90306 0x3a444f98631081e 0x6440c981971612)) (q (w 0xad41598d671006 0x1d9438185010d3e 0x195c00f899313f2 0xad6142810f13d2) (w 0x1bac1b282490c09 0xe9c15a8e590d56 0x43c4f48657003e 0x252446880eb050a))) (q (q (w 0x60c49681150886 0x94c0ac40f981f2 0x4561cb886c821f 0x60e3c4881121ad) (w 0x1c1a142c7c90765 0x7fa15ac6630b02 0x1b5c568436598fa 0x8c4334870e8887)) (q (w 0xac476d44519716 0x178e36b8706899f 0x31a2331ca451b1d 0x19a61cb82310586) (w 0x1a2e1ef8dd50a31 0xb4a380c78b21d9 0x291460647138326 0x3742af84f88edb))))) (q (q (q (q (w 0x13e602f820481bb 0xc222afc06d1329 0x16bc802430981ee 0x1e662988c4c8f1f) (w 0x39f23ebc2bd19b9 0x18bc5c6480b820a 0x1dfe0c7877e9087 0x34ca45cc6c91b81)) (q (w 0x8e46c648bb8b72 0x3be4cd80ee9183 0x3cba46ec6c520c1 0x1b2c81a48ff8c66) (w 0x246e4cd905c922b 0x2ff249acbf31a29 0x459c89e493f801a 0x26ae7058ef692f3))) (q (q (w 0x1f52528d1671729 0xf3487247d58796 0x2a06006915694db 0x8321e0c6830781) (w 0x3dc17b420d879a 0x27fe31789fe85ef 0x337a568c3951b6d 0x412f4b45a2ce)) (q (w 0x97e0cc8b688003 0x43ca0e9c41103a5 0x363c5ec4b69879a 0xf2e1e591a89703) (w 0x1b525c2c3611591 0x18b47fc453d8a7a 0x27ee1ef89fa971b 0x74a540c4711501)))) (q (q (q (w 0x363c5b441d3879a 0x295e0828a56879b 0x301440181f519fd 0x27b44c28eb31d4e) (w 0x2616318840f086e 0x3fc25b4c361155d 0x26145cac6cf0d4a 0x27dc4988cf1086e)) (q (w 0xe6c6f7498589f6 0x302c55a8984972f 0x20164028eb2930b 0x22f25d4c9891185) (w 0x2f5e00f89891bfe 0x254c5eb8c9512b1 0x275c4c488cc97af 0x83436f8b6497b3))) (q (q (w 0xb7c3d783e5055e 0x2ea407a836117a2 0xde42c98a351e36 0x18bc0e389a9003e) (w 0x269c27d8b95134a 0x6ec170420d9816 0x1aa4557835f1936 0x2e541068a5f0da2)) (q (w 0x348478e8bd709f6 0x8367b280f9130a 0x1ebe75381f51009 0x2f464ea8ec11195) (w 0x164c31987af2365 0x25644ad8bdb12ba 0x13ec5ca8c0b1a42 0x2f423d7ccad086e))))))) (q (q (q (q (q (q (w 0x2f640e3840f100a 0x13ec5ca8c0b1bfe 0x1ebe3d78437003e 0x42a457a81c12265) (w 0x1a7434d86e1167a 0x1a7c0fa8b3c95eb 0x119423f8be90bfe 0x301422280630e76)) (q (w 0x20343c8863307be 0x3acc404883f0fd2 0x2f660e3880497af 0x249a3d7ccad0f5d) (w 0x20445438b951d66 0x10dc27d85931416 0x24443d78c0b1252 0x3e44c2820d0f5e))) (q (q (w 0x2ad462989b0841b 0x1bac40747af841a 0x203e5c5870b0e1e 0x2c142fa845f1a6d) (w 0x3dc2c9899b0dc6 0x2e544d246e3946a 0x3c744d481cf0dc6 0x297400f81f109f6)) (q (w 0x83c10687af1896 0x3c746ff8ba8841f 0x83c7f08a5d003e 0x1ebe6d281ce841f) (w 0x28046dd862d039d 0x83c00f8ab51223 0x2e544f64985841a 0x83c21b84fb156a)))) (q (q (q (w 0x2e544ad4985930a 0x34844af4a5d9a42 0x2ea631684da960b 0x2ea421b84fb14b9) (w 0x2ea458281ce9753 0x2e7c2304b05803e 0x2c144cd862d23b2 0x20fc3d7801f03e2)) (q (w 0x7c1ef8eb31012 0x302c5ca89e2960b 0x23925d4c43709f6 0x103c27d8b95179e) (w 0x261458284371752 0x7a472c20d041e 0x170a488c9ed1222 0x209c2c98b7f087e))) (q (q (w 0x3acc4018a1b150e 0x318c488862d23a6 0x202441f87af156a 0x1ebe00f83df1d66) (w 0x1d342078dff17a1 0x2ad463189110f5e 0x83c4728cad003e 0x1e3412f420d841a)) (q (w 0x1f1c1d8420f9612 0x129e2d084a68763 0x128e07c820d0945 0x291a3a6c62d14d1) (w 0x39642b28575094e 0x26b43a689e901a6 0x242c08284a320fa 0x8344fc80f9007a))))) (q (q (q (q (w 0x10dc371861281a7 0x34c4b1894903e2 0x27744fc80f9007a 0x2232251c01f041a) (w 0x2e7c50386e723da 0x7c44c984a3135a 0x489c46882b101f2 0x7c069896313ba)) (q (w 0x3b12251c20d1292 0x20342fa87911646 0x462439b8501070e 0x1c921c3c2b10f62) (w 0x17d633e8f4d23e2 0x372c309cec7101d 0x242c640858b0bea 0x281c1c380f5041a))) (q (q (w 0x27cc31689ad0dc6 0xf40f889930946 0x489c46889f901f2 0x7c069896313ba) (w 0x2e1a1c3c20d1292 0x1c6c20481bf0c22 0x1ecc4488b7f1026 0x164c1bc8d3518fe)) (q (w 0x83400f89f9007a 0x281c48582cc8947 0x23441c389e90946 0x3e44a489dd244e) (w 0x8340698963003e 0xb343b28184859b 0x258c00f89490562 0x48ca0c2c20d01a6)))) (q (q (q (w 0x4b457280f3094e 0xc84198879111a2 0xf7c7598ec5101a 0xb343b28185135a) (w 0x34c4b182b1003e 0x479a0c2c20d1292 0x1b9c28185ad0c5a 0x3e401e8185140e)) (q (w 0xb342df820d13f2 0x6141c589e8830b 0x258c15882cd0eca 0x7c07c894901a6) (w 0x262446840d3841a 0x83450380d315f2 0x8344b189dd003e 0xa448258898830b))) (q (q (w 0x242c5b6919d03aa 0x1d603a845a859b 0x10dc2df820d0a05 0xb3416f4387830a) (w 0xb3606982bd041a 0x3cc4f986c914a1 0x29aa251c5191416 0x162c0828ced16da)) (q (w 0xb3449686330946 0x242c75988031436 0xe1c4d6896301a6 0x6d467142cd841a) (w 0x128e15e8cc305ba 0x1a0434a888f19dd 0x100c43e860909aa 0x1a9472c85750aca)))))) (q (q (q (q (q (w 0xd341af8ce119c6 0x1f5c44c84a316da 0xe1c16689e90cae 0x258c069890b09f6) (w 0x46b20c2c185041a 0x3442166c39719ae 0x1c9c6c543878a92 0x1f7c7dc44a382be)) (q (w 0xbbc25282610c2a 0x209c606871b0b86 0x200c5438791148a 0x3dc5e78501101a) (w 0x281c1bc8593146a 0x7c0c2820d086e 0x1b8e10684370a06 0x144c4ee8e5d1469))) (q (q (w 0x3e5c4ca474d89f6 0xd845098ac91356 0x20fc57a8aa88ecb 0x180a3d7c791148a) (w 0x1f7e2f4834f1812 0x203440187af1011 0x1ebe1ef8eb30c66 0x1ebc4f486570fbd)) (q (w 0x1d3449684ff13e6 0x1b8c4d6899313f2 0x28d407b80f50b26 0x8344ee801f140e) (w 0x19ec5b6474d830a 0x100c26f8fad0d1e 0x17a47488603036e 0x11b440147af8cae)))) (q (q (q (w 0x334c457446d901a 0xb8a3efc4bf09d2 0x1cc43cb825716da 0x17f48548191032a) (w 0x27e4157869f056e 0x18cc41f890b1326 0x6561ef8eb31012 0x428c2ff84850ca9)) (q (w 0x1cbc031819b0052 0xa6319878b0fb6 0x19cc130819505dd 0x34c28b871d0816) (w 0x27e43198af5148a 0x286c8b2802910be 0xde43c88d2f1006 0x202441f8185140e))) (q (q (w 0x26b41ef8eb3101a 0x8344c9801f0dc6 0x65417840298de6 0x16642cb8bd70a2a) (w 0x34c4c989f90052 0xde440687911a5e 0x286c8b28a07003e 0x26b475981851006)) (q (w 0x6145ec820d0dc6 0xa610686e3135a 0x207c33c91ef1355 0x15d42b2887d09aa) (w 0x18b407989f30116 0x24b401e808b8412 0x242c4fc86f30052 0x1d3437189ad01a6))))) (q (q (q (q (w 0x11b42804029841a 0x27cc2078631038e 0x27a447487af125a 0x34c48584fb0052) (w 0x281c00f818506f2 0x8343a686e3135a 0x23a404589e88053 0x27e401e890b0de6)) (q (w 0x1fec8b18e528117 0x453a0c2cdaf1216 0x1b9c48591851c66 0x8344d680d30052) (w 0x43545cb8fc2832b 0x31fc50542098dce 0xa4485820913e6 0x27a2242c20d01a6))) (q (q (w 0x27cc0e3880522d6 0x654242858b199a 0x6144b186e71216 0x121610680d30052) (w 0x461c719808522a9 0x27a2371c90b125a 0x82447489f30c5a 0x27e401e81951216)) (q (w 0x34c0148485125a 0x4d40b64029841a 0x656439878881a7 0x83635f810514a1) (w 0x2e544fb89fb13d9 0x24c44d884fb1816 0x25744fd895a890b 0x3bcc4d2471d92a6)))) (q (q (q (w 0x278a3a6c9a91186 0x13fc4f788cd1de6 0x266c38e8dff0e9a 0x13ec5ca8c0b003e) (w 0x24a474789268e3b 0x302c2c9871d123e 0x121624284fb172a 0x2e544eb89fb13a9)) (q (w 0x1c764d184fb1816 0x24923a6d0d10771 0x3e469084850e3a 0x3992242c0291e3a) (w 0x38c0bb8bbb21ee 0xb9c57c88d101d2 0x1c7600f85930052 0x13f4600834f13e5))) (q (q (w 0x246c1f3819b0036 0x3e4164892d0282 0xde44ce80f70052 0x1f6e4f4801f0b26) (w 0x27e43ed8ef311a1 0x258c00f80291326 0x281c4f480f90e3a 0xd923edc48513ba)) (q (w 0x1a4c0df8b7f04f6 0x12741e086190832 0x2b1c428887d0fa6 0x17b430685e90c6a) (w 0xd966f184370cae 0x9ec0418ffb0d09 0x2a1c78481ff115e 0x225c44887d10f16)))))))) (q (q (q (q (q (w 0x3c6c30784090e36 0x3cc1b289f3038e 0x164c1bc899d01ee 0x96400f83a712c6) (w 0x314430142598cae 0x195c00f85e9069e 0x1e1c50f9014869f 0xd3c4f981c70406)) (q (w 0x246c011801b04b2 0xb24014814106c2 0x164c1bc899d01ee 0x96600f871d12c6) (w 0x1f441928dbf0e99 0x5dc39b882f175e 0xd3e2c980e91d86 0x27cc2f48f150c05))) (q (q (w 0x195c12c89ad09fe 0x64468836109f6 0x264c068834f1236 0xa407b82c913f2) (w 0x164c4b18379133a 0x3e43ed801f0e3a 0x121449689dd140e 0x209c89c89e284b3)) (q (w 0xd3e54785c7081e 0x9621b2c34d17d5 0x2de407c43c1956a 0x24d47199168890b) (w 0x29946e5867d1216 0x3e41b08daf15ca 0x368a31ac3c104b2 0x20e42fd914b0322)))) (q (q (q (w 0x179457983e52392 0x155c66689f30c5e 0x192424a85850aa2 0x1b9c27d8a65154a) (w 0x3a4485899313f2 0x36bc468802901c6 0x283465a812a892b 0x8043c38a1b1612)) (q (w 0xec2342c62f038e 0x1a12123c24706e6 0x1746e943b1a21a 0x91c1d88731082e) (w 0x1a5413d8297115e 0x38cc4d684dd0cba 0x1c940e385e513f6 0x1c4410483a313e6))) (q (q (w 0x242c4c989f9003e 0xc845b6867f04ae 0x38c074890b092a 0x234400f81770052) (w 0x27a424289630c6a 0xf04496825901f2 0x3f0c1369120848f 0x12162ab87248763)) (q (w 0x1a3c4d682671bc6 0x125633f86310d22 0x1a442c282670909 0x3d2c72c8657230a) (w 0x1b9c6618b6d0cfe 0x44248158694890b 0x13ac247848b0f0e 0x1a94392858b1c66))))) (q (q (q (w 0x12144d68ef50746 0xec44f981c7092a 0x39644b18b6d0cfe 0x13ec0c286571986) (w 0x2c9a0c2c90b0dce 0x242c15e87d71806 0x121603b811e8763 0xf044968185048d)) (q (w 0x27720c2c25901f2 0x61612c8185156a 0x91e2bc83610945 0x9662a58dd70da1) (w 0x1a7c15b90cd2325 0x125602f8c968783 0x96607c82590309 0x128e0e3863119a9))) (q (q (w 0x13ec12c8f1d1729 0x230c075893884b3 0x250c07588cc8b0b 0x3e412381848c6b) (w 0x1a164fd89f2848f 0x27a4496890b0412 0x16fc28180f904b2 0x2e42104c259030a)) (q (w 0x18cc535471d9f06 0x27a42df8a5f125a 0x1f4e12c80f9030a 0x1a2c34a80f31f05) (w 0x173c2ea8705016e 0x27a42df8a5f23fa 0x1f4c5b6867b030a 0x1a2e12c890b01f2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,6287759922768338584462920419164164),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,139094060081216),(20,139094060081172),(21,62871669684270893469147278),(30,9150346227178059522133),(41,1008923427472842921),(44,7305658333200229924999),(53,6235476935654773530676),(56,74961075566961964667256977),(58,972891882211819655),(61,9150580475938649784477),(69,626472621581068603724212641865),(71,14315015698960621871108),(105,999919526551462038),(106,1270064574820999191),(107,74357461319977529968476322),(110,117661972979867),(119,1918587496001439842308),(124,1139509673046237269),(135,1067456477390938266),(138,1040432130780577942),(149,13208364209366676987945),(150,11437553318590417379350),(161,11363649242107861958661),(169,382836208453320724),(177,1004423673720004748),(191,28317776298909169624835092882556359134184931999748),(192,28318010464902690997973752619012672195767316824068),(193,15348159491519101042695),(194,1139533862302048341),(195,15101141161),(202,89766579484054497595400233),(208,10773132750418941878276),(209,10773348923201055662084),(210,10773348927599370608644),(217,99517413433477),(220,810742502202318980),(221,1026915284316102788),(222,1026919682631049348),(225,2150190453584585897409895756611588),(226,3468379729264902479879),(231,6235476935654773530689),(232,10847144907794660253702),(233,2150158273491089243907087965470759),(244,819750800968704134),(245,1035927981531660455),(246,1035923583082487942),(247,1035927981531652230),(249,6491138615640223706682639711019045),(251,963883583378350223),(260,9408979013653196628053),(262,16711606453),(263,1052373858783932617113202999337),(266,16644112438),(273,38085074311363111413989420),(276,11342602385),(279,886458763716739087169086742566),(280,102266259734690),(283,136905774383158),(286,1878069767647412269),(291,9335079414381587128405),(300,1139547606197395541),(303,886454532439467932373360197673),(312,1139536614034833596),(315,140202632142998),(319,1148557009710866622),(322,1873533183275270192),(325,32038895664264827462058000),(329,869296994543485073),(342,8191178622027722571918),(346,1139548160047816861),(349,163425616602537183589726994436),(358,67102135271651103778979985),(360,11363464595622852853780),(372,3837305617285277843464),(379,3837386685926122905607),(380,104465886920854),(384,2892073),(388,3210062261838185570311),(389,262462330902642123870004674578),(391,136354542723144),(392,126035017979635242799349786),(397,1108009767241474203),(398,936835043887792261),(406,1711436585125765149),(416,1117016417277452494),(419,869298643609600157),(423,569521330422084696815641894944),(434,16980074677),(436,1135012671898681500),(439,16710942792),(448,38085074315869460290191404),(449,118210990096529),(450,869299743725289634),(451,15101141175),(452,9408979015304142626978),(453,9335169519913803677865),(457,140200685994159),(459,105015642783906),(469,4686035998007800414273),(472,1148554259790749877),(478,140204511649982),(480,67128163980078295343264329063750549545),(485,567612091668746426044034163334837342191622),(486,123324527485173324740878398),(487,216060880781411),(488,887298196832829572),(489,896305396087570564),(490,950348591616016516),(491,124804368744580),(500,32946918275626545650696196),(501,11953940565911115702276),(512,1026937276964864197),(513,954875284611965060),(514,1026932878649892996),(515,1139546510780170408),(524,12027736546106405347334),(525,12027736550504854511622),(529,1031448024156020871),(532,999917878962151559),(535,1035945575865450695),(536,963883583378350214),(537,1035941177416278150),(538,69521204585161854402232454),(545,139102985871421),(552,76472675581357917373481117),(554,65289669037080275546398856),(560,16710942816),(561,13490110599),(562,15053020595190753755202),(564,4686035980413466746918),(566,103064763508823717417771046),(567,932334193106534532),(569,15089914069593136472110),(570,1148555359436914863),(571,38387195256937462955900969),(572,119860593524899),(576,63473212966837899587181743815665393708),(578,118757323317381),(579,15385070990219155111948),(586,31435281372249343889055751),(591,1117018058960478249),(593,31133049917342388060495894),(595,136354543165644),(614,831925025839625061987854589985),(615,11363577191111229612061),(621,16710942774),(624,1013429776952729733),(629,1860043277261791305),(636,89464347903039054343880711),(639,314467903397401870129397424169),(641,139104864698440),(644,9335065929974743187652),(655,1860038328989564950),(657,999917878962077846),(660,125908377215123),(665,1135037413527748780),(666,16711950551),(670,16711950549),(675,140200551743650),(681,1135032463242166447),(682,1932111316660215834),(687,1116972981668618372),(706,7379508363184359145493),(717,869294245227544733),(747,9408852908468806017232),(753,139104060407931),(755,38388006895679900658139191),(757,15436906723),(762,9408839390522091315362),(764,13135149190774271000644),(777,9408979010358152020125),(780,127007486189734),(786,130857387475110),(788,1026939476592099475),(794,8486313007608073199637),(800,1724935288440676425),(801,38388006954235494054682697),(802,33551602663459632861003820),(803,122060287959238),(808,1639378441399468076),(809,1639370194458083372),(810,1639378441399271468),(817,227057674838110),(820,1121496924207546530),(821,56829324605287432133439569433671221335),(825,1648378493358686254),(826,1648386740299874350),(834,74961886773292312050606121),(836,1860096056034598999),(837,5132021626938948619233584975896661),(848,237502699683890),(881,9408979024650528268328),(882,8707894651362471190696),(887,1148555906575147164),(896,15975348768584748933125),(905,11363464594523139973161),(910,76774980764688875527520398),(914,140203706269886),(915,125355601207437),(917,1751936540138848260),(918,999903581418209427),(919,1769950938648330244),(920,1787965337157812228),(921,1860020734655873062),(922,1751958533056086060),(923,1823994134176776196),(924,3318039),(925,1842008532686258180),(926,945855437886111891),(927,1878069768117198868),(928,99135754568056224505733137),(929,31133308234815862091358230),(930,20737335316),(931,1769972931565568044),(932,3547445),(933,563017030879059988),(934,11806208975237974040597),(936,1148555359436914878),(937,3481873),(938,3547409),(939,3136189716049103593478),(941,3252501),(942,3318037),(943,2629943),(944,954875284611965065),(945,139104060145843),(946,9335169493521765998728),(947,3318043),(948,3350811),(949,2629917),(950,1860056471401119795),(951,3547421),(954,3318049),(955,3350817),(957,3252517),(959,16980418723),(960,3252519),(961,9408979024653011640521),(962,3350823),(965,3547433),(966,3481897),(967,1148538315932745878),(968,3547447),(969,14352044320389790793794),(970,14499618272979467206722),(971,1783483730447679532),(972,122060220833975),(973,1819512527466643500),(974,1842030525603495980),(975,262470492148165809933201719312),(976,14942340130748496445506),(977,3837377677628564643848),(979,29319919505397767626555414),(980,3121461),(983,626467483794107376170584940706),(984,463918594066366471),(986,3137847),(989,1950092727203282982),(990,118760746254400),(991,9408978992213727133853),(992,3350845),(993,257511175503540295367743766536),(994,756685010740740136),(1000,3547457),(1001,76472970783307391363113045),(1002,262473514794756239832910438404),(1003,125906363785349),(1007,812163627474001710013580083241),(1011,3449161),(1012,3481929),(1013,3514697),(1015,224307217989731),(1016,869291496784019613),(1017,14610298737421724516418),(1018,229256362475570),(1019,231455385731122),(1020,337597330710413526240025164230273867882518),(1022,138548599619708),(1024,14905446628856175190060),(1027,563017029335351316),(1029,10134519862),(1031,1139531663682060445),(1033,11437553318590417379366),(1035,11437445230550093045801),(1037,900800198816596040),(1038,954843394345042004),(1040,864771401797632064),(1041,11812544675),(1045,3514721),(1046,1134987379439861884),(1048,1143994578694602878),(1049,963850593599782998),(1050,819735405523927094),(1051,1035908187637710950),(1053,3416421),(1054,3449189),(1055,3481957),(1057,13134545706772720951337),(1058,13245230659421577183240),(1060,3449191),(1061,3481959),(1067,1008886589873487968),(1073,810728206269186100),(1074,14020088513049668362285),(1076,657604719426961424),(1077,227057339220018),(1078,1040435979809554582),(1079,13134568225872583925796),(1080,107598382910851808959569961),(1081,126034354072493372836585513),(1082,127008694149255),(1083,51177427936563469212387985891740778502),(1084,8449581680390435315848),(1085,125356607971496),(1086,136354073264332),(1088,936843839980814476),(1089,125909182521477),(1095,105015844151461),(1100,136351724003460),(1101,1148557009845059767),(1104,1040455772025577638),(1108,1945611670181830729),(1109,38386863053417298511839264),(1114,138003474981060),(1115,1148522920018280610),(1116,127008761110703),(1117,1148557007630278818),(1120,4575283464424686755886),(1131,936844941103079560),(1133,123709823844559),(1134,77078245444448234050519202),(1135,9335169494616445280343),(1137,12618144956902162440271),(1141,237503035449404),(1143,127008023060627),(1145,1144044063160664238),(1147,10921148088757516550180),(1149,11474338740137988890665),(1151,107598198429891477224464425),(1153,136354543141080),(1155,130857253478605),(1156,140200686092433),(1158,1071983717189468310),(1160,5152358512251447437587590561833033),(1162,8191327264456335212694),(1166,1139548160584810669),(1173,129757741858853),(1178,9408654724793481052317),(1179,125906229469331),(1183,1013430322749137040),(1187,8707894651362471149736),(1192,9408663734191759048854),(1200,1540282755446136851),(1204,89767428043307229095829545),(1212,99517480640669),(1216,126035128835749417312296977),(1222,1013431976714764495),(1223,1148541614803321039),(1224,7859263343234412232836),(1226,136349240836228),(1228,8117540287060575830148),(1229,67),(1230,4685896380920115945494),(1246,623989790068521253647528067228),(1254,9076770979996205637767),(1261,1035941177416278183),(1267,31435797935126603016470548),(1272,96716463884617087231197205),(1277,3800484190580992712745),(1279,33249260523574189116170278),(1281,1585336894333050960),(1285,1540287703718486089),(1286,1540287703919812687),(1287,1139547059999383580),(1288,1107989974220185750),(1290,1720444885033271358),(1291,95118830051482),(1292,9408812373322977894598),(1293,3383639),(1294,169880251179037),(1295,3383607),(1296,3416445),(1297,4612172460518827065376),(1298,4612235516962065334352),(1299,4686036004055785652256),(1300,1139540462392541341),(1301,131401304367238),(1302,130857387319462),(1303,140203706269907),(1304,120960977666261),(1305,13023973324872827199510),(1306,4685909891719199383574),(1307,1116968033194614833),(1308,8301953676907440742550),(1309,138003475005653),(1310,1139540462862532821),(1311,140204713017564),(1312,9408839395470833500310),(1313,140202229817554),(1314,3383679),(1316,103364630306956),(1317,10134519894),(1318,972894631594893445),(1319,981885336094474395),(1320,135252212621462),(1321,139104932896988),(1322,106115691282594),(1323,76472675419212386325897270),(1324,136903760969800),(1325,14563311688),(1326,9335174014165903507510),(1327,14563409992),(1328,3416349),(1329,2892061),(1330,140204712886460),(1331,12953551010),(1334,262470492369558262365773406226),(1335,37783433354935644885319712),(1336,311994441502525245713119985710),(1337,1148524018187550862),(1338,194070111248406),(1339,3137889),(1340,38387453493361538668937248),(1341,1148544913472061602),(1342,16711999704),(1343,1616848896913907734),(1344,122059683496071),(1345,140200014823574),(1346,140200014921878),(1347,3416405),(1348,436900846606352404),(1349,9371648620261259255829),(1350,1544788004810915872),(1351,436900846740488224),(1352,2892097),(1353,1445708813008764960),(1354,240188780329896536974230421536),(1355,2629941),(1356,11400380605617169367072),(1357,968378385771675798),(1358,8523368657784919367830),(1359,3449173),(1360,135255031472338),(1361,792725353370058887),(1363,120960776315027),(1364,14093884496543291547703),(1365,3137857),(1366,1013428676904665224),(1367,16577429685),(1368,139101174309026),(1369,119309091799092),(1370,2089209),(1371,990910679573176521),(1372,12953551017),(1373,923334691171475592),(1374,9150593984538441228438),(1375,136905774579798),(1376,16711876791),(1377,139103590645948),(1378,262470492037476332793191841836),(1380,12617949331),(1381,7933005284632488460420),(1382,15101296847),(1383,17114341552),(1384,9408947485158948487325),(1385,14765711573),(1386,120960574963781),(1387,31435650338658765123092488),(1388,139102516584605),(1389,1139529467276443805),(1390,68916741666347340694356100),(1391,1108012517093875847),(1392,3416373),(1393,3800484190580992712726),(1394,139101979771037),(1395,2793781),(1396,262470492295739760873408970758),(1397,3136252766445698842644),(1398,105563250786368),(1399,14564270166),(1400,14563328072),(1403,3579051200253008281620),(1404,139100503318685),(1405,815247201072857245),(1406,1148522920622260386),(1407,1724914395571945504),(1408,3514709),(1409,106114214822024),(1411,1013428677844189334),(1412,3383655),(1413,13171443699621292458022),(1414,1720444883154198590),(1415,139104194699472),(1416,116010759012502),(1417,9335052421375286984858),(1418,9335065933273479381197),(1419,1148518522240155798),(1420,17114800344),(1421,140202833805520),(1422,1139548159779184797),(1423,1013428677374435525),(1424,12953567401),(1426,14429905059),(1428,106114214838408),(1429,139101174366365),(1430,19647332235249081842450464),(1431,3121509),(1432,169882936098876),(1433,4612235490570833002516),(1434,9076816019291618558130),(1435,972894631259349149),(1436,118760745910417),(1437,38388006751549868504137766),(1438,11437553318590417354790),(1439,1855518784765788192),(1440,38385793119740276106379296),(1441,4612235510912603635741),(1442,7084410011351044702364),(1443,9408947493957323702462),(1444,9371954918370892693659),(1445,76775054650753708889129102),(1446,1031448573777617060),(1447,9076816018191502762162),(1448,972894631259349128),(1449,4612235486722340978717),(1450,274854729019115366590001463342),(1451,123709958062225),(1452,3449175),(1453,210562785665094),(1454,31435650401713008532815880),(1455,31435650338658765257310216),(1456,257520848090832965900962103304),(1457,1148557009711120606),(1458,38387896201690914952200230),(1459,130855843782823),(1460,139104798285981),(1461,1067449880321269896),(1462,1139514621721690274),(1463,3449129),(1464,210564866326588),(1465,194072191909948),(1466,4612235510913610252320),(1467,1387141674270367780),(1468,17114259637),(1469,13134635782615975370788),(1470,12282405028),(1471,1540300898059345990),(1472,945824577910268267328631742508),(1473,139102919516317),(1474,139100368904339),(1476,1396149973036736550),(1477,1139514621251829917),(1478,13208364209366677250121),(1479,4686022487209387999264),(1480,76774980764688875326193806),(1481,27985092676),(1482,1139547610292060360),(1484,210562987049040),(1485,3121495),(1486,3514711),(1488,89464348029142593159110694),(1489,9187302802008508219542),(1490,186922681409565),(1491,208915733127228),(1493,106115154329757),(1494,1589806406750928928),(1495,3579091724402914983968),(1496,19647332235247982129479712),(1497,19647332235247982129446932),(1498,1071976571437711533),(1499,4612235510914549776416),(1500,15973613741),(1501,572010484829044768),(1502,1135037963283595468),(1503,1148555905367113890),(1504,3468379729264902455318),(1505,257515709381291302889053274120),(1506,1108005919353659542),(1507,106114684567709),(1508,186923755413577),(1509,193528073035808),(1510,3121493),(1513,1135037963283333292),(1514,1148539963320803478),(1518,1878069772278210637),(1519,136353938743447),(1520,562996686692458516),(1521,103366375415972),(1522,1116985626119446660),(1523,1076464776828543126),(1526,886458763938104537795170590758),(1527,940942028867007175288410374204),(1528,869298644079460514),(1529,851279847053607069),(1530,31435650338658765257605152),(1531,9224371956933029675165),(1532,1148538865957093533),(1533,139103590695076),(1535,229253879201812),(1536,31133566403654604560826376),(1537,12148162733),(1539,9335083936124767641762),(1541,2040039),(1543,3210048751039303434262),(1544,3579091724402780667936),(1545,1148553160883396798),(1546,120960776314949),(1547,1148557009711120574),(1548,1396146124611698710),(1549,1031448573777313925),(1550,4686035980413802307616),(1551,89464237222577360865640456),(1552,120958896808083),(1553,208915598377011),(1554,1927609364018274324),(1555,1031445275444158597),(1556,9224480046622218576019),(1557,945853788819996819),(1558,1148553160883421371),(1559,176478126473248),(1560,3579028674008131698720),(1561,2109625644956453574011460675485704),(1562,129756332417199),(1563,1107986125592780823),(1564,1499272),(1565,9298023808193998979227),(1566,16712122581),(1567,16712122569),(1568,2941225),(1569,16711868599),(1571,120960977436829),(1572,562996686222671901),(1573,16710697014),(1575,113260906021007),(1577,16711753897),(1578,11806208974137992675345),(1579,170979897163798),(1580,9298023809293577765020),(1581,9150575965740274655389),(1582,19647332212727234408218646),(1583,8302025743849005637831),(1584,4686035991409455538205),(1585,136904567070889),(1586,4612172462718185971772),(1587,118761685950660),(1588,136901949841586),(1589,13134568226422339821604),(1590,138555176239228),(1591,563017029335293981),(1592,15973589168),(1593,4685941425714160590910),(1594,106115020112017),(1595,114360954527880),(1596,3137895),(1597,1121523316177813670),(1600,423386199433068564),(1601,6896234692500512485065066195116053),(1602,139101174423714),(1603,12953493677),(1604,31435871780660139646042134),(1605,123709958062287),(1606,1107994922022486151),(1607,990895283725705373),(1608,314470321470415540720478142508),(1609,1013428676904648840),(1612,3800421139085892173844),(1613,118759403962501),(1615,4612235516961259692061),(1616,139104999022653),(1617,123709555400912),(1618,123709555400911),(1619,1013428677374484637),(1620,14497161349),(1621,9076870067985174544455),(1622,2040033),(1623,106115355779234),(1624,106115489874065),(1625,8781474434586324025489),(1627,1121515615501746216),(1628,127005875388591),(1629,9224227824150620029085),(1630,9076811516241478590614),(1631,103366240837765),(1632,120958897053853),(1633,139105000005820),(1634,139101174407330),(1635,837764099563708551),(1636,140200686035106),(1638,140204511650014),(1639,15235195044),(1640,1148548762367180966),(1644,140200686092464),(1645,9298023808193663434908),(1646,125906229543045),(1649,76473819180408546650243222),(1650,4612235513112969158716),(1651,1040435979809628310),(1652,9408852906269715611798),(1653,15975173135897138167840),(1654,122058073038998),(1656,139654687866952),(1657,1013406682913538184),(1658,990895283188768901),(1659,13208332683068834390054),(1660,1116971876787560489),(1661,1148544911525945506),(1662,106114684649634),(1664,1139534415280120018),(1665,235850948968468),(1666,125909249663177),(1668,1139516821281816738),(1669,1135011022027219100),(1670,1108016365720871110),(1671,972894631594369157),(1672,1769655),(1673,1720444885033402430),(1675,9408947485158747242658),(1676,93701159967618915289718806),(1677,1130533264211607716),(1679,9408947485157673500834),(1680,2039991),(1681,14430150852),(1682,118209446625427),(1683,118209647952019),(1684,118209647976595),(1685,4686035998008270110752),(1686,572010485097414688),(1687,1396163717401862163),(1688,1585336894333083680),(1690,27985092628),(1692,436900846605959188),(1693,9408956492909435797708),(1694,108202698242201285109932073),(1695,9408812373322977894601),(1696,9408979024651333779644),(1697,136354408882380),(1698,14610186140833836236816),(1699,14094708658021262041135),(1700,11437229051169969717255),(1702,68916889244808477935108253),(1703,25502392427),(1704,120960709206217),(1705,972895730905170070),(1706,208915598377019),(1707,208915598368797),(1708,9408965508355497582782),(1709,136353871487108),(1710,115464222261428487545389103),(1711,129756332163183),(1712,1148557008100319415),(1713,37480722203628425615786028),(1714,37480722203630075017445425),(1716,12617965749),(1718,1603340298196131876),(1719,11437229051170506792998),(1720,14020966716623856967712),(1721,229254953082957),(1722,208915598417979),(1723,1148547662855405744),(1724,13208337187768711176199),(1725,102266125434927),(1726,27986010197),(1727,107598235323386768985858053),(1728,1396220891536703526),(1729,140203236393136),(1730,13134568226422474448964),(1732,968378385771675814),(1735,210015244607582),(1736,519972560299795235629690440237428496515116),(1737,140203236507838),(1738,1071983720075550921),(1739,1148544913740849353),(1740,139104999932013),(1741,108312969494662),(1742,10920940888539839766533),(1743,1108012517094449353),(1744,1720480069539807326),(1747,1720444884026400827),(1748,76170591758970140204089500),(1749,1148557009711014095),(1750,140204712624301),(1751,140204712566957),(1752,113811265822860),(1753,127008023109777),(1754,106115624304813),(1756,269902968788186869195566759980),(1758,76471494859125663271723153),(1759,14905446628855839596585),(1761,981902380337037398),(1762,38387896201692564689485856),(1763,9408956488511255027847),(1764,1589840494832894014),(1765,1139547059999326365),(1766,1139540462862303419),(1768,9150557956290641444996),(1772,1148544912331382946),(1773,16644579516),(1774,1720506457818873950),(1776,8523368657784785150088),(1777,136354073288905),(1778,8412688192243150422148),(1779,1139536614907093149),(1780,113809185407112),(1781,139103590383803),(1782,114860497212376924770050133),(1783,9335178503470605254818),(1784,4686035998008270094368),(1785,9335083936125573103778),(1786,8412697195593711812805),(1787,68916815471344631917691080),(1788,9408947493957592137926),(1789,2941239),(1790,122408425186410819356295234),(1792,187474920620082),(1793,1400689310483333182),(1794,4612235516962333696073),(1795,140202162446514),(1796,77078245480477032680317118),(1798,2040023),(1799,106115020128413),(1800,19647332235249081641074710),(1801,118211795820677),(1802,120409140994188),(1803,972891882211819653),(1804,13023869716791220813832),(1805,2576123542324171682469133957726216),(1806,968389929234120836),(1807,4686022494356415168544),(1808,1720444885033402462),(1809,1148556458747240655),(1810,990904630581108881),(1811,140204712829133),(1812,114360954527884),(1813,140204511772847),(1814,815249400767201437),(1815,792713258406576263),(1816,871608923411475773052359835680),(1817,140204377366732),(1818,107599010100150317097787465),(1819,129756131041456),(1820,1067478469435760772),(1821,11437445232199360462895),(1822,11437445226701466550279),(1823,1765480330611507246),(1824,936845489248256133),(1825,1148538315999994054),(1826,1148553160413692102),(1827,14020088513050138124341),(1828,1076486768202145926),(1829,139103590383780),(1830,1585320401457127453),(1831,8191282194922742087814),(1832,6973306160707474538528),(1834,16711950519),(1835,1139534415280120004),(1836,139105000005852),(1837,14497276087),(1838,9150593984538441228311),(1839,125907840303268),(1840,125908041703600),(1841,17114800353),(1842,436900846740176918),(1843,9076798002144061571255),(1844,572025878461530172),(1845,4686035996356855111709),(1846,14496702597),(1847,855780146803818641),(1848,7785431311700773118084),(1849,14496628871),(1850,14496702599),(1851,118760746057768),(1852,215421516141055859897210675204),(1853,1769607),(1855,1026920232789540996),(1856,7674638263315883761800),(1857,229253879078941),(1858,120960977641668),(1859,125909249466541),(1860,227055460081686),(1861,139104865493175),(1862,136901480038575),(1863,3800484194429417726025),(1864,129757876101284),(1865,5050931584468169460148515973373992),(1866,2535556245424471096730552237522982),(1867,17114579127),(1868,10067517573),(1869,129757876101316),(1870,9076770979996407218326),(1871,12618036868861838041110),(1872,732917933985560745725237952520),(1873,1148557009912316094),(1874,136352931922057),(1875,3800484189480675475476),(1876,7121298999747663904913),(1877,123709823836373),(1878,227054990180374),(1879,15200585535083281694728),(1880,1031448572972146821),(1881,1531279404348022804),(1882,436899197472735254),(1883,15101313225),(1884,1387141674270367764),(1885,14496899205),(1886,118761551528117),(1889,12987079838376353341469),(1891,17114579119),(1892,1860056471602651206),(1893,123709823819986),(1894,990910679573143685),(1895,123709958094993),(1896,1148544913740783817),(1897,1013423728363954326),(1898,125906699329705),(1899,17114521813),(1900,140202833731774),(1902,31435650307130816536387592),(1903,8523368657784919343254),(1904,8449626707038980866180),(1905,1139540462862344349),(1906,136902083592256),(1907,17114341545),(1908,139100368961693),(1909,1031443076219551945),(1910,140203706294462),(1911,17114456254),(1912,9335178530960543547549),(1914,140204713099439),(1916,2924853),(1917,9076770979996205965462),(1918,16711950486),(1919,4501446939737518915604),(1920,129756130836625),(1921,11342626961),(1922,118761551708365),(1923,92919873806472),(1924,11806353092076256960529),(1925,14093884498192558989367),(1926,1139516821416157346),(1927,139104865493161),(1928,1013428677710028996),(1929,9076798003793396162695),(1931,1400652473018236964),(1932,123709823844557),(1933,314467903397401868480129982505),(1934,2040009),(1935,115457101809195093984813111),(1936,123709957972125),(1937,122055857528847),(1938,139102651064477),(1939,869298093988085922),(1940,11363757329598631878676),(1941,68916741666350639430566020),(1942,120411020501147),(1944,1130525566757953671),(1945,1384583),(1946,1071983719337238694),(1947,139101174407337),(1948,16644235318),(1949,106114617516196),(1950,1071986467646464175),(1951,11437553318590417354774),(1952,572025877857476637),(1953,2695489),(1954,139101979811997),(1955,8412688185644134318230),(1956,140204712960188),(1959,136904230830134),(1960,129757741613093),(1961,954875284611965063),(1962,11806353092076257116189),(1963,118760745910407),(1964,9076798003793396162710),(1966,1117016417277452492),(1967,7932955736241568268438),(1968,140204712960220),(1969,1108001519562055830),(1971,16711852215),(1972,1441256895997812796),(1973,16711753911),(1974,131404592971951),(1975,125909249401001),(1976,4686036000206689476668),(1977,11806479192865823432736),(1979,9408654726442077364369),(1980,69823657410009289765077124),(1981,1013422626637562001),(1982,3456759802610970310560007358970267057571020804),(1983,1139536614907257008),(1984,76473265994280557752893597),(1986,1040435979809603750),(1987,16711999689),(1988,1148548762367180998),(1989,869298094659174562),(1990,140203236311206),(1991,136905708282069),(1992,1026921332502495364),(1993,71335072983966311997833381),(1996,421971238626495623837783361260723659489286),(1997,4686036005155297280032),(1998,76473265944715673285705885),(1999,15089819494550180372486),(2000,959366236768223379),(2001,67103426629301357362954382),(2002,8191345249716041629846),(2003,9335178522162974015650),(2004,136902688022692),(2005,1711437685778194461),(2007,1711436586065240109),(2008,571993285661066193087746924678),(2009,9150593984538441072785),(2010,1013431976379072695),(2011,14564368470),(2013,1855518784765788208),(2014,45640750174646680762785830),(2015,37783433305411992103944221),(2016,1540340480276619286),(2017,140204712976574),(2018,15973842993),(2019,1148541614467629239),(2020,107598235323386772274618404),(2021,1013406682913554568),(2022,140204712763580),(2023,139103322169557),(2024,139103724937380),(2025,14161453220),(2026,4686022490505305563183),(2027,16711753878),(2029,139102919524565),(2030,16577372324),(2031,136903493329060),(2033,1585320400047841297),(2034,8449478080004202184840),(2035,981897982156275784),(2036,2040021),(2037,17114800341),(2038,16711999701),(2039,995412079304810661),(2041,139104932593728),(2042,118210990252182),(2043,108202919607636519910301769),(2047,140202833797265),(2048,1540287703248609302),(2049,255046176679795867854066466838),(2051,1396163716931960851),(2052,3726625148993387438100),(2053,6004316231099598000573751083728900),(2054,14497276051),(2055,15101239432),(2056,122060287959175),(2057,123155436830816),(2059,2576128491667288936085707345477676),(2060,76473265994265715688210594),(2061,136903760986196),(2063,262463237744553761983627837444),(2064,144294679032498808326202026140991415001134),(2066,9298059812248247607377),(2067,76775497444674020832575662),(2068,1860055372157902903),(2070,51177306242105847302383458256748167174),(2071,9335083931727190958242),(2072,4685909891720541372436),(2076,262470492037476332790507159556),(2077,1000352269719158943043713048608),(2078,99135754568063921825587268),(2079,1022632168259496368033604354070),(2080,999917878961954963),(2081,3984960646211910934569),(2083,11363649242107862130708),(2086,123709823836368),(2087,68725181423645),(2088,130306893258909),(2089,116010960257179),(2090,118211661512887),(2091,4503229787095005882048728666259588),(2092,130305081458861),(2093,3800484176835083935785),(2095,119687567288493311217205314),(2098,120960574890117),(2099,1022421581635739802),(2100,107598124516805045628854313),(2101,4990062091780815668180820811907206),(2102,14497013896),(2103,118210252169382),(2104,963883583378350217),(2105,89464348029142593159110664),(2106,1108016365720846471),(2107,2150158273491163044391432973639684),(2108,11363649245956354228265),(2109,1108003718115508390),(2111,38388006895679902000422967),(2113,1035945575865442455),(2114,1761416),(2115,229256698241084),(2116,176480140107836),(2117,4686035980413936566320),(2118,4686035980413466746928),(2120,1724914395572043824),(2121,1035941177416278159),(2123,1396149973305188390),(2124,14093884496543895789647),(2125,12618144960200965808201),(2126,32947139744644019507281964),(2128,2150098845719447346883892655210500),(2130,115461003124883),(2131,117110270566547),(2132,107598235323386772274356229),(2133,17613609726801645310645872814238875652),(2134,99135754586074471910154310),(2135,262474118076930293647676858374),(2136,1441256888481579040),(2137,14905541226988472623148),(2139,990910679572619397),(2141,58488607987598038720289831629701349408),(2142,13208422760010325221414),(2143,99135754491495030974652433),(2144,11342626949),(2145,119989097627488584571437060),(2146,119687567144360528807575596),(2147,196269604249673),(2148,945856537599066259),(2149,119989023840511190087385094),(2153,140202833838225),(2156,14093884496544365289527),(2160,11363649248705133256724),(2161,14905446623357811671084),(2163,123708548235409),(2164,1148524020133937302),(2165,16644235396),(2166,10920940892388331790341),(2168,56494339979131811298532873379673972742),(2170,243207025469734916),(2175,140203236565190),(2177,139103590449316),(2179,243207025671061508),(2181,1711436583045472316),(2183,208915598770227),(2184,936859236566106183),(2190,1639370194458026028),(2191,114861382656080365784367148),(2192,140203236565158),(2193,99135754523020228232028167),(2194,108202919607636518030991401),(2199,981897982156128310),(2200,127005875363985),(2202,1035947774888738918),(2203,136904231075936),(2204,229254953082953),(2208,1108012517094187174),(2210,1724948482848677938),(2211,8486322024707429556361),(2212,981897982156013608),(2214,9408979010358152175778),(2220,7231862353554427674757),(2221,1711436585125814325),(2222,14020912673427993042980),(2223,3568538476257635046128936893837132156448686086),(2224,14905446628856040955950),(2226,1540278906215915527),(2227,1482915),(2232,792729751416569992),(2236,102266461036706),(2237,9335043388883439165585),(2238,14315123785353289572356),(2239,1031427681043259561),(2240,136902620463176),(2245,140204712927413),(2247,11363649248705133297709),(2251,9335043388884110295197),(2252,122055858176063),(2253,8523287577046359048361),(2255,106115489931426),(2256,123708548235399),(2257,122060555919507),(2259,1648378493358686271),(2261,123709958095055),(2262,67102135280663800927461526),(2263,106114214805661),(2264,31435539689719520391888904),(2269,1117023562760503398),(2270,135252212621474),(2271,1117016417478754461),(2274,140202833838296),(2275,74961592098329422049026198),(2277,1148554259522584733),(2278,1108012517094113391),(2279,194070580994121),(2280,255044968012293734397450125334),(2282,136901278040116),(2283,631425893818114609917518667938),(2284,136901278089268),(2289,3837386693624382267465),(2290,120960977182860),(2291,1148555360577765478),(2293,125907840344228),(2297,3984965149814424248393),(2302,1139547060267884750),(2303,38388006850639506874834999),(2304,136353938473092),(2306,188029843783767),(2310,589385676195812714953657517110199597547526),(2313,209463274037270),(2314,4686035998007800332310),(2316,136354542837886),(2318,3579028674007997480992),(2323,382841706145816605),(2324,1035927981732978822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22bc3f6817319d5 0x1f6e2ee8ecf0fbe 0x22bc20480652361 0x1aac14b82650c56) (w 0x197438386950d46 0x24b40c284a70ba6 0x1f6a2e9c67b04b2 0x1a2c2e98ecf19f2)) (q (w 0xf7c496863311a2 0xde44f485bf14be 0x91c0c2887b12c6 0xc841048a07003e) (w 0x242c07c87d316da 0x11fc2ff45d384b2 0x1454224844503ea 0x1fa441f8b3d05e2))) (q (q (w 0xf0440688090f22 0x16642cb90f10fe6 0x1f4c5b682570ba6 0x7c1bc890b13f2) (w 0x1cdc3988209140e 0x3e443d8963092a 0x16fc52f863307be 0x3a44f4892d030a)) (q (w 0xa412388d101c6 0x24b434282591326 0x27a40c285bf14be 0x129c645420984b2) (w 0x240c2ba91fd048f 0x9640c282090783 0x39642e78cec8413 0x300c16f8ce316da)))) (q (q (q (w 0x242c15e87d71132 0x1e44425822e892b 0x43c2117c819102a 0x11b41178a0b0b2e) (w 0xde40e38c7305ee 0x462c503849512c6 0x27cc4688631081e 0x3e43d783c11bce)) (q (w 0x264c4fc802909f6 0x10dc104892d1216 0x6142df8503003e 0x380c71d40f984b2) (w 0x48320c2c3790ce2 0x105c87a4209a2c2 0x13ec5ca891084b3 0x3c7407c8ab52302))) (q (q (w 0x73c3168a5c892b 0x13ec69084db12be 0x136e07c8c4b003e 0x43047998c2b1035) (w 0x1b3c07986a70d52 0x140e4d18585146a 0x43047998c2b106d 0x275c31a8a3501e6)) (q (w 0x20622e7c6a90d4e 0x164c5bf81850412 0x1ec41bc89d513ca 0x18b48f141858562) (w 0x8245ca81848413 0x13ec20787b10e6e 0x3944cd80f903e2 0x136c158802901da))))) (q (q (q (q (w 0x173c3674185803e 0x302c26d8503030a 0x3c7400f80f90052 0x18b44a04185892a) (w 0x1ac49c8b9523b2 0x13ec78e8185128a 0x2b720c2ccad01f2 0x3ea40d68f2b2106)) (q (w 0x3e1c0428c070246 0x1c6a104d1670a9a 0x20945dd8a450c1e 0x2da44618ec302ee) (w 0x7c60586cf134e 0x1ac4a983790b26 0x268c4d49181041a 0xb2427d85130412))) (q (q (w 0x82600f818501f2 0x1aa106c177069d 0x2334465834f8c5a 0x8362c9820d119e) (w 0x2764230834f13a9 0x302c3678b69041a 0x318c4888c630592 0x7c07c8185156a)) (q (w 0x17d20c2ccad0412 0x203c5728dcb1c66 0x1c92104c90b1716 0x82433f83a30f06) (w 0xa407588d101f2 0x144c72e4209830a 0x281c2c987f909f6 0x7c27d85130412)))) (q (q (q (w 0x25244d689dd01f2 0x7c43714209830a 0x3e41048185135a 0x45e40ea8218841b) (w 0xd3e6b4834d16da 0x13f439d83e50799 0x39945438a4501ee 0x5dc41388251776)) (q (w 0x234407480e31d86 0xd3c4b183790eca 0x8345038593010a 0x264c0148c0713d2) (w 0x277407c801f1216 0x7e1048185135a 0x10dc2a78bdf1579 0x61407c84fb0a26))) (q (q (w 0x8b48cd401f803e 0x27cc7c0865f232e 0x3ccc4f484310c5a 0x15e4485838b159a) (w 0xf42898187135a 0x7c07588d113f2 0x25240c2802901f2 0x22c1874029830a)) (q (w 0x61401480f9003e 0x113c2448402803f 0x1a9435982fc8053 0x17a47c98e90807b) (w 0x244c33b8cd08117 0x40b2071c18b031e 0x32ca07cc21f0646 0x44c44074185852e)))))) (q (q (q (q (q (w 0x30aa104c57f030f 0x15ec8a4420d89e2 0x1ba4614421f8ad2 0xd3e2bf8ee2861f) (w 0xe2e373891d147d 0x6360c6818b05fd 0x5c208ac6c9022a 0x113e2d583cd8162)) (q (w 0x32a230ca4f02d1 0x12560588171095a 0x136e2b4857b10f9 0x35ea133c2670461) (w 0x57c8b08133013a 0x140e00c873702ba 0x1e6a2bcc6bb1f1d 0x1e6a2e7c325066a))) (q (q (w 0x1012194c3290676 0xe5413f433b8912 0x174e1a48cae84ff 0x19aa2fad0710c49) (w 0x1aac35786d71bba 0x1b5c50d8a451b42 0x18d614482068c1f 0x11e4008801507a1)) (q (w 0x143a335c3ff07f2 0x2c6fa801507aa 0x203a342c4790022 0x20ba345c18b03c6) (w 0x5fa060c0c10eaa 0x81a0bfc1990326 0x64c0ff46e393e2 0x1d96277866a8e63)))) (q (q (q (w 0x5fe4cd82b102fd 0x1b8a3c1c7bf15c9 0x3c2371c7d10f16 0x1cae4cd872b0eb2) (w 0x7045c4401b8036 0x2ac062475986fe 0x1f4e03e8be48f5f 0x14223edc0f71a91)) (q (w 0x5423c83d507a2 0x3f6c26f80110016 0x14fc2b885e111b6 0x66463590788a13) (w 0x1f7e56a88728bc3 0x21b23fccc1510e5 0x197c7c54385870a 0x1bae385870f0dd6))) (q (q (w 0xca407080e70e6d 0xcc4507870a8653 0x39c0a1470b8642 0xe2413f8d408e1f) (w 0x333213fc90b0d82 0xe2671386e71c66 0x5c23fdc0851651 0x1a0405b8695095a)) (q (w 0x27a2402c4db0e0a 0x242c13d902f08ee 0x12b409f816e903f 0x201405b869501fa) (w 0x20162b484db0e0a 0x19ec34b8a311bc5 0x22e32b808a90a3 0x5a2436c4cb0b89))))) (q (q (q (q (w 0xbcc079850b20a6 0x21b243dc279037e 0x21ec05788af02ea 0x1e943d68a1f1056) (w 0x26b404589e920f2 0x258c158880510a2 0x2954787892d190a 0x34244688caf0cf6)) (q (w 0xc841ad83590692 0x281c2c9890b0592 0x20162bf86ea8117 0x12b42558a8120d5) (w 0x1c2434a86a30d56 0xf1452a83910cbe 0x1712428c679190a 0x42b2180c2070602))) (q (q (w 0x2d240b8486d898a 0x21ee057849502d2 0xd2452a8caf078d 0x282a1a4c90b06b2) (w 0x71c1e28371045e 0x164c2078631103e 0x664319830086b3 0x27a40ba84cb00ca)) (q (w 0x9ec155902f115e 0x136c1ac89f310a2 0xd2440286eb11a2 0x296c642892d12c6) (w 0x164c485801f1562 0xe6c7774349940e 0x453476384db0462 0x242c7138daf1c66)))) (q (q (q (w 0xe6e121869486b3 0x3ef21e2cec91071 0xbee17d82fd037e 0xac48218ca120f1) (w 0x33dc6208c1e903f 0x167e2cf8ccc911b 0x3b1a461c1c719ed 0x14fc1e048cb8b76)) (q (w 0x20161ad88048783 0x2c2428e8c3719ed 0x3bba467c40f1436 0x10ac31548e5872a) (w 0x253a315c68703ca 0x11e41ea46879ece 0x3bbc46588b691d3 0x24462628794916f))) (q (q (w 0x246e11282970055 0x173248ec5cf2075 0x9f41dc4939898a 0x24744a1c3771283) (w 0x18d60328634923b 0x17fc2268d65040d 0x448c39b819b00c6 0x39c2103c7a107ba)) (q (w 0x4194285811f09e2 0x22d438345ff8a86 0x257e058802a928b 0x144408180fd07a1) (w 0x17fe83285430bfe 0x17fa03ac54300e9 0xdec4a045ff8afe 0x324127802a9283))))))) (q (q (q (q (q (q (w 0x261614b82308057 0x26262a1808308b9 0x1f7c2f086ad1b31 0x18460045e19076) (w 0x1b408e47df8336 0x286c47185ca9353 0x246e057891a91c7 0x26ae19a82830775)) (q (w 0x21ea4f2d1a70e29 0x1dc40d49f1852e 0x62c3fd88ec941f 0x284e011872a8ff7) (w 0x441a46bc08111ad 0x43840ce869f1afe 0x145c5c08043231e 0x430a518c6df0a32))) (q (q (w 0x2e344f74a3f81ea 0x98471f4a478c76 0x291c5c68cf70f2a 0x293e1ba81c2948f) (w 0x358a52ec4ef17f1 0x29a66c2844508fe 0x1e5c39b8a3f1c79 0x2a535c3731002)) (q (w 0x187226ec4d109ba 0x18765848ead05da 0x3fda53fca7f0c35 0xacc07c4aa598f2) (w 0x188c02b843081f3 0x34439542b38c42 0x2b1e30082e2957b 0x27a44f990431291)))) (q (q (q (w 0x2b567f4892c959b 0x2b32579cfe91359 0xca2566cad51fd2 0x2e84823907904b6) (w 0x1e2c3a4805f102e 0x213c44688d10f22 0x230c0e382b1069e 0x27cc4a4897b0c5e)) (q (w 0x2bcc7f489e9125a 0x2b3431c86491336 0x411c1949078869f 0x25ec74589628653) (w 0x2ec21a7c34f1fd2 0x207a566c33102ee 0x213c50387490dce 0x27cc4a488c309fe))) (q (q (w 0x27744d689e9125a 0x226a57ac34f1fd2 0x103c1e2489b9c4e 0xdd41bd88c0878b) (w 0xcc40bb8baf1822 0x19244a2857f11a2 0x17f443783d907ba 0x237c44d8a07078a)) (q (w 0x6642f289630de6 0x230649689f30c5e 0x237e0bb840f1775 0x26b44f488c11291) (w 0x237c45e48c193ba 0xf6432489450afe 0x6641e285fd10de 0x256c4b386310bca))))) (q (q (q (q (w 0x2574499891712a6 0x23047b38feb12b2 0x2c321a7c34f15ea 0x2dec55443c5a28a) (w 0x1e943d58a45107e 0x23062bf8a3c90df 0x33121a7c509069d 0xdc459f48df9216)) (q (w 0x3f12467c2fb119e 0x136c3828c110d02 0x5dc46786a70a1e 0xb7c1908ad911a2) (w 0xb846cd8231057a 0x1c0028c0306ca 0x3c6c4b18f91057a 0x25ec1ac8a070b26))) (q (q (w 0x277448589e911be 0x3fa41a78ad5081e 0xd3c7f489f2869f 0x14f41e0834f95e6) (w 0x194180434f869e 0xaac45784cb02ea 0x234426d885104f6 0x22c2c988050dd6)) (q (w 0x242c13f8349140e 0x24b44a481990c66 0x1a1431589948117 0x203c5728c210a06) (w 0x1aac37488d10afe 0xc8438583310d46 0x9fe48589f91326 0x2344554857f0bc5)))) (q (q (q (w 0x21bc0bb8a450c92 0x9fc1698bb10f4a 0xde451a80f701ea 0x9fe2c989e90562) (w 0x20bc41387490bc1 0x164c31985c70603 0x28c46c843498662 0x21cc50d8a4507ba)) (q (w 0x209c41287491076 0x127413e8283105e 0xd2426d8c110b8e 0x18cc4fc89930662) (w 0x183c38543498b26 0x22ba180c8250602 0xc042e584cb030a 0x15fc345880f0cf6))) (q (q (w 0x242c306834911a2 0x66413f89630b26 0x26b44f486331292 0x234410488ae830b) (w 0x258c0c2817702f2 0x25ec1c48a0704fe 0x26b4319890b0116 0x27a44a48199069e)) (q (w 0x110c554408b925a 0x20943e88a45076a 0x5dc7268379105e 0x2c3410341858b26) (w 0x29143f380f5123a 0x28cc3e8878b1076 0x20bc41388251052 0x61426d85c7093a)))))) (q (q (q (q (q (w 0x27e44c986f306f2 0x2b6446881770c66 0x242c8de41858b26 0x281c0c289630d92) (w 0x27a446f897b06b2 0x26b41a7808b125a 0x104487a408b93ba 0xd3c7f6808a830b)) (q (w 0xeec54b90788117 0xd3a103c1770662 0x22c1e0808b0af2 0x1b841be87188117) (w 0x32441ee8a688413 0x103c104871b18e6 0x13ac41c87e30c5a 0xf741f1907684ff))) (q (q (w 0x21245c6866f14d2 0x20e48c7827f1126 0xf1427587a50fc6 0xac42c98379146a) (w 0x9fe31685e5081e 0x122c2ea855b0b05 0xc06066815f02b2 0x391a1a4ce4309b9)) (q (w 0x6646b6883f110e 0x48a1a7c63f0c72 0x3d8c292435980fe 0xf1633c8d0c8713) (w 0xf421eec1191979 0x198c43f43e39c2e 0x137619f8bb68887 0xb4a281c1c12155)))) (q (q (q (w 0xac43c8874902fe 0xc6415182308a7b 0x113c058816b1f96 0x172a227c4d518ee) (w 0x16dc219455b82f2 0x11c05c45798a4e 0x46c0b681690972 0x188402b81e8808f)) (q (w 0x1aa465d45838c46 0x1ea437e45e18d46 0x178e19f80eb05aa 0x2baa307c345195d) (w 0x176a1f0c19707c2 0x9d41d2462b8aca 0x24ec00f893c874b 0x198e1ef8d848c7f))) (q (q (w 0x23c2340c4b30d29 0x321459288f5003e 0x10ca1e0ce550782 0x492342c4ab0022) (w 0x440058087020e 0x32942b285750a6e 0x38341a0468b8a6e 0x176c2ce88db209a)) (q (w 0x1a2e34583418a6e 0x4423c810720ad 0x14dc26b85d109c2 0x328a26bc5650aea) (w 0x135c34544e18a6e 0x41321a0c4e10682 0x3ae226bc57509be 0x20743d980eb15c2))))) (q (q (q (q (w 0x218c68082b105e2 0x40441a83d5002e 0xf040908e7b01e6 0x2cac1158f370a6e) (w 0xf1c1b883c90642 0x14dc75d8341051a 0x167431540178682 0x11e46848ab88457)) (q (w 0xd04115801709ae 0x5e29b8ca50a6e 0x5e00b85a71d6d 0x3e221a0c56b14b9) (w 0x21a21e0c683084e 0x11e6041807f01fa 0x11e445180fd141d 0x11e609381211cf6))) (q (q (w 0x448226bc38d1535 0x1c4a270d0ff00ae 0x4e41b545d1867a 0x55418a836a8c57) (w 0x1ba6140879e8d17 0x1bae1e983d50a41 0x1bf64ab801f12a9 0x472385c32105bd)) (q (w 0x12248134713810e 0x63c313479f88ce 0x23d436384210316 0x114c4e683e2900b) (w 0x108436388ef0a72 0x114e77c8fc887c7 0x203e40b8dfb1185 0x9fc27583331f75)))) (q (q (q (w 0x208c47c827b0b26 0xde440788d9195a 0x63213fc90511ce 0x4c41a86bf1016) (w 0x23b20c6c00f0012 0x244c0c6827f1e3a 0x218c70688f51042 0x4c004800f22ce)) (q (w 0x73c4fd87c484ff 0x30f440d88f10c5a 0x2400789051e3a 0x208413f86b90026) (w 0x240078e0d11ea 0x29f4485427f8026 0x19e4218854d1202 0x240435d86270c46))) (q (q (w 0x38340c7818b04fe 0x10c213fc00f1216 0x31ec31186791f0e 0x63c0c5800f0d76) (w 0x30fc61e84028c4f 0x181c30284910012 0x457a3e2c18f0312 0x204c6978817039a)) (q (w 0x222c3e887910e92 0xde436c82b10df2 0x1f1435c8913031a 0x243c1998627106e) (w 0x23f430286490cae 0x239c0c7818904fe 0x218c70688f51042 0x24007890b22ce)))))))) (q (q (q (q (q (q (q (w 0x14dc2ef418d8026 0x4342bc879884ff 0x15e629884ed0d96 0xac407280ed0005) (w 0x1f1607290ca8c4f 0x5aa411c4c51589 0x21462918e4f096a 0x4c4198e0d1215)) (q (w 0x2d32431c009001e 0x242a0c7c18f0312 0x2ad441848699fd2 0x153440d907f10df) (w 0x4c65688f90daa 0x7c487800f0012 0x242c431886911e2 0x21a6255843290c7))) (q (q (w 0x20d41c6880b05f1 0x3c004801310c6 0x9fa007c18d0316 0x83c3d5427f8b4a) (w 0x1442107c2b10f4a 0x122c2ed480b8ae6 0x221e2b185da90c7 0x228e0c48e0f0319)) (q (w 0xb32467c5731d55 0x41c58348db8232 0x16e429548df8a6e 0x23c604b815891cf) (w 0x41443048249191d 0x24062a2850c91fb 0x2a02405c53f1015 0x1a6c8f949058b56)))) (q (q (q (w 0x20ca4a2c6f71227 0x1bfa507c0ff0212 0x4572518c7c91442 0x1a744034a339442) (w 0x41e23a2c74505b2 0x201e5708a211846 0x28ca52ec17918a9 0x3fa44e14a3395c2)) (q (w 0x109c1e24a69940e 0x90412688f294fb 0x71c60c4241844a 0x23ce6908966849b) (w 0x2972540c3331761 0x303a54bc4cb185e 0x200254dc1c7081e 0x3fa45034ab9850e))) (q (q (w 0x164426087a695cb 0xf1c1248a5495eb 0x19aa582ccb1054a 0x3de429385570962) (w 0x148a583c6c709da 0x2a25bc4b3096e 0x3c62591c57d0ad6 0x17a44504b258ade)) (q (w 0x2ca61958502964f 0x57a59fc13102b5 0xfaa5a4c15b1876 0x5cc1dd43eb88fa) (w 0x16747ac4b4d8672 0x2e1e2b5850a96f7 0x179442181c71615 0x83c83c48438c5e))))) (q (q (q (q (w 0x3a0c4134b0b8562 0x2e5e19c8c1c971b 0x49c285802f1321 0xbe2b9880b1cf6) (w 0x149a330c6611c6d 0x164c6f849918202 0x2ea61fc8f10973f 0x148a5d8c66d1dd9)) (q (w 0x28c45a64bcf8956 0x134c22a831c97a3 0x9d4118445580fe 0x134e415884084eb) (w 0x252c2898fe90c7d 0x2f5e2718e288c7f 0x3de408b81110dd5 0x1e444248bec822f))) (q (q (w 0x18fc29d893c8dd7 0x18fc49e86bd0da2 0x1a5c12882748c7f 0xf7213ac3130d32) (w 0x6447e443dd8d96 0x2f662c98c808da3 0x170a5edcab51291 0x37418d4b7396e6)) (q (w 0xc6e15b850281bb 0x1fc25efc5b915a1 0x1bac44943938726 0x2522375c717112e) (w 0x4641c44be58daa 0x383449e4389871a 0x2fa633d8bd2927b 0x2fae4a4854517c9)))) (q (q (q (w 0x2f1c5338295068d 0x18fc83f893c97db 0x24ec4a48bdb129a 0x3484499493b97d6) (w 0x2f9455989491276 0x40ba499c94923aa 0x37a49dc2951a12 0x36435b493d858e)) (q (w 0x142c2868559160e 0x3662f486c709da 0x3a6a286c6c714f9 0x253633585598cb2) (w 0x10ca06cc00701b1 0x14aa53ece431e26 0x399a559c1190d96 0x13842184b078d96))) (q (q (w 0x28bc50c4bdba1fe 0x1f5250cc4af0956 0x1fc7384a2f804a 0x2fae04f849a97cb) (w 0x16d45b1c6c316c5 0xf6c27e4bf98cfa 0x27964f2871897fb 0x106a600c06d0f5d)) (q (w 0xfe222844d007e 0x11362ca84c10b85 0x3b7a602cae909f9 0x44c17f442d885a) (w 0x3492603c6cb058a 0x9843cd4c098272 0x2fde2b58bf6981b 0x1eba60ac56b23c9)))))) (q (q (q (q (q (w 0x1b0c5ef47af89c6 0x1b9c8eb872297bf 0x308e1bc8f089833 0x142a26ec6d909b9) (w 0x28845f74c299f6e 0x124c2014bef9076 0x164c4714c2f8066 0xc4c121826691c7)) (q (w 0x99e0df91cc8487 0x291a61bcc4f02d1 0x5dc7df4a478c1a 0x19062c986409877) (w 0x30fe5ac861516fd 0x34418382eb0575 0x1fdc37d82cf0046 0x185c28c84170a02))) (q (q (w 0x164c36c899b14b6 0x2d644488a21150e 0x31064498c3f1092 0xaea308c61116fd) (w 0x34418382eb0596 0x14043fb86fb07ce 0x310428c84170bfa 0x30fc3088a5b0c2e)) (q (w 0x2a1c2c986d91336 0x2d644488a211076 0xaee2f288931092 0xb2c1f3814501dd) (w 0x1fdc27e86fb01a2 0x171c28c84170a02 0x28845438a5b0c36 0x224c4248b591122)))) (q (q (q (w 0x5162f288951056 0xaec0a28ded14b5 0x288454385930db2 0x3c1a0a2c6411122) (w 0x215432842bb8102 0x12c470442cb8e6a 0x13dc59a42eb8862 0x13de27b8b4e860f)) (q (w 0x17f615e831305bd 0x36e2fe80db19cd 0x36c35b83171ad1 0x36e15e85e90d92) (w 0x17a40f18e870461 0xb8a0f1c0db0026 0x35c0da860504a2 0x1b2400980db03c6))) (q (q (w 0x228206bc2bd0bd2 0x17a436481e7191a 0x34844ca40db857a 0x35e3eb80d701b6) (w 0x36e0db83fd0c11 0x78e0da835f05c5 0xb8e490801f1245 0x25245028c4911a1)) (q (w 0x7c4e74317937e 0xb0c44745fd937e 0x18461448b4c8c13 0x116230bc54306b1) (w 0x2b12320c3d307a2 0xed437f825b08fe 0x19466b88d750776 0x11ae233846b0b79))))) (q (q (q (q (w 0x195c74d8fef1fa1 0x1fde08189a88d6f 0xcdc1d982390df1 0x28541318e208473) (w 0x158c2b7887c8df3 0xde419c908a9093 0x228662b82f4911f 0xf724a4c10d141d)) (q (w 0xb1c60443dd8b4e 0x135e08c84d69353 0x28624c8c4f51321 0x14fc08f4a0f8b6a) (w 0x2cd62778bf69433 0x2c12228c58108a1 0x1b1c08b41898312 0x9d61218274822f))) (q (q (w 0x1912165c6390595 0xac412f46458c76 0x1e7e248879e84bf 0x2bd20c5c18b07c5) (w 0x16ac22743e38816 0x88611086e8889f 0xf82374c33917a1 0x5e454b43e181da)) (q (w 0x8861109020952f 0x1942313c99b0c4d 0x19247a846519a9e 0x28841ec915b1466) (w 0x353c5174af58666 0x1562517c4fd0a02 0x15242ec4b0587de 0x188c1328582969f)))) (q (q (q (w 0x1bb42cf45838d26 0x1b1457e8d168b3f 0x28be5ee8a2e97a3 0x1aac5df82650c45) (w 0x135425e4bf78d82 0x30261128cda897b 0x80261fc6db0df5 0xfdc3034c419ade)) (q (w 0x158c2b78fe6988b 0x6bc01485829897 0x17a43638621036e 0x328a014ce9b1d22) (w 0x4822c1c5a710c6 0x2632626c1070a6e 0xfac2244c518b46 0x16cc06943eb8896))) (q (q (w 0x221e2d0888698ab 0x282262bc63320e5 0x2c7c6494c6b9632 0x279e4f38aea963f) (w 0x158609a85670ac1 0x7ce3c887d103e5 0x159e35486af0e3d 0x27fa575c2c518d1)) (q (w 0x32b450249ff838e 0x1f5623e87d498d3 0x26ba639cc0b1409 0x18c44fa4c799e3a) (w 0x281478e89af1816 0x15346354c7b925e 0x2a6c5e089af0b26 0x71c5028c6913be))))))) (q (q (q (q (q (q (w 0x29ae71d8a6a9783 0x602635cc791409 0x205c55a8a0906fa 0x6640c982b113fa) (w 0x282a0c0c997032e 0x2e745fe8c79a0be 0x6043d987b9150e 0x2f0407a8a3f18d6)) (q (w 0xac43d8899713fa 0x28140cb8c6913be 0x4720c0c94b125e 0x16c5e08c6b81e6) (w 0x31ec3db878d0406 0x252c158892f038e 0xcbc4004bc18302 0x27f41908a6712fa))) (q (q (w 0x1e3447b4c7d921e 0x1cdc63e8b770f56 0x3cc0a9899701da 0x31ec5e0881705e6) (w 0xac43d8892f038e 0x54a3d5c1811296 0x252c0c087ab01ca 0x60663989f482a7)) (q (w 0x3dc644415382a6 0x3f5c50247ab882e 0x3c6c636494b81e6 0x103c5028c6913be) (w 0x112c63a9024932f 0x265c4be811d00b6 0x26bc20784eb0fc6 0x277c48780f31296)))) (q (q (q (w 0x24bc0c08c7b18d2 0x1d0c4d7415382a6 0x3c740c08153125e 0x2ad45024153940a) (w 0x277c0a985931412 0x34844b2415398d2 0x1c8a0a9ca0502a6 0x30a0c0c6ed0b66)) (q (w 0x13c15180970096 0xbfc746839703da 0x1afc35985e9007a 0x366c56f879e9297) (w 0x181467691a3019a 0x123c23584890dca 0x3b8461784030922 0x11ae74c86bf1296))) (q (q (w 0x2812244c54d20d9 0x102c1e544919a42 0x2dfc8b28a0b12c2 0x20945438a1b09fa) (w 0x9d425f85c5104e 0x25f41538b210792 0x26bc48789fd039e 0x164c50281531e3a)) (q (w 0x17121e5cc6913be 0x286c4138b7f087e 0x1b962c98803150e 0x10ec2208a8d16fd) (w 0xf2c2c986e509fa 0x26bc24889650562 0x31a44ef8a051e3a 0x86a1e5ca0518da))))) (q (q (q (q (w 0x22c404082a50312 0xf2c0bb817512fa 0x62663489df02a6 0x259486080f31469) (w 0x8a40ef81dd105a 0x277c0bc88b102a6 0x2592114c3cb18d2 0x1e443fe8ba31026)) (q (w 0x27ac40c81b10356 0x8a44fa862d1416 0x314c4d7890f0b26 0x27f40a981cf140a) (w 0x31b40df8c6913be 0x20415d82a90436 0x28140a981791162 0x73e1e58c6913be))) (q (q (w 0x243c0e791af12f9 0x6260c488d302a6 0x26bc631862d13d5 0x1b3c35d89f51e3a) (w 0x6240358a050c7e 0x2942035c9fd02a6 0x1ad464d41538236 0x158c76541899a1e)) (q (w 0x3fa450241cf89de 0xa963e88f088453 0x3d5a15dc68d1b29 0x33a21e5c10b0a72) (w 0x110629b810109ea 0x1ac4e88e0d1409 0x274a114c2291382 0x18cc56b4491956a)))) (q (q (q (w 0x2bc426583df00ca 0xeea31fc179138e 0xa0c19b864d1462 0x1aee2728b1a8d1b) (w 0x94e12984990a65 0x364a24cc5930df1 0x192c7024533872a 0xc9c15b8e108dcb)) (q (w 0x20b61fd85108ffb 0x2ef2458c2a31309 0x1f4461144b38966 0xa9441748d3912e) (w 0x1f3c41588e2854b 0xce490e48e38f8e 0x234c78f490f82ee 0x252e1bc8f5491a7))) (q (q (w 0x24e24c2ca871809 0x2fd24cbcd73104e 0x2a3a206c4c1081a 0x2cbc6c249af8b1a) (w 0x220604b888093d7 0x27f621385a31f69 0x187e295861f0e51 0x42fa504c4c10b95)) (q (w 0x19442e64a318996 0x11fc37b4a8d8672 0xddc39a4ad78b86 0x2cbe4728bda95bf) (w 0x5dc726858d1519 0x2a360bb8a8c9747 0xf1a5dec4b52125 0x3312307c3c30c1e)))))) (q (q (q (q (q (w 0x23d48cf4bc191ea 0x318c7b68bd297eb 0x2fc41a889cf054e 0x2fd65e088f517ea) (w 0x25263eb89491421 0x3102629c6d916a5 0x31060e087910f16 0x3ae2634c5a91915)) (q (w 0x33244994c6d81d6 0x31d62d491aa98e7 0x24ca63dc0eb1e51 0x2a6416a4bf197e2) (w 0x2a6607582b10662 0x3a1a1aac3551265 0xdf41884c7d8bd2 0x2942188c6e1056e))) (q (q (w 0xddc8624c7f8d4e 0x1dec3ae80f11a5e 0x68e01181a30efa 0x19123aec56b188d) (w 0x7cc5bb477b84c2 0xe441a341f38e92 0x311e2da8d3a8723 0x10b2416c56f1059)) (q (w 0x1bbc499442d8216 0x320608d81888ddf 0x161218dc2b90635 0xf1c3078295068e) (w 0x28522c2c8ed14ce 0x16142804c89828a 0x221425f8a9f04ea 0x299c19086fb16e6)))) (q (q (q (w 0x1ae467885930db2 0x1ac2a688ed0d9e 0x296452f8af1003e 0x1ac4e042758daa) (w 0x83c823458593a2 0x1ea47d748ed8562 0x11fc32947a98ba2 0x1a8223fca890e96)) (q (w 0x41e41c086f51882 0x410c82d864d041e 0xac40cc85e50c5e 0x98c021901e8703) (w 0x3b45c7833d0656 0x2e7c7cd8e6501ca 0x164c8188bbb0db2 0x15862d0856084c7))) (q (q (w 0x3d621f4c48307d1 0x2cc2350c6c30b5e 0x15bc55b46f5867e 0x4047fa456f8a92) (w 0x5b425c816894b3 0x198615086608973 0xfc42a4807f1925 0x12c02482f887e3)) (q (w 0x4146da81148093 0x37bc4994115871a 0x7840568278956f 0x32bc1a38cc0815b) (w 0x94408741e1852a 0x5c2087ca170c0a 0x13dc00a405580aa 0x171c519882684f3))))) (q (q (q (q (w 0xff61fe800a89ef 0x231a598c3370f39 0x13725ddc8c5003e 0x20c2444c8d82ea) (w 0xb6c68187ac8913 0x323e0cc833f01d6 0x189258fc4e5163d 0x2c8a649c679084e)) (q (w 0x293476686b11b3e 0x10e02187569647 0x235264acaf11581 0x1b41ea4c979892) (w 0x1e8264ec11f090a 0x1a6c37d4ca188f6 0x32ce4008e109963 0x1ff265ac3331d71))) (q (q (w 0x104428e47fd86e6 0x8c39b4cbb81ee 0xb548c7880101ee 0x2e24179900705a6) (w 0xac44cd87910e92 0x189e0208626997b 0x2a1c51a8c830a01 0x3c7c2f388910666)) (q (w 0x189c0964c839336 0x11a45d3888b0f22 0xbba660c33306f2 0x189e15882f10c4e) (w 0xc6c17a4cc98f22 0x23aa18dc99b05e2 0xca2475c33303e6 0x1e443a48c410fb6)))) (q (q (q (w 0xca60cc82b11336 0x2ca64cd833d1651 0x44e43f24ccb85a6 0x41c6a94cd18e82) (w 0x3940768b2899a7 0x2e1e2778b869653 0x24ca475c37911d5 0xe8c0b742df85be)) (q (w 0x2fcc478416f815e 0x23c6098816f126a 0x5bc0ac80971269 0x23a600588e899ab) (w 0x231a563c6b5158d 0x405a66bc96f0672 0x22c46d84cdb87b6 0x23a600888e899bf))) (q (q (w 0x3a8a670c7d12161 0x171a671c58b06e2 0xb1c13c4ce79b92 0x1d2466582f284f3) (w 0x25aa163c2b10f22 0x1924495496b84ea 0x24ae1998a6f1502 0x1492537c573154d)) (q (w 0x2eca088c4f50222 0x2b7a665c2b106f2 0x41474c4adf86e6 0x10d61fa843499d3) (w 0x3902675c57f1d99 0x22ec4994ced9162 0xd4e1a989329177 0x1a944a382410c09))))))))) (q (q (q (q (q (q (q (q (w 0x248a4a3cc0b0d9e 0x1b3c48b86bd20fe 0x2ad449882751a42 0x22c70689228d7b) (w 0x9d42f6892f086e 0x245c70682e2922f 0x87c5ca42e3925e 0x24ec34c8691095e)) (q (w 0xb8c4938a530cae 0x9d421b88d9125e 0x87c35e8924843f 0x87c7f48920843f) (w 0x3af4499421f995a 0x12be083812085c7 0xf3235eccaf19b1 0x14e466948d98b76))) (q (q (w 0x174c1e14917883a 0x138c06645d3878e 0x194661f8650924f 0x1c8258ac4df1629) (w 0x2822677c67f1e7a 0x2bd45c94cf98b22 0xeac55a893095eb 0x24646058929081e)) (q (w 0x3a4c3694929843e 0x87c48c8e77123e 0x87e7068923125e 0x32da48cc7b10f89) (w 0x248c497821f1252 0xccc5f0421f9c1a 0x11c42d78a7c923f 0xb06160893288e3)))) (q (q (q (w 0x24a628586a70da5 0x288a497c6db176d 0x3bba498c64b0992 0x14fc4164a7d86e2) (w 0x2f861d08180905b 0x1402507ca0f04fd 0x1dbc0a74cb7901a 0xd744994cb7996e)) (q (w 0x69e0d3893286bb 0x24ca16ec2dd1265 0x6cc49942e185c2 0x284650889328367) (w 0x24ca1a2c3451265 0xb94499435186a2 0x6b60d6893285cb 0xdb215ec2bd1265))) (q (q (w 0xafc499436d8592 0xd2e1a58932857f 0x24ca1a6c34d1265 0x6d449941af835e) (w 0x6de0db8932836b 0x6f20dcc2c90371 0xb241b441bd8592 0xd9e164836686d3)) (q (w 0x24ca1b0c3611265 0x2f8c499435f86be 0x2946528893297c7 0x24ca5f9cbf31265) (w 0x321c4994b7d96fa 0x32fe65f8932990f 0x24ca5bccb791265 0x31644994c039806))))) (q (q (q (q (w 0x2db65b6893298b3 0x24ca64dcc9b1265 0x333c4994cdd99ba 0x33fe1648d0a999f) (w 0x24ca683cd291265 0x38b44994d099b5e 0x2c7658e89329a17 0x24ca557caaf1265)) (q (w 0x349c4994d0d9daa 0x34567a389329a1f 0x24ca39ec73d1265 0x24dc4994d1d9f42) (w 0x349e7bb8932926f 0x24ca694cfdf1265 0x3e44499405380a6 0x1f5e3eb89329a5f))) (q (q (w 0x24ca57ccaf91265 0x3f944994d33a29a 0x24d649a89329a6f 0x24ca5a2cb451265) (w 0x45fc4994ac99592 0x166e2cd89329a77 0x24ca57dcafb1265 0x3ba44994d499fba)) (q (w 0x318e63189329a97 0x24ca56ccad91265 0x2e144994b6996d2 0xec61d88932970b) (w 0x101a1b2c3651265 0x3ac449944078592 0x1c2e38589329a9f 0x24ca5a4c2c91691)))) (q (q (q (w 0x39fc49948a39146 0x35e06b89329aa7 0x24ca18bc2c9062d 0x3a1c49940db81b6) (w 0x78e0f189329acb 0x11aa014c0291265 0x3f4c499446b8592 0x54e0a989329acf)) (q (w 0x24ca0c4c1891265 0x331449949499292 0x183e3078932998b 0x24ca5e0cbc11265) (w 0x25e44994bf597ea 0x31fe63f893292f3 0x24ca640cc811265 0x23c44994c7d98fa))) (q (q (w 0x335666a893291e3 0x251a499cac71265 0x302c4dc42c98592 0x14dc2384947937e) (w 0x31162f48c44958f 0xb725a6c7c91699 0x34f26b4c2bf0696 0x36c43894d6b9612)) (q (w 0x29c1b5887d052a 0xc54098813b0462 0x265448590eb0e7a 0xbe29f802e814f) (w 0x191a389c3271661 0x5bc5f946478b72 0x3c8c1dc4b3199aa 0x13e439b4cd5817e)))))) (q (q (q (q (q (w 0x122c43e44f98a06 0x14bc69f45578aae 0x32b44df452f89da 0xbbc34f8d3c9a7f) (w 0x16bc38f42ef9612 0x270a38fc6c30dda 0x1aa6b6c9bf156a 0x43463f406b803e)) (q (w 0x451c1094b07960e 0x218c13f4d6f8436 0x1f0442e427f8b4a 0x42ba1a1c6550686) (w 0x1d2407c920d065e 0xac41988e1081f3 0x11a60e384688f83 0x11ac41e88ff138d))) (q (q (w 0x2a5c37d88a7110a 0x4142a6904f118e 0x1b3464a901b1f6e 0x1b64199871111ea) (w 0x11a44ab86bf0b7e 0x273a234c9cf1246 0x11a623489c91816 0x11ae2e98f0d14cd)) (q (w 0x273a431c3df191d 0x212c85e4c8f995a 0x247a64ac7b70dd6 0x42241db4cc19982) (w 0x229c4bc817919ae 0x25bc13d82a90522 0x25e67f489b2876f 0x2f4a6b8c9cf1982)))) (q (q (q (w 0x19b4040869116d6 0x22447f18717114e 0xf7c5c983b7104e 0x3fa44d98c63138e) (w 0x1b6478e89a11ae2 0x25bc37989cf06f2 0x273a1dbcc8f138a 0x13c46f24b6b956a)) (q (w 0x2b7e56f917c98c7 0xede1db8b6b13a5 0x33246b8c80d1791 0x2b9c7594d7b86f2) (w 0x2b9e1588d7b05aa 0x2c046bdc6270a01 0x198c5c988410f66 0x2b9c19087090c92))) (q (q (w 0x1b3c55f83790d46 0xf7c60589c90c5a 0x13ec5778b95138e 0x1c264e786d515e2) (w 0x173445384bf11ad 0x2abc5b691cf1fc6 0x1c245b488c702ee 0x2bc45778b95138e)) (q (w 0x271447a86cf0daa 0x25bc27d89cf191e 0x273c4bc83b713a2 0x1c2669089ce876f) (w 0x2c821dbc3b712ae 0x154e15387f10aa6 0x1b443f8cf3b1add 0x3ac2838809107e))))) (q (q (q (q (w 0x2fd41538553118e 0x406c57883df0c5a 0x179437983b711ea 0x273c60589c9138e) (w 0x154e36789ce8a0f 0x1b461db88f51561 0x1fc428381ab14a9 0x23d415386d51642)) (q (w 0x154c35f83b71816 0xede36889d1139e 0x23ec4e386570591 0x302c4e48bc1102e) (w 0x141e4e783b71246 0x154e5ca8fb70da9 0x406a368c3331659 0x1a4231fc9cf0c7e))) (q (q (w 0x2eca3f8cc170486 0x2e3407585c719c6 0x19fc5c588c702ee 0xc8458c901b0fe2) (w 0x1b9c47a8cc30cae 0x271c107881e8fe3 0x274c55f86e70fe2 0x27144e78c0b1392)) (q (w 0xac41db8923191e 0x370a107c70912ae 0x15b40ab827b1b62 0x1c0c46383b3056a) (w 0x2bbc1388ba50642 0x101c3668c3d2036 0x229c12f89c714a6 0x1e3442587c71846)))) (q (q (q (w 0x1ecc3db8a1f150e 0x71c10783791026 0x302c4e4870912ae 0x248c64789c5139e) (w 0x11a4248420f876e 0x323c4e2820f13a2 0x354a107c9cf076e 0xedc36986a91936)) (q (w 0x83c4e88f1d0aa6 0x44e43e44271939e 0xc8415ac3791eaa 0x2da45578957118e) (w 0x273c7f489b30d7e 0x323c4e289c7041e 0x11a60c882e0880f 0x31dc3938b6d17c5))) (q (q (w 0x209c2e684bf019a 0xad44ab81532272 0x5dc31f88a71162 0x248c7f489b311ea) (w 0x27141db8365138e 0x154c4e98407191e 0x273c1078f1d1342 0xabc3d98b3c82a7)) (q (w 0x255c16f81c72272 0x248c1078af906c2 0x273c60589c9076e 0x244c38b42b5938e) (w 0x1e846488d632166 0x209c44889391a62 0x103419a83251726 0xad4463817702a6))))))) (q (q (q (q (q (q (w 0x261c4e589d304e2 0x248c3188c8f138a 0x271c1ef8c0b1392 0xedc7f489b30aa6) (w 0x273c4e88f1d1342 0x1b9c7158ab682a7 0x27441b281530d72 0x54e4e7820f11ea)) (q (w 0x32040438cdf1b85 0x39ec1a5857d02ae 0x2e1c4948121024e 0x23d44d9901b05c6) (w 0x2b120abc9cf076e 0x80415b828317fa 0xde459d8b0d2132 0x1e2c5228a9f038e))) (q (q (w 0x222c43f888512ae 0x2fcc5d382571d1a 0xb8416f81910642 0x18c44c388f51396) (w 0x83c36c83b71246 0x27144e78c0b1392 0xebc1004271991e 0x1e3441581911272)) (q (w 0x1edc3dc82e51922 0xc8419b83270b1e 0x2cec5b286eb167a 0xaf44ab81c706f2) (w 0x274c36c8271055e 0x83c4c3815716d6 0x10dc64789c502a6 0x27241db89230c62)))) (q (q (q (w 0x12420abc9cf1816 0xaf44ab81c71682 0xedc491820f055e 0x335c4e78c0b1392) (w 0x231c0bb8153074e 0x9c664789c502ae 0x34ba15ac4691f91 0x20f415a901b1936)) (q (w 0x271c2f28ba7110a 0xedc4918631041e 0xad64e78c0b1392 0x1afc15a8c591291) (w 0x335c10786f3139e 0x9c40ab8153074e 0x255a107cb6b13a6 0x2dac4e9820f183a))) (q (q (w 0x55c4638cd702ee 0x54c1d38c8f138a 0x4846548a4a82a7 0x54e0a989a115e2) (w 0x299a0abc36105bd 0x83e0a9896f11ea 0x23d430788f514a9 0x54c4b7820f06a2)) (q (w 0x9c64bc89ce841f 0xad60e38c95102d 0x174c4ab83710a0d 0x1c4482789d1190a) (w 0x23d410782710922 0x83e4e7815312de 0x54c4b788f517d9 0x8320a9c20f118e))))) (q (q (q (q (w 0xe5c17c420d8582 0x9c612980cc841f 0x63c5f2854310f1 0x12ac47442e38a52) (w 0xfcc3018459091a 0x2f9427786b10a86 0x3bac1718529031e 0x1a945a3418f8a86)) (q (w 0x27ca19bc5bb05c7 0xd2e0df81c72242 0xd960df81c72375 0xb6a1d7cc3516d9) (w 0x298457081490042 0x87e10f892c8293 0xb7216dc66b0675 0x132c2ad41b5836a))) (q (q (w 0x349c0488db0876f 0x14ac01c8e1c87e7 0x183428984090836 0x35c01444078d8e) (w 0x1b4085811c8837 0xf6c262844488b3 0x42742548da688d3 0x3834496448d9b72)) (q (w 0x12a6827806a8923 0x24b2283c3311995 0x44c2954529995a 0x87a089c6cb09ea) (w 0x87e29489250de6 0x248a294c7c50a01 0x2b54490806b0922 0x320c035421f843e)))) (q (q (q (w 0x128419986508923 0x2a1c5108a2e8943 0x17dc519455380d6 0x2884199915b1726) (w 0x1a6c2fc870c8ab7 0x340c612456d8dae 0x26b474f89ce8ba7 0x21f460591348bef)) (q (w 0x18fe28485fc8bf3 0x167443e4651995a 0x194600b86508b3b 0x13e64cd84f90f35) (w 0x16f44ca84ad0639 0x5a40b881350262 0x204041808a8b7b 0x1c0e83f806a8d9b))) (q (q (w 0x198a384cd3b043d 0x3e7c42946638c5a 0x1fc60ba85cc8e4f 0x207e00583fd1cbd) (w 0x111a41ec333210d 0x2ba40be84c7017a 0x165c28a87730fe6 0x4b48b28aa9147e)) (q (w 0x204444883b50766 0x20f43e487b30fca 0x31bc19980ed01ca 0x247c8ff907f0db2) (w 0x5f625c8c36817b 0x131e02f80450891 0x1aea2e9c0eb0ba5 0x14c425746bb8a92)))))) (q (q (q (q (q (w 0x20f610d821e8ee7 0x2106257853b13b9 0x21e60a98c4d02a6 0x87a453c6b305bd) (w 0x6bc10f48c7854e 0x23a635a82de91af 0x190247ac2c105c1 0x2b2c56e4641900a)) (q (w 0x1fec5818d37035a 0x10dc52c8539010a 0x166e451859a8ff7 0x3c0c45784cb0fe1) (w 0x26fc1ef8b93104e 0x86a3f8c5bf00a6 0x6be49b81af0fa6 0x6bc4f481070fe1))) (q (q (w 0x38344d6859b11a2 0x14c0a982a70ff6 0x34f2029c8790b7e 0x40344ca41af9bf6) (w 0x388210dc5390796 0x162c27186591abe 0x2bc1498171014e 0x265427a811d010e)) (q (w 0x8a45f88345140e 0x242c52a821b06aa 0x16c409f40a786a2 0x34059817102d2) (w 0x21fc52a8a45014e 0xd141a886fb020e 0x8a41a986d917e2 0x281c485832106aa)))) (q (q (q (w 0x5d42658b74801b 0x29e8428077115e 0x2bc465440b38db2 0x234400680b3135a) (w 0xc841aa83530452 0x21e40a989e91bb6 0x12ba006ca0700a6 0x29c4d640b38a72)) (q (w 0xc841a988d10166 0x32fc84240a78db2 0x21e40a980a7068b 0x8a41aa8344814f) (w 0x3342053c153014e 0x26b21a2c63307be 0x26fc10f83450436 0x54c50380a70ee6))) (q (q (w 0x22bc43c8053001a 0xd547b8822886a3 0xaac79343538642 0x166e54f84fc86ab) (w 0x101c224805b2109 0x26b46ad890b13e6 0x2f2a203c1530436 0x32446ab869302f6)) (q (w 0x1e543bb87dd080e 0x2514324864b08ca 0x285438b858b0cda 0xe9c4cd82290db2) (w 0x11343f280bb13f2 0x8cc2cd8885104e 0x3aa41b88b0d053e 0x22444858355044e))))) (q (q (q (q (w 0x87c31983531726 0xd4410d89ad07be 0x29c3b989bf10f2 0x54c0298a07001a) (w 0x54c706890b198a 0x38344858c72801b 0x149a006c153001a 0x42c091804d11d2)) (q (w 0x27a2026c1530d86 0x21f2029cd0d2272 0x19466a40a789b2 0x1d54029821f0512) (w 0x3f8c41788270fa2 0x1fdc45781790996 0x26fc2dc810b12f6 0x2bc429b89dd0a62))) (q (q (w 0x360068153009a 0x31dc6938e811269 0x14e6238b62809b 0xb7a05dc10308c5) (w 0x63c4f4429f8d5e 0xd4e69089be86a3 0x3c3078c8714a9 0x1ce039821e86ab)) (q (w 0x2322203cee7043d 0x3c5f6446397da 0x16c469088bc8b63 0x22247d588f28c1f) (w 0x183c5d28ab51602 0x2fb464b460f86aa 0x2ad400782750e06 0x1d561aa860f0562)))) (q (q (q (w 0x118a3bbc1c71785 0xac46248755001e 0x118e65683550c1e 0x118c307ce0d02a5) (w 0x20e4584825e88c7 0x183a12fc8ff12d2 0x1612231c46300d6 0xd0a3aace0d1fd2)) (q (w 0xc1411f84830652 0x203c8218843109e 0x103c10f88c31616 0x2e544db8ab10c5a) (w 0x34844aa8275086e 0x1d547f489bb128e 0xd541d38e0d02a6 0x4162182c463001e))) (q (q (w 0x28543488bd306e2 0x190c0a285930cda 0x32b4153901b136a 0xc143798d6d0daa) (w 0x9d42318947136e 0x310414584f88653 0x18c032832b0f16 0x2234585884f01ea)) (q (w 0x18b415888c32006 0x410c3268199038e 0xe9c2f68329043e 0x251c4dd830506aa) (w 0x183c13a8d2112aa 0x192437b432988c6 0x13ac164887f0687 0x164c36c8ab503e2)))))))) (q (q (q (q (q (q (q (w 0xa9c0078cfc8593 0x26d4164821f1ede 0x2ad435289c3195a 0x183c19489b70d9e) (w 0x251c182835504ea 0x1bfa153cfe908c6 0x85c10f42c9867e 0x15ec2b48010842f)) (q (w 0x144c4778640860b 0x1aac66643298a72 0x2772231c5b50782 0x11644ca44f99816) (w 0x16d60838e991a0e 0xeec1ba82830f39 0x11ce4a08473076a 0x2af2307c537141d))) (q (q (w 0x5cc45746418046 0x12c17f86bf11a2 0x47408282bd00da 0x300c1b54691820a) (w 0x17f439e81391592 0x14dc29f83a7132a 0x3a8239ec0770a96 0x2df46018191072e)) (q (w 0x1cf44574755857a 0x31fc2a588d102e6 0x4143488c391a22 0x300c1cb4691857a) (w 0x284239ec2bd0092 0x6cc01683971a92 0x31fc864873d132a 0x6340828efd023a)))) (q (q (q (w 0x29420d9c691074e 0x4144ee86918d7e 0x5dc46847958366 0x1f4e08287950d22) (w 0x1cf41ce80af0b79 0xaf42988d0b115e 0x5e40d983a7031a 0x1e543488121023a)) (q (w 0x6363e98b79020a 0x63445785b51f65 0x1e540bc86910fa6 0x2c3a0c6c1050366) (w 0x116441a41b389ca 0x16d608391a31d32 0x1eba2decd1b0e19 0x16dc897806d0132))) (q (q (w 0x41c74c46919706 0x1cf409888348e7b 0x44bc04c869102b6 0x16d62da8b830b6e) (w 0x16d437e854512c5 0x22a348c06d1ce6 0x327441a83ff14ae 0x151456d8aa70a22)) (q (w 0x255c37e85ff12c6 0x22e2da869111c2 0x239a1e8c00f07a1 0x10a22dac6c3020e) (w 0x12b42ab44298b6e 0x155e3628be0895b 0x37ca1d5c3ab00d5 0x119c4a646918efe))))) (q (q (q (q (w 0x11c636184708dfb 0x456239ec5431499 0x14dc13f477f80ee 0x1e56637806a84ff) (w 0x36f23d7cbdd00d5 0x1b0c56347d386c6 0x1fc60048cec8fbb 0x1ef23fdc6392139)) (q (w 0xccc38547bd86aa 0x1eae0e687aa8e17 0x36e2402c63b16a9 0x47fc03546398c72) (w 0x4e00988f0906b 0x1aa0a4c0e70291 0x1b0430f48399d2a 0x98e131806a8c3f))) (q (q (w 0xfca421c6d91ab9 0x1c141d740098012 0x5fe0cb817e875f 0x1aa1f9c33f0ba5) (w 0xa6410f45d39e82 0xa6e14d821e8533 0x87a14ec29d043d 0x69c10f41a98352)) (q (w 0xa36146821e834f 0x87a154c2a9043d 0xa3c10f42918522 0x206040821e851f) (w 0x87a042c085043d 0x1e410f407d80fa 0x1be037821e80f3 0x87a0d6c1ad043d)))) (q (q (q (w 0x75c10f41d583aa 0x7660ec821e83af 0x87a0efc1df043d 0x6ac10f41dd83ba) (w 0x6c60d8821e8357 0x87a105c20b043d 0x84c10f41db83b6 0x846108821e8427)) (q (w 0x7aa10cc219043d 0x7c40f441eb83e2 0x7b60f881ec83d3 0x6e20ddc1f10375) (w 0x7c404341b983e2 0x7c646b8606810f 0x7a210fc6c11c89 0x17c850460784da))) (q (q (w 0x21e615e82de8e0b 0x291a446c6d51329 0xeac43748a388d2 0x1534419881b081e) (w 0x240440e888d0a76 0x20dc1e88cad10ae 0x3c1ea82a71042 0x179a1e8c9951816)) (q (w 0x206e248853b8672 0x21cc4f381830ead 0x2c2c0cc83df15c6 0xf4c310481d8666) (w 0x20c41eb867701c6 0xf4e41886c101c7 0x842129c2530d29 0x8621ebc29d0356)))))) (q (q (q (q (q (w 0x1b2c83d4621810a 0xa6c03c80cc9043 0x76c1e840798126 0x20ce15489269063) (w 0x20de0838af10a45 0x21be60582a712e9 0x8c2439c29d1079 0x2e82446c29d0522)) (q (w 0x1c163198c1f0e0a 0x202441f865510e1 0xccc31983df09fa 0x40243e28859065e) (w 0x117c262803e8cab 0xf7c7cf87e10caa 0x1c140e187e50c66 0x394191832f0f12))) (q (q (w 0x131c80480ed13f2 0xf7c4fc83230e0a 0x402407680e50c66 0xb4a01fc7e50f12) (w 0x20243a4883f20d2 0x266c01f84fd101a 0xfe89c819907be 0x27747db89bf15e2)) (q (w 0x457222fc1530a6e 0x203458087491112 0x142a18434898f 0x1956042845a886b) (w 0xf422cec5a30b39 0x2e00a80110016 0x137c32c88c70d31 0x5601881b88023)))) (q (q (q (w 0xf422d1c07d201d 0x204092487180e6 0x40c07e83d091c3 0x4de09b893c91cf) (w 0x3582474c6b11a09 0x32c469e48f18b72 0x1e943a48b091116 0x1a7c6c08d5891e7)) (q (w 0x2c248928d3d0cda 0x189247dc1c7143e 0x37a212c42503be 0x1cf479680e301fa) (w 0x188c51686b11b52 0x19dc21286c10e22 0x23fe0d68b7c81c7 0x205a480c3ff18cd))) (q (q (w 0xb0c44641af835e 0x348a410c8210432 0x6b4172490b87fe 0x6fc0c882109243) (w 0x1c5e57f87169247 0x18a416088d705c1 0x6fc61989b4924b 0x3fc16282ff1ece)) (q (w 0x16c039807d10ae 0x275c31686bf081e 0x1f409349279816 0x20f491482169253) (w 0x40c80981b1125b 0x46c57189d5020a 0x268c60589d701e6 0x24de36a8545136a))))) (q (q (q (q (w 0xbe417f86090431 0xbe40ea82308c13 0x24f64a88afd0586 0x2a1454182c51061) (w 0x7bc0398872928b 0x84a4a4c2251816 0x25264a4894d853a 0x42924a8c937128a)) (q (w 0x196c46486050d62 0x249c5be89d50f2a 0x25340ed885710e6 0x25444f086d91292) (w 0x15144da806b1346 0x75c1e849278daa 0xb8415f82c10462 0x2f4035494991f2))) (q (q (w 0x19a60ea8668817b 0x25244a6c3790179 0xa9c4b889d91316 0x1b542a289b51346) (w 0x23e4493866912b2 0x1cc10b4669a26e 0x252633488f507a2 0x4234023854713c1)) (q (w 0x4c4109827b0522 0x85c039808110ae 0x25c447c92271192 0x15144da806b054e) (w 0x252433489270daa 0x11c1078958808f 0x24dc47c89270cd2 0x2b8c3ab8ea6808f)))) (q (q (q (w 0x6ac1e889d50072 0xbfc1cb82bd058a 0x23e44ac86bf05f2 0x83e0c88c0b13ae) (w 0xb4c2f2862d08a5 0x6ac19982b113aa 0xf42229c191034e 0x5c40988133198e)) (q (w 0x2f44f0466982da 0x162c33483710a8e 0x23243d28a1b0a2e 0xccc158922705a6) (w 0x25c44ec88f91316 0x302c4eb840f054e 0x431c7e4485780d6 0x235c4ea85e50c5a))) (q (q (w 0xa9c4b8845310ae 0x1ac60589d71346 0x24dc36a8545136a 0x472229c0470322) (w 0x11c229820f0416 0x1b542a289b51346 0x24dc08e4047926e 0x11e78e804700fa)) (q (w 0xea4427878b1741 0x71c40788c31616 0x3fc1e8420b8c62 0x41452841098212) (w 0x3d4602420f8d7e 0x11b441a84a305ee 0x103c1bc822f2136 0x40021d4c1c70c62))))))) (q (q (q (q (q (q (w 0x26d42a2812101e6 0x71c1bc822f0752 0x25c44ec820f12b2 0x103c0238631054e) (w 0x302c4eb8f1d1346 0x392a107cab513c2 0xb5c4ef83210322 0xea61588cb505aa)) (q (w 0x1d345bb81f907d5 0x1cec39591610fb2 0x19c41d48d9d0e6e 0x1fa442587c7224a) (w 0x3dc07a8ae10f1a 0x2a6c3d987b7143e 0xac440989d5017a 0x262c0e3820b06f2))) (q (q (w 0x275c207863113b2 0x27841078f4f1816 0x11c78e89a3156a 0x2df2023c2a712e2) (w 0x6c410b40bd91ae 0x11e02389dc83f3 0x862105c0810239 0xb8c655420f83ba)) (q (w 0x200484b43a986e2 0x38ba1f5c2831b7e 0x182410b406f80de 0xdec3388d1288a7) (w 0x1826255868086f7 0x33ba340c8c71655 0x3f343838b6d0916 0x1712245c6e70cba)))) (q (q (q (w 0x19dc21245c58986 0x8c40d3883c884b 0x1ada025c1d70096 0x195c80c8ac30d22) (w 0x7648a041d79276 0x15d42b2800a8cbb 0x15d621388de8acb 0x106a348c0350371)) (q (w 0x108c1e8441b8cae 0x2ee45fb44239106 0x2a383c6771b06 0x9fe13f860f0fba) (w 0x2a025c04b0425 0x14fc2ef460f89aa 0x13542b1800a8bbf 0x14fc2ef8b250bb6))) (q (q (w 0x221c652800a8ac7 0x1812296c52d0b06 0xf422efc6650356 0x1cae039866580fa) (w 0x69c5f1473b858a 0x11c4e2435f86be 0x1f660d38afa8e9b 0x1ab47988e490a41)) (q (w 0x148636187230e4a 0x20f2425cabb0015 0x35a4148804b0cca 0x12e46b88f515f6) (w 0x159660c8dab0ac9 0x60676c81810015 0x1582332c0b10015 0x159242bc6ed09e6))))) (q (q (q (q (w 0x24d22b2c6c30b4a 0x2ec430e47d98fb2 0x1a8400548c986e2 0x1a8629c8917020e) (w 0x2a47cc0851871 0x21ca48bcc5511b2 0x16945834873834e 0x24de3738b1c924f)) (q (w 0x15244a4c085024d 0x152458f8aac92a3 0x14dc086891492af 0x25a635b8f60922b) (w 0x14e40c583490651 0x19dc79a8425010a 0xca66cb86b10842 0xe64395888d041d))) (q (q (w 0x28b44868f8501fe 0x2a107c67703ba 0x1c1c1e0834989be 0x167c2d28ccd0d56) (w 0x49c07e872a8733 0x1c7c231800a8783 0x1c7c00544638cee 0xb82245cbf90916)) (q (w 0x1974118871f857e 0x3c2f48c7d11ae 0x25c14d80cc921b 0x25be3608df88537) (w 0x1b0432e86ab08e9 0xa440ec821892e3 0x8c413c83d292f3 0x2c14622865d1da2)))) (q (q (q (w 0x1c442f48c7d11ae 0x30b213cc4250d82 0x31c423143d38b16 0x2452212c8c70cee) (w 0x22345da44638b4a 0x16b46168a7b12de 0x24562cf86770d82 0x8941cf8be711b9)) (q (w 0x1ab420488fa873f 0x237636185250a46 0x187a137c26f03d9 0x4643578a830d6a) (w 0x33d416e461f9c0e 0x6d61ae81b491f7 0x1212493c537124d 0x2a8c1e8496f820e))) (q (q (w 0xa4e04c8e990526 0x2cc20b1c16308e9 0x9ba23ac5b3026a 0xe3c1e3426f809e) (w 0xabc0df8d88930f 0x262e0c985d10402 0x268e11e83e922b5 0x14e435088e91485)) (q (w 0x23a61aa894e8d43 0x2e4a241c4830ff5 0xfa24d9ca21223e 0x34d45c986ff004a) (w 0x17c57440259442 0x4484270860687d3 0x271615885d08c0f 0xa1657a83330509)))))) (q (q (q (q (w 0x120a220c4410845 0x28848ad8b931aea 0x271e1958d548907 0x2db24e4c7fb0ded) (w 0x1b0c7a4848b0cfe 0x1bb42d787508917 0x181c01486590016 0xf422d7c6770a1a)) (q (w 0x2ac09880cd00ee 0x5b405184e31162 0x245c5ea8171059a 0x41448b49cb820a) (w 0x2403b884a93a3 0x27560b281588013 0x2a0f9c33303e5 0x241e33b859f120e))) (q (q (w 0x10ca2b4c5690015 0x20ca02acbbd00aa 0x19745df44338132 0x3c33b875105c6) (w 0xe66007839893b3 0x15c1cf861f03d9 0x2acc7038a830d5e 0x3c1202bc3a10232)) (q (w 0x2d421cfc4ed0a62 0x1024089461f810a 0x277e02d872b0896 0x7744108c070e55) (w 0x279e086811c9043 0x32e55d86650195 0x11aa332c0810552 0x1364005446b801e)))) (q (w 0xaa455d80cb141f 0x2272516cb831423 0x279a045c9650116 0x1b2c17e82c50e56) (w 0x113b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,6287759922768338584462920419164164),(4,77077064573568603063885876),(5,14631420108),(6,9408956473662612619316),(7,163),(8,1031448023484866600),(9,9408839363030676545588),(10,774709855079800873),(11,139103322169537),(13,3099179116718851170310),(15,16979255381),(18,126035128831250215664582700),(20,589330793846625478553500041268),(21,62871669742819887648219278),(23,123709353640093),(30,124807321936022),(31,5030287674913174260435988334944297),(33,3136266277794537988117),(35,15033172055),(36,104465886683271),(37,1031413385646211112),(38,77076695575636734089691188),(41,9408979024653011574988),(42,8486502186286791057598),(43,77077212323190717816258601),(44,7305658333200229924999),(53,8322211925),(55,792713258406567976),(56,74961075566961964667256977),(57,9195020328),(58,959381083329708167),(60,936843839980740648),(61,9150580475938649784477),(62,9195003944),(64,9731907624),(66,13490004008),(67,7379346223155702169641),(69,8117387133884368863248),(71,14315015698960621871108),(83,1117012568382734481),(86,71938096854073946101915783),(89,1761481),(93,1646727),(94,125906362728488),(96,106690655276233193636855816),(101,8043717261627418091656),(105,999919526551462038),(106,1270064574820999191),(107,127008962437172),(108,571997517233665424539738456211),(109,8707894651364148551732),(110,9076816015442857910427),(113,42374254104860319635452608066155151400),(119,1918587496001439842308),(124,324018750575533299625196843059971100861293675057135622),(132,12282159236),(135,1031448571092902042),(136,1108007568621101203),(137,999917328065290387),(138,127006546559159),(139,8523395679932774629508),(149,13208364209366676987945),(150,11437553318590417379350),(155,945858736622321811),(161,11363649242107861958661),(162,948327659004351385512732008535),(164,126032730542822310992363525),(169,1753174),(171,139100167577652),(177,631424986422656504711611605132),(183,1148539962515472529),(190,855775748757307536),(191,51509734987502575441508606129801043986),(192,1148553160010858686),(193,15348159491519101042695),(194,26296830121038208045301764),(195,76473081477279883321385105),(196,972894626695389236),(197,8523364151436378710183),(198,100609676443681),(199,15369674953),(202,89766579484054497595400233),(208,10773132750418941878276),(209,3456759802112935789787084583571171159027449877),(210,10773348927599370608644),(211,95118829191208),(212,95118829854760),(213,125905692565544),(214,90718635196456),(215,257522661627091298389806456873),(216,125905155432488),(217,1139541562978214089),(218,1031422182813835316),(219,125905155432500),(220,774709854475821097),(221,1026915284114505769),(222,1026915284114505781),(225,2150190453584585897409895756611588),(226,3468379729264902479879),(231,15101288661),(232,10847144907794660253702),(233,2150158273491089243907087965470759),(234,100617059360808),(235,9335092958719265743010),(236,127005338427432),(237,100616522227752),(238,127005875298344),(239,127004801294376),(240,990898032773185693),(241,1139536611752910900),(244,819750800901324841),(245,1035927981531652137),(246,1035923583015108649),(247,1035927981531652230),(248,1031448572635545640),(249,130870831952070099880812585),(251,963883583378350223),(252,1031415583260844072),(259,250093206785087918140614320157),(260,1720444882952609847),(261,10067517480),(262,959353042360229940),(263,1148544910854733864),(264,792724804889280552),(265,96768164659240),(266,16644112438),(267,91270472073256),(268,96768164429864),(269,136353871896708),(271,140203236540614),(272,17614096561584327188257083269163991089),(273,38085074311363111413989420),(276,2064508),(277,1139534415481471191),(279,103669226418631032005124134),(280,102266259734690),(283,136905774383158),(284,114859759342613973703311405),(286,1878069767647412269),(288,139653413183653),(289,105016045478050),(291,1117016417143218380),(294,11437445226701668032534),(297,9298230995219213844621),(300,31133049908330788611571716),(303,314467903544966815519147991081),(305,314468810091766587698415312928),(307,1108012517093662759),(311,126455045546025),(312,76171071419347652396064904),(314,16711688264),(315,140202632142998),(316,77077544427629490158862376),(319,1148544363917926600),(322,69215615241797654255411248),(325,32038895664264827462058000),(326,106114751782952),(327,97318524297256),(328,11879702568),(329,4158371869824969147965634553987217),(332,106114751766568),(333,7674624743720103247912),(334,11879686184),(335,16845865012),(338,13023838200941087367185),(339,2040001),(340,11879456808),(342,8191178622027722571918),(345,74357719596934553090506952),(346,314470019275912664308439752745),(349,8523413693781125963953),(350,12282388532),(351,12550823988),(352,12013690932),(355,71947000835518941093781409164471451652),(356,1711436585125715997),(357,4575283477618826264620),(358,67102135271651103778979985),(360,11363464595622852853780),(365,65894316423338275531956356),(366,103366039732276),(367,12617924660),(368,11946721332),(369,1148548762098712766),(370,12617809972),(372,3837305617285277843464),(373,631424986976031819071848169606),(375,8377402720568368475406257415856166),(379,3837386685926122905607),(380,104465886920854),(381,4989943235028163120981304092057673),(384,5111704550177276009940930406744200),(386,1139532216055480455),(387,9076816019291618295955),(388,3210062261838185570311),(389,262462330902642123870004674578),(391,76473634906643487004221587),(392,15385156547615750807578),(395,9298276022415903858738),(397,767554863178799545422083964932),(398,936835043887792261),(404,1148544913002537000),(406,1711436585125765149),(411,1148548762098589886),(413,1026935627428962436),(416,140202431127709),(417,208923115102330),(418,3726679198787327827985),(419,869298643609600157),(420,123709689569486),(421,9408956496197231910951),(422,139100906020916),(423,37782879934618826499858473),(424,136353737678948),(425,14228578388),(426,1581108),(428,118760745910405),(430,103915459944500),(431,1139511322648936488),(432,139100905775156),(434,9150657026126594252839),(435,9298023808194401632309),(436,1135012671898484789),(438,9298010295745312423989),(439,16710942792),(445,14093884498193162969135),(448,2555893127110266522451686168371241),(449,118210990096529),(450,8523265057398753345686),(451,15101141175),(452,9076798002144061431991),(453,140204712886445),(456,869299744127860893),(457,1148524019664044189),(459,105015642783906),(460,140203236532439),(461,1071986467646447789),(463,14430150861),(466,9372022455321329352886),(468,631423777755140872549398274111),(469,4685909891720541683777),(471,76472712488368409553420340),(472,1148554259790749748),(475,12986944728737325260817),(478,140204511649982),(480,14496751656),(482,1108012517295775942),(485,14430052487),(486,999912929481638033),(487,216060880781411),(488,9798992004),(489,1148553160883134559),(490,950348591616016516),(491,1031419433564831784),(494,123709488275639),(496,3136275284443835736069),(497,3579060206902842753046),(500,2150158272886700121074967832051721),(501,1000349247404609903721594560550),(504,123708817088645),(505,562996687229329437),(510,1031444175261311109),(512,1026937276964864197),(513,954875284611965060),(514,1026932878649892996),(515,17114341416),(518,31435871776152142173732896),(524,12027736546106405347334),(525,76473339781261803480842292),(529,1031448024156020882),(530,1148544913002471464),(532,118761685901447),(534,1040450275608510599),(535,1035945575865450695),(536,963883583378350214),(537,923324245005631528),(538,8486466161338129383557),(544,1148543814162112713),(545,209465488793694),(550,1585336894332985417),(551,8301967167362673287304),(552,9334975841486903722141),(553,9076622334266440745000),(554,65289632116567778966773893),(556,14429593735),(559,74961407157945844504109097),(560,65893467756002448220799118),(561,1148541614467506342),(562,15053020595190753755202),(564,99135754568062822179741766),(565,2072769),(566,103064763508823717417771046),(567,932334193106534532),(568,9408875425917187055816),(569,1012731670886960647221872500768),(570,9408825854981244592180),(571,38387195256937462955900969),(572,14496104464),(575,7383106617614956663347302594084884),(576,63473212966837899587181743815665393708),(577,1032479775385601762875501035564),(578,118757323317381),(579,15385070990219155111948),(580,136902688039057),(581,9408979014206107172916),(582,4259615214474626482376950595803867541219426348),(584,38386973832974677137874972),(586,7637807827212045525128),(588,14093884498192760496175),(591,1117018058960478249),(592,7708107968795214513634915515801632),(593,31133049917342388060495894),(595,136354543165644),(596,47834460495901),(598,136354408931537),(599,1769687),(601,9298185948227756982471),(603,1076479072627450006),(604,113812205420694),(606,8781663611061588770958),(611,1535796196437041188),(614,831925025839625061987854589985),(615,11363577191111229612061),(617,2924897),(619,118210453495986),(621,1139547059999383758),(622,38388006895683748143300637),(624,140203236565127),(629,1860043277261791305),(635,37782510954678815241306144),(636,15503982688),(639,314467903397401870129397424169),(641,2150098843603716459575852614696964),(643,38385793097221177249865748),(644,16980386005),(646,127008962699471),(655,1860038328989564950),(656,77077507502624395243356350),(657,999917878962077846),(660,14648246065132363751430),(662,15101255893),(663,1148536116775346377),(665,140203236507841),(666,16711950551),(669,38388006895679900658098205),(670,589386673542727774707744133008072867201028),(675,140200551743650),(681,1032478868691259581998532509768),(682,1932111316660215834),(683,17114554551),(684,127008962617540),(685,15385147562958229348405),(687,1116972981668618372),(688,1126023616599310493),(689,15101313237),(690,1148557008301645986),(691,140203706269875),(692,1139532216055480524),(694,881489780646695517812570234948),(695,123709353992393),(698,127008694264015),(700,8486470664937690030214),(705,123709555400909),(706,138552828133500),(717,28253528132),(718,1117016417613045964),(719,140203236532443),(721,123709353402408),(727,631419243951203861272698716201),(728,1581213),(730,140202162667718),(734,76473265985273360310304932),(738,12986944728737727643665),(743,14905446628856040898589),(744,11363757328498919055401),(745,572004987136548893),(747,9408852908468806017232),(751,1139536614974136360),(752,1112493574183149725),(753,37783433354946639397535773),(755,38388006895679900658139191),(757,15436906723),(762,71939609626716073085943945),(763,103372308125991632708026390),(764,119860593524838),(766,139104865665236),(767,1139527817203302557),(771,9408879935012694573097),(772,129756265242800),(775,123709689569484),(776,11806479192864413949969),(777,9408979010358152020125),(779,117111478468741),(780,127007486189734),(782,1022571721747150195295640870967),(783,972894631259349032),(784,110512731111464),(786,130857387475110),(787,93694924242954495960981525),(788,1026939476592099475),(789,76169411036720840517574803),(794,89464347903048400192700433),(796,32946918338680239438708780),(799,139104865755350),(800,3099219652964123844614),(801,38388006954235494054682697),(802,4095636594410358423596),(803,140202229817542),(808,16980385985),(809,1639370194458083372),(810,972891882211819560),(814,1108012517094187048),(816,112713432309933),(817,13134568225872584286281),(818,981899078513336360),(820,67102393526068135712702596),(821,1031444175731146949),(825,1648378493358686254),(826,1648386740299874350),(832,139101174210600),(834,8486484173537817460935),(835,1121513418089037878),(836,1860096056034598999),(837,9298154414233064145051),(838,4612140917726900461600),(840,887303695665373225),(848,140203102232777),(859,9335092958719869878472),(861,17114603721),(862,1148524020469547170),(870,9335079439119793856599),(872,37781330218940160975093792),(881,8782540869556344792471200375939080),(882,4612235513112969191497),(884,4612172442924493283345),(885,314473646274736963220564008998),(887,1148555906574942260),(890,1391681012521934877),(892,1720444885033271343),(894,1040457422635442381),(896,15975348768584748933125),(897,4685909891720541708343),(898,3300654585889090928969156612836980741860638724),(899,1148555909192614050),(900,1031427681042202664),(901,97864924012605),(903,11363649242107862032389),(905,15089999660526313381934),(907,38387896273750158727315488),(910,76774980764688875527520398),(911,12550701108),(914,140203706269886),(915,13318932063474063417350),(917,9799016488),(918,999903581418209427),(919,1769950938648330244),(920,89462466222551896017911816),(921,1860020734655873062),(922,1751958533056086060),(923,1823994134176776196),(924,3318039),(925,100617327550504),(926,117112082866309),(927,1878069768117198868),(928,99135754568056224505733137),(929,31133308234815862091358230),(930,4612068857384620294164),(931,1769972931565568044),(932,3547445),(933,563017030879059988),(934,15034138720),(936,1148555359436914878),(937,3481873),(938,732915817590613169029119287304),(939,3136189716049103593478),(940,11437553313092724973609),(941,3252501),(942,120410818969757),(943,2629943),(944,954875284611965065),(945,139104060145843),(946,1031441426817859781),(947,3318043),(948,3350811),(949,2629917),(950,1860056471401119795),(951,3547421),(953,1761493),(954,3318049),(955,2109625638609076444636702149255176),(957,4095636594410358407207),(959,882795697455374469),(960,3252519),(961,9408979001009820156061),(962,3350823),(965,3547433),(966,3481897),(967,1148538315932745878),(968,3547447),(969,14352044320389790793794),(970,549486988999696413),(971,1783483730447679532),(972,122060220833975),(973,1819512527466643500),(974,1842030525603495980),(975,9371981930071911170222),(976,14942340130748496445506),(977,3837377677628564643848),(979,29319919505397767626555414),(980,4612235486722341052457),(981,3837386691975114579975),(983,1878068120661958733),(984,463918594066366471),(986,3137847),(989,1950092727203282982),(990,118760745205812),(991,9408978992213727133853),(992,19647332212729982784610326),(993,257511175503540295367743766536),(994,14647097636781151133702),(1000,3547457),(1001,9334845229950213267601),(1002,262473514794769751731304177668),(1003,125906363392052),(1004,9408623192998012157992),(1005,11437373169107428777991),(1006,9408875429215923265736),(1007,31133566403654604560670725),(1011,3449161),(1012,3481929),(1013,3514697),(1015,224307217989731),(1016,936850986806395013),(1017,14610298737421724516418),(1018,229256362475570),(1019,1187975),(1020,8458309563629885174702225714749481),(1021,4021840609816753848364),(1022,4611978784842451255318),(1024,14905446628856175190060),(1026,33551455035463848864268334),(1027,15385147562956551528489),(1029,123709353918621),(1031,255046176679795871702692831273),(1033,11437553318590417379366),(1035,11437445230550093045801),(1037,38388006895679902000357431),(1038,20771297059784266967695996777220448297),(1039,1031444175261040773),(1040,1040449723704819752),(1041,17614238560735380225243086713983975468),(1045,3514721),(1046,123709353992325),(1048,824250550828695592),(1049,923317647600320552),(1050,38386604889082705694171191),(1051,999917328064495688),(1052,255044968012293737145826770982),(1053,3416421),(1054,96768030212136),(1055,3481957),(1056,15034146912),(1057,115464222261430136812830767),(1058,13245230659421577183240),(1060,1117016417478811854),(1061,8043708254428163350664),(1064,67103352950410354069995654),(1067,1148541614736203933),(1073,37782658488106155097006109),(1074,14020088513049668362285),(1076,1035942826683719814),(1077,227057339220018),(1078,99135754586083817758990406),(1079,16710942784),(1080,80273543823400),(1081,95116883034152),(1082,127008694149255),(1083,51177427936563469212387985891740778502),(1084,12617965620),(1085,5152286701149666042906178862850184),(1086,136354073264332),(1088,936843840786145422),(1089,125909182521477),(1091,123709756735701),(1094,102266460979240),(1095,4686035980413466705949),(1100,136351724003460),(1101,1148557009845133495),(1102,968378385771446312),(1104,3210048754887929675798),(1105,267917366304858986892813368242517855957049888458981442),(1107,15235252276),(1108,1945611670181830729),(1109,38386863053417298511839264),(1112,102266460979345),(1114,138003474981060),(1115,140201625485474),(1116,127008761110703),(1117,1148557007630123060),(1120,1139540462594072733),(1121,108202661339699891323461673),(1123,12953460776),(1124,8377266583734090169039231071543351),(1125,17114456239),(1127,123709488275613),(1129,314474552489409746191140593681),(1131,125905154768936),(1132,1148531717184864401),(1133,67103315912816914985099409),(1134,68626567846555880484360726887426089001),(1135,15101255878),(1136,118757323317288),(1137,11843381705806361255968),(1138,17114456257),(1139,1237124),(1140,100059853537332),(1141,4686035980413466746921),(1142,3800484172986658922516),(1143,127008023060627),(1144,140204712845495),(1145,765084727047614643629508190249),(1146,11007057972),(1147,10921148088757516550180),(1148,13490380840),(1149,8117414167029220417588),(1150,8449626720234194182301),(1151,100614239846440),(1152,1031443076353794181),(1153,136354543141080),(1154,123708950937735),(1155,1148544913942257870),(1156,140200686092433),(1157,125908511531141),(1158,1108012517294506024),(1159,4612122911576070422557),(1160,973052910991602402545413726274),(1161,4538385488073689047113),(1162,1148544913673306152),(1163,9408758316379996864657),(1164,8052371654595078767022218687168533),(1165,936860884424425617),(1166,1000352269719158940293994381341),(1167,562996687028002836),(1168,103363018915880),(1169,792708303892570149),(1170,7969952816524184420392),(1171,1148541614467506228),(1172,14496604200),(1173,4645231385917422680247385985531936),(1174,8486322019207656554536),(1175,4612122919274396745760),(1176,37782658542151550118395921),(1177,8744788131264694026292),(1178,9408623198495906701364),(1179,1148557008301170740),(1180,1585320400316342304),(1181,1139536612759576738),(1182,9408663730892552978472),(1183,1013430322749137040),(1184,11806488200064071442464),(1185,11806208971389616332832),(1186,1148518520360828968),(1187,14227914836),(1188,14497161256),(1189,96718751479049958212427805),(1190,2576128489249363496369355745583157),(1192,15101141032),(1195,15101141128),(1199,62871780490838325389918353),(1200,1540282755446136851),(1204,9408979015306558734536),(1205,136902620020800),(1207,118761685393541),(1208,1148544913472086056),(1212,127005338173480),(1216,126035128835749417312296977),(1218,1032474032619023719060897677318),(1219,140200686051504),(1220,959381083329691793),(1221,419277061843628766187180944661503159935017),(1222,1013431976714764495),(1223,1148541614803321039),(1224,1108004270018969747),(1226,136349240836228),(1227,3726679198787596525600),(1228,8117540287060575830148),(1229,67),(1230,4685896380920115945494),(1233,69293716905453363133349408152899436548),(1236,14429937811),(1237,11806208965891655467037),(1239,436899197473046560),(1241,126043946487515686724141100),(1246,623989790068521253647528067228),(1250,11363757329598632009769),(1251,208915598368821),(1252,940872213290207921818246168620),(1253,77077212210585882315694225),(1254,9076770979996205637767),(1256,9408758316381741752465),(1258,1004406081533894796),(1260,77078097838970447452274728),(1261,1035941177416278183),(1263,6653180060361705537564378393026600),(1266,115465919361883271307444302),(1267,14429905032),(1269,14056905430107952029764),(1272,628941247698933842576762085512),(1277,3800484190580992712745),(1278,1040455223410811063),(1279,33249260523575288963399721),(1281,1585336894333050960),(1284,12986944728737727979552),(1285,1540287703718486089),(1286,1540287703919812687),(1287,119860794851473),(1288,981871040161447976),(1289,3099219652963989602310),(1290,1720444885033271358),(1291,95118830051482),(1292,123709353541768),(1293,3383639),(1294,169880251179037),(1295,3383607),(1296,3416445),(1297,4612172460518827065376),(1298,4612235516962065334352),(1299,4686036004055785652256),(1300,1139540462392541341),(1301,131401304367238),(1302,9335020861538312454184),(1304,99135754568056224639950865),(1305,1878069768117198884),(1306,4685909891719199383574),(1307,1116968033194614833),(1308,8301953676907440742550),(1309,138003475005653),(1310,1139540462862532821),(1311,14647106643980540108804),(1312,9408839395470833500310),(1314,3383679),(1315,59485508650031222213458178638443257922),(1316,103364630306956),(1318,972894631594893445),(1319,172881056756032506483387056553678235385860),(1320,135252212367412),(1322,106115691282594),(1325,14563311688),(1326,11806353092076122742801),(1327,14563409992),(1329,2892061),(1330,140204712886460),(1331,12953551010),(1332,17046683732),(1333,3456759802611396243640586916833859183545827332),(1334,262470492369558262365773406226),(1335,1013428677709635731),(1336,311994441502525245713119985710),(1337,1148524018187550862),(1338,194070111248406),(1339,3137889),(1340,38387453493361538668937248),(1342,17114456127),(1343,257522661627167865631792218134),(1344,37781330218939061262123040),(1345,140200014823574),(1346,140200014921878),(1347,3416405),(1348,436900846606352404),(1349,9371648620261259255829),(1350,63145470000283397004500115044417675293),(1351,436900846740488224),(1352,2892097),(1353,1445708813008764960),(1354,240188780329896536974230421536),(1355,3578997148810605830161),(1356,210469454010727376716709494813),(1357,31133049917338539434254358),(1358,8523368657784919367830),(1359,3449173),(1360,135255031472338),(1361,792725353370058887),(1362,115758705980227952252215369),(1364,14093884496543291547703),(1365,3137857),(1367,16577429556),(1369,999917328870719671),(1370,2089209),(1372,122105418783589787157012497),(1373,923334691171475592),(1376,16711876791),(1378,262470492037476332793191841836),(1380,12617670708),(1381,7933005284632488460420),(1382,29318849481636657039179805),(1383,17114341552),(1384,9408947485158948487325),(1385,14765711573),(1387,114860939934234693262360653),(1388,139102516387892),(1389,1139529467276443805),(1390,68916741666347340694356100),(1391,2150183025642303247206571399487492),(1392,3416373),(1393,3800484190580992712726),(1394,17047396478),(1396,262470492295739760873408970758),(1397,136901949841555),(1398,105563250786368),(1400,14563328072),(1401,14295826504),(1402,15385615950513615413301),(1403,3579051200253008281620),(1408,3514709),(1412,3383655),(1413,3800484175735572308009),(1414,1720444883154198590),(1416,116010759012502),(1417,9335052421375286984858),(1418,1139534415682797773),(1419,1148518522240155798),(1420,17114800344),(1421,140202833805520),(1425,74357461274956379047829637),(1426,123709555384525),(1427,1040457421293019302),(1428,2535563669436711720926666868187157),(1431,9408879935014238224577),(1433,4612235490570833002516),(1434,1126021967331893405),(1435,972894631259349149),(1436,118760745910417),(1437,38388006751549868504137766),(1438,11437553318590417354790),(1439,120956816351372),(1440,38385793119740276106379296),(1441,4612235510912603635741),(1442,7084410009701508677684),(1444,76170444067899767201562677),(1445,76775054650753708889129102),(1446,15348254055017117622289),(1447,1013431976714698953),(1449,4612235486722340978717),(1451,123709958062225),(1452,3449175),(1453,210562785665094),(1454,31435650401713008532815880),(1455,31435650338658765257310216),(1456,257520848090832965900962103304),(1457,1148557009174118615),(1458,38387896201690914952200230),(1459,130855843782823),(1462,1139514621251829812),(1463,3449129),(1464,210564866326588),(1465,4612235510914549940284),(1466,4612235510913610252320),(1467,1387141674270367780),(1468,17114259508),(1469,9076811514592278274198),(1470,12282265652),(1471,1540300898059345990),(1472,945824577910268267328631742508),(1473,139102919516317),(1474,139098758209588),(1475,120411020501149),(1476,1396149973036736550),(1477,1139514621251829917),(1478,194069506990109),(1479,4686022487209387999264),(1480,76774980764688875326193806),(1481,27985092676),(1482,1139547610292060360),(1483,4686035980413466574877),(1484,210562987049040),(1485,3121495),(1486,3514711),(1487,4686035998007800332320),(1489,63145470000283397004486604245535563805),(1490,186922681409565),(1491,208915733127228),(1492,1031448024223228109),(1493,106115154329757),(1494,1589806406750928928),(1495,3579091724402914983968),(1499,4612235510914549776416),(1500,15973613741),(1501,1139528367697264668),(1502,126457260597391),(1503,1148555905367113890),(1506,1108005919353659542),(1507,106114684567709),(1508,186923755413577),(1510,3121493),(1511,8191327264458080379030),(1512,1148539963052490914),(1514,1148539963320803478),(1515,112711687086220),(1516,4685909891720541290516),(1517,9408879935014238273736),(1518,1878069772278210637),(1519,1148536115432800413),(1522,950370033166598281),(1524,9298199470019674759340),(1525,71334740861516989099909253),(1527,126035128867289459990233148),(1529,851275997957562420),(1531,77078282337941328869294242),(1532,140204712845519),(1533,139103590695076),(1534,186922681606217),(1535,229253879201812),(1536,114358941220999),(1537,11946795060),(1540,1135012671898640540),(1541,2040039),(1542,14905469169393964777511),(1543,3210048751039303434262),(1544,3579091724402780667936),(1545,1148553160883396798),(1546,120410818715788),(1548,9408979023552426246306),(1549,1031448573777313925),(1550,4686035980413802307616),(1552,120958896808083),(1553,96718751479049957876768785),(1555,1031445275444158597),(1556,120960574963798),(1557,945853788819996819),(1558,1148553160883421371),(1559,116561655931021),(1560,3579028674008131698720),(1564,1499272),(1565,4612235510914549817373),(1566,16712122581),(1567,208915598630972),(1568,130870057143776410199203876),(1569,16711868599),(1571,1148554259388358860),(1572,562996686222671901),(1573,8302030245798761529416),(1574,1843415),(1575,113260906021007),(1576,1013430876934693071),(1577,4686035973816061296669),(1578,1148538314254688406),(1579,89464237222577361335427080),(1581,9150575965740274655389),(1582,19647332212727234408218646),(1583,8302025743849005637831),(1584,4686035991409455538205),(1585,8412688192242478899332),(1586,4612172462718185971772),(1588,140202833805519),(1589,1114135),(1590,11363577188362450542621),(1592,15973589168),(1594,140202833838287),(1595,114360954527880),(1596,8032680986073267373954997519196226),(1597,11363757346091440709661),(1598,127008962355252),(1599,116010758881332),(1600,959349742952816692),(1602,139101174423714),(1604,4401597358545123315739618771132478),(1605,123709958062287),(1606,38388006895683748143276049),(1608,314470321470415540720478142508),(1609,127008023109798),(1612,3800421139085892173844),(1615,4612235516961259692061),(1616,14942785995908504469570),(1617,123709555400912),(1618,123709555400911),(1619,1013428677374484637),(1620,14497161349),(1622,2040033),(1623,106115355779234),(1625,8194355942810861777645007618179094),(1626,11363757335096324431892),(1627,3136216726102398369804),(1628,127005875388591),(1629,12617996332615961337863),(1630,8782545832198088765692615363829798),(1632,38388006846139205245394997),(1633,139105000005820),(1636,130869393196104343083196437),(1637,38385793119740276307656724),(1638,140204511650014),(1639,15235055668),(1641,118761685901510),(1644,140200686092464),(1645,172881056593825229180821824692001907785772),(1646,125906027847732),(1648,1950163646374445088),(1650,4612235513112969158716),(1651,4685968444013859553312),(1652,12282110085),(1653,9335025395928023670917),(1656,139654687866952),(1657,1013406682913538184),(1659,13208332683068834390054),(1660,12986944724889437282336),(1661,1148544911525945506),(1663,1135011021691519029),(1664,1139534415280120018),(1666,125909249663177),(1667,118208037281844),(1668,140204712501300),(1669,801736402056486964),(1671,118207835955252),(1672,1769655),(1673,1720444885033402430),(1674,8412688185643932762164),(1675,9408947485158747242658),(1676,93701159967618915289718806),(1678,959351393092788276),(1679,9408947485157673500834),(1680,2039991),(1681,14430150852),(1682,118209446625427),(1683,9408636703796895031348),(1684,136903493189684),(1685,4686035998008270110752),(1686,572010485097414688),(1688,1585336894333083680),(1689,9408979010358152020020),(1690,27985092628),(1692,436900846605959188),(1694,108202698242201285109932073),(1695,15101231188),(1696,9408979024651333779644),(1697,136354408882380),(1698,14610186140833836236816),(1699,14094708658021262041135),(1700,16577232948),(1701,139099228053556),(1702,68916889244808477935108253),(1703,1031448572971753524),(1704,120960709206217),(1707,208915598368797),(1709,136353871487108),(1714,125909249400884),(1715,14161313844),(1716,102815344336948),(1717,124825428261902436262141993),(1720,237501290291273),(1721,229254953082957),(1722,208915598417979),(1723,1148547662855405744),(1724,13208337187768711176199),(1725,102770132035925481131270197),(1726,27986010197),(1730,13134568226422474448964),(1732,968378385771675814),(1735,210015244607582),(1736,519972560299795235629690440237428496515116),(1737,140203236507838),(1741,108312969494662),(1743,1108012517094449353),(1748,76170591758970140204089500),(1750,140204712624301),(1752,113811265822860),(1753,127008023109777),(1759,14905446628855839596585),(1762,38387896201692564689485856),(1763,9408956488511255027847),(1765,1139547059999326365),(1766,1139540462862303419),(1768,9150557956290641444996),(1772,1148544912331382946),(1776,8523368657784785150088),(1777,136354073288905),(1778,8412688192243150422148),(1780,113809185407112),(1781,139103590383803),(1787,68916815471344631917691080),(1790,122408425186410819356295234),(1792,187474920620082),(1798,2040023),(1801,118211795820677),(1802,120409140994188),(1803,972891882211819653),(1804,13023869716791220813832),(1805,2576123542324171682469133957726216),(1807,4686022494356415168544),(1808,1720444885033402462),(1809,1148556458747240655),(1810,990904630581108881),(1811,140204712829133),(1812,114360954527884),(1816,871608923411475773052359835680),(1817,140204377366732),(1818,107599010100150317097787465),(1820,1067478469435760772),(1821,11437445232199360462895),(1824,936845489248256133),(1825,1148538315999994054),(1827,14020088513050138124341),(1829,139103590383780),(1830,1585320401457127453),(1832,6973306160707474538528),(1835,1139534415280120004),(1836,139105000005852),(1837,14497276087),(1839,125907840303268),(1840,125908041703600),(1841,17114800353),(1842,436900846740176918),(1844,572025878461530172),(1845,4686035996356855111709),(1846,14496702597),(1847,855780146803818641),(1849,14496628871),(1850,14496702599),(1852,215421516141055859897210675204),(1853,1769607),(1858,120960977641668),(1860,227055460081686),(1861,139104865493175),(1863,3800484194429417726025),(1864,129757876101284),(1867,17114579127),(1868,10067517573),(1869,129757876101316),(1870,9076770979996407218326),(1874,136352931922057),(1875,3800484189480675475476),(1878,227054990180374),(1879,15200585535083281694728),(1881,1531279404348022804),(1882,436899197472735254),(1883,15101313225),(1889,12987079838376353341469),(1891,17114579119),(1895,123709958094993),(1896,1148544913740783817),(1897,1013423728363954326),(1899,17114521813),(1902,31435650307130816536387592),(1906,136902083592256),(1911,17114456254),(1912,9335178530960543547549),(1914,140204713099439),(1917,9076770979996205965462),(1919,4501446939737518915604),(1920,129756130836625),(1924,11806353092076256960529),(1925,14093884498192558989367),(1931,1400652473018236964),(1934,2040009),(1935,115457101809195093984813111),(1936,123709957972125),(1938,139102651064477),(1939,869298093988085922),(1948,16644235318),(1951,11437553318590417354774),(1952,572025877857476637),(1953,2695489),(1954,139101979811997),(1956,140204712960188),(1961,954875284611965063),(1962,11806353092076257116189),(1966,1117016417277452492),(1967,7932955736241568268438),(1968,140204712960220),(1971,16711852215),(1972,1441256895997812796),(1973,16711753911),(1977,11806479192865823432736),(1980,69823657410009289765077124),(1981,1013422626637562001),(1982,3456759802610970310560007358970267057571020804),(1983,1139536614907257008),(1990,140203236311206),(1996,421971238626495623837783361260723659489286),(1997,4686036005155297280032),(1998,76473265944715673285705885),(1999,15089819494550180372486),(2001,67103426629301357362954382),(2002,8191345249716041629846),(2003,9335178522162974015650),(2005,1711437685778194461),(2007,1711436586065240109),(2008,571993285661066193087746924678),(2009,9150593984538441072785),(2010,1013431976379072695),(2011,14564368470),(2016,1540340480276619286),(2017,140204712976574),(2019,1148541614467629239),(2020,107598235323386772274618404),(2021,1013406682913554568),(2023,139103322169557),(2024,139103724937380),(2026,4686022490505305563183),(2029,139102919524565),(2033,1585320400047841297),(2036,2040021),(2037,17114800341),(2041,139104932593728),(2047,140202833797265),(2048,1540287703248609302),(2051,1396163716931960851),(2052,3726625148993387438100),(2053,6004316231099598000573751083728900),(2056,122060287959175),(2061,136903760986196),(2068,1860055372157902903),(2070,51177306242105847302383458256748167174),(2072,4685909891720541372436),(2076,262470492037476332790507159556),(2077,1000352269719158943043713048608),(2078,99135754568063921825587268),(2079,1022632168259496368033604354070),(2080,999917878961954963),(2081,3984960646211910934569),(2087,68725181423645),(2090,118211661512887),(2095,119687567288493311217205314),(2099,1022421581635739802),(2102,14497013896),(2103,118210252169382),(2106,1108016365720846471),(2114,1761416),(2115,229256698241084),(2120,1724914395572043824),(2124,14093884496543895789647),(2125,12618144960200965808201),(2130,115461003124883),(2131,117110270566547),(2132,107598235323386772274356229),(2135,262474118076930293647676858374),(2139,990910679572619397),(2141,58488607987598038720289831629701349408),(2142,13208422760010325221414),(2153,140202833838225),(2156,14093884496544365289527),(2161,14905446623357811671084),(2163,123708548235409),(2164,1148524020133937302),(2165,16644235396),(2166,10920940892388331790341),(2175,140203236565190),(2177,139103590449316),(2179,243207025671061508),(2181,1711436583045472316),(2183,208915598770227),(2184,936859236566106183),(2190,1639370194458026028),(2192,140203236565158),(2194,108202919607636518030991401),(2204,229254953082953),(2221,1711436585125814325),(2226,1540278906215915527),(2232,792729751416569992),(2237,9335043388883439165585),(2252,122055858176063),(2256,123708548235399),(2257,122060555919507),(2262,67102135280663800927461526),(2271,1117016417478754461),(2274,140202833838296),(2275,74961592098329422049026198),(2277,1148554259522584733),(2279,194070580994121),(2280,255044968012293734397450125334),(2289,3837386693624382267465),(2291,1148555360577765478),(2293,125907840344228),(2302,1139547060267884750),(2304,136353938473092),(2306,188029843783767),(2313,209463274037270),(2314,4686035998007800332310),(2316,136354542837886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28be0ae81310e55 0x5f2516c0811459 0x2f5c005417d8266 0x236c0b485b702a2) (w 0x2e2c1b1839d015e 0x5460078b830232 0x2c444085b70559 0x466007811909b2)) (q (w 0x13142e0847308c9 0x542de42ad8b1e 0x57c3558c2f11fa 0xfa422540158e1a) (w 0x6443bf43e9888a 0xe402283d50406 0x13f41ec8ae9087a 0xfa4204852b0226))) (q (q (w 0x1b2c2c5858f055a 0x3892022c00f021a 0x5445c1800b0b02 0x72410141138232) (w 0x151c334411980be 0x5460078091012e 0xde41da875f0c4d 0x5e451688ae8393)) (q (w 0x4341b8889c87ab 0x16060078820887b 0x1654260866f14f1 0x1d7e357870c8b7b) (w 0xe745c58a2f13cd 0x1dfe007810d113a 0x12fc2658665115d 0x7260e48cca8ccb)))) (q (q (q (w 0x1b0c60c8e27188d 0x9743224821801e 0x22760a487c884bb 0xbf247eced7137d) (w 0x3c1cb82310586 0x3c2dc8056945b 0x143437e887c80af 0x1fdc74c83d0945f)) (q (w 0x144c22f81209487 0xd8c0dc445f820e 0x195c74d8015006a 0x281422f89e91fa2) (w 0xd641e8401589f6 0x44c4b143598796 0x2fec34886028227 0xf2e32b8e590d56))) (q (q (w 0xbe42ef81d51459 0x3c84005403d807a 0x1a8c2b0445f98ea 0x317c1a484f316f6) (w 0x169c46f81070bb2 0x20421943498a6e 0x8ac628800a8867 0x9ec54c45df962a)) (q (w 0x14dc2d385de8d23 0x2c2cf84708bbf 0x175c4c784e509be 0x2ef443480c48baf) (w 0xa3e1479170818b 0x2f7a304c6090a55 0x157443e46ab801e 0x27a2292cefb0a4a))))) (q (q (q (q (w 0x23c0a7455d9cc2 0x1dbc26284cb0f26 0x222c5ba858f0b2a 0xcfc7d586d909ba) (w 0x15f42b5800a811f 0xcac19e8796829f 0x163e6d8887c8ad7 0x1e4e5fc84db1041)) (q (w 0x222c26087d10559 0x1b645d38b75176e 0x9bc7af44c18666 0x9be5de8ab30d6a) (w 0xe2636585a70711 0x2952118c00f0461 0x3c5e34821801e 0x292e0078bbe931f))) (q (q (w 0xd1a529c00f17e5 0x3c5334347801e 0x295e0078b6c94ab 0x345a52cc00f1a3d) (w 0x3c2374a61801e 0x22ee00788ba88df 0x342a533c00f1bb1 0x3c6574a7b801e)) (q (w 0x2ab60078cfa954f 0x3e9a558c00f1ef1 0x3c6934ab3801e 0x2af60078f9c956f) (w 0x3c9a55fc00f1f49 0x3c5684ac3801e 0x2b460078d32958f 0x24d21cbc00f072d)))) (q (q (q (w 0x3c8d64935801e 0x2b9e0078c8495ab 0xb32228c00f08a1 0x3c3df42cd801e) (w 0x2bbe007917a8f7f 0xe122ffc00f0bfd 0x3c5d54385801e 0x61e007818695f3)) (q (w 0x236a227c00f089d 0x3c08b48db801e 0x36600780d8822f 0x2f922a3c00f0a8d) (w 0x3c60c4afb801e 0x24ee007893a95fb 0x2f42121c00f0485 0x3c5fb4aff801e))) (q (q (w 0x22c600788b09607 0xe420f0c00f03c1 0x3c4cc4391801e 0x1af600786bc9333) (w 0xeba017c00f005d 0x3c56543af801e 0x184e00786129597 0x22da026c00f0099)) (q (w 0x3c3aa48b7801e 0x19a600786688eab 0x83a025c00f0095 0x3c3c1420f801e) (w 0x1f6600787d88f07 0xe4a2b2c00f0ac9 0x3c4464393801e 0x1c1e0078706911b)))))) (q (q (q (q (q (w 0x24f20ebc00f03ad 0x3c13c493d801e 0x2456007891484f3 0x11d2149c00f0525) (w 0x3c2454475801e 0x3e00789ca8917 0x20f24e5c6ab140d 0xf423b0c60b0ec2)) (q (w 0x9bc0b84b0581b2 0x144c2c5883684df 0x2c1e5c685cc906f 0x4345bd8fa304dd) (w 0x2ef429b90410d96 0x11ac4bd4b0f9f6a 0x2c763b989be962b 0x234458a8f411409))) (q (q (w 0x287650e8c6c963f 0x281a58fcb1f1639 0x2cae58f8b219dae 0x2812203c40712f5) (w 0x2874190833f1e92 0x3ac20388ed13d2 0x2c7c5038b2b137e 0x101e4b188d113e6)) (q (w 0x2a7c3b98ba5137d 0x2c545028fab110a 0x25ec4688425140e 0x3edc2768df6884b) (w 0x109c66948ed8a26 0x3edc7ed8a2f11da 0x27a258fc513137e 0x3ac0eb8b2ba012)))) (q (q (q (w 0x26b44688b1f09f6 0x240458241d792f6 0x144c7db842d145e 0x314c590490189da) (w 0x234448089e90332 0x26fa517ca050562 0x28145178b05a09e 0x258c203842503ae)) (q (w 0x231c1e341d791a2 0x93c5514407871a 0x33fc1b688af03da 0x162c50383bf191a) (w 0x9bc02b8aa7140a 0x41bc161840715ce 0x23441c684d720aa 0x6643a24057821a))) (q (q (w 0x9441248e9113d2 0x2b9c08a8a050642 0xe143b989bf01d6 0x75c08680570b02) (w 0x15e4bd88d113ba 0xcfc4b186f518d9 0x1b6429689bf11a2 0x5c502827f140e)) (q (w 0xe220ebc97b00ae 0x2f144de43898a6e 0x14dc2d381070b06 0xe240eb86c7002e) (w 0x5e4bd80570a5a 0xa02bc1770a0d 0xe15880e101ce 0x1f1c0e68a1f00ae))))) (q (q (q (q (w 0x281c1bc894b1682 0xcc44c985130f26 0x15e46881770562 0x5dc0ebcb971641) (w 0xe2402b8a048713 0xac418b405791a2 0x15c50e89be862f 0x15e00b88d10662)) (q (w 0x1e443a480031969 0x2e9c59d888b039a 0xe158833106f2 0x14dc2ef8ca523f9) (w 0x9ec1ef855c839b 0x5cc26f8a990a0a 0x1484457858906e2 0x16947ff87dd0bae))) (q (q (w 0x7345028003140e 0x3ac26787ad1602 0x264c289852d137e 0x14dc00b89ad11a2) (w 0xe4f9805713ba 0x144c27683051851 0xdc42308d8880af 0x27344688e6b178a)) (q (w 0x28142c58e9d00a2 0x144c7db8efb00ae 0x1e64365810d09da 0x2c8400189630af2) (w 0x131485d8d8480a3 0x2bdc206883f104e 0x18b40ce8809150e 0x15e7538eb307be)))) (q (q (q (w 0x182c03e879f0805 0xa74182c1ab107a 0x195c01e839d072e 0x11343e482ac807b) (w 0x2e3469a8b070b8e 0x27a2156c0eb02ee 0x264c379803d00ae 0x281c4df89f3135a)) (q (w 0x8ec010808e80af 0x15c5028cb70e8a 0x264c4fc8a07055a 0x26fc07581770662) (w 0x1b2c08688f1135a 0x5c4ee800312c6 0x2812010c8d100a2 0x1444df8021209e))) (q (q (w 0x1460e6802191a2 0x4a42d38e7b10a1 0x2e9c445876f0296 0x22bc0b985370662) (w 0x15e46889bf01d6 0x3f1c2318c8b13b5 0xf7402b8a070b4a 0x5c4708051140a)) (q (w 0x14dc0018963021a 0x2f1447640578042 0x41c29889011926 0x7245a089bf037e) (w 0xac43638513140e 0xdc43488c70811f 0x19dc7e189bf00a6 0x84198808f0f26))))))) (q (q (q (q (q (q (w 0x5c46889dd02ee 0x5dc0eb8a0480a7 0x14c18b88d113ba 0x16044b14053802e) (w 0x23b20a5c02100a6 0x240474e8bc50962 0xab44df85310f32 0x26b44fc8993140e)) (q (w 0x1b1c4ee88d1002e 0x258c086814b0042 0x3ac595405380a6 0x14c3c989bf12d2) (w 0x52c01089ad11a2 0x27e44c984c08043 0x52c4688177135a 0x8450289dd002e))) (q (q (w 0x845028b051642 0x13b4550402191a2 0x14e01080570d8e 0x281464991fd0bbd) (w 0x222c59e8ba7037e 0x133c3d28749143e 0x281c1588053137e 0x15c2c0839912c6)) (q (w 0x8446880170662 0x15e1ee802080a7 0x3d0450385a5161d 0x15c4df8051140a) (w 0x84468800312c6 0x15d48fe400380a6 0x14600180210bbe 0x27a41ec81911cbd)))) (q (q (q (w 0x3ac43183f31666 0x27f45bd89bf10fa 0x1b644b1810d00ae 0x234419889ad11d6) (w 0x5c02980210a6e 0x14450280030d8e 0x5c1cc8a06802f 0xe05980210006)) (q (w 0x2a746f18afb1bc1 0x1b1c29c8107178a 0x378c0c5401791de 0x87c7c68e430d62) (w 0x14ac5de816a8043 0x14608384f50262 0x41c8428c2b0e55 0xf0a029c6a90d4e))) (q (q (w 0x29dc22640579042 0x2e6450a414ba132 0x144457858b0996 0x4214029872b0102) (w 0x26b40018681140a 0x7262658b728317 0x20402888af0b16 0xc8484280530e56)) (q (w 0x231c0c58371077e 0xc3408a050db2 0xe4c5034053935a 0x25ec00188c700a6) (w 0x1a8c356860880a7 0x195c6618d4310fa 0xd6c7a28b831276 0x15ac08c85288317))))) (q (q (q (q (w 0x34d43c686fb059e 0x1ecc3db8a871442 0xf6c17441198c62 0x132c03286311bfa) (w 0x2d7488e8a24839b 0x18c403284cb039a 0x350c8e341cd8db2 0x2edc2c5866883af)) (q (w 0x3a641df832106ae 0x734457817b0556 0x1e6c39a877110aa 0x205c1b8837d0e8e) (w 0x97c3d48fd50232 0x5044fc89930562 0x25ec2358a050db2 0x22bc19081c88233))) (q (q (w 0x350c5538293077e 0x9bc16182c50b16 0x258c1c684d720de 0x11ac50286d90232) (w 0x25ec4d689f3020e 0x14c44df80530006 0xc4bd89cb095e 0x4661bc8d7a80a7)) (q (w 0x16dc4f3862d13bd 0x1dfc01e8dcb13d2 0x1f9c08c89630d96 0x209c4148791150e) (w 0x2e0c33285cd105e 0x26b44f9851307aa 0x14c44df8053140e 0x1caa01ec1070006)))) (q (q (q (w 0x28542c589e700a2 0x21fc365843d148a 0xccc6608ba712c6 0xc289803d140a) (w 0x14c44df8a0700a6 0x350c23d8d90807b 0x8c4057816b0b16 0x13d409b81310fa6)) (q (w 0x265413d82830322 0x1b403b82050406 0x2c3408e88af00b6 0x1e3441588971fc6) (w 0x1ee43c8866f0ce2 0xde459e82b50f6e 0x41c00181c70562 0x18c44c989f9140e))) (q (q (w 0x209c3718d348233 0xa240bc8fe3105e 0x44a0e4c63100ca 0x72445780030232) (w 0x81402f85288227 0xeb44c581c30f2e 0x11438c837106ea 0x291454f87e706f6)) (q (w 0x22143e8878b0e92 0x394076888b10fe 0x13045d3814b12c6 0xccc36c8cc1123e) (w 0x7244578113140a 0x14c44df803d0c62 0xc4fc89930a26 0x27cc5038053135a)))))) (q (q (q (q (q (w 0x114443e403d895e 0x1b0c5fc8b831dea 0x28cc2ad8ade808b 0x20bc4138cc9047a) (w 0x247c07682b10666 0x1e3c03780c48227 0x2f544468a1102a2 0x279c4b140c58b72)) (q (w 0x3144578fe30226 0x1443958045140a 0x144c08385b917aa 0x14c4d6800313f2) (w 0x14c44df803d0d86 0x1fdc74c8994808b 0x1440e488af018b 0x27cc00181070b72))) (q (q (w 0x14601e86c3135a 0x14c0228531137e 0x28cc0c989b2808b 0x444395811e8233) (w 0xf436181070b72 0x23f401e4045808a 0x14c0288044807b 0x195201ec9dd007a)) (q (w 0x11629c84d1083a 0xf662680b30079 0x5640b580a31a85 0x19741a382311f62) (w 0x4dc0988d250d66 0x1cac039808109ea 0xf44bd86c7023a 0x42ba028c1070006)))) (q (q (q (w 0x4b459e8d470082 0x1f443c88a450772 0x19942e6882f104a 0x23c5c1832f0646) (w 0xde46608a0507aa 0xc4fc8513140e 0x26b402882b10c1a 0x26fc01e858112c6)) (q (w 0x44c7f140538a62 0x18dc01d8726811f 0x1f9417a8445088e 0x10046be85ed0f66) (w 0x1ecc313403b87b2 0xea059c91f0ab6 0x44843058409037e 0x1e3c1288249097e))) (q (q (w 0x2844180829b13d2 0x245c1b880b30102 0x23c457843302a2 0x22341188a05123e) (w 0x16e45ea897116c6 0x264c28980530cee 0x144306800313f2 0x16044b189ad13ba)) (q (w 0xee29889bf007a 0x1462ad8af513d1 0xee083803b095d 0x27a46d98345115d) (w 0x3d145c1818b10fa 0x14e083803d0006 0x225c0ff825d1a25 0x1edc3c885950f1a))))) (q (q (q (q (w 0xb5c594862716ca 0x1bdc324860b0322 0x28846be86fb138e 0x1b6415887a915c2) (w 0x2e241338d12811f 0x17a404787b31122 0x41c0eb408f8c1a 0x1fec6fe8a248167)) (q (w 0xdf43cd80b308f6 0x1434047837106fe 0x194265834513d2 0x1b1c4fc89930a26) (w 0xc4ee89ad007a 0xec15887a9137e 0x3852047ca050db2 0x2cc1c88821012e))) (q (q (w 0xd1c524411390fa 0x138c04c8e29018a 0x4b60838db30226 0x17a408a88b9068d) (w 0x4540478962822b 0x4b4457834513d2 0xf429889bf00a6 0x281c01d89dd135a)) (q (w 0x26fa08ac0030d56 0x14e0018f2500a6 0x13b45698efb00f5 0x275203dc6c7178a) (w 0x26471480c9068e 0x12140898ab109c6 0x3260838db30556 0x1ec064808f115d)))) (q (q (q (w 0x45472d896300a6 0xf400186ab140e 0x41c01d89dd135a 0x27a435b801480a7) (w 0x14c4bd803b007a 0xc79289bf0de6 0xec289803e802b 0x5401fc9dd135a)) (q (w 0x25ec0018f25137e 0x14c403d401580a6 0x181c396407b820e 0x23ac50380c50b72) (w 0x41c001803d05ce 0x7f4223408f92f6 0x10241ec84bf07d2 0x285c295860b0d32))) (q (q (w 0x154427981350cb6 0x27e46a1887d059a 0x196478040c984f6 0x1c52064c27b0192) (w 0xa8c33688db0b16 0x196427186990d1e 0x32414283710166 0x41c36386d9089a)) (q (w 0x209c3f2850d01ca 0x23c4b18af51122 0x247c1998a97115e 0x1ec4df89dd12f6) (w 0x2ce01e8a050006 0x16e4064c3a1001d 0x23c4b180b3140e 0xfc54b89e9115e)))))))) (q (q (q (q (q (q (q (w 0x2814199807b137e 0xc029897b002a 0xec4ee89ad007a 0x237c21391be802b) (w 0x5401e80030692 0xc00b803c8007 0x108429c80208007 0x263c14c8056802b)) (q (w 0xee69089548043 0xf6237810b1df5 0x237c65185830d09 0x14e198894a807f) (w 0x89414e865b0609 0x6bc34d8b6480af 0x257447589f480f7 0xe7068002811f))) (q (q (w 0x126a059c1330461 0x2ca051c0a30cce 0x22644ca84b9015a 0x136405888811c82) (w 0x3c848e340ad8cf2 0x389c71986128167 0x4563df8a648227 0x1d74378824f06cd)) (q (w 0x3b4a096cb35182a 0x3c840c0414b873a 0x1c20c0c6c50742 0x44a038c4e70552) (w 0x12d40fb41138afe 0x9040de418b9696 0xac40e38c0e835f 0x72658a8a04837b)))) (q (q (q (w 0x263c010828d068d 0x164c90986fa8043 0x281c36c8003139e 0x75e4638acf039b) (w 0xe4a0fecf390241 0x4854503421f918e 0x7240eb897a8477 0x93e0de896283af)) (q (w 0x162c2c98533140d 0x103c74b824e84bf 0x164c12f8a0713e6 0x93e00189cf0b16) (w 0x234445781751cc9 0x5d656785b10556 0x22ba133c2ab130d 0x258c3f482671462))) (q (q (w 0x18c42fb81bd102a 0xc4e789ad081e 0x18c42758eae837b 0x2ab44f9426f881e) (w 0x93c0e68acf037a 0xd444df41bd935a 0x258c13d904f13fe 0x16c474b8acf11a2)) (q (w 0x19b412f89f3037a 0x281c2c583950e4a 0x6f600189cf0b26 0xe545338e331b25) (w 0x273c0ba81cc849f 0x4820bac1bd0006 0x49c03f81bda1d6 0x7240ba81d6839b))))) (q (q (q (q (w 0x20443d417592f6 0x97e395811c83af 0x132c105c20b115d 0x1bec444882b0b86) (w 0x2b3c50385930db2 0xc4e789ad118e 0x25ec0ba80f30392 0xa14042811c850b)) (q (w 0x2bba142c17501e6 0x71c03d428d90f6 0x1ee158840f0c62 0x9be265806504dd) (w 0x29145bb82091f31 0x222c43f87910e92 0x2d6c38a42938df6 0x164c36c82928533))) (q (q (w 0x3d44fc8993140e 0x273c2358a0501ee 0x162c13742938006 0x22bc18a89f302da) (w 0x29541558aa7155a 0x3cc1498acf072a 0xa4e00189cf135a 0xa76207863116c1)) (q (w 0xab64bd8e8b1409 0x217c119830d0e8d 0x201433983850aaa 0x113426284eb13e6) (w 0x285471086f91406 0x21fc4448a451056 0x164c15686d90df6 0x3cc4fc8993140e)))) (q (q (q (w 0x258c00189cf135a 0x25ec0ba82850526 0xb0e13789f2856b 0x1c8c1de88af0b16) (w 0x1b141c782670d5e 0xa4c4b182b521d2 0x25ec00189cf135a 0x99e142817501e6)) (q (w 0x10dc0358a5b0399 0xb4a149c003139e 0xac407a820902fe 0x7362a181cc82ff) (w 0x26fc280804316fd 0x2a7c37c817f039a 0x1e443a48a1b148a 0x1bec445887f110a))) (q (q (w 0x281c2c982930db2 0x5d400189cf13f2 0x2e20bfc267050a 0xa5418a8a730176) (w 0x239452a82ab154e 0x3cc133817f159e 0x19a205cc97b02ea 0x29d45014175a1d6)) (q (w 0x387a0bfc5930996 0x5fc0bd83e30c8a 0x26741bf879b0eea 0x164c4d689f90e86) (w 0x27920bfca070db2 0x132c1378a0314ee 0x1ed43ac42678b26 0x199450142858932)))))) (q (q (q (q (q (w 0x26fc19f88d10eba 0xdc450a88951056 0xc844bd88c7077e 0x2c5450285930172) (w 0x273c50389ad0e06 0xe341df42938006 0x25ec1498963118e 0x99a149c0b90642)) (q (w 0x2b0c4578c5b093a 0x1b6461081e1018a 0x7864d6846b140a 0xaac6d880971585) (w 0x53c24e8267115e 0x1e74079886703c2 0xcf414288d102fe 0x281436c833f0656))) (q (q (w 0x27e438189bf08d6 0x26b405c832112f6 0xa4c00189cf140e 0xaac0be8aa682ff) (w 0xe3408282f9077e 0xab419f88d102fb 0xc844bd817f12c6 0x23946a0417f8172)) (q (w 0x25ec0018a050bfa 0x7860bf80b90642 0xe5435e85e1158d 0xb0c45742678b16) (w 0x99c66c8909155a 0x78419f88d1043e 0xc4e789ad02fe 0x5fe05c832112f6)))) (q (q (q (w 0x8641b881bf16c9 0xc844638085077e 0x164c4bd80b902fe 0x72436c8003139e) (w 0x1d240a141e18562 0x28fc40684c90ff6 0x2f642808a890e96 0x98c0e2817b0f8a)) (q (w 0x5fc4c981cd137e 0xac436c8593067e 0xa143cd87750f2e 0xc4e78a0703c2) (w 0x72419589f9067a 0x5f44b141438172 0xcfc46883210286 0x50e4bd80b90392))) (q (q (w 0xe047198d0513d1 0x4cc83389f314b2 0x93c15082950bc2 0x27e466c86bd072a) (w 0x2be44b1821f0e22 0xcfc468814312f6 0x2e4190817f0392 0x5dc54980528173)) (q (w 0x39c36f90388287 0x141c6e288e3098a 0x5dc19880530286 0x3dc07a83790b26) (w 0x2eb41db4143946a 0x6c223417b82f2 0x13ac3d287e305a2 0x3c5c409401b881e))))) (q (q (q (q (w 0x3e43f6417d8562 0x1e144298637088a 0x1894204817d03a2 0x8440c8801b13e6) (w 0x143c1ec84050bda 0x9b404884bf09de 0xa3c63b8a11074a 0x204146822d04ae)) (q (w 0x22bc1548aef0866 0xac4173859302f6 0x3d4079806b06f2 0x17f42bf8a3501ee) (w 0x26b40a188d1140a 0x273c2df899313f2 0x281c05c83a70006 0x204c14090ae8037))) (q (q (w 0x1f443c884eb0772 0x5e41db882f104a 0x1d743958a11115e 0xc8419783231842) (w 0x3dc1bc85930036 0x28142fe857f146a 0x27e44d6814311a2 0x2e400189cf1326)) (q (w 0x6e47e8401b940e 0x2bbc74c86cd044a 0xeda07cc11d0afe 0x27cc07c88af054a) (w 0x50c468801b09fe 0x264c4d68a3501e6 0xde44e7859313f2 0x28142fe8a070172)))) (q (q (q (w 0x303438d401b8006 0x1043708a450e6e 0x1f1c0cf819d01c2 0x141c45587c11b8a) (w 0x5dc1988053159a 0x2342020c3790562 0x63c4f480410bfe 0x264c50285fd0036)) (q (w 0x281c2c980b913f2 0x190200dc003139e 0x28d465a82d301ee 0x39ac44b84910e92) (w 0xde400d83331e3e 0x281c2c980b90562 0x114a00dc003139e 0x1b240ee82ff0e76))) (q (q (w 0x20941db820a8083 0x26b4503859309d6 0x2e4082804113e6 0x6c4b18003139e) (w 0x414853825e80a7 0x194265829c81f3 0x26b42c984ea82f7 0x5f65038003139e)) (q (w 0x24e46988cf908c9 0x5dc3e3882508e6 0xedc5488a5c82ff 0x7268838876838b) (w 0x3a240e484110a2d 0x286c4a087490032 0x5fc761882f0fa2 0xcc44c989f90036))))))) (q (q (q (q (q (q (w 0x2e40bb89ad00a6 0xc4e78a070b26 0x7260f380588033 0x524335870513d1) (w 0xc0c094813b037e 0x13c416280df0a1e 0x640e483d1019e 0x28144df849509b6)) (q (w 0x27cc36485d309ba 0x9ec1ba878b104e 0xdc40c581770776 0x3b0c41787d11eaa) (w 0x264c4fc817f02fa 0x22bc00d8963020a 0x26b40298331038a 0x281c05c89cf0b26))) (q (q (w 0xf4200cc0030b7e 0x17a41e2866b061e 0x1dc03686571d36 0xdc40c580190d9a) (w 0x3b0c41787d11eaa 0x27cc36481c5115e 0x2814082817f02fa 0xcc42e984dd137e)) (q (w 0x164c4fc899302ee 0x26b400d8963140e 0x14c2df8003139e 0x286c90240198172) (w 0x5f603b855e8293 0x21f20c5c57f030d 0x53a056cabb015a 0xa8c5a481cd9bd2)))) (q (q (q (w 0x281450a8371015a 0xf440488c150316 0x2344853817d0392 0x4140a48a45115e) (w 0x14c0e2801b12c6 0xe9c2c98019135a 0xc4e78a070172 0x10443ab891e815b)) (q (w 0x26fc035823b0756 0xc4e789ad0036 0x163a0a4c0b9140e 0x30545a482a31576) (w 0x21fc5d38a048393 0x23440a480ad0316 0x26b402981c5115e 0x6400189cf0b26))) (q (q (w 0x6c4b180b9140e 0x5261ce89f0815b 0x7220c5c57f15dd 0x72605c83a7039a) (w 0x8c4055813302d1 0x24404b8995072e 0x5f40a4818b0392 0x103c1d589bf214e)) (q (w 0x22bc08280ad13e6 0x258c5038593038a 0xc4e789ad0036 0x234405c80530b7e) (w 0xa2406040ad8032 0x1942658179076e 0x61c0af88af0112 0x6c4b18a070b26))))) (q (q (q (q (w 0x273c1908053135a 0xccc50285fd0afe 0x234400180b9015a 0x5e40bd40c18032) (w 0x22c41ce887a8293 0x574099818b02fa 0x17f42bf81051842 0x3044f98149115e)) (q (w 0x2b41908333140a 0x26b4029801911a2 0x281c2c980b90b7e 0x6c4b18003139e) (w 0x21400d82148033 0xa2460840538032 0x2b619881770b26 0x2b4060cb39115d))) (q (q (w 0x273c50385d314b6 0x14c00c84370006 0x6c4b181050172 0x2b6752811e80a7) (w 0x10dc4df8a5b214e 0x10c48f4187820a 0x1ac1d583330476 0x273c02988d1030e)) (q (w 0x6c4b18a070006 0x2c4a00cc0b90032 0x3bbc118887d062a 0x2bf4559838b0d4e) (w 0x3b1c71386e714ca 0x3bbc670882e8037 0x10e00d84db1fc6 0x2e419881770032)))) (q (q (q (w 0x2b7a029c9ad0b16 0x28cc4c08f7301ce 0x1b7456287d10e7e 0xa1c140882f104e) (w 0x28144878fe316ea 0x5dc4fc899300a6 0x163405c89630662 0x132c00189cf0b22)) (q (w 0xac6d64053935a 0x22dc26c80b10057 0xaa4713801b09b6 0x22bc2c581410032) (w 0x273c25489bf00a6 0x25441940e78006 0x9543248a228317 0x1e404981a9097e))) (q (q (w 0x2bc09e823080f3 0xf340b8816d10fa 0x74626c895e839b 0x2242e68a630299) (w 0x58472080c3097e 0x1aa453040c38252 0x5bc118831f02c3 0x74443e86ed0186)) (q (w 0x62c03c8547039a 0xaa450280810282 0x5343b583b480f3 0x5ac04483710252) (w 0x1be055806f02e2 0x8c443e809b1065 0x5b405781390276 0x22604083cd02e2)))))) (q (q (q (q (q (w 0xdc454089230da1 0x43ac03783d10112 0x28141b482a900f2 0x14c457808101ce) (w 0x50400c83a70b16 0x26fc158833102ee 0x273c05c89630952 0x29f45d740538006)) (q (w 0x389c719801b09b6 0x1d2465e902c80df 0x3d407b82ed046a 0x2ebc60884f7105e) (w 0x1bc5028e4d1cca 0x644fc899300a6 0x26fc158833102ee 0x273c05c89630952))) (q (q (w 0xa8c01540538006 0x136c45b84d90162 0x389c021801b115e 0x1ea4411402b937e) (w 0xddc3a886d716ea 0x1f043fe89f306e2 0x644fc89931536 0x5dc00189cf135a)) (q (w 0x281405c82b10662 0x28fc44e891c8087 0x21f423d905f0f42 0x4a408e817d0276) (w 0x27e44c983cd02da 0x162c05c833102ee 0xc4e785910b1a 0x65c281409b81e6)))) (q (q (q (w 0x2a0436882330dba 0x26c1b885471686 0x2a5c457804301ea 0x16342c8802b140a) (w 0x644fc89930b16 0xac419881770282 0x273c4d689630952 0xae05c80530006)) (q (w 0x3d41bb81970a79 0x2ebc27b86dd105e 0x281461d8e4d1cca 0x26fc029802b00de) (w 0x644fc89630952 0xcc40bb8003139e 0xfec01b402b8172 0x38cc41c80a1137e))) (q (q (w 0x6a44f98e970b16 0x24f40df81dd00fa 0x10e0828a83128a 0x2bfc1138557027d) (w 0xe84082816d000e 0xf441628a84800f 0x22bc0b880ab000e 0x4141d08141152e)) (q (w 0x64198802b0086 0xc4e789ad0172 0x96c1418222800f 0x30ec5d78c110dba) (w 0x1c2c5806f140a 0xb9c02184a9137e 0x6438889f90056 0x5dc00189cf135a))))) (q (q (q (q (w 0x2a3a003c0b90662 0x1dc875402b82ee 0x1be7d9812700a7 0xeea04dc1130bf9) (w 0x2861998f731572 0x28fc07890010001 0x2b8465a8b770046 0x1f1c3e48a1f1436)) (q (w 0x1e843ad87810142 0x16442c6833320be 0x1cfc0d18a328003 0x209c325864f0f22) (w 0xccc49c8a23105e 0x30e0408a108047 0x2ddc4b08cbb1425 0x20943a48a1b196a))) (q (q (w 0x22bc00085cb105e 0xd0433280230186 0x644fc899309f6 0xccc00388d1135a) (w 0x605c8003139e 0x171a011c0510171 0x459449c87c520be 0x247c0118811104e)) (q (w 0x27e44c98001137e 0x2e400189cf135a 0x8e1998a968003 0x32d45bb86411965) (w 0x287c57087db138a 0xac481d87c70f92 0xdc40ba40e78666 0x2c40f9831d1102)))) (q (q (q (w 0x24e443e882f09b2 0x8c45787a108f6 0x264c2c5858d0b22 0x13ec0738341135a) (w 0x234404d8a050002 0x2e400389630032 0x8e4fc8003139e 0x3cc04c8b3f0189)) (q (w 0x12741f1887d029e 0x3dc320873e81e3 0x24e473284f7104e 0x24bc45780f10f42) (w 0xd040738023038a 0x26b44fc899309f6 0x26c50280010666 0x644e7800711a2))) (q (q (w 0x8e05c89630006 0x22bc09380530241 0x4011854f152e 0x6404d8a050666) (w 0x1c46885bf135a 0x605c89630006 0x468c4588db1029d 0x8e0a880c517aa)) (q (w 0x22bc03b80910391 0x234405c811302f2 0x56a029c019000e 0x4c471980990afa) (w 0x14c87589950046 0x1c46880190fee 0x4011c179115e 0x153c03740538172))))))))) (q (q (q (q (q (q (q (q (w 0x40bc88af00a6 0x62df80030172 0x2029c57f0229 0x1be00388d101f2) (w 0x5c43a980a9017d 0x71452e858b0f9a 0x26e03284cb0512 0x27440be80990391)) (q (w 0x414853809b115e 0x281419989ad0742 0x1c468800100a6 0x14e05c806f0032) (w 0x44d680430031 0x14c4df806b0666 0x10e05c8003139e 0x96c14181990905))) (q (q (w 0x2ebc60884f7104e 0x1be03583330b8e 0x22bc037858b0191 0x1ac1998043152e) (w 0x2e400c8053137e 0x234400189cf135a 0x8c021c001000e 0x66426340238172)) (q (w 0x15644f480539792 0x56c58b848f03da 0x47c0be8131058a 0xccc01189bf0a9e) (w 0x138c5028c011c52 0x274406187830132 0x22bc1d0810518aa 0x2344000804302f2)))) (q (q (q (w 0x642df89ad000e 0x22da000c0030172 0x19f426880079772 0x2d0a00dc01b09b6) (w 0x1e8456288010dba 0x200451f87c08047 0x1f24570823d0e1e 0x24c482f87a10142)) (q (w 0x16442c683310562 0x22bc03c81bc8087 0x273c4fc89930086 0x63c4f4800312c6) (w 0x6c50280b90662 0x42a1861f1c66 0x38409740438032 0x1d243b782d5029a))) (q (q (w 0x2343b382c91116 0xac401188010c96 0x2d3203cc3770662 0x1e4046c23d050e) (w 0xcc87540798562 0x139c59c80cd1312 0x27ca050c8af0552 0x287c071879b1c76)) (q (w 0x6740cf86dd0e6e 0x3d407b87c7037e 0x3d543688a811686 0x16fc4fc89930f82) (w 0x258c1588003139e 0x2344198818f13d2 0x38cc00d8a050172 0x6400085430c3e))))) (q (q (q (q (w 0x102451f851e8153 0x1bec32a819f10fe 0x154436d8de316a6 0xac400189cf1326) (w 0x63c4f4854312c6 0x2fe05c83310002 0x27cc38780e114d5 0x1d443c887490e7e)) (q (w 0x1724376882f104e 0x1e424e84c310fa 0x27e44c98797017e 0xac400189cf0032) (w 0x187c198818f13d2 0xdc450280010a86 0x2e44b1837306ee 0x2e44b182b1011a))) (q (q (w 0x10c05480a1140a 0x187c719801b06d2 0x6405c83a7010a 0x6e46880010a86) (w 0xa244578083024d 0x2e4468801b040e 0x27a42a189630562 0x117200dc001031e)) (q (w 0x378c875807f07ea 0x6400d83410242 0x115200dc0010a86 0x48443e90eb07ea) (w 0x22bc4688b370682 0x150c00d817902ee 0x6e00080190172 0x884442847d0b35)))) (q (q (q (w 0xeec2e683730942 0xccc3e488271ee6 0x10e2c8858d00d6 0x28845c9855b1345) (w 0x171a03cc91f01da 0x264c03c88270086 0xac4000843713f2 0x26fc03580b912c6)) (q (w 0x10e00189cf0036 0xa6c07e85470111 0x1c6273808300e2 0x1f8428d824d0831) (w 0x1f6c7d98f9f01e6 0x264c2c5859100e2 0xc5c48f80190b7e 0x10c0bc88af0bfa))) (q (q (w 0x1ac03c88110f66 0x258c158801b137e 0xc4e78001086e 0x31ac28c40718172) (w 0x20c03c881100e2 0x1ac0218179115e 0x258c158801b137e 0x10dc00189cf0172)) (q (w 0x2264091401b8002 0xc042820f086a 0x42a180190036 0x139c1fa89888087) (w 0x22bc041906c80e3 0xcc451987c90c22 0x66405c854311a2 0x40c789e90086)))))) (q (q (q (q (q (w 0x6400d889b140a 0x6c00084fb030e 0x6c47c80008087 0x154c34e807880ff) (w 0x22bc52e87c9100e 0x162c2c68591001e 0x23441998001086e 0x26fc035807f209e)) (q (w 0xc4e780b90086 0x3e00d80190742 0x14422b88112409 0x2641518b49091e) (w 0x22bc04189d10196 0x378c007806f02f2 0xe9c1d0810518aa 0x17f400c801b0002))) (q (q (w 0x1ac03f904f11a2 0x273c05c8043137e 0x14fc0de40018006 0x1d82007c9dd0b46) (w 0xb642f889e90022 0x2034401874910d6 0x26fc0758c9f174a 0xac450386d9001e)) (q (w 0xc844a88a0512c6 0xdb4124825111a2 0xf2432883c70626 0x25ec00089dd118e) (w 0x844bd88c7159e 0x1f4875401192f6 0x28c33440198242 0x14fc090401b97d6)))) (q (q (q (w 0x2c944438f5c8043 0x1762021c53f1636 0x840b380b11092 0x13a415480811f96) (w 0x281c5cb8173115e 0x258c2848a050086 0x44ee853f0022 0x30547ae85d88043)) (q (w 0x14fc4168033094e 0x1caa019c80b0ae6 0xcc8758a1914de 0x234400089dd0a7e) (w 0x3d4c30540218042 0xf5c0d5865b03de 0x1be09a8abe80a3 0x21aa03fc5ad08be))) (q (q (w 0x1a3c40186491226 0x46fc2ea8bc90cfa 0x27a42f2862d00fe 0x27cc5ea823100a2) (w 0x16b47908ec7122a 0x27e44c9894d140e 0x3124468800113ba 0x258c1588011135a)) (q (w 0x273c01089bf00d6 0x7e44f440518006 0x43ac0818ae303de 0x24544f9805101e6) (w 0x253450385ad1d8e 0x27e400089dd1326 0x444d68003139e 0x14601089bf12c6))))) (q (q (q (q (w 0x17544468a2b0d2d 0x4c48d18bd502d6 0x1cac03980810236 0xac462488d100a2) (w 0x264c4a68a070b5a 0x258c008806b13f2 0x44ee8021137e 0x1464d68003139e)) (q (w 0x1448e28c8b237d 0x312450388d10b5a 0x844df806b129a 0x273c4fc8993135a) (w 0xac4001800113ba 0x27744a889630022 0x14fc68840118002 0x4400089dd0043))) (q (q (w 0x22661c801080a3 0xf7c316884519ed 0x6fc1cb810f13d2 0x1a9c3588b1105fa) (w 0x1e54468813101be 0x1444df806b0db2 0x27cc20782c500b6 0x22439580ff0082)) (q (w 0x26b400189cf0022 0x4400089dd2432 0x1524042906c8083 0x44ee80110082) (w 0x10620787768023 0x14659284a70ac5 0x22600089dd0a7e 0x1be253806f10f9)))) (q (q (q (w 0x8bc27e909b15d1 0x46fa046c40f08da 0x2864818577048e 0x281c4a685b112f5) (w 0x312446889f91326 0x1ac4b182b1135a 0xc4e78089137e 0xe5447280b28147)) (q (w 0xb1c6b840a98b5a 0x27a40cc900901ca 0x27e454d89f3165e 0xac44d683e100d6) (w 0x273c04489bf12c6 0x2ce05180110006 0x234405980f30151 0x1ac4b182b11892))) (q (q (w 0xc4e78089137e 0x2a6051800113ba 0x27cc020c6310081 0x167c25f80650512) (w 0x434c22f85dd115e 0x19f400340b38b5a 0x28405991bf0baa 0x234405180a912f6)) (q (w 0x2244df806b1892 0xc4e789630562 0x26b400089dd0022 0x14fc25489be800f) (w 0x44ee8003139e 0x273c25489bf00a2 0x44ee88d10006 0x315c3fc878880a3))))))) (q (q (q (q (q (q (w 0x129c4c6806e8143 0x2844f4810507f2 0x15cc4058a050666 0x26b4032853f0a12) (w 0x2be44bd80110512 0x1c00089dd00a2 0x2741cd815e80df 0x5c405a84bb07a2)) (q (w 0x2b5432d91a309aa 0x27a4082814b0b56 0x14457c897b103a 0x1ac003800113ba) (w 0x27cc318806f137e 0xc4e789ad0022 0x426c31c8e46813b 0x1f2450d8a210f5e))) (q (q (w 0x2741b883b30f8e 0x16ac0a58ad50466 0x264c40e8289093a 0x273c03583330db2) (w 0x14457c897b0006 0x26fc082800113ba 0x444f9863100de 0x2760038a07135a)) (q (w 0x2ffc50d87572001 0x26543f287e30072 0x6c1ec83fd0892 0x34c43e84df0cb2) (w 0x44318840f05ce 0x277400189cf135a 0x468c00381050002 0x1234723401b80a2)))) (q (q (q (w 0x28843d7909b06f6 0x1f2450d8a4509d6 0xe5c1d982330f8e 0x1ac19986d906e2) (w 0x30fc0c984808073 0x1e2c51088950c6a 0x11ec40c8811173a 0x264c2c584a71416)) (q (w 0x26fc03583330db2 0x26b4008863100de 0x2be44bd8003139e 0x1c00089dd00a2) (w 0x19404e801a8143 0x1ac40e803913d2 0x14457c897b0512 0x27e400189cf000e))) (q (q (w 0x1bc4df80a11326 0x27cc4d680110c62 0x293c102401b940e 0x1f443c582330766) (w 0x222c07280ed15aa 0x46fc5d3891f0296 0xccc08280a10036 0xa2403789bf00d6)) (q (w 0x273c4fc899300ca 0x14457c897b0006 0x281c003800113ba 0x26b400889f30c62) (w 0x429c0be8a188037 0x27740288007020a 0xa8c67940398002 0x468c166817d012e))))) (q (q (q (q (w 0x35f424d4097820a 0x282c04c86591022 0x27a404b858b094e 0x281401c89bf103a) (w 0x14457c897b0c7e 0x18c400189cf000e 0x13a44d6801113e6 0x44ee801b115e)) (q (w 0x2c444082cc8073 0x15dc8df8105094e 0x22bc2748039013b 0x44ee80510036) (w 0x135416d401b800e 0x202c01985d9025a 0x18fc0038af90a7e 0xc00089dd00a2))) (q (q (w 0x914121815e8073 0xf1432d86931472 0x1c08286c900a2 0x44ee84d508ce) (w 0x652050c01b0cf2 0x28e3198c5707be 0x17a445c80a115a9 0x1c08280510036)) (q (w 0xecc5558d128143 0x7dc6278b268153 0x19b4054837102e2 0x27a42f480a10566) (w 0xccc01c89bf0146 0x26b4032801b0d92 0x281445781050512 0x2be44bd80030c7e)))) (q (q (q (w 0x44ee801100a2 0x127a01cc007140e 0x6c4d6806f0dfa 0x277400884a70b42) (w 0x2dc4710406f8002 0x27a42f482b30cda 0x16ac03789bf0146 0x1b2436c83330b16)) (q (w 0xa244d680650036 0xc31f8a05115e 0x440288af912f6 0x1c503800113ba) (w 0x13f41ba8cda80df 0x8cc42183b31702 0x2b543e88a45153e 0x52c445887f110a))) (q (q (w 0x46fc5d389bf093a 0x41403780390ae6 0x27e44c988af0512 0x273c19989ad0022) (w 0xc31f8a050db2 0x14457c897b140e 0x1834003800113ba 0x594440401b8036)) (q (w 0x129c04c8f7b1692 0x18fc0038af9012e 0x6c274800300a2 0x13a404e800113ba) (w 0x44ee80510036 0x16b40c0401b800e 0x2774028801b000e 0x5cc5cb40078002)))))) (q (q (q (q (q (w 0x47ac33081b88037 0x2c0428285ef13d2 0x31ec2f18eff0f5a 0x129c4df83f101d6) (w 0x6c4bd8eb70112 0x22bc00380110562 0x281436c88d1067e 0xc00089dd0c7e)) (q (w 0x1c2a481fd140e 0x2772008c00113ba 0x6e00380011d6e 0x152400d8ca7094d) (w 0x44ee801109ca 0x20c4ab4011800e 0x44ee8011000e 0x44ee80070d76))) (q (q (w 0x1e15389768003 0x25f2008c2a712fd 0xa9c4b9401b854e 0x146153896c8073) (w 0x1514037c3c10241 0x28fc48c8c988113 0x96428b40978562 0x1314223409d8a32)) (q (w 0x163482f8ae900ce 0x209c5058a0d1fc6 0x1cbc3a787e51022 0x156c11e89b280cf) (w 0x3e7c3e2885d00ce 0x39419982b10f62 0x4643d9406781da 0x25c2e88f7d10b2)))) (q (q (q (w 0xac43d881c711e6 0x27ec48f80ed0666 0x70c2c88838812f 0x271c61f81930c72) (w 0x28845198bfd22b6 0x3b40728333150e 0x1cc2050c9fb123e 0x29747be83eb00d2)) (q (w 0x1f243d987890e9e 0x71c03c87370e5e 0x39419982b10f62 0x4144ae406981da) (w 0x1e64f7899b129a 0x27da051ca911fc5 0xd8c1e540a9956a 0x2ce32b857f1452))) (q (q (w 0x18ec31e8aa51b1d 0x2fe271800a8173 0x166433784150531 0x32e2c6892e8193) (w 0x460580891371 0x47f480508113 0xb545098b7681a7 0x3fa400040e18562)) (q (w 0x3dc3d280e081c7 0xccc51a84eb01ea 0x54c20785930056 0x6bc41e40e18006) (w 0x22940408e990552 0x27044128b95076e 0x28d407084eb01e6 0x38c4e1803b0b26))))) (q (q (q (q (w 0x54c605808901a6 0x22600084370006 0x8fc1be837f0515 0x9bc821880f08ee) (w 0x443780071616 0x1a1c00181530b26 0x6e2069c001054e 0x1814301824107fe)) (q (w 0x6c61e86570d4a 0x272200dc0011816 0x1ec1428ad706fa 0x209400d86d9138a) (w 0x253c275887f0f4a 0x151406980391582 0x442c9886f054e 0x14400181530002))) (q (q (w 0x38e200dc0890002 0x47c51e8511216e 0x3cc46680b30afe 0x34844ae8a350286) (w 0x6c04484371336 0x27bc2a2800302a6 0x23a03dc0011816 0x224605807b1a22)) (q (w 0x1ee00085450036 0x22e4b2857f0115 0x22c45e84eb02fd 0x2e40a484ff1336) (w 0xc0a985930c62 0x2042045c0011ece 0x22c1998b7f210e 0x6c044807b081e)))) (q (q (q (w 0xea03dc00302a6 0x22e60589b909fe 0x6c044800100f6 0x6e534800302a6) (w 0x6c03dcab50001 0x22663183d08037 0x6c52d86d50001 0x2ce656874c8037)) (q (w 0x6e00180010036 0x28042078067123d 0x4605801113ee 0x54c381806b1336) (w 0x228a033c01b0006 0x16342c88b090fd2 0x2f2474788031012 0x21bc01c840f0c5a))) (q (q (w 0x2ad403340399336 0x18c404b40678002 0x444fb8a01081e 0x1ac4cd80011816) (w 0x25e00181530e06 0x196444f8547122d 0x417c305826f0cb6 0x13f45fe819107b2)) (q (w 0x25c5708a8716ee 0x1ac62488bf000e 0x3cc3818039054e 0x44378a9b147e) (w 0x6c03382b107c2 0x2e64cd800302a6 0x1f94408846918f1 0x310445440d3881e)))))))) (q (q (q (q (w 0x2ff42b582cf20be 0x34c54380b90a02 0x21bc3188a9b147e 0x1ac4cd8001000e) (w 0xac4001815307c2 0x131a05cc01b00ce 0x2ff417482f303ea 0x417c2e0851514da)) (q (w 0x40ec3d987c50b1a 0x39439b83330f92 0xc244cd83e1123e 0x1ac05c82b100ce) (w 0x38600181530036 0x1fcc27e86db1c01 0x3842e184c50872 0x1ac48f87c50816))) (q (q (w 0x19c184899b0172 0xc0a9801b0562 0x11a482f40e1904e 0x247c3e280e10a2e) (w 0xc244cd80b900d6 0x54c00d82b100ce 0x38640887e50006 0x14544018d1910d5)) (q (w 0x10ec2e184fd0b16 0x7ec26340e3887e 0x17045748bfd088e 0x145c2c6859120be) (w 0x209c81d80e101c6 0x1f243d987e51022 0x25c35c81190fde 0x39439b8f9f0666)))) (q (w 0x247c3e2885907c2 0xc244cd80b900d6 0x54c00d82b100ce 0x460589ef0006) (w 0x12f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031669),(1,1761333),(3,16710983744),(4,77077064573568603063885876),(5,14631420108),(6,9408956473662612619316),(7,136353736818728),(8,139654687866944),(9,9408839363030676545588),(10,1148554259925229769),(11,136354945753289),(12,136353938481192),(13,688181),(15,16979255381),(16,15101239479),(17,1393940870750453483152542626525872306040176669),(18,126035128831250215664582700),(20,589330793846625478553500041268),(21,3579091736498079801373),(23,15101239453),(25,1117016416941482117),(28,616563052984853814335844720704),(29,136903425425462),(30,74356907868128919269032068),(31,8486515703683816808648),(32,255041945181172799619887079432),(33,140204377383125),(34,118211393167400),(35,15033172055),(36,104465886683271),(37,125904617898024),(38,9408776312635759067188),(40,136903425425472),(41,37782658488106155566866473),(42,8486502186286791057598),(43,76775276079243735311163432),(44,7305658333200229924999),(51,436889299720773672),(52,11419163621355654997148435288007565952130616729621),(53,8322211925),(55,1769512),(56,117111478427781),(57,9195020328),(58,959381083329708167),(60,4665328105118906682766302101643317),(61,2089013),(62,9195003944),(63,1148541614802837654),(64,9731907624),(66,13490004008),(67,7379346223155702169641),(68,8412688192242478792836),(69,5050844916272896769773550717902889),(70,11601851327384144250604490246502247942785698250758),(71,623991299749646355789112582185),(75,3763586204330698924085),(77,3854029236024747637688930442412049),(78,103366958029716175957671940),(80,4649875532691455666767905279395692480347676713),(81,1445708811599355921),(83,1117012568382734481),(84,136904633729126),(86,1117011468333793426),(89,16711860320),(92,436889300324769845),(93,1646727),(94,125906362728488),(95,119860794867857),(96,1117011468333793296),(97,119857304707112),(98,136349509370001),(100,572024229798273103),(101,4612122917624860868640),(105,69127887877493395652762625065727107138),(106,1270064574820999191),(107,127008962437172),(108,69823915677937673894011027),(109,8707894651364148551732),(110,9076816015442857910427),(119,1918587496001439842308),(132,12282159236),(136,1108007568621101203),(139,1040453574210543748),(140,1032552009625728505644163964969),(149,13208364209366676987945),(155,945858736622321811),(162,948327659004351385512732008535),(167,121510330744989),(168,9408839363030877872269),(169,1753174),(171,139100167577652),(176,1148539963522310316),(177,631424986422656504711611605132),(186,9150584964142362501252),(189,255044968012293730546609291281),(190,136349240926345),(193,15348159491519101042695),(194,26296830121038208045301764),(196,972894626695389236),(198,100609676443681),(199,15369674953),(208,10773132750418941878276),(210,10773348927599370608644),(211,95118829191208),(214,90718635196456),(216,125905155432488),(217,1139541562978214089),(218,1031422182813835316),(219,125905155432500),(221,1026915284114505769),(230,74961592089314525004873873),(231,15101288661),(232,7637870877608305197201),(233,2150158273491089243907087965470759),(234,100617059360808),(235,5152286701149666042906178862850088),(236,127005338427432),(237,100616522227752),(238,127005875298344),(239,127004801294376),(241,1139536611752910900),(244,819750800901324841),(245,1035927981531652137),(246,1035923583015108649),(248,1031448572635545640),(260,1720444882952609847),(261,136349508501520),(262,959353042360229940),(265,96768164659240),(267,91270472073256),(268,96768164429864),(269,136353871896708),(276,2064508),(277,1139534415481471191),(280,12483674284),(283,136905774383158),(284,114859759342613973703311405),(289,12819341489),(291,1117016417143218380),(297,9298230995219213844621),(302,4095636594410358448172),(303,10067525672),(305,314468810091766587698415312928),(312,76171071419347652396064904),(314,16711688264),(315,140202632142998),(316,9408879935013364596776),(319,1148544363917926600),(328,11879702568),(335,16845865012),(340,11879456808),(345,74357719596934553090506952),(349,8523413693781125963953),(350,12282388532),(351,12550823988),(352,12013690932),(357,4575283477618826264620),(366,103366039732276),(367,12617924660),(368,11946721332),(369,1148548762098712766),(370,12617809972),(373,631424986976031819071848169606),(375,8377402720568368475406257415856166),(379,3837386685926122905607),(380,104465886920854),(381,4989943235028163120981304092057673),(384,5111704550177276009940930406744200),(387,9076816019291618295955),(388,3210062261838185570311),(389,262462330902642123870004674578),(392,15385156547615750807578),(397,767554863178799545422083964932),(404,1148544913002537000),(406,1711436585125765149),(411,1148548762098589886),(413,1026935627428962436),(416,140202431127709),(417,208923115102330),(421,9408956496197231910951),(422,139100906020916),(423,37782879934618826499858473),(425,14228578388),(426,1581108),(428,972895730502123666),(430,103915459944500),(431,1139511322648936488),(432,139100905775156),(434,9150657026126594252839),(439,16710942792),(449,118210990096529),(451,15101141175),(459,12819292332),(460,140203236532439),(463,14430150861),(468,631423777755140872549398274111),(469,4685909891720541683777),(471,9335047911177784369204),(472,1148554259790749748),(475,12986944728737325260817),(482,1108012517295775942),(487,216060880781411),(488,9798992004),(489,1148553160883134559),(525,76473339781261803480842292),(529,1031448024156020882),(532,118761685901447),(534,1040450275608510599),(535,1035945575865450695),(536,963883583378350214),(544,1148543814162112713),(545,209465488793694),(551,1013423725679353992),(556,14429593735),(562,15053020595190753755202),(566,103064763508823717417771046),(568,9408875425917187055816),(570,1148538312039997492),(572,14496104464),(575,7383106617614956663347302594084884),(578,118757323317381),(579,15385070990219155111948),(580,136902688039057),(581,1148557008570081332),(584,38386973832974677137874972),(588,14093884498192760496175),(593,31133049917342388060495894),(595,136354543165644),(598,136354408931537),(601,9298185948227756982471),(603,1076479072627450006),(606,8781663611061588770958),(614,831925025839625061987854589985),(617,2924897),(624,140203236565127),(629,1860043277261791305),(636,15503982688),(639,314467903397401870129397424169),(646,127008962699471),(657,999917878962077846),(658,614092616393416745269033394326),(663,1148536116775346377),(666,16711950551),(669,38388006895679900658098205),(675,17114325164),(684,127008962617540),(685,15385147562958229348405),(688,1126023616599310493),(690,140204712927447),(691,140203706269875),(692,1139532216055480524),(694,881489780646695517812570234948),(695,123709353992393),(706,138552828133500),(718,1117016417613045964),(719,140203236532443),(727,631419243951203861272698716201),(730,140202162667718),(734,38387195238936259928244256),(738,12986944728737727643665),(743,14905446628856040898589),(755,38388006895679900658139191),(757,15436906723),(762,71939609626716073085943945),(764,119860593524838),(766,139104865665236),(771,9408879935012694573097),(775,123709689569484),(776,11806479192864413949969),(779,117111478468741),(780,127007486189734),(782,1022571721747150195295640870967),(783,972894631259349032),(784,110512731111464),(786,130857387475110),(788,1026939476592099475),(789,76169411036720840517574803),(794,89464347903048400192700433),(799,139104865755350),(801,38388006954235494054682697),(802,4095636594410358423596),(803,140202229817542),(809,1639370194458083372),(814,1108012517094187048),(817,13134568225872584286281),(818,74961444303641619443818536),(821,1031444175731146949),(825,1648378493358686254),(826,1648386740299874350),(834,8486484173537817460935),(836,1860096056034598999),(837,9298154414233064145051),(838,4612140917726900461600),(848,140203102232777),(859,9335092958719869878472),(861,17114603721),(870,9335079439119793856599),(882,4612235513112969191497),(884,4612172442924493283345),(885,314473646274736963220564008998),(887,1148555906574942260),(896,15975348768584748933125),(897,4685909891720541708343),(899,140204578758864),(900,1031427681042202664),(901,97864924012605),(905,15089999660526313381934),(907,38387896273750158727315488),(910,76774980764688875527520398),(911,12550701108),(921,1860020734655873062),(922,1751958533056086060),(923,1823994134176776196),(924,3318039),(926,117112082866309),(928,99135754568056224505733137),(931,1769972931565568044),(934,15034138720),(936,1148555359436914878),(938,89467262835410658824364040),(943,1139540462862303411),(945,139104060145843),(946,1031441426817859781),(948,3350811),(950,1860056471401119795),(953,1761493),(957,4095636594410358407207),(965,3547433),(968,3547447),(971,1783483730447679532),(974,1842030525603495980),(976,14942340130748496445506),(977,3837377677628564643848),(979,29319919505397767626555414),(980,4612235486722341052457),(981,3837386691975114579975),(984,463918594066366471),(989,1950092727203282982),(990,118760745205812),(993,257511175503540295367743766536),(994,14647097636781151133702),(1000,3547457),(1002,262473514794769751731304177668),(1003,125906363392052),(1004,1148513573027610664),(1007,31133566403654604560670725),(1011,3449161),(1012,3481929),(1013,3514697),(1016,936850986806395013),(1017,14610298737421724516418),(1018,229256362475570),(1019,1187975),(1021,4021840609816753848364),(1022,4611978784842451255318),(1024,14905446628856175190060),(1026,33551455035463848864268334),(1029,123709353918621),(1037,38388006895679902000357431),(1039,1031444175261040773),(1045,3514721),(1048,824250550828695592),(1050,38386604889082705694171191),(1051,118210788319304),(1052,255044968012293737145826770982),(1053,3416421),(1054,96768030212136),(1055,3481957),(1056,15034146912),(1060,1117016417478811854),(1061,8043708254428163350664),(1067,1148541614736203933),(1074,14020088513049668362285),(1076,1035942826683719814),(1078,99135754586083817758990406),(1079,16710942784),(1080,80273543823400),(1081,95116883034152),(1082,127008694149255),(1084,12617965620),(1086,136354073264332),(1089,125909182521477),(1091,123709756735701),(1094,12483698728),(1095,4686035980413466705949),(1100,136351724003460),(1104,3210048754887929675798),(1107,15235252276),(1109,38386863053417298511839264),(1112,12483698833),(1114,138003474981060),(1115,17114456236),(1117,140204712845364),(1120,1139540462594072733),(1121,108202661339699891323461673),(1124,8377266583734090169039231071543351),(1125,17114456239),(1127,123709488275613),(1129,314474552489409746191140593681),(1131,125905154768936),(1132,1148531717184864401),(1134,68626567846555880484360726887426089001),(1135,15101255878),(1139,1237124),(1140,100059853537332),(1141,4686035980413466746921),(1146,11007057972),(1147,10921148088757516550180),(1149,8117414167029220417588),(1151,100614239846440),(1152,1117019716550582485),(1154,123708950937735),(1155,1148544913942257870),(1157,125908511531141),(1158,1108012517294506024),(1160,973052910991602402545413726274),(1162,140203236532264),(1165,936860884424425617),(1166,1000352269719158940293994381341),(1167,562996687028002836),(1168,103363018915880),(1170,7969952816524184420392),(1171,1148541614467506228),(1172,14496604200),(1173,4645231385917422680247385985531936),(1174,8486322019207656554536),(1177,8744788131264694026292),(1178,1148513574035103796),(1179,1148557008301170740),(1180,1585320400316342304),(1183,1013430322749137040),(1184,11806488200064071442464),(1185,11806208971389616332832),(1187,14227914836),(1188,14497161256),(1189,96718751479049958212427805),(1192,15101141032),(1205,136902620020800),(1207,118761685393541),(1212,127005338173480),(1218,1032474032619023719060897677318),(1224,1108004270018969747),(1226,136349240836228),(1227,3726679198787596525600),(1228,990910679572594820),(1229,67),(1230,4685896380920115945494),(1236,14429937811),(1237,11806208965891655467037),(1239,436899197473046560),(1251,208915598368821),(1260,77078097838970447452274728),(1269,14056905430107952029764),(1277,3800484190580992712745),(1284,12986944728737727979552),(1285,1540287703718486089),(1286,1540287703919812687),(1287,119860794851473),(1290,1720444885033271358),(1292,123709353541768),(1295,3383607),(1296,3416445),(1297,4612172460518827065376),(1299,4686036004055785652256),(1302,1107986125325435030),(1307,1116968033194614833),(1309,138003475005653),(1311,14647106643980540108804),(1312,9408839395470833500310),(1313,10067525777),(1314,3383679),(1315,59485508650031222213458178638443257922),(1316,103364630306956),(1317,140204578291884),(1318,972894631594893445),(1320,135252212367412),(1321,103915527053364),(1323,139100905914420),(1325,14563311688),(1326,11806353092076122742801),(1327,14563409992),(1332,17046683732),(1336,311994441502525245713119985710),(1339,3137889),(1340,38387453493361538668937248),(1341,97868213100596),(1343,257522661627167865631792218134),(1347,3416405),(1349,9371648620261259255829),(1350,63145470000283397004500115044417675293),(1351,436900846740488224),(1354,240188780329896536974230421536),(1355,3578997148810605830161),(1357,31133049917338539434254358),(1359,3449173),(1364,14093884496543291547703),(1365,3137857),(1367,16577429556),(1370,2089209),(1371,1148515222295814196),(1373,923334691171475592),(1374,9335115471767049961629),(1376,16711876791),(1378,262470492037476332793191841836),(1380,12617670708),(1381,968384434159108228),(1384,1148557008100360244),(1385,14765711573),(1387,114860939934234693262360653),(1388,139102516387892),(1389,1139529467276443805),(1390,68916741666347340694356100),(1393,3800484190580992712726),(1394,17047396478),(1396,262470492295739760873408970758),(1397,136901949841555),(1398,105563250786368),(1399,1139531663682019473),(1400,14563328072),(1401,14295826504),(1402,15385615950513615413301),(1408,3514709),(1409,9408970011955728621740),(1412,3383655),(1420,17114800344),(1421,140202833805520),(1422,16644759636),(1425,74357461274956379047829637),(1426,123709555384525),(1435,972894631259349149),(1436,118760745910417),(1437,38388006751549868504137766),(1438,11437553318590417354790),(1440,38385793119740276106379296),(1441,4612235510912603635741),(1442,7084410009701508677684),(1447,1013431976714698953),(1451,123709958062225),(1452,3449175),(1455,31435650338658765257310216),(1458,38387896201690914952200230),(1459,130855843782823),(1463,3449129),(1465,4612235510914549940284),(1466,4612235510913610252320),(1468,17114259508),(1470,12282265652),(1471,1540300898059345990),(1473,139102919516317),(1474,139098758209588),(1475,120411020501149),(1479,4686022487209387999264),(1480,76774980764688875326193806),(1481,27985092676),(1482,1139547610292060360),(1485,3121495),(1486,3514711),(1487,4686035998007800332320),(1489,63145470000283397004486604245535563805),(1491,208915733127228),(1492,1031448024223228109),(1495,3579091724402914983968),(1499,4612235510914549776416),(1501,1139528367697264668),(1502,126457260597391),(1506,1108005919353659542),(1508,186923755413577),(1510,3121493),(1511,8191327264458080379030),(1517,9408879935014238273736),(1518,1878069772278210637),(1524,9298199470019674759340),(1527,126035128867289459990233148),(1533,139103590695076),(1535,229253879201812),(1537,11946795060),(1540,1135012671898640540),(1541,2040039),(1544,3579091724402780667936),(1545,1148553160883396798),(1549,1031448573777313925),(1550,4686035980413802307616),(1552,120958896808083),(1553,96718751479049957876768785),(1555,1031445275444158597),(1557,945853788819996819),(1558,1148553160883421371),(1560,3579028674008131698720),(1565,4612235510914549817373),(1566,16712122581),(1567,208915598630972),(1569,16711868599),(1571,1148554259388358860),(1573,8302030245798761529416),(1574,1843415),(1582,19647332212727234408218646),(1584,4686035991409455538205),(1586,4612172462718185971772),(1588,140202833805519),(1595,114360954527880),(1598,127008962355252),(1599,116010758881332),(1600,959349742952816692),(1604,4401597358545123315739618771132478),(1608,314470321470415540720478142508),(1616,14942785995908504469570),(1620,14497161349),(1622,2040033),(1628,127005875388591),(1638,140204511650014),(1639,15235055668),(1646,125906027847732),(1650,4612235513112969158716),(1651,4685968444013859553312),(1652,12282110085),(1653,9335025395928023670917),(1656,139654687866952),(1659,13208332683068834390054),(1664,1139534415280120018),(1666,125909249663177),(1667,118208037281844),(1668,140204712501300),(1671,118207835955252),(1672,1769655),(1673,1720444885033402430),(1674,8412688185643932762164),(1678,959351393092788276),(1680,2039991),(1681,14430150852),(1684,136903493189684),(1685,4686035998008270110752),(1686,572010485097414688),(1688,1585336894333083680),(1692,436900846605959188),(1694,108202698242201285109932073),(1695,15101231188),(1698,14610186140833836236816),(1700,16577232948),(1701,139099228053556),(1702,68916889244808477935108253),(1703,1031448572971753524),(1704,120960709206217),(1707,208915598368797),(1709,136353871487108),(1714,125909249400884),(1715,14161313844),(1716,102815344336948),(1717,124825428261902436262141993),(1721,229254953082957),(1722,208915598417979),(1723,1148547662855405744),(1724,13208337187768711176199),(1726,27986010197),(1741,108312969494662),(1743,1108012517094449353),(1748,76170591758970140204089500),(1752,113811265822860),(1759,14905446628855839596585),(1763,9408956488511255027847),(1765,1139547059999326365),(1766,1139540462862303419),(1768,9150557956290641444996),(1776,8523368657784785150088),(1777,136354073288905),(1778,8412688192243150422148),(1780,113809185407112),(1781,139103590383803),(1790,122408425186410819356295234),(1798,2040023),(1801,118211795820677),(1803,972891882211819653),(1804,13023869716791220813832),(1805,2576123542324171682469133957726216),(1809,1148556458747240655),(1810,990904630581108881),(1811,140204712829133),(1812,114360954527884),(1816,871608923411475773052359835680),(1817,140204377366732),(1818,107599010100150317097787465),(1821,11437445232199360462895),(1824,936845489248256133),(1829,139103590383780),(1830,1585320401457127453),(1832,6973306160707474538528),(1835,1139534415280120004),(1841,17114800353),(1842,436900846740176918),(1844,572025878461530172),(1846,14496702597),(1847,855780146803818641),(1849,14496628871),(1850,14496702599),(1852,215421516141055859897210675204),(1853,1769607),(1858,120960977641668),(1863,3800484194429417726025),(1869,129757876101316),(1874,136352931922057),(1878,227054990180374),(1882,436899197472735254),(1883,15101313225),(1891,17114579119),(1895,123709958094993),(1896,1148544913740783817),(1899,17114521813),(1902,31435650307130816536387592),(1906,136902083592256),(1912,9335178530960543547549),(1917,9076770979996205965462),(1924,11806353092076256960529),(1925,14093884498192558989367),(1934,2040009),(1935,115457101809195093984813111),(1936,123709957972125),(1938,139102651064477),(1951,11437553318590417354774),(1953,2695489),(1956,140204712960188),(1962,11806353092076257116189),(1968,140204712960220),(1972,1441256895997812796),(1973,16711753911),(1983,1139536614907257008),(1997,4686036005155297280032),(2007,1711436586065240109),(2011,14564368470),(2016,1540340480276619286),(2020,107598235323386772274618404),(2023,139103322169557),(2024,139103724937380),(2026,4686022490505305563183),(2033,1585320400047841297),(2036,2040021),(2037,17114800341),(2041,139104932593728),(2047,140202833797265),(2048,1540287703248609302),(2051,1396163716931960851),(2053,6004316231099598000573751083728900),(2056,122060287959175),(2061,136903760986196),(2068,1860055372157902903),(2072,4685909891720541372436),(2078,99135754568063921825587268),(2079,1022632168259496368033604354070),(2087,68725181423645),(2095,119687567288493311217205314),(2106,1108016365720846471),(2120,1724914395572043824),(2125,12618144960200965808201),(2130,115461003124883),(2132,107598235323386772274356229),(2142,13208422760010325221414),(2156,14093884496544365289527),(2161,14905446623357811671084),(2163,123708548235409),(2165,16644235396),(2166,10920940892388331790341),(2175,140203236565190),(2177,139103590449316),(2181,1711436583045472316),(2183,208915598770227),(2184,936859236566106183),(2192,140203236565158),(2194,108202919607636518030991401),(2204,229254953082953),(2221,1711436585125814325),(2252,122055858176063),(2256,123708548235399),(2271,1117016417478754461),(2277,1148554259522584733),(2279,194070580994121),(2280,255044968012293734397450125334),(2289,3837386693624382267465),(2291,1148555360577765478),(2293,125907840344228),(2304,136353938473092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38ec50686752249 0x2044423840f0c62 0x14c08c80970f66 0x247c3e2885910c2) (w 0x19c18480b90666 0x1ac4cd82b10e06 0x19e00d800302a6 0x3ebc37b84990ff5)) (q (w 0x28845ee8895138e 0x2dfc36c8811173a 0x1ac0008ab50022 0x25e00d800302a6) (w 0x17b474785930071 0x4437840f012e 0xe600d800302a6 0x28b41cb82a903ad))) (q (q (w 0x1e40bc88ad012f 0x2ad402b89f704c6 0x54c00d84fb1336 0xe42df84370006) (w 0x19c11b895d13de 0x2a203cc0011816 0x1e44f18ce50db2 0xe419980011816)) (q (w 0xc0a9801b00d6 0x4241cb82fc80f3 0x182c30181b10d66 0x2e4c8ad83d90c92) (w 0x302c02b806b1442 0x259c35f843709f6 0x54c03c840f0756 0x19c00d80390006)))) (q (q (q (w 0x25c45940a98002 0x209c8008fe301e6 0x15c35f80a91022 0xeac60589ed12ce) (w 0xe40a98079081e 0x13ec2df843700ce 0x2ad400080030036 0x211c52340578002)) (q (w 0x2e4c2c685910c96 0x15c1ef8e8f18ca 0xccc03c840f0756 0x54c035899b0072) (w 0x146202bc01b0006 0x20442c983ab030a 0x278c55a8af513ee 0x14c03380011816))) (q (q (w 0x247c07680e50666 0xe4001815300d6 0x24aa03cc01b00ae 0x1ac434f869b0b82) (w 0x42946bc844b06e2 0x40043e2805b15d6 0x34c08e83d11416 0x1fdc3f28811108e)) (q (w 0x2a2c050810519d2 0x28044f689671166 0x2a5c033899b0002 0x18c448f833300a6) (w 0x1e420783ab00ae 0x54c00d806b0072 0xc059807b0006 0x13342e140398002))))) (q (q (q (q (w 0x14e3ff905f0b8e 0x192c27e8bcd22b5 0x2bb202bc06b07ca 0x153404281251952) (w 0x1f1442e847e80cf 0x2d941be87970f3a 0x3f5403381c70f52 0xac436c85930f62)) (q (w 0x3dac58c894f0022 0x25ac003886f0a9a 0x401c82751336 0xc0a9806b008e) (w 0xdbc00040078036 0x204404e40678072 0x26c457a84910b26 0x413c0338039134a))) (q (q (w 0x1ac48f80ed01ca 0x19e00d800302a6 0x19c03cc54d1291 0x3dac4b340678002) (w 0x2ad4033407b9362 0x3dac04740678002 0x460589a713ee 0xc0a9801b003e)) (q (w 0x2e6c04e40978072 0x403d8593174e 0x3b407283330072 0xc0a9806b123e) (w 0x1ee03380970036 0x1ec4758a0100d1 0x247c01c899b012e 0xc0a9806b00ce)))) (q (q (q (w 0x40038ab50036 0x1e0018153008e 0x401c8f1d12d5 0x179c688895c80cf) (w 0x302c4d389f70a9a 0x19c19980470072 0xc0a9801b00d6 0x1f146a240698002)) (q (w 0x105c5b9891f02f2 0xeac2c980c904c6 0xccc01c899b0db2 0x11c033805700d6) (w 0xc0a9801b000e 0xe403c89b080f7 0x110c03d40798002 0x1a403c8593174e))) (q (q (w 0x1ac02380670666 0x1a600181530036 0x27dc4568489011d 0x7c0008c0b134e) (w 0xe400181530036 0x1f141a7805280f3 0x1e43178a0d0306 0x1f24408882714ba)) (q (w 0x1a40cc855b123e 0x1ac19980391336 0x1c023806700ae 0x2ad400181530036) (w 0x60008cad0002 0x1e82001c4df0c1d 0x24e46988dfd1412 0x442c222400782ee)))))) (q (q (q (q (q (w 0x15ec2b4401b898a 0x3b4434183368073 0x2684035899e80a7 0x19e3838ccc80af) (w 0x19a01fc22b007d 0x19e48384d50b52 0x1a682f851510d9 0x176a03cc3410185)) (q (w 0x14fc2d68c691896 0x2c94634800a80f7 0x3402047c53f110e 0xf4204bce570eca) (w 0x333c5fd409d80da 0x2e42050c00111ae 0x352401e40a99236 0x14c40c788d7124a))) (q (q (w 0xf6000890b09da 0x10b4213899107a1 0x43452840b38d8e 0x386c02f80fa8173) (w 0x1ce4349827b18ba 0xde431881c70b9e 0x1a7c6b587c680bf 0x95c02f8b411296)) (q (w 0x265406789a90462 0x3744214840910d2 0x71c4fc851302ee 0x25ec4f989ad0c62) (w 0x3bec25b86a903c6 0x23445038d5b12c6 0xd5432b848b1c1a 0xf4792839f031e)))) (q (q (q (w 0x242c56980390166 0x2774000853109da 0x3bec3658e0d1f9e 0x242c01c8e0d1ab6) (w 0x8a429884ed15a6 0x41b08ef0807b 0x17c1b0893280bf 0x41d46cd40c38002)) (q (w 0x2af461086a30cf6 0x402f857f06c2 0x19143e88940819f 0x127419a8325105e) (w 0xe45d78ce70b8e 0x1a241b240d382ee 0x252c455867b0f8e 0x5dc2c9832114ae))) (q (q (w 0x1b5c5c740e18002 0x5dc06980e10e1a 0x3f4474d80cf11a2 0x164c4f985e918fa) (w 0x2bcc27f83790cae 0x33e00080a1031e 0x4743c3805b0ea9 0x18c43eb889909d6)) (q (w 0x42c980d713e6 0x3fa4067896301c3 0x286050818f15e6 0x3d8452b88cb0071) (w 0x2847f48a071e92 0x2412050c1530002 0x28ec61389990186 0x15c404b8e571a02))))) (q (q (q (q (w 0x25e050874d0a7e 0xf404b8ff312f5 0xf600083550452 0xd8456d86b505b9) (w 0xd346f540978002 0x35941b540a18002 0xb8415f80010096 0xf43798ccf05ca)) (q (w 0x41aa800111ae 0x5e40be88ae8187 0x55460e811f01be 0x3bec35482dd0642) (w 0x13b42988ad3029e 0x5dc60e40cf8002 0x12b45e740e38672 0x53c06786010d1e))) (q (q (w 0x1bac33680e311a2 0x24044f981c70c62 0x63c36c89ad1ab6 0x242c6918ad306f2) (w 0x30c0a9803d0a62 0x2cc33540cf92f6 0x13b421683d101b2 0x2ce4858d230a62)) (q (w 0x30740b980a9115d 0x23443428bbd0672 0x356c46781cf0a46 0x242c05989dd0b3a) (w 0x1c441738531073e 0x33c0a9803d031e 0x410640a992f6 0x31dc55d80a68167)))) (q (q (q (w 0x5ac5c8871d026a 0x234405980c4814f 0x22bc079882b1c9a 0x3c7c469899d112a) (w 0xf4067c59306f2 0x91c00540d992f6 0x11c29f8ba9039e 0xd5406180a901b2)) (q (w 0x2aec50740a98002 0xf44036804d01b3 0x2adc00488e70166 0x1a4a071c0010682) (w 0xbac36b8b030686 0x181c36086770956 0x31f45ed90ff09c2 0x356c52040e58002))) (q (q (w 0x13b41cf890b188e 0x102073c1531f6e 0x132c020c0650512 0x3b650f82ee81d7) (w 0x3c60e38f550f8e 0x1a6c42f891116e9 0x2c2430e8d3d0cea 0x103c4d786311336)) (q (w 0x26ac00d8ac481f3 0x3e43e3887f0fc6 0x1644078837706e6 0xce40bb802b135e) (w 0x3ac45780e311a2 0x27e44cd8631081e 0x41aa897b140e 0x40db8c1a8037))))))) (q (q (q (q (q (q (w 0x265405986ee81f7 0x1b0417580fb21d6 0x17a487f84e10c0e 0xb9c01e801b13e6) (w 0x1d3450389ad06aa 0x10c000818f0a26 0x2a40618a0701ce 0xbc40e090e2807b)) (q (w 0x447a404385ea 0x436580b88153 0x85c12180488173 0x26b2061c1db0426) (w 0x281c05e818f01c2 0x258c1d880b9139e 0x1d3205ec001007a 0x258c05c80bd0042))) (q (q (w 0x4f443e4021807a 0xf60b8816d016a 0x142a05ec4091a79 0x1b5401040e18ae6) (w 0x29fa010c0210a8a 0x103c0e38a9b0d3e 0x3ee50f903e81cf 0x18c10180270891)) (q (w 0x2232013c7e30f0e 0x235c039883d0e3e 0x1f449640ff8002 0x243407f810d87a2) (w 0x446b88f51a92 0x14e4683835881ff 0x2472087c001020e 0x31da003c177000e)))) (q (q (q (w 0xd845778e25141e 0x373411841138002 0x149c6878aca822b 0x1ac41fb8d5b0a4a) (w 0x2fec8f591030d4a 0xb7208cc0010a72 0x432b83610ec6 0x1f444158006824b)) (q (w 0x209c1ed8bfe8253 0x34b448e80070f42 0x2612096c37902ee 0x3c43e482b90826) (w 0x392c190894b1682 0x23440bb8d2d0b7a 0x26fc1bc89f9024a 0x26b431881c70042))) (q (q (w 0xf6c262848681e3 0x1e841658827028e 0x1c4a0812d064a 0x34b44a5891d1356) (w 0x3f8a092c37902ee 0x4b603282891c32 0x5440be8db11095 0x16e40838d0708ea)) (q (w 0x4be0008d691162 0xed43e3869d0e65 0x4d60bb83391686 0x45633d8a570229) (w 0x1b645a1810f11a1 0x4e63508a0706f2 0x8a408c81b70435 0x308a08cc0010272))))) (q (q (q (q (w 0x41c06288af0146 0x1b645a188d11a0e 0xf42051c00106f2 0x4bc0db84591a0e) (w 0x4b445780a3140e 0xf42062c001135a 0x2ac35a84f519ba 0x236402a81710b6a)) (q (w 0x4d41b885b9020e 0x4b445780c511a2 0x16bc4f981c70c62 0x26b411480a3140e) (w 0x8407f89630232 0x116445740558002 0x27cc0e38631025a 0x6dc3af83d10d6e))) (q (q (w 0x352c1b08157170a 0x432b8021135a 0x1f2c5b788f68147 0x6440db81251ab6) (w 0x71c31880f10b7a 0x1bcc4d689f90bda 0x26fc2458a0706f2 0x28c46881770042)) (q (w 0x31f408a40a38002 0x28c4f986b70836 0x258c08c80550cae 0x407f899b0042) (w 0xd544bd4055939e 0x15600080550147 0x2232062c81b00d5 0x38cc0818547007a)))) (q (q (q (w 0x47ac0868873107a 0x235c47a8279010a 0x1cc739403d8002 0x153c6a4890d021a) (w 0x16fc46b88f5007a 0x26fc4b180c5140e 0x402a85130042 0x359435981b4807b)) (q (w 0x353c0ba40f18002 0x3fe000854705c6 0x304441382830049 0x45619c81771c9a) (w 0x140427e80e90fa9 0x1f444448a8c8233 0x173408c880d1602 0x5dc03583390196))) (q (q (w 0x1f444d580248233 0x164408c882f104e 0x1ac0bb8339022a 0x2a3c7529110804b) (w 0x22bc0b481790262 0x6dc458826921d6 0x19648f583ef0d26 0x162c2d98e331bc6)) (q (w 0x151c116867f01fe 0x9446880f1126a 0x26fc4fc85ed086e 0x39ba012c0010042) (w 0x4c40da89350a8e 0x241e890eb0582 0x455b84751cea 0x209c51080e48013)))))) (q (q (q (q (q (w 0x1ac0758fe313e6 0x26fc4b180c5140e 0x3964d685130042 0x2ba407c880309f9) (w 0x20e407b80f50b22 0x3e603580cb01ce 0x7a4132846703a1 0x31f48908bdb09c2)) (q (w 0x18c407c40ff8002 0x4d41bb80ff13e6 0x2446881770672 0x26b42a780e5115e) (w 0x266c01e834b004a 0x314503806b0b7e 0x844df89f912c6 0x405180550a26))) (q (q (w 0x96000804c8013 0x3c7411480211729 0x1365c987c8807b 0x2201ec03d0011) (w 0x3143de40559e3a 0x2312051c0010a9a 0x103c2c9804b0056 0x1444cf89c30116)) (q (w 0x38340a98021128e 0x25aa028c001156a 0x1c72072c703018a 0x162c41e8217009e) (w 0x43401580730206 0x235c02588f511aa 0x54c4d8840f06aa 0x302c55a89f71c1a)))) (q (q (q (w 0x5aa027c0010012 0x294c41c80af0b16 0x290c56481310642 0xddc07c40ff8002) (w 0x23540bb8339026a 0x3ac07988b301fe 0x13c0e3863101ce 0x4450089f71362)) (q (w 0x302c0288ab501ca 0x38340a9803d00aa 0x103c1d540118012 0x23a44ae895312ce) (w 0x54c55a80510022 0x2402a8c0b1c1a 0x39b41e840098002 0x1ac0a940119cf6))) (q (q (w 0x18645b381e8807b 0x13e33c84d510ea 0x240108d3f1369 0x156000835c80a3) (w 0xb8207cc00105b9 0x416f40ff8002 0x46600082e4822b 0x682092c0010581)) (q (w 0x415e412f8002 0x4ee00082be8273 0x6da09ec0010349 0x41b0413f8002) (w 0x51e0008a508287 0x2de20a4c00114a5 0x4601414b8002 0x5460008a56829b))))) (q (q (q (q (w 0x341a0aac001199d 0x4684415b8002 0x59e00088ba82cb 0x29ea0b4c0010615) (w 0x4687416f8002 0x5d60008d1482e7 0x2ada0bfc0011a39 0x407741818002)) (q (w 0x60e0008d2881df 0x1f5a0c2c0011cf1 0x480541878002 0x63e0008ad08317) (w 0x2d120c9c0011269 0x456441958002 0x6660008aae832f 0x78a06dc00101b5))) (q (q (w 0x406b419d8002 0xa6000802881af 0x6220cfc0011acd 0x45be41898002) (w 0x68e0008c7e8343 0x31f20d2c0011901 0x456c41a98002 0x4e00080128357)) (q (w 0xeba0abc00102ad 0x46a441af8002 0x6de00088d68363 0x229a0dcc00106a9) (w 0x414f41bd8002 0x6b600081ac8387 0x632006c0010019 0x40d3418d8002)))) (q (q (q (w 0x12e000804a834f 0x21e20e2c0010e11 0x449041c98002 0x75e00087d883a3) (w 0x21ca0edc00106bd 0x40f841e18002 0x79e00088fe83c7 0x6d20f7c00119b9)) (q (w 0x447d41b58002 0x7ce000847483e3 0x24da0fac001124d 0x67411840018002) (w 0x108c050826b024a 0x38344ee8f7f0366 0x277429b803e833b 0x54c706860d033a))) (q (q (w 0x8a4004805100d6 0x676420874c807f 0x20f4446813b01fd 0x1834054810d00e6) (w 0x240ce41b3836e 0xa241c188ae833b 0x281c0ad88d1111e 0x1104211810112f6)) (q (w 0x2720fbce0d0372 0x237a04ec11f090a 0xabc59e40bd817a 0x1a2c3c380f9143e) (w 0x4fc14485d9040a 0x21c4578869044a 0x40445c8816b00b6 0x56c5de811f013a)))))))) (q (q (q (q (q (q (q (w 0x1bcc46f81070b4e 0x6e4706897b0a6e 0x2c2405e411f8e22 0x2cec5d3869f10fe) (w 0x183408f88d10672 0x18c40dc897b038e 0x2f670681f7135a 0x7dc05e827f140d)) (q (w 0x52205ec60d1c1a 0x2c524816b016e 0x1ac468280a5094e 0x49449f813101be) (w 0x3c48d08b3907a2 0x220c47385490daa 0xa2487388ae814b 0x239c05288d1111e))) (q (q (w 0x2de44185490daa 0x37e17b80f50119 0x26b4318883501ce 0xde40e386d513f2) (w 0x27e431880de81e3 0x152c52f80c90946 0x2dc07886d9038e 0x281a05bc15306f2)) (q (w 0x37e2a486d50d76 0x3c636a91cb140d 0x46fc0da867d0acd 0x16b4763807f0326) (w 0x281c31880e701e6 0x1fe078854b14be 0x2d5c25f8041115d 0x26b450385ad1636)))) (q (q (q (w 0x151c0e640418daa 0x4fc01b84970126 0x113c217805907a2 0x1662d68ecf02fa) (w 0xcb2049c1c701d9 0x216c1418dbf0ca6 0x1a2c2a3816c81db 0x64409e80f90466)) (q (w 0x16409280ed0402 0x62c03288af1d9e 0x1df4049887f0f0e 0x3a41ec83db0e6e) (w 0x17b4236850109fa 0x6e40e386f30c1a 0x3dc079840f13f2 0x18c407385ad01ea))) (q (q (w 0x64418a80f880b3 0x8cc100823102c2 0x9c39b88011b7e 0xdcc464816d0f0e) (w 0x3b1c0f5805906e2 0x3cc07b80f50b5a 0x2344318840f01ce 0x152c52f89f9140e)) (q (w 0x2dc06f807f0082 0x54c0e3860d0012 0x6cc0ce80bd1336 0x25ea01fc051007e) (w 0x6e40ce803f195a 0x3241bc808c807f 0x3d407b81c70db2 0x482020c63101ce))))) (q (q (q (q (w 0x275a02ccca911ce 0x1fe01f800909f2 0x6a4014867b0461 0x28429a89f30042) (w 0x8a4035865702a6 0x45c09f881e8053 0x14dc08385a7178a 0x3e2046c6c70a1a)) (q (w 0x2344f940a18322 0xf64630408d8a6a 0x17a402581e311a2 0x12e6568067140e) (w 0x1a9c8758c2b07a1 0x10ac25e40b78d52 0x2f62d58679016a 0x47433d81e50be9))) (q (q (w 0x57c87580b70292 0x19642ac849301b6 0x27cc2f491bf0bf2 0x1a8c3538561195a) (w 0x2f40f780b68193 0x32b44f986a90192 0x52406e815c8193 0x46fc159867b0462)) (q (w 0x36e0d485e90042 0x9b40b880f31141 0x102425a81bf03d2 0x16ac1e280bd0c46) (w 0x29406480db0cf2 0x19c50383790bd2 0x23465689f30096 0x217c1e79028814b)))) (q (q (q (w 0x344c2cc867304ba 0xa0c43f8a45142a 0xce44478ba704fa 0xde402580a511a2) (w 0xa404681530bda 0x27cc0338a0700a2 0x25ec03f8cad007e 0xa603f81b9195a)) (q (w 0x42f430d84a514e1 0x3b1c0c9403f8d36 0x256465689628097 0x22ba004c0090052) (w 0x4ec11840118022 0x14665689ac8053 0xf42033c12507a1 0x6dc0c3807f8152))) (q (q (w 0x7140db80c30012 0x22640a3408d8012 0x29600486cb030e 0x2a606384d9017d) (w 0x273c0048c430149 0xd4a052c0091a42 0x51a010c0090042 0xbe40f68c09016e)) (q (w 0x53408e83970092 0x35c09c8899022a 0x61c00f83a7011a 0x52c503408d8012) (w 0x2940468020816f 0x25ea010c0091a42 0x3484010808d8372 0x13640d740098012)))))) (q (q (q (q (q (w 0x37940c481268043 0x53c29884ed008a 0x2a022c00915a6 0x150c02c40a59b3e) (w 0x2fe58e8152817b 0x240a1857f1a99 0x31e0d680fe8187 0xbe40ea81510229)) (q (w 0x32609c81db072e 0x16dc0588c771721 0x21409140d789b2 0xaec6f040db8a72) (w 0x6b4086883d02aa 0x36c08581011ab6 0x30206dc539010a 0x41c29c89631846))) (q (q (w 0x102441b876c8183 0x1f1c50f8093167a 0x5c4f981c70182 0x10dc4ee896306f2) (w 0x5c4f940c181b6 0x27a406d80c10c5e 0x34ac11440178012 0x473c7f1820a8183)) (q (w 0x2408389e901bb 0x2e0c6e5811281bf 0x1d02074c15b02fa 0xee2076cc231e86) (w 0x1e841938dbf009a 0x3044cb8c1d0b2a 0x5f406b80e90452 0x34b44fc899b02b6)))) (q (q (q (w 0x3b4457810706f2 0x1c444b189e907be 0x209c003404d8012 0x234489c80078f92) (w 0x258c4fc899b009a 0x13600480df13d2 0x3c2c060d1391121 0xc0409988b081e3)) (q (w 0x5241e8809102b2 0x162c05380af0156 0x35c074822901e2 0x56c083817d013a) (w 0x22bc026817711a2 0x258c27d80df01da 0x244f483df0e22 0x24608380dc809b))) (q (q (w 0x244f4804d0c66 0x277405f8017135a 0x172c53b8208802f 0x5e00b897a809b) (w 0x46418c81a70461 0x2760e883d102e6 0x5e4e780b9002d 0x29e0cb81d107a1)) (q (w 0x24e2055c0f3028d 0x5a057ce3509a6 0xc8408a40178372 0x2e609c86d9176e) (w 0x5a05fc33919c9 0x27a200bc1531c1a 0x54405340d78012 0x22bc36687f718ee))))) (q (q (q (q (w 0x20942e583b7097e 0x5dc05e89ad09d6 0x164c0d588d112f6 0x1ac4df8009002e) (w 0x2a05ec0170452 0x187c6f1845b0966 0x4206ec009010a 0x3744d68629076e)) (q (w 0x2342008c009170e 0x20ac00880dd8a76 0x164c78f8895028a 0x3144df86f3002e) (w 0x5c06b80bd12f6 0x8c409d8114817b 0x37e4bc81e102a2 0x1894322849d0861))) (q (q (w 0x95c0ec867b050e 0x5440268a79152a 0x29c4d684cb0642 0x1b340398085115e) (w 0x27cc0bb837901be 0x144c0d588d112f6 0x2400b80bd0b26 0x5c0358229137e)) (q (w 0x784014816e809b 0xedc457402992f2 0xa4008808114b6 0x225441580dd09f6) (w 0x164c4bd89f31e16 0x251a008c6f3002e 0x5c008897b018a 0x322008c0bd009a)))) (q (q (q (w 0x8a44b181e70212 0x32246f2404d8022 0xa4417c862106e2 0x68c0f3859303aa) (w 0x5fc41840bd8012 0x5bc0ca831505f2 0x53408480bd0462 0x2f609c81e70392)) (q (w 0x19c432681690fe9 0x34ac73280d1104e 0x40c42e38f9b144e 0x164c2f280bd137e) (w 0x6344f489f90db2 0x2f6004897b12c6 0x22640d6807d042d 0x27cc0ee86c905fe))) (q (q (w 0x1344b18139017a 0x3fa4008c011002e 0x20947268bba809b 0x1aa452d84eb02ae) (w 0x251c4b686cf0daa 0xf42c9804d0b0a 0x2f600b85130022 0x6b40798fc115b9)) (q (w 0x1aa404281b102ea 0x3262a686d30012 0xc9c188876901a9 0x19bc648851d08ca) (w 0x190c207909b10ca 0x267c4a389b71376 0x20ac56b80c901ca 0x224c44a8a2116b2))))))) (q (q (q (q (q (q (w 0x164c7858c3b1122 0x326004899b0db2 0x3244b680a301c9 0x2f4008804d002e) (w 0x34674789528193 0x2435f823712b6 0x256c068895c81ab 0x63405c40d18012)) (q (w 0x302c2c98f1d01a2 0x15344b540b98076 0x21bc4a78ac11d1e 0x164c01d80b912e6) (w 0x2ac73240dd8012 0x37400b40ab8b26 0x4405e80c9009a 0x3e411281ba8023))) (q (q (w 0x13603a81af03d2 0xe430c841f09a2 0x1a9c354850b149a 0x197c0dd40758012) (w 0x33ac4608097017b 0xfb405240978012 0x142c28886b109de 0x1acc70b804c814b)) (q (w 0x186420f8d9f09a2 0x2403a80a50072 0x1eec417404d93e6 0x71c5c785c70d3a) (w 0x2344026817706f2 0x1361738543012e 0x17c07c81f10179 0x15fc06186ad0d6a)))) (q (q (q (w 0x28202fc0090286 0x192428785fb0d6a 0x1a6c2b6870d07b2 0xde42c98e510dae) (w 0x1c41d81770c66 0x225c0948894800f 0x234406980071552 0x1344d684ff00be)) (q (w 0x27a44fc859306f2 0x3992003c009002e 0xbea026c61701e6 0x3a1435380a904e6) (w 0x17e14b81390a1e 0x22bc02f80210071 0x7240a889e902f6 0x27ca010c009135a))) (q (q (w 0xb402680211972 0x5440dd80350062 0x6340e481a1029a 0x25ec00389630272) (w 0x442c9899b0452 0x1ac4df8009002e 0x1c2c5cf4007802e 0x33c4b18139031a)) (q (w 0x1c008897b002e 0x4294752854e8043 0x4140d18121023a 0x31461d896311a2) (w 0x5c2c98513137e 0x1c010897b0db2 0x860a681ba800f 0x30f201acfe9000d))))) (q (q (q (q (w 0x29340dd404d8332 0x60c02686a70492 0x1360048541187a 0xf478e808b00ad) (w 0x153423c40578a26 0x15c05c843711a6 0x5c0088007006a 0x17e045899e80af)) (q (w 0x354068818d0155 0x164c02b805f01ca 0x1c6058011002e 0x28c06e4011806a) (w 0x25f4747896b12da 0x25cc7f9896d12ea 0x1c60580350022 0x6e400480170b26))) (q (q (w 0x1c0238016800f 0x1c29f806e800f 0x5e65680068023 0x1a01ac00913d2) (w 0x1bda023c153189a 0x478c01a40578c96 0x65c438405f808e 0x1be0e890eb023a)) (q (w 0x1d6004829117d1 0x15403a805f13e5 0x2544028806f0292 0x26fc28985fd000e) (w 0x16202fc0470022 0x2f24045c9ad14be 0xce45d38885153e 0x1c2df805f11a2)))) (q (q (q (w 0x26fc03581b912f6 0x17e01a80470022 0x1bc0a4805500e9 0x1d605f88d080df) (w 0x22c31689f300de 0x17f403586d900be 0x6e44bd8011137e 0x144c01a80070b7e)) (q (w 0xadc3bd4011808e 0x291479f82f51a26 0x344a02fc379143e 0x291475682f50c2a) (w 0x18ac0bf406f943e 0x31c05383d1029a 0x4840d280888117 0x14fc0938e7b00b2))) (q (q (w 0x92c0dd40598012 0x240af81f101f2 0x144c31f8006812f 0x15bc2538eb68147) (w 0xc8484840a5800e 0x162c04b8a37142a 0xf442ec86b51432 0x202c07090eb0676)) (q (w 0x6e44bd80330ae6 0x24003853f0c52 0x25ec19c8e688067 0x2c472040a78372) (w 0x9ec1448089115e 0x1764424888f120a 0x234400180a70b16 0x14fc0e780a50066)))))) (q (q (q (q (q (w 0x440518229000e 0x6e44bd8379008e 0x35d464840338012 0x15e36c805710ca) (w 0x21fc049851500dd 0x13c4f9862f00ae 0x162c2cb8b4f237e 0x264c01a871921b2)) (q (w 0xde405182290db2 0x444b181b912f6 0x26b427288d1008e 0x61418d404f800e) (w 0x8e427e850107ce 0x1f443c88a871442 0x27e402788971122 0x8a401a86d91326))) (q (q (w 0x6e44bd83790146 0x444b18033137e 0x18c51f404f808e 0x200c3c5805f040a) (w 0x9f40e08bc9101a 0x165c3f98805043a 0x18cc1bc871921b2 0xd436c86e5106a)) (q (w 0x6e44bd804f0082 0x27e44b18033137e 0x11c00880a30452 0xd402780c11326) (w 0x1064b18033137e 0x26b404182530199 0x19b4672800909d2 0x21fc4578a4521b2)))) (q (q (q (w 0x223c5d3827b0512 0xcc4df80410672 0xd436c800712c6 0x11c00880a30452) (w 0x1a019c1b912f6 0x74c224404180b2 0x9843e585970fce 0x1f0c1dc87170e32)) (q (w 0x21c01681b0809f 0x12609c804905fa 0xdc41dc8aab009d 0xb9c45782890092) (w 0x1d2024c05b031a 0x1b94024817d214a 0x68c08e863307be 0x26fc1c3810500a2))) (q (q (w 0x8a436c80330082 0x1c0dc897b0146 0x27e40088047006a 0x353435a8096800f) (w 0x2401080fe8023 0x1e00b80068043 0x356a00bc019024d 0x4ba00cc1211252)) (q (w 0x1cf2019c7350ef2 0x48c87581ad033e 0x281a01ac0850a86 0x16cc0c7404182ce) (w 0x59445b80390016 0x10450240399c4e 0x281a020c007139e 0x1c28985fd0072))))) (q (q (q (q (w 0x273a020ca050082 0x11c42c3404781b6 0x3edc1cf804515a6 0x12404889be8093) (w 0x18342df8047135a 0x281c06b80410de6 0x62023c007139e 0x273c02389dd0a6e)) (q (w 0x11e0a78d508033 0x142c6d48125060d 0xdcc1da404987a2 0x6b4086404f864e) (w 0x2ec08e90eb01fa 0x6b44964051810a 0x164420a802a80af 0x146306805080b3))) (q (q (w 0x58202fc0b304bd 0x22bc0bc87a70b16 0xe8c11280790cca 0x1c503834103ae) (w 0x17c07990eb018e 0x16fc00b854f135a 0x1444d6840f0a26 0x9dc0eb40178032)) (q (w 0x26fc57180f30b5a 0x35c00b89dd005e 0x1444d68a070032 0x20ac5464017800e) (w 0x211c42687d11442 0x16340578a47109e 0x1794015817700b2 0x3c003840f0c5a)))) (q (q (q (w 0x1444d6801711a2 0x266c06b80410032 0x743268032801f 0x11247e486630396) (w 0x40a43f4883f19ee 0x13f440188091612 0x103c00789bf07be 0x179402889ad0c5a)) (q (w 0x27e400c80d70082 0x130c8e8400f92c6 0x11f44f540178b22 0x663258a230dfe) (w 0x3e00380b7001d 0x1cc044811b00bd 0x22a00ec02900fa 0x1cc47383d1024a))) (q (q (w 0x4dc118402980fa 0xf440d3865d09ea 0x74408c81bd1ab6 0x273c50386c1001a) (w 0x3f8c457400d800e 0x2e4c4bc88270102 0x251c1ef800d0292 0xca44d689e9008a)) (q (w 0x281c4e7839913ba 0x24003800f13e6 0xae3b989ce801b 0x27640ef83130139) (w 0x25e40f082190462 0x22bc2c580810552 0x2e4c4138fe30b8e 0x5dc015894707be))))))))) (q (q (q (q (q (q (q (w 0x27744d6800d11a2 0x1b044f483990652 0x273c503800f13e6 0x11a006c009000e) (w 0xd400e402b8a5e 0x76004800f13e6 0x4ec06390eb0239 0xa44bc81e10462)) (q (w 0x3c4f98a070072 0x76003801d074e 0x10244138d7d08ad 0x162c6f18a8f0b8e) (w 0x23443a88c1302ee 0x7840eb8a4b0a8e 0x251c360808512f2 0x27cc33b800d003a))) (q (q (w 0xa60038a07001e 0x22bc0408e6d2401 0x2f2454388271fc6 0x144c4f489ad0a9e) (w 0x3c00e89470b7e 0x360148009001a 0x281c007891513e5 0x36003800d13ba)) (q (w 0x1e8a007c00715c9 0x22cc4d884cb0c5a 0x27b402d8081010a 0x47400ec009000e) (w 0x32b44f0800f1386 0x1c0068c0b13ee 0x239c08180568053 0x3c4e1801d0052)))) (q (q (q (w 0x302c4fb8cad13c2 0x3455a8007001a 0x281a006c00d1a42 0x34046400f800e) (w 0x6e4003800d1dca 0x760268a06801b 0x3400389b11386 0xa401c82288053)) (q (w 0x26fc78e899e805f 0x273c01589ac8067 0x66c02e87368057 0x1e441008205200e) (w 0x4ac07d884f0f0e 0x20043a3885f0cea 0x31743fe83770d1a 0xa244fc81c70c5e))) (q (q (w 0x2b201ac007001a 0xd2020c0f30166 0x38c457403582f2 0x2c24e8041006a) (w 0x296c4d68b87166e 0x35c015899b011a 0x1acc010402b8066 0x1b040058b231b3e)) (q (w 0x26b44f98b87166e 0x34019802b14b6 0x384c2f580488057 0x5427686c31b8e) (w 0x1bcc52d89ad139e 0xd600480290066 0x10659c807111cd 0x1a740e38e3b007d))))) (q (q (q (q (w 0x4d201fc00d000e 0x11600683770382 0x1b6c56285910b89 0x20ac3258d570df6) (w 0x1f243e786e91442 0x1a3419c86110512 0x22ba023c00d02ee 0x234402280470082)) (q (w 0x27e40468a5b135a 0xcc4ee80d71336 0xcc017802b006a 0xae4b189dd0052) (w 0xa40158a5b1631 0x26c2014c0290296 0x760068007003a 0x1ec00e86bb0051))) (q (q (w 0x76019801d0052 0xa60c080d90049 0x29a2015c9430019 0x1b403f402f800e) (w 0x19c010403380ee 0x86006807700da 0xcc01ac8e70239 0xfec04a80368067)) (q (w 0x16cc3768ccc806f 0x30b43f840418016 0x10426c85bb0162 0x1b040198077006e) (w 0x8401a40338cee 0x31dc0f486248043 0x19dc218804109c6 0xc46f4800d000a)))) (q (q (q (w 0x160198021005a 0xc8402a85470135 0x42010c00d02f2 0x4662008c00d0012) (w 0x53c6188e33016a 0xf4401080110afa 0x132c21b90eb0166 0xb600681790512)) (q (w 0x52401088b502c5 0x2c00883fb013e 0x461a08437029e 0x2d7c61881bf0751) (w 0xa242658065025a 0x16ec00686c102f2 0x27cc33b802d0022 0x258c0a9863301d6))) (q (q (w 0x3b5c45789dd13d2 0x2400680e31fd6 0x27cc00288ae8023 0x54c19c801b152e) (w 0x3b5c4ee896311a2 0xe411484371fd6 0x740088007001a 0x16017814b005e)) (q (w 0x140178feb0119 0x28fc0348a0a800b 0x2c243f58b9d004e 0x39c461840f109a) (w 0x270c4df8b192036 0x26dc31689831376 0x1c0068947038e 0x26fc4da803b0012)))))) (q (q (q (q (q (w 0x26fa002c01d000a 0x14017808f1cc6 0x25bc30888ae800b 0x237456588d10f8e) (w 0x41c323810f0222 0x27cc0b38a050b72 0x26b44b1897b002a 0x2bc4006800f0d86)) (q (w 0x544f94011939e 0x27a44e780110c5e 0x24006800f135a 0x4ac6b988468023) (w 0x3ad400b8675158a 0x56003800d000a 0x5451f83e70fbd 0x13c389879710ce))) (q (q (w 0x5e452e868d0056 0x56002800d00d6 0x5e04184e70049 0x401c28090a901dd) (w 0x1f2450f8a871076 0x71c3d580150f8e 0x56002800d0bca 0x6e52484971841)) (q (w 0x399441787010309 0x1400685c71a72 0x14c650800a803b 0x1b041b888011826) (w 0x14048768a3e8043 0x287c5438b6f0086 0x1f243e587a120be 0x30c41dc84c90f8e)))) (q (q (q (w 0x742c685910042 0x1a3400a89f30cee 0x5c457828902f2 0x264c4f489f90282) (w 0x24002800d00d6 0x16400c8022802b 0xce4065868d008a 0x34002817700d6)) (q (w 0x139c1388d768033 0xf4c608401d8012 0x7600e827b1162 0x644f986c10cee) (w 0x11402388af0106 0x5446881770672 0x7c4f4899313f2 0x26b4004800500d6))) (q (q (w 0x258c4ee801112f6 0x70c3944015801e 0x1840ff40198d82 0x28fc176878b0336) (w 0x162c2e38e65105e 0xc841b887970032 0x2974784802b009e 0xa2433b899313f2)) (q (w 0x5c45781790d1a 0x1400689e900d6 0x8417840198012 0x164482f910f147e) (w 0x171c2f983e70b1a 0x28846b9882b09fa 0x1f243e78a1f150e 0x5e434680190f8e))))) (q (q (q (q (w 0x264c4fc8017115e 0x18bc4f9867700d6 0x24006800513d2 0x22bc041801c802f) (w 0x5dc19c8045008e 0x1b0433b801711a2 0x27e400a862f13e6 0x7c4d689e91326)) (q (w 0x2774008806b12f6 0x14006800f12c6 0x19476e40118012 0x5f40144015801a) (w 0x5e400a401783e6 0x25ec0ad8017115e 0x3c4f4863307be 0x560068009000a))) (q (q (w 0x38c43d086db19c9 0x1f243f28827123a 0x281419c89971726 0x54468817702ce) (w 0x258c4c989f912f6 0x3c4f4863307be 0x273c004800d000a 0x52200ac01113ba)) (q (w 0x138c04c801b1c52 0x4e00b80131c66 0x5e0028ba300d5 0x22bc00b801311a1) (w 0x209c444903d0e82 0x2a1c58087d10fd2 0x5427e880d1012 0x25ec00883df0c66)))) (q (q (q (w 0x3c4ee89e91326 0x52c0048005001a 0x26b435d8011801e 0x388c0054015801e) (w 0x169400088571e42 0x6004800f0022 0x479a005c5651409 0x1bec32586d7007e)) (q (w 0x2c245108bef187e 0x27e43e387c9143e 0x5e00489e91326 0x5c3088fff115d) (w 0x258c00088d10672 0x5431983df12f6 0x4400585a513d2 0x24002800d001e))) (q (q (w 0x6007801103ea 0x1e2c35780a10c69 0x2f244f9880d199a 0x4c02a88af13f6) (w 0x18cc4bd85ad0096 0x5400089cf13d2 0x140068011001e 0x3da4390400b8012)) (q (w 0x167c33b80030d2a 0x19244f987c90d82 0x31944fd8b930dae 0x2c468833919ca) (w 0xf7c00089cf007a 0x3c4f4897b002a 0x2400680050022 0x33c2001ce0d0003))))))) (q (w 0x302c4fb89ed13f6 0x1c00189d30002 0x2ad40048005001a 0x1b90002) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h41 h44 h46 h58 h59 h64 h74 h76 h79 h80 h92 h116 h120 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3696,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1011 u28 28),Z4160,(R Z1011 u28 28),(R Z1011 u28 28)⟩,Z1759,Z2586⟩,⟨⟨(R u76 Z184 76),Z3874,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1190,(R u37 Z1909 37),(R u120 Z2842 120)⟩,⟨⟨(R u76 Z542 76),Z4004,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1392 u92 92),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3192⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4080,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1577 u15 15),Z2375,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1052 21),Z1799,(R Z2641 u116 116)⟩,⟨⟨Z292,Z3905,Z292,Z292⟩,(R u120 Z1223 120),(R u37 Z1960 37),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92),Z4023,(R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92)⟩,Z1500,Z2217,(R Z3259 u128 128)⟩,⟨⟨Z904,Z4104,Z904,Z904⟩,(R u79 Z1598 79),(R u79 Z2412 79),Z3557⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3782,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1103 85),Z1830,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z379,Z3948,Z379,Z379⟩,(R u121 Z1271 121),Z2016,(R u121 Z3036 121)⟩,⟨⟨Z671,Z4042,Z671,Z671⟩,Z1521,Z2263,Z3333⟩,⟨⟨Z941,Z4122,Z941,Z941⟩,(R (R Z1654 u92 92) u128 128),Z2444,Z3604⟩⟩,⟨⟨⟨Z153,Z3821,Z153,Z153⟩,(R u21 Z1142 21),(R u37 Z1875 37),(R u120 Z2795 120)⟩,⟨⟨Z465,Z3986,Z465,Z465⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),Z2052,(R u57 Z3118 57)⟩,⟨⟨(R u79 Z761 79),Z4060,(R u79 Z761 79),(R u79 Z761 79)⟩,Z1545,Z2325,Z3427⟩,⟨⟨Z979,Z4140,Z979,Z979⟩,Z1727,(R (R Z2487 u80 80) u128 128),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,Z4167,Z1016,Z1016⟩,Z1765,(R Z2592 u122 122)⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,Z1199,(R u101 Z1932 101),Z2852⟩,⟨⟨(R u76 Z546 76),(R Z4011 u60 60),(R u76 Z546 76),(R u76 Z546 76)⟩,(R u21 Z1456 21),(R Z2164 u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4084,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1583,Z2380,Z3509⟩⟩,⟨⟨⟨Z61,Z3760,Z61,Z61⟩,(R u85 Z1064 85),Z1809,(R Z2645 u116 116)⟩,⟨⟨Z300,Z3909,Z300,Z300⟩,(R u120 Z1227 120),(R u37 Z1972 37),(R u121 Z2938 121)⟩,⟨⟨Z618,Z4027,Z618,Z618⟩,Z1506,Z2221,Z3263⟩,⟨⟨Z921,Z4108,Z921,Z921⟩,Z1608,Z2416,Z3566⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3787,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R Z1842 u44 44),Z2753⟩,⟨⟨(R Z403 u80 80),Z3952,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1288,Z2026,(R u121 Z3040 121)⟩,⟨⟨Z692,(R Z4047 u60 60),Z692,Z692⟩,Z1530,(R u76 Z2267 76),Z3339⟩,⟨⟨Z946,Z4126,Z946,Z946⟩,(R (R (R Z1658 u80 80) u92 92) u128 128),(R (R Z2459 u46 46) u64 64),Z3615⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3830,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1158 85),(R u101 Z1890 101),Z2799⟩,⟨⟨Z477,Z3992,Z477,Z477⟩,Z1353,(R u120 Z2057 120),(R u121 Z3137 121)⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z4066,(R (R u79 Z771 79) u80 80),(R (R u79 Z771 79) u80 80)⟩,Z1549,Z2361,Z3449⟩,⟨⟨Z983,(R Z4145 u60 60),Z983,Z983⟩,Z1735,(R u121 Z2516 121),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1036 u92 92),Z1774,Z2604⟩,⟨⟨Z284,Z3882,Z284,Z284⟩,(R u120 Z1215 120),(R u101 Z1937 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R u79 Z551 79),Z4015,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1470,(R (R Z2169 u74 74) u122 122),Z3211⟩,⟨⟨Z883,Z4090,Z883,Z883⟩,(R u79 Z1587 79),Z2387,Z3515⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1813,Z2657⟩,⟨⟨(R u79 Z335 79),Z3916,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1239 57),(R u101 Z1995 101),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z645 79),Z4033,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1512,(R u76 Z2253 76),Z3321⟩,⟨⟨Z925,Z4113,Z925,Z925⟩,(R Z1627 u28 28),(R u79 Z2421 79),Z3572⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),Z1855,(R Z2775 u56 56)⟩,⟨⟨(R u1 Z408 1),(R Z3958 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1309 u28 28),(R u120 Z2043 120),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z705,Z4052,Z705,Z705⟩,Z1537,Z2276,Z3372⟩,⟨⟨Z959,Z4131,Z959,Z959⟩,(R u101 (R u65 Z1692 65) 101),Z2463,Z3619⟩⟩,⟨⟨⟨Z174,Z3841,Z174,Z174⟩,(R u85 Z1168 85),(R u101 Z1895 101),Z2824⟩,⟨⟨(R Z481 u12 12),Z3996,(R Z481 u12 12),(R Z481 u12 12)⟩,(R (R Z1364 u28 28) u59 59),(R u121 Z2100 121),(R u121 Z3150 121)⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4070,(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,Z1553,Z2367,Z3470⟩,⟨⟨Z989,Z4149,Z989,Z989⟩,Z1751,Z2548,Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3724,Z35,Z35⟩,(R (R Z1040 u92 92) u116 116),Z1788,(R Z2616 u59 59)⟩,⟨⟨Z288,Z3899,Z288,Z288⟩,Z1219,(R u101 Z1941 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R u79 Z557 79),Z4019,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u85 Z1487 85),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z898,Z4100,Z898,Z898⟩,Z1592,Z2399,Z3522⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,(R u21 Z1080 21),Z1819,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z349 u69 69),Z3943,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1251 57),(R u101 Z1999 101),(R u121 Z3026 121)⟩,⟨⟨(R u79 Z656 79),Z4038,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1516,(R u76 Z2258 76),Z3326⟩,⟨⟨Z930,Z4117,Z930,Z930⟩,(R (R Z1631 u28 28) u64 64),(R u79 Z2427 79),Z3578⟩⟩,⟨⟨⟨Z139,Z3813,Z139,Z139⟩,(R u21 Z1130 21),(R Z1868 u116 116),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z446 65),Z3982,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1313 u58 58),(R u120 Z2047 120),(R u57 Z3106 57)⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4056,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,Z1541,(R u101 Z2310 101),Z3412⟩,⟨⟨Z969,Z4135,Z969,Z969⟩,Z1712,(R Z2483 u80 80),Z3641⟩⟩,⟨⟨⟨Z179,Z3868,Z179,Z179⟩,Z1180,(R u101 (R Z1904 u69 69) 101),(R u120 Z2838 120)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4000,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,(R Z1388 u92 92),Z2112,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z797,Z4074,Z797,Z797⟩,Z1560,Z2371,Z3488⟩,⟨⟨Z1001,(R Z4156 u60 60),Z1001,Z1001⟩,Z1755,(R Z2562 u58 58),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3707,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1013 u28 28),Z4161,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1760,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u76 Z185 76),Z3875,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1193,(R u37 Z1911 37),Z2849⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4006,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,Z1393,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3194⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4081,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R Z1579 u15 15),Z2376,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1800,(R Z2642 u116 116)⟩,⟨⟨Z293,Z3906,Z293,Z293⟩,(R u120 Z1224 120),(R u37 Z1969 37),(R u121 Z2935 121)⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z4024,(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,Z1501,Z2218,(R Z3260 u128 128)⟩,⟨⟨Z906,Z4105,Z906,Z906⟩,(R u79 Z1599 79),Z2413,Z3560⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3783,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1104 85),Z1831,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z400 u80 80),Z3949,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1274 121),Z2020,(R u121 Z3037 121)⟩,⟨⟨Z677,Z4043,Z677,Z677⟩,Z1524,(R u76 Z2264 76),Z3335⟩,⟨⟨Z943,Z4123,Z943,Z943⟩,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3610⟩⟩,⟨⟨⟨Z157,Z3823,Z157,Z157⟩,(R u21 Z1144 21),(R u37 Z1879 37),Z2796⟩,⟨⟨Z466,Z3987,Z466,Z466⟩,(R (R Z1339 u74 74) u122 122),(R u120 Z2053 120),(R u57 Z3124 57)⟩,⟨⟨(R u79 Z763 79),(R Z4062 u60 60),(R u79 Z763 79),(R u79 Z763 79)⟩,Z1546,Z2356,Z3428⟩,⟨⟨Z980,Z4141,Z980,Z980⟩,Z1728,Z2488,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1018,Z1770,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z258,Z3879,Z258,Z258⟩,(R Z1206 u56 56),(R u101 Z1933 101),Z2858⟩,⟨⟨(R u76 Z547 76),(R Z4012 u60 60),(R u76 Z547 76),(R u76 Z547 76)⟩,(R u21 Z1458 21),(R (R Z2166 u74 74) u122 122),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4085,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1584,Z2382,Z3510⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1065 85),Z1810,Z2646⟩,⟨⟨(R u79 Z331 79),Z3910,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u120 Z1228 120),(R u101 Z1985 101),(R u121 Z2939 121)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4029,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1507,Z2222,Z3317⟩,⟨⟨Z922,Z4109,Z922,Z922⟩,Z1609,(R u79 Z2417 79),Z3568⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3789,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R Z1843 u44 44),Z2770⟩,⟨⟨(R Z404 u80 80),Z3953,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1294,Z2029,(R u121 Z3041 121)⟩,⟨⟨(R Z694 u46 46),Z4048,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1532,(R u76 Z2268 76),Z3341⟩,⟨⟨Z954,Z4127,Z954,Z954⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2460 u44 44) u64 64),Z3616⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3833,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u85 Z1159 85),(R u101 Z1891 101),Z2804⟩,⟨⟨Z478,Z3993,Z478,Z478⟩,Z1355,Z2059,(R u121 Z3138 121)⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4067,(R (R u79 Z772 79) u80 80),(R (R u79 Z772 79) u80 80)⟩,Z1550,Z2362,Z3452⟩,⟨⟨Z984,Z4146,Z984,Z984⟩,Z1737,Z2537,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1037 u92 92) u116 116),Z1775,Z2607⟩,⟨⟨Z285,Z3883,Z285,Z285⟩,Z1216,(R u101 Z1938 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z554,Z4016,Z554,Z554⟩,(R u85 Z1475 85),Z2170,Z3231⟩,⟨⟨Z894,(R Z4097 u60 60),Z894,Z894⟩,Z1588,Z2388,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3769,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,Z1814,Z2663⟩,⟨⟨(R u79 Z343 79),Z3917,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1242 57),(R u101 Z1996 101),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z647 79),Z4034,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1513,Z2254,Z3322⟩,⟨⟨Z926,Z4114,Z926,Z926⟩,(R (R Z1628 u28 28) u64 64),(R u79 Z2424 79),Z3574⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),(R Z1865 u116 116),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z411 1),Z3959,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1310 u28 28) u58 58),Z2044,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z706,Z4053,Z706,Z706⟩,Z1538,(R u37 Z2290 37),Z3395⟩,⟨⟨Z962,Z4132,Z962,Z962⟩,(R u101 (R u65 Z1698 65) 101),Z2466,Z3620⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3854,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1169 85),(R u101 Z1896 101),(R Z2829 u56 56)⟩,⟨⟨Z512,Z3997,Z512,Z512⟩,(R (R Z1365 u28 28) u59 59),(R u121 Z2102 121),Z3158⟩,⟨⟨Z791,Z4071,Z791,Z791⟩,Z1554,Z2368,Z3471⟩,⟨⟨Z990,(R Z4151 u60 60),Z990,Z990⟩,Z1752,Z2553,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1041 u92 92) u116 116),Z1791,(R Z2618 u59 59)⟩,⟨⟨Z289,Z3901,Z289,Z289⟩,Z1220,Z1957,(R u57 Z2923 57)⟩,⟨⟨(R u76 Z600 76),Z4020,(R u76 Z600 76),(R u76 Z600 76)⟩,(R u85 Z1490 85),(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z899,Z4101,Z899,Z899⟩,(R u79 Z1595 79),(R Z2406 u15 15),Z3524⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3776,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1082 21),Z1821,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z353,Z3944,Z353,Z353⟩,Z1256,(R u101 Z2000 101),(R u121 Z3027 121)⟩,⟨⟨(R u79 Z657 79),Z4039,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1517,(R u76 Z2259 76),Z3327⟩,⟨⟨Z932,Z4118,Z932,Z932⟩,(R (R Z1632 u28 28) u64 64),(R u79 Z2428 79),Z3579⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,(R u21 Z1131 21),(R Z1869 u116 116),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z447 65),Z3983,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1314 u28 28) u58 58),Z2048,(R u57 Z3111 57)⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4057,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,Z1542,(R u101 Z2311 101),Z3415⟩,⟨⟨Z970,Z4136,Z970,Z970⟩,Z1723,(R (R Z2484 u80 80) u128 128),Z3642⟩⟩,⟨⟨⟨Z180,Z3870,Z180,Z180⟩,Z1182,Z1905,(R u120 Z2839 120)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4001,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R Z1389 u92 92),Z2117,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R (R Z798 u12 12) u15 15),(R Z4076 u60 60),(R (R Z798 u12 12) u15 15),(R (R Z798 u12 12) u15 15)⟩,Z1562,Z2372,Z3491⟩,⟨⟨Z1005,(R Z4157 u60 60),Z1005,Z1005⟩,Z1756,(R Z2563 u58 58),Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1014 u28 28),(R Z4165 u60 60),(R Z1014 u28 28),(R Z1014 u28 28)⟩,Z1761,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u76 Z187 76),Z3876,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1194,(R u37 Z1915 37),Z2850⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4007,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,(R u21 Z1449 21),(R (R (R Z2142 u41 41) u46 46) u58 58),Z3204⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4082,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1580,Z2377,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),Z1801,(R Z2643 u116 116)⟩,⟨⟨(R Z296 u69 69),Z3907,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1225,(R u37 Z1970 37),(R u121 Z2936 121)⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z4025,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,Z1503,Z2219,(R Z3261 u128 128)⟩,⟨⟨Z908,Z4106,Z908,Z908⟩,Z1601,Z2414,Z3563⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3784,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1105 85),(R Z1839 u44 44),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z401 u80 80),Z3950,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 Z1277 121),Z2022,(R u121 Z3038 121)⟩,⟨⟨Z683,Z4044,Z683,Z683⟩,Z1527,(R u76 Z2265 76),Z3337⟩,⟨⟨Z944,Z4124,Z944,Z944⟩,(R (R Z1656 u80 80) u128 128),(R (R Z2457 u44 44) u46 46),Z3613⟩⟩,⟨⟨⟨Z160,Z3824,Z160,Z160⟩,(R u85 Z1156 85),(R u37 (R Z1888 u5 5) 37),Z2797⟩,⟨⟨Z469,Z3988,Z469,Z469⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R u120 Z2054 120),Z3129⟩,⟨⟨(R u79 Z765 79),Z4063,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1547,Z2358,Z3446⟩,⟨⟨Z981,Z4142,Z981,Z981⟩,Z1729,(R u57 Z2490 57),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,Z1771,Z2594⟩,⟨⟨Z262,Z3880,Z262,Z262⟩,Z1213,(R u101 Z1934 101),(R u120 Z2895 120)⟩,⟨⟨(R u76 Z548 76),Z4013,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u21 Z1461 21),(R (R Z2167 u74 74) u122 122),(R Z3209 u122 122)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4086,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u79 Z1585 79),Z2383,Z3512⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),Z1811,Z2650⟩,⟨⟨Z332,Z3911,Z332,Z332⟩,Z1229,(R u101 Z1986 101),(R u121 Z2940 121)⟩,⟨⟨(R (R Z642 u5 5) u15 15),(R Z4031 u60 60),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1510,Z2250,Z3318⟩,⟨⟨Z923,(R Z4111 u60 60),Z923,Z923⟩,Z1614,(R u79 Z2418 79),Z3569⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3791,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R Z1844 u44 44),Z2771⟩,⟨⟨(R Z405 u80 80),Z3954,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1296,(R Z2034 u56 56),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z695 u46 46),Z4049,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1533,(R u76 Z2269 76),Z3351⟩,⟨⟨Z956,Z4128,Z956,Z956⟩,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3617⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3835,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1166 85),(R u101 Z1892 101),Z2806⟩,⟨⟨Z479,Z3994,Z479,Z479⟩,Z1358,(R u121 Z2093 121),(R u121 Z3143 121)⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z4068,(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,Z1551,Z2365,Z3454⟩,⟨⟨Z985,Z4147,Z985,Z985⟩,Z1749,Z2541,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3721,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1038 u116 116),Z1782,Z2613⟩,⟨⟨Z286,Z3885,Z286,Z286⟩,(R u120 Z1217 120),(R u101 Z1939 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u79 Z555 79),Z4017,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u85 Z1481 85),Z2188,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z896,(R Z4098 u60 60),Z896,Z896⟩,(R u79 Z1589 79),Z2390,Z3519⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),Z1817,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u79 Z344 79),Z3941,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 Z1245 57),(R u101 Z1997 101),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z648 79),Z4036,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1514,Z2255,Z3323⟩,⟨⟨Z927,Z4115,Z927,Z927⟩,(R (R Z1629 u28 28) u64 64),Z2425,Z3575⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1128,Z1866,(R Z2777 u56 56)⟩,⟨⟨(R u1 Z417 1),Z3960,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1311 u28 28) u58 58),(R u120 Z2045 120),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z707,Z4054,Z707,Z707⟩,Z1539,(R (R Z2299 u41 41) u46 46),Z3399⟩,⟨⟨Z967,Z4133,Z967,Z967⟩,(R u101 (R u65 Z1703 65) 101),Z2472,Z3635⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3861,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1170 85),(R u101 Z1898 101),(R Z2830 u56 56)⟩,⟨⟨Z528,Z3998,Z528,Z528⟩,(R (R Z1366 u28 28) u59 59),(R u121 Z2106 121),Z3167⟩,⟨⟨Z792,Z4072,Z792,Z792⟩,Z1557,Z2369,Z3473⟩,⟨⟨Z992,Z4152,Z992,Z992⟩,Z1753,Z2557,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3739,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1044 21),Z1796,(R Z2619 u59 59)⟩,⟨⟨Z290,Z3902,Z290,Z290⟩,(R u120 Z1221 120),Z1958,(R u57 Z2925 57)⟩,⟨⟨(R (R (R u76 (R Z612 u74 74) 76) u80 80) u92 92),Z4021,(R (R (R u76 (R Z612 u74 74) 76) u80 80) u92 92),(R (R (R u76 (R Z612 u74 74) 76) u80 80) u92 92)⟩,(R u85 Z1493 85),(R (R Z2195 u44 44) u59 59),(R Z3237 u59 59)⟩,⟨⟨Z901,Z4102,Z901,Z901⟩,(R u79 Z1596 79),Z2409,Z3525⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3778,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),Z1822,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z370,Z3945,Z370,Z370⟩,(R u121 Z1265 121),Z2009,(R u121 Z3028 121)⟩,⟨⟨(R u79 Z660 79),Z4040,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1518,Z2261,Z3328⟩,⟨⟨Z934,Z4119,Z934,Z934⟩,Z1634,Z2429,Z3591⟩⟩,⟨⟨⟨Z147,Z3817,Z147,Z147⟩,(R u21 Z1133 21),(R Z1870 u116 116),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z450 65),Z3984,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1336 u92 92) u122 122),(R u120 Z2049 120),(R u57 Z3112 57)⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4058,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,Z1543,(R u101 Z2317 101),Z3418⟩,⟨⟨Z971,(R Z4138 u60 60),Z971,Z971⟩,Z1724,(R (R Z2485 u80 80) u128 128),Z3644⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3871,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1187,(R u37 Z1906 37),(R u120 Z2840 120)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4002,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R Z1390 u92 92),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R (R Z799 u12 12) u15 15),Z4077,(R (R Z799 u12 12) u15 15),(R (R Z799 u12 12) u15 15)⟩,Z1566,Z2373,Z3495⟩,⟨⟨Z1008,Z4158,Z1008,Z1008⟩,Z1757,(R Z2565 u58 58),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1015 u28 28),(R Z4166 u60 60),(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1763,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z190,Z3877,Z190,Z190⟩,Z1196,(R Z1931 u46 46),Z2851⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4008,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u21 Z1452 21),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4083,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u79 Z1582 79),Z2379,Z3508⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),Z1808,(R Z2644 u116 116)⟩,⟨⟨(R Z298 u69 69),Z3908,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1226 120),(R u37 Z1971 37),(R u121 Z2937 121)⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92),Z4026,(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92),(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92)⟩,Z1504,Z2220,(R Z3262 u128 128)⟩,⟨⟨Z920,Z4107,Z920,Z920⟩,Z1606,(R u79 Z2415 79),Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3786,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1106 85),(R Z1840 u44 44),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z402,Z3951,Z402,Z402⟩,(R u121 Z1280 121),Z2024,(R u121 Z3039 121)⟩,⟨⟨Z688,Z4045,Z688,Z688⟩,Z1529,Z2266,Z3338⟩,⟨⟨Z945,Z4125,Z945,Z945⟩,(R (R (R Z1657 u80 80) u92 92) u128 128),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3614⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3825,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1157 85),(R u101 Z1889 101),Z2798⟩,⟨⟨Z476,Z3991,Z476,Z476⟩,Z1341,(R u120 Z2056 120),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z768 79),Z4064,(R u79 Z768 79),(R u79 Z768 79)⟩,Z1548,Z2359,Z3447⟩,⟨⟨Z982,Z4143,Z982,Z982⟩,Z1732,Z2511,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1027,Z1773,Z2600⟩,⟨⟨(R Z270 u5 5),Z3881,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1214,(R u101 Z1936 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R u79 Z550 79),Z4014,(R u79 Z550 79),(R u79 Z550 79)⟩,(R u21 Z1462 21),(R (R Z2168 u74 74) u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4088,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1586,Z2385,Z3514⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1068 85),Z1812,Z2651⟩,⟨⟨(R u79 Z334 79),(R Z3915 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1235,(R u101 Z1987 101),(R u121 Z2941 121)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4032,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1511,Z2251,Z3319⟩,⟨⟨Z924,Z4112,Z924,Z924⟩,Z1620,Z2420,Z3570⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3792,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),Z1845,Z2773⟩,⟨⟨Z406,Z3955,Z406,Z406⟩,Z1305,Z2042,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R Z697 u46 46),Z4050,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1536,Z2270,Z3352⟩,⟨⟨Z957,(R Z4130 u60 60),Z957,Z957⟩,(R u37 (R u1 Z1678 1) 37),Z2462,Z3618⟩⟩,⟨⟨⟨Z173,Z3837,Z173,Z173⟩,(R u85 Z1167 85),(R u101 Z1894 101),Z2823⟩,⟨⟨(R Z480 u12 12),Z3995,(R Z480 u12 12),(R Z480 u12 12)⟩,(R (R Z1363 u28 28) u59 59),(R u121 Z2096 121),(R u121 Z3144 121)⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4069,(R (R u79 Z774 79) u80 80),(R (R u79 Z774 79) u80 80)⟩,Z1552,Z2366,Z3458⟩,⟨⟨Z988,Z4148,Z988,Z988⟩,Z1750,Z2547,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3722,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z1039 u92 92) u116 116),Z1785,(R Z2615 u59 59)⟩,⟨⟨Z287,Z3886,Z287,Z287⟩,(R u120 Z1218 120),(R u101 Z1940 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R u79 Z556 79),Z4018,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u85 Z1482 85),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z897,Z4099,Z897,Z897⟩,(R u79 Z1591 79),Z2394,Z3521⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3774,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u21 Z1078 21),Z1818,(R (R Z2669 u56 56) u60 60)⟩,⟨⟨(R u79 Z346 79),Z3942,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 Z1248 57),(R u101 Z1998 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z650,Z4037,Z650,Z650⟩,Z1515,(R u76 Z2256 76),Z3325⟩,⟨⟨Z929,Z4116,Z929,Z929⟩,(R Z1630 u64 64),(R u79 Z2426 79),Z3577⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R Z1867 u116 116),(R u120 Z2790 120)⟩,⟨⟨(R Z429 u41 41),Z3981,(R Z429 u41 41),(R Z429 u41 41)⟩,(R (R Z1312 u28 28) u58 58),Z2046,Z3105⟩,⟨⟨Z717,Z4055,Z717,Z717⟩,Z1540,(R u101 Z2304 101),Z3410⟩,⟨⟨Z968,Z4134,Z968,Z968⟩,(R u101 (R u65 Z1704 65) 101),(R Z2482 u128 128),Z3639⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3866,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1171 85),(R u101 Z1901 101),(R u120 Z2837 120)⟩,⟨⟨Z532,Z3999,Z532,Z532⟩,(R Z1367 u59 59),(R u121 Z2109 121),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z793,Z4073,Z793,Z793⟩,Z1558,Z2370,Z3475⟩,⟨⟨Z995,Z4153,Z995,Z995⟩,Z1754,Z2560,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3752,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1046 21),Z1797,Z2639⟩,⟨⟨Z291,Z3903,Z291,Z291⟩,Z1222,(R u37 Z1959 37),(R u57 Z2927 57)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),Z4022,(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,Z1496,(R (R Z2196 u41 41) u59 59),(R Z3258 u128 128)⟩,⟨⟨Z903,Z4103,Z903,Z903⟩,Z1597,Z2411,Z3545⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3780,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),Z1824,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z378,Z3946,Z378,Z378⟩,(R u121 Z1268 121),Z2011,(R u121 Z3029 121)⟩,⟨⟨(R Z669 u69 69),Z4041,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1519,(R u76 Z2262 76),Z3331⟩,⟨⟨Z936,(R Z4121 u60 60),Z936,Z936⟩,(R (R Z1653 u80 80) u92 92),Z2435,Z3598⟩⟩,⟨⟨⟨Z151,Z3820,Z151,Z151⟩,(R u21 Z1140 21),(R u37 Z1873 37),(R u120 Z2794 120)⟩,⟨⟨(R Z455 u74 74),Z3985,(R Z455 u74 74),(R Z455 u74 74)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u120 Z2051 120),(R u57 Z3117 57)⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4059,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,Z1544,(R u101 Z2320 101),Z3424⟩,⟨⟨Z972,Z4139,Z972,Z972⟩,Z1726,(R (R Z2486 u80 80) u128 128),Z3649⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3873,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1188,(R u37 Z1908 37),(R u120 Z2841 120)⟩,⟨⟨(R u76 Z541 76),Z4003,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1391 u92 92),(R (R (R Z2139 u41 41) u44 44) u46 46),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z830,Z4078,Z830,Z830⟩,Z1571,Z2374,Z3500⟩,⟨⟨(R Z1010 u28 28),Z4159,(R Z1010 u28 28),(R Z1010 u28 28)⟩,Z1758,(R Z2567 u58 58),Z3691⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
